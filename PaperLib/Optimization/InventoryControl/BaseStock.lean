module

public import PaperLib.Optimization.InventoryControl.CostStructure

import PaperLib.Optimization.InventoryControl.KConvexity
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Probability.StrongLaw

/-!
# Base-Stock and $(s, S)$ Policies and Long-Run Average Costs

Base-stock and $(s, S)$ inventory control policies, single-period expected holding costs,
and exact long-run average cost evaluation and minimizer existence for decoupled stationary
base-stock policies under i.i.d. bounded demands.

## Main declarations

- **Policy constructors and trajectories**: `baseStockFeedback`, `baseStockPolicy`,
  `stationaryBaseStockPolicy`, `decoupledBaseStockPolicy`, `decoupledStationaryBaseStockPolicy`,
  `sSFeedback`, `sSPolicy`, `stationarySSPolicy`, `decoupledSSPolicy`,
  `decoupledStationarySSPolicy`, `isStationaryPolicy_decoupledStationaryBaseStockPolicy`,
  `isStationaryPolicy_decoupledStationarySSPolicy`, `baseStockTraj`,
  `baseStockTraj_order_eq_prev_demand`, `baseStockTraj_state_eq_sub`, `baseStockTraj_mem_Icc`.
- **Expected holding cost**: `expectedHoldingCost`, `expectedHoldingCost_nonneg`,
  `expectedHoldingCost_convexOn`, `expectedHoldingCost_continuous`,
  `expectedHoldingCost_tendsto_cocompact`, `exists_isMinOn_expectedHoldingCost`,
  `exists_isMinOn_Ici_of_isRegularHoldingCost`.
- **Long-run average cost of stationary base-stock policies**: `stationaryBaseStockLimit`,
  `tendsto_expectedFiniteCostENN_decoupledStationaryBaseStock`,
  `expectedInfiniteCostENN_decoupledStationaryBaseStock_eq`,
  `expectedInfiniteCost_decoupledStationaryBaseStock_eq`,
  `exists_isMinOn_stationaryBaseStockLimit`.
-/

public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology

namespace Optimization.InventoryControl

/-! ### 1. Base-stock and $(s, S)$ policies and trajectory recursion -/

section PolicyConstructors

/-- Single-location base-stock order-up-to feedback map `x ↦ max(S k - x, 0)` in `ℝ≥0`. -/
noncomputable def baseStockFeedback (S : ℕ → ℝ) (k : ℕ) (x : ℝ) : ℝ≥0 :=
  Real.toNNReal (S k - x)

lemma baseStockFeedback_def (S : ℕ → ℝ) :
    baseStockFeedback S = fun k x ↦ Real.toNNReal (S k - x) := by rfl

@[simp, grind =]
lemma baseStockFeedback_apply (S : ℕ → ℝ) (k : ℕ) (x : ℝ) :
    baseStockFeedback S k x = Real.toNNReal (S k - x) := by rfl

/-- Measurability of `baseStockFeedback S k`. -/
@[fun_prop]
lemma measurable_baseStockFeedback (S : ℕ → ℝ) (k : ℕ) :
    Measurable (baseStockFeedback S k) :=
  continuous_real_toNNReal.measurable.comp (measurable_const.sub measurable_id)

/-- Single-location deterministic base-stock Markov policy with targets `S : ℕ → ℝ`. -/
noncomputable def baseStockPolicy (S : ℕ → ℝ) : SingleMarkovPolicy :=
  fun k ↦ Kernel.deterministic (baseStockFeedback S k) (measurable_baseStockFeedback S k)

lemma baseStockPolicy_def (S : ℕ → ℝ) :
    baseStockPolicy S =
      fun k ↦ Kernel.deterministic (baseStockFeedback S k) (measurable_baseStockFeedback S k) := by
  rfl

@[simp, grind =]
lemma baseStockPolicy_apply (S : ℕ → ℝ) (k : ℕ) (x : ℝ) :
    baseStockPolicy S k x = Measure.dirac (baseStockFeedback S k x) :=
  Kernel.deterministic_apply (measurable_baseStockFeedback S k) x

/-- `baseStockPolicy S k` is a Markov kernel for every period `k`. -/
instance baseStockPolicy_isMarkov (S : ℕ → ℝ) (k : ℕ) :
    IsMarkovKernel (baseStockPolicy S k) :=
  Kernel.isMarkovKernel_deterministic (measurable_baseStockFeedback S k)

/-- Stationary single-location base-stock Markov policy with constant target `S : ℝ`. -/
noncomputable def stationaryBaseStockPolicy (S : ℝ) : SingleMarkovPolicy :=
  baseStockPolicy (fun _ ↦ S)

lemma stationaryBaseStockPolicy_def (S : ℝ) :
    stationaryBaseStockPolicy S = baseStockPolicy (fun _ ↦ S) := by rfl

@[simp, grind =]
lemma stationaryBaseStockPolicy_apply (S : ℝ) (k : ℕ) (x : ℝ) :
    stationaryBaseStockPolicy S k x = Measure.dirac (Real.toNNReal (S - x)) :=
  baseStockPolicy_apply (fun _ ↦ S) k x

/-- `stationaryBaseStockPolicy S k` is a Markov kernel for every period `k`. -/
instance stationaryBaseStockPolicy_isMarkov (S : ℝ) (k : ℕ) :
    IsMarkovKernel (stationaryBaseStockPolicy S k) :=
  baseStockPolicy_isMarkov (fun _ ↦ S) k

/-- Decoupled multi-location base-stock Markov policy with per-location targets `S`. -/
noncomputable def decoupledBaseStockPolicy {M : ℕ} (S : Fin M → ℕ → ℝ) : MarkovPolicy M :=
  decoupledPolicy fun i ↦ baseStockPolicy (S i)

lemma decoupledBaseStockPolicy_def {M : ℕ} (S : Fin M → ℕ → ℝ) :
    decoupledBaseStockPolicy S = decoupledPolicy fun i ↦ baseStockPolicy (S i) := by rfl

@[simp, grind =]
lemma decoupledBaseStockPolicy_apply {M : ℕ} (S : Fin M → ℕ → ℝ) (k : ℕ) :
    decoupledBaseStockPolicy S k = piKernel fun i ↦ baseStockPolicy (S i) k :=
  decoupledPolicy_apply (fun i ↦ baseStockPolicy (S i)) k

/-- `decoupledBaseStockPolicy S k` is a Markov kernel for every period `k`. -/
instance decoupledBaseStockPolicy_isMarkov {M : ℕ} (S : Fin M → ℕ → ℝ) (k : ℕ) :
    IsMarkovKernel (decoupledBaseStockPolicy S k) :=
  decoupledPolicy_isMarkov (fun i ↦ baseStockPolicy (S i)) k

/-- Decoupled multi-location stationary base-stock Markov policy with targets `S : Fin M → ℝ`. -/
noncomputable def decoupledStationaryBaseStockPolicy {M : ℕ} (S : Fin M → ℝ) : MarkovPolicy M :=
  decoupledPolicy fun i ↦ stationaryBaseStockPolicy (S i)

lemma decoupledStationaryBaseStockPolicy_def {M : ℕ} (S : Fin M → ℝ) :
    decoupledStationaryBaseStockPolicy S =
      decoupledPolicy fun i ↦ stationaryBaseStockPolicy (S i) := by rfl

@[simp, grind =]
lemma decoupledStationaryBaseStockPolicy_apply {M : ℕ} (S : Fin M → ℝ) (k : ℕ) :
    decoupledStationaryBaseStockPolicy S k =
      piKernel fun i ↦ stationaryBaseStockPolicy (S i) k :=
  decoupledPolicy_apply (fun i ↦ stationaryBaseStockPolicy (S i)) k

/-- `decoupledStationaryBaseStockPolicy S k` is a Markov kernel for every period `k`. -/
instance decoupledStationaryBaseStockPolicy_isMarkov {M : ℕ} (S : Fin M → ℝ) (k : ℕ) :
    IsMarkovKernel (decoupledStationaryBaseStockPolicy S k) :=
  decoupledPolicy_isMarkov (fun i ↦ stationaryBaseStockPolicy (S i)) k

/-- Single-location `(s, S)` feedback map ordering up to `S k` whenever `x < s k`. -/
noncomputable def sSFeedback (s S : ℕ → ℝ) (k : ℕ) (x : ℝ) : ℝ≥0 :=
  if x < s k then Real.toNNReal (S k - x) else 0

lemma sSFeedback_def (s S : ℕ → ℝ) :
    sSFeedback s S = fun k x ↦ if x < s k then Real.toNNReal (S k - x) else 0 := by rfl

@[simp, grind =]
lemma sSFeedback_apply (s S : ℕ → ℝ) (k : ℕ) (x : ℝ) :
    sSFeedback s S k x = if x < s k then Real.toNNReal (S k - x) else 0 := by rfl

/-- Measurability of `sSFeedback s S k`. -/
@[fun_prop]
lemma measurable_sSFeedback (s S : ℕ → ℝ) (k : ℕ) :
    Measurable (sSFeedback s S k) :=
  (continuous_real_toNNReal.measurable.comp (measurable_const.sub measurable_id)).ite
    (measurableSet_lt measurable_id measurable_const) measurable_const

/-- Single-location deterministic `(s, S)` Markov policy. -/
noncomputable def sSPolicy (s S : ℕ → ℝ) : SingleMarkovPolicy :=
  fun k ↦ Kernel.deterministic (sSFeedback s S k) (measurable_sSFeedback s S k)

lemma sSPolicy_def (s S : ℕ → ℝ) :
    sSPolicy s S =
      fun k ↦ Kernel.deterministic (sSFeedback s S k) (measurable_sSFeedback s S k) := by rfl

@[simp, grind =]
lemma sSPolicy_apply (s S : ℕ → ℝ) (k : ℕ) (x : ℝ) :
    sSPolicy s S k x = Measure.dirac (sSFeedback s S k x) :=
  Kernel.deterministic_apply (measurable_sSFeedback s S k) x

/-- `sSPolicy s S k` is a Markov kernel for every period `k`. -/
instance sSPolicy_isMarkov (s S : ℕ → ℝ) (k : ℕ) :
    IsMarkovKernel (sSPolicy s S k) :=
  Kernel.isMarkovKernel_deterministic (measurable_sSFeedback s S k)

/-- When `s = S`, `sSFeedback S S` coincides with `baseStockFeedback S`. -/
lemma sSFeedback_self (S : ℕ → ℝ) (k : ℕ) (x : ℝ) :
    sSFeedback S S k x = baseStockFeedback S k x := by
  simp only [sSFeedback_apply, baseStockFeedback_apply]
  split_ifs with h
  · rfl
  · exact (Real.toNNReal_of_nonpos (sub_nonpos.mpr (le_of_not_gt h))).symm

/-- When `s = S`, `sSPolicy S S` coincides with `baseStockPolicy S`. -/
lemma sSPolicy_self (S : ℕ → ℝ) : sSPolicy S S = baseStockPolicy S := by
  ext1 k; ext1 x
  rw [sSPolicy_apply, baseStockPolicy_apply, sSFeedback_self]

/-- Stationary single-location `(s, S)` Markov policy. -/
noncomputable def stationarySSPolicy (s S : ℝ) : SingleMarkovPolicy :=
  sSPolicy (fun _ ↦ s) (fun _ ↦ S)

lemma stationarySSPolicy_def (s S : ℝ) :
    stationarySSPolicy s S = sSPolicy (fun _ ↦ s) (fun _ ↦ S) := by rfl

@[simp, grind =]
lemma stationarySSPolicy_apply (s S : ℝ) (k : ℕ) (x : ℝ) :
    stationarySSPolicy s S k x = Measure.dirac (if x < s then Real.toNNReal (S - x) else 0) :=
  sSPolicy_apply (fun _ ↦ s) (fun _ ↦ S) k x

/-- `stationarySSPolicy s S k` is a Markov kernel for every period `k`. -/
instance stationarySSPolicy_isMarkov (s S : ℝ) (k : ℕ) :
    IsMarkovKernel (stationarySSPolicy s S k) :=
  sSPolicy_isMarkov (fun _ ↦ s) (fun _ ↦ S) k

/-- Decoupled multi-location `(s, S)` Markov policy. -/
noncomputable def decoupledSSPolicy {M : ℕ} (s S : Fin M → ℕ → ℝ) : MarkovPolicy M :=
  decoupledPolicy fun i ↦ sSPolicy (s i) (S i)

lemma decoupledSSPolicy_def {M : ℕ} (s S : Fin M → ℕ → ℝ) :
    decoupledSSPolicy s S = decoupledPolicy fun i ↦ sSPolicy (s i) (S i) := by rfl

@[simp, grind =]
lemma decoupledSSPolicy_apply {M : ℕ} (s S : Fin M → ℕ → ℝ) (k : ℕ) :
    decoupledSSPolicy s S k = piKernel fun i ↦ sSPolicy (s i) (S i) k :=
  decoupledPolicy_apply (fun i ↦ sSPolicy (s i) (S i)) k

/-- `decoupledSSPolicy s S k` is a Markov kernel for every period `k`. -/
instance decoupledSSPolicy_isMarkov {M : ℕ} (s S : Fin M → ℕ → ℝ) (k : ℕ) :
    IsMarkovKernel (decoupledSSPolicy s S k) :=
  decoupledPolicy_isMarkov (fun i ↦ sSPolicy (s i) (S i)) k

/-- Decoupled multi-location stationary `(s, S)` Markov policy. -/
noncomputable def decoupledStationarySSPolicy {M : ℕ} (s S : Fin M → ℝ) : MarkovPolicy M :=
  decoupledPolicy fun i ↦ stationarySSPolicy (s i) (S i)

lemma decoupledStationarySSPolicy_def {M : ℕ} (s S : Fin M → ℝ) :
    decoupledStationarySSPolicy s S =
      decoupledPolicy fun i ↦ stationarySSPolicy (s i) (S i) := by rfl

@[simp, grind =]
lemma decoupledStationarySSPolicy_apply {M : ℕ} (s S : Fin M → ℝ) (k : ℕ) :
    decoupledStationarySSPolicy s S k = piKernel fun i ↦ stationarySSPolicy (s i) (S i) k :=
  decoupledPolicy_apply (fun i ↦ stationarySSPolicy (s i) (S i)) k

/-- `decoupledStationarySSPolicy s S k` is a Markov kernel for every period `k`. -/
instance decoupledStationarySSPolicy_isMarkov {M : ℕ} (s S : Fin M → ℝ) (k : ℕ) :
    IsMarkovKernel (decoupledStationarySSPolicy s S k) :=
  decoupledPolicy_isMarkov (fun i ↦ stationarySSPolicy (s i) (S i)) k

/-- Every decoupled stationary base-stock policy is stationary. -/
lemma isStationaryPolicy_decoupledStationaryBaseStockPolicy {M : ℕ} (S : Fin M → ℝ) :
    IsStationaryPolicy (decoupledStationaryBaseStockPolicy S) :=
  isStationaryPolicy_iff.mpr fun k ↦ by
    rw [decoupledStationaryBaseStockPolicy_apply, decoupledStationaryBaseStockPolicy_apply]
    rfl

/-- Every decoupled stationary `(s, S)` policy is stationary. -/
lemma isStationaryPolicy_decoupledStationarySSPolicy {M : ℕ} (s S : Fin M → ℝ) :
    IsStationaryPolicy (decoupledStationarySSPolicy s S) :=
  isStationaryPolicy_iff.mpr fun k ↦ by
    rw [decoupledStationarySSPolicy_apply, decoupledStationarySSPolicy_apply]
    rfl

/-- Scalar inventory state trajectory under deterministic base-stock targets `S : ℕ → ℝ`. -/
noncomputable def baseStockTraj (S : ℕ → ℝ) (x₀ : ℝ) (w : ℕ → ℝ≥0) : ℕ → ℝ
  | 0 => x₀
  | k + 1 => max (baseStockTraj S x₀ w k) (S k) - (w k : ℝ)

lemma baseStockTraj_def (S : ℕ → ℝ) (x₀ : ℝ) (w : ℕ → ℝ≥0) (k : ℕ) :
    baseStockTraj S x₀ w (k + 1) = max (baseStockTraj S x₀ w k) (S k) - (w k : ℝ) := by rfl

@[simp, grind =]
lemma baseStockTraj_zero (S : ℕ → ℝ) (x₀ : ℝ) (w : ℕ → ℝ≥0) :
    baseStockTraj S x₀ w 0 = x₀ := by rfl

@[simp, grind =]
lemma baseStockTraj_succ (S : ℕ → ℝ) (x₀ : ℝ) (w : ℕ → ℝ≥0) (k : ℕ) :
    baseStockTraj S x₀ w (k + 1) = max (baseStockTraj S x₀ w k) (S k) - (w k : ℝ) := by rfl

/-- Exact order-up-to identity `x + (baseStockFeedback S k x : ℝ) = max x (S k)`. -/
lemma add_baseStockFeedback_eq_max (S : ℕ → ℝ) (k : ℕ) (x : ℝ) :
    x + (baseStockFeedback S k x : ℝ) = max x (S k) := by
  simp only [baseStockFeedback_apply, Real.coe_toNNReal']
  rcases le_total x (S k) with h | h
  · rw [max_eq_left (sub_nonneg.mpr h), max_eq_right h]; ring
  · rw [max_eq_right (sub_nonpos.mpr h), max_eq_left h, add_zero]

/-- Under stationary target `S`, once `baseStockTraj (fun _ ↦ S) x₀ w k ≤ S`, the state stays at
`S - w n` for all `n ≥ k`. -/
lemma baseStockTraj_state_eq_sub (S x₀ : ℝ) (w : ℕ → ℝ≥0) {k : ℕ}
    (hk : baseStockTraj (fun _ ↦ S) x₀ w k ≤ S) :
    ∀ n ≥ k, baseStockTraj (fun _ ↦ S) x₀ w (n + 1) = S - (w n : ℝ) := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
    rw [baseStockTraj_succ, max_eq_right hk]
  | succ m hm ih =>
    rw [baseStockTraj_succ, ih, max_eq_right (sub_le_self S (w m).coe_nonneg)]

/-- Under stationary target `S`, once `baseStockTraj (fun _ ↦ S) x₀ w k ≤ S`, the base-stock order
at every subsequent period `n > k` equals the previous period's demand `w (n - 1)`. -/
lemma baseStockTraj_order_eq_prev_demand (S x₀ : ℝ) (w : ℕ → ℝ≥0) {k : ℕ}
    (hk : baseStockTraj (fun _ ↦ S) x₀ w k ≤ S) :
    ∀ n > k, baseStockFeedback (fun _ ↦ S) n (baseStockTraj (fun _ ↦ S) x₀ w n) = w (n - 1) := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hmk : k ≤ m := by omega
  have hst := baseStockTraj_state_eq_sub S x₀ w hk m hmk
  ext
  simp only [baseStockFeedback_apply, hst, Nat.add_sub_cancel, sub_sub_cancel,
    Real.coe_toNNReal', max_eq_left (w m).coe_nonneg]

/-- Under stationary target `S` and bounded demands `w j ≤ B` (`0 ≤ B`), the trajectory stays in
`[min x₀ S - B, max x₀ S]` for all `k : ℕ`. -/
lemma baseStockTraj_mem_Icc (S x₀ B : ℝ) (w : ℕ → ℝ≥0) (hB : 0 ≤ B)
    (hw : ∀ j, (w j : ℝ) ≤ B) (k : ℕ) :
    baseStockTraj (fun _ ↦ S) x₀ w k ∈ Set.Icc (min x₀ S - B) (max x₀ S) := by
  induction k with
  | zero =>
    simp only [baseStockTraj_zero, Set.mem_Icc]
    exact ⟨by linarith [min_le_left x₀ S], le_max_left x₀ S⟩
  | succ k ih =>
    simp only [baseStockTraj_succ, Set.mem_Icc]
    have hmax_ge : min x₀ S ≤ max (baseStockTraj (fun _ ↦ S) x₀ w k) S :=
      (min_le_right x₀ S).trans (le_max_right _ _)
    have hmax_le : max (baseStockTraj (fun _ ↦ S) x₀ w k) S ≤ max x₀ S :=
      max_le ih.2 (le_max_right x₀ S)
    exact ⟨by linarith [hw k], by linarith [(w k).coe_nonneg]⟩

/-- Under stationary target `S`, the state at period `k` is bounded above by
`max (x₀ - ∑ j ∈ range k, w j) S`. -/
lemma baseStockTraj_le_max_sub_sum (S x₀ : ℝ) (w : ℕ → ℝ≥0) (k : ℕ) :
    baseStockTraj (fun _ ↦ S) x₀ w k ≤ max (x₀ - ∑ j ∈ Finset.range k, (w j : ℝ)) S := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [baseStockTraj_succ, Finset.sum_range_succ]
    rcases le_or_gt (baseStockTraj (fun _ ↦ S) x₀ w k) S with hle | hgt
    · rw [max_eq_right hle]
      exact (sub_le_self S (w k).coe_nonneg).trans (le_max_right _ _)
    · rw [max_eq_left hgt.le]
      have h1 : baseStockTraj (fun _ ↦ S) x₀ w k ≤ x₀ - ∑ j ∈ Finset.range k, (w j : ℝ) := by
        rcases le_max_iff.mp ih with h | h
        · exact h
        · linarith
      exact (by linarith : baseStockTraj (fun _ ↦ S) x₀ w k - (w k : ℝ) ≤
        x₀ - (∑ j ∈ Finset.range k, (w j : ℝ) + (w k : ℝ))).trans (le_max_left _ _)

/-- Under stationary target `S`, if `x₀ - ∑_{j < k} w j ≤ S` then `baseStockTraj ≤ S`. -/
lemma baseStockTraj_le_of_sum_ge (S x₀ : ℝ) (w : ℕ → ℝ≥0) {k : ℕ}
    (hsum : x₀ - S ≤ ∑ j ∈ Finset.range k, (w j : ℝ)) :
    baseStockTraj (fun _ ↦ S) x₀ w k ≤ S :=
  (baseStockTraj_le_max_sub_sum S x₀ w k).trans (max_le (by linarith) le_rfl)

/-- If all demands up to `k` vanish, `baseStockTraj (fun _ ↦ S) x₀ w (k + 1) = max x₀ S`. -/
lemma baseStockTraj_eq_max_of_zero_demands (S x₀ : ℝ) (w : ℕ → ℝ≥0) :
    ∀ k, (∀ j ≤ k, w j = 0) → baseStockTraj (fun _ ↦ S) x₀ w (k + 1) = max x₀ S
  | 0, hw => by
    simp [baseStockTraj_succ, hw 0 le_rfl]
  | k + 1, hw => by
    have ih := baseStockTraj_eq_max_of_zero_demands S x₀ w k (fun j hj ↦ hw j (by omega))
    rw [baseStockTraj_succ, ih, hw (k + 1) le_rfl, NNReal.coe_zero, sub_zero,
      max_eq_left (le_max_right x₀ S)]

private lemma measure_pi_dirac_eq {M : ℕ} (a : Fin M → ℝ≥0) :
    Measure.pi (fun i ↦ Measure.dirac (a i)) = Measure.dirac a := by
  refine Measure.pi_eq (μ := fun i ↦ Measure.dirac (a i)) (μ' := Measure.dirac a) fun s hs ↦ ?_
  classical
  rw [Measure.dirac_apply' _ (MeasurableSet.univ_pi hs)]
  by_cases ha : a ∈ Set.univ.pi s
  · rw [Set.indicator_of_mem ha, Pi.one_apply]
    have hprod : ∀ i : Fin M, Measure.dirac (a i) (s i) = 1 := fun i ↦ by
      rw [Measure.dirac_apply' _ (hs i), Set.indicator_of_mem (ha i (Set.mem_univ i)), Pi.one_apply]
    simp [hprod]
  · rw [Set.indicator_of_notMem ha]
    simp only [Set.mem_univ_pi, not_forall] at ha
    obtain ⟨i, hi⟩ := ha
    have hi0 : Measure.dirac (a i) (s i) = 0 := by
      rw [Measure.dirac_apply' _ (hs i), Set.indicator_of_notMem hi]
    exact (Finset.prod_eq_zero (Finset.mem_univ i) hi0).symm

/-- Equivalence between `decoupledBaseStockPolicy S` and a deterministic Markov policy. -/
lemma decoupledBaseStockPolicy_eq_deterministic {M : ℕ} (S : Fin M → ℕ → ℝ)
    (hf : ∀ k, Measurable (fun x : Fin M → ℝ ↦ fun i ↦ baseStockFeedback (S i) k (x i)) :=
      fun k ↦ measurable_pi_iff.mpr fun i ↦
        (measurable_baseStockFeedback (S i) k).comp (measurable_pi_apply i)) :
    decoupledBaseStockPolicy S =
      deterministicMarkovPolicy (fun k x i ↦ baseStockFeedback (S i) k (x i)) hf := by
  ext1 k; ext1 x
  rw [decoupledBaseStockPolicy_apply, piKernel_apply_eq_pi, deterministicMarkovPolicy_apply]
  have hdir : (fun i : Fin M ↦ baseStockPolicy (S i) k (x i)) =
      fun i ↦ Measure.dirac (baseStockFeedback (S i) k (x i)) := by
    ext1 i; exact baseStockPolicy_apply (S i) k (x i)
  rw [hdir]
  exact measure_pi_dirac_eq (fun i ↦ baseStockFeedback (S i) k (x i))

/-- Equivalence between `sSPolicy s S` lifted to 1 location and a deterministic Markov policy. -/
lemma sSPolicy_toMulti_eq_deterministic (s S : ℕ → ℝ)
    (hf : ∀ k, Measurable (fun (x : Fin 1 → ℝ) (_ : Fin 1) ↦ sSFeedback s S k (x 0)) :=
      fun k ↦ measurable_pi_iff.mpr fun _ ↦
        (measurable_sSFeedback s S k).comp (measurable_pi_apply 0)) :
    (sSPolicy s S).toMulti =
      deterministicMarkovPolicy (fun k x _ ↦ sSFeedback s S k (x 0)) hf := by
  ext1 k; ext1 x
  rw [SingleMarkovPolicy.toMulti_apply, sSPolicy_apply, deterministicMarkovPolicy_apply]
  exact Measure.map_dirac' (measurable_pi_iff.mpr fun _ ↦ measurable_id) _

/-- Under the deterministic decoupled base-stock policy, `invState` at coordinate `i` matches
`baseStockTraj (S i) (x₀ i) (fun t ↦ w t i)`. -/
lemma invState_deterministicTrajectory_baseStock {M : ℕ} (S : Fin M → ℕ → ℝ) (x₀ : Fin M → ℝ)
    (w : ℕ → Fin M → ℝ≥0) :
    ∀ k i,
      invState x₀ k
        (deterministicTrajectory (fun t x _ i ↦ baseStockFeedback (S i) t (x i)) x₀ k w) w i =
        baseStockTraj (S i) (x₀ i) (fun t ↦ w t i) k
  | 0, i => by simp [invState_zero, baseStockTraj_zero]
  | k + 1, i => by
    have ih := invState_deterministicTrajectory_baseStock S x₀ w k i
    rw [deterministicTrajectory_succ, invState_succ]
    dsimp only
    rw [ih, baseStockTraj_succ, ← add_sub_assoc, add_baseStockFeedback_eq_max]

/-- Order quantity at period `k < N` along the deterministic decoupled base-stock trajectory. -/
lemma deterministicTrajectory_baseStock_apply {M : ℕ} (S : Fin M → ℕ → ℝ) (x₀ : Fin M → ℝ)
    (w : ℕ → Fin M → ℝ≥0) :
    ∀ {N : ℕ} (k : Fin N) (i : Fin M),
      deterministicTrajectory (fun t x _ i ↦ baseStockFeedback (S i) t (x i)) x₀ N w k i =
        baseStockFeedback (S i) k (baseStockTraj (S i) (x₀ i) (fun t ↦ w t i) k)
  | 0, k, _ => k.elim0
  | N + 1, k, i => by
    refine Fin.lastCases ?_ (fun j ↦ ?_) k
    · simp only [deterministicTrajectory_succ, Fin.snoc_last, Fin.val_last]
      rw [invState_deterministicTrajectory_baseStock]
    · simp only [deterministicTrajectory_succ, Fin.snoc_castSucc, Fin.val_castSucc]
      exact deterministicTrajectory_baseStock_apply S x₀ w j i

end PolicyConstructors

/-! ### 2. Expected single-period holding cost -/

section ExpectedHoldingCost

/-- Expected one-period holding/backorder cost `L(y) = ∫ r(y - w) dν(w)` for post-order
inventory level `y : ℝ`. -/
noncomputable def expectedHoldingCost (r : ℝ → ℝ) (ν : Measure ℝ≥0) (y : ℝ) : ℝ :=
  ∫ w : ℝ≥0, r (y - (w : ℝ)) ∂ν

lemma expectedHoldingCost_def (r : ℝ → ℝ) (ν : Measure ℝ≥0) :
    expectedHoldingCost r ν = fun y ↦ ∫ w : ℝ≥0, r (y - (w : ℝ)) ∂ν := by rfl

@[simp, grind =]
lemma expectedHoldingCost_apply (r : ℝ → ℝ) (ν : Measure ℝ≥0) (y : ℝ) :
    expectedHoldingCost r ν y = ∫ w : ℝ≥0, r (y - (w : ℝ)) ∂ν := by rfl

private lemma exists_nnreal_bound {ν : Measure ℝ≥0}
    (hν : ∃ B : ℝ, ∀ᵐ w : ℝ≥0 ∂ν, (w : ℝ) ≤ B) :
    ∃ M : ℝ≥0, ∀ᵐ w ∂ν, w ≤ M := by
  obtain ⟨B, hB⟩ := hν
  refine ⟨Real.toNNReal B, ?_⟩
  filter_upwards [hB] with w hw
  exact (Real.le_toNNReal_iff_coe_le (le_trans w.coe_nonneg hw)).mpr hw

/-- Nonnegativity of `expectedHoldingCost` for regular holding costs. -/
lemma expectedHoldingCost_nonneg {r : ℝ → ℝ} {ν : Measure ℝ≥0}
    (hr : IsRegularHoldingCost r) (y : ℝ) :
    0 ≤ expectedHoldingCost r ν y :=
  integral_nonneg fun _ ↦ (isRegularHoldingCost_iff.mp hr).1 _

/-- Convexity of `expectedHoldingCost` on `ℝ` for regular holding costs and bounded-support
probability demand laws. -/
lemma expectedHoldingCost_convexOn {r : ℝ → ℝ} {ν : Measure ℝ≥0} [IsProbabilityMeasure ν]
    (hr : IsRegularHoldingCost r) (hν : ∃ B : ℝ, ∀ᵐ w : ℝ≥0 ∂ν, (w : ℝ) ≤ B) :
    ConvexOn ℝ Set.univ (expectedHoldingCost r ν) := by
  have hK0 : IsKConvex 0 r := isKConvex_zero_iff_convexOn.mpr (isRegularHoldingCost_iff.mp hr).2.1
  exact isKConvex_zero_iff_convexOn.mp
    (hK0.integral ν (integrable_sub_of_continuous ν hr.continuous (exists_nnreal_bound hν)))

/-- Continuity of `expectedHoldingCost` for regular holding costs and bounded-support
probability demand laws. -/
lemma expectedHoldingCost_continuous {r : ℝ → ℝ} {ν : Measure ℝ≥0} [IsProbabilityMeasure ν]
    (hr : IsRegularHoldingCost r) (hν : ∃ B : ℝ, ∀ᵐ w : ℝ≥0 ∂ν, (w : ℝ) ≤ B) :
    Continuous (expectedHoldingCost r ν) :=
  continuous_integral_sub ν hr.continuous (exists_nnreal_bound hν)

/-- Radial coercivity of `expectedHoldingCost` along `cocompact ℝ`. -/
lemma expectedHoldingCost_tendsto_cocompact {r : ℝ → ℝ} {ν : Measure ℝ≥0} [IsProbabilityMeasure ν]
    (hr : IsRegularHoldingCost r) (hν : ∃ B : ℝ, ∀ᵐ w : ℝ≥0 ∂ν, (w : ℝ) ≤ B) :
    Tendsto (expectedHoldingCost r ν) (cocompact ℝ) atTop :=
  tendsto_integral_sub_cocompact ν hr.continuous (exists_nnreal_bound hν)
    (isRegularHoldingCost_iff.mp hr).2.2

/-- Existence of a global minimizer `S : ℝ` of `expectedHoldingCost r ν`. -/
theorem exists_isMinOn_expectedHoldingCost {r : ℝ → ℝ} {ν : Measure ℝ≥0} [IsProbabilityMeasure ν]
    (hr : IsRegularHoldingCost r) (hν : ∃ B : ℝ, ∀ᵐ w : ℝ≥0 ∂ν, (w : ℝ) ≤ B) :
    ∃ S : ℝ, IsMinOn (expectedHoldingCost r ν) Set.univ S := by
  obtain ⟨S, hS⟩ := (expectedHoldingCost_continuous hr hν).exists_forall_le
    (expectedHoldingCost_tendsto_cocompact hr hν)
  exact ⟨S, fun y _ ↦ hS y⟩

/-- Existence of a minimizer of a regular holding cost `r` on the closed half-line `[x₀, ∞)`. -/
theorem exists_isMinOn_Ici_of_isRegularHoldingCost {r : ℝ → ℝ} (hr : IsRegularHoldingCost r)
    (x₀ : ℝ) : ∃ S ≥ x₀, IsMinOn r (Set.Ici x₀) S := by
  have hlim := (isRegularHoldingCost_iff.mp hr).2.2.mono_left atTop_le_cocompact
  obtain ⟨R, hR⟩ := eventually_atTop.mp (hlim.eventually (eventually_ge_atTop (r x₀)))
  let b : ℝ := max x₀ R
  have hne : (Set.Icc x₀ b).Nonempty := ⟨x₀, le_rfl, le_max_left x₀ R⟩
  obtain ⟨S, hS_mem, hS_min⟩ := isCompact_Icc.exists_isMinOn hne hr.continuous.continuousOn
  refine ⟨S, hS_mem.1, fun y hy ↦ ?_⟩
  rcases le_or_gt y b with hyb | hby
  · exact hS_min ⟨hy, hyb⟩
  · exact (hS_min ⟨le_rfl, le_max_left x₀ R⟩).trans (hR y ((le_max_right x₀ R).trans hby.le))

end ExpectedHoldingCost

/-! ### 3. Long-run average cost of decoupled stationary base-stock policies -/

section StationaryBaseStockLimit

/-- Exact long-run average expected cost of the decoupled stationary base-stock policy with
targets `S : Fin M → ℝ` from initial state `x₀ : Fin M → ℝ` under i.i.d. bounded demands. -/
noncomputable def stationaryBaseStockLimit {M : ℕ} (P : InventoryProblem M) (x₀ S : Fin M → ℝ) :
    ℝ :=
  (∫ w, P.c (∑ i, (w 0 i : ℝ)) ∂P.demandLaw) +
    ∑ i, if (∫ w, (w 0 i : ℝ) ∂P.demandLaw) = 0 then P.r i (max (x₀ i) (S i))
      else expectedHoldingCost (P.r i) (P.demandLaw.map (fun w ↦ w 0 i)) (S i)

lemma stationaryBaseStockLimit_def {M : ℕ} (P : InventoryProblem M) (x₀ S : Fin M → ℝ) :
    stationaryBaseStockLimit P x₀ S =
      (∫ w, P.c (∑ i, (w 0 i : ℝ)) ∂P.demandLaw) +
        ∑ i, if (∫ w, (w 0 i : ℝ) ∂P.demandLaw) = 0 then P.r i (max (x₀ i) (S i))
          else expectedHoldingCost (P.r i) (P.demandLaw.map (fun w ↦ w 0 i)) (S i) := by rfl

/-- Nonnegativity of `stationaryBaseStockLimit` under regular costs. -/
lemma stationaryBaseStockLimit_nonneg {M : ℕ} (P : InventoryProblem M) (x₀ S : Fin M → ℝ)
    (hc : IsRegularOrderingCost P.c) (hr : ∀ i, IsRegularHoldingCost (P.r i)) :
    0 ≤ stationaryBaseStockLimit P x₀ S := by
  rw [stationaryBaseStockLimit_def]
  refine add_nonneg (integral_nonneg fun w ↦ (isRegularOrderingCost_iff.mp hc).1 _
    (Finset.sum_nonneg fun i _ ↦ NNReal.coe_nonneg _)) (Finset.sum_nonneg fun i _ ↦ ?_)
  split_ifs
  · exact (isRegularHoldingCost_iff.mp (hr i)).1 _
  · exact expectedHoldingCost_nonneg (hr i) (S i)

private lemma measurable_coord_demand {M : ℕ} (k : ℕ) (i : Fin M) :
    Measurable (fun w : ℕ → Fin M → ℝ≥0 ↦ w k i) :=
  (measurable_pi_apply i).comp (measurable_pi_apply k)

private lemma ae_zero_demand_of_integral_zero {M : ℕ} {μ : Measure (ℕ → Fin M → ℝ≥0)}
    (hdem : IsIIDBoundedDemand μ) (i : Fin M) (h0 : ∫ w, (w 0 i : ℝ) ∂μ = 0) :
    ∀ᵐ w ∂μ, ∀ k : ℕ, w k i = 0 := by
  obtain ⟨hprob, _, hident, B, hB⟩ := isIIDBoundedDemand_iff.mp hdem
  have hint0 : Integrable (fun w : ℕ → Fin M → ℝ≥0 ↦ (w 0 i : ℝ)) μ := by
    refine Integrable.of_bound (NNReal.continuous_coe.measurable.comp
      (measurable_coord_demand 0 i)).aestronglyMeasurable (max 0 B) ?_
    filter_upwards [hB 0 i] with w hw
    rw [Real.norm_of_nonneg (w 0 i).coe_nonneg]
    exact hw.trans (le_max_right 0 B)
  have hae0 : (fun w : ℕ → Fin M → ℝ≥0 ↦ (w 0 i : ℝ)) =ᵐ[μ] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun w ↦ (w 0 i).coe_nonneg) hint0).mp h0
  have haek : ∀ k : ℕ, ∀ᵐ w ∂μ, w k i = 0 := fun k ↦ by
    have hms : MeasurableSet ({x : ℝ≥0 | x = 0} : Set ℝ≥0) := measurableSet_singleton 0
    have h0_eq : ∀ᵐ x ∂(μ.map (fun w ↦ w 0 i)), x = 0 := by
      refine (ae_map_iff (measurable_coord_demand 0 i).aemeasurable hms).mpr ?_
      filter_upwards [hae0] with w hw
      exact NNReal.coe_eq_zero.mp hw
    have hk_eq : ∀ᵐ x ∂(μ.map (fun w ↦ w k i)), x = 0 := by rwa [hident k i]
    exact (ae_map_iff (measurable_coord_demand k i).aemeasurable hms).mp hk_eq
  exact ae_all_iff.mpr haek

private lemma ae_eventually_baseStockTraj_le {M : ℕ} {μ : Measure (ℕ → Fin M → ℝ≥0)}
    (hdem : IsIIDBoundedDemand μ) (x₀ S : ℝ) (i : Fin M)
    (hpos : ∫ w, (w 0 i : ℝ) ∂μ ≠ 0) :
    ∀ᵐ w ∂μ, ∃ K : ℕ, baseStockTraj (fun _ ↦ S) x₀ (fun t ↦ w t i) K ≤ S := by
  obtain ⟨hprob, hindep, hident, B, hB⟩ := isIIDBoundedDemand_iff.mp hdem
  have hmean_pos : 0 < ∫ w, (w 0 i : ℝ) ∂μ :=
    lt_of_le_of_ne (integral_nonneg fun w ↦ (w 0 i).coe_nonneg) hpos.symm
  let X : ℕ → (ℕ → Fin M → ℝ≥0) → ℝ := fun k w ↦ (w k i : ℝ)
  have hX_meas : ∀ k, Measurable (X k) := fun k ↦
    NNReal.continuous_coe.measurable.comp (measurable_coord_demand k i)
  have hX_int0 : Integrable (X 0) μ := by
    refine Integrable.of_bound (hX_meas 0).aestronglyMeasurable (max 0 B) ?_
    filter_upwards [hB 0 i] with w hw
    rw [Real.norm_of_nonneg (w 0 i).coe_nonneg]
    exact hw.trans (le_max_right 0 B)
  have hX_indep : Pairwise (Function.onFun (fun f g ↦ f ⟂ᵢ[μ] g) X) := by
    intro a b hab
    have h1 : (fun w ↦ w a i) ⟂ᵢ[μ] (fun w ↦ w b i) :=
      hindep.indepFun (show (a, i) ≠ (b, i) from fun h ↦ hab (Prod.mk.inj h).1)
    exact h1.comp NNReal.continuous_coe.measurable NNReal.continuous_coe.measurable
  have hX_ident : ∀ k, IdentDistrib (X k) (X 0) μ μ := fun k ↦
    (hdem.identDistrib k i).comp NNReal.continuous_coe.measurable
  have hslln := ProbabilityTheory.strong_law_ae_real X hX_int0 hX_indep hX_ident
  filter_upwards [hslln] with w hw
  have hgt : ∀ᶠ n : ℕ in atTop, (∫ v, (v 0 i : ℝ) ∂μ) / 2 <
      (∑ j ∈ Finset.range n, (w j i : ℝ)) / (n : ℝ) :=
    hw.eventually (Ioi_mem_nhds (half_lt_self hmean_pos))
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp hgt
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt (2 * max 0 (x₀ - S) / (∫ v, (v 0 i : ℝ) ∂μ))
  let K : ℕ := max (max N₁ N₂) 1
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr ((le_max_right _ 1).trans le_rfl)
  have hK1 : (∫ v, (v 0 i : ℝ) ∂μ) / 2 < (∑ j ∈ Finset.range K, (w j i : ℝ)) / (K : ℝ) :=
    hN₁ K ((le_max_left N₁ N₂).trans (le_max_left _ 1))
  have hK2 : 2 * max 0 (x₀ - S) / (∫ v, (v 0 i : ℝ) ∂μ) < (K : ℝ) :=
    lt_of_lt_of_le hN₂ (by exact_mod_cast (le_max_right N₁ N₂).trans (le_max_left _ 1))
  have hsum_ge : x₀ - S ≤ ∑ j ∈ Finset.range K, (w j i : ℝ) := by
    have h1 : (∫ v, (v 0 i : ℝ) ∂μ) / 2 * (K : ℝ) < ∑ j ∈ Finset.range K, (w j i : ℝ) :=
      (lt_div_iff₀ hK_pos).mp hK1
    have h2 : 2 * max 0 (x₀ - S) < (K : ℝ) * (∫ v, (v 0 i : ℝ) ∂μ) :=
      (div_lt_iff₀ hmean_pos).mp hK2
    linarith [le_max_right 0 (x₀ - S)]
  exact ⟨K, baseStockTraj_le_of_sum_ge S x₀ (fun t ↦ w t i) hsum_ge⟩

private lemma identDistrib_row_of_iid {M : ℕ} {μ : Measure (ℕ → Fin M → ℝ≥0)}
    (hdem : IsIIDBoundedDemand μ) (k : ℕ) :
    IdentDistrib (fun w : ℕ → Fin M → ℝ≥0 ↦ w k) (fun w : ℕ → Fin M → ℝ≥0 ↦ w 0) μ μ := by
  obtain ⟨hprob, hindep, hident, _, _⟩ := isIIDBoundedDemand_iff.mp hdem
  refine ⟨(measurable_pi_apply k).aemeasurable, (measurable_pi_apply 0).aemeasurable, ?_⟩
  have hrow_k : iIndepFun (fun (i : Fin M) (w : ℕ → Fin M → ℝ≥0) ↦ w k i) μ :=
    hindep.precomp (g := fun i : Fin M ↦ (k, i)) (fun _ _ h ↦ (Prod.mk.inj h).2)
  have hrow_0 : iIndepFun (fun (i : Fin M) (w : ℕ → Fin M → ℝ≥0) ↦ w 0 i) μ :=
    hindep.precomp (g := fun i : Fin M ↦ (0, i)) (fun _ _ h ↦ (Prod.mk.inj h).2)
  have hk_map := (ProbabilityTheory.iIndepFun_iff_map_fun_eq_pi_map (μ := μ)
    (fun i ↦ (measurable_coord_demand k i).aemeasurable)).mp hrow_k
  have h0_map := (ProbabilityTheory.iIndepFun_iff_map_fun_eq_pi_map (μ := μ)
    (fun i ↦ (measurable_coord_demand 0 i).aemeasurable)).mp hrow_0
  have hpi : Measure.pi (fun i : Fin M ↦ μ.map (fun w ↦ w k i)) =
      Measure.pi (fun i : Fin M ↦ μ.map (fun w ↦ w 0 i)) := by
    congr 1; ext1 i; exact hident k i
  exact hk_map.trans (hpi.trans h0_map.symm)

private lemma ae_bound_all {M : ℕ} {μ : Measure (ℕ → Fin M → ℝ≥0)}
    (hdem : IsIIDBoundedDemand μ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᵐ w ∂μ, ∀ (k : ℕ) (i : Fin M), (w k i : ℝ) ≤ B := by
  obtain ⟨_, _, _, B, hB⟩ := isIIDBoundedDemand_iff.mp hdem
  refine ⟨max 0 B, le_max_left 0 B, ae_all_iff.mpr fun k ↦ ae_all_iff.mpr fun i ↦ ?_⟩
  filter_upwards [hB k i] with w hw using hw.trans (le_max_right 0 B)

private lemma measurable_baseStockTraj {S : ℕ → ℝ} {x₀ : ℝ} :
    ∀ k : ℕ, Measurable (fun w : ℕ → ℝ≥0 ↦ baseStockTraj S x₀ w k)
  | 0 => measurable_const
  | k + 1 =>
    ((measurable_baseStockTraj k).max measurable_const).sub
      (NNReal.continuous_coe.measurable.comp (measurable_pi_apply k))

private lemma lintegral_expectedFiniteCostENN_baseStock_eq {M : ℕ} (P : InventoryProblem M)
    (x₀ S : Fin M → ℝ) (N : ℕ) (hc_meas : Measurable P.c) (hr_meas : ∀ i, Measurable (P.r i)) :
    expectedFiniteCostENN P (decoupledStationaryBaseStockPolicy S).toCausal x₀ N =
      ∫⁻ w, (1 / (N : ℝ≥0∞)) *
        ∑ k : Fin N, ENNReal.ofReal
          (P.c (∑ i, (baseStockFeedback (fun _ ↦ S i) k
              (baseStockTraj (fun _ ↦ S i) (x₀ i) (fun t ↦ w t i) k) : ℝ)) +
            ∑ i, P.r i (baseStockTraj (fun _ ↦ S i) (x₀ i) (fun t ↦ w t i) ((k : ℕ) + 1)))
        ∂P.demandLaw := by
  let f : (k : ℕ) → (Fin M → ℝ) → (Fin k → Fin M → ℝ≥0) → (Fin M → ℝ≥0) :=
    fun k x _ i ↦ baseStockFeedback (fun _ ↦ S i) k (x i)
  have hf_m : ∀ k, Measurable (fun x : Fin M → ℝ ↦
      fun i ↦ baseStockFeedback (fun _ ↦ S i) k (x i)) :=
    fun k ↦ measurable_pi_iff.mpr fun i ↦
      (measurable_baseStockFeedback (fun _ ↦ S i) k).comp (measurable_pi_apply i)
  have hf : ∀ k, Measurable (Function.uncurry (f k)) := fun k ↦ (hf_m k).comp measurable_fst
  have hpol : (decoupledStationaryBaseStockPolicy S).toCausal = deterministicCausalPolicy f hf := by
    have h1 : decoupledStationaryBaseStockPolicy S = decoupledBaseStockPolicy (fun i _ ↦ S i) := rfl
    rw [h1, decoupledBaseStockPolicy_eq_deterministic (fun i _ ↦ S i) hf_m,
      deterministicMarkovPolicy_toCausal _ hf_m hf]
  rw [expectedFiniteCostENN_def, rolloutKernel_congr hpol x₀ N]
  refine lintegral_congr fun w ↦ ?_
  have hm_u : Measurable (fun u ↦ finiteAvgCostENN P x₀ N u w) :=
    (measurable_finiteAvgCostENN P x₀ N hc_meas hr_meas).comp
      (measurable_id.prodMk measurable_const)
  rw [rolloutKernel_deterministic f hf x₀ N w, lintegral_dirac' _ hm_u, finiteAvgCostENN_def]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [stageCostENN_eq_ofReal_invState]
  congr 1
  have hord : ∀ i : Fin M,
      deterministicTrajectory f x₀ N w (Fin.castLE k.isLt (Fin.last k)) i =
        baseStockFeedback (fun _ ↦ S i) k
          (baseStockTraj (fun _ ↦ S i) (x₀ i) (fun t ↦ w t i) k) := fun i ↦ by
    have hlast : Fin.castLE k.isLt (Fin.last k) = k := by ext; simp
    rw [hlast]
    exact deterministicTrajectory_baseStock_apply (fun j _ ↦ S j) x₀ w k i
  have hst : ∀ i : Fin M,
      invState x₀ ((k : ℕ) + 1)
        (fun j ↦ deterministicTrajectory f x₀ N w (Fin.castLE k.isLt j)) w i =
        baseStockTraj (fun _ ↦ S i) (x₀ i) (fun t ↦ w t i) ((k : ℕ) + 1) := fun i ↦ by
    have hpref : (fun j : Fin ((k : ℕ) + 1) ↦
        deterministicTrajectory f x₀ N w (Fin.castLE k.isLt j)) =
        deterministicTrajectory f x₀ ((k : ℕ) + 1) w := by
      ext j l
      rw [deterministicTrajectory_baseStock_apply (fun m _ ↦ S m) x₀ w (Fin.castLE k.isLt j) l,
        deterministicTrajectory_baseStock_apply (fun m _ ↦ S m) x₀ w j l]
      rfl
    rw [hpref]
    exact invState_deterministicTrajectory_baseStock (fun m _ ↦ S m) x₀ w ((k : ℕ) + 1) i
  simp_rw [hord, hst]

/-- Exact convergence of the expected `N`-period average cost of a decoupled stationary
base-stock policy to `ENNReal.ofReal (stationaryBaseStockLimit P x₀ S)` under regular costs
and i.i.d. bounded demands. -/
theorem tendsto_expectedFiniteCostENN_decoupledStationaryBaseStock {M : ℕ}
    (P : InventoryProblem M) (x₀ S : Fin M → ℝ)
    (hc : IsRegularOrderingCost P.c) (hr : ∀ i, IsRegularHoldingCost (P.r i))
    (hdem : IsIIDBoundedDemand P.demandLaw) :
    Tendsto
      (expectedFiniteCostENN P (decoupledStationaryBaseStockPolicy S).toCausal x₀)
      atTop (𝓝 (ENNReal.ofReal (stationaryBaseStockLimit P x₀ S))) := by
  obtain ⟨hc_nn, hc_meas, hc_bdd, _⟩ := isRegularOrderingCost_iff.mp hc
  obtain ⟨hprob, hindep, hident, _, _⟩ := isIIDBoundedDemand_iff.mp hdem
  obtain ⟨B, hB_nn, hB_ae⟩ := ae_bound_all hdem
  let R_ord : ℝ := ∑ i : Fin M, (max 0 (S i - x₀ i) + B)
  have hR_ord_nn : 0 ≤ R_ord :=
    Finset.sum_nonneg fun i _ ↦ add_nonneg (le_max_left 0 _) hB_nn
  obtain ⟨C_ord, hC_ord⟩ := hc_bdd R_ord hR_ord_nn
  have hR_hold : ∀ i : Fin M, ∃ C_i : ℝ,
      ∀ z ∈ Set.Icc (min (x₀ i) (S i) - B) (max (x₀ i) (S i)), P.r i z ≤ C_i := fun i ↦
    (hr i).bddAbove_Icc _ _
  choose C_hold hC_hold using hR_hold
  let g_ord : ℕ → (ℕ → Fin M → ℝ≥0) → ℝ := fun k w ↦
    P.c (∑ i : Fin M, (baseStockFeedback (fun _ ↦ S i) k
      (baseStockTraj (fun _ ↦ S i) (x₀ i) (fun t ↦ w t i) k) : ℝ))
  let g_hold : Fin M → ℕ → (ℕ → Fin M → ℝ≥0) → ℝ := fun i k w ↦
    P.r i (baseStockTraj (fun _ ↦ S i) (x₀ i) (fun t ↦ w t i) (k + 1))
  have hg_ord_meas : ∀ k, Measurable (g_ord k) := fun k ↦
    hc_meas.comp (Finset.measurable_sum Finset.univ fun i _ ↦
      NNReal.continuous_coe.measurable.comp ((measurable_baseStockFeedback (fun _ ↦ S i) k).comp
        ((measurable_baseStockTraj k).comp
          (measurable_pi_iff.mpr fun t ↦ measurable_coord_demand t i))))
  have hg_hold_meas : ∀ i k, Measurable (g_hold i k) := fun i k ↦
    (hr i).measurable.comp ((measurable_baseStockTraj (k + 1)).comp
      (measurable_pi_iff.mpr fun t ↦ measurable_coord_demand t i))
  have hg_ord_nn : ∀ k w, 0 ≤ g_ord k w := fun k w ↦
    hc_nn _ (Finset.sum_nonneg fun i _ ↦ NNReal.coe_nonneg _)
  have hg_hold_nn : ∀ i k w, 0 ≤ g_hold i k w := fun i k w ↦
    (isRegularHoldingCost_iff.mp (hr i)).1 _
  have hord_le_R : ∀ w : ℕ → Fin M → ℝ≥0, (∀ k i, (w k i : ℝ) ≤ B) → ∀ k : ℕ,
      ∑ i : Fin M, (baseStockFeedback (fun _ ↦ S i) k
        (baseStockTraj (fun _ ↦ S i) (x₀ i) (fun t ↦ w t i) k) : ℝ) ≤ R_ord := by
    intro w hw k
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hmem := baseStockTraj_mem_Icc (S i) (x₀ i) B (fun t ↦ w t i) hB_nn (fun t ↦ hw t i) k
    rw [baseStockFeedback_apply, Real.coe_toNNReal']
    refine max_le ?_ (add_nonneg (le_max_left 0 _) hB_nn)
    have hmin : min (x₀ i) (S i) - B ≤ baseStockTraj (fun _ ↦ S i) (x₀ i) (fun t ↦ w t i) k :=
      hmem.1
    rcases le_total (x₀ i) (S i) with h | h
    · rw [min_eq_left h] at hmin; linarith [le_max_right 0 (S i - x₀ i)]
    · rw [min_eq_right h] at hmin; linarith [le_max_left 0 (S i - x₀ i)]
  have hg_ord_le : ∀ k, ∀ᵐ w ∂P.demandLaw, g_ord k w ≤ max 0 C_ord := fun k ↦ by
    filter_upwards [hB_ae] with w hw
    exact (hC_ord _ ⟨Finset.sum_nonneg fun i _ ↦ NNReal.coe_nonneg _,
      hord_le_R w hw k⟩).trans (le_max_right 0 C_ord)
  have hg_hold_le : ∀ i k, ∀ᵐ w ∂P.demandLaw, g_hold i k w ≤ max 0 (C_hold i) := fun i k ↦ by
    filter_upwards [hB_ae] with w hw
    exact (hC_hold i _ (baseStockTraj_mem_Icc (S i) (x₀ i) B (fun t ↦ w t i) hB_nn
      (fun t ↦ hw t i) (k + 1))).trans (le_max_right 0 (C_hold i))
  have hg_ord_int : ∀ k, Integrable (g_ord k) P.demandLaw := fun k ↦
    Integrable.of_bound (hg_ord_meas k).aestronglyMeasurable (max 0 C_ord) <| by
      filter_upwards [hg_ord_le k] with w hw
      rw [Real.norm_of_nonneg (hg_ord_nn k w)]; exact hw
  have hg_hold_int : ∀ i k, Integrable (g_hold i k) P.demandLaw := fun i k ↦
    Integrable.of_bound (hg_hold_meas i k).aestronglyMeasurable (max 0 (C_hold i)) <| by
      filter_upwards [hg_hold_le i k] with w hw
      rw [Real.norm_of_nonneg (hg_hold_nn i k w)]; exact hw
  -- Rewrite expectedFiniteCostENN for N ≥ 1 as ENNReal.ofReal of Cesàro average of expectations
  have hEq : ∀ N ≥ 1,
      expectedFiniteCostENN P (decoupledStationaryBaseStockPolicy S).toCausal x₀ N =
        ENNReal.ofReal
          (((N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, ∫ w, g_ord k w ∂P.demandLaw) +
            ∑ i : Fin M, (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, ∫ w, g_hold i k w ∂P.demandLaw) := by
    intro N hN
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    rw [lintegral_expectedFiniteCostENN_baseStock_eq P x₀ S N hc_meas fun i ↦ (hr i).measurable]
    let F : (ℕ → Fin M → ℝ≥0) → ℝ := fun w ↦
      (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, (g_ord k w + ∑ i : Fin M, g_hold i k w)
    have hF_nn : ∀ w, 0 ≤ F w := fun w ↦
      mul_nonneg (inv_nonneg.mpr hN_pos.le) (Finset.sum_nonneg fun k _ ↦
        add_nonneg (hg_ord_nn k w) (Finset.sum_nonneg fun i _ ↦ hg_hold_nn i k w))
    have hF_int : Integrable F P.demandLaw :=
      (MeasureTheory.integrable_finsetSum (Finset.range N) fun k _ ↦
        (hg_ord_int k).add (MeasureTheory.integrable_finsetSum Finset.univ fun i _ ↦
          hg_hold_int i k)).const_mul (N : ℝ)⁻¹
    have hpt : ∀ w, (1 / (N : ℝ≥0∞)) *
        ∑ k : Fin N, ENNReal.ofReal (g_ord k w + ∑ i : Fin M, g_hold i k w) =
        ENNReal.ofReal (F w) := fun w ↦ by
      rw [Fin.sum_univ_eq_sum_range (fun k ↦ ENNReal.ofReal (g_ord k w +
          ∑ i : Fin M, g_hold i k w)),
        ← ENNReal.ofReal_sum_of_nonneg (fun k _ ↦
          add_nonneg (hg_ord_nn k w) (Finset.sum_nonneg fun i _ ↦ hg_hold_nn i k w)),
        one_div, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_inv_of_pos hN_pos,
        ← ENNReal.ofReal_mul (inv_nonneg.mpr hN_pos.le)]
    change ∫⁻ w, (1 / (N : ℝ≥0∞)) *
        ∑ k : Fin N, ENNReal.ofReal (g_ord k w + ∑ i : Fin M, g_hold i k w) ∂P.demandLaw = _
    simp_rw [hpt]
    rw [← ofReal_integral_eq_lintegral_ofReal hF_int (Eventually.of_forall hF_nn)]
    congr 1
    dsimp only [F]
    rw [integral_const_mul, MeasureTheory.integral_finsetSum (Finset.range N)
      (f := fun k a ↦ g_ord k a + ∑ i : Fin M, g_hold i k a) (fun k _ ↦
      (hg_ord_int k).add (MeasureTheory.integrable_finsetSum Finset.univ fun i _ ↦
        hg_hold_int i k))]
    have hsplit : ∀ k ∈ Finset.range N,
        ∫ w, (g_ord k w + ∑ i : Fin M, g_hold i k w) ∂P.demandLaw =
          (∫ w, g_ord k w ∂P.demandLaw) + ∑ i : Fin M, ∫ w, g_hold i k w ∂P.demandLaw :=
      fun k _ ↦ by
        rw [integral_add (hg_ord_int k)
            (MeasureTheory.integrable_finsetSum Finset.univ fun i _ ↦ hg_hold_int i k),
          MeasureTheory.integral_finsetSum Finset.univ (f := fun i w ↦ g_hold i k w)
            (fun i _ ↦ hg_hold_int i k)]
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, mul_add]
    congr 1
    rw [Finset.sum_comm, Finset.mul_sum]
  -- Step A: Show ∫ w, g_ord k w ∂P.demandLaw → ∫ w, P.c (∑ i, w 0 i) ∂P.demandLaw
  have hord_tend : Tendsto (fun k : ℕ ↦ ∫ w, g_ord k w ∂P.demandLaw) atTop
      (𝓝 (∫ w, P.c (∑ i : Fin M, (w 0 i : ℝ)) ∂P.demandLaw)) := by
    have h_ae_k : ∀ i : Fin M, ∀ᵐ w ∂P.demandLaw, ∃ K : ℕ, ∀ n ≥ K,
        baseStockFeedback (fun _ ↦ S i) (n + 1)
          (baseStockTraj (fun _ ↦ S i) (x₀ i) (fun t ↦ w t i) (n + 1)) = w n i := by
      intro i
      by_cases h0 : ∫ w, (w 0 i : ℝ) ∂P.demandLaw = 0
      · filter_upwards [ae_zero_demand_of_integral_zero hdem i h0] with w hw
        refine ⟨0, fun n _ ↦ ?_⟩
        rw [baseStockTraj_eq_max_of_zero_demands (S i) (x₀ i) (fun t ↦ w t i) n
          (fun j _ ↦ hw j), hw n]
        ext
        simp [baseStockFeedback_apply, Real.toNNReal_of_nonpos
          (sub_nonpos.mpr (le_max_right (x₀ i) (S i)))]
      · filter_upwards [ae_eventually_baseStockTraj_le hdem (x₀ i) (S i) i h0] with w ⟨K, hK⟩
        exact ⟨K, fun n hn ↦ by
          simpa using baseStockTraj_order_eq_prev_demand (S i) (x₀ i) (fun t ↦ w t i) hK
            (n + 1) (Nat.lt_succ_of_le hn)⟩
    have h_ae_all : ∀ᵐ w ∂P.demandLaw, ∃ K : ℕ, ∀ (n : ℕ), n ≥ K → ∀ i : Fin M,
        baseStockFeedback (fun _ ↦ S i) (n + 1)
          (baseStockTraj (fun _ ↦ S i) (x₀ i) (fun t ↦ w t i) (n + 1)) = w n i := by
      have hall := ae_all_iff.mpr h_ae_k
      filter_upwards [hall] with w hw
      choose K hK using hw
      exact ⟨Finset.univ.sup K, fun n hn i ↦ hK i n ((Finset.le_sup (Finset.mem_univ i)).trans hn)⟩
    have hdiff_zero : Tendsto (fun k : ℕ ↦
        ∫ w, (g_ord (k + 1) w - P.c (∑ i : Fin M, (w k i : ℝ))) ∂P.demandLaw) atTop (𝓝 0) := by
      have hc_row_meas : ∀ k, Measurable (fun w : ℕ → Fin M → ℝ≥0 ↦
          P.c (∑ i : Fin M, (w k i : ℝ))) := fun k ↦
        hc_meas.comp (Finset.measurable_sum Finset.univ fun i _ ↦
          NNReal.continuous_coe.measurable.comp (measurable_coord_demand k i))
      have h_row_le : ∀ k, ∀ᵐ w ∂P.demandLaw,
          P.c (∑ i : Fin M, (w k i : ℝ)) ≤ max 0 C_ord := fun k ↦ by
        filter_upwards [hB_ae] with w hw
        have hsum_le : ∑ i : Fin M, (w k i : ℝ) ≤ R_ord :=
          Finset.sum_le_sum fun i _ ↦ (hw k i).trans (le_add_of_nonneg_left (le_max_left 0 _))
        exact (hC_ord _ ⟨Finset.sum_nonneg fun i _ ↦ NNReal.coe_nonneg _, hsum_le⟩).trans
          (le_max_right 0 C_ord)
      have hdom := tendsto_integral_of_dominated_convergence
        (F := fun k w ↦ g_ord (k + 1) w - P.c (∑ i : Fin M, (w k i : ℝ)))
        (f := fun _ ↦ (0 : ℝ)) (fun _ ↦ 2 * max 0 C_ord)
        (fun k ↦ ((hg_ord_meas (k + 1)).sub (hc_row_meas k)).aestronglyMeasurable)
        (integrable_const _)
        (fun k ↦ by
          filter_upwards [hg_ord_le (k + 1), h_row_le k] with w hw1 hw2
          rw [Real.norm_eq_abs, abs_le]
          have hnn2 : 0 ≤ P.c (∑ i : Fin M, (w k i : ℝ)) :=
            hc_nn _ (Finset.sum_nonneg fun i _ ↦ NNReal.coe_nonneg _)
          constructor <;> linarith [hg_ord_nn (k + 1) w])
        (by
          filter_upwards [h_ae_all] with w ⟨K, hK⟩
          refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨K, fun k hk ↦ ?_⟩)
          have heq : g_ord (k + 1) w = P.c (∑ i : Fin M, (w k i : ℝ)) := by
            dsimp only [g_ord]; congr 1
            exact Finset.sum_congr rfl fun i _ ↦ congrArg NNReal.toReal (hK k hk i)
          dsimp only; rw [heq, sub_self])
      simpa only [integral_zero] using hdom
    have hrow_int : ∀ k, Integrable (fun w : ℕ → Fin M → ℝ≥0 ↦
        P.c (∑ i : Fin M, (w k i : ℝ))) P.demandLaw := fun k ↦
      Integrable.of_bound (hc_meas.comp (Finset.measurable_sum Finset.univ fun i _ ↦
        NNReal.continuous_coe.measurable.comp (measurable_coord_demand k i))).aestronglyMeasurable
        (max 0 C_ord) <| by
          filter_upwards [hB_ae] with w hw
          have hnn : 0 ≤ P.c (∑ i : Fin M, (w k i : ℝ)) :=
            hc_nn _ (Finset.sum_nonneg fun i _ ↦ NNReal.coe_nonneg _)
          have hsum_le : ∑ i : Fin M, (w k i : ℝ) ≤ R_ord :=
            Finset.sum_le_sum fun i _ ↦ (hw k i).trans (le_add_of_nonneg_left (le_max_left 0 _))
          rw [Real.norm_of_nonneg hnn]
          exact (hC_ord _ ⟨Finset.sum_nonneg fun i _ ↦ NNReal.coe_nonneg _, hsum_le⟩).trans
            (le_max_right 0 C_ord)
    have hrow_eq : ∀ k, ∫ w, P.c (∑ i : Fin M, (w k i : ℝ)) ∂P.demandLaw =
        ∫ w, P.c (∑ i : Fin M, (w 0 i : ℝ)) ∂P.demandLaw := fun k ↦ by
      have hφ : Measurable (fun v : Fin M → ℝ≥0 ↦ P.c (∑ i : Fin M, (v i : ℝ))) :=
        hc_meas.comp (Finset.measurable_sum Finset.univ fun i _ ↦
          NNReal.continuous_coe.measurable.comp (measurable_pi_apply i))
      exact ((identDistrib_row_of_iid hdem k).comp hφ).integral_eq
    have hshift : Tendsto (fun k : ℕ ↦ ∫ w, g_ord (k + 1) w ∂P.demandLaw) atTop
        (𝓝 (∫ w, P.c (∑ i : Fin M, (w 0 i : ℝ)) ∂P.demandLaw)) := by
      have h1 := hdiff_zero.add_const (∫ w, P.c (∑ i : Fin M, (w 0 i : ℝ)) ∂P.demandLaw)
      rw [zero_add] at h1
      refine h1.congr fun k ↦ ?_
      rw [integral_sub (hg_ord_int (k + 1)) (hrow_int k), hrow_eq k, sub_add_cancel]
    exact (tendsto_add_atTop_iff_nat 1).mp hshift
  -- Step B: For each location i, show ∫ w, g_hold i k w ∂P.demandLaw → target holding cost
  have hhold_tend : ∀ i : Fin M, Tendsto (fun k : ℕ ↦ ∫ w, g_hold i k w ∂P.demandLaw) atTop
      (𝓝 (if (∫ w, (w 0 i : ℝ) ∂P.demandLaw) = 0 then P.r i (max (x₀ i) (S i))
        else expectedHoldingCost (P.r i) (P.demandLaw.map (fun w ↦ w 0 i)) (S i))) := by
    intro i
    by_cases h0 : ∫ w, (w 0 i : ℝ) ∂P.demandLaw = 0
    · simp only [h0, ↓reduceIte]
      have hconst : ∀ k : ℕ, ∫ w, g_hold i k w ∂P.demandLaw = P.r i (max (x₀ i) (S i)) := by
        intro k
        have hae : (fun w ↦ g_hold i k w) =ᵐ[P.demandLaw] fun _ ↦ P.r i (max (x₀ i) (S i)) := by
          filter_upwards [ae_zero_demand_of_integral_zero hdem i h0] with w hw
          dsimp only [g_hold]
          rw [baseStockTraj_eq_max_of_zero_demands (S i) (x₀ i) (fun t ↦ w t i) k
            (fun j _ ↦ hw j)]
        rw [integral_congr_ae hae, integral_const, measureReal_def, measure_univ,
          ENNReal.toReal_one, one_smul]
      simp_rw [hconst]; exact tendsto_const_nhds
    · simp only [h0, ↓reduceIte]
      have htarget_int : ∀ k, Integrable (fun w : ℕ → Fin M → ℝ≥0 ↦
          P.r i (S i - (w k i : ℝ))) P.demandLaw := fun k ↦ by
        obtain ⟨C_S, hC_S⟩ := (hr i).bddAbove_Icc (S i - B) (S i)
        refine Integrable.of_bound ((hr i).measurable.comp (measurable_const.sub
          (NNReal.continuous_coe.measurable.comp
            (measurable_coord_demand k i)))).aestronglyMeasurable (max 0 C_S) ?_
        filter_upwards [hB_ae] with w hw
        rw [Real.norm_of_nonneg ((isRegularHoldingCost_iff.mp (hr i)).1 _)]
        exact (hC_S _ ⟨by linarith [hw k i], sub_le_self _ (w k i).coe_nonneg⟩).trans
          (le_max_right 0 C_S)
      have htarget_eq : ∀ k, ∫ w, P.r i (S i - (w k i : ℝ)) ∂P.demandLaw =
          expectedHoldingCost (P.r i) (P.demandLaw.map (fun w ↦ w 0 i)) (S i) := fun k ↦ by
        have hφ : Measurable (fun v : ℝ≥0 ↦ P.r i (S i - (v : ℝ))) :=
          (hr i).measurable.comp (measurable_const.sub NNReal.continuous_coe.measurable)
        have hid : ∫ w, P.r i (S i - (w k i : ℝ)) ∂P.demandLaw =
            ∫ w, P.r i (S i - (w 0 i : ℝ)) ∂P.demandLaw :=
          ((hdem.identDistrib k i).comp hφ).integral_eq
        rw [hid, expectedHoldingCost_apply,
          integral_map (measurable_coord_demand 0 i).aemeasurable hφ.aestronglyMeasurable]
      obtain ⟨C_S, hC_S⟩ := (hr i).bddAbove_Icc (S i - B) (S i)
      have hdiff_zero : Tendsto (fun k : ℕ ↦
          ∫ w, (g_hold i k w - P.r i (S i - (w k i : ℝ))) ∂P.demandLaw) atTop (𝓝 0) := by
        have hdom := tendsto_integral_of_dominated_convergence
          (F := fun k w ↦ g_hold i k w - P.r i (S i - (w k i : ℝ)))
          (f := fun _ ↦ (0 : ℝ))
          (fun _ ↦ max 0 (C_hold i) + max 0 C_S)
          (fun k ↦ ((hg_hold_meas i k).sub ((hr i).measurable.comp (measurable_const.sub
            (NNReal.continuous_coe.measurable.comp
              (measurable_coord_demand k i))))).aestronglyMeasurable)
          (integrable_const _)
          (fun k ↦ by
            filter_upwards [hg_hold_le i k, hB_ae] with w hw1 hw2
            rw [Real.norm_eq_abs, abs_le]
            have h2 : P.r i (S i - (w k i : ℝ)) ≤ max 0 C_S :=
              (hC_S _ ⟨by linarith [hw2 k i], sub_le_self _ (w k i).coe_nonneg⟩).trans
                (le_max_right 0 C_S)
            have hnn2 : 0 ≤ P.r i (S i - (w k i : ℝ)) := (isRegularHoldingCost_iff.mp (hr i)).1 _
            constructor <;> linarith [hg_hold_nn i k w])
          (by
            filter_upwards [ae_eventually_baseStockTraj_le hdem (x₀ i) (S i) i h0] with w ⟨K, hK⟩
            refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨K, fun k hk ↦ ?_⟩)
            dsimp only [g_hold]
            rw [baseStockTraj_state_eq_sub (S i) (x₀ i) (fun t ↦ w t i) hK k hk, sub_self])
        simpa only [integral_zero] using hdom
      have h1 := hdiff_zero.add_const
        (expectedHoldingCost (P.r i) (P.demandLaw.map (fun w ↦ w 0 i)) (S i))
      rw [zero_add] at h1
      refine h1.congr fun k ↦ ?_
      rw [integral_sub (hg_hold_int i k) (htarget_int k), htarget_eq k, sub_add_cancel]
  -- Combine Cesàro averages and apply continuity of ENNReal.ofReal
  have hreal_tend : Tendsto (fun N : ℕ ↦
      ((N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, ∫ w, g_ord k w ∂P.demandLaw) +
        ∑ i : Fin M, (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, ∫ w, g_hold i k w ∂P.demandLaw)
      atTop (𝓝 (stationaryBaseStockLimit P x₀ S)) := by
    rw [stationaryBaseStockLimit_def]
    exact hord_tend.cesaro.add (tendsto_finsetSum Finset.univ fun i _ ↦
      (hhold_tend i).cesaro)
  exact (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hreal_tend).congr'
    (eventually_atTop.mpr ⟨1, fun N hN ↦ (hEq N hN).symm⟩)

/-- Exact long-run average expected cost in `ℝ≥0∞` for a decoupled stationary base-stock policy. -/
theorem expectedInfiniteCostENN_decoupledStationaryBaseStock_eq {M : ℕ}
    (P : InventoryProblem M) (x₀ S : Fin M → ℝ)
    (hc : IsRegularOrderingCost P.c) (hr : ∀ i, IsRegularHoldingCost (P.r i))
    (hdem : IsIIDBoundedDemand P.demandLaw) :
    expectedInfiniteCostENN P (decoupledStationaryBaseStockPolicy S).toCausal x₀ =
      ENNReal.ofReal (stationaryBaseStockLimit P x₀ S) := by
  rw [expectedInfiniteCostENN_def]
  exact (tendsto_expectedFiniteCostENN_decoupledStationaryBaseStock P x₀ S hc hr hdem).limsup_eq

/-- Exact real-valued long-run average expected cost for a decoupled stationary base-stock
policy. -/
theorem expectedInfiniteCost_decoupledStationaryBaseStock_eq {M : ℕ}
    (P : InventoryProblem M) (x₀ S : Fin M → ℝ)
    (hc : IsRegularOrderingCost P.c) (hr : ∀ i, IsRegularHoldingCost (P.r i))
    (hdem : IsIIDBoundedDemand P.demandLaw) :
    expectedInfiniteCost P (decoupledStationaryBaseStockPolicy S).toCausal x₀ =
      stationaryBaseStockLimit P x₀ S := by
  rw [expectedInfiniteCost_def,
    expectedInfiniteCostENN_decoupledStationaryBaseStock_eq P x₀ S hc hr hdem,
    ENNReal.toReal_ofReal (stationaryBaseStockLimit_nonneg P x₀ S hc hr)]

/-- Existence of a target vector `S* : Fin M → ℝ` simultaneously minimizing
`stationaryBaseStockLimit P x₀` over `Fin M → ℝ` and minimizing each coordinate holding term. -/
theorem exists_isMinOn_stationaryBaseStockLimit {M : ℕ} (P : InventoryProblem M)
    (x₀ : Fin M → ℝ) (hr : ∀ i, IsRegularHoldingCost (P.r i))
    (hdem : IsIIDBoundedDemand P.demandLaw) :
    ∃ S : Fin M → ℝ,
      IsMinOn (stationaryBaseStockLimit P x₀) Set.univ S ∧
      ∀ i : Fin M,
        if (∫ w, (w 0 i : ℝ) ∂P.demandLaw) = 0 then
          x₀ i ≤ S i ∧ IsMinOn (P.r i) (Set.Ici (x₀ i)) (S i)
        else
          IsMinOn (expectedHoldingCost (P.r i) (P.demandLaw.map (fun w ↦ w 0 i)))
            Set.univ (S i) := by
  obtain ⟨hprob, _, _, B, hB⟩ := isIIDBoundedDemand_iff.mp hdem
  have hcoord : ∀ i : Fin M, ∃ s : ℝ,
      if (∫ w, (w 0 i : ℝ) ∂P.demandLaw) = 0 then
        x₀ i ≤ s ∧ IsMinOn (P.r i) (Set.Ici (x₀ i)) s
      else
        IsMinOn (expectedHoldingCost (P.r i) (P.demandLaw.map (fun w ↦ w 0 i))) Set.univ s := by
    intro i
    by_cases h0 : ∫ w, (w 0 i : ℝ) ∂P.demandLaw = 0
    · obtain ⟨s, hsx, hsmin⟩ := exists_isMinOn_Ici_of_isRegularHoldingCost (hr i) (x₀ i)
      exact ⟨s, by simp [h0, hsx, hsmin]⟩
    · have hprob_i : IsProbabilityMeasure (P.demandLaw.map (fun w ↦ w 0 i)) :=
        (Measure.isProbabilityMeasure_map_iff (measurable_coord_demand 0 i).aemeasurable).mpr hprob
      have hbdd_i : ∃ B' : ℝ, ∀ᵐ v : ℝ≥0 ∂(P.demandLaw.map (fun w ↦ w 0 i)), (v : ℝ) ≤ B' := by
        refine ⟨B, ?_⟩
        have hms : MeasurableSet {v : ℝ≥0 | (v : ℝ) ≤ B} :=
          measurableSet_le NNReal.continuous_coe.measurable measurable_const
        exact (ae_map_iff (measurable_coord_demand 0 i).aemeasurable hms).mpr (hB 0 i)
      obtain ⟨s, hsmin⟩ := exists_isMinOn_expectedHoldingCost (hr i) hbdd_i
      exact ⟨s, by simp [h0, hsmin]⟩
  choose S hS using hcoord
  refine ⟨S, fun T _ ↦ ?_, hS⟩
  change stationaryBaseStockLimit P x₀ S ≤ stationaryBaseStockLimit P x₀ T
  rw [stationaryBaseStockLimit_def, stationaryBaseStockLimit_def]
  refine add_le_add le_rfl (Finset.sum_le_sum fun i _ ↦ ?_)
  have hi := hS i
  by_cases h0 : ∫ w, (w 0 i : ℝ) ∂P.demandLaw = 0
  · simp only [h0, ↓reduceIte] at hi ⊢
    rw [max_eq_right hi.1]
    exact hi.2 (le_max_left (x₀ i) (T i))
  · simp only [h0, ↓reduceIte] at hi ⊢
    exact hi (Set.mem_univ (T i))

end StationaryBaseStockLimit

end Optimization.InventoryControl
