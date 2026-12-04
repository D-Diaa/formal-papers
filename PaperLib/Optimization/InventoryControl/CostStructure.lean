module

public import PaperLib.Optimization.InventoryControl.Model
public import Mathlib.Probability.ProductMeasure

import Mathlib.Analysis.Convex.Slope
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Order.Filter.ENNReal
import Mathlib.Probability.Independence.InfinitePi

/-!
# Stochastic Multi-Location Inventory Control: Expected Costs and Structural Bounds

Expected finite-horizon and long-run average costs for multi-location stochastic inventory
control problems (`Optimization.InventoryControl.InventoryProblem`), together with
monotonicity, scaling, subadditive/linear decoupling, and exact finite-horizon linear cost
transformations.

## Main declarations

- `Optimization.InventoryControl.stageCostENN`, `finiteAvgCostENN`, `expectedFiniteCostENN`,
  `expectedFiniteCost`, `expectedInfiniteCostENN`, `expectedInfiniteCost`.
- `Optimization.InventoryControl.expectedFiniteCostENN_congr_policy`,
  `expectedInfiniteCostENN_congr_policy`, `expectedFiniteCostENN_mono_ordering`,
  `expectedInfiniteCostENN_mono_ordering`, `expectedFiniteCostENN_le_mul_of_ordering_le`,
  `expectedInfiniteCostENN_le_mul_of_ordering_le`.
- `Optimization.InventoryControl.expectedFiniteCostENN_decoupled_of_subadditive`,
  `expectedInfiniteCostENN_decoupled_of_subadditive`,
  `expectedFiniteCostENN_decoupled_eq_sum_of_linear`.
- `Optimization.InventoryControl.expectedFiniteCost_add_linear`,
  `expectedFiniteCost_costTransform`.
-/

public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology

namespace Optimization.InventoryControl

/-! ### 1. Stage costs, finite-horizon average costs, and long-run average costs -/

section ExpectedCosts

/-- One-period stage cost in `ℝ≥0∞` at period `k`. -/
noncomputable def stageCostENN {M : ℕ} (P : InventoryProblem M) (x₀ : Fin M → ℝ)
    (k : ℕ) (u : Fin (k + 1) → Fin M → ℝ≥0) (w : ℕ → Fin M → ℝ≥0) : ℝ≥0∞ :=
  ENNReal.ofReal
    (P.c (∑ i, (u (Fin.last k) i : ℝ)) +
      ∑ i, P.r i (invState x₀ k (Fin.init u) w i + (u (Fin.last k) i : ℝ) - (w k i : ℝ)))

lemma stageCostENN_def {M : ℕ} (P : InventoryProblem M) (x₀ : Fin M → ℝ)
    (k : ℕ) (u : Fin (k + 1) → Fin M → ℝ≥0) (w : ℕ → Fin M → ℝ≥0) :
    stageCostENN P x₀ k u w =
      ENNReal.ofReal
        (P.c (∑ i, (u (Fin.last k) i : ℝ)) +
          ∑ i, P.r i (invState x₀ k (Fin.init u) w i +
            (u (Fin.last k) i : ℝ) - (w k i : ℝ))) := by rfl

/-- Equivalent expression of `stageCostENN` using `invState x₀ (k + 1) u w`. -/
lemma stageCostENN_eq_ofReal_invState {M : ℕ} (P : InventoryProblem M) (x₀ : Fin M → ℝ)
    (k : ℕ) (u : Fin (k + 1) → Fin M → ℝ≥0) (w : ℕ → Fin M → ℝ≥0) :
    stageCostENN P x₀ k u w =
      ENNReal.ofReal
        (P.c (∑ i, (u (Fin.last k) i : ℝ)) + ∑ i, P.r i (invState x₀ (k + 1) u w i)) := by
  simp only [stageCostENN, invState_succ_init]

/-- Joint measurability of `stageCostENN` in `(u, w)` when `P.c`, `P.r` are measurable. -/
@[fun_prop]
lemma measurable_stageCostENN {M : ℕ} (P : InventoryProblem M) (x₀ : Fin M → ℝ)
    (k : ℕ) (hc : Measurable P.c) (hr : ∀ i, Measurable (P.r i)) :
    Measurable (fun p : (Fin (k + 1) → Fin M → ℝ≥0) × (ℕ → Fin M → ℝ≥0) ↦
      stageCostENN P x₀ k p.1 p.2) := by
  simp_rw [stageCostENN_eq_ofReal_invState]
  refine ENNReal.measurable_ofReal.comp ((hc.comp ?_).add
    (Finset.measurable_sum Finset.univ fun i _ ↦ (hr i).comp ?_))
  · exact Finset.measurable_sum Finset.univ fun i _ ↦
      NNReal.continuous_coe.measurable.comp
        ((measurable_pi_apply i).comp ((measurable_pi_apply (Fin.last k)).comp measurable_fst))
  · exact (measurable_pi_apply i).comp (measurable_invState.comp
      (measurable_const.prodMk (measurable_fst.prodMk measurable_snd)))

/-- `N`-period average cost in `ℝ≥0∞` along order trajectory `u` and demand path `w`. -/
noncomputable def finiteAvgCostENN {M : ℕ} (P : InventoryProblem M) (x₀ : Fin M → ℝ)
    (N : ℕ) (u : Fin N → Fin M → ℝ≥0) (w : ℕ → Fin M → ℝ≥0) : ℝ≥0∞ :=
  (1 / (N : ℝ≥0∞)) *
    ∑ k : Fin N, stageCostENN P x₀ k (fun j ↦ u (Fin.castLE k.isLt j)) w

lemma finiteAvgCostENN_def {M : ℕ} (P : InventoryProblem M) (x₀ : Fin M → ℝ)
    (N : ℕ) (u : Fin N → Fin M → ℝ≥0) (w : ℕ → Fin M → ℝ≥0) :
    finiteAvgCostENN P x₀ N u w =
      (1 / (N : ℝ≥0∞)) *
        ∑ k : Fin N, stageCostENN P x₀ k (fun j ↦ u (Fin.castLE k.isLt j)) w := by rfl

@[simp, grind =]
lemma finiteAvgCostENN_zero {M : ℕ} (P : InventoryProblem M) (x₀ : Fin M → ℝ)
    (u : Fin 0 → Fin M → ℝ≥0) (w : ℕ → Fin M → ℝ≥0) :
    finiteAvgCostENN P x₀ 0 u w = 0 := by simp [finiteAvgCostENN]

/-- Joint measurability of `finiteAvgCostENN` in `(u, w)` when `P.c`, `P.r` are measurable. -/
@[fun_prop]
lemma measurable_finiteAvgCostENN {M : ℕ} (P : InventoryProblem M) (x₀ : Fin M → ℝ)
    (N : ℕ) (hc : Measurable P.c) (hr : ∀ i, Measurable (P.r i)) :
    Measurable (fun p : (Fin N → Fin M → ℝ≥0) × (ℕ → Fin M → ℝ≥0) ↦
      finiteAvgCostENN P x₀ N p.1 p.2) := by
  refine Measurable.const_mul (Finset.measurable_sum Finset.univ fun k _ ↦ ?_) _
  have hprefix : Measurable (fun u : Fin N → Fin M → ℝ≥0 ↦
      fun j : Fin ((k : ℕ) + 1) ↦ u (Fin.castLE k.isLt j)) :=
    measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (Fin.castLE k.isLt j)
  exact (measurable_stageCostENN P x₀ k hc hr).comp (hprefix.prodMap measurable_id)

/-- Expected `N`-period average cost in `ℝ≥0∞` under causal policy `π` from `x₀`. -/
noncomputable def expectedFiniteCostENN {M : ℕ} (P : InventoryProblem M)
    (π : CausalPolicy M) [∀ k, IsMarkovKernel (π k)] (x₀ : Fin M → ℝ) (N : ℕ) : ℝ≥0∞ :=
  ∫⁻ w, ∫⁻ u, finiteAvgCostENN P x₀ N u w ∂(rolloutKernel π x₀ N w) ∂P.demandLaw

lemma expectedFiniteCostENN_def {M : ℕ} (P : InventoryProblem M)
    (π : CausalPolicy M) [∀ k, IsMarkovKernel (π k)] (x₀ : Fin M → ℝ) (N : ℕ) :
    expectedFiniteCostENN P π x₀ N =
      ∫⁻ w, ∫⁻ u, finiteAvgCostENN P x₀ N u w ∂(rolloutKernel π x₀ N w) ∂P.demandLaw := by rfl

@[simp, grind =]
lemma expectedFiniteCostENN_zero {M : ℕ} (P : InventoryProblem M)
    (π : CausalPolicy M) [∀ k, IsMarkovKernel (π k)] (x₀ : Fin M → ℝ) :
    expectedFiniteCostENN P π x₀ 0 = 0 := by simp [expectedFiniteCostENN]

/-- Congruence of `expectedFiniteCostENN` under equal causal policies. -/
lemma expectedFiniteCostENN_congr_policy {M : ℕ} (P : InventoryProblem M)
    {π₁ π₂ : CausalPolicy M} [∀ k, IsMarkovKernel (π₁ k)] [∀ k, IsMarkovKernel (π₂ k)]
    (h : π₁ = π₂) (x₀ : Fin M → ℝ) (N : ℕ) :
    expectedFiniteCostENN P π₁ x₀ N = expectedFiniteCostENN P π₂ x₀ N := by
  simp_rw [expectedFiniteCostENN_def, rolloutKernel_congr h x₀ N]

/-- Real-valued expected `N`-period average cost. -/
noncomputable def expectedFiniteCost {M : ℕ} (P : InventoryProblem M)
    (π : CausalPolicy M) [∀ k, IsMarkovKernel (π k)] (x₀ : Fin M → ℝ) (N : ℕ) : ℝ :=
  (expectedFiniteCostENN P π x₀ N).toReal

lemma expectedFiniteCost_def {M : ℕ} (P : InventoryProblem M)
    (π : CausalPolicy M) [∀ k, IsMarkovKernel (π k)] (x₀ : Fin M → ℝ) (N : ℕ) :
    expectedFiniteCost P π x₀ N = (expectedFiniteCostENN P π x₀ N).toReal := by rfl

@[simp, grind =]
lemma expectedFiniteCost_zero {M : ℕ} (P : InventoryProblem M)
    (π : CausalPolicy M) [∀ k, IsMarkovKernel (π k)] (x₀ : Fin M → ℝ) :
    expectedFiniteCost P π x₀ 0 = 0 := by simp [expectedFiniteCost]

lemma expectedFiniteCost_nonneg {M : ℕ} (P : InventoryProblem M)
    (π : CausalPolicy M) [∀ k, IsMarkovKernel (π k)] (x₀ : Fin M → ℝ) (N : ℕ) :
    0 ≤ expectedFiniteCost P π x₀ N := ENNReal.toReal_nonneg

/-- Long-run average expected cost in `ℝ≥0∞` under causal policy `π` from `x₀`. -/
noncomputable def expectedInfiniteCostENN {M : ℕ} (P : InventoryProblem M)
    (π : CausalPolicy M) [∀ k, IsMarkovKernel (π k)] (x₀ : Fin M → ℝ) : ℝ≥0∞ :=
  Filter.limsup (expectedFiniteCostENN P π x₀) Filter.atTop

lemma expectedInfiniteCostENN_def {M : ℕ} (P : InventoryProblem M)
    (π : CausalPolicy M) [∀ k, IsMarkovKernel (π k)] (x₀ : Fin M → ℝ) :
    expectedInfiniteCostENN P π x₀ =
      Filter.limsup (expectedFiniteCostENN P π x₀) Filter.atTop := by rfl

/-- Congruence of `expectedInfiniteCostENN` under equal causal policies. -/
lemma expectedInfiniteCostENN_congr_policy {M : ℕ} (P : InventoryProblem M)
    {π₁ π₂ : CausalPolicy M} [∀ k, IsMarkovKernel (π₁ k)] [∀ k, IsMarkovKernel (π₂ k)]
    (h : π₁ = π₂) (x₀ : Fin M → ℝ) :
    expectedInfiniteCostENN P π₁ x₀ = expectedInfiniteCostENN P π₂ x₀ := by
  rw [expectedInfiniteCostENN_def, expectedInfiniteCostENN_def]
  congr 1; funext N
  exact expectedFiniteCostENN_congr_policy P h x₀ N

/-- Real-valued long-run average expected cost. -/
noncomputable def expectedInfiniteCost {M : ℕ} (P : InventoryProblem M)
    (π : CausalPolicy M) [∀ k, IsMarkovKernel (π k)] (x₀ : Fin M → ℝ) : ℝ :=
  (expectedInfiniteCostENN P π x₀).toReal

lemma expectedInfiniteCost_def {M : ℕ} (P : InventoryProblem M)
    (π : CausalPolicy M) [∀ k, IsMarkovKernel (π k)] (x₀ : Fin M → ℝ) :
    expectedInfiniteCost P π x₀ = (expectedInfiniteCostENN P π x₀).toReal := by rfl

lemma expectedInfiniteCost_nonneg {M : ℕ} (P : InventoryProblem M)
    (π : CausalPolicy M) [∀ k, IsMarkovKernel (π k)] (x₀ : Fin M → ℝ) :
    0 ≤ expectedInfiniteCost P π x₀ := ENNReal.toReal_nonneg

end ExpectedCosts

/-! ### 2. Monotonicity, scaling, and decoupling bounds -/

section MonotonicityAndDecoupling

/-- Monotonicity of finite-horizon expected cost under pointwise ordering of `c`. -/
theorem expectedFiniteCostENN_mono_ordering {M : ℕ} (P₁ P₂ : InventoryProblem M)
    (π : CausalPolicy M) [∀ k, IsMarkovKernel (π k)] (x₀ : Fin M → ℝ) (N : ℕ)
    (hc : ∀ z ≥ 0, P₁.c z ≤ P₂.c z) (hr : P₁.r = P₂.r)
    (hd : P₁.demandLaw = P₂.demandLaw) :
    expectedFiniteCostENN P₁ π x₀ N ≤ expectedFiniteCostENN P₂ π x₀ N := by
  rw [expectedFiniteCostENN_def, expectedFiniteCostENN_def, hd]
  refine lintegral_mono fun w ↦ lintegral_mono fun u ↦ ?_
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ ?_) (by positivity)
  refine ENNReal.ofReal_le_ofReal ?_
  have hz : 0 ≤ ∑ i : Fin M, (u (Fin.castLE k.isLt (Fin.last k)) i : ℝ) :=
    Finset.sum_nonneg fun i _ ↦ NNReal.coe_nonneg _
  dsimp only [stageCostENN]; rw [hr]; gcongr; exact hc _ hz

/-- Monotonicity of long-run average expected cost under pointwise ordering of `c`. -/
theorem expectedInfiniteCostENN_mono_ordering {M : ℕ} (P₁ P₂ : InventoryProblem M)
    (π : CausalPolicy M) [∀ k, IsMarkovKernel (π k)] (x₀ : Fin M → ℝ)
    (hc : ∀ z ≥ 0, P₁.c z ≤ P₂.c z) (hr : P₁.r = P₂.r)
    (hd : P₁.demandLaw = P₂.demandLaw) :
    expectedInfiniteCostENN P₁ π x₀ ≤ expectedInfiniteCostENN P₂ π x₀ :=
  Filter.limsup_le_limsup (Filter.Eventually.of_forall fun N ↦
    expectedFiniteCostENN_mono_ordering P₁ P₂ π x₀ N hc hr hd)

/-- Scaling comparison on finite horizons: if `P₁.c z ≤ ρ * P₂.c z` with `1 ≤ ρ` and
nonnegative holding costs, then `expectedFiniteCostENN P₁ ≤ ofReal ρ * expectedFiniteCostENN P₂`.
-/
theorem expectedFiniteCostENN_le_mul_of_ordering_le {M : ℕ} (P₁ P₂ : InventoryProblem M)
    (π : CausalPolicy M) [∀ k, IsMarkovKernel (π k)] (x₀ : Fin M → ℝ) (N : ℕ)
    {ρ : ℝ} (hρ : 1 ≤ ρ) (hc : ∀ z ≥ 0, P₁.c z ≤ ρ * P₂.c z)
    (hr : P₁.r = P₂.r) (hr_nn : ∀ i z, 0 ≤ P₂.r i z) (hd : P₁.demandLaw = P₂.demandLaw) :
    expectedFiniteCostENN P₁ π x₀ N ≤ ENNReal.ofReal ρ * expectedFiniteCostENN P₂ π x₀ N := by
  have hρ0 : 0 ≤ ρ := zero_le_one.trans hρ
  rw [expectedFiniteCostENN_def, expectedFiniteCostENN_def, hd, ← lintegral_const_mul' _ _
    ENNReal.ofReal_ne_top]
  refine lintegral_mono fun w ↦ ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun u ↦ ?_
  rw [finiteAvgCostENN_def, finiteAvgCostENN_def, ← mul_assoc, mul_comm (ENNReal.ofReal ρ),
    mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ zero_le
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  rw [stageCostENN_eq_ofReal_invState, stageCostENN_eq_ofReal_invState,
    ← ENNReal.ofReal_mul hρ0]
  refine ENNReal.ofReal_le_ofReal ?_
  have hz : 0 ≤ ∑ i : Fin M, (u (Fin.castLE k.isLt (Fin.last k)) i : ℝ) :=
    Finset.sum_nonneg fun i _ ↦ NNReal.coe_nonneg _
  have hrsum : 0 ≤ ∑ i : Fin M, P₂.r i (invState x₀ ((k : ℕ) + 1)
      (fun j ↦ u (Fin.castLE k.isLt j)) w i) :=
    Finset.sum_nonneg fun i _ ↦ hr_nn i _
  rw [hr, mul_add]
  exact add_le_add (hc _ hz) (le_mul_of_one_le_left hrsum hρ)

/-- Scaling comparison on long-run average costs when `P₁.c z ≤ ρ * P₂.c z` with `1 ≤ ρ`. -/
theorem expectedInfiniteCostENN_le_mul_of_ordering_le {M : ℕ} (P₁ P₂ : InventoryProblem M)
    (π : CausalPolicy M) [∀ k, IsMarkovKernel (π k)] (x₀ : Fin M → ℝ)
    {ρ : ℝ} (hρ : 1 ≤ ρ) (hc : ∀ z ≥ 0, P₁.c z ≤ ρ * P₂.c z)
    (hr : P₁.r = P₂.r) (hr_nn : ∀ i z, 0 ≤ P₂.r i z) (hd : P₁.demandLaw = P₂.demandLaw) :
    expectedInfiniteCostENN P₁ π x₀ ≤ ENNReal.ofReal ρ * expectedInfiniteCostENN P₂ π x₀ := by
  have h1 : expectedInfiniteCostENN P₁ π x₀ ≤
      Filter.limsup (fun N ↦ ENNReal.ofReal ρ * expectedFiniteCostENN P₂ π x₀ N) Filter.atTop :=
    Filter.limsup_le_limsup (Filter.Eventually.of_forall fun N ↦
      expectedFiniteCostENN_le_mul_of_ordering_le P₁ P₂ π x₀ N hρ hc hr hr_nn hd)
  refine h1.trans ?_
  rw [expectedInfiniteCostENN_def]
  have hpos : ENNReal.ofReal ρ ≠ 0 := (ENNReal.ofReal_pos.mpr (zero_lt_one.trans_le hρ)).ne'
  exact (ENNReal.limsup_const_mul_of_ne_top ENNReal.ofReal_ne_top).le

private lemma castLE_last {N : ℕ} (k : Fin N) :
    Fin.castLE k.isLt (Fin.last k) = k := by ext; simp

private lemma init_castLE {N : ℕ} {α : Type*} (u : Fin N → α) (k : Fin N) :
    Fin.init (fun j : Fin ((k : ℕ) + 1) ↦ u (Fin.castLE k.isLt j)) =
      fun j : Fin k ↦ u (Fin.castLE (Nat.le_of_lt k.isLt) j) := by
  ext j; simp [Fin.init_def]

private lemma measurable_projW_cost {M : ℕ} (i : Fin M) :
    Measurable (fun (w : ℕ → Fin M → ℝ≥0) (k : ℕ) (_ : Fin 1) ↦ w k i) :=
  measurable_pi_iff.mpr fun k ↦ measurable_pi_iff.mpr fun _ ↦
    (measurable_pi_apply i).comp (measurable_pi_apply k)

private lemma stageCostENN_loc_arg {M : ℕ} (P : InventoryProblem M) (x₀ : Fin M → ℝ)
    (k : ℕ) (u : Fin (k + 1) → Fin M → ℝ≥0) (w : ℕ → Fin M → ℝ≥0) (i : Fin M) :
    stageCostENN (P.loc i) (fun _ ↦ x₀ i) k (fun j _ ↦ u j i) (fun t _ ↦ w t i) =
      ENNReal.ofReal
        (P.c (u (Fin.last k) i : ℝ) +
          P.r i (invState x₀ k (Fin.init u) w i + (u (Fin.last k) i : ℝ) - (w k i : ℝ))) := by
  simp only [stageCostENN, InventoryProblem.loc_c, InventoryProblem.loc_r,
    Fintype.sum_unique, Fin.default_eq_zero]
  have hinv : invState (fun _ : Fin 1 ↦ x₀ i) k
      (Fin.init (fun (j : Fin (k + 1)) (_ : Fin 1) ↦ u j i)) (fun t _ ↦ w t i) 0 =
      invState x₀ k (Fin.init u) w i := by simp [invState_apply, Fin.init_def]
  rw [hinv]

private lemma sum_lintegral_kernel_map {M N : ℕ}
    (μ : Measure (ℕ → Fin M → ℝ≥0))
    (κ : Kernel (ℕ → Fin M → ℝ≥0) (Fin N → Fin M → ℝ≥0)) [IsSFiniteKernel κ]
    (κloc : Fin M → Kernel (ℕ → Fin 1 → ℝ≥0) (Fin N → Fin 1 → ℝ≥0))
    [∀ i, IsSFiniteKernel (κloc i)]
    (hmap : ∀ i w, (κ w).map (fun u j (_ : Fin 1) ↦ u j i) = κloc i (fun t _ ↦ w t i))
    (F : Fin M → (Fin N → Fin 1 → ℝ≥0) × (ℕ → Fin 1 → ℝ≥0) → ℝ≥0∞)
    (hF : ∀ i, Measurable (F i)) :
    ∫⁻ w, ∫⁻ u, ∑ i : Fin M, F i (fun j _ ↦ u j i, fun t _ ↦ w t i) ∂(κ w) ∂μ =
      ∑ i : Fin M, ∫⁻ w', ∫⁻ u', F i (u', w') ∂(κloc i w')
        ∂(μ.map (fun w t _ ↦ w t i)) := by
  have hprojU : ∀ i : Fin M,
      Measurable (fun u : Fin N → Fin M → ℝ≥0 ↦ fun j (_ : Fin 1) ↦ u j i) := fun i ↦
    measurable_pi_iff.mpr fun j ↦ measurable_pi_iff.mpr fun _ ↦
      (measurable_pi_apply i).comp (measurable_pi_apply j)
  have hm_outer : ∀ i : Fin M, Measurable (fun w : ℕ → Fin M → ℝ≥0 ↦
      ∫⁻ u, F i (fun j _ ↦ u j i, fun t _ ↦ w t i) ∂(κ w)) := fun i ↦
    ((hF i).comp (((hprojU i).comp measurable_snd).prodMk
      ((measurable_projW_cost i).comp measurable_fst))).lintegral_kernel_prod_right'
  have hsum1 : ∀ w : ℕ → Fin M → ℝ≥0,
      ∫⁻ u, ∑ i : Fin M, F i (fun j _ ↦ u j i, fun t _ ↦ w t i) ∂(κ w) =
        ∑ i : Fin M, ∫⁻ u, F i (fun j _ ↦ u j i, fun t _ ↦ w t i) ∂(κ w) := fun w ↦
    lintegral_finsetSum Finset.univ fun i _ ↦ (hF i).comp ((hprojU i).prodMk measurable_const)
  simp_rw [hsum1]
  rw [lintegral_finsetSum Finset.univ fun i _ ↦ hm_outer i]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hstep1 : ∀ w : ℕ → Fin M → ℝ≥0,
      ∫⁻ u, F i (fun j _ ↦ u j i, fun t _ ↦ w t i) ∂(κ w) =
        ∫⁻ u', F i (u', fun t _ ↦ w t i) ∂(κloc i (fun t _ ↦ w t i)) := fun w ↦ by
    have hg : Measurable (fun u' : Fin N → Fin 1 → ℝ≥0 ↦ F i (u', fun t _ ↦ w t i)) :=
      (hF i).comp (measurable_id.prodMk measurable_const)
    rw [← hmap i w, MeasureTheory.lintegral_map hg (hprojU i)]
  simp_rw [hstep1]
  have hm_w' : Measurable (fun w' : ℕ → Fin 1 → ℝ≥0 ↦
      ∫⁻ u', F i (u', w') ∂(κloc i w')) :=
    ((hF i).comp (measurable_snd.prodMk measurable_fst)).lintegral_kernel_prod_right'
  rw [MeasureTheory.lintegral_map hm_w' (measurable_projW_cost i)]

private lemma expectedFiniteCostENN_decoupled_sum_eq {M : ℕ} (P : InventoryProblem M)
    (πloc : Fin M → SingleMarkovPolicy) [∀ i k, IsMarkovKernel (πloc i k)]
    (x₀ : Fin M → ℝ) (N : ℕ)
    (hc_meas : Measurable P.c) (hr_meas : ∀ i, Measurable (P.r i)) :
    ∫⁻ w, ∫⁻ u, ∑ i : Fin M,
        finiteAvgCostENN (P.loc i) (fun _ ↦ x₀ i) N (fun j _ ↦ u j i) (fun t _ ↦ w t i)
        ∂(rolloutKernel (decoupledPolicy πloc).toCausal x₀ N w) ∂P.demandLaw =
      ∑ i : Fin M, expectedFiniteCostENN (P.loc i) (πloc i).toMulti.toCausal
        (fun _ ↦ x₀ i) N := by
  simpa only [expectedFiniteCostENN_def, InventoryProblem.loc_demandLaw] using
    sum_lintegral_kernel_map P.demandLaw
      (rolloutKernel (decoupledPolicy πloc).toCausal x₀ N)
      (fun i ↦ rolloutKernel (πloc i).toMulti.toCausal (fun _ ↦ x₀ i) N)
      (fun i w ↦ rolloutKernel_decoupled_map πloc x₀ i N w)
      (fun i p ↦ finiteAvgCostENN (P.loc i) (fun _ ↦ x₀ i) N p.1 p.2)
      (fun i ↦ measurable_finiteAvgCostENN (P.loc i) (fun _ ↦ x₀ i) N
        (by simpa only [InventoryProblem.loc_c] using hc_meas)
        (fun _ ↦ by simpa only [InventoryProblem.loc_r] using hr_meas i))

private lemma ennreal_ofReal_sum_le {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ENNReal.ofReal (∑ i ∈ s, f i) ≤ ∑ i ∈ s, ENNReal.ofReal (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact ENNReal.ofReal_add_le.trans (by gcongr)

private lemma ennreal_limsup_add_le {α : Type*} (f : Filter α) (u v : α → ℝ≥0∞) :
    f.limsup (u + v) ≤ f.limsup u + f.limsup v := by
  by_cases hu : f.limsup u = ⊤
  · simp [hu]
  by_cases hv : f.limsup v = ⊤
  · simp [hv]
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  have hpos : (0 : ℝ≥0∞) < (ε : ℝ≥0∞) / 2 := ENNReal.half_pos (ENNReal.coe_pos.mpr hε).ne'
  have h1 : f.limsup u < f.limsup u + (ε : ℝ≥0∞) / 2 := by
    simpa [add_zero] using ENNReal.add_lt_add_left hu hpos
  have h2 : f.limsup v < f.limsup v + (ε : ℝ≥0∞) / 2 := by
    simpa [add_zero] using ENNReal.add_lt_add_left hv hpos
  refine Filter.limsup_le_of_le (by isBoundedDefault) ?_
  filter_upwards [Filter.eventually_lt_of_limsup_lt h1,
    Filter.eventually_lt_of_limsup_lt h2] with x hx1 hx2
  calc (u + v) x = u x + v x := by rfl
    _ ≤ (f.limsup u + (ε : ℝ≥0∞) / 2) + (f.limsup v + (ε : ℝ≥0∞) / 2) :=
      add_le_add hx1.le hx2.le
    _ = f.limsup u + f.limsup v + ((ε : ℝ≥0∞) / 2 + (ε : ℝ≥0∞) / 2) := by ring
    _ = f.limsup u + f.limsup v + ε := by rw [ENNReal.add_halves]

private lemma ennreal_limsup_sum_le {ι α : Type*} (f : Filter α) [f.NeBot]
    (s : Finset ι) (g : ι → α → ℝ≥0∞) :
    f.limsup (fun a ↦ ∑ i ∈ s, g i a) ≤ ∑ i ∈ s, f.limsup (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Filter.limsup_const]
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (ennreal_limsup_add_le f (g a) (fun x ↦ ∑ i ∈ s, g i x)).trans (by gcongr)

/-- Subadditive ordering cost decoupling inequality on finite horizons. -/
theorem expectedFiniteCostENN_decoupled_of_subadditive {M : ℕ} (P : InventoryProblem M)
    (πloc : Fin M → SingleMarkovPolicy) [∀ i k, IsMarkovKernel (πloc i k)]
    (x₀ : Fin M → ℝ) (N : ℕ) (hc_meas : Measurable P.c)
    (hc_sub : ∀ u : Fin M → ℝ≥0, P.c (∑ i, (u i : ℝ)) ≤ ∑ i, P.c (u i : ℝ))
    (hr_meas : ∀ i, Measurable (P.r i)) :
    expectedFiniteCostENN P (decoupledPolicy πloc).toCausal x₀ N ≤
      ∑ i : Fin M, expectedFiniteCostENN (P.loc i) (πloc i).toMulti.toCausal
        (fun _ ↦ x₀ i) N := by
  have hpt : ∀ (w : ℕ → Fin M → ℝ≥0) (u : Fin N → Fin M → ℝ≥0),
      finiteAvgCostENN P x₀ N u w ≤
        ∑ i : Fin M, finiteAvgCostENN (P.loc i) (fun _ ↦ x₀ i) N
          (fun j _ ↦ u j i) (fun t _ ↦ w t i) := by
    intro w u
    simp only [finiteAvgCostENN, ← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc ∑ k : Fin N, stageCostENN P x₀ k (fun j ↦ u (Fin.castLE k.isLt j)) w
        ≤ ∑ k : Fin N, ∑ i : Fin M, stageCostENN (P.loc i) (fun _ ↦ x₀ i) k
              (fun j _ ↦ u (Fin.castLE k.isLt j) i) (fun t _ ↦ w t i) := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          simp_rw [stageCostENN_loc_arg, stageCostENN, castLE_last, init_castLE]
          refine (ENNReal.ofReal_le_ofReal ?_).trans (ennreal_ofReal_sum_le _ _)
          rw [Finset.sum_add_distrib]; gcongr; exact hc_sub (u k)
      _ = ∑ i : Fin M, ∑ k : Fin N, stageCostENN (P.loc i) (fun _ ↦ x₀ i) k
              (fun j _ ↦ u (Fin.castLE k.isLt j) i) (fun t _ ↦ w t i) := Finset.sum_comm
  rw [expectedFiniteCostENN_def]
  exact (lintegral_mono fun w ↦ lintegral_mono fun u ↦ hpt w u).trans_eq
    (expectedFiniteCostENN_decoupled_sum_eq P πloc x₀ N hc_meas hr_meas)

/-- Subadditive ordering cost decoupling inequality on the long-run average expected cost. -/
theorem expectedInfiniteCostENN_decoupled_of_subadditive {M : ℕ} (P : InventoryProblem M)
    (πloc : Fin M → SingleMarkovPolicy) [∀ i k, IsMarkovKernel (πloc i k)]
    (x₀ : Fin M → ℝ) (hc_meas : Measurable P.c)
    (hc_sub : ∀ u : Fin M → ℝ≥0, P.c (∑ i, (u i : ℝ)) ≤ ∑ i, P.c (u i : ℝ))
    (hr_meas : ∀ i, Measurable (P.r i)) :
    expectedInfiniteCostENN P (decoupledPolicy πloc).toCausal x₀ ≤
      ∑ i : Fin M, expectedInfiniteCostENN (P.loc i) (πloc i).toMulti.toCausal
        (fun _ ↦ x₀ i) := by
  calc expectedInfiniteCostENN P (decoupledPolicy πloc).toCausal x₀
      ≤ Filter.limsup (fun N ↦ ∑ i : Fin M,
          expectedFiniteCostENN (P.loc i) (πloc i).toMulti.toCausal (fun _ ↦ x₀ i) N)
          Filter.atTop :=
        Filter.limsup_le_limsup (Filter.Eventually.of_forall fun N ↦
          expectedFiniteCostENN_decoupled_of_subadditive P πloc x₀ N hc_meas hc_sub hr_meas)
    _ ≤ ∑ i : Fin M, expectedInfiniteCostENN (P.loc i) (πloc i).toMulti.toCausal
          (fun _ ↦ x₀ i) := ennreal_limsup_sum_le Filter.atTop Finset.univ _

/-- Under linear ordering cost `c(z) = m * z` (`0 ≤ m`) and nonnegative measurable holding
costs, finite-horizon decoupled expected cost equals the sum of single-location costs. -/
theorem expectedFiniteCostENN_decoupled_eq_sum_of_linear {M : ℕ} (P : InventoryProblem M)
    (πloc : Fin M → SingleMarkovPolicy) [∀ i k, IsMarkovKernel (πloc i k)]
    (x₀ : Fin M → ℝ) (N : ℕ) {m : ℝ} (hm : 0 ≤ m)
    (hc : ∀ z ≥ 0, P.c z = m * z) (hr_nonneg : ∀ i z, 0 ≤ P.r i z)
    (hr_meas : ∀ i, Measurable (P.r i)) :
    expectedFiniteCostENN P (decoupledPolicy πloc).toCausal x₀ N =
      ∑ i : Fin M, expectedFiniteCostENN (P.loc i) (πloc i).toMulti.toCausal
        (fun _ ↦ x₀ i) N := by
  let P_lin : InventoryProblem M := { P with c := fun z ↦ m * z }
  have hP_eq : expectedFiniteCostENN P (decoupledPolicy πloc).toCausal x₀ N =
      expectedFiniteCostENN P_lin (decoupledPolicy πloc).toCausal x₀ N := by
    rw [expectedFiniteCostENN_def, expectedFiniteCostENN_def]
    refine lintegral_congr fun w ↦ lintegral_congr fun u ↦ congrArg ((1 / (N : ℝ≥0∞)) * ·) ?_
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [stageCostENN, P_lin]
    rw [hc _ (Finset.sum_nonneg fun i _ ↦ NNReal.coe_nonneg _)]
  have hloc_eq : ∀ i : Fin M,
      expectedFiniteCostENN (P.loc i) (πloc i).toMulti.toCausal (fun _ ↦ x₀ i) N =
        expectedFiniteCostENN (P_lin.loc i) (πloc i).toMulti.toCausal (fun _ ↦ x₀ i) N := by
    intro i
    rw [expectedFiniteCostENN_def, expectedFiniteCostENN_def,
      InventoryProblem.loc_demandLaw, InventoryProblem.loc_demandLaw]
    refine lintegral_congr fun w' ↦ lintegral_congr fun u' ↦ congrArg ((1 / (N : ℝ≥0∞)) * ·) ?_
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [stageCostENN, InventoryProblem.loc_c, InventoryProblem.loc_r, P_lin]
    rw [hc _ (Finset.sum_nonneg fun j _ ↦ NNReal.coe_nonneg _)]
  rw [hP_eq]; simp_rw [hloc_eq]
  have hpt : ∀ (w : ℕ → Fin M → ℝ≥0) (u : Fin N → Fin M → ℝ≥0),
      finiteAvgCostENN P_lin x₀ N u w =
        ∑ i : Fin M, finiteAvgCostENN (P_lin.loc i) (fun _ ↦ x₀ i) N
          (fun j _ ↦ u j i) (fun t _ ↦ w t i) := by
    intro w u
    simp only [finiteAvgCostENN, ← Finset.mul_sum]
    congr 1
    calc ∑ k : Fin N, stageCostENN P_lin x₀ k (fun j ↦ u (Fin.castLE k.isLt j)) w
        = ∑ k : Fin N, ∑ i : Fin M, stageCostENN (P_lin.loc i) (fun _ ↦ x₀ i) k
              (fun j _ ↦ u (Fin.castLE k.isLt j) i) (fun t _ ↦ w t i) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          simp_rw [stageCostENN_loc_arg, stageCostENN, castLE_last, init_castLE]
          have hsum_eq : P_lin.c (∑ i, (u k i : ℝ)) +
              ∑ i, P_lin.r i (invState x₀ k (fun j ↦ u (Fin.castLE (Nat.le_of_lt k.isLt) j)) w i +
                (u k i : ℝ) - (w k i : ℝ)) =
              ∑ i : Fin M, (P_lin.c (u k i : ℝ) +
                P_lin.r i (invState x₀ k (fun j ↦ u (Fin.castLE (Nat.le_of_lt k.isLt) j)) w i +
                  (u k i : ℝ) - (w k i : ℝ))) := by
            simp only [P_lin, Finset.mul_sum, Finset.sum_add_distrib]
          rw [hsum_eq, ENNReal.ofReal_sum_of_nonneg]
          exact fun i _ ↦ add_nonneg (mul_nonneg hm (NNReal.coe_nonneg _)) (hr_nonneg i _)
      _ = ∑ i : Fin M, ∑ k : Fin N, stageCostENN (P_lin.loc i) (fun _ ↦ x₀ i) k
              (fun j _ ↦ u (Fin.castLE k.isLt j) i) (fun t _ ↦ w t i) := Finset.sum_comm
  rw [expectedFiniteCostENN_def]
  exact (lintegral_congr fun w ↦ lintegral_congr fun u ↦ hpt w u).trans
    (expectedFiniteCostENN_decoupled_sum_eq P_lin πloc x₀ N
      (measurable_const.mul measurable_id) hr_meas)

end MonotonicityAndDecoupling

/-! ### 3. Finite-horizon linear cost transformation -/

section CostTransformation

/-- General finite-horizon linear cost transformation separating `P.c(z) = P_hat.c(z) + m * z`
into `P_hat` plus expected demand and terminal-initial inventory difference. -/
theorem expectedFiniteCost_add_linear {M : ℕ} (P P_hat : InventoryProblem M)
    (π : CausalPolicy M) [∀ k, IsMarkovKernel (π k)] (x₀ : Fin M → ℝ) {N : ℕ}
    (hN : 0 < N) {m : ℝ} (hm : 0 ≤ m)
    (hc : ∀ z ≥ 0, P.c z = P_hat.c z + m * z)
    (hc_hat_nonneg : ∀ z ≥ 0, 0 ≤ P_hat.c z) (hc_hat_meas : Measurable P_hat.c)
    (hr_eq : P_hat.r = P.r) (hd_eq : P_hat.demandLaw = P.demandLaw)
    (hr_nonneg : ∀ i z, 0 ≤ P.r i z) (hr_meas : ∀ i, Measurable (P.r i))
    (hdem : IsBoundedDemandUpTo N P.demandLaw)
    (hfin : expectedFiniteCostENN P π x₀ N < ⊤) :
    expectedFiniteCost P π x₀ N =
      expectedFiniteCost P_hat π x₀ N +
        (m / (N : ℝ)) *
          ((∫ w, ∑ k : Fin N, ∑ i, (w k i : ℝ) ∂P.demandLaw) +
           (∫ p, ∑ i, (invState x₀ N p.2 p.1 i - x₀ i)
             ∂(P.demandLaw ⊗ₘ rolloutKernel π x₀ N))) := by
  obtain ⟨hprob, B_dem, hB_dem⟩ := (isBoundedDemandUpTo_iff N).mp hdem
  let μ := P.demandLaw ⊗ₘ rolloutKernel π x₀ N
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hpt : ∀ (w : ℕ → Fin M → ℝ≥0) (u : Fin N → Fin M → ℝ≥0),
      finiteAvgCostENN P x₀ N u w =
        finiteAvgCostENN P_hat x₀ N u w +
          ENNReal.ofReal ((m / (N : ℝ)) * ∑ k : Fin N, ∑ i : Fin M, (u k i : ℝ)) := by
    intro w u
    have hsum : ∑ k : Fin N, stageCostENN P x₀ k (fun j ↦ u (Fin.castLE k.isLt j)) w =
        (∑ k : Fin N, stageCostENN P_hat x₀ k (fun j ↦ u (Fin.castLE k.isLt j)) w) +
          ∑ k : Fin N, ENNReal.ofReal (m * ∑ i : Fin M, (u k i : ℝ)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hz : 0 ≤ ∑ i : Fin M, (u k i : ℝ) := Finset.sum_nonneg fun _ _ ↦ NNReal.coe_nonneg _
      have ha : 0 ≤ P_hat.c (∑ i, (u k i : ℝ)) +
          ∑ i, P_hat.r i (invState x₀ k (Fin.init (fun j ↦ u (Fin.castLE k.isLt j))) w i +
            (u k i : ℝ) - (w k i : ℝ)) :=
        add_nonneg (hc_hat_nonneg _ hz)
          (Finset.sum_nonneg fun i _ ↦ by rw [hr_eq]; exact hr_nonneg i _)
      simp only [stageCostENN, castLE_last]
      rw [hc _ hz, hr_eq]
      have hadd_r : P_hat.c (∑ i, (u k i : ℝ)) + m * ∑ i, (u k i : ℝ) +
          ∑ i, P.r i (invState x₀ k (Fin.init (fun j ↦ u (Fin.castLE k.isLt j))) w i +
            (u k i : ℝ) - (w k i : ℝ)) =
          (P_hat.c (∑ i, (u k i : ℝ)) +
            ∑ i, P.r i (invState x₀ k (Fin.init (fun j ↦ u (Fin.castLE k.isLt j))) w i +
              (u k i : ℝ) - (w k i : ℝ))) + m * ∑ i, (u k i : ℝ) := by ring
      rw [hadd_r, ENNReal.ofReal_add (by simpa [hr_eq] using ha) (mul_nonneg hm hz)]
    simp only [finiteAvgCostENN, hsum, mul_add]
    congr 1
    have hord : ∑ k : Fin N, ENNReal.ofReal (m * ∑ i : Fin M, (u k i : ℝ)) =
        ENNReal.ofReal (m * ∑ k : Fin N, ∑ i : Fin M, (u k i : ℝ)) := by
      rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg]
      exact fun _ _ ↦ mul_nonneg hm (Finset.sum_nonneg fun _ _ ↦ NNReal.coe_nonneg _)
    rw [hord, show (1 : ℝ≥0∞) / (N : ℝ≥0∞) = ENNReal.ofReal (1 / (N : ℝ)) by
      rw [one_div, one_div, ENNReal.ofReal_inv_of_pos hN_pos, ENNReal.ofReal_natCast],
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1; ring
  have hm_hat : Measurable (fun p : (Fin N → Fin M → ℝ≥0) × (ℕ → Fin M → ℝ≥0) ↦
      finiteAvgCostENN P_hat x₀ N p.1 p.2) :=
    measurable_finiteAvgCostENN P_hat x₀ N hc_hat_meas (fun i ↦ by rw [hr_eq]; exact hr_meas i)
  have hU_meas : Measurable (fun p : (ℕ → Fin M → ℝ≥0) × (Fin N → Fin M → ℝ≥0) ↦
      ∑ k : Fin N, ∑ i : Fin M, (p.2 k i : ℝ)) :=
    Finset.measurable_sum Finset.univ fun k _ ↦ Finset.measurable_sum Finset.univ fun i _ ↦
      NNReal.continuous_coe.measurable.comp
        ((measurable_pi_apply i).comp ((measurable_pi_apply k).comp measurable_snd))
  have hm_ord_pair : Measurable (fun p : (ℕ → Fin M → ℝ≥0) × (Fin N → Fin M → ℝ≥0) ↦
      ENNReal.ofReal ((m / (N : ℝ)) * ∑ k : Fin N, ∑ i : Fin M, (p.2 k i : ℝ))) :=
    ENNReal.measurable_ofReal.comp (measurable_const.mul hU_meas)
  have hm_hat_outer : Measurable (fun w : ℕ → Fin M → ℝ≥0 ↦
      ∫⁻ u, finiteAvgCostENN P_hat x₀ N u w ∂(rolloutKernel π x₀ N w)) :=
    (hm_hat.comp measurable_swap).lintegral_kernel_prod_right'
  have h_enn : expectedFiniteCostENN P π x₀ N =
      expectedFiniteCostENN P_hat π x₀ N +
        ∫⁻ w, ∫⁻ u, ENNReal.ofReal ((m / (N : ℝ)) * ∑ k : Fin N, ∑ i : Fin M, (u k i : ℝ))
          ∂(rolloutKernel π x₀ N w) ∂P.demandLaw := by
    rw [expectedFiniteCostENN_def]
    calc ∫⁻ w, ∫⁻ u, finiteAvgCostENN P x₀ N u w ∂(rolloutKernel π x₀ N w) ∂P.demandLaw
        = ∫⁻ w, ∫⁻ u, finiteAvgCostENN P_hat x₀ N u w +
              ENNReal.ofReal ((m / (N : ℝ)) * ∑ k : Fin N, ∑ i : Fin M, (u k i : ℝ))
              ∂(rolloutKernel π x₀ N w) ∂P.demandLaw :=
          lintegral_congr fun w ↦ lintegral_congr fun u ↦ hpt w u
      _ = ∫⁻ w, (∫⁻ u, finiteAvgCostENN P_hat x₀ N u w ∂(rolloutKernel π x₀ N w)) +
              (∫⁻ u, ENNReal.ofReal ((m / (N : ℝ)) * ∑ k : Fin N, ∑ i : Fin M, (u k i : ℝ))
                ∂(rolloutKernel π x₀ N w)) ∂P.demandLaw :=
          lintegral_congr fun w ↦ lintegral_add_left
            (hm_hat.comp (measurable_id.prodMk measurable_const)) _
      _ = expectedFiniteCostENN P_hat π x₀ N +
            ∫⁻ w, ∫⁻ u, ENNReal.ofReal ((m / (N : ℝ)) * ∑ k : Fin N, ∑ i : Fin M, (u k i : ℝ))
              ∂(rolloutKernel π x₀ N w) ∂P.demandLaw := by
          rw [lintegral_add_left hm_hat_outer, expectedFiniteCostENN_def, hd_eq]
  have hfin_hat : expectedFiniteCostENN P_hat π x₀ N ≠ ⊤ :=
    (lt_of_le_of_lt (by rw [h_enn]; exact le_self_add) hfin).ne
  have hfin_ord : (∫⁻ w, ∫⁻ u,
      ENNReal.ofReal ((m / (N : ℝ)) * ∑ k : Fin N, ∑ i : Fin M, (u k i : ℝ))
      ∂(rolloutKernel π x₀ N w) ∂P.demandLaw) ≠ ⊤ :=
    (lt_of_le_of_lt (by rw [h_enn]; exact le_add_self) hfin).ne
  rw [expectedFiniteCost_def, h_enn, ENNReal.toReal_add hfin_hat hfin_ord, ← expectedFiniteCost_def]
  congr 1
  rw [← Measure.lintegral_compProd hm_ord_pair] at hfin_ord ⊢
  rcases hm.eq_or_lt with rfl | hm_pos
  · simp
  have hmn_pos : 0 < m / (N : ℝ) := div_pos hm_pos hN_pos
  let U : (ℕ → Fin M → ℝ≥0) × (Fin N → Fin M → ℝ≥0) → ℝ :=
    fun p ↦ ∑ k : Fin N, ∑ i : Fin M, (p.2 k i : ℝ)
  let W : (ℕ → Fin M → ℝ≥0) → ℝ := fun w ↦ ∑ k : Fin N, ∑ i : Fin M, (w k i : ℝ)
  let D : (ℕ → Fin M → ℝ≥0) × (Fin N → Fin M → ℝ≥0) → ℝ :=
    fun p ↦ ∑ i : Fin M, (invState x₀ N p.2 p.1 i - x₀ i)
  have hU_nn : ∀ p, 0 ≤ U p := fun _ ↦
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ NNReal.coe_nonneg _
  have h_ord_int : Integrable (fun p ↦ (m / (N : ℝ)) * U p) μ := by
    refine ⟨(measurable_const.mul hU_meas).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    have heq : (fun p ↦ ‖(m / (N : ℝ)) * U p‖ₑ) =
        fun p ↦ ENNReal.ofReal ((m / (N : ℝ)) * U p) := by
      ext p; rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (mul_nonneg hmn_pos.le (hU_nn p))]
    change (∫⁻ p, ‖(m / (N : ℝ)) * U p‖ₑ ∂μ) < ⊤
    simp_rw [heq]; exact hfin_ord.lt_top
  have hU_int : Integrable U μ := by
    have hmul := h_ord_int.const_mul (m / (N : ℝ))⁻¹
    have h_eq : (fun p ↦ (m / (N : ℝ))⁻¹ * ((m / (N : ℝ)) * U p)) = U := by
      ext p; rw [← mul_assoc, inv_mul_cancel₀ hmn_pos.ne', one_mul]
    rwa [h_eq] at hmul
  have hW_meas : Measurable W :=
    Finset.measurable_sum Finset.univ fun k _ ↦ Finset.measurable_sum Finset.univ fun i _ ↦
      NNReal.continuous_coe.measurable.comp
        ((measurable_pi_apply i).comp (measurable_pi_apply (k : ℕ)))
  have hW_int : Integrable W P.demandLaw := by
    have h_all : ∀ᵐ w ∂P.demandLaw, ∀ (k : Fin N) (i : Fin M), (w k i : ℝ) ≤ B_dem := by
      rw [ae_all_iff]; intro k; rw [ae_all_iff]; intro i; exact hB_dem k k.isLt i
    refine Integrable.of_bound hW_meas.aestronglyMeasurable
      ((N : ℝ) * (M : ℝ) * max 0 B_dem) ?_
    filter_upwards [h_all] with w hw
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      NNReal.coe_nonneg _)]
    calc W w ≤ ∑ _k : Fin N, ∑ _i : Fin M, max 0 B_dem :=
          Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun i _ ↦
            (hw k i).trans (le_max_right 0 B_dem)
      _ = (N : ℝ) * (M : ℝ) * max 0 B_dem := by simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
  have hfst : μ.map Prod.fst = P.demandLaw := Measure.fst_compProd P.demandLaw _
  have hW1_int : Integrable (fun p : (ℕ → Fin M → ℝ≥0) × (Fin N → Fin M → ℝ≥0) ↦ W p.1) μ :=
    (integrable_map_measure (hfst ▸ hW_meas.aestronglyMeasurable)
      measurable_fst.aemeasurable).mp (hfst ▸ hW_int)
  have hW1_eq : ∫ p, W p.1 ∂μ = ∫ w, W w ∂P.demandLaw := by
    rw [← hfst, integral_map measurable_fst.aemeasurable (hfst ▸ hW_meas.aestronglyMeasurable)]
  have hUD : ∀ p, U p = W p.1 + D p := fun p ↦ by
    have hU_sw : U p = ∑ i : Fin M, ∑ k : Fin N, (p.2 k i : ℝ) := Finset.sum_comm
    have hW_sw : W p.1 = ∑ i : Fin M, ∑ k : Fin N, (p.1 k i : ℝ) := Finset.sum_comm
    rw [hU_sw, hW_sw]
    simp only [D, invState_apply, add_sub_cancel_left, Finset.sum_sub_distrib]
    ring
  have hD_int : Integrable D μ := by
    have : D = fun p ↦ U p - W p.1 := by ext p; linarith [hUD p]
    rw [this]; exact hU_int.sub hW1_int
  have h_toReal : (∫⁻ p, ENNReal.ofReal ((m / (N : ℝ)) * U p) ∂μ).toReal =
      (m / (N : ℝ)) * ∫ p, U p ∂μ := by
    rw [← integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall fun p ↦ mul_nonneg hmn_pos.le (hU_nn p))
      h_ord_int.aestronglyMeasurable, integral_const_mul]
  rw [h_toReal, show U = fun p ↦ W p.1 + D p from funext hUD, integral_add hW1_int hD_int,
    hW1_eq]

/-- Exact finite-horizon cost transformation for fixed-plus-linear ordering cost
`c(z) = K * 1_{z > 0} + m * z` (`0 ≤ K`, `0 ≤ m`). -/
theorem expectedFiniteCost_costTransform {M : ℕ} (P P_hat : InventoryProblem M)
    (π : CausalPolicy M) [∀ k, IsMarkovKernel (π k)] (x₀ : Fin M → ℝ) {N : ℕ}
    (hN : 0 < N) {K m : ℝ} (hK : 0 ≤ K) (hm : 0 ≤ m)
    (hc : ∀ z ≥ 0, P.c z = K * (if 0 < z then 1 else 0) + m * z)
    (hc_hat : ∀ z ≥ 0, P_hat.c z = K * (if 0 < z then 1 else 0))
    (hr_eq : P_hat.r = P.r) (hd_eq : P_hat.demandLaw = P.demandLaw)
    (hr_nonneg : ∀ i z, 0 ≤ P.r i z) (hr_meas : ∀ i, Measurable (P.r i))
    (hdem : IsBoundedDemandUpTo N P.demandLaw)
    (hfin : expectedFiniteCostENN P π x₀ N < ⊤) :
    expectedFiniteCost P π x₀ N =
      expectedFiniteCost P_hat π x₀ N +
        (m / (N : ℝ)) *
          ((∫ w, ∑ k : Fin N, ∑ i, (w k i : ℝ) ∂P.demandLaw) +
           (∫ p, ∑ i, (invState x₀ N p.2 p.1 i - x₀ i)
             ∂(P.demandLaw ⊗ₘ rolloutKernel π x₀ N))) := by
  let P_hat' : InventoryProblem M := { P with c := fun z ↦ K * (if 0 < z then 1 else 0) }
  have hhat_eq : expectedFiniteCost P_hat π x₀ N = expectedFiniteCost P_hat' π x₀ N := by
    simp only [expectedFiniteCost, expectedFiniteCostENN, hd_eq]
    congr 1; refine lintegral_congr fun w ↦ lintegral_congr fun u ↦
      congrArg ((1 / (N : ℝ≥0∞)) * ·) ?_
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [stageCostENN, P_hat']
    rw [hc_hat _ (Finset.sum_nonneg fun i _ ↦ NNReal.coe_nonneg _), hr_eq]
  have hc_hat_nn : ∀ z ≥ 0, 0 ≤ P_hat'.c z := fun z _ ↦ by
    dsimp [P_hat']; split_ifs <;> positivity
  have hc_hat_meas : Measurable P_hat'.c :=
    measurable_const.mul
      (measurable_const.ite (measurableSet_lt measurable_const measurable_id) measurable_const)
  rw [hhat_eq]
  exact expectedFiniteCost_add_linear P P_hat' π x₀ hN hm hc hc_hat_nn hc_hat_meas
    rfl rfl hr_nonneg hr_meas hdem hfin

end CostTransformation

end Optimization.InventoryControl
