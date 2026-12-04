module

public import PaperLib.Probability.MarkovChain.MartinBoundary.GreenKernel
public import PaperLib.Probability.RandomWalk.GamblerRuin.HitBefore

import TauCeti.Probability.Kernel.Invariance

/-!
# Killed Green Functions, Reversibility, and Escape Identities

For a homogeneous discrete-time Markov kernel `κ : Kernel V V` on a measurable state space `V` and
a killing barrier `A : Set V`, the **killed Green function** `κ.killedGreenENNReal A x y` (with real
projection `κ.killedGreen A x y`) counts expected visits to `y` strictly prior to the first entrance
time `hittingAfter (fun k z ↦ z k) A 0` under `markovChainLaw (Measure.dirac x) κ`.

1. **Series, boundary, and monotonicity API**: `killedGreenENNReal`, `killedGreen`, vanishing on `A`
   in either argument, domain antitonicity, and unkilled Green recovery at `A = ∅`.
2. **Reversibility symmetry, exit flux, and harmonicity**: `mul_killedGreenENNReal_symm`,
   `killedGreen_symm`, `hitting_eq_tsum_killedGreenENNReal_mul_step`,
   `mul_hitting_eq_mul_tsum_killedGreenENNReal`, and `killedGreen_eq_tsum_step_of_ne`.
3. **Diagonal escape, off-diagonal factorization, and finiteness**:
   `killedGreenENNReal_self_of_notMem`, `killedGreen_self_eq_inv_lt`,
   `killedGreen_self_of_isRecurrent`, `killedGreen_eq_hitBefore_mul_self`, and
   `killedGreenENNReal_ne_top_of_nonempty`. Sample paths escaping to infinity without visiting `A`
   or returning to `x` satisfy both `hittingAfter _ A 0 ω = ⊤` and `hittingAfter _ {x} 1 ω = ⊤`, so
   the universal diagonal escape identity uses `≤`, whereas strict `<` holds whenever joint
   non-hitting has measure zero (in particular, at recurrent states or under almost-sure entrance).

## Main declarations

* `ProbabilityTheory.Kernel.killedGreenENNReal`, `ProbabilityTheory.Kernel.killedGreen`,
  `ProbabilityTheory.Kernel.killedGreenENNReal_eq_tsum`,
  `ProbabilityTheory.Kernel.killedGreen_eq_tsum`,
  `ProbabilityTheory.Kernel.killedGreenENNReal_of_mem_left`,
  `ProbabilityTheory.Kernel.killedGreenENNReal_of_mem_right`,
  `ProbabilityTheory.Kernel.killedGreenENNReal_empty`,
  `ProbabilityTheory.Kernel.killedGreen_transitionKernelOfMatrix_empty`,
  `ProbabilityTheory.Kernel.markovChainLaw_inter_shift_iterate_of_prefix`,
  `ProbabilityTheory.Kernel.mul_killedGreenENNReal_symm`,
  `ProbabilityTheory.Kernel.killedGreenENNReal_symm`, `ProbabilityTheory.Kernel.killedGreen_symm`,
  `ProbabilityTheory.Kernel.hitting_eq_tsum_killedGreenENNReal_mul_step`,
  `ProbabilityTheory.Kernel.mul_hitting_eq_mul_tsum_killedGreenENNReal`,
  `ProbabilityTheory.Kernel.killedGreen_eq_tsum_step_of_ne`,
  `ProbabilityTheory.Kernel.killedGreenENNReal_self_of_notMem`,
  `ProbabilityTheory.Kernel.killedGreen_self_of_notMem`,
  `ProbabilityTheory.Kernel.one_le_killedGreen_self_of_notMem`,
  `ProbabilityTheory.Kernel.killedGreenENNReal_self_eq_inv_lt`,
  `ProbabilityTheory.Kernel.killedGreen_self_eq_inv_lt`,
  `ProbabilityTheory.Kernel.killedGreen_self_of_isRecurrent`,
  `ProbabilityTheory.Kernel.killedGreen_self_of_hittingAfter_ne_top`,
  `ProbabilityTheory.Kernel.killedGreenENNReal_eq_hitBefore_mul_self`,
  `ProbabilityTheory.Kernel.killedGreen_eq_hitBefore_mul_self`,
  `ProbabilityTheory.Kernel.killedGreenENNReal_ne_top_of_nonempty`.
-/

@[expose] public section

open Filter Function MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped BigOperators ENNReal Finset

namespace ProbabilityTheory.Kernel

/-! ### 1. Killed Green Function Definitions, Series, and Boundary API -/

section KilledGreenHelpers

private lemma stoppedValue_eq_of_eq_coe {Ω β : Type*} {u : ℕ → Ω → β} {τ : Ω → WithTop ℕ}
    {ω : Ω} {m : ℕ} (h : τ ω = (m : WithTop ℕ)) : stoppedValue u τ ω = u m ω := by
  simp only [stoppedValue, h]; rfl

private lemma lt_hittingAfter_zero_iff {V : Type*} (A : Set V) (ω : ℕ → V) (k : ℕ) :
    (k : WithTop ℕ) < hittingAfter (fun j z ↦ z j) A 0 ω ↔ ∀ j ≤ k, ω j ∉ A := by
  rw [← not_le]
  have hiff : hittingAfter (fun j z ↦ z j) A 0 ω ≤ WithTop.some k ↔ ∃ j ≤ k, ω j ∈ A := by
    simpa only [Set.mem_Icc, Nat.zero_le, true_and] using
      hittingAfter_le_iff (u := fun j (z : ℕ → V) ↦ z j) (s := A) (n := 0) (i := k) (ω := ω)
  simpa only [Nat.cast_withTop, not_exists, not_and] using hiff.not

/-- Pathwise characterization of finite first entrance `hittingAfter (fun j z ↦ z j) A 0 ω = m`:
the trajectory avoids `A` strictly prior to time `m` and belongs to `A` at time `m`. -/
theorem hittingAfter_zero_eq_coe_iff {V : Type*} {A : Set V} {ω : ℕ → V} {m : ℕ} :
    hittingAfter (fun j z ↦ z j) A 0 ω = (m : WithTop ℕ) ↔ (∀ i < m, ω i ∉ A) ∧ ω m ∈ A := by
  refine ⟨fun hm ↦ ?_, fun ⟨hnot, hmA⟩ ↦ ?_⟩
  · have hne : hittingAfter (fun j z ↦ z j) A (0 : ℕ) ω ≠ ⊤ := by simp [hm]
    have hmem : stoppedValue (fun j z ↦ z j) (hittingAfter (fun j z ↦ z j) A (0 : ℕ)) ω ∈ A :=
      hittingAfter_mem_set_of_ne_top hne
    rw [stoppedValue_eq_of_eq_coe (hm : hittingAfter (fun j z ↦ z j) A (0 : ℕ) ω = _)] at hmem
    exact ⟨fun i hi ↦ (lt_hittingAfter_zero_iff A ω i).mp (hm ▸ Nat.cast_lt.mpr hi) i le_rfl, hmem⟩
  · refine le_antisymm (hittingAfter_le_of_mem (Nat.zero_le m) hmA) ?_
    cases m with
    | zero => simp
    | succ r =>
      have hlt := (lt_hittingAfter_zero_iff A ω r).mpr fun i hi ↦ hnot i (Nat.lt_succ_of_le hi)
      induction ht : hittingAfter (fun j z ↦ z j) A 0 ω using WithTop.recTopCoe with
      | top => exact le_top
      | coe s =>
        rw [ht, ← Nat.cast_withTop] at hlt
        exact Nat.cast_le.mpr (Nat.succ_le_of_lt (Nat.cast_lt.mp hlt))

/-- Measurability of the `k`-step `A`-avoiding visit event at `y`. -/
theorem measurableSet_avoidVisit {V : Type*} [MeasurableSpace V] {A : Set V}
    (hA : MeasurableSet A) {y : V} (hy : MeasurableSet ({y} : Set V)) (k : ℕ) :
    MeasurableSet {ω : ℕ → V | (∀ j ≤ k, ω j ∉ A) ∧ ω k = y} := by
  rw [show {ω : ℕ → V | (∀ j ≤ k, ω j ∉ A) ∧ ω k = y} =
      (⋂ j ∈ Finset.range (k + 1), (fun ω : ℕ → V ↦ ω j) ⁻¹' Aᶜ) ∩
        ((fun ω : ℕ → V ↦ ω k) ⁻¹' {y}) by
    ext ω; simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter, Finset.mem_range, Nat.lt_succ_iff,
      mem_preimage, mem_compl_iff, mem_singleton_iff]]
  exact (Finset.measurableSet_biInter _ fun j _ ↦
    hA.compl.preimage (measurable_pi_apply j)).inter (hy.preimage (measurable_pi_apply k))

end KilledGreenHelpers

section KilledGreenDefs

variable {V : Type*} [MeasurableSpace V] (κ : Kernel V V) [IsMarkovKernel κ]

/-- The **extended killed Green function** `G_A^κ(x, y)` in `ℝ≥0∞`, counting expected visits to `y`
strictly prior to `hittingAfter (fun j z ↦ z j) A 0` under `markovChainLaw (Measure.dirac x) κ`. -/
noncomputable def killedGreenENNReal (A : Set V) (x y : V) : ℝ≥0∞ :=
  ∫⁻ ω, ∑' k : ℕ,
    {ω' : ℕ → V | (k : WithTop ℕ) < hittingAfter (fun j z ↦ z j) A 0 ω' ∧ ω' k = y}.indicator 1 ω
    ∂markovChainLaw (Measure.dirac x) κ

/-- The **real-valued killed Green function** `(κ.killedGreenENNReal A x y).toReal`. -/
noncomputable def killedGreen (A : Set V) (x y : V) : ℝ := (κ.killedGreenENNReal A x y).toReal

/-- Definitional expansion of `ProbabilityTheory.Kernel.killedGreenENNReal`. -/
theorem killedGreenENNReal_def (A : Set V) (x y : V) :
    κ.killedGreenENNReal A x y = ∫⁻ ω, ∑' k : ℕ, {ω' : ℕ → V |
      (k : WithTop ℕ) < hittingAfter (fun j z ↦ z j) A 0 ω' ∧ ω' k = y}.indicator 1 ω
      ∂markovChainLaw (Measure.dirac x) κ := (rfl)

/-- Definitional expansion of `ProbabilityTheory.Kernel.killedGreen`. -/
theorem killedGreen_def (A : Set V) (x y : V) :
    κ.killedGreen A x y = (κ.killedGreenENNReal A x y).toReal := (rfl)

/-- Every real killed Green value is nonnegative. -/
theorem killedGreen_nonneg (A : Set V) (x y : V) : 0 ≤ κ.killedGreen A x y := ENNReal.toReal_nonneg

/-- `ENNReal.ofReal (κ.killedGreen A x y)` recovers `κ.killedGreenENNReal A x y` whenever finite. -/
theorem ofReal_killedGreen {A : Set V} {x y : V} (hfin : κ.killedGreenENNReal A x y ≠ ⊤) :
    ENNReal.ofReal (κ.killedGreen A x y) = κ.killedGreenENNReal A x y := ENNReal.ofReal_toReal hfin

/-- Series representation of `killedGreenENNReal` in terms of `hittingAfter`. -/
theorem killedGreenENNReal_eq_tsum_lt_hittingAfter {A : Set V} (hA : MeasurableSet A)
    [MeasurableSingletonClass V] (x y : V) :
    κ.killedGreenENNReal A x y = ∑' k : ℕ, markovChainLaw (Measure.dirac x) κ
      {ω | (k : WithTop ℕ) < hittingAfter (fun j z ↦ z j) A 0 ω ∧ ω k = y} := by
  let f (k : ℕ) (ω : ℕ → V) : ℝ≥0∞ :=
    {ω' : ℕ → V | (k : WithTop ℕ) < hittingAfter (fun j z ↦ z j) A 0 ω' ∧ ω' k = y}.indicator 1 ω
  have hm (k : ℕ) : MeasurableSet
      {ω : ℕ → V | (k : WithTop ℕ) < hittingAfter (fun j z ↦ z j) A 0 ω ∧ ω k = y} := by
    rw [show {ω : ℕ → V | (k : WithTop ℕ) < hittingAfter (fun j z ↦ z j) A 0 ω ∧ ω k = y} =
      {ω | (∀ j ≤ k, ω j ∉ A) ∧ ω k = y} by ext ω; simp [lt_hittingAfter_zero_iff]]
    exact measurableSet_avoidVisit hA (measurableSet_singleton y) k
  have hf : ∀ k : ℕ, AEMeasurable (f k) (markovChainLaw (Measure.dirac x) κ) := fun k ↦
    (measurable_const.indicator (hm k)).aemeasurable
  change ∫⁻ ω, ∑' k : ℕ, f k ω ∂markovChainLaw (Measure.dirac x) κ = _
  rw [lintegral_tsum hf]; exact tsum_congr fun k ↦ lintegral_indicator_one (hm k)

/-- Series representation of `killedGreenENNReal` over `A`-avoiding visit probabilities. -/
theorem killedGreenENNReal_eq_tsum {A : Set V} (hA : MeasurableSet A) [MeasurableSingletonClass V]
    (x y : V) : κ.killedGreenENNReal A x y =
      ∑' k : ℕ, markovChainLaw (Measure.dirac x) κ {ω | (∀ j ≤ k, ω j ∉ A) ∧ ω k = y} := by
  rw [κ.killedGreenENNReal_eq_tsum_lt_hittingAfter hA x y]
  exact tsum_congr fun k ↦ by simp_rw [lt_hittingAfter_zero_iff]

/-- Real series representation of `killedGreen` over `A`-avoiding visit probabilities. -/
theorem killedGreen_eq_tsum {A : Set V} (hA : MeasurableSet A) [MeasurableSingletonClass V]
    (x y : V) : κ.killedGreen A x y =
      ∑' k : ℕ, (markovChainLaw (Measure.dirac x) κ).real {ω | (∀ j ≤ k, ω j ∉ A) ∧ ω k = y} := by
  rw [killedGreen_def, κ.killedGreenENNReal_eq_tsum hA x y,
    ENNReal.tsum_toReal_eq fun _ ↦ measure_ne_top _ _]; rfl

/-- `κ.killedGreenENNReal A x y = 0` whenever `y ∈ A`. -/
@[simp, grind =]
theorem killedGreenENNReal_of_mem_right {A : Set V} (x : V) {y : V} (hy : y ∈ A) :
    κ.killedGreenENNReal A x y = 0 := by
  rw [killedGreenENNReal_def]
  have hempty (k : ℕ) :
      {ω' : ℕ → V | (k : WithTop ℕ) < hittingAfter (fun j z ↦ z j) A 0 ω' ∧ ω' k = y} = ∅ := by
    ext ω; simp only [lt_hittingAfter_zero_iff, mem_ofPred_eq, mem_empty_iff_false, iff_false]
    rintro ⟨hnot, rfl⟩; exact hnot k le_rfl hy
  simp [hempty]

/-- `κ.killedGreen A x y = 0` whenever `y ∈ A`. -/
@[simp, grind =]
theorem killedGreen_of_mem_right {A : Set V} (x : V) {y : V} (hy : y ∈ A) :
    κ.killedGreen A x y = 0 := by simp [killedGreen_def, hy]

/-- `κ.killedGreenENNReal A x y = 0` whenever `A` is measurable and `x ∈ A`. -/
@[simp, grind =]
theorem killedGreenENNReal_of_mem_left {A : Set V} (hA : MeasurableSet A) {x : V} (hx : x ∈ A)
    (y : V) : κ.killedGreenENNReal A x y = 0 := by
  rw [killedGreenENNReal_def]
  have hae : ∀ᵐ ω ∂markovChainLaw (Measure.dirac x) κ, (∑' k : ℕ, {ω' : ℕ → V |
      (k : WithTop ℕ) < hittingAfter (fun j z ↦ z j) A 0 ω' ∧ ω' k = y}.indicator
        (1 : (ℕ → V) → ℝ≥0∞) ω) = 0 := by
    filter_upwards [κ.ae_eval_zero_mem_of_mem hA hx] with ω h0
    have hnot (k : ℕ) :
        ω ∉ {ω' : ℕ → V | (k : WithTop ℕ) < hittingAfter (fun j z ↦ z j) A 0 ω' ∧ ω' k = y} :=
      fun hk ↦ (lt_hittingAfter_zero_iff A ω k).mp hk.1 0 (Nat.zero_le k) h0
    simp [hnot]
  rw [lintegral_congr_ae hae, lintegral_zero]

/-- `κ.killedGreen A x y = 0` whenever `A` is measurable and `x ∈ A`. -/
@[simp, grind =]
theorem killedGreen_of_mem_left {A : Set V} (hA : MeasurableSet A) {x : V} (hx : x ∈ A) (y : V) :
    κ.killedGreen A x y = 0 := by
  rw [killedGreen_def, κ.killedGreenENNReal_of_mem_left hA hx y, ENNReal.toReal_zero]

/-- Domain antitonicity of `killedGreenENNReal`. -/
theorem killedGreenENNReal_anti {A₁ A₂ : Set V} (hsub : A₁ ⊆ A₂) (x y : V) :
    κ.killedGreenENNReal A₂ x y ≤ κ.killedGreenENNReal A₁ x y := by
  rw [killedGreenENNReal_def, killedGreenENNReal_def]
  refine lintegral_mono fun ω ↦ tsum_le_tsum fun k ↦ ?_
  by_cases hmem : (k : WithTop ℕ) < hittingAfter (fun j z ↦ z j) A₂ 0 ω ∧ ω k = y
  · simp [hmem, lt_of_lt_of_le hmem.1 (hittingAfter_apply_anti _ 0 ω hsub)]
  · simp [hmem]

/-- Domain antitonicity of `killedGreen` when the smaller-barrier Green value is finite. -/
theorem killedGreen_anti {A₁ A₂ : Set V} (hsub : A₁ ⊆ A₂) {x y : V}
    (hfin : κ.killedGreenENNReal A₁ x y ≠ ⊤) : κ.killedGreen A₂ x y ≤ κ.killedGreen A₁ x y :=
  ENNReal.toReal_mono hfin (κ.killedGreenENNReal_anti hsub x y)

/-- At `A = ∅`, `κ.killedGreenENNReal ∅ x y` recovers `∑' k : ℕ, (κ ^ k) x {y}`. -/
@[simp, grind =]
theorem killedGreenENNReal_empty [MeasurableSingletonClass V] (x y : V) :
    κ.killedGreenENNReal ∅ x y = ∑' k : ℕ, (κ ^ k) x {y} := by
  rw [κ.killedGreenENNReal_eq_tsum MeasurableSet.empty x y]; refine tsum_congr fun k ↦ ?_
  rw [show {ω : ℕ → V | (∀ j ≤ k, ω j ∉ (∅ : Set V)) ∧ ω k = y} = {ω | ω k = y} by ext ω; simp,
    Measure.markovChainLaw_setOf_apply_eq_comp, Measure.dirac_bind (Kernel.measurable _)]

/-- Every killed Green value is bounded above by the unkilled Green series. -/
theorem killedGreenENNReal_le_tsum_pow [MeasurableSingletonClass V] (A : Set V) (x y : V) :
    κ.killedGreenENNReal A x y ≤ ∑' k : ℕ, (κ ^ k) x {y} :=
  (κ.killedGreenENNReal_anti (Set.empty_subset A) x y).trans_eq (κ.killedGreenENNReal_empty x y)

end KilledGreenDefs

section KilledGreenMatrixEmpty

variable {V : Type*} [Countable V] [MeasurableSpace V] [MeasurableSingletonClass V]

/-- For a countable row-stochastic matrix `P`, `killedGreenENNReal ∅` equals `greenFunENNReal`. -/
theorem killedGreenENNReal_transitionKernelOfMatrix_empty {P : V → V → ℝ}
    (hP : IsStochasticMatrix P) (x y : V) :
    let _ := isMarkovKernel_transitionKernelOfMatrix hP
    (transitionKernelOfMatrix P).killedGreenENNReal ∅ x y = greenFunENNReal P x y := by
  intro; rw [(transitionKernelOfMatrix P).killedGreenENNReal_empty x y, greenFunENNReal_def]

/-- For a countable row-stochastic matrix `P`, `killedGreen ∅` equals `greenFun`. -/
theorem killedGreen_transitionKernelOfMatrix_empty {P : V → V → ℝ}
    (hP : IsStochasticMatrix P) (x y : V) :
    let _ := isMarkovKernel_transitionKernelOfMatrix hP
    (transitionKernelOfMatrix P).killedGreen ∅ x y = greenFun P x y := by
  intro
  rw [killedGreen_def, killedGreenENNReal_transitionKernelOfMatrix_empty hP x y, greenFun_def]

end KilledGreenMatrixEmpty

/-! ### 2. Reversibility Symmetry, Exit Flux, and Off-Target Harmonicity -/

section ReversibilityTuple

private def revTuple {V : Type*} (k : ℕ) : (Fin (k + 1) → V) ≃ (Fin (k + 1) → V) where
  toFun w i := w i.rev
  invFun w i := w i.rev
  left_inv w := funext fun i ↦ by simp
  right_inv w := funext fun i ↦ by simp

private lemma detailed_balance_tuple_prod {V : Type*} [MeasurableSpace V] (κ : Kernel V V)
    {π : V → ℝ≥0∞} (hrev : ∀ u v : V, π u * κ u {v} = π v * κ v {u}) :
    ∀ (k : ℕ) (w : Fin (k + 1) → V),
      π (w 0) * (∏ i : Fin k, κ (w i.castSucc) {w i.succ}) =
        π (w (Fin.last k)) * ∏ i : Fin k, κ ((revTuple k w) i.castSucc) {(revTuple k w) i.succ}
  | 0, _ => by simp
  | k + 1, w => by
    rw [Fin.prod_univ_succ, ← mul_assoc, show Fin.castSucc (0 : Fin (k + 1)) = 0 from rfl,
      show Fin.succ (0 : Fin (k + 1)) = 1 from rfl, hrev (w 0) (w 1)]
    have htail : (∏ i : Fin k, κ (w i.succ.castSucc) {w i.succ.succ}) =
        ∏ i : Fin k, κ ((w ∘ Fin.succ) i.castSucc) {(w ∘ Fin.succ) i.succ} :=
      Finset.prod_congr rfl fun i _ ↦ by dsimp only [Function.comp_apply]; rw [← Fin.succ_castSucc]
    rw [htail, mul_right_comm,
      show π (w 1) * (∏ i : Fin k, κ ((w ∘ Fin.succ) i.castSucc) {(w ∘ Fin.succ) i.succ}) =
        π ((w ∘ Fin.succ) (Fin.last k)) *
          ∏ i : Fin k, κ ((revTuple k (w ∘ Fin.succ)) i.castSucc)
            {(revTuple k (w ∘ Fin.succ)) i.succ} from
        detailed_balance_tuple_prod κ hrev k (w ∘ Fin.succ),
      show (w ∘ Fin.succ) (Fin.last k) = w (Fin.last (k + 1)) by simp [Fin.succ_last], mul_assoc]
    congr 1; rw [Fin.prod_univ_castSucc]; congr 1
    · refine Finset.prod_congr rfl fun i _ ↦ ?_
      simp only [revTuple, Equiv.coe_fn_mk, Function.comp_apply]
      rw [show (Fin.succ i.castSucc.rev : Fin (k + 2)) = i.castSucc.castSucc.rev by
          ext; simp [Fin.rev]; omega,
        show (Fin.succ i.succ.rev : Fin (k + 2)) = i.castSucc.succ.rev by
          ext; simp [Fin.rev]; omega]
    · simp only [revTuple, Equiv.coe_fn_mk]
      rw [show ((Fin.last k).castSucc.rev : Fin (k + 2)) = 1 by ext; simp [Fin.rev],
        show ((Fin.last k).succ.rev : Fin (k + 2)) = 0 by ext; simp [Fin.rev]]

end ReversibilityTuple

section ReversibilityAndHarmonicity

variable {V : Type*} [Countable V] [MeasurableSpace V] [MeasurableSingletonClass V]

private lemma measure_eq_tsum_singleton {α : Type*} [Countable α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ : Measure α) (S : Set α) :
    μ S = ∑' a : α, S.indicator (fun x ↦ μ {x}) a := by
  classical
  let f (a : α) : Set α := if a ∈ S then {a} else ∅
  have hunion : S = ⋃ a : α, f a := by
    ext x; simp only [f, mem_iUnion]
    exact ⟨fun hx ↦ ⟨x, by simp [hx]⟩, fun ⟨a, ha⟩ ↦ by split_ifs at ha with h <;> simp_all⟩
  have hdisj : Pairwise (Disjoint on f) := fun a b hab ↦ by
    dsimp only [Function.onFun, f]; split_ifs <;> simp [hab]
  conv_lhs => rw [hunion]
  rw [measure_iUnion hdisj fun a ↦ by dsimp only [f]; split_ifs <;> simp]
  exact tsum_congr fun a ↦ by dsimp only [f]; split_ifs with ha <;> simp [ha]

private lemma markovChainLaw_prefix_set_eq_tsum (κ : Kernel V V) [IsMarkovKernel κ]
    (x : V) (k : ℕ) (S : Set (Fin (k + 1) → V)) :
    markovChainLaw (Measure.dirac x) κ ((fun ω (i : Fin (k + 1)) ↦ ω i.1) ⁻¹' S) =
      ∑' w : Fin (k + 1) → V,
        (S ∩ {w | w 0 = x}).indicator (fun w ↦ ∏ i : Fin k, κ (w i.castSucc) {w i.succ}) w := by
  have hm : Measurable (fun (ω : ℕ → V) (i : Fin (k + 1)) ↦ ω i.1) := by fun_prop
  rw [← Measure.map_apply hm S.to_countable.measurableSet, measure_eq_tsum_singleton]
  refine tsum_congr fun w ↦ ?_
  by_cases hwS : w ∈ S
  · rw [Set.indicator_of_mem hwS, markovChainLaw_map_prefix_apply_singleton]
    by_cases hw0 : w 0 = x
    · rw [Set.indicator_of_mem (Set.mem_inter hwS hw0),
        Measure.dirac_apply_of_mem hw0.symm, one_mul]
    · rw [Set.indicator_of_notMem (fun h : w ∈ S ∩ {w | w 0 = x} ↦ hw0 h.2),
        Measure.dirac_apply' x (measurableSet_singleton (w 0)),
        Set.indicator_of_notMem (fun h : x = w 0 ↦ hw0 h.symm), zero_mul]
  · rw [Set.indicator_of_notMem hwS,
      Set.indicator_of_notMem (fun h : w ∈ S ∩ {w | w 0 = x} ↦ hwS h.1)]

/-- Markov factorization of `markovChainLaw (Measure.dirac x) κ` at deterministic time `m` over a
prefix set `S : Set (Fin (m + 1) → V)` fixing `u (Fin.last m) = w` and an `m`-step shifted tail
event `D`. -/
theorem markovChainLaw_inter_shift_iterate_of_prefix (κ : Kernel V V) [IsMarkovKernel κ]
    (x w : V) (m : ℕ) {S : Set (Fin (m + 1) → V)}
    (hconst : ∀ u ∈ S, u (Fin.last m) = w) {D : Set (ℕ → V)} (hD : MeasurableSet D) :
    markovChainLaw (Measure.dirac x) κ
        (((fun (ω : ℕ → V) (i : Fin (m + 1)) ↦ ω i.1) ⁻¹' S) ∩ ((shift V)^[m] ⁻¹' D)) =
      markovChainLaw (Measure.dirac x) κ ((fun (ω : ℕ → V) (i : Fin (m + 1)) ↦ ω i.1) ⁻¹' S) *
        markovChainLaw (Measure.dirac w) κ D := by
  have hSm : MeasurableSet S := S.to_countable.measurableSet
  set H : Set (ℕ → V) := (fun (ω : ℕ → V) (i : Fin (m + 1)) ↦ ω i.1) ⁻¹' S
  have hshift := Measure.markovChainLaw_restrict_map_shift_iterate (Measure.dirac x) κ m hSm
  have hmap : ((markovChainLaw (Measure.dirac x) κ).restrict H).map (fun ω ↦ ω m) =
      markovChainLaw (Measure.dirac x) κ H • Measure.dirac w := Measure.ext fun s hs ↦ by
    rw [Measure.map_apply (measurable_pi_apply m) hs,
      Measure.restrict_apply (hs.preimage (measurable_pi_apply m)), smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ hs]
    by_cases hw : w ∈ s
    · simp only [Set.indicator_of_mem hw, Pi.one_apply, mul_one]
      rw [Set.inter_eq_right.mpr fun ω hω ↦ by
        simp only [mem_preimage]; rwa [show ω m = w from hconst _ hω]]
    · simp only [Set.indicator_of_notMem hw, mul_zero]
      rw [show (fun ω : ℕ → V ↦ ω m) ⁻¹' s ∩ H = ∅ by
        ext ω; exact ⟨fun ⟨h1, h2⟩ ↦ hw (hconst _ h2 ▸ h1), False.elim⟩, measure_empty]
  rw [hmap, show markovChainLaw (markovChainLaw (Measure.dirac x) κ H • Measure.dirac w) κ =
      markovChainLaw (Measure.dirac x) κ H • markovChainLaw (Measure.dirac w) κ by
    rw [Measure.markovChainLaw_eq_comp, Measure.comp_smul,
      Measure.dirac_bind κ.markovChainKernel.measurable, Kernel.markovChainKernel_apply]] at hshift
  have heval := congrArg (fun μ : Measure (ℕ → V) ↦ μ D) hshift
  rw [Measure.map_apply (measurable_shift_iterate m) hD,
    Measure.restrict_apply (hD.preimage (measurable_shift_iterate m)),
    smul_apply, smul_eq_mul, Set.inter_comm] at heval
  exact heval

/-- Detailed-balance path reversal for `k`-step `A`-avoiding transition probabilities on a
countable state space. -/
theorem mul_avoidVisit_symm (κ : Kernel V V) [IsMarkovKernel κ] {π : V → ℝ≥0∞}
    (hrev : ∀ u v : V, π u * κ u {v} = π v * κ v {u}) (A : Set V) (k : ℕ) (x y : V) :
    π x * markovChainLaw (Measure.dirac x) κ {ω | (∀ j ≤ k, ω j ∉ A) ∧ ω k = y} =
      π y * markovChainLaw (Measure.dirac y) κ {ω | (∀ j ≤ k, ω j ∉ A) ∧ ω k = x} := by
  let S (z : V) : Set (Fin (k + 1) → V) := {w | (∀ i : Fin (k + 1), w i ∉ A) ∧ w (Fin.last k) = z}
  have hpre (z : V) : {ω : ℕ → V | (∀ j ≤ k, ω j ∉ A) ∧ ω k = z} =
      (fun ω (i : Fin (k + 1)) ↦ ω i.1) ⁻¹' S z := by
    ext ω; simp only [S, mem_ofPred_eq, mem_preimage, Fin.val_last]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨fun i ↦ h1 i.1 (Nat.lt_succ_iff.mp i.2), h2⟩,
      fun ⟨h1, h2⟩ ↦ ⟨fun j hj ↦ h1 ⟨j, Nat.lt_succ_of_le hj⟩, h2⟩⟩
  rw [hpre y, hpre x, markovChainLaw_prefix_set_eq_tsum, markovChainLaw_prefix_set_eq_tsum,
    ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left, ← (revTuple (V := V) k).tsum_eq]
  refine tsum_congr fun w ↦ ?_
  have hmem : revTuple k w ∈ S y ∩ {u | u 0 = x} ↔ w ∈ S x ∩ {u | u 0 = y} := by
    simp only [S, revTuple, Equiv.coe_fn_mk, mem_inter_iff, mem_ofPred_eq, Fin.rev_zero,
      Fin.rev_last]
    exact ⟨fun ⟨⟨hA, hw0⟩, hlast⟩ ↦ ⟨⟨fun i ↦ by simpa using hA i.rev, hlast⟩, hw0⟩,
      fun ⟨⟨hA, hlast⟩, hw0⟩ ↦ ⟨⟨fun i ↦ hA i.rev, hw0⟩, hlast⟩⟩
  by_cases hw : w ∈ S x ∩ {u | u 0 = y}
  · rw [Set.indicator_of_mem (hmem.mpr hw), Set.indicator_of_mem hw]
    have hdb := (detailed_balance_tuple_prod κ hrev k w).symm
    rw [hw.2, hw.1.2] at hdb; exact hdb
  · rw [Set.indicator_of_notMem (mt hmem.mp hw), Set.indicator_of_notMem hw, mul_zero, mul_zero]

/-- **Killed Green detailed balance** under `π u * κ u {v} = π v * κ v {u}`. -/
theorem mul_killedGreenENNReal_symm (κ : Kernel V V) [IsMarkovKernel κ] {π : V → ℝ≥0∞}
    (hrev : ∀ u v : V, π u * κ u {v} = π v * κ v {u}) (A : Set V) (x y : V) :
    π x * κ.killedGreenENNReal A x y = π y * κ.killedGreenENNReal A y x := by
  rw [κ.killedGreenENNReal_eq_tsum A.to_countable.measurableSet x y,
    κ.killedGreenENNReal_eq_tsum A.to_countable.measurableSet y x,
    ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
  exact tsum_congr fun k ↦ mul_avoidVisit_symm κ hrev A k x y

/-- Real-valued killed Green detailed balance under `π u * κ u {v} = π v * κ v {u}`. -/
theorem mul_killedGreen_symm (κ : Kernel V V) [IsMarkovKernel κ] {π : V → ℝ≥0∞}
    (hrev : ∀ u v : V, π u * κ u {v} = π v * κ v {u}) (A : Set V) (x y : V) :
    (π x).toReal * κ.killedGreen A x y = (π y).toReal * κ.killedGreen A y x := by
  rw [killedGreen_def, killedGreen_def, ← ENNReal.toReal_mul, ← ENNReal.toReal_mul,
    mul_killedGreenENNReal_symm κ hrev A x y]

/-- Measure-level killed Green detailed balance for `κ.IsReversible μ`. -/
theorem IsReversible.killedGreenENNReal_symm {κ : Kernel V V} [IsMarkovKernel κ] {μ : Measure V}
    (hrev : κ.IsReversible μ) (A : Set V) (x y : V) :
    μ {x} * κ.killedGreenENNReal A x y = μ {y} * κ.killedGreenENNReal A y x :=
  mul_killedGreenENNReal_symm κ (isReversible_iff_singleton.mp hrev) A x y

/-- **Symmetry of `killedGreenENNReal`** when `κ u {v} = κ v {u}`. -/
theorem killedGreenENNReal_symm (κ : Kernel V V) [IsMarkovKernel κ]
    (hsym : ∀ u v : V, κ u {v} = κ v {u}) (A : Set V) (x y : V) :
    κ.killedGreenENNReal A x y = κ.killedGreenENNReal A y x := by
  simpa using mul_killedGreenENNReal_symm κ (π := fun _ ↦ 1) (by simp [hsym]) A x y

/-- **Symmetry of `killedGreen`** when `κ u {v} = κ v {u}`. -/
theorem killedGreen_symm (κ : Kernel V V) [IsMarkovKernel κ]
    (hsym : ∀ u v : V, κ u {v} = κ v {u}) (A : Set V) (x y : V) :
    κ.killedGreen A x y = κ.killedGreen A y x := by
  rw [killedGreen_def, killedGreen_def, killedGreenENNReal_symm κ hsym A x y]

private lemma markovChainLaw_shift_one_tsum (κ : Kernel V V) [IsMarkovKernel κ]
    {E : Set (ℕ → V)} (hE : MeasurableSet E) (x : V) :
    markovChainLaw (Measure.dirac x) κ ((shift V)^[1] ⁻¹' E) =
      ∑' z : V, κ x {z} * markovChainLaw (Measure.dirac z) κ E := by
  rw [← Measure.map_apply (measurable_shift_iterate 1) hE,
    Measure.markovChainLaw_map_shift_iterate, pow_one, Measure.dirac_bind κ.measurable,
    Measure.markovChainLaw_eq_comp,
    Measure.bind_apply hE κ.markovChainKernel.measurable.aemeasurable,
    show (∫⁻ z, κ.markovChainKernel z E ∂κ x) =
      ∑' z : V, κ.markovChainKernel z E * κ x {z} from lintegral_countable' _]
  exact tsum_congr fun z ↦ by rw [Kernel.markovChainKernel_apply, mul_comm]

/-- **One-step decomposition of `killedGreenENNReal`** outside `A` on a countable state space. -/
theorem killedGreenENNReal_eq_tsum_step [DecidableEq V] (κ : Kernel V V) [IsMarkovKernel κ]
    {A : Set V} {x : V} (hx : x ∉ A) (y : V) :
    κ.killedGreenENNReal A x y =
      (if x = y then 1 else 0) + ∑' z : V, κ x {z} * κ.killedGreenENNReal A z y := by
  have hA : MeasurableSet A := A.to_countable.measurableSet
  rw [κ.killedGreenENNReal_eq_tsum hA x y, tsum_eq_zero_add' CompleteLattice.summable]; congr 1
  · by_cases hxy : x = y
    · subst hxy
      have hae : ∀ᵐ ω ∂markovChainLaw (Measure.dirac x) κ,
          ω ∈ {ω : ℕ → V | (∀ j ≤ 0, ω j ∉ A) ∧ ω 0 = x} := by
        filter_upwards [markovChainLaw_dirac_ae_apply_zero κ x] with ω h0
        exact ⟨fun j hj ↦ by rw [Nat.le_zero.mp hj, h0]; exact hx, h0⟩
      rw [ite_eq_left rfl,
        (prob_compl_eq_zero_iff (measurableSet_avoidVisit hA (measurableSet_singleton x) 0)).mp
          (ae_iff.mp hae)]
    · rw [ite_eq_right hxy]
      exact measure_mono_null (t := {ω : ℕ → V | ω 0 ≠ x})
        (fun ω hω h0 ↦ hxy (h0.symm.trans hω.2))
        (ae_iff.mp (markovChainLaw_dirac_ae_apply_zero κ x))
  · have hsucc (k : ℕ) :
        markovChainLaw (Measure.dirac x) κ {ω | (∀ j ≤ k + 1, ω j ∉ A) ∧ ω (k + 1) = y} =
          ∑' z : V, κ x {z} *
            markovChainLaw (Measure.dirac z) κ {ω | (∀ j ≤ k, ω j ∉ A) ∧ ω k = y} := by
      have hae : ({ω : ℕ → V | (∀ j ≤ k + 1, ω j ∉ A) ∧ ω (k + 1) = y} : Set (ℕ → V)) =ᵐ[
          markovChainLaw (Measure.dirac x) κ]
          ((shift V)^[1] ⁻¹' {ω | (∀ j ≤ k, ω j ∉ A) ∧ ω k = y}) := by
        filter_upwards [markovChainLaw_dirac_ae_apply_zero κ x] with ω h0
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨fun j hj ↦ h1 (j + 1) (Nat.add_le_add_right hj 1), h2⟩,
          fun ⟨h1, h2⟩ ↦ ⟨fun j hj ↦ by
            cases j with
            | zero => exact h0.symm ▸ hx
            | succ i => exact h1 i (Nat.le_of_succ_le_succ hj), h2⟩⟩
      rw [measure_congr hae,
        markovChainLaw_shift_one_tsum κ (measurableSet_avoidVisit hA (measurableSet_singleton y) k)]
    simp_rw [hsucc]; rw [tsum_comm]
    exact tsum_congr fun z ↦ by rw [ENNReal.tsum_mul_left, ← κ.killedGreenENNReal_eq_tsum hA z y]

/-- **Real-valued one-step decomposition of `killedGreen`** outside `A` when finite. -/
theorem killedGreen_eq_tsum_step [DecidableEq V] (κ : Kernel V V) [IsMarkovKernel κ]
    {A : Set V} {x y : V} (hx : x ∉ A) (hfin : κ.killedGreenENNReal A x y ≠ ⊤) :
    κ.killedGreen A x y =
      (if x = y then 1 else 0) + ∑' z : V, (κ x).real {z} * κ.killedGreen A z y := by
  have hstep := killedGreenENNReal_eq_tsum_step κ hx y
  have h1 : (if x = y then (1 : ℝ≥0∞) else 0) ≠ ⊤ := by split_ifs <;> simp
  have hsum_ne : (∑' z : V, κ x {z} * κ.killedGreenENNReal A z y) ≠ ⊤ :=
    ne_top_of_le_ne_top hfin (hstep ▸ le_add_self)
  have hterm_ne : ∀ z : V, κ x {z} * κ.killedGreenENNReal A z y ≠ ⊤ := fun z ↦
    ne_top_of_le_ne_top hsum_ne (le_tsum (fun w ↦ κ x {w} * κ.killedGreenENNReal A w y) z)
  rw [killedGreen_def, hstep, ENNReal.toReal_add h1 hsum_ne, ENNReal.tsum_toReal_eq hterm_ne]
  congr 1; · split_ifs <;> simp
  · exact tsum_congr fun z ↦ by rw [ENNReal.toReal_mul, measureReal_def, killedGreen_def]

/-- **Off-target discrete harmonicity of `killedGreen`** on a countable state space. -/
theorem killedGreen_eq_tsum_step_of_ne (κ : Kernel V V) [IsMarkovKernel κ] {A : Set V} {x y : V}
    (hx : x ∉ A) (hxy : x ≠ y) (hfin : κ.killedGreenENNReal A x y ≠ ⊤) :
    κ.killedGreen A x y = ∑' z : V, (κ x).real {z} * κ.killedGreen A z y := by
  classical rw [killedGreen_eq_tsum_step κ hx hfin, ite_eq_right hxy, zero_add]

/-- **Forward last-step exit identity**: on a countable state space, for `x ∉ A` and `y ∈ A`, the
first-hitting distribution at `y` equals `∑' z, κ.killedGreenENNReal A x z * κ z {y}`. -/
theorem hitting_eq_tsum_killedGreenENNReal_mul_step (κ : Kernel V V) [IsMarkovKernel κ]
    {A : Set V} {x y : V} (hx : x ∉ A) (hy : y ∈ A) :
    markovChainLaw (Measure.dirac x) κ
        {ω | hittingAfter (fun k z ↦ z k) A 0 ω ≠ ⊤ ∧
          stoppedValue (fun k z ↦ z k) (hittingAfter (fun k z ↦ z k) A 0) ω = y} =
      ∑' z : V, κ.killedGreenENNReal A x z * κ z {y} := by
  let S (z : V) (k : ℕ) : Set (Fin (k + 1) → V) :=
    {u | (∀ i : Fin (k + 1), u i ∉ A) ∧ u (Fin.last k) = z}
  let D : Set (ℕ → V) := {η | η 1 = y}
  have hDm : MeasurableSet D := (measurableSet_singleton y).preimage (measurable_pi_apply 1)
  let cell (p : V × ℕ) : Set (ℕ → V) :=
    ((fun ω (i : Fin (p.2 + 1)) ↦ ω i.1) ⁻¹' S p.1 p.2) ∩ ((shift V)^[p.2] ⁻¹' D)
  have hcell_m (p : V × ℕ) : MeasurableSet (cell p) :=
    ((S p.1 p.2).to_countable.measurableSet.preimage (by fun_prop)).inter
      (hDm.preimage (measurable_shift_iterate p.2))
  have hdisj : Pairwise (Disjoint on cell) := by
    rintro ⟨z₁, k₁⟩ ⟨z₂, k₂⟩ hne; rw [Function.onFun, Set.disjoint_left]
    rintro ω ⟨h1, hy1⟩ ⟨h2, hy2⟩
    simp only [mem_preimage, S, D, mem_ofPred_eq, Fin.val_last, shift_iterate_apply]
      at h1 h2 hy1 hy2
    rcases lt_trichotomy k₁ k₂ with hlt | heq | hgt
    · exact h2.1 ⟨1 + k₁, by omega⟩ (hy1.symm ▸ hy)
    · subst heq; exact hne (Prod.ext (h1.2.symm.trans h2.2) rfl)
    · exact h1.1 ⟨1 + k₂, by omega⟩ (hy2.symm ▸ hy)
  have hae_part : ({ω : ℕ → V | hittingAfter (fun k z ↦ z k) A 0 ω ≠ ⊤ ∧
      stoppedValue (fun k z ↦ z k) (hittingAfter (fun k z ↦ z k) A 0) ω = y} : Set (ℕ → V)) =ᵐ[
      markovChainLaw (Measure.dirac x) κ] ⋃ p : V × ℕ, cell p := by
    filter_upwards [markovChainLaw_dirac_ae_apply_zero κ x] with ω h0
    simp only [cell, D, mem_iUnion, mem_inter_iff, mem_preimage, S, mem_ofPred_eq,
      Fin.val_last, shift_iterate_apply]
    refine ⟨fun ⟨hne, hval⟩ ↦ ?_, fun ⟨⟨z, k⟩, ⟨hnot, _⟩, hyk⟩ ↦ ?_⟩
    · obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp hne
      obtain ⟨hnot, hmA⟩ := hittingAfter_zero_eq_coe_iff.mp hm.symm
      have hm_pos : 0 < m := Nat.pos_of_ne_zero fun h0' ↦ hx (h0 ▸ h0' ▸ hmA)
      refine ⟨(ω (m - 1), m - 1), ⟨fun i ↦ hnot i.1 (by omega), rfl⟩, ?_⟩
      rw [stoppedValue_eq_of_eq_coe hm.symm] at hval; rwa [show 1 + (m - 1) = m by omega]
    · have heq : hittingAfter (fun j z ↦ z j) A 0 ω = ((1 + k : ℕ) : WithTop ℕ) :=
        hittingAfter_zero_eq_coe_iff.mpr ⟨fun i hi ↦ hnot ⟨i, by omega⟩, hyk.symm ▸ hy⟩
      exact ⟨by simp [heq], (stoppedValue_eq_of_eq_coe heq).trans hyk⟩
  rw [measure_congr hae_part, measure_iUnion hdisj hcell_m, tsum_prod']
  refine tsum_congr fun z ↦ ?_
  rw [κ.killedGreenENNReal_eq_tsum A.to_countable.measurableSet x z, ← ENNReal.tsum_mul_right]
  refine tsum_congr fun k ↦ ?_; dsimp only [cell]
  rw [markovChainLaw_inter_shift_iterate_of_prefix κ x z k (fun _ (hu : _ ∈ S z k) ↦ hu.2) hDm]
  congr 1
  · congr 1; ext ω; simp only [S, mem_preimage, mem_ofPred_eq, Fin.val_last]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨fun j hj ↦ h1 ⟨j, Nat.lt_succ_of_le hj⟩, h2⟩,
      fun ⟨h1, h2⟩ ↦ ⟨fun i ↦ h1 i.1 (Nat.lt_succ_iff.mp i.2), h2⟩⟩
  · dsimp only [D]
    rw [Measure.markovChainLaw_setOf_apply_eq_comp, pow_one, Measure.dirac_bind κ.measurable]

/-- **Time-reversed first-hitting identity** under detailed balance on a countable state space. -/
theorem mul_hitting_eq_mul_tsum_killedGreenENNReal (κ : Kernel V V) [IsMarkovKernel κ]
    {π : V → ℝ≥0∞} (hrev : ∀ u v : V, π u * κ u {v} = π v * κ v {u}) {A : Set V}
    {x y : V} (hx : x ∉ A) (hy : y ∈ A) :
    π x * markovChainLaw (Measure.dirac x) κ
        {ω | hittingAfter (fun k z ↦ z k) A 0 ω ≠ ⊤ ∧
          stoppedValue (fun k z ↦ z k) (hittingAfter (fun k z ↦ z k) A 0) ω = y} =
      π y * ∑' z : V, κ y {z} * κ.killedGreenENNReal A z x := by
  rw [hitting_eq_tsum_killedGreenENNReal_mul_step κ hx hy,
    ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun z ↦ ?_
  rw [← mul_assoc, mul_killedGreenENNReal_symm κ hrev A x z, mul_right_comm, hrev z y, mul_assoc]

/-- Symmetric-kernel specialization of the time-reversed first-hitting identity. -/
theorem hitting_eq_tsum_killedGreenENNReal (κ : Kernel V V) [IsMarkovKernel κ]
    (hsym : ∀ u v : V, κ u {v} = κ v {u}) {A : Set V} {x y : V} (hx : x ∉ A) (hy : y ∈ A) :
    markovChainLaw (Measure.dirac x) κ
        {ω | hittingAfter (fun k z ↦ z k) A 0 ω ≠ ⊤ ∧
          stoppedValue (fun k z ↦ z k) (hittingAfter (fun k z ↦ z k) A 0) ω = y} =
      ∑' z : V, κ y {z} * κ.killedGreenENNReal A z x := by
  simpa using mul_hitting_eq_mul_tsum_killedGreenENNReal κ (π := fun _ ↦ 1) (by simp [hsym]) hx hy

end ReversibilityAndHarmonicity

/-! ### 3. Diagonal Escape Formula, Off-Diagonal Factorization, and Irreducible Finiteness -/

section EscapeAndFactorization

private lemma measurableSet_stopping_lt_stopping {V : Type*} [MeasurableSpace V]
    {σ τ : (ℕ → V) → WithTop ℕ}
    (hσ : IsStoppingTime (Filtration.piLE (X := fun _ : ℕ ↦ V)) σ)
    (hτ : IsStoppingTime (Filtration.piLE (X := fun _ : ℕ ↦ V)) τ) :
    MeasurableSet[hσ.measurableSpace] {ω | σ ω < τ ω} := by
  rw [show {ω : ℕ → V | σ ω < τ ω} = {ω | τ ω ≤ σ ω}ᶜ by ext ω; simp]
  exact (hτ.measurableSet_stopping_time_le hσ).compl

private lemma hittingAfter_zero_eq_add_shift {V : Type*} {S : Set V} {ω : ℕ → V} {n : ℕ}
    (hlt : (n : WithTop ℕ) < hittingAfter (fun j z ↦ z j) S 0 ω) :
    hittingAfter (fun j z ↦ z j) S 0 ω =
      (n : WithTop ℕ) + hittingAfter (fun j z ↦ z j) S 0 ((shift V)^[n] ω) := by
  apply WithTop.eq_of_forall_le_coe_iff; intro m
  by_cases hnm : n ≤ m
  · obtain ⟨r, rfl⟩ : ∃ r, m = n + r := ⟨m - n, by omega⟩
    have hrhs : (n : WithTop ℕ) + hittingAfter (fun j z ↦ z j) S 0 ((shift V)^[n] ω) ≤
        WithTop.some (n + r) ↔
        hittingAfter (fun j z ↦ z j) S 0 ((shift V)^[n] ω) ≤ WithTop.some r := by
      induction hittingAfter (fun j z ↦ z j) S 0 ((shift V)^[n] ω) using WithTop.recTopCoe with
      | top => simp
      | coe s =>
        change ((n + s : ℕ) : WithTop ℕ) ≤ ((n + r : ℕ) : WithTop ℕ) ↔
          ((s : ℕ) : WithTop ℕ) ≤ ((r : ℕ) : WithTop ℕ)
        rw [Nat.cast_le, Nat.cast_le]; omega
    rw [hrhs, hittingAfter_le_iff (i := n + r), hittingAfter_le_iff (i := r)]
    simp only [Set.mem_Icc, Nat.zero_le, true_and, shift_iterate_apply]
    refine ⟨fun ⟨j, hj2, hjS⟩ ↦ ?_, fun ⟨j, hj2, hjS⟩ ↦ ⟨n + j, by omega, by rwa [Nat.add_comm]⟩⟩
    have hnj : n ≤ j := by
      by_contra hgt; exact (lt_hittingAfter_zero_iff S ω n).mp hlt j (by omega) hjS
    exact ⟨j - n, by omega, by rwa [Nat.sub_add_cancel hnj]⟩
  · refine iff_of_false (fun hle ↦ ?_) ?_
    · rw [← Nat.cast_withTop] at hle
      have hltm := Nat.cast_lt.mp (lt_of_lt_of_le hlt hle); omega
    · induction ht : hittingAfter (fun j z ↦ z j) S 0 ((shift V)^[n] ω) using WithTop.recTopCoe with
      | top => simp
      | coe s =>
        intro hle; change ((n + s : ℕ) : WithTop ℕ) ≤ ((m : ℕ) : WithTop ℕ) at hle
        have := Nat.cast_le.mp hle; omega

private lemma hittingAfter_add_one_eq_add_shift {V : Type*} (S : Set V) (ω : ℕ → V) (n : ℕ) :
    hittingAfter (fun j z ↦ z j) S (n + 1) ω =
      (n : WithTop ℕ) + hittingAfter (fun j z ↦ z j) S 1 ((shift V)^[n] ω) := by
  apply WithTop.eq_of_forall_le_coe_iff; intro m
  by_cases hnm : n + 1 ≤ m
  · obtain ⟨r, rfl⟩ : ∃ r, m = n + (r + 1) := ⟨m - n - 1, by omega⟩
    have hrhs : (n : WithTop ℕ) + hittingAfter (fun j z ↦ z j) S 1 ((shift V)^[n] ω) ≤
        WithTop.some (n + (r + 1)) ↔
        hittingAfter (fun j z ↦ z j) S 1 ((shift V)^[n] ω) ≤ WithTop.some (r + 1) := by
      induction hittingAfter (fun j z ↦ z j) S 1 ((shift V)^[n] ω) using WithTop.recTopCoe with
      | top => simp
      | coe s =>
        change ((n + s : ℕ) : WithTop ℕ) ≤ ((n + (r + 1) : ℕ) : WithTop ℕ) ↔
          ((s : ℕ) : WithTop ℕ) ≤ ((r + 1 : ℕ) : WithTop ℕ)
        rw [Nat.cast_le, Nat.cast_le]; omega
    rw [hrhs, hittingAfter_le_iff (i := n + (r + 1)), hittingAfter_le_iff (i := r + 1)]
    simp only [Set.mem_Icc, shift_iterate_apply]
    exact ⟨fun ⟨j, ⟨hj1, hj2⟩, hjS⟩ ↦
        ⟨j - n, ⟨by omega, by omega⟩, by rwa [Nat.sub_add_cancel (by omega)]⟩,
      fun ⟨j, ⟨hj1, hj2⟩, hjS⟩ ↦ ⟨n + j, ⟨by omega, by omega⟩, by rwa [Nat.add_comm]⟩⟩
  · refine iff_of_false (fun hle ↦ ?_) ?_
    · rw [← Nat.cast_withTop] at hle; exact hnm (Nat.cast_le.mp ((le_hittingAfter ω).trans hle))
    · induction ht : hittingAfter (fun j z ↦ z j) S 1 ((shift V)^[n] ω) using WithTop.recTopCoe with
      | top => simp
      | coe s =>
        intro hle
        have hlec : ((1 : ℕ) : WithTop ℕ) ≤
            hittingAfter (fun j z ↦ z j) S 1 ((shift V)^[n] ω) := le_hittingAfter _
        rw [ht, ← Nat.cast_withTop] at hlec; have h1s := Nat.cast_le.mp hlec
        change ((n + s : ℕ) : WithTop ℕ) ≤ ((m : ℕ) : WithTop ℕ) at hle
        have := Nat.cast_le.mp hle; omega

private lemma withTop_add_lt_add_left_iff (n : ℕ) (a b : WithTop ℕ) :
    (n : WithTop ℕ) + a < (n : WithTop ℕ) + b ↔ a < b := by
  induction a using WithTop.recTopCoe with
  | top => simp
  | coe r =>
    induction b using WithTop.recTopCoe with
    | top => change ((n + r : ℕ) : WithTop ℕ) < ⊤ ↔ ((r : ℕ) : WithTop ℕ) < ⊤; simp
    | coe s =>
      change ((n + r : ℕ) : WithTop ℕ) < ((n + s : ℕ) : WithTop ℕ) ↔
        ((r : ℕ) : WithTop ℕ) < ((s : ℕ) : WithTop ℕ)
      simp only [Nat.cast_lt]; omega

private lemma successiveVisit_succ_lt_hittingAfter_eq {V : Type*} (A : Set V) (y : V) (k : ℕ) :
    ({ω : ℕ → V | successiveVisit (fun n x ↦ x n) y k ω < hittingAfter (fun n x ↦ x n) A 0 ω} ∩
        {ω | successiveVisit (fun n x ↦ x n) y k ω ≠ ⊤}) ∩
      stoppedValue (fun n ↦ (shift V)^[n]) (successiveVisit (fun n x ↦ x n) y k) ⁻¹'
        {z | hittingAfter (fun n z ↦ z n) {y} 1 z < hittingAfter (fun n z ↦ z n) A 0 z} =
      {ω | successiveVisit (fun n x ↦ x n) y (k + 1) ω < hittingAfter (fun n x ↦ x n) A 0 ω} := by
  ext ω; simp only [mem_inter_iff, mem_ofPred_eq, mem_preimage]
  induction h : successiveVisit (fun n (x : ℕ → V) ↦ x n) y k ω using WithTop.recTopCoe with
  | top =>
    have hle : successiveVisit (fun n (x : ℕ → V) ↦ x n) y k ω ≤
        successiveVisit (fun n (x : ℕ → V) ↦ x n) y (k + 1) ω :=
      successiveVisit_monotone (fun n (x : ℕ → V) ↦ x n) y ω (Nat.le_succ k)
    rw [h, top_le_iff] at hle; simp [hle]
  | coe n =>
    rw [successiveVisit_succ_eq_hittingAfter h,
      stoppedValue_eq_of_eq_coe (u := fun m ↦ (shift V)^[m]) h]
    simp only [ne_eq, WithTop.coe_ne_top, not_false_eq_true, and_true]
    refine ⟨fun ⟨hlt, hret⟩ ↦ ?_, fun hlt2 ↦ ?_⟩
    · rw [hittingAfter_zero_eq_add_shift hlt, hittingAfter_add_one_eq_add_shift]
      exact (withTop_add_lt_add_left_iff n _ _).mpr hret
    · have hlt1 := lt_of_le_of_lt ((Nat.cast_le.mpr (Nat.le_succ n)).trans (le_hittingAfter ω)) hlt2
      rw [hittingAfter_zero_eq_add_shift hlt1, hittingAfter_add_one_eq_add_shift] at hlt2
      exact ⟨hlt1, (withTop_add_lt_add_left_iff n _ _).mp hlt2⟩

variable {V : Type*} [MeasurableSpace V] [MeasurableSingletonClass V]

private lemma markovChainLaw_successiveVisit_lt_hittingAfter (κ : Kernel V V) [IsMarkovKernel κ]
    {A : Set V} (hA : MeasurableSet A) (x y : V) (k : ℕ) :
    markovChainLaw (Measure.dirac x) κ
        {ω | successiveVisit (fun n x ↦ x n) y k ω < hittingAfter (fun n x ↦ x n) A 0 ω} =
      markovChainLaw (Measure.dirac x) κ
        {ω | hittingAfter (fun n x ↦ x n) {y} 0 ω < hittingAfter (fun n x ↦ x n) A 0 ω} *
      (markovChainLaw (Measure.dirac y) κ
        {ω | hittingAfter (fun n x ↦ x n) {y} 1 ω < hittingAfter (fun n x ↦ x n) A 0 ω}) ^ k := by
  have hτA : IsStoppingTime (Filtration.piLE (X := fun _ : ℕ ↦ V))
      (hittingAfter (fun n x ↦ x n) A 0) :=
    Filtration.adapted_piLE.isStoppingTime_hittingAfter (n := 0) hA
  induction k with
  | zero => simp [successiveVisit_zero]
  | succ k ih =>
    set σ := successiveVisit (fun n (x : ℕ → V) ↦ x n) y k
    have hσ : IsStoppingTime (Filtration.piLE (X := fun _ : ℕ ↦ V)) σ :=
      Filtration.adapted_piLE.isStoppingTime_successiveVisit (measurableSet_singleton y) k
    have hE_meas := measurableSet_stopping_lt_stopping hσ hτA
    have hθ : Measurable (stoppedValue (fun n ↦ (shift V)^[n]) σ) :=
      measurable_stoppedValue_of_countable (fun n ↦ measurable_shift_iterate n) hσ.measurable'
    have hD : MeasurableSet
        {z : ℕ → V | hittingAfter (fun n z ↦ z n) {y} 1 z < hittingAfter (fun n z ↦ z n) A 0 z} :=
      measurableSet_lt (Filtration.adapted_piLE.isStoppingTime_hittingAfter (n := 1)
        (measurableSet_singleton y)).measurable' hτA.measurable'
    have hlaw := Measure.markovChainLaw_restrict_map_stoppedValue_shift_iterate_eq_smul
      (Measure.dirac x) κ hσ hE_meas (y := y) fun ω hω ↦ by
        obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp hω.2; rw [stoppedValue_eq_of_eq_coe hn.symm]
        exact (successiveVisit_eq_coe_iff (X := fun m (z : ℕ → V) ↦ z m)).mp hn.symm |>.1
    have hinter : {ω : ℕ → V | σ ω < hittingAfter (fun n x ↦ x n) A 0 ω} ∩ {ω | σ ω ≠ ⊤} =
        {ω | σ ω < hittingAfter (fun n x ↦ x n) A 0 ω} :=
      Set.inter_eq_left.mpr fun ω hlt ↦ ne_top_of_lt hlt
    rw [← successiveVisit_succ_lt_hittingAfter_eq A y k, Set.inter_comm,
      ← Measure.restrict_apply (hD.preimage hθ), ← Measure.map_apply hθ hD, hlaw, hinter,
      smul_apply, smul_eq_mul, ih, pow_succ, mul_assoc]

/-- Universal renewal representation of `killedGreenENNReal`. -/
theorem killedGreenENNReal_eq_hitBefore_mul_inv_sub (κ : Kernel V V) [IsMarkovKernel κ]
    {A : Set V} (hA : MeasurableSet A) (x y : V) :
    κ.killedGreenENNReal A x y = markovChainLaw (Measure.dirac x) κ
      {ω | hittingAfter (fun n z ↦ z n) {y} 0 ω < hittingAfter (fun n z ↦ z n) A 0 ω} *
      (1 - markovChainLaw (Measure.dirac y) κ
        {ω | hittingAfter (fun n z ↦ z n) {y} 1 ω < hittingAfter (fun n z ↦ z n) A 0 ω})⁻¹ := by
  let P := markovChainLaw (Measure.dirac x) κ
  let σ (k : ℕ) := successiveVisit (fun n (ω : ℕ → V) ↦ ω n) y k
  let τA := hittingAfter (fun n (ω : ℕ → V) ↦ ω n) A 0
  let cell (k n : ℕ) : Set (ℕ → V) := {ω | σ k ω = (n : WithTop ℕ)} ∩ {ω | (n : WithTop ℕ) < τA ω}
  have hcell_m (k n : ℕ) : MeasurableSet (cell k n) :=
    ((Filtration.adapted_piLE.isStoppingTime_successiveVisit
        (measurableSet_singleton y) k).measurableSet_eq (n : ℕ) |> Filtration.piLE.le n _).inter
    (measurableSet_lt measurable_const
      (Filtration.adapted_piLE.isStoppingTime_hittingAfter (n := 0) hA).measurable')
  have hn_union (n : ℕ) : {ω : ℕ → V | (n : WithTop ℕ) < τA ω ∧ ω n = y} = ⋃ k : ℕ, cell k n := by
    ext ω; simp only [cell, mem_ofPred_eq, mem_iUnion, mem_inter_iff]
    exact ⟨fun ⟨hlt, hyn⟩ ↦ ⟨visitCount (fun i ↦ ω i) y n,
        (successiveVisit_eq_coe_iff (X := fun m (z : ℕ → V) ↦ z m)).mpr ⟨hyn, rfl⟩, hlt⟩,
      fun ⟨k, hσ, hlt⟩ ↦
        ⟨hlt, ((successiveVisit_eq_coe_iff (X := fun m (z : ℕ → V) ↦ z m)).mp hσ).1⟩⟩
  have hn_disj (n : ℕ) : Pairwise (Disjoint on fun k : ℕ ↦ cell k n) := fun k₁ k₂ hne ↦ by
    rw [Function.onFun, Set.disjoint_left]; rintro ω ⟨h1, _⟩ ⟨h2, _⟩
    exact hne ((((successiveVisit_eq_coe_iff (X := fun m (z : ℕ → V) ↦ z m)).mp h1).2).symm.trans
      ((successiveVisit_eq_coe_iff (X := fun m (z : ℕ → V) ↦ z m)).mp h2).2)
  have hk_union (k : ℕ) : {ω : ℕ → V | σ k ω < τA ω} = ⋃ n : ℕ, cell k n := by
    ext ω; simp only [cell, mem_ofPred_eq, mem_iUnion, mem_inter_iff]
    refine ⟨fun hlt ↦ ?_, fun ⟨n, hσ, hlt⟩ ↦ hσ.symm ▸ hlt⟩
    obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_lt hlt)
    exact ⟨n, hn.symm, hn.trans_lt hlt⟩
  have hk_disj (k : ℕ) : Pairwise (Disjoint on fun n : ℕ ↦ cell k n) := fun n₁ n₂ hne ↦ by
    rw [Function.onFun, Set.disjoint_left]; rintro ω ⟨h1, _⟩ ⟨h2, _⟩
    exact hne (Nat.cast_inj.mp (h1.symm.trans h2))
  rw [κ.killedGreenENNReal_eq_tsum_lt_hittingAfter hA x y]
  have hcomm : ∑' n : ℕ, P {ω | (n : WithTop ℕ) < τA ω ∧ ω n = y} =
      ∑' k : ℕ, P {ω | σ k ω < τA ω} := by
    simp_rw [hn_union, hk_union, measure_iUnion (hn_disj _) (fun k ↦ hcell_m k _),
      measure_iUnion (hk_disj _) (fun n ↦ hcell_m _ n)]
    exact tsum_comm
  rw [hcomm]; dsimp only [P, σ, τA]
  simp_rw [markovChainLaw_successiveVisit_lt_hittingAfter κ hA x y]
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]

/-- **Universal diagonal killed Green formula** for measurable `A` and `x ∉ A`. -/
theorem killedGreenENNReal_self_of_notMem (κ : Kernel V V) [IsMarkovKernel κ] {A : Set V}
    (hA : MeasurableSet A) {x : V} (hx : x ∉ A) :
    κ.killedGreenENNReal A x x = (markovChainLaw (Measure.dirac x) κ
      {ω | hittingAfter (fun k z ↦ z k) A 0 ω ≤ hittingAfter (fun k z ↦ z k) {x} 1 ω})⁻¹ := by
  have h0 : markovChainLaw (Measure.dirac x) κ
      {ω | hittingAfter (fun n z ↦ z n) {x} 0 ω < hittingAfter (fun n z ↦ z n) A 0 ω} = 1 := by
    rw [← hitBeforeEvent_def, ← κ.ennrealHitBeforeProb_def]
    exact κ.ennrealHitBeforeProb_of_mem_left (measurableSet_singleton x) hA rfl hx
  rw [killedGreenENNReal_eq_hitBefore_mul_inv_sub κ hA x x, h0, one_mul]; congr 1
  have hm : MeasurableSet
      {ω : ℕ → V | hittingAfter (fun n z ↦ z n) {x} 1 ω < hittingAfter (fun n z ↦ z n) A 0 ω} :=
    measurableSet_lt (Filtration.adapted_piLE.isStoppingTime_hittingAfter (n := 1)
      (measurableSet_singleton x)).measurable'
      (Filtration.adapted_piLE.isStoppingTime_hittingAfter (n := 0) hA).measurable'
  rw [← prob_compl_eq_one_sub hm]; congr 1; ext ω; simp only [mem_compl_iff, mem_ofPred_eq, not_lt]

/-- Real-valued universal diagonal killed Green formula for measurable `A` and `x ∉ A`. -/
theorem killedGreen_self_of_notMem (κ : Kernel V V) [IsMarkovKernel κ] {A : Set V}
    (hA : MeasurableSet A) {x : V} (hx : x ∉ A) :
    κ.killedGreen A x x = ((markovChainLaw (Measure.dirac x) κ).real
      {ω | hittingAfter (fun k z ↦ z k) A 0 ω ≤ hittingAfter (fun k z ↦ z k) {x} 1 ω})⁻¹ := by
  rw [killedGreen_def, killedGreenENNReal_self_of_notMem κ hA hx, ENNReal.toReal_inv,
    measureReal_def]

/-- Outside a measurable killing set `A`, every finite diagonal killed Green value satisfies
`1 ≤ κ.killedGreen A x x`. -/
theorem one_le_killedGreen_self_of_notMem (κ : Kernel V V) [IsMarkovKernel κ] {A : Set V}
    (hA : MeasurableSet A) {x : V} (hx : x ∉ A) (hfin : κ.killedGreenENNReal A x x ≠ ⊤) :
    1 ≤ κ.killedGreen A x x := by
  have hinv := killedGreenENNReal_self_of_notMem κ hA hx
  have hp_pos : 0 < (markovChainLaw (Measure.dirac x) κ).real
      {ω | hittingAfter (fun k z ↦ z k) A 0 ω ≤ hittingAfter (fun k z ↦ z k) {x} 1 ω} :=
    ENNReal.toReal_pos (fun h0 ↦ hfin (by rw [hinv, h0, ENNReal.inv_zero])) (measure_ne_top _ _)
  rw [killedGreen_self_of_notMem κ hA hx]
  exact (one_le_inv₀ hp_pos).mpr
    (by simpa [measureReal_def] using ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one)

/-- **Strict-inequality diagonal escape formula** in `ℝ≥0∞` under vanishing joint non-hitting. -/
theorem killedGreenENNReal_self_eq_inv_lt (κ : Kernel V V) [IsMarkovKernel κ] {A : Set V}
    (hA : MeasurableSet A) {x : V} (hx : x ∉ A)
    (hno_both : markovChainLaw (Measure.dirac x) κ
      {ω | hittingAfter (fun k z ↦ z k) A 0 ω = ⊤ ∧
        hittingAfter (fun k z ↦ z k) {x} 1 ω = ⊤} = 0) :
    κ.killedGreenENNReal A x x = (markovChainLaw (Measure.dirac x) κ
      {ω | hittingAfter (fun k z ↦ z k) A 0 ω < hittingAfter (fun k z ↦ z k) {x} 1 ω})⁻¹ := by
  rw [killedGreenENNReal_self_of_notMem κ hA hx]; congr 1
  let S_le := {ω : ℕ → V |
    hittingAfter (fun k z ↦ z k) A 0 ω ≤ hittingAfter (fun k z ↦ z k) {x} 1 ω}
  let S_lt := {ω : ℕ → V |
    hittingAfter (fun k z ↦ z k) A 0 ω < hittingAfter (fun k z ↦ z k) {x} 1 ω}
  have hsub : S_le \ S_lt ⊆ {ω | hittingAfter (fun k z ↦ z k) A 0 ω = ⊤ ∧
      hittingAfter (fun k z ↦ z k) {x} 1 ω = ⊤} := by
    rintro ω ⟨hle, hnotlt⟩; simp only [S_le, S_lt, mem_ofPred_eq, not_lt] at hle hnotlt
    have heq := le_antisymm hle hnotlt
    by_cases htop : hittingAfter (fun k z ↦ z k) A 0 ω = ⊤
    · exact ⟨htop, heq ▸ htop⟩
    · obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp htop
      have hmem : stoppedValue (fun k z ↦ z k)
          (hittingAfter (fun k z ↦ z k) {x} 1) ω ∈ ({x} : Set V) :=
        hittingAfter_mem_set_of_ne_top (heq ▸ htop)
      rw [stoppedValue_eq_of_eq_coe (heq.symm.trans hm.symm), Set.mem_singleton_iff] at hmem
      exact (hx (hmem ▸ (hittingAfter_zero_eq_coe_iff.mp hm.symm).2)).elim
  refine le_antisymm ?_ (measure_mono fun ω h ↦ by
    simp only [mem_ofPred_eq] at h ⊢; exact le_of_lt h)
  have h0 := nonpos_iff_eq_zero.mp ((measure_mono hsub).trans_eq hno_both)
  have hunion : S_le ⊆ S_lt ∪ (S_le \ S_lt) := fun ω hω ↦
    if h : ω ∈ S_lt then Or.inl h else Or.inr ⟨hω, h⟩
  exact ((measure_mono hunion).trans (measure_union_le _ _)).trans_eq (by simp [S_lt, h0])

/-- Real-valued strict-inequality diagonal escape formula under vanishing joint non-hitting. -/
theorem killedGreen_self_eq_inv_lt (κ : Kernel V V) [IsMarkovKernel κ] {A : Set V}
    (hA : MeasurableSet A) {x : V} (hx : x ∉ A)
    (hno_both : markovChainLaw (Measure.dirac x) κ
      {ω | hittingAfter (fun k z ↦ z k) A 0 ω = ⊤ ∧
        hittingAfter (fun k z ↦ z k) {x} 1 ω = ⊤} = 0) :
    κ.killedGreen A x x = ((markovChainLaw (Measure.dirac x) κ).real
      {ω | hittingAfter (fun k z ↦ z k) A 0 ω < hittingAfter (fun k z ↦ z k) {x} 1 ω})⁻¹ := by
  rw [killedGreen_def, killedGreenENNReal_self_eq_inv_lt κ hA hx hno_both, ENNReal.toReal_inv,
    measureReal_def]

/-- At a recurrent state `κ.IsRecurrent x` with `x ∉ A`, the strict-inequality diagonal escape
formula holds unconditionally. -/
theorem killedGreen_self_of_isRecurrent (κ : Kernel V V) [IsMarkovKernel κ] {A : Set V}
    (hA : MeasurableSet A) {x : V} (hx : x ∉ A) (hrec : κ.IsRecurrent x) :
    κ.killedGreen A x x = ((markovChainLaw (Measure.dirac x) κ).real
      {ω | hittingAfter (fun k z ↦ z k) A 0 ω < hittingAfter (fun k z ↦ z k) {x} 1 ω})⁻¹ := by
  refine killedGreen_self_eq_inv_lt κ hA hx
    (measure_mono_null (t := {ω | hittingAfter (fun k z ↦ z k) {x} 1 ω = ⊤}) (fun _ h ↦ h.2) ?_)
  rw [show {ω : ℕ → V | hittingAfter (fun k z ↦ z k) {x} 1 ω = ⊤} =
    {ω | hittingAfter (fun k z ↦ z k) {x} 1 ω ≠ ⊤}ᶜ by ext ω; simp]
  exact (prob_compl_eq_zero_iff (measurableSet_hittingAfter_coord_ne_top
    (measurableSet_singleton x) 1)).mpr (isRecurrent_iff.mp hrec)

/-- When `A` is entered almost surely from `x ∉ A`, the strict-inequality diagonal escape formula
holds unconditionally. -/
theorem killedGreen_self_of_hittingAfter_ne_top (κ : Kernel V V) [IsMarkovKernel κ] {A : Set V}
    (hA : MeasurableSet A) {x : V} (hx : x ∉ A)
    (hhit : markovChainLaw (Measure.dirac x) κ {ω | hittingAfter (fun k z ↦ z k) A 0 ω ≠ ⊤} = 1) :
    κ.killedGreen A x x = ((markovChainLaw (Measure.dirac x) κ).real
      {ω | hittingAfter (fun k z ↦ z k) A 0 ω < hittingAfter (fun k z ↦ z k) {x} 1 ω})⁻¹ := by
  refine killedGreen_self_eq_inv_lt κ hA hx
    (measure_mono_null (t := {ω | hittingAfter (fun k z ↦ z k) A 0 ω = ⊤}) (fun _ h ↦ h.1) ?_)
  rw [show {ω : ℕ → V | hittingAfter (fun k z ↦ z k) A 0 ω = ⊤} =
    {ω | hittingAfter (fun k z ↦ z k) A 0 ω ≠ ⊤}ᶜ by ext ω; simp]
  exact (prob_compl_eq_zero_iff (measurableSet_hittingAfter_coord_ne_top hA 0)).mpr hhit

/-- **Off-diagonal killed Green factorization** in `ℝ≥0∞`. -/
theorem killedGreenENNReal_eq_hitBefore_mul_self (κ : Kernel V V) [IsMarkovKernel κ] {A : Set V}
    (hA : MeasurableSet A) (x y : V) :
    κ.killedGreenENNReal A x y = markovChainLaw (Measure.dirac x) κ
      {ω | hittingAfter (fun k z ↦ z k) {y} 0 ω < hittingAfter (fun k z ↦ z k) A 0 ω} *
      κ.killedGreenENNReal A y y := by
  by_cases hy : y ∈ A
  · simp [hy]
  · have hy0 : markovChainLaw (Measure.dirac y) κ
        {ω | hittingAfter (fun n z ↦ z n) {y} 0 ω < hittingAfter (fun n z ↦ z n) A 0 ω} = 1 := by
      rw [← hitBeforeEvent_def, ← κ.ennrealHitBeforeProb_def]
      exact κ.ennrealHitBeforeProb_of_mem_left (measurableSet_singleton y) hA rfl hy
    rw [killedGreenENNReal_eq_hitBefore_mul_inv_sub κ hA x y,
      killedGreenENNReal_eq_hitBefore_mul_inv_sub κ hA y y, hy0, one_mul]

/-- **Real-valued off-diagonal killed Green factorization** for measurable `A`. -/
theorem killedGreen_eq_hitBefore_mul_self (κ : Kernel V V) [IsMarkovKernel κ] {A : Set V}
    (hA : MeasurableSet A) (x y : V) :
    κ.killedGreen A x y = (markovChainLaw (Measure.dirac x) κ).real
      {ω | hittingAfter (fun k z ↦ z k) {y} 0 ω < hittingAfter (fun k z ↦ z k) A 0 ω} *
      κ.killedGreen A y y := by
  rw [killedGreen_def, killedGreen_def, killedGreenENNReal_eq_hitBefore_mul_self κ hA x y,
    ENNReal.toReal_mul, measureReal_def]

/-- Bridge of off-diagonal killed Green factorization to `Kernel.hitBeforeProb`. -/
theorem killedGreen_eq_hitBeforeProb_mul_self (κ : Kernel V V) [IsMarkovKernel κ] {A : Set V}
    (hA : MeasurableSet A) (x y : V) :
    κ.killedGreen A x y = κ.hitBeforeProb {y} A x * κ.killedGreen A y y := by
  rw [κ.hitBeforeProb_def, hitBeforeEvent_def]; exact κ.killedGreen_eq_hitBefore_mul_self hA x y

/-- **Automatic finiteness of `killedGreenENNReal`** on any countable `Measure.count`-irreducible
Markov chain whenever `A.Nonempty`. -/
theorem killedGreenENNReal_ne_top_of_nonempty [Countable V] (κ : Kernel V V) [IsMarkovKernel κ]
    [Kernel.IsIrreducible Measure.count κ] {A : Set V} (hA : A.Nonempty) (x y : V) :
    κ.killedGreenENNReal A x y ≠ ⊤ := by
  classical
  have hAm : MeasurableSet A := A.to_countable.measurableSet
  by_cases hyA : y ∈ A; · simp [hyA]
  obtain ⟨a, ha⟩ := hA; have hya : y ≠ a := fun h ↦ hyA (h ▸ ha)
  obtain ⟨m, hm⟩ := (Kernel.reaches_def y a).mp
    ((Kernel.isIrreducible_count_iff_forall_reaches.mp ‹_›) y a)
  have hm_pos : 0 < markovChainLaw (Measure.dirac y) κ {ω | ω m = a} := by
    rwa [Measure.markovChainLaw_setOf_apply_eq_comp, Measure.dirac_bind (Kernel.measurable _)]
  rw [show {ω : ℕ → V | ω m = a} =
      (fun ω (i : Fin (m + 1)) ↦ ω i.1) ⁻¹' {w | w (Fin.last m) = a} by ext ω; simp,
    markovChainLaw_prefix_set_eq_tsum] at hm_pos
  obtain ⟨w, hw_pos⟩ : ∃ w : Fin (m + 1) → V,
      0 < ({w : Fin (m + 1) → V | w (Fin.last m) = a} ∩ {w | w 0 = y}).indicator
        (fun w ↦ ∏ i : Fin m, κ (w i.castSucc) {w i.succ}) w := by
    by_contra! hall; exact hm_pos.ne' (tsum_eq_zero_iff.mpr fun w ↦ nonpos_iff_eq_zero.mp (hall w))
  have hw : w (Fin.last m) = a ∧ w 0 = y := by
    by_contra hnot; rw [Set.indicator_of_notMem hnot] at hw_pos; exact lt_irrefl 0 hw_pos
  rw [Set.indicator_of_mem hw] at hw_pos
  let Sy : Finset (Fin (m + 1)) := Finset.univ.filter fun i ↦ w i = y
  have h0_mem : (0 : Fin (m + 1)) ∈ Sy := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw.2⟩
  let r : Fin (m + 1) := Sy.max' ⟨0, h0_mem⟩
  have hr_wy : w r = y := (Finset.mem_filter.mp (Sy.max'_mem ⟨0, h0_mem⟩)).2
  have hr_lt : r.1 < m := by
    by_contra hge
    exact hya (hr_wy.symm.trans ((Fin.ext (by simp [Fin.val_last]; omega) : r = Fin.last m) ▸ hw.1))
  set k : ℕ := m - r.1; let u : Fin (k + 1) → V := fun j ↦ w ⟨r.1 + j.1, by omega⟩
  have hu0 : u 0 = y := by simpa [u] using hr_wy
  have hulast : u (Fin.last k) = a := by
    simpa [u, (Fin.ext (by simp [Fin.val_last]; omega) :
      (⟨r.1 + k, by omega⟩ : Fin (m + 1)) = Fin.last m)] using hw.1
  have hu_not_y : ∀ j : Fin (k + 1), 1 ≤ j.1 → u j ≠ y := fun j hj1 huj ↦ by
    have hle := Sy.le_max' ⟨r.1 + j.1, by omega⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, huj⟩)
    change r.1 + j.1 ≤ r.1 at hle; omega
  have hu_prod_pos : 0 < ∏ j : Fin k, κ (u j.castSucc) {u j.succ} := by
    rw [pos_iff_ne_zero, Finset.prod_ne_zero_iff]; intro j _
    let idx : Fin m := ⟨r.1 + j.1, by omega⟩
    rw [show u j.castSucc = w idx.castSucc from rfl,
      show u j.succ = w idx.succ by simp [u, idx, Nat.add_assoc]]
    exact (Finset.prod_ne_zero_iff.mp hw_pos.ne') idx (Finset.mem_univ idx)
  have hcyl_sub : ((fun ω (j : Fin (k + 1)) ↦ ω j.1) ⁻¹' ({u} : Set (Fin (k + 1) → V))) ⊆
      {ω : ℕ → V | hittingAfter (fun n z ↦ z n) A 0 ω ≤
        hittingAfter (fun n z ↦ z n) {y} 1 ω} := fun ω hω ↦ by
    have hω_eq : ∀ j : Fin (k + 1), ω j.1 = u j := congrFun hω
    have hleA : hittingAfter (fun n z ↦ z n) A 0 ω ≤ (k : WithTop ℕ) :=
      hittingAfter_le_of_mem (u := fun n (z : ℕ → V) ↦ z n) (i := k) (Nat.zero_le k) (by
        have hk := hω_eq (Fin.last k); simp only [Fin.val_last] at hk
        change ω k ∈ A; rw [hk, hulast]; exact ha)
    refine hleA.trans (le_of_not_gt fun hlt ↦ ?_)
    have hex : hittingAfter (fun n z ↦ z n) {y} 1 ω ≤ WithTop.some (k - 1) := by
      induction ht : hittingAfter (fun n z ↦ z n) {y} 1 ω using WithTop.recTopCoe with
      | top => rw [ht] at hlt; exact absurd hlt not_top_lt
      | coe s =>
        rw [ht, ← Nat.cast_withTop] at hlt
        exact Nat.cast_le.mpr (Nat.le_sub_one_of_lt (Nat.cast_lt.mp hlt))
    rw [hittingAfter_le_iff (i := k - 1)] at hex
    obtain ⟨j, ⟨hj1, _⟩, hjy⟩ := hex; have hjlt : j < k + 1 := by omega
    exact hu_not_y ⟨j, hjlt⟩ hj1 ((hω_eq ⟨j, hjlt⟩).symm.trans hjy)
  have hprob_pos : 0 < markovChainLaw (Measure.dirac y) κ
      {ω | hittingAfter (fun n z ↦ z n) A 0 ω ≤ hittingAfter (fun n z ↦ z n) {y} 1 ω} := by
    refine lt_of_lt_of_le ?_ (measure_mono hcyl_sub)
    rw [markovChainLaw_prefix_set_eq_tsum, tsum_eq_single u]
    · rw [Set.indicator_of_mem (Set.mem_inter (Set.mem_singleton u) hu0)]; exact hu_prod_pos
    · intro v hvu; rw [Set.indicator_of_notMem fun h : v ∈ ({u} : Set _) ∩ {w | w 0 = y} ↦ hvu h.1]
  rw [killedGreenENNReal_eq_hitBefore_mul_self κ hAm x y]
  refine ENNReal.mul_ne_top (measure_ne_top _ _)
    ((killedGreenENNReal_self_of_notMem κ hAm hyA).symm ▸ ENNReal.inv_ne_top.mpr hprob_pos.ne')

end EscapeAndFactorization

end ProbabilityTheory.Kernel

end
