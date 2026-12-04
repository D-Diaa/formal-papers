module

public import Mathlib.Probability.CondVar
public import Mathlib.Probability.Distributions.Uniform

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Conditional Variance Tower and Pull-Out Identities

This module develops the tower law (law of total conditional variance) and predictable-multiplier
pull-out identities for `ProbabilityTheory.condVar` (`Var[X; μ | m]`), together with concrete
finite-probability witnesses on `Fin 2 → Bool`:

1. **Tower law for conditional variance**: for sub-σ-algebras `m₁ ≤ m₂ ≤ m₀` and `X ∈ L²(μ)`,
   `Var[X; μ | m₁] =ᵐ[μ] μ[Var[X; μ | m₂] | m₁] + Var[μ[X | m₂]; μ | m₁]`.
2. **Pull-out identities for conditional variance**: if `Y` is `m`-a.e.-strongly measurable (or
   `m`-strongly measurable) and both `X` and `Y * X` lie in `L²(μ)` — or if `Y` is a.e.-bounded —
   then `Var[Y * X; μ | m] =ᵐ[μ] Y ^ 2 * Var[X; μ | m]`, along with right-multiplication versions.
3. **Predictable-multiplier tower law**: combining the tower law with the pull-out identities,
   for `m₁ ≤ m₂ ≤ m₀` and `m₂`-measurable `Y` (under `Y * X ∈ L²(μ)` or a.e.-boundedness of
   `Y`),
   `Var[Y * X; μ | m₁] =ᵐ[μ] Var[μ[X | m₂] * Y; μ | m₁] + μ[Var[X; μ | m₂] * Y ^ 2 | m₁]`.
4. **Finite-space non-vacuity and sharpness witnesses**: explicit constructions on `Fin 2 → Bool`
   equipped with the uniform probability measure `Measure.uniformOfFinset Finset.univ` showing that
   all three terms of the predictable-multiplier tower law can be simultaneously strictly positive
   for a strict tower `m₁ < m₂ < m₀`, and that dropping `m`-measurability of `Y` breaks the
   pull-out identity.

## Main declarations

* `ProbabilityTheory.condVar_tower`
* `ProbabilityTheory.condVar_mul_of_aestronglyMeasurable_left`,
  `ProbabilityTheory.condVar_mul_of_stronglyMeasurable_left`,
  `ProbabilityTheory.condVar_mul_of_bdd_ae_left`
* `ProbabilityTheory.condVar_mul_of_aestronglyMeasurable_right`,
  `ProbabilityTheory.condVar_mul_of_stronglyMeasurable_right`,
  `ProbabilityTheory.condVar_mul_of_bdd_ae_right`
* `ProbabilityTheory.condVar_mul_tower`,
  `ProbabilityTheory.condVar_mul_tower_of_stronglyMeasurable`,
  `ProbabilityTheory.condVar_mul_tower_of_bdd`
* `ProbabilityTheory.exists_nontrivial_condVar_mul_tower`,
  `ProbabilityTheory.exists_not_condVar_mul_of_not_measurable`
-/

public section

noncomputable section

open MeasureTheory Filter
open scoped ENNReal

namespace ProbabilityTheory

section TowerAndPullOut

/-- **Tower property of conditional variance** (law of total conditional variance): for
sub-σ-algebras `m₁ ≤ m₂ ≤ m₀` and a square-integrable real random variable `X`,
`Var[X; μ | m₁] =ᵐ[μ] μ[Var[X; μ | m₂] | m₁] + Var[μ[X | m₂]; μ | m₁]`. -/
theorem condVar_tower {Ω : Type*} {m₁ m₂ m₀ : MeasurableSpace Ω}
    (hm₁₂ : m₁ ≤ m₂) (hm₂ : m₂ ≤ m₀) {μ : Measure[m₀] Ω} [IsFiniteMeasure μ]
    {X : Ω → ℝ} (hX : MemLp X 2 μ) :
    Var[X; μ | m₁] =ᵐ[μ] μ[Var[X; μ | m₂] | m₁] + Var[μ[X | m₂]; μ | m₁] := by
  have hm₁ : m₁ ≤ m₀ := hm₁₂.trans hm₂
  have hEX₂ : MemLp (μ[X | m₂]) 2 μ := hX.condExp one_le_two
  have h1 := condVar_ae_eq_condExp_sq_sub_sq_condExp hm₁ hX
  have h2 := condVar_ae_eq_condExp_sq_sub_sq_condExp hm₂ hX
  have h3 := condVar_ae_eq_condExp_sq_sub_sq_condExp hm₁ hEX₂
  have h_sub : μ[Var[X; μ | m₂] | m₁] =ᵐ[μ]
      μ[μ[X ^ 2 | m₂] | m₁] - μ[μ[X | m₂] ^ 2 | m₁] :=
    (condExp_congr_ae h2).trans (condExp_sub integrable_condExp hEX₂.integrable_sq m₁)
  have h_sq : μ[μ[X ^ 2 | m₂] | m₁] =ᵐ[μ] μ[X ^ 2 | m₁] :=
    condExp_condExp_of_le hm₁₂ hm₂
  have h_ce : μ[μ[X | m₂] | m₁] =ᵐ[μ] μ[X | m₁] :=
    condExp_condExp_of_le hm₁₂ hm₂
  filter_upwards [h1, h_sub, h_sq, h3, h_ce] with ω hω1 hω_sub hω_sq hω3 hω_ce
  simp only [Pi.add_apply, Pi.sub_apply, Pi.pow_apply] at hω1 hω_sub hω_sq hω3 hω_ce ⊢
  rw [hω1, hω_sub, hω_sq, hω3, hω_ce]
  ring

private lemma memLp_mul_of_bdd_ae_left {Ω : Type*} {m m₀ : MeasurableSpace Ω}
    (hm : m ≤ m₀) {μ : Measure[m₀] Ω} {X Y : Ω → ℝ}
    (hY : AEStronglyMeasurable[m] Y μ) (hX : MemLp X 2 μ)
    (hY_bdd : ∃ C, ∀ᵐ ω ∂μ, |Y ω| ≤ C) :
    MemLp (Y * X) 2 μ := by
  obtain ⟨C, hC⟩ := hY_bdd
  have hY_top : MemLp Y ⊤ μ :=
    memLp_top_of_bound (hY.mono hm) C (by simpa only [Real.norm_eq_abs] using hC)
  exact hY_top.mul hX

/-- **Pull-out property of conditional variance** (left `AEStronglyMeasurable` multiplier):
if `Y` is `m`-a.e.-strongly measurable and both `X` and `Y * X` lie in `L²(μ)`, then
`Var[Y * X; μ | m] =ᵐ[μ] Y ^ 2 * Var[X; μ | m]`. -/
theorem condVar_mul_of_aestronglyMeasurable_left {Ω : Type*} {m m₀ : MeasurableSpace Ω}
    (hm : m ≤ m₀) {μ : Measure[m₀] Ω} [IsFiniteMeasure μ]
    {X Y : Ω → ℝ} (hY : AEStronglyMeasurable[m] Y μ) (hX : MemLp X 2 μ)
    (hYX : MemLp (Y * X) 2 μ) :
    Var[Y * X; μ | m] =ᵐ[μ] Y ^ 2 * Var[X; μ | m] := by
  have hYX_sq : Integrable (Y ^ 2 * X ^ 2) μ := by
    rw [← mul_pow]
    exact hYX.integrable_sq
  have hCE_sq : μ[Y ^ 2 * X ^ 2 | m] =ᵐ[μ] Y ^ 2 * μ[X ^ 2 | m] :=
    condExp_mul_of_aestronglyMeasurable_left (hY.pow 2) hYX_sq hX.integrable_sq
  have hCE : μ[Y * X | m] =ᵐ[μ] Y * μ[X | m] :=
    condExp_mul_of_aestronglyMeasurable_left hY (hYX.integrable one_le_two)
      (hX.integrable one_le_two)
  have hVarYX := condVar_ae_eq_condExp_sq_sub_sq_condExp hm hYX
  have hVarX := condVar_ae_eq_condExp_sq_sub_sq_condExp hm hX
  filter_upwards [hVarYX, hVarX, hCE_sq, hCE] with ω h1 h2 h3 h4
  simp only [Pi.mul_apply, Pi.pow_apply, Pi.sub_apply] at h1 h2 h3 h4 ⊢
  rw [show (Y * X) ^ 2 = Y ^ 2 * X ^ 2 from mul_pow Y X 2] at h1
  rw [h1, h2, h3, h4]
  ring

/-- **Pull-out property of conditional variance** (left `StronglyMeasurable` multiplier):
if `Y` is `m`-strongly measurable and both `X` and `Y * X` lie in `L²(μ)`, then
`Var[Y * X; μ | m] =ᵐ[μ] Y ^ 2 * Var[X; μ | m]`. -/
theorem condVar_mul_of_stronglyMeasurable_left {Ω : Type*} {m m₀ : MeasurableSpace Ω}
    (hm : m ≤ m₀) {μ : Measure[m₀] Ω} [IsFiniteMeasure μ]
    {X Y : Ω → ℝ} (hY : StronglyMeasurable[m] Y) (hX : MemLp X 2 μ)
    (hYX : MemLp (Y * X) 2 μ) :
    Var[Y * X; μ | m] =ᵐ[μ] Y ^ 2 * Var[X; μ | m] :=
  condVar_mul_of_aestronglyMeasurable_left hm hY.aestronglyMeasurable hX hYX

/-- **Pull-out property of conditional variance** (left a.e.-bounded multiplier):
if `Y` is `m`-a.e.-strongly measurable and a.e.-bounded, and `X` lies in `L²(μ)`, then
`Var[Y * X; μ | m] =ᵐ[μ] Y ^ 2 * Var[X; μ | m]`. -/
theorem condVar_mul_of_bdd_ae_left {Ω : Type*} {m m₀ : MeasurableSpace Ω}
    (hm : m ≤ m₀) {μ : Measure[m₀] Ω} [IsFiniteMeasure μ]
    {X Y : Ω → ℝ} (hY : AEStronglyMeasurable[m] Y μ) (hX : MemLp X 2 μ)
    (hY_bdd : ∃ C, ∀ᵐ ω ∂μ, |Y ω| ≤ C) :
    Var[Y * X; μ | m] =ᵐ[μ] Y ^ 2 * Var[X; μ | m] :=
  condVar_mul_of_aestronglyMeasurable_left hm hY hX
    (memLp_mul_of_bdd_ae_left hm hY hX hY_bdd)

/-- **Pull-out property of conditional variance** (right `AEStronglyMeasurable` multiplier):
if `Y` is `m`-a.e.-strongly measurable and both `X` and `X * Y` lie in `L²(μ)`, then
`Var[X * Y; μ | m] =ᵐ[μ] Var[X; μ | m] * Y ^ 2`. -/
theorem condVar_mul_of_aestronglyMeasurable_right {Ω : Type*} {m m₀ : MeasurableSpace Ω}
    (hm : m ≤ m₀) {μ : Measure[m₀] Ω} [IsFiniteMeasure μ]
    {X Y : Ω → ℝ} (hY : AEStronglyMeasurable[m] Y μ) (hX : MemLp X 2 μ)
    (hXY : MemLp (X * Y) 2 μ) :
    Var[X * Y; μ | m] =ᵐ[μ] Var[X; μ | m] * Y ^ 2 := by
  rw [mul_comm X Y, mul_comm (Var[X; μ | m]) (Y ^ 2)]
  exact condVar_mul_of_aestronglyMeasurable_left hm hY hX (by rwa [mul_comm])

/-- **Pull-out property of conditional variance** (right `StronglyMeasurable` multiplier):
if `Y` is `m`-strongly measurable and both `X` and `X * Y` lie in `L²(μ)`, then
`Var[X * Y; μ | m] =ᵐ[μ] Var[X; μ | m] * Y ^ 2`. -/
theorem condVar_mul_of_stronglyMeasurable_right {Ω : Type*} {m m₀ : MeasurableSpace Ω}
    (hm : m ≤ m₀) {μ : Measure[m₀] Ω} [IsFiniteMeasure μ]
    {X Y : Ω → ℝ} (hY : StronglyMeasurable[m] Y) (hX : MemLp X 2 μ)
    (hXY : MemLp (X * Y) 2 μ) :
    Var[X * Y; μ | m] =ᵐ[μ] Var[X; μ | m] * Y ^ 2 :=
  condVar_mul_of_aestronglyMeasurable_right hm hY.aestronglyMeasurable hX hXY

/-- **Pull-out property of conditional variance** (right a.e.-bounded multiplier):
if `Y` is `m`-a.e.-strongly measurable and a.e.-bounded, and `X` lies in `L²(μ)`, then
`Var[X * Y; μ | m] =ᵐ[μ] Var[X; μ | m] * Y ^ 2`. -/
theorem condVar_mul_of_bdd_ae_right {Ω : Type*} {m m₀ : MeasurableSpace Ω}
    (hm : m ≤ m₀) {μ : Measure[m₀] Ω} [IsFiniteMeasure μ]
    {X Y : Ω → ℝ} (hY : AEStronglyMeasurable[m] Y μ) (hX : MemLp X 2 μ)
    (hY_bdd : ∃ C, ∀ᵐ ω ∂μ, |Y ω| ≤ C) :
    Var[X * Y; μ | m] =ᵐ[μ] Var[X; μ | m] * Y ^ 2 := by
  rw [mul_comm X Y, mul_comm (Var[X; μ | m]) (Y ^ 2)]
  exact condVar_mul_of_bdd_ae_left hm hY hX hY_bdd

/-- **Conditional variance tower law with predictable multiplier**: for sub-σ-algebras
`m₁ ≤ m₂ ≤ m₀`, if `Y` is `m₂`-a.e.-strongly measurable and both `X` and `Y * X` lie in `L²(μ)`,
then
`Var[Y * X; μ | m₁] =ᵐ[μ] Var[μ[X | m₂] * Y; μ | m₁] + μ[Var[X; μ | m₂] * Y ^ 2 | m₁]`. -/
theorem condVar_mul_tower {Ω : Type*} {m₁ m₂ m₀ : MeasurableSpace Ω}
    (hm₁₂ : m₁ ≤ m₂) (hm₂ : m₂ ≤ m₀) {μ : Measure[m₀] Ω} [IsFiniteMeasure μ]
    {X Y : Ω → ℝ} (hY : AEStronglyMeasurable[m₂] Y μ) (hX : MemLp X 2 μ)
    (hYX : MemLp (Y * X) 2 μ) :
    Var[Y * X; μ | m₁] =ᵐ[μ]
      Var[μ[X | m₂] * Y; μ | m₁] + μ[Var[X; μ | m₂] * Y ^ 2 | m₁] := by
  have h_tower := condVar_tower hm₁₂ hm₂ hYX
  have h_pull_var : Var[Y * X; μ | m₂] =ᵐ[μ] Var[X; μ | m₂] * Y ^ 2 := by
    rw [mul_comm (Var[X; μ | m₂]) (Y ^ 2)]
    exact condVar_mul_of_aestronglyMeasurable_left hm₂ hY hX hYX
  have h_pull_ce : μ[Y * X | m₂] =ᵐ[μ] μ[X | m₂] * Y := by
    rw [mul_comm (μ[X | m₂]) Y]
    exact condExp_mul_of_aestronglyMeasurable_left hY (hYX.integrable one_le_two)
      (hX.integrable one_le_two)
  have h_term1 : μ[Var[Y * X; μ | m₂] | m₁] =ᵐ[μ] μ[Var[X; μ | m₂] * Y ^ 2 | m₁] :=
    condExp_congr_ae h_pull_var
  have h_term2 : Var[μ[Y * X | m₂]; μ | m₁] =ᵐ[μ] Var[μ[X | m₂] * Y; μ | m₁] :=
    condVar_congr_ae h_pull_ce
  filter_upwards [h_tower, h_term1, h_term2] with ω hω hω1 hω2
  simp only [Pi.add_apply] at hω hω1 hω2 ⊢
  rw [hω, hω1, hω2, add_comm]

/-- **Conditional variance tower law with strongly measurable predictable multiplier**: for
sub-σ-algebras `m₁ ≤ m₂ ≤ m₀`, if `Y` is `m₂`-strongly measurable and both `X` and `Y * X` lie in
`L²(μ)`, then
`Var[Y * X; μ | m₁] =ᵐ[μ] Var[μ[X | m₂] * Y; μ | m₁] + μ[Var[X; μ | m₂] * Y ^ 2 | m₁]`. -/
theorem condVar_mul_tower_of_stronglyMeasurable {Ω : Type*} {m₁ m₂ m₀ : MeasurableSpace Ω}
    (hm₁₂ : m₁ ≤ m₂) (hm₂ : m₂ ≤ m₀) {μ : Measure[m₀] Ω} [IsFiniteMeasure μ]
    {X Y : Ω → ℝ} (hY : StronglyMeasurable[m₂] Y) (hX : MemLp X 2 μ)
    (hYX : MemLp (Y * X) 2 μ) :
    Var[Y * X; μ | m₁] =ᵐ[μ]
      Var[μ[X | m₂] * Y; μ | m₁] + μ[Var[X; μ | m₂] * Y ^ 2 | m₁] :=
  condVar_mul_tower hm₁₂ hm₂ hY.aestronglyMeasurable hX hYX

/-- **Conditional variance tower law with bounded predictable multiplier**: for sub-σ-algebras
`m₁ ≤ m₂ ≤ m₀`, if `Y` is `m₂`-a.e.-strongly measurable and a.e.-bounded, and `X` lies in `L²(μ)`,
then
`Var[Y * X; μ | m₁] =ᵐ[μ] Var[μ[X | m₂] * Y; μ | m₁] + μ[Var[X; μ | m₂] * Y ^ 2 | m₁]`. -/
theorem condVar_mul_tower_of_bdd {Ω : Type*} {m₁ m₂ m₀ : MeasurableSpace Ω}
    (hm₁₂ : m₁ ≤ m₂) (hm₂ : m₂ ≤ m₀) {μ : Measure[m₀] Ω} [IsFiniteMeasure μ]
    {X Y : Ω → ℝ} (hY : AEStronglyMeasurable[m₂] Y μ) (hX : MemLp X 2 μ)
    (hY_bdd : ∃ C, ∀ᵐ ω ∂μ, |Y ω| ≤ C) :
    Var[Y * X; μ | m₁] =ᵐ[μ]
      Var[μ[X | m₂] * Y; μ | m₁] + μ[Var[X; μ | m₂] * Y ^ 2 | m₁] :=
  condVar_mul_tower hm₁₂ hm₂ hY hX (memLp_mul_of_bdd_ae_left hm₂ hY hX hY_bdd)

end TowerAndPullOut

/-! ### Non-vacuity and sharpness witnesses on `Fin 2 → Bool` -/

section Witnesses

private abbrev twoCoinUnif : Measure (Fin 2 → Bool) :=
  Measure.uniformOfFinset Finset.univ

private lemma isProbabilityMeasure_twoCoinUnif : IsProbabilityMeasure twoCoinUnif :=
  ⟨by rw [Measure.uniformOfFinset_apply]; simp [ENNReal.div_self]⟩

private lemma memLp_twoCoinUnif (f : (Fin 2 → Bool) → ℝ) :
    MemLp f 2 twoCoinUnif := by
  have hprob : IsProbabilityMeasure twoCoinUnif := isProbabilityMeasure_twoCoinUnif
  exact MemLp.of_bound Integrable.of_finite.aestronglyMeasurable
    (⨆ ω, ‖f ω‖) (.of_forall fun ω ↦ le_ciSup (Finite.bddAbove_range (fun ω ↦ ‖f ω‖)) ω)

private lemma integral_twoCoinUnif (f : (Fin 2 → Bool) → ℝ) :
    ∫ ω, f ω ∂twoCoinUnif = (1 / 4 : ℝ) *
      (f ![true, true] + f ![true, false] + f ![false, true] + f ![false, false]) := by
  have hprob : IsProbabilityMeasure twoCoinUnif := isProbabilityMeasure_twoCoinUnif
  rw [integral_fintype Integrable.of_finite]
  have hmass : ∀ ω : Fin 2 → Bool, twoCoinUnif.real {ω} = 1 / 4 := fun ω ↦ by
    rw [measureReal_def, Measure.uniformOfFinset_apply_singleton_of_mem (Finset.mem_univ ω)]
    simp
  simp_rw [hmass, smul_eq_mul, ← Finset.mul_sum]
  congr 1
  rw [Fintype.sum_equiv MeasurableEquiv.finTwoArrow.toEquiv
    (fun ω ↦ f ω) (fun p : Bool × Bool ↦ f ![p.1, p.2]) (fun ω ↦ by
      congr 1; ext i; fin_cases i <;> rfl)]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool]
  ring

private lemma variance_twoCoinUnif (f : (Fin 2 → Bool) → ℝ) :
    Var[f; twoCoinUnif] =
      ∫ ω, f ω ^ 2 ∂twoCoinUnif - (∫ ω, f ω ∂twoCoinUnif) ^ 2 := by
  have hprob : IsProbabilityMeasure twoCoinUnif := isProbabilityMeasure_twoCoinUnif
  exact variance_eq_sub (memLp_twoCoinUnif f)

private abbrev fstSigma : MeasurableSpace (Fin 2 → Bool) :=
  MeasurableSpace.comap (fun ω : Fin 2 → Bool ↦ ω 0) inferInstance

private lemma fstSigma_le : fstSigma ≤ MeasurableSpace.pi :=
  (measurable_pi_apply 0).comap_le

private lemma bot_lt_fstSigma : (⊥ : MeasurableSpace (Fin 2 → Bool)) < fstSigma := by
  refine lt_of_le_of_ne bot_le fun h ↦ ?_
  let s : Set (Fin 2 → Bool) := {ω | ω 0 = true}
  have hs2 : MeasurableSet[fstSigma] s := ⟨{true}, measurableSet_singleton true, rfl⟩
  have hs1 : MeasurableSet[(⊥ : MeasurableSpace (Fin 2 → Bool))] s := h ▸ hs2
  rcases MeasurableSpace.measurableSet_bot_iff.mp hs1 with h_empty | h_univ
  · have hmem : ![true, false] ∈ s := by simp [s]
    rw [h_empty] at hmem
    exact hmem
  · have hmem : ![false, false] ∈ s := by rw [h_univ]; trivial
    simp [s] at hmem

private lemma fstSigma_lt_top :
    fstSigma < (MeasurableSpace.pi : MeasurableSpace (Fin 2 → Bool)) := by
  refine lt_of_le_of_ne fstSigma_le fun h ↦ ?_
  have hs0 : MeasurableSet ({![true, true]} : Set (Fin 2 → Bool)) := measurableSet_singleton _
  have hs2 : MeasurableSet[fstSigma] ({![true, true]} : Set (Fin 2 → Bool)) := h.symm ▸ hs0
  rcases hs2 with ⟨t, _, ht⟩
  have h1 : ![true, true] ∈ (fun ω : Fin 2 → Bool ↦ ω 0) ⁻¹' t := by
    rw [ht]; exact Set.mem_singleton _
  have h2 : ![true, false] ∈ (fun ω : Fin 2 → Bool ↦ ω 0) ⁻¹' t := by
    simpa only [Set.mem_preimage, Matrix.cons_val_zero] using h1
  rw [ht, Set.mem_singleton_iff] at h2
  simp only [funext_iff, Fin.forall_fin_two] at h2
  exact Bool.noConfusion h2.2

private lemma condExp_fstSigma (f : (Fin 2 → Bool) → ℝ) :
    twoCoinUnif[f | fstSigma] =ᵐ[twoCoinUnif]
      fun ω ↦ (1 / 2 : ℝ) * (f ![ω 0, true] + f ![ω 0, false]) := by
  have hprob : IsProbabilityMeasure twoCoinUnif := isProbabilityMeasure_twoCoinUnif
  let g : (Fin 2 → Bool) → ℝ := fun ω ↦ (1 / 2 : ℝ) * (f ![ω 0, true] + f ![ω 0, false])
  refine (ae_eq_condExp_of_forall_setIntegral_eq fstSigma_le Integrable.of_finite
    (fun s _ _ ↦ Integrable.of_finite.integrableOn) (fun s hs _ ↦ ?_) ?_).symm
  · rcases hs with ⟨t, _, rfl⟩
    have hs0 : MeasurableSet ((fun ω : Fin 2 → Bool ↦ ω 0) ⁻¹' t) :=
      fstSigma_le _ ⟨t, MeasurableSet.of_discrete, rfl⟩
    rw [← integral_indicator hs0, ← integral_indicator hs0,
      integral_twoCoinUnif, integral_twoCoinUnif]
    dsimp only [Set.indicator, Set.mem_preimage, Matrix.cons_val_zero, g]
    by_cases ht : true ∈ t <;> by_cases hf : false ∈ t <;> simp [ht, hf] <;> ring
  · have hg_meas : Measurable[fstSigma] g := by
      let φ : Bool → ℝ := fun b ↦ (1 / 2 : ℝ) * (f ![b, true] + f ![b, false])
      change Measurable[fstSigma] (φ ∘ fun ω : Fin 2 → Bool ↦ ω 0)
      exact Measurable.of_discrete.comp (Measurable.of_comap_le le_rfl)
    exact hg_meas.stronglyMeasurable.aestronglyMeasurable

private lemma condVar_fstSigma (f : (Fin 2 → Bool) → ℝ) :
    Var[f; twoCoinUnif | fstSigma] =ᵐ[twoCoinUnif]
      fun ω ↦ (1 / 2 : ℝ) * (f ![ω 0, true] ^ 2 + f ![ω 0, false] ^ 2) -
        ((1 / 2 : ℝ) * (f ![ω 0, true] + f ![ω 0, false])) ^ 2 := by
  have hprob : IsProbabilityMeasure twoCoinUnif := isProbabilityMeasure_twoCoinUnif
  filter_upwards [condVar_ae_eq_condExp_sq_sub_sq_condExp fstSigma_le (memLp_twoCoinUnif f),
    condExp_fstSigma (f ^ 2), condExp_fstSigma f] with ω h1 h2 h3
  simp only [Pi.sub_apply, Pi.pow_apply] at h1 h2 h3 ⊢
  rw [h1, h2, h3]

/-- Non-vacuity witness on `Fin 2 → Bool` equipped with the uniform probability measure
`Measure.uniformOfFinset Finset.univ`: there exists a strict tower of σ-algebras `m₁ < m₂ < m₀`
and random variables `X, Y` with `Y` measurable with respect to `m₂` such that all three terms
`Var[Y * X; μ | m₁]`, `Var[μ[X | m₂] * Y; μ | m₁]`, and `μ[Var[X; μ | m₂] * Y ^ 2 | m₁]`
are strictly positive everywhere and satisfy `condVar_mul_tower`. -/
theorem exists_nontrivial_condVar_mul_tower :
    ∃ (m₁ m₂ : MeasurableSpace (Fin 2 → Bool)),
      let _ : MeasurableSpace (Fin 2 → Bool) := MeasurableSpace.pi
      ∃ (μ : Measure (Fin 2 → Bool)) (X Y : (Fin 2 → Bool) → ℝ),
        μ = Measure.uniformOfFinset Finset.univ ∧
        IsProbabilityMeasure μ ∧
        m₁ < m₂ ∧ m₂ < MeasurableSpace.pi ∧
        AEStronglyMeasurable[m₂] Y μ ∧ MemLp X 2 μ ∧ MemLp (Y * X) 2 μ ∧
        (∀ ω, 0 < Var[Y * X; μ | m₁] ω) ∧
        (∀ ω, 0 < Var[μ[X | m₂] * Y; μ | m₁] ω) ∧
        (∀ ω, 0 < μ[Var[X; μ | m₂] * Y ^ 2 | m₁] ω) ∧
        Var[Y * X; μ | m₁] =ᵐ[μ]
          Var[μ[X | m₂] * Y; μ | m₁] + μ[Var[X; μ | m₂] * Y ^ 2 | m₁] := by
  have hprob : IsProbabilityMeasure twoCoinUnif := isProbabilityMeasure_twoCoinUnif
  let Y : (Fin 2 → Bool) → ℝ := fun ω ↦ if ω 0 then 2 else 1
  let X : (Fin 2 → Bool) → ℝ := fun ω ↦
    if ω 0 then (if ω 1 then 3 else 1) else (if ω 1 then 2 else 0)
  have hY_meas : AEStronglyMeasurable[fstSigma] Y twoCoinUnif := by
    have hY' : Measurable[fstSigma] Y := by
      let φ : Bool → ℝ := fun b ↦ if b then 2 else 1
      change Measurable[fstSigma] (φ ∘ fun ω : Fin 2 → Bool ↦ ω 0)
      exact Measurable.of_discrete.comp (Measurable.of_comap_le le_rfl)
    exact hY'.stronglyMeasurable.aestronglyMeasurable
  refine ⟨⊥, fstSigma, twoCoinUnif, X, Y, rfl, hprob, bot_lt_fstSigma, fstSigma_lt_top,
    hY_meas, memLp_twoCoinUnif X, memLp_twoCoinUnif (Y * X), ?_, ?_, ?_,
    condVar_mul_tower bot_le fstSigma_le hY_meas
      (memLp_twoCoinUnif X) (memLp_twoCoinUnif (Y * X))⟩
  · intro _
    rw [condVar_bot (measurable_of_finite (Y * X)).aemeasurable, variance_twoCoinUnif,
      integral_twoCoinUnif, integral_twoCoinUnif]
    simp [X, Y]
    norm_num
  · intro _
    rw [condVar_bot (measurable_of_finite (twoCoinUnif[X | fstSigma] * Y)).aemeasurable]
    let gX : (Fin 2 → Bool) → ℝ := fun ω ↦ (1 / 2 : ℝ) * (X ![ω 0, true] + X ![ω 0, false])
    have hae : twoCoinUnif[X | fstSigma] * Y =ᵐ[twoCoinUnif] gX * Y :=
      (condExp_fstSigma X).mul EventuallyEq.rfl
    rw [variance_congr hae, variance_twoCoinUnif, integral_twoCoinUnif, integral_twoCoinUnif]
    simp [gX, X, Y]
    norm_num
  · intro _
    rw [condExp_bot]
    let vX : (Fin 2 → Bool) → ℝ := fun ω ↦
      (1 / 2 : ℝ) * (X ![ω 0, true] ^ 2 + X ![ω 0, false] ^ 2) -
        ((1 / 2 : ℝ) * (X ![ω 0, true] + X ![ω 0, false])) ^ 2
    have hae : Var[X; twoCoinUnif | fstSigma] * Y ^ 2 =ᵐ[twoCoinUnif] vX * Y ^ 2 :=
      (condVar_fstSigma X).mul EventuallyEq.rfl
    rw [integral_congr_ae hae, integral_twoCoinUnif]
    simp [vX, X, Y]
    norm_num

/-- Sharpness witness on `Fin 2 → Bool` equipped with the uniform probability measure
`Measure.uniformOfFinset Finset.univ`: dropping `m`-measurability of `Y` breaks the conditional
variance pull-out identity `Var[Y * X; μ | m] =ᵐ[μ] Y ^ 2 * Var[X; μ | m]`, even when `X` and
`Y * X` are in `L²(μ)` and `Y` is bounded. -/
theorem exists_not_condVar_mul_of_not_measurable :
    ∃ (m : MeasurableSpace (Fin 2 → Bool)),
      let _ : MeasurableSpace (Fin 2 → Bool) := MeasurableSpace.pi
      ∃ (μ : Measure (Fin 2 → Bool)) (X Y : (Fin 2 → Bool) → ℝ),
        μ = Measure.uniformOfFinset Finset.univ ∧
        IsProbabilityMeasure μ ∧
        m ≤ MeasurableSpace.pi ∧
        MemLp X 2 μ ∧ MemLp (Y * X) 2 μ ∧
        (∃ C, ∀ᵐ ω ∂μ, |Y ω| ≤ C) ∧
        ¬ AEStronglyMeasurable[m] Y μ ∧
        ¬ (Var[Y * X; μ | m] =ᵐ[μ] Y ^ 2 * Var[X; μ | m]) := by
  have hprob : IsProbabilityMeasure twoCoinUnif := isProbabilityMeasure_twoCoinUnif
  let X : (Fin 2 → Bool) → ℝ := fun ω ↦ if ω 1 then 1 else -1
  let Y : (Fin 2 → Bool) → ℝ := fun ω ↦ if ω 0 then 1 else 0
  have h_not_eq : ¬ (Var[Y * X; twoCoinUnif | ⊥] =ᵐ[twoCoinUnif]
      Y ^ 2 * Var[X; twoCoinUnif | ⊥]) := by
    intro h_eq
    have h_mul : (fun ω ↦ Y ω * Var[Y * X; twoCoinUnif | ⊥] ω) =ᵐ[twoCoinUnif]
        fun ω ↦ Y ω * (Y ^ 2 * Var[X; twoCoinUnif | ⊥]) ω :=
      h_eq.mono fun ω hω ↦ by dsimp only; rw [hω]
    have h_int := integral_congr_ae h_mul
    rw [condVar_bot (measurable_of_finite (Y * X)).aemeasurable,
      condVar_bot (measurable_of_finite X).aemeasurable] at h_int
    have hVarYX : Var[Y * X; twoCoinUnif] = 1 / 2 := by
      rw [variance_twoCoinUnif, integral_twoCoinUnif, integral_twoCoinUnif]
      simp [X, Y]
      norm_num
    have hVarX : Var[X; twoCoinUnif] = 1 := by
      rw [variance_twoCoinUnif, integral_twoCoinUnif, integral_twoCoinUnif]
      simp [X]
      norm_num
    simp only [Pi.mul_apply, Pi.pow_apply, hVarYX, hVarX] at h_int
    rw [integral_twoCoinUnif, integral_twoCoinUnif] at h_int
    simp [Y] at h_int
    norm_num at h_int
  refine ⟨⊥, twoCoinUnif, X, Y, rfl, hprob, bot_le, memLp_twoCoinUnif X,
    memLp_twoCoinUnif (Y * X),
    ⟨1, .of_forall fun ω ↦ by dsimp only [Y]; split_ifs <;> norm_num⟩, ?_, h_not_eq⟩
  exact fun hY ↦ h_not_eq
    (condVar_mul_of_aestronglyMeasurable_left bot_le hY
      (memLp_twoCoinUnif X) (memLp_twoCoinUnif (Y * X)))

end Witnesses

end ProbabilityTheory
