module

import PaperLib.Probability.VariationalSPDE.CylindricalStop
public import PaperLib.Probability.VariationalSPDE.CylindricalWiener

import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Gaussian.Conditional.Exponential

/-!
# Cylindrical Stochastic Exponentials and Elementary Step Martingales

Quadratic variation, Doléans–Dade stochastic exponentials, radial Hilbert–Schmidt ball
clamping, complex cylindrical exponentials, and elementary step-approximant exponential
martingales and $L^p$ moment estimates under standard Lean axioms.

## Main definitions

* `PaperLib.ProbabilityTheory.cylindricalQuadVar`: cylindrical quadratic variation on
  `[0, min t T]`.
* `PaperLib.ProbabilityTheory.cylindricalStochasticExp`: Doléans–Dade stochastic exponential.
* `PaperLib.ProbabilityTheory.clampHS`: radial clamping onto the Hilbert–Schmidt ball of radius
  `R`.
* `PaperLib.ProbabilityTheory.complexCylindricalExp`: complex cylindrical exponential for scalar
  test functionals.

## Main results

* `PaperLib.ProbabilityTheory.martingale_complexCylindricalExp_step`: integrability and
  martingale property of `complexCylindricalExp` for bounded finite-mode elementary step
  integrands.
* `PaperLib.ProbabilityTheory.cylindricalStochasticExp_memLp_step`: `L^p(P)` membership and
  explicit moment bound for elementary step cylindrical stochastic exponentials (`1 ≤ p`).

## References

* G. Da Prato and J. Zabczyk, *Stochastic Equations in Infinite Dimensions*, 2nd ed., Cambridge
  University Press, 2014, Chapter 4, DOI `10.1017/CBO9781107295513`.
-/

public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology InnerProductSpace

namespace PaperLib.ProbabilityTheory

/-! ### 1. Cylindrical Quadratic Variation, Stochastic Exponential, and HS Clamp -/

section QuadVarAndExp

variable {Ω U H : Type*}
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Cylindrical quadratic variation on `[0, min t T]` of a Hilbert–Schmidt integrand `v`:
`∫ s in Ioo 0 (min t T), ‖v s ω‖_HS ^ 2`. -/
@[expose] def cylindricalQuadVar (v : ℝ≥0 → Ω → (U →L[ℝ] H)) (T t : ℝ≥0) (ω : Ω) : ℝ :=
  ∫ s in Set.Ioo (0 : ℝ) (min (t : ℝ) (T : ℝ)), (v s.toNNReal ω).hilbertSchmidtNorm ^ 2

/-- Unapplied unfolding equation for `PaperLib.ProbabilityTheory.cylindricalQuadVar`. -/
theorem cylindricalQuadVar_def (v : ℝ≥0 → Ω → (U →L[ℝ] H)) (T t : ℝ≥0) :
    cylindricalQuadVar v T t = fun ω ↦
      ∫ s in Set.Ioo (0 : ℝ) (min (t : ℝ) (T : ℝ)), (v s.toNNReal ω).hilbertSchmidtNorm ^ 2 :=
  rfl

/-- Pointwise evaluation formula for `PaperLib.ProbabilityTheory.cylindricalQuadVar`. -/
theorem cylindricalQuadVar_apply (v : ℝ≥0 → Ω → (U →L[ℝ] H)) (T t : ℝ≥0) (ω : Ω) :
    cylindricalQuadVar v T t ω =
      ∫ s in Set.Ioo (0 : ℝ) (min (t : ℝ) (T : ℝ)), (v s.toNNReal ω).hilbertSchmidtNorm ^ 2 :=
  rfl

/-- Equivalence with the closed-interval integral on `Icc 0 (min t T : ℝ≥0)`. -/
theorem cylindricalQuadVar_eq_setIntegral_Icc (v : ℝ≥0 → Ω → (U →L[ℝ] H)) (T t : ℝ≥0) (ω : Ω) :
    cylindricalQuadVar v T t ω =
      ∫ s in Set.Icc (0 : ℝ) (min t T : ℝ≥0), (v s.toNNReal ω).hilbertSchmidtNorm ^ 2 := by
  rw [cylindricalQuadVar_apply, NNReal.coe_min]
  exact setIntegral_congr_set Ioo_ae_eq_Icc

/-- Equivalence with the closed-interval integral on `Icc 0 t` when `t ≤ T`. -/
theorem cylindricalQuadVar_eq_setIntegral_Icc_of_le (v : ℝ≥0 → Ω → (U →L[ℝ] H))
    {T t : ℝ≥0} (ht : t ≤ T) (ω : Ω) :
    cylindricalQuadVar v T t ω =
      ∫ s in Set.Icc (0 : ℝ) t, (v s.toNNReal ω).hilbertSchmidtNorm ^ 2 := by
  rw [cylindricalQuadVar_eq_setIntegral_Icc, min_eq_left ht]

/-- Nonnegativity of `cylindricalQuadVar`. -/
theorem cylindricalQuadVar_nonneg (v : ℝ≥0 → Ω → (U →L[ℝ] H)) (T t : ℝ≥0) (ω : Ω) :
    0 ≤ cylindricalQuadVar v T t ω :=
  setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ sq_nonneg _

/-- Vanishing of `cylindricalQuadVar` at `t = 0`. -/
theorem cylindricalQuadVar_zero_time (v : ℝ≥0 → Ω → (U →L[ℝ] H)) (T : ℝ≥0) (ω : Ω) :
    cylindricalQuadVar v T 0 ω = 0 := by
  simp [cylindricalQuadVar_apply]

/-- Vanishing of `cylindricalQuadVar` at `T = 0`. -/
theorem cylindricalQuadVar_zero_horizon (v : ℝ≥0 → Ω → (U →L[ℝ] H)) (t : ℝ≥0) (ω : Ω) :
    cylindricalQuadVar v 0 t ω = 0 := by
  simp [cylindricalQuadVar_apply]

/-- Vanishing of `cylindricalQuadVar` for the zero integrand. -/
theorem cylindricalQuadVar_zero (T t : ℝ≥0) (ω : Ω) :
    cylindricalQuadVar (0 : ℝ≥0 → Ω → (U →L[ℝ] H)) T t ω = 0 := by
  simp [cylindricalQuadVar_apply]

/-- `cylindricalQuadVar` is stopped at `T`. -/
theorem cylindricalQuadVar_min (v : ℝ≥0 → Ω → (U →L[ℝ] H)) (T t : ℝ≥0) (ω : Ω) :
    cylindricalQuadVar v T (min t T) ω = cylindricalQuadVar v T t ω := by
  simp [cylindricalQuadVar_apply]

/-- Quadratic scaling of `cylindricalQuadVar` under scalar multiplication. -/
theorem cylindricalQuadVar_smul (c : ℝ) (v : ℝ≥0 → Ω → (U →L[ℝ] H)) (T t : ℝ≥0) (ω : Ω) :
    cylindricalQuadVar (fun s ω ↦ c • v s ω) T t ω = c ^ 2 * cylindricalQuadVar v T t ω := by
  simp only [cylindricalQuadVar_apply, ContinuousLinearMap.hilbertSchmidtNorm_smul, mul_pow,
    Real.norm_eq_abs, sq_abs]
  rw [integral_const_mul]

/-- Monotonicity of `cylindricalQuadVar` in time `t`. -/
theorem cylindricalQuadVar_mono_time (v : ℝ≥0 → Ω → (U →L[ℝ] H)) (T : ℝ≥0) {s t : ℝ≥0}
    (hst : s ≤ t) {ω : Ω}
    (hω : IntegrableOn (fun r : ℝ ↦ (v r.toNNReal ω).hilbertSchmidtNorm ^ 2)
      (Set.Icc (0 : ℝ) T)) :
    cylindricalQuadVar v T s ω ≤ cylindricalQuadVar v T t ω := by
  rw [cylindricalQuadVar_eq_setIntegral_Icc, cylindricalQuadVar_eq_setIntegral_Icc]
  have hsub1 : Set.Icc (0 : ℝ) (min t T : ℝ≥0) ⊆ Set.Icc (0 : ℝ) T :=
    Set.Icc_subset_Icc_right (NNReal.coe_le_coe.mpr (min_le_right t T))
  have hsub2 : Set.Icc (0 : ℝ) (min s T : ℝ≥0) ⊆ Set.Icc (0 : ℝ) (min t T : ℝ≥0) :=
    Set.Icc_subset_Icc_right (NNReal.coe_le_coe.mpr (min_le_min_right T hst))
  exact setIntegral_mono_set (hω.mono_set hsub1)
    (Eventually.of_forall fun _ ↦ sq_nonneg _) (Eventually.of_forall hsub2)

/-- Monotonicity of `cylindricalQuadVar` under pointwise Hilbert–Schmidt norm domination. -/
theorem cylindricalQuadVar_mono {v₁ v₂ : ℝ≥0 → Ω → (U →L[ℝ] H)} (T t : ℝ≥0) {ω : Ω}
    (hv₁ : IntegrableOn (fun s : ℝ ↦ (v₁ s.toNNReal ω).hilbertSchmidtNorm ^ 2)
      (Set.Icc (0 : ℝ) T))
    (hv₂ : IntegrableOn (fun s : ℝ ↦ (v₂ s.toNNReal ω).hilbertSchmidtNorm ^ 2)
      (Set.Icc (0 : ℝ) T))
    (hle : ∀ s ≤ T, (v₁ s ω).hilbertSchmidtNorm ≤ (v₂ s ω).hilbertSchmidtNorm) :
    cylindricalQuadVar v₁ T t ω ≤ cylindricalQuadVar v₂ T t ω := by
  rw [cylindricalQuadVar_eq_setIntegral_Icc, cylindricalQuadVar_eq_setIntegral_Icc]
  have hsub : Set.Icc (0 : ℝ) (min t T : ℝ≥0) ⊆ Set.Icc (0 : ℝ) T :=
    Set.Icc_subset_Icc_right (NNReal.coe_le_coe.mpr (min_le_right t T))
  refine setIntegral_mono_on (hv₁.mono_set hsub) (hv₂.mono_set hsub) measurableSet_Icc
    fun s hs ↦ ?_
  have hsT : s.toNNReal ≤ T :=
    (Real.toNNReal_le_iff_le_coe.mpr hs.2).trans (min_le_right t T)
  exact pow_le_pow_left₀ (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _) (hle s.toNNReal hsT) 2

/-- Pathwise continuity on `ℝ≥0` of `cylindricalQuadVar v T · ω` whenever `v · ω` is square
Hilbert–Schmidt integrable on `[0, T]`. -/
theorem continuous_cylindricalQuadVar (v : ℝ≥0 → Ω → (U →L[ℝ] H)) (T : ℝ≥0) {ω : Ω}
    (hω : IntegrableOn (fun s : ℝ ↦ (v s.toNNReal ω).hilbertSchmidtNorm ^ 2)
      (Set.Icc (0 : ℝ) T)) :
    Continuous (fun t : ℝ≥0 ↦ cylindricalQuadVar v T t ω) := by
  let f : ℝ → ℝ := fun s ↦ (v s.toNNReal ω).hilbertSchmidtNorm ^ 2
  have hcont_u : ContinuousOn (fun x : ℝ ↦ ∫ s in Set.Icc (0 : ℝ) x, f s) (Set.Icc (0 : ℝ) T) :=
    intervalIntegral.continuousOn_primitive_Icc hω
  have heq : (fun t : ℝ≥0 ↦ cylindricalQuadVar v T t ω) =
      (fun x : ℝ ↦ ∫ s in Set.Icc (0 : ℝ) x, f s) ∘ fun t : ℝ≥0 ↦ min (t : ℝ) (T : ℝ) := by
    ext t
    rw [Function.comp_apply, cylindricalQuadVar_apply]
    exact setIntegral_congr_set Ioo_ae_eq_Icc
  rw [heq]
  exact hcont_u.comp_continuous (NNReal.continuous_coe.min continuous_const) fun t ↦
    ⟨le_min t.coe_nonneg T.coe_nonneg, min_le_right _ _⟩

/-- Strong adaptedness of `cylindricalQuadVar v T` for a strongly progressive Hilbert–Schmidt
integrand `v`. -/
theorem stronglyAdapted_cylindricalQuadVar [TopologicalSpace.SeparableSpace U]
    [CompleteSpace H] {κ : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} (e : HilbertBasis κ ℝ U) {T : ℝ≥0}
    {v : ℝ≥0 → Ω → (U →L[ℝ] H)}
    (hv_prog : IsStronglyProgressiveOn ℱ T v)
    (hv_hs : ∀ s ≤ T, ∀ ω, (v s ω).IsHilbertSchmidt) :
    StronglyAdapted ℱ (cylindricalQuadVar v T) := by
  intro t
  have hsq := (isStronglyProgressiveOn_hilbertSchmidtNorm_sq e hv_prog hv_hs
    ).stronglyMeasurable_setIntegral_Icc (min_le_right t T)
  have heq : cylindricalQuadVar v T t = fun ω ↦
      ∫ s in Set.Icc (0 : ℝ) (min t T : ℝ≥0), (v s.toNNReal ω).hilbertSchmidtNorm ^ 2 := by
    ext ω; exact cylindricalQuadVar_eq_setIntegral_Icc v T t ω
  rw [heq]
  exact hsq.mono (ℱ.mono (min_le_left t T))

/-- Doléans–Dade cylindrical stochastic exponential
`E_t = exp(M_t - (1 / 2) * ∫_0^{min t T} ‖v_s‖_HS^2 ds)`. -/
@[expose] def cylindricalStochasticExp (M : ℝ≥0 → Ω → ℝ) (v : ℝ≥0 → Ω → (U →L[ℝ] H))
    (T t : ℝ≥0) (ω : Ω) : ℝ :=
  Real.exp (M t ω - (1 / 2 : ℝ) * cylindricalQuadVar v T t ω)

/-- Unapplied unfolding equation for `PaperLib.ProbabilityTheory.cylindricalStochasticExp`. -/
theorem cylindricalStochasticExp_def (M : ℝ≥0 → Ω → ℝ) (v : ℝ≥0 → Ω → (U →L[ℝ] H))
    (T t : ℝ≥0) :
    cylindricalStochasticExp M v T t = fun ω ↦
      Real.exp (M t ω - (1 / 2 : ℝ) * cylindricalQuadVar v T t ω) :=
  rfl

/-- Pointwise evaluation formula for `PaperLib.ProbabilityTheory.cylindricalStochasticExp`. -/
theorem cylindricalStochasticExp_apply (M : ℝ≥0 → Ω → ℝ) (v : ℝ≥0 → Ω → (U →L[ℝ] H))
    (T t : ℝ≥0) (ω : Ω) :
    cylindricalStochasticExp M v T t ω =
      Real.exp (M t ω - (1 / 2 : ℝ) * cylindricalQuadVar v T t ω) :=
  rfl

/-- Strict positivity of `cylindricalStochasticExp`. -/
theorem cylindricalStochasticExp_pos (M : ℝ≥0 → Ω → ℝ) (v : ℝ≥0 → Ω → (U →L[ℝ] H))
    (T t : ℝ≥0) (ω : Ω) :
    0 < cylindricalStochasticExp M v T t ω :=
  Real.exp_pos _

/-- Nonnegativity of `cylindricalStochasticExp`. -/
theorem cylindricalStochasticExp_nonneg (M : ℝ≥0 → Ω → ℝ) (v : ℝ≥0 → Ω → (U →L[ℝ] H))
    (T t : ℝ≥0) (ω : Ω) :
    0 ≤ cylindricalStochasticExp M v T t ω :=
  (cylindricalStochasticExp_pos M v T t ω).le

/-- Unit value at `t = 0` when `M 0 ω = 0`. -/
theorem cylindricalStochasticExp_zero_time {M : ℝ≥0 → Ω → ℝ} (v : ℝ≥0 → Ω → (U →L[ℝ] H))
    (T : ℝ≥0) {ω : Ω} (hM0 : M 0 ω = 0) :
    cylindricalStochasticExp M v T 0 ω = 1 := by
  simp [cylindricalStochasticExp_apply, hM0, cylindricalQuadVar_zero_time]

/-- Stopped-at-`T` invariance for `cylindricalStochasticExp` when `M` is stopped at `T`. -/
theorem cylindricalStochasticExp_min {M : ℝ≥0 → Ω → ℝ} (v : ℝ≥0 → Ω → (U →L[ℝ] H))
    (T t : ℝ≥0) (ω : Ω) (hM : M t ω = M (min t T) ω) :
    cylindricalStochasticExp M v T t ω = cylindricalStochasticExp M v T (min t T) ω := by
  simp [cylindricalStochasticExp_apply, hM, cylindricalQuadVar_min]

/-- Strong adaptedness of `cylindricalStochasticExp M v T` when `M` is strongly adapted and `v`
is strongly progressive Hilbert–Schmidt. -/
theorem stronglyAdapted_cylindricalStochasticExp [TopologicalSpace.SeparableSpace U]
    [CompleteSpace H] {κ : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} (e : HilbertBasis κ ℝ U) {T : ℝ≥0}
    {M : ℝ≥0 → Ω → ℝ} {v : ℝ≥0 → Ω → (U →L[ℝ] H)}
    (hM_adapt : StronglyAdapted ℱ M)
    (hv_prog : IsStronglyProgressiveOn ℱ T v)
    (hv_hs : ∀ s ≤ T, ∀ ω, (v s ω).IsHilbertSchmidt) :
    StronglyAdapted ℱ (cylindricalStochasticExp M v T) := fun t ↦
  Real.continuous_exp.comp_stronglyMeasurable
    ((hM_adapt t).sub ((stronglyAdapted_cylindricalQuadVar e hv_prog hv_hs t).const_mul _))

/-- Pathwise continuity of `cylindricalStochasticExp M v T · ω`. -/
theorem continuous_cylindricalStochasticExp {M : ℝ≥0 → Ω → ℝ} {v : ℝ≥0 → Ω → (U →L[ℝ] H)}
    {T : ℝ≥0} {ω : Ω} (hM : Continuous (fun t ↦ M t ω))
    (hv : IntegrableOn (fun s : ℝ ↦ (v s.toNNReal ω).hilbertSchmidtNorm ^ 2)
      (Set.Icc (0 : ℝ) T)) :
    Continuous (fun t : ℝ≥0 ↦ cylindricalStochasticExp M v T t ω) :=
  Real.continuous_exp.comp (hM.sub (continuous_const.mul (continuous_cylindricalQuadVar v T hv)))

/-- Radial clamping onto the closed Hilbert–Schmidt ball of radius `R`. -/
@[expose] def clampHS (R : ℝ) (A : U →L[ℝ] H) : U →L[ℝ] H :=
  if A.hilbertSchmidtNorm ≤ R then A else (R / A.hilbertSchmidtNorm) • A

/-- Unapplied unfolding equation for `PaperLib.ProbabilityTheory.clampHS`. -/
theorem clampHS_def (R : ℝ) (A : U →L[ℝ] H) :
    clampHS R A = if A.hilbertSchmidtNorm ≤ R then A else (R / A.hilbertSchmidtNorm) • A :=
  rfl

/-- Pointwise evaluation formula for `PaperLib.ProbabilityTheory.clampHS`. -/
theorem clampHS_apply (R : ℝ) (A : U →L[ℝ] H) (x : U) :
    clampHS R A x =
      (if A.hilbertSchmidtNorm ≤ R then A else (R / A.hilbertSchmidtNorm) • A) x :=
  rfl

/-- `clampHS R` fixes `0` for `R ≥ 0`. -/
@[simp]
theorem clampHS_zero {R : ℝ} (hR : 0 ≤ R) : clampHS R (0 : U →L[ℝ] H) = 0 := by
  simp [clampHS_def, hR]

/-- `clampHS R A` is Hilbert–Schmidt whenever `A` is Hilbert–Schmidt. -/
theorem isHilbertSchmidt_clampHS (R : ℝ) {A : U →L[ℝ] H} (hA : A.IsHilbertSchmidt) :
    (clampHS R A).IsHilbertSchmidt := by
  rw [clampHS_def]
  split_ifs
  · exact hA
  · exact hA.smul _

/-- `clampHS R A` has Hilbert–Schmidt norm at most `R` when `R ≥ 0`. -/
theorem hilbertSchmidtNorm_clampHS_le {R : ℝ} (hR : 0 ≤ R) (A : U →L[ℝ] H) :
    (clampHS R A).hilbertSchmidtNorm ≤ R := by
  rw [clampHS_def]
  split_ifs with h
  · exact h
  · have hpos : 0 < A.hilbertSchmidtNorm := hR.trans_lt (lt_of_not_ge h)
    rw [ContinuousLinearMap.hilbertSchmidtNorm_smul, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg hR hpos.le), div_mul_cancel₀ R hpos.ne']

/-- `clampHS R A` has Hilbert–Schmidt norm at most `A.hilbertSchmidtNorm` when `R ≥ 0`. -/
theorem hilbertSchmidtNorm_clampHS_le_self {R : ℝ} (hR : 0 ≤ R) (A : U →L[ℝ] H) :
    (clampHS R A).hilbertSchmidtNorm ≤ A.hilbertSchmidtNorm := by
  rw [clampHS_def]
  split_ifs with h
  · exact le_rfl
  · have hpos : 0 < A.hilbertSchmidtNorm := hR.trans_lt (lt_of_not_ge h)
    rw [ContinuousLinearMap.hilbertSchmidtNorm_smul, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg hR hpos.le), div_mul_cancel₀ R hpos.ne']
    exact (lt_of_not_ge h).le

/-- `clampHS R` leaves operators in the closed Hilbert–Schmidt ball of radius `R` unchanged. -/
theorem clampHS_eq_self {R : ℝ} {A : U →L[ℝ] H} (hA : A.hilbertSchmidtNorm ≤ R) :
    clampHS R A = A := by
  simp [clampHS_def, hA]

/-- Lipschitz factor-`2` bound for `clampHS R A` relative to any `B` in the closed ball of
radius `R`. -/
theorem hilbertSchmidtNorm_clampHS_sub_le [CompleteSpace H] {κ : Type*}
    (e : HilbertBasis κ ℝ U) {R : ℝ} (hR : 0 ≤ R) {A B : U →L[ℝ] H}
    (hA : A.IsHilbertSchmidt) (hB : B.IsHilbertSchmidt) (hBR : B.hilbertSchmidtNorm ≤ R) :
    (clampHS R A - B).hilbertSchmidtNorm ≤ 2 * (A - B).hilbertSchmidtNorm := by
  rw [clampHS_def]
  split_ifs with h
  · linarith [ContinuousLinearMap.hilbertSchmidtNorm_nonneg (A - B)]
  · have hpos : 0 < A.hilbertSchmidtNorm := hR.trans_lt (lt_of_not_ge h)
    have htri := hilbertSchmidtNorm_add_le e
      ((hA.smul (R / A.hilbertSchmidtNorm)).sub hA) (hA.sub hB)
    have heq : ((R / A.hilbertSchmidtNorm) • A - A) + (A - B) =
        (R / A.hilbertSchmidtNorm) • A - B := by abel
    rw [heq] at htri
    have hdiff : ((R / A.hilbertSchmidtNorm) • A - A).hilbertSchmidtNorm =
        A.hilbertSchmidtNorm - R := by
      have hs : (R / A.hilbertSchmidtNorm) • A - A =
          (R / A.hilbertSchmidtNorm - 1) • A := by rw [sub_smul, one_smul]
      rw [hs, ContinuousLinearMap.hilbertSchmidtNorm_smul, Real.norm_eq_abs]
      have hle1 : R / A.hilbertSchmidtNorm ≤ 1 := (div_le_one hpos).mpr (lt_of_not_ge h).le
      rw [abs_of_nonpos (sub_nonpos.mpr hle1)]
      have hne : A.hilbertSchmidtNorm ≠ 0 := hpos.ne'
      field_simp [hne]
      ring
    have hAB : A.hilbertSchmidtNorm - B.hilbertSchmidtNorm ≤ (A - B).hilbertSchmidtNorm := by
      have h2 := hilbertSchmidtNorm_add_le e (hA.sub hB) hB
      rw [sub_add_cancel] at h2
      linarith
    linarith

/-- Strong progressivity on `[0, T]` of `clampHS R (v s ω)`. -/
theorem isStronglyProgressiveOn_clampHS [TopologicalSpace.SeparableSpace U] [CompleteSpace H]
    {κ : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} (e : HilbertBasis κ ℝ U)
    {T : ℝ≥0} (R : ℝ) {v : ℝ≥0 → Ω → (U →L[ℝ] H)}
    (hv_prog : IsStronglyProgressiveOn ℱ T v) (hv_hs : ∀ s ≤ T, ∀ ω, (v s ω).IsHilbertSchmidt) :
    IsStronglyProgressiveOn ℱ T (fun s ω ↦ clampHS R (v s ω)) := by
  intro t ht
  have hsq := isStronglyProgressiveOn_hilbertSchmidtNorm_sq e hv_prog hv_hs t ht
  have hnrm : StronglyMeasurable[Subtype.instMeasurableSpace.prod (ℱ t)]
      (fun p : Set.Iic t × Ω ↦ (v p.1.1 p.2).hilbertSchmidtNorm) := by
    have hsqrt := Real.continuous_sqrt.comp_stronglyMeasurable hsq
    have heq : (fun p : Set.Iic t × Ω ↦ (v p.1.1 p.2).hilbertSchmidtNorm) =
        fun p ↦ Real.sqrt ((v p.1.1 p.2).hilbertSchmidtNorm ^ 2) := by
      ext p; exact (Real.sqrt_sq (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _)).symm
    rw [heq]; exact hsqrt
  let f : ℝ → ℝ := fun r ↦ if r ≤ R then 1 else R / r
  have hf : Measurable f :=
    Measurable.ite measurableSet_Iic measurable_const (measurable_const.div measurable_id)
  have hcoeff : StronglyMeasurable[Subtype.instMeasurableSpace.prod (ℱ t)]
      (fun p : Set.Iic t × Ω ↦ f (v p.1.1 p.2).hilbertSchmidtNorm) :=
    (hf.comp hnrm.measurable).stronglyMeasurable
  have heq : (fun p : Set.Iic t × Ω ↦ clampHS R (v p.1.1 p.2)) =
      fun p ↦ f (v p.1.1 p.2).hilbertSchmidtNorm • v p.1.1 p.2 := by
    ext p x
    dsimp only [f]
    rw [clampHS_def]
    split_ifs <;> simp
  rw [heq]
  exact hcoeff.smul (hv_prog t ht)

end QuadVarAndExp

/-! ### 2. Complex Cylindrical Exponentials and Elementary Step Martingales -/

section ComplexExp

variable {Ω U : Type*}
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]

/-- Complex cylindrical exponential associated with real Wiener integrals `(M_u, M_w)` of
Hilbert–Schmidt integrands `(u, w)` on `[0, T]`:
`exp((M_u + i M_w) - (1 / 2) * (⟨u⟩ - ⟨w⟩) - i ⟨u, w⟩_HS)`. -/
@[expose] def complexCylindricalExp (M_u M_w : ℝ≥0 → Ω → ℝ)
    (u w : ℝ≥0 → Ω → (U →L[ℝ] ℝ)) (T t : ℝ≥0) (ω : Ω) : ℂ :=
  Complex.exp
    (((M_u t ω : ℂ) + Complex.I * (M_w t ω : ℂ)) -
      (1 / 2 : ℂ) * ((cylindricalQuadVar u T t ω : ℂ) - (cylindricalQuadVar w T t ω : ℂ)) -
      Complex.I * ((∫ s in Set.Ioo (0 : ℝ) (min (t : ℝ) (T : ℝ)),
        (u s.toNNReal ω).hilbertSchmidtInner (w s.toNNReal ω) : ℝ) : ℂ))

/-- Unapplied unfolding equation for `PaperLib.ProbabilityTheory.complexCylindricalExp`. -/
theorem complexCylindricalExp_def (M_u M_w : ℝ≥0 → Ω → ℝ)
    (u w : ℝ≥0 → Ω → (U →L[ℝ] ℝ)) (T t : ℝ≥0) :
    complexCylindricalExp M_u M_w u w T t = fun ω ↦
      Complex.exp
        (((M_u t ω : ℂ) + Complex.I * (M_w t ω : ℂ)) -
          (1 / 2 : ℂ) * ((cylindricalQuadVar u T t ω : ℂ) - (cylindricalQuadVar w T t ω : ℂ)) -
          Complex.I * ((∫ s in Set.Ioo (0 : ℝ) (min (t : ℝ) (T : ℝ)),
            (u s.toNNReal ω).hilbertSchmidtInner (w s.toNNReal ω) : ℝ) : ℂ)) :=
  rfl

/-- Pointwise evaluation formula for `PaperLib.ProbabilityTheory.complexCylindricalExp`. -/
theorem complexCylindricalExp_apply (M_u M_w : ℝ≥0 → Ω → ℝ)
    (u w : ℝ≥0 → Ω → (U →L[ℝ] ℝ)) (T t : ℝ≥0) (ω : Ω) :
    complexCylindricalExp M_u M_w u w T t ω =
      Complex.exp
        (((M_u t ω : ℂ) + Complex.I * (M_w t ω : ℂ)) -
          (1 / 2 : ℂ) * ((cylindricalQuadVar u T t ω : ℂ) - (cylindricalQuadVar w T t ω : ℂ)) -
          Complex.I * ((∫ s in Set.Ioo (0 : ℝ) (min (t : ℝ) (T : ℝ)),
            (u s.toNNReal ω).hilbertSchmidtInner (w s.toNNReal ω) : ℝ) : ℂ)) :=
  rfl

/-- Exact complex modulus of `complexCylindricalExp`:
`‖complexCylindricalExp M_u M_w u w T t ω‖ =
  cylindricalStochasticExp M_u u T t ω * exp ((1/2) * Q_w)`. -/
theorem norm_complexCylindricalExp (M_u M_w : ℝ≥0 → Ω → ℝ)
    (u w : ℝ≥0 → Ω → (U →L[ℝ] ℝ)) (T t : ℝ≥0) (ω : Ω) :
    ‖complexCylindricalExp M_u M_w u w T t ω‖ =
      cylindricalStochasticExp M_u u T t ω *
        Real.exp ((1 / 2 : ℝ) * cylindricalQuadVar w T t ω) := by
  rw [complexCylindricalExp_apply, cylindricalStochasticExp_apply, Complex.norm_exp,
    ← Real.exp_add]
  congr 1
  simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
    Complex.I_re, zero_mul, Complex.I_im, Complex.ofReal_im, mul_zero, sub_self, add_zero,
    Complex.div_ofNat_re, Complex.one_re]
  norm_num [Complex.div_re, Complex.ofReal_re, Complex.ofReal_im]
  ring

/-- When `M_w = 0` and `w = 0`, `complexCylindricalExp` reduces to `cylindricalStochasticExp`. -/
theorem complexCylindricalExp_zero_right (M_u : ℝ≥0 → Ω → ℝ)
    (u : ℝ≥0 → Ω → (U →L[ℝ] ℝ)) (T t : ℝ≥0) (ω : Ω) :
    complexCylindricalExp M_u 0 u 0 T t ω = ((cylindricalStochasticExp M_u u T t ω : ℝ) : ℂ) := by
  simp [complexCylindricalExp_apply, cylindricalStochasticExp_apply, cylindricalQuadVar_zero,
    Complex.ofReal_exp]

end ComplexExp

section ElementaryStepExp

variable {Ω κ U : Type*} {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup U] [InnerProductSpace ℝ U]

private lemma condExp_mul_cexp_of_indep_gaussian_pi
    [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℝ≥0 mΩ} {β : κ → ℝ≥0 → Ω → ℝ}
    (hβ : IsNormalCylindricalBrownian ℱ β P)
    {a b : ℝ≥0} (hab : a ≤ b)
    (F : Finset κ) {X : Ω → ℂ} (hX : Measurable[ℱ a] X) (hXi : Integrable X P)
    {c : F → Ω → ℂ} (hc : ∀ k : F, Measurable[ℱ a] (c k)) {K : ℝ} (_hK : 0 ≤ K)
    (hcK : ∀ k : F, ∀ ω, ‖c k ω‖ ≤ K) :
    Integrable (fun ω ↦ X ω * Complex.exp (∑ k : F, c k ω * ((β k.1 b ω - β k.1 a ω : ℝ) : ℂ))) P ∧
      P[fun ω ↦ X ω * Complex.exp (∑ k : F, c k ω * ((β k.1 b ω - β k.1 a ω : ℝ) : ℂ)) | ℱ a] =ᵐ[P]
        fun ω ↦ X ω * Complex.exp (((b : ℝ) - (a : ℝ)) / 2 * ∑ k : F, c k ω ^ 2) := by
  classical
  let Y : Ω → (F → ℝ) := fun ω k ↦ β k.1 b ω - β k.1 a ω
  have hβ_meas (j : κ) (u : ℝ≥0) : Measurable[mΩ] (β j u) :=
    (hβ.isCylindricalPreBrownian.adapted j u).mono (ℱ.le u) le_rfl
  have hY_meas : Measurable[mΩ] Y :=
    measurable_pi_iff.mpr fun k ↦ (hβ_meas k.1 b).sub (hβ_meas k.1 a)
  have hY_ind_m : Indep (.comap Y inferInstance) (ℱ a) P := by
    refine indep_of_indep_of_le_left (hβ.isCylindricalPreBrownian.indep_pi_sub hab) ?_
    have heq : Y = (fun (g : κ → ℝ) (k : F) ↦ g k.1) ∘ fun ω k ↦ β k b ω - β k a ω := rfl
    rw [heq, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono
      (measurable_pi_iff.mpr fun k ↦ measurable_pi_apply k.1).comap_le
  have hiIndep_Y : iIndepFun (fun (k : F) ω ↦ Y ω k) P := by
    have h0 : iIndepFun (fun k ω ↦ β k b ω - β k a ω) P :=
      hβ.iIndepFun.comp (fun _ (f : ℝ≥0 → ℝ) ↦ f b - f a)
        (fun _ ↦ (measurable_pi_apply b).sub (measurable_pi_apply a))
    exact h0.precomp Subtype.val_injective
  have hlaw_k (k : F) : HasLaw (fun ω ↦ Y ω k) (gaussianReal 0 (b - a)) P :=
    (hβ.isCylindricalPreBrownian.isPreBrownianReal k.1).hasLaw_sub_of_le hab
  have hlaw_Y : HasLaw Y (Measure.pi fun _ : F ↦ gaussianReal 0 (b - a)) P := by
    refine ⟨hY_meas.aemeasurable, ?_⟩
    have hmap : Measure.map (fun ω (k : F) ↦ Y ω k) P =
        Measure.pi fun k : F ↦ Measure.map (fun ω ↦ Y ω k) P :=
      (iIndepFun_iff_map_fun_eq_pi_map fun k : F ↦
        ((hβ_meas k.1 b).sub (hβ_meas k.1 a)).aemeasurable).mp hiIndep_Y
    rw [show Y = fun ω (k : F) ↦ Y ω k from rfl, hmap]
    congr 1
    exact funext fun k ↦ (hlaw_k k).map_eq
  have hprod_int : Integrable (fun ω ↦ ‖X ω‖ * ∏ k : F, Real.exp (K * |Y ω k|)) P := by
    have hX_abs : Integrable (fun ω ↦ ‖X ω‖) P := hXi.norm
    have hk_int (k : F) : Integrable (fun ω ↦ Real.exp (K * |Y ω k|)) P :=
      integrable_exp_mul_abs ((hlaw_k k).integrable_comp (integrable_exp_mul_gaussianReal K))
        ((hlaw_k k).integrable_comp (integrable_exp_mul_gaussianReal (-K)))
    have hG_int_fin : ∀ s : Finset F,
        Integrable (fun ω ↦ ∏ k ∈ s, Real.exp (K * |Y ω k|)) P := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert k s hks ih =>
        simp_rw [Finset.prod_insert hks]
        have hind_ks : IndepFun (fun ω ↦ Real.exp (K * |Y ω k|))
            (fun ω ↦ ∏ j ∈ s, Real.exp (K * |Y ω j|)) P := by
          have hind0 := hiIndep_Y.indepFun_finset {k} s
            (Finset.disjoint_singleton_left.mpr hks)
            (fun j ↦ (hβ_meas j.1 b).sub (hβ_meas j.1 a))
          have hind1 := hind0.comp
            (φ := fun g : ({k} : Finset F) → ℝ ↦
              Real.exp (K * |g ⟨k, Finset.mem_singleton_self k⟩|))
            (ψ := fun g : s → ℝ ↦ ∏ j : s, Real.exp (K * |g j|))
            (by fun_prop) (by fun_prop)
          refine hind1.congr ?_ ?_
          · exact Eventually.of_forall fun _ ↦ rfl
          · exact Eventually.of_forall fun ω ↦
              (Finset.prod_coe_sort s fun j ↦ Real.exp (K * |Y ω j|))
        exact hind_ks.integrable_mul (hk_int k) ih
    have hG_int : Integrable (fun ω ↦ ∏ k : F, Real.exp (K * |Y ω k|)) P :=
      hG_int_fin Finset.univ
    have hind_XG : IndepFun (fun ω ↦ ‖X ω‖) (fun ω ↦ ∏ k : F, Real.exp (K * |Y ω k|)) P := by
      have hX_norm : @Measurable Ω ℝ (ℱ a) _ (fun ω ↦ ‖X ω‖) :=
        continuous_norm.measurable.comp hX
      have hmX : MeasurableSpace.comap (fun ω ↦ ‖X ω‖) inferInstance ≤ ℱ a := hX_norm.comap_le
      have hmG : MeasurableSpace.comap (fun ω ↦ ∏ k : F, Real.exp (K * |Y ω k|)) inferInstance ≤
          MeasurableSpace.comap Y inferInstance := by
        have heq : (fun ω ↦ ∏ k : F, Real.exp (K * |Y ω k|)) =
            (fun y : F → ℝ ↦ ∏ k : F, Real.exp (K * |y k|)) ∘ Y := rfl
        rw [heq, ← MeasurableSpace.comap_comp]
        exact MeasurableSpace.comap_mono (by fun_prop : Measurable _).comap_le
      exact ((indep_of_indep_of_le_left (indep_of_indep_of_le_right hY_ind_m hmX) hmG)).symm
    exact hind_XG.integrable_mul hX_abs hG_int
  have hsm_main :
      AEStronglyMeasurable (fun ω ↦
        X ω * Complex.exp (∑ k : F, c k ω * ((Y ω k : ℝ) : ℂ))) P := by
    have hXm : Measurable[mΩ] X := hX.mono (ℱ.le a) le_rfl
    have hcm (k : F) : Measurable[mΩ] (c k) := (hc k).mono (ℱ.le a) le_rfl
    have hYm (k : F) : Measurable[mΩ] (fun ω ↦ Y ω k) := (measurable_pi_apply k).comp hY_meas
    have hsum_m : Measurable[mΩ] (fun ω ↦ ∑ k : F, c k ω * ((Y ω k : ℝ) : ℂ)) :=
      Finset.measurable_sum Finset.univ fun k _ ↦
        (hcm k).mul (Complex.continuous_ofReal.measurable.comp (hYm k))
    exact (hXm.mul (Complex.continuous_exp.measurable.comp hsum_m)).aestronglyMeasurable
  have hint_main :
      Integrable (fun ω ↦ X ω * Complex.exp (∑ k : F, c k ω * ((Y ω k : ℝ) : ℂ))) P := by
    refine hprod_int.mono' hsm_main (Eventually.of_forall fun ω ↦ ?_)
    rw [norm_mul, Complex.norm_exp]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    have hre : (∑ k : F, c k ω * ((Y ω k : ℝ) : ℂ)).re ≤ ∑ k : F, K * |Y ω k| := by
      rw [Complex.re_sum]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
      calc (c k ω).re * Y ω k
          ≤ |(c k ω).re * Y ω k| := le_abs_self _
        _ = |(c k ω).re| * |Y ω k| := abs_mul _ _
        _ ≤ ‖c k ω‖ * |Y ω k| :=
          mul_le_mul_of_nonneg_right (Complex.abs_re_le_norm _) (abs_nonneg _)
        _ ≤ K * |Y ω k| := mul_le_mul_of_nonneg_right (hcK k ω) (abs_nonneg _)
    calc Real.exp (∑ k : F, c k ω * ((Y ω k : ℝ) : ℂ)).re
        ≤ Real.exp (∑ k : F, K * |Y ω k|) := Real.exp_le_exp.mpr hre
      _ = ∏ k : F, Real.exp (K * |Y ω k|) := Real.exp_sum _ _
  refine ⟨hint_main, ?_⟩
  let f : (ℂ × (F → ℂ)) × (F → ℝ) → ℂ :=
    fun p ↦ p.1.1 * Complex.exp (∑ k : F, p.1.2 k * ((p.2 k : ℝ) : ℂ))
  have hf_cont : Continuous f := by fun_prop
  have hc_pi : @Measurable Ω (F → ℂ) (ℱ a) _ (fun ω (k : F) ↦ c k ω) :=
    (@measurable_pi_iff Ω F (fun _ ↦ ℂ) (ℱ a) _).mpr hc
  have hXc : Measurable[ℱ a] (fun ω ↦ (X ω, fun k : F ↦ c k ω)) :=
    hX.prodMk hc_pi
  have hcond := TauCeti.Probability.condExp_comp_prodMk_ae_eq_integral_of_indep
    (m := ℱ a) (mΩ := mΩ) (ℱ.le a) hXc hY_meas hY_ind_m hf_cont.stronglyMeasurable hint_main
  refine hcond.trans (Eventually.of_forall fun ω ↦ ?_)
  dsimp only [f]
  rw [hlaw_Y.map_eq, integral_const_mul]
  congr 1
  have heq_prod : (fun y : F → ℝ ↦ Complex.exp (∑ k : F, c k ω * ((y k : ℝ) : ℂ))) =
      fun y : F → ℝ ↦ ∏ k : F, Complex.exp (c k ω * ((y k : ℝ) : ℂ)) := by
    ext y; rw [Complex.exp_sum]
  rw [heq_prod, MeasureTheory.integral_fintype_prod_eq_prod
    (fun (k : F) (z : ℝ) ↦ Complex.exp (c k ω * (z : ℂ)))]
  have hmgf (k : F) :
      ∫ z : ℝ, Complex.exp (c k ω * (z : ℂ)) ∂gaussianReal 0 (b - a) =
        Complex.exp (((b : ℝ) - (a : ℝ)) / 2 * c k ω ^ 2) := by
    have h0 := complexMGF_id_gaussianReal (μ := 0) (v := b - a) (c k ω)
    rw [complexMGF, NNReal.coe_sub hab] at h0
    simpa [id, mul_comm, mul_assoc, mul_left_comm, div_eq_mul_inv] using h0
  simp_rw [hmgf, ← Complex.exp_sum, ← Finset.mul_sum]

private noncomputable def elemComplexStep (e : HilbertBasis κ ℝ U) (β : κ → ℝ≥0 → Ω → ℝ)
    (τ : ℕ → ℝ≥0) (uΨ wΨ : ℕ → Ω → (U →L[ℝ] ℝ)) (F : Finset κ) (i : ℕ) (t : ℝ≥0) (ω : Ω) : ℂ :=
  let c : κ → ℂ := fun k ↦ (uΨ i ω (e k) : ℂ) + Complex.I * (wΨ i ω (e k) : ℂ)
  Complex.exp
    (∑ k ∈ F, c k * ((β k (min (τ (i + 1)) t) ω - β k (min (τ i) t) ω : ℝ) : ℂ) -
      (1 / 2 : ℂ) * (((min (τ (i + 1)) t : ℝ) - (min (τ i) t : ℝ) : ℝ) : ℂ) *
        ∑ k ∈ F, c k ^ 2)

private noncomputable def elemComplexExp (e : HilbertBasis κ ℝ U) (β : κ → ℝ≥0 → Ω → ℝ)
    (τ : ℕ → ℝ≥0) (uΨ wΨ : ℕ → Ω → (U →L[ℝ] ℝ)) (F : Finset κ) (r : ℕ) (t : ℝ≥0) (ω : Ω) : ℂ :=
  ∏ i ∈ Finset.range r, elemComplexStep e β τ uΨ wΨ F i t ω

private lemma elemComplexStep_eq_one_of_le {e : HilbertBasis κ ℝ U} {β : κ → ℝ≥0 → Ω → ℝ}
    {τ : ℕ → ℝ≥0} {uΨ wΨ : ℕ → Ω → (U →L[ℝ] ℝ)} {F : Finset κ} {i : ℕ} {t : ℝ≥0}
    (ht : t ≤ τ i) (hτi : τ i ≤ τ (i + 1)) (ω : Ω) :
    elemComplexStep e β τ uΨ wΨ F i t ω = 1 := by
  dsimp only [elemComplexStep]
  simp [← NNReal.coe_min, min_eq_right ht, min_eq_right (ht.trans hτi)]

private lemma measurable_elemComplexStep {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {β : κ → ℝ≥0 → Ω → ℝ} (hβ : IsNormalCylindricalBrownian ℱ β P) (e : HilbertBasis κ ℝ U) {n : ℕ}
    {τ : ℕ → ℝ≥0} (hτ : MonotoneOn τ (Set.Iic n)) {uΨ wΨ : ℕ → Ω → (U →L[ℝ] ℝ)}
    {F : Finset κ} {i : ℕ} (hi : i < n)
    (hu_m : ∀ k ∈ F, StronglyMeasurable[ℱ (τ i)] (fun ω ↦ uΨ i ω (e k)))
    (hw_m : ∀ k ∈ F, StronglyMeasurable[ℱ (τ i)] (fun ω ↦ wΨ i ω (e k))) (t : ℝ≥0) :
    Measurable[ℱ (min (τ (i + 1)) t)] (elemComplexStep e β τ uΨ wΨ F i t) := by
  have hτi : τ i ≤ τ (i + 1) :=
    hτ (Set.mem_Iic.mpr hi.le) (Set.mem_Iic.mpr (Nat.succ_le_of_lt hi)) (Nat.le_succ i)
  by_cases ht : t ≤ τ i
  · have heq : elemComplexStep e β τ uΨ wΨ F i t = fun _ ↦ 1 := by
      ext ω; exact elemComplexStep_eq_one_of_le ht hτi ω
    rw [heq]; exact measurable_const
  · have hτit : τ i ≤ t := (lt_of_not_ge ht).le
    have hτ_le_m : τ i ≤ min (τ (i + 1)) t := le_min hτi hτit
    have hmin_le : min (τ i) t ≤ min (τ (i + 1)) t := min_le_min_right t hτi
    have hc_m (k : κ) (hk : k ∈ F) :
        Measurable[ℱ (min (τ (i + 1)) t)]
          (fun ω ↦ (uΨ i ω (e k) : ℂ) + Complex.I * (wΨ i ω (e k) : ℂ)) :=
      (Complex.continuous_ofReal.measurable.comp
        ((hu_m k hk).mono (ℱ.mono hτ_le_m)).measurable).add
        ((Complex.continuous_ofReal.measurable.comp
          ((hw_m k hk).mono (ℱ.mono hτ_le_m)).measurable).const_mul Complex.I)
    have hβ_m (k : κ) :
        Measurable[ℱ (min (τ (i + 1)) t)]
          (fun ω ↦ ((β k (min (τ (i + 1)) t) ω - β k (min (τ i) t) ω : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.measurable.comp
        ((hβ.isCylindricalPreBrownian.adapted k (min (τ (i + 1)) t)).sub
          ((hβ.isCylindricalPreBrownian.adapted k (min (τ i) t)).mono (ℱ.mono hmin_le) le_rfl))
    refine Complex.continuous_exp.measurable.comp ((Finset.measurable_sum F fun k hk ↦
      (hc_m k hk).mul (hβ_m k)).sub ((Finset.measurable_sum F fun k hk ↦
        (hc_m k hk).pow_const 2).const_mul _))

private lemma measurable_elemComplexExp {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {β : κ → ℝ≥0 → Ω → ℝ} (hβ : IsNormalCylindricalBrownian ℱ β P) (e : HilbertBasis κ ℝ U) {n : ℕ}
    {τ : ℕ → ℝ≥0} (hτ : MonotoneOn τ (Set.Iic n)) {uΨ wΨ : ℕ → Ω → (U →L[ℝ] ℝ)}
    {F : Finset κ}
    (hu_m : ∀ i < n, ∀ k ∈ F, StronglyMeasurable[ℱ (τ i)] (fun ω ↦ uΨ i ω (e k)))
    (hw_m : ∀ i < n, ∀ k ∈ F, StronglyMeasurable[ℱ (τ i)] (fun ω ↦ wΨ i ω (e k)))
    {r : ℕ} (hr : r ≤ n) (t : ℝ≥0) :
    Measurable[ℱ (min (τ r) t)] (elemComplexExp e β τ uΨ wΨ F r t) := by
  refine Finset.measurable_prod (Finset.range r) fun i hi ↦ ?_
  have hir : i < r := Finset.mem_range.mp hi
  have hi1_le : τ (i + 1) ≤ τ r :=
    hτ (Set.mem_Iic.mpr ((Nat.succ_le_of_lt hir).trans hr)) (Set.mem_Iic.mpr hr)
      (Nat.succ_le_of_lt hir)
  exact (measurable_elemComplexStep hβ e hτ (hir.trans_le hr)
    (hu_m i (hir.trans_le hr)) (hw_m i (hir.trans_le hr)) t).mono
    (ℱ.mono (min_le_min_right t hi1_le)) le_rfl

private lemma elemComplexExp_step_condExp {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {β : κ → ℝ≥0 → Ω → ℝ} (hβ : IsNormalCylindricalBrownian ℱ β P) (e : HilbertBasis κ ℝ U)
    (F : Finset κ) {a b : ℝ≥0} (hab : a ≤ b)
    {X : Ω → ℂ} (hX_m : Measurable[ℱ a] X) (hX_int : Integrable X P)
    {uΨ wΨ : Ω → (U →L[ℝ] ℝ)}
    (hu_m : ∀ k ∈ F, StronglyMeasurable[ℱ a] (fun ω ↦ uΨ ω (e k)))
    (hw_m : ∀ k ∈ F, StronglyMeasurable[ℱ a] (fun ω ↦ wΨ ω (e k)))
    {R₁ R₂ : ℝ} (hR₁ : 0 ≤ R₁) (hR₂ : 0 ≤ R₂)
    (hu_bd : ∀ ω, ∑ k ∈ F, (uΨ ω (e k)) ^ 2 ≤ R₁ ^ 2)
    (hw_bd : ∀ ω, ∑ k ∈ F, (wΨ ω (e k)) ^ 2 ≤ R₂ ^ 2) :
    let c : F → Ω → ℂ := fun k ω ↦ (uΨ ω (e k.1) : ℂ) + Complex.I * (wΨ ω (e k.1) : ℂ)
    let Z : Ω → ℂ := fun ω ↦ X ω * Complex.exp
      (∑ k : F, c k ω * ((β k.1 b ω - β k.1 a ω : ℝ) : ℂ) -
        (1 / 2 : ℂ) * (((b : ℝ) - (a : ℝ) : ℝ) : ℂ) * ∑ k : F, c k ω ^ 2)
    Integrable Z P ∧ P[Z | ℱ a] =ᵐ[P] X := by
  let _ : IsProbabilityMeasure P := hβ.isProbabilityMeasure
  intro c Z
  let D : Ω → ℂ := fun ω ↦
    Complex.exp (-(1 / 2 : ℂ) * (((b : ℝ) - (a : ℝ) : ℝ) : ℂ) * ∑ k : F, c k ω ^ 2)
  have hc_m (k : F) : Measurable[ℱ a] (c k) :=
    (Complex.continuous_ofReal.measurable.comp (hu_m k.1 k.2).measurable).add
      ((Complex.continuous_ofReal.measurable.comp (hw_m k.1 k.2).measurable).const_mul Complex.I)
  have hc_bd (k : F) (ω : Ω) : ‖c k ω‖ ≤ R₁ + R₂ := by
    have hu1 : |uΨ ω (e k.1)| ≤ R₁ := by
      have hsq : (uΨ ω (e k.1)) ^ 2 ≤ R₁ ^ 2 :=
        (Finset.single_le_sum (fun j _ ↦ sq_nonneg (uΨ ω (e j))) k.2).trans (hu_bd ω)
      exact abs_le.mpr (abs_le_of_sq_le_sq' hsq hR₁)
    have hw1 : |wΨ ω (e k.1)| ≤ R₂ := by
      have hsq : (wΨ ω (e k.1)) ^ 2 ≤ R₂ ^ 2 :=
        (Finset.single_le_sum (fun j _ ↦ sq_nonneg (wΨ ω (e j))) k.2).trans (hw_bd ω)
      exact abs_le.mpr (abs_le_of_sq_le_sq' hsq hR₂)
    calc ‖c k ω‖
        ≤ ‖(uΨ ω (e k.1) : ℂ)‖ + ‖Complex.I * (wΨ ω (e k.1) : ℂ)‖ := norm_add_le _ _
      _ = |uΨ ω (e k.1)| + |wΨ ω (e k.1)| := by simp [Complex.norm_real]
      _ ≤ R₁ + R₂ := add_le_add hu1 hw1
  have hD_m : Measurable[ℱ a] D :=
    Complex.continuous_exp.measurable.comp
      ((Finset.measurable_sum Finset.univ fun k _ ↦ (hc_m k).pow_const 2).const_mul _)
  have hD_bd (ω : Ω) : ‖D ω‖ ≤ Real.exp ((1 / 2 : ℝ) * ((b : ℝ) - (a : ℝ)) * R₂ ^ 2) := by
    rw [Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    have hre_sum : (∑ k : F, c k ω ^ 2).re =
        ∑ k ∈ F, ((uΨ ω (e k)) ^ 2 - (wΨ ω (e k)) ^ 2) := by
      rw [Complex.re_sum, ← Finset.sum_attach F fun k ↦ (uΨ ω (e k)) ^ 2 - (wΨ ω (e k)) ^ 2]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp only [c]
      simp [sq, Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im]
    have hre : (-(1 / 2 : ℂ) * (((b : ℝ) - (a : ℝ) : ℝ) : ℂ) * ∑ k : F, c k ω ^ 2).re =
        (1 / 2 : ℝ) * ((b : ℝ) - (a : ℝ)) *
          (∑ k ∈ F, (wΨ ω (e k)) ^ 2 - ∑ k ∈ F, (uΨ ω (e k)) ^ 2) := by
      have hc0 : (-(1 / 2 : ℂ) * (((b : ℝ) - (a : ℝ) : ℝ) : ℂ)).re =
          -(1 / 2 : ℝ) * ((b : ℝ) - (a : ℝ)) := by
        norm_num [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
      have hc1 : (-(1 / 2 : ℂ) * (((b : ℝ) - (a : ℝ) : ℝ) : ℂ)).im = 0 := by
        norm_num [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
      rw [Complex.mul_re, hc0, hc1, zero_mul, sub_zero, hre_sum,
        Finset.sum_sub_distrib]
      ring
    rw [hre]
    have hba : 0 ≤ (b : ℝ) - (a : ℝ) := sub_nonneg.mpr (NNReal.coe_le_coe.mpr hab)
    have hdiff_le : ∑ k ∈ F, (wΨ ω (e k)) ^ 2 - ∑ k ∈ F, (uΨ ω (e k)) ^ 2 ≤ R₂ ^ 2 := by
      linarith [hw_bd ω, Finset.sum_nonneg fun k (_ : k ∈ F) ↦ sq_nonneg (uΨ ω (e k))]
    exact mul_le_mul_of_nonneg_left hdiff_le (by positivity)
  have hXD_m : Measurable[ℱ a] (fun ω ↦ X ω * D ω) := hX_m.mul hD_m
  have hXD_int : Integrable (fun ω ↦ X ω * D ω) P := by
    have hsm : AEStronglyMeasurable (fun ω ↦ X ω * D ω) P :=
      (hXD_m.mono (ℱ.le a) le_rfl).aestronglyMeasurable
    refine (hX_int.norm.const_mul (Real.exp ((1 / 2 : ℝ) * ((b : ℝ) - (a : ℝ)) * R₂ ^ 2))).mono'
      hsm (Eventually.of_forall fun ω ↦ ?_)
    rw [norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hD_bd ω) (norm_nonneg _)
  have hstep := condExp_mul_cexp_of_indep_gaussian_pi (mΩ := mΩ) hβ hab F
    hXD_m hXD_int hc_m (add_nonneg hR₁ hR₂) hc_bd
  have hZ_eq : Z = fun ω ↦ (X ω * D ω) *
      Complex.exp (∑ k : F, c k ω * ((β k.1 b ω - β k.1 a ω : ℝ) : ℂ)) := by
    ext ω
    dsimp only [Z, D]
    rw [mul_assoc (X ω), ← Complex.exp_add]
    congr 2; ring
  refine ⟨hZ_eq ▸ hstep.1, ?_⟩
  rw [hZ_eq]
  refine hstep.2.trans (Eventually.of_forall fun ω ↦ ?_)
  dsimp only [D]
  have heq0 : -(1 / 2 : ℂ) * (((b : ℝ) - (a : ℝ) : ℝ) : ℂ) * (∑ k : F, c k ω ^ 2) +
      (((b : ℝ) - (a : ℝ)) / 2 : ℂ) * (∑ k : F, c k ω ^ 2) = 0 := by
    push_cast; ring
  rw [mul_assoc (X ω), ← Complex.exp_add, heq0, Complex.exp_zero, mul_one]

private lemma integrable_and_martingale_elemComplexExp
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : κ → ℝ≥0 → Ω → ℝ}
    (hβ : IsNormalCylindricalBrownian ℱ β P) (e : HilbertBasis κ ℝ U)
    {n : ℕ} (F : Finset κ) {τ : ℕ → ℝ≥0} (hτ : MonotoneOn τ (Set.Iic n))
    {uΨ wΨ : ℕ → Ω → (U →L[ℝ] ℝ)}
    (hu_m : ∀ i < n, ∀ k ∈ F, StronglyMeasurable[ℱ (τ i)] (fun ω ↦ uΨ i ω (e k)))
    (hw_m : ∀ i < n, ∀ k ∈ F, StronglyMeasurable[ℱ (τ i)] (fun ω ↦ wΨ i ω (e k)))
    {R₁ R₂ : ℝ} (hR₁ : 0 ≤ R₁) (hR₂ : 0 ≤ R₂)
    (hu_bd : ∀ i < n, ∀ ω, ∑ k ∈ F, (uΨ i ω (e k)) ^ 2 ≤ R₁ ^ 2)
    (hw_bd : ∀ i < n, ∀ ω, ∑ k ∈ F, (wΨ i ω (e k)) ^ 2 ≤ R₂ ^ 2) :
    ∀ r ≤ n,
      (∀ t : ℝ≥0, Integrable (elemComplexExp e β τ uΨ wΨ F r t) P) ∧
        Martingale (elemComplexExp e β τ uΨ wΨ F r) ℱ P := by
  let _ : IsProbabilityMeasure P := hβ.isProbabilityMeasure
  intro r hr
  induction r with
  | zero =>
    have h0 : elemComplexExp e β τ uΨ wΨ F 0 = 1 := by
      ext t ω; simp [elemComplexExp]
    rw [h0]
    exact ⟨fun _ ↦ integrable_const _,
      ⟨fun _ ↦ stronglyMeasurable_const, fun _ _ _ ↦ (condExp_const (ℱ.le _) (1 : ℂ)).eventuallyEq⟩⟩
  | succ r ih =>
    have hr_le : r ≤ n := Nat.le_of_succ_le hr
    have hr_lt : r < n := Nat.lt_of_succ_le hr
    obtain ⟨ih_int, ih_mart⟩ := ih hr_le
    have hτr : τ r ≤ τ (r + 1) :=
      hτ (Set.mem_Iic.mpr hr_le) (Set.mem_Iic.mpr hr) (Nat.le_succ r)
    have hstep_r (t : ℝ≥0) (ht : τ r < t) :
        Integrable (elemComplexExp e β τ uΨ wΨ F (r + 1) t) P ∧
          P[elemComplexExp e β τ uΨ wΨ F (r + 1) t | ℱ (τ r)] =ᵐ[P]
            elemComplexExp e β τ uΨ wΨ F r t := by
      have hm_eq : min (τ r) t = τ r := min_eq_left ht.le
      have hm_coe : min (τ r : ℝ) (t : ℝ) = (τ r : ℝ) := by rw [← NNReal.coe_min, hm_eq]
      have hX_m : Measurable[ℱ (τ r)] (elemComplexExp e β τ uΨ wΨ F r t) := by
        rw [← hm_eq]; exact measurable_elemComplexExp hβ e hτ hu_m hw_m hr_le t
      have hZ_eq : elemComplexExp e β τ uΨ wΨ F (r + 1) t = fun ω ↦
          elemComplexExp e β τ uΨ wΨ F r t ω *
            Complex.exp
              (∑ k : F, ((uΨ r ω (e k.1) : ℂ) + Complex.I * (wΨ r ω (e k.1) : ℂ)) *
                  ((β k.1 (min (τ (r + 1)) t) ω - β k.1 (τ r) ω : ℝ) : ℂ) -
                (1 / 2 : ℂ) * (((min (τ (r + 1)) t : ℝ) - (τ r : ℝ) : ℝ) : ℂ) *
                  ∑ k : F, ((uΨ r ω (e k.1) : ℂ) + Complex.I * (wΨ r ω (e k.1) : ℂ)) ^ 2) := by
        ext ω
        simp only [elemComplexExp, Finset.prod_range_succ, elemComplexStep, hm_eq, hm_coe]
        congr 2
        rw [← Finset.sum_attach F fun k ↦
            ((uΨ r ω (e k) : ℂ) + Complex.I * (wΨ r ω (e k) : ℂ)) *
              ((β k (min (τ (r + 1)) t) ω - β k (τ r) ω : ℝ) : ℂ),
          ← Finset.sum_attach F fun k ↦
            ((uΨ r ω (e k) : ℂ) + Complex.I * (wΨ r ω (e k) : ℂ)) ^ 2]
        rfl
      rw [hZ_eq]
      exact elemComplexExp_step_condExp hβ e F (le_min hτr ht.le) hX_m (ih_int t)
        (hu_m r hr_lt) (hw_m r hr_lt) hR₁ hR₂ (hu_bd r hr_lt) (hw_bd r hr_lt)
    have h_int (t : ℝ≥0) : Integrable (elemComplexExp e β τ uΨ wΨ F (r + 1) t) P := by
      by_cases ht : t ≤ τ r
      · have heq : elemComplexExp e β τ uΨ wΨ F (r + 1) t = elemComplexExp e β τ uΨ wΨ F r t := by
          ext ω
          simp [elemComplexExp, Finset.prod_range_succ, elemComplexStep_eq_one_of_le ht hτr ω]
        rw [heq]; exact ih_int t
      · exact (hstep_r t (lt_of_not_ge ht)).1
    have h_adapt : StronglyAdapted ℱ (elemComplexExp e β τ uΨ wΨ F (r + 1)) := fun t ↦
      ((measurable_elemComplexExp hβ e hτ hu_m hw_m hr t).mono
        (ℱ.mono (min_le_right _ t)) le_rfl).stronglyMeasurable
    refine ⟨h_int, h_adapt, fun s t hst ↦ ?_⟩
    by_cases ht : t ≤ τ r
    · have heqt : elemComplexExp e β τ uΨ wΨ F (r + 1) t = elemComplexExp e β τ uΨ wΨ F r t := by
        ext ω; simp [elemComplexExp, Finset.prod_range_succ, elemComplexStep_eq_one_of_le ht hτr ω]
      have heqs : elemComplexExp e β τ uΨ wΨ F (r + 1) s = elemComplexExp e β τ uΨ wΨ F r s := by
        ext ω
        simp [elemComplexExp, Finset.prod_range_succ,
          elemComplexStep_eq_one_of_le (hst.trans ht) hτr ω]
      rw [heqt, heqs]
      exact ih_mart.condExp_ae_eq hst
    · have hτt : τ r < t := lt_of_not_ge ht
      by_cases hs : s ≤ τ r
      · have heqs : elemComplexExp e β τ uΨ wΨ F (r + 1) s =
            elemComplexExp e β τ uΨ wΨ F r s := by
          ext ω
          simp [elemComplexExp, Finset.prod_range_succ, elemComplexStep_eq_one_of_le hs hτr ω]
        rw [heqs]
        have htower :
            P[P[elemComplexExp e β τ uΨ wΨ F (r + 1) t | ℱ (τ r)] | ℱ s] =ᵐ[P]
              P[elemComplexExp e β τ uΨ wΨ F (r + 1) t | ℱ s] :=
          condExp_condExp_of_le (ℱ.mono hs) (ℱ.le (τ r))
        have hce : P[P[elemComplexExp e β τ uΨ wΨ F (r + 1) t | ℱ (τ r)] | ℱ s] =ᵐ[P]
            P[elemComplexExp e β τ uΨ wΨ F r t | ℱ s] :=
          condExp_congr_ae (hstep_r t hτt).2
        exact htower.symm.trans (hce.trans (ih_mart.condExp_ae_eq hst))
      · have hτs : τ r < s := lt_of_not_ge hs
        by_cases hs1 : τ (r + 1) ≤ s
        · have heq : elemComplexExp e β τ uΨ wΨ F (r + 1) t =
              elemComplexExp e β τ uΨ wΨ F (r + 1) s := by
            ext ω
            refine Finset.prod_congr rfl fun i hi ↦ ?_
            have hir : i ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
            have hi1 : τ (i + 1) ≤ τ (r + 1) :=
              hτ (Set.mem_Iic.mpr ((Nat.succ_le_succ hir).trans hr))
                (Set.mem_Iic.mpr hr) (Nat.succ_le_succ hir)
            have hi0 : τ i ≤ τ (r + 1) :=
              (hτ (Set.mem_Iic.mpr (hir.trans hr_le))
                (Set.mem_Iic.mpr hr) (hir.trans (Nat.le_succ r)))
            simp only [elemComplexStep, ← NNReal.coe_min, min_eq_left (hi1.trans (hs1.trans hst)),
              min_eq_left (hi0.trans (hs1.trans hst)), min_eq_left (hi1.trans hs1),
              min_eq_left (hi0.trans hs1)]
          rw [heq]
          exact (condExp_of_stronglyMeasurable (ℱ.le s) (h_adapt s) (h_int s)).eventuallyEq
        · have hsτ1 : s < τ (r + 1) := lt_of_not_ge hs1
          have h_r_eq : elemComplexExp e β τ uΨ wΨ F r t = elemComplexExp e β τ uΨ wΨ F r s := by
            ext ω
            refine Finset.prod_congr rfl fun i hi ↦ ?_
            have hir : i < r := Finset.mem_range.mp hi
            have hi1 : τ (i + 1) ≤ τ r :=
              hτ (Set.mem_Iic.mpr ((Nat.succ_le_of_lt hir).trans hr_le)) (Set.mem_Iic.mpr hr_le)
                (Nat.succ_le_of_lt hir)
            have hi0 : τ i ≤ τ r :=
              hτ (Set.mem_Iic.mpr (hir.le.trans hr_le)) (Set.mem_Iic.mpr hr_le) hir.le
            simp only [elemComplexStep, ← NNReal.coe_min, min_eq_left (hi1.trans hτt.le),
              min_eq_left (hi0.trans hτt.le), min_eq_left (hi1.trans hτs.le),
              min_eq_left (hi0.trans hτs.le)]
          have hstep_eq : elemComplexExp e β τ uΨ wΨ F (r + 1) t = fun ω ↦
              elemComplexExp e β τ uΨ wΨ F (r + 1) s ω *
                Complex.exp
                  (∑ k : F, ((uΨ r ω (e k.1) : ℂ) + Complex.I * (wΨ r ω (e k.1) : ℂ)) *
                      ((β k.1 (min (τ (r + 1)) t) ω - β k.1 s ω : ℝ) : ℂ) -
                    (1 / 2 : ℂ) * (((min (τ (r + 1)) t : ℝ) - (s : ℝ) : ℝ) : ℂ) *
                      ∑ k : F, ((uΨ r ω (e k.1) : ℂ) + Complex.I * (wΨ r ω (e k.1) : ℂ)) ^ 2) := by
            ext ω
            have h0 : elemComplexExp e β τ uΨ wΨ F r t ω = elemComplexExp e β τ uΨ wΨ F r s ω :=
              congrFun h_r_eq ω
            rw [elemComplexExp, Finset.prod_range_succ, elemComplexExp, Finset.prod_range_succ,
              ← elemComplexExp, h0, mul_assoc]
            congr 1
            have hm1 : min (τ r : ℝ) (t : ℝ) = (τ r : ℝ) := by
              rw [← NNReal.coe_min, min_eq_left hτt.le]
            have hm2 : min (τ r : ℝ) (s : ℝ) = (τ r : ℝ) := by
              rw [← NNReal.coe_min, min_eq_left hτs.le]
            have hm3 : min (τ (r + 1) : ℝ) (s : ℝ) = (s : ℝ) := by
              rw [← NNReal.coe_min, min_eq_right hsτ1.le]
            simp only [elemComplexStep, min_eq_left hτt.le, min_eq_left hτs.le,
              min_eq_right hsτ1.le, hm1, hm2, hm3, ← Complex.exp_add]
            congr 1
            rw [Finset.sum_coe_sort F fun k ↦
                ((uΨ r ω (e k) : ℂ) + Complex.I * (wΨ r ω (e k) : ℂ)) *
                  ((β k (min (τ (r + 1)) t) ω - β k s ω : ℝ) : ℂ),
              Finset.sum_coe_sort F fun k ↦
                ((uΨ r ω (e k) : ℂ) + Complex.I * (wΨ r ω (e k) : ℂ)) ^ 2]
            have hsum_add :
                ∑ k ∈ F, ((uΨ r ω (e k) : ℂ) + Complex.I * (wΨ r ω (e k) : ℂ)) *
                    ((β k s ω - β k (τ r) ω : ℝ) : ℂ) +
                  ∑ k ∈ F, ((uΨ r ω (e k) : ℂ) + Complex.I * (wΨ r ω (e k) : ℂ)) *
                    ((β k (min (τ (r + 1)) t) ω - β k s ω : ℝ) : ℂ) =
                ∑ k ∈ F, ((uΨ r ω (e k) : ℂ) + Complex.I * (wΨ r ω (e k) : ℂ)) *
                  ((β k (min (τ (r + 1)) t) ω - β k (τ r) ω : ℝ) : ℂ) := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              push_cast; ring
            have hquad_add :
                (1 / 2 : ℂ) * (((s : ℝ) - (τ r : ℝ) : ℝ) : ℂ) *
                    ∑ k ∈ F, ((uΨ r ω (e k) : ℂ) + Complex.I * (wΨ r ω (e k) : ℂ)) ^ 2 +
                  (1 / 2 : ℂ) * (((min (τ (r + 1)) t : ℝ) - (s : ℝ) : ℝ) : ℂ) *
                    ∑ k ∈ F, ((uΨ r ω (e k) : ℂ) + Complex.I * (wΨ r ω (e k) : ℂ)) ^ 2 =
                (1 / 2 : ℂ) * (((min (τ (r + 1)) t : ℝ) - (τ r : ℝ) : ℝ) : ℂ) *
                    ∑ k ∈ F, ((uΨ r ω (e k) : ℂ) + Complex.I * (wΨ r ω (e k) : ℂ)) ^ 2 := by
              push_cast; ring
            rw [← hsum_add, ← hquad_add]
            ring
          rw [hstep_eq]
          exact (elemComplexExp_step_condExp hβ e F (le_min hsτ1.le hst)
            ((h_adapt s).measurable) (h_int s)
            (fun k hk ↦ (hu_m r hr_lt k hk).mono (ℱ.mono hτs.le))
            (fun k hk ↦ (hw_m r hr_lt k hk).mono (ℱ.mono hτs.le))
            hR₁ hR₂ (hu_bd r hr_lt) (hw_bd r hr_lt)).2

variable [CompleteSpace U]

private lemma integral_hsStepApprox_inner {κ : Type*} (e : HilbertBasis κ ℝ U)
    (F : Finset κ) {n : ℕ} {τ : ℕ → ℝ≥0} (hτ : MonotoneOn τ (Set.Iic n))
    (uΨ wΨ : ℕ → Ω → (U →L[ℝ] ℝ)) (t : ℝ≥0) (ω : Ω) :
    ∫ s in Set.Icc (0 : ℝ) t,
        (hsStepApprox e F τ uΨ n s ω).hilbertSchmidtInner
          (hsStepApprox e F τ wΨ n s ω) =
      ∑ i ∈ Finset.range n,
        ((min (τ (i + 1)) t : ℝ) - (min (τ i) t : ℝ)) *
          ∑ k ∈ F, uΨ i ω (e k) * wΨ i ω (e k) := by
  let S₁ := hsStepApprox e F τ uΨ n
  let S₂ := hsStepApprox e F τ wΨ n
  let Sp := hsStepApprox e F τ (fun i ω ↦ uΨ i ω + wΨ i ω) n
  let Sm := hsStepApprox e F τ (fun i ω ↦ uΨ i ω - wΨ i ω) n
  have hSp (s : ℝ) : Sp s ω = S₁ s ω + S₂ s ω := by
    ext x
    simp only [Sp, S₁, S₂, hsStepApprox_def, FunLike.coe_sum, Finset.sum_apply, add_apply]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hs : s ∈ Set.Ioc (τ i : ℝ) (τ (i + 1) : ℝ)
    · simp [hs, mul_add, Finset.sum_add_distrib]
    · simp [hs]
  have hSm (s : ℝ) : Sm s ω = S₁ s ω - S₂ s ω := by
    ext x
    simp only [Sm, S₁, S₂, hsStepApprox_def, FunLike.coe_sum, Finset.sum_apply, sub_apply]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hs : s ∈ Set.Ioc (τ i : ℝ) (τ (i + 1) : ℝ)
    · simp [hs, mul_sub, Finset.sum_sub_distrib]
    · simp [hs]
  have hpol (s : ℝ) :
      (S₁ s ω).hilbertSchmidtInner (S₂ s ω) =
        (1 / 4 : ℝ) * ((Sp s ω).hilbertSchmidtNorm ^ 2 - (Sm s ω).hilbertSchmidtNorm ^ 2) := by
    have hs1 := hsStepApprox_isHilbertSchmidt e F τ uΨ n s ω
    have hs2 := hsStepApprox_isHilbertSchmidt e F τ wΨ n s ω
    have hsq_p : ((Sp s ω).hilbertSchmidtNorm : ℝ) ^ 2 =
        (Sp s ω).hilbertSchmidtInner (Sp s ω) :=
      (ContinuousLinearMap.hilbertSchmidtInner_self_eq_sq_hilbertSchmidtNorm (Sp s ω)).symm
    have hsq_m : ((Sm s ω).hilbertSchmidtNorm : ℝ) ^ 2 =
        (Sm s ω).hilbertSchmidtInner (Sm s ω) :=
      (ContinuousLinearMap.hilbertSchmidtInner_self_eq_sq_hilbertSchmidtNorm (Sm s ω)).symm
    rw [hsq_p, hsq_m, hSp s, hSm s,
      ContinuousLinearMap.hilbertSchmidtInner_add_left hs1 hs2 (hs1.add hs2),
      ContinuousLinearMap.hilbertSchmidtInner_add_right hs1 hs1 hs2,
      ContinuousLinearMap.hilbertSchmidtInner_add_right hs2 hs1 hs2,
      ContinuousLinearMap.hilbertSchmidtInner_sub_left hs1 hs2 (hs1.sub hs2),
      ContinuousLinearMap.hilbertSchmidtInner_sub_right hs1 hs1 hs2,
      ContinuousLinearMap.hilbertSchmidtInner_sub_right hs2 hs1 hs2]
    have hsym : (S₂ s ω).hilbertSchmidtInner (S₁ s ω) =
        (S₁ s ω).hilbertSchmidtInner (S₂ s ω) := by
      simpa using ContinuousLinearMap.hilbertSchmidtInner_conj_symm (S₁ s ω) (S₂ s ω)
    rw [hsym]
    ring
  have hcongr_pol :
      ∫ s in Set.Icc (0 : ℝ) t, (S₁ s ω).hilbertSchmidtInner (S₂ s ω) =
        (1 / 4 : ℝ) * ∫ s in Set.Icc (0 : ℝ) t,
          ((Sp s ω).hilbertSchmidtNorm ^ 2 - (Sm s ω).hilbertSchmidtNorm ^ 2) := by
    rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Icc fun s _ ↦ hpol s
  rw [hcongr_pol]
  have hp := integrableOn_hilbertSchmidtNorm_sq_hsStepApprox e F τ (fun i ω ↦ uΨ i ω + wΨ i ω) n t ω
  have hm := integrableOn_hilbertSchmidtNorm_sq_hsStepApprox e F τ (fun i ω ↦ uΨ i ω - wΨ i ω) n t ω
  rw [integral_sub hp hm,
    integral_hilbertSchmidtNorm_sq_hsStepApprox e F hτ (fun i ω ↦ uΨ i ω + wΨ i ω) t ω,
    integral_hilbertSchmidtNorm_sq_hsStepApprox e F hτ (fun i ω ↦ uΨ i ω - wΨ i ω) t ω]
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hs_id :
      ∑ k ∈ F, (uΨ i ω (e k) + wΨ i ω (e k)) ^ 2 -
        ∑ k ∈ F, (uΨ i ω (e k) - wΨ i ω (e k)) ^ 2 =
      4 * ∑ k ∈ F, uΨ i ω (e k) * wΨ i ω (e k) := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  simp only [add_apply, sub_apply, Real.norm_eq_abs, sq_abs]
  rw [← mul_sub, hs_id]
  ring

private lemma elemComplexExp_eq_complexCylindricalExp
    (e : HilbertBasis κ ℝ U) (β : κ → ℝ≥0 → Ω → ℝ) {T : ℝ≥0} {n : ℕ}
    {τ : ℕ → ℝ≥0} (hτ : MonotoneOn τ (Set.Iic n)) (_hτT : ∀ i ≤ n, τ i ≤ T)
    (uΨ wΨ : ℕ → Ω → (U →L[ℝ] ℝ)) (F : Finset κ) (t : ℝ≥0) (ω : Ω) :
    elemComplexExp e β τ uΨ wΨ F n (min t T) ω =
      complexCylindricalExp
        (fun t ω ↦ cylindricalElemIntegral e β (fun i ↦ min (τ i) (min t T)) uΨ F n ω)
        (fun t ω ↦ cylindricalElemIntegral e β (fun i ↦ min (τ i) (min t T)) wΨ F n ω)
        (fun s ω ↦ hsStepApprox e F τ uΨ n (s : ℝ) ω)
        (fun s ω ↦ hsStepApprox e F τ wΨ n (s : ℝ) ω) T t ω := by
  have hqv_step (ψ : ℕ → Ω → (U →L[ℝ] ℝ)) :
      cylindricalQuadVar (fun s ω ↦ hsStepApprox e F τ ψ n (s : ℝ) ω) T t ω =
        ∑ i ∈ Finset.range n, ((min (τ (i + 1)) (min t T) : ℝ) - (min (τ i) (min t T) : ℝ)) *
          ∑ k ∈ F, (ψ i ω (e k)) ^ 2 := by
    rw [cylindricalQuadVar_eq_setIntegral_Icc]
    have hcongr : ∫ s in Set.Icc (0 : ℝ) (min t T : ℝ≥0),
        (hsStepApprox e F τ ψ n (s.toNNReal : ℝ) ω).hilbertSchmidtNorm ^ 2 =
        ∫ s in Set.Icc (0 : ℝ) (min t T : ℝ≥0),
          (hsStepApprox e F τ ψ n s ω).hilbertSchmidtNorm ^ 2 :=
      setIntegral_congr_fun measurableSet_Icc fun s hs ↦ by
        simp only [Real.coe_toNNReal s hs.1]
    rw [hcongr, integral_hilbertSchmidtNorm_sq_hsStepApprox e F hτ ψ (min t T) ω]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 1
    exact Finset.sum_congr rfl fun k _ ↦ by simp [Real.norm_eq_abs, sq_abs]
  have hu_qv := hqv_step uΨ
  have hw_qv := hqv_step wΨ
  have huw : ∫ s in Set.Ioo (0 : ℝ) (min (t : ℝ) (T : ℝ)),
      (hsStepApprox e F τ uΨ n (s.toNNReal : ℝ) ω).hilbertSchmidtInner
        (hsStepApprox e F τ wΨ n (s.toNNReal : ℝ) ω) =
      ∑ i ∈ Finset.range n, ((min (τ (i + 1)) (min t T) : ℝ) - (min (τ i) (min t T) : ℝ)) *
        ∑ k ∈ F, uΨ i ω (e k) * wΨ i ω (e k) := by
    rw [← NNReal.coe_min, setIntegral_congr_set Ioo_ae_eq_Icc]
    have hcongr : ∫ s in Set.Icc (0 : ℝ) (min t T : ℝ≥0),
        (hsStepApprox e F τ uΨ n (s.toNNReal : ℝ) ω).hilbertSchmidtInner
          (hsStepApprox e F τ wΨ n (s.toNNReal : ℝ) ω) =
        ∫ s in Set.Icc (0 : ℝ) (min t T : ℝ≥0),
          (hsStepApprox e F τ uΨ n s ω).hilbertSchmidtInner
            (hsStepApprox e F τ wΨ n s ω) :=
      setIntegral_congr_fun measurableSet_Icc fun s hs ↦ by
        simp only [Real.coe_toNNReal s hs.1]
    rw [hcongr, integral_hsStepApprox_inner e F hτ uΨ wΨ (min t T) ω]
  rw [elemComplexExp, complexCylindricalExp_apply]
  simp_rw [elemComplexStep]
  rw [← Complex.exp_sum]
  congr 1
  simp only [hu_qv, hw_qv, huw, cylindricalElemIntegral_apply, smul_eq_mul]
  push_cast
  simp only [Finset.sum_sub_distrib]
  have hleft :
      ∑ x ∈ Finset.range n, ∑ x_1 ∈ F,
          ((uΨ x ω (e x_1) : ℂ) + Complex.I * (wΨ x ω (e x_1) : ℂ)) *
            ((β x_1 (min (τ (x + 1)) (min t T)) ω : ℂ) -
              (β x_1 (min (τ x) (min t T)) ω : ℂ)) =
        ∑ i ∈ Finset.range n, ∑ k ∈ F,
          ((β k (min (τ (i + 1)) (min t T)) ω : ℂ) - (β k (min (τ i) (min t T)) ω : ℂ)) *
            (uΨ i ω (e k) : ℂ) +
        Complex.I * ∑ i ∈ Finset.range n, ∑ k ∈ F,
          ((β k (min (τ (i + 1)) (min t T)) ω : ℂ) - (β k (min (τ i) (min t T)) ω : ℂ)) *
            (wΨ i ω (e k) : ℂ) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  have hright :
      ∑ x ∈ Finset.range n,
          (1 / 2 : ℂ) * (((min (τ (x + 1)) (min t T) : ℝ) : ℂ) -
            ((min (τ x) (min t T) : ℝ) : ℂ)) *
            ∑ x_1 ∈ F, ((uΨ x ω (e x_1) : ℂ) + Complex.I * (wΨ x ω (e x_1) : ℂ)) ^ 2 =
        (1 / 2 : ℂ) *
            (∑ i ∈ Finset.range n,
              (((min (τ (i + 1)) (min t T) : ℝ) : ℂ) - ((min (τ i) (min t T) : ℝ) : ℂ)) *
                ∑ k ∈ F, (uΨ i ω (e k) : ℂ) ^ 2 -
            ∑ i ∈ Finset.range n,
              (((min (τ (i + 1)) (min t T) : ℝ) : ℂ) - ((min (τ i) (min t T) : ℝ) : ℂ)) *
                ∑ k ∈ F, (wΨ i ω (e k) : ℂ) ^ 2) +
          Complex.I * ∑ i ∈ Finset.range n,
            (((min (τ (i + 1)) (min t T) : ℝ) : ℂ) - ((min (τ i) (min t T) : ℝ) : ℂ)) *
              ∑ k ∈ F, (uΨ i ω (e k) : ℂ) * (wΨ i ω (e k) : ℂ) := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hsq : ∑ k ∈ F, ((uΨ i ω (e k) : ℂ) + Complex.I * (wΨ i ω (e k) : ℂ)) ^ 2 =
        (∑ k ∈ F, (uΨ i ω (e k) : ℂ) ^ 2 - ∑ k ∈ F, (wΨ i ω (e k) : ℂ) ^ 2) +
          2 * Complex.I * ∑ k ∈ F, (uΨ i ω (e k) : ℂ) * (wΨ i ω (e k) : ℂ) := by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hI : Complex.I ^ 2 = -1 := Complex.I_sq
      linear_combination (wΨ i ω (e k) : ℂ) ^ 2 * hI
    rw [hsq]
    ring
  rw [hleft, hright]
  ring

private lemma elemStochasticExp_memLp_and_integral_rpow_le
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : κ → ℝ≥0 → Ω → ℝ}
    (hβ : IsNormalCylindricalBrownian ℱ β P) (e : HilbertBasis κ ℝ U)
    {T : ℝ≥0} {n : ℕ} (F : Finset κ) {τ : ℕ → ℝ≥0}
    (hτ : MonotoneOn τ (Set.Iic n)) (hτT : ∀ i ≤ n, τ i ≤ T)
    {uΨ : ℕ → Ω → (U →L[ℝ] ℝ)}
    (hu_m : ∀ i < n, ∀ k ∈ F, StronglyMeasurable[ℱ (τ i)] (fun ω ↦ uΨ i ω (e k)))
    {R : ℝ} (hR : 0 ≤ R) (hu_bd : ∀ i < n, ∀ ω, ∑ k ∈ F, (uΨ i ω (e k)) ^ 2 ≤ R ^ 2)
    {p : ℝ} (hp : 1 ≤ p) (t : ℝ≥0) :
    let uS : ℝ≥0 → Ω → (U →L[ℝ] ℝ) := fun s ω ↦ hsStepApprox e F τ uΨ n (s : ℝ) ω
    let uM : ℝ≥0 → Ω → ℝ :=
      fun t ω ↦ cylindricalElemIntegral e β (fun i ↦ min (τ i) (min t T)) uΨ F n ω
    let Z := cylindricalStochasticExp uM uS T t
    MemLp Z (ENNReal.ofReal p) P ∧
      ∫ ω, Z ω ^ p ∂P ≤ Real.exp ((p * (p - 1) / 2) * R ^ 2 * (min t T : ℝ)) := by
  let _ : IsProbabilityMeasure P := hβ.isProbabilityMeasure
  intro uS uM Z
  have hp0 : 0 ≤ p := by linarith
  have hS0 :
      (fun (s : ℝ≥0) (ω : Ω) ↦ hsStepApprox e F τ (0 : ℕ → Ω → (U →L[ℝ] ℝ)) n (s : ℝ) ω) =
        0 := by
    ext s ω x
    simp [hsStepApprox_zero_integrand]
  have hM0_fn :
      (fun t ω ↦ cylindricalElemIntegral e β (fun i ↦ min (τ i) (min t T))
        (0 : ℕ → Ω → (U →L[ℝ] ℝ)) F n ω) = 0 := by
    ext t' ω'; simp [cylindricalElemIntegral_apply]
  have hpu_m (i : ℕ) (hi : i < n) (k : κ) (hk : k ∈ F) :
      StronglyMeasurable[ℱ (τ i)] (fun ω ↦ (p • uΨ i ω) (e k)) :=
    (hu_m i hi k hk).const_smul p
  have hpu_bd (i : ℕ) (hi : i < n) (ω : Ω) : ∑ k ∈ F, ((p • uΨ i ω) (e k)) ^ 2 ≤ (p * R) ^ 2 := by
    simp only [smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hu_bd i hi ω) (sq_nonneg p)
  obtain ⟨hint_p, hmart_p⟩ := integrable_and_martingale_elemComplexExp hβ e F hτ hpu_m
    (wΨ := (0 : ℕ → Ω → (U →L[ℝ] ℝ))) (fun _ _ _ _ ↦ stronglyMeasurable_zero)
    (mul_nonneg hp0 hR) le_rfl hpu_bd (fun _ _ _ ↦ by simp) n le_rfl
  have hqv_bd (ω : Ω) : cylindricalQuadVar uS T t ω ≤ R ^ 2 * (min t T : ℝ) := by
    rw [cylindricalQuadVar_eq_setIntegral_Icc]
    have hcongr : ∫ s in Set.Icc (0 : ℝ) (min t T : ℝ≥0),
        (uS s.toNNReal ω).hilbertSchmidtNorm ^ 2 =
        ∫ s in Set.Icc (0 : ℝ) (min t T : ℝ≥0),
          (hsStepApprox e F τ uΨ n s ω).hilbertSchmidtNorm ^ 2 :=
      setIntegral_congr_fun measurableSet_Icc fun s hs ↦ by
        simp only [uS, Real.coe_toNNReal s hs.1]
    rw [hcongr, integral_hilbertSchmidtNorm_sq_hsStepApprox e F hτ uΨ (min t T) ω]
    have hsum_le : ∑ i ∈ Finset.range n,
        ((min (τ (i + 1)) (min t T) : ℝ) - (min (τ i) (min t T) : ℝ)) *
          ∑ k ∈ F, ‖uΨ i ω (e k)‖ ^ 2 ≤
        ∑ i ∈ Finset.range n,
          ((min (τ (i + 1)) (min t T) : ℝ) - (min (τ i) (min t T) : ℝ)) * R ^ 2 := by
      refine Finset.sum_le_sum fun i hi ↦ ?_
      have hi' := Finset.mem_range.mp hi
      have hτi := hτ (Set.mem_Iic.mpr hi'.le) (Set.mem_Iic.mpr (Nat.succ_le_of_lt hi'))
        (Nat.le_succ i)
      have hdiff_nn : 0 ≤ (min (τ (i + 1)) (min t T) : ℝ) - (min (τ i) (min t T) : ℝ) :=
        sub_nonneg.mpr (NNReal.coe_le_coe.mpr (min_le_min_right (min t T) hτi))
      refine mul_le_mul_of_nonneg_left ?_ hdiff_nn
      simpa [Real.norm_eq_abs, sq_abs] using hu_bd i hi' ω
    refine hsum_le.trans ?_
    rw [← Finset.sum_mul, Finset.sum_range_sub (fun i ↦ (min (τ i) (min t T) : ℝ)) n]
    have hle_t : (min (τ n) (min t T) : ℝ) - (min (τ 0) (min t T) : ℝ) ≤ (min t T : ℝ) :=
      sub_le_self _ (le_min (NNReal.coe_nonneg (τ 0)) (le_min t.coe_nonneg T.coe_nonneg)) |>.trans
        (min_le_right (τ n : ℝ) (min (t : ℝ) (T : ℝ)))
    exact (mul_le_mul_of_nonneg_right hle_t (sq_nonneg R)).trans_eq (mul_comm _ _)
  have heq_p (ω : Ω) : Z ω ^ p =
      (elemComplexExp e β τ (fun i ω ↦ p • uΨ i ω) 0 F n (min t T) ω).re *
        Real.exp ((p * (p - 1) / 2) * cylindricalQuadVar uS T t ω) := by
    have h1 := elemComplexExp_eq_complexCylindricalExp e β hτ hτT
      (fun i ω ↦ p • uΨ i ω) 0 F t ω
    have hqv : cylindricalQuadVar
        (fun (s : ℝ≥0) ω ↦ hsStepApprox e F τ (fun i ω ↦ p • uΨ i ω) n (s : ℝ) ω) T t ω =
        p ^ 2 * cylindricalQuadVar uS T t ω := by
      have hS : (fun (s : ℝ≥0) ω ↦ hsStepApprox e F τ (fun i ω ↦ p • uΨ i ω) n (s : ℝ) ω) =
          fun s ω ↦ p • uS s ω := by
        ext s ω x
        dsimp only [uS]
        rw [hsStepApprox_def, hsStepApprox_def, smul_apply, smul_eq_mul]
        simp only [FunLike.coe_sum, Finset.sum_apply]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        by_cases hs : (s : ℝ) ∈ Set.Ioc (τ i : ℝ) (τ (i + 1) : ℝ)
        · simp [hs, Finset.mul_sum, mul_left_comm]
        · simp [hs]
      rw [hS, cylindricalQuadVar_smul]
    have hM : cylindricalElemIntegral e β (fun i ↦ min (τ i) (min t T))
        (fun i ω ↦ p • uΨ i ω) F n ω = p * uM t ω := by
      simp [uM, cylindricalElemIntegral_apply, Finset.mul_sum, mul_left_comm]
    rw [h1, hS0, hM0_fn, complexCylindricalExp_zero_right, Complex.ofReal_re,
      cylindricalStochasticExp_apply, hqv, hM, show Z ω = cylindricalStochasticExp uM uS T t ω
        from rfl, cylindricalStochasticExp_apply, ← Real.exp_mul, ← Real.exp_add]
    congr 1; ring
  have hdom (ω : Ω) : Z ω ^ p ≤ Real.exp ((p * (p - 1) / 2) * R ^ 2 * (min t T : ℝ)) *
      (elemComplexExp e β τ (fun i ω ↦ p • uΨ i ω) 0 F n (min t T) ω).re := by
    rw [heq_p ω, mul_comm]
    have hpos_r : 0 ≤ (elemComplexExp e β τ (fun i ω ↦ p • uΨ i ω) 0 F n (min t T) ω).re := by
      rw [elemComplexExp_eq_complexCylindricalExp e β hτ hτT, hS0, hM0_fn,
        complexCylindricalExp_zero_right, Complex.ofReal_re]
      exact cylindricalStochasticExp_nonneg _ _ _ _ _
    refine mul_le_mul_of_nonneg_right ?_ hpos_r
    apply Real.exp_le_exp.mpr
    have hpp : 0 ≤ p * (p - 1) / 2 := by nlinarith
    nlinarith [hqv_bd ω]
  have hZ_sm : AEStronglyMeasurable Z P := by
    have heq : Z = fun ω ↦ (elemComplexExp e β τ uΨ 0 F n (min t T) ω).re := by
      ext ω
      rw [elemComplexExp_eq_complexCylindricalExp e β hτ hτT, hS0, hM0_fn,
        complexCylindricalExp_zero_right, Complex.ofReal_re]
    rw [heq]
    exact ((integrable_and_martingale_elemComplexExp hβ e F hτ hu_m
      (wΨ := (0 : ℕ → Ω → (U →L[ℝ] ℝ))) (fun _ _ _ _ ↦ stronglyMeasurable_zero)
      hR le_rfl hu_bd (fun _ _ _ ↦ by simp) n le_rfl).1 (min t T)).re.aestronglyMeasurable
  have hint_Zp : Integrable (fun ω ↦ Z ω ^ p) P := by
    have hZ_meas : AEStronglyMeasurable (fun ω ↦ Z ω ^ p) P :=
      (Continuous.rpow_const continuous_id
        (fun _ ↦ Or.inr hp0)).aestronglyMeasurable.comp_aemeasurable hZ_sm.aemeasurable
    exact ((hint_p (min t T)).re.const_mul
      (Real.exp ((p * (p - 1) / 2) * R ^ 2 * (min t T : ℝ)))).mono' hZ_meas
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (cylindricalStochasticExp_nonneg _ _ _ _ _) _)]
        exact hdom ω)
  have hmean_re : ∫ ω, (elemComplexExp e β τ (fun i ω ↦ p • uΨ i ω) 0 F n (min t T) ω).re ∂P =
    1 := by
    have h0 := hmart_p.setIntegral_eq (bot_le : (0 : ℝ≥0) ≤ min t T) MeasurableSet.univ
    have heq0 : elemComplexExp e β τ (fun i ω ↦ p • uΨ i ω) 0 F n 0 = 1 := by
      ext ω; simp [elemComplexExp, elemComplexStep]
    rw [show (⊥ : ℝ≥0) = 0 from rfl, heq0] at h0
    simp only [setIntegral_univ, Pi.one_apply] at h0
    have h1 : (1 : ℂ) = ∫ ω, elemComplexExp e β τ (fun i ω ↦ p • uΨ i ω) 0 F n (min t T) ω ∂P :=
      by simpa using h0
    have hre := congrArg Complex.re h1.symm
    have hint_re : ∫ ω, (elemComplexExp e β τ (fun i ω ↦ p • uΨ i ω) 0 F n (min t T) ω).re ∂P =
        (∫ ω, elemComplexExp e β τ (fun i ω ↦ p • uΨ i ω) 0 F n (min t T) ω ∂P).re :=
      Complex.reCLM.integral_comp_comm (hint_p (min t T))
    rw [hint_re, hre, Complex.one_re]
  have hle_int : ∫ ω, Z ω ^ p ∂P ≤ Real.exp ((p * (p - 1) / 2) * R ^ 2 * (min t T : ℝ)) := by
    calc ∫ ω, Z ω ^ p ∂P
        ≤ ∫ ω, Real.exp ((p * (p - 1) / 2) * R ^ 2 * (min t T : ℝ)) *
            (elemComplexExp e β τ (fun i ω ↦ p • uΨ i ω) 0 F n (min t T) ω).re ∂P :=
          integral_mono hint_Zp ((hint_p (min t T)).re.const_mul _) hdom
      _ = Real.exp ((p * (p - 1) / 2) * R ^ 2 * (min t T : ℝ)) := by
          rw [integral_const_mul, hmean_re, mul_one]
  have hmem : MemLp Z (ENNReal.ofReal p) P := by
    rw [← integrable_norm_rpow_iff hZ_sm (ENNReal.ofReal_pos.mpr (by linarith)).ne'
      ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hp0]
    exact hint_Zp.congr (Eventually.of_forall fun ω ↦ by
      dsimp only [Z]
      rw [Real.norm_of_nonneg (cylindricalStochasticExp_nonneg _ _ _ _ _)])
  exact ⟨hmem, hle_int⟩

end ElementaryStepExp

/-- Integrability and `ℱ`-martingale property of `complexCylindricalExp` for bounded
adapted finite-mode elementary step integrands on a monotone grid `τ ≤ T`. -/
theorem martingale_complexCylindricalExp_step {Ω κ U : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : κ → ℝ≥0 → Ω → ℝ}
    (hβ : IsNormalCylindricalBrownian ℱ β P) (e : HilbertBasis κ ℝ U)
    {T : ℝ≥0} {n : ℕ} (F : Finset κ) {τ : ℕ → ℝ≥0}
    (hτ : MonotoneOn τ (Set.Iic n)) (hτT : ∀ i ≤ n, τ i ≤ T)
    {uΨ wΨ : ℕ → Ω → (U →L[ℝ] ℝ)}
    (hu_m : ∀ i < n, ∀ k ∈ F, StronglyMeasurable[ℱ (τ i)] (fun ω ↦ uΨ i ω (e k)))
    (hw_m : ∀ i < n, ∀ k ∈ F, StronglyMeasurable[ℱ (τ i)] (fun ω ↦ wΨ i ω (e k)))
    {R₁ R₂ : ℝ} (hR₁ : 0 ≤ R₁) (hR₂ : 0 ≤ R₂)
    (hu_bd : ∀ i < n, ∀ ω, ∑ k ∈ F, (uΨ i ω (e k)) ^ 2 ≤ R₁ ^ 2)
    (hw_bd : ∀ i < n, ∀ ω, ∑ k ∈ F, (wΨ i ω (e k)) ^ 2 ≤ R₂ ^ 2) :
    let uS : ℝ≥0 → Ω → (U →L[ℝ] ℝ) := fun s ω ↦ hsStepApprox e F τ uΨ n (s : ℝ) ω
    let wS : ℝ≥0 → Ω → (U →L[ℝ] ℝ) := fun s ω ↦ hsStepApprox e F τ wΨ n (s : ℝ) ω
    let uM : ℝ≥0 → Ω → ℝ :=
      fun t ω ↦ cylindricalElemIntegral e β (fun i ↦ min (τ i) (min t T)) uΨ F n ω
    let wM : ℝ≥0 → Ω → ℝ :=
      fun t ω ↦ cylindricalElemIntegral e β (fun i ↦ min (τ i) (min t T)) wΨ F n ω
    (∀ t : ℝ≥0, Integrable (complexCylindricalExp uM wM uS wS T t) P) ∧
      Martingale (complexCylindricalExp uM wM uS wS T) ℱ P := by
  intro uS wS uM wM
  have heq : complexCylindricalExp uM wM uS wS T = elemComplexExp e β τ uΨ wΨ F n := by
    ext t ω
    rw [← elemComplexExp_eq_complexCylindricalExp e β hτ hτT uΨ wΨ F t ω]
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    have hi' := Finset.mem_range.mp hi
    have hmin1 : min (τ (i + 1)) (min t T) = min (τ (i + 1)) t := by
      rw [min_left_comm, min_eq_left (hτT (i + 1) (Nat.succ_le_of_lt hi')), min_comm]
    have hmin0 : min (τ i) (min t T) = min (τ i) t := by
      rw [min_left_comm, min_eq_left (hτT i hi'.le), min_comm]
    simp only [elemComplexStep, ← NNReal.coe_min, hmin1, hmin0]
  rw [heq]
  exact integrable_and_martingale_elemComplexExp hβ e F hτ hu_m hw_m hR₁ hR₂ hu_bd hw_bd n le_rfl

/-- `L^p(P)` membership and explicit exponential moment bound (`1 ≤ p`) for elementary step
cylindrical stochastic exponentials. -/
theorem cylindricalStochasticExp_memLp_step {Ω κ U : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : κ → ℝ≥0 → Ω → ℝ}
    (hβ : IsNormalCylindricalBrownian ℱ β P) (e : HilbertBasis κ ℝ U)
    {T : ℝ≥0} {n : ℕ} (F : Finset κ) {τ : ℕ → ℝ≥0}
    (hτ : MonotoneOn τ (Set.Iic n)) (hτT : ∀ i ≤ n, τ i ≤ T)
    {uΨ : ℕ → Ω → (U →L[ℝ] ℝ)}
    (hu_m : ∀ i < n, ∀ k ∈ F, StronglyMeasurable[ℱ (τ i)] (fun ω ↦ uΨ i ω (e k)))
    {R : ℝ} (hR : 0 ≤ R) (hu_bd : ∀ i < n, ∀ ω, ∑ k ∈ F, (uΨ i ω (e k)) ^ 2 ≤ R ^ 2)
    {p : ℝ} (hp : 1 ≤ p) (t : ℝ≥0) :
    let uS : ℝ≥0 → Ω → (U →L[ℝ] ℝ) := fun s ω ↦ hsStepApprox e F τ uΨ n (s : ℝ) ω
    let uM : ℝ≥0 → Ω → ℝ :=
      fun t ω ↦ cylindricalElemIntegral e β (fun i ↦ min (τ i) (min t T)) uΨ F n ω
    MemLp (cylindricalStochasticExp uM uS T t) (ENNReal.ofReal p) P ∧
      ∫ ω, cylindricalStochasticExp uM uS T t ω ^ p ∂P ≤
        Real.exp ((p * (p - 1) / 2) * R ^ 2 * (min t T : ℝ)) :=
  elemStochasticExp_memLp_and_integral_rpow_le hβ e F hτ hτT hu_m hR hu_bd hp t

end PaperLib.ProbabilityTheory

end
