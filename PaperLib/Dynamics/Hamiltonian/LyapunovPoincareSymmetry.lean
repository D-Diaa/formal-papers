module

public import Mathlib.Algebra.Algebra.Spectrum.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Star.SelfAdjoint
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.LinearAlgebra.SymplecticGroup
public import Mathlib.Topology.ContinuousOn

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Normed.Lp.Matrix
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Analysis.InnerProductSpace.Adjoint

/-!
# Lyapunov-Poincaré Spectral Symmetry for Hamiltonian and Symplectic Flows

This module develops the abstract Hilbert-space, ordinary-differential-equation, and real-matrix
formulations of Lyapunov-Poincaré spectral symmetry (`μ ∈ σ(U)` iff `(star μ)⁻¹ ∈ σ(U)`),
together with global invertibility of linear evolution operators on compact intervals and the
reciprocal degree-6 to degree-3 polynomial reduction.

## Main declarations

- **Unit-circle inversion**: `Dynamics.unitCircleInversion`,
  `Dynamics.unitCircleInversion_apply`, `Dynamics.unitCircleInversion_involutive`,
  `Dynamics.norm_unitCircleInversion`, `Dynamics.unitCircleInversion_eq_self_iff`,
  `Dynamics.one_lt_norm_unitCircleInversion_iff`.
- **Hilbert-space spectral and `J`-unitary symmetry**: `Dynamics.mem_spectrum_adjoint_iff`,
  `Dynamics.spectrum_adjoint`, `Dynamics.adjoint_eq_conj_inv_of_adjoint_comp_eq`,
  `Dynamics.mem_spectrum_unitCircleInversion_iff`, `Dynamics.lyapunovPoincare_spectrum_eq`.
- **ODE conservation and global invertibility**: `Dynamics.adjoint_comp_J_comp_eq_J`,
  `Dynamics.isUnit_of_hasDerivAt_linear`, `Dynamics.isUnit_of_adjoint_comp_J_comp_eq_J`,
  `Dynamics.lyapunovPoincare_of_hasDerivAt`,
  `Dynamics.lyapunovPoincare_of_hasDerivAt_finiteDimensional`.
- **Matrix and symplectic specializations**: `Dynamics.symplectic_spectrum_eq`,
  `Dynamics.lyapunovPoincare_realMatrix_of_hasDerivAt`.
- **Reciprocal degree-6 polynomial reduction**: `Dynamics.reciprocalDeg6Poly`,
  `Dynamics.reciprocalDeg6Poly_apply`, `Dynamics.reciprocalDeg3ReducedPoly`,
  `Dynamics.reciprocalDeg3ReducedPoly_apply`, `Dynamics.reciprocalDeg6Poly_eval_eq_mul_cubed`,
  `Dynamics.reciprocalDeg6Poly_eval_eq_zero_iff`, `Dynamics.reciprocalDeg6Poly_eval_inv_iff`.
-/

namespace Dynamics

open ContinuousLinearMap Polynomial Set
open scoped ComplexConjugate ENNReal InnerProduct NNReal Topology

public section

noncomputable section

/-! ### Unit-circle inversion -/

/-- Inversion with respect to the unit circle in `ℂ`: `μ ↦ (star μ)⁻¹`. -/
def unitCircleInversion (μ : ℂ) : ℂ := (star μ)⁻¹

/-- Definition of `unitCircleInversion` as a function. -/
theorem unitCircleInversion_def : unitCircleInversion = fun μ : ℂ ↦ (star μ)⁻¹ := by
  funext μ
  unfold unitCircleInversion
  rfl

/-- Evaluation formula for `unitCircleInversion`. -/
@[simp]
theorem unitCircleInversion_apply (μ : ℂ) : unitCircleInversion μ = (star μ)⁻¹ := by
  unfold unitCircleInversion
  rfl

/-- Unit-circle inversion is an involution on `ℂ \ {0}`. -/
theorem unitCircleInversion_involutive {μ : ℂ} (hμ : μ ≠ 0) :
    unitCircleInversion (unitCircleInversion μ) = μ := by
  rw [unitCircleInversion_apply, unitCircleInversion_apply, star_inv₀, star_star]
  exact (eq_inv_of_mul_eq_one_left (mul_inv_cancel₀ hμ)).symm

/-- Norm of the unit-circle inversion. -/
theorem norm_unitCircleInversion (μ : ℂ) : ‖unitCircleInversion μ‖ = ‖μ‖⁻¹ := by
  simp [unitCircleInversion_apply]

/-- A nonzero complex number is fixed by `unitCircleInversion` iff it lies on the unit circle. -/
theorem unitCircleInversion_eq_self_iff {μ : ℂ} (hμ : μ ≠ 0) :
    unitCircleInversion μ = μ ↔ ‖μ‖ = 1 := by
  rw [unitCircleInversion_apply, inv_eq_iff_eq_inv]
  constructor
  · intro h
    have hmul : μ * star μ = 1 := by
      rw [h, mul_inv_cancel₀ hμ]
    have hsq : (‖μ‖ : ℂ) ^ 2 = 1 := by
      have h' := Complex.mul_conj μ
      rw [← Complex.star_def, hmul] at h'
      simpa [Complex.normSq_eq_norm_sq] using h'.symm
    have hsqR : ‖μ‖ ^ 2 = 1 := by exact_mod_cast hsq
    nlinarith [norm_nonneg μ]
  · intro h
    have hmul : μ * star μ = 1 := by
      have h' := Complex.mul_conj μ
      rw [← Complex.star_def, Complex.normSq_eq_norm_sq, h] at h'
      simpa using h'
    exact eq_inv_of_mul_eq_one_right hmul

/-- Unit-circle inversion maps the punctured open unit disk onto the exterior of the closed unit
disk. -/
theorem one_lt_norm_unitCircleInversion_iff {μ : ℂ} (hμ : μ ≠ 0) :
    1 < ‖unitCircleInversion μ‖ ↔ ‖μ‖ < 1 := by
  rw [norm_unitCircleInversion, one_lt_inv₀ (norm_pos_iff.mpr hμ)]

/-! ### Hilbert-space spectral and `J`-unitary symmetry -/

section HilbertSpectral

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A complex number lies in the spectrum of `T†` iff its conjugate lies in the spectrum of `T`. -/
theorem mem_spectrum_adjoint_iff (T : H →L[ℂ] H) (μ : ℂ) :
    μ ∈ spectrum ℂ (T†) ↔ star μ ∈ spectrum ℂ T := by
  simp only [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one]
  refine not_congr ?_
  have hstar : star (μ • (1 : H →L[ℂ] H) - T†) = star μ • (1 : H →L[ℂ] H) - T := by
    simp [star_sub, star_smul, ContinuousLinearMap.star_eq_adjoint]
  constructor
  · intro h
    rw [← hstar]
    exact h.star
  · intro h
    have hs := h.star
    rw [← hstar, star_star] at hs
    exact hs

/-- The spectrum of the adjoint equals the complex conjugate of the spectrum. -/
theorem spectrum_adjoint (T : H →L[ℂ] H) :
    spectrum ℂ (T†) = star '' spectrum ℂ T := by
  ext μ
  rw [mem_spectrum_adjoint_iff]
  constructor
  · intro h
    exact ⟨star μ, h, star_star μ⟩
  · rintro ⟨ν, hν, rfl⟩
    simpa using hν

/-- If `U† ∘L J ∘L U = J` with `J` and `U` invertible, then `U† = J ∘L U⁻¹ ∘L J⁻¹`. -/
theorem adjoint_eq_conj_inv_of_adjoint_comp_eq {J U : H →L[ℂ] H}
    (hJ : IsUnit J) (hU : IsUnit U) (hW : U† ∘L J ∘L U = J) :
    U† = J ∘L (↑hU.unit⁻¹ : H →L[ℂ] H) ∘L (↑hJ.unit⁻¹ : H →L[ℂ] H) := by
  have hu_inv : U ∘L (↑hU.unit⁻¹ : H →L[ℂ] H) = 1 := by
    rw [← ContinuousLinearMap.mul_def]
    nth_rw 1 [← hU.unit_spec]
    exact Units.mul_inv hU.unit
  have hj_inv : J ∘L (↑hJ.unit⁻¹ : H →L[ℂ] H) = 1 := by
    rw [← ContinuousLinearMap.mul_def]
    nth_rw 1 [← hJ.unit_spec]
    exact Units.mul_inv hJ.unit
  have hcomp1 : ∀ A : H →L[ℂ] H, A ∘L (1 : H →L[ℂ] H) = A := fun A ↦ by
    rw [← ContinuousLinearMap.mul_def, mul_one]
  have h1 : U† ∘L J = J ∘L (↑hU.unit⁻¹ : H →L[ℂ] H) := by
    calc
      U† ∘L J = U† ∘L (J ∘L 1) := by rw [hcomp1 J]
      _ = U† ∘L (J ∘L (U ∘L (↑hU.unit⁻¹ : H →L[ℂ] H))) := by rw [hu_inv]
      _ = (U† ∘L J ∘L U) ∘L (↑hU.unit⁻¹ : H →L[ℂ] H) := by
        simp only [ContinuousLinearMap.comp_assoc]
      _ = J ∘L (↑hU.unit⁻¹ : H →L[ℂ] H) := by rw [hW]
  calc
    U† = U† ∘L 1 := by rw [hcomp1 (U†)]
    _ = U† ∘L (J ∘L (↑hJ.unit⁻¹ : H →L[ℂ] H)) := by rw [hj_inv]
    _ = (U† ∘L J) ∘L (↑hJ.unit⁻¹ : H →L[ℂ] H) := by
      simp only [ContinuousLinearMap.comp_assoc]
    _ = J ∘L (↑hU.unit⁻¹ : H →L[ℂ] H) ∘L (↑hJ.unit⁻¹ : H →L[ℂ] H) := by
      rw [h1, ContinuousLinearMap.comp_assoc]

/-- Pointwise spectral invariance under `unitCircleInversion` for invertible `J`-unitary
operators. -/
theorem mem_spectrum_unitCircleInversion_iff {J U : H →L[ℂ] H}
    (hJ : IsUnit J) (hU : IsUnit U) (hW : U† ∘L J ∘L U = J) (μ : ℂ) :
    μ ∈ spectrum ℂ U ↔ unitCircleInversion μ ∈ spectrum ℂ U := by
  by_cases hμ : μ = 0
  · subst hμ
    simp only [unitCircleInversion_apply, star_zero, _root_.inv_zero]
  · have h_spec_adj : spectrum ℂ (U†) = spectrum ℂ (↑hU.unit⁻¹ : H →L[ℂ] H) := by
      rw [adjoint_eq_conj_inv_of_adjoint_comp_eq hJ hU hW, ← ContinuousLinearMap.comp_assoc]
      simpa only [ContinuousLinearMap.mul_def, hJ.unit_spec] using
        (spectrum.units_conjugate (R := ℂ) (a := (↑hU.unit⁻¹ : H →L[ℂ] H)) (u := hJ.unit))
    have h_star : star μ ≠ 0 := star_ne_zero.mpr hμ
    let r : ℂˣ := Units.mk0 (unitCircleInversion μ) (inv_ne_zero h_star)
    have hr_inv : (↑r⁻¹ : ℂ) = star μ := by
      simp [r, unitCircleInversion_apply]
    have h1 : μ ∈ spectrum ℂ U ↔ star μ ∈ spectrum ℂ (U†) := by
      rw [mem_spectrum_adjoint_iff, star_star]
    have h2 : star μ ∈ spectrum ℂ (U†) ↔
        (↑r⁻¹ : ℂ) ∈ spectrum ℂ (↑hU.unit⁻¹ : H →L[ℂ] H) := by
      rw [hr_inv, h_spec_adj]
    have h3 : (↑r⁻¹ : ℂ) ∈ spectrum ℂ (↑hU.unit⁻¹ : H →L[ℂ] H) ↔
        (r : ℂ) ∈ spectrum ℂ (hU.unit : H →L[ℂ] H) :=
      (spectrum.inv_mem_iff (r := r) (a := hU.unit)).symm
    have h4 : (r : ℂ) ∈ spectrum ℂ (hU.unit : H →L[ℂ] H) ↔
        unitCircleInversion μ ∈ spectrum ℂ U := by
      simp [r]
    exact h1.trans (h2.trans (h3.trans h4))

/-- Lyapunov-Poincaré spectral symmetry for invertible `J`-unitary operators on a Hilbert space. -/
theorem lyapunovPoincare_spectrum_eq {J U : H →L[ℂ] H}
    (hJ : IsUnit J) (hU : IsUnit U) (hW : U† ∘L J ∘L U = J) :
    spectrum ℂ U = unitCircleInversion '' spectrum ℂ U := by
  ext μ
  constructor
  · intro hμ
    have hne : μ ≠ 0 := by
      have h0 : (0 : ℂ) ∉ spectrum ℂ U := (spectrum.zero_notMem_iff (R := ℂ)).mpr hU
      exact fun h ↦ h0 (h ▸ hμ)
    refine ⟨unitCircleInversion μ, (mem_spectrum_unitCircleInversion_iff hJ hU hW μ).mp hμ, ?_⟩
    exact unitCircleInversion_involutive hne
  · rintro ⟨ν, hν, rfl⟩
    exact (mem_spectrum_unitCircleInversion_iff hJ hU hW ν).mp hν

end HilbertSpectral

/-! ### ODE conservation and global invertibility -/

section ODEEvolution

private lemma isUnit_of_comp_self_eq_neg_one {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℂ H] (J : H →L[ℂ] H) (hJ_sq : J ∘L J = -1) : IsUnit J := by
  have h1 : J * (-J) = 1 := by
    rw [mul_neg, ContinuousLinearMap.mul_def, hJ_sq, neg_neg]
  have h2 : (-J) * J = 1 := by
    rw [neg_mul, ContinuousLinearMap.mul_def, hJ_sq, neg_neg]
  exact ⟨⟨J, -J, h1, h2⟩, rfl⟩

private lemma hasDerivAt_adjoint {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {U : ℝ → H →L[ℂ] H} {U' : H →L[ℂ] H} {t : ℝ}
    (hU : HasDerivAt U U' t) : HasDerivAt (fun s ↦ (U s)†) (U'†) t := by
  have hadj := ContinuousLinearMap.hasFDerivAt
    (ContinuousLinearMap.adjointRealCLM (𝕜 := ℂ) (V := H) (W := H)) (x := U t)
  have hcomp := hadj.comp_hasDerivAt t hU
  simpa [Function.comp_def, ContinuousLinearMap.adjointRealCLM_apply] using hcomp

private lemma hasDerivAt_clm_mul {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    {c d : ℝ → H →L[ℂ] H} {c' d' : H →L[ℂ] H} {t : ℝ}
    (hc : HasDerivAt c c' t) (hd : HasDerivAt d d' t) :
    HasDerivAt (fun s ↦ c s ∘L d s) (c' ∘L d t + c t ∘L d') t := by
  let B := (ContinuousLinearMap.compL ℂ H H H).bilinearRestrictScalars ℝ
  have h := B.hasDerivAt_of_bilinear (fun _ ↦ hc) (fun _ ↦ hd)
  simpa [B, add_comm] using h

private lemma hasDerivWithinAt_clm_mul {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    {c d : ℝ → H →L[ℂ] H} {c' d' : H →L[ℂ] H} {s : Set ℝ} {t : ℝ}
    (hc : HasDerivWithinAt c c' s t) (hd : HasDerivWithinAt d d' s t) :
    HasDerivWithinAt (fun u ↦ c u ∘L d u) (c' ∘L d t + c t ∘L d') s t := by
  let B := (ContinuousLinearMap.compL ℂ H H H).bilinearRestrictScalars ℝ
  have h := B.hasDerivWithinAt_of_bilinear hc hd
  simpa [B, add_comm] using h

/-- Conservation of the `J`-quadratic form `U(t)† ∘L J ∘L U(t) = J` along the linear
Hamiltonian flow `U'(t) = J ∘L A(t) ∘L U(t)`. -/
theorem adjoint_comp_J_comp_eq_J {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {J : H →L[ℂ] H} {A U : ℝ → H →L[ℂ] H} {T : ℝ}
    (hT : 0 ≤ T) (hJ_skew : J† = -J) (hJ_sq : J ∘L J = -1)
    (hA_sa : ∀ t ∈ Set.Icc 0 T, IsSelfAdjoint (A t))
    (hU0 : U 0 = 1) (hU_deriv : ∀ t ∈ Set.Icc 0 T, HasDerivAt U (J ∘L A t ∘L U t) t) :
    ∀ t ∈ Set.Icc 0 T, (U t)† ∘L J ∘L U t = J := by
  let W : ℝ → H →L[ℂ] H := fun s ↦ (U s)† ∘L J ∘L U s
  have hW_deriv : ∀ t ∈ Set.Icc 0 T, HasDerivAt W 0 t := by
    intro t ht
    have hU := hU_deriv t ht
    have hUadj : HasDerivAt (fun s ↦ (U s)†) ((J ∘L A t ∘L U t)†) t :=
      hasDerivAt_adjoint hU
    have hJU : HasDerivAt (fun s ↦ J ∘L U s) (0 ∘L U t + J ∘L (J ∘L A t ∘L U t)) t :=
      hasDerivAt_clm_mul (hasDerivAt_const t J) hU
    have hW_raw : HasDerivAt W
        ((J ∘L A t ∘L U t)† ∘L (J ∘L U t) + (U t)† ∘L (0 ∘L U t + J ∘L (J ∘L A t ∘L U t))) t :=
      hasDerivAt_clm_mul hUadj hJU
    have h_zero : (J ∘L A t ∘L U t)† ∘L (J ∘L U t) +
        (U t)† ∘L (0 ∘L U t + J ∘L (J ∘L A t ∘L U t)) = 0 := by
      have hA_adj : (A t)† = A t := (hA_sa t ht).adjoint_eq
      rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp, hA_adj, hJ_skew]
      simp only [← ContinuousLinearMap.mul_def, mul_assoc]
      have hsq : J * J = -1 := by simpa only [ContinuousLinearMap.mul_def] using hJ_sq
      rw [zero_mul, zero_add, neg_mul, mul_neg, mul_neg]
      rw [← mul_assoc J J (U t), hsq, neg_mul, one_mul, mul_neg, mul_neg, neg_neg]
      rw [← mul_assoc J J (A t * U t), hsq, neg_mul, one_mul, mul_neg, add_neg_cancel]
    exact h_zero ▸ hW_raw
  have hW_const : ∀ t ∈ Set.Icc 0 T, W t = W 0 := by
    rcases eq_or_lt_of_le hT with rfl | hT_pos
    · intro t ht
      have : t = 0 := le_antisymm ht.2 ht.1
      subst this
      rfl
    · have hdiff : DifferentiableOn ℝ W (Set.Icc 0 T) := fun t ht ↦
        (hW_deriv t ht).differentiableAt.differentiableWithinAt
      have hfderiv : ∀ t ∈ Set.Icc 0 T, fderivWithin ℝ W (Set.Icc 0 T) t = 0 := by
        intro t ht
        have hu : UniqueDiffWithinAt ℝ (Set.Icc 0 T) t :=
          uniqueDiffOn_Icc hT_pos t ht
        have hf := ((hW_deriv t ht).hasFDerivAt.hasFDerivWithinAt).fderivWithin hu
        simpa using hf
      intro t ht
      exact (convex_Icc 0 T).is_const_of_fderivWithin_eq_zero hdiff hfderiv ht
        (left_mem_Icc.mpr hT)
  intro t ht
  calc
    (U t)† ∘L J ∘L U t = W t := rfl
    _ = W 0 := hW_const t ht
    _ = J := by
      rw [show W 0 = (U 0)† ∘L J ∘L U 0 from rfl, hU0, ContinuousLinearMap.adjoint_one]
      simp only [← ContinuousLinearMap.mul_def, one_mul, mul_one]

private lemma linear_ode_step {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    [CompleteSpace H] {K : ℝ → H →L[ℂ] H} {T : ℝ} (M : ℝ≥0)
    (hM : ∀ t ∈ Set.Icc 0 T, ‖K t‖ ≤ M) (hK : ContinuousOn K (Set.Icc 0 T))
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hbT : b ≤ T)
    (hlen : b - a ≤ (2 * ((M : ℝ) + 1))⁻¹) (x₀ : H →L[ℂ] H) :
    ∃ α : ℝ → H →L[ℂ] H, α b = x₀ ∧
      ∀ t ∈ Set.Icc a b, HasDerivWithinAt α (K t ∘L α t) (Set.Icc a b) t := by
  let E := H →L[ℂ] H
  let f : ℝ → E → E := fun t x ↦ K t ∘L x
  let ar : ℝ≥0 := ‖x₀‖₊ + 1
  let L : ℝ≥0 := M * (2 * ‖x₀‖₊ + 1)
  have hsub : Set.Icc a b ⊆ Set.Icc 0 T := Set.Icc_subset_Icc ha hbT
  have hpl : IsPicardLindelof f (tmin := a) (tmax := b) ⟨b, right_mem_Icc.mpr hab⟩
      x₀ ar 0 L M := by
    refine
      { lipschitzOnWith := fun t ht ↦ ?_
        continuousOn := fun x _ ↦ ?_
        norm_le := fun t ht x hx ↦ ?_
        mul_max_le := ?_ }
    · intro x _ y _
      rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm]
      have h1 : f t x - f t y = K t ∘L (x - y) := by
        dsimp [f]
        rw [ContinuousLinearMap.comp_sub]
      calc
        ENNReal.ofReal ‖f t x - f t y‖ = ENNReal.ofReal ‖K t ∘L (x - y)‖ := by rw [h1]
        _ ≤ ENNReal.ofReal (‖K t‖ * ‖x - y‖) :=
          ENNReal.ofReal_le_ofReal (ContinuousLinearMap.opNorm_comp_le _ _)
        _ ≤ ENNReal.ofReal ((M : ℝ) * ‖x - y‖) :=
          ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (hM t (hsub ht)) (norm_nonneg _))
        _ = (M : ℝ≥0∞) * ENNReal.ofReal ‖x - y‖ := by
          rw [ENNReal.ofReal_mul (NNReal.coe_nonneg M), ENNReal.ofReal_coe_nnreal]
    · have hcont : Continuous fun A : E ↦ A ∘L x :=
        ((ContinuousLinearMap.compL ℂ H H H).flip x).continuous
      exact (hcont.comp_continuousOn (hK.mono hsub))
    · have hnorm_x : ‖x‖ ≤ 2 * ‖x₀‖ + 1 := by
        have hx' : ‖x - x₀‖ ≤ (ar : ℝ) := mem_closedBall_iff_norm.mp hx
        have htri : ‖x‖ ≤ ‖x - x₀‖ + ‖x₀‖ := by
          simpa [sub_add_cancel] using norm_add_le (x - x₀) x₀
        dsimp [ar] at hx'
        linarith
      calc
        ‖f t x‖ = ‖K t ∘L x‖ := rfl
        _ ≤ ‖K t‖ * ‖x‖ := ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ (M : ℝ) * (2 * ‖x₀‖ + 1) :=
          mul_le_mul (hM t (hsub ht)) hnorm_x (norm_nonneg x) (NNReal.coe_nonneg M)
        _ = (L : ℝ) := by dsimp [L]
    · have hmax : max (b - b) (b - a) = b - a := by
        rw [sub_self, max_eq_right (sub_nonneg.mpr hab)]
      rw [NNReal.coe_zero, sub_zero]
      change (L : ℝ) * max (b - b) (b - a) ≤ (ar : ℝ)
      rw [hmax]
      have hpos : (0 : ℝ) < 2 * ((M : ℝ) + 1) := by positivity
      have hL_le : (L : ℝ) ≤ (M + 1 : ℝ) * (2 * (‖x₀‖ + 1)) := by
        dsimp [L]
        nlinarith [norm_nonneg x₀, NNReal.coe_nonneg M]
      calc
        (L : ℝ) * (b - a) ≤ (L : ℝ) * (2 * ((M : ℝ) + 1))⁻¹ :=
          mul_le_mul_of_nonneg_left hlen (NNReal.coe_nonneg L)
        _ ≤ ((M + 1 : ℝ) * (2 * (‖x₀‖ + 1))) * (2 * ((M : ℝ) + 1))⁻¹ :=
          mul_le_mul_of_nonneg_right hL_le (inv_nonneg.mpr hpos.le)
        _ = ‖x₀‖ + 1 := by field_simp
        _ = (ar : ℝ) := by dsimp [ar]
  exact hpl.exists_eq_forall_mem_Icc_hasDerivWithinAt₀

private lemma linear_ode_multi_step {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    [CompleteSpace H] {K : ℝ → H →L[ℂ] H} {T : ℝ} (M : ℝ≥0)
    (hM : ∀ t ∈ Set.Icc 0 T, ‖K t‖ ≤ M) (hK : ContinuousOn K (Set.Icc 0 T)) :
    ∀ (n : ℕ) (a b : ℝ), 0 ≤ a → a ≤ b → b ≤ T →
      b - a ≤ (n : ℝ) * (2 * ((M : ℝ) + 1))⁻¹ → ∀ x₀ : H →L[ℂ] H,
        ∃ α : ℝ → H →L[ℂ] H, α b = x₀ ∧
          ∀ t ∈ Set.Icc a b, HasDerivWithinAt α (K t ∘L α t) (Set.Icc a b) t := by
  let δ : ℝ := (2 * ((M : ℝ) + 1))⁻¹
  have hδ_pos : 0 < δ := by positivity
  intro n
  induction n with
  | zero =>
    intro a b ha hab hbT hlen x₀
    have hab_eq : a = b := le_antisymm hab (by linarith)
    subst hab_eq
    refine ⟨fun _ ↦ x₀, rfl, fun t ht ↦ ?_⟩
    have hsub : (Set.Icc a a).Subsingleton := by
      intro x hx y hy
      exact le_antisymm (le_trans hx.2 hy.1) (le_trans hy.2 hx.1)
    rw [hasDerivWithinAt_iff_hasFDerivWithinAt]
    exact HasFDerivWithinAt.of_subsingleton hsub
  | succ n ih =>
    intro a b ha hab hbT hlen x₀
    by_cases hshort : b - a ≤ δ
    · exact linear_ode_step M hM hK ha hab hbT hshort x₀
    · have hgt : δ < b - a := lt_of_not_ge hshort
      let c : ℝ := b - δ
      have hac : a ≤ c := by linarith
      have hcb : c ≤ b := by linarith
      have hcT : c ≤ T := le_trans hcb hbT
      have hlen_left : c - a ≤ (n : ℝ) * δ := by
        have hlen' : b - a ≤ ((n : ℝ) + 1) * δ := by simpa [δ] using hlen
        dsimp [c]
        linarith
      have hlen_right : b - c ≤ δ := by dsimp [c]; linarith
      obtain ⟨α₁, hα₁b, hα₁⟩ := linear_ode_step M hM hK (le_trans ha hac) hcb hbT hlen_right x₀
      obtain ⟨α₂, hα₂c, hα₂⟩ := ih a c ha hac hcT hlen_left (α₁ c)
      let α : ℝ → H →L[ℂ] H := fun t ↦ if c ≤ t then α₁ t else α₂ t
      have hα_eq_right : ∀ t ∈ Set.Icc c b, α t = α₁ t := fun t ht ↦
        ite_eq_left_iff.mpr fun h ↦ absurd ht.1 h
      have hα_eq_left : ∀ t ∈ Set.Icc a c, α t = α₂ t := by
        intro t ht
        rcases eq_or_lt_of_le ht.2 with rfl | hlt
        · simp [α, hα₂c]
        · simp [α, not_le.mpr hlt]
      refine ⟨α, by rw [hα_eq_right b (right_mem_Icc.mpr hcb), hα₁b], fun t ht ↦ ?_⟩
      rcases lt_trichotomy t c with htc | rfl | hct
      · have hIio : Set.Iio c ∈ 𝓝 t := isOpen_Iio.mem_nhds htc
        have hmem_left : t ∈ Set.Icc a c := ⟨ht.1, htc.le⟩
        have h_deriv_left : HasDerivWithinAt α (K t ∘L α t) (Set.Icc a c) t := by
          have h0 := (hα₂ t hmem_left).congr_of_mem (fun s hs ↦ hα_eq_left s hs) hmem_left
          simpa [hα_eq_left t hmem_left] using h0
        have h_inter : Set.Icc a b ∩ Set.Iio c = Set.Icc a c ∩ Set.Iio c := by
          ext s
          simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_Iio]
          constructor
          · rintro ⟨⟨hs1, _⟩, hs3⟩
            exact ⟨⟨hs1, hs3.le⟩, hs3⟩
          · rintro ⟨⟨hs1, _⟩, hs3⟩
            exact ⟨⟨hs1, hs3.le.trans hcb⟩, hs3⟩
        rw [← hasDerivWithinAt_inter hIio, h_inter, hasDerivWithinAt_inter hIio]
        exact h_deriv_left
      · have h_deriv_left : HasDerivWithinAt α (K c ∘L α c) (Set.Icc a c) c := by
          have h0 := (hα₂ c (right_mem_Icc.mpr hac)).congr_of_mem
            (fun s hs ↦ hα_eq_left s hs) (right_mem_Icc.mpr hac)
          simpa [hα_eq_left c (right_mem_Icc.mpr hac)] using h0
        have h_deriv_right : HasDerivWithinAt α (K c ∘L α c) (Set.Icc c b) c := by
          have h0 := (hα₁ c (left_mem_Icc.mpr hcb)).congr_of_mem
            (fun s hs ↦ hα_eq_right s hs) (left_mem_Icc.mpr hcb)
          simpa [hα_eq_right c (left_mem_Icc.mpr hcb)] using h0
        rw [← Set.Icc_union_Icc_eq_Icc hac hcb]
        exact h_deriv_left.union h_deriv_right
      · have hIoi : Set.Ioi c ∈ 𝓝 t := isOpen_Ioi.mem_nhds hct
        have hmem_right : t ∈ Set.Icc c b := ⟨hct.le, ht.2⟩
        have h_deriv_right : HasDerivWithinAt α (K t ∘L α t) (Set.Icc c b) t := by
          have h0 := (hα₁ t hmem_right).congr_of_mem (fun s hs ↦ hα_eq_right s hs) hmem_right
          simpa [hα_eq_right t hmem_right] using h0
        have h_inter : Set.Icc a b ∩ Set.Ioi c = Set.Icc c b ∩ Set.Ioi c := by
          ext s
          simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_Ioi]
          constructor
          · rintro ⟨⟨_, hs2⟩, hs3⟩
            exact ⟨⟨hs3.le, hs2⟩, hs3⟩
          · rintro ⟨⟨_, hs2⟩, hs3⟩
            exact ⟨⟨hac.trans hs3.le, hs2⟩, hs3⟩
        rw [← hasDerivWithinAt_inter hIoi, h_inter, hasDerivWithinAt_inter hIoi]
        exact h_deriv_right

private lemma linear_ode_unique_forward {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    {K f g : ℝ → H →L[ℂ] H} {T : ℝ} (M : ℝ≥0)
    (hM : ∀ t ∈ Set.Icc 0 T, ‖K t‖ ≤ M)
    (hf_cont : ContinuousOn f (Set.Icc 0 T)) (hg_cont : ContinuousOn g (Set.Icc 0 T))
    (hf : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt f (K t ∘L f t) (Set.Icc 0 T) t)
    (hg : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt g (K t ∘L g t) (Set.Icc 0 T) t)
    (h0 : f 0 = g 0) : ∀ t ∈ Set.Icc 0 T, f t = g t := by
  let d : ℝ → H →L[ℂ] H := f - g
  have hd_cont : ContinuousOn d (Set.Icc 0 T) := hf_cont.sub hg_cont
  have hd_deriv : ∀ t ∈ Set.Ico 0 T, HasDerivWithinAt d (K t ∘L d t) (Set.Ici t) t := by
    intro t ht
    have hmem : Set.Icc 0 T ∈ 𝓝[Set.Ici t] t :=
      Filter.mem_of_superset (inter_mem_nhdsWithin (Set.Ici t) (Iio_mem_nhds ht.2))
        fun u hu ↦ ⟨ht.1.trans hu.1, hu.2.le⟩
    have hft := (hf t (Set.Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin hmem
    have hgt := (hg t (Set.Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin hmem
    exact (hft.sub hgt).congr_deriv (by simp [d, ContinuousLinearMap.comp_sub])
  have hbound : ∀ t ∈ Set.Ico 0 T, ‖K t ∘L d t‖ ≤ (M : ℝ) * ‖d t‖ + 0 := by
    intro t ht
    rw [add_zero]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_right (hM t (Set.Ico_subset_Icc_self ht)) (norm_nonneg _))
  have hgron := norm_le_gronwallBound_of_norm_deriv_right_le (δ := 0) hd_cont hd_deriv
    (by simp [d, h0]) hbound
  intro t ht
  have hle : ‖d t‖ ≤ 0 := by simpa [gronwallBound_ε0_δ0] using hgron t ht
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hle)

private lemma linear_ode_unique_backward {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    {K f g : ℝ → H →L[ℂ] H} {T : ℝ} (M : ℝ≥0)
    (hM : ∀ t ∈ Set.Icc 0 T, ‖K t‖ ≤ M)
    (hf_cont : ContinuousOn f (Set.Icc 0 T)) (hg_cont : ContinuousOn g (Set.Icc 0 T))
    (hf : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt f (K t ∘L f t) (Set.Icc 0 T) t)
    (hg : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt g (K t ∘L g t) (Set.Icc 0 T) t)
    (hT_eq : f T = g T) : ∀ t ∈ Set.Icc 0 T, f t = g t := by
  let d : ℝ → H →L[ℂ] H := fun s ↦ f (T - s) - g (T - s)
  have hmap : Set.MapsTo (fun s ↦ T - s) (Set.Icc 0 T) (Set.Icc 0 T) := by
    intro s hs
    exact ⟨sub_nonneg.mpr hs.2, sub_le_self T hs.1⟩
  have hd_cont : ContinuousOn d (Set.Icc 0 T) :=
    (hf_cont.comp (continuous_const.sub continuous_id).continuousOn hmap).sub
      (hg_cont.comp (continuous_const.sub continuous_id).continuousOn hmap)
  have hd_deriv : ∀ s ∈ Set.Ico 0 T,
      HasDerivWithinAt d (-(K (T - s) ∘L d s)) (Set.Ici s) s := by
    intro s hs
    have hTs : T - s ∈ Set.Ioc 0 T := ⟨sub_pos.mpr hs.2, sub_le_self T hs.1⟩
    have hmem : Set.Icc 0 T ∈ 𝓝[Set.Iic (T - s)] (T - s) :=
      Icc_mem_nhdsLE_of_mem hTs
    have hf_sub := (hf (T - s) (Set.Ioc_subset_Icc_self hTs)).mono_of_mem_nhdsWithin hmem
    have hg_sub := (hg (T - s) (Set.Ioc_subset_Icc_self hTs)).mono_of_mem_nhdsWithin hmem
    have hrev : HasDerivWithinAt (fun u ↦ T - u) (-1) (Set.Ici s) s :=
      (hasDerivWithinAt_id s (Set.Ici s)).const_sub T
    have hmaps : Set.MapsTo (fun u ↦ T - u) (Set.Ici s) (Set.Iic (T - s)) :=
      fun u hu ↦ sub_le_sub_left hu T
    have hf_comp := hf_sub.scomp s hrev hmaps
    have hg_comp := hg_sub.scomp s hrev hmaps
    have hsub := hf_comp.sub hg_comp
    refine hsub.congr_deriv ?_
    rw [neg_one_smul, neg_one_smul, ContinuousLinearMap.comp_sub]
    abel
  have hbound : ∀ s ∈ Set.Ico 0 T, ‖-(K (T - s) ∘L d s)‖ ≤ (M : ℝ) * ‖d s‖ + 0 := by
    intro s hs
    rw [norm_neg, add_zero]
    have hTs : T - s ∈ Set.Icc 0 T := ⟨sub_nonneg.mpr hs.2.le, sub_le_self T hs.1⟩
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_right (hM (T - s) hTs) (norm_nonneg _))
  have hgron := norm_le_gronwallBound_of_norm_deriv_right_le (δ := 0) hd_cont hd_deriv
    (by simp [d, hT_eq]) hbound
  intro t ht
  have hTs : T - t ∈ Set.Icc 0 T := ⟨sub_nonneg.mpr ht.2, sub_le_self T ht.1⟩
  have hle : ‖d (T - t)‖ ≤ 0 := by simpa [gronwallBound_ε0_δ0] using hgron (T - t) hTs
  have hzero : d (T - t) = 0 := norm_le_zero_iff.mp hle
  dsimp [d] at hzero
  rw [sub_sub_cancel] at hzero
  exact sub_eq_zero.mp hzero

/-- Global invertibility of the fundamental operator solution `U(T)` for a continuous linear
nonautonomous ODE `U'(t) = K(t) ∘L U(t)` with `U(0) = 1` on a Hilbert or Banach space. -/
theorem isUnit_of_hasDerivAt_linear {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    [CompleteSpace H] {K U : ℝ → H →L[ℂ] H} {T : ℝ}
    (hT : 0 ≤ T) (hK : ContinuousOn K (Set.Icc 0 T))
    (hU0 : U 0 = 1) (hU_deriv : ∀ t ∈ Set.Icc 0 T, HasDerivAt U (K t ∘L U t) t) :
    IsUnit (U T) := by
  have h_bdd : BddAbove ((fun t ↦ ‖K t‖₊) '' Set.Icc 0 T) :=
    (isCompact_Icc.image_of_continuousOn hK.nnNorm).bddAbove
  obtain ⟨M, hM⟩ : ∃ M : ℝ≥0, ∀ t ∈ Set.Icc 0 T, ‖K t‖ ≤ M := by
    by_cases hne : ((fun t ↦ ‖K t‖₊) '' Set.Icc 0 T).Nonempty
    · obtain ⟨M, hM_lub⟩ := h_bdd
      refine ⟨M, fun t ht ↦ ?_⟩
      exact_mod_cast hM_lub (Set.mem_image_of_mem _ ht)
    · exact ⟨0, fun t ht ↦ False.elim (hne ⟨‖K t‖₊, Set.mem_image_of_mem _ ht⟩)⟩
  let δ : ℝ := (2 * ((M : ℝ) + 1))⁻¹
  have hδ_pos : 0 < δ := by positivity
  obtain ⟨n, hn⟩ := exists_nat_gt (T / δ)
  have hlen : T - 0 ≤ (n : ℝ) * δ := by
    rw [sub_zero]
    exact (div_lt_iff₀ hδ_pos).mp hn |>.le
  obtain ⟨Y, hYT, hY_deriv⟩ := linear_ode_multi_step M hM hK n 0 T le_rfl hT le_rfl hlen 1
  have hY_cont : ContinuousOn Y (Set.Icc 0 T) := fun t ht ↦
    (hY_deriv t ht).continuousWithinAt
  have hU_cont : ContinuousOn U (Set.Icc 0 T) := fun t ht ↦
    (hU_deriv t ht).continuousAt.continuousWithinAt
  have hU_within : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt U (K t ∘L U t) (Set.Icc 0 T) t :=
    fun t ht ↦ (hU_deriv t ht).hasDerivWithinAt
  let f₁ : ℝ → H →L[ℂ] H := fun t ↦ U t ∘L Y 0
  have hf₁_cont : ContinuousOn f₁ (Set.Icc 0 T) := fun t ht ↦
    ((hasDerivWithinAt_clm_mul (hU_within t ht)
      (hasDerivWithinAt_const t (Set.Icc 0 T) (Y 0))).continuousWithinAt)
  have hf₁_deriv : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt f₁ (K t ∘L f₁ t) (Set.Icc 0 T) t := by
    intro t ht
    have h0 := hasDerivWithinAt_clm_mul (hU_within t ht)
      (hasDerivWithinAt_const t (Set.Icc 0 T) (Y 0))
    simpa [f₁, ContinuousLinearMap.comp_assoc] using h0
  have h_right_inv : U T ∘L Y 0 = 1 := by
    have h_eq := linear_ode_unique_forward M hM hf₁_cont hY_cont hf₁_deriv hY_deriv
      (by simp [f₁, hU0, ← ContinuousLinearMap.mul_def]) T (right_mem_Icc.mpr hT)
    simpa [f₁, hYT] using h_eq
  let f₂ : ℝ → H →L[ℂ] H := fun t ↦ Y t ∘L U T
  have hf₂_cont : ContinuousOn f₂ (Set.Icc 0 T) := fun t ht ↦
    ((hasDerivWithinAt_clm_mul (hY_deriv t ht)
      (hasDerivWithinAt_const t (Set.Icc 0 T) (U T))).continuousWithinAt)
  have hf₂_deriv : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt f₂ (K t ∘L f₂ t) (Set.Icc 0 T) t := by
    intro t ht
    have h0 := hasDerivWithinAt_clm_mul (hY_deriv t ht)
      (hasDerivWithinAt_const t (Set.Icc 0 T) (U T))
    simpa [f₂, ContinuousLinearMap.comp_assoc] using h0
  have h_left_inv : Y 0 ∘L U T = 1 := by
    have h_eq := linear_ode_unique_backward M hM hf₂_cont hU_cont hf₂_deriv hU_within
      (by simp [f₂, hYT, ← ContinuousLinearMap.mul_def]) 0 (left_mem_Icc.mpr hT)
    simpa [f₂, hU0, ← ContinuousLinearMap.mul_def] using h_eq
  exact ⟨⟨U T, Y 0, h_right_inv, h_left_inv⟩, rfl⟩

/-- On a finite-dimensional complex Hilbert space, any operator `U` satisfying `U† ∘L J ∘L U = J`
with `J ∘L J = -1` is invertible. -/
theorem isUnit_of_adjoint_comp_J_comp_eq_J {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [FiniteDimensional ℂ H]
    {J U : H →L[ℂ] H} (hJ_sq : J ∘L J = -1) (hW : U† ∘L J ∘L U = J) : IsUnit U := by
  have hker : LinearMap.ker (U : H →ₗ[ℂ] H) = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro x hx
    have hUx : U x = 0 := LinearMap.mem_ker.mp hx
    have hJx : J x = 0 := by
      have hW_x := DFunLike.congr_fun hW x
      simpa [hUx] using hW_x.symm
    have hneg_x : -x = 0 := by
      have hsq_x := DFunLike.congr_fun hJ_sq x
      simpa [hJx] using hsq_x.symm
    exact neg_eq_zero.mp hneg_x
  rw [ContinuousLinearMap.isUnit_iff_isUnit_toLinearMap]
  exact (LinearMap.isUnit_iff_ker_eq_bot (U : H →ₗ[ℂ] H)).mpr hker

/-- Lyapunov-Poincaré spectral symmetry for the evolution operator `U(T)` of a continuous linear
Hamiltonian ODE `U'(t) = J ∘L A(t) ∘L U(t)` with `A(t)` self-adjoint. -/
theorem lyapunovPoincare_of_hasDerivAt {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {J : H →L[ℂ] H} {A U : ℝ → H →L[ℂ] H} {T : ℝ}
    (hT : 0 ≤ T) (hJ_skew : J† = -J) (hJ_sq : J ∘L J = -1)
    (hA_cont : ContinuousOn A (Set.Icc 0 T))
    (hA_sa : ∀ t ∈ Set.Icc 0 T, IsSelfAdjoint (A t))
    (hU0 : U 0 = 1) (hU_deriv : ∀ t ∈ Set.Icc 0 T, HasDerivAt U (J ∘L A t ∘L U t) t) :
    spectrum ℂ (U T) = unitCircleInversion '' spectrum ℂ (U T) := by
  have hW : (U T)† ∘L J ∘L U T = J :=
    adjoint_comp_J_comp_eq_J hT hJ_skew hJ_sq hA_sa hU0 hU_deriv T (right_mem_Icc.mpr hT)
  have hK_cont : ContinuousOn (fun t ↦ J ∘L A t) (Set.Icc 0 T) :=
    (ContinuousLinearMap.compL ℂ H H H J).continuous.comp_continuousOn hA_cont
  have hU_deriv' : ∀ t ∈ Set.Icc 0 T, HasDerivAt U ((J ∘L A t) ∘L U t) t := by
    intro t ht
    simpa [ContinuousLinearMap.comp_assoc] using hU_deriv t ht
  have hU_unit : IsUnit (U T) := isUnit_of_hasDerivAt_linear hT hK_cont hU0 hU_deriv'
  have hJ_unit : IsUnit J := isUnit_of_comp_self_eq_neg_one J hJ_sq
  exact lyapunovPoincare_spectrum_eq hJ_unit hU_unit hW

/-- Finite-dimensional Lyapunov-Poincaré spectral symmetry for `U'(t) = J ∘L A(t) ∘L U(t)`
without requiring continuity of `A`. -/
theorem lyapunovPoincare_of_hasDerivAt_finiteDimensional {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [FiniteDimensional ℂ H]
    {J : H →L[ℂ] H} {A U : ℝ → H →L[ℂ] H} {T : ℝ}
    (hT : 0 ≤ T) (hJ_skew : J† = -J) (hJ_sq : J ∘L J = -1)
    (hA_sa : ∀ t ∈ Set.Icc 0 T, IsSelfAdjoint (A t))
    (hU0 : U 0 = 1) (hU_deriv : ∀ t ∈ Set.Icc 0 T, HasDerivAt U (J ∘L A t ∘L U t) t) :
    spectrum ℂ (U T) = unitCircleInversion '' spectrum ℂ (U T) := by
  have hW : (U T)† ∘L J ∘L U T = J :=
    adjoint_comp_J_comp_eq_J hT hJ_skew hJ_sq hA_sa hU0 hU_deriv T (right_mem_Icc.mpr hT)
  have hU_unit : IsUnit (U T) := isUnit_of_adjoint_comp_J_comp_eq_J hJ_sq hW
  have hJ_unit : IsUnit J := isUnit_of_comp_self_eq_neg_one J hJ_sq
  exact lyapunovPoincare_spectrum_eq hJ_unit hU_unit hW

end ODEEvolution

/-! ### Matrix and symplectic group specializations -/

section MatrixSymplectic

open scoped Matrix

private def matrixComplexCLMEquiv (ι : Type*) [Fintype ι] [DecidableEq ι] :
    Matrix ι ι ℂ ≃ₐ[ℂ] (EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι) :=
  (Matrix.toLpLinAlgEquiv 2 (n := ι) (R := ℂ)).trans
    (Module.End.toContinuousLinearMap (EuclideanSpace ℂ ι))

private lemma matrixComplexCLMEquiv_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℂ) :
    matrixComplexCLMEquiv ι (A * B) =
      matrixComplexCLMEquiv ι A ∘L matrixComplexCLMEquiv ι B := by
  rw [map_mul, ContinuousLinearMap.mul_def]

private lemma matrixComplexCLMEquiv_one {ι : Type*} [Fintype ι] [DecidableEq ι] :
    matrixComplexCLMEquiv ι 1 = 1 := map_one _

private lemma matrixComplexCLMEquiv_neg {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) :
    matrixComplexCLMEquiv ι (-A) = -matrixComplexCLMEquiv ι A := map_neg _ A

private lemma matrixComplexCLMEquiv_adjoint {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) :
    (matrixComplexCLMEquiv ι A)† = matrixComplexCLMEquiv ι Aᴴ := by
  apply ContinuousLinearMap.coe_injective
  have h1 : ((matrixComplexCLMEquiv ι A)† : EuclideanSpace ℂ ι →ₗ[ℂ] EuclideanSpace ℂ ι) =
      LinearMap.adjoint ((matrixComplexCLMEquiv ι A : EuclideanSpace ℂ ι →ₗ[ℂ] EuclideanSpace ℂ ι))
        :=
    (ContinuousLinearMap.adjoint_toLinearMap (matrixComplexCLMEquiv ι A)).symm
  have h2 : (matrixComplexCLMEquiv ι A : EuclideanSpace ℂ ι →ₗ[ℂ] EuclideanSpace ℂ ι) =
      A.toEuclideanLin := rfl
  have h3 : (matrixComplexCLMEquiv ι Aᴴ : EuclideanSpace ℂ ι →ₗ[ℂ] EuclideanSpace ℂ ι) =
      Aᴴ.toEuclideanLin := rfl
  rw [h1, h2, h3, Matrix.toEuclideanLin_conjTranspose_eq_adjoint]

private lemma map_ofReal_conjTranspose {ι : Type*} (A : Matrix ι ι ℝ) :
    (A.map Complex.ofReal)ᴴ = Aᵀ.map Complex.ofReal := by
  ext i j
  simp [Matrix.conjTranspose_apply, Matrix.transpose_apply]

private lemma matrixComplexCLMEquiv_realAdjoint {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) :
    (matrixComplexCLMEquiv ι (A.map Complex.ofReal))† =
      matrixComplexCLMEquiv ι (Aᵀ.map Complex.ofReal) := by
  rw [matrixComplexCLMEquiv_adjoint, map_ofReal_conjTranspose]

private lemma spectrum_matrix_eq_clm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) :
    spectrum ℂ A = spectrum ℂ (matrixComplexCLMEquiv ι A) :=
  (AlgEquiv.spectrum_eq (matrixComplexCLMEquiv ι) A).symm

private lemma exists_mulVec_eq_smul_iff_mem_spectrum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (μ : ℂ) :
    (∃ v ≠ 0, A.mulVec v = μ • v) ↔ μ ∈ spectrum ℂ A := by
  let T : Module.End ℂ (ι → ℂ) := Matrix.toLinAlgEquiv' A
  have hspec : spectrum ℂ T = spectrum ℂ A :=
    AlgEquiv.spectrum_eq Matrix.toLinAlgEquiv' A
  have heig : T.HasEigenvalue μ ↔ μ ∈ spectrum ℂ T :=
    Module.End.hasEigenvalue_iff_mem_spectrum
  rw [← hspec, ← heig]
  constructor
  · rintro ⟨v, hv0, hv⟩
    exact Module.End.hasEigenvalue_of_hasEigenvector
      (Module.End.hasEigenvector_iff.mpr ⟨Module.End.mem_eigenspace_iff.mpr (by simpa [T] using hv),
        hv0⟩)
  · intro hμ
    obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
    rw [Module.End.hasEigenvector_iff, Module.End.mem_eigenspace_iff] at hv
    exact ⟨v, hv.2, by simpa [T] using hv.1⟩

/-- Spectral and eigenvalue symmetry under `unitCircleInversion` for real symplectic matrices. -/
theorem symplectic_spectrum_eq {l : Type*} [Fintype l] [DecidableEq l]
    {U : Matrix (l ⊕ l) (l ⊕ l) ℝ} (hU : U ∈ Matrix.symplecticGroup l ℝ) :
    spectrum ℂ (U.map Complex.ofReal) =
        unitCircleInversion '' spectrum ℂ (U.map Complex.ofReal) ∧
      ∀ μ : ℂ, (∃ v ≠ 0, (U.map Complex.ofReal).mulVec v = μ • v) ↔
        (∃ w ≠ 0, (U.map Complex.ofReal).mulVec w = unitCircleInversion μ • w) := by
  have hU_rel : Uᵀ * Matrix.J l ℝ * U = Matrix.J l ℝ :=
    (_root_.SymplecticGroup.mem_iff').mp hU
  have hUℂ_rel : (U.map Complex.ofReal)ᴴ * Matrix.J l ℂ * (U.map Complex.ofReal) =
      Matrix.J l ℂ := by
    have hmap := congrArg (Matrix.map · (Complex.ofRealHom : ℝ →+* ℂ)) hU_rel
    simp only [Matrix.map_mul, Matrix.map_J] at hmap
    rw [map_ofReal_conjTranspose]
    exact hmap
  let J_op := matrixComplexCLMEquiv (l ⊕ l) (Matrix.J l ℂ)
  let U_op := matrixComplexCLMEquiv (l ⊕ l) (U.map Complex.ofReal)
  have hW : U_op† ∘L J_op ∘L U_op = J_op := by
    rw [matrixComplexCLMEquiv_adjoint, ← matrixComplexCLMEquiv_mul, ← matrixComplexCLMEquiv_mul,
      ← Matrix.mul_assoc, hUℂ_rel]
  have hJ_sq : J_op ∘L J_op = -1 := by
    rw [← matrixComplexCLMEquiv_mul, Matrix.J_squared, matrixComplexCLMEquiv_neg,
      matrixComplexCLMEquiv_one]
  have hJ_unit : IsUnit J_op := isUnit_of_comp_self_eq_neg_one J_op hJ_sq
  have hU_unit : IsUnit U_op := isUnit_of_adjoint_comp_J_comp_eq_J hJ_sq hW
  have hspec_eq : spectrum ℂ (U.map Complex.ofReal) = spectrum ℂ U_op :=
    spectrum_matrix_eq_clm (U.map Complex.ofReal)
  refine ⟨?_, fun μ ↦ ?_⟩
  · rw [hspec_eq]
    exact lyapunovPoincare_spectrum_eq hJ_unit hU_unit hW
  · rw [exists_mulVec_eq_smul_iff_mem_spectrum, exists_mulVec_eq_smul_iff_mem_spectrum, hspec_eq]
    exact mem_spectrum_unitCircleInversion_iff hJ_unit hU_unit hW μ

/-- Lyapunov-Poincaré symmetry, symplecticity, and invertibility for real matrix Hamiltonian
ODEs `U'(t) = J * A(t) * U(t)` with `Jᵀ = -J`, `J² = -1`, and `A(t)ᵀ = A(t)`. -/
theorem lyapunovPoincare_realMatrix_of_hasDerivAt {ι : Type*} [Fintype ι] [DecidableEq ι]
    {J : Matrix ι ι ℝ} {A U : ℝ → Matrix ι ι ℝ} {T : ℝ}
    (hT : 0 ≤ T) (hJ_skew : Jᵀ = -J) (hJ_sq : J * J = -1)
    (hA_symm : ∀ t ∈ Set.Icc 0 T, (A t)ᵀ = A t)
    (hU0 : U 0 = 1) (hU_deriv : ∀ t ∈ Set.Icc 0 T, HasDerivAt U (J * A t * U t) t) :
    (U T)ᵀ * J * U T = J ∧ IsUnit (U T) ∧
      spectrum ℂ ((U T).map Complex.ofReal) =
        unitCircleInversion '' spectrum ℂ ((U T).map Complex.ofReal) ∧
      ∀ μ : ℂ, (∃ v ≠ 0, ((U T).map Complex.ofReal).mulVec v = μ • v) ↔
        (∃ w ≠ 0, ((U T).map Complex.ofReal).mulVec w = unitCircleInversion μ • w) := by
  let Φₗ : Matrix ι ι ℝ →ₗ[ℝ] (EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι) :=
    { toFun := fun M ↦ matrixComplexCLMEquiv ι (M.map Complex.ofReal)
      map_add' := fun M N ↦ by
        simp [Matrix.map_add, map_add]
      map_smul' := fun r M ↦ by
        have hsmul : (r • M).map Complex.ofReal = (r : ℂ) • M.map Complex.ofReal := by
          ext i j; simp
        rw [hsmul, map_smul]
        rfl }
  have hΦ_mul : ∀ M N : Matrix ι ι ℝ, Φₗ (M * N) = Φₗ M ∘L Φₗ N := fun M N ↦ by
    change matrixComplexCLMEquiv ι ((M * N).map Complex.ofReal) =
      matrixComplexCLMEquiv ι (M.map Complex.ofReal) ∘L
        matrixComplexCLMEquiv ι (N.map Complex.ofReal)
    rw [← matrixComplexCLMEquiv_mul]
    congr 1
    ext i j
    simp [Matrix.mul_apply]
  have hΦ_one : Φₗ 1 = 1 := by
    change matrixComplexCLMEquiv ι ((1 : Matrix ι ι ℝ).map Complex.ofReal) = 1
    have h1 : (1 : Matrix ι ι ℝ).map Complex.ofReal = 1 := by
      ext i j
      simp [Matrix.one_apply, apply_ite Complex.ofReal]
    rw [h1, matrixComplexCLMEquiv_one]
  have hΦ_adj : ∀ M : Matrix ι ι ℝ, (Φₗ M)† = Φₗ (Mᵀ) := fun M ↦
    matrixComplexCLMEquiv_realAdjoint M
  let J_op := Φₗ J
  let A_op : ℝ → EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι := fun t ↦ Φₗ (A t)
  let U_op : ℝ → EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι := fun t ↦ Φₗ (U t)
  have hJ_op_skew : J_op† = -J_op := by
    dsimp [J_op]
    rw [hΦ_adj, hJ_skew, map_neg]
  have hJ_op_sq : J_op ∘L J_op = -1 := by
    dsimp [J_op]
    rw [← hΦ_mul, hJ_sq, map_neg, hΦ_one]
  have hA_op_sa : ∀ t ∈ Set.Icc 0 T, IsSelfAdjoint (A_op t) := by
    intro t ht
    rw [ContinuousLinearMap.isSelfAdjoint_iff']
    dsimp [A_op]
    rw [hΦ_adj, hA_symm t ht]
  have hU_op_0 : U_op 0 = 1 := by
    dsimp [U_op]
    rw [hU0, hΦ_one]
  let E_basis : ι → ι → (EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι) := fun i j ↦
    Φₗ (Matrix.of fun a b ↦ if a = i ∧ b = j then (1 : ℝ) else 0)
  have hΦ_decomp : ∀ M : Matrix ι ι ℝ, Φₗ M = ∑ i, ∑ j, M i j • E_basis i j := by
    intro M
    have hM_eq : M = ∑ i, ∑ j, M i j •
        Matrix.of (fun a b ↦ if a = i ∧ b = j then (1 : ℝ) else 0) := by
      ext a b
      simp [Matrix.sum_apply, ite_and]
    conv_lhs => rw [hM_eq]
    simp only [map_sum, map_smul, E_basis]
  have hU_op_deriv : ∀ t ∈ Set.Icc 0 T, HasDerivAt U_op (J_op ∘L A_op t ∘L U_op t) t := by
    intro t ht
    have hU_entry : ∀ i j, HasDerivAt (fun s ↦ U s i j) ((J * A t * U t) i j) t := by
      have h1 : ∀ i, HasDerivAt (fun s ↦ U s i) ((J * A t * U t) i) t :=
        hasDerivAt_pi.mp (hU_deriv t ht)
      intro i j
      exact hasDerivAt_pi.mp (h1 i) j
    have h_sum : HasDerivAt (fun s ↦ ∑ i, ∑ j, U s i j • E_basis i j)
        (∑ i, ∑ j, (J * A t * U t) i j • E_basis i j) t :=
      HasDerivAt.fun_sum fun i _ ↦
        HasDerivAt.fun_sum fun j _ ↦ (hU_entry i j).smul_const (E_basis i j)
    have h_fn : (fun s ↦ ∑ i, ∑ j, U s i j • E_basis i j) = U_op := by
      funext s
      exact (hΦ_decomp (U s)).symm
    have h_der : ∑ i, ∑ j, (J * A t * U t) i j • E_basis i j = J_op ∘L A_op t ∘L U_op t := by
      rw [← hΦ_decomp (J * A t * U t)]
      dsimp [J_op, A_op, U_op]
      rw [hΦ_mul, hΦ_mul, ContinuousLinearMap.comp_assoc]
    rw [h_fn, h_der] at h_sum
    exact h_sum
  have hW : (U_op T)† ∘L J_op ∘L U_op T = J_op :=
    adjoint_comp_J_comp_eq_J hT hJ_op_skew hJ_op_sq hA_op_sa hU_op_0 hU_op_deriv T
      (right_mem_Icc.mpr hT)
  have hΦ_inj : Function.Injective Φₗ := by
    intro M N hMN
    have h1 : M.map Complex.ofReal = N.map Complex.ofReal :=
      (matrixComplexCLMEquiv ι).injective hMN
    ext i j
    exact Complex.ofReal_injective (congrFun (congrFun h1 i) j)
  have hW_mat : (U T)ᵀ * J * U T = J := by
    apply hΦ_inj
    dsimp only [U_op, J_op] at hW
    rw [hΦ_adj, ← hΦ_mul, ← hΦ_mul, ← Matrix.mul_assoc] at hW
    exact hW
  have hU_mat_unit : IsUnit (U T) := by
    have hleft : (-J * (U T)ᵀ * J) * U T = 1 := by
      calc
        (-J * (U T)ᵀ * J) * U T = -J * ((U T)ᵀ * J * U T) := by
          simp only [Matrix.mul_assoc]
        _ = -J * J := by rw [hW_mat]
        _ = -(J * J) := by rw [Matrix.neg_mul]
        _ = 1 := by rw [hJ_sq, neg_neg]
    exact (Matrix.isUnit_iff_isUnit_det (U T)).mpr (Matrix.isUnit_det_of_left_inverse hleft)
  have hJ_op_unit : IsUnit J_op := isUnit_of_comp_self_eq_neg_one J_op hJ_op_sq
  have hU_op_unit : IsUnit (U_op T) := isUnit_of_adjoint_comp_J_comp_eq_J hJ_op_sq hW
  have hspec_eq : spectrum ℂ ((U T).map Complex.ofReal) = spectrum ℂ (U_op T) :=
    spectrum_matrix_eq_clm ((U T).map Complex.ofReal)
  refine ⟨hW_mat, hU_mat_unit, ?_, fun μ ↦ ?_⟩
  · rw [hspec_eq]
    exact lyapunovPoincare_spectrum_eq hJ_op_unit hU_op_unit hW
  · rw [exists_mulVec_eq_smul_iff_mem_spectrum, exists_mulVec_eq_smul_iff_mem_spectrum, hspec_eq]
    exact mem_spectrum_unitCircleInversion_iff hJ_op_unit hU_op_unit hW μ

end MatrixSymplectic

/-! ### Reciprocal degree-6 to degree-3 polynomial reduction -/

section ReciprocalPolynomial

/-- Reciprocal (palindromic) degree-6 polynomial
`c₀ X⁶ + c₁ X⁵ + c₂ X⁴ + c₃ X³ + c₂ X² + c₁ X + c₀`. -/
def reciprocalDeg6Poly {R : Type*} [CommRing R] (c₀ c₁ c₂ c₃ : R) : Polynomial R :=
  Polynomial.C c₀ * Polynomial.X ^ 6 + Polynomial.C c₁ * Polynomial.X ^ 5 +
    Polynomial.C c₂ * Polynomial.X ^ 4 + Polynomial.C c₃ * Polynomial.X ^ 3 +
    Polynomial.C c₂ * Polynomial.X ^ 2 + Polynomial.C c₁ * Polynomial.X + Polynomial.C c₀

/-- Definition of `reciprocalDeg6Poly` as a function. -/
theorem reciprocalDeg6Poly_def {R : Type*} [CommRing R] :
    (reciprocalDeg6Poly : R → R → R → R → Polynomial R) =
      fun c₀ c₁ c₂ c₃ ↦
        Polynomial.C c₀ * Polynomial.X ^ 6 + Polynomial.C c₁ * Polynomial.X ^ 5 +
          Polynomial.C c₂ * Polynomial.X ^ 4 + Polynomial.C c₃ * Polynomial.X ^ 3 +
          Polynomial.C c₂ * Polynomial.X ^ 2 + Polynomial.C c₁ * Polynomial.X +
          Polynomial.C c₀ := by
  funext c₀ c₁ c₂ c₃
  unfold reciprocalDeg6Poly
  rfl

/-- Evaluation of `reciprocalDeg6Poly` in terms of its coefficients. -/
@[simp]
theorem reciprocalDeg6Poly_apply {R : Type*} [CommRing R] (c₀ c₁ c₂ c₃ : R) :
    reciprocalDeg6Poly c₀ c₁ c₂ c₃ =
      Polynomial.C c₀ * Polynomial.X ^ 6 + Polynomial.C c₁ * Polynomial.X ^ 5 +
        Polynomial.C c₂ * Polynomial.X ^ 4 + Polynomial.C c₃ * Polynomial.X ^ 3 +
        Polynomial.C c₂ * Polynomial.X ^ 2 + Polynomial.C c₁ * Polynomial.X + Polynomial.C c₀ := by
  unfold reciprocalDeg6Poly
  rfl

/-- Reduced degree-3 polynomial `c₀ X³ + c₁ X² + (c₂ - 3 c₀) X + (c₃ - 2 c₁)` corresponding to
the substitution `ξ = μ + μ⁻¹`. -/
def reciprocalDeg3ReducedPoly {R : Type*} [CommRing R] (c₀ c₁ c₂ c₃ : R) : Polynomial R :=
  Polynomial.C c₀ * Polynomial.X ^ 3 + Polynomial.C c₁ * Polynomial.X ^ 2 +
    Polynomial.C (c₂ - 3 * c₀) * Polynomial.X + Polynomial.C (c₃ - 2 * c₁)

/-- Definition of `reciprocalDeg3ReducedPoly` as a function. -/
theorem reciprocalDeg3ReducedPoly_def {R : Type*} [CommRing R] :
    (reciprocalDeg3ReducedPoly : R → R → R → R → Polynomial R) =
      fun c₀ c₁ c₂ c₃ ↦
        Polynomial.C c₀ * Polynomial.X ^ 3 + Polynomial.C c₁ * Polynomial.X ^ 2 +
          Polynomial.C (c₂ - 3 * c₀) * Polynomial.X + Polynomial.C (c₃ - 2 * c₁) := by
  funext c₀ c₁ c₂ c₃
  unfold reciprocalDeg3ReducedPoly
  rfl

/-- Evaluation of `reciprocalDeg3ReducedPoly` in terms of its coefficients. -/
@[simp]
theorem reciprocalDeg3ReducedPoly_apply {R : Type*} [CommRing R] (c₀ c₁ c₂ c₃ : R) :
    reciprocalDeg3ReducedPoly c₀ c₁ c₂ c₃ =
      Polynomial.C c₀ * Polynomial.X ^ 3 + Polynomial.C c₁ * Polynomial.X ^ 2 +
        Polynomial.C (c₂ - 3 * c₀) * Polynomial.X + Polynomial.C (c₃ - 2 * c₁) := by
  unfold reciprocalDeg3ReducedPoly
  rfl

/-- Factorization identity relating the palindromic degree-6 polynomial at `μ ≠ 0` to the reduced
cubic polynomial at `μ + μ⁻¹`. -/
theorem reciprocalDeg6Poly_eval_eq_mul_cubed {K : Type*} [Field K]
    (c₀ c₁ c₂ c₃ : K) {μ : K} (hμ : μ ≠ 0) :
    (reciprocalDeg6Poly c₀ c₁ c₂ c₃).eval μ =
      μ ^ 3 * (reciprocalDeg3ReducedPoly c₀ c₁ c₂ c₃).eval (μ + μ⁻¹) := by
  simp only [reciprocalDeg6Poly_apply, reciprocalDeg3ReducedPoly_apply,
    Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_X]
  field_simp
  ring

/-- Root equivalence between the palindromic degree-6 polynomial at `μ ≠ 0` and the reduced
cubic polynomial at `μ + μ⁻¹`. -/
theorem reciprocalDeg6Poly_eval_eq_zero_iff {K : Type*} [Field K]
    (c₀ c₁ c₂ c₃ : K) {μ : K} (hμ : μ ≠ 0) :
    (reciprocalDeg6Poly c₀ c₁ c₂ c₃).eval μ = 0 ↔
      (reciprocalDeg3ReducedPoly c₀ c₁ c₂ c₃).eval (μ + μ⁻¹) = 0 := by
  rw [reciprocalDeg6Poly_eval_eq_mul_cubed c₀ c₁ c₂ c₃ hμ, mul_eq_zero,
    pow_eq_zero_iff (by norm_num : 3 ≠ 0), or_iff_right hμ]

/-- Reciprocal root symmetry for `reciprocalDeg6Poly`: `μ ≠ 0` is a root iff `μ⁻¹` is a root. -/
theorem reciprocalDeg6Poly_eval_inv_iff {K : Type*} [Field K]
    (c₀ c₁ c₂ c₃ : K) {μ : K} (hμ : μ ≠ 0) :
    (reciprocalDeg6Poly c₀ c₁ c₂ c₃).eval μ = 0 ↔
      (reciprocalDeg6Poly c₀ c₁ c₂ c₃).eval μ⁻¹ = 0 := by
  rw [reciprocalDeg6Poly_eval_eq_zero_iff c₀ c₁ c₂ c₃ hμ,
    reciprocalDeg6Poly_eval_eq_zero_iff c₀ c₁ c₂ c₃ (inv_ne_zero hμ), inv_inv, add_comm]

end ReciprocalPolynomial

end

end

end Dynamics
