module

public import Mathlib.Analysis.Fourier.LpSpace
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import TauCeti.Analysis.Fourier.LpSpace

public import PaperLib.Analysis.Microlocal.PhaseSpaceMetric
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.Analysis.Fourier.ChangeOfVariables
import TauCeti.Analysis.Fourier.Decay
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.Lp.Dilation

/-!
# Rescaled FBI Transform and Coherent-State Inversion

This module develops the scale-dependent modified Fourier–Bros–Iagolnitzer (FBI) transform $T_R$
at spatial scale $R > 0$ on an arbitrary finite-dimensional real inner product space $E$:

* `Microlocal.fbiNormConst`: the exact $L^2$-unitary normalization constant
  $C_R = R^{-d/4} 2^{-d/2} \pi^{-3d/4}$ for dimension $d = \mathrm{finrank}_{\mathbb{R}} E$.
* `Microlocal.coherentState`: the Gaussian coherent state
  $\phi_{x,\xi}(y) = \exp(-i\langle \xi, x - y\rangle - \|x - y\|^2 / (2R))$.
* `Microlocal.rescaledFBITransform`: the rescaled FBI transform
  $T_R f(x, \xi) = C_R \int_E \overline{\phi_{x,\xi}(y)}\, f(y)\, dy$.
* `Microlocal.rescaledFBIAdjoint`: the formal adjoint transform
  $T_R^* F(y) = C_R \int_{E \times E} \phi_{x,\xi}(y)\, F(x, \xi)\, dx\, d\xi$.
* `Microlocal.eLpNorm_rescaledFBITransform_eq`, `Microlocal.rescaledFBILp`,
  `Microlocal.adjoint_comp_rescaledFBILp`, `Microlocal.rescaledFBIAdjoint_rescaledFBITransform`:
  $L^2(E) \to L^2(E \times E)$ isometry, $T_R^* T_R = \mathrm{Id}_{L^2(E)}$, pointwise Fourier
  inversion, and the explicit Bargmann coherent-state overlap kernel linked to
  `Microlocal.phaseSpaceDist`.

## Main declarations

* `Microlocal.fbiNormConst`: unitary scaling factor $R^{-d/4} 2^{-d/2} \pi^{-3d/4}$.
* `Microlocal.coherentState`: normalized-amplitude phase-space Gaussian $\phi_{x,\xi}$.
* `Microlocal.rescaledFBITransform`: integral operator $T_R$.
* `Microlocal.rescaledFBIAdjoint`: adjoint integral operator $T_R^*$.
* `Microlocal.rescaledFBILp`: linear isometry $T_R : L^2(E) \to_{\mathrm{li}} L^2(E \times E)$.
-/

public section

noncomputable section

open MeasureTheory Complex Real
open scoped ENNReal FourierTransform RealInnerProductSpace InnerProductSpace ComplexConjugate

namespace Microlocal

/-! ### Normalization constant -/

/-- Exact $L^2$-unitary normalization constant
`C_R = R^{-d/4} * 2^{-d/2} * π^{-3d/4}` for the rescaled FBI transform on a `d`-dimensional
Euclidean inner product space. -/
def fbiNormConst (d : ℕ) (R : ℝ) : ℝ :=
  R ^ (-(d : ℝ) / 4) * (2 : ℝ) ^ (-(d : ℝ) / 2) * Real.pi ^ (-3 * (d : ℝ) / 4)

/-- Definitional equality for `fbiNormConst`. -/
theorem fbiNormConst_def (d : ℕ) (R : ℝ) :
    fbiNormConst d R =
      R ^ (-(d : ℝ) / 4) * (2 : ℝ) ^ (-(d : ℝ) / 2) * Real.pi ^ (-3 * (d : ℝ) / 4) := by
  rfl

/-- Pointwise evaluation of `fbiNormConst`. -/
theorem fbiNormConst_apply (d : ℕ) (R : ℝ) :
    fbiNormConst d R =
      R ^ (-(d : ℝ) / 4) * (2 : ℝ) ^ (-(d : ℝ) / 2) * Real.pi ^ (-3 * (d : ℝ) / 4) := by
  rfl

/-- For `R > 0`, the normalization constant `fbiNormConst d R` is strictly positive. -/
theorem fbiNormConst_pos (d : ℕ) {R : ℝ} (hR : 0 < R) : 0 < fbiNormConst d R := by
  rw [fbiNormConst_apply]
  positivity

/-- For `0 ≤ R`, the normalization constant `fbiNormConst d R` is nonnegative. -/
theorem fbiNormConst_nonneg (d : ℕ) {R : ℝ} (hR : 0 ≤ R) : 0 ≤ fbiNormConst d R := by
  rw [fbiNormConst_apply]
  positivity

/-- Square of the unitary FBI normalization constant for `R > 0`. -/
theorem fbiNormConst_sq (d : ℕ) {R : ℝ} (hR : 0 < R) :
    fbiNormConst d R ^ 2 =
      R ^ (-(d : ℝ) / 2) * (2 : ℝ) ^ (-(d : ℝ)) * Real.pi ^ (-3 * (d : ℝ) / 2) := by
  rw [fbiNormConst_apply, mul_pow, mul_pow]
  have h1 : (R ^ (-(d : ℝ) / 4)) ^ 2 = R ^ (-(d : ℝ) / 2) := by
    rw [← Real.rpow_natCast (R ^ (-(d : ℝ) / 4)) 2, ← Real.rpow_mul hR.le]
    congr 1; ring
  have h2 : ((2 : ℝ) ^ (-(d : ℝ) / 2)) ^ 2 = (2 : ℝ) ^ (-(d : ℝ)) := by
    rw [← Real.rpow_natCast ((2 : ℝ) ^ (-(d : ℝ) / 2)) 2, ← Real.rpow_mul zero_le_two]
    congr 1; ring
  have h3 : (Real.pi ^ (-3 * (d : ℝ) / 4)) ^ 2 = Real.pi ^ (-3 * (d : ℝ) / 2) := by
    rw [← Real.rpow_natCast (Real.pi ^ (-3 * (d : ℝ) / 4)) 2, ← Real.rpow_mul Real.pi_pos.le]
    congr 1; ring
  rw [h1, h2, h3]

/-- Exact Plancherel–Gaussian cancellation identity:
`C_R^2 * (2π)^d * (π R)^{d/2} = 1` whenever `R > 0`. -/
theorem fbiNormConst_sq_mul_plancherel (d : ℕ) {R : ℝ} (hR : 0 < R) :
    fbiNormConst d R ^ 2 * (2 * Real.pi) ^ d * (Real.pi * R) ^ ((d : ℝ) / 2) = 1 := by
  rw [fbiNormConst_sq d hR, mul_pow, Real.mul_rpow Real.pi_pos.le hR.le]
  rw [← Real.rpow_natCast 2 d, ← Real.rpow_natCast Real.pi d]
  have hR_mul : R ^ (-(d : ℝ) / 2) * R ^ ((d : ℝ) / 2) = 1 := by
    rw [← Real.rpow_add hR]
    have hexp : -(d : ℝ) / 2 + (d : ℝ) / 2 = 0 := by ring
    rw [hexp, Real.rpow_zero]
  have h2_mul : (2 : ℝ) ^ (-(d : ℝ)) * (2 : ℝ) ^ (d : ℝ) = 1 := by
    rw [← Real.rpow_add zero_lt_two, neg_add_cancel, Real.rpow_zero]
  have hpi_mul :
      Real.pi ^ (-3 * (d : ℝ) / 2) * Real.pi ^ (d : ℝ) * Real.pi ^ ((d : ℝ) / 2) = 1 := by
    rw [← Real.rpow_add Real.pi_pos, ← Real.rpow_add Real.pi_pos]
    have hexp : -3 * (d : ℝ) / 2 + (d : ℝ) + (d : ℝ) / 2 = 0 := by ring
    rw [hexp, Real.rpow_zero]
  calc
    R ^ (-(d : ℝ) / 2) * (2 : ℝ) ^ (-(d : ℝ)) * Real.pi ^ (-3 * (d : ℝ) / 2) *
        ((2 : ℝ) ^ (d : ℝ) * Real.pi ^ (d : ℝ)) *
        (Real.pi ^ ((d : ℝ) / 2) * R ^ ((d : ℝ) / 2))
      = (R ^ (-(d : ℝ) / 2) * R ^ ((d : ℝ) / 2)) *
          ((2 : ℝ) ^ (-(d : ℝ)) * (2 : ℝ) ^ (d : ℝ)) *
          (Real.pi ^ (-3 * (d : ℝ) / 2) * Real.pi ^ (d : ℝ) * Real.pi ^ ((d : ℝ) / 2)) := by ring
    _ = 1 := by rw [hR_mul, h2_mul, hpi_mul]; ring

/-! ### Coherent states -/

section CoherentStates

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Phase-space coherent state
`φ_{x,ξ}(y) = exp (-i ⟪ξ, x - y⟫ - ‖x - y‖² / (2R))` on `E`. -/
def coherentState (R : ℝ) (x ξ y : E) : ℂ :=
  Complex.exp
    (-(Complex.I * (⟪ξ, x - y⟫_ℝ : ℂ)) - ((‖x - y‖ ^ 2 / (2 * R) : ℝ) : ℂ))

/-- Definitional equality for `coherentState`. -/
theorem coherentState_def (R : ℝ) (x ξ y : E) :
    coherentState R x ξ y =
      Complex.exp
        (-(Complex.I * (⟪ξ, x - y⟫_ℝ : ℂ)) - ((‖x - y‖ ^ 2 / (2 * R) : ℝ) : ℂ)) := by
  rfl

/-- Pointwise evaluation of `coherentState`. -/
theorem coherentState_apply (R : ℝ) (x ξ y : E) :
    coherentState R x ξ y =
      Complex.exp
        (-(Complex.I * (⟪ξ, x - y⟫_ℝ : ℂ)) - ((‖x - y‖ ^ 2 / (2 * R) : ℝ) : ℂ)) := by
  rfl

/-- Complex conjugate of a coherent state flips the sign of the oscillatory phase. -/
theorem conj_coherentState (R : ℝ) (x ξ y : E) :
    conj (coherentState R x ξ y) =
      Complex.exp
        (Complex.I * (⟪ξ, x - y⟫_ℝ : ℂ) - ((‖x - y‖ ^ 2 / (2 * R) : ℝ) : ℂ)) := by
  rw [coherentState_apply, ← Complex.exp_conj]
  congr 1
  simp only [map_sub, map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal]
  ring

/-- Euclidean modulus of a coherent state is the Gaussian envelope `exp (-‖x - y‖² / (2R))`. -/
theorem norm_coherentState (R : ℝ) (x ξ y : E) :
    ‖coherentState R x ξ y‖ = Real.exp (-(‖x - y‖ ^ 2 / (2 * R))) := by
  rw [coherentState_apply, Complex.norm_exp]
  simp only [sub_re, neg_re, mul_re, Complex.I_re, Complex.ofReal_re, zero_mul, Complex.I_im,
    Complex.ofReal_im, mul_zero, sub_self, neg_zero, zero_sub]

/-- Every coherent state value is nonzero. -/
theorem coherentState_ne_zero (R : ℝ) (x ξ y : E) : coherentState R x ξ y ≠ 0 :=
  Complex.exp_ne_zero _

/-- Coherent states are jointly continuous in `(x, ξ, y)` for any fixed `R`. -/
theorem continuous_coherentState (R : ℝ) :
    Continuous (fun q : E × E × E ↦ coherentState R q.1 q.2.1 q.2.2) := by
  simp_rw [coherentState_apply]
  refine Complex.continuous_exp.comp (Continuous.sub ?_ ?_)
  · refine Continuous.neg (continuous_const.mul (Complex.continuous_ofReal.comp ?_))
    exact Continuous.inner (f := fun q : E × E × E ↦ q.2.1) (g := fun q : E × E × E ↦ q.1 - q.2.2)
      continuous_snd.fst (continuous_fst.sub continuous_snd.snd)
  · refine Complex.continuous_ofReal.comp (Continuous.div_const ?_ _)
    exact (continuous_fst.sub continuous_snd.snd).norm.pow 2

section FiniteDimCoherent

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

private lemma integrable_exp_neg_mul_sq {c : ℝ} (hc : 0 < c) :
    Integrable (fun y : E ↦ Real.exp (-c * ‖y‖ ^ 2)) := by
  have hdomC := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
    (V := E) (b := (c : ℂ)) (by simpa using hc) 0 0
  refine hdomC.norm.congr (Filter.Eventually.of_forall fun y ↦ ?_)
  simp [Complex.norm_exp, ← Complex.ofReal_pow]

/-- A coherent state `y ↦ φ_{x,ξ}(y)` is integrable on `E` for `R > 0`. -/
theorem integrable_coherentState {R : ℝ} (hR : 0 < R) (x ξ : E) :
    Integrable (fun y : E ↦ coherentState R x ξ y) := by
  have hdom : Integrable (fun y : E ↦ Real.exp (-(2 * R)⁻¹ * ‖y‖ ^ 2)) :=
    integrable_exp_neg_mul_sq (E := E) (c := (2 * R)⁻¹) (by positivity)
  have hshift : Integrable (fun y : E ↦ Real.exp (-(2 * R)⁻¹ * ‖x - y‖ ^ 2)) := by
    have hcomp :
        (fun y : E ↦ Real.exp (-(2 * R)⁻¹ * ‖x - y‖ ^ 2)) =
          fun y : E ↦ Real.exp (-(2 * R)⁻¹ * ‖y - x‖ ^ 2) := by
      ext y; rw [norm_sub_rev]
    rw [hcomp]
    exact (measurePreserving_sub_right (volume : Measure E) x).integrable_comp_emb
      (measurableEmbedding_subRight x) |>.2 hdom
  refine hshift.mono' ((continuous_coherentState R).comp
    (continuous_const.prodMk (continuous_const.prodMk continuous_id))).aestronglyMeasurable ?_
  refine Filter.Eventually.of_forall fun y ↦ ?_
  rw [norm_coherentState, show -(‖x - y‖ ^ 2 / (2 * R)) = -(2 * R)⁻¹ * ‖x - y‖ ^ 2 by ring]

/-- Every coherent state belongs to `L²(E)` for `R > 0`. -/
theorem memLp_coherentState {R : ℝ} (hR : 0 < R) (x ξ : E) :
    MemLp (fun y : E ↦ coherentState R x ξ y) 2 := by
  refine memLp_two_iff_integrable_sq_norm ?_ |>.2 ?_
  · exact ((continuous_coherentState R).comp
      (continuous_const.prodMk (continuous_const.prodMk continuous_id))).aestronglyMeasurable
  · have hdom : Integrable (fun y : E ↦ Real.exp (-R⁻¹ * ‖y‖ ^ 2)) :=
      integrable_exp_neg_mul_sq (E := E) (c := R⁻¹) (inv_pos.mpr hR)
    have hshift : Integrable (fun y : E ↦ Real.exp (-R⁻¹ * ‖y - x‖ ^ 2)) :=
      (measurePreserving_sub_right (volume : Measure E) x).integrable_comp_emb
        (measurableEmbedding_subRight x) |>.2 hdom
    refine hshift.congr (Filter.Eventually.of_forall fun y ↦ ?_)
    dsimp only
    rw [norm_coherentState, ← Real.exp_nat_mul, Nat.cast_ofNat, norm_sub_rev]
    congr 1
    field_simp [hR.ne']

/-- Exact $L^2$ squared norm of a coherent state for `R > 0`:
`∫ y, ‖φ_{x,ξ}(y)‖² = (π R)^{d/2}`. -/
theorem integral_norm_sq_coherentState {R : ℝ} (hR : 0 < R) (x ξ : E) :
    ∫ y : E, ‖coherentState R x ξ y‖ ^ 2 =
      (Real.pi * R) ^ ((Module.finrank ℝ E : ℝ) / 2) := by
  have hfun : (fun y : E ↦ ‖coherentState R x ξ y‖ ^ 2) =
      fun y : E ↦ Real.exp (-R⁻¹ * ‖y - x‖ ^ 2) := by
    ext y
    rw [norm_coherentState, ← Real.exp_nat_mul, Nat.cast_ofNat, norm_sub_rev]
    congr 1
    field_simp [hR.ne']
  rw [hfun, (measurePreserving_sub_right (volume : Measure E) x).integral_comp
    (measurableEmbedding_subRight x) (fun y : E ↦ Real.exp (-R⁻¹ * ‖y‖ ^ 2))]
  rw [GaussianFourier.integral_rexp_neg_mul_sq_norm (inv_pos.mpr hR)]
  congr 1
  field_simp [hR.ne']

end FiniteDimCoherent

end CoherentStates

/-! ### Rescaled FBI transform and formal adjoint -/

section FBITransform

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Rescaled FBI transform `T_R f(x, ξ) = C_R ∫_E conj(φ_{x,ξ}(y)) * f(y) dy`. -/
def rescaledFBITransform (R : ℝ) (f : E → ℂ) (p : E × E) : ℂ :=
  (fbiNormConst (Module.finrank ℝ E) R : ℂ) *
    ∫ y : E, conj (coherentState R p.1 p.2 y) * f y

/-- Definitional equality for `rescaledFBITransform`. -/
theorem rescaledFBITransform_def (R : ℝ) (f : E → ℂ) :
    rescaledFBITransform R f = fun p : E × E ↦
      (fbiNormConst (Module.finrank ℝ E) R : ℂ) *
        ∫ y : E, conj (coherentState R p.1 p.2 y) * f y := by
  rfl

/-- Pointwise evaluation of `rescaledFBITransform`. -/
theorem rescaledFBITransform_apply (R : ℝ) (f : E → ℂ) (x ξ : E) :
    rescaledFBITransform R f (x, ξ) =
      (fbiNormConst (Module.finrank ℝ E) R : ℂ) *
        ∫ y : E, conj (coherentState R x ξ y) * f y := by
  rfl

/-- Formal adjoint transform `T_R^* F(y) = C_R ∫_{E×E} φ_{x,ξ}(y) * F(x, ξ) dx dξ`. -/
def rescaledFBIAdjoint (R : ℝ) (F : E × E → ℂ) (y : E) : ℂ :=
  (fbiNormConst (Module.finrank ℝ E) R : ℂ) *
    ∫ p : E × E, coherentState R p.1 p.2 y * F p

/-- Definitional equality for `rescaledFBIAdjoint`. -/
theorem rescaledFBIAdjoint_def (R : ℝ) (F : E × E → ℂ) :
    rescaledFBIAdjoint R F = fun y : E ↦
      (fbiNormConst (Module.finrank ℝ E) R : ℂ) *
        ∫ p : E × E, coherentState R p.1 p.2 y * F p := by
  rfl

/-- Pointwise evaluation of `rescaledFBIAdjoint`. -/
theorem rescaledFBIAdjoint_apply (R : ℝ) (F : E × E → ℂ) (y : E) :
    rescaledFBIAdjoint R F y =
      (fbiNormConst (Module.finrank ℝ E) R : ℂ) *
        ∫ p : E × E, coherentState R p.1 p.2 y * F p := by
  rfl

private lemma memLp_gaussian_half {R : ℝ} (hR : 0 < R) (x₀ : E) :
    MemLp (fun y : E ↦ Real.exp (-(‖x₀ - y‖ ^ 2 / (2 * R)))) 2 := by
  refine memLp_two_iff_integrable_sq_norm ?_ |>.2 ?_
  · exact (Real.continuous_exp.comp
      (((continuous_const.sub continuous_id).norm.pow 2).div_const _ |>.neg)).aestronglyMeasurable
  · have hcomp :
        (fun y : E ↦ ‖Real.exp (-(‖x₀ - y‖ ^ 2 / (2 * R)))‖ ^ 2) =
          fun y : E ↦ ‖coherentState R x₀ 0 y‖ ^ 2 := by
      ext y
      rw [norm_coherentState, Real.norm_of_nonneg (Real.exp_pos _).le]
    rw [hcomp]
    exact (memLp_coherentState hR x₀ 0).norm.integrable_sq

private lemma integrable_gaussian_mul_of_memLp {R : ℝ} (hR : 0 < R) (x : E) {f : E → ℂ}
    (hf : MemLp f 2) :
    Integrable (fun y : E ↦ (Real.exp (-(‖x - y‖ ^ 2 / (2 * R))) : ℂ) * f y) := by
  have hg : MemLp (fun y : E ↦ (Real.exp (-(‖x - y‖ ^ 2 / (2 * R))) : ℂ)) 2 := by
    refine memLp_two_iff_integrable_sq_norm ?_ |>.2 ?_
    · exact (Complex.continuous_ofReal.comp (Real.continuous_exp.comp
        (((continuous_const.sub continuous_id).norm.pow 2).div_const _ |>.neg))
        ).aestronglyMeasurable
    · have hcomp :
          (fun y : E ↦ ‖(Real.exp (-(‖x - y‖ ^ 2 / (2 * R))) : ℂ)‖ ^ 2) =
            fun y : E ↦ Real.exp (-(‖x - y‖ ^ 2 / (2 * R))) ^ 2 := by
        ext y
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      rw [hcomp]
      exact (memLp_gaussian_half hR x).integrable_sq
  exact MemLp.integrable_mul hg hf

private lemma integrable_conj_coherentState_mul_of_memLp {R : ℝ} (hR : 0 < R) (x ξ : E)
    {f : E → ℂ} (hf : MemLp f 2) :
    Integrable (fun y : E ↦ conj (coherentState R x ξ y) * f y) := by
  refine (integrable_gaussian_mul_of_memLp hR x hf).mono ?_ ?_
  · refine AEStronglyMeasurable.mul ?_ hf.aestronglyMeasurable
    exact (continuous_conj.comp ((continuous_coherentState R).comp
      (continuous_const.prodMk (continuous_const.prodMk continuous_id)))).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun y ↦ ?_
    simp only [norm_mul, RCLike.norm_conj, norm_coherentState, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _)]
    exact le_rfl

/-- Fourier representation of the rescaled FBI transform:
`T_R f(x, ξ) = C_R e^{i ⟪ξ, x⟫} 𝓕(y ↦ e^{-‖x-y‖²/(2R)} f(y)) ((2π)⁻¹ • ξ)`. -/
theorem rescaledFBITransform_eq_fourier (R : ℝ) (f : E → ℂ) (x ξ : E) :
    rescaledFBITransform R f (x, ξ) =
      (fbiNormConst (Module.finrank ℝ E) R : ℂ) *
        Complex.exp (Complex.I * (⟪ξ, x⟫_ℝ : ℂ)) *
        𝓕 (fun y : E ↦ (Real.exp (-(‖x - y‖ ^ 2 / (2 * R))) : ℂ) * f y)
          ((2 * Real.pi)⁻¹ • ξ) := by
  rw [rescaledFBITransform_apply, Real.fourier_eq', mul_assoc]
  congr 1
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  have hpi : 2 * Real.pi ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  dsimp only
  rw [conj_coherentState, smul_eq_mul, real_inner_smul_right,
    show ⟪y, ξ⟫_ℝ = ⟪ξ, y⟫_ℝ from real_inner_comm _ _]
  have harg :
      ((-2 * Real.pi * ((2 * Real.pi)⁻¹ * ⟪ξ, y⟫_ℝ) : ℝ) : ℂ) * Complex.I =
        -(Complex.I * (⟪ξ, y⟫_ℝ : ℂ)) := by
    have hr : -2 * Real.pi * ((2 * Real.pi)⁻¹ * ⟪ξ, y⟫_ℝ) = -⟪ξ, y⟫_ℝ := by
      field_simp [hpi]
    rw [hr]
    push_cast
    ring
  rw [harg, Complex.ofReal_exp]
  have hexp1 :
      Complex.I * (⟪ξ, x - y⟫_ℝ : ℂ) - ((‖x - y‖ ^ 2 / (2 * R) : ℝ) : ℂ) =
        Complex.I * (⟪ξ, x⟫_ℝ : ℂ) +
          (-(Complex.I * (⟪ξ, y⟫_ℝ : ℂ)) + (-((‖x - y‖ ^ 2 / (2 * R) : ℝ) : ℂ))) := by
    simp only [inner_sub_right, Complex.ofReal_sub]
    ring
  rw [hexp1, Complex.exp_add, Complex.exp_add, Complex.ofReal_neg]
  ring

/-- Additivity of `rescaledFBITransform` on `L²` functions. -/
theorem rescaledFBITransform_add {R : ℝ} (hR : 0 < R) {f g : E → ℂ}
    (hf : MemLp f 2) (hg : MemLp g 2) :
    rescaledFBITransform R (f + g) = rescaledFBITransform R f + rescaledFBITransform R g := by
  ext ⟨x, ξ⟩
  simp only [rescaledFBITransform_apply, Pi.add_apply, mul_add]
  rw [integral_add (integrable_conj_coherentState_mul_of_memLp hR x ξ hf)
    (integrable_conj_coherentState_mul_of_memLp hR x ξ hg)]
  ring

/-- Complex linearity of `rescaledFBITransform`. -/
theorem rescaledFBITransform_smul (R : ℝ) (c : ℂ) (f : E → ℂ) :
    rescaledFBITransform R (c • f) = c • rescaledFBITransform R f := by
  ext ⟨x, ξ⟩
  simp only [rescaledFBITransform_apply, Pi.smul_apply, smul_eq_mul]
  have hfun : (fun y : E ↦ conj (coherentState R x ξ y) * (c * f y)) =
      fun y : E ↦ c * (conj (coherentState R x ξ y) * f y) := by
    ext y; ring
  rw [hfun, integral_const_mul]
  ring

/-- Almost-everywhere equal functions have identical `rescaledFBITransform` everywhere. -/
theorem rescaledFBITransform_congr_ae (R : ℝ) {f g : E → ℂ} (hfg : f =ᵐ[volume] g) :
    rescaledFBITransform R f = rescaledFBITransform R g := by
  ext ⟨x, ξ⟩
  simp only [rescaledFBITransform_apply]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [hfg] with y hy
  rw [hy]

/-- The rescaled FBI transform `T_R f` of any `L²` function is jointly continuous on `E × E`. -/
theorem continuous_rescaledFBITransform {R : ℝ} (hR : 0 < R) {f : E → ℂ} (hf : MemLp f 2) :
    Continuous (rescaledFBITransform R f) := by
  rw [rescaledFBITransform_def, continuous_iff_continuousAt]
  intro p₀
  let bound : E → ℝ := fun y ↦
    Real.exp (1 / (2 * R)) * Real.exp (-(‖y - p₀.1‖ ^ 2 / (4 * R))) * ‖f y‖
  have hbound_int : Integrable bound (volume : Measure E) := by
    have hgauss : MemLp (fun y : E ↦ Real.exp (-(‖y - p₀.1‖ ^ 2 / (4 * R)))) 2 := by
      refine memLp_two_iff_integrable_sq_norm ?_ |>.2 ?_
      · exact (Real.continuous_exp.comp
          (((continuous_id.sub continuous_const).norm.pow 2).div_const _ |>.neg)
          ).aestronglyMeasurable
      · have hdom : Integrable (fun y : E ↦ Real.exp (-(2 * R)⁻¹ * ‖y‖ ^ 2)) :=
          integrable_exp_neg_mul_sq (E := E) (c := (2 * R)⁻¹) (by positivity)
        have hshift : Integrable (fun y : E ↦ Real.exp (-(2 * R)⁻¹ * ‖y - p₀.1‖ ^ 2)) :=
          (measurePreserving_sub_right (volume : Measure E) p₀.1).integrable_comp_emb
            (measurableEmbedding_subRight p₀.1) |>.2 hdom
        refine hshift.congr (Filter.Eventually.of_forall fun y ↦ ?_)
        dsimp only
        rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_nat_mul, Nat.cast_ofNat]
        congr 1
        field_simp [hR.ne']
        ring
    have hprod := MemLp.integrable_mul hgauss hf.norm
    simpa [bound, mul_assoc] using hprod.const_mul (Real.exp (1 / (2 * R)))
  have hF_meas :
      ∀ p ∈ Metric.ball p₀ 1,
        AEStronglyMeasurable (fun y : E ↦ conj (coherentState R p.1 p.2 y) * f y)
          (volume : Measure E) := by
    intro p _
    refine AEStronglyMeasurable.mul ?_ hf.aestronglyMeasurable
    exact (continuous_conj.comp ((continuous_coherentState R).comp
      (continuous_const.prodMk (continuous_const.prodMk continuous_id)))).aestronglyMeasurable
  have hF_bound :
      ∀ p ∈ Metric.ball p₀ 1,
        ∀ᵐ y : E ∂(volume : Measure E),
          ‖conj (coherentState R p.1 p.2 y) * f y‖ ≤ bound y := by
    intro p hp
    refine Filter.Eventually.of_forall fun y ↦ ?_
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, dist_eq_norm] at hp
    have hx : ‖p.1 - p₀.1‖ ≤ 1 := hp.1.le
    have htri : ‖y - p₀.1‖ ≤ ‖p.1 - y‖ + 1 := by
      calc
        ‖y - p₀.1‖ = ‖(y - p.1) + (p.1 - p₀.1)‖ := by congr 1; abel
        _ ≤ ‖y - p.1‖ + ‖p.1 - p₀.1‖ := norm_add_le _ _
        _ = ‖p.1 - y‖ + ‖p.1 - p₀.1‖ := by rw [norm_sub_rev]
        _ ≤ ‖p.1 - y‖ + 1 := by linarith
    have hsq : ‖y - p₀.1‖ ^ 2 ≤ 2 * ‖p.1 - y‖ ^ 2 + 2 := by
      nlinarith [sq_nonneg (‖p.1 - y‖ - 1), norm_nonneg (y - p₀.1), htri]
    have hexp_le : -(‖p.1 - y‖ ^ 2 / (2 * R)) ≤ 1 / (2 * R) - ‖y - p₀.1‖ ^ 2 / (4 * R) := by
      have hr : 0 < 4 * R := by positivity
      have hdiv : -(‖p.1 - y‖ ^ 2 / (2 * R)) + ‖y - p₀.1‖ ^ 2 / (4 * R) =
          (‖y - p₀.1‖ ^ 2 - 2 * ‖p.1 - y‖ ^ 2) / (4 * R) := by
        field_simp [hR.ne']; ring
      rw [le_sub_iff_add_le, hdiv, div_le_div_iff₀ hr (by positivity)]
      nlinarith
    simp only [norm_mul, RCLike.norm_conj, norm_coherentState]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg (f y))
    calc
      Real.exp (-(‖p.1 - y‖ ^ 2 / (2 * R)))
        ≤ Real.exp (1 / (2 * R) - ‖y - p₀.1‖ ^ 2 / (4 * R)) := Real.exp_le_exp.mpr hexp_le
      _ = Real.exp (1 / (2 * R)) * Real.exp (-(‖y - p₀.1‖ ^ 2 / (4 * R))) := by
        rw [sub_eq_add_neg, Real.exp_add]
  have hF_cont :
      ∀ᵐ y : E ∂(volume : Measure E),
        ContinuousOn (fun p : E × E ↦ conj (coherentState R p.1 p.2 y) * f y)
          (Metric.ball p₀ 1) := by
    refine Filter.Eventually.of_forall fun y ↦ ?_
    have hcont : Continuous (fun p : E × E ↦ conj (coherentState R p.1 p.2 y) * f y) :=
      (continuous_conj.comp ((continuous_coherentState R).comp
        (continuous_fst.prodMk (continuous_snd.prodMk continuous_const)))).mul continuous_const
    exact hcont.continuousOn
  have hcontOn : ContinuousOn
      (fun p : E × E ↦ ∫ y : E, conj (coherentState R p.1 p.2 y) * f y)
      (Metric.ball p₀ 1) :=
    continuousOn_of_dominated hF_meas hF_bound hbound_int hF_cont
  exact continuousAt_const.mul (hcontOn.continuousAt (Metric.ball_mem_nhds p₀ one_pos))

private lemma integrable_coherentState_mul_of_integrable {R : ℝ} (hR : 0 ≤ R) (y : E)
    {F : E × E → ℂ} (hF : Integrable F) :
    Integrable (fun p : E × E ↦ coherentState R p.1 p.2 y * F p) := by
  refine hF.mono ?_ ?_
  · exact ((continuous_coherentState R).comp
      (continuous_fst.prodMk (continuous_snd.prodMk continuous_const))).aestronglyMeasurable.mul
      hF.aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun p ↦ ?_
    rw [norm_mul, norm_coherentState]
    have hle : Real.exp (-(‖p.1 - y‖ ^ 2 / (2 * R))) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      exact neg_nonpos.mpr (div_nonneg (sq_nonneg _) (mul_nonneg zero_le_two hR))
    calc
      Real.exp (-(‖p.1 - y‖ ^ 2 / (2 * R))) * ‖F p‖ ≤ 1 * ‖F p‖ :=
        mul_le_mul_of_nonneg_right hle (norm_nonneg _)
      _ = ‖F p‖ := one_mul _

/-- Additivity of `rescaledFBIAdjoint` on integrable phase-space functions for `0 ≤ R`. -/
theorem rescaledFBIAdjoint_add {R : ℝ} (hR : 0 ≤ R) {F G : E × E → ℂ}
    (hF : Integrable F) (hG : Integrable G) :
    rescaledFBIAdjoint R (F + G) = rescaledFBIAdjoint R F + rescaledFBIAdjoint R G := by
  ext y
  simp only [rescaledFBIAdjoint_apply, Pi.add_apply, mul_add]
  rw [integral_add (integrable_coherentState_mul_of_integrable hR y hF)
    (integrable_coherentState_mul_of_integrable hR y hG)]
  ring

/-- Complex linearity of `rescaledFBIAdjoint`. -/
theorem rescaledFBIAdjoint_smul (R : ℝ) (c : ℂ) (F : E × E → ℂ) :
    rescaledFBIAdjoint R (c • F) = c • rescaledFBIAdjoint R F := by
  ext y
  simp only [rescaledFBIAdjoint_apply, Pi.smul_apply, smul_eq_mul]
  have hfun : (fun p : E × E ↦ coherentState R p.1 p.2 y * (c * F p)) =
      fun p : E × E ↦ c * (coherentState R p.1 p.2 y * F p) := by
    ext p; ring
  rw [hfun, integral_const_mul]
  ring

/-- The adjoint FBI transform `T_R^* F` of any integrable phase-space function is continuous for
`0 ≤ R`. -/
theorem continuous_rescaledFBIAdjoint {R : ℝ} (hR : 0 ≤ R) {F : E × E → ℂ} (hF : Integrable F) :
    Continuous (rescaledFBIAdjoint R F) := by
  refine continuous_const.mul (continuous_of_dominated
    (F := fun y p ↦ coherentState R p.1 p.2 y * F p) (bound := fun p ↦ ‖F p‖) ?_ ?_ hF.norm ?_)
  · intro y
    exact ((continuous_coherentState R).comp
      (continuous_fst.prodMk (continuous_snd.prodMk continuous_const))).aestronglyMeasurable.mul
      hF.aestronglyMeasurable
  · intro y
    refine Filter.Eventually.of_forall fun p ↦ ?_
    rw [norm_mul, norm_coherentState]
    have hle : Real.exp (-(‖p.1 - y‖ ^ 2 / (2 * R))) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      exact neg_nonpos.mpr (div_nonneg (sq_nonneg _) (mul_nonneg zero_le_two hR))
    calc
      Real.exp (-(‖p.1 - y‖ ^ 2 / (2 * R))) * ‖F p‖ ≤ 1 * ‖F p‖ :=
        mul_le_mul_of_nonneg_right hle (norm_nonneg _)
      _ = ‖F p‖ := one_mul _
  · refine Filter.Eventually.of_forall fun p ↦ ?_
    exact (((continuous_coherentState R).comp
      (continuous_const.prodMk (continuous_const.prodMk continuous_id))).mul continuous_const)

/-! ### `L²` Isometry and Unitary Operator -/

/-- Exact $L^2$ isometry for the rescaled FBI transform:
for `R > 0` and any `f ∈ L²(E)`, `eLpNorm (T_R f) 2 volume = eLpNorm f 2 volume`. -/
theorem eLpNorm_rescaledFBITransform_eq {R : ℝ} (hR : 0 < R) {f : E → ℂ} (hf : MemLp f 2) :
    eLpNorm (rescaledFBITransform R f) 2 (volume : Measure (E × E)) =
      eLpNorm f 2 (volume : Measure E) := by
  set d := Module.finrank ℝ E
  set C_R := fbiNormConst d R
  have hC_pos : 0 < C_R := fbiNormConst_pos d hR
  have hT_meas : AEStronglyMeasurable (rescaledFBITransform R f) (volume : Measure (E × E)) :=
    (continuous_rescaledFBITransform hR hf).aestronglyMeasurable
  have hT_eLp :
      (eLpNorm (rescaledFBITransform R f) 2 (volume : Measure (E × E))) ^ (2 : ℝ) =
        ∫⁻ p : E × E, ‖rescaledFBITransform R f p‖ₑ ^ (2 : ℝ) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simp) (by simp) hT_meas]
    simp only [ENNReal.toReal_ofNat, one_div, ← ENNReal.rpow_mul,
      inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), ENNReal.rpow_one]
  have hf_eLp :
      (eLpNorm f 2 (volume : Measure E)) ^ (2 : ℝ) = ∫⁻ y : E, ‖f y‖ₑ ^ (2 : ℝ) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simp) (by simp) hf.aestronglyMeasurable]
    simp only [ENNReal.toReal_ofNat, one_div, ← ENNReal.rpow_mul,
      inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), ENNReal.rpow_one]
  suffices hsq :
      ∫⁻ p : E × E, ‖rescaledFBITransform R f p‖ₑ ^ (2 : ℝ) = ∫⁻ y : E, ‖f y‖ₑ ^ (2 : ℝ) by
    have hpow :
        (eLpNorm (rescaledFBITransform R f) 2 (volume : Measure (E × E))) ^ (2 : ℝ) =
          (eLpNorm f 2 (volume : Measure E)) ^ (2 : ℝ) := by
      rw [hT_eLp, hf_eLp, hsq]
    calc
      eLpNorm (rescaledFBITransform R f) 2 (volume : Measure (E × E))
        = ((eLpNorm (rescaledFBITransform R f) 2 (volume : Measure (E × E))) ^ (2 : ℝ)) ^
            (1 / 2 : ℝ) := by
          rw [← ENNReal.rpow_mul, mul_one_div_cancel (by norm_num : (2 : ℝ) ≠ 0), ENNReal.rpow_one]
      _ = ((eLpNorm f 2 (volume : Measure E)) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by rw [hpow]
      _ = eLpNorm f 2 (volume : Measure E) := by
          rw [← ENNReal.rpow_mul, mul_one_div_cancel (by norm_num : (2 : ℝ) ≠ 0), ENNReal.rpow_one]
  have hmeas_prod :
      AEMeasurable (fun p : E × E ↦ ‖rescaledFBITransform R f p‖ₑ ^ (2 : ℝ))
        ((volume : Measure E).prod (volume : Measure E)) :=
    (continuous_rescaledFBITransform hR hf).eNorm.aemeasurable.pow_const (2 : ℝ)
  have hprod :
      ∫⁻ p : E × E, ‖rescaledFBITransform R f p‖ₑ ^ (2 : ℝ) =
        ∫⁻ x : E, ∫⁻ ξ : E, ‖rescaledFBITransform R f (x, ξ)‖ₑ ^ (2 : ℝ) := by
    simpa [Measure.volume_eq_prod] using lintegral_prod _ hmeas_prod
  have hslice (x : E) :
      ∫⁻ ξ : E, ‖rescaledFBITransform R f (x, ξ)‖ₑ ^ (2 : ℝ) =
        ENNReal.ofReal (C_R ^ 2 * (2 * Real.pi) ^ d) *
          ∫⁻ y : E, ENNReal.ofReal (Real.exp (-R⁻¹ * ‖x - y‖ ^ 2)) * ‖f y‖ₑ ^ (2 : ℝ) := by
    let gx : E → ℂ := fun y ↦ (Real.exp (-(‖x - y‖ ^ 2 / (2 * R))) : ℂ) * f y
    have hgx_int : Integrable gx := integrable_gaussian_mul_of_memLp hR x hf
    have hgx_mem : MemLp gx 2 := by
      refine hf.mono hgx_int.aestronglyMeasurable ?_
      refine Filter.Eventually.of_forall fun y ↦ ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      have hle : Real.exp (-(‖x - y‖ ^ 2 / (2 * R))) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        exact neg_nonpos.mpr (div_nonneg (sq_nonneg _) (by positivity))
      simpa using mul_le_mul_of_nonneg_right hle (norm_nonneg (f y))
    have hnorm_eq (ξ : E) :
        ‖rescaledFBITransform R f (x, ξ)‖ₑ ^ (2 : ℝ) =
          ENNReal.ofReal (C_R ^ 2) * ‖𝓕 gx ((2 * Real.pi)⁻¹ • ξ)‖ₑ ^ (2 : ℝ) := by
      rw [rescaledFBITransform_eq_fourier, ← ofReal_norm, ← ofReal_norm]
      have hphase : ‖Complex.exp (Complex.I * (⟪ξ, x⟫_ℝ : ℂ))‖ = 1 := by
        rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hC_pos, hphase,
        mul_one, ENNReal.ofReal_mul hC_pos.le, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
        ENNReal.ofReal_rpow_of_nonneg hC_pos.le (by norm_num), Real.rpow_two]
    have hmeas_u :
        AEStronglyMeasurable (fun ξ : E ↦ 𝓕 gx ((2 * Real.pi)⁻¹ • ξ)) (volume : Measure E) :=
      (hgx_int.continuous_fourier.comp (continuous_const.smul continuous_id)).aestronglyMeasurable
    have hu_sq :
        ∫⁻ ξ : E, ‖𝓕 gx ((2 * Real.pi)⁻¹ • ξ)‖ₑ ^ (2 : ℝ) =
          (eLpNorm (fun ξ : E ↦ 𝓕 gx ((2 * Real.pi)⁻¹ • ξ)) 2 volume) ^ (2 : ℝ) := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simp) (by simp) hmeas_u]
      simp only [ENNReal.toReal_ofNat, one_div, ← ENNReal.rpow_mul,
        inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), ENNReal.rpow_one]
    have hdil :
        eLpNorm (fun ξ : E ↦ 𝓕 gx ((2 * Real.pi)⁻¹ • ξ)) 2 (volume : Measure E) =
          ENNReal.ofReal ((2 * Real.pi) ^ ((d : ℝ) / 2)) * eLpNorm (𝓕 gx) 2 volume := by
      have h2pi : (2 * Real.pi) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
      simpa [d, abs_of_pos Real.two_pi_pos] using
        Measure.eLpNorm_comp_inv_smul (volume : Measure E) (fun ξ ↦ 𝓕 gx ξ) h2pi 2
    have hplanch : eLpNorm (𝓕 gx) 2 volume = eLpNorm gx 2 volume :=
      hgx_int.eLpNorm_fourier_two_eq hgx_mem
    have hgx_sq :
        (eLpNorm gx 2 volume) ^ (2 : ℝ) = ∫⁻ y : E, ‖gx y‖ₑ ^ (2 : ℝ) := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simp) (by simp) hgx_int.aestronglyMeasurable]
      simp only [ENNReal.toReal_ofNat, one_div, ← ENNReal.rpow_mul,
        inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), ENNReal.rpow_one]
    have hgx_integrand (y : E) :
        ‖gx y‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (Real.exp (-R⁻¹ * ‖x - y‖ ^ 2)) * ‖f y‖ₑ ^ (2 : ℝ) := by
      dsimp only [gx]
      rw [← ofReal_norm, ← ofReal_norm, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (Real.exp_pos _), ENNReal.ofReal_mul (Real.exp_pos _).le,
        ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
        ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le (by norm_num),
        Real.rpow_two, ← Real.exp_nat_mul]
      have hexp2 : (↑(2 : ℕ) : ℝ) * -(‖x - y‖ ^ 2 / (2 * R)) = -R⁻¹ * ‖x - y‖ ^ 2 := by
        push_cast
        field_simp [hR.ne']
      rw [hexp2]
    calc
      ∫⁻ ξ : E, ‖rescaledFBITransform R f (x, ξ)‖ₑ ^ (2 : ℝ)
        = ∫⁻ ξ : E, ENNReal.ofReal (C_R ^ 2) * ‖𝓕 gx ((2 * Real.pi)⁻¹ • ξ)‖ₑ ^ (2 : ℝ) := by
          refine lintegral_congr fun ξ ↦ hnorm_eq ξ
      _ = ENNReal.ofReal (C_R ^ 2) * ∫⁻ ξ : E, ‖𝓕 gx ((2 * Real.pi)⁻¹ • ξ)‖ₑ ^ (2 : ℝ) :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ = ENNReal.ofReal (C_R ^ 2) *
            ((ENNReal.ofReal ((2 * Real.pi) ^ ((d : ℝ) / 2)) * eLpNorm gx 2 volume) ^ (2 : ℝ)) := by
          rw [hu_sq, hdil, hplanch]
      _ = ENNReal.ofReal (C_R ^ 2) *
            (ENNReal.ofReal ((2 * Real.pi) ^ d) * (eLpNorm gx 2 volume) ^ (2 : ℝ)) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
          congr 2
          rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
            ← Real.rpow_mul Real.two_pi_pos.le]
          have hd2 : ((d : ℝ) / 2) * 2 = (d : ℝ) := by ring
          rw [hd2, Real.rpow_natCast]
      _ = ENNReal.ofReal (C_R ^ 2 * (2 * Real.pi) ^ d) * ∫⁻ y : E, ‖gx y‖ₑ ^ (2 : ℝ) := by
          rw [hgx_sq, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
      _ = ENNReal.ofReal (C_R ^ 2 * (2 * Real.pi) ^ d) *
            ∫⁻ y : E, ENNReal.ofReal (Real.exp (-R⁻¹ * ‖x - y‖ ^ 2)) * ‖f y‖ₑ ^ (2 : ℝ) := by
          congr 1; exact lintegral_congr hgx_integrand
  have hker_meas :
      AEMeasurable (fun q : E × E ↦ ENNReal.ofReal (Real.exp (-R⁻¹ * ‖q.1 - q.2‖ ^ 2)) *
        ‖f q.2‖ₑ ^ (2 : ℝ)) ((volume : Measure E).prod (volume : Measure E)) := by
    have hcontK : Continuous (fun q : E × E ↦ ENNReal.ofReal (Real.exp (-R⁻¹ * ‖q.1 - q.2‖ ^ 2))) :=
      ENNReal.continuous_ofReal.comp (Real.continuous_exp.comp
        (continuous_const.mul ((continuous_fst.sub continuous_snd).norm.pow 2)))
    have hmeasF : AEMeasurable (fun q : E × E ↦ ‖f q.2‖ₑ ^ (2 : ℝ))
        ((volume : Measure E).prod (volume : Measure E)) :=
      (hf.aestronglyMeasurable.eNorm.pow_const (2 : ℝ)).comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_snd
    exact hcontK.aemeasurable.mul hmeasF
  have hgauss_x (y : E) :
      ∫⁻ x : E, ENNReal.ofReal (Real.exp (-R⁻¹ * ‖x - y‖ ^ 2)) * ‖f y‖ₑ ^ (2 : ℝ) =
        ENNReal.ofReal ((Real.pi * R) ^ ((d : ℝ) / 2)) * ‖f y‖ₑ ^ (2 : ℝ) := by
    have hcont_x : Continuous (fun x : E ↦ ENNReal.ofReal (Real.exp (-R⁻¹ * ‖x - y‖ ^ 2))) :=
      ENNReal.continuous_ofReal.comp (Real.continuous_exp.comp
        (continuous_const.mul ((continuous_id.sub continuous_const).norm.pow 2)))
    rw [lintegral_mul_const _ hcont_x.measurable]
    have hshift :
        ∫⁻ x : E, ENNReal.ofReal (Real.exp (-R⁻¹ * ‖x - y‖ ^ 2)) =
          ∫⁻ x : E, ENNReal.ofReal (Real.exp (-R⁻¹ * ‖x‖ ^ 2)) :=
      (measurePreserving_sub_right (volume : Measure E) y).lintegral_comp_emb
        (measurableEmbedding_subRight y)
        (fun x : E ↦ ENNReal.ofReal (Real.exp (-R⁻¹ * ‖x‖ ^ 2)))
    have hdom_int : Integrable (fun x : E ↦ Real.exp (-R⁻¹ * ‖x‖ ^ 2)) :=
      integrable_exp_neg_mul_sq (E := E) (c := R⁻¹) (inv_pos.mpr hR)
    rw [hshift, ← ofReal_integral_eq_lintegral_ofReal hdom_int
      (Filter.Eventually.of_forall fun x ↦ (Real.exp_pos _).le)]
    rw [GaussianFourier.integral_rexp_neg_mul_sq_norm (inv_pos.mpr hR)]
    simp only [d, div_inv_eq_mul]
  calc
    ∫⁻ p : E × E, ‖rescaledFBITransform R f p‖ₑ ^ (2 : ℝ)
      = ∫⁻ x : E, ∫⁻ ξ : E, ‖rescaledFBITransform R f (x, ξ)‖ₑ ^ (2 : ℝ) := hprod
    _ = ∫⁻ x : E, ENNReal.ofReal (C_R ^ 2 * (2 * Real.pi) ^ d) *
          ∫⁻ y : E, ENNReal.ofReal (Real.exp (-R⁻¹ * ‖x - y‖ ^ 2)) * ‖f y‖ₑ ^ (2 : ℝ) := by
        refine lintegral_congr fun x ↦ hslice x
    _ = ENNReal.ofReal (C_R ^ 2 * (2 * Real.pi) ^ d) *
          ∫⁻ x : E, ∫⁻ y : E, ENNReal.ofReal (Real.exp (-R⁻¹ * ‖x - y‖ ^ 2)) * ‖f y‖ₑ ^ (2 : ℝ) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = ENNReal.ofReal (C_R ^ 2 * (2 * Real.pi) ^ d) *
          ∫⁻ y : E, ∫⁻ x : E,
            ENNReal.ofReal (Real.exp (-R⁻¹ * ‖x - y‖ ^ 2)) * ‖f y‖ₑ ^ (2 : ℝ) := by
        rw [← lintegral_prod _ hker_meas, lintegral_prod_symm _ hker_meas]
    _ = ENNReal.ofReal (C_R ^ 2 * (2 * Real.pi) ^ d) *
          ∫⁻ y : E, ENNReal.ofReal ((Real.pi * R) ^ ((d : ℝ) / 2)) * ‖f y‖ₑ ^ (2 : ℝ) := by
        congr 1; exact lintegral_congr hgauss_x
    _ = ENNReal.ofReal (C_R ^ 2 * (2 * Real.pi) ^ d * (Real.pi * R) ^ ((d : ℝ) / 2)) *
          ∫⁻ y : E, ‖f y‖ₑ ^ (2 : ℝ) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc,
          ← ENNReal.ofReal_mul (by positivity)]
    _ = ∫⁻ y : E, ‖f y‖ₑ ^ (2 : ℝ) := by
        rw [fbiNormConst_sq_mul_plancherel d hR, ENNReal.ofReal_one, one_mul]

/-- The rescaled FBI transform of an $L^2$ function lies in $L^2(E \times E)$. -/
theorem memLp_rescaledFBITransform {R : ℝ} (hR : 0 < R) {f : E → ℂ} (hf : MemLp f 2) :
    MemLp (rescaledFBITransform R f) 2 (volume : Measure (E × E)) :=
  memLp_iff.2 ((eLpNorm_rescaledFBITransform_eq hR hf).trans_lt hf.eLpNorm_lt_top)

/-- The rescaled FBI transform as a complex linear isometry `L²(E) →ₗᵢ[ℂ] L²(E × E)`. -/
def rescaledFBILp {R : ℝ} (hR : 0 < R) :
    Lp ℂ 2 (volume : Measure E) →ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure (E × E)) where
  toFun f := (memLp_rescaledFBITransform hR (Lp.memLp f)).toLp (rescaledFBITransform R f)
  map_add' f g := by
    apply Lp.ext
    filter_upwards [(memLp_rescaledFBITransform hR (Lp.memLp (f + g))).coeFn_toLp,
      Lp.coeFn_add ((memLp_rescaledFBITransform hR (Lp.memLp f)).toLp (rescaledFBITransform R f))
        ((memLp_rescaledFBITransform hR (Lp.memLp g)).toLp (rescaledFBITransform R g)),
      (memLp_rescaledFBITransform hR (Lp.memLp f)).coeFn_toLp,
      (memLp_rescaledFBITransform hR (Lp.memLp g)).coeFn_toLp] with p hfg hadd hf' hg'
    have hsum : rescaledFBITransform R (⇑(f + g)) = rescaledFBITransform R (⇑f + ⇑g) :=
      rescaledFBITransform_congr_ae R (Lp.coeFn_add f g)
    rw [hfg, hadd]
    simp only [Pi.add_apply]
    rw [hf', hg', hsum, rescaledFBITransform_add hR (Lp.memLp f) (Lp.memLp g)]
    rfl
  map_smul' c f := by
    dsimp only [RingHom.id_apply]
    apply Lp.ext
    filter_upwards [(memLp_rescaledFBITransform hR (Lp.memLp (c • f))).coeFn_toLp,
      Lp.coeFn_smul c
        ((memLp_rescaledFBITransform hR (Lp.memLp f)).toLp (rescaledFBITransform R f)),
      (memLp_rescaledFBITransform hR (Lp.memLp f)).coeFn_toLp] with p hcf hsmul hf'
    have hsm : rescaledFBITransform R (⇑(c • f)) = rescaledFBITransform R (c • ⇑f) :=
      rescaledFBITransform_congr_ae R (Lp.coeFn_smul c f)
    rw [hcf, hsmul]
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [hf', hsm, rescaledFBITransform_smul]
    rfl
  norm_map' f := by
    change ‖(memLp_rescaledFBITransform hR (Lp.memLp f)).toLp (rescaledFBITransform R f)‖ = ‖f‖
    rw [Lp.norm_def, Lp.norm_def,
      eLpNorm_congr_ae (memLp_rescaledFBITransform hR (Lp.memLp f)).coeFn_toLp,
      eLpNorm_rescaledFBITransform_eq hR (Lp.memLp f)]

/-- Definitional evaluation of `rescaledFBILp hR` on `f : Lp ℂ 2 volume`. -/
theorem rescaledFBILp_apply {R : ℝ} (hR : 0 < R) (f : Lp ℂ 2 (volume : Measure E)) :
    rescaledFBILp hR f =
      (memLp_rescaledFBITransform hR (Lp.memLp f)).toLp (rescaledFBITransform R f) := by
  rfl

/-- Almost-everywhere representative of `rescaledFBILp hR f` is `rescaledFBITransform R f`. -/
theorem coeFn_rescaledFBILp {R : ℝ} (hR : 0 < R) (f : Lp ℂ 2 (volume : Measure E)) :
    ⇑(rescaledFBILp hR f) =ᵐ[volume] rescaledFBITransform R f :=
  (memLp_rescaledFBITransform hR (Lp.memLp f)).coeFn_toLp

/-- Evaluation of `rescaledFBILp hR` on `hf.toLp f`. -/
theorem rescaledFBILp_toLp {R : ℝ} (hR : 0 < R) {f : E → ℂ} (hf : MemLp f 2) :
    rescaledFBILp hR (hf.toLp f) =
      (memLp_rescaledFBITransform hR hf).toLp (rescaledFBITransform R f) := by
  apply Lp.ext
  filter_upwards [coeFn_rescaledFBILp hR (hf.toLp f),
    (memLp_rescaledFBITransform hR hf).coeFn_toLp] with p hp1 hp2
  rw [hp1, hp2, rescaledFBITransform_congr_ae R hf.coeFn_toLp]

/-- `rescaledFBILp hR` preserves the $L^2$ norm. -/
theorem norm_rescaledFBILp {R : ℝ} (hR : 0 < R) (f : Lp ℂ 2 (volume : Measure E)) :
    ‖rescaledFBILp hR f‖ = ‖f‖ :=
  (rescaledFBILp hR).norm_map f

/-- `rescaledFBILp hR` preserves the $L^2$ inner product. -/
theorem inner_rescaledFBILp {R : ℝ} (hR : 0 < R) (f g : Lp ℂ 2 (volume : Measure E)) :
    ⟪rescaledFBILp hR f, rescaledFBILp hR g⟫_ℂ = ⟪f, g⟫_ℂ :=
  (rescaledFBILp hR).inner_map_map f g

/-- Operator-theoretic left inverse identity `T_R^* ∘ T_R = Id_{L²(E)}`. -/
theorem adjoint_comp_rescaledFBILp {R : ℝ} (hR : 0 < R) :
    ContinuousLinearMap.adjoint (rescaledFBILp hR).toContinuousLinearMap ∘L
        (rescaledFBILp hR).toContinuousLinearMap =
      ContinuousLinearMap.id ℂ (Lp ℂ 2 (volume : Measure E)) :=
  (rescaledFBILp hR).adjoint_comp_self

/-- Polarization identity for `rescaledFBITransform` at the integral level:
for `R > 0` and `f, g ∈ L²(E)`, `∫ p, ⟪T_R f p, T_R g p⟫_ℂ = ∫ y, ⟪f y, g y⟫_ℂ`. -/
theorem integral_inner_rescaledFBITransform {R : ℝ} (hR : 0 < R) {f g : E → ℂ}
    (hf : MemLp f 2) (hg : MemLp g 2) :
    ∫ p : E × E, ⟪rescaledFBITransform R f p, rescaledFBITransform R g p⟫_ℂ =
      ∫ y : E, ⟪f y, g y⟫_ℂ := by
  have hTf := memLp_rescaledFBITransform hR hf
  have hTg := memLp_rescaledFBITransform hR hg
  have hinner := inner_rescaledFBILp hR (hf.toLp f) (hg.toLp g)
  rw [rescaledFBILp_toLp hR hf, rescaledFBILp_toLp hR hg] at hinner
  rw [L2.inner_toLp _ hTg, L2.inner_toLp _ hg] at hinner
  have hlhs :
      ∫ p : E × E, ⟪(hTf.toLp (rescaledFBITransform R f)) p, rescaledFBITransform R g p⟫_ℂ =
        ∫ p : E × E, ⟪rescaledFBITransform R f p, rescaledFBITransform R g p⟫_ℂ := by
    refine integral_congr_ae ?_
    filter_upwards [hTf.coeFn_toLp] with p hp
    rw [hp]
  have hrhs : ∫ y : E, ⟪(hf.toLp f) y, g y⟫_ℂ = ∫ y : E, ⟪f y, g y⟫_ℂ := by
    refine integral_congr_ae ?_
    filter_upwards [hf.coeFn_toLp] with y hy
    rw [hy]
  rw [← hlhs, ← hrhs, hinner]

/-! ### Adjoint Duality, Pointwise Inversion, and Bargmann Kernel -/

/-- Exact $L^2$-inner-product duality between `rescaledFBITransform` and `rescaledFBIAdjoint`
for `R > 0`, `f ∈ L²(E)`, and `F ∈ L¹(E × E)`. -/
theorem integral_inner_rescaledFBITransform_left {R : ℝ} (hR : 0 < R) {f : E → ℂ}
    (hf : MemLp f 2) {F : E × E → ℂ} (hF : Integrable F) :
    ∫ p : E × E, ⟪rescaledFBITransform R f p, F p⟫_ℂ =
      ∫ y : E, ⟪f y, rescaledFBIAdjoint R F y⟫_ℂ := by
  set d := Module.finrank ℝ E
  set C_R := fbiNormConst d R
  let G : (E × E) × E → ℂ := fun q ↦ coherentState R q.1.1 q.1.2 q.2 * conj (f q.2) * F q.1
  have hG_meas : AEStronglyMeasurable G ((volume : Measure (E × E)).prod (volume : Measure E)) := by
    have hphi : Continuous (fun q : (E × E) × E ↦ coherentState R q.1.1 q.1.2 q.2) :=
      (continuous_coherentState R).comp
        (continuous_fst.fst.prodMk (continuous_fst.snd.prodMk continuous_snd))
    have hfc : AEStronglyMeasurable (fun q : (E × E) × E ↦ conj (f q.2))
        ((volume : Measure (E × E)).prod (volume : Measure E)) :=
      (continuous_conj.comp_aestronglyMeasurable
        hf.aestronglyMeasurable).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
    have hFc : AEStronglyMeasurable (fun q : (E × E) × E ↦ F q.1)
        ((volume : Measure (E × E)).prod (volume : Measure E)) :=
      hF.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
    exact (hphi.aestronglyMeasurable.mul hfc).mul hFc
  have hG_slice (p : E × E) : Integrable (fun y : E ↦ G (p, y)) := by
    have hphi_mem : MemLp (fun y : E ↦ coherentState R p.1 p.2 y) 2 :=
      memLp_coherentState hR p.1 p.2
    have hfc_mem : MemLp (fun y : E ↦ conj (f y)) 2 := by
      refine memLp_two_iff_integrable_sq_norm ?_ |>.2 ?_
      · exact continuous_conj.comp_aestronglyMeasurable hf.aestronglyMeasurable
      · simpa [RCLike.norm_conj] using hf.norm.integrable_sq
    have hprod := MemLp.integrable_mul hphi_mem hfc_mem
    simpa [G, mul_assoc] using hprod.mul_const (F p)
  have hG_norm_int : Integrable (fun p : E × E ↦ ∫ y : E, ‖G (p, y)‖) := by
    let M : ℝ := (Real.pi * R) ^ ((d : ℝ) / 2) + ∫ y : E, ‖f y‖ ^ 2
    have hbound : ∀ p : E × E, ∫ y : E, ‖G (p, y)‖ ≤ M * ‖F p‖ := by
      intro p
      have hpoint (y : E) :
          ‖G (p, y)‖ ≤ (‖coherentState R p.1 p.2 y‖ ^ 2 + ‖f y‖ ^ 2) * ‖F p‖ := by
        simp only [G, norm_mul, RCLike.norm_conj]
        have hcs : ‖coherentState R p.1 p.2 y‖ * ‖f y‖ ≤
            ‖coherentState R p.1 p.2 y‖ ^ 2 + ‖f y‖ ^ 2 := by
          nlinarith [sq_nonneg (‖coherentState R p.1 p.2 y‖ - ‖f y‖),
            norm_nonneg (coherentState R p.1 p.2 y), norm_nonneg (f y)]
        exact mul_le_mul_of_nonneg_right hcs (norm_nonneg (F p))
      have hint_sum :
          Integrable (fun y : E ↦ (‖coherentState R p.1 p.2 y‖ ^ 2 + ‖f y‖ ^ 2) * ‖F p‖) :=
        ((memLp_coherentState hR p.1 p.2).norm.integrable_sq.add hf.norm.integrable_sq).mul_const _
      calc
        ∫ y : E, ‖G (p, y)‖
          ≤ ∫ y : E, (‖coherentState R p.1 p.2 y‖ ^ 2 + ‖f y‖ ^ 2) * ‖F p‖ :=
            integral_mono (hG_slice p).norm hint_sum hpoint
        _ = (∫ y : E, ‖coherentState R p.1 p.2 y‖ ^ 2 + ‖f y‖ ^ 2) * ‖F p‖ :=
            integral_mul_const _ _
        _ = ((∫ y : E, ‖coherentState R p.1 p.2 y‖ ^ 2) + ∫ y : E, ‖f y‖ ^ 2) * ‖F p‖ := by
            rw [integral_add (memLp_coherentState hR p.1 p.2).norm.integrable_sq
              hf.norm.integrable_sq]
        _ = M * ‖F p‖ := by rw [integral_norm_sq_coherentState hR p.1 p.2]
    refine (hF.norm.const_mul M).mono ?_ ?_
    · exact hG_meas.norm.integral_prod_right'
    · refine Filter.Eventually.of_forall fun p ↦ ?_
      rw [Real.norm_of_nonneg (integral_nonneg fun y ↦ norm_nonneg _),
        Real.norm_of_nonneg (mul_nonneg (by positivity) (norm_nonneg _))]
      exact hbound p
  have hG_int : Integrable G ((volume : Measure (E × E)).prod (volume : Measure E)) :=
    (integrable_prod_iff hG_meas).mpr ⟨Filter.Eventually.of_forall hG_slice, hG_norm_int⟩
  have hlhs :
      ∫ p : E × E, ⟪rescaledFBITransform R f p, F p⟫_ℂ =
        (C_R : ℂ) * ∫ p : E × E, ∫ y : E, G (p, y) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
    dsimp only
    rw [RCLike.inner_apply, rescaledFBITransform_apply]
    dsimp only [C_R, d]
    rw [map_mul, Complex.conj_ofReal, ← integral_conj, mul_left_comm (F p) (C_R : ℂ),
      ← integral_const_mul (F p)]
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    dsimp only [G]
    simp only [map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
    ring
  have hrhs :
      ∫ y : E, ⟪f y, rescaledFBIAdjoint R F y⟫_ℂ =
        (C_R : ℂ) * ∫ y : E, ∫ p : E × E, G (p, y) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    dsimp only
    rw [RCLike.inner_apply, rescaledFBIAdjoint_apply]
    dsimp only [C_R, d]
    rw [mul_assoc, ← integral_mul_const (conj (f y))
      (fun p : E × E ↦ coherentState R p.1 p.2 y * F p)]
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
    dsimp only [G]
    ring
  rw [hlhs, hrhs, integral_integral_swap hG_int]

/-- Pointwise Fourier-inversion formula `T_R^* (T_R f) y = f y` for continuous `f ∈ L²(E)`
with integrable FBI transform `T_R f ∈ L¹(E × E)`. -/
theorem rescaledFBIAdjoint_rescaledFBITransform {R : ℝ} (hR : 0 < R) {f : E → ℂ}
    (hf_cont : Continuous f) (hf_mem : MemLp f 2)
    (hTf : Integrable (rescaledFBITransform R f)) (y : E) :
    rescaledFBIAdjoint R (rescaledFBITransform R f) y = f y := by
  set d := Module.finrank ℝ E
  set C_R := fbiNormConst d R
  have hC_pos : 0 < C_R := fbiNormConst_pos d hR
  have hC_ne : (C_R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hC_pos.ne'
  have hprod_int :
      Integrable (fun p : E × E ↦ coherentState R p.1 p.2 y * rescaledFBITransform R f p)
        ((volume : Measure E).prod (volume : Measure E)) := by
    simpa [Measure.volume_eq_prod] using integrable_coherentState_mul_of_integrable hR.le y hTf
  have hTf_prod :
      Integrable (rescaledFBITransform R f) ((volume : Measure E).prod (volume : Measure E)) := by
    simpa [Measure.volume_eq_prod] using hTf
  have hslice_ae : ∀ᵐ x : E, Integrable (fun ξ : E ↦ rescaledFBITransform R f (x, ξ)) :=
    hTf_prod.prod_right_ae
  have h2pi_ne : 2 * Real.pi ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  have hslice_eval :
      (fun x : E ↦ ∫ ξ : E, coherentState R x ξ y * rescaledFBITransform R f (x, ξ)) =ᵐ[volume]
        fun x : E ↦ (C_R : ℂ) * ((2 * Real.pi) ^ d : ℂ) *
          (Real.exp (-R⁻¹ * ‖x - y‖ ^ 2) : ℂ) * f y := by
    filter_upwards [hslice_ae] with x hx
    let gx : E → ℂ := fun z ↦ (Real.exp (-(‖x - z‖ ^ 2 / (2 * R))) : ℂ) * f z
    have hgx_int : Integrable gx := integrable_gaussian_mul_of_memLp hR x hf_mem
    have hgx_cont : ContinuousAt gx y := by
      refine (Complex.continuous_ofReal.comp (Real.continuous_exp.comp
        (((continuous_const.sub continuous_id).norm.pow 2).div_const _ |>.neg))).continuousAt.mul
        hf_cont.continuousAt
    have hfourier_int : Integrable (𝓕 gx) := by
      have hnorm_u :
          Integrable (fun ξ : E ↦ 𝓕 gx ((2 * Real.pi)⁻¹ • ξ)) := by
        refine (hx.norm.const_mul C_R⁻¹).mono ?_ ?_
        · exact (hgx_int.continuous_fourier.comp
            (continuous_const.smul continuous_id)).aestronglyMeasurable
        · refine Filter.Eventually.of_forall fun ξ ↦ ?_
          rw [rescaledFBITransform_eq_fourier]
          have hphase : ‖Complex.exp (Complex.I * (⟪ξ, x⟫_ℝ : ℂ))‖ = 1 := by
            rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
          rw [Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr hC_pos.le) (norm_nonneg _)),
            norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hC_pos,
            hphase, mul_one, inv_mul_cancel_left₀ hC_pos.ne']
      exact (MeasureTheory.integrable_comp_smul_iff (volume : Measure E) (𝓕 gx)
        (inv_ne_zero h2pi_ne)).mp hnorm_u
    have hinv := hgx_int.fourierInv_fourier_eq hfourier_int hgx_cont
    have hintegrand (ξ : E) :
        coherentState R x ξ y * rescaledFBITransform R f (x, ξ) =
          ((C_R : ℂ) * (Real.exp (-(‖x - y‖ ^ 2 / (2 * R))) : ℂ)) *
            (𝐞 ⟪(2 * Real.pi)⁻¹ • ξ, y⟫_ℝ • 𝓕 gx ((2 * Real.pi)⁻¹ • ξ)) := by
      rw [coherentState_apply, rescaledFBITransform_eq_fourier,
        real_inner_comm y ((2 * Real.pi)⁻¹ • ξ), Circle.smul_def, smul_eq_mul,
        ← TauCeti.exp_inner_mul_I_eq_fourierChar y ξ, Complex.ofReal_exp, Complex.ofReal_neg]
      have hexp :
          -(Complex.I * (⟪ξ, x - y⟫_ℝ : ℂ)) - ((‖x - y‖ ^ 2 / (2 * R) : ℝ) : ℂ) +
              Complex.I * (⟪ξ, x⟫_ℝ : ℂ) =
            -((‖x - y‖ ^ 2 / (2 * R) : ℝ) : ℂ) + (⟪y, ξ⟫_ℝ : ℂ) * Complex.I := by
        simp only [inner_sub_right, Complex.ofReal_sub]
        rw [real_inner_comm ξ y]
        ring
      calc
        Complex.exp (-(Complex.I * (⟪ξ, x - y⟫_ℝ : ℂ)) - ((‖x - y‖ ^ 2 / (2 * R) : ℝ) : ℂ)) *
            ((C_R : ℂ) * Complex.exp (Complex.I * (⟪ξ, x⟫_ℝ : ℂ)) *
              𝓕 gx ((2 * Real.pi)⁻¹ • ξ))
          = (C_R : ℂ) * Complex.exp (-(Complex.I * (⟪ξ, x - y⟫_ℝ : ℂ)) -
              ((‖x - y‖ ^ 2 / (2 * R) : ℝ) : ℂ) + Complex.I * (⟪ξ, x⟫_ℝ : ℂ)) *
              𝓕 gx ((2 * Real.pi)⁻¹ • ξ) := by
              rw [Complex.exp_add]; ring
        _ = (C_R : ℂ) * (Complex.exp (-((‖x - y‖ ^ 2 / (2 * R) : ℝ) : ℂ)) *
              Complex.exp ((⟪y, ξ⟫_ℝ : ℂ) * Complex.I)) *
              𝓕 gx ((2 * Real.pi)⁻¹ • ξ) := by
              rw [hexp, Complex.exp_add]
        _ = ((C_R : ℂ) * Complex.exp (-((‖x - y‖ ^ 2 / (2 * R) : ℝ) : ℂ))) *
              (Complex.exp ((⟪y, ξ⟫_ℝ : ℂ) * Complex.I) *
                𝓕 gx ((2 * Real.pi)⁻¹ • ξ)) := by ring
    have h_int_ξ :
        ∫ ξ : E, coherentState R x ξ y * rescaledFBITransform R f (x, ξ) =
          ((C_R : ℂ) * (Real.exp (-(‖x - y‖ ^ 2 / (2 * R))) : ℂ)) *
            ∫ ξ : E, 𝐞 ⟪(2 * Real.pi)⁻¹ • ξ, y⟫_ℝ • 𝓕 gx ((2 * Real.pi)⁻¹ • ξ) := by
      simp_rw [hintegrand]
      exact integral_const_mul _ _
    have hcov :
        ∫ ξ : E, 𝐞 ⟪(2 * Real.pi)⁻¹ • ξ, y⟫_ℝ • 𝓕 gx ((2 * Real.pi)⁻¹ • ξ) =
          ((2 * Real.pi : ℂ) ^ d) * gx y := by
      have hsm := Measure.integral_comp_smul_of_nonneg (μ := (volume : Measure E))
        (fun ζ : E ↦ 𝐞 ⟪ζ, y⟫_ℝ • 𝓕 gx ζ) (2 * Real.pi)⁻¹ (hR := by positivity)
      rw [hsm, ← Real.fourierInv_eq, hinv]
      simp only [d, inv_pow, inv_inv, real_smul]
      push_cast
      rfl
    rw [h_int_ξ, hcov]
    dsimp only [gx]
    have hexp_mul :
        (Real.exp (-(‖x - y‖ ^ 2 / (2 * R))) : ℂ) *
            (Real.exp (-(‖x - y‖ ^ 2 / (2 * R))) : ℂ) =
          (Real.exp (-R⁻¹ * ‖x - y‖ ^ 2) : ℂ) := by
      rw [← Complex.ofReal_mul, ← Real.exp_add]
      congr 2
      field_simp [hR.ne']
      ring
    calc
      (C_R : ℂ) * (Real.exp (-(‖x - y‖ ^ 2 / (2 * R))) : ℂ) *
          (((2 * Real.pi : ℂ) ^ d) * ((Real.exp (-(‖x - y‖ ^ 2 / (2 * R))) : ℂ) * f y))
        = (C_R : ℂ) * ((2 * Real.pi : ℂ) ^ d) *
            ((Real.exp (-(‖x - y‖ ^ 2 / (2 * R))) : ℂ) *
              (Real.exp (-(‖x - y‖ ^ 2 / (2 * R))) : ℂ)) * f y := by ring
      _ = (C_R : ℂ) * ((2 * Real.pi : ℂ) ^ d) *
            (Real.exp (-R⁻¹ * ‖x - y‖ ^ 2) : ℂ) * f y := by
          rw [hexp_mul]
  have hgauss_real :
      ∫ x : E, Real.exp (-R⁻¹ * ‖x - y‖ ^ 2) = (Real.pi * R) ^ ((d : ℝ) / 2) := by
    rw [(measurePreserving_sub_right (volume : Measure E) y).integral_comp
      (measurableEmbedding_subRight y) (fun x : E ↦ Real.exp (-R⁻¹ * ‖x‖ ^ 2))]
    rw [GaussianFourier.integral_rexp_neg_mul_sq_norm (inv_pos.mpr hR)]
    congr 1
    field_simp [hR.ne']
  have hgauss_complex :
      ∫ x : E, (Real.exp (-R⁻¹ * ‖x - y‖ ^ 2) : ℂ) =
        (((Real.pi * R) ^ ((d : ℝ) / 2) : ℝ) : ℂ) :=
    (integral_ofReal (𝕜 := ℂ) (f := fun x : E ↦ Real.exp (-R⁻¹ * ‖x - y‖ ^ 2))).trans
      (congrArg Complex.ofReal hgauss_real)
  calc
    rescaledFBIAdjoint R (rescaledFBITransform R f) y
      = (C_R : ℂ) * ∫ p : E × E, coherentState R p.1 p.2 y * rescaledFBITransform R f p :=
        rescaledFBIAdjoint_apply R (rescaledFBITransform R f) y
    _ = (C_R : ℂ) * ∫ x : E, ∫ ξ : E,
          coherentState R x ξ y * rescaledFBITransform R f (x, ξ) := by
        congr 1
        rw [Measure.volume_eq_prod]
        exact integral_prod _ hprod_int
    _ = (C_R : ℂ) * ∫ x : E, (C_R : ℂ) * ((2 * Real.pi : ℂ) ^ d) *
          (Real.exp (-R⁻¹ * ‖x - y‖ ^ 2) : ℂ) * f y := by
        congr 1
        exact integral_congr_ae hslice_eval
    _ = ((C_R : ℂ) * (C_R : ℂ) * ((2 * Real.pi : ℂ) ^ d)) *
          (∫ x : E, (Real.exp (-R⁻¹ * ‖x - y‖ ^ 2) : ℂ)) * f y := by
        have hpull :
            ∫ x : E, (C_R : ℂ) * ((2 * Real.pi : ℂ) ^ d) *
                (Real.exp (-R⁻¹ * ‖x - y‖ ^ 2) : ℂ) * f y =
              (C_R : ℂ) * ((2 * Real.pi : ℂ) ^ d) *
                ((∫ x : E, (Real.exp (-R⁻¹ * ‖x - y‖ ^ 2) : ℂ)) * f y) := by
          rw [integral_mul_const (f y) _, integral_const_mul, mul_assoc]
        rw [hpull]
        ring
    _ = ((C_R ^ 2 * (2 * Real.pi) ^ d * (Real.pi * R) ^ ((d : ℝ) / 2) : ℝ) : ℂ) * f y := by
        rw [hgauss_complex]
        push_cast
        ring
    _ = f y := by
        rw [fbiNormConst_sq_mul_plancherel d hR, Complex.ofReal_one, one_mul]

/-- Explicit Bargmann kernel evaluation of `T_R` on a coherent state `φ_{x₀,ξ₀}`:
`T_R φ_{x₀,ξ₀}(x, ξ) = (R / (4π))^{d/4} exp(i ⟪ξ + ξ₀, (x - x₀)/2⟫ - ‖x - x₀‖²/(4R) -`
`R‖ξ - ξ₀‖²/4)`. -/
theorem rescaledFBITransform_coherentState {R : ℝ} (hR : 0 < R) (x₀ ξ₀ x ξ : E) :
    rescaledFBITransform R (coherentState R x₀ ξ₀) (x, ξ) =
      (((R / (4 * Real.pi)) ^ ((Module.finrank ℝ E : ℝ) / 4) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (⟪ξ + ξ₀, (2 : ℝ)⁻¹ • (x - x₀)⟫_ℝ : ℂ) -
          ((‖x - x₀‖ ^ 2 / (4 * R) + R * ‖ξ - ξ₀‖ ^ 2 / 4 : ℝ) : ℂ)) := by
  set d := Module.finrank ℝ E
  set C_R := fbiNormConst d R
  let m : E := (2 : ℝ)⁻¹ • (x + x₀)
  let h : E := (2 : ℝ)⁻¹ • (x - x₀)
  have hm_add : x - m = h := by
    simp only [m, h]
    module
  have hm_sub : x₀ - m = -h := by
    simp only [m, h]
    module
  have hshift :
      ∫ y : E, conj (coherentState R x ξ y) * coherentState R x₀ ξ₀ y =
        ∫ v : E, conj (coherentState R x ξ (m + v)) * coherentState R x₀ ξ₀ (m + v) := by
    symm
    exact (measurePreserving_add_left (volume : Measure E) m).integral_comp
      (measurableEmbedding_addLeft m)
      (fun y : E ↦ conj (coherentState R x ξ y) * coherentState R x₀ ξ₀ y)
  have hintegrand (v : E) :
      conj (coherentState R x ξ (m + v)) * coherentState R x₀ ξ₀ (m + v) =
        Complex.exp (Complex.I * (⟪ξ + ξ₀, h⟫_ℝ : ℂ) - ((‖x - x₀‖ ^ 2 / (4 * R) : ℝ) : ℂ)) *
          Complex.exp (-((R⁻¹ : ℝ) : ℂ) * ((‖v‖ ^ 2 : ℝ) : ℂ) +
            (-Complex.I) * (⟪ξ - ξ₀, v⟫_ℝ : ℂ)) := by
    rw [conj_coherentState, coherentState_apply, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    have hx_eq : x - (m + v) = h - v := by rw [← hm_add]; abel
    have hx0_eq : x₀ - (m + v) = -h - v := by rw [← hm_sub]; abel
    rw [hx_eq, hx0_eq]
    have hquad :
        ‖h - v‖ ^ 2 / (2 * R) + ‖-h - v‖ ^ 2 / (2 * R) =
          ‖x - x₀‖ ^ 2 / (4 * R) + R⁻¹ * ‖v‖ ^ 2 := by
      have hneg : ‖-h - v‖ = ‖h + v‖ := by
        rw [show -h - v = -(h + v) by abel, norm_neg]
      rw [hneg, ← add_div]
      have hpar := parallelogram_law_with_norm ℝ h v
      have hnorm_h : ‖h‖ = (2 : ℝ)⁻¹ * ‖x - x₀‖ := by
        simp only [h, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ)⁻¹)]
      rw [add_comm (‖h - v‖ ^ 2), hpar, hnorm_h, mul_pow]
      field_simp [hR.ne']
      ring
    have hphase :
        ⟪ξ, h - v⟫_ℝ - ⟪ξ₀, -h - v⟫_ℝ = ⟪ξ + ξ₀, h⟫_ℝ - ⟪ξ - ξ₀, v⟫_ℝ := by
      simp only [inner_sub_right, inner_neg_right, inner_add_left, inner_sub_left]
      ring
    calc
      Complex.I * (⟪ξ, h - v⟫_ℝ : ℂ) - ((‖h - v‖ ^ 2 / (2 * R) : ℝ) : ℂ) +
          (-(Complex.I * (⟪ξ₀, -h - v⟫_ℝ : ℂ)) - ((‖-h - v‖ ^ 2 / (2 * R) : ℝ) : ℂ))
        = Complex.I * ((⟪ξ, h - v⟫_ℝ - ⟪ξ₀, -h - v⟫_ℝ : ℝ) : ℂ) -
            ((‖h - v‖ ^ 2 / (2 * R) + ‖-h - v‖ ^ 2 / (2 * R) : ℝ) : ℂ) := by
          push_cast; ring
      _ = Complex.I * ((⟪ξ + ξ₀, h⟫_ℝ - ⟪ξ - ξ₀, v⟫_ℝ : ℝ) : ℂ) -
            ((‖x - x₀‖ ^ 2 / (4 * R) + R⁻¹ * ‖v‖ ^ 2 : ℝ) : ℂ) := by
          rw [hphase, hquad]
      _ = Complex.I * (⟪ξ + ξ₀, h⟫_ℝ : ℂ) - ((‖x - x₀‖ ^ 2 / (4 * R) : ℝ) : ℂ) +
            (-((R⁻¹ : ℝ) : ℂ) * ((‖v‖ ^ 2 : ℝ) : ℂ) + (-Complex.I) * (⟪ξ - ξ₀, v⟫_ℝ : ℂ)) := by
          push_cast; ring
  have hgauss :
      ∫ v : E, Complex.exp (-((R⁻¹ : ℝ) : ℂ) * ((‖v‖ ^ 2 : ℝ) : ℂ) +
          (-Complex.I) * (⟪ξ - ξ₀, v⟫_ℝ : ℂ)) =
        (((Real.pi * R) ^ ((d : ℝ) / 2) : ℝ) : ℂ) *
          Complex.exp (-((R * ‖ξ - ξ₀‖ ^ 2 / 4 : ℝ) : ℂ)) := by
    have hval := GaussianFourier.integral_cexp_neg_mul_sq_norm_add
      (V := E) (b := ((R⁻¹ : ℝ) : ℂ)) (by simpa using inv_pos.mpr hR) (-Complex.I) (ξ - ξ₀)
    have hsimp : ∫ v : E, Complex.exp (-((R⁻¹ : ℝ) : ℂ) * ((‖v‖ ^ 2 : ℝ) : ℂ) +
        (-Complex.I) * (⟪ξ - ξ₀, v⟫_ℝ : ℂ)) =
        ((Real.pi : ℂ) / ((R⁻¹ : ℝ) : ℂ)) ^ ((d : ℝ) / 2 : ℂ) *
          Complex.exp ((-Complex.I) ^ 2 * ((‖ξ - ξ₀‖ ^ 2 : ℝ) : ℂ) / (4 * ((R⁻¹ : ℝ) : ℂ))) := by
      simpa [d] using hval
    rw [hsimp]
    congr 1
    · have hpiR : ((Real.pi : ℂ) / ((R⁻¹ : ℝ) : ℂ)) = ((Real.pi * R : ℝ) : ℂ) := by
        push_cast; rw [div_inv_eq_mul]
      have hexpC : ((d : ℝ) / 2 : ℂ) = (((d : ℝ) / 2 : ℝ) : ℂ) := by push_cast; rfl
      rw [hpiR, hexpC, ← Complex.ofReal_cpow (by positivity)]
    · congr 1
      have hI2 : (-Complex.I : ℂ) ^ 2 = -1 := by simp [Complex.I_sq]
      rw [hI2]
      push_cast
      field_simp [hR.ne']
  have hconst :
      C_R * (Real.pi * R) ^ ((d : ℝ) / 2) = (R / (4 * Real.pi)) ^ ((d : ℝ) / 4) := by
    have h1 : (Real.pi * R) ^ ((d : ℝ) / 2) =
        Real.pi ^ ((d : ℝ) / 2) * R ^ ((d : ℝ) / 2) :=
      Real.mul_rpow Real.pi_pos.le hR.le
    have h2 : (R / (4 * Real.pi)) ^ ((d : ℝ) / 4) =
        R ^ ((d : ℝ) / 4) * ((4 : ℝ) ^ (-(d : ℝ) / 4) * Real.pi ^ (-(d : ℝ) / 4)) := by
      rw [div_eq_mul_inv, Real.mul_rpow hR.le (by positivity),
        Real.inv_rpow (by positivity), Real.mul_rpow zero_le_four Real.pi_pos.le,
        mul_inv, ← Real.rpow_neg zero_le_four, ← Real.rpow_neg Real.pi_pos.le]
      congr 1
      have hd4 : -((d : ℝ) / 4) = -(d : ℝ) / 4 := by ring
      rw [hd4]
    have hRpow : R ^ (-(d : ℝ) / 4) * R ^ ((d : ℝ) / 2) = R ^ ((d : ℝ) / 4) := by
      rw [← Real.rpow_add hR]
      congr 1; ring
    have h2pow : (2 : ℝ) ^ (-(d : ℝ) / 2) = (4 : ℝ) ^ (-(d : ℝ) / 4) := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast 2 2,
        ← Real.rpow_mul zero_le_two]
      congr 1; ring
    have hpipow :
        Real.pi ^ (-3 * (d : ℝ) / 4) * Real.pi ^ ((d : ℝ) / 2) = Real.pi ^ (-(d : ℝ) / 4) := by
      rw [← Real.rpow_add Real.pi_pos]
      congr 1; ring
    calc
      C_R * (Real.pi * R) ^ ((d : ℝ) / 2)
        = (R ^ (-(d : ℝ) / 4) * (2 : ℝ) ^ (-(d : ℝ) / 2) * Real.pi ^ (-3 * (d : ℝ) / 4)) *
            (Real.pi ^ ((d : ℝ) / 2) * R ^ ((d : ℝ) / 2)) := by
          dsimp only [C_R]; rw [fbiNormConst_apply, h1]
      _ = (R ^ (-(d : ℝ) / 4) * R ^ ((d : ℝ) / 2)) * (2 : ℝ) ^ (-(d : ℝ) / 2) *
            (Real.pi ^ (-3 * (d : ℝ) / 4) * Real.pi ^ ((d : ℝ) / 2)) := by ring
      _ = R ^ ((d : ℝ) / 4) * ((4 : ℝ) ^ (-(d : ℝ) / 4) * Real.pi ^ (-(d : ℝ) / 4)) := by
          rw [hRpow, h2pow, hpipow]; ring
      _ = (R / (4 * Real.pi)) ^ ((d : ℝ) / 4) := h2.symm
  rw [rescaledFBITransform_apply, hshift]
  simp_rw [hintegrand]
  rw [integral_const_mul, hgauss]
  calc
    (C_R : ℂ) * (Complex.exp (Complex.I * (⟪ξ + ξ₀, h⟫_ℝ : ℂ) -
        ((‖x - x₀‖ ^ 2 / (4 * R) : ℝ) : ℂ)) *
        ((((Real.pi * R) ^ ((d : ℝ) / 2) : ℝ) : ℂ) *
          Complex.exp (-((R * ‖ξ - ξ₀‖ ^ 2 / 4 : ℝ) : ℂ))))
      = ((C_R * (Real.pi * R) ^ ((d : ℝ) / 2) : ℝ) : ℂ) *
          (Complex.exp (Complex.I * (⟪ξ + ξ₀, h⟫_ℝ : ℂ) -
            ((‖x - x₀‖ ^ 2 / (4 * R) : ℝ) : ℂ)) *
            Complex.exp (-((R * ‖ξ - ξ₀‖ ^ 2 / 4 : ℝ) : ℂ))) := by
        push_cast; ring
    _ = (((R / (4 * Real.pi)) ^ ((d : ℝ) / 4) : ℝ) : ℂ) *
          Complex.exp (Complex.I * (⟪ξ + ξ₀, (2 : ℝ)⁻¹ • (x - x₀)⟫_ℝ : ℂ) -
            ((‖x - x₀‖ ^ 2 / (4 * R) + R * ‖ξ - ξ₀‖ ^ 2 / 4 : ℝ) : ℂ)) := by
        rw [hconst, ← Complex.exp_add]
        congr 2
        push_cast
        ring

/-- Gaussian decay of the Bargmann coherent-state overlap in terms of the rescaled phase-space
distance `Microlocal.phaseSpaceDist`:
`‖T_R φ_{x₀,ξ₀}(x, ξ)‖ ≤ (R / (4π))^{d/4} exp (-phaseSpaceDist R (x, ξ) (x₀, ξ₀)² / 8)`. -/
theorem norm_rescaledFBITransform_coherentState_le {R : ℝ} (hR : 0 < R) (x₀ ξ₀ x ξ : E) :
    ‖rescaledFBITransform R (coherentState R x₀ ξ₀) (x, ξ)‖ ≤
      (R / (4 * Real.pi)) ^ ((Module.finrank ℝ E : ℝ) / 4) *
        Real.exp (-(Microlocal.phaseSpaceDist R (x, ξ) (x₀, ξ₀) ^ 2 / 8)) := by
  rw [rescaledFBITransform_coherentState hR, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (by positivity)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [Complex.norm_exp]
  simp only [sub_re, mul_re, Complex.I_re, Complex.ofReal_re, zero_mul, Complex.I_im,
    Complex.ofReal_im, mul_zero, sub_self, zero_sub]
  refine Real.exp_le_exp.mpr ?_
  have hdist :
      Microlocal.phaseSpaceDist R (x, ξ) (x₀, ξ₀) ^ 2 ≤
        2 * (R⁻¹ * ‖x - x₀‖ ^ 2 + R * ‖ξ - ξ₀‖ ^ 2) := by
    rw [Microlocal.phaseSpaceDist_apply]
    set a := (Real.sqrt R)⁻¹ * ‖x - x₀‖
    set b := Real.sqrt R * ‖ξ - ξ₀‖
    have ha : a ^ 2 = R⁻¹ * ‖x - x₀‖ ^ 2 := by
      dsimp only [a]
      rw [mul_pow, inv_pow, Real.sq_sqrt hR.le]
    have hb : b ^ 2 = R * ‖ξ - ξ₀‖ ^ 2 := by
      dsimp only [b]
      rw [mul_pow, Real.sq_sqrt hR.le]
    rw [← ha, ← hb]
    nlinarith [sq_nonneg (a - b)]
  have hquad :
      ‖x - x₀‖ ^ 2 / (4 * R) + R * ‖ξ - ξ₀‖ ^ 2 / 4 =
        (R⁻¹ * ‖x - x₀‖ ^ 2 + R * ‖ξ - ξ₀‖ ^ 2) / 4 := by
    field_simp [hR.ne']
  linarith

end FBITransform

end Microlocal

end

end

