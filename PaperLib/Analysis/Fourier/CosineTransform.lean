module

public import Mathlib.Analysis.Fourier.Inversion
public import TauCeti.Analysis.Fourier.Decay

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

/-!
# One-Dimensional Fourier Cosine Transform, Inversion, and $C^2_c$ Regularity

This module develops the physics-normalized one-dimensional Fourier transform
(`MeasureTheory.fourierPhys1D`, `MeasureTheory.fourierPhysInv1D`), the normalized complex and real
Fourier cosine transforms (`MeasureTheory.fourierCosineTransformC`,
`MeasureTheory.fourierCosineTransform`), the even-extension bridge to the 1D Fourier transform,
pointwise Fourier cosine inversion on `[0, ∞)`, $C^2_c$ decay and integrability criteria, and
explicit Gaussian, smooth-bump, and endpoint-sharpness witnesses.

## Main declarations

* **Physics-normalized 1D Fourier transform** (`namespace MeasureTheory`):
  `MeasureTheory.fourierPhys1D`, `MeasureTheory.fourierPhysInv1D`,
  `MeasureTheory.fourierPhys1D_def`, `MeasureTheory.fourierPhysInv1D_def`,
  `MeasureTheory.fourierPhys1D_zero`, `MeasureTheory.fourierPhysInv1D_zero`,
  `MeasureTheory.fourierPhys1D_smul`, `MeasureTheory.fourierPhysInv1D_smul`,
  `MeasureTheory.fourierPhys1D_add`, `MeasureTheory.fourierPhysInv1D_add`,
  `MeasureTheory.fourierPhys1D_eq_fourier`, `MeasureTheory.fourier_eq_fourierPhys1D`,
  `MeasureTheory.fourierPhysInv1D_eq_fourierInv`, `MeasureTheory.fourierInv_eq_fourierPhysInv1D`,
  `MeasureTheory.fourierPhysInv1D_eq_fourierPhys1D_neg`,
  `MeasureTheory.norm_fourierPhys1D_le`, `MeasureTheory.continuous_fourierPhys1D`,
  `MeasureTheory.continuous_fourierPhysInv1D`, `MeasureTheory.fourierPhysInv1D_fourierPhys1D`.
* **Normalized complex and real Fourier cosine transforms**:
  `MeasureTheory.fourierCosineTransformC`, `MeasureTheory.fourierCosineTransform`,
  `MeasureTheory.fourierCosineTransformC_def`, `MeasureTheory.fourierCosineTransform_def`,
  `MeasureTheory.ofReal_fourierCosineTransform`,
  `MeasureTheory.fourierCosineTransformC_zero`, `MeasureTheory.fourierCosineTransform_zero`,
  `MeasureTheory.fourierCosineTransformC_neg_arg`, `MeasureTheory.fourierCosineTransform_neg_arg`,
  `MeasureTheory.fourierCosineTransformC_smul`, `MeasureTheory.fourierCosineTransform_smul`,
  `MeasureTheory.fourierCosineTransformC_add`, `MeasureTheory.fourierCosineTransform_add`,
  `MeasureTheory.norm_fourierCosineTransformC_le`, `MeasureTheory.abs_fourierCosineTransform_le`,
  `MeasureTheory.continuous_fourierCosineTransformC`,
  `MeasureTheory.continuous_fourierCosineTransform`.
* **Even extension bridge and cosine inversion**:
  `MeasureTheory.integrable_evenAbs_iff`, `MeasureTheory.integrable_evenAbs`,
  `MeasureTheory.fourierPhys1D_evenAbs`, `MeasureTheory.fourierCosineTransformC_inversion`,
  `MeasureTheory.fourierCosineTransform_inversion`, `MeasureTheory.rawCosineTransformC_inversion`.
* **$C^2_c$ integrability helpers**:
  `MeasureTheory.integrable_fourierPhys1D_of_contDiff`,
  `MeasureTheory.contDiff_evenAbs_of_vanish_near_zero`,
  `MeasureTheory.hasCompactSupport_evenAbs`,
  `MeasureTheory.integrableOn_fourierCosineTransformC_of_contDiff`,
  `MeasureTheory.integrableOn_fourierCosineTransform_of_contDiff`.
* **Witnesses**:
  `MeasureTheory.fourierPhys1D_gaussian`, `MeasureTheory.fourierCosineTransformC_gaussian`,
  `MeasureTheory.fourierCosineTransform_gaussian`,
  `MeasureTheory.exists_nonzero_fourierCosineTransform_fixedPoint`,
  `MeasureTheory.exists_contDiff_compactSupport_fourierCosineTransformC_inversion`,
  `MeasureTheory.exists_continuousOn_Ioi_not_fourierCosineTransform_inversion_zero`.
-/

noncomputable section

open MeasureTheory Filter Set Topology
open scoped Real FourierTransform

namespace MeasureTheory

private lemma two_pi_ne_zero_real : (2 * π : ℝ) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero

private lemma two_pi_ne_zero_complex : (2 * (π : ℂ)) ≠ 0 :=
  mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)

private lemma integrable_cexp_mul_of_integrable {f : ℝ → ℂ} (hf : Integrable f) (c : ℝ) :
    Integrable (fun x : ℝ ↦ Complex.exp (Complex.I * ((c * x : ℝ) : ℂ)) * f x) := by
  have hcont : Continuous fun x : ℝ ↦ Complex.exp (Complex.I * ((c * x : ℝ) : ℂ)) := by fun_prop
  refine Integrable.bdd_mul (c := 1) hf hcont.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  rw [show Complex.I * ((c * x : ℝ) : ℂ) = ((c * x : ℝ) : ℂ) * Complex.I by ring,
    Complex.norm_exp_ofReal_mul_I]

/-! ### Section 1: Physics-normalized 1D Fourier transform and inversion -/

section FourierPhys1D

variable (f F : ℝ → ℂ) (ξ x : ℝ)

/-- Physics-normalized 1D Fourier transform `∫ x, exp (-i * x * ξ) * f x`. -/
@[expose] public def fourierPhys1D : ℂ :=
  ∫ x : ℝ, Complex.exp (-Complex.I * ((x * ξ : ℝ) : ℂ)) * f x

/-- Unfolding identity for `fourierPhys1D`. -/
public theorem fourierPhys1D_def :
    fourierPhys1D f ξ = ∫ x : ℝ, Complex.exp (-Complex.I * ((x * ξ : ℝ) : ℂ)) * f x := rfl

/-- Physics-normalized 1D inverse Fourier transform `(2π)⁻¹ * ∫ ξ, exp (i * x * ξ) * F ξ`. -/
@[expose] public def fourierPhysInv1D : ℂ :=
  (2 * (π : ℂ))⁻¹ * ∫ ξ : ℝ, Complex.exp (Complex.I * ((x * ξ : ℝ) : ℂ)) * F ξ

/-- Unfolding identity for `fourierPhysInv1D`. -/
public theorem fourierPhysInv1D_def :
    fourierPhysInv1D F x =
      (2 * (π : ℂ))⁻¹ * ∫ ξ : ℝ, Complex.exp (Complex.I * ((x * ξ : ℝ) : ℂ)) * F ξ := rfl

@[simp] public theorem fourierPhys1D_zero : fourierPhys1D 0 ξ = 0 := by simp [fourierPhys1D_def]

@[simp] public theorem fourierPhysInv1D_zero : fourierPhysInv1D 0 x = 0 := by
  simp [fourierPhysInv1D_def]

/-- Scalar homogeneity of `fourierPhys1D`. -/
public theorem fourierPhys1D_smul (c : ℂ) : fourierPhys1D (c • f) ξ = c * fourierPhys1D f ξ := by
  rw [fourierPhys1D_def, fourierPhys1D_def, ← integral_const_mul]
  congr 1 with y
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

/-- Additivity of `fourierPhys1D` on integrable functions. -/
public theorem fourierPhys1D_add {f g : ℝ → ℂ} (hf : Integrable f) (hg : Integrable g) (ξ : ℝ) :
    fourierPhys1D (f + g) ξ = fourierPhys1D f ξ + fourierPhys1D g ξ := by
  rw [fourierPhys1D_def, fourierPhys1D_def, fourierPhys1D_def]
  have hf' : Integrable (fun y : ℝ ↦ Complex.exp (-Complex.I * ((y * ξ : ℝ) : ℂ)) * f y) :=
    (integrable_cexp_mul_of_integrable hf (-ξ)).congr
      (.of_forall fun y ↦ by dsimp only; congr 2; push_cast; ring)
  have hg' : Integrable (fun y : ℝ ↦ Complex.exp (-Complex.I * ((y * ξ : ℝ) : ℂ)) * g y) :=
    (integrable_cexp_mul_of_integrable hg (-ξ)).congr
      (.of_forall fun y ↦ by dsimp only; congr 2; push_cast; ring)
  rw [← integral_add hf' hg']
  congr 1 with y
  simp only [Pi.add_apply, mul_add]

/-- Bridge from physics-normalized `fourierPhys1D` to Mathlib's `𝓕`. -/
public theorem fourierPhys1D_eq_fourier : fourierPhys1D f ξ = 𝓕 f ((2 * π)⁻¹ * ξ) := by
  rw [fourierPhys1D_def, Real.fourier_real_eq_integral_exp_smul]
  congr 1 with y
  rw [smul_eq_mul]
  have hreal : -2 * π * y * ((2 * π)⁻¹ * ξ) = -(y * ξ) := by
    field_simp [two_pi_ne_zero_real]
  rw [hreal]
  congr 2
  push_cast
  ring

/-- Bridge from Mathlib's `𝓕` to physics-normalized `fourierPhys1D`. -/
public theorem fourier_eq_fourierPhys1D : 𝓕 f ξ = fourierPhys1D f (2 * π * ξ) := by
  rw [fourierPhys1D_eq_fourier, inv_mul_cancel_left₀ two_pi_ne_zero_real]

/-- Bridge from physics-normalized `fourierPhysInv1D` to Mathlib's `𝓕⁻`. -/
public theorem fourierPhysInv1D_eq_fourierInv :
    fourierPhysInv1D F x = (2 * (π : ℂ))⁻¹ * 𝓕⁻ F ((2 * π)⁻¹ * x) := by
  rw [fourierPhysInv1D_def, Real.fourierInv_eq']
  congr 2
  ext η
  rw [smul_eq_mul, RCLike.inner_apply, conj_trivial]
  have hreal : 2 * π * (((2 * π)⁻¹ * x) * η) = x * η := by
    field_simp [two_pi_ne_zero_real]
  rw [hreal]
  congr 2
  push_cast
  ring

/-- Bridge from Mathlib's `𝓕⁻` to physics-normalized `fourierPhysInv1D`. -/
public theorem fourierInv_eq_fourierPhysInv1D :
    𝓕⁻ F x = 2 * (π : ℂ) * fourierPhysInv1D F (2 * π * x) := by
  rw [fourierPhysInv1D_eq_fourierInv, inv_mul_cancel_left₀ two_pi_ne_zero_real,
    mul_inv_cancel_left₀ two_pi_ne_zero_complex]

/-- Relation between `fourierPhysInv1D` and `fourierPhys1D` at the negated argument. -/
public theorem fourierPhysInv1D_eq_fourierPhys1D_neg :
    fourierPhysInv1D F x = (2 * (π : ℂ))⁻¹ * fourierPhys1D F (-x) := by
  rw [fourierPhysInv1D_eq_fourierInv, fourierPhys1D_eq_fourier, mul_neg,
    Real.fourierInv_eq_fourier_neg]

/-- Scalar homogeneity of `fourierPhysInv1D`. -/
public theorem fourierPhysInv1D_smul (c : ℂ) :
    fourierPhysInv1D (c • F) x = c * fourierPhysInv1D F x := by
  rw [fourierPhysInv1D_eq_fourierPhys1D_neg, fourierPhysInv1D_eq_fourierPhys1D_neg,
    fourierPhys1D_smul]
  ring

/-- Additivity of `fourierPhysInv1D` on integrable functions. -/
public theorem fourierPhysInv1D_add {F G : ℝ → ℂ} (hF : Integrable F) (hG : Integrable G)
    (x : ℝ) :
    fourierPhysInv1D (F + G) x = fourierPhysInv1D F x + fourierPhysInv1D G x := by
  rw [fourierPhysInv1D_eq_fourierPhys1D_neg, fourierPhysInv1D_eq_fourierPhys1D_neg,
    fourierPhysInv1D_eq_fourierPhys1D_neg, fourierPhys1D_add hF hG, mul_add]

/-- Uniform `L∞` bound `‖fourierPhys1D f ξ‖ ≤ ∫ x, ‖f x‖`. -/
public theorem norm_fourierPhys1D_le : ‖fourierPhys1D f ξ‖ ≤ ∫ y : ℝ, ‖f y‖ := by
  rw [fourierPhys1D_eq_fourier]
  exact Real.norm_fourier_le_integral_norm f _

/-- Continuity of `fourierPhys1D f` for `f ∈ L¹(ℝ)`. -/
public theorem continuous_fourierPhys1D {f : ℝ → ℂ} (hf : Integrable f) :
    Continuous (fourierPhys1D f) := by
  have hcont : Continuous (𝓕 f) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (innerSL ℝ).continuous₂ hf
  have heq : fourierPhys1D f = fun ξ ↦ 𝓕 f ((2 * π)⁻¹ * ξ) :=
    funext (fourierPhys1D_eq_fourier f)
  rw [heq]
  exact hcont.comp (continuous_const.mul continuous_id)

/-- Continuity of `fourierPhysInv1D F` for `F ∈ L¹(ℝ)`. -/
public theorem continuous_fourierPhysInv1D {F : ℝ → ℂ} (hF : Integrable F) :
    Continuous (fourierPhysInv1D F) := by
  have heq : fourierPhysInv1D F = fun x ↦ (2 * (π : ℂ))⁻¹ * fourierPhys1D F (-x) :=
    funext (fourierPhysInv1D_eq_fourierPhys1D_neg F)
  rw [heq]
  exact continuous_const.mul ((continuous_fourierPhys1D hF).comp continuous_neg)

/-- **Pointwise 1D Fourier inversion** in physics normalization via
`Continuous.fourierInv_fourier_eq`. -/
public theorem fourierPhysInv1D_fourierPhys1D {f : ℝ → ℂ} (hf_cont : Continuous f)
    (hf_int : Integrable f) (hhat_int : Integrable (fourierPhys1D f)) (x : ℝ) :
    fourierPhysInv1D (fourierPhys1D f) x = f x := by
  have hF_int : Integrable (𝓕 f) := by
    have hFeq : 𝓕 f = fun η : ℝ ↦ fourierPhys1D f (2 * π * η) :=
      funext (fourier_eq_fourierPhys1D f)
    rw [hFeq]
    exact hhat_int.comp_mul_left' two_pi_ne_zero_real
  have hinv : 𝓕⁻ (𝓕 f) x = f x := congrFun (hf_cont.fourierInv_fourier_eq hf_int hF_int) x
  have hcov := Measure.integral_comp_mul_left
    (fun ξ : ℝ ↦ Complex.exp (Complex.I * ((x * ξ : ℝ) : ℂ)) * fourierPhys1D f ξ) (2 * π)
  have h2pi_pos : (0 : ℝ) < 2 * π := by positivity
  rw [abs_of_pos (inv_pos.mpr h2pi_pos), Complex.real_smul] at hcov
  have hintegral :
      (∫ y : ℝ, Complex.exp (Complex.I * ((x * y : ℝ) : ℂ)) * fourierPhys1D f y) =
        2 * (π : ℂ) *
          ∫ η : ℝ, Complex.exp (Complex.I * ((x * (2 * π * η) : ℝ) : ℂ)) *
            fourierPhys1D f (2 * π * η) := by
    have hmul := congrArg ((2 * (π : ℂ)) * ·) hcov
    rw [← mul_assoc, show (2 * (π : ℂ)) * (((2 * π)⁻¹ : ℝ) : ℂ) = 1 by
      push_cast; exact mul_inv_cancel₀ two_pi_ne_zero_complex, one_mul] at hmul
    exact hmul.symm
  rw [fourierPhysInv1D_def, hintegral, ← mul_assoc, inv_mul_cancel₀ two_pi_ne_zero_complex, one_mul]
  refine Eq.trans ?_ hinv
  rw [Real.fourierInv_eq']
  congr 1 with η
  rw [fourier_eq_fourierPhys1D, smul_eq_mul, RCLike.inner_apply, conj_trivial]
  congr 2
  push_cast
  ring

end FourierPhys1D

/-! ### Section 2: Fourier cosine transform and even-extension bridge -/

section CosineTransform

/-- Complex normalized Fourier cosine transform
`√(2 / π) * ∫ x in Ioi 0, cos (x * ξ) * f x`. -/
def fourierCosineTransformC (f : ℝ → ℂ) (ξ : ℝ) : ℂ :=
  ((Real.sqrt (2 / π) : ℝ) : ℂ) * ∫ x in Ioi (0 : ℝ), (Real.cos (x * ξ) : ℂ) * f x

/-- Unfolding identity for `fourierCosineTransformC`. -/
theorem fourierCosineTransformC_def (f : ℝ → ℂ) (ξ : ℝ) :
    fourierCosineTransformC f ξ =
      ((Real.sqrt (2 / π) : ℝ) : ℂ) * ∫ x in Ioi (0 : ℝ), (Real.cos (x * ξ) : ℂ) * f x := rfl

/-- Real normalized Fourier cosine transform
`√(2 / π) * ∫ x in Ioi 0, cos (x * ξ) * f x`. -/
def fourierCosineTransform (f : ℝ → ℝ) (ξ : ℝ) : ℝ :=
  Real.sqrt (2 / π) * ∫ x in Ioi (0 : ℝ), Real.cos (x * ξ) * f x

/-- Unfolding identity for `fourierCosineTransform`. -/
theorem fourierCosineTransform_def (f : ℝ → ℝ) (ξ : ℝ) :
    fourierCosineTransform f ξ =
      Real.sqrt (2 / π) * ∫ x in Ioi (0 : ℝ), Real.cos (x * ξ) * f x := rfl

/-- Compatibility of `fourierCosineTransform` with coercion `ℝ → ℂ`. -/
theorem ofReal_fourierCosineTransform (f : ℝ → ℝ) (ξ : ℝ) :
    ((fourierCosineTransform f ξ : ℝ) : ℂ) =
      fourierCosineTransformC (fun x : ℝ ↦ (f x : ℂ)) ξ := by
  rw [fourierCosineTransform_def, fourierCosineTransformC_def, Complex.ofReal_mul]
  congr 1
  simp_rw [← Complex.ofReal_mul]
  rw [integral_complex_ofReal]

@[simp] theorem fourierCosineTransformC_zero (ξ : ℝ) :
    fourierCosineTransformC 0 ξ = 0 := by
  simp [fourierCosineTransformC_def]

@[simp] theorem fourierCosineTransform_zero (ξ : ℝ) :
    fourierCosineTransform 0 ξ = 0 := by
  simp [fourierCosineTransform_def]

/-- Evenness of `fourierCosineTransformC` in the frequency argument. -/
theorem fourierCosineTransformC_neg_arg (f : ℝ → ℂ) (ξ : ℝ) :
    fourierCosineTransformC f (-ξ) = fourierCosineTransformC f ξ := by
  simp only [fourierCosineTransformC_def, mul_neg, Real.cos_neg]

/-- Evenness of `fourierCosineTransform` in the frequency argument. -/
theorem fourierCosineTransform_neg_arg (f : ℝ → ℝ) (ξ : ℝ) :
    fourierCosineTransform f (-ξ) = fourierCosineTransform f ξ := by
  simp only [fourierCosineTransform_def, mul_neg, Real.cos_neg]

/-- Scalar homogeneity of `fourierCosineTransformC`. -/
theorem fourierCosineTransformC_smul (c : ℂ) (f : ℝ → ℂ) (ξ : ℝ) :
    fourierCosineTransformC (c • f) ξ = c * fourierCosineTransformC f ξ := by
  rw [fourierCosineTransformC_def, fourierCosineTransformC_def]
  have heq : (fun x : ℝ ↦ (Real.cos (x * ξ) : ℂ) * (c • f) x) =
      fun x : ℝ ↦ c * ((Real.cos (x * ξ) : ℂ) * f x) := by
    ext x
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  rw [heq, integral_const_mul]
  ring

/-- Scalar homogeneity of `fourierCosineTransform`. -/
theorem fourierCosineTransform_smul (c : ℝ) (f : ℝ → ℝ) (ξ : ℝ) :
    fourierCosineTransform (c • f) ξ = c * fourierCosineTransform f ξ := by
  rw [fourierCosineTransform_def, fourierCosineTransform_def]
  have heq : (fun x : ℝ ↦ Real.cos (x * ξ) * (c • f) x) =
      fun x : ℝ ↦ c * (Real.cos (x * ξ) * f x) := by
    ext x
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  rw [heq, integral_const_mul]
  ring

private lemma integrableOn_cos_mulC {f : ℝ → ℂ} (hf : IntegrableOn f (Ioi (0 : ℝ))) (ξ : ℝ) :
    IntegrableOn (fun x : ℝ ↦ (Real.cos (x * ξ) : ℂ) * f x) (Ioi (0 : ℝ)) := by
  have hcont : Continuous fun x : ℝ ↦ (Real.cos (x * ξ) : ℂ) := by fun_prop
  refine Integrable.bdd_mul (c := 1) hf hcont.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  rw [Complex.norm_real, Real.norm_eq_abs]
  exact Real.abs_cos_le_one _

private lemma integrableOn_cos_mul {f : ℝ → ℝ} (hf : IntegrableOn f (Ioi (0 : ℝ))) (ξ : ℝ) :
    IntegrableOn (fun x : ℝ ↦ Real.cos (x * ξ) * f x) (Ioi (0 : ℝ)) := by
  have hcont : Continuous fun x : ℝ ↦ Real.cos (x * ξ) := by fun_prop
  refine Integrable.bdd_mul (c := 1) hf hcont.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs]
  exact Real.abs_cos_le_one _

/-- Additivity of `fourierCosineTransformC` on `L¹(0, ∞)`. -/
theorem fourierCosineTransformC_add {f g : ℝ → ℂ} (hf : IntegrableOn f (Ioi (0 : ℝ)))
    (hg : IntegrableOn g (Ioi (0 : ℝ))) (ξ : ℝ) :
    fourierCosineTransformC (f + g) ξ =
      fourierCosineTransformC f ξ + fourierCosineTransformC g ξ := by
  rw [fourierCosineTransformC_def, fourierCosineTransformC_def, fourierCosineTransformC_def,
    ← mul_add, ← integral_add (integrableOn_cos_mulC hf ξ) (integrableOn_cos_mulC hg ξ)]
  congr 2 with x
  simp only [Pi.add_apply, mul_add]

/-- Additivity of `fourierCosineTransform` on `L¹(0, ∞)`. -/
theorem fourierCosineTransform_add {f g : ℝ → ℝ} (hf : IntegrableOn f (Ioi (0 : ℝ)))
    (hg : IntegrableOn g (Ioi (0 : ℝ))) (ξ : ℝ) :
    fourierCosineTransform (f + g) ξ =
      fourierCosineTransform f ξ + fourierCosineTransform g ξ := by
  rw [fourierCosineTransform_def, fourierCosineTransform_def, fourierCosineTransform_def,
    ← mul_add, ← integral_add (integrableOn_cos_mul hf ξ) (integrableOn_cos_mul hg ξ)]
  congr 2 with x
  simp only [Pi.add_apply, mul_add]

/-- Uniform `L∞` bound for `fourierCosineTransformC` on `L¹(0, ∞)`. -/
theorem norm_fourierCosineTransformC_le {f : ℝ → ℂ} (hf : IntegrableOn f (Ioi (0 : ℝ))) (ξ : ℝ) :
    ‖fourierCosineTransformC f ξ‖ ≤ Real.sqrt (2 / π) * ∫ x in Ioi (0 : ℝ), ‖f x‖ := by
  rw [fourierCosineTransformC_def, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _)]
  gcongr
  refine (norm_integral_le_integral_norm _).trans ?_
  refine integral_mono (integrableOn_cos_mulC hf ξ).norm hf.norm fun x ↦ ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_cos_le_one _)

/-- Uniform `L∞` bound for `fourierCosineTransform` on `L¹(0, ∞)`. -/
theorem abs_fourierCosineTransform_le {f : ℝ → ℝ} (hf : IntegrableOn f (Ioi (0 : ℝ))) (ξ : ℝ) :
    |fourierCosineTransform f ξ| ≤ Real.sqrt (2 / π) * ∫ x in Ioi (0 : ℝ), |f x| := by
  have hfc : IntegrableOn (fun x : ℝ ↦ (f x : ℂ)) (Ioi (0 : ℝ)) :=
    Complex.ofRealCLM.integrable_comp hf
  have hc := norm_fourierCosineTransformC_le hfc ξ
  simpa only [← ofReal_fourierCosineTransform, Complex.norm_real, Real.norm_eq_abs] using hc

/-- Continuity of `fourierCosineTransformC f` for `f ∈ L¹(0, ∞)`. -/
theorem continuous_fourierCosineTransformC {f : ℝ → ℂ} (hf : IntegrableOn f (Ioi (0 : ℝ))) :
    Continuous (fourierCosineTransformC f) := by
  have heq : fourierCosineTransformC f = fun ξ ↦
      ((Real.sqrt (2 / π) : ℝ) : ℂ) * ∫ x in Ioi (0 : ℝ), (Real.cos (x * ξ) : ℂ) * f x := rfl
  rw [heq]
  refine continuous_const.mul (continuous_of_dominated (bound := fun x : ℝ ↦ ‖f x‖)
    (fun ξ ↦ (integrableOn_cos_mulC hf ξ).aestronglyMeasurable) (fun ξ ↦ ae_of_all _ fun x ↦ ?_)
    hf.norm (ae_of_all _ fun x ↦ ?_))
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_cos_le_one _)
  · exact (Complex.continuous_ofReal.comp
      (Real.continuous_cos.comp (continuous_const.mul continuous_id))).mul continuous_const

/-- Continuity of `fourierCosineTransform f` for `f ∈ L¹(0, ∞)`. -/
theorem continuous_fourierCosineTransform {f : ℝ → ℝ} (hf : IntegrableOn f (Ioi (0 : ℝ))) :
    Continuous (fourierCosineTransform f) := by
  have hc := continuous_fourierCosineTransformC (Complex.ofRealCLM.integrable_comp hf)
  have heq : fourierCosineTransform f = fun ξ : ℝ ↦
      (fourierCosineTransformC (fun x : ℝ ↦ (f x : ℂ)) ξ).re := by
    ext ξ
    rw [← ofReal_fourierCosineTransform, Complex.ofReal_re]
  rw [heq]
  exact Complex.continuous_re.comp hc

/-- A function `x ↦ f |x|` is integrable on `ℝ` if and only if `f` is integrable on `(0, ∞)`. -/
theorem integrable_evenAbs_iff {E : Type*} [NormedAddCommGroup E] (f : ℝ → E) :
    Integrable (fun x : ℝ ↦ f |x|) ↔ IntegrableOn f (Ioi (0 : ℝ)) := by
  constructor
  · intro h
    refine h.integrableOn.congr_fun (fun x (hx : 0 < x) ↦ ?_) measurableSet_Ioi
    dsimp only
    rw [abs_of_pos hx]
  · intro hf
    rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ)), integrableOn_union]
    refine ⟨?_, hf.congr_fun (fun x (hx : 0 < x) ↦ ?_) measurableSet_Ioi⟩
    · rw [integrableOn_Iic_iff_integrableOn_Iio]
      have hneg : IntegrableOn (fun x : ℝ ↦ f (-x)) (Iio (0 : ℝ)) := by
        rw [← (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
          (Homeomorph.neg ℝ).measurableEmbedding]
        simpa [Function.comp_def] using hf
      refine hneg.congr_fun (fun x (hx : x < 0) ↦ ?_) measurableSet_Iio
      dsimp only
      rw [abs_of_neg hx]
    · rw [abs_of_pos hx]

/-- Even extension of an `L¹(0, ∞)` function is `L¹(ℝ)`. -/
theorem integrable_evenAbs {E : Type*} [NormedAddCommGroup E] {f : ℝ → E}
    (hf : IntegrableOn f (Ioi (0 : ℝ))) :
    Integrable (fun x : ℝ ↦ f |x|) :=
  (integrable_evenAbs_iff f).mpr hf

/-- **Even-extension bridge**: if `f ∈ L¹(0, ∞)`, then `x ↦ f |x|` is integrable on `ℝ` and
`fourierPhys1D (fun x ↦ f |x|) ξ = √(2π) * fourierCosineTransformC f ξ`. -/
theorem fourierPhys1D_evenAbs {f : ℝ → ℂ} (hf : IntegrableOn f (Ioi (0 : ℝ))) (ξ : ℝ) :
    Integrable (fun x : ℝ ↦ f |x|) ∧
      fourierPhys1D (fun x : ℝ ↦ f |x|) ξ =
        ((Real.sqrt (2 * π) : ℝ) : ℂ) * fourierCosineTransformC f ξ := by
  have hint_abs : Integrable (fun x : ℝ ↦ f |x|) := integrable_evenAbs hf
  refine ⟨hint_abs, ?_⟩
  let g : ℝ → ℂ := fun x : ℝ ↦ Complex.exp (-Complex.I * ((x * ξ : ℝ) : ℂ)) * f |x|
  have hg : Integrable g :=
    (integrable_cexp_mul_of_integrable hint_abs (-ξ)).congr
      (.of_forall fun x ↦ by dsimp only [g]; congr 2; push_cast; ring)
  rw [fourierPhys1D_def]
  change ∫ x : ℝ, g x = _
  rw [← intervalIntegral.integral_Iic_add_Ioi (b := (0 : ℝ)) hg.integrableOn hg.integrableOn,
    integral_Iic_eq_integral_Iio]
  have hneg_emb : MeasurableEmbedding (Homeomorph.neg ℝ) := (Homeomorph.neg ℝ).measurableEmbedding
  have hmp : MeasurePreserving (Homeomorph.neg ℝ) (volume : Measure ℝ) volume :=
    Measure.measurePreserving_neg volume
  have hpre : (Homeomorph.neg ℝ) ⁻¹' Ioi (0 : ℝ) = Iio (0 : ℝ) := by
    ext x
    simp
  have hIio : ∫ x in Iio (0 : ℝ), g x = ∫ y in Ioi (0 : ℝ), g (-y) := by
    have hcov := hmp.setIntegral_preimage_emb hneg_emb (fun y : ℝ ↦ g (-y)) (Ioi (0 : ℝ))
    rw [hpre] at hcov
    simpa [neg_neg] using hcov
  have hg_pos : IntegrableOn (fun y : ℝ ↦ Complex.exp (-Complex.I * ((y * ξ : ℝ) : ℂ)) * f y)
      (Ioi (0 : ℝ)) := by
    refine hg.integrableOn.congr_fun (fun y (hy : 0 < y) ↦ ?_) measurableSet_Ioi
    dsimp only [g]
    rw [abs_of_pos hy]
  have hg_neg : IntegrableOn (fun y : ℝ ↦ Complex.exp (Complex.I * ((y * ξ : ℝ) : ℂ)) * f y)
      (Ioi (0 : ℝ)) := by
    have hcont : Continuous fun y : ℝ ↦ Complex.exp (Complex.I * ((y * ξ : ℝ) : ℂ)) := by fun_prop
    refine Integrable.bdd_mul (c := 1) hf hcont.aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
    rw [show Complex.I * ((y * ξ : ℝ) : ℂ) = ((y * ξ : ℝ) : ℂ) * Complex.I by ring,
      Complex.norm_exp_ofReal_mul_I]
  have hleft : ∫ y in Ioi (0 : ℝ), g (-y) =
      ∫ y in Ioi (0 : ℝ), Complex.exp (Complex.I * ((y * ξ : ℝ) : ℂ)) * f y := by
    refine setIntegral_congr_fun measurableSet_Ioi fun y (hy : 0 < y) ↦ ?_
    dsimp only [g]
    rw [abs_neg, abs_of_pos hy]
    congr 2
    push_cast
    ring
  have hright : ∫ y in Ioi (0 : ℝ), g y =
      ∫ y in Ioi (0 : ℝ), Complex.exp (-Complex.I * ((y * ξ : ℝ) : ℂ)) * f y := by
    refine setIntegral_congr_fun measurableSet_Ioi fun y (hy : 0 < y) ↦ ?_
    dsimp only [g]
    rw [abs_of_pos hy]
  rw [hIio, hleft, hright, ← integral_add hg_neg hg_pos]
  have hsum :
      (∫ y in Ioi (0 : ℝ),
          Complex.exp (Complex.I * ((y * ξ : ℝ) : ℂ)) * f y +
            Complex.exp (-Complex.I * ((y * ξ : ℝ) : ℂ)) * f y) =
        2 * ∫ y in Ioi (0 : ℝ), (Real.cos (y * ξ) : ℂ) * f y := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
    have hcos := Complex.two_cos ((y * ξ : ℝ) : ℂ)
    rw [← Complex.ofReal_cos] at hcos
    rw [← add_mul, show Complex.I * ((y * ξ : ℝ) : ℂ) = ((y * ξ : ℝ) : ℂ) * Complex.I by ring,
      show -Complex.I * ((y * ξ : ℝ) : ℂ) = -((y * ξ : ℝ) : ℂ) * Complex.I by ring, ← hcos]
    ring
  have hsqrt : Real.sqrt (2 * π) * Real.sqrt (2 / π) = 2 := by
    rw [← Real.sqrt_mul (by positivity),
      show (2 * π) * (2 / π) = 2 ^ 2 by field_simp [Real.pi_ne_zero],
      Real.sqrt_sq zero_le_two]
  rw [hsum, fourierCosineTransformC_def, ← mul_assoc, ← Complex.ofReal_mul, hsqrt]
  push_cast
  rfl

end CosineTransform

/-! ### Section 3: Fourier cosine inversion theorems -/

section CosineInversion

/-- **Complex Fourier cosine inversion**: if `f` is continuous on `[0, ∞)` and both `f` and
`fourierCosineTransformC f` belong to `L¹(0, ∞)`, then for every `x ≥ 0`,
`fourierCosineTransformC (fourierCosineTransformC f) x = f x`. -/
theorem fourierCosineTransformC_inversion {f : ℝ → ℂ}
    (hf_cont : ContinuousOn f (Ici (0 : ℝ)))
    (hf_int : IntegrableOn f (Ioi (0 : ℝ)))
    (hhat_int : IntegrableOn (fourierCosineTransformC f) (Ioi (0 : ℝ)))
    {x : ℝ} (hx : 0 ≤ x) :
    fourierCosineTransformC (fourierCosineTransformC f) x = f x := by
  let g : ℝ → ℂ := fun t : ℝ ↦ f |t|
  have hg_cont : Continuous g :=
    hf_cont.comp_continuous continuous_abs fun t ↦ abs_nonneg t
  have hbridge := fourierPhys1D_evenAbs hf_int
  have hg_int : Integrable g := (hbridge 0).1
  have hhat_eq : fourierPhys1D g = fun ξ : ℝ ↦
      ((Real.sqrt (2 * π) : ℝ) : ℂ) * fourierCosineTransformC f |ξ| := by
    ext ξ
    rw [(hbridge ξ).2]
    rcases le_total 0 ξ with hξ | hξ
    · rw [abs_of_nonneg hξ]
    · rw [abs_of_nonpos hξ, fourierCosineTransformC_neg_arg]
  have hhat_int' : Integrable (fourierPhys1D g) := by
    rw [hhat_eq]
    exact (integrable_evenAbs hhat_int).const_mul _
  have hinv := fourierPhysInv1D_fourierPhys1D hg_cont hg_int hhat_int' x
  have hgx : g x = f x := by simp only [g, abs_of_nonneg hx]
  have hinv_eval : fourierPhysInv1D (fourierPhys1D g) x =
      fourierCosineTransformC (fourierCosineTransformC f) x := by
    rw [fourierPhysInv1D_eq_fourierPhys1D_neg, hhat_eq]
    have hsmul :
        fourierPhys1D (fun ξ : ℝ ↦
            ((Real.sqrt (2 * π) : ℝ) : ℂ) * fourierCosineTransformC f |ξ|) (-x) =
          ((Real.sqrt (2 * π) : ℝ) : ℂ) *
            fourierPhys1D (fun ξ : ℝ ↦ fourierCosineTransformC f |ξ|) (-x) :=
      fourierPhys1D_smul (fun ξ : ℝ ↦ fourierCosineTransformC f |ξ|) (-x)
        ((Real.sqrt (2 * π) : ℝ) : ℂ)
    rw [hsmul, (fourierPhys1D_evenAbs hhat_int (-x)).2, fourierCosineTransformC_neg_arg,
      ← mul_assoc ((Real.sqrt (2 * π) : ℝ) : ℂ), ← Complex.ofReal_mul,
      Real.mul_self_sqrt (by positivity)]
    push_cast
    rw [← mul_assoc, inv_mul_cancel₀ two_pi_ne_zero_complex, one_mul]
  exact hinv_eval.symm.trans (hinv.trans hgx)

/-- **Real Fourier cosine inversion**: if `f : ℝ → ℝ` is continuous on `[0, ∞)` and both `f` and
`fourierCosineTransform f` belong to `L¹(0, ∞)`, then for every `x ≥ 0`,
`fourierCosineTransform (fourierCosineTransform f) x = f x`. -/
theorem fourierCosineTransform_inversion {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Ici (0 : ℝ)))
    (hf_int : IntegrableOn f (Ioi (0 : ℝ)))
    (hhat_int : IntegrableOn (fourierCosineTransform f) (Ioi (0 : ℝ)))
    {x : ℝ} (hx : 0 ≤ x) :
    fourierCosineTransform (fourierCosineTransform f) x = f x := by
  let fc : ℝ → ℂ := fun t : ℝ ↦ (f t : ℂ)
  have hfc_cont : ContinuousOn fc (Ici (0 : ℝ)) :=
    Complex.continuous_ofReal.comp_continuousOn hf_cont
  have hfc_int : IntegrableOn fc (Ioi (0 : ℝ)) := Complex.ofRealCLM.integrable_comp hf_int
  have hhat_eq : fourierCosineTransformC fc = fun ξ : ℝ ↦ (fourierCosineTransform f ξ : ℂ) :=
    funext fun ξ ↦ (ofReal_fourierCosineTransform f ξ).symm
  have hfc_hat_int : IntegrableOn (fourierCosineTransformC fc) (Ioi (0 : ℝ)) := by
    rw [hhat_eq]
    exact Complex.ofRealCLM.integrable_comp hhat_int
  have hinv := fourierCosineTransformC_inversion hfc_cont hfc_int hfc_hat_int hx
  apply Complex.ofReal_injective
  rw [ofReal_fourierCosineTransform]
  simpa only [fc, ← hhat_eq] using hinv

/-- **Unnormalized Fourier cosine inversion**: under the hypotheses of
`fourierCosineTransformC_inversion`,
`(2 / π) * ∫ ξ in Ioi 0, cos (x * ξ) * (∫ w in Ioi 0, cos (w * ξ) * f w) = f x` for `x ≥ 0`. -/
theorem rawCosineTransformC_inversion {f : ℝ → ℂ}
    (hf_cont : ContinuousOn f (Ici (0 : ℝ)))
    (hf_int : IntegrableOn f (Ioi (0 : ℝ)))
    (hhat_int : IntegrableOn (fourierCosineTransformC f) (Ioi (0 : ℝ)))
    {x : ℝ} (hx : 0 ≤ x) :
    (2 / (π : ℂ)) *
        ∫ ξ in Ioi (0 : ℝ), (Real.cos (x * ξ) : ℂ) *
          (∫ w in Ioi (0 : ℝ), (Real.cos (w * ξ) : ℂ) * f w) = f x := by
  have hinv := fourierCosineTransformC_inversion hf_cont hf_int hhat_int hx
  refine Eq.trans ?_ hinv
  rw [fourierCosineTransformC_def]
  have heq : (fun ξ : ℝ ↦ (Real.cos (ξ * x) : ℂ) * fourierCosineTransformC f ξ) =
      fun ξ : ℝ ↦ ((Real.sqrt (2 / π) : ℝ) : ℂ) *
        ((Real.cos (x * ξ) : ℂ) * ∫ w in Ioi (0 : ℝ), (Real.cos (w * ξ) : ℂ) * f w) := by
    ext ξ
    rw [fourierCosineTransformC_def, mul_comm ξ x]
    ring
  rw [heq, integral_const_mul, ← mul_assoc, ← Complex.ofReal_mul,
    Real.mul_self_sqrt (by positivity)]
  push_cast
  rfl

end CosineInversion

/-! ### Section 4: `C²_c` integrability criteria -/

section C2Integrability

private lemma exists_bound_iteratedFDeriv_of_contDiff_hasCompactSupport {N : ℕ} {g : ℝ → ℂ}
    (hg : ContDiff ℝ N g) (hsupp : HasCompactSupport g) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p ≤ N, ∀ x : ℝ, ‖iteratedFDeriv ℝ p g x‖ ≤ C := by
  have hbound : ∀ p : ℕ, p ≤ N → ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, ‖iteratedFDeriv ℝ p g x‖ ≤ C := by
    intro p hp
    have hcont : Continuous fun x : ℝ ↦ ‖iteratedFDeriv ℝ p g x‖ :=
      (hg.continuous_iteratedFDeriv (mod_cast hp)).norm
    obtain ⟨C, hC⟩ := hsupp.isCompact.exists_bound_of_continuousOn hcont.continuousOn
    refine ⟨max C 0, le_max_right _ _, fun x ↦ ?_⟩
    by_cases hx : x ∈ tsupport g
    · have hcx := hC x hx
      rw [Real.norm_of_nonneg (norm_nonneg _)] at hcx
      exact hcx.trans (le_max_left _ _)
    · have hzero : iteratedFDeriv ℝ p g x = 0 :=
        Function.notMem_support.mp fun hmem ↦ hx (support_iteratedFDeriv_subset p hmem)
      rw [hzero, norm_zero]
      exact le_max_right _ _
  choose C hC0 hCle using fun p : Fin (N + 1) ↦ hbound p.1 (Nat.lt_succ_iff.mp p.2)
  refine ⟨Finset.univ.sup' Finset.univ_nonempty (fun p : Fin (N + 1) ↦ C p), ?_, fun p hp x ↦ ?_⟩
  · exact (hC0 0).trans (Finset.le_sup' (fun p : Fin (N + 1) ↦ C p) (Finset.mem_univ 0))
  · exact (hCle ⟨p, Nat.lt_succ_of_le hp⟩ x).trans
      (Finset.le_sup' (fun q : Fin (N + 1) ↦ C q) (Finset.mem_univ ⟨p, Nat.lt_succ_of_le hp⟩))

/-- **`C²_c` Fourier integrability**: if `g : ℝ → ℂ` is `C²` with compact support, then
`fourierPhys1D g` is integrable on `ℝ`. -/
theorem integrable_fourierPhys1D_of_contDiff {g : ℝ → ℂ} (hg : ContDiff ℝ 2 g)
    (hsupp : HasCompactSupport g) : Integrable (fourierPhys1D g) := by
  have hg_int : Integrable g := hg.continuous.integrable_of_hasCompactSupport hsupp
  obtain ⟨C, hC0, hC⟩ := exists_bound_iteratedFDeriv_of_contDiff_hasCompactSupport hg hsupp
  have hdecay : ∀ ξ : ℝ, (1 + ‖ξ‖) ^ (2 : ℕ) * ‖𝓕 g ξ‖ ≤
      2 ^ (2 : ℕ) * (C * volume.real (tsupport g)) :=
    TauCeti.one_add_norm_pow_mul_norm_fourier_le_of_tsupport_subset hg
      hsupp.isCompact.measure_lt_top.ne Subset.rfl hC
  have hF_meas : AEStronglyMeasurable (𝓕 g) volume :=
    (VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (innerSL ℝ).continuous₂
      hg_int).aestronglyMeasurable
  have hweight : Integrable (fun ξ : ℝ ↦ (1 + ‖ξ‖) ^ (-(2 : ℝ))) volume :=
    integrable_one_add_norm (by rw [Module.finrank_self]; norm_num)
  have hF_int : Integrable (𝓕 g) := by
    refine (hweight.const_mul (2 ^ (2 : ℕ) * (C * volume.real (tsupport g)))).mono' hF_meas
      (ae_of_all _ fun ξ ↦ ?_)
    have hpos : (0 : ℝ) < 1 + ‖ξ‖ := by positivity
    rw [Real.rpow_neg hpos.le, Real.rpow_two, ← div_eq_mul_inv, le_div_iff₀ (pow_pos hpos 2),
      mul_comm]
    exact hdecay ξ
  have heq : fourierPhys1D g = fun ξ : ℝ ↦ 𝓕 g ((2 * π)⁻¹ * ξ) :=
    funext (fourierPhys1D_eq_fourier g)
  rw [heq]
  exact hF_int.comp_mul_left' (inv_ne_zero two_pi_ne_zero_real)

/-- If `f` is `C^n` on `ℝ` and vanishes on `[0, a]` for some `a > 0`, then `x ↦ f |x|` is `C^n`
everywhere on `ℝ`. -/
theorem contDiff_evenAbs_of_vanish_near_zero {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {n : WithTop ℕ∞} {f : ℝ → F} (hf : ContDiff ℝ n f)
    (hvan : ∃ a > 0, ∀ x ∈ Icc (0 : ℝ) a, f x = 0) :
    ContDiff ℝ n (fun x : ℝ ↦ f |x|) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hev : (fun y : ℝ ↦ f |y|) =ᶠ[𝓝 x] fun y : ℝ ↦ f (-y) :=
      Filter.eventuallyEq_of_mem (Iio_mem_nhds hx) fun y (hy : y < 0) ↦ by rw [abs_of_neg hy]
    exact (hf.comp contDiff_neg).contDiffAt.congr_of_eventuallyEq hev
  · obtain ⟨a, ha_pos, ha_zero⟩ := hvan
    have hev : (fun y : ℝ ↦ f |y|) =ᶠ[𝓝 0] fun _ : ℝ ↦ (0 : F) :=
      Filter.eventuallyEq_of_mem (Ioo_mem_nhds (neg_lt_zero.mpr ha_pos) ha_pos) fun y hy ↦
        ha_zero |y| ⟨abs_nonneg y, (abs_lt.mpr hy).le⟩
    exact contDiffAt_const.congr_of_eventuallyEq hev
  · have hev : (fun y : ℝ ↦ f |y|) =ᶠ[𝓝 x] f :=
      Filter.eventuallyEq_of_mem (Ioi_mem_nhds hx) fun y (hy : 0 < y) ↦ by rw [abs_of_pos hy]
    exact hf.contDiffAt.congr_of_eventuallyEq hev

/-- If `f` has compact support on `ℝ`, then its even extension `x ↦ f |x|` also has compact
support on `ℝ`. -/
theorem hasCompactSupport_evenAbs {F : Type*} [Zero F] {f : ℝ → F}
    (hsupp : HasCompactSupport f) :
    HasCompactSupport (fun x : ℝ ↦ f |x|) := by
  obtain ⟨R, hR⟩ := hsupp.isCompact.isBounded.subset_closedBall (0 : ℝ)
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℝ) R)
    fun x hx ↦ ?_
  have habs : |x| ∈ tsupport f := subset_closure (by simpa using hx)
  have hmem : |x| ∈ Metric.closedBall (0 : ℝ) R := hR habs
  simpa [Metric.mem_closedBall, Real.dist_eq] using hmem

/-- **`C²_c` cosine-transform integrability (complex)**: if `f : ℝ → ℂ` is `C²` with compact
support and vanishes on `(-∞, a]` for some `a > 0`, then `fourierCosineTransformC f` is integrable
on `(0, ∞)`. -/
theorem integrableOn_fourierCosineTransformC_of_contDiff {f : ℝ → ℂ} (hf : ContDiff ℝ 2 f)
    (hsupp : HasCompactSupport f) (hvan : ∃ a > 0, ∀ x ≤ a, f x = 0) :
    IntegrableOn (fourierCosineTransformC f) (Ioi (0 : ℝ)) := by
  obtain ⟨a, ha_pos, ha_zero⟩ := hvan
  have hf_int : IntegrableOn f (Ioi (0 : ℝ)) :=
    (hf.continuous.integrable_of_hasCompactSupport hsupp).integrableOn
  have hg_cont : ContDiff ℝ 2 (fun x : ℝ ↦ f |x|) :=
    contDiff_evenAbs_of_vanish_near_zero hf ⟨a, ha_pos, fun x hx ↦ ha_zero x hx.2⟩
  have hg_supp : HasCompactSupport (fun x : ℝ ↦ f |x|) := hasCompactSupport_evenAbs hsupp
  have hg_hat_int : Integrable (fourierPhys1D (fun x : ℝ ↦ f |x|)) :=
    integrable_fourierPhys1D_of_contDiff hg_cont hg_supp
  have heq : fourierPhys1D (fun x : ℝ ↦ f |x|) = fun ξ : ℝ ↦
      ((Real.sqrt (2 * π) : ℝ) : ℂ) * fourierCosineTransformC f ξ :=
    funext fun ξ ↦ (fourierPhys1D_evenAbs hf_int ξ).2
  rw [heq] at hg_hat_int
  have hsqrt_ne : ((Real.sqrt (2 * π) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by positivity))
  exact ((integrable_const_mul_iff (isUnit_iff_ne_zero.mpr hsqrt_ne) _).mp hg_hat_int).integrableOn

/-- **`C²_c` cosine-transform integrability (real)**: if `f : ℝ → ℝ` is `C²` with compact
support and vanishes on `(-∞, a]` for some `a > 0`, then `fourierCosineTransform f` is integrable
on `(0, ∞)`. -/
theorem integrableOn_fourierCosineTransform_of_contDiff {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hsupp : HasCompactSupport f) (hvan : ∃ a > 0, ∀ x ≤ a, f x = 0) :
    IntegrableOn (fourierCosineTransform f) (Ioi (0 : ℝ)) := by
  let fc : ℝ → ℂ := fun x : ℝ ↦ (f x : ℂ)
  have hfc : ContDiff ℝ 2 fc := Complex.ofRealCLM.contDiff.comp hf
  have hfc_supp : HasCompactSupport fc :=
    hsupp.comp_left Complex.ofReal_zero
  obtain ⟨a, ha_pos, ha_zero⟩ := hvan
  have hfc_int := integrableOn_fourierCosineTransformC_of_contDiff hfc hfc_supp
    ⟨a, ha_pos, fun x hx ↦ by simp [fc, ha_zero x hx]⟩
  have heq : fourierCosineTransform f = fun ξ : ℝ ↦ (fourierCosineTransformC fc ξ).re := by
    ext ξ
    rw [← ofReal_fourierCosineTransform, Complex.ofReal_re]
  rw [heq]
  exact Complex.reCLM.integrable_comp hfc_int

end C2Integrability

/-! ### Section 5: Non-vacuity and sharpness witnesses -/

section Witnesses

private lemma integrableOn_gaussian_Ioi :
    IntegrableOn (fun x : ℝ ↦ Real.exp (-(x ^ 2) / 2)) (Ioi (0 : ℝ)) := by
  have h : Integrable (fun x : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * x ^ 2)) :=
    integrable_exp_neg_mul_sq (by norm_num)
  have h' : Integrable (fun x : ℝ ↦ Real.exp (-(x ^ 2) / 2)) :=
    h.congr (.of_forall fun x ↦ by dsimp only; congr 1; ring)
  exact h'.integrableOn

/-- Physics-normalized 1D Fourier transform of the standard Gaussian `x ↦ exp (-x² / 2)`. -/
theorem fourierPhys1D_gaussian (ξ : ℝ) :
    fourierPhys1D (fun x : ℝ ↦ (Real.exp (-(x ^ 2) / 2) : ℂ)) ξ =
      ((Real.sqrt (2 * π) : ℝ) : ℂ) * (Real.exp (-(ξ ^ 2) / 2) : ℂ) := by
  rw [fourierPhys1D_def]
  have hfg := fourierIntegral_gaussian (b := (1 / 2 : ℂ)) (by norm_num) (-(ξ : ℂ))
  have hlhs :
      (∫ x : ℝ, Complex.exp (-Complex.I * ((x * ξ : ℝ) : ℂ)) *
          (Real.exp (-(x ^ 2) / 2) : ℂ)) =
        ∫ x : ℝ, Complex.exp (Complex.I * (-(ξ : ℂ)) * (x : ℂ)) *
          Complex.exp (-(1 / 2 : ℂ) * (x : ℂ) ^ 2) := by
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only
    rw [Complex.ofReal_exp]
    congr 1
    · congr 1; push_cast; ring
    · congr 1; push_cast; ring
  rw [hlhs, hfg]
  congr 1
  · have hdiv : (π : ℂ) / (1 / 2 : ℂ) = ((2 * π : ℝ) : ℂ) := by push_cast; ring
    rw [hdiv, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_cpow (by positivity), ← Real.sqrt_eq_rpow]
  · rw [Complex.ofReal_exp]
    congr 1
    push_cast
    ring

/-- The complex standard Gaussian `x ↦ exp (-x² / 2)` is an exact fixed point of
`fourierCosineTransformC`. -/
theorem fourierCosineTransformC_gaussian (ξ : ℝ) :
    fourierCosineTransformC (fun x : ℝ ↦ (Real.exp (-(x ^ 2) / 2) : ℂ)) ξ =
      (Real.exp (-(ξ ^ 2) / 2) : ℂ) := by
  have hint : IntegrableOn (fun x : ℝ ↦ (Real.exp (-(x ^ 2) / 2) : ℂ)) (Ioi (0 : ℝ)) :=
    Complex.ofRealCLM.integrable_comp integrableOn_gaussian_Ioi
  have hbridge := (fourierPhys1D_evenAbs hint ξ).2
  have heven : (fun x : ℝ ↦ (Real.exp (-(|x| ^ 2) / 2) : ℂ)) =
      fun x : ℝ ↦ (Real.exp (-(x ^ 2) / 2) : ℂ) := by
    ext x
    rw [sq_abs]
  rw [heven, fourierPhys1D_gaussian] at hbridge
  have hsqrt_ne : ((Real.sqrt (2 * π) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by positivity))
  exact (mul_left_cancel₀ hsqrt_ne hbridge).symm

/-- The real standard Gaussian `x ↦ exp (-x² / 2)` is an exact fixed point of
`fourierCosineTransform`. -/
theorem fourierCosineTransform_gaussian (ξ : ℝ) :
    fourierCosineTransform (fun x : ℝ ↦ Real.exp (-(x ^ 2) / 2)) ξ =
      Real.exp (-(ξ ^ 2) / 2) := by
  apply Complex.ofReal_injective
  rw [ofReal_fourierCosineTransform]
  exact fourierCosineTransformC_gaussian ξ

/-- Non-vacuity witness: `x ↦ exp (-x² / 2)` is a nonzero continuous integrable function equal to
its own cosine transform and satisfying Fourier cosine inversion on `[0, ∞)`. -/
theorem exists_nonzero_fourierCosineTransform_fixedPoint :
    ∃ f : ℝ → ℝ, Continuous f ∧ IntegrableOn f (Ioi (0 : ℝ)) ∧ f ≠ 0 ∧
      (∀ ξ : ℝ, fourierCosineTransform f ξ = f ξ) ∧
      (∀ x : ℝ, 0 ≤ x → fourierCosineTransform (fourierCosineTransform f) x = f x) := by
  refine ⟨fun x : ℝ ↦ Real.exp (-(x ^ 2) / 2), by fun_prop, integrableOn_gaussian_Ioi, ?_,
    fourierCosineTransform_gaussian, fun x _ ↦ ?_⟩
  · intro h0
    have := congrFun h0 0
    simp at this
  · have hEq : fourierCosineTransform (fun x : ℝ ↦ Real.exp (-(x ^ 2) / 2)) =
        fun x : ℝ ↦ Real.exp (-(x ^ 2) / 2) := funext fourierCosineTransform_gaussian
    rw [hEq]
    exact fourierCosineTransform_gaussian x

/-- Smooth compactly supported non-vacuity witness on `(0, ∞)` satisfying both the `C²_c`
integrability criterion and pointwise cosine inversion everywhere on `[0, ∞)`. -/
theorem exists_contDiff_compactSupport_fourierCosineTransformC_inversion :
    ∃ f : ℝ → ℂ, ContDiff ℝ 2 f ∧ HasCompactSupport f ∧ (∃ a > 0, ∀ x ≤ a, f x = 0) ∧
      f ≠ 0 ∧ IntegrableOn (fourierCosineTransformC f) (Ioi (0 : ℝ)) ∧
      ∀ x : ℝ, 0 ≤ x → fourierCosineTransformC (fourierCosineTransformC f) x = f x := by
  let φ : ContDiffBump (2 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  let f : ℝ → ℂ := fun x : ℝ ↦ (φ x : ℂ)
  have hf_c2 : ContDiff ℝ 2 f :=
    Complex.ofRealCLM.contDiff.comp ((φ.contDiff (n := ⊤)).of_le (by simp))
  have hf_supp : HasCompactSupport f := φ.hasCompactSupport.comp_left Complex.ofReal_zero
  have hf_van : ∃ a > 0, ∀ x ≤ a, f x = 0 := by
    refine ⟨(1 / 2 : ℝ), by norm_num, fun x hx ↦ ?_⟩
    have hdist : φ.rOut ≤ dist x 2 := by
      rw [Real.dist_eq, abs_of_neg (by linarith)]
      dsimp only [φ]
      linarith
    simp [f, φ.zero_of_le_dist hdist]
  have hf_hat_int : IntegrableOn (fourierCosineTransformC f) (Ioi (0 : ℝ)) :=
    integrableOn_fourierCosineTransformC_of_contDiff hf_c2 hf_supp hf_van
  refine ⟨f, hf_c2, hf_supp, hf_van, ?_, hf_hat_int, fun x hx ↦ ?_⟩
  · intro h0
    have h2 : f 2 = 0 := congrFun h0 2
    have h1 : φ 2 = 1 := φ.one_of_mem_closedBall (Metric.mem_closedBall_self φ.rIn_pos.le)
    simp [f, h1] at h2
  · exact fourierCosineTransformC_inversion hf_c2.continuous.continuousOn
      (hf_c2.continuous.integrable_of_hasCompactSupport hf_supp).integrableOn hf_hat_int hx

/-- Sharpness witness for endpoint continuity at `0`: deleting `0` breaks pointwise inversion at
`x = 0`, even when `f` is continuous and integrable on `(0, ∞)` with integrable cosine
transform. -/
theorem exists_continuousOn_Ioi_not_fourierCosineTransform_inversion_zero :
    ∃ f : ℝ → ℝ, ContinuousOn f (Ioi (0 : ℝ)) ∧ IntegrableOn f (Ioi (0 : ℝ)) ∧
      IntegrableOn (fourierCosineTransform f) (Ioi (0 : ℝ)) ∧
      fourierCosineTransform (fourierCosineTransform f) 0 ≠ f 0 := by
  let f : ℝ → ℝ := fun x : ℝ ↦ if x = 0 then 0 else Real.exp (-(x ^ 2) / 2)
  have heq_Ioi : EqOn f (fun x : ℝ ↦ Real.exp (-(x ^ 2) / 2)) (Ioi (0 : ℝ)) :=
    fun x (hx : 0 < x) ↦ ite_eq_right hx.ne'
  have hf_cont : ContinuousOn f (Ioi (0 : ℝ)) :=
    (by fun_prop : Continuous fun x : ℝ ↦ Real.exp (-(x ^ 2) / 2)).continuousOn.congr heq_Ioi
  have hf_int : IntegrableOn f (Ioi (0 : ℝ)) :=
    integrableOn_gaussian_Ioi.congr_fun (fun x hx ↦ (heq_Ioi hx).symm) measurableSet_Ioi
  have hcos_eq : fourierCosineTransform f = fun ξ : ℝ ↦ Real.exp (-(ξ ^ 2) / 2) := by
    ext ξ
    rw [← fourierCosineTransform_gaussian ξ, fourierCosineTransform_def, fourierCosineTransform_def]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    rw [heq_Ioi hx]
  refine ⟨f, hf_cont, hf_int, ?_, ?_⟩
  · rw [hcos_eq]
    exact integrableOn_gaussian_Ioi
  · rw [hcos_eq, fourierCosineTransform_gaussian]
    simp [f]

end Witnesses

end MeasureTheory
