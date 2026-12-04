module

public import PaperLib.Analysis.Fourier.BochnerPlancherel
public import PaperLib.Analysis.Fourier.HankelTransform
public import PaperLib.MeasureTheory.Group.SpecialOrthogonal
public import Mathlib.Analysis.Fourier.AddCircle

import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# 2D Fourier–Bessel Expansion and Euclidean Symmetries of `fourierPhys2D`

This module extends `PaperLib.Analysis.Fourier.HankelTransform` and
`PaperLib.Analysis.Fourier.BochnerPlancherel` with the full Euclidean symmetry calculus for the
physics-normalized 2D Fourier transform `fourierPhys2D`, its Plancherel and Parseval identities,
and the ring-wise Fourier–Bessel (angular Fourier) expansion `fbCoeff2D`.

## Main declarations

* **Planar rotations and polar coordinates**:
  `MeasureTheory.toLinearIsometryEquiv_so2Rotation_polarVec2D`,
  `MeasureTheory.toLinearIsometryEquiv_so2Rotation_inv_polarVec2D`.
* **Linearity, symmetries, continuity, and Parseval for `fourierPhys2D`**:
  `MeasureTheory.fourierPhys2D_add`, `MeasureTheory.fourierPhys2D_neg`,
  `MeasureTheory.fourierPhys2D_comp_linearIsometryEquiv`,
  `MeasureTheory.fourierPhys2D_comp_so2Rotation`,
  `MeasureTheory.fourierPhys2D_comp_so2Rotation_inv`,
  `MeasureTheory.fourierPhys2D_comp_sub`, `MeasureTheory.fourierPhys2D_comp_add`,
  `MeasureTheory.continuous_fourierPhys2D`, `MeasureTheory.fourierPhys2D_conj_neg`,
  `MeasureTheory.fourierPhys2D_eq_two_pi_mul_bochnerFourier`,
  `MeasureTheory.integral_star_mul_fourierPhys2D_eq`,
  `MeasureTheory.integral_norm_sq_fourierPhys2D_eq`.
* **2D Fourier–Bessel coefficients and expansions**:
  `MeasureTheory.fbCoeff2D`, `MeasureTheory.fbCoeff2D_def`,
  `MeasureTheory.fbCoeff2D_zero`, `MeasureTheory.fbCoeff2D_smul`,
  `MeasureTheory.fbCoeff2D_neg`, `MeasureTheory.fbCoeff2D_add`,
  `MeasureTheory.fbCoeff2D_eq_fourierCoeffOn`,
  `MeasureTheory.fbCoeff2D_comp_so2Rotation`, `MeasureTheory.fbCoeff2D_comp_so2Rotation_inv`,
  `MeasureTheory.fbCoeff2D_fourierPhys2D_eq_hankelTransform`,
  `MeasureTheory.fbCoeff2D_fourierPhys2D_eq_besselJ_integral`,
  `MeasureTheory.hasSum_fbCoeff2D_norm_sq`, `MeasureTheory.hasSum_fbCoeff2D_star_mul`,
  `MeasureTheory.tsum_fbCoeff2D_star_mul`, `MeasureTheory.hasSum_fbCoeff2D_eval`.
* **Witnesses**:
  `MeasureTheory.fbCoeff2D_gaussianAngularMode`,
  `MeasureTheory.exists_fbCoeff2D_nonzero_and_zero`.
-/

public section

noncomputable section

open MeasureTheory Filter Set Topology
open scoped Real ENNReal InnerProductSpace FourierTransform

namespace MeasureTheory

/-! ### Section 1: Planar rotations on polar vectors -/

section PlanarRotationPolar

/-- Applying `so2Rotation γ` to `polarVec2D r θ` adds `γ` to the polar angle. -/
theorem toLinearIsometryEquiv_so2Rotation_polarVec2D (γ r θ : ℝ) :
    Matrix.SpecialOrthogonalGroup.toLinearIsometryEquiv
        (Matrix.SpecialOrthogonalGroup.so2Rotation γ) (polarVec2D r θ) =
      polarVec2D r (θ + γ) := by
  ext i
  rw [Matrix.SpecialOrthogonalGroup.toLinearIsometryEquiv_apply_ofLp, Fin.sum_univ_two]
  fin_cases i
  · simp [Real.cos_add]; ring
  · simp [Real.sin_add]; ring

/-- Applying `(so2Rotation γ)⁻¹` to `polarVec2D r θ` subtracts `γ` from the polar angle. -/
theorem toLinearIsometryEquiv_so2Rotation_inv_polarVec2D (γ r θ : ℝ) :
    Matrix.SpecialOrthogonalGroup.toLinearIsometryEquiv
        (Matrix.SpecialOrthogonalGroup.so2Rotation γ)⁻¹ (polarVec2D r θ) =
      polarVec2D r (θ - γ) := by
  rw [← Matrix.SpecialOrthogonalGroup.so2Rotation_neg,
    toLinearIsometryEquiv_so2Rotation_polarVec2D, sub_eq_add_neg]

end PlanarRotationPolar

/-! ### Section 2: Symmetries, continuity, and Plancherel for `fourierPhys2D` -/

section FourierPhys2DSymmetries

private lemma integrable_fourierPhys2D_integrand {f : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hf : Integrable f volume) (ξ : EuclideanSpace ℝ (Fin 2)) :
    Integrable (fun y : EuclideanSpace ℝ (Fin 2) ↦
      Complex.exp (-Complex.I * (⟪y, ξ⟫_ℝ : ℂ)) * f y) volume := by
  have hcont : Continuous fun y : EuclideanSpace ℝ (Fin 2) ↦
      Complex.exp (-Complex.I * (⟪y, ξ⟫_ℝ : ℂ)) := by fun_prop
  refine Integrable.bdd_mul (c := 1) hf hcont.aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
  rw [show -Complex.I * (⟪y, ξ⟫_ℝ : ℂ) = ((-⟪y, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

/-- Additivity of `fourierPhys2D` on integrable functions. -/
theorem fourierPhys2D_add {f g : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hf : Integrable f volume) (hg : Integrable g volume) (ξ : EuclideanSpace ℝ (Fin 2)) :
    fourierPhys2D (f + g) ξ = fourierPhys2D f ξ + fourierPhys2D g ξ := by
  rw [fourierPhys2D_def, fourierPhys2D_def, fourierPhys2D_def,
    ← integral_add (integrable_fourierPhys2D_integrand hf ξ)
      (integrable_fourierPhys2D_integrand hg ξ)]
  congr 1 with y
  simp only [Pi.add_apply]
  ring

/-- Negation commutes with `fourierPhys2D`. -/
theorem fourierPhys2D_neg (f : EuclideanSpace ℝ (Fin 2) → ℂ) (ξ : EuclideanSpace ℝ (Fin 2)) :
    fourierPhys2D (-f) ξ = -fourierPhys2D f ξ := by
  simpa using fourierPhys2D_smul f ξ (-1)

/-- Orthogonal equivariance of `fourierPhys2D`: precomposition with a linear isometry `U`
transforms the frequency by `U`. -/
theorem fourierPhys2D_comp_linearIsometryEquiv
    (U : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2))
    (f : EuclideanSpace ℝ (Fin 2) → ℂ) (ξ : EuclideanSpace ℝ (Fin 2)) :
    fourierPhys2D (f ∘ U) ξ = fourierPhys2D f (U ξ) := by
  rw [fourierPhys2D_def, fourierPhys2D_def]
  have hmp : MeasurePreserving U volume volume := U.measurePreserving
  let g : EuclideanSpace ℝ (Fin 2) → ℂ :=
    fun z ↦ Complex.exp (-Complex.I * (⟪z, U ξ⟫_ℝ : ℂ)) * f z
  have hrew : (fun y : EuclideanSpace ℝ (Fin 2) ↦
      Complex.exp (-Complex.I * (⟪y, ξ⟫_ℝ : ℂ)) * (f ∘ U) y) = g ∘ U := by
    ext y
    simp only [g, Function.comp_apply, U.inner_map_map]
  rw [hrew]
  exact hmp.integral_comp U.toHomeomorph.toMeasurableEquiv.measurableEmbedding g

/-- Planar rotation equivariance of `fourierPhys2D`. -/
theorem fourierPhys2D_comp_so2Rotation (γ : ℝ)
    (f : EuclideanSpace ℝ (Fin 2) → ℂ) (ξ : EuclideanSpace ℝ (Fin 2)) :
    fourierPhys2D (fun x ↦ f (Matrix.SpecialOrthogonalGroup.toLinearIsometryEquiv
        (Matrix.SpecialOrthogonalGroup.so2Rotation γ) x)) ξ =
      fourierPhys2D f (Matrix.SpecialOrthogonalGroup.toLinearIsometryEquiv
        (Matrix.SpecialOrthogonalGroup.so2Rotation γ) ξ) :=
  fourierPhys2D_comp_linearIsometryEquiv
    (Matrix.SpecialOrthogonalGroup.toLinearIsometryEquiv
      (Matrix.SpecialOrthogonalGroup.so2Rotation γ)) f ξ

/-- Inverse planar rotation equivariance of `fourierPhys2D`. -/
theorem fourierPhys2D_comp_so2Rotation_inv (γ : ℝ)
    (f : EuclideanSpace ℝ (Fin 2) → ℂ) (ξ : EuclideanSpace ℝ (Fin 2)) :
    fourierPhys2D (fun x ↦ f (Matrix.SpecialOrthogonalGroup.toLinearIsometryEquiv
        (Matrix.SpecialOrthogonalGroup.so2Rotation γ)⁻¹ x)) ξ =
      fourierPhys2D f (Matrix.SpecialOrthogonalGroup.toLinearIsometryEquiv
        (Matrix.SpecialOrthogonalGroup.so2Rotation γ)⁻¹ ξ) :=
  fourierPhys2D_comp_linearIsometryEquiv
    (Matrix.SpecialOrthogonalGroup.toLinearIsometryEquiv
      (Matrix.SpecialOrthogonalGroup.so2Rotation γ)⁻¹) f ξ

/-- Translation modulation law (`x ↦ f (x - δ)`):
`fourierPhys2D (fun x ↦ f (x - δ)) ξ = exp (-i ⟪δ, ξ⟫) * fourierPhys2D f ξ`. -/
theorem fourierPhys2D_comp_sub (f : EuclideanSpace ℝ (Fin 2) → ℂ)
    (δ ξ : EuclideanSpace ℝ (Fin 2)) :
    fourierPhys2D (fun x ↦ f (x - δ)) ξ =
      Complex.exp (-Complex.I * (⟪δ, ξ⟫_ℝ : ℂ)) * fourierPhys2D f ξ := by
  rw [fourierPhys2D_def, fourierPhys2D_def, ← integral_const_mul]
  rw [← integral_add_right_eq_self
    (fun y : EuclideanSpace ℝ (Fin 2) ↦
      Complex.exp (-Complex.I * (⟪y, ξ⟫_ℝ : ℂ)) * f (y - δ)) δ]
  congr 1 with y
  rw [add_sub_cancel_right, inner_add_left, ← mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  ring

/-- Translation modulation law (`x ↦ f (x + δ)`):
`fourierPhys2D (fun x ↦ f (x + δ)) ξ = exp (i ⟪δ, ξ⟫) * fourierPhys2D f ξ`. -/
theorem fourierPhys2D_comp_add (f : EuclideanSpace ℝ (Fin 2) → ℂ)
    (δ ξ : EuclideanSpace ℝ (Fin 2)) :
    fourierPhys2D (fun x ↦ f (x + δ)) ξ =
      Complex.exp (Complex.I * (⟪δ, ξ⟫_ℝ : ℂ)) * fourierPhys2D f ξ := by
  have h := fourierPhys2D_comp_sub f (-δ) ξ
  simpa [sub_neg_eq_add, inner_neg_left] using h

/-- Continuity of `fourierPhys2D f` for every `f ∈ L¹(ℝ²)`. -/
theorem continuous_fourierPhys2D {f : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hf : Integrable f volume) : Continuous (fourierPhys2D f) := by
  have hfun : fourierPhys2D f = fun ξ ↦ 𝓕 f ((2 * π)⁻¹ • ξ) :=
    funext fun ξ ↦ fourierPhys2D_eq_fourier f ξ
  rw [hfun]
  exact (VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
    continuous_inner hf).comp (continuous_const_smul _)

/-- Conjugate-reflection symmetry of `fourierPhys2D`:
`star (fourierPhys2D f (-ξ)) = fourierPhys2D (fun x ↦ star (f x)) ξ`. -/
theorem fourierPhys2D_conj_neg (f : EuclideanSpace ℝ (Fin 2) → ℂ)
    (ξ : EuclideanSpace ℝ (Fin 2)) :
    star (fourierPhys2D f (-ξ)) = fourierPhys2D (fun x ↦ star (f x)) ξ := by
  rw [fourierPhys2D_def, fourierPhys2D_def, Complex.star_def, ← integral_conj]
  congr 1 with y
  simp only [map_mul, ← Complex.exp_conj, map_neg, Complex.conj_I,
    Complex.conj_ofReal, inner_neg_right, Complex.ofReal_neg]
  congr 2; ring

/-- Exact scaling relation between `fourierPhys2D` and the unitary `bochnerFourier`:
`fourierPhys2D f ξ = 2π * bochnerFourier f ξ`. -/
theorem fourierPhys2D_eq_two_pi_mul_bochnerFourier (f : EuclideanSpace ℝ (Fin 2) → ℂ)
    (ξ : EuclideanSpace ℝ (Fin 2)) :
    fourierPhys2D f ξ = (2 * (π : ℂ)) * bochnerFourier f ξ := by
  rw [fourierPhys2D_def, bochnerFourier_def]
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := by simp
  have hrpow : (2 * π) ^ (-(2 : ℝ) / 2) = (2 * π)⁻¹ := by
    rw [show -(2 : ℝ) / 2 = (-1 : ℝ) by ring, Real.rpow_neg_one]
  rw [hfin, Nat.cast_ofNat, hrpow, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_mul,
    Complex.ofReal_ofNat, ← mul_assoc, mul_inv_cancel₀
      (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)), one_mul]
  congr 1 with y
  simp only [smul_eq_mul]
  congr 2
  ring

/-- **2D Parseval inner-product identity** for `fourierPhys2D` on `L¹(ℝ²) ∩ L²(ℝ²)`. -/
theorem integral_star_mul_fourierPhys2D_eq {f g : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hf : Integrable f volume) (hf₂ : MemLp f 2 volume)
    (hg : Integrable g volume) (hg₂ : MemLp g 2 volume) :
    ∫ ξ : EuclideanSpace ℝ (Fin 2), star (fourierPhys2D f ξ) * fourierPhys2D g ξ =
      (2 * (π : ℂ)) ^ 2 * ∫ x : EuclideanSpace ℝ (Fin 2), star (f x) * g x := by
  have hpar := hf.integral_inner_bochnerFourier_eq hf₂ hg hg₂
  have hlhs : (∫ ξ : EuclideanSpace ℝ (Fin 2), star (fourierPhys2D f ξ) * fourierPhys2D g ξ) =
      (2 * (π : ℂ)) ^ 2 *
        ∫ ξ : EuclideanSpace ℝ (Fin 2), ⟪bochnerFourier f ξ, bochnerFourier g ξ⟫_ℂ := by
    rw [← integral_const_mul]
    congr 1 with ξ
    rw [fourierPhys2D_eq_two_pi_mul_bochnerFourier, fourierPhys2D_eq_two_pi_mul_bochnerFourier,
      RCLike.inner_apply, star_mul', show star (2 * (π : ℂ)) = 2 * (π : ℂ) by simp,
      Complex.star_def]
    ring
  rw [hlhs, hpar]
  congr 1
  congr 1 with x
  rw [RCLike.inner_apply, Complex.star_def]
  ring

/-- **2D Plancherel norm identity** for `fourierPhys2D` on `L¹(ℝ²) ∩ L²(ℝ²)`. -/
theorem integral_norm_sq_fourierPhys2D_eq {f : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hf : Integrable f volume) (hf₂ : MemLp f 2 volume) :
    ∫ ξ : EuclideanSpace ℝ (Fin 2), ‖fourierPhys2D f ξ‖ ^ 2 =
      (2 * π) ^ 2 * ∫ x : EuclideanSpace ℝ (Fin 2), ‖f x‖ ^ 2 := by
  have hpl := hf.integral_norm_sq_bochnerFourier_eq hf₂
  have hlhs : (∫ ξ : EuclideanSpace ℝ (Fin 2), ‖fourierPhys2D f ξ‖ ^ 2) =
      (2 * π) ^ 2 * ∫ ξ : EuclideanSpace ℝ (Fin 2), ‖bochnerFourier f ξ‖ ^ 2 := by
    rw [← integral_const_mul]
    congr 1 with ξ
    rw [fourierPhys2D_eq_two_pi_mul_bochnerFourier, norm_mul, mul_pow]
    have h2pi : ‖(2 * (π : ℂ))‖ = 2 * π := by
      rw [show (2 * (π : ℂ)) = ((2 * π : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
    rw [h2pi]
  rw [hlhs, hpl]

end FourierPhys2DSymmetries

/-! ### Section 3: 2D Fourier–Bessel coefficients and Bessel integral theorem -/

section FourierBessel2D

/-- The `q`-th angular Fourier–Bessel coefficient of a function `f : ℝ² → ℂ` on the ring of
radius `r`: `(2π)⁻¹ * ∫ θ in 0..2π, f (polarVec2D r θ) * exp (-i q θ)`. -/
def fbCoeff2D (f : EuclideanSpace ℝ (Fin 2) → ℂ) (q : ℤ) (r : ℝ) : ℂ :=
  (2 * (π : ℂ))⁻¹ *
    ∫ θ in (0 : ℝ)..(2 * π), f (polarVec2D r θ) * Complex.exp (-Complex.I * (q : ℂ) * (θ : ℂ))

/-- Unfolding identity for `fbCoeff2D`. -/
theorem fbCoeff2D_def (f : EuclideanSpace ℝ (Fin 2) → ℂ) (q : ℤ) (r : ℝ) :
    fbCoeff2D f q r = (2 * (π : ℂ))⁻¹ *
      ∫ θ in (0 : ℝ)..(2 * π),
        f (polarVec2D r θ) * Complex.exp (-Complex.I * (q : ℂ) * (θ : ℂ)) := by
  rw [fbCoeff2D]

@[simp]
theorem fbCoeff2D_zero (q : ℤ) (r : ℝ) : fbCoeff2D 0 q r = 0 := by
  simp [fbCoeff2D_def]

/-- Scalar homogeneity of `fbCoeff2D`. -/
theorem fbCoeff2D_smul (c : ℂ) (f : EuclideanSpace ℝ (Fin 2) → ℂ) (q : ℤ) (r : ℝ) :
    fbCoeff2D (c • f) q r = c * fbCoeff2D f q r := by
  rw [fbCoeff2D_def, fbCoeff2D_def]
  have h : (∫ θ in (0 : ℝ)..(2 * π),
        (c • f) (polarVec2D r θ) * Complex.exp (-Complex.I * (q : ℂ) * (θ : ℂ))) =
      c * ∫ θ in (0 : ℝ)..(2 * π),
        f (polarVec2D r θ) * Complex.exp (-Complex.I * (q : ℂ) * (θ : ℂ)) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun θ _ ↦ by
      simp only [Pi.smul_apply, smul_eq_mul]; ring
  rw [h]; ring

/-- Negation commutes with `fbCoeff2D`. -/
theorem fbCoeff2D_neg (f : EuclideanSpace ℝ (Fin 2) → ℂ) (q : ℤ) (r : ℝ) :
    fbCoeff2D (-f) q r = -fbCoeff2D f q r := by
  simpa using fbCoeff2D_smul (-1) f q r

/-- Additivity of `fbCoeff2D` on ring-integrable functions. -/
theorem fbCoeff2D_add {f g : EuclideanSpace ℝ (Fin 2) → ℂ} {r : ℝ} (q : ℤ)
    (hf : IntervalIntegrable (fun θ ↦ f (polarVec2D r θ)) volume 0 (2 * π))
    (hg : IntervalIntegrable (fun θ ↦ g (polarVec2D r θ)) volume 0 (2 * π)) :
    fbCoeff2D (f + g) q r = fbCoeff2D f q r + fbCoeff2D g q r := by
  have hexp : Continuous fun θ : ℝ ↦ Complex.exp (-Complex.I * (q : ℂ) * (θ : ℂ)) := by fun_prop
  have hfi := hf.mul_continuousOn hexp.continuousOn
  have hgi := hg.mul_continuousOn hexp.continuousOn
  rw [fbCoeff2D_def, fbCoeff2D_def, fbCoeff2D_def, ← mul_add,
    ← intervalIntegral.integral_add hfi hgi]
  congr 1
  exact intervalIntegral.integral_congr fun θ _ ↦ by simp only [Pi.add_apply]; ring

/-- Bridge between `fbCoeff2D` and Mathlib's `fourierCoeffOn` on `[0, 2π]`. -/
theorem fbCoeff2D_eq_fourierCoeffOn (f : EuclideanSpace ℝ (Fin 2) → ℂ) (q : ℤ) (r : ℝ) :
    fbCoeff2D f q r =
      fourierCoeffOn (by positivity : (0 : ℝ) < 2 * π) (fun θ ↦ f (polarVec2D r θ)) q := by
  rw [fbCoeff2D_def, fourierCoeffOn_eq_integral, sub_zero, one_div, Complex.real_smul,
    Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_ofNat]
  congr 1
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  rw [smul_eq_mul, mul_comm, fourier_coe_apply]
  congr 2
  have hpi : (2 * (π : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  field_simp [hpi]
  push_cast
  ring

private lemma intervalIntegral_shift_zero_two_pi {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {g : ℝ → E} (hg : Function.Periodic g (2 * π)) (c : ℝ) :
    (∫ θ in (0 : ℝ)..(2 * π), g (θ + c)) = ∫ θ in (0 : ℝ)..(2 * π), g θ := by
  have hcomp := intervalIntegral.integral_comp_add_right (a := (0 : ℝ)) (b := 2 * π) g c
  have hper := hg.intervalIntegral_add_eq 0 c
  rw [zero_add] at hcomp
  rw [zero_add, show c + 2 * π = 2 * π + c by ring] at hper
  exact hcomp.trans hper.symm

/-- Action of a planar rotation `so2Rotation γ` on `fbCoeff2D`: precomposing `f` by
`so2Rotation γ` multiplies the `q`-th mode by `exp (i q γ)`. -/
theorem fbCoeff2D_comp_so2Rotation (f : EuclideanSpace ℝ (Fin 2) → ℂ) (γ : ℝ) (q : ℤ) (r : ℝ) :
    fbCoeff2D (fun x ↦ f (Matrix.SpecialOrthogonalGroup.toLinearIsometryEquiv
        (Matrix.SpecialOrthogonalGroup.so2Rotation γ) x)) q r =
      Complex.exp (Complex.I * (q : ℂ) * (γ : ℂ)) * fbCoeff2D f q r := by
  rw [fbCoeff2D_def, fbCoeff2D_def]
  have hper : Function.Periodic
      (fun θ : ℝ ↦ f (polarVec2D r θ) * Complex.exp (-Complex.I * (q : ℂ) * (θ : ℂ))) (2 * π) :=
    fun θ ↦ by
      dsimp only
      have hexp : Complex.exp (-Complex.I * (q : ℂ) * ((θ + 2 * π : ℝ) : ℂ)) =
          Complex.exp (-Complex.I * (q : ℂ) * (θ : ℂ)) := by
        rw [Complex.exp_eq_exp_iff_exists_int]
        exact ⟨-q, by push_cast; ring⟩
      rw [polarVec2D_add_two_pi, hexp]
  have hshift := intervalIntegral_shift_zero_two_pi hper γ
  have hstep : (∫ θ in (0 : ℝ)..(2 * π),
        f (Matrix.SpecialOrthogonalGroup.toLinearIsometryEquiv
          (Matrix.SpecialOrthogonalGroup.so2Rotation γ) (polarVec2D r θ)) *
          Complex.exp (-Complex.I * (q : ℂ) * (θ : ℂ))) =
      Complex.exp (Complex.I * (q : ℂ) * (γ : ℂ)) *
        ∫ θ in (0 : ℝ)..(2 * π),
          f (polarVec2D r (θ + γ)) * Complex.exp (-Complex.I * (q : ℂ) * ((θ + γ : ℝ) : ℂ)) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    rw [toLinearIsometryEquiv_so2Rotation_polarVec2D, mul_left_comm, ← Complex.exp_add]
    congr 2; push_cast; ring
  rw [hstep, hshift]; ring

/-- Action of an inverse planar rotation `(so2Rotation γ)⁻¹` on `fbCoeff2D`: precomposing `f` by
`(so2Rotation γ)⁻¹` multiplies the `q`-th mode by `exp (-i q γ)`. -/
theorem fbCoeff2D_comp_so2Rotation_inv (f : EuclideanSpace ℝ (Fin 2) → ℂ) (γ : ℝ) (q : ℤ) (r : ℝ) :
    fbCoeff2D (fun x ↦ f (Matrix.SpecialOrthogonalGroup.toLinearIsometryEquiv
        (Matrix.SpecialOrthogonalGroup.so2Rotation γ)⁻¹ x)) q r =
      Complex.exp (-Complex.I * (q : ℂ) * (γ : ℂ)) * fbCoeff2D f q r := by
  have h := fbCoeff2D_comp_so2Rotation f (-γ) q r
  simpa [Matrix.SpecialOrthogonalGroup.so2Rotation_neg] using h

/-- **Fourier–Bessel integral theorem (polar form)**: for `f ∈ L¹(ℝ²)`, the `q`-th angular
Fourier–Bessel coefficient of `fourierPhys2D f` at radius `k` is given by the Bessel integral
`(-i)^q * ∫ r > 0, r • ∫ θ in 0..2π, f(r, θ) J_q(r k) e^{-i q θ}`. -/
theorem fbCoeff2D_fourierPhys2D_eq_besselJ_integral {f : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hf : Integrable f volume) (q : ℤ) (k : ℝ) :
    fbCoeff2D (fourierPhys2D f) q k =
      (-Complex.I) ^ q * ∫ r in Ioi (0 : ℝ),
        r • ∫ θ in (0 : ℝ)..(2 * π),
          f (polarVec2D r θ) * (Real.besselJ q (r * k) : ℂ) *
            Complex.exp (-Complex.I * (q : ℂ) * (θ : ℂ)) := by
  let μψ : Measure ℝ := volume.restrict (Ioc (0 : ℝ) (2 * π))
  have hle : (0 : ℝ) ≤ 2 * π := by positivity
  let K : ℝ → EuclideanSpace ℝ (Fin 2) → ℂ := fun ψ y ↦
    Complex.exp (-Complex.I * ((q : ℂ) * (ψ : ℂ) + (⟪y, polarVec2D k ψ⟫_ℝ : ℂ))) * f y
  have hK_int : Integrable (Function.uncurry K) (μψ.prod volume) := by
    have hcont : Continuous fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦
        Complex.exp (-Complex.I * ((q : ℂ) * (p.1 : ℂ) + (⟪p.2, polarVec2D k p.1⟫_ℝ : ℂ))) := by
      have hp : Continuous fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦
          ⟪p.2, polarVec2D k p.1⟫_ℝ :=
        continuous_snd.inner ((continuous_polarVec2D_right k).comp continuous_fst)
      fun_prop
    have hf_prod : Integrable (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ f p.2) (μψ.prod volume) := by
      have hvol : volume (Ioc (0 : ℝ) (2 * π)) < ⊤ := by
        rw [Real.volume_Ioc]
        exact ENNReal.ofReal_lt_top
      have h1 : Integrable (fun _ : ℝ ↦ (1 : ℂ)) μψ := integrableOn_const hvol.ne
      simpa using h1.mul_prod hf
    refine Integrable.bdd_mul (c := 1) hf_prod hcont.aestronglyMeasurable
      (ae_of_all _ fun p ↦ ?_)
    change ‖Complex.exp (-Complex.I * ((q : ℂ) * (p.1 : ℂ) + (⟪p.2, polarVec2D k p.1⟫_ℝ : ℂ)))‖ ≤ 1
    rw [show -Complex.I * ((q : ℂ) * (p.1 : ℂ) + (⟪p.2, polarVec2D k p.1⟫_ℝ : ℂ)) =
        (((-((q : ℝ) * p.1 + ⟪p.2, polarVec2D k p.1⟫_ℝ)) : ℝ) : ℂ) * Complex.I by
          push_cast; ring, Complex.norm_exp_ofReal_mul_I]
  have hfub := integral_integral_swap hK_int
  have hlhs_eq : fbCoeff2D (fourierPhys2D f) q k =
      (2 * (π : ℂ))⁻¹ * ∫ ψ, (∫ x : EuclideanSpace ℝ (Fin 2), K ψ x) ∂μψ := by
    rw [fbCoeff2D_def, intervalIntegral.integral_of_le hle]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioc fun ψ _ ↦ ?_
    rw [fourierPhys2D_def, mul_comm, ← integral_const_mul]
    congr 1 with x
    dsimp only [K]
    rw [← mul_assoc, ← Complex.exp_add]
    congr 2; ring
  have hinner_eval : ∀ x : EuclideanSpace ℝ (Fin 2),
      (∫ ψ, K ψ x ∂μψ) =
        f x * ∫ ψ in (0 : ℝ)..(2 * π),
          Complex.exp (-Complex.I * ((q : ℂ) * (ψ : ℂ) + (⟪x, polarVec2D k ψ⟫_ℝ : ℂ))) := by
    intro x
    rw [← intervalIntegral.integral_of_le hle]
    have hpull : (∫ ψ in (0 : ℝ)..(2 * π), K ψ x) =
        (∫ ψ in (0 : ℝ)..(2 * π),
          Complex.exp (-Complex.I * ((q : ℂ) * (ψ : ℂ) + (⟪x, polarVec2D k ψ⟫_ℝ : ℂ)))) * f x :=
      intervalIntegral.integral_mul_const _ _
    rw [hpull, mul_comm]
  have hg_int : Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ ∫ ψ, K ψ x ∂μψ) volume :=
    hK_int.integral_prod_right
  rw [hlhs_eq, hfub, integral_eq_polar_euclideanFinTwo_zero_two_pi hg_int, ← integral_const_mul]
  have h2pi_ne : (2 * (π : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  rw [← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
  rw [Complex.real_smul, Complex.real_smul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  rw [hinner_eval (polarVec2D r θ)]
  have hang : (∫ ψ in (0 : ℝ)..(2 * π),
        Complex.exp (-Complex.I * ((q : ℂ) * (ψ : ℂ) +
          (⟪polarVec2D r θ, polarVec2D k ψ⟫_ℝ : ℂ)))) =
      2 * (π : ℂ) * (-Complex.I) ^ q * (Real.besselJ q (r * k) : ℂ) *
        Complex.exp (-Complex.I * (q : ℂ) * (θ : ℂ)) := by
    have hrew : (∫ ψ in (0 : ℝ)..(2 * π),
          Complex.exp (-Complex.I * ((q : ℂ) * (ψ : ℂ) +
            (⟪polarVec2D r θ, polarVec2D k ψ⟫_ℝ : ℂ)))) =
        ∫ ψ in (0 : ℝ)..(2 * π),
          Complex.exp (Complex.I * (((-q : ℤ) : ℂ) * (ψ : ℂ) -
            ((r * k : ℝ) : ℂ) * Real.cos (ψ - θ))) := by
      refine intervalIntegral.integral_congr fun ψ _ ↦ ?_
      rw [inner_polarVec2D, show θ - ψ = -(ψ - θ) by ring, Real.cos_neg]
      congr 1; push_cast; ring
    rw [hrew, Complex.integral_exp_angular_sub_besselJ_zero_two_pi (-q) θ ((r * k : ℝ) : ℂ),
      ← Real.ofReal_besselJ_intCast, Real.besselJ_neg_int]
    have hpow : (-Complex.I : ℂ) ^ (-q) * ((-1 : ℝ) : ℂ) ^ q = (-Complex.I : ℂ) ^ q := by
      have h1 : (-Complex.I : ℂ) ^ (-q) = Complex.I ^ q := by
        rw [zpow_neg, ← inv_zpow]
        congr 1
        simp [inv_neg, Complex.inv_I]
      rw [h1, show ((-1 : ℝ) : ℂ) = (-1 : ℂ) by norm_num, ← mul_zpow]
      congr 1; ring
    push_cast
    rw [show 2 * (π : ℂ) * (-Complex.I) ^ (-q) * Complex.exp (Complex.I * (-q : ℂ) * (θ : ℂ)) *
          ((-1 : ℂ) ^ q * (Real.besselJ q (r * k) : ℂ)) =
        2 * (π : ℂ) * ((-Complex.I) ^ (-q) * (-1 : ℂ) ^ q) * (Real.besselJ q (r * k) : ℂ) *
          Complex.exp (-Complex.I * (q : ℂ) * (θ : ℂ)) by
      have hexp : Complex.exp (Complex.I * (-q : ℂ) * (θ : ℂ)) =
          Complex.exp (-Complex.I * (q : ℂ) * (θ : ℂ)) := by congr 1; ring
      rw [hexp]; ring]
    rw [show ((-1 : ℂ) ^ q) = ((-1 : ℝ) : ℂ) ^ q by norm_num, hpow]
  rw [hang]
  field_simp [h2pi_ne]

/-- **Fourier–Bessel–Hankel theorem**: for `f ∈ L¹(ℝ²)`, the `q`-th Fourier–Bessel coefficient
of `fourierPhys2D f` is `2π (-i)^q` times the order-`q` Hankel transform of `fbCoeff2D f q`. -/
theorem fbCoeff2D_fourierPhys2D_eq_hankelTransform {f : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hf : Integrable f volume) (q : ℤ) (k : ℝ) :
    fbCoeff2D (fourierPhys2D f) q k =
      2 * (π : ℂ) * (-Complex.I) ^ q * hankelTransform q (fbCoeff2D f q) k := by
  rw [fbCoeff2D_fourierPhys2D_eq_besselJ_integral hf q k, hankelTransform_def]
  have h2pi_ne : (2 * (π : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hint_eq : (∫ r in Ioi (0 : ℝ),
        r • ∫ θ in (0 : ℝ)..(2 * π),
          f (polarVec2D r θ) * (Real.besselJ q (r * k) : ℂ) *
            Complex.exp (-Complex.I * (q : ℂ) * (θ : ℂ))) =
      2 * (π : ℂ) *
        ∫ r in Ioi (0 : ℝ),
          fbCoeff2D f q r * (Real.besselJ q (r * k) : ℂ) * (r : ℂ) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
    rw [fbCoeff2D_def, Complex.real_smul]
    have hpull : (∫ θ in (0 : ℝ)..(2 * π),
          f (polarVec2D r θ) * (Real.besselJ q (r * k) : ℂ) *
            Complex.exp (-Complex.I * (q : ℂ) * (θ : ℂ))) =
        (Real.besselJ q (r * k) : ℂ) *
          ∫ θ in (0 : ℝ)..(2 * π),
            f (polarVec2D r θ) * Complex.exp (-Complex.I * (q : ℂ) * (θ : ℂ)) := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun θ _ ↦ by ring
    rw [hpull]
    field_simp [h2pi_ne]
  rw [hint_eq]
  ring

end FourierBessel2D

/-! ### Section 4: Ring Parseval identity and pointwise Fourier–Bessel reconstruction -/

section RingParseval

/-- **Ring Parseval norm identity** for `fbCoeff2D`: for any function square-integrable on the
circle of radius `r`, `∑_{q ∈ ℤ} ‖fbCoeff2D f q r‖² = (2π)⁻¹ ∫_0^{2π} ‖f(r, θ)‖² dθ`. -/
theorem hasSum_fbCoeff2D_norm_sq {f : EuclideanSpace ℝ (Fin 2) → ℂ} {r : ℝ}
    (hL2 : MemLp (fun θ : ℝ ↦ f (polarVec2D r θ)) 2 (volume.restrict (Ioc (0 : ℝ) (2 * π)))) :
    HasSum (fun q : ℤ ↦ ‖fbCoeff2D f q r‖ ^ 2)
      ((2 * π)⁻¹ * ∫ θ in (0 : ℝ)..(2 * π), ‖f (polarVec2D r θ)‖ ^ 2) := by
  have h := hasSum_sq_fourierCoeffOn (by positivity : (0 : ℝ) < 2 * π) hL2
  simp_rw [← fbCoeff2D_eq_fourierCoeffOn, sub_zero, smul_eq_mul] at h
  exact h

/-- **Ring Parseval inner-product identity** for `fbCoeff2D`: for any `f, g` square-integrable on
the circle of radius `r`,
`∑_{q ∈ ℤ} star (fbCoeff2D f q r) * fbCoeff2D g q r = (2π)⁻¹ ∫_0^{2π} star (f(r,θ)) * g(r,θ) dθ`. -/
theorem hasSum_fbCoeff2D_star_mul {f g : EuclideanSpace ℝ (Fin 2) → ℂ} {r : ℝ}
    (hf : MemLp (fun θ : ℝ ↦ f (polarVec2D r θ)) 2 (volume.restrict (Ioc (0 : ℝ) (2 * π))))
    (hg : MemLp (fun θ : ℝ ↦ g (polarVec2D r θ)) 2 (volume.restrict (Ioc (0 : ℝ) (2 * π)))) :
    HasSum (fun q : ℤ ↦ star (fbCoeff2D f q r) * fbCoeff2D g q r)
      ((2 * (π : ℂ))⁻¹ *
        ∫ θ in (0 : ℝ)..(2 * π), star (f (polarVec2D r θ)) * g (polarVec2D r θ)) := by
  have : Fact (0 < 2 * π) := ⟨by positivity⟩
  have hf' : MemLp (fun θ : ℝ ↦ f (polarVec2D r θ)) 2
      (volume.restrict (Ioc (0 : ℝ) (0 + 2 * π))) := by simpa only [zero_add] using hf
  have hg' : MemLp (fun θ : ℝ ↦ g (polarVec2D r θ)) 2
      (volume.restrict (Ioc (0 : ℝ) (0 + 2 * π))) := by simpa only [zero_add] using hg
  have hfl := hf'.memLp_liftIoc.haarAddCircle
  have hgl := hg'.memLp_liftIoc.haarAddCircle
  have hsum := fourierBasis.hasSum_inner_mul_inner hfl.toLp hgl.toLp
  have hterm : (fun q : ℤ ↦ ⟪hfl.toLp, fourierBasis q⟫_ℂ * ⟪fourierBasis q, hgl.toLp⟫_ℂ) =
      fun q : ℤ ↦ star (fbCoeff2D f q r) * fbCoeff2D g q r := by
    ext q
    have h1 : ⟪hfl.toLp, fourierBasis q⟫_ℂ = star (fourierBasis.repr hfl.toLp q) := by
      rw [fourierBasis.repr_apply_apply, Complex.star_def, inner_conj_symm]
    have h2 : ⟪fourierBasis q, hgl.toLp⟫_ℂ = fourierBasis.repr hgl.toLp q :=
      (fourierBasis.repr_apply_apply hgl.toLp q).symm
    rw [h1, h2, fourierBasis_repr, fourierBasis_repr,
      fourierCoeff_congr_ae hfl.coeFn_toLp, fourierCoeff_congr_ae hgl.coeFn_toLp,
      fourierCoeff_liftIoc_eq, fourierCoeff_liftIoc_eq]
    simp only [zero_add, ← fbCoeff2D_eq_fourierCoeffOn]
  have hrhs : ⟪hfl.toLp, hgl.toLp⟫_ℂ =
      (2 * (π : ℂ))⁻¹ *
        ∫ θ in (0 : ℝ)..(2 * π), star (f (polarVec2D r θ)) * g (polarVec2D r θ) := by
    rw [L2.inner_def]
    have hae : (∫ t : AddCircle (2 * π), ⟪(hfl.toLp : AddCircle (2 * π) → ℂ) t,
          (hgl.toLp : AddCircle (2 * π) → ℂ) t⟫_ℂ ∂AddCircle.haarAddCircle) =
        ∫ t : AddCircle (2 * π),
          AddCircle.liftIoc (2 * π) 0
            (fun θ : ℝ ↦ star (f (polarVec2D r θ)) * g (polarVec2D r θ)) t
            ∂AddCircle.haarAddCircle := by
      refine integral_congr_ae ?_
      filter_upwards [hfl.coeFn_toLp, hgl.coeFn_toLp] with t ht1 ht2
      rw [ht1, ht2, RCLike.inner_apply, Complex.star_def, mul_comm]
      obtain ⟨θ, hθ, rfl⟩ := AddCircle.eq_coe_Ioc t
      have hθ' : θ ∈ Ioc (0 : ℝ) (0 + 2 * π) := by simpa only [zero_add] using hθ
      rw [AddCircle.liftIoc_coe_apply hθ', AddCircle.liftIoc_coe_apply hθ',
        AddCircle.liftIoc_coe_apply hθ']
    rw [hae, AddCircle.integral_haarAddCircle, AddCircle.integral_liftIoc_eq_intervalIntegral,
      zero_add, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_ofNat]
  rwa [hterm, hrhs] at hsum

/-- `tsum` form of the ring Parseval inner-product identity. -/
theorem tsum_fbCoeff2D_star_mul {f g : EuclideanSpace ℝ (Fin 2) → ℂ} {r : ℝ}
    (hf : MemLp (fun θ : ℝ ↦ f (polarVec2D r θ)) 2 (volume.restrict (Ioc (0 : ℝ) (2 * π))))
    (hg : MemLp (fun θ : ℝ ↦ g (polarVec2D r θ)) 2 (volume.restrict (Ioc (0 : ℝ) (2 * π)))) :
    ∑' q : ℤ, star (fbCoeff2D f q r) * fbCoeff2D g q r =
      (2 * (π : ℂ))⁻¹ *
        ∫ θ in (0 : ℝ)..(2 * π), star (f (polarVec2D r θ)) * g (polarVec2D r θ) :=
  (hasSum_fbCoeff2D_star_mul hf hg).tsum_eq

/-- **Pointwise Fourier–Bessel reconstruction on a ring**: if `θ ↦ f (polarVec2D r θ)` is
continuous and its Fourier–Bessel coefficients are summable, then
`∑_{q ∈ ℤ} fbCoeff2D f q r * exp (i q θ) = f (polarVec2D r θ)` at every angle `θ`. -/
theorem hasSum_fbCoeff2D_eval {f : EuclideanSpace ℝ (Fin 2) → ℂ} {r : ℝ}
    (hf : Continuous fun θ : ℝ ↦ f (polarVec2D r θ))
    (hsum : Summable fun q : ℤ ↦ fbCoeff2D f q r) (θ : ℝ) :
    HasSum (fun q : ℤ ↦ fbCoeff2D f q r * Complex.exp (Complex.I * (q : ℂ) * (θ : ℂ)))
      (f (polarVec2D r θ)) := by
  have : Fact (0 < 2 * π) := ⟨by positivity⟩
  have hper : Function.Periodic (fun ψ : ℝ ↦ f (polarVec2D r ψ)) (2 * π) :=
    (periodic_polarVec2D r).comp f
  let g : C(AddCircle (2 * π), ℂ) :=
    ⟨hper.lift, continuous_coinduced_dom.mpr (hf.congr fun ψ ↦ (hper.lift_coe ψ).symm)⟩
  have hcoeff : ∀ q : ℤ, fourierCoeff g q = fbCoeff2D f q r := fun q ↦ by
    rw [fbCoeff2D_def, fourierCoeff_eq_intervalIntegral g q 0, zero_add, one_div,
      Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_ofNat]
    congr 1
    refine intervalIntegral.integral_congr fun ψ _ ↦ ?_
    rw [smul_eq_mul, mul_comm, fourier_coe_apply]
    change hper.lift (ψ : AddCircle (2 * π)) * _ = _
    rw [hper.lift_coe]
    congr 2
    have h2pi : (2 * (π : ℂ)) ≠ 0 :=
      mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    field_simp [h2pi]
    push_cast
    ring
  have hsumm_g : Summable (fourierCoeff g) := by
    simpa [funext hcoeff] using hsum
  have hpt := has_pointwise_sum_fourier_series_of_summable hsumm_g (θ : AddCircle (2 * π))
  have hterm : (fun q : ℤ ↦ fourierCoeff g q • fourier q (θ : AddCircle (2 * π))) =
      fun q : ℤ ↦ fbCoeff2D f q r * Complex.exp (Complex.I * (q : ℂ) * (θ : ℂ)) := by
    ext q
    rw [hcoeff q, smul_eq_mul, fourier_coe_apply]
    congr 2
    have h2pi : (2 * (π : ℂ)) ≠ 0 :=
      mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    field_simp [h2pi]
    push_cast
    ring
  have hgθ : g (θ : AddCircle (2 * π)) = f (polarVec2D r θ) := hper.lift_coe θ
  rwa [hterm, hgθ] at hpt

end RingParseval

/-! ### Section 5: Positive and negative witnesses -/

section Witnesses

/-- Exact Fourier–Bessel coefficients of `gaussianAngularMode n` on every positive ring `r > 0`:
`exp (-r² / 2)` at `q = n` and `0` for `q ≠ n`. -/
theorem fbCoeff2D_gaussianAngularMode (n q : ℤ) {r : ℝ} (hr : 0 < r) :
    fbCoeff2D (gaussianAngularMode n) q r =
      if q = n then ((Real.exp (-(r ^ 2) / 2) : ℝ) : ℂ) else 0 := by
  rw [fbCoeff2D_def]
  have hrew : (∫ θ in (0 : ℝ)..(2 * π),
        gaussianAngularMode n (polarVec2D r θ) *
          Complex.exp (-Complex.I * (q : ℂ) * (θ : ℂ))) =
      ((Real.exp (-(r ^ 2) / 2) : ℝ) : ℂ) *
        ∫ θ in (0 : ℝ)..(2 * π), Complex.exp (Complex.I * (((n - q : ℤ) : ℂ) * (θ : ℂ))) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    rw [gaussianAngularMode_polar n hr θ, mul_assoc, ← Complex.exp_add]
    congr 2; push_cast; ring
  have hint : (∫ θ in (0 : ℝ)..(2 * π),
        Complex.exp (Complex.I * (((n - q : ℤ) : ℂ) * (θ : ℂ)))) =
      if q = n then 2 * (π : ℂ) else 0 := by
    have hper : Function.Periodic
        (fun θ : ℝ ↦ Complex.exp (Complex.I * (((n - q : ℤ) : ℂ) * (θ : ℂ)))) (2 * π) :=
      fun θ ↦ by
        dsimp only
        rw [Complex.exp_eq_exp_iff_exists_int]
        exact ⟨n - q, by push_cast; ring⟩
    have hshift : (∫ θ in (0 : ℝ)..(2 * π),
          Complex.exp (Complex.I * (((n - q : ℤ) : ℂ) * (θ : ℂ)))) =
        ∫ θ in (-π)..π, Complex.exp (Complex.I * (((n - q : ℤ) : ℂ) * (θ : ℂ))) := by
      have h := hper.intervalIntegral_add_eq 0 (-π)
      rwa [zero_add, show -π + 2 * π = π by ring] at h
    rw [hshift, integral_exp_angular_besselJ_zero_arg (n - q)]
    by_cases hqn : q = n
    · subst hqn; simp
    · have hne : n - q ≠ 0 := sub_ne_zero.mpr (Ne.symm hqn)
      simp [hqn, hne]
  rw [hrew, hint]
  split_ifs with hqn
  · have h2pi : (2 * (π : ℂ)) ≠ 0 :=
      mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    field_simp [h2pi]
  · simp

/-- Non-vacuity and sharpness witness: exhibits an integrable function on `ℝ²` and a positive
radius `r = 1` with one nonzero Fourier–Bessel coefficient and one vanishing coefficient. -/
theorem exists_fbCoeff2D_nonzero_and_zero :
    ∃ f : EuclideanSpace ℝ (Fin 2) → ℂ,
      Integrable f volume ∧ fbCoeff2D f 1 1 ≠ 0 ∧ fbCoeff2D f 0 1 = 0 := by
  refine ⟨gaussianAngularMode 1, integrable_gaussianAngularMode 1, ?_, ?_⟩
  · rw [fbCoeff2D_gaussianAngularMode 1 1 one_pos]
    simp
  · rw [fbCoeff2D_gaussianAngularMode 1 0 one_pos]
    simp

end Witnesses

end MeasureTheory
