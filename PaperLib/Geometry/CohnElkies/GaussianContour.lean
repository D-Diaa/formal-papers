module

public import PaperLib.Geometry.CohnElkies.LinearProgrammingBound
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.NumberTheory.ModularForms.Basic

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Oscillating 24D Gaussian Schwartz Integrals and Upper-Half-Plane Contours

This module develops the 24-dimensional oscillating Gaussian Schwartz family on `ℍ`, parametric
Schwartz integration along oblique and imaginary-axis contours, and upper-half-plane contour
deformation and Möbius transformation identities.

## Main declarations

* `EuclideanGeometry.upperHalfGaussian24`, `EuclideanGeometry.fourier_upperHalfGaussian24`,
  `EuclideanGeometry.fourier_upperHalfGaussian24_eq_modular_S`,
  `EuclideanGeometry.exists_temperate_seminorm_upperHalfGaussian24`.
* `EuclideanGeometry.schwartzGaussianIntegral`,
  `EuclideanGeometry.fourier_schwartzGaussianIntegral`,
  `EuclideanGeometry.schwartzObliqueIntegral`, `EuclideanGeometry.schwartzImagRayIntegral`,
  `EuclideanGeometry.fourier_schwartzObliqueIntegral_zero`,
  `EuclideanGeometry.fourier_schwartzImagRayIntegral`,
  `EuclideanGeometry.fourier_schwartzObliqueIntegral_moebius`.
* `EuclideanGeometry.isExactOn_im_pos`, `EuclideanGeometry.integral_Ioi_one_eq_integral_Ioo_inv`,
  `EuclideanGeometry.integral_vertical_ray_eq_oblique_add_imag_ray`,
  `EuclideanGeometry.integral_moebius_oblique_eq_oblique`.
-/

public section

open Complex Filter Function MeasureTheory Metric Set
open scoped ContDiff FourierTransform Interval Manifold Nat Real RealInnerProductSpace
open scoped SchwartzMap Topology
open UpperHalfPlane hiding I

namespace EuclideanGeometry

/-! ### 1. The 24D oscillating Gaussian Schwartz family -/

section OscillatingGaussian24

private lemma neg_pi_mul_I_mul_re (z : ℍ) : (-(Real.pi : ℂ) * I * z).re = Real.pi * z.im := by
  simp [Complex.mul_re, Complex.mul_im]

private lemma neg_pi_mul_I_mul_re_pos (z : ℍ) : 0 < (-(Real.pi : ℂ) * I * z).re := by
  rw [neg_pi_mul_I_mul_re]; exact mul_pos Real.pi_pos z.im_pos

private lemma norm_iteratedFDeriv_real_cexp (n : ℕ) (w : ℂ) :
    ‖iteratedFDeriv ℝ n Complex.exp w‖ = ‖Complex.exp w‖ := by
  rw [← ((Complex.contDiff_exp (𝕜 := ℂ) (n := n)).contDiffAt).restrictScalars_iteratedFDeriv
      (𝕜 := ℝ), Function.comp_apply, ContinuousMultilinearMap.norm_restrictScalars,
    norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_eq_iterate, Complex.iter_deriv_exp]

private lemma uniform_one_add_pow_mul_exp_neg_sq {a : ℝ} (ha : 0 < a) (m : ℕ) {r : ℝ}
    (hr : 0 ≤ r) :
    (1 + r) ^ m * Real.exp (-a * r ^ 2) ≤ (4 * (1 + a⁻¹)) ^ m * (m ! * Real.exp 1) := by
  set u := a * r ^ 2; have hu : 0 ≤ u := by positivity
  have h1 : a⁻¹ * u = r ^ 2 := by dsimp only [u]; rw [← mul_assoc, inv_mul_cancel₀ ha.ne', one_mul]
  have hpow1 : (1 + r) ^ m ≤ (2 * (1 + a⁻¹)) ^ m * (1 + u) ^ m := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity)
      (by nlinarith [sq_nonneg (r - 1), inv_pos.mpr ha, h1]) m
  have hv := (div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos m))).mp
    (Real.pow_div_factorial_le_exp ((1 + u) / 2) (by positivity) m)
  have hpowu : (1 + u) ^ m ≤ 2 ^ m * (m ! * Real.exp ((1 + u) / 2)) := by
    rw [show (1 + u) ^ m = 2 ^ m * ((1 + u) / 2) ^ m by rw [← mul_pow]; congr 1; ring]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hexp : Real.exp ((1 + u) / 2) * Real.exp (-u) ≤ Real.exp 1 := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
  rw [show Real.exp (-a * r ^ 2) = Real.exp (-u) by dsimp only [u]; ring_nf]
  refine ((mul_le_mul_of_nonneg_right
    (hpow1.trans (mul_le_mul_of_nonneg_left hpowu (by positivity))) (Real.exp_pos _).le).trans_eq
    (show _ = (4 * (1 + a⁻¹)) ^ m * (m ! * (Real.exp ((1 + u) / 2) * Real.exp (-u))) by
      rw [show (4 * (1 + a⁻¹)) ^ m = (2 * (1 + a⁻¹)) ^ m * 2 ^ m by rw [← mul_pow]; ring]
      ring)).trans (by gcongr)

private lemma norm_exp_pi_mul_I_sq (z : ℍ) (x : EuclideanSpace ℝ (Fin 24)) :
    ‖cexp ((Real.pi : ℂ) * I * (‖x‖ : ℂ) ^ 2 * (z : ℂ))‖ =
      Real.exp (-Real.pi * z.im * ‖x‖ ^ 2) := by
  rw [Complex.norm_exp]; congr 1
  rw [show ((‖x‖ : ℂ) ^ 2) = ((‖x‖ ^ 2 : ℝ) : ℂ) by push_cast; rfl]
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, UpperHalfPlane.coe_im]; ring

private lemma exists_temperate_seminorm_raw (k n : ℕ) :
    ∃ M : ℕ, ∃ C > 0, ∀ (z : ℍ) (x : EuclideanSpace ℝ (Fin 24)),
      ‖x‖ ^ k * ‖iteratedFDeriv ℝ n
        (fun y : EuclideanSpace ℝ (Fin 24) ↦
          cexp ((Real.pi : ℂ) * I * (‖y‖ : ℂ) ^ 2 * (z : ℂ))) x‖ ≤
        C * (1 + ‖(z : ℂ)‖) ^ M * (1 + z.im⁻¹) ^ M := by
  let V := EuclideanSpace ℝ (Fin 24)
  let q : V → ℂ := fun x ↦ ((‖x‖ ^ 2 : ℝ) : ℂ)
  have hq_smooth : ContDiff ℝ ∞ q := Complex.ofRealCLM.contDiff.comp (contDiff_norm_sq ℝ)
  obtain ⟨k₁, C₁, _, h₁⟩ := (Complex.hasTemperateGrowth_ofReal.comp
    (Function.hasTemperateGrowth_norm_sq V)).norm_iteratedFDeriv_le_uniform n
  let m := k + k₁ * n; let M := max n m; let K₀ : ℝ := 1 + Real.pi * C₁
  let C : ℝ := 1 + n ! * K₀ ^ n * (4 ^ m * (m ! * Real.exp 1))
  refine ⟨M, C, by positivity, fun z x ↦ ?_⟩
  let cz : ℂ := (Real.pi : ℂ) * I * (z : ℂ)
  let Lz : ℂ →L[ℝ] ℂ := ContinuousLinearMap.mul ℝ ℂ cz
  have hLz_norm : ‖Lz‖ ≤ Real.pi * ‖(z : ℂ)‖ :=
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ by
      simp [Lz, abs_of_pos Real.pi_pos, cz, mul_assoc]
  let fz : V → ℂ := fun y ↦ Lz (q y)
  have hD : ∀ i, 1 ≤ i → i ≤ n →
      ‖iteratedFDeriv ℝ i fz x‖ ≤ (K₀ * (1 + ‖(z : ℂ)‖) * (1 + ‖x‖) ^ k₁) ^ i := fun i hi hin ↦ by
    have hle1 : ‖iteratedFDeriv ℝ i fz x‖ ≤ ‖Lz‖ * ‖iteratedFDeriv ℝ i q x‖ := by
      change ‖iteratedFDeriv ℝ i (Lz ∘ q) x‖ ≤ _
      rw [Lz.iteratedFDeriv_comp_left (hq_smooth.contDiffAt (x := x)) (i := i) (mod_cast le_top)]
      exact ContinuousLinearMap.norm_compContinuousMultilinearMap_le Lz _
    have hle2 : ‖Lz‖ * ‖iteratedFDeriv ℝ i q x‖ ≤ K₀ * (1 + ‖(z : ℂ)‖) * (1 + ‖x‖) ^ k₁ :=
      (mul_le_mul hLz_norm (h₁ i hin x) (norm_nonneg _) (by positivity)).trans
        ((by ring : (Real.pi * ‖(z : ℂ)‖) * (C₁ * (1 + ‖x‖) ^ k₁) =
          (Real.pi * C₁ * ‖(z : ℂ)‖) * (1 + ‖x‖) ^ k₁).le.trans (mul_le_mul_of_nonneg_right
          (by dsimp only [K₀]; nlinarith [Real.pi_pos, norm_nonneg (z : ℂ)]) (by positivity)))
    have hbase_one : 1 ≤ K₀ * (1 + ‖(z : ℂ)‖) * (1 + ‖x‖) ^ k₁ :=
      one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (by dsimp only [K₀]; nlinarith [Real.pi_pos])
          (by linarith [norm_nonneg (z : ℂ)])) (one_le_pow₀ (by linarith [norm_nonneg x]))
    exact hle1.trans (hle2.trans (le_self_pow₀ hbase_one (by omega)))
  have hcoe : (fun y : V ↦ cexp ((Real.pi : ℂ) * I * (‖y‖ : ℂ) ^ 2 * (z : ℂ))) =
      Complex.exp ∘ fz := by
    ext y; simp only [Function.comp_apply, fz, Lz, ContinuousLinearMap.mul_apply', cz, q]
    congr 1; push_cast; ring
  have hcomp := norm_iteratedFDeriv_comp_le contDiff_exp (Lz.contDiff.comp hq_smooth)
    (mod_cast le_top) x (fun i _ ↦ (norm_iteratedFDeriv_real_cexp i (fz x)).le) hD
  have hexp_norm : ‖cexp (fz x)‖ = Real.exp (-Real.pi * z.im * ‖x‖ ^ 2) := by
    rw [← Function.comp_apply (f := Complex.exp), ← hcoe, norm_exp_pi_mul_I_sq]
  have him_pos : 0 < z.im := z.im_pos; have him_inv_pos : 0 < z.im⁻¹ := inv_pos.mpr him_pos
  have hpi_inv : 1 + (Real.pi * z.im)⁻¹ ≤ 1 + z.im⁻¹ :=
    add_le_add_right (inv_anti₀ him_pos (by nlinarith [Real.two_le_pi, him_pos])) 1
  have hpow_z : (1 + ‖(z : ℂ)‖) ^ n ≤ (1 + ‖(z : ℂ)‖) ^ M :=
    pow_le_pow_right₀ (by linarith [norm_nonneg (z : ℂ)]) (le_max_left n m)
  have hpow_im : (1 + z.im⁻¹) ^ m ≤ (1 + z.im⁻¹) ^ M :=
    pow_le_pow_right₀ (by linarith) (le_max_right n m)
  have hgauss' : (1 + ‖x‖) ^ m * Real.exp (-Real.pi * z.im * ‖x‖ ^ 2) ≤
      4 ^ m * (m ! * Real.exp 1) * (1 + z.im⁻¹) ^ M := by
    rw [show -Real.pi * z.im * ‖x‖ ^ 2 = -(Real.pi * z.im) * ‖x‖ ^ 2 by ring]
    refine (uniform_one_add_pow_mul_exp_neg_sq (mul_pos Real.pi_pos him_pos) m
      (norm_nonneg x)).trans ?_
    rw [mul_pow, show 4 ^ m * (1 + (Real.pi * z.im)⁻¹) ^ m * (m ! * Real.exp 1) =
      4 ^ m * (m ! * Real.exp 1) * (1 + (Real.pi * z.im)⁻¹) ^ m by ring]
    exact mul_le_mul_of_nonneg_left
      ((pow_le_pow_left₀ (by positivity) hpi_inv m).trans hpow_im) (by positivity)
  have hK0_nonneg : 0 ≤ K₀ := by dsimp only [K₀]; positivity
  rw [hcoe]
  refine ((show ‖x‖ ^ k * ‖iteratedFDeriv ℝ n (Complex.exp ∘ fz) x‖ ≤
      (1 + ‖x‖) ^ k * (n ! * Real.exp (-Real.pi * z.im * ‖x‖ ^ 2) *
        (K₀ * (1 + ‖(z : ℂ)‖) * (1 + ‖x‖) ^ k₁) ^ n) by
    rw [← hexp_norm]; exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg x) (by linarith) k)
      hcomp (norm_nonneg _) (by positivity)).trans_eq
    (show _ = n ! * K₀ ^ n * (1 + ‖(z : ℂ)‖) ^ n *
        ((1 + ‖x‖) ^ m * Real.exp (-Real.pi * z.im * ‖x‖ ^ 2)) by
      simp only [m, mul_pow, ← pow_mul, pow_add]; ring)).trans ?_
  refine (mul_le_mul (mul_le_mul_of_nonneg_left hpow_z (by positivity)) hgauss'
    (by positivity) (by positivity)).trans ?_
  rw [show n ! * K₀ ^ n * (1 + ‖(z : ℂ)‖) ^ M * (4 ^ m * (m ! * Real.exp 1) * (1 + z.im⁻¹) ^ M) =
    (n ! * K₀ ^ n * (4 ^ m * (m ! * Real.exp 1))) * (1 + ‖(z : ℂ)‖) ^ M * (1 + z.im⁻¹) ^ M by ring]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (by dsimp only [C]; linarith) (by positivity)) (by positivity)

/-- Oscillating 24-dimensional Gaussian `x ↦ exp(π i ‖x‖² z)` on `EuclideanSpace ℝ (Fin 24)` for
`z : ℍ` as a complex-valued Schwartz function. -/
noncomputable def upperHalfGaussian24 (z : ℍ) : 𝓢(EuclideanSpace ℝ (Fin 24), ℂ) where
  toFun x := cexp ((Real.pi : ℂ) * I * (‖x‖ : ℂ) ^ 2 * (z : ℂ))
  smooth' := by
    have h : ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin 24) ↦ ((‖x‖ ^ 2 : ℝ) : ℂ) :=
      Complex.ofRealCLM.contDiff.comp (contDiff_norm_sq ℝ)
    simp only [Complex.ofReal_pow] at h
    exact contDiff_exp.comp ((contDiff_const.mul h).mul contDiff_const)
  decay' k n := by
    obtain ⟨M, C, _, hMC⟩ := exists_temperate_seminorm_raw k n
    exact ⟨C * (1 + ‖(z : ℂ)‖) ^ M * (1 + z.im⁻¹) ^ M, hMC z⟩

/-- Pointwise evaluation of `upperHalfGaussian24`. -/
@[simp] theorem upperHalfGaussian24_apply (z : ℍ) (x : EuclideanSpace ℝ (Fin 24)) :
    upperHalfGaussian24 z x = cexp ((Real.pi : ℂ) * I * (‖x‖ : ℂ) ^ 2 * (z : ℂ)) := by rfl

/-- Unfolding characterization of `EuclideanGeometry.upperHalfGaussian24` via function coercion. -/
theorem upperHalfGaussian24_def (z : ℍ) :
    ((upperHalfGaussian24 z : 𝓢(EuclideanSpace ℝ (Fin 24), ℂ)) : EuclideanSpace ℝ (Fin 24) → ℂ) =
      fun x ↦ cexp ((Real.pi : ℂ) * I * (‖x‖ : ℂ) ^ 2 * (z : ℂ)) := by rfl

/-- Value of `upperHalfGaussian24 z` at the origin. -/
theorem upperHalfGaussian24_zero (z : ℍ) : upperHalfGaussian24 z 0 = 1 := by simp

/-- Evenness of `upperHalfGaussian24 z`. -/
theorem upperHalfGaussian24_neg (z : ℍ) (x : EuclideanSpace ℝ (Fin 24)) :
    upperHalfGaussian24 z (-x) = upperHalfGaussian24 z x := by simp

/-- Non-vanishing witness for `upperHalfGaussian24 z` in `𝓢(EuclideanSpace ℝ (Fin 24), ℂ)`. -/
theorem upperHalfGaussian24_ne_zero (z : ℍ) : upperHalfGaussian24 z ≠ 0 := fun h ↦ by
  have h0 := upperHalfGaussian24_zero z; rw [h, zero_apply] at h0; exact zero_ne_one h0

/-- Pointwise norm of `upperHalfGaussian24 z x`, exhibiting Gaussian decay governed by `z.im`. -/
theorem norm_upperHalfGaussian24 (z : ℍ) (x : EuclideanSpace ℝ (Fin 24)) :
    ‖upperHalfGaussian24 z x‖ = Real.exp (-Real.pi * z.im * ‖x‖ ^ 2) :=
  norm_exp_pi_mul_I_sq z x

/-- **24D Gaussian Fourier transform**: for `z ∈ ℍ`, the 24-dimensional Fourier transform of
`x ↦ exp(π i ‖x‖² z)` is `y ↦ z⁻¹² exp(π i ‖y‖² (-1 / z))`. -/
theorem fourier_upperHalfGaussian24 (z : ℍ) (y : EuclideanSpace ℝ (Fin 24)) :
    𝓕 (upperHalfGaussian24 z) y =
      (z : ℂ) ^ (-12 : ℤ) * cexp ((Real.pi : ℂ) * I * (‖y‖ : ℂ) ^ 2 * (-1 / (z : ℂ))) := by
  have hcoe : ((upperHalfGaussian24 z : 𝓢(EuclideanSpace ℝ (Fin 24), ℂ)) :
      EuclideanSpace ℝ (Fin 24) → ℂ) =
      fun x ↦ cexp (-(-(Real.pi : ℂ) * I * (z : ℂ)) * ‖x‖ ^ 2) := by
    ext x; rw [upperHalfGaussian24_apply]; congr 1; ring
  rw [SchwartzMap.fourier_coe, hcoe,
    fourier_gaussian_innerProductSpace (neg_pi_mul_I_mul_re_pos z),
    show (Module.finrank ℝ (EuclideanSpace ℝ (Fin 24)) / 2 : ℂ) = ((12 : ℕ) : ℂ) by
      rw [finrank_euclideanSpace_fin]; norm_num, Complex.cpow_natCast]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hz : (z : ℂ) ≠ 0 := z.ne_zero
  have hden : -(Real.pi : ℂ) * I * (z : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hpi) I_ne_zero) hz
  have hbase : (Real.pi : ℂ) / (-(Real.pi : ℂ) * I * (z : ℂ)) = I * (z : ℂ)⁻¹ := by
    rw [div_eq_iff hden]
    linear_combination (Real.pi : ℂ) * ((z : ℂ)⁻¹ * (z : ℂ)) * I_sq -
      (Real.pi : ℂ) * inv_mul_cancel₀ hz
  have hpow : (I * (z : ℂ)⁻¹) ^ 12 = (z : ℂ) ^ (-12 : ℤ) := by
    rw [mul_pow, show I ^ 12 = (I ^ 4) ^ 3 by ring, I_pow_four, one_pow, one_mul,
      inv_pow, ← zpow_natCast, ← zpow_neg]; rfl
  have hexp : -(Real.pi : ℂ) ^ 2 * (‖y‖ : ℂ) ^ 2 / (-(Real.pi : ℂ) * I * (z : ℂ)) =
      (Real.pi : ℂ) * I * (‖y‖ : ℂ) ^ 2 * (-1 / (z : ℂ)) := by
    rw [div_eq_iff hden, neg_div, one_div]
    linear_combination -(Real.pi : ℂ) ^ 2 * (‖y‖ : ℂ) ^ 2 * ((z : ℂ)⁻¹ * (z : ℂ)) * I_sq +
      (Real.pi : ℂ) ^ 2 * (‖y‖ : ℂ) ^ 2 * inv_mul_cancel₀ hz
  rw [hbase, hpow, hexp]

/-- Modular `S`-transformation form of `fourier_upperHalfGaussian24`. -/
theorem fourier_upperHalfGaussian24_eq_modular_S (z : ℍ) (y : EuclideanSpace ℝ (Fin 24)) :
    𝓕 (upperHalfGaussian24 z) y =
      (z : ℂ) ^ (-12 : ℤ) * upperHalfGaussian24 (ModularGroup.S • z) y := by
  rw [fourier_upperHalfGaussian24, upperHalfGaussian24_apply, UpperHalfPlane.modular_S_smul]
  simp [neg_div, inv_neg]

/-- Uniform polynomial bound in `(1 + ‖z‖)` and `(1 + (im z)⁻¹)` on every Schwartz seminorm
`‖x‖ ^ k * ‖Dⁿ (upperHalfGaussian24 z) x‖` across the entire upper half-plane `ℍ`. -/
theorem exists_temperate_seminorm_upperHalfGaussian24 (k n : ℕ) :
    ∃ M : ℕ, ∃ C > 0, ∀ (z : ℍ) (x : EuclideanSpace ℝ (Fin 24)),
      ‖x‖ ^ k * ‖iteratedFDeriv ℝ n
        (upperHalfGaussian24 z : EuclideanSpace ℝ (Fin 24) → ℂ) x‖ ≤
        C * (1 + ‖(z : ℂ)‖) ^ M * (1 + z.im⁻¹) ^ M :=
  exists_temperate_seminorm_raw k n

end OscillatingGaussian24

/-! ### 2. Parametric Schwartz integration of oscillating Gaussians -/

section ParametricSchwartzIntegral

private lemma aestronglyMeasurable_iteratedFDeriv_gaussian24 {γ : ℝ → ℍ} {w : ℝ → ℂ} {S : Set ℝ}
    (hw : AEStronglyMeasurable w (volume.restrict S))
    (hγ : AEMeasurable (fun t ↦ (γ t : ℂ)) (volume.restrict S))
    (x : EuclideanSpace ℝ (Fin 24)) (i : ℕ) :
    AEStronglyMeasurable
      (fun t ↦ iteratedFDeriv ℝ i
        (fun y : EuclideanSpace ℝ (Fin 24) ↦ w t * upperHalfGaussian24 (γ t) y) x)
      (volume.restrict S) := by
  let V := EuclideanSpace ℝ (Fin 24)
  let Φ : V × ℂ → ℂ := fun p ↦ cexp ((Real.pi : ℂ) * I * ((‖p.1‖ ^ 2 : ℝ) : ℂ) * p.2)
  have hΦ : ContDiff ℝ ∞ Φ := contDiff_exp.comp ((contDiff_const.mul
    (Complex.ofRealCLM.contDiff.comp (contDiff_norm_sq ℝ |>.comp contDiff_fst))).mul contDiff_snd)
  let inlL : V →L[ℝ] V × ℂ := ContinuousLinearMap.inl ℝ V ℂ
  let projCLM : ((V × ℂ) [×i]→L[ℝ] ℂ) →L[ℝ] (V [×i]→L[ℝ] ℂ) :=
    ContinuousMultilinearMap.compContinuousLinearMapContinuousMultilinear ℝ
      (fun _ : Fin i ↦ V) (fun _ : Fin i ↦ V × ℂ) ℂ (fun _ ↦ inlL)
  have hDΦ_cont : Continuous (fun z : ℂ ↦ projCLM (iteratedFDeriv ℝ i Φ (x, z))) :=
    projCLM.continuous.comp ((hΦ.continuous_iteratedFDeriv (mod_cast le_top)).comp
      (continuous_const.prodMk continuous_id))
  refine ((continuous_fst.smul continuous_snd).comp_aestronglyMeasurable
    (hw.prodMk (hDΦ_cont.comp_aestronglyMeasurable hγ.aestronglyMeasurable))).congr
    (Filter.Eventually.of_forall fun t ↦ ?_)
  dsimp only
  have hf_eq : (fun y : V ↦ w t * upperHalfGaussian24 (γ t) y) =
      (ContinuousLinearMap.mul ℝ ℂ (w t)) ∘ (fun y : V ↦ Φ (inlL y + (0, (γ t : ℂ)))) := by
    ext y; simp only [Function.comp_apply, ContinuousLinearMap.mul_apply',
      upperHalfGaussian24_apply, Φ, inlL, ContinuousLinearMap.inl_apply, Prod.mk_add_mk,
      add_zero, zero_add]; congr 2; push_cast; ring
  have hinner : ContDiff ℝ ∞ (fun y : V ↦ Φ (inlL y + (0, (γ t : ℂ)))) :=
    hΦ.comp (inlL.contDiff.add contDiff_const)
  rw [hf_eq, (ContinuousLinearMap.mul ℝ ℂ (w t)).iteratedFDeriv_comp_left
    (hinner.contDiffAt (x := x)) (i := i) (mod_cast le_top),
    show (fun y : V ↦ Φ (inlL y + (0, (γ t : ℂ)))) =
      (Φ ∘ fun p : V × ℂ ↦ id p + (0, (γ t : ℂ))) ∘ inlL from rfl,
    inlL.iteratedFDeriv_comp_right (hΦ.comp (contDiff_id.add contDiff_const)) x (mod_cast le_top),
    show (Φ ∘ fun p : V × ℂ ↦ id p + (0, (γ t : ℂ))) =
      fun p : V × ℂ ↦ Φ (p + (0, (γ t : ℂ))) from rfl]
  simp only [iteratedFDeriv_comp_add_right]; ext m; simp [projCLM, inlL]

/-- Integrability of the pointwise oscillating Gaussian integrand along `S`. -/
theorem integrableOn_schwartzGaussianIntegral (γ : ℝ → ℍ) (w : ℝ → ℂ) (S : Set ℝ)
    (hw : AEStronglyMeasurable w (volume.restrict S))
    (hγ : AEMeasurable (fun t ↦ (γ t : ℂ)) (volume.restrict S))
    (hint : ∀ M : ℕ, IntegrableOn
      (fun t ↦ ‖w t‖ * (1 + ‖(γ t : ℂ)‖) ^ M * (1 + (γ t).im⁻¹) ^ M) S volume)
    (x : EuclideanSpace ℝ (Fin 24)) :
    IntegrableOn (fun t ↦ w t * upperHalfGaussian24 (γ t) x) S volume := by
  have hcont : Continuous (fun p : ℂ × ℂ ↦ p.1 *
      cexp ((Real.pi : ℂ) * I * (‖x‖ : ℂ) ^ 2 * p.2)) := by fun_prop
  refine (hint 0).mono' (by simpa only [upperHalfGaussian24_apply] using
    hcont.comp_aestronglyMeasurable (hw.prodMk hγ.aestronglyMeasurable))
    (Filter.Eventually.of_forall fun t ↦ ?_)
  rw [Complex.norm_mul, norm_upperHalfGaussian24]; simp only [pow_zero, mul_one]
  exact mul_le_of_le_one_right (norm_nonneg _) (Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (by nlinarith [Real.pi_pos, (γ t).im_pos]) (sq_nonneg ‖x‖)))

private lemma norm_iteratedFDeriv_mul_gaussian24_le (c : ℂ) (z : ℍ)
    (x : EuclideanSpace ℝ (Fin 24)) (i : ℕ) :
    ‖iteratedFDeriv ℝ i (fun y : EuclideanSpace ℝ (Fin 24) ↦ c * upperHalfGaussian24 z y) x‖ ≤
      ‖c‖ * ‖iteratedFDeriv ℝ i (upperHalfGaussian24 z : EuclideanSpace ℝ (Fin 24) → ℂ) x‖ := by
  change ‖iteratedFDeriv ℝ i ((ContinuousLinearMap.mul ℝ ℂ c) ∘
    (upperHalfGaussian24 z : EuclideanSpace ℝ (Fin 24) → ℂ)) x‖ ≤ _
  rw [(ContinuousLinearMap.mul ℝ ℂ c).iteratedFDeriv_comp_left
    ((show ContDiff ℝ ∞ (upperHalfGaussian24 z : EuclideanSpace ℝ (Fin 24) → ℂ) from
      (upperHalfGaussian24 z).smooth').contDiffAt (x := x)) (i := i) (mod_cast le_top)]
  exact (ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _).trans
    (mul_le_mul_of_nonneg_right (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
      fun _ ↦ by simp) (norm_nonneg _))

private lemma hasFTaylorSeriesUpToOn_schwartzGaussianIntegral (γ : ℝ → ℍ) (w : ℝ → ℂ) (S : Set ℝ)
    (hw : AEStronglyMeasurable w (volume.restrict S))
    (hγ : AEMeasurable (fun t ↦ (γ t : ℂ)) (volume.restrict S))
    (hint : ∀ M : ℕ, IntegrableOn
      (fun t ↦ ‖w t‖ * (1 + ‖(γ t : ℂ)‖) ^ M * (1 + (γ t).im⁻¹) ^ M) S volume) :
    HasFTaylorSeriesUpToOn (∞ : ℕ∞ω)
      (fun x : EuclideanSpace ℝ (Fin 24) ↦ ∫ t in S, w t * upperHalfGaussian24 (γ t) x)
      (fun x i ↦ ∫ t in S, iteratedFDeriv ℝ i
        (fun y : EuclideanSpace ℝ (Fin 24) ↦ w t * upperHalfGaussian24 (γ t) y) x) Set.univ := by
  let V := EuclideanSpace ℝ (Fin 24)
  have hsem : ∀ i : ℕ, ∃ M : ℕ, ∃ C > 0, ∀ (z : ℍ) (x : V),
      ‖iteratedFDeriv ℝ i (upperHalfGaussian24 z : V → ℂ) x‖ ≤
        C * (1 + ‖(z : ℂ)‖) ^ M * (1 + z.im⁻¹) ^ M := fun i ↦ by
    obtain ⟨M, C, hC, hMC⟩ := exists_temperate_seminorm_upperHalfGaussian24 0 i
    exact ⟨M, C, hC, fun z x ↦ by simpa using hMC z x⟩
  choose M_of C_of _ hMC using hsem
  refine hasFTaylorSeriesUpToOn_integral_of_le_bound isOpen_univ
    (fun x _ i _ ↦ aestronglyMeasurable_iteratedFDeriv_gaussian24 hw hγ x i)
    (Filter.Eventually.of_forall fun t x _ i _ ↦
      ((norm_iteratedFDeriv_mul_gaussian24_le (w t) (γ t) x i).trans
        (mul_le_mul_of_nonneg_left (hMC i (γ t) x) (norm_nonneg _))).trans_eq (by ring))
    (fun i _ ↦ (hint (M_of i)).const_mul (C_of i)) (Filter.Eventually.of_forall fun t ↦ ?_)
  have hsm : ContDiff ℝ ∞ (fun y : V ↦ w t * upperHalfGaussian24 (γ t) y) :=
    (ContinuousLinearMap.mul ℝ ℂ (w t)).contDiff.comp (upperHalfGaussian24 (γ t)).smooth'
  exact (hsm.contDiffOn.ftaylorSeriesWithin uniqueDiffOn_univ).congr_series
    (fun _ _ _ _ ↦ by simp only [ftaylorSeriesWithin, iteratedFDerivWithin_univ]; rfl)

/-- Parametric integral `x ↦ ∫ t in S, w t * upperHalfGaussian24 (γ t) x` as a Schwartz function
in `𝓢(EuclideanSpace ℝ (Fin 24), ℂ)` under rapid cusp decay of `w` against `γ`. -/
noncomputable def schwartzGaussianIntegral (γ : ℝ → ℍ) (w : ℝ → ℂ) (S : Set ℝ)
    (hw : AEStronglyMeasurable w (volume.restrict S))
    (hγ : AEMeasurable (fun t ↦ (γ t : ℂ)) (volume.restrict S))
    (hint : ∀ M : ℕ, IntegrableOn
      (fun t ↦ ‖w t‖ * (1 + ‖(γ t : ℂ)‖) ^ M * (1 + (γ t).im⁻¹) ^ M) S volume) :
    𝓢(EuclideanSpace ℝ (Fin 24), ℂ) where
  toFun x := ∫ t in S, w t * upperHalfGaussian24 (γ t) x
  smooth' := contDiffOn_univ.mp
    (hasFTaylorSeriesUpToOn_schwartzGaussianIntegral γ w S hw hγ hint).contDiffOn
  decay' k n := by
    let V := EuclideanSpace ℝ (Fin 24)
    have hFT := hasFTaylorSeriesUpToOn_schwartzGaussianIntegral γ w S hw hγ hint
    obtain ⟨Mk, Ck, _, hMCk⟩ := exists_temperate_seminorm_upperHalfGaussian24 k n
    refine ⟨Ck * ∫ t in S, ‖w t‖ * (1 + ‖(γ t : ℂ)‖) ^ Mk * (1 + (γ t).im⁻¹) ^ Mk, fun x ↦ ?_⟩
    have hiter : iteratedFDeriv ℝ n (fun y : V ↦ ∫ t in S, w t * upperHalfGaussian24 (γ t) y) x =
        ∫ t in S, iteratedFDeriv ℝ n (fun y : V ↦ w t * upperHalfGaussian24 (γ t) y) x := by
      rw [← iteratedFDerivWithin_univ]
      exact (hFT.eq_iteratedFDerivWithin_of_uniqueDiffOn (mod_cast le_top)
        uniqueDiffOn_univ (mem_univ x)).symm
    rw [hiter]
    refine ((by rw [integral_const_mul]; gcongr; exact norm_integral_le_integral_norm _ :
      ‖x‖ ^ k * ‖∫ t in S, iteratedFDeriv ℝ n (fun y : V ↦ w t * upperHalfGaussian24 (γ t) y) x‖ ≤
        ∫ t in S, ‖x‖ ^ k *
          ‖iteratedFDeriv ℝ n (fun y : V ↦ w t * upperHalfGaussian24 (γ t) y) x‖).trans
      ?_).trans_eq (integral_const_mul _ _)
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ by positivity)
      ((hint Mk).const_mul Ck) (Filter.Eventually.of_forall fun t ↦ ?_)
    have h1 := mul_le_mul_of_nonneg_left
      (norm_iteratedFDeriv_mul_gaussian24_le (w t) (γ t) x n) (pow_nonneg (norm_nonneg x) k)
    have h2 := mul_le_mul_of_nonneg_left (hMCk (γ t) x) (norm_nonneg (w t))
    linarith

/-- Pointwise evaluation of `schwartzGaussianIntegral`. -/
@[simp] theorem schwartzGaussianIntegral_apply (γ : ℝ → ℍ) (w : ℝ → ℂ) (S : Set ℝ)
    (hw : AEStronglyMeasurable w (volume.restrict S))
    (hγ : AEMeasurable (fun t ↦ (γ t : ℂ)) (volume.restrict S))
    (hint : ∀ M : ℕ, IntegrableOn
      (fun t ↦ ‖w t‖ * (1 + ‖(γ t : ℂ)‖) ^ M * (1 + (γ t).im⁻¹) ^ M) S volume)
    (x : EuclideanSpace ℝ (Fin 24)) :
    schwartzGaussianIntegral γ w S hw hγ hint x =
      ∫ t in S, w t * upperHalfGaussian24 (γ t) x := by rfl

/-- Unfolding characterization of `schwartzGaussianIntegral` via coercion to functions. -/
theorem schwartzGaussianIntegral_def (γ : ℝ → ℍ) (w : ℝ → ℂ) (S : Set ℝ)
    (hw : AEStronglyMeasurable w (volume.restrict S))
    (hγ : AEMeasurable (fun t ↦ (γ t : ℂ)) (volume.restrict S))
    (hint : ∀ M : ℕ, IntegrableOn
      (fun t ↦ ‖w t‖ * (1 + ‖(γ t : ℂ)‖) ^ M * (1 + (γ t).im⁻¹) ^ M) S volume) :
    ((schwartzGaussianIntegral γ w S hw hγ hint : 𝓢(EuclideanSpace ℝ (Fin 24), ℂ)) :
      EuclideanSpace ℝ (Fin 24) → ℂ) =
      fun x ↦ ∫ t in S, w t * upperHalfGaussian24 (γ t) x := by rfl

private lemma I_zpow_neg_twelve : (I : ℂ) ^ (-12 : ℤ) = 1 := by
  rw [show (-12 : ℤ) = -((12 : ℕ) : ℤ) by rfl, zpow_neg, zpow_natCast,
    show (I : ℂ) ^ 12 = (I ^ 4) ^ 3 by ring, I_pow_four, one_pow, inv_one]

private lemma integral_real_exp_neg_pi_mul_sq_fin24 {y : ℝ} (hy : 0 < y) :
    (∫ x : EuclideanSpace ℝ (Fin 24), Real.exp (-Real.pi * y * ‖x‖ ^ 2)) = (y⁻¹) ^ 12 := by
  let zy : ℍ := ⟨I * (y : ℂ), by simp [hy]⟩
  have hval : ∀ x : EuclideanSpace ℝ (Fin 24),
      upperHalfGaussian24 zy x = (Real.exp (-Real.pi * y * ‖x‖ ^ 2) : ℂ) := fun x ↦ by
    rw [upperHalfGaussian24_apply, Complex.ofReal_exp]; congr 1
    rw [show ((‖x‖ : ℂ) ^ 2) = ((‖x‖ ^ 2 : ℝ) : ℂ) by push_cast; rfl]
    change (Real.pi : ℂ) * I * ((‖x‖ ^ 2 : ℝ) : ℂ) * (I * (y : ℂ)) = _
    push_cast; linear_combination (Real.pi : ℂ) * (y : ℂ) * (‖x‖ : ℂ) ^ 2 * I_sq
  have hF0 : 𝓕 (upperHalfGaussian24 zy) 0 = ((y⁻¹ ^ 12 : ℝ) : ℂ) := by
    rw [fourier_upperHalfGaussian24]
    simp only [norm_zero, Complex.ofReal_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, mul_zero, zero_mul, Complex.exp_zero, mul_one]
    change (I * (y : ℂ)) ^ (-12 : ℤ) = _
    rw [mul_zpow, I_zpow_neg_twelve, one_mul, show (-12 : ℤ) = -((12 : ℕ) : ℤ) by rfl,
      zpow_neg, zpow_natCast, ← inv_pow]; push_cast; rfl
  have hint_eq : (∫ x : EuclideanSpace ℝ (Fin 24), upperHalfGaussian24 zy x) =
      𝓕 (upperHalfGaussian24 zy) 0 := by rw [SchwartzMap.fourier_coe, Real.fourier_eq']; simp
  have hre := congr_arg Complex.re (hint_eq.trans hF0)
  rw [← Complex.reCLM_apply, ← ContinuousLinearMap.integral_comp_comm _
    (upperHalfGaussian24 zy).integrable] at hre
  simpa only [Function.comp_def, Complex.reCLM_apply, hval, Complex.ofReal_re] using hre

/-- **Commutation of the 24D Fourier transform with `schwartzGaussianIntegral`**:
`𝓕 (∫ t in S, w t • upperHalfGaussian24 (γ t)) y =
  ∫ t in S, w t * (γ t)⁻¹² * upperHalfGaussian24 (S • γ t) y`. -/
theorem fourier_schwartzGaussianIntegral (γ : ℝ → ℍ) (w : ℝ → ℂ) (S : Set ℝ)
    (hw : AEStronglyMeasurable w (volume.restrict S))
    (hγ : AEMeasurable (fun t ↦ (γ t : ℂ)) (volume.restrict S))
    (hint : ∀ M : ℕ, IntegrableOn
      (fun t ↦ ‖w t‖ * (1 + ‖(γ t : ℂ)‖) ^ M * (1 + (γ t).im⁻¹) ^ M) S volume)
    (y : EuclideanSpace ℝ (Fin 24)) :
    𝓕 (schwartzGaussianIntegral γ w S hw hγ hint) y =
      ∫ t in S, w t * (γ t : ℂ) ^ (-12 : ℤ) * upperHalfGaussian24 (ModularGroup.S • γ t) y := by
  let V := EuclideanSpace ℝ (Fin 24); let μS := volume.restrict S
  let H' : ℝ × V → ℂ := fun q ↦
    cexp (((-2 * Real.pi * ⟪q.2, y⟫ : ℝ) : ℂ) * I) * (w q.1 * upperHalfGaussian24 (γ q.1) q.2)
  have hH'_meas : AEStronglyMeasurable H' (μS.prod volume) := by
    let G0 : (ℂ × ℂ) × V → ℂ := fun q ↦ cexp (((-2 * Real.pi * ⟪q.2, y⟫ : ℝ) : ℂ) * I) *
      (q.1.1 * cexp ((Real.pi : ℂ) * I * (‖q.2‖ : ℂ) ^ 2 * q.1.2))
    have hG0 : Continuous G0 := by fun_prop
    refine (hG0.comp_aestronglyMeasurable
      (((hw.prodMk hγ.aestronglyMeasurable).comp_fst).prodMk
        measurable_snd.aestronglyMeasurable)).congr (Filter.Eventually.of_forall fun q ↦ ?_)
    simp only [H', G0, upperHalfGaussian24_apply]
  have hnorm_char : ∀ x : V, ‖cexp (((-2 * Real.pi * ⟪x, y⟫ : ℝ) : ℂ) * I)‖ = 1 :=
    fun x ↦ Complex.norm_exp_ofReal_mul_I _
  have hslice : ∀ t : ℝ, (fun x : V ↦ H' (t, x)) = fun x : V ↦ w t *
      (cexp (((-2 * Real.pi * ⟪x, y⟫ : ℝ) : ℂ) * I) * upperHalfGaussian24 (γ t) x) :=
    fun t ↦ by ext x; dsimp only [H']; ring
  have hH'_int : Integrable H' (μS.prod volume) := by
    refine integrable_prod_iff hH'_meas |>.mpr ⟨Filter.Eventually.of_forall fun t ↦ ?_, ?_⟩
    · rw [hslice t]
      exact Integrable.const_mul ((upperHalfGaussian24 (γ t)).integrable.mono
        ((by fun_prop : Continuous fun x : V ↦ cexp (((-2 * Real.pi * ⟪x, y⟫ : ℝ) : ℂ) *
          I)).aestronglyMeasurable.mul (upperHalfGaussian24 (γ t)).integrable.aestronglyMeasurable)
        (Filter.Eventually.of_forall fun x ↦ by
          dsimp only [Pi.mul_apply]; rw [Complex.norm_mul, hnorm_char x, one_mul])) _
    · refine (hint 12).mono' hH'_meas.norm.integral_prod_right' (Filter.Eventually.of_forall
        fun t ↦ ?_)
      have hnorm_x : (fun x : V ↦ ‖H' (t, x)‖) =
          fun x : V ↦ ‖w t‖ * Real.exp (-Real.pi * (γ t).im * ‖x‖ ^ 2) := by
        ext x; dsimp only [H']
        rw [Complex.norm_mul, Complex.norm_mul, norm_upperHalfGaussian24, hnorm_char x, one_mul]
      rw [hnorm_x, integral_const_mul, integral_real_exp_neg_pi_mul_sq_fin24 (γ t).im_pos,
        Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (by positivity))]
      exact (by ring : ‖w t‖ * (γ t).im⁻¹ ^ 12 = ‖w t‖ * 1 * (γ t).im⁻¹ ^ 12).le.trans
        (mul_le_mul (mul_le_mul_of_nonneg_left
          (one_le_pow₀ (by linarith [norm_nonneg (γ t : ℂ)])) (norm_nonneg _))
          (pow_le_pow_left₀ (inv_pos.mpr (γ t).im_pos).le (by linarith) 12)
          (by positivity) (by positivity))
  rw [SchwartzMap.fourier_coe, Real.fourier_eq']
  simp_rw [schwartzGaussianIntegral_apply, smul_eq_mul, ← integral_const_mul]
  change (∫ x : V, ∫ t in S, H' (t, x)) = _
  rw [MeasureTheory.integral_integral_swap (f := fun x t ↦ H' (t, x)) hH'_int.swap]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
  dsimp only
  rw [hslice t, integral_const_mul, show (∫ x : V, cexp (((-2 * Real.pi * ⟪x, y⟫ : ℝ) : ℂ) * I) *
    upperHalfGaussian24 (γ t) x) = 𝓕 (upperHalfGaussian24 (γ t)) y by
      rw [SchwartzMap.fourier_coe, Real.fourier_eq']; simp only [smul_eq_mul]; rfl,
    fourier_upperHalfGaussian24_eq_modular_S, mul_assoc]

private noncomputable def obliqueCurve (c : ℝ) (t : ℝ) : ℍ :=
  if ht : 0 < t then ⟨(c : ℂ) + (-(c : ℂ) + I) * (t : ℂ), by simpa using ht⟩ else ⟨I, by simp⟩

private lemma obliqueCurve_coe_of_pos (c : ℝ) {t : ℝ} (ht : 0 < t) :
    (obliqueCurve c t : ℂ) = (c : ℂ) + (-(c : ℂ) + I) * (t : ℂ) := by simp [obliqueCurve, ht]

private lemma obliqueCurve_im_of_pos (c : ℝ) {t : ℝ} (ht : 0 < t) :
    (obliqueCurve c t).im = t := by
  change (obliqueCurve c t : ℂ).im = t; rw [obliqueCurve_coe_of_pos c ht]; simp

private lemma aemeasurable_obliqueCurve (c : ℝ) {s : Set ℝ} (hs : MeasurableSet s)
    (hpos : ∀ t ∈ s, 0 < t) :
    AEMeasurable (fun t : ℝ ↦ (obliqueCurve c t : ℂ)) (volume.restrict s) :=
  ((by fun_prop : Continuous fun t : ℝ ↦
    (c : ℂ) + (-(c : ℂ) + I) * (t : ℂ)).aemeasurable).congr (by
      filter_upwards [ae_restrict_mem hs] with t ht
      exact (obliqueCurve_coe_of_pos c (hpos t ht)).symm)

private lemma inv_pow_mul_exp_neg_div_bounded {α : ℝ} (hα : 0 < α) (m : ℕ) :
    ∃ B > 0, ∀ t ∈ Set.Ioo (0 : ℝ) 1, (1 + t⁻¹) ^ m * Real.exp (-α / t) ≤ B := by
  let δ := min 1 α; have hδ : 0 < δ := lt_min zero_lt_one hα
  refine ⟨(2 / δ) ^ m * m ! + 1, by positivity, fun t ht ↦ ?_⟩
  have h1t : 1 + t⁻¹ ≤ (2 / δ) * (α / t) :=
    (by linarith [(one_le_inv₀ ht.1).mpr ht.2.le] : 1 + t⁻¹ ≤ 2 * t⁻¹).trans
      (((one_mul (2 * t⁻¹)).symm.le.trans (mul_le_mul_of_nonneg_right
        ((one_le_div hδ).mpr (min_le_right 1 α)) (by have h := ht.1; positivity))).trans_eq
        (by ring))
  have hexp := (div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos m))).mp
    (Real.pow_div_factorial_le_exp (α / t) (div_pos hα ht.1).le m)
  have hpow_u : (α / t) ^ m * Real.exp (-α / t) ≤ m ! :=
    (mul_le_mul_of_nonneg_right hexp (Real.exp_pos _).le).trans_eq <| by
      rw [mul_right_comm, ← Real.exp_add, show α / t + -α / t = 0 by ring, Real.exp_zero, one_mul]
  have hpow : (1 + t⁻¹) ^ m * Real.exp (-α / t) ≤ (2 / δ) ^ m * m ! :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by have h := ht.1; positivity) h1t m)
      (Real.exp_pos _).le).trans
      ((by rw [mul_pow, mul_assoc] : ((2 / δ) * (α / t)) ^ m * Real.exp (-α / t) =
        (2 / δ) ^ m * ((α / t) ^ m * Real.exp (-α / t))).le.trans
        (mul_le_mul_of_nonneg_left hpow_u (by positivity)))
  linarith

private lemma integrableOn_Ioo_of_bound_near_zero {E : Type*} [NormedAddCommGroup E] {g : ℝ → E}
    (hg : ContinuousOn g (Set.Ioc (0 : ℝ) 1)) {t₀ B : ℝ} (ht₀ : 0 < t₀)
    (hB : ∀ t ∈ Set.Ioo (0 : ℝ) t₀, ‖g t‖ ≤ B) :
    IntegrableOn g (Set.Ioo (0 : ℝ) 1) volume := by
  let t₁ : ℝ := min (1 / 2) t₀; have ht₁ : 0 < t₁ := by positivity
  have h1 : IntegrableOn g (Set.Ioo 0 t₁) volume :=
    IntegrableOn.of_bound measure_Ioo_lt_top ((hg.mono fun _ (ht : _ ∈ Set.Ioo 0 t₁) ↦
      ⟨ht.1, ht.2.le.trans ((min_le_left _ _).trans (by norm_num))⟩).aestronglyMeasurable
      measurableSet_Ioo) B (by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        exact hB t ⟨ht.1, ht.2.trans_le (min_le_right _ _)⟩)
  have h2 : IntegrableOn g (Set.Icc t₁ 1) volume :=
    (hg.mono fun _ (ht : _ ∈ Set.Icc t₁ 1) ↦ ⟨lt_of_lt_of_le ht₁ ht.1, ht.2⟩).integrableOn_Icc
  exact (h1.union h2).mono_set fun t ht ↦
    if h : t < t₁ then Or.inl ⟨ht.1, h⟩ else Or.inr ⟨not_lt.mp h, ht.2.le⟩

private lemma integrableOn_Ioi_one_of_exp_bound {E : Type*} [NormedAddCommGroup E] {g : ℝ → E}
    (hg : ContinuousOn g (Set.Ici (1 : ℝ))) (Y₀ C : ℝ) {α : ℝ} (hα : 0 < α)
    (hB : ∀ t : ℝ, max 1 Y₀ ≤ t → ‖g t‖ ≤ C * Real.exp (-α * t)) :
    IntegrableOn g (Set.Ioi (1 : ℝ)) volume := by
  let T₁ : ℝ := max 1 Y₀
  have h1 : IntegrableOn g (Set.Icc 1 T₁) volume := (hg.mono Icc_subset_Ici_self).integrableOn_Icc
  have h2 : IntegrableOn g (Set.Ioi T₁) volume :=
    ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hα) T₁).const_mul C).mono' ((hg.mono
      fun _ (ht : _ ∈ Set.Ioi T₁) ↦ (le_max_left 1 Y₀).trans ht.le).aestronglyMeasurable
      measurableSet_Ioi)
      (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht; exact hB t ht.le)
  exact (h1.union h2).mono_set fun t ht ↦
    if h : t ≤ T₁ then Or.inl ⟨ht.le, h⟩ else Or.inr (not_le.mp h)

private lemma integrableOn_oblique_moments_of_exp_inv {c : ℝ} {w : ℝ → ℂ} {α : ℝ} (hα : 0 < α)
    (hw_cont : ContinuousOn w (Set.Ioc (0 : ℝ) 1))
    (hw_cusp : ∃ C > 0, ∃ t₀ > 0, ∀ t ∈ Set.Ioo (0 : ℝ) t₀, ‖w t‖ ≤ C * Real.exp (-α / t))
    (M : ℕ) :
    IntegrableOn
      (fun t : ℝ ↦ ‖w t‖ * (1 + ‖(obliqueCurve c t : ℂ)‖) ^ M * (1 + (obliqueCurve c t).im⁻¹) ^ M)
      (Set.Ioo (0 : ℝ) 1) volume := by
  obtain ⟨C, hC, t₀, ht₀, hcusp⟩ := hw_cusp
  obtain ⟨Bm, _, hBm⟩ := inv_pow_mul_exp_neg_div_bounded hα M
  let Zmax : ℝ := 1 + |c| + ‖-(c : ℂ) + I‖
  let g : ℝ → ℝ := fun t ↦ ‖w t‖ * (1 + ‖(c : ℂ) + (-(c : ℂ) + I) * (t : ℂ)‖) ^ M * (1 + t⁻¹) ^ M
  have hg_cont : ContinuousOn g (Set.Ioc 0 1) :=
    (hw_cont.norm.mul ((continuous_const.add (by fun_prop : Continuous fun t : ℝ ↦
      ‖(c : ℂ) + (-(c : ℂ) + I) * (t : ℂ)‖)).continuousOn.pow M)).mul
      ((continuousOn_const.add
        (continuousOn_inv₀.mono fun _ (ht : _ ∈ Set.Ioc (0 : ℝ) 1) ↦ ht.1.ne')).pow M)
  refine (integrableOn_Ioo_of_bound_near_zero hg_cont (lt_min zero_lt_one ht₀)
    (B := C * Zmax ^ M * Bm) fun t ht ↦ ?_).congr_fun
    (fun t ht ↦ by simp [g, obliqueCurve_coe_of_pos c ht.1, obliqueCurve_im_of_pos c ht.1])
    measurableSet_Ioo
  have ht0 : 0 < t := ht.1; have ht1 : t ∈ Set.Ioo 0 1 := ⟨ht0, ht.2.trans_le (min_le_left _ _)⟩
  have h1 := norm_add_le (c : ℂ) ((-(c : ℂ) + I) * (t : ℂ))
  rw [Complex.norm_real, Real.norm_eq_abs, Complex.norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos ht0] at h1
  have hz_le : 1 + ‖(c : ℂ) + (-(c : ℂ) + I) * (t : ℂ)‖ ≤ Zmax := by
    dsimp only [Zmax]; nlinarith [ht1.2, norm_nonneg (-(c : ℂ) + I)]
  have hz0 : 0 ≤ 1 + ‖(c : ℂ) + (-(c : ℂ) + I) * (t : ℂ)‖ := add_nonneg zero_le_one (norm_nonneg _)
  have hZ0 : 0 ≤ Zmax := le_trans hz0 hz_le
  have hcw := hcusp t ⟨ht0, ht.2.trans_le (min_le_right _ _)⟩
  rw [Real.norm_of_nonneg (by dsimp only [g]; positivity)]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul hcw
    (pow_le_pow_left₀ hz0 hz_le M) (by positivity) (by positivity)) (by positivity)).trans
    ((by ring : (C * Real.exp (-α / t)) * Zmax ^ M * (1 + t⁻¹) ^ M =
      C * Zmax ^ M * ((1 + t⁻¹) ^ M * Real.exp (-α / t))).le.trans
      (mul_le_mul_of_nonneg_left (hBm t ht1) (by positivity)))

/-- Uniform bound `(1 + t)^M e^{-α t} ≤ C_{α,M} e^{-(α/2) t}` for `t ≥ 0` and `α > 0`. -/
theorem one_add_pow_mul_exp_neg_le {α : ℝ} (hα : 0 < α) (M : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    (1 + t) ^ M * Real.exp (-α * t) ≤
      (2 / min 1 (α / 2)) ^ M * (M ! * Real.exp (α / 2)) * Real.exp (-(α / 2) * t) := by
  let δ := min 1 (α / 2); have hδ : 0 < δ := lt_min zero_lt_one (half_pos hα)
  let u := (α / 2) * (1 + t)
  have h1t : 1 + t ≤ (2 / δ) * u := by
    have h1 : 1 ≤ (2 / δ) * (α / 2) := by
      rw [show (2 / δ) * (α / 2) = α / δ by ring]
      exact (one_le_div hδ).mpr ((min_le_right 1 (α / 2)).trans (half_le_self hα.le))
    dsimp only [u]; nlinarith
  have hexp_u : u ^ M ≤ M ! * Real.exp u := by
    have h := Real.pow_div_factorial_le_exp u (by positivity) M
    rwa [div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos M)), mul_comm] at h
  have hexp_u' : Real.exp (α / 2 * (1 + t)) * Real.exp (-α * t) =
      Real.exp (α / 2) * Real.exp (-(α / 2) * t) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  calc
    (1 + t) ^ M * Real.exp (-α * t) ≤ ((2 / δ) * u) ^ M * Real.exp (-α * t) := by gcongr
    _ ≤ (2 / δ) ^ M * (M ! * Real.exp u) * Real.exp (-α * t) := by rw [mul_pow]; gcongr
    _ = (2 / δ) ^ M * (M ! * Real.exp (α / 2)) * Real.exp (-(α / 2) * t) := by
        dsimp only [u]; linear_combination (2 / δ) ^ M * M ! * hexp_u'

private lemma integrableOn_imag_ray_moments_of_exp {w : ℝ → ℂ} {α : ℝ} (hα : 0 < α)
    (hw_cont : ContinuousOn w (Set.Ici (1 : ℝ)))
    (hw_decay : ∃ C y₀, 0 < y₀ ∧ ∀ t : ℝ, max 1 y₀ ≤ t → ‖w t‖ ≤ C * Real.exp (-α * t)) (M : ℕ) :
    IntegrableOn
      (fun t : ℝ ↦ ‖w t‖ * (1 + ‖(obliqueCurve 0 t : ℂ)‖) ^ M * (1 + (obliqueCurve 0 t).im⁻¹) ^ M)
      (Set.Ioi (1 : ℝ)) volume := by
  obtain ⟨C, y₀, _, hC⟩ := hw_decay
  let Cm : ℝ := max 0 C * 2 ^ M * ((2 / min 1 (α / 2)) ^ M * (M ! * Real.exp (α / 2)))
  let g : ℝ → ℝ := fun t ↦ ‖w t‖ * (1 + ‖I * (t : ℂ)‖) ^ M * (1 + t⁻¹) ^ M
  have hg_cont : ContinuousOn g (Set.Ici 1) :=
    (hw_cont.norm.mul ((continuous_const.add (by fun_prop : Continuous fun t : ℝ ↦
      ‖I * (t : ℂ)‖)).continuousOn.pow M)).mul ((continuousOn_const.add
      (continuousOn_inv₀.mono
        fun _ (ht : _ ∈ Set.Ici (1 : ℝ)) ↦ (zero_lt_one.trans_le ht).ne')).pow M)
  refine (integrableOn_Ioi_one_of_exp_bound hg_cont y₀ Cm (half_pos hα) fun t ht ↦ ?_).congr_fun
    (fun t ht ↦ by
      have ht0 := zero_lt_one.trans ht
      simp [g, obliqueCurve_coe_of_pos 0 ht0, obliqueCurve_im_of_pos 0 ht0]) measurableSet_Ioi
  have ht1 : 1 ≤ t := (le_max_left 1 y₀).trans ht; have ht0 : 0 < t := zero_lt_one.trans_le ht1
  have hg_eq : ‖g t‖ = ‖w t‖ * (1 + t) ^ M * (1 + t⁻¹) ^ M := by
    dsimp only [g]; rw [Real.norm_of_nonneg (by positivity), Complex.norm_mul, norm_I, one_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0]
  rw [hg_eq]
  have hinv_le : (1 + t⁻¹) ^ M ≤ 2 ^ M :=
    pow_le_pow_left₀ (by positivity) (by linarith [inv_le_one_of_one_le₀ ht1]) M
  exact (mul_le_mul (mul_le_mul_of_nonneg_right
    ((hC t ht).trans (mul_le_mul_of_nonneg_right (le_max_right 0 C) (Real.exp_pos _).le))
    (by positivity)) hinv_le (by positivity) (by positivity)).trans
    ((by ring : (max 0 C * Real.exp (-α * t)) * (1 + t) ^ M * 2 ^ M =
      max 0 C * 2 ^ M * ((1 + t) ^ M * Real.exp (-α * t))).le.trans
      ((mul_le_mul_of_nonneg_left (one_add_pow_mul_exp_neg_le hα M ht0.le)
        (by positivity)).trans_eq (by dsimp only [Cm]; ring)))

/-- Oscillating Gaussian Schwartz integral over the oblique segment `t ∈ (0, 1) ↦ c + (-c + i) t`
under exponential cusp decay `O(e^{-α / t})` as `t → 0⁺`. -/
noncomputable def schwartzObliqueIntegral (c : ℝ) (w : ℝ → ℂ) {α : ℝ} (hα : 0 < α)
    (hw_cont : ContinuousOn w (Set.Ioi (0 : ℝ)))
    (hw_cusp : ∃ C > 0, ∃ t₀ > 0, ∀ t ∈ Set.Ioo (0 : ℝ) t₀, ‖w t‖ ≤ C * Real.exp (-α / t)) :
    𝓢(EuclideanSpace ℝ (Fin 24), ℂ) :=
  schwartzGaussianIntegral (obliqueCurve c) w (Set.Ioo (0 : ℝ) 1)
    ((hw_cont.mono Ioo_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioo)
    (aemeasurable_obliqueCurve c measurableSet_Ioo fun _ ht ↦ ht.1)
    (integrableOn_oblique_moments_of_exp_inv hα (hw_cont.mono Ioc_subset_Ioi_self) hw_cusp)

/-- Pointwise evaluation of `schwartzObliqueIntegral`. -/
@[simp] theorem schwartzObliqueIntegral_apply (c : ℝ) (w : ℝ → ℂ) {α : ℝ} (hα : 0 < α)
    (hw_cont : ContinuousOn w (Set.Ioi (0 : ℝ)))
    (hw_cusp : ∃ C > 0, ∃ t₀ > 0, ∀ t ∈ Set.Ioo (0 : ℝ) t₀, ‖w t‖ ≤ C * Real.exp (-α / t))
    (x : EuclideanSpace ℝ (Fin 24)) :
    schwartzObliqueIntegral c w hα hw_cont hw_cusp x = ∫ t in Set.Ioo (0 : ℝ) 1, w t *
      cexp ((Real.pi : ℂ) * I * (‖x‖ : ℂ) ^ 2 * ((c : ℂ) + (-(c : ℂ) + I) * (t : ℂ))) := by
  rw [schwartzObliqueIntegral, schwartzGaussianIntegral_apply]
  exact setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ by
    rw [upperHalfGaussian24_apply, obliqueCurve_coe_of_pos c ht.1]

/-- Unfolding characterization of `schwartzObliqueIntegral` via function coercion. -/
theorem schwartzObliqueIntegral_def (c : ℝ) (w : ℝ → ℂ) {α : ℝ} (hα : 0 < α)
    (hw_cont : ContinuousOn w (Set.Ioi (0 : ℝ)))
    (hw_cusp : ∃ C > 0, ∃ t₀ > 0, ∀ t ∈ Set.Ioo (0 : ℝ) t₀, ‖w t‖ ≤ C * Real.exp (-α / t)) :
    ((schwartzObliqueIntegral c w hα hw_cont hw_cusp : 𝓢(EuclideanSpace ℝ (Fin 24), ℂ)) :
      EuclideanSpace ℝ (Fin 24) → ℂ) = fun x ↦ ∫ t in Set.Ioo (0 : ℝ) 1, w t *
      cexp ((Real.pi : ℂ) * I * (‖x‖ : ℂ) ^ 2 * ((c : ℂ) + (-(c : ℂ) + I) * (t : ℂ))) := by
  ext x; exact schwartzObliqueIntegral_apply c w hα hw_cont hw_cusp x

/-- Oscillating Gaussian Schwartz integral over the imaginary ray `t ∈ (1, ∞) ↦ i t` for a
holomorphic upper-half-plane weight `f : ℍ → ℂ` with exponential cusp decay at `i∞`. -/
noncomputable def schwartzImagRayIntegral (f : ℍ → ℂ) {α : ℝ} (hα : 0 < α) (hf : MDiff f)
    (hf_cusp : ∃ C y₀, 0 < y₀ ∧ ∀ z : ℍ, y₀ ≤ z.im → ‖f z‖ ≤ C * Real.exp (-α * z.im)) :
    𝓢(EuclideanSpace ℝ (Fin 24), ℂ) :=
  let hw_cont : ContinuousOn (fun t : ℝ ↦ f (ofComplex (I * (t : ℂ))) * I) (Set.Ici 1) :=
    ((UpperHalfPlane.mdifferentiable_iff.mp hf).continuousOn.comp
      (by fun_prop : Continuous fun t : ℝ ↦ I * (t : ℂ)).continuousOn
      fun _ ht ↦ by simpa using zero_lt_one.trans_le ht).mul continuousOn_const
  schwartzGaussianIntegral (obliqueCurve 0) (fun t ↦ f (ofComplex (I * (t : ℂ))) * I)
    (Set.Ioi (1 : ℝ)) ((hw_cont.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi)
    (aemeasurable_obliqueCurve 0 measurableSet_Ioi fun _ ht ↦ zero_lt_one.trans ht)
    (integrableOn_imag_ray_moments_of_exp hα hw_cont (by
      obtain ⟨C, y₀, hy₀, hC⟩ := hf_cusp; refine ⟨C, y₀, hy₀, fun t ht ↦ ?_⟩
      have him : 0 < (I * (t : ℂ)).im := by
        simpa using (zero_lt_one.trans_le (le_max_left 1 y₀)).trans_le ht
      have hzw_im : (⟨I * (t : ℂ), him⟩ : ℍ).im = t := by change (I * (t : ℂ)).im = t; simp
      rw [Complex.norm_mul, norm_I, mul_one, ofComplex_apply_of_im_pos him]
      have h1 := hC ⟨I * (t : ℂ), him⟩ (hzw_im.symm ▸ (le_max_right 1 y₀).trans ht)
      rwa [hzw_im] at h1))

/-- Pointwise evaluation of `schwartzImagRayIntegral`. -/
@[simp] theorem schwartzImagRayIntegral_apply (f : ℍ → ℂ) {α : ℝ} (hα : 0 < α) (hf : MDiff f)
    (hf_cusp : ∃ C y₀, 0 < y₀ ∧ ∀ z : ℍ, y₀ ≤ z.im → ‖f z‖ ≤ C * Real.exp (-α * z.im))
    (x : EuclideanSpace ℝ (Fin 24)) :
    schwartzImagRayIntegral f hα hf hf_cusp x = ∫ t in Set.Ioi (1 : ℝ),
      f (ofComplex (I * (t : ℂ))) * I *
        cexp ((Real.pi : ℂ) * I * (‖x‖ : ℂ) ^ 2 * (I * (t : ℂ))) := by
  rw [schwartzImagRayIntegral, schwartzGaussianIntegral_apply]
  exact setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by
    rw [upperHalfGaussian24_apply, obliqueCurve_coe_of_pos 0 (zero_lt_one.trans ht)]; simp

/-- Unfolding characterization of `schwartzImagRayIntegral` via function coercion. -/
theorem schwartzImagRayIntegral_def (f : ℍ → ℂ) {α : ℝ} (hα : 0 < α) (hf : MDiff f)
    (hf_cusp : ∃ C y₀, 0 < y₀ ∧ ∀ z : ℍ, y₀ ≤ z.im → ‖f z‖ ≤ C * Real.exp (-α * z.im)) :
    ((schwartzImagRayIntegral f hα hf hf_cusp : 𝓢(EuclideanSpace ℝ (Fin 24), ℂ)) :
      EuclideanSpace ℝ (Fin 24) → ℂ) = fun x ↦ ∫ t in Set.Ioi (1 : ℝ),
      f (ofComplex (I * (t : ℂ))) * I *
        cexp ((Real.pi : ℂ) * I * (‖x‖ : ℂ) ^ 2 * (I * (t : ℂ))) := by
  ext x; exact schwartzImagRayIntegral_apply f hα hf hf_cusp x

end ParametricSchwartzIntegral

/-! ### 3. Upper-half-plane primitives, contour shifts, and Möbius transformations -/

section ContourDeformation

private lemma hasDerivAt_ofReal_complex (t : ℝ) : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) 1 t :=
  Complex.ofRealCLM.hasDerivAt

private lemma modular_S_smul_coe (z : ℍ) : ((ModularGroup.S • z : ℍ) : ℂ) = -(z : ℂ)⁻¹ := by
  rw [UpperHalfPlane.modular_S_smul]; exact inv_neg

private lemma tendsto_intervalIntegral_Ioo_zero_one {f : ℝ → ℂ}
    (hf : IntegrableOn f (Set.Ioo (0 : ℝ) 1) volume) :
    Tendsto (fun ε : ℝ ↦ ∫ t in ε..1, f t) (𝓝[>] 0) (𝓝 (∫ t in Set.Ioo (0 : ℝ) 1, f t)) := by
  have hcont := intervalIntegral.continuousOn_primitive_interval_left
    (by rw [uIcc_of_le zero_le_one]; exact (_root_.integrableOn_Icc_iff_integrableOn_Ioo).mpr hf)
  rw [uIcc_of_le zero_le_one] at hcont
  rw [← show (∫ t in (0 : ℝ)..1, f t) = ∫ t in Set.Ioo (0 : ℝ) 1, f t by
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo] ]
  exact (hcont 0 ⟨le_refl 0, zero_le_one⟩).tendsto.comp (tendsto_nhdsWithin_iff.mpr
    ⟨tendsto_id.mono_left nhdsWithin_le_nhds,
      Filter.mem_of_superset (Ioo_mem_nhdsGT zero_lt_one) Ioo_subset_Icc_self⟩)

/-- Every holomorphic function on `{u : ℂ | 0 < u.im}` admits a global complex primitive on
`{u : ℂ | 0 < u.im}`. -/
theorem isExactOn_im_pos {G : ℂ → ℂ} (hG : DifferentiableOn ℂ G {u : ℂ | 0 < u.im}) :
    ∃ F : ℂ → ℂ, ∀ z : ℂ, 0 < z.im → HasDerivAt F (G z) z := by
  refine ⟨fun w ↦ Complex.wedgeIntegral I w G, fun z hzim ↦ ?_⟩
  let Y : ℝ := max 2 ((z.re ^ 2 + z.im ^ 2) / (2 * z.im) + 1)
  have hY1 : 1 ≤ Y := le_trans (by norm_num) (le_max_left _ _); have hY0 : 0 < Y := by linarith
  let c : ℂ := (Y : ℂ) * I
  have hball_sub : ball c Y ⊆ {u : ℂ | 0 < u.im} := fun u hu ↦ by
    have him := (Complex.abs_im_le_norm (u - c)).trans_lt (mem_ball_iff_norm.mp hu)
    rw [show (u - c).im = u.im - Y by simp [c] ] at him
    change 0 < u.im; linarith [(abs_lt.mp him).1]
  have hz_ball : z ∈ ball c Y := by
    rw [mem_ball, dist_eq_norm]
    have hsq : ‖z - c‖ ^ 2 = z.re ^ 2 + (z.im - Y) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [c, sq]
    nlinarith [hsq, norm_nonneg (z - c), (div_le_iff₀ (by positivity : 0 < 2 * z.im)).mp
      (by linarith [le_max_right 2 ((z.re ^ 2 + z.im ^ 2) / (2 * z.im) + 1)] :
        (z.re ^ 2 + z.im ^ 2) / (2 * z.im) ≤ Y - 1)]
  have hG_ball : DifferentiableOn ℂ G (ball c Y) := hG.mono hball_sub
  let Kconst : ℂ := I • ∫ y in (1 : ℝ)..Y, G ((y : ℂ) * I)
  refine ((hG_ball.isConservativeOn.hasDerivAt_wedgeIntegral hG_ball.continuousOn
    hz_ball).add_const Kconst).congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_lt continuous_const Complex.continuous_im).mem_nhds hzim] with w hwim
  have hrect := Complex.integral_boundary_rect_eq_zero_of_differentiableOn G I
    (w.re + (Y : ℂ) * I) (hG.mono fun u hu ↦ by
      have hu_im : u.im ∈ [[(1 : ℝ), Y]] := by simpa using hu.2
      rw [uIcc_of_le hY1] at hu_im; change 0 < u.im; linarith [hu_im.1])
  simp only [Complex.I_re, Complex.I_im, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
    mul_zero, Complex.ofReal_im, mul_one, sub_zero, add_zero, Complex.add_im, Complex.mul_im,
    zero_add, Complex.ofReal_one, one_mul, Complex.ofReal_zero] at hrect
  have hint_vert : ∀ a b : ℝ, 0 < a → 0 < b →
      IntervalIntegrable (fun y : ℝ ↦ G ((w.re : ℂ) + (y : ℂ) * I)) volume a b :=
    fun a b ha hb ↦ (ContinuousOn.comp hG.continuousOn (by fun_prop) fun y hy ↦ by
      change 0 < ((w.re : ℂ) + (y : ℂ) * I).im; simp only [Complex.add_im, Complex.ofReal_im,
        Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero,
        zero_add]
      rcases le_total a b with hab | hab <;> [rw [uIcc_of_le hab] at hy; rw [uIcc_of_ge hab] at hy]
        <;> linarith [hy.1]).intervalIntegrable
  have hadj := intervalIntegral.integral_add_adjacent_intervals
    (hint_vert 1 Y zero_lt_one hY0) (hint_vert Y w.im hY0 hwim)
  dsimp only [Complex.wedgeIntegral, Kconst, c]
  simp only [Complex.I_re, Complex.I_im, Complex.mul_re, Complex.ofReal_re, mul_zero,
    Complex.ofReal_im, mul_one, sub_self, Complex.mul_im, add_zero, Complex.ofReal_one, one_mul]
  rw [← hadj, smul_add]; linear_combination hrect

private lemma intervalIntegral_eq_sub_of_primitive {F G : ℂ → ℂ} {γ γ' : ℝ → ℂ} {a b : ℝ}
    (hab : a ≤ b) (hFG : ∀ z : ℂ, 0 < z.im → HasDerivAt F (G z) z)
    (hG_cont : ContinuousOn G {u : ℂ | 0 < u.im}) (hγ_im : ∀ t ∈ Set.Icc a b, 0 < (γ t).im)
    (hγ_deriv : ∀ t ∈ Set.Icc a b, HasDerivAt γ (γ' t) t)
    (hγ'_cont : ContinuousOn γ' (Set.Icc a b)) :
    (∫ t in a..b, G (γ t) * γ' t) = F (γ b) - F (γ a) := by
  have hγ_cont : ContinuousOn γ (Set.Icc a b) :=
    fun t ht ↦ (hγ_deriv t ht).continuousAt.continuousWithinAt
  have hF_cont : ContinuousOn (fun t ↦ F (γ t)) [[a, b]] := by
    rw [uIcc_of_le hab]
    exact ContinuousOn.comp (t := {u : ℂ | 0 < u.im})
      (fun z (hz : 0 < z.im) ↦ (hFG z hz).continuousAt.continuousWithinAt) hγ_cont hγ_im
  have hint : IntervalIntegrable (fun t ↦ G (γ t) * γ' t) volume a b := by
    refine (ContinuousOn.mul ?_ (by rwa [uIcc_of_le hab])).intervalIntegrable
    rw [uIcc_of_le hab]; exact hG_cont.comp hγ_cont hγ_im
  refine intervalIntegral.integral_eq_sub_of_hasDeriv_right hF_cont (fun t ht ↦ ?_) hint
  rw [min_eq_left hab, max_eq_right hab] at ht
  simpa [Function.comp_def, smul_eq_mul, mul_comm] using
    (((hFG (γ t) (hγ_im t ⟨ht.1.le, ht.2.le⟩)).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t
      (hγ_deriv t ⟨ht.1.le, ht.2.le⟩)).hasDerivWithinAt

private lemma intervalIntegral_line_eq_sub {F G : ℂ → ℂ} {a b : ℝ} (hab : a ≤ b)
    (hFG : ∀ z : ℂ, 0 < z.im → HasDerivAt F (G z) z)
    (hG_cont : ContinuousOn G {u : ℂ | 0 < u.im}) (z₀ v : ℂ)
    (him : ∀ t ∈ Set.Icc a b, 0 < (z₀ + v * (t : ℂ)).im) :
    (∫ t in a..b, G (z₀ + v * (t : ℂ)) * v) =
      F (z₀ + v * (b : ℂ)) - F (z₀ + v * (a : ℂ)) :=
  intervalIntegral_eq_sub_of_primitive hab hFG hG_cont him
    (fun t _ ↦ by simpa [mul_comm] using ((hasDerivAt_ofReal_complex t).const_mul v).const_add z₀)
    continuousOn_const

/-- One-dimensional inversion substitution `u = t⁻¹` between `(1, ∞)` and `(0, 1)`. -/
theorem integral_Ioi_one_eq_integral_Ioo_inv (g : ℝ → ℂ) :
    (∫ u in Set.Ioi (1 : ℝ), g u) = ∫ t in Set.Ioo (0 : ℝ) 1, ((t ^ 2)⁻¹ : ℝ) • g t⁻¹ := by
  have himg : (fun t : ℝ ↦ t⁻¹) '' Set.Ioo (0 : ℝ) 1 = Set.Ioi (1 : ℝ) := by
    ext u; simp only [mem_image, mem_Ioo, mem_Ioi]
    exact ⟨fun ⟨t, ⟨ht0, ht1⟩, htu⟩ ↦ htu ▸ (one_lt_inv₀ ht0).mpr ht1,
      fun hu ↦ ⟨u⁻¹, ⟨inv_pos.mpr (zero_lt_one.trans hu), inv_lt_one_of_one_lt₀ hu⟩, inv_inv u⟩⟩
  rw [← himg, MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
    (fun t ht ↦ (hasDerivAt_inv ht.1.ne').hasDerivWithinAt) inv_injective.injOn]
  exact setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ by
    rw [abs_neg, abs_of_nonneg (by positivity)]

/-- Modular `S`-inversion identity sending `schwartzObliqueIntegral 0` to
`-schwartzImagRayIntegral` under `w₀(t) = -t¹⁰ f(i / t) i`. -/
theorem fourier_schwartzObliqueIntegral_zero {w₀ : ℝ → ℂ} {f : ℍ → ℂ} {α₀ αf : ℝ}
    (hα₀ : 0 < α₀) (hw₀_cont : ContinuousOn w₀ (Set.Ioi (0 : ℝ)))
    (hw₀_cusp : ∃ C > 0, ∃ t₀ > 0, ∀ t ∈ Set.Ioo (0 : ℝ) t₀, ‖w₀ t‖ ≤ C * Real.exp (-α₀ / t))
    (hαf : 0 < αf) (hf : MDiff f)
    (hf_cusp : ∃ C y₀, 0 < y₀ ∧ ∀ z : ℍ, y₀ ≤ z.im → ‖f z‖ ≤ C * Real.exp (-αf * z.im))
    (hrel : ∀ t : ℝ, 0 < t → w₀ t = -(t : ℂ) ^ 10 * (f (ofComplex (I * (t : ℂ)⁻¹)) * I))
    (y : EuclideanSpace ℝ (Fin 24)) :
    𝓕 (schwartzObliqueIntegral 0 w₀ hα₀ hw₀_cont hw₀_cusp) y =
      -schwartzImagRayIntegral f hαf hf hf_cusp y := by
  rw [schwartzObliqueIntegral, fourier_schwartzGaussianIntegral, schwartzImagRayIntegral,
    schwartzGaussianIntegral_apply, integral_Ioi_one_eq_integral_Ioo_inv, ← integral_neg]
  refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
  have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.1.ne'
  rw [upperHalfGaussian24_apply, upperHalfGaussian24_apply, modular_S_smul_coe,
    obliqueCurve_coe_of_pos 0 ht.1,
    obliqueCurve_coe_of_pos 0 (zero_lt_one.trans ((one_lt_inv₀ ht.1).mpr ht.2))]
  simp only [Complex.ofReal_zero, neg_zero, zero_add, Complex.real_smul, Complex.ofReal_inv,
    Complex.ofReal_pow]
  have hz12 : (I * (t : ℂ)) ^ (-12 : ℤ) = ((t : ℂ) ^ 12)⁻¹ := by
    rw [mul_zpow, I_zpow_neg_twelve, one_mul, show (-12 : ℤ) = -((12 : ℕ) : ℤ) by rfl,
      zpow_neg, zpow_natCast]
  rw [show -(I * (t : ℂ))⁻¹ = I * (t : ℂ)⁻¹ by rw [mul_inv, inv_I, neg_mul, neg_neg],
    hz12, hrel t ht.1]
  field_simp [ht_ne]

/-- Modular `S`-inversion identity sending `schwartzImagRayIntegral` to
`-schwartzObliqueIntegral 0` under `w₀(t) = -t¹⁰ f(i / t) i`. -/
theorem fourier_schwartzImagRayIntegral {w₀ : ℝ → ℂ} {f : ℍ → ℂ} {α₀ αf : ℝ}
    (hα₀ : 0 < α₀) (hw₀_cont : ContinuousOn w₀ (Set.Ioi (0 : ℝ)))
    (hw₀_cusp : ∃ C > 0, ∃ t₀ > 0, ∀ t ∈ Set.Ioo (0 : ℝ) t₀, ‖w₀ t‖ ≤ C * Real.exp (-α₀ / t))
    (hαf : 0 < αf) (hf : MDiff f)
    (hf_cusp : ∃ C y₀, 0 < y₀ ∧ ∀ z : ℍ, y₀ ≤ z.im → ‖f z‖ ≤ C * Real.exp (-αf * z.im))
    (hrel : ∀ t : ℝ, 0 < t → w₀ t = -(t : ℂ) ^ 10 * (f (ofComplex (I * (t : ℂ)⁻¹)) * I))
    (y : EuclideanSpace ℝ (Fin 24)) :
    𝓕 (schwartzImagRayIntegral f hαf hf hf_cusp) y =
      -schwartzObliqueIntegral 0 w₀ hα₀ hw₀_cont hw₀_cusp y := by
  rw [schwartzImagRayIntegral, fourier_schwartzGaussianIntegral, schwartzObliqueIntegral,
    schwartzGaussianIntegral_apply, integral_Ioi_one_eq_integral_Ioo_inv, ← integral_neg]
  refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
  have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.1.ne'
  rw [upperHalfGaussian24_apply, upperHalfGaussian24_apply, modular_S_smul_coe,
    obliqueCurve_coe_of_pos 0 (zero_lt_one.trans ((one_lt_inv₀ ht.1).mpr ht.2)),
    obliqueCurve_coe_of_pos 0 ht.1]
  simp only [Complex.ofReal_zero, neg_zero, zero_add, Complex.real_smul, Complex.ofReal_inv,
    Complex.ofReal_pow]
  have hz12 : (I * (t : ℂ)⁻¹) ^ (-12 : ℤ) = (t : ℂ) ^ 12 := by
    rw [mul_zpow, I_zpow_neg_twelve, one_mul, inv_zpow, show (-12 : ℤ) = -((12 : ℕ) : ℤ) by rfl,
      zpow_neg, zpow_natCast, inv_inv]
  rw [show -(I * (t : ℂ)⁻¹)⁻¹ = I * (t : ℂ) by rw [mul_inv, inv_inv, inv_I, neg_mul, neg_neg],
    hz12, hrel t ht.1]
  field_simp [ht_ne]

private lemma neg_one_div_im (w : ℂ) : (-1 / w).im = w.im / ‖w‖ ^ 2 := by
  rw [neg_div, one_div, Complex.neg_im, Complex.inv_im, neg_div, neg_neg,
    Complex.normSq_eq_norm_sq]

private lemma norm_oblique_sq (c t : ℝ) :
    ‖(c : ℂ) + (-(c : ℂ) + I) * (t : ℂ)‖ ^ 2 = c ^ 2 * (1 - t) ^ 2 + t ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.neg_re, Complex.I_re,
    add_zero, Complex.ofReal_im, mul_zero, sub_zero, Complex.add_im, Complex.mul_im,
    Complex.neg_im, neg_zero, Complex.I_im, zero_add]; ring

private lemma norm_neg_add_I_mul_sq (c t : ℝ) :
    ‖(-(c : ℂ) + I) * (t : ℂ)‖ ^ 2 = (c ^ 2 + 1) * t ^ 2 := by
  rw [Complex.norm_mul, mul_pow, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.neg_re, Complex.ofReal_re, Complex.I_re, add_zero,
    Complex.add_im, Complex.neg_im, Complex.ofReal_im, neg_zero, Complex.I_im, zero_add,
    Complex.norm_real, Real.norm_eq_abs, sq_abs]; ring

private lemma integrableOn_imag_of_strip_bound {G : ℂ → ℂ} (hG : ContinuousOn G {u : ℂ | 0 < u.im})
    (Y₀ C : ℝ) {α : ℝ} (hα : 0 < α)
    (hbound : ∀ t : ℝ, max 1 Y₀ ≤ t → ‖G (I * (t : ℂ))‖ ≤ C * Real.exp (-α * t)) :
    IntegrableOn (fun t : ℝ ↦ G (I * (t : ℂ)) * I) (Set.Ioi (1 : ℝ)) volume :=
  integrableOn_Ioi_one_of_exp_bound ((hG.comp (by fun_prop)
    fun _ ht ↦ by simpa using zero_lt_one.trans_le ht).mul continuousOn_const) Y₀ C hα
    fun t ht ↦ by rw [Complex.norm_mul, norm_I, mul_one]; exact hbound t ht

private lemma integrableOn_vertical_ray_of_cusp_and_infty (c : ℝ) {G : ℂ → ℂ}
    (hG_cont : ContinuousOn G {u : ℂ | 0 < u.im}) {K M : ℝ} (hK : 0 < K)
    (hM : ∀ u : ℂ, 0 < u.im → K ≤ (-1 / (u - (c : ℂ))).im → ‖G u‖ ≤ M)
    {Y₀ C α : ℝ} (hα : 0 < α)
    (hα_bound : ∀ u : ℂ, Y₀ ≤ u.im → |u.re| ≤ |c| → ‖G u‖ ≤ C * Real.exp (-α * u.im)) :
    IntegrableOn (fun t : ℝ ↦ G ((c : ℂ) + I * (t : ℂ)) * I) (Set.Ioi (0 : ℝ)) volume := by
  have hlow : IntegrableOn (fun t : ℝ ↦ G ((c : ℂ) + I * (t : ℂ)) * I) (Set.Ioo 0 1) volume := by
    refine integrableOn_Ioo_of_bound_near_zero ((hG_cont.comp (by fun_prop)
      fun _ ht ↦ by simpa using ht.1).mul continuousOn_const)
      (by positivity : 0 < 1 / (K * (1 + c ^ 2))) (B := max 0 M) fun t ht ↦ ?_
    rw [Complex.norm_mul, norm_I, mul_one]
    refine (hM _ (by simpa using ht.1) ?_).trans (le_max_right 0 M)
    rw [show ((c : ℂ) + I * (t : ℂ)) - (c : ℂ) = I * (t : ℂ) by ring, neg_one_div_im,
      show ‖I * (t : ℂ)‖ ^ 2 = t ^ 2 by simp [abs_of_pos ht.1], show (I * (t : ℂ)).im = t by simp]
    have h := (le_div_iff₀ (by positivity : 0 < K * (1 + c ^ 2))).mp ht.2.le
    exact (le_div_iff₀ (sq_pos_of_pos ht.1)).mpr (by nlinarith [sq_nonneg c, ht.1, h])
  have hhigh : IntegrableOn (fun t : ℝ ↦ G ((c : ℂ) + I * (t : ℂ)) * I) (Set.Ioi 1) volume :=
    integrableOn_Ioi_one_of_exp_bound ((hG_cont.comp (by fun_prop)
      fun _ ht ↦ by simpa using zero_lt_one.trans_le ht).mul continuousOn_const) Y₀ C hα
      fun t ht ↦ by
        rw [Complex.norm_mul, norm_I, mul_one]
        simpa using hα_bound ((c : ℂ) + I * (t : ℂ)) (by simpa using (le_max_right 1 Y₀).trans ht)
          (by simp)
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
  exact ((_root_.integrableOn_Ioc_iff_integrableOn_Ioo).mpr hlow).union hhigh

private lemma integrableOn_oblique_of_cusp (c : ℝ) {G : ℂ → ℂ}
    (hG_cont : ContinuousOn G {u : ℂ | 0 < u.im}) {K M : ℝ} (hK : 0 < K)
    (hM : ∀ u : ℂ, 0 < u.im → K ≤ (-1 / (u - (c : ℂ))).im → ‖G u‖ ≤ M) :
    IntegrableOn (fun t : ℝ ↦ G ((c : ℂ) + (-(c : ℂ) + I) * (t : ℂ)) * (-(c : ℂ) + I))
      (Set.Ioo (0 : ℝ) 1) volume := by
  refine integrableOn_Ioo_of_bound_near_zero ((hG_cont.comp (by fun_prop)
    fun _ ht ↦ by simpa using ht.1).mul continuousOn_const)
    (by positivity : 0 < 1 / (K * (1 + c ^ 2))) (B := max 0 M * ‖-(c : ℂ) + I‖) fun t ht ↦ ?_
  rw [Complex.norm_mul]; gcongr
  refine (hM _ (by simpa using ht.1) ?_).trans (le_max_right 0 M)
  rw [show ((c : ℂ) + (-(c : ℂ) + I) * (t : ℂ)) - (c : ℂ) = (-(c : ℂ) + I) * (t : ℂ) by ring,
    neg_one_div_im, show ((-(c : ℂ) + I) * (t : ℂ)).im = t by simp, norm_neg_add_I_mul_sq]
  have h1' : t * (K * (1 + c ^ 2)) ≤ 1 := (le_div_iff₀ (by positivity)).mp ht.2.le
  exact (le_div_iff₀ (mul_pos (by positivity) (sq_pos_of_pos ht.1))).mpr
    (by linarith [mul_le_mul_of_nonneg_right h1' ht.1.le])

private lemma norm_primitive_sub_le {F G : ℂ → ℂ}
    (hFG : ∀ z : ℂ, 0 < z.im → HasDerivAt F (G z) z)
    (hG_cont : ContinuousOn G {u : ℂ | 0 < u.im}) {z₁ z₂ : ℂ} {B : ℝ}
    (him : ∀ s ∈ Set.Icc (0 : ℝ) 1, 0 < (z₁ + (z₂ - z₁) * (s : ℂ)).im)
    (hB : ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖G (z₁ + (z₂ - z₁) * (s : ℂ))‖ ≤ B) :
    ‖F z₂ - F z₁‖ ≤ B * ‖z₂ - z₁‖ := by
  have hseg := intervalIntegral_line_eq_sub zero_le_one hFG hG_cont z₁ (z₂ - z₁) him
  rw [show z₁ + (z₂ - z₁) * ((1 : ℝ) : ℂ) = z₂ by push_cast; ring,
    show z₁ + (z₂ - z₁) * ((0 : ℝ) : ℂ) = z₁ by push_cast; ring] at hseg
  rw [← hseg]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := B * ‖z₂ - z₁‖)
    fun s hs ↦ ?_).trans_eq (by norm_num)
  rw [uIoc_of_le zero_le_one] at hs; rw [Complex.norm_mul]
  exact mul_le_mul_of_nonneg_right (hB s ⟨hs.1.le, hs.2⟩) (norm_nonneg _)

private lemma low_contour_sub_oblique_eq_primitive (c : ℝ) {F G : ℂ → ℂ}
    (hFG : ∀ z : ℂ, 0 < z.im → HasDerivAt F (G z) z)
    (hG_cont : ContinuousOn G {u : ℂ | 0 < u.im}) {K M : ℝ} (hK : 0 < K)
    (hM : ∀ u : ℂ, 0 < u.im → K ≤ (-1 / (u - (c : ℂ))).im → ‖G u‖ ≤ M)
    (hint_vert : IntegrableOn (fun t : ℝ ↦ G ((c : ℂ) + I * (t : ℂ)) * I)
      (Set.Ioo (0 : ℝ) 1) volume)
    (hint_obl : IntegrableOn
      (fun t : ℝ ↦ G ((c : ℂ) + (-(c : ℂ) + I) * (t : ℂ)) * (-(c : ℂ) + I))
      (Set.Ioo (0 : ℝ) 1) volume) :
    (∫ t in Set.Ioo (0 : ℝ) 1, G ((c : ℂ) + I * (t : ℂ)) * I) -
      (∫ t in Set.Ioo (0 : ℝ) 1, G ((c : ℂ) + (-(c : ℂ) + I) * (t : ℂ)) * (-(c : ℂ) + I)) =
      F ((c : ℂ) + I) - F I := by
  let δ₀ : ℝ := min (1 / 2) (1 / (K * (1 + c ^ 2) + 1)); have hδ₀_pos : 0 < δ₀ := by positivity
  have hev : (fun ε : ℝ ↦ (∫ t in ε..1, G ((c : ℂ) + I * (t : ℂ)) * I) -
      (∫ t in ε..1, G ((c : ℂ) + (-(c : ℂ) + I) * (t : ℂ)) * (-(c : ℂ) + I))) =ᶠ[𝓝[>] 0]
      fun ε : ℝ ↦ (F ((c : ℂ) + I) - F I) +
        (F ((c : ℂ) + (-(c : ℂ) + I) * (ε : ℂ)) - F ((c : ℂ) + I * (ε : ℂ))) := by
    filter_upwards [Ioo_mem_nhdsGT hδ₀_pos] with ε hε
    have hε1 : ε ≤ 1 := hε.2.le.trans ((min_le_left _ _).trans (by norm_num))
    rw [intervalIntegral_line_eq_sub hε1 hFG hG_cont (c : ℂ) I
        (fun t ht ↦ by simpa using hε.1.trans_le ht.1),
      intervalIntegral_line_eq_sub hε1 hFG hG_cont (c : ℂ) (-(c : ℂ) + I)
        (fun t ht ↦ by simpa using hε.1.trans_le ht.1)]
    simp only [Complex.ofReal_one, mul_one]; rw [show (c : ℂ) + (-(c : ℂ) + I) = I by ring]; ring
  refine tendsto_nhds_unique ((tendsto_intervalIntegral_Ioo_zero_one hint_vert).sub
    (tendsto_intervalIntegral_Ioo_zero_one hint_obl)) (Tendsto.congr' hev.symm ?_)
  suffices hzero : Tendsto
      (fun ε : ℝ ↦ F ((c : ℂ) + (-(c : ℂ) + I) * (ε : ℂ)) - F ((c : ℂ) + I * (ε : ℂ)))
      (𝓝[>] 0) (𝓝 0) by simpa using tendsto_const_nhds.add hzero
  refine tendsto_zero_iff_norm_tendsto_zero.mpr <|
    squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
      (g := fun ε : ℝ ↦ max 0 M * |c| * ε) ?_
      (by simpa using ((tendsto_id.const_mul (max 0 M * |c|)).mono_left nhdsWithin_le_nhds :
        Tendsto (fun ε : ℝ ↦ max 0 M * |c| * ε) (𝓝[>] 0) (𝓝 (max 0 M * |c| * 0))))
  filter_upwards [Ioo_mem_nhdsGT hδ₀_pos] with ε hε
  have hd : ((c : ℂ) + (-(c : ℂ) + I) * (ε : ℂ)) - ((c : ℂ) + I * (ε : ℂ)) =
      -(c : ℂ) * (ε : ℂ) := by ring
  refine (norm_primitive_sub_le hFG hG_cont (B := max 0 M)
    (fun s _ ↦ by rw [hd]; simpa using hε.1) fun s hs ↦ ?_).trans_eq
      (by rw [hd, Complex.norm_mul, norm_neg, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hε.1, ← mul_assoc])
  rw [hd]; refine (hM _ (by simpa using hε.1) ?_).trans (le_max_right 0 M)
  rw [show ((c : ℂ) + I * (ε : ℂ) + -(c : ℂ) * (ε : ℂ) * (s : ℂ)) - (c : ℂ) =
    (-((c * s : ℝ) : ℂ) + I) * (ε : ℂ) by push_cast; ring,
    neg_one_div_im, norm_neg_add_I_mul_sq (c * s) ε]
  simp only [Complex.mul_im, Complex.add_im, Complex.neg_im, Complex.ofReal_im, neg_zero,
    Complex.I_im, zero_add, Complex.ofReal_re, mul_zero, one_mul]
  rw [le_div_iff₀ (mul_pos (by positivity) (sq_pos_of_pos hε.1))]
  have h1' : ε * (K * (1 + c ^ 2) + 1) ≤ 1 :=
    (le_div_iff₀ (by positivity)).mp (hε.2.le.trans (min_le_right _ _))
  have hcs : (c * s) ^ 2 ≤ c ^ 2 := by
    rw [mul_pow]; exact mul_le_of_le_one_right (sq_nonneg c) (pow_le_one₀ hs.1 hs.2)
  have h2' : K * ((c * s) ^ 2 + 1) * ε ≤ 1 :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (show (c * s) ^ 2 + 1 ≤ 1 + c ^ 2 by linarith) hK.le) hε.1.le).trans (by nlinarith [hε.1])
  linarith [show K * (((c * s) ^ 2 + 1) * ε ^ 2) = (K * ((c * s) ^ 2 + 1) * ε) * ε by ring,
    mul_le_mul_of_nonneg_right h2' hε.1.le]

private lemma high_contour_sub_imag_eq_primitive (c : ℝ) {F G : ℂ → ℂ}
    (hFG : ∀ z : ℂ, 0 < z.im → HasDerivAt F (G z) z)
    (hG_cont : ContinuousOn G {u : ℂ | 0 < u.im}) {Y₀ C α : ℝ} (hα : 0 < α)
    (hα_bound : ∀ u : ℂ, Y₀ ≤ u.im → |u.re| ≤ |c| → ‖G u‖ ≤ C * Real.exp (-α * u.im))
    (hint_vert : IntegrableOn (fun t : ℝ ↦ G ((c : ℂ) + I * (t : ℂ)) * I) (Set.Ioi (1 : ℝ)) volume)
    (hint_imag : IntegrableOn (fun t : ℝ ↦ G (I * (t : ℂ)) * I) (Set.Ioi (1 : ℝ)) volume) :
    (∫ t in Set.Ioi (1 : ℝ), G ((c : ℂ) + I * (t : ℂ)) * I) -
      (∫ t in Set.Ioi (1 : ℝ), G (I * (t : ℂ)) * I) = F I - F ((c : ℂ) + I) := by
  let T₀ : ℝ := max 1 Y₀
  have hev : (fun T : ℝ ↦ (∫ t in (1 : ℝ)..T, G ((c : ℂ) + I * (t : ℂ)) * I) -
      (∫ t in (1 : ℝ)..T, G (I * (t : ℂ)) * I)) =ᶠ[atTop]
      fun T : ℝ ↦ (F I - F ((c : ℂ) + I)) + (F ((c : ℂ) + I * (T : ℂ)) - F (I * (T : ℂ))) := by
    filter_upwards [Filter.eventually_ge_atTop T₀] with T hT
    have hT1 : 1 ≤ T := (le_max_left 1 Y₀).trans hT
    have hI2 := intervalIntegral_line_eq_sub hT1 hFG hG_cont 0 I
      (fun t ht ↦ by simpa using zero_lt_one.trans_le ht.1)
    simp only [zero_add] at hI2
    rw [intervalIntegral_line_eq_sub hT1 hFG hG_cont (c : ℂ) I
      (fun t ht ↦ by simpa using zero_lt_one.trans_le ht.1), hI2]
    simp only [Complex.ofReal_one, mul_one]; ring
  refine tendsto_nhds_unique
    ((MeasureTheory.intervalIntegral_tendsto_integral_Ioi (a := 1) hint_vert tendsto_id).sub
      (MeasureTheory.intervalIntegral_tendsto_integral_Ioi (a := 1) hint_imag tendsto_id))
    (Tendsto.congr' hev.symm ?_)
  suffices hzero : Tendsto (fun T : ℝ ↦ F ((c : ℂ) + I * (T : ℂ)) - F (I * (T : ℂ))) atTop (𝓝 0) by
    simpa using tendsto_const_nhds.add hzero
  refine tendsto_zero_iff_norm_tendsto_zero.mpr <|
    squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
      (g := fun T : ℝ ↦ C * |c| * Real.exp (-α * T)) ?_
      (by simpa using (Real.tendsto_exp_atBot.comp
        (Filter.tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hα))).const_mul (C * |c|))
  filter_upwards [Filter.eventually_ge_atTop T₀] with T hT
  have hT_pos : 0 < T := (zero_lt_one.trans_le (le_max_left 1 Y₀)).trans_le hT
  have hTY : Y₀ ≤ T := (le_max_right 1 Y₀).trans hT
  have hd : ((c : ℂ) + I * (T : ℂ)) - I * (T : ℂ) = (c : ℂ) := by ring
  refine (norm_primitive_sub_le hFG hG_cont (B := C * Real.exp (-α * T))
    (fun s _ ↦ by rw [hd]; simpa using hT_pos) fun s hs ↦ ?_).trans_eq
      (by rw [hd, Complex.norm_real, Real.norm_eq_abs]; ring)
  rw [hd]
  have hg := hα_bound (I * (T : ℂ) + (c : ℂ) * (s : ℂ)) (by simpa using hTY) (by
    rw [show (I * (T : ℂ) + (c : ℂ) * (s : ℂ)).re = c * s by simp, abs_mul, abs_of_nonneg hs.1]
    exact mul_le_of_le_one_right (abs_nonneg c) hs.2)
  rwa [show (I * (T : ℂ) + (c : ℂ) * (s : ℂ)).im = T by simp] at hg

/-- **Upper-half-plane contour shift** from the vertical ray `c → c + i∞` to the oblique segment
`c → i` followed by the imaginary ray `i → i∞`, valid for any holomorphic `G` bounded in a cusp
horoball at `c` and exponentially decaying at `i∞` on the strip `|re u| ≤ |c|`. -/
theorem integral_vertical_ray_eq_oblique_add_imag_ray (c : ℝ) {G : ℂ → ℂ}
    (hG : DifferentiableOn ℂ G {u : ℂ | 0 < u.im})
    (hcusp : ∃ K > 0, ∃ M : ℝ, ∀ u : ℂ, 0 < u.im → K ≤ (-1 / (u - (c : ℂ))).im → ‖G u‖ ≤ M)
    (hinfty : ∃ Y₀ C : ℝ, ∃ α > 0, ∀ u : ℂ, Y₀ ≤ u.im → |u.re| ≤ |c| →
      ‖G u‖ ≤ C * Real.exp (-α * u.im)) :
    (∫ t in Set.Ioi (0 : ℝ), G ((c : ℂ) + I * (t : ℂ)) * I) =
      (∫ t in Set.Ioo (0 : ℝ) 1, G ((c : ℂ) + (-(c : ℂ) + I) * (t : ℂ)) * (-(c : ℂ) + I)) +
        (∫ t in Set.Ioi (1 : ℝ), G (I * (t : ℂ)) * I) := by
  obtain ⟨F, hFG⟩ := isExactOn_im_pos hG
  obtain ⟨K, hK, M, hM⟩ := hcusp; obtain ⟨Y₀, C, α, hα, hα_bound⟩ := hinfty
  have hint_vert := integrableOn_vertical_ray_of_cusp_and_infty c hG.continuousOn hK hM hα hα_bound
  have hint_obl := integrableOn_oblique_of_cusp c hG.continuousOn hK hM
  have hint_imag := integrableOn_imag_of_strip_bound hG.continuousOn Y₀ C hα fun t ht ↦ by
    simpa using hα_bound (I * (t : ℂ)) (by simpa using (le_max_right 1 Y₀).trans ht) (by simp)
  have hsplit : (∫ t in Set.Ioi (0 : ℝ), G ((c : ℂ) + I * (t : ℂ)) * I) =
      (∫ t in Set.Ioo (0 : ℝ) 1, G ((c : ℂ) + I * (t : ℂ)) * I) +
        (∫ t in Set.Ioi (1 : ℝ), G ((c : ℂ) + I * (t : ℂ)) * I) := by
    rw [← integral_Ioc_eq_integral_Ioo, ← setIntegral_union Set.Ioc_disjoint_Ioi_same
      measurableSet_Ioi (hint_vert.mono_set Ioc_subset_Ioi_self)
      (hint_vert.mono_set (Ioi_subset_Ioi zero_le_one)), Ioc_union_Ioi_eq_Ioi zero_le_one]
  rw [hsplit]
  linear_combination low_contour_sub_oblique_eq_primitive c hFG hG.continuousOn hK hM
    (hint_vert.mono_set Ioo_subset_Ioi_self) hint_obl +
    high_contour_sub_imag_eq_primitive c hFG hG.continuousOn hα hα_bound
      (hint_vert.mono_set (Ioi_subset_Ioi zero_le_one)) hint_imag

private lemma moebius_oblique_im_pos {c t : ℝ} (ht : 0 < t) :
    0 < (-1 / ((c : ℂ) + (-(c : ℂ) + I) * (t : ℂ))).im := by
  have him : 0 < ((c : ℂ) + (-(c : ℂ) + I) * (t : ℂ)).im := by simpa using ht
  rw [neg_one_div_im]
  have hne : ((c : ℂ) + (-(c : ℂ) + I) * (t : ℂ)) ≠ 0 := fun h ↦ by simp [h] at him
  positivity

private lemma moebius_oblique_sub {c t : ℝ} (hc : c ^ 2 = 1) (ht : 0 < t) :
    (-1 / ((c : ℂ) + (-(c : ℂ) + I) * (t : ℂ))) - (-(c : ℂ)) =
      ((-1 + (c : ℂ) * I) * (t : ℂ)) / ((c : ℂ) + (-(c : ℂ) + I) * (t : ℂ)) := by
  have hcC : (c : ℂ) ^ 2 = 1 := by exact_mod_cast hc
  have hz_im : 0 < ((c : ℂ) + (-(c : ℂ) + I) * (t : ℂ)).im := by simpa using ht
  have hz_ne : ((c : ℂ) + (-(c : ℂ) + I) * (t : ℂ)) ≠ 0 := fun h ↦ by simp [h] at hz_im
  rw [div_sub' hz_ne]; congr 1; linear_combination (1 - (t : ℂ)) * hcC

private lemma moebius_oblique_cusp_im {c t : ℝ} (hc : c ^ 2 = 1) (ht : 0 < t) :
    (-1 / ((-1 / ((c : ℂ) + (-(c : ℂ) + I) * (t : ℂ))) - (-(c : ℂ)))).im = 1 / (2 * t) := by
  have hcC : (c : ℂ) ^ 2 = 1 := by exact_mod_cast hc
  have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  have hci_ne : (-1 + (c : ℂ) * I) ≠ 0 := fun h ↦ by
    have him := congr_arg Complex.re h; simp at him
  have halg : -1 / ((-1 / ((c : ℂ) + (-(c : ℂ) + I) * (t : ℂ))) - (-(c : ℂ))) =
      (((2 * t)⁻¹ : ℝ) : ℂ) * ((c : ℂ) + I) - (c : ℂ) := by
    rw [moebius_oblique_sub hc ht, div_div_eq_mul_div,
      show (((2 * t)⁻¹ : ℝ) : ℂ) * ((c : ℂ) + I) = ((c : ℂ) + I) / (2 * (t : ℂ)) by
        push_cast; rw [div_eq_mul_inv]; ring,
      div_sub' (mul_ne_zero two_ne_zero ht_ne),
      div_eq_div_iff (mul_ne_zero hci_ne ht_ne) (mul_ne_zero two_ne_zero ht_ne)]
    linear_combination -(c : ℂ) * (t : ℂ) * I_sq + (-I * (t : ℂ) + 2 * I * (t : ℂ) ^ 2) * hcC
  rw [halg]; simp [Complex.mul_im, one_div]

private lemma integrableOn_moebius_oblique_of_cusp {c : ℝ} (hc : c ^ 2 = 1) {H : ℂ → ℂ}
    (hH_cont : ContinuousOn H {u : ℂ | 0 < u.im}) {K M : ℝ} (hK : 0 < K)
    (hM : ∀ u : ℂ, 0 < u.im → K ≤ (-1 / (u - (-(c : ℂ)))).im → ‖H u‖ ≤ M) :
    IntegrableOn
      (fun t : ℝ ↦ H (-1 / ((c : ℂ) + (-(c : ℂ) + I) * (t : ℂ))) *
        ((-(c : ℂ) + I) / ((c : ℂ) + (-(c : ℂ) + I) * (t : ℂ)) ^ 2))
      (Set.Ioo (0 : ℝ) 1) volume := by
  let σ : ℝ → ℂ := fun t ↦ -1 / ((c : ℂ) + (-(c : ℂ) + I) * (t : ℂ))
  let σ' : ℝ → ℂ := fun t ↦ (-(c : ℂ) + I) / ((c : ℂ) + (-(c : ℂ) + I) * (t : ℂ)) ^ 2
  have hcont_den : Continuous (fun t : ℝ ↦ (c : ℂ) + (-(c : ℂ) + I) * (t : ℂ)) := by fun_prop
  have hne_pos : ∀ t : ℝ, 0 < t → ((c : ℂ) + (-(c : ℂ) + I) * (t : ℂ)) ≠ 0 := fun t ht h ↦ by
    have him : 0 < ((c : ℂ) + (-(c : ℂ) + I) * (t : ℂ)).im := by simpa using ht
    simp [h] at him
  refine integrableOn_Ioo_of_bound_near_zero (ContinuousOn.mul
    (hH_cont.comp (continuousOn_const.div hcont_den.continuousOn fun t ht ↦ hne_pos t ht.1)
      fun _ ht ↦ moebius_oblique_im_pos ht.1)
    (continuousOn_const.div (hcont_den.pow 2).continuousOn
      fun t ht ↦ pow_ne_zero 2 (hne_pos t ht.1)))
    (by positivity : 0 < min (1 / 2) (1 / (2 * K))) (B := max 0 M * (2 * ‖-(c : ℂ) + I‖))
    fun t ht ↦ ?_
  have hd_ge : (1 / 2 : ℝ) ≤ ‖(c : ℂ) + (-(c : ℂ) + I) * (t : ℂ)‖ ^ 2 := by
    rw [norm_oblique_sq, hc, one_mul]; nlinarith [sq_nonneg (t - 1 / 2)]
  have hH_le : ‖H (σ t)‖ ≤ max 0 M := by
    refine (hM (σ t) (moebius_oblique_im_pos ht.1) ?_).trans (le_max_right 0 M)
    rw [moebius_oblique_cusp_im hc ht.1]
    have h2K : t * (2 * K) ≤ 1 :=
      (le_div_iff₀ (by positivity)).mp (ht.2.le.trans (min_le_right _ _))
    exact (le_div_iff₀ (mul_pos zero_lt_two ht.1)).mpr (by linarith)
  have hσ'_le : ‖σ' t‖ ≤ 2 * ‖-(c : ℂ) + I‖ := by
    dsimp only [σ']; rw [norm_div, norm_pow, div_le_iff₀ (by linarith)]
    nlinarith [hd_ge, norm_nonneg (-(c : ℂ) + I)]
  rw [Complex.norm_mul]; exact mul_le_mul hH_le hσ'_le (norm_nonneg _) (by positivity)

private lemma moebius_oblique_primitive_diff_tendsto {c : ℝ} (hc : c ^ 2 = 1) {P H : ℂ → ℂ}
    (hPH : ∀ z : ℂ, 0 < z.im → HasDerivAt P (H z) z)
    (hH_cont : ContinuousOn H {u : ℂ | 0 < u.im}) {K M : ℝ} (hK : 0 < K)
    (hM : ∀ u : ℂ, 0 < u.im → K ≤ (-1 / (u - (-(c : ℂ)))).im → ‖H u‖ ≤ M) :
    Tendsto (fun ε : ℝ ↦ P (-(c : ℂ) + ((c : ℂ) + I) * (ε : ℂ)) -
      P (-1 / ((c : ℂ) + (-(c : ℂ) + I) * (ε : ℂ)))) (𝓝[>] 0) (𝓝 0) := by
  let σ : ℝ → ℂ := fun t ↦ -1 / ((c : ℂ) + (-(c : ℂ) + I) * (t : ℂ))
  let γ : ℝ → ℂ := fun t ↦ -(c : ℂ) + ((c : ℂ) + I) * (t : ℂ)
  let δ₀ : ℝ := min (1 / 2) (1 / (16 * K + 1)); have hδ₀_pos : 0 < δ₀ := by positivity
  refine tendsto_zero_iff_norm_tendsto_zero.mpr <|
    squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
      (g := fun ε : ℝ ↦ max 0 M * (6 * ε)) ?_ (by
        simpa using (((tendsto_id.const_mul 6).const_mul (max 0 M)).mono_left nhdsWithin_le_nhds :
          Tendsto (fun ε : ℝ ↦ max 0 M * (6 * ε)) (𝓝[>] 0) (𝓝 (max 0 M * (6 * 0)))))
  filter_upwards [Ioo_mem_nhdsGT hδ₀_pos] with ε hε
  have hε_half : ε ≤ 1 / 2 := hε.2.le.trans (min_le_left _ _)
  have hd_ge : (1 / 2 : ℝ) ≤ (1 - ε) ^ 2 + ε ^ 2 := by nlinarith [sq_nonneg (ε - 1 / 2)]
  have hd_le : (1 - ε) ^ 2 + ε ^ 2 ≤ 1 := by nlinarith [hε.1, hε_half]
  have hd_eq : ‖(c : ℂ) + (-(c : ℂ) + I) * (ε : ℂ)‖ ^ 2 = (1 - ε) ^ 2 + ε ^ 2 := by
    rw [norm_oblique_sq, hc, one_mul]
  have hσ_im_ge : ε ≤ (σ ε).im := by
    dsimp only [σ]; rw [neg_one_div_im, hd_eq]; simp only [Complex.add_im, Complex.ofReal_im,
      Complex.mul_im, Complex.neg_im, neg_zero, Complex.I_im, zero_add, Complex.ofReal_re,
      mul_zero, one_mul]
    exact (le_div_iff₀ (by positivity)).mpr (by nlinarith [hε.1, hd_le])
  have hγ_sub_norm : ‖γ ε - (-(c : ℂ))‖ ≤ 2 * ε := by
    have hsq := norm_neg_add_I_mul_sq (-c) ε
    simp only [Complex.ofReal_neg, neg_neg, neg_sq, hc] at hsq
    rw [show γ ε - (-(c : ℂ)) = ((c : ℂ) + I) * (ε : ℂ) by dsimp only [γ]; ring]
    nlinarith [norm_nonneg (((c : ℂ) + I) * (ε : ℂ)), hε.1]
  have hσ_sub_norm : ‖σ ε - (-(c : ℂ))‖ ≤ 4 * ε := by
    rw [moebius_oblique_sub hc hε.1, norm_div]
    have hz_ge : (1 / 2 : ℝ) ≤ ‖(c : ℂ) + (-(c : ℂ) + I) * (ε : ℂ)‖ := by
      nlinarith [hd_eq, hd_ge, norm_nonneg ((c : ℂ) + (-(c : ℂ) + I) * (ε : ℂ))]
    have hnum_le : ‖(-1 + (c : ℂ) * I) * (ε : ℂ)‖ ≤ 2 * ε := by
      rw [show (-1 + (c : ℂ) * I) * (ε : ℂ) = I * (γ ε - (-(c : ℂ))) by
        dsimp only [γ]; linear_combination -(ε : ℂ) * I_sq, Complex.norm_mul, norm_I, one_mul]
      exact hγ_sub_norm
    exact (div_le_iff₀ (by linarith)).mpr (by nlinarith [hz_ge, hnum_le, hε.1])
  have hu_im : ∀ s ∈ Set.Icc (0 : ℝ) 1, ε ≤ (σ ε + (γ ε - σ ε) * (s : ℂ)).im := fun s hs ↦ by
    simp only [Complex.add_im, Complex.mul_im, Complex.sub_im, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, show (γ ε).im = ε by simp [γ] ]
    nlinarith [hs.1, hs.2, hσ_im_ge]
  have hdiff_le : ‖γ ε - σ ε‖ ≤ 6 * ε := by
    rw [show γ ε - σ ε = (γ ε - -(c : ℂ)) - (σ ε - -(c : ℂ)) by ring]
    exact (norm_sub_le _ _).trans (by linarith)
  refine (norm_primitive_sub_le hPH hH_cont (z₁ := σ ε) (z₂ := γ ε) (B := max 0 M)
    (fun s hs ↦ lt_of_lt_of_le hε.1 (hu_im s hs)) fun s hs ↦ ?_).trans
      (mul_le_mul_of_nonneg_left hdiff_le (le_max_left 0 M))
  set u := σ ε + (γ ε - σ ε) * (s : ℂ)
  have hu_ge : ε ≤ u.im := hu_im s hs
  have hu_im_pos : 0 < u.im := lt_of_lt_of_le hε.1 hu_ge
  refine (hM u hu_im_pos ?_).trans (le_max_right 0 M)
  have hs0 : 0 ≤ s := hs.1; have hs1 : 0 ≤ 1 - s := by linarith [hs.2]
  have hu_norm_le : ‖u - (-(c : ℂ))‖ ≤ 4 * ε := by
    rw [show u - (-(c : ℂ)) = ((1 - s : ℝ) : ℂ) * (σ ε - (-(c : ℂ))) +
      (s : ℂ) * (γ ε - (-(c : ℂ))) by dsimp only [u]; push_cast; ring]
    refine (norm_add_le _ _).trans ?_
    rw [Complex.norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs1,
      Complex.norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs0]
    nlinarith [add_le_add (mul_le_mul_of_nonneg_left hσ_sub_norm hs1)
      (mul_le_mul_of_nonneg_left hγ_sub_norm hs0), hε.1]
  have hne : u - (-(c : ℂ)) ≠ 0 := fun h ↦ by
    have him : 0 < (u - (-(c : ℂ))).im := by simpa using hu_im_pos
    simp [h] at him
  rw [neg_one_div_im, show (u - (-(c : ℂ))).im = u.im by simp, le_div_iff₀ (by positivity)]
  have h16 : ε * (16 * K + 1) ≤ 1 :=
    (le_div_iff₀ (by positivity)).mp (hε.2.le.trans (min_le_right _ _))
  have hu_sq : ‖u - -(c : ℂ)‖ ^ 2 ≤ 16 * ε ^ 2 := by
    nlinarith [hu_norm_le, norm_nonneg (u - -(c : ℂ)), hε.1]
  nlinarith [hu_ge, hu_sq, hK,
    mul_le_mul_of_nonneg_right (by linarith [hε.1] : 16 * K * ε ≤ 1) hε.1.le]

/-- **Möbius `w = -1 / z` contour identity** between the oblique segments `c → i` and `-c → i`
for `c ∈ {-1, 1}` (`c ^ 2 = 1`), valid for any holomorphic `H` on `{u : ℂ | 0 < u.im}` bounded in
a cusp horoball at `-c`. -/
theorem integral_moebius_oblique_eq_oblique {c : ℝ} (hc : c ^ 2 = 1) {H : ℂ → ℂ}
    (hH : DifferentiableOn ℂ H {u : ℂ | 0 < u.im})
    (hcusp : ∃ K > 0, ∃ M : ℝ, ∀ u : ℂ, 0 < u.im →
      K ≤ (-1 / (u - (-(c : ℂ)))).im → ‖H u‖ ≤ M) :
    (∫ t in Set.Ioo (0 : ℝ) 1, H (-1 / ((c : ℂ) + (-(c : ℂ) + I) * (t : ℂ))) *
      ((-(c : ℂ) + I) / ((c : ℂ) + (-(c : ℂ) + I) * (t : ℂ)) ^ 2)) =
      ∫ t in Set.Ioo (0 : ℝ) 1, H (-(c : ℂ) + ((c : ℂ) + I) * (t : ℂ)) * ((c : ℂ) + I) := by
  obtain ⟨P, hPH⟩ := isExactOn_im_pos hH; obtain ⟨K, hK, M, hM⟩ := hcusp
  have hint_lhs := integrableOn_moebius_oblique_of_cusp hc hH.continuousOn hK hM
  have hint_rhs : IntegrableOn
      (fun t : ℝ ↦ H (-(c : ℂ) + ((c : ℂ) + I) * (t : ℂ)) * ((c : ℂ) + I))
      (Set.Ioo (0 : ℝ) 1) volume := by
    simpa only [Complex.ofReal_neg, neg_neg] using
      integrableOn_oblique_of_cusp (-c) hH.continuousOn hK (by simpa [Complex.ofReal_neg] using hM)
  let σ : ℝ → ℂ := fun t ↦ -1 / ((c : ℂ) + (-(c : ℂ) + I) * (t : ℂ))
  let σ' : ℝ → ℂ := fun t ↦ (-(c : ℂ) + I) / ((c : ℂ) + (-(c : ℂ) + I) * (t : ℂ)) ^ 2
  let γ : ℝ → ℂ := fun t ↦ -(c : ℂ) + ((c : ℂ) + I) * (t : ℂ)
  suffices hsub0 : (∫ t in Set.Ioo (0 : ℝ) 1, H (σ t) * σ' t) -
      (∫ t in Set.Ioo (0 : ℝ) 1, H (γ t) * ((c : ℂ) + I)) = 0 from sub_eq_zero.mp hsub0
  have hev : (fun ε : ℝ ↦ (∫ t in ε..1, H (σ t) * σ' t) -
      (∫ t in ε..1, H (γ t) * ((c : ℂ) + I))) =ᶠ[𝓝[>] 0] fun ε : ℝ ↦ P (γ ε) - P (σ ε) := by
    filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < 1 / 2)] with ε hε
    have hε1 : ε ≤ 1 := hε.2.le.trans (by norm_num)
    have hne : ∀ t ∈ Set.Icc ε 1, ((c : ℂ) + (-(c : ℂ) + I) * (t : ℂ)) ≠ 0 := fun t ht h ↦ by
      have him : 0 < ((c : ℂ) + (-(c : ℂ) + I) * (t : ℂ)).im := by simpa using hε.1.trans_le ht.1
      simp [h] at him
    have hI1 := intervalIntegral_eq_sub_of_primitive hε1 hPH hH.continuousOn (γ := σ) (γ' := σ')
      (fun t ht ↦ moebius_oblique_im_pos (hε.1.trans_le ht.1))
      (fun t ht ↦ by
        have hd_inv := ((((hasDerivAt_ofReal_complex t).const_mul (-(c : ℂ) + I)).const_add
          (c : ℂ)).inv (hne t ht)).const_mul (-1 : ℂ)
        rw [mul_one, show (-1 : ℂ) * (-((-(c : ℂ) + I)) /
          ((c : ℂ) + (-(c : ℂ) + I) * (t : ℂ)) ^ 2) = σ' t by dsimp only [σ']; ring] at hd_inv
        exact hd_inv.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ by
          simp only [σ, Pi.inv_apply]; ring))
      (continuousOn_const.div ((by fun_prop : ContinuousOn
        (fun t : ℝ ↦ (c : ℂ) + (-(c : ℂ) + I) * (t : ℂ)) (Set.Icc ε 1)).pow 2)
        fun t ht ↦ pow_ne_zero 2 (hne t ht))
    rw [hI1, intervalIntegral_line_eq_sub hε1 hPH hH.continuousOn (-(c : ℂ)) ((c : ℂ) + I)
      (fun t ht ↦ by simpa using hε.1.trans_le ht.1), show σ 1 = I by
        dsimp only [σ]; simp only [Complex.ofReal_one, mul_one]
        rw [show (c : ℂ) + (-(c : ℂ) + I) = I by ring, neg_div, one_div, inv_I, neg_neg],
      show -(c : ℂ) + ((c : ℂ) + I) * ((1 : ℝ) : ℂ) = I by simp]; ring
  exact tendsto_nhds_unique ((tendsto_intervalIntegral_Ioo_zero_one hint_lhs).sub
    (tendsto_intervalIntegral_Ioo_zero_one hint_rhs))
    (Tendsto.congr' hev.symm (moebius_oblique_primitive_diff_tendsto hc hPH hH.continuousOn hK hM))

/-- Möbius `w = -1 / z` Fourier transformation identity swapping `schwartzObliqueIntegral c` and
`schwartzObliqueIntegral (-c)` for `c ∈ {-1, 1}`. -/
theorem fourier_schwartzObliqueIntegral_moebius {c : ℝ} (hc : c ^ 2 = 1)
    {w₁ w₂ : ℝ → ℂ} {α₁ α₂ : ℝ} (sgn : ℂ) {H₀ : ℂ → ℂ}
    (hα₁ : 0 < α₁) (hw₁_cont : ContinuousOn w₁ (Set.Ioi (0 : ℝ)))
    (hw₁_cusp : ∃ C > 0, ∃ t₀ > 0, ∀ t ∈ Set.Ioo (0 : ℝ) t₀, ‖w₁ t‖ ≤ C * Real.exp (-α₁ / t))
    (hα₂ : 0 < α₂) (hw₂_cont : ContinuousOn w₂ (Set.Ioi (0 : ℝ)))
    (hw₂_cusp : ∃ C > 0, ∃ t₀ > 0, ∀ t ∈ Set.Ioo (0 : ℝ) t₀, ‖w₂ t‖ ≤ C * Real.exp (-α₂ / t))
    (hH₀ : DifferentiableOn ℂ H₀ {u : ℂ | 0 < u.im})
    (hcusp : ∀ r : ℝ, ∃ K > 0, ∃ M : ℝ, ∀ u : ℂ, 0 < u.im →
      K ≤ (-1 / (u - (-(c : ℂ)))).im → ‖H₀ u * cexp ((Real.pi : ℂ) * I * (r : ℂ) ^ 2 * u)‖ ≤ M)
    (hlhs_pt : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      w₁ t * ((c : ℂ) + (-(c : ℂ) + I) * (t : ℂ)) ^ (-12 : ℤ) =
        H₀ (-1 / ((c : ℂ) + (-(c : ℂ) + I) * (t : ℂ))) *
          ((-(c : ℂ) + I) / ((c : ℂ) + (-(c : ℂ) + I) * (t : ℂ)) ^ 2))
    (hrhs_pt : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      H₀ (-(c : ℂ) + ((c : ℂ) + I) * (t : ℂ)) * ((c : ℂ) + I) = sgn * w₂ t)
    (y : EuclideanSpace ℝ (Fin 24)) :
    𝓕 (schwartzObliqueIntegral c w₁ hα₁ hw₁_cont hw₁_cusp) y =
      sgn * schwartzObliqueIntegral (-c) w₂ hα₂ hw₂_cont hw₂_cusp y := by
  have hmoeb := integral_moebius_oblique_eq_oblique hc (H := fun u ↦ H₀ u *
    cexp ((Real.pi : ℂ) * I * (‖y‖ : ℂ) ^ 2 * u))
    (hH₀.mul (differentiable_id.const_mul
      ((Real.pi : ℂ) * I * (‖y‖ : ℂ) ^ 2)).cexp.differentiableOn) (hcusp ‖y‖)
  rw [schwartzObliqueIntegral, fourier_schwartzGaussianIntegral, schwartzObliqueIntegral,
    schwartzGaussianIntegral_apply, ← integral_const_mul]
  refine (setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_).trans
    (hmoeb.trans (setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_))
  · rw [upperHalfGaussian24_apply, modular_S_smul_coe, obliqueCurve_coe_of_pos c ht.1,
      show -((c : ℂ) + (-(c : ℂ) + I) * (t : ℂ))⁻¹ =
        -1 / ((c : ℂ) + (-(c : ℂ) + I) * (t : ℂ)) by ring]
    linear_combination cexp ((Real.pi : ℂ) * I * (‖y‖ : ℂ) ^ 2 *
      (-1 / ((c : ℂ) + (-(c : ℂ) + I) * (t : ℂ)))) * hlhs_pt t ht
  · rw [upperHalfGaussian24_apply, obliqueCurve_coe_of_pos (-c) ht.1]
    simp only [Complex.ofReal_neg, neg_neg]
    linear_combination cexp ((Real.pi : ℂ) * I * (‖y‖ : ℂ) ^ 2 *
      (-(c : ℂ) + ((c : ℂ) + I) * (t : ℂ))) * hrhs_pt t ht

end ContourDeformation

end EuclideanGeometry
