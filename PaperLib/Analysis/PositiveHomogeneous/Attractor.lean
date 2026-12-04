/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PositiveHomogeneous.PolarMeasure
public import PaperLib.Analysis.PositiveHomogeneous.Oscillatory
public import PaperLib.Analysis.Calculus.RenormalizedIntegral.OscillatoryGamma
public import PaperLib.Analysis.Calculus.RenormalizedIntegral.Basic
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Analysis.SpecialFunctions.Exp.Deriv

/-!
# Positive and Imaginary Homogeneous Attractors

This module develops additive Haar change-of-variables formulas for one-parameter dilation groups
`E.rpowEnd t`, smooth/Schwartz positive homogeneous attractors `posHomAttractor`, and renormalized
imaginary homogeneous attractors `imagHomAttractor`.

For positive homogeneous `R` and continuous `Q` with `E ∈ exponentSet R ∩ exponentSet Q`,
`posHomAttractor R Q t x` is smooth on `(0, ∞) × V`, Schwartz for temperate `R, Q`, satisfies
`H_P^t(x) = t^{-μ_P} H_P^1(t^{-E*} x)` and `‖H_P^t(x)‖ ≤ t^{-μ_P} (2π)⁻ᵈ m(B_R(1)) Γ(μ_P+1)`.
For continuous `Q` with `|Q|` positive homogeneous of order `μ < 1`, `exp (-i t Q ξ - i ⟪x, ξ⟫)`
converges uniformly on `[t₀, ∞) × K` (`t₀ > 0`, `K` compact) along `absSublevelFamily hQ` via
polar coordinates (`PolarMeasure`), Van der Corput bounds (`Oscillatory`), and oscillatory Gamma
integrals (`OscillatoryGamma`), giving continuity, scaling, positivity
`(imagHomAttractor Q t 0).re > 0`, constant-sign closed forms, and `μ = 1` sharpness on `ℝ²`.

## Main declarations

* `ContinuousLinearMap.integral_comp_rpowEnd`, `setIntegral_sublevelSet_comp_rpowEnd`,
  `setIntegral_sublevelSet_sdiff_comp_rpowEnd`, `absSublevelFamily`: Haar change of variables
  and sublevel family `{|Q ξ| < τ}`.
* `ContinuousLinearMap.posHomAttractor`, `contDiffOn_posHomAttractor`,
  `exists_schwartzMap_posHomAttractor`, `mvPolynomial_hasTemperateGrowth`,
  `posHomAttractor_scaling`, `posHomAttractor_zero_zero_eq`, `norm_posHomAttractor_le_gamma`.
* `ContinuousLinearMap.imagHomAttractor`, `norm_setIntegral_sublevelSet_sdiff_imagHom_le`,
  `renormIntegrableUniformlyOn_imagHom`, `continuousOn_imagHomAttractor`,
  `imagHomAttractor_scaling`, `re_imagHomAttractor_zero`, `re_imagHomAttractor_zero_pos`,
  `imagHomAttractor_zero_of_const_sign`.
* `ContinuousLinearMap.homogeneousOrder_mul_normSq_finTwo`,
  `setIntegral_sublevelSet_mul_normSq_finTwo`, `not_renormIntegrableOn_mul_normSq_finTwo`.

## References

* E. Randles, *Oscillatory attractors and local limit theorems for convolution powers*,
  J. Math. Anal. Appl. (2023).
* H. Q. Bui and E. Randles, *A study of positive homogeneous functions*,
  J. Fourier Anal. Appl. 28(19) (2022).
* C. Bär, *Renormalized integrals and a trace formula for the heat kernel on complete
  Riemannian manifolds*, Contemp. Math. 584 (2012).
-/

public section

noncomputable section

open Filter MeasureTheory Metric PaperLib.MeasureTheory Set Topology
open scoped ContDiff ENNReal FourierTransform InnerProductSpace NNReal Real SchwartzMap
  intervalIntegral

namespace ContinuousLinearMap

/-! ### 1. Haar Change of Variables for `E.rpowEnd` and Sublevel Approximating Family -/

section HaarChangeOfVariables

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] (m : Measure V) [m.IsAddHaarMeasure]

/-- Additive Haar change of variables for the multiplicative one-parameter group `E.rpowEnd t`
(`t > 0`): `∫ f (t ^ E ξ) ∂m = t ^ (-tr E) • ∫ f ξ ∂m`. -/
theorem integral_comp_rpowEnd {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (E : V →L[ℝ] V) {t : ℝ} (ht : 0 < t) (f : V → F) :
    (∫ ξ, f (E.rpowEnd t ξ) ∂m) =
      t ^ (-LinearMap.trace ℝ V (E : V →ₗ[ℝ] V)) • ∫ ξ, f ξ ∂m := by
  let e : V ≃ᵐ V := (E.rpowEndEquiv t).toHomeomorph.toMeasurableEquiv
  have hdet_pos : 0 < LinearMap.det (E.rpowEnd t : V →ₗ[ℝ] V) := by
    change 0 < (E.rpowEnd t).det; rw [det_rpowEnd E ht]; exact Real.rpow_pos_of_pos ht _
  have hmap : Measure.map e m =
      ENNReal.ofReal (t ^ (-LinearMap.trace ℝ V (E : V →ₗ[ℝ] V))) • m := by
    change Measure.map (E.rpowEnd t : V →ₗ[ℝ] V) m = _
    rw [Measure.map_linearMap_addHaar_eq_smul_addHaar m hdet_pos.ne']; congr 2
    change |(E.rpowEnd t).det⁻¹| = t ^ (-LinearMap.trace ℝ V (E : V →ₗ[ℝ] V))
    rw [det_rpowEnd E ht, ← Real.rpow_neg ht.le, abs_of_pos (Real.rpow_pos_of_pos ht _)]
  calc ∫ ξ, f (E.rpowEnd t ξ) ∂m = ∫ y, f y ∂Measure.map e m := (integral_map_equiv e f).symm
    _ = t ^ (-LinearMap.trace ℝ V (E : V →ₗ[ℝ] V)) • ∫ ξ, f ξ ∂m := by
        rw [hmap, integral_smul_measure, ENNReal.toReal_ofReal (Real.rpow_pos_of_pos ht _).le]

private lemma setIntegral_image_rpowEnd {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (E : V →L[ℝ] V) {t : ℝ} (ht : 0 < t) (s : Set V) (f : V → F) :
    ∫ ξ in E.rpowEnd t '' s, f ξ ∂m =
      t ^ LinearMap.trace ℝ V (E : V →ₗ[ℝ] V) • ∫ ξ in s, f (E.rpowEnd t ξ) ∂m := by
  let e : V ≃ᵐ V := (E.rpowEndEquiv t).toHomeomorph.toMeasurableEquiv
  have hdet_pos := Real.rpow_pos_of_pos ht (LinearMap.trace ℝ V (E : V →ₗ[ℝ] V))
  have hdet_neg := Real.rpow_pos_of_pos ht (-LinearMap.trace ℝ V (E : V →ₗ[ℝ] V))
  have hmap : Measure.map e (m.restrict s) =
      ENNReal.ofReal (t ^ (-LinearMap.trace ℝ V (E : V →ₗ[ℝ] V))) •
        m.restrict (E.rpowEnd t '' s) := by
    refine Measure.ext fun A hA ↦ ?_
    rw [Measure.map_apply e.measurable hA, smul_apply, smul_eq_mul,
      Measure.restrict_apply (e.measurable hA), Measure.restrict_apply hA]
    have him : E.rpowEnd t '' ((e ⁻¹' A) ∩ s) = A ∩ (E.rpowEnd t '' s) := by
      ext y; simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_preimage]
      exact ⟨fun ⟨x, ⟨hxA, hxs⟩, h⟩ ↦ ⟨h ▸ hxA, x, hxs, h⟩,
        fun ⟨hyA, x, hxs, h⟩ ↦ ⟨x, ⟨h ▸ hyA, hxs⟩, h⟩⟩
    have hm := Measure.addHaar_image_continuousLinearMap m (E.rpowEnd t) ((e ⁻¹' A) ∩ s)
    rw [him] at hm
    change m (A ∩ E.rpowEnd t '' s) = ENNReal.ofReal |(E.rpowEnd t).det| * m ((e ⁻¹' A) ∩ s) at hm
    rw [det_rpowEnd E ht, abs_of_pos hdet_pos] at hm
    rw [hm, ← mul_assoc, ← ENNReal.ofReal_mul hdet_neg.le, ← Real.rpow_add ht,
      neg_add_cancel, Real.rpow_zero, ENNReal.ofReal_one, one_mul]
  rw [show ∫ ξ in s, f (E.rpowEnd t ξ) ∂m =
      t ^ (-LinearMap.trace ℝ V (E : V →ₗ[ℝ] V)) • ∫ ξ in E.rpowEnd t '' s, f ξ ∂m by
      change (∫ ξ in s, f (e ξ) ∂m) = _
      rw [(integral_map_equiv (μ := m.restrict s) e f).symm, hmap, integral_smul_measure,
        ENNReal.toReal_ofReal hdet_neg.le],
    smul_smul, ← Real.rpow_add ht, add_neg_cancel, Real.rpow_zero, one_smul]

/-- Additive Haar change of variables on a sublevel set `sublevelSet P τ` under `E.rpowEnd t`
for `E ∈ exponentSet P` and `t > 0`. -/
theorem setIntegral_sublevelSet_comp_rpowEnd {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {P : V → ℝ} {E : V →L[ℝ] V} (hE : E ∈ exponentSet P) {t : ℝ} (ht : 0 < t) (τ : ℝ)
    (f : V → F) :
    ∫ ξ in sublevelSet P (t * τ), f ξ ∂m =
      t ^ LinearMap.trace ℝ V (E : V →ₗ[ℝ] V) • ∫ ξ in sublevelSet P τ, f (E.rpowEnd t ξ) ∂m := by
  rw [← rpowEnd_image_sublevelSet hE ht τ]
  exact setIntegral_image_rpowEnd m E ht (sublevelSet P τ) f

/-- Additive Haar change of variables on an annular sublevel difference
`sublevelSet P (t * τ₂) \ sublevelSet P (t * τ₁)` under `E.rpowEnd t` for `E ∈ exponentSet P`
and `t > 0`. -/
theorem setIntegral_sublevelSet_sdiff_comp_rpowEnd {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {P : V → ℝ} {E : V →L[ℝ] V} (hE : E ∈ exponentSet P) {t : ℝ} (ht : 0 < t)
    (τ₁ τ₂ : ℝ) (f : V → F) :
    ∫ ξ in sublevelSet P (t * τ₂) \ sublevelSet P (t * τ₁), f ξ ∂m =
      t ^ LinearMap.trace ℝ V (E : V →ₗ[ℝ] V) •
        ∫ ξ in sublevelSet P τ₂ \ sublevelSet P τ₁, f (E.rpowEnd t ξ) ∂m := by
  rw [← rpowEnd_image_sublevelSet hE ht τ₂, ← rpowEnd_image_sublevelSet hE ht τ₁,
    ← Set.image_sdiff (show Function.Injective (E.rpowEnd t) from (E.rpowEndEquiv t).injective)]
  exact setIntegral_image_rpowEnd m E ht (sublevelSet P τ₂ \ sublevelSet P τ₁) f

end HaarChangeOfVariables

section AbsSublevelFamily

variable {V : Type*} [TopologicalSpace V] [MeasurableSpace V] [OpensMeasurableSpace V]

/-- The approximating family on `Set.univ` formed by the sublevel sets `{ξ : V | |Q ξ| < τ}` for
a continuous function `Q : V → ℝ`. -/
noncomputable def absSublevelFamily {Q : V → ℝ} (hQ : Continuous Q) :
    ApproximatingFamily V Set.univ where
  sets τ := sublevelSet (fun ξ ↦ |Q ξ|) τ
  sets_mono _ _ _ hle := sublevelSet_mono _ hle
  sets_subset _ _ := Set.subset_univ _
  measurableSet_sets _ _ := ((continuous_abs.comp hQ).isOpen_preimage _ isOpen_Iio).measurableSet
  exists_mem ξ _ := ⟨max |Q ξ| 0 + 1, by positivity, by
    rw [mem_sublevelSet_iff]; exact lt_of_le_of_lt (le_max_left _ _) (lt_add_one _)⟩

/-- Definitional formula for `absSublevelFamily`. -/
theorem absSublevelFamily_def {Q : V → ℝ} (hQ : Continuous Q) (τ : ℝ) :
    (absSublevelFamily hQ).sets τ = sublevelSet (fun ξ ↦ |Q ξ|) τ := by rfl

/-- Evaluation of `(absSublevelFamily hQ).sets τ`. -/
@[simp]
theorem absSublevelFamily_sets {Q : V → ℝ} (hQ : Continuous Q) (τ : ℝ) :
    (absSublevelFamily hQ).sets τ = sublevelSet (fun ξ ↦ |Q ξ|) τ := by rfl

end AbsSublevelFamily

section KernelNormHelpers

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

private lemma norm_cexp_neg_posHom_mul {R Q : V → ℝ} (t : ℝ) (x ξ : V) :
    ‖Complex.exp (-(t : ℂ) * ((R ξ : ℂ) + Complex.I * (Q ξ : ℂ))) *
        Complex.exp (-Complex.I * (⟪x, ξ⟫_ℝ : ℂ))‖ = Real.exp (-t * R ξ) := by
  have h1 : (-(t : ℂ) * ((R ξ : ℂ) + Complex.I * (Q ξ : ℂ))).re = -t * R ξ := by simp
  have h2 : (-Complex.I * (⟪x, ξ⟫_ℝ : ℂ)).re = 0 := by simp
  rw [norm_mul, Complex.norm_exp, Complex.norm_exp, h1, h2, Real.exp_zero, mul_one]

private lemma norm_cexp_neg_I_mul_sub (t q : ℝ) (x ξ : V) :
    ‖Complex.exp (-Complex.I * (t : ℂ) * (q : ℂ) - Complex.I * (⟪x, ξ⟫_ℝ : ℂ))‖ = 1 := by
  rw [show (-Complex.I * (t : ℂ) * (q : ℂ) - Complex.I * (⟪x, ξ⟫_ℝ : ℂ)) =
      ((-(t * q + ⟪x, ξ⟫_ℝ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

private lemma continuous_posHomKernel {R Q : V → ℝ} (hR : IsPositiveHomogeneous R)
    (hQ : Continuous Q) (t : ℝ) (x : V) :
    Continuous (fun ξ : V ↦ Complex.exp (-(t : ℂ) * ((R ξ : ℂ) + Complex.I * (Q ξ : ℂ))) *
      Complex.exp (-Complex.I * (⟪x, ξ⟫_ℝ : ℂ))) :=
  (Complex.continuous_exp.comp (continuous_const.mul
    ((Complex.continuous_ofReal.comp hR.continuous).add
      (continuous_const.mul (Complex.continuous_ofReal.comp hQ))))).mul
    (Complex.continuous_exp.comp (continuous_const.mul
      (Complex.continuous_ofReal.comp (continuous_const.inner continuous_id))))

private lemma continuous_imagHomKernel {Q : V → ℝ} (hQ : Continuous Q) (t : ℝ) (x : V) :
    Continuous (fun ξ : V ↦
      Complex.exp (-Complex.I * (t : ℂ) * (Q ξ : ℂ) - Complex.I * (⟪x, ξ⟫_ℝ : ℂ))) :=
  Complex.continuous_exp.comp ((continuous_const.mul (Complex.continuous_ofReal.comp hQ)).sub
    (continuous_const.mul
      (Complex.continuous_ofReal.comp (continuous_const.inner continuous_id))))

end KernelNormHelpers

/-! ### 2. Positive Homogeneous Attractors -/

section PositiveHomogeneousAttractor

section PosHomDef

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MeasureSpace V]

/-- The positive homogeneous attractor associated with `R, Q : V → ℝ` at time `t` and position
`x : V`: `posHomAttractor R Q t x = (2π)⁻ᵈ ∫ exp (-t (R ξ + i Q ξ)) exp (-i ⟪x, ξ⟫) dξ`. -/
noncomputable def posHomAttractor (R Q : V → ℝ) (t : ℝ) (x : V) : ℂ :=
  ((2 * Real.pi) ^ Module.finrank ℝ V : ℂ)⁻¹ *
    ∫ ξ : V, Complex.exp (-(t : ℂ) * ((R ξ : ℂ) + Complex.I * (Q ξ : ℂ))) *
      Complex.exp (-Complex.I * (⟪x, ξ⟫_ℝ : ℂ))

/-- Definitional formula for `posHomAttractor`. -/
theorem posHomAttractor_def (R Q : V → ℝ) (t : ℝ) (x : V) :
    posHomAttractor R Q t x =
      ((2 * Real.pi) ^ Module.finrank ℝ V : ℂ)⁻¹ *
        ∫ ξ : V, Complex.exp (-(t : ℂ) * ((R ξ : ℂ) + Complex.I * (Q ξ : ℂ))) *
          Complex.exp (-Complex.I * (⟪x, ξ⟫_ℝ : ℂ)) := by rfl

private lemma integral_posHom_zero_zero (R : V → ℝ) :
    (∫ ξ : V, Complex.exp (-((1 : ℝ) : ℂ) * ((R ξ : ℂ) + Complex.I * ((0 : V → ℝ) ξ : ℂ))) *
        Complex.exp (-Complex.I * (⟪(0 : V), ξ⟫_ℝ : ℂ))) =
      ((∫ ξ : V, Real.exp (-R ξ) : ℝ) : ℂ) := by
  rw [← integral_complex_ofReal]; congr 1 with ξ; simp [Complex.ofReal_exp]

end PosHomDef

section PosHomBounds

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

private lemma outer_posHom_bound {R Q : V → ℝ} (hR : IsPositiveHomogeneous R)
    (hQ : Continuous Q) {E : V →L[ℝ] V} (hE : E ∈ exponentSet R ∩ exponentSet Q) (k m : ℕ) :
    ∃ M ≥ 0, ∀ ξ : V, ξ ∉ sublevelSet R 1 →
      ‖ξ‖ ^ k * ‖(R ξ : ℂ) + Complex.I * (Q ξ : ℂ)‖ ^ m ≤ M * (R ξ) ^ (k * ‖E‖ + (m : ℝ)) := by
  obtain ⟨C₁, hC₁⟩ := hR.isCompact_unitalLevelSet.isBounded.subset_closedBall (0 : V)
  let M₁ : ℝ := max C₁ 0
  let Pnorm : V → ℝ := fun η ↦ ‖(R η : ℂ) + Complex.I * (Q η : ℂ)‖
  have hPnorm_cont : Continuous Pnorm := ((Complex.continuous_ofReal.comp hR.continuous).add
    (continuous_const.mul (Complex.continuous_ofReal.comp hQ))).norm
  obtain ⟨M₂, _, hη_P⟩ : ∃ M₂ ≥ 0, ∀ η ∈ unitalLevelSet R, Pnorm η ≤ M₂ := by
    rcases (unitalLevelSet R).eq_empty_or_nonempty with h_empty | h_ne
    · exact ⟨0, le_rfl, fun η hη ↦ False.elim (by rw [h_empty] at hη; exact hη)⟩
    · obtain ⟨η₀, _, hη₀⟩ := hR.isCompact_unitalLevelSet.exists_isMaxOn h_ne
        hPnorm_cont.continuousOn
      exact ⟨max (Pnorm η₀) 0, le_max_right _ _, fun η hη ↦
        (isMaxOn_iff.mp hη₀ η hη).trans (le_max_left _ _)⟩
  refine ⟨M₁ ^ k * M₂ ^ m, by positivity, fun ξ hξ ↦ ?_⟩
  have hR_ge : 1 ≤ R ξ := by simpa [mem_sublevelSet_iff] using hξ
  have hR_pos : 0 < R ξ := zero_lt_one.trans_le hR_ge
  let r : ℝ := R ξ; let η : V := E.rpowEnd r⁻¹ ξ
  have hη_mem : η ∈ unitalLevelSet R := rpowEnd_symm_mem_unitalLevelSet hR.posDef hE.1
    (fun h0 ↦ by rw [h0, hR.map_zero] at hR_ge; linarith)
  have hξ_eq : ξ = E.rpowEnd r η := (E.rpowEnd_apply_inv r ξ).symm
  have hnorm_le : ‖ξ‖ ≤ M₁ * r ^ ‖E‖ := by
    rw [hξ_eq, mul_comm M₁]
    exact (E.rpowEnd r).le_opNorm η |>.trans (mul_le_mul (E.norm_rpowEnd_le hR_ge)
      ((mem_closedBall_zero_iff.mp (hC₁ hη_mem)).trans (le_max_left _ _))
      (norm_nonneg _) (Real.rpow_nonneg hR_pos.le _))
  have hP_le : ‖(R ξ : ℂ) + Complex.I * (Q ξ : ℂ)‖ ≤ M₂ * r := by
    have hR_hom : R ξ = r * R η := by conv_lhs => rw [hξ_eq]; rw [hE.1 hR_pos η, smul_eq_mul]
    have hQ_hom : Q ξ = r * Q η := by conv_lhs => rw [hξ_eq]; rw [hE.2 hR_pos η, smul_eq_mul]
    rw [show ‖(R ξ : ℂ) + Complex.I * (Q ξ : ℂ)‖ = r * Pnorm η by
      rw [hR_hom, hQ_hom, show ((r * R η : ℝ) : ℂ) + Complex.I * ((r * Q η : ℝ) : ℂ) =
          (r : ℂ) * ((R η : ℂ) + Complex.I * (Q η : ℂ)) by push_cast; ring,
        norm_mul, Complex.norm_real, Real.norm_of_nonneg hR_pos.le], mul_comm]
    exact mul_le_mul_of_nonneg_right (hη_P η hη_mem) hR_pos.le
  calc ‖ξ‖ ^ k * ‖(R ξ : ℂ) + Complex.I * (Q ξ : ℂ)‖ ^ m
      ≤ (M₁ * r ^ ‖E‖) ^ k * (M₂ * r) ^ m := by gcongr
    _ = (M₁ ^ k * M₂ ^ m) * ((r ^ ‖E‖) ^ k * r ^ m) := by rw [mul_pow, mul_pow]; ring
    _ = (M₁ ^ k * M₂ ^ m) * r ^ (k * ‖E‖ + (m : ℝ)) := by
        congr 1; rw [← Real.rpow_natCast (r ^ ‖E‖) k, ← Real.rpow_mul hR_pos.le,
          ← Real.rpow_natCast r m, ← Real.rpow_add hR_pos, mul_comm ‖E‖ (k : ℝ)]

/-- Rapid decay / global boundedness of `‖ξ‖^k ‖P(ξ)‖^m exp(-t R(ξ))` for `t > 0`. -/
theorem bddAbove_norm_pow_mul_exp_neg_posHom {R Q : V → ℝ} (hR : IsPositiveHomogeneous R)
    (hQ : Continuous Q) (hexp : (exponentSet R ∩ exponentSet Q).Nonempty)
    {t : ℝ} (ht : 0 < t) (k m : ℕ) :
    BddAbove (Set.range fun ξ : V ↦
      ‖ξ‖ ^ k * ‖(R ξ : ℂ) + Complex.I * (Q ξ : ℂ)‖ ^ m * Real.exp (-t * R ξ)) := by
  obtain ⟨E, hE⟩ := hexp; obtain ⟨M, hM_nonneg, hM⟩ := outer_posHom_bound hR hQ hE k m
  have hf_cont : Continuous (fun ξ : V ↦
      ‖ξ‖ ^ k * ‖(R ξ : ℂ) + Complex.I * (Q ξ : ℂ)‖ ^ m * Real.exp (-t * R ξ)) :=
    ((continuous_norm.pow k).mul (((Complex.continuous_ofReal.comp hR.continuous).add
      (continuous_const.mul (Complex.continuous_ofReal.comp hQ))).norm.pow m)).mul
      (continuous_const.mul hR.continuous).rexp
  obtain ⟨C₁, hC₁⟩ := (hR.isBounded_sublevelSet 1).isCompact_closure.bddAbove_image
    hf_cont.continuousOn
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.mp ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero
    (k * ‖E‖ + (m : ℝ)) t ht).eventually (Metric.ball_mem_nhds 0 one_pos))
  obtain ⟨C₂, hC₂⟩ := isCompact_Icc.bddAbove_image (ContinuousOn.mul
    (ContinuousOn.rpow_const (s := Set.Icc 1 (max R₀ 1)) continuousOn_id fun r hr ↦
      Or.inl (zero_lt_one.trans_le hr.1).ne')
    (continuous_const.mul continuous_id).rexp.continuousOn)
  refine ⟨max C₁ (M * max C₂ 1), ?_⟩; rintro _ ⟨ξ, rfl⟩
  by_cases hξ : ξ ∈ sublevelSet R 1
  · exact (hC₁ ⟨ξ, subset_closure hξ, rfl⟩).trans (le_max_left _ _)
  · have hR_ge : 1 ≤ R ξ := by simpa [mem_sublevelSet_iff] using hξ
    have hCr : R ξ ^ (k * ‖E‖ + (m : ℝ)) * Real.exp (-t * R ξ) ≤ max C₂ 1 := by
      rcases le_or_gt (R ξ) (max R₀ 1) with hle | hgt
      · exact (hC₂ ⟨R ξ, ⟨hR_ge, hle⟩, rfl⟩).trans (le_max_left _ _)
      · have hb := hR₀ (R ξ) ((le_max_left R₀ 1).trans hgt.le)
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hb
        exact hb.le.trans (le_max_right _ _)
    exact (((mul_le_mul_of_nonneg_right (hM ξ hξ) (Real.exp_pos _).le).trans_eq
      (mul_assoc M _ _)).trans (mul_le_mul_of_nonneg_left hCr hM_nonneg)).trans (le_max_right _ _)

end PosHomBounds

section PosHomMeasure

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasureSpace V]

/-- Integrability of `‖ξ‖^k ‖P(ξ)‖^m exp(-t R(ξ))` on `V` for `t > 0`. -/
theorem integrable_norm_pow_mul_exp_neg_posHom [BorelSpace V]
    [(volume : Measure V).IsAddHaarMeasure] {R Q : V → ℝ} (hR : IsPositiveHomogeneous R)
    (hQ : Continuous Q) (hexp : (exponentSet R ∩ exponentSet Q).Nonempty)
    {t : ℝ} (ht : 0 < t) (k m : ℕ) :
    Integrable (fun ξ : V ↦
      ‖ξ‖ ^ k * ‖(R ξ : ℂ) + Complex.I * (Q ξ : ℂ)‖ ^ m * Real.exp (-t * R ξ)) := by
  let f : V → ℝ := fun ξ ↦
    ‖ξ‖ ^ k * ‖(R ξ : ℂ) + Complex.I * (Q ξ : ℂ)‖ ^ m * Real.exp (-t * R ξ)
  have hf_nn : ∀ ξ : V, 0 ≤ f ξ := fun ξ ↦ by dsimp [f]; positivity
  have hf_cont : Continuous f :=
    ((continuous_norm.pow k).mul (((Complex.continuous_ofReal.comp hR.continuous).add
      (continuous_const.mul (Complex.continuous_ofReal.comp hQ))).norm.pow m)).mul
      (continuous_const.mul hR.continuous).rexp
  rcases subsingleton_or_nontrivial V with hV | hV
  · have : IsFiniteMeasure (volume : Measure V) :=
      ⟨by rw [show (Set.univ : Set V) = {0} from Set.eq_singleton_iff_unique_mem.mpr
            ⟨Set.mem_univ 0, fun x _ ↦ Subsingleton.elim x 0⟩]
          exact isCompact_singleton.measure_lt_top⟩
    exact (integrable_const (f 0)).congr
      (Eventually.of_forall fun ξ ↦ by rw [Subsingleton.elim ξ 0])
  · obtain ⟨E, hE⟩ := hexp; have hμ_pos := hR.homogeneousOrder_pos
    rw [hR.integrable_iff_polar hE.1 volume hf_cont.aestronglyMeasurable]
    simp_rw [Real.norm_of_nonneg (hf_nn _)]
    obtain ⟨C₁, hC₁⟩ := (hR.isBounded_sublevelSet 1).isCompact_closure.bddAbove_image
      hf_cont.continuousOn
    obtain ⟨M, _, hM⟩ := outer_posHom_bound hR hQ hE k m
    let A : ℝ := max C₁ 0 * Real.exp t; let α : ℝ := k * ‖E‖ + (m : ℝ)
    let bound : ℝ → ℝ := fun r ↦ A * (r ^ (homogeneousOrder R - 1) * Real.exp (-t * r)) +
      M * (r ^ (homogeneousOrder R - 1 + α) * Real.exp (-t * r))
    have hint_rpow : ∀ c ≥ 0,
        IntegrableOn (fun r : ℝ ↦ r ^ (homogeneousOrder R - 1 + c) * Real.exp (-t * r))
          (Set.Ioi 0) := fun c _ ↦ by
      simpa [Real.rpow_one] using integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1)
        (s := homogeneousOrder R - 1 + c) (b := t) (by linarith) one_pos ht
    have h1 := hint_rpow 0 le_rfl; simp only [add_zero] at h1
    have hbound_int : IntegrableOn bound (Set.Ioi 0) :=
      (h1.const_mul A).add ((hint_rpow α (by positivity)).const_mul M)
    have hle_bound : ∀ (η : unitalLevelSet R) {r : ℝ}, 0 < r →
        r ^ (homogeneousOrder R - 1) * f (E.rpowEnd r η.1) ≤ bound r := fun η r hr ↦ by
      have hR_val : R (E.rpowEnd r η.1) = r := by
        rw [hE.1.apply hr η.1, smul_eq_mul, (mem_unitalLevelSet_iff R η.1).mp η.2, mul_one]
      have hpt :
          f (E.rpowEnd r η.1) ≤ A * Real.exp (-t * r) + M * (r ^ α * Real.exp (-t * r)) := by
        rcases lt_or_ge r 1 with hr1 | hr1
        · have hexp1 : 1 ≤ Real.exp t * Real.exp (-t * r) := by
            rw [← Real.exp_add, Real.one_le_exp_iff]; nlinarith
          have h1 := (hC₁ ⟨_, subset_closure (by rwa [mem_sublevelSet_iff, hR_val]), rfl⟩).trans
            (le_max_left C₁ 0)
          have h2 : max C₁ 0 ≤ A * Real.exp (-t * r) := by
            simpa [A, mul_assoc] using mul_le_mul_of_nonneg_left hexp1 (le_max_right C₁ 0)
          exact h1.trans (h2.trans (le_add_of_nonneg_right (by positivity)))
        · have h2 := hM (E.rpowEnd r η.1) (by rwa [mem_sublevelSet_iff, hR_val, not_lt])
          rw [hR_val] at h2
          have h3 : f (E.rpowEnd r η.1) ≤ M * (r ^ α * Real.exp (-t * r)) := by
            dsimp [f]; rw [hR_val, ← mul_assoc M]
            exact mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
          exact h3.trans (le_add_of_nonneg_left (by positivity))
      refine (mul_le_mul_of_nonneg_left hpt (Real.rpow_nonneg hr.le _)).trans_eq ?_
      dsimp only [bound]; rw [mul_add, ← mul_assoc, mul_comm (r ^ (homogeneousOrder R - 1)) A,
        mul_assoc A, mul_left_comm (r ^ (homogeneousOrder R - 1)) M, ← mul_assoc _ (r ^ α),
        ← Real.rpow_add hr]
    have h_rad_int (η : unitalLevelSet R) :
        IntegrableOn (fun r : ℝ ↦ (r ^ (homogeneousOrder R - 1)) • f (E.rpowEnd r η.1))
          (Set.Ioi 0) :=
      hbound_int.mono' (((ContinuousOn.rpow_const (s := Set.Ioi 0) continuousOn_id fun r hr ↦
        Or.inl hr.ne').smul (hf_cont.continuousOn.comp
          (E.continuousOn_rpowEnd.clm_apply continuousOn_const)
          fun _ _ ↦ Set.mem_univ _)).aestronglyMeasurable measurableSet_Ioi) (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
        rw [smul_eq_mul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hr.le _)
          (hf_nn _))]
        exact hle_bound η hr)
    refine ⟨Eventually.of_forall h_rad_int, ?_⟩
    have hcont_η : Continuous (fun η : unitalLevelSet R ↦
        ∫ r in Set.Ioi (0 : ℝ), r ^ (homogeneousOrder R - 1) * f (E.rpowEnd r η.1)) :=
      continuous_of_dominated (bound := bound)
        (fun η ↦ by simpa only [smul_eq_mul] using (h_rad_int η).aestronglyMeasurable)
        (fun η ↦ by
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hr.le _) (hf_nn _))]
          exact hle_bound η hr) hbound_int (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with r _
        exact continuous_const.mul
          (hf_cont.comp (continuous_const.clm_apply continuous_subtype_val)))
    refine (integrable_const (∫ r in Set.Ioi (0 : ℝ), bound r)).mono'
      hcont_η.aestronglyMeasurable (Eventually.of_forall fun η ↦ ?_)
    rw [Real.norm_of_nonneg (setIntegral_nonneg measurableSet_Ioi fun r hr ↦
      mul_nonneg (Real.rpow_nonneg hr.le _) (hf_nn _))]
    exact setIntegral_mono_on (by simpa only [smul_eq_mul] using h_rad_int η) hbound_int
      measurableSet_Ioi fun r hr ↦ hle_bound η hr

/-- Integrability of the positive homogeneous attractor kernel for `t > 0` and `x : V`. -/
theorem integrable_posHomKernel [BorelSpace V]
    [(volume : Measure V).IsAddHaarMeasure] {R Q : V → ℝ} (hR : IsPositiveHomogeneous R)
    (hQ : Continuous Q) (hexp : (exponentSet R ∩ exponentSet Q).Nonempty)
    {t : ℝ} (ht : 0 < t) (x : V) :
    Integrable (fun ξ : V ↦
      Complex.exp (-(t : ℂ) * ((R ξ : ℂ) + Complex.I * (Q ξ : ℂ))) *
        Complex.exp (-Complex.I * (⟪x, ξ⟫_ℝ : ℂ))) := by
  have hint := integrable_norm_pow_mul_exp_neg_posHom hR hQ hexp ht 0 0
  simp only [pow_zero, one_mul] at hint
  exact hint.mono' (continuous_posHomKernel hR hQ t x).aestronglyMeasurable
    (Eventually.of_forall fun ξ ↦ by rw [norm_cexp_neg_posHom_mul])

/-- Characterization of `posHomAttractor` as a renormalized integral along the sublevel family
`ApproximatingFamily.sublevel MeasurableSet.univ hR.continuous.measurable`. -/
theorem posHomAttractor_eq_renormIntegral [BorelSpace V]
    [(volume : Measure V).IsAddHaarMeasure] {R Q : V → ℝ} (hR : IsPositiveHomogeneous R)
    (hQ : Continuous Q) (hexp : (exponentSet R ∩ exponentSet Q).Nonempty)
    {t : ℝ} (ht : 0 < t) (x : V) :
    posHomAttractor R Q t x =
      ((2 * Real.pi) ^ Module.finrank ℝ V : ℂ)⁻¹ *
        renormIntegral volume
          (ApproximatingFamily.sublevel MeasurableSet.univ hR.continuous.measurable)
          (fun ξ : V ↦ Complex.exp (-(t : ℂ) * ((R ξ : ℂ) + Complex.I * (Q ξ : ℂ))) *
            Complex.exp (-Complex.I * (⟪x, ξ⟫_ℝ : ℂ))) := by
  rw [posHomAttractor_def,
    PaperLib.MeasureTheory.IntegrableOn.renormIntegral_eq
      (integrable_posHomKernel hR hQ hexp ht x).integrableOn,
    setIntegral_univ]

/-- Uniform renormalized convergence of the positive homogeneous attractor kernel on
`Set.Ici t₀ ×ˢ Set.univ` for every `t₀ > 0`. -/
theorem renormIntegrableUniformlyOn_posHomAttractor [BorelSpace V]
    [(volume : Measure V).IsAddHaarMeasure] {R Q : V → ℝ} (hR : IsPositiveHomogeneous R)
    (hQ : Continuous Q) (hexp : (exponentSet R ∩ exponentSet Q).Nonempty)
    {t₀ : ℝ} (ht₀ : 0 < t₀) :
    RenormIntegrableUniformlyOn volume
      (ApproximatingFamily.sublevel MeasurableSet.univ hR.continuous.measurable)
      (Set.Ici t₀ ×ˢ (Set.univ : Set V))
      (fun p : ℝ × V ↦ fun ξ : V ↦
        Complex.exp (-(p.1 : ℂ) * ((R ξ : ℂ) + Complex.I * (Q ξ : ℂ))) *
          Complex.exp (-Complex.I * (⟪p.2, ξ⟫_ℝ : ℂ))) := by
  let 𝒜 := ApproximatingFamily.sublevel MeasurableSet.univ hR.continuous.measurable
  refine (renormIntegrableUniformlyOn_iff_cauchy_of_integrableOn fun p hp _ _ ↦ by
    exact (integrable_posHomKernel hR hQ hexp
      (lt_of_lt_of_le ht₀ hp.1) p.2).integrableOn).mpr ?_
  intro ε hε
  have hint₀ : IntegrableOn (fun ξ : V ↦ Real.exp (-t₀ * R ξ)) Set.univ volume := by
    simpa only [pow_zero, one_mul] using
      (integrable_norm_pow_mul_exp_neg_posHom hR hQ hexp ht₀ 0 0).integrableOn
  obtain ⟨τ₀, hτ₀⟩ := Metric.tendsto_atTop.mp
    (PaperLib.MeasureTheory.IntegrableOn.tendsto_integral_sets (𝒜 := 𝒜) hint₀)
    (ε / 2) (half_pos hε)
  refine ⟨max τ₀ 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun p hp τ₁ τ₂ h₁ h₁₂ ↦ ?_⟩
  have hτ₁ : 0 < τ₁ := lt_of_lt_of_le (lt_of_lt_of_le zero_lt_one (le_max_right _ _)) h₁
  have h_dom : ‖∫ ξ in 𝒜.sets τ₂ \ 𝒜.sets τ₁,
      Complex.exp (-(p.1 : ℂ) * ((R ξ : ℂ) + Complex.I * (Q ξ : ℂ))) *
        Complex.exp (-Complex.I * (⟪p.2, ξ⟫_ℝ : ℂ))‖ ≤
      ∫ ξ in 𝒜.sets τ₂ \ 𝒜.sets τ₁, Real.exp (-t₀ * R ξ) :=
    (norm_integral_le_integral_norm _).trans (setIntegral_mono_on
      (integrable_posHomKernel hR hQ hexp (lt_of_lt_of_le ht₀ hp.1) p.2).norm.integrableOn
      (hint₀.mono_set (Set.subset_univ _))
      ((𝒜.measurableSet_sets (hτ₁.trans_le h₁₂)).diff (𝒜.measurableSet_sets hτ₁)) fun ξ _ ↦ by
        rw [norm_cexp_neg_posHom_mul, Real.exp_le_exp]
        exact mul_le_mul_of_nonneg_right (neg_le_neg hp.1) (hR.posDef.nonneg ξ))
  refine lt_of_le_of_lt h_dom ?_
  rw [setIntegral_sdiff (𝒜.measurableSet_sets hτ₁) (hint₀.mono_set (Set.subset_univ _))
    (𝒜.sets_mono hτ₁ h₁₂)]
  have d₁ := hτ₀ τ₁ ((le_max_left τ₀ 1).trans h₁)
  have d₂ := hτ₀ τ₂ ((le_max_left τ₀ 1).trans (h₁.trans h₁₂))
  rw [Real.dist_eq] at d₁ d₂
  linarith [le_abs_self ((∫ ξ in 𝒜.sets τ₂, Real.exp (-t₀ * R ξ)) -
    ∫ ξ in Set.univ, Real.exp (-t₀ * R ξ)),
    neg_le_abs ((∫ ξ in 𝒜.sets τ₁, Real.exp (-t₀ * R ξ)) -
    ∫ ξ in Set.univ, Real.exp (-t₀ * R ξ))]

/-- Joint smoothness of `(t, x) ↦ posHomAttractor R Q t x` on `(0, ∞) × V`. -/
theorem contDiffOn_posHomAttractor [BorelSpace V]
    [(volume : Measure V).IsAddHaarMeasure] {R Q : V → ℝ} (hR : IsPositiveHomogeneous R)
    (hQ : Continuous Q) (hexp : (exponentSet R ∩ exponentSet Q).Nonempty) :
    ContDiffOn ℝ ∞ (Function.uncurry (posHomAttractor R Q)) (Set.Ioi (0 : ℝ) ×ˢ Set.univ) := by
  let P : V → ℂ := fun ξ ↦ (R ξ : ℂ) + Complex.I * (Q ξ : ℂ)
  have hP_cont : Continuous P := (Complex.continuous_ofReal.comp hR.continuous).add
    (continuous_const.mul (Complex.continuous_ofReal.comp hQ))
  let L : V → (ℝ × V) →L[ℝ] ℂ := fun ξ ↦
    -(ContinuousLinearMap.smulRightL ℝ (ℝ × V) ℂ (ContinuousLinearMap.fst ℝ ℝ V) (P ξ)) -
      ContinuousLinearMap.smulRightL ℝ (ℝ × V) ℂ
        ((innerSL ℝ (E := V) ξ).comp (ContinuousLinearMap.snd ℝ ℝ V)) Complex.I
  have hL_apply (ξ : V) (p : ℝ × V) :
      L ξ p = -(p.1 : ℂ) * P ξ - Complex.I * (⟪p.2, ξ⟫_ℝ : ℂ) := by
    dsimp [L]
    simp only [sub_apply, neg_apply, ContinuousLinearMap.smulRightL_apply_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', innerSL_apply_apply,
      real_inner_comm, Complex.real_smul]
    ring
  have hL_cont : Continuous L :=
    ((ContinuousLinearMap.smulRightL ℝ (ℝ × V) ℂ
        (ContinuousLinearMap.fst ℝ ℝ V)).continuous.comp hP_cont).neg.sub
      (((ContinuousLinearMap.smulRightL ℝ (ℝ × V) ℂ).flip Complex.I).continuous.comp
        (((ContinuousLinearMap.compL ℝ (ℝ × V) V ℝ).flip
          (ContinuousLinearMap.snd ℝ ℝ V)).continuous.comp (innerSL ℝ (E := V)).continuous))
  have hL_norm (ξ : V) : ‖L ξ‖ ≤ ‖P ξ‖ + ‖ξ‖ :=
    ContinuousLinearMap.opNorm_le_bound (L ξ) (by positivity) fun p ↦ by
      rw [hL_apply]; refine (norm_sub_le _ _).trans ?_
      simp only [norm_mul, norm_neg, Complex.norm_real, Complex.norm_I, one_mul, Real.norm_eq_abs]
      have h1 : |p.1| * ‖P ξ‖ + |⟪p.2, ξ⟫_ℝ| ≤ ‖p‖ * ‖P ξ‖ + ‖p‖ * ‖ξ‖ :=
        add_le_add (mul_le_mul_of_nonneg_right (Real.norm_eq_abs p.1 ▸ norm_fst_le p)
          (norm_nonneg _)) ((abs_real_inner_le_norm p.2 ξ).trans
            (mul_le_mul_of_nonneg_right (norm_snd_le p) (norm_nonneg _)))
      linarith [h1]
  have hker_eq (ξ : V) (p : ℝ × V) :
      Complex.exp (-(p.1 : ℂ) * P ξ) * Complex.exp (-Complex.I * (⟪p.2, ξ⟫_ℝ : ℂ)) =
        Complex.exp (L ξ p) := by rw [← Complex.exp_add, hL_apply]; congr 1; ring
  intro p₀ hp₀
  let t₀ : ℝ := p₀.1 / 2; have ht₀ : 0 < t₀ := half_pos hp₀.1
  let U : Set (ℝ × V) := Set.Ioi t₀ ×ˢ Set.univ
  have hU_open : IsOpen U := isOpen_Ioi.prod isOpen_univ
  have hp₀_mem : p₀ ∈ U := ⟨half_lt_self hp₀.1, trivial⟩
  let ser : (ℝ × V) → V → FormalMultilinearSeries ℝ (ℝ × V) ℂ :=
    fun p ξ i ↦ iteratedFDeriv ℝ i (fun y ↦ Complex.exp (L ξ y)) p
  let bound : ℕ → V → ℝ := fun i ξ ↦
    2 ^ i * (‖P ξ‖ ^ i * Real.exp (-t₀ * R ξ) + ‖ξ‖ ^ i * Real.exp (-t₀ * R ξ))
  have hT := hasFTaylorSeriesUpToOn_integral_of_le_bound (μ := volume) (n := (∞ : ℕ∞ω))
    (F := fun p ξ ↦ Complex.exp (L ξ p)) (p := ser) hU_open (bound := bound) ?_ ?_ ?_ ?_
  · refine ((contDiffWithinAt_const.mul (hT.contDiffOn p₀ hp₀_mem)).congr
      (fun p _ ↦ by
        dsimp [Function.uncurry]; rw [posHomAttractor_def]; congr 2 with ξ; exact hker_eq ξ p)
      (by dsimp [Function.uncurry]; rw [posHomAttractor_def]; congr 2 with ξ; exact hker_eq ξ p₀)
      |>.contDiffAt (hU_open.mem_nhds hp₀_mem)).contDiffWithinAt
  · intro x _ i _
    have hcomp_fun : (fun ξ : V ↦ ser x ξ i) = fun ξ : V ↦
        (iteratedFDeriv ℝ i (Complex.exp : ℂ → ℂ) (L ξ x)).compContinuousLinearMap
          (fun _ : Fin i ↦ L ξ) := by
      ext ξ m
      exact congrArg (fun φ : (ℝ × V) [×i]→L[ℝ] ℂ ↦ φ m)
        ((L ξ).iteratedFDeriv_comp_right ((Complex.contDiff_exp (𝕜 := ℂ)).restrict_scalars ℝ)
          x (i := i) (mod_cast le_top))
    rw [hcomp_fun]
    have hcont1 : Continuous fun ξ : V ↦ iteratedFDeriv ℝ i (Complex.exp : ℂ → ℂ) (L ξ x) :=
      (((Complex.contDiff_exp (𝕜 := ℂ)).restrict_scalars ℝ).continuous_iteratedFDeriv
        (mod_cast le_top)).comp (hL_cont.clm_apply continuous_const)
    exact (((ContinuousMultilinearMap.compContinuousLinearMapContinuousMultilinear ℝ
      (fun _ : Fin i ↦ ℝ × V) (fun _ ↦ ℂ) ℂ).cont.comp
        (continuous_pi fun _ ↦ hL_cont)).clm_apply hcont1).aestronglyMeasurable
  · refine Eventually.of_forall fun ξ p hp i _ ↦ ?_
    have hexp_le : ‖Complex.exp (L ξ p)‖ ≤ Real.exp (-t₀ * R ξ) := by
      rw [← hker_eq ξ p, norm_cexp_neg_posHom_mul, Real.exp_le_exp]
      exact mul_le_mul_of_nonneg_right (neg_le_neg hp.1.le) (hR.posDef.nonneg ξ)
    have hmax : (max ‖P ξ‖ ‖ξ‖) ^ i ≤ ‖P ξ‖ ^ i + ‖ξ‖ ^ i := by
      rcases le_total ‖P ξ‖ ‖ξ‖ with hle | hle
      · exact (max_eq_right hle).symm ▸ le_add_of_nonneg_left (by positivity)
      · exact (max_eq_left hle).symm ▸ le_add_of_nonneg_right (by positivity)
    have hpow_le : (‖P ξ‖ + ‖ξ‖) ^ i ≤ 2 ^ i * (‖P ξ‖ ^ i + ‖ξ‖ ^ i) := by
      calc (‖P ξ‖ + ‖ξ‖) ^ i ≤ (2 * max ‖P ξ‖ ‖ξ‖) ^ i := by
            gcongr; linarith [le_max_left ‖P ξ‖ ‖ξ‖, le_max_right ‖P ξ‖ ‖ξ‖]
        _ = 2 ^ i * (max ‖P ξ‖ ‖ξ‖) ^ i := mul_pow _ _ _
        _ ≤ 2 ^ i * (‖P ξ‖ ^ i + ‖ξ‖ ^ i) := by gcongr
    calc ‖ser p ξ i‖ ≤ ‖Complex.exp (L ξ p)‖ * ‖L ξ‖ ^ i :=
          (L ξ).norm_iteratedFDeriv_cexp_comp_le i p
      _ ≤ Real.exp (-t₀ * R ξ) * (‖P ξ‖ + ‖ξ‖) ^ i := mul_le_mul hexp_le
          (pow_le_pow_left₀ (norm_nonneg (L ξ)) (hL_norm ξ) i) (by positivity) (Real.exp_pos _).le
      _ ≤ Real.exp (-t₀ * R ξ) * (2 ^ i * (‖P ξ‖ ^ i + ‖ξ‖ ^ i)) :=
          mul_le_mul_of_nonneg_left hpow_le (Real.exp_pos _).le
      _ = bound i ξ := by dsimp [bound]; ring
  · intro i _
    have h1 := integrable_norm_pow_mul_exp_neg_posHom hR hQ hexp ht₀ 0 i
    have h2 := integrable_norm_pow_mul_exp_neg_posHom hR hQ hexp ht₀ i 0
    simp only [pow_zero, one_mul, mul_one] at h1 h2; exact (h1.add h2).const_mul (2 ^ i : ℝ)
  · exact Eventually.of_forall fun ξ ↦ ((contDiff_iff_ftaylorSeries (n := (⊤ : ℕ∞))).mp
      ((Complex.contDiff_exp (𝕜 := ℂ)).restrict_scalars ℝ |>.comp
        (L ξ).contDiff)).hasFTaylorSeriesUpToOn U

/-- Every real multivariable polynomial evaluated on `EuclideanSpace ℝ (Fin d)` has temperate
growth. -/
theorem mvPolynomial_hasTemperateGrowth {d : ℕ} (p : MvPolynomial (Fin d) ℝ) :
    Function.HasTemperateGrowth
      (fun ξ : EuclideanSpace ℝ (Fin d) ↦ MvPolynomial.eval (fun j ↦ ξ j) p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simpa only [MvPolynomial.eval_C] using Function.HasTemperateGrowth.const c
  | add p q hp hq => simp only [map_add]; convert hp.add hq
  | mul_X p j hp =>
    simp only [MvPolynomial.eval_mul, MvPolynomial.eval_X]
    convert hp.mul (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin d) j).hasTemperateGrowth; simp

/-- When `R` and `Q` have temperate growth (e.g., polynomials on `ℝᵈ`), `posHomAttractor R Q t`
belongs to the Schwartz space `𝓢(V, ℂ)` for every `t > 0`. -/
theorem exists_schwartzMap_posHomAttractor [BorelSpace V]
    [(volume : Measure V).IsAddHaarMeasure] {R Q : V → ℝ} (hR : IsPositiveHomogeneous R)
    (hQ : Continuous Q) (hexp : (exponentSet R ∩ exponentSet Q).Nonempty)
    (htgR : Function.HasTemperateGrowth R) (htgQ : Function.HasTemperateGrowth Q)
    {t : ℝ} (ht : 0 < t) :
    ∃ f : 𝓢(V, ℂ), (f : V → ℂ) = posHomAttractor R Q t := by
  let φ : V → ℂ := fun ξ ↦ -(t : ℂ) * ((R ξ : ℂ) + Complex.I * (Q ξ : ℂ))
  have hφ : φ.HasTemperateGrowth := (Function.HasTemperateGrowth.const (-(t : ℂ))).mul
    ((Complex.hasTemperateGrowth_ofReal.comp htgR).add
      ((Function.HasTemperateGrowth.const Complex.I).mul
        (Complex.hasTemperateGrowth_ofReal.comp htgQ)))
  let g : 𝓢(V, ℂ) :=
    { toFun := fun ξ ↦ Complex.exp (φ ξ)
      smooth' := ((Complex.contDiff_exp (𝕜 := ℂ)).restrict_scalars ℝ).comp hφ.1
      decay' := fun k n ↦ by
        obtain ⟨k₁, C₁, hC₁, h₁⟩ := hφ.norm_iteratedFDeriv_le_uniform n
        let m : ℕ := k + k₁ * n
        choose Cj hCj using fun j : ℕ ↦ by
          simpa only [pow_zero, mul_one] using
            bddAbove_norm_pow_mul_exp_neg_posHom hR hQ hexp ht j 0
        let Csum : ℝ := ∑ j ∈ Finset.range (m + 1), (m.choose j : ℝ) * max (Cj j) 0
        refine ⟨(Nat.factorial n : ℝ) * (1 + C₁) ^ n * Csum, fun ξ ↦ ?_⟩
        have hcomp := norm_iteratedFDeriv_comp_le
          ((Complex.contDiff_exp (𝕜 := ℂ)).restrict_scalars ℝ) hφ.1 (mod_cast le_top) ξ
          (C := ‖Complex.exp (φ ξ)‖) (D := (1 + C₁) * (1 + ‖ξ‖) ^ k₁)
          (fun i _ ↦ (TauCeti.norm_iteratedFDeriv_real_cexp i (φ ξ)).le)
          (fun i hi hin ↦ (h₁ i hin ξ).trans
            ((mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one)
                (by positivity)).trans
              (le_self_pow₀ (one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right hC₁)
                (one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg _)))) (by omega))))
        have hφ_norm : ‖Complex.exp (φ ξ)‖ = Real.exp (-t * R ξ) := by
          rw [Complex.norm_exp]; congr 1; simp [φ]
        have hpoly : (1 + ‖ξ‖) ^ m * Real.exp (-t * R ξ) ≤ Csum := by
          rw [add_comm 1 ‖ξ‖, add_pow, Finset.sum_mul]
          exact Finset.sum_le_sum fun j _ ↦ by
            rw [show ‖ξ‖ ^ j * 1 ^ (m - j) * (m.choose j : ℝ) * Real.exp (-t * R ξ) =
              (m.choose j : ℝ) * (‖ξ‖ ^ j * Real.exp (-t * R ξ)) by ring]
            exact mul_le_mul_of_nonneg_left ((hCj j ⟨ξ, rfl⟩).trans (le_max_left _ _))
              (Nat.cast_nonneg _)
        calc ‖ξ‖ ^ k * ‖iteratedFDeriv ℝ n (fun x ↦ Complex.exp (φ x)) ξ‖
            ≤ (1 + ‖ξ‖) ^ k *
                (Nat.factorial n * Real.exp (-t * R ξ) * ((1 + C₁) * (1 + ‖ξ‖) ^ k₁) ^ n) := by
              rw [← hφ_norm]
              exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (by simp) k) hcomp
                (norm_nonneg _) (by positivity)
          _ ≤ (Nat.factorial n : ℝ) * (1 + C₁) ^ n * Csum := by
              rw [show (1 + ‖ξ‖) ^ k * (Nat.factorial n * Real.exp (-t * R ξ) *
                  ((1 + C₁) * (1 + ‖ξ‖) ^ k₁) ^ n) =
                (Nat.factorial n : ℝ) * (1 + C₁) ^ n * ((1 + ‖ξ‖) ^ m * Real.exp (-t * R ξ)) by
                simp only [m, mul_pow, ← pow_mul, pow_add]; ring]
              exact mul_le_mul_of_nonneg_left hpoly (by positivity) }
  let e : V ≃L[ℝ] V :=
    { toFun := ((2 * Real.pi)⁻¹ • ·), map_add' := fun _ _ ↦ smul_add _ _ _,
      map_smul' := fun _ _ ↦ smul_comm _ _ _, invFun := ((2 * Real.pi) • ·),
      left_inv := fun v ↦ by dsimp; rw [smul_smul, mul_inv_cancel₀ Real.two_pi_pos.ne', one_smul],
      right_inv := fun v ↦ by
        dsimp; rw [smul_smul, inv_mul_cancel₀ Real.two_pi_pos.ne', one_smul],
      continuous_toFun := continuous_const_smul _, continuous_invFun := continuous_const_smul _ }
  let c : ℝ≥0 :=
    (volume : Measure V).addHaarScalarFactor (@volume V measureSpaceOfInnerProductSpace)
  have hvol : (volume : Measure V) = c • (@volume V measureSpaceOfInnerProductSpace) :=
    Measure.isAddLeftInvariant_eq_smul _ _
  refine ⟨(((c : ℝ) : ℂ) * ((2 * Real.pi) ^ Module.finrank ℝ V : ℂ)⁻¹) •
    (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e (SchwartzMap.fourierTransformCLM ℂ g)), ?_⟩
  ext x
  rw [smul_apply, smul_eq_mul, SchwartzMap.compCLMOfContinuousLinearEquiv_apply,
    Function.comp_apply, SchwartzMap.fourierTransformCLM_apply, SchwartzMap.fourier_coe]
  change (((c : ℝ) : ℂ) * ((2 * Real.pi) ^ Module.finrank ℝ V : ℂ)⁻¹) *
      (𝓕 (g : V → ℂ) ((2 * Real.pi)⁻¹ • x)) = posHomAttractor R Q t x
  rw [Real.fourier_eq', posHomAttractor_def]
  conv_rhs => rw [hvol, integral_smul_nnreal_measure, NNReal.smul_def, Complex.real_smul]
  rw [mul_comm ((c : ℝ) : ℂ) _, mul_assoc]
  congr 2; refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
  have harg : (↑(-2 * Real.pi * ⟪ξ, (2 * Real.pi)⁻¹ • x⟫_ℝ) : ℂ) * Complex.I =
      -Complex.I * (⟪x, ξ⟫_ℝ : ℂ) := by
    rw [real_inner_smul_right, real_inner_comm x ξ]; push_cast; field_simp [Real.two_pi_pos.ne']
  dsimp only; rw [smul_eq_mul, harg, mul_comm]; rfl

/-- Homogeneous scaling identity for `posHomAttractor`: for `E ∈ exponentSet R ∩ exponentSet Q`,
`posHomAttractor R Q t x = t ^ (-μ_R) * posHomAttractor R Q 1 (E.adjoint.rpowEnd t⁻¹ x)`. -/
theorem posHomAttractor_scaling [BorelSpace V]
    [(volume : Measure V).IsAddHaarMeasure] {R Q : V → ℝ} (hR : IsPositiveHomogeneous R)
    {E : V →L[ℝ] V} (hE : E ∈ exponentSet R ∩ exponentSet Q) {t : ℝ} (ht : 0 < t) (x : V) :
    posHomAttractor R Q t x =
      ((t ^ (-homogeneousOrder R) : ℝ) : ℂ) *
        posHomAttractor R Q 1 (E.adjoint.rpowEnd t⁻¹ x) := by
  let g : V → ℂ := fun ζ ↦
    Complex.exp (-((R ζ : ℂ) + Complex.I * (Q ζ : ℂ))) *
      Complex.exp (-Complex.I * (⟪E.adjoint.rpowEnd t⁻¹ x, ζ⟫_ℝ : ℂ))
  have hcov : ∫ ξ : V,
      Complex.exp (-(t : ℂ) * ((R ξ : ℂ) + Complex.I * (Q ξ : ℂ))) *
        Complex.exp (-Complex.I * (⟪x, ξ⟫_ℝ : ℂ)) =
      t ^ (-homogeneousOrder R) • ∫ ζ : V, g ζ := by
    have h := integral_comp_rpowEnd (volume : Measure V) E ht g
    have hcongr : ∀ ξ : V, g (E.rpowEnd t ξ) =
        Complex.exp (-(t : ℂ) * ((R ξ : ℂ) + Complex.I * (Q ξ : ℂ))) *
          Complex.exp (-Complex.I * (⟪x, ξ⟫_ℝ : ℂ)) := fun ξ ↦ by
      dsimp [g]; rw [hE.1.apply ht ξ, hE.2.apply ht ξ, smul_eq_mul, smul_eq_mul,
        ← rpowEnd_adjoint, ContinuousLinearMap.adjoint_inner_left, rpowEnd_inv_apply]
      congr 2; push_cast; ring
    simp_rw [hcongr] at h; rw [h, ← hR.homogeneousOrder_eq_trace hE.1]
  rw [posHomAttractor_def, posHomAttractor_def, hcov, Complex.real_smul]
  dsimp [g]; simp only [neg_mul, one_mul]; rw [mul_left_comm]

/-- On-diagonal evaluation at `Q = 0`, `t = 1`, `x = 0`:
`posHomAttractor R 0 1 0 = ((2π)⁻ᵈ * m(B_R(1)) * Γ(μ_R + 1) : ℝ)`. -/
theorem posHomAttractor_zero_zero_eq [BorelSpace V]
    [(volume : Measure V).IsAddHaarMeasure] {R : V → ℝ} (hR : IsPositiveHomogeneous R) :
    posHomAttractor R 0 1 0 =
      (((2 * Real.pi) ^ Module.finrank ℝ V)⁻¹ * volume.real (sublevelSet R 1) *
        Real.Gamma (homogeneousOrder R + 1) : ℝ) := by
  have hreal_int :
      ∫ ξ : V, Real.exp (-R ξ) =
        volume.real (sublevelSet R 1) * Real.Gamma (homogeneousOrder R + 1) := by
    rcases subsingleton_or_nontrivial V with hV | hV
    · obtain ⟨E, hE⟩ := hR.nonempty_exponentSet
      rw [show (fun ξ : V ↦ Real.exp (-R ξ)) = fun _ ↦ (1 : ℝ) from funext fun ξ ↦ by
          rw [Subsingleton.elim ξ 0, hR.map_zero, neg_zero, Real.exp_zero],
        integral_const, smul_eq_mul, mul_one,
        show sublevelSet R 1 = Set.univ from Set.eq_univ_of_forall fun ξ ↦ by
          rw [mem_sublevelSet_iff, Subsingleton.elim ξ 0, hR.map_zero]; exact zero_lt_one,
        show homogeneousOrder R = 0 by
          rw [hR.homogeneousOrder_eq_trace hE, Subsingleton.elim (E : V →ₗ[ℝ] V) 0, map_zero],
        zero_add, Real.Gamma_one, mul_one]
    · obtain ⟨E, hE⟩ := hR.nonempty_exponentSet
      have hμ_pos := hR.homogeneousOrder_pos
      have hint_exp : Integrable (fun ξ : V ↦ Real.exp (-R ξ)) := by
        simpa using integrable_norm_pow_mul_exp_neg_posHom hR continuous_zero
          ⟨E, hE, fun _ _ _ ↦ by simp⟩ one_pos 0 0
      rw [hR.integral_eq_polar hE hint_exp]
      have hcongr (η : unitalLevelSet R) :
          (∫ r in Set.Ioi (0 : ℝ),
            (r ^ (homogeneousOrder R - 1)) • Real.exp (-R (E.rpowEnd r η.1))) =
            Real.Gamma (homogeneousOrder R) := by
        rw [Real.Gamma_eq_integral hμ_pos]
        refine setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
        rw [smul_eq_mul, hE.apply hr η.1, smul_eq_mul,
          (mem_unitalLevelSet_iff R η.1).mp η.2, mul_one, mul_comm]
      simp_rw [hcongr]
      rw [integral_const, smul_eq_mul, surfaceMeasure_real_univ volume hR, mul_right_comm,
        Real.Gamma_add_one hμ_pos.ne', mul_comm]
  rw [posHomAttractor_def, integral_posHom_zero_zero R, hreal_int]; push_cast; ring

/-- Pointwise uniform bound on `posHomAttractor R Q t x` in terms of `posHomAttractor R 0 1 0`. -/
theorem norm_posHomAttractor_le [BorelSpace V]
    [(volume : Measure V).IsAddHaarMeasure] {R Q : V → ℝ} (hR : IsPositiveHomogeneous R)
    (hexp : (exponentSet R ∩ exponentSet Q).Nonempty) {t : ℝ} (ht : 0 < t) (x : V) :
    ‖posHomAttractor R Q t x‖ ≤ t ^ (-homogeneousOrder R) * (posHomAttractor R 0 1 0).re := by
  obtain ⟨E, hE⟩ := hexp
  rw [posHomAttractor_scaling hR hE ht x, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_pos_of_pos ht _).le]
  refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_pos_of_pos ht _).le
  let y : V := E.adjoint.rpowEnd t⁻¹ x
  calc ‖posHomAttractor R Q 1 y‖
      = ((2 * Real.pi) ^ Module.finrank ℝ V)⁻¹ *
          ‖∫ ξ : V, Complex.exp (-(1 : ℂ) * ((R ξ : ℂ) + Complex.I * (Q ξ : ℂ))) *
            Complex.exp (-Complex.I * (⟪y, ξ⟫_ℝ : ℂ))‖ := by
          rw [posHomAttractor_def, norm_mul, norm_inv, norm_pow, norm_mul, Complex.norm_ofNat,
            Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.ofReal_one]
    _ ≤ ((2 * Real.pi) ^ Module.finrank ℝ V)⁻¹ * ∫ ξ : V, Real.exp (-R ξ) := by
        gcongr; refine (norm_integral_le_integral_norm _).trans_eq ?_
        congr 1 with ξ; rw [← Complex.ofReal_one, norm_cexp_neg_posHom_mul, neg_one_mul]
    _ = (posHomAttractor R 0 1 0).re := by
        rw [posHomAttractor_def, integral_posHom_zero_zero R, ← Complex.ofReal_ofNat 2,
          ← Complex.ofReal_mul, ← Complex.ofReal_pow, ← Complex.ofReal_inv,
          ← Complex.ofReal_mul, Complex.ofReal_re]

/-- Explicit Gamma-volume bound on `posHomAttractor R Q t x`:
`‖posHomAttractor R Q t x‖ ≤ t ^ (-μ_R) * ((2π)⁻ᵈ m(B_R(1)) Γ(μ_R + 1))`. -/
theorem norm_posHomAttractor_le_gamma [BorelSpace V]
    [(volume : Measure V).IsAddHaarMeasure] {R Q : V → ℝ} (hR : IsPositiveHomogeneous R)
    (hexp : (exponentSet R ∩ exponentSet Q).Nonempty) {t : ℝ} (ht : 0 < t) (x : V) :
    ‖posHomAttractor R Q t x‖ ≤
      t ^ (-homogeneousOrder R) *
        (((2 * Real.pi) ^ Module.finrank ℝ V)⁻¹ * volume.real (sublevelSet R 1) *
          Real.Gamma (homogeneousOrder R + 1)) := by
  refine (norm_posHomAttractor_le hR hexp ht x).trans_eq ?_
  rw [posHomAttractor_zero_zero_eq hR, Complex.ofReal_re]

end PosHomMeasure

end PositiveHomogeneousAttractor

/-! ### 3. Imaginary Homogeneous Attractors and `μ = 1` Sharpness -/

section ImaginaryHomogeneousAttractor

section ImagHomDef

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MeasureSpace V]
  [BorelSpace V]

/-- The imaginary homogeneous attractor associated with a continuous function `Q : V → ℝ` at time
`t` and position `x : V`, defined via the renormalized integral along `absSublevelFamily hQ` when
`Q` is continuous and guarded to `0` otherwise. -/
noncomputable def imagHomAttractor (Q : V → ℝ) (t : ℝ) (x : V) : ℂ :=
  @dite ℂ (Continuous Q) (Classical.propDecidable _)
    (fun hQ ↦ ((2 * Real.pi) ^ Module.finrank ℝ V : ℂ)⁻¹ *
      renormIntegral volume (absSublevelFamily hQ)
        (fun ξ : V ↦ Complex.exp (-Complex.I * (t : ℂ) * (Q ξ : ℂ) - Complex.I * (⟪x, ξ⟫_ℝ : ℂ))))
    (fun _ ↦ 0)

/-- Definitional characterization of `imagHomAttractor`. -/
theorem imagHomAttractor_def (Q : V → ℝ) (t : ℝ) (x : V) :
    imagHomAttractor Q t x = @dite ℂ (Continuous Q) (Classical.propDecidable _)
      (fun hQ ↦ ((2 * Real.pi) ^ Module.finrank ℝ V : ℂ)⁻¹ *
        renormIntegral volume (absSublevelFamily hQ) (fun ξ : V ↦
          Complex.exp (-Complex.I * (t : ℂ) * (Q ξ : ℂ) - Complex.I * (⟪x, ξ⟫_ℝ : ℂ))))
      (fun _ ↦ 0) := by rfl

/-- Default value of `imagHomAttractor Q t x` when `Q` is not continuous. -/
theorem imagHomAttractor_eq_of_not_continuous {Q : V → ℝ} (hQ : ¬ Continuous Q) (t : ℝ) (x : V) :
    imagHomAttractor Q t x = 0 := by
  rw [imagHomAttractor_def, dite_eq_right_of_eq_false (eq_false hQ)]

/-- Renormalized-integral formula for `imagHomAttractor Q t x` when `Q` is continuous. -/
theorem imagHomAttractor_eq_renormIntegral {Q : V → ℝ} (hQ : Continuous Q) (t : ℝ) (x : V) :
    imagHomAttractor Q t x = ((2 * Real.pi) ^ Module.finrank ℝ V : ℂ)⁻¹ *
      renormIntegral volume (absSublevelFamily hQ) (fun ξ : V ↦
        Complex.exp (-Complex.I * (t : ℂ) * (Q ξ : ℂ) - Complex.I * (⟪x, ξ⟫_ℝ : ℂ))) := by
  rw [imagHomAttractor_def, dite_eq_left_of_eq_true (eq_true hQ)]

end ImagHomDef

private lemma phase_hasDerivAt_and_second_deriv {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [CompleteSpace V] (F : V →L[ℝ] V) (t q μ : ℝ) (x η : V) {θ : ℝ}
    (hθ : 0 < θ) :
    HasDerivAt (fun s ↦ t * q * s ^ (1 / μ) + ⟪x, F.rpowEnd s η⟫_ℝ)
      ((t / μ) * q * θ ^ (1 / μ - 1) + ⟪x, θ⁻¹ • F.rpowEnd θ (F η)⟫_ℝ) θ ∧
    HasDerivAt (fun s ↦ (t / μ) * q * s ^ (1 / μ - 1) + ⟪x, s⁻¹ • F.rpowEnd s (F η)⟫_ℝ)
      (θ⁻¹ ^ 2 * ((t / μ) * (1 / μ - 1) * q * θ ^ (1 / μ) +
        ⟪x, F.rpowEnd θ ((F - 1) (F η))⟫_ℝ)) θ := by
  refine ⟨(((Real.hasDerivAt_rpow_const (p := 1 / μ) (Or.inl hθ.ne')).const_mul
      (t * q)).congr_deriv (by ring)).add
      ((innerSL ℝ x).hasFDerivAt.comp_hasDerivAt θ (F.hasDerivAt_rpowEnd_apply hθ η)), ?_⟩
  have hd1 : HasDerivAt (fun s ↦ (t / μ) * q * s ^ (1 / μ - 1))
      (θ⁻¹ ^ 2 * ((t / μ) * (1 / μ - 1) * q * θ ^ (1 / μ))) θ := by
    refine ((Real.hasDerivAt_rpow_const (p := 1 / μ - 1) (Or.inl hθ.ne')).const_mul
      ((t / μ) * q)).congr_deriv ?_
    have hpow : θ ^ (1 / μ - 1 - 1) = θ⁻¹ ^ 2 * θ ^ (1 / μ) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_natCast (θ ^ (-1 : ℝ)) 2, ← Real.rpow_mul hθ.le,
        ← Real.rpow_add hθ]; ring_nf
    rw [hpow]; ring
  exact (hd1.add (((innerSL ℝ x).hasFDerivAt.comp_hasDerivAt θ
    (F.hasDerivAt_rpowEnd_deriv_apply hθ η)).congr_deriv
      (real_inner_smul_right _ _ _))).congr_deriv (by ring)

private lemma abs_inner_rpowEnd_le {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {F : V →L[ℝ] V} {x y : V} {θ δ α C_K C_y B : ℝ} (hθ : 0 ≤ θ) (hδ : 0 ≤ δ)
    (hx : ‖x‖ ≤ C_K) (hy : ‖y‖ ≤ C_y) (hF : ‖F.rpowEnd θ‖ ≤ δ * θ ^ α)
    (hB : δ * (C_K * C_y) ≤ B) : |⟪x, F.rpowEnd θ y⟫_ℝ| ≤ B * θ ^ α := by
  have h1 : |⟪x, F.rpowEnd θ y⟫_ℝ| ≤ C_K * ((δ * θ ^ α) * C_y) :=
    (abs_real_inner_le_norm _ _).trans
      ((mul_le_mul_of_nonneg_left ((F.rpowEnd θ).le_opNorm _) (norm_nonneg _)).trans
        (mul_le_mul hx (mul_le_mul hF hy (norm_nonneg _) (by positivity))
          (by positivity) ((norm_nonneg x).trans hx)))
  exact h1.trans (by
    rw [show C_K * ((δ * θ ^ α) * C_y) = (δ * (C_K * C_y)) * θ ^ α by ring]
    exact mul_le_mul_of_nonneg_right hB (Real.rpow_nonneg hθ _))

section ImagHomTheorems

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasureSpace V] [BorelSpace V] [Nontrivial V] [(volume : Measure V).IsAddHaarMeasure]

/-- **Uniform Van der Corput Cauchy tail bound** for `imagHomAttractor` when `μ = μ_{|Q|} < 1`:
on `[t₀, ∞) × K` (`t₀ > 0`, `K` compact), the annular sublevel integrals
`∫_{|Q| ∈ [τ₁, τ₂)} exp (-i t Q(ξ) - i ⟪x, ξ⟫) dξ` vanish uniformly as `τ₁ → ∞`. -/
theorem norm_setIntegral_sublevelSet_sdiff_imagHom_le {Q : V → ℝ} (hQ : Continuous Q)
    (habs : IsPositiveHomogeneous (fun ξ ↦ |Q ξ|)) (hμ : homogeneousOrder (fun ξ ↦ |Q ξ|) < 1)
    {t₀ : ℝ} (ht₀ : 0 < t₀) {K : Set V} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∃ τ₀ > 0, ∀ t, t₀ ≤ t → ∀ x ∈ K, ∀ τ₁ τ₂, τ₀ ≤ τ₁ → τ₁ ≤ τ₂ →
      ‖∫ ξ in sublevelSet (fun ξ ↦ |Q ξ|) τ₂ \ sublevelSet (fun ξ ↦ |Q ξ|) τ₁,
        Complex.exp (-Complex.I * (t : ℂ) * (Q ξ : ℂ) - Complex.I * (⟪x, ξ⟫_ℝ : ℂ))‖ < ε := by
  let P : V → ℝ := fun ξ ↦ |Q ξ|
  let μ : ℝ := homogeneousOrder P
  have hμ_pos := habs.homogeneousOrder_pos
  obtain ⟨E, hE_abs⟩ := habs.nonempty_exponentSet
  have hE : E ∈ exponentSet Q := (exponentSet_abs hQ habs) ▸ hE_abs
  have htr : LinearMap.trace ℝ V (E : V →ₗ[ℝ] V) < 1 :=
    (habs.homogeneousOrder_eq_trace hE_abs) ▸ hμ
  let F : V →L[ℝ] V := μ⁻¹ • E
  obtain ⟨R_K, hR_K⟩ := hK.isBounded.subset_closedBall (0 : V)
  obtain ⟨R_S, hR_S⟩ := habs.isCompact_unitalLevelSet.isBounded.subset_closedBall (0 : V)
  let C_K : ℝ := max R_K 0; let C_S : ℝ := max R_S 0
  let M₁ : ℝ := max (C_K * (‖F‖ * C_S)) 1; let M₂ : ℝ := max (C_K * (‖(F - 1) * F‖ * C_S)) 1
  have hM₁_pos : 0 < M₁ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hM₂_pos : 0 < M₂ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hinv_sub_pos : 0 < 1 / μ - 1 := sub_pos.mpr (one_lt_one_div hμ_pos hμ)
  let δ : ℝ := min ((t₀ / (2 * μ)) / M₁) ((t₀ / (2 * μ)) * (1 / μ - 1) / M₂)
  have hδ_pos : 0 < δ := by positivity
  obtain ⟨θ₀, hθ₀_ge, hθ₀⟩ :=
    (habs.isContractingGroup hE_abs).exists_norm_rpowEnd_inv_smul_le htr hμ_pos hδ_pos
  let σ : Measure (unitalLevelSet P) := surfaceMeasure volume P; let σ_real : ℝ := σ.real Set.univ
  have hσ_nonneg : 0 ≤ σ_real := MeasureTheory.measureReal_nonneg
  let lam : ℝ := 4 * σ_real / (μ * ε) + 1; have hlam_pos : 0 < lam := by positivity
  obtain ⟨θ_lam, hθ_lam⟩ := eventually_atTop.mp
    (((tendsto_rpow_atTop hinv_sub_pos).const_mul_atTop
      (by positivity : 0 < t₀ / (2 * μ))).eventually (eventually_ge_atTop lam))
  let θ₁ : ℝ := max θ₀ (max θ_lam 1)
  have hθ₁_ge : 1 ≤ θ₁ := le_trans (le_max_right _ _) (le_max_right _ _)
  let τ₀ : ℝ := θ₁ ^ (1 / μ)
  have hτ₀_ge : 1 ≤ τ₀ := Real.one_le_rpow hθ₁_ge (one_div_pos.mpr hμ_pos).le
  refine ⟨τ₀, zero_lt_one.trans_le hτ₀_ge, fun t ht x hx τ₁ τ₂ hτ₁ hτ₁₂ ↦ ?_⟩
  have hτ₁_pos : 0 < τ₁ := zero_lt_one.trans_le (hτ₀_ge.trans hτ₁)
  rw [habs.setIntegral_sublevelSet_sdiff_eq_of_continuousOn hE_abs volume hτ₁_pos.le hτ₁₂
    (continuous_imagHomKernel hQ t x).continuousOn]
  let a : ℝ := τ₁ ^ μ; let b : ℝ := τ₂ ^ μ
  have ha_ge : θ₁ ≤ a := calc θ₁ = (θ₁ ^ (1 / μ)) ^ (1 / μ)⁻¹ :=
        (Real.rpow_rpow_inv (zero_le_one.trans hθ₁_ge) (one_div_ne_zero hμ_pos.ne')).symm
    _ = τ₀ ^ μ := by dsimp [τ₀]; rw [one_div, inv_inv]
    _ ≤ τ₁ ^ μ := Real.rpow_le_rpow (zero_lt_one.trans_le hτ₀_ge).le hτ₁ hμ_pos.le
  have hab : a ≤ b := Real.rpow_le_rpow hτ₁_pos.le hτ₁₂ hμ_pos.le
  have ha_ge_one : 1 ≤ a := hθ₁_ge.trans ha_ge
  have ha_ge_θ₀ : θ₀ ≤ a := (le_max_left _ _).trans ha_ge
  have ha_ge_lam : θ_lam ≤ a := (le_trans (le_max_left _ _) (le_max_right _ _)).trans ha_ge
  have hx_le : ‖x‖ ≤ C_K := (mem_closedBall_zero_iff.mp (hR_K hx)).trans (le_max_left _ _)
  have hM₁ : δ * (C_K * (‖F‖ * C_S)) ≤ t₀ / (2 * μ) :=
    (mul_le_mul_of_nonneg_left (le_max_left _ 1) hδ_pos.le).trans
      ((mul_le_mul_of_nonneg_right (min_le_left _ _) hM₁_pos.le).trans_eq
        (div_mul_cancel₀ _ hM₁_pos.ne'))
  have hM₂ : δ * (C_K * (‖(F - 1) * F‖ * C_S)) ≤ (t₀ / (2 * μ)) * (1 / μ - 1) :=
    (mul_le_mul_of_nonneg_left (le_max_left _ 1) hδ_pos.le).trans
      ((mul_le_mul_of_nonneg_right (min_le_right _ _) hM₂_pos.le).trans_eq
        (div_mul_cancel₀ _ hM₂_pos.ne'))
  have hη_bound (η : unitalLevelSet P) :
      ‖∫ r in τ₁..τ₂, (r ^ (μ - 1)) •
          Complex.exp (-Complex.I * (t : ℂ) * (Q (E.rpowEnd r η.1) : ℂ) -
            Complex.I * (⟪x, E.rpowEnd r η.1⟫_ℝ : ℂ))‖ ≤ μ⁻¹ * (2 / lam) := by
    have hQ_eta_cases : Q η.1 = 1 ∨ Q η.1 = -1 := abs_eq zero_le_one |>.mp η.2
    let f : ℝ → ℝ := fun θ ↦ t * Q η.1 * θ ^ (1 / μ) + ⟪x, F.rpowEnd θ η.1⟫_ℝ
    let f' : ℝ → ℝ := fun θ ↦
      (t / μ) * Q η.1 * θ ^ (1 / μ - 1) + ⟪x, θ⁻¹ • F.rpowEnd θ (F η.1)⟫_ℝ
    let f'' : ℝ → ℝ := fun θ ↦ θ⁻¹ ^ 2 * ((t / μ) * (1 / μ - 1) * Q η.1 * θ ^ (1 / μ) +
      ⟪x, F.rpowEnd θ ((F - 1) (F η.1))⟫_ℝ)
    have hf_sub : ∀ r ∈ Set.uIcc τ₁ τ₂,
        f (r ^ μ) = t * Q (E.rpowEnd r η.1) + ⟪x, E.rpowEnd r η.1⟫_ℝ := fun r hr ↦ by
      have hr_pos : 0 < r := hτ₁_pos.trans_le (Set.uIcc_of_le hτ₁₂ ▸ hr).1
      have hFr : F.rpowEnd (r ^ μ) η.1 = E.rpowEnd r η.1 := by
        dsimp [F]; rw [rpowEnd_smul E μ⁻¹ (Real.rpow_pos_of_pos hr_pos _),
          ← Real.rpow_mul hr_pos.le, mul_inv_cancel₀ hμ_pos.ne', Real.rpow_one]
      dsimp [f]; rw [← Real.rpow_mul hr_pos.le, mul_one_div_cancel hμ_pos.ne', Real.rpow_one,
        hFr, hE.apply hr_pos η.1, smul_eq_mul]; ring
    have hcov : (∫ θ in a..b, Complex.exp (-Complex.I * (f θ : ℂ))) = (μ : ℂ) *
        ∫ r in τ₁..τ₂, (r ^ (μ - 1)) •
          Complex.exp (-Complex.I * (t : ℂ) * (Q (E.rpowEnd r η.1) : ℂ) -
            Complex.I * (⟪x, E.rpowEnd r η.1⟫_ℝ : ℂ)) := by
      rw [← intervalIntegral.integral_deriv_smul_comp_of_deriv_nonneg
        (f := fun r : ℝ ↦ r ^ μ) (f' := fun r : ℝ ↦ μ * r ^ (μ - 1))
        (g := fun θ : ℝ ↦ Complex.exp (-Complex.I * (f θ : ℂ)))
        (Real.continuous_rpow_const hμ_pos.le).continuousOn
        (fun r hr ↦ Real.hasDerivAt_rpow_const
          (Or.inl (hτ₁_pos.trans (min_eq_left hτ₁₂ ▸ hr).1).ne'))
        (fun r hr ↦ mul_nonneg hμ_pos.le
          (Real.rpow_nonneg (hτ₁_pos.trans (min_eq_left hτ₁₂ ▸ hr).1).le _)),
        ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun r hr ↦ ?_
      simp only [Function.comp_apply, Complex.real_smul, Complex.ofReal_mul]
      rw [hf_sub r hr, mul_assoc]; congr 3; push_cast; ring
    have hη_le : ‖η.1‖ ≤ C_S := (mem_closedBall_zero_iff.mp (hR_S η.2)).trans (le_max_left _ _)
    have hF_rpow (θ : ℝ) (hθ : θ ≥ θ₀) : ‖F.rpowEnd θ‖ ≤ δ * θ ^ (1 / μ) := by
      simpa only [one_div] using hθ₀ θ hθ
    have h_inner1 : ∀ θ ≥ θ₀,
        |⟪x, θ⁻¹ • F.rpowEnd θ (F η.1)⟫_ℝ| ≤ (t₀ / (2 * μ)) * θ ^ (1 / μ - 1) := fun θ hθ ↦ by
      have hθ_pos : 0 < θ := lt_of_lt_of_le (zero_lt_one.trans_le hθ₀_ge) hθ
      have hbd := abs_inner_rpowEnd_le hθ_pos.le hδ_pos.le hx_le
        ((F.le_opNorm η.1).trans (mul_le_mul_of_nonneg_left hη_le (norm_nonneg _)))
        (hF_rpow θ hθ) hM₁
      rw [real_inner_smul_right, abs_mul, abs_of_pos (inv_pos.mpr hθ_pos)]
      calc θ⁻¹ * |⟪x, F.rpowEnd θ (F η.1)⟫_ℝ| ≤ θ⁻¹ * ((t₀ / (2 * μ)) * θ ^ (1 / μ)) := by gcongr
        _ = (t₀ / (2 * μ)) * θ ^ (1 / μ - 1) := by
            rw [← mul_assoc, mul_comm θ⁻¹ (t₀ / (2 * μ)), mul_assoc, ← Real.rpow_neg_one,
              ← Real.rpow_add hθ_pos, sub_eq_neg_add]
    have h_inner2 : ∀ θ ≥ θ₀, |⟪x, F.rpowEnd θ ((F - 1) (F η.1))⟫_ℝ| ≤
        (t₀ / (2 * μ)) * (1 / μ - 1) * θ ^ (1 / μ) := fun θ hθ ↦
      abs_inner_rpowEnd_le (lt_of_lt_of_le (zero_lt_one.trans_le hθ₀_ge) hθ).le hδ_pos.le hx_le
        ((((F - 1) * F).le_opNorm η.1).trans (mul_le_mul_of_nonneg_left hη_le (norm_nonneg _)))
        (hF_rpow θ hθ) hM₂
    have hf_deriv : ∀ θ ∈ Set.Icc a b, HasDerivAt f (f' θ) θ := fun θ hθ ↦
      (phase_hasDerivAt_and_second_deriv F t (Q η.1) μ x η.1
        (lt_of_lt_of_le (zero_lt_one.trans_le ha_ge_one) hθ.1)).1
    have hf'_cont : ContinuousOn f' (Set.Icc a b) := by
      have hpos : ∀ θ ∈ Set.Icc a b, 0 < θ := fun θ hθ ↦
        lt_of_lt_of_le (zero_lt_one.trans_le ha_ge_one) hθ.1
      exact (ContinuousOn.mul continuousOn_const (ContinuousOn.rpow_const (s := Set.Icc a b)
        continuousOn_id fun θ hθ ↦ Or.inl (hpos θ hθ).ne')).add (ContinuousOn.inner
        continuousOn_const ((ContinuousOn.inv₀ continuousOn_id fun θ hθ ↦
          (hpos θ hθ).ne').smul
          ((F.continuousOn_rpowEnd.mono hpos).clm_apply continuousOn_const)))
    have hf'_diff : ∀ θ ∈ Set.Ioo a b, HasDerivAt f' (f'' θ) θ := fun θ hθ ↦
      (phase_hasDerivAt_and_second_deriv F t (Q η.1) μ x η.1
        (lt_of_lt_of_le (zero_lt_one.trans_le ha_ge_one) hθ.1.le)).2
    have ht_le_f'' : ∀ θ > 0, (t₀ / (2 * μ)) * (1 / μ - 1) * θ ^ (1 / μ) ≤
        (t / μ) * (1 / μ - 1) * θ ^ (1 / μ) := fun θ hθ_pos ↦
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (by rw [← div_div]; exact div_le_div_of_nonneg_right (by linarith) hμ_pos.le)
        hinv_sub_pos.le) (Real.rpow_pos_of_pos hθ_pos _).le
    have hf'_mono : MonotoneOn f' (Set.Icc a b) ∨ AntitoneOn f' (Set.Icc a b) := by
      rcases hQ_eta_cases with hQ1 | hQm1
      · refine Or.inl (monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b) hf'_cont
          (fun θ hθ ↦ (hf'_diff θ (by rwa [interior_Icc] at hθ)).hasDerivWithinAt) fun θ hθ ↦ ?_)
        rw [interior_Icc] at hθ; dsimp [f'']; rw [hQ1, mul_one]
        exact mul_nonneg (sq_nonneg _)
          (by linarith [neg_le_of_abs_le (h_inner2 θ (ha_ge_θ₀.trans hθ.1.le)),
            ht_le_f'' θ (lt_of_lt_of_le (zero_lt_one.trans_le ha_ge_one) hθ.1.le)])
      · refine Or.inr (antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a b) hf'_cont
          (fun θ hθ ↦ (hf'_diff θ (by rwa [interior_Icc] at hθ)).hasDerivWithinAt) fun θ hθ ↦ ?_)
        rw [interior_Icc] at hθ; dsimp [f'']; rw [hQm1, mul_neg_one, neg_mul]
        exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _)
          (by linarith [le_of_abs_le (h_inner2 θ (ha_ge_θ₀.trans hθ.1.le)),
            ht_le_f'' θ (lt_of_lt_of_le (zero_lt_one.trans_le ha_ge_one) hθ.1.le)])
    have hf'_ge : ∀ θ ∈ Set.Icc a b, lam ≤ |f' θ| := fun θ hθ ↦ by
      have h1 := h_inner1 θ (ha_ge_θ₀.trans hθ.1)
      have hθ_pos : 0 < θ := lt_of_lt_of_le (zero_lt_one.trans_le ha_ge_one) hθ.1
      have ht_le : t₀ / (2 * μ) * θ ^ (1 / μ - 1) ≤ t / (2 * μ) * θ ^ (1 / μ - 1) := by gcongr
      have h_tri : (t / (2 * μ)) * θ ^ (1 / μ - 1) ≤ |f' θ| := by
        have h2 : t / μ * θ ^ (1 / μ - 1) = 2 * (t / (2 * μ) * θ ^ (1 / μ - 1)) := by ring
        rcases hQ_eta_cases with hQ1 | hQm1
        · refine le_trans ?_ (le_abs_self _)
          dsimp [f']; rw [hQ1, mul_one]; nlinarith [neg_le_of_abs_le h1, h2]
        · refine le_trans (le_neg.mpr ?_) (neg_le_abs _)
          dsimp [f']; rw [hQm1, mul_neg_one]; nlinarith [le_of_abs_le h1, h2]
      exact (hθ_lam θ (ha_ge_lam.trans hθ.1)).trans (ht_le.trans h_tri)
    have hvdc := norm_integral_cexp_neg_I_mul_le_of_monotoneOn_deriv_one hab hlam_pos hf_deriv
      hf'_cont hf'_mono hf'_ge
    rw [show (∫ r in τ₁..τ₂, (r ^ (μ - 1)) •
          Complex.exp (-Complex.I * (t : ℂ) * (Q (E.rpowEnd r η.1) : ℂ) -
            Complex.I * (⟪x, E.rpowEnd r η.1⟫_ℝ : ℂ))) =
        ((μ⁻¹ : ℝ) : ℂ) * ∫ θ in a..b, Complex.exp (-Complex.I * (f θ : ℂ)) by
          rw [hcov, ← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ hμ_pos.ne',
            Complex.ofReal_one, one_mul],
      norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_pos.mpr hμ_pos).le]
    exact mul_le_mul_of_nonneg_left hvdc (inv_pos.mpr hμ_pos).le
  have htotal :
      ‖∫ η : unitalLevelSet P, (∫ r in τ₁..τ₂, (r ^ (μ - 1)) •
          Complex.exp (-Complex.I * (t : ℂ) * (Q (E.rpowEnd r η.1) : ℂ) -
            Complex.I * (⟪x, E.rpowEnd r η.1⟫_ℝ : ℂ))) ∂σ‖ ≤ (μ⁻¹ * (2 / lam)) * σ_real :=
    norm_integral_le_of_norm_le_const (Eventually.of_forall hη_bound)
  refine lt_of_le_of_lt htotal (lt_of_le_of_lt ?_ (half_lt_self hε))
  rcases eq_or_lt_of_le hσ_nonneg with h0 | hpos
  · rw [← h0, mul_zero]; positivity
  · have h1 : 4 * σ_real / (μ * ε) ≤ lam := by dsimp [lam]; linarith
    calc μ⁻¹ * (2 / lam) * σ_real
        ≤ μ⁻¹ * (2 / (4 * σ_real / (μ * ε))) * σ_real := by gcongr
      _ = ε / 2 := by field_simp [show μ ≠ 0 from hμ_pos.ne', hpos.ne', hε.ne']; norm_num

/-- Uniform renormalized integrability of the imaginary homogeneous kernel on `[t₀, ∞) × K`
for any `t₀ > 0` and compact `K ⊆ V` when `μ_{|Q|} < 1`. -/
theorem renormIntegrableUniformlyOn_imagHom {Q : V → ℝ} (hQ : Continuous Q)
    (habs : IsPositiveHomogeneous (fun ξ ↦ |Q ξ|)) (hμ : homogeneousOrder (fun ξ ↦ |Q ξ|) < 1)
    {t₀ : ℝ} (ht₀ : 0 < t₀) {K : Set V} (hK : IsCompact K) :
    RenormIntegrableUniformlyOn volume (absSublevelFamily hQ) (Set.Ici t₀ ×ˢ K)
      (fun p : ℝ × V ↦ fun ξ : V ↦
        Complex.exp (-Complex.I * (p.1 : ℂ) * (Q ξ : ℂ) - Complex.I * (⟪p.2, ξ⟫_ℝ : ℂ))) := by
  refine (renormIntegrableUniformlyOn_iff_cauchy_of_integrableOn fun p _ τ _ ↦ ?_).mpr ?_
  · rw [absSublevelFamily_sets]
    exact habs.integrableOn_sublevelSet_of_continuousOn volume
      (continuous_imagHomKernel hQ p.1 p.2).continuousOn
  · intro ε hε
    obtain ⟨τ₀, hτ₀, hbound⟩ := norm_setIntegral_sublevelSet_sdiff_imagHom_le hQ habs hμ ht₀ hK hε
    refine ⟨τ₀, hτ₀, fun p hp τ₁ τ₂ h₁ h₁₂ ↦ ?_⟩
    simpa only [absSublevelFamily_sets] using hbound p.1 hp.1 p.2 hp.2 τ₁ τ₂ h₁ h₁₂

/-- Pointwise renormalized integrability of the imaginary homogeneous kernel for `t > 0`, `x : V`
when `μ_{|Q|} < 1`. -/
theorem renormIntegrableOn_imagHom {Q : V → ℝ} (hQ : Continuous Q)
    (habs : IsPositiveHomogeneous (fun ξ ↦ |Q ξ|)) (hμ : homogeneousOrder (fun ξ ↦ |Q ξ|) < 1)
    {t : ℝ} (ht : 0 < t) (x : V) :
    RenormIntegrableOn volume (absSublevelFamily hQ)
      (fun ξ : V ↦ Complex.exp (-Complex.I * (t : ℂ) * (Q ξ : ℂ) - Complex.I * (⟪x, ξ⟫_ℝ : ℂ))) :=
  (renormIntegrableUniformlyOn_imagHom hQ habs hμ ht isCompact_singleton).renormIntegrableOn
    (y := (t, x)) ⟨le_rfl, Set.mem_singleton x⟩

/-- Joint continuity of `(t, x) ↦ imagHomAttractor Q t x` on `(0, ∞) × V` when `μ_{|Q|} < 1`. -/
theorem continuousOn_imagHomAttractor {Q : V → ℝ} (hQ : Continuous Q)
    (habs : IsPositiveHomogeneous (fun ξ ↦ |Q ξ|)) (hμ : homogeneousOrder (fun ξ ↦ |Q ξ|) < 1) :
    ContinuousOn (Function.uncurry (imagHomAttractor Q)) (Set.Ioi (0 : ℝ) ×ˢ Set.univ) := by
  have hfun : Function.uncurry (imagHomAttractor Q) = fun p : ℝ × V ↦
      ((2 * Real.pi) ^ Module.finrank ℝ V : ℂ)⁻¹ * renormIntegral volume (absSublevelFamily hQ)
        (fun ξ : V ↦ Complex.exp (-Complex.I * (p.1 : ℂ) * (Q ξ : ℂ) -
          Complex.I * (⟪p.2, ξ⟫_ℝ : ℂ))) := by
    ext p; exact imagHomAttractor_eq_renormIntegral hQ p.1 p.2
  rw [hfun]
  refine continuousOn_const.mul
    (continuousOn_renormIntegral_of_compact_subset (isOpen_Ioi.prod isOpen_univ) ?_ ?_)
  · intro K hK hKU
    rcases K.eq_empty_or_nonempty with rfl | hKne
    · exact (renormIntegrableUniformlyOn_imagHom hQ habs hμ one_pos isCompact_empty).mono
        (Set.empty_subset _)
    · obtain ⟨p₀, hp₀, hp₀_min⟩ := hK.exists_isMinOn hKne continuous_fst.continuousOn
      exact (renormIntegrableUniformlyOn_imagHom hQ habs hμ (hKU hp₀).1
        (hK.image continuous_snd)).mono
        (show K ⊆ Set.Ici p₀.1 ×ˢ (Prod.snd '' K) from fun p hp ↦ ⟨hp₀_min hp, p, hp, rfl⟩)
  · intro τ _
    rw [absSublevelFamily_sets]
    have : Fact (volume (sublevelSet (fun ξ ↦ |Q ξ|) τ) < ⊤) :=
      ⟨habs.volume_sublevelSet_lt_top τ⟩
    refine (continuous_of_dominated (bound := fun _ ↦ (1 : ℝ))
      (fun (p : ℝ × V) ↦ (continuous_imagHomKernel hQ p.1 p.2).aestronglyMeasurable)
      (fun (p : ℝ × V) ↦ Eventually.of_forall fun ξ ↦
        le_of_eq (norm_cexp_neg_I_mul_sub p.1 (Q ξ) p.2 ξ))
      (integrable_const _) (Eventually.of_forall fun _ ↦
        Complex.continuous_exp.comp (((continuous_const.mul (Complex.continuous_ofReal.comp
          continuous_fst)).mul continuous_const).sub (continuous_const.mul
            (Complex.continuous_ofReal.comp (continuous_snd.inner
              continuous_const)))))).continuousOn

/-- Homogeneous scaling identity for `imagHomAttractor`: for `E ∈ exponentSet Q`,
`imagHomAttractor Q t x = t ^ (-μ_{|Q|}) * imagHomAttractor Q 1 (E.adjoint.rpowEnd t⁻¹ x)`. -/
theorem imagHomAttractor_scaling {Q : V → ℝ} (hQ : Continuous Q)
    (habs : IsPositiveHomogeneous (fun ξ ↦ |Q ξ|)) (hμ : homogeneousOrder (fun ξ ↦ |Q ξ|) < 1)
    {E : V →L[ℝ] V} (hE : E ∈ exponentSet Q) {t : ℝ} (ht : 0 < t) (x : V) :
    imagHomAttractor Q t x =
      ((t ^ (-homogeneousOrder (fun ξ ↦ |Q ξ|)) : ℝ) : ℂ) *
        imagHomAttractor Q 1 (E.adjoint.rpowEnd t⁻¹ x) := by
  let P : V → ℝ := fun ξ ↦ |Q ξ|
  let μ : ℝ := homogeneousOrder P
  have hE_abs : E ∈ exponentSet P := (exponentSet_abs hQ habs) ▸ hE
  let g_t : V → ℂ := fun ξ ↦
    Complex.exp (-Complex.I * (t : ℂ) * (Q ξ : ℂ) - Complex.I * (⟪x, ξ⟫_ℝ : ℂ))
  let g_1 : V → ℂ := fun ζ ↦
    Complex.exp (-Complex.I * ((1 : ℝ) : ℂ) * (Q ζ : ℂ) -
      Complex.I * (⟪E.adjoint.rpowEnd t⁻¹ x, ζ⟫_ℝ : ℂ))
  have hcov (τ : ℝ) :
      ∫ ξ in (absSublevelFamily hQ).sets τ, g_t ξ =
        ((t ^ (-μ) : ℝ) : ℂ) * ∫ ζ in (absSublevelFamily hQ).sets (t * τ), g_1 ζ := by
    rw [absSublevelFamily_sets, absSublevelFamily_sets]
    have h := setIntegral_sublevelSet_comp_rpowEnd (volume : Measure V) hE_abs ht τ g_1
    have hcongr : ∀ ξ : V, g_1 (E.rpowEnd t ξ) = g_t ξ := fun ξ ↦ by
      dsimp only [g_1, g_t]
      rw [hE.apply ht ξ, smul_eq_mul, ← rpowEnd_adjoint, ContinuousLinearMap.adjoint_inner_left,
        rpowEnd_inv_apply]; congr 2; push_cast; ring
    simp_rw [hcongr] at h
    rw [h, ← habs.homogeneousOrder_eq_trace hE_abs, Complex.real_smul, ← mul_assoc,
      ← Complex.ofReal_mul, ← Real.rpow_add ht, neg_add_cancel, Real.rpow_zero,
      Complex.ofReal_one, one_mul]
  have hlim_t :=
    tendsto_integral_of_renormIntegrableOn (renormIntegrableOn_imagHom hQ habs hμ ht x)
  have hlim_1 : Tendsto (fun u : ℝ ↦ ∫ ζ in (absSublevelFamily hQ).sets u, g_1 ζ)
      atTop (𝓝 (renormIntegral volume (absSublevelFamily hQ) g_1)) := by
    simpa [g_1] using tendsto_integral_of_renormIntegrableOn
      (renormIntegrableOn_imagHom hQ habs hμ one_pos (E.adjoint.rpowEnd t⁻¹ x))
  have hren_eq := tendsto_nhds_unique hlim_t
    (((tendsto_const_nhds (x := ((t ^ (-μ) : ℝ) : ℂ))).mul
      (hlim_1.comp (tendsto_id.const_mul_atTop ht))).congr fun τ ↦ (hcov τ).symm)
  rw [imagHomAttractor_eq_renormIntegral hQ, imagHomAttractor_eq_renormIntegral hQ]
  rw [show ((2 * Real.pi) ^ Module.finrank ℝ V : ℂ)⁻¹ *
      renormIntegral volume (absSublevelFamily hQ) g_t =
    ((t ^ (-μ) : ℝ) : ℂ) * (((2 * Real.pi) ^ Module.finrank ℝ V : ℂ)⁻¹ *
      renormIntegral volume (absSublevelFamily hQ) g_1) by rw [hren_eq]; ring]

private lemma imagHomAttractor_one_zero_split {Q : V → ℝ} (hQ : Continuous Q)
    (habs : IsPositiveHomogeneous (fun ξ ↦ |Q ξ|)) (hμ : homogeneousOrder (fun ξ ↦ |Q ξ|) < 1) :
    let P : V → ℝ := fun ξ ↦ |Q ξ|
    let μ : ℝ := homogeneousOrder P
    let σ : Measure (unitalLevelSet P) := surfaceMeasure volume P
    let Spos : Set (unitalLevelSet P) := {η | Q η.1 = 1}
    let Sneg : Set (unitalLevelSet P) := {η | Q η.1 = -1}
    imagHomAttractor Q 1 0 =
      ((2 * Real.pi) ^ Module.finrank ℝ V : ℂ)⁻¹ * (Real.Gamma μ : ℂ) *
        ((σ.real Spos : ℂ) * Complex.exp (-Complex.I * ((μ * Real.pi / 2 : ℝ) : ℂ)) +
         (σ.real Sneg : ℂ) * Complex.exp (Complex.I * ((μ * Real.pi / 2 : ℝ) : ℂ))) := by
  intro P μ σ Spos Sneg
  have hμ_pos := habs.homogeneousOrder_pos
  obtain ⟨E, hE_abs⟩ := habs.nonempty_exponentSet
  have hE : E ∈ exponentSet Q := (exponentSet_abs hQ habs).symm ▸ hE_abs
  have hS_meas (c : ℝ) : MeasurableSet {η : unitalLevelSet P | Q η.1 = c} :=
    (isClosed_singleton.preimage (hQ.comp continuous_subtype_val)).measurableSet
  let Ipos : ℝ → ℂ :=
    fun τ ↦ ∫ r in (0 : ℝ)..τ, ((r ^ (μ - 1) : ℝ) : ℂ) * Complex.exp (-Complex.I * r)
  let Ineg : ℝ → ℂ :=
    fun τ ↦ ∫ r in (0 : ℝ)..τ, ((r ^ (μ - 1) : ℝ) : ℂ) * Complex.exp (Complex.I * r)
  have hcutoff (τ : ℝ) (hτ : 0 < τ) :
      ∫ ξ in (absSublevelFamily hQ).sets τ,
        Complex.exp (-Complex.I * ((1 : ℝ) : ℂ) * (Q ξ : ℂ) - Complex.I * (⟪(0 : V), ξ⟫_ℝ : ℂ)) =
      (σ.real Spos : ℂ) * Ipos τ + (σ.real Sneg : ℂ) * Ineg τ := by
    rw [absSublevelFamily_sets, habs.setIntegral_sublevelSet_eq_of_continuousOn hE_abs volume hτ
      (continuous_imagHomKernel hQ 1 0).continuousOn]
    have hcongr_η (η : unitalLevelSet P) :
        (∫ r in (0 : ℝ)..τ, (r ^ (μ - 1)) •
          Complex.exp (-Complex.I * ((1 : ℝ) : ℂ) * (Q (E.rpowEnd r η.1) : ℂ) -
            Complex.I * (⟪(0 : V), E.rpowEnd r η.1⟫_ℝ : ℂ))) =
          Spos.indicator (fun _ ↦ Ipos τ) η + Sneg.indicator (fun _ ↦ Ineg τ) η := by
      rcases abs_eq zero_le_one |>.mp η.2 with h1 | hm1
      · rw [Set.indicator_of_mem h1,
          Set.indicator_of_notMem (fun h ↦ by dsimp [Sneg] at h; linarith), add_zero,
          intervalIntegral.integral_of_le hτ.le]
        dsimp only [Ipos]; rw [intervalIntegral.integral_of_le hτ.le]
        refine setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ ?_
        rw [hE.apply hr.1 η.1, smul_eq_mul, h1, mul_one, inner_zero_left, Complex.ofReal_zero,
          mul_zero, sub_zero, Complex.ofReal_one, mul_one, Complex.real_smul]
      · rw [Set.indicator_of_notMem (fun h ↦ by dsimp [Spos] at h; linarith),
          Set.indicator_of_mem hm1, zero_add, intervalIntegral.integral_of_le hτ.le]
        dsimp only [Ineg]; rw [intervalIntegral.integral_of_le hτ.le]
        refine setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ ?_
        rw [hE.apply hr.1 η.1, smul_eq_mul, hm1, mul_neg_one, inner_zero_left,
          Complex.ofReal_zero, mul_zero, sub_zero, Complex.ofReal_one, mul_one,
          Complex.real_smul, Complex.ofReal_neg]
        congr 2; ring
    rw [integral_congr_ae (Eventually.of_forall hcongr_η),
      integral_add ((integrable_const _).indicator (hS_meas 1))
        ((integrable_const _).indicator (hS_meas (-1))),
      integral_indicator (hS_meas 1), integral_indicator (hS_meas (-1)),
      setIntegral_const, setIntegral_const, Complex.real_smul, Complex.real_smul]
  have hren := tendsto_nhds_unique
    ((tendsto_integral_of_renormIntegrableOn
        (renormIntegrableOn_imagHom hQ habs hμ one_pos 0)).congr'
      (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with τ hτ; exact hcutoff τ hτ))
    (((tendsto_const_nhds (x := (σ.real Spos : ℂ))).mul
        (tendsto_integral_rpow_sub_one_mul_cexp_neg_I hμ_pos hμ)).add
      ((tendsto_const_nhds (x := (σ.real Sneg : ℂ))).mul
        (tendsto_integral_rpow_sub_one_mul_cexp_I hμ_pos hμ)))
  rw [imagHomAttractor_eq_renormIntegral hQ, hren]; ring

/-- Real part of `imagHomAttractor Q t 0` for `0 < μ_{|Q|} < 1`:
`Re(H_{iQ}^t(0)) = t^{-μ} (2π)⁻ᵈ m(B_{|Q|}(1)) Γ(1 + μ) cos(μ π / 2)`. -/
theorem re_imagHomAttractor_zero {Q : V → ℝ} (hQ : Continuous Q)
    (habs : IsPositiveHomogeneous (fun ξ ↦ |Q ξ|)) (hμ : homogeneousOrder (fun ξ ↦ |Q ξ|) < 1)
    {t : ℝ} (ht : 0 < t) :
    (imagHomAttractor Q t 0).re =
      t ^ (-homogeneousOrder (fun ξ ↦ |Q ξ|)) / (2 * Real.pi) ^ Module.finrank ℝ V *
        volume.real (sublevelSet (fun ξ ↦ |Q ξ|) 1) *
        Real.Gamma (1 + homogeneousOrder (fun ξ ↦ |Q ξ|)) *
        Real.cos (homogeneousOrder (fun ξ ↦ |Q ξ|) * Real.pi / 2) := by
  let P : V → ℝ := fun ξ ↦ |Q ξ|
  let μ : ℝ := homogeneousOrder P
  have hμ_pos := habs.homogeneousOrder_pos
  obtain ⟨E, hE_abs⟩ := habs.nonempty_exponentSet
  have hscale :=
    imagHomAttractor_scaling hQ habs hμ ((exponentSet_abs hQ habs).symm ▸ hE_abs) ht 0
  rw [map_zero] at hscale
  let Spos : Set (unitalLevelSet P) := {η | Q η.1 = 1}
  let Sneg : Set (unitalLevelSet P) := {η | Q η.1 = -1}
  have hσ_sum : (surfaceMeasure volume P).real Spos + (surfaceMeasure volume P).real Sneg =
      (surfaceMeasure volume P).real Set.univ := by
    have hd : Disjoint Spos Sneg :=
      Set.disjoint_left.mpr fun η (h1 : Q η.1 = 1) (hm1 : Q η.1 = -1) ↦ by linarith
    have hm : MeasurableSet Sneg :=
      (isClosed_singleton.preimage (hQ.comp continuous_subtype_val)).measurableSet
    rw [← measureReal_union hd hm (measure_ne_top _ _) (measure_ne_top _ _),
      show Spos ∪ Sneg = Set.univ from Set.eq_univ_of_forall fun η ↦ abs_eq zero_le_one |>.mp η.2]
  have hre_one : (imagHomAttractor Q 1 0).re =
      ((2 * Real.pi) ^ Module.finrank ℝ V)⁻¹ * Real.Gamma μ *
        (surfaceMeasure volume P).real Set.univ * Real.cos (μ * Real.pi / 2) := by
    have hc1 : (Complex.exp (-Complex.I * ((μ * Real.pi / 2 : ℝ) : ℂ))).re =
        Real.cos (μ * Real.pi / 2) := by
      rw [show -Complex.I * ((μ * Real.pi / 2 : ℝ) : ℂ) =
          ((-(μ * Real.pi / 2) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_ofReal_mul_I_re, Real.cos_neg]
    have hc2 : (Complex.exp (Complex.I * ((μ * Real.pi / 2 : ℝ) : ℂ))).re =
        Real.cos (μ * Real.pi / 2) := by
      rw [mul_comm Complex.I _, Complex.exp_ofReal_mul_I_re]
    rw [imagHomAttractor_one_zero_split hQ habs hμ,
      show (((2 * Real.pi) ^ Module.finrank ℝ V : ℂ)⁻¹ * (Real.Gamma μ : ℂ)) =
        ((((2 * Real.pi) ^ Module.finrank ℝ V)⁻¹ * Real.Gamma μ : ℝ) : ℂ) by push_cast; rfl,
      Complex.re_ofReal_mul, Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul,
      hc1, hc2, ← add_mul, hσ_sum]; ring
  rw [hscale, Complex.re_ofReal_mul, hre_one, surfaceMeasure_real_univ volume habs,
    div_eq_mul_inv, show 1 + μ = μ + 1 by ring, Real.Gamma_add_one hμ_pos.ne']; ring

/-- Strict positivity of `(imagHomAttractor Q t 0).re` for `t > 0` when `0 < μ_{|Q|} < 1`. -/
theorem re_imagHomAttractor_zero_pos {Q : V → ℝ} (hQ : Continuous Q)
    (habs : IsPositiveHomogeneous (fun ξ ↦ |Q ξ|)) (hμ : homogeneousOrder (fun ξ ↦ |Q ξ|) < 1)
    {t : ℝ} (ht : 0 < t) : 0 < (imagHomAttractor Q t 0).re := by
  rw [re_imagHomAttractor_zero hQ habs hμ ht]
  have hμ_pos := habs.homogeneousOrder_pos
  have hvol := habs.volume_real_sublevelSet_pos one_pos
  have _hΓ := Real.Gamma_pos_of_pos (by linarith : 0 < 1 + homogeneousOrder (fun ξ ↦ |Q ξ|))
  have hcos := Real.cos_pos_of_mem_Ioo ⟨by nlinarith [Real.pi_pos],
    by nlinarith [Real.pi_pos]⟩ (x := homogeneousOrder (fun ξ ↦ |Q ξ|) * Real.pi / 2)
  positivity

/-- Nonvanishing of `imagHomAttractor Q t 0` for `t > 0` when `0 < μ_{|Q|} < 1`. -/
theorem imagHomAttractor_zero_ne_zero {Q : V → ℝ} (hQ : Continuous Q)
    (habs : IsPositiveHomogeneous (fun ξ ↦ |Q ξ|)) (hμ : homogeneousOrder (fun ξ ↦ |Q ξ|) < 1)
    {t : ℝ} (ht : 0 < t) : imagHomAttractor Q t 0 ≠ 0 := fun h0 ↦ by
  have hpos := re_imagHomAttractor_zero_pos hQ habs hμ ht
  rw [h0, Complex.zero_re] at hpos; exact lt_irrefl 0 hpos

/-- Closed-form evaluation of `imagHomAttractor Q t 0` when `Q` has constant sign `s ∈ {-1, 1}` on
`V \ {0}`:
`H_{iQ}^t(0) = t^{-μ} (2π)⁻ᵈ m(B_{|Q|}(1)) Γ(1 + μ) exp(-i s μ π / 2)`. -/
theorem imagHomAttractor_zero_of_const_sign {Q : V → ℝ} (hQ : Continuous Q)
    (habs : IsPositiveHomogeneous (fun ξ ↦ |Q ξ|)) (hμ : homogeneousOrder (fun ξ ↦ |Q ξ|) < 1)
    {s : ℝ} (hs : s ∈ ({-1, 1} : Set ℝ)) (hsign : ∀ ξ : V, ξ ≠ 0 → Real.sign (Q ξ) = s)
    {t : ℝ} (ht : 0 < t) :
    imagHomAttractor Q t 0 =
      ((t ^ (-homogeneousOrder (fun ξ ↦ |Q ξ|)) / (2 * Real.pi) ^ Module.finrank ℝ V *
        volume.real (sublevelSet (fun ξ ↦ |Q ξ|) 1) *
        Real.Gamma (1 + homogeneousOrder (fun ξ ↦ |Q ξ|)) : ℝ) : ℂ) *
        Complex.exp (-Complex.I *
          ((s * homogeneousOrder (fun ξ ↦ |Q ξ|) * Real.pi / 2 : ℝ) : ℂ)) := by
  let P : V → ℝ := fun ξ ↦ |Q ξ|
  let μ : ℝ := homogeneousOrder P
  have hμ_pos := habs.homogeneousOrder_pos
  obtain ⟨E, hE_abs⟩ := habs.nonempty_exponentSet
  have hscale :=
    imagHomAttractor_scaling hQ habs hμ ((exponentSet_abs hQ habs).symm ▸ hE_abs) ht 0
  rw [map_zero] at hscale
  let σ : Measure (unitalLevelSet P) := surfaceMeasure volume P
  let Spos : Set (unitalLevelSet P) := {η | Q η.1 = 1}
  let Sneg : Set (unitalLevelSet P) := {η | Q η.1 = -1}
  have hQ_eta (η : unitalLevelSet P) : Q η.1 = s := by
    have hsg := hsign η.1 fun h0 ↦ by
      have hP0 : |Q η.1| = 0 := by rw [h0]; exact habs.map_zero
      linarith [show |Q η.1| = 1 from η.2]
    rcases abs_eq zero_le_one |>.mp η.2 with h1 | hm1
    · rw [h1, Real.sign_one] at hsg; rw [h1, hsg]
    · rw [hm1, Real.sign_of_neg (by norm_num)] at hsg; rw [hm1, hsg]
  have hterm :
      (σ.real Spos : ℂ) * Complex.exp (-Complex.I * ((μ * Real.pi / 2 : ℝ) : ℂ)) +
        (σ.real Sneg : ℂ) * Complex.exp (Complex.I * ((μ * Real.pi / 2 : ℝ) : ℂ)) =
      (σ.real Set.univ : ℂ) * Complex.exp (-Complex.I * ((s * μ * Real.pi / 2 : ℝ) : ℂ)) := by
    rcases hs with rfl | rfl
    · rw [show Spos = ∅ from Set.eq_empty_of_forall_notMem fun η (h : Q η.1 = 1) ↦
          by linarith [hQ_eta η],
        show Sneg = Set.univ from Set.eq_univ_of_forall fun η ↦ hQ_eta η,
        measureReal_empty, Complex.ofReal_zero, zero_mul, zero_add]
      congr 2; push_cast; ring
    · rw [show Spos = Set.univ from Set.eq_univ_of_forall fun η ↦ hQ_eta η,
        show Sneg = ∅ from Set.eq_empty_of_forall_notMem fun η (h : Q η.1 = -1) ↦
          by linarith [hQ_eta η],
        measureReal_empty, Complex.ofReal_zero, zero_mul, add_zero]
      congr 2; push_cast; ring
  rw [hscale, imagHomAttractor_one_zero_split hQ habs hμ, hterm,
    surfaceMeasure_real_univ volume habs]
  rw [add_comm 1 (homogeneousOrder fun ξ ↦ |Q ξ|), Real.Gamma_add_one hμ_pos.ne']
  dsimp only [μ, P]; push_cast; ring

end ImagHomTheorems

section Sharpness

private lemma mem_exponentSet_mul_normSq_finTwo (q : ℝ) :
    ((2 : ℝ)⁻¹ • (1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))) ∈
      exponentSet (fun ξ : EuclideanSpace ℝ (Fin 2) ↦ q * ‖ξ‖ ^ 2) := by
  have h0 : ((2 : ℝ)⁻¹ • (1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))) ∈
      exponentSet (fun ξ : EuclideanSpace ℝ (Fin 2) ↦ ‖ξ‖ ^ 2) := by
    simpa [Real.rpow_two] using
      smul_one_mem_exponentSet_norm_rpow (V := EuclideanSpace ℝ (Fin 2)) (ν := 2) zero_lt_two
  exact (mem_exponentSet_iff _ _).mpr ((mem_exponentSet_iff _ _).mp h0).smul

private lemma isPositiveHomogeneous_mul_normSq_finTwo {q : ℝ} (hq : 0 < q) :
    IsPositiveHomogeneous (fun ξ : EuclideanSpace ℝ (Fin 2) ↦ q * ‖ξ‖ ^ 2) := by
  have hcont : Continuous (fun ξ : EuclideanSpace ℝ (Fin 2) ↦ q * ‖ξ‖ ^ 2) :=
    continuous_const.mul (continuous_norm.pow 2)
  have hpd : IsPositiveDefinite (fun ξ : EuclideanSpace ℝ (Fin 2) ↦ q * ‖ξ‖ ^ 2) :=
    ⟨fun ξ ↦ mul_nonneg hq.le (sq_nonneg _), fun ξ hξ ↦
      norm_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hξ).resolve_left hq.ne'))⟩
  let E : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) := (2 : ℝ)⁻¹ • 1
  have hE := mem_exponentSet_mul_normSq_finTwo q
  exact ⟨hcont, hpd, ⟨E, hE⟩, ((isPositiveHomogeneous_tfae hcont hpd ⟨E, hE⟩).out 4 1).mp
    (⟨E, hE, isContractingGroup_smul_one (by norm_num)⟩ :
      ∃ E ∈ exponentSet _, E.IsContractingGroup)⟩

/-- Homogeneous order of `ξ ↦ q * ‖ξ‖ ^ 2` (`q > 0`) on `EuclideanSpace ℝ (Fin 2)` is `1`. -/
theorem homogeneousOrder_mul_normSq_finTwo {q : ℝ} (hq : 0 < q) :
    homogeneousOrder (fun ξ : EuclideanSpace ℝ (Fin 2) ↦ q * ‖ξ‖ ^ 2) = 1 := by
  rw [(isPositiveHomogeneous_mul_normSq_finTwo hq).homogeneousOrder_eq_trace
    (mem_exponentSet_mul_normSq_finTwo q)]
  change LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 2)) ((2 : ℝ)⁻¹ • LinearMap.id) = 1
  rw [map_smul, LinearMap.trace_id, finrank_euclideanSpace_fin, smul_eq_mul]; norm_num

/-- Explicit oscillatory sublevel integral for `Q ξ = q * ‖ξ‖ ^ 2` on `ℝ²` (`q, t, τ > 0`):
`∫_{|Q| < τ} exp(-i t q ‖ξ‖²) dξ = (π i / (q t)) (exp(-i t τ) - 1)`. -/
theorem setIntegral_sublevelSet_mul_normSq_finTwo {q t τ : ℝ} (hq : 0 < q) (ht : 0 < t)
    (hτ : 0 < τ) :
    ∫ ξ in sublevelSet (fun ξ : EuclideanSpace ℝ (Fin 2) ↦ |q * ‖ξ‖ ^ 2|) τ,
        Complex.exp (-Complex.I * (t : ℂ) * ((q * ‖ξ‖ ^ 2 : ℝ) : ℂ)) =
      (Real.pi * Complex.I / ((q * t : ℝ) : ℂ)) *
        (Complex.exp (-Complex.I * ((t * τ : ℝ) : ℂ)) - 1) := by
  rw [show (fun ξ : EuclideanSpace ℝ (Fin 2) ↦ |q * ‖ξ‖ ^ 2|) = fun ξ ↦ q * ‖ξ‖ ^ 2 from
    funext fun ξ ↦ abs_of_nonneg (mul_nonneg hq.le (sq_nonneg _))]
  have hP := isPositiveHomogeneous_mul_normSq_finTwo hq
  have hE := mem_exponentSet_mul_normSq_finTwo q
  have hμ1 := homogeneousOrder_mul_normSq_finTwo hq
  have hcont : Continuous (fun ξ : EuclideanSpace ℝ (Fin 2) ↦
      Complex.exp (-Complex.I * (t : ℂ) * ((q * ‖ξ‖ ^ 2 : ℝ) : ℂ))) :=
    Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
      (continuous_const.mul (continuous_norm.pow 2))))
  rw [hP.setIntegral_sublevelSet_eq_of_continuousOn hE volume hτ hcont.continuousOn, hμ1]
  have hinner (η : unitalLevelSet (fun ξ : EuclideanSpace ℝ (Fin 2) ↦ q * ‖ξ‖ ^ 2)) :
      (∫ r in (0 : ℝ)..τ, (r ^ ((1 : ℝ) - 1)) • Complex.exp (-Complex.I * (t : ℂ) *
          ((q * ‖((2 : ℝ)⁻¹ • (1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] _)).rpowEnd r η.1‖ ^ 2 : ℝ) :
            ℂ))) =
        (Complex.I / (t : ℂ)) * (Complex.exp (-Complex.I * ((t * τ : ℝ) : ℂ)) - 1) := by
    have hcongr : Set.EqOn
        (fun r : ℝ ↦ (r ^ ((1 : ℝ) - 1)) • Complex.exp (-Complex.I * (t : ℂ) *
          ((q * ‖((2 : ℝ)⁻¹ • (1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] _)).rpowEnd r η.1‖ ^ 2 : ℝ) :
            ℂ)))
        (fun r : ℝ ↦ Complex.exp (-Complex.I * (t : ℂ) * (r : ℂ))) (Set.Ioc 0 τ) := fun r hr ↦ by
      have h_eq : q * ‖((2 : ℝ)⁻¹ • (1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] _)).rpowEnd r η.1‖ ^ 2 =
          r := by
        simpa [(mem_unitalLevelSet_iff _ η.1).mp η.2] using
          apply_rpowEnd_of_mem_exponentSet hE hr.1 η.1
      dsimp only; rw [sub_self, Real.rpow_zero, one_smul, h_eq]
    rw [intervalIntegral.integral_of_le hτ.le, setIntegral_congr_fun measurableSet_Ioc hcongr,
      ← intervalIntegral.integral_of_le hτ.le]
    let G : ℝ → ℂ := fun r ↦ (Complex.I / (t : ℂ)) * Complex.exp (-Complex.I * (t : ℂ) * (r : ℂ))
    have hG_deriv : ∀ r ∈ Set.uIcc (0 : ℝ) τ,
        HasDerivAt G (Complex.exp (-Complex.I * (t : ℂ) * (r : ℂ))) r := fun r _ ↦ by
      refine ((by simpa [Complex.ofRealCLM_apply] using
        (Complex.ofRealCLM.hasDerivAt (x := r)).const_mul (-Complex.I * (t : ℂ)) :
          HasDerivAt (fun s : ℝ ↦ -Complex.I * (t : ℂ) * (s : ℂ)) (-Complex.I * (t : ℂ)) r
        ).cexp.const_mul (Complex.I / (t : ℂ))).congr_deriv ?_
      rw [show Complex.I / (t : ℂ) * (Complex.exp (-Complex.I * (t : ℂ) * (r : ℂ)) *
            (-Complex.I * (t : ℂ))) = Complex.exp (-Complex.I * (t : ℂ) * (r : ℂ)) *
              (-(Complex.I * Complex.I)) * ((t : ℂ) / (t : ℂ)) by ring,
        Complex.I_mul_I, neg_neg, div_self (Complex.ofReal_ne_zero.mpr ht.ne'), mul_one, mul_one]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hG_deriv ((Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal)).intervalIntegrable 0 τ)]
    dsimp only [G]; rw [Complex.ofReal_zero, mul_zero, Complex.exp_zero, Complex.ofReal_mul,
      mul_assoc (-Complex.I) (t : ℂ) (τ : ℂ)]; ring
  rw [integral_congr_ae (Eventually.of_forall hinner), integral_const,
    surfaceMeasure_real_univ volume hP, hμ1, one_mul, Complex.real_smul]
  have hsub1 : sublevelSet (fun ξ : EuclideanSpace ℝ (Fin 2) ↦ q * ‖ξ‖ ^ 2) 1 =
      Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (√q⁻¹) := by
    ext ξ; simp only [mem_sublevelSet_iff, Metric.mem_ball, dist_zero_right]
    refine ⟨fun h ↦ (Real.sqrt_sq (norm_nonneg ξ)) ▸ Real.sqrt_lt_sqrt (sq_nonneg _)
        (by nlinarith [mul_inv_cancel₀ hq.ne']), fun h ↦ ?_⟩
    have hsq := sq_lt_sq' (by linarith [norm_nonneg ξ, Real.sqrt_nonneg q⁻¹]) h
    rw [Real.sq_sqrt (inv_pos.mpr hq).le] at hsq
    exact (mul_lt_mul_of_pos_left hsq hq).trans_eq (mul_inv_cancel₀ hq.ne')
  rw [show volume.real (sublevelSet (fun ξ : EuclideanSpace ℝ (Fin 2) ↦ q * ‖ξ‖ ^ 2) 1) =
      Real.pi / q by
    rw [hsub1, Measure.real, EuclideanSpace.volume_ball_fin_two, ENNReal.toReal_mul,
      ENNReal.toReal_pow, ENNReal.toReal_ofReal (Real.sqrt_nonneg _),
      ENNReal.toReal_ofReal Real.pi_pos.le, Real.sq_sqrt (inv_pos.mpr hq).le, inv_mul_eq_div]]
  push_cast; field_simp [Complex.ofReal_ne_zero.mpr hq.ne', Complex.ofReal_ne_zero.mpr ht.ne']

/-- **Sharpness at `μ = 1`**: for `Q ξ = q * ‖ξ‖ ^ 2` (`q > 0`) on `EuclideanSpace ℝ (Fin 2)` and
`t > 0`, `exp (-i t q ‖ξ‖²)` is NOT renormalized integrable along `absSublevelFamily`. -/
theorem not_renormIntegrableOn_mul_normSq_finTwo {q t : ℝ} (hq : 0 < q) (ht : 0 < t)
    (hQ : Continuous (fun ξ : EuclideanSpace ℝ (Fin 2) ↦ q * ‖ξ‖ ^ 2)) :
    ¬ RenormIntegrableOn volume (absSublevelFamily hQ)
      (fun ξ : EuclideanSpace ℝ (Fin 2) ↦
        Complex.exp (-Complex.I * (t : ℂ) * ((q * ‖ξ‖ ^ 2 : ℝ) : ℂ))) := by
  intro hren; obtain ⟨L, hL⟩ := hren.exists_tendsto
  let a : ℕ → ℝ := fun n ↦ (2 * Real.pi * ((n : ℝ) + 1)) / t
  let b : ℕ → ℝ := fun n ↦ (2 * Real.pi * ((n : ℝ) + 1) + Real.pi) / t
  have ha_top : Tendsto a atTop atTop := Tendsto.atTop_div_const ht
    ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_mul_atTop Real.two_pi_pos)
  have hb_top : Tendsto b atTop atTop := Tendsto.atTop_div_const ht
    (((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_mul_atTop
      Real.two_pi_pos).atTop_add tendsto_const_nhds)
  have h2pi (n : ℕ) :
      Complex.exp (-Complex.I * ((((n + 1 : ℕ) : ℝ) * (2 * Real.pi) : ℝ) : ℂ)) = 1 := by
    rw [show -Complex.I * ((((n + 1 : ℕ) : ℝ) * (2 * Real.pi) : ℝ) : ℂ) =
        -(((n + 1 : ℕ) : ℂ) * (2 * Real.pi * Complex.I)) by push_cast; ring,
      Complex.exp_neg, Complex.exp_nat_mul_two_pi_mul_I, inv_one]
  have ha_val (n : ℕ) :
      ∫ ξ in (absSublevelFamily hQ).sets (a n),
        Complex.exp (-Complex.I * (t : ℂ) * ((q * ‖ξ‖ ^ 2 : ℝ) : ℂ)) = 0 := by
    rw [absSublevelFamily_sets, setIntegral_sublevelSet_mul_normSq_finTwo hq ht
      (by dsimp [a]; positivity), show t * a n = (((n + 1 : ℕ) : ℝ) * (2 * Real.pi)) by
        dsimp [a]; field_simp [ht.ne']; push_cast; ring, h2pi, sub_self, mul_zero]
  have hb_val (n : ℕ) :
      ∫ ξ in (absSublevelFamily hQ).sets (b n),
        Complex.exp (-Complex.I * (t : ℂ) * ((q * ‖ξ‖ ^ 2 : ℝ) : ℂ)) =
      -2 * Real.pi * Complex.I / ((q * t : ℝ) : ℂ) := by
    rw [absSublevelFamily_sets, setIntegral_sublevelSet_mul_normSq_finTwo hq ht
      (by dsimp [b]; positivity),
      show t * b n = (((n + 1 : ℕ) : ℝ) * (2 * Real.pi)) + Real.pi by
        dsimp [b]; field_simp [ht.ne']; push_cast; ring,
      Complex.ofReal_add, mul_add, Complex.exp_add, h2pi, one_mul,
      show -Complex.I * (Real.pi : ℂ) = -(Real.pi * Complex.I) by ring,
      Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]; ring
  have hcontra : (-2 * Real.pi * Complex.I / ((q * t : ℝ) : ℂ)) = 0 :=
    (tendsto_nhds_unique ((hL.comp hb_top).congr hb_val) tendsto_const_nhds).symm.trans
      (tendsto_nhds_unique ((hL.comp ha_top).congr ha_val) tendsto_const_nhds)
  rcases div_eq_zero_iff.mp hcontra with hnum | hden
  · simp [Complex.ofReal_ne_zero.mpr Real.pi_pos.ne', Complex.I_ne_zero] at hnum
  · exact Complex.ofReal_ne_zero.mpr (mul_pos hq ht).ne' hden

end Sharpness

end ImaginaryHomogeneousAttractor

end ContinuousLinearMap
