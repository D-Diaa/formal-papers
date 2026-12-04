/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Convolution
public import Mathlib.Analysis.Convex.Body
public import PaperLib.Analysis.Fourier.MultivariatePoissonSummation

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Mollified Poisson Summation and Oscillatory Gamma–Laplace Saddle Bounds

Spatial radial mollification and multivariate Poisson summation on `EuclideanSpace ℝ (Fin d)` for
arbitrary finite dimension `d : ℕ`, together with parameter-free Gamma–Laplace saddle-point and
nonstationary-phase bounds for the oscillatory Gamma integral with phase `exp (i β √u)`.

## Main results

* `exists_smooth_radial_unit_mollifier`, `fourier_mollifier_zero`, `norm_fourier_mollifier_le_one`,
  `norm_fourier_mollifier_sub_one_le`, `exists_fourier_mollifier_rapid_decay`,
  `fourier_scaled_mollifier`: smooth compactly supported radial unit mollifier on `ℝ^d` and its
  Fourier bounds, Lipschitz estimate at `0`, Schwartz rapid decay, and dilation scaling.
* `indicator_convolution_sandwich`, `contDiff_indicator_convolution_mollifier`,
  `hasCompactSupport_indicator_convolution_mollifier`, `summable_norm_fourier_mollified_convexBody`,
  `mollified_convexBody_poisson_summation`: inner/outer dilate convolution sandwich, smoothness,
  compact support, dual summability, and multivariate Poisson summation for mollified convex bodies.
* `gamma_stirling_ratio_approx`, `gamma_oscillatory_saddle_approx`,
  `norm_intervalIntegral_mul_cexp_le_of_iteratedDeriv`, `gamma_oscillatory_nonstationary_decay`:
  Stirling–Laplace ratio bound, uniform-in-frequency oscillatory Gamma–Laplace saddle bound for
  `k > 0`, 1D `N`-fold integration-by-parts bound, and nonstationary-phase rapid decay.

## References

* E. Hlawka, *Über Integrale auf konvexen Körpern I*, Monatsh. Math. **54** (1950), 1–36.
* G. B. Folland, *Real Analysis*, 2nd ed., Wiley, 1999.
* C. M. Bender and S. A. Orszag, *Advanced Mathematical Methods for Scientists and Engineers*,
  McGraw-Hill, 1978.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff Convolution FourierTransform InnerProductSpace Pointwise
open scoped RealInnerProductSpace SchwartzMap Topology

namespace PaperLib.NumberTheory.IntegralLattice.LatticePointDiscrepancy

/-! ### 1. Radial Mollifier, Indicator Convolution Sandwich, and Poisson Summation on `ℝ^d` -/

private lemma norm_cexp_I_mul_two (a b : ℝ) :
    ‖Complex.exp (Complex.I * (a : ℂ) * (b : ℂ))‖ = 1 := by
  rw [show Complex.I * (a : ℂ) * (b : ℂ) = ((a * b : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

private lemma norm_cexp_mul_I_sub_one_le (θ : ℝ) :
    ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ ≤ |θ| := by
  let f : ℝ → ℂ := fun t ↦ Complex.exp ((t : ℂ) * Complex.I)
  have hd : ∀ x : ℝ, HasDerivAt f (Complex.exp ((x : ℂ) * Complex.I) * Complex.I) x := fun x ↦
    (((hasDerivAt_id x).ofReal_comp.mul_const Complex.I).congr_deriv (by simp)).cexp
  simpa [f] using convex_univ.norm_image_sub_le_of_norm_deriv_le (f := f) (C := 1)
    (fun x _ ↦ (hd x).differentiableAt)
    (fun x _ ↦ by
      rw [(hd x).deriv, norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_I, mul_one])
    (Set.mem_univ 0) (Set.mem_univ θ)

private lemma smul_convex_add_subset {d : ℕ} {K : ConvexBody (EuclideanSpace ℝ (Fin d))}
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    a • (K : Set (EuclideanSpace ℝ (Fin d))) + b • (K : Set (EuclideanSpace ℝ (Fin d))) ⊆
      (a + b) • (K : Set (EuclideanSpace ℝ (Fin d))) := by
  rintro _ ⟨u, ⟨x, hx, rfl⟩, v, ⟨y, hy, rfl⟩, rfl⟩
  have hab : 0 < a + b := add_pos ha hb
  refine ⟨(a / (a + b)) • x + (b / (a + b)) • y,
    K.convex hx hy (by positivity) (by positivity) (by field_simp [hab.ne']), ?_⟩
  dsimp only; rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hab.ne',
    mul_div_cancel₀ _ hab.ne']

private lemma volume_real_smul_convexBody {d : ℕ} (K : ConvexBody (EuclideanSpace ℝ (Fin d)))
    {ρ : ℝ} (hρ : 0 < ρ) :
    MeasureTheory.volume.real (ρ • (K : Set (EuclideanSpace ℝ (Fin d)))) =
      (MeasureTheory.volume (K : Set (EuclideanSpace ℝ (Fin d)))).toReal * ρ ^ d := by
  have h1 : MeasureTheory.volume.real (ρ • (K : Set (EuclideanSpace ℝ (Fin d)))) =
      ∫ x, (K : Set (EuclideanSpace ℝ (Fin d))).indicator (fun _ ↦ (1 : ℝ)) (ρ⁻¹ • x) := by
    rw [← mul_one (volume.real _), ← smul_eq_mul, ← MeasureTheory.setIntegral_const (μ := volume),
      ← MeasureTheory.integral_indicator (K.isCompact.smul ρ).isClosed.measurableSet]
    congr 1; ext x; by_cases hx : ρ⁻¹ • x ∈ (K : Set (EuclideanSpace ℝ (Fin d)))
    · simp [Set.mem_smul_set_iff_inv_smul_mem₀ hρ.ne', hx]
    · simp [Set.mem_smul_set_iff_inv_smul_mem₀ hρ.ne', hx]
  rw [h1, MeasureTheory.Measure.integral_comp_smul volume _ ρ⁻¹, finrank_euclideanSpace_fin,
    abs_of_pos (inv_pos.mpr (pow_pos (inv_pos.mpr hρ) d)), inv_pow, inv_inv,
    MeasureTheory.integral_indicator K.isClosed.measurableSet, MeasureTheory.setIntegral_const,
    smul_eq_mul, smul_eq_mul, mul_one, MeasureTheory.measureReal_def, mul_comm]

private lemma integral_scaled_mollifier {d : ℕ} {ψ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hInt : ∫ y, ψ y = 1) {δ : ℝ} (hδ : 0 < δ) (x : EuclideanSpace ℝ (Fin d)) :
    ∫ t, δ⁻¹ ^ d * ψ (δ⁻¹ • (x - t)) = 1 := by
  rw [MeasureTheory.integral_sub_left_eq_self
      (fun u : EuclideanSpace ℝ (Fin d) ↦ δ⁻¹ ^ d * ψ (δ⁻¹ • u)) volume x,
    MeasureTheory.integral_const_mul, MeasureTheory.Measure.integral_comp_smul volume ψ δ⁻¹,
    finrank_euclideanSpace_fin, smul_eq_mul, hInt, mul_one,
    abs_of_pos (inv_pos.mpr (pow_pos (inv_pos.mpr hδ) d)), inv_pow, inv_inv,
    inv_mul_cancel₀ (pow_ne_zero d hδ.ne')]

/-- Existence of a smooth, compactly supported, radial, nonnegative unit-mass mollifier on
`EuclideanSpace ℝ (Fin d)` supported in `Metric.closedBall 0 1`. -/
theorem exists_smooth_radial_unit_mollifier (d : ℕ) :
    ∃ ψ : EuclideanSpace ℝ (Fin d) → ℝ,
      ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧ (∀ y, 0 ≤ ψ y) ∧
      (∀ y z, ‖y‖ = ‖z‖ → ψ y = ψ z) ∧
      Function.support ψ ⊆ Metric.closedBall 0 1 ∧ ∫ y, ψ y = 1 := by
  let b0 : ContDiffBump (0 : ℝ) := ⟨1 / 4, 1, by norm_num, by norm_num⟩
  let g : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ b0 (‖y‖ ^ 2)
  have hg_cd : ContDiff ℝ ∞ g := (b0.contDiff (n := ⊤)).comp (contDiff_id.norm_sq ℝ)
  have hg_cball : Function.support g ⊆ Metric.closedBall 0 1 := fun y hy ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]; by_contra hlt; push Not at hlt
    exact hy (b0.zero_of_le_dist (by simpa [Real.dist_eq, b0] using
      (by nlinarith [norm_nonneg y] : 1 ≤ ‖y‖ ^ 2)))
  have hg_supp := HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 1) hg_cball
  set I : ℝ := ∫ y, g y
  have hI_pos : 0 < I := by
    have hball_pos : 0 < volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2)) := by
      rw [Measure.real, ENNReal.toReal_pos_iff]
      exact ⟨Metric.measure_ball_pos volume _ (by norm_num), MeasureTheory.measure_ball_lt_top⟩
    have hset : ∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2), g y =
        volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2)) := by
      rw [← mul_one (volume.real _), ← smul_eq_mul, ← MeasureTheory.setIntegral_const (μ := volume)]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_ball fun y hy ↦ ?_
      have hy12 : ‖y‖ < 1 / 2 := by simpa [Metric.mem_ball, dist_zero_right] using hy
      exact b0.one_of_mem_closedBall (by simpa [Metric.mem_closedBall, Real.dist_eq, b0] using
        (by nlinarith [norm_nonneg y] : ‖y‖ ^ 2 ≤ 1 / 4))
    exact hball_pos.trans_le (hset ▸ MeasureTheory.setIntegral_le_integral
      (hg_cd.continuous.integrable_of_hasCompactSupport hg_supp)
      (Eventually.of_forall fun _ ↦ b0.nonneg))
  refine ⟨fun y ↦ I⁻¹ * g y, contDiff_const.mul hg_cd, hg_supp.comp_left (mul_zero _),
    fun y ↦ mul_nonneg (inv_nonneg.mpr hI_pos.le) b0.nonneg, fun y z h ↦ by simp [g, h],
    fun y hy ↦ hg_cball fun h0 ↦ hy (by simp [h0]), ?_⟩
  rw [MeasureTheory.integral_const_mul, inv_mul_cancel₀ hI_pos.ne']

/-- The Fourier transform of a unit-integral real function at `0` equals `1`. -/
theorem fourier_mollifier_zero {d : ℕ} {ψ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hInt : ∫ y, ψ y = 1) : 𝓕 (fun y ↦ (ψ y : ℂ)) 0 = 1 := by
  rw [Real.fourier_eq]; simp [integral_complex_ofReal, hInt]

/-- The Fourier transform of a nonnegative unit-integral mollifier has norm at most `1`. -/
theorem norm_fourier_mollifier_le_one {d : ℕ} {ψ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hnn : ∀ y, 0 ≤ ψ y) (hInt : ∫ y, ψ y = 1) (ξ : EuclideanSpace ℝ (Fin d)) :
    ‖𝓕 (fun y ↦ (ψ y : ℂ)) ξ‖ ≤ 1 :=
  (Real.norm_fourier_le_integral_norm (fun y ↦ (ψ y : ℂ)) ξ).trans_eq (by
    rw [show (fun y ↦ ‖(ψ y : ℂ)‖) = ψ by
      ext y; simp [Real.norm_eq_abs, abs_of_nonneg (hnn y)], hInt])

/-- Lipschitz bound at `0` for the Fourier transform of a nonnegative unit-integral continuous
mollifier supported in the unit ball `Metric.closedBall 0 1`. -/
theorem norm_fourier_mollifier_sub_one_le {d : ℕ} {ψ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hcont : Continuous ψ) (hnn : ∀ y, 0 ≤ ψ y)
    (hsupp : Function.support ψ ⊆ Metric.closedBall 0 1) (hInt : ∫ y, ψ y = 1)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    ‖𝓕 (fun y ↦ (ψ y : ℂ)) ξ - 1‖ ≤ 2 * Real.pi * ‖ξ‖ := by
  let ψC : EuclideanSpace ℝ (Fin d) → ℂ := fun y ↦ (ψ y : ℂ)
  have hψ_cpt : HasCompactSupport ψ :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 1) hsupp
  have hψ_intble : Integrable ψ volume := hcont.integrable_of_hasCompactSupport hψ_cpt
  have hF_int : Integrable (fun v : EuclideanSpace ℝ (Fin d) ↦
      Complex.exp (↑(-2 * Real.pi * ⟪v, ξ⟫_ℝ) * Complex.I) • ψC v) :=
    (by fun_prop : Continuous _).integrable_of_hasCompactSupport
      ((hψ_cpt.comp_left Complex.ofReal_zero).smul_left (f := fun v : EuclideanSpace ℝ (Fin d) ↦
        Complex.exp (↑(-2 * Real.pi * ⟪v, ξ⟫_ℝ) * Complex.I)))
  rw [Real.fourier_eq',
    show (1 : ℂ) = ∫ y, ψC y by simp [ψC, integral_complex_ofReal, hInt],
    ← integral_sub (g := ψC) hF_int hψ_intble.ofReal]
  refine (norm_integral_le_of_norm_le (hψ_intble.const_mul (2 * Real.pi * ‖ξ‖))
    (Eventually.of_forall fun y ↦ ?_)).trans_eq (by rw [integral_const_mul, hInt, mul_one])
  simp only [smul_eq_mul]; rw [← sub_one_mul, norm_mul,
    show ‖ψC y‖ = ψ y by simp [ψC, Real.norm_eq_abs, abs_of_nonneg (hnn y)]]
  by_cases hy : y ∈ Function.support ψ
  · have hy1 : ‖y‖ ≤ 1 := mem_closedBall_zero_iff.mp (hsupp hy)
    refine mul_le_mul_of_nonneg_right ((norm_cexp_mul_I_sub_one_le _).trans ?_) (hnn y)
    rw [neg_mul, neg_mul, abs_neg, abs_mul, abs_of_pos Real.two_pi_pos]
    exact mul_le_mul_of_nonneg_left
      ((abs_real_inner_le_norm y ξ).trans (by nlinarith [norm_nonneg ξ])) Real.two_pi_pos.le
  · rw [Function.notMem_support.mp hy, mul_zero, mul_zero]

/-- Rapid polynomial decay of the Fourier transform of any smooth compactly supported function on
`EuclideanSpace ℝ (Fin d)`, via Schwartz-space Fourier invariance. -/
theorem exists_fourier_mollifier_rapid_decay {d : ℕ} {ψ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hcd : ContDiff ℝ ∞ ψ) (hsupp : HasCompactSupport ψ) (N : ℕ) :
    ∃ C > 0, ∀ ξ : EuclideanSpace ℝ (Fin d), ‖𝓕 (fun y ↦ (ψ y : ℂ)) ξ‖ ≤ C / (1 + ‖ξ‖) ^ N := by
  let ψC : EuclideanSpace ℝ (Fin d) → ℂ := fun y ↦ (ψ y : ℂ)
  let s : 𝓢(EuclideanSpace ℝ (Fin d), ℂ) :=
    (hsupp.comp_left Complex.ofReal_zero).toSchwartzMap
      (show ContDiff ℝ ∞ ψC from Complex.ofRealCLM.contDiff.comp hcd)
  let C₀ : ℝ := 2 ^ N * ((Finset.Iic (N, 0)).sup fun m ↦ SchwartzMap.seminorm ℝ m.1 m.2) (𝓕 s)
  have hsem_all : ∀ ξ : EuclideanSpace ℝ (Fin d), (1 + ‖ξ‖) ^ N * ‖𝓕 ψC ξ‖ ≤ C₀ := fun ξ ↦ by
    have hsem := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (N, 0))
      (k := N) (n := 0) le_rfl le_rfl (𝓕 s) ξ
    rw [iteratedFDeriv_zero_eq_comp, Function.comp_apply, LinearIsometryEquiv.norm_map,
      SchwartzMap.fourier_coe] at hsem
    exact hsem
  refine ⟨max C₀ 1, by positivity, fun ξ ↦ ?_⟩
  rw [le_div_iff₀ (by positivity), mul_comm]; exact (hsem_all ξ).trans (le_max_left _ _)

/-- Dilation scaling identity for the Fourier transform of the `L¹`-normalized scaled mollifier
`y ↦ δ⁻¹ ^ d * ψ (δ⁻¹ • y)` on `EuclideanSpace ℝ (Fin d)`. -/
theorem fourier_scaled_mollifier {d : ℕ} {ψ : EuclideanSpace ℝ (Fin d) → ℝ}
    {δ : ℝ} (hδ : 0 < δ) (ξ : EuclideanSpace ℝ (Fin d)) :
    𝓕 (fun y : EuclideanSpace ℝ (Fin d) ↦ ((δ⁻¹ ^ d * ψ (δ⁻¹ • y) : ℝ) : ℂ)) ξ =
      𝓕 (fun y ↦ (ψ y : ℂ)) (δ • ξ) := by
  rw [Real.fourier_eq, Real.fourier_eq]
  have heq : (fun v : EuclideanSpace ℝ (Fin d) ↦
      𝐞 (-⟪v, ξ⟫_ℝ) • ((δ⁻¹ ^ d * ψ (δ⁻¹ • v) : ℝ) : ℂ)) =
      fun v ↦ ((δ⁻¹ ^ d : ℝ) : ℂ) *
        (fun w : EuclideanSpace ℝ (Fin d) ↦ 𝐞 (-⟪w, δ • ξ⟫_ℝ) • (ψ w : ℂ)) (δ⁻¹ • v) := by
    ext v
    have hinner : ⟪δ⁻¹ • v, δ • ξ⟫_ℝ = ⟪v, ξ⟫_ℝ := by
      rw [real_inner_smul_left, real_inner_smul_right, inv_mul_cancel_left₀ hδ.ne']
    simp only [hinner, Complex.ofReal_mul, Circle.smul_def]; ring
  rw [heq, integral_const_mul, Measure.integral_comp_smul volume
      (fun w : EuclideanSpace ℝ (Fin d) ↦ 𝐞 (-⟪w, δ • ξ⟫_ℝ) • (ψ w : ℂ)) δ⁻¹,
    finrank_euclideanSpace_fin, abs_of_pos (inv_pos.mpr (pow_pos (inv_pos.mpr hδ) d)),
    inv_pow, inv_inv, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul,
    inv_mul_cancel₀ (pow_ne_zero d hδ.ne'), Complex.ofReal_one, one_mul]

/-- **Indicator Convolution Sandwich**: for a convex body `K ⊂ ℝ^d` containing `closedBall 0 r_in`
and a nonnegative unit-integral continuous mollifier `ψ` supported in `closedBall 0 1`, the
mollified indicators at inner/outer radii `ρ ∓ δ / r_in` bracket the indicator of `ρ • K`
pointwise on `EuclideanSpace ℝ (Fin d)`. -/
theorem indicator_convolution_sandwich {d : ℕ}
    (K : ConvexBody (EuclideanSpace ℝ (Fin d))) {r_in : ℝ} (hr_in : 0 < r_in)
    (hball : Metric.closedBall 0 r_in ⊆ (K : Set (EuclideanSpace ℝ (Fin d))))
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hcont : Continuous ψ) (hnn : ∀ y, 0 ≤ ψ y)
    (hsupp : Function.support ψ ⊆ Metric.closedBall 0 1) (hInt : ∫ y, ψ y = 1)
    {δ ρ : ℝ} (hδ : 0 < δ) (hlt : δ / r_in < ρ) (x : EuclideanSpace ℝ (Fin d)) :
    ((((ρ - δ / r_in) • (K : Set (EuclideanSpace ℝ (Fin d)))).indicator (fun _ ↦ (1 : ℝ))) ⋆
        (fun y ↦ δ⁻¹ ^ d * ψ (δ⁻¹ • y))) x ≤
      ((ρ • (K : Set (EuclideanSpace ℝ (Fin d)))).indicator (fun _ ↦ (1 : ℝ))) x ∧
    ((ρ • (K : Set (EuclideanSpace ℝ (Fin d)))).indicator (fun _ ↦ (1 : ℝ))) x ≤
      ((((ρ + δ / r_in) • (K : Set (EuclideanSpace ℝ (Fin d)))).indicator (fun _ ↦ (1 : ℝ))) ⋆
        (fun y ↦ δ⁻¹ ^ d * ψ (δ⁻¹ • y))) x := by
  let E := EuclideanSpace ℝ (Fin d); let ψ_δ : E → ℝ := fun y ↦ δ⁻¹ ^ d * ψ (δ⁻¹ • y)
  have hψ_intble : Integrable ψ volume := hcont.integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 1) hsupp)
  have hψδ_nn : ∀ y, 0 ≤ ψ_δ y := fun y ↦ mul_nonneg (by positivity) (hnn _)
  have hψδ_supp : ∀ {y : E}, ψ_δ y ≠ 0 → ‖y‖ ≤ δ := fun {y} hy ↦ by
    have hψ_ne : ψ (δ⁻¹ • y) ≠ 0 := fun h0 ↦ hy (by simp [ψ_δ, h0])
    have h1 := mem_closedBall_zero_iff.mp (hsupp hψ_ne)
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hδ.le)] at h1
    exact ((inv_mul_le_iff₀ hδ).mp h1).trans_eq (mul_one δ)
  have hψδ_int_x : ∫ t, ψ_δ (x - t) = 1 := integral_scaled_mollifier hInt hδ x
  have hψδ_intble : Integrable (fun t ↦ ψ_δ (x - t)) volume :=
    ((hψ_intble.comp_smul (inv_ne_zero hδ.ne')).const_mul (δ⁻¹ ^ d)).comp_sub_left x
  have hmem_δ : ∀ {v : E}, ‖v‖ ≤ δ → v ∈ (δ / r_in) • (K : Set E) := fun {v} hv ↦
    ⟨(r_in / δ) • v, hball (by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by positivity)]
      exact (mul_le_mul_of_nonneg_left hv (by positivity)).trans_eq (div_mul_cancel₀ _ hδ.ne')),
      by dsimp only; rw [smul_smul, div_mul_div_cancel₀ hr_in.ne', div_self hδ.ne', one_smul]⟩
  have hρ_pos : 0 < ρ := lt_trans (div_pos hδ hr_in) hlt
  set ρ_lo := ρ - δ / r_in; set ρ_hi := ρ + δ / r_in
  constructor
  · by_cases hx : x ∈ ρ • (K : Set E)
    · rw [Set.indicator_of_mem hx]
      change (∫ t, ((ρ_lo • (K : Set E)).indicator (fun _ ↦ (1 : ℝ)) t) * ψ_δ (x - t)) ≤ 1
      by_cases hint : Integrable
          (fun t ↦ ((ρ_lo • (K : Set E)).indicator (fun _ ↦ (1 : ℝ)) t) * ψ_δ (x - t)) volume
      · exact (integral_mono hint hψδ_intble fun t ↦ by
          by_cases ht : t ∈ ρ_lo • (K : Set E) <;> simp [ht, hψδ_nn (x - t)]).trans_eq hψδ_int_x
      · rw [integral_undef hint]; norm_num
    · rw [Set.indicator_of_notMem hx]
      change (∫ t, ((ρ_lo • (K : Set E)).indicator (fun _ ↦ (1 : ℝ)) t) * ψ_δ (x - t)) ≤ 0
      rw [show (fun t ↦ ((ρ_lo • (K : Set E)).indicator (fun _ ↦ (1 : ℝ)) t) *
          ψ_δ (x - t)) = fun _ ↦ 0 by
        ext t; by_cases ht : t ∈ ρ_lo • (K : Set E)
        · rw [Set.indicator_of_mem ht, one_mul]; by_contra hne
          have hmem := smul_convex_add_subset (sub_pos.mpr hlt) (div_pos hδ hr_in)
            ⟨t, ht, x - t, hmem_δ (hψδ_supp hne), add_sub_cancel _ _⟩
          rw [show ρ_lo + δ / r_in = ρ by dsimp only [ρ_lo]; ring] at hmem; exact hx hmem
        · simp [Set.indicator_of_notMem ht], integral_zero]
  · by_cases hx : x ∈ ρ • (K : Set E)
    · rw [Set.indicator_of_mem hx]
      change 1 ≤ ∫ t, ((ρ_hi • (K : Set E)).indicator (fun _ ↦ (1 : ℝ)) t) * ψ_δ (x - t)
      rw [show (fun t ↦ ((ρ_hi • (K : Set E)).indicator (fun _ ↦ (1 : ℝ)) t) *
          ψ_δ (x - t)) = fun t ↦ ψ_δ (x - t) by
        ext t; by_cases hne : ψ_δ (x - t) = 0
        · simp [hne]
        · rw [Set.indicator_of_mem (show t ∈ ρ_hi • (K : Set E) from smul_convex_add_subset hρ_pos
            (div_pos hδ hr_in) ⟨x, hx, t - x, hmem_δ (norm_sub_rev x t ▸ hψδ_supp hne),
              add_sub_cancel _ _⟩), one_mul],
        hψδ_int_x]
    · rw [Set.indicator_of_notMem hx]
      exact integral_nonneg fun t ↦ mul_nonneg
        (by by_cases ht : t ∈ ρ_hi • (K : Set E) <;> simp [ht]) (hψδ_nn (x - t))

/-- Smoothness of the convolution of a dilated convex-body indicator with a scaled smooth
compactly supported mollifier on `EuclideanSpace ℝ (Fin d)`. -/
theorem contDiff_indicator_convolution_mollifier {d : ℕ}
    (K : ConvexBody (EuclideanSpace ℝ (Fin d))) {ψ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hcd : ContDiff ℝ ∞ ψ) (hsupp : HasCompactSupport ψ) {δ : ℝ} (hδ : 0 < δ) (ρ : ℝ) :
    ContDiff ℝ ∞ (((ρ • (K : Set (EuclideanSpace ℝ (Fin d)))).indicator (fun _ ↦ (1 : ℝ))) ⋆
      (fun y ↦ δ⁻¹ ^ d * ψ (δ⁻¹ • y))) := by
  let E := EuclideanSpace ℝ (Fin d); let ψ_δ : E → ℝ := fun y ↦ δ⁻¹ ^ d * ψ (δ⁻¹ • y)
  have hKρ_cpt : IsCompact (ρ • (K : Set E)) := K.isCompact.smul ρ
  have hindR_int : Integrable ((ρ • (K : Set E)).indicator (fun _ ↦ (1 : ℝ))) volume :=
    (integrable_indicator_iff hKρ_cpt.isClosed.measurableSet).mpr
      (integrableOn_const hKρ_cpt.measure_lt_top.ne)
  rw [show ContinuousLinearMap.lsmul ℝ ℝ = (ContinuousLinearMap.lsmul ℝ ℝ).flip from
    ContinuousLinearMap.ext fun u ↦ ContinuousLinearMap.ext fun v ↦ mul_comm u v,
    ← convolution_flip]
  exact ((hsupp.comp_homeomorph (Homeomorph.smulOfNeZero δ⁻¹ (inv_ne_zero hδ.ne'))).comp_left
    (mul_zero _)).contDiff_convolution_left _
    (contDiff_const.mul (hcd.comp (contDiff_id.const_smul δ⁻¹))) hindR_int.locallyIntegrable

/-- Compact support of the convolution of a dilated convex-body indicator with a scaled compactly
supported mollifier on `EuclideanSpace ℝ (Fin d)`. -/
theorem hasCompactSupport_indicator_convolution_mollifier {d : ℕ}
    (K : ConvexBody (EuclideanSpace ℝ (Fin d))) {ψ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hsupp : HasCompactSupport ψ) {δ : ℝ} (hδ : 0 < δ) (ρ : ℝ) :
    HasCompactSupport (((ρ • (K : Set (EuclideanSpace ℝ (Fin d)))).indicator (fun _ ↦ (1 : ℝ))) ⋆
      (fun y ↦ δ⁻¹ ^ d * ψ (δ⁻¹ • y))) :=
  (HasCompactSupport.of_support_subset_isCompact (K.isCompact.smul ρ)
    Set.support_indicator_subset).convolution _
    ((hsupp.comp_homeomorph (Homeomorph.smulOfNeZero δ⁻¹ (inv_ne_zero hδ.ne'))).comp_left
      (mul_zero _))

private lemma fourier_mollified_convexBody_eq {d : ℕ}
    (K : ConvexBody (EuclideanSpace ℝ (Fin d))) {ψ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hcd : ContDiff ℝ ∞ ψ) (hsupp : HasCompactSupport ψ) {δ : ℝ} (hδ : 0 < δ) (ρ : ℝ)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    𝓕 (fun x : EuclideanSpace ℝ (Fin d) ↦
        ((((ρ • (K : Set (EuclideanSpace ℝ (Fin d)))).indicator (fun _ ↦ (1 : ℝ))) ⋆
          (fun y ↦ δ⁻¹ ^ d * ψ (δ⁻¹ • y))) x : ℂ)) ξ =
      (∫ x in ρ • (K : Set (EuclideanSpace ℝ (Fin d))),
        Complex.exp (-2 * Real.pi * Complex.I * (⟪x, ξ⟫_ℝ : ℂ))) *
        𝓕 (fun y ↦ (ψ y : ℂ)) (δ • ξ) := by
  let E := EuclideanSpace ℝ (Fin d)
  let ψ_δ : E → ℝ := fun y ↦ δ⁻¹ ^ d * ψ (δ⁻¹ • y)
  let indR : E → ℝ := (ρ • (K : Set E)).indicator (fun _ ↦ (1 : ℝ))
  let indC : E → ℂ := fun x ↦ (indR x : ℂ); let ψδC : E → ℂ := fun y ↦ (ψ_δ y : ℂ)
  have hKρ_cpt : IsCompact (ρ • (K : Set E)) := K.isCompact.smul ρ
  have hindR_int : Integrable indR volume :=
    (integrable_indicator_iff hKρ_cpt.isClosed.measurableSet).mpr
      (integrableOn_const hKρ_cpt.measure_lt_top.ne)
  have hψδ_int : Integrable ψ_δ volume :=
    ((hcd.continuous.integrable_of_hasCompactSupport hsupp).comp_smul
      (inv_ne_zero hδ.ne')).const_mul (δ⁻¹ ^ d)
  have hfC_conv : (fun x : E ↦ ((indR ⋆ ψ_δ) x : ℂ)) =
      indC ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] ψδC := by
    ext x; change ((∫ t, indR t * ψ_δ (x - t) : ℝ) : ℂ) = ∫ t, indC t * ψδC (x - t)
    rw [← integral_complex_ofReal]; congr 1 with t; simp [indC, ψδC]
  rw [hfC_conv, Real.fourier_mul_convolution_eq (f₁ := indC) (f₂ := ψδC)
    hindR_int.ofReal hψδ_int.ofReal]
  congr 1
  · rw [Real.fourier_eq', show (fun v : E ↦
        Complex.exp (↑(-2 * Real.pi * ⟪v, ξ⟫_ℝ) * Complex.I) • indC v) =
        (ρ • (K : Set E)).indicator (fun x ↦
          Complex.exp (-2 * Real.pi * Complex.I * (⟪x, ξ⟫_ℝ : ℂ))) by
      ext v; by_cases hv : v ∈ ρ • (K : Set E)
      · simp only [indC, indR, Set.indicator_of_mem hv, Complex.ofReal_one, smul_eq_mul, mul_one]
        congr 1; push_cast; ring
      · simp [indC, indR, Set.indicator_of_notMem hv],
      MeasureTheory.integral_indicator hKρ_cpt.isClosed.measurableSet]
  · exact fourier_scaled_mollifier hδ ξ

private lemma contDiff_hasCompactSupport_mollified_convexBody {d : ℕ}
    (K : ConvexBody (EuclideanSpace ℝ (Fin d))) {ψ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hcd : ContDiff ℝ ∞ ψ) (hsupp : HasCompactSupport ψ) {δ : ℝ} (hδ : 0 < δ) (ρ : ℝ) :
    let fC : EuclideanSpace ℝ (Fin d) → ℂ := fun x ↦
      ((((ρ • (K : Set (EuclideanSpace ℝ (Fin d)))).indicator (fun _ ↦ (1 : ℝ))) ⋆
        (fun y ↦ δ⁻¹ ^ d * ψ (δ⁻¹ • y))) x : ℂ)
    ContDiff ℝ (d + 1 : ℕ) fC ∧ HasCompactSupport fC :=
  ⟨(Complex.ofRealCLM.contDiff.comp
      (contDiff_indicator_convolution_mollifier K hcd hsupp hδ ρ)).of_le (by simp),
   (hasCompactSupport_indicator_convolution_mollifier K hsupp hδ ρ).comp_left Complex.ofReal_zero⟩

/-- Absolute dual lattice summability of the mollified Fourier transform of `1_{ρ K}` over
`{m : Fin d → ℤ // m ≠ 0}`. -/
theorem summable_norm_fourier_mollified_convexBody {d : ℕ}
    (K : ConvexBody (EuclideanSpace ℝ (Fin d))) {ψ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hcd : ContDiff ℝ ∞ ψ) (hsupp : HasCompactSupport ψ) {δ : ℝ} (hδ : 0 < δ) (ρ : ℝ) :
    Summable (fun m : {m : Fin d → ℤ // m ≠ 0} ↦
      ‖(∫ x in ρ • (K : Set (EuclideanSpace ℝ (Fin d))),
          Complex.exp (-2 * Real.pi * Complex.I *
            (⟪x, EuclideanSpace.intPoint m.1⟫_ℝ : ℂ))) *
        𝓕 (fun y ↦ (ψ y : ℂ)) (δ • EuclideanSpace.intPoint m.1)‖) := by
  obtain ⟨hfC_cd, hfC_supp⟩ := contDiff_hasCompactSupport_mollified_convexBody K hcd hsupp hδ ρ
  exact ((EuclideanSpace.summable_norm_fourier_of_contDiff_hasCompactSupport
    (N := d + 1) (Nat.lt_succ_self d) hfC_cd hfC_supp).comp_injective Subtype.val_injective).congr
    fun m ↦ by
      dsimp only [Function.comp_apply]; rw [fourier_mollified_convexBody_eq K hcd hsupp hδ ρ]

/-- **Mollified Convex-Body Poisson Summation on `ℝ^d`**: for a convex body `K ⊂ ℝ^d`,
`ρ > 0`, `δ > 0`, and a smooth compactly supported unit-integral mollifier `ψ`,
`∑' n ∈ ℤ^d, (1_{ρ K} * ψ_δ)(n) - vol(K) ρ^d = ∑' m ≠ 0, \widehat{1_{ρ K}}(m) \widehat{ψ}(δ m)`. -/
theorem mollified_convexBody_poisson_summation {d : ℕ}
    (K : ConvexBody (EuclideanSpace ℝ (Fin d))) {ψ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hcd : ContDiff ℝ ∞ ψ) (hsupp : HasCompactSupport ψ) (hInt : ∫ y, ψ y = 1)
    {δ ρ : ℝ} (hδ : 0 < δ) (hρ : 0 < ρ) :
    (((∑' n : Fin d → ℤ,
        (((ρ • (K : Set (EuclideanSpace ℝ (Fin d)))).indicator (fun _ ↦ (1 : ℝ))) ⋆
          (fun y ↦ δ⁻¹ ^ d * ψ (δ⁻¹ • y))) (EuclideanSpace.intPoint n)) -
        (MeasureTheory.volume (K : Set (EuclideanSpace ℝ (Fin d)))).toReal * ρ ^ d : ℝ) : ℂ) =
      ∑' m : {m : Fin d → ℤ // m ≠ 0},
        (∫ x in ρ • (K : Set (EuclideanSpace ℝ (Fin d))),
          Complex.exp (-2 * Real.pi * Complex.I *
            (⟪x, EuclideanSpace.intPoint m.1⟫_ℝ : ℂ))) *
        𝓕 (fun y ↦ (ψ y : ℂ)) (δ • EuclideanSpace.intPoint m.1) := by
  let E := EuclideanSpace ℝ (Fin d)
  let fC : E → ℂ := fun x ↦
    ((((ρ • (K : Set E)).indicator (fun _ ↦ (1 : ℝ))) ⋆ (fun y ↦ δ⁻¹ ^ d * ψ (δ⁻¹ • y))) x : ℂ)
  obtain ⟨hfC_cd, hfC_supp⟩ := contDiff_hasCompactSupport_mollified_convexBody K hcd hsupp hδ ρ
  have hsum_all := EuclideanSpace.summable_norm_fourier_of_contDiff_hasCompactSupport
    (N := d + 1) (Nat.lt_succ_self d) hfC_cd hfC_supp
  have hpoiss := EuclideanSpace.tsum_eq_tsum_fourier_of_contDiff_hasCompactSupport
    (N := d + 1) (Nat.lt_succ_self d) hfC_cd hfC_supp
  have h0_term : 𝓕 fC (EuclideanSpace.intPoint 0) =
      (((MeasureTheory.volume (K : Set E)).toReal * ρ ^ d : ℝ) : ℂ) := by
    rw [EuclideanSpace.intPoint_zero, fourier_mollified_convexBody_eq K hcd hsupp hδ ρ, smul_zero,
      fourier_mollifier_zero hInt, mul_one]
    simp only [inner_zero_right, Complex.ofReal_zero, mul_zero, Complex.exp_zero]
    rw [MeasureTheory.setIntegral_const, Complex.real_smul, mul_one,
      volume_real_smul_convexBody K hρ]
  have hsplit := hsum_all.of_norm.sum_add_tsum_subtype_compl ({(0 : Fin d → ℤ)} : Finset _)
  rw [Finset.sum_singleton] at hsplit
  let e : {m : Fin d → ℤ // m ∉ ({(0 : Fin d → ℤ)} : Finset _)} ≃
      {m : Fin d → ℤ // m ≠ 0} := Equiv.subtypeEquivRight fun _ ↦ Finset.notMem_singleton
  have he_tsum : (∑' x : {m : Fin d → ℤ // m ∉ ({(0 : Fin d → ℤ)} : Finset _)},
        𝓕 fC (EuclideanSpace.intPoint x.1)) =
      ∑' m : {m : Fin d → ℤ // m ≠ 0},
        (∫ x in ρ • (K : Set E),
          Complex.exp (-2 * Real.pi * Complex.I * (⟪x, EuclideanSpace.intPoint m.1⟫_ℝ : ℂ))) *
        𝓕 (fun y ↦ (ψ y : ℂ)) (δ • EuclideanSpace.intPoint m.1) :=
    (tsum_congr fun x ↦ fourier_mollified_convexBody_eq K hcd hsupp hδ ρ _).trans
      (e.tsum_eq fun m : {m : Fin d → ℤ // m ≠ 0} ↦
        (∫ x in ρ • (K : Set E),
          Complex.exp (-2 * Real.pi * Complex.I * (⟪x, EuclideanSpace.intPoint m.1⟫_ℝ : ℂ))) *
        𝓕 (fun y ↦ (ψ y : ℂ)) (δ • EuclideanSpace.intPoint m.1))
  rw [← Complex.ofReal_tsum, ← hsplit, h0_term, he_tsum] at hpoiss
  rw [Complex.ofReal_sub]; exact (eq_sub_iff_add_eq'.mpr hpoiss.symm).symm

/-! ### 2. Oscillatory Gamma–Laplace Saddle and Nonstationary-Phase Bounds -/

private lemma pow_mul_exp_neg_le {z c : ℝ} (hz : 0 ≤ z) (hc : 0 < c) (n : ℕ) :
    z ^ n * Real.exp (-c * z) ≤ ((n : ℝ) / c) ^ n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [mul_nonneg hc.le hz]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have h2 : (c / n * z) ^ n ≤ Real.exp (c * z) :=
    (pow_le_pow_left₀ (by positivity)
      (by linarith [Real.add_one_le_exp (c / n * z)] : c / n * z ≤ Real.exp (c / n * z)) n).trans_eq
      (by rw [← Real.exp_nat_mul]; congr 1; field_simp [hn_pos.ne'])
  have h3 := mul_le_mul_of_nonneg_right h2 (Real.exp_pos (-c * z)).le
  rw [← Real.exp_add, show c * z + -c * z = 0 by ring, Real.exp_zero, mul_pow, mul_assoc] at h3
  have hcn : 0 < (c / n) ^ n := pow_pos (div_pos hc hn_pos) n
  exact (by rw [inv_mul_cancel_left₀ hcn.ne'] :
    z ^ n * Real.exp (-c * z) = ((c / n) ^ n)⁻¹ * ((c / n) ^ n * (z ^ n * Real.exp (-c * z)))).le
    |>.trans ((mul_le_mul_of_nonneg_left h3 (by positivity)).trans_eq
      (by rw [mul_one, ← inv_pow, inv_div]))

private lemma abs_exp_sub_exp_le {a b : ℝ} :
    |Real.exp a - Real.exp b| ≤ |a - b| * Real.exp (max a b) := by
  wlog hab : a ≤ b generalizing a b
  · rw [abs_sub_comm, abs_sub_comm a b, max_comm]; exact this (le_of_not_ge hab)
  rcases hab.eq_or_lt with rfl | hlt; · simp
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope Real.exp Real.exp hlt
    Real.continuous_exp.continuousOn fun x _ ↦ Real.hasDerivAt_exp x
  have hsub : Real.exp b - Real.exp a = (b - a) * Real.exp c := by
    field_simp [(sub_pos.mpr hlt).ne'] at hslope; linarith
  rw [abs_sub_comm, hsub, abs_mul, abs_of_pos (sub_pos.mpr hlt), abs_of_pos (Real.exp_pos c),
    abs_sub_comm a b, abs_of_pos (sub_pos.mpr hlt), max_eq_right hab]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hc.2.le) (sub_pos.mpr hlt).le

private lemma two_log_one_add_le {z : ℝ} (hz : -1 < z) :
    2 * Real.log (1 + z) - 2 * z - z ^ 2 ≤ -z ^ 2 / 2 := by
  let f : ℝ → ℝ := fun x ↦ 2 * Real.log (1 + x) - 2 * x - x ^ 2 / 2
  have hd : ∀ x ∈ Set.Icc (min z 0) (max z 0), HasDerivAt f (-x * (3 + x) / (1 + x)) x :=
    fun x hx ↦ by
      have h1x : 0 < 1 + x := by linarith [hx.1, lt_min hz neg_one_lt_zero]
      refine ((((((hasDerivAt_id' x).const_add 1).log h1x.ne').const_mul 2).fun_sub
        ((hasDerivAt_id' x).const_mul 2)).fun_sub ((hasDerivAt_pow 2 x).div_const 2)).congr_deriv
        (by field_simp [h1x.ne']; ring)
  suffices h : f z ≤ 0 by dsimp only [f] at h; linarith
  rcases le_or_gt 0 z with hz0 | hz0
  · have hsub := Set.Icc_subset_Icc (min_le_right z 0) (le_max_left z 0)
    simpa [f] using (antitoneOn_of_deriv_nonpos (convex_Icc 0 z)
      (fun x hx ↦ (hd x (hsub hx)).continuousAt.continuousWithinAt)
      (fun x hx ↦ (hd x (hsub (interior_subset hx))).differentiableAt.differentiableWithinAt)
      fun x hx ↦ by
        have hx' := interior_subset hx; rw [(hd x (hsub hx')).deriv]
        exact div_nonpos_of_nonpos_of_nonneg (by nlinarith [hx'.1]) (by linarith [hx'.1]))
      ⟨le_rfl, hz0⟩ ⟨hz0, le_rfl⟩ hz0
  · have hsub := Set.Icc_subset_Icc (min_le_left z 0) (le_max_right z 0)
    simpa [f] using (monotoneOn_of_deriv_nonneg (convex_Icc z 0)
      (fun x hx ↦ (hd x (hsub hx)).continuousAt.continuousWithinAt)
      (fun x hx ↦ (hd x (hsub (interior_subset hx))).differentiableAt.differentiableWithinAt)
      fun x hx ↦ by
        have hx' := interior_subset hx; have h1x : 0 < 1 + x := by linarith [hx'.1, hz]
        rw [(hd x (hsub hx')).deriv]; exact div_nonneg (by nlinarith [hx'.1, hx'.2, hz]) h1x.le)
      ⟨le_rfl, hz0.le⟩ ⟨hz0.le, le_rfl⟩ hz0.le

private lemma abs_log_one_add_quad_le {z : ℝ} (hz : |z| ≤ 1 / 2) :
    |Real.log (1 + z) - z + z ^ 2 / 2| ≤ |z| ^ 3 := by
  have hzb := abs_le.mp hz
  let g : ℝ → ℝ := fun x ↦ Real.log (1 + x) - x + x ^ 2 / 2; let h : ℝ → ℝ := fun x ↦ x ^ 3 - g x
  have hg0 : g 0 = 0 := by simp [g]
  have hh0 : h 0 = 0 := by simp [h, hg0]
  have hgd : ∀ x ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2), HasDerivAt g (x ^ 2 / (1 + x)) x := fun x hx ↦ by
    have h1x : 0 < 1 + x := by linarith [hx.1]
    refine (((((hasDerivAt_id' x).const_add 1).log h1x.ne').fun_sub (hasDerivAt_id' x)).fun_add
      ((hasDerivAt_pow 2 x).div_const 2)).congr_deriv (by field_simp [h1x.ne']; ring)
  have hhd : ∀ x ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2),
      HasDerivAt h (x ^ 2 * (2 + 3 * x) / (1 + x)) x := fun x hx ↦ by
    have h1x : 0 < 1 + x := by linarith [hx.1]
    exact ((hasDerivAt_pow 3 x).fun_sub (hgd x hx)).congr_deriv (by field_simp [h1x.ne']; ring)
  have hg_m := monotoneOn_of_deriv_nonneg (convex_Icc (-1 / 2 : ℝ) (1 / 2))
    (fun x hx ↦ (hgd x hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ (hgd x (interior_subset hx)).differentiableAt.differentiableWithinAt) fun x hx ↦ by
      rw [(hgd x (interior_subset hx)).deriv]; exact div_nonneg (sq_nonneg x)
        (by linarith [(interior_subset hx).1])
  have hh_m := monotoneOn_of_deriv_nonneg (convex_Icc (-1 / 2 : ℝ) (1 / 2))
    (fun x hx ↦ (hhd x hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ (hhd x (interior_subset hx)).differentiableAt.differentiableWithinAt) fun x hx ↦ by
      have hx1 := (interior_subset hx).1; rw [(hhd x (interior_subset hx)).deriv]
      exact div_nonneg (mul_nonneg (sq_nonneg x) (by linarith)) (by linarith)
  have hz_mem : z ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) := ⟨by linarith, by linarith⟩
  have h0_mem : (0 : ℝ) ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) := ⟨by norm_num, by norm_num⟩
  change |g z| ≤ |z| ^ 3
  rcases le_or_gt 0 z with hz0 | hz0
  · have h1 := hg_m h0_mem hz_mem hz0; have h2 := hh_m h0_mem hz_mem hz0
    rw [hg0] at h1; rw [hh0] at h2; dsimp only [h] at h2
    rw [abs_of_nonneg h1, abs_of_nonneg hz0]; linarith
  · have h1 := hg_m hz_mem h0_mem hz0.le; have h2 := hh_m hz_mem h0_mem hz0.le
    rw [hg0] at h1; rw [hh0] at h2; dsimp only [h] at h2
    rw [abs_of_nonpos h1, abs_of_neg hz0, show (-z) ^ 3 = -(z ^ 3) by ring]; linarith

private noncomputable def saddlePsi (k y : ℝ) : ℝ :=
  2 * k * Real.log (1 + y / Real.sqrt k) - 2 * Real.sqrt k * y - y ^ 2

private lemma measurable_saddlePsi (k : ℝ) : Measurable (saddlePsi k) := by
  unfold saddlePsi; fun_prop

private lemma saddlePsi_le_neg_half_sq {k y : ℝ} (hk : 0 < k) (hy : -Real.sqrt k < y) :
    saddlePsi k y ≤ -y ^ 2 / 2 := by
  have hsk : 0 < Real.sqrt k := Real.sqrt_pos.mpr hk
  have h1 :=
    mul_le_mul_of_nonneg_left (two_log_one_add_le ((lt_div_iff₀ hsk).mpr (by linarith))) hk.le
  have heq1 :
      k * (2 * Real.log (1 + y / Real.sqrt k) - 2 * (y / Real.sqrt k) - (y / Real.sqrt k) ^ 2) =
        saddlePsi k y := by
    dsimp only [saddlePsi]; rw [div_pow, Real.sq_sqrt hk.le]
    field_simp [hsk.ne']; linear_combination 2 * y * Real.sq_sqrt hk.le
  have heq2 : k * (-(y / Real.sqrt k) ^ 2 / 2) = -y ^ 2 / 2 := by
    rw [div_pow, Real.sq_sqrt hk.le]; field_simp [hk.ne']
  rwa [heq1, heq2] at h1

private lemma exp_saddlePsi_eq {k y : ℝ} (hk : 0 < k) (hy : -Real.sqrt k < y) :
    Real.exp (-((Real.sqrt k + y) ^ 2)) * ((Real.sqrt k + y) ^ 2) ^ k =
      k ^ k * Real.exp (-k) * Real.exp (saddlePsi k y) := by
  have hsk : 0 < Real.sqrt k := Real.sqrt_pos.mpr hk
  have h1y : 0 < 1 + y / Real.sqrt k :=
    (show 1 + y / Real.sqrt k = (Real.sqrt k + y) / Real.sqrt k by field_simp [hsk.ne']) ▸
      div_pos (by linarith) hsk
  have hpow :
      ((Real.sqrt k + y) ^ 2) ^ k = k ^ k * Real.exp (2 * k * Real.log (1 + y / Real.sqrt k)) := by
    have hsq : (Real.sqrt k + y) ^ 2 = k * (1 + y / Real.sqrt k) ^ 2 := by
      rw [show Real.sqrt k + y = Real.sqrt k * (1 + y / Real.sqrt k) by field_simp [hsk.ne'],
        mul_pow, Real.sq_sqrt hk.le]
    rw [hsq, Real.mul_rpow hk.le (sq_nonneg _), Real.rpow_def_of_pos (sq_pos_of_pos h1y),
      Real.log_pow]; ring_nf
  rw [hpow, show Real.exp (-((Real.sqrt k + y) ^ 2)) *
        (k ^ k * Real.exp (2 * k * Real.log (1 + y / Real.sqrt k))) =
      k ^ k * Real.exp (-((Real.sqrt k + y) ^ 2) + 2 * k * Real.log (1 + y / Real.sqrt k)) by
        rw [Real.exp_add]; ring,
    show k ^ k * Real.exp (-k) * Real.exp (saddlePsi k y) = k ^ k * Real.exp (-k + saddlePsi k y) by
      rw [Real.exp_add]; ring]
  congr 2; dsimp only [saddlePsi]; linear_combination -(Real.sq_sqrt hk.le)

private lemma setIntegral_Ioi_comp_add_sqrt_sq {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (k : ℝ) (g : ℝ → F) :
    ∫ u in Set.Ioi (0 : ℝ), g u =
      ∫ y in Set.Ioi (-Real.sqrt k), (2 * (Real.sqrt k + y)) • g ((Real.sqrt k + y) ^ 2) := by
  let f : ℝ → ℝ := fun y ↦ (Real.sqrt k + y) ^ 2
  have hf_img : f '' Set.Ioi (-Real.sqrt k) = Set.Ioi (0 : ℝ) := by
    ext u; simp only [Set.mem_image, Set.mem_Ioi, f]
    exact ⟨fun ⟨y, hy, hyu⟩ ↦ hyu ▸ sq_pos_of_pos (by linarith), fun hu ↦
      ⟨Real.sqrt u - Real.sqrt k, by linarith [Real.sqrt_pos.mpr hu],
        by rw [add_sub_cancel, Real.sq_sqrt hu.le]⟩⟩
  rw [← hf_img]
  exact integral_image_eq_integral_deriv_smul_of_monotoneOn measurableSet_Ioi
    (fun y _ ↦
      ((((hasDerivAt_id' y).const_add (Real.sqrt k)).pow 2).congr_deriv (by ring)).hasDerivWithinAt)
    (fun y₁ hy₁ _ _ hy ↦ pow_le_pow_left₀ (by linarith [Set.mem_Ioi.mp hy₁]) (by linarith) 2) g

private lemma integrable_saddle_majorant :
    Integrable (fun y : ℝ ↦ (1 + |y| + |y| ^ 3) * Real.exp (-y ^ 2 / 8)) := by
  have heq : ∀ y : ℝ, Real.exp (-(1 / 8 : ℝ) * y ^ 2) = Real.exp (-y ^ 2 / 8) :=
    fun _ ↦ by congr 1; ring
  have h0 :=
    (integrable_exp_neg_mul_sq (b := (1 / 8 : ℝ)) (by norm_num)).congr (Eventually.of_forall heq)
  have h1 : Integrable (fun y : ℝ ↦ |y| * Real.exp (-y ^ 2 / 8)) :=
    (integrable_rpow_mul_exp_neg_mul_sq (b := (1 / 8 : ℝ)) (by norm_num) (s := 1)
      (by norm_num)).norm.congr (Eventually.of_forall fun y ↦ by
        dsimp only; rw [Real.rpow_one, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), heq])
  have h3 : Integrable (fun y : ℝ ↦ |y| ^ 3 * Real.exp (-y ^ 2 / 8)) :=
    (integrable_rpow_mul_exp_neg_mul_sq (b := (1 / 8 : ℝ)) (by norm_num) (s := 3)
      (by norm_num)).norm.congr (Eventually.of_forall fun y ↦ by
        dsimp only; rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
          Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (Real.exp_pos _), heq])
  exact ((h0.add h1).add h3).congr (Eventually.of_forall fun y ↦ by simp only [Pi.add_apply]; ring)

private lemma gaussian_two_fourier (β : ℝ) :
    ∫ y : ℝ, ((2 * Real.exp (-2 * y ^ 2) : ℝ) : ℂ) * Complex.exp (Complex.I * (β : ℂ) * (y : ℂ)) =
      ((Real.sqrt (2 * Real.pi) * Real.exp (-β ^ 2 / 8) : ℝ) : ℂ) := by
  rw [show (fun y : ℝ ↦
        ((2 * Real.exp (-2 * y ^ 2) : ℝ) : ℂ) * Complex.exp (Complex.I * (β : ℂ) * (y : ℂ))) =
      fun y : ℝ ↦ (2 : ℂ) *
        (Complex.exp (Complex.I * (β : ℂ) * (y : ℂ)) * Complex.exp (-(2 : ℂ) * (y : ℂ) ^ 2)) by
    ext y; rw [Complex.ofReal_mul, Complex.ofReal_exp,
      show ((-2 * y ^ 2 : ℝ) : ℂ) = -(2 : ℂ) * (y : ℂ) ^ 2 by push_cast; ring]; push_cast; ring,
    integral_const_mul, fourierIntegral_gaussian (b := (2 : ℂ)) (by norm_num) (β : ℂ), ← mul_assoc]
  rw [show (2 : ℂ) * ((Real.pi : ℂ) / 2) ^ (1 / 2 : ℂ) = (Real.sqrt (2 * Real.pi) : ℂ) by
      rw [show (Real.pi : ℂ) / 2 = ((Real.pi / 2 : ℝ) : ℂ) by push_cast; rfl,
        show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl,
        ← Complex.ofReal_cpow (by positivity), ← Real.sqrt_eq_rpow,
        show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_mul]
      congr 1; conv_lhs => enter [1]; rw [show (2 : ℝ) = Real.sqrt 4 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]]
      rw [← Real.sqrt_mul (by norm_num)]; congr 1; ring,
    show Complex.exp (-(β : ℂ) ^ 2 / (4 * (2 : ℂ))) = (Real.exp (-β ^ 2 / 8) : ℂ) by
      rw [Complex.ofReal_exp]; congr 1; push_cast; ring, Complex.ofReal_mul]

private lemma saddle_y_integral_approx {a k β : ℝ} (ha : |a| ≤ 1) (hk : 16 ≤ k) :
    ‖(∫ y in Set.Ioi (-Real.sqrt k),
        ((2 * (1 + a * (y / Real.sqrt k)) * (1 + y / Real.sqrt k) *
          Real.exp (saddlePsi k y) : ℝ) : ℂ) * Complex.exp (Complex.I * (β : ℂ) * (y : ℂ))) -
      ((Real.sqrt (2 * Real.pi) * Real.exp (-β ^ 2 / 8) : ℝ) : ℂ)‖ ≤
      (320 * ∫ y : ℝ, (1 + |y| + |y| ^ 3) * Real.exp (-y ^ 2 / 8)) / Real.sqrt k := by
  have hk0 : 0 < k := by linarith
  have hsk : 4 ≤ Real.sqrt k :=
    (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)).symm.trans_le (Real.sqrt_le_sqrt (by linarith))
  have hsk0 : 0 < Real.sqrt k := by linarith
  have hmaj_int := integrable_saddle_majorant
  let amp : ℝ → ℝ := fun y ↦ 2 * (1 + a * (y / Real.sqrt k)) * (1 + y / Real.sqrt k)
  have hamp_all : ∀ y : ℝ, |amp y| ≤ 8 * (1 + |y| + |y| ^ 3) := fun y ↦ by
    have hyk : |y / Real.sqrt k| ≤ |y| := by
      rw [abs_div, abs_of_pos hsk0]; exact div_le_self (abs_nonneg y) (by linarith)
    have h1 : |1 + a * (y / Real.sqrt k)| ≤ 1 + |y| := (abs_add_le _ _).trans (by
      rw [abs_one, abs_mul]; linarith [mul_le_of_le_one_left (abs_nonneg (y / Real.sqrt k)) ha])
    have h2 : |1 + y / Real.sqrt k| ≤ 1 + |y| := (abs_add_le _ _).trans (by rw [abs_one]; linarith)
    dsimp only [amp]; rw [mul_assoc, abs_mul, abs_of_pos zero_lt_two, abs_mul]
    have hprod := mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
    nlinarith [sq_nonneg (|y| - 1), abs_nonneg y, pow_nonneg (abs_nonneg y) 3]
  let fR : ℝ → ℝ := (Set.Ioi (-Real.sqrt k)).indicator fun y ↦ amp y * Real.exp (saddlePsi k y)
  let gR : ℝ → ℝ := fun y ↦ 2 * Real.exp (-2 * y ^ 2)
  let F_ext : ℝ → ℂ := fun y ↦ (fR y : ℂ) * Complex.exp (Complex.I * (β : ℂ) * (y : ℂ))
  let G : ℝ → ℂ := fun y ↦ (gR y : ℂ) * Complex.exp (Complex.I * (β : ℂ) * (y : ℂ))
  have hfR_q : ∀ y : ℝ, |fR y| ≤ 8 * ((1 + |y| + |y| ^ 3) * Real.exp (-y ^ 2 / 4)) := fun y ↦ by
    by_cases hy : y ∈ Set.Ioi (-Real.sqrt k)
    · simp only [fR, Set.indicator_of_mem hy]; rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      have hexp_le : Real.exp (saddlePsi k y) ≤ Real.exp (-y ^ 2 / 4) :=
        Real.exp_le_exp.mpr ((saddlePsi_le_neg_half_sq hk0 hy).trans (by nlinarith [sq_nonneg y]))
      exact (mul_le_mul (hamp_all y) hexp_le (Real.exp_pos _).le (by positivity)).trans_eq (by ring)
    · simp only [fR, Set.indicator_of_notMem hy, abs_zero]; positivity
  have hgR_q : ∀ y : ℝ, |gR y| ≤ 2 * ((1 + |y| + |y| ^ 3) * Real.exp (-y ^ 2 / 4)) := fun y ↦ by
    dsimp only [gR]; rw [abs_mul, abs_of_pos zero_lt_two, abs_of_pos (Real.exp_pos _)]
    have hexp : Real.exp (-2 * y ^ 2) ≤ Real.exp (-y ^ 2 / 4) :=
      Real.exp_le_exp.mpr (by nlinarith [sq_nonneg y])
    nlinarith [Real.exp_pos (-y ^ 2 / 4), abs_nonneg y, pow_nonneg (abs_nonneg y) 3]
  have h48 : ∀ y : ℝ, Real.exp (-y ^ 2 / 4) ≤ Real.exp (-y ^ 2 / 8) :=
    fun y ↦ Real.exp_le_exp.mpr (by nlinarith [sq_nonneg y])
  have hF_int : Integrable F_ext := by
    refine (hmaj_int.const_mul 8).mono' ?_ (Eventually.of_forall fun y ↦ ?_)
    · refine Measurable.aestronglyMeasurable ((Complex.continuous_ofReal.measurable.comp
        (Measurable.indicator ((by dsimp only [amp]; fun_prop : Measurable amp).mul
          (Real.continuous_exp.measurable.comp (measurable_saddlePsi k)))
          measurableSet_Ioi)).mul (by fun_prop))
    · simp only [F_ext, norm_mul, norm_cexp_I_mul_two, mul_one, Complex.norm_real, Real.norm_eq_abs]
      exact (hfR_q y).trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (h48 y) (by positivity)) (by norm_num))
  have hG_int : Integrable G := (hmaj_int.const_mul 2).mono' (by fun_prop)
    (Eventually.of_forall fun y ↦ by
      simp only [G, norm_mul, norm_cexp_I_mul_two, mul_one, Complex.norm_real, Real.norm_eq_abs]
      exact (hgR_q y).trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (h48 y) (by positivity)) zero_le_two))
  have hF_ind : (∫ y in Set.Ioi (-Real.sqrt k),
      ((amp y * Real.exp (saddlePsi k y) : ℝ) : ℂ) * Complex.exp (Complex.I * (β : ℂ) * (y : ℂ))) =
      ∫ y, F_ext y := by
    rw [← MeasureTheory.integral_indicator measurableSet_Ioi]
    congr 1 with y; by_cases hy : y ∈ Set.Ioi (-Real.sqrt k) <;> simp [F_ext, fR, hy]
  change ‖(∫ y in Set.Ioi (-Real.sqrt k),
    ((amp y * Real.exp (saddlePsi k y) : ℝ) : ℂ) * Complex.exp (Complex.I * (β : ℂ) * (y : ℂ))) -
    ((Real.sqrt (2 * Real.pi) * Real.exp (-β ^ 2 / 8) : ℝ) : ℂ)‖ ≤ _
  rw [hF_ind, ← gaussian_two_fourier β, show (fun y : ℝ ↦ ((2 * Real.exp (-2 * y ^ 2) : ℝ) : ℂ) *
      Complex.exp (Complex.I * (β : ℂ) * (y : ℂ))) = G from rfl, ← integral_sub hF_int hG_int]
  refine (norm_integral_le_of_norm_le (hmaj_int.const_mul (320 / Real.sqrt k))
    (Eventually.of_forall fun y ↦ ?_)).trans_eq (by rw [integral_const_mul]; ring)
  dsimp only [Pi.sub_apply, F_ext, G]
  rw [← sub_mul, norm_mul, norm_cexp_I_mul_two, mul_one, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs]
  by_cases hwin : |y| ≤ Real.sqrt k / 2
  · have hy : y ∈ Set.Ioi (-Real.sqrt k) := Set.mem_Ioi.mpr (by linarith [(abs_le.mp hwin).1])
    rw [show fR y = amp y * Real.exp (saddlePsi k y) from Set.indicator_of_mem hy _]
    set z := y / Real.sqrt k
    have hz : |z| ≤ 1 / 2 := by
      dsimp only [z]; rw [abs_div, abs_of_pos hsk0]; exact (div_le_iff₀ hsk0).mpr (by linarith)
    have hpsi_diff : |saddlePsi k y - (-2 * y ^ 2)| ≤ 2 * |y| ^ 3 / Real.sqrt k := by
      have heq : saddlePsi k y - (-2 * y ^ 2) = 2 * k * (Real.log (1 + z) - z + z ^ 2 / 2) := by
        dsimp only [saddlePsi, z]; rw [div_pow, Real.sq_sqrt hk0.le]
        field_simp [hsk0.ne']; linear_combination -2 * y * Real.sq_sqrt hk0.le
      rw [heq, abs_mul, abs_of_pos (by positivity)]
      exact (mul_le_mul_of_nonneg_left (abs_log_one_add_quad_le hz) (by positivity)).trans_eq (by
        dsimp only [z]; rw [abs_div, abs_of_pos hsk0, div_pow, pow_succ (Real.sqrt k) 2,
          Real.sq_sqrt hk0.le]; field_simp [hk0.ne', hsk0.ne'])
    have hpsi_bd : Real.exp (saddlePsi k y) ≤ Real.exp (-y ^ 2 / 8) :=
      Real.exp_le_exp.mpr ((saddlePsi_le_neg_half_sq hk0 hy).trans (by nlinarith [sq_nonneg y]))
    have hexp_diff : |Real.exp (saddlePsi k y) - Real.exp (-2 * y ^ 2)| ≤
        (2 * |y| ^ 3 / Real.sqrt k) * Real.exp (-y ^ 2 / 8) :=
      abs_exp_sub_exp_le.trans (mul_le_mul hpsi_diff (Real.exp_le_exp.mpr
        (max_le ((saddlePsi_le_neg_half_sq hk0 hy).trans (by nlinarith [sq_nonneg y]))
          (by nlinarith [sq_nonneg y]))) (Real.exp_pos _).le (by positivity))
    have hamp_diff : |(1 + a * z) * (1 + z) - 1| ≤ 3 * |y| / Real.sqrt k := by
      have haz2 : |a * z ^ 2| ≤ |z| / 2 := by
        rw [abs_mul, abs_pow]
        nlinarith [abs_nonneg z, hz, mul_le_of_le_one_left (sq_nonneg |z|) ha]
      have ha1z : |(a + 1) * z| ≤ 2 * |z| := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_right
          ((abs_add_le a 1).trans (by rw [abs_one]; linarith)) (abs_nonneg z)
      rw [show (1 + a * z) * (1 + z) - 1 = (a + 1) * z + a * z ^ 2 by ring]
      exact ((abs_add_le _ _).trans ((add_le_add ha1z haz2).trans
        (show 2 * |z| + |z| / 2 ≤ 3 * |z| by linarith [abs_nonneg z]))).trans_eq
        (by dsimp only [z]; rw [abs_div, abs_of_pos hsk0]; ring)
    dsimp only [amp, gR]
    rw [show 2 * (1 + a * z) * (1 + z) * Real.exp (saddlePsi k y) - 2 * Real.exp (-2 * y ^ 2) =
      2 * (((1 + a * z) * (1 + z) - 1) * Real.exp (saddlePsi k y)) +
      2 * (Real.exp (saddlePsi k y) - Real.exp (-2 * y ^ 2)) by ring]
    refine (abs_add_le _ _).trans ?_
    simp only [abs_mul, abs_of_pos (zero_lt_two : (0 : ℝ) < 2), abs_of_pos (Real.exp_pos _)]
    have hp1 := mul_le_mul hamp_diff hpsi_bd (Real.exp_pos _).le (by positivity)
    have hlin : 6 * |y| + 4 * |y| ^ 3 ≤ 320 * (1 + |y| + |y| ^ 3) := by
      linarith [abs_nonneg y, pow_nonneg (abs_nonneg y) 3]
    exact ((add_le_add (mul_le_mul_of_nonneg_left hp1 zero_le_two)
      (mul_le_mul_of_nonneg_left hexp_diff zero_le_two)).trans_eq (by ring)).trans
      ((mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hlin hsk0.le)
        (Real.exp_pos _).le).trans_eq (by ring))
  · push Not at hwin
    have hy_sq : k / 4 ≤ y ^ 2 := by
      have h1 : (Real.sqrt k / 2) ^ 2 ≤ |y| ^ 2 := pow_le_pow_left₀ (by positivity) hwin.le 2
      rwa [div_pow, Real.sq_sqrt hk0.le, sq_abs, show (2 : ℝ) ^ 2 = 4 by norm_num] at h1
    have hdecay : Real.exp (-y ^ 2 / 8) ≤ 8 / Real.sqrt k := by
      have h1 : Real.exp (-y ^ 2 / 8) ≤ Real.exp (-(1 / 32 : ℝ) * k) :=
        Real.exp_le_exp.mpr (by linarith)
      have h2 := pow_mul_exp_neg_le hk0.le (c := 1 / 32) (by norm_num) 1
      rw [pow_one, pow_one, Nat.cast_one, show (1 : ℝ) / (1 / 32) = 32 by norm_num] at h2
      have h3 : 32 / k ≤ 8 / Real.sqrt k := by
        rw [div_le_div_iff₀ hk0 hsk0]; nlinarith [Real.mul_self_sqrt hk0.le, hsk]
      exact h1.trans (((le_div_iff₀' hk0).mpr h2).trans h3)
    have hexp_s : Real.exp (-y ^ 2 / 4) ≤ (8 / Real.sqrt k) * Real.exp (-y ^ 2 / 8) := by
      rw [show -y ^ 2 / 4 = -y ^ 2 / 8 + -y ^ 2 / 8 by ring, Real.exp_add]
      exact mul_le_mul_of_nonneg_right hdecay (Real.exp_pos _).le
    have hm : 0 ≤ (1 + |y| + |y| ^ 3) * Real.exp (-y ^ 2 / 8) / Real.sqrt k := by positivity
    exact (abs_sub _ _).trans ((add_le_add (hfR_q y) (hgR_q y)).trans
      (((by ring : _ = 10 * (1 + |y| + |y| ^ 3) * Real.exp (-y ^ 2 / 4)).le.trans
        (mul_le_mul_of_nonneg_left hexp_s (by positivity))).trans
        ((by ring : _ = 80 * ((1 + |y| + |y| ^ 3) * Real.exp (-y ^ 2 / 8) / Real.sqrt k)).le.trans
          ((mul_le_mul_of_nonneg_right (by norm_num : (80 : ℝ) ≤ 320) hm).trans_eq (by ring)))))

private lemma gamma_stirling_ratio_eq {k : ℝ} (hk0 : 0 < k) :
    Real.Gamma (k + 1) / (k ^ k * Real.exp (-k) * Real.sqrt k) =
      ∫ y in Set.Ioi (-Real.sqrt k), 2 * (1 + y / Real.sqrt k) * Real.exp (saddlePsi k y) := by
  have hsk0 : 0 < Real.sqrt k := Real.sqrt_pos.mpr hk0
  have hG : Real.Gamma (k + 1) = ∫ u in Set.Ioi 0, Real.exp (-u) * u ^ k := by
    simpa [add_sub_cancel_right] using Real.Gamma_eq_integral (by linarith : 0 < k + 1)
  rw [hG, setIntegral_Ioi_comp_add_sqrt_sq k, div_eq_inv_mul, ← MeasureTheory.integral_const_mul]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun y hy ↦ ?_
  simp only [smul_eq_mul]; rw [exp_saddlePsi_eq hk0 hy]
  field_simp [(Real.rpow_pos_of_pos hk0 k).ne', (Real.exp_pos (-k)).ne', hsk0.ne']

/-- **Stirling–Laplace Ratio Approximation**: for all `k ≥ 16`,
`|Γ(k + 1) / (k^k e^{-k} √k) - √(2π)| ≤ C / √k`. -/
theorem gamma_stirling_ratio_approx {k : ℝ} (hk : 16 ≤ k) :
    |Real.Gamma (k + 1) / (k ^ k * Real.exp (-k) * Real.sqrt k) - Real.sqrt (2 * Real.pi)| ≤
      (320 * ∫ y : ℝ, (1 + |y| + |y| ^ 3) * Real.exp (-y ^ 2 / 8)) / Real.sqrt k := by
  have h0 := saddle_y_integral_approx (a := 0) (k := k) (β := 0) (by norm_num) hk
  have hint_eq : (∫ y in Set.Ioi (-Real.sqrt k),
      ((2 * (1 + 0 * (y / Real.sqrt k)) * (1 + y / Real.sqrt k) *
        Real.exp (saddlePsi k y) : ℝ) : ℂ) * Complex.exp (Complex.I * ((0 : ℝ) : ℂ) * (y : ℂ))) =
      ((Real.Gamma (k + 1) / (k ^ k * Real.exp (-k) * Real.sqrt k) : ℝ) : ℂ) := by
    rw [show (∫ y in Set.Ioi (-Real.sqrt k),
        ((2 * (1 + 0 * (y / Real.sqrt k)) * (1 + y / Real.sqrt k) *
          Real.exp (saddlePsi k y) : ℝ) : ℂ) * Complex.exp (Complex.I * ((0 : ℝ) : ℂ) * (y : ℂ))) =
        ∫ y in Set.Ioi (-Real.sqrt k),
          ((2 * (1 + y / Real.sqrt k) * Real.exp (saddlePsi k y) : ℝ) : ℂ) from
      MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ by simp,
      integral_complex_ofReal, gamma_stirling_ratio_eq (by linarith)]
  simpa only [hint_eq, neg_zero, zero_pow two_ne_zero, zero_div, Real.exp_zero, mul_one,
    ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] using h0

private lemma exp_neg_one_le_gamma_stirling_ratio {k : ℝ} (hk : 1 ≤ k) :
    Real.exp (-1) ≤ Real.Gamma (k + 1) / (k ^ k * Real.exp (-k) * Real.sqrt k) := by
  have hk0 : 0 < k := by linarith
  have hsk1 : 1 ≤ Real.sqrt k := Real.sqrt_one.symm.trans_le (Real.sqrt_le_sqrt hk)
  have hsk0 : 0 < Real.sqrt k := by linarith
  have hint_full : IntegrableOn
      (fun y ↦ 2 * (1 + y / Real.sqrt k) * Real.exp (saddlePsi k y)) (Set.Ioi (-Real.sqrt k)) := by
    refine integrable_saddle_majorant.restrict.const_mul 4 |>.mono'
      (Measurable.aestronglyMeasurable
        ((by fun_prop : Measurable fun y ↦ 2 * (1 + y / Real.sqrt k)).mul
          (Real.continuous_exp.measurable.comp (measurable_saddlePsi k)))) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos zero_lt_two, abs_of_pos (Real.exp_pos _)]
    have h1 : |1 + y / Real.sqrt k| ≤ 1 + |y| := (abs_add_le _ _).trans (by
      rw [abs_one, abs_div, abs_of_pos hsk0]; linarith [div_le_self (abs_nonneg y) hsk1])
    have hlin : 2 * (1 + |y|) ≤ 4 * (1 + |y| + |y| ^ 3) := by
      linarith [abs_nonneg y, pow_nonneg (abs_nonneg y) 3]
    exact (mul_le_mul ((mul_le_mul_of_nonneg_left h1 zero_le_two).trans hlin)
      (Real.exp_le_exp.mpr ((saddlePsi_le_neg_half_sq hk0 hy).trans
        (by nlinarith [sq_nonneg y] : -y ^ 2 / 2 ≤ -y ^ 2 / 8)))
      (Real.exp_pos _).le (by positivity)).trans_eq (by ring)
  have hsub : Set.Ioc (0 : ℝ) (1 / 2) ⊆ Set.Ioi (-Real.sqrt k) := fun y hy ↦
    Set.mem_Ioi.mpr (lt_trans (neg_lt_zero.mpr hsk0) hy.1)
  rw [gamma_stirling_ratio_eq hk0]
  refine le_trans ?_ (MeasureTheory.setIntegral_mono_set hint_full ?_ (Eventually.of_forall hsub))
  · rw [show Real.exp (-1) = ∫ _ in Set.Ioc (0 : ℝ) (1 / 2), 2 * Real.exp (-1) by
      rw [MeasureTheory.setIntegral_const, Real.volume_real_Ioc_of_le (by norm_num), smul_eq_mul]
      ring]
    refine MeasureTheory.setIntegral_mono_on (integrableOn_const (hs := measure_Ioc_lt_top.ne))
      (hint_full.mono_set hsub) measurableSet_Ioc fun y hy ↦ ?_
    have hz : |y / Real.sqrt k| ≤ 1 / 2 := by
      rw [abs_div, abs_of_pos hsk0, abs_of_pos hy.1]
      exact (div_le_iff₀ hsk0).mpr (by nlinarith [hy.2, hsk1])
    have hquad := (abs_le.mp (abs_log_one_add_quad_le hz)).1
    have hpsi_eq : saddlePsi k y =
        2 * k * (Real.log (1 + y / Real.sqrt k) - y / Real.sqrt k + (y / Real.sqrt k) ^ 2 / 2) -
          2 * y ^ 2 := by
      dsimp only [saddlePsi]; rw [div_pow, Real.sq_sqrt hk0.le]
      field_simp [hsk0.ne']; linear_combination -2 * y * Real.sq_sqrt hk0.le
    have hcube : k * (y / Real.sqrt k) ^ 3 ≤ 1 / 8 := by
      rw [div_pow, pow_succ (Real.sqrt k) 2, Real.sq_sqrt hk0.le,
        show k * (y ^ 3 / (k * Real.sqrt k)) = y ^ 3 / Real.sqrt k by
          field_simp [hk0.ne', hsk0.ne']]
      exact (div_le_self (pow_nonneg hy.1.le 3) hsk1).trans (by nlinarith [hy.1, hy.2])
    have hpsi_ge : -1 ≤ saddlePsi k y := by
      have h2k : -(2 * k * |y / Real.sqrt k| ^ 3) ≤
          2 * k * (Real.log (1 + y / Real.sqrt k) - y / Real.sqrt k + (y / Real.sqrt k) ^ 2 / 2) :=
        by nlinarith [mul_le_mul_of_nonneg_left hquad (by positivity : 0 ≤ 2 * k)]
      rw [abs_div, abs_of_pos hsk0, abs_of_pos hy.1] at h2k; nlinarith [hy.1, hy.2]
    exact mul_le_mul (by linarith [div_nonneg hy.1.le hsk0.le]) (Real.exp_le_exp.mpr hpsi_ge)
      (Real.exp_pos _).le (by linarith [div_nonneg hy.1.le hsk0.le])
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    have h1y : 0 ≤ 1 + y / Real.sqrt k := by
      rw [show 1 + y / Real.sqrt k = (Real.sqrt k + y) / Real.sqrt k by field_simp [hsk0.ne']]
      exact div_nonneg (by linarith [Set.mem_Ioi.mp hy]) hsk0.le
    exact mul_nonneg (mul_nonneg zero_le_two h1y) (Real.exp_pos _).le

private lemma gamma_osc_change_of_var_base {k : ℝ} (hk_pos : 0 < k) (β : ℝ) :
    let D := k ^ k * Real.exp (-k) * Real.sqrt k
    (∫ u in Set.Ioi (0 : ℝ), ((Real.exp (-u) * u ^ k * Real.sqrt u : ℝ) : ℂ) *
        Complex.exp (Complex.I * (β : ℂ) * (Real.sqrt u : ℂ))) =
    ((D * Real.sqrt k : ℝ) : ℂ) * Complex.exp (Complex.I * (β : ℂ) * (Real.sqrt k : ℂ)) *
      ∫ y in Set.Ioi (-Real.sqrt k),
        ((2 * (1 + y / Real.sqrt k) ^ 2 * Real.exp (saddlePsi k y) : ℝ) : ℂ) *
          Complex.exp (Complex.I * (β : ℂ) * (y : ℂ)) := by
  intro D; have hsk_pos : 0 < Real.sqrt k := Real.sqrt_pos.mpr hk_pos
  rw [setIntegral_Ioi_comp_add_sqrt_sq k, ← MeasureTheory.integral_const_mul]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun y hy ↦ ?_
  have hsy : 0 < Real.sqrt k + y := by linarith [Set.mem_Ioi.mp hy]
  have hexp_add : Complex.exp (Complex.I * (β : ℂ) * ((Real.sqrt k + y : ℝ) : ℂ)) =
      Complex.exp (Complex.I * (β : ℂ) * (Real.sqrt k : ℂ)) *
        Complex.exp (Complex.I * (β : ℂ) * (y : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [Complex.real_smul, Real.sqrt_sq hsy.le, exp_saddlePsi_eq hk_pos hy, hexp_add,
    show Real.sqrt k + y = Real.sqrt k * (1 + y / Real.sqrt k) by field_simp [hsk_pos.ne']]
  dsimp only [D]; push_cast; ring

/-- **Oscillatory Gamma–Laplace Saddle Approximation**: uniformly for all `k > 0` and all
frequencies `β : ℝ`,
`‖(Γ(k + 1))⁻¹ ∫₀^∞ e^{-u} u^k √u e^{i β √u} du - √k e^{-β²/8} e^{i β √k}‖ ≤ C`. -/
theorem gamma_oscillatory_saddle_approx :
    ∃ C > 0, ∀ {k : ℝ}, 0 < k → ∀ β : ℝ,
      ‖((Real.Gamma (k + 1))⁻¹ : ℂ) *
          (∫ u in Set.Ioi (0 : ℝ),
            ((Real.exp (-u) * u ^ k * Real.sqrt u : ℝ) : ℂ) *
              Complex.exp (Complex.I * (β : ℂ) * (Real.sqrt u : ℂ))) -
        ((Real.sqrt k * Real.exp (-β ^ 2 / 8) : ℝ) : ℂ) *
          Complex.exp (Complex.I * (β : ℂ) * (Real.sqrt k : ℂ))‖ ≤ C := by
  set M_int : ℝ := ∫ y : ℝ, (1 + |y| + |y| ^ 3) * Real.exp (-y ^ 2 / 8)
  have hM_nn : 0 ≤ M_int := integral_nonneg fun _ ↦ mul_nonneg (by positivity) (Real.exp_pos _).le
  set C_err : ℝ := 320 * M_int
  set C_hi : ℝ := Real.exp 1 * (C_err + Real.exp 1 * C_err) + 1
  refine ⟨max 22 C_hi, by positivity, fun {k} hk_pos β ↦ ?_⟩
  rcases lt_or_ge k 16 with hk_lt | hk_ge
  · have hGpos : 0 < Real.Gamma (k + 1) := Real.Gamma_pos_of_pos (by linarith)
    have hI0 : IntegrableOn (fun u : ℝ ↦ Real.exp (-u) * u ^ k) (Set.Ioi 0) := by
      simpa [add_sub_cancel_right] using Real.GammaIntegral_convergent (s := k + 1) (by linarith)
    have hI1 : IntegrableOn (fun u : ℝ ↦ Real.exp (-u) * u ^ (k + 1)) (Set.Ioi 0) := by
      simpa [show k + 2 - 1 = k + 1 by ring] using
        Real.GammaIntegral_convergent (s := k + 2) (by linarith)
    have hI_sum : IntegrableOn (fun u : ℝ ↦ Real.exp (-u) * u ^ k * (1 + u)) (Set.Ioi 0) :=
      (hI0.add hI1).congr_fun (fun u hu ↦ by
        simp only [Pi.add_apply]; rw [Real.rpow_add (Set.mem_Ioi.mp hu), Real.rpow_one]; ring)
        measurableSet_Ioi
    have hint_le : ‖∫ u in Set.Ioi (0 : ℝ), ((Real.exp (-u) * u ^ k * Real.sqrt u : ℝ) : ℂ) *
          Complex.exp (Complex.I * (β : ℂ) * (Real.sqrt u : ℂ))‖ ≤
        Real.Gamma (k + 1) + Real.Gamma (k + 2) := by
      refine (norm_integral_le_of_norm_le hI_sum
        (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu ↦ ?_)).trans_eq ?_
      · rw [norm_mul, norm_cexp_I_mul_two, mul_one, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (mul_nonneg (mul_nonneg (Real.exp_pos _).le
            (Real.rpow_nonneg (Set.mem_Ioi.mp hu).le k)) (Real.sqrt_nonneg u))]
        have hsq_le : Real.sqrt u ≤ 1 + u := by
          rcases le_or_gt u 1 with hu1 | hu1
          · linarith [Real.sqrt_le_one.mpr hu1, Set.mem_Ioi.mp hu]
          · linarith [(Real.sqrt_le_sqrt (by nlinarith : u ≤ u ^ 2)).trans_eq
              (Real.sqrt_sq (Set.mem_Ioi.mp hu).le)]
        exact mul_le_mul_of_nonneg_left hsq_le
          (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (Set.mem_Ioi.mp hu).le k))
      · rw [show ∫ u in Set.Ioi (0 : ℝ), Real.exp (-u) * u ^ k * (1 + u) =
            ∫ u in Set.Ioi (0 : ℝ), (Real.exp (-u) * u ^ k + Real.exp (-u) * u ^ (k + 1)) from
              setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ by
                rw [Real.rpow_add (Set.mem_Ioi.mp hu), Real.rpow_one]; ring,
          integral_add hI0 hI1, show ∫ u in Set.Ioi 0, Real.exp (-u) * u ^ k = Real.Gamma (k + 1) by
            simpa [add_sub_cancel_right] using
              (Real.Gamma_eq_integral (by linarith : 0 < k + 1)).symm,
          show ∫ u in Set.Ioi 0, Real.exp (-u) * u ^ (k + 1) = Real.Gamma (k + 2) by
            simpa [show k + 2 - 1 = k + 1 by ring] using
              (Real.Gamma_eq_integral (by linarith : 0 < k + 2)).symm]
    have hterm1 : ‖((Real.Gamma (k + 1))⁻¹ : ℂ) *
        (∫ u in Set.Ioi (0 : ℝ), ((Real.exp (-u) * u ^ k * Real.sqrt u : ℝ) : ℂ) *
          Complex.exp (Complex.I * (β : ℂ) * (Real.sqrt u : ℂ)))‖ ≤ 18 := by
      rw [← Complex.ofReal_inv, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hGpos)]
      have hG2 : Real.Gamma (k + 2) = (k + 1) * Real.Gamma (k + 1) := by
        simpa [show k + 1 + 1 = k + 2 by ring] using Real.Gamma_add_one (by linarith : k + 1 ≠ 0)
      exact ((mul_le_mul_of_nonneg_left (hG2 ▸ hint_le) (by positivity)).trans_eq
        (by field_simp [hGpos.ne'] :
          (Real.Gamma (k + 1))⁻¹ * (Real.Gamma (k + 1) + (k + 1) * Real.Gamma (k + 1)) =
            1 + (k + 1))).trans (by linarith)
    have hterm2 : ‖((Real.sqrt k * Real.exp (-β ^ 2 / 8) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (β : ℂ) * (Real.sqrt k : ℂ))‖ ≤ 4 := by
      rw [norm_mul, norm_cexp_I_mul_two, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (mul_pos (Real.sqrt_pos.mpr hk_pos) (Real.exp_pos _))]
      have hsk4 : Real.sqrt k ≤ 4 := (Real.sqrt_le_sqrt hk_lt.le).trans_eq
        (by rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)])
      exact (mul_le_mul hsk4 (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg β]))
        (Real.exp_pos _).le (by norm_num)).trans_eq (mul_one 4)
    exact ((norm_sub_le _ _).trans (add_le_add hterm1 hterm2)).trans
      (by linarith [le_max_left (22 : ℝ) C_hi])
  · have hsk_pos : 0 < Real.sqrt k := Real.sqrt_pos.mpr hk_pos
    set D : ℝ := k ^ k * Real.exp (-k) * Real.sqrt k
    have hD_pos : 0 < D :=
      mul_pos (mul_pos (Real.rpow_pos_of_pos hk_pos k) (Real.exp_pos _)) hsk_pos
    set γ_k : ℝ := Real.Gamma (k + 1) / D
    have hγ_err := gamma_stirling_ratio_approx hk_ge
    have hγ_ge : Real.exp (-1) ≤ γ_k := exp_neg_one_le_gamma_stirling_ratio (by linarith)
    have hγ_pos : 0 < γ_k := (Real.exp_pos _).trans_le hγ_ge
    have hγ_inv : γ_k⁻¹ ≤ Real.exp 1 :=
      (inv_anti₀ (Real.exp_pos _) hγ_ge).trans_eq (by rw [← Real.exp_neg, neg_neg])
    let Iy : ℂ := ∫ y in Set.Ioi (-Real.sqrt k),
      ((2 * (1 + y / Real.sqrt k) ^ 2 * Real.exp (saddlePsi k y) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (β : ℂ) * (y : ℂ))
    have hIy_err : ‖Iy - ((Real.sqrt (2 * Real.pi) * Real.exp (-β ^ 2 / 8) : ℝ) : ℂ)‖ ≤
        C_err / Real.sqrt k := by
      have hap := saddle_y_integral_approx (a := 1) (k := k) (β := β) (by norm_num) hk_ge
      rwa [show Iy = ∫ y in Set.Ioi (-Real.sqrt k),
        ((2 * (1 + 1 * (y / Real.sqrt k)) * (1 + y / Real.sqrt k) *
          Real.exp (saddlePsi k y) : ℝ) : ℂ) * Complex.exp (Complex.I * (β : ℂ) * (y : ℂ)) by
        dsimp only [Iy]; congr 1 with y; congr 2; ring]
    have hGamma_D : ((Real.Gamma (k + 1))⁻¹ : ℂ) * ((D * Real.sqrt k : ℝ) : ℂ) =
        ((Real.sqrt k / γ_k : ℝ) : ℂ) := by
      have hGp : (Real.Gamma (k + 1) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.Gamma_pos_of_pos (by linarith)).ne'
      dsimp only [γ_k]; push_cast; field_simp [hGp, Complex.ofReal_ne_zero.mpr hD_pos.ne']
    rw [gamma_osc_change_of_var_base hk_pos β, ← mul_assoc, ← mul_assoc, hGamma_D]
    set P_osc : ℂ := Complex.exp (Complex.I * (β : ℂ) * (Real.sqrt k : ℂ))
    have halg : ((Real.sqrt k / γ_k : ℝ) : ℂ) * P_osc * Iy -
        ((Real.sqrt k * Real.exp (-β ^ 2 / 8) : ℝ) : ℂ) * P_osc =
        ((Real.sqrt k / γ_k : ℝ) : ℂ) * P_osc *
          ((Iy - ((Real.sqrt (2 * Real.pi) * Real.exp (-β ^ 2 / 8) : ℝ) : ℂ)) +
            (((Real.sqrt (2 * Real.pi) - γ_k) * Real.exp (-β ^ 2 / 8) : ℝ) : ℂ)) := by
      have hγc : (γ_k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hγ_pos.ne'
      push_cast; field_simp [hγc]; ring
    rw [halg, norm_mul, norm_mul, show ‖P_osc‖ = 1 from norm_cexp_I_mul_two _ _, mul_one,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (div_pos hsk_pos hγ_pos)]
    have hsum_err : ‖(Iy - ((Real.sqrt (2 * Real.pi) * Real.exp (-β ^ 2 / 8) : ℝ) : ℂ)) +
        (((Real.sqrt (2 * Real.pi) - γ_k) * Real.exp (-β ^ 2 / 8) : ℝ) : ℂ)‖ ≤
        2 * C_err / Real.sqrt k := by
      refine (norm_add_le _ _).trans ?_
      rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_sub_comm, abs_of_pos (Real.exp_pos _)]
      exact (add_le_add hIy_err ((mul_le_mul hγ_err (Real.exp_le_one_iff.mpr
        (by nlinarith [sq_nonneg β])) (Real.exp_pos _).le (by positivity)).trans_eq
        (mul_one _))).trans_eq (by ring)
    have hsk_div : Real.sqrt k / γ_k ≤ Real.exp 1 * Real.sqrt k := by
      rw [div_eq_mul_inv, mul_comm]; exact mul_le_mul_of_nonneg_right hγ_inv hsk_pos.le
    have hC_hi : 2 * Real.exp 1 * C_err ≤ C_hi := by
      have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have hCerr_nn : 0 ≤ C_err := by dsimp only [C_err]; positivity
      dsimp only [C_hi]; nlinarith [mul_le_mul_of_nonneg_right he1 hCerr_nn, Real.exp_pos 1]
    exact (mul_le_mul hsk_div hsum_err (norm_nonneg _) (by positivity)).trans
      ((by field_simp [hsk_pos.ne'] :
          Real.exp 1 * Real.sqrt k * (2 * C_err / Real.sqrt k) = 2 * Real.exp 1 * C_err).le.trans
        (hC_hi.trans (le_max_right _ _)))

/-- **1D `N`-fold Nonstationary-Phase Integration-by-Parts Bound**: for any `N : ℕ`, `A > 0`,
and `C^N` function `h : ℝ → ℝ` supported inside `{y | |y| ≤ r}` for some `r < A`,
`‖∫ y in (-A)..A, h(y) exp(i β y) dy‖ ≤ (∫ y in (-A)..A, |h^(N)(y)| dy) / |β|^N`
for all `β ≠ 0`. -/
theorem norm_intervalIntegral_mul_cexp_le_of_iteratedDeriv (N : ℕ) :
    ∀ {h : ℝ → ℝ} {r A : ℝ}, r < A → ContDiff ℝ N h →
      (∀ y : ℝ, r < |y| → h y = 0) → ∀ {β : ℝ}, β ≠ 0 →
        ‖∫ y in (-A)..A, ((h y : ℝ) : ℂ) * Complex.exp (Complex.I * (β : ℂ) * (y : ℂ))‖ ≤
          (∫ y in (-A)..A, |iteratedDeriv N h y|) / |β| ^ N := by
  induction N with
  | zero =>
    intro h r A hr hh hsupp β _
    simp only [iteratedDeriv_zero, pow_zero, div_one]
    rcases le_or_gt A 0 with hA0 | hA
    · simp [fun y ↦ hsupp y (by linarith [abs_nonneg y])]
    · refine intervalIntegral.norm_integral_le_of_norm_le (by linarith)
        (Eventually.of_forall fun y _ ↦ ?_) (hh.continuous.abs.intervalIntegrable _ _)
      rw [norm_mul, norm_cexp_I_mul_two, mul_one, Complex.norm_real, Real.norm_eq_abs]
  | succ N ih =>
    intro h r A hr hh hsupp β hβ
    rcases le_or_gt A 0 with hA0 | hA
    · have h_zero : ∀ y, h y = 0 := fun y ↦ hsupp y (by linarith [abs_nonneg y])
      have hd_zero : ∀ y, iteratedDeriv (N + 1) h y = 0 := fun y ↦ by
        rw [show h = (0 : ℝ → ℝ) from funext h_zero, iteratedDeriv_const_zero]
      simp [h_zero, hd_zero]
    have hh1 : ContDiff ℝ 1 h := hh.of_le (by exact_mod_cast Nat.le_add_left 1 N)
    have hdh : ContDiff ℝ N (deriv h) :=
      (contDiff_succ_iff_deriv.mp (by exact_mod_cast hh : ContDiff ℝ (N + 1) h)).2.2
    have hdh_supp : ∀ y : ℝ, r < |y| → deriv h y = 0 := fun y hy ↦ by
      simpa using (Filter.eventuallyEq_of_mem
        ((isOpen_lt continuous_const continuous_abs).mem_nhds hy) fun z hz ↦ hsupp z hz).deriv_eq
    have hβc : Complex.I * (β : ℂ) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hβ)
    let u : ℝ → ℂ := fun y ↦ ((h y : ℝ) : ℂ); let u' : ℝ → ℂ := fun y ↦ ((deriv h y : ℝ) : ℂ)
    let v : ℝ → ℂ := fun y ↦ (Complex.I * (β : ℂ))⁻¹ * Complex.exp (Complex.I * (β : ℂ) * (y : ℂ))
    let v' : ℝ → ℂ := fun y ↦ Complex.exp (Complex.I * (β : ℂ) * (y : ℂ))
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (fun y _ ↦ (hh1.differentiable one_ne_zero y).hasDerivAt.ofReal_comp :
        ∀ y ∈ Set.uIcc (-A) A, HasDerivAt u (u' y) y)
      (fun y _ ↦ ((((hasDerivAt_id' y).ofReal_comp.const_mul
          (Complex.I * (β : ℂ))).congr_deriv
          (by simp : Complex.I * (β : ℂ) * ((1 : ℝ) : ℂ) = Complex.I * (β : ℂ))).cexp.const_mul
          (Complex.I * (β : ℂ))⁻¹).congr_deriv
        (by dsimp only [v']; rw [mul_comm (Complex.exp _), inv_mul_cancel_left₀ hβc]) :
        ∀ y ∈ Set.uIcc (-A) A, HasDerivAt v (v' y) y)
      ((Complex.continuous_ofReal.comp (hh1.continuous_deriv le_rfl)).intervalIntegrable _ _)
      ((by fun_prop : Continuous v').intervalIntegrable _ _)
    rw [show (h A : ℂ) = 0 by simp [hsupp A (by rw [abs_of_pos hA]; exact hr)],
      show (h (-A) : ℂ) = 0 by simp [hsupp (-A) (by rw [abs_neg, abs_of_pos hA]; exact hr)],
      zero_mul, zero_mul, sub_zero, zero_sub,
      show (∫ y in (-A)..A, ((deriv h y : ℝ) : ℂ) *
          ((Complex.I * (β : ℂ))⁻¹ * Complex.exp (Complex.I * (β : ℂ) * (y : ℂ)))) =
        (Complex.I * (β : ℂ))⁻¹ * ∫ y in (-A)..A, ((deriv h y : ℝ) : ℂ) * v' y by
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun y _ ↦ by dsimp only [v']; ring] at hibp
    change ‖∫ y in (-A)..A, u y * v' y‖ ≤ _
    rw [show (∫ y in (-A)..A, u y * v' y) =
        -((Complex.I * (β : ℂ))⁻¹ * ∫ y in (-A)..A, ((deriv h y : ℝ) : ℂ) * v' y) from hibp,
      norm_neg, norm_mul, norm_inv, norm_mul, Complex.norm_I, one_mul,
      Complex.norm_real, Real.norm_eq_abs]
    have hstep := ih hr hdh hdh_supp hβ
    rw [show (fun y ↦ |iteratedDeriv N (deriv h) y|) = fun y ↦ |iteratedDeriv (N + 1) h y| by
      ext y; rw [iteratedDeriv_succ']] at hstep
    exact (mul_le_mul_of_nonneg_left hstep (inv_nonneg.mpr (abs_nonneg β))).trans_eq
      (by rw [pow_succ']; ring)

private noncomputable def saddlePhi (k y : ℝ) : ℝ :=
  2 * (k + 1) * Real.log (1 + y / Real.sqrt k) - 2 * Real.sqrt k * y - y ^ 2

private lemma exp_saddlePhi_eq {k z : ℝ} (hk : 0 < k) (hz : -Real.sqrt k < z) :
    (1 + z / Real.sqrt k) ^ 2 * Real.exp (saddlePsi k z) = Real.exp (saddlePhi k z) := by
  have hsk : 0 < Real.sqrt k := Real.sqrt_pos.mpr hk
  have h1z : 0 < 1 + z / Real.sqrt k := by
    rw [show 1 + z / Real.sqrt k = (Real.sqrt k + z) / Real.sqrt k by field_simp [hsk.ne']]
    exact div_pos (by linarith) hsk
  set u := 1 + z / Real.sqrt k
  conv_lhs => rw [← Real.exp_log h1z, sq, ← Real.exp_add, ← Real.exp_add]
  congr 1; dsimp only [u, saddlePsi, saddlePhi]; ring

private lemma iteratedDeriv_inv_add_sqrt {k : ℝ} (m : ℕ) {y : ℝ} (hy : -Real.sqrt k < y) :
    iteratedDeriv m (fun x ↦ (Real.sqrt k + x)⁻¹) y =
      (-1 : ℝ) ^ m * (m.factorial : ℝ) * (Real.sqrt k + y)⁻¹ ^ (m + 1) := by
  induction m generalizing y with
  | zero => simp
  | succ m ih =>
    rw [iteratedDeriv_succ]
    have hev : iteratedDeriv m (fun x ↦ (Real.sqrt k + x)⁻¹) =ᶠ[𝓝 y]
        fun x ↦ (-1 : ℝ) ^ m * (m.factorial : ℝ) * (Real.sqrt k + x)⁻¹ ^ (m + 1) :=
      Filter.eventuallyEq_of_mem (Ioi_mem_nhds hy) fun _ hx ↦ ih hx
    rw [hev.deriv_eq]
    have h1 : HasDerivAt (fun x ↦ (Real.sqrt k + x)⁻¹) (-(Real.sqrt k + y)⁻¹ ^ 2) y :=
      (((hasDerivAt_id' y).const_add (Real.sqrt k)).inv (by linarith)).congr_deriv
        (by rw [neg_div, one_div, inv_pow])
    refine (((h1.pow (m + 1)).const_mul ((-1 : ℝ) ^ m * (m.factorial : ℝ))).congr_deriv ?_).deriv
    rw [Nat.factorial_succ]; push_cast; ring

private lemma deriv_saddlePhi_eventuallyEq {k y : ℝ} (hk : 0 < k) (hy : -Real.sqrt k < y) :
    deriv (saddlePhi k) =ᶠ[𝓝 y]
      fun x ↦ 2 * (k + 1) * (Real.sqrt k + x)⁻¹ - 2 * Real.sqrt k - 2 * x := by
  have hsk0 : 0 < Real.sqrt k := Real.sqrt_pos.mpr hk
  filter_upwards [Ioi_mem_nhds hy] with x hx
  have hsx : 0 < Real.sqrt k + x := by linarith [Set.mem_Ioi.mp hx]
  have h1x : 1 + x / Real.sqrt k ≠ 0 :=
    (show 1 + x / Real.sqrt k = (Real.sqrt k + x) / Real.sqrt k by field_simp [hsk0.ne']) ▸
      (div_pos hsx hsk0).ne'
  refine ((((((hasDerivAt_id' x).div_const (Real.sqrt k)).const_add 1).log h1x).const_mul
    (2 * (k + 1))).fun_sub ((hasDerivAt_id' x).const_mul (2 * Real.sqrt k)) |>.fun_sub
    (hasDerivAt_pow 2 x) |>.congr_deriv ?_).deriv
  field_simp [hsk0.ne', hsx.ne']; ring

private lemma abs_iteratedDeriv_deriv_saddlePhi_le {k L : ℝ} (hk : 16 ≤ k) (hL1 : 1 ≤ L)
    (hLk : 2 * L ≤ Real.sqrt k / 2) (i : ℕ) {y : ℝ} (hy : |y| ≤ 2 * L) :
    |iteratedDeriv i (deriv (saddlePhi k)) y| ≤ (20 * (i + 1).factorial : ℝ) * L ^ (i + 1) := by
  have hk0 : 0 < k := by linarith
  have hsk4 : 4 ≤ Real.sqrt k :=
    (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)).symm.trans_le (Real.sqrt_le_sqrt (by linarith))
  have hsk0 : 0 < Real.sqrt k := by linarith
  have hy_lo : Real.sqrt k / 2 ≤ Real.sqrt k + y := by linarith [(abs_le.mp hy).1]
  have hsy_pos : 0 < Real.sqrt k + y := by linarith
  rw [(deriv_saddlePhi_eventuallyEq hk0 (by linarith)).iteratedDeriv_eq i]
  have hL_pow : 1 ≤ L ^ (i + 1) := one_le_pow₀ hL1
  have hinv_le1 : (Real.sqrt k + y)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  rcases i with _ | i
  · simp only [iteratedDeriv_zero, Nat.zero_add, Nat.factorial_one, Nat.cast_one, mul_one, pow_one]
    have halg : 2 * (k + 1) * (Real.sqrt k + y)⁻¹ - 2 * Real.sqrt k - 2 * y =
        2 * (Real.sqrt k + y)⁻¹ - 2 * (Real.sqrt k * (Real.sqrt k + y)⁻¹) * y - 2 * y := by
      rw [show k + 1 = Real.sqrt k ^ 2 + 1 by rw [Real.sq_sqrt hk0.le]]
      field_simp [hsy_pos.ne']; ring
    have hrat : Real.sqrt k * (Real.sqrt k + y)⁻¹ ≤ 2 := (mul_inv_le_iff₀ hsy_pos).mpr (by linarith)
    rw [halg]; refine ((abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)).trans ?_
    simp only [abs_mul, abs_of_pos (zero_lt_two : (0 : ℝ) < 2), abs_of_pos hsk0,
      abs_of_pos (inv_pos.mpr hsy_pos)]
    nlinarith [hy, abs_nonneg y, hL1]
  · have hlin_cd : ContDiffAt ℝ (i + 1) (fun x ↦ 2 * Real.sqrt k + 2 * x) y := by fun_prop
    have hinv_cd : ContDiffAt ℝ (i + 1) (fun x ↦ 2 * (k + 1) * (Real.sqrt k + x)⁻¹) y :=
      contDiffAt_const.mul ((contDiffAt_const.add contDiffAt_fun_id).inv hsy_pos.ne')
    rw [show (fun x ↦ 2 * (k + 1) * (Real.sqrt k + x)⁻¹ - 2 * Real.sqrt k - 2 * x) =
        (fun x ↦ 2 * (k + 1) * (Real.sqrt k + x)⁻¹) - (fun x ↦ 2 * Real.sqrt k + 2 * x) by
        ext x; dsimp only [Pi.sub_apply]; ring,
      iteratedDeriv_sub hinv_cd hlin_cd, iteratedDeriv_const_mul_field,
      iteratedDeriv_inv_add_sqrt (i + 1) (by linarith)]
    have hlin_id : |iteratedDeriv (i + 1) (fun x ↦ 2 * Real.sqrt k + 2 * x) y| ≤ 2 := by
      rw [iteratedDeriv_const_add (Nat.succ_pos i), iteratedDeriv_const_mul_field,
        iteratedDeriv_fun_id]
      rcases i with _ | i <;> simp
    have hk_inv2 : (k + 1) * (Real.sqrt k + y)⁻¹ ^ 2 ≤ 5 := by
      have hp := pow_le_pow_left₀ (by positivity) hy_lo 2
      rw [div_pow, Real.sq_sqrt hk0.le, show (2 : ℝ) ^ 2 = 4 by norm_num] at hp
      rw [inv_pow]; exact (mul_inv_le_iff₀ (sq_pos_of_pos hsy_pos)).mpr (by linarith)
    have hterm1 : |2 * (k + 1) * ((-1 : ℝ) ^ (i + 1) * ((i + 1).factorial : ℝ) *
        (Real.sqrt k + y)⁻¹ ^ (i + 2))| ≤ 10 * ((i + 1).factorial : ℝ) := by
      rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos zero_lt_two,
        abs_of_pos (by linarith : 0 < k + 1), abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)),
        abs_of_pos (pow_pos (inv_pos.mpr hsy_pos) _), show (Real.sqrt k + y)⁻¹ ^ (i + 2) =
          (Real.sqrt k + y)⁻¹ ^ 2 * (Real.sqrt k + y)⁻¹ ^ i by ring]
      have hpow_i : (Real.sqrt k + y)⁻¹ ^ i ≤ 1 := pow_le_one₀ (inv_nonneg.mpr hsy_pos.le) hinv_le1
      exact ((by ring : 2 * (k + 1) * (((i + 1).factorial : ℝ) *
        ((Real.sqrt k + y)⁻¹ ^ 2 * (Real.sqrt k + y)⁻¹ ^ i)) =
        2 * ((i + 1).factorial : ℝ) * ((k + 1) * (Real.sqrt k + y)⁻¹ ^ 2) *
          (Real.sqrt k + y)⁻¹ ^ i).le.trans
        (mul_le_mul (mul_le_mul_of_nonneg_left hk_inv2 (by positivity)) hpow_i
          (pow_nonneg (inv_nonneg.mpr hsy_pos.le) i) (by positivity))).trans_eq (by ring)
    have hfac_le : ((i + 1).factorial : ℝ) ≤ ((i + 2).factorial : ℝ) :=
      Nat.cast_le.mpr (Nat.factorial_le (Nat.le_succ _))
    exact (abs_sub _ _).trans ((add_le_add hterm1 hlin_id).trans
      ((by linarith [(Nat.one_le_cast (α := ℝ)).mpr (Nat.factorial_pos (i + 2))] :
        10 * ((i + 1).factorial : ℝ) + 2 ≤ 20 * ((i + 2).factorial : ℝ) * 1).trans
        (mul_le_mul_of_nonneg_left hL_pow (by positivity))))

private lemma contDiffAt_saddlePhi {k z : ℝ} (hk : 0 < k) (hz : -Real.sqrt k < z) :
    ContDiffAt ℝ ∞ (saddlePhi k) z := by
  have hsk0 : 0 < Real.sqrt k := Real.sqrt_pos.mpr hk
  have h1z : 1 + z / Real.sqrt k ≠ 0 :=
    (show 1 + z / Real.sqrt k = (Real.sqrt k + z) / Real.sqrt k by field_simp [hsk0.ne']) ▸
      (div_pos (by linarith) hsk0).ne'
  exact ((contDiffAt_const.mul ((contDiffAt_const.add (contDiffAt_fun_id.div_const _)).log h1z)).sub
    (contDiffAt_const.mul contDiffAt_fun_id)).sub (contDiffAt_fun_id.pow 2)

private lemma exists_exp_saddlePhi_deriv_bound (m : ℕ) :
    ∃ C_E > 0, ∀ {k L : ℝ}, 16 ≤ k → 1 ≤ L → 2 * L ≤ Real.sqrt k / 2 →
      ∀ {y : ℝ}, |y| ≤ 2 * L →
        |iteratedDeriv m (fun x ↦ Real.exp (saddlePhi k x)) y| ≤ C_E * L ^ m := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rcases m with _ | m
    · refine ⟨4, by norm_num, fun {k L} hk _ hLk {y} hy ↦ ?_⟩
      simp only [iteratedDeriv_zero, pow_zero, mul_one]
      have hk0 : 0 < k := by linarith
      have hsk0 : 0 < Real.sqrt k := Real.sqrt_pos.mpr hk0
      have hy_lo : -Real.sqrt k < y := by linarith [(abs_le.mp hy).1]
      rw [abs_of_pos (Real.exp_pos _), ← exp_saddlePhi_eq hk0 hy_lo]
      have h1 : |1 + y / Real.sqrt k| ≤ 2 := (abs_add_le _ _).trans (by
        rw [abs_one, abs_div, abs_of_pos hsk0]
        linarith [(div_le_iff₀ hsk0).mpr (by linarith : |y| ≤ 1 * Real.sqrt k)])
      exact (mul_le_mul ((sq_abs _).symm.trans_le ((pow_le_pow_left₀ (abs_nonneg _) h1 2).trans_eq
        (by norm_num))) (Real.exp_le_one_iff.mpr ((saddlePsi_le_neg_half_sq hk0 hy_lo).trans
        (by nlinarith [sq_nonneg y]))) (Real.exp_pos _).le (by norm_num)).trans_eq (mul_one _)
    · choose C_sub hC_pos hC_bd using fun j (hj : j < m + 1) ↦ ih j hj
      let S : ℝ := ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * (20 * ((i + 1).factorial : ℝ)) *
        if h : m - i < m + 1 then C_sub (m - i) h else 0
      have hS_nn : 0 ≤ S := Finset.sum_nonneg fun i _ ↦
        mul_nonneg (by positivity) (by split_ifs with h; exacts [(hC_pos _ h).le, le_rfl])
      refine ⟨S + 1, by linarith, fun {k L} hk hL1 hLk {y} hy ↦ ?_⟩
      have hk0 : 0 < k := by linarith
      let E : ℝ → ℝ := fun x ↦ Real.exp (saddlePhi k x)
      have hy_lo : -Real.sqrt k < y := by linarith [(abs_le.mp hy).1]
      have hsy_pos : 0 < Real.sqrt k + y := by linarith
      have hdE_eq : deriv E =ᶠ[𝓝 y] (deriv (saddlePhi k) * E) := by
        filter_upwards [Ioi_mem_nhds hy_lo] with z hz
        simpa [E, mul_comm] using
          (((contDiffAt_saddlePhi hk0 hz).differentiableAt (by simp)).hasDerivAt.exp).deriv
      have hdphi_cd : ContDiffAt ℝ m (deriv (saddlePhi k)) y :=
        ((contDiffAt_const.mul ((contDiffAt_const.add contDiffAt_fun_id).inv hsy_pos.ne')).sub
          contDiffAt_const |>.sub (contDiffAt_const.mul contDiffAt_fun_id)).congr_of_eventuallyEq
          (deriv_saddlePhi_eventuallyEq hk0 hy_lo)
      have hE_cd : ContDiffAt ℝ m E y :=
        (Real.contDiff_exp.contDiffAt.comp y (contDiffAt_saddlePhi hk0 hy_lo)).of_le (by simp)
      rw [iteratedDeriv_succ', hdE_eq.iteratedDeriv_eq m, iteratedDeriv_mul hdphi_cd hE_cd]
      have hsum_le : ∑ i ∈ Finset.range (m + 1), |↑(m.choose i) *
          iteratedDeriv i (deriv (saddlePhi k)) y * iteratedDeriv (m - i) E y| ≤
          S * L ^ (m + 1) := by
        rw [Finset.sum_mul]; refine Finset.sum_le_sum fun i hi ↦ ?_
        have hi_le : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        have hlt : m - i < m + 1 := by omega
        rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg (m.choose i))]
        simp only [hlt, ↓reduceDIte]
        have hpow_eq : L ^ (i + 1) * L ^ (m - i) = L ^ (m + 1) := by
          rw [← pow_add, show i + 1 + (m - i) = m + 1 by omega]
        set c_i : ℝ := (m.choose i : ℝ) * (20 * ((i + 1).factorial : ℝ)) * C_sub (m - i) hlt
        exact (mul_le_mul (mul_le_mul_of_nonneg_left
          (abs_iteratedDeriv_deriv_saddlePhi_le hk hL1 hLk i hy) (Nat.cast_nonneg _))
          (hC_bd (m - i) hlt hk hL1 hLk hy) (abs_nonneg _) (by positivity)).trans_eq
          (by dsimp only [c_i]; linear_combination c_i * hpow_eq)
      exact (Finset.abs_sum_le_sum_abs _ _).trans
        (hsum_le.trans (by have := pow_pos (by linarith : 0 < L) (m + 1); nlinarith))

private noncomputable def unitBump12 : ContDiffBump (0 : ℝ) := ⟨1, 2, zero_lt_one, one_lt_two⟩

private noncomputable def saddleCut (k L y : ℝ) : ℝ :=
  (1 + y / Real.sqrt k) ^ 2 * Real.exp (saddlePsi k y) * unitBump12 (L⁻¹ * y)

private lemma unitBump12_eq_zero_of_two_mul_lt {L y : ℝ} (hL_pos : 0 < L) (hy : 2 * L < |y|) :
    unitBump12 (L⁻¹ * y) = 0 :=
  unitBump12.zero_of_le_dist (by
    rw [Real.dist_eq, sub_zero, abs_mul, abs_of_pos (inv_pos.mpr hL_pos)]
    exact le_of_lt ((lt_inv_mul_iff₀ hL_pos).mpr (by dsimp only [unitBump12]; linarith)))

private lemma exists_saddleCut_ibp_bound (N : ℕ) :
    ∃ K_cut > 0, ∀ {k L : ℝ}, 16 ≤ k → 1 ≤ L → 2 * L ≤ Real.sqrt k / 2 →
      ∀ {β : ℝ}, β ≠ 0 → ContDiff ℝ ∞ (saddleCut k L) ∧
        Integrable (fun y : ℝ ↦
          ((saddleCut k L y : ℝ) : ℂ) * Complex.exp (Complex.I * (β : ℂ) * (y : ℂ))) ∧
        ‖∫ y in (-3 * L)..(3 * L), ((saddleCut k L y : ℝ) : ℂ) *
          Complex.exp (Complex.I * (β : ℂ) * (y : ℂ))‖ ≤ K_cut * (L ^ (N + 1) / |β| ^ N) := by
  have hχ_bd : ∀ j : ℕ, ∃ B_j > 0, ∀ z : ℝ, |iteratedDeriv j unitBump12 z| ≤ B_j := fun j ↦ by
    obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℝ) 2).exists_bound_of_continuousOn
      ((unitBump12.contDiff (n := (j : ℕ∞))).continuous_iteratedDeriv j le_rfl).continuousOn
    refine ⟨max M 0 + 1, by positivity, fun z ↦ ?_⟩
    by_cases hz : z ∈ Metric.closedBall (0 : ℝ) 2
    · exact (Real.norm_eq_abs _ ▸ hM z hz).trans (by linarith [le_max_left M 0])
    · have hev : (unitBump12 : ℝ → ℝ) =ᶠ[𝓝 z] (0 : ℝ → ℝ) :=
        Filter.eventuallyEq_of_mem (Metric.isClosed_closedBall.isOpen_compl.mem_nhds hz)
          fun w hw ↦ unitBump12.zero_of_le_dist
            (le_of_not_ge (by simpa [unitBump12, Metric.mem_closedBall] using hw))
      rw [hev.iteratedDeriv_eq j, iteratedDeriv_const_zero, abs_zero]; positivity
  choose B_χ hBχ_pos hBχ using hχ_bd
  choose C_E hCE_pos hCE using fun j : ℕ ↦ exists_exp_saddlePhi_deriv_bound j
  set K_amp := ∑ m ∈ Finset.range (N + 1), (N.choose m : ℝ) * C_E m * B_χ (N - m)
  have hKamp_nn : 0 ≤ K_amp := Finset.sum_nonneg fun _ _ ↦
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hCE_pos _).le) (hBχ_pos _).le
  refine ⟨6 * (K_amp + 1), by positivity, fun {k L} hk_ge hL1 hLk {β} hβ ↦ ?_⟩
  have hL_pos : 0 < L := by linarith
  have hk_pos : 0 < k := by linarith
  have hsk_pos : 0 < Real.sqrt k := Real.sqrt_pos.mpr hk_pos
  let q_fn : ℝ → ℝ := fun y ↦ unitBump12 (L⁻¹ * y)
  have hh_cd : ContDiff ℝ ∞ (saddleCut k L) := by
    rw [contDiff_iff_contDiffAt]; intro y₀
    by_cases hy₀ : -3 * Real.sqrt k / 4 < y₀
    · refine ((Real.contDiff_exp.contDiffAt.comp y₀ (contDiffAt_saddlePhi hk_pos (by linarith))).mul
        ((unitBump12.contDiff (n := ⊤)).contDiffAt.comp y₀
          ((contDiffAt_const (c := L⁻¹)).mul contDiffAt_fun_id))).congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds (by linarith : -Real.sqrt k < y₀)] with z hz
      dsimp only [saddleCut, q_fn]; rw [exp_saddlePhi_eq hk_pos hz]; rfl
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [Iio_mem_nhds (by linarith : y₀ < -Real.sqrt k / 2)] with z hz
      have h2L : 2 * L < |z| := by
        rw [abs_of_neg (by linarith [Set.mem_Iio.mp hz])]; linarith [Set.mem_Iio.mp hz]
      dsimp only [saddleCut]; rw [unitBump12_eq_zero_of_two_mul_lt hL_pos h2L, mul_zero]
  have hcut_int : Integrable (fun y : ℝ ↦
      ((saddleCut k L y : ℝ) : ℂ) * Complex.exp (Complex.I * (β : ℂ) * (y : ℂ))) :=
    Continuous.integrable_of_hasCompactSupport
      ((Complex.continuous_ofReal.comp hh_cd.continuous).mul (by fun_prop))
      (HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -2 * L) (b := 2 * L))
        fun y hy ↦ by
          by_contra hnot; rw [Set.mem_Icc, neg_mul, ← abs_le, not_le] at hnot
          exact hy (by dsimp only [saddleCut]
                       rw [unitBump12_eq_zero_of_two_mul_lt hL_pos hnot, mul_zero]; simp))
  have hibp_bd := norm_intervalIntegral_mul_cexp_le_of_iteratedDeriv N (r := 2 * L) (A := 3 * L)
    (by linarith) (hh_cd.of_le (by simp)) (fun y hy ↦ by
      dsimp only [saddleCut]; rw [unitBump12_eq_zero_of_two_mul_lt hL_pos hy, mul_zero]) hβ
  have hderiv_N_bd : ∀ y : ℝ, |iteratedDeriv N (saddleCut k L) y| ≤ K_amp * L ^ N := fun y ↦ by
    by_cases hy : |y| ≤ 2 * L
    · have hy_lo : -Real.sqrt k < y := by linarith [(abs_le.mp hy).1, hLk, hsk_pos]
      have hev_phi : saddleCut k L =ᶠ[𝓝 y] ((fun x ↦ Real.exp (saddlePhi k x)) * q_fn) := by
        filter_upwards [Ioi_mem_nhds hy_lo] with z hz
        dsimp only [saddleCut, q_fn, Pi.mul_apply]; rw [exp_saddlePhi_eq hk_pos hz]
      have hE_cd : ContDiffAt ℝ N (fun x ↦ Real.exp (saddlePhi k x)) y :=
        (Real.contDiff_exp.contDiffAt.comp y (contDiffAt_saddlePhi hk_pos hy_lo)).of_le (by simp)
      have hq_cd : ContDiffAt ℝ N q_fn y := (unitBump12.contDiff (n := (N : ℕ∞))).contDiffAt.comp y
        ((contDiffAt_const (c := L⁻¹)).mul contDiffAt_fun_id)
      have hq_deriv : ∀ i : ℕ, |iteratedDeriv i q_fn y| ≤ B_χ i * L ^ i := fun i ↦ by
        dsimp only [q_fn]
        rw [iteratedDeriv_comp_const_mul (unitBump12.contDiff (n := (i : ℕ∞))) L⁻¹, abs_mul,
          abs_of_pos (pow_pos (inv_pos.mpr hL_pos) i)]
        exact (mul_le_mul ((pow_le_pow_left₀ (by positivity) (inv_le_one_of_one_le₀ hL1) i).trans
          (by rw [one_pow]; exact one_le_pow₀ hL1)) (hBχ i _) (abs_nonneg _)
          (by positivity)).trans_eq (mul_comm _ _)
      rw [hev_phi.iteratedDeriv_eq N, iteratedDeriv_mul hE_cd hq_cd, Finset.sum_mul]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m hm ↦ ?_)
      have hm_le : m ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      have hp : L ^ m * L ^ (N - m) = L ^ N := by rw [← pow_add, Nat.add_sub_of_le hm_le]
      set cm := (N.choose m : ℝ) * C_E m * B_χ (N - m)
      exact (mul_le_mul (mul_le_mul_of_nonneg_left (hCE m hk_ge hL1 hLk hy) (Nat.cast_nonneg _))
        (hq_deriv (N - m)) (abs_nonneg _) (mul_nonneg (Nat.cast_nonneg _)
        (mul_nonneg (hCE_pos m).le (pow_nonneg hL_pos.le m)))).trans_eq
        (by dsimp only [cm]; linear_combination cm * hp)
    · push Not at hy
      have hev : saddleCut k L =ᶠ[𝓝 y] (0 : ℝ → ℝ) :=
        Filter.eventuallyEq_of_mem ((isOpen_lt continuous_const continuous_abs).mem_nhds hy)
          fun z hz ↦ by
            dsimp only [Pi.zero_apply, saddleCut]
            rw [unitBump12_eq_zero_of_two_mul_lt hL_pos hz, mul_zero]
      rw [hev.iteratedDeriv_eq N, iteratedDeriv_const_zero, abs_zero]; positivity
  refine ⟨hh_cd, hcut_int, ?_⟩
  have hint_le : (∫ y in (-3 * L)..(3 * L), |iteratedDeriv N (saddleCut k L) y|) ≤
      6 * K_amp * L ^ (N + 1) :=
    (intervalIntegral.integral_mono_on (by linarith)
      (((hh_cd.of_le (by simp)).continuous_iteratedDeriv N le_rfl).abs.intervalIntegrable _ _)
      intervalIntegrable_const fun y _ ↦ hderiv_N_bd y).trans_eq
      (by rw [intervalIntegral.integral_const, smul_eq_mul]; ring)
  rw [← neg_mul] at hibp_bd
  exact hibp_bd.trans ((div_le_div_of_nonneg_right hint_le (pow_pos (abs_pos.mpr hβ) N).le).trans
    (by rw [show 6 * K_amp * L ^ (N + 1) / |β| ^ N = (6 * K_amp) * (L ^ (N + 1) / |β| ^ N) by ring]
        exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)))

/-- **Nonstationary-Phase Rapid Decay for the Oscillatory Gamma Integral**: for every integration
by parts order `N : ℕ`, there exists `C > 0` such that for all `k > 0`, all cutoff scales
`L ≥ 1` with `2 * L ≤ √k / 2`, and all nonzero frequencies `β ≠ 0`,
`‖(Γ(k + 1))⁻¹ ∫₀^∞ e^{-u} u^k √u e^{i β √u} du‖ ≤ C √k (L^{N+1} / |β|^N + exp(-L²/4))`. -/
theorem gamma_oscillatory_nonstationary_decay (N : ℕ) :
    ∃ C > 0, ∀ {k L : ℝ}, 0 < k → 1 ≤ L → 2 * L ≤ Real.sqrt k / 2 → ∀ {β : ℝ}, β ≠ 0 →
      ‖((Real.Gamma (k + 1))⁻¹ : ℂ) * ∫ u in Set.Ioi (0 : ℝ),
          ((Real.exp (-u) * u ^ k * Real.sqrt u : ℝ) : ℂ) *
            Complex.exp (Complex.I * (β : ℂ) * (Real.sqrt u : ℂ))‖ ≤
        C * Real.sqrt k * (L ^ (N + 1) / |β| ^ N + Real.exp (-L ^ 2 / 4)) := by
  set M_int := ∫ y : ℝ, (1 + |y| + |y| ^ 3) * Real.exp (-y ^ 2 / 8)
  have hM_nn : 0 ≤ M_int := integral_nonneg fun _ ↦ mul_nonneg (by positivity) (Real.exp_pos _).le
  obtain ⟨K_cut, _, hCut_all⟩ := exists_saddleCut_ibp_bound N
  refine ⟨2 * Real.exp 1 * max K_cut (8 * (M_int + 1)), by positivity,
    fun {k L} hk_pos hL1 hLk {β} hβ ↦ ?_⟩
  have hL_pos : 0 < L := by linarith
  have hsk_pos : 0 < Real.sqrt k := Real.sqrt_pos.mpr hk_pos
  have hk_ge : 16 ≤ k := by
    have h1 := pow_le_pow_left₀ (by norm_num) (by linarith : 4 ≤ Real.sqrt k) 2
    rwa [Real.sq_sqrt hk_pos.le, show (4 : ℝ) ^ 2 = 16 by norm_num] at h1
  set D := k ^ k * Real.exp (-k) * Real.sqrt k
  have hD_pos : 0 < D := mul_pos (mul_pos (Real.rpow_pos_of_pos hk_pos k) (Real.exp_pos _)) hsk_pos
  have hD_Gamma : (Real.Gamma (k + 1))⁻¹ * D ≤ Real.exp 1 :=
    (by field_simp [hD_pos.ne'] : (Real.Gamma (k + 1))⁻¹ * D = (Real.Gamma (k + 1) / D)⁻¹).le.trans
      ((inv_anti₀ (Real.exp_pos _) (exp_neg_one_le_gamma_stirling_ratio (by linarith))).trans_eq
        (by rw [← Real.exp_neg, neg_neg]))
  obtain ⟨_, hcut_int, hCut_norm⟩ := hCut_all hk_ge hL1 hLk hβ
  let p_fn : ℝ → ℝ := fun y ↦ (1 + y / Real.sqrt k) ^ 2
  let E_fn : ℝ → ℝ := fun y ↦ Real.exp (saddlePsi k y)
  let q_fn : ℝ → ℝ := fun y ↦ unitBump12 (L⁻¹ * y); let h_cut : ℝ → ℝ := saddleCut k L
  have hmaj_int := integrable_saddle_majorant
  have hp_maj : ∀ y : ℝ, p_fn y ≤ 4 * (1 + |y| + |y| ^ 3) := fun y ↦ by
    have h1 : |1 + y / Real.sqrt k| ≤ 1 + |y| := (abs_add_le _ _).trans (by
      rw [abs_one, abs_div, abs_of_pos hsk_pos]
      linarith [div_le_self (abs_nonneg y) (by linarith : 1 ≤ Real.sqrt k)])
    have hsq : p_fn y ≤ (1 + |y|) ^ 2 :=
      (sq_abs _).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) h1 2)
    nlinarith [sq_nonneg (|y| - 1), abs_nonneg y, pow_nonneg (abs_nonneg y) 3]
  have hfull_int : IntegrableOn (fun y : ℝ ↦ ((p_fn y * E_fn y : ℝ) : ℂ) *
      Complex.exp (Complex.I * (β : ℂ) * (y : ℂ))) (Set.Ioi (-Real.sqrt k)) := by
    have hpm : Measurable p_fn := by dsimp only [p_fn]; fun_prop
    refine (hmaj_int.restrict.const_mul 4).mono' (Measurable.aestronglyMeasurable
      ((Complex.continuous_ofReal.measurable.comp
        (hpm.mul (Real.continuous_exp.measurable.comp (measurable_saddlePsi k)))).mul
        (by fun_prop))) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    rw [norm_mul, norm_cexp_I_mul_two, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (sq_nonneg _), abs_of_pos (Real.exp_pos _)]
    have hE : E_fn y ≤ Real.exp (-y ^ 2 / 8) := Real.exp_le_exp.mpr
      ((saddlePsi_le_neg_half_sq hk_pos hy).trans (by nlinarith [sq_nonneg y]))
    exact (mul_le_mul (hp_maj y) hE (Real.exp_pos _).le (by positivity)).trans_eq (by ring)
  have hrem_int : IntegrableOn (fun y : ℝ ↦ ((p_fn y * E_fn y * (1 - q_fn y) : ℝ) : ℂ) *
      Complex.exp (Complex.I * (β : ℂ) * (y : ℂ))) (Set.Ioi (-Real.sqrt k)) :=
    (hfull_int.sub hcut_int.integrableOn).congr_fun
      (fun y _ ↦ by dsimp only [Pi.sub_apply, h_cut, saddleCut, p_fn, E_fn, q_fn]; push_cast; ring)
      measurableSet_Ioi
  have hsplit_y : (∫ y in Set.Ioi (-Real.sqrt k), ((2 * (1 + y / Real.sqrt k) ^ 2 *
        Real.exp (saddlePsi k y) : ℝ) : ℂ) * Complex.exp (Complex.I * (β : ℂ) * (y : ℂ))) =
      (2 : ℂ) * ((∫ y in (-3 * L)..(3 * L), ((h_cut y : ℝ) : ℂ) *
        Complex.exp (Complex.I * (β : ℂ) * (y : ℂ))) + (∫ y in Set.Ioi (-Real.sqrt k),
          ((p_fn y * E_fn y * (1 - q_fn y) : ℝ) : ℂ) *
            Complex.exp (Complex.I * (β : ℂ) * (y : ℂ)))) := by
    rw [show (∫ y in Set.Ioi (-Real.sqrt k), ((2 * (1 + y / Real.sqrt k) ^ 2 *
          Real.exp (saddlePsi k y) : ℝ) : ℂ) * Complex.exp (Complex.I * (β : ℂ) * (y : ℂ))) =
        (2 : ℂ) * ∫ y in Set.Ioi (-Real.sqrt k), (((h_cut y : ℝ) : ℂ) *
          Complex.exp (Complex.I * (β : ℂ) * (y : ℂ)) + ((p_fn y * E_fn y * (1 - q_fn y) : ℝ) : ℂ) *
            Complex.exp (Complex.I * (β : ℂ) * (y : ℂ))) by
      rw [← MeasureTheory.integral_const_mul]
      exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ by
        dsimp only [h_cut, saddleCut, p_fn, E_fn, q_fn]; push_cast; ring,
      MeasureTheory.integral_add hcut_int.integrableOn hrem_int]; congr 2
    rw [intervalIntegral.integral_of_le (by linarith)]
    exact MeasureTheory.setIntegral_eq_of_subset_of_ae_sdiff_eq_zero
      measurableSet_Ioi.nullMeasurableSet (fun y hy ↦ Set.mem_Ioi.mpr (by linarith [hy.1, hLk]))
      (Eventually.of_forall fun y ⟨_, hy_not⟩ ↦ by
        have hy2L : 2 * L < |y| := by
          by_contra hle; push Not at hle
          exact hy_not ⟨by linarith [(abs_le.mp hle).1], by linarith [(abs_le.mp hle).2]⟩
        dsimp only [h_cut, saddleCut]
        rw [unitBump12_eq_zero_of_two_mul_lt hL_pos hy2L, mul_zero]; simp)
  have hRem_norm : ‖∫ y in Set.Ioi (-Real.sqrt k), ((p_fn y * E_fn y * (1 - q_fn y) : ℝ) : ℂ) *
      Complex.exp (Complex.I * (β : ℂ) * (y : ℂ))‖ ≤ 8 * (M_int + 1) * Real.exp (-L ^ 2 / 4) := by
    have hpt_bd : ∀ y ∈ Set.Ioi (-Real.sqrt k), ‖((p_fn y * E_fn y * (1 - q_fn y) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (β : ℂ) * (y : ℂ))‖ ≤
        8 * Real.exp (-L ^ 2 / 4) * ((1 + |y| + |y| ^ 3) * Real.exp (-y ^ 2 / 8)) := fun y hy ↦ by
      by_cases hyL : |y| ≤ L
      · have hq1 : q_fn y = 1 := unitBump12.one_of_mem_closedBall (by
          rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_mul,
            abs_of_pos (inv_pos.mpr hL_pos)]
          exact (inv_mul_le_iff₀ hL_pos).mpr (by dsimp only [unitBump12]; linarith))
        simp only [hq1, sub_self, mul_zero, Complex.ofReal_zero, zero_mul, norm_zero]; positivity
      · push Not at hyL
        rw [norm_mul, norm_cexp_I_mul_two, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul,
          abs_mul, abs_of_nonneg (sq_nonneg _), abs_of_pos (Real.exp_pos _)]
        have h1q : |1 - q_fn y| ≤ 1 := by
          rw [abs_of_nonneg (sub_nonneg.mpr unitBump12.le_one)]
          linarith [unitBump12.nonneg (x := L⁻¹ * y)]
        have hy2_ge : L ^ 2 ≤ y ^ 2 :=
          (pow_le_pow_left₀ (by positivity) hyL.le 2).trans_eq (sq_abs y)
        have hE_le : E_fn y ≤ Real.exp (-L ^ 2 / 4) * Real.exp (-y ^ 2 / 8) := by
          rw [← Real.exp_add]; exact Real.exp_le_exp.mpr
            ((saddlePsi_le_neg_half_sq hk_pos hy).trans (by nlinarith [sq_nonneg y, hy2_ge]))
        exact (mul_le_mul (mul_le_mul ((hp_maj y).trans (mul_le_mul_of_nonneg_right
          (by norm_num : (4 : ℝ) ≤ 8) (by positivity))) hE_le (Real.exp_pos _).le (by positivity))
          h1q (abs_nonneg _) (by positivity)).trans_eq (by ring)
    have hnorm_le := (norm_integral_le_of_norm_le
      ((hmaj_int.restrict (s := Set.Ioi (-Real.sqrt k))).const_mul (8 * Real.exp (-L ^ 2 / 4)))
      (ae_restrict_of_forall_mem measurableSet_Ioi hpt_bd)).trans_eq
      (MeasureTheory.integral_const_mul _ _)
    have hset_le : (∫ y in Set.Ioi (-Real.sqrt k),
        (1 + |y| + |y| ^ 3) * Real.exp (-y ^ 2 / 8)) ≤ M_int :=
      MeasureTheory.setIntegral_le_integral hmaj_int
        (Eventually.of_forall fun _ ↦ mul_nonneg (by positivity) (Real.exp_pos _).le)
    exact hnorm_le.trans
      ((mul_le_mul_of_nonneg_left (hset_le.trans (by linarith : M_int ≤ M_int + 1))
        (by positivity)).trans_eq (by ring))
  rw [gamma_osc_change_of_var_base hk_pos β, ← mul_assoc, ← mul_assoc, norm_mul, norm_mul,
    norm_cexp_I_mul_two, mul_one, hsplit_y, norm_mul (2 : ℂ), Complex.norm_ofNat]
  have hpre_norm :
      ‖((Real.Gamma (k + 1))⁻¹ : ℂ) * ((D * Real.sqrt k : ℝ) : ℂ)‖ ≤ Real.exp 1 * Real.sqrt k := by
    rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (mul_pos (inv_pos.mpr (Real.Gamma_pos_of_pos (by linarith))) (by positivity))]
    exact (by ring : (Real.Gamma (k + 1))⁻¹ * (D * Real.sqrt k) =
      ((Real.Gamma (k + 1))⁻¹ * D) * Real.sqrt k).le.trans
      (mul_le_mul_of_nonneg_right hD_Gamma hsk_pos.le)
  set K₀ := max K_cut (8 * (M_int + 1))
  have hsum_K0 : K_cut * (L ^ (N + 1) / |β| ^ N) + 8 * (M_int + 1) * Real.exp (-L ^ 2 / 4) ≤
      K₀ * (L ^ (N + 1) / |β| ^ N + Real.exp (-L ^ 2 / 4)) := by
    rw [mul_add K₀]
    exact add_le_add (mul_le_mul_of_nonneg_right (le_max_left K_cut _)
      (by positivity : 0 ≤ L ^ (N + 1) / |β| ^ N))
      (mul_le_mul_of_nonneg_right (le_max_right K_cut _) (Real.exp_pos _).le)
  exact (mul_le_mul hpre_norm (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans
    (add_le_add hCut_norm hRem_norm)) zero_le_two) (by positivity) (by positivity)).trans
    ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum_K0 zero_le_two)
      (by positivity)).trans_eq (by ring))

end PaperLib.NumberTheory.IntegralLattice.LatticePointDiscrepancy
