module

public import PaperLib.Analysis.Fourier.MaternKernel
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import TauCeti.Probability.Distributions.Uniform.Sphere.Coordinate

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Connection
import TauCeti.Analysis.Fourier.Decay
import TauCeti.Analysis.Fourier.Inversion
import TauCeti.Analysis.InnerProductSpace.NormPow
import TauCeti.Analysis.PDE.HeatKernel.ApproximateIdentity
import TauCeti.Analysis.PDE.HeatKernel.Basic
import TauCeti.Analysis.PDE.HeatKernel.HeatEquation
import TauCeti.Probability.Distributions.Beta.Basic

/-!
# Exponential Potential Kernel Identities

Reusable analytic identities for the Euclidean exponential kernel `K(x) = exp (-‖x‖)` and the
screened Yukawa kernel `L(x) = exp (-‖x‖) / ‖x‖` on `EuclideanSpace ℝ (Fin N)`, including
Gaussian subordination, classical and distributional Helmholtz and biharmonic PDE identities,
semiconcavity, angular-frequency Fourier transforms, and 3D spherical shell averages and radial jump
regularity.

## Main declarations

* Gaussian subordination: `PaperLib.ExponentialPotential.integral_rpow_neg_half_exp`,
  `PaperLib.ExponentialPotential.integral_rpow_neg_three_halves_exp`,
  `PaperLib.ExponentialPotential.exp_neg_eq_integral_gaussian`,
  `PaperLib.ExponentialPotential.exp_neg_div_eq_integral_gaussian`.
* Helmholtz PDE: `PaperLib.ExponentialPotential.contDiffAt_exp_neg_norm`,
  `PaperLib.ExponentialPotential.contDiffAt_exp_neg_norm_div_norm`,
  `PaperLib.ExponentialPotential.exp_neg_norm_sub_laplacian`,
  `PaperLib.ExponentialPotential.laplacian_exp_neg_norm_div_norm`,
  `PaperLib.ExponentialPotential.exp_neg_norm_div_norm_sub_laplacian`,
  `PaperLib.ExponentialPotential.exp_neg_norm_div_norm_sub_laplacian_three`,
  `PaperLib.ExponentialPotential.integral_sub_laplacian_mul_exp_neg_norm`.
* Semiconcavity: `PaperLib.ExponentialPotential.semiconcavity_exp_neg_norm`,
  `PaperLib.ExponentialPotential.semiconcavity_integral_exp_neg_norm`.
* Fourier transforms: `PaperLib.ExponentialPotential.integral_cexp_neg_inner_mul_exp_neg_norm`,
  `PaperLib.ExponentialPotential.integral_cexp_neg_inner_mul_exp_neg_norm_two`,
  `PaperLib.ExponentialPotential.integral_cexp_neg_inner_mul_exp_neg_norm_three`,
  `PaperLib.ExponentialPotential.integral_cexp_neg_inner_mul_yukawaReg2D`,
  `PaperLib.ExponentialPotential.integral_cexp_neg_inner_mul_exp_neg_norm_div_norm_two`.
* 3D shells & biharmonic Green identity: `PaperLib.ExponentialPotential.shellExpKernel3D`,
  `PaperLib.ExponentialPotential.shellYukawaKernel3D`,
  `PaperLib.ExponentialPotential.integral_uniformSphereMeasure_exp_neg_norm_three`,
  `PaperLib.ExponentialPotential.integral_uniformSphereMeasure_exp_neg_norm_div_norm_three`,
  `PaperLib.ExponentialPotential.integral_biharmonic_mul_exp_neg_norm_three`,
  `PaperLib.ExponentialPotential.contDiffOn_mul_shellExpKernel3D`,
  `PaperLib.ExponentialPotential.tendsto_iteratedDeriv_three_mul_shellExpKernel3D_jump`.

## References

* N. S. Landkof, *Foundations of Modern Potential Theory*, Springer, 1972
  (DOI: `10.1007/978-3-642-65183-0`).
* H. Wendland, *Scattered Data Approximation*, Cambridge University Press, 2004
  (DOI: `10.1017/cbo9780511617539`).
* I. J. Schoenberg, *Metric Spaces and Completely Monotone Functions*, Ann. of Math. 39 (1938),
  811–841 (DOI: `10.2307/1968466`).
* A. Alfonsi and A. Schied, *Capacitary Measures for Completely Monotone Kernels via Singular
  Control*, SIAM J. Control Optim. 51 (2013), 1758–1780 (DOI: `10.1137/120862223`).
-/

public section

noncomputable section

open Filter InnerProductSpace Laplacian MeasureTheory Metric Real Set Topology
open scoped ContDiff Convolution FourierTransform InnerProductSpace

namespace PaperLib.ExponentialPotential

/-! ### 1. Gaussian subordination identities -/

section GaussianSubordination

private lemma integral_rpow_sub_one_mul_exp_sub {ν α ζ : ℝ} (hα : 0 < α) (hζ : 0 < ζ) :
    ∫ t in Ioi (0 : ℝ), t ^ (ν - 1) * exp (-α * t - ζ / t) =
      2 * (ζ / α) ^ (ν / 2) * besselK ν (2 * sqrt (α * ζ)) := by
  set r : ℝ := 2 * sqrt (α * ζ); set c : ℝ := sqrt (ζ / α)
  have hc : 0 < c := by positivity
  have hsub := integral_comp_mul_left_Ioi
    (fun s : ℝ ↦ s ^ (ν - 1) * exp (-α * s - ζ / s)) 0 hc
  rw [mul_zero, smul_eq_mul] at hsub
  have hαc : α * c = r / 2 := by
    dsimp [c, r]; rw [sqrt_div hζ.le, sqrt_mul hα.le]
    field_simp [(sqrt_pos.mpr hα).ne']; rw [sq_sqrt hα.le]
  have hζc : ζ / c = r / 2 := by
    dsimp [c, r]; rw [sqrt_div hζ.le, sqrt_mul hα.le]
    field_simp [(sqrt_pos.mpr hζ).ne', (sqrt_pos.mpr hα).ne']; rw [sq_sqrt hζ.le]
  have hcongr : ∫ u in Ioi (0 : ℝ), (c * u) ^ (ν - 1) * exp (-α * (c * u) - ζ / (c * u)) =
      c ^ (ν - 1) * ∫ u in Ioi (0 : ℝ), u ^ (ν - 1) * exp (-(r / 2) * (u + u⁻¹)) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun u (hu : 0 < u) ↦ ?_
    rw [mul_rpow hc.le hu.le, mul_assoc]; congr 3
    rw [show -α * (c * u) - ζ / (c * u) = -(α * c) * u - (ζ / c) * u⁻¹ by
      field_simp [hc.ne', hu.ne'], hαc, hζc]; ring
  have hint : ∫ u in Ioi (0 : ℝ), u ^ (ν - 1) * exp (-(r / 2) * (u + u⁻¹)) =
      2 * besselK ν r := by linarith [besselK_eq_basset_integral ν (by positivity : 0 < r)]
  have hc_pow : c * c ^ (ν - 1) = (ζ / α) ^ (ν / 2) := by
    rw [mul_comm, ← rpow_add_one hc.ne', sub_add_cancel]
    dsimp [c]; rw [sqrt_eq_rpow, ← rpow_mul (by positivity)]; congr 1; ring
  have hI : ∫ t in Ioi (0 : ℝ), t ^ (ν - 1) * exp (-α * t - ζ / t) =
      c * (c ^ (ν - 1) * (2 * besselK ν r)) := by
    rw [← hint, ← hcongr, hsub, mul_inv_cancel_left₀ hc.ne']
  rw [hI]; linear_combination 2 * besselK ν r * hc_pow

/-- General Gaussian subordination integral of order `-1/2`:
`∫ t in (0, ∞), t ^ (-1/2) * exp (-α * t - ζ / t) = √(π / α) * exp (-2 * √(α * ζ))`. -/
theorem integral_rpow_neg_half_exp {α ζ : ℝ} (hα : 0 < α) (hζ : 0 < ζ) :
    ∫ t in Ioi (0 : ℝ), t ^ (-(1 : ℝ) / 2) * exp (-α * t - ζ / t) =
      sqrt (π / α) * exp (-2 * sqrt (α * ζ)) := by
  have h := integral_rpow_sub_one_mul_exp_sub (ν := 1 / 2) hα hζ
  rw [show (1 / 2 : ℝ) - 1 = -(1 : ℝ) / 2 by ring,
    besselK_one_half (by positivity : 0 < 2 * sqrt (α * ζ))] at h
  have hfac : 2 * (ζ / α) ^ ((1 / 2 : ℝ) / 2) * sqrt (π / (2 * (2 * sqrt (α * ζ)))) =
      sqrt (π / α) := by
    refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
    rw [mul_pow, mul_pow, sq_sqrt (by positivity), sq_sqrt (by positivity),
      ← rpow_natCast ((ζ / α) ^ _), ← rpow_mul (by positivity),
      show (1 / 2 : ℝ) / 2 * ((2 : ℕ) : ℝ) = 1 / 2 by norm_num, ← sqrt_eq_rpow,
      sqrt_div hζ.le, sqrt_mul hα.le]
    field_simp [(sqrt_pos.mpr hα).ne', (sqrt_pos.mpr hζ).ne']; rw [sq_sqrt hα.le]
  rw [h, ← mul_assoc, hfac, neg_mul]

/-- General Gaussian subordination integral of order `-3/2`:
`∫ t in (0, ∞), t ^ (-3/2) * exp (-α * t - ζ / t) = √(π / ζ) * exp (-2 * √(α * ζ))`. -/
theorem integral_rpow_neg_three_halves_exp {α ζ : ℝ} (hα : 0 < α) (hζ : 0 < ζ) :
    ∫ t in Ioi (0 : ℝ), t ^ (-(3 : ℝ) / 2) * exp (-α * t - ζ / t) =
      sqrt (π / ζ) * exp (-2 * sqrt (α * ζ)) := by
  have h := integral_rpow_sub_one_mul_exp_sub (ν := -(1 / 2)) hα hζ
  rw [show -(1 / 2 : ℝ) - 1 = -(3 : ℝ) / 2 by ring, besselK_neg_left,
    besselK_one_half (by positivity : 0 < 2 * sqrt (α * ζ))] at h
  have hfac : 2 * (ζ / α) ^ (-(1 / 2 : ℝ) / 2) * sqrt (π / (2 * (2 * sqrt (α * ζ)))) =
      sqrt (π / ζ) := by
    refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
    rw [mul_pow, mul_pow, sq_sqrt (by positivity), sq_sqrt (by positivity),
      ← rpow_natCast ((ζ / α) ^ _), ← rpow_mul (by positivity),
      show -(1 / 2 : ℝ) / 2 * ((2 : ℕ) : ℝ) = -(1 / 2 : ℝ) by norm_num,
      rpow_neg (by positivity), ← sqrt_eq_rpow, sqrt_div hζ.le, sqrt_mul hα.le]
    field_simp [(sqrt_pos.mpr hα).ne', (sqrt_pos.mpr hζ).ne']; rw [sq_sqrt hζ.le]
  rw [h, ← mul_assoc, hfac, neg_mul]

/-- Gaussian subordination representation of `exp (-z)` for `z > 0`:
`exp (-z) = (2 * √π)⁻¹ * ∫ t in (0, ∞), t ^ (-3/2) * exp (-z² * t - 1 / (4 * t))`. -/
theorem exp_neg_eq_integral_gaussian {z : ℝ} (hz : 0 < z) :
    exp (-z) = (2 * sqrt π)⁻¹ *
      ∫ t in Ioi (0 : ℝ), t ^ (-(3 : ℝ) / 2) * exp (-z ^ 2 * t - 1 / (4 * t)) := by
  have h := integral_rpow_neg_three_halves_exp (α := z ^ 2) (ζ := 1 / 4) (sq_pos_of_pos hz)
    (by norm_num)
  rw [show (fun t : ℝ ↦ t ^ (-(3 : ℝ) / 2) * exp (-z ^ 2 * t - 1 / (4 * t))) =
      fun t : ℝ ↦ t ^ (-(3 : ℝ) / 2) * exp (-(z ^ 2) * t - (1 / 4) / t) by
      ext t; congr 2; ring, h, div_div_eq_mul_div, div_one, mul_comm π 4, sqrt_mul (by norm_num),
    show sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, sqrt_sq zero_le_two],
    show z ^ 2 * (1 / 4 : ℝ) = (z / 2) ^ 2 by ring, sqrt_sq (by positivity),
    show -2 * (z / 2) = -z by ring, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]

/-- Gaussian subordination representation of `exp (-z) / z` for `z > 0`:
`exp (-z) / z = (√π)⁻¹ * ∫ t in (0, ∞), t ^ (-1/2) * exp (-z² * t - 1 / (4 * t))`. -/
theorem exp_neg_div_eq_integral_gaussian {z : ℝ} (hz : 0 < z) :
    exp (-z) / z = (sqrt π)⁻¹ *
      ∫ t in Ioi (0 : ℝ), t ^ (-(1 : ℝ) / 2) * exp (-z ^ 2 * t - 1 / (4 * t)) := by
  have h := integral_rpow_neg_half_exp (α := z ^ 2) (ζ := 1 / 4) (sq_pos_of_pos hz) (by norm_num)
  rw [show (fun t : ℝ ↦ t ^ (-(1 : ℝ) / 2) * exp (-z ^ 2 * t - 1 / (4 * t))) =
      fun t : ℝ ↦ t ^ (-(1 : ℝ) / 2) * exp (-(z ^ 2) * t - (1 / 4) / t) by
      ext t; congr 2; ring, h, sqrt_div pi_pos.le, sqrt_sq hz.le,
    show z ^ 2 * (1 / 4 : ℝ) = (z / 2) ^ 2 by ring, sqrt_sq (by positivity),
    show -2 * (z / 2) = -z by ring]
  field_simp [(sqrt_pos.mpr pi_pos).ne', hz.ne']

private lemma measurable_heatKernel_uncurry {N : ℕ} :
    Measurable (Function.uncurry fun (u : ℝ) (x : EuclideanSpace ℝ (Fin N)) ↦
      TauCeti.heatKernel u x) := by
  have heq : (Function.uncurry fun (u : ℝ) (x : EuclideanSpace ℝ (Fin N)) ↦
      TauCeti.heatKernel u x) = fun p ↦
      (4 * π * p.1) ^ (-(Module.finrank ℝ (EuclideanSpace ℝ (Fin N)) : ℝ) / 2) *
        exp (-‖p.2‖ ^ 2 / (4 * p.1)) := by ext ⟨u, x⟩; exact TauCeti.heatKernel_apply u x
  rw [heq]
  exact ((measurable_const.mul measurable_fst).pow_const _).mul
    (continuous_exp.measurable.comp
      (((continuous_norm.measurable.comp measurable_snd).pow_const 2).neg.div
        (measurable_const.mul measurable_fst)))

private lemma integrable_mul_heatKernel_prod {N : ℕ} {g : ℝ → ℝ} (hgm : Measurable g)
    (hgnn : ∀ u ∈ Ioi (0 : ℝ), 0 ≤ g u) (hgint : IntegrableOn g (Ioi 0) volume) :
    Integrable (Function.uncurry fun (u : ℝ) (x : EuclideanSpace ℝ (Fin N)) ↦
        g u * TauCeti.heatKernel u x)
      ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
  have hm : Measurable (Function.uncurry fun (u : ℝ) (x : EuclideanSpace ℝ (Fin N)) ↦
      g u * TauCeti.heatKernel u x) := (hgm.comp measurable_fst).mul measurable_heatKernel_uncurry
  refine ⟨hm.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral, lintegral_prod _ hm.eNorm.aemeasurable]
  simp only [Function.uncurry_apply_pair]
  have hinner : ∀ u ∈ Ioi (0 : ℝ),
      ∫⁻ x : EuclideanSpace ℝ (Fin N), ‖g u * TauCeti.heatKernel u x‖ₑ =
        ENNReal.ofReal (g u) := fun u (hu : 0 < u) ↦ by
    have hK := fun x ↦ TauCeti.heatKernel_pos (E := EuclideanSpace ℝ (Fin N)) hu x
    have hcongr : (fun x : EuclideanSpace ℝ (Fin N) ↦ ‖g u * TauCeti.heatKernel u x‖ₑ) =
        fun x ↦ ENNReal.ofReal (g u) * ENNReal.ofReal (TauCeti.heatKernel u x) := funext fun x ↦ by
      rw [Real.eNorm_eq_ofReal (mul_nonneg (hgnn u hu) (hK x).le), ENNReal.ofReal_mul (hgnn u hu)]
    rw [hcongr, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← ofReal_integral_eq_lintegral_ofReal (TauCeti.integrable_heatKernel hu)
        (.of_forall fun x ↦ (hK x).le),
      TauCeti.integral_heatKernel hu, ENNReal.ofReal_one, mul_one]
  rw [setLIntegral_congr_fun measurableSet_Ioi hinner,
    ← ofReal_integral_eq_lintegral_ofReal hgint ((ae_restrict_mem measurableSet_Ioi).mono hgnn)]
  exact ENNReal.ofReal_lt_top

private lemma integrable_mul_bounded_heatKernel_prod {N : ℕ} {g : ℝ → ℝ}
    {f : EuclideanSpace ℝ (Fin N) → ℝ} (hgm : Measurable g) (hgnn : ∀ u ∈ Ioi (0 : ℝ), 0 ≤ g u)
    (hgint : IntegrableOn g (Ioi 0) volume) (hf : Continuous f) (hfc : HasCompactSupport f) :
    Integrable (Function.uncurry fun (u : ℝ) (x : EuclideanSpace ℝ (Fin N)) ↦
        f x * (g u * TauCeti.heatKernel u x))
      ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
  obtain ⟨M, hM⟩ := hfc.exists_bound_of_continuous hf
  refine ((integrable_mul_heatKernel_prod (N := N) hgm hgnn hgint).const_mul M).mono'
    ((hf.measurable.comp measurable_snd).mul
      ((hgm.comp measurable_fst).mul measurable_heatKernel_uncurry)).aestronglyMeasurable ?_
  have hrestrict : (volume.restrict (Ioi (0 : ℝ))).prod
      (volume : Measure (EuclideanSpace ℝ (Fin N))) =
      (volume.prod volume).restrict (Ioi (0 : ℝ) ×ˢ Set.univ) := by
    rw [← Measure.prod_restrict, Measure.restrict_univ]
  rw [hrestrict]
  filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod MeasurableSet.univ)] with ⟨u, x⟩ hu
  simp only [Function.uncurry_apply_pair, norm_mul]
  rw [Real.norm_of_nonneg (hgnn u hu.1),
    Real.norm_of_nonneg (TauCeti.heatKernel_pos hu.1 x).le]
  exact mul_le_mul_of_nonneg_right (hM x)
    (mul_nonneg (hgnn u hu.1) (TauCeti.heatKernel_pos hu.1 x).le)

private lemma heatKernel_conv_zero {N : ℕ} {t : ℝ} (f : EuclideanSpace ℝ (Fin N) → ℝ) :
    (TauCeti.heatKernel t ⋆ f) 0 =
      ∫ x : EuclideanSpace ℝ (Fin N), f x * TauCeti.heatKernel t x := by
  rw [MeasureTheory.convolution_eq_swap]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  simp only [zero_sub, TauCeti.heatKernel_neg, ContinuousLinearMap.lsmul_apply, smul_eq_mul,
    mul_comm]

private lemma exp_neg_norm_eq_subordinated_heatKernel (N : ℕ) {x : EuclideanSpace ℝ (Fin N)}
    (hx : x ≠ 0) :
    exp (-‖x‖) = (4 * π) ^ ((N : ℝ) / 2) / sqrt π *
      ∫ t in Ioi (0 : ℝ), t ^ (((N : ℝ) - 1) / 2) * exp (-t) * TauCeti.heatKernel t x := by
  have h1 := integral_rpow_neg_half_exp (α := (1 : ℝ)) (ζ := ‖x‖ ^ 2 / 4) one_pos (by positivity)
  have hsr4 : sqrt 4 = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, sqrt_sq zero_le_two]
  rw [div_one, one_mul, sqrt_div (sq_nonneg _), hsr4, sqrt_sq (norm_nonneg x),
    show -2 * (‖x‖ / 2) = -‖x‖ by ring] at h1
  have hint : ∫ t in Ioi (0 : ℝ), t ^ (((N : ℝ) - 1) / 2) * exp (-t) * TauCeti.heatKernel t x =
      (4 * π) ^ (-((N : ℝ) / 2)) *
        ∫ t in Ioi (0 : ℝ), t ^ (-(1 : ℝ) / 2) * exp (-1 * t - ‖x‖ ^ 2 / 4 / t) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
    rw [TauCeti.heatKernel_apply, finrank_euclideanSpace_fin,
      mul_rpow (by positivity : (0 : ℝ) ≤ 4 * π) ht.le, neg_div]
    have htp : t ^ (((N : ℝ) - 1) / 2) * t ^ (-((N : ℝ) / 2)) = t ^ (-(1 : ℝ) / 2) := by
      rw [← rpow_add ht]; congr 1; ring
    have hexp : exp (-t) * exp (-‖x‖ ^ 2 / (4 * t)) = exp (-1 * t - ‖x‖ ^ 2 / 4 / t) := by
      rw [← exp_add]; congr 1; field_simp [ht.ne']; ring
    rw [← htp, ← hexp]; ring
  rw [hint, h1, ← mul_assoc, div_mul_eq_mul_div, ← rpow_add (by positivity : (0 : ℝ) < 4 * π),
    add_neg_cancel, rpow_zero, one_div, inv_mul_cancel_left₀ (sqrt_pos.mpr pi_pos).ne']

private lemma exp_neg_norm_div_norm_eq_subordinated_heatKernel (N : ℕ)
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ≠ 0) :
    exp (-‖x‖) / ‖x‖ = (4 * π) ^ ((N : ℝ) / 2) / (2 * sqrt π) *
      ∫ t in Ioi (0 : ℝ), t ^ (((N : ℝ) - 3) / 2) * exp (-t) * TauCeti.heatKernel t x := by
  have h3 := integral_rpow_neg_three_halves_exp (α := (1 : ℝ)) (ζ := ‖x‖ ^ 2 / 4) one_pos
    (by positivity)
  have hsr4 : sqrt 4 = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, sqrt_sq zero_le_two]
  rw [div_div_eq_mul_div, mul_comm π 4, sqrt_div (by positivity), sqrt_mul (by norm_num),
    hsr4, sqrt_sq (norm_nonneg x), one_mul, sqrt_div (sq_nonneg _), hsr4,
    sqrt_sq (norm_nonneg x), show -2 * (‖x‖ / 2) = -‖x‖ by ring] at h3
  have hint : ∫ t in Ioi (0 : ℝ), t ^ (((N : ℝ) - 3) / 2) * exp (-t) * TauCeti.heatKernel t x =
      (4 * π) ^ (-((N : ℝ) / 2)) *
        ∫ t in Ioi (0 : ℝ), t ^ (-(3 : ℝ) / 2) * exp (-1 * t - ‖x‖ ^ 2 / 4 / t) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
    rw [TauCeti.heatKernel_apply, finrank_euclideanSpace_fin,
      mul_rpow (by positivity : (0 : ℝ) ≤ 4 * π) ht.le, neg_div]
    have htp : t ^ (((N : ℝ) - 3) / 2) * t ^ (-((N : ℝ) / 2)) = t ^ (-(3 : ℝ) / 2) := by
      rw [← rpow_add ht]; congr 1; ring
    have hexp : exp (-t) * exp (-‖x‖ ^ 2 / (4 * t)) = exp (-1 * t - ‖x‖ ^ 2 / 4 / t) := by
      rw [← exp_add]; congr 1; field_simp [ht.ne']; ring
    rw [← htp, ← hexp]; ring
  rw [hint, h3, ← mul_assoc, div_mul_eq_mul_div, ← rpow_add (by positivity : (0 : ℝ) < 4 * π),
    add_neg_cancel, rpow_zero]
  field_simp [(sqrt_pos.mpr pi_pos).ne', norm_ne_zero_iff.mpr hx]

end GaussianSubordination

/-! ### 2. Classical and distributional Helmholtz identities -/

section ClassicalPDE

variable {N : ℕ}

/-- Smoothness of `x ↦ exp (-‖x‖)` away from the origin. -/
theorem contDiffAt_exp_neg_norm {x : EuclideanSpace ℝ (Fin N)} (hx : x ≠ 0) :
    ContDiffAt ℝ ⊤ (fun y : EuclideanSpace ℝ (Fin N) ↦ exp (-‖y‖)) x :=
  (contDiffAt_id.norm ℝ hx).neg.exp

/-- Smoothness of `x ↦ exp (-‖x‖) / ‖x‖` away from the origin. -/
theorem contDiffAt_exp_neg_norm_div_norm {x : EuclideanSpace ℝ (Fin N)} (hx : x ≠ 0) :
    ContDiffAt ℝ ⊤ (fun y : EuclideanSpace ℝ (Fin N) ↦ exp (-‖y‖) / ‖y‖) x :=
  (contDiffAt_exp_neg_norm hx).div (contDiffAt_id.norm ℝ hx) (norm_ne_zero_iff.mpr hx)

/-- Pointwise radial Helmholtz identity for `K(x) = exp (-‖x‖)` away from the origin:
`exp (-‖x‖) - Δ (exp (-‖·‖)) x = (N - 1) * (exp (-‖x‖) / ‖x‖)`. -/
theorem exp_neg_norm_sub_laplacian {x : EuclideanSpace ℝ (Fin N)} (hx : x ≠ 0) :
    exp (-‖x‖) - Δ (fun y : EuclideanSpace ℝ (Fin N) ↦ exp (-‖y‖)) x =
      ((N : ℝ) - 1) * (exp (-‖x‖) / ‖x‖) := by
  let F : ℝ → ℝ := fun r ↦ exp (-r)
  have hF : ContDiffAt ℝ 2 F ‖x‖ := (contDiffAt_id.neg.exp).of_le le_top
  have hd1 : ∀ r, HasDerivAt F (-exp (-r)) r := fun r ↦ by
    simpa [F] using (hasDerivAt_neg r).exp
  have hd2 : deriv (deriv F) ‖x‖ = exp (-‖x‖) := by
    rw [show deriv F = fun r ↦ -exp (-r) from funext fun r ↦ (hd1 r).deriv]
    simpa using (hasDerivAt_neg ‖x‖).exp.neg.deriv
  change exp (-‖x‖) - Δ (fun y : EuclideanSpace ℝ (Fin N) ↦ F ‖y‖) x = _
  rw [hF.laplacian_comp_norm hx, hd2, (hd1 ‖x‖).deriv, finrank_euclideanSpace_fin]; ring

/-- Pointwise radial Laplacian formula for `L(x) = exp (-‖x‖) / ‖x‖` away from the origin:
`Δ L(x) = (exp (-‖x‖) / ‖x‖ ^ 3) * (‖x‖ ^ 2 + (3 - N) * ‖x‖ + (3 - N))`. -/
theorem laplacian_exp_neg_norm_div_norm {x : EuclideanSpace ℝ (Fin N)} (hx : x ≠ 0) :
    Δ (fun y : EuclideanSpace ℝ (Fin N) ↦ exp (-‖y‖) / ‖y‖) x =
      exp (-‖x‖) / ‖x‖ ^ 3 * (‖x‖ ^ 2 + (3 - (N : ℝ)) * ‖x‖ + (3 - (N : ℝ))) := by
  have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
  let F : ℝ → ℝ := fun r ↦ exp (-r) / r
  have hF : ContDiffAt ℝ 2 F ‖x‖ :=
    ((contDiffAt_id.neg.exp).div contDiffAt_id hr.ne').of_le le_top
  have hd1 : ∀ r > 0, HasDerivAt F (-exp (-r) * (r + 1) / r ^ 2) r := fun r hpos ↦ by
    refine ((hasDerivAt_neg r).exp.div (hasDerivAt_id r) hpos.ne').congr_deriv ?_
    dsimp only [Pi.neg_apply, id_eq]; field_simp [hpos.ne']; ring
  have hd2 : HasDerivAt (fun r ↦ -exp (-r) * (r + 1) / r ^ 2)
      (exp (-‖x‖) * (‖x‖ ^ 2 + 2 * ‖x‖ + 2) / ‖x‖ ^ 3) ‖x‖ := by
    have hnum : HasDerivAt (fun r ↦ -exp (-r) * (r + 1)) (‖x‖ * exp (-‖x‖)) ‖x‖ := by
      refine (((hasDerivAt_neg ‖x‖).exp.neg).mul ((hasDerivAt_id ‖x‖).add_const 1)).congr_deriv ?_
      dsimp only [Pi.neg_apply, id_eq]; ring
    refine (hnum.div (hasDerivAt_pow 2 ‖x‖) (pow_ne_zero 2 hr.ne')).congr_deriv ?_
    field_simp [hr.ne']; ring
  have hdd : deriv (deriv F) ‖x‖ = exp (-‖x‖) * (‖x‖ ^ 2 + 2 * ‖x‖ + 2) / ‖x‖ ^ 3 :=
    (hd2.congr_of_eventuallyEq ((eventually_gt_nhds hr).mono fun r hpos ↦ (hd1 r hpos).deriv)).deriv
  change Δ (fun y : EuclideanSpace ℝ (Fin N) ↦ F ‖y‖) x = _
  rw [hF.laplacian_comp_norm hx, hdd, (hd1 ‖x‖ hr).deriv, finrank_euclideanSpace_fin]
  field_simp [hr.ne']; ring

/-- Rearranged Helmholtz defect for `L(x) = exp (-‖x‖) / ‖x‖`:
`L(x) - Δ L(x) = (N - 3) * (‖x‖ + 1) * (exp (-‖x‖) / ‖x‖ ^ 3)`, which vanishes for `N = 3`. -/
theorem exp_neg_norm_div_norm_sub_laplacian {x : EuclideanSpace ℝ (Fin N)} (hx : x ≠ 0) :
    exp (-‖x‖) / ‖x‖ - Δ (fun y : EuclideanSpace ℝ (Fin N) ↦ exp (-‖y‖) / ‖y‖) x =
      ((N : ℝ) - 3) * (‖x‖ + 1) * (exp (-‖x‖) / ‖x‖ ^ 3) := by
  rw [laplacian_exp_neg_norm_div_norm hx]; field_simp [norm_ne_zero_iff.mpr hx]; ring

/-- In dimension `N = 3`, the Yukawa kernel `L(x) = exp (-‖x‖) / ‖x‖` solves `(1 - Δ) L = 0`
away from the origin. -/
theorem exp_neg_norm_div_norm_sub_laplacian_three {x : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ 0) :
    exp (-‖x‖) / ‖x‖ - Δ (fun y : EuclideanSpace ℝ (Fin 3) ↦ exp (-‖y‖) / ‖y‖) x = 0 := by
  rw [exp_neg_norm_div_norm_sub_laplacian hx]; norm_num

/-- **Distributional Helmholtz identity for `K(x) = exp (-‖x‖)`**. For `N ≥ 2` and every `C²`
compactly supported test function `φ` on `EuclideanSpace ℝ (Fin N)`,
`∫ x, (φ x - Δ φ x) * exp (-‖x‖) = (N - 1) * ∫ x, φ x * (exp (-‖x‖) / ‖x‖)`. -/
theorem integral_sub_laplacian_mul_exp_neg_norm (hN : 2 ≤ N)
    {φ : EuclideanSpace ℝ (Fin N) → ℝ} (hφ : ContDiff ℝ 2 φ) (hφc : HasCompactSupport φ) :
    ∫ x, (φ x - Δ φ x) * exp (-‖x‖) =
      ((N : ℝ) - 1) * ∫ x, φ x * (exp (-‖x‖) / ‖x‖) := by
  have hnt : Nontrivial (EuclideanSpace ℝ (Fin N)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  set p : ℝ := ((N : ℝ) - 1) / 2
  have hp : 0 < p := by dsimp only [p]; linarith
  have hp1 : p - 1 = ((N : ℝ) - 3) / 2 := by ring
  let g1 : ℝ → ℝ := fun t ↦ t ^ p * exp (-t)
  let g0 : ℝ → ℝ := fun t ↦ t ^ (p - 1) * exp (-t)
  have hg1_int : IntegrableOn g1 (Ioi 0) volume := by
    simpa [g1, mul_comm] using Real.GammaIntegral_convergent (s := p + 1) (by linarith)
  have hg0_int : IntegrableOn g0 (Ioi 0) volume := by
    simpa [g0, mul_comm] using Real.GammaIntegral_convergent (s := p) hp
  let ψ : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ φ x - Δ φ x
  have hprod1 := integrable_mul_bounded_heatKernel_prod (N := N) (g := g1) (f := ψ)
    ((measurable_id.pow_const p).mul (continuous_exp.comp continuous_neg).measurable)
    (fun t (ht : 0 < t) ↦ mul_nonneg (rpow_nonneg ht.le _) (exp_pos _).le) hg1_int
    (hφ.continuous.sub hφ.continuous_laplacian) (hφc.sub hφc.laplacian)
  have hprod0 := integrable_mul_bounded_heatKernel_prod (N := N) (g := g0)
    ((measurable_id.pow_const (p - 1)).mul (continuous_exp.comp continuous_neg).measurable)
    (fun t (ht : 0 < t) ↦ mul_nonneg (rpow_nonneg ht.le _) (exp_pos _).le) hg0_int
    hφ.continuous hφc
  have hLHS : ∫ x, ψ x * exp (-‖x‖) = (4 * π) ^ ((N : ℝ) / 2) / sqrt π *
      ∫ t in Ioi (0 : ℝ), ∫ x, ψ x * (g1 t * TauCeti.heatKernel t x) := by
    rw [integral_integral_swap hprod1, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [(volume : Measure (EuclideanSpace ℝ (Fin N))).ae_ne 0] with x hx
    rw [exp_neg_norm_eq_subordinated_heatKernel N hx, mul_left_comm, integral_const_mul]
  have hRHS : ((N : ℝ) - 1) * ∫ x, φ x * (exp (-‖x‖) / ‖x‖) =
      (4 * π) ^ ((N : ℝ) / 2) / sqrt π *
        ∫ t in Ioi (0 : ℝ), p * ∫ x, φ x * (g0 t * TauCeti.heatKernel t x) := by
    rw [integral_const_mul, integral_integral_swap hprod0, ← mul_assoc, ← integral_const_mul]
    have hc : ((N : ℝ) - 1) * ((4 * π) ^ ((N : ℝ) / 2) / (2 * sqrt π)) =
        (4 * π) ^ ((N : ℝ) / 2) / sqrt π * p := by dsimp only [p]; ring
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [(volume : Measure (EuclideanSpace ℝ (Fin N))).ae_ne 0] with x hx
    rw [exp_neg_norm_div_norm_eq_subordinated_heatKernel N hx, ← hp1, integral_const_mul]
    calc ((N : ℝ) - 1) * (φ x * ((4 * π) ^ ((N : ℝ) / 2) / (2 * sqrt π) *
            ∫ t in Ioi (0 : ℝ), g0 t * TauCeti.heatKernel t x))
        = (((N : ℝ) - 1) * ((4 * π) ^ ((N : ℝ) / 2) / (2 * sqrt π))) *
            (φ x * ∫ t in Ioi (0 : ℝ), g0 t * TauCeti.heatKernel t x) := by ring
      _ = (4 * π) ^ ((N : ℝ) / 2) / sqrt π * p *
            (φ x * ∫ t in Ioi (0 : ℝ), g0 t * TauCeti.heatKernel t x) := by rw [hc]
  change ∫ x, ψ x * exp (-‖x‖) = _
  rw [hLHS, hRHS]; congr 1
  let F : ℝ → ℝ := fun s ↦ if s = 0 then 0 else g1 s * (TauCeti.heatKernel s ⋆ φ) 0
  have hF_eq : ∀ s > 0, F s = g1 s * (TauCeti.heatKernel s ⋆ φ) 0 := fun s hs ↦ by simp [F, hs.ne']
  have hF_deriv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt F
      (p * (∫ x, φ x * (g0 t * TauCeti.heatKernel t x)) -
        ∫ x, ψ x * (g1 t * TauCeti.heatKernel t x)) t := by
    intro t (ht : 0 < t)
    have hg1' : HasDerivAt g1 (p * g0 t - g1 t) t := by
      refine ((hasDerivAt_rpow_const (p := p) (Or.inl ht.ne')).mul
        (hasDerivAt_neg t).exp).congr_deriv ?_
      dsimp only [g0, g1]; ring
    have hd := (hg1'.mul (TauCeti.hasDerivAt_heatKernel_convolution_of_hasCompactSupport
      hφ hφc ht 0)).congr_of_eventuallyEq ((eventually_gt_nhds ht).mono fun s hs ↦ hF_eq s hs)
    refine hd.congr_deriv ?_
    have hKcont : Continuous (TauCeti.heatKernel (E := EuclideanSpace ℝ (Fin N)) t) :=
      (TauCeti.contDiff_heatKernel t (k := 0)).continuous
    have hI1 : Integrable (fun x ↦ φ x * TauCeti.heatKernel t x) :=
      (hφ.continuous.mul hKcont).integrable_of_hasCompactSupport hφc.mul_right
    have hI2 : Integrable (fun x ↦ Δ φ x * TauCeti.heatKernel t x) :=
      (hφ.continuous_laplacian.mul hKcont).integrable_of_hasCompactSupport hφc.laplacian.mul_right
    have h1 : ∫ x, ψ x * (g1 t * TauCeti.heatKernel t x) =
        g1 t * ((TauCeti.heatKernel t ⋆ φ) 0 - (TauCeti.heatKernel t ⋆ Δ φ) 0) := by
      have : (fun x ↦ ψ x * (g1 t * TauCeti.heatKernel t x)) =
          fun x ↦ g1 t * (φ x * TauCeti.heatKernel t x - Δ φ x * TauCeti.heatKernel t x) :=
        funext fun x ↦ by dsimp only [ψ]; ring
      rw [this, integral_const_mul, integral_sub hI1 hI2, ← heatKernel_conv_zero,
        ← heatKernel_conv_zero]
    have h0 : ∫ x, φ x * (g0 t * TauCeti.heatKernel t x) =
        g0 t * (TauCeti.heatKernel t ⋆ φ) 0 := by
      rw [heatKernel_conv_zero, ← integral_const_mul]
      exact integral_congr_ae (.of_forall fun x ↦ by ring)
    rw [h1, h0]; ring
  obtain ⟨M, hM⟩ := hφc.exists_bound_of_continuous hφ.continuous
  have htop : Tendsto F atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun s ↦ M * (s ^ p * exp (-1 * s))) ?_ ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
      rw [hF_eq s hs, norm_mul,
        Real.norm_of_nonneg (mul_nonneg (rpow_nonneg hs.le _) (exp_pos _).le),
        neg_one_mul, mul_comm M]
      exact mul_le_mul_of_nonneg_left
        (TauCeti.norm_heatKernel_convolution_le hs (.of_forall hM) 0)
        (mul_nonneg (rpow_nonneg hs.le _) (exp_pos _).le)
    · simpa using (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero p 1 one_pos).const_mul M
  have hbot : ContinuousWithinAt F (Ici 0) 0 := by
    rw [← continuousWithinAt_Ioi_iff_Ici]
    change Tendsto F (𝓝[>] 0) (𝓝 (F 0))
    rw [show F 0 = 0 by simp [F]]
    refine squeeze_zero_norm' (a := fun s ↦ M * s ^ p) ?_ ?_
    · filter_upwards [eventually_mem_nhdsWithin] with s (hs : 0 < s)
      rw [hF_eq s hs, norm_mul,
        Real.norm_of_nonneg (mul_nonneg (rpow_nonneg hs.le _) (exp_pos _).le)]
      calc s ^ p * exp (-s) * ‖(TauCeti.heatKernel s ⋆ φ) 0‖
          ≤ s ^ p * 1 * M := mul_le_mul
            (mul_le_mul_of_nonneg_left (exp_le_one_iff.mpr (by linarith)) (rpow_nonneg hs.le _))
            (TauCeti.norm_heatKernel_convolution_le hs (.of_forall hM) 0)
            (norm_nonneg _) (by positivity)
        _ = M * s ^ p := by ring
    · have hrp : Tendsto (fun s : ℝ ↦ s ^ p) (𝓝[>] 0) (𝓝 0) :=
        ((continuous_rpow_const hp.le).tendsto 0).mono_left nhdsWithin_le_nhds
          |>.trans (by rw [zero_rpow hp.ne'])
      simpa using hrp.const_mul M
  have hI0 : IntegrableOn (fun t : ℝ ↦ p * ∫ x, φ x * (g0 t * TauCeti.heatKernel t x))
      (Ioi 0) volume := hprod0.integral_prod_left.const_mul p
  have hI1 : IntegrableOn (fun t : ℝ ↦ ∫ x, ψ x * (g1 t * TauCeti.heatKernel t x))
      (Ioi 0) volume := hprod1.integral_prod_left
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto hbot hF_deriv (hI0.sub hI1) htop
  rw [integral_sub hI0 hI1] at hftc
  simp only [F, ↓reduceIte, sub_self] at hftc; linarith

end ClassicalPDE

/-! ### 3. Semiconcavity of the exponential kernel -/

section Semiconcavity

/-- **Semiconcavity of the exponential kernel.** In any real inner product space `E`, for every
`z : E`, every unit vector `e : E` (`‖e‖ = 1`), and every step `h : ℝ`,
`exp (-‖z + h • e‖) - 2 * exp (-‖z‖) + exp (-‖z - h • e‖) ≤ h ^ 2`. -/
theorem semiconcavity_exp_neg_norm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (z e : E) (he : ‖e‖ = 1) (h : ℝ) :
    exp (-‖z + h • e‖) - 2 * exp (-‖z‖) + exp (-‖z - h • e‖) ≤ h ^ 2 := by
  set a : ℝ := ⟪z, e⟫_ℝ; set d2 : ℝ := ‖z‖ ^ 2 - a ^ 2
  have hd2 : 0 ≤ d2 := by
    have hcs := abs_real_inner_le_norm z e; rw [he, mul_one] at hcs
    linarith [sq_le_sq.mpr (by rwa [abs_of_nonneg (norm_nonneg z)] : |a| ≤ |‖z‖|)]
  have hnorm_line : ∀ t : ℝ, ‖z + t • e‖ = sqrt ((t + a) ^ 2 + d2) := fun t ↦ by
    have hsq : ‖z + t • e‖ ^ 2 = (t + a) ^ 2 + d2 := by
      rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, he, mul_one, sq_abs, inner_smul_right]
      dsimp [a, d2]; ring
    rw [← hsq, sqrt_sq (norm_nonneg _)]
  have hpos_case : ∀ δ > 0,
      exp (-sqrt ((a + h) ^ 2 + δ)) - 2 * exp (-sqrt (a ^ 2 + δ)) +
        exp (-sqrt ((a - h) ^ 2 + δ)) ≤ h ^ 2 := fun δ hδ ↦ by
    let g : ℝ → ℝ := fun s ↦ (1 / 2 : ℝ) * s ^ 2 - exp (-sqrt (s ^ 2 + δ))
    have hpos : ∀ s : ℝ, 0 < s ^ 2 + δ := fun s ↦ by positivity
    have hsqd : ∀ s : ℝ, HasDerivAt (fun u : ℝ ↦ sqrt (u ^ 2 + δ))
        (s / sqrt (s ^ 2 + δ)) s := fun s ↦
      (((hasDerivAt_pow 2 s).add_const δ).sqrt (hpos s).ne').congr_deriv
        (by field_simp [(sqrt_pos.mpr (hpos s)).ne']; ring)
    have hd1 : ∀ s : ℝ, HasDerivAt g
        (s + s * exp (-sqrt (s ^ 2 + δ)) / sqrt (s ^ 2 + δ)) s := fun s ↦
      (((hasDerivAt_pow 2 s).const_mul (1 / 2 : ℝ)).sub (hsqd s).neg.exp).congr_deriv
        (by dsimp only [Pi.neg_apply]; ring)
    have hd2' : ∀ s : ℝ, HasDerivAt (deriv g)
        (1 + exp (-sqrt (s ^ 2 + δ)) * (δ - s ^ 2 * sqrt (s ^ 2 + δ)) /
          ((s ^ 2 + δ) * sqrt (s ^ 2 + δ))) s := fun s ↦ by
      rw [show deriv g = fun u ↦ u + u * exp (-sqrt (u ^ 2 + δ)) / sqrt (u ^ 2 + δ) from
        funext fun u ↦ (hd1 u).deriv]
      have hnum : HasDerivAt (fun u : ℝ ↦ u * exp (-sqrt (u ^ 2 + δ)))
          (exp (-sqrt (s ^ 2 + δ)) * (1 - s ^ 2 / sqrt (s ^ 2 + δ))) s :=
        ((hasDerivAt_id s).mul (hsqd s).neg.exp).congr_deriv
          (by dsimp only [Pi.neg_apply, id_eq]; ring)
      refine ((hasDerivAt_id s).add (hnum.div (hsqd s) (sqrt_pos.mpr (hpos s)).ne')).congr_deriv ?_
      set r : ℝ := sqrt (s ^ 2 + δ); have hr : r ≠ 0 := (sqrt_pos.mpr (hpos s)).ne'
      have hr2 : s ^ 2 + δ = r ^ 2 := (sq_sqrt (hpos s).le).symm
      rw [hr2]; field_simp [hr]; rw [show δ = r ^ 2 - s ^ 2 by linarith]; ring
    have hconv : ConvexOn ℝ univ g :=
      convexOn_univ_of_deriv2_nonneg (fun s ↦ (hd1 s).differentiableAt)
        (fun s ↦ (hd2' s).differentiableAt) fun s ↦ by
        rw [Function.iterate_succ_apply', Function.iterate_one, (hd2' s).deriv]
        set r : ℝ := sqrt (s ^ 2 + δ); have hr : 0 < r := sqrt_pos.mpr (hpos s)
        have hden : 0 < (s ^ 2 + δ) * r := by positivity
        rw [show 1 + exp (-r) * (δ - s ^ 2 * r) / ((s ^ 2 + δ) * r) =
          ((s ^ 2 + δ) * r + exp (-r) * (δ - s ^ 2 * r)) / ((s ^ 2 + δ) * r) by
            field_simp [hden.ne']]
        refine div_nonneg ?_ hden.le
        rw [← sq_sqrt (hpos s).le]
        have h1 : exp (-r) * (s ^ 2 * r) ≤ 1 * (r ^ 2 * r) :=
          mul_le_mul (exp_le_one_iff.mpr (by linarith))
            (mul_le_mul_of_nonneg_right (by linarith [sq_sqrt (hpos s).le]) hr.le)
            (by positivity) zero_le_one
        linarith [mul_nonneg (exp_pos (-r)).le hδ.le]
    have hmid := hconv.2 (mem_univ (a + h)) (mem_univ (a - h))
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [smul_eq_mul, show (1 / 2 : ℝ) * (a + h) + (1 / 2 : ℝ) * (a - h) = a by ring,
      g] at hmid
    linarith
  have h0 : ‖z‖ = sqrt (a ^ 2 + d2) := by
    simpa [zero_smul, add_zero, zero_add] using hnorm_line 0
  have hp : ‖z + h • e‖ = sqrt ((a + h) ^ 2 + d2) := by rw [hnorm_line h, add_comm h a]
  have hm : ‖z - h • e‖ = sqrt ((a - h) ^ 2 + d2) := by
    rw [show z - h • e = z + (-h) • e by rw [neg_smul, sub_eq_add_neg], hnorm_line (-h),
      show -h + a = a - h by ring]
  rw [h0, hp, hm]
  rcases eq_or_lt_of_le hd2 with hd0 | hdpos
  · rw [← hd0]
    have hcont : Continuous (fun δ : ℝ ↦
        exp (-sqrt ((a + h) ^ 2 + δ)) - 2 * exp (-sqrt (a ^ 2 + δ)) +
          exp (-sqrt ((a - h) ^ 2 + δ))) := by fun_prop
    exact le_of_tendsto ((hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0)))
      (eventually_mem_nhdsWithin.mono fun δ (hδ : 0 < δ) ↦ hpos_case δ hδ)
  · exact hpos_case d2 hdpos

/-- Integrated semiconcavity bound for the exponential potential of any finite measure `μ` on a
real inner product space `E`: for every `x e : E` with `‖e‖ = 1` and `h : ℝ`,
`(∫ y, exp (-‖x + h • e - y‖) ∂μ) - 2 * (∫ y, exp (-‖x - y‖) ∂μ) +
  (∫ y, exp (-‖x - h • e - y‖) ∂μ) ≤ μ.real univ * h ^ 2`. -/
theorem semiconcavity_integral_exp_neg_norm {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [IsFiniteMeasure μ] (x e : E) (he : ‖e‖ = 1) (h : ℝ) :
    (∫ y, exp (-‖x + h • e - y‖) ∂μ) - 2 * (∫ y, exp (-‖x - y‖) ∂μ) +
        (∫ y, exp (-‖x - h • e - y‖) ∂μ) ≤
      μ.real univ * h ^ 2 := by
  have hint : ∀ w : E, Integrable (fun y : E ↦ exp (-‖w - y‖)) μ := fun w ↦
    Integrable.of_bound
      (Real.continuous_exp.comp (continuous_const.sub continuous_id).norm.neg).aestronglyMeasurable
      1 (.of_forall fun y ↦ by
        rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]
        exact exp_le_one_iff.mpr (neg_nonpos.mpr (norm_nonneg _)))
  have h12 : Integrable (fun y : E ↦ exp (-‖x + h • e - y‖) - 2 * exp (-‖x - y‖)) μ :=
    (hint _).sub ((hint _).const_mul 2)
  rw [← integral_const_mul, ← integral_sub (hint _) ((hint _).const_mul 2),
    ← integral_add h12 (hint _)]
  calc ∫ y, (exp (-‖x + h • e - y‖) - 2 * exp (-‖x - y‖) + exp (-‖x - h • e - y‖)) ∂μ
      ≤ ∫ _y : E, h ^ 2 ∂μ := integral_mono (((hint _).sub ((hint _).const_mul 2)).add (hint _))
        (integrable_const _) fun y ↦ by
          rw [show x + h • e - y = (x - y) + h • e by abel,
            show x - h • e - y = (x - y) - h • e by abel]
          exact semiconcavity_exp_neg_norm (x - y) e he h
    _ = μ.real univ * h ^ 2 := by simp [smul_eq_mul]

end Semiconcavity

/-! ### 4. Angular-frequency Fourier transforms -/

section FourierTransforms

private lemma integral_subordinated_heatKernel {N : ℕ} {g : ℝ → ℝ} (hgm : Measurable g)
    (hgnn : ∀ u ∈ Ioi (0 : ℝ), 0 ≤ g u) (hgint : IntegrableOn g (Ioi 0) volume) :
    ∫ x : EuclideanSpace ℝ (Fin N), (∫ u in Ioi (0 : ℝ), g u * TauCeti.heatKernel u x) =
      ∫ u in Ioi (0 : ℝ), g u := by
  rw [← integral_integral_swap (integrable_mul_heatKernel_prod (N := N) hgm hgnn hgint)]
  refine setIntegral_congr_fun measurableSet_Ioi fun u (hu : 0 < u) ↦ ?_
  rw [integral_const_mul, TauCeti.integral_heatKernel hu, mul_one]

private lemma fourier_subordinated_heatKernel {N : ℕ} {g : ℝ → ℝ} (hgm : Measurable g)
    (hgnn : ∀ u ∈ Ioi (0 : ℝ), 0 ≤ g u) (hgint : IntegrableOn g (Ioi 0) volume)
    (ξ : EuclideanSpace ℝ (Fin N)) :
    ∫ x : EuclideanSpace ℝ (Fin N),
        Complex.exp (-(⟪x, ξ⟫_ℝ : ℂ) * Complex.I) *
          ((∫ u in Ioi (0 : ℝ), g u * TauCeti.heatKernel u x : ℝ) : ℂ) =
      ((∫ u in Ioi (0 : ℝ), g u * exp (-u * ‖ξ‖ ^ 2) : ℝ) : ℂ) := by
  have hprod := integrable_mul_heatKernel_prod (N := N) hgm hgnn hgint
  let F : ℝ → EuclideanSpace ℝ (Fin N) → ℂ := fun u x ↦
    Complex.exp (-(⟪x, ξ⟫_ℝ : ℂ) * Complex.I) * ((g u * TauCeti.heatKernel u x : ℝ) : ℂ)
  have hchar : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin N) ↦
      Complex.exp (-(⟪p.2, ξ⟫_ℝ : ℂ) * Complex.I)) :=
    Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp
        (continuous_snd.inner continuous_const)).neg.mul continuous_const)
  have hF_int : Integrable (Function.uncurry F) ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
    refine hprod.norm.mono'
      (hchar.aestronglyMeasurable.mul
        (Complex.continuous_ofReal.comp_aestronglyMeasurable hprod.aestronglyMeasurable))
      (.of_forall fun ⟨u, x⟩ ↦ ?_)
    simp only [F, Function.uncurry_apply_pair, norm_mul, Complex.norm_real]
    rw [show -(⟪x, ξ⟫_ℝ : ℂ) * Complex.I = ((-⟪x, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, one_mul]
  have hrew : ∀ x : EuclideanSpace ℝ (Fin N),
      Complex.exp (-(⟪x, ξ⟫_ℝ : ℂ) * Complex.I) *
        ((∫ u in Ioi (0 : ℝ), g u * TauCeti.heatKernel u x : ℝ) : ℂ) =
      ∫ u in Ioi (0 : ℝ), F u x := fun x ↦ by
    rw [← integral_complex_ofReal, ← integral_const_mul]
  simp_rw [hrew]; rw [← integral_integral_swap hF_int, ← integral_complex_ofReal]
  refine setIntegral_congr_fun measurableSet_Ioi fun u (hu : 0 < u) ↦ ?_
  have hfac : ∀ x : EuclideanSpace ℝ (Fin N), F u x = ((g u : ℝ) : ℂ) *
      (Complex.exp (-(⟪x, ξ⟫_ℝ * Complex.I)) • (TauCeti.heatKernel u x : ℂ)) := fun x ↦ by
    simp only [F, Complex.ofReal_mul, smul_eq_mul]
    rw [show -(⟪x, ξ⟫_ℝ : ℂ) * Complex.I = -(⟪x, ξ⟫_ℝ * Complex.I) by ring]; ring
  simp_rw [hfac, integral_const_mul]
  rw [TauCeti.integral_exp_smul_eq_fourier, TauCeti.fourier_heatKernel hu, norm_smul,
    Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (by positivity : (0 : ℝ) < 2 * π)), mul_pow,
    inv_pow, ← Complex.ofReal_mul]
  congr 3; field_simp [pi_ne_zero]; ring

/-- **Angular-frequency Fourier transform of `K(x) = exp (-‖x‖)`** on `EuclideanSpace ℝ (Fin N)`:
`∫ x, exp (-i ⟪x, ξ⟫) * exp (-‖x‖)` equals
`2^N * π^((N - 1)/2) * Γ((N + 1)/2) / (1 + ‖ξ‖²)^((N + 1)/2)`. -/
theorem integral_cexp_neg_inner_mul_exp_neg_norm (N : ℕ) (ξ : EuclideanSpace ℝ (Fin N)) :
    ∫ x : EuclideanSpace ℝ (Fin N),
        Complex.exp (-(⟪x, ξ⟫_ℝ : ℂ) * Complex.I) * (exp (-‖x‖) : ℂ) =
      (((2 : ℝ) ^ N * π ^ (((N : ℝ) - 1) / 2) * Gamma (((N : ℝ) + 1) / 2) /
        (1 + ‖ξ‖ ^ 2) ^ (((N : ℝ) + 1) / 2) : ℝ) : ℂ) := by
  have hm := Real.integral_cexp_neg_inner_mul_maternCorrelation
    (E := EuclideanSpace ℝ (Fin N)) (ν := 1 / 2) (a := 1) (by norm_num) one_pos ξ
  rw [finrank_euclideanSpace_fin] at hm
  have hm' : ∫ x : EuclideanSpace ℝ (Fin N),
      Complex.exp (-(⟪ξ, x⟫_ℝ : ℂ) * Complex.I) * (maternCorrelation (1 / 2) 1 x : ℂ) =
      (((2 * π) ^ (N : ℝ) * maternSpectralDensity N (1 / 2) 1 ξ : ℝ) : ℂ) := by
    have hmul := congrArg (fun z : ℂ ↦ ((2 * π) ^ (N : ℝ) : ℝ) • z) hm
    rw [smul_smul, ← rpow_add (by positivity : (0 : ℝ) < 2 * π), add_neg_cancel, rpow_zero,
      one_smul, Complex.real_smul, ← Complex.ofReal_mul] at hmul
    exact hmul
  have hcongr :
      (∫ x : EuclideanSpace ℝ (Fin N),
          Complex.exp (-(⟪x, ξ⟫_ℝ : ℂ) * Complex.I) * (exp (-‖x‖) : ℂ)) =
      ∫ x : EuclideanSpace ℝ (Fin N),
          Complex.exp (-(⟪ξ, x⟫_ℝ : ℂ) * Complex.I) * (maternCorrelation (1 / 2) 1 x : ℂ) :=
    integral_congr_ae (.of_forall fun x ↦ by
      dsimp only; rw [real_inner_comm, maternCorrelation_one_half one_pos x, neg_one_mul])
  rw [hcongr, hm', maternSpectralDensity_def]; congr 1
  rw [Gamma_one_half_eq, one_rpow, one_pow,
    show (1 / 2 : ℝ) + (N : ℝ) / 2 = ((N : ℝ) + 1) / 2 by ring,
    mul_rpow zero_le_two pi_pos.le, rpow_natCast]
  have hpi_rat : π ^ (N : ℝ) / (π ^ ((N : ℝ) / 2) * sqrt π) = π ^ (((N : ℝ) - 1) / 2) := by
    rw [sqrt_eq_rpow, ← rpow_add pi_pos, ← rpow_sub pi_pos]; congr 1; ring
  calc (2 : ℝ) ^ N * π ^ (N : ℝ) *
        (Gamma (((N : ℝ) + 1) / 2) / (π ^ ((N : ℝ) / 2) * sqrt π) *
          (1 / (1 + ‖ξ‖ ^ 2) ^ (((N : ℝ) + 1) / 2)))
      = (2 : ℝ) ^ N * (π ^ (N : ℝ) / (π ^ ((N : ℝ) / 2) * sqrt π)) *
          Gamma (((N : ℝ) + 1) / 2) / (1 + ‖ξ‖ ^ 2) ^ (((N : ℝ) + 1) / 2) := by ring
    _ = (2 : ℝ) ^ N * π ^ (((N : ℝ) - 1) / 2) * Gamma (((N : ℝ) + 1) / 2) /
          (1 + ‖ξ‖ ^ 2) ^ (((N : ℝ) + 1) / 2) := by rw [hpi_rat]

/-- In dimension `N = 2`, the angular-frequency Fourier transform of `K(x) = exp (-‖x‖)` equals
`2 * π * (1 + ‖ξ‖ ^ 2) ^ (-(3 : ℝ) / 2)`. -/
theorem integral_cexp_neg_inner_mul_exp_neg_norm_two (ξ : EuclideanSpace ℝ (Fin 2)) :
    ∫ x : EuclideanSpace ℝ (Fin 2),
        Complex.exp (-(⟪x, ξ⟫_ℝ : ℂ) * Complex.I) * (exp (-‖x‖) : ℂ) =
      ((2 * π * (1 + ‖ξ‖ ^ 2) ^ (-(3 : ℝ) / 2) : ℝ) : ℂ) := by
  rw [integral_cexp_neg_inner_mul_exp_neg_norm]; congr 1
  have hγ : Gamma (((2 : ℕ) + 1 : ℝ) / 2) = sqrt π / 2 := by
    rw [show (((2 : ℕ) + 1 : ℝ) / 2) = 1 / 2 + 1 by norm_num, Gamma_add_one (by norm_num),
      Gamma_one_half_eq]; ring
  have hpi : π ^ ((((2 : ℕ) : ℝ) - 1) / 2) = sqrt π := by
    rw [show (((2 : ℕ) : ℝ) - 1) / 2 = 1 / 2 by norm_num, ← sqrt_eq_rpow]
  have hden : (1 + ‖ξ‖ ^ 2) ^ (-(3 : ℝ) / 2) = ((1 + ‖ξ‖ ^ 2) ^ (((2 : ℕ) + 1 : ℝ) / 2))⁻¹ := by
    rw [show -(3 : ℝ) / 2 = -(((2 : ℕ) + 1 : ℝ) / 2) by norm_num, rpow_neg (by positivity)]
  rw [hγ, hpi, hden, div_eq_mul_inv]
  linear_combination 2 * ((1 + ‖ξ‖ ^ 2) ^ (((2 : ℕ) + 1 : ℝ) / 2))⁻¹ * mul_self_sqrt pi_pos.le

/-- In dimension `N = 3`, the angular-frequency Fourier transform of `K(x) = exp (-‖x‖)` equals
`8 * π * (1 + ‖ξ‖ ^ 2) ^ (-2 : ℤ)`. -/
theorem integral_cexp_neg_inner_mul_exp_neg_norm_three (ξ : EuclideanSpace ℝ (Fin 3)) :
    ∫ x : EuclideanSpace ℝ (Fin 3),
        Complex.exp (-(⟪x, ξ⟫_ℝ : ℂ) * Complex.I) * (exp (-‖x‖) : ℂ) =
      ((8 * π * (1 + ‖ξ‖ ^ 2) ^ (-2 : ℤ) : ℝ) : ℂ) := by
  rw [integral_cexp_neg_inner_mul_exp_neg_norm]; congr 1
  rw [show (((3 : ℕ) : ℝ) - 1) / 2 = 1 by norm_num, show (((3 : ℕ) : ℝ) + 1) / 2 = 2 by norm_num,
    rpow_one, Gamma_two, rpow_two, zpow_neg, zpow_two, div_eq_mul_inv]; ring

private lemma yukawaReg2D_eq_subordinated {ε : ℝ} (x : EuclideanSpace ℝ (Fin 2))
    (hpos : 0 < ‖x‖ ^ 2 + ε ^ 2) :
    exp (-sqrt (‖x‖ ^ 2 + ε ^ 2)) / sqrt (‖x‖ ^ 2 + ε ^ 2) =
      2 * sqrt π * ∫ u in Ioi (0 : ℝ),
        u ^ (-(1 : ℝ) / 2) * exp (-u - ε ^ 2 / (4 * u)) * TauCeti.heatKernel u x := by
  have hz : 0 < sqrt (‖x‖ ^ 2 + ε ^ 2) := sqrt_pos.mpr hpos
  have h3 := integral_rpow_neg_three_halves_exp (α := (1 : ℝ))
    (ζ := (‖x‖ ^ 2 + ε ^ 2) / 4) one_pos (by positivity)
  have hsr4 : sqrt 4 = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, sqrt_sq zero_le_two]
  rw [div_div_eq_mul_div, mul_comm π 4, sqrt_div (by positivity), sqrt_mul (by norm_num), hsr4,
    one_mul, sqrt_div (by positivity), hsr4] at h3
  have hint_eq : ∫ u in Ioi (0 : ℝ),
      u ^ (-(1 : ℝ) / 2) * exp (-u - ε ^ 2 / (4 * u)) * TauCeti.heatKernel u x =
    (4 * π)⁻¹ * ∫ u in Ioi (0 : ℝ),
      u ^ (-(3 : ℝ) / 2) * exp (-1 * u - (‖x‖ ^ 2 + ε ^ 2) / 4 / u) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun u (hu : 0 < u) ↦ ?_
    rw [TauCeti.heatKernel_apply, finrank_euclideanSpace_fin,
      show -((2 : ℕ) : ℝ) / 2 = -1 by norm_num, rpow_neg_one, mul_inv]
    have hup : u ^ (-(1 : ℝ) / 2) * u⁻¹ = u ^ (-(3 : ℝ) / 2) := by
      rw [← rpow_neg_one, ← rpow_add hu]; congr 1; ring
    have hexp : exp (-u - ε ^ 2 / (4 * u)) * exp (-‖x‖ ^ 2 / (4 * u)) =
        exp (-1 * u - (‖x‖ ^ 2 + ε ^ 2) / 4 / u) := by
      rw [← exp_add]; congr 1; field_simp [hu.ne']; ring
    rw [← hup, ← hexp]; ring
  rw [hint_eq, h3, show -2 * (sqrt (‖x‖ ^ 2 + ε ^ 2) / 2) = -sqrt (‖x‖ ^ 2 + ε ^ 2) by ring]
  field_simp [pi_ne_zero, hz.ne']; rw [sq_sqrt pi_pos.le]; ring

private lemma integrable_yukawa2D :
    Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ exp (-‖x‖) / ‖x‖) := by
  have hprod := integrable_mul_heatKernel_prod (N := 2)
    (g := fun u : ℝ ↦ u ^ (-(1 : ℝ) / 2) * exp (-u))
    ((measurable_id.pow_const _).mul (continuous_exp.comp continuous_neg).measurable)
    (fun u (hu : 0 < u) ↦ by positivity)
    (by simpa [show -(1 : ℝ) / 2 = (1 / 2 : ℝ) - 1 by ring, mul_comm] using
      GammaIntegral_convergent (s := 1 / 2) (by norm_num))
  refine (hprod.integral_prod_right.const_mul (2 * sqrt π)).congr ?_
  filter_upwards [(volume : Measure (EuclideanSpace ℝ (Fin 2))).ae_ne 0] with x hx
  have h := yukawaReg2D_eq_subordinated (ε := 0) x (by positivity)
  simpa [zero_div, sub_zero, sqrt_sq (norm_nonneg x)] using h.symm

/-- **2D angular-frequency Fourier transform of the regularized Yukawa kernel**
`L_ε(x) = exp (-√(‖x‖² + ε²)) / √(‖x‖² + ε²)` for `ε > 0`:
`∫ x, exp (-i ⟪x, ξ⟫) * L_ε(x) = 2 * π * exp (-ε * √(1 + ‖ξ‖²)) / √(1 + ‖ξ‖²)`. -/
theorem integral_cexp_neg_inner_mul_yukawaReg2D {ε : ℝ} (hε : 0 < ε)
    (ξ : EuclideanSpace ℝ (Fin 2)) :
    ∫ x : EuclideanSpace ℝ (Fin 2),
        Complex.exp (-(⟪x, ξ⟫_ℝ : ℂ) * Complex.I) *
          ((exp (-sqrt (‖x‖ ^ 2 + ε ^ 2)) / sqrt (‖x‖ ^ 2 + ε ^ 2) : ℝ) : ℂ) =
      ((2 * π * exp (-ε * sqrt (1 + ‖ξ‖ ^ 2)) / sqrt (1 + ‖ξ‖ ^ 2) : ℝ) : ℂ) := by
  let g : ℝ → ℝ := fun u ↦ u ^ (-(1 : ℝ) / 2) * exp (-u - ε ^ 2 / (4 * u))
  have hgm : Measurable g := (measurable_id.pow_const _).mul (continuous_exp.measurable.comp
    (measurable_id.neg.sub (measurable_const.div (measurable_const.mul measurable_id))))
  have hgnn : ∀ u ∈ Ioi (0 : ℝ), 0 ≤ g u := fun u (hu : 0 < u) ↦ by dsimp [g]; positivity
  have hgint : IntegrableOn g (Ioi 0) volume := by
    refine ((GammaIntegral_convergent (s := 1 / 2) (by norm_num)).congr_fun
      (fun _ _ ↦ mul_comm _ _) measurableSet_Ioi).mono' hgm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
    dsimp only [g]
    rw [Real.norm_of_nonneg (by positivity), show -(1 : ℝ) / 2 = (1 / 2 : ℝ) - 1 by ring,
      show -u - ε ^ 2 / (4 * u) = -u + -(ε ^ 2 / (4 * u)) by ring, exp_add]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (exp_pos _).le
      (exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))) (rpow_nonneg hu.le _)
  have hrew : (∫ x : EuclideanSpace ℝ (Fin 2),
      Complex.exp (-(⟪x, ξ⟫_ℝ : ℂ) * Complex.I) *
        ((exp (-sqrt (‖x‖ ^ 2 + ε ^ 2)) / sqrt (‖x‖ ^ 2 + ε ^ 2) : ℝ) : ℂ)) =
      ((2 * sqrt π : ℝ) : ℂ) * ∫ x : EuclideanSpace ℝ (Fin 2),
        Complex.exp (-(⟪x, ξ⟫_ℝ : ℂ) * Complex.I) *
          ((∫ u in Ioi (0 : ℝ), g u * TauCeti.heatKernel u x : ℝ) : ℂ) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only; rw [yukawaReg2D_eq_subordinated x (by positivity), Complex.ofReal_mul]; ring
  rw [hrew, fourier_subordinated_heatKernel hgm hgnn hgint ξ, ← Complex.ofReal_mul]; congr 1
  have hcongr : ∫ u in Ioi (0 : ℝ), g u * exp (-u * ‖ξ‖ ^ 2) =
      ∫ u in Ioi (0 : ℝ), u ^ (-(1 : ℝ) / 2) * exp (-(1 + ‖ξ‖ ^ 2) * u - ε ^ 2 / 4 / u) :=
    setIntegral_congr_fun measurableSet_Ioi fun u (hu : 0 < u) ↦ by
      dsimp only [g]; rw [mul_assoc, ← exp_add]; congr 2; field_simp [hu.ne']; ring
  rw [hcongr, integral_rpow_neg_half_exp (by positivity : 0 < 1 + ‖ξ‖ ^ 2)
    (by positivity : 0 < ε ^ 2 / 4), sqrt_div pi_pos.le, sqrt_mul (by positivity),
    sqrt_div (sq_nonneg ε), sqrt_sq hε.le,
    show sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, sqrt_sq zero_le_two],
    show -2 * (sqrt (1 + ‖ξ‖ ^ 2) * (ε / 2)) = -ε * sqrt (1 + ‖ξ‖ ^ 2) by ring]
  field_simp [(sqrt_pos.mpr (by positivity : 0 < 1 + ‖ξ‖ ^ 2)).ne']; rw [sq_sqrt pi_pos.le]

/-- **2D angular-frequency Fourier transform of the Yukawa kernel** `L(x) = exp (-‖x‖) / ‖x‖`:
`∫ x, exp (-i ⟪x, ξ⟫) * (exp (-‖x‖) / ‖x‖) = 2 * π / √(1 + ‖ξ‖²)`. -/
theorem integral_cexp_neg_inner_mul_exp_neg_norm_div_norm_two (ξ : EuclideanSpace ℝ (Fin 2)) :
    ∫ x : EuclideanSpace ℝ (Fin 2),
        Complex.exp (-(⟪x, ξ⟫_ℝ : ℂ) * Complex.I) * ((exp (-‖x‖) / ‖x‖ : ℝ) : ℂ) =
      ((2 * π / sqrt (1 + ‖ξ‖ ^ 2) : ℝ) : ℂ) := by
  let g : ℝ → ℝ := fun u ↦ u ^ (-(1 : ℝ) / 2) * exp (-u)
  have hgm : Measurable g :=
    (measurable_id.pow_const _).mul (continuous_exp.comp continuous_neg).measurable
  have hgnn : ∀ u ∈ Ioi (0 : ℝ), 0 ≤ g u := fun u (hu : 0 < u) ↦ by dsimp [g]; positivity
  have hgint : IntegrableOn g (Ioi 0) volume := by
    simpa [g, show -(1 : ℝ) / 2 = (1 / 2 : ℝ) - 1 by ring, mul_comm] using
      GammaIntegral_convergent (s := 1 / 2) (by norm_num)
  have hrew : (∫ x : EuclideanSpace ℝ (Fin 2),
      Complex.exp (-(⟪x, ξ⟫_ℝ : ℂ) * Complex.I) * ((exp (-‖x‖) / ‖x‖ : ℝ) : ℂ)) =
      ((2 * sqrt π : ℝ) : ℂ) * ∫ x : EuclideanSpace ℝ (Fin 2),
        Complex.exp (-(⟪x, ξ⟫_ℝ : ℂ) * Complex.I) *
          ((∫ u in Ioi (0 : ℝ), g u * TauCeti.heatKernel u x : ℝ) : ℂ) := by
    rw [← integral_const_mul]; refine integral_congr_ae ?_
    filter_upwards [(volume : Measure (EuclideanSpace ℝ (Fin 2))).ae_ne 0] with x hx
    have h := yukawaReg2D_eq_subordinated (ε := 0) x (by positivity)
    simp only [sq, mul_zero, add_zero, zero_div, sub_zero, sqrt_mul_self (norm_nonneg x)] at h
    rw [h, Complex.ofReal_mul]; ring
  rw [hrew, fourier_subordinated_heatKernel hgm hgnn hgint ξ, ← Complex.ofReal_mul]; congr 1
  have hcongr : ∫ u in Ioi (0 : ℝ), g u * exp (-u * ‖ξ‖ ^ 2) =
      ∫ u in Ioi (0 : ℝ), u ^ ((1 / 2 : ℝ) - 1) * exp (-((1 + ‖ξ‖ ^ 2) * u)) :=
    setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ by
      dsimp only [g]; rw [mul_assoc, ← exp_add, show -(1 : ℝ) / 2 = (1 / 2 : ℝ) - 1 by ring]
      congr 2; ring
  have hgam := integral_rpow_mul_exp_neg_mul_Ioi (a := 1 / 2) (r := 1 + ‖ξ‖ ^ 2)
    (by norm_num) (by positivity)
  rw [hcongr, hgam, Gamma_one_half_eq, ← sqrt_eq_rpow, sqrt_div zero_le_one, sqrt_one]
  field_simp [(sqrt_pos.mpr (by positivity : 0 < 1 + ‖ξ‖ ^ 2)).ne']; rw [sq_sqrt pi_pos.le]

end FourierTransforms

/-! ### 5. 3D spherical shell kernels, biharmonic Green identity, and radial regularity -/

section ShellAndBiharmonic3D

/-- Explicit 3D spherical shell average of the exponential kernel `K(x) = exp (-‖x‖)` between
radii `r` and `t`. -/
def shellExpKernel3D (r t : ℝ) : ℝ :=
  if r = 0 then exp (-t)
  else if t = 0 then exp (-r)
  else ((1 + |r - t|) * exp (-|r - t|) - (1 + r + t) * exp (-(r + t))) / (2 * r * t)

/-- Unfolding lemma for `shellExpKernel3D`. -/
theorem shellExpKernel3D_def (r t : ℝ) :
    shellExpKernel3D r t =
      if r = 0 then exp (-t)
      else if t = 0 then exp (-r)
      else ((1 + |r - t|) * exp (-|r - t|) - (1 + r + t) * exp (-(r + t))) / (2 * r * t) := by
  rfl

@[simp]
theorem shellExpKernel3D_zero_left (t : ℝ) : shellExpKernel3D 0 t = exp (-t) := by
  simp [shellExpKernel3D]

@[simp]
theorem shellExpKernel3D_zero_right (r : ℝ) : shellExpKernel3D r 0 = exp (-r) := by
  by_cases hr : r = 0 <;> simp [shellExpKernel3D, hr]

theorem shellExpKernel3D_symm (r t : ℝ) : shellExpKernel3D r t = shellExpKernel3D t r := by
  by_cases hr : r = 0
  · simp [hr]
  · by_cases ht : t = 0
    · simp [ht]
    · simp only [shellExpKernel3D, hr, ht, ↓reduceIte, abs_sub_comm]; ring_nf

/-- Explicit 3D spherical shell average of the Yukawa kernel `L(x) = exp (-‖x‖) / ‖x‖` between
radii `r` and `t`. -/
def shellYukawaKernel3D (r t : ℝ) : ℝ :=
  if r = 0 then exp (-t) / t
  else if t = 0 then exp (-r) / r
  else (exp (-|r - t|) - exp (-(r + t))) / (2 * r * t)

/-- Unfolding lemma for `shellYukawaKernel3D`. -/
theorem shellYukawaKernel3D_def (r t : ℝ) :
    shellYukawaKernel3D r t =
      if r = 0 then exp (-t) / t
      else if t = 0 then exp (-r) / r
      else (exp (-|r - t|) - exp (-(r + t))) / (2 * r * t) := by
  rfl

@[simp]
theorem shellYukawaKernel3D_zero_left (t : ℝ) : shellYukawaKernel3D 0 t = exp (-t) / t := by
  simp [shellYukawaKernel3D]

@[simp]
theorem shellYukawaKernel3D_zero_right (r : ℝ) : shellYukawaKernel3D r 0 = exp (-r) / r := by
  by_cases hr : r = 0 <;> simp [shellYukawaKernel3D, hr]

theorem shellYukawaKernel3D_symm (r t : ℝ) : shellYukawaKernel3D r t = shellYukawaKernel3D t r := by
  by_cases hr : r = 0
  · simp [hr]
  · by_cases ht : t = 0
    · simp [ht]
    · simp only [shellYukawaKernel3D, hr, ht, ↓reduceIte, abs_sub_comm]; ring_nf

private lemma integral_uniformSphereMeasure_inner_three (x : EuclideanSpace ℝ (Fin 3))
    {f : ℝ → ℝ} (hf : Measurable f) :
    ∫ u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        f ⟪x, (u : EuclideanSpace ℝ (Fin 3))⟫_ℝ
        ∂(TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))) =
      ∫ s in (0 : ℝ)..(1 : ℝ), f (‖x‖ * (-1 + 2 * s)) := by
  have hmap := TauCeti.Probability.map_inner_uniformSphereMeasure
    (E := EuclideanSpace ℝ (Fin 3)) (by rw [finrank_euclideanSpace_fin]; norm_num) x
  rw [finrank_euclideanSpace_fin, show ((3 : ℕ) : ℝ) - 1 = 2 by norm_num,
    div_self two_ne_zero] at hmap
  have h1 := (integral_map (φ := fun u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
      ⟪x, (u : EuclideanSpace ℝ (Fin 3))⟫_ℝ)
    (μ := TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3)))
    (continuous_const.inner continuous_subtype_val).measurable.aemeasurable
    hf.aestronglyMeasurable).symm
  rw [hmap] at h1
  rw [h1, integral_map (μ := ProbabilityTheory.betaMeasure 1 1)
    (by fun_prop : Continuous fun s : ℝ ↦ ‖x‖ * (-1 + 2 * s)).aemeasurable
    hf.aestronglyMeasurable,
    TauCeti.Probability.integral_betaMeasure_eq_one_div_beta_smul zero_lt_one zero_lt_one]
  have hbeta11 : ProbabilityTheory.beta 1 1 = 1 := by
    rw [ProbabilityTheory.beta, Gamma_one, one_mul, show (1 : ℝ) + 1 = 2 by norm_num, Gamma_two,
      div_one]
  simp only [hbeta11, div_one, sub_self, rpow_zero, mul_one, one_smul]
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]

private lemma norm_sub_smul_sphere {x : EuclideanSpace ℝ (Fin 3)} {r t : ℝ} (hr : ‖x‖ = r)
    (ht : 0 ≤ t) (u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    ‖x - t • (u : EuclideanSpace ℝ (Fin 3))‖ =
      sqrt (r ^ 2 + t ^ 2 - 2 * t * ⟪x, (u : EuclideanSpace ℝ (Fin 3))⟫_ℝ) := by
  have hsq : ‖x - t • (u : EuclideanSpace ℝ (Fin 3))‖ ^ 2 =
      r ^ 2 + t ^ 2 - 2 * t * ⟪x, (u : EuclideanSpace ℝ (Fin 3))⟫_ℝ := by
    rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg ht, mem_sphere_zero_iff_norm.mp u.2,
      mul_one, hr, inner_smul_right]; ring
  rw [← hsq, sqrt_sq (norm_nonneg _)]

private lemma hasDerivAt_sqrt_sub_quad {r t s : ℝ} (hpos : 0 < (r + t) ^ 2 - 4 * r * t * s) :
    HasDerivAt (fun u : ℝ ↦ sqrt ((r + t) ^ 2 - 4 * r * t * u))
      (-(2 * r * t) / sqrt ((r + t) ^ 2 - 4 * r * t * s)) s := by
  have hlin : HasDerivAt (fun u : ℝ ↦ (r + t) ^ 2 - 4 * r * t * u) (-(4 * r * t)) s :=
    ((hasDerivAt_const s ((r + t) ^ 2)).sub ((hasDerivAt_id' s).const_mul (4 * r * t))).congr_deriv
      (by ring)
  refine (hlin.sqrt hpos.ne').congr_deriv ?_; field_simp [(sqrt_pos.mpr hpos).ne']; ring

/-- **3D spherical average of `exp (-‖x - y‖)` over the sphere `‖y‖ = t`**:
for `‖x‖ = r` and `0 ≤ t`,
`∫ u, exp (-‖x - t • u‖) ∂σ = shellExpKernel3D r t`. -/
theorem integral_uniformSphereMeasure_exp_neg_norm_three
    {x : EuclideanSpace ℝ (Fin 3)} {r t : ℝ} (hr : ‖x‖ = r) (ht : 0 ≤ t) :
    ∫ u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        exp (-‖x - t • (u : EuclideanSpace ℝ (Fin 3))‖)
        ∂(TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))) =
      shellExpKernel3D r t := by
  by_cases hr0 : r = 0
  · have hx0 : x = 0 := norm_eq_zero.mp (hr.trans hr0)
    simp only [hx0, zero_sub, norm_neg, norm_smul, Real.norm_of_nonneg ht,
      hr0, shellExpKernel3D_zero_left]
    simp_rw [fun u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦ mem_sphere_zero_iff_norm.mp u.2,
      mul_one]
    rw [integral_const, probReal_univ, one_smul]
  · by_cases ht0 : t = 0
    · simp [ht0, hr]
    · have hrp : 0 < r := lt_of_le_of_ne (hr ▸ norm_nonneg x) (Ne.symm hr0)
      have htp : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
      simp_rw [norm_sub_smul_sphere hr ht]
      let f : ℝ → ℝ := fun y ↦ exp (-sqrt (r ^ 2 + t ^ 2 - 2 * t * y))
      rw [integral_uniformSphereMeasure_inner_three x (by fun_prop : Continuous f).measurable, hr]
      simp_rw [f, show ∀ s : ℝ, r ^ 2 + t ^ 2 - 2 * t * (r * (-1 + 2 * s)) =
        (r + t) ^ 2 - 4 * r * t * s from fun s ↦ by ring]
      let F : ℝ → ℝ := fun s ↦
        (1 + sqrt ((r + t) ^ 2 - 4 * r * t * s)) *
          exp (-sqrt ((r + t) ^ 2 - 4 * r * t * s)) / (2 * r * t)
      have hFderiv : ∀ s ∈ Ioo (0 : ℝ) 1,
          HasDerivAt F (exp (-sqrt ((r + t) ^ 2 - 4 * r * t * s))) s := fun s hs ↦ by
        have hpos : 0 < (r + t) ^ 2 - 4 * r * t * s := by
          have : 0 < 4 * r * t * (1 - s) := mul_pos (by positivity) (sub_pos.mpr hs.2)
          nlinarith [sq_nonneg (r - t)]
        have hsq := hasDerivAt_sqrt_sub_quad hpos
        refine ((((hasDerivAt_const s (1 : ℝ)).add hsq).mul hsq.neg.exp).div_const
          (2 * r * t)).congr_deriv ?_
        dsimp only [Pi.add_apply, Pi.neg_apply, zero_add]
        have hne : sqrt ((r + t) ^ 2 - 4 * r * t * s) ≠ 0 := (sqrt_pos.mpr hpos).ne'
        set v : ℝ := sqrt ((r + t) ^ 2 - 4 * r * t * s)
        field_simp [hne, hrp.ne', htp.ne']; ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
        (by dsimp [F]; fun_prop : Continuous F).continuousOn hFderiv
        (Continuous.intervalIntegrable (by fun_prop) 0 1)]
      have h0 : sqrt ((r + t) ^ 2 - 4 * r * t * 0) = r + t := by
        rw [mul_zero, sub_zero, sqrt_sq (by linarith)]
      have h1 : sqrt ((r + t) ^ 2 - 4 * r * t * 1) = |r - t| := by
        rw [show (r + t) ^ 2 - 4 * r * t * 1 = (r - t) ^ 2 by ring, sqrt_sq_eq_abs]
      simp only [F, h0, h1, shellExpKernel3D, hr0, ht0, ↓reduceIte]; ring

/-- **3D spherical average of the Yukawa kernel `exp (-‖x - y‖) / ‖x - y‖` over `‖y‖ = t`**:
for `‖x‖ = r`, `0 < r`, `0 < t`, `r ≠ t`,
`∫ u, exp (-‖x - t • u‖) / ‖x - t • u‖ ∂σ = shellYukawaKernel3D r t`. -/
theorem integral_uniformSphereMeasure_exp_neg_norm_div_norm_three
    {x : EuclideanSpace ℝ (Fin 3)} {r t : ℝ} (hr : ‖x‖ = r) (hrp : 0 < r) (htp : 0 < t)
    (hne : r ≠ t) :
    ∫ u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        exp (-‖x - t • (u : EuclideanSpace ℝ (Fin 3))‖) /
          ‖x - t • (u : EuclideanSpace ℝ (Fin 3))‖
        ∂(TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))) =
      shellYukawaKernel3D r t := by
  simp_rw [norm_sub_smul_sphere hr htp.le]
  let f : ℝ → ℝ := fun y ↦
    exp (-sqrt (r ^ 2 + t ^ 2 - 2 * t * y)) / sqrt (r ^ 2 + t ^ 2 - 2 * t * y)
  have hfmeas : Measurable f :=
    (continuous_exp.measurable.comp (continuous_sqrt.measurable.comp
      (measurable_const.sub (measurable_const.mul measurable_id))).neg).div
      (continuous_sqrt.measurable.comp (measurable_const.sub (measurable_const.mul measurable_id)))
  rw [integral_uniformSphereMeasure_inner_three x hfmeas, hr]
  simp_rw [f, show ∀ s : ℝ, r ^ 2 + t ^ 2 - 2 * t * (r * (-1 + 2 * s)) =
    (r + t) ^ 2 - 4 * r * t * s from fun s ↦ by ring]
  have hpos_on : ∀ s ∈ Icc (0 : ℝ) 1, 0 < (r + t) ^ 2 - 4 * r * t * s := fun s hs ↦ by
    have : 0 < (r - t) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
    have : 0 ≤ 4 * r * t * (1 - s) := mul_nonneg (by positivity) (sub_nonneg.mpr hs.2)
    nlinarith
  let F : ℝ → ℝ := fun s ↦ exp (-sqrt ((r + t) ^ 2 - 4 * r * t * s)) / (2 * r * t)
  have hFderiv : ∀ s ∈ uIcc (0 : ℝ) 1, HasDerivAt F
      (exp (-sqrt ((r + t) ^ 2 - 4 * r * t * s)) / sqrt ((r + t) ^ 2 - 4 * r * t * s)) s :=
    fun s hs ↦ by
      have hpos := hpos_on s (uIcc_of_le (zero_le_one (α := ℝ)) ▸ hs)
      refine ((hasDerivAt_sqrt_sub_quad hpos).neg.exp.div_const (2 * r * t)).congr_deriv ?_
      dsimp only [Pi.neg_apply]; field_simp [(sqrt_pos.mpr hpos).ne', hrp.ne', htp.ne']
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hFderiv (ContinuousOn.intervalIntegrable (by
    rw [uIcc_of_le zero_le_one]
    exact ContinuousOn.div (by fun_prop) (by fun_prop) fun s hs ↦
      (sqrt_pos.mpr (hpos_on s hs)).ne'))]
  have h0 : sqrt ((r + t) ^ 2 - 4 * r * t * 0) = r + t := by
    rw [mul_zero, sub_zero, sqrt_sq (by linarith)]
  have h1 : sqrt ((r + t) ^ 2 - 4 * r * t * 1) = |r - t| := by
    rw [show (r + t) ^ 2 - 4 * r * t * 1 = (r - t) ^ 2 by ring, sqrt_sq_eq_abs]
  simp only [F, h0, h1, shellYukawaKernel3D, hrp.ne', htp.ne', ↓reduceIte]; ring

/-- **3D distributional biharmonic Green identity**: for every `C⁴` compactly supported test
function `φ` on `EuclideanSpace ℝ (Fin 3)`,
`∫ x, (φ x - 2 * Δ φ x + Δ (Δ φ) x) * exp (-‖x‖) = 8 * π * φ 0`. -/
theorem integral_biharmonic_mul_exp_neg_norm_three
    {φ : EuclideanSpace ℝ (Fin 3) → ℝ} (hφ : ContDiff ℝ 4 φ) (hφc : HasCompactSupport φ) :
    ∫ x : EuclideanSpace ℝ (Fin 3), (φ x - 2 * Δ φ x + Δ (Δ φ) x) * exp (-‖x‖) =
      8 * π * φ 0 := by
  let ψ : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦ φ x - Δ φ x
  have hΔφ : ContDiff ℝ 2 (Δ φ) := hφ.laplacian (by norm_num)
  have hψ : ContDiff ℝ 2 ψ := (hφ.of_le (by norm_num)).sub hΔφ
  have hψc : HasCompactSupport ψ := hφc.sub hφc.laplacian
  have h1 := integral_sub_laplacian_mul_exp_neg_norm (N := 3) (by norm_num) hψ hψc
  have hΔψ : ∀ x, ψ x - Δ ψ x = φ x - 2 * Δ φ x + Δ (Δ φ) x := fun x ↦ by
    have hsub : Δ ψ x = Δ φ x - Δ (Δ φ) x := by
      change Δ (φ - Δ φ) x = _
      exact (hφ.of_le (by norm_num)).contDiffAt.laplacian_sub hΔφ.contDiffAt
    dsimp only [ψ]; linarith
  simp_rw [hΔψ] at h1
  rw [h1, show ((3 : ℕ) : ℝ) - 1 = 2 by norm_num]
  suffices hL : ∫ x : EuclideanSpace ℝ (Fin 3), (φ x - Δ φ x) * (exp (-‖x‖) / ‖x‖) =
      4 * π * φ 0 by linarith
  have hsub : ∀ x : EuclideanSpace ℝ (Fin 3), x ≠ 0 →
      exp (-‖x‖) / ‖x‖ =
        4 * π * ∫ t in Ioi (0 : ℝ), exp (-t) * TauCeti.heatKernel t x := fun x hx ↦ by
    have h := exp_neg_norm_div_norm_eq_subordinated_heatKernel 3 hx
    have h4p : (4 * π) ^ (((3 : ℕ) : ℝ) / 2) / (2 * sqrt π) = 4 * π := by
      rw [show ((3 : ℕ) : ℝ) / 2 = 1 + 1 / 2 by norm_num, rpow_add (by positivity), rpow_one,
        ← sqrt_eq_rpow, sqrt_mul (by norm_num),
        show sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, sqrt_sq zero_le_two]]
      field_simp [(sqrt_pos.mpr pi_pos).ne']
    rw [h4p] at h
    refine h.trans (congrArg (4 * π * ·)
      (setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by
        rw [show (((3 : ℕ) : ℝ) - 3) / 2 = 0 by norm_num, rpow_zero, one_mul]))
  have hprod_int := integrable_mul_bounded_heatKernel_prod (N := 3) (g := fun t : ℝ ↦ exp (-t))
    (continuous_exp.comp continuous_neg).measurable (fun _ _ ↦ (exp_pos _).le)
    (by simpa [neg_one_mul] using integrableOn_exp_mul_Ioi (a := -1) (by norm_num) (0 : ℝ))
    hψ.continuous hψc
  have hrew : (∫ x : EuclideanSpace ℝ (Fin 3), ψ x * (exp (-‖x‖) / ‖x‖)) =
      4 * π * ∫ x : EuclideanSpace ℝ (Fin 3),
        ∫ t in Ioi (0 : ℝ), ψ x * (exp (-t) * TauCeti.heatKernel t x) := by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [(volume : Measure (EuclideanSpace ℝ (Fin 3))).ae_ne 0] with x hx
    rw [hsub x hx, mul_left_comm, integral_const_mul]
  rw [hrew, ← integral_integral_swap hprod_int]
  let F : ℝ → ℝ := fun s ↦ if s = 0 then -φ 0 else -(exp (-s) * (TauCeti.heatKernel s ⋆ φ) 0)
  have hF_eq : ∀ s > 0, F s = -(exp (-s) * (TauCeti.heatKernel s ⋆ φ) 0) :=
    fun s hs ↦ by simp [F, hs.ne']
  have hF_deriv : ∀ t ∈ Ioi (0 : ℝ),
      HasDerivAt F (∫ x : EuclideanSpace ℝ (Fin 3),
        ψ x * (exp (-t) * TauCeti.heatKernel t x)) t := by
    intro t (ht : 0 < t)
    have hd := (((hasDerivAt_neg t).exp.mul
      (TauCeti.hasDerivAt_heatKernel_convolution_of_hasCompactSupport
        (hφ.of_le (by norm_num)) hφc ht 0)).neg).congr_of_eventuallyEq
      ((eventually_gt_nhds ht).mono fun s hs ↦ hF_eq s hs)
    refine hd.congr_deriv ?_
    have hKcont : Continuous (TauCeti.heatKernel (E := EuclideanSpace ℝ (Fin 3)) t) :=
      (TauCeti.contDiff_heatKernel t (k := 0)).continuous
    have hI1 : Integrable (fun x : EuclideanSpace ℝ (Fin 3) ↦ φ x * TauCeti.heatKernel t x) :=
      (hφ.continuous.mul hKcont).integrable_of_hasCompactSupport hφc.mul_right
    have hI2 : Integrable (fun x : EuclideanSpace ℝ (Fin 3) ↦ Δ φ x * TauCeti.heatKernel t x) :=
      (hΔφ.continuous.mul hKcont).integrable_of_hasCompactSupport hφc.laplacian.mul_right
    have heq : (fun x : EuclideanSpace ℝ (Fin 3) ↦ ψ x * (exp (-t) * TauCeti.heatKernel t x)) =
        fun x ↦ exp (-t) * (φ x * TauCeti.heatKernel t x - Δ φ x * TauCeti.heatKernel t x) :=
      funext fun x ↦ by dsimp only [ψ]; ring
    rw [heq, integral_const_mul, integral_sub hI1 hI2, ← heatKernel_conv_zero φ,
      ← heatKernel_conv_zero (Δ φ)]; ring
  have htop : Tendsto F atTop (𝓝 0) := by
    obtain ⟨M, hM⟩ := hφc.exists_bound_of_continuous hφ.continuous
    refine squeeze_zero_norm' (a := fun s ↦ M * exp (-s)) ?_ ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
      rw [hF_eq s hs, norm_neg, norm_mul, Real.norm_of_nonneg (exp_pos _).le, mul_comm M]
      exact mul_le_mul_of_nonneg_left
        (TauCeti.norm_heatKernel_convolution_le hs (.of_forall hM) 0) (exp_pos _).le
    · simpa using (tendsto_exp_neg_atTop_nhds_zero.const_mul M)
  have hbot : ContinuousWithinAt F (Ici 0) 0 := by
    rw [← continuousWithinAt_Ioi_iff_Ici]
    change Tendsto F (𝓝[>] 0) (𝓝 (F 0))
    rw [show F 0 = -φ 0 by simp [F]]
    obtain ⟨M, hM⟩ := hφc.exists_bound_of_continuous hφ.continuous
    have hconv0 : Tendsto (fun s : ℝ ↦ (TauCeti.heatKernel s ⋆ φ) 0) (𝓝[>] 0) (𝓝 (φ 0)) :=
      (TauCeti.tendsto_heatKernel_convolution (hφ.continuous.aestronglyMeasurable) (.of_forall hM)
        (hφ.continuous.continuousAt (x := 0))).comp (tendsto_id.prodMk tendsto_const_nhds)
    have hexp0 : Tendsto (fun s : ℝ ↦ exp (-s)) (𝓝[>] 0) (𝓝 1) := by
      have h0 : Tendsto (fun s : ℝ ↦ exp (-s)) (𝓝 0) (𝓝 (exp (-0))) :=
        (continuous_exp.comp continuous_neg).continuousAt.tendsto
      rw [neg_zero, exp_zero] at h0
      exact h0.mono_left nhdsWithin_le_nhds
    refine ((hexp0.mul hconv0).neg.congr'
      (eventually_mem_nhdsWithin.mono fun s hs ↦ (hF_eq s hs).symm)).trans (by simp)
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto hbot hF_deriv
    hprod_int.integral_prod_left htop
  rw [hftc]; simp only [F, ↓reduceIte]; ring

private lemma hasDerivAt_one_add_abs_mul_exp_neg_abs (v : ℝ) :
    HasDerivAt (fun u : ℝ ↦ (1 + |u|) * exp (-|u|)) (-v * exp (-|v|)) v := by
  rcases lt_trichotomy v 0 with hv | rfl | hv
  · refine (((hasDerivAt_const v (1 : ℝ)).sub (hasDerivAt_id v)).mul (hasDerivAt_exp v)).congr_deriv
      (by dsimp only [Pi.sub_apply, id_eq]; rw [abs_of_neg hv, neg_neg]; ring)
      |>.congr_of_eventuallyEq ((eventually_lt_nhds hv).mono fun u hu ↦ by
        dsimp only [Pi.mul_apply, Pi.sub_apply, id_eq]; rw [abs_of_neg hu]; ring_nf)
  · rw [hasDerivAt_iff_tendsto_slope_zero]
    have hbound : ∀ t : ℝ, t ≠ 0 → ‖t⁻¹ * ((1 + |t|) * exp (-|t|) - 1)‖ ≤ |t| := fun t ht ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_inv]
      have h1 : 1 - |t| ^ 2 ≤ (1 + |t|) * exp (-|t|) := by
        nlinarith [abs_nonneg t, add_one_le_exp (-|t|)]
      have h2 : (1 + |t|) * exp (-|t|) ≤ 1 := by
        rw [exp_neg, ← div_eq_mul_inv, div_le_one (exp_pos _)]; linarith [add_one_le_exp |t|]
      have habs : |(1 + |t|) * exp (-|t|) - 1| ≤ |t| ^ 2 := by rw [abs_le]; constructor <;> linarith
      calc |t|⁻¹ * |(1 + |t|) * exp (-|t|) - 1| ≤ |t|⁻¹ * |t| ^ 2 :=
            mul_le_mul_of_nonneg_left habs (inv_nonneg.mpr (abs_nonneg t))
        _ = |t| := by field_simp [(abs_pos.mpr ht).ne']
    simpa only [zero_add, abs_zero, add_zero, neg_zero, exp_zero, mul_one, zero_mul, smul_eq_mul]
      using squeeze_zero_norm' (eventually_mem_nhdsWithin.mono hbound)
        (by simpa using (continuous_abs.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds)
  · refine (((hasDerivAt_const v (1 : ℝ)).add (hasDerivAt_id v)).mul
      (hasDerivAt_neg v).exp).congr_deriv
      (by dsimp only [Pi.add_apply, Pi.neg_apply, id_eq]; rw [abs_of_pos hv]; ring)
      |>.congr_of_eventuallyEq ((eventually_gt_nhds hv).mono fun u hu ↦ by
        dsimp only [Pi.mul_apply, Pi.add_apply, id_eq]; rw [abs_of_pos hu])

private lemma hasDerivAt_neg_mul_exp_neg_abs (v : ℝ) :
    HasDerivAt (fun u : ℝ ↦ -u * exp (-|u|)) ((|v| - 1) * exp (-|v|)) v := by
  rcases lt_trichotomy v 0 with hv | rfl | hv
  · refine ((hasDerivAt_neg v).mul (hasDerivAt_exp v)).congr_deriv
      (by rw [abs_of_neg hv, neg_neg]; ring) |>.congr_of_eventuallyEq
      ((eventually_lt_nhds hv).mono fun u hu ↦ by
        dsimp only [Pi.mul_apply]; rw [abs_of_neg hu, neg_neg])
  · rw [hasDerivAt_iff_tendsto_slope_zero]
    have hcongr : (fun t : ℝ ↦ t⁻¹ • (-((0 : ℝ) + t) * exp (-|0 + t|) - -0 * exp (-|0|))) =ᶠ[𝓝[≠] 0]
        fun t ↦ -exp (-|t|) := eventually_mem_nhdsWithin.mono fun t (ht : t ≠ 0) ↦ by
      simp only [zero_add, neg_zero, zero_mul, sub_zero, smul_eq_mul]; field_simp [ht]
    have hlim : Tendsto (fun t : ℝ ↦ -exp (-|t|)) (𝓝[≠] 0) (𝓝 (-1)) := by
      simpa using ((by fun_prop : Continuous fun t : ℝ ↦ -exp (-|t|)).tendsto 0).mono_left
        nhdsWithin_le_nhds
    simpa using hlim.congr' hcongr.symm
  · refine ((hasDerivAt_neg v).mul (hasDerivAt_neg v).exp).congr_deriv
      (by rw [abs_of_pos hv]; ring) |>.congr_of_eventuallyEq
      ((eventually_gt_nhds hv).mono fun u hu ↦ by dsimp only [Pi.mul_apply]; rw [abs_of_pos hu])

/-- **3D radial shell regularity (`lem:regularity`)**: for `t > 0`, the weighted 3D shell kernel
`r ↦ r * shellExpKernel3D r t` is `C²` on `Ioi 0`. -/
theorem contDiffOn_mul_shellExpKernel3D {t : ℝ} (ht : 0 < t) :
    ContDiffOn ℝ 2 (fun r : ℝ ↦ r * shellExpKernel3D r t) (Ioi 0) := by
  let g : ℝ → ℝ := fun r ↦ ((1 + |r - t|) * exp (-|r - t|) - (1 + r + t) * exp (-(r + t))) / (2 * t)
  suffices hg : ContDiff ℝ 2 g from hg.contDiffOn.congr fun r (hr : 0 < r) ↦ by
    simp only [shellExpKernel3D, hr.ne', ht.ne', ↓reduceIte, g]; field_simp [hr.ne', ht.ne']
  have hbase1 : ContDiff ℝ 1 (fun v : ℝ ↦ -v * exp (-|v|)) := by
    rw [contDiff_one_iff_deriv]
    refine ⟨fun v ↦ (hasDerivAt_neg_mul_exp_neg_abs v).differentiableAt, ?_⟩
    rw [show deriv (fun v : ℝ ↦ -v * exp (-|v|)) = fun v ↦ (|v| - 1) * exp (-|v|) from
      funext fun v ↦ (hasDerivAt_neg_mul_exp_neg_abs v).deriv]; fun_prop
  have hbase : ContDiff ℝ 2 (fun v : ℝ ↦ (1 + |v|) * exp (-|v|)) := by
    rw [show (2 : WithTop ℕ∞) = ((1 : ℕ) : ℕ∞) + 1 by rfl, contDiff_succ_iff_deriv]
    refine ⟨fun v ↦ (hasDerivAt_one_add_abs_mul_exp_neg_abs v).differentiableAt,
      fun h ↦ by simp at h, ?_⟩
    rw [show deriv (fun v : ℝ ↦ (1 + |v|) * exp (-|v|)) = fun v ↦ -v * exp (-|v|) from
      funext fun v ↦ (hasDerivAt_one_add_abs_mul_exp_neg_abs v).deriv]; exact hbase1
  exact ((hbase.comp (contDiff_id.sub contDiff_const)).sub
    (by fun_prop : ContDiff ℝ 2 fun r : ℝ ↦ (1 + r + t) * exp (-(r + t)))).div_const (2 * t)

/-- Third-derivative jump of `r ↦ r * shellExpKernel3D r t` across `r = t > 0`:
`lim_{r → t⁺} (d³/dr³)(r * shellExpKernel3D r t) - lim_{r → t⁻} (d³/dr³)(r * shellExpKernel3D r t)
= 2 / t`. -/
theorem tendsto_iteratedDeriv_three_mul_shellExpKernel3D_jump {t : ℝ} (ht : 0 < t) :
    ∃ L_pos L_neg : ℝ,
      Tendsto (iteratedDeriv 3 (fun r : ℝ ↦ r * shellExpKernel3D r t)) (𝓝[>] t) (𝓝 L_pos) ∧
      Tendsto (iteratedDeriv 3 (fun r : ℝ ↦ r * shellExpKernel3D r t)) (𝓝[<] t) (𝓝 L_neg) ∧
      L_pos - L_neg = 2 / t := by
  let sm : ℝ → ℝ := fun r ↦ -((1 + r + t) * exp (-(r + t))) / (2 * t)
  have hsm3 : ContDiff ℝ 3 sm := by dsimp [sm]; fun_prop
  have hiter_exp : ∀ (s : ℝ), s ^ 2 = 1 → ∀ r : ℝ,
      iteratedDeriv 3 (fun u : ℝ ↦ (1 + s * (u - t)) * exp (-s * (u - t)) / (2 * t)) r =
        s * (2 - s * (r - t)) * exp (-s * (r - t)) / (2 * t) := fun s hs r ↦ by
    have ha (u) : HasDerivAt (fun v ↦ -s * (v - t)) (-s) u :=
      (((hasDerivAt_id u).sub_const t).const_mul (-s)).congr_deriv (by ring)
    have h1 : deriv (fun u ↦ (1 + s * (u - t)) * exp (-s * (u - t)) / (2 * t)) =
        fun u ↦ -(u - t) * exp (-s * (u - t)) / (2 * t) := funext fun u ↦
      ((((hasDerivAt_const u 1).add (((hasDerivAt_id u).sub_const t).const_mul s)).mul
        (ha u).exp).div_const (2 * t)).congr_deriv (by
          dsimp only [Pi.add_apply, id_eq]
          linear_combination -(u - t) * exp (-s * (u - t)) / (2 * t) * hs) |>.deriv
    have h2 : deriv (fun u ↦ -(u - t) * exp (-s * (u - t)) / (2 * t)) =
        fun u ↦ (s * (u - t) - 1) * exp (-s * (u - t)) / (2 * t) := funext fun u ↦
      (((((hasDerivAt_id u).sub_const t).neg).mul (ha u).exp).div_const (2 * t)).congr_deriv
        (by dsimp only [Pi.neg_apply, id_eq]; ring) |>.deriv
    have h3 : deriv (fun u ↦ (s * (u - t) - 1) * exp (-s * (u - t)) / (2 * t)) r =
        s * (2 - s * (r - t)) * exp (-s * (r - t)) / (2 * t) :=
      ((((((hasDerivAt_id r).sub_const t).const_mul s).sub_const 1).mul
        (ha r).exp).div_const (2 * t)).congr_deriv (by dsimp only [id_eq]; ring) |>.deriv
    rw [iteratedDeriv_succ', iteratedDeriv_succ', iteratedDeriv_one, h1, h2, h3]
  refine ⟨1 / t + iteratedDeriv 3 sm t, -(1 / t) + iteratedDeriv 3 sm t, ?_, ?_, by ring⟩
  · have hlim : Tendsto (fun r : ℝ ↦ (2 - (r - t)) * exp (-(r - t)) / (2 * t) +
        iteratedDeriv 3 sm r) (𝓝[>] t) (𝓝 (1 / t + iteratedDeriv 3 sm t)) := by
      have hc : Continuous fun r : ℝ ↦ (2 - (r - t)) * exp (-(r - t)) / (2 * t) +
          iteratedDeriv 3 sm r :=
        (by fun_prop : Continuous fun r : ℝ ↦ (2 - (r - t)) * exp (-(r - t)) / (2 * t)).add
          (hsm3.continuous_iteratedDeriv 3 le_rfl)
      simpa only [sub_self, sub_zero, neg_zero, exp_zero, mul_one,
        show (2 : ℝ) / (2 * t) = 1 / t by field_simp [ht.ne']] using
        (hc.tendsto t).mono_left (nhdsWithin_le_nhds (s := Ioi t))
    refine hlim.congr' (eventually_mem_nhdsWithin.mono fun r (hr : t < r) ↦ ?_)
    let f1 : ℝ → ℝ := fun u ↦ (1 + 1 * (u - t)) * exp (-1 * (u - t)) / (2 * t)
    have hloc : (fun u : ℝ ↦ u * shellExpKernel3D u t) =ᶠ[𝓝 r] f1 + sm :=
      (eventually_gt_nhds hr).mono fun u hu ↦ by
        simp only [shellExpKernel3D, (ht.trans hu).ne', ht.ne', ↓reduceIte,
          abs_of_pos (sub_pos.mpr hu), Pi.add_apply, f1, sm]; field_simp [(ht.trans hu).ne', ht.ne']
        ring
    rw [hloc.iteratedDeriv_eq 3,
      iteratedDeriv_add (by dsimp [f1]; fun_prop : ContDiff ℝ 3 f1).contDiffAt hsm3.contDiffAt,
      hiter_exp 1 (by norm_num) r]
    simp only [one_mul, neg_mul]
  · have hlim : Tendsto (fun r : ℝ ↦ -(2 + (r - t)) * exp (r - t) / (2 * t) +
        iteratedDeriv 3 sm r) (𝓝[<] t) (𝓝 (-(1 / t) + iteratedDeriv 3 sm t)) := by
      have hc : Continuous fun r : ℝ ↦ -(2 + (r - t)) * exp (r - t) / (2 * t) +
          iteratedDeriv 3 sm r :=
        (by fun_prop : Continuous fun r : ℝ ↦ -(2 + (r - t)) * exp (r - t) / (2 * t)).add
          (hsm3.continuous_iteratedDeriv 3 le_rfl)
      simpa only [sub_self, add_zero, exp_zero, mul_one,
        show -(2 : ℝ) / (2 * t) = -(1 / t) by field_simp [ht.ne']] using
        (hc.tendsto t).mono_left (nhdsWithin_le_nhds (s := Iio t))
    refine hlim.congr' (by filter_upwards [Ioo_mem_nhdsLT ht] with r hr; exact (by
      let f1 : ℝ → ℝ := fun u ↦ (1 + (-1) * (u - t)) * exp (-(-1) * (u - t)) / (2 * t)
      have hloc : (fun u : ℝ ↦ u * shellExpKernel3D u t) =ᶠ[𝓝 r] f1 + sm :=
        Filter.eventuallyEq_iff_exists_mem.mpr ⟨Ioo 0 t, isOpen_Ioo.mem_nhds hr, fun u hu ↦ by
          simp only [shellExpKernel3D, hu.1.ne', ht.ne', ↓reduceIte,
            abs_of_neg (sub_neg.mpr hu.2), Pi.add_apply, f1, sm]
          field_simp [hu.1.ne', ht.ne']; ring⟩
      rw [hloc.iteratedDeriv_eq 3,
        iteratedDeriv_add (by dsimp [f1]; fun_prop : ContDiff ℝ 3 f1).contDiffAt hsm3.contDiffAt,
        hiter_exp (-1) (by norm_num) r]
      simp only [neg_neg, one_mul, neg_mul, sub_neg_eq_add]))

end ShellAndBiharmonic3D

end PaperLib.ExponentialPotential

end
