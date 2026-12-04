module

public import PaperLib.Geometry.IsotropicConvex.HessianBrascampLieb
public import PaperLib.Geometry.IsotropicConvex.LogConcaveIsotropic
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Distribution.TemperateGrowth
import TauCeti.Analysis.Calculus.ContDiff.Convolution
import TauCeti.Analysis.Convolution.Density
import TauCeti.Analysis.InnerProductSpace.LinearIsometry
import TauCeti.Analysis.InnerProductSpace.Projection.Basic
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.Analysis.SpecialFunctions.Gaussian.Basic
import TauCeti.MeasureTheory.Integral.Exp.Decay
import TauCeti.MeasureTheory.Integral.PrekopaLeindler.Basic
import TauCeti.MeasureTheory.Measure.Lebesgue.OrthogonalSlices
import TauCeti.MeasureTheory.Measure.Support
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# Directional Variance Bound for Log-Concave Gaussian Truncations

Coordinate-free formalization of Kanter and Proppe (1977), Corollary 2.1: conditioning a standard
or multivariate Gaussian measure on a measurable convex set `K` of positive measure does not
increase the directional variance along any vector `u`.

## Main declarations

- **One-dimensional log-concave Gaussian perturbations (`MeasureTheory`)**:
  `MeasureTheory.variance_le_one_of_logConcave_mul_gaussianReal`,
  `MeasureTheory.variance_le_of_logConcave_mul_gaussianReal`.
- **Multidimensional Gaussian truncations (`ProbabilityTheory`)**:
  `ProbabilityTheory.variance_inner_le_of_convex_stdGaussian`,
  `ProbabilityTheory.variance_inner_le_of_isOpen_convex_stdGaussian`,
  `ProbabilityTheory.variance_dual_le_of_convex_stdGaussian`,
  `ProbabilityTheory.variance_inner_le_of_convex_multivariateGaussian_of_posSemidef`,
  `ProbabilityTheory.variance_inner_le_of_convex_multivariateGaussian`.
-/

public section

noncomputable section

open Filter Matrix MeasureTheory ProbabilityTheory Set Topology
open scoped ContDiff Convolution ENNReal Matrix MatrixOrder NNReal Pointwise RealInnerProductSpace

/-! ### 1. One-Dimensional Log-Concave Perturbations of Gaussian Measures -/

namespace MeasureTheory

section OneDimLogConcaveGaussian

private lemma gaussianPDFReal_zero_one_eq (x : ℝ) :
    gaussianPDFReal 0 1 x = (2 * Real.pi) ^ (-(1 : ℝ) / 2) * Real.exp (-x ^ 2 / 2) := by
  rw [gaussianPDFReal_def]
  simp only [NNReal.coe_one, mul_one, sub_zero, Real.sqrt_eq_rpow,
    ← Real.rpow_neg (by positivity : (0 : ℝ) ≤ 2 * Real.pi), neg_div]

private lemma contDiff_gaussianPDFReal_zero_one : ContDiff ℝ ∞ (gaussianPDFReal 0 1) := by
  have heq : gaussianPDFReal 0 1 = fun x : ℝ ↦
      (2 * Real.pi) ^ (-(1 : ℝ) / 2) * Real.exp (-(1 / 2 : ℝ) * x ^ 2) := by
    ext x; rw [gaussianPDFReal_zero_one_eq]; congr 2; ring
  rw [heq]
  exact contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul (contDiff_id.pow 2)))

private lemma exists_integrable_bound_iteratedFDeriv_gaussianPDFReal (n : ℕ) :
    ∃ ψ : ℝ → ℝ, Integrable ψ volume ∧
      ∀ z h : ℝ, ‖h‖ ≤ 1 → ‖iteratedFDeriv ℝ n (gaussianPDFReal 0 1) (z + h)‖ ≤ ψ z := by
  set α : ℝ := 1 / 2
  have hα : 0 < α := by positivity
  set c : ℝ := (2 * Real.pi) ^ (-(1 : ℝ) / 2)
  have hc : 0 ≤ c := Real.rpow_nonneg (by positivity) _
  set q : ℝ → ℝ := fun w ↦ -α * ‖w‖ ^ 2
  have hq : q.HasTemperateGrowth :=
    (Function.HasTemperateGrowth.const (-α)).mul (Function.hasTemperateGrowth_norm_sq ℝ)
  obtain ⟨k, C₁, _, h₁⟩ := hq.norm_iteratedFDeriv_le_uniform n
  set m : ℕ := k * n
  set K₀ : ℝ :=
    (n.factorial : ℝ) * (1 + C₁) ^ n * ((m.factorial : ℝ) / (α / 2 / 2) ^ m * Real.exp (α / 2))
  set M : ℝ := c * K₀ * Real.exp α
  refine ⟨fun z ↦ M * Real.exp (-(α / 2 * ‖z‖)),
    (TauCeti.integrable_exp_neg_mul_norm (volume : Measure ℝ) (half_pos hα)).const_mul M,
    fun z h hh ↦ ?_⟩
  set w : ℝ := z + h
  have hg_eq : gaussianPDFReal 0 1 = c • (Real.exp ∘ q) := by
    ext u; simp only [Pi.smul_apply, Function.comp_apply, q, Real.norm_eq_abs, sq_abs, smul_eq_mul,
      gaussianPDFReal_zero_one_eq, c, α]; congr 2; ring
  have hD : ∀ i, 1 ≤ i → i ≤ n →
      ‖iteratedFDeriv ℝ i q w‖ ≤ ((1 + C₁) * (1 + ‖w‖) ^ k) ^ i := fun i _ hin ↦
    calc ‖iteratedFDeriv ℝ i q w‖ ≤ C₁ * (1 + ‖w‖) ^ k := h₁ i hin w
      _ ≤ (1 + C₁) * (1 + ‖w‖) ^ k := by gcongr; linarith
      _ ≤ _ := le_self_pow₀ (one_le_mul_of_one_le_of_one_le (by linarith)
          (one_le_pow₀ (by linarith [norm_nonneg w]))) (by omega)
  have hexpD : ∀ i, i ≤ n → ‖iteratedFDeriv ℝ i Real.exp (q w)‖ ≤ Real.exp (q w) := fun i _ ↦ by
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_eq_iterate, Real.iter_deriv_exp,
      Real.norm_of_nonneg (Real.exp_pos _).le]
  have hcomp := norm_iteratedFDeriv_comp_le Real.contDiff_exp hq.1 (mod_cast le_top) w hexpD hD
  have hsplit : Real.exp (q w) * ((1 + C₁) * (1 + ‖w‖) ^ k) ^ n =
      (1 + C₁) ^ n * ((1 + ‖w‖) ^ m * Real.exp (-(α / 2 * ‖w‖ ^ 2))) *
        Real.exp (-(α / 2) * ‖w‖ ^ 2) := by
    rw [show Real.exp (q w) = Real.exp (-(α / 2 * ‖w‖ ^ 2)) * Real.exp (-(α / 2) * ‖w‖ ^ 2) by
      rw [← Real.exp_add]; congr 1; simp only [q]; ring, mul_pow, ← pow_mul]
    ring
  have hpoly : (1 + ‖w‖) ^ m * Real.exp (-(α / 2 * ‖w‖ ^ 2)) ≤
      (m.factorial : ℝ) / (α / 2 / 2) ^ m * Real.exp (α / 2) := by
    simpa [neg_mul] using
      TauCeti.one_add_pow_mul_exp_neg_mul_sq_le (half_pos hα) m (r := ‖w‖)
  have hshift : Real.exp (-(α / 2) * ‖w‖ ^ 2) ≤ Real.exp α * Real.exp (-(α / 2 * ‖z‖)) := by
    rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
    have hzw : ‖z‖ ≤ ‖w‖ + 1 := by
      calc ‖z‖ = ‖w - h‖ := by simp [w]
        _ ≤ ‖w‖ + ‖h‖ := norm_sub_le w h
        _ ≤ ‖w‖ + 1 := by linarith
    have hw2 : ‖w‖ - 1 ≤ ‖w‖ ^ 2 := by nlinarith [sq_nonneg (‖w‖ - 1 / 2)]
    nlinarith
  have hcd_at : ContDiffAt ℝ n (Real.exp ∘ q) w :=
    ((Real.contDiff_exp.comp hq.1).of_le (mod_cast le_top)).contDiffAt
  rw [hg_eq, iteratedFDeriv_const_smul_apply hcd_at, norm_smul, Real.norm_of_nonneg hc]
  calc c * ‖iteratedFDeriv ℝ n (Real.exp ∘ q) w‖
      ≤ c * ((n.factorial : ℝ) * Real.exp (q w) * ((1 + C₁) * (1 + ‖w‖) ^ k) ^ n) :=
        mul_le_mul_of_nonneg_left hcomp hc
    _ = c * (((n.factorial : ℝ) * (1 + C₁) ^ n *
          ((1 + ‖w‖) ^ m * Real.exp (-(α / 2 * ‖w‖ ^ 2)))) *
          Real.exp (-(α / 2) * ‖w‖ ^ 2)) := by
        rw [mul_assoc (n.factorial : ℝ), hsplit]; ring
    _ ≤ c * (K₀ * (Real.exp α * Real.exp (-(α / 2 * ‖z‖)))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul_of_nonneg_left hpoly (by positivity))
          hshift (Real.exp_nonneg _) (by positivity)) hc
    _ = M * Real.exp (-(α / 2 * ‖z‖)) := by simp only [M]; ring

private lemma gaussianPDFReal_mul_shift_factor (y x : ℝ) :
    gaussianPDFReal 0 1 x * gaussianPDFReal 0 1 (y - x) =
      ((4 * Real.pi) ^ (-(1 : ℝ) / 2) * Real.exp (-y ^ 2 / 4)) *
        (Real.pi ^ (-(1 : ℝ) / 2) * Real.exp (-(x - y / 2) ^ 2)) := by
  rw [gaussianPDFReal_zero_one_eq, gaussianPDFReal_zero_one_eq]
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have hconst : (2 * Real.pi) ^ (-(1 : ℝ) / 2) * (2 * Real.pi) ^ (-(1 : ℝ) / 2) =
      (4 * Real.pi) ^ (-(1 : ℝ) / 2) * Real.pi ^ (-(1 : ℝ) / 2) := by
    rw [← Real.mul_rpow (by positivity) (by positivity),
      ← Real.mul_rpow (by positivity) hpi.le]
    congr 1; ring
  calc (2 * Real.pi) ^ (-(1 : ℝ) / 2) * Real.exp (-x ^ 2 / 2) *
        ((2 * Real.pi) ^ (-(1 : ℝ) / 2) * Real.exp (-(y - x) ^ 2 / 2))
      = ((2 * Real.pi) ^ (-(1 : ℝ) / 2) * (2 * Real.pi) ^ (-(1 : ℝ) / 2)) *
          (Real.exp (-x ^ 2 / 2) * Real.exp (-(y - x) ^ 2 / 2)) := by ring
    _ = ((4 * Real.pi) ^ (-(1 : ℝ) / 2) * Real.pi ^ (-(1 : ℝ) / 2)) *
          Real.exp (-y ^ 2 / 4 + -(x - y / 2) ^ 2) := by
        rw [hconst, ← Real.exp_add]; congr 2; ring
    _ = ((4 * Real.pi) ^ (-(1 : ℝ) / 2) * Real.exp (-y ^ 2 / 4)) *
          (Real.pi ^ (-(1 : ℝ) / 2) * Real.exp (-(x - y / 2) ^ 2)) := by
        rw [Real.exp_add]; ring

private lemma logConcave_gaussianPDF_zero_one : TauCeti.LogConcave (gaussianPDF 0 1) := by
  have heq : gaussianPDF 0 1 =
      (fun _ : ℝ ↦ ENNReal.ofReal ((2 * Real.pi) ^ (-(1 : ℝ) / 2))) *
        (fun x : ℝ ↦ ENNReal.ofReal (Real.exp (-(1 / 2 : ℝ) * ‖x‖ ^ 2))) := by
    ext x
    rw [Pi.mul_apply, gaussianPDF_def]
    dsimp only
    rw [gaussianPDFReal_zero_one_eq,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity) _)]
    congr 3; simp [Real.norm_eq_abs, sq_abs]; ring
  rw [heq]
  exact (TauCeti.logConcave_const _).mul
    (TauCeti.logConcave_ofReal_exp_neg_mul_sq_norm (by norm_num))

private lemma memLp_two_id_gaussianReal_zero_one : MemLp (id : ℝ → ℝ) 2 (gaussianReal 0 1) :=
  memLp_id_gaussianReal' 2 ENNReal.ofNat_ne_top

private lemma potentialCarreDuChamp_1d_eq {ψ f : ℝ → ℝ}
    (hpos : ∀ y : ℝ, 0 < deriv (deriv ψ) y) (y : ℝ) :
    potentialCarreDuChamp ψ f f y = (deriv (deriv ψ) y)⁻¹ * (deriv f y) ^ 2 := by
  have hgrad_eq : gradient ψ = deriv ψ := funext fun _ ↦ gradient_eq_deriv'
  have hhess : ∀ z : ℝ, potentialHessian ψ z = deriv (deriv ψ) z • LinearMap.id := fun z ↦ by
    apply LinearMap.ext; intro v
    rw [potentialHessian_apply, hgrad_eq, fderiv_eq_smul_deriv]
    simp [smul_eq_mul, mul_comm]
  have hpd : ∀ v : ℝ, v ≠ 0 → 0 < ⟪potentialHessian ψ y v, v⟫ := fun v hv ↦ by
    rw [hhess y, LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul, RCLike.inner_apply,
      conj_trivial]
    nlinarith [hpos y, mul_self_pos.mpr hv]
  have hinj : Function.Injective (potentialHessian ψ y) := injective_potentialHessian_of_pos hpd
  have hinv : potentialHessianInv ψ y (gradient f y) = (deriv (deriv ψ) y)⁻¹ • gradient f y := by
    apply hinj
    have h1 := LinearMap.congr_fun (potentialHessian_comp_potentialHessianInv hinj) (gradient f y)
    simp only [LinearMap.comp_apply, LinearMap.id_apply] at h1
    rw [h1, hhess y, LinearMap.smul_apply, LinearMap.id_apply, smul_smul,
      mul_inv_cancel₀ (hpos y).ne', one_smul]
  rw [potentialCarreDuChamp_def, hinv, gradient_eq_deriv', smul_eq_mul, RCLike.inner_apply,
    conj_trivial]
  ring

private lemma variance_le_two_of_smooth_half_convex {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 2 ψ)
    (hprob : IsProbabilityMeasure (potentialMeasure ψ))
    (hlc : IsLogConcaveMeasure (potentialMeasure ψ))
    (hhess : ∀ y : ℝ, 1 / 2 ≤ deriv (deriv ψ) y) :
    variance id (potentialMeasure ψ) ≤ 2 := by
  set ν := potentialMeasure ψ
  have hpos : ∀ y : ℝ, 0 < deriv (deriv ψ) y := fun y ↦ by linarith [hhess y]
  have hpd : ∀ y : ℝ, ∀ v : ℝ, v ≠ 0 → 0 < ⟪potentialHessian ψ y v, v⟫ := fun y v hv ↦ by
    have hgrad_eq : gradient ψ = deriv ψ := funext fun _ ↦ gradient_eq_deriv'
    rw [potentialHessian_apply, hgrad_eq, fderiv_eq_smul_deriv]
    simp only [smul_eq_mul, RCLike.inner_apply, conj_trivial]
    nlinarith [hpos y, mul_self_pos.mpr hv]
  have hd2_cont : Continuous (deriv (deriv ψ)) := by
    have h1 : ContDiff ℝ 1 (deriv ψ) := by
      have hg : deriv ψ = gradient ψ := funext fun _ ↦ gradient_eq_deriv'.symm
      rw [hg]
      exact (InnerProductSpace.toDual ℝ ℝ).symm.contDiff.comp (hψ.fderiv_right (by norm_num))
    exact h1.continuous_deriv le_rfl
  have hΓ_id_apply : ∀ y : ℝ, potentialCarreDuChamp ψ id id y = (deriv (deriv ψ) y)⁻¹ := fun y ↦ by
    rw [potentialCarreDuChamp_1d_eq hpos y, deriv_id, one_pow, mul_one]
  have hΓ_id_le : ∀ y : ℝ, potentialCarreDuChamp ψ id id y ≤ 2 := fun y ↦ by
    rw [hΓ_id_apply y]; exact (inv_le_comm₀ (hpos y) (by norm_num)).mpr (by linarith [hhess y])
  have hΓ_int : Integrable (fun y ↦ potentialCarreDuChamp ψ id id y) ν := by
    simp_rw [hΓ_id_apply]
    refine (integrable_const (2 : ℝ)).mono'
      (hd2_cont.inv₀ (fun y ↦ (hpos y).ne')).aestronglyMeasurable
      (ae_of_all _ fun y ↦ ?_)
    rw [Real.norm_of_nonneg (inv_nonneg.mpr (hpos y).le)]
    simpa [hΓ_id_apply] using hΓ_id_le y
  let b : ContDiffBump (0 : ℝ) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  have hb_diff : ContDiff ℝ ∞ b := b.contDiff
  have hb_supp : HasCompactSupport b :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 2)
      (by rw [b.support_eq]; exact Metric.ball_subset_closedBall)
  obtain ⟨M₀, hM₀⟩ := (hb_supp.deriv).exists_bound_of_continuous
    (hb_diff.continuous_deriv (by decide))
  set M := max M₀ 0
  have hM_nn : 0 ≤ M := le_max_right M₀ 0
  have hb_deriv_le : ∀ z : ℝ, |deriv b z| ≤ M := fun z ↦
    (Real.norm_eq_abs (deriv b z) ▸ hM₀ z).trans (le_max_left M₀ 0)
  let χ : ℕ → ℝ → ℝ := fun k y ↦ b (((k : ℝ) + 1)⁻¹ * y)
  have hχ_diff : ∀ k, ContDiff ℝ 2 (χ k) := fun k ↦
    (hb_diff.of_le (by decide)).comp (contDiff_const.mul contDiff_id)
  have hχ_supp : ∀ k, HasCompactSupport (χ k) := fun k ↦
    hb_supp.comp_homeomorph (Homeomorph.mulLeft₀ ((k : ℝ) + 1)⁻¹ (by positivity))
  have hχ_bdd : ∀ k y, |χ k y| ≤ 1 := fun k y ↦ by
    dsimp only [χ]; rw [abs_of_nonneg b.nonneg]; exact b.le_one
  have hχ_lim : ∀ y, Tendsto (fun k ↦ χ k y) atTop (𝓝 1) := fun y ↦ by
    obtain ⟨N, hN⟩ := exists_nat_gt |y|
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop N] with k hk
    have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hmem : ((k : ℝ) + 1)⁻¹ * y ∈ Metric.closedBall (0 : ℝ) 1 := by
      rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_mul,
        abs_of_pos (inv_pos.mpr hk_pos), inv_mul_le_iff₀ hk_pos, mul_one]
      have hNk : (N : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
      linarith
    exact (b.one_of_mem_closedBall hmem).symm
  have hχ_deriv : ∀ k y, deriv (χ k) y = ((k : ℝ) + 1)⁻¹ * deriv b (((k : ℝ) + 1)⁻¹ * y) :=
    fun k y ↦ by
      have hd1 : HasDerivAt (fun z : ℝ ↦ ((k : ℝ) + 1)⁻¹ * z) ((k : ℝ) + 1)⁻¹ y := by
        simpa using (hasDerivAt_id y).const_mul ((k : ℝ) + 1)⁻¹
      have hd2 := ((hb_diff.differentiable (by decide) _).hasDerivAt).comp y hd1
      change deriv ((b : ℝ → ℝ) ∘ fun z : ℝ ↦ ((k : ℝ) + 1)⁻¹ * z) y = _
      rw [hd2.deriv]; ring
  have hsq_int : Integrable (fun y : ℝ ↦ y ^ 2) ν := by
    simpa [Real.norm_eq_abs, sq_abs] using hlc.integrable_norm_pow 2
  have hΓχ_le : ∀ k y, potentialCarreDuChamp ψ (χ k) (χ k) y ≤ 2 * (M / ((k : ℝ) + 1)) ^ 2 :=
    fun k y ↦ by
      rw [potentialCarreDuChamp_1d_eq hpos y, hχ_deriv k y]
      have h1 : (deriv (deriv ψ) y)⁻¹ ≤ 2 := by
        rw [← hΓ_id_apply y]; exact hΓ_id_le y
      have h2 : (((k : ℝ) + 1)⁻¹ * deriv b (((k : ℝ) + 1)⁻¹ * y)) ^ 2 ≤
          (M / ((k : ℝ) + 1)) ^ 2 := by
        rw [← sq_abs, abs_mul, abs_of_pos (inv_pos.mpr (by positivity : (0 : ℝ) < (k : ℝ) + 1)),
          div_eq_inv_mul]
        exact pow_le_pow_left₀ (by positivity)
          (mul_le_mul_of_nonneg_left (hb_deriv_le _) (by positivity)) 2
      exact mul_le_mul h1 h2 (sq_nonneg _) (by positivity)
  have hΓχ_cont : ∀ k, Continuous (fun y ↦ potentialCarreDuChamp ψ (χ k) (χ k) y) := fun k ↦ by
    have heq : (fun y ↦ potentialCarreDuChamp ψ (χ k) (χ k) y) =
        fun y ↦ (deriv (deriv ψ) y)⁻¹ * (deriv (χ k) y) ^ 2 :=
      funext fun y ↦ potentialCarreDuChamp_1d_eq hpos y
    rw [heq]
    exact (hd2_cont.inv₀ fun y ↦ (hpos y).ne').mul
      (((hχ_diff k).continuous_deriv (by decide)).pow 2)
  have hχ_err : Tendsto (fun k ↦
      ∫ y, y ^ 2 * potentialCarreDuChamp ψ (χ k) (χ k) y ∂ν) atTop (𝓝 0) := by
    have hlim0 : Tendsto (fun k : ℕ ↦ (2 * (M / ((k : ℝ) + 1)) ^ 2) * ∫ y : ℝ, y ^ 2 ∂ν)
        atTop (𝓝 0) := by
      have hinv : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp
          (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
      have h0 : Tendsto (fun k : ℕ ↦ (2 * (M * ((k : ℝ) + 1)⁻¹) ^ 2) * ∫ y : ℝ, y ^ 2 ∂ν)
          atTop (𝓝 ((2 * (M * 0) ^ 2) * ∫ y : ℝ, y ^ 2 ∂ν)) :=
        ((tendsto_const_nhds.mul ((tendsto_const_nhds.mul hinv).pow 2)).mul tendsto_const_nhds)
      simpa [div_eq_mul_inv] using h0
    refine squeeze_zero (fun k ↦ integral_nonneg fun y ↦
      mul_nonneg (sq_nonneg y) (potentialCarreDuChamp_self_nonneg hψ (hpd y) (χ k)))
      (fun k ↦ ?_) hlim0
    calc ∫ y, y ^ 2 * potentialCarreDuChamp ψ (χ k) (χ k) y ∂ν
        ≤ ∫ y, y ^ 2 * (2 * (M / ((k : ℝ) + 1)) ^ 2) ∂ν := by
          refine integral_mono ((hsq_int.mul_const (2 * (M / ((k : ℝ) + 1)) ^ 2)).mono'
            ((continuous_pow 2).mul (hΓχ_cont k)).aestronglyMeasurable
            (ae_of_all _ fun y ↦ by
              rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg y)
                (potentialCarreDuChamp_self_nonneg hψ (hpd y) (χ k)))]
              exact mul_le_mul_of_nonneg_left (hΓχ_le k y) (sq_nonneg y)))
            (hsq_int.mul_const _) fun y ↦
            mul_le_mul_of_nonneg_left (hΓχ_le k y) (sq_nonneg y)
      _ = (2 * (M / ((k : ℝ) + 1)) ^ 2) * ∫ y, y ^ 2 ∂ν := by
          rw [integral_mul_const, mul_comm]
  have hbl := variance_le_integral_potentialCarreDuChamp hψ hpd hprob contDiff_id
    (hlc.memLp_id_nat 2) hΓ_int hχ_diff hχ_supp hχ_bdd hχ_lim hχ_err
  calc variance id ν ≤ ∫ y, potentialCarreDuChamp ψ id id y ∂ν := hbl
    _ ≤ ∫ _ : ℝ, (2 : ℝ) ∂ν := integral_mono hΓ_int (integrable_const 2) hΓ_id_le
    _ = 2 := by simp

/-- **One-dimensional log-concave Gaussian perturbation variance bound**: if `w : ℝ → ℝ≥0∞` is
measurable and `TauCeti.LogConcave w`, and `(gaussianReal 0 1).withDensity w` is a probability
measure, then `Var[id; (gaussianReal 0 1).withDensity w] ≤ 1`. -/
theorem variance_le_one_of_logConcave_mul_gaussianReal {w : ℝ → ℝ≥0∞}
    (hw_meas : Measurable w) (hw_lc : TauCeti.LogConcave w)
    (hprob : IsProbabilityMeasure ((gaussianReal 0 1).withDensity w)) :
    variance id ((gaussianReal 0 1).withDensity w) ≤ 1 := by
  set μ : Measure ℝ := (gaussianReal 0 1).withDensity w
  have hμ_eq : μ = volume.withDensity (fun x ↦ gaussianPDF 0 1 x * w x) := by
    rw [show μ = (gaussianReal 0 1).withDensity w from rfl,
      gaussianReal_of_var_ne_zero 0 one_ne_zero,
      ← withDensity_mul _ (measurable_gaussianPDF 0 1) hw_meas]
    rfl
  have hlc_μ : IsLogConcaveMeasure μ :=
    ⟨hprob, _, (measurable_gaussianPDF 0 1).mul hw_meas,
      logConcave_gaussianPDF_zero_one.mul hw_lc, hμ_eq⟩
  obtain ⟨x₀, A, B, hA, hB, hdecay⟩ :=
    IsLogConcaveMeasure.exists_exp_decay_density hprob
      (logConcave_gaussianPDF_zero_one.mul hw_lc) hμ_eq
  have hw_ne_top : ∀ x : ℝ, w x ≠ ⊤ := fun x htop ↦ by
    have h1 := hdecay x
    rw [Pi.mul_apply, htop, ENNReal.mul_top (gaussianPDF_pos 0 one_ne_zero x).ne'] at h1
    exact ENNReal.ofReal_ne_top (top_le_iff.mp h1)
  let w0 : ℝ → ℝ := fun x ↦ (w x).toReal
  have hw0_meas : Measurable w0 := hw_meas.ennreal_toReal
  have hw0_nn : 0 ≤ w0 := fun _ ↦ ENNReal.toReal_nonneg
  have hw0_ofReal : ∀ x : ℝ, ENNReal.ofReal (w0 x) = w x := fun x ↦
    ENNReal.ofReal_toReal (hw_ne_top x)
  let φ : ℝ → ℝ := fun x ↦ gaussianPDFReal 0 1 x * w0 x
  have hφ_meas : Measurable φ := (measurable_gaussianPDFReal 0 1).mul hw0_meas
  have hφ_nn : 0 ≤ φ := fun x ↦ mul_nonneg (gaussianPDFReal_nonneg 0 1 x) (hw0_nn x)
  have hφ_ofReal : ∀ x : ℝ, ENNReal.ofReal (φ x) = gaussianPDF 0 1 x * w x := fun x ↦ by
    rw [ENNReal.ofReal_mul (gaussianPDFReal_nonneg 0 1 x), gaussianPDF_def, hw0_ofReal]
  have hφ_bdd : ∀ x : ℝ, ‖φ x‖ ≤ A := fun x ↦ by
    rw [Real.norm_of_nonneg (hφ_nn x)]
    have hle : ENNReal.ofReal (φ x) ≤ ENNReal.ofReal (A * Real.exp (-B * ‖x - x₀‖)) :=
      (hφ_ofReal x).symm ▸ hdecay x
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hle |>.trans
      (mul_le_of_le_one_right hA.le
        (Real.exp_le_one_iff.mpr (by nlinarith [norm_nonneg (x - x₀), hB])))
  have hlint_one : ∫⁻ x : ℝ, ENNReal.ofReal (φ x) = 1 := by
    simp_rw [hφ_ofReal]; have hu := hprob.measure_univ
    rwa [hμ_eq, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at hu
  have hφ_int : Integrable φ volume := ⟨hφ_meas.aestronglyMeasurable, by
    rw [hasFiniteIntegral_def]
    exact lt_of_eq_of_lt (lintegral_congr fun x ↦ Real.eNorm_eq_ofReal (hφ_nn x))
      (hlint_one.trans_lt ENNReal.one_lt_top)⟩
  have hφ_one : ∫ x : ℝ, φ x = 1 := by
    have h1 := ofReal_integral_eq_lintegral_ofReal hφ_int (ae_of_all _ hφ_nn)
    rw [hlint_one, ← ENNReal.ofReal_one] at h1
    exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg hφ_nn) zero_le_one).mp h1
  set w₁ : ℝ → ℝ := φ ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] gaussianPDFReal 0 1
  have hconv : ConvolutionExists φ (gaussianPDFReal 0 1) (ContinuousLinearMap.mul ℝ ℝ) volume :=
    convolutionExists_of_ae_norm_le_of_integrable (ContinuousLinearMap.mul ℝ ℝ)
      hφ_meas.aestronglyMeasurable (ae_of_all _ hφ_bdd) (integrable_gaussianPDFReal 0 1)
  have hw₁_pos : ∀ y : ℝ, 0 < w₁ y := fun y ↦ by
    by_contra hle; push Not at hle
    have hnn : ∀ x : ℝ, 0 ≤ φ x * gaussianPDFReal 0 1 (y - x) :=
      fun x ↦ mul_nonneg (hφ_nn x) (gaussianPDFReal_nonneg 0 1 _)
    have hae := (integral_eq_zero_iff_of_nonneg hnn (hconv y).integrable).mp
      (le_antisymm hle (integral_nonneg hnn))
    exact one_ne_zero (hφ_one.symm.trans (integral_eq_zero_of_ae (hae.mono fun x hx ↦
      (mul_eq_zero.mp hx).resolve_right (gaussianPDFReal_pos 0 1 _ one_ne_zero).ne')))
  have hw₁_smooth : ContDiff ℝ ∞ w₁ :=
    contDiff_convolution_right_of_dominated (ContinuousLinearMap.mul ℝ ℝ)
      hφ_meas.aestronglyMeasurable (ae_of_all _ hφ_bdd) contDiff_gaussianPDFReal_zero_one
      (fun n _ ↦ exists_integrable_bound_iteratedFDeriv_gaussianPDFReal n)
  set μ₁ : Measure ℝ := (μ.prod (gaussianReal 0 1)).map (fun p : ℝ × ℝ ↦ p.1 + p.2)
  have hμ₁_dens : μ₁ = volume.withDensity (fun y ↦ ENNReal.ofReal (w₁ y)) := by
    have hconv_m : μ₁ = μ ∗ gaussianReal 0 1 := rfl
    rw [hconv_m, hμ_eq, gaussianReal_of_var_ne_zero 0 one_ne_zero,
      show volume.withDensity (fun x ↦ gaussianPDF 0 1 x * w x) =
        volume.withDensity (fun x ↦ ENNReal.ofReal (φ x)) from
        withDensity_congr_ae (ae_of_all _ fun x ↦ (hφ_ofReal x).symm),
      show volume.withDensity (gaussianPDF 0 1) =
        volume.withDensity (fun x ↦ ENNReal.ofReal (gaussianPDFReal 0 1 x)) from
        withDensity_congr_ae (ae_of_all _ fun _ ↦ rfl)]
    exact conv_withDensity_ofReal_eq_withDensity_convolution hφ_meas
      (measurable_gaussianPDFReal 0 1) hφ_nn (gaussianPDFReal_nonneg 0 1)
      (ae_of_all _ hconv)
  have hprob_μ₁ : IsProbabilityMeasure μ₁ :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  have hlc_μ₁ : IsLogConcaveMeasure μ₁ :=
    ⟨hprob_μ₁, _, hw₁_smooth.continuous.measurable.ennreal_ofReal,
      by rw [← lconvolution_ofReal_eq_ofReal_convolution hφ_nn (gaussianPDFReal_nonneg 0 1) hconv]
         let F : ℝ × ℝ → ℝ≥0∞ := fun p ↦
           ENNReal.ofReal (φ p.2) * ENNReal.ofReal (gaussianPDFReal 0 1 (p.1 - p.2))
         have hF_meas : Measurable F :=
           (hφ_meas.ennreal_ofReal.comp measurable_snd).mul
             ((measurable_gaussianPDFReal 0 1).ennreal_ofReal.comp
               (measurable_fst.sub measurable_snd))
         have hF_lc : TauCeti.LogConcave F :=
           ((show TauCeti.LogConcave (fun x ↦ ENNReal.ofReal (φ x)) by
             have hmul : TauCeti.LogConcave (gaussianPDF 0 1 * w) :=
               logConcave_gaussianPDF_zero_one.mul hw_lc
             convert hmul using 1
             ext x; exact hφ_ofReal x).comp_linearMap
             (LinearMap.snd ℝ ℝ ℝ)).mul
             ((show TauCeti.LogConcave (fun x ↦ ENNReal.ofReal (gaussianPDFReal 0 1 x)) by
               simpa [gaussianPDF_def] using logConcave_gaussianPDF_zero_one).comp_linearMap
               (LinearMap.fst ℝ ℝ ℝ - LinearMap.snd ℝ ℝ ℝ))
         convert hF_lc.lintegral_prod_right
           (fun _ h0 h1 ↦ TauCeti.hasPrekopaLeindler_volume ℝ h0 h1) hF_meas using 1
         ext y; rw [lconvolution_def]
         exact lintegral_congr fun x ↦ by simp only [F, sub_eq_add_neg, add_comm y],
      hμ₁_dens⟩
  let H : ℝ → ℝ := fun y ↦
    ∫ x : ℝ, w0 x * (Real.pi ^ (-(1 : ℝ) / 2) * Real.exp (-(x - y / 2) ^ 2))
  have hw₁_factor : ∀ y : ℝ,
      w₁ y = ((4 * Real.pi) ^ (-(1 : ℝ) / 2) * Real.exp (-y ^ 2 / 4)) * H y := fun y ↦ by
    have heq : (fun x : ℝ ↦ φ x * gaussianPDFReal 0 1 (y - x)) = fun x : ℝ ↦
        ((4 * Real.pi) ^ (-(1 : ℝ) / 2) * Real.exp (-y ^ 2 / 4)) *
          (w0 x * (Real.pi ^ (-(1 : ℝ) / 2) * Real.exp (-(x - y / 2) ^ 2))) := funext fun x ↦ by
      dsimp only [φ]
      rw [mul_comm (gaussianPDFReal 0 1 x) (w0 x), mul_assoc, gaussianPDFReal_mul_shift_factor y x]
      ring
    change ∫ x : ℝ, φ x * gaussianPDFReal 0 1 (y - x) = _
    rw [heq, integral_const_mul]
  let g : ℝ → ℝ := fun y ↦ (4 * Real.pi) ^ ((1 : ℝ) / 2) * Real.exp (y ^ 2 / 4)
  have hH_eq : H = fun y ↦ g y * w₁ y := funext fun y ↦ by
    rw [hw₁_factor y]; dsimp only [g]
    have h1 : (4 * Real.pi) ^ ((1 : ℝ) / 2) * (4 * Real.pi) ^ (-(1 : ℝ) / 2) = 1 := by
      rw [← Real.rpow_add (by positivity)]; norm_num
    have h2 : Real.exp (y ^ 2 / 4) * Real.exp (-y ^ 2 / 4) = 1 := by
      rw [← Real.exp_add, show y ^ 2 / 4 + -y ^ 2 / 4 = 0 by ring, Real.exp_zero]
    calc H y
        = ((4 * Real.pi) ^ ((1 : ℝ) / 2) * (4 * Real.pi) ^ (-(1 : ℝ) / 2)) *
            (Real.exp (y ^ 2 / 4) * Real.exp (-y ^ 2 / 4)) * H y := by
          rw [h1, h2, one_mul, one_mul]
      _ = (4 * Real.pi) ^ ((1 : ℝ) / 2) * Real.exp (y ^ 2 / 4) *
            (((4 * Real.pi) ^ (-(1 : ℝ) / 2) * Real.exp (-y ^ 2 / 4)) * H y) := by ring
  have hg_pos : ∀ y : ℝ, 0 < g y := fun y ↦ by dsimp only [g]; positivity
  have hg_smooth : ContDiff ℝ ∞ g :=
    contDiff_const.mul (Real.contDiff_exp.comp ((contDiff_id.pow 2).div_const 4))
  have hH_pos : ∀ y : ℝ, 0 < H y := fun y ↦ by rw [hH_eq]; exact mul_pos (hg_pos y) (hw₁_pos y)
  have hH_smooth : ContDiff ℝ ∞ H := by rw [hH_eq]; exact hg_smooth.mul hw₁_smooth
  have hH_lc : TauCeti.LogConcave (fun y : ℝ ↦ ENNReal.ofReal (H y)) := by
    let K : ℝ × ℝ → ℝ≥0∞ := fun p ↦
      w p.2 * ENNReal.ofReal (Real.pi ^ (-(1 : ℝ) / 2) * Real.exp (-(p.2 - p.1 / 2) ^ 2))
    have hK_meas : Measurable K := (hw_meas.comp measurable_snd).mul
      (ENNReal.measurable_ofReal.comp (by fun_prop))
    have hK_exp_lc : TauCeti.LogConcave (fun p : ℝ × ℝ ↦
        ENNReal.ofReal (Real.pi ^ (-(1 : ℝ) / 2) * Real.exp (-(p.2 - p.1 / 2) ^ 2))) := by
      let L : (ℝ × ℝ) →ₗ[ℝ] ℝ := LinearMap.snd ℝ ℝ ℝ - (1 / 2 : ℝ) • LinearMap.fst ℝ ℝ ℝ
      have h1 : (fun p : ℝ × ℝ ↦
          ENNReal.ofReal (Real.pi ^ (-(1 : ℝ) / 2) * Real.exp (-(p.2 - p.1 / 2) ^ 2))) =
          (fun _ : ℝ × ℝ ↦ ENNReal.ofReal (Real.pi ^ (-(1 : ℝ) / 2))) *
            ((fun z : ℝ ↦ ENNReal.ofReal (Real.exp (-(1 : ℝ) * ‖z‖ ^ 2))) ∘ L) := by
        ext p
        rw [Pi.mul_apply, Function.comp_apply,
          ← ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity) _)]
        congr 3; simp only [L, LinearMap.sub_apply, LinearMap.snd_apply, LinearMap.smul_apply,
          LinearMap.fst_apply, smul_eq_mul, Real.norm_eq_abs, sq_abs]; ring
      rw [h1]
      exact (TauCeti.logConcave_const _).mul
        ((TauCeti.logConcave_ofReal_exp_neg_mul_sq_norm zero_le_one).comp_linearMap L)
    have hK_lc : TauCeti.LogConcave K :=
      (hw_lc.comp_linearMap (LinearMap.snd ℝ ℝ ℝ)).mul hK_exp_lc
    have hmarg := hK_lc.lintegral_prod_right
      (fun _ h0 h1 ↦ TauCeti.hasPrekopaLeindler_volume ℝ h0 h1) hK_meas
    convert hmarg using 1
    ext x
    let f_x : ℝ → ℝ := fun y ↦
      w0 y * (Real.pi ^ (-(1 : ℝ) / 2) * Real.exp (-(y - x / 2) ^ 2))
    have hf_x_eq : f_x = fun y ↦ g x * (φ y * gaussianPDFReal 0 1 (x - y)) := funext fun y ↦ by
      dsimp only [f_x, g, φ]
      rw [mul_comm (gaussianPDFReal 0 1 y) (w0 y), mul_assoc (w0 y),
        gaussianPDFReal_mul_shift_factor x y]
      have h1 : (4 * Real.pi) ^ ((1 : ℝ) / 2) * (4 * Real.pi) ^ (-(1 : ℝ) / 2) = 1 := by
        rw [← Real.rpow_add (by positivity)]; norm_num
      have h2 : Real.exp (x ^ 2 / 4) * Real.exp (-x ^ 2 / 4) = 1 := by
        rw [← Real.exp_add, show x ^ 2 / 4 + -x ^ 2 / 4 = 0 by ring, Real.exp_zero]
      calc w0 y * (Real.pi ^ (-(1 : ℝ) / 2) * Real.exp (-(y - x / 2) ^ 2))
          = ((4 * Real.pi) ^ ((1 : ℝ) / 2) * (4 * Real.pi) ^ (-(1 : ℝ) / 2)) *
              (Real.exp (x ^ 2 / 4) * Real.exp (-x ^ 2 / 4)) *
              (w0 y * (Real.pi ^ (-(1 : ℝ) / 2) * Real.exp (-(y - x / 2) ^ 2))) := by
            rw [h1, h2, one_mul, one_mul]
        _ = (4 * Real.pi) ^ ((1 : ℝ) / 2) * Real.exp (x ^ 2 / 4) *
              (w0 y * (((4 * Real.pi) ^ (-(1 : ℝ) / 2) * Real.exp (-x ^ 2 / 4)) *
                (Real.pi ^ (-(1 : ℝ) / 2) * Real.exp (-(y - x / 2) ^ 2)))) := by ring
    have hf_x_int : Integrable f_x volume := by
      rw [hf_x_eq]; exact (hconv x).integrable.const_mul (g x)
    have hf_x_nn : 0 ≤ f_x := fun y ↦ mul_nonneg (hw0_nn y) (by positivity)
    rw [ofReal_integral_eq_lintegral_ofReal hf_x_int (ae_of_all _ hf_x_nn)]
    refine lintegral_congr fun y ↦ ?_
    dsimp only [K, f_x]
    rw [ENNReal.ofReal_mul (hw0_nn y), hw0_ofReal y]
  let ψ : ℝ → ℝ := fun y ↦ -Real.log (w₁ y)
  let η : ℝ → ℝ := fun y ↦ Real.log (H y)
  have hψ_smooth : ContDiff ℝ ∞ ψ := (hw₁_smooth.log fun y ↦ (hw₁_pos y).ne').neg
  have hη_smooth : ContDiff ℝ ∞ η := hH_smooth.log fun y ↦ (hH_pos y).ne'
  set c₀ : ℝ := (4 * Real.pi) ^ (-(1 : ℝ) / 2)
  have hc₀_pos : 0 < c₀ := by dsimp only [c₀]; positivity
  have hψ_eq : ψ = fun y ↦ (1 / 4 : ℝ) * y ^ 2 - η y - Real.log c₀ := funext fun y ↦ by
    dsimp only [ψ, η]
    rw [hw₁_factor y, Real.log_mul (mul_pos hc₀_pos (Real.exp_pos _)).ne' (hH_pos y).ne',
      Real.log_mul hc₀_pos.ne' (Real.exp_pos _).ne', Real.log_exp]
    ring
  have hd2_ψ : ∀ y : ℝ, deriv (deriv ψ) y = 1 / 2 - deriv (deriv η) y := fun y ↦ by
    have hq_diff : ContDiff ℝ ∞ (fun z : ℝ ↦ (1 / 4 : ℝ) * z ^ 2 - Real.log c₀) :=
      (contDiff_const.mul (contDiff_id.pow 2)).sub contDiff_const
    have hψ_split : ψ = (fun z : ℝ ↦ (1 / 4 : ℝ) * z ^ 2 - Real.log c₀) - η := by
      ext z; rw [hψ_eq]; simp only [Pi.sub_apply]; ring
    have hd1 : deriv ψ = deriv (fun z : ℝ ↦ (1 / 4 : ℝ) * z ^ 2 - Real.log c₀) - deriv η := by
      ext z
      rw [hψ_split, deriv_sub ((hq_diff.differentiable (by decide)) z)
        ((hη_smooth.differentiable (by decide)) z), Pi.sub_apply]
    have hdq1 : deriv (fun z : ℝ ↦ (1 / 4 : ℝ) * z ^ 2 - Real.log c₀) =
        fun z : ℝ ↦ (1 / 2 : ℝ) * z := by
      ext z
      have hd : HasDerivAt (fun t : ℝ ↦ (1 / 4 : ℝ) * t ^ 2 - Real.log c₀)
          ((1 / 4 : ℝ) * (2 * z ^ 1) - 0) z := by
        simpa using (((hasDerivAt_pow 2 z).const_mul (1 / 4 : ℝ)).sub_const (Real.log c₀))
      rw [hd.deriv]; ring
    have hd1_hq : ContDiff ℝ 1 (deriv (fun z : ℝ ↦ (1 / 4 : ℝ) * z ^ 2 - Real.log c₀)) := by
      rw [hdq1]; exact contDiff_const.mul contDiff_id
    have hd1_η : ContDiff ℝ 1 (deriv η) := by
      have hg : deriv η = gradient η := funext fun _ ↦ gradient_eq_deriv'.symm
      rw [hg]
      exact (InnerProductSpace.toDual ℝ ℝ).symm.contDiff.comp (hη_smooth.fderiv_right (by decide))
    rw [hd1, deriv_sub ((hd1_hq.differentiable one_ne_zero) y)
      ((hd1_η.differentiable one_ne_zero) y), hdq1]
    have hdq2 : deriv (fun z : ℝ ↦ (1 / 2 : ℝ) * z) y = 1 / 2 := by
      have hd : HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * t) ((1 / 2 : ℝ) * 1) y :=
        (hasDerivAt_id y).const_mul (1 / 2 : ℝ)
      rw [hd.deriv]; ring
    rw [hdq2]
  have hη_conc : ConcaveOn ℝ Set.univ η := by
    rw [← TauCeti.logConcave_ofReal_exp_iff]
    convert hH_lc using 1
    ext y; dsimp only [η]; rw [Real.exp_log (hH_pos y)]
  have hd2_η_nonpos : ∀ y : ℝ, deriv (deriv η) y ≤ 0 := fun y ↦
    Antitone.deriv_nonpos fun a b hab ↦
      (hη_conc.antitoneOn_deriv fun z _ ↦ (hη_smooth.differentiable (by decide)) z)
        (Set.mem_univ a) (Set.mem_univ b) hab
  have hhess_ψ : ∀ y : ℝ, 1 / 2 ≤ deriv (deriv ψ) y := fun y ↦ by
    rw [hd2_ψ y]; linarith [hd2_η_nonpos y]
  have hpot_eq : potentialMeasure ψ = μ₁ := by
    rw [potentialMeasure_def, hμ₁_dens]
    refine withDensity_congr_ae (ae_of_all _ fun y ↦ ?_)
    dsimp only [ψ]
    rw [neg_neg, Real.exp_log (hw₁_pos y)]
  have hvar_μ₁ : variance id μ₁ ≤ 2 := by
    rw [← hpot_eq] at hprob_μ₁ hlc_μ₁ ⊢
    exact variance_le_two_of_smooth_half_convex (hψ_smooth.of_le (by decide)) hprob_μ₁ hlc_μ₁
      hhess_ψ
  have hvar_sum : variance id μ₁ = variance id μ + 1 := by
    have hmap := variance_map (μ := μ.prod (gaussianReal 0 1))
      (X := (id : ℝ → ℝ)) (Y := fun p : ℝ × ℝ ↦ p.1 + p.2)
      aemeasurable_id (measurable_fst.add measurable_snd).aemeasurable
    have hprod := variance_add_prod (hlc_μ.memLp_id_nat 2) memLp_two_id_gaussianReal_zero_one
    change variance id ((μ.prod (gaussianReal 0 1)).map (fun p : ℝ × ℝ ↦ p.1 + p.2)) = _
    rw [hmap, show (id : ℝ → ℝ) ∘ (fun p : ℝ × ℝ ↦ p.1 + p.2) =
      fun p : ℝ × ℝ ↦ id p.1 + id p.2 from rfl, hprod, variance_id_gaussianReal, NNReal.coe_one]
  linarith

/-- **Rescaled one-dimensional log-concave Gaussian perturbation variance bound**: if `v : ℝ≥0`,
`w : ℝ → ℝ≥0∞` is measurable and `TauCeti.LogConcave w`, and `(gaussianReal 0 v).withDensity w` is
a probability measure, then `Var[id; (gaussianReal 0 v).withDensity w] ≤ v`. -/
theorem variance_le_of_logConcave_mul_gaussianReal {v : ℝ≥0} {w : ℝ → ℝ≥0∞}
    (hw_meas : Measurable w) (hw_lc : TauCeti.LogConcave w)
    (hprob : IsProbabilityMeasure ((gaussianReal 0 v).withDensity w)) :
    variance id ((gaussianReal 0 v).withDensity w) ≤ v := by
  by_cases hv : v = 0
  · subst hv
    rw [gaussianReal_zero_var, NNReal.coe_zero]
    set ν₀ : Measure ℝ := (Measure.dirac (0 : ℝ)).withDensity w
    have hae : ∀ᵐ x ∂ν₀, id x = 0 := by
      dsimp only [ν₀]
      rw [ae_withDensity_iff hw_meas, ae_dirac_iff (by measurability)]
      intro _; rfl
    have hint0 : ∫ x : ℝ, id x ∂ν₀ = 0 := by
      rw [integral_congr_ae hae]; simp
    have hae_int : (id : ℝ → ℝ) =ᵐ[ν₀] fun _ ↦ ∫ x : ℝ, id x ∂ν₀ :=
      hae.mono fun x hx ↦ hx.trans hint0.symm
    have hev0 : evariance id ν₀ = 0 := (evariance_eq_zero_iff aemeasurable_id).mpr hae_int
    rw [variance, hev0, ENNReal.toReal_zero]
  · set s : ℝ := √(v : ℝ)
    have hs_pos : 0 < s := Real.sqrt_pos.mpr (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv))
    have hs_sq : s ^ 2 = (v : ℝ) := Real.sq_sqrt (NNReal.coe_nonneg v)
    let T : ℝ ≃ᵐ ℝ := (Homeomorph.mulLeft₀ s hs_pos.ne').toMeasurableEquiv
    have hT_apply : ∀ x : ℝ, T x = s * x := fun _ ↦ rfl
    have hgauss_map : (gaussianReal 0 1).map T = gaussianReal 0 v := by
      have hm : (gaussianReal 0 1).map (s * ·) =
          gaussianReal (s * 0) (.mk (s ^ 2) (sq_nonneg _) * 1) :=
        gaussianReal_map_const_mul s
      have hv_eq : NNReal.mk (s ^ 2) (sq_nonneg _) * 1 = v := by
        ext; simp [hs_sq]
      change (gaussianReal 0 1).map (s * ·) = gaussianReal 0 v
      rw [hm, mul_zero, hv_eq]
    let w' : ℝ → ℝ≥0∞ := w ∘ T
    have hw'_meas : Measurable w' := hw_meas.comp T.measurable
    have hw'_lc : TauCeti.LogConcave w' := by
      have hlin : (T : ℝ → ℝ) = (s • LinearMap.id : ℝ →ₗ[ℝ] ℝ) := by
        ext x; simp [hT_apply, smul_eq_mul]
      have hcomp := hw_lc.comp_linearMap (s • LinearMap.id : ℝ →ₗ[ℝ] ℝ)
      simpa [w', hlin] using hcomp
    have hdens_map : (gaussianReal 0 v).withDensity w =
        ((gaussianReal 0 1).withDensity w').map T := by
      rw [← hgauss_map]
      exact (Measure.map_withDensity_comp T.measurable hw_meas).symm
    have hprob' : IsProbabilityMeasure ((gaussianReal 0 1).withDensity w') :=
      (Measure.isProbabilityMeasure_map_iff T.measurable.aemeasurable).mp (hdens_map ▸ hprob)
    have hvar_map : variance id ((gaussianReal 0 v).withDensity w) =
        s ^ 2 * variance id ((gaussianReal 0 1).withDensity w') := by
      rw [hdens_map, variance_map aemeasurable_id T.measurable.aemeasurable]
      have hcomp : (id : ℝ → ℝ) ∘ T = fun x : ℝ ↦ s * id x := by ext x; rfl
      rw [hcomp, variance_const_mul]
    rw [hvar_map, hs_sq]
    exact mul_le_of_le_one_right (NNReal.coe_nonneg v)
      (variance_le_one_of_logConcave_mul_gaussianReal hw'_meas hw'_lc hprob')

end OneDimLogConcaveGaussian

end MeasureTheory

/-! ### 2. Multidimensional Log-Concave Gaussian Truncation Covariance Bounds -/

namespace ProbabilityTheory

section MultidimLogConcaveGaussian

private lemma stdGaussian_real_eq_gaussianReal : stdGaussian ℝ = gaussianReal 0 1 := by
  rw [TauCeti.Probability.stdGaussian_eq_withDensity_norm ℝ,
    gaussianReal_of_var_ne_zero 0 one_ne_zero, gaussianPDF_def]
  refine withDensity_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [MeasureTheory.gaussianPDFReal_zero_one_eq]
  congr 2
  · simp [Module.finrank_self]
  · simp [Real.norm_eq_abs, sq_abs]

private theorem variance_inner_le_of_logConcave_mul_stdGaussian :
    ∀ (d : ℕ) {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
      [MeasurableSpace E] [BorelSpace E],
      Module.finrank ℝ E = d →
      ∀ {w : E → ℝ≥0∞}, Measurable w → TauCeti.LogConcave w →
        IsProbabilityMeasure ((stdGaussian E).withDensity w) →
        ∀ u : E, variance (fun x : E ↦ ⟪u, x⟫) ((stdGaussian E).withDensity w) ≤ ‖u‖ ^ 2
  | 0, E, _, _, _, _, _, hd, w, _, _, _, u => by
    have hsub : Subsingleton E := Module.finrank_zero_iff.mp hd
    have hu : u = 0 := Subsingleton.elim u 0
    subst hu
    simpa using (variance_const_mul 0 (fun _ : E ↦ (1 : ℝ)) ((stdGaussian E).withDensity w)).le
  | 1, E, _, _, _, _, _, hd, w, hw_meas, hw_lc, hprob, u => by
    by_cases hu : u = 0
    · subst hu
      simpa using (variance_const_mul 0 (fun _ : E ↦ (1 : ℝ)) ((stdGaussian E).withDensity w)).le
    · set e : E := ‖u‖⁻¹ • u
      have he : ‖e‖ = 1 := norm_smul_inv_norm hu
      let f : ℝ →ₗᵢ[ℝ] E :=
        { toLinearMap := LinearMap.toSpanSingleton ℝ E e
          norm_map' := fun t ↦ by
            simp [LinearMap.toSpanSingleton_apply, norm_smul, he] }
      have hf_surj : Function.Surjective f.toLinearMap := by
        rw [← LinearMap.injective_iff_surjective_of_finrank_eq_finrank
          (by simp [Module.finrank_self, hd])]
        exact f.injective
      let φ : ℝ ≃ₗᵢ[ℝ] E := LinearIsometryEquiv.ofSurjective f hf_surj
      have hφ_apply : ∀ t : ℝ, φ t = t • e := fun _ ↦ by
        simp [φ, f, LinearMap.toSpanSingleton_apply]
      have hstd_map : (stdGaussian ℝ).map φ = stdGaussian E := stdGaussian_map φ
      let w' : ℝ → ℝ≥0∞ := w ∘ φ
      have hw'_meas : Measurable w' := hw_meas.comp φ.continuous.measurable
      have hw'_lc : TauCeti.LogConcave w' := hw_lc.comp_linearMap φ.toLinearMap
      have hdens_map : (stdGaussian E).withDensity w = ((stdGaussian ℝ).withDensity w').map φ := by
        rw [← hstd_map]
        exact (Measure.map_withDensity_comp φ.continuous.measurable hw_meas).symm
      have hprob' : IsProbabilityMeasure ((gaussianReal 0 1).withDensity w') := by
        rw [← stdGaussian_real_eq_gaussianReal]
        exact (Measure.isProbabilityMeasure_map_iff φ.continuous.measurable.aemeasurable).mp
          (hdens_map ▸ hprob)
      have hinner_eq : ∀ t : ℝ, ⟪u, φ t⟫ = ‖u‖ * t := fun t ↦ by
        rw [hφ_apply t, inner_smul_right]
        dsimp only [e]
        rw [inner_smul_right, real_inner_self_eq_norm_sq]
        have hnu : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr hu
        field_simp
      rw [hdens_map, variance_map (by fun_prop) φ.continuous.measurable.aemeasurable]
      have hcomp : (fun x : E ↦ ⟪u, x⟫) ∘ φ = fun t : ℝ ↦ ‖u‖ * id t := funext hinner_eq
      rw [hcomp, variance_const_mul, stdGaussian_real_eq_gaussianReal]
      exact mul_le_of_le_one_right (sq_nonneg _)
        (MeasureTheory.variance_le_one_of_logConcave_mul_gaussianReal hw'_meas hw'_lc hprob')
  | d + 2, E, _, _, _, _, _, hd, w, hw_meas, hw_lc, hprob, u => by
    by_cases hu : u = 0
    · subst hu
      simpa using (variance_const_mul 0 (fun _ : E ↦ (1 : ℝ)) ((stdGaussian E).withDensity w)).le
    · obtain ⟨e₁, he₁, hu_orth⟩ :=
        TauCeti.exists_norm_eq_one_forall_inner_eq_zero_of_card_lt_finrank
          ({u} : Finset E) (by rw [Finset.card_singleton, hd]; omega)
      have hue₁ : ⟪u, e₁⟫ = 0 := hu_orth u (Finset.mem_singleton_self u)
      let F := (ℝ ∙ e₁)ᗮ
      have hF_dim : Module.finrank ℝ F = d + 1 := by
        have : Fact (Module.finrank ℝ E = (d + 1) + 1) := ⟨hd⟩
        exact Submodule.finrank_orthogonal_span_singleton (v := e₁) (by
          intro h0; simp [h0] at he₁)
      let Ψ : (F × ℝ) ≃L[ℝ] E := TauCeti.orthogonalLineEquiv e₁ he₁
      have hΨ_meas : Measurable Ψ := Ψ.continuous.measurable
      have hΨ_symm_meas : Measurable Ψ.symm := Ψ.symm.continuous.measurable
      let γ_E : E → ℝ≥0∞ := fun x ↦ ENNReal.ofReal
        ((2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 / 2))
      let γ_F : F → ℝ≥0∞ := fun y ↦ ENNReal.ofReal
        ((2 * Real.pi) ^ (-(Module.finrank ℝ F : ℝ) / 2) * Real.exp (-‖y‖ ^ 2 / 2))
      have hγE_meas : Measurable γ_E := ENNReal.measurable_ofReal.comp (by fun_prop)
      have hγF_meas : Measurable γ_F := ENNReal.measurable_ofReal.comp (by fun_prop)
      have hstdE : stdGaussian E = volume.withDensity γ_E :=
        TauCeti.Probability.stdGaussian_eq_withDensity_norm E
      have hstdF : stdGaussian F = volume.withDensity γ_F :=
        TauCeti.Probability.stdGaussian_eq_withDensity_norm F
      have hfactor : ∀ p : F × ℝ, γ_E (Ψ p) * w (Ψ p) = γ_F p.1 * (gaussianPDF 0 1 p.2 * w (Ψ p)) :=
        fun p ↦ by
          rw [← mul_assoc]
          congr 1
          dsimp only [γ_E, γ_F]
          rw [gaussianPDF_def]
          dsimp only
          rw [MeasureTheory.gaussianPDFReal_zero_one_eq, ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          have hnorm : ‖Ψ p‖ ^ 2 = ‖p.1‖ ^ 2 + p.2 ^ 2 := by
            rw [TauCeti.orthogonalLineEquiv_apply]; exact TauCeti.norm_add_smul_sq e₁ he₁ p.1 p.2
          have hdim_real : (Module.finrank ℝ E : ℝ) = (Module.finrank ℝ F : ℝ) + 1 := by
            rw [hd, hF_dim]; push_cast; ring
          have hrpow : (2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) =
              (2 * Real.pi) ^ (-(Module.finrank ℝ F : ℝ) / 2) * (2 * Real.pi) ^ (-(1 : ℝ) / 2) := by
            rw [← Real.rpow_add (by positivity), hdim_real]; congr 1; ring
          rw [hrpow, hnorm]
          calc (2 * Real.pi) ^ (-(Module.finrank ℝ F : ℝ) / 2) * (2 * Real.pi) ^ (-(1 : ℝ) / 2) *
                Real.exp (-(‖p.1‖ ^ 2 + p.2 ^ 2) / 2)
              = ((2 * Real.pi) ^ (-(Module.finrank ℝ F : ℝ) / 2) *
                  (2 * Real.pi) ^ (-(1 : ℝ) / 2)) *
                  (Real.exp (-‖p.1‖ ^ 2 / 2) * Real.exp (-p.2 ^ 2 / 2)) := by
                rw [← Real.exp_add]; congr 2; ring
            _ = ((2 * Real.pi) ^ (-(Module.finrank ℝ F : ℝ) / 2) * Real.exp (-‖p.1‖ ^ 2 / 2)) *
                  ((2 * Real.pi) ^ (-(1 : ℝ) / 2) * Real.exp (-p.2 ^ 2 / 2)) := by ring
      have hmp : MeasurePreserving Ψ (volume.prod volume) volume :=
        TauCeti.measurePreserving_orthogonalLineEquiv e₁ he₁
      let μ := (stdGaussian E).withDensity w
      have hμ_symm : μ.map Ψ.symm =
          (volume.prod volume).withDensity
            (fun p : F × ℝ ↦ γ_F p.1 * (gaussianPDF 0 1 p.2 * w (Ψ p))) := by
        have hvol_symm : (volume : Measure E).map Ψ.symm = volume.prod volume := by
          rw [← hmp.map_eq, Measure.map_map hΨ_symm_meas hΨ_meas]
          have hid : (Ψ.symm : E → F × ℝ) ∘ Ψ = id := funext Ψ.symm_apply_apply
          rw [hid, Measure.map_id]
        have heq_map : (volume.withDensity (γ_E * w)).map Ψ.symm =
            ((volume : Measure E).map Ψ.symm).withDensity (fun p ↦ (γ_E * w) (Ψ p)) :=
          Ψ.symm.toHomeomorph.toMeasurableEquiv.map_withDensity volume (γ_E * w)
        rw [show μ = (stdGaussian E).withDensity w from rfl, hstdE,
          ← withDensity_mul _ hγE_meas hw_meas, heq_map, hvol_symm]
        refine withDensity_congr_ae (ae_of_all _ fun p ↦ ?_)
        exact hfactor p
      let w_F : F → ℝ≥0∞ := fun y ↦ ∫⁻ t : ℝ, gaussianPDF 0 1 t * w (Ψ (y, t))
      have hwF_meas : Measurable w_F :=
        ((measurable_gaussianPDF 0 1).comp measurable_snd).mul
          (hw_meas.comp hΨ_meas) |>.lintegral_prod_right'
      have hwF_lc : TauCeti.LogConcave w_F := by
        let K : F × ℝ → ℝ≥0∞ := fun p ↦ gaussianPDF 0 1 p.2 * w (Ψ p)
        have hK_meas : Measurable K :=
          ((measurable_gaussianPDF 0 1).comp measurable_snd).mul (hw_meas.comp hΨ_meas)
        have hK_lc : TauCeti.LogConcave K :=
          (MeasureTheory.logConcave_gaussianPDF_zero_one.comp_linearMap (LinearMap.snd ℝ F ℝ)).mul
            (hw_lc.comp_linearMap Ψ.toLinearMap)
        exact hK_lc.lintegral_prod_right
          (fun _ h0 h1 ↦ TauCeti.hasPrekopaLeindler_volume ℝ h0 h1) hK_meas
      have hmarg_F : (μ.map Ψ.symm).map Prod.fst = (stdGaussian F).withDensity w_F := by
        rw [hstdF, ← withDensity_mul _ hγF_meas hwF_meas, hμ_symm]
        ext s hs
        have hpre : Prod.fst ⁻¹' s = s ×ˢ (Set.univ : Set ℝ) := by ext p; simp
        let g : F × ℝ → ℝ≥0∞ := fun p ↦ γ_F p.1 * (gaussianPDF 0 1 p.2 * w (Ψ p))
        have hg_meas : Measurable g :=
          (hγF_meas.comp measurable_fst).mul
            (((measurable_gaussianPDF 0 1).comp measurable_snd).mul (hw_meas.comp hΨ_meas))
        rw [Measure.map_apply measurable_fst hs,
          withDensity_apply _ (measurable_fst hs),
          withDensity_apply _ hs, hpre,
          setLIntegral_prod g hg_meas.aemeasurable.restrict]
        refine setLIntegral_congr_fun hs fun y _ ↦ ?_
        simp only [Measure.restrict_univ, Pi.mul_apply, w_F, g]
        exact lintegral_const_mul (γ_F y) (by fun_prop : Measurable fun t : ℝ ↦
          gaussianPDF 0 1 t * w (Ψ (y, t)))
      have hprob_F : IsProbabilityMeasure ((stdGaussian F).withDensity w_F) := by
        rw [← hmarg_F, Measure.map_map measurable_fst hΨ_symm_meas]
        exact (Measure.isProbabilityMeasure_map_iff
          (measurable_fst.comp hΨ_symm_meas).aemeasurable).mpr inferInstance
      have hu_mem : u ∈ F := Submodule.mem_orthogonal_singleton_iff_inner_left.mpr hue₁
      let u_F : F := ⟨u, hu_mem⟩
      have hinner_slice : ∀ p : F × ℝ, ⟪u, Ψ p⟫ = ⟪u_F, p.1⟫ := fun p ↦ by
        rw [TauCeti.orthogonalLineEquiv_apply, inner_add_right, inner_smul_right, hue₁, mul_zero,
          add_zero]
        rfl
      have hvar_eq : variance (fun x : E ↦ ⟪u, x⟫) μ =
          variance (fun y : F ↦ ⟪u_F, y⟫) ((stdGaussian F).withDensity w_F) := by
        rw [← hmarg_F, Measure.map_map measurable_fst hΨ_symm_meas,
          variance_map (by fun_prop) (measurable_fst.comp hΨ_symm_meas).aemeasurable]
        congr 1; ext x
        dsimp only [Function.comp_apply]
        have h1 := hinner_slice (Ψ.symm x)
        rw [Ψ.apply_symm_apply x] at h1
        exact h1
      rw [hvar_eq]
      exact (variance_inner_le_of_logConcave_mul_stdGaussian (d + 1) hF_dim hwF_meas hwF_lc
        hprob_F u_F).trans (by simp [u_F])

/-- **Kanter–Proppe inequality for standard Gaussian truncations**: conditioning `stdGaussian E` on
a measurable convex set `K` of nonzero Gaussian measure does not increase the variance along any
direction `u : E`: `Var[fun x ↦ ⟪u, x⟫; (stdGaussian E)[|K]] ≤ ‖u‖ ^ 2`. -/
theorem variance_inner_le_of_convex_stdGaussian
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {K : Set E} (hK_meas : MeasurableSet K) (hK_conv : Convex ℝ K)
    (hK_pos : stdGaussian E K ≠ 0) (u : E) :
    variance (fun x : E ↦ ⟪u, x⟫) ((stdGaussian E)[|K]) ≤ ‖u‖ ^ 2 := by
  let c : ℝ≥0∞ := (stdGaussian E K)⁻¹
  let w : E → ℝ≥0∞ := K.indicator (fun _ ↦ c)
  have hw_meas : Measurable w := measurable_const.indicator hK_meas
  have hw_lc : TauCeti.LogConcave w := hK_conv.logConcave_indicator c
  have hcond_eq : (stdGaussian E)[|K] = (stdGaussian E).withDensity w := by
    ext s hs
    dsimp only [w, c]
    rw [cond_apply hK_meas, withDensity_indicator hK_meas, withDensity_apply _ hs,
      setLIntegral_const, Measure.restrict_apply hs, Set.inter_comm]
  have hprob : IsProbabilityMeasure ((stdGaussian E).withDensity w) := by
    rw [← hcond_eq]; exact cond_isProbabilityMeasure hK_pos
  rw [hcond_eq]
  exact variance_inner_le_of_logConcave_mul_stdGaussian (Module.finrank ℝ E) rfl
    hw_meas hw_lc hprob u

/-- **Kanter–Proppe inequality on nonempty open convex sets**: conditioning `stdGaussian E` on a
nonempty open convex set `K` does not increase the variance along any direction `u : E`. -/
theorem variance_inner_le_of_isOpen_convex_stdGaussian
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {K : Set E} (hK_open : IsOpen K) (hK_conv : Convex ℝ K) (hK_ne : K.Nonempty) (u : E) :
    variance (fun x : E ↦ ⟪u, x⟫) ((stdGaussian E)[|K]) ≤ ‖u‖ ^ 2 := by
  have hK_pos : stdGaussian E K ≠ 0 := by
    intro h0
    obtain ⟨x, hx⟩ := hK_ne
    have hmem : x ∈ (stdGaussian E).support := by
      rw [TauCeti.Probability.support_stdGaussian E]; exact Set.mem_univ x
    rw [Measure.mem_support_iff_forall] at hmem
    exact (hmem K (hK_open.mem_nhds hx)).ne' h0
  exact variance_inner_le_of_convex_stdGaussian hK_open.measurableSet hK_conv hK_pos u

/-- **Kanter–Proppe inequality for continuous linear functionals**: conditioning `stdGaussian E` on
a measurable convex set `K` of nonzero Gaussian measure satisfies
`Var[L; (stdGaussian E)[|K]] ≤ ‖L‖ ^ 2` for every `L : StrongDual ℝ E`. -/
theorem variance_dual_le_of_convex_stdGaussian
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {K : Set E} (hK_meas : MeasurableSet K) (hK_conv : Convex ℝ K)
    (hK_pos : stdGaussian E K ≠ 0) (L : StrongDual ℝ E) :
    variance L ((stdGaussian E)[|K]) ≤ ‖L‖ ^ 2 := by
  set u : E := (InnerProductSpace.toDual ℝ E).symm L
  have hL : (L : E → ℝ) = fun x : E ↦ ⟪u, x⟫ := funext fun x ↦ by
    simp [u, InnerProductSpace.toDual_symm_apply]
  have hu_norm : ‖u‖ = ‖L‖ := (InnerProductSpace.toDual ℝ E).symm.norm_map L
  rw [hL, ← hu_norm]
  exact variance_inner_le_of_convex_stdGaussian hK_meas hK_conv hK_pos u

/-- **Kanter–Proppe inequality for positive semidefinite multivariate Gaussians**: conditioning
`multivariateGaussian m S` (`S.PosSemidef`) on a measurable convex set `K` of nonzero measure
satisfies `Var[fun x ↦ ⟪u, x⟫; (multivariateGaussian m S)[|K]] ≤ u.ofLp ⬝ᵥ S *ᵥ u.ofLp`. -/
theorem variance_inner_le_of_convex_multivariateGaussian_of_posSemidef
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (m : EuclideanSpace ℝ ι)
    {K : Set (EuclideanSpace ℝ ι)} (hK_meas : MeasurableSet K) (hK_conv : Convex ℝ K)
    (hK_pos : multivariateGaussian m S K ≠ 0) (u : EuclideanSpace ℝ ι) :
    variance (fun x : EuclideanSpace ℝ ι ↦ ⟪u, x⟫) ((multivariateGaussian m S)[|K]) ≤
      u.ofLp ⬝ᵥ S *ᵥ u.ofLp := by
  let A := Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S)
  let T : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι := fun x ↦ m + A x
  have hT_meas : Measurable T := by fun_prop
  let K' : Set (EuclideanSpace ℝ ι) := T ⁻¹' K
  have hK'_meas : MeasurableSet K' := hK_meas.preimage hT_meas
  have hK'_conv : Convex ℝ K' := by
    intro x hx y hy a b ha hb hab
    change m + A (a • x + b • y) ∈ K
    have haff : m + A (a • x + b • y) = a • T x + b • T y := by
      dsimp only [T]
      rw [map_add, map_smul, map_smul, smul_add, smul_add, ← add_assoc, ← add_assoc]
      congr 1
      rw [add_right_comm, ← add_smul, hab, one_smul]
    rw [haff]
    exact hK_conv hx hy ha hb hab
  have hγ_eq : multivariateGaussian m S = (stdGaussian (EuclideanSpace ℝ ι)).map T := by
    simp only [multivariateGaussian, T, A]
  have hK'_pos : stdGaussian (EuclideanSpace ℝ ι) K' ≠ 0 := by
    rwa [hγ_eq, Measure.map_apply hT_meas hK_meas] at hK_pos
  have hprob_K' : IsProbabilityMeasure ((stdGaussian (EuclideanSpace ℝ ι))[|K']) :=
    cond_isProbabilityMeasure hK'_pos
  have hcond_map : (multivariateGaussian m S)[|K] =
      ((stdGaussian (EuclideanSpace ℝ ι))[|K']).map T := by
    ext s hs
    rw [cond_apply hK_meas, Measure.map_apply hT_meas hs, cond_apply hK'_meas, hγ_eq,
      Measure.map_apply hT_meas hK_meas, Measure.map_apply hT_meas (hK_meas.inter hs),
      Set.preimage_inter]
  let v : EuclideanSpace ℝ ι := A.adjoint u
  have hinner_T : ∀ x : EuclideanSpace ℝ ι, ⟪u, T x⟫ = ⟪v, x⟫ + ⟪u, m⟫ := fun x ↦ by
    dsimp only [T, v]
    rw [inner_add_right, ContinuousLinearMap.adjoint_inner_left, add_comm]
  rw [hcond_map, variance_map (by fun_prop) hT_meas.aemeasurable]
  have hcomp : (fun y : EuclideanSpace ℝ ι ↦ ⟪u, y⟫) ∘ T =
      fun x : EuclideanSpace ℝ ι ↦ ⟪v, x⟫ + ⟪u, m⟫ := funext hinner_T
  rw [hcomp, variance_add_const (by fun_prop)]
  refine (variance_inner_le_of_convex_stdGaussian hK'_meas hK'_conv hK'_pos v).trans ?_
  have hA_sa : IsSelfAdjoint A := (CFC.sqrt_nonneg S).isSelfAdjoint.map _
  have hv_norm : ‖v‖ ^ 2 = u.ofLp ⬝ᵥ S *ᵥ u.ofLp := by
    rw [← real_inner_self_eq_norm_sq]
    dsimp only [v]
    rw [ContinuousLinearMap.adjoint_inner_left, hA_sa.adjoint_eq,
      ← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def]
    dsimp only [A]
    rw [← map_mul, CFC.sqrt_mul_sqrt_self S hS.nonneg]
    exact Matrix.inner_toEuclideanCLM S u u
  exact hv_norm.le

/-- **Kanter–Proppe inequality for positive definite multivariate Gaussians**: conditioning
`multivariateGaussian m S` (`S.PosDef`) on a measurable convex set `K` of nonzero measure satisfies
`Var[fun x ↦ ⟪u, x⟫; (multivariateGaussian m S)[|K]] ≤ u.ofLp ⬝ᵥ S *ᵥ u.ofLp`. -/
theorem variance_inner_le_of_convex_multivariateGaussian
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosDef) (m : EuclideanSpace ℝ ι)
    {K : Set (EuclideanSpace ℝ ι)} (hK_meas : MeasurableSet K) (hK_conv : Convex ℝ K)
    (hK_pos : multivariateGaussian m S K ≠ 0) (u : EuclideanSpace ℝ ι) :
    variance (fun x : EuclideanSpace ℝ ι ↦ ⟪u, x⟫) ((multivariateGaussian m S)[|K]) ≤
      u.ofLp ⬝ᵥ S *ᵥ u.ofLp :=
  variance_inner_le_of_convex_multivariateGaussian_of_posSemidef hS.posSemidef m hK_meas hK_conv
    hK_pos u

end MultidimLogConcaveGaussian

end ProbabilityTheory
