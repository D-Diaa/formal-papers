module

public import PaperLib.Analysis.OrthogonalPolynomials.SemiClassical.MonicOrthogonal
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.Filter

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Topology.Algebra.Polynomial

/-!
# Fokas--Its--Kitaev Riemann--Hilbert Problem for Orthogonal Polynomials

Real-line Cauchy transform, Sokhotski--Plemelj jump theorem, and the $2 \times 2$
Fokas--Its--Kitaev (FIK) Riemann--Hilbert matrix for monic orthogonal polynomials on $\mathbb{R}$,
proved unconditionally under standard Lean axioms.

## Main declarations
* `cauchyTransformR`, `norm_cauchyTransformR_le`, `hasDerivAt_cauchyTransformR`,
  `differentiableOn_cauchyTransformR`, `cauchyTransformR_eq_sum_moments_add`,
  `cauchyTransformR_eq_div_pow_of_moments_zero`, `tendsto_cauchyTransformR_sub_conj`.
* `fokasItsKitaevMatrix`, `fokasItsKitaevJump`, `differentiableOn_fokasItsKitaevMatrix`,
  `det_fokasItsKitaevMatrix`, `tendsto_fokasItsKitaevMatrix_jump`,
  `norm_fokasItsKitaevMatrix_entry01_mul_pow_le`,
  `norm_fokasItsKitaevMatrix_entry11_mul_pow_sub_one_le`,
  `tendsto_fokasItsKitaevMatrix_mul_diag_of_tendsto_abs_im`,
  `tendsto_fokasItsKitaevMatrix_mul_diag_im`, `fokasItsKitaevMatrix_inv_mul_entry10`,
  `christoffelDarbouxKernel_eq_fokasItsKitaev`,
  `weightedChristoffelDarbouxKernel_eq_fokasItsKitaev`,
  `fokasItsKitaevMatrix_unique_of_entire_ratio`, `eq_of_fokasItsKitaev_asymptotics`,
  `fokasItsKitaevMatrix_half_sq_witness`, `not_det_eq_one_misscaled_witness`.
-/
public section
noncomputable section
open Complex Filter Finset MeasureTheory Polynomial Set
open scoped BigOperators Matrix Polynomial Topology
namespace RiemannHilbert

/-! ### Part 1: Cauchy Transform on the Real Line -/
/-- The real-line Cauchy transform `(2 * π * I)⁻¹ * ∫ t : ℝ, f t / ((t : ℂ) - z)`. -/
def cauchyTransformR (f : ℝ → ℂ) (z : ℂ) : ℂ :=
  (2 * (Real.pi : ℂ) * Complex.I)⁻¹ * ∫ t : ℝ, f t / ((t : ℂ) - z)

/-- Definitional unfolding of `RiemannHilbert.cauchyTransformR`. -/
theorem cauchyTransformR_def (f : ℝ → ℂ) (z : ℂ) : cauchyTransformR f z =
    (2 * (Real.pi : ℂ) * Complex.I)⁻¹ * ∫ t : ℝ, f t / ((t : ℂ) - z) := by rfl

/-- The Cauchy transform of the zero function vanishes identically. -/
@[simp, grind =] theorem cauchyTransformR_zero (z : ℂ) : cauchyTransformR 0 z = 0 := by
  simp [cauchyTransformR_def]

/-- Scalar homogeneity of the real-line Cauchy transform. -/
theorem cauchyTransformR_smul (c : ℂ) (f : ℝ → ℂ) (z : ℂ) :
    cauchyTransformR (c • f) z = c * cauchyTransformR f z := by
  simp only [cauchyTransformR_def, Pi.smul_apply, smul_eq_mul, mul_div_assoc,
    integral_const_mul]; ring

private lemma abs_im_le_norm_sub_real (t : ℝ) (z : ℂ) : |z.im| ≤ ‖(t : ℂ) - z‖ := by
  simpa [sub_im, abs_neg] using Complex.abs_im_le_norm ((t : ℂ) - z)

private lemma sub_real_ne_zero {z : ℂ} (hz : z.im ≠ 0) (t : ℝ) : (t : ℂ) - z ≠ 0 := fun h0 ↦ by
  have hle := abs_im_le_norm_sub_real t z; rw [h0, norm_zero] at hle
  exact hz (abs_eq_zero.mp (le_antisymm hle (abs_nonneg _)))

private lemma integrable_div_sub {f : ℝ → ℂ} (hf : Integrable f) {z : ℂ} (hz : z.im ≠ 0) :
    Integrable (fun t : ℝ ↦ f t / ((t : ℂ) - z)) := (hf.norm.const_mul |z.im|⁻¹).mono' (by
    simp_rw [div_eq_mul_inv]
    exact hf.aestronglyMeasurable.mul ((Complex.continuous_ofReal.sub continuous_const).inv₀
      (sub_real_ne_zero hz)).aestronglyMeasurable) (Eventually.of_forall fun t ↦ by
    rw [norm_div, div_eq_inv_mul]; exact mul_le_mul_of_nonneg_right
      (inv_anti₀ (abs_pos.mpr hz) (abs_im_le_norm_sub_real t z)) (norm_nonneg _))

private lemma tendsto_inv_mul_const_zero {α : Type*} {l : Filter α} {g : α → ℝ}
    (hg : Tendsto g l atTop) (c d : ℝ) : Tendsto (fun a ↦ (c * g a)⁻¹ * d) l (𝓝 0) := by
  have h0 := (tendsto_inv_atTop_zero.comp hg).const_mul (c⁻¹ * d)
  rw [mul_zero] at h0; exact h0.congr fun a ↦ by dsimp only [Function.comp_def]; rw [mul_inv]; ring

/-- Additivity of the real-line Cauchy transform off `ℝ`. -/
theorem cauchyTransformR_add {f g : ℝ → ℂ} {z : ℂ} (hz : z.im ≠ 0) (hf : Integrable f)
    (hg : Integrable g) : cauchyTransformR (f + g) z =
      cauchyTransformR f z + cauchyTransformR g z := by
  simp only [cauchyTransformR_def, Pi.add_apply, add_div]
  rw [integral_add (integrable_div_sub hf hz) (integrable_div_sub hg hz), mul_add]

/-- Norm bound for the real-line Cauchy transform off `ℝ`. -/
theorem norm_cauchyTransformR_le {f : ℝ → ℂ} (hf : Integrable f) {z : ℂ} (hz : z.im ≠ 0) :
    ‖cauchyTransformR f z‖ ≤ (2 * Real.pi * |z.im|)⁻¹ * ∫ t : ℝ, ‖f t‖ := by
  rw [cauchyTransformR_def, norm_mul, norm_inv, norm_mul, norm_mul, Complex.norm_I, mul_one,
    Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  have hint := (norm_integral_le_integral_norm _).trans
    ((integral_mono (integrable_div_sub hf hz).norm (hf.norm.const_mul _) fun t ↦ by
      dsimp only; rw [norm_div, div_eq_inv_mul]; exact mul_le_mul_of_nonneg_right
        (inv_anti₀ (abs_pos.mpr hz) (abs_im_le_norm_sub_real t z)) (norm_nonneg _)).trans_eq
      (integral_const_mul _ _))
  exact (mul_le_mul_of_nonneg_left hint (by positivity)).trans_eq (by rw [mul_inv, mul_inv]; ring)

/-- Complex differentiability of `cauchyTransformR f` off `ℝ`. -/
theorem hasDerivAt_cauchyTransformR {f : ℝ → ℂ} (hf : Integrable f) {z : ℂ} (hz : z.im ≠ 0) :
    HasDerivAt (cauchyTransformR f)
      ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ * ∫ t : ℝ, f t / ((t : ℂ) - z) ^ 2) z := by
  let r : ℝ := |z.im| / 2; have hr : 0 < r := half_pos (abs_pos.mpr hz)
  have hbim : ∀ w ∈ Metric.ball z r, r < |w.im| := fun w hw ↦ by
    have h1 : |w.im - z.im| ≤ ‖w - z‖ := by simpa using Complex.abs_im_le_norm (w - z)
    have h2 : ‖w - z‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hw
    have h3 : |z.im| ≤ |w.im| + |w.im - z.im| := by
      simpa [sub_add_cancel, abs_sub_comm] using abs_add_le w.im (z.im - w.im)
    dsimp only [r] at *; linarith
  have hbne : ∀ w ∈ Metric.ball z r, w.im ≠ 0 := fun w hw h0 ↦ by
    have := hbim w hw; rw [h0, abs_zero] at this; linarith
  have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := Metric.ball z r)
    (F' := fun w t ↦ f t / ((t : ℂ) - w) ^ 2) (Metric.ball_mem_nhds z hr)
    (Eventually.mono (Metric.ball_mem_nhds z hr) fun w hw ↦
      (integrable_div_sub hf (hbne w hw)).aestronglyMeasurable) (integrable_div_sub hf hz) (by
      simp_rw [div_eq_mul_inv]
      exact hf.aestronglyMeasurable.mul (((Complex.continuous_ofReal.sub continuous_const).pow 2)
        |>.inv₀ fun t ↦ pow_ne_zero 2 (sub_real_ne_zero hz t)).aestronglyMeasurable)
    (Eventually.of_forall fun t w hw ↦ by
      rw [norm_div, norm_pow, div_eq_inv_mul]; exact mul_le_mul_of_nonneg_right
        (inv_anti₀ (sq_pos_of_pos hr) (pow_le_pow_left₀ hr.le
          ((hbim w hw).le.trans (abs_im_le_norm_sub_real t w)) 2)) (norm_nonneg _))
    (hf.norm.const_mul (r ^ 2)⁻¹) (Eventually.of_forall fun t w hw ↦ by
      simpa [div_eq_mul_inv, neg_neg, mul_comm, mul_left_comm, mul_assoc] using
        (((hasDerivAt_const w (t : ℂ)).sub (hasDerivAt_id w)).inv
          (sub_real_ne_zero (hbne w hw) t)).const_mul (f t))).2
  exact (show cauchyTransformR f = fun w ↦ (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
      ∫ t : ℝ, f t / ((t : ℂ) - w) from funext fun w ↦ cauchyTransformR_def f w) ▸ hd.const_mul _

/-- `cauchyTransformR f` is holomorphic on `ℂ \ ℝ = {z | z.im ≠ 0}` for every integrable `f`. -/
theorem differentiableOn_cauchyTransformR {f : ℝ → ℂ} (hf : Integrable f) :
    DifferentiableOn ℂ (cauchyTransformR f) {z : ℂ | z.im ≠ 0} :=
  fun _ hz ↦ (hasDerivAt_cauchyTransformR hf hz).differentiableAt.differentiableWithinAt

private lemma inv_sub_eq_neg_sum_add (t z : ℂ) (hz : z ≠ 0) (htz : t - z ≠ 0) (m : ℕ) :
    (t - z)⁻¹ = -(∑ j ∈ Finset.range m, t ^ j / z ^ (j + 1)) + t ^ m / (z ^ m * (t - z)) := by
  induction m with | zero => simp | succ m ih =>
    rw [Finset.sum_range_succ, neg_add, ih]
    field_simp [hz, pow_ne_zero m hz, pow_ne_zero (m + 1) hz, htz]; ring

/-- Exact algebraic moment expansion of the real-line Cauchy transform to order `m`. -/
theorem cauchyTransformR_eq_sum_moments_add {f : ℝ → ℂ} {m : ℕ}
    (hf : ∀ j ≤ m, Integrable (fun t : ℝ ↦ (t : ℂ) ^ j * f t)) {z : ℂ} (hz : z.im ≠ 0) :
    cauchyTransformR f z = -(2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        (∑ j ∈ Finset.range m, (∫ t : ℝ, (t : ℂ) ^ j * f t) / z ^ (j + 1)) +
      cauchyTransformR (fun t ↦ (t : ℂ) ^ m * f t) z / z ^ m := by
  have hj : ∀ j ∈ Finset.range m, Integrable (fun t : ℝ ↦ ((t : ℂ) ^ j * f t) / z ^ (j + 1)) :=
    fun j hj ↦ (hf j (le_of_lt (Finset.mem_range.mp hj))).div_const _
  have hs : Integrable (fun t : ℝ ↦ -(∑ j ∈ Finset.range m, ((t : ℂ) ^ j * f t) / z ^ (j + 1))) :=
    Integrable.neg (integrable_finsetSum _ hj)
  rw [cauchyTransformR_def, cauchyTransformR_def, show (fun t : ℝ ↦ f t / ((t : ℂ) - z)) =
      fun t : ℝ ↦ (-(∑ j ∈ Finset.range m, ((t : ℂ) ^ j * f t) / z ^ (j + 1))) +
        ((t : ℂ) ^ m * f t / ((t : ℂ) - z)) / z ^ m from funext fun t ↦ by
      rw [div_eq_mul_inv, inv_sub_eq_neg_sum_add (t : ℂ) z (fun h0 ↦ hz (by simp [h0]))
        (sub_real_ne_zero hz t) m, mul_add, mul_neg, Finset.mul_sum]; congr 1
      · congr 1; exact Finset.sum_congr rfl fun j _ ↦ by ring
      · rw [div_div, mul_comm ((t : ℂ) - z)]; ring,
    integral_add hs ((integrable_div_sub (hf m le_rfl) hz).div_const _),
    integral_neg, integral_finsetSum _ hj, integral_div]; simp_rw [integral_div]; ring

/-- Orthogonality remainder formula when the first `n` moments of `f` vanish. -/
theorem cauchyTransformR_eq_div_pow_of_moments_zero {f : ℝ → ℂ} {n : ℕ}
    (hf : ∀ j ≤ n, Integrable (fun t : ℝ ↦ (t : ℂ) ^ j * f t))
    (h0 : ∀ j < n, ∫ t : ℝ, (t : ℂ) ^ j * f t = 0) {z : ℂ} (hz : z.im ≠ 0) :
    cauchyTransformR f z = cauchyTransformR (fun t ↦ (t : ℂ) ^ n * f t) z / z ^ n := by
  rw [cauchyTransformR_eq_sum_moments_add hf hz, Finset.sum_eq_zero fun j hj ↦ by
    rw [h0 j (Finset.mem_range.mp hj), zero_div], mul_zero, zero_add]

private lemma integral_inv_one_add_sq_univ : ∫ t : ℝ, (1 + t ^ 2)⁻¹ = Real.pi := by
  have hsub : Tendsto (fun R : ℝ ↦ Real.arctan R - Real.arctan (-R)) atTop (𝓝 Real.pi) := by
    simpa [sub_neg_eq_add, add_halves] using (Real.tendsto_arctan_atTop.mono_right
      nhdsWithin_le_nhds).sub ((Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).comp
        tendsto_neg_atTop_atBot)
  exact tendsto_nhds_unique (intervalIntegral_tendsto_integral integrable_inv_one_add_sq
    tendsto_neg_atTop_atBot tendsto_id) (hsub.congr fun R ↦ by simp)

private lemma integral_poisson_kernel (x : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∫ t : ℝ, Real.pi⁻¹ * (ε / ((t - x) ^ 2 + ε ^ 2)) = 1 := by
  rw [integral_const_mul, MeasureTheory.integral_sub_right_eq_self (fun u ↦ ε / (u ^ 2 + ε ^ 2)) x]
  have hs := Measure.integral_comp_mul_left (fun u : ℝ ↦ ε / (u ^ 2 + ε ^ 2)) ε
  rw [abs_of_pos (inv_pos.mpr hε), smul_eq_mul, show (fun v ↦ ε / ((ε * v) ^ 2 + ε ^ 2)) =
    fun v ↦ ε⁻¹ * (1 + v ^ 2)⁻¹ from funext fun v ↦ by field_simp [hε.ne',
      (by positivity : (1 + v ^ 2 : ℝ) ≠ 0), (by positivity : (ε * v) ^ 2 + ε ^ 2 ≠ 0)]; ring,
    integral_const_mul] at hs
  rw [mul_left_cancel₀ (inv_ne_zero hε.ne') hs.symm, integral_inv_one_add_sq_univ,
    inv_mul_cancel₀ Real.pi_ne_zero]

private lemma integrable_poisson_kernel (x : ℝ) {ε : ℝ} (hε : 0 < ε) :
    Integrable (fun t : ℝ ↦ Real.pi⁻¹ * (ε / ((t - x) ^ 2 + ε ^ 2))) :=
  (((integrable_inv_one_add_sq.comp_mul_left' (inv_ne_zero hε.ne')).comp_sub_right x).const_mul
    (Real.pi⁻¹ * ε⁻¹)).congr (Eventually.of_forall fun t ↦ by
      have h1 : (t - x) ^ 2 + ε ^ 2 ≠ 0 := by positivity
      have h2 : 1 + (ε⁻¹ * (t - x)) ^ 2 ≠ 0 := by positivity
      field_simp [hε.ne', h1, h2]; ring)

private lemma cauchyTransformR_sub_conj_eq_poisson {f : ℝ → ℂ} (hf : Integrable f)
    (x : ℝ) {ε : ℝ} (hε : 0 < ε) :
    cauchyTransformR f ((x : ℂ) + (ε : ℂ) * Complex.I) -
        cauchyTransformR f ((x : ℂ) - (ε : ℂ) * Complex.I) =
      ∫ t : ℝ, (Real.pi⁻¹ * (ε / ((t - x) ^ 2 + ε ^ 2))) • f t := by
  have hz1 : ((x : ℂ) + (ε : ℂ) * Complex.I).im ≠ 0 := by simp [hε.ne']
  have hz2 : ((x : ℂ) - (ε : ℂ) * Complex.I).im ≠ 0 := by simp [hε.ne']
  rw [cauchyTransformR_def, cauchyTransformR_def, ← mul_sub,
    ← integral_sub (integrable_div_sub hf hz1) (integrable_div_sub hf hz2), ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_); dsimp only
  rw [Complex.real_smul]; push_cast
  rw [div_sub_div _ _ (sub_real_ne_zero hz1 t) (sub_real_ne_zero hz2 t),
    show ((t : ℂ) - ((x : ℂ) + (ε : ℂ) * Complex.I)) * ((t : ℂ) - ((x : ℂ) - (ε : ℂ) * Complex.I))
      = ((t : ℂ) - (x : ℂ)) ^ 2 + (ε : ℂ) ^ 2 by linear_combination -((ε : ℂ) ^ 2) * Complex.I_sq,
    show f t * ((t : ℂ) - ((x : ℂ) - (ε : ℂ) * Complex.I)) -
      ((t : ℂ) - ((x : ℂ) + (ε : ℂ) * Complex.I)) * f t = f t * (2 * (ε : ℂ) * Complex.I) by ring]
  field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero, Complex.I_ne_zero,
    Complex.ofReal_ne_zero.mpr (by positivity : (t - x) ^ 2 + ε ^ 2 ≠ 0)]

/-- **Sokhotski--Plemelj Jump Theorem**: `C f (x + i ε) - C f (x - i ε) → f x` as `ε → 0⁺`. -/
theorem tendsto_cauchyTransformR_sub_conj {f : ℝ → ℂ} (hf : Integrable f) {x : ℝ}
    (hcont : ContinuousAt f x) :
    Tendsto (fun ε : ℝ ↦ cauchyTransformR f ((x : ℂ) + (ε : ℂ) * Complex.I) -
        cauchyTransformR f ((x : ℂ) - (ε : ℂ) * Complex.I)) (𝓝[>] (0 : ℝ)) (𝓝 (f x)) := by
  rw [Metric.tendsto_nhds]; intro η hη
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hcont (η / 2) (half_pos hη)
  let C : ℝ := Real.pi⁻¹ * (δ ^ 2)⁻¹ * (∫ t : ℝ, ‖f t‖) + (1 + (δ ^ 2)⁻¹) * ‖f x‖
  have hC : 0 ≤ C := by
    have : 0 ≤ ∫ t : ℝ, ‖f t‖ := integral_nonneg fun _ ↦ norm_nonneg _; positivity
  filter_upwards [Ioo_mem_nhdsGT (div_pos hη (by positivity : 0 < 2 * (C + 1)))] with ε ⟨hε, hεlt⟩
  rw [dist_eq_norm, cauchyTransformR_sub_conj_eq_poisson hf x hε]
  let P : ℝ → ℝ := fun t ↦ Real.pi⁻¹ * (ε / ((t - x) ^ 2 + ε ^ 2))
  let a : ℝ := Real.pi⁻¹ * ε * (δ ^ 2)⁻¹; let b : ℝ := Real.pi⁻¹ * ε * (1 + (δ ^ 2)⁻¹) * ‖f x‖
  have hPi := integrable_poisson_kernel x hε; have hP1 := integral_poisson_kernel x hε
  have hPf : Integrable (fun t : ℝ ↦ P t • f t) := (hf.norm.const_mul (Real.pi⁻¹ * ε⁻¹)).mono'
    (hPi.aestronglyMeasurable.smul hf.aestronglyMeasurable) (Eventually.of_forall fun t ↦ by
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]; dsimp only [P]; gcongr
      rw [div_le_iff₀ (by positivity)]; nlinarith [sq_nonneg (t - x), mul_inv_cancel₀ hε.ne'])
  have hg12 : Integrable (fun t : ℝ ↦ (η / 2) * P t + a * ‖f t‖) :=
    (hPi.const_mul _).add (hf.norm.const_mul _)
  have hg3 : Integrable (fun t : ℝ ↦ b * (1 + (t - x) ^ 2)⁻¹) :=
    (integrable_inv_one_add_sq.comp_sub_right x).const_mul _
  have hbd : ∀ t : ℝ, ‖P t • (f t - f x)‖ ≤ (η / 2) * P t + a * ‖f t‖ + b * (1 + (t - x) ^ 2)⁻¹ :=
    fun t ↦ by
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      by_cases htx : |t - x| < δ
      · have hfx : ‖f t - f x‖ < η / 2 := by
          simpa [Real.dist_eq, Complex.dist_eq] using hball (by simpa [Real.dist_eq] using htx)
        nlinarith [show 0 ≤ P t by positivity, show 0 ≤ a * ‖f t‖ by positivity,
          show 0 ≤ b * (1 + (t - x) ^ 2)⁻¹ by positivity]
      · push Not at htx
        have hsq : δ ^ 2 ≤ (t - x) ^ 2 := by simpa [sq_abs] using pow_le_pow_left₀ hδ.le htx 2
        have hp : 0 < (t - x) ^ 2 := lt_of_lt_of_le (sq_pos_of_pos hδ) hsq
        have hB1 : P t ≤ a := by
          dsimp only [P, a]; rw [div_eq_mul_inv, ← mul_assoc]; gcongr; linarith [sq_nonneg ε]
        have hi : ((t - x) ^ 2 + ε ^ 2)⁻¹ ≤ (1 + (δ ^ 2)⁻¹) * (1 + (t - x) ^ 2)⁻¹ :=
          (inv_anti₀ hp (by linarith [sq_nonneg ε])).trans <| by
            rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_add, mul_one,
              inv_mul_cancel₀ hp.ne', add_comm]; gcongr
        have hB2 : P t * ‖f x‖ ≤ b * (1 + (t - x) ^ 2)⁻¹ :=
          (mul_le_mul_of_nonneg_right (show P t ≤ Real.pi⁻¹ * (ε * ((1 + (δ ^ 2)⁻¹) *
            (1 + (t - x) ^ 2)⁻¹)) by dsimp only [P]; rw [div_eq_mul_inv]; gcongr)
            (norm_nonneg _)).trans_eq (by dsimp only [b]; ring)
        have : P t * ‖f t - f x‖ ≤ a * ‖f t‖ + b * (1 + (t - x) ^ 2)⁻¹ :=
          (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by positivity)).trans
            (by rw [mul_add]; exact add_le_add (mul_le_mul_of_nonneg_right hB1 (norm_nonneg _)) hB2)
        linarith [show 0 ≤ (η / 2) * P t by positivity]
  have hig : ∫ t : ℝ, ((η / 2) * P t + a * ‖f t‖ + b * (1 + (t - x) ^ 2)⁻¹) = η / 2 + ε * C := by
    rw [integral_add hg12 hg3, integral_add (hPi.const_mul _) (hf.norm.const_mul _),
      integral_const_mul (η / 2), hP1, integral_const_mul, integral_const_mul,
      MeasureTheory.integral_sub_right_eq_self (fun u : ℝ ↦ (1 + u ^ 2)⁻¹) x,
      integral_inv_one_add_sq_univ]; dsimp only [a, b, C]; field_simp [Real.pi_ne_zero]; ring
  rw [show (∫ t : ℝ, P t • f t) - f x = ∫ t : ℝ, P t • (f t - f x) by
    conv_lhs => rw [← show ∫ t : ℝ, P t • f x = f x by rw [integral_smul_const, hP1, one_smul]]
    rw [← integral_sub hPf (hPi.smul_const _)]
    exact integral_congr_ae (Eventually.of_forall fun t ↦ (smul_sub _ _ _).symm)]
  exact ((norm_integral_le_integral_norm _).trans (integral_mono
    ((hPf.sub (hPi.smul_const _)).congr (Eventually.of_forall fun t ↦ (smul_sub _ _ _).symm)).norm
    (hg12.add hg3) hbd)).trans_lt
    (hig ▸ by have := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * (C + 1))).mp hεlt; nlinarith)

/-! ### Part 2: Fokas--Its--Kitaev `2 × 2` Riemann--Hilbert Matrix -/
/-- The `2 × 2` Fokas--Its--Kitaev matrix `Y_n(z)` (totalized to `1` at `n = 0`). -/
def fokasItsKitaevMatrix (w : ℝ → ℝ) (P : ℕ → ℝ[X]) (h : ℕ → ℝ) (n : ℕ) (z : ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ := if n = 0 then 1 else
  let c : ℂ := -2 * (Real.pi : ℂ) * Complex.I * ((h (n - 1) : ℂ))⁻¹
  !![((P n).map Complex.ofRealHom).eval z,
      cauchyTransformR (fun t ↦ (((P n).eval t * w t : ℝ) : ℂ)) z;
    c * ((P (n - 1)).map Complex.ofRealHom).eval z,
      c * cauchyTransformR (fun t ↦ (((P (n - 1)).eval t * w t : ℝ) : ℂ)) z]

/-- Definitional unfolding of `RiemannHilbert.fokasItsKitaevMatrix`. -/
theorem fokasItsKitaevMatrix_def (w : ℝ → ℝ) (P : ℕ → ℝ[X]) (h : ℕ → ℝ) (n : ℕ) (z : ℂ) :
    fokasItsKitaevMatrix w P h n z = if n = 0 then 1 else
      let c : ℂ := -2 * (Real.pi : ℂ) * Complex.I * ((h (n - 1) : ℂ))⁻¹
      !![((P n).map Complex.ofRealHom).eval z,
          cauchyTransformR (fun t ↦ (((P n).eval t * w t : ℝ) : ℂ)) z;
        c * ((P (n - 1)).map Complex.ofRealHom).eval z,
          c * cauchyTransformR (fun t ↦ (((P (n - 1)).eval t * w t : ℝ) : ℂ)) z] := by rfl

/-- At `n = 0`, `fokasItsKitaevMatrix` is the identity matrix. -/
@[simp, grind =] theorem fokasItsKitaevMatrix_zero (w : ℝ → ℝ) (P : ℕ → ℝ[X]) (h : ℕ → ℝ) (z : ℂ) :
    fokasItsKitaevMatrix w P h 0 z = 1 := by rfl

/-- The upper-triangular jump matrix `J(x) = !![1, w(x); 0, 1]` on `ℝ`. -/
def fokasItsKitaevJump (w : ℝ → ℝ) (x : ℝ) : Matrix (Fin 2) (Fin 2) ℂ := !![1, (w x : ℂ); 0, 1]

/-- Definitional unfolding of `RiemannHilbert.fokasItsKitaevJump`. -/
theorem fokasItsKitaevJump_def (w : ℝ → ℝ) (x : ℝ) :
    fokasItsKitaevJump w x = !![1, (w x : ℂ); 0, 1] := by rfl

/-- The Fokas--Its--Kitaev jump matrix has unit determinant. -/
@[simp, grind =] theorem det_fokasItsKitaevJump (w : ℝ → ℝ) (x : ℝ) :
    (fokasItsKitaevJump w x).det = 1 := by simp [fokasItsKitaevJump_def, Matrix.det_fin_two]
section FIK
variable {w : ℝ → ℝ} {P : ℕ → ℝ[X]} {h : ℕ → ℝ}
private abbrev cpoly (Q : ℝ[X]) (z : ℂ) : ℂ := (Q.map Complex.ofRealHom).eval z

private abbrev cw (w : ℝ → ℝ) (Q : ℝ[X]) (t : ℝ) : ℂ := ((Q.eval t * w t : ℝ) : ℂ)

private abbrev fikC (r : ℝ) : ℂ := -2 * (Real.pi : ℂ) * Complex.I * (r : ℂ)⁻¹

private lemma cpoly_ofReal (Q : ℝ[X]) (u : ℝ) : cpoly Q (u : ℂ) = ((Q.eval u : ℝ) : ℂ) :=
  Polynomial.eval_map_apply Complex.ofRealHom u

private lemma integrable_cw (hO : Polynomial.IsMonicOrthogonalOn Set.univ w P h) (Q : ℝ[X]) :
    Integrable (cw w Q) :=
  Complex.ofRealCLM.integrable_comp (integrableOn_univ.mp (hO.integrableOn_eval_mul_weight Q))

private lemma integrable_pow_cw (hO : Polynomial.IsMonicOrthogonalOn Set.univ w P h)
    (Q : ℝ[X]) (j : ℕ) : Integrable (fun t : ℝ ↦ (t : ℂ) ^ j * cw w Q t) :=
  (show cw w (X ^ j * Q) = fun t : ℝ ↦ (t : ℂ) ^ j * cw w Q t from
    funext fun t ↦ by simp [cw, Polynomial.eval_mul, Polynomial.eval_pow, mul_assoc]) ▸
    integrable_cw hO (X ^ j * Q)

private lemma integral_pow_cw (w : ℝ → ℝ) (Q : ℝ[X]) (j : ℕ) :
    ∫ t : ℝ, (t : ℂ) ^ j * cw w Q t = (((∫ t : ℝ, t ^ j * Q.eval t * w t : ℝ)) : ℂ) := by
  simpa [cw, mul_assoc] using integral_ofReal (𝕜 := ℂ) (f := fun t : ℝ ↦ t ^ j * Q.eval t * w t)

private lemma christoffelDarboux_complex (hO : Polynomial.IsMonicOrthogonalOn Set.univ w P h)
    (m : ℕ) (z ζ : ℂ) :
    (z - ζ) * ∑ j ∈ Finset.range (m + 1), cpoly (P j) z * cpoly (P j) ζ / (h j : ℂ) =
      (cpoly (P (m + 1)) z * cpoly (P m) ζ - cpoly (P m) z * cpoly (P (m + 1)) ζ) / (h m : ℂ) := by
  have hrec : ∀ k u, u * cpoly (P k) u = cpoly (P (k + 1)) u +
      (monicRecAlpha Set.univ w P h k : ℂ) * cpoly (P k) u +
      (monicRecBeta h k : ℂ) * cpoly (P (k - 1)) u := fun k u ↦ by
    simpa [cpoly, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X] using
      congrArg (fun Q : ℝ[X] ↦ cpoly Q u) (hO.three_term_recurrence k)
  induction m with
  | zero =>
    have hP0 : ∀ u, cpoly (P 0) u = 1 := fun u ↦ by simp [cpoly, hO.poly_zero_eq_one]
    have hz := hrec 0 z; have hζ := hrec 0 ζ
    simp only [hP0, monicRecBeta_zero, mul_one, Complex.ofReal_zero, add_zero] at hz hζ
    simp only [Finset.sum_range_one, hP0, mul_one, one_mul, zero_add]
    rw [show cpoly (P 1) z - cpoly (P 1) ζ = z - ζ by linear_combination hz.symm - hζ.symm]; ring
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih]; have hz := hrec (m + 1) z; have hζ := hrec (m + 1) ζ
    simp only [monicRecBeta_succ, Nat.add_sub_cancel, Complex.ofReal_div] at hz hζ
    rw [mul_div_assoc', show (z - ζ) * (cpoly (P (m + 1)) z * cpoly (P (m + 1)) ζ) =
        (cpoly (P (m + 2)) z * cpoly (P (m + 1)) ζ - cpoly (P (m + 1)) z * cpoly (P (m + 2)) ζ) +
        (h (m + 1) : ℂ) / (h m : ℂ) * (cpoly (P m) z * cpoly (P (m + 1)) ζ -
          cpoly (P (m + 1)) z * cpoly (P m) ζ) by
      linear_combination cpoly (P (m + 1)) ζ * hz - cpoly (P (m + 1)) z * hζ]
    field_simp [Complex.ofReal_ne_zero.mpr (hO.normSq_ne_zero m),
      Complex.ofReal_ne_zero.mpr (hO.normSq_ne_zero (m + 1))]; ring

/-- Entrywise holomorphy of `fokasItsKitaevMatrix w P h n` on `{z | z.im ≠ 0}`. -/
theorem differentiableOn_fokasItsKitaevMatrix
    (hO : Polynomial.IsMonicOrthogonalOn Set.univ w P h) {n : ℕ} (hn : 1 ≤ n) (i j : Fin 2) :
    DifferentiableOn ℂ (fun z ↦ fokasItsKitaevMatrix w P h n z i j) {z : ℂ | z.im ≠ 0} := by
  have hp : ∀ k, DifferentiableOn ℂ (cpoly (P k)) {z : ℂ | z.im ≠ 0} :=
    fun k ↦ ((P k).map Complex.ofRealHom).differentiable.differentiableOn
  have hc : ∀ k, DifferentiableOn ℂ (cauchyTransformR (cw w (P k))) {z : ℂ | z.im ≠ 0} :=
    fun k ↦ differentiableOn_cauchyTransformR (integrable_cw hO (P k))
  fin_cases i <;> fin_cases j <;>
    simp only [fokasItsKitaevMatrix_def, Nat.ne_of_gt hn, ↓reduceIte, Matrix.of_apply]
  exacts [hp n, hc n, (hp (n - 1)).const_mul _, (hc (n - 1)).const_mul _]

/-- Exact unit determinant of the Fokas--Its--Kitaev matrix off `ℝ`. -/
theorem det_fokasItsKitaevMatrix (hO : Polynomial.IsMonicOrthogonalOn Set.univ w P h)
    {n : ℕ} (hn : 1 ≤ n) {z : ℂ} (hz : z.im ≠ 0) : (fokasItsKitaevMatrix w P h n z).det = 1 := by
  cases n with | zero => omega | succ m =>
    simp only [fokasItsKitaevMatrix_def, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel,
      Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, cauchyTransformR_def]
    have hm : (h m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hO.normSq_ne_zero m)
    set I0 := ∫ t : ℝ, cw w (P m) t / ((t : ℂ) - z)
    set I1 := ∫ t : ℝ, cw w (P (m + 1)) t / ((t : ℂ) - z)
    change cpoly (P (m + 1)) z * (fikC (h m) * ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ * I0)) -
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ * I1 * (fikC (h m) * cpoly (P m) z) = 1
    rw [show cpoly (P (m + 1)) z * (fikC (h m) * ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ * I0)) -
        (2 * (Real.pi : ℂ) * Complex.I)⁻¹ * I1 * (fikC (h m) * cpoly (P m) z) =
        -((h m : ℂ))⁻¹ * (cpoly (P (m + 1)) z * I0 - cpoly (P m) z * I1) by
        dsimp only [fikC]; field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero,
          Complex.I_ne_zero, hm]; ring, ← integral_const_mul, ← integral_const_mul,
      ← integral_sub ((integrable_div_sub (integrable_cw hO (P m)) hz).const_mul _)
        ((integrable_div_sub (integrable_cw hO (P (m + 1))) hz).const_mul _), ← integral_const_mul,
      show (∫ t : ℝ, -((h m : ℂ))⁻¹ * (cpoly (P (m + 1)) z * (cw w (P m) t / ((t : ℂ) - z)) -
          cpoly (P m) z * (cw w (P (m + 1)) t / ((t : ℂ) - z)))) =
        ∫ t : ℝ, ∑ j ∈ Finset.range (m + 1), (cpoly (P j) z / (h j : ℂ)) * cw w (P j) t from
        integral_congr_ae (Eventually.of_forall fun t ↦ by
          dsimp only; have htz := sub_real_ne_zero hz t
          have hzt : z - (t : ℂ) ≠ 0 := fun h0 ↦ htz (by linear_combination -h0)
          have hcd := christoffelDarboux_complex hO m z (t : ℂ)
          rw [← show (∑ j ∈ Finset.range (m + 1), cpoly (P j) z * cpoly (P j) (t : ℂ) /
              (h j : ℂ)) * (w t : ℂ) =
              ∑ j ∈ Finset.range (m + 1), (cpoly (P j) z / (h j : ℂ)) * cw w (P j) t by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ by
              rw [cpoly_ofReal]; simp only [cw, Complex.ofReal_mul]; ring,
            show ∑ j ∈ Finset.range (m + 1), cpoly (P j) z * cpoly (P j) (t : ℂ) / (h j : ℂ) =
              (cpoly (P (m + 1)) z * cpoly (P m) (t : ℂ) -
                cpoly (P m) z * cpoly (P (m + 1)) (t : ℂ)) / ((h m : ℂ) * (z - (t : ℂ))) by
              rw [eq_div_iff (mul_ne_zero hm hzt)]; linear_combination (eq_div_iff hm).mp hcd]
          simp only [cpoly_ofReal, cw, Complex.ofReal_mul]; field_simp [hm, htz, hzt]; ring),
      integral_finsetSum _ (fun j _ ↦ (integrable_cw hO (P j)).const_mul _)]
    have hterm : ∀ j ∈ Finset.range (m + 1),
        (∫ t : ℝ, (cpoly (P j) z / (h j : ℂ)) * cw w (P j) t) = if j = 0 then 1 else 0 :=
      fun j _ ↦ by
        rw [integral_const_mul, show ∫ t : ℝ, cw w (P j) t =
          ((∫ t : ℝ, (P j).eval t * w t : ℝ) : ℂ) from integral_ofReal (𝕜 := ℂ)]
        have h0 := hO.ortho 0 j; rw [setIntegral_univ, hO.poly_zero_eq_one] at h0
        simp only [Polynomial.eval_one, one_mul] at h0; split_ifs with hj0
        · subst hj0; simp only [↓reduceIte] at h0; rw [h0]
          simp only [cpoly, hO.poly_zero_eq_one, Polynomial.map_one, Polynomial.eval_one]
          exact div_mul_cancel₀ 1 (Complex.ofReal_ne_zero.mpr (hO.normSq_ne_zero 0))
        · simp only [Ne.symm hj0, ↓reduceIte] at h0; rw [h0, Complex.ofReal_zero, mul_zero]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']; simp

/-- Boundary jump theorem for `fokasItsKitaevMatrix` at points of continuity of `w`. -/
theorem tendsto_fokasItsKitaevMatrix_jump (hO : Polynomial.IsMonicOrthogonalOn Set.univ w P h)
    {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hw : ContinuousAt w x) :
    Tendsto (fun ε : ℝ ↦ fokasItsKitaevMatrix w P h n ((x : ℂ) + (ε : ℂ) * Complex.I) -
        fokasItsKitaevMatrix w P h n ((x : ℂ) - (ε : ℂ) * Complex.I) * fokasItsKitaevJump w x)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have h0 : Tendsto (fun ε : ℝ ↦ (ε : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℂ)) :=
    (Complex.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds
  have hmi : Tendsto (fun ε : ℝ ↦ (x : ℂ) - (ε : ℂ) * Complex.I) (𝓝[>] (0 : ℝ)) (𝓝 (x : ℂ)) := by
    simpa using tendsto_const_nhds.sub (h0.mul tendsto_const_nhds)
  have hpl : Tendsto (fun ε : ℝ ↦ (x : ℂ) + (ε : ℂ) * Complex.I) (𝓝[>] (0 : ℝ)) (𝓝 (x : ℂ)) := by
    simpa using tendsto_const_nhds.add (h0.mul tendsto_const_nhds)
  have hpoly : ∀ k, Tendsto (fun ε : ℝ ↦ cpoly (P k) ((x : ℂ) + (ε : ℂ) * Complex.I) -
      cpoly (P k) ((x : ℂ) - (ε : ℂ) * Complex.I)) (𝓝[>] (0 : ℝ)) (𝓝 0) := fun k ↦ by
    have hc := ((P k).map Complex.ofRealHom).continuous.tendsto (x : ℂ)
    simpa [cpoly] using (hc.comp hpl).sub (hc.comp hmi)
  have hjump : ∀ k, Tendsto (fun ε : ℝ ↦
      cauchyTransformR (cw w (P k)) ((x : ℂ) + (ε : ℂ) * Complex.I) -
        (cpoly (P k) ((x : ℂ) - (ε : ℂ) * Complex.I) * (w x : ℂ) +
          cauchyTransformR (cw w (P k)) ((x : ℂ) - (ε : ℂ) * Complex.I)))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := fun k ↦ by
    have hsp := tendsto_cauchyTransformR_sub_conj (integrable_cw hO (P k))
      (Complex.continuous_ofReal.continuousAt.comp ((P k).continuous.continuousAt.mul hw))
    have hmul := (((P k).map Complex.ofRealHom).continuous.tendsto (x : ℂ)).comp hmi |>.mul
      (tendsto_const_nhds (x := (w x : ℂ)))
    rw [show ((P k).map Complex.ofRealHom).eval (x : ℂ) = (((P k).eval x : ℝ) : ℂ) from
      cpoly_ofReal (P k) x, ← Complex.ofReal_mul] at hmul
    have hsub := hsp.sub hmul; rw [sub_self] at hsub
    exact hsub.congr fun ε ↦ by dsimp only [cpoly, cw, Function.comp_def]; ring
  refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.zero_apply, fokasItsKitaevMatrix_def, fokasItsKitaevJump_def, Nat.ne_of_gt hn,
      ↓reduceIte, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, mul_one, mul_zero, add_zero]
  · exact hpoly n
  · exact hjump n
  · have h1 := (hpoly (n - 1)).const_mul (fikC (h (n - 1)))
    rw [mul_zero] at h1; exact h1.congr fun ε ↦ by dsimp only [cpoly, fikC]; ring
  · have h1 := (hjump (n - 1)).const_mul (fikC (h (n - 1)))
    rw [mul_zero] at h1; exact h1.congr fun ε ↦ by dsimp only [fikC]; ring

/-- Explicit `O(|z.im|⁻¹)` bound for the `(0, 1)` entry of `Y_n(z) * diag(z⁻ⁿ, zⁿ)`. -/
theorem norm_fokasItsKitaevMatrix_entry01_mul_pow_le
    (hO : Polynomial.IsMonicOrthogonalOn Set.univ w P h) {n : ℕ} (hn : 1 ≤ n)
    {z : ℂ} (hz : z.im ≠ 0) : ‖fokasItsKitaevMatrix w P h n z 0 1 * z ^ n‖ ≤
      (2 * Real.pi * |z.im|)⁻¹ * ∫ t : ℝ, ‖(t : ℂ) ^ n * (((P n).eval t * w t : ℝ) : ℂ)‖ := by
  simp only [fokasItsKitaevMatrix_def, Nat.ne_of_gt hn, ↓reduceIte, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rw [cauchyTransformR_eq_div_pow_of_moments_zero (n := n) (fun j _ ↦ integrable_pow_cw hO (P n) j)
      (fun j hj ↦ by rw [integral_pow_cw]; have ho := hO.integral_pow_mul_eq_zero_of_lt hj
                     rw [setIntegral_univ] at ho; simp [ho]) hz,
    div_mul_cancel₀ _ (pow_ne_zero n fun h0 ↦ hz (by simp [h0]))]
  exact norm_cauchyTransformR_le (integrable_pow_cw hO (P n) n) hz

/-- Explicit `O(|z.im|⁻¹)` bound for the `(1, 1)` entry of `Y_n(z) * diag(z⁻ⁿ, zⁿ) - 1`. -/
theorem norm_fokasItsKitaevMatrix_entry11_mul_pow_sub_one_le
    (hO : Polynomial.IsMonicOrthogonalOn Set.univ w P h) {n : ℕ} (hn : 1 ≤ n)
    {z : ℂ} (hz : z.im ≠ 0) : ‖fokasItsKitaevMatrix w P h n z 1 1 * z ^ n - 1‖ ≤
      (h (n - 1) * |z.im|)⁻¹ * ∫ t : ℝ, ‖(t : ℂ) ^ n * (((P (n - 1)).eval t * w t : ℝ) : ℂ)‖ := by
  cases n with | zero => omega | succ m =>
    have hz0 : z ≠ 0 := fun h0 ↦ hz (by simp [h0])
    have hm : (h m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hO.normSq_ne_zero m)
    simp only [fokasItsKitaevMatrix_def, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel,
      Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    change ‖fikC (h m) * cauchyTransformR (cw w (P m)) z * z ^ (m + 1) - 1‖ ≤ _
    rw [cauchyTransformR_eq_sum_moments_add (m :=
      m + 1) (fun j _ ↦ integrable_pow_cw hO (P m) j) hz,
      show ∑ j ∈ Finset.range (m + 1), (∫ t : ℝ, (t : ℂ) ^ j * cw w (P m) t) / z ^ (j + 1) =
          (h m : ℂ) / z ^ (m + 1) by
        rw [Finset.sum_range_succ, Finset.sum_eq_zero fun j hj ↦ by
          rw [integral_pow_cw]
          have ho := hO.integral_pow_mul_eq_zero_of_lt (Finset.mem_range.mp hj)
          rw [setIntegral_univ] at ho; simp [ho], zero_add, integral_pow_cw]
        have htop := hO.integral_pow_mul_eq_normSq m; rw [setIntegral_univ] at htop; rw [htop],
      show fikC (h m) * (-(2 * (Real.pi : ℂ) * Complex.I)⁻¹ * ((h m : ℂ) / z ^ (m + 1)) +
          cauchyTransformR (fun t ↦ (t : ℂ) ^ (m + 1) * cw w (P m) t) z / z ^ (m + 1)) *
            z ^ (m + 1) - 1 =
        fikC (h m) * cauchyTransformR (fun t ↦ (t : ℂ) ^ (m + 1) * cw w (P m) t) z by
        dsimp only [fikC]; field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero,
          Complex.I_ne_zero, hm, hz0, pow_ne_zero (m + 1) hz0]; ring,
      norm_mul, show ‖fikC (h m)‖ = 2 * Real.pi * (h m)⁻¹ by
        simp only [fikC, norm_mul, norm_neg, norm_inv, Complex.norm_I, Complex.norm_ofNat,
          Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos,
          abs_of_pos (hO.normSq_pos m), mul_one]]
    exact (mul_le_mul_of_nonneg_left
      (norm_cauchyTransformR_le (integrable_pow_cw hO (P m) (m + 1)) hz)
      (by have := hO.normSq_pos m; positivity)).trans_eq
      (by field_simp [Real.pi_ne_zero, hO.normSq_ne_zero m, abs_ne_zero.mpr hz])

private lemma tendsto_poly_mul_inv_pow {Q : ℝ[X]} {n : ℕ} (hdeg : Q.natDegree ≤ n)
    {l : Filter ℂ} (hl : Tendsto (fun z : ℂ ↦ ‖z‖) l atTop) :
    Tendsto (fun z : ℂ ↦ cpoly Q z * z⁻¹ ^ n) l (𝓝 ((Q.coeff n : ℂ))) := by
  have hinv : Tendsto (fun z : ℂ ↦ z⁻¹) l (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.mpr
    (by simpa [Function.comp_def, norm_inv] using tendsto_inv_atTop_zero.comp hl)
  have hsum0 : ∀ k ≤ n, Tendsto (fun z : ℂ ↦ ∑ j ∈ Finset.range k,
      (Q.coeff j : ℂ) * z⁻¹ ^ (n - j)) l (𝓝 0) := fun k ↦ by
    induction k with | zero => intro _; simp [tendsto_const_nhds] | succ k ih =>
      intro hk; have ht := (hinv.pow (n - k)).const_mul (Q.coeff k : ℂ)
      rw [zero_pow (by omega), mul_zero] at ht
      simpa [Finset.sum_range_succ] using (ih (by omega)).add ht
  have hadd := (tendsto_const_nhds (x := (Q.coeff n : ℂ))).add (hsum0 n le_rfl)
  rw [add_zero] at hadd; refine hadd.congr' (hl.eventually_gt_atTop 0 |>.mono fun z hz ↦ ?_)
  have hz0 : z ≠ 0 := norm_pos_iff.mp hz; dsimp only [cpoly]; symm
  rw [Polynomial.eval_eq_sum_range' (lt_of_le_of_lt Polynomial.natDegree_map_le
    (Nat.lt_succ_of_le hdeg)), Finset.sum_range_succ, add_mul, Finset.sum_mul, add_comm]; congr 1
  · simp only [Polynomial.coeff_map, Complex.ofRealHom_eq_coe]
    rw [mul_assoc, ← mul_pow, mul_inv_cancel₀ hz0, one_pow, mul_one]
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    simp only [Polynomial.coeff_map, Complex.ofRealHom_eq_coe]; rw [mul_assoc]; congr 1
    set d := n - j; have hs : n = j + d :=
      (Nat.add_sub_of_le (le_of_lt (Finset.mem_range.mp hj))).symm
    conv_lhs => rw [hs, pow_add, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hz0, one_pow, one_mul]

/-- Asymptotic normalization of `fokasItsKitaevMatrix` along any filter where `|z.im| → ∞`. -/
theorem tendsto_fokasItsKitaevMatrix_mul_diag_of_tendsto_abs_im
    (hO : Polynomial.IsMonicOrthogonalOn Set.univ w P h) {n : ℕ} (hn : 1 ≤ n)
    {l : Filter ℂ} (hl : Tendsto (fun z : ℂ ↦ |z.im|) l atTop) :
    Tendsto (fun z : ℂ ↦ fokasItsKitaevMatrix w P h n z * Matrix.diagonal ![z⁻¹ ^ n, z ^ n])
      l (𝓝 1) := by
  have hn0 : n ≠ 0 := Nat.ne_of_gt hn
  have hnorm : Tendsto (fun z : ℂ ↦ ‖z‖) l atTop :=
    tendsto_atTop_mono (fun z ↦ Complex.abs_im_le_norm z) hl
  refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Matrix.mul_apply, Matrix.diagonal_apply, Fin.sum_univ_two,
      Matrix.one_apply, Fin.isValue, ↓reduceIte, Fin.reduceEq, mul_zero, add_zero, zero_add,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  · simp only [fokasItsKitaevMatrix_def, hn0, ↓reduceIte, Matrix.of_apply, Matrix.cons_val_zero]
    have hPn : (P n).coeff n = 1 := by simpa [hO.natDegree] using (hO.monic n).coeff_natDegree
    simpa [cpoly, hPn] using tendsto_poly_mul_inv_pow (hO.natDegree n).le hnorm
  · exact squeeze_zero_norm' (a := fun z : ℂ ↦ (2 * Real.pi * |z.im|)⁻¹ *
        ∫ t : ℝ, ‖(t : ℂ) ^ n * cw w (P n) t‖) (hl.eventually_gt_atTop 0 |>.mono fun z hz ↦
      norm_fokasItsKitaevMatrix_entry01_mul_pow_le hO hn (abs_pos.mp hz))
      (tendsto_inv_mul_const_zero hl _ _)
  · simp only [fokasItsKitaevMatrix_def, hn0, ↓reduceIte, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    have hlim := tendsto_poly_mul_inv_pow (n := n) (by rw [hO.natDegree (n - 1)]; omega) hnorm
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hO.natDegree (n - 1)]; omega),
      Complex.ofReal_zero] at hlim
    have h1 := hlim.const_mul (fikC (h (n - 1)))
    rw [mul_zero] at h1; exact h1.congr fun z ↦ by dsimp only [cpoly, fikC]; ring
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero_norm' (a := fun z : ℂ ↦ (h (n - 1) * |z.im|)⁻¹ *
        ∫ t : ℝ, ‖(t : ℂ) ^ n * cw w (P (n - 1)) t‖) (hl.eventually_gt_atTop 0 |>.mono fun z hz ↦ by
      simpa [Real.norm_of_nonneg (norm_nonneg _)] using
        norm_fokasItsKitaevMatrix_entry11_mul_pow_sub_one_le hO hn (abs_pos.mp hz))
      (tendsto_inv_mul_const_zero hl _ _)

/-- Vertical-ray asymptotic normalization of `fokasItsKitaevMatrix` as `|y| → ∞`. -/
theorem tendsto_fokasItsKitaevMatrix_mul_diag_im
    (hO : Polynomial.IsMonicOrthogonalOn Set.univ w P h) {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    Tendsto (fun y : ℝ ↦ fokasItsKitaevMatrix w P h n ((x : ℂ) + (y : ℂ) * Complex.I) *
        Matrix.diagonal
          ![((x : ℂ) + (y : ℂ) * Complex.I)⁻¹ ^ n, ((x : ℂ) + (y : ℂ) * Complex.I) ^ n])
      (cocompact ℝ) (𝓝 1) :=
  (tendsto_fokasItsKitaevMatrix_mul_diag_of_tendsto_abs_im hO hn
    (l := Filter.map (fun y : ℝ ↦ (x : ℂ) + (y : ℂ) * Complex.I) (cocompact ℝ))
    (Filter.tendsto_map'_iff.mpr <| (tendsto_norm_cocompact_atTop (E := ℝ)).congr fun y ↦ by
      simp [Real.norm_eq_abs])).comp tendsto_map

/-! ### Part 3: Christoffel--Darboux Kernel Recovery, Uniqueness, and Converse -/
/-- Matrix-inverse entry recovery off `ℝ` for `((Y_n(ζ))⁻¹ * Y_n(z)) 1 0`. -/
theorem fokasItsKitaevMatrix_inv_mul_entry10
    (hO : Polynomial.IsMonicOrthogonalOn Set.univ w P h) {n : ℕ} (hn : 1 ≤ n)
    {z ζ : ℂ} (hζ : ζ.im ≠ 0) :
    ((fokasItsKitaevMatrix w P h n ζ)⁻¹ * fokasItsKitaevMatrix w P h n z) 1 0 =
      2 * (Real.pi : ℂ) * Complex.I * (z - ζ) * ∑ j ∈ Finset.range n,
        ((P j).map Complex.ofRealHom).eval z * ((P j).map Complex.ofRealHom).eval ζ /
          (h j : ℂ) := by
  cases n with | zero => omega | succ m =>
    rw [Matrix.inv_def, det_fokasItsKitaevMatrix hO hn hζ, Ring.inverse_one, one_smul]
    simp only [Matrix.mul_apply, Matrix.adjugate_fin_two, Fin.sum_univ_two, Matrix.of_apply,
      fokasItsKitaevMatrix_def, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [mul_assoc (2 * (Real.pi : ℂ) * Complex.I), christoffelDarboux_complex hO m z ζ]; ring

/-- Real-line Christoffel--Darboux kernel recovery from the first column of `Y_n`. -/
theorem christoffelDarbouxKernel_eq_fokasItsKitaev
    (hO : Polynomial.IsMonicOrthogonalOn Set.univ w P h) {n : ℕ} (hn : 1 ≤ n)
    {x y : ℝ} (hxy : x ≠ y) : (Polynomial.christoffelDarbouxKernel P h n x y : ℂ) =
      (2 * (Real.pi : ℂ) * Complex.I * ((x : ℂ) - (y : ℂ)))⁻¹ *
        (fokasItsKitaevMatrix w P h n (y : ℂ) 0 0 * fokasItsKitaevMatrix w P h n (x : ℂ) 1 0 -
          fokasItsKitaevMatrix w P h n (y : ℂ) 1 0 * fokasItsKitaevMatrix w P h n (x : ℂ) 0 0) := by
  cases n with | zero => omega | succ m =>
    have hcd := congrArg Complex.ofReal (hO.christoffelDarboux m x y)
    simp only [Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_div] at hcd
    simp only [fokasItsKitaevMatrix_def, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hm : (h m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hO.normSq_ne_zero m)
    change _ = (2 * (Real.pi : ℂ) * Complex.I * ((x : ℂ) - (y : ℂ)))⁻¹ *
      (cpoly (P (m + 1)) (y : ℂ) * (fikC (h m) * cpoly (P m) (x : ℂ)) -
        fikC (h m) * cpoly (P m) (y : ℂ) * cpoly (P (m + 1)) (x : ℂ))
    rw [cpoly_ofReal, cpoly_ofReal, cpoly_ofReal, cpoly_ofReal]; dsimp only [fikC]
    field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero, Complex.I_ne_zero,
      sub_ne_zero.mpr (Complex.ofReal_injective.ne hxy),
        hm]; linear_combination (eq_div_iff hm).mp hcd

/-- Exact recovery of the symmetrized weighted Christoffel--Darboux kernel from the
Fokas--Its--Kitaev matrix. -/
theorem weightedChristoffelDarbouxKernel_eq_fokasItsKitaev
    (hO : Polynomial.IsMonicOrthogonalOn Set.univ w P h) {n : ℕ} (hn : 1 ≤ n)
    {x y : ℝ} (hxy : x ≠ y) :
    ((Real.sqrt (w x * w y) * Polynomial.christoffelDarbouxKernel P h n x y : ℝ) : ℂ) =
      (Real.sqrt (w x * w y) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I * ((x : ℂ) - (y : ℂ)))⁻¹ *
        (fokasItsKitaevMatrix w P h n (y : ℂ) 0 0 * fokasItsKitaevMatrix w P h n (x : ℂ) 1 0 -
          fokasItsKitaevMatrix w P h n (y : ℂ) 1 0 * fokasItsKitaevMatrix w P h n (x : ℂ) 0 0) := by
  rw [Complex.ofReal_mul, christoffelDarbouxKernel_eq_fokasItsKitaev hO hn hxy, ← mul_assoc]

/-- **Liouville Uniqueness** for the Fokas--Its--Kitaev Riemann--Hilbert problem. -/
theorem fokasItsKitaevMatrix_unique_of_entire_ratio
    (hO : Polynomial.IsMonicOrthogonalOn Set.univ w P h) {n : ℕ} (hn : 1 ≤ n)
    {M E : ℂ → Matrix (Fin 2) (Fin 2) ℂ} (hE_diff : ∀ i j, Differentiable ℂ (fun z ↦ E z i j))
    (hE_lim : Tendsto E (cocompact ℂ) (𝓝 1))
    (hME : ∀ z : ℂ, z.im ≠ 0 → M z * (fokasItsKitaevMatrix w P h n z)⁻¹ = E z)
    {z : ℂ} (hz : z.im ≠ 0) : M z = fokasItsKitaevMatrix w P h n z := by
  have hE1 : E z = 1 := by
    ext i j; have hlim := tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hE_lim i) j
    obtain ⟨K, hK, hKs⟩ := mem_cocompact.mp
      ((Metric.tendsto_nhds.mp hlim 1 zero_lt_one).mono fun _ hw ↦ by simpa [dist_eq_norm] using hw)
    have hbdd : Bornology.IsBounded (Set.range (fun u ↦ E u i j)) :=
      ((hK.image (hE_diff i j).continuous).isBounded.union
        (Metric.isBounded_ball (x := (1 : Matrix (Fin 2) (Fin 2) ℂ) i j) (r := 1))).subset <| by
        rintro _ ⟨u, rfl⟩; by_cases hm : u ∈ K
        · exact Or.inl ⟨u, hm, rfl⟩
        · exact Or.inr (by simpa [Metric.mem_ball, dist_eq_norm] using hKs hm)
    exact tendsto_nhds_unique (tendsto_const_nhds.congr fun u ↦
      ((hE_diff i j).apply_eq_apply_of_bounded hbdd u z).symm) hlim
  rw [← Matrix.mul_one (M z), ← Matrix.nonsing_inv_mul _
    (by rw [det_fokasItsKitaevMatrix hO hn hz]; exact isUnit_one), ← Matrix.mul_assoc, hME z hz,
    hE1, Matrix.one_mul]

/-- **Converse FIK Characterization**: monic `Q` of degree `n` with `C(Q w)(I y) * (I y)^n → 0`
equals `P n`. -/
theorem eq_of_fokasItsKitaev_asymptotics (hO : Polynomial.IsMonicOrthogonalOn Set.univ w P h)
    {n : ℕ} {Q : ℝ[X]} (hQm : Q.Monic) (hQd : Q.natDegree = n)
    (hlim : Tendsto (fun y : ℝ ↦ cauchyTransformR (fun t ↦ ((Q.eval t * w t : ℝ) : ℂ))
        (Complex.I * (y : ℂ)) * (Complex.I * (y : ℂ)) ^ n) atTop (𝓝 0)) : Q = P n := by
  let iy : ℝ → ℂ := fun y ↦ Complex.I * (y : ℂ)
  have hinv : Tendsto (fun y ↦ (iy y)⁻¹) atTop (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.mpr
    ((tendsto_inv_atTop_zero.comp tendsto_abs_atTop_atTop).congr fun y ↦ by simp [iy, norm_inv])
  have hmom : ∀ k < n, ∫ t : ℝ, t ^ k * Q.eval t * w t = 0 := fun k ↦ by
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hkn
      have hIy : ∀ {y : ℝ}, 0 < y → iy y ≠ 0 := fun hy ↦
        mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hy.ne')
      have hlhs : Tendsto (fun y ↦ cauchyTransformR (cw w Q) (iy y) * iy y ^ (k + 1)) atTop
          (𝓝 0) := by
        set d := n - (k + 1); have hm0 := hlim.mul (hinv.pow d); rw [zero_mul] at hm0
        refine hm0.congr' (eventually_gt_atTop (0 : ℝ) |>.mono fun y hy ↦ ?_)
        have hsp : n = (k + 1) + d := (Nat.add_sub_of_le (Nat.succ_le_of_lt hkn)).symm
        conv_lhs => rw [hsp, pow_add, mul_assoc, mul_assoc, ← mul_pow, mul_inv_cancel₀ (hIy hy),
          one_pow, mul_one]
      have hrem : Tendsto (fun y ↦ cauchyTransformR (fun t ↦ (t : ℂ) ^ (k + 1) * cw w Q t) (iy y))
          atTop (𝓝 0) := squeeze_zero_norm' (a := fun y : ℝ ↦ (2 * Real.pi * y)⁻¹ *
            ∫ t : ℝ, ‖(t : ℂ) ^ (k + 1) * cw w Q t‖) (eventually_gt_atTop (0 : ℝ) |>.mono fun y hy ↦
            by have hle := norm_cauchyTransformR_le (integrable_pow_cw hO Q (k + 1))
                (z := iy y) (by simp [iy, hy.ne'])
               rwa [show |(iy y).im| = y by simp [iy, abs_of_pos hy]] at hle)
          (tendsto_inv_mul_const_zero tendsto_id _ _)
      have hrhs : Tendsto (fun y ↦ cauchyTransformR (cw w Q) (iy y) * iy y ^ (k + 1)) atTop
          (𝓝 (-(2 * (Real.pi : ℂ) * Complex.I)⁻¹ * ∫ t : ℝ, (t : ℂ) ^ k * cw w Q t)) := by
        have hadd := (tendsto_const_nhds (x := -(2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
          ∫ t : ℝ, (t : ℂ) ^ k * cw w Q t)).add hrem; rw [add_zero] at hadd
        refine hadd.congr' (eventually_gt_atTop (0 : ℝ) |>.mono fun y hy ↦ ?_); dsimp only; symm
        rw [cauchyTransformR_eq_sum_moments_add (f := cw w Q) (m := k + 1)
          (fun j _ ↦ integrable_pow_cw hO Q j) (z := iy y) (by simp [iy, hy.ne']),
          Finset.sum_range_succ, Finset.sum_eq_zero (fun j hj ↦ by
            have hjk := Finset.mem_range.mp hj
            rw [integral_pow_cw, ih j hjk (hjk.trans hkn), Complex.ofReal_zero, zero_div]),
          zero_add, add_mul, div_mul_cancel₀ _ (pow_ne_zero (k + 1) (hIy hy)),
          mul_div_assoc', div_mul_cancel₀ _ (pow_ne_zero (k + 1) (hIy hy))]
      have hint0 := (mul_eq_zero.mp (tendsto_nhds_unique hrhs hlhs)).resolve_left <|
        neg_ne_zero.mpr <| inv_ne_zero <| mul_ne_zero (mul_ne_zero two_ne_zero
          (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
      rw [integral_pow_cw] at hint0; exact Complex.ofReal_injective (by simpa using hint0)
  cases n with
  | zero => rw [hO.poly_zero_eq_one]; exact Polynomial.eq_one_of_monic_natDegree_zero hQm hQd
  | succ m =>
    have hdeg : (Q - P (m + 1)).natDegree ≤ m := Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
      fun k hk ↦ by
        rw [Polynomial.coeff_sub]; rcases eq_or_lt_of_le (Nat.succ_le_of_lt hk) with rfl | hlt
        · have h1 : Q.coeff (m + 1) = 1 := hQd ▸ hQm.coeff_natDegree
          have h2 : (P (m + 1)).coeff (m + 1) = 1 := by
            simpa [hO.natDegree] using (hO.monic (m + 1)).coeff_natDegree
          rw [Nat.succ_eq_add_one, h1, h2, sub_self]
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hQd ▸ hlt),
            Polynomial.coeff_eq_zero_of_natDegree_lt ((hO.natDegree _).symm ▸ hlt), sub_self]
    refine sub_eq_zero.mp ?_; rw [hO.eq_sum_proj (Q - P (m + 1)) m hdeg]
    refine Finset.sum_eq_zero fun j hj ↦ ?_; have hjm := Finset.mem_range.mp hj
    rw [show ∫ t in Set.univ, (Q - P (m + 1)).eval t * (P j).eval t * w t = 0 by
      rw [setIntegral_univ, show (fun t : ℝ ↦ (Q - P (m + 1)).eval t * (P j).eval t * w t) =
        fun t ↦ (P j).eval t * Q.eval t * w t - (P (m + 1)).eval t * (P j).eval t * w t from
        funext fun t ↦ by simp [Polynomial.eval_sub]; ring, integral_sub
        (integrableOn_univ.mp (hO.integrableOn_eval_mul_eval_mul_weight (P j) Q))
        (integrableOn_univ.mp (hO.integrable (m + 1) j)),
        show ∫ t : ℝ, (P (m + 1)).eval t * (P j).eval t * w t = 0 by
          simpa [setIntegral_univ] using hO.integral_mul_eq_zero (Nat.ne_of_gt hjm), sub_zero,
        show (fun t : ℝ ↦ (P j).eval t * Q.eval t * w t) =
          fun t ↦ ∑ r ∈ Finset.range (j + 1), (P j).coeff r * (t ^ r * Q.eval t * w t) from
          funext fun t ↦ by
            rw [(P j).eval_eq_sum_range' (by rw [hO.natDegree j]; exact Nat.lt_succ_self j),
              Finset.sum_mul, Finset.sum_mul]; exact Finset.sum_congr rfl fun r _ ↦ by ring,
        integral_finsetSum _ (fun r _ ↦ by
          simpa [Polynomial.eval_pow, Polynomial.eval_X] using
            (integrableOn_univ.mp (hO.integrableOn_eval_mul_eval_mul_weight (X ^ r) Q)).const_mul
              ((P j).coeff r))]
      exact Finset.sum_eq_zero fun r hr ↦ by rw [integral_const_mul,
        hmom r (lt_of_lt_of_le (Finset.mem_range.mp hr) (Nat.succ_le_of_lt hjm)), mul_zero]]; simp
end FIK

/-! ### Part 4: Non-Degenerate Gaussian Witness and Sharpness -/

private lemma integrable_pow_mul_exp_neg_half_sq (k : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ k * Real.exp (-(x ^ 2 / 2))) := by
  have h1 : Integrable (fun x : ℝ ↦ x ^ (k : ℝ) * Real.exp (-(1 / 2 : ℝ) * x ^ 2)) :=
    integrable_rpow_mul_exp_neg_mul_sq (b := (1 / 2 : ℝ)) (by norm_num)
      (s := (k : ℝ)) (by linarith [Nat.cast_nonneg (α := ℝ) k])
  have hnn : IntegrableOn (fun x : ℝ ↦ x ^ k * Real.exp (-(x ^ 2 / 2))) (Set.Ioi 0) :=
    h1.integrableOn.congr_fun (fun x _ ↦ by
      simp only [Real.rpow_natCast, show -(1 / 2 : ℝ) * x ^ 2 = -(x ^ 2 / 2) by ring])
      measurableSet_Ioi
  have hpos : IntegrableOn (fun x : ℝ ↦ |x| ^ k * Real.exp (-(x ^ 2 / 2))) (Set.Ioi 0) :=
    hnn.congr_fun (fun x hx ↦ by dsimp only; rw [abs_of_pos hx]) measurableSet_Ioi
  have hneg : IntegrableOn (fun x : ℝ ↦ |x| ^ k * Real.exp (-(x ^ 2 / 2))) (Set.Iic 0) := by
    have hcomp : IntegrableOn (fun x : ℝ ↦ (-x) ^ k * Real.exp (-((-x) ^ 2 / 2))) (Set.Iio 0) :=
      hnn.comp_neg.mono_set fun _ hx ↦ neg_pos.mpr hx
    have hio : IntegrableOn (fun x : ℝ ↦ |x| ^ k * Real.exp (-(x ^ 2 / 2))) (Set.Iio 0) :=
      hcomp.congr_fun (fun x hx ↦ by dsimp only; rw [abs_of_neg hx, neg_sq]) measurableSet_Iio
    exact hio.congr_set_ae Iio_ae_eq_Iic.symm
  have hfull : Integrable (fun x : ℝ ↦ |x| ^ k * Real.exp (-(x ^ 2 / 2))) := by
    rw [← integrableOn_univ, ← Set.Iic_union_Ioi]; exact hneg.union hpos
  exact hfull.mono' (by fun_prop : Continuous _).aestronglyMeasurable
    (Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (Real.exp_pos _)])

private lemma isMonicOrthogonalOn_gaussian_half_sq :
    let w : ℝ → ℝ := fun x ↦ Real.exp (-(x ^ 2 / 2))
    Polynomial.IsMonicOrthogonalOn Set.univ w (Polynomial.gramSchmidtMonicPoly Set.univ w)
      (Polynomial.gramSchmidtNormSq Set.univ w) := by
  dsimp only
  refine Polynomial.isMonicOrthogonalOn_gramSchmidt Set.univ (fun x ↦ Real.exp (-(x ^ 2 / 2)))
    (fun k ↦ (integrable_pow_mul_exp_neg_half_sq k).integrableOn) (fun Q hQ ↦ ?_)
  rw [setIntegral_univ]
  have hint : Integrable (fun x : ℝ ↦ (Q.eval x) ^ 2 * Real.exp (-(x ^ 2 / 2))) := by
    have heq : (fun x : ℝ ↦ (Q.eval x) ^ 2 * Real.exp (-(x ^ 2 / 2))) =
        fun x ↦ ∑ j ∈ Finset.range ((Q ^ 2).natDegree + 1),
          (Q ^ 2).coeff j * (x ^ j * Real.exp (-(x ^ 2 / 2))) := funext fun x ↦ by
      rw [← Polynomial.eval_pow, (Q ^ 2).eval_eq_sum_range, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [heq]
    exact integrable_finsetSum _ fun j _ ↦ (integrable_pow_mul_exp_neg_half_sq j).const_mul _
  obtain ⟨x₀, hx₀⟩ : ∃ x₀ : ℝ, Q.eval x₀ ≠ 0 := by
    by_contra h; push Not at h
    exact hQ (Polynomial.funext fun x ↦ by simpa using h x)
  have hcont : Continuous (fun x : ℝ ↦ (Q.eval x) ^ 2 * Real.exp (-(x ^ 2 / 2))) :=
    (Q.continuous.pow 2).mul (by fun_prop)
  rw [integral_pos_iff_support_of_nonneg
    (fun x ↦ mul_nonneg (sq_nonneg _) (Real.exp_pos _).le) hint]
  exact (isOpen_ne_fun hcont continuous_const).measure_pos volume
    ⟨x₀, mul_ne_zero (pow_ne_zero 2 hx₀) (Real.exp_ne_zero _)⟩

/-- Non-degenerate Gaussian witness for orthogonality, unit FIK det, jump, and CD recovery. -/
theorem fokasItsKitaevMatrix_half_sq_witness :
    let w : ℝ → ℝ := fun x ↦ Real.exp (-(x ^ 2 / 2))
    let P := Polynomial.gramSchmidtMonicPoly Set.univ w
    let h := Polynomial.gramSchmidtNormSq Set.univ w
    Polynomial.IsMonicOrthogonalOn Set.univ w P h ∧
      (∀ n, 1 ≤ n → ∀ z : ℂ, z.im ≠ 0 → (fokasItsKitaevMatrix w P h n z).det = 1) ∧
      (∀ n, 1 ≤ n → ∀ x : ℝ, Tendsto (fun ε : ℝ ↦ fokasItsKitaevMatrix w P h n ((x : ℂ) +
        (ε : ℂ) * Complex.I) - fokasItsKitaevMatrix w P h n ((x : ℂ) - (ε : ℂ) * Complex.I) *
          fokasItsKitaevJump w x) (𝓝[>] (0 : ℝ)) (𝓝 0)) ∧
      (∀ n, 1 ≤ n → ∀ x y : ℝ, x ≠ y → (Polynomial.christoffelDarbouxKernel P h n x y : ℂ) =
        (2 * (Real.pi : ℂ) * Complex.I * ((x : ℂ) - (y : ℂ)))⁻¹ *
          (fokasItsKitaevMatrix w P h n (y : ℂ) 0 0 * fokasItsKitaevMatrix w P h n (x : ℂ) 1 0 -
            fokasItsKitaevMatrix w P h n (y : ℂ) 1 0 *
              fokasItsKitaevMatrix w P h n (x : ℂ) 0 0)) := by
  dsimp only
  have hO := isMonicOrthogonalOn_gaussian_half_sq
  have hcont : Continuous (fun x : ℝ ↦ Real.exp (-(x ^ 2 / 2))) := by fun_prop
  exact ⟨hO, fun _ hn _ hz ↦ det_fokasItsKitaevMatrix hO hn hz, fun _ hn _ ↦
    tendsto_fokasItsKitaevMatrix_jump hO hn hcont.continuousAt,
    fun _ hn _ _ hxy ↦ christoffelDarbouxKernel_eq_fokasItsKitaev hO hn hxy⟩

/-- Sharpness witness: scaling row 1 of the Gaussian FIK matrix by `2` gives `det = 2 ≠ 1`. -/
theorem not_det_eq_one_misscaled_witness :
    let w : ℝ → ℝ := fun x ↦ Real.exp (-(x ^ 2 / 2))
    let P := Polynomial.gramSchmidtMonicPoly Set.univ w
    let h := Polynomial.gramSchmidtNormSq Set.univ w
    (Matrix.diagonal ![(1 : ℂ), 2] * fokasItsKitaevMatrix w P h 1 Complex.I).det = 2 ∧
      (Matrix.diagonal ![(1 : ℂ), 2] * fokasItsKitaevMatrix w P h 1 Complex.I).det ≠ 1 := by
  dsimp only
  have hO := isMonicOrthogonalOn_gaussian_half_sq
  rw [Matrix.det_mul, Matrix.det_diagonal, Fin.prod_univ_two,
    det_fokasItsKitaevMatrix hO le_rfl (by simp)]; norm_num
end RiemannHilbert
end
