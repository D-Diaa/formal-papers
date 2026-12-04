module

public import PaperLib.Probability.LogSobolev.HubbardStratonovich
public import PaperLib.Probability.LogSobolev.UnivariateTilt

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import TauCeti.MeasureTheory.Integral.Pi

/-!
# Latent Gaussian Disintegration and Log-Laplace Strong Convexity

This module develops the one-dimensional tilted partition-function calculus, uniform Gaussian
dominators, log-Laplace strong convexity, and latent Gaussian disintegration identities for
quadratic-plus-tail-tilted Gibbs measures on `EuclideanSpace ℝ (Fin d)` under standard Lean axioms:

1. **One-dimensional Gaussian-convolution tilt & partition function**
   (`MeasureTheory.Measure.gaussianConvolutionTilt1D`,
   `MeasureTheory.Measure.gaussianConvolutionPartition1D`): defines
   `x ↦ u_j x - (a_eff / 2) * x ^ 2 + (b_j + t / τSq) * x` and its integral `Z_j(t)`, together
   with uniform Gaussian tail dominators (`exists_gaussian_dominator_tilt1D`), positivity
   (`gaussianConvolutionPartition1D_pos`), differentiation under the integral sign
   (`hasDerivAt_gaussianConvolutionPartition1D`), and `C²` regularity
   (`contDiff_gaussianConvolutionPartition1D`).
2. **Log-Laplace strong convexity**
   (`MeasureTheory.Measure.strongConvexOn_quad_sub_log_gaussianConvolutionPartition1D`,
   `MeasureTheory.Measure.isStronglyConvexOn_latentGaussianPotential`,
   `MeasureTheory.Measure.integrable_exp_neg_latentGaussianPotential`): proves that under the
   univariate spectral-gap condition `(2 / c₀) * exp (8 r₀² (c₀ + C)² / (π c₀)) ≤ (1 - η) τSq`,
   `t ↦ (1 / (2 * τSq)) * t ^ 2 - log Z_j(t)` is `(η / τSq)`-strongly convex, and hence the
   joint latent potential `V_lat` on `Fin d → ℝ` is `(η / τSq)`-strongly convex with integrable
   Boltzmann weight `exp (-V_lat)`.
3. **Latent Gaussian disintegration**
   (`MeasureTheory.Measure.lintegral_tilted_quadForm_add_tailTilt_eq`,
   `MeasureTheory.Measure.integral_tilted_quadForm_add_tailTilt_eq`): disintegrates the joint
   quadratic-plus-tail-tilted measure on `EuclideanSpace ℝ (Fin d)` into a mixture of product
   one-dimensional tilts against the latent Gibbs measure on `Fin d → ℝ`.

## Main declarations

* `MeasureTheory.Measure.gaussianConvolutionTilt1D` (`_def`, `_apply`),
  `MeasureTheory.Measure.gaussianConvolutionPartition1D` (`_def`, `_apply`).
* `MeasureTheory.Measure.exists_gaussian_dominator_tilt1D`,
  `MeasureTheory.Measure.gaussianConvolutionPartition1D_pos`,
  `MeasureTheory.Measure.hasDerivAt_gaussianConvolutionPartition1D`,
  `MeasureTheory.Measure.contDiff_gaussianConvolutionPartition1D`.
* `MeasureTheory.Measure.strongConvexOn_quad_sub_log_gaussianConvolutionPartition1D`,
  `MeasureTheory.Measure.isStronglyConvexOn_latentGaussianPotential`,
  `MeasureTheory.Measure.integrable_exp_neg_latentGaussianPotential`.
* `MeasureTheory.Measure.lintegral_tilted_quadForm_add_tailTilt_eq`,
  `MeasureTheory.Measure.integral_tilted_quadForm_add_tailTilt_eq`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ContDiff ENNReal InnerProductSpace Matrix MatrixOrder NNReal Topology

namespace MeasureTheory.Measure

section LatentDisintegration

/-- One-dimensional quadratically and linearly tilted log-density arising in the Gaussian
convolution decomposition: `x ↦ u_j x - (a_eff / 2) * x ^ 2 + (b_j + t / τSq) * x`. -/
def gaussianConvolutionTilt1D (u_j : ℝ → ℝ) (a_eff b_j τSq t x : ℝ) : ℝ :=
  u_j x - (a_eff / 2) * x ^ 2 + (b_j + t / τSq) * x

/-- Unapplied definitional equation for `MeasureTheory.Measure.gaussianConvolutionTilt1D`. -/
theorem gaussianConvolutionTilt1D_def (u_j : ℝ → ℝ) (a_eff b_j τSq t : ℝ) :
    gaussianConvolutionTilt1D u_j a_eff b_j τSq t =
      fun x ↦ u_j x - (a_eff / 2) * x ^ 2 + (b_j + t / τSq) * x := by
  ext x
  rw [gaussianConvolutionTilt1D]

/-- Applied definitional equation for `MeasureTheory.Measure.gaussianConvolutionTilt1D`. -/
@[simp, grind =]
theorem gaussianConvolutionTilt1D_apply (u_j : ℝ → ℝ) (a_eff b_j τSq t x : ℝ) :
    gaussianConvolutionTilt1D u_j a_eff b_j τSq t x =
      u_j x - (a_eff / 2) * x ^ 2 + (b_j + t / τSq) * x := by
  rw [gaussianConvolutionTilt1D]

/-- One-dimensional partition function
`Z_j(t) = ∫ exp (gaussianConvolutionTilt1D u_j a_eff b_j τSq t x) dx` for the latent variable `t`
in the Gaussian convolution decomposition. -/
def gaussianConvolutionPartition1D (u_j : ℝ → ℝ) (a_eff b_j τSq t : ℝ) : ℝ :=
  ∫ x : ℝ, Real.exp (gaussianConvolutionTilt1D u_j a_eff b_j τSq t x)

/-- Unapplied definitional equation for `MeasureTheory.Measure.gaussianConvolutionPartition1D`. -/
theorem gaussianConvolutionPartition1D_def (u_j : ℝ → ℝ) (a_eff b_j τSq : ℝ) :
    gaussianConvolutionPartition1D u_j a_eff b_j τSq =
      fun t ↦ ∫ x : ℝ, Real.exp (gaussianConvolutionTilt1D u_j a_eff b_j τSq t x) := by
  ext t
  rw [gaussianConvolutionPartition1D]

/-- Applied definitional equation for `MeasureTheory.Measure.gaussianConvolutionPartition1D`. -/
@[simp]
theorem gaussianConvolutionPartition1D_apply (u_j : ℝ → ℝ) (a_eff b_j τSq t : ℝ) :
    gaussianConvolutionPartition1D u_j a_eff b_j τSq t =
      ∫ x : ℝ, Real.exp (gaussianConvolutionTilt1D u_j a_eff b_j τSq t x) := by
  rw [gaussianConvolutionPartition1D]

private lemma continuous_sum_univ {α : Type*} [TopologicalSpace α] {d : ℕ}
    (f : Fin d → α → ℝ) (hf : ∀ j, Continuous (f j)) :
    Continuous (fun x ↦ ∑ j : Fin d, f j x) := by
  induction d with
  | zero => simp [continuous_const]
  | succ n ih =>
    simp_rw [Fin.sum_univ_succ]
    exact (hf 0).add (ih (fun j ↦ f j.succ) (fun j ↦ hf j.succ))

/-- Uniform Gaussian tail dominator for `exp (gaussianConvolutionTilt1D u_j a_eff b_j τSq t x)` and
its first two polynomial moments over `|t| ≤ M_t`. -/
theorem exists_gaussian_dominator_tilt1D {u_j : ℝ → ℝ} (hu : ContDiff ℝ 2 u_j)
    {c₀ r₀ C a_eff τSq : ℝ} (hc₀ : 0 < c₀) (hr₀ : 0 ≤ r₀) (hC : 0 ≤ C) (ha : 0 ≤ a_eff)
    (b_j : ℝ) (hτ : 0 < τSq) (hbound : ∀ x : ℝ, |iteratedDeriv 2 u_j x| ≤ C)
    (htail : ∀ x : ℝ, r₀ ≤ |x| → c₀ ≤ -iteratedDeriv 2 u_j x)
    {M_t : ℝ} (_hMt : 0 ≤ M_t) :
    ∃ K : ℝ, 0 < K ∧ ∀ (t x : ℝ), |t| ≤ M_t →
      Real.exp (gaussianConvolutionTilt1D u_j a_eff b_j τSq t x) ≤
        K * Real.exp (-(c₀ / 4) * x ^ 2) ∧
      |x| * Real.exp (gaussianConvolutionTilt1D u_j a_eff b_j τSq t x) ≤
        K * Real.exp (-(c₀ / 4) * x ^ 2) ∧
      x ^ 2 * Real.exp (gaussianConvolutionTilt1D u_j a_eff b_j τSq t x) ≤
        K * Real.exp (-(c₀ / 4) * x ^ 2) := by
  obtain ⟨V₁, V₂, hV₁_sc, hV₂_lip, heq⟩ :=
    exists_strongConvexOn_add_lipschitz_quadratic_tilt hu hc₀ hr₀ hC a_eff b_j hbound htail
  obtain ⟨A₁, B₁, hquad⟩ := exists_quadratic_le_of_strongConvexOn hV₁_sc
  let M₁ : ℝ := max A₁ 0 + r₀ * (c₀ + C) + M_t / τSq
  let M₀ : ℝ := B₁ + |V₂ 0|
  let K : ℝ := 2 * Real.exp ((M₁ + 1) ^ 2 / c₀ + M₀)
  refine ⟨K, by positivity, fun t x ht ↦ ?_⟩
  have hV₁_lb : (c₀ / 2) * x ^ 2 - A₁ * |x| - B₁ ≤ V₁ x := by
    have h1 := hquad x
    rw [Real.norm_eq_abs, sq_abs] at h1
    have hca : (c₀ / 2) * x ^ 2 ≤ ((c₀ + a_eff) / 2) * x ^ 2 := by nlinarith [sq_nonneg x]
    linarith
  have hV₂_ub : -V₂ x ≤ |V₂ 0| + (r₀ * (c₀ + C)) * |x| := by
    have hdist : |V₂ x - V₂ 0| ≤ (r₀ * (c₀ + C)) * |x| := by
      have h0 := LipschitzWith.dist_le_mul hV₂_lip x 0
      rw [Real.dist_eq, Real.dist_eq, sub_zero] at h0
      exact h0
    have habs : -V₂ x + V₂ 0 ≤ |V₂ x - V₂ 0| := by
      simpa only [neg_add_eq_sub, neg_sub] using neg_le_abs (V₂ x - V₂ 0)
    linarith [neg_le_abs (V₂ 0)]
  have htx : (t / τSq) * x ≤ (M_t / τSq) * |x| := by
    calc (t / τSq) * x ≤ |(t / τSq) * x| := le_abs_self _
      _ = |t| / τSq * |x| := by rw [abs_mul, abs_div, abs_of_pos hτ]
      _ ≤ (M_t / τSq) * |x| := by gcongr
  have hpot_ub :
      gaussianConvolutionTilt1D u_j a_eff b_j τSq t x ≤ -(c₀ / 2) * x ^ 2 + M₁ * |x| + M₀ := by
    have hpot_eq :
        gaussianConvolutionTilt1D u_j a_eff b_j τSq t x = -(V₁ x + V₂ x) + (t / τSq) * x := by
      rw [gaussianConvolutionTilt1D_apply]
      linarith [heq x]
    have hA₁ : A₁ * |x| ≤ max A₁ 0 * |x| :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg x)
    dsimp only [M₁, M₀]
    linarith
  have hexp_ub :
      Real.exp (gaussianConvolutionTilt1D u_j a_eff b_j τSq t x) ≤
        Real.exp (-(c₀ / 2) * x ^ 2 + M₁ * |x| + M₀) :=
    Real.exp_le_exp.mpr hpot_ub
  have hsq_comp (u : ℝ) :
      -(c₀ / 2) * x ^ 2 + u * |x| + M₀ ≤ -(c₀ / 4) * x ^ 2 + (u ^ 2 / c₀ + M₀) := by
    have h0 : 0 ≤ (Real.sqrt (c₀ / 4) * |x| - u / (2 * Real.sqrt (c₀ / 4))) ^ 2 := sq_nonneg _
    have hrt_sq : Real.sqrt (c₀ / 4) ^ 2 = c₀ / 4 := Real.sq_sqrt (by positivity)
    have hexp_sq :
        (Real.sqrt (c₀ / 4) * |x| - u / (2 * Real.sqrt (c₀ / 4))) ^ 2 =
          (c₀ / 4) * x ^ 2 - u * |x| + u ^ 2 / c₀ := by
      rw [sub_sq, mul_pow, div_pow, mul_pow, hrt_sq, sq_abs]
      have hrt_ne : Real.sqrt (c₀ / 4) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      field_simp [hrt_ne, hc₀.ne']
      ring
    linarith
  have h1_le : (1 : ℝ) ≤ 2 * Real.exp |x| := by
    linarith [Real.one_le_exp (abs_nonneg x)]
  have hx_le : |x| ≤ 2 * Real.exp |x| := by
    linarith [Real.add_one_le_exp |x|, Real.one_le_exp (abs_nonneg x)]
  have hx2_le : x ^ 2 ≤ 2 * Real.exp |x| := by
    have hsum := Real.sum_le_exp_of_nonneg (abs_nonneg x) 3
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero,
      Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
      Nat.factorial_two, Nat.cast_ofNat] at hsum
    rw [← sq_abs]
    linarith [abs_nonneg x]
  have hmain_bound {w : ℝ} (_hw0 : 0 ≤ w) (hw : w ≤ 2 * Real.exp |x|) :
      w * Real.exp (gaussianConvolutionTilt1D u_j a_eff b_j τSq t x) ≤
        K * Real.exp (-(c₀ / 4) * x ^ 2) := by
    calc w * Real.exp (gaussianConvolutionTilt1D u_j a_eff b_j τSq t x)
        ≤ (2 * Real.exp |x|) * Real.exp (-(c₀ / 2) * x ^ 2 + M₁ * |x| + M₀) :=
          mul_le_mul hw hexp_ub (Real.exp_pos _).le (by positivity)
      _ = 2 * Real.exp (-(c₀ / 2) * x ^ 2 + (M₁ + 1) * |x| + M₀) := by
          rw [mul_assoc, ← Real.exp_add]
          congr 2
          ring
      _ ≤ 2 * Real.exp (-(c₀ / 4) * x ^ 2 + ((M₁ + 1) ^ 2 / c₀ + M₀)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hsq_comp (M₁ + 1))) zero_le_two
      _ = K * Real.exp (-(c₀ / 4) * x ^ 2) := by
          rw [Real.exp_add]
          dsimp only [K]
          ring
  exact ⟨by simpa only [one_mul] using hmain_bound zero_le_one h1_le,
    hmain_bound (abs_nonneg x) hx_le, hmain_bound (sq_nonneg x) hx2_le⟩

/-- Positivity of the 1D partition function `gaussianConvolutionPartition1D`. -/
theorem gaussianConvolutionPartition1D_pos {u_j : ℝ → ℝ} (hu : ContDiff ℝ 2 u_j)
    {c₀ r₀ C a_eff τSq : ℝ} (hc₀ : 0 < c₀) (hr₀ : 0 ≤ r₀) (hC : 0 ≤ C) (ha : 0 ≤ a_eff)
    (b_j : ℝ) (_hτ : 0 < τSq) (hbound : ∀ x : ℝ, |iteratedDeriv 2 u_j x| ≤ C)
    (htail : ∀ x : ℝ, r₀ ≤ |x| → c₀ ≤ -iteratedDeriv 2 u_j x) (t : ℝ) :
    0 < gaussianConvolutionPartition1D u_j a_eff b_j τSq t := by
  rw [gaussianConvolutionPartition1D_apply]
  refine integral_exp_pos ?_
  simpa only [gaussianConvolutionTilt1D_apply] using
    integrable_exp_quadraticTilt_of_deriv2_tail hu hc₀ hr₀ hC ha (b_j + t / τSq) hbound htail

/-- First derivative of `t ↦ gaussianConvolutionPartition1D u_j a_eff b_j τSq t` obtained by
differentiating under the integral sign against the uniform Gaussian dominator. -/
theorem hasDerivAt_gaussianConvolutionPartition1D {u_j : ℝ → ℝ} (hu : ContDiff ℝ 2 u_j)
    {c₀ r₀ C a_eff τSq : ℝ} (hc₀ : 0 < c₀) (hr₀ : 0 ≤ r₀) (hC : 0 ≤ C) (ha : 0 ≤ a_eff)
    (b_j : ℝ) (hτ : 0 < τSq) (hbound : ∀ x : ℝ, |iteratedDeriv 2 u_j x| ≤ C)
    (htail : ∀ x : ℝ, r₀ ≤ |x| → c₀ ≤ -iteratedDeriv 2 u_j x) (t₀ : ℝ) :
    HasDerivAt (gaussianConvolutionPartition1D u_j a_eff b_j τSq)
      (∫ x : ℝ, (x / τSq) * Real.exp (gaussianConvolutionTilt1D u_j a_eff b_j τSq t₀ x)) t₀ := by
  rw [gaussianConvolutionPartition1D_def]
  obtain ⟨K, _, hdom⟩ := exists_gaussian_dominator_tilt1D hu hc₀ hr₀ hC ha b_j hτ hbound htail
    (M_t := |t₀| + 1) (by positivity)
  have hgauss : Integrable (fun x : ℝ ↦ (K / τSq) * Real.exp (-(c₀ / 4) * x ^ 2)) volume :=
    (integrable_exp_neg_mul_sq (by positivity)).const_mul _
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := fun t x ↦ Real.exp (gaussianConvolutionTilt1D u_j a_eff b_j τSq t x))
    (F' := fun t x ↦ (x / τSq) * Real.exp (gaussianConvolutionTilt1D u_j a_eff b_j τSq t x))
    (x₀ := t₀) (bound := fun x ↦ (K / τSq) * Real.exp (-(c₀ / 4) * x ^ 2))
    (s := Metric.ball t₀ 1) (Metric.ball_mem_nhds t₀ zero_lt_one)
    (.of_forall fun t ↦ (Real.continuous_exp.comp
      ((hu.continuous.sub (by fun_prop)).add (by fun_prop))).aestronglyMeasurable)
    (by simpa only [gaussianConvolutionTilt1D_apply] using
      (integrable_exp_quadraticTilt_of_deriv2_tail
        hu hc₀ hr₀ hC ha (b_j + t₀ / τSq) hbound htail))
    ((continuous_id.div_const τSq).mul (Real.continuous_exp.comp
      ((hu.continuous.sub (by fun_prop)).add (by fun_prop))) |>.aestronglyMeasurable)
    (.of_forall fun x t ht ↦ ?_) hgauss (.of_forall fun x t _ ↦ ?_)).2
  · have ht_abs : |t| ≤ |t₀| + 1 := by
      rw [Metric.mem_ball, Real.dist_eq] at ht
      linarith [abs_sub_abs_le_abs_sub t t₀]
    rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos hτ, abs_of_pos (Real.exp_pos _),
      div_mul_eq_mul_div, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (hdom t x ht_abs).2.1 hτ.le
  · have hlin :
        HasDerivAt (fun s : ℝ ↦ gaussianConvolutionTilt1D u_j a_eff b_j τSq s x) (x / τSq) t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ (b_j + s / τSq) * x) (x / τSq) t := by
        simpa [div_eq_mul_inv, mul_comm, mul_assoc] using
          (((hasDerivAt_id t).div_const τSq).const_add b_j).mul_const x
      simpa only [gaussianConvolutionTilt1D_apply] using
        h1.const_add (u_j x - (a_eff / 2) * x ^ 2)
    simpa only [mul_comm] using hlin.exp

private lemma hasDerivAt_gaussianConvolutionPartition1D_deriv {u_j : ℝ → ℝ} (hu : ContDiff ℝ 2 u_j)
    {c₀ r₀ C a_eff τSq : ℝ} (hc₀ : 0 < c₀) (hr₀ : 0 ≤ r₀) (hC : 0 ≤ C) (ha : 0 ≤ a_eff)
    (b_j : ℝ) (hτ : 0 < τSq) (hbound : ∀ x : ℝ, |iteratedDeriv 2 u_j x| ≤ C)
    (htail : ∀ x : ℝ, r₀ ≤ |x| → c₀ ≤ -iteratedDeriv 2 u_j x) (t₀ : ℝ) :
    HasDerivAt
      (fun t ↦ ∫ x : ℝ, (x / τSq) * Real.exp (gaussianConvolutionTilt1D u_j a_eff b_j τSq t x))
      (∫ x : ℝ,
        (x / τSq) ^ 2 * Real.exp (gaussianConvolutionTilt1D u_j a_eff b_j τSq t₀ x)) t₀ := by
  obtain ⟨K, _, hdom⟩ := exists_gaussian_dominator_tilt1D hu hc₀ hr₀ hC ha b_j hτ hbound htail
    (M_t := |t₀| + 1) (by positivity)
  have hgauss1 : Integrable (fun x : ℝ ↦ (K / τSq) * Real.exp (-(c₀ / 4) * x ^ 2)) volume :=
    (integrable_exp_neg_mul_sq (by positivity)).const_mul _
  have hgauss2 : Integrable (fun x : ℝ ↦ (K / τSq ^ 2) * Real.exp (-(c₀ / 4) * x ^ 2)) volume :=
    (integrable_exp_neg_mul_sq (by positivity)).const_mul _
  have hint0 :
      Integrable (fun x : ℝ ↦
        (x / τSq) * Real.exp (gaussianConvolutionTilt1D u_j a_eff b_j τSq t₀ x)) volume := by
    refine hgauss1.mono' ((continuous_id.div_const τSq).mul (Real.continuous_exp.comp
      ((hu.continuous.sub (by fun_prop)).add (by fun_prop))) |>.aestronglyMeasurable)
      (.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos hτ, abs_of_pos (Real.exp_pos _),
      div_mul_eq_mul_div, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (hdom t₀ x (by linarith [abs_nonneg t₀])).2.1 hτ.le
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := fun t x ↦ (x / τSq) * Real.exp (gaussianConvolutionTilt1D u_j a_eff b_j τSq t x))
    (F' := fun t x ↦ (x / τSq) ^ 2 * Real.exp (gaussianConvolutionTilt1D u_j a_eff b_j τSq t x))
    (x₀ := t₀) (bound := fun x ↦ (K / τSq ^ 2) * Real.exp (-(c₀ / 4) * x ^ 2))
    (s := Metric.ball t₀ 1) (Metric.ball_mem_nhds t₀ zero_lt_one)
    (.of_forall fun t ↦ ((continuous_id.div_const τSq).mul (Real.continuous_exp.comp
      ((hu.continuous.sub (by fun_prop)).add (by fun_prop)))).aestronglyMeasurable)
    hint0
    (((continuous_id.div_const τSq).pow 2).mul (Real.continuous_exp.comp
      ((hu.continuous.sub (by fun_prop)).add (by fun_prop))) |>.aestronglyMeasurable)
    (.of_forall fun x t ht ↦ ?_) hgauss2 (.of_forall fun x t _ ↦ ?_)).2
  · have ht_abs : |t| ≤ |t₀| + 1 := by
      rw [Metric.mem_ball, Real.dist_eq] at ht
      linarith [abs_sub_abs_le_abs_sub t t₀]
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), div_pow,
      abs_of_nonneg (by positivity : 0 ≤ x ^ 2 / τSq ^ 2), div_mul_eq_mul_div,
      div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (hdom t x ht_abs).2.2 (sq_nonneg τSq)
  · have hlin :
        HasDerivAt (fun s : ℝ ↦ gaussianConvolutionTilt1D u_j a_eff b_j τSq s x) (x / τSq) t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ (b_j + s / τSq) * x) (x / τSq) t := by
        simpa [div_eq_mul_inv, mul_comm, mul_assoc] using
          (((hasDerivAt_id t).div_const τSq).const_add b_j).mul_const x
      simpa only [gaussianConvolutionTilt1D_apply] using
        h1.const_add (u_j x - (a_eff / 2) * x ^ 2)
    exact (hlin.exp.const_mul (x / τSq)).congr_deriv (by ring)

/-- `C²` regularity of the 1D partition function `gaussianConvolutionPartition1D`. -/
theorem contDiff_gaussianConvolutionPartition1D {u_j : ℝ → ℝ} (hu : ContDiff ℝ 2 u_j)
    {c₀ r₀ C a_eff τSq : ℝ} (hc₀ : 0 < c₀) (hr₀ : 0 ≤ r₀) (hC : 0 ≤ C) (ha : 0 ≤ a_eff)
    (b_j : ℝ) (hτ : 0 < τSq) (hbound : ∀ x : ℝ, |iteratedDeriv 2 u_j x| ≤ C)
    (htail : ∀ x : ℝ, r₀ ≤ |x| → c₀ ≤ -iteratedDeriv 2 u_j x) :
    ContDiff ℝ 2 (gaussianConvolutionPartition1D u_j a_eff b_j τSq) := by
  let Z' : ℝ → ℝ := fun t ↦
    ∫ x : ℝ, (x / τSq) * Real.exp (gaussianConvolutionTilt1D u_j a_eff b_j τSq t x)
  let Z'' : ℝ → ℝ := fun t ↦
    ∫ x : ℝ, (x / τSq) ^ 2 * Real.exp (gaussianConvolutionTilt1D u_j a_eff b_j τSq t x)
  have hZ''_cont : Continuous Z'' := by
    rw [continuous_iff_continuousAt]
    intro t₀
    obtain ⟨K, _, hdom⟩ := exists_gaussian_dominator_tilt1D hu hc₀ hr₀ hC ha b_j hτ hbound htail
      (M_t := |t₀| + 1) (by positivity)
    have hgauss : Integrable (fun x : ℝ ↦ (K / τSq ^ 2) * Real.exp (-(c₀ / 4) * x ^ 2)) volume :=
      (integrable_exp_neg_mul_sq (by positivity)).const_mul _
    have hcontOn : ContinuousOn Z'' (Metric.ball t₀ 1) := by
      refine continuousOn_of_dominated
        (fun t _ ↦ (((continuous_id.div_const τSq).pow 2).mul (Real.continuous_exp.comp
          ((hu.continuous.sub (by fun_prop)).add (by fun_prop)))).aestronglyMeasurable)
        (fun t ht ↦ .of_forall fun x ↦ ?_) hgauss (.of_forall fun x ↦ ?_)
      · have ht_abs : |t| ≤ |t₀| + 1 := by
          rw [Metric.mem_ball, Real.dist_eq] at ht
          linarith [abs_sub_abs_le_abs_sub t t₀]
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), div_pow,
          abs_of_nonneg (by positivity : 0 ≤ x ^ 2 / τSq ^ 2), div_mul_eq_mul_div,
          div_mul_eq_mul_div]
        exact div_le_div_of_nonneg_right (hdom t x ht_abs).2.2 (sq_nonneg τSq)
      · simp only [gaussianConvolutionTilt1D_apply]
        exact Continuous.continuousOn (by fun_prop)
    exact ContinuousOn.continuousAt hcontOn (Metric.ball_mem_nhds t₀ zero_lt_one)
  have hZ'_c1 : ContDiff ℝ 1 Z' := by
    rw [contDiff_one_iff_deriv]
    refine ⟨fun t ↦
      (hasDerivAt_gaussianConvolutionPartition1D_deriv
        hu hc₀ hr₀ hC ha b_j hτ hbound htail t).differentiableAt, ?_⟩
    have hdrv : deriv Z' = Z'' := funext fun t ↦
      (hasDerivAt_gaussianConvolutionPartition1D_deriv hu hc₀ hr₀ hC ha b_j hτ hbound htail t).deriv
    rwa [hdrv]
  rw [show (2 : ℕ∞ω) = (1 : ℕ∞ω) + 1 from rfl, contDiff_succ_iff_deriv]
  refine ⟨fun t ↦
    (hasDerivAt_gaussianConvolutionPartition1D
      hu hc₀ hr₀ hC ha b_j hτ hbound htail t).differentiableAt,
    fun h ↦ by simp at h, ?_⟩
  have hdrv : deriv (gaussianConvolutionPartition1D u_j a_eff b_j τSq) = Z' :=
    funext fun t ↦
      (hasDerivAt_gaussianConvolutionPartition1D hu hc₀ hr₀ hC ha b_j hτ hbound htail t).deriv
  rwa [hdrv]

/-- Strong convexity of `t ↦ (1 / (2 * τSq)) * t ^ 2 - log (Z_j(t))` with modulus `η / τSq`
under the spectral gap condition `(2 / c₀) * exp (...) ≤ (1 - η) * τSq`. -/
theorem strongConvexOn_quad_sub_log_gaussianConvolutionPartition1D {u_j : ℝ → ℝ}
    (hu : ContDiff ℝ 2 u_j) {c₀ r₀ C a_eff τSq η : ℝ} (hc₀ : 0 < c₀) (hr₀ : 0 ≤ r₀)
    (hC : 0 ≤ C) (ha : 0 ≤ a_eff) (b_j : ℝ) (hτ : 0 < τSq)
    (hbound : ∀ x : ℝ, |iteratedDeriv 2 u_j x| ≤ C)
    (htail : ∀ x : ℝ, r₀ ≤ |x| → c₀ ≤ -iteratedDeriv 2 u_j x)
    (hspec : (2 / c₀) * Real.exp (8 * r₀ ^ 2 * (c₀ + C) ^ 2 / (Real.pi * c₀)) ≤
      (1 - η) * τSq) :
    StrongConvexOn Set.univ (η / τSq)
      (fun t : ℝ ↦ (1 / (2 * τSq)) * t ^ 2 -
        Real.log (gaussianConvolutionPartition1D u_j a_eff b_j τSq t)) := by
  let Z := gaussianConvolutionPartition1D u_j a_eff b_j τSq
  let Z' : ℝ → ℝ := fun t ↦
    ∫ x : ℝ, (x / τSq) * Real.exp (gaussianConvolutionTilt1D u_j a_eff b_j τSq t x)
  let Z'' : ℝ → ℝ := fun t ↦
    ∫ x : ℝ, (x / τSq) ^ 2 * Real.exp (gaussianConvolutionTilt1D u_j a_eff b_j τSq t x)
  have hZ_pos (t : ℝ) : 0 < Z t :=
    gaussianConvolutionPartition1D_pos hu hc₀ hr₀ hC ha b_j hτ hbound htail t
  have hZ_c2 : ContDiff ℝ 2 Z :=
    contDiff_gaussianConvolutionPartition1D hu hc₀ hr₀ hC ha b_j hτ hbound htail
  let g : ℝ → ℝ := fun t ↦ (1 / (2 * τSq)) * t ^ 2 - Real.log (Z t)
  have hg_c2 : ContDiff ℝ 2 g :=
    (contDiff_const.mul (contDiff_id.pow 2)).sub (hZ_c2.log fun t ↦ (hZ_pos t).ne')
  have hg_hd (t : ℝ) : HasDerivAt g (t / τSq - Z' t / Z t) t := by
    have h1 : HasDerivAt (fun s : ℝ ↦ (1 / (2 * τSq)) * s ^ 2) (t / τSq) t :=
      (((hasDerivAt_id t).pow 2).const_mul (1 / (2 * τSq))).congr_deriv (by simp; ring)
    have h2 : HasDerivAt (fun s : ℝ ↦ Real.log (Z s)) (Z' t / Z t) t :=
      (hasDerivAt_gaussianConvolutionPartition1D hu hc₀ hr₀ hC ha b_j hτ hbound htail t).log
        (hZ_pos t).ne'
    exact h1.sub h2
  have hg_drv_eq : deriv g = fun t ↦ t / τSq - Z' t / Z t := funext fun t ↦ (hg_hd t).deriv
  have hg_hd2 (t : ℝ) :
      HasDerivAt (deriv g) (τSq⁻¹ - (Z'' t * Z t - Z' t * Z' t) / Z t ^ 2) t := by
    rw [hg_drv_eq]
    have h1 : HasDerivAt (fun s : ℝ ↦ s / τSq) τSq⁻¹ t := by
      simpa [div_eq_mul_inv] using (hasDerivAt_id t).div_const τSq
    have h2 : HasDerivAt (fun s : ℝ ↦ Z' s / Z s) ((Z'' t * Z t - Z' t * Z' t) / Z t ^ 2) t :=
      (hasDerivAt_gaussianConvolutionPartition1D_deriv
        hu hc₀ hr₀ hC ha b_j hτ hbound htail t).div
        (hasDerivAt_gaussianConvolutionPartition1D hu hc₀ hr₀ hC ha b_j hτ hbound htail t)
        (hZ_pos t).ne'
    exact h1.sub h2
  refine strongConvexOn_univ_of_deriv2_ge hg_c2 fun t ↦ ?_
  rw [(hg_hd2 t).deriv]
  let q1D : Measure ℝ := (volume : Measure ℝ).tilted (gaussianConvolutionTilt1D u_j a_eff b_j τSq t)
  have hq1D_prob : IsProbabilityMeasure q1D := by
    dsimp only [q1D]
    rw [gaussianConvolutionTilt1D_def]
    exact isProbabilityMeasure_tilted_quadraticTilt_of_deriv2_tail
      hu hc₀ hr₀ hC ha (b_j + t / τSq) hbound htail
  have hexp_int :
      Integrable (fun x : ℝ ↦ Real.exp (gaussianConvolutionTilt1D u_j a_eff b_j τSq t x)) volume :=
    by simpa only [gaussianConvolutionTilt1D_apply] using
      (integrable_exp_quadraticTilt_of_deriv2_tail
        hu hc₀ hr₀ hC ha (b_j + t / τSq) hbound htail)
  have hZ'_eq : Z' t / Z t = (1 / τSq) * ∫ x : ℝ, x ∂q1D := by
    rw [integral_tilted]
    dsimp only [Z, Z']
    rw [gaussianConvolutionPartition1D_apply]
    simp only [smul_eq_mul]
    rw [← integral_const_mul, ← integral_div]
    exact integral_congr_ae (.of_forall fun x ↦ by ring)
  have hZ''_eq : Z'' t / Z t = (1 / τSq ^ 2) * ∫ x : ℝ, x ^ 2 ∂q1D := by
    rw [integral_tilted]
    dsimp only [Z, Z'']
    rw [gaussianConvolutionPartition1D_apply]
    simp only [smul_eq_mul]
    rw [← integral_const_mul, ← integral_div]
    exact integral_congr_ae (.of_forall fun x ↦ by ring)
  have hid_memLp : MemLp (id : ℝ → ℝ) 2 q1D := by
    refine (memLp_two_iff_integrable_sq aestronglyMeasurable_id).mpr ?_
    rw [integrable_tilted_iff hexp_int]
    obtain ⟨K, _, hdom⟩ := exists_gaussian_dominator_tilt1D hu hc₀ hr₀ hC ha b_j hτ hbound
      htail (M_t := |t|) (abs_nonneg t)
    refine ((integrable_exp_neg_mul_sq (b := c₀ / 4) (by positivity)).const_mul K).mono'
      ((Real.continuous_exp.comp ((hu.continuous.sub (by fun_prop)).add (by fun_prop))).smul
        (by fun_prop) |>.aestronglyMeasurable) (.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, smul_eq_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_sq, mul_comm]
    exact (hdom t x le_rfl).2.2
  have hvar_eq :
      (Z'' t * Z t - Z' t * Z' t) / Z t ^ 2 = (1 / τSq ^ 2) * variance (id : ℝ → ℝ) q1D := by
    have hsplit : (Z'' t * Z t - Z' t * Z' t) / Z t ^ 2 = Z'' t / Z t - (Z' t / Z t) ^ 2 := by
      field_simp [(hZ_pos t).ne']
    rw [hsplit, hZ''_eq, hZ'_eq, variance_eq_sub hid_memLp]
    simp only [Pi.pow_apply, id_eq]
    ring
  have hlsi : q1D.LogSobolevInequality
      ((2 / c₀) * Real.exp (8 * r₀ ^ 2 * (c₀ + C) ^ 2 / (Real.pi * c₀))) := by
    dsimp only [q1D]
    rw [gaussianConvolutionTilt1D_def]
    exact logSobolevInequality_of_logDensity_quadraticTilt
      hu hc₀ hr₀ hC ha (b_j + t / τSq) hbound htail
  have hvar_le :
      variance (id : ℝ → ℝ) q1D ≤
        (2 / c₀) * Real.exp (8 * r₀ ^ 2 * (c₀ + C) ^ 2 / (Real.pi * c₀)) := by
    have hp := hlsi.toPoincareInequality.apply (id : ℝ → ℝ) contDiff_id hid_memLp
      (by simpa using memLp_const (1 : ℝ))
    have h1 : (∫ x : ℝ, ‖fderiv ℝ (id : ℝ → ℝ) x‖ ^ 2 ∂q1D) = 1 := by simp
    rwa [h1, mul_one] at hp
  have hvar_le2 : variance (id : ℝ → ℝ) q1D ≤ (1 - η) * τSq := hvar_le.trans hspec
  rw [hvar_eq]
  have hdiv_le : (1 / τSq ^ 2) * variance (id : ℝ → ℝ) q1D ≤ τSq⁻¹ - η / τSq := by
    calc (1 / τSq ^ 2) * variance (id : ℝ → ℝ) q1D
        ≤ (1 / τSq ^ 2) * ((1 - η) * τSq) := mul_le_mul_of_nonneg_left hvar_le2 (by positivity)
      _ = τSq⁻¹ - η / τSq := by field_simp [hτ.ne']
  linarith

private lemma isStronglyConvexOn_quadForm_posSemidef_helper {d : ℕ}
    {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.PosSemidef) :
    IsStronglyConvexOn Set.univ (fun φ : Fin d → ℝ ↦ (1 / 2) * (φ ⬝ᵥ M *ᵥ φ)) 0 := by
  rw [isStronglyConvexOn_def]
  intro x _ y _ θ hθ
  have hsym : x ⬝ᵥ M *ᵥ y = y ⬝ᵥ M *ᵥ x := by
    calc x ⬝ᵥ M *ᵥ y = (x ᵥ* M) ⬝ᵥ y := Matrix.dotProduct_mulVec x M y
      _ = (Mᵀ *ᵥ x) ⬝ᵥ y := by rw [← Matrix.mulVec_transpose]
      _ = (M *ᵥ x) ⬝ᵥ y := by
            have hT : Mᵀ = M := by
              simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hM.isHermitian.eq
            rw [hT]
      _ = y ⬝ᵥ M *ᵥ x := dotProduct_comm _ _
  have hbilin :
      ((1 - θ) • x + θ • y) ⬝ᵥ M *ᵥ ((1 - θ) • x + θ • y) =
        (1 - θ) ^ 2 * (x ⬝ᵥ M *ᵥ x) + 2 * θ * (1 - θ) * (x ⬝ᵥ M *ᵥ y) +
          θ ^ 2 * (y ⬝ᵥ M *ᵥ y) := by
    simp only [Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, add_dotProduct,
      dotProduct_smul, smul_dotProduct, smul_eq_mul, hsym]
    ring
  have hdiff_qf :
      (x - y) ⬝ᵥ M *ᵥ (x - y) = x ⬝ᵥ M *ᵥ x - 2 * (x ⬝ᵥ M *ᵥ y) + y ⬝ᵥ M *ᵥ y := by
    simp only [Matrix.mulVec_sub, dotProduct_sub, sub_dotProduct, hsym]
    ring
  have hpsd : 0 ≤ (x - y) ⬝ᵥ M *ᵥ (x - y) := by
    have h := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hM).2 (x - y)
    simpa only [star_trivial] using h
  have hid :
      (1 - θ) * ((1 / 2) * (x ⬝ᵥ M *ᵥ x)) + θ * ((1 / 2) * (y ⬝ᵥ M *ᵥ y)) -
        (1 / 2) * (((1 - θ) • x + θ • y) ⬝ᵥ M *ᵥ ((1 - θ) • x + θ • y)) =
        (1 / 2) * θ * (1 - θ) * ((x - y) ⬝ᵥ M *ᵥ (x - y)) := by
    rw [hbilin, hdiff_qf]
    ring
  have hnn : 0 ≤ (1 / 2) * θ * (1 - θ) * ((x - y) ⬝ᵥ M *ᵥ (x - y)) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hθ.1) (sub_nonneg.mpr hθ.2)) hpsd
  simp only [zero_div, zero_mul, sub_zero]
  linarith

/-- `(η / τSq)`-strong convexity of the latent Gaussian-convolved log-Laplace potential on
`Fin d → ℝ`. -/
theorem isStronglyConvexOn_latentGaussianPotential {d : ℕ}
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsHermitian)
    {α₀ τSq β₀ : ℝ} (hα₀ : 0 < α₀) (hτ : 0 < τSq) (hβ₀ : 0 < β₀)
    (hA_lo : α₀ • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ A)
    (hA_hi : A ≤ (τSq + β₀)⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ))
    {u : Fin d → ℝ → ℝ} (hu : ∀ j, ContDiff ℝ 2 (u j))
    {c₀ r₀ C γ : ℝ} (hc₀ : 0 < c₀) (hr₀ : 0 ≤ r₀) (hC : 0 ≤ C) (hγ : γ ≤ τSq⁻¹)
    (b : Fin d → ℝ) (hbound : ∀ j x, |iteratedDeriv 2 (u j) x| ≤ C)
    (htail : ∀ j x, r₀ ≤ |x| → c₀ ≤ -iteratedDeriv 2 (u j) x)
    {η : ℝ}
    (hspec : (2 / c₀) * Real.exp (8 * r₀ ^ 2 * (c₀ + C) ^ 2 / (Real.pi * c₀)) ≤
      (1 - η) * τSq) :
    IsStronglyConvexOn Set.univ
      (fun φ : Fin d → ℝ ↦
        (1 / 2) * (φ ⬝ᵥ (A⁻¹ - τSq • 1)⁻¹ *ᵥ φ) +
          ∑ j : Fin d, ((1 / (2 * τSq)) * (φ j) ^ 2 -
            Real.log (gaussianConvolutionPartition1D (u j) (τSq⁻¹ - γ) (b j) τSq (φ j))))
      (η / τSq) := by
  have hBinv_psd : (A⁻¹ - τSq • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹.PosSemidef :=
    (hA.posDef_inv_inv_sub_smul_one hα₀ hτ hβ₀ hA_lo hA_hi).posSemidef
  have h1 := isStronglyConvexOn_quadForm_posSemidef_helper hBinv_psd
  have ha : 0 ≤ τSq⁻¹ - γ := sub_nonneg.mpr hγ
  have hcoord (j : Fin d) :=
    strongConvexOn_quad_sub_log_gaussianConvolutionPartition1D
      (hu j) hc₀ hr₀ hC ha (b j) hτ (hbound j) (htail j) hspec
  have h2 : IsStronglyConvexOn Set.univ
      (fun φ : Fin d → ℝ ↦ ∑ j : Fin d, ((1 / (2 * τSq)) * (φ j) ^ 2 -
        Real.log (gaussianConvolutionPartition1D (u j) (τSq⁻¹ - γ) (b j) τSq (φ j))))
      (η / τSq) := by
    rw [isStronglyConvexOn_def]
    intro x _ y _ θ hθ
    have hpt (j : Fin d) :=
      hcoord j |>.2 (mem_univ (x j)) (mem_univ (y j)) (sub_nonneg.mpr hθ.2) hθ.1 (by ring)
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, sq_abs] at hpt ⊢
    calc ∑ j : Fin d, ((1 / (2 * τSq)) * ((1 - θ) * x j + θ * y j) ^ 2 -
          Real.log (gaussianConvolutionPartition1D
            (u j) (τSq⁻¹ - γ) (b j) τSq ((1 - θ) * x j + θ * y j)))
        ≤ ∑ j : Fin d, ((1 - θ) * ((1 / (2 * τSq)) * (x j) ^ 2 -
            Real.log (gaussianConvolutionPartition1D (u j) (τSq⁻¹ - γ) (b j) τSq (x j))) +
            θ * ((1 / (2 * τSq)) * (y j) ^ 2 -
            Real.log (gaussianConvolutionPartition1D (u j) (τSq⁻¹ - γ) (b j) τSq (y j))) -
            (η / τSq) / 2 * θ * (1 - θ) * (x j - y j) ^ 2) :=
          Finset.sum_le_sum fun j _ ↦ by linarith [hpt j]
      _ = (1 - θ) * (∑ j : Fin d, ((1 / (2 * τSq)) * (x j) ^ 2 -
            Real.log (gaussianConvolutionPartition1D (u j) (τSq⁻¹ - γ) (b j) τSq (x j)))) +
          θ * (∑ j : Fin d, ((1 / (2 * τSq)) * (y j) ^ 2 -
            Real.log (gaussianConvolutionPartition1D (u j) (τSq⁻¹ - γ) (b j) τSq (y j)))) -
          (η / τSq) / 2 * θ * (1 - θ) * ∑ j : Fin d, (x j - y j) ^ 2 := by
        simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  simpa only [zero_add] using h1.add h2

/-- Integrability of `exp (-V_lat)` for the latent Gaussian-convolved potential on `Fin d → ℝ`. -/
theorem integrable_exp_neg_latentGaussianPotential {d : ℕ}
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsHermitian)
    {α₀ τSq β₀ : ℝ} (hα₀ : 0 < α₀) (hτ : 0 < τSq) (hβ₀ : 0 < β₀)
    (hA_lo : α₀ • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ A)
    (hA_hi : A ≤ (τSq + β₀)⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ))
    {u : Fin d → ℝ → ℝ} (hu : ∀ j, ContDiff ℝ 2 (u j))
    {c₀ r₀ C γ : ℝ} (hc₀ : 0 < c₀) (hr₀ : 0 ≤ r₀) (hC : 0 ≤ C) (hγ : γ ≤ τSq⁻¹)
    (b : Fin d → ℝ) (hbound : ∀ j x, |iteratedDeriv 2 (u j) x| ≤ C)
    (htail : ∀ j x, r₀ ≤ |x| → c₀ ≤ -iteratedDeriv 2 (u j) x)
    {η : ℝ} (hη_pos : 0 < η)
    (hspec : (2 / c₀) * Real.exp (8 * r₀ ^ 2 * (c₀ + C) ^ 2 / (Real.pi * c₀)) ≤
      (1 - η) * τSq) :
    Integrable
      (fun φ : Fin d → ℝ ↦
        Real.exp (-((1 / 2) * (φ ⬝ᵥ (A⁻¹ - τSq • 1)⁻¹ *ᵥ φ) +
          ∑ j : Fin d, ((1 / (2 * τSq)) * (φ j) ^ 2 -
            Real.log (gaussianConvolutionPartition1D (u j) (τSq⁻¹ - γ) (b j) τSq (φ j))))))
      (volume : Measure (Fin d → ℝ)) := by
  have ha : 0 ≤ τSq⁻¹ - γ := sub_nonneg.mpr hγ
  have hητ : 0 < η / τSq := div_pos hη_pos hτ
  let g1D : Fin d → ℝ → ℝ := fun j t ↦
    Real.exp (-((1 / (2 * τSq)) * t ^ 2 -
      Real.log (gaussianConvolutionPartition1D (u j) (τSq⁻¹ - γ) (b j) τSq t)))
  have hg1D_int (j : Fin d) : Integrable (g1D j) volume :=
    integrable_exp_neg_of_strongConvexOn
      (strongConvexOn_quad_sub_log_gaussianConvolutionPartition1D
        (hu j) hc₀ hr₀ hC ha (b j) hτ (hbound j) (htail j) hspec) hητ
  have hprod_int : Integrable (fun φ : Fin d → ℝ ↦ ∏ j : Fin d, g1D j (φ j)) volume := by
    rw [MeasureTheory.volume_pi]
    exact Integrable.fintype_prod hg1D_int
  have hZ_cont (j : Fin d) :
      Continuous (gaussianConvolutionPartition1D (u j) (τSq⁻¹ - γ) (b j) τSq) :=
    (contDiff_gaussianConvolutionPartition1D
      (hu j) hc₀ hr₀ hC ha (b j) hτ (hbound j) (htail j)).continuous
  have hZ_pos (j : Fin d) (t : ℝ) :
      0 < gaussianConvolutionPartition1D (u j) (τSq⁻¹ - γ) (b j) τSq t :=
    gaussianConvolutionPartition1D_pos (hu j) hc₀ hr₀ hC ha (b j) hτ (hbound j) (htail j) t
  have hcont : Continuous fun φ : Fin d → ℝ ↦
      Real.exp (-((1 / 2) * (φ ⬝ᵥ (A⁻¹ - τSq • 1)⁻¹ *ᵥ φ) +
        ∑ j : Fin d, ((1 / (2 * τSq)) * (φ j) ^ 2 -
          Real.log (gaussianConvolutionPartition1D (u j) (τSq⁻¹ - γ) (b j) τSq (φ j))))) := by
    refine Real.continuous_exp.comp (Continuous.neg (Continuous.add ?_ ?_))
    · exact continuous_const.mul (continuous_id.dotProduct (continuous_const.matrix_mulVec
        continuous_id))
    · refine continuous_sum_univ _ fun j ↦ ?_
      exact (continuous_const.mul ((continuous_apply j).pow 2)).sub
        ((hZ_cont j).comp (continuous_apply j) |>.log fun φ ↦ (hZ_pos j (φ j)).ne')
  refine hprod_int.mono' hcont.aestronglyMeasurable (.of_forall fun φ ↦ ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  dsimp only [g1D]
  rw [← Real.exp_sum]
  refine Real.exp_le_exp.mpr ?_
  have hBinv_psd : (A⁻¹ - τSq • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹.PosSemidef :=
    (hA.posDef_inv_inv_sub_smul_one hα₀ hτ hβ₀ hA_lo hA_hi).posSemidef
  have hqf : 0 ≤ φ ⬝ᵥ (A⁻¹ - τSq • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹ *ᵥ φ := by
    have h := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hBinv_psd).2 φ
    simpa only [star_trivial] using h
  rw [neg_add, ← Finset.sum_neg_distrib]
  linarith

private lemma tilted_eq_withDensity_helper {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [SFinite μ] (f : α → ℝ) :
    μ.tilted f =
      μ.withDensity (fun x ↦ ENNReal.ofReal (Real.exp (f x) / ∫ y, Real.exp (f y) ∂μ)) :=
  Measure.ext fun s hs ↦ by rw [tilted_apply, withDensity_apply _ hs]

private lemma pi_withDensity_eq_helper {d : ℕ} (p : Fin d → ℝ → ℝ)
    (hp_meas : ∀ j, Measurable (p j)) :
    Measure.pi
        (fun j : Fin d ↦ (volume : Measure ℝ).withDensity (fun x ↦ ENNReal.ofReal (p j x))) =
      (volume : Measure (Fin d → ℝ)).withDensity
        (fun x : Fin d → ℝ ↦ ∏ j : Fin d, ENNReal.ofReal (p j (x j))) := by
  refine Measure.pi_eq fun s hs ↦ ?_
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs)]
  have hind :
      (Set.univ.pi s).indicator (fun x : Fin d → ℝ ↦ ∏ j : Fin d, ENNReal.ofReal (p j (x j))) =
        fun x : Fin d → ℝ ↦
          ∏ j : Fin d, (s j).indicator (fun y ↦ ENNReal.ofReal (p j y)) (x j) := by
    ext x
    by_cases hx : x ∈ Set.univ.pi s
    · rw [Set.indicator_of_mem hx]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [Set.indicator_of_mem (hx j (Set.mem_univ j))]
    · rw [Set.indicator_of_notMem hx]
      simp only [Set.mem_univ_pi, not_forall] at hx
      obtain ⟨j₀, hj₀⟩ := hx
      exact (Finset.prod_eq_zero (Finset.mem_univ j₀) (Set.indicator_of_notMem hj₀ _)).symm
  rw [← lintegral_indicator (MeasurableSet.univ_pi hs), hind, MeasureTheory.volume_pi,
    TauCeti.lintegral_fintype_prod_eq_prod _ fun j ↦ (hp_meas j).ennreal_ofReal.indicator (hs j)]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [lintegral_indicator (hs j), ← withDensity_apply _ (hs j)]

private lemma measurable_prod_tilt1D_helper {d : ℕ} {u : Fin d → ℝ → ℝ}
    (hu : ∀ j, Continuous (u j)) (a_eff : ℝ) (b : Fin d → ℝ) (τSq : ℝ)
    {Z : Fin d → ℝ → ℝ} (hZ_cont : ∀ j, Continuous (Z j)) (hZ_pos : ∀ j t, 0 < Z j t) :
    Measurable (fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦
      ∏ j : Fin d, ENNReal.ofReal
        (Real.exp (gaussianConvolutionTilt1D (u j) a_eff (b j) τSq (p.1 j) (p.2 j)) /
          Z j (p.1 j))) := by
  refine Finset.measurable_prod Finset.univ fun j _ ↦ ?_
  have hp1 : Continuous fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦ p.1 j :=
    (continuous_apply j).comp continuous_fst
  have hp2 : Continuous fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦ p.2 j :=
    (continuous_apply j).comp continuous_snd
  have hnum : Continuous fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦
      Real.exp (gaussianConvolutionTilt1D (u j) a_eff (b j) τSq (p.1 j) (p.2 j)) := by
    simp only [gaussianConvolutionTilt1D_apply]
    exact Real.continuous_exp.comp (((hu j).comp hp2).sub
      (continuous_const.mul (hp2.pow 2)) |>.add
      ((continuous_const.add (hp1.div_const τSq)).mul hp2))
  exact (hnum.div ((hZ_cont j).comp hp1) fun p ↦ (hZ_pos j (p.1 j)).ne').measurable.ennreal_ofReal

private lemma lintegral_qEucl_eq_helper {d : ℕ} {u : Fin d → ℝ → ℝ} (hu : ∀ j, Continuous (u j))
    (a_eff : ℝ) (b : Fin d → ℝ) (τSq : ℝ)
    (φ : Fin d → ℝ) {h : EuclideanSpace ℝ (Fin d) → ℝ≥0∞} (hh : Measurable h) :
    ∫⁻ θ : EuclideanSpace ℝ (Fin d), h θ ∂
      ((Measure.pi (fun j : Fin d ↦
        (volume : Measure ℝ).tilted
          (gaussianConvolutionTilt1D (u j) a_eff (b j) τSq (φ j)))).map (WithLp.toLp 2)) =
    ∫⁻ x : Fin d → ℝ,
      (∏ j : Fin d, ENNReal.ofReal
        (Real.exp (gaussianConvolutionTilt1D (u j) a_eff (b j) τSq (φ j) (x j)) /
          gaussianConvolutionPartition1D (u j) a_eff (b j) τSq (φ j))) *
        h (WithLp.toLp 2 x) ∂volume := by
  let Z := fun j t ↦ gaussianConvolutionPartition1D (u j) a_eff (b j) τSq t
  let q := fun j t ↦ (volume : Measure ℝ).tilted (gaussianConvolutionTilt1D (u j) a_eff (b j) τSq t)
  have hqPi_eq :
      Measure.pi (fun j ↦ q j (φ j)) =
        (volume : Measure (Fin d → ℝ)).withDensity fun x : Fin d → ℝ ↦
          ∏ j : Fin d, ENNReal.ofReal
            (Real.exp (gaussianConvolutionTilt1D (u j) a_eff (b j) τSq (φ j) (x j)) / Z j (φ j))
              := by
    rw [show (fun j ↦ q j (φ j)) = fun j ↦ (volume : Measure ℝ).withDensity fun y ↦
        ENNReal.ofReal
          (Real.exp (gaussianConvolutionTilt1D (u j) a_eff (b j) τSq (φ j) y) / Z j (φ j)) from
      funext fun j ↦ tilted_eq_withDensity_helper volume _]
    refine pi_withDensity_eq_helper _ fun j ↦ ?_
    have hnum : Continuous fun y : ℝ ↦
        Real.exp (gaussianConvolutionTilt1D (u j) a_eff (b j) τSq (φ j) y) := by
      simp only [gaussianConvolutionTilt1D_apply]
      exact Real.continuous_exp.comp ((hu j).sub (by fun_prop) |>.add (by fun_prop))
    exact (hnum.div_const (Z j (φ j))).measurable
  have hm_slice : Measurable fun x : Fin d → ℝ ↦
      ∏ j : Fin d, ENNReal.ofReal
        (Real.exp (gaussianConvolutionTilt1D (u j) a_eff (b j) τSq (φ j) (x j)) / Z j (φ j)) := by
    refine Finset.measurable_prod Finset.univ fun j _ ↦ ?_
    have hj : Continuous fun x : Fin d → ℝ ↦ x j := continuous_apply j
    have hnum : Continuous fun x : Fin d → ℝ ↦
        Real.exp (gaussianConvolutionTilt1D (u j) a_eff (b j) τSq (φ j) (x j)) := by
      simp only [gaussianConvolutionTilt1D_apply]
      exact Real.continuous_exp.comp (((hu j).comp hj).sub
        (continuous_const.mul (hj.pow 2)) |>.add (continuous_const.mul hj))
    exact (hnum.div_const (Z j (φ j))).measurable.ennreal_ofReal
  rw [lintegral_map hh (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).measurable, hqPi_eq]
  exact MeasureTheory.lintegral_withDensity_eq_lintegral_mul volume hm_slice
    (hh.comp (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).measurable)

private lemma exp_quadForm_add_tailTilt_eq_latent_prod {d : ℕ}
    (A : Matrix (Fin d) (Fin d) ℝ) {τSq : ℝ} (hτ : 0 < τSq)
    (u : Fin d → ℝ → ℝ) (γ : ℝ) (b : Fin d → ℝ)
    {Z : Fin d → ℝ → ℝ} (hZ_pos : ∀ j t, 0 < Z j t)
    (θ : EuclideanSpace ℝ (Fin d)) (φ : Fin d → ℝ) :
    Real.exp (-(1 / (2 * τSq)) * ‖θ - WithLp.toLp 2 φ‖ ^ 2 -
        (1 / 2) * (φ ⬝ᵥ (A⁻¹ - τSq • 1)⁻¹ *ᵥ φ)) *
      Real.exp (∑ j : Fin d, (u j (θ.ofLp j) + (γ / 2) * (θ.ofLp j) ^ 2 + b j * θ.ofLp j)) =
    Real.exp (-((1 / 2) * (φ ⬝ᵥ (A⁻¹ - τSq • 1)⁻¹ *ᵥ φ) +
        ∑ j : Fin d, ((1 / (2 * τSq)) * (φ j) ^ 2 - Real.log (Z j (φ j))))) *
      ∏ j : Fin d,
        (Real.exp (gaussianConvolutionTilt1D (u j) (τSq⁻¹ - γ) (b j) τSq (φ j) (θ.ofLp j)) /
          Z j (φ j)) := by
  have hnorm : ‖θ - WithLp.toLp 2 φ‖ ^ 2 = ∑ j : Fin d, (θ.ofLp j - φ j) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [Real.norm_eq_abs, sq_abs]
  have hexp_prod :
      ∏ j : Fin d,
          (Real.exp (gaussianConvolutionTilt1D (u j) (τSq⁻¹ - γ) (b j) τSq (φ j) (θ.ofLp j)) /
            Z j (φ j)) =
        Real.exp (∑ j : Fin d,
          (gaussianConvolutionTilt1D (u j) (τSq⁻¹ - γ) (b j) τSq (φ j) (θ.ofLp j) -
            Real.log (Z j (φ j)))) := by
    rw [Real.exp_sum]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [Real.exp_sub, Real.exp_log (hZ_pos j (φ j))]
  rw [hexp_prod, ← Real.exp_add, ← Real.exp_add]
  refine congrArg Real.exp ?_
  simp only [gaussianConvolutionTilt1D_apply]
  rw [hnorm, Finset.mul_sum]
  have hsum_eq :
      (∑ j : Fin d, -(1 / (2 * τSq)) * (θ.ofLp j - φ j) ^ 2) +
        (∑ j : Fin d, (u j (θ.ofLp j) + (γ / 2) * (θ.ofLp j) ^ 2 + b j * θ.ofLp j)) =
      -(∑ j : Fin d, ((1 / (2 * τSq)) * (φ j) ^ 2 - Real.log (Z j (φ j)))) +
        (∑ j : Fin d, (u j (θ.ofLp j) - ((τSq⁻¹ - γ) / 2) * (θ.ofLp j) ^ 2 +
          (b j + φ j / τSq) * θ.ofLp j - Real.log (Z j (φ j)))) := by
    rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    field_simp [hτ.ne']
    ring
  rw [neg_add]
  linarith

private lemma ofReal_exp_quadForm_add_tailTilt_eq {d : ℕ}
    (A : Matrix (Fin d) (Fin d) ℝ) {τSq : ℝ} (hτ : 0 < τSq)
    (u : Fin d → ℝ → ℝ) (γ : ℝ) (b : Fin d → ℝ)
    {Z : Fin d → ℝ → ℝ} (hZ_pos : ∀ j t, 0 < Z j t)
    {c_hs : ℝ} (hc_hs : 0 < c_hs)
    (h_hs : ∀ θ : EuclideanSpace ℝ (Fin d),
      Real.exp (-(1 / 2) * (θ.ofLp ⬝ᵥ A *ᵥ θ.ofLp)) =
        c_hs * ∫ φ : EuclideanSpace ℝ (Fin d),
          Real.exp (-(1 / (2 * τSq)) * ‖θ - φ‖ ^ 2 -
            (1 / 2) * (φ.ofLp ⬝ᵥ (A⁻¹ - τSq • 1)⁻¹ *ᵥ φ.ofLp)))
    (θ : EuclideanSpace ℝ (Fin d)) :
    ENNReal.ofReal (Real.exp (-(1 / 2) * (θ.ofLp ⬝ᵥ A *ᵥ θ.ofLp) +
        ∑ j : Fin d, (u j (θ.ofLp j) + (γ / 2) * (θ.ofLp j) ^ 2 + b j * θ.ofLp j))) =
      ENNReal.ofReal c_hs * ∫⁻ φ : Fin d → ℝ,
        ENNReal.ofReal (Real.exp (-((1 / 2) * (φ ⬝ᵥ (A⁻¹ - τSq • 1)⁻¹ *ᵥ φ) +
            ∑ j : Fin d, ((1 / (2 * τSq)) * (φ j) ^ 2 - Real.log (Z j (φ j))))) *
          ∏ j : Fin d,
            (Real.exp (gaussianConvolutionTilt1D (u j) (τSq⁻¹ - γ) (b j) τSq (φ j) (θ.ofLp j)) /
              Z j (φ j))) ∂volume := by
  have h_hs_pi :
      Real.exp (-(1 / 2) * (θ.ofLp ⬝ᵥ A *ᵥ θ.ofLp)) =
        c_hs * ∫ φ : Fin d → ℝ,
          Real.exp (-(1 / (2 * τSq)) * ‖θ - WithLp.toLp 2 φ‖ ^ 2 -
            (1 / 2) * (φ ⬝ᵥ (A⁻¹ - τSq • 1)⁻¹ *ᵥ φ)) := by
    rw [h_hs θ, ← (PiLp.volume_preserving_toLp (Fin d)).integral_comp'
      (f := MeasurableEquiv.toLp 2 (Fin d → ℝ))]
    rfl
  have hk_int : Integrable (fun φ : Fin d → ℝ ↦
      Real.exp (-(1 / (2 * τSq)) * ‖θ - WithLp.toLp 2 φ‖ ^ 2 -
        (1 / 2) * (φ ⬝ᵥ (A⁻¹ - τSq • 1)⁻¹ *ᵥ φ))) volume := by
    by_contra hnot
    have h0 := h_hs_pi
    rw [integral_undef hnot, mul_zero] at h0
    exact (Real.exp_pos _).ne' h0
  have hprod_int : Integrable (fun φ : Fin d → ℝ ↦
      Real.exp (-((1 / 2) * (φ ⬝ᵥ (A⁻¹ - τSq • 1)⁻¹ *ᵥ φ) +
          ∑ j : Fin d, ((1 / (2 * τSq)) * (φ j) ^ 2 - Real.log (Z j (φ j))))) *
        ∏ j : Fin d,
          (Real.exp (gaussianConvolutionTilt1D (u j) (τSq⁻¹ - γ) (b j) τSq (φ j) (θ.ofLp j)) /
            Z j (φ j))) volume :=
    (hk_int.mul_const _).congr
      (.of_forall fun φ ↦ exp_quadForm_add_tailTilt_eq_latent_prod A hτ u γ b hZ_pos θ φ)
  have hW_split :
      Real.exp (-(1 / 2) * (θ.ofLp ⬝ᵥ A *ᵥ θ.ofLp) +
          ∑ j : Fin d, (u j (θ.ofLp j) + (γ / 2) * (θ.ofLp j) ^ 2 + b j * θ.ofLp j)) =
        c_hs * ∫ φ : Fin d → ℝ,
          Real.exp (-((1 / 2) * (φ ⬝ᵥ (A⁻¹ - τSq • 1)⁻¹ *ᵥ φ) +
              ∑ j : Fin d, ((1 / (2 * τSq)) * (φ j) ^ 2 - Real.log (Z j (φ j))))) *
            ∏ j : Fin d,
              (Real.exp
                  (gaussianConvolutionTilt1D (u j) (τSq⁻¹ - γ) (b j) τSq (φ j) (θ.ofLp j)) /
                Z j (φ j)) ∂volume := by
    rw [Real.exp_add, h_hs_pi, mul_assoc, ← integral_mul_const]
    exact congrArg (c_hs * ·) (integral_congr_ae
      (.of_forall fun φ ↦ exp_quadForm_add_tailTilt_eq_latent_prod A hτ u γ b hZ_pos θ φ))
  rw [hW_split, ENNReal.ofReal_mul hc_hs.le,
    ofReal_integral_eq_lintegral_ofReal hprod_int (.of_forall fun φ ↦ by
      refine mul_nonneg (Real.exp_pos _).le (Finset.prod_nonneg fun j _ ↦ ?_)
      exact div_nonneg (Real.exp_pos _).le (hZ_pos j (φ j)).le)]

private lemma lintegral_tonelli_disint_helper {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [SFinite μ] [SFinite ν]
    (W : α → ℝ≥0∞) (V : β → ℝ≥0∞) (K : β → α → ℝ≥0∞) (g : α → ℝ≥0∞) (c : ℝ≥0∞)
    (hV : Measurable V) (hK : Measurable (fun p : α × β ↦ K p.2 p.1)) (hg : Measurable g)
    (hpt : ∀ θ : α, W θ = c * ∫⁻ φ : β, V φ * K φ θ ∂ν) :
    ∫⁻ θ : α, W θ * g θ ∂μ =
      c * ∫⁻ φ : β, V φ * (∫⁻ θ : α, K φ θ * g θ ∂μ) ∂ν := by
  have hF : Measurable (fun p : α × β ↦ V p.2 * K p.2 p.1 * g p.1) :=
    ((hV.comp measurable_snd).mul hK).mul (hg.comp measurable_fst)
  have hsub : (fun θ : α ↦ W θ * g θ) = fun θ : α ↦ c * ∫⁻ φ : β, V φ * K φ θ * g θ ∂ν := by
    ext θ
    rw [hpt θ, mul_assoc]
    congr 1
    have hm : Measurable (fun φ : β ↦ V φ * K φ θ) :=
      hV.mul (hK.comp (measurable_const.prodMk measurable_id))
    exact (MeasureTheory.lintegral_mul_const (g θ) hm).symm
  rw [hsub, lintegral_const_mul _ hF.lintegral_prod_right',
    lintegral_lintegral_swap hF.aemeasurable]
  congr 1
  refine lintegral_congr_ae (.of_forall fun φ ↦ ?_)
  dsimp only
  have h_assoc : (fun θ : α ↦ V φ * K φ θ * g θ) = fun θ ↦ V φ * (K φ θ * g θ) := by
    ext θ; rw [mul_assoc]
  rw [h_assoc]
  have hm_θ : Measurable (fun θ : α ↦ K φ θ * g θ) :=
    (hK.comp (measurable_id.prodMk measurable_const)).mul hg
  exact lintegral_const_mul _ hm_θ

private lemma lintegral_tonelli_disint_q_helper {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [SFinite μ] [SFinite ν]
    (W : α → ℝ≥0∞) (V : β → ℝ≥0∞) (K : β → α → ℝ≥0∞) (Q : β → Measure α)
    (g : α → ℝ≥0∞) (c : ℝ≥0∞)
    (hV : Measurable V) (hK : Measurable (fun p : α × β ↦ K p.2 p.1)) (hg : Measurable g)
    (hpt : ∀ θ : α, W θ = c * ∫⁻ φ : β, V φ * K φ θ ∂ν)
    (hQ : ∀ φ : β, (∫⁻ θ : α, K φ θ * g θ ∂μ) = ∫⁻ θ : α, g θ ∂(Q φ)) :
    ∫⁻ θ : α, W θ * g θ ∂μ = c * ∫⁻ φ : β, V φ * (∫⁻ θ : α, g θ ∂(Q φ)) ∂ν := by
  rw [lintegral_tonelli_disint_helper μ ν W V K g c hV hK hg hpt]
  refine congrArg (c * ·) (lintegral_congr_ae (.of_forall fun φ ↦ ?_))
  dsimp only
  rw [hQ φ]

private lemma lintegral_prod_tilt1D_eq_qEucl {d : ℕ}
    {u : Fin d → ℝ → ℝ} (hu : ∀ j, Continuous (u j)) (a_eff : ℝ) (b : Fin d → ℝ) (τSq : ℝ)
    {Z : Fin d → ℝ → ℝ}
    (hZ_eq : ∀ j t, Z j t = gaussianConvolutionPartition1D (u j) a_eff (b j) τSq t)
    (φ : Fin d → ℝ) {g : EuclideanSpace ℝ (Fin d) → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ θ : EuclideanSpace ℝ (Fin d),
      (∏ j : Fin d, ENNReal.ofReal
        (Real.exp (gaussianConvolutionTilt1D (u j) a_eff (b j) τSq (φ j) (θ.ofLp j)) /
          Z j (φ j))) * g θ ∂volume) =
    ∫⁻ θ : EuclideanSpace ℝ (Fin d), g θ ∂
      ((Measure.pi (fun j : Fin d ↦
        (volume : Measure ℝ).tilted
          (gaussianConvolutionTilt1D (u j) a_eff (b j) τSq (φ j)))).map
        (WithLp.toLp 2)) := by
  have hmp_θ := PiLp.volume_preserving_toLp (Fin d)
  rw [← hmp_θ.lintegral_comp_emb (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurableEmbedding
    (fun θ ↦ (∏ j : Fin d, ENNReal.ofReal
      (Real.exp (gaussianConvolutionTilt1D (u j) a_eff (b j) τSq (φ j) (θ.ofLp j)) /
        Z j (φ j))) * g θ)]
  have heq : (fun x : Fin d → ℝ ↦
      (∏ j : Fin d, ENNReal.ofReal
        (Real.exp (gaussianConvolutionTilt1D (u j) a_eff (b j) τSq (φ j)
          ((WithLp.toLp 2 x).ofLp j)) / Z j (φ j))) * g (WithLp.toLp 2 x)) =
      fun x : Fin d → ℝ ↦
        (∏ j : Fin d, ENNReal.ofReal
          (Real.exp (gaussianConvolutionTilt1D (u j) a_eff (b j) τSq (φ j) (x j)) /
            gaussianConvolutionPartition1D (u j) a_eff (b j) τSq (φ j))) *
          g (WithLp.toLp 2 x) := by
    ext x
    simp only [hZ_eq]
  rw [heq]
  exact (lintegral_qEucl_eq_helper hu a_eff b τSq φ hg).symm

private lemma ofReal_exp_quadForm_add_tailTilt_prod_eq {d : ℕ}
    (A : Matrix (Fin d) (Fin d) ℝ) {τSq : ℝ} (hτ : 0 < τSq)
    (u : Fin d → ℝ → ℝ) (γ : ℝ) (b : Fin d → ℝ)
    {Z : Fin d → ℝ → ℝ} (hZ_pos : ∀ j t, 0 < Z j t)
    {c_hs : ℝ} (hc_hs : 0 < c_hs)
    (h_hs : ∀ θ : EuclideanSpace ℝ (Fin d),
      Real.exp (-(1 / 2) * (θ.ofLp ⬝ᵥ A *ᵥ θ.ofLp)) =
        c_hs * ∫ φ : EuclideanSpace ℝ (Fin d),
          Real.exp (-(1 / (2 * τSq)) * ‖θ - φ‖ ^ 2 -
            (1 / 2) * (φ.ofLp ⬝ᵥ (A⁻¹ - τSq • 1)⁻¹ *ᵥ φ.ofLp)))
    (θ : EuclideanSpace ℝ (Fin d)) :
    ENNReal.ofReal (Real.exp (-(1 / 2) * (θ.ofLp ⬝ᵥ A *ᵥ θ.ofLp) +
      ∑ j : Fin d, (u j (θ.ofLp j) + (γ / 2) * (θ.ofLp j) ^ 2 + b j * θ.ofLp j))) =
    ENNReal.ofReal c_hs * ∫⁻ φ : Fin d → ℝ,
      ENNReal.ofReal (Real.exp (-((1 / 2) * (φ ⬝ᵥ (A⁻¹ - τSq • 1)⁻¹ *ᵥ φ) +
        ∑ j : Fin d, ((1 / (2 * τSq)) * (φ j) ^ 2 - Real.log (Z j (φ j)))))) *
        (∏ j : Fin d, ENNReal.ofReal
          (Real.exp (gaussianConvolutionTilt1D (u j) (τSq⁻¹ - γ) (b j) τSq (φ j) (θ.ofLp j)) /
            Z j (φ j))) ∂volume := by
  rw [ofReal_exp_quadForm_add_tailTilt_eq A hτ u γ b hZ_pos hc_hs h_hs θ]
  refine congrArg (ENNReal.ofReal c_hs * ·) (lintegral_congr_ae (.of_forall fun φ ↦ ?_))
  dsimp only
  rw [ENNReal.ofReal_mul (Real.exp_pos _).le]
  congr 1
  exact ENNReal.ofReal_prod_of_nonneg fun j _ ↦
    div_nonneg (Real.exp_pos _).le (hZ_pos j (φ j)).le

private lemma lintegral_unnorm_quadForm_add_tailTilt_eq {d : ℕ}
    (A : Matrix (Fin d) (Fin d) ℝ) {τSq : ℝ} (hτ : 0 < τSq)
    {u : Fin d → ℝ → ℝ} (hu : ∀ j, Continuous (u j)) (γ : ℝ) (b : Fin d → ℝ)
    {Z : Fin d → ℝ → ℝ} (hZ_cont : ∀ j, Continuous (Z j)) (hZ_pos : ∀ j t, 0 < Z j t)
    (hZ_eq : ∀ j t, Z j t = gaussianConvolutionPartition1D (u j) (τSq⁻¹ - γ) (b j) τSq t)
    (W : EuclideanSpace ℝ (Fin d) → ℝ) (V_lat : (Fin d → ℝ) → ℝ)
    (hW_eq : ∀ θ, W θ = -(1 / 2) * (θ.ofLp ⬝ᵥ A *ᵥ θ.ofLp) +
      ∑ j : Fin d, (u j (θ.ofLp j) + (γ / 2) * (θ.ofLp j) ^ 2 + b j * θ.ofLp j))
    (hV_eq : ∀ φ, V_lat φ = (1 / 2) * (φ ⬝ᵥ (A⁻¹ - τSq • 1)⁻¹ *ᵥ φ) +
      ∑ j : Fin d, ((1 / (2 * τSq)) * (φ j) ^ 2 - Real.log (Z j (φ j))))
    (hV_cont : Continuous V_lat)
    {c_hs : ℝ} (hc_hs : 0 < c_hs)
    (h_hs : ∀ θ : EuclideanSpace ℝ (Fin d),
      Real.exp (-(1 / 2) * (θ.ofLp ⬝ᵥ A *ᵥ θ.ofLp)) =
        c_hs * ∫ φ : EuclideanSpace ℝ (Fin d),
          Real.exp (-(1 / (2 * τSq)) * ‖θ - φ‖ ^ 2 -
            (1 / 2) * (φ.ofLp ⬝ᵥ (A⁻¹ - τSq • 1)⁻¹ *ᵥ φ.ofLp)))
    {g : EuclideanSpace ℝ (Fin d) → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ θ : EuclideanSpace ℝ (Fin d), ENNReal.ofReal (Real.exp (W θ)) * g θ ∂volume =
    ENNReal.ofReal c_hs * ∫⁻ φ : Fin d → ℝ,
      ENNReal.ofReal (Real.exp (-V_lat φ)) *
        (∫⁻ θ : EuclideanSpace ℝ (Fin d), g θ ∂
          ((Measure.pi (fun j : Fin d ↦
            (volume : Measure ℝ).tilted
              (gaussianConvolutionTilt1D (u j) (τSq⁻¹ - γ) (b j) τSq (φ j)))).map
            (WithLp.toLp 2))) ∂volume := by
  have hV_meas : Measurable (fun φ : Fin d → ℝ ↦ ENNReal.ofReal (Real.exp (-V_lat φ))) :=
    (Real.continuous_exp.comp hV_cont.neg).measurable.ennreal_ofReal
  have hK_meas : Measurable (fun p : EuclideanSpace ℝ (Fin d) × (Fin d → ℝ) ↦
      ∏ j : Fin d, ENNReal.ofReal
        (Real.exp (gaussianConvolutionTilt1D (u j) (τSq⁻¹ - γ) (b j) τSq (p.2 j) (p.1.ofLp j)) /
          Z j (p.2 j))) := by
    refine Finset.measurable_prod Finset.univ fun j _ ↦ ?_
    have hp2 : Continuous fun p : EuclideanSpace ℝ (Fin d) × (Fin d → ℝ) ↦ p.2 j :=
      (continuous_apply j).comp continuous_snd
    have hp1 : Continuous fun p : EuclideanSpace ℝ (Fin d) × (Fin d → ℝ) ↦ p.1.ofLp j :=
      (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) j).comp continuous_fst
    have hnum : Continuous fun p : EuclideanSpace ℝ (Fin d) × (Fin d → ℝ) ↦
        Real.exp
          (gaussianConvolutionTilt1D (u j) (τSq⁻¹ - γ) (b j) τSq (p.2 j) (p.1.ofLp j)) := by
      simp only [gaussianConvolutionTilt1D_apply]
      exact Real.continuous_exp.comp (((hu j).comp hp1).sub
        (continuous_const.mul (hp1.pow 2)) |>.add
        ((continuous_const.add (hp2.div_const τSq)).mul hp1))
    exact (hnum.div ((hZ_cont j).comp hp2) fun p ↦
      (hZ_pos j (p.2 j)).ne').measurable.ennreal_ofReal
  have hpt : ∀ θ : EuclideanSpace ℝ (Fin d),
      ENNReal.ofReal (Real.exp (W θ)) =
        ENNReal.ofReal c_hs * ∫⁻ φ : Fin d → ℝ,
          ENNReal.ofReal (Real.exp (-V_lat φ)) *
            (∏ j : Fin d, ENNReal.ofReal
              (Real.exp (gaussianConvolutionTilt1D (u j) (τSq⁻¹ - γ) (b j) τSq (φ j) (θ.ofLp j)) /
                Z j (φ j))) ∂volume := by
    intro θ
    rw [hW_eq θ, ofReal_exp_quadForm_add_tailTilt_prod_eq A hτ u γ b hZ_pos hc_hs h_hs θ]
    refine congrArg (ENNReal.ofReal c_hs * ·) (lintegral_congr_ae (.of_forall fun φ ↦ ?_))
    dsimp only
    rw [hV_eq φ]
  exact lintegral_tonelli_disint_q_helper volume volume
    (fun θ ↦ ENNReal.ofReal (Real.exp (W θ)))
    (fun φ ↦ ENNReal.ofReal (Real.exp (-V_lat φ)))
    (fun φ θ ↦ ∏ j : Fin d, ENNReal.ofReal
      (Real.exp (gaussianConvolutionTilt1D (u j) (τSq⁻¹ - γ) (b j) τSq (φ j) (θ.ofLp j)) /
        Z j (φ j)))
    (fun φ ↦ (Measure.pi (fun j : Fin d ↦
      (volume : Measure ℝ).tilted
        (gaussianConvolutionTilt1D (u j) (τSq⁻¹ - γ) (b j) τSq (φ j)))).map (WithLp.toLp 2))
    g (ENNReal.ofReal c_hs) hV_meas hK_meas hg hpt
    (fun φ ↦ lintegral_prod_tilt1D_eq_qEucl hu (τSq⁻¹ - γ) b τSq hZ_eq φ hg)

private lemma integrable_exp_quadForm_add_tailTilt {d : ℕ}
    {A : Matrix (Fin d) (Fin d) ℝ} {α₀ τSq : ℝ} (hα₀ : 0 < α₀) (hτ : 0 < τSq)
    (hA_lo : α₀ • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ A)
    {u : Fin d → ℝ → ℝ} (hu : ∀ j, ContDiff ℝ 2 (u j))
    {c₀ r₀ C γ : ℝ} (hc₀ : 0 < c₀) (hr₀ : 0 ≤ r₀) (hC : 0 ≤ C) (hγ : γ ≤ τSq⁻¹)
    (b : Fin d → ℝ) (hbound : ∀ j x, |iteratedDeriv 2 (u j) x| ≤ C)
    (htail : ∀ j x, r₀ ≤ |x| → c₀ ≤ -iteratedDeriv 2 (u j) x)
    {η : ℝ} (hη_pos : 0 < η)
    (hspec : (2 / c₀) * Real.exp (8 * r₀ ^ 2 * (c₀ + C) ^ 2 / (Real.pi * c₀)) ≤
      (1 - η) * τSq) :
    Integrable (fun θ : EuclideanSpace ℝ (Fin d) ↦
      Real.exp (-(1 / 2) * (θ.ofLp ⬝ᵥ A *ᵥ θ.ofLp) +
        ∑ j : Fin d, (u j (θ.ofLp j) + (γ / 2) * (θ.ofLp j) ^ 2 + b j * θ.ofLp j))) volume := by
  have hexp_ge : 1 ≤ Real.exp (8 * r₀ ^ 2 * (c₀ + C) ^ 2 / (Real.pi * c₀)) :=
    Real.one_le_exp (by positivity)
  have h1 : 2 / c₀ ≤ (1 - η) * τSq := by
    calc 2 / c₀ = (2 / c₀) * 1 := (mul_one _).symm
      _ ≤ (2 / c₀) * Real.exp (8 * r₀ ^ 2 * (c₀ + C) ^ 2 / (Real.pi * c₀)) :=
            mul_le_mul_of_nonneg_left hexp_ge (by positivity)
      _ ≤ (1 - η) * τSq := hspec
  have h2 : (1 - η) * τSq < τSq := by nlinarith
  have h3 : 2 / c₀ < τSq := h1.trans_lt h2
  have hτ_lt : τSq⁻¹ < c₀ / 2 := by
    calc τSq⁻¹ = 1 / τSq := (one_div τSq).symm
      _ < 1 / (2 / c₀) := one_div_lt_one_div_of_lt (by positivity) h3
      _ = c₀ / 2 := one_div_div 2 c₀
  have hdiff : (A - α₀ • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef := Matrix.le_iff.mp hA_lo
  have hA_psd : A.PosSemidef := by
    simpa using hdiff.add (Matrix.PosSemidef.one.smul hα₀.le)
  let g0 : Fin d → ℝ → ℝ := fun j x ↦ Real.exp (u j x + (γ / 2) * x ^ 2 + b j * x)
  have hg0_int (j : Fin d) : Integrable (g0 j) volume := by
    obtain ⟨V₁, V₂, hV₁_sc, hV₂_lip, heq⟩ :=
      exists_strongConvexOn_add_lipschitz_quadratic_tilt
        (hu j) hc₀ hr₀ hC (-γ) (b j) (hbound j) (htail j)
    exact (integrable_exp_neg_of_strongConvexOn_add_lipschitz
      (by linarith) hV₁_sc hV₂_lip).congr
        (.of_forall fun x ↦ congrArg Real.exp (by linarith [heq x]))
  have hprod_pi : Integrable (fun x : Fin d → ℝ ↦ ∏ j : Fin d, g0 j (x j)) volume := by
    rw [MeasureTheory.volume_pi]
    exact Integrable.fintype_prod hg0_int
  have hprod_eucl :
      Integrable (fun θ : EuclideanSpace ℝ (Fin d) ↦ ∏ j : Fin d, g0 j (θ.ofLp j)) volume :=
    ((PiLp.volume_preserving_toLp (Fin d)).symm
      (MeasurableEquiv.toLp 2 (Fin d → ℝ))).integrable_comp_of_integrable hprod_pi |>.congr
      (.of_forall fun _ ↦ rfl)
  have hof : Continuous fun θ : EuclideanSpace ℝ (Fin d) ↦ θ.ofLp :=
    (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin d ↦ ℝ).continuous
  have hW_cont : Continuous fun θ : EuclideanSpace ℝ (Fin d) ↦
      -(1 / 2) * (θ.ofLp ⬝ᵥ A *ᵥ θ.ofLp) +
        ∑ j : Fin d, (u j (θ.ofLp j) + (γ / 2) * (θ.ofLp j) ^ 2 + b j * θ.ofLp j) := by
    refine Continuous.add (continuous_const.mul (hof.dotProduct
      (continuous_const.matrix_mulVec hof))) ?_
    refine continuous_sum_univ _ fun j ↦ ?_
    have hj : Continuous fun θ : EuclideanSpace ℝ (Fin d) ↦ θ.ofLp j :=
      PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) j
    exact (((hu j).continuous.comp hj).add (continuous_const.mul (hj.pow 2))).add
      (continuous_const.mul hj)
  refine hprod_eucl.mono' (Real.continuous_exp.comp hW_cont).aestronglyMeasurable
    (.of_forall fun θ ↦ ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_sum]
  refine Real.exp_le_exp.mpr ?_
  have hqf : 0 ≤ θ.ofLp ⬝ᵥ A *ᵥ θ.ofLp := by
    have h := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hA_psd).2 θ.ofLp
    simpa only [star_trivial] using h
  linarith

/-- Lebesgue-integral disintegration of a quadratic-plus-tail-tilted measure into a latent measure
on `Fin d → ℝ` and product 1D tilts on `EuclideanSpace ℝ (Fin d)`. -/
theorem lintegral_tilted_quadForm_add_tailTilt_eq {d : ℕ}
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsHermitian)
    {α₀ τSq β₀ : ℝ} (hα₀ : 0 < α₀) (hτ : 0 < τSq) (hβ₀ : 0 < β₀)
    (hA_lo : α₀ • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ A)
    (hA_hi : A ≤ (τSq + β₀)⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ))
    {u : Fin d → ℝ → ℝ} (hu : ∀ j, ContDiff ℝ 2 (u j))
    {c₀ r₀ C γ : ℝ} (hc₀ : 0 < c₀) (hr₀ : 0 ≤ r₀) (hC : 0 ≤ C) (hγ : γ ≤ τSq⁻¹)
    (b : Fin d → ℝ) (hbound : ∀ j x, |iteratedDeriv 2 (u j) x| ≤ C)
    (htail : ∀ j x, r₀ ≤ |x| → c₀ ≤ -iteratedDeriv 2 (u j) x)
    {η : ℝ} (hη_pos : 0 < η) (_hη_lt : η < 1)
    (hspec : (2 / c₀) * Real.exp (8 * r₀ ^ 2 * (c₀ + C) ^ 2 / (Real.pi * c₀)) ≤
      (1 - η) * τSq)
    {h : EuclideanSpace ℝ (Fin d) → ℝ≥0∞} (hh : Measurable h) :
    ∫⁻ θ : EuclideanSpace ℝ (Fin d), h θ ∂
      ((volume : Measure (EuclideanSpace ℝ (Fin d))).tilted
        (fun θ : EuclideanSpace ℝ (Fin d) ↦
          -(1 / 2) * (θ.ofLp ⬝ᵥ A *ᵥ θ.ofLp) +
            ∑ j : Fin d, (u j (θ.ofLp j) + (γ / 2) * (θ.ofLp j) ^ 2 + b j * θ.ofLp j))) =
    ∫⁻ φ : Fin d → ℝ,
      (∫⁻ θ : EuclideanSpace ℝ (Fin d), h θ ∂
        ((Measure.pi (fun j : Fin d ↦
          (volume : Measure ℝ).tilted
            (gaussianConvolutionTilt1D (u j) (τSq⁻¹ - γ) (b j) τSq (φ j)))).map
          (WithLp.toLp 2))) ∂
      ((volume : Measure (Fin d → ℝ)).tilted
        (fun φ : Fin d → ℝ ↦
          -((1 / 2) * (φ ⬝ᵥ (A⁻¹ - τSq • 1)⁻¹ *ᵥ φ) +
            ∑ j : Fin d, ((1 / (2 * τSq)) * (φ j) ^ 2 -
              Real.log (gaussianConvolutionPartition1D (u j) (τSq⁻¹ - γ) (b j) τSq (φ j)))))) := by
  set a_eff : ℝ := τSq⁻¹ - γ
  have ha_eff : 0 ≤ a_eff := sub_nonneg.mpr hγ
  let Z : Fin d → ℝ → ℝ := fun j t ↦ gaussianConvolutionPartition1D (u j) a_eff (b j) τSq t
  have hZ_pos (j : Fin d) (t : ℝ) : 0 < Z j t :=
    gaussianConvolutionPartition1D_pos (hu j) hc₀ hr₀ hC ha_eff (b j) hτ (hbound j) (htail j) t
  have hZ_cont (j : Fin d) : Continuous (Z j) :=
    (contDiff_gaussianConvolutionPartition1D
      (hu j) hc₀ hr₀ hC ha_eff (b j) hτ (hbound j) (htail j)).continuous
  let V_lat : (Fin d → ℝ) → ℝ := fun φ ↦
    (1 / 2) * (φ ⬝ᵥ (A⁻¹ - τSq • 1)⁻¹ *ᵥ φ) +
      ∑ j : Fin d, ((1 / (2 * τSq)) * (φ j) ^ 2 - Real.log (Z j (φ j)))
  let W : EuclideanSpace ℝ (Fin d) → ℝ := fun θ ↦
    -(1 / 2) * (θ.ofLp ⬝ᵥ A *ᵥ θ.ofLp) +
      ∑ j : Fin d, (u j (θ.ofLp j) + (γ / 2) * (θ.ofLp j) ^ 2 + b j * θ.ofLp j)
  let qEucl : (Fin d → ℝ) → Measure (EuclideanSpace ℝ (Fin d)) := fun φ ↦
    (Measure.pi (fun j : Fin d ↦
      (volume : Measure ℝ).tilted
        (gaussianConvolutionTilt1D (u j) a_eff (b j) τSq (φ j)))).map (WithLp.toLp 2)
  obtain ⟨c_hs, hc_hs_pos, h_hs⟩ :=
    exp_neg_half_quadForm_eq_const_mul_integral hA hα₀ hτ hβ₀ hA_lo hA_hi
  have hV_cont : Continuous V_lat := by
    refine Continuous.add (continuous_const.mul (continuous_id.dotProduct
      (continuous_const.matrix_mulVec continuous_id))) ?_
    refine continuous_sum_univ _ fun j ↦ ?_
    exact (continuous_const.mul ((continuous_apply j).pow 2)).sub
      ((hZ_cont j).comp (continuous_apply j) |>.log fun φ ↦ (hZ_pos j (φ j)).ne')
  have hunnorm {g : EuclideanSpace ℝ (Fin d) → ℝ≥0∞} (hg : Measurable g) :
      ∫⁻ θ : EuclideanSpace ℝ (Fin d), ENNReal.ofReal (Real.exp (W θ)) * g θ ∂volume =
        ENNReal.ofReal c_hs * ∫⁻ φ : Fin d → ℝ, ENNReal.ofReal (Real.exp (-V_lat φ)) *
          (∫⁻ θ : EuclideanSpace ℝ (Fin d), g θ ∂(qEucl φ)) ∂volume :=
    lintegral_unnorm_quadForm_add_tailTilt_eq A hτ (fun j ↦ (hu j).continuous) γ b
      hZ_cont hZ_pos (fun _ _ ↦ rfl) W V_lat (fun _ ↦ rfl) (fun _ ↦ rfl) hV_cont
      hc_hs_pos h_hs hg
  have hZ_P_int : Integrable (fun θ ↦ Real.exp (W θ)) volume :=
    integrable_exp_quadForm_add_tailTilt hα₀ hτ hA_lo hu hc₀ hr₀ hC hγ b hbound htail
      hη_pos hspec
  have hZ_lat_int : Integrable (fun φ : Fin d → ℝ ↦ Real.exp (-V_lat φ)) volume :=
    integrable_exp_neg_latentGaussianPotential hA hα₀ hτ hβ₀ hA_lo hA_hi hu hc₀ hr₀ hC hγ b
      hbound htail hη_pos hspec
  set Z_P : ℝ := ∫ θ, Real.exp (W θ) ∂volume
  set Z_lat : ℝ := ∫ φ, Real.exp (-V_lat φ) ∂volume
  have hZ_P_pos : 0 < Z_P := integral_exp_pos hZ_P_int
  have hZ_lat_pos : 0 < Z_lat := integral_exp_pos hZ_lat_int
  have hZ_rel : Z_P = c_hs * Z_lat := by
    have h1 := hunnorm (g := fun _ ↦ (1 : ℝ≥0∞)) measurable_const
    have hq1 (φ : Fin d → ℝ) : ∫⁻ _ : EuclideanSpace ℝ (Fin d), 1 ∂(qEucl φ) = 1 := by
      have hq_prob (j : Fin d) (t : ℝ) :
          IsProbabilityMeasure
            ((volume : Measure ℝ).tilted
              (gaussianConvolutionTilt1D (u j) a_eff (b j) τSq t)) := by
        rw [gaussianConvolutionTilt1D_def]
        exact isProbabilityMeasure_tilted_quadraticTilt_of_deriv2_tail
          (hu j) hc₀ hr₀ hC ha_eff (b j + t / τSq) (hbound j) (htail j)
      have hqEucl_prob : IsProbabilityMeasure (qEucl φ) :=
        ⟨by rw [Measure.map_apply (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).measurable
          MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
      simp
    simp only [mul_one, hq1] at h1
    rw [← ofReal_integral_eq_lintegral_ofReal hZ_P_int (.of_forall fun _ ↦ (Real.exp_pos _).le),
      ← ofReal_integral_eq_lintegral_ofReal hZ_lat_int (.of_forall fun _ ↦ (Real.exp_pos _).le),
      ← ENNReal.ofReal_mul hc_hs_pos.le] at h1
    exact (ENNReal.ofReal_eq_ofReal_iff hZ_P_pos.le (mul_nonneg hc_hs_pos.le hZ_lat_pos.le)).mp h1
  have hW_cont : Continuous W := by
    have hof : Continuous fun θ : EuclideanSpace ℝ (Fin d) ↦ θ.ofLp :=
      (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin d ↦ ℝ).continuous
    refine Continuous.add (continuous_const.mul (hof.dotProduct
      (continuous_const.matrix_mulVec hof))) ?_
    refine continuous_sum_univ _ fun j ↦ ?_
    have hj : Continuous fun θ : EuclideanSpace ℝ (Fin d) ↦ θ.ofLp j :=
      PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) j
    exact (((hu j).continuous.comp hj).add (continuous_const.mul (hj.pow 2))).add
      (continuous_const.mul hj)
  have hprod_meas :=
    measurable_prod_tilt1D_helper (fun j ↦ (hu j).continuous) a_eff b τSq hZ_cont hZ_pos
  have hinner_meas : Measurable fun φ : Fin d → ℝ ↦ ∫⁻ θ, h θ ∂(qEucl φ) := by
    rw [show (fun φ : Fin d → ℝ ↦ ∫⁻ θ, h θ ∂(qEucl φ)) = fun φ : Fin d → ℝ ↦
        ∫⁻ x : Fin d → ℝ,
          (∏ j : Fin d, ENNReal.ofReal
            (Real.exp (gaussianConvolutionTilt1D (u j) a_eff (b j) τSq (φ j) (x j)) /
              Z j (φ j))) * h (WithLp.toLp 2 x) ∂volume from funext fun φ ↦
      lintegral_qEucl_eq_helper (fun j ↦ (hu j).continuous) a_eff b τSq φ hh]
    exact (hprod_meas.mul
      ((hh.comp (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).measurable).comp
        measurable_snd)).lintegral_prod_right'
  rw [tilted_eq_withDensity_helper volume W, tilted_eq_withDensity_helper volume (fun φ ↦ -V_lat φ)]
  have hP_meas : Measurable fun θ ↦ ENNReal.ofReal (Real.exp (W θ) / Z_P) :=
    (Real.continuous_exp.comp hW_cont |>.div_const Z_P).measurable.ennreal_ofReal
  have hμ_meas : Measurable fun φ ↦ ENNReal.ofReal (Real.exp (-V_lat φ) / Z_lat) :=
    (Real.continuous_exp.comp hV_cont.neg |>.div_const Z_lat).measurable.ennreal_ofReal
  rw [MeasureTheory.lintegral_withDensity_eq_lintegral_mul _ hP_meas hh,
    MeasureTheory.lintegral_withDensity_eq_lintegral_mul _ hμ_meas hinner_meas]
  simp only [Pi.mul_apply]
  have hm_W : Measurable fun θ : EuclideanSpace ℝ (Fin d) ↦
      ENNReal.ofReal (Real.exp (W θ)) * h θ :=
    (Real.continuous_exp.comp hW_cont).measurable.ennreal_ofReal.mul hh
  have hlhs_rw :
      (∫⁻ θ : EuclideanSpace ℝ (Fin d),
          ENNReal.ofReal (Real.exp (W θ) / Z_P) * h θ ∂volume) =
        ENNReal.ofReal Z_P⁻¹ *
          ∫⁻ θ : EuclideanSpace ℝ (Fin d), ENNReal.ofReal (Real.exp (W θ)) * h θ ∂volume := by
    calc (∫⁻ θ : EuclideanSpace ℝ (Fin d),
            ENNReal.ofReal (Real.exp (W θ) / Z_P) * h θ ∂volume)
        = ∫⁻ θ : EuclideanSpace ℝ (Fin d),
            ENNReal.ofReal Z_P⁻¹ * (ENNReal.ofReal (Real.exp (W θ)) * h θ) ∂volume := by
          refine lintegral_congr_ae (.of_forall fun θ ↦ ?_)
          dsimp only
          rw [div_eq_mul_inv, mul_comm (Real.exp (W θ)) Z_P⁻¹,
            ENNReal.ofReal_mul (inv_nonneg.mpr hZ_P_pos.le), mul_assoc]
      _ = ENNReal.ofReal Z_P⁻¹ *
            ∫⁻ θ : EuclideanSpace ℝ (Fin d), ENNReal.ofReal (Real.exp (W θ)) * h θ ∂volume :=
          lintegral_const_mul _ hm_W
  have hm_V : Measurable fun φ : Fin d → ℝ ↦
      ENNReal.ofReal (Real.exp (-V_lat φ)) * ∫⁻ θ : EuclideanSpace ℝ (Fin d), h θ ∂(qEucl φ) :=
    (Real.continuous_exp.comp hV_cont.neg).measurable.ennreal_ofReal.mul hinner_meas
  have hrhs_rw :
      (∫⁻ φ : Fin d → ℝ,
          ENNReal.ofReal (Real.exp (-V_lat φ) / Z_lat) *
            (∫⁻ θ : EuclideanSpace ℝ (Fin d), h θ ∂(qEucl φ)) ∂volume) =
        ENNReal.ofReal Z_lat⁻¹ *
          ∫⁻ φ : Fin d → ℝ, ENNReal.ofReal (Real.exp (-V_lat φ)) *
            (∫⁻ θ : EuclideanSpace ℝ (Fin d), h θ ∂(qEucl φ)) ∂volume := by
    calc (∫⁻ φ : Fin d → ℝ,
            ENNReal.ofReal (Real.exp (-V_lat φ) / Z_lat) *
              (∫⁻ θ : EuclideanSpace ℝ (Fin d), h θ ∂(qEucl φ)) ∂volume)
        = ∫⁻ φ : Fin d → ℝ,
            ENNReal.ofReal Z_lat⁻¹ * (ENNReal.ofReal (Real.exp (-V_lat φ)) *
              (∫⁻ θ : EuclideanSpace ℝ (Fin d), h θ ∂(qEucl φ))) ∂volume := by
          refine lintegral_congr_ae (.of_forall fun φ ↦ ?_)
          dsimp only
          rw [div_eq_mul_inv, mul_comm (Real.exp (-V_lat φ)) Z_lat⁻¹,
            ENNReal.ofReal_mul (inv_nonneg.mpr hZ_lat_pos.le), mul_assoc]
      _ = ENNReal.ofReal Z_lat⁻¹ *
            ∫⁻ φ : Fin d → ℝ, ENNReal.ofReal (Real.exp (-V_lat φ)) *
              (∫⁻ θ : EuclideanSpace ℝ (Fin d), h θ ∂(qEucl φ)) ∂volume :=
          lintegral_const_mul _ hm_V
  rw [hlhs_rw, hrhs_rw, hunnorm hh, ← mul_assoc,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr hZ_P_pos.le)]
  congr 2
  rw [hZ_rel]
  field_simp [hc_hs_pos.ne', hZ_lat_pos.ne']

/-- Bochner-integral disintegration of a bounded continuous function under the quadratic-plus-tail
tilted measure into the latent measure on `Fin d → ℝ` and product 1D tilts. -/
theorem integral_tilted_quadForm_add_tailTilt_eq {d : ℕ}
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsHermitian)
    {α₀ τSq β₀ : ℝ} (hα₀ : 0 < α₀) (hτ : 0 < τSq) (hβ₀ : 0 < β₀)
    (hA_lo : α₀ • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ A)
    (hA_hi : A ≤ (τSq + β₀)⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ))
    {u : Fin d → ℝ → ℝ} (hu : ∀ j, ContDiff ℝ 2 (u j))
    {c₀ r₀ C γ : ℝ} (hc₀ : 0 < c₀) (hr₀ : 0 ≤ r₀) (hC : 0 ≤ C) (hγ : γ ≤ τSq⁻¹)
    (b : Fin d → ℝ) (hbound : ∀ j x, |iteratedDeriv 2 (u j) x| ≤ C)
    (htail : ∀ j x, r₀ ≤ |x| → c₀ ≤ -iteratedDeriv 2 (u j) x)
    {η : ℝ} (hη_pos : 0 < η) (hη_lt : η < 1)
    (hspec : (2 / c₀) * Real.exp (8 * r₀ ^ 2 * (c₀ + C) ^ 2 / (Real.pi * c₀)) ≤
      (1 - η) * τSq)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg_cont : Continuous g) {M_g : ℝ}
    (hg_bound : ∀ θ, |g θ| ≤ M_g) :
    ∫ θ : EuclideanSpace ℝ (Fin d), g θ ∂
      ((volume : Measure (EuclideanSpace ℝ (Fin d))).tilted
        (fun θ : EuclideanSpace ℝ (Fin d) ↦
          -(1 / 2) * (θ.ofLp ⬝ᵥ A *ᵥ θ.ofLp) +
            ∑ j : Fin d, (u j (θ.ofLp j) + (γ / 2) * (θ.ofLp j) ^ 2 + b j * θ.ofLp j))) =
    ∫ φ : Fin d → ℝ,
      (∫ θ : EuclideanSpace ℝ (Fin d), g θ ∂
        ((Measure.pi (fun j : Fin d ↦
          (volume : Measure ℝ).tilted
            (gaussianConvolutionTilt1D (u j) (τSq⁻¹ - γ) (b j) τSq (φ j)))).map
          (WithLp.toLp 2))) ∂
      ((volume : Measure (Fin d → ℝ)).tilted
        (fun φ : Fin d → ℝ ↦
          -((1 / 2) * (φ ⬝ᵥ (A⁻¹ - τSq • 1)⁻¹ *ᵥ φ) +
            ∑ j : Fin d, ((1 / (2 * τSq)) * (φ j) ^ 2 -
              Real.log (gaussianConvolutionPartition1D (u j) (τSq⁻¹ - γ) (b j) τSq (φ j)))))) := by
  have ha_eff : 0 ≤ τSq⁻¹ - γ := sub_nonneg.mpr hγ
  let Z := fun j t ↦ gaussianConvolutionPartition1D (u j) (τSq⁻¹ - γ) (b j) τSq t
  have hZ_pos (j : Fin d) (t : ℝ) : 0 < Z j t :=
    gaussianConvolutionPartition1D_pos (hu j) hc₀ hr₀ hC ha_eff (b j) hτ (hbound j) (htail j) t
  have hZ_cont (j : Fin d) : Continuous (Z j) :=
    (contDiff_gaussianConvolutionPartition1D
      (hu j) hc₀ hr₀ hC ha_eff (b j) hτ (hbound j) (htail j)).continuous
  let qEucl : (Fin d → ℝ) → Measure (EuclideanSpace ℝ (Fin d)) := fun φ ↦
    (Measure.pi (fun j : Fin d ↦
      (volume : Measure ℝ).tilted
        (gaussianConvolutionTilt1D (u j) (τSq⁻¹ - γ) (b j) τSq (φ j)))).map (WithLp.toLp 2)
  let μ : Measure (Fin d → ℝ) := (volume : Measure (Fin d → ℝ)).tilted
    (fun φ : Fin d → ℝ ↦
      -((1 / 2) * (φ ⬝ᵥ (A⁻¹ - τSq • 1)⁻¹ *ᵥ φ) +
        ∑ j : Fin d, ((1 / (2 * τSq)) * (φ j) ^ 2 - Real.log (Z j (φ j)))))
  let P : Measure (EuclideanSpace ℝ (Fin d)) :=
    (volume : Measure (EuclideanSpace ℝ (Fin d))).tilted
      (fun θ : EuclideanSpace ℝ (Fin d) ↦
        -(1 / 2) * (θ.ofLp ⬝ᵥ A *ᵥ θ.ofLp) +
          ∑ j : Fin d, (u j (θ.ofLp j) + (γ / 2) * (θ.ofLp j) ^ 2 + b j * θ.ofLp j))
  have hμ_prob : IsProbabilityMeasure μ :=
    isProbabilityMeasure_tilted (integrable_exp_neg_latentGaussianPotential
      hA hα₀ hτ hβ₀ hA_lo hA_hi hu hc₀ hr₀ hC hγ b hbound htail hη_pos hspec)
  have hq_prob (j : Fin d) (t : ℝ) :
      IsProbabilityMeasure
        ((volume : Measure ℝ).tilted
          (gaussianConvolutionTilt1D (u j) (τSq⁻¹ - γ) (b j) τSq t)) := by
    rw [gaussianConvolutionTilt1D_def]
    exact isProbabilityMeasure_tilted_quadraticTilt_of_deriv2_tail
      (hu j) hc₀ hr₀ hC ha_eff (b j + t / τSq) (hbound j) (htail j)
  have hqEucl_prob (φ : Fin d → ℝ) : IsProbabilityMeasure (qEucl φ) :=
    ⟨by rw [Measure.map_apply (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).measurable
      MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hqEucl_univ (φ : Fin d → ℝ) : (qEucl φ) Set.univ = 1 :=
    @measure_univ _ _ (qEucl φ) (hqEucl_prob φ)
  have hP_univ : P Set.univ = 1 := by
    have h1 := lintegral_tilted_quadForm_add_tailTilt_eq hA hα₀ hτ hβ₀ hA_lo hA_hi hu
      hc₀ hr₀ hC hγ b hbound htail hη_pos hη_lt hspec (h := fun _ ↦ (1 : ℝ≥0∞)) measurable_const
    simp only [lintegral_const, one_mul] at h1
    change P Set.univ = ∫⁻ φ : Fin d → ℝ, (qEucl φ) Set.univ ∂μ at h1
    have hrhs : (∫⁻ φ : Fin d → ℝ, (qEucl φ) Set.univ ∂μ) = 1 := by
      simp_rw [hqEucl_univ]
      rw [lintegral_const, one_mul]
      exact @measure_univ _ _ μ hμ_prob
    exact h1.trans hrhs
  have hP_prob : IsProbabilityMeasure P := ⟨hP_univ⟩
  have hg_P : Integrable g P :=
    Integrable.of_bound hg_cont.aestronglyMeasurable M_g
      (.of_forall fun θ ↦ by simpa only [Real.norm_eq_abs] using hg_bound θ)
  have hg_q (φ : Fin d → ℝ) : Integrable g (qEucl φ) :=
    Integrable.of_bound hg_cont.aestronglyMeasurable M_g
      (.of_forall fun θ ↦ by simpa only [Real.norm_eq_abs] using hg_bound θ)
  have hg_pos_meas : Measurable (fun θ : EuclideanSpace ℝ (Fin d) ↦ ENNReal.ofReal (g θ)) :=
    hg_cont.measurable.ennreal_ofReal
  have hg_neg_meas : Measurable (fun θ : EuclideanSpace ℝ (Fin d) ↦ ENNReal.ofReal (-g θ)) :=
    hg_cont.neg.measurable.ennreal_ofReal
  have hpos_eq := lintegral_tilted_quadForm_add_tailTilt_eq hA hα₀ hτ hβ₀ hA_lo hA_hi hu
    hc₀ hr₀ hC hγ b hbound htail hη_pos hη_lt hspec hg_pos_meas
  have hneg_eq := lintegral_tilted_quadForm_add_tailTilt_eq hA hα₀ hτ hβ₀ hA_lo hA_hi hu
    hc₀ hr₀ hC hγ b hbound htail hη_pos hη_lt hspec hg_neg_meas
  have hsplit (φ : Fin d → ℝ) :
      ∫ θ, g θ ∂(qEucl φ) =
        (∫⁻ θ, ENNReal.ofReal (g θ) ∂(qEucl φ)).toReal -
          (∫⁻ θ, ENNReal.ofReal (-g θ) ∂(qEucl φ)).toReal :=
    integral_eq_lintegral_pos_part_sub_lintegral_neg_part (hg_q φ)
  have hbound_pos (φ : Fin d → ℝ) :
      ∫⁻ θ, ENNReal.ofReal (g θ) ∂(qEucl φ) ≤ ENNReal.ofReal (max M_g 0) := by
    calc ∫⁻ θ, ENNReal.ofReal (g θ) ∂(qEucl φ)
        ≤ ∫⁻ _, ENNReal.ofReal (max M_g 0) ∂(qEucl φ) :=
          lintegral_mono fun θ ↦ ENNReal.ofReal_le_ofReal
            ((le_abs_self (g θ)).trans (hg_bound θ) |>.trans (le_max_left _ _))
      _ = ENNReal.ofReal (max M_g 0) := by
          rw [lintegral_const, hqEucl_univ φ, mul_one]
  have hbound_neg (φ : Fin d → ℝ) :
      ∫⁻ θ, ENNReal.ofReal (-g θ) ∂(qEucl φ) ≤ ENNReal.ofReal (max M_g 0) := by
    calc ∫⁻ θ, ENNReal.ofReal (-g θ) ∂(qEucl φ)
        ≤ ∫⁻ _, ENNReal.ofReal (max M_g 0) ∂(qEucl φ) :=
          lintegral_mono fun θ ↦ ENNReal.ofReal_le_ofReal
            ((neg_le_abs (g θ)).trans (hg_bound θ) |>.trans (le_max_left _ _))
      _ = ENNReal.ofReal (max M_g 0) := by
          rw [lintegral_const, hqEucl_univ φ, mul_one]
  have hprod_meas :=
    measurable_prod_tilt1D_helper (fun j ↦ (hu j).continuous) (τSq⁻¹ - γ) b τSq hZ_cont hZ_pos
  have hmeas_lintegral {k : EuclideanSpace ℝ (Fin d) → ℝ≥0∞} (hk : Measurable k) :
      Measurable fun φ : Fin d → ℝ ↦ ∫⁻ θ, k θ ∂(qEucl φ) := by
    rw [show (fun φ : Fin d → ℝ ↦ ∫⁻ θ, k θ ∂(qEucl φ)) = fun φ : Fin d → ℝ ↦
        ∫⁻ x : Fin d → ℝ,
          (∏ j : Fin d, ENNReal.ofReal
            (Real.exp (gaussianConvolutionTilt1D (u j) (τSq⁻¹ - γ) (b j) τSq (φ j) (x j)) /
              Z j (φ j))) * k (WithLp.toLp 2 x) ∂volume from funext fun φ ↦
      lintegral_qEucl_eq_helper (fun j ↦ (hu j).continuous) (τSq⁻¹ - γ) b τSq φ hk]
    exact (hprod_meas.mul
      ((hk.comp (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).measurable).comp
        measurable_snd)).lintegral_prod_right'
  have hint_pos :
      Integrable (fun φ : Fin d → ℝ ↦ (∫⁻ θ, ENNReal.ofReal (g θ) ∂(qEucl φ)).toReal) μ :=
    Integrable.of_bound
      (hmeas_lintegral hg_pos_meas).ennreal_toReal.aestronglyMeasurable
      (max M_g 0) (.of_forall fun φ ↦ by
        rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
        exact (ENNReal.toReal_le_of_le_ofReal (le_max_right _ _) (hbound_pos φ)))
  have hint_neg :
      Integrable (fun φ : Fin d → ℝ ↦ (∫⁻ θ, ENNReal.ofReal (-g θ) ∂(qEucl φ)).toReal) μ :=
    Integrable.of_bound
      (hmeas_lintegral hg_neg_meas).ennreal_toReal.aestronglyMeasurable
      (max M_g 0) (.of_forall fun φ ↦ by
        rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
        exact (ENNReal.toReal_le_of_le_ofReal (le_max_right _ _) (hbound_neg φ)))
  change ∫ θ, g θ ∂P = ∫ φ, (∫ θ, g θ ∂(qEucl φ)) ∂μ
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hg_P,
    funext hsplit, integral_sub hint_pos hint_neg,
    integral_toReal (hmeas_lintegral hg_pos_meas).aemeasurable
      (.of_forall fun φ ↦ (hbound_pos φ).trans_lt ENNReal.ofReal_lt_top),
    integral_toReal (hmeas_lintegral hg_neg_meas).aemeasurable
      (.of_forall fun φ ↦ (hbound_neg φ).trans_lt ENNReal.ofReal_lt_top)]
  exact congrArg₂ (· - ·) (congrArg ENNReal.toReal hpos_eq) (congrArg ENNReal.toReal hneg_eq)

end LatentDisintegration

end MeasureTheory.Measure
