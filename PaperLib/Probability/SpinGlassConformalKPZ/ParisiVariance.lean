module

public import PaperLib.Probability.SpinGlassConformalKPZ.ParisiGenericContinuity

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Variance Derivative and Lipschitz Stability of the Parisi Step Operator

Establishes:
1. Exact variance-derivative identity `hasDerivAt_parisiStepOp_var_pos` for `v₀ > 0` via
   dominated differentiation under the Gaussian integral and Gaussian integration by parts.
2. Right-continuity at `v = 0+` and full `HasDerivWithinAt` on `Set.Ici 0`
   (`hasDerivWithinAt_parisiStepOp_var`) via the Mean Value Theorem.
3. Uniform `1 / 2`-Lipschitz bound `abs_parisiStepOp_var_sub_le` in the variance parameter `v ≥ 0`.
-/

@[expose] public section

open Filter Finset MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

section ParisiStepVarianceDerivative

private lemma hasDerivAt_shift_var {f : ℝ → ℝ} {y : ℝ} (hf : DifferentiableAt ℝ f y) :
    ∀ {x₀ z v₀ : ℝ}, y = x₀ + z * Real.sqrt v₀ → 0 < v₀ →
      HasDerivAt (fun v ↦ f (x₀ + z * Real.sqrt v))
        (deriv f (x₀ + z * Real.sqrt v₀) * (z * (2 * Real.sqrt v₀)⁻¹)) v₀ := by
  intro x₀ z v₀ hy hv₀
  subst hy
  have hsq : HasDerivAt (fun v ↦ x₀ + z * Real.sqrt v) (z * (2 * Real.sqrt v₀)⁻¹) v₀ := by
    have h0 := ((Real.hasDerivAt_sqrt hv₀.ne').const_mul z).const_add x₀
    rwa [one_div] at h0
  exact hf.hasDerivAt.comp v₀ hsq

private lemma exp_shift_bound {α : ℝ} (hα0 : 0 ≤ α) {f : ℝ → ℝ}
    (hf_lip : ∀ x y, |f x - f y| ≤ |x - y|) (x₀ : ℝ) {v : ℝ} (hv1 : v ≤ 1) (z : ℝ) :
    Real.exp (α * f (x₀ + z * Real.sqrt v)) ≤ Real.exp (α * |f x₀|) * Real.exp (α * |z|) := by
  rw [← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have hd := hf_lip (x₀ + z * Real.sqrt v) x₀
  rw [add_sub_cancel_left, abs_mul, abs_of_nonneg (Real.sqrt_nonneg v)] at hd
  have hsq : Real.sqrt v ≤ 1 := Real.sqrt_le_one.mpr hv1
  have h1 : f (x₀ + z * Real.sqrt v) ≤ |f x₀| + |z| := by
    have h2 : f (x₀ + z * Real.sqrt v) - f x₀ ≤ |z| :=
      (le_abs_self _).trans (hd.trans (mul_le_of_le_one_right (abs_nonneg z) hsq))
    linarith [le_abs_self (f x₀)]
  nlinarith [hα0]

/-- Exact derivative of `v ↦ parisiStepOp α v f x₀` at `v₀ > 0`. -/
theorem hasDerivAt_parisiStepOp_var_pos {α M : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    {f : ℝ → ℝ} (hf : HasParisiBounds M f) {v₀ : ℝ} (hv₀ : 0 < v₀) (x₀ : ℝ) :
    HasDerivAt (fun v ↦ parisiStepOp α v f x₀)
      ((1 / 2 : ℝ) * (deriv (deriv (parisiStepOp α v₀ f)) x₀ +
        α * (deriv (parisiStepOp α v₀ f) x₀) ^ 2)) v₀ := by
  rw [parisiStepOp_pde_identity (v := v₀) hα0 hf x₀]
  let γ : Measure ℝ := gaussianReal 0 1
  have hf_lip := hf.lipschitz_one
  have hf1_diff : Differentiable ℝ f := hf.contDiff.differentiable (by decide)
  have hf2_cd : ContDiff ℝ 2 (deriv f) := (contDiff_succ_iff_deriv (n := 2)).mp hf.contDiff |>.2.2
  have hf1_cont : Continuous (deriv f) := hf2_cd.continuous
  have hf3_cd : ContDiff ℝ 1 (deriv (deriv f)) :=
    (contDiff_succ_iff_deriv (n := 1)).mp hf2_cd |>.2.2
  have hf2_diff : Differentiable ℝ (deriv f) := hf2_cd.differentiable (by decide)
  have hf2_cont : Continuous (deriv (deriv f)) := hf3_cd.continuous
  have hf2_bd : ∀ y, |deriv (deriv f) y| ≤ 1 := fun y ↦ by
    rw [abs_of_nonneg (hf.deriv2_nonneg y)]
    linarith [hf.deriv2_le_one_sub_sq y, sq_nonneg (deriv f y)]
  have hsqrt0 : Real.sqrt v₀ ≠ 0 := (Real.sqrt_pos.mpr hv₀).ne'
  rcases eq_or_lt_of_le hα0 with rfl | hαpos
  · have h_eq : (fun v ↦ parisiStepOp 0 v f x₀) =
        fun v ↦ ∫ z, f (x₀ + z * Real.sqrt v) ∂γ := by
      ext v; simp [parisiStepOp_def]; rfl
    rw [h_eq, parisiTiltExpect_zero_alpha]
    let F : ℝ → ℝ → ℝ := fun v z ↦ f (x₀ + z * Real.sqrt v)
    let F' : ℝ → ℝ → ℝ := fun v z ↦
      deriv f (x₀ + z * Real.sqrt v) * (z * (2 * Real.sqrt v)⁻¹)
    let K : ℝ := (2 * Real.sqrt (v₀ / 2))⁻¹
    have hF_meas : ∀ᶠ v in 𝓝 v₀, AEStronglyMeasurable (F v) γ :=
      Eventually.of_forall fun v ↦ (hf1_diff.continuous.comp
        (continuous_const.add (continuous_id.mul continuous_const))).aestronglyMeasurable
    have hF_int : Integrable (F v₀) γ := by
      have hdom : Integrable (fun z : ℝ ↦ |f x₀| + |z| * Real.sqrt v₀) γ :=
        (integrable_const _).add ((TauCeti.Probability.integrable_abs_gaussianReal 0 1).mul_const _)
      refine hdom.mono' ((hf1_diff.continuous.comp
        (continuous_const.add (continuous_id.mul continuous_const))).aestronglyMeasurable)
        (ae_of_all _ fun z ↦ ?_)
      rw [Real.norm_eq_abs]
      have hd := hf_lip (x₀ + z * Real.sqrt v₀) x₀
      rw [add_sub_cancel_left, abs_mul, abs_of_nonneg (Real.sqrt_nonneg v₀)] at hd
      have h1 : f (x₀ + z * Real.sqrt v₀) - f x₀ ≤ |z| * Real.sqrt v₀ := (le_abs_self _).trans hd
      have h2 : f x₀ - f (x₀ + z * Real.sqrt v₀) ≤ |z| * Real.sqrt v₀ := by
        rw [← neg_sub]; exact (neg_le_abs _).trans hd
      rw [abs_le]
      constructor <;> linarith [abs_nonneg (f x₀), le_abs_self (f x₀), neg_le_abs (f x₀)]
    have hF'_meas : AEStronglyMeasurable (F' v₀) γ :=
      ((hf1_cont.comp (continuous_const.add (continuous_id.mul continuous_const))).mul
        (continuous_id.mul continuous_const)).aestronglyMeasurable
    have hs : Metric.ball v₀ (v₀ / 2) ∈ 𝓝 v₀ := Metric.ball_mem_nhds v₀ (half_pos hv₀)
    have hF'_bd_pt : ∀ z, ∀ v ∈ Metric.ball v₀ (v₀ / 2), ‖F' v z‖ ≤ K * |z| := by
      intro z v hv
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hv
      have hv_pos : v₀ / 2 < v := by linarith
      have hsq_le : Real.sqrt (v₀ / 2) ≤ Real.sqrt v := Real.sqrt_le_sqrt hv_pos.le
      have hsq_pos : 0 < Real.sqrt (v₀ / 2) := Real.sqrt_pos.mpr (half_pos hv₀)
      have hinv_le : (2 * Real.sqrt v)⁻¹ ≤ K := inv_anti₀ (by positivity) (by nlinarith)
      have hinv_nn : 0 ≤ (2 * Real.sqrt v)⁻¹ :=
        inv_nonneg.mpr (mul_nonneg zero_le_two (Real.sqrt_nonneg v))
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hinv_nn]
      calc |deriv f (x₀ + z * Real.sqrt v)| * (|z| * (2 * Real.sqrt v)⁻¹)
          ≤ 1 * (|z| * K) := by gcongr; exact hf.abs_deriv_le_one _
        _ = K * |z| := by ring
    have hF'_bd : ∀ᵐ z ∂γ, ∀ v ∈ Metric.ball v₀ (v₀ / 2), ‖F' v z‖ ≤ K * |z| :=
      ae_of_all _ hF'_bd_pt
    have hbound_int : Integrable (fun z : ℝ ↦ K * |z|) γ :=
      (TauCeti.Probability.integrable_abs_gaussianReal 0 1).const_mul K
    have hdiff : ∀ᵐ z ∂γ, ∀ v ∈ Metric.ball v₀ (v₀ / 2), HasDerivAt (F · z) (F' v z) v := by
      refine ae_of_all _ fun z v hv ↦ ?_
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hv
      exact hasDerivAt_shift_var (hf1_diff (x₀ + z * Real.sqrt v)) rfl (by linarith)
    have hd_int := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      hs hF_meas hF_int hF'_meas hF'_bd hbound_int hdiff).2
    let φ : ℝ → ℝ := fun z ↦ deriv f (x₀ + z * Real.sqrt v₀) * (2 * Real.sqrt v₀)⁻¹
    have hφ_diff : Differentiable ℝ φ :=
      (hf2_diff.comp (differentiable_const x₀ |>.add
        (differentiable_id.mul_const (Real.sqrt v₀)))).mul_const _
    have hφ_deriv : ∀ z, deriv φ z =
        (1 / 2 : ℝ) * deriv (deriv f) (x₀ + z * Real.sqrt v₀) := fun z ↦ by
      have hu : HasDerivAt (fun w ↦ x₀ + w * Real.sqrt v₀) (Real.sqrt v₀) z :=
        (((hasDerivAt_id z).mul_const (Real.sqrt v₀)).const_add x₀).congr_deriv (by ring)
      have hcomp : HasDerivAt φ
          (deriv (deriv f) (x₀ + z * Real.sqrt v₀) * Real.sqrt v₀ * (2 * Real.sqrt v₀)⁻¹) z :=
        ((hf2_diff _).hasDerivAt.comp z hu).mul_const (2 * Real.sqrt v₀)⁻¹
      rw [hcomp.deriv]
      field_simp [hsqrt0]
    have hxφ_int : Integrable (fun z ↦ z * φ z) γ := by
      have h_eq : (fun z ↦ z * φ z) = F' v₀ := funext fun z ↦ by dsimp only [φ, F']; ring
      rw [h_eq]
      exact hbound_int.mono' hF'_meas (ae_of_all _ fun z ↦
        hF'_bd_pt z v₀ (Metric.mem_ball_self (half_pos hv₀)))
    have hdφ_int : Integrable (deriv φ) γ := by
      have h_eq : deriv φ = fun z ↦ (1 / 2 : ℝ) * deriv (deriv f) (x₀ + z * Real.sqrt v₀) :=
        funext hφ_deriv
      rw [h_eq]
      exact (integrable_const (1 / 2 : ℝ)).mono'
        ((continuous_const.mul (hf2_cont.comp (continuous_const.add
          (continuous_id.mul continuous_const)))).aestronglyMeasurable)
        (ae_of_all _ fun z ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
          calc (1 / 2 : ℝ) * |deriv (deriv f) (x₀ + z * Real.sqrt v₀)|
              ≤ (1 / 2 : ℝ) * 1 := by gcongr; exact hf2_bd _
            _ = 1 / 2 := mul_one _)
    have hibp := TauCeti.Probability.integral_mul_eq_integral_deriv_gaussianReal φ hφ_diff
      hxφ_int hdφ_int
    have h_rew : (∫ z, F' v₀ z ∂γ) = ∫ z, z * φ z ∂γ :=
      integral_congr_ae (ae_of_all _ fun z ↦ by dsimp only [F', φ]; ring)
    have h_res : (∫ z, deriv φ z ∂γ) =
        (1 / 2 : ℝ) * ∫ z, deriv (deriv f) (x₀ + z * Real.sqrt v₀) +
          0 * (deriv f (x₀ + z * Real.sqrt v₀)) ^ 2 ∂γ := by
      simp_rw [hφ_deriv, zero_mul, add_zero, integral_const_mul]
    rw [h_rew, hibp, h_res] at hd_int
    exact hd_int
  · have h_eq : (fun v ↦ parisiStepOp α v f x₀) =
        fun v ↦ α⁻¹ * Real.log (parisiTiltZ α v f x₀) :=
      funext fun v ↦ parisiStepOp_eq_log_tiltZ hαpos v f x₀
    rw [h_eq]
    let F : ℝ → ℝ → ℝ := fun v z ↦ Real.exp (α * f (x₀ + z * Real.sqrt v))
    let F' : ℝ → ℝ → ℝ := fun v z ↦
      Real.exp (α * f (x₀ + z * Real.sqrt v)) *
        (α * (deriv f (x₀ + z * Real.sqrt v) * (z * (2 * Real.sqrt v)⁻¹)))
    let c : ℝ := α * Real.sqrt (2 * v₀)
    let K : ℝ := α * (2 * Real.sqrt (v₀ / 2))⁻¹ * Real.exp (α * f x₀)
    have hF_meas : ∀ᶠ v in 𝓝 v₀, AEStronglyMeasurable (F v) γ :=
      Eventually.of_forall fun v ↦ (integrable_exp_alpha_step hf_lip x₀
        (α := α) (v := v)).aestronglyMeasurable
    have hF_int : Integrable (F v₀) γ := integrable_exp_alpha_step hf_lip x₀ (α := α) (v := v₀)
    have hF'_meas : AEStronglyMeasurable (F' v₀) γ :=
      ((integrable_exp_alpha_step hf_lip x₀ (α := α) (v := v₀)).aestronglyMeasurable.mul
        (continuous_const.mul ((hf1_cont.comp (continuous_const.add
          (continuous_id.mul continuous_const))).mul
          (continuous_id.mul continuous_const))).aestronglyMeasurable)
    have hs : Metric.ball v₀ (v₀ / 2) ∈ 𝓝 v₀ := Metric.ball_mem_nhds v₀ (half_pos hv₀)
    have hF'_bd_pt : ∀ z, ∀ v ∈ Metric.ball v₀ (v₀ / 2),
        ‖F' v z‖ ≤ K * (Real.exp (c * |z|) * |z| ^ 1) := by
      intro z v hv
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hv
      have hv_pos : v₀ / 2 < v := by linarith
      have hv_ub : v < 2 * v₀ := by linarith
      have hsq_lb : Real.sqrt (v₀ / 2) ≤ Real.sqrt v := Real.sqrt_le_sqrt hv_pos.le
      have hsq_ub : Real.sqrt v ≤ Real.sqrt (2 * v₀) := Real.sqrt_le_sqrt hv_ub.le
      have hsq_pos : 0 < Real.sqrt (v₀ / 2) := Real.sqrt_pos.mpr (half_pos hv₀)
      have hinv_le : (2 * Real.sqrt v)⁻¹ ≤ (2 * Real.sqrt (v₀ / 2))⁻¹ :=
        inv_anti₀ (by positivity) (by nlinarith)
      have hinv_nn : 0 ≤ (2 * Real.sqrt v)⁻¹ :=
        inv_nonneg.mpr (mul_nonneg zero_le_two (Real.sqrt_nonneg v))
      have hf_ub : α * f (x₀ + z * Real.sqrt v) ≤ α * f x₀ + c * |z| := by
        have hd := hf_lip (x₀ + z * Real.sqrt v) x₀
        rw [add_sub_cancel_left, abs_mul, abs_of_nonneg (Real.sqrt_nonneg v)] at hd
        have h1 : f (x₀ + z * Real.sqrt v) - f x₀ ≤ |z| * Real.sqrt (2 * v₀) :=
          (le_abs_self _).trans (hd.trans (mul_le_mul_of_nonneg_left hsq_ub (abs_nonneg z)))
        nlinarith [hαpos]
      have hexp_le : Real.exp (α * f (x₀ + z * Real.sqrt v)) ≤
          Real.exp (α * f x₀) * Real.exp (c * |z|) := by
        rw [← Real.exp_add]; exact Real.exp_le_exp.mpr hf_ub
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), abs_mul, abs_mul,
        abs_of_nonneg hαpos.le, abs_mul, abs_of_nonneg hinv_nn, pow_one]
      calc Real.exp (α * f (x₀ + z * Real.sqrt v)) *
              (α * (|deriv f (x₀ + z * Real.sqrt v)| * (|z| * (2 * Real.sqrt v)⁻¹)))
          ≤ (Real.exp (α * f x₀) * Real.exp (c * |z|)) *
              (α * (1 * (|z| * (2 * Real.sqrt (v₀ / 2))⁻¹))) := by
            gcongr; exact hf.abs_deriv_le_one _
        _ = K * (Real.exp (c * |z|) * |z|) := by dsimp only [K]; ring
    have hF'_bd : ∀ᵐ z ∂γ, ∀ v ∈ Metric.ball v₀ (v₀ / 2),
        ‖F' v z‖ ≤ K * (Real.exp (c * |z|) * |z| ^ 1) := ae_of_all _ hF'_bd_pt
    have hbound_int : Integrable (fun z : ℝ ↦ K * (Real.exp (c * |z|) * |z| ^ 1)) γ :=
      (integrable_exp_mul_abs_mul_pow_gaussianReal c 1).const_mul K
    have hdiff : ∀ᵐ z ∂γ, ∀ v ∈ Metric.ball v₀ (v₀ / 2), HasDerivAt (F · z) (F' v z) v := by
      refine ae_of_all _ fun z v hv ↦ ?_
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hv
      have h1 := ((hasDerivAt_shift_var (hf1_diff (x₀ + z * Real.sqrt v)) rfl
        (by linarith)).const_mul α).exp
      exact h1.congr_deriv (by dsimp only [F'])
    have hd_Z := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      hs hF_meas hF_int hF'_meas hF'_bd hbound_int hdiff).2
    let φ : ℝ → ℝ := fun z ↦
      Real.exp (α * f (x₀ + z * Real.sqrt v₀)) * α *
        deriv f (x₀ + z * Real.sqrt v₀) * (2 * Real.sqrt v₀)⁻¹
    have hφ_diff : Differentiable ℝ φ := by
      have hu : Differentiable ℝ (fun z ↦ x₀ + z * Real.sqrt v₀) :=
        (differentiable_const x₀).add (differentiable_id.mul_const (Real.sqrt v₀))
      exact (((((hf1_diff.comp hu).const_mul α).exp).mul_const α).mul
        (hf2_diff.comp hu)).mul_const _
    have hφ_deriv : ∀ z, deriv φ z =
        (1 / 2 : ℝ) * α * (Real.exp (α * f (x₀ + z * Real.sqrt v₀)) *
          (deriv (deriv f) (x₀ + z * Real.sqrt v₀) +
            α * (deriv f (x₀ + z * Real.sqrt v₀)) ^ 2)) := fun z ↦ by
      have hu : HasDerivAt (fun w ↦ x₀ + w * Real.sqrt v₀) (Real.sqrt v₀) z :=
        (((hasDerivAt_id z).mul_const (Real.sqrt v₀)).const_add x₀).congr_deriv (by ring)
      have h_exp : HasDerivAt (fun w ↦ Real.exp (α * f (x₀ + w * Real.sqrt v₀)))
          (Real.exp (α * f (x₀ + z * Real.sqrt v₀)) *
            (α * (deriv f (x₀ + z * Real.sqrt v₀) * Real.sqrt v₀))) z :=
        (((hf1_diff _).hasDerivAt.comp z hu).const_mul α).exp
      have h_d1 : HasDerivAt (fun w ↦ deriv f (x₀ + w * Real.sqrt v₀))
          (deriv (deriv f) (x₀ + z * Real.sqrt v₀) * Real.sqrt v₀) z :=
        (hf2_diff _).hasDerivAt.comp z hu
      have hcomp : HasDerivAt φ
          ((Real.exp (α * f (x₀ + z * Real.sqrt v₀)) *
              (α * (deriv f (x₀ + z * Real.sqrt v₀) * Real.sqrt v₀)) * α *
                deriv f (x₀ + z * Real.sqrt v₀) +
            Real.exp (α * f (x₀ + z * Real.sqrt v₀)) * α *
              (deriv (deriv f) (x₀ + z * Real.sqrt v₀) * Real.sqrt v₀)) *
            (2 * Real.sqrt v₀)⁻¹) z :=
        (((h_exp.mul_const α).mul h_d1).mul_const (2 * Real.sqrt v₀)⁻¹)
      rw [hcomp.deriv]
      field_simp [hsqrt0]
      ring
    have hxφ_int : Integrable (fun z ↦ z * φ z) γ := by
      have h_eq : (fun z ↦ z * φ z) = F' v₀ := funext fun z ↦ by dsimp only [φ, F']; ring
      rw [h_eq]
      exact hbound_int.mono' hF'_meas (ae_of_all _ fun z ↦
        hF'_bd_pt z v₀ (Metric.mem_ball_self (half_pos hv₀)))
    have hdφ_int : Integrable (deriv φ) γ := by
      have h_eq : deriv φ = fun z ↦ (1 / 2 : ℝ) * α *
          (Real.exp (α * f (x₀ + z * Real.sqrt v₀)) *
            (deriv (deriv f) (x₀ + z * Real.sqrt v₀) +
              α * (deriv f (x₀ + z * Real.sqrt v₀)) ^ 2)) := funext hφ_deriv
      rw [h_eq]
      have hm : AEStronglyMeasurable (fun z ↦ deriv (deriv f) (x₀ + z * Real.sqrt v₀) +
          α * (deriv f (x₀ + z * Real.sqrt v₀)) ^ 2) γ :=
        ((hf2_cont.comp (continuous_const.add (continuous_id.mul continuous_const))).add
          (continuous_const.mul ((hf1_cont.comp (continuous_const.add
            (continuous_id.mul continuous_const))).pow 2))).aestronglyMeasurable
      have hint_base := integrable_exp_alpha_step_mul_pow (α := α) (v := v₀) hf_lip x₀ hm
        (C := 2) (k := 0) fun z ↦ by
          simp only [pow_zero]
          have h1 := hf2_bd (x₀ + z * Real.sqrt v₀)
          have h2 : |deriv f (x₀ + z * Real.sqrt v₀)| ^ 2 ≤ 1 := by
            nlinarith [hf.abs_deriv_le_one (x₀ + z * Real.sqrt v₀),
              abs_nonneg (deriv f (x₀ + z * Real.sqrt v₀))]
          have h3 : |deriv (deriv f) (x₀ + z * Real.sqrt v₀) +
              α * (deriv f (x₀ + z * Real.sqrt v₀)) ^ 2| ≤ 1 + α :=
            (abs_add_le _ _).trans (by
              rw [abs_mul, abs_of_nonneg hαpos.le, abs_pow]
              nlinarith [h1, h2, hαpos])
          linarith [hα1]
      exact hint_base.const_mul ((1 / 2 : ℝ) * α)
    have hibp := TauCeti.Probability.integral_mul_eq_integral_deriv_gaussianReal φ hφ_diff
      hxφ_int hdφ_int
    have h_rew : (∫ z, F' v₀ z ∂γ) = ∫ z, z * φ z ∂γ :=
      integral_congr_ae (ae_of_all _ fun z ↦ by dsimp only [F', φ]; ring)
    have h_res : (∫ z, deriv φ z ∂γ) = (1 / 2 : ℝ) * α *
        ∫ z, Real.exp (α * f (x₀ + z * Real.sqrt v₀)) *
          (deriv (deriv f) (x₀ + z * Real.sqrt v₀) +
            α * (deriv f (x₀ + z * Real.sqrt v₀)) ^ 2) ∂γ := by
      simp_rw [hφ_deriv, integral_const_mul]
    rw [h_rew, hibp, h_res] at hd_Z
    have h_parisiTiltZ_eq : parisiTiltZ α v₀ f x₀ = ∫ z, F v₀ z ∂γ := by
      rw [parisiTiltZ_def]
    have hZ_ne : (∫ z, F v₀ z ∂γ) ≠ 0 :=
      h_parisiTiltZ_eq ▸ (parisiTiltZ_pos hf_lip x₀).ne'
    have hlog := (hd_Z.log hZ_ne).const_mul α⁻¹
    have hderiv_eq : α⁻¹ * ((1 / 2 : ℝ) * α *
        (∫ z, Real.exp (α * f (x₀ + z * Real.sqrt v₀)) *
          (deriv (deriv f) (x₀ + z * Real.sqrt v₀) +
            α * (deriv f (x₀ + z * Real.sqrt v₀)) ^ 2) ∂γ) / ∫ z, F v₀ z ∂γ) =
        (1 / 2 : ℝ) * parisiTiltExpect α v₀ f x₀ (fun z ↦
          deriv (deriv f) (x₀ + z * Real.sqrt v₀) +
            α * (deriv f (x₀ + z * Real.sqrt v₀)) ^ 2) := by
      rw [parisiTiltExpect_def, ← h_parisiTiltZ_eq]
      field_simp [hαpos.ne']
      congr 1
      exact integral_congr_ae (ae_of_all _ fun z ↦ by simp only [mul_comm z (Real.sqrt v₀)])
    exact hlog.congr_deriv hderiv_eq

private lemma continuousWithinAt_parisiTiltZ_zero {α M : ℝ} (hα0 : 0 ≤ α)
    {f : ℝ → ℝ} (hf : HasParisiBounds M f) (x₀ : ℝ) :
    ContinuousWithinAt (fun v ↦ parisiTiltZ α v f x₀) (Set.Ici 0) 0 := by
  let γ : Measure ℝ := gaussianReal 0 1
  have hf_lip := hf.lipschitz_one
  have hf_cont : Continuous f := hf.contDiff.continuous
  have h_eq : (fun v ↦ parisiTiltZ α v f x₀) =
      fun v ↦ ∫ z, Real.exp (α * f (x₀ + z * Real.sqrt v)) ∂γ := by
    ext v; rw [parisiTiltZ_def]
  rw [h_eq]
  refine tendsto_integral_filter_of_dominated_convergence
    (fun z : ℝ ↦ Real.exp (α * |f x₀|) * Real.exp (α * |z|))
    (Eventually.of_forall fun v ↦
      (integrable_exp_alpha_step hf_lip x₀ (α := α) (v := v)).aestronglyMeasurable)
    (eventually_nhdsWithin_of_eventually_nhds (eventually_of_mem (Iic_mem_nhds one_pos)
      fun v hv ↦ ae_of_all _ fun z ↦ ?_))
    ((integrable_exp_mul_abs_gaussianReal α).const_mul _)
    (ae_of_all _ fun z ↦ ?_)
  · rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact exp_shift_bound hα0 hf_lip x₀ hv z
  · refine (Real.continuous_exp.comp (continuous_const.mul (hf_cont.comp
      (continuous_const.add (continuous_const.mul Real.continuous_sqrt))))).continuousWithinAt

private lemma continuousWithinAt_parisiStepOp_var_zero {α M : ℝ} (hα0 : 0 ≤ α)
    {f : ℝ → ℝ} (hf : HasParisiBounds M f) (x₀ : ℝ) :
    ContinuousWithinAt (fun v ↦ parisiStepOp α v f x₀) (Set.Ici 0) 0 := by
  rcases eq_or_lt_of_le hα0 with rfl | hαpos
  · have h_eq : (fun v ↦ parisiStepOp 0 v f x₀) =
        fun v ↦ ∫ z, f (x₀ + z * Real.sqrt v) ∂gaussianReal 0 1 := by
      ext v; simp [parisiStepOp_def]
    rw [h_eq]
    have hf_cont : Continuous f := hf.contDiff.continuous
    refine tendsto_integral_filter_of_dominated_convergence
      (fun z : ℝ ↦ |f x₀| + |z|)
      (Eventually.of_forall fun v ↦ (hf_cont.comp (continuous_const.add
        (continuous_id.mul continuous_const))).aestronglyMeasurable)
      (eventually_nhdsWithin_of_eventually_nhds (eventually_of_mem (Iic_mem_nhds one_pos)
        fun v hv ↦ ae_of_all _ fun z ↦ ?_))
      ((integrable_const _).add (TauCeti.Probability.integrable_abs_gaussianReal 0 1))
      (ae_of_all _ fun z ↦ (hf_cont.comp (continuous_const.add
        (continuous_const.mul Real.continuous_sqrt))).continuousWithinAt)
    rw [Real.norm_eq_abs]
    have hd := hf.lipschitz_one (x₀ + z * Real.sqrt v) x₀
    rw [add_sub_cancel_left, abs_mul, abs_of_nonneg (Real.sqrt_nonneg v)] at hd
    have hsq : Real.sqrt v ≤ 1 := Real.sqrt_le_one.mpr hv
    have hbd : |f (x₀ + z * Real.sqrt v) - f x₀| ≤ |z| :=
      hd.trans (mul_le_of_le_one_right (abs_nonneg z) hsq)
    have h1 : f (x₀ + z * Real.sqrt v) ≤ |f x₀| + |z| := by
      linarith [le_abs_self (f x₀), le_abs_self (f (x₀ + z * Real.sqrt v) - f x₀)]
    have h2 : -(|f x₀| + |z|) ≤ f (x₀ + z * Real.sqrt v) := by
      have hneg := neg_le_abs (f (x₀ + z * Real.sqrt v) - f x₀)
      linarith [neg_le_abs (f x₀)]
    exact abs_le.mpr ⟨h2, h1⟩
  · have h_eq : (fun v ↦ parisiStepOp α v f x₀) =
        fun v ↦ α⁻¹ * Real.log (parisiTiltZ α v f x₀) :=
      funext fun v ↦ parisiStepOp_eq_log_tiltZ hαpos v f x₀
    rw [h_eq]
    exact ((continuousWithinAt_parisiTiltZ_zero hα0 hf x₀).log
      (parisiTiltZ_pos hf.lipschitz_one x₀).ne').const_mul α⁻¹

/-- Exact variance derivative of `v ↦ parisiStepOp α v f x₀` on `Set.Ici 0`. -/
theorem hasDerivWithinAt_parisiStepOp_var {α M : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    {f : ℝ → ℝ} (hf : HasParisiBounds M f) {v₀ : ℝ} (hv₀ : 0 ≤ v₀) (x₀ : ℝ) :
    HasDerivWithinAt (fun v ↦ parisiStepOp α v f x₀)
      ((1 / 2 : ℝ) * (deriv (deriv (parisiStepOp α v₀ f)) x₀ +
        α * (deriv (parisiStepOp α v₀ f) x₀) ^ 2)) (Set.Ici 0) v₀ := by
  rcases lt_or_eq_of_le hv₀ with hv_pos | rfl
  · exact (hasDerivAt_parisiStepOp_var_pos hα0 hα1 hf hv_pos x₀).hasDerivWithinAt
  · rw [parisiStepOp_pde_identity (v := 0) hα0 hf x₀]
    let γ : Measure ℝ := gaussianReal 0 1
    have hf_lip := hf.lipschitz_one
    have hf2_cd : ContDiff ℝ 2 (deriv f) := (contDiff_succ_iff_deriv (n := 2)).mp hf.contDiff |>.2.2
    have hf1_cont : Continuous (deriv f) := hf2_cd.continuous
    have hf3_cd : ContDiff ℝ 1 (deriv (deriv f)) :=
      (contDiff_succ_iff_deriv (n := 1)).mp hf2_cd |>.2.2
    have hf2_cont : Continuous (deriv (deriv f)) := hf3_cd.continuous
    have hf2_bd : ∀ y, |deriv (deriv f) y| ≤ 1 := fun y ↦ by
      rw [abs_of_nonneg (hf.deriv2_nonneg y)]
      linarith [hf.deriv2_le_one_sub_sq y, sq_nonneg (deriv f y)]
    let Ψ : ℝ → ℝ → ℝ := fun v z ↦
      deriv (deriv f) (x₀ + z * Real.sqrt v) + α * (deriv f (x₀ + z * Real.sqrt v)) ^ 2
    let D : ℝ → ℝ := fun v ↦ (1 / 2 : ℝ) * parisiTiltExpect α v f x₀ (Ψ v)
    have hD_cont : ContinuousWithinAt D (Set.Ici 0) 0 := by
      have hnum : ContinuousWithinAt (fun v ↦
          ∫ z, Real.exp (α * f (x₀ + z * Real.sqrt v)) * Ψ v z ∂γ) (Set.Ici 0) 0 := by
        refine tendsto_integral_filter_of_dominated_convergence
          (fun z : ℝ ↦ (1 + α) * Real.exp (α * |f x₀|) * Real.exp (α * |z|))
          (Eventually.of_forall fun v ↦
            ((integrable_exp_alpha_step hf_lip x₀ (α := α) (v := v)).aestronglyMeasurable.mul
              ((hf2_cont.comp (continuous_const.add (continuous_id.mul continuous_const))).add
                (continuous_const.mul ((hf1_cont.comp (continuous_const.add
                  (continuous_id.mul continuous_const))).pow 2))).aestronglyMeasurable))
          (eventually_nhdsWithin_of_eventually_nhds (eventually_of_mem (Iic_mem_nhds one_pos)
            fun v hv ↦ ae_of_all _ fun z ↦ ?_))
          ((integrable_exp_mul_abs_gaussianReal α).const_mul _)
          (ae_of_all _ fun z ↦ ?_)
        · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
          have h_exp := exp_shift_bound hα0 hf_lip x₀ hv z
          have h_psi : |Ψ v z| ≤ 1 + α := by
            dsimp only [Ψ]
            refine (abs_add_le _ _).trans ?_
            rw [abs_mul, abs_of_nonneg hα0, abs_pow]
            have h1 := hf2_bd (x₀ + z * Real.sqrt v)
            have h2 : |deriv f (x₀ + z * Real.sqrt v)| ^ 2 ≤ 1 := by
              nlinarith [hf.abs_deriv_le_one (x₀ + z * Real.sqrt v),
                abs_nonneg (deriv f (x₀ + z * Real.sqrt v))]
            nlinarith [hα0, h1, h2]
          calc Real.exp (α * f (x₀ + z * Real.sqrt v)) * |Ψ v z|
              ≤ (Real.exp (α * |f x₀|) * Real.exp (α * |z|)) * (1 + α) :=
                mul_le_mul h_exp h_psi (abs_nonneg _)
                  (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
            _ = (1 + α) * Real.exp (α * |f x₀|) * Real.exp (α * |z|) := by ring
        · exact ((Real.continuous_exp.comp (continuous_const.mul (hf.contDiff.continuous.comp
            (continuous_const.add (continuous_const.mul Real.continuous_sqrt))))).mul
            ((hf2_cont.comp (continuous_const.add (continuous_const.mul Real.continuous_sqrt))).add
              (continuous_const.mul ((hf1_cont.comp (continuous_const.add
                (continuous_const.mul Real.continuous_sqrt))).pow 2)))).continuousWithinAt
      have h_eq_D : D = fun v ↦ (1 / 2 : ℝ) * ((parisiTiltZ α v f x₀)⁻¹ *
          ∫ z, Real.exp (α * f (x₀ + z * Real.sqrt v)) * Ψ v z ∂γ) :=
        funext fun v ↦ by dsimp only [D]; rw [parisiTiltExpect_def]
      rw [h_eq_D]
      exact (((continuousWithinAt_parisiTiltZ_zero hα0 hf x₀).inv₀
        (parisiTiltZ_pos hf_lip x₀).ne').mul hnum).const_mul (1 / 2 : ℝ)
    rw [hasDerivWithinAt_iff_tendsto_slope]
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    obtain ⟨δ, hδpos, hδ⟩ := Metric.tendsto_nhdsWithin_nhds.mp hD_cont ε hε
    refine ⟨δ, hδpos, fun v hv_mem hv_dist ↦ ?_⟩
    have hv_pos : 0 < v := lt_of_le_of_ne hv_mem.1 (Ne.symm hv_mem.2)
    have hv_lt : v < δ := by
      simpa [Real.dist_eq, abs_of_pos hv_pos] using hv_dist
    have hcont_on : ContinuousOn (fun u ↦ parisiStepOp α u f x₀) (Set.Icc 0 v) := by
      intro u hu
      rcases eq_or_lt_of_le hu.1 with rfl | hu_pos
      · exact (continuousWithinAt_parisiStepOp_var_zero hα0 hf x₀).mono Set.Icc_subset_Ici_self
      · exact (hasDerivAt_parisiStepOp_var_pos hα0 hα1 hf hu_pos x₀).continuousAt.continuousWithinAt
    have hderiv_on : ∀ u ∈ Set.Ioo 0 v, HasDerivAt (fun w ↦ parisiStepOp α w f x₀) (D u) u :=
      fun u hu ↦ by
        have h := hasDerivAt_parisiStepOp_var_pos hα0 hα1 hf hu.1 x₀
        rwa [parisiStepOp_pde_identity (v := u) hα0 hf x₀] at h
    obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_hasDerivAt_eq_slope (fun w ↦ parisiStepOp α w f x₀) D
      hv_pos hcont_on hderiv_on
    have h_slope_eq : slope (fun w ↦ parisiStepOp α w f x₀) 0 v = D ξ := by
      rw [slope_def_field, hξ_eq]
    rw [h_slope_eq]
    exact hδ hξ_mem.1.le (by
      rw [Real.dist_eq, sub_zero, abs_of_pos hξ_mem.1]
      exact hξ_mem.2.trans hv_lt)

/-- Uniform `1 / 2`-Lipschitz stability of `parisiStepOp α v f x` in the variance `v ≥ 0`. -/
theorem abs_parisiStepOp_var_sub_le {α M v₁ v₂ : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hv₁ : 0 ≤ v₁) (hv₂ : 0 ≤ v₂) {f : ℝ → ℝ} (hf : HasParisiBounds M f) (x : ℝ) :
    |parisiStepOp α v₁ f x - parisiStepOp α v₂ f x| ≤ (1 / 2 : ℝ) * |v₁ - v₂| := by
  have hd : ∀ v ∈ Set.Ici (0 : ℝ), HasDerivWithinAt (fun u ↦ parisiStepOp α u f x)
      ((1 / 2 : ℝ) * (deriv (deriv (parisiStepOp α v f)) x +
        α * (deriv (parisiStepOp α v f) x) ^ 2)) (Set.Ici 0) v := fun v hv ↦
    hasDerivWithinAt_parisiStepOp_var hα0 hα1 hf hv x
  have hbnd : ∀ v ∈ Set.Ici (0 : ℝ),
      ‖(1 / 2 : ℝ) * (deriv (deriv (parisiStepOp α v f)) x +
        α * (deriv (parisiStepOp α v f) x) ^ 2)‖ ≤ (1 / 2 : ℝ) := by
    intro v hv
    have hM : 0 ≤ M := (abs_nonneg _).trans (hf.abs_deriv3_le 0)
    have hg := hasParisiBounds_parisiStepOp hα0 hα1 hv (le_refl v) hM hf
    have h1 := hg.deriv2_nonneg x
    have h2 := hg.deriv2_le_one_sub_sq x
    have hsq : 0 ≤ (deriv (parisiStepOp α v f) x) ^ 2 := sq_nonneg _
    have hpos : 0 ≤ deriv (deriv (parisiStepOp α v f)) x +
        α * (deriv (parisiStepOp α v f) x) ^ 2 := add_nonneg h1 (mul_nonneg hα0 hsq)
    have hle : deriv (deriv (parisiStepOp α v f)) x +
        α * (deriv (parisiStepOp α v f) x) ^ 2 ≤ 1 := by nlinarith [hα1]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num), abs_of_nonneg hpos]
    linarith
  simpa [Real.norm_eq_abs] using
    Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd hbnd (convex_Ici 0) hv₂ hv₁

end ParisiStepVarianceDerivative

end ProbabilityTheory
