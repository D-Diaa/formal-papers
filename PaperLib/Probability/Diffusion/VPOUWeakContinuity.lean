module

public import PaperLib.Probability.Diffusion.VPOUWeakForm

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Function.L2Space
import TauCeti.Analysis.PDE.HeatKernel.Derivatives
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Score-Drift $L^4$ Moment Envelope and $H^{-1}$ Dual-Norm Continuity for the VP-OU Weak Form

Develops the $L^4(\rho_t)$ moment norm `ProbabilityTheory.vpouScoreDriftL4` of the reverse
score-drift field `x ↦ x + ∇ log ρ_t(x)`, its explicit sub-Gaussian / fourth-moment upper bound
`ProbabilityTheory.vpouScoreDriftL4_le`, and first-order weighted $H^1(\rho_t)$ and $H^{-1}(\rho_t)$
dual-norm continuity bounds (`ProbabilityTheory.abs_vpouWeakFormH1_le`,
`ProbabilityTheory.abs_vpouWeakForm_le`, and
`ProbabilityTheory.weightedH1DualNorm_vpouWeakFormH1_le`)
for the backward VP-OU weak bilinear form. All results are proved under standard Lean axioms.
-/

public section

noncomputable section

namespace ProbabilityTheory

open Filter MeasureTheory Real Set TauCeti TopologicalSpace WeightedSobolev
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace Laplacian MeasureTheory
  RealInnerProductSpace Topology

/-! ### Polynomial-growth helper lemmas -/

section PolyHelpers

private lemma hasPolynomialGrowth_of_bound {E F : Type*} [SeminormedAddCommGroup E]
    [NormedAddCommGroup F] {f : E → F} {C : ℝ} (hC : 0 ≤ C) (hb : ∀ x : E, ‖f x‖ ≤ C) :
    HasPolynomialGrowth f :=
  ⟨C, 0, hC, fun x ↦ (hb x).trans (by rw [pow_zero]; linarith)⟩

private lemma hasPolynomialGrowth_inner {E F : Type*} [SeminormedAddCommGroup E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] {f₁ f₂ : E → F}
    (h₁ : HasPolynomialGrowth f₁) (h₂ : HasPolynomialGrowth f₂) :
    HasPolynomialGrowth (fun x ↦ ⟪f₁ x, f₂ x⟫_ℝ) :=
  ((hasPolynomialGrowth_norm_iff f₁).mpr h₁ |>.mul
    ((hasPolynomialGrowth_norm_iff f₂).mpr h₂)).of_le fun x ↦ abs_real_inner_le_norm (f₁ x) (f₂ x)

private lemma hasPolynomialGrowth_norm_pow {E F : Type*} [SeminormedAddCommGroup E]
    [NormedAddCommGroup F] {f : E → F} (hf : HasPolynomialGrowth f) (n : ℕ) :
    HasPolynomialGrowth (fun x : E ↦ ‖f x‖ ^ n) := by
  obtain ⟨C, k, hC, hb⟩ := hf
  refine ⟨(2 * C) ^ n, k * n, by positivity, fun x ↦ ?_⟩
  rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) n)]
  have hpow : (1 + ‖x‖ ^ k) ^ n ≤ 2 ^ n * (1 + ‖x‖ ^ (k * n)) := by
    rcases le_total (‖x‖ ^ k) 1 with hx | hx
    · exact (pow_le_pow_left₀ (by positivity) (by linarith) n).trans
        (le_mul_of_one_le_right (by positivity) (by linarith [pow_nonneg (norm_nonneg x) (k * n)]))
    · have h2 : (2 * ‖x‖ ^ k) ^ n = 2 ^ n * ‖x‖ ^ (k * n) := by rw [mul_pow, pow_mul]
      exact ((pow_le_pow_left₀ (by positivity) (by linarith) n).trans_eq h2).trans
        (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  exact ((pow_le_pow_left₀ (norm_nonneg _) (hb x) n).trans_eq (mul_pow C _ n)).trans
    ((mul_le_mul_of_nonneg_left hpow (pow_nonneg hC n)).trans_eq (by ring))

end PolyHelpers

/-! ### $L^4$ score-drift moment envelope -/

section ScoreDriftL4

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [FiniteDimensional ℝ E] [BorelSpace E]

/-- $L^4(\rho_t)$ norm of the score-drift field `x ↦ x + ∇ log ρ_t(x)`. -/
def vpouScoreDriftL4 (p₀ : Measure E) (T t : ℝ) : ℝ :=
  (∫ x, ‖x + vpouScore p₀ T t x‖ ^ 4 ∂(vpouRevMarginalMeasure p₀ T t)) ^ ((1 : ℝ) / 4)

/-- Defining formula for `vpouScoreDriftL4`. -/
theorem vpouScoreDriftL4_def (p₀ : Measure E) (T : ℝ) :
    vpouScoreDriftL4 (E := E) p₀ T = fun t ↦
      (∫ x, ‖x + vpouScore p₀ T t x‖ ^ 4 ∂(vpouRevMarginalMeasure p₀ T t)) ^ ((1 : ℝ) / 4) := by rfl

/-- Pointwise evaluation of `vpouScoreDriftL4`. -/
@[simp] theorem vpouScoreDriftL4_apply (p₀ : Measure E) (T t : ℝ) :
    vpouScoreDriftL4 p₀ T t =
      (∫ x, ‖x + vpouScore p₀ T t x‖ ^ 4 ∂(vpouRevMarginalMeasure p₀ T t)) ^ ((1 : ℝ) / 4) := by rfl

/-- `vpouScoreDriftL4` is nonnegative everywhere. -/
theorem vpouScoreDriftL4_nonneg (p₀ : Measure E) (T t : ℝ) :
    0 ≤ vpouScoreDriftL4 p₀ T t := by
  rw [vpouScoreDriftL4_apply]
  exact Real.rpow_nonneg (integral_nonneg fun _ ↦ pow_nonneg (norm_nonneg _) 4) _

private lemma add_pow_four_le_local (a b : ℝ) : (a + b) ^ 4 ≤ 8 * a ^ 4 + 8 * b ^ 4 := by
  have h1 : 0 ≤ (a - b) ^ 2 := sq_nonneg _
  have h2 : 0 ≤ 2 * (a + b) ^ 2 + 5 * (a ^ 2 + b ^ 2) := by positivity
  nlinarith

private lemma integrable_norm_pow_mul_exp_neg_sq {c : ℝ} (hc : 0 < c) (m : ℕ) :
    Integrable (fun y : E ↦ ‖y‖ ^ m * Real.exp (-c * ‖y‖ ^ 2)) := by
  set s : ℝ := (4 * c)⁻¹
  have hs : 0 < s := by positivity
  refine ((TauCeti.integrable_norm_rpow_mul_heatKernel hs (Nat.cast_nonneg m)).const_mul
    ((4 * Real.pi * s) ^ ((Module.finrank ℝ E : ℝ) / 2))).congr (Eventually.of_forall fun y ↦ ?_)
  dsimp only; rw [TauCeti.heatKernel_apply, Real.rpow_natCast]
  have h1 : (4 * Real.pi * s) ^ ((Module.finrank ℝ E : ℝ) / 2) *
      (4 * Real.pi * s) ^ (-(Module.finrank ℝ E : ℝ) / 2) = 1 := by
    rw [← Real.rpow_add (by positivity),
      show (Module.finrank ℝ E : ℝ) / 2 + -(Module.finrank ℝ E : ℝ) / 2 = 0 by ring,
      Real.rpow_zero]
  have h2 : -‖y‖ ^ 2 / (4 * s) = -c * ‖y‖ ^ 2 := by simp only [s]; field_simp
  calc (4 * Real.pi * s) ^ ((Module.finrank ℝ E : ℝ) / 2) *
        (‖y‖ ^ m * ((4 * Real.pi * s) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
          Real.exp (-‖y‖ ^ 2 / (4 * s))))
      = ((4 * Real.pi * s) ^ ((Module.finrank ℝ E : ℝ) / 2) *
          (4 * Real.pi * s) ^ (-(Module.finrank ℝ E : ℝ) / 2)) *
          (‖y‖ ^ m * Real.exp (-‖y‖ ^ 2 / (4 * s))) := by ring
    _ = ‖y‖ ^ m * Real.exp (-c * ‖y‖ ^ 2) := by rw [h1, one_mul, h2]

private lemma integrable_norm_add_pow_four_mul_exp {c : ℝ} (hc : 0 < c) (z : E) :
    Integrable (fun y : E ↦ ‖y + z‖ ^ 4 * Real.exp (-c * ‖y‖ ^ 2)) volume := by
  have hint4 := integrable_norm_pow_mul_exp_neg_sq (E := E) hc 4
  have hint0 := integrable_norm_pow_mul_exp_neg_sq (E := E) hc 0
  refine ((hint4.const_mul 8).add (hint0.const_mul (8 * ‖z‖ ^ 4))).mono'
    (((continuous_id.add continuous_const).norm.pow 4).mul
      (Real.continuous_exp.comp
        (continuous_const.mul (continuous_norm.pow 2)))).aestronglyMeasurable
    (Eventually.of_forall fun y ↦ ?_)
  have hexp : 0 ≤ Real.exp (-c * ‖y‖ ^ 2) := (Real.exp_pos _).le
  rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (norm_nonneg _) 4) hexp)]
  have hpow4 : ‖y + z‖ ^ 4 ≤ 8 * ‖y‖ ^ 4 + 8 * ‖z‖ ^ 4 :=
    (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le y z) 4).trans (add_pow_four_le_local _ _)
  exact (mul_le_mul_of_nonneg_right hpow4 hexp).trans_eq
    (by dsimp only [Pi.add_apply]; simp only [pow_zero, one_mul]; ring)

private lemma hasDerivAt_integral_norm_pow_mul_exp {b₀ r : ℝ} (hr : 0 < r) (hb_min : 0 < b₀ - r)
    (hb₀ : 0 < b₀) (m : ℕ) :
    HasDerivAt (fun z ↦ ∫ y : E, ‖y‖ ^ m * Real.exp (-z * ‖y‖ ^ 2))
      (-∫ y : E, ‖y‖ ^ (m + 2) * Real.exp (-b₀ * ‖y‖ ^ 2)) b₀ := by
  have h0 := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun z (y : E) ↦ ‖y‖ ^ m * Real.exp (-z * ‖y‖ ^ 2))
    (F' := fun z (y : E) ↦ -(‖y‖ ^ (m + 2) * Real.exp (-z * ‖y‖ ^ 2)))
    (Metric.ball_mem_nhds b₀ hr)
    (Eventually.of_forall fun z ↦ by fun_prop)
    (integrable_norm_pow_mul_exp_neg_sq (E := E) hb₀ m)
    (by fun_prop)
    (Eventually.of_forall fun y z hz ↦ ?_)
    (integrable_norm_pow_mul_exp_neg_sq (E := E) hb_min (m + 2))
    (Eventually.of_forall fun y z _ ↦ ?_)).2
  · simpa only [integral_neg] using h0
  · have hz_le : b₀ - r ≤ z := by rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hz; linarith
    rw [Real.norm_eq_abs, abs_neg, abs_mul, abs_of_nonneg (pow_nonneg (norm_nonneg _) (m + 2)),
      abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [sq_nonneg ‖y‖]))
      (pow_nonneg (norm_nonneg _) (m + 2))
  · exact ((((hasDerivAt_id z).neg.mul_const (‖y‖ ^ 2)).exp).const_mul (‖y‖ ^ m)).congr_deriv
      (by simp only [Pi.neg_apply, id_eq, pow_add]; ring)

private lemma integral_norm_pow_four_mul_heatKernel {t : ℝ} (ht : 0 < t) :
    ∫ y : E, ‖y‖ ^ 4 * TauCeti.heatKernel t y =
      4 * (Module.finrank ℝ E : ℝ) * ((Module.finrank ℝ E : ℝ) + 2) * t ^ 2 := by
  set d := (Module.finrank ℝ E : ℝ)
  set β₀ := (4 * t)⁻¹
  have hβ₀ : 0 < β₀ := by positivity
  set r := β₀ / 2
  have hr : 0 < r := by positivity
  have hF₁_eq : ∀ b ∈ Metric.ball β₀ r,
      (∫ y : E, ‖y‖ ^ 2 * Real.exp (-b * ‖y‖ ^ 2)) =
        Real.pi ^ (d / 2) * (d / 2) * b ^ (-d / 2 - 1) := fun b hb ↦ by
    have hb_dist : |b - β₀| < β₀ / 2 := by simpa [Metric.mem_ball, Real.dist_eq, r] using hb
    have hb_pos : 0 < b := by linarith [(abs_lt.mp hb_dist).1]
    set rb := min (β₀ / 2 - |b - β₀|) (b / 2)
    have hrb : 0 < rb := lt_min (sub_pos.mpr hb_dist) (half_pos hb_pos)
    have hrb_min : 0 < b - rb := by have := min_le_right (β₀ / 2 - |b - β₀|) (b / 2); linarith
    have hd0 := hasDerivAt_integral_norm_pow_mul_exp (E := E) hrb hrb_min hb_pos 0
    have hev : (fun z ↦ ∫ y : E, (‖y‖ : ℝ) ^ 0 * Real.exp (-z * ‖y‖ ^ 2)) =ᶠ[𝓝 b]
        fun z ↦ Real.pi ^ (d / 2) * z ^ (-d / 2) := by
      filter_upwards [Metric.ball_mem_nhds b hrb] with z hz
      have hz_pos : 0 < z := by rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hz; linarith
      simp only [pow_zero, one_mul, d]
      rw [GaussianFourier.integral_rexp_neg_mul_sq_norm hz_pos,
        Real.div_rpow (by positivity) hz_pos.le, div_eq_mul_inv, ← Real.rpow_neg hz_pos.le, neg_div]
    have hana : HasDerivAt (fun z ↦ Real.pi ^ (d / 2) * z ^ (-d / 2))
        (Real.pi ^ (d / 2) * (-d / 2) * b ^ (-d / 2 - 1)) b :=
      ((HasDerivAt.rpow_const (hasDerivAt_id b) (p := -d / 2)
        (Or.inl hb_pos.ne')).const_mul (Real.pi ^ (d / 2))).congr_deriv
        (by simp only [id_eq, one_mul]; ring)
    have heq_neg := hd0.unique (hana.congr_of_eventuallyEq hev)
    linarith
  have hd1 := hasDerivAt_integral_norm_pow_mul_exp (E := E) hr (by dsimp [r]; linarith) hβ₀ 2
  have hF₂_val : ∫ y : E, ‖y‖ ^ 4 * Real.exp (-β₀ * ‖y‖ ^ 2) =
      Real.pi ^ (d / 2) * (d / 2) * (d / 2 + 1) * β₀ ^ (-d / 2 - 2) := by
    have hev : (fun z ↦ ∫ y : E, ‖y‖ ^ 2 * Real.exp (-z * ‖y‖ ^ 2)) =ᶠ[𝓝 β₀]
        fun z ↦ Real.pi ^ (d / 2) * (d / 2) * z ^ (-d / 2 - 1) := by
      filter_upwards [Metric.ball_mem_nhds β₀ hr] with z hz; exact hF₁_eq z hz
    have hana : HasDerivAt (fun z ↦ Real.pi ^ (d / 2) * (d / 2) * z ^ (-d / 2 - 1))
        (Real.pi ^ (d / 2) * (d / 2) * (-d / 2 - 1) * β₀ ^ (-d / 2 - 2)) β₀ :=
      ((HasDerivAt.rpow_const (hasDerivAt_id β₀) (p := -d / 2 - 1)
        (Or.inl hβ₀.ne')).const_mul (Real.pi ^ (d / 2) * (d / 2))).congr_deriv
        (by simp only [id_eq, one_mul]; rw [show (-d / 2 - 1 - 1 : ℝ) = -d / 2 - 2 by ring]; ring)
    have heq_neg := hd1.unique (hana.congr_of_eventuallyEq hev)
    linarith
  have hhk : (fun y : E ↦ ‖y‖ ^ 4 * TauCeti.heatKernel t y) =
      fun y : E ↦ (4 * Real.pi * t) ^ (-d / 2) * (‖y‖ ^ 4 * Real.exp (-β₀ * ‖y‖ ^ 2)) :=
    funext fun y ↦ by
      rw [TauCeti.heatKernel_apply]; dsimp only [β₀, d]
      rw [show -‖y‖ ^ 2 / (4 * t) = -(4 * t)⁻¹ * ‖y‖ ^ 2 by ring]; ring
  rw [hhk, integral_const_mul, hF₂_val]
  have hpow : (4 * Real.pi * t) ^ (-d / 2) * Real.pi ^ (d / 2) * β₀ ^ (-d / 2 - 2) =
    (4 * t) ^ 2 := by
    have h1 : β₀ ^ (-d / 2 - 2) = (4 * t) ^ (d / 2) * (4 * t) ^ 2 := by
      dsimp only [β₀]
      rw [Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity),
        show -(-d / 2 - 2) = d / 2 + 2 by ring, Real.rpow_add (by positivity), Real.rpow_two]
    have h2 : Real.pi ^ (d / 2) * (4 * t) ^ (d / 2) = (4 * Real.pi * t) ^ (d / 2) := by
      rw [← Real.mul_rpow (by positivity) (by positivity)]; ring_nf
    have h3 : (4 * Real.pi * t) ^ (-d / 2) * (4 * Real.pi * t) ^ (d / 2) = 1 := by
      rw [← Real.rpow_add (by positivity), show -d / 2 + d / 2 = 0 by ring, Real.rpow_zero]
    rw [h1, ← mul_assoc, mul_assoc ((4 * Real.pi * t) ^ (-d / 2)), h2, h3, one_mul]
  calc (4 * Real.pi * t) ^ (-d / 2) *
        (Real.pi ^ (d / 2) * (d / 2) * (d / 2 + 1) * β₀ ^ (-d / 2 - 2))
      = (d / 2) * (d / 2 + 1) *
          ((4 * Real.pi * t) ^ (-d / 2) * Real.pi ^ (d / 2) * β₀ ^ (-d / 2 - 2)) := by ring
    _ = 4 * d * (d + 2) * t ^ 2 := by rw [hpow]; ring

private lemma integrable_norm_pow_four_mul_vpouTransitionDensity
    {τ : ℝ} (hτ : 0 < τ) (x₀ : E) :
    Integrable (fun x : E ↦ ‖x‖ ^ 4 * vpouTransitionDensity τ x₀ x) volume := by
  have hv := vpouVar_pos hτ
  have hint := (integrable_norm_add_pow_four_mul_exp (E := E)
    (by positivity : 0 < (2 * vpouVar τ)⁻¹) (vpouMeanCoeff τ • x₀)).const_mul
    ((2 * Real.pi * vpouVar τ) ^ (-(Module.finrank ℝ E : ℝ) / 2))
  have heq : (fun x : E ↦ ‖x‖ ^ 4 * vpouTransitionDensity τ x₀ x) =
      fun x : E ↦ ((2 * Real.pi * vpouVar τ) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
        (‖(x - vpouMeanCoeff τ • x₀) + vpouMeanCoeff τ • x₀‖ ^ 4 *
          Real.exp (-(2 * vpouVar τ)⁻¹ * ‖x - vpouMeanCoeff τ • x₀‖ ^ 2))) :=
    funext fun x ↦ by rw [vpouTransitionDensity_eq_exp, sub_add_cancel]; ring_nf
  exact heq ▸ hint.comp_sub_right (vpouMeanCoeff τ • x₀)

private lemma integral_norm_pow_four_mul_vpouTransitionDensity_le
    {R τ : ℝ} (hτ : 0 < τ) (hR : 0 ≤ R) {x₀ : E} (hx₀ : ‖x₀‖ ≤ R) :
    ∫ x : E, ‖x‖ ^ 4 * vpouTransitionDensity τ x₀ x ≤
      8 * R ^ 4 + 24 * (Module.finrank ℝ E : ℝ) ^ 2 := by
  let v := vpouVar τ
  have hv : 0 < v := vpouVar_pos hτ
  have hv1 : v < 1 := vpouVar_lt_one τ
  let m := vpouMeanCoeff τ
  have hm0 : 0 ≤ m := vpouMeanCoeff_nonneg τ
  have hm1 : m ≤ 1 := vpouMeanCoeff_le_one hτ.le
  let d := (Module.finrank ℝ E : ℝ)
  have hint_y4 : Integrable (fun y : E ↦ ‖y‖ ^ 4 * TauCeti.heatKernel (v / 2) y) volume :=
    (TauCeti.integrable_norm_rpow_mul_heatKernel (half_pos hv) (by norm_num : (0 : ℝ) ≤ 4)).congr
      (Eventually.of_forall fun y ↦ by dsimp only; rw [← Real.rpow_natCast]; norm_num)
  have hint_y0 : Integrable (fun y : E ↦ TauCeti.heatKernel (v / 2) y) volume :=
    TauCeti.integrable_heatKernel (half_pos hv)
  have hint_shift :
      Integrable (fun y : E ↦ ‖y + m • x₀‖ ^ 4 * TauCeti.heatKernel (v / 2) y) volume := by
    have heq : (fun y : E ↦ ‖y + m • x₀‖ ^ 4 * TauCeti.heatKernel (v / 2) y) =
        fun y : E ↦ ‖y + m • x₀‖ ^ 4 * vpouTransitionDensity τ x₀ (y + m • x₀) :=
      funext fun y ↦ by rw [vpouTransitionDensity_apply, add_sub_cancel_right]
    exact heq ▸ (integrable_norm_pow_four_mul_vpouTransitionDensity hτ x₀).comp_add_right (m • x₀)
  have hdom_y : ∀ y : E, ‖y + m • x₀‖ ^ 4 * TauCeti.heatKernel (v / 2) y ≤
      8 * (‖y‖ ^ 4 * TauCeti.heatKernel (v / 2) y) +
        8 * R ^ 4 * TauCeti.heatKernel (v / 2) y := fun y ↦ by
    have hnorm_y : ‖y + m • x₀‖ ≤ ‖y‖ + R :=
      (norm_add_le y (m • x₀)).trans (by rw [norm_smul, Real.norm_of_nonneg hm0]; nlinarith)
    have hpow4 : ‖y + m • x₀‖ ^ 4 ≤ 8 * ‖y‖ ^ 4 + 8 * R ^ 4 :=
      (pow_le_pow_left₀ (norm_nonneg _) hnorm_y 4).trans (add_pow_four_le_local _ _)
    exact (mul_le_mul_of_nonneg_right hpow4 (TauCeti.heatKernel_pos (half_pos hv) y).le).trans_eq
      (by ring)
  have heq : (fun x : E ↦ ‖x‖ ^ 4 * vpouTransitionDensity τ x₀ x) =
      fun x : E ↦ (fun y : E ↦ ‖y + m • x₀‖ ^ 4 * TauCeti.heatKernel (v / 2) y) (x - m • x₀) :=
    funext fun x ↦ by simp [vpouTransitionDensity_apply, m, v]
  rw [heq, integral_sub_right_eq_self
    (fun y : E ↦ ‖y + m • x₀‖ ^ 4 * TauCeti.heatKernel (v / 2) y) (m • x₀)]
  calc ∫ y : E, ‖y + m • x₀‖ ^ 4 * TauCeti.heatKernel (v / 2) y
      ≤ ∫ y : E, (8 * (‖y‖ ^ 4 * TauCeti.heatKernel (v / 2) y) +
          8 * R ^ 4 * TauCeti.heatKernel (v / 2) y) :=
        integral_mono hint_shift ((hint_y4.const_mul 8).add (hint_y0.const_mul (8 * R ^ 4))) hdom_y
    _ = 8 * (∫ y : E, ‖y‖ ^ 4 * TauCeti.heatKernel (v / 2) y) +
          8 * R ^ 4 * (∫ y : E, TauCeti.heatKernel (v / 2) y) := by
        rw [integral_add (hint_y4.const_mul 8) (hint_y0.const_mul (8 * R ^ 4)),
          integral_const_mul, integral_const_mul]
    _ = 8 * (4 * d * (d + 2) * (v / 2) ^ 2) + 8 * R ^ 4 * 1 := by
        rw [integral_norm_pow_four_mul_heatKernel (half_pos hv),
          TauCeti.integral_heatKernel (half_pos hv)]
    _ = 8 * R ^ 4 + 8 * (d * (d + 2)) * v ^ 2 := by ring
    _ ≤ 8 * R ^ 4 + 8 * (3 * d ^ 2) * 1 := by
        have hd_bd : d * (d + 2) ≤ 3 * d ^ 2 := by
          rcases Nat.eq_zero_or_pos (Module.finrank ℝ E) with hd0 | hdpos
          · simp [d, hd0]
          · have hd1 : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hdpos; nlinarith
        have hv2 : v ^ 2 ≤ 1 := by nlinarith
        gcongr
    _ = 8 * R ^ 4 + 24 * d ^ 2 := by ring

private lemma measurable_vpouTransitionDensity_swap {τ : ℝ} :
    Measurable (fun p : E × E ↦ vpouTransitionDensity τ p.2 p.1) := by
  rw [show (fun p : E × E ↦ vpouTransitionDensity τ p.2 p.1) = fun p : E × E ↦
      (2 * Real.pi * vpouVar τ) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
        Real.exp (-‖p.1 - vpouMeanCoeff τ • p.2‖ ^ 2 / (2 * vpouVar τ))
    from funext fun p ↦ vpouTransitionDensity_eq_exp τ p.2 p.1]
  exact measurable_const.mul (Real.measurable_exp.comp
    ((((continuous_norm.measurable.comp
      (measurable_fst.sub (measurable_snd.const_smul (vpouMeanCoeff τ)))).pow_const
        2).neg).div_const (2 * vpouVar τ)))

private lemma integral_norm_pow_four_vpouRevMarginalMeasure_le
    {p₀ : Measure E} [IsProbabilityMeasure p₀]
    {R T t : ℝ} (ht : t < T) (hR : 0 ≤ R) (hsupp : ∀ᵐ x₀ ∂p₀, ‖x₀‖ ≤ R) :
    ∫ x, ‖x‖ ^ 4 ∂(vpouRevMarginalMeasure p₀ T t) ≤
      8 * R ^ 4 + 24 * (Module.finrank ℝ E : ℝ) ^ 2 := by
  let τ := T - t
  have hτ : 0 < τ := sub_pos.mpr ht
  let v := vpouVar τ
  have hv : 0 < v := vpouVar_pos hτ
  let d := (Module.finrank ℝ E : ℝ)
  have hρ_cont : Continuous (vpouMarginalDensity p₀ τ) := by
    rw [show vpouMarginalDensity p₀ τ = vpouRevMarginalDensity p₀ T t
      from funext fun y ↦ (vpouRevMarginalDensity_apply p₀ T t y).symm]
    exact continuous_vpouRevMarginalDensity ht hsupp
  have h_eq_vol : ∫ x, ‖x‖ ^ 4 ∂(vpouRevMarginalMeasure p₀ T t) =
      ∫ x, ‖x‖ ^ 4 * vpouMarginalDensity p₀ τ x := by
    rw [vpouRevMarginalMeasure_apply, vpouMarginalMeasure_def]
    exact integral_weightedLebesgue_real hρ_cont.measurable.aemeasurable
      (Eventually.of_forall (vpouMarginalDensity_nonneg hτ)) _
  have hint_vol := integrable_norm_pow_mul_vpouMarginalDensity hτ hsupp 4
  have h_ofReal : ENNReal.ofReal (∫ x, ‖x‖ ^ 4 * vpouMarginalDensity p₀ τ x) =
      ∫⁻ x₀, (∫⁻ x, ENNReal.ofReal (‖x‖ ^ 4 * vpouTransitionDensity τ x₀ x)) ∂p₀ := by
    rw [ofReal_integral_eq_lintegral_ofReal hint_vol
      (Eventually.of_forall fun x ↦ mul_nonneg (pow_nonneg (norm_nonneg _) 4)
        (vpouMarginalDensity_nonneg hτ x))]
    have hpt : ∀ x : E, ENNReal.ofReal (‖x‖ ^ 4 * vpouMarginalDensity p₀ τ x) =
        ∫⁻ x₀, ENNReal.ofReal (‖x‖ ^ 4 * vpouTransitionDensity τ x₀ x) ∂p₀ := fun x ↦ by
      have hcont : Continuous (fun x₀ : E ↦ vpouTransitionDensity τ x₀ x) := by
        rw [show (fun x₀ : E ↦ vpouTransitionDensity τ x₀ x) =
            (TauCeti.heatKernel (vpouVar τ / 2)) ∘ (fun x₀ : E ↦ x - vpouMeanCoeff τ • x₀)
          from funext fun x₀ ↦ vpouTransitionDensity_apply τ x₀ x]
        exact (TauCeti.contDiff_heatKernel (k := ⊤) (vpouVar τ / 2)).continuous.comp
          (continuous_const.sub (continuous_const.smul continuous_id))
      have hint_init : Integrable (fun x₀ : E ↦ ‖x‖ ^ 4 * vpouTransitionDensity τ x₀ x) p₀ := by
        refine Integrable.of_bound (continuous_const.mul hcont).aestronglyMeasurable
          (‖x‖ ^ 4 * (2 * Real.pi * v) ^ (-(Module.finrank ℝ E : ℝ) / 2))
          (Eventually.of_forall fun x₀ ↦ ?_)
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg (norm_nonneg _) 4),
          abs_of_nonneg (vpouTransitionDensity_nonneg hτ x₀ x)]
        exact mul_le_mul_of_nonneg_left (vpouTransitionDensity_le hτ x₀ x)
          (pow_nonneg (norm_nonneg _) 4)
      rw [vpouMarginalDensity_apply, ← integral_const_mul,
        ← ofReal_integral_eq_lintegral_ofReal hint_init
          (Eventually.of_forall fun x₀ ↦ mul_nonneg (pow_nonneg (norm_nonneg _) 4)
            (vpouTransitionDensity_nonneg hτ x₀ x))]
    simp_rw [hpt]
    have hmeas_joint : Measurable
        (fun p : E × E ↦ ENNReal.ofReal (‖p.1‖ ^ 4 * vpouTransitionDensity τ p.2 p.1)) :=
      ENNReal.measurable_ofReal.comp
        (((continuous_norm.measurable.comp measurable_fst).pow_const 4).mul
          measurable_vpouTransitionDensity_swap)
    exact lintegral_lintegral_swap (μ := volume) (ν := p₀) hmeas_joint.aemeasurable
  have hinner_bd : ∀ x₀ : E, ‖x₀‖ ≤ R →
      (∫⁻ x, ENNReal.ofReal (‖x‖ ^ 4 * vpouTransitionDensity τ x₀ x)) ≤
        ENNReal.ofReal (8 * R ^ 4 + 24 * d ^ 2) := fun x₀ hx₀ ↦ by
    rw [← ofReal_integral_eq_lintegral_ofReal
      (integrable_norm_pow_four_mul_vpouTransitionDensity hτ x₀)
      (Eventually.of_forall fun x ↦ mul_nonneg (pow_nonneg (norm_nonneg _) 4)
        (vpouTransitionDensity_nonneg hτ x₀ x))]
    exact ENNReal.ofReal_le_ofReal
      (integral_norm_pow_four_mul_vpouTransitionDensity_le hτ hR hx₀)
  have htotal_ofReal : ENNReal.ofReal (∫ x, ‖x‖ ^ 4 ∂(vpouRevMarginalMeasure p₀ T t)) ≤
      ENNReal.ofReal (8 * R ^ 4 + 24 * d ^ 2) := by
    rw [h_eq_vol, h_ofReal]
    exact (lintegral_mono_ae (hsupp.mono fun x₀ hx₀ ↦ hinner_bd x₀ hx₀)).trans_eq (by simp)
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp htotal_ofReal

/-- Explicit $L^4$ score-drift moment bound:
`vpouScoreDriftL4 p₀ T t ≤ 3 * (R + √(dim E)) / vpouVar (T - t)`. -/
theorem vpouScoreDriftL4_le {p₀ : Measure E} [IsProbabilityMeasure p₀]
    {R T t : ℝ} (ht : t < T) (hR : 0 ≤ R) (hsupp : ∀ᵐ x₀ ∂p₀, ‖x₀‖ ≤ R) :
    vpouScoreDriftL4 p₀ T t ≤ 3 * (R + Real.sqrt (Module.finrank ℝ E)) / vpouVar (T - t) := by
  set μ := vpouRevMarginalMeasure p₀ T t
  have : IsProbabilityMeasure μ := isProbabilityMeasure_vpouRevMarginalMeasure ht
  set v := vpouVar (T - t)
  have hv : 0 < v := vpouVar_pos (sub_pos.mpr ht)
  set d := (Module.finrank ℝ E : ℝ)
  have hd_nn : 0 ≤ d := Nat.cast_nonneg _
  have hsd_nn : 0 ≤ Real.sqrt d := Real.sqrt_nonneg d
  have hx4_le := integral_norm_pow_four_vpouRevMarginalMeasure_le ht hR hsupp
  have hx4_root : (∫ x, ‖x‖ ^ 4 ∂μ) ^ ((1 : ℝ) / 4) ≤ 2 * R + 3 * Real.sqrt d := by
    have h1 : 8 * R ^ 4 + 24 * d ^ 2 ≤ (2 * R + 3 * Real.sqrt d) ^ 4 := by
      have hsd4 : Real.sqrt d ^ 4 = d ^ 2 := by
        rw [show Real.sqrt d ^ 4 = (Real.sqrt d ^ 2) ^ 2 by ring, Real.sq_sqrt hd_nn]
      have h24 : (2 * R) ^ 4 + (3 * Real.sqrt d) ^ 4 = 16 * R ^ 4 + 81 * d ^ 2 := by
        calc (2 * R) ^ 4 + (3 * Real.sqrt d) ^ 4 = 16 * R ^ 4 + 81 * Real.sqrt d ^ 4 := by ring
          _ = 16 * R ^ 4 + 81 * d ^ 2 := by rw [hsd4]
      nlinarith [sq_nonneg (2 * R), sq_nonneg (3 * Real.sqrt d),
        mul_nonneg (by positivity : 0 ≤ 2 * R) (by positivity : 0 ≤ 3 * Real.sqrt d),
        sq_nonneg R, sq_nonneg d]
    exact (Real.rpow_le_rpow (integral_nonneg fun _ ↦ pow_nonneg (norm_nonneg _) 4)
      (hx4_le.trans h1) (by positivity : (0 : ℝ) ≤ 1 / 4)).trans_eq
      (by rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num)
  have hf1_mem4 : MemLp (fun x : E ↦ ‖x‖) 4 μ :=
    memLp_four_of_continuous_hasPolynomialGrowth_vpouRevMarginalMeasure ht hsupp continuous_norm
      ⟨1, 1, zero_le_one, fun x ↦ by rw [norm_norm, pow_one, one_mul]; linarith⟩
  have hf2_mem4 : MemLp (fun _ : E ↦ R) 4 μ := memLp_const R
  have h_eLp_eq : ∀ {g : E → ℝ}, MemLp g 4 μ → (∀ x, 0 ≤ g x) →
      eLpNorm g 4 μ = ENNReal.ofReal ((∫ x, g x ^ 4 ∂μ) ^ ((1 : ℝ) / 4)) := fun {g} hg hg_nn ↦ by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top
      hg.aestronglyMeasurable]
    simp only [ENNReal.toReal_ofNat, one_div]
    have hcongr : (fun x : E ↦ ‖g x‖ₑ ^ (4 : ℝ)) = fun x : E ↦ ENNReal.ofReal (g x ^ 4) :=
      funext fun x ↦ by
        rw [Real.eNorm_eq_ofReal (hg_nn x), ENNReal.ofReal_rpow_of_nonneg (hg_nn x) (by norm_num),
          ← Real.rpow_natCast]; norm_num
    have hint_g4 : Integrable (fun x : E ↦ g x ^ 4) μ :=
      (hg.integrable_norm_rpow (by norm_num) ENNReal.ofNat_ne_top).congr
        (Eventually.of_forall fun x ↦ by
          simp only [ENNReal.toReal_ofNat, Real.norm_of_nonneg (hg_nn x)]; norm_num)
    rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal hint_g4
      (Eventually.of_forall fun x ↦ pow_nonneg (hg_nn x) 4),
      ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun x ↦ pow_nonneg (hg_nn x) 4)
        (by positivity)]
  have hmink : (∫ x, (‖x‖ + R) ^ 4 ∂μ) ^ ((1 : ℝ) / 4) ≤ 3 * (R + Real.sqrt d) := by
    have hle := eLpNorm_add_le (p := 4) (μ := μ) (f := fun x : E ↦ ‖x‖) (g := fun _ : E ↦ R)
      (by norm_num)
    have hr4_nn : 0 ≤ (∫ x, ‖x‖ ^ 4 ∂μ) ^ ((1 : ℝ) / 4) :=
      Real.rpow_nonneg (integral_nonneg fun _ ↦ pow_nonneg (norm_nonneg _) 4) _
    have hc4_nn : 0 ≤ (∫ _x : E, R ^ 4 ∂μ) ^ ((1 : ℝ) / 4) :=
      Real.rpow_nonneg (integral_nonneg fun _ ↦ pow_nonneg hR 4) _
    rw [h_eLp_eq (hf1_mem4.add hf2_mem4) (fun x ↦ add_nonneg (norm_nonneg _) hR),
      h_eLp_eq hf1_mem4 (fun x ↦ norm_nonneg _), h_eLp_eq hf2_mem4 (fun _ ↦ hR),
      ← ENNReal.ofReal_add hr4_nn hc4_nn] at hle
    have hconst4 : (∫ _x : E, R ^ 4 ∂μ) ^ ((1 : ℝ) / 4) = R := by
      simp only [integral_const, smul_eq_mul, Measure.real_def, measure_univ, ENNReal.toReal_one]
      rw [one_mul, ← Real.rpow_natCast, ← Real.rpow_mul hR]; norm_num
    rw [hconst4] at hle
    have hreal := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hle
    dsimp only [Pi.add_apply] at hreal; linarith
  have hint_lhs := integrable_of_hasPolynomialGrowth_vpouRevMarginalMeasure ht hsupp
    ((memLp_four_of_continuous_hasPolynomialGrowth_vpouRevMarginalMeasure ht hsupp
      (continuous_id.add (continuous_vpouScore ht hsupp))
      (hasPolynomialGrowth_id_add_vpouScore ht hsupp)).aestronglyMeasurable.norm.pow 4)
    (hasPolynomialGrowth_norm_pow (hasPolynomialGrowth_id_add_vpouScore ht hsupp) 4)
  have hint_rhs : Integrable (fun x : E ↦ v⁻¹ ^ 4 * (‖x‖ + R) ^ 4) μ := by
    refine ((hf1_mem4.add hf2_mem4).integrable_norm_rpow (by norm_num) ENNReal.ofNat_ne_top |>.congr
      (Eventually.of_forall fun x ↦ ?_)).const_mul (v⁻¹ ^ 4)
    simp only [Pi.add_apply, ENNReal.toReal_ofNat,
      Real.norm_of_nonneg (add_nonneg (norm_nonneg _) hR)]
    norm_num
  have hint_le : ∫ x, ‖x + vpouScore p₀ T t x‖ ^ 4 ∂μ ≤ v⁻¹ ^ 4 * ∫ x, (‖x‖ + R) ^ 4 ∂μ := by
    rw [← integral_const_mul]
    exact integral_mono hint_lhs hint_rhs fun x ↦
      (pow_le_pow_left₀ (norm_nonneg _)
        (norm_add_vpouScore_le ht hsupp x) 4).trans_eq (mul_pow _ _ 4)
  rw [vpouScoreDriftL4_apply]
  have hrpow_le := Real.rpow_le_rpow (integral_nonneg fun _ ↦ pow_nonneg (norm_nonneg _) 4)
    hint_le (by positivity : (0 : ℝ) ≤ 1 / 4)
  rw [Real.mul_rpow (pow_nonneg (inv_nonneg.mpr hv.le) 4)
    (integral_nonneg fun _ ↦ pow_nonneg (add_nonneg (norm_nonneg _) hR) 4),
    show (v⁻¹ ^ 4) ^ ((1 : ℝ) / 4) = v⁻¹
      by rw [← Real.rpow_natCast, ← Real.rpow_mul (inv_nonneg.mpr hv.le)]; norm_num] at hrpow_le
  exact (hrpow_le.trans (mul_le_mul_of_nonneg_left hmink (inv_nonneg.mpr hv.le))).trans_eq (by ring)

end ScoreDriftL4

/-! ### Continuity and weighted `H⁻¹` dual-norm bounds -/

section ContinuityAndDualBound

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [FiniteDimensional ℝ E] [BorelSpace E]

private lemma memLp_toLp_norm_eq_sqrt {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} (hf : MemLp f 2 μ) : ‖hf.toLp f‖ = Real.sqrt (∫ x, f x ^ 2 ∂μ) := by
  have hsq : ‖hf.toLp f‖ ^ 2 = ∫ x, f x ^ 2 ∂μ := by
    rw [← MeasureTheory.Lp.integral_norm_sq_eq_norm_sq (hf.toLp f)]
    refine integral_congr_ae (hf.coeFn_toLp.mono fun x hx ↦ ?_)
    dsimp only; rw [hx, Real.norm_eq_abs, sq_abs]
  rw [← hsq, Real.sqrt_sq (norm_nonneg _)]

private lemma abs_integral_mul_le_sqrt_mul {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    |∫ x, f x * g x ∂μ| ≤ Real.sqrt (∫ x, f x ^ 2 ∂μ) * Real.sqrt (∫ x, g x ^ 2 ∂μ) := by
  have hinner : ∫ x, f x * g x ∂μ = ⟪hf.toLp f, hg.toLp g⟫_ℝ := by
    rw [L2.inner_def]
    refine integral_congr_ae ((hf.coeFn_toLp.and hg.coeFn_toLp).mono fun x ⟨hfx, hgx⟩ ↦ ?_)
    dsimp only; rw [RCLike.inner_apply, conj_trivial, hfx, hgx, mul_comm]
  rw [hinner, ← memLp_toLp_norm_eq_sqrt hf, ← memLp_toLp_norm_eq_sqrt hg]
  exact abs_real_inner_le_norm (hf.toLp f) (hg.toLp g)

private lemma sqrt_integral_value_sq_le (p₀ : Measure E) (T t : ℝ)
    (ψ : WeightedSobolev.WeightedH1 (vpouRevMarginalDensity p₀ T t) ⊤) :
    Real.sqrt (∫ x, WeightedH1.value ψ x ^ 2 ∂(vpouRevMarginalMeasure p₀ T t)) ≤ ‖ψ‖ := by
  have hsq : ∫ x, WeightedH1.value ψ x ^ 2 ∂(vpouRevMarginalMeasure p₀ T t) =
      ‖WeightedH1.value ψ‖ ^ 2 := by
    have h1 : ∫ x, ‖WeightedH1.value ψ x‖ ^ 2 ∂(vpouRevMarginalMeasure p₀ T t) =
        ‖WeightedH1.value ψ‖ ^ 2 := by
      rw [vpouRevMarginalMeasure_eq_weightedLebesgue]
      simpa only [Opens.coe_top, Measure.restrict_univ] using
        MeasureTheory.Lp.integral_norm_sq_eq_norm_sq (WeightedH1.value ψ)
    exact (integral_congr_ae (Eventually.of_forall fun _ ↦ by
      simp [Real.norm_eq_abs, sq_abs])).trans h1
  rw [hsq, Real.sqrt_sq (norm_nonneg _)]
  exact WeightedH1.norm_value_le ψ

private lemma sqrt_integral_gradient_sq_le (p₀ : Measure E) (T t : ℝ)
    (ψ : WeightedSobolev.WeightedH1 (vpouRevMarginalDensity p₀ T t) ⊤) :
    Real.sqrt (∫ x, ‖WeightedH1.gradient ψ x‖ ^ 2 ∂(vpouRevMarginalMeasure p₀ T t)) ≤ ‖ψ‖ := by
  have hsq : ∫ x, ‖WeightedH1.gradient ψ x‖ ^ 2 ∂(vpouRevMarginalMeasure p₀ T t) =
      ‖WeightedH1.gradient ψ‖ ^ 2 := by
    rw [vpouRevMarginalMeasure_eq_weightedLebesgue]
    simpa only [Opens.coe_top, Measure.restrict_univ] using
      MeasureTheory.Lp.integral_norm_sq_eq_norm_sq (WeightedH1.gradient ψ)
  rw [hsq, Real.sqrt_sq (norm_nonneg _)]
  exact WeightedH1.norm_gradient_le ψ

private lemma memLp_value_vpouRevMarginalMeasure (p₀ : Measure E) (T t : ℝ)
    (ψ : WeightedSobolev.WeightedH1 (vpouRevMarginalDensity p₀ T t) ⊤) :
    MemLp (⇑(WeightedH1.value ψ)) 2 (vpouRevMarginalMeasure p₀ T t) := by
  rw [vpouRevMarginalMeasure_eq_weightedLebesgue]
  simpa only [Opens.coe_top, Measure.restrict_univ] using Lp.memLp (WeightedH1.value ψ)

private lemma memLp_gradient_vpouRevMarginalMeasure (p₀ : Measure E) (T t : ℝ)
    (ψ : WeightedSobolev.WeightedH1 (vpouRevMarginalDensity p₀ T t) ⊤) :
    MemLp (⇑(WeightedH1.gradient ψ)) 2 (vpouRevMarginalMeasure p₀ T t) := by
  rw [vpouRevMarginalMeasure_eq_weightedLebesgue]
  simpa only [Opens.coe_top, Measure.restrict_univ] using Lp.memLp (WeightedH1.gradient ψ)

omit [MeasurableSpace E] [BorelSpace E] in
private lemma contDiff_one_gradient_of_contDiff_two {f : E → ℝ} (hf : ContDiff ℝ 2 f) :
    ContDiff ℝ 1 (∇ f) := by
  have heq : ∇ f = fun x ↦ (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ f x) :=
    funext fun x ↦ (InnerProductSpace.toDual ℝ E).injective <| by
      rw [toDual_gradient, LinearIsometryEquiv.apply_symm_apply]
  rw [heq]
  exact ((InnerProductSpace.toDual ℝ E).symm.contDiff (n := 1)).comp (hf.fderiv_right (by norm_num))

omit [MeasurableSpace E] [BorelSpace E] in
private lemma gradient_sub_apply_local {f₁ f₂ : E → ℝ} {x : E}
    (h₁ : DifferentiableAt ℝ f₁ x) (h₂ : DifferentiableAt ℝ f₂ x) :
    ∇ (fun y ↦ f₁ y - f₂ y) x = ∇ f₁ x - ∇ f₂ x :=
  (InnerProductSpace.toDual ℝ E).injective <| by
    rw [toDual_gradient, map_sub, toDual_gradient, toDual_gradient]
    exact fderiv_sub h₁ h₂

omit [FiniteDimensional ℝ E] [BorelSpace E] in
private lemma integrable_inner_of_memLp_two {μ : Measure E} {f g : E → E}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun x ↦ ⟪f x, g x⟫_ℝ) μ := by
  refine (hf.norm.integrable_mul hg.norm).mono'
    (hf.aestronglyMeasurable.inner hg.aestronglyMeasurable) (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs]
  exact abs_real_inner_le_norm (f x) (g x)

private lemma integrable_vpouWeakFormH1_integrand {p₀ : Measure E} [IsProbabilityMeasure p₀]
    {R T t : ℝ} (ht : t < T) (hsupp : ∀ᵐ x₀ ∂p₀, ‖x₀‖ ≤ R)
    {h : ℝ → E → ℝ} (hh_C2 : ContDiff ℝ 2 (h t))
    (hdt_meas : AEStronglyMeasurable (fun x ↦ deriv (fun s ↦ h s x) t)
      (vpouRevMarginalMeasure p₀ T t))
    (hdt_poly : HasPolynomialGrowth (fun x ↦ deriv (fun s ↦ h s x) t))
    (hh_grad_poly : HasPolynomialGrowth (∇ (h t)))
    (ψ : WeightedSobolev.WeightedH1 (vpouRevMarginalDensity p₀ T t) ⊤) :
    Integrable (fun x ↦ deriv (fun s ↦ h s x) t * WeightedH1.value ψ x +
      ⟪x + vpouScore p₀ T t x, ∇ (h t) x⟫_ℝ * WeightedH1.value ψ x -
      ⟪∇ (h t) x, WeightedH1.gradient ψ x⟫_ℝ) (vpouRevMarginalMeasure p₀ T t) := by
  have hu_mem2 := memLp_value_vpouRevMarginalMeasure p₀ T t ψ
  have hg_mem2 := memLp_gradient_vpouRevMarginalMeasure p₀ T t ψ
  have hgrad_C1 := contDiff_one_gradient_of_contDiff_two hh_C2
  have h1 := (memLp_two_of_hasPolynomialGrowth_vpouRevMarginalMeasure ht hsupp hdt_meas
    hdt_poly).integrable_mul hu_mem2
  have h2 := (memLp_two_of_continuous_hasPolynomialGrowth_vpouRevMarginalMeasure ht hsupp
    ((continuous_id.add (continuous_vpouScore ht hsupp)).inner hgrad_C1.continuous)
    (hasPolynomialGrowth_inner (hasPolynomialGrowth_id_add_vpouScore ht hsupp)
      hh_grad_poly)).integrable_mul hu_mem2
  have h3 := integrable_inner_of_memLp_two
    (memLp_two_of_continuous_hasPolynomialGrowth_vpouRevMarginalMeasure
      ht hsupp hgrad_C1.continuous hh_grad_poly) hg_mem2
  exact (h1.add h2).sub h3

private lemma abs_integral_drift_grad_mul_le {p₀ : Measure E} [IsProbabilityMeasure p₀]
    {R T t : ℝ} (ht : t < T) (hsupp : ∀ᵐ x₀ ∂p₀, ‖x₀‖ ≤ R)
    {φ_t : E → ℝ} (hφ_C1 : ContDiff ℝ 1 (∇ φ_t)) (hφ_poly : HasPolynomialGrowth (∇ φ_t))
    (ψ : WeightedSobolev.WeightedH1 (vpouRevMarginalDensity p₀ T t) ⊤) :
    |∫ x, ⟪x + vpouScore p₀ T t x, ∇ φ_t x⟫_ℝ * WeightedH1.value ψ x
        ∂(vpouRevMarginalMeasure p₀ T t)| ≤
      vpouScoreDriftL4 p₀ T t *
        (∫ x, ‖∇ φ_t x‖ ^ 4 ∂(vpouRevMarginalMeasure p₀ T t)) ^ ((1 : ℝ) / 4) * ‖ψ‖ := by
  set μ := vpouRevMarginalMeasure p₀ T t
  have hu_mem2 := memLp_value_vpouRevMarginalMeasure p₀ T t ψ
  have hdrift1_poly := hasPolynomialGrowth_id_add_vpouScore ht hsupp
  have hdrift1_cont : Continuous (fun x : E ↦ x + vpouScore p₀ T t x) :=
    continuous_id.add (continuous_vpouScore ht hsupp)
  have hdrift_grad_mem2 :=
    memLp_two_of_continuous_hasPolynomialGrowth_vpouRevMarginalMeasure ht hsupp
    (hdrift1_cont.inner hφ_C1.continuous) (hasPolynomialGrowth_inner hdrift1_poly hφ_poly)
  have hcs1 := (abs_integral_mul_le_sqrt_mul hdrift_grad_mem2 hu_mem2).trans
    (mul_le_mul_of_nonneg_left (sqrt_integral_value_sq_le p₀ T t ψ) (Real.sqrt_nonneg _))
  have hA_mem2 := memLp_two_of_continuous_hasPolynomialGrowth_vpouRevMarginalMeasure ht hsupp
    (hdrift1_cont.norm.pow 2) (hasPolynomialGrowth_norm_pow hdrift1_poly 2)
  have hB_mem2 := memLp_two_of_continuous_hasPolynomialGrowth_vpouRevMarginalMeasure ht hsupp
    (hφ_C1.continuous.norm.pow 2) (hasPolynomialGrowth_norm_pow hφ_poly 2)
  have hint_f2_sq : Integrable (fun x ↦ ⟪x + vpouScore p₀ T t x, ∇ φ_t x⟫_ℝ ^ 2) μ :=
    (hdrift_grad_mem2.integrable_norm_rpow (by norm_num) ENNReal.ofNat_ne_top).congr
      (Eventually.of_forall fun x ↦ by
        simp only [ENNReal.toReal_ofNat, Real.norm_eq_abs]; norm_num)
  have hsq_le : ∫ x, ⟪x + vpouScore p₀ T t x, ∇ φ_t x⟫_ℝ ^ 2 ∂μ ≤
      Real.sqrt (∫ x, ‖x + vpouScore p₀ T t x‖ ^ 4 ∂μ) * Real.sqrt (∫ x, ‖∇ φ_t x‖ ^ 4 ∂μ) := by
    calc ∫ x, ⟪x + vpouScore p₀ T t x, ∇ φ_t x⟫_ℝ ^ 2 ∂μ
        ≤ ∫ x, ‖x + vpouScore p₀ T t x‖ ^ 2 * ‖∇ φ_t x‖ ^ 2 ∂μ := by
          refine integral_mono hint_f2_sq (hA_mem2.integrable_mul hB_mem2) fun x ↦ ?_
          calc ⟪x + vpouScore p₀ T t x, ∇ φ_t x⟫_ℝ ^ 2
              = |⟪x + vpouScore p₀ T t x, ∇ φ_t x⟫_ℝ| ^ 2 := (sq_abs _).symm
            _ ≤ (‖x + vpouScore p₀ T t x‖ * ‖∇ φ_t x‖) ^ 2 :=
                pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2
            _ = ‖x + vpouScore p₀ T t x‖ ^ 2 * ‖∇ φ_t x‖ ^ 2 := mul_pow _ _ 2
      _ ≤ Real.sqrt (∫ x, (‖x + vpouScore p₀ T t x‖ ^ 2) ^ 2 ∂μ) *
            Real.sqrt (∫ x, (‖∇ φ_t x‖ ^ 2) ^ 2 ∂μ) :=
          (le_abs_self _).trans (abs_integral_mul_le_sqrt_mul hA_mem2 hB_mem2)
      _ = Real.sqrt (∫ x, ‖x + vpouScore p₀ T t x‖ ^ 4 ∂μ) *
            Real.sqrt (∫ x, ‖∇ φ_t x‖ ^ 4 ∂μ) := by
          congr 2 <;> refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_) <;> ring
  have hsqrt_le : Real.sqrt (∫ x, ⟪x + vpouScore p₀ T t x, ∇ φ_t x⟫_ℝ ^ 2 ∂μ) ≤
      vpouScoreDriftL4 p₀ T t * (∫ x, ‖∇ φ_t x‖ ^ 4 ∂μ) ^ ((1 : ℝ) / 4) := by
    refine (Real.sqrt_le_sqrt hsq_le).trans_eq ?_
    rw [Real.sqrt_mul (Real.sqrt_nonneg _), Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
      ← Real.rpow_mul (integral_nonneg fun _ ↦ pow_nonneg (norm_nonneg _) 4),
      Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
      ← Real.rpow_mul (integral_nonneg fun _ ↦ pow_nonneg (norm_nonneg _) 4),
      show ((1 : ℝ) / 2) * ((1 : ℝ) / 2) = (1 : ℝ) / 4 by norm_num]
    dsimp only [μ]; rw [← vpouScoreDriftL4_apply]
  exact hcs1.trans (mul_le_mul_of_nonneg_right hsqrt_le (norm_nonneg ψ))

/-- Continuity bound for `vpouWeakFormH1 p₀ T t h ψ` relative to Doob's $h$-function. -/
theorem abs_vpouWeakFormH1_le {p₀ : Measure E} [IsProbabilityMeasure p₀]
    {w : E → ℝ} {R B T t : ℝ} (ht : t < T) (hsupp : ∀ᵐ x₀ ∂p₀, ‖x₀‖ ≤ R)
    (hw_meas : AEStronglyMeasurable w p₀) (hw_bdd : ∀ᵐ x₀ ∂p₀, |w x₀| ≤ B) {h : ℝ → E → ℝ}
    (ht_diff : ∀ x, DifferentiableAt ℝ (fun s ↦ h s x) t) (hh_C2 : ContDiff ℝ 2 (h t))
    (hdt_meas : AEStronglyMeasurable (fun x ↦ deriv (fun s ↦ h s x) t)
      (vpouRevMarginalMeasure p₀ T t))
    (hdt_poly : HasPolynomialGrowth (fun x ↦ deriv (fun s ↦ h s x) t))
    (hh_grad_poly : HasPolynomialGrowth (∇ (h t)))
    (ψ : WeightedSobolev.WeightedH1 (vpouRevMarginalDensity p₀ T t) ⊤) :
    |vpouWeakFormH1 p₀ T t h ψ| ≤
      (Real.sqrt (∫ x, deriv (fun s ↦ h s x - vpouDoobH p₀ w T s x) t ^ 2
          ∂(vpouRevMarginalMeasure p₀ T t)) +
        Real.sqrt (∫ x, ‖∇ (fun x ↦ h t x - vpouDoobH p₀ w T t x) x‖ ^ 2
          ∂(vpouRevMarginalMeasure p₀ T t)) +
        vpouScoreDriftL4 p₀ T t *
          (∫ x, ‖∇ (fun x ↦ h t x - vpouDoobH p₀ w T t x) x‖ ^ 4
            ∂(vpouRevMarginalMeasure p₀ T t)) ^ ((1 : ℝ) / 4)) * ‖ψ‖ := by
  set μ := vpouRevMarginalMeasure p₀ T t
  set hStar := vpouDoobH p₀ w T
  set φ : ℝ → E → ℝ := fun s x ↦ h s x - hStar s x
  set u := ⇑(WeightedH1.value ψ)
  set g := ⇑(WeightedH1.gradient ψ)
  have hu_mem2 := memLp_value_vpouRevMarginalMeasure p₀ T t ψ
  have hg_mem2 := memLp_gradient_vpouRevMarginalMeasure p₀ T t ψ
  have hhStar_C2 := contDiff_two_vpouDoobH_space ht hsupp hw_meas hw_bdd
  have hdtStar_meas := aestronglyMeasurable_deriv_vpouDoobH ht hsupp hw_meas hw_bdd
  have hdtStar_poly := hasPolynomialGrowth_deriv_vpouDoobH ht hsupp hw_meas hw_bdd
  have hgradStar_poly := hasPolynomialGrowth_gradient_vpouDoobH ht hsupp hw_meas hw_bdd
  have hdrift1_poly := hasPolynomialGrowth_id_add_vpouScore ht hsupp
  have hdrift1_cont : Continuous (fun x : E ↦ x + vpouScore p₀ T t x) :=
    continuous_id.add (continuous_vpouScore ht hsupp)
  have hsub : vpouWeakFormH1 p₀ T t h ψ = vpouWeakFormH1 p₀ T t φ ψ := by
    have hzero := vpouWeakFormH1_vpouDoobH_eq_zero ht hsupp hw_meas hw_bdd ψ
    have hs := vpouWeakFormH1_sub_left ψ ht_diff
      (fun x ↦ (hasDerivAt_vpouDoobH_time ht hsupp hw_meas hw_bdd x).differentiableAt)
      (fun x ↦ hh_C2.differentiable (by norm_num) x)
      (fun x ↦ hhStar_C2.differentiable (by norm_num) x)
      (integrable_vpouWeakFormH1_integrand ht hsupp hh_C2 hdt_meas hdt_poly hh_grad_poly ψ)
      (integrable_vpouWeakFormH1_integrand ht hsupp hhStar_C2 hdtStar_meas
        hdtStar_poly hgradStar_poly ψ)
    rw [show φ = h - hStar from rfl, hs, hzero, sub_zero]
  rw [hsub, vpouWeakFormH1_apply]
  have hdt_eq : (fun x ↦ deriv (fun s ↦ φ s x) t) =
      fun x ↦ deriv (fun s ↦ h s x) t - deriv (fun s ↦ hStar s x) t := funext fun x ↦
    deriv_sub (ht_diff x) (hasDerivAt_vpouDoobH_time ht hsupp hw_meas hw_bdd x).differentiableAt
  have hgrad_φ_C1 := contDiff_one_gradient_of_contDiff_two (hh_C2.sub hhStar_C2)
  have hgrad_φ_poly : HasPolynomialGrowth (∇ (φ t)) := by
    rw [show ∇ (φ t) = fun x ↦ ∇ (h t) x - ∇ (hStar t) x from funext fun x ↦
      gradient_sub_apply_local (hh_C2.differentiable (by norm_num) x)
        (hhStar_C2.differentiable (by norm_num) x)]
    exact hh_grad_poly.sub hgradStar_poly
  have hdt_φ_mem2 := memLp_two_of_hasPolynomialGrowth_vpouRevMarginalMeasure ht hsupp
    (hdt_eq ▸ hdt_meas.sub hdtStar_meas) (hdt_eq ▸ hdt_poly.sub hdtStar_poly)
  have hgrad_φ_mem2 := memLp_two_of_continuous_hasPolynomialGrowth_vpouRevMarginalMeasure
    ht hsupp hgrad_φ_C1.continuous hgrad_φ_poly
  have hdrift_grad_mem2 :=
    memLp_two_of_continuous_hasPolynomialGrowth_vpouRevMarginalMeasure ht hsupp
    (hdrift1_cont.inner hgrad_φ_C1.continuous) (hasPolynomialGrowth_inner hdrift1_poly hgrad_φ_poly)
  have hint1 := hdt_φ_mem2.integrable_mul hu_mem2
  have hint2 := hdrift_grad_mem2.integrable_mul hu_mem2
  have hint3 := integrable_inner_of_memLp_two hgrad_φ_mem2 hg_mem2
  have hint_split : ∫ x, (deriv (fun s ↦ φ s x) t * WeightedH1.value ψ x +
      ⟪x + vpouScore p₀ T t x, ∇ (φ t) x⟫_ℝ * WeightedH1.value ψ x -
      ⟪∇ (φ t) x, WeightedH1.gradient ψ x⟫_ℝ) ∂μ =
      (∫ x, deriv (fun s ↦ φ s x) t * u x ∂μ) +
        (∫ x, ⟪x + vpouScore p₀ T t x, ∇ (φ t) x⟫_ℝ * u x ∂μ) -
        (∫ x, ⟪∇ (φ t) x, g x⟫_ℝ ∂μ) := by
    rw [integral_sub (f := fun x ↦ deriv (fun s ↦ φ s x) t * u x +
        ⟪x + vpouScore p₀ T t x, ∇ (φ t) x⟫_ℝ * u x)
        (g := fun x ↦ ⟪∇ (φ t) x, g x⟫_ℝ) (hint1.add hint2) hint3,
      integral_add (f := fun x ↦ deriv (fun s ↦ φ s x) t * u x)
        (g := fun x ↦ ⟪x + vpouScore p₀ T t x, ∇ (φ t) x⟫_ℝ * u x) hint1 hint2]
  rw [hint_split]
  have htri : |((∫ x, deriv (fun s ↦ φ s x) t * u x ∂μ) +
      ∫ x, ⟪x + vpouScore p₀ T t x, ∇ (φ t) x⟫_ℝ * u x ∂μ) -
      ∫ x, ⟪∇ (φ t) x, g x⟫_ℝ ∂μ| ≤
      |∫ x, deriv (fun s ↦ φ s x) t * u x ∂μ| +
      |∫ x, ⟪x + vpouScore p₀ T t x, ∇ (φ t) x⟫_ℝ * u x ∂μ| +
      |∫ x, ⟪∇ (φ t) x, g x⟫_ℝ ∂μ| := by
    refine (abs_sub _ _).trans ?_; gcongr; exact abs_add_le _ _
  have hb1 := (abs_integral_mul_le_sqrt_mul hdt_φ_mem2 hu_mem2).trans
    (mul_le_mul_of_nonneg_left (sqrt_integral_value_sq_le p₀ T t ψ) (Real.sqrt_nonneg _))
  have hb2 := abs_integral_drift_grad_mul_le ht hsupp hgrad_φ_C1 hgrad_φ_poly ψ
  have hb3 : |∫ x, ⟪∇ (φ t) x, g x⟫_ℝ ∂μ| ≤ Real.sqrt (∫ x, ‖∇ (φ t) x‖ ^ 2 ∂μ) * ‖ψ‖ := by
    calc |∫ x, ⟪∇ (φ t) x, g x⟫_ℝ ∂μ|
        ≤ ∫ x, ‖⟪∇ (φ t) x, g x⟫_ℝ‖ ∂μ := abs_integral_le_integral_abs
      _ ≤ ∫ x, ‖∇ (φ t) x‖ * ‖g x‖ ∂μ :=
          integral_mono hint3.abs (hgrad_φ_mem2.norm.integrable_mul hg_mem2.norm) fun x ↦
            abs_real_inner_le_norm _ _
      _ ≤ Real.sqrt (∫ x, ‖∇ (φ t) x‖ ^ 2 ∂μ) * Real.sqrt (∫ x, ‖g x‖ ^ 2 ∂μ) :=
          (le_abs_self _).trans (abs_integral_mul_le_sqrt_mul hgrad_φ_mem2.norm hg_mem2.norm)
      _ ≤ Real.sqrt (∫ x, ‖∇ (φ t) x‖ ^ 2 ∂μ) * ‖ψ‖ :=
          mul_le_mul_of_nonneg_left (sqrt_integral_gradient_sq_le p₀ T t ψ) (Real.sqrt_nonneg _)
  exact (htri.trans (add_le_add (add_le_add hb1 hb2) hb3)).trans_eq (by ring)

/-- Continuity bound for `vpouWeakForm p₀ T t h ψ` on `C¹` functions `ψ ∈ H¹(ρ_t)`. -/
theorem abs_vpouWeakForm_le {p₀ : Measure E} [IsProbabilityMeasure p₀]
    {w : E → ℝ} {R B T t : ℝ} (ht : t < T) (hsupp : ∀ᵐ x₀ ∂p₀, ‖x₀‖ ≤ R)
    (hw_meas : AEStronglyMeasurable w p₀) (hw_bdd : ∀ᵐ x₀ ∂p₀, |w x₀| ≤ B) {h : ℝ → E → ℝ}
    (ht_diff : ∀ x, DifferentiableAt ℝ (fun s ↦ h s x) t) (hh_C2 : ContDiff ℝ 2 (h t))
    (hdt_meas : AEStronglyMeasurable (fun x ↦ deriv (fun s ↦ h s x) t)
      (vpouRevMarginalMeasure p₀ T t))
    (hdt_poly : HasPolynomialGrowth (fun x ↦ deriv (fun s ↦ h s x) t))
    (hh_grad_poly : HasPolynomialGrowth (∇ (h t)))
    {ψ : E → ℝ} (hψ : ContDiff ℝ 1 ψ)
    (hmem : MemLp ψ 2 (vpouRevMarginalMeasure p₀ T t))
    (hgmem : MemLp (∇ ψ) 2 (vpouRevMarginalMeasure p₀ T t)) :
    |vpouWeakForm p₀ T t h ψ| ≤
      (Real.sqrt (∫ x, deriv (fun s ↦ h s x - vpouDoobH p₀ w T s x) t ^ 2
          ∂(vpouRevMarginalMeasure p₀ T t)) +
        Real.sqrt (∫ x, ‖∇ (fun x ↦ h t x - vpouDoobH p₀ w T t x) x‖ ^ 2
          ∂(vpouRevMarginalMeasure p₀ T t)) +
        vpouScoreDriftL4 p₀ T t *
          (∫ x, ‖∇ (fun x ↦ h t x - vpouDoobH p₀ w T t x) x‖ ^ 4
            ∂(vpouRevMarginalMeasure p₀ T t)) ^ ((1 : ℝ) / 4)) *
        Real.sqrt ((∫ x, ψ x ^ 2 ∂(vpouRevMarginalMeasure p₀ T t)) +
          ∫ x, ‖∇ ψ x‖ ^ 2 ∂(vpouRevMarginalMeasure p₀ T t)) := by
  have hmem_w : MemLp ψ 2 (weightedLebesgue (vpouRevMarginalDensity p₀ T t)) :=
    vpouRevMarginalMeasure_eq_weightedLebesgue p₀ T t ▸ hmem
  have hgmem_w : MemLp (∇ ψ) 2 (weightedLebesgue (vpouRevMarginalDensity p₀ T t)) :=
    vpouRevMarginalMeasure_eq_weightedLebesgue p₀ T t ▸ hgmem
  set ψ_H1 := WeightedH1.ofContDiffMemLp (vpouRevMarginalDensity p₀ T t) ψ hψ hmem_w hgmem_w
  rw [← vpouWeakFormH1_ofContDiffMemLp p₀ T t h ψ hψ hmem_w hgmem_w]
  refine (abs_vpouWeakFormH1_le ht hsupp hw_meas hw_bdd ht_diff hh_C2 hdt_meas hdt_poly
    hh_grad_poly ψ_H1).trans_eq ?_
  congr 1
  have hsq := WeightedH1.norm_sq_ofContDiffMemLp (vpouRevMarginalDensity p₀ T t) ψ hψ hmem_w hgmem_w
  rw [← vpouRevMarginalMeasure_eq_weightedLebesgue] at hsq
  rw [← hsq, Real.sqrt_sq (norm_nonneg _)]

/-- Weighted `H⁻¹(ρ_t)` dual-norm bound for `vpouWeakFormH1 p₀ T t h`. -/
theorem weightedH1DualNorm_vpouWeakFormH1_le {p₀ : Measure E} [IsProbabilityMeasure p₀]
    {w : E → ℝ} {R B T t : ℝ} (ht : t < T) (hsupp : ∀ᵐ x₀ ∂p₀, ‖x₀‖ ≤ R)
    (hw_meas : AEStronglyMeasurable w p₀) (hw_bdd : ∀ᵐ x₀ ∂p₀, |w x₀| ≤ B) {h : ℝ → E → ℝ}
    (ht_diff : ∀ x, DifferentiableAt ℝ (fun s ↦ h s x) t) (hh_C2 : ContDiff ℝ 2 (h t))
    (hdt_meas : AEStronglyMeasurable (fun x ↦ deriv (fun s ↦ h s x) t)
      (vpouRevMarginalMeasure p₀ T t))
    (hdt_poly : HasPolynomialGrowth (fun x ↦ deriv (fun s ↦ h s x) t))
    (hh_grad_poly : HasPolynomialGrowth (∇ (h t))) :
    WeightedSobolev.weightedH1DualNorm (vpouRevMarginalDensity p₀ T t)
      (vpouWeakFormH1 p₀ T t h) ≤
      Real.sqrt (∫ x, deriv (fun s ↦ h s x - vpouDoobH p₀ w T s x) t ^ 2
        ∂(vpouRevMarginalMeasure p₀ T t)) +
      Real.sqrt (∫ x, ‖∇ (fun x ↦ h t x - vpouDoobH p₀ w T t x) x‖ ^ 2
        ∂(vpouRevMarginalMeasure p₀ T t)) +
      vpouScoreDriftL4 p₀ T t *
        (∫ x, ‖∇ (fun x ↦ h t x - vpouDoobH p₀ w T t x) x‖ ^ 4
          ∂(vpouRevMarginalMeasure p₀ T t)) ^ ((1 : ℝ) / 4) := by
  refine WeightedSobolev.weightedH1DualNorm_le_of_bound (fun ψ ↦
    abs_vpouWeakFormH1_le ht hsupp hw_meas hw_bdd ht_diff hh_C2 hdt_meas hdt_poly
      hh_grad_poly ψ) ?_
  exact add_nonneg (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    (mul_nonneg (vpouScoreDriftL4_nonneg p₀ T t)
      (Real.rpow_nonneg (integral_nonneg fun _ ↦ pow_nonneg (norm_nonneg _) 4) _))

end ContinuityAndDualBound

end ProbabilityTheory
