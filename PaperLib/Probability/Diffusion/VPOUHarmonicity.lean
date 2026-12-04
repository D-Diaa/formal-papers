module

public import PaperLib.Probability.Diffusion.VPOUHeatKernel

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Reverse-Time VP-OU Generator and Doob $h$-Harmonicity

Develops the reverse-time marginal density `ProbabilityTheory.vpouRevMarginalDensity`, Stein
score `ProbabilityTheory.vpouScore`, reverse drift `ProbabilityTheory.vpouRevDrift`, and
backward space–time operator `ProbabilityTheory.vpouSpaceTimeOp` for the variance-preserving
Ornstein–Uhlenbeck (VP-OU) process on a finite-dimensional real inner product space `E`, together
with:

* Gaussian tail bounds, spatial $C^2$ regularity, and the backward Fokker–Planck equation for
  `ProbabilityTheory.vpouRevMarginalDensity`;
* the Tweedie score identity (`ProbabilityTheory.vpouScore_eq_tweedie`), $C^1$ regularity, and
  linear growth bounds for `ProbabilityTheory.vpouScore` and `ProbabilityTheory.vpouRevDrift`;
* linearity of `ProbabilityTheory.vpouSpaceTimeOp`;
* Doob's $h$-function `ProbabilityTheory.vpouDoobH`, its pointwise bounds, spatial $C^2$
  regularity, time differentiability (`ProbabilityTheory.hasDerivAt_vpouDoobH_time`), pointwise
  backward space–time harmonicity (`ProbabilityTheory.vpouSpaceTimeOp_vpouDoobH_eq_zero`), and
  uniform spatial gradient, Laplacian, and linear-growth time-derivative bounds.

All results are proved under standard Lean axioms.
-/

public section

noncomputable section

namespace ProbabilityTheory

open Filter MeasureTheory Real Set TauCeti
open scoped ContDiff ENNReal Gradient InnerProductSpace Laplacian MeasureTheory
  RealInnerProductSpace Topology

/-! ### Reverse marginal density, Stein score, reverse drift, and space–time operator -/

section RevDensity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]

/-- Reverse-time marginal VP-OU density `ρ_t(x) = p_{T - t}(x)` at horizon `T`. -/
def vpouRevMarginalDensity (p₀ : Measure E) (T t : ℝ) (x : E) : ℝ :=
  vpouMarginalDensity p₀ (T - t) x

/-- Defining formula for `vpouRevMarginalDensity`. -/
theorem vpouRevMarginalDensity_def (p₀ : Measure E) (T t : ℝ) :
    vpouRevMarginalDensity (E := E) p₀ T t = vpouMarginalDensity p₀ (T - t) := by rfl

/-- Pointwise evaluation of `vpouRevMarginalDensity`. -/
@[simp] theorem vpouRevMarginalDensity_apply (p₀ : Measure E) (T t : ℝ) (x : E) :
    vpouRevMarginalDensity p₀ T t x = vpouMarginalDensity p₀ (T - t) x := by rfl

/-- The reverse marginal density is nonnegative for `t < T`. -/
theorem vpouRevMarginalDensity_nonneg {p₀ : Measure E} {T t : ℝ} (ht : t < T) (x : E) :
    0 ≤ vpouRevMarginalDensity p₀ T t x :=
  vpouMarginalDensity_nonneg (sub_pos.mpr ht) x

section Borel

variable [BorelSpace E]

/-- The reverse marginal density is strictly positive everywhere for `t < T`. -/
theorem vpouRevMarginalDensity_pos {p₀ : Measure E} [IsProbabilityMeasure p₀]
    {T t : ℝ} (ht : t < T) (x : E) : 0 < vpouRevMarginalDensity p₀ T t x :=
  vpouMarginalDensity_pos (sub_pos.mpr ht) x

/-- Gaussian tail upper bound for `vpouRevMarginalDensity` when `p₀` is boundedly supported. -/
theorem vpouRevMarginalDensity_le_gaussian_tail {p₀ : Measure E} [IsProbabilityMeasure p₀]
    {R T t : ℝ} (ht : t < T) (hsupp : ∀ᵐ x₀ ∂p₀, ‖x₀‖ ≤ R) :
    ∃ C > 0, ∃ c > 0, ∀ x : E,
      vpouRevMarginalDensity p₀ T t x ≤ C * Real.exp (-c * ‖x‖ ^ 2) :=
  vpouMarginalDensity_le_gaussian_tail (sub_pos.mpr ht) hsupp

end Borel

section FiniteDim

variable [FiniteDimensional ℝ E] [BorelSpace E]

/-- Spatial `C²` regularity of `vpouRevMarginalDensity` for `t < T` when `p₀` is boundedly
supported. -/
theorem contDiff_two_vpouRevMarginalDensity_space {p₀ : Measure E} [IsProbabilityMeasure p₀]
    {R T t : ℝ} (ht : t < T) (hsupp : ∀ᵐ x₀ ∂p₀, ‖x₀‖ ≤ R) :
    ContDiff ℝ 2 (vpouRevMarginalDensity p₀ T t) :=
  contDiff_two_vpouMarginalDensity_space (sub_pos.mpr ht) hsupp

/-- Spatial continuity of `vpouRevMarginalDensity` for `t < T` when `p₀` is boundedly
supported. -/
theorem continuous_vpouRevMarginalDensity {p₀ : Measure E} [IsProbabilityMeasure p₀]
    {R T t : ℝ} (ht : t < T) (hsupp : ∀ᵐ x₀ ∂p₀, ‖x₀‖ ≤ R) :
    Continuous (vpouRevMarginalDensity p₀ T t) :=
  (contDiff_two_vpouRevMarginalDensity_space ht hsupp).continuous

/-- Backward Fokker–Planck PDE satisfied by `s ↦ vpouRevMarginalDensity p₀ T s x` for `t < T`. -/
theorem hasDerivAt_vpouRevMarginalDensity_fokkerPlanck {p₀ : Measure E} [IsProbabilityMeasure p₀]
    {R T t : ℝ} (ht : t < T) (hsupp : ∀ᵐ x₀ ∂p₀, ‖x₀‖ ≤ R) (x : E) :
    HasDerivAt (fun s : ℝ ↦ vpouRevMarginalDensity p₀ T s x)
      (-((Module.finrank ℝ E : ℝ) * vpouRevMarginalDensity p₀ T t x +
        ⟪x, ∇ (vpouRevMarginalDensity p₀ T t) x⟫_ℝ +
        Δ (vpouRevMarginalDensity p₀ T t) x)) t := by
  have hfp := hasDerivAt_vpouMarginalDensity_fokkerPlanck (sub_pos.mpr ht) hsupp x
  have hsub : HasDerivAt (fun s : ℝ ↦ T - s) (-1) t :=
    (hasDerivAt_const t T).sub (hasDerivAt_id t) |>.congr_deriv (by ring)
  have hcomp : HasDerivAt (fun s : ℝ ↦ vpouMarginalDensity p₀ (T - s) x)
      (((Module.finrank ℝ E : ℝ) * vpouMarginalDensity p₀ (T - t) x +
        ⟪x, ∇ (vpouMarginalDensity p₀ (T - t)) x⟫_ℝ +
        Δ (vpouMarginalDensity p₀ (T - t)) x) * (-1)) t :=
    hfp.comp t hsub
  simp only [vpouRevMarginalDensity_def]
  exact hcomp.congr_deriv (by ring)

end FiniteDim

end RevDensity

section ScoreAndDrift

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E]

/-- Reverse-time Stein score `∇ log ρ_t(x) = ρ_t(x)⁻¹ • ∇ ρ_t(x)`. -/
def vpouScore (p₀ : Measure E) (T t : ℝ) (x : E) : E :=
  (vpouRevMarginalDensity p₀ T t x)⁻¹ • ∇ (vpouRevMarginalDensity p₀ T t) x

/-- Defining formula for `vpouScore`. -/
theorem vpouScore_def (p₀ : Measure E) (T t : ℝ) :
    vpouScore (E := E) p₀ T t =
      fun x ↦ (vpouRevMarginalDensity p₀ T t x)⁻¹ • ∇ (vpouRevMarginalDensity p₀ T t) x := by rfl

/-- Pointwise evaluation of `vpouScore`. -/
@[simp] theorem vpouScore_apply (p₀ : Measure E) (T t : ℝ) (x : E) :
    vpouScore p₀ T t x =
      (vpouRevMarginalDensity p₀ T t x)⁻¹ • ∇ (vpouRevMarginalDensity p₀ T t) x := by rfl

/-- Reverse VP-OU drift `x + 2 ∇ log ρ_t(x)`. -/
def vpouRevDrift (p₀ : Measure E) (T t : ℝ) (x : E) : E :=
  x + (2 : ℝ) • vpouScore p₀ T t x

/-- Defining formula for `vpouRevDrift`. -/
theorem vpouRevDrift_def (p₀ : Measure E) (T t : ℝ) :
    vpouRevDrift (E := E) p₀ T t = fun x ↦ x + (2 : ℝ) • vpouScore p₀ T t x := by rfl

/-- Pointwise evaluation of `vpouRevDrift`. -/
@[simp] theorem vpouRevDrift_apply (p₀ : Measure E) (T t : ℝ) (x : E) :
    vpouRevDrift p₀ T t x = x + (2 : ℝ) • vpouScore p₀ T t x := by rfl

/-- Relation `∇ ρ_t(x) = ρ_t(x) • ∇ log ρ_t(x)` between the reverse density gradient and score. -/
theorem gradient_vpouRevMarginalDensity_eq_smul_vpouScore [BorelSpace E]
    {p₀ : Measure E} [IsProbabilityMeasure p₀] {T t : ℝ} (ht : t < T) (x : E) :
    ∇ (vpouRevMarginalDensity p₀ T t) x =
      vpouRevMarginalDensity p₀ T t x • vpouScore p₀ T t x := by
  have hpos := vpouRevMarginalDensity_pos (p₀ := p₀) ht x
  rw [vpouScore_apply, smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]

end ScoreAndDrift

section ScoreTweedie

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

private lemma integrable_vpouTransitionDensity_smul {p₀ : Measure E} [IsProbabilityMeasure p₀]
    {R τ : ℝ} (hτ : 0 < τ) (hsupp : ∀ᵐ x₀ ∂p₀, ‖x₀‖ ≤ R) (x : E) :
    Integrable (fun x₀ : E ↦ vpouTransitionDensity τ x₀ x • x₀) p₀ := by
  have hv : 0 < vpouVar τ := vpouVar_pos hτ
  set M := (2 * Real.pi * vpouVar τ) ^ (-(Module.finrank ℝ E : ℝ) / 2)
  have hM : 0 ≤ M := Real.rpow_nonneg (by positivity) _
  have hcont : Continuous (fun x₀ : E ↦ vpouTransitionDensity τ x₀ x • x₀) := by
    have h1 : Continuous (fun x₀ : E ↦ vpouTransitionDensity τ x₀ x) := by
      have heq : (fun x₀ : E ↦ vpouTransitionDensity τ x₀ x) =
          (TauCeti.heatKernel (vpouVar τ / 2)) ∘
            (fun x₀ : E ↦ x - vpouMeanCoeff τ • x₀) := by
        ext x₀; exact vpouTransitionDensity_apply τ x₀ x
      rw [heq]
      exact (TauCeti.contDiff_heatKernel (k := ⊤) (vpouVar τ / 2)).continuous.comp
        (continuous_const.sub (continuous_const.smul continuous_id))
    exact h1.smul continuous_id
  refine Integrable.of_bound hcont.aestronglyMeasurable (M * max R 0) ?_
  filter_upwards [hsupp] with x₀ hx₀
  rw [norm_smul, Real.norm_of_nonneg (vpouTransitionDensity_nonneg hτ x₀ x)]
  exact mul_le_mul (vpouTransitionDensity_le hτ x₀ x) (hx₀.trans (le_max_left _ _))
    (norm_nonneg _) hM

omit [FiniteDimensional ℝ E] in
private lemma integrable_vpouTransitionDensity_init_local {p₀ : Measure E}
    [IsProbabilityMeasure p₀] {τ : ℝ} (hτ : 0 < τ) (x : E) :
    Integrable (fun x₀ : E ↦ vpouTransitionDensity τ x₀ x) p₀ := by
  have hcont : Continuous (fun x₀ : E ↦ vpouTransitionDensity τ x₀ x) := by
    have heq : (fun x₀ : E ↦ vpouTransitionDensity τ x₀ x) =
        (TauCeti.heatKernel (vpouVar τ / 2)) ∘ (fun x₀ : E ↦ x - vpouMeanCoeff τ • x₀) := by
      ext x₀; exact vpouTransitionDensity_apply τ x₀ x
    rw [heq]
    exact (TauCeti.contDiff_heatKernel (k := ⊤) (vpouVar τ / 2)).continuous.comp
      (continuous_const.sub (continuous_const.smul continuous_id))
  refine Integrable.of_bound hcont.aestronglyMeasurable
    ((2 * Real.pi * vpouVar τ) ^ (-(Module.finrank ℝ E : ℝ) / 2)) ?_
  exact Eventually.of_forall fun x₀ ↦ by
    rw [Real.norm_of_nonneg (vpouTransitionDensity_nonneg hτ x₀ x)]
    exact vpouTransitionDensity_le hτ x₀ x

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
private lemma nonneg_of_ae_norm_le {p₀ : Measure E} [IsProbabilityMeasure p₀]
    {R : ℝ} (hsupp : ∀ᵐ x₀ ∂p₀, ‖x₀‖ ≤ R) : 0 ≤ R := by
  obtain ⟨x₀, hx₀⟩ := hsupp.exists
  exact (norm_nonneg x₀).trans hx₀

/-- Tweedie identity expressing the VP-OU Stein score in terms of the posterior mean of `x₀`. -/
theorem vpouScore_eq_tweedie {p₀ : Measure E} [IsProbabilityMeasure p₀]
    {R T t : ℝ} (ht : t < T) (hsupp : ∀ᵐ x₀ ∂p₀, ‖x₀‖ ≤ R) (x : E) :
    vpouScore p₀ T t x = -(vpouVar (T - t))⁻¹ • (x - vpouMeanCoeff (T - t) •
      ((vpouRevMarginalDensity p₀ T t x)⁻¹ •
        ∫ x₀, vpouTransitionDensity (T - t) x₀ x • x₀ ∂p₀)) := by
  set τ : ℝ := T - t
  have hτ : 0 < τ := sub_pos.mpr ht
  set D : ℝ := vpouRevMarginalDensity p₀ T t x
  have hD : 0 < D := vpouRevMarginalDensity_pos ht x
  have hint_p : Integrable (fun x₀ : E ↦ vpouTransitionDensity τ x₀ x) p₀ :=
    integrable_vpouTransitionDensity_init_local hτ x
  have hint_px := integrable_vpouTransitionDensity_smul hτ hsupp x
  have hgrad : ∇ (vpouRevMarginalDensity p₀ T t) x =
      -(vpouVar τ)⁻¹ • (D • x - vpouMeanCoeff τ •
        ∫ x₀, vpouTransitionDensity τ x₀ x • x₀ ∂p₀) := by
    rw [vpouRevMarginalDensity_def, gradient_vpouMarginalDensity hτ hsupp x]
    have hpt : (fun x₀ : E ↦ ∇ (fun y : E ↦ vpouTransitionDensity τ x₀ y) x) =
        fun x₀ : E ↦ -(vpouVar τ)⁻¹ • (vpouTransitionDensity τ x₀ x • x -
          vpouMeanCoeff τ • (vpouTransitionDensity τ x₀ x • x₀)) := by
      ext x₀
      rw [gradient_vpouTransitionDensity hτ x₀ x]
      simp only [smul_sub, smul_smul]
      congr 2; ring
    have hint1 : Integrable (fun x₀ : E ↦ vpouTransitionDensity τ x₀ x • x) p₀ :=
      hint_p.smul_const x
    have hint2 : Integrable (fun x₀ : E ↦ vpouMeanCoeff τ •
        (vpouTransitionDensity τ x₀ x • x₀)) p₀ :=
      hint_px.smul (vpouMeanCoeff τ)
    rw [hpt, integral_smul, integral_sub hint1 hint2, integral_smul_const, integral_smul,
      ← vpouMarginalDensity_apply, ← vpouRevMarginalDensity_apply]
  rw [vpouScore_apply, hgrad, smul_smul, mul_comm D⁻¹ (-(vpouVar τ)⁻¹), ← smul_smul]
  congr 1
  rw [smul_sub, smul_smul, inv_mul_cancel₀ hD.ne', one_smul, smul_comm D⁻¹ (vpouMeanCoeff τ)]

private lemma norm_vpouPosteriorMean_le {p₀ : Measure E} [IsProbabilityMeasure p₀]
    {R T t : ℝ} (ht : t < T) (hsupp : ∀ᵐ x₀ ∂p₀, ‖x₀‖ ≤ R) (x : E) :
    ‖(vpouRevMarginalDensity p₀ T t x)⁻¹ •
      ∫ x₀, vpouTransitionDensity (T - t) x₀ x • x₀ ∂p₀‖ ≤ R := by
  set τ : ℝ := T - t
  have hτ : 0 < τ := sub_pos.mpr ht
  set D : ℝ := vpouRevMarginalDensity p₀ T t x
  have hD : 0 < D := vpouRevMarginalDensity_pos ht x
  have hint_p : Integrable (fun x₀ : E ↦ vpouTransitionDensity τ x₀ x) p₀ :=
    integrable_vpouTransitionDensity_init_local hτ x
  have hnorm_int : ‖∫ x₀, vpouTransitionDensity τ x₀ x • x₀ ∂p₀‖ ≤ D * R := by
    calc ‖∫ x₀, vpouTransitionDensity τ x₀ x • x₀ ∂p₀‖
        ≤ ∫ x₀, ‖vpouTransitionDensity τ x₀ x • x₀‖ ∂p₀ := norm_integral_le_integral_norm _
      _ ≤ ∫ x₀, vpouTransitionDensity τ x₀ x * R ∂p₀ := by
          refine integral_mono_ae ?_ (hint_p.mul_const R) ?_
          · exact (integrable_vpouTransitionDensity_smul hτ hsupp x).norm
          · filter_upwards [hsupp] with x₀ hx₀
            rw [norm_smul, Real.norm_of_nonneg (vpouTransitionDensity_nonneg hτ x₀ x)]
            exact mul_le_mul_of_nonneg_left hx₀ (vpouTransitionDensity_nonneg hτ x₀ x)
      _ = D * R := by
          rw [integral_mul_const, ← vpouMarginalDensity_apply, ← vpouRevMarginalDensity_apply]
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hD.le)]
  calc D⁻¹ * ‖∫ x₀, vpouTransitionDensity τ x₀ x • x₀ ∂p₀‖
      ≤ D⁻¹ * (D * R) := mul_le_mul_of_nonneg_left hnorm_int (inv_nonneg.mpr hD.le)
    _ = R := by rw [← mul_assoc, inv_mul_cancel₀ hD.ne', one_mul]

/-- Linear growth bound on the reverse VP-OU score when `p₀` is supported in a closed ball
of radius `R`. -/
theorem norm_vpouScore_le {p₀ : Measure E} [IsProbabilityMeasure p₀]
    {R T t : ℝ} (ht : t < T) (hsupp : ∀ᵐ x₀ ∂p₀, ‖x₀‖ ≤ R) (x : E) :
    ‖vpouScore p₀ T t x‖ ≤ (vpouVar (T - t))⁻¹ * (‖x‖ + R) := by
  set τ : ℝ := T - t
  have hτ : 0 < τ := sub_pos.mpr ht
  have hv : 0 < vpouVar τ := vpouVar_pos hτ
  have hR : 0 ≤ R := nonneg_of_ae_norm_le hsupp
  set μ_post : E := (vpouRevMarginalDensity p₀ T t x)⁻¹ •
    ∫ x₀, vpouTransitionDensity τ x₀ x • x₀ ∂p₀
  have hpost_norm : ‖μ_post‖ ≤ R := norm_vpouPosteriorMean_le ht hsupp x
  rw [vpouScore_eq_tweedie ht hsupp x, norm_smul, Real.norm_eq_abs, abs_neg,
    abs_of_pos (inv_pos.mpr hv)]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hv.le)
  calc ‖x - vpouMeanCoeff τ • μ_post‖
      ≤ ‖x‖ + ‖vpouMeanCoeff τ • μ_post‖ := norm_sub_le _ _
    _ = ‖x‖ + vpouMeanCoeff τ * ‖μ_post‖ := by
        rw [norm_smul, Real.norm_of_nonneg (vpouMeanCoeff_nonneg τ)]
    _ ≤ ‖x‖ + 1 * R := by
        gcongr
        exact vpouMeanCoeff_le_one hτ.le
    _ = ‖x‖ + R := by rw [one_mul]

/-- Linear growth bound on `x + vpouScore p₀ T t x` when `p₀` is supported in a closed ball
of radius `R`. -/
theorem norm_add_vpouScore_le {p₀ : Measure E} [IsProbabilityMeasure p₀]
    {R T t : ℝ} (ht : t < T) (hsupp : ∀ᵐ x₀ ∂p₀, ‖x₀‖ ≤ R) (x : E) :
    ‖x + vpouScore p₀ T t x‖ ≤ (vpouVar (T - t))⁻¹ * (‖x‖ + R) := by
  set τ : ℝ := T - t
  have hτ : 0 < τ := sub_pos.mpr ht
  have hv : 0 < vpouVar τ := vpouVar_pos hτ
  have hv1 : vpouVar τ < 1 := vpouVar_lt_one τ
  have hR : 0 ≤ R := nonneg_of_ae_norm_le hsupp
  set μ_post : E := (vpouRevMarginalDensity p₀ T t x)⁻¹ •
    ∫ x₀, vpouTransitionDensity τ x₀ x • x₀ ∂p₀
  have hpost_norm : ‖μ_post‖ ≤ R := norm_vpouPosteriorMean_le ht hsupp x
  have hdecomp : x + vpouScore p₀ T t x =
      (1 - (vpouVar τ)⁻¹) • x + ((vpouVar τ)⁻¹ * vpouMeanCoeff τ) • μ_post := by
    rw [vpouScore_eq_tweedie ht hsupp x, neg_smul, smul_sub, sub_eq_add_neg, smul_smul]
    simp only [sub_smul, one_smul]
    abel
  have h1_lt_inv : 1 < (vpouVar τ)⁻¹ := (one_lt_inv₀ hv).mpr hv1
  have habs_coeff : |1 - (vpouVar τ)⁻¹| ≤ (vpouVar τ)⁻¹ := by
    rw [abs_of_nonpos (by linarith)]
    linarith
  rw [hdecomp]
  calc ‖(1 - (vpouVar τ)⁻¹) • x + ((vpouVar τ)⁻¹ * vpouMeanCoeff τ) • μ_post‖
      ≤ ‖(1 - (vpouVar τ)⁻¹) • x‖ + ‖((vpouVar τ)⁻¹ * vpouMeanCoeff τ) • μ_post‖ :=
        norm_add_le _ _
    _ = |1 - (vpouVar τ)⁻¹| * ‖x‖ + ((vpouVar τ)⁻¹ * vpouMeanCoeff τ) * ‖μ_post‖ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs,
          Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr hv.le) (vpouMeanCoeff_nonneg τ))]
    _ ≤ (vpouVar τ)⁻¹ * ‖x‖ + ((vpouVar τ)⁻¹ * 1) * R := by
        gcongr
        exact vpouMeanCoeff_le_one hτ.le
    _ = (vpouVar τ)⁻¹ * (‖x‖ + R) := by ring

/-- `C¹` spatial regularity of `vpouScore` for `t < T` when `p₀` is boundedly supported. -/
theorem contDiff_one_vpouScore {p₀ : Measure E} [IsProbabilityMeasure p₀]
    {R T t : ℝ} (ht : t < T) (hsupp : ∀ᵐ x₀ ∂p₀, ‖x₀‖ ≤ R) :
    ContDiff ℝ 1 (vpouScore p₀ T t) := by
  have hC2 := contDiff_two_vpouRevMarginalDensity_space ht hsupp
  have hinv : ContDiff ℝ 1 (fun x : E ↦ (vpouRevMarginalDensity p₀ T t x)⁻¹) :=
    (hC2.of_le (by norm_num)).inv fun x ↦ (vpouRevMarginalDensity_pos ht x).ne'
  have hgrad : ContDiff ℝ 1 (∇ (vpouRevMarginalDensity p₀ T t)) := by
    have hf : ContDiff ℝ 1 (fderiv ℝ (vpouRevMarginalDensity p₀ T t)) :=
      hC2.fderiv_right (by norm_num)
    have heq : ∇ (vpouRevMarginalDensity p₀ T t) =
        (InnerProductSpace.toDual ℝ E).symm ∘ fderiv ℝ (vpouRevMarginalDensity p₀ T t) := rfl
    rw [heq]
    exact (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearMap.contDiff.comp hf
  rw [vpouScore_def]
  exact hinv.smul hgrad

/-- Spatial continuity of `vpouScore` for `t < T` when `p₀` is boundedly supported. -/
theorem continuous_vpouScore {p₀ : Measure E} [IsProbabilityMeasure p₀]
    {R T t : ℝ} (ht : t < T) (hsupp : ∀ᵐ x₀ ∂p₀, ‖x₀‖ ≤ R) :
    Continuous (vpouScore p₀ T t) :=
  (contDiff_one_vpouScore ht hsupp).continuous

/-- `C¹` spatial regularity of `vpouRevDrift` for `t < T` when `p₀` is boundedly supported. -/
theorem contDiff_one_vpouRevDrift {p₀ : Measure E} [IsProbabilityMeasure p₀]
    {R T t : ℝ} (ht : t < T) (hsupp : ∀ᵐ x₀ ∂p₀, ‖x₀‖ ≤ R) :
    ContDiff ℝ 1 (vpouRevDrift p₀ T t) := by
  rw [vpouRevDrift_def]
  exact contDiff_id.add (contDiff_const.smul (contDiff_one_vpouScore ht hsupp))

/-- Spatial continuity of `vpouRevDrift` for `t < T` when `p₀` is boundedly supported. -/
theorem continuous_vpouRevDrift {p₀ : Measure E} [IsProbabilityMeasure p₀]
    {R T t : ℝ} (ht : t < T) (hsupp : ∀ᵐ x₀ ∂p₀, ‖x₀‖ ≤ R) :
    Continuous (vpouRevDrift p₀ T t) :=
  (contDiff_one_vpouRevDrift ht hsupp).continuous

/-- Linear growth bound on `vpouRevDrift` when `p₀` is supported in a closed ball of radius `R`.
-/
theorem norm_vpouRevDrift_le {p₀ : Measure E} [IsProbabilityMeasure p₀]
    {R T t : ℝ} (ht : t < T) (hsupp : ∀ᵐ x₀ ∂p₀, ‖x₀‖ ≤ R) (x : E) :
    ‖vpouRevDrift p₀ T t x‖ ≤ ‖x‖ + 2 * (vpouVar (T - t))⁻¹ * (‖x‖ + R) := by
  rw [vpouRevDrift_apply]
  calc ‖x + (2 : ℝ) • vpouScore p₀ T t x‖
      ≤ ‖x‖ + ‖(2 : ℝ) • vpouScore p₀ T t x‖ := norm_add_le _ _
    _ = ‖x‖ + 2 * ‖vpouScore p₀ T t x‖ := by rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    _ ≤ ‖x‖ + 2 * ((vpouVar (T - t))⁻¹ * (‖x‖ + R)) := by
        gcongr; exact norm_vpouScore_le ht hsupp x
    _ = ‖x‖ + 2 * (vpouVar (T - t))⁻¹ * (‖x‖ + R) := by ring

end ScoreTweedie

section SpaceTimeOp

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E]

/-- Backward VP-OU space–time differential operator
`∂_t h + ⟪x + 2 ∇ log ρ_t(x), ∇ h⟫ + Δ h`. -/
def vpouSpaceTimeOp (p₀ : Measure E) (T : ℝ) (h : ℝ → E → ℝ) (t : ℝ) (x : E) : ℝ :=
  deriv (fun s ↦ h s x) t + ⟪vpouRevDrift p₀ T t x, ∇ (h t) x⟫_ℝ + Δ (h t) x

/-- Defining formula for `vpouSpaceTimeOp`. -/
theorem vpouSpaceTimeOp_def (p₀ : Measure E) (T : ℝ) (h : ℝ → E → ℝ) :
    vpouSpaceTimeOp p₀ T h = fun t x ↦
      deriv (fun s ↦ h s x) t + ⟪vpouRevDrift p₀ T t x, ∇ (h t) x⟫_ℝ + Δ (h t) x := by rfl

/-- Pointwise evaluation of `vpouSpaceTimeOp`. -/
@[simp] theorem vpouSpaceTimeOp_apply (p₀ : Measure E) (T : ℝ) (h : ℝ → E → ℝ) (t : ℝ) (x : E) :
    vpouSpaceTimeOp p₀ T h t x =
      deriv (fun s ↦ h s x) t + ⟪vpouRevDrift p₀ T t x, ∇ (h t) x⟫_ℝ + Δ (h t) x := by rfl

omit [MeasurableSpace E] in
private lemma gradient_add_apply {f₁ f₂ : E → ℝ} {x : E}
    (h₁ : DifferentiableAt ℝ f₁ x) (h₂ : DifferentiableAt ℝ f₂ x) :
    ∇ (f₁ + f₂) x = ∇ f₁ x + ∇ f₂ x :=
  (InnerProductSpace.toDual ℝ E).injective <| by
    rw [toDual_gradient, map_add, toDual_gradient, toDual_gradient, fderiv_add h₁ h₂]

omit [MeasurableSpace E] in
private lemma gradient_neg_apply {f : E → ℝ} {x : E} :
    ∇ (-f) x = -∇ f x :=
  (InnerProductSpace.toDual ℝ E).injective <| by
    rw [toDual_gradient, map_neg, toDual_gradient, fderiv_neg]

omit [MeasurableSpace E] in
private lemma gradient_sub_apply {f₁ f₂ : E → ℝ} {x : E}
    (h₁ : DifferentiableAt ℝ f₁ x) (h₂ : DifferentiableAt ℝ f₂ x) :
    ∇ (f₁ - f₂) x = ∇ f₁ x - ∇ f₂ x :=
  (InnerProductSpace.toDual ℝ E).injective <| by
    rw [toDual_gradient, map_sub, toDual_gradient, toDual_gradient, fderiv_sub h₁ h₂]

omit [MeasurableSpace E] in
private lemma gradient_smul_apply {c : ℝ} {f : E → ℝ} {x : E}
    (h : DifferentiableAt ℝ f x) :
    ∇ (c • f) x = c • ∇ f x :=
  (InnerProductSpace.toDual ℝ E).injective <| by
    rw [toDual_gradient, map_smul, toDual_gradient, fderiv_const_smul h c]

/-- Additivity of `vpouSpaceTimeOp` under time differentiability and `C²` spatial regularity at
`(t, x)`. -/
theorem vpouSpaceTimeOp_add {p₀ : Measure E} {T t : ℝ} {x : E} {h₁ h₂ : ℝ → E → ℝ}
    (ht₁ : DifferentiableAt ℝ (fun s ↦ h₁ s x) t)
    (ht₂ : DifferentiableAt ℝ (fun s ↦ h₂ s x) t)
    (hx₁ : ContDiffAt ℝ 2 (h₁ t) x) (hx₂ : ContDiffAt ℝ 2 (h₂ t) x) :
    vpouSpaceTimeOp p₀ T (h₁ + h₂) t x =
      vpouSpaceTimeOp p₀ T h₁ t x + vpouSpaceTimeOp p₀ T h₂ t x := by
  have hd₁ : DifferentiableAt ℝ (h₁ t) x := hx₁.differentiableAt (by norm_num)
  have hd₂ : DifferentiableAt ℝ (h₂ t) x := hx₂.differentiableAt (by norm_num)
  simp only [vpouSpaceTimeOp_apply, Pi.add_apply]
  change deriv ((fun s ↦ h₁ s x) + (fun s ↦ h₂ s x)) t +
      ⟪vpouRevDrift p₀ T t x, ∇ (h₁ t + h₂ t) x⟫_ℝ + Δ (h₁ t + h₂ t) x = _
  rw [deriv_add ht₁ ht₂, gradient_add_apply hd₁ hd₂, hx₁.laplacian_add hx₂, inner_add_right]
  ring

/-- Negation equivariance of `vpouSpaceTimeOp`. -/
theorem vpouSpaceTimeOp_neg (p₀ : Measure E) (T : ℝ) (h : ℝ → E → ℝ) (t : ℝ) (x : E) :
    vpouSpaceTimeOp p₀ T (-h) t x = -vpouSpaceTimeOp p₀ T h t x := by
  simp only [vpouSpaceTimeOp_apply, Pi.neg_apply]
  change deriv (-(fun s ↦ h s x)) t +
      ⟪vpouRevDrift p₀ T t x, ∇ (-h t) x⟫_ℝ + Δ (-h t) x = _
  rw [deriv.neg, gradient_neg_apply, InnerProductSpace.laplacian_neg, Pi.neg_apply,
    inner_neg_right]
  ring

/-- Subtraction compatibility of `vpouSpaceTimeOp`. -/
theorem vpouSpaceTimeOp_sub {p₀ : Measure E} {T t : ℝ} {x : E} {h₁ h₂ : ℝ → E → ℝ}
    (ht₁ : DifferentiableAt ℝ (fun s ↦ h₁ s x) t)
    (ht₂ : DifferentiableAt ℝ (fun s ↦ h₂ s x) t)
    (hx₁ : ContDiffAt ℝ 2 (h₁ t) x) (hx₂ : ContDiffAt ℝ 2 (h₂ t) x) :
    vpouSpaceTimeOp p₀ T (h₁ - h₂) t x =
      vpouSpaceTimeOp p₀ T h₁ t x - vpouSpaceTimeOp p₀ T h₂ t x := by
  rw [sub_eq_add_neg, vpouSpaceTimeOp_add ht₁ ht₂.neg hx₁ hx₂.neg, vpouSpaceTimeOp_neg,
    sub_eq_add_neg]

/-- Scalar homogeneity of `vpouSpaceTimeOp` under time differentiability and `C²` spatial
regularity at `(t, x)`. -/
theorem vpouSpaceTimeOp_smul {p₀ : Measure E} {T t : ℝ} {x : E} (c : ℝ) {h : ℝ → E → ℝ}
    (ht : DifferentiableAt ℝ (fun s ↦ h s x) t) (hx : ContDiffAt ℝ 2 (h t) x) :
    vpouSpaceTimeOp p₀ T (c • h) t x = c * vpouSpaceTimeOp p₀ T h t x := by
  have hd : DifferentiableAt ℝ (h t) x := hx.differentiableAt (by norm_num)
  simp only [vpouSpaceTimeOp_apply]
  change deriv (fun s ↦ c * h s x) t +
      ⟪vpouRevDrift p₀ T t x, ∇ (c • h t) x⟫_ℝ + Δ (c • h t) x = _
  rw [deriv_const_mul c ht, gradient_smul_apply hd, InnerProductSpace.laplacian_smul c hx,
    inner_smul_right, smul_eq_mul]
  ring

end SpaceTimeOp

/-! ### Doob's $h$-function and analytical space–time harmonicity -/

section DoobH

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]

/-- Doob's $h$-function `h^*(t, x) = E[w(X_T) | X_t = x]` for the VP-OU bridge, extended by
`w(x)` for `t ≥ T`. -/
def vpouDoobH (p₀ : Measure E) (w : E → ℝ) (T t : ℝ) (x : E) : ℝ :=
  if t < T then vpouWeightedDensity p₀ w (T - t) x / vpouRevMarginalDensity p₀ T t x else w x

/-- Defining formula for `vpouDoobH`. -/
theorem vpouDoobH_def (p₀ : Measure E) (w : E → ℝ) (T : ℝ) :
    vpouDoobH (E := E) p₀ w T = fun t x ↦
      if t < T then vpouWeightedDensity p₀ w (T - t) x / vpouRevMarginalDensity p₀ T t x else w x :=
  by rfl

/-- Pointwise evaluation of `vpouDoobH`. -/
theorem vpouDoobH_apply (p₀ : Measure E) (w : E → ℝ) (T t : ℝ) (x : E) :
    vpouDoobH p₀ w T t x =
      if t < T then vpouWeightedDensity p₀ w (T - t) x / vpouRevMarginalDensity p₀ T t x else w x :=
  by rfl

/-- Evaluation of `vpouDoobH` for `t < T`. -/
@[simp] theorem vpouDoobH_of_lt (p₀ : Measure E) (w : E → ℝ) {T t : ℝ} (ht : t < T) (x : E) :
    vpouDoobH p₀ w T t x = vpouWeightedDensity p₀ w (T - t) x / vpouRevMarginalDensity p₀ T t x :=
  ite_eq_left_iff.mpr fun h ↦ (h ht).elim

/-- Evaluation of `vpouDoobH` for `T ≤ t`. -/
@[simp] theorem vpouDoobH_of_ge (p₀ : Measure E) (w : E → ℝ) {T t : ℝ} (ht : T ≤ t) (x : E) :
    vpouDoobH p₀ w T t x = w x :=
  ite_eq_right_iff.mpr fun h ↦ (not_lt_of_ge ht h).elim

/-- Terminal value of `vpouDoobH` at `t = T`. -/
theorem vpouDoobH_terminal (p₀ : Measure E) (w : E → ℝ) (T : ℝ) (x : E) :
    vpouDoobH p₀ w T T x = w x :=
  vpouDoobH_of_ge p₀ w le_rfl x

/-- Nonnegativity of `vpouDoobH` for `t < T` when `0 ≤ w` a.e. under `p₀`. -/
theorem vpouDoobH_nonneg {p₀ : Measure E} {w : E → ℝ} {T t : ℝ}
    (ht : t < T) (hw_nonneg : ∀ᵐ x₀ ∂p₀, 0 ≤ w x₀) (x : E) :
    0 ≤ vpouDoobH p₀ w T t x := by
  rw [vpouDoobH_of_lt p₀ w ht x]
  refine div_nonneg ?_ (vpouRevMarginalDensity_nonneg ht x)
  rw [vpouWeightedDensity_apply]
  refine integral_nonneg_of_ae ?_
  filter_upwards [hw_nonneg] with x₀ hx₀
  exact mul_nonneg hx₀ (vpouTransitionDensity_nonneg (sub_pos.mpr ht) x₀ x)

section DoobHBounds

variable [BorelSpace E]

/-- Strict positivity of `vpouDoobH` for `t < T` when `0 < w ≤ B` a.e. under `p₀`. -/
theorem vpouDoobH_pos {p₀ : Measure E} [IsProbabilityMeasure p₀] {w : E → ℝ} {B T t : ℝ}
    (ht : t < T) (hw_meas : AEStronglyMeasurable w p₀) (hw_pos : ∀ᵐ x₀ ∂p₀, 0 < w x₀)
    (hw_le : ∀ᵐ x₀ ∂p₀, w x₀ ≤ B) (x : E) : 0 < vpouDoobH p₀ w T t x := by
  rw [vpouDoobH_of_lt p₀ w ht x]
  exact div_pos (vpouWeightedDensity_pos (sub_pos.mpr ht) hw_meas hw_pos hw_le x)
    (vpouRevMarginalDensity_pos ht x)

/-- Upper bound `vpouDoobH p₀ w T t x ≤ B` for `t < T` when `0 ≤ w ≤ B` a.e. under `p₀`. -/
theorem vpouDoobH_le {p₀ : Measure E} [IsProbabilityMeasure p₀] {w : E → ℝ} {B T t : ℝ}
    (ht : t < T) (hw_meas : AEStronglyMeasurable w p₀) (hw_nonneg : ∀ᵐ x₀ ∂p₀, 0 ≤ w x₀)
    (hw_le : ∀ᵐ x₀ ∂p₀, w x₀ ≤ B) (x : E) : vpouDoobH p₀ w T t x ≤ B := by
  rw [vpouDoobH_of_lt p₀ w ht x, div_le_iff₀ (vpouRevMarginalDensity_pos ht x)]
  exact vpouWeightedDensity_le (sub_pos.mpr ht) hw_meas hw_nonneg hw_le x

/-- Absolute bound `|vpouDoobH p₀ w T t x| ≤ B` for `t < T` when `|w| ≤ B` a.e. under `p₀`. -/
theorem abs_vpouDoobH_le {p₀ : Measure E} [IsProbabilityMeasure p₀] {w : E → ℝ} {B T t : ℝ}
    (ht : t < T) (hw_meas : AEStronglyMeasurable w p₀) (hw_bdd : ∀ᵐ x₀ ∂p₀, |w x₀| ≤ B)
    (x : E) : |vpouDoobH p₀ w T t x| ≤ B := by
  set τ : ℝ := T - t
  have hτ : 0 < τ := sub_pos.mpr ht
  have hD : 0 < vpouRevMarginalDensity p₀ T t x := vpouRevMarginalDensity_pos ht x
  rw [vpouDoobH_of_lt p₀ w ht x, abs_div, abs_of_pos hD, div_le_iff₀ hD]
  have hw_abs : AEStronglyMeasurable (fun x₀ ↦ |w x₀|) p₀ := hw_meas.norm
  have hle : vpouWeightedDensity p₀ (fun x₀ ↦ |w x₀|) τ x ≤
      B * vpouRevMarginalDensity p₀ T t x :=
    vpouWeightedDensity_le hτ hw_abs (Eventually.of_forall fun _ ↦ abs_nonneg _) hw_bdd x
  refine (le_trans ?_ hle)
  rw [vpouWeightedDensity_apply, vpouWeightedDensity_apply]
  calc |∫ x₀, w x₀ * vpouTransitionDensity τ x₀ x ∂p₀|
      ≤ ∫ x₀, ‖w x₀ * vpouTransitionDensity τ x₀ x‖ ∂p₀ :=
        norm_integral_le_integral_norm (fun x₀ ↦ w x₀ * vpouTransitionDensity τ x₀ x)
    _ = ∫ x₀, |w x₀| * vpouTransitionDensity τ x₀ x ∂p₀ := by
        refine integral_congr_ae (Eventually.of_forall fun x₀ ↦ ?_)
        dsimp only
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (vpouTransitionDensity_nonneg hτ x₀ x)]

end DoobHBounds

section DoobHHarmonic

variable [FiniteDimensional ℝ E] [BorelSpace E]

/-- Spatial `C²` regularity of `vpouDoobH p₀ w T t` for `t < T`. -/
theorem contDiff_two_vpouDoobH_space {p₀ : Measure E} [IsProbabilityMeasure p₀]
    {w : E → ℝ} {R B T t : ℝ} (ht : t < T) (hsupp : ∀ᵐ x₀ ∂p₀, ‖x₀‖ ≤ R)
    (hw_meas : AEStronglyMeasurable w p₀) (hw_bdd : ∀ᵐ x₀ ∂p₀, |w x₀| ≤ B) :
    ContDiff ℝ 2 (vpouDoobH p₀ w T t) := by
  have heq : vpouDoobH p₀ w T t =
      fun x ↦ vpouWeightedDensity p₀ w (T - t) x / vpouRevMarginalDensity p₀ T t x := by
    ext x; exact vpouDoobH_of_lt p₀ w ht x
  rw [heq]
  exact (contDiff_two_vpouWeightedDensity_space (sub_pos.mpr ht) hsupp hw_meas hw_bdd).div
    (contDiff_two_vpouRevMarginalDensity_space ht hsupp)
    fun x ↦ (vpouRevMarginalDensity_pos ht x).ne'

/-- Explicit time derivative of `s ↦ vpouDoobH p₀ w T s x` at `t < T`. -/
theorem hasDerivAt_vpouDoobH_time {p₀ : Measure E} [IsProbabilityMeasure p₀]
    {w : E → ℝ} {R B T t : ℝ} (ht : t < T) (hsupp : ∀ᵐ x₀ ∂p₀, ‖x₀‖ ≤ R)
    (hw_meas : AEStronglyMeasurable w p₀) (hw_bdd : ∀ᵐ x₀ ∂p₀, |w x₀| ≤ B) (x : E) :
    HasDerivAt (fun s : ℝ ↦ vpouDoobH p₀ w T s x)
      (-⟪vpouRevDrift p₀ T t x, ∇ (vpouDoobH p₀ w T t) x⟫_ℝ - Δ (vpouDoobH p₀ w T t) x) t := by
  set N : ℝ → E → ℝ := fun s y ↦ vpouWeightedDensity p₀ w (T - s) y
  set D : ℝ → E → ℝ := fun s y ↦ vpouRevMarginalDensity p₀ T s y
  have hsub : HasDerivAt (fun s : ℝ ↦ T - s) (-1) t := by
    exact (hasDerivAt_const t T).sub (hasDerivAt_id t) |>.congr_deriv (by ring)
  have hN_fp : HasDerivAt (fun s : ℝ ↦ N s x)
      (-((Module.finrank ℝ E : ℝ) * N t x + ⟪x, ∇ (N t) x⟫_ℝ + Δ (N t) x)) t := by
    have hcomp := (hasDerivAt_vpouWeightedDensity_fokkerPlanck (sub_pos.mpr ht) hsupp hw_meas hw_bdd
      x).comp t hsub
    exact hcomp.congr_deriv (by dsimp only [N]; ring)
  have hD_fp := hasDerivAt_vpouRevMarginalDensity_fokkerPlanck ht hsupp x
  have hD_pos : 0 < D t x := vpouRevMarginalDensity_pos ht x
  have hquot : HasDerivAt (fun s : ℝ ↦ N s x / D s x)
      (((-((Module.finrank ℝ E : ℝ) * N t x + ⟪x, ∇ (N t) x⟫_ℝ + Δ (N t) x)) * D t x -
        N t x * (-((Module.finrank ℝ E : ℝ) * D t x + ⟪x, ∇ (D t) x⟫_ℝ + Δ (D t) x))) /
        D t x ^ 2) t :=
    hN_fp.div hD_fp hD_pos.ne'
  have hev : (fun s : ℝ ↦ vpouDoobH p₀ w T s x) =ᶠ[𝓝 t] fun s : ℝ ↦ N s x / D s x := by
    filter_upwards [isOpen_Iio.mem_nhds ht] with s hs
    exact vpouDoobH_of_lt p₀ w hs x
  have hderiv_raw := hquot.congr_of_eventuallyEq hev
  -- Relate derivatives of `N t = h_t * D t` via product rules.
  set h_t : E → ℝ := vpouDoobH p₀ w T t
  have hh_C2 : ContDiff ℝ 2 h_t := contDiff_two_vpouDoobH_space ht hsupp hw_meas hw_bdd
  have hD_C2 : ContDiff ℝ 2 (D t) := contDiff_two_vpouRevMarginalDensity_space ht hsupp
  have hN_eq : N t = fun y : E ↦ h_t y * D t y := by
    ext y
    have hDy : D t y ≠ 0 := (vpouRevMarginalDensity_pos ht y).ne'
    dsimp only [h_t, N, D]
    rw [vpouDoobH_of_lt p₀ w ht y, div_mul_cancel₀ _ hDy]
  have hgrad_N : ∇ (N t) x = h_t x • ∇ (D t) x + D t x • ∇ h_t x := by
    have hh_d : DifferentiableAt ℝ h_t x := hh_C2.contDiffAt.differentiableAt (by norm_num)
    have hD_d : DifferentiableAt ℝ (D t) x := hD_C2.contDiffAt.differentiableAt (by norm_num)
    have hf : fderiv ℝ (fun y ↦ h_t y * D t y) x =
        h_t x • fderiv ℝ (D t) x + D t x • fderiv ℝ h_t x :=
      (hh_d.hasFDerivAt.mul hD_d.hasFDerivAt).fderiv
    exact (InnerProductSpace.toDual ℝ E).injective <| by
      rw [toDual_gradient, hN_eq, hf, map_add, map_smul, map_smul, toDual_gradient,
        toDual_gradient]
  have hlap_N : Δ (N t) x =
      h_t x * Δ (D t) x + 2 * ⟪∇ h_t x, ∇ (D t) x⟫_ℝ + D t x * Δ h_t x := by
    rw [hN_eq]
    exact hh_C2.contDiffAt.laplacian_fun_mul hD_C2.contDiffAt
  have hgrad_D : ∇ (D t) x = D t x • vpouScore p₀ T t x :=
    gradient_vpouRevMarginalDensity_eq_smul_vpouScore ht x
  have hNt_val : N t x = h_t x * D t x := congrFun hN_eq x
  refine hderiv_raw.congr_deriv ?_
  rw [hNt_val, hgrad_N, hlap_N, hgrad_D]
  simp only [vpouRevDrift_apply, inner_add_left, inner_add_right, inner_smul_left,
    inner_smul_right, real_inner_comm (∇ h_t x) (vpouScore p₀ T t x), conj_trivial]
  have hD_ne : D t x ≠ 0 := hD_pos.ne'
  field_simp [hD_ne]
  ring

/-- Pointwise backward space–time harmonicity `vpouSpaceTimeOp p₀ T (vpouDoobH p₀ w T) t x = 0`
for `t < T`. -/
theorem vpouSpaceTimeOp_vpouDoobH_eq_zero {p₀ : Measure E} [IsProbabilityMeasure p₀]
    {w : E → ℝ} {R B T t : ℝ} (ht : t < T) (hsupp : ∀ᵐ x₀ ∂p₀, ‖x₀‖ ≤ R)
    (hw_meas : AEStronglyMeasurable w p₀) (hw_bdd : ∀ᵐ x₀ ∂p₀, |w x₀| ≤ B) (x : E) :
    vpouSpaceTimeOp p₀ T (vpouDoobH p₀ w T) t x = 0 := by
  rw [vpouSpaceTimeOp_apply, (hasDerivAt_vpouDoobH_time ht hsupp hw_meas hw_bdd x).deriv]
  ring

/-- Uniform spatial gradient bound for `vpouDoobH p₀ w T t` when `t < T`. -/
theorem norm_gradient_vpouDoobH_le {p₀ : Measure E} [IsProbabilityMeasure p₀]
    {w : E → ℝ} {R B T t : ℝ} (ht : t < T) (hsupp : ∀ᵐ x₀ ∂p₀, ‖x₀‖ ≤ R)
    (hw_meas : AEStronglyMeasurable w p₀) (hw_bdd : ∀ᵐ x₀ ∂p₀, |w x₀| ≤ B) (x : E) :
    ‖∇ (vpouDoobH p₀ w T t) x‖ ≤ 2 * B * R / vpouVar (T - t) := by
  set τ : ℝ := T - t
  have hτ : 0 < τ := sub_pos.mpr ht
  have hv : 0 < vpouVar τ := vpouVar_pos hτ
  have hR : 0 ≤ R := nonneg_of_ae_norm_le hsupp
  have hB : 0 ≤ B := by obtain ⟨x₀, hx₀⟩ := hw_bdd.exists; exact (abs_nonneg _).trans hx₀
  set D : E → ℝ := vpouRevMarginalDensity p₀ T t
  set N : E → ℝ := vpouWeightedDensity p₀ w τ
  set h_t : E → ℝ := vpouDoobH p₀ w T t
  have hD_pos : 0 < D x := vpouRevMarginalDensity_pos ht x
  have hN_eq : N = fun y : E ↦ h_t y * D y := by
    ext y
    have hDy : D y ≠ 0 := (vpouRevMarginalDensity_pos ht y).ne'
    dsimp only [h_t, N, D]
    rw [vpouDoobH_of_lt p₀ w ht y, div_mul_cancel₀ _ hDy]
  have hh_d : DifferentiableAt ℝ h_t x :=
    (contDiff_two_vpouDoobH_space ht hsupp hw_meas hw_bdd).contDiffAt.differentiableAt
      (by norm_num)
  have hD_d : DifferentiableAt ℝ D x :=
    (contDiff_two_vpouRevMarginalDensity_space ht hsupp).contDiffAt.differentiableAt
      (by norm_num)
  have hgrad_N : ∇ N x = h_t x • ∇ D x + D x • ∇ h_t x := by
    have hf : fderiv ℝ (fun y ↦ h_t y * D y) x =
        h_t x • fderiv ℝ D x + D x • fderiv ℝ h_t x :=
      (hh_d.hasFDerivAt.mul hD_d.hasFDerivAt).fderiv
    exact (InnerProductSpace.toDual ℝ E).injective <| by
      rw [toDual_gradient, hN_eq, hf, map_add, map_smul, map_smul, toDual_gradient,
        toDual_gradient]
  have hDx_grad_h : D x • ∇ h_t x = ∇ N x - h_t x • ∇ D x := eq_sub_of_add_eq' hgrad_N.symm
  -- Expand `∇ N x` and `∇ D x` via `gradient_vpouWeightedDensity` and `vpouScore_eq_tweedie`.
  have hint_px := integrable_vpouTransitionDensity_smul hτ hsupp x
  have hint_p : Integrable (fun x₀ : E ↦ vpouTransitionDensity τ x₀ x) p₀ :=
    integrable_vpouTransitionDensity_init_local hτ x
  have hint_wp : Integrable (fun x₀ ↦ w x₀ * vpouTransitionDensity τ x₀ x) p₀ := by
    refine Integrable.of_bound
      (hw_meas.mul hint_p.aestronglyMeasurable)
      (B * (2 * Real.pi * vpouVar τ) ^ (-(Module.finrank ℝ E : ℝ) / 2)) ?_
    filter_upwards [hw_bdd] with x₀ hwx
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (vpouTransitionDensity_nonneg hτ x₀ x)]
    exact mul_le_mul hwx (vpouTransitionDensity_le hτ x₀ x)
      (vpouTransitionDensity_nonneg hτ x₀ x) hB
  have hint_wpx : Integrable (fun x₀ ↦ (w x₀ * vpouTransitionDensity τ x₀ x) • x₀) p₀ := by
    refine Integrable.of_bound
      ((hw_meas.smul hint_px.aestronglyMeasurable).congr
        (Eventually.of_forall fun x₀ ↦ by simp [smul_smul, mul_comm]))
      (B * (2 * Real.pi * vpouVar τ) ^ (-(Module.finrank ℝ E : ℝ) / 2) * R) ?_
    filter_upwards [hsupp, hw_bdd] with x₀ hx₀ hwx
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (vpouTransitionDensity_nonneg hτ x₀ x)]
    exact mul_le_mul (mul_le_mul hwx (vpouTransitionDensity_le hτ x₀ x)
      (vpouTransitionDensity_nonneg hτ x₀ x) hB) hx₀ (norm_nonneg _) (by positivity)
  have hN_grad_expr : ∇ N x = -(vpouVar τ)⁻¹ • (N x • x - vpouMeanCoeff τ •
      ∫ x₀, (w x₀ * vpouTransitionDensity τ x₀ x) • x₀ ∂p₀) := by
    rw [gradient_vpouWeightedDensity hτ hsupp hw_meas hw_bdd x]
    have hpt : (fun x₀ ↦ w x₀ • ∇ (fun y : E ↦ vpouTransitionDensity τ x₀ y) x) =
        fun x₀ ↦ -(vpouVar τ)⁻¹ • ((w x₀ * vpouTransitionDensity τ x₀ x) • x -
          vpouMeanCoeff τ • ((w x₀ * vpouTransitionDensity τ x₀ x) • x₀)) := by
      ext x₀
      rw [gradient_vpouTransitionDensity hτ x₀ x]
      simp only [smul_sub, smul_smul]
      congr 2 <;> ring
    have hint1 : Integrable (fun x₀ ↦ (w x₀ * vpouTransitionDensity τ x₀ x) • x) p₀ :=
      hint_wp.smul_const x
    have hint2 : Integrable (fun x₀ ↦ vpouMeanCoeff τ •
        ((w x₀ * vpouTransitionDensity τ x₀ x) • x₀)) p₀ :=
      hint_wpx.smul (vpouMeanCoeff τ)
    rw [hpt, integral_smul, integral_sub hint1 hint2, integral_smul_const, integral_smul,
      ← vpouWeightedDensity_apply]
  have hD_grad_expr : ∇ D x = -(vpouVar τ)⁻¹ • (D x • x - vpouMeanCoeff τ •
      ∫ x₀, vpouTransitionDensity τ x₀ x • x₀ ∂p₀) := by
    have hscore := gradient_vpouRevMarginalDensity_eq_smul_vpouScore (p₀ := p₀) ht x
    rw [vpouScore_eq_tweedie ht hsupp x, smul_comm (D x) (-(vpouVar τ)⁻¹), smul_sub,
      smul_comm (D x) (vpouMeanCoeff τ), smul_smul, smul_smul, mul_assoc,
      mul_inv_cancel₀ hD_pos.ne', mul_one] at hscore
    exact hscore
  have hdiff_expr : D x • ∇ h_t x = ((vpouVar τ)⁻¹ * vpouMeanCoeff τ) •
      ∫ x₀, ((w x₀ - h_t x) * vpouTransitionDensity τ x₀ x) • x₀ ∂p₀ := by
    rw [hDx_grad_h, hN_grad_expr, hD_grad_expr, congrFun hN_eq x]
    have hint_diff : ∫ x₀, ((w x₀ - h_t x) * vpouTransitionDensity τ x₀ x) • x₀ ∂p₀ =
        (∫ x₀, (w x₀ * vpouTransitionDensity τ x₀ x) • x₀ ∂p₀) -
          h_t x • ∫ x₀, vpouTransitionDensity τ x₀ x • x₀ ∂p₀ := by
      have hint2 : Integrable (fun x₀ ↦ h_t x • (vpouTransitionDensity τ x₀ x • x₀)) p₀ :=
        hint_px.smul (h_t x)
      rw [← integral_smul, ← integral_sub hint_wpx hint2]
      refine integral_congr_ae (Eventually.of_forall fun x₀ ↦ ?_)
      simp only [sub_mul, sub_smul, smul_smul]
    rw [hint_diff]
    module
  have hh_bd : |h_t x| ≤ B := abs_vpouDoobH_le ht hw_meas hw_bdd x
  have hnorm_diff : ‖∫ x₀, ((w x₀ - h_t x) * vpouTransitionDensity τ x₀ x) • x₀ ∂p₀‖ ≤
      2 * B * R * D x := by
    have hint_norm : Integrable
        (fun x₀ ↦ ‖((w x₀ - h_t x) * vpouTransitionDensity τ x₀ x) • x₀‖) p₀ := by
      refine (hint_wpx.sub (hint_px.smul (h_t x))).norm.congr
        (Eventually.of_forall fun x₀ ↦ ?_)
      dsimp only
      congr 1
      simp only [Pi.sub_apply, Pi.smul_apply, sub_mul, sub_smul, smul_smul]
    calc ‖∫ x₀, ((w x₀ - h_t x) * vpouTransitionDensity τ x₀ x) • x₀ ∂p₀‖
        ≤ ∫ x₀, ‖((w x₀ - h_t x) * vpouTransitionDensity τ x₀ x) • x₀‖ ∂p₀ :=
          norm_integral_le_integral_norm
            (fun x₀ ↦ ((w x₀ - h_t x) * vpouTransitionDensity τ x₀ x) • x₀)
      _ ≤ ∫ x₀, (2 * B * R) * vpouTransitionDensity τ x₀ x ∂p₀ := by
          refine integral_mono_ae hint_norm (hint_p.const_mul _) ?_
          filter_upwards [hsupp, hw_bdd] with x₀ hx₀ hwx
          have htd : 0 ≤ vpouTransitionDensity τ x₀ x := vpouTransitionDensity_nonneg hτ x₀ x
          rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg htd]
          have hsub_bd : |w x₀ - h_t x| ≤ 2 * B :=
            (abs_sub _ _).trans (by linarith)
          calc |w x₀ - h_t x| * vpouTransitionDensity τ x₀ x * ‖x₀‖
              ≤ (2 * B) * vpouTransitionDensity τ x₀ x * R := by gcongr
            _ = (2 * B * R) * vpouTransitionDensity τ x₀ x := by ring
      _ = 2 * B * R * D x := by
          rw [integral_const_mul, ← vpouMarginalDensity_apply, ← vpouRevMarginalDensity_apply]
  have hnorm_lhs : D x * ‖∇ h_t x‖ = ‖D x • ∇ h_t x‖ := by
    rw [norm_smul, Real.norm_of_nonneg hD_pos.le]
  have hbound_D : D x * ‖∇ h_t x‖ ≤ ((vpouVar τ)⁻¹ * vpouMeanCoeff τ) * (2 * B * R * D x) := by
    rw [hnorm_lhs, hdiff_expr, norm_smul,
      Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr hv.le) (vpouMeanCoeff_nonneg τ))]
    exact mul_le_mul_of_nonneg_left hnorm_diff
      (mul_nonneg (inv_nonneg.mpr hv.le) (vpouMeanCoeff_nonneg τ))
  have hbound : ‖∇ h_t x‖ ≤ ((vpouVar τ)⁻¹ * vpouMeanCoeff τ) * (2 * B * R) := by
    have hre : ((vpouVar τ)⁻¹ * vpouMeanCoeff τ) * (2 * B * R * D x) =
        (((vpouVar τ)⁻¹ * vpouMeanCoeff τ) * (2 * B * R)) * D x := by ring
    rw [hre, mul_comm (D x) ‖∇ h_t x‖] at hbound_D
    exact le_of_mul_le_mul_right hbound_D hD_pos
  calc ‖∇ h_t x‖
      ≤ ((vpouVar τ)⁻¹ * vpouMeanCoeff τ) * (2 * B * R) := hbound
    _ ≤ ((vpouVar τ)⁻¹ * 1) * (2 * B * R) := by
        gcongr; exact vpouMeanCoeff_le_one hτ.le
    _ = 2 * B * R / vpouVar τ := by ring

/-- Uniform spatial Laplacian bound for `vpouDoobH p₀ w T t` when `t < T`. -/
theorem abs_laplacian_vpouDoobH_le {p₀ : Measure E} [IsProbabilityMeasure p₀]
    {w : E → ℝ} {R B T t : ℝ} (ht : t < T) (hsupp : ∀ᵐ x₀ ∂p₀, ‖x₀‖ ≤ R)
    (hw_meas : AEStronglyMeasurable w p₀) (hw_bdd : ∀ᵐ x₀ ∂p₀, |w x₀| ≤ B) (x : E) :
    |Δ (vpouDoobH p₀ w T t) x| ≤ 6 * B * R ^ 2 / vpouVar (T - t) ^ 2 := by
  set τ : ℝ := T - t
  have hτ : 0 < τ := sub_pos.mpr ht
  have hv : 0 < vpouVar τ := vpouVar_pos hτ
  have hR : 0 ≤ R := nonneg_of_ae_norm_le hsupp
  have hB : 0 ≤ B := by obtain ⟨x₀, hx₀⟩ := hw_bdd.exists; exact (abs_nonneg _).trans hx₀
  set D : E → ℝ := vpouRevMarginalDensity p₀ T t
  set N : E → ℝ := vpouWeightedDensity p₀ w τ
  set h_t : E → ℝ := vpouDoobH p₀ w T t
  have hD_pos : 0 < D x := vpouRevMarginalDensity_pos ht x
  have hN_eq : N = fun y : E ↦ h_t y * D y := by
    ext y
    have hDy : D y ≠ 0 := (vpouRevMarginalDensity_pos ht y).ne'
    dsimp only [h_t, N, D]
    rw [vpouDoobH_of_lt p₀ w ht y, div_mul_cancel₀ _ hDy]
  have hh_C2 : ContDiff ℝ 2 h_t := contDiff_two_vpouDoobH_space ht hsupp hw_meas hw_bdd
  have hD_C2 : ContDiff ℝ 2 D := contDiff_two_vpouRevMarginalDensity_space ht hsupp
  have hlap_N_prod : Δ N x = h_t x * Δ D x + 2 * ⟪∇ h_t x, ∇ D x⟫_ℝ + D x * Δ h_t x := by
    rw [hN_eq]; exact hh_C2.contDiffAt.laplacian_fun_mul hD_C2.contDiffAt
  have hint_p : Integrable (fun x₀ : E ↦ vpouTransitionDensity τ x₀ x) p₀ :=
    integrable_vpouTransitionDensity_init_local hτ x
  have hint_px := integrable_vpouTransitionDensity_smul hτ hsupp x
  have hint_px2 : Integrable (fun x₀ ↦ ‖x₀‖ ^ 2 * vpouTransitionDensity τ x₀ x) p₀ := by
    refine Integrable.of_bound
      ((continuous_norm.pow 2).aestronglyMeasurable.mul hint_p.aestronglyMeasurable)
      (R ^ 2 * (2 * Real.pi * vpouVar τ) ^ (-(Module.finrank ℝ E : ℝ) / 2)) ?_
    filter_upwards [hsupp] with x₀ hx₀
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _),
      abs_of_nonneg (vpouTransitionDensity_nonneg hτ x₀ x)]
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hx₀ 2)
      (vpouTransitionDensity_le hτ x₀ x) (vpouTransitionDensity_nonneg hτ x₀ x) (sq_nonneg R)
  have hint_wp : Integrable (fun x₀ ↦ w x₀ * vpouTransitionDensity τ x₀ x) p₀ := by
    refine Integrable.of_bound (hw_meas.mul hint_p.aestronglyMeasurable)
      (B * (2 * Real.pi * vpouVar τ) ^ (-(Module.finrank ℝ E : ℝ) / 2)) ?_
    filter_upwards [hw_bdd] with x₀ hwx
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (vpouTransitionDensity_nonneg hτ x₀ x)]
    exact mul_le_mul hwx (vpouTransitionDensity_le hτ x₀ x)
      (vpouTransitionDensity_nonneg hτ x₀ x) hB
  have hint_wpx : Integrable (fun x₀ ↦ (w x₀ * vpouTransitionDensity τ x₀ x) • x₀) p₀ := by
    refine Integrable.of_bound
      ((hw_meas.smul hint_px.aestronglyMeasurable).congr
        (Eventually.of_forall fun x₀ ↦ by simp [smul_smul, mul_comm]))
      (B * (2 * Real.pi * vpouVar τ) ^ (-(Module.finrank ℝ E : ℝ) / 2) * R) ?_
    filter_upwards [hsupp, hw_bdd] with x₀ hx₀ hwx
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (vpouTransitionDensity_nonneg hτ x₀ x)]
    exact mul_le_mul (mul_le_mul hwx (vpouTransitionDensity_le hτ x₀ x)
      (vpouTransitionDensity_nonneg hτ x₀ x) hB) hx₀ (norm_nonneg _) (by positivity)
  have hint_wpx2 : Integrable (fun x₀ ↦ w x₀ * ‖x₀‖ ^ 2 * vpouTransitionDensity τ x₀ x) p₀ := by
    refine Integrable.of_bound
      ((hw_meas.mul (continuous_norm.pow 2).aestronglyMeasurable).mul
        hint_p.aestronglyMeasurable)
      (B * R ^ 2 * (2 * Real.pi * vpouVar τ) ^ (-(Module.finrank ℝ E : ℝ) / 2)) ?_
    filter_upwards [hsupp, hw_bdd] with x₀ hx₀ hwx
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg ‖x₀‖),
      abs_of_nonneg (vpouTransitionDensity_nonneg hτ x₀ x)]
    exact mul_le_mul (mul_le_mul hwx (pow_le_pow_left₀ (norm_nonneg _) hx₀ 2) (sq_nonneg _) hB)
      (vpouTransitionDensity_le hτ x₀ x) (vpouTransitionDensity_nonneg hτ x₀ x) (by positivity)
  set m : ℝ := vpouMeanCoeff τ
  set v : ℝ := vpouVar τ
  set S₁ : E := ∫ x₀, vpouTransitionDensity τ x₀ x • x₀ ∂p₀
  set S₁w : E := ∫ x₀, (w x₀ * vpouTransitionDensity τ x₀ x) • x₀ ∂p₀
  set S₂ : ℝ := ∫ x₀, ‖x₀‖ ^ 2 * vpouTransitionDensity τ x₀ x ∂p₀
  set S₂w : ℝ := ∫ x₀, w x₀ * ‖x₀‖ ^ 2 * vpouTransitionDensity τ x₀ x ∂p₀
  have h_lap_pt : ∀ x₀ : E, Δ (fun y : E ↦ vpouTransitionDensity τ x₀ y) x =
      (‖x‖ ^ 2 / v ^ 2 - (Module.finrank ℝ E : ℝ) / v) * vpouTransitionDensity τ x₀ x -
      (2 * m / v ^ 2) * ⟪x, vpouTransitionDensity τ x₀ x • x₀⟫_ℝ +
      (m ^ 2 / v ^ 2) * (‖x₀‖ ^ 2 * vpouTransitionDensity τ x₀ x) := fun x₀ ↦ by
    rw [laplacian_vpouTransitionDensity hτ x₀ x, norm_sub_sq_real, norm_smul,
      Real.norm_of_nonneg (vpouMeanCoeff_nonneg τ), inner_smul_right, real_inner_smul_right]
    dsimp only [m, v]
    ring
  have hD_lap : Δ D x = (‖x‖ ^ 2 / v ^ 2 - (Module.finrank ℝ E : ℝ) / v) * D x -
      (2 * m / v ^ 2) * ⟪x, S₁⟫_ℝ + (m ^ 2 / v ^ 2) * S₂ := by
    rw [show D = vpouMarginalDensity p₀ τ from rfl, laplacian_vpouMarginalDensity hτ hsupp x]
    simp_rw [h_lap_pt]
    have h1 : Integrable (fun x₀ ↦ (‖x‖ ^ 2 / v ^ 2 - (Module.finrank ℝ E : ℝ) / v) *
        vpouTransitionDensity τ x₀ x) p₀ := hint_p.const_mul _
    have h2 : Integrable (fun x₀ ↦ (2 * m / v ^ 2) *
        ⟪x, vpouTransitionDensity τ x₀ x • x₀⟫_ℝ) p₀ :=
      ((innerSL ℝ x).integrable_comp hint_px).const_mul _
    have h3 : Integrable (fun x₀ ↦ (m ^ 2 / v ^ 2) *
        (‖x₀‖ ^ 2 * vpouTransitionDensity τ x₀ x)) p₀ := hint_px2.const_mul _
    have h12 : Integrable (fun x₀ ↦
        (‖x‖ ^ 2 / v ^ 2 - (Module.finrank ℝ E : ℝ) / v) * vpouTransitionDensity τ x₀ x -
        (2 * m / v ^ 2) * ⟪x, vpouTransitionDensity τ x₀ x • x₀⟫_ℝ) p₀ := h1.sub h2
    rw [integral_add h12 h3, integral_sub h1 h2, integral_const_mul, integral_const_mul,
      integral_const_mul]
    congr 1
    · congr 1
      · rw [← vpouMarginalDensity_apply]
      · have hinner : ∫ a, ⟪x, vpouTransitionDensity τ a x • a⟫_ℝ ∂p₀ = ⟪x, S₁⟫_ℝ :=
          (innerSL ℝ x).integral_comp_comm hint_px
        rw [hinner]
  have hN_lap : Δ N x = (‖x‖ ^ 2 / v ^ 2 - (Module.finrank ℝ E : ℝ) / v) * N x -
      (2 * m / v ^ 2) * ⟪x, S₁w⟫_ℝ + (m ^ 2 / v ^ 2) * S₂w := by
    rw [show N = vpouWeightedDensity p₀ w τ from rfl,
      laplacian_vpouWeightedDensity hτ hsupp hw_meas hw_bdd x]
    have hpt : (fun x₀ ↦ w x₀ * Δ (fun y : E ↦ vpouTransitionDensity τ x₀ y) x) =
        fun x₀ ↦ (‖x‖ ^ 2 / v ^ 2 - (Module.finrank ℝ E : ℝ) / v) *
          (w x₀ * vpouTransitionDensity τ x₀ x) -
          (2 * m / v ^ 2) * ⟪x, (w x₀ * vpouTransitionDensity τ x₀ x) • x₀⟫_ℝ +
          (m ^ 2 / v ^ 2) * (w x₀ * ‖x₀‖ ^ 2 * vpouTransitionDensity τ x₀ x) := by
      ext x₀
      rw [h_lap_pt x₀, inner_smul_right, inner_smul_right]
      ring
    rw [hpt]
    have h1 : Integrable (fun x₀ ↦ (‖x‖ ^ 2 / v ^ 2 - (Module.finrank ℝ E : ℝ) / v) *
        (w x₀ * vpouTransitionDensity τ x₀ x)) p₀ := hint_wp.const_mul _
    have h2 : Integrable (fun x₀ ↦ (2 * m / v ^ 2) *
        ⟪x, (w x₀ * vpouTransitionDensity τ x₀ x) • x₀⟫_ℝ) p₀ :=
      ((innerSL ℝ x).integrable_comp hint_wpx).const_mul _
    have h3 : Integrable (fun x₀ ↦ (m ^ 2 / v ^ 2) *
        (w x₀ * ‖x₀‖ ^ 2 * vpouTransitionDensity τ x₀ x)) p₀ := hint_wpx2.const_mul _
    have h12 : Integrable (fun x₀ ↦
        (‖x‖ ^ 2 / v ^ 2 - (Module.finrank ℝ E : ℝ) / v) * (w x₀ * vpouTransitionDensity τ x₀ x) -
        (2 * m / v ^ 2) * ⟪x, (w x₀ * vpouTransitionDensity τ x₀ x) • x₀⟫_ℝ) p₀ := h1.sub h2
    rw [integral_add h12 h3, integral_sub h1 h2, integral_const_mul, integral_const_mul,
      integral_const_mul]
    congr 1
    · congr 1
      · rw [← vpouWeightedDensity_apply]
      · have hinner : ∫ a, ⟪x, (w a * vpouTransitionDensity τ a x) • a⟫_ℝ ∂p₀ = ⟪x, S₁w⟫_ℝ :=
          (innerSL ℝ x).integral_comp_comm hint_wpx
        rw [hinner]
  -- Also relate `D x • ∇ h_t x` to `(m / v) • (S₁w - h_t x • S₁)`.
  have hD_grad_vec : ∇ D x = -(v⁻¹) • (D x • x - m • S₁) := by
    have hscore := gradient_vpouRevMarginalDensity_eq_smul_vpouScore (p₀ := p₀) ht x
    rw [vpouScore_eq_tweedie ht hsupp x, smul_comm (D x) (-(v⁻¹)), smul_sub,
      smul_comm (D x) m, smul_smul, smul_smul, mul_assoc,
      mul_inv_cancel₀ hD_pos.ne', mul_one] at hscore
    exact hscore
  have hN_grad_vec : ∇ N x = -(v⁻¹) • (N x • x - m • S₁w) := by
    rw [gradient_vpouWeightedDensity hτ hsupp hw_meas hw_bdd x]
    have hpt : (fun x₀ ↦ w x₀ • ∇ (fun y : E ↦ vpouTransitionDensity τ x₀ y) x) =
        fun x₀ ↦ -(v⁻¹) • ((w x₀ * vpouTransitionDensity τ x₀ x) • x -
          m • ((w x₀ * vpouTransitionDensity τ x₀ x) • x₀)) := by
      ext x₀; rw [gradient_vpouTransitionDensity hτ x₀ x]; simp only [smul_sub, smul_smul]
      congr 2 <;> ring
    have hint1 : Integrable (fun x₀ ↦ (w x₀ * vpouTransitionDensity τ x₀ x) • x) p₀ :=
      hint_wp.smul_const x
    have hint2 : Integrable (fun x₀ ↦ m • ((w x₀ * vpouTransitionDensity τ x₀ x) • x₀)) p₀ :=
      hint_wpx.smul m
    rw [hpt, integral_smul, integral_sub hint1 hint2, integral_smul_const, integral_smul,
      ← vpouWeightedDensity_apply]
  have hh_d : DifferentiableAt ℝ h_t x := hh_C2.contDiffAt.differentiableAt (by norm_num)
  have hD_d : DifferentiableAt ℝ D x := hD_C2.contDiffAt.differentiableAt (by norm_num)
  have hgrad_N : ∇ N x = h_t x • ∇ D x + D x • ∇ h_t x := by
    have hf : fderiv ℝ (fun y ↦ h_t y * D y) x =
        h_t x • fderiv ℝ D x + D x • fderiv ℝ h_t x :=
      hh_d.hasFDerivAt.mul hD_d.hasFDerivAt |>.fderiv
    exact (InnerProductSpace.toDual ℝ E).injective <| by
      rw [toDual_gradient, hN_eq, hf, map_add, map_smul, map_smul, toDual_gradient,
        toDual_gradient]
  have hDx_grad_h : D x • ∇ h_t x = (m / v) • (S₁w - h_t x • S₁) := by
    have h1 := eq_sub_of_add_eq' hgrad_N.symm
    rw [h1, hN_grad_vec, hD_grad_vec, congrFun hN_eq x]
    module
  have hlap_id : D x * Δ h_t x =
      (m ^ 2 / v ^ 2) * (S₂w - h_t x * S₂) - (2 * m / v) * ⟪∇ h_t x, S₁⟫_ℝ := by
    have hlin : D x * Δ h_t x = Δ N x - h_t x * Δ D x - 2 * ⟪∇ h_t x, ∇ D x⟫_ℝ := by linarith
    rw [hlin, hN_lap, hD_lap, hD_grad_vec, congrFun hN_eq x]
    have hinner_h : (2 * m / v ^ 2) * (⟪x, S₁w⟫_ℝ - h_t x * ⟪x, S₁⟫_ℝ) =
        (2 / v) * (D x * ⟪∇ h_t x, x⟫_ℝ) := by
      have hsub : ⟪x, S₁w⟫_ℝ - h_t x * ⟪x, S₁⟫_ℝ = ⟪x, S₁w - h_t x • S₁⟫_ℝ := by
        rw [inner_sub_right, inner_smul_right]
      have hdx : (m / v) * ⟪x, S₁w - h_t x • S₁⟫_ℝ = D x * ⟪∇ h_t x, x⟫_ℝ := by
        calc (m / v) * ⟪x, S₁w - h_t x • S₁⟫_ℝ
            = ⟪x, (m / v) • (S₁w - h_t x • S₁)⟫_ℝ := (inner_smul_right _ _ _).symm
          _ = ⟪x, D x • ∇ h_t x⟫_ℝ := by rw [hDx_grad_h]
          _ = D x * ⟪∇ h_t x, x⟫_ℝ := by rw [inner_smul_right, real_inner_comm]
      calc (2 * m / v ^ 2) * (⟪x, S₁w⟫_ℝ - h_t x * ⟪x, S₁⟫_ℝ)
          = (2 / v) * ((m / v) * ⟪x, S₁w - h_t x • S₁⟫_ℝ) := by rw [hsub]; ring
        _ = (2 / v) * (D x * ⟪∇ h_t x, x⟫_ℝ) := by rw [hdx]
    rw [inner_smul_right, inner_sub_right, inner_smul_right, inner_smul_right]
    ring_nf at hinner_h ⊢
    linarith [hinner_h]
  -- Bound the two terms on the RHS.
  have hh_bd : |h_t x| ≤ B := abs_vpouDoobH_le ht hw_meas hw_bdd x
  have hS1_bd : ‖S₁‖ ≤ R * D x := by
    calc ‖S₁‖ ≤ ∫ x₀, ‖vpouTransitionDensity τ x₀ x • x₀‖ ∂p₀ :=
          norm_integral_le_integral_norm (fun x₀ ↦ vpouTransitionDensity τ x₀ x • x₀)
      _ ≤ ∫ x₀, R * vpouTransitionDensity τ x₀ x ∂p₀ := by
          refine integral_mono_ae hint_px.norm (hint_p.const_mul R) ?_
          filter_upwards [hsupp] with x₀ hx₀
          rw [norm_smul, Real.norm_of_nonneg (vpouTransitionDensity_nonneg hτ x₀ x), mul_comm]
          exact mul_le_mul_of_nonneg_right hx₀ (vpouTransitionDensity_nonneg hτ x₀ x)
      _ = R * D x := by
          rw [integral_const_mul, ← vpouMarginalDensity_apply, ← vpouRevMarginalDensity_apply]
  have hS2_bd : |S₂| ≤ R ^ 2 * D x := by
    have hS2_nonneg : 0 ≤ S₂ := integral_nonneg fun x₀ ↦
      mul_nonneg (sq_nonneg _) (vpouTransitionDensity_nonneg hτ x₀ x)
    rw [abs_of_nonneg hS2_nonneg]
    calc S₂ ≤ ∫ x₀, R ^ 2 * vpouTransitionDensity τ x₀ x ∂p₀ := by
          refine integral_mono_ae hint_px2 (hint_p.const_mul _) ?_
          filter_upwards [hsupp] with x₀ hx₀
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hx₀ 2)
            (vpouTransitionDensity_nonneg hτ x₀ x)
      _ = R ^ 2 * D x := by
          rw [integral_const_mul, ← vpouMarginalDensity_apply, ← vpouRevMarginalDensity_apply]
  have hS2w_bd : |S₂w| ≤ B * R ^ 2 * D x := by
    calc |S₂w| ≤ ∫ x₀, ‖w x₀ * ‖x₀‖ ^ 2 * vpouTransitionDensity τ x₀ x‖ ∂p₀ :=
          norm_integral_le_integral_norm (fun x₀ ↦ w x₀ * ‖x₀‖ ^ 2 * vpouTransitionDensity τ x₀ x)
      _ ≤ ∫ x₀, (B * R ^ 2) * vpouTransitionDensity τ x₀ x ∂p₀ := by
          refine integral_mono_ae hint_wpx2.norm (hint_p.const_mul _) ?_
          filter_upwards [hsupp, hw_bdd] with x₀ hx₀ hwx
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg ‖x₀‖),
            abs_of_nonneg (vpouTransitionDensity_nonneg hτ x₀ x)]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul hwx (pow_le_pow_left₀ (norm_nonneg _) hx₀ 2) (sq_nonneg _) hB)
            (vpouTransitionDensity_nonneg hτ x₀ x)
      _ = B * R ^ 2 * D x := by
          rw [integral_const_mul, ← vpouMarginalDensity_apply, ← vpouRevMarginalDensity_apply]
  have hgrad_bd : ‖∇ h_t x‖ ≤ 2 * B * R / v :=
    norm_gradient_vpouDoobH_le ht hsupp hw_meas hw_bdd x
  have hm_le : m ≤ 1 := vpouMeanCoeff_le_one hτ.le
  have hm_pos : 0 ≤ m := vpouMeanCoeff_nonneg τ
  have hterm1 : |(m ^ 2 / v ^ 2) * (S₂w - h_t x * S₂)| ≤ (2 * B * R ^ 2 / v ^ 2) * D x := by
    rw [abs_mul, abs_of_nonneg (by positivity)]
    have hm2 : m ^ 2 ≤ 1 := by nlinarith
    calc (m ^ 2 / v ^ 2) * |S₂w - h_t x * S₂|
        ≤ (1 / v ^ 2) * (|S₂w| + |h_t x| * |S₂|) := by
          gcongr
          exact (abs_sub _ _).trans (by rw [abs_mul])
      _ ≤ (1 / v ^ 2) * (B * R ^ 2 * D x + B * (R ^ 2 * D x)) := by
          gcongr
      _ = (2 * B * R ^ 2 / v ^ 2) * D x := by ring
  have hterm2 : |(2 * m / v) * ⟪∇ h_t x, S₁⟫_ℝ| ≤ (4 * B * R ^ 2 / v ^ 2) * D x := by
    rw [abs_mul, abs_of_nonneg (by positivity)]
    have hm2 : 2 * m ≤ 2 := by linarith
    calc (2 * m / v) * |⟪∇ h_t x, S₁⟫_ℝ|
        ≤ (2 / v) * (‖∇ h_t x‖ * ‖S₁‖) := by
          gcongr; exact abs_real_inner_le_norm _ _
      _ ≤ (2 / v) * ((2 * B * R / v) * (R * D x)) := by gcongr
      _ = (4 * B * R ^ 2 / v ^ 2) * D x := by ring
  have hD_lap_bd : D x * |Δ h_t x| ≤ (6 * B * R ^ 2 / v ^ 2) * D x := by
    have hmul : D x * |Δ h_t x| = |D x * Δ h_t x| := by rw [abs_mul, abs_of_pos hD_pos]
    rw [hmul, hlap_id]
    calc |(m ^ 2 / v ^ 2) * (S₂w - h_t x * S₂) - (2 * m / v) * ⟪∇ h_t x, S₁⟫_ℝ|
        ≤ |(m ^ 2 / v ^ 2) * (S₂w - h_t x * S₂)| + |(2 * m / v) * ⟪∇ h_t x, S₁⟫_ℝ| := abs_sub _ _
      _ ≤ (2 * B * R ^ 2 / v ^ 2) * D x + (4 * B * R ^ 2 / v ^ 2) * D x := add_le_add hterm1 hterm2
      _ = (6 * B * R ^ 2 / v ^ 2) * D x := by ring
  rw [mul_comm (D x) |Δ h_t x|] at hD_lap_bd
  exact le_of_mul_le_mul_right hD_lap_bd hD_pos

/-- Linear growth bound on the time derivative of `vpouDoobH p₀ w T` at `t < T`. -/
theorem abs_deriv_vpouDoobH_time_le {p₀ : Measure E} [IsProbabilityMeasure p₀]
    {w : E → ℝ} {R B T t : ℝ} (ht : t < T) (hsupp : ∀ᵐ x₀ ∂p₀, ‖x₀‖ ≤ R)
    (hw_meas : AEStronglyMeasurable w p₀) (hw_bdd : ∀ᵐ x₀ ∂p₀, |w x₀| ≤ B) (x : E) :
    |deriv (fun s : ℝ ↦ vpouDoobH p₀ w T s x) t| ≤
      (‖x‖ + 2 * (vpouVar (T - t))⁻¹ * (‖x‖ + R)) * (2 * B * R / vpouVar (T - t)) +
        6 * B * R ^ 2 / vpouVar (T - t) ^ 2 := by
  have hv_pos : 0 ≤ (vpouVar (T - t))⁻¹ := inv_nonneg.mpr (vpouVar_pos (sub_pos.mpr ht)).le
  have hR_pos : 0 ≤ R := nonneg_of_ae_norm_le hsupp
  have hderiv := (hasDerivAt_vpouDoobH_time ht hsupp hw_meas hw_bdd x).deriv
  rw [hderiv]
  have h1 := norm_vpouRevDrift_le ht hsupp x
  have h2 := norm_gradient_vpouDoobH_le ht hsupp hw_meas hw_bdd x
  have h3 := abs_laplacian_vpouDoobH_le ht hsupp hw_meas hw_bdd x
  calc |-⟪vpouRevDrift p₀ T t x, ∇ (vpouDoobH p₀ w T t) x⟫_ℝ - Δ (vpouDoobH p₀ w T t) x|
      ≤ |⟪vpouRevDrift p₀ T t x, ∇ (vpouDoobH p₀ w T t) x⟫_ℝ| + |Δ (vpouDoobH p₀ w T t) x| := by
        rw [sub_eq_add_neg, ← neg_add, abs_neg]
        exact abs_add_le _ _
    _ ≤ ‖vpouRevDrift p₀ T t x‖ * ‖∇ (vpouDoobH p₀ w T t) x‖ + |Δ (vpouDoobH p₀ w T t) x| := by
        gcongr; exact abs_real_inner_le_norm _ _
    _ ≤ (‖x‖ + 2 * (vpouVar (T - t))⁻¹ * (‖x‖ + R)) * (2 * B * R / vpouVar (T - t)) +
          6 * B * R ^ 2 / vpouVar (T - t) ^ 2 := by
        gcongr

end DoobHHarmonic

end DoobH

end ProbabilityTheory

end
