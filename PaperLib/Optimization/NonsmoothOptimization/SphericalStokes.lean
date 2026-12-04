/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.FirstOrder.BallSmoothing

import TauCeti.Probability.Distributions.Uniform.Sphere.OneDimensional

/-!
# Spherical Stokes Ball-to-Sphere Gradient Identities for `C¹` Objectives

Domain-agnostic Flaxman–Kalai–McMahan (FKM) Stokes ball-to-sphere gradient identities for
arbitrary `C¹` functions `f : E → ℝ` with continuous gradient field `g : E → E` on a
finite-dimensional real inner product space `E`.

Building on `PaperLib.Optimization.integral_ball_inner_grad_eq_toSphere` from
`PaperLib.Optimization.FirstOrder.BallSmoothing`, this module removes the global
Lipschitz-gradient requirement from unit-ball smoothing differentiation and spherical Stokes
unbiasedness, and establishes the centered, shifted/scaled, symmetric two-point, and
scalar-composed Stokes identities connecting integrals against
`TauCeti.Probability.uniformSphereMeasure E` to integrals against
`TauCeti.Probability.uniformBallMeasure (0 : E) 1`.

## Main declarations (`namespace NonsmoothOptimization`)

* `hasFDerivAt_ballSmooth_of_continuous_fderiv`: Fréchet differentiability of
  `PaperLib.Optimization.ballSmooth` with gradient `PaperLib.Optimization.ballSmoothGrad μ g` for
  arbitrary `C¹` `f`.
* `continuous_ballSmoothGrad_of_continuous`: continuity of
  `PaperLib.Optimization.ballSmoothGrad μ g` for continuous `g`.
* `integral_mul_coe_uniformSphereMeasure_eq_div_finrank_ball`: centered FKM Stokes identity
  relating `∫ u, f u • u ∂uniformSphereMeasure E` to
  `(dim E)⁻¹ • ∫ v, g v ∂uniformBallMeasure 0 1`.
* `integral_add_smul_uniformSphereMeasure_eq_div_finrank_ball`: shifted and scaled FKM Stokes
  identity for `f (x + γ • u) • u`, valid for all `γ : ℝ` (including `γ = 0`).
* `integral_zerothOrderOracle_eq_ballSmoothGrad_of_continuous_fderiv`: exact spherical Stokes
  unbiasedness of `PaperLib.Optimization.zerothOrderOracle μ f x` for arbitrary `C¹` `f`.
* `integral_sub_smul_uniformSphereMeasure_eq_div_finrank_ball`: symmetric two-point FKM Stokes
  identity for `(f (x + γ • u) - f (x - γ • u)) • u`.
* `integral_comp_sub_smul_uniformSphereMeasure_eq_div_finrank_ball`: composed symmetric two-point
  FKM Stokes identity under any `C¹` scalar map `ρ : ℝ → ℝ`.
* `integral_add_smul_uniformSphereMeasure_half_norm_sq`,
  `integral_mul_coe_uniformSphereMeasure_half_norm_sq`, `exists_fkm_half_norm_sq_witness`:
  closed-form quadratic evaluation and positive non-vacuity witnesses on every nontrivial `E`.
* `exists_spherical_fkm_cube_counterexample`: negative sharpness witness on `ℝ` (`f x = x ^ 3`)
  showing the sphere-only FKM formula fails (`1 ≠ 3`).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Module ProbabilityTheory Set Topology
open scoped ENNReal RealInnerProductSpace

namespace NonsmoothOptimization

section StokesIdentities

section AffineHelpers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma hasFDerivAt_affine_comp {f : E → ℝ} {g : E → E}
    (hf : ∀ z : E, HasFDerivAt f (innerSL ℝ (g z)) z) (x : E) (γ : ℝ) (z : E) :
    HasFDerivAt (fun w : E ↦ f (x + γ • w)) (innerSL ℝ (γ • g (x + γ • z))) z := by
  have haff : HasFDerivAt (fun w : E ↦ x + γ • w) (γ • ContinuousLinearMap.id ℝ E) z :=
    ((hasFDerivAt_id z).const_smul γ).const_add x
  refine ((hf (x + γ • z)).comp z haff).congr_fderiv ?_
  ext w
  simp

private lemma hasFDerivAt_sub_smul {f : E → ℝ} {g : E → E}
    (hf : ∀ z : E, HasFDerivAt f (innerSL ℝ (g z)) z) (x : E) (γ : ℝ) (z : E) :
    HasFDerivAt (fun w : E ↦ f (x + γ • w) - f (x - γ • w))
      (innerSL ℝ (γ • (g (x + γ • z) + g (x - γ • z)))) z := by
  have hplus := hasFDerivAt_affine_comp hf x γ z
  have hminus_raw := hasFDerivAt_affine_comp hf x (-γ) z
  have hminus_eq : (fun w : E ↦ f (x + (-γ) • w)) = fun w : E ↦ f (x - γ • w) := by
    ext w
    rw [neg_smul, ← sub_eq_add_neg]
  have hminus : HasFDerivAt (fun w : E ↦ f (x - γ • w))
      (innerSL ℝ ((-γ) • g (x - γ • z))) z := by
    rw [← hminus_eq]
    simpa [neg_smul, ← sub_eq_add_neg] using hminus_raw
  refine (hplus.sub hminus).congr_fderiv ?_
  ext w
  simp only [sub_apply, coe_innerSL_apply, real_inner_smul_left, inner_add_left]
  ring

end AffineHelpers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma integrable_comp_uniformBallMeasure {F' : Type*} [NormedAddCommGroup F']
    {φ : E → F'} (hφ : Continuous φ) :
    Integrable φ (TauCeti.Probability.uniformBallMeasure (0 : E) 1) := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : E) 1).exists_bound_of_continuousOn hφ.continuousOn
  refine Integrable.of_bound hφ.aestronglyMeasurable C ?_
  filter_upwards [TauCeti.Probability.ae_mem_closedBall_uniformBallMeasure (0 : E) 1] with t ht
  exact hC t ht

private lemma integrable_comp_sphere {F' : Type*} [NormedAddCommGroup F']
    {φ : sphere (0 : E) 1 → F'} (hφ : Continuous φ) :
    Integrable φ (TauCeti.Probability.uniformSphereMeasure E) :=
  hφ.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- Differentiating under the unit-ball integral for any `C¹` objective:
`PaperLib.Optimization.ballSmooth μ f` is Fréchet differentiable everywhere with gradient
`PaperLib.Optimization.ballSmoothGrad μ g` whenever `f` has continuous gradient field `g`. -/
theorem hasFDerivAt_ballSmooth_of_continuous_fderiv {f : E → ℝ} {g : E → E}
    (hf : ∀ z : E, HasFDerivAt f (innerSL ℝ (g z)) z) (hg : Continuous g)
    (μ : ℝ) (x₀ : E) :
    HasFDerivAt (PaperLib.Optimization.ballSmooth μ f)
      (innerSL ℝ (PaperLib.Optimization.ballSmoothGrad μ g x₀)) x₀ := by
  have hfc : Continuous f := continuous_iff_continuousAt.2 fun z ↦ (hf z).continuousAt
  let m := TauCeti.Probability.uniformBallMeasure (0 : E) 1
  let F : E → E → ℝ := fun x t ↦ f (x + μ • t)
  let F' : E → E → E →L[ℝ] ℝ := fun x t ↦ innerSL ℝ (g (x + μ • t))
  have hF_meas : ∀ᶠ x in 𝓝 x₀, AEStronglyMeasurable (F x) m :=
    Eventually.of_forall fun x ↦
      (hfc.comp (continuous_const.add (continuous_const.smul continuous_id))).aestronglyMeasurable
  have hF_int : Integrable (F x₀) m :=
    integrable_comp_uniformBallMeasure
      (hfc.comp (continuous_const.add (continuous_const.smul continuous_id)))
  have hg_cont : Continuous fun t : E ↦ g (x₀ + μ • t) :=
    hg.comp (continuous_const.add (continuous_const.smul continuous_id))
  have hF'_meas : AEStronglyMeasurable (F' x₀) m :=
    ((innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ).continuous.comp hg_cont).aestronglyMeasurable
  obtain ⟨C, hC⟩ := (isCompact_closedBall x₀ (1 + |μ|)).exists_bound_of_continuousOn hg.continuousOn
  have h_bound : ∀ᵐ t ∂m, ∀ x ∈ ball x₀ 1, ‖F' x t‖ ≤ C := by
    filter_upwards [TauCeti.Probability.ae_mem_closedBall_uniformBallMeasure (0 : E) 1]
      with t ht x hx
    rw [mem_closedBall_zero_iff] at ht
    rw [mem_ball, dist_eq_norm] at hx
    have hmem : x + μ • t ∈ closedBall x₀ (1 + |μ|) := by
      rw [mem_closedBall, dist_eq_norm, show (x + μ • t) - x₀ = (x - x₀) + μ • t by abel]
      calc ‖(x - x₀) + μ • t‖
          ≤ ‖x - x₀‖ + ‖μ • t‖ := norm_add_le _ _
        _ ≤ 1 + |μ| := add_le_add hx.le (by
            rw [norm_smul, Real.norm_eq_abs]
            exact mul_le_of_le_one_right (abs_nonneg μ) ht)
    rw [innerSL_apply_norm ℝ _]
    exact hC _ hmem
  have h_diff : ∀ᵐ t ∂m, ∀ x ∈ ball x₀ 1, HasFDerivAt (F · t) (F' x t) x :=
    Eventually.of_forall fun t x _ ↦ by
      have hcomp := (hf (x + μ • t)).comp x ((hasFDerivAt_id x).add_const (μ • t))
      simpa [F, F', Function.comp_def] using hcomp
  have hderiv := hasFDerivAt_integral_of_dominated_of_fderiv_le (ball_mem_nhds x₀ zero_lt_one)
    hF_meas hF_int hF'_meas h_bound (integrable_const C) h_diff
  have hg_int : Integrable (fun t : E ↦ g (x₀ + μ • t)) m :=
    integrable_comp_uniformBallMeasure hg_cont
  have hcomm : (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ) (PaperLib.Optimization.ballSmoothGrad μ g x₀) =
      ∫ t, F' x₀ t ∂m := by
    rw [PaperLib.Optimization.ballSmoothGrad_def]
    exact ((innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ).integral_comp_comm hg_int).symm
  have hfn : (fun x ↦ ∫ t, F x t ∂m) = PaperLib.Optimization.ballSmooth μ f :=
    funext fun x ↦ (PaperLib.Optimization.ballSmooth_def μ f x).symm
  rwa [← hcomm, hfn] at hderiv

/-- Continuity of the unit-ball smoothed gradient field `PaperLib.Optimization.ballSmoothGrad μ g`
whenever `g : E → E` is continuous. -/
theorem continuous_ballSmoothGrad_of_continuous {g : E → E} (hg : Continuous g) (μ : ℝ) :
    Continuous (PaperLib.Optimization.ballSmoothGrad μ g) := by
  rw [continuous_iff_continuousAt]
  intro x₀
  let m := TauCeti.Probability.uniformBallMeasure (0 : E) 1
  obtain ⟨C, hC⟩ := (isCompact_closedBall x₀ (1 + |μ|)).exists_bound_of_continuousOn hg.continuousOn
  have hmeas : ∀ᶠ x in 𝓝 x₀, AEStronglyMeasurable (fun t : E ↦ g (x + μ • t)) m :=
    Eventually.of_forall fun x ↦
      (hg.comp (continuous_const.add (continuous_const.smul continuous_id))).aestronglyMeasurable
  have hbound : ∀ᶠ x in 𝓝 x₀, ∀ᵐ t ∂m, ‖g (x + μ • t)‖ ≤ C := by
    filter_upwards [ball_mem_nhds x₀ zero_lt_one] with x hx
    filter_upwards [TauCeti.Probability.ae_mem_closedBall_uniformBallMeasure (0 : E) 1]
      with t ht
    rw [mem_closedBall_zero_iff] at ht
    rw [mem_ball, dist_eq_norm] at hx
    have hmem : x + μ • t ∈ closedBall x₀ (1 + |μ|) := by
      rw [mem_closedBall, dist_eq_norm, show (x + μ • t) - x₀ = (x - x₀) + μ • t by abel]
      calc ‖(x - x₀) + μ • t‖
          ≤ ‖x - x₀‖ + ‖μ • t‖ := norm_add_le _ _
        _ ≤ 1 + |μ| := add_le_add hx.le (by
            rw [norm_smul, Real.norm_eq_abs]
            exact mul_le_of_le_one_right (abs_nonneg μ) ht)
    exact hC _ hmem
  have hlim : ∀ᵐ t ∂m, ContinuousAt (fun x : E ↦ g (x + μ • t)) x₀ :=
    ae_of_all _ fun t ↦
      (hg.comp (continuous_id.add continuous_const)).continuousAt
  have hcont := continuousAt_of_dominated hmeas hbound (integrable_const C) hlim
  have hfn : (fun x ↦ ∫ t : E, g (x + μ • t) ∂m) = PaperLib.Optimization.ballSmoothGrad μ g :=
    funext fun x ↦ (PaperLib.Optimization.ballSmoothGrad_def μ g x).symm
  rwa [hfn] at hcont

/-- **Stokes ball-to-sphere identity (centered unit ball):** for any `C¹` function `f : E → ℝ`
with continuous gradient field `g : E → E` on a finite-dimensional real inner product space `E`,
`∫ u : Metric.sphere (0 : E) 1, f (u : E) • (u : E) ∂TauCeti.Probability.uniformSphereMeasure E =`
`((Module.finrank ℝ E : ℝ)⁻¹) • ∫ v, g v ∂TauCeti.Probability.uniformBallMeasure (0 : E) 1`. -/
theorem integral_mul_coe_uniformSphereMeasure_eq_div_finrank_ball
    {f : E → ℝ} {g : E → E}
    (hf : ∀ z : E, HasFDerivAt f (innerSL ℝ (g z)) z) (hg : Continuous g) :
    ∫ u : Metric.sphere (0 : E) 1, f (u : E) • (u : E)
        ∂TauCeti.Probability.uniformSphereMeasure E =
      ((Module.finrank ℝ E : ℝ)⁻¹) •
        ∫ v, g v ∂TauCeti.Probability.uniformBallMeasure (0 : E) 1 := by
  have hfc : Continuous f := continuous_iff_continuousAt.2 fun z ↦ (hf z).continuousAt
  refine ext_inner_right ℝ fun w ↦ ?_
  have hint_lhs : Integrable (fun u : sphere (0 : E) 1 ↦ f (u : E) • (u : E))
      (TauCeti.Probability.uniformSphereMeasure E) :=
    integrable_comp_sphere ((hfc.comp continuous_subtype_val).smul continuous_subtype_val)
  have hint_g : Integrable g (TauCeti.Probability.uniformBallMeasure (0 : E) 1) :=
    integrable_comp_uniformBallMeasure hg
  have hLHS : ⟪∫ u : sphere (0 : E) 1, f (u : E) • (u : E)
        ∂TauCeti.Probability.uniformSphereMeasure E, w⟫ =
      ((Module.finrank ℝ E : ℝ) * ((volume : Measure E) (ball (0 : E) 1)).toReal)⁻¹ *
        ∫ v in ball (0 : E) 1, ⟪g v, w⟫ ∂(volume : Measure E) := by
    rw [real_inner_comm, ← integral_inner hint_lhs]
    have hcomm : (fun u : sphere (0 : E) 1 ↦ ⟪w, f (u : E) • (u : E)⟫) =
        fun u : sphere (0 : E) 1 ↦ ⟪(u : E), w⟫ * f (u : E) :=
      funext fun u ↦ by rw [real_inner_comm, real_inner_smul_left, mul_comm]
    have hvol_rel : ((volume : Measure E).toSphere univ).toReal =
        (Module.finrank ℝ E : ℝ) * ((volume : Measure E) (ball (0 : E) 1)).toReal := by
      simpa only [measureReal_def] using Measure.toSphere_real_apply_univ (volume : Measure E)
    rw [hcomm, TauCeti.Probability.uniformSphereMeasure_def, integral_smul_measure, smul_eq_mul,
      ENNReal.toReal_inv, ← PaperLib.Optimization.integral_ball_inner_grad_eq_toSphere hf hg w,
      hvol_rel]
  have hRHS : ⟪((Module.finrank ℝ E : ℝ)⁻¹) •
        ∫ v, g v ∂TauCeti.Probability.uniformBallMeasure (0 : E) 1, w⟫ =
      ((Module.finrank ℝ E : ℝ)⁻¹) *
        ((((volume : Measure E) (ball (0 : E) 1)).toReal)⁻¹ *
          ∫ v in ball (0 : E) 1, ⟪g v, w⟫ ∂(volume : Measure E)) := by
    rw [real_inner_smul_left]
    congr 1
    rw [real_inner_comm, ← integral_inner hint_g]
    have hcomm : (fun v : E ↦ ⟪w, g v⟫) = fun v : E ↦ ⟪g v, w⟫ :=
      funext fun v ↦ real_inner_comm _ _
    rw [hcomm, TauCeti.Probability.uniformBallMeasure_of_ne_zero one_ne_zero,
      ProbabilityTheory.cond, integral_smul_measure, smul_eq_mul, ENNReal.toReal_inv]
  rw [hLHS, hRHS, mul_inv]
  ring

/-- **Shifted and scaled Stokes ball-to-sphere identity:** for any `C¹` function `f : E → ℝ`
with continuous gradient field `g : E → E`, any center `x : E`, and any scale `γ : ℝ`
(valid for all `γ : ℝ`, including `γ = 0`),
`∫ u : Metric.sphere (0 : E) 1, f (x + γ • (u : E)) • (u : E) ∂uniformSphereMeasure E =`
`(γ / (Module.finrank ℝ E : ℝ)) • ∫ v, g (x + γ • v) ∂uniformBallMeasure (0 : E) 1`. -/
theorem integral_add_smul_uniformSphereMeasure_eq_div_finrank_ball
    {f : E → ℝ} {g : E → E}
    (hf : ∀ z : E, HasFDerivAt f (innerSL ℝ (g z)) z) (hg : Continuous g)
    (x : E) (γ : ℝ) :
    ∫ u : Metric.sphere (0 : E) 1, f (x + γ • (u : E)) • (u : E)
        ∂TauCeti.Probability.uniformSphereMeasure E =
      (γ / (Module.finrank ℝ E : ℝ)) •
        ∫ v, g (x + γ • v) ∂TauCeti.Probability.uniformBallMeasure (0 : E) 1 := by
  have hg₁ : Continuous fun z : E ↦ γ • g (x + γ • z) :=
    continuous_const.smul (hg.comp (continuous_const.add (continuous_const.smul continuous_id)))
  have hstokes := integral_mul_coe_uniformSphereMeasure_eq_div_finrank_ball
    (hasFDerivAt_affine_comp hf x γ) hg₁
  simpa only [integral_smul, smul_smul, inv_mul_eq_div] using hstokes

/-- **Spherical Stokes unbiasedness for general `C¹` objectives:** in positive dimension and for
`0 < μ`, the two-point spherical estimator `PaperLib.Optimization.zerothOrderOracle μ f x` has
expectation `PaperLib.Optimization.ballSmoothGrad μ g x` under
`TauCeti.Probability.uniformSphereMeasure E` whenever `f` has continuous gradient field `g`. -/
theorem integral_zerothOrderOracle_eq_ballSmoothGrad_of_continuous_fderiv [Nontrivial E]
    {μ : ℝ} {f : E → ℝ} {g : E → E}
    (hf : ∀ z : E, HasFDerivAt f (innerSL ℝ (g z)) z) (hg : Continuous g)
    (hμ : 0 < μ) (x : E) :
    ∫ s : Metric.sphere (0 : E) 1, PaperLib.Optimization.zerothOrderOracle μ f x s
        ∂TauCeti.Probability.uniformSphereMeasure E =
      PaperLib.Optimization.ballSmoothGrad μ g x := by
  have hfc : Continuous f := continuous_iff_continuousAt.2 fun z ↦ (hf z).continuousAt
  have h_add : Integrable (fun s : sphere (0 : E) 1 ↦ f (x + μ • (s : E)) • (s : E))
      (TauCeti.Probability.uniformSphereMeasure E) :=
    integrable_comp_sphere
      ((hfc.comp (continuous_const.add (continuous_const.smul continuous_subtype_val))).smul
        continuous_subtype_val)
  have h_const : Integrable (fun s : sphere (0 : E) 1 ↦ f x • (s : E))
      (TauCeti.Probability.uniformSphereMeasure E) :=
    integrable_comp_sphere (continuous_const.smul continuous_subtype_val)
  have hfun : PaperLib.Optimization.zerothOrderOracle μ f x =
      fun s : sphere (0 : E) 1 ↦
        ((finrank ℝ E : ℝ) / μ) • (f (x + μ • (s : E)) • (s : E) - f x • (s : E)) := by
    ext s
    simp only [PaperLib.Optimization.zerothOrderOracle_def, sub_smul]
  rw [hfun, integral_smul, integral_sub h_add h_const, integral_smul,
    TauCeti.Probability.integral_coe_uniformSphereMeasure, smul_zero, sub_zero,
    integral_add_smul_uniformSphereMeasure_eq_div_finrank_ball hf hg x μ,
    ← PaperLib.Optimization.ballSmoothGrad_def, smul_smul]
  have hd_ne : (finrank ℝ E : ℝ) ≠ 0 := (Nat.cast_pos.2 finrank_pos).ne'
  have hμ_ne : μ ≠ 0 := hμ.ne'
  rw [div_mul_div_cancel₀ hμ_ne, div_self hd_ne, one_smul]

/-- **Symmetric two-point Stokes ball-to-sphere identity:** for any `C¹` function `f : E → ℝ`
with continuous gradient field `g : E → E`, any center `x : E`, and any scale `γ : ℝ`,
`∫ u, (f (x + γ • u) - f (x - γ • u)) • u ∂uniformSphereMeasure E =`
`(γ / dim E) • ∫ v, (g (x + γ • v) + g (x - γ • v)) ∂uniformBallMeasure 0 1`. -/
theorem integral_sub_smul_uniformSphereMeasure_eq_div_finrank_ball
    {f : E → ℝ} {g : E → E}
    (hf : ∀ z : E, HasFDerivAt f (innerSL ℝ (g z)) z) (hg : Continuous g)
    (x : E) (γ : ℝ) :
    ∫ u : Metric.sphere (0 : E) 1,
        (f (x + γ • (u : E)) - f (x - γ • (u : E))) • (u : E)
        ∂TauCeti.Probability.uniformSphereMeasure E =
      (γ / (Module.finrank ℝ E : ℝ)) •
        ∫ v, (g (x + γ • v) + g (x - γ • v))
          ∂TauCeti.Probability.uniformBallMeasure (0 : E) 1 := by
  have hg_sub : Continuous fun z : E ↦ γ • (g (x + γ • z) + g (x - γ • z)) :=
    continuous_const.smul
      ((hg.comp (continuous_const.add (continuous_const.smul continuous_id))).add
        (hg.comp (continuous_const.sub (continuous_const.smul continuous_id))))
  have hstokes := integral_mul_coe_uniformSphereMeasure_eq_div_finrank_ball
    (hasFDerivAt_sub_smul hf x γ) hg_sub
  simpa only [integral_smul, smul_smul, inv_mul_eq_div] using hstokes

/-- **Composed symmetric two-point Stokes identity:** for any `C¹` objective `f : E → ℝ` with
continuous gradient field `g : E → E` and any `C¹` scalar map `ρ : ℝ → ℝ` with continuous
derivative `ρ' : ℝ → ℝ`,
`∫ u, ρ (f (x + γ • u) - f (x - γ • u)) • u ∂uniformSphereMeasure E =`
`(γ / dim E) • ∫ v, ρ' (f (x + γ • v) - f (x - γ • v)) • (g (x + γ • v) + g (x - γ • v))`
`∂uniformBallMeasure 0 1`. -/
theorem integral_comp_sub_smul_uniformSphereMeasure_eq_div_finrank_ball
    {f : E → ℝ} {g : E → E}
    (hf : ∀ z : E, HasFDerivAt f (innerSL ℝ (g z)) z) (hg : Continuous g)
    {ρ ρ' : ℝ → ℝ} (hρ : ∀ t : ℝ, HasDerivAt ρ (ρ' t) t) (hρ' : Continuous ρ')
    (x : E) (γ : ℝ) :
    ∫ u : Metric.sphere (0 : E) 1,
        ρ (f (x + γ • (u : E)) - f (x - γ • (u : E))) • (u : E)
        ∂TauCeti.Probability.uniformSphereMeasure E =
      (γ / (Module.finrank ℝ E : ℝ)) •
        ∫ v, ρ' (f (x + γ • v) - f (x - γ • v)) • (g (x + γ • v) + g (x - γ • v))
          ∂TauCeti.Probability.uniformBallMeasure (0 : E) 1 := by
  have hfc : Continuous f := continuous_iff_continuousAt.2 fun z ↦ (hf z).continuousAt
  let d : E → ℝ := fun z ↦ f (x + γ • z) - f (x - γ • z)
  let G : E → E := fun z ↦ γ • (ρ' (d z) • (g (x + γ • z) + g (x - γ • z)))
  have hd_cont : Continuous d :=
    (hfc.comp (continuous_const.add (continuous_const.smul continuous_id))).sub
      (hfc.comp (continuous_const.sub (continuous_const.smul continuous_id)))
  have hG_cont : Continuous G :=
    continuous_const.smul
      ((hρ'.comp hd_cont).smul
        ((hg.comp (continuous_const.add (continuous_const.smul continuous_id))).add
          (hg.comp (continuous_const.sub (continuous_const.smul continuous_id)))))
  have hF_deriv : ∀ z : E, HasFDerivAt (fun w : E ↦ ρ (d w)) (innerSL ℝ (G z)) z := fun z ↦ by
    have hcomp := (hρ (d z)).comp_hasFDerivAt z (hasFDerivAt_sub_smul hf x γ z)
    refine hcomp.congr_fderiv ?_
    ext w
    simp only [G, smul_apply, coe_innerSL_apply, smul_eq_mul, real_inner_smul_left]
    ring
  have hstokes := integral_mul_coe_uniformSphereMeasure_eq_div_finrank_ball hF_deriv hG_cont
  have hpull : ∫ v, G v ∂TauCeti.Probability.uniformBallMeasure (0 : E) 1 =
      γ • ∫ v, ρ' (d v) • (g (x + γ • v) + g (x - γ • v))
        ∂TauCeti.Probability.uniformBallMeasure (0 : E) 1 :=
    integral_smul γ _
  rw [hpull, smul_smul, inv_mul_eq_div] at hstokes
  exact hstokes

end StokesIdentities

/-! ### Positive quadratic evaluations and negative sharpness counterexample -/

section Witnesses

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Exact closed-form evaluation of the shifted spherical Stokes integral on `y ↦ ‖y‖ ^ 2 / 2`:
`∫ u, (‖x + γ • u‖ ^ 2 / 2) • u ∂uniformSphereMeasure E = (γ / dim E) • x`. -/
theorem integral_add_smul_uniformSphereMeasure_half_norm_sq (x : E) (γ : ℝ) :
    ∫ u : Metric.sphere (0 : E) 1, (‖x + γ • (u : E)‖ ^ 2 / 2) • (u : E)
        ∂TauCeti.Probability.uniformSphereMeasure E =
      (γ / (Module.finrank ℝ E : ℝ)) • x := by
  have hf : ∀ z : E, HasFDerivAt (fun y : E ↦ ‖y‖ ^ 2 / 2) (innerSL ℝ (id z)) z :=
    TauCeti.hasLipschitzGrad_half_norm_sq.hasFDerivAt
  rw [integral_add_smul_uniformSphereMeasure_eq_div_finrank_ball hf continuous_id x γ]
  let m := TauCeti.Probability.uniformBallMeasure (0 : E) 1
  have : IsProbabilityMeasure m :=
    TauCeti.Probability.isProbabilityMeasure_uniformBallMeasure zero_le_one
  have hid : Integrable (fun v : E ↦ v) m :=
    (TauCeti.Probability.memLp_id_uniformBallMeasure (0 : E) 1 1).integrable le_rfl
  have hsmul : Integrable (fun v : E ↦ γ • v) m := hid.smul γ
  have hball : ∫ v : E, (id (x + γ • v)) ∂m = x := by
    simp only [id_eq]
    rw [integral_add (integrable_const x) hsmul, integral_smul,
      TauCeti.Probability.integral_id_uniformBallMeasure (0 : E) zero_le_one, smul_zero,
      integral_const, probReal_univ, one_smul, add_zero]
  rw [hball]

/-- Exact closed-form evaluation of the centered spherical Stokes integral on
`y ↦ ‖y - c‖ ^ 2 / 2`, yielding the non-vanishing vector `-((dim E)⁻¹) • c`. -/
theorem integral_mul_coe_uniformSphereMeasure_half_norm_sq (c : E) :
    ∫ u : Metric.sphere (0 : E) 1, (‖(u : E) - c‖ ^ 2 / 2) • (u : E)
        ∂TauCeti.Probability.uniformSphereMeasure E =
      -((Module.finrank ℝ E : ℝ)⁻¹ • c) := by
  have heq : (fun u : sphere (0 : E) 1 ↦ (‖(u : E) - c‖ ^ 2 / 2) • (u : E)) =
      fun u : sphere (0 : E) 1 ↦ (‖(-c) + (1 : ℝ) • (u : E)‖ ^ 2 / 2) • (u : E) := by
    ext u
    rw [one_smul, neg_add_eq_sub]
  rw [heq, integral_add_smul_uniformSphereMeasure_half_norm_sq (-c) 1, one_div, smul_neg]

/-- Positive non-vacuity witness on any nontrivial finite-dimensional real inner product space `E`:
for `f y = ‖y - x‖ ^ 2 / 2` with `x ≠ 0` and gradient `g y = y - x`, both sides of the Stokes
ball-to-sphere identity equal the nonzero vector `-((dim E)⁻¹ • x)`. -/
theorem exists_fkm_half_norm_sq_witness [Nontrivial E] :
    ∃ (x : E) (f : E → ℝ) (g : E → E),
      x ≠ 0 ∧
      (∀ z : E, HasFDerivAt f (innerSL ℝ (g z)) z) ∧
      Continuous g ∧
      (∫ u : Metric.sphere (0 : E) 1, f (u : E) • (u : E)
          ∂TauCeti.Probability.uniformSphereMeasure E =
        ((Module.finrank ℝ E : ℝ)⁻¹) •
          ∫ v, g v ∂TauCeti.Probability.uniformBallMeasure (0 : E) 1) ∧
      ∫ u : Metric.sphere (0 : E) 1, f (u : E) • (u : E)
          ∂TauCeti.Probability.uniformSphereMeasure E ≠ 0 := by
  obtain ⟨x, hx⟩ := exists_ne (0 : E)
  let f : E → ℝ := fun y ↦ ‖y - x‖ ^ 2 / 2
  let g : E → E := fun y ↦ y - x
  have hf : ∀ z : E, HasFDerivAt f (innerSL ℝ (g z)) z := fun z ↦ by
    have hcomp := (TauCeti.hasLipschitzGrad_half_norm_sq.hasFDerivAt (z - x)).comp z
      ((hasFDerivAt_id z).sub_const x)
    refine hcomp.congr_fderiv ?_
    ext w
    simp [g]
  have hg : Continuous g := continuous_id.sub continuous_const
  have hstokes := integral_mul_coe_uniformSphereMeasure_eq_div_finrank_ball hf hg
  have heval : ∫ u : sphere (0 : E) 1, f (u : E) • (u : E)
        ∂TauCeti.Probability.uniformSphereMeasure E =
      -((Module.finrank ℝ E : ℝ)⁻¹ • x) :=
    integral_mul_coe_uniformSphereMeasure_half_norm_sq x
  have hne : -((Module.finrank ℝ E : ℝ)⁻¹ • x) ≠ 0 := by
    have hd_pos : (0 : ℝ) < Module.finrank ℝ E := Nat.cast_pos.2 finrank_pos
    exact neg_ne_zero.2 (smul_ne_zero (inv_ne_zero hd_pos.ne') hx)
  exact ⟨x, f, g, hx, hf, hg, hstokes, by rwa [heval]⟩

/-- Negative sharpness witness on `ℝ`: the cubic `f x = x ^ 3` with gradient `g x = 3 * x ^ 2`
satisfies the Stokes ball-to-sphere identity (`1 = 1`), whereas replacing the unit-ball expectation
by the unit-sphere expectation of `g` yields `3 ≠ 1`. -/
theorem exists_spherical_fkm_cube_counterexample :
    ∃ (f g : ℝ → ℝ),
      (∀ x : ℝ, f x = x ^ 3) ∧
      (∀ x : ℝ, g x = 3 * x ^ 2) ∧
      (∀ z : ℝ, HasFDerivAt f (innerSL ℝ (g z)) z) ∧
      Continuous g ∧
      (∫ u : Metric.sphere (0 : ℝ) 1, f (u : ℝ) • (u : ℝ)
          ∂TauCeti.Probability.uniformSphereMeasure ℝ = 1) ∧
      (((Module.finrank ℝ ℝ : ℝ)⁻¹) •
        ∫ v : ℝ, g v ∂TauCeti.Probability.uniformBallMeasure (0 : ℝ) 1 = 1) ∧
      ((1 : ℝ)⁻¹ •
        ∫ u : Metric.sphere (0 : ℝ) 1, g (u : ℝ)
          ∂TauCeti.Probability.uniformSphereMeasure ℝ = 3) ∧
      (∫ u : Metric.sphere (0 : ℝ) 1, f (u : ℝ) • (u : ℝ)
          ∂TauCeti.Probability.uniformSphereMeasure ℝ ≠
        (1 : ℝ)⁻¹ •
          ∫ u : Metric.sphere (0 : ℝ) 1, g (u : ℝ)
            ∂TauCeti.Probability.uniformSphereMeasure ℝ) := by
  let f : ℝ → ℝ := fun x ↦ x ^ 3
  let g : ℝ → ℝ := fun x ↦ 3 * x ^ 2
  have hf : ∀ z : ℝ, HasFDerivAt f (innerSL ℝ (g z)) z := fun z ↦ by
    have hd : HasDerivAt f (g z) z := by
      simpa [f, g] using hasDerivAt_pow 3 z
    refine hd.hasFDerivAt.congr_fderiv ?_
    ext
    simp
  have hg : Continuous g := continuous_const.mul (continuous_pow 2)
  have hlhs : ∫ u : sphere (0 : ℝ) 1, f (u : ℝ) • (u : ℝ)
      ∂TauCeti.Probability.uniformSphereMeasure ℝ = 1 := by
    have hmap := integral_map (μ := TauCeti.Probability.uniformSphereMeasure ℝ)
      measurable_subtype_coe.aemeasurable
      (by fun_prop : Continuous fun t : ℝ ↦ t ^ 3 * t).aestronglyMeasurable
    rw [TauCeti.Probability.map_coe_uniformSphereMeasure_real,
      TauCeti.Probability.integral_rademacherMeasure] at hmap
    norm_num at hmap
    simpa only [f, smul_eq_mul] using hmap.symm
  have hball : ((Module.finrank ℝ ℝ : ℝ)⁻¹) •
      ∫ v : ℝ, g v ∂TauCeti.Probability.uniformBallMeasure (0 : ℝ) 1 = 1 := by
    have hsq := TauCeti.Probability.integral_norm_sub_sq_uniformBallMeasure (0 : ℝ) zero_le_one
    simp only [sub_zero, Real.norm_eq_abs, sq_abs, finrank_self, Nat.cast_one, one_pow,
      mul_one] at hsq
    have hball_val : ∫ v : ℝ, g v ∂TauCeti.Probability.uniformBallMeasure (0 : ℝ) 1 = 1 := by
      simp only [g]
      rw [integral_const_mul, hsq]
      norm_num
    rw [finrank_self, Nat.cast_one, inv_one, one_smul, hball_val]
  have hsphere : (1 : ℝ)⁻¹ • ∫ u : sphere (0 : ℝ) 1, g (u : ℝ)
      ∂TauCeti.Probability.uniformSphereMeasure ℝ = 3 := by
    have hmap := integral_map (μ := TauCeti.Probability.uniformSphereMeasure ℝ)
      measurable_subtype_coe.aemeasurable
      (by fun_prop : Continuous fun t : ℝ ↦ 3 * t ^ 2).aestronglyMeasurable
    rw [TauCeti.Probability.map_coe_uniformSphereMeasure_real,
      TauCeti.Probability.integral_rademacherMeasure] at hmap
    norm_num at hmap
    simpa only [g, inv_one, one_smul] using hmap.symm
  refine ⟨f, g, fun _ ↦ rfl, fun _ ↦ rfl, hf, hg, hlhs, hball, hsphere, ?_⟩
  rw [hlhs, hsphere]
  norm_num

end Witnesses

end NonsmoothOptimization

end
