/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

import PaperLib.MeasureTheory.Integral.StrongLogConcave.Basic
import PaperLib.MeasureTheory.Integral.StrongLogConcave.Covariance
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Convex.Measure
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Probability.Distributions.Gaussian.Density
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.Symmetry

/-!
# Gaussian $L^1$-Poincaré, Dilation Derivative, and Convex Cheeger Bounds

This module establishes the Maurey--Pisier Gaussian $L^1$-Poincaré inequality on finite-dimensional
real inner product spaces, the exact Gaussian dilation derivative identity for null-measurable sets,
and sharp Gaussian Cheeger / dilation lower bounds for convex sets with positive inradius as well
as centrally symmetric convex sets.

## Main declarations

* `ProbabilityTheory.integral_abs_sub_stdGaussian_le`: **Maurey--Pisier Gaussian $L^1$-Poincaré
  inequality**. For $f \in C^1(E, \mathbb{R})$ with bounded values and bounded gradient,
  $\iint |f(y) - f(x)|\,d\gamma(y)\,d\gamma(x) \le \sqrt{\pi / 2} \int \|\nabla f(x)\|\,d\gamma(x)$.
* `ProbabilityTheory.hasDerivAt_stdGaussian_real_exp_smul`: **Gaussian exponential dilation
  derivative identity**. For any $\gamma$-null-measurable set $K \subseteq E$,
  $\frac{d}{dt}\big|_{t=0} \gamma(e^t K) = \int_K (\dim E - \|x\|^2)\,d\gamma(x)$.
* `ProbabilityTheory.hasDerivAt_stdGaussian_real_one_add_smul`: **Gaussian linear dilation
  derivative identity** $\frac{d}{dt}\big|_{t=0} \gamma((1 + t) K) =
  \int_K (\dim E - \|x\|^2)\,d\gamma(x)$.
* `ProbabilityTheory.integral_finrank_sub_norm_sq_ge_of_closedBall_subset`: **Gaussian dilation
  Cheeger bound with positive inradius**. If $K$ is convex and contains the closed ball of radius
  $r > 0$ around $0$, then
  $r \sqrt{2/\pi}\,\gamma(K)(1 - \gamma(K)) \le \int_K (\dim E - \|x\|^2)\,d\gamma(x)$.
* `ProbabilityTheory.integral_finrank_sub_norm_sq_ge_of_symmetric_convex`: **Gaussian dilation
  lower bound for centrally symmetric convex sets**. If $K$ is convex and $-K \subseteq K$, then
  $\frac{1}{2\sqrt{2\pi}}\,\gamma(K)(1 - \gamma(K)) \le \int_K (\dim E - \|x\|^2)\,d\gamma(x)$.
* `ProbabilityTheory.stdGaussian_dilation_closedBall_witness`: concrete non-vacuity witness on
  $[-1, 1] \subseteq \mathbb{R}$ exhibiting strict positivity of the lower bound.
* `ProbabilityTheory.stdGaussian_dilation_univ_sharpness`: sharpness boundary check at
  $K = \mathrm{Set.univ}$ showing exact equality $0 = 0$.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set Topology
open scoped ENNReal NNReal Pointwise RealInnerProductSpace

namespace ProbabilityTheory

private lemma hasDerivAt_cutoff_sq (u : ℝ) :
    HasDerivAt (fun v : ℝ ↦ (max (1 - v) 0) ^ 2) (-2 * max (1 - u) 0) u := by
  let ψ : ℝ → ℝ := fun v ↦ (max (1 - v) 0) ^ 2
  change HasDerivAt ψ (-2 * max (1 - u) 0) u
  rcases lt_trichotomy u 1 with hlt | rfl | hgt
  · have heq : ψ =ᶠ[𝓝 u] fun v : ℝ ↦ (1 - v) ^ 2 := by
      filter_upwards [Iio_mem_nhds hlt] with v hv
      simp only [ψ, max_eq_left (sub_nonneg.mpr (Set.mem_Iio.mp hv).le)]
    have hd : HasDerivAt (fun v : ℝ ↦ (1 - v) ^ 2) (-2 * (1 - u)) u := by
      have hd0 : HasDerivAt (fun v : ℝ ↦ 1 - 2 * v + v ^ 2) (0 - 2 + 2 * u) u := by
        have hlin : HasDerivAt (fun v : ℝ ↦ 2 * v) 2 u := by
          simpa using (hasDerivAt_id u).const_mul (2 : ℝ)
        have hsq : HasDerivAt (fun v : ℝ ↦ v ^ 2) (2 * u) u := by
          simpa using hasDerivAt_pow 2 u
        exact ((hasDerivAt_const u (1 : ℝ)).sub hlin).add hsq
      refine (hd0.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun v ↦ by ring)).congr_deriv ?_
      ring
    rw [max_eq_left (sub_nonneg.mpr hlt.le)]
    exact hd.congr_of_eventuallyEq heq
  · rw [show -2 * max (1 - (1 : ℝ)) 0 = 0 by simp, hasDerivAt_iff_tendsto]
    have hbound : ∀ v : ℝ, ‖v - 1‖⁻¹ * ‖ψ v - ψ 1 - (v - 1) • (0 : ℝ)‖ ≤ |v - 1| := by
      intro v
      have hψ1 : ψ 1 = 0 := by simp [ψ]
      rw [hψ1, smul_zero, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (sq_nonneg (max (1 - v) 0))]
      have hle : (max (1 - v) 0) ^ 2 ≤ |v - 1| ^ 2 := by
        by_cases hv : v ≤ 1
        · rw [max_eq_left (sub_nonneg.mpr hv), sq_abs]; ring_nf; exact le_rfl
        · rw [max_eq_right (by linarith), zero_pow two_ne_zero]; exact sq_nonneg _
      by_cases h0 : |v - 1| = 0
      · simp [h0]
      · have hpos : 0 < |v - 1| := lt_of_le_of_ne (abs_nonneg _) (Ne.symm h0)
        calc |v - 1|⁻¹ * (max (1 - v) 0) ^ 2 ≤ |v - 1|⁻¹ * |v - 1| ^ 2 :=
              mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hpos.le)
          _ = |v - 1| := by field_simp [hpos.ne']
    have htend : Tendsto (fun v : ℝ ↦ |v - 1|) (𝓝 (1 : ℝ)) (𝓝 0) := by
      have hc : Continuous (fun v : ℝ ↦ |v - 1|) := by fun_prop
      simpa using (hc.continuousAt (x := (1 : ℝ))).tendsto
    exact squeeze_zero (fun v ↦ mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (norm_nonneg _))
      hbound htend
  · have heq : ψ =ᶠ[𝓝 u] fun _ : ℝ ↦ (0 : ℝ) := by
      filter_upwards [Ioi_mem_nhds hgt] with v hv
      simp only [ψ, max_eq_right (by linarith [Set.mem_Ioi.mp hv] : 1 - v ≤ 0), sq, mul_zero]
    rw [show -2 * max (1 - u) 0 = 0 by simp [max_eq_right (by linarith : 1 - u ≤ 0)]]
    exact (hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq heq

private lemma contDiff_one_cutoff_sq :
    ContDiff ℝ 1 (fun u : ℝ ↦ (max (1 - u) 0) ^ 2) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun u ↦ (hasDerivAt_cutoff_sq u).differentiableAt, ?_⟩
  have heq : deriv (fun u : ℝ ↦ (max (1 - u) 0) ^ 2) = fun u ↦ -2 * max (1 - u) 0 :=
    funext fun u ↦ (hasDerivAt_cutoff_sq u).deriv
  rw [heq]
  fun_prop

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-! ### 1. Maurey--Pisier Gaussian $L^1$-Poincaré Inequality -/

section MaureyPisier

private lemma integral_abs_inner_stdGaussian (w : E) :
    ∫ y : E, |⟪w, y⟫| ∂(stdGaussian E) = Real.sqrt (2 / Real.pi) * ‖w‖ := by
  let L : StrongDual ℝ E := innerSL ℝ w
  let v : ℝ≥0 := ⟨‖w‖ ^ 2, sq_nonneg _⟩
  have hmap : (stdGaussian E).map L = gaussianReal 0 v := by
    have h1 := IsGaussian.map_eq_gaussianReal (μ := stdGaussian E) L
    rw [integral_strongDual_stdGaussian, variance_dual_stdGaussian, innerSL_apply_norm ℝ w] at h1
    have hv : (‖w‖ ^ 2).toNNReal = v := NNReal.eq (Real.coe_toNNReal _ (sq_nonneg _))
    rwa [hv] at h1
  calc ∫ y : E, |⟪w, y⟫| ∂(stdGaussian E)
      = ∫ t : ℝ, |t| ∂((stdGaussian E).map L) := by
          rw [integral_map L.continuous.measurable.aemeasurable
            continuous_abs.aestronglyMeasurable]
          rfl
    _ = ∫ t : ℝ, |t| ∂(gaussianReal 0 v) := by rw [hmap]
    _ = Real.sqrt (2 * (v : ℝ) / Real.pi) := TauCeti.Probability.integral_abs_gaussianReal v
    _ = Real.sqrt (2 / Real.pi) * ‖w‖ := by
          change Real.sqrt (2 * ‖w‖ ^ 2 / Real.pi) = Real.sqrt (2 / Real.pi) * ‖w‖
          rw [show 2 * ‖w‖ ^ 2 / Real.pi = (2 / Real.pi) * ‖w‖ ^ 2 by ring,
            Real.sqrt_mul (by positivity), Real.sqrt_sq (norm_nonneg w)]

private lemma integrable_norm_add_norm_stdGaussian :
    Integrable (fun p : E × E ↦ ‖p.1‖ + ‖p.2‖) ((stdGaussian E).prod (stdGaussian E)) := by
  set γ : Measure E := stdGaussian E
  have h1 : Integrable (fun x : E ↦ ‖x‖) γ := (IsGaussian.integrable_id (μ := γ)).norm
  exact ((measurePreserving_fst (μ := γ) (ν := γ)).integrable_comp_of_integrable h1).add
    ((measurePreserving_snd (μ := γ) (ν := γ)).integrable_comp_of_integrable h1)

/-- **Maurey--Pisier Gaussian $L^1$-Poincaré inequality**: for every $C^1$ function `f : E → ℝ`
with bounded values and bounded gradient on a finite-dimensional real inner product space `E`,
`∫ x, ∫ y, |f y - f x| ∂(stdGaussian E) ∂(stdGaussian E) ≤
  √(π / 2) * ∫ x, ‖gradient f x‖ ∂(stdGaussian E)`. -/
theorem integral_abs_sub_stdGaussian_le
    {f : E → ℝ} (hf : ContDiff ℝ 1 f)
    (hf_bdd : ∃ M, ∀ x, |f x| ≤ M)
    (hg_bdd : ∃ L, ∀ x, ‖gradient f x‖ ≤ L) :
    ∫ x, ∫ y, |f y - f x| ∂(stdGaussian E) ∂(stdGaussian E) ≤
      Real.sqrt (Real.pi / 2) * ∫ x, ‖gradient f x‖ ∂(stdGaussian E) := by
  obtain ⟨M, hM⟩ := hf_bdd
  obtain ⟨L, hL⟩ := hg_bdd
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have hL0 : 0 ≤ L := (norm_nonneg _).trans (hL 0)
  set γ : Measure E := stdGaussian E
  have hgrad_cont : Continuous (gradient f) :=
    (InnerProductSpace.toDual ℝ E).symm.continuous.comp (hf.continuous_fderiv one_ne_zero)
  -- Pointwise FTC along the orthogonal interpolation path `θ ↦ cos θ • x + sin θ • y`.
  let G : ℝ → E × E → ℝ := fun θ p ↦
    |⟪gradient f (Real.cos θ • p.1 + Real.sin θ • p.2),
      (-Real.sin θ) • p.1 + Real.cos θ • p.2⟫|
  have hG_cont : Continuous (Function.uncurry G) := by
    have h1 : Continuous (fun q : ℝ × (E × E) ↦ Real.cos q.1 • q.2.1 + Real.sin q.1 • q.2.2) := by
      fun_prop
    have h2 : Continuous (fun q : ℝ × (E × E) ↦
        (-Real.sin q.1) • q.2.1 + Real.cos q.1 • q.2.2) := by
      fun_prop
    exact continuous_abs.comp ((hgrad_cont.comp h1).inner h2)
  have hpt : ∀ p : E × E, |f p.2 - f p.1| ≤ ∫ θ in Set.Ioc (0 : ℝ) (Real.pi / 2), G θ p := by
    intro p
    let path : ℝ → E := fun θ ↦ Real.cos θ • p.1 + Real.sin θ • p.2
    have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) (Real.pi / 2),
        HasDerivAt (f ∘ path)
          ⟪gradient f (path θ), (-Real.sin θ) • p.1 + Real.cos θ • p.2⟫ θ := by
      intro θ _
      have hpath : HasDerivAt path ((-Real.sin θ) • p.1 + Real.cos θ • p.2) θ :=
        ((Real.hasDerivAt_cos θ).smul_const p.1).add ((Real.hasDerivAt_sin θ).smul_const p.2)
      have hf_at : HasFDerivAt f (InnerProductSpace.toDual ℝ E (gradient f (path θ))) (path θ) :=
        ((hf.differentiable one_ne_zero (path θ)).hasGradientAt).hasFDerivAt
      simpa using hf_at.comp_hasDerivAt θ hpath
    have hint_path : IntervalIntegrable
        (fun θ ↦ ⟪gradient f (path θ), (-Real.sin θ) • p.1 + Real.cos θ • p.2⟫)
        volume 0 (Real.pi / 2) := by
      have hc : Continuous (fun θ ↦
          ⟪gradient f (path θ), (-Real.sin θ) • p.1 + Real.cos θ • p.2⟫) := by
        have hp_cont : Continuous path := by fun_prop
        exact (hgrad_cont.comp hp_cont).inner (by fun_prop)
      exact hc.intervalIntegrable _ _
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_path
    have hp0 : path 0 = p.1 := by simp [path]
    have hp1 : path (Real.pi / 2) = p.2 := by simp [path]
    simp only [Function.comp_apply, hp0, hp1] at hftc
    rw [← hftc]
    have habs := intervalIntegral.norm_integral_le_integral_norm
      (μ := volume) (f := fun θ ↦ ⟪gradient f (path θ), (-Real.sin θ) • p.1 + Real.cos θ • p.2⟫)
      Real.pi_div_two_pos.le
    rw [← intervalIntegral.integral_of_le Real.pi_div_two_pos.le]
    simpa only [Real.norm_eq_abs, G, path] using habs
  -- Joint integrability of `G` on `Ioc 0 (π / 2) × (E × E)`.
  have hG_bound : ∀ θ (p : E × E), G θ p ≤ L * (‖p.1‖ + ‖p.2‖) := by
    intro θ p
    calc G θ p
        ≤ ‖gradient f (Real.cos θ • p.1 + Real.sin θ • p.2)‖ *
            ‖(-Real.sin θ) • p.1 + Real.cos θ • p.2‖ := abs_real_inner_le_norm _ _
      _ ≤ L * (‖p.1‖ + ‖p.2‖) := by
          refine mul_le_mul (hL _) ?_ (norm_nonneg _) hL0
          calc ‖(-Real.sin θ) • p.1 + Real.cos θ • p.2‖
              ≤ ‖(-Real.sin θ) • p.1‖ + ‖Real.cos θ • p.2‖ := norm_add_le _ _
            _ = |Real.sin θ| * ‖p.1‖ + |Real.cos θ| * ‖p.2‖ := by
                simp [norm_smul, Real.norm_eq_abs]
            _ ≤ 1 * ‖p.1‖ + 1 * ‖p.2‖ := add_le_add
                (mul_le_mul_of_nonneg_right (Real.abs_sin_le_one θ) (norm_nonneg _))
                (mul_le_mul_of_nonneg_right (Real.abs_cos_le_one θ) (norm_nonneg _))
            _ = ‖p.1‖ + ‖p.2‖ := by ring
  set μI : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) (Real.pi / 2))
  have hμI_fin : IsFiniteMeasure μI := ⟨by simp [μI]⟩
  have hG_int_prod : Integrable (Function.uncurry G) (μI.prod (γ.prod γ)) := by
    have hdom : Integrable (fun q : ℝ × (E × E) ↦ L * (‖q.2.1‖ + ‖q.2.2‖))
        (μI.prod (γ.prod γ)) := by
      have hprod := (integrable_const (1 : ℝ) (μ := μI)).mul_prod
        ((integrable_norm_add_norm_stdGaussian (E := E)).const_mul L)
      simpa only [one_mul] using hprod
    refine hdom.mono' hG_cont.aestronglyMeasurable (ae_of_all _ fun q ↦ ?_)
    dsimp only [Function.uncurry]
    rw [Real.norm_eq_abs, abs_of_nonneg (abs_nonneg _)]
    exact hG_bound q.1 q.2
  have hf_sub_int : Integrable (fun p : E × E ↦ |f p.2 - f p.1|) (γ.prod γ) := by
    refine Integrable.of_bound
      (continuous_abs.comp ((hf.continuous.comp continuous_snd).sub
        (hf.continuous.comp continuous_fst))).aestronglyMeasurable (2 * M)
      (ae_of_all _ fun p ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (abs_nonneg _)]
    calc |f p.2 - f p.1| ≤ |f p.2| + |f p.1| := abs_sub _ _
      _ ≤ M + M := add_le_add (hM _) (hM _)
      _ = 2 * M := by ring
  -- Rotational invariance of `γ.prod γ` evaluates the inner integral independently of `θ`.
  have hrot_eval : ∀ θ : ℝ,
      ∫ p : E × E, G θ p ∂(γ.prod γ) =
        Real.sqrt (2 / Real.pi) * ∫ x : E, ‖gradient f x‖ ∂γ := by
    intro θ
    have hrot : (γ.prod γ).map (ContinuousLinearMap.rotation θ) = γ.prod γ :=
      IsGaussian.map_rotation_eq_self (μ := γ) integral_id_stdGaussian θ
    let H : E × E → ℝ := fun q ↦ |⟪gradient f q.1, q.2⟫|
    have hH_cont : Continuous H :=
      continuous_abs.comp ((hgrad_cont.comp continuous_fst).inner continuous_snd)
    have hG_eq : ∀ p : E × E, G θ p = H (ContinuousLinearMap.rotation θ p) := fun p ↦ by
      simp [G, H, ContinuousLinearMap.rotation_apply, neg_smul]
    have hH_int : Integrable H (γ.prod γ) := by
      refine ((integrable_norm_add_norm_stdGaussian (E := E)).const_mul L).mono'
        hH_cont.aestronglyMeasurable (ae_of_all _ fun q ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (abs_nonneg _)]
      calc |⟪gradient f q.1, q.2⟫|
          ≤ ‖gradient f q.1‖ * ‖q.2‖ := abs_real_inner_le_norm _ _
        _ ≤ L * (‖q.1‖ + ‖q.2‖) :=
            mul_le_mul (hL _) (le_add_of_nonneg_left (norm_nonneg _)) (norm_nonneg _) hL0
    calc ∫ p : E × E, G θ p ∂(γ.prod γ)
        = ∫ p : E × E, H (ContinuousLinearMap.rotation θ p) ∂(γ.prod γ) := by simp_rw [hG_eq]
      _ = ∫ q : E × E, H q ∂((γ.prod γ).map (ContinuousLinearMap.rotation θ)) :=
            (integral_map (ContinuousLinearMap.rotation θ).continuous.measurable.aemeasurable
              (by rw [hrot]; exact hH_cont.aestronglyMeasurable)).symm
      _ = ∫ q : E × E, H q ∂(γ.prod γ) := by rw [hrot]
      _ = ∫ x : E, ∫ y : E, |⟪gradient f x, y⟫| ∂γ ∂γ := integral_prod H hH_int
      _ = ∫ x : E, Real.sqrt (2 / Real.pi) * ‖gradient f x‖ ∂γ :=
            integral_congr_ae (ae_of_all _ fun x ↦ integral_abs_inner_stdGaussian _)
      _ = Real.sqrt (2 / Real.pi) * ∫ x : E, ‖gradient f x‖ ∂γ := integral_const_mul _ _
  -- Combine FTC, monotonicity, Fubini, and the angle integral.
  calc ∫ x : E, ∫ y : E, |f y - f x| ∂γ ∂γ
      = ∫ p : E × E, |f p.2 - f p.1| ∂(γ.prod γ) := (integral_prod _ hf_sub_int).symm
    _ ≤ ∫ p : E × E, (∫ θ : ℝ, G θ p ∂μI) ∂(γ.prod γ) :=
        integral_mono hf_sub_int hG_int_prod.integral_prod_right hpt
    _ = ∫ θ : ℝ, (∫ p : E × E, G θ p ∂(γ.prod γ)) ∂μI :=
        (integral_integral_swap hG_int_prod).symm
    _ = ∫ _θ : ℝ, (Real.sqrt (2 / Real.pi) * ∫ x : E, ‖gradient f x‖ ∂γ) ∂μI :=
        integral_congr_ae (ae_of_all _ fun θ ↦ hrot_eval θ)
    _ = (Real.pi / 2) * (Real.sqrt (2 / Real.pi) * ∫ x : E, ‖gradient f x‖ ∂γ) := by
        rw [integral_const, smul_eq_mul]
        simp [μI, Measure.real, Real.volume_Ioc, Real.pi_div_two_pos.le]
    _ = Real.sqrt (Real.pi / 2) * ∫ x : E, ‖gradient f x‖ ∂γ := by
        rw [← mul_assoc]
        congr 1
        have hpi : 0 < Real.pi := Real.pi_pos
        rw [Real.sqrt_div (by positivity : (0 : ℝ) ≤ 2),
          Real.sqrt_div (by positivity : (0 : ℝ) ≤ Real.pi)]
        have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
        have hsqpi : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi :=
          Real.mul_self_sqrt hpi.le
        have hne2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
        have hnepi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr hpi).ne'
        field_simp
        nlinarith [hsq2, hsqpi]

end MaureyPisier

/-! ### 2. Gaussian Dilation Derivative Identity -/

section DilationDerivative

private lemma stdGaussian_absolutelyContinuous_volume :
    stdGaussian E ≪ (volume : Measure E) := by
  rw [TauCeti.Probability.stdGaussian_eq_withDensity_norm E]
  exact withDensity_absolutelyContinuous _ _

private lemma volume_absolutelyContinuous_stdGaussian :
    (volume : Measure E) ≪ stdGaussian E := by
  rw [TauCeti.Probability.stdGaussian_eq_withDensity_norm E]
  refine withDensity_absolutelyContinuous' ?_ (ae_of_all _ fun x ↦ ?_)
  · fun_prop
  · exact (ENNReal.ofReal_pos.mpr (by positivity)).ne'

private lemma stdGaussian_eq_logConcaveMeasure :
    stdGaussian E = MeasureTheory.logConcaveMeasure (fun x : E ↦ ‖x‖ ^ 2 / 2) := by
  set V : E → ℝ := fun x ↦ ‖x‖ ^ 2 / 2
  have hV : StrongConvexOn Set.univ 1 V := by
    rw [strongConvexOn_univ_iff_convexOn_sub_norm_sq]
    have hzero : (fun x : E ↦ V x - (1 / 2) * ‖x‖ ^ 2) = fun _ ↦ 0 := by
      ext x; simp [V]; ring
    rw [hzero]
    exact convexOn_const 0 convex_univ
  set c : ℝ := (2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2)
  have hc_pos : 0 < c := by positivity
  have hint_exp : Integrable (fun x : E ↦ Real.exp (-V x)) volume :=
    hV.integrable_exp_neg one_pos
  have hZ_eq : c * MeasureTheory.logConcavePartition V = 1 := by
    have huniv : (stdGaussian E) Set.univ = 1 := measure_univ
    rw [TauCeti.Probability.stdGaussian_eq_withDensity_norm E,
      withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at huniv
    have heq : (fun x : E ↦ ENNReal.ofReal (c * Real.exp (-‖x‖ ^ 2 / 2))) =
        fun x ↦ ENNReal.ofReal (c * Real.exp (-V x)) := by
      ext x; simp only [V, neg_div]
    rw [show (fun x : E ↦ ENNReal.ofReal ((2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
        Real.exp (-‖x‖ ^ 2 / 2))) = fun x ↦ ENNReal.ofReal (c * Real.exp (-‖x‖ ^ 2 / 2)) from rfl,
      heq, ← ofReal_integral_eq_lintegral_ofReal (hint_exp.const_mul c)
      (ae_of_all _ fun _ ↦ by positivity)] at huniv
    rw [integral_const_mul, ← MeasureTheory.logConcavePartition_def] at huniv
    exact ENNReal.ofReal_eq_one.mp huniv
  have hc_inv : c = (MeasureTheory.logConcavePartition V)⁻¹ := by
    have hZ_pos : 0 < MeasureTheory.logConcavePartition V := hV.logConcavePartition_pos one_pos
    field_simp [hZ_pos.ne'] at hZ_eq ⊢
    linarith
  rw [TauCeti.Probability.stdGaussian_eq_withDensity_norm E, MeasureTheory.logConcaveMeasure_def]
  congr 1 with x
  simp only [MeasureTheory.logConcaveDensity_apply, V, ← hc_inv, c, neg_div]

private lemma integrable_exp_three_eighths_norm_sq_stdGaussian :
    Integrable (fun x : E ↦ Real.exp ((3 / 8 : ℝ) * ‖x‖ ^ 2)) (stdGaussian E) := by
  set c : ℝ := (2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2)
  have hc_pos : 0 < c := by positivity
  set V : E → ℝ := fun x ↦ (1 / 8 : ℝ) * ‖x‖ ^ 2
  have hV : StrongConvexOn Set.univ (1 / 4 : ℝ) V := by
    rw [strongConvexOn_univ_iff_convexOn_sub_norm_sq]
    have hzero : (fun x : E ↦ V x - ((1 / 4 : ℝ) / 2) * ‖x‖ ^ 2) = fun _ ↦ 0 := by
      ext x; simp [V]; ring
    rw [hzero]
    exact convexOn_const 0 convex_univ
  have hint_vol : Integrable (fun x : E ↦ c * Real.exp (-V x)) volume :=
    (hV.integrable_exp_neg (by norm_num)).const_mul c
  let g_nn : E → ℝ≥0 := fun x ↦ ⟨c * Real.exp (-‖x‖ ^ 2 / 2), by positivity⟩
  have hdens : stdGaussian E = volume.withDensity (fun x ↦ (g_nn x : ℝ≥0∞)) := by
    rw [TauCeti.Probability.stdGaussian_eq_withDensity_norm E]
    congr 1 with x
    exact ENNReal.ofReal_eq_coe_nnreal (by positivity)
  rw [hdens,
    integrable_withDensity_iff_integrable_smul₀ (by fun_prop : Measurable g_nn).aemeasurable]
  refine hint_vol.congr (ae_of_all _ fun x ↦ ?_)
  change c * Real.exp (-V x) = (c * Real.exp (-‖x‖ ^ 2 / 2)) * Real.exp ((3 / 8 : ℝ) * ‖x‖ ^ 2)
  rw [mul_assoc, ← Real.exp_add]
  congr 2
  dsimp only [V]
  ring

private lemma stdGaussian_real_exp_smul_eq_integral {K : Set E} (hK : MeasurableSet K) (t : ℝ) :
    (stdGaussian E).real (Real.exp t • K) =
      ∫ x in K, Real.exp ((Module.finrank ℝ E : ℝ) * t +
        (1 - Real.exp (2 * t)) / 2 * ‖x‖ ^ 2) ∂(stdGaussian E) := by
  set d : ℕ := Module.finrank ℝ E
  set c : ℝ := (2 * Real.pi) ^ (-(d : ℝ) / 2)
  set φ : E → ℝ := fun x ↦ c * Real.exp (-‖x‖ ^ 2 / 2)
  have hr : 0 < Real.exp t := Real.exp_pos t
  have hK_smul : MeasurableSet (Real.exp t • K) := by
    have heq : Real.exp t • K = (fun x : E ↦ (Real.exp t)⁻¹ • x) ⁻¹' K := by
      ext y
      simp only [Set.mem_smul_set, Set.mem_preimage]
      refine ⟨fun ⟨x, hx, hxy⟩ ↦ ?_, fun hy ↦ ⟨(Real.exp t)⁻¹ • y, hy, by
        rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]⟩⟩
      rwa [← hxy, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
    rw [heq]
    exact hK.preimage (measurable_const.smul measurable_id)
  have hφ_int : Integrable φ volume := by
    have huniv : (stdGaussian E) Set.univ = 1 := measure_univ
    rw [TauCeti.Probability.stdGaussian_eq_withDensity_norm E,
      withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at huniv
    refine ⟨(by fun_prop : Continuous φ).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have heq : (fun x : E ↦ ‖φ x‖ₑ) = fun x ↦ ENNReal.ofReal (φ x) := by
      ext x; exact Real.eNorm_eq_ofReal (by positivity)
    rw [heq, huniv]
    exact ENNReal.one_lt_top
  have hmeas_real : (stdGaussian E).real (Real.exp t • K) = ∫ y in Real.exp t • K, φ y ∂volume := by
    rw [Measure.real, TauCeti.Probability.stdGaussian_eq_withDensity_norm E,
      withDensity_apply _ hK_smul,
      ← ofReal_integral_eq_lintegral_ofReal hφ_int.restrict
        (ae_of_all _ fun _ ↦ by positivity),
      ENNReal.toReal_ofReal (setIntegral_nonneg hK_smul fun _ _ ↦ by positivity)]
  rw [hmeas_real]
  have hchg := Measure.setIntegral_comp_smul_of_pos (μ := (volume : Measure E)) φ K hr
  have hvol_eq : ∫ y in Real.exp t • K, φ y ∂volume =
      ∫ x in K, (Real.exp t ^ d) * φ (Real.exp t • x) ∂volume := by
    symm
    rw [integral_const_mul (μ := volume.restrict K) (Real.exp t ^ d), hchg, smul_eq_mul,
      ← mul_assoc, mul_inv_cancel₀ (pow_pos hr d).ne', one_mul]
  rw [hvol_eq, TauCeti.Probability.stdGaussian_eq_withDensity_norm E,
    setIntegral_withDensity_eq_setIntegral_toReal_smul (by fun_prop)
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top) _ hK]
  refine setIntegral_congr_fun hK fun x _ ↦ ?_
  rw [ENNReal.toReal_ofReal (by positivity : 0 ≤ φ x), smul_eq_mul]
  simp only [φ, norm_smul, Real.norm_of_nonneg hr.le, mul_pow]
  have hpow : Real.exp t ^ d = Real.exp ((d : ℝ) * t) := by rw [← Real.exp_nat_mul]
  have hsq : Real.exp t ^ 2 = Real.exp (2 * t) := by rw [← Real.exp_nat_mul]; norm_cast
  rw [hpow, hsq]
  calc Real.exp ((d : ℝ) * t) * (c * Real.exp (-(Real.exp (2 * t) * ‖x‖ ^ 2) / 2))
      = c * (Real.exp ((d : ℝ) * t) * Real.exp (-(Real.exp (2 * t) * ‖x‖ ^ 2) / 2)) := by ring
    _ = c * (Real.exp (-‖x‖ ^ 2 / 2) *
          Real.exp ((d : ℝ) * t + (1 - Real.exp (2 * t)) / 2 * ‖x‖ ^ 2)) := by
        rw [← Real.exp_add, ← Real.exp_add]
        congr 2
        ring
    _ = c * Real.exp (-‖x‖ ^ 2 / 2) *
          Real.exp ((d : ℝ) * t + (1 - Real.exp (2 * t)) / 2 * ‖x‖ ^ 2) := by ring

/-- **Gaussian exponential dilation derivative identity**: for any `stdGaussian E`-null-measurable
set `K ⊆ E`, the function `t ↦ (stdGaussian E).real (Real.exp t • K)` is differentiable at `0`
with derivative `∫ x in K, ((Module.finrank ℝ E : ℝ) - ‖x‖ ^ 2) ∂(stdGaussian E)`. -/
theorem hasDerivAt_stdGaussian_real_exp_smul
    {K : Set E} (hK : NullMeasurableSet K (stdGaussian E)) :
    HasDerivAt (fun t : ℝ ↦ (stdGaussian E).real (Real.exp t • K))
      (∫ x in K, ((Module.finrank ℝ E : ℝ) - ‖x‖ ^ 2) ∂(stdGaussian E)) 0 := by
  -- Reduce to a Borel measurable set `K₀` agreeing with `K` almost everywhere.
  have hK_vol : NullMeasurableSet K (volume : Measure E) :=
    hK.mono_ac (volume_absolutelyContinuous_stdGaussian (E := E))
  obtain ⟨K₀, _, hK₀_meas, hK₀_ae⟩ := hK_vol.exists_measurable_subset_ae_eq
  rw [MeasureTheory.ae_eq_set] at hK₀_ae
  have hK_ae_γ : (K₀ : Set E) =ᵐ[stdGaussian E] K :=
    MeasureTheory.ae_eq_set.mpr
      ⟨stdGaussian_absolutelyContinuous_volume hK₀_ae.1,
        stdGaussian_absolutelyContinuous_volume hK₀_ae.2⟩
  have hsmul_eq : ∀ t : ℝ, (stdGaussian E).real (Real.exp t • K) =
      (stdGaussian E).real (Real.exp t • K₀) := by
    intro t
    have hbi : ∀ (S : Set E) (y : E), y ∈ Real.exp t • S ↔ (Real.exp t)⁻¹ • y ∈ S := fun S y ↦ by
      simp only [Set.mem_smul_set]
      refine ⟨fun ⟨x, hx, hxy⟩ ↦ ?_, fun hy ↦ ⟨(Real.exp t)⁻¹ • y, hy, by
        rw [smul_smul, mul_inv_cancel₀ (Real.exp_pos t).ne', one_smul]⟩⟩
      rwa [← hxy, smul_smul, inv_mul_cancel₀ (Real.exp_pos t).ne', one_smul]
    have hvol_sdiff : ∀ A B : Set E, (volume : Measure E) (A \ B) = 0 →
        (volume : Measure E) (Real.exp t • A \ Real.exp t • B) = 0 := fun A B h0 ↦ by
      have heq : Real.exp t • A \ Real.exp t • B = Real.exp t • (A \ B) := by
        ext y; simp only [Set.mem_sdiff, hbi]
      rw [heq, Measure.addHaar_smul_of_nonneg _ (Real.exp_pos t).le, h0, mul_zero]
    have hae_γ : (Real.exp t • K₀ : Set E) =ᵐ[stdGaussian E] (Real.exp t • K) :=
      MeasureTheory.ae_eq_set.mpr
        ⟨stdGaussian_absolutelyContinuous_volume (hvol_sdiff K₀ K hK₀_ae.1),
          stdGaussian_absolutelyContinuous_volume (hvol_sdiff K K₀ hK₀_ae.2)⟩
    exact (measureReal_congr hae_γ).symm
  have hint_eq : ∫ x in K, ((Module.finrank ℝ E : ℝ) - ‖x‖ ^ 2) ∂(stdGaussian E) =
      ∫ x in K₀, ((Module.finrank ℝ E : ℝ) - ‖x‖ ^ 2) ∂(stdGaussian E) :=
    (setIntegral_congr_set hK_ae_γ).symm
  rw [hint_eq]
  have hfun_eq : (fun t : ℝ ↦ (stdGaussian E).real (Real.exp t • K)) =
      fun t : ℝ ↦ ∫ x in K₀, Real.exp ((Module.finrank ℝ E : ℝ) * t +
        (1 - Real.exp (2 * t)) / 2 * ‖x‖ ^ 2) ∂(stdGaussian E) := by
    ext t
    rw [hsmul_eq t, stdGaussian_real_exp_smul_eq_integral hK₀_meas t]
  rw [hfun_eq]
  -- Differentiate under the integral sign on `(-1/4, 1/4)`.
  set d : ℕ := Module.finrank ℝ E
  let F : ℝ → E → ℝ := fun t x ↦
    Real.exp ((d : ℝ) * t + (1 - Real.exp (2 * t)) / 2 * ‖x‖ ^ 2)
  let F' : ℝ → E → ℝ := fun t x ↦
    ((d : ℝ) - Real.exp (2 * t) * ‖x‖ ^ 2) * F t x
  let bound : E → ℝ := fun x ↦
    Real.exp ((d : ℝ) / 4) * ((d : ℝ) + 16) * Real.exp ((3 / 8 : ℝ) * ‖x‖ ^ 2)
  have hF'_at0 : F' 0 = fun x : E ↦ (d : ℝ) - ‖x‖ ^ 2 := by
    ext x; simp [F', F]
  have hres := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := (stdGaussian E).restrict K₀) (F := F) (F' := F') (bound := bound)
    (s := Set.Ioo (-1 / 4 : ℝ) (1 / 4 : ℝ)) (x₀ := 0)
    (Ioo_mem_nhds (by norm_num) (by norm_num))
    (Filter.Eventually.of_forall fun t ↦ (by fun_prop : Continuous (F t)).aestronglyMeasurable)
    (by
      have hF0 : F 0 = fun _ ↦ (1 : ℝ) := by ext x; simp [F]
      rw [hF0]
      exact integrable_const 1)
    (by fun_prop : Continuous (F' 0)).aestronglyMeasurable
    (ae_of_all _ fun x t ht ↦ by
      have hexp_lo : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2 : ℝ) := by
        linarith [Real.add_one_le_exp (-1 / 2 : ℝ)]
      have hexp_2t_lo : (1 / 2 : ℝ) ≤ Real.exp (2 * t) :=
        hexp_lo.trans (Real.exp_le_exp.mpr (by linarith [ht.1]))
      have hexp_2t_hi : Real.exp (2 * t) ≤ 2 := by
        have h1 : Real.exp (2 * t) ≤ Real.exp (1 / 2 : ℝ) :=
          Real.exp_le_exp.mpr (by linarith [ht.2])
        have h2 : Real.exp (1 / 2 : ℝ) = (Real.exp (-1 / 2 : ℝ))⁻¹ := by
          rw [← Real.exp_neg]; congr 1; norm_num
        rw [h2] at h1
        have h3 : (Real.exp (-1 / 2 : ℝ))⁻¹ ≤ (1 / 2 : ℝ)⁻¹ :=
          inv_anti₀ (by norm_num) hexp_lo
        linarith
      have hF_le : F t x ≤ Real.exp ((d : ℝ) / 4) * Real.exp ((1 / 4 : ℝ) * ‖x‖ ^ 2) := by
        simp only [F, Real.exp_add]
        refine mul_le_mul (Real.exp_le_exp.mpr ?_) (Real.exp_le_exp.mpr ?_)
          (Real.exp_pos _).le (Real.exp_pos _).le
        · nlinarith [Nat.cast_nonneg (α := ℝ) d, ht.2]
        · nlinarith [sq_nonneg ‖x‖]
      have hcoef : |(d : ℝ) - Real.exp (2 * t) * ‖x‖ ^ 2| ≤ (d : ℝ) + 2 * ‖x‖ ^ 2 := by
        calc |(d : ℝ) - Real.exp (2 * t) * ‖x‖ ^ 2|
            ≤ |(d : ℝ)| + |Real.exp (2 * t) * ‖x‖ ^ 2| := abs_sub _ _
          _ = (d : ℝ) + Real.exp (2 * t) * ‖x‖ ^ 2 := by
              rw [abs_of_nonneg (Nat.cast_nonneg d),
                abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (sq_nonneg _))]
          _ ≤ (d : ℝ) + 2 * ‖x‖ ^ 2 := by nlinarith [sq_nonneg ‖x‖]
      have hpoly : (d : ℝ) + 2 * ‖x‖ ^ 2 ≤ ((d : ℝ) + 16) * Real.exp ((1 / 8 : ℝ) * ‖x‖ ^ 2) := by
        have h1 : 1 + (1 / 8 : ℝ) * ‖x‖ ^ 2 ≤ Real.exp ((1 / 8 : ℝ) * ‖x‖ ^ 2) := by
          linarith [Real.add_one_le_exp ((1 / 8 : ℝ) * ‖x‖ ^ 2)]
        have hge1 : 1 ≤ Real.exp ((1 / 8 : ℝ) * ‖x‖ ^ 2) := by
          nlinarith [sq_nonneg ‖x‖]
        nlinarith [Nat.cast_nonneg (α := ℝ) d, sq_nonneg ‖x‖]
      rw [Real.norm_eq_abs]
      simp only [F', abs_mul]
      rw [abs_of_pos (Real.exp_pos _)]
      calc |(d : ℝ) - Real.exp (2 * t) * ‖x‖ ^ 2| * F t x
          ≤ (((d : ℝ) + 16) * Real.exp ((1 / 8 : ℝ) * ‖x‖ ^ 2)) *
              (Real.exp ((d : ℝ) / 4) * Real.exp ((1 / 4 : ℝ) * ‖x‖ ^ 2)) :=
            mul_le_mul (hcoef.trans hpoly) hF_le (Real.exp_pos _).le (by positivity)
        _ = Real.exp ((d : ℝ) / 4) * ((d : ℝ) + 16) *
              (Real.exp ((1 / 8 : ℝ) * ‖x‖ ^ 2) * Real.exp ((1 / 4 : ℝ) * ‖x‖ ^ 2)) := by ring
        _ = bound x := by
            simp only [bound, ← Real.exp_add]
            congr 2; ring)
    ((integrable_exp_three_eighths_norm_sq_stdGaussian (E := E)).const_mul _).restrict
    (ae_of_all _ fun x t _ ↦ by
      have h1 : HasDerivAt (fun u : ℝ ↦ (d : ℝ) * u) (d : ℝ) t := by
        simpa using (hasDerivAt_id t).const_mul (d : ℝ)
      have h2 : HasDerivAt (fun u : ℝ ↦ Real.exp (2 * u)) (2 * Real.exp (2 * t)) t := by
        have h2a : HasDerivAt (fun u : ℝ ↦ 2 * u) 2 t := by
          simpa using (hasDerivAt_id t).const_mul (2 : ℝ)
        simpa [mul_comm] using h2a.exp
      have h3 : HasDerivAt (fun u : ℝ ↦ (1 - Real.exp (2 * u)) / 2 * ‖x‖ ^ 2)
          (-(Real.exp (2 * t) * ‖x‖ ^ 2)) t := by
        have h3a := (((hasDerivAt_const t (1 : ℝ)).sub h2).div_const 2).mul_const (‖x‖ ^ 2)
        convert h3a using 1
        ring
      have hexp := (h1.add h3).exp
      refine hexp.congr_deriv ?_
      simp only [F', F, Pi.add_apply]
      ring)
  simpa only [hF'_at0] using hres.2

/-- **Gaussian linear dilation derivative identity**: for any `stdGaussian E`-null-measurable
set `K ⊆ E`, the function `t ↦ (stdGaussian E).real ((1 + t) • K)` is differentiable at `0`
with derivative `∫ x in K, ((Module.finrank ℝ E : ℝ) - ‖x‖ ^ 2) ∂(stdGaussian E)`. -/
theorem hasDerivAt_stdGaussian_real_one_add_smul
    {K : Set E} (hK : NullMeasurableSet K (stdGaussian E)) :
    HasDerivAt (fun t : ℝ ↦ (stdGaussian E).real ((1 + t) • K))
      (∫ x in K, ((Module.finrank ℝ E : ℝ) - ‖x‖ ^ 2) ∂(stdGaussian E)) 0 := by
  have hexp := hasDerivAt_stdGaussian_real_exp_smul hK
  have hlog : HasDerivAt (fun t : ℝ ↦ Real.log (1 + t)) 1 0 := by
    have h1 : HasDerivAt (fun t : ℝ ↦ 1 + t) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add (1 : ℝ)
    simpa using h1.log (by norm_num : (1 : ℝ) + 0 ≠ 0)
  have hcomp : HasDerivAt (fun t : ℝ ↦ (stdGaussian E).real (Real.exp (Real.log (1 + t)) • K))
      (∫ x in K, ((Module.finrank ℝ E : ℝ) - ‖x‖ ^ 2) ∂(stdGaussian E)) 0 := by
    have h0 : Real.log (1 + (0 : ℝ)) = 0 := by simp
    have hexp0 : HasDerivAt (fun t : ℝ ↦ (stdGaussian E).real (Real.exp t • K))
        (∫ x in K, ((Module.finrank ℝ E : ℝ) - ‖x‖ ^ 2) ∂(stdGaussian E))
        (Real.log (1 + 0)) := by
      rwa [h0]
    simpa only [Function.comp_def, one_smul] using hexp0.scomp (0 : ℝ) hlog
  refine hcomp.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds (by norm_num : (-1 : ℝ) < 0)] with t ht
  have hpos : 0 < 1 + t := by linarith [Set.mem_Ioi.mp ht]
  rw [Real.exp_log hpos]

end DilationDerivative

/-! ### 3. Convex Projection, Smooth Distance Cutoff, and Inradius Cheeger Bound -/

section InradiusCheeger

private lemma convex_ae_eq_closure {K : Set E} (hK : Convex ℝ K) :
    (K : Set E) =ᵐ[stdGaussian E] closure K := by
  have hfront : (stdGaussian E) (frontier K) = 0 :=
    (stdGaussian_absolutelyContinuous_volume (E := E)) (hK.addHaar_frontier volume)
  rw [MeasureTheory.ae_eq_set]
  refine ⟨?_, ?_⟩
  · rw [Set.sdiff_eq_empty.mpr subset_closure, measure_empty]
  · refine measure_mono_null (fun x hx ↦ ?_) hfront
    exact ⟨hx.1, fun hint ↦ hx.2 (interior_subset hint)⟩

omit [MeasurableSpace E] [BorelSpace E] in
private lemma exists_unique_convex_proj {C : Set E} (hC_ne : C.Nonempty) (hC_closed : IsClosed C)
    (hC_conv : Convex ℝ C) (x : E) :
    ∃ p ∈ C, ‖x - p‖ = Metric.infDist x C ∧ ∀ w ∈ C, ⟪x - p, w - p⟫ ≤ 0 := by
  obtain ⟨p, hpC, hp_eq⟩ :=
    exists_norm_eq_iInf_of_complete_convex hC_ne hC_closed.isComplete hC_conv x
  have hinf : Metric.infDist x C = ⨅ w : C, ‖x - w‖ := by
    rw [Metric.infDist_eq_iInf]
    simp_rw [dist_eq_norm]
  have hchar := (norm_eq_iInf_iff_real_inner_le_zero hC_conv hpC).mp hp_eq
  exact ⟨p, hpC, hp_eq.trans hinf.symm, hchar⟩

omit [MeasurableSpace E] [BorelSpace E] in
private lemma hasGradientAt_half_infDist_sq {C : Set E} (hC_ne : C.Nonempty)
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) :
    ∃ P : E → E,
      (∀ x, P x ∈ C ∧ ‖x - P x‖ = Metric.infDist x C) ∧
      Continuous P ∧
      ∀ x, HasGradientAt (fun y : E ↦ (1 / 2 : ℝ) * (Metric.infDist y C) ^ 2) (x - P x) x := by
  choose P hPC hPdist hPinner using exists_unique_convex_proj hC_ne hC_closed hC_conv
  have hPlip : LipschitzWith 1 P := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    simp only [NNReal.coe_one, one_mul, dist_eq_norm]
    have h1 : ⟪x - P x, P y - P x⟫ ≤ 0 := hPinner x (P y) (hPC y)
    have h2 : ⟪y - P y, P x - P y⟫ ≤ 0 := hPinner y (P x) (hPC x)
    have hsq : ‖P x - P y‖ ^ 2 ≤ ⟪x - y, P x - P y⟫ := by
      have hid : ⟪x - y, P x - P y⟫ - ‖P x - P y‖ ^ 2 =
          -(⟪x - P x, P y - P x⟫ + ⟪y - P y, P x - P y⟫) := by
        rw [← real_inner_self_eq_norm_sq]
        have hsub : (x - y) - (P x - P y) = (x - P x) - (y - P y) := by abel
        calc ⟪x - y, P x - P y⟫ - ⟪P x - P y, P x - P y⟫
            = ⟪(x - y) - (P x - P y), P x - P y⟫ := (inner_sub_left _ _ _).symm
          _ = ⟪(x - P x) - (y - P y), P x - P y⟫ := by rw [hsub]
          _ = ⟪x - P x, P x - P y⟫ - ⟪y - P y, P x - P y⟫ := inner_sub_left _ _ _
          _ = -(⟪x - P x, P y - P x⟫ + ⟪y - P y, P x - P y⟫) := by
              rw [show P x - P y = -(P y - P x) by abel, inner_neg_right]; ring
      linarith
    have hcs : ‖P x - P y‖ ^ 2 ≤ ‖x - y‖ * ‖P x - P y‖ :=
      hsq.trans ((le_abs_self _).trans (abs_real_inner_le_norm _ _))
    by_cases h0 : ‖P x - P y‖ = 0
    · rw [h0]; exact norm_nonneg _
    · exact le_of_mul_le_mul_right (by simpa [sq] using hcs)
        (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0))
  refine ⟨P, fun x ↦ ⟨hPC x, hPdist x⟩, hPlip.continuous, fun x ↦ ?_⟩
  rw [hasGradientAt_iff_tendsto]
  have hbound : ∀ x' : E,
      ‖x' - x‖⁻¹ *
        ‖(1 / 2 : ℝ) * (Metric.infDist x' C) ^ 2 - (1 / 2 : ℝ) * (Metric.infDist x C) ^ 2 -
          ⟪x - P x, x' - x⟫‖ ≤ (1 / 2 : ℝ) * ‖x' - x‖ := by
    intro x'
    have hup : (1 / 2 : ℝ) * (Metric.infDist x' C) ^ 2 - (1 / 2 : ℝ) * (Metric.infDist x C) ^ 2 -
        ⟪x - P x, x' - x⟫ ≤ (1 / 2 : ℝ) * ‖x' - x‖ ^ 2 := by
      have hd : Metric.infDist x' C ≤ ‖x' - P x‖ := by
        simpa [dist_eq_norm] using Metric.infDist_le_dist_of_mem (hPC x)
      have hsq_le : (Metric.infDist x' C) ^ 2 ≤ ‖x' - P x‖ ^ 2 :=
        sq_le_sq₀ Metric.infDist_nonneg (norm_nonneg _) |>.mpr hd
      have hexp : ‖x' - P x‖ ^ 2 = ‖x - P x‖ ^ 2 + 2 * ⟪x - P x, x' - x⟫ + ‖x' - x‖ ^ 2 := by
        rw [show x' - P x = (x - P x) + (x' - x) by abel, norm_add_sq_real]
      rw [← hPdist x]
      linarith
    have hlo : 0 ≤ (1 / 2 : ℝ) * (Metric.infDist x' C) ^ 2 -
        (1 / 2 : ℝ) * (Metric.infDist x C) ^ 2 - ⟪x - P x, x' - x⟫ := by
      rw [← hPdist x, ← hPdist x']
      have hnn : 0 ≤ ‖(x' - P x') - (x - P x)‖ ^ 2 := sq_nonneg _
      have hexp : ‖(x' - P x') - (x - P x)‖ ^ 2 =
          ‖x' - P x'‖ ^ 2 - 2 * ⟪x' - P x', x - P x⟫ + ‖x - P x‖ ^ 2 := norm_sub_sq_real _ _
      have hdiff : (x' - P x') - (x - P x) = (x' - x) - (P x' - P x) := by abel
      have hinner : ⟪x - P x, (x' - P x') - (x - P x)⟫ =
          ⟪x - P x, x' - x⟫ - ⟪x - P x, P x' - P x⟫ := by
        rw [hdiff, inner_sub_right]
      have hinner2 : ⟪x - P x, (x' - P x') - (x - P x)⟫ =
          ⟪x' - P x', x - P x⟫ - ‖x - P x‖ ^ 2 := by
        rw [inner_sub_right, real_inner_comm (x - P x) (x' - P x'), real_inner_self_eq_norm_sq]
      have hproj : ⟪x - P x, P x' - P x⟫ ≤ 0 := hPinner x (P x') (hPC x')
      linarith
    rw [Real.norm_eq_abs, abs_of_nonneg hlo]
    by_cases h0 : ‖x' - x‖ = 0
    · simp [h0]
    · have hpos : 0 < ‖x' - x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
      calc ‖x' - x‖⁻¹ * _ ≤ ‖x' - x‖⁻¹ * ((1 / 2 : ℝ) * ‖x' - x‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hup (inv_nonneg.mpr hpos.le)
        _ = (1 / 2 : ℝ) * ‖x' - x‖ := by field_simp [hpos.ne']
  have htend_rhs : Tendsto (fun x' : E ↦ (1 / 2 : ℝ) * ‖x' - x‖) (𝓝 x) (𝓝 0) := by
    have hc : Continuous (fun x' : E ↦ (1 / 2 : ℝ) * ‖x' - x‖) := by fun_prop
    simpa using (hc.continuousAt (x := x)).tendsto
  exact squeeze_zero (fun x' ↦ mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (norm_nonneg _))
    hbound htend_rhs

omit [MeasurableSpace E] [BorelSpace E] in
private lemma infDist_lt_subset_one_add_smul {C : Set E} (hC_closed : IsClosed C)
    (hC_conv : Convex ℝ C) {r t : ℝ} (hr : 0 < r) (ht : 0 < t)
    (hball : Metric.closedBall (0 : E) r ⊆ C) :
    {x : E | Metric.infDist x C < r * t} ⊆ (1 + t) • C := by
  have hC_ne : C.Nonempty := ⟨0, hball (Metric.mem_closedBall_self hr.le)⟩
  intro x hx
  obtain ⟨p, hpC, hp_dist, _⟩ := exists_unique_convex_proj hC_ne hC_closed hC_conv x
  have h1t : 0 < 1 + t := by linarith
  have hmem_ball : t⁻¹ • (x - p) ∈ Metric.closedBall (0 : E) r := by
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr ht.le), hp_dist]
    have hx' : Metric.infDist x C < r * t := hx
    calc t⁻¹ * Metric.infDist x C ≤ t⁻¹ * (r * t) :=
          mul_le_mul_of_nonneg_left hx'.le (inv_nonneg.mpr ht.le)
      _ = r := by field_simp [ht.ne']
  have hconv_mem : (1 / (1 + t)) • p + (t / (1 + t)) • (t⁻¹ • (x - p)) ∈ C :=
    hC_conv hpC (hball hmem_ball) (by positivity) (by positivity) (by field_simp [h1t.ne'])
  refine ⟨(1 / (1 + t)) • p + (t / (1 + t)) • (t⁻¹ • (x - p)), hconv_mem, ?_⟩
  dsimp only
  rw [smul_add, smul_smul, smul_smul, smul_smul]
  have h1 : (1 + t) * (1 / (1 + t)) = 1 := by field_simp [h1t.ne']
  have h2 : (1 + t) * (t / (1 + t)) * t⁻¹ = 1 := by field_simp [h1t.ne', ht.ne']
  rw [h1, h2, one_smul, one_smul, add_sub_cancel]

/-- **Gaussian Cheeger / dilation lower bound for convex sets with positive inradius**: if
`K ⊆ E` is convex and contains `Metric.closedBall 0 r` (`0 < r`), then
`r * √(2 / π) * (stdGaussian E).real K * (1 - (stdGaussian E).real K) ≤
  ∫ x in K, ((Module.finrank ℝ E : ℝ) - ‖x‖ ^ 2) ∂(stdGaussian E)`. -/
theorem integral_finrank_sub_norm_sq_ge_of_closedBall_subset
    {K : Set E} (hK : Convex ℝ K) {r : ℝ} (hr : 0 < r)
    (hball : Metric.closedBall (0 : E) r ⊆ K) :
    r * Real.sqrt (2 / Real.pi) * (stdGaussian E).real K * (1 - (stdGaussian E).real K) ≤
      ∫ x in K, ((Module.finrank ℝ E : ℝ) - ‖x‖ ^ 2) ∂(stdGaussian E) := by
  set γ : Measure E := stdGaussian E
  set C : Set E := closure K
  have hC_closed : IsClosed C := isClosed_closure
  have hC_conv : Convex ℝ C := hK.closure
  have hC_ball : Metric.closedBall (0 : E) r ⊆ C := hball.trans subset_closure
  have hC_ne : C.Nonempty := ⟨0, hC_ball (Metric.mem_closedBall_self hr.le)⟩
  have hKC_ae : (K : Set E) =ᵐ[γ] C := convex_ae_eq_closure hK
  rw [measureReal_congr hKC_ae, setIntegral_congr_set hKC_ae]
  obtain ⟨P, hP, hP_cont, hgrad_g⟩ := hasGradientAt_half_infDist_sq hC_ne hC_closed hC_conv
  let g : E → ℝ := fun x ↦ (1 / 2 : ℝ) * (Metric.infDist x C) ^ 2
  have hg_c1 : ContDiff ℝ 1 g := by
    rw [contDiff_one_iff_fderiv]
    refine ⟨fun x ↦ (hgrad_g x).differentiableAt, ?_⟩
    have hfd : fderiv ℝ g = fun x ↦ InnerProductSpace.toDual ℝ E (x - P x) := by
      ext x v
      rw [(hgrad_g x).hasFDerivAt.fderiv]
    rw [hfd]
    exact (InnerProductSpace.toDual ℝ E).continuous.comp (continuous_id.sub hP_cont)
  -- For every `t > 0`, apply Maurey--Pisier to the `C¹` cutoff of `d_C` at scale `δ = r * t`.
  have hstep : ∀ t : ℝ, 0 < t →
      r * Real.sqrt (2 / Real.pi) * γ.real C * (1 - γ.real ((1 + t) • C)) ≤
        t⁻¹ * (γ.real ((1 + t) • C) - γ.real C) := by
    intro t ht
    set δ : ℝ := r * t
    have hδ : 0 < δ := mul_pos hr ht
    let ψ : ℝ → ℝ := fun u ↦ (max (1 - u) 0) ^ 2
    let ψ' : ℝ → ℝ := fun u ↦ -2 * max (1 - u) 0
    let h : E → ℝ := fun x ↦ ψ ((2 / δ ^ 2) * g x)
    have hh_c1 : ContDiff ℝ 1 h := contDiff_one_cutoff_sq.comp (contDiff_const.mul hg_c1)
    have hh_vals : ∀ x : E, 0 ≤ h x ∧ h x ≤ 1 := by
      intro x
      have hu0 : 0 ≤ (2 / δ ^ 2) * g x := by dsimp only [g]; positivity
      have hm0 : 0 ≤ max (1 - (2 / δ ^ 2) * g x) 0 := le_max_right _ _
      have hm1 : max (1 - (2 / δ ^ 2) * g x) 0 ≤ 1 := max_le (by linarith) zero_le_one
      exact ⟨sq_nonneg _, by nlinarith⟩
    have hh_bdd : ∃ M, ∀ x : E, |h x| ≤ M :=
      ⟨1, fun x ↦ by rw [abs_of_nonneg (hh_vals x).1]; exact (hh_vals x).2⟩
    have hgrad_h : ∀ x : E,
        gradient h x = (ψ' ((2 / δ ^ 2) * g x) * (2 / δ ^ 2)) • (x - P x) := by
      intro x
      have hψ_deriv : HasDerivAt ψ (ψ' ((2 / δ ^ 2) * g x)) ((2 / δ ^ 2) * g x) :=
        hasDerivAt_cutoff_sq ((2 / δ ^ 2) * g x)
      have hfd_g : HasFDerivAt (fun y : E ↦ (2 / δ ^ 2) * g y)
          ((2 / δ ^ 2) • InnerProductSpace.toDual ℝ E (x - P x)) x :=
        (hgrad_g x).hasFDerivAt.const_mul (2 / δ ^ 2)
      have hfd_h := hψ_deriv.comp_hasFDerivAt x hfd_g
      have hgrad_at : HasGradientAt h
          ((ψ' ((2 / δ ^ 2) * g x) * (2 / δ ^ 2)) • (x - P x)) x := by
        rw [hasGradientAt_iff_hasFDerivAt]
        have hlin : InnerProductSpace.toDual ℝ E
            ((ψ' ((2 / δ ^ 2) * g x) * (2 / δ ^ 2)) • (x - P x)) =
            ψ' ((2 / δ ^ 2) * g x) • (2 / δ ^ 2) • InnerProductSpace.toDual ℝ E (x - P x) := by
          rw [map_smul, mul_smul]
        rw [hlin]
        exact hfd_h
      exact hgrad_at.gradient
    set Cδ : Set E := {x : E | Metric.infDist x C < δ}
    have hCδ_open : IsOpen Cδ := isOpen_lt (Metric.continuous_infDist_pt C) continuous_const
    have hC_sub_Cδ : C ⊆ Cδ := fun x hx ↦ by
      simp only [Cδ, Set.mem_ofPred_eq, Metric.infDist_zero_of_mem hx, hδ]
    have hCδ_sub_dil : Cδ ⊆ (1 + t) • C :=
      infDist_lt_subset_one_add_smul hC_closed hC_conv hr ht hC_ball
    have hgrad_le_ind : ∀ x : E,
        ‖gradient h x‖ ≤ (Cδ \ C).indicator (fun _ ↦ 2 / δ) x := by
      intro x
      rw [hgrad_h x, norm_smul, (hP x).2, Real.norm_eq_abs]
      by_cases hxC : x ∈ C
      · simp [Metric.infDist_zero_of_mem hxC, hxC]
      · by_cases hxδ : x ∈ Cδ
        · rw [Set.indicator_of_mem (s := Cδ \ C) ⟨hxδ, hxC⟩]
          set s : ℝ := Metric.infDist x C / δ
          have hs0 : 0 ≤ s := div_nonneg Metric.infDist_nonneg hδ.le
          have hs1 : s ≤ 1 := (div_le_one hδ).mpr (le_of_lt hxδ)
          have hu_eq : (2 / δ ^ 2) * g x = s ^ 2 := by
            simp only [g, s]; field_simp [hδ.ne']
          have h1s : 0 ≤ 1 - s ^ 2 := by nlinarith
          rw [hu_eq]
          simp only [ψ', max_eq_left h1s, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2),
            abs_of_nonneg h1s, abs_of_pos (by positivity : (0 : ℝ) < 2 / δ ^ 2)]
          have hpoly : 4 * s * (1 - s ^ 2) ≤ 2 := by
            have hq : s * (1 - s) ≤ 1 / 4 := by nlinarith [sq_nonneg (2 * s - 1)]
            nlinarith [mul_nonneg hs0 (sub_nonneg.mpr hs1)]
          have hlhs : 2 * (1 - s ^ 2) * (2 / δ ^ 2) * Metric.infDist x C =
              4 * s * (1 - s ^ 2) / δ := by
            simp only [s]; field_simp [hδ.ne']; ring
          rw [hlhs]
          exact div_le_div_of_nonneg_right hpoly hδ.le
        · have hd_ge : δ ≤ Metric.infDist x C := not_lt.mp hxδ
          have hu_ge : 1 ≤ (2 / δ ^ 2) * g x := by
            have hsq : δ ^ 2 ≤ (Metric.infDist x C) ^ 2 :=
              sq_le_sq₀ hδ.le Metric.infDist_nonneg |>.mpr hd_ge
            simp only [g]
            have : (2 / δ ^ 2) * (1 / 2 * (Metric.infDist x C) ^ 2) =
                (Metric.infDist x C) ^ 2 / δ ^ 2 := by field_simp [hδ.ne']
            rw [this, one_le_div (sq_pos_of_pos hδ)]
            exact hsq
          have hψ'0 : ψ' ((2 / δ ^ 2) * g x) = 0 := by
            simp [ψ', max_eq_right (by linarith : 1 - (2 / δ ^ 2) * g x ≤ 0)]
          simp [hψ'0, Set.indicator_of_notMem (fun hmem : x ∈ Cδ \ C ↦ hxδ hmem.1)]
    have hg_bdd : ∃ L, ∀ x : E, ‖gradient h x‖ ≤ L := by
      refine ⟨2 / δ, fun x ↦ (hgrad_le_ind x).trans ?_⟩
      by_cases hx : x ∈ Cδ \ C
      · simp [Set.indicator_of_mem hx]
      · rw [Set.indicator_of_notMem hx]; positivity
    have hmp := integral_abs_sub_stdGaussian_le hh_c1 hh_bdd hg_bdd
    -- Lower bound the LHS of Maurey--Pisier via `C × Cδᶜ ∪ Cδᶜ × C`.
    have hlhs_ge : 2 * (γ.real C * (1 - γ.real Cδ)) ≤
        ∫ x : E, ∫ y : E, |h y - h x| ∂γ ∂γ := by
      have hh_on_C : ∀ x ∈ C, h x = 1 := fun x hx ↦ by
        simp [h, ψ, g, Metric.infDist_zero_of_mem hx]
      have hh_off_Cδ : ∀ y ∈ Cδᶜ, h y = 0 := fun y hy ↦ by
        have hd_ge : δ ≤ Metric.infDist y C := not_lt.mp hy
        have hu_ge : 1 ≤ (2 / δ ^ 2) * g y := by
          have hsq : δ ^ 2 ≤ (Metric.infDist y C) ^ 2 :=
            sq_le_sq₀ hδ.le Metric.infDist_nonneg |>.mpr hd_ge
          simp only [g]
          have : (2 / δ ^ 2) * (1 / 2 * (Metric.infDist y C) ^ 2) =
              (Metric.infDist y C) ^ 2 / δ ^ 2 := by field_simp [hδ.ne']
          rw [this, one_le_div (sq_pos_of_pos hδ)]
          exact hsq
        simp [h, ψ, max_eq_right (by linarith : 1 - (2 / δ ^ 2) * g y ≤ 0)]
      have hsub_int : Integrable (fun p : E × E ↦ |h p.2 - h p.1|) (γ.prod γ) :=
        Integrable.of_bound
          (continuous_abs.comp ((hh_c1.continuous.comp continuous_snd).sub
            (hh_c1.continuous.comp continuous_fst))).aestronglyMeasurable 2
          (ae_of_all _ fun p ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (abs_nonneg _)]
            have h1 := hh_vals p.1; have h2 := hh_vals p.2
            have : |h p.2 - h p.1| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
            linarith)
      let A : Set (E × E) := (C ×ˢ Cδᶜ) ∪ (Cδᶜ ×ˢ C)
      have hA_disj : Disjoint (C ×ˢ Cδᶜ) (Cδᶜ ×ˢ C) := by
        rw [Set.disjoint_left]
        intro p hp1 hp2
        exact hp2.1 (hC_sub_Cδ hp1.1)
      have hA_meas : MeasurableSet A :=
        (hC_closed.measurableSet.prod hCδ_open.measurableSet.compl).union
          (hCδ_open.measurableSet.compl.prod hC_closed.measurableSet)
      have hind_le : ∀ p : E × E, A.indicator (fun _ ↦ (1 : ℝ)) p ≤ |h p.2 - h p.1| := by
        intro p
        by_cases hp : p ∈ A
        · rw [Set.indicator_of_mem hp]
          rcases hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [hh_on_C p.1 h1, hh_off_Cδ p.2 h2]; norm_num
          · rw [hh_off_Cδ p.1 h1, hh_on_C p.2 h2]; norm_num
        · rw [Set.indicator_of_notMem hp]; exact abs_nonneg _
      have hint_ind : Integrable (A.indicator (fun _ ↦ (1 : ℝ))) (γ.prod γ) :=
        (integrable_const (1 : ℝ)).indicator hA_meas
      have hmono := integral_mono hint_ind hsub_int hind_le
      rw [integral_prod _ hsub_int] at hmono
      rw [integral_indicator_const _ hA_meas, smul_eq_mul, mul_one] at hmono
      have hA_real : (γ.prod γ).real A = 2 * (γ.real C * (1 - γ.real Cδ)) := by
        rw [Measure.real, measure_union hA_disj
          (hCδ_open.measurableSet.compl.prod hC_closed.measurableSet),
          Measure.prod_prod, Measure.prod_prod,
          ENNReal.toReal_add (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))
            (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)),
          ENNReal.toReal_mul, ENNReal.toReal_mul]
        have hcompl : (γ Cδᶜ).toReal = 1 - γ.real Cδ := by
          rw [prob_compl_eq_one_sub hCδ_open.measurableSet,
            ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one]
          rfl
        rw [hcompl]
        change γ.real C * (1 - γ.real Cδ) + (1 - γ.real Cδ) * γ.real C = _
        ring
      rwa [hA_real] at hmono
    -- Upper bound the RHS of Maurey--Pisier via the indicator on `Cδ \ C`.
    have hrhs_le : ∫ x : E, ‖gradient h x‖ ∂γ ≤ (2 / δ) * (γ.real Cδ - γ.real C) := by
      have hgrad_int : Integrable (fun x : E ↦ ‖gradient h x‖) γ := by
        have hc : Continuous (fun x : E ↦ ‖gradient h x‖) :=
          ((InnerProductSpace.toDual ℝ E).symm.continuous.comp
            (hh_c1.continuous_fderiv one_ne_zero)).norm
        exact Integrable.of_bound hc.aestronglyMeasurable (2 / δ) (ae_of_all _ fun x ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
          exact (hgrad_le_ind x).trans (by
            by_cases hx : x ∈ Cδ \ C
            · simp [Set.indicator_of_mem hx]
            · rw [Set.indicator_of_notMem hx]; positivity))
      have hind_int : Integrable ((Cδ \ C).indicator (fun _ ↦ 2 / δ)) γ :=
        (integrable_const _).indicator (hCδ_open.measurableSet.diff hC_closed.measurableSet)
      have hle := integral_mono hgrad_int hind_int hgrad_le_ind
      rw [integral_indicator_const _ (hCδ_open.measurableSet.diff hC_closed.measurableSet),
        smul_eq_mul, mul_comm,
        measureReal_sdiff hC_sub_Cδ hC_closed.measurableSet (measure_ne_top γ Cδ)] at hle
      exact hle
    -- Replace `γ.real Cδ` by `γ.real ((1 + t) • C)` on both sides.
    have hmon : γ.real Cδ ≤ γ.real ((1 + t) • C) := measureReal_mono hCδ_sub_dil
    have hcomb : 2 * (γ.real C * (1 - γ.real ((1 + t) • C))) ≤
        Real.sqrt (Real.pi / 2) * ((2 / δ) * (γ.real ((1 + t) • C) - γ.real C)) := by
      calc 2 * (γ.real C * (1 - γ.real ((1 + t) • C)))
          ≤ 2 * (γ.real C * (1 - γ.real Cδ)) := by
            have hCnn : 0 ≤ γ.real C := measureReal_nonneg
            nlinarith
        _ ≤ ∫ x : E, ∫ y : E, |h y - h x| ∂γ ∂γ := hlhs_ge
        _ ≤ Real.sqrt (Real.pi / 2) * ∫ x : E, ‖gradient h x‖ ∂γ := hmp
        _ ≤ Real.sqrt (Real.pi / 2) * ((2 / δ) * (γ.real Cδ - γ.real C)) :=
            mul_le_mul_of_nonneg_left hrhs_le (Real.sqrt_nonneg _)
        _ ≤ Real.sqrt (Real.pi / 2) * ((2 / δ) * (γ.real ((1 + t) • C) - γ.real C)) := by
            have hcoef : 0 ≤ Real.sqrt (Real.pi / 2) * (2 / δ) := by positivity
            nlinarith
    have hsqrt_cancel : Real.sqrt (2 / Real.pi) * Real.sqrt (Real.pi / 2) = 1 := by
      rw [← Real.sqrt_mul (by positivity)]
      have : (2 / Real.pi) * (Real.pi / 2) = 1 := by field_simp [Real.pi_pos.ne']
      rw [this, Real.sqrt_one]
    have hmul := mul_le_mul_of_nonneg_left hcomb
      (by positivity : 0 ≤ (r / 2) * Real.sqrt (2 / Real.pi))
    have hL_eq : (r / 2) * Real.sqrt (2 / Real.pi) *
        (2 * (γ.real C * (1 - γ.real ((1 + t) • C)))) =
        r * Real.sqrt (2 / Real.pi) * γ.real C * (1 - γ.real ((1 + t) • C)) := by ring
    have hR_eq : (r / 2) * Real.sqrt (2 / Real.pi) *
        (Real.sqrt (Real.pi / 2) * ((2 / δ) * (γ.real ((1 + t) • C) - γ.real C))) =
        t⁻¹ * (γ.real ((1 + t) • C) - γ.real C) := by
      calc (r / 2) * Real.sqrt (2 / Real.pi) *
            (Real.sqrt (Real.pi / 2) * ((2 / δ) * (γ.real ((1 + t) • C) - γ.real C)))
          = (Real.sqrt (2 / Real.pi) * Real.sqrt (Real.pi / 2)) *
              ((r / δ) * (γ.real ((1 + t) • C) - γ.real C)) := by ring
        _ = 1 * ((r / (r * t)) * (γ.real ((1 + t) • C) - γ.real C)) := by rw [hsqrt_cancel]
        _ = t⁻¹ * (γ.real ((1 + t) • C) - γ.real C) := by
            field_simp [hr.ne', ht.ne']
    linarith
  -- Take `t → 0⁺` using `hasDerivAt_stdGaussian_real_one_add_smul`.
  have hderiv := hasDerivAt_stdGaussian_real_one_add_smul hC_closed.measurableSet.nullMeasurableSet
  have hslope := hderiv.tendsto_slope_zero_right
  have hslope' : Tendsto (fun t : ℝ ↦ t⁻¹ * (γ.real ((1 + t) • C) - γ.real C)) (𝓝[>] 0)
      (𝓝 (∫ x in C, ((Module.finrank ℝ E : ℝ) - ‖x‖ ^ 2) ∂γ)) := by
    simpa [smul_eq_mul, add_zero, one_smul] using hslope
  have hcont0 : Tendsto (fun t : ℝ ↦ γ.real ((1 + t) • C)) (𝓝[>] 0) (𝓝 (γ.real C)) := by
    simpa [add_zero, one_smul] using
      hderiv.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  have hlhs_tend : Tendsto
      (fun t : ℝ ↦ r * Real.sqrt (2 / Real.pi) * γ.real C * (1 - γ.real ((1 + t) • C)))
      (𝓝[>] 0)
      (𝓝 (r * Real.sqrt (2 / Real.pi) * γ.real C * (1 - γ.real C))) :=
    (tendsto_const_nhds.sub hcont0).const_mul _
  exact le_of_tendsto_of_tendsto hlhs_tend hslope'
    (eventually_of_mem self_mem_nhdsWithin fun t ht ↦ hstep t ht)

end InradiusCheeger

/-! ### 4. Gaussian Dilation Lower Bound for Centrally Symmetric Convex Sets -/

section SymmetricConvex

private lemma integral_set_eq_zero_of_symmetric {C : Set E} (hC_meas : MeasurableSet C)
    (hsym : ∀ x ∈ C, -x ∈ C) :
    ∫ y in C, y ∂(stdGaussian E) = 0 := by
  have hneg_map : (stdGaussian E).map (fun x : E ↦ -x) = stdGaussian E :=
    IsGaussian.map_neg_eq_self (stdGaussian E) integral_id_stdGaussian
  have hmem_neg : ∀ x : E, -x ∈ C ↔ x ∈ C := fun x ↦
    ⟨fun h ↦ by simpa using hsym (-x) h, fun h ↦ hsym x h⟩
  have hEq : ∫ y in C, y ∂(stdGaussian E) = -(∫ y in C, y ∂(stdGaussian E)) := by
    rw [← integral_indicator hC_meas]
    calc ∫ y : E, C.indicator id y ∂(stdGaussian E)
        = ∫ y : E, C.indicator id y ∂((stdGaussian E).map (fun x : E ↦ -x)) := by
            rw [hneg_map]
      _ = ∫ y : E, C.indicator id (-y) ∂(stdGaussian E) :=
            integral_map continuous_neg.measurable.aemeasurable
              (continuous_id.aestronglyMeasurable.indicator hC_meas)
      _ = ∫ y : E, -(C.indicator id y) ∂(stdGaussian E) := by
            refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
            by_cases hy : y ∈ C
            · simp [Set.indicator_of_mem hy, Set.indicator_of_mem (hsym y hy)]
            · have hny : -y ∉ C := fun h ↦ hy ((hmem_neg y).mp h)
              simp [Set.indicator_of_notMem hy, Set.indicator_of_notMem hny]
      _ = -(∫ y : E, C.indicator id y ∂(stdGaussian E)) := integral_neg _
  have h2 : (2 : ℝ) • (∫ y in C, y ∂(stdGaussian E)) = 0 := by
    rw [two_smul]
    exact add_eq_zero_iff_eq_neg.mpr hEq
  exact (smul_eq_zero.mp h2).resolve_left two_ne_zero

/-- **Gaussian dilation / Poincaré lower bound for centrally symmetric convex sets**: if `K ⊆ E`
is convex and centrally symmetric (`∀ x ∈ K, -x ∈ K`), then
`(1 / (2 * √(2 * π))) * (stdGaussian E).real K * (1 - (stdGaussian E).real K) ≤
  ∫ x in K, ((Module.finrank ℝ E : ℝ) - ‖x‖ ^ 2) ∂(stdGaussian E)`. -/
theorem integral_finrank_sub_norm_sq_ge_of_symmetric_convex
    {K : Set E} (hK : Convex ℝ K) (hsym : ∀ x ∈ K, -x ∈ K) :
    (1 / (2 * Real.sqrt (2 * Real.pi))) * (stdGaussian E).real K * (1 - (stdGaussian E).real K) ≤
      ∫ x in K, ((Module.finrank ℝ E : ℝ) - ‖x‖ ^ 2) ∂(stdGaussian E) := by
  classical
  set γ : Measure E := stdGaussian E
  set C : Set E := closure K
  have hC_closed : IsClosed C := isClosed_closure
  have hC_meas : MeasurableSet C := hC_closed.measurableSet
  have hC_conv : Convex ℝ C := hK.closure
  have hC_sym : ∀ x ∈ C, -x ∈ C := by
    have hpre : K ⊆ (fun x : E ↦ -x) ⁻¹' C := fun x hx ↦ subset_closure (hsym x hx)
    have hcl : C ⊆ (fun x : E ↦ -x) ⁻¹' C :=
      closure_minimal hpre (hC_closed.preimage continuous_neg)
    exact fun x hx ↦ hcl hx
  have hKC_ae : (K : Set E) =ᵐ[γ] C := convex_ae_eq_closure hK
  rw [measureReal_congr hKC_ae, setIntegral_congr_set hKC_ae]
  by_cases hC0 : γ.real C = 0
  · have hmeas0 : γ C = 0 := (measureReal_eq_zero_iff (measure_ne_top γ C)).mp hC0
    rw [hC0, mul_zero, zero_mul, Measure.restrict_eq_zero.mpr hmeas0, integral_zero_measure]
  have hC_real_pos : 0 < γ.real C := lt_of_le_of_ne measureReal_nonneg (Ne.symm hC0)
  have hC_pos : 0 < γ C := by
    by_contra h
    push Not at h
    have h0 : γ C = 0 := le_antisymm h bot_le
    exact hC0 (by simp [Measure.real, h0])
  by_cases hball : Metric.closedBall (0 : E) (1 / 4 : ℝ) ⊆ C
  · have h3 := integral_finrank_sub_norm_sq_ge_of_closedBall_subset hC_conv
      (by norm_num : (0 : ℝ) < 1 / 4) hball
    have hconst : (1 / 4 : ℝ) * Real.sqrt (2 / Real.pi) = 1 / (2 * Real.sqrt (2 * Real.pi)) := by
      have hpi : 0 < Real.pi := Real.pi_pos
      rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
      have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      have hne2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      have hnepi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr hpi).ne'
      field_simp
      nlinarith [hsq2]
    rwa [hconst] at h3
  · -- `C` fails to contain `closedBall 0 (1/4)`: separate by Hahn--Banach and apply Brascamp--Lieb.
    have hC_vol_ne0 : (volume : Measure E) C ≠ 0 := fun h0 ↦
      hC_pos.ne' (stdGaussian_absolutelyContinuous_volume (E := E) h0)
    have hspan : affineSpan ℝ C = ⊤ := by
      by_contra hne
      exact hC_vol_ne0 (measure_mono_null (subset_affineSpan ℝ C)
        (Measure.addHaar_affineSubspace volume _ hne))
    have hC_int : (interior C).Nonempty :=
      (Convex.interior_nonempty_iff_affineSpan_eq_top hC_conv).mpr hspan
    obtain ⟨z, hz_ball, hz_notC⟩ := Set.not_subset.mp hball
    have hz_not_int : z ∉ interior C := fun h ↦ hz_notC (interior_subset h)
    obtain ⟨f, hf_ne, hf_le⟩ :=
      geometric_hahn_banach_of_nonempty_interior_point hC_conv hz_not_int hC_int
    let u : E := (InnerProductSpace.toDual ℝ E).symm f
    have hu_ne : u ≠ 0 := fun h ↦ hf_ne (by
      have := congrArg (InnerProductSpace.toDual ℝ E) h
      simpa [u] using this)
    have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu_ne
    let v : E := ‖u‖⁻¹ • u
    have hv_norm : ‖v‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hu_pos.le), inv_mul_cancel₀ hu_pos.ne']
    have hv_bound : ∀ x ∈ C, |⟪x, v⟫| ≤ 1 / 4 := by
      have hle_pos : ∀ x ∈ C, ⟪x, v⟫ ≤ 1 / 4 := fun x hx ↦ by
        have hfx : f x = ⟪u, x⟫ := by simp [u]
        have hfz : f z = ⟪u, z⟫ := by simp [u]
        have h1 : ⟪u, x⟫ ≤ ⟪u, z⟫ := by rw [← hfx, ← hfz]; exact hf_le x hx
        have h2 : ⟪v, x⟫ ≤ ⟪v, z⟫ := by
          simp only [v, inner_smul_left, RCLike.conj_to_real]
          exact mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hu_pos.le)
        have hz_norm : ‖z‖ ≤ 1 / 4 := by
          simpa [Metric.mem_closedBall, dist_zero_right] using hz_ball
        calc ⟪x, v⟫ = ⟪v, x⟫ := real_inner_comm _ _
          _ ≤ ⟪v, z⟫ := h2
          _ ≤ |⟪v, z⟫| := le_abs_self _
          _ ≤ ‖v‖ * ‖z‖ := abs_real_inner_le_norm _ _
          _ = ‖z‖ := by rw [hv_norm, one_mul]
          _ ≤ 1 / 4 := hz_norm
      intro x hx
      have hneg := hle_pos (-x) (hC_sym x hx)
      rw [inner_neg_left] at hneg
      exact abs_le.mpr ⟨by linarith, hle_pos x hx⟩
    -- Extend `{v}` to an orthonormal basis of `E`.
    have hv_orth : Orthonormal ℝ ((↑) : (({v} : Finset E) : Set E) → E) := by
      refine ⟨fun ⟨x, hx⟩ ↦ ?_, fun ⟨x, hx⟩ ⟨y, hy⟩ hxy ↦ ?_⟩
      · have hxv : x = v := by simpa using hx
        simp only [hxv]
        exact hv_norm
      · exfalso
        have hx' : x = v := by simpa using hx
        have hy' : y = v := by simpa using hy
        exact hxy (Subtype.ext (hx'.trans hy'.symm))
    obtain ⟨U, b, hvU, hb_coe⟩ := hv_orth.exists_orthonormalBasis_extension
    have hv_mem : v ∈ U := hvU (Finset.mem_singleton_self v)
    let v0 : U := ⟨v, hv_mem⟩
    have hbv0 : b v0 = v := by
      have := congrFun hb_coe v0
      simpa [v0] using this
    have hcard : Fintype.card U = Module.finrank ℝ E :=
      (Module.finrank_eq_card_basis b.toBasis).symm
    -- Apply conditional Brascamp--Lieb along every basis direction.
    set V : E → ℝ := fun x ↦ ‖x‖ ^ 2 / 2
    have hV : StrongConvexOn Set.univ 1 V := by
      rw [strongConvexOn_univ_iff_convexOn_sub_norm_sq]
      have hzero : (fun x : E ↦ V x - (1 / 2) * ‖x‖ ^ 2) = fun _ ↦ 0 := by
        ext x; simp [V]; ring
      rw [hzero]
      exact convexOn_const 0 convex_univ
    have hγ_lc : γ = MeasureTheory.logConcaveMeasure V := stdGaussian_eq_logConcaveMeasure
    have hbary0 : ∫ y in C, y ∂γ = 0 := integral_set_eq_zero_of_symmetric hC_meas hC_sym
    have hdir_le : ∀ i : U, ∫ x in C, ⟪x, b i⟫ ^ 2 ∂γ ≤ γ.real C := by
      intro i
      have hbl := hV.condVariance_inner_le one_pos hC_meas hC_conv (by rwa [← hγ_lc]) (b i)
      rw [← hγ_lc, hbary0, smul_zero, b.orthonormal.1 i, one_pow, div_one] at hbl
      simp only [sub_zero] at hbl
      change (γ.real C)⁻¹ * ∫ x in C, ⟪x, b i⟫ ^ 2 ∂γ ≤ 1 at hbl
      have hmul := mul_le_mul_of_nonneg_left hbl hC_real_pos.le
      rwa [← mul_assoc, mul_inv_cancel₀ hC_real_pos.ne', one_mul, mul_one] at hmul
    have hint_coord : ∀ i : U, IntegrableOn (fun x : E ↦ ⟪x, b i⟫ ^ 2) C γ := fun i ↦ by
      have hmem : MemLp (fun x : E ↦ ⟪b i, x⟫) 2 γ :=
        (IsGaussian.memLp_two_id (μ := γ)).continuousLinearMap_comp (innerSL ℝ (b i))
      have hmem' : MemLp (fun x : E ↦ ⟪x, b i⟫) 2 γ :=
        hmem.ae_eq (ae_of_all _ fun x ↦ real_inner_comm _ _)
      exact hmem'.integrable_sq.restrict
    have hv0_le : ∫ x in C, ⟪x, b v0⟫ ^ 2 ∂γ ≤ (1 / 16 : ℝ) * γ.real C := by
      have hle := setIntegral_mono_on (hint_coord v0)
        (integrable_const (1 / 16 : ℝ)) hC_meas fun x hx ↦ by
        rw [hbv0]
        have hsq : |⟪x, v⟫| ^ 2 ≤ (1 / 4 : ℝ) ^ 2 :=
          sq_le_sq₀ (abs_nonneg _) (by norm_num) |>.mpr (hv_bound x hx)
        rw [sq_abs] at hsq
        linarith
      rw [setIntegral_const, smul_eq_mul, mul_comm] at hle
      exact hle
    -- Sum over the orthonormal basis via Parseval's identity.
    have hparseval : ∀ x : E, ‖x‖ ^ 2 = ∑ i : U, ⟪x, b i⟫ ^ 2 := fun x ↦ by
      have h1 := b.sum_sq_inner_right x
      simpa only [real_inner_comm] using h1.symm
    have hnorm_sq_int : IntegrableOn (fun x : E ↦ ‖x‖ ^ 2) C γ := by
      simp_rw [hparseval]
      exact integrable_finsetSum Finset.univ fun i _ ↦ hint_coord i
    have hnorm_sq_le : ∫ x in C, ‖x‖ ^ 2 ∂γ ≤
        ((Module.finrank ℝ E : ℝ) - 15 / 16) * γ.real C := by
      have hsum_eq : ∫ x in C, ‖x‖ ^ 2 ∂γ = ∑ i : U, ∫ x in C, ⟪x, b i⟫ ^ 2 ∂γ := by
        simp_rw [hparseval]
        exact integral_finsetSum Finset.univ fun i _ ↦ hint_coord i
      rw [hsum_eq, ← Finset.add_sum_erase _ _ (Finset.mem_univ v0)]
      have herase : ∑ i ∈ Finset.univ.erase v0, ∫ x in C, ⟪x, b i⟫ ^ 2 ∂γ ≤
          ((Module.finrank ℝ E : ℝ) - 1) * γ.real C := by
        calc ∑ i ∈ Finset.univ.erase v0, ∫ x in C, ⟪x, b i⟫ ^ 2 ∂γ
            ≤ ∑ _i ∈ Finset.univ.erase v0, γ.real C :=
              Finset.sum_le_sum fun i _ ↦ hdir_le i
          _ = ((Finset.univ.erase v0).card : ℝ) * γ.real C := by
              simp [Finset.sum_const, nsmul_eq_mul]
          _ = ((Module.finrank ℝ E : ℝ) - 1) * γ.real C := by
              congr 1
              rw [Finset.card_erase_of_mem (Finset.mem_univ v0), Finset.card_univ, hcard]
              have hpos_d : 1 ≤ Module.finrank ℝ E := by
                rw [← hcard]
                exact Fintype.card_pos_iff.mpr ⟨v0⟩
              rw [Nat.cast_sub hpos_d, Nat.cast_one]
      linarith
    have hdiff_ge : (15 / 16 : ℝ) * γ.real C ≤
        ∫ x in C, ((Module.finrank ℝ E : ℝ) - ‖x‖ ^ 2) ∂γ := by
      rw [integral_sub (integrable_const (Module.finrank ℝ E : ℝ)) hnorm_sq_int, setIntegral_const,
        smul_eq_mul, mul_comm]
      linarith
    have hconst_le : 1 / (2 * Real.sqrt (2 * Real.pi)) ≤ 15 / 16 := by
      have h2pi : (4 : ℝ) ≤ 2 * Real.pi := by linarith [Real.two_le_pi]
      have hsq : (2 : ℝ) ≤ Real.sqrt (2 * Real.pi) := by
        simpa [show (4 : ℝ) = 2 ^ 2 by norm_num] using Real.sqrt_le_sqrt h2pi
      have hden : (4 : ℝ) ≤ 2 * Real.sqrt (2 * Real.pi) := by linarith
      have hinv : 1 / (2 * Real.sqrt (2 * Real.pi)) ≤ 1 / 4 :=
        one_div_le_one_div_of_le (by norm_num) hden
      linarith
    have hone_sub : 1 - γ.real C ≤ 1 := by linarith [measureReal_nonneg (μ := γ) (s := C)]
    have hprod_le : (1 / (2 * Real.sqrt (2 * Real.pi))) * γ.real C * (1 - γ.real C) ≤
        (15 / 16 : ℝ) * γ.real C := by
      calc (1 / (2 * Real.sqrt (2 * Real.pi))) * γ.real C * (1 - γ.real C)
          ≤ (1 / (2 * Real.sqrt (2 * Real.pi))) * γ.real C * 1 :=
            mul_le_mul_of_nonneg_left hone_sub (by positivity)
        _ = (1 / (2 * Real.sqrt (2 * Real.pi))) * γ.real C := mul_one _
        _ ≤ (15 / 16 : ℝ) * γ.real C :=
            mul_le_mul_of_nonneg_right hconst_le hC_real_pos.le
    exact hprod_le.trans hdiff_ge

end SymmetricConvex

/-! ### 5. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- **Concrete non-vacuity witness**: on `ℝ`, the closed unit ball `K = Metric.closedBall 0 1`
satisfies all hypotheses of both `integral_finrank_sub_norm_sq_ge_of_closedBall_subset` and
`integral_finrank_sub_norm_sq_ge_of_symmetric_convex`, has strictly intermediate Gaussian measure
`0 < (stdGaussian ℝ).real K < 1`, and yields a strictly positive dilation lower bound. -/
theorem stdGaussian_dilation_closedBall_witness :
    let K : Set ℝ := Metric.closedBall 0 1
    Convex ℝ K ∧
      (∀ x ∈ K, -x ∈ K) ∧
      0 < (stdGaussian ℝ).real K ∧
      (stdGaussian ℝ).real K < 1 ∧
      0 < (1 / (2 * Real.sqrt (2 * Real.pi))) * (stdGaussian ℝ).real K *
            (1 - (stdGaussian ℝ).real K) ∧
      (1 / (2 * Real.sqrt (2 * Real.pi))) * (stdGaussian ℝ).real K *
            (1 - (stdGaussian ℝ).real K) ≤
          ∫ x in K, ((Module.finrank ℝ ℝ : ℝ) - ‖x‖ ^ 2) ∂(stdGaussian ℝ) := by
  intro K
  have hK_conv : Convex ℝ K := convex_closedBall 0 1
  have hK_sym : ∀ x ∈ K, -x ∈ K := fun x hx ↦ by
    simpa [K, Metric.mem_closedBall, dist_zero_right] using hx
  have hopen_pos : (stdGaussian ℝ).IsOpenPosMeasure :=
    (volume_absolutelyContinuous_stdGaussian (E := ℝ)).isOpenPosMeasure
  have hK_pos : 0 < (stdGaussian ℝ).real K := by
    have hball_pos : 0 < (stdGaussian ℝ) (Metric.ball (0 : ℝ) 1) :=
      Metric.isOpen_ball.measure_pos _ ⟨0, Metric.mem_ball_self one_pos⟩
    have hK_enn : 0 < (stdGaussian ℝ) K :=
      hball_pos.trans_le (measure_mono Metric.ball_subset_closedBall)
    exact ENNReal.toReal_pos hK_enn.ne' (measure_ne_top _ _)
  have hK_lt_one : (stdGaussian ℝ).real K < 1 := by
    have hcompl_pos : 0 < (stdGaussian ℝ) Kᶜ :=
      Metric.isClosed_closedBall.isOpen_compl.measure_pos _
        ⟨2, by simp [Metric.mem_closedBall]⟩
    have hsum : (stdGaussian ℝ).real K + (stdGaussian ℝ).real Kᶜ = 1 := by
      have h1 := prob_compl_eq_one_sub (μ := stdGaussian ℝ)
        (Metric.isClosed_closedBall (x := (0 : ℝ)) (ε := 1)).measurableSet
      have h2 := ENNReal.toReal_sub_of_le (prob_le_one (μ := stdGaussian ℝ) (s := K))
        ENNReal.one_ne_top
      rw [← h1, ENNReal.toReal_one] at h2
      change (stdGaussian ℝ).real Kᶜ = 1 - (stdGaussian ℝ).real K at h2
      linarith
    have hcompl_real : 0 < (stdGaussian ℝ).real Kᶜ :=
      ENNReal.toReal_pos hcompl_pos.ne' (measure_ne_top _ _)
    linarith
  have hlb_pos : 0 < (1 / (2 * Real.sqrt (2 * Real.pi))) * (stdGaussian ℝ).real K *
      (1 - (stdGaussian ℝ).real K) := by
    have h1 : 0 < 1 - (stdGaussian ℝ).real K := sub_pos.mpr hK_lt_one
    positivity
  exact ⟨hK_conv, hK_sym, hK_pos, hK_lt_one, hlb_pos,
    integral_finrank_sub_norm_sq_ge_of_symmetric_convex hK_conv hK_sym⟩

/-- **Sharpness boundary check at `Set.univ`**: on any finite-dimensional real inner product space
`E`, `Set.univ` is convex and centrally symmetric, and both sides of the symmetric-convex Gaussian
dilation inequality vanish identically (`0 = 0`). -/
theorem stdGaussian_dilation_univ_sharpness :
    Convex ℝ (Set.univ : Set E) ∧
      (∀ x ∈ (Set.univ : Set E), -x ∈ (Set.univ : Set E)) ∧
      (1 / (2 * Real.sqrt (2 * Real.pi))) * (stdGaussian E).real Set.univ *
          (1 - (stdGaussian E).real Set.univ) = 0 ∧
      ∫ x in (Set.univ : Set E), ((Module.finrank ℝ E : ℝ) - ‖x‖ ^ 2) ∂(stdGaussian E) = 0 := by
  have hderiv := hasDerivAt_stdGaussian_real_exp_smul (E := E) (K := Set.univ)
    MeasurableSet.univ.nullMeasurableSet
  have hconst : (fun t : ℝ ↦ (stdGaussian E).real (Real.exp t • (Set.univ : Set E))) =
      fun _ ↦ (1 : ℝ) := by
    ext t
    have huniv : Real.exp t • (Set.univ : Set E) = Set.univ := by
      ext y
      simp only [Set.mem_smul_set, Set.mem_univ, true_and, iff_true]
      exact ⟨(Real.exp t)⁻¹ • y, by rw [smul_smul, mul_inv_cancel₀ (Real.exp_pos t).ne', one_smul]⟩
    rw [huniv, probReal_univ]
  rw [hconst] at hderiv
  have hzero : ∫ x in (Set.univ : Set E), ((Module.finrank ℝ E : ℝ) - ‖x‖ ^ 2) ∂(stdGaussian E) =
      0 := hderiv.unique (hasDerivAt_const (0 : ℝ) (1 : ℝ))
  refine ⟨convex_univ, fun _ _ ↦ Set.mem_univ _, ?_, hzero⟩
  simp [probReal_univ]

end Witnesses

end ProbabilityTheory
