/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.WholeSpaceSchrodinger.PrincipalEigenfunction
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import PaperLib.Analysis.WholeSpaceSchrodinger.PrincipalEigenfunctionCriteria
import PaperLib.Analysis.WholeSpaceSchrodinger.SpectralGap
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Large-Time Convergence to the Principal Eigenfunction for 1D Linear Parabolic PDEs

Asymptotic convergence in `L²(ℝ)`, `L^∞(ℝ)`, `L¹(ℝ)`, and total mass for classical non-negative
`C¹_t(L¹_x ∩ H²_x)` solutions of the one-dimensional whole-line linear Schrödinger parabolic
Cauchy problem `∂_t u = ∂_x² u + (q(x) - lam) u`, `u(x, 0) = u₀(x)`, where `(lam, φ)` is a
normalized positive principal eigenpair of `φ'' + q φ = lam φ` with `q ∈ C(ℝ, ℝ)` tending to
`q_inf < lam` at `±∞`:

1. **Classical parabolic solution predicate**: `IsClassicalParabolicSol1D` and its definitional
   equivalence `isClassicalParabolicSol1D_def`.
2. **Eigenfunction projection conservation**: `IsClassicalParabolicSol1D.integral_mul_eq_init`
   proves that `∫ φ(x) u(x, t) dx = ∫ φ(x) u₀(x) dx` for all `t ≥ 0`.
3. **Exponential `L²` convergence & stationary uniqueness**:
   `IsClassicalParabolicSol1D.L2_exp_decay` establishes exponential decay of
   `‖u(·, t) - K φ‖_{L²(ℝ)}²` with `K := (∫ φ u₀) / (∫ φ²)` using the spectral gap on `φ^⊥`, and
   `IsClassicalParabolicSol1D.eq_const_mul_of_init_eq` deduces uniqueness for eigenfunction
   initial data `u₀ = K φ`.
4. **Exponential uniform `L^∞` convergence**: `IsClassicalParabolicSol1D.tendsto_uniform` proves
   monotonicity of the shifted Dirichlet energy `Q(t)` to bound `‖∂_x(u(·, t) - K φ)‖_{L²}`
   uniformly in time, and combines it with the 1D Agmon inequality to obtain exponential uniform
   convergence `|u(x, t) - K φ(x)| ≤ C exp(-μ t)`.
5. **`L¹(ℝ)` and total-mass convergence**: `IsClassicalParabolicSol1D.tendsto_L1` controls the
   spatial tails via a smooth `C²` quintic cutoff and a differential Gronwall inequality on the
   outer region where `q - lam ≤ -(lam - q_inf) / 2`, yielding `∫ |u(·, t) - K φ| → 0` and hence
   `IsClassicalParabolicSol1D.tendsto_mass` (`∫ u(·, t) → K`).
6. **Non-vacuity witness**: `poschlTeller_classicalParabolicSol1D_witness` instantiates
   `IsClassicalParabolicSol1D` on the exact Pöschl–Teller principal eigenpair.

## Main declarations

* `WholeSpaceSchrodinger.IsClassicalParabolicSol1D`,
  `WholeSpaceSchrodinger.isClassicalParabolicSol1D_def`,
  `WholeSpaceSchrodinger.IsClassicalParabolicSol1D.integral_mul_eq_init`,
  `WholeSpaceSchrodinger.IsClassicalParabolicSol1D.L2_exp_decay`,
  `WholeSpaceSchrodinger.IsClassicalParabolicSol1D.eq_const_mul_of_init_eq`,
  `WholeSpaceSchrodinger.IsClassicalParabolicSol1D.tendsto_uniform`,
  `WholeSpaceSchrodinger.IsClassicalParabolicSol1D.tendsto_L1`,
  `WholeSpaceSchrodinger.IsClassicalParabolicSol1D.tendsto_mass`,
  `WholeSpaceSchrodinger.poschlTeller_classicalParabolicSol1D_witness`
-/

public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped Topology

namespace WholeSpaceSchrodinger

/-! ### Section 1: Classical linear parabolic solution predicate -/

/-- Classical non-negative `C¹_t(L¹_x ∩ H²_x)` solution `u(x, t)` to the 1D whole-line linear
Schrödinger parabolic Cauchy problem `∂_t u = ∂_x² u + (q(x) - lam) u`, `u(x, 0) = u₀(x)`. -/
structure IsClassicalParabolicSol1D (q : ℝ → ℝ) (lam : ℝ) (u₀ : ℝ → ℝ)
    (u : ℝ → ℝ → ℝ) : Prop where
  /-- Initial condition `u(x, 0) = u₀(x)`. -/
  init : ∀ x : ℝ, u x 0 = u₀ x
  /-- Pointwise non-negativity `0 ≤ u(x, t)` for `t ≥ 0`. -/
  nonneg : ∀ (x : ℝ) {t : ℝ}, 0 ≤ t → 0 ≤ u x t
  /-- Classical spatial/temporal derivatives solving `u_t = u_xx + (q - lam) u`, with
  `L¹(ℝ) ∩ H²(ℝ)` integrability and local-in-time dominated integrability. -/
  derivs : ∃ (u_x u_xx u_t u_xt : ℝ → ℝ → ℝ),
    (∀ (x : ℝ) {t : ℝ}, 0 ≤ t →
      HasDerivAt (fun ξ : ℝ ↦ u ξ t) (u_x x t) x ∧
      HasDerivAt (fun ξ : ℝ ↦ u_x ξ t) (u_xx x t) x ∧
      HasDerivAt (fun s : ℝ ↦ u x s) (u_t x t) t ∧
      HasDerivAt (fun s : ℝ ↦ u_x x s) (u_xt x t) t ∧
      HasDerivAt (fun ξ : ℝ ↦ u_t ξ t) (u_xt x t) x ∧
      u_t x t = u_xx x t + (q x - lam) * u x t) ∧
    (∀ {t : ℝ}, 0 ≤ t →
      Integrable (fun x : ℝ ↦ u x t) volume ∧
      Integrable (fun x : ℝ ↦ u x t ^ 2) volume ∧
      Integrable (fun x : ℝ ↦ u_x x t ^ 2) volume ∧
      Integrable (fun x : ℝ ↦ u_xx x t ^ 2) volume ∧
      Integrable (fun x : ℝ ↦ u_t x t ^ 2) volume ∧
      Integrable (fun x : ℝ ↦ u_xt x t ^ 2) volume) ∧
    (∀ t₀ ≥ (0 : ℝ), ∃ δ > 0, ∃ G : ℝ → ℝ, Integrable G volume ∧
      ∀ s : ℝ, 0 ≤ s → |s - t₀| < δ → ∀ x : ℝ,
        |u x s| + |u_t x s| + u x s ^ 2 + u_x x s ^ 2 + u_t x s ^ 2 + u_xt x s ^ 2 ≤ G x)

/-- Definitional characterization of `IsClassicalParabolicSol1D`. -/
theorem isClassicalParabolicSol1D_def (q : ℝ → ℝ) (lam : ℝ) (u₀ : ℝ → ℝ) (u : ℝ → ℝ → ℝ) :
    IsClassicalParabolicSol1D q lam u₀ u ↔
      (∀ x : ℝ, u x 0 = u₀ x) ∧
      (∀ (x : ℝ) {t : ℝ}, 0 ≤ t → 0 ≤ u x t) ∧
      ∃ (u_x u_xx u_t u_xt : ℝ → ℝ → ℝ),
        (∀ (x : ℝ) {t : ℝ}, 0 ≤ t →
          HasDerivAt (fun ξ : ℝ ↦ u ξ t) (u_x x t) x ∧
          HasDerivAt (fun ξ : ℝ ↦ u_x ξ t) (u_xx x t) x ∧
          HasDerivAt (fun s : ℝ ↦ u x s) (u_t x t) t ∧
          HasDerivAt (fun s : ℝ ↦ u_x x s) (u_xt x t) t ∧
          HasDerivAt (fun ξ : ℝ ↦ u_t ξ t) (u_xt x t) x ∧
          u_t x t = u_xx x t + (q x - lam) * u x t) ∧
        (∀ {t : ℝ}, 0 ≤ t →
          Integrable (fun x : ℝ ↦ u x t) volume ∧
          Integrable (fun x : ℝ ↦ u x t ^ 2) volume ∧
          Integrable (fun x : ℝ ↦ u_x x t ^ 2) volume ∧
          Integrable (fun x : ℝ ↦ u_xx x t ^ 2) volume ∧
          Integrable (fun x : ℝ ↦ u_t x t ^ 2) volume ∧
          Integrable (fun x : ℝ ↦ u_xt x t ^ 2) volume) ∧
        (∀ t₀ ≥ (0 : ℝ), ∃ δ > 0, ∃ G : ℝ → ℝ, Integrable G volume ∧
          ∀ s : ℝ, 0 ≤ s → |s - t₀| < δ → ∀ x : ℝ,
            |u x s| + |u_t x s| + u x s ^ 2 + u_x x s ^ 2 + u_t x s ^ 2 + u_xt x s ^ 2 ≤ G x) :=
  ⟨fun h ↦ ⟨h.init, h.nonneg, h.derivs⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩

/-! ### Section 2: Elementary analysis, parametric integral, and Gronwall helpers -/

private lemma exists_abs_le_of_continuous_tendsto {f : ℝ → ℝ} {c : ℝ} (hf : Continuous f)
    (htop : Tendsto f atTop (𝓝 c)) (hbot : Tendsto f atBot (𝓝 c)) :
    ∃ M : ℝ, 0 < M ∧ ∀ x : ℝ, |f x| ≤ M := by
  obtain ⟨R₁, hR₁⟩ := eventually_atTop.mp (htop.eventually (Metric.ball_mem_nhds c zero_lt_one))
  obtain ⟨R₂, hR₂⟩ := eventually_atBot.mp (hbot.eventually (Metric.ball_mem_nhds c zero_lt_one))
  let R : ℝ := max (max R₁ (-R₂)) 1
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hf.continuousOn (s := Icc (-R) R))
  refine ⟨max (max M₀ (|c| + 1)) 1, zero_lt_one.trans_le (le_max_right _ _), fun x ↦ ?_⟩
  by_cases hx : x ∈ Icc (-R) R
  · have h1 := hM₀ x hx; rw [Real.norm_eq_abs] at h1
    exact h1.trans ((le_max_left M₀ (|c| + 1)).trans (le_max_left _ 1))
  · rw [mem_Icc, not_and_or, not_le, not_le] at hx
    rcases hx with hlt | hgt
    · have hb := hR₂ x (by linarith [(le_max_right R₁ (-R₂)).trans (le_max_left _ 1)])
      rw [Real.dist_eq] at hb
      exact (by linarith [abs_sub_abs_le_abs_sub (f x) c] : |f x| ≤ |c| + 1).trans
        ((le_max_right M₀ (|c| + 1)).trans (le_max_left _ 1))
    · have hb := hR₁ x (((le_max_left R₁ (-R₂)).trans (le_max_left _ 1)).trans hgt.le)
      rw [Real.dist_eq] at hb
      exact (by linarith [abs_sub_abs_le_abs_sub (f x) c] : |f x| ≤ |c| + 1).trans
        ((le_max_right M₀ (|c| + 1)).trans (le_max_left _ 1))

private lemma integrable_mul_of_sq_integrable {f g : ℝ → ℝ}
    (hf_meas : AEStronglyMeasurable f volume) (hg_meas : AEStronglyMeasurable g volume)
    (hf : Integrable (fun x ↦ f x ^ 2) volume) (hg : Integrable (fun x ↦ g x ^ 2) volume) :
    Integrable (fun x ↦ f x * g x) volume := by
  refine ((hf.add hg).div_const 2).mono' (hf_meas.mul hg_meas)
    (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs]
  change |f x * g x| ≤ (f x ^ 2 + g x ^ 2) / 2
  have h1 : 0 ≤ (|f x| - |g x|) ^ 2 := sq_nonneg _
  rw [sub_sq, sq_abs, sq_abs, mul_assoc, ← abs_mul] at h1
  linarith

private lemma integrable_mul_of_bdd {a b : ℝ → ℝ} {M : ℝ}
    (ha_meas : AEStronglyMeasurable a volume) (ha_bdd : ∀ x : ℝ, |a x| ≤ M)
    (hb : Integrable b volume) : Integrable (fun x : ℝ ↦ a x * b x) volume := by
  refine (hb.norm.const_mul M).mono' (ha_meas.mul hb.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (ha_bdd x) (abs_nonneg (b x))

private lemma integrable_sub_mul_sq {f g : ℝ → ℝ} (K : ℝ)
    (hf_meas : AEStronglyMeasurable f volume) (hg_meas : AEStronglyMeasurable g volume)
    (hf : Integrable (fun x : ℝ ↦ f x ^ 2) volume)
    (hg : Integrable (fun x : ℝ ↦ g x ^ 2) volume) :
    Integrable (fun x : ℝ ↦ (f x - K * g x) ^ 2) volume := by
  refine ((hf.const_mul 2).add (hg.const_mul (2 * K ^ 2))).mono'
    ((hf_meas.sub (hg_meas.const_mul K)).pow 2) (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  change (f x - K * g x) ^ 2 ≤ 2 * f x ^ 2 + 2 * K ^ 2 * g x ^ 2
  nlinarith [sq_nonneg (f x + K * g x)]

private lemma measurable_of_hasDerivAt {w w' : ℝ → ℝ} (hw' : ∀ x : ℝ, HasDerivAt w (w' x) x) :
    Measurable w' := by
  have hw_cont : Continuous w := continuous_iff_continuousAt.mpr fun x ↦ (hw' x).continuousAt
  refine measurable_of_tendsto_metrizable
    (f := fun (n : ℕ) (x : ℝ) ↦ ((n : ℝ) + 1) * (w (x + ((n : ℝ) + 1)⁻¹) - w x))
    (fun n ↦ (continuous_const.mul ((hw_cont.comp (continuous_id.add continuous_const)).sub
      hw_cont)).measurable)
    (tendsto_pi_nhds.mpr fun x ↦ ?_)
  have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝[≠] (0 : ℝ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
      (Filter.Eventually.of_forall fun n ↦ inv_ne_zero (by positivity))
  exact ((hasDerivAt_iff_tendsto_slope_zero.mp (hw' x)).comp hinv).congr fun n ↦ by
    simp only [Function.comp_def, smul_eq_mul, inv_inv]

private lemma continuousOn_integral_Ici_of_dominated {F : ℝ → ℝ → ℝ}
    (hmeas : ∀ t ≥ (0 : ℝ), AEStronglyMeasurable (F t) volume)
    (hcont : ∀ t₀ ≥ (0 : ℝ), ∀ x : ℝ, ContinuousAt (fun s : ℝ ↦ F s x) t₀)
    (hdom : ∀ t₀ ≥ (0 : ℝ), ∃ δ > 0, ∃ B : ℝ → ℝ, Integrable B volume ∧
      ∀ s : ℝ, 0 ≤ s → |s - t₀| < δ → ∀ x : ℝ, |F s x| ≤ B x) :
    ContinuousOn (fun t : ℝ ↦ ∫ x : ℝ, F t x) (Ici 0) := by
  intro t₀ ht₀
  obtain ⟨δ, hδ, B, hB_int, hB⟩ := hdom t₀ ht₀
  have hev_nonneg : ∀ᶠ s in 𝓝[Ici (0 : ℝ)] t₀, 0 ≤ s :=
    eventually_nhdsWithin_of_forall fun _ hs ↦ hs
  have hev_ball : ∀ᶠ s in 𝓝[Ici (0 : ℝ)] t₀, |s - t₀| < δ :=
    nhdsWithin_le_nhds (by
      simpa only [Metric.ball, Real.dist_eq] using Metric.ball_mem_nhds t₀ hδ)
  refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence B ?_ ?_ hB_int ?_
  · filter_upwards [hev_nonneg] with s hs; exact hmeas s hs
  · filter_upwards [hev_nonneg, hev_ball] with s hs hst
    exact Filter.Eventually.of_forall fun x ↦ by
      simpa only [Real.norm_eq_abs] using hB s hs hst x
  · exact Filter.Eventually.of_forall fun x ↦ (hcont t₀ ht₀ x).continuousWithinAt

private lemma hasDerivAt_integral_pos_of_dominated (F F' : ℝ → ℝ → ℝ) {t : ℝ} (ht : 0 < t)
    (hmeas : ∀ s ≥ (0 : ℝ), AEStronglyMeasurable (F s) volume)
    (hint : Integrable (F t) volume)
    (hmeas' : AEStronglyMeasurable (F' t) volume)
    (hderiv : ∀ s ≥ (0 : ℝ), ∀ x : ℝ, HasDerivAt (fun τ : ℝ ↦ F τ x) (F' s x) s)
    (hdom : ∃ δ > 0, ∃ B : ℝ → ℝ, Integrable B volume ∧
      ∀ s : ℝ, 0 ≤ s → |s - t| < δ → ∀ x : ℝ, |F' s x| ≤ B x) :
    HasDerivAt (fun s : ℝ ↦ ∫ x : ℝ, F s x) (∫ x : ℝ, F' t x) t := by
  obtain ⟨δ, hδ, B, hB_int, hB⟩ := hdom
  let r : ℝ := min δ (t / 2)
  have hr : 0 < r := lt_min hδ (half_pos ht)
  have hball_sub : ∀ s ∈ Metric.ball t r, 0 ≤ s ∧ |s - t| < δ := fun s hs ↦ by
    rw [Metric.mem_ball, Real.dist_eq] at hs
    exact ⟨by linarith [(abs_lt.mp (hs.trans_le (min_le_right _ _))).1],
      hs.trans_le (min_le_left _ _)⟩
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds t hr)
    ?_ hint hmeas' ?_ hB_int ?_).2
  · filter_upwards [Metric.ball_mem_nhds t hr] with s hs
    exact hmeas s (hball_sub s hs).1
  · exact Filter.Eventually.of_forall fun x s hs ↦ by
      rw [Real.norm_eq_abs]
      exact hB s (hball_sub s hs).1 (hball_sub s hs).2 x
  · exact Filter.Eventually.of_forall fun x s hs ↦ hderiv s (hball_sub s hs).1 x

private lemma is_const_on_Ici_of_deriv_zero {f : ℝ → ℝ} {a : ℝ}
    (hcont : ContinuousOn f (Ici a)) (hderiv : ∀ t > a, HasDerivAt f 0 t) :
    ∀ t ≥ a, f t = f a := by
  have hdiff : DifferentiableOn ℝ f (interior (Ici a)) := fun t ht ↦ by
    rw [interior_Ici] at ht
    exact (hderiv t ht).differentiableAt.differentiableWithinAt
  have hmono : MonotoneOn f (Ici a) :=
    monotoneOn_of_deriv_nonneg (convex_Ici a) hcont hdiff fun t ht ↦ by
      rw [interior_Ici] at ht; rw [(hderiv t ht).deriv]
  have hanti : AntitoneOn f (Ici a) :=
    antitoneOn_of_deriv_nonpos (convex_Ici a) hcont hdiff fun t ht ↦ by
      rw [interior_Ici] at ht; rw [(hderiv t ht).deriv]
  intro t ht
  exact le_antisymm (hanti le_rfl ht ht) (hmono le_rfl ht ht)

private lemma antitoneOn_Ici_of_hasDerivAt_nonpos {f : ℝ → ℝ} {a : ℝ}
    (hcont : ContinuousOn f (Ici a))
    (hderiv : ∀ t > a, ∃ d : ℝ, HasDerivAt f d t ∧ d ≤ 0) :
    ∀ t ≥ a, f t ≤ f a := by
  have hdiff : DifferentiableOn ℝ f (interior (Ici a)) := fun t ht ↦ by
    rw [interior_Ici] at ht
    obtain ⟨_, hd, _⟩ := hderiv t ht
    exact hd.differentiableAt.differentiableWithinAt
  have hanti : AntitoneOn f (Ici a) :=
    antitoneOn_of_deriv_nonpos (convex_Ici a) hcont hdiff fun t ht ↦ by
      rw [interior_Ici] at ht
      obtain ⟨d, hd, hle⟩ := hderiv t ht
      rwa [hd.deriv]
  intro t ht
  exact hanti le_rfl ht ht

private lemma exp_gronwall_le {f : ℝ → ℝ} {a r c : ℝ} (hr : 0 < r)
    (hcont : ContinuousOn f (Ici a))
    (hderiv : ∀ t > a, ∃ d : ℝ, HasDerivAt f d t ∧ d ≤ -r * f t + c) :
    ∀ t ≥ a, f t ≤ c / r + Real.exp (-r * (t - a)) * (f a - c / r) := by
  let g : ℝ → ℝ := fun t ↦ Real.exp (r * (t - a)) * (f t - c / r)
  have hg_cont : ContinuousOn g (Ici a) :=
    (Real.continuous_exp.comp
      (continuous_const.mul (continuous_id.sub continuous_const))).continuousOn.mul
      (hcont.sub continuousOn_const)
  have hg_anti : ∀ t ≥ a, g t ≤ g a := by
    refine antitoneOn_Ici_of_hasDerivAt_nonpos hg_cont fun t ht ↦ ?_
    obtain ⟨d, hd, hle⟩ := hderiv t ht
    have hexp_d : HasDerivAt (fun s : ℝ ↦ Real.exp (r * (s - a)))
        (Real.exp (r * (t - a)) * r) t := by
      have hlin : HasDerivAt (fun s : ℝ ↦ r * (s - a)) r t := by
        simpa only [mul_one] using ((hasDerivAt_id' t).sub_const a).const_mul r
      exact hlin.exp
    refine ⟨Real.exp (r * (t - a)) * (r * (f t - c / r) + d), ?_, ?_⟩
    · convert hexp_d.mul (hd.sub_const (c / r)) using 1; ring
    · refine mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le ?_
      have hcr : r * (c / r) = c := mul_div_cancel₀ c hr.ne'
      linarith
  intro t ht
  have hgt := hg_anti t ht
  dsimp only [g] at hgt
  rw [sub_self, mul_zero, Real.exp_zero, one_mul] at hgt
  have hmul := mul_le_mul_of_nonneg_left hgt (Real.exp_pos (-r * (t - a))).le
  have hcancel : Real.exp (-r * (t - a)) * (Real.exp (r * (t - a)) * (f t - c / r)) =
      f t - c / r := by
    rw [← mul_assoc, ← Real.exp_add]
    have hzero : -r * (t - a) + r * (t - a) = 0 := by ring
    rw [hzero, Real.exp_zero, one_mul]
  linarith

private lemma tail_integral_tendsto_zero {f : ℝ → ℝ} (hf_int : Integrable f volume) :
    Tendsto (fun R : ℝ ↦ ∫ x in (Icc (-R) R)ᶜ, f x) atTop (𝓝 0) := by
  have hIcc_tendsto : Tendsto (fun R : ℝ ↦ ∫ x in Icc (-R) R, f x) atTop (𝓝 (∫ x : ℝ, f x)) := by
    have hcongr : (fun R : ℝ ↦ ∫ x in Icc (-R) R, f x) =
        fun R : ℝ ↦ ∫ x : ℝ, (Icc (-R) R).indicator f x := by
      ext R; exact (integral_indicator measurableSet_Icc).symm
    rw [hcongr]
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun x ↦ |f x|)
      (Filter.Eventually.of_forall fun R ↦
        hf_int.aestronglyMeasurable.indicator measurableSet_Icc)
      (Filter.Eventually.of_forall fun R ↦ Filter.Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs]
        by_cases hx : x ∈ Icc (-R) R
        · rw [indicator_of_mem hx]
        · rw [indicator_of_notMem hx, abs_zero]; exact abs_nonneg _)
      hf_int.abs (Filter.Eventually.of_forall fun x ↦ ?_)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop |x|] with R hR
    have hx : x ∈ Icc (-R) R := ⟨by linarith [neg_abs_le x], (le_abs_self x).trans hR⟩
    exact (indicator_of_mem hx f).symm
  have hcompl_eq : ∀ R : ℝ, ∫ x in (Icc (-R) R)ᶜ, f x = (∫ x : ℝ, f x) - ∫ x in Icc (-R) R, f x :=
    fun R ↦ by linarith [integral_add_compl (s := Icc (-R) R) measurableSet_Icc hf_int]
  simpa only [sub_self] using (tendsto_const_nhds.sub hIcc_tendsto).congr fun R ↦ (hcompl_eq R).symm

/-! ### Section 3: Eigenfunction projection conservation -/

/-- Eigenfunction projection conservation: for every classical solution `u` to
`∂_t u = ∂_x² u + (q - lam) u` and principal eigenpair `(lam, φ)`, the projection
`t ↦ ∫ φ(x) u(x, t) dx` is constant for `t ≥ 0`. -/
theorem IsClassicalParabolicSol1D.integral_mul_eq_init
    {q : ℝ → ℝ} {q_inf lam : ℝ} {φ u₀ : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hq_cont : Continuous q) (hq_top : Tendsto q atTop (𝓝 q_inf))
    (hq_bot : Tendsto q atBot (𝓝 q_inf)) (hlam : q_inf < lam)
    (hφ : IsPrincipalEigenpair1D q lam φ) (hu : IsClassicalParabolicSol1D q lam u₀ u) :
    ∀ t ≥ (0 : ℝ), ∫ x : ℝ, φ x * u x t = ∫ x : ℝ, φ x * u₀ x := by
  obtain ⟨φ', hφ'⟩ := hφ.ode
  obtain ⟨u_x, u_xx, u_t, u_xt, hder, hint, hdom⟩ := hu.derivs
  obtain ⟨Mφ_raw, hMφ_raw⟩ := hφ.bounded
  let Mφ : ℝ := max Mφ_raw 1
  have hMφ_pos : 0 < Mφ := zero_lt_one.trans_le (le_max_right _ _)
  have hφ_bdd : ∀ x : ℝ, |φ x| ≤ Mφ := fun x ↦ (hMφ_raw x).trans (le_max_left _ _)
  have hφ'_top := hφ.deriv_tendsto_atTop hq_cont hq_top hq_bot hlam hφ'
  have hφ'_bot := hφ.deriv_tendsto_atBot hq_cont hq_top hq_bot hlam hφ'
  let I : ℝ → ℝ := fun t ↦ ∫ x : ℝ, φ x * u x t
  have hI_cont : ContinuousOn I (Ici 0) := by
    refine continuousOn_integral_Ici_of_dominated
      (fun t ht ↦ hφ.continuous.aestronglyMeasurable.mul
        (continuous_iff_continuousAt.mpr fun x ↦ (hder x ht).1.continuousAt).aestronglyMeasurable)
      (fun t₀ ht₀ x ↦ continuousAt_const.mul (hder x ht₀).2.2.1.continuousAt)
      (fun t₀ ht₀ ↦ ?_)
    obtain ⟨δ, hδ, G, hG_int, hG⟩ := hdom t₀ ht₀
    refine ⟨δ, hδ, fun x ↦ Mφ * G x, hG_int.const_mul Mφ, fun s hs hst x ↦ ?_⟩
    rw [abs_mul]
    have hu_le : |u x s| ≤ G x := by
      have h1 := hG s hs hst x
      nlinarith [abs_nonneg (u_t x s), sq_nonneg (u x s), sq_nonneg (u_x x s),
        sq_nonneg (u_t x s), sq_nonneg (u_xt x s)]
    exact mul_le_mul (hφ_bdd x) hu_le (abs_nonneg _) hMφ_pos.le
  have hI_deriv : ∀ t > (0 : ℝ), HasDerivAt I 0 t := fun t ht ↦ by
    have ht_nn : 0 ≤ t := ht.le
    have hut_cont : Continuous (fun x : ℝ ↦ u_t x t) :=
      continuous_iff_continuousAt.mpr fun x ↦ (hder x ht_nn).2.2.2.2.1.continuousAt
    have hφu_int : Integrable (fun x : ℝ ↦ φ x * u x t) volume :=
      integrable_mul_of_bdd hφ.continuous.aestronglyMeasurable hφ_bdd (hint ht_nn).1
    have hI_d : HasDerivAt I (∫ x : ℝ, φ x * u_t x t) t := by
      refine hasDerivAt_integral_pos_of_dominated (fun s x ↦ φ x * u x s)
        (fun s x ↦ φ x * u_t x s) ht
        (fun s hs ↦ hφ.continuous.aestronglyMeasurable.mul
          (continuous_iff_continuousAt.mpr fun x ↦ (hder x hs).1.continuousAt).aestronglyMeasurable)
        hφu_int (hφ.continuous.mul hut_cont).aestronglyMeasurable
        (fun s hs x ↦ (hder x hs).2.2.1.const_mul (φ x)) ?_
      obtain ⟨δ, hδ, G, hG_int, hG⟩ := hdom t ht_nn
      refine ⟨δ, hδ, fun x ↦ Mφ * G x, hG_int.const_mul Mφ, fun s hs hst x ↦ ?_⟩
      rw [abs_mul]
      have hut_le : |u_t x s| ≤ G x := by
        have h1 := hG s hs hst x
        nlinarith [abs_nonneg (u x s), sq_nonneg (u x s), sq_nonneg (u_x x s),
          sq_nonneg (u_t x s), sq_nonneg (u_xt x s)]
      exact mul_le_mul (hφ_bdd x) hut_le (abs_nonneg _) hMφ_pos.le
    have hφut_int : Integrable (fun x : ℝ ↦ φ x * u_t x t) volume :=
      integrable_mul_of_sq_integrable hφ.continuous.aestronglyMeasurable
        hut_cont.aestronglyMeasurable hφ.sq_integrable (hint ht_nn).2.2.2.2.1
    have hu_van := tendsto_zero_of_sq_integrable_of_deriv_sq_integrable
      (fun x ↦ (hder x ht_nn).1) (hint ht_nn).2.1 (hint ht_nn).2.2.1
    have hux_van := tendsto_zero_of_sq_integrable_of_deriv_sq_integrable
      (fun x ↦ (hder x ht_nn).2.1) (hint ht_nn).2.2.1 (hint ht_nn).2.2.2.1
    have hwronsk_deriv : ∀ x : ℝ,
        HasDerivAt (fun ξ : ℝ ↦ φ ξ * u_x ξ t - φ' ξ * u ξ t) (φ x * u_t x t) x := fun x ↦ by
      have hd1 := ((hφ' x).1.mul (hder x ht_nn).2.1).sub ((hφ' x).2.mul (hder x ht_nn).1)
      convert hd1 using 1
      rw [(hder x ht_nn).2.2.2.2.2]; ring
    have hzero : ∫ x : ℝ, φ x * u_t x t = 0 := by
      have hftc := MeasureTheory.integral_of_hasDerivAt_of_tendsto hwronsk_deriv hφut_int
        (by simpa only [mul_zero, sub_zero] using
          (hφ.tendsto_atBot.mul hux_van.2).sub (hφ'_bot.mul hu_van.2))
        (by simpa only [mul_zero, sub_zero] using
          (hφ.tendsto_atTop.mul hux_van.1).sub (hφ'_top.mul hu_van.1))
      linarith
    rwa [hzero] at hI_d
  intro t ht
  have heq := is_const_on_Ici_of_deriv_zero hI_cont hI_deriv t ht
  simpa only [I, hu.init] using heq

/-! ### Section 4: Exponential `L²` convergence and uniqueness -/

/-- Exponential `L²(ℝ)` convergence to `K φ` with `K = (∫ φ u₀) / (∫ φ²)`: there exists a spectral
gap rate `γ > 0` such that `‖u(·, t) - K φ‖_{L²}² ≤ exp(-2 γ t) ‖u₀ - K φ‖_{L²}²` for all `t ≥ 0`.
-/
theorem IsClassicalParabolicSol1D.L2_exp_decay
    {q : ℝ → ℝ} {q_inf lam : ℝ} {φ u₀ : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hq_cont : Continuous q) (hq_top : Tendsto q atTop (𝓝 q_inf))
    (hq_bot : Tendsto q atBot (𝓝 q_inf)) (hlam : q_inf < lam)
    (hφ : IsPrincipalEigenpair1D q lam φ) (hu : IsClassicalParabolicSol1D q lam u₀ u) :
    ∃ γ > 0, ∀ t ≥ (0 : ℝ),
      ∫ x : ℝ, (u x t - ((∫ y : ℝ, φ y * u₀ y) / (∫ y : ℝ, φ y ^ 2)) * φ x) ^ 2 ≤
        Real.exp (-2 * γ * t) *
          ∫ x : ℝ, (u₀ x - ((∫ y : ℝ, φ y * u₀ y) / (∫ y : ℝ, φ y ^ 2)) * φ x) ^ 2 := by
  obtain ⟨φ', hφ'⟩ := hφ.ode
  obtain ⟨u_x, u_xx, u_t, u_xt, hder, hint, hdom⟩ := hu.derivs
  obtain ⟨Mq, _, hq_bdd_raw⟩ := exists_abs_le_of_continuous_tendsto
    (hq_cont.sub continuous_const) (hq_top.sub_const lam) (hq_bot.sub_const lam)
  have hq_bdd : ∀ x : ℝ, |q x - lam| ≤ Mq := hq_bdd_raw
  obtain ⟨γ, hγ_pos, hgap⟩ :=
    exists_spectralGap_of_isPrincipalEigenpair1D hq_cont hq_top hq_bot hlam hφ
  have hφ'_top := hφ.deriv_tendsto_atTop hq_cont hq_top hq_bot hlam hφ'
  have hφ'_bot := hφ.deriv_tendsto_atBot hq_cont hq_top hq_bot hlam hφ'
  have hφ'_sq := hφ.deriv_sq_integrable hq_cont hq_top hq_bot hlam hφ'
  have hφ'_cont : Continuous φ' :=
    continuous_iff_continuousAt.mpr fun x ↦ (hφ' x).2.continuousAt
  let K : ℝ := (∫ y : ℝ, φ y * u₀ y) / (∫ y : ℝ, φ y ^ 2)
  let w : ℝ → ℝ → ℝ := fun x t ↦ u x t - K * φ x
  let w_x : ℝ → ℝ → ℝ := fun x t ↦ u_x x t - K * φ' x
  let w_xx : ℝ → ℝ → ℝ := fun x t ↦ u_xx x t - K * (-φ x * (q x - lam))
  have hw_sq_int : ∀ t ≥ (0 : ℝ), Integrable (fun x : ℝ ↦ w x t ^ 2) volume := fun t ht ↦
    integrable_sub_mul_sq K
      (continuous_iff_continuousAt.mpr fun x ↦ (hder x ht).1.continuousAt).aestronglyMeasurable
      hφ.continuous.aestronglyMeasurable (hint ht).2.1 hφ.sq_integrable
  have hwx_sq_int : ∀ t ≥ (0 : ℝ), Integrable (fun x : ℝ ↦ w_x x t ^ 2) volume := fun t ht ↦
    integrable_sub_mul_sq K
      (continuous_iff_continuousAt.mpr fun x ↦ (hder x ht).2.1.continuousAt).aestronglyMeasurable
      hφ'_cont.aestronglyMeasurable (hint ht).2.2.1 hφ'_sq
  have hw_orth : ∀ t ≥ (0 : ℝ), ∫ x : ℝ, φ x * w x t = 0 := fun t ht ↦ by
    have hproj := hu.integral_mul_eq_init hq_cont hq_top hq_bot hlam hφ t ht
    have hφu_int : Integrable (fun x : ℝ ↦ φ x * u x t) volume :=
      integrable_mul_of_sq_integrable hφ.continuous.aestronglyMeasurable
        (continuous_iff_continuousAt.mpr fun x ↦ (hder x ht).1.continuousAt).aestronglyMeasurable
        hφ.sq_integrable (hint ht).2.1
    have h1 : (fun x : ℝ ↦ φ x * w x t) = fun x : ℝ ↦ φ x * u x t - K * φ x ^ 2 := by
      ext x; dsimp only [w]; ring
    rw [h1, integral_sub hφu_int (hφ.sq_integrable.const_mul K), integral_const_mul, hproj]
    dsimp only [K]
    rw [div_mul_cancel₀ _ hφ.integral_sq_pos.ne', sub_self]
  let E : ℝ → ℝ := fun t ↦ ∫ x : ℝ, w x t ^ 2
  have hE_cont : ContinuousOn E (Ici 0) := by
    refine continuousOn_integral_Ici_of_dominated
      (fun t ht ↦ (hw_sq_int t ht).aestronglyMeasurable)
      (fun t₀ ht₀ x ↦ (((hder x ht₀).2.2.1.continuousAt).sub continuousAt_const).pow 2)
      (fun t₀ ht₀ ↦ ?_)
    obtain ⟨δ, hδ, G, hG_int, hG⟩ := hdom t₀ ht₀
    refine ⟨δ, hδ, fun x ↦ 2 * G x + 2 * K ^ 2 * φ x ^ 2,
      (hG_int.const_mul 2).add (hφ.sq_integrable.const_mul (2 * K ^ 2)), fun s hs hst x ↦ ?_⟩
    rw [abs_of_nonneg (sq_nonneg _)]
    have hu2 : u x s ^ 2 ≤ G x := by
      have h1 := hG s hs hst x
      nlinarith [abs_nonneg (u x s), abs_nonneg (u_t x s), sq_nonneg (u_x x s),
        sq_nonneg (u_t x s), sq_nonneg (u_xt x s)]
    change (u x s - K * φ x) ^ 2 ≤ 2 * G x + 2 * K ^ 2 * φ x ^ 2
    nlinarith [sq_nonneg (u x s + K * φ x)]
  have hE_deriv : ∀ t > (0 : ℝ), ∃ d : ℝ, HasDerivAt E d t ∧ d ≤ -(2 * γ) * E t + 0 :=
    fun t ht ↦ by
    have ht_nn : 0 ≤ t := ht.le
    have hw_cont : Continuous (fun x : ℝ ↦ w x t) :=
      (continuous_iff_continuousAt.mpr fun x ↦ (hder x ht_nn).1.continuousAt).sub
        (continuous_const.mul hφ.continuous)
    have hut_cont : Continuous (fun x : ℝ ↦ u_t x t) :=
      continuous_iff_continuousAt.mpr fun x ↦ (hder x ht_nn).2.2.2.2.1.continuousAt
    have hE_d : HasDerivAt E (∫ x : ℝ, 2 * w x t * u_t x t) t := by
      refine hasDerivAt_integral_pos_of_dominated (fun s x ↦ w x s ^ 2)
        (fun s x ↦ 2 * w x s * u_t x s) ht
        (fun s hs ↦ (hw_sq_int s hs).aestronglyMeasurable) (hw_sq_int t ht_nn)
        ((continuous_const.mul hw_cont).mul hut_cont).aestronglyMeasurable
        (fun s hs x ↦ by
          have hd := ((hder x hs).2.2.1.sub_const (K * φ x)).pow 2
          convert hd using 1; dsimp only [w]; ring) ?_
      obtain ⟨δ, hδ, G, hG_int, hG⟩ := hdom t ht_nn
      refine ⟨δ, hδ, fun x ↦ 2 * G x + 2 * K ^ 2 * φ x ^ 2,
        (hG_int.const_mul 2).add (hφ.sq_integrable.const_mul (2 * K ^ 2)), fun s hs hst x ↦ ?_⟩
      have hG1 : u x s ^ 2 + u_t x s ^ 2 ≤ G x := by
        have h1 := hG s hs hst x
        nlinarith [abs_nonneg (u x s), abs_nonneg (u_t x s), sq_nonneg (u_x x s),
          sq_nonneg (u_xt x s)]
      have h2w : |2 * w x s * u_t x s| ≤ w x s ^ 2 + u_t x s ^ 2 := by
        have h1 : 0 ≤ (|w x s| - |u_t x s|) ^ 2 := sq_nonneg _
        rw [sub_sq, sq_abs, sq_abs] at h1
        have h2 : |2 * w x s * u_t x s| = 2 * |w x s| * |u_t x s| := by
          rw [abs_mul, abs_mul, abs_of_pos two_pos]
        linarith
      have hw2 : w x s ^ 2 ≤ 2 * u x s ^ 2 + 2 * K ^ 2 * φ x ^ 2 := by
        dsimp only [w]; nlinarith [sq_nonneg (u x s + K * φ x)]
      nlinarith [sq_nonneg (u_t x s)]
    have hw_der : ∀ x : ℝ, HasDerivAt (fun ξ : ℝ ↦ w ξ t) (w_x x t) x := fun x ↦
      (hder x ht_nn).1.sub ((hφ' x).1.const_mul K)
    have hwx_der : ∀ x : ℝ, HasDerivAt (fun ξ : ℝ ↦ w_x ξ t) (w_xx x t) x := fun x ↦
      (hder x ht_nn).2.1.sub ((hφ' x).2.const_mul K)
    have hu_van := tendsto_zero_of_sq_integrable_of_deriv_sq_integrable
      (fun x ↦ (hder x ht_nn).1) (hint ht_nn).2.1 (hint ht_nn).2.2.1
    have hux_van := tendsto_zero_of_sq_integrable_of_deriv_sq_integrable
      (fun x ↦ (hder x ht_nn).2.1) (hint ht_nn).2.2.1 (hint ht_nn).2.2.2.1
    have hw_top : Tendsto (fun ξ : ℝ ↦ w ξ t) atTop (𝓝 0) := by
      simpa only [mul_zero, sub_zero] using hu_van.1.sub (hφ.tendsto_atTop.const_mul K)
    have hw_bot : Tendsto (fun ξ : ℝ ↦ w ξ t) atBot (𝓝 0) := by
      simpa only [mul_zero, sub_zero] using hu_van.2.sub (hφ.tendsto_atBot.const_mul K)
    have hwx_top : Tendsto (fun ξ : ℝ ↦ w_x ξ t) atTop (𝓝 0) := by
      simpa only [mul_zero, sub_zero] using hux_van.1.sub (hφ'_top.const_mul K)
    have hwx_bot : Tendsto (fun ξ : ℝ ↦ w_x ξ t) atBot (𝓝 0) := by
      simpa only [mul_zero, sub_zero] using hux_van.2.sub (hφ'_bot.const_mul K)
    have hwut_int : Integrable (fun x : ℝ ↦ w x t * u_t x t) volume :=
      integrable_mul_of_sq_integrable hw_cont.aestronglyMeasurable
        hut_cont.aestronglyMeasurable (hw_sq_int t ht_nn) (hint ht_nn).2.2.2.2.1
    have hqw2_int : Integrable (fun x : ℝ ↦ (q x - lam) * w x t ^ 2) volume :=
      integrable_mul_of_bdd (hq_cont.sub continuous_const).aestronglyMeasurable hq_bdd
        (hw_sq_int t ht_nn)
    have hquad_int : Integrable (fun x : ℝ ↦ w_x x t ^ 2 - (q x - lam) * w x t ^ 2) volume :=
      (hwx_sq_int t ht_nn).sub hqw2_int
    have hibp_deriv : ∀ x : ℝ, HasDerivAt (fun ξ : ℝ ↦ w ξ t * w_x ξ t)
        (w x t * u_t x t + (w_x x t ^ 2 - (q x - lam) * w x t ^ 2)) x := fun x ↦ by
      have hd := (hw_der x).mul (hwx_der x)
      convert hd using 1
      dsimp only [w, w_x, w_xx]
      rw [(hder x ht_nn).2.2.2.2.2]; ring
    have hibp := MeasureTheory.integral_of_hasDerivAt_of_tendsto hibp_deriv
      (hwut_int.add hquad_int)
      (by simpa only [mul_zero] using hw_bot.mul hwx_bot)
      (by simpa only [mul_zero] using hw_top.mul hwx_top)
    rw [integral_add hwut_int hquad_int, sub_self] at hibp
    have hgap_t := hgap (fun x ↦ w x t) (fun x ↦ w_x x t) hw_der (hw_sq_int t ht_nn)
      (hwx_sq_int t ht_nn) (hw_orth t ht_nn)
    have h2eq : ∫ x : ℝ, 2 * w x t * u_t x t = 2 * ∫ x : ℝ, w x t * u_t x t := by
      have hmul : (fun x : ℝ ↦ 2 * w x t * u_t x t) = fun x : ℝ ↦ 2 * (w x t * u_t x t) := by
        ext x; ring
      rw [hmul, integral_const_mul]
    refine ⟨∫ x : ℝ, 2 * w x t * u_t x t, hE_d, ?_⟩
    dsimp only [E]
    linarith
  refine ⟨γ, hγ_pos, fun t ht ↦ ?_⟩
  have hgron := exp_gronwall_le (mul_pos two_pos hγ_pos) hE_cont hE_deriv t ht
  simp only [zero_div, sub_zero, zero_add] at hgron
  have hE0 : E 0 = ∫ x : ℝ, (u₀ x - K * φ x) ^ 2 := by
    dsimp only [E, w]; simp only [hu.init]
  have hexp_eq : -(2 * γ) * t = -2 * γ * t := by ring
  rw [hexp_eq, hE0] at hgron
  exact hgron

/-- Uniqueness for eigenfunction initial data: if `u₀ = K φ`, then `u(x, t) = K φ(x)` for all
`t ≥ 0` and `x ∈ ℝ`. -/
theorem IsClassicalParabolicSol1D.eq_const_mul_of_init_eq
    {q : ℝ → ℝ} {q_inf lam : ℝ} {φ u₀ : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hq_cont : Continuous q) (hq_top : Tendsto q atTop (𝓝 q_inf))
    (hq_bot : Tendsto q atBot (𝓝 q_inf)) (hlam : q_inf < lam)
    (hφ : IsPrincipalEigenpair1D q lam φ) (hu : IsClassicalParabolicSol1D q lam u₀ u)
    {K : ℝ} (hinit : ∀ x : ℝ, u₀ x = K * φ x) :
    ∀ t ≥ (0 : ℝ), ∀ x : ℝ, u x t = K * φ x := by
  obtain ⟨u_x, u_xx, u_t, u_xt, hder, hint, _⟩ := hu.derivs
  obtain ⟨γ, _, hdecay⟩ := hu.L2_exp_decay hq_cont hq_top hq_bot hlam hφ
  have hK_eq : (∫ y : ℝ, φ y * u₀ y) / (∫ y : ℝ, φ y ^ 2) = K := by
    have h1 : (fun y : ℝ ↦ φ y * u₀ y) = fun y : ℝ ↦ K * φ y ^ 2 := by
      ext y; rw [hinit y]; ring
    rw [h1, integral_const_mul, mul_div_cancel_right₀ _ hφ.integral_sq_pos.ne']
  intro t ht
  have hle := hdecay t ht
  rw [hK_eq] at hle
  have hinit_zero : ∫ x : ℝ, (u₀ x - K * φ x) ^ 2 = 0 := by
    simp only [hinit, sub_self, zero_pow two_ne_zero, integral_zero]
  rw [hinit_zero, mul_zero] at hle
  have hsq_int : Integrable (fun x : ℝ ↦ (u x t - K * φ x) ^ 2) volume :=
    integrable_sub_mul_sq K
      (continuous_iff_continuousAt.mpr fun x ↦ (hder x ht).1.continuousAt).aestronglyMeasurable
      hφ.continuous.aestronglyMeasurable (hint ht).2.1 hφ.sq_integrable
  have hint_zero : ∫ x : ℝ, (u x t - K * φ x) ^ 2 = 0 :=
    le_antisymm hle (integral_nonneg fun _ ↦ sq_nonneg _)
  have hae : (fun x : ℝ ↦ (u x t - K * φ x) ^ 2) =ᵐ[volume] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hsq_int).mp hint_zero
  have hcont : Continuous (fun x : ℝ ↦ (u x t - K * φ x) ^ 2) :=
    ((continuous_iff_continuousAt.mpr fun x ↦ (hder x ht).1.continuousAt).sub
      (continuous_const.mul hφ.continuous)).pow 2
  have hzero_fun : (fun x : ℝ ↦ (u x t - K * φ x) ^ 2) = 0 :=
    (hcont.ae_eq_iff_eq volume continuous_const).mp hae
  intro x
  have hx : (u x t - K * φ x) ^ 2 = 0 := congr_fun hzero_fun x
  linarith [sq_eq_zero_iff.mp hx]

/-! ### Section 5: Energy monotonicity and exponential uniform convergence -/

/-- Exponential uniform `L^∞(ℝ)` convergence to `K φ` with `K = (∫ φ u₀) / (∫ φ²)`: there exist
constants `C ≥ 0` and `μ > 0` such that `|u(x, t) - K φ(x)| ≤ C exp(-μ t)` for all `t ≥ 0` and
all `x ∈ ℝ`. -/
theorem IsClassicalParabolicSol1D.tendsto_uniform
    {q : ℝ → ℝ} {q_inf lam : ℝ} {φ u₀ : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hq_cont : Continuous q) (hq_top : Tendsto q atTop (𝓝 q_inf))
    (hq_bot : Tendsto q atBot (𝓝 q_inf)) (hlam : q_inf < lam)
    (hφ : IsPrincipalEigenpair1D q lam φ) (hu : IsClassicalParabolicSol1D q lam u₀ u) :
    ∃ C ≥ (0 : ℝ), ∃ μ > (0 : ℝ), ∀ t ≥ (0 : ℝ), ∀ x : ℝ,
      |u x t - ((∫ y : ℝ, φ y * u₀ y) / (∫ y : ℝ, φ y ^ 2)) * φ x| ≤ C * Real.exp (-μ * t) := by
  obtain ⟨φ', hφ'⟩ := hφ.ode
  obtain ⟨u_x, u_xx, u_t, u_xt, hder, hint, hdom⟩ := hu.derivs
  obtain ⟨Mq, hMq_pos, hq_bdd_raw⟩ := exists_abs_le_of_continuous_tendsto
    (hq_cont.sub continuous_const) (hq_top.sub_const lam) (hq_bot.sub_const lam)
  have hq_bdd : ∀ x : ℝ, |q x - lam| ≤ Mq := hq_bdd_raw
  obtain ⟨γ, hγ_pos, hL2⟩ := hu.L2_exp_decay hq_cont hq_top hq_bot hlam hφ
  have hφ'_top := hφ.deriv_tendsto_atTop hq_cont hq_top hq_bot hlam hφ'
  have hφ'_bot := hφ.deriv_tendsto_atBot hq_cont hq_top hq_bot hlam hφ'
  have hφ'_sq := hφ.deriv_sq_integrable hq_cont hq_top hq_bot hlam hφ'
  have hφ'_cont : Continuous φ' :=
    continuous_iff_continuousAt.mpr fun x ↦ (hφ' x).2.continuousAt
  let K : ℝ := (∫ y : ℝ, φ y * u₀ y) / (∫ y : ℝ, φ y ^ 2)
  let w : ℝ → ℝ → ℝ := fun x t ↦ u x t - K * φ x
  let w_x : ℝ → ℝ → ℝ := fun x t ↦ u_x x t - K * φ' x
  let w_xx : ℝ → ℝ → ℝ := fun x t ↦ u_xx x t - K * (-φ x * (q x - lam))
  have hw_sq_int : ∀ t ≥ (0 : ℝ), Integrable (fun x : ℝ ↦ w x t ^ 2) volume := fun t ht ↦
    integrable_sub_mul_sq K
      (continuous_iff_continuousAt.mpr fun x ↦ (hder x ht).1.continuousAt).aestronglyMeasurable
      hφ.continuous.aestronglyMeasurable (hint ht).2.1 hφ.sq_integrable
  have hwx_sq_int : ∀ t ≥ (0 : ℝ), Integrable (fun x : ℝ ↦ w_x x t ^ 2) volume := fun t ht ↦
    integrable_sub_mul_sq K
      (continuous_iff_continuousAt.mpr fun x ↦ (hder x ht).2.1.continuousAt).aestronglyMeasurable
      hφ'_cont.aestronglyMeasurable (hint ht).2.2.1 hφ'_sq
  have hqw2_int : ∀ t ≥ (0 : ℝ), Integrable (fun x : ℝ ↦ (q x - lam) * w x t ^ 2) volume :=
    fun t ht ↦ integrable_mul_of_bdd (hq_cont.sub continuous_const).aestronglyMeasurable hq_bdd
      (hw_sq_int t ht)
  let Q : ℝ → ℝ := fun t ↦ ∫ x : ℝ, (w_x x t ^ 2 - (q x - lam) * w x t ^ 2)
  have hQ_cont : ContinuousOn Q (Ici 0) := by
    refine continuousOn_integral_Ici_of_dominated
      (fun t ht ↦ ((hwx_sq_int t ht).sub (hqw2_int t ht)).aestronglyMeasurable)
      (fun t₀ ht₀ x ↦ (((hder x ht₀).2.2.2.1.continuousAt.sub continuousAt_const).pow 2).sub
        (continuousAt_const.mul (((hder x ht₀).2.2.1.continuousAt.sub continuousAt_const).pow 2)))
      (fun t₀ ht₀ ↦ ?_)
    obtain ⟨δ, hδ, G, hG_int, hG⟩ := hdom t₀ ht₀
    refine ⟨δ, hδ,
      fun x ↦ (2 + 2 * Mq) * G x + 2 * K ^ 2 * φ' x ^ 2 + 2 * Mq * K ^ 2 * φ x ^ 2,
      ((hG_int.const_mul (2 + 2 * Mq)).add (hφ'_sq.const_mul (2 * K ^ 2))).add
        (hφ.sq_integrable.const_mul (2 * Mq * K ^ 2)),
      fun s hs hst x ↦ ?_⟩
    have hG1 : u x s ^ 2 + u_x x s ^ 2 ≤ G x := by
      have h1 := hG s hs hst x
      nlinarith [abs_nonneg (u x s), abs_nonneg (u_t x s), sq_nonneg (u_t x s),
        sq_nonneg (u_xt x s)]
    have h1 : |w_x x s ^ 2 - (q x - lam) * w x s ^ 2| ≤ w_x x s ^ 2 + Mq * w x s ^ 2 := by
      calc |w_x x s ^ 2 - (q x - lam) * w x s ^ 2|
          ≤ |w_x x s ^ 2| + |(q x - lam) * w x s ^ 2| := abs_sub _ _
        _ = w_x x s ^ 2 + |q x - lam| * w x s ^ 2 := by
          rw [abs_of_nonneg (sq_nonneg (w_x x s)), abs_mul, abs_of_nonneg (sq_nonneg (w x s))]
        _ ≤ w_x x s ^ 2 + Mq * w x s ^ 2 := by
          linarith [mul_le_mul_of_nonneg_right (hq_bdd x) (sq_nonneg (w x s))]
    have hw2 : w x s ^ 2 ≤ 2 * u x s ^ 2 + 2 * K ^ 2 * φ x ^ 2 := by
      dsimp only [w]; nlinarith [sq_nonneg (u x s + K * φ x)]
    have hwx2 : w_x x s ^ 2 ≤ 2 * u_x x s ^ 2 + 2 * K ^ 2 * φ' x ^ 2 := by
      dsimp only [w_x]; nlinarith [sq_nonneg (u_x x s + K * φ' x)]
    nlinarith [sq_nonneg (u x s), sq_nonneg (u_x x s)]
  have hQ_deriv : ∀ t > (0 : ℝ), ∃ d : ℝ, HasDerivAt Q d t ∧ d ≤ 0 := fun t ht ↦ by
    have ht_nn : 0 ≤ t := ht.le
    have hw_cont : Continuous (fun x : ℝ ↦ w x t) :=
      (continuous_iff_continuousAt.mpr fun x ↦ (hder x ht_nn).1.continuousAt).sub
        (continuous_const.mul hφ.continuous)
    have hwx_cont : Continuous (fun x : ℝ ↦ w_x x t) :=
      (continuous_iff_continuousAt.mpr fun x ↦ (hder x ht_nn).2.1.continuousAt).sub
        (continuous_const.mul hφ'_cont)
    have hut_cont : Continuous (fun x : ℝ ↦ u_t x t) :=
      continuous_iff_continuousAt.mpr fun x ↦ (hder x ht_nn).2.2.2.2.1.continuousAt
    have huxt_meas : AEStronglyMeasurable (fun x : ℝ ↦ u_xt x t) volume :=
      (measurable_of_hasDerivAt fun x ↦ (hder x ht_nn).2.2.2.2.1).aestronglyMeasurable
    have hQ'_meas : AEStronglyMeasurable
        (fun x : ℝ ↦ 2 * w_x x t * u_xt x t - 2 * (q x - lam) * w x t * u_t x t) volume :=
      ((continuous_const.mul hwx_cont).aestronglyMeasurable.mul huxt_meas).sub
        ((((continuous_const.mul (hq_cont.sub continuous_const)).mul hw_cont).mul
          hut_cont).aestronglyMeasurable)
    have hQ_d : HasDerivAt Q
        (∫ x : ℝ, (2 * w_x x t * u_xt x t - 2 * (q x - lam) * w x t * u_t x t)) t := by
      refine hasDerivAt_integral_pos_of_dominated
        (fun s x ↦ w_x x s ^ 2 - (q x - lam) * w x s ^ 2)
        (fun s x ↦ 2 * w_x x s * u_xt x s - 2 * (q x - lam) * w x s * u_t x s) ht
        (fun s hs ↦ ((hwx_sq_int s hs).sub (hqw2_int s hs)).aestronglyMeasurable)
        ((hwx_sq_int t ht_nn).sub (hqw2_int t ht_nn)) hQ'_meas
        (fun s hs x ↦ by
          have hd1 := ((hder x hs).2.2.2.1.sub_const (K * φ' x)).pow 2
          have hd2 := (((hder x hs).2.2.1.sub_const (K * φ x)).pow 2).const_mul (q x - lam)
          convert hd1.sub hd2 using 1; dsimp only [w, w_x]; ring) ?_
      obtain ⟨δ, hδ, G, hG_int, hG⟩ := hdom t ht_nn
      refine ⟨δ, hδ,
        fun x ↦ (2 + 2 * Mq) * G x + 2 * K ^ 2 * φ' x ^ 2 + 2 * Mq * K ^ 2 * φ x ^ 2,
        ((hG_int.const_mul (2 + 2 * Mq)).add (hφ'_sq.const_mul (2 * K ^ 2))).add
          (hφ.sq_integrable.const_mul (2 * Mq * K ^ 2)),
        fun s hs hst x ↦ ?_⟩
      have hG1 : u x s ^ 2 + u_x x s ^ 2 + u_t x s ^ 2 + u_xt x s ^ 2 ≤ G x := by
        have h1 := hG s hs hst x
        nlinarith [abs_nonneg (u x s), abs_nonneg (u_t x s)]
      have h1 : |2 * w_x x s * u_xt x s| ≤ w_x x s ^ 2 + u_xt x s ^ 2 := by
        have ha : 0 ≤ (|w_x x s| - |u_xt x s|) ^ 2 := sq_nonneg _
        rw [sub_sq, sq_abs, sq_abs] at ha
        have hb : |2 * w_x x s * u_xt x s| = 2 * |w_x x s| * |u_xt x s| := by
          rw [abs_mul, abs_mul, abs_of_pos two_pos]
        linarith
      have h2 : |2 * (q x - lam) * w x s * u_t x s| ≤ Mq * (w x s ^ 2 + u_t x s ^ 2) := by
        have ha : 0 ≤ (|w x s| - |u_t x s|) ^ 2 := sq_nonneg _
        rw [sub_sq, sq_abs, sq_abs] at ha
        have hb : |2 * (q x - lam) * w x s * u_t x s| =
            |q x - lam| * (2 * |w x s| * |u_t x s|) := by
          rw [abs_mul, abs_mul, abs_mul, abs_of_pos two_pos]; ring
        rw [hb]
        exact mul_le_mul (hq_bdd x) (by linarith) (by positivity) hMq_pos.le
      have hw2 : w x s ^ 2 ≤ 2 * u x s ^ 2 + 2 * K ^ 2 * φ x ^ 2 := by
        dsimp only [w]; nlinarith [sq_nonneg (u x s + K * φ x)]
      have hwx2 : w_x x s ^ 2 ≤ 2 * u_x x s ^ 2 + 2 * K ^ 2 * φ' x ^ 2 := by
        dsimp only [w_x]; nlinarith [sq_nonneg (u_x x s + K * φ' x)]
      have htri : |2 * w_x x s * u_xt x s - 2 * (q x - lam) * w x s * u_t x s| ≤
          |2 * w_x x s * u_xt x s| + |2 * (q x - lam) * w x s * u_t x s| := abs_sub _ _
      nlinarith [sq_nonneg (u x s), sq_nonneg (u_x x s), sq_nonneg (u_t x s), sq_nonneg (u_xt x s)]
    have hux_van := tendsto_zero_of_sq_integrable_of_deriv_sq_integrable
      (fun x ↦ (hder x ht_nn).2.1) (hint ht_nn).2.2.1 (hint ht_nn).2.2.2.1
    have hut_van := tendsto_zero_of_sq_integrable_of_deriv_sq_integrable
      (fun x ↦ (hder x ht_nn).2.2.2.2.1) (hint ht_nn).2.2.2.2.1 (hint ht_nn).2.2.2.2.2
    have hwx_top : Tendsto (fun ξ : ℝ ↦ w_x ξ t) atTop (𝓝 0) := by
      simpa only [mul_zero, sub_zero] using hux_van.1.sub (hφ'_top.const_mul K)
    have hwx_bot : Tendsto (fun ξ : ℝ ↦ w_x ξ t) atBot (𝓝 0) := by
      simpa only [mul_zero, sub_zero] using hux_van.2.sub (hφ'_bot.const_mul K)
    have hwx_der : ∀ x : ℝ, HasDerivAt (fun ξ : ℝ ↦ w_x ξ t) (w_xx x t) x := fun x ↦
      (hder x ht_nn).2.1.sub ((hφ' x).2.const_mul K)
    have h1_int : Integrable (fun x : ℝ ↦ w_x x t * u_xt x t) volume :=
      integrable_mul_of_sq_integrable hwx_cont.aestronglyMeasurable huxt_meas
        (hwx_sq_int t ht_nn) (hint ht_nn).2.2.2.2.2
    have h2_int : Integrable (fun x : ℝ ↦ (q x - lam) * w x t * u_t x t) volume := by
      have hwut := integrable_mul_of_sq_integrable hw_cont.aestronglyMeasurable
        hut_cont.aestronglyMeasurable (hw_sq_int t ht_nn) (hint ht_nn).2.2.2.2.1
      have h3 := integrable_mul_of_bdd (hq_cont.sub continuous_const).aestronglyMeasurable
        hq_bdd hwut
      exact h3.congr (Filter.Eventually.of_forall fun x ↦ by
        dsimp only [Pi.sub_apply]; ring)
    have hdiff_int : Integrable
        (fun x : ℝ ↦ w_x x t * u_xt x t - (q x - lam) * w x t * u_t x t) volume :=
      h1_int.sub h2_int
    have hibp_deriv : ∀ x : ℝ, HasDerivAt (fun ξ : ℝ ↦ w_x ξ t * u_t ξ t)
        ((w_x x t * u_xt x t - (q x - lam) * w x t * u_t x t) + u_t x t ^ 2) x := fun x ↦ by
      have hd := (hwx_der x).mul (hder x ht_nn).2.2.2.2.1
      convert hd using 1
      dsimp only [w, w_x, w_xx]
      rw [(hder x ht_nn).2.2.2.2.2]; ring
    have hibp := MeasureTheory.integral_of_hasDerivAt_of_tendsto hibp_deriv
      (hdiff_int.add (hint ht_nn).2.2.2.2.1)
      (by simpa only [mul_zero] using hwx_bot.mul hut_van.2)
      (by simpa only [mul_zero] using hwx_top.mul hut_van.1)
    rw [integral_add hdiff_int (hint ht_nn).2.2.2.2.1, sub_self] at hibp
    have h2eq : ∫ x : ℝ, (2 * w_x x t * u_xt x t - 2 * (q x - lam) * w x t * u_t x t) =
        2 * ∫ x : ℝ, (w_x x t * u_xt x t - (q x - lam) * w x t * u_t x t) := by
      have hmul : (fun x : ℝ ↦ 2 * w_x x t * u_xt x t - 2 * (q x - lam) * w x t * u_t x t) =
          fun x : ℝ ↦ 2 * (w_x x t * u_xt x t - (q x - lam) * w x t * u_t x t) := by
        ext x; ring
      rw [hmul, integral_const_mul]
    have hut2_nn : 0 ≤ ∫ x : ℝ, u_t x t ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
    refine ⟨∫ x : ℝ, (2 * w_x x t * u_xt x t - 2 * (q x - lam) * w x t * u_t x t), hQ_d, ?_⟩
    linarith
  have hQ_le : ∀ t ≥ (0 : ℝ), Q t ≤ Q 0 := antitoneOn_Ici_of_hasDerivAt_nonpos hQ_cont hQ_deriv
  let E₀ : ℝ := ∫ x : ℝ, (u₀ x - K * φ x) ^ 2
  have hE₀_nn : 0 ≤ E₀ := integral_nonneg fun _ ↦ sq_nonneg _
  let C_grad : ℝ := max (Q 0 + Mq * E₀) 0
  have hCgrad_nn : 0 ≤ C_grad := le_max_right _ _
  let C : ℝ := Real.sqrt (2 * Real.sqrt C_grad * Real.sqrt E₀)
  refine ⟨C, Real.sqrt_nonneg _, γ / 2, half_pos hγ_pos, fun t ht x ↦ ?_⟩
  have hEt_le : ∫ y : ℝ, w y t ^ 2 ≤ Real.exp (-2 * γ * t) * E₀ := hL2 t ht
  have hexp_le1 : Real.exp (-2 * γ * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hEt_le0 : ∫ y : ℝ, w y t ^ 2 ≤ E₀ := hEt_le.trans (by nlinarith)
  have hgrad_le : ∫ y : ℝ, w_x y t ^ 2 ≤ C_grad := by
    have hsplit : Q t = (∫ y : ℝ, w_x y t ^ 2) - ∫ y : ℝ, (q y - lam) * w y t ^ 2 :=
      integral_sub (hwx_sq_int t ht) (hqw2_int t ht)
    have hqw_le : ∫ y : ℝ, (q y - lam) * w y t ^ 2 ≤ Mq * ∫ y : ℝ, w y t ^ 2 := by
      rw [← integral_const_mul]
      exact integral_mono (hqw2_int t ht) ((hw_sq_int t ht).const_mul Mq) fun y ↦
        mul_le_mul_of_nonneg_right ((le_abs_self _).trans (hq_bdd y)) (sq_nonneg _)
    have h1 : ∫ y : ℝ, w_x y t ^ 2 ≤ Q 0 + Mq * E₀ := by
      linarith [hQ_le t ht, mul_le_mul_of_nonneg_left hEt_le0 hMq_pos.le]
    exact h1.trans (le_max_left _ _)
  have hagmon := sq_le_two_mul_sqrt_integral_sq_mul_sqrt_integral_deriv_sq
    (w := fun y ↦ w y t) (w' := fun y ↦ w_x y t)
    (fun y ↦ (hder y ht).1.sub ((hφ' y).1.const_mul K)) (hw_sq_int t ht) (hwx_sq_int t ht) x
  have hsqrt_E : Real.sqrt (∫ y : ℝ, w y t ^ 2) ≤ Real.exp (-γ * t) * Real.sqrt E₀ := by
    calc Real.sqrt (∫ y : ℝ, w y t ^ 2)
        ≤ Real.sqrt (Real.exp (-2 * γ * t) * E₀) := Real.sqrt_le_sqrt hEt_le
      _ = Real.sqrt (Real.exp (-2 * γ * t)) * Real.sqrt E₀ :=
        Real.sqrt_mul (Real.exp_pos _).le E₀
      _ = Real.exp (-γ * t) * Real.sqrt E₀ := by
        congr 1
        have hsq : Real.exp (-γ * t) ^ 2 = Real.exp (-2 * γ * t) := by
          rw [sq, ← Real.exp_add]; congr 1; ring
        rw [← hsq, Real.sqrt_sq (Real.exp_pos _).le]
  have hw2_le : w x t ^ 2 ≤ (2 * Real.sqrt C_grad * Real.sqrt E₀) * Real.exp (-γ * t) := by
    have h1 : Real.sqrt (∫ y : ℝ, w y t ^ 2) * Real.sqrt (∫ y : ℝ, w_x y t ^ 2) ≤
        (Real.exp (-γ * t) * Real.sqrt E₀) * Real.sqrt C_grad :=
      mul_le_mul hsqrt_E (Real.sqrt_le_sqrt hgrad_le) (Real.sqrt_nonneg _) (by positivity)
    have h2 : 2 * ((Real.exp (-γ * t) * Real.sqrt E₀) * Real.sqrt C_grad) =
        (2 * Real.sqrt C_grad * Real.sqrt E₀) * Real.exp (-γ * t) := by ring
    linarith
  have hsqrt_w2 := Real.sqrt_le_sqrt hw2_le
  rw [Real.sqrt_sq_eq_abs, Real.sqrt_mul (by positivity)] at hsqrt_w2
  have hsqrt_exp : Real.sqrt (Real.exp (-γ * t)) = Real.exp (-(γ / 2) * t) := by
    have hsq : Real.exp (-(γ / 2) * t) ^ 2 = Real.exp (-γ * t) := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    rw [← hsq, Real.sqrt_sq (Real.exp_pos _).le]
  rw [hsqrt_exp] at hsqrt_w2
  exact hsqrt_w2

/-! ### Section 6: Smooth quintic tail cutoff, `L¹(ℝ)` convergence, and total-mass convergence -/

private lemma hasDerivAt_of_Iic_Ici {f : ℝ → ℝ} {f' a : ℝ}
    (hleft : HasDerivWithinAt f f' (Iic a) a) (hright : HasDerivWithinAt f f' (Ici a) a) :
    HasDerivAt f f' a :=
  hasDerivWithinAt_univ.mp (by simpa only [Iic_union_Ici] using hleft.union hright)

private lemma hasDerivAt_piecewise_zero_one {p p' : ℝ → ℝ} {c₀ c₁ : ℝ}
    (hp : ∀ x : ℝ, HasDerivAt p (p' x) x)
    (hp0 : p 0 = c₀) (hp1 : p 1 = c₁) (hp'0 : p' 0 = 0) (hp'1 : p' 1 = 0) (s : ℝ) :
    HasDerivAt (fun t : ℝ ↦ if t ≤ 0 then c₀ else if 1 ≤ t then c₁ else p t)
      (if s ≤ 0 then 0 else if 1 ≤ s then 0 else p' s) s := by
  let f : ℝ → ℝ := fun t ↦ if t ≤ 0 then c₀ else if 1 ≤ t then c₁ else p t
  rcases lt_trichotomy s 0 with hlt | rfl | hgt
  · have hEq : f =ᶠ[𝓝 s] fun _ ↦ c₀ := by
      filter_upwards [Iio_mem_nhds hlt] with t ht
      dsimp only [f]; split_ifs <;> linarith [mem_Iio.mp ht]
    have hd : (if s ≤ 0 then (0 : ℝ) else if 1 ≤ s then 0 else p' s) = 0 := by
      split_ifs <;> linarith
    rw [hd]; exact (hasDerivAt_const s c₀).congr_of_eventuallyEq hEq
  · have hleft : HasDerivWithinAt f 0 (Iic 0) 0 :=
      (hasDerivWithinAt_const (0 : ℝ) (Iic 0) c₀).congr
        (fun t ht ↦ by dsimp only [f]; split_ifs <;> linarith [mem_Iic.mp ht])
        (by dsimp only [f]; split_ifs <;> linarith)
    have hright : HasDerivWithinAt f 0 (Ici 0) 0 := by
      have hp0d : HasDerivWithinAt p 0 (Ici 0) 0 := by
        simpa only [hp'0] using (hp 0).hasDerivWithinAt (s := Ici 0)
      refine hp0d.congr_of_eventuallyEq ?_ (by dsimp only [f]; split_ifs <;> linarith)
      filter_upwards [Ico_mem_nhdsGE zero_lt_one] with t ht
      dsimp only [f]
      rcases ht.1.eq_or_lt with rfl | ht0
      · split_ifs <;> linarith
      · split_ifs <;> linarith [ht.2]
    have hd : (if (0 : ℝ) ≤ 0 then (0 : ℝ) else if 1 ≤ (0 : ℝ) then 0 else p' 0) = 0 := by
      split_ifs <;> linarith
    rw [hd]; exact hasDerivAt_of_Iic_Ici hleft hright
  · rcases lt_trichotomy s 1 with hlt1 | rfl | hgt1
    · have hEq : f =ᶠ[𝓝 s] p := by
        filter_upwards [Ioo_mem_nhds hgt hlt1] with t ht
        dsimp only [f]; split_ifs <;> linarith [ht.1, ht.2]
      have hd : (if s ≤ 0 then (0 : ℝ) else if 1 ≤ s then 0 else p' s) = p' s := by
        split_ifs <;> linarith
      rw [hd]; exact (hp s).congr_of_eventuallyEq hEq
    · have hleft : HasDerivWithinAt f 0 (Iic 1) 1 := by
        have hp1d : HasDerivWithinAt p 0 (Iic 1) 1 := by
          simpa only [hp'1] using (hp 1).hasDerivWithinAt (s := Iic 1)
        refine hp1d.congr_of_eventuallyEq ?_ (by dsimp only [f]; split_ifs <;> linarith)
        filter_upwards [Ioc_mem_nhdsLE zero_lt_one] with t ht
        dsimp only [f]
        rcases ht.2.eq_or_lt with rfl | ht1
        · split_ifs <;> linarith
        · split_ifs <;> linarith [ht.1]
      have hright : HasDerivWithinAt f 0 (Ici 1) 1 :=
        (hasDerivWithinAt_const (1 : ℝ) (Ici 1) c₁).congr
          (fun t ht ↦ by dsimp only [f]; split_ifs <;> linarith [mem_Ici.mp ht])
          (by dsimp only [f]; split_ifs <;> linarith)
      have hd : (if (1 : ℝ) ≤ 0 then (0 : ℝ) else if 1 ≤ (1 : ℝ) then 0 else p' 1) = 0 := by
        split_ifs <;> linarith
      rw [hd]; exact hasDerivAt_of_Iic_Ici hleft hright
    · have hEq : f =ᶠ[𝓝 s] fun _ ↦ c₁ := by
        filter_upwards [Ioi_mem_nhds hgt1] with t ht
        dsimp only [f]; split_ifs <;> linarith [mem_Ioi.mp ht]
      have hd : (if s ≤ 0 then (0 : ℝ) else if 1 ≤ s then 0 else p' s) = 0 := by
        split_ifs <;> linarith
      rw [hd]; exact (hasDerivAt_const s c₁).congr_of_eventuallyEq hEq

private def quinticStep (s : ℝ) : ℝ :=
  if s ≤ 0 then 0 else if 1 ≤ s then 1 else 10 * s ^ 3 - 15 * s ^ 4 + 6 * s ^ 5

private def quinticStep' (s : ℝ) : ℝ :=
  if s ≤ 0 then 0 else if 1 ≤ s then 0 else 30 * s ^ 2 - 60 * s ^ 3 + 30 * s ^ 4

private def quinticStep'' (s : ℝ) : ℝ :=
  if s ≤ 0 then 0 else if 1 ≤ s then 0 else 60 * s - 180 * s ^ 2 + 120 * s ^ 3

private lemma quinticStep_nonneg (s : ℝ) : 0 ≤ quinticStep s := by
  unfold quinticStep; split_ifs with h0 h1
  · exact le_rfl
  · exact zero_le_one
  · push Not at h0 h1
    have hfac : 10 * s ^ 3 - 15 * s ^ 4 + 6 * s ^ 5 =
        s ^ 3 * (6 * (s - 1) ^ 2 + 3 * (1 - s) + 1) := by ring
    rw [hfac]
    exact mul_nonneg (by positivity) (by nlinarith [sq_nonneg (s - 1)])

private lemma quinticStep_le_one (s : ℝ) : quinticStep s ≤ 1 := by
  unfold quinticStep; split_ifs with h0 h1
  · exact zero_le_one
  · exact le_rfl
  · push Not at h0 h1
    have hfac : 1 - (10 * s ^ 3 - 15 * s ^ 4 + 6 * s ^ 5) =
        (1 - s) ^ 3 * (6 * s ^ 2 + 3 * s + 1) := by ring
    have h1s : 0 ≤ (1 - s) ^ 3 := by positivity
    have hquad : 0 ≤ 6 * s ^ 2 + 3 * s + 1 := by nlinarith [sq_nonneg s]
    nlinarith

private lemma abs_quinticStep''_le (s : ℝ) : |quinticStep'' s| ≤ 15 := by
  unfold quinticStep''; split_ifs with h0 h1
  · norm_num
  · norm_num
  · push Not at h0 h1
    have hfac : 60 * s - 180 * s ^ 2 + 120 * s ^ 3 = 60 * (s * (1 - s)) * (1 - 2 * s) := by ring
    have hprod_nn : 0 ≤ s * (1 - s) := by nlinarith
    rw [hfac, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 60),
      abs_of_nonneg hprod_nn]
    have hprod_le : s * (1 - s) ≤ 1 / 4 := by nlinarith [sq_nonneg (s - 1 / 2)]
    have h2s_le : |1 - 2 * s| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    nlinarith [abs_nonneg (1 - 2 * s)]

private lemma hasDerivAt_quinticStep (s : ℝ) : HasDerivAt quinticStep (quinticStep' s) s :=
  hasDerivAt_piecewise_zero_one
    (p := fun t : ℝ ↦ 10 * t ^ 3 - 15 * t ^ 4 + 6 * t ^ 5)
    (p' := fun t : ℝ ↦ 30 * t ^ 2 - 60 * t ^ 3 + 30 * t ^ 4) (c₀ := 0) (c₁ := 1)
    (fun x ↦ by
      have h1 := ((hasDerivAt_pow 3 x).const_mul 10).sub ((hasDerivAt_pow 4 x).const_mul 15)
      exact (h1.add ((hasDerivAt_pow 5 x).const_mul 6)).congr_deriv (by norm_num; ring))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) s

private lemma hasDerivAt_quinticStep' (s : ℝ) : HasDerivAt quinticStep' (quinticStep'' s) s :=
  hasDerivAt_piecewise_zero_one
    (p := fun t : ℝ ↦ 30 * t ^ 2 - 60 * t ^ 3 + 30 * t ^ 4)
    (p' := fun t : ℝ ↦ 60 * t - 180 * t ^ 2 + 120 * t ^ 3) (c₀ := 0) (c₁ := 0)
    (fun x ↦ by
      have h1 := ((hasDerivAt_pow 2 x).const_mul 30).sub ((hasDerivAt_pow 3 x).const_mul 60)
      exact (h1.add ((hasDerivAt_pow 4 x).const_mul 30)).congr_deriv (by norm_num; ring))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) s

private def tailCutoff (R x : ℝ) : ℝ := quinticStep (x - R) + quinticStep (-x - R)

private def tailCutoff' (R x : ℝ) : ℝ := quinticStep' (x - R) - quinticStep' (-x - R)

private def tailCutoff'' (R x : ℝ) : ℝ := quinticStep'' (x - R) + quinticStep'' (-x - R)

private lemma hasDerivAt_tailCutoff (R x : ℝ) : HasDerivAt (tailCutoff R) (tailCutoff' R x) x := by
  have h1 := (hasDerivAt_quinticStep (x - R)).comp x ((hasDerivAt_id' x).sub_const R)
  have h2 := (hasDerivAt_quinticStep (-x - R)).comp x ((hasDerivAt_id' x).neg.sub_const R)
  exact (h1.add h2).congr_deriv (by unfold tailCutoff'; ring)

private lemma hasDerivAt_tailCutoff' (R x : ℝ) :
    HasDerivAt (tailCutoff' R) (tailCutoff'' R x) x := by
  have h1 := (hasDerivAt_quinticStep' (x - R)).comp x ((hasDerivAt_id' x).sub_const R)
  have h2 := (hasDerivAt_quinticStep' (-x - R)).comp x ((hasDerivAt_id' x).neg.sub_const R)
  exact (h1.sub h2).congr_deriv (by unfold tailCutoff''; ring)

private lemma tailCutoff_nonneg (R x : ℝ) : 0 ≤ tailCutoff R x :=
  add_nonneg (quinticStep_nonneg _) (quinticStep_nonneg _)

private lemma tailCutoff_le_one {R : ℝ} (hR : 1 ≤ R) (x : ℝ) : tailCutoff R x ≤ 1 := by
  unfold tailCutoff
  rcases le_total x 0 with hx | hx
  · have h1 : quinticStep (x - R) = 0 := by unfold quinticStep; split_ifs <;> linarith
    rw [h1, zero_add]; exact quinticStep_le_one _
  · have h2 : quinticStep (-x - R) = 0 := by unfold quinticStep; split_ifs <;> linarith
    rw [h2, add_zero]; exact quinticStep_le_one _

private lemma tailCutoff_eq_zero_of_abs_le {R x : ℝ} (hx : |x| ≤ R) : tailCutoff R x = 0 := by
  have hx' := abs_le.mp hx
  unfold tailCutoff quinticStep; split_ifs <;> linarith

private lemma tailCutoff_eq_one_of_abs_ge {R x : ℝ} (hR : 1 ≤ R) (hx : R + 1 ≤ |x|) :
    tailCutoff R x = 1 := by
  unfold tailCutoff quinticStep
  rcases le_abs.mp hx with hpos | hneg <;> split_ifs <;> linarith

private lemma tailCutoff'_eq_zero_of_abs_ge {R x : ℝ} (hR : 1 ≤ R) (hx : R + 1 ≤ |x|) :
    tailCutoff' R x = 0 := by
  unfold tailCutoff' quinticStep'
  rcases le_abs.mp hx with hpos | hneg <;> split_ifs <;> linarith

private lemma tailCutoff''_eq_zero_of_abs_le {R x : ℝ} (hx : |x| ≤ R) : tailCutoff'' R x = 0 := by
  have hx' := abs_le.mp hx
  unfold tailCutoff'' quinticStep''; split_ifs <;> linarith

private lemma tailCutoff''_eq_zero_of_abs_ge {R x : ℝ} (hR : 1 ≤ R) (hx : R + 1 ≤ |x|) :
    tailCutoff'' R x = 0 := by
  unfold tailCutoff'' quinticStep''
  rcases le_abs.mp hx with hpos | hneg <;> split_ifs <;> linarith

private lemma abs_tailCutoff''_le {R : ℝ} (hR : 1 ≤ R) (x : ℝ) : |tailCutoff'' R x| ≤ 15 := by
  unfold tailCutoff''
  rcases le_total x 0 with hx | hx
  · have h1 : quinticStep'' (x - R) = 0 := by unfold quinticStep''; split_ifs <;> linarith
    rw [h1, zero_add]; exact abs_quinticStep''_le _
  · have h2 : quinticStep'' (-x - R) = 0 := by unfold quinticStep''; split_ifs <;> linarith
    rw [h2, add_zero]; exact abs_quinticStep''_le _

/-- `L¹(ℝ)` convergence to `K φ` with `K = (∫ φ u₀) / (∫ φ²)`:
`∫ |u(x, t) - K φ(x)| dx → 0` as `t → +∞`. -/
theorem IsClassicalParabolicSol1D.tendsto_L1
    {q : ℝ → ℝ} {q_inf lam : ℝ} {φ u₀ : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hq_cont : Continuous q) (hq_top : Tendsto q atTop (𝓝 q_inf))
    (hq_bot : Tendsto q atBot (𝓝 q_inf)) (hlam : q_inf < lam)
    (hφ : IsPrincipalEigenpair1D q lam φ) (hu : IsClassicalParabolicSol1D q lam u₀ u) :
    Tendsto (fun t : ℝ ↦ ∫ x : ℝ,
      |u x t - ((∫ y : ℝ, φ y * u₀ y) / (∫ y : ℝ, φ y ^ 2)) * φ x|) atTop (𝓝 0) := by
  obtain ⟨u_x, u_xx, u_t, u_xt, hder, hint, hdom⟩ := hu.derivs
  obtain ⟨Mq, _, hq_bdd_raw⟩ := exists_abs_le_of_continuous_tendsto
    (hq_cont.sub continuous_const) (hq_top.sub_const lam) (hq_bot.sub_const lam)
  have hq_bdd : ∀ x : ℝ, |q x - lam| ≤ Mq := hq_bdd_raw
  obtain ⟨C, hC_nn, μ, hμ_pos, hunif⟩ := hu.tendsto_uniform hq_cont hq_top hq_bot hlam hφ
  let K : ℝ := (∫ y : ℝ, φ y * u₀ y) / (∫ y : ℝ, φ y ^ 2)
  let η : ℝ := lam - q_inf
  have hη : 0 < η := sub_pos.mpr hlam
  obtain ⟨Rq₁, hRq₁⟩ := eventually_atTop.mp
    (hq_top.eventually (Metric.ball_mem_nhds q_inf (half_pos hη)))
  obtain ⟨Rq₂, hRq₂⟩ := eventually_atBot.mp
    (hq_bot.eventually (Metric.ball_mem_nhds q_inf (half_pos hη)))
  let R₀ : ℝ := max (max Rq₁ (-Rq₂)) 1
  have hR₀_ge1 : 1 ≤ R₀ := le_max_right _ _
  have hq_tail : ∀ x : ℝ, R₀ ≤ |x| → q x - lam ≤ -η / 2 := fun x hx ↦ by
    rcases le_abs.mp hx with hpos | hneg
    · have hb := hRq₁ x (((le_max_left Rq₁ (-Rq₂)).trans (le_max_left _ 1)).trans hpos)
      rw [Real.dist_eq] at hb; linarith [(abs_lt.mp hb).2]
    · have hb := hRq₂ x (by linarith [(le_max_right Rq₁ (-Rq₂)).trans (le_max_left _ 1)])
      rw [Real.dist_eq] at hb; linarith [(abs_lt.mp hb).2]
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨R₁, hR₁⟩ := eventually_atTop.mp ((tail_integral_tendsto_zero hφ.integrable).eventually
    (Metric.ball_mem_nhds 0 (by positivity : 0 < ε / (6 * (|K| + 1)))))
  obtain ⟨R₂, hR₂⟩ := eventually_atTop.mp (hφ.tendsto_atTop.eventually
    (Metric.ball_mem_nhds 0 (by positivity : 0 < η * ε / (480 * (|K| + 1)))))
  obtain ⟨R₃, hR₃⟩ := eventually_atBot.mp (hφ.tendsto_atBot.eventually
    (Metric.ball_mem_nhds 0 (by positivity : 0 < η * ε / (480 * (|K| + 1)))))
  let R : ℝ := max (max R₀ R₁) (max R₂ (-R₃))
  have hR_ge_R₀ : R₀ ≤ R := (le_max_left R₀ R₁).trans (le_max_left _ _)
  have hR_ge1 : 1 ≤ R := hR₀_ge1.trans hR_ge_R₀
  have hR_pos : 0 < R + 1 := by linarith
  have hφ_tail_int : |K| * ∫ x in (Icc (-R) R)ᶜ, φ x < ε / 6 := by
    have hb := hR₁ R ((le_max_right R₀ R₁).trans (le_max_left _ _))
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun x ↦ (hφ.pos x).le)] at hb
    have h1 : |K| * ∫ x in (Icc (-R) R)ᶜ, φ x ≤ (|K| + 1) * ∫ x in (Icc (-R) R)ᶜ, φ x :=
      mul_le_mul_of_nonneg_right (by linarith) (integral_nonneg fun x ↦ (hφ.pos x).le)
    have h2 : (|K| + 1) * ∫ x in (Icc (-R) R)ᶜ, φ x < (|K| + 1) * (ε / (6 * (|K| + 1))) :=
      mul_lt_mul_of_pos_left hb (by positivity)
    have h3 : (|K| + 1) * (ε / (6 * (|K| + 1))) = ε / 6 := by
      field_simp [(by positivity : (|K| + 1) ≠ 0)]
    linarith
  have hφ_tail_pt : ∀ x : ℝ, R ≤ |x| → |K| * φ x ≤ η * ε / 480 := fun x hx ↦ by
    have hφx : φ x < η * ε / (480 * (|K| + 1)) := by
      rcases le_abs.mp hx with hpos | hneg
      · have hle : R₂ ≤ x := ((le_max_left R₂ (-R₃)).trans (le_max_right (max R₀ R₁) _)).trans hpos
        have hb := hR₂ x hle
        rwa [Real.dist_eq, sub_zero, abs_of_pos (hφ.pos x)] at hb
      · have hle : -R₃ ≤ R := (le_max_right R₂ (-R₃)).trans (le_max_right (max R₀ R₁) _)
        have hb := hR₃ x (by linarith)
        rwa [Real.dist_eq, sub_zero, abs_of_pos (hφ.pos x)] at hb
    have h1 : |K| * φ x ≤ (|K| + 1) * (η * ε / (480 * (|K| + 1))) :=
      mul_le_mul (by linarith) hφx.le (hφ.pos x).le (by positivity)
    have h2 : (|K| + 1) * (η * ε / (480 * (|K| + 1))) = η * ε / 480 := by
      field_simp [(by positivity : (|K| + 1) ≠ 0)]
    linarith
  let δ_unif : ℝ := min (ε / (12 * (R + 1))) (η * ε / 480)
  have hδ_unif_pos : 0 < δ_unif := lt_min (by positivity) (by positivity)
  have hexp_zero : Tendsto (fun t : ℝ ↦ C * Real.exp (-μ * t)) atTop (𝓝 0) := by
    have hlin : Tendsto (fun t : ℝ ↦ -μ * t) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hμ_pos) tendsto_id
    simpa only [Function.comp_def, mul_zero] using (Real.tendsto_exp_atBot.comp hlin).const_mul C
  obtain ⟨T₁_raw, hT₁_raw⟩ := eventually_atTop.mp
    (hexp_zero.eventually (Metric.ball_mem_nhds 0 hδ_unif_pos))
  let T₁ : ℝ := max T₁_raw 0
  have hT₁_nn : 0 ≤ T₁ := le_max_right _ _
  have hunif_T₁ : ∀ t ≥ T₁, ∀ x : ℝ, |u x t - K * φ x| ≤ δ_unif := fun t ht x ↦ by
    have hb := hT₁_raw t ((le_max_left T₁_raw 0).trans ht)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hC_nn (Real.exp_pos _).le)] at hb
    exact (hunif t (hT₁_nn.trans ht) x).trans hb.le
  let χ : ℝ → ℝ := tailCutoff R
  let χ' : ℝ → ℝ := tailCutoff' R
  let χ'' : ℝ → ℝ := tailCutoff'' R
  have hχ_cont : Continuous χ :=
    continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_tailCutoff R x).continuousAt
  have hχ_bdd : ∀ x : ℝ, |χ x| ≤ 1 := fun x ↦ by
    rw [abs_of_nonneg (tailCutoff_nonneg R x)]; exact tailCutoff_le_one hR_ge1 x
  have hχ''_meas : Measurable χ'' := measurable_of_hasDerivAt (hasDerivAt_tailCutoff' R)
  have hχu_int_all : ∀ {t : ℝ}, 0 ≤ t → Integrable (fun x : ℝ ↦ χ x * u x t) volume := fun ht ↦
    integrable_mul_of_bdd hχ_cont.aestronglyMeasurable hχ_bdd (hint ht).1
  let J : ℝ → ℝ := fun t ↦ ∫ x : ℝ, χ x * u x t
  have hJ_cont : ContinuousOn J (Ici T₁) := by
    have hJ0 : ContinuousOn J (Ici 0) := by
      refine continuousOn_integral_Ici_of_dominated
        (fun t ht ↦ (hχu_int_all ht).aestronglyMeasurable)
        (fun t₀ ht₀ x ↦ continuousAt_const.mul (hder x ht₀).2.2.1.continuousAt)
        (fun t₀ ht₀ ↦ ?_)
      obtain ⟨δ, hδ, G, hG_int, hG⟩ := hdom t₀ ht₀
      refine ⟨δ, hδ, G, hG_int, fun s hs hst x ↦ ?_⟩
      rw [abs_mul]
      have hu_le : |u x s| ≤ G x := by
        have h1 := hG s hs hst x
        nlinarith [abs_nonneg (u_t x s), sq_nonneg (u x s), sq_nonneg (u_x x s),
          sq_nonneg (u_t x s), sq_nonneg (u_xt x s)]
      exact (mul_le_mul_of_nonneg_right (hχ_bdd x) (abs_nonneg _)).trans
        (by simpa only [one_mul] using hu_le)
    exact hJ0.mono (Ici_subset_Ici.mpr hT₁_nn)
  have hJ_deriv : ∀ t > T₁, ∃ d : ℝ, HasDerivAt J d t ∧ d ≤ -(η / 2) * J t + η * ε / 8 :=
    fun t ht ↦ by
    have ht_pos : 0 < t := lt_of_le_of_lt hT₁_nn ht
    have ht_nn : 0 ≤ t := ht_pos.le
    have hut_cont : Continuous (fun x : ℝ ↦ u_t x t) :=
      continuous_iff_continuousAt.mpr fun x ↦ (hder x ht_nn).2.2.2.2.1.continuousAt
    obtain ⟨δt, hδt, Gt, hGt_int, hGt⟩ := hdom t ht_nn
    have hχut_int : Integrable (fun x : ℝ ↦ χ x * u_t x t) volume :=
      hGt_int.mono' (hχ_cont.mul hut_cont).aestronglyMeasurable
        (Filter.Eventually.of_forall fun x ↦ by
          rw [Real.norm_eq_abs, abs_mul]
          have hut_le : |u_t x t| ≤ Gt x := by
            have h1 := hGt t ht_nn (by simpa only [sub_self, abs_zero] using hδt) x
            nlinarith [abs_nonneg (u x t), sq_nonneg (u x t), sq_nonneg (u_x x t),
              sq_nonneg (u_t x t), sq_nonneg (u_xt x t)]
          exact (mul_le_mul_of_nonneg_right (hχ_bdd x) (abs_nonneg _)).trans
            (by simpa only [one_mul] using hut_le))
    have hJ_d : HasDerivAt J (∫ x : ℝ, χ x * u_t x t) t := by
      refine hasDerivAt_integral_pos_of_dominated (fun s x ↦ χ x * u x s)
        (fun s x ↦ χ x * u_t x s) ht_pos
        (fun s hs ↦ (hχu_int_all hs).aestronglyMeasurable) (hχu_int_all ht_nn)
        (hχ_cont.mul hut_cont).aestronglyMeasurable
        (fun s hs x ↦ (hder x hs).2.2.1.const_mul (χ x)) ?_
      refine ⟨δt, hδt, Gt, hGt_int, fun s hs hst x ↦ ?_⟩
      rw [abs_mul]
      have hut_le : |u_t x s| ≤ Gt x := by
        have h1 := hGt s hs hst x
        nlinarith [abs_nonneg (u x s), sq_nonneg (u x s), sq_nonneg (u_x x s),
          sq_nonneg (u_t x s), sq_nonneg (u_xt x s)]
      exact (mul_le_mul_of_nonneg_right (hχ_bdd x) (abs_nonneg _)).trans
        (by simpa only [one_mul] using hut_le)
    have hχ''u_int : Integrable (fun x : ℝ ↦ χ'' x * u x t) volume :=
      integrable_mul_of_bdd hχ''_meas.aestronglyMeasurable (abs_tailCutoff''_le hR_ge1)
        (hint ht_nn).1
    have hχqu_int : Integrable (fun x : ℝ ↦ χ x * (q x - lam) * u x t) volume :=
      integrable_mul_of_bdd (hχ_cont.mul (hq_cont.sub continuous_const)).aestronglyMeasurable
        (fun x ↦ by
          rw [abs_mul]
          simpa only [one_mul] using mul_le_mul (hχ_bdd x) (hq_bdd x) (abs_nonneg _) zero_le_one)
        (hint ht_nn).1
    have hux_van := tendsto_zero_of_sq_integrable_of_deriv_sq_integrable
      (fun x ↦ (hder x ht_nn).2.1) (hint ht_nn).2.2.1 (hint ht_nn).2.2.2.1
    have hχux_top : Tendsto (fun x : ℝ ↦ χ x * u_x x t) atTop (𝓝 0) :=
      squeeze_zero_norm (a := fun x ↦ |u_x x t|)
        (fun x ↦ by
          rw [Real.norm_eq_abs, abs_mul]
          simpa only [one_mul] using mul_le_mul_of_nonneg_right (hχ_bdd x) (abs_nonneg (u_x x t)))
        (by simpa only [abs_zero] using hux_van.1.abs)
    have hχux_bot : Tendsto (fun x : ℝ ↦ χ x * u_x x t) atBot (𝓝 0) :=
      squeeze_zero_norm (a := fun x ↦ |u_x x t|)
        (fun x ↦ by
          rw [Real.norm_eq_abs, abs_mul]
          simpa only [one_mul] using mul_le_mul_of_nonneg_right (hχ_bdd x) (abs_nonneg (u_x x t)))
        (by simpa only [abs_zero] using hux_van.2.abs)
    have hχ'u_top : Tendsto (fun x : ℝ ↦ χ' x * u x t) atTop (𝓝 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop (R + 1)] with x hx
      have h0 : χ' x = 0 := tailCutoff'_eq_zero_of_abs_ge hR_ge1 (hx.trans (le_abs_self x))
      rw [h0, zero_mul]
    have hχ'u_bot : Tendsto (fun x : ℝ ↦ χ' x * u x t) atBot (𝓝 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_le_atBot (-(R + 1))] with x hx
      have h0 : χ' x = 0 :=
        tailCutoff'_eq_zero_of_abs_ge hR_ge1 (le_abs.mpr (Or.inr (by linarith)))
      rw [h0, zero_mul]
    have hsub1 : Integrable (fun x : ℝ ↦ χ x * u_t x t - χ'' x * u x t) volume :=
      hχut_int.sub hχ''u_int
    have hibp_deriv : ∀ x : ℝ, HasDerivAt (fun ξ : ℝ ↦ χ ξ * u_x ξ t - χ' ξ * u ξ t)
        (χ x * u_t x t - χ'' x * u x t - χ x * (q x - lam) * u x t) x := fun x ↦ by
      have hd := ((hasDerivAt_tailCutoff R x).mul (hder x ht_nn).2.1).sub
        ((hasDerivAt_tailCutoff' R x).mul (hder x ht_nn).1)
      convert hd using 1
      rw [(hder x ht_nn).2.2.2.2.2]; ring
    have hibp := MeasureTheory.integral_of_hasDerivAt_of_tendsto hibp_deriv
      (hsub1.sub hχqu_int)
      (by simpa only [sub_zero] using hχux_bot.sub hχ'u_bot)
      (by simpa only [sub_zero] using hχux_top.sub hχ'u_top)
    rw [integral_sub hsub1 hχqu_int, integral_sub hχut_int hχ''u_int, sub_self] at hibp
    have hq_term : ∫ x : ℝ, χ x * (q x - lam) * u x t ≤ -(η / 2) * J t := by
      rw [← integral_const_mul]
      refine integral_mono hχqu_int ((hχu_int_all ht_nn).const_mul (-(η / 2))) fun x ↦ ?_
      by_cases hxR : |x| ≤ R
      · have h0 : χ x = 0 := tailCutoff_eq_zero_of_abs_le hxR
        simp [h0]
      · push Not at hxR
        have hql : q x - lam ≤ -η / 2 := hq_tail x (hR_ge_R₀.trans hxR.le)
        have hnn : 0 ≤ χ x * u x t := mul_nonneg (tailCutoff_nonneg R x) (hu.nonneg x ht_nn)
        have hrew : χ x * (q x - lam) * u x t = (q x - lam) * (χ x * u x t) := by ring
        rw [hrew]; nlinarith
    let δu : ℝ := η * ε / 240
    let S₁ : Set ℝ := Icc (-R - 1) (-R)
    let S₂ : Set ℝ := Icc R (R + 1)
    have hS₁_int : Integrable (S₁.indicator fun _ : ℝ ↦ 15 * δu) volume :=
      (integrableOn_const (by simp [S₁])).integrable_indicator measurableSet_Icc
    have hS₂_int : Integrable (S₂.indicator fun _ : ℝ ↦ 15 * δu) volume :=
      (integrableOn_const (by simp [S₂])).integrable_indicator measurableSet_Icc
    have hS_int : Integrable
        (fun x : ℝ ↦ S₁.indicator (fun _ : ℝ ↦ 15 * δu) x +
          S₂.indicator (fun _ : ℝ ↦ 15 * δu) x) volume :=
      hS₁_int.add hS₂_int
    have hχ''_bound : ∫ x : ℝ, χ'' x * u x t ≤ η * ε / 8 := by
      have hmono := integral_mono hχ''u_int hS_int fun x ↦ ?_
      · rw [integral_add hS₁_int hS₂_int, integral_indicator measurableSet_Icc,
          integral_indicator measurableSet_Icc, setIntegral_const, setIntegral_const,
          Real.volume_real_Icc_of_le (by linarith),
            Real.volume_real_Icc_of_le (by linarith)] at hmono
        have hlen1 : -R - (-R - 1) = 1 := by ring
        have hlen2 : R + 1 - R = 1 := by ring
        rw [hlen1, hlen2, smul_eq_mul, one_mul] at hmono
        dsimp only [δu] at hmono; linarith
      · by_cases hleR : |x| ≤ R
        · dsimp only [χ'']
          rw [tailCutoff''_eq_zero_of_abs_le hleR, zero_mul]
          exact add_nonneg (indicator_nonneg (fun _ _ ↦ by positivity) x)
            (indicator_nonneg (fun _ _ ↦ by positivity) x)
        · by_cases hgeR1 : R + 1 ≤ |x|
          · dsimp only [χ'']
            rw [tailCutoff''_eq_zero_of_abs_ge hR_ge1 hgeR1, zero_mul]
            exact add_nonneg (indicator_nonneg (fun _ _ ↦ by positivity) x)
              (indicator_nonneg (fun _ _ ↦ by positivity) x)
          · push Not at hleR hgeR1
            have hu_bound : u x t ≤ δu := by
              have h3 : u x t - K * φ x ≤ η * ε / 480 :=
                (le_abs_self _).trans ((hunif_T₁ t ht.le x).trans (min_le_right _ _))
              have h5 : K * φ x ≤ |K| * φ x :=
                mul_le_mul_of_nonneg_right (le_abs_self K) (hφ.pos x).le
              dsimp only [δu]; linarith [hφ_tail_pt x hleR.le]
            have hprod : χ'' x * u x t ≤ 15 * δu := by
              have h1 : χ'' x ≤ 15 := (le_abs_self _).trans (abs_tailCutoff''_le hR_ge1 x)
              have h2 : χ'' x * u x t ≤ 15 * u x t :=
                mul_le_mul_of_nonneg_right h1 (hu.nonneg x ht_nn)
              linarith
            rcases le_total 0 x with hx0 | hx0
            · have hxS₂ : x ∈ S₂ := ⟨by rw [abs_of_nonneg hx0] at hleR; exact hleR.le,
                by rw [abs_of_nonneg hx0] at hgeR1; exact hgeR1.le⟩
              rw [indicator_of_mem hxS₂]
              linarith [indicator_nonneg (s := S₁) (f := fun _ : ℝ ↦ 15 * δu)
                (fun _ _ ↦ by positivity) x]
            · have hxS₁ : x ∈ S₁ := ⟨by rw [abs_of_nonpos hx0] at hgeR1; linarith,
                by rw [abs_of_nonpos hx0] at hleR; linarith⟩
              rw [indicator_of_mem hxS₁]
              linarith [indicator_nonneg (s := S₂) (f := fun _ : ℝ ↦ 15 * δu)
                (fun _ _ ↦ by positivity) x]
    refine ⟨∫ x : ℝ, χ x * u_t x t, hJ_d, ?_⟩
    linarith
  have hJ_gron := exp_gronwall_le (half_pos hη) hJ_cont hJ_deriv
  have hJ_tail_zero : Tendsto
      (fun t : ℝ ↦ Real.exp (-(η / 2) * (t - T₁)) * (J T₁ - (η * ε / 8) / (η / 2)))
      atTop (𝓝 0) := by
    have hlin : Tendsto (fun t : ℝ ↦ -(η / 2) * (t - T₁)) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr (half_pos hη))
        (tendsto_id.atTop_add tendsto_const_nhds)
    simpa only [Function.comp_def, zero_mul] using (Real.tendsto_exp_atBot.comp hlin).mul_const _
  obtain ⟨T₂_raw, hT₂_raw⟩ := eventually_atTop.mp
    (hJ_tail_zero.eventually (Metric.ball_mem_nhds 0 (by positivity : 0 < ε / 4)))
  let T₂ : ℝ := max T₁ T₂_raw
  refine ⟨T₂, fun t ht ↦ ?_⟩
  have ht_T₁ : T₁ ≤ t := (le_max_left T₁ T₂_raw).trans ht
  have ht_nn : 0 ≤ t := hT₁_nn.trans ht_T₁
  have hJt_lt : J t < ε / 2 := by
    have h1 := hJ_gron t ht_T₁
    have h2 : (η * ε / 8) / (η / 2) = ε / 4 := by field_simp [hη.ne']; ring
    have hb := hT₂_raw t ((le_max_right T₁ T₂_raw).trans ht)
    rw [Real.dist_eq, sub_zero] at hb
    have h3 : Real.exp (-(η / 2) * (t - T₁)) * (J T₁ - (η * ε / 8) / (η / 2)) < ε / 4 :=
      (le_abs_self _).trans_lt hb
    linarith
  have habs_int : Integrable (fun x : ℝ ↦ |u x t - K * φ x|) volume :=
    ((hint ht_nn).1.sub (hφ.integrable.const_mul K)).abs
  let Bset : Set ℝ := Icc (-(R + 1)) (R + 1)
  have hsplit := integral_add_compl (s := Bset) measurableSet_Icc habs_int
  have hinner : ∫ x in Bset, |u x t - K * φ x| ≤ ε / 6 := by
    have hmono := setIntegral_mono_on (s := Bset) habs_int.integrableOn
      (integrableOn_const (hs := measure_Icc_lt_top.ne)) measurableSet_Icc
      (fun x _ ↦ (hunif_T₁ t ht_T₁ x).trans (min_le_left _ _))
    rw [setIntegral_const, Real.volume_real_Icc_of_le (by linarith), smul_eq_mul] at hmono
    have hcalc : (R + 1 - -(R + 1)) * (ε / (12 * (R + 1))) = ε / 6 := by
      field_simp [hR_pos.ne']; ring
    linarith
  have houter_u : ∫ x in Bsetᶜ, u x t ≤ J t := by
    have h1 : ∫ x in Bsetᶜ, u x t ≤ ∫ x in Bsetᶜ, χ x * u x t :=
      setIntegral_mono_on (hint ht_nn).1.integrableOn (hχu_int_all ht_nn).integrableOn
        measurableSet_Icc.compl fun x hx ↦ by
          have hxabs : R + 1 ≤ |x| := by
            rw [mem_compl_iff, mem_Icc, not_and_or, not_le, not_le] at hx
            rcases hx with hlt | hgt
            · exact le_abs.mpr (Or.inr (by linarith))
            · exact le_abs.mpr (Or.inl hgt.le)
          dsimp only [χ]
          rw [tailCutoff_eq_one_of_abs_ge hR_ge1 hxabs, one_mul]
    have h2 : ∫ x in Bsetᶜ, χ x * u x t ≤ J t :=
      setIntegral_le_integral (hχu_int_all ht_nn)
        (Filter.Eventually.of_forall fun x ↦ mul_nonneg (tailCutoff_nonneg R x) (hu.nonneg x ht_nn))
    exact h1.trans h2
  have houter_φ : ∫ x in Bsetᶜ, |K| * φ x < ε / 6 := by
    have hsub : Bsetᶜ ⊆ (Icc (-R) R)ᶜ :=
      compl_subset_compl.mpr (Icc_subset_Icc (by linarith) (by linarith))
    have hle := setIntegral_mono_set hφ.integrable.integrableOn
      (Filter.Eventually.of_forall fun x ↦ (hφ.pos x).le) hsub.eventuallySubset
    rw [integral_const_mul]
    exact (mul_le_mul_of_nonneg_left hle (abs_nonneg K)).trans_lt hφ_tail_int
  have houter : ∫ x in Bsetᶜ, |u x t - K * φ x| < ε / 2 + ε / 6 := by
    have hsum_int : IntegrableOn (fun x : ℝ ↦ u x t + |K| * φ x) Bsetᶜ volume :=
      (hint ht_nn).1.integrableOn.add (hφ.integrable.const_mul |K|).integrableOn
    have hmono := setIntegral_mono_on habs_int.integrableOn hsum_int measurableSet_Icc.compl
      fun x _ ↦ by
        calc |u x t - K * φ x| ≤ |u x t| + |K * φ x| := abs_sub _ _
          _ = u x t + |K| * φ x := by
            rw [abs_of_nonneg (hu.nonneg x ht_nn), abs_mul, abs_of_pos (hφ.pos x)]
    rw [integral_add (hint ht_nn).1.integrableOn
      (hφ.integrable.const_mul |K|).integrableOn] at hmono
    linarith
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)]
  linarith

/-- Total-mass convergence: `∫ u(x, t) dx → (∫ φ u₀) / (∫ φ²)` as `t → +∞`. -/
theorem IsClassicalParabolicSol1D.tendsto_mass
    {q : ℝ → ℝ} {q_inf lam : ℝ} {φ u₀ : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hq_cont : Continuous q) (hq_top : Tendsto q atTop (𝓝 q_inf))
    (hq_bot : Tendsto q atBot (𝓝 q_inf)) (hlam : q_inf < lam)
    (hφ : IsPrincipalEigenpair1D q lam φ) (hu : IsClassicalParabolicSol1D q lam u₀ u) :
    Tendsto (fun t : ℝ ↦ ∫ x : ℝ, u x t) atTop
      (𝓝 ((∫ y : ℝ, φ y * u₀ y) / (∫ y : ℝ, φ y ^ 2))) := by
  obtain ⟨_, _, _, _, _, hint, _⟩ := hu.derivs
  let K : ℝ := (∫ y : ℝ, φ y * u₀ y) / (∫ y : ℝ, φ y ^ 2)
  have hL1 := hu.tendsto_L1 hq_cont hq_top hq_bot hlam hφ
  refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  refine squeeze_zero_norm' ?_ hL1
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_abs]
  have hK_int : K = ∫ x : ℝ, K * φ x := by
    rw [integral_const_mul, hφ.integral_eq_one, mul_one]
  change |(∫ x : ℝ, u x t) - K| ≤ ∫ x : ℝ, |u x t - K * φ x|
  conv_lhs => rw [hK_int]
  rw [← integral_sub (hint ht).1 (hφ.integrable.const_mul K)]
  exact abs_integral_le_integral_abs

/-! ### Section 7: Non-vacuity witness on the Pöschl–Teller potential -/

/-- Non-vacuity witness: for any `c : ℝ` and `K ≥ 0`, the stationary Pöschl–Teller eigenfunction
profile `(x, t) ↦ K * (π⁻¹ sech x)` is a classical parabolic solution to
`∂_t u = ∂_x² u + (c + 2 sech²(x) - (c + 1)) u`. -/
theorem poschlTeller_classicalParabolicSol1D_witness (c K : ℝ) (hK : 0 ≤ K) :
    IsClassicalParabolicSol1D
      (fun x : ℝ ↦ c + 2 * (Real.cosh x)⁻¹ ^ 2) (c + 1)
      (fun x : ℝ ↦ K * (Real.pi⁻¹ * (Real.cosh x)⁻¹))
      (fun x _ : ℝ ↦ K * (Real.pi⁻¹ * (Real.cosh x)⁻¹)) := by
  let q : ℝ → ℝ := fun x ↦ c + 2 * (Real.cosh x)⁻¹ ^ 2
  let φ : ℝ → ℝ := fun x ↦ Real.pi⁻¹ * (Real.cosh x)⁻¹
  have hφ : IsPrincipalEigenpair1D q (c + 1) φ := poschlTellerPrincipalEigenpair1D c
  obtain ⟨φ', hφ'⟩ := hφ.ode
  have hcosh_top : Tendsto Real.cosh atTop atTop :=
    tendsto_atTop_mono (fun x ↦ by rw [Real.cosh_eq]; linarith [Real.exp_pos (-x)])
      (Real.tendsto_exp_atTop.atTop_div_const two_pos)
  have hcosh_bot : Tendsto Real.cosh atBot atTop :=
    tendsto_atTop_mono
      (fun x ↦ by dsimp only [Function.comp_def]; rw [Real.cosh_eq]; linarith [Real.exp_pos x])
      ((Real.tendsto_exp_atTop.comp tendsto_neg_atBot_atTop).atTop_div_const two_pos)
  have hq_cont : Continuous q :=
    continuous_const.add (continuous_const.mul
      ((Real.continuous_cosh.inv₀ fun x ↦ (Real.cosh_pos x).ne').pow 2))
  have hq_top : Tendsto q atTop (𝓝 c) := by
    simpa only [Function.comp_def, zero_pow two_ne_zero, mul_zero, add_zero] using
      tendsto_const_nhds.add ((((tendsto_inv_atTop_zero.comp hcosh_top).pow 2)).const_mul 2)
  have hq_bot : Tendsto q atBot (𝓝 c) := by
    simpa only [Function.comp_def, zero_pow two_ne_zero, mul_zero, add_zero] using
      tendsto_const_nhds.add ((((tendsto_inv_atTop_zero.comp hcosh_bot).pow 2)).const_mul 2)
  have hφ'_sq : Integrable (fun x : ℝ ↦ φ' x ^ 2) volume :=
    hφ.deriv_sq_integrable hq_cont hq_top hq_bot (by linarith) hφ'
  obtain ⟨Mq, _, hq_bdd_raw⟩ := exists_abs_le_of_continuous_tendsto
    (hq_cont.sub continuous_const) (hq_top.sub_const (c + 1)) (hq_bot.sub_const (c + 1))
  have hq_bdd : ∀ x : ℝ, |q x - (c + 1)| ≤ Mq := hq_bdd_raw
  have hKφ_sq : Integrable (fun x : ℝ ↦ (K * φ x) ^ 2) volume := by
    have h : (fun x : ℝ ↦ (K * φ x) ^ 2) = fun x : ℝ ↦ K ^ 2 * φ x ^ 2 := by ext x; ring
    rw [h]; exact hφ.sq_integrable.const_mul (K ^ 2)
  have hKφ'_sq : Integrable (fun x : ℝ ↦ (K * φ' x) ^ 2) volume := by
    have h : (fun x : ℝ ↦ (K * φ' x) ^ 2) = fun x : ℝ ↦ K ^ 2 * φ' x ^ 2 := by ext x; ring
    rw [h]; exact hφ'_sq.const_mul (K ^ 2)
  have hKφ''_sq : Integrable (fun x : ℝ ↦ (K * (-φ x * (q x - (c + 1)))) ^ 2) volume := by
    refine (hφ.sq_integrable.const_mul (K ^ 2 * Mq ^ 2)).mono'
      ((continuous_const.mul ((hφ.continuous.neg).mul
        (hq_cont.sub continuous_const))).pow 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have h1 : (K * (-φ x * (q x - (c + 1)))) ^ 2 =
        (K ^ 2 * (q x - (c + 1)) ^ 2) * φ x ^ 2 := by ring
    have h2 : (q x - (c + 1)) ^ 2 ≤ Mq ^ 2 := by
      have habs := hq_bdd x
      nlinarith [sq_abs (q x - (c + 1)), abs_nonneg (q x - (c + 1))]
    rw [h1]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (sq_nonneg K)) (sq_nonneg _)
  have hzero_sq : Integrable (fun _ : ℝ ↦ (0 : ℝ) ^ 2) volume :=
    (integrable_zero ℝ ℝ volume).congr (Filter.Eventually.of_forall fun _ ↦ by norm_num)
  refine
    { init := fun _ ↦ rfl
      nonneg := fun x _ _ ↦ mul_nonneg hK (hφ.pos x).le
      derivs := ⟨fun x _ ↦ K * φ' x, fun x _ ↦ K * (-φ x * (q x - (c + 1))),
        fun _ _ ↦ 0, fun _ _ ↦ 0, ?_, ?_, ?_⟩ }
  · intro x t _
    refine ⟨(hφ' x).1.const_mul K, (hφ' x).2.const_mul K,
      hasDerivAt_const t (K * φ x), hasDerivAt_const t (K * φ' x),
      hasDerivAt_const x (0 : ℝ), by ring⟩
  · intro t _
    exact ⟨hφ.integrable.const_mul K, hKφ_sq, hKφ'_sq, hKφ''_sq, hzero_sq, hzero_sq⟩
  · intro t₀ _
    refine ⟨1, zero_lt_one, fun x ↦ |K * φ x| + (K * φ x) ^ 2 + (K * φ' x) ^ 2,
      ((hφ.integrable.const_mul K).abs.add hKφ_sq).add hKφ'_sq,
      fun _ _ _ x ↦ by
        simp only [abs_zero, zero_pow two_ne_zero, add_zero]
        exact le_rfl⟩

end WholeSpaceSchrodinger
