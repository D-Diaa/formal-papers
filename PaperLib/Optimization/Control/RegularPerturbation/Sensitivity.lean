/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.Control.MaximumPrinciple.Nonlinear
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.Gradient.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Regular Perturbation and First-Order Sensitivity for Weakly-Controlled ODEs

First-order regular perturbation sensitivity, backward adjoint duality, and
$\mathcal{O}(\epsilon^2)$ suboptimality of zeroth-order Pontryagin controls for weakly-controlled
nonlinear ordinary differential equations
\[
  x_\epsilon(t) = x_0 +
    \int_0^t \bigl(f_0(x_\epsilon(s)) + \epsilon\, u(s)\, g(x_\epsilon(s))\bigr)\,ds
\]
on finite-dimensional real inner product spaces.

## Main definitions

* `PaperLib.Dynamics.cutoffControlField`: smooth radial bump localization of a controlled vector
  field.
* `PaperLib.Dynamics.linearVarTraj`: forward linearized variational state trajectory.
* `PaperLib.Dynamics.linearAdjointTraj`: backward linear adjoint trajectory.
* `PaperLib.Dynamics.extremalControlSelector`: pointwise Hamiltonian-maximizing zeroth-order
  control selector.
* `PaperLib.Dynamics.perturbedTerminalCostSet`: set of terminal costs attained by admissible
  controls on `[0, T]`.

## Main results

* `PaperLib.Dynamics.exists_isRegularControlField_cutoffControlField`,
  `PaperLib.Dynamics.pontryagin_maximum_principle_freeEndpoint_bounded`: smooth radial bump
  localization and normal free-endpoint Pontryagin Maximum Principle for bounded trajectories.
* `PaperLib.Dynamics.norm_sub_fderiv_le_of_lipschitzOn_fderiv`,
  `PaperLib.Dynamics.abs_sub_inner_gradient_le_of_lipschitzOn_gradient`: second-order Taylor
  remainder bounds on convex sets.
* `PaperLib.Dynamics.linearAdjoint_inner_linearVarTraj`: $L^1$-AC adjoint duality pairing.
* `PaperLib.Dynamics.exists_perturbed_expansion_constants`,
  `PaperLib.Dynamics.exists_bounded_perturbedTraj`,
  `PaperLib.Dynamics.isMaxOn_extremalControlSelector`,
  `PaperLib.Dynamics.aestronglyMeasurable_extremalControlSelector`,
  `PaperLib.Dynamics.extremalControlSelector_Icc_neg_one_one`,
  `PaperLib.Dynamics.zerothControlCost_sub_le`,
  `PaperLib.Dynamics.abs_optimalCost_sub_zerothControlCost_le`,
  `PaperLib.Dynamics.optimalCost_sub_zerothControlCost_isBigO`,
  `PaperLib.Dynamics.not_isBigO_sq_of_nonoptimal_zerothControl`: uniform $\mathcal{O}(\epsilon)$
  and $\mathcal{O}(\epsilon^2)$ state/cost expansions, small-$\epsilon$ trajectory existence,
  extremal Hamiltonian selection, $\mathcal{O}(\epsilon^2)$ suboptimality, and sharpness.

## References

* J. F. Bonnans and A. Shapiro, *Perturbation Analysis of Optimization Problems*, Springer, 2000.
* F. H. Clarke, *Optimization and Nonsmooth Analysis*, SIAM, 1990.
* H. Halkin, *Necessary Conditions for Optimal Control Problems with Infinite Horizons*,
  Econometrica, 1974.
* D. Ralph and S. Dempe, *Directional derivatives of the solution of a parametric nonlinear
  program*, Mathematical Programming, 1995.
-/

public section

open Dynamics Filter Function MeasureTheory Set TopologicalSpace
open scoped ENNReal Topology

namespace PaperLib.Dynamics

private lemma real_norm_le {x y : ℝ} (h : |x| ≤ y) : ‖x‖ ≤ y := by
  rw [Real.norm_eq_abs]; exact h

private lemma norm_norm_le {E : Type*} [SeminormedAddCommGroup E] {x : E} {y : ℝ}
    (h : ‖x‖ ≤ y) : ‖‖x‖‖ ≤ y := by
  rw [Real.norm_of_nonneg (norm_nonneg x)]; exact h

/-! ### Smooth radial cutoff localization and bounded-trajectory normal PMP -/

section CutoffPMP

/-- Smooth radial cutoff localization of a controlled vector field `f : E × U → E` to
`Metric.closedBall 0 R`, multiplying `f (x, u)` by a smooth bump function equal to `1` on
`Metric.closedBall 0 R` and supported in `Metric.ball 0 (R + 1)`. -/
@[expose] noncomputable def cutoffControlField {E U : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (f : E × U → E) (R : ℝ) (hR : 0 < R) (q : E × U) : E :=
  (⟨R, R + 1, hR, by linarith⟩ : ContDiffBump (0 : E)) q.1 • f q

/-- Definitional unfolding of `PaperLib.Dynamics.cutoffControlField`. -/
theorem cutoffControlField_def {E U : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : E × U → E) (R : ℝ) (hR : 0 < R) (q : E × U) :
    cutoffControlField f R hR q =
      (⟨R, R + 1, hR, by linarith⟩ : ContDiffBump (0 : E)) q.1 • f q := rfl

/-- Simplification lemma for `PaperLib.Dynamics.cutoffControlField`. -/
@[simp, grind =]
theorem cutoffControlField_apply {E U : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : E × U → E) (R : ℝ) (hR : 0 < R) (q : E × U) :
    cutoffControlField f R hR q =
      (⟨R, R + 1, hR, by linarith⟩ : ContDiffBump (0 : E)) q.1 • f q := rfl

/-- On `Metric.closedBall 0 R`, `PaperLib.Dynamics.cutoffControlField` agrees with `f`. -/
theorem cutoffControlField_eq_of_mem_closedBall {E U : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (f : E × U → E) {R : ℝ} (hR : 0 < R) {q : E × U}
    (hq : q.1 ∈ Metric.closedBall (0 : E) R) :
    cutoffControlField f R hR q = f q := by
  rw [cutoffControlField_apply,
    (⟨R, R + 1, hR, by linarith⟩ : ContDiffBump (0 : E)).one_of_mem_closedBall hq, one_smul]

/-- On `Metric.ball 0 R`, the state Fréchet derivative of `PaperLib.Dynamics.cutoffControlField`
agrees with that of `f`. -/
theorem fderiv_cutoffControlField_eq_of_mem_ball {E U : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (f : E × U → E) {R : ℝ} (hR : 0 < R) {x : E} (u : U)
    (hx : x ∈ Metric.ball (0 : E) R) :
    fderiv ℝ (fun y ↦ cutoffControlField f R hR (y, u)) x =
      fderiv ℝ (fun y ↦ f (y, u)) x := by
  refine Filter.EventuallyEq.fderiv_eq ?_
  filter_upwards
    [(⟨R, R + 1, hR, by linarith⟩ : ContDiffBump (0 : E)).eventuallyEq_one_of_mem_ball hx]
    with y hy
  simp only [cutoffControlField_apply, hy, Pi.one_apply, one_smul]

/-- Localization of a jointly continuous, state-`C¹` controlled vector field on a compact control
space via `PaperLib.Dynamics.cutoffControlField` yields a globally regular controlled vector
field. -/
theorem exists_isRegularControlField_cutoffControlField
    {E U : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace U] [CompactSpace U]
    {f : E × U → E} (hf_cont : Continuous f) (hf_c1 : ∀ u, ContDiff ℝ 1 (fun x ↦ f (x, u)))
    (hf_df : Continuous (fun p : E × U ↦ fderiv ℝ (fun x ↦ f (x, p.2)) p.1))
    {R : ℝ} (hR : 0 < R) :
    ∃ M L, IsRegularControlField (cutoffControlField f R hR) M L := by
  let χ : ContDiffBump (0 : E) := ⟨R, R + 1, hR, by linarith⟩
  let g : E × U → E := cutoffControlField f R hR
  have hg_cont : Continuous g := (χ.continuous.comp continuous_fst).smul hf_cont
  have hg_c1 : ∀ u, ContDiff ℝ 1 (fun x ↦ g (x, u)) := fun u ↦
    (χ.contDiff (n := 1)).smul (hf_c1 u)
  have hD_cont : Continuous (fun p : E × U ↦ fderiv ℝ (fun x ↦ g (x, p.2)) p.1) := by
    have heq : (fun p : E × U ↦ fderiv ℝ (fun x ↦ g (x, p.2)) p.1) = fun p ↦
        χ p.1 • fderiv ℝ (fun x ↦ f (x, p.2)) p.1 + (fderiv ℝ χ p.1).smulRight (f p) := by
      ext p : 1
      exact (((χ.contDiff (n := 1)).differentiable one_ne_zero p.1).hasFDerivAt.smul
        (((hf_c1 p.2).differentiable one_ne_zero p.1).hasFDerivAt)).fderiv
    rw [heq]
    exact ((χ.continuous.comp continuous_fst).smul hf_df).add
      ((ContinuousLinearMap.smulRightL ℝ E E).continuous₂.comp
        ((((χ.contDiff (n := 1)).continuous_fderiv one_ne_zero).comp continuous_fst).prodMk
          hf_cont))
  have hK : IsCompact (Metric.closedBall (0 : E) (R + 1) ×ˢ (univ : Set U)) :=
    (isCompact_closedBall (0 : E) (R + 1)).prod isCompact_univ
  obtain ⟨M₀, hM₀⟩ := hK.exists_bound_of_continuousOn hg_cont.continuousOn
  obtain ⟨L₀, hL₀⟩ := hK.exists_bound_of_continuousOn hD_cont.continuousOn
  refine ⟨max M₀ 0, max L₀ 0, le_max_right M₀ 0, le_max_right L₀ 0, hg_cont, hg_c1, hD_cont,
    fun x u ↦ ?_, fun x u ↦ ?_⟩
  · by_cases hx : x ∈ Metric.closedBall (0 : E) (R + 1)
    · exact (hM₀ (x, u) ⟨hx, mem_univ u⟩).trans (le_max_left M₀ 0)
    · rw [Metric.mem_closedBall, dist_zero_right, not_le] at hx
      change ‖χ x • f (x, u)‖ ≤ max M₀ 0
      rw [χ.zero_of_le_dist (by rw [dist_zero_right]; exact hx.le), zero_smul, norm_zero]
      exact le_max_right M₀ 0
  · by_cases hx : x ∈ Metric.closedBall (0 : E) (R + 1)
    · exact (hL₀ (x, u) ⟨hx, mem_univ u⟩).trans (le_max_left L₀ 0)
    · have hev : (fun y ↦ g (y, u)) =ᶠ[𝓝 x] fun _ : E ↦ (0 : E) := by
        filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds hx] with y hy
        rw [mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] at hy
        change χ y • f (y, u) = 0
        rw [χ.zero_of_le_dist (by rw [dist_zero_right]; exact hy.le), zero_smul]
      rw [hev.fderiv_eq, fderiv_const_apply, norm_zero]; exact le_max_right L₀ 0

/-- **Normal Free-Endpoint Nonlinear Pontryagin Maximum Principle for Bounded Trajectories.**
Given a jointly continuous, state-`C¹` autonomous controlled vector field `f : E × U → E` on a
compact pseudometrizable control space `U`, a `C¹` terminal cost `φ : E → ℝ`, and an optimal
control `u_bar` on `[a, b]` (`a < b`) among trajectories `traj u` starting at `x₀` and staying
strictly inside `Metric.ball 0 R`, there exists an absolutely continuous backward adjoint `p` on
`[a, b]` with normal terminal condition `p b = -gradient φ (traj u_bar b)`, solving the backward
adjoint integral equation, and maximizing the Hamiltonian a.e. on `[a, b]`. -/
theorem pontryagin_maximum_principle_freeEndpoint_bounded
    {E U : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace U] [PseudoMetrizableSpace U] [CompactSpace U]
    {f : E × U → E} {φ : E → ℝ} {a b R : ℝ} (hab : a < b) (hR : 0 < R)
    (hf_cont : Continuous f) (hf_c1 : ∀ u, ContDiff ℝ 1 (fun x ↦ f (x, u)))
    (hf_df : Continuous (fun p : E × U ↦ fderiv ℝ (fun x ↦ f (x, p.2)) p.1))
    (hφ : ContDiff ℝ 1 φ) (x₀ : E) (u_bar : EkelandControl a b U)
    (traj : EkelandControl a b U → ℝ → E)
    (htraj_cont : ∀ u, ContinuousOn (traj u) (Icc a b))
    (htraj_sol : ∀ u, ∀ t ∈ Icc a b, traj u t = x₀ + ∫ s in a..t, f (traj u s, u.rep s))
    (htraj_bd : ∀ u, ∀ t ∈ Icc a b, ‖traj u t‖ < R)
    (h_opt : ∀ u, φ (traj u_bar b) ≤ φ (traj u b)) :
    ∃ p : ℝ → E,
      AbsolutelyContinuousOnInterval p a b ∧
      p b = -gradient φ (traj u_bar b) ∧
      (∀ t ∈ Icc a b,
        p t = p b + ∫ s in t..b,
          (fderiv ℝ (fun y ↦ f (y, u_bar.rep s)) (traj u_bar s)).adjoint (p s)) ∧
      ∀ᵐ t ∂volume.restrict (Icc a b), ∀ v : U,
        inner ℝ (p t) (f (traj u_bar t, v)) ≤ inner ℝ (p t) (f (traj u_bar t, u_bar.rep t)) := by
  obtain ⟨M, L, hf_cut⟩ := exists_isRegularControlField_cutoffControlField hf_cont hf_c1 hf_df hR
  have htraj_cb : ∀ u, ∀ s ∈ Icc a b, traj u s ∈ Metric.closedBall (0 : E) R := fun u s hs ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]; exact (htraj_bd u s hs).le
  have htraj_b : ∀ u, ∀ s ∈ Icc a b, traj u s ∈ Metric.ball (0 : E) R := fun u s hs ↦ by
    rw [Metric.mem_ball, dist_zero_right]; exact htraj_bd u s hs
  have htraj_eq : ∀ u : EkelandControl a b U,
      EqOn (traj u) (controlTraj hf_cut hab.le x₀ u) (Icc a b) := fun u ↦
    eqOn_controlTraj_of_eq_add_intervalIntegral hf_cut hab.le (htraj_cont u) fun t ht ↦ by
      rw [htraj_sol u t ht]; congr 1; refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le ht.1] at hs
      exact (cutoffControlField_eq_of_mem_closedBall f hR
        (htraj_cb u s ⟨hs.1, hs.2.trans ht.2⟩)).symm
  let C : Set (WithLp 2 (E × E)) := WithLp.ofLp ⁻¹' (({x₀} : Set E) ×ˢ (univ : Set E))
  have hC : IsClosed C := (isClosed_singleton.prod isClosed_univ).preimage
    (WithLp.prodContinuousLinearEquiv 2 ℝ E E).continuous
  have h_feas : WithLp.toLp 2 (controlTraj hf_cut hab.le x₀ u_bar a,
      controlTraj hf_cut hab.le x₀ u_bar b) ∈ C := by simp [C, controlTraj_initial]
  have h_opt' : ∀ (y₀ : E) (u : EkelandControl a b U),
      WithLp.toLp 2 (y₀, controlTraj hf_cut hab.le y₀ u b) ∈ C →
        φ (controlTraj hf_cut hab.le x₀ u_bar b) ≤ φ (controlTraj hf_cut hab.le y₀ u b) :=
    fun y₀ u hmem ↦ by
      have hy₀ : y₀ = x₀ := by simpa [C] using hmem
      subst hy₀
      rw [← htraj_eq u_bar (right_mem_Icc.mpr hab.le), ← htraj_eq u (right_mem_Icc.mpr hab.le)]
      exact h_opt u
  obtain ⟨lam, p₀, hlam_nn, hnontriv, hp₀_ac, hp₀_sol, htrans, hmax⟩ :=
    pontryagin_maximum_principle_fixedHorizon hab hf_cut hφ hC x₀ u_bar h_feas h_opt'
  have hxb_eq := (htraj_eq u_bar (right_mem_Icc.mpr hab.le)).symm
  have hp₀b_eq : p₀ b = -(lam • gradient φ (traj u_bar b)) := by
    rw [VariationalAnalysis.mem_innerLimitingNormalCone_prodLp_iff] at htrans
    have h2 := htrans.2
    rw [VariationalAnalysis.innerLimitingNormalCone_univ, mem_singleton_iff] at h2
    change -(p₀ b) - lam • gradient φ (controlTraj hf_cut hab.le x₀ u_bar b) = 0 at h2
    rw [hxb_eq, sub_eq_zero, neg_eq_iff_eq_neg] at h2; exact h2
  have hlam_pos : 0 < lam := lt_of_le_of_ne hlam_nn fun h0 ↦ hnontriv
    (by rw [← h0, hp₀b_eq, ← h0, zero_smul, neg_zero, norm_zero, add_zero])
  let p : ℝ → E := fun t ↦ lam⁻¹ • p₀ t
  have hp_b : p b = -gradient φ (traj u_bar b) := by
    dsimp only [p]; rw [hp₀b_eq, smul_neg, smul_smul, inv_mul_cancel₀ hlam_pos.ne', one_smul]
  have hp_sol : ∀ t ∈ Icc a b, p t = p b + ∫ s in t..b,
      (fderiv ℝ (fun y ↦ f (y, u_bar.rep s)) (traj u_bar s)).adjoint (p s) := fun t ht ↦ by
    have hsol_t := hp₀_sol t ht
    rw [intervalIntegral.integral_congr (fun s hs ↦ by
      rw [uIcc_of_le ht.2] at hs
      simp only [controlJacobian_def, ← htraj_eq u_bar ⟨ht.1.trans hs.1, hs.2⟩,
        fderiv_cutoffControlField_eq_of_mem_ball f hR (u_bar.rep s)
          (htraj_b u_bar s ⟨ht.1.trans hs.1, hs.2⟩)] :
      EqOn (fun s ↦ (controlJacobian hf_cut hab.le x₀ u_bar s).adjoint (p₀ s))
        (fun s ↦ (fderiv ℝ (fun y ↦ f (y, u_bar.rep s)) (traj u_bar s)).adjoint (p₀ s))
        (uIcc t b))] at hsol_t
    dsimp only [p]; rw [hsol_t, smul_add, ← intervalIntegral.integral_smul]
    congr 1; exact intervalIntegral.integral_congr fun s _ ↦ (map_smul _ lam⁻¹ (p₀ s)).symm
  have hA_meas : AEStronglyMeasurable
      (fun s ↦ fderiv ℝ (fun y ↦ f (y, u_bar.rep s)) (traj u_bar s))
      (volume.restrict (Icc a b)) :=
    (aestronglyMeasurable_controlJacobian hf_cut hab.le x₀ u_bar).congr (by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      simp only [controlJacobian_def, ← htraj_eq u_bar hs,
        fderiv_cutoffControlField_eq_of_mem_ball f hR (u_bar.rep s) (htraj_b u_bar s hs)])
  have hA_norm : IntegrableOn
      (fun s ↦ ‖fderiv ℝ (fun y ↦ f (y, u_bar.rep s)) (traj u_bar s)‖) (Icc a b) :=
    (integrableOn_const (C := L) (hs := measure_Icc_lt_top.ne)).mono' hA_meas.norm (by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      refine norm_norm_le ?_
      rw [← fderiv_cutoffControlField_eq_of_mem_ball f hR (u_bar.rep s) (htraj_b u_bar s hs)]
      exact hf_cut.norm_fderiv_le (traj u_bar s) (u_bar.rep s))
  have hp_ac : AbsolutelyContinuousOnInterval p a b :=
    ((ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_sub_intervalIntegral_right
      hab.le ((ODE.isCaratheodoryLipschitzOn_neg_adjoint hab.le hA_meas hA_norm
        (integrableOn_zero (μ := volume))).integrableOn_comp (continuousOn_const.smul
          (hp₀_ac.continuousOn.mono (by rw [uIcc_of_le hab.le]))))).mpr fun t ht ↦ by
        simp only [sub_zero, intervalIntegral.integral_neg, sub_neg_eq_add]; exact hp_sol t ht).1
  refine ⟨p, hp_ac, hp_b, hp_sol, ?_⟩
  filter_upwards [hmax, ae_restrict_mem measurableSet_Icc] with t ht_max ht v
  have h1 := ht_max v
  rw [(htraj_eq u_bar ht).symm, cutoffControlField_eq_of_mem_closedBall f hR (htraj_cb u_bar t ht),
    cutoffControlField_eq_of_mem_closedBall f hR (htraj_cb u_bar t ht)] at h1
  dsimp only [p]; rw [inner_smul_left, inner_smul_left, RCLike.conj_to_real]
  exact mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hlam_pos.le)

end CutoffPMP

/-! ### Second-order Taylor remainder bounds on convex sets -/
section TaylorBounds
/-- Second-order Taylor remainder bound on a convex set `S` for a `C²` map `f : E → F`. -/
theorem norm_sub_fderiv_le_of_lipschitzOn_fderiv {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {S : Set E} (hS : Convex ℝ S)
    {f : E → F} (hf : ContDiff ℝ 2 f) {L : ℝ}
    (hL : ∀ x ∈ S, ∀ y ∈ S, ‖fderiv ℝ f x - fderiv ℝ f y‖ ≤ L * ‖x - y‖) :
    ∀ x ∈ S, ∀ y ∈ S, ‖f y - f x - fderiv ℝ f x (y - x)‖ ≤ L * ‖y - x‖ ^ 2 := fun x hx y hy ↦ by
  by_cases hxy : x = y
  · subst hxy; simp
  · have hpos : 0 < ‖y - x‖ := norm_sub_pos_iff.mpr (Ne.symm hxy)
    have hL0 : 0 ≤ L := by
      have h1 := (norm_nonneg (fderiv ℝ f y - fderiv ℝ f x)).trans (hL y hy x hx); nlinarith
    exact ((convex_segment x y).norm_image_sub_le_of_norm_fderiv_le'
      (fun z _ ↦ hf.differentiable (by norm_num) z)
      (fun z hz ↦ (hL z (hS.segment_subset hx hy hz) x hx).trans
        (mul_le_mul_of_nonneg_left (norm_sub_le_of_mem_segment hz) hL0))
      (left_mem_segment ℝ x y) (right_mem_segment ℝ x y)).trans_eq (by ring)

/-- Second-order scalar Taylor remainder bound on a convex set `S` for `Φ : E → ℝ`. -/
theorem abs_sub_inner_gradient_le_of_lipschitzOn_gradient {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {S : Set E} (hS : Convex ℝ S) {Φ : E → ℝ}
    (hΦ : ContDiff ℝ 2 Φ) {L : ℝ}
    (hL : ∀ x ∈ S, ∀ y ∈ S, ‖gradient Φ x - gradient Φ y‖ ≤ L * ‖x - y‖) :
    ∀ x ∈ S, ∀ y ∈ S, |Φ y - Φ x - inner ℝ (gradient Φ x) (y - x)| ≤ L * ‖y - x‖ ^ 2 := by
  have hL' : ∀ x ∈ S, ∀ y ∈ S, ‖fderiv ℝ Φ x - fderiv ℝ Φ y‖ ≤ L * ‖x - y‖ := fun x hx y hy ↦ by
    rw [← toDual_gradient, ← toDual_gradient, ← map_sub, LinearIsometryEquiv.norm_map]
    exact hL x hx y hy
  intro x hx y hy
  have h := norm_sub_fderiv_le_of_lipschitzOn_fderiv hS hΦ hL' x hx y hy
  rw [← toDual_gradient, InnerProductSpace.toDual_apply_apply, Real.norm_eq_abs] at h; exact h

end TaylorBounds

/-! ### Linearized variational state, backward linear adjoint, and duality -/

section LinearSensitivity

private lemma aestronglyMeasurable_jacobian_along {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f₀ : E → E} {x0 : ℝ → E} {T : ℝ}
    (hf₀ : ContDiff ℝ 1 f₀) (hx0 : ContinuousOn x0 (Icc 0 T)) :
    AEStronglyMeasurable (fun t ↦ fderiv ℝ f₀ (x0 t)) (volume.restrict (Icc 0 T)) :=
  ((hf₀.continuous_fderiv one_ne_zero).comp_continuousOn hx0).aestronglyMeasurable measurableSet_Icc

private lemma integrableOn_norm_jacobian_along {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f₀ : E → E} {x0 : ℝ → E} {T : ℝ}
    (hf₀ : ContDiff ℝ 1 f₀) (hx0 : ContinuousOn x0 (Icc 0 T)) :
    IntegrableOn (fun t ↦ ‖fderiv ℝ f₀ (x0 t)‖) (Icc 0 T) := by
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((hf₀.continuous_fderiv one_ne_zero).comp_continuousOn hx0)
  refine (integrableOn_const (C := max K 0) (hs := measure_Icc_lt_top.ne)).mono'
    (aestronglyMeasurable_jacobian_along hf₀ hx0).norm ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  exact norm_norm_le ((hK t ht).trans (le_max_left K 0))

private lemma integrableOn_smul_along {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {g : E → E} {x0 : ℝ → E} {u : ℝ → ℝ} {T : ℝ}
    (hg : Continuous g) (hx0 : ContinuousOn x0 (Icc 0 T))
    (hu_meas : AEStronglyMeasurable u (volume.restrict (Icc 0 T)))
    (hu_bd : ∃ M_U, ∀ t ∈ Icc 0 T, |u t| ≤ M_U) :
    IntegrableOn (fun t ↦ u t • g (x0 t)) (Icc 0 T) := by
  obtain ⟨M_U, hU⟩ := hu_bd
  obtain ⟨M_g, hg_bd⟩ := isCompact_Icc.exists_bound_of_continuousOn (hg.comp_continuousOn hx0)
  refine (integrableOn_const (C := max M_U 0 * max M_g 0)
    (hs := measure_Icc_lt_top.ne)).mono'
    (hu_meas.smul ((hg.comp_continuousOn hx0).aestronglyMeasurable measurableSet_Icc)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul ((hU t ht).trans (le_max_left _ _))
    ((hg_bd t ht).trans (le_max_left _ _)) (norm_nonneg _) (le_max_right _ _)

private lemma linearVarField {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f₀ g : E → E) (x0 : ℝ → E) (u : ℝ → ℝ) (T : ℝ) (hT : 0 ≤ T)
    (hf₀ : ContDiff ℝ 1 f₀) (hg : Continuous g) (hx0 : ContinuousOn x0 (Icc 0 T))
    (hu_meas : AEStronglyMeasurable u (volume.restrict (Icc 0 T)))
    (hu_bd : ∃ M_U, ∀ t ∈ Icc 0 T, |u t| ≤ M_U) :
    ODE.IsCaratheodoryLipschitzOn
      (fun t y ↦ fderiv ℝ f₀ (x0 t) y + u t • g (x0 t)) 0 T
      (fun t ↦ ‖fderiv ℝ f₀ (x0 t)‖) :=
  ODE.isCaratheodoryLipschitzOn_linear hT
    (aestronglyMeasurable_jacobian_along hf₀ hx0)
    (integrableOn_norm_jacobian_along hf₀ hx0)
    (integrableOn_smul_along hg hx0 hu_meas hu_bd)

/-- Linearized variational state trajectory `x1` on `[0, T]`. -/
noncomputable def linearVarTraj {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (f₀ g : E → E) (x0 : ℝ → E) (u : ℝ → ℝ) (T : ℝ) (hT : 0 ≤ T)
    (hf₀ : ContDiff ℝ 1 f₀) (hg : Continuous g) (hx0 : ContinuousOn x0 (Icc 0 T))
    (hu_meas : AEStronglyMeasurable u (volume.restrict (Icc 0 T)))
    (hu_bd : ∃ M_U, ∀ t ∈ Icc 0 T, |u t| ≤ M_U) : ℝ → E :=
  (linearVarField f₀ g x0 u T hT hf₀ hg hx0 hu_meas hu_bd).forwardSol 0

/-- Definitional unfolding of `PaperLib.Dynamics.linearVarTraj`. -/
theorem linearVarTraj_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (f₀ g : E → E) (x0 : ℝ → E) (u : ℝ → ℝ) (T : ℝ) (hT : 0 ≤ T) (hf₀ : ContDiff ℝ 1 f₀)
    (hg : Continuous g) (hx0 : ContinuousOn x0 (Icc 0 T))
    (hu_meas : AEStronglyMeasurable u (volume.restrict (Icc 0 T)))
    (hu_bd : ∃ M_U, ∀ t ∈ Icc 0 T, |u t| ≤ M_U) :
    ∃ hcar : ODE.IsCaratheodoryLipschitzOn
        (fun t y ↦ fderiv ℝ f₀ (x0 t) y + u t • g (x0 t)) 0 T (fun t ↦ ‖fderiv ℝ f₀ (x0 t)‖),
      linearVarTraj f₀ g x0 u T hT hf₀ hg hx0 hu_meas hu_bd = hcar.forwardSol 0 :=
  ⟨linearVarField f₀ g x0 u T hT hf₀ hg hx0 hu_meas hu_bd, rfl⟩

/-- Pointwise evaluation of `PaperLib.Dynamics.linearVarTraj`. -/
theorem linearVarTraj_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (f₀ g : E → E) (x0 : ℝ → E) (u : ℝ → ℝ) (T : ℝ) (hT : 0 ≤ T) (hf₀ : ContDiff ℝ 1 f₀)
    (hg : Continuous g) (hx0 : ContinuousOn x0 (Icc 0 T))
    (hu_meas : AEStronglyMeasurable u (volume.restrict (Icc 0 T)))
    (hu_bd : ∃ M_U, ∀ t ∈ Icc 0 T, |u t| ≤ M_U) (t : ℝ) :
    ∃ hcar : ODE.IsCaratheodoryLipschitzOn
        (fun s y ↦ fderiv ℝ f₀ (x0 s) y + u s • g (x0 s)) 0 T (fun s ↦ ‖fderiv ℝ f₀ (x0 s)‖),
      linearVarTraj f₀ g x0 u T hT hf₀ hg hx0 hu_meas hu_bd t = hcar.forwardSol 0 t :=
  ⟨linearVarField f₀ g x0 u T hT hf₀ hg hx0 hu_meas hu_bd, rfl⟩

/-- Initial condition `linearVarTraj ... 0 = 0`. -/
theorem linearVarTraj_initial {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (f₀ g : E → E) (x0 : ℝ → E) (u : ℝ → ℝ) (T : ℝ) (hT : 0 ≤ T) (hf₀ : ContDiff ℝ 1 f₀)
    (hg : Continuous g) (hx0 : ContinuousOn x0 (Icc 0 T))
    (hu_meas : AEStronglyMeasurable u (volume.restrict (Icc 0 T)))
    (hu_bd : ∃ M_U, ∀ t ∈ Icc 0 T, |u t| ≤ M_U) :
    linearVarTraj f₀ g x0 u T hT hf₀ hg hx0 hu_meas hu_bd 0 = 0 :=
  (linearVarField f₀ g x0 u T hT hf₀ hg hx0 hu_meas hu_bd).forwardSol_initial 0

/-- Continuity of `PaperLib.Dynamics.linearVarTraj` on `[0, T]`. -/
theorem continuousOn_linearVarTraj {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (f₀ g : E → E) (x0 : ℝ → E) (u : ℝ → ℝ) (T : ℝ) (hT : 0 ≤ T)
    (hf₀ : ContDiff ℝ 1 f₀) (hg : Continuous g) (hx0 : ContinuousOn x0 (Icc 0 T))
    (hu_meas : AEStronglyMeasurable u (volume.restrict (Icc 0 T)))
    (hu_bd : ∃ M_U, ∀ t ∈ Icc 0 T, |u t| ≤ M_U) :
    ContinuousOn (linearVarTraj f₀ g x0 u T hT hf₀ hg hx0 hu_meas hu_bd) (Icc 0 T) :=
  (linearVarField f₀ g x0 u T hT hf₀ hg hx0 hu_meas hu_bd).continuousOn_forwardSol 0

/-- Integral equation satisfied by `PaperLib.Dynamics.linearVarTraj` on `[0, T]`. -/
theorem linearVarTraj_eq_intervalIntegral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (f₀ g : E → E) (x0 : ℝ → E) (u : ℝ → ℝ) (T : ℝ) (hT : 0 ≤ T)
    (hf₀ : ContDiff ℝ 1 f₀) (hg : Continuous g) (hx0 : ContinuousOn x0 (Icc 0 T))
    (hu_meas : AEStronglyMeasurable u (volume.restrict (Icc 0 T)))
    (hu_bd : ∃ M_U, ∀ t ∈ Icc 0 T, |u t| ≤ M_U) :
    ∀ t ∈ Icc 0 T, linearVarTraj f₀ g x0 u T hT hf₀ hg hx0 hu_meas hu_bd t = ∫ s in (0 : ℝ)..t,
      (fderiv ℝ f₀ (x0 s) (linearVarTraj f₀ g x0 u T hT hf₀ hg hx0 hu_meas hu_bd s) +
        u s • g (x0 s)) := fun t ht ↦ by
  simpa only [linearVarTraj, zero_add] using
    (linearVarField f₀ g x0 u T hT hf₀ hg hx0 hu_meas
      hu_bd).forwardSol_eq_add_intervalIntegral 0 t ht

/-- Almost-everywhere differential equation satisfied by `PaperLib.Dynamics.linearVarTraj` on
`[0, T]`. -/
theorem ae_hasDerivAt_linearVarTraj {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (f₀ g : E → E) (x0 : ℝ → E) (u : ℝ → ℝ) (T : ℝ) (hT : 0 ≤ T)
    (hf₀ : ContDiff ℝ 1 f₀) (hg : Continuous g) (hx0 : ContinuousOn x0 (Icc 0 T))
    (hu_meas : AEStronglyMeasurable u (volume.restrict (Icc 0 T)))
    (hu_bd : ∃ M_U, ∀ t ∈ Icc 0 T, |u t| ≤ M_U) :
    ∀ᵐ t ∂volume.restrict (Icc 0 T),
      HasDerivAt (linearVarTraj f₀ g x0 u T hT hf₀ hg hx0 hu_meas hu_bd)
        (fderiv ℝ f₀ (x0 t) (linearVarTraj f₀ g x0 u T hT hf₀ hg hx0 hu_meas hu_bd t) +
          u t • g (x0 t)) t :=
  (linearVarField f₀ g x0 u T hT hf₀ hg hx0 hu_meas hu_bd).ae_hasDerivAt_forwardSol 0

/-- Uniqueness of continuous solutions to the linearized variational equation on `[0, T]`. -/
theorem eqOn_linearVarTraj_of_eq_intervalIntegral {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {f₀ g : E → E} {x0 : ℝ → E} {u : ℝ → ℝ} {T : ℝ}
    (hT : 0 ≤ T) (hf₀ : ContDiff ℝ 1 f₀) (hg : Continuous g) (hx0 : ContinuousOn x0 (Icc 0 T))
    (hu_meas : AEStronglyMeasurable u (volume.restrict (Icc 0 T)))
    (hu_bd : ∃ M_U, ∀ t ∈ Icc 0 T, |u t| ≤ M_U) {y : ℝ → E} (hy : ContinuousOn y (Icc 0 T))
    (hsol : ∀ t ∈ Icc 0 T, y t = ∫ s in (0 : ℝ)..t, (fderiv ℝ f₀ (x0 s) (y s) + u s • g (x0 s))) :
    EqOn y (linearVarTraj f₀ g x0 u T hT hf₀ hg hx0 hu_meas hu_bd) (Icc 0 T) :=
  (linearVarField f₀ g x0 u T hT hf₀ hg hx0 hu_meas
    hu_bd).eqOn_forwardSol_of_eq_add_intervalIntegral hy fun t ht ↦ by
      rw [zero_add]; exact hsol t ht

private lemma existsUnique_linearAdjoint {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (f₀ : E → E) (Φ : E → ℝ) (x0 : ℝ → E) (T : ℝ)
    (hT : 0 ≤ T) (hf₀ : ContDiff ℝ 1 f₀) (hx0 : ContinuousOn x0 (Icc 0 T)) :
    ∃ p : ℝ → E, AbsolutelyContinuousOnInterval p 0 T ∧ p T = -gradient Φ (x0 T) ∧
      (∀ t ∈ Icc 0 T,
        p t = -gradient Φ (x0 T) + ∫ s in t..T, ((fderiv ℝ f₀ (x0 s)).adjoint (p s) + 0)) ∧
      (∀ᵐ t ∂volume.restrict (Icc 0 T),
        HasDerivAt p (-(fderiv ℝ f₀ (x0 t)).adjoint (p t) - 0) t) ∧
      ∀ q : ℝ → E, ContinuousOn q (Icc 0 T) →
        (∀ t ∈ Icc 0 T,
          q t = -gradient Φ (x0 T) + ∫ s in t..T, ((fderiv ℝ f₀ (x0 s)).adjoint (q s) + 0)) →
        EqOn q p (Icc 0 T) :=
  ODE.existsUnique_backwardAdjointSol hT (aestronglyMeasurable_jacobian_along hf₀ hx0)
    (integrableOn_norm_jacobian_along hf₀ hx0) (integrableOn_zero (μ := volume))
    (-gradient Φ (x0 T))

/-- Backward linear adjoint trajectory `p0` on `[0, T]`. -/
noncomputable def linearAdjointTraj {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (f₀ : E → E) (Φ : E → ℝ) (x0 : ℝ → E) (T : ℝ) (hT : 0 ≤ T)
    (hf₀ : ContDiff ℝ 1 f₀) (hx0 : ContinuousOn x0 (Icc 0 T)) : ℝ → E :=
  (existsUnique_linearAdjoint f₀ Φ x0 T hT hf₀ hx0).choose

/-- Definitional unfolding of `PaperLib.Dynamics.linearAdjointTraj`. -/
theorem linearAdjointTraj_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (f₀ : E → E) (Φ : E → ℝ) (x0 : ℝ → E) (T : ℝ) (hT : 0 ≤ T)
    (hf₀ : ContDiff ℝ 1 f₀) (hx0 : ContinuousOn x0 (Icc 0 T)) :
    let p := linearAdjointTraj f₀ Φ x0 T hT hf₀ hx0
    AbsolutelyContinuousOnInterval p 0 T ∧ p T = -gradient Φ (x0 T) ∧
      (∀ t ∈ Icc 0 T,
        p t = -gradient Φ (x0 T) + ∫ s in t..T, (fderiv ℝ f₀ (x0 s)).adjoint (p s)) := by
  dsimp only [linearAdjointTraj]
  have h := (existsUnique_linearAdjoint f₀ Φ x0 T hT hf₀ hx0).choose_spec
  exact ⟨h.1, h.2.1, fun t ht ↦ by simpa only [add_zero] using h.2.2.1 t ht⟩

/-- Pointwise evaluation of `PaperLib.Dynamics.linearAdjointTraj` on `[0, T]`. -/
theorem linearAdjointTraj_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (f₀ : E → E) (Φ : E → ℝ) (x0 : ℝ → E) (T : ℝ) (hT : 0 ≤ T)
    (hf₀ : ContDiff ℝ 1 f₀) (hx0 : ContinuousOn x0 (Icc 0 T)) {t : ℝ} (ht : t ∈ Icc 0 T) :
    linearAdjointTraj f₀ Φ x0 T hT hf₀ hx0 t = -gradient Φ (x0 T) +
      ∫ s in t..T, (fderiv ℝ f₀ (x0 s)).adjoint (linearAdjointTraj f₀ Φ x0 T hT hf₀ hx0 s) :=
  (linearAdjointTraj_def f₀ Φ x0 T hT hf₀ hx0).2.2 t ht

/-- Terminal condition `linearAdjointTraj ... T = -gradient Φ (x0 T)`. -/
theorem linearAdjointTraj_terminal {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (f₀ : E → E) (Φ : E → ℝ) (x0 : ℝ → E) (T : ℝ) (hT : 0 ≤ T)
    (hf₀ : ContDiff ℝ 1 f₀) (hx0 : ContinuousOn x0 (Icc 0 T)) :
    linearAdjointTraj f₀ Φ x0 T hT hf₀ hx0 T = -gradient Φ (x0 T) :=
  (existsUnique_linearAdjoint f₀ Φ x0 T hT hf₀ hx0).choose_spec.2.1

/-- Continuity of `PaperLib.Dynamics.linearAdjointTraj` on `[0, T]`. -/
theorem continuousOn_linearAdjointTraj {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (f₀ : E → E) (Φ : E → ℝ) (x0 : ℝ → E) (T : ℝ) (hT : 0 ≤ T)
    (hf₀ : ContDiff ℝ 1 f₀) (hx0 : ContinuousOn x0 (Icc 0 T)) :
    ContinuousOn (linearAdjointTraj f₀ Φ x0 T hT hf₀ hx0) (Icc 0 T) :=
  (existsUnique_linearAdjoint f₀ Φ x0 T hT hf₀ hx0).choose_spec.1.continuousOn.mono
    (by rw [uIcc_of_le hT])

/-- Backward integral equation satisfied by `PaperLib.Dynamics.linearAdjointTraj` on `[0, T]`. -/
theorem linearAdjointTraj_eq_intervalIntegral {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (f₀ : E → E) (Φ : E → ℝ) (x0 : ℝ → E) (T : ℝ)
    (hT : 0 ≤ T) (hf₀ : ContDiff ℝ 1 f₀) (hx0 : ContinuousOn x0 (Icc 0 T)) :
    ∀ t ∈ Icc 0 T, linearAdjointTraj f₀ Φ x0 T hT hf₀ hx0 t = -gradient Φ (x0 T) +
      ∫ s in t..T, (fderiv ℝ f₀ (x0 s)).adjoint (linearAdjointTraj f₀ Φ x0 T hT hf₀ hx0 s) :=
  fun t ht ↦ (linearAdjointTraj_def f₀ Φ x0 T hT hf₀ hx0).2.2 t ht

/-- Almost-everywhere differential equation on `[0, T]` for
`PaperLib.Dynamics.linearAdjointTraj`. -/
theorem ae_hasDerivAt_linearAdjointTraj {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (f₀ : E → E) (Φ : E → ℝ) (x0 : ℝ → E) (T : ℝ)
    (hT : 0 ≤ T) (hf₀ : ContDiff ℝ 1 f₀) (hx0 : ContinuousOn x0 (Icc 0 T)) :
    ∀ᵐ t ∂volume.restrict (Icc 0 T), HasDerivAt (linearAdjointTraj f₀ Φ x0 T hT hf₀ hx0)
      (-(fderiv ℝ f₀ (x0 t)).adjoint (linearAdjointTraj f₀ Φ x0 T hT hf₀ hx0 t)) t := by
  simpa only [linearAdjointTraj, sub_zero] using
    (existsUnique_linearAdjoint f₀ Φ x0 T hT hf₀ hx0).choose_spec.2.2.2.1

/-- Uniqueness of continuous solutions to the backward adjoint equation on `[0, T]`. -/
theorem eqOn_linearAdjointTraj_of_eq_intervalIntegral {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f₀ : E → E} {Φ : E → ℝ} {x0 : ℝ → E} {T : ℝ}
    (hT : 0 ≤ T) (hf₀ : ContDiff ℝ 1 f₀) (hx0 : ContinuousOn x0 (Icc 0 T)) {q : ℝ → E}
    (hq : ContinuousOn q (Icc 0 T)) (hsol : ∀ t ∈ Icc 0 T,
      q t = -gradient Φ (x0 T) + ∫ s in t..T, (fderiv ℝ f₀ (x0 s)).adjoint (q s)) :
    EqOn q (linearAdjointTraj f₀ Φ x0 T hT hf₀ hx0) (Icc 0 T) :=
  (existsUnique_linearAdjoint f₀ Φ x0 T hT hf₀ hx0).choose_spec.2.2.2.2 q hq fun t ht ↦ by
    simpa only [add_zero] using hsol t ht

/-- **First-order variational adjoint duality identity** on `[0, T]`. -/
theorem linearAdjoint_inner_linearVarTraj {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (f₀ g : E → E) (Φ : E → ℝ) (x0 : ℝ → E)
    (u : ℝ → ℝ) (T : ℝ) (hT : 0 ≤ T) (hf₀ : ContDiff ℝ 1 f₀) (hg : Continuous g)
    (hx0 : ContinuousOn x0 (Icc 0 T)) (hu_meas : AEStronglyMeasurable u (volume.restrict (Icc 0 T)))
    (hu_bd : ∃ M_U, ∀ t ∈ Icc 0 T, |u t| ≤ M_U) :
    inner ℝ (linearAdjointTraj f₀ Φ x0 T hT hf₀ hx0 T)
        (linearVarTraj f₀ g x0 u T hT hf₀ hg hx0 hu_meas hu_bd T) =
      ∫ t in (0 : ℝ)..T, u t * inner ℝ (linearAdjointTraj f₀ Φ x0 T hT hf₀ hx0 t) (g (x0 t)) := by
  have hdual := ODE.inner_adjoint_sub_eq_integral hT
    (aestronglyMeasurable_jacobian_along hf₀ hx0) (integrableOn_norm_jacobian_along hf₀ hx0)
    (integrableOn_smul_along hg hx0 hu_meas hu_bd) (integrableOn_zero (μ := volume))
    (continuousOn_linearVarTraj f₀ g x0 u T hT hf₀ hg hx0 hu_meas hu_bd)
    (continuousOn_linearAdjointTraj f₀ Φ x0 T hT hf₀ hx0)
    (fun t ht ↦ by
      rw [linearVarTraj_initial, zero_add]
      exact linearVarTraj_eq_intervalIntegral f₀ g x0 u T hT hf₀ hg hx0 hu_meas hu_bd t ht)
    (fun t ht ↦ by
      rw [linearAdjointTraj_terminal]
      simpa only [add_zero] using linearAdjointTraj_eq_intervalIntegral f₀ Φ x0 T hT hf₀ hx0 t ht)
  rw [linearVarTraj_initial, inner_zero_right, sub_zero] at hdual; rw [hdual]
  exact intervalIntegral.integral_congr fun t _ ↦ by
    rw [inner_zero_left, sub_zero, inner_smul_right]

end LinearSensitivity

/-! ### Uniform $\mathcal{O}(\epsilon)$ and $\mathcal{O}(\epsilon^2)$ perturbation bounds -/
section PerturbationSuboptimality
private lemma exists_bound_norm_on_closedBall {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [SeminormedAddCommGroup F]
    {φ : E → F} (hφ : Continuous φ) (R : ℝ) :
    ∃ M ≥ 0, ∀ x ∈ Metric.closedBall (0 : E) R, ‖φ x‖ ≤ M := by
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : E) R).exists_bound_of_continuousOn hφ.continuousOn
  exact ⟨max M 0, le_max_right M 0, fun x hx ↦ (hM x hx).trans (le_max_left M 0)⟩

private lemma lipschitzOn_closedBall_of_contDiff {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {ψ : E → F} (hψ : ContDiff ℝ 1 ψ) (R : ℝ) :
    ∃ L ≥ 0, ∀ x ∈ Metric.closedBall (0 : E) R, ∀ y ∈ Metric.closedBall (0 : E) R,
      ‖ψ x - ψ y‖ ≤ L * ‖x - y‖ := by
  obtain ⟨L, hL0, hL⟩ := exists_bound_norm_on_closedBall (hψ.continuous_fderiv one_ne_zero) R
  exact ⟨L, hL0, fun x hx y hy ↦ (convex_closedBall (0 : E) R).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ ↦ hψ.differentiable one_ne_zero z) (fun z hz ↦ hL z hz) hy hx⟩

private lemma truncField_regular {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {f : E → E} (hf : ContDiff ℝ 1 f) {R : ℝ} (hR : 0 < R) :
    ∃ M L, 0 ≤ M ∧ 0 ≤ L ∧
      (∀ x, ‖(⟨R, R + 1, hR, by linarith⟩ : ContDiffBump (0 : E)) x • f x‖ ≤ M) ∧
      (∀ x y, ‖(⟨R, R + 1, hR, by linarith⟩ : ContDiffBump (0 : E)) x • f x -
        (⟨R, R + 1, hR, by linarith⟩ : ContDiffBump (0 : E)) y • f y‖ ≤ L * ‖x - y‖) ∧
      (∀ x ∈ Metric.closedBall (0 : E) R,
        (⟨R, R + 1, hR, by linarith⟩ : ContDiffBump (0 : E)) x • f x = f x) := by
  obtain ⟨M, L, h⟩ := exists_isRegularControlField_cutoffControlField
    (f := fun q : E × Unit ↦ f q.1) (hf.continuous.comp continuous_fst) (fun _ ↦ hf)
    ((hf.continuous_fderiv one_ne_zero).comp continuous_fst) hR
  exact ⟨M, L, h.nonneg_bound, h.nonneg_lip, fun x ↦ h.norm_le x (),
    fun x y ↦ h.lipschitz_state x y (),
    fun x hx ↦ cutoffControlField_eq_of_mem_closedBall (fun q : E × Unit ↦ f q.1) hR
      (q := (x, ())) hx⟩

private lemma isCaratheodoryLipschitzOn_constField {E : Type*} [NormedAddCommGroup E]
    {f : E → E} {M L T : ℝ} (hT : 0 ≤ T) (hL : 0 ≤ L)
    (hbd : ∀ x, ‖f x‖ ≤ M) (hlip : ∀ x y, ‖f x - f y‖ ≤ L * ‖x - y‖) :
    ODE.IsCaratheodoryLipschitzOn (fun _ x ↦ f x) 0 T (fun _ ↦ L) :=
  ⟨hT, integrableOn_const (hs := measure_Icc_lt_top.ne), Eventually.of_forall fun _ ↦ hL,
    fun _ ↦ aestronglyMeasurable_const,
    (integrableOn_const (C := M) (hs := measure_Icc_lt_top.ne)).mono'
      aestronglyMeasurable_const (Eventually.of_forall fun _ ↦ hbd 0),
    Eventually.of_forall fun _ x y ↦ hlip x y⟩

private lemma intervalIntegral_abs_mul_norm_le {E : Type*} [NormedAddCommGroup E]
    {u : ℝ → ℝ} {φ : ℝ → E} {T t M_U M_φ : ℝ} (ht : t ∈ Icc 0 T) (hMU : 0 ≤ M_U) (hMφ : 0 ≤ M_φ)
    (hu_m : AEStronglyMeasurable u (volume.restrict (Icc 0 T))) (hu_bd : ∀ s ∈ Icc 0 T, |u s| ≤ M_U)
    (hφ_c : ContinuousOn φ (Icc 0 T)) (hφ_bd : ∀ s ∈ Icc 0 T, ‖φ s‖ ≤ M_φ) :
    (∫ s in (0 : ℝ)..t, |u s| * ‖φ s‖) ≤ T * M_U * M_φ := by
  have hint_T : IntegrableOn (fun s ↦ |u s| * ‖φ s‖) (Icc 0 T) :=
    (integrableOn_const (C := M_U * M_φ) (hs := measure_Icc_lt_top.ne)).mono'
      ((hu_m.norm.congr (Eventually.of_forall fun _ ↦ Real.norm_eq_abs _)).mul
        (hφ_c.norm.aestronglyMeasurable measurableSet_Icc))
      (by filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
          refine real_norm_le ?_; rw [abs_of_nonneg (by positivity)]
          exact mul_le_mul (hu_bd s hs) (hφ_bd s hs) (norm_nonneg _) hMU)
  have hint : IntervalIntegrable (fun s ↦ |u s| * ‖φ s‖) volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
      (hint_T.mono_set (Icc_subset_Icc_right ht.2))
  have hmono := intervalIntegral.integral_mono_on ht.1 hint intervalIntegrable_const
    (fun s hs ↦ mul_le_mul (hu_bd s ⟨hs.1, hs.2.trans ht.2⟩)
      (hφ_bd s ⟨hs.1, hs.2.trans ht.2⟩) (norm_nonneg _) hMU)
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hmono
  exact hmono.trans (by nlinarith [ht.2, show (0 : ℝ) ≤ M_U * M_φ by positivity])

/-- **Uniform $\mathcal{O}(\epsilon)$ and $\mathcal{O}(\epsilon^2)$ regular perturbation expansion
constants on `Metric.closedBall 0 R`.** -/
theorem exists_perturbed_expansion_constants
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {f₀ g : E → E} {Φ : E → ℝ} {R T M_U : ℝ}
    (hR : 0 < R) (hf₀ : ContDiff ℝ 2 f₀) (hg : ContDiff ℝ 1 g) (hΦ : ContDiff ℝ 2 Φ)
    (hT : 0 ≤ T) (hMU : 0 ≤ M_U) :
    ∃ C₁ C₂ C₃ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ 0 ≤ C₃ ∧
      ∀ (x₀ : E) (x0 : ℝ → E) (hx0_cont : ContinuousOn x0 (Icc 0 T)),
        (∀ t ∈ Icc 0 T, x0 t = x₀ + ∫ s in (0 : ℝ)..t, f₀ (x0 s)) →
        (∀ t ∈ Icc 0 T, x0 t ∈ Metric.closedBall (0 : E) R) →
        ∀ (ε : ℝ) (u : ℝ → ℝ) (hu_meas : AEStronglyMeasurable u (volume.restrict (Icc 0 T)))
          (hu_bd : ∀ t ∈ Icc 0 T, |u t| ≤ M_U) (x_eps : ℝ → E), ContinuousOn x_eps (Icc 0 T) →
          (∀ t ∈ Icc 0 T,
            x_eps t = x₀ + ∫ s in (0 : ℝ)..t, (f₀ (x_eps s) + (ε * u s) • g (x_eps s))) →
          (∀ t ∈ Icc 0 T, x_eps t ∈ Metric.closedBall (0 : E) R) →
          (∀ t ∈ Icc 0 T, ‖x_eps t - x0 t‖ ≤ C₁ * |ε|) ∧
          (∀ t ∈ Icc 0 T,
            ‖x_eps t - (x0 t + ε • linearVarTraj f₀ g x0 u T hT (hf₀.of_le one_le_two)
              hg.continuous hx0_cont hu_meas ⟨M_U, hu_bd⟩ t)‖ ≤ C₂ * ε ^ 2) ∧
          |Φ (x_eps T) - (Φ (x0 T) -
            ε * inner ℝ (linearAdjointTraj f₀ Φ x0 T hT (hf₀.of_le one_le_two) hx0_cont T)
              (linearVarTraj f₀ g x0 u T hT (hf₀.of_le one_le_two)
                hg.continuous hx0_cont hu_meas ⟨M_U, hu_bd⟩ T))| ≤ C₃ * ε ^ 2 ∧
          |Φ (x_eps T) - (Φ (x0 T) -
            ε * ∫ t in (0 : ℝ)..T,
              u t * inner ℝ (linearAdjointTraj f₀ Φ x0 T hT (hf₀.of_le one_le_two) hx0_cont t)
                (g (x0 t)))| ≤ C₃ * ε ^ 2 := by
  let hf₀₁ : ContDiff ℝ 1 f₀ := hf₀.of_le one_le_two
  obtain ⟨M_cut, L_cut, _, hLcut0, hfcut_bd, hfcut_lip, hfcut_eq⟩ := truncField_regular hf₀₁ hR
  obtain ⟨M_g, hMg0, hg_bd⟩ := exists_bound_norm_on_closedBall hg.continuous R
  obtain ⟨L_g, _, hg_lip⟩ := lipschitzOn_closedBall_of_contDiff hg R
  obtain ⟨L_f, hLf0, hf_df_bd⟩ :=
    exists_bound_norm_on_closedBall (hf₀₁.continuous_fderiv one_ne_zero) R
  obtain ⟨H_f, hHf0, hf_df_lip⟩ :=
    lipschitzOn_closedBall_of_contDiff ((contDiff_succ_iff_fderiv (n := 1)).mp hf₀).2.2 R
  obtain ⟨M_Φ, hMΦ0, hΦ_grad_bd⟩ := exists_bound_norm_on_closedBall
    ((InnerProductSpace.toDual ℝ E).symm.continuous.comp (hΦ.continuous_fderiv (by decide))) R
  obtain ⟨L_Φ, hLΦ0, hΦ_df_lip⟩ :=
    lipschitzOn_closedBall_of_contDiff ((contDiff_succ_iff_fderiv (n := 1)).mp hΦ).2.2 R
  let C₁ : ℝ := T * M_U * M_g * Real.exp (T * L_cut)
  let C₂ : ℝ := T * (H_f * C₁ ^ 2 + M_U * L_g * C₁) * Real.exp (T * L_f)
  let C₃ : ℝ := L_Φ * C₁ ^ 2 + M_Φ * C₂
  refine ⟨C₁, C₂, C₃, by positivity, by positivity, by positivity,
    fun x₀ x0 hx0_cont hx0_sol hx0_cb ε u hu_meas hu_bd x_eps hxε_cont hxε_sol hxε_cb ↦ ?_⟩
  let χ : ContDiffBump (0 : E) := ⟨R, R + 1, hR, by linarith⟩
  let f_tr : E → E := fun y ↦ χ y • f₀ y
  have hftr_car := isCaratheodoryLipschitzOn_constField hT hLcut0 hfcut_bd hfcut_lip
  have hεu_meas := hu_meas.const_mul ε
  have hεu_bd' : ∀ t ∈ Icc 0 T, |ε * u t| ≤ |ε| * M_U := fun t ht ↦ by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hu_bd t ht) (abs_nonneg ε)
  have hεu_bd : ∃ M, ∀ t ∈ Icc 0 T, |ε * u t| ≤ M := ⟨|ε| * M_U, hεu_bd'⟩
  have hfε_int : IntegrableOn (fun s ↦ f₀ (x_eps s) + (ε * u s) • g (x_eps s)) (Icc 0 T) :=
    ((hf₀.continuous.comp_continuousOn hxε_cont).integrableOn_Icc).add
      (integrableOn_smul_along hg.continuous hxε_cont hεu_meas hεu_bd)
  have hx0_0 : x0 0 = x₀ := by
    simpa only [intervalIntegral.integral_same, add_zero] using hx0_sol 0 (left_mem_Icc.mpr hT)
  have hxε_0 : x_eps 0 = x₀ := by
    simpa only [intervalIntegral.integral_same, add_zero] using hxε_sol 0 (left_mem_Icc.mpr hT)
  have h_err1 : ∀ t ∈ Icc 0 T, ‖x_eps t - x0 t‖ ≤ C₁ * |ε| := fun t ht ↦ by
    have hgr := ODE.norm_sub_le_of_eq_add_intervalIntegral
      (f₂ := fun s y ↦ f₀ y + (ε * u s) • g y) hftr_car hx0_cont hxε_cont hfε_int
      (fun r hr ↦ by
        rw [hx0_0, hx0_sol r hr]; congr 1; refine intervalIntegral.integral_congr fun s hs ↦ ?_
        rw [uIcc_of_le hr.1] at hs
        exact (hfcut_eq (x0 s) (hx0_cb s ⟨hs.1, hs.2.trans hr.2⟩)).symm)
      (fun r hr ↦ by rw [hxε_0]; exact hxε_sol r hr) t ht
    rw [hx0_0, hxε_0, sub_self, norm_zero, zero_add] at hgr
    have hint_le : (∫ s in (0 : ℝ)..t,
        ‖f_tr (x_eps s) - (f₀ (x_eps s) + (ε * u s) • g (x_eps s))‖) ≤
        T * M_U * M_g * |ε| := by
      rw [intervalIntegral.integral_congr (fun s hs ↦ by
        rw [uIcc_of_le ht.1] at hs; dsimp only [f_tr]
        rw [hfcut_eq (x_eps s) (hxε_cb s ⟨hs.1, hs.2.trans ht.2⟩), add_comm,
          sub_add_cancel_right, norm_neg, norm_smul, Real.norm_eq_abs] :
        EqOn (fun s ↦ ‖f_tr (x_eps s) - (f₀ (x_eps s) + (ε * u s) • g (x_eps s))‖)
          (fun s ↦ |(ε * u s)| * ‖g (x_eps s)‖) (uIcc 0 t))]
      exact (intervalIntegral_abs_mul_norm_le ht (by positivity) hMg0 hεu_meas hεu_bd'
        (hg.continuous.comp_continuousOn hxε_cont)
        (fun s hs ↦ hg_bd (x_eps s) (hxε_cb s hs))).trans_eq (by ring)
    have hexp_le : Real.exp (∫ _ in (0 : ℝ)..t, L_cut) ≤ Real.exp (T * L_cut) := by
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ht.2 hLcut0)
    rw [norm_sub_rev]
    exact hgr.trans ((mul_le_mul hint_le hexp_le (Real.exp_nonneg _) (by positivity)).trans_eq
      (by dsimp only [C₁]; ring))
  let x1 := linearVarTraj f₀ g x0 u T hT hf₀₁ hg.continuous hx0_cont hu_meas ⟨M_U, hu_bd⟩
  let z : ℝ → E := fun t ↦ x0 t + ε • x1 t
  have hz_cont : ContinuousOn z (Icc 0 T) := hx0_cont.add (continuousOn_const.smul
    (continuousOn_linearVarTraj f₀ g x0 u T hT hf₀₁ hg.continuous hx0_cont hu_meas ⟨M_U, hu_bd⟩))
  have hz_0 : z 0 = x₀ := by
    dsimp only [z, x1]; rw [hx0_0, linearVarTraj_initial, smul_zero, add_zero]
  let A : ℝ → E →L[ℝ] E := fun s ↦ fderiv ℝ f₀ (x0 s)
  let w : ℝ → E := fun s ↦ f₀ (x0 s) - A s (x0 s) + (ε * u s) • g (x0 s)
  have hw_int : IntegrableOn w (Icc 0 T) :=
    (((hf₀.continuous.comp_continuousOn hx0_cont).sub (((hf₀₁.continuous_fderiv
      one_ne_zero).comp_continuousOn hx0_cont).clm_apply hx0_cont)).integrableOn_Icc).add
      (integrableOn_smul_along hg.continuous hx0_cont hεu_meas hεu_bd)
  have hlin_car : ODE.IsCaratheodoryLipschitzOn (fun s y ↦ A s y + w s) 0 T (fun s ↦ ‖A s‖) :=
    ODE.isCaratheodoryLipschitzOn_linear hT (aestronglyMeasurable_jacobian_along hf₀₁ hx0_cont)
      (integrableOn_norm_jacobian_along hf₀₁ hx0_cont) hw_int
  have h_err2 : ∀ t ∈ Icc 0 T, ‖x_eps t - z t‖ ≤ C₂ * ε ^ 2 := fun t ht ↦ by
    have hz_sol : ∀ r ∈ Icc 0 T, z r = z 0 + ∫ s in (0 : ℝ)..r, (A s (z s) + w s) := fun r hr ↦ by
      simp_rw [fun s ↦ (by dsimp only [z, w]; rw [map_add, map_smul, smul_add, smul_smul]; abel :
        A s (z s) + w s = f₀ (x0 s) + ε • (A s (x1 s) + u s • g (x0 s)))]
      have hi1 : IntervalIntegrable (fun s ↦ f₀ (x0 s)) volume 0 r :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le hr.1).mpr
          ((hf₀.continuous.comp_continuousOn hx0_cont).integrableOn_Icc.mono_set
            (Icc_subset_Icc_right hr.2))
      have hi2 : IntervalIntegrable (fun s ↦ A s (x1 s) + u s • g (x0 s)) volume 0 r :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le hr.1).mpr
          (((linearVarField f₀ g x0 u T hT hf₀₁ hg.continuous hx0_cont hu_meas
            ⟨M_U, hu_bd⟩).integrableOn_comp (continuousOn_linearVarTraj f₀ g x0 u T hT hf₀₁
              hg.continuous hx0_cont hu_meas ⟨M_U, hu_bd⟩)).mono_set (Icc_subset_Icc_right hr.2))
      dsimp only [A, x1] at hi2; rw [hz_0]; dsimp only [z, x1, A]
      rw [hx0_sol r hr, linearVarTraj_eq_intervalIntegral f₀ g x0 u T hT hf₀₁ hg.continuous
        hx0_cont hu_meas ⟨M_U, hu_bd⟩ r hr, ← intervalIntegral.integral_smul, add_assoc]
      congr 1; exact (intervalIntegral.integral_add hi1 (hi2.smul ε)).symm
    have hgr := ODE.norm_sub_le_of_eq_add_intervalIntegral
      (f₂ := fun s y ↦ f₀ y + (ε * u s) • g y) hlin_car hz_cont hxε_cont hfε_int
      hz_sol (fun r hr ↦ by rw [hxε_0]; exact hxε_sol r hr) t ht
    rw [hz_0, hxε_0, sub_self, norm_zero, zero_add] at hgr
    have hint_le : (∫ s in (0 : ℝ)..t,
        ‖(A s (x_eps s) + w s) - (f₀ (x_eps s) + (ε * u s) • g (x_eps s))‖) ≤
        T * (H_f * C₁ ^ 2 + M_U * L_g * C₁) * ε ^ 2 := by
      have hint_m : IntervalIntegrable (fun s ↦
          ‖(A s (x_eps s) + w s) - (f₀ (x_eps s) + (ε * u s) • g (x_eps s))‖) volume 0 t :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr (IntegrableOn.mono_set
          (((hlin_car.integrableOn_comp hxε_cont).sub hfε_int).norm) (Icc_subset_Icc_right ht.2))
      have hmono := intervalIntegral.integral_mono_on ht.1 hint_m
        (intervalIntegrable_const (c := (H_f * C₁ ^ 2 + M_U * L_g * C₁) * ε ^ 2)) fun s hs ↦ by
          have hs_Icc : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
          rw [show (A s (x_eps s) + w s) - (f₀ (x_eps s) + (ε * u s) • g (x_eps s)) =
              -(f₀ (x_eps s) - f₀ (x0 s) - fderiv ℝ f₀ (x0 s) (x_eps s - x0 s)) +
                (ε * u s) • (g (x0 s) - g (x_eps s)) by
            dsimp only [A, w]; rw [map_sub, smul_sub]; abel]
          have h1 : ‖-(f₀ (x_eps s) - f₀ (x0 s) - fderiv ℝ f₀ (x0 s) (x_eps s - x0 s))‖ ≤
              H_f * C₁ ^ 2 * ε ^ 2 := by
            rw [norm_neg]
            exact ((norm_sub_fderiv_le_of_lipschitzOn_fderiv (convex_closedBall (0 : E) R) hf₀
              hf_df_lip (x0 s) (hx0_cb s hs_Icc) (x_eps s) (hxε_cb s hs_Icc)).trans
              (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
                (h_err1 s hs_Icc) 2) hHf0)).trans_eq (by rw [mul_pow, sq_abs]; ring)
          have h2 : ‖(ε * u s) • (g (x0 s) - g (x_eps s))‖ ≤ M_U * L_g * C₁ * ε ^ 2 := by
            rw [norm_smul, Real.norm_eq_abs, abs_mul]
            have hgl := hg_lip (x0 s) (hx0_cb s hs_Icc) (x_eps s) (hxε_cb s hs_Icc)
            rw [norm_sub_rev (x0 s) (x_eps s)] at hgl
            have hle : |ε| * |u s| * ‖g (x0 s) - g (x_eps s)‖ ≤ |ε| * M_U * (L_g * (C₁ * |ε|)) :=
              mul_le_mul (mul_le_mul_of_nonneg_left (hu_bd s hs_Icc) (abs_nonneg ε))
                (hgl.trans (mul_le_mul_of_nonneg_left (h_err1 s hs_Icc) ‹0 ≤ L_g›))
                (norm_nonneg _) (by positivity)
            exact hle.trans_eq (by rw [show |ε| * M_U * (L_g * (C₁ * |ε|)) =
              M_U * L_g * C₁ * (|ε| * |ε|) by ring, ← sq, sq_abs])
          exact (norm_add_le _ _).trans (by linarith)
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hmono
      have hnn : 0 ≤ (H_f * C₁ ^ 2 + M_U * L_g * C₁) * ε ^ 2 := by positivity
      exact hmono.trans (by nlinarith [ht.2])
    have hexp_le : Real.exp (∫ s in (0 : ℝ)..t, ‖A s‖) ≤ Real.exp (T * L_f) := by
      refine Real.exp_le_exp.mpr ?_
      have hiA : IntervalIntegrable (fun s ↦ ‖A s‖) volume 0 t :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
          ((integrableOn_norm_jacobian_along hf₀₁ hx0_cont).mono_set (Icc_subset_Icc_right ht.2))
      have hmono := intervalIntegral.integral_mono_on ht.1 hiA intervalIntegrable_const
        fun s hs ↦ hf_df_bd (x0 s) (hx0_cb s ⟨hs.1, hs.2.trans ht.2⟩)
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hmono
      exact hmono.trans (mul_le_mul_of_nonneg_right ht.2 hLf0)
    rw [norm_sub_rev]
    exact hgr.trans ((mul_le_mul hint_le hexp_le (Real.exp_nonneg _) (by positivity)).trans_eq
      (by dsimp only [C₂]; ring))
  let p0 := linearAdjointTraj f₀ Φ x0 T hT hf₀₁ hx0_cont
  have h_err3 : |Φ (x_eps T) - (Φ (x0 T) - ε * inner ℝ (p0 T) (x1 T))| ≤ C₃ * ε ^ 2 := by
    have hT_Icc : T ∈ Icc 0 T := right_mem_Icc.mpr hT
    have hid : Φ (x_eps T) - (Φ (x0 T) - ε * inner ℝ (p0 T) (x1 T)) =
        (Φ (x_eps T) - Φ (x0 T) - inner ℝ (gradient Φ (x0 T)) (x_eps T - x0 T)) +
          inner ℝ (gradient Φ (x0 T)) (x_eps T - z T) := by
      dsimp only [z, p0]
      rw [linearAdjointTraj_terminal, inner_neg_left, inner_sub_right, inner_sub_right,
        inner_add_right, inner_smul_right]; ring
    have hgrad_lip : ∀ x ∈ Metric.closedBall (0 : E) R, ∀ y ∈ Metric.closedBall (0 : E) R,
        ‖gradient Φ x - gradient Φ y‖ ≤ L_Φ * ‖x - y‖ := fun x hx y hy ↦ by
      rw [gradient, gradient, ← map_sub, LinearIsometryEquiv.norm_map]; exact hΦ_df_lip x hx y hy
    have h1 : |Φ (x_eps T) - Φ (x0 T) - inner ℝ (gradient Φ (x0 T)) (x_eps T - x0 T)| ≤
        L_Φ * C₁ ^ 2 * ε ^ 2 :=
      ((abs_sub_inner_gradient_le_of_lipschitzOn_gradient (convex_closedBall (0 : E) R)
        hΦ hgrad_lip (x0 T) (hx0_cb T hT_Icc) (x_eps T) (hxε_cb T hT_Icc)).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
          (h_err1 T hT_Icc) 2) hLΦ0)).trans_eq (by rw [mul_pow, sq_abs]; ring)
    have h2 : |inner ℝ (gradient Φ (x0 T)) (x_eps T - z T)| ≤ M_Φ * C₂ * ε ^ 2 :=
      ((abs_real_inner_le_norm _ _).trans (mul_le_mul (hΦ_grad_bd (x0 T) (hx0_cb T hT_Icc))
        (h_err2 T hT_Icc) (norm_nonneg _) hMΦ0)).trans_eq (by ring)
    rw [hid]; exact (abs_add_le _ _).trans (by dsimp only [C₃]; linarith)
  refine ⟨h_err1, h_err2, h_err3, ?_⟩
  rwa [linearAdjoint_inner_linearVarTraj f₀ g Φ x0 u T hT hf₀₁ hg.continuous hx0_cont
    hu_meas ⟨M_U, hu_bd⟩] at h_err3

/-- **Small-`ε` existence and uniqueness of bounded perturbed trajectories.** -/
theorem exists_bounded_perturbedTraj
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {f₀ g : E → E} {R₀ R T M_U : ℝ} (hR₀ : 0 < R₀) (hR : R₀ < R) (hT : 0 ≤ T)
    (hf₀ : ContDiff ℝ 1 f₀) (hg : ContDiff ℝ 1 g) (x₀ : E) (x0 : ℝ → E)
    (hx0_cont : ContinuousOn x0 (Icc 0 T))
    (hx0_sol : ∀ t ∈ Icc 0 T, x0 t = x₀ + ∫ s in (0 : ℝ)..t, f₀ (x0 s))
    (hx0_bd : ∀ t ∈ Icc 0 T, ‖x0 t‖ < R₀) :
    ∃ ε₀ > 0, ∀ (ε : ℝ), |ε| ≤ ε₀ →
      ∀ (u : ℝ → ℝ), AEStronglyMeasurable u (volume.restrict (Icc 0 T)) →
        (∀ t ∈ Icc 0 T, |u t| ≤ M_U) →
        ∃ x_eps : ℝ → E, ContinuousOn x_eps (Icc 0 T) ∧
          (∀ t ∈ Icc 0 T,
            x_eps t = x₀ + ∫ s in (0 : ℝ)..t, (f₀ (x_eps s) + (ε * u s) • g (x_eps s))) ∧
          (∀ t ∈ Icc 0 T, x_eps t ∈ Metric.ball (0 : E) R) ∧
          ∀ y : ℝ → E, ContinuousOn y (Icc 0 T) →
            (∀ t ∈ Icc 0 T, y t = x₀ + ∫ s in (0 : ℝ)..t, (f₀ (y s) + (ε * u s) • g (y s))) →
            (∀ t ∈ Icc 0 T, y t ∈ Metric.ball (0 : E) R) → EqOn y x_eps (Icc 0 T) := by
  have hR_pos : 0 < R := hR₀.trans hR
  obtain ⟨M_f, L_f, _, hLf0, hf_bd, hf_lip, hf_eq⟩ := truncField_regular hf₀ hR_pos
  obtain ⟨M_g, L_g, hMg0, _, hg_bd, hg_lip, hg_eq⟩ := truncField_regular hg hR_pos
  let χ : ContDiffBump (0 : E) := ⟨R, R + 1, hR_pos, by linarith⟩
  let f_tr : E → E := fun y ↦ χ y • f₀ y
  let g_tr : E → E := fun y ↦ χ y • g y
  have hg_tr_cont : Continuous g_tr := χ.continuous.smul hg.continuous
  let M_U' : ℝ := max M_U (0 : ℝ)
  let K : ℝ := T * M_U' * M_g * Real.exp (T * L_f) + 1
  have hK : 0 < K := by positivity
  refine ⟨(R - R₀) / (2 * K), by positivity, fun ε hε u hu_meas hu_bd ↦ ?_⟩
  let L_tot : ℝ := L_f + |ε| * M_U' * L_g
  let F_tr : ℝ → E → E := fun s y ↦ f_tr y + (ε * u s) • g_tr y
  have hF_car : ODE.IsCaratheodoryLipschitzOn F_tr 0 T (fun _ ↦ L_tot) := by
    refine ⟨hT, integrableOn_const (hs := measure_Icc_lt_top.ne),
      Eventually.of_forall fun _ ↦ by positivity,
      fun y ↦ aestronglyMeasurable_const.add
        ((hu_meas.const_mul ε).smul aestronglyMeasurable_const),
      (integrableOn_const (C := M_f + |ε| * M_U' * M_g)
        (hs := measure_Icc_lt_top.ne)).mono'
        (aestronglyMeasurable_const.add ((hu_meas.const_mul ε).smul aestronglyMeasurable_const))
        ?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      have hg0 : ‖(ε * u s) • g_tr 0‖ ≤ |ε| * M_U' * M_g := by
        rw [norm_smul, Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (mul_le_mul_of_nonneg_left ((hu_bd s hs).trans (le_max_left _ _))
          (abs_nonneg ε)) (hg_bd 0) (norm_nonneg _) (by positivity)
      exact (norm_add_le (f_tr 0) _).trans (add_le_add (hf_bd 0) hg0)
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs x y
      rw [show F_tr s x - F_tr s y = (f_tr x - f_tr y) + (ε * u s) • (g_tr x - g_tr y) by
        dsimp only [F_tr]; rw [smul_sub]; abel]
      refine (norm_add_le _ _).trans ?_; rw [norm_smul, Real.norm_eq_abs, abs_mul]
      have hle : ‖f_tr x - f_tr y‖ + |ε| * |u s| * ‖g_tr x - g_tr y‖ ≤
          L_f * ‖x - y‖ + |ε| * M_U' * (L_g * ‖x - y‖) :=
        add_le_add (hf_lip x y) (mul_le_mul (mul_le_mul_of_nonneg_left
          ((hu_bd s hs).trans (le_max_left _ _)) (abs_nonneg ε)) (hg_lip x y)
          (norm_nonneg _) (by positivity))
      exact hle.trans_eq (by dsimp only [L_tot]; ring)
  have hf_car := isCaratheodoryLipschitzOn_constField hT hLf0 hf_bd hf_lip
  let x_eps : ℝ → E := hF_car.forwardSol x₀
  have hxε_cont : ContinuousOn x_eps (Icc 0 T) := hF_car.continuousOn_forwardSol x₀
  have hxε_tr : ∀ t ∈ Icc 0 T, x_eps t = x₀ + ∫ s in (0 : ℝ)..t, F_tr s (x_eps s) :=
    hF_car.forwardSol_eq_add_intervalIntegral x₀
  have hxε_0 : x_eps 0 = x₀ := hF_car.forwardSol_initial x₀
  have hx0_0 : x0 0 = x₀ := by
    simpa only [intervalIntegral.integral_same, add_zero] using hx0_sol 0 (left_mem_Icc.mpr hT)
  have hxε_ball : ∀ t ∈ Icc 0 T, x_eps t ∈ Metric.ball (0 : E) R := fun t ht ↦ by
    have hgr := ODE.norm_sub_le_of_eq_add_intervalIntegral
      (f₂ := F_tr) hf_car hx0_cont hxε_cont (hF_car.integrableOn_comp hxε_cont)
      (fun r hr ↦ by
        rw [hx0_0, hx0_sol r hr]; congr 1; refine intervalIntegral.integral_congr fun s hs ↦ ?_
        rw [uIcc_of_le hr.1] at hs
        exact (hf_eq (x0 s) (by
          rw [Metric.mem_closedBall, dist_zero_right]
          exact (hx0_bd s ⟨hs.1, hs.2.trans hr.2⟩).le.trans hR.le)).symm)
      (fun r hr ↦ by rw [hxε_0]; exact hxε_tr r hr) t ht
    rw [hx0_0, hxε_0, sub_self, norm_zero, zero_add] at hgr
    have hint_le : (∫ s in (0 : ℝ)..t, ‖f_tr (x_eps s) - F_tr s (x_eps s)‖) ≤
        |ε| * (T * M_U' * M_g) := by
      rw [intervalIntegral.integral_congr (fun s _ ↦ by
        dsimp only [F_tr]; rw [add_comm, sub_add_cancel_right, norm_neg, norm_smul,
          Real.norm_eq_abs] :
        EqOn (fun s ↦ ‖f_tr (x_eps s) - F_tr s (x_eps s)‖)
          (fun s ↦ |(ε * u s)| * ‖g_tr (x_eps s)‖) (uIcc 0 t))]
      have hu_bd' : ∀ s ∈ Icc 0 T, |ε * u s| ≤ |ε| * M_U' := fun s hs ↦ by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left ((hu_bd s hs).trans (le_max_left _ _))
          (abs_nonneg ε)
      exact (intervalIntegral_abs_mul_norm_le ht (by positivity) hMg0 (hu_meas.const_mul ε) hu_bd'
        (hg_tr_cont.comp_continuousOn hxε_cont) (fun s _ ↦ hg_bd (x_eps s))).trans_eq (by ring)
    have hexp_le : Real.exp (∫ _ in (0 : ℝ)..t, L_f) ≤ Real.exp (T * L_f) := by
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ht.2 hLf0)
    have hdiff_le : ‖x_eps t - x0 t‖ ≤ (R - R₀) / 2 := by
      rw [norm_sub_rev]
      have h1 := hgr.trans (mul_le_mul hint_le hexp_le (Real.exp_nonneg _) (by positivity))
      have h2 : |ε| * (T * M_U' * M_g) * Real.exp (T * L_f) ≤ |ε| * K := by
        have : 0 ≤ |ε| * (T * M_U' * M_g * Real.exp (T * L_f)) := by positivity
        linarith [abs_nonneg ε]
      exact (h1.trans h2).trans ((mul_le_mul_of_nonneg_right hε hK.le).trans_eq
        (by field_simp [hK.ne']))
    rw [Metric.mem_ball, dist_zero_right]
    linarith [hx0_bd t ht, show ‖x_eps t‖ ≤ ‖x0 t‖ + ‖x_eps t - x0 t‖ by
      simpa only [add_sub_cancel] using norm_add_le (x0 t) (x_eps t - x0 t)]
  refine ⟨x_eps, hxε_cont, fun t ht ↦ ?_, hxε_ball, fun y hy_cont hy_sol hy_ball ↦ ?_⟩
  · rw [hxε_tr t ht]; congr 1; refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le ht.1] at hs; dsimp only [F_tr, f_tr, g_tr]
    rw [hf_eq _ (Metric.ball_subset_closedBall (hxε_ball s ⟨hs.1, hs.2.trans ht.2⟩)),
      hg_eq _ (Metric.ball_subset_closedBall (hxε_ball s ⟨hs.1, hs.2.trans ht.2⟩))]
  · refine hF_car.eqOn_forwardSol_of_eq_add_intervalIntegral hy_cont fun t ht ↦ ?_
    rw [hy_sol t ht]; congr 1; refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le ht.1] at hs; dsimp only [F_tr, f_tr, g_tr]
    rw [hf_eq _ (Metric.ball_subset_closedBall (hy_ball s ⟨hs.1, hs.2.trans ht.2⟩)),
      hg_eq _ (Metric.ball_subset_closedBall (hy_ball s ⟨hs.1, hs.2.trans ht.2⟩))]

/-- Pointwise Hamiltonian-maximizing zeroth-order control selector on `U ⊆ ℝ`. -/
@[expose] noncomputable def extremalControlSelector {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (U : Set ℝ) (p0 x0 : ℝ → E) (g : E → E) (t : ℝ) : ℝ :=
  if 0 ≤ inner ℝ (p0 t) (g (x0 t)) then sSup U else sInf U

/-- Definitional unfolding of `PaperLib.Dynamics.extremalControlSelector`. -/
theorem extremalControlSelector_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (U : Set ℝ) (p0 x0 : ℝ → E) (g : E → E) (t : ℝ) :
    extremalControlSelector U p0 x0 g t =
      if 0 ≤ inner ℝ (p0 t) (g (x0 t)) then sSup U else sInf U := rfl

/-- Simplification lemma for `PaperLib.Dynamics.extremalControlSelector`. -/
@[simp, grind =]
theorem extremalControlSelector_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (U : Set ℝ) (p0 x0 : ℝ → E) (g : E → E) (t : ℝ) :
    extremalControlSelector U p0 x0 g t =
      if 0 ≤ inner ℝ (p0 t) (g (x0 t)) then sSup U else sInf U := rfl

/-- For nonempty compact `U : Set ℝ`, `PaperLib.Dynamics.extremalControlSelector` takes values
in `U`. -/
theorem extremalControlSelector_mem {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {U : Set ℝ} (hU_ne : U.Nonempty) (hU_comp : IsCompact U) (p0 x0 : ℝ → E) (g : E → E) (t : ℝ) :
    extremalControlSelector U p0 x0 g t ∈ U := by
  rw [extremalControlSelector_apply]; split_ifs
  · exact hU_comp.sSup_mem hU_ne
  · exact hU_comp.sInf_mem hU_ne

/-- For compact `U : Set ℝ`, `PaperLib.Dynamics.extremalControlSelector` maximizes the
Hamiltonian. -/
theorem isMaxOn_extremalControlSelector {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {U : Set ℝ} (hU_comp : IsCompact U) (p0 x0 : ℝ → E) (g : E → E) (t : ℝ) :
    IsMaxOn (fun v : ℝ ↦ v * inner ℝ (p0 t) (g (x0 t))) U
      (extremalControlSelector U p0 x0 g t) := by
  intro v hv; rw [extremalControlSelector_apply]; split_ifs with h
  · exact mul_le_mul_of_nonneg_right (le_csSup hU_comp.bddAbove hv) h
  · push Not at h; exact mul_le_mul_of_nonpos_right (csInf_le hU_comp.bddBelow hv) h.le

/-- Strong measurability on `[0, T]` of `PaperLib.Dynamics.extremalControlSelector`. -/
theorem aestronglyMeasurable_extremalControlSelector {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (U : Set ℝ) {p0 x0 : ℝ → E} {g : E → E} {T : ℝ}
    (hp0 : ContinuousOn p0 (Icc 0 T)) (hg : Continuous g) (hx0 : ContinuousOn x0 (Icc 0 T)) :
    AEStronglyMeasurable (extremalControlSelector U p0 x0 g) (volume.restrict (Icc 0 T)) := by
  let φ : ℝ → ℝ := fun t ↦ inner ℝ (p0 t) (g (x0 t))
  have hφ_meas : AEStronglyMeasurable φ (volume.restrict (Icc 0 T)) :=
    (hp0.inner (hg.comp_continuousOn hx0)).aestronglyMeasurable measurableSet_Icc
  let φ_m : ℝ → ℝ := hφ_meas.mk φ
  have hS : MeasurableSet {t : ℝ | 0 ≤ φ_m t} :=
    measurableSet_Ici.preimage hφ_meas.stronglyMeasurable_mk.measurable
  have hsm : StronglyMeasurable
      (fun t : ℝ ↦ if t ∈ {t : ℝ | 0 ≤ φ_m t} then sSup U else sInf U) :=
    stronglyMeasurable_const.ite hS stronglyMeasurable_const
  refine hsm.aestronglyMeasurable.congr ?_
  filter_upwards [hφ_meas.ae_eq_mk] with t ht
  rw [extremalControlSelector_apply]
  change (if 0 ≤ φ_m t then sSup U else sInf U) = if 0 ≤ φ t then sSup U else sInf U
  rw [ht]

/-- Explicit bang-bang formula for `PaperLib.Dynamics.extremalControlSelector` on
`U = Icc (-1) 1`. -/
theorem extremalControlSelector_Icc_neg_one_one {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (p0 x0 : ℝ → E) (g : E → E) (t : ℝ) :
    extremalControlSelector (Icc (-1 : ℝ) 1) p0 x0 g t =
      if 0 ≤ inner ℝ (p0 t) (g (x0 t)) then 1 else -1 := by
  rw [extremalControlSelector_apply, csSup_Icc (by norm_num), csInf_Icc (by norm_num)]

/-- Set of terminal costs `Φ (x T)` attained by admissible controls on `[0, T]`. -/
@[expose] def perturbedTerminalCostSet {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f₀ g : E → E) (Φ : E → ℝ) (U : Set ℝ) (R T : ℝ) (x₀ : E) (ε : ℝ) : Set ℝ :=
  {y : ℝ | ∃ (u : ℝ → ℝ) (x : ℝ → E), AEStronglyMeasurable u (volume.restrict (Icc 0 T)) ∧
    (∀ t ∈ Icc 0 T, u t ∈ U) ∧ ContinuousOn x (Icc 0 T) ∧
    (∀ t ∈ Icc 0 T, x t ∈ Metric.ball (0 : E) R) ∧
    (∀ t ∈ Icc 0 T, x t = x₀ + ∫ s in (0 : ℝ)..t, (f₀ (x s) + (ε * u s) • g (x s))) ∧
    y = Φ (x T)}

/-- Definitional unfolding of `PaperLib.Dynamics.perturbedTerminalCostSet`. -/
theorem perturbedTerminalCostSet_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f₀ g : E → E) (Φ : E → ℝ) (U : Set ℝ) (R T : ℝ) (x₀ : E) (ε : ℝ) :
    perturbedTerminalCostSet f₀ g Φ U R T x₀ ε =
      {y : ℝ | ∃ (u : ℝ → ℝ) (x : ℝ → E), AEStronglyMeasurable u (volume.restrict (Icc 0 T)) ∧
        (∀ t ∈ Icc 0 T, u t ∈ U) ∧ ContinuousOn x (Icc 0 T) ∧
        (∀ t ∈ Icc 0 T, x t ∈ Metric.ball (0 : E) R) ∧
        (∀ t ∈ Icc 0 T, x t = x₀ + ∫ s in (0 : ℝ)..t, (f₀ (x s) + (ε * u s) • g (x s))) ∧
        y = Φ (x T)} := rfl

/-- Membership characterization for `PaperLib.Dynamics.perturbedTerminalCostSet`. -/
@[simp, grind =]
theorem perturbedTerminalCostSet_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f₀ g : E → E) (Φ : E → ℝ) (U : Set ℝ) (R T : ℝ) (x₀ : E) (ε y : ℝ) :
    y ∈ perturbedTerminalCostSet f₀ g Φ U R T x₀ ε ↔
      ∃ (u : ℝ → ℝ) (x : ℝ → E), AEStronglyMeasurable u (volume.restrict (Icc 0 T)) ∧
        (∀ t ∈ Icc 0 T, u t ∈ U) ∧ ContinuousOn x (Icc 0 T) ∧
        (∀ t ∈ Icc 0 T, x t ∈ Metric.ball (0 : E) R) ∧
        (∀ t ∈ Icc 0 T, x t = x₀ + ∫ s in (0 : ℝ)..t, (f₀ (x s) + (ε * u s) • g (x s))) ∧
        y = Φ (x T) := Iff.rfl

/-- **First-order suboptimality bound against any competing admissible control.** -/
theorem zerothControlCost_sub_le
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {f₀ g : E → E} {Φ : E → ℝ} {U : Set ℝ} {R₀ R T M_U : ℝ}
    (hR₀ : 0 < R₀) (hR : R₀ < R) (hT : 0 ≤ T) (hMU : 0 ≤ M_U)
    (hf₀ : ContDiff ℝ 2 f₀) (hg : ContDiff ℝ 1 g) (hΦ : ContDiff ℝ 2 Φ)
    (hU_bd : ∀ v ∈ U, |v| ≤ M_U) (x₀ : E) (x0 : ℝ → E) (hx0_cont : ContinuousOn x0 (Icc 0 T))
    (hx0_sol : ∀ t ∈ Icc 0 T, x0 t = x₀ + ∫ s in (0 : ℝ)..t, f₀ (x0 s))
    (hx0_bd : ∀ t ∈ Icc 0 T, ‖x0 t‖ < R₀) (u0 : ℝ → ℝ)
    (hu0_meas : AEStronglyMeasurable u0 (volume.restrict (Icc 0 T)))
    (hu0_mem : ∀ t ∈ Icc 0 T, u0 t ∈ U)
    (hu0_max : ∀ᵐ t ∂volume.restrict (Icc 0 T), ∀ v ∈ U,
      v * inner ℝ (linearAdjointTraj f₀ Φ x0 T hT (hf₀.of_le one_le_two) hx0_cont t)
        (g (x0 t)) ≤
      u0 t * inner ℝ (linearAdjointTraj f₀ Φ x0 T hT (hf₀.of_le one_le_two) hx0_cont t)
        (g (x0 t))) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (ε : ℝ), 0 ≤ ε → ∀ (x0_eps : ℝ → E), ContinuousOn x0_eps (Icc 0 T) →
        (∀ t ∈ Icc 0 T, x0_eps t ∈ Metric.ball (0 : E) R) →
        (∀ t ∈ Icc 0 T,
          x0_eps t = x₀ + ∫ s in (0 : ℝ)..t, (f₀ (x0_eps s) + (ε * u0 s) • g (x0_eps s))) →
        ∀ (u : ℝ → ℝ) (x : ℝ → E), AEStronglyMeasurable u (volume.restrict (Icc 0 T)) →
          (∀ t ∈ Icc 0 T, u t ∈ U) → ContinuousOn x (Icc 0 T) →
          (∀ t ∈ Icc 0 T, x t ∈ Metric.ball (0 : E) R) →
          (∀ t ∈ Icc 0 T, x t = x₀ + ∫ s in (0 : ℝ)..t, (f₀ (x s) + (ε * u s) • g (x s))) →
          Φ (x0_eps T) - Φ (x T) ≤ C * ε ^ 2 := by
  have hR_pos : 0 < R := hR₀.trans hR
  obtain ⟨_, _, C₃, _, _, _, hexp⟩ := exists_perturbed_expansion_constants hR_pos hf₀ hg hΦ hT hMU
  refine ⟨2 * C₃, by positivity,
    fun ε hε x0_eps hx0ε_cont hx0ε_ball hx0ε_sol u x hu_meas hu_mem hx_cont hx_ball hx_sol ↦ ?_⟩
  let hf₀₁ : ContDiff ℝ 1 f₀ := hf₀.of_le one_le_two
  let p0 := linearAdjointTraj f₀ Φ x0 T hT hf₀₁ hx0_cont
  have hx0_cb : ∀ t ∈ Icc 0 T, x0 t ∈ Metric.closedBall (0 : E) R := fun t ht ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]; exact (hx0_bd t ht).le.trans hR.le
  have h1 := (hexp x₀ x0 hx0_cont hx0_sol hx0_cb ε u0 hu0_meas
    (fun t ht ↦ hU_bd (u0 t) (hu0_mem t ht)) x0_eps hx0ε_cont hx0ε_sol
    fun t ht ↦ Metric.ball_subset_closedBall (hx0ε_ball t ht)).2.2.2
  have h2 := (hexp x₀ x0 hx0_cont hx0_sol hx0_cb ε u hu_meas
    (fun t ht ↦ hU_bd (u t) (hu_mem t ht)) x hx_cont hx_sol
    fun t ht ↦ Metric.ball_subset_closedBall (hx_ball t ht)).2.2.2
  have hψ_cont : ContinuousOn (fun t ↦ inner ℝ (p0 t) (g (x0 t))) (Icc 0 T) :=
    (continuousOn_linearAdjointTraj f₀ Φ x0 T hT hf₀₁ hx0_cont).inner
      (hg.continuous.comp_continuousOn hx0_cont)
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hψ_cont
  have hint_fn : ∀ (v : ℝ → ℝ), AEStronglyMeasurable v (volume.restrict (Icc 0 T)) →
      (∀ t ∈ Icc 0 T, v t ∈ U) →
      IntervalIntegrable (fun t ↦ v t * inner ℝ (p0 t) (g (x0 t))) volume 0 T := fun v hvm hvU ↦
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr
      ((integrableOn_const (C := M_U * max M 0) (hs := measure_Icc_lt_top.ne)).mono'
        (hvm.mul (hψ_cont.aestronglyMeasurable measurableSet_Icc))
        (by filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
            refine real_norm_le ?_; rw [abs_mul]
            exact mul_le_mul (hU_bd (v t) (hvU t ht)) ((hM t ht).trans (le_max_left M 0))
              (abs_nonneg _) hMU))
  have hint_le : (∫ t in (0 : ℝ)..T, u t * inner ℝ (p0 t) (g (x0 t))) ≤
      ∫ t in (0 : ℝ)..T, u0 t * inner ℝ (p0 t) (g (x0 t)) :=
    intervalIntegral.integral_mono_ae_restrict hT (hint_fn u hu_meas hu_mem)
      (hint_fn u0 hu0_meas hu0_mem) (by
        filter_upwards [hu0_max, ae_restrict_mem measurableSet_Icc] with t ht_max ht
        exact ht_max (u t) (hu_mem t ht))
  linarith [(abs_le.mp h1).2, (abs_le.mp h2).1, mul_le_mul_of_nonneg_left hint_le hε]

/-- **Quantitative $\mathcal{O}(\epsilon^2)$ optimal-cost error bound for zeroth-order
controls.** -/
theorem abs_optimalCost_sub_zerothControlCost_le
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {f₀ g : E → E} {Φ : E → ℝ} {U : Set ℝ} {R₀ R T M_U : ℝ}
    (hR₀ : 0 < R₀) (hR : R₀ < R) (hT : 0 ≤ T) (hMU : 0 ≤ M_U)
    (hf₀ : ContDiff ℝ 2 f₀) (hg : ContDiff ℝ 1 g) (hΦ : ContDiff ℝ 2 Φ)
    (hU_bd : ∀ v ∈ U, |v| ≤ M_U) (x₀ : E) (x0 : ℝ → E) (hx0_cont : ContinuousOn x0 (Icc 0 T))
    (hx0_sol : ∀ t ∈ Icc 0 T, x0 t = x₀ + ∫ s in (0 : ℝ)..t, f₀ (x0 s))
    (hx0_bd : ∀ t ∈ Icc 0 T, ‖x0 t‖ < R₀) (u0 : ℝ → ℝ)
    (hu0_meas : AEStronglyMeasurable u0 (volume.restrict (Icc 0 T)))
    (hu0_mem : ∀ t ∈ Icc 0 T, u0 t ∈ U)
    (hu0_max : ∀ᵐ t ∂volume.restrict (Icc 0 T), ∀ v ∈ U,
      v * inner ℝ (linearAdjointTraj f₀ Φ x0 T hT (hf₀.of_le one_le_two) hx0_cont t)
        (g (x0 t)) ≤
      u0 t * inner ℝ (linearAdjointTraj f₀ Φ x0 T hT (hf₀.of_le one_le_two) hx0_cont t)
        (g (x0 t))) :
    ∃ (ε₀ C : ℝ), 0 < ε₀ ∧ 0 ≤ C ∧
      ∀ (ε : ℝ), 0 ≤ ε → ε ≤ ε₀ → ∀ (x0_eps : ℝ → E), ContinuousOn x0_eps (Icc 0 T) →
        (∀ t ∈ Icc 0 T, x0_eps t ∈ Metric.ball (0 : E) R) →
        (∀ t ∈ Icc 0 T,
          x0_eps t = x₀ + ∫ s in (0 : ℝ)..t, (f₀ (x0_eps s) + (ε * u0 s) • g (x0_eps s))) →
        |sInf (perturbedTerminalCostSet f₀ g Φ U R T x₀ ε) - Φ (x0_eps T)| ≤ C * ε ^ 2 := by
  obtain ⟨ε₀, hε₀, _⟩ := exists_bounded_perturbedTraj (M_U := M_U) hR₀ hR hT
    (hf₀.of_le one_le_two) hg x₀ x0 hx0_cont hx0_sol hx0_bd
  obtain ⟨C, hC0, hsub⟩ := zerothControlCost_sub_le hR₀ hR hT hMU hf₀ hg hΦ hU_bd
    x₀ x0 hx0_cont hx0_sol hx0_bd u0 hu0_meas hu0_mem hu0_max
  refine ⟨ε₀, C, hε₀, hC0, fun ε hε _ x0_eps hx0ε_cont hx0ε_ball hx0ε_sol ↦ ?_⟩
  have hx0ε_mem : Φ (x0_eps T) ∈ perturbedTerminalCostSet f₀ g Φ U R T x₀ ε :=
    ⟨u0, x0_eps, hu0_meas, hu0_mem, hx0ε_cont, hx0ε_ball, hx0ε_sol, rfl⟩
  have hS_lb : Φ (x0_eps T) - C * ε ^ 2 ∈
      lowerBounds (perturbedTerminalCostSet f₀ g Φ U R T x₀ ε) := fun y hy ↦ by
    rcases hy with ⟨u, x, hu_m, hu_U, hx_c, hx_b, hx_s, rfl⟩
    linarith [hsub ε hε x0_eps hx0ε_cont hx0ε_ball hx0ε_sol u x hu_m hu_U hx_c hx_b hx_s]
  have hle1 : Φ (x0_eps T) - C * ε ^ 2 ≤ sInf (perturbedTerminalCostSet f₀ g Φ U R T x₀ ε) :=
    le_csInf ⟨_, hx0ε_mem⟩ hS_lb
  have hle2 : sInf (perturbedTerminalCostSet f₀ g Φ U R T x₀ ε) ≤ Φ (x0_eps T) :=
    csInf_le ⟨_, hS_lb⟩ hx0ε_mem
  rw [abs_le]; exact ⟨by linarith, by linarith⟩

/-- **Asymptotic $\mathcal{O}(\epsilon^2)$ suboptimality as `ε → 0⁺`.** -/
theorem optimalCost_sub_zerothControlCost_isBigO
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {f₀ g : E → E} {Φ : E → ℝ} {U : Set ℝ} {R₀ R T M_U : ℝ}
    (hR₀ : 0 < R₀) (hR : R₀ < R) (hT : 0 ≤ T) (hMU : 0 ≤ M_U)
    (hf₀ : ContDiff ℝ 2 f₀) (hg : ContDiff ℝ 1 g) (hΦ : ContDiff ℝ 2 Φ)
    (hU_bd : ∀ v ∈ U, |v| ≤ M_U) (x₀ : E) (x0 : ℝ → E) (hx0_cont : ContinuousOn x0 (Icc 0 T))
    (hx0_sol : ∀ t ∈ Icc 0 T, x0 t = x₀ + ∫ s in (0 : ℝ)..t, f₀ (x0 s))
    (hx0_bd : ∀ t ∈ Icc 0 T, ‖x0 t‖ < R₀) (u0 : ℝ → ℝ)
    (hu0_meas : AEStronglyMeasurable u0 (volume.restrict (Icc 0 T)))
    (hu0_mem : ∀ t ∈ Icc 0 T, u0 t ∈ U)
    (hu0_max : ∀ᵐ t ∂volume.restrict (Icc 0 T), ∀ v ∈ U,
      v * inner ℝ (linearAdjointTraj f₀ Φ x0 T hT (hf₀.of_le one_le_two) hx0_cont t)
        (g (x0 t)) ≤
      u0 t * inner ℝ (linearAdjointTraj f₀ Φ x0 T hT (hf₀.of_le one_le_two) hx0_cont t)
        (g (x0 t))) :
    ∃ (ε₀ : ℝ) (x0_eps : ℝ → ℝ → E), 0 < ε₀ ∧
      (∀ ε ∈ Icc 0 ε₀, ContinuousOn (x0_eps ε) (Icc 0 T) ∧
        (∀ t ∈ Icc 0 T, x0_eps ε t ∈ Metric.ball (0 : E) R) ∧
        (∀ t ∈ Icc 0 T,
          x0_eps ε t = x₀ + ∫ s in (0 : ℝ)..t, (f₀ (x0_eps ε s) + (ε * u0 s) • g (x0_eps ε s)))) ∧
      (fun ε : ℝ ↦ sInf (perturbedTerminalCostSet f₀ g Φ U R T x₀ ε) - Φ (x0_eps ε T))
        =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε ^ 2) := by
  classical
  obtain ⟨ε₁, hε₁, hex_traj⟩ := exists_bounded_perturbedTraj (M_U := M_U) hR₀ hR hT
    (hf₀.of_le one_le_two) hg x₀ x0 hx0_cont hx0_sol hx0_bd
  obtain ⟨ε₂, C, hε₂, _, habs⟩ := abs_optimalCost_sub_zerothControlCost_le hR₀ hR hT hMU
    hf₀ hg hΦ hU_bd x₀ x0 hx0_cont hx0_sol hx0_bd u0 hu0_meas hu0_mem hu0_max
  have hu0_bd : ∀ t ∈ Icc 0 T, |u0 t| ≤ M_U := fun t ht ↦ hU_bd (u0 t) (hu0_mem t ht)
  let x0_eps : ℝ → ℝ → E := fun ε ↦
    if h : |ε| ≤ ε₁ then (hex_traj ε h u0 hu0_meas hu0_bd).choose else x0
  have hx0_eps_spec : ∀ ε ∈ Icc 0 (min ε₁ ε₂), ContinuousOn (x0_eps ε) (Icc 0 T) ∧
      (∀ t ∈ Icc 0 T, x0_eps ε t ∈ Metric.ball (0 : E) R) ∧
      (∀ t ∈ Icc 0 T,
        x0_eps ε t = x₀ + ∫ s in (0 : ℝ)..t, (f₀ (x0_eps ε s) + (ε * u0 s) • g (x0_eps ε s))) :=
    fun ε hε ↦ by
      have habs_ε : |ε| ≤ ε₁ := by rw [abs_of_nonneg hε.1]; exact hε.2.trans (min_le_left ε₁ ε₂)
      have hsp := (hex_traj ε habs_ε u0 hu0_meas hu0_bd).choose_spec
      simpa only [x0_eps, habs_ε, ↓reduceDIte] using ⟨hsp.1, hsp.2.2.1, hsp.2.1⟩
  refine ⟨min ε₁ ε₂, x0_eps, lt_min hε₁ hε₂, hx0_eps_spec, Asymptotics.isBigO_iff.mpr ⟨C, ?_⟩⟩
  filter_upwards [Ioo_mem_nhdsGT (lt_min hε₁ hε₂)] with ε hε
  obtain ⟨hc, hb, hs⟩ := hx0_eps_spec ε ⟨hε.1.le, hε.2.le⟩
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ε)]
  exact habs ε hε.1.le (hε.2.le.trans (min_le_right ε₁ ε₂)) (x0_eps ε) hc hb hs

end PerturbationSuboptimality

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

/-- **Concrete one-dimensional exponential witness:**
On `E = ℝ`, `[0, 1]`, `U = [-1, 1]` with `f₀(x) = x`, `g(x) = x`, `Φ(x) = -x`, and `x₀ = 1`,
the nominal state is `x0(t) = exp(t)`, the nominal adjoint is `p0(t) = exp(1 - t)`, the extremal
selector yields `u0 ≡ 1`, the linearized variational state is `x1(t) = t * exp(t)`, the perturbed
state is `x0_eps(ε)(t) = exp((1 + ε) * t)`, and both the $\mathcal{O}(\epsilon^2)$ Taylor
expansion and the $\mathcal{O}(\epsilon^2)$ optimal-cost suboptimality bound hold with explicit
constants. -/
private theorem regularPerturbation_scalar_witness :
    let f₀ : ℝ → ℝ := fun x ↦ x
    let g : ℝ → ℝ := fun x ↦ x
    let Φ : ℝ → ℝ := fun x ↦ -x
    let x0 : ℝ → ℝ := Real.exp
    let u0 : ℝ → ℝ := fun _ ↦ 1
    let p0 := linearAdjointTraj f₀ Φ x0 1 zero_le_one contDiff_id Real.continuous_exp.continuousOn
    let x1 := linearVarTraj f₀ g x0 u0 1 zero_le_one contDiff_id continuous_id
      Real.continuous_exp.continuousOn aestronglyMeasurable_const ⟨1, fun _ _ ↦ by norm_num⟩
    (∀ t ∈ Icc (0 : ℝ) 1, extremalControlSelector (Icc (-1 : ℝ) 1) p0 x0 g t = 1) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, x1 t = t * Real.exp t) ∧
    (∀ ε : ℝ, 0 ≤ ε → ε ≤ 1 →
      let x0_eps : ℝ → ℝ := fun t ↦ Real.exp ((1 + ε) * t)
      (∀ t ∈ Icc (0 : ℝ) 1,
        x0_eps t = 1 + ∫ s in (0 : ℝ)..t, (f₀ (x0_eps s) + (ε * u0 s) • g (x0_eps s))) ∧
      |Φ (x0_eps 1) - (Φ (x0 1) - ε * inner ℝ (p0 1) (x1 1))| ≤ (2 * Real.exp 1) * ε ^ 2 ∧
      |sInf (perturbedTerminalCostSet f₀ g Φ (Icc (-1 : ℝ) 1) 10 1 1 ε) - Φ (x0_eps 1)| ≤
        (2 * Real.exp 1) * ε ^ 2) := by
  intro f₀ g Φ x0 u0 p0 x1
  have hgrad : gradient Φ (x0 1) = -1 := by
    rw [gradient_eq_deriv']; exact ((hasDerivAt_id (x0 1)).neg).deriv
  have hp0_eq : ∀ t ∈ Icc (0 : ℝ) 1, p0 t = Real.exp (1 - t) := fun t ht ↦
    (eqOn_linearAdjointTraj_of_eq_intervalIntegral zero_le_one contDiff_id
      Real.continuous_exp.continuousOn
      (Real.continuous_exp.comp (continuous_const.sub continuous_id)).continuousOn
      (fun r _ ↦ by
        have hadj : ∀ s, (fderiv ℝ id (Real.exp s)).adjoint (Real.exp (1 - s)) =
            Real.exp (1 - s) := fun s ↦ by
          change (fderiv ℝ (fun x : ℝ ↦ x) (Real.exp s)).adjoint (Real.exp (1 - s)) = _
          rw [fderiv_fun_id, ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply]
        dsimp only [Function.comp_apply, Pi.sub_apply, id_eq]
        rw [hgrad, neg_neg]
        simp_rw [hadj]
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s ↦ -Real.exp (1 - s))
            (f' := fun s ↦ Real.exp (1 - s))
            (fun s _ ↦ (((hasDerivAt_id s).const_sub 1).exp.neg).congr_deriv
              (by dsimp only [id_eq]; ring))
            ((Real.continuous_exp.comp
              (continuous_const.sub continuous_id)).intervalIntegrable r 1),
          sub_self, Real.exp_zero]; ring) ht).symm
  have hsel : ∀ t ∈ Icc (0 : ℝ) 1, extremalControlSelector (Icc (-1 : ℝ) 1) p0 x0 g t = 1 := by
    intro t ht; rw [extremalControlSelector_Icc_neg_one_one, hp0_eq t ht]
    have hpos : 0 ≤ inner ℝ (Real.exp (1 - t)) (g (x0 t)) := by
      dsimp only [g, x0]; rw [RCLike.inner_apply, conj_trivial]; positivity
    exact ite_eq_left_iff.mpr fun h ↦ absurd hpos h
  have hx1_eq : ∀ t ∈ Icc (0 : ℝ) 1, x1 t = t * Real.exp t := fun t ht ↦
    (eqOn_linearVarTraj_of_eq_intervalIntegral zero_le_one contDiff_id
      continuous_id Real.continuous_exp.continuousOn aestronglyMeasurable_const
      ⟨1, fun _ _ ↦ by norm_num⟩
      (continuous_id.mul Real.continuous_exp).continuousOn (fun r _ ↦ by
        have hvar : ∀ s, fderiv ℝ id (Real.exp s) (s * Real.exp s) + (1 : ℝ) • Real.exp s =
            (s + 1) * Real.exp s := fun s ↦ by
          change fderiv ℝ (fun x : ℝ ↦ x) (Real.exp s) (s * Real.exp s) +
            (1 : ℝ) • Real.exp s = _
          rw [fderiv_fun_id, ContinuousLinearMap.id_apply, one_smul]; ring
        dsimp only [Pi.mul_apply, id_eq]
        rw [intervalIntegral.integral_congr (fun s _ ↦ hvar s),
          intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s ↦ s * Real.exp s)
            (f' := fun s ↦ (s + 1) * Real.exp s)
            (fun s _ ↦ ((hasDerivAt_id s).mul (Real.hasDerivAt_exp s)).congr_deriv
              (by dsimp only [id_eq]; ring))
            (((continuous_id.add continuous_const).mul Real.continuous_exp).intervalIntegrable 0 r),
          zero_mul, sub_zero]) ht).symm
  refine ⟨hsel, hx1_eq, fun ε hε0 hε1 ↦ ?_⟩
  dsimp only
  let x0_eps : ℝ → ℝ := fun t ↦ Real.exp ((1 + ε) * t)
  have hx0ε_sol : ∀ t ∈ Icc (0 : ℝ) 1,
      x0_eps t = 1 + ∫ s in (0 : ℝ)..t, (f₀ (x0_eps s) + (ε * u0 s) • g (x0_eps s)) := fun t _ ↦ by
    rw [intervalIntegral.integral_congr (fun s _ ↦ by
      dsimp only [f₀, g, u0, x0_eps]; rw [mul_one, smul_eq_mul]; ring :
      EqOn (fun s ↦ f₀ (x0_eps s) + (ε * u0 s) • g (x0_eps s))
        (fun s ↦ (1 + ε) * Real.exp ((1 + ε) * s)) (uIcc 0 t)),
      intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s ↦ Real.exp ((1 + ε) * s))
        (f' := fun s ↦ (1 + ε) * Real.exp ((1 + ε) * s))
        (fun s _ ↦ (((hasDerivAt_id s).const_mul (1 + ε)).exp).congr_deriv (by
          simp only [id_eq]; ring))
        ((continuous_const.mul (Real.continuous_exp.comp
          (continuous_const.mul continuous_id))).intervalIntegrable 0 t),
      mul_zero, Real.exp_zero]
    dsimp only [x0_eps]; ring
  have hexp_bound : |Real.exp ε - 1 - ε| ≤ 2 * ε ^ 2 := by
    have h := Real.exp_bound (by rw [abs_of_nonneg hε0]; exact hε1) (n := 2) (by decide)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
      Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one, Nat.factorial_two,
      Nat.cast_ofNat, sq_abs] at h
    rw [← sub_add_eq_sub_sub]; exact h.trans (by nlinarith [sq_nonneg ε])
  have htaylor : |Φ (x0_eps 1) - (Φ (x0 1) - ε * inner ℝ (p0 1) (x1 1))| ≤
      (2 * Real.exp 1) * ε ^ 2 := by
    have hT : (1 : ℝ) ∈ Icc 0 1 := right_mem_Icc.mpr zero_le_one
    rw [hp0_eq 1 hT, hx1_eq 1 hT, sub_self, Real.exp_zero, one_mul,
      show Φ (x0_eps 1) - (Φ (x0 1) - ε * inner ℝ (1 : ℝ) (Real.exp 1)) =
        -(Real.exp 1 * (Real.exp ε - 1 - ε)) by
        simp only [Φ, x0_eps, x0, mul_one, RCLike.inner_apply, conj_trivial, Real.exp_add]; ring,
      abs_neg, abs_mul, abs_of_pos (Real.exp_pos 1)]
    exact (mul_le_mul_of_nonneg_left hexp_bound (Real.exp_pos 1).le).trans_eq (by ring)
  refine ⟨hx0ε_sol, htaylor, ?_⟩
  let S := perturbedTerminalCostSet f₀ g Φ (Icc (-1 : ℝ) 1) 10 1 1 ε
  have hx0ε_ball : ∀ t ∈ Icc (0 : ℝ) 1, x0_eps t ∈ Metric.ball (0 : ℝ) 10 := fun t ht ↦ by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have he1 : Real.exp 1 < 3 := by
      have h := Real.exp_bound (x := 1) (n := 2) (by norm_num) (by decide)
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        Nat.factorial_zero, Nat.cast_one, div_one, Nat.factorial_one, Nat.factorial_two,
        Nat.cast_ofNat, one_pow] at h
      linarith [(abs_le.mp h).2]
    have he2 : Real.exp 2 < 9 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith [Real.exp_pos 1]
    linarith [Real.exp_le_exp.mpr (show (1 + ε) * t ≤ 2 by nlinarith [ht.1, ht.2, hε0, hε1])]
  have hx0ε_mem : Φ (x0_eps 1) ∈ S :=
    ⟨u0, x0_eps, aestronglyMeasurable_const, fun _ _ ↦ ⟨by norm_num, by norm_num⟩,
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn,
      hx0ε_ball, hx0ε_sol, rfl⟩
  have hS_lb : Φ (x0_eps 1) ∈ lowerBounds S := by
    rintro y ⟨u, x, hu_m, hu_U, hx_c, _, hx_s, rfl⟩
    let h : ℝ → ℝ := fun s ↦ 1 + ε * u s
    have hh_bd : ∀ s ∈ Icc (0 : ℝ) 1, |h s| ≤ 2 := fun s hs ↦ (abs_add_le _ _).trans (by
      rw [abs_one, abs_mul, abs_of_nonneg hε0]; nlinarith [abs_le.mpr (hu_U s hs)])
    have hh_int : IntegrableOn h (Icc 0 1) :=
      (integrableOn_const (C := 2) (hs := measure_Icc_lt_top.ne)).mono'
        (aestronglyMeasurable_const.add (hu_m.const_mul ε))
        (by filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
            exact real_norm_le (hh_bd s hs))
    obtain ⟨Mx, hMx⟩ := isCompact_Icc.exists_bound_of_continuousOn hx_c
    have hx_int : IntegrableOn (fun s ↦ h s * x s) (Icc 0 1) :=
      (integrableOn_const (C := 2 * max Mx 0) (hs := measure_Icc_lt_top.ne)).mono'
        (hh_int.aestronglyMeasurable.mul (hx_c.aestronglyMeasurable measurableSet_Icc))
        (by filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
            refine real_norm_le ?_; rw [abs_mul]
            exact mul_le_mul (hh_bd s hs) ((hMx s hs).trans (le_max_left Mx 0))
              (abs_nonneg _) (by norm_num))
    have hx0_1 : x 0 = 1 := by
      simpa only [intervalIntegral.integral_same, add_zero] using
        hx_s 0 (left_mem_Icc.mpr zero_le_one)
    obtain ⟨hx_ac, hx_deriv⟩ :=
      (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
        (x := x) zero_le_one hx_int).mpr fun t ht ↦ by
          rw [hx0_1, hx_s t ht]; congr 1; exact intervalIntegral.integral_congr fun s _ ↦ by
            dsimp only [f₀, g, h]; rw [smul_eq_mul]; ring
    let I : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, h s
    obtain ⟨hI_ac, hI_deriv⟩ :=
      (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
        (x := I) zero_le_one hh_int).mpr fun _ _ ↦ by
          dsimp only [I]; rw [intervalIntegral.integral_same, zero_add]
    have hI_mem : MapsTo (fun t ↦ -I t) (uIcc 0 1) (Icc (-2 : ℝ) 2) := fun t ht ↦ by
      rw [uIcc_of_le zero_le_one] at ht
      have hi_le := (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
        (hh_int.mono_set (Icc_subset_Icc_right ht.2))
      have h1 := intervalIntegral.integral_mono_on ht.1 hi_le intervalIntegrable_const
        fun s hs ↦ (abs_le.mp (hh_bd s ⟨hs.1, hs.2.trans ht.2⟩)).2
      have h2 := intervalIntegral.integral_mono_on ht.1 intervalIntegrable_const hi_le
        fun s hs ↦ (abs_le.mp (hh_bd s ⟨hs.1, hs.2.trans ht.2⟩)).1
      simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h1 h2
      dsimp only [I]; exact ⟨by nlinarith [ht.1, ht.2], by nlinarith [ht.1, ht.2]⟩
    have hexp_lip := (convex_Icc (-2 : ℝ) 2).lipschitzOnWith_of_nnNorm_deriv_le
      (C := ⟨Real.exp 2, (Real.exp_pos 2).le⟩) (fun _ _ ↦ Real.differentiableAt_exp) fun y hy ↦ by
        rw [Real.deriv_exp, Real.nnNorm_of_nonneg (Real.exp_pos y).le]
        exact Real.exp_le_exp.mpr hy.2
    let w : ℝ → ℝ := fun t ↦ x t * Real.exp (-I t)
    have hw_ac : AbsolutelyContinuousOnInterval w 0 1 :=
      hx_ac.mul (hexp_lip.comp_absolutelyContinuousOnInterval hI_mem hI_ac.neg)
    have hw_deriv : ∀ᵐ t, t ∈ uIoc (0 : ℝ) 1 → HasDerivAt w 0 t := by
      filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hx_deriv,
        (ae_restrict_iff' measurableSet_Icc).mp hI_deriv] with t hxt hIt ht
      have ht' := uIoc_subset_uIcc ht; rw [uIcc_of_le zero_le_one] at ht'
      exact ((hxt ht').mul (hIt ht').neg.exp).congr_deriv (by ring)
    have hw1 : x 1 * Real.exp (-I 1) = 1 := by
      have hftc := AbsolutelyContinuousOnInterval.integral_eq_sub_of_ae_hasDerivAt hw_ac hw_deriv
      rw [intervalIntegral.integral_zero] at hftc
      simpa only [w, I, intervalIntegral.integral_same, neg_zero, Real.exp_zero, mul_one,
        hx0_1] using sub_eq_zero.mp hftc.symm
    have hx1_eq : x 1 = Real.exp (I 1) := by
      rw [Real.exp_neg] at hw1; exact eq_of_div_eq_one (by simpa only [div_eq_mul_inv] using hw1)
    have hI_le : I 1 ≤ 1 + ε := by
      have hmono := intervalIntegral.integral_mono_on zero_le_one
        ((intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr hh_int)
        (intervalIntegrable_const (c := 1 + ε))
        fun s hs ↦ by dsimp only [h]; have := (hu_U s hs).2; nlinarith
      simpa only [I, intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul] using hmono
    dsimp only [Φ, x0_eps]; rw [mul_one]; linarith [Real.exp_le_exp.mpr hI_le]
  have hsInf_eq := le_antisymm (csInf_le ⟨Φ (x0_eps 1), hS_lb⟩ hx0ε_mem)
    (le_csInf ⟨_, hx0ε_mem⟩ hS_lb)
  change |sInf S - Φ (x0_eps 1)| ≤ (2 * Real.exp 1) * ε ^ 2
  rw [hsInf_eq, sub_self, abs_zero]; positivity

/-- **Sharpness counterexample (necessity of Hamiltonian maximization on `u0`):**
On `E = ℝ`, `[0, 1]`, `U = [-1, 1]` with `f₀(x) = 0`, `g(x) = 1`, `Φ(x) = x`, and `x₀ = 0`,
the nominal trajectory is `x0 ≡ 0` and the adjoint is `p0 ≡ -1`. The non-extremal control
`u0 ≡ 0` (which fails to maximize `v ↦ v * inner ℝ (p0 t) (g (x0 t)) = -v` over `[-1, 1]`)
satisfies all remaining hypotheses of `PaperLib.Dynamics.optimalCost_sub_zerothControlCost_isBigO`,
yet `optimalCost ε - Φ (x0_eps ε 1)` equals `-ε` for small `ε > 0` and fails to be
`O(ε ^ 2)` as `ε → 0⁺`. -/
theorem not_isBigO_sq_of_nonoptimal_zerothControl :
    let f₀ : ℝ → ℝ := fun _ ↦ 0
    let g : ℝ → ℝ := fun _ ↦ 1
    let Φ : ℝ → ℝ := fun x ↦ x
    let U : Set ℝ := Icc (-1 : ℝ) 1
    let x0 : ℝ → ℝ := fun _ ↦ 0
    let u0 : ℝ → ℝ := fun _ ↦ 0
    let p0 := linearAdjointTraj f₀ Φ x0 1 zero_le_one contDiff_const continuousOn_const
    (¬ ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1), ∀ v ∈ U,
      v * inner ℝ (p0 t) (g (x0 t)) ≤ u0 t * inner ℝ (p0 t) (g (x0 t))) ∧
    ∀ (ε₀ : ℝ) (x0_eps : ℝ → ℝ → ℝ), 0 < ε₀ →
      (∀ ε ∈ Icc 0 ε₀, ContinuousOn (x0_eps ε) (Icc (0 : ℝ) 1) ∧
        (∀ t ∈ Icc (0 : ℝ) 1, x0_eps ε t ∈ Metric.ball (0 : ℝ) 2) ∧
        (∀ t ∈ Icc (0 : ℝ) 1,
          x0_eps ε t = 0 + ∫ s in (0 : ℝ)..t, (f₀ (x0_eps ε s) + (ε * u0 s) • g (x0_eps ε s)))) →
      ¬ (fun ε : ℝ ↦ sInf (perturbedTerminalCostSet f₀ g Φ U 2 1 0 ε) - Φ (x0_eps ε 1))
        =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε ^ 2) := by
  intro f₀ g Φ U x0 u0 p0
  have hp0_eq : ∀ t ∈ Icc (0 : ℝ) 1, p0 t = -1 := fun t ht ↦
    (eqOn_linearAdjointTraj_of_eq_intervalIntegral zero_le_one contDiff_const
      continuousOn_const continuousOn_const (fun r _ ↦ by
        have hgrad : gradient Φ (x0 1) = 1 := by rw [gradient_eq_deriv', (hasDerivAt_id _).deriv]
        rw [hgrad, intervalIntegral.integral_congr (fun _ _ ↦ by
          rw [fderiv_const_apply (0 : ℝ), map_zero, zero_apply] :
          EqOn (fun s ↦ (fderiv ℝ (fun _ : ℝ ↦ (0 : ℝ)) 0).adjoint (-1))
            (fun _ ↦ (0 : ℝ)) (uIcc r 1)),
          intervalIntegral.integral_zero, add_zero]) ht).symm
  refine ⟨?_, fun ε₀ x0_eps hε₀ hx0_eps hbigO ↦ ?_⟩
  · intro hmax
    have : NeZero (volume.restrict (Icc (0 : ℝ) 1)) := ⟨fun h0 ↦ by
      have h1 : volume (Icc (0 : ℝ) 1) = 0 := by
        simpa only [Measure.restrict_apply_self, FunLike.coe_zero, Pi.zero_apply] using
          congrArg (fun μ : Measure ℝ ↦ μ (Icc 0 1)) h0
      simp [Real.volume_Icc] at h1⟩
    obtain ⟨t, ht_max, ht⟩ := (hmax.and (ae_restrict_mem measurableSet_Icc)).exists
    have hspec := ht_max (-1) ⟨by norm_num, by norm_num⟩
    dsimp only [g, u0] at hspec; rw [hp0_eq t ht] at hspec; norm_num at hspec
  · obtain ⟨C, hC_ev⟩ := Asymptotics.isBigO_iff.mp hbigO
    obtain ⟨δ, hδ, hδ_sub⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hC_ev)
    let ε : ℝ := min (min ε₀ 2) (min δ (1 / (max C 0 + 1))) / 2
    have hε_pos : 0 < ε := by positivity
    have hε_le_ε₀ : ε ≤ ε₀ :=
      (half_le_self (by positivity)).trans ((min_le_left _ _).trans (min_le_left _ _))
    have hε_lt_2 : ε < 2 :=
      (half_lt_self (by positivity)).trans_le ((min_le_left _ _).trans (min_le_right _ _))
    have hε_lt_δ : ε < δ :=
      (half_lt_self (by positivity)).trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have hx0ε_1 : x0_eps ε 1 = 0 := by
      have hsol := (hx0_eps ε ⟨hε_pos.le, hε_le_ε₀⟩).2.2 1 (right_mem_Icc.mpr zero_le_one)
      simpa only [f₀, u0, mul_zero, zero_smul, add_zero, intervalIntegral.integral_zero] using hsol
    let S := perturbedTerminalCostSet f₀ g Φ U 2 1 0 ε
    have h_opt_mem : -ε ∈ S :=
      ⟨fun _ ↦ -1, fun t ↦ -ε * t, aestronglyMeasurable_const, fun _ _ ↦ ⟨by norm_num, by norm_num⟩,
        (continuous_const.mul continuous_id).continuousOn, fun t ht ↦ by
          dsimp only; rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_mul, abs_neg,
            abs_of_pos hε_pos, abs_of_nonneg ht.1]; nlinarith [ht.2],
        fun t _ ↦ by
          simp only [f₀, g, zero_add, smul_eq_mul, intervalIntegral.integral_const, sub_zero]; ring,
        by dsimp only [Φ]; ring⟩
    have hS_lb : -ε ∈ lowerBounds S := fun y hy ↦ by
      rcases hy with ⟨u, x, hu_m, hu_U, _, _, hx_s, rfl⟩
      have hint_u : IntervalIntegrable (fun s ↦ ε * u s) volume 0 1 :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr
          ((integrableOn_const (C := ε) (hs := measure_Icc_lt_top.ne)).mono' (hu_m.const_mul ε)
            (by filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
                refine real_norm_le ?_; rw [abs_mul, abs_of_pos hε_pos]
                exact (mul_le_mul_of_nonneg_left (abs_le.mpr (hu_U s hs)) hε_pos.le).trans_eq
                  (mul_one ε)))
      have hmono := intervalIntegral.integral_mono_on zero_le_one
        (intervalIntegrable_const (c := -ε)) hint_u
        fun s hs ↦ by nlinarith [(hu_U s hs).1]
      simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul] at hmono
      dsimp only [Φ]
      rw [hx_s 1 (right_mem_Icc.mpr zero_le_one), zero_add,
        intervalIntegral.integral_congr (fun s _ ↦ by
          dsimp only [f₀, g]; rw [zero_add, smul_eq_mul, mul_one] :
          EqOn (fun s ↦ f₀ (x s) + (ε * u s) • g (x s)) (fun s ↦ ε * u s) (uIcc 0 1))]
      exact hmono
    have hsInf_eq := le_antisymm (csInf_le ⟨-ε, hS_lb⟩ h_opt_mem) (le_csInf ⟨-ε, h_opt_mem⟩ hS_lb)
    have hbd := hδ_sub (by rwa [dist_zero_right, Real.norm_eq_abs, abs_of_pos hε_pos]) hε_pos
    change ‖sInf S - Φ (x0_eps ε 1)‖ ≤ C * ‖ε ^ 2‖ at hbd
    rw [hsInf_eq, hx0ε_1] at hbd
    simp only [Φ, sub_zero, Real.norm_eq_abs, abs_neg, abs_of_pos hε_pos,
      abs_of_nonneg (sq_nonneg ε)] at hbd
    have hmul_lt : ε * (max C 0 + 1) < 1 := (lt_div_iff₀ (by positivity)).mp
      ((half_lt_self (by positivity)).trans_le ((min_le_right _ _).trans (min_le_right _ _)))
    have h1 := hbd.trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (sq_nonneg ε))
    have h2 : (max C 0) * ε ^ 2 < ε := by
      rw [sq, ← mul_assoc]; exact mul_lt_of_lt_one_left hε_pos (by linarith)
    linarith

end Witnesses

end PaperLib.Dynamics
