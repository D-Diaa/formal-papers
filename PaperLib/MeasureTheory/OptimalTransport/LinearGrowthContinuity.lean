/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.ODE.NonautonomousGrowthFlow
public import TauCeti.MeasureTheory.OptimalTransport.ContinuityEquation.Basic

import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.Sobolev.Mollification.Lipschitz
import TauCeti.MeasureTheory.Measure.FiniteMeasure.Basic
import TauCeti.MeasureTheory.OptimalTransport.ContinuityEquation.Endpoint

/-!
# Continuity Equation Representation and Uniqueness under Linear Growth

This module establishes, unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), the Lagrangian pushforward representation and uniqueness for narrowly continuous
finite-measure solutions of the homogeneous continuity equation
$\partial_t \nu_t + \mathrm{div}(v_t \nu_t) = 0$ on a finite-dimensional real normed space $E$,
under joint continuity, local Lipschitz continuity on closed balls, and linear growth of $v$.

## Main results

- `MeasureTheory.eq_map_nonautLinearGrowthFlow_of_isContinuityEquation`: pushforward identity
  $(\nu_t) = (\Phi_{s, t})_\# (\nu_s)$ on $[a, b]$ along `ODE.nonautLinearGrowthFlow`.
- `MeasureTheory.eq_map_nonautLinearGrowthFlowIci_of_isContinuityEquation`: global $[0, \infty)$
  pushforward identity along `ODE.nonautLinearGrowthFlowIci`.
- `MeasureTheory.eq_map_nonautLinearGrowthFlowGlobal_of_isContinuityEquation`: global $\mathbb{R}$
  pushforward identity along `ODE.nonautLinearGrowthFlowGlobal`.
- `MeasureTheory.eq_of_isContinuityEquation_linearGrowth`: uniqueness on $[a, b]$ from equal
  initial measure at $a$.
- `MeasureTheory.eq_map_exp_of_isContinuityEquation_smul`,
  `MeasureTheory.continuous_finiteMeasure_map_exp_smul`,
  `MeasureTheory.isContinuityEquation_map_exp_smul`: explicit linear-field exponential scaling
  witnesses.

## References

- L. Ambrosio, N. Gigli, and G. Savaré, *Gradient Flows: In Metric Spaces and in the Space of
  Probability Measures*, 2nd ed., Lectures in Mathematics ETH Zürich, Birkhäuser, Basel, 2008, §8.1,
  `doi:10.1007/978-3-7643-8722-8`.
- L. Ambrosio, *Transport equation and Cauchy problem for BV vector fields*, Invent. Math. **158**
  (2004), 227–260, `doi:10.1007/s00222-004-0367-2`.
- C. Villani, *Optimal Transport: Old and New*, Grundlehren der mathematischen Wissenschaften
  **338**, Springer-Verlag, Berlin, 2009, `doi:10.1007/978-3-540-71050-9`.
- F. Santambrogio, *Optimal Transport for Applied Mathematicians: Calculus of Variations, PDEs,
  and Modeling*, Progress in Nonlinear Differential Equations and Their Applications **87**,
  Birkhäuser, Cham, 2015, `doi:10.1007/978-3-319-20828-2`.

## Tags

continuity equation, optimal transport, Lagrangian flow, linear growth, uniqueness
-/

public section

noncomputable section

open ODE TauCeti MeasureTheory Set Filter Metric Topology ContinuousLinearMap Function
open scoped ENNReal NNReal Convolution BoundedContinuousFunction CompactlySupported

namespace MeasureTheory

/-! ### 1. Mollification and flow-pullback derivative bounds -/

section InternalHelpers

private lemma integrableOn_Icc_of_Ioo {F : Type*} [NormedAddCommGroup F] {a b : ℝ} {g : ℝ → F}
    (hg : IntegrableOn g (Ioo a b)) : IntegrableOn g (Icc a b) := by
  rwa [IntegrableOn, ← Measure.restrict_congr_set Ioo_ae_eq_Icc]

private lemma eq_zero_of_one_add_norm_le_exp {E : Type*} [NormedAddCommGroup E]
    {ψ : E → ℝ} {R_ψ C T : ℝ} (hC0 : 0 ≤ C)
    (htsupp : tsupport ψ ⊆ closedBall (0 : E) R_ψ)
    {y x : E} {dt : ℝ} (hdt : dt ≤ T)
    (hgr : 1 + ‖x‖ ≤ (1 + ‖y‖) * Real.exp (C * dt))
    (hx : (1 + R_ψ) * Real.exp (C * T) < ‖x‖) : ψ y = 0 := by
  by_contra hne
  have hy_ball : ‖y‖ ≤ R_ψ := mem_closedBall_zero_iff.1 (htsupp (subset_tsupport ψ hne))
  have hexp : Real.exp (C * dt) ≤ Real.exp (C * T) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hdt hC0)
  have hle : 1 + ‖x‖ ≤ (1 + R_ψ) * Real.exp (C * T) :=
    hgr.trans (mul_le_mul (by linarith) hexp (Real.exp_pos _).le (by linarith [norm_nonneg y]))
  linarith

private lemma fderiv_convolution_bump_eq_zero_of_lt_norm {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] {a b R₁ : ℝ} {u : ℝ × E → ℝ}
    (hu_zero : ∀ r' ∈ Icc (a - 1) (b + 1), ∀ x' : E, R₁ < ‖x'‖ → u (r', x') = 0)
    {β : ContDiffBump (0 : ℝ × E)} (hβ : β.rOut ≤ 1 / 4)
    {r : ℝ} (hr : r ∈ Ioo a b) {x : E} (hx : R₁ + 1 < ‖x‖) :
    fderiv ℝ (β.normed Measure.addHaar ⋆[lsmul ℝ ℝ, Measure.addHaar] u) (r, x) = 0 := by
  let U : Set (ℝ × E) := Ioo (a - 1 / 2) (b + 1 / 2) ×ˢ (closedBall (0 : E) (R₁ + 1 / 2))ᶜ
  have hU_open : IsOpen U := isOpen_Ioo.prod isClosed_closedBall.isOpen_compl
  have hrx_U : (r, x) ∈ U := ⟨⟨by linarith [hr.1], by linarith [hr.2]⟩, by
    rw [mem_compl_iff, mem_closedBall_zero_iff]; linarith⟩
  have hzero_U : ∀ q ∈ U, (β.normed Measure.addHaar ⋆[lsmul ℝ ℝ, Measure.addHaar] u) q = 0 := by
    intro q hq
    rw [convolution_def]
    refine integral_eq_zero_of_ae (Eventually.of_forall fun z ↦ ?_)
    simp only [lsmul_apply, smul_eq_mul, Pi.zero_apply]
    by_cases hz : β.normed Measure.addHaar z = 0
    · simp [hz]
    · have hzb : z ∈ ball (0 : ℝ × E) β.rOut := by
        simpa [β.support_normed_eq] using Function.mem_support.2 hz
      rw [mem_ball_zero_iff] at hzb
      have hz1 : |z.1| < 1 / 4 := (norm_fst_le z).trans_lt (hzb.trans_le hβ)
      have hz2 : ‖z.2‖ < 1 / 4 := (norm_snd_le z).trans_lt (hzb.trans_le hβ)
      have hq1 : q.1 - z.1 ∈ Icc (a - 1) (b + 1) :=
        ⟨by linarith [hq.1.1, (abs_lt.1 hz1).2], by linarith [hq.1.2, (abs_lt.1 hz1).1]⟩
      have hq2 : R₁ < ‖q.2 - z.2‖ := by
        have hqc : R₁ + 1 / 2 < ‖q.2‖ := by
          simpa [mem_compl_iff, mem_closedBall_zero_iff] using hq.2
        linarith [norm_sub_norm_le q.2 z.2]
      rw [show q - z = (q.1 - z.1, q.2 - z.2) by ext <;> simp, hu_zero _ hq1 _ hq2, mul_zero]
  exact (Filter.eventuallyEq_of_mem (hU_open.mem_nhds hrx_U) hzero_U).fderiv_eq.trans
    (fderiv_const_apply 0)

private lemma abs_fderiv_convolution_left_apply_le {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] [MeasurableSpace G] [BorelSpace G] {m : Measure G} [SFinite m]
    [m.IsAddLeftInvariant] [m.IsNegInvariant] {ρ u : G → ℝ}
    (hρc : HasCompactSupport ρ) (hρ : ContDiff ℝ 1 ρ) (hρ0 : ∀ y, 0 ≤ ρ y)
    (hρ1 : ∫ y, ρ y ∂m = 1) (hu : LocallyIntegrable u m) {x d : G} {c : ℝ}
    (h : ∀ᶠ s in 𝓝[>] (0 : ℝ),
      ∀ z ∈ Function.support ρ, |u (x - z + s • d) - u (x - z)| ≤ s * c) :
    |fderiv ℝ (ρ ⋆[lsmul ℝ ℝ, m] u) x d| ≤ c := by
  have hup : fderiv ℝ (ρ ⋆[lsmul ℝ ℝ, m] u) x d ≤ c :=
    hρc.fderiv_convolution_left_apply_le hρ hρ0 hρ1 hu <|
      h.mono fun s hs z hz ↦ by linarith [le_abs_self (u (x - z + s • d) - u (x - z)), hs z hz]
  have hneg := hρc.fderiv_convolution_left_apply_le hρ hρ0 hρ1 hu.neg (x := x) (d := d) (c := c) <|
    h.mono fun s hs z hz ↦ by
      simp only [Pi.neg_apply]
      linarith [neg_le_abs (u (x - z + s • d) - u (x - z)), hs z hz]
  rw [show ρ ⋆[lsmul ℝ ℝ, m] (-u) = -(ρ ⋆[lsmul ℝ ℝ, m] u) by
      ext y; simp [convolution_def, integral_neg], fderiv_neg, neg_apply] at hneg
  exact abs_le.2 ⟨by linarith, hup⟩

private lemma eventually_abs_fderiv_mollified_pullback_le {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] {a b t₀ : ℝ} {L K : ℝ≥0} {v : ℝ → E → E}
    (hv_cont : Continuous (uncurry v)) (hv_lip : ∀ t, LipschitzWith L (v t))
    (hv_bound : ∃ M, ∀ t, ‖v t 0‖ ≤ M) (ht₀ : t₀ ∈ Icc a b)
    {ψ : E → ℝ} (hψ_lip : LipschitzWith K ψ) {R₁ : ℝ}
    (hu_zero : ∀ r' ∈ Icc (a - 1) (b + 1), ∀ x' : E, R₁ < ‖x'‖ →
      ψ (nonautonomousFlow v hv_cont hv_lip hv_bound r' t₀ x') = 0)
    {β : ℕ → ContDiffBump (0 : ℝ × E)} (hrOut : Tendsto (fun n ↦ (β n).rOut) atTop (𝓝 0))
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n in atTop, ∀ r ∈ Ioo a b, ∀ x : E,
      |fderiv ℝ ((β n).normed Measure.addHaar ⋆[lsmul ℝ ℝ, Measure.addHaar]
        fun q : ℝ × E ↦ ψ (nonautonomousFlow v hv_cont hv_lip hv_bound q.1 t₀ q.2))
        (r, x) (1, v r x)| ≤
        ((K : ℝ) * Real.exp (L * (b - a + 2))) * η := by
  let Φ := nonautonomousFlow v hv_cont hv_lip hv_bound
  let u : ℝ × E → ℝ := fun q ↦ ψ (Φ q.1 t₀ q.2)
  have hΦ_cont : Continuous fun p : (ℝ × ℝ) × E ↦ Φ p.1.1 p.1.2 p.2 :=
    continuous_nonautonomousFlow v hv_cont hv_lip hv_bound
  have hloc : LocallyIntegrable u Measure.addHaar :=
    (hψ_lip.continuous.comp (hΦ_cont.comp
      ((continuous_fst.prodMk continuous_const).prodMk continuous_snd))).locallyIntegrable
  -- Step 1: Compact-region uniform continuity modulus and speed bound for `v`
  let Kcomp : Set (ℝ × E) := Icc (a - 1) (b + 1) ×ˢ closedBall (0 : E) (R₁ + 2)
  have hKcomp : IsCompact Kcomp := isCompact_Icc.prod (isCompact_closedBall _ _)
  obtain ⟨V₀, hV₀⟩ := hKcomp.exists_bound_of_continuousOn hv_cont.continuousOn
  set V : ℝ := max V₀ 0
  obtain ⟨ρ, hρ_pos, hρ⟩ := Metric.uniformContinuousOn_iff.1
    (hKcomp.uniformContinuousOn_of_continuous hv_cont.continuousOn) η hη
  let CLip : ℝ := (K : ℝ) * Real.exp (L * (b - a + 2))
  have hhalf_pos : (0 : ℝ) < 1 / 2 := by norm_num
  have hquarter_pos : (0 : ℝ) < 1 / 4 := by norm_num
  filter_upwards [hrOut.eventually (gt_mem_nhds (lt_min hquarter_pos (half_pos hρ_pos)))]
    with n hn r hr x
  have hn_quarter : (β n).rOut < 1 / 4 := hn.trans_le (min_le_left _ _)
  have hn_half : (β n).rOut < 1 / 2 := hn_quarter.trans (by norm_num)
  have hn_rho : (β n).rOut < ρ / 2 := hn.trans_le (min_le_right _ _)
  -- Step 2: Vanishing outside `closedBall 0 (R₁ + 1)` vs. finite-difference flow bound inside
  by_cases hx : R₁ + 1 < ‖x‖
  · rw [fderiv_convolution_bump_eq_zero_of_lt_norm hu_zero hn_quarter.le hr hx, zero_apply,
      abs_zero]
    exact mul_nonneg (by positivity) hη.le
  · push Not at hx
    refine abs_fderiv_convolution_left_apply_le (β n).hasCompactSupport_normed
      (β n).contDiff_normed (β n).nonneg_normed (β n).integral_normed hloc ?_
    have hgron0 : Tendsto (gronwallBound 0 (L : ℝ) V) (𝓝 0) (𝓝 0) := by
      simpa [gronwallBound_x0] using
        (continuous_iff_continuousAt.2 fun τ ↦
          (hasDerivAt_gronwallBound 0 (L : ℝ) V τ).continuousAt).tendsto 0
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.eventually_nhds_iff.1
      (Metric.tendsto_nhds.1 hgron0 (min (1 / 2) (ρ / 2)) (lt_min hhalf_pos (half_pos hρ_pos)))
    filter_upwards [Ioo_mem_nhdsGT (lt_min (lt_min hhalf_pos (half_pos hρ_pos)) hδ₁_pos)]
      with δ hδ z hz
    rw [(β n).support_normed_eq, mem_ball_zero_iff] at hz
    have hτ_half : |z.1| < 1 / 2 := (norm_fst_le z).trans_lt (hz.trans hn_half)
    have hy_half : ‖z.2‖ < 1 / 2 := (norm_snd_le z).trans_lt (hz.trans hn_half)
    have hy_rho : ‖z.2‖ < ρ / 2 := (norm_snd_le z).trans_lt (hz.trans hn_rho)
    have hδ_half : δ < 1 / 2 := hδ.2.trans_le ((min_le_left _ _).trans (min_le_left _ _))
    have hδ_rho : δ < ρ / 2 := hδ.2.trans_le ((min_le_left _ _).trans (min_le_right _ _))
    set r' : ℝ := r - z.1
    set x' : E := x - z.2
    have hrx_mem : (r, x) ∈ Kcomp :=
      ⟨⟨by linarith [hr.1], by linarith [hr.2]⟩, by rw [mem_closedBall_zero_iff]; linarith⟩
    have hx'_norm : ‖x'‖ ≤ R₁ + 3 / 2 := (norm_sub_le x z.2).trans (by linarith)
    have hr'_lo : a - 1 / 2 ≤ r' := by linarith [hr.1, (abs_lt.1 hτ_half).2]
    have hr'_hi : r' ≤ b + 1 / 2 := by linarith [hr.2, (abs_lt.1 hτ_half).1]
    -- Step 3: Short-time Euler error `‖x' + δ • v r x - Φ r' (r' + δ) x'‖ ≤ δ * η`
    have hv_diff (σ : ℝ) (hσ : σ ∈ Icc r' (r' + δ)) : ‖v r x - v σ (Φ r' σ x')‖ ≤ η := by
      have hdev_ball : dist (Φ r' σ x') x' < min (1 / 2) (ρ / 2) := by
        have hgron_dev := dist_le_of_approx_trajectories_ODE (v := v) (K := L) (a := r')
          (b := r' + δ) (f := fun τ ↦ Φ r' τ x') (f' := fun τ ↦ v τ (Φ r' τ x')) (εf := 0)
          (g := fun _ ↦ x') (g' := fun _ ↦ 0) (εg := V) (δ := 0) hv_lip
          (continuous_nonautonomousFlow_right v hv_cont hv_lip hv_bound r' x').continuousOn
          (fun τ _ ↦ (hasDerivAt_nonautonomousFlow v hv_cont hv_lip hv_bound r' τ
            x').hasDerivWithinAt)
          (fun _ _ ↦ by simp) continuousOn_const
          (fun τ _ ↦ (hasDerivAt_const τ x').hasDerivWithinAt)
          (fun τ hτ ↦ by
            rw [dist_zero_left]
            exact (hV₀ (τ, x') ⟨⟨by linarith [hτ.1], by linarith [hτ.2]⟩,
              by rw [mem_closedBall_zero_iff]; linarith⟩).trans (le_max_left _ _))
          (by simp [Φ]) σ hσ
        rw [zero_add] at hgron_dev
        have hgron_eps := hδ₁ (y := δ) (by
          rw [Real.dist_eq, sub_zero, abs_of_pos hδ.1]; exact hδ.2.trans_le (min_le_right _ _))
        rw [Real.dist_eq, sub_zero] at hgron_eps
        exact hgron_dev.trans_lt ((gronwallBound_mono le_rfl (le_max_right V₀ 0) L.coe_nonneg
          (by linarith [hσ.2])).trans_lt ((le_abs_self _).trans_lt hgron_eps))
      have hσ_mem : (σ, Φ r' σ x') ∈ Kcomp := ⟨⟨by linarith [hσ.1], by linarith [hσ.2]⟩, by
        rw [mem_closedBall_zero_iff]
        have : ‖Φ r' σ x'‖ ≤ ‖x'‖ + dist (Φ r' σ x') x' := by
          rw [dist_eq_norm]; linarith [norm_sub_norm_le (Φ r' σ x') x']
        linarith [hdev_ball.trans_le (min_le_left _ _)]⟩
      have hdist_rx : dist (r, x) (σ, Φ r' σ x') < ρ := by
        rw [Prod.dist_eq, max_lt_iff]
        refine ⟨?_, ?_⟩
        · rw [Real.dist_eq, show r - σ = z.1 - (σ - r') by simp [r']; ring]
          have hτ_rho : |z.1| < ρ / 2 := (norm_fst_le z).trans_lt (hz.trans hn_rho)
          have hsub_eq := (abs_sub z.1 (σ - r')).trans_eq
            (by rw [abs_of_nonneg (sub_nonneg.2 hσ.1)])
          linarith [hσ.2, hδ_rho]
        · calc dist x (Φ r' σ x') ≤ dist x x' + dist x' (Φ r' σ x') := dist_triangle _ _ _
            _ = ‖z.2‖ + dist (Φ r' σ x') x' := by
              rw [dist_eq_norm, show x - x' = z.2 by simp [x'], dist_comm]
            _ < ρ / 2 + ρ / 2 := add_lt_add hy_rho (hdev_ball.trans_le (min_le_right _ _))
            _ = ρ := add_halves ρ
      rw [← dist_eq_norm]
      exact (hρ (r, x) hrx_mem (σ, Φ r' σ x') hσ_mem hdist_rx).le
    have hcont_vΦ : Continuous fun σ ↦ v σ (Φ r' σ x') :=
      hv_cont.comp (continuous_id.prodMk
        (continuous_nonautonomousFlow_right v hv_cont hv_lip hv_bound r' x'))
    have hstep_err : dist (x' + δ • v r x) (Φ r' (r' + δ) x') ≤ δ * η := by
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := r') (b := r' + δ)
        (f := fun σ ↦ Φ r' σ x') (f' := fun σ ↦ v σ (Φ r' σ x'))
        (fun σ _ ↦ hasDerivAt_nonautonomousFlow v hv_cont hv_lip hv_bound r' σ x')
        (hcont_vΦ.intervalIntegrable r' (r' + δ))
      dsimp only [Φ] at hftc ⊢
      rw [nonautonomousFlow_self] at hftc
      rw [dist_eq_norm, show (x' + δ • v r x) - nonautonomousFlow v hv_cont hv_lip hv_bound r'
          (r' + δ) x' = ∫ σ in r'..(r' + δ), (v r x - v σ (Φ r' σ x')) by
        rw [intervalIntegral.integral_sub intervalIntegrable_const
            (hcont_vΦ.intervalIntegrable r' (r' + δ)),
          intervalIntegral.integral_const, add_sub_cancel_left, hftc]; abel]
      simpa [abs_of_pos hδ.1, mul_comm] using
        intervalIntegral.norm_integral_le_of_norm_le_const (a := r') (b := r' + δ) (C := η)
          fun σ hσ ↦ by rw [uIoc_of_le (by linarith [hδ.1])] at hσ; exact hv_diff σ ⟨hσ.1.le, hσ.2⟩
    -- Step 4: Propagate step error via flow cocycle identity and Grönwall stability
    have htime : |t₀ - (r' + δ)| ≤ b - a + 2 :=
      abs_le.2 ⟨by linarith [ht₀.1, hr'_hi, hδ_half], by linarith [ht₀.2, hr'_lo, hδ.1]⟩
    rw [show (r, x) - z + δ • (1, v r x) = (r' + δ, x' + δ • v r x) by ext <;> simp [r', x'],
      show (r, x) - z = (r', x') by ext <;> simp [r', x']]
    change |ψ (Φ (r' + δ) t₀ (x' + δ • v r x)) - ψ (Φ r' t₀ x')| ≤ δ * (CLip * η)
    dsimp only [Φ]
    rw [← nonautonomousFlow_trans v hv_cont hv_lip hv_bound r' (r' + δ) t₀ x', ← Real.dist_eq]
    exact (hψ_lip.dist_le_mul _ _).trans <| (mul_le_mul_of_nonneg_left
      (dist_nonautonomousFlow_le v hv_cont hv_lip hv_bound (r' + δ) t₀ _ _) K.coe_nonneg).trans <|
      (mul_le_mul_of_nonneg_left (mul_le_mul
        (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left htime L.coe_nonneg))
        hstep_err (by positivity) (Real.exp_nonneg _)) K.coe_nonneg).trans_eq
      (by simp [CLip]; ring)

private lemma integral_eq_integral_map_of_lipschitzWith {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] {v : ℝ → E → E} {a b : ℝ} (hab : a ≤ b)
    (hv_cont : ContinuousOn (uncurry v) (Icc a b ×ˢ univ))
    (hv_lip : ∀ R : ℝ, 0 ≤ R →
      ∃ L : ℝ≥0, ∀ t ∈ Icc a b, LipschitzOnWith L (v t) (closedBall 0 R))
    (hv_growth : ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc a b, ∀ x : E, ‖v t x‖ ≤ C * (1 + ‖x‖))
    {ν : ℝ → FiniteMeasure E} (hν_cont : ContinuousOn ν (Icc a b))
    (hν_ce : TauCeti.IsContinuityEquation (fun t ↦ (ν t : Measure E)) v a b)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Icc a b) {K : ℝ≥0} {ψ : E → ℝ} (hψ_lip : LipschitzWith K ψ)
    (hψc : HasCompactSupport ψ) :
    ∫ x, ψ x ∂(ν t₀ : Measure E) =
      ∫ x, ψ (nonautLinearGrowthFlow v a b hab hv_cont hv_lip hv_growth a t₀ x)
        ∂(ν a : Measure E) := by
  -- Step 1: Cutoff radii `R_ψ`, `R₁`, `R_cut` and backward-Grönwall vanishing on `R₁ < ‖x'‖`
  have ⟨C, hC0, hC⟩ := hv_growth
  obtain ⟨R₀, hR₀⟩ := hψc.isCompact.isBounded.subset_closedBall (0 : E)
  let R_ψ : ℝ := max R₀ 0
  have htsupp_ψ : tsupport ψ ⊆ closedBall (0 : E) R_ψ :=
    hR₀.trans (closedBall_subset_closedBall (le_max_left _ _))
  let R₁ : ℝ := (1 + R_ψ) * Real.exp (C * (b - a + 1))
  have hR₁0 : 0 ≤ R₁ := by positivity
  let R_cut : ℝ := (1 + R₁) * Real.exp (C * (b - a)) + 2
  have hR_cut0 : 0 ≤ R_cut := by positivity
  have hR₁_cut : R₁ + 1 ≤ R_cut := by
    have hexp : 1 ≤ Real.exp (C * (b - a)) := Real.one_le_exp (mul_nonneg hC0 (sub_nonneg.2 hab))
    dsimp [R_cut]
    nlinarith
  let v_cut := truncatedTimeField v a b hab R_cut
  have hv_cut_cont : Continuous (uncurry v_cut) := continuous_truncatedTimeField hab hv_cont hR_cut0
  obtain ⟨L_cut, hv_cut_lip⟩ := lipschitzWith_truncatedTimeField hab hv_lip hR_cut0
  have hv_cut_bound := exists_norm_truncatedTimeField_zero_le hab ⟨C, hC0, hC⟩ R_cut
  let Φ_cut := nonautonomousFlow v_cut hv_cut_cont hv_cut_lip hv_cut_bound
  have hu_zero : ∀ r' ∈ Icc (a - 1) (b + 1), ∀ x' : E, R₁ < ‖x'‖ → ψ (Φ_cut r' t₀ x') = 0 := by
    intro r' hr' x' hx'
    have hgr := one_add_norm_le_of_hasDerivAt_linearGrowth
      (fun τ ↦ hasDerivAt_nonautonomousFlow v_cut hv_cut_cont hv_cut_lip hv_cut_bound r' τ x')
      (fun τ z ↦ norm_truncatedTimeField_le hab hC0 hC hR_cut0 τ z) t₀ r'
    rw [nonautonomousFlow_self] at hgr
    exact eq_zero_of_one_add_norm_le_exp hC0 htsupp_ψ
      (abs_le.2 ⟨by linarith [hr'.1, ht₀.2], by linarith [hr'.2, ht₀.1]⟩) hgr hx'
  -- Step 2: Time-space mollification of `u(r, x) = ψ(Φ_cut(r, t₀, x))` and endpoint convergence
  let m : Measure (ℝ × E) := Measure.addHaar
  let u : ℝ × E → ℝ := fun q ↦ ψ (Φ_cut q.1 t₀ q.2)
  have hu_cont : Continuous u :=
    hψ_lip.continuous.comp ((continuous_nonautonomousFlow v_cut hv_cut_cont hv_cut_lip
      hv_cut_bound).comp ((continuous_fst.prodMk continuous_const).prodMk continuous_snd))
  obtain ⟨M, hM⟩ := hψ_lip.continuous.bounded_above_of_compact_support hψc
  have huM (q : ℝ × E) : ‖u q‖ ≤ M := hM _
  have hloc : LocallyIntegrable u m := hu_cont.locallyIntegrable
  let β (n : ℕ) : ContDiffBump (0 : ℝ × E) :=
    ContDiffBump.shrinking (show (0 : ℝ) < 1 / 4 by norm_num) n
  have hrOut : Tendsto (fun n ↦ (β n).rOut) atTop (𝓝 0) :=
    ContDiffBump.tendsto_rOut_shrinking (c := (0 : ℝ × E)) (by norm_num : (0 : ℝ) < 1 / 4)
  let un (n : ℕ) : ℝ × E → ℝ := (β n).normed m ⋆[lsmul ℝ ℝ, m] u
  have hun_cd (n : ℕ) : ContDiff ℝ 1 (un n) :=
    (β n).hasCompactSupport_normed.contDiff_convolution_left (lsmul ℝ ℝ) (β n).contDiff_normed hloc
  have hun_M (n : ℕ) (q : ℝ × E) : ‖un n q‖ ≤ M :=
    norm_convolution_lsmul_le_of_forall_norm_le (β n).support_normed_eq.subset
      (β n).nonneg_normed (β n).integral_normed fun _ _ ↦ huM _
  have hun_lim (q : ℝ × E) : Tendsto (fun n ↦ un n q) atTop (𝓝 (u q)) :=
    ContDiffBump.convolution_tendsto_right_of_continuous hrOut hu_cont q
  have hlim_bd (r₀ : ℝ) :
      Tendsto (fun n ↦ ∫ x, un n (r₀, x) ∂(ν r₀ : Measure E)) atTop
        (𝓝 (∫ x, u (r₀, x) ∂(ν r₀ : Measure E))) :=
    tendsto_integral_of_dominated_convergence (fun _ ↦ M)
      (fun n ↦ ((hun_cd n).continuous.comp (Continuous.prodMk_right r₀)).aestronglyMeasurable)
      (integrable_const M) (fun n ↦ ae_of_all _ fun _ ↦ hun_M n _)
      (ae_of_all _ fun x ↦ hun_lim (r₀, x))
  -- Step 3: Continuity-equation transport residual vanishes along `un`
  have hmatch (n : ℕ) {r : ℝ} (hr : r ∈ Ioo a b) (x : E) :
      fderiv ℝ (un n) (r, x) (1, v r x) = fderiv ℝ (un n) (r, x) (1, v_cut r x) := by
    by_cases hx : R₁ + 1 < ‖x‖
    · have hn_q : (β n).rOut ≤ 1 / 4 := by
        simp only [β, ContDiffBump.rOut_shrinking]
        exact div_le_self (by norm_num) (by linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)])
      rw [show fderiv ℝ (un n) (r, x) = 0 from
        fderiv_convolution_bump_eq_zero_of_lt_norm (u := u) hu_zero hn_q hr hx]
      simp
    · push Not at hx
      rw [show v_cut r x = v r x from
        truncatedTimeField_eq_self v hab (Ioo_subset_Icc_self hr) (hx.trans hR₁_cut)]
  have hlim_tr :
      Tendsto (fun n ↦ ∫ r in a..t₀, ∫ x, fderiv ℝ (un n) (r, x) (1, v r x) ∂(ν r : Measure E))
        atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
    let CLip : ℝ := (K : ℝ) * Real.exp (L_cut * (b - a + 2))
    have hCLip0 : 0 ≤ CLip := by positivity
    set Imass : ℝ := ∫ r in Ioo a b, (ν r : Measure E).real univ
    have hImass_nonneg : 0 ≤ Imass := integral_nonneg fun _ ↦ measureReal_nonneg
    set η : ℝ := ε / ((CLip + 1) * (Imass + 1))
    have hη : 0 < η := by positivity
    filter_upwards [eventually_abs_fderiv_mollified_pullback_le hv_cut_cont hv_cut_lip hv_cut_bound
      ht₀ hψ_lip hu_zero hrOut hη] with n hn
    rw [Real.dist_eq, sub_zero, ← Real.norm_eq_abs]
    have hsub : uIoc a t₀ ⊆ Icc a b :=
      uIoc_subset_uIcc.trans (uIcc_subset_Icc (left_mem_Icc.2 hab) ht₀)
    have hint_mass := integrableOn_Icc_of_Ioo hν_ce.integrableOn_measureReal_univ
    have hDu : ∀ q, ‖fderiv ℝ (un n) q‖ ≤ _ :=
      ((β n).hasCompactSupport_normed (μ := m)).norm_fderiv_convolution_left_le
        (β n).contDiff_normed hloc huM
    have hfI := (integrableOn_Icc_of_Ioo
      (hν_ce.integrableOn_integral_fderiv_of_norm_fderiv_le hDu).norm).mono_set hsub
    have hae : ∀ᵐ r ∂volume.restrict (uIoc a t₀), r ∈ Ioo a b :=
      ae_restrict_of_ae_restrict_of_subset hsub <| by
        rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]; exact ae_restrict_mem measurableSet_Ioo
    have hbound_int :=
      calc ‖∫ r in a..t₀, ∫ x, fderiv ℝ (un n) (r, x) (1, v r x) ∂(ν r : Measure E)‖
          ≤ ∫ r in uIoc a t₀, ‖∫ x, fderiv ℝ (un n) (r, x) (1, v r x) ∂(ν r : Measure E)‖ :=
            intervalIntegral.norm_integral_le_integral_norm_uIoc
        _ ≤ ∫ r in uIoc a t₀, (CLip * η) * (ν r : Measure E).real univ :=
            setIntegral_mono_ae_restrict hfI ((hint_mass.mono_set hsub).const_mul _) <|
              hae.mono fun r hr ↦ norm_integral_le_of_norm_le_const (ae_of_all _ fun x ↦ by
                rw [Real.norm_eq_abs, hmatch n hr x]; exact hn r hr x)
        _ ≤ ∫ r in Icc a b, (CLip * η) * (ν r : Measure E).real univ :=
            setIntegral_mono_set (hint_mass.const_mul _)
              (ae_of_all _ fun _ ↦ mul_nonneg (mul_nonneg hCLip0 hη.le) measureReal_nonneg)
              hsub.eventuallySubset
        _ = (CLip * η) * Imass := by
            rw [integral_const_mul, setIntegral_congr_set (Ioo_ae_eq_Icc (μ := volume) (a := a)
              (b := b)).symm]
    refine hbound_int.trans_lt ?_
    calc (CLip * η) * Imass = ε * ((CLip * Imass) / ((CLip + 1) * (Imass + 1))) := by
          simp only [η]; ring
      _ < ε * 1 := mul_lt_mul_of_pos_left ((div_lt_one (by positivity)).2 (by nlinarith)) hε
      _ = ε := mul_one ε
  -- Step 4: Equate truncated-flow integral to `nonautLinearGrowthFlow`
  have hfinal := tendsto_nhds_unique
    (hlim_tr.congr fun n ↦
      hν_ce.intervalIntegral_integral_fderiv_eq_sub hν_cont (hun_cd n) (hun_M n)
        ((β n).hasCompactSupport_normed.norm_fderiv_convolution_left_le
          (β n).contDiff_normed hloc huM) (left_mem_Icc.2 hab) ht₀)
    ((hlim_bd t₀).sub (hlim_bd a))
  have h_eq_cut : ∫ x, ψ x ∂(ν t₀ : Measure E) = ∫ x, ψ (Φ_cut a t₀ x) ∂(ν a : Measure E) := by
    have ht₀_id : (fun x ↦ u (t₀, x)) = ψ := by ext x; simp [u, Φ_cut]
    rw [ht₀_id] at hfinal
    linarith
  rw [h_eq_cut]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  by_cases hx : ‖x‖ ≤ R₁
  · have hRx : (1 + ‖x‖) * Real.exp (C * (b - a)) ≤ R_cut := by
      have hbd : (1 + ‖x‖) * Real.exp (C * (b - a)) ≤ (1 + R₁) * Real.exp (C * (b - a)) :=
        mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
      dsimp [R_cut]; linarith
    dsimp only
    rw [nonautLinearGrowthFlow_eq_truncated v hab hv_cont hv_lip hv_growth hC0 hC hRx
      hv_cut_cont hv_cut_lip hv_cut_bound (left_mem_Icc.2 hab) ht₀]
  · push Not at hx
    dsimp only
    rw [hu_zero a ⟨by linarith, by linarith⟩ x hx]
    have hback := norm_nonautLinearGrowthFlow_le v hab hv_cont hv_lip hv_growth hC ht₀
      (left_mem_Icc.2 hab) (nonautLinearGrowthFlow v a b hab hv_cont hv_lip hv_growth a t₀ x)
    rw [nonautLinearGrowthFlow_trans v hab hv_cont hv_lip hv_growth (left_mem_Icc.2 hab) ht₀
      (left_mem_Icc.2 hab) x, nonautLinearGrowthFlow_self] at hback
    exact (eq_zero_of_one_add_norm_le_exp hC0 htsupp_ψ
      (abs_le.2 ⟨by linarith [ht₀.2], by linarith [ht₀.1]⟩) hback hx).symm

private lemma integral_eq_integral_comp_of_tendsto {E : Type*}
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    {μ ν : Measure E} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {Φ : E → E} (hΦ : Continuous Φ)
    {fn : ℕ → E → ℝ} (hfn_cont : ∀ n, Continuous (fn n)) {M : ℝ}
    (hfn_bd : ∀ n x, ‖fn n x‖ ≤ M) {f : E → ℝ}
    (hfn_lim : ∀ x, Tendsto (fun n ↦ fn n x) atTop (𝓝 (f x)))
    (heq : ∀ n, ∫ x, fn n x ∂ν = ∫ x, fn n (Φ x) ∂μ) :
    ∫ x, f x ∂ν = ∫ x, f (Φ x) ∂μ :=
  tendsto_nhds_unique
    ((tendsto_integral_of_dominated_convergence (fun _ ↦ M)
      (fun n ↦ (hfn_cont n).aestronglyMeasurable) (integrable_const M)
      (fun n ↦ ae_of_all _ fun _ ↦ hfn_bd n _) (ae_of_all _ fun _ ↦ hfn_lim _)).congr heq)
    (tendsto_integral_of_dominated_convergence (fun _ ↦ M)
      (fun n ↦ ((hfn_cont n).comp hΦ).aestronglyMeasurable) (integrable_const M)
      (fun n ↦ ae_of_all _ fun _ ↦ hfn_bd n _) (ae_of_all _ fun _ ↦ hfn_lim _))

private lemma integral_eq_integral_map_of_compactlySupported {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] {v : ℝ → E → E} {a b : ℝ} (hab : a ≤ b)
    (hv_cont : ContinuousOn (uncurry v) (Icc a b ×ˢ univ))
    (hv_lip : ∀ R : ℝ, 0 ≤ R →
      ∃ L : ℝ≥0, ∀ t ∈ Icc a b, LipschitzOnWith L (v t) (closedBall 0 R))
    (hv_growth : ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc a b, ∀ x : E, ‖v t x‖ ≤ C * (1 + ‖x‖))
    {ν : ℝ → FiniteMeasure E} (hν_cont : ContinuousOn ν (Icc a b))
    (hν_ce : TauCeti.IsContinuityEquation (fun t ↦ (ν t : Measure E)) v a b)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Icc a b) (f : C_c(E, ℝ)) :
    ∫ x, f x ∂(ν t₀ : Measure E) =
      ∫ x, f (nonautLinearGrowthFlow v a b hab hv_cont hv_lip hv_growth a t₀ x)
        ∂(ν a : Measure E) := by
  let m : Measure E := Measure.addHaar
  let ρ (n : ℕ) : ContDiffBump (0 : E) := ContDiffBump.shrinking one_pos n
  let fn (n : ℕ) : E → ℝ := (ρ n).normed m ⋆[lsmul ℝ ℝ, m] f
  obtain ⟨M, hM⟩ := f.continuous.bounded_above_of_compact_support f.hasCompactSupport
  have hfn_cd (n : ℕ) : ContDiff ℝ 1 (fn n) :=
    (ρ n).hasCompactSupport_normed.contDiff_convolution_left (lsmul ℝ ℝ) (ρ n).contDiff_normed
      f.continuous.locallyIntegrable
  have hfn_cs (n : ℕ) : HasCompactSupport (fn n) :=
    (ρ n).hasCompactSupport_normed.convolution _ f.hasCompactSupport
  exact integral_eq_integral_comp_of_tendsto
    (continuous_nonautLinearGrowthFlow_apply v hab hv_cont hv_lip hv_growth
      (left_mem_Icc.2 hab) ht₀)
    (fun n ↦ (hfn_cd n).continuous)
    (fun n x ↦ norm_convolution_lsmul_le_of_forall_norm_le (ρ n).support_normed_eq.subset
      (ρ n).nonneg_normed (ρ n).integral_normed fun _ _ ↦ hM _)
    (fun x ↦ ContDiffBump.convolution_tendsto_right_of_continuous
      (ContDiffBump.tendsto_rOut_shrinking one_pos) f.continuous x)
    fun n ↦ by
      obtain ⟨K, hK⟩ := (hfn_cd n).lipschitzWith_of_hasCompactSupport (hfn_cs n) one_ne_zero
      exact integral_eq_integral_map_of_lipschitzWith hab hv_cont hv_lip hv_growth hν_cont hν_ce ht₀
        hK (hfn_cs n)

end InternalHelpers

/-! ### 2. Pushforward representation and uniqueness -/

/-- **Pushforward representation on `[a, b]` under linear growth.** Let `ν : ℝ → FiniteMeasure E`
be narrowly continuous on `[a, b]` and solve `TauCeti.IsContinuityEquation` for a jointly
continuous, ball-locally Lipschitz vector field `v` with linear growth on `[a, b]`. Then for every
`s, t ∈ [a, b]`, `ν t` is the pushforward of `ν s` along `ODE.nonautLinearGrowthFlow`. -/
theorem eq_map_nonautLinearGrowthFlow_of_isContinuityEquation
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {v : ℝ → E → E} {a b : ℝ} (hab : a ≤ b)
    (hv_cont : ContinuousOn (uncurry v) (Icc a b ×ˢ univ))
    (hv_lip : ∀ R : ℝ, 0 ≤ R →
      ∃ L : ℝ≥0, ∀ t ∈ Icc a b, LipschitzOnWith L (v t) (closedBall 0 R))
    (hv_growth : ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc a b, ∀ x : E, ‖v t x‖ ≤ C * (1 + ‖x‖))
    {ν : ℝ → FiniteMeasure E} (hν_cont : ContinuousOn ν (Icc a b))
    (hν_ce : TauCeti.IsContinuityEquation (fun t ↦ (ν t : Measure E)) v a b)
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    (ν t : Measure E) = (ν s : Measure E).map
      (nonautLinearGrowthFlow v a b hab hv_cont hv_lip hv_growth s t) := by
  have hleft {r : ℝ} (hr : r ∈ Icc a b) :
      (ν r : Measure E) = (ν a : Measure E).map
        (nonautLinearGrowthFlow v a b hab hv_cont hv_lip hv_growth a r) := by
    have hΦ_cont_r :
        Continuous (nonautLinearGrowthFlow v a b hab hv_cont hv_lip hv_growth a r) :=
      continuous_nonautLinearGrowthFlow_apply v hab hv_cont hv_lip hv_growth
        (left_mem_Icc.2 hab) hr
    refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun g ↦ ?_
    let χ : ContDiffBump (0 : E) := ⟨1, 2, one_pos, one_lt_two⟩
    let scale (n : ℕ) : ℝ := ((n : ℝ) + 1)⁻¹
    have hscale : Tendsto scale atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.congr fun _ ↦ one_div _
    let gc (n : ℕ) : C_c(E, ℝ) :=
      ⟨⟨fun x ↦ χ (scale n • x) * g x,
        (χ.continuous.comp (continuous_const.smul continuous_id)).mul g.continuous⟩,
        (χ.hasCompactSupport.comp_homeomorph
          (Homeomorph.smulOfNeZero (scale n) (by positivity))).mul_right⟩
    have hgc_M (n : ℕ) (x : E) : ‖gc n x‖ ≤ ‖g‖ := by
      change ‖χ (scale n • x) * g x‖ ≤ ‖g‖
      rw [norm_mul, Real.norm_of_nonneg χ.nonneg]
      exact (mul_le_mul χ.le_one (g.norm_coe_le_norm x) (norm_nonneg _) zero_le_one).trans_eq
        (one_mul _)
    have hgc_lim (x : E) : Tendsto (fun n ↦ gc n x) atTop (𝓝 (g x)) := by
      have hc0 := (χ.continuous.tendsto (0 : E)).comp (by simpa using hscale.smul_const x)
      rw [χ.one_of_mem_closedBall (mem_closedBall_self (by norm_num))] at hc0
      change Tendsto (fun n ↦ χ (scale n • x) * g x) atTop (𝓝 (g x))
      simpa using hc0.mul_const (g x)
    refine (integral_eq_integral_comp_of_tendsto hΦ_cont_r (fun n ↦ (gc n).continuous) hgc_M
      hgc_lim fun n ↦ integral_eq_integral_map_of_compactlySupported hab hv_cont hv_lip hv_growth
        hν_cont hν_ce hr (gc n)).trans ?_
    exact (integral_map hΦ_cont_r.measurable.aemeasurable g.continuous.aestronglyMeasurable).symm
  have hΦst_meas :
      Measurable (nonautLinearGrowthFlow v a b hab hv_cont hv_lip hv_growth s t) :=
    (continuous_nonautLinearGrowthFlow_apply v hab hv_cont hv_lip hv_growth hs ht).measurable
  have hΦas_meas :
      Measurable (nonautLinearGrowthFlow v a b hab hv_cont hv_lip hv_growth a s) :=
    (continuous_nonautLinearGrowthFlow_apply v hab hv_cont hv_lip hv_growth
      (left_mem_Icc.2 hab) hs).measurable
  rw [hleft ht, hleft hs, Measure.map_map hΦst_meas hΦas_meas]
  congr 1
  ext x
  exact (nonautLinearGrowthFlow_trans v hab hv_cont hv_lip hv_growth
    (left_mem_Icc.2 hab) hs ht x).symm

/-- **Global pushforward representation on `[0, ∞)` under linear growth.** Let
`ν : ℝ → FiniteMeasure E` be narrowly continuous on `[0, ∞)` and solve
`TauCeti.IsContinuityEquation` on `(0, T)` for every `T > 0`, for a jointly continuous,
ball-locally Lipschitz vector field `v` with linear growth on each `[0, T]`. Then for all
`0 ≤ s` and `0 ≤ t`, `ν t` is the pushforward of `ν s` along `ODE.nonautLinearGrowthFlowIci`. -/
theorem eq_map_nonautLinearGrowthFlowIci_of_isContinuityEquation
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {v : ℝ → E → E}
    (hv_cont : ContinuousOn (uncurry v) (Ici 0 ×ˢ univ))
    (hv_lip : ∀ T : ℝ, 0 ≤ T → ∀ R : ℝ, 0 ≤ R →
      ∃ L : ℝ≥0, ∀ t ∈ Icc 0 T, LipschitzOnWith L (v t) (closedBall 0 R))
    (hv_growth : ∀ T : ℝ, 0 ≤ T →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc 0 T, ∀ x : E, ‖v t x‖ ≤ C * (1 + ‖x‖))
    {ν : ℝ → FiniteMeasure E} (hν_cont : ContinuousOn ν (Ici 0))
    (hν_ce : ∀ T : ℝ, 0 < T →
      TauCeti.IsContinuityEquation (fun t ↦ (ν t : Measure E)) v 0 T)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    (ν t : Measure E) = (ν s : Measure E).map
      (nonautLinearGrowthFlowIci v hv_cont hv_lip hv_growth s t) := by
  let T : ℝ := max s t + 1
  have hT_pos : 0 < T := by positivity
  have hT_nonneg : 0 ≤ T := hT_pos.le
  have hsT : s ∈ Icc 0 T := ⟨hs, (le_max_left s t).trans (le_add_of_nonneg_right zero_le_one)⟩
  have htT : t ∈ Icc 0 T := ⟨ht, (le_max_right s t).trans (le_add_of_nonneg_right zero_le_one)⟩
  have hflow : nonautLinearGrowthFlowIci v hv_cont hv_lip hv_growth s t =
      nonautLinearGrowthFlow v 0 T hT_nonneg
        (hv_cont.mono (prod_mono_left Icc_subset_Ici_self)) (hv_lip T hT_nonneg)
        (hv_growth T hT_nonneg) s t :=
    funext fun x ↦ nonautLinearGrowthFlowIci_eq_Icc v hv_cont hv_lip hv_growth hT_nonneg hsT htT x
  rw [hflow]
  exact eq_map_nonautLinearGrowthFlow_of_isContinuityEquation hT_nonneg
    (hv_cont.mono (prod_mono_left Icc_subset_Ici_self)) (hv_lip T hT_nonneg)
    (hv_growth T hT_nonneg) (hν_cont.mono Icc_subset_Ici_self) (hν_ce T hT_pos) hsT htT

/-- **Global pushforward representation on `ℝ` under linear growth.** Let
`ν : ℝ → FiniteMeasure E` be narrowly continuous on `ℝ` and solve
`TauCeti.IsContinuityEquation` on every `(a, b)` with `a < b`, for a jointly continuous,
ball-locally Lipschitz vector field `v` with linear growth on each `[-T, T]`. Then for all
`s, t : ℝ`, `ν t` is the pushforward of `ν s` along `ODE.nonautLinearGrowthFlowGlobal`. -/
theorem eq_map_nonautLinearGrowthFlowGlobal_of_isContinuityEquation
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {v : ℝ → E → E} (hv_cont : Continuous (uncurry v))
    (hv_lip : ∀ T : ℝ, 0 ≤ T → ∀ R : ℝ, 0 ≤ R →
      ∃ L : ℝ≥0, ∀ t ∈ Icc (-T) T, LipschitzOnWith L (v t) (closedBall 0 R))
    (hv_growth : ∀ T : ℝ, 0 ≤ T →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc (-T) T, ∀ x : E, ‖v t x‖ ≤ C * (1 + ‖x‖))
    {ν : ℝ → FiniteMeasure E} (hν_cont : Continuous ν)
    (hν_ce : ∀ a b : ℝ, a < b →
      TauCeti.IsContinuityEquation (fun t ↦ (ν t : Measure E)) v a b)
    (s t : ℝ) :
    (ν t : Measure E) = (ν s : Measure E).map
      (nonautLinearGrowthFlowGlobal v hv_cont hv_lip hv_growth s t) := by
  let T : ℝ := max |s| |t| + 1
  have hT_nonneg : 0 ≤ T := by positivity
  have h_le : -T ≤ T := by linarith [hT_nonneg]
  have h_lt : -T < T := by linarith [show (0 : ℝ) < T by positivity]
  have hsT : s ∈ Icc (-T) T :=
    abs_le.1 ((le_max_left |s| |t|).trans (le_add_of_nonneg_right zero_le_one))
  have htT : t ∈ Icc (-T) T :=
    abs_le.1 ((le_max_right |s| |t|).trans (le_add_of_nonneg_right zero_le_one))
  have hflow : nonautLinearGrowthFlowGlobal v hv_cont hv_lip hv_growth s t =
      nonautLinearGrowthFlow v (-T) T h_le hv_cont.continuousOn (hv_lip T hT_nonneg)
        (hv_growth T hT_nonneg) s t :=
    funext fun x ↦ nonautLinearGrowthFlowGlobal_eq_Icc v hv_cont hv_lip hv_growth h_le
      hv_cont.continuousOn (hv_lip T hT_nonneg) (hv_growth T hT_nonneg) hsT htT x
  rw [hflow]
  exact eq_map_nonautLinearGrowthFlow_of_isContinuityEquation h_le hv_cont.continuousOn
    (hv_lip T hT_nonneg) (hv_growth T hT_nonneg) hν_cont.continuousOn (hν_ce (-T) T h_lt)
    hsT htT

/-- **Uniqueness for the linear-growth continuity equation on `[a, b]`.** Two narrowly continuous
curves `ν₁, ν₂ : ℝ → FiniteMeasure E` solving the same linear-growth continuity equation on `(a, b)`
with `ν₁ a = ν₂ a` agree everywhere on `[a, b]`. -/
theorem eq_of_isContinuityEquation_linearGrowth
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {v : ℝ → E → E} {a b : ℝ} (hab : a ≤ b)
    (hv_cont : ContinuousOn (uncurry v) (Icc a b ×ˢ univ))
    (hv_lip : ∀ R : ℝ, 0 ≤ R →
      ∃ L : ℝ≥0, ∀ t ∈ Icc a b, LipschitzOnWith L (v t) (closedBall 0 R))
    (hv_growth : ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc a b, ∀ x : E, ‖v t x‖ ≤ C * (1 + ‖x‖))
    {ν₁ ν₂ : ℝ → FiniteMeasure E}
    (hν₁_cont : ContinuousOn ν₁ (Icc a b)) (hν₂_cont : ContinuousOn ν₂ (Icc a b))
    (hν₁_ce : TauCeti.IsContinuityEquation (fun t ↦ (ν₁ t : Measure E)) v a b)
    (hν₂_ce : TauCeti.IsContinuityEquation (fun t ↦ (ν₂ t : Measure E)) v a b)
    (ha : ν₁ a = ν₂ a) {t : ℝ} (ht : t ∈ Icc a b) : ν₁ t = ν₂ t := by
  have ha_mem : a ∈ Icc a b := left_mem_Icc.2 hab
  refine Subtype.ext ?_
  calc (ν₁ t : Measure E)
      = (ν₁ a : Measure E).map (nonautLinearGrowthFlow v a b hab hv_cont hv_lip hv_growth a t) :=
        eq_map_nonautLinearGrowthFlow_of_isContinuityEquation hab hv_cont hv_lip hv_growth
          hν₁_cont hν₁_ce ha_mem ht
    _ = (ν₂ a : Measure E).map (nonautLinearGrowthFlow v a b hab hv_cont hv_lip hv_growth a t) := by
        rw [ha]
    _ = (ν₂ t : Measure E) :=
        (eq_map_nonautLinearGrowthFlow_of_isContinuityEquation hab hv_cont hv_lip hv_growth
          hν₂_cont hν₂_ce ha_mem ht).symm

/-! ### 3. Exponential radial-dilation witnesses -/

/-- **Linear radial-dilation witness.** Any narrowly continuous solution on `[0, T]` of the
continuity equation with linear velocity field `v t x = x` is the pushforward along exponential
rescaling `x ↦ Real.exp t • x`. -/
theorem eq_map_exp_of_isContinuityEquation_smul
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {T : ℝ} (hT : 0 ≤ T) {ν : ℝ → FiniteMeasure E} (hν_cont : ContinuousOn ν (Icc 0 T))
    (hν_ce : TauCeti.IsContinuityEquation (fun t ↦ (ν t : Measure E))
      (fun (_ : ℝ) (x : E) ↦ x) 0 T)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    (ν t : Measure E) = (ν 0 : Measure E).map (fun x : E ↦ Real.exp t • x) := by
  let hl : ∀ R : ℝ, 0 ≤ R →
      ∀ t ∈ Icc 0 T, LipschitzOnWith (1 : ℝ≥0) (fun x : E ↦ x) (closedBall 0 R) :=
    fun _ _ _ _ ↦ LipschitzWith.id.lipschitzOnWith
  let hg : ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc 0 T, ∀ y : E, ‖y‖ ≤ C * (1 + ‖y‖) :=
    ⟨1, zero_le_one, fun _ _ y ↦ by linarith [norm_nonneg y]⟩
  have hflow : nonautLinearGrowthFlow (fun (_ : ℝ) (y : E) ↦ y) 0 T hT
      continuous_snd.continuousOn (fun R hR ↦ ⟨1, hl R hR⟩) hg 0 t =
      fun x : E ↦ Real.exp t • x := by
    ext x
    simpa only [sub_zero] using nonautLinearGrowthFlow_smul_witness (E := E) hT
      (left_mem_Icc.2 hT) ht x
  rw [← hflow]
  exact eq_map_nonautLinearGrowthFlow_of_isContinuityEquation hT continuous_snd.continuousOn
    (fun R hR ↦ ⟨1, hl R hR⟩) hg hν_cont hν_ce (left_mem_Icc.2 hT) ht

/-- **Active continuity of exponential dilation.** Pushing a finite measure `μ₀` forward along
`x ↦ Real.exp t • x` gives a narrowly continuous curve in `FiniteMeasure E`. -/
theorem continuous_finiteMeasure_map_exp_smul
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ₀ : FiniteMeasure E) :
    Continuous fun t : ℝ ↦ μ₀.map (fun x : E ↦ Real.exp t • x) := by
  refine continuous_iff_continuousAt.2 fun t₀ ↦
    FiniteMeasure.tendsto_iff_forall_integral_tendsto.2 fun f ↦ ?_
  have heq (t : ℝ) : ∫ x, f x ∂(μ₀.map (fun x : E ↦ Real.exp t • x) : Measure E) =
      ∫ x, f (Real.exp t • x) ∂(μ₀ : Measure E) :=
    integral_map ((continuous_const.smul continuous_id).measurable.aemeasurable)
      f.continuous.aestronglyMeasurable
  simp_rw [heq]
  exact tendsto_integral_filter_of_dominated_convergence (fun _ ↦ ‖f‖)
    (.of_forall fun _ ↦
      (f.continuous.comp (continuous_const.smul continuous_id)).aestronglyMeasurable)
    (.of_forall fun _ ↦ ae_of_all _ fun _ ↦ f.norm_coe_le_norm _) (integrable_const _)
    (ae_of_all _ fun x ↦
      (f.continuous.comp (Real.continuous_exp.smul continuous_const)).continuousAt)

/-- **Active PDE witness for exponential dilation.** For any finite measure `μ₀` with finite
first moment `∫⁻ x, ‖x‖ₑ ∂μ₀ < ∞`, the curve `t ↦ μ₀.map (fun x ↦ Real.exp t • x)` solves
`TauCeti.IsContinuityEquation` with linear velocity `v t x = x` on every interval `(a, b)`. -/
theorem isContinuityEquation_map_exp_smul
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (μ₀ : Measure E) [IsFiniteMeasure μ₀] (hμ₀ : ∫⁻ x, ‖x‖ₑ ∂μ₀ < ∞) (a b : ℝ) :
    TauCeti.IsContinuityEquation (fun t ↦ μ₀.map (fun x : E ↦ Real.exp t • x))
      (fun (_ : ℝ) (x : E) ↦ x) a b := by
  let γ : E → ℝ → E := fun x t ↦ Real.exp t • x
  have hγ_meas : Measurable (uncurry γ) :=
    ((Real.continuous_exp.comp continuous_snd).smul continuous_fst).measurable
  have hγ_ac (x : E) : AbsolutelyContinuousOnInterval (γ x) a b :=
    (Real.contDiff_exp.smul contDiff_const).contDiffOn.absolutelyContinuousOnInterval
  have hγ_deriv (x : E) (t : ℝ) : HasDerivAt (γ x) (γ x t) t :=
    (Real.hasDerivAt_exp t).smul_const x
  refine TauCeti.isContinuityEquation_map μ₀ hγ_meas continuous_snd.measurable
    (.of_forall hγ_ac) (.of_forall fun x ↦ .of_forall fun t _ ↦ hγ_deriv x t) ?_
  let C : ℝ≥0∞ := ENNReal.ofReal (Real.exp (max a b))
  have hbound (x : E) : ∫⁻ t in Ioo a b, ‖Real.exp t • x‖ₑ ≤ (C * volume (Ioo a b)) * ‖x‖ₑ := by
    refine (setLIntegral_mono' (g := fun _ ↦ C * ‖x‖ₑ) measurableSet_Ioo fun t ht ↦ ?_).trans_eq
      (by rw [setLIntegral_const]; ring)
    rw [eNorm_smul, Real.eNorm_eq_ofReal (Real.exp_pos t).le]
    gcongr
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (ht.2.le.trans (le_max_right a b)))
  exact ((lintegral_mono hbound).trans_eq (lintegral_const_mul _ measurable_id.eNorm)).trans_lt
    (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_Ioo_lt_top) hμ₀)

end MeasureTheory
