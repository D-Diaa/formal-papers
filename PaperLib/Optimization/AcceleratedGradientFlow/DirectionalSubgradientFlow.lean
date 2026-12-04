/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.AcceleratedGradientFlow.PhaseTransitionRate
public import PaperLib.Optimization.Nonconvex.DirectionalStationarity

import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Directional Subgradient Damped Flows and Sparsity-Promoting Lasso Selection

This module develops the nonsmooth continuous-time directional-subgradient extension of the
`r = 3` damped second-order ODE `X''(t) + (3 / t) • X'(t) + G(X(t), X'(t)) = 0` on real Hilbert
spaces:

1. **Rockafellar's directional derivative supremum and `IsDirectionalSubgradient`**: for globally
   convex `f : H → ℝ` continuous at `x`, `(f(x + s • p) - f(x)) / s → sSup {⟪ξ, p⟫ | ξ ∈ ∂f(x)}`
   as `s → 0⁺`, guaranteeing the existence of directional subgradients `G(x, p) ∈ ∂f(x)` maximizing
   `⟪ξ, p⟫` over `∂f(x)`.
2. **Nonsmooth `O(1 / t^2)` Lyapunov rate (`IsNonsmoothDampedSol`)**: along any `[0, α)` solution of
   `X''(t) + (3 / t) • X'(t) + G(X(t), X'(t)) = 0`, the right-hand difference quotient of
   `dampedLyapunovEnergy 3 f xStar X X'` converges to
   `2 * s * (f(X(s)) - f(xStar) - ⟪X(s) - xStar, G(X(s), X'(s))⟫) ≤ 0`, yielding monotonicity of
   the Lyapunov energy and `f(X(t)) - f(xStar) ≤ 2 * ‖x₀ - xStar‖^2 / t^2` on `(0, α)` (with
   automatic local Lipschitzness in finite dimensions).
3. **Sparsity-promoting Lasso directional subgradient (`lassoSparseSubgrad`)**: for
   `lassoObj A y lam x = 1 / 2 * ‖y - A x‖^2 + lam * ∑ i, |x_i|` (`lam ≥ 0`), we construct the
   soft-thresholded directional subgradient `lassoSparseSubgrad`, prove `IsDirectionalSubgradient`
   and Borel measurability in coordinates, and verify its soft-threshold formula at `x_i = p_i = 0`.

## Main declarations

- `Optimization.tendsto_directional_quotient_eq_sSup`,
  `Optimization.IsDirectionalSubgradient`, `Optimization.exists_isDirectionalSubgradient`.
- `Optimization.IsNonsmoothDampedSol`,
  `Optimization.tendsto_right_slope_dampedLyapunovEnergy_nonsmooth`,
  `Optimization.sub_min_le_of_isNonsmoothDampedSol`.
- `Optimization.softThreshold`, `Optimization.lassoObj`,
  `Optimization.lassoSparseSubgrad`,
  `Optimization.isDirectionalSubgradient_lassoSparseSubgrad`.
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Metric Set Topology
open scoped RealInnerProductSpace

namespace Optimization

section NonsmoothDirectional

/-- Rockafellar's directional derivative formula on a complete real Hilbert space: for any globally
convex `f : H → ℝ` continuous at `x`, `(f(x + s • p) - f(x)) / s → sSup {⟪ξ, p⟫ | ξ ∈ ∂f(x)}`
as `s → 0⁺`. -/
theorem tendsto_directional_quotient_eq_sSup {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {f : H → ℝ} (hf : ConvexOn ℝ univ f) {x : H}
    (hcont : ContinuousAt f x) (p : H) :
    Tendsto (fun s : ℝ ↦ (f (x + s • p) - f x) / s) (𝓝[>] 0)
      (𝓝 (sSup ((fun ξ : H ↦ ⟪ξ, p⟫) ''
        TauCeti.subdifferential (innerₗ H) (fun y ↦ (f y : EReal)) x))) := by
  have hmax := PaperLib.Optimization.isGreatest_inner_subdifferential_coe hf hcont p
  rw [hmax.csSup_eq]
  exact PaperLib.Optimization.tendsto_rightDirectionalDeriv_of_convexOn hf x p

/-- A map `G : H → H → H` is a *directional subgradient* of `f : H → ℝ` if for every `x, p : H`,
`G x p ∈ ∂f(x)` and `⟪G x p, p⟫` maximizes `⟪ξ, p⟫` over `ξ ∈ ∂f(x)`. -/
def IsDirectionalSubgradient {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (f : H → ℝ) (G : H → H → H) : Prop :=
  ∀ x p : H,
    G x p ∈ TauCeti.subdifferential (innerₗ H) (fun y ↦ (f y : EReal)) x ∧
      ∀ ξ ∈ TauCeti.subdifferential (innerₗ H) (fun y ↦ (f y : EReal)) x,
        ⟪ξ, p⟫ ≤ ⟪G x p, p⟫

/-- Defining formula for `Optimization.IsDirectionalSubgradient`. -/
theorem isDirectionalSubgradient_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (f : H → ℝ) (G : H → H → H) :
    IsDirectionalSubgradient f G =
      (∀ x p : H,
        G x p ∈ TauCeti.subdifferential (innerₗ H) (fun y ↦ (f y : EReal)) x ∧
          ∀ ξ ∈ TauCeti.subdifferential (innerₗ H) (fun y ↦ (f y : EReal)) x,
            ⟪ξ, p⟫ ≤ ⟪G x p, p⟫) := rfl

/-- Supporting-hyperplane inequality `f x + ⟪G x p, y - x⟫ ≤ f y` for any directional
subgradient `G` of `f`. -/
theorem IsDirectionalSubgradient.add_inner_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {f : H → ℝ} {G : H → H → H} (hG : IsDirectionalSubgradient f G)
    (x p y : H) :
    f x + ⟪G x p, y - x⟫ ≤ f y := by
  have hmem := (TauCeti.mem_subdifferential_coe_iff (innerₗ H) f).1 (hG x p).1 y
  rw [innerₗ_apply_apply, real_inner_comm] at hmem
  exact hmem

/-- Directional Taylor limit `(f(x + s • p) - f(x)) / s → ⟪G x p, p⟫` as `s → 0⁺` for any
directional subgradient `G` of a continuous convex function `f` on a complete real Hilbert space. -/
theorem IsDirectionalSubgradient.tendsto_quotient {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {f : H → ℝ} (hf : ConvexOn ℝ univ f)
    (hcont : Continuous f) {G : H → H → H} (hG : IsDirectionalSubgradient f G) (x p : H) :
    Tendsto (fun s : ℝ ↦ (f (x + s • p) - f x) / s) (𝓝[>] 0) (𝓝 ⟪G x p, p⟫) := by
  have hmax := PaperLib.Optimization.isGreatest_inner_subdifferential_coe hf
    (hcont.continuousAt (x := x)) p
  obtain ⟨⟨ξ₀, hξ₀, hξ₀_eq⟩, hle⟩ := hmax
  dsimp only at hξ₀_eq
  have h1 : ⟪G x p, p⟫ ≤ TauCeti.rightDirDeriv f x p := hle ⟨G x p, (hG x p).1, rfl⟩
  have h2 : TauCeti.rightDirDeriv f x p ≤ ⟪G x p, p⟫ := hξ₀_eq ▸ (hG x p).2 ξ₀ hξ₀
  rw [le_antisymm h1 h2]
  exact PaperLib.Optimization.tendsto_rightDirectionalDeriv_of_convexOn hf x p

/-- Existence of a directional subgradient for any globally convex continuous function on a
complete real Hilbert space. -/
theorem exists_isDirectionalSubgradient {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {f : H → ℝ} (hf : ConvexOn ℝ univ f)
    (hcont : Continuous f) :
    ∃ G : H → H → H, IsDirectionalSubgradient f G := by
  have hex : ∀ x p : H, ∃ ξ ∈ TauCeti.subdifferential (innerₗ H) (fun y ↦ (f y : EReal)) x,
      ∀ ζ ∈ TauCeti.subdifferential (innerₗ H) (fun y ↦ (f y : EReal)) x, ⟪ζ, p⟫ ≤ ⟪ξ, p⟫ := by
    intro x p
    obtain ⟨⟨ξ, hξ, hξ_eq⟩, hle⟩ :=
      PaperLib.Optimization.isGreatest_inner_subdifferential_coe hf hcont.continuousAt p
    dsimp only at hξ_eq
    exact ⟨ξ, hξ, fun ζ hζ ↦ hξ_eq.symm ▸ hle ⟨ζ, hζ, rfl⟩⟩
  exact ⟨fun x p ↦ Classical.choose (hex x p), fun x p ↦ Classical.choose_spec (hex x p)⟩

/-- Solution predicate on `[0, α)` (`α > 0`) for the nonsmooth directional-subgradient damped ODE
`X''(t) + (r / t) • X'(t) + G(X(t), X'(t)) = 0` with `X(0) = x₀`, `X'(0) = 0`. -/
structure IsNonsmoothDampedSol {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (r : ℝ) (G : H → H → H) (x₀ : H) (α : ℝ) (X X' : ℝ → H) : Prop where
  /-- Positive horizon `0 < α`. -/
  horizon_pos : 0 < α
  /-- Initial position `X(0) = x₀`. -/
  init_pos : X 0 = x₀
  /-- Initial velocity `X'(0) = 0`. -/
  init_vel : X' 0 = 0
  /-- Continuity of `X` on `[0, α)`. -/
  continuousOn_pos : ContinuousOn X (Ico 0 α)
  /-- Continuity of `X'` on `[0, α)`. -/
  continuousOn_vel : ContinuousOn X' (Ico 0 α)
  /-- Differentiability of `X` with velocity `X'(t)` on `(0, α)`. -/
  hasDerivAt_pos : ∀ t ∈ Ioo 0 α, HasDerivAt X (X' t) t
  /-- Differentiability of `X'` satisfying `X''(t) = -(r / t) • X'(t) - G(X(t), X'(t))`
  on `(0, α)`. -/
  hasDerivAt_vel : ∀ t ∈ Ioo 0 α, HasDerivAt X' (-(r / t) • X' t - G (X t) (X' t)) t

private lemma antitoneOn_Ioo_of_right_deriv_nonpos {α : ℝ} {E : ℝ → ℝ}
    (hcont : ContinuousOn E (Ioo 0 α))
    (hdrift : ∀ t ∈ Ioo 0 α, ∀ ε > 0, ∀ᶠ h in 𝓝[>] (0 : ℝ), E (t + h) - E t ≤ ε * h) :
    AntitoneOn E (Ioo 0 α) := by
  intro a ha b hb hab
  rcases hab.eq_or_lt with rfl | hlt
  · exact le_rfl
  · suffices ∀ ε > 0, E b - E a ≤ ε * (b - a) by
      by_contra hgt
      push Not at hgt
      have hpos : 0 < E b - E a := sub_pos.2 hgt
      have hba : 0 < b - a := sub_pos.2 hlt
      have hle := this ((E b - E a) / (2 * (b - a))) (by positivity)
      have hcalc : (E b - E a) / (2 * (b - a)) * (b - a) = (E b - E a) / 2 := by
        field_simp [hba.ne']
      linarith
    intro ε hε
    let S : Set ℝ := {s ∈ Icc a b | E s - E a ≤ ε * (s - a)}
    have haS : a ∈ S := ⟨left_mem_Icc.2 hlt.le, by simp⟩
    have hbdd : BddAbove S := ⟨b, fun s hs ↦ hs.1.2⟩
    let c := sSup S
    have hc_ge : a ≤ c := le_csSup hbdd haS
    have hc_le : c ≤ b := csSup_le ⟨a, haS⟩ fun s hs ↦ hs.1.2
    have hc_Ioo : c ∈ Ioo 0 α := ⟨ha.1.trans_le hc_ge, hc_le.trans_lt hb.2⟩
    have hc_S : c ∈ S := by
      refine ⟨⟨hc_ge, hc_le⟩, ?_⟩
      by_contra hnot
      push Not at hnot
      let η := E c - E a - ε * (c - a)
      have hη : 0 < η := sub_pos.2 hnot
      have hEc : ContinuousWithinAt E (Ioo 0 α) c := hcont c hc_Ioo
      have hcont_c : ContinuousAt E c := hEc.continuousAt (Ioo_mem_nhds hc_Ioo.1 hc_Ioo.2)
      have hfun_cont : ContinuousAt (fun s ↦ E s - E a - ε * (s - a)) c :=
        (hcont_c.sub continuousAt_const).sub (continuousAt_const.mul
          (continuousAt_id.sub continuousAt_const))
      have hev := (tendsto_order.1 hfun_cont.tendsto).1 (η / 2) (half_lt_self hη)
      rw [Metric.eventually_nhds_iff] at hev
      obtain ⟨δ, hδ, hball⟩ := hev
      obtain ⟨s, hsS, hcs⟩ := (lt_csSup_iff hbdd ⟨a, haS⟩).1 (sub_lt_self c hδ)
      have hdist : dist s c < δ := by
        rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.2 (le_csSup hbdd hsS))]
        linarith
      linarith [hball hdist, hsS.2]
    rcases hc_le.eq_or_lt with hcb_eq | hcb
    · rw [← hcb_eq]; exact hc_S.2
    · exfalso
      have hev := hdrift c hc_Ioo ε hε
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
      obtain ⟨δ, hδ, hstep⟩ := hev
      let h := min (b - c) (δ / 2)
      have hh_pos : 0 < h := lt_min (sub_pos.2 hcb) (half_pos hδ)
      have hh_dist : dist h 0 < δ := by
        rw [Real.dist_0_eq_abs, abs_of_pos hh_pos]
        exact (min_le_right _ _).trans_lt (half_lt_self hδ)
      have hstep_h := hstep hh_dist hh_pos
      have hch_S : c + h ∈ S := by
        refine ⟨⟨by linarith, by linarith [min_le_left (b - c) (δ / 2)]⟩, ?_⟩
        linarith [hc_S.2]
      linarith [le_csSup hbdd hch_S]

/-- Right-hand Lyapunov derivative identity along a nonsmooth directional-subgradient solution
(`r = 3`, `s ∈ (0, α)`): `(E(s + h) - E(s)) / h →
2 * s * (f(X(s)) - f(xStar) - ⟪X(s) - xStar, G(X(s), X'(s))⟫)` as `h → 0⁺`. -/
theorem tendsto_right_slope_dampedLyapunovEnergy_nonsmooth {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {f : H → ℝ} (hf_conv : ConvexOn ℝ univ f)
    (hf_lip : LocallyLipschitz f) {G : H → H → H} (hG : IsDirectionalSubgradient f G)
    {x₀ xStar : H} {α : ℝ} {X X' : ℝ → H}
    (hsol : IsNonsmoothDampedSol 3 G x₀ α X X') {s : ℝ} (hs : s ∈ Ioo 0 α) :
    Tendsto (fun h : ℝ ↦
        (dampedLyapunovEnergy 3 f xStar X X' (s + h) -
          dampedLyapunovEnergy 3 f xStar X X' s) / h) (𝓝[>] 0)
      (𝓝 (2 * s * (f (X s) - f xStar - ⟪X s - xStar, G (X s) (X' s)⟫))) := by
  have hf_cont : Continuous f := hf_lip.continuous
  let A : ℝ → ℝ := fun u ↦ (3 - 1 : ℝ) * ‖dampedAnchor 3 xStar X X' u‖ ^ 2
  have hA_deriv : HasDerivAt A
      (-(2 * s * ⟪X s - xStar, G (X s) (X' s)⟫) -
        s ^ 2 * ⟪G (X s) (X' s), X' s⟫) s := by
    have hd_anch := hasDerivAt_dampedAnchor (r := 3) (by norm_num) hs.1.ne'
      (g := fun _ ↦ G (X s) (X' s)) (xStar := xStar)
      (hsol.hasDerivAt_pos s hs) (hsol.hasDerivAt_vel s hs)
    refine (hd_anch.norm_sq.const_mul (3 - 1)).congr_deriv ?_
    rw [dampedAnchor_def]
    rw [neg_smul, inner_neg_right, real_inner_smul_right,
      show X s + (s / (3 - 1)) • X' s - xStar = (X s - xStar) + (s / 2) • X' s by norm_num; abel,
      inner_add_left, real_inner_smul_left, real_inner_comm (X' s)]
    ring
  have hA_tend : Tendsto (fun h : ℝ ↦ (A (s + h) - A s) / h) (𝓝[>] 0)
      (𝓝 (-(2 * s * ⟪X s - xStar, G (X s) (X' s)⟫) -
        s ^ 2 * ⟪G (X s) (X' s), X' s⟫)) := by
    simpa only [div_eq_inv_mul, smul_eq_mul] using
      (hasDerivAt_iff_tendsto_slope_zero.1 hA_deriv).mono_left
        (nhdsWithin_mono 0 (fun _ hz ↦ ne_of_gt hz : Ioi (0 : ℝ) ⊆ {0}ᶜ))
  have hT1 : Tendsto (fun h : ℝ ↦ (2 * s + h) * (f (X (s + h)) - f xStar)) (𝓝[>] 0)
      (𝓝 (2 * s * (f (X s) - f xStar))) := by
    have h1 : Tendsto (fun h : ℝ ↦ 2 * s + h) (𝓝[>] 0) (𝓝 (2 * s + 0)) :=
      (tendsto_const_nhds.add tendsto_id).mono_left nhdsWithin_le_nhds
    have hX_at : ContinuousAt X s := (hsol.hasDerivAt_pos s hs).continuousAt
    have hshift : ContinuousAt (fun h : ℝ ↦ f (X (s + h)) - f xStar) 0 := by
      have h0 : ContinuousAt (fun h : ℝ ↦ s + h) 0 :=
        (continuous_const.add continuous_id).continuousAt
      have hX0 : ContinuousAt X (s + (0 : ℝ)) := by simpa only [add_zero] using hX_at
      exact (hf_cont.continuousAt.comp (hX0.comp h0)).sub continuousAt_const
    have h2 : Tendsto (fun h : ℝ ↦ f (X (s + h)) - f xStar) (𝓝[>] 0) (𝓝 (f (X s) - f xStar)) := by
      simpa only [add_zero] using hshift.tendsto.mono_left nhdsWithin_le_nhds
    simpa only [add_zero] using h1.mul h2
  have hT2 : Tendsto (fun h : ℝ ↦ s ^ 2 * ((f (X (s + h)) - f (X s + h • X' s)) / h))
      (𝓝[>] 0) (𝓝 0) := by
    obtain ⟨K, U, hU, hlipU⟩ := hf_lip (X s)
    have hX_cont : ContinuousAt X s := (hsol.hasDerivAt_pos s hs).continuousAt
    have hX_shift : ContinuousAt (fun h : ℝ ↦ X (s + h)) 0 := by
      have hX0 : ContinuousAt X (s + (0 : ℝ)) := by simpa only [add_zero] using hX_cont
      exact hX0.comp (continuous_const.add continuous_id).continuousAt
    have hev1 : ∀ᶠ h : ℝ in 𝓝[>] 0, X (s + h) ∈ U :=
      (hX_shift.tendsto.mono_left nhdsWithin_le_nhds) (by simpa only [add_zero] using hU)
    have hlin_shift : Continuous (fun h : ℝ ↦ X s + h • X' s) :=
      continuous_const.add (continuous_id.smul continuous_const)
    have hev2 : ∀ᶠ h : ℝ in 𝓝[>] 0, X s + h • X' s ∈ U :=
      (hlin_shift.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
        (by simpa only [zero_smul, add_zero] using hU)
    have hslope : Tendsto (fun h : ℝ ↦ ‖h⁻¹ • (X (s + h) - X s) - X' s‖) (𝓝[>] 0) (𝓝 0) := by
      simpa only [sub_self, norm_zero] using
        (((hasDerivAt_iff_tendsto_slope_zero.1 (hsol.hasDerivAt_pos s hs)).mono_left
          (nhdsWithin_mono 0 (fun _ hz ↦ ne_of_gt hz : Ioi (0 : ℝ) ⊆ {0}ᶜ))).sub_const (X' s)).norm
    refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
    have hbound : ∀ᶠ h : ℝ in 𝓝[>] 0,
        ‖h⁻¹ • (X (s + h) - X s) - X' s‖ < ε / (s ^ 2 * (K : ℝ) + 1) :=
      (tendsto_order.1 hslope).2 _ (by positivity)
    filter_upwards [self_mem_nhdsWithin, hev1, hev2, hbound] with h hh h1U h2U hb
    change 0 < h at hh
    rw [Real.dist_0_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg s), abs_div, abs_of_pos hh]
    have hlip_ineq : |f (X (s + h)) - f (X s + h • X' s)| ≤
        (K : ℝ) * ‖X (s + h) - (X s + h • X' s)‖ := by
      simpa [Real.dist_eq, dist_eq_norm] using hlipU.dist_le_mul _ h1U _ h2U
    have hvec : ‖X (s + h) - (X s + h • X' s)‖ / h = ‖h⁻¹ • (X (s + h) - X s) - X' s‖ := by
      have hsm : h • (h⁻¹ • (X (s + h) - X s) - X' s) = X (s + h) - (X s + h • X' s) := by
        rw [smul_sub, smul_smul, mul_inv_cancel₀ hh.ne', one_smul]; abel
      rw [← hsm, norm_smul, Real.norm_of_nonneg hh.le, mul_div_cancel_left₀ _ hh.ne']
    calc s ^ 2 * (|f (X (s + h)) - f (X s + h • X' s)| / h)
        ≤ s ^ 2 * ((K : ℝ) * ‖X (s + h) - (X s + h • X' s)‖ / h) := by gcongr
      _ = (s ^ 2 * (K : ℝ)) * (‖X (s + h) - (X s + h • X' s)‖ / h) := by ring
      _ = (s ^ 2 * (K : ℝ)) * ‖h⁻¹ • (X (s + h) - X s) - X' s‖ := by rw [hvec]
      _ ≤ (s ^ 2 * (K : ℝ) + 1) * ‖h⁻¹ • (X (s + h) - X s) - X' s‖ :=
          mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ < (s ^ 2 * (K : ℝ) + 1) * (ε / (s ^ 2 * (K : ℝ) + 1)) :=
          mul_lt_mul_of_pos_left hb (by positivity)
      _ = ε := mul_div_cancel₀ ε (by positivity)
  have hT3 : Tendsto (fun h : ℝ ↦ s ^ 2 * ((f (X s + h • X' s) - f (X s)) / h)) (𝓝[>] 0)
      (𝓝 (s ^ 2 * ⟪G (X s) (X' s), X' s⟫)) :=
    tendsto_const_nhds.mul (hG.tendsto_quotient hf_conv hf_cont (X s) (X' s))
  have hsum := ((hT1.add hT2).add hT3).add hA_tend
  refine (hsum.congr' ?_).trans_eq ?_
  · filter_upwards [self_mem_nhdsWithin] with h hh
    change 0 < h at hh
    rw [dampedLyapunovEnergy_def, dampedLyapunovEnergy_def]
    change (2 * s + h) * (f (X (s + h)) - f xStar) +
        s ^ 2 * ((f (X (s + h)) - f (X s + h • X' s)) / h) +
        s ^ 2 * ((f (X s + h • X' s) - f (X s)) / h) + (A (s + h) - A s) / h =
      ((2 * (s + h) ^ 2 / (3 - 1) * (f (X (s + h)) - f xStar) + A (s + h)) -
        (2 * s ^ 2 / (3 - 1) * (f (X s) - f xStar) + A s)) / h
    field_simp [hh.ne']
    ring
  · congr 1; ring

/-- Nonsmooth `O(1 / t^2)` convergence bound along any directional-subgradient damped trajectory
(`r = 3`) for a locally Lipschitz globally convex objective `f` on a complete real Hilbert space:
`f(X(t)) - f(xStar) ≤ 2 * ‖x₀ - xStar‖^2 / t^2` for all `0 < t < α`. -/
theorem sub_min_le_of_isNonsmoothDampedSol {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {f : H → ℝ} (hf_conv : ConvexOn ℝ univ f)
    (hf_lip : LocallyLipschitz f) {G : H → H → H} (hG : IsDirectionalSubgradient f G)
    {x₀ xStar : H} {α : ℝ} {X X' : ℝ → H}
    (hsol : IsNonsmoothDampedSol 3 G x₀ α X X') {t : ℝ} (ht : t ∈ Ioo 0 α) :
    f (X t) - f xStar ≤ 2 * ‖x₀ - xStar‖ ^ 2 / t ^ 2 := by
  have hf_cont : Continuous f := hf_lip.continuous
  let E := dampedLyapunovEnergy 3 f xStar X X'
  have hE_cont_Ico : ContinuousOn E (Ico 0 α) := by
    have hanch : ContinuousOn (dampedAnchor 3 xStar X X') (Ico 0 α) :=
      (hsol.continuousOn_pos.add ((continuousOn_id.div_const (3 - 1)).smul hsol.continuousOn_vel)
        ).sub continuousOn_const
    exact (((continuousOn_const.mul (continuousOn_id.pow 2)).div_const (3 - 1)).mul
      ((hf_cont.comp_continuousOn hsol.continuousOn_pos).sub continuousOn_const)).add
      (continuousOn_const.mul (hanch.norm.pow 2))
  have hant : AntitoneOn E (Ioo 0 α) := by
    refine antitoneOn_Ioo_of_right_deriv_nonpos (hE_cont_Ico.mono Ioo_subset_Ico_self)
      fun s hs ε hε ↦ ?_
    have hsupp := hG.add_inner_le (X s) (X' s) xStar
    have hcomm : ⟪G (X s) (X' s), xStar - X s⟫ = -⟪X s - xStar, G (X s) (X' s)⟫ := by
      rw [real_inner_comm, show xStar - X s = -(X s - xStar) by abel, inner_neg_left]
    have hnonpos : 2 * s * (f (X s) - f xStar - ⟪X s - xStar, G (X s) (X' s)⟫) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg zero_le_two hs.1.le) (by linarith)
    have hr := tendsto_right_slope_dampedLyapunovEnergy_nonsmooth (xStar := xStar)
      hf_conv hf_lip hG hsol hs
    filter_upwards [(tendsto_order.1 hr).2 ε (hnonpos.trans_lt hε), self_mem_nhdsWithin]
      with h hh hh_pos
    change 0 < h at hh_pos
    exact (div_le_iff₀ hh_pos).1 hh.le
  have hEt_le_E0 : E t ≤ E 0 := by
    let u : ℕ → ℝ := fun n ↦ t / ((n : ℝ) + 2)
    have hu_mem : ∀ n : ℕ, u n ∈ Ioo 0 α := fun n ↦ by
      have hpos : 0 < u n := div_pos ht.1 (by positivity)
      have hlt_t : u n < t := div_lt_self ht.1 (by linarith [Nat.cast_nonneg (α := ℝ) n])
      exact ⟨hpos, hlt_t.trans ht.2⟩
    have hu_le_t : ∀ n : ℕ, u n ≤ t := fun n ↦
      div_le_self ht.1.le (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have hu_tend0 : Tendsto u atTop (𝓝[Ico 0 α] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n ↦
        Ioo_subset_Ico_self (hu_mem n)⟩
      have hd : Tendsto (fun n : ℕ ↦ (n : ℝ) + 2) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      simpa using tendsto_const_nhds.div_atTop hd
    have hEu_tend : Tendsto (fun n : ℕ ↦ E (u n)) atTop (𝓝 (E 0)) :=
      (hE_cont_Ico 0 ⟨le_rfl, hsol.horizon_pos⟩).tendsto.comp hu_tend0
    exact ge_of_tendsto hEu_tend (Eventually.of_forall fun n ↦ hant (hu_mem n) ht (hu_le_t n))
  dsimp [E] at hEt_le_E0
  rw [dampedLyapunovEnergy_def, dampedLyapunovEnergy_zero, hsol.init_pos] at hEt_le_E0
  have hanch_nn : 0 ≤ (3 - 1 : ℝ) * ‖dampedAnchor 3 xStar X X' t‖ ^ 2 := by positivity
  rw [le_div_iff₀ (pow_pos ht.1 2)]
  linarith

/-- Finite-dimensional nonsmooth `O(1 / t^2)` convergence bound (where every globally convex
objective `f : H → ℝ` is automatically locally Lipschitz):
`f(X(t)) - f(xStar) ≤ 2 * ‖x₀ - xStar‖^2 / t^2` for all `0 < t < α`. -/
theorem sub_min_le_of_isNonsmoothDampedSol_finiteDimensional {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] {f : H → ℝ} (hf_conv : ConvexOn ℝ univ f)
    {G : H → H → H} (hG : IsDirectionalSubgradient f G) {x₀ xStar : H} {α : ℝ} {X X' : ℝ → H}
    (hsol : IsNonsmoothDampedSol 3 G x₀ α X X') {t : ℝ} (ht : t ∈ Ioo 0 α) :
    f (X t) - f xStar ≤ 2 * ‖x₀ - xStar‖ ^ 2 / t ^ 2 :=
  sub_min_le_of_isNonsmoothDampedSol hf_conv hf_conv.locallyLipschitz hG hsol ht

/-- Scalar soft-thresholding shrinkage operator
`softThreshold lam g = g - lam * max (-1) (min 1 (g / lam))` (`= g` if `lam ≤ 0`). -/
def softThreshold (lam g : ℝ) : ℝ :=
  if 0 < lam then g - lam * max (-1) (min 1 (g / lam)) else g

/-- Defining formula for `Optimization.softThreshold`. -/
theorem softThreshold_def (lam g : ℝ) :
    softThreshold lam g =
      if 0 < lam then g - lam * max (-1) (min 1 (g / lam)) else g := rfl

/-- Equivalent signed-shrinkage representation `sgn(g) * max 0 (|g| - lam)` for `lam ≥ 0`. -/
theorem softThreshold_eq_sign_mul_posPart {lam g : ℝ} (hlam : 0 ≤ lam) :
    softThreshold lam g = (if 0 ≤ g then 1 else -1) * max 0 (|g| - lam) := by
  rw [softThreshold_def]
  rcases hlam.eq_or_lt with rfl | hpos
  · simp only [lt_irrefl, ↓reduceIte, sub_zero, max_eq_right (abs_nonneg g)]
    split_ifs with hg
    · rw [abs_of_nonneg hg, one_mul]
    · rw [abs_of_neg (lt_of_not_ge hg)]; ring
  · simp only [hpos, ↓reduceIte]
    rcases le_or_gt 0 g with hg | hg
    · simp only [hg, ↓reduceIte, one_mul, abs_of_nonneg hg]
      rcases le_or_gt g lam with hle | hgt
      · have hq1 : g / lam ≤ 1 := (div_le_one hpos).2 hle
        have hq0 : -1 ≤ g / lam := by linarith [div_nonneg hg hpos.le]
        rw [min_eq_right hq1, max_eq_right hq0, max_eq_left (by linarith)]
        field_simp [hpos.ne']; ring
      · have hq1 : 1 ≤ g / lam := (one_le_div hpos).2 hgt.le
        rw [min_eq_left hq1, max_eq_right (by norm_num : (-1 : ℝ) ≤ 1), max_eq_right (by linarith)]
        ring
    · simp only [not_le_of_gt hg, ↓reduceIte, abs_of_neg hg]
      rcases le_or_gt (-g) lam with hle | hgt
      · have hq0 : -1 ≤ g / lam := (le_div_iff₀ hpos).2 (by linarith)
        have hq1 : g / lam ≤ 1 := (div_le_one hpos).2 (by linarith)
        rw [min_eq_right hq1, max_eq_right hq0, max_eq_left (by linarith)]
        field_simp [hpos.ne']; ring
      · have hq0 : g / lam ≤ -1 := (div_le_iff₀ hpos).2 (by linarith)
        rw [min_eq_right (hq0.trans (by norm_num)), max_eq_left hq0, max_eq_right (by linarith)]
        ring

/-- Finite-dimensional Lasso objective
`lassoObj A y lam x = 1 / 2 * ‖y - A x‖^2 + lam * ∑ i, |x_i|`. -/
def lassoObj {m n : ℕ} (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (y : EuclideanSpace ℝ (Fin m)) (lam : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  1 / 2 * ‖y - A x‖ ^ 2 + lam * ∑ i : Fin n, |x.ofLp i|

/-- Defining formula for `Optimization.lassoObj`. -/
theorem lassoObj_def {m n : ℕ} (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (y : EuclideanSpace ℝ (Fin m)) (lam : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    lassoObj A y lam x = 1 / 2 * ‖y - A x‖ ^ 2 + lam * ∑ i : Fin n, |x.ofLp i| := rfl

/-- Coordinate `i` of `Aᵀ(A x - y)`, i.e. `⟪A x - y, A e_i⟫`. -/
def lassoSmoothGradCoord {m n : ℕ} (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (y : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) : ℝ :=
  ⟪A x - y, A (EuclideanSpace.single i 1)⟫

/-- Defining formula for `Optimization.lassoSmoothGradCoord`. -/
theorem lassoSmoothGradCoord_def {m n : ℕ}
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (y : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    lassoSmoothGradCoord A y x i = ⟪A x - y, A (EuclideanSpace.single i 1)⟫ := rfl

/-- Sparsity-promoting directional subgradient of `lassoObj A y lam`:
on active coordinates (`x_i ≠ 0`) uses `sgn(x_i)`; on `x_i = 0, p_i ≠ 0` uses `sgn(p_i)`; and on
`x_i = 0, p_i = 0` selects the minimum-norm soft-thresholded value
`softThreshold lam (lassoSmoothGradCoord A y x i)`. -/
def lassoSparseSubgrad {m n : ℕ} (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (y : EuclideanSpace ℝ (Fin m)) (lam : ℝ) (x p : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i : Fin n ↦
    if 0 < x.ofLp i then lassoSmoothGradCoord A y x i + lam
    else if x.ofLp i < 0 then lassoSmoothGradCoord A y x i - lam
    else if 0 < p.ofLp i then lassoSmoothGradCoord A y x i + lam
    else if p.ofLp i < 0 then lassoSmoothGradCoord A y x i - lam
    else softThreshold lam (lassoSmoothGradCoord A y x i)

/-- Defining formula for `Optimization.lassoSparseSubgrad`. -/
theorem lassoSparseSubgrad_def {m n : ℕ}
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (y : EuclideanSpace ℝ (Fin m)) (lam : ℝ) (x p : EuclideanSpace ℝ (Fin n)) :
    lassoSparseSubgrad A y lam x p =
      WithLp.toLp 2 fun i : Fin n ↦
        if 0 < x.ofLp i then lassoSmoothGradCoord A y x i + lam
        else if x.ofLp i < 0 then lassoSmoothGradCoord A y x i - lam
        else if 0 < p.ofLp i then lassoSmoothGradCoord A y x i + lam
        else if p.ofLp i < 0 then lassoSmoothGradCoord A y x i - lam
        else softThreshold lam (lassoSmoothGradCoord A y x i) := rfl

/-- At `x_i = 0` and `p_i = 0`, `(lassoSparseSubgrad A y lam x p)_i` equals the soft-thresholded
residual gradient `softThreshold lam (lassoSmoothGradCoord A y x i)`. -/
@[simp]
theorem lassoSparseSubgrad_of_zero_zero {m n : ℕ}
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (y : EuclideanSpace ℝ (Fin m)) (lam : ℝ) {x p : EuclideanSpace ℝ (Fin n)} {i : Fin n}
    (hx : x.ofLp i = 0) (hp : p.ofLp i = 0) :
    (lassoSparseSubgrad A y lam x p).ofLp i =
      softThreshold lam (lassoSmoothGradCoord A y x i) := by
  simp [lassoSparseSubgrad, hx, hp]

private lemma lasso_smooth_sub_ge_sum {m n : ℕ}
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (y : EuclideanSpace ℝ (Fin m)) (x z : EuclideanSpace ℝ (Fin n)) :
    (∑ i : Fin n, lassoSmoothGradCoord A y x i * (z.ofLp i - x.ofLp i)) ≤
      1 / 2 * ‖y - A z‖ ^ 2 - 1 / 2 * ‖y - A x‖ ^ 2 := by
  have hdecomp : z - x = ∑ i : Fin n, (z.ofLp i - x.ofLp i) • EuclideanSpace.single i 1 := by
    ext i
    simp [Pi.single_apply]
  have hlin : ∑ i : Fin n, lassoSmoothGradCoord A y x i * (z.ofLp i - x.ofLp i) =
      ⟪A x - y, A (z - x)⟫ := by
    rw [hdecomp, map_sum, inner_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, real_inner_smul_right, mul_comm, lassoSmoothGradCoord_def]
  rw [hlin]
  have hid : y - A z = (y - A x) - A (z - x) := by rw [map_sub]; abel
  rw [hid, norm_sub_sq_real]
  have hnn : 0 ≤ ‖A (z - x)‖ ^ 2 := sq_nonneg _
  have hcomm : ⟪y - A x, A (z - x)⟫ = -⟪A x - y, A (z - x)⟫ := by
    rw [show y - A x = -(A x - y) by abel, inner_neg_left]
  linarith

private lemma tendsto_abs_add_mul_sub_div (u v : ℝ) :
    Tendsto (fun s : ℝ ↦ (|u + s * v| - |u|) / s) (𝓝[>] 0)
      (𝓝 (if 0 < u then v else if u < 0 then -v else |v|)) := by
  split_ifs with hu1 hu2
  · refine tendsto_const_nhds.congr' ?_
    have hev : ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < u + s * v := by
      have hc : ContinuousAt (fun s : ℝ ↦ u + s * v) 0 :=
        (continuous_const.add (continuous_id.mul continuous_const)).continuousAt
      exact (hc.tendsto.mono_left nhdsWithin_le_nhds) (Ioi_mem_nhds (by simpa using hu1))
    filter_upwards [self_mem_nhdsWithin, hev] with s hs hpos
    change 0 < s at hs
    rw [abs_of_pos hpos, abs_of_pos hu1]
    field_simp [hs.ne']; ring
  · refine tendsto_const_nhds.congr' ?_
    have hev : ∀ᶠ s : ℝ in 𝓝[>] 0, u + s * v < 0 := by
      have hc : ContinuousAt (fun s : ℝ ↦ u + s * v) 0 :=
        (continuous_const.add (continuous_id.mul continuous_const)).continuousAt
      exact (hc.tendsto.mono_left nhdsWithin_le_nhds) (Iio_mem_nhds (by simpa using hu2))
    filter_upwards [self_mem_nhdsWithin, hev] with s hs hneg
    change 0 < s at hs
    rw [abs_of_neg hneg, abs_of_neg hu2]
    field_simp [hs.ne']; ring
  · have hu0 : u = 0 := le_antisymm (le_of_not_gt hu1) (le_of_not_gt hu2)
    subst hu0
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    change 0 < s at hs
    rw [zero_add, abs_zero, sub_zero, abs_mul, abs_of_pos hs, mul_div_cancel_left₀ _ hs.ne']

private lemma lassoSparseSubgrad_mem_subdifferential {m n : ℕ}
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (y : EuclideanSpace ℝ (Fin m)) {lam : ℝ} (hlam : 0 ≤ lam)
    (x p z : EuclideanSpace ℝ (Fin n)) :
    lassoObj A y lam x + ⟪lassoSparseSubgrad A y lam x p, z - x⟫ ≤ lassoObj A y lam z := by
  rw [PiLp.inner_apply]
  have hcoord : ∀ i : Fin n,
      (lassoSparseSubgrad A y lam x p).ofLp i * (z.ofLp i - x.ofLp i) ≤
        lassoSmoothGradCoord A y x i * (z.ofLp i - x.ofLp i) +
          lam * (|z.ofLp i| - |x.ofLp i|) := by
    intro i
    dsimp [lassoSparseSubgrad]
    split_ifs with h1 h2 h3 h4
    · rw [abs_of_pos h1]
      have := le_abs_self (z.ofLp i)
      nlinarith
    · rw [abs_of_neg h2]
      have := neg_abs_le (z.ofLp i)
      nlinarith
    · have hx0 : x.ofLp i = 0 := le_antisymm (le_of_not_gt h1) (le_of_not_gt h2)
      rw [hx0, abs_zero, sub_zero, sub_zero]
      have := le_abs_self (z.ofLp i)
      nlinarith
    · have hx0 : x.ofLp i = 0 := le_antisymm (le_of_not_gt h1) (le_of_not_gt h2)
      rw [hx0, abs_zero, sub_zero, sub_zero]
      have := neg_abs_le (z.ofLp i)
      nlinarith
    · have hx0 : x.ofLp i = 0 := le_antisymm (le_of_not_gt h1) (le_of_not_gt h2)
      rw [hx0, abs_zero, sub_zero, sub_zero, softThreshold_def]
      split_ifs with hpos
      · set c := max (-1) (min 1 (lassoSmoothGradCoord A y x i / lam))
        have hc1 : -1 ≤ c := le_max_left _ _
        have hc2 : c ≤ 1 := max_le (by norm_num) (min_le_left _ _)
        have hcz : -(c * z.ofLp i) ≤ |z.ofLp i| := by
          rcases le_or_gt 0 (z.ofLp i) with hz | hz
          · rw [abs_of_nonneg hz]; nlinarith
          · rw [abs_of_neg hz]; nlinarith
        nlinarith
      · have hlam0 : lam = 0 := le_antisymm (le_of_not_gt hpos) hlam
        rw [hlam0, zero_mul, add_zero]
  have hsum_le := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ hcoord i
  have hrew : (∑ i : Fin n, ⟪(lassoSparseSubgrad A y lam x p).ofLp i, (z - x).ofLp i⟫) =
      ∑ i : Fin n, (lassoSparseSubgrad A y lam x p).ofLp i * (z.ofLp i - x.ofLp i) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [mul_comm]
  rw [hrew]
  have hsplit_sum : (∑ i : Fin n, (lassoSmoothGradCoord A y x i * (z.ofLp i - x.ofLp i) +
      lam * (|z.ofLp i| - |x.ofLp i|))) =
      (∑ i : Fin n, lassoSmoothGradCoord A y x i * (z.ofLp i - x.ofLp i)) +
        lam * ((∑ i : Fin n, |z.ofLp i|) - ∑ i : Fin n, |x.ofLp i|) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib]
  have hsm := lasso_smooth_sub_ge_sum A y x z
  rw [lassoObj_def, lassoObj_def]
  linarith

private lemma measurable_lassoSparseSubgrad {m n : ℕ}
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (y : EuclideanSpace ℝ (Fin m)) (lam : ℝ) :
    Measurable (fun q : (Fin n → ℝ) × (Fin n → ℝ) ↦
      (lassoSparseSubgrad A y lam (WithLp.toLp 2 q.1) (WithLp.toLp 2 q.2)).ofLp) := by
  refine measurable_pi_iff.2 fun i ↦ ?_
  have hx_i : Measurable (fun q : (Fin n → ℝ) × (Fin n → ℝ) ↦ q.1 i) :=
    (measurable_pi_apply i).comp measurable_fst
  have hp_i : Measurable (fun q : (Fin n → ℝ) × (Fin n → ℝ) ↦ q.2 i) :=
    (measurable_pi_apply i).comp measurable_snd
  have htoLp_cont : Continuous (WithLp.toLp 2 : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n)) :=
    (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm.toContinuousLinearEquiv.continuous
  have hg_cont : Continuous (fun q : (Fin n → ℝ) × (Fin n → ℝ) ↦
      lassoSmoothGradCoord A y (WithLp.toLp 2 q.1) i) := by
    unfold lassoSmoothGradCoord
    exact ((A.continuous.comp (htoLp_cont.comp continuous_fst)).sub continuous_const).inner
      continuous_const
  have hg_i : Measurable (fun q : (Fin n → ℝ) × (Fin n → ℝ) ↦
      lassoSmoothGradCoord A y (WithLp.toLp 2 q.1) i) := hg_cont.measurable
  have hst_cont : Continuous (fun q : (Fin n → ℝ) × (Fin n → ℝ) ↦
      softThreshold lam (lassoSmoothGradCoord A y (WithLp.toLp 2 q.1) i)) := by
    unfold softThreshold
    by_cases hpos : 0 < lam
    · simp only [hpos, ↓reduceIte]
      exact hg_cont.sub (continuous_const.mul
        (continuous_const.max (continuous_const.min (hg_cont.div_const lam))))
    · simp only [hpos, ↓reduceIte]; exact hg_cont
  dsimp [lassoSparseSubgrad]
  exact Measurable.ite (measurableSet_lt measurable_const hx_i) (hg_i.add_const lam)
    (Measurable.ite (measurableSet_lt hx_i measurable_const) (hg_i.sub_const lam)
      (Measurable.ite (measurableSet_lt measurable_const hp_i) (hg_i.add_const lam)
        (Measurable.ite (measurableSet_lt hp_i measurable_const) (hg_i.sub_const lam)
          hst_cont.measurable)))

/-- For `lam ≥ 0`, `lassoObj A y lam` is globally convex, `lassoSparseSubgrad A y lam` is a
directional subgradient of `lassoObj A y lam`, and its coordinate representation on
`(Fin n → ℝ) × (Fin n → ℝ)` is Borel measurable. -/
theorem isDirectionalSubgradient_lassoSparseSubgrad {m n : ℕ}
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (y : EuclideanSpace ℝ (Fin m)) {lam : ℝ} (hlam : 0 ≤ lam) :
    ConvexOn ℝ univ (lassoObj A y lam) ∧
      IsDirectionalSubgradient (lassoObj A y lam) (lassoSparseSubgrad A y lam) ∧
      Measurable (fun q : (Fin n → ℝ) × (Fin n → ℝ) ↦
        (lassoSparseSubgrad A y lam (WithLp.toLp 2 q.1) (WithLp.toLp 2 q.2)).ofLp) := by
  have hconv : ConvexOn ℝ univ (lassoObj A y lam) :=
    TauCeti.convexOn_univ_of_forall_add_inner_le
      (g := fun x ↦ lassoSparseSubgrad A y lam x 0) fun x z ↦
        lassoSparseSubgrad_mem_subdifferential A y hlam x 0 z
  have hdir : IsDirectionalSubgradient (lassoObj A y lam) (lassoSparseSubgrad A y lam) := by
    intro x p
    refine ⟨(TauCeti.mem_subdifferential_coe_iff (innerₗ _) (lassoObj A y lam)).2 fun z ↦ by
      rw [innerₗ_apply_apply, real_inner_comm]
      exact lassoSparseSubgrad_mem_subdifferential A y hlam x p z, fun ξ hξ ↦ ?_⟩
    have hξ_le : ∀ s > 0, ⟪ξ, p⟫ ≤ (lassoObj A y lam (x + s • p) - lassoObj A y lam x) / s := by
      intro s hs
      have hm :=
        (TauCeti.mem_subdifferential_coe_iff (innerₗ _) (lassoObj A y lam)).1 hξ (x + s • p)
      simp only [innerₗ_apply_apply, add_sub_cancel_left, real_inner_smul_left] at hm
      rw [real_inner_comm ξ p] at hm
      rw [le_div_iff₀ hs]
      linarith
    have hsm_tend : Tendsto (fun s : ℝ ↦
        (1 / 2 * ‖y - A (x + s • p)‖ ^ 2 - 1 / 2 * ‖y - A x‖ ^ 2) / s) (𝓝[>] 0)
        (𝓝 (∑ i : Fin n, lassoSmoothGradCoord A y x i * p.ofLp i)) := by
      have hdecomp : p = ∑ i : Fin n, p.ofLp i • EuclideanSpace.single i 1 := by
        ext i; simp [Pi.single_apply]
      have hlin : ∑ i : Fin n, lassoSmoothGradCoord A y x i * p.ofLp i = ⟪A x - y, A p⟫ := by
        conv_rhs => rw [hdecomp, map_sum, inner_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_smul, real_inner_smul_right, mul_comm, lassoSmoothGradCoord_def]
      rw [hlin]
      have hpoly : Tendsto (fun s : ℝ ↦ ⟪A x - y, A p⟫ + s / 2 * ‖A p‖ ^ 2) (𝓝[>] 0)
          (𝓝 (⟪A x - y, A p⟫ + 0 / 2 * ‖A p‖ ^ 2)) :=
        (tendsto_const_nhds.add ((tendsto_id.div_const 2).mul tendsto_const_nhds)).mono_left
          nhdsWithin_le_nhds
      rw [zero_div, zero_mul, add_zero] at hpoly
      refine hpoly.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s hs
      change 0 < s at hs
      have hid : y - A (x + s • p) = (y - A x) - s • A p := by rw [map_add, map_smul]; abel
      rw [hid, norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hs.le, real_inner_smul_right,
        show ⟪y - A x, A p⟫ = -⟪A x - y, A p⟫ by
          rw [show y - A x = -(A x - y) by abel, inner_neg_left]]
      field_simp [hs.ne']; ring
    have hl1_tend : Tendsto (fun s : ℝ ↦
        (lam * ∑ i : Fin n, |x.ofLp i + s * p.ofLp i| - lam * ∑ i : Fin n, |x.ofLp i|) / s)
        (𝓝[>] 0)
        (𝓝 (lam * ∑ i : Fin n,
          if 0 < x.ofLp i then p.ofLp i else if x.ofLp i < 0 then -p.ofLp i else |p.ofLp i|)) := by
      have hsum_t : Tendsto (fun s : ℝ ↦
          ∑ i : Fin n, (|x.ofLp i + s * p.ofLp i| - |x.ofLp i|) / s) (𝓝[>] 0)
          (𝓝 (∑ i : Fin n,
            if 0 < x.ofLp i then p.ofLp i
            else if x.ofLp i < 0 then -p.ofLp i else |p.ofLp i|)) := by
        refine Finset.univ.induction_on (by simp) fun i S hi ih ↦ ?_
        simp only [Finset.sum_insert hi]
        exact (tendsto_abs_add_mul_sub_div (x.ofLp i) (p.ofLp i)).add ih
      refine (tendsto_const_nhds.mul hsum_t).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s hs
      change 0 < s at hs
      rw [← Finset.sum_div, ← mul_div_assoc, Finset.sum_sub_distrib, mul_sub]
    have htot := hsm_tend.add hl1_tend
    have hgoal_eq : (∑ i : Fin n, lassoSmoothGradCoord A y x i * p.ofLp i) +
        lam * (∑ i : Fin n,
          if 0 < x.ofLp i then p.ofLp i else if x.ofLp i < 0 then -p.ofLp i else |p.ofLp i|) =
        ⟪lassoSparseSubgrad A y lam x p, p⟫ := by
      rw [PiLp.inner_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change lassoSmoothGradCoord A y x i * p.ofLp i + lam *
          (if 0 < x.ofLp i then p.ofLp i else if x.ofLp i < 0 then -p.ofLp i else |p.ofLp i|) =
        p.ofLp i * (lassoSparseSubgrad A y lam x p).ofLp i
      dsimp [lassoSparseSubgrad]
      split_ifs with h1 h2 h3 h4
      · ring
      · ring
      · rw [abs_of_pos h3]; ring
      · rw [abs_of_neg h4]; ring
      · have hp0 : p.ofLp i = 0 := le_antisymm (le_of_not_gt h3) (le_of_not_gt h4)
        simp [hp0]
    rw [hgoal_eq] at htot
    have htot' : Tendsto (fun s : ℝ ↦ (lassoObj A y lam (x + s • p) - lassoObj A y lam x) / s)
        (𝓝[>] 0) (𝓝 ⟪lassoSparseSubgrad A y lam x p, p⟫) := by
      refine htot.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s hs
      change 0 < s at hs
      simp only [lassoObj_def, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    exact ge_of_tendsto htot' (eventually_nhdsWithin_iff.2 (Eventually.of_forall fun s hs ↦
      hξ_le s hs))
  exact ⟨hconv, hdir, measurable_lassoSparseSubgrad A y lam⟩

/-- Concrete non-vacuity witness for nonsmooth directional-subgradient damped trajectories on `ℝ`:
for `f(x) = |x|` (`x₀ = 1`, `α = 2 √2`), `X(t) = 1 - t^2 / 8` solves `IsNonsmoothDampedSol 3` on
`[0, 2 √2)` and satisfies `|X(t)| ≤ 2 / t^2` for all `t ∈ (0, 2 √2)`. -/
theorem exists_nontrivial_directionalSubgradient_witness {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [Nontrivial H] :
    ∃ (f : H → ℝ) (G : H → H → H) (x₀ : H),
      x₀ ≠ 0 ∧ ConvexOn ℝ univ f ∧ LocallyLipschitz f ∧ IsDirectionalSubgradient f G := by
  obtain ⟨x₀, hx₀⟩ := exists_ne (0 : H)
  let f : H → ℝ := fun x ↦ ‖x‖
  have hf_conv : ConvexOn ℝ univ f := convexOn_univ_norm
  have hf_lip : LocallyLipschitz f :=
    (LipschitzWith.of_dist_le_mul (K := 1) fun x y ↦ by
      simpa [f, Real.dist_eq, dist_eq_norm] using abs_norm_sub_norm_le x y).locallyLipschitz
  obtain ⟨G, hG⟩ := exists_isDirectionalSubgradient hf_conv continuous_norm
  exact ⟨f, G, x₀, hx₀, hf_conv, hf_lip, hG⟩

end NonsmoothDirectional

end Optimization

end
