/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.VariationalAnalysis.ClarkeRegularity
public import PaperLib.Optimization.VariationalAnalysis.EpiSubdiffRegularity
public import PaperLib.Optimization.VariationalAnalysis.HorizonClarke
public import PaperLib.Optimization.VariationalAnalysis.LimitingCalculus

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Horizon Subdifferential Perturbation Invariance and Regular Smooth Sums

Local lower semicontinuity preservation under locally Lipschitz real-valued perturbations,
horizon subdifferential invariance under locally Lipschitz perturbations in finite-dimensional
real Hilbert spaces, and preservation of extended-real subdifferential regularity under strictly
Fréchet differentiable perturbations (Rockafellar–Wets Exercise 10.10).

## Main declarations

- `VariationalAnalysis.IsLocallyLowerSemicontinuousAt.add_coe`
- `VariationalAnalysis.innerHorizonSubdiff_add_coe_subset_of_isLocallyLowerSemicontinuousAt`
- `VariationalAnalysis.horizonSubdiff_add_coe_subset_of_isLocallyLowerSemicontinuousAt`
- `VariationalAnalysis.horizonSubdiff_add_coe_eq_of_isLocallyLowerSemicontinuousAt`
- `VariationalAnalysis.innerHorizonSubdiff_add_coe_eq_of_isLocallyLowerSemicontinuousAt`
- `VariationalAnalysis.IsEpiSubdiffRegularAt.add_of_hasStrictFDerivAt`
- `VariationalAnalysis.innerLimitingSubdiff_add_coe_eq_of_contDiffAt`
- `VariationalAnalysis.innerLimitingSubdiff_add_coe_eq_of_continuousAt_fderiv`
-/

@[expose] public section

open Filter Set
open scoped Topology NNReal Pointwise InnerProductSpace

namespace VariationalAnalysis

private lemma inv_nat_pos (k : ℕ) : (0 : ℝ) < (1 : ℝ) / ((k : ℝ) + 1) := by positivity

private lemma tendsto_inv_nat : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

private lemma tendsto_of_dist_lt_one_div {α : Type*} [PseudoMetricSpace α]
    {a b : ℕ → α} {c : α}
    (hab : ∀ k, dist (a k) (b k) < (1 : ℝ) / ((k : ℝ) + 1)) (hbc : Tendsto b atTop (𝓝 c)) :
    Tendsto a atTop (𝓝 c) :=
  tendsto_iff_dist_tendsto_zero.2 <| squeeze_zero (fun _ ↦ dist_nonneg)
    (fun k ↦ (dist_triangle (a k) (b k) c).trans (add_le_add (hab k).le le_rfl))
    (by simpa using tendsto_inv_nat.add (tendsto_iff_dist_tendsto_zero.1 hbc))

private lemma toDual_eq_innerSL {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (g : H) : InnerProductSpace.toDual ℝ H g = innerSL ℝ g := by
  ext v; rfl

private lemma innerSL_toDual_symm {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (ξ : H →L[ℝ] ℝ) :
    innerSL ℝ ((InnerProductSpace.toDual ℝ H).symm ξ) = ξ := by
  rw [← toDual_eq_innerSL, LinearIsometryEquiv.apply_symm_apply]

private lemma lsc_add_coe_on {α : Type*} [TopologicalSpace α] {f : α → EReal} {g : α → ℝ}
    {S : Set α} (hf : LowerSemicontinuousOn f S) (hbot : ∀ p ∈ S, f p ≠ ⊥)
    (hg : ContinuousOn g S) : LowerSemicontinuousOn (fun p ↦ f p + (g p : EReal)) S := by
  intro x hx a ha
  change a < f x + (g x : EReal) at ha
  cases hfx : f x with
  | bot => exact absurd hfx (hbot x hx)
  | top =>
    have hb : ∃ b : ℝ, a < ((b : ℝ) : EReal) + (g x : EReal) := by
      cases a using EReal.rec with
      | bot => exact ⟨0, EReal.bot_lt_coe _⟩
      | top => rw [hfx, EReal.top_add_coe] at ha; exact absurd ha not_top_lt
      | coe a₀ => exact ⟨a₀ - g x + 1, by rw [← EReal.coe_add, EReal.coe_lt_coe_iff]; linarith⟩
    obtain ⟨b, hb⟩ := hb
    let τ : ℝ := 1
    have hf_ev : ∀ᶠ y in 𝓝[S] x, (b + τ : ℝ) < f y :=
      hf x hx (b + τ : ℝ)
        (by change ((b + τ : ℝ) : EReal) < f x; rw [hfx]; exact EReal.coe_lt_top _)
    have hg_ev := hg x hx (Ioi_mem_nhds (sub_lt_self (g x) (by positivity : (0 : ℝ) < τ)))
    filter_upwards [hf_ev, hg_ev] with y hyf hyg
    change a < f y + (g y : EReal)
    cases hfy : f y with
    | bot => rw [hfy] at hyf; exact False.elim ((EReal.bot_lt_coe _).not_ge hyf.le)
    | top =>
      rw [EReal.top_add_coe]
      exact hb.trans (by rw [← EReal.coe_add]; exact EReal.coe_lt_top _)
    | coe r =>
      have hyf' : b + τ < r := EReal.coe_lt_coe_iff.1 (by rwa [hfy] at hyf)
      have hg' : g x - τ < g y := hyg
      exact hb.trans (by rw [← EReal.coe_add, ← EReal.coe_add, EReal.coe_lt_coe_iff]; linarith)
  | coe r₀ =>
    have hb : ∃ b : ℝ, a < (b : EReal) ∧ b < r₀ + g x := by
      cases a using EReal.rec with
      | bot => exact ⟨r₀ + g x - 1, EReal.bot_lt_coe _, by linarith⟩
      | top => rw [hfx, ← EReal.coe_add] at ha; exact False.elim (not_top_lt ha)
      | coe a₀ =>
        rw [hfx, ← EReal.coe_add, EReal.coe_lt_coe_iff] at ha
        exact ⟨(a₀ + (r₀ + g x)) / 2, EReal.coe_lt_coe_iff.2 (by linarith), by linarith⟩
    obtain ⟨b, hab, hlt⟩ := hb
    let τ : ℝ := (r₀ + g x - b) / 2
    have hτ : 0 < τ := by dsimp [τ]; linarith
    have hf_ev : ∀ᶠ y in 𝓝[S] x, (r₀ - τ : ℝ) < f y :=
      hf x hx (r₀ - τ : ℝ) (by
        change ((r₀ - τ : ℝ) : EReal) < f x
        rw [hfx, EReal.coe_lt_coe_iff]; linarith)
    have hg_ev := hg x hx (Ioi_mem_nhds (sub_lt_self (g x) hτ))
    filter_upwards [hf_ev, hg_ev] with y hyf hyg
    change a < f y + (g y : EReal)
    cases hfy : f y with
    | bot => rw [hfy] at hyf; exact False.elim ((EReal.bot_lt_coe _).not_ge hyf.le)
    | top => rw [EReal.top_add_coe]; exact hab.trans (EReal.coe_lt_top b)
    | coe r =>
      have hyf' : r₀ - τ < r := EReal.coe_lt_coe_iff.1 (by rwa [hfy] at hyf)
      have hg' : g x - τ < g y := hyg
      exact hab.trans (by rw [← EReal.coe_add, EReal.coe_lt_coe_iff]; dsimp [τ] at *; linarith)

private lemma innerFrechetSubdiff_of_quad_support {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {g : H → ℝ} {b v : H} {c : ℝ} (hc : 0 ≤ c)
    (hle : ∀ᶠ y in 𝓝 b, g b + ⟪v, y - b⟫_ℝ - c * ‖y - b‖ ^ 2 ≤ g y) :
    v ∈ innerFrechetSubdiff (fun z ↦ (g z : EReal)) b := by
  rw [mem_innerFrechetSubdiff_iff_exists_pos]
  refine ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, fun ε hε ↦ ?_⟩
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hle
  let δ : ℝ := if c = 0 then r else min r (ε / c)
  have hδ : 0 < δ := by
    dsimp [δ]; split_ifs with hc0
    · exact hr
    · exact lt_min hr (div_pos hε (lt_of_le_of_ne hc (Ne.symm hc0)))
  refine ⟨δ, hδ, fun y hy ↦ ?_⟩
  rw [EReal.toReal_coe, EReal.coe_le_coe_iff]
  have hy_r : y ∈ Metric.ball b r := Metric.mem_ball.2 <| by
    rw [dist_eq_norm]
    refine hy.trans_le ?_
    dsimp [δ]; split_ifs
    · exact le_rfl
    · exact min_le_left _ _
  have h1 : g b + ⟪v, y - b⟫_ℝ - c * ‖y - b‖ ^ 2 ≤ g y := hball hy_r
  have h2 : c * ‖y - b‖ ≤ ε := by
    by_cases hc0 : c = 0
    · simp [hc0, hε.le]
    · have hle' : ‖y - b‖ ≤ ε / c := hy.le.trans (by dsimp [δ]; simp [hc0])
      exact (mul_le_mul_of_nonneg_left hle' hc).trans_eq (mul_div_cancel₀ ε hc0)
  have h3 : c * ‖y - b‖ ^ 2 ≤ ε * ‖y - b‖ := by
    rw [sq, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
  linarith

private lemma isLocallyLipschitzAt_of_hasStrictFDerivAt {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {f : E → ℝ} {L : E →L[ℝ] ℝ} {x : E} (hf : HasStrictFDerivAt f L x) :
    IsLocallyLipschitzAt f x := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (hf.isLittleO.bound zero_lt_one)
  refine ⟨‖L‖ + 1, by positivity, Metric.ball x r, Metric.ball_mem_nhds x hr, fun y hy z hz ↦ ?_⟩
  have hbd : |f y - f z - L (y - z)| ≤ ‖y - z‖ := by
    have hmem : (y, z) ∈ Metric.ball (x, x) r := by
      rw [Metric.mem_ball, Prod.dist_eq]
      exact max_lt (Metric.mem_ball.1 hy) (Metric.mem_ball.1 hz)
    simpa [one_mul, Real.norm_eq_abs] using hball hmem
  have h1 : |f y - f z| ≤ |f y - f z - L (y - z)| + |L (y - z)| := by
    simpa [sub_add_cancel] using abs_add_le (f y - f z - L (y - z)) (L (y - z))
  have h2 : |L (y - z)| ≤ ‖L‖ * ‖y - z‖ := by simpa [Real.norm_eq_abs] using L.le_opNorm (y - z)
  linarith

/-- Local lower semicontinuity is preserved under adding a locally Lipschitz real-valued
function. -/
theorem IsLocallyLowerSemicontinuousAt.add_coe {E : Type*} [SeminormedAddCommGroup E]
    {f : E → EReal} {g : E → ℝ} {x : E}
    (hf : IsLocallyLowerSemicontinuousAt f x) (hg : IsLocallyLipschitzAt g x) :
    IsLocallyLowerSemicontinuousAt (fun z ↦ f z + (g z : EReal)) x := by
  obtain ⟨hbot, htop, ε₀, hε₀, hcl⟩ :=
    isLocallyLowerSemicontinuousAt_iff_isClosed_epigraph_inter.1 hf
  obtain ⟨K, _, U, hU, hlip⟩ := hg
  obtain ⟨R, hR, hRball⟩ := Metric.mem_nhds_iff.1 hU
  have hg_cont_at : ContinuousAt g x :=
    (locallyLipschitzAt_iff_isLocallyLipschitzAt.2 ⟨K, ‹0 ≤ K›, U, hU, hlip⟩).continuousAt
  obtain ⟨rg, hrg, hg_osc⟩ := Metric.mem_nhds_iff.1
    (hg_cont_at.tendsto.eventually (Metric.ball_mem_nhds (g x) (half_pos hε₀)))
  let δ : ℝ := min (ε₀ / 2) (min (R / 2) (rg / 2))
  have hδ : 0 < δ := lt_min (half_pos hε₀) (lt_min (half_pos hR) (half_pos hrg))
  have hsum_bot : (f x + (g x : EReal)) ≠ ⊥ := by
    conv_lhs => rw [← EReal.coe_toReal htop hbot, ← EReal.coe_add]
    exact EReal.coe_ne_bot _
  have hsum_top : (f x + (g x : EReal)) ≠ ⊤ := by
    conv_lhs => rw [← EReal.coe_toReal htop hbot, ← EReal.coe_add]
    exact EReal.coe_ne_top _
  have htoReal : (f x + (g x : EReal)).toReal = (f x).toReal + g x := by
    conv_lhs => rw [← EReal.coe_toReal htop hbot, ← EReal.coe_add, EReal.toReal_coe]
  rw [isLocallyLowerSemicontinuousAt_iff_isClosed_epigraph_inter]
  refine ⟨hsum_bot, hsum_top, δ, hδ, ?_⟩
  have hg_cont : ContinuousOn g (Metric.closedBall x δ) := by
    intro y hy
    have hyU : Metric.ball x R ∈ 𝓝 y := Metric.isOpen_ball.mem_nhds
      (Metric.mem_ball.2 ((Metric.mem_closedBall.1 hy).trans_lt
        (lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _)) (half_lt_self hR))))
    exact ContinuousAt.continuousWithinAt <| Metric.continuousAt_iff.2 fun τ hτ ↦ by
      let ρ : ℝ := min (R - dist y x) (τ / (|K| + 1))
      have hρ : 0 < ρ := lt_min (sub_pos.2 (Metric.mem_ball.1 (mem_of_mem_nhds hyU)))
        (div_pos hτ (by positivity))
      refine ⟨ρ, hρ, fun z hz ↦ ?_⟩
      have hzR : z ∈ U := hRball (Metric.mem_ball.2 <| (dist_triangle z y x).trans_lt
        (by linarith [min_le_left (R - dist y x) (τ / (|K| + 1))]))
      have hyU' : y ∈ U := hRball (mem_of_mem_nhds hyU)
      have hlip_yz : |g z - g y| ≤ K * dist z y := by
        simpa [dist_eq_norm] using hlip z hzR y hyU'
      rw [Real.dist_eq]
      calc |g z - g y| ≤ K * dist z y := hlip_yz
        _ ≤ (|K| + 1) * dist z y := mul_le_mul_of_nonneg_right
            ((le_abs_self K).trans (le_add_of_nonneg_right zero_le_one)) dist_nonneg
        _ < (|K| + 1) * ρ := mul_lt_mul_of_pos_left hz (by positivity)
        _ ≤ (|K| + 1) * (τ / (|K| + 1)) :=
            mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
        _ = τ := mul_div_cancel₀ τ (by positivity)
  let S_box : Set (E × ℝ) :=
    Metric.closedBall x δ ×ˢ Metric.closedBall ((f x).toReal + g x) δ
  have hS_box_cl : IsClosed S_box := Metric.isClosed_closedBall.prod Metric.isClosed_closedBall
  let Φ : E × ℝ → E × ℝ := fun p ↦ (p.1, p.2 - g p.1)
  have hΦ_cont : ContinuousOn Φ S_box :=
    continuousOn_fst.prodMk (continuousOn_snd.sub (hg_cont.comp continuousOn_fst fun _ hp ↦ hp.1))
  have heq : epigraph (fun z ↦ f z + (g z : EReal)) ∩
      (Metric.closedBall x δ ×ˢ Metric.closedBall (f x + (g x : EReal)).toReal δ) =
      S_box ∩ Φ ⁻¹'
        (epigraph f ∩ (Metric.closedBall x ε₀ ×ˢ Metric.closedBall (f x).toReal ε₀)) := by
    rw [htoReal]
    ext ⟨v, α⟩
    simp only [mem_inter_iff, mem_epigraph_iff, mem_preimage, mem_prod, Metric.mem_closedBall,
      Φ, S_box]
    refine ⟨fun ⟨h1, hv, hα⟩ ↦ ⟨⟨hv, hα⟩, ?_, ?_, ?_⟩,
      fun ⟨⟨hv, hα⟩, h1, _, _⟩ ↦ ⟨?_, hv, hα⟩⟩
    · cases hfv : f v with
      | bot => exact bot_le
      | top =>
        rw [hfv, EReal.top_add_coe] at h1
        exact False.elim (EReal.coe_ne_top _ (top_le_iff.1 h1))
      | coe r =>
        rw [hfv, ← EReal.coe_add, EReal.coe_le_coe_iff] at h1
        rw [EReal.coe_le_coe_iff]; linarith
    · exact hv.trans ((min_le_left _ _).trans (half_le_self hε₀.le))
    · have hgv : dist (g v) (g x) < ε₀ / 2 := hg_osc <| Metric.mem_ball.2
        (hv.trans_lt ((min_le_right _ _).trans_lt ((min_le_right _ _).trans_lt (half_lt_self hrg))))
      have hα' := hα.trans (min_le_left _ _)
      rw [Real.dist_eq] at hgv hα' ⊢
      calc |α - g v - (f x).toReal| = |(α - ((f x).toReal + g x)) - (g v - g x)| := by ring_nf
        _ ≤ |α - ((f x).toReal + g x)| + |g v - g x| := abs_sub _ _
        _ ≤ ε₀ / 2 + ε₀ / 2 := add_le_add hα' hgv.le
        _ = ε₀ := add_halves ε₀
    · cases hfv : f v with
      | bot => exact bot_le
      | top => rw [hfv] at h1; exact False.elim (EReal.coe_ne_top _ (top_le_iff.1 h1))
      | coe r =>
        rw [hfv, EReal.coe_le_coe_iff] at h1
        rw [← EReal.coe_add, EReal.coe_le_coe_iff]; linarith
  rw [heq]
  exact hΦ_cont.preimage_isClosed_of_isClosed hS_box_cl hcl

section FiniteDimHilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

private lemma exists_decouple_add_coe_seq {f₁ : H → EReal} {g₂ : H → ℝ} {xBar : H}
    (hf₁ : IsLocallyLowerSemicontinuousAt f₁ xBar) (hg₂ : IsLocallyLipschitzAt g₂ xBar)
    {u d : ℕ → H} (hmem : ∀ n, d n ∈ innerFrechetSubdiff (fun z ↦ f₁ z + (g₂ z : EReal)) (u n))
    (hu : Tendsto u atTop (𝓝 xBar))
    (hval_sum : Tendsto (fun n ↦ (f₁ (u n) + (g₂ (u n) : EReal)).toReal) atTop
      (𝓝 (f₁ xBar + (g₂ xBar : EReal)).toReal)) :
    ∃ (K₂ : ℝ≥0) (N : ℕ) (a b v₁ v₂ : ℕ → H),
      (∀ n, dist (a n) (u (n + N)) < (1 : ℝ) / ((n : ℝ) + 1)) ∧
      (∀ n, v₁ n ∈ innerFrechetSubdiff f₁ (a n)) ∧
      (∀ n, dist (f₁ (a n)).toReal (f₁ (u (n + N))).toReal < (1 : ℝ) / ((n : ℝ) + 1)) ∧
      (∀ n, v₂ n ∈ innerFrechetSubdiff (fun z ↦ (g₂ z : EReal)) (b n)) ∧
      (∀ n, dist (v₁ n + v₂ n) (d (n + N)) < (1 : ℝ) / ((n : ℝ) + 1)) ∧
      (∀ n, ‖v₂ n‖ ≤ 2 * (K₂ : ℝ)) := by
  obtain ⟨hbot₁, htop₁, ε₀, hε₀, hcl₁⟩ := isLocallyLowerSemicontinuousAt_iff.1 hf₁
  have hlow_lt : (((f₁ xBar).toReal - 1 : ℝ) : EReal) < f₁ xBar := by
    conv_rhs => rw [← EReal.coe_toReal htop₁ hbot₁]
    exact EReal.coe_lt_coe_iff.2 (by linarith)
  obtain ⟨r_bot, hr_bot, hball_bot⟩ :=
    Metric.mem_nhds_iff.1 (IsLocallyLowerSemicontinuousAt.lowerSemicontinuousAt hf₁ _ hlow_lt)
  obtain ⟨K₂, U₂, hU₂, hlip₂⟩ := locallyLipschitzAt_iff_isLocallyLipschitzAt.2 hg₂
  obtain ⟨R, hR, hR_ball⟩ := Metric.mem_nhds_iff.1 hU₂
  have hLip₂ := hlip₂.mono hR_ball
  let r_lim : ℝ := min (r_bot / 2) (min (ε₀ / 2) (R / 2))
  have hr_lim : 0 < r_lim := lt_min (half_pos hr_bot) (lt_min (half_pos hε₀) (half_pos hR))
  let α₀ : ℝ := (f₁ xBar).toReal + ε₀
  let K₀ : Set H := {v : H | ‖v - xBar‖ ≤ ε₀ ∧ f₁ v ≤ (α₀ : EReal)}
  let K₁ : Set H := K₀ ∩ Metric.closedBall xBar r_lim
  have hK₀_cl : IsClosed K₀ := hcl₁ α₀ le_rfl
  have hK₁_cpt : IsCompact K₁ :=
    (isCompact_closedBall xBar r_lim).of_isClosed_subset
      (hK₀_cl.inter Metric.isClosed_closedBall) inter_subset_right
  have hf₁_bot_K₁ : ∀ v ∈ K₁, f₁ v ≠ ⊥ := fun v hv hbot ↦ by
    have hv_norm : ‖v - xBar‖ ≤ r_lim := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using hv.2
    have hlt : (((f₁ xBar).toReal - 1 : ℝ) : EReal) < f₁ v := hball_bot (Metric.mem_ball.2 <| by
      rw [dist_eq_norm]
      exact hv_norm.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hr_bot)))
    rw [hbot] at hlt
    exact (EReal.bot_lt_coe _).not_ge hlt.le
  have hf₁_lsc : LowerSemicontinuousOn f₁ K₁ := fun v hv a ha ↦ by
    change a < f₁ v at ha
    cases a using EReal.rec with
    | bot =>
      rw [eventually_nhdsWithin_iff]
      exact Eventually.of_forall fun y hy ↦ bot_lt_iff_ne_bot.2 (hf₁_bot_K₁ y hy)
    | top => exact False.elim (not_top_lt ha)
    | coe a₀ =>
      by_cases ha₀ : a₀ ≤ α₀
      · have hnot : v ∉ {w : H | ‖w - xBar‖ ≤ ε₀ ∧ f₁ w ≤ (a₀ : EReal)} := fun hw ↦
          ha.not_ge hw.2
        rw [eventually_nhdsWithin_iff]
        filter_upwards [(hcl₁ a₀ ha₀).isOpen_compl.mem_nhds hnot] with y hy hyK₁
        exact not_le.1 fun hle ↦ hy ⟨hyK₁.1.1, hle⟩
      · exact False.elim (ha.not_ge (hv.1.2.trans (EReal.coe_le_coe_iff.2 (le_of_not_ge ha₀))))
  have hf_fin : ∀ n, f₁ (u n) ≠ ⊥ ∧ f₁ (u n) ≠ ⊤ := fun n ↦
    ⟨fun h ↦ (hmem n).1 (by simp [h]), fun h ↦ (hmem n).2.1 (by simp [h])⟩
  have hval₁ : Tendsto (fun n ↦ (f₁ (u n)).toReal) atTop (𝓝 (f₁ xBar).toReal) := by
    have hsum_x : (f₁ xBar + (g₂ xBar : EReal)).toReal = (f₁ xBar).toReal + g₂ xBar := by
      conv_lhs => rw [← EReal.coe_toReal htop₁ hbot₁, ← EReal.coe_add, EReal.toReal_coe]
    have hsum_n : ∀ n, (f₁ (u n) + (g₂ (u n) : EReal)).toReal =
        (f₁ (u n)).toReal + g₂ (u n) := fun n ↦ by
      conv_lhs =>
        rw [← EReal.coe_toReal (hf_fin n).2 (hf_fin n).1, ← EReal.coe_add, EReal.toReal_coe]
    have hg_tend : Tendsto (fun n ↦ g₂ (u n)) atTop (𝓝 (g₂ xBar)) :=
      hg₂.continuousAt.tendsto.comp hu
    have hsub := hval_sum.sub hg_tend
    rw [hsum_x, add_sub_cancel_right] at hsub
    exact hsub.congr fun n ↦ by rw [hsum_n n, add_sub_cancel_right]
  obtain ⟨N, hN⟩ := eventually_atTop.1
    ((hu.eventually (Metric.ball_mem_nhds xBar (half_pos hr_lim))).and
      (hval₁.eventually (Metric.ball_mem_nhds (f₁ xBar).toReal (ε := ε₀ / 4) (by positivity))))
  have hstep (n : ℕ) : ∃ a b v₁ v₂ : H, dist a (u (n + N)) < (1 : ℝ) / ((n : ℝ) + 1) ∧
      v₁ ∈ innerFrechetSubdiff f₁ a ∧
      dist (f₁ a).toReal (f₁ (u (n + N))).toReal < (1 : ℝ) / ((n : ℝ) + 1) ∧
      v₂ ∈ innerFrechetSubdiff (fun z ↦ (g₂ z : EReal)) b ∧
      dist (v₁ + v₂) (d (n + N)) < (1 : ℝ) / ((n : ℝ) + 1) ∧ ‖v₂‖ ≤ 2 * (K₂ : ℝ) := by
    let un := u (n + N); let dn := d (n + N)
    have hun_b : un ∈ Metric.ball xBar (r_lim / 2) := (hN (n + N) (Nat.le_add_left N n)).1
    have hun_val : |(f₁ un).toReal - (f₁ xBar).toReal| < ε₀ / 4 := by
      simpa [Real.dist_eq] using (hN (n + N) (Nat.le_add_left N n)).2
    have hun_R : un ∈ Metric.ball xBar R := Metric.ball_subset_ball (by
      have h1 : r_lim / 2 ≤ r_lim := half_le_self hr_lim.le
      have h2 : r_lim ≤ R / 2 := (min_le_right _ _).trans (min_le_right _ _)
      linarith) hun_b
    have hmem_n := hmem (n + N)
    have hmem_pos := mem_innerFrechetSubdiff_iff_exists_pos.1 hmem_n
    have hcont_iff := mem_innerFrechetSubdiff_iff_exists_contDiff
      (f := fun z ↦ f₁ z + (g₂ z : EReal)) (x := un) (d := dn) hmem_pos.1 hmem_pos.2.1
    obtain ⟨U, h, hU, hc1, hx_eq, hgrad_h, hle⟩ := hcont_iff.1 hmem_n
    have hx_eq' : h un = (f₁ un).toReal + g₂ un := by
      rw [hx_eq]
      conv_lhs =>
        rw [← EReal.coe_toReal (hf_fin (n + N)).2 (hf_fin (n + N)).1, ← EReal.coe_add,
          EReal.toReal_coe]
    have hgrad_cont : Continuous (gradient h) :=
      (InnerProductSpace.toDual ℝ H).symm.continuous.comp (hc1.continuous_fderiv one_ne_zero)
    have hgrad_un : gradient h un = dn := hgrad_h.gradient
    obtain ⟨r₀, hr₀, hr₀U⟩ := Metric.mem_nhds_iff.1 (Filter.inter_mem hU
      (Filter.inter_mem ((hgrad_cont.tendsto un).eventually
          (Metric.ball_mem_nhds (gradient h un) (half_pos (inv_nat_pos n))))
        ((hc1.continuous.tendsto un).eventually
          (Metric.ball_mem_nhds (h un) (ε := ε₀ / 8) (by positivity)))))
    obtain ⟨r_g, hr_g, hr_gball⟩ := Metric.mem_nhds_iff.1
      (((hLip₂.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds hun_R)).tendsto).eventually
        (Metric.ball_mem_nhds (g₂ un) (ε := ε₀ / 8) (by positivity)))
    let δ : ℝ := min (min (r_lim / 2) (r₀ / 2)) (min (r_g / 2) ((1 : ℝ) / (2 * ((n : ℝ) + 1))))
    have hδ : 0 < δ := lt_min (lt_min (half_pos hr_lim) (half_pos hr₀))
      (lt_min (half_pos hr_g) (by positivity))
    have hcb_rlim : Metric.closedBall un δ ⊆ Metric.closedBall xBar r_lim := fun z hz ↦
      Metric.mem_closedBall.2 <| by
        linarith [dist_triangle z un xBar, Metric.mem_ball.1 hun_b,
          (Metric.mem_closedBall.1 hz).trans ((min_le_left _ _).trans (min_le_left _ _))]
    have hcb_R : Metric.closedBall un δ ⊆ Metric.ball xBar R := fun z hz ↦
      Metric.mem_ball.2 <| by
        have hz_lim := Metric.mem_closedBall.1 (hcb_rlim hz)
        have hle_R : r_lim ≤ R / 2 := (min_le_right _ _).trans (min_le_right _ _)
        linarith
    have hcb_r₀ : Metric.closedBall un δ ⊆ Metric.ball un r₀ := fun z hz ↦
      Metric.mem_ball.2 ((Metric.mem_closedBall.1 hz).trans_lt
        (((min_le_left _ _).trans (min_le_right _ _)).trans_lt (half_lt_self hr₀)))
    have hcb_rg : Metric.closedBall un δ ⊆ Metric.ball un r_g := fun z hz ↦
      Metric.mem_ball.2 ((Metric.mem_closedBall.1 hz).trans_lt
        (((min_le_right _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hr_g)))
    let S₁ : Set H := K₁ ∩ Metric.closedBall un δ
    have hS₁_cpt : IsCompact S₁ := hK₁_cpt.inter_right Metric.isClosed_closedBall
    have hun_S₁ : un ∈ S₁ := ⟨⟨⟨by
        have h1 := Metric.mem_ball.1 hun_b
        have h2 : r_lim / 2 ≤ ε₀ / 2 :=
          (half_le_self hr_lim.le).trans ((min_le_right _ _).trans (min_le_left _ _))
        rw [dist_eq_norm] at h1; linarith,
      by
        rw [← EReal.coe_toReal (hf_fin (n + N)).2 (hf_fin (n + N)).1, EReal.coe_le_coe_iff]
        dsimp [α₀]; linarith [(abs_lt.1 hun_val).2]⟩,
      Metric.mem_closedBall.2 ((Metric.mem_ball.1 hun_b).le.trans (half_le_self hr_lim.le))⟩,
      Metric.mem_closedBall_self hδ.le⟩
    let S : Set (H × H) := S₁ ×ˢ Metric.closedBall un δ
    let contTerm : ℕ → H × H → ℝ := fun k p ↦
      g₂ p.2 - h p.1 + (((k : ℝ) + 1) / 2) * ‖p.1 - p.2‖ ^ 2 + (1 / 2 : ℝ) * ‖p.1 - un‖ ^ 2
    let Φ : ℕ → H × H → EReal := fun k p ↦ f₁ p.1 + (contTerm k p : EReal)
    have hΦ_lsc (k : ℕ) : LowerSemicontinuousOn (Φ k) S := by
      have hf1_on : LowerSemicontinuousOn (fun p : H × H ↦ f₁ p.1) S := fun p hp a ha ↦
        (continuous_fst.continuousWithinAt (x := p) (s := S) |>.tendsto_nhdsWithin (t := K₁)
          fun _ hq ↦ hq.1.1).eventually (hf₁_lsc p.1 hp.1.1 a ha)
      have hg2_on : ContinuousOn (fun p : H × H ↦ g₂ p.2) S :=
        (hLip₂.continuousOn.mono hcb_R).comp continuousOn_snd fun _ hp ↦ hp.2
      have hquad : Continuous (fun p : H × H ↦ -h p.1 + (((k : ℝ) + 1) / 2) * ‖p.1 - p.2‖ ^ 2 +
          (1 / 2 : ℝ) * ‖p.1 - un‖ ^ 2) :=
        ((hc1.continuous.comp continuous_fst).neg.add
          (continuous_const.mul ((continuous_fst.sub continuous_snd).norm.pow 2))).add
          (continuous_const.mul ((continuous_fst.sub continuous_const).norm.pow 2))
      have hcont_on : ContinuousOn (contTerm k) S := by
        have hsum : contTerm k = (fun p : H × H ↦ g₂ p.2) +
            fun p : H × H ↦ -h p.1 + (((k : ℝ) + 1) / 2) * ‖p.1 - p.2‖ ^ 2 +
              (1 / 2 : ℝ) * ‖p.1 - un‖ ^ 2 :=
          funext fun p ↦ by dsimp [contTerm]; ring
        exact hsum ▸ hg2_on.add hquad.continuousOn
      exact lsc_add_coe_on hf1_on (fun p hp ↦ hf₁_bot_K₁ p.1 hp.1.1) hcont_on
    have hS_cpt : IsCompact S := hS₁_cpt.prod (isCompact_closedBall un δ)
    choose p hpS hp_min using fun k : ℕ ↦ LowerSemicontinuousOn.exists_isMinOn (s := S)
      ⟨(un, un), hun_S₁, Metric.mem_closedBall_self hδ.le⟩ hS_cpt (hΦ_lsc k)
    have hp_bot (k : ℕ) : f₁ (p k).1 ≠ ⊥ := hf₁_bot_K₁ (p k).1 (hpS k).1.1
    have hp_val (k : ℕ) : Φ k (p k) ≤ 0 := by
      have h0 := isMinOn_iff.1 (hp_min k) (un, un) ⟨hun_S₁, Metric.mem_closedBall_self hδ.le⟩
      have hΦ0 : Φ k (un, un) = 0 := by
        dsimp [Φ]
        rw [← EReal.coe_toReal (hf_fin (n + N)).2 (hf_fin (n + N)).1, ← EReal.coe_add,
          ← EReal.coe_zero, EReal.coe_eq_coe_iff]
        dsimp [contTerm]; simp [un, hx_eq']
      rwa [hΦ0] at h0
    have hp_top (k : ℕ) : f₁ (p k).1 ≠ ⊤ := fun htop ↦ by
      have hle := hp_val k
      dsimp [Φ] at hle
      rw [htop, EReal.top_add_coe] at hle
      exact EReal.coe_ne_top _ (top_le_iff.1 hle)
    have hp_real_le (k : ℕ) : (f₁ (p k).1).toReal + contTerm k (p k) ≤ 0 := by
      have h1 := hp_val k
      dsimp [Φ] at h1
      rw [← EReal.coe_toReal (hp_top k) (hp_bot k), ← EReal.coe_add, ← EReal.coe_zero,
        EReal.coe_le_coe_iff] at h1
      exact h1
    have hdiff_bd (k : ℕ) : (1 / 2 : ℝ) * ‖(p k).1 - un‖ ^ 2 +
        (((k : ℝ) + 1) / 2) * ‖(p k).1 - (p k).2‖ ^ 2 ≤ (K₂ : ℝ) * ‖(p k).1 - (p k).2‖ := by
      have h1 := hle _ (hr₀U (hcb_r₀ (hpS k).1.2)).1
      rw [← EReal.coe_toReal (hp_top k) (hp_bot k), ← EReal.coe_add,
        EReal.coe_le_coe_iff] at h1
      have h2 := hLip₂.dist_le_mul (p k).1 (hcb_R (hpS k).1.2) (p k).2 (hcb_R (hpS k).2)
      rw [Real.dist_eq, dist_eq_norm] at h2
      have h3 := hp_real_le k
      dsimp [contTerm] at h3
      linarith [(abs_le.1 h2).2]
    have hab_le (k : ℕ) : ‖(p k).1 - (p k).2‖ ≤ 2 * (K₂ : ℝ) * ((1 : ℝ) / ((k : ℝ) + 1)) := by
      rcases eq_or_ne ((p k).1 - (p k).2) 0 with h0 | hne
      · rw [h0, norm_zero]; positivity
      · have : 0 < ‖(p k).1 - (p k).2‖ := norm_pos_iff.2 hne
        rw [mul_one_div, le_div_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 1)]
        nlinarith [sq_nonneg ‖(p k).1 - un‖, hdiff_bd k]
    have hau_sq (k : ℕ) :
        ‖(p k).1 - un‖ ^ 2 ≤ 4 * (K₂ : ℝ) ^ 2 * ((1 : ℝ) / ((k : ℝ) + 1)) := by
      have hnonneg : 0 ≤ (((k : ℝ) + 1) / 2) * ‖(p k).1 - (p k).2‖ ^ 2 := by positivity
      linarith [(le_add_of_nonneg_right hnonneg).trans
        ((hdiff_bd k).trans (mul_le_mul_of_nonneg_left (hab_le k) K₂.coe_nonneg))]
    have hlim_a : Tendsto (fun k : ℕ ↦ ‖(p k).1 - un‖) atTop (𝓝 0) := by
      simpa [Real.sqrt_sq (norm_nonneg _)] using (squeeze_zero (fun _ ↦ sq_nonneg _) hau_sq
        (by simpa [mul_zero] using tendsto_inv_nat.const_mul (4 * (K₂ : ℝ) ^ 2))).sqrt
    have hlim_ab : Tendsto (fun k : ℕ ↦ ‖(p k).1 - (p k).2‖) atTop (𝓝 0) :=
      squeeze_zero (fun _ ↦ norm_nonneg _) hab_le
        (by simpa [mul_zero] using tendsto_inv_nat.const_mul (2 * (K₂ : ℝ)))
    have hlim_b : Tendsto (fun k : ℕ ↦ ‖(p k).2 - un‖) atTop (𝓝 0) :=
      squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun k ↦ (norm_sub_le_norm_sub_add_norm_sub (p k).2 (p k).1 un).trans_eq
          (by rw [norm_sub_rev (p k).2 (p k).1]))
        (by simpa using hlim_ab.add hlim_a)
    have hval_a_lim : Tendsto (fun k ↦ (f₁ (p k).1).toReal) atTop (𝓝 (f₁ un).toReal) := by
      have h_a_nhds := tendsto_iff_norm_sub_tendsto_zero.2 hlim_a
      have h_b_nhds := tendsto_iff_norm_sub_tendsto_zero.2 hlim_b
      have hh_lim := hc1.continuous.continuousAt.tendsto.comp h_a_nhds
      have hg_at := hLip₂.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds hun_R)
      have hg_a_lim := hg_at.tendsto.comp h_a_nhds
      have hg_b_lim := hg_at.tendsto.comp h_b_nhds
      have hlo (k : ℕ) : h (p k).1 - g₂ (p k).1 ≤ (f₁ (p k).1).toReal := by
        have h1 := hle _ (hr₀U (hcb_r₀ (hpS k).1.2)).1
        rw [← EReal.coe_toReal (hp_top k) (hp_bot k), ← EReal.coe_add,
          EReal.coe_le_coe_iff] at h1
        linarith
      have hhi (k : ℕ) : (f₁ (p k).1).toReal ≤ h (p k).1 - g₂ (p k).2 := by
        have h3 := hp_real_le k
        have hquad : 0 ≤ (((k : ℝ) + 1) / 2) * ‖(p k).1 - (p k).2‖ ^ 2 +
            (1 / 2 : ℝ) * ‖(p k).1 - un‖ ^ 2 := by positivity
        dsimp [contTerm] at h3; linarith
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le
        (by simpa [hx_eq'] using hh_lim.sub hg_a_lim)
        (by simpa [hx_eq'] using hh_lim.sub hg_b_lim) hlo hhi
    let εt : ℝ := min (δ / 2) ((1 : ℝ) / ((n : ℝ) + 1) / 2)
    have hεt : 0 < εt := lt_min (half_pos hδ) (half_pos (inv_nat_pos n))
    obtain ⟨k, ⟨hk_a, hk_b⟩, hk_v⟩ := (((hlim_a.eventually (Iio_mem_nhds (half_pos hεt))).and
      (hlim_ab.eventually (Iio_mem_nhds (half_pos hεt)))).and
      (hval_a_lim.eventually (Metric.ball_mem_nhds (f₁ un).toReal (inv_nat_pos n)))).exists
    let a := (p k).1; let b := (p k).2
    have ha_lt : ‖a - un‖ < εt := hk_a.trans (half_lt_self hεt)
    have hb_lt : ‖b - un‖ < εt := (norm_sub_le_norm_sub_add_norm_sub b a un).trans_lt
      (by rw [norm_sub_rev b a]; linarith [add_halves εt])
    have ha_ball : a ∈ Metric.ball un δ := Metric.mem_ball.2 <| by
      rw [dist_eq_norm]; exact ha_lt.trans_le ((min_le_left _ _).trans (half_le_self hδ.le))
    have hb_ball : b ∈ Metric.ball un δ := Metric.mem_ball.2 <| by
      rw [dist_eq_norm]; exact hb_lt.trans_le ((min_le_left _ _).trans (half_le_self hδ.le))
    let v₂ : H := ((k : ℝ) + 1) • (a - b)
    let v₁ : H := gradient h a - v₂ - (a - un)
    have hεt_le : εt ≤ (1 : ℝ) / ((n : ℝ) + 1) :=
      (min_le_right _ _).trans (half_le_self (inv_nat_pos n).le)
    refine ⟨a, b, v₁, v₂, by rw [dist_eq_norm]; exact ha_lt.trans_le hεt_le, ?_, hk_v, ?_, ?_, ?_⟩
    · let ψ₁ : H → ℝ := fun z ↦
        -h z + (((k : ℝ) + 1) / 2) * ‖z - b‖ ^ 2 + (1 / 2 : ℝ) * ‖z - un‖ ^ 2
      have hdh := (hasGradientAt_iff_hasFDerivAt.1
        (hc1.differentiable one_ne_zero a).hasGradientAt).congr_fderiv (by rw [toDual_eq_innerSL])
      have hdq₁ : HasFDerivAt (fun z ↦ (((k : ℝ) + 1) / 2) * ‖z - b‖ ^ 2) (innerSL ℝ v₂) a :=
        (((hasStrictFDerivAt_norm_sq (a - b)).hasFDerivAt.comp a
          ((hasFDerivAt_id a).sub_const b)).const_mul (((k : ℝ) + 1) / 2)).congr_fderiv
          (ContinuousLinearMap.ext fun w ↦ by simp [v₂]; ring)
      have hdq₂ : HasFDerivAt (fun z ↦ (1 / 2 : ℝ) * ‖z - un‖ ^ 2) (innerSL ℝ (a - un)) a :=
        (((hasStrictFDerivAt_norm_sq (a - un)).hasFDerivAt.comp a
          ((hasFDerivAt_id a).sub_const un)).const_mul (1 / 2)).congr_fderiv
          (ContinuousLinearMap.ext fun w ↦ by simp)
      have hdψ₁ : HasFDerivAt ψ₁ (innerSL ℝ (-v₁)) a :=
        ((hdh.neg.add hdq₁).add hdq₂).congr_fderiv <| ContinuousLinearMap.ext fun w ↦ by
          simp [v₁]; ring
      rw [mem_innerFrechetSubdiff_iff_exists_pos]
      refine ⟨hp_bot k, hp_top k, fun ε hε ↦ ?_⟩
      obtain ⟨r₁, hr₁, hψ₁_b⟩ := Metric.mem_nhds_iff.1
        (Filter.inter_mem (Metric.isOpen_ball.mem_nhds ha_ball) (hdψ₁.isLittleO.bound hε))
      refine ⟨r₁, hr₁, fun z hz ↦ ?_⟩
      obtain ⟨hz_δ, hz_err⟩ := hψ₁_b (Metric.mem_ball.2 (by rwa [dist_eq_norm]))
      have hz_cb : z ∈ Metric.closedBall un δ := Metric.ball_subset_closedBall hz_δ
      have hz_err' : ‖ψ₁ z - ψ₁ a - (innerSL ℝ (-v₁)) (z - a)‖ ≤ ε * ‖z - a‖ := hz_err
      rw [Real.norm_eq_abs, innerSL_apply_apply, inner_neg_left] at hz_err'
      have hz_min : Φ k (a, b) ≤ Φ k (z, b) := by
        by_cases hfz : f₁ z ≤ (α₀ : EReal)
        · have hz_S₁ : z ∈ S₁ := ⟨⟨⟨by
            have hzx := Metric.mem_closedBall.1 (hcb_rlim hz_cb)
            rw [dist_eq_norm] at hzx
            have hr_e : r_lim ≤ ε₀ / 2 := (min_le_right _ _).trans (min_le_left _ _)
            linarith, hfz⟩, hcb_rlim hz_cb⟩, hz_cb⟩
          exact isMinOn_iff.1 (hp_min k) (z, b) ⟨hz_S₁, (hpS k).2⟩
        · push Not at hfz
          have hz_big : 0 ≤ contTerm k (z, b) + (f₁ xBar).toReal + ε₀ := by
            have hh_bd : |h z - h un| < ε₀ / 8 := by
              simpa [Real.dist_eq] using Metric.mem_ball.1 (hr₀U (hcb_r₀ hz_cb)).2.2
            have hg_bd : |g₂ b - g₂ un| < ε₀ / 8 := by
              simpa [Real.dist_eq] using Metric.mem_ball.1 (hr_gball (hcb_rg (hpS k).2))
            have hquad : 0 ≤ (((k : ℝ) + 1) / 2) * ‖z - b‖ ^ 2 + (1 / 2 : ℝ) * ‖z - un‖ ^ 2 :=
              by positivity
            dsimp [contTerm, b] at hquad ⊢
            linarith [(abs_lt.1 hh_bd).2, (abs_lt.1 hg_bd).1, (abs_lt.1 hun_val).2]
          refine (hp_val k).trans ?_
          dsimp [Φ]
          have hfz' : (α₀ : EReal) ≤ f₁ z := hfz.le
          have hsum := add_le_add_left hfz' (contTerm k (z, b) : EReal)
          rw [add_comm] at hsum
          refine le_trans ?_ hsum
          rw [← EReal.coe_add, ← EReal.coe_zero, EReal.coe_le_coe_iff]
          dsimp [α₀]; linarith
      cases hfz : f₁ z with
      | bot =>
        have hlt : (((f₁ xBar).toReal - 1 : ℝ) : EReal) < f₁ z :=
          hball_bot (Metric.mem_ball.2 ((Metric.mem_closedBall.1 (hcb_rlim hz_cb)).trans_lt
            ((min_le_left _ _).trans_lt (half_lt_self hr_bot))))
        rw [hfz] at hlt
        exact False.elim ((EReal.bot_lt_coe _).not_ge hlt.le)
      | top => exact le_top
      | coe s =>
        rw [EReal.coe_le_coe_iff]
        dsimp [Φ, a, b] at hz_min
        rw [hfz, ← EReal.coe_toReal (hp_top k) (hp_bot k), ← EReal.coe_add, ← EReal.coe_add,
          EReal.coe_le_coe_iff] at hz_min
        dsimp [contTerm] at hz_min
        dsimp [ψ₁] at hz_err'
        linarith [(abs_le.1 hz_err').2]
    · refine innerFrechetSubdiff_of_quad_support (c := ((k : ℝ) + 1) / 2) (by positivity) ?_
      filter_upwards [Metric.isOpen_ball.mem_nhds hb_ball] with y hy
      have hmin_y := isMinOn_iff.1 (hp_min k) (a, y) ⟨(hpS k).1, Metric.ball_subset_closedBall hy⟩
      dsimp [Φ, a, b] at hmin_y
      rw [← EReal.coe_toReal (hp_top k) (hp_bot k), ← EReal.coe_add, ← EReal.coe_add,
        EReal.coe_le_coe_iff] at hmin_y
      dsimp [contTerm] at hmin_y
      have h1 := norm_sub_sq_real (a - b) (y - b)
      rw [show (a - b) - (y - b) = a - y by abel] at h1
      have hsq : ‖a - b‖ ^ 2 - ‖a - y‖ ^ 2 = 2 * ⟪a - b, y - b⟫_ℝ - ‖y - b‖ ^ 2 := by linarith
      have h2 : (((k : ℝ) + 1) / 2) * (‖a - b‖ ^ 2 - ‖a - y‖ ^ 2) =
          ⟪v₂, y - b⟫_ℝ - (((k : ℝ) + 1) / 2) * ‖y - b‖ ^ 2 := by
        rw [hsq, real_inner_smul_left]; ring
      linarith
    · have hgd : dist (gradient h a) (gradient h un) < (1 : ℝ) / ((n : ℝ) + 1) / 2 :=
        Metric.mem_ball.1 (hr₀U (hcb_r₀ (Metric.ball_subset_closedBall ha_ball))).2.1
      rw [hgrad_un, dist_eq_norm] at hgd
      rw [dist_eq_norm, show v₁ + v₂ - dn = (gradient h a - dn) - (a - un) by dsimp [v₁]; abel]
      linarith [norm_sub_le (gradient h a - dn) (a - un), add_halves ((1 : ℝ) / ((n : ℝ) + 1)),
        show εt ≤ (1 : ℝ) / ((n : ℝ) + 1) / 2 from min_le_right _ _]
    · rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      have h1 := mul_le_mul_of_nonneg_left (hab_le k) (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1)
      rwa [show ((k : ℝ) + 1) * (2 * (K₂ : ℝ) * ((1 : ℝ) / ((k : ℝ) + 1))) = 2 * (K₂ : ℝ) by
        field_simp [show (k : ℝ) + 1 ≠ 0 by positivity]] at h1
  choose a b v₁ v₂ ha_u hv₁ ha_val hv₂ hsum_d hv₂_bd using hstep
  exact ⟨K₂, N, a, b, v₁, v₂, ha_u, hv₁, ha_val, hv₂, hsum_d, hv₂_bd⟩

/-- Horizon subdifferential invariance under locally Lipschitz perturbation (Hilbert primal form):
if `IsLocallyLowerSemicontinuousAt f₁ xBar` and `IsLocallyLipschitzAt g₂ xBar`, then
`innerHorizonSubdiff (fun z ↦ f₁ z + (g₂ z : EReal)) xBar ⊆ innerHorizonSubdiff f₁ xBar`. -/
theorem innerHorizonSubdiff_add_coe_subset_of_isLocallyLowerSemicontinuousAt
    {f₁ : H → EReal} {g₂ : H → ℝ} {xBar : H}
    (hf₁ : IsLocallyLowerSemicontinuousAt f₁ xBar) (hg₂ : IsLocallyLipschitzAt g₂ xBar) :
    innerHorizonSubdiff (fun z ↦ f₁ z + (g₂ z : EReal)) xBar ⊆ innerHorizonSubdiff f₁ xBar := by
  intro g hg
  rw [mem_innerHorizonSubdiff_iff_exists_seq] at hg ⊢
  rcases hg with ⟨_, _, u, d, t, ht_pos, ht0, hmem, hu, hval_sum, htd⟩
  obtain ⟨K₂, N, a, b, v₁, v₂, ha_u, hv₁, ha_val, hv₂, hsum_d, hv₂_bd⟩ :=
    exists_decouple_add_coe_seq hf₁ hg₂ hmem hu hval_sum
  have hf_fin : ∀ n, f₁ (u n) ≠ ⊥ ∧ f₁ (u n) ≠ ⊤ := fun n ↦
    ⟨fun h ↦ (hmem n).1 (by simp [h]), fun h ↦ (hmem n).2.1 (by simp [h])⟩
  have hval₁ : Tendsto (fun n ↦ (f₁ (u n)).toReal) atTop (𝓝 (f₁ xBar).toReal) := by
    have hsum_x : (f₁ xBar + (g₂ xBar : EReal)).toReal = (f₁ xBar).toReal + g₂ xBar := by
      conv_lhs => rw [← EReal.coe_toReal hf₁.ne_top hf₁.ne_bot, ← EReal.coe_add, EReal.toReal_coe]
    have hsum_n (n : ℕ) : (f₁ (u n) + (g₂ (u n) : EReal)).toReal =
        (f₁ (u n)).toReal + g₂ (u n) := by
      conv_lhs =>
        rw [← EReal.coe_toReal (hf_fin n).2 (hf_fin n).1, ← EReal.coe_add, EReal.toReal_coe]
    have hg_cont_at : ContinuousAt g₂ xBar :=
      (locallyLipschitzAt_iff_isLocallyLipschitzAt.2 hg₂).continuousAt
    have hsub := hval_sum.sub (hg_cont_at.tendsto.comp hu)
    rw [hsum_x, add_sub_cancel_right] at hsub
    exact hsub.congr fun n ↦ by
      change (f₁ (u n) + (g₂ (u n) : EReal)).toReal - g₂ (u n) = (f₁ (u n)).toReal
      rw [hsum_n n, add_sub_cancel_right]
  have ha_lim := tendsto_of_dist_lt_one_div ha_u (hu.comp (tendsto_add_atTop_nat N))
  have ha_val_lim := tendsto_of_dist_lt_one_div ha_val (hval₁.comp (tendsto_add_atTop_nat N))
  have ht_sub : Tendsto (fun n ↦ t (n + N)) atTop (𝓝 0) := ht0.comp (tendsto_add_atTop_nat N)
  have htd_sub : Tendsto (fun n ↦ t (n + N) • d (n + N)) atTop (𝓝 g) :=
    htd.comp (tendsto_add_atTop_nat N)
  have htv2_lim : Tendsto (fun n ↦ t (n + N) • v₂ n) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (by simpa [zero_mul] using ht_sub.mul_const (2 * (K₂ : ℝ)))
    rw [norm_smul, Real.norm_of_nonneg (ht_pos _).le]
    exact mul_le_mul_of_nonneg_left (hv₂_bd n) (ht_pos _).le
  have hdiff_lim : Tendsto (fun n ↦ t (n + N) • (v₁ n + v₂ n - d (n + N))) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (by simpa [mul_zero] using ht_sub.mul tendsto_inv_nat)
    rw [norm_smul, Real.norm_of_nonneg (ht_pos _).le, ← dist_eq_norm]
    have hd_le : dist (v₁ n + v₂ n) (d (n + N)) ≤ (1 : ℝ) / ((n : ℝ) + 1) := (hsum_d n).le
    rw [one_div] at hd_le
    exact mul_le_mul_of_nonneg_left hd_le (ht_pos _).le
  have htv1_lim : Tendsto (fun n ↦ t (n + N) • v₁ n) atTop (𝓝 g) := by
    have h1 := (htd_sub.add hdiff_lim).sub htv2_lim
    rw [add_zero, sub_zero] at h1
    exact h1.congr fun n ↦ by simp only [smul_add, smul_sub]; abel
  exact ⟨hf₁.ne_bot, hf₁.ne_top, a, v₁, fun n ↦ t (n + N), fun n ↦ ht_pos (n + N),
    ht_sub, hv₁, ha_lim, ha_val_lim, htv1_lim⟩

/-- Horizon subdifferential inclusion under locally Lipschitz perturbation (dual form). -/
theorem horizonSubdiff_add_coe_subset_of_isLocallyLowerSemicontinuousAt
    {f₁ : H → EReal} {g₂ : H → ℝ} {xBar : H}
    (hf₁ : IsLocallyLowerSemicontinuousAt f₁ xBar) (hg₂ : IsLocallyLipschitzAt g₂ xBar) :
    horizonSubdiff (fun z ↦ f₁ z + (g₂ z : EReal)) xBar ⊆ horizonSubdiff f₁ xBar := by
  intro ξ hξ
  let v := (InnerProductSpace.toDual ℝ H).symm ξ
  have hv : v ∈ innerHorizonSubdiff (fun z ↦ f₁ z + (g₂ z : EReal)) xBar := by
    simpa [v, mem_innerHorizonSubdiff_iff, innerSL_toDual_symm] using hξ
  have hv' := innerHorizonSubdiff_add_coe_subset_of_isLocallyLowerSemicontinuousAt hf₁ hg₂ hv
  simpa [v, mem_innerHorizonSubdiff_iff, innerSL_toDual_symm] using hv'

/-- Exact horizon subdifferential invariance under locally Lipschitz perturbation (dual form). -/
theorem horizonSubdiff_add_coe_eq_of_isLocallyLowerSemicontinuousAt
    {f₁ : H → EReal} {g₂ : H → ℝ} {xBar : H}
    (hf₁ : IsLocallyLowerSemicontinuousAt f₁ xBar) (hg₂ : IsLocallyLipschitzAt g₂ xBar) :
    horizonSubdiff (fun z ↦ f₁ z + (g₂ z : EReal)) xBar = horizonSubdiff f₁ xBar := by
  refine Subset.antisymm
    (horizonSubdiff_add_coe_subset_of_isLocallyLowerSemicontinuousAt hf₁ hg₂) ?_
  have hsub := horizonSubdiff_add_coe_subset_of_isLocallyLowerSemicontinuousAt
    (hf₁.add_coe hg₂) hg₂.neg
  refine Subset.trans ?_ hsub
  convert Subset.rfl using 2
  ext z
  cases f₁ z with
  | bot => simp
  | top => simp
  | coe r => simp only [Pi.neg_apply, ← EReal.coe_add, add_neg_cancel_right]

/-- Exact horizon subdifferential invariance under locally Lipschitz perturbation (Hilbert primal
form). -/
theorem innerHorizonSubdiff_add_coe_eq_of_isLocallyLowerSemicontinuousAt
    {f₁ : H → EReal} {g₂ : H → ℝ} {xBar : H}
    (hf₁ : IsLocallyLowerSemicontinuousAt f₁ xBar) (hg₂ : IsLocallyLipschitzAt g₂ xBar) :
    innerHorizonSubdiff (fun z ↦ f₁ z + (g₂ z : EReal)) xBar = innerHorizonSubdiff f₁ xBar := by
  ext v
  simp only [mem_innerHorizonSubdiff_iff,
    horizonSubdiff_add_coe_eq_of_isLocallyLowerSemicontinuousAt hf₁ hg₂]

/-- Smooth perturbation preserves subdifferential regularity of locally lower semicontinuous
extended-real functions on finite-dimensional Hilbert spaces. -/
theorem IsEpiSubdiffRegularAt.add_of_hasStrictFDerivAt {φ : H → EReal} {g : H → ℝ}
    {g' : H →L[ℝ] ℝ} {x : H} (hφ_lsc : IsLocallyLowerSemicontinuousAt φ x)
    (hφ_reg : IsEpiSubdiffRegularAt φ x) (hg : HasStrictFDerivAt g g' x) :
    IsEpiSubdiffRegularAt (fun z ↦ φ z + (g z : EReal)) x := by
  have hg_lip : IsLocallyLipschitzAt g x := isLocallyLipschitzAt_of_hasStrictFDerivAt hg
  have hsum_lsc := hφ_lsc.add_coe hg_lip
  rw [isEpiSubdiffRegularAt_iff_limitingSubdiff_eq_and_horizon hsum_lsc]
  refine ⟨Subset.antisymm ?_ (frechetSubdiff_subset_limitingSubdiff _ _), ?_⟩
  · intro ξ hξ
    obtain ⟨ξ₁, hξ₁, ξ₂, hξ₂, hsum⟩ :=
      limitingSubdiff_add_coe_subset_of_isLocallyLowerSemicontinuousAt hφ_lsc hg_lip hξ
    have hξ₂_eq : ξ₂ = g' := by
      have hc := (clarkeSubdiff_eq_convexHull_limitingSubdiff hg_lip).symm ▸
        subset_convexHull ℝ _ hξ₂
      rwa [hg.clarkeSubdiff_eq_singleton, mem_singleton_iff] at hc
    subst hξ₂_eq
    rw [hφ_reg.limitingSubdiff_eq_frechetSubdiff] at hξ₁
    rw [← hsum, mem_frechetSubdiff_add_coe_iff_of_hasFDerivAt hg.hasFDerivAt]
    simpa [add_sub_cancel_right] using hξ₁
  · intro ξ hξ
    rw [horizonSubdiff_add_coe_eq_of_isLocallyLowerSemicontinuousAt hφ_lsc hg_lip] at hξ
    have hN :=
      (isEpiSubdiffRegularAt_iff_limitingSubdiff_eq_and_horizon hφ_lsc).1 hφ_reg |>.2 ξ hξ
    rw [mem_frechetNormalCone_iff_exists_pos] at hN ⊢
    obtain ⟨K, _, U, hU, hlip⟩ := hg_lip
    obtain ⟨R, hR, hRball⟩ := Metric.mem_nhds_iff.1 hU
    have htoReal : (φ x + (g x : EReal)).toReal = (φ x).toReal + g x := by
      conv_lhs => rw [← EReal.coe_toReal hφ_lsc.ne_top hφ_lsc.ne_bot, ← EReal.coe_add,
        EReal.toReal_coe]
    have hmem_epi : (x, (φ x + (g x : EReal)).toReal) ∈
        epigraph (fun z ↦ φ z + (g z : EReal)) := by
      rw [mem_epigraph_iff]
      dsimp only
      rw [htoReal]
      conv_lhs => rw [← EReal.coe_toReal hφ_lsc.ne_top hφ_lsc.ne_bot, ← EReal.coe_add]
    refine ⟨hmem_epi, fun ε hε ↦ ?_⟩
    let M : ℝ := 1 + |K|
    have hM : 0 < M := by positivity
    obtain ⟨δ, hδ, hball⟩ := hN.2 (ε / M) (div_pos hε hM)
    refine ⟨min (δ / M) R, lt_min (div_pos hδ hM) hR, fun p hp hpnorm ↦ ?_⟩
    rw [htoReal] at hpnorm ⊢
    have hp1_norm : ‖p.1 - x‖ < R :=
      (norm_fst_le (p - (x, (φ x).toReal + g x))).trans_lt (hpnorm.trans_le (min_le_right _ _))
    have hg_diff : |g p.1 - g x| ≤ |K| * ‖p.1 - x‖ := by
      have h1 := hlip p.1 (hRball (Metric.mem_ball.2 (by rwa [dist_eq_norm])))
        x (hRball (Metric.mem_ball_self hR))
      exact h1.trans (mul_le_mul_of_nonneg_right (le_abs_self K) (norm_nonneg _))
    have hq_epi : (p.1, p.2 - g p.1) ∈ epigraph φ := by
      rw [mem_epigraph_iff] at hp ⊢
      cases hfp : φ p.1 with
      | bot => exact bot_le
      | top =>
        rw [hfp, EReal.top_add_coe] at hp
        exact False.elim (EReal.coe_ne_top _ (top_le_iff.1 hp))
      | coe s =>
        rw [hfp, ← EReal.coe_add, EReal.coe_le_coe_iff] at hp
        rw [EReal.coe_le_coe_iff]; linarith
    have hq_norm : ‖(p.1, p.2 - g p.1) - (x, (φ x).toReal)‖ ≤
        M * ‖p - (x, (φ x).toReal + g x)‖ := by
      have hfst : ‖p.1 - x‖ ≤ ‖p - (x, (φ x).toReal + g x)‖ :=
        norm_fst_le (p - (x, (φ x).toReal + g x))
      have hsnd : |p.2 - ((φ x).toReal + g x)| ≤ ‖p - (x, (φ x).toReal + g x)‖ :=
        norm_snd_le (p - (x, (φ x).toReal + g x))
      have h1M : (1 : ℝ) ≤ M := by dsimp only [M]; linarith [abs_nonneg K]
      rw [Prod.norm_def]
      refine max_le (hfst.trans (le_mul_of_one_le_left (norm_nonneg _) h1M)) ?_
      calc ‖(p.2 - g p.1) - (φ x).toReal‖
          = |(p.2 - ((φ x).toReal + g x)) - (g p.1 - g x)| := by rw [Real.norm_eq_abs]; ring_nf
        _ ≤ |p.2 - ((φ x).toReal + g x)| + |g p.1 - g x| := abs_sub _ _
        _ ≤ ‖p - (x, (φ x).toReal + g x)‖ + |K| * ‖p.1 - x‖ := add_le_add hsnd hg_diff
        _ ≤ ‖p - (x, (φ x).toReal + g x)‖ + |K| * ‖p - (x, (φ x).toReal + g x)‖ :=
            add_le_add le_rfl (mul_le_mul_of_nonneg_left hfst (abs_nonneg K))
        _ = M * ‖p - (x, (φ x).toReal + g x)‖ := by dsimp only [M]; ring
    have hq_lt : ‖(p.1, p.2 - g p.1) - (x, (φ x).toReal)‖ < δ :=
      hq_norm.trans_lt (by
        have h1 : ‖p - (x, (φ x).toReal + g x)‖ < δ / M := hpnorm.trans_le (min_le_left _ _)
        rwa [lt_div_iff₀ hM, mul_comm] at h1)
    have hineq' := hball (p.1, p.2 - g p.1) hq_epi hq_lt
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', Prod.fst_sub]
      at hineq' ⊢
    exact hineq'.trans (calc
      (ε / M) * ‖(p.1, p.2 - g p.1) - (x, (φ x).toReal)‖
          ≤ (ε / M) * (M * ‖p - (x, (φ x).toReal + g x)‖) :=
            mul_le_mul_of_nonneg_left hq_norm (div_pos hε hM).le
      _ = ε * ‖p - (x, (φ x).toReal + g x)‖ := by field_simp)

/-- Exact smooth-perturbation sum rule for `innerLimitingSubdiff` in finite-dimensional real
Hilbert spaces: if `f₀ : H → ℝ` is `C¹` at `x`, then
`innerLimitingSubdiff (fun z ↦ φ z + f₀ z) x = innerLimitingSubdiff φ x + {gradient f₀ x}`. -/
theorem innerLimitingSubdiff_add_coe_eq_of_contDiffAt {φ : H → EReal} {f₀ : H → ℝ} {x : H}
    (hf₀ : ContDiffAt ℝ 1 f₀ x) :
    innerLimitingSubdiff (fun z ↦ φ z + (f₀ z : EReal)) x =
      innerLimitingSubdiff φ x + {gradient f₀ x} := by
  have hgrad : HasFDerivAt f₀ (innerSL ℝ (gradient f₀ x)) x := by
    have hg := hasGradientAt_iff_hasFDerivAt.1 (hf₀.differentiableAt one_ne_zero).hasGradientAt
    rwa [toDual_eq_innerSL] at hg
  ext v
  rw [mem_innerLimitingSubdiff_iff, mem_limitingSubdiff_add_coe_iff_of_contDiffAt hf₀, hgrad.fderiv]
  simp only [Set.mem_add, Set.mem_singleton_iff]
  refine ⟨fun h ↦ ⟨v - gradient f₀ x, ?_, gradient f₀ x, rfl, sub_add_cancel v (gradient f₀ x)⟩,
    fun ⟨u, hu, g₀, hg₀, huv⟩ ↦ ?_⟩
  · rwa [mem_innerLimitingSubdiff_iff, map_sub]
  · rw [← huv, hg₀]
    change innerSL ℝ (u + gradient f₀ x) - innerSL ℝ (gradient f₀ x) ∈ limitingSubdiff φ x
    rwa [map_add, add_sub_cancel_right]

/-- Exact smooth-perturbation sum rule for `innerLimitingSubdiff` when `f₀` is locally
differentiable near `x` with continuous Fréchet derivative at `x`. -/
theorem innerLimitingSubdiff_add_coe_eq_of_continuousAt_fderiv {φ : H → EReal} {f₀ : H → ℝ}
    {x : H} (hdiff : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f₀ y)
    (hcont : ContinuousAt (fderiv ℝ f₀) x) :
    innerLimitingSubdiff (fun z ↦ φ z + (f₀ z : EReal)) x =
      innerLimitingSubdiff φ x + {gradient f₀ x} := by
  have hgrad : HasFDerivAt f₀ (innerSL ℝ (gradient f₀ x)) x := by
    have hg := hasGradientAt_iff_hasFDerivAt.1 hdiff.self_of_nhds.hasGradientAt
    rwa [toDual_eq_innerSL] at hg
  ext v
  rw [mem_innerLimitingSubdiff_iff,
    mem_limitingSubdiff_add_coe_iff_of_continuousAt_fderiv hdiff hcont, hgrad.fderiv]
  simp only [Set.mem_add, Set.mem_singleton_iff]
  refine ⟨fun h ↦ ⟨v - gradient f₀ x, ?_, gradient f₀ x, rfl, sub_add_cancel v (gradient f₀ x)⟩,
    fun ⟨u, hu, g₀, hg₀, huv⟩ ↦ ?_⟩
  · rwa [mem_innerLimitingSubdiff_iff, map_sub]
  · rw [← huv, hg₀]
    change innerSL ℝ (u + gradient f₀ x) - innerSL ℝ (gradient f₀ x) ∈ limitingSubdiff φ x
    rwa [map_add, add_sub_cancel_right]

end FiniteDimHilbert

end VariationalAnalysis
