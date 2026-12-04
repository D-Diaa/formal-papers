/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.VariationalAnalysis.LimitingSumRule

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Horizon-Qualified Binary Extended-Real Limiting Sum Rule

Finite-dimensional Mordukhovich limiting subdifferential sum rule for pairs of locally lower
semicontinuous extended-real functionals under the singular/horizon qualification condition
`∂^∞ f₁(xBar) ∩ (-∂^∞ f₂(xBar)) = {0}` (Mordukhovich 2018 Theorem 2.19), together with a
non-Lipschitz counterexample illustrating necessity of the horizon qualification.

## Main declarations

- `VariationalAnalysis.innerLimitingSubdiff_add_subset_of_innerHorizonSubdiff`: horizon-qualified
  binary extended-real limiting subdifferential sum rule in finite-dimensional real Hilbert spaces.
- `VariationalAnalysis.not_innerLimitingSubdiff_add_subset_without_horizon_qual`: sharpness witness
  showing failure of the sum rule without horizon qualification.
-/

@[expose] public section

open Filter Metric Set
open scoped Topology ENNReal NNReal Pointwise InnerProductSpace

namespace VariationalAnalysis

/-! ### Private Helpers -/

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

private lemma lsc_closed_sublevel_compact {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] {f : H → EReal} {x : H}
    (hf : IsLocallyLowerSemicontinuousAt f x) :
    ∃ r > (0 : ℝ),
      (∀ z ∈ Metric.closedBall x r, (((f x).toReal - 1 : ℝ) : EReal) ≤ f z) ∧
      IsCompact ({v : H | ‖v - x‖ ≤ r ∧ f v ≤ (((f x).toReal + r : ℝ) : EReal)}) ∧
      LowerSemicontinuousOn f {v : H | ‖v - x‖ ≤ r ∧ f v ≤ (((f x).toReal + r : ℝ) : EReal)} := by
  obtain ⟨hbot, htop, ε₀, hε₀, hcl⟩ := isLocallyLowerSemicontinuousAt_iff.1 hf
  have hlow_lt : (((f x).toReal - 1 : ℝ) : EReal) < f x := by
    conv_rhs => rw [← EReal.coe_toReal htop hbot]
    exact EReal.coe_lt_coe_iff.2 (by linarith)
  obtain ⟨r_bot, hr_bot, hball_bot⟩ :=
    Metric.mem_nhds_iff.1 (hf.lowerSemicontinuousAt _ hlow_lt)
  let r : ℝ := min (ε₀ / 2) (r_bot / 2)
  have hr : 0 < r := lt_min (half_pos hε₀) (half_pos hr_bot)
  have hr_le : r ≤ ε₀ := (min_le_left _ _).trans (half_le_self hε₀.le)
  let K : Set H := {v : H | ‖v - x‖ ≤ r ∧ f v ≤ (((f x).toReal + r : ℝ) : EReal)}
  have hbot_bd :
      ∀ v ∈ Metric.closedBall x r, (((f x).toReal - 1 : ℝ) : EReal) ≤ f v := fun v hv ↦ by
    have hv_lt : ‖v - x‖ < r_bot := by
      have hv1 : ‖v - x‖ ≤ r := by simpa [Metric.mem_closedBall, dist_eq_norm] using hv
      exact hv1.trans_lt ((min_le_right _ _).trans_lt (half_lt_self hr_bot))
    exact (hball_bot (Metric.mem_ball.2 (by rwa [dist_eq_norm]))).le
  have hbotK : ∀ v ∈ K, f v ≠ ⊥ := fun v hv hvb ↦ by
    have h1 := hbot_bd v (by simpa [Metric.mem_closedBall, dist_eq_norm] using hv.1)
    rw [hvb] at h1
    exact (EReal.bot_lt_coe _).not_ge h1
  have hcl_gen : ∀ α : ℝ, α ≤ (f x).toReal + r →
      IsClosed {v : H | ‖v - x‖ ≤ r ∧ f v ≤ (α : EReal)} := fun α hα ↦ by
    have heq : {v : H | ‖v - x‖ ≤ r ∧ f v ≤ (α : EReal)} =
        {v : H | ‖v - x‖ ≤ ε₀ ∧ f v ≤ (α : EReal)} ∩ Metric.closedBall x r := by
      ext v
      simp only [mem_ofPred_eq, mem_inter_iff, Metric.mem_closedBall, dist_eq_norm]
      exact ⟨fun ⟨hvr, hfv⟩ ↦ ⟨⟨hvr.trans hr_le, hfv⟩, hvr⟩,
        fun ⟨⟨_, hfv⟩, hvr⟩ ↦ ⟨hvr, hfv⟩⟩
    rw [heq]
    exact (hcl α (by linarith)).inter Metric.isClosed_closedBall
  have hK_cpt : IsCompact K := (isCompact_closedBall x r).of_isClosed_subset
    (hcl_gen ((f x).toReal + r) le_rfl) fun v hv ↦ by
      simpa [Metric.mem_closedBall, dist_eq_norm] using hv.1
  have hK_lsc : LowerSemicontinuousOn f K := fun v hv a ha ↦ by
    change a < f v at ha
    cases a using EReal.rec with
    | bot =>
      rw [eventually_nhdsWithin_iff]
      exact Eventually.of_forall fun y hy ↦ bot_lt_iff_ne_bot.2 (hbotK y hy)
    | top => exact False.elim (not_top_lt ha)
    | coe a₀ =>
      by_cases ha₀ : a₀ ≤ (f x).toReal + r
      · have hnot : v ∉ {w : H | ‖w - x‖ ≤ r ∧ f w ≤ (a₀ : EReal)} := fun hw ↦ ha.not_ge hw.2
        rw [eventually_nhdsWithin_iff]
        filter_upwards [(hcl_gen a₀ ha₀).isOpen_compl.mem_nhds hnot] with y hy hyK
        exact not_le.1 fun hle ↦ hy ⟨hyK.1, hle⟩
      · exact False.elim (ha.not_ge (hv.2.trans (EReal.coe_le_coe_iff.2 (le_of_not_ge ha₀))))
  exact ⟨r, hr, hbot_bd, hK_cpt, hK_lsc⟩

private lemma lsc_add_coe_on {α : Type*} [TopologicalSpace α] {s : Set α}
    {f : α → EReal} {g : α → ℝ} (hf : LowerSemicontinuousOn f s)
    (hf_bot : ∀ x ∈ s, f x ≠ ⊥) (hg : ContinuousOn g s) :
    LowerSemicontinuousOn (fun x ↦ f x + (g x : EReal)) s := fun x hx a ha ↦ by
  change a < f x + (g x : EReal) at ha
  have hfx_bot := hf_bot x hx
  rcases eq_or_ne (f x) ⊤ with htop | hntop
  · cases a using EReal.rec with
    | bot =>
      filter_upwards [self_mem_nhdsWithin] with y hy
      change (⊥ : EReal) < f y + (g y : EReal)
      cases hfy : f y with
      | bot => exact False.elim (hf_bot y hy hfy)
      | top => rw [EReal.top_add_coe]; exact bot_lt_iff_ne_bot.2 top_ne_bot
      | coe r => rw [← EReal.coe_add]; exact EReal.bot_lt_coe _
    | top => rw [htop, EReal.top_add_coe] at ha; exact False.elim (lt_irrefl _ ha)
    | coe a₀ =>
      let M : ℝ := a₀ + 1 - g x
      have hM : (M : EReal) < f x := by rw [htop]; exact EReal.coe_lt_top M
      filter_upwards [hf x hx (M : EReal) hM,
        hg x hx (Ioi_mem_nhds (sub_lt_self (g x) zero_lt_one))] with y hyf hyg
      change (a₀ : EReal) < f y + (g y : EReal)
      cases hfy : f y with
      | bot => rw [hfy] at hyf; exact False.elim ((EReal.bot_lt_coe M).not_ge hyf.le)
      | top => rw [EReal.top_add_coe]; exact EReal.coe_lt_top a₀
      | coe r =>
        have hyf' : M < r := EReal.coe_lt_coe_iff.1 (by rwa [hfy] at hyf)
        rw [← EReal.coe_add, EReal.coe_lt_coe_iff]
        have hg_lt : g x - 1 < g y := hyg
        dsimp [M] at hyf'; linarith
  · have hfx_eq : f x = ((f x).toReal : EReal) := (EReal.coe_toReal hntop hfx_bot).symm
    obtain ⟨b, hab, hb⟩ : ∃ b : ℝ, a < (b : EReal) ∧ b < (f x).toReal + g x := by
      cases a using EReal.rec with
      | bot => exact ⟨(f x).toReal + g x - 1, EReal.bot_lt_coe _, by linarith⟩
      | top => rw [hfx_eq, ← EReal.coe_add] at ha; exact False.elim (not_top_lt ha)
      | coe a₀ =>
        rw [hfx_eq, ← EReal.coe_add, EReal.coe_lt_coe_iff] at ha
        exact ⟨(a₀ + ((f x).toReal + g x)) / 2, EReal.coe_lt_coe_iff.2 (by linarith), by linarith⟩
    let τ : ℝ := ((f x).toReal + g x - b) / 2
    have hτ : 0 < τ := by dsimp [τ]; linarith
    have hf_lt : (((f x).toReal - τ : ℝ) : EReal) < f x := by
      conv_rhs => rw [hfx_eq]
      rw [EReal.coe_lt_coe_iff]; linarith
    filter_upwards [hf x hx _ hf_lt,
      hg x hx (Ioi_mem_nhds (sub_lt_self (g x) hτ))] with y hyf hyg
    change a < f y + (g y : EReal)
    cases hfy : f y with
    | bot => rw [hfy] at hyf; exact False.elim ((EReal.bot_lt_coe _).not_ge hyf.le)
    | top => rw [EReal.top_add_coe]; exact hab.trans (EReal.coe_lt_top b)
    | coe r =>
      have hyf' : (f x).toReal - τ < r := EReal.coe_lt_coe_iff.1 (by rwa [hfy] at hyf)
      have hg_lt : g x - τ < g y := hyg
      exact hab.trans (EReal.coe_lt_coe_iff.2 (by dsimp [τ] at *; linarith))

private lemma ereal_coe_lt_add {a b : ℝ} {x y : EReal} (hx : (a : EReal) < x)
    (hy : (b : EReal) < y) (hx_bot : x ≠ ⊥) (hy_bot : y ≠ ⊥) :
    ((a + b : ℝ) : EReal) < x + y := by
  cases x with
  | bot => exact False.elim (hx_bot rfl)
  | top => rw [EReal.top_add_of_ne_bot hy_bot]; exact EReal.coe_lt_top _
  | coe r =>
    cases y with
    | bot => exact False.elim (hy_bot rfl)
    | top => rw [EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]; exact EReal.coe_lt_top _
    | coe s =>
      rw [EReal.coe_lt_coe_iff] at hx hy; rw [← EReal.coe_add, EReal.coe_lt_coe_iff]; linarith

private lemma lsc_add_on {α : Type*} [TopologicalSpace α] {s : Set α}
    {f₁ f₂ : α → EReal} (hf₁ : LowerSemicontinuousOn f₁ s) (hf₂ : LowerSemicontinuousOn f₂ s)
    (hf₁_bot : ∀ x ∈ s, f₁ x ≠ ⊥) (hf₂_bot : ∀ x ∈ s, f₂ x ≠ ⊥) :
    LowerSemicontinuousOn (fun x ↦ f₁ x + f₂ x) s := fun x hx a ha ↦ by
  change a < f₁ x + f₂ x at ha
  have hbot₁ := hf₁_bot x hx
  have hbot₂ := hf₂_bot x hx
  cases a using EReal.rec with
  | bot =>
    filter_upwards [self_mem_nhdsWithin] with y hy
    change (⊥ : EReal) < f₁ y + f₂ y
    rw [bot_lt_iff_ne_bot, ne_eq, EReal.add_eq_bot_iff]
    exact fun h ↦ h.elim (hf₁_bot y hy) (hf₂_bot y hy)
  | top => exact False.elim (not_top_lt ha)
  | coe a₀ =>
    rcases eq_or_ne (f₁ x) ⊤ with htop₁ | hntop₁
    · rcases eq_or_ne (f₂ x) ⊤ with htop₂ | hntop₂
      · have h1 : ((a₀ / 2 + 1 : ℝ) : EReal) < f₁ x := htop₁ ▸ EReal.coe_lt_top _
        have h2 : ((a₀ / 2 + 1 : ℝ) : EReal) < f₂ x := htop₂ ▸ EReal.coe_lt_top _
        filter_upwards [self_mem_nhdsWithin, hf₁ x hx _ h1, hf₂ x hx _ h2] with y hy hy₁ hy₂
        exact (EReal.coe_lt_coe_iff.2 (by linarith)).trans
          (ereal_coe_lt_add hy₁ hy₂ (hf₁_bot y hy) (hf₂_bot y hy))
      · have hf₂_eq : f₂ x = ((f₂ x).toReal : EReal) := (EReal.coe_toReal hntop₂ hbot₂).symm
        let M : ℝ := a₀ + 1 - ((f₂ x).toReal - 1)
        have h1 : (M : EReal) < f₁ x := htop₁ ▸ EReal.coe_lt_top _
        have h2 : (((f₂ x).toReal - 1 : ℝ) : EReal) < f₂ x := by
          conv_rhs => rw [hf₂_eq]
          exact EReal.coe_lt_coe_iff.2 (by linarith)
        filter_upwards [self_mem_nhdsWithin, hf₁ x hx _ h1, hf₂ x hx _ h2] with y hy hy₁ hy₂
        exact (EReal.coe_lt_coe_iff.2 (by dsimp [M]; linarith)).trans
          (ereal_coe_lt_add hy₁ hy₂ (hf₁_bot y hy) (hf₂_bot y hy))
    · rcases eq_or_ne (f₂ x) ⊤ with htop₂ | hntop₂
      · have hf₁_eq : f₁ x = ((f₁ x).toReal : EReal) := (EReal.coe_toReal hntop₁ hbot₁).symm
        let M : ℝ := a₀ + 1 - ((f₁ x).toReal - 1)
        have h1 : (((f₁ x).toReal - 1 : ℝ) : EReal) < f₁ x := by
          conv_rhs => rw [hf₁_eq]
          exact EReal.coe_lt_coe_iff.2 (by linarith)
        have h2 : (M : EReal) < f₂ x := htop₂ ▸ EReal.coe_lt_top _
        filter_upwards [self_mem_nhdsWithin, hf₁ x hx _ h1, hf₂ x hx _ h2] with y hy hy₁ hy₂
        exact (EReal.coe_lt_coe_iff.2 (by dsimp [M]; linarith)).trans
          (ereal_coe_lt_add hy₁ hy₂ (hf₁_bot y hy) (hf₂_bot y hy))
      · have hf₁_eq : f₁ x = ((f₁ x).toReal : EReal) := (EReal.coe_toReal hntop₁ hbot₁).symm
        have hf₂_eq : f₂ x = ((f₂ x).toReal : EReal) := (EReal.coe_toReal hntop₂ hbot₂).symm
        rw [hf₁_eq, hf₂_eq, ← EReal.coe_add, EReal.coe_lt_coe_iff] at ha
        let δ : ℝ := ((f₁ x).toReal + (f₂ x).toReal - a₀) / 2
        have hδ : 0 < δ := by dsimp [δ]; linarith
        have h1 : (((f₁ x).toReal - δ / 2 : ℝ) : EReal) < f₁ x := by
          conv_rhs => rw [hf₁_eq]
          exact EReal.coe_lt_coe_iff.2 (by linarith)
        have h2 : (((f₂ x).toReal - δ / 2 : ℝ) : EReal) < f₂ x := by
          conv_rhs => rw [hf₂_eq]
          exact EReal.coe_lt_coe_iff.2 (by linarith)
        filter_upwards [self_mem_nhdsWithin, hf₁ x hx _ h1, hf₂ x hx _ h2] with y hy hy₁ hy₂
        exact (EReal.coe_lt_coe_iff.2 (by dsimp [δ] at *; linarith)).trans
          (ereal_coe_lt_add hy₁ hy₂ (hf₁_bot y hy) (hf₂_bot y hy))

private lemma mem_innerHorizonSubdiff_of_rescaled_seq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {f : H → EReal} {xBar v : H}
    {a w : ℕ → H} {m : ℕ → ℝ}
    (hf_fin : f xBar ≠ ⊥ ∧ f xBar ≠ ⊤)
    (hm_pos : ∀ k, 0 < m k)
    (hm_top : Tendsto m atTop atTop)
    (ha : Tendsto a atTop (𝓝 xBar))
    (hval : Tendsto (fun k ↦ (f (a k)).toReal) atTop (𝓝 (f xBar).toReal))
    (hw : ∀ k, w k ∈ innerFrechetSubdiff f (a k))
    (hlim : Tendsto (fun k ↦ (m k)⁻¹ • w k) atTop (𝓝 v)) :
    v ∈ innerHorizonSubdiff f xBar := by
  rw [mem_innerHorizonSubdiff_iff]
  refine ⟨hf_fin.1, hf_fin.2, a, fun k ↦ innerSL ℝ (w k), fun k ↦ (m k)⁻¹,
    fun k ↦ inv_pos.2 (hm_pos k), tendsto_inv_atTop_zero.comp hm_top, hw, ha, hval, ?_⟩
  have heq : (fun k ↦ (m k)⁻¹ • innerSL ℝ (w k)) = fun k ↦ innerSL ℝ ((m k)⁻¹ • w k) :=
    funext fun k ↦ (map_smul (innerSL ℝ) (m k)⁻¹ (w k)).symm
  rw [heq]
  exact ((innerSL ℝ).continuous.tendsto v).comp hlim

/-! ### Horizon-Qualified Binary Sum Rule -/

section HorizonSumRule

/-- **Horizon-qualified binary extended-real Mordukhovich sum rule** (Mordukhovich 2018 Thm. 2.19,
primal Hilbert form): on a finite-dimensional real inner product space `H`, if `f₁` and `f₂` are
locally lower semicontinuous at `xBar` and satisfy the singular/horizon qualification condition
`∀ v, v ∈ innerHorizonSubdiff f₁ xBar → -v ∈ innerHorizonSubdiff f₂ xBar → v = 0`, then
`innerLimitingSubdiff (fun z ↦ f₁ z + f₂ z) xBar ⊆
  innerLimitingSubdiff f₁ xBar + innerLimitingSubdiff f₂ xBar`. -/
theorem innerLimitingSubdiff_add_subset_of_innerHorizonSubdiff {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] {f₁ f₂ : H → EReal} {xBar : H}
    (hf₁ : IsLocallyLowerSemicontinuousAt f₁ xBar)
    (hf₂ : IsLocallyLowerSemicontinuousAt f₂ xBar)
    (hqual : ∀ v : H, v ∈ innerHorizonSubdiff f₁ xBar → -v ∈ innerHorizonSubdiff f₂ xBar → v = 0) :
    innerLimitingSubdiff (fun z ↦ f₁ z + f₂ z) xBar ⊆
      innerLimitingSubdiff f₁ xBar + innerLimitingSubdiff f₂ xBar := by
  intro g hg
  have hbot₁ := hf₁.ne_bot
  have htop₁ := hf₁.ne_top
  have hbot₂ := hf₂.ne_bot
  have htop₂ := hf₂.ne_top
  have hfx₁ : f₁ xBar = ((f₁ xBar).toReal : EReal) := (EReal.coe_toReal htop₁ hbot₁).symm
  have hfx₂ : f₂ xBar = ((f₂ xBar).toReal : EReal) := (EReal.coe_toReal htop₂ hbot₂).symm
  obtain ⟨r₁, hr₁_pos, hf₁_bot_bd, hK₁_cpt, hf₁_lsc⟩ := lsc_closed_sublevel_compact hf₁
  obtain ⟨r₂, hr₂_pos, hf₂_bot_bd, hK₂_cpt, hf₂_lsc⟩ := lsc_closed_sublevel_compact hf₂
  let r₀ : ℝ := min r₁ r₂
  have hr₀ : 0 < r₀ := lt_min hr₁_pos hr₂_pos
  let K₁ : Set H := {v : H | ‖v - xBar‖ ≤ r₁ ∧ f₁ v ≤ (((f₁ xBar).toReal + r₁ : ℝ) : EReal)}
  let K₂ : Set H := {v : H | ‖v - xBar‖ ≤ r₂ ∧ f₂ v ≤ (((f₂ xBar).toReal + r₂ : ℝ) : EReal)}
  have hf₁_nbot : ∀ z ∈ Metric.closedBall xBar r₁, f₁ z ≠ ⊥ := fun z hz hzb ↦ by
    have h1 := hf₁_bot_bd z hz; rw [hzb] at h1; exact (EReal.bot_lt_coe _).not_ge h1
  have hf₂_nbot : ∀ z ∈ Metric.closedBall xBar r₂, f₂ z ≠ ⊥ := fun z hz hzb ↦ by
    have h1 := hf₂_bot_bd z hz; rw [hzb] at h1; exact (EReal.bot_lt_coe _).not_ge h1
  have hsum_val (y : H) (hy₁ : ‖y - xBar‖ ≤ r₀) : f₁ y ≠ ⊥ ∧ f₂ y ≠ ⊥ :=
    ⟨hf₁_nbot y (Metric.mem_closedBall.2 (by
        simpa [dist_eq_norm] using hy₁.trans (min_le_left _ _))),
      hf₂_nbot y (Metric.mem_closedBall.2 (by
        simpa [dist_eq_norm] using hy₁.trans (min_le_right _ _)))⟩
  rw [mem_innerLimitingSubdiff_iff_exists_seq] at hg
  rcases hg with ⟨_, _, u, d, hmem, hu, hval_sum, hd⟩
  have hsum_x : (f₁ xBar + f₂ xBar).toReal = (f₁ xBar).toReal + (f₂ xBar).toReal := by
    conv_lhs => rw [hfx₁, hfx₂, ← EReal.coe_add, EReal.toReal_coe]
  have hval_split : Tendsto (fun n ↦ (f₁ (u n)).toReal) atTop (𝓝 (f₁ xBar).toReal) ∧
      Tendsto (fun n ↦ (f₂ (u n)).toReal) atTop (𝓝 (f₂ xBar).toReal) := by
    have hlow₁ : ∀ δ > (0 : ℝ), ∀ᶠ n in atTop, (f₁ xBar).toReal - δ < (f₁ (u n)).toReal := by
      intro δ hδ
      have hlt : (((f₁ xBar).toReal - δ : ℝ) : EReal) < f₁ xBar := by
        conv_rhs => rw [hfx₁]
        exact EReal.coe_lt_coe_iff.2 (by linarith)
      filter_upwards [hu.eventually (hf₁.lowerSemicontinuousAt _ hlt),
        hu.eventually (Metric.ball_mem_nhds xBar hr₀),
        eventually_atTop.2 ⟨0, fun n _ ↦ hmem n⟩] with n hn_lsc hn_b hn_mem
      have hnb := hsum_val (u n) (by
        rw [← dist_eq_norm]; exact (Metric.mem_ball.1 hn_b).le)
      have hnt : f₁ (u n) ≠ ⊤ := fun h ↦ hn_mem.2.1 (by
        change f₁ (u n) + f₂ (u n) = ⊤
        rw [h, EReal.top_add_of_ne_bot hnb.2])
      change (((f₁ xBar).toReal - δ : ℝ) : EReal) < f₁ (u n) at hn_lsc
      rwa [← EReal.coe_toReal hnt hnb.1, EReal.coe_lt_coe_iff] at hn_lsc
    have hlow₂ : ∀ δ > (0 : ℝ), ∀ᶠ n in atTop, (f₂ xBar).toReal - δ < (f₂ (u n)).toReal := by
      intro δ hδ
      have hlt : (((f₂ xBar).toReal - δ : ℝ) : EReal) < f₂ xBar := by
        conv_rhs => rw [hfx₂]
        exact EReal.coe_lt_coe_iff.2 (by linarith)
      filter_upwards [hu.eventually (hf₂.lowerSemicontinuousAt _ hlt),
        hu.eventually (Metric.ball_mem_nhds xBar hr₀),
        eventually_atTop.2 ⟨0, fun n _ ↦ hmem n⟩] with n hn_lsc hn_b hn_mem
      have hnb := hsum_val (u n) (by
        rw [← dist_eq_norm]; exact (Metric.mem_ball.1 hn_b).le)
      have hnt : f₂ (u n) ≠ ⊤ := fun h ↦ hn_mem.2.1 (by
        change f₁ (u n) + f₂ (u n) = ⊤
        rw [h, EReal.add_top_of_ne_bot hnb.1])
      change (((f₂ xBar).toReal - δ : ℝ) : EReal) < f₂ (u n) at hn_lsc
      rwa [← EReal.coe_toReal hnt hnb.2, EReal.coe_lt_coe_iff] at hn_lsc
    have hsum_ev : ∀ᶠ n in atTop,
        (f₁ (u n) + f₂ (u n)).toReal = (f₁ (u n)).toReal + (f₂ (u n)).toReal := by
      filter_upwards [hu.eventually (Metric.ball_mem_nhds xBar hr₀),
        eventually_atTop.2 ⟨0, fun n _ ↦ hmem n⟩] with n hn_b hn_mem
      have hnb := hsum_val (u n) (by
        rw [← dist_eq_norm]; exact (Metric.mem_ball.1 hn_b).le)
      have hnt₁ : f₁ (u n) ≠ ⊤ := fun h ↦ hn_mem.2.1 (by
        change f₁ (u n) + f₂ (u n) = ⊤
        rw [h, EReal.top_add_of_ne_bot hnb.2])
      have hnt₂ : f₂ (u n) ≠ ⊤ := fun h ↦ hn_mem.2.1 (by
        change f₁ (u n) + f₂ (u n) = ⊤
        rw [h, EReal.add_top_of_ne_bot hnb.1])
      conv_lhs => rw [← EReal.coe_toReal hnt₁ hnb.1, ← EReal.coe_toReal hnt₂ hnb.2,
        ← EReal.coe_add, EReal.toReal_coe]
    refine ⟨Metric.tendsto_atTop.2 fun ε hε ↦ ?_, Metric.tendsto_atTop.2 fun ε hε ↦ ?_⟩
    · obtain ⟨N, hN⟩ := eventually_atTop.1 ((hlow₁ (ε / 2) (half_pos hε)).and
        ((hlow₂ (ε / 2) (half_pos hε)).and
          ((hval_sum.eventually (Metric.ball_mem_nhds _ (half_pos hε))).and hsum_ev)))
      refine ⟨N, fun n hn ↦ ?_⟩
      obtain ⟨h1, h2, h3, h4⟩ := hN n hn
      rw [Real.dist_eq, hsum_x, h4] at h3
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith, by linarith [(abs_lt.1 h3).2]⟩
    · obtain ⟨N, hN⟩ := eventually_atTop.1 ((hlow₁ (ε / 2) (half_pos hε)).and
        ((hlow₂ (ε / 2) (half_pos hε)).and
          ((hval_sum.eventually (Metric.ball_mem_nhds _ (half_pos hε))).and hsum_ev)))
      refine ⟨N, fun n hn ↦ ?_⟩
      obtain ⟨h1, h2, h3, h4⟩ := hN n hn
      rw [Real.dist_eq, hsum_x, h4] at h3
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith, by linarith [(abs_lt.1 h3).2]⟩
  obtain ⟨N, hN⟩ := eventually_atTop.1
    ((hu.eventually (Metric.ball_mem_nhds xBar (half_pos hr₀))).and
      ((hval_split.1.eventually (Metric.ball_mem_nhds (f₁ xBar).toReal (ε := r₁ / 4)
          (by positivity))).and
        (hval_split.2.eventually (Metric.ball_mem_nhds (f₂ xBar).toReal (ε := r₂ / 4)
          (by positivity)))))
  have hstep (n : ℕ) : ∃ a b v₁ v₂ : H,
      dist a (u (n + N)) < (1 : ℝ) / ((n : ℝ) + 1) ∧
      dist b (u (n + N)) < (1 : ℝ) / ((n : ℝ) + 1) ∧
      v₁ ∈ innerFrechetSubdiff f₁ a ∧
      dist (f₁ a).toReal (f₁ (u (n + N))).toReal < (1 : ℝ) / ((n : ℝ) + 1) ∧
      v₂ ∈ innerFrechetSubdiff f₂ b ∧
      dist (f₂ b).toReal (f₂ (u (n + N))).toReal < (1 : ℝ) / ((n : ℝ) + 1) ∧
      dist (v₁ + v₂) (d (n + N)) < (1 : ℝ) / ((n : ℝ) + 1) := by
    let un := u (n + N); let dn := d (n + N)
    have hun_b : un ∈ Metric.ball xBar (r₀ / 2) := (hN (n + N) (Nat.le_add_left N n)).1
    have hun_v₁ : |(f₁ un).toReal - (f₁ xBar).toReal| < r₁ / 4 := by
      simpa [Real.dist_eq] using (hN (n + N) (Nat.le_add_left N n)).2.1
    have hun_v₂ : |(f₂ un).toReal - (f₂ xBar).toReal| < r₂ / 4 := by
      simpa [Real.dist_eq] using (hN (n + N) (Nat.le_add_left N n)).2.2
    have hun_nb := hsum_val un (by
      rw [← dist_eq_norm]; exact (Metric.mem_ball.1 hun_b).le.trans (half_le_self hr₀.le))
    have hmem_n := hmem (n + N)
    have hmem_pos := mem_innerFrechetSubdiff_iff_exists_pos.1 hmem_n
    have hun_nt₁ : f₁ un ≠ ⊤ := fun h ↦ hmem_pos.2.1 (by
      change f₁ un + f₂ un = ⊤
      rw [h, EReal.top_add_of_ne_bot hun_nb.2])
    have hun_nt₂ : f₂ un ≠ ⊤ := fun h ↦ hmem_pos.2.1 (by
      change f₁ un + f₂ un = ⊤
      rw [h, EReal.add_top_of_ne_bot hun_nb.1])
    have hcont_iff := mem_innerFrechetSubdiff_iff_exists_contDiff
      (f := fun z ↦ f₁ z + f₂ z) (x := un) (d := dn) hmem_pos.1 hmem_pos.2.1
    obtain ⟨U, h, hU, hc1, hx_eq, hgrad_h, hle⟩ := hcont_iff.1 hmem_n
    have hx_eq' : h un = (f₁ un).toReal + (f₂ un).toReal := by
      rw [hx_eq]
      conv_lhs => rw [← EReal.coe_toReal hun_nt₁ hun_nb.1, ← EReal.coe_toReal hun_nt₂ hun_nb.2,
        ← EReal.coe_add, EReal.toReal_coe]
    have hgrad_cont : Continuous (gradient h) :=
      (InnerProductSpace.toDual ℝ H).symm.continuous.comp (hc1.continuous_fderiv one_ne_zero)
    have hgrad_un : gradient h un = dn := hgrad_h.gradient
    let η_cap : ℝ := min (r₁ / 8) (r₂ / 8)
    have hη_cap : 0 < η_cap := lt_min (by positivity) (by positivity)
    obtain ⟨r_u, hr_u, hr_uU⟩ := Metric.mem_nhds_iff.1 (Filter.inter_mem hU
      (Filter.inter_mem ((hgrad_cont.tendsto un).eventually
          (Metric.ball_mem_nhds (gradient h un) (half_pos (inv_nat_pos n))))
        ((hc1.continuous.tendsto un).eventually (Metric.ball_mem_nhds (h un) hη_cap))))
    let δ : ℝ := min (min (r₀ / 2) (r_u / 2)) ((1 : ℝ) / (2 * ((n : ℝ) + 1)))
    have hδ : 0 < δ := lt_min (lt_min (half_pos hr₀) (half_pos hr_u)) (by positivity)
    have hcb_r₀ : Metric.closedBall un δ ⊆ Metric.closedBall xBar r₀ := fun z hz ↦
      Metric.mem_closedBall.2 <| by
        linarith [dist_triangle z un xBar, Metric.mem_ball.1 hun_b,
          (Metric.mem_closedBall.1 hz).trans ((min_le_left _ _).trans (min_le_left _ _))]
    have hcb_ru : Metric.closedBall un δ ⊆ Metric.ball un r_u := fun z hz ↦
      Metric.mem_ball.2 ((Metric.mem_closedBall.1 hz).trans_lt
        (((min_le_left _ _).trans (min_le_right _ _)).trans_lt (half_lt_self hr_u)))
    let S₁ : Set H := K₁ ∩ Metric.closedBall un δ
    let S₂ : Set H := K₂ ∩ Metric.closedBall un δ
    have hS₁_cpt : IsCompact S₁ := hK₁_cpt.inter_right Metric.isClosed_closedBall
    have hS₂_cpt : IsCompact S₂ := hK₂_cpt.inter_right Metric.isClosed_closedBall
    have hun_S₁ : un ∈ S₁ := ⟨⟨by
        have h1 := Metric.mem_ball.1 hun_b
        have h2 : r₀ / 2 ≤ r₁ := (half_le_self hr₀.le).trans (min_le_left _ _)
        rw [dist_eq_norm] at h1; linarith,
      by
        rw [← EReal.coe_toReal hun_nt₁ hun_nb.1, EReal.coe_le_coe_iff]
        linarith [(abs_lt.1 hun_v₁).2]⟩, Metric.mem_closedBall_self hδ.le⟩
    have hun_S₂ : un ∈ S₂ := ⟨⟨by
        have h1 := Metric.mem_ball.1 hun_b
        have h2 : r₀ / 2 ≤ r₂ := (half_le_self hr₀.le).trans (min_le_right _ _)
        rw [dist_eq_norm] at h1; linarith,
      by
        rw [← EReal.coe_toReal hun_nt₂ hun_nb.2, EReal.coe_le_coe_iff]
        linarith [(abs_lt.1 hun_v₂).2]⟩, Metric.mem_closedBall_self hδ.le⟩
    let S : Set (H × H) := S₁ ×ˢ S₂
    let contTerm : ℕ → H × H → ℝ := fun k p ↦
      -h p.1 + (((k : ℝ) + 1) / 2) * ‖p.1 - p.2‖ ^ 2 + (1 / 2 : ℝ) * ‖p.1 - un‖ ^ 2
    let Φ : ℕ → H × H → EReal := fun k p ↦ (f₁ p.1 + f₂ p.2) + (contTerm k p : EReal)
    have hΦ_lsc (k : ℕ) : LowerSemicontinuousOn (Φ k) S := by
      have hf1_on : LowerSemicontinuousOn (fun p : H × H ↦ f₁ p.1) S := fun p hp a ha ↦
        (continuous_fst.continuousWithinAt (x := p) (s := S) |>.tendsto_nhdsWithin (t := K₁)
          fun _ hq ↦ hq.1.1).eventually (hf₁_lsc p.1 hp.1.1 a ha)
      have hf2_on : LowerSemicontinuousOn (fun p : H × H ↦ f₂ p.2) S := fun p hp a ha ↦
        (continuous_snd.continuousWithinAt (x := p) (s := S) |>.tendsto_nhdsWithin (t := K₂)
          fun _ hq ↦ hq.2.1).eventually (hf₂_lsc p.2 hp.2.1 a ha)
      have hsum_on := lsc_add_on hf1_on hf2_on
        (fun p hp ↦ hf₁_nbot p.1 (Metric.mem_closedBall.2 <| by
          simpa [dist_eq_norm] using hp.1.1.1))
        (fun p hp ↦ hf₂_nbot p.2 (Metric.mem_closedBall.2 <| by
          simpa [dist_eq_norm] using hp.2.1.1))
      have hquad : Continuous (contTerm k) :=
        ((hc1.continuous.comp continuous_fst).neg.add
          (continuous_const.mul ((continuous_fst.sub continuous_snd).norm.pow 2))).add
          (continuous_const.mul ((continuous_fst.sub continuous_const).norm.pow 2))
      exact lsc_add_coe_on hsum_on (fun p hp ↦ by
        rw [ne_eq, EReal.add_eq_bot_iff]
        exact fun h ↦ h.elim
          (hf₁_nbot p.1 (Metric.mem_closedBall.2 (by simpa [dist_eq_norm] using hp.1.1.1)))
          (hf₂_nbot p.2 (Metric.mem_closedBall.2 (by simpa [dist_eq_norm] using hp.2.1.1))))
        hquad.continuousOn
    have hS_cpt : IsCompact S := hS₁_cpt.prod hS₂_cpt
    choose p hpS hp_min using fun k : ℕ ↦ LowerSemicontinuousOn.exists_isMinOn (s := S)
      ⟨(un, un), hun_S₁, hun_S₂⟩ hS_cpt (hΦ_lsc k)
    have hp_bot₁ (k : ℕ) : f₁ (p k).1 ≠ ⊥ :=
      hf₁_nbot (p k).1 (Metric.mem_closedBall.2 (by simpa [dist_eq_norm] using (hpS k).1.1.1))
    have hp_bot₂ (k : ℕ) : f₂ (p k).2 ≠ ⊥ :=
      hf₂_nbot (p k).2 (Metric.mem_closedBall.2 (by simpa [dist_eq_norm] using (hpS k).2.1.1))
    have hp_val (k : ℕ) : Φ k (p k) ≤ 0 := by
      have h0 := isMinOn_iff.1 (hp_min k) (un, un) ⟨hun_S₁, hun_S₂⟩
      have hΦ0 : Φ k (un, un) = 0 := by
        dsimp [Φ]
        rw [← EReal.coe_toReal hun_nt₁ hun_nb.1, ← EReal.coe_toReal hun_nt₂ hun_nb.2,
          ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_zero, EReal.coe_eq_coe_iff]
        dsimp [contTerm]; simp [un, hx_eq']
      rwa [hΦ0] at h0
    have hp_top₁ (k : ℕ) : f₁ (p k).1 ≠ ⊤ := fun htop ↦ by
      have hle := hp_val k
      dsimp [Φ] at hle
      rw [htop, EReal.top_add_of_ne_bot (hp_bot₂ k), EReal.top_add_coe] at hle
      exact EReal.coe_ne_top _ (top_le_iff.1 hle)
    have hp_top₂ (k : ℕ) : f₂ (p k).2 ≠ ⊤ := fun htop ↦ by
      have hle := hp_val k
      dsimp [Φ] at hle
      rw [htop, EReal.add_top_of_ne_bot (hp_bot₁ k), EReal.top_add_coe] at hle
      exact EReal.coe_ne_top _ (top_le_iff.1 hle)
    have hp_real_le (k : ℕ) :
        (f₁ (p k).1).toReal + (f₂ (p k).2).toReal + contTerm k (p k) ≤ 0 := by
      have h1 := hp_val k
      dsimp [Φ] at h1
      rw [← EReal.coe_toReal (hp_top₁ k) (hp_bot₁ k), ← EReal.coe_toReal (hp_top₂ k) (hp_bot₂ k),
        ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_zero, EReal.coe_le_coe_iff] at h1
      exact h1
    have hlow₁_k (k : ℕ) : (f₁ xBar).toReal - 1 ≤ (f₁ (p k).1).toReal := by
      have h1 := hf₁_bot_bd (p k).1 (Metric.mem_closedBall.2 (by
        simpa [dist_eq_norm] using (hpS k).1.1.1))
      rwa [← EReal.coe_toReal (hp_top₁ k) (hp_bot₁ k), EReal.coe_le_coe_iff] at h1
    have hlow₂_k (k : ℕ) : (f₂ xBar).toReal - 1 ≤ (f₂ (p k).2).toReal := by
      have h1 := hf₂_bot_bd (p k).2 (Metric.mem_closedBall.2 (by
        simpa [dist_eq_norm] using (hpS k).2.1.1))
      rwa [← EReal.coe_toReal (hp_top₂ k) (hp_bot₂ k), EReal.coe_le_coe_iff] at h1
    have hh_bd_k (k : ℕ) : |h (p k).1 - h un| < η_cap := by
      simpa [Real.dist_eq] using Metric.mem_ball.1 (hr_uU (hcb_ru (hpS k).1.2)).2.2
    have hpen_le (k : ℕ) :
        (((k : ℝ) + 1) / 2) * ‖(p k).1 - (p k).2‖ ^ 2 + (1 / 2 : ℝ) * ‖(p k).1 - un‖ ^ 2 ≤
          (h un + η_cap) - ((f₁ xBar).toReal - 1 + ((f₂ xBar).toReal - 1)) := by
      have h1 := hp_real_le k
      dsimp [contTerm] at h1
      linarith [(abs_lt.1 (hh_bd_k k)).2, hlow₁_k k, hlow₂_k k]
    let M₀ : ℝ := max 0 ((h un + η_cap) - ((f₁ xBar).toReal - 1 + ((f₂ xBar).toReal - 1)))
    have hM₀ : 0 ≤ M₀ := le_max_left _ _
    have hpab_le (k : ℕ) : ‖(p k).1 - (p k).2‖ ^ 2 ≤ (2 * M₀) * ((1 : ℝ) / ((k : ℝ) + 1)) := by
      have h1 : (((k : ℝ) + 1) / 2) * ‖(p k).1 - (p k).2‖ ^ 2 ≤ M₀ := by
        have hnn : 0 ≤ (1 / 2 : ℝ) * ‖(p k).1 - un‖ ^ 2 := by positivity
        linarith [hpen_le k, le_max_right 0
          ((h un + η_cap) - ((f₁ xBar).toReal - 1 + ((f₂ xBar).toReal - 1)))]
      calc ‖(p k).1 - (p k).2‖ ^ 2
          = (2 / ((k : ℝ) + 1)) * ((((k : ℝ) + 1) / 2) * ‖(p k).1 - (p k).2‖ ^ 2) := by
            field_simp [show ((k : ℝ) + 1) ≠ 0 by positivity]
        _ ≤ (2 / ((k : ℝ) + 1)) * M₀ := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = (2 * M₀) * ((1 : ℝ) / ((k : ℝ) + 1)) := by ring
    have hlim_ab : Tendsto (fun k : ℕ ↦ ‖(p k).1 - (p k).2‖) atTop (𝓝 0) := by
      simpa [Real.sqrt_sq (norm_nonneg _)] using (squeeze_zero (fun _ ↦ sq_nonneg _) hpab_le
        (by simpa [mul_zero] using tendsto_inv_nat.const_mul (2 * M₀))).sqrt
    have hp₁_sub : ∀ k, (p k).1 ∈ Metric.closedBall xBar r₀ := fun k ↦ hcb_r₀ (hpS k).1.2
    have hex_sub : ∃ pstar : H, ∃ φ : ℕ → ℕ, StrictMono φ ∧
        Tendsto (fun j ↦ (p (φ j)).1) atTop (𝓝 pstar) ∧
        Tendsto (fun j ↦ (p (φ j)).2) atTop (𝓝 pstar) := by
      obtain ⟨pstar, _, φ, hφ, hlim₁⟩ :=
        (isCompact_closedBall xBar r₀).tendsto_subseq hp₁_sub
      have hdiff0 : Tendsto (fun j ↦ (p (φ j)).2 - (p (φ j)).1) atTop (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        have hcomp : Tendsto (fun j ↦ ‖(p (φ j)).1 - (p (φ j)).2‖) atTop (𝓝 0) :=
          hlim_ab.comp hφ.tendsto_atTop
        simpa [norm_sub_rev] using hcomp
      have hlim₂ : Tendsto (fun j ↦ (p (φ j)).2) atTop (𝓝 pstar) := by
        simpa [sub_add_cancel] using hdiff0.add hlim₁
      exact ⟨pstar, φ, hφ, hlim₁, hlim₂⟩
    rcases hex_sub with ⟨pstar, φ, hφ, hlim₁, hlim₂⟩
    have hpstar_S₁ : pstar ∈ S₁ := hS₁_cpt.isClosed.mem_of_tendsto hlim₁
      (Eventually.of_forall fun j ↦ (hpS (φ j)).1)
    have hpstar_S₂ : pstar ∈ S₂ := hS₂_cpt.isClosed.mem_of_tendsto hlim₂
      (Eventually.of_forall fun j ↦ (hpS (φ j)).2)
    have hpstar_eq : pstar = un := by
      have hpstar_ball : pstar ∈ Metric.closedBall un δ := hpstar_S₁.2
      have hle_pstar := hle pstar (hr_uU (hcb_ru hpstar_ball)).1
      have hnt₁ : f₁ pstar ≠ ⊤ := fun h ↦
        EReal.coe_ne_top ((f₁ xBar).toReal + r₁) (top_le_iff.1 (h ▸ hpstar_S₁.1.2))
      have hnt₂ : f₂ pstar ≠ ⊤ := fun h ↦
        EReal.coe_ne_top ((f₂ xBar).toReal + r₂) (top_le_iff.1 (h ▸ hpstar_S₂.1.2))
      have hnb₁ : f₁ pstar ≠ ⊥ := hf₁_nbot pstar (Metric.mem_closedBall.2 (by
        simpa [dist_eq_norm] using hpstar_S₁.1.1))
      have hnb₂ : f₂ pstar ≠ ⊥ := hf₂_nbot pstar (Metric.mem_closedBall.2 (by
        simpa [dist_eq_norm] using hpstar_S₂.1.1))
      have hlow_sum : h pstar ≤ (f₁ pstar).toReal + (f₂ pstar).toReal := by
        rw [← EReal.coe_toReal hnt₁ hnb₁, ← EReal.coe_toReal hnt₂ hnb₂, ← EReal.coe_add,
          EReal.coe_le_coe_iff] at hle_pstar
        exact hle_pstar
      have hlimsup : (f₁ pstar).toReal + (f₂ pstar).toReal - h pstar +
          (1 / 2 : ℝ) * ‖pstar - un‖ ^ 2 ≤ 0 := by
        have h1_lt : ∀ a < f₁ pstar, ∀ b < f₂ pstar,
            ∃ J : ℕ, ∀ j ≥ J, a ≤ ((f₁ (p (φ j)).1).toReal : EReal) ∧
              b ≤ ((f₂ (p (φ j)).2).toReal : EReal) := by
          intro a ha b hb
          have ht₁ : Tendsto (fun j ↦ (p (φ j)).1) atTop (𝓝[K₁] pstar) :=
            tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hlim₁
              (Eventually.of_forall fun j ↦ (hpS (φ j)).1.1)
          have ht₂ : Tendsto (fun j ↦ (p (φ j)).2) atTop (𝓝[K₂] pstar) :=
            tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hlim₂
              (Eventually.of_forall fun j ↦ (hpS (φ j)).2.1)
          obtain ⟨J, hJ⟩ := eventually_atTop.1
            ((ht₁.eventually (hf₁_lsc pstar hpstar_S₁.1 a ha)).and
              (ht₂.eventually (hf₂_lsc pstar hpstar_S₂.1 b hb)))
          refine ⟨J, fun j hj ↦ ?_⟩
          obtain ⟨ha', hb'⟩ := hJ j hj
          change a < f₁ (p (φ j)).1 at ha'
          change b < f₂ (p (φ j)).2 at hb'
          exact ⟨by rw [EReal.coe_toReal (hp_top₁ (φ j)) (hp_bot₁ (φ j))]; exact ha'.le,
            by rw [EReal.coe_toReal (hp_top₂ (φ j)) (hp_bot₂ (φ j))]; exact hb'.le⟩
        refine le_of_forall_pos_le_add fun ε hε ↦ ?_
        rw [zero_add]
        have ha_lt : (((f₁ pstar).toReal - ε / 3 : ℝ) : EReal) < f₁ pstar := by
          conv_rhs => rw [← EReal.coe_toReal hnt₁ hnb₁]
          exact EReal.coe_lt_coe_iff.2 (by linarith)
        have hb_lt : (((f₂ pstar).toReal - ε / 3 : ℝ) : EReal) < f₂ pstar := by
          conv_rhs => rw [← EReal.coe_toReal hnt₂ hnb₂]
          exact EReal.coe_lt_coe_iff.2 (by linarith)
        obtain ⟨J, hJ⟩ := h1_lt _ ha_lt _ hb_lt
        have hcont_h : Tendsto (fun j ↦ -h (p (φ j)).1 + (1 / 2 : ℝ) * ‖(p (φ j)).1 - un‖ ^ 2)
            atTop (𝓝 (-h pstar + (1 / 2 : ℝ) * ‖pstar - un‖ ^ 2)) :=
          ((hc1.continuous.continuousAt.tendsto.comp hlim₁).neg).add
            (tendsto_const_nhds.mul ((hlim₁.sub_const un).norm.pow 2))
        obtain ⟨J₂, hJ₂⟩ := eventually_atTop.1
          (hcont_h.eventually (Metric.ball_mem_nhds _ (ε := ε / 3) (by positivity)))
        let j := max J J₂
        obtain ⟨hj₁, hj₂⟩ := hJ j (le_max_left _ _)
        have hjh := hJ₂ j (le_max_right _ _)
        rw [Real.dist_eq, abs_lt] at hjh
        have hp_le := hp_real_le (φ j)
        have hpen_nn : 0 ≤ ((((φ j : ℕ) : ℝ) + 1) / 2) * ‖(p (φ j)).1 - (p (φ j)).2‖ ^ 2 := by
          positivity
        dsimp [contTerm] at hp_le
        have ha1 := EReal.coe_le_coe_iff.1 hj₁
        have hb1 := EReal.coe_le_coe_iff.1 hj₂
        linarith [hjh.1]
      have hnorm0 : ‖pstar - un‖ ^ 2 ≤ 0 := by linarith
      exact sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1 (le_antisymm hnorm0 (sq_nonneg _))))
    have hlim₁_un : Tendsto (fun j ↦ (p (φ j)).1) atTop (𝓝 un) := hpstar_eq ▸ hlim₁
    have hlim₂_un : Tendsto (fun j ↦ (p (φ j)).2) atTop (𝓝 un) := hpstar_eq ▸ hlim₂
    have hval₁_lim : Tendsto (fun j ↦ (f₁ (p (φ j)).1).toReal) atTop (𝓝 (f₁ un).toReal) := by
      refine Metric.tendsto_atTop.2 fun ε hε ↦ ?_
      have ha_lt : (((f₁ un).toReal - ε / 3 : ℝ) : EReal) < f₁ un := by
        conv_rhs => rw [← EReal.coe_toReal hun_nt₁ hun_nb.1]
        exact EReal.coe_lt_coe_iff.2 (by linarith)
      have hb_lt : (((f₂ un).toReal - ε / 3 : ℝ) : EReal) < f₂ un := by
        conv_rhs => rw [← EReal.coe_toReal hun_nt₂ hun_nb.2]
        exact EReal.coe_lt_coe_iff.2 (by linarith)
      have ht₁ : Tendsto (fun j ↦ (p (φ j)).1) atTop (𝓝[K₁] un) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hlim₁_un
          (Eventually.of_forall fun j ↦ (hpS (φ j)).1.1)
      have ht₂ : Tendsto (fun j ↦ (p (φ j)).2) atTop (𝓝[K₂] un) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hlim₂_un
          (Eventually.of_forall fun j ↦ (hpS (φ j)).2.1)
      have hcont_h := (hc1.continuous.continuousAt.tendsto.comp hlim₁_un)
      obtain ⟨J, hJ⟩ := eventually_atTop.1
        ((ht₁.eventually (hf₁_lsc un hun_S₁.1 _ ha_lt)).and
          ((ht₂.eventually (hf₂_lsc un hun_S₂.1 _ hb_lt)).and
            (hcont_h.eventually (Metric.ball_mem_nhds (h un) (by positivity : 0 < ε / 3)))))
      refine ⟨J, fun j hj ↦ ?_⟩
      obtain ⟨h1, h2, h3⟩ := hJ j hj
      change (((f₁ un).toReal - ε / 3 : ℝ) : EReal) < f₁ (p (φ j)).1 at h1
      change (((f₂ un).toReal - ε / 3 : ℝ) : EReal) < f₂ (p (φ j)).2 at h2
      rw [← EReal.coe_toReal (hp_top₁ (φ j)) (hp_bot₁ (φ j)), EReal.coe_lt_coe_iff] at h1
      rw [← EReal.coe_toReal (hp_top₂ (φ j)) (hp_bot₂ (φ j)), EReal.coe_lt_coe_iff] at h2
      rw [Real.dist_eq, abs_lt] at h3 ⊢
      dsimp only [Function.comp_apply] at h3
      have hp_le := hp_real_le (φ j)
      have hpen_nn : 0 ≤ ((((φ j : ℕ) : ℝ) + 1) / 2) * ‖(p (φ j)).1 - (p (φ j)).2‖ ^ 2 +
          (1 / 2 : ℝ) * ‖(p (φ j)).1 - un‖ ^ 2 := by positivity
      dsimp [contTerm] at hp_le
      exact ⟨by linarith [hx_eq'], by linarith [hx_eq']⟩
    have hval₂_lim : Tendsto (fun j ↦ (f₂ (p (φ j)).2).toReal) atTop (𝓝 (f₂ un).toReal) := by
      refine Metric.tendsto_atTop.2 fun ε hε ↦ ?_
      have ha_lt : (((f₁ un).toReal - ε / 3 : ℝ) : EReal) < f₁ un := by
        conv_rhs => rw [← EReal.coe_toReal hun_nt₁ hun_nb.1]
        exact EReal.coe_lt_coe_iff.2 (by linarith)
      have hb_lt : (((f₂ un).toReal - ε / 3 : ℝ) : EReal) < f₂ un := by
        conv_rhs => rw [← EReal.coe_toReal hun_nt₂ hun_nb.2]
        exact EReal.coe_lt_coe_iff.2 (by linarith)
      have ht₁ : Tendsto (fun j ↦ (p (φ j)).1) atTop (𝓝[K₁] un) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hlim₁_un
          (Eventually.of_forall fun j ↦ (hpS (φ j)).1.1)
      have ht₂ : Tendsto (fun j ↦ (p (φ j)).2) atTop (𝓝[K₂] un) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hlim₂_un
          (Eventually.of_forall fun j ↦ (hpS (φ j)).2.1)
      have hcont_h := (hc1.continuous.continuousAt.tendsto.comp hlim₁_un)
      obtain ⟨J, hJ⟩ := eventually_atTop.1
        ((ht₁.eventually (hf₁_lsc un hun_S₁.1 _ ha_lt)).and
          ((ht₂.eventually (hf₂_lsc un hun_S₂.1 _ hb_lt)).and
            (hcont_h.eventually (Metric.ball_mem_nhds (h un) (by positivity : 0 < ε / 3)))))
      refine ⟨J, fun j hj ↦ ?_⟩
      obtain ⟨h1, h2, h3⟩ := hJ j hj
      change (((f₁ un).toReal - ε / 3 : ℝ) : EReal) < f₁ (p (φ j)).1 at h1
      change (((f₂ un).toReal - ε / 3 : ℝ) : EReal) < f₂ (p (φ j)).2 at h2
      rw [← EReal.coe_toReal (hp_top₁ (φ j)) (hp_bot₁ (φ j)), EReal.coe_lt_coe_iff] at h1
      rw [← EReal.coe_toReal (hp_top₂ (φ j)) (hp_bot₂ (φ j)), EReal.coe_lt_coe_iff] at h2
      rw [Real.dist_eq, abs_lt] at h3 ⊢
      dsimp only [Function.comp_apply] at h3
      have hp_le := hp_real_le (φ j)
      have hpen_nn : 0 ≤ ((((φ j : ℕ) : ℝ) + 1) / 2) * ‖(p (φ j)).1 - (p (φ j)).2‖ ^ 2 +
          (1 / 2 : ℝ) * ‖(p (φ j)).1 - un‖ ^ 2 := by positivity
      dsimp [contTerm] at hp_le
      exact ⟨by linarith [hx_eq'], by linarith [hx_eq']⟩
    let εt : ℝ := min (min (δ / 2) ((1 : ℝ) / ((n : ℝ) + 1) / 2)) (min (r₁ / 8) (r₂ / 8))
    have hεt : 0 < εt := lt_min (lt_min (half_pos hδ) (half_pos (inv_nat_pos n)))
      (lt_min (by positivity) (by positivity))
    obtain ⟨j, ⟨hj_a, hj_b⟩, ⟨hj_v₁, hj_v₂⟩⟩ :=
      (((hlim₁_un.eventually (Metric.ball_mem_nhds un hεt)).and
        (hlim₂_un.eventually (Metric.ball_mem_nhds un hεt))).and
        ((hval₁_lim.eventually (Metric.ball_mem_nhds (f₁ un).toReal
            (by positivity : 0 < min (r₁ / 8) ((1 : ℝ) / ((n : ℝ) + 1))))).and
          (hval₂_lim.eventually (Metric.ball_mem_nhds (f₂ un).toReal
            (by positivity : 0 < min (r₂ / 8) ((1 : ℝ) / ((n : ℝ) + 1))))))).exists
    let k := φ j; let a := (p k).1; let b := (p k).2
    have ha_lt : ‖a - un‖ < εt := by simpa [Metric.mem_ball, dist_eq_norm] using hj_a
    have hb_lt : ‖b - un‖ < εt := by simpa [Metric.mem_ball, dist_eq_norm] using hj_b
    have ha_ball : a ∈ Metric.ball un δ := Metric.mem_ball.2 <| by
      rw [dist_eq_norm]
      exact ha_lt.trans_le (((min_le_left _ _).trans (min_le_left _ _)).trans (half_le_self hδ.le))
    have hb_ball : b ∈ Metric.ball un δ := Metric.mem_ball.2 <| by
      rw [dist_eq_norm]
      exact hb_lt.trans_le (((min_le_left _ _).trans (min_le_left _ _)).trans (half_le_self hδ.le))
    have ha_r₁ : ‖a - xBar‖ < r₁ := by
      have h1 := Metric.mem_ball.1 hun_b
      have h2 : r₀ / 2 ≤ r₁ / 2 := div_le_div_of_nonneg_right (min_le_left _ _) zero_le_two
      have h3 : εt ≤ r₁ / 8 := (min_le_right _ _).trans (min_le_left _ _)
      rw [dist_eq_norm] at h1
      linarith [norm_sub_le_norm_sub_add_norm_sub a un xBar, hr₁_pos]
    have hb_r₂ : ‖b - xBar‖ < r₂ := by
      have h1 := Metric.mem_ball.1 hun_b
      have h2 : r₀ / 2 ≤ r₂ / 2 := div_le_div_of_nonneg_right (min_le_right _ _) zero_le_two
      have h3 : εt ≤ r₂ / 8 := (min_le_right _ _).trans (min_le_right _ _)
      rw [dist_eq_norm] at h1
      linarith [norm_sub_le_norm_sub_add_norm_sub b un xBar, hr₂_pos]
    let v₂ : H := ((k : ℝ) + 1) • (a - b)
    let v₁ : H := gradient h a - v₂ - (a - un)
    have hεt_le : εt ≤ (1 : ℝ) / ((n : ℝ) + 1) :=
      ((min_le_left _ _).trans (min_le_right _ _)).trans (half_le_self (inv_nat_pos n).le)
    refine ⟨a, b, v₁, v₂, by rw [dist_eq_norm]; exact ha_lt.trans_le hεt_le,
      by rw [dist_eq_norm]; exact hb_lt.trans_le hεt_le, ?_,
      (Metric.mem_ball.1 hj_v₁).trans_le (min_le_right _ _), ?_,
      (Metric.mem_ball.1 hj_v₂).trans_le (min_le_right _ _), ?_⟩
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
      refine ⟨hp_bot₁ k, hp_top₁ k, fun ε hε ↦ ?_⟩
      let δ_sub : ℝ := min (r₁ - ‖a - xBar‖) ((r₁ / 2) / (‖gradient h a‖ + 1 + ((k : ℝ) + 1) *
        ‖a - b‖ + ‖a - un‖ + 1))
      have hδ_sub : 0 < δ_sub := lt_min (sub_pos.2 ha_r₁) (by positivity)
      obtain ⟨r_s, hr_s, hψ₁_b⟩ := Metric.mem_nhds_iff.1
        (Filter.inter_mem (Metric.isOpen_ball.mem_nhds ha_ball)
          (Filter.inter_mem (Metric.ball_mem_nhds a hδ_sub) (hdψ₁.isLittleO.bound hε)))
      refine ⟨r_s, hr_s, fun z hz ↦ ?_⟩
      obtain ⟨hz_δ, hz_sub, hz_err⟩ := hψ₁_b (Metric.mem_ball.2 (by rwa [dist_eq_norm]))
      have hz_cb : z ∈ Metric.closedBall un δ := Metric.ball_subset_closedBall hz_δ
      have hz_r₁ : ‖z - xBar‖ ≤ r₁ := by
        have hza : ‖z - a‖ < r₁ - ‖a - xBar‖ := by
          rw [← dist_eq_norm]
          exact (Metric.mem_ball.1 hz_sub).trans_le (min_le_left _ _)
        linarith [norm_sub_le_norm_sub_add_norm_sub z a xBar]
      have hz_err' : ‖ψ₁ z - ψ₁ a - (innerSL ℝ (-v₁)) (z - a)‖ ≤ ε * ‖z - a‖ := hz_err
      rw [Real.norm_eq_abs, innerSL_apply_apply, inner_neg_left] at hz_err'
      cases hfz : f₁ z with
      | bot =>
        have h1 := hf₁_bot_bd z (Metric.mem_closedBall.2 (by rwa [dist_eq_norm]))
        rw [hfz] at h1; exact False.elim ((EReal.bot_lt_coe _).not_ge h1)
      | top => exact le_top
      | coe s =>
        by_cases hzs : (s : EReal) ≤ (((f₁ xBar).toReal + r₁ : ℝ) : EReal)
        · have hz_S₁ : z ∈ S₁ := ⟨⟨hz_r₁, hfz ▸ hzs⟩, hz_cb⟩
          have hz_min := isMinOn_iff.1 (hp_min k) (z, b) ⟨hz_S₁, (hpS k).2⟩
          dsimp [Φ, a, b] at hz_min
          rw [hfz, ← EReal.coe_toReal (hp_top₁ k) (hp_bot₁ k),
            ← EReal.coe_toReal (hp_top₂ k) (hp_bot₂ k), ← EReal.coe_add, ← EReal.coe_add,
            ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at hz_min
          dsimp [contTerm] at hz_min
          dsimp [ψ₁] at hz_err'
          rw [EReal.coe_le_coe_iff]
          linarith [(abs_le.1 hz_err').2]
        · push Not at hzs
          rw [EReal.coe_lt_coe_iff] at hzs
          have hfa_lt : (f₁ a).toReal < (f₁ xBar).toReal + r₁ := by
            have h1 := Metric.mem_ball.1 hj_v₁
            rw [Real.dist_eq] at h1
            linarith [(abs_lt.1 h1).2, (abs_lt.1 hun_v₁).2,
              show min (r₁ / 8) ((1 : ℝ) / ((n : ℝ) + 1)) ≤ r₁ / 8 from min_le_left _ _]
          have hza_small : ‖z - a‖ < r₁ / 2 / (‖v₁‖ + 1) := by
            have h1 : ‖z - a‖ < (r₁ / 2) / (‖gradient h a‖ + 1 + ((k : ℝ) + 1) *
                ‖a - b‖ + ‖a - un‖ + 1) := by
              rw [← dist_eq_norm]
              exact (Metric.mem_ball.1 hz_sub).trans_le (min_le_right _ _)
            have hv₁_le : ‖v₁‖ ≤ ‖gradient h a‖ + ‖v₂‖ + ‖a - un‖ := by
              dsimp [v₁]
              exact (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
            have hv₂_eq : ‖v₂‖ = ((k : ℝ) + 1) * ‖a - b‖ := by
              rw [norm_smul, Real.norm_of_nonneg (by positivity)]
            have hden : ‖v₁‖ + 1 ≤
                ‖gradient h a‖ + 1 + ((k : ℝ) + 1) * ‖a - b‖ + ‖a - un‖ + 1 := by linarith
            exact h1.trans_le (div_le_div_of_nonneg_left (by positivity) (by positivity) hden)
          have hlin_bd : ⟪v₁, z - a⟫_ℝ ≤ r₁ / 2 := calc
            ⟪v₁, z - a⟫_ℝ ≤ ‖v₁‖ * ‖z - a‖ := real_inner_le_norm _ _
            _ ≤ (‖v₁‖ + 1) * ‖z - a‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
            _ ≤ (‖v₁‖ + 1) * (r₁ / 2 / (‖v₁‖ + 1)) :=
              mul_le_mul_of_nonneg_left hza_small.le (by positivity)
            _ = r₁ / 2 := mul_div_cancel₀ _ (by positivity)
          have hfa_lt' : (f₁ a).toReal < (f₁ xBar).toReal + r₁ / 2 := by
            have h1 := Metric.mem_ball.1 hj_v₁
            rw [Real.dist_eq] at h1
            linarith [(abs_lt.1 h1).2, (abs_lt.1 hun_v₁).2,
              show min (r₁ / 8) ((1 : ℝ) / ((n : ℝ) + 1)) ≤ r₁ / 8 from min_le_left _ _]
          rw [EReal.coe_le_coe_iff]
          linarith [mul_nonneg hε.le (norm_nonneg (z - a))]
    · let ψ₂ : H → ℝ := fun z ↦ (((k : ℝ) + 1) / 2) * ‖a - z‖ ^ 2
      have hψ₂_d : HasFDerivAt ψ₂ (innerSL ℝ (-v₂)) b := by
        have h1 := (((hasStrictFDerivAt_norm_sq (a - b)).hasFDerivAt.comp b
          ((hasFDerivAt_const a b).sub (hasFDerivAt_id b))).const_mul (((k : ℝ) + 1) / 2))
        refine h1.congr_fderiv (ContinuousLinearMap.ext fun w ↦ ?_)
        simp [v₂]; ring
      rw [mem_innerFrechetSubdiff_iff_exists_pos]
      refine ⟨hp_bot₂ k, hp_top₂ k, fun ε hε ↦ ?_⟩
      let δ_sub : ℝ := min (r₂ - ‖b - xBar‖) ((r₂ / 2) / (‖v₂‖ + 1))
      have hδ_sub : 0 < δ_sub := lt_min (sub_pos.2 hb_r₂) (by positivity)
      obtain ⟨r_s, hr_s, hψ₂_b⟩ := Metric.mem_nhds_iff.1
        (Filter.inter_mem (Metric.isOpen_ball.mem_nhds hb_ball)
          (Filter.inter_mem (Metric.ball_mem_nhds b hδ_sub) (hψ₂_d.isLittleO.bound hε)))
      refine ⟨r_s, hr_s, fun z hz ↦ ?_⟩
      obtain ⟨hz_δ, hz_sub, hz_err⟩ := hψ₂_b (Metric.mem_ball.2 (by rwa [dist_eq_norm]))
      have hz_cb : z ∈ Metric.closedBall un δ := Metric.ball_subset_closedBall hz_δ
      have hz_r₂ : ‖z - xBar‖ ≤ r₂ := by
        have hzb : ‖z - b‖ < r₂ - ‖b - xBar‖ := by
          rw [← dist_eq_norm]
          exact (Metric.mem_ball.1 hz_sub).trans_le (min_le_left _ _)
        linarith [norm_sub_le_norm_sub_add_norm_sub z b xBar]
      have hz_err' : ‖ψ₂ z - ψ₂ b - (innerSL ℝ (-v₂)) (z - b)‖ ≤ ε * ‖z - b‖ := hz_err
      rw [Real.norm_eq_abs, innerSL_apply_apply, inner_neg_left] at hz_err'
      cases hfz : f₂ z with
      | bot =>
        have h1 := hf₂_bot_bd z (Metric.mem_closedBall.2 (by rwa [dist_eq_norm]))
        rw [hfz] at h1; exact False.elim ((EReal.bot_lt_coe _).not_ge h1)
      | top => exact le_top
      | coe s =>
        by_cases hzs : (s : EReal) ≤ (((f₂ xBar).toReal + r₂ : ℝ) : EReal)
        · have hz_S₂ : z ∈ S₂ := ⟨⟨hz_r₂, hfz ▸ hzs⟩, hz_cb⟩
          have hz_min := isMinOn_iff.1 (hp_min k) (a, z) ⟨(hpS k).1, hz_S₂⟩
          dsimp [Φ, a, b] at hz_min
          rw [hfz, ← EReal.coe_toReal (hp_top₁ k) (hp_bot₁ k),
            ← EReal.coe_toReal (hp_top₂ k) (hp_bot₂ k), ← EReal.coe_add, ← EReal.coe_add,
            ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at hz_min
          dsimp [contTerm] at hz_min
          dsimp [ψ₂] at hz_err'
          rw [EReal.coe_le_coe_iff]
          linarith [(abs_le.1 hz_err').2]
        · push Not at hzs
          rw [EReal.coe_lt_coe_iff] at hzs
          have hfb_lt : (f₂ b).toReal < (f₂ xBar).toReal + r₂ / 2 := by
            have h1 := Metric.mem_ball.1 hj_v₂
            rw [Real.dist_eq] at h1
            linarith [(abs_lt.1 h1).2, (abs_lt.1 hun_v₂).2,
              show min (r₂ / 8) ((1 : ℝ) / ((n : ℝ) + 1)) ≤ r₂ / 8 from min_le_left _ _]
          have hzb_small : ‖z - b‖ < r₂ / 2 / (‖v₂‖ + 1) := by
            rw [← dist_eq_norm]
            exact (Metric.mem_ball.1 hz_sub).trans_le (min_le_right _ _)
          have hlin_bd : ⟪v₂, z - b⟫_ℝ ≤ r₂ / 2 := calc
            ⟪v₂, z - b⟫_ℝ ≤ ‖v₂‖ * ‖z - b‖ := real_inner_le_norm _ _
            _ ≤ (‖v₂‖ + 1) * ‖z - b‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
            _ ≤ (‖v₂‖ + 1) * (r₂ / 2 / (‖v₂‖ + 1)) :=
              mul_le_mul_of_nonneg_left hzb_small.le (by positivity)
            _ = r₂ / 2 := mul_div_cancel₀ _ (by positivity)
          rw [EReal.coe_le_coe_iff]
          linarith [mul_nonneg hε.le (norm_nonneg (z - b))]
    · have hgd : dist (gradient h a) (gradient h un) < (1 : ℝ) / ((n : ℝ) + 1) / 2 :=
        Metric.mem_ball.1 (hr_uU (hcb_ru (Metric.ball_subset_closedBall ha_ball))).2.1
      rw [hgrad_un, dist_eq_norm] at hgd
      rw [dist_eq_norm, show v₁ + v₂ - dn = (gradient h a - dn) - (a - un) by dsimp [v₁]; abel]
      linarith [norm_sub_le (gradient h a - dn) (a - un), add_halves ((1 : ℝ) / ((n : ℝ) + 1)),
        show εt ≤ (1 : ℝ) / ((n : ℝ) + 1) / 2 from
          ((min_le_left _ _).trans (min_le_right _ _))]
  choose an bn v₁n v₂n ha_u hb_u hv₁ ha_val hv₂ hb_val hsum_d using hstep
  have ha_lim := tendsto_of_dist_lt_one_div ha_u (hu.comp (tendsto_add_atTop_nat N))
  have hb_lim := tendsto_of_dist_lt_one_div hb_u (hu.comp (tendsto_add_atTop_nat N))
  have ha_val_lim := tendsto_of_dist_lt_one_div ha_val (hval_split.1.comp (tendsto_add_atTop_nat N))
  have hb_val_lim := tendsto_of_dist_lt_one_div hb_val (hval_split.2.comp (tendsto_add_atTop_nat N))
  have hsum_lim := tendsto_of_dist_lt_one_div hsum_d (hd.comp (tendsto_add_atTop_nat N))
  have hv_bdd : BddAbove (range fun n ↦ ‖v₁n n‖) := by
    by_contra hnot
    have hex_sub : ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun k ↦ ‖v₁n (φ k)‖) atTop atTop := by
      have hstep_sub : ∀ (M : ℝ) (N₀ : ℕ), ∃ m ≥ N₀, M ≤ ‖v₁n m‖ := by
        intro M N₀
        by_contra hnone
        push Not at hnone
        let B : ℝ := max M ((Finset.range (N₀ + 1)).sup'
          ⟨0, Finset.mem_range.2 (Nat.zero_lt_succ N₀)⟩ fun i ↦ ‖v₁n i‖)
        apply hnot
        refine ⟨B, ?_⟩
        rintro _ ⟨i, rfl⟩
        by_cases hi : i < N₀
        · exact (Finset.le_sup' (fun j ↦ ‖v₁n j‖)
            (Finset.mem_range.2 (hi.trans (Nat.lt_succ_self N₀)))).trans (le_max_right _ _)
        · exact (hnone i (not_lt.1 hi)).le.trans (le_max_left _ _)
      have h0 := hstep_sub 1 0
      have hex_next : ∀ (k p : ℕ), ∃ m ≥ p + 1, (k : ℝ) + 2 ≤ ‖v₁n m‖ := fun k p ↦
        hstep_sub ((k : ℝ) + 2) (p + 1)
      let φ : ℕ → ℕ := Nat.rec h0.choose fun k p ↦ (hex_next k p).choose
      have hφ_strict : StrictMono φ := strictMono_nat_of_lt_succ fun k ↦
        (hex_next k (φ k)).choose_spec.1
      have hφ_ge : ∀ k : ℕ, (k : ℝ) + 1 ≤ ‖v₁n (φ k)‖ := fun k ↦ by
        cases k with
        | zero => simpa [φ] using h0.choose_spec.2
        | succ m =>
          have h1 := (hex_next m (φ m)).choose_spec.2
          push_cast; linarith
      refine ⟨φ, hφ_strict, tendsto_atTop_mono hφ_ge ?_⟩
      exact tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    rcases hex_sub with ⟨φ, hφ, hnorm_top⟩
    obtain ⟨K, hK⟩ := eventually_atTop.1 (tendsto_atTop.1 hnorm_top 1)
    let ψ := fun k ↦ φ (k + K)
    have hψ_pos (k : ℕ) : 0 < ‖v₁n (ψ k)‖ :=
      lt_of_lt_of_le zero_lt_one (hK (k + K) (Nat.le_add_left K k))
    have hψ_top : Tendsto (fun k ↦ ‖v₁n (ψ k)‖) atTop atTop :=
      hnorm_top.comp (tendsto_add_atTop_nat K)
    have hunit_bd (k : ℕ) : (‖v₁n (ψ k)‖⁻¹ • v₁n (ψ k)) ∈ Metric.closedBall (0 : H) 1 := by
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg
        (inv_nonneg.2 (hψ_pos k).le), inv_mul_cancel₀ (hψ_pos k).ne']
    obtain ⟨v₀, hv₀_cb, η, hη, hv₀_lim⟩ :=
      (isCompact_closedBall (0 : H) 1).tendsto_subseq hunit_bd
    have hv₀_norm : ‖v₀‖ = 1 :=
      tendsto_nhds_unique hv₀_lim.norm (tendsto_const_nhds.congr fun k ↦ by
        simp only [Function.comp_apply, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.2 (hψ_pos (η k)).le),
          inv_mul_cancel₀ (hψ_pos (η k)).ne'])
    have hψ_tend : Tendsto ψ atTop atTop := hφ.tendsto_atTop.comp (tendsto_add_atTop_nat K)
    have hv₀_h1 : v₀ ∈ innerHorizonSubdiff f₁ xBar :=
      mem_innerHorizonSubdiff_of_rescaled_seq ⟨hbot₁, htop₁⟩ (fun k ↦ hψ_pos (η k))
        (hψ_top.comp hη.tendsto_atTop)
        (ha_lim.comp (hψ_tend.comp hη.tendsto_atTop))
        (ha_val_lim.comp (hψ_tend.comp hη.tendsto_atTop))
        (fun k ↦ hv₁ (ψ (η k))) hv₀_lim
    have hsum_scaled : Tendsto (fun k ↦ ‖v₁n (ψ (η k))‖⁻¹ • (v₁n (ψ (η k)) + v₂n (ψ (η k))))
        atTop (𝓝 (0 : H)) := by
      simpa using (tendsto_inv_atTop_zero.comp (hψ_top.comp hη.tendsto_atTop)).smul
        (hsum_lim.comp (hψ_tend.comp hη.tendsto_atTop))
    have hv₂_lim : Tendsto (fun k ↦ ‖v₁n (ψ (η k))‖⁻¹ • v₂n (ψ (η k))) atTop (𝓝 (-v₀)) := by
      have heq : (fun k ↦ ‖v₁n (ψ (η k))‖⁻¹ • v₂n (ψ (η k))) =
          fun k ↦ ‖v₁n (ψ (η k))‖⁻¹ • (v₁n (ψ (η k)) + v₂n (ψ (η k))) -
            ‖v₁n (ψ (η k))‖⁻¹ • v₁n (ψ (η k)) := funext fun k ↦ by
        rw [smul_add]; abel
      rw [heq]
      simpa [zero_sub] using hsum_scaled.sub hv₀_lim
    have hv₀_h2 : -v₀ ∈ innerHorizonSubdiff f₂ xBar :=
      mem_innerHorizonSubdiff_of_rescaled_seq ⟨hbot₂, htop₂⟩ (fun k ↦ hψ_pos (η k))
        (hψ_top.comp hη.tendsto_atTop)
        (hb_lim.comp (hψ_tend.comp hη.tendsto_atTop))
        (hb_val_lim.comp (hψ_tend.comp hη.tendsto_atTop))
        (fun k ↦ hv₂ (ψ (η k))) hv₂_lim
    have hv₀_0 := hqual v₀ hv₀_h1 hv₀_h2
    rw [hv₀_0, norm_zero] at hv₀_norm
    norm_num at hv₀_norm
  obtain ⟨R, hR⟩ := hv_bdd
  have hv₁_ball : ∀ n, v₁n n ∈ Metric.closedBall (0 : H) (max R 0) := fun n ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (hR ⟨n, rfl⟩).trans (le_max_left _ _)
  obtain ⟨w₁, _, φ, hφ, hw₁_lim⟩ :=
    (isCompact_closedBall (0 : H) (max R 0)).tendsto_subseq hv₁_ball
  let w₂ : H := g - w₁
  have hw₂_lim : Tendsto (fun k ↦ v₂n (φ k)) atTop (𝓝 w₂) := by
    have heq : (fun k ↦ v₂n (φ k)) = fun k ↦ (v₁n (φ k) + v₂n (φ k)) - v₁n (φ k) :=
      funext fun k ↦ by abel
    rw [heq]
    exact (hsum_lim.comp hφ.tendsto_atTop).sub hw₁_lim
  exact ⟨w₁, mem_innerLimitingSubdiff_iff_exists_seq.2
      ⟨hbot₁, htop₁, an ∘ φ, v₁n ∘ φ, fun k ↦ hv₁ (φ k), ha_lim.comp hφ.tendsto_atTop,
        ha_val_lim.comp hφ.tendsto_atTop, hw₁_lim⟩,
    w₂, mem_innerLimitingSubdiff_iff_exists_seq.2
      ⟨hbot₂, htop₂, bn ∘ φ, v₂n ∘ φ, fun k ↦ hv₂ (φ k), hb_lim.comp hφ.tendsto_atTop,
        hb_val_lim.comp hφ.tendsto_atTop, hw₂_lim⟩,
    by simp [w₂]⟩

/-! ### Sharpness Witness Without Horizon Qualification -/

/-- Sharpness witness for `innerLimitingSubdiff_add_subset_of_innerHorizonSubdiff`: for
`f₁ t = -√|t|` and `f₂ = charIndicator {0}` on `ℝ`, both `f₁` and `f₂` are locally lower
semicontinuous at `0` and `0 ∈ innerLimitingSubdiff (f₁ + f₂) 0`, whereas
`innerLimitingSubdiff f₁ 0 = ∅` so the sum rule fails when the horizon qualification fails. -/
theorem not_innerLimitingSubdiff_add_subset_without_horizon_qual :
    let f₁ : ℝ → EReal := fun t ↦ ((-Real.sqrt |t| : ℝ) : EReal)
    let f₂ : ℝ → EReal := charIndicator {(0 : ℝ)}
    IsLocallyLowerSemicontinuousAt f₁ 0 ∧ IsLocallyLowerSemicontinuousAt f₂ 0 ∧
      (0 : ℝ) ∈ innerLimitingSubdiff (fun t ↦ f₁ t + f₂ t) 0 ∧
      (0 : ℝ) ∉ innerLimitingSubdiff f₁ 0 + innerLimitingSubdiff f₂ 0 := by
  intro f₁ f₂
  have hf₁ : IsLocallyLowerSemicontinuousAt f₁ 0 := by
    have hcont : Continuous fun t : ℝ ↦ ((-Real.sqrt |t| : ℝ) : EReal) :=
      EReal.continuous_coe_iff.2 (Real.continuous_sqrt.comp continuous_abs).neg
    exact hcont.lowerSemicontinuous.isLocallyLowerSemicontinuousAt
      (EReal.coe_ne_bot _) (EReal.coe_ne_top _)
  have hf₂ : IsLocallyLowerSemicontinuousAt f₂ 0 :=
    isLocallyLowerSemicontinuousAt_charIndicator rfl
      ⟨1, zero_lt_one, isClosed_singleton.inter Metric.isClosed_closedBall⟩
  have hmin : IsLocalMin (fun t ↦ f₁ t + f₂ t) 0 := by
    refine Filter.Eventually.of_forall fun t ↦ ?_
    by_cases ht : t = 0
    · simp [ht, f₁, f₂]
    · simp [f₁, f₂, charIndicator_of_notMem (Set.mem_singleton_iff.not.2 ht)]
  have h0_sum : (0 : ℝ) ∈ innerLimitingSubdiff (fun t ↦ f₁ t + f₂ t) 0 := by
    rw [mem_innerLimitingSubdiff_iff, map_zero]
    exact zero_mem_limitingSubdiff_of_isLocalMin (by simp [f₁, f₂]) (by simp [f₁, f₂]) hmin
  have hf₁_empty : innerLimitingSubdiff f₁ 0 = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun v hv ↦ ?_
    rw [mem_innerLimitingSubdiff_iff_exists_seq] at hv
    rcases hv with ⟨_, _, u, d, hfre, hu, _, hd⟩
    have hd_abs : ∀ n, u n ≠ 0 → |d n| = 1 / (2 * Real.sqrt |u n|) := fun n hun ↦ by
      let c : ℝ := if 0 < u n then -(1 / (2 * Real.sqrt (u n))) else 1 / (2 * Real.sqrt (-u n))
      have hderiv : HasDerivAt (fun t : ℝ ↦ -Real.sqrt |t|) c (u n) := by
        rcases lt_or_gt_of_ne hun with hlt | hgt
        · have hc_val : c = 1 / (2 * Real.sqrt (-u n)) := by
            dsimp [c]; split_ifs with hpos
            · exact False.elim (hlt.asymm hpos)
            · rfl
          rw [hc_val]
          have hneg : 0 < -u n := neg_pos.2 hlt
          have hcongr : (fun t : ℝ ↦ -Real.sqrt |t|) =ᶠ[𝓝 (u n)] fun t ↦ -Real.sqrt (-t) :=
            Filter.Eventually.mono (isOpen_Iio.mem_nhds hlt) fun t ht ↦ by
              simp [abs_of_neg (Set.mem_Iio.1 ht)]
          have hd_neg := ((Real.hasDerivAt_sqrt hneg.ne').comp (u n)
            (hasDerivAt_id (u n)).neg).neg
          exact (hd_neg.congr_of_eventuallyEq hcongr).congr_deriv (by ring)
        · have hc_val : c = -(1 / (2 * Real.sqrt (u n))) := by
            dsimp [c]; split_ifs with hpos
            · rfl
            · exact False.elim (hpos hgt)
          rw [hc_val]
          have hcongr : (fun t : ℝ ↦ -Real.sqrt |t|) =ᶠ[𝓝 (u n)] fun t ↦ -Real.sqrt t :=
            Filter.Eventually.mono (isOpen_Ioi.mem_nhds hgt) fun t ht ↦ by
              simp [abs_of_pos (Set.mem_Ioi.1 ht)]
          have hd_pos := (Real.hasDerivAt_sqrt hgt.ne').neg
          exact (hd_pos.congr_of_eventuallyEq hcongr).congr_deriv (by ring)
      have hc_eq : d n = c := by
        have hle_c : ∀ ε > (0 : ℝ), d n ≤ c + 2 * ε := fun ε hε ↦ by
          obtain ⟨δ₁, hδ₁, hball₁⟩ := (mem_innerFrechetSubdiff_iff_exists_pos.1 (hfre n)).2.2 ε hε
          obtain ⟨δ₂, hδ₂, hball₂⟩ := Metric.mem_nhds_iff.1 (hderiv.hasFDerivAt.isLittleO.bound hε)
          let t : ℝ := min (δ₁ / 2) (δ₂ / 2)
          have ht : 0 < t := lt_min (half_pos hδ₁) (half_pos hδ₂)
          have ht_lt₁ : t < δ₁ := (min_le_left _ _).trans_lt (half_lt_self hδ₁)
          have ht_lt₂ : t < δ₂ := (min_le_right _ _).trans_lt (half_lt_self hδ₂)
          have h1 := hball₁ (u n + t) (by simpa [Real.norm_eq_abs, abs_of_pos ht] using ht_lt₁)
          have h2 := hball₂ (Metric.mem_ball.2 (by
            rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos ht]; exact ht_lt₂))
          simp only [Set.mem_ofPred_eq, f₁, EReal.toReal_coe, EReal.coe_le_coe_iff,
            add_sub_cancel_left, Real.norm_eq_abs, abs_of_pos ht] at h1 h2
          rw [RCLike.inner_apply, conj_trivial] at h1
          rw [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, mul_comm t c] at h2
          have h2u : -Real.sqrt |u n + t| - -Real.sqrt |u n| - c * t ≤ ε * t := (abs_le.1 h2).2
          have hmul : t * d n ≤ t * (c + 2 * ε) := by linarith
          exact (mul_le_mul_iff_right₀ ht).1 hmul
        have hge_c : ∀ ε > (0 : ℝ), c ≤ d n + 2 * ε := fun ε hε ↦ by
          obtain ⟨δ₁, hδ₁, hball₁⟩ := (mem_innerFrechetSubdiff_iff_exists_pos.1 (hfre n)).2.2 ε hε
          obtain ⟨δ₂, hδ₂, hball₂⟩ := Metric.mem_nhds_iff.1 (hderiv.hasFDerivAt.isLittleO.bound hε)
          let t : ℝ := min (δ₁ / 2) (δ₂ / 2)
          have ht : 0 < t := lt_min (half_pos hδ₁) (half_pos hδ₂)
          have ht_lt₁ : t < δ₁ := (min_le_left _ _).trans_lt (half_lt_self hδ₁)
          have ht_lt₂ : t < δ₂ := (min_le_right _ _).trans_lt (half_lt_self hδ₂)
          have h1 := hball₁ (u n - t) (by
            simpa [Real.norm_eq_abs, abs_neg, abs_of_pos ht] using ht_lt₁)
          have h2 := hball₂ (Metric.mem_ball.2 (by
            rw [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos ht]; exact ht_lt₂))
          simp only [Set.mem_ofPred_eq, f₁, EReal.toReal_coe, EReal.coe_le_coe_iff,
            sub_sub_cancel_left, Real.norm_eq_abs, abs_neg, abs_of_pos ht] at h1 h2
          rw [RCLike.inner_apply, conj_trivial] at h1
          rw [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul] at h2
          have h2l : -(ε * t) ≤ -Real.sqrt |u n - t| - -Real.sqrt |u n| - (-t) * c :=
            (abs_le.1 h2).1
          have h3 : -Real.sqrt |u n - t| + Real.sqrt |u n| + t * c ≤ ε * t := by
            nlinarith [mul_neg c t, mul_comm c t, (abs_le.1 h2).2]
          have h4 : -Real.sqrt |u n| - t * d n - ε * t ≤ -Real.sqrt |u n - t| := by
            nlinarith [neg_mul t (d n), h1]
          have hmul : t * c ≤ t * (d n + 2 * ε) := by
            have h5 : t * d n + ε * t ≥ Real.sqrt |u n - t| - Real.sqrt |u n| := by linarith
            linarith [h3, h5]
          exact (mul_le_mul_iff_right₀ ht).1 hmul
        exact le_antisymm
          (le_of_forall_pos_le_add fun ε hε ↦ by linarith [hle_c (ε / 2) (half_pos hε)])
          (le_of_forall_pos_le_add fun ε hε ↦ by linarith [hge_c (ε / 2) (half_pos hε)])
      rcases lt_or_gt_of_ne hun with hlt | hgt
      · have hc_val : c = 1 / (2 * Real.sqrt (-u n)) := by
          dsimp [c]; split_ifs with hpos
          · exact False.elim (hlt.asymm hpos)
          · rfl
        rw [hc_eq, hc_val, abs_of_neg hlt, abs_of_nonneg (by positivity)]
      · have hc_val : c = -(1 / (2 * Real.sqrt (u n))) := by
          dsimp [c]; split_ifs with hpos
          · rfl
          · exact False.elim (hpos hgt)
        rw [hc_eq, hc_val, abs_of_pos hgt, abs_neg, abs_of_nonneg (by positivity)]
    have hu_nz : ∀ n, u n ≠ 0 := fun n h0 ↦ by
      obtain ⟨δ, hδ, hball⟩ := (mem_innerFrechetSubdiff_iff_exists_pos.1 (hfre n)).2.2 1 zero_lt_one
      let t : ℝ := min (δ / 2) ((|d n| + 2)⁻¹ ^ 2)
      have ht : 0 < t := lt_min (half_pos hδ) (by positivity)
      have ht_lt : t < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
      have h1 := hball t (by simpa [h0, Real.norm_eq_abs, abs_of_pos ht] using ht_lt)
      simp only [f₁, h0, abs_zero, Real.sqrt_zero, neg_zero, EReal.coe_zero, EReal.toReal_zero,
        zero_add, sub_zero, abs_of_pos ht, EReal.coe_le_coe_iff] at h1
      rw [RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, abs_of_pos ht] at h1
      have hneg_lt : Real.sqrt t ≤ (|d n| + 1) * t := by
        nlinarith [neg_le_abs (d n), le_abs_self (d n)]
      have hsq_ge : Real.sqrt t ≤ (|d n| + 1) * (Real.sqrt t) ^ 2 := by
        rwa [Real.sq_sqrt ht.le]
      have hsq_pos : 0 < Real.sqrt t := Real.sqrt_pos.2 ht
      have h1' : 1 ≤ (|d n| + 1) * Real.sqrt t := (mul_le_mul_iff_right₀ hsq_pos).1 (by linarith)
      have h2' : Real.sqrt t ≤ 1 / (|d n| + 2) :=
        (Real.sqrt_le_sqrt (min_le_right _ _)).trans_eq (by
          rw [Real.sqrt_sq (by positivity), one_div])
      have h3' : 1 ≤ (|d n| + 1) / (|d n| + 2) := by
        calc 1 ≤ (|d n| + 1) * Real.sqrt t := h1'
          _ ≤ (|d n| + 1) * (1 / (|d n| + 2)) := mul_le_mul_of_nonneg_left h2' (by positivity)
          _ = (|d n| + 1) / (|d n| + 2) := by ring
      rw [le_div_iff₀ (by positivity)] at h3'
      linarith
    have hlim_abs : Tendsto (fun n ↦ |d n|) atTop (𝓝 |v|) := hd.abs
    have hu_small : ∀ᶠ n in atTop, 2 * Real.sqrt |u n| < 1 / (|v| + 2) := by
      have hlim_s : Tendsto (fun n ↦ 2 * Real.sqrt |u n|) atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds.mul ((hu.abs).sqrt))
      exact hlim_s.eventually (Iio_mem_nhds (by positivity))
    obtain ⟨n, hn_s, hn_d⟩ :=
      (hu_small.and (hlim_abs.eventually (Metric.ball_mem_nhds |v| zero_lt_one))).exists
    have hd_bd : |d n| < |v| + 1 := by
      rw [Real.dist_eq] at hn_d
      linarith [(abs_lt.1 hn_d).2]
    have hpos_s : 0 < 2 * Real.sqrt |u n| := by
      have : 0 < |u n| := abs_pos.2 (hu_nz n)
      positivity
    have hinv : |v| + 2 < 1 / (2 * Real.sqrt |u n|) := by
      rw [lt_div_iff₀ hpos_s]
      rw [lt_div_iff₀ (by positivity : (0 : ℝ) < |v| + 2)] at hn_s
      linarith
    rw [← hd_abs n (hu_nz n)] at hinv
    linarith
  refine ⟨hf₁, hf₂, h0_sum, ?_⟩
  simp [hf₁_empty]

end HorizonSumRule

end VariationalAnalysis
