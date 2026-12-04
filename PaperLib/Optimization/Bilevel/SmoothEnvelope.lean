/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.Bilevel.LevelBoundedness
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.Calculus

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Smooth Parametric Envelopes and Danskin Differentiability at Singleton Optima

Reusable optimization infrastructure for parametric extended-real value functions on real normed
and inner product spaces:

1. **Danskin's envelope theorem at a singleton minimizer**:
   nearby infimum attainment and selector convergence `Tendsto yStar (𝓝 x₀) (𝓝 y₀)` without
   requiring uniqueness of minimizers in a neighborhood of `x₀`, strict Fréchet differentiability
   `HasStrictFDerivAt` (plus `HasFDerivAt` and `HasGradientAt`) of `x ↦ (⨅ y : F, g (x, y)).toReal`,
   and chain-rule composition `x ↦ (⨅ y : F, Φ ((x, r x), y)).toReal` with a strictly
   differentiable inner value function `r : E → ℝ`.
2. **Parametric sup-marginal dual**:
   dual maximizer convergence, strict Fréchet differentiability, and inner value-function
   composition for `x ↦ (⨆ y : F, h (x, y)).toReal`.
3. **Concrete Danskin witnesses on `ℝ × ℝ`**:
   a positive witness with non-unique nearby minimizers (`(y ^ 2 - x) ^ 2 + x`) admitting
   `HasStrictFDerivAt` at `0`, and a double-well failure when uniqueness at `x₀` fails.

## Main declarations

- `Optimization.Bilevel.exists_minimizer_near_of_unique`,
  `Optimization.Bilevel.tendsto_minimizer_of_unique`,
  `Optimization.Bilevel.hasStrictFDerivAt_iInf_of_unique`,
  `Optimization.Bilevel.hasFDerivAt_iInf_of_unique`,
  `Optimization.Bilevel.hasGradientAt_iInf_of_unique`,
  `Optimization.Bilevel.hasStrictFDerivAt_iInf_of_unique_of_contDiff`,
  `Optimization.Bilevel.hasStrictFDerivAt_iInf_comp`.
- `Optimization.Bilevel.tendsto_maximizer_of_unique`,
  `Optimization.Bilevel.hasStrictFDerivAt_iSup_of_unique`,
  `Optimization.Bilevel.hasFDerivAt_iSup_of_unique`,
  `Optimization.Bilevel.hasGradientAt_iSup_of_unique`,
  `Optimization.Bilevel.hasStrictFDerivAt_iSup_comp`.
- `Optimization.Bilevel.hasStrictFDerivAt_iInf_nonunique_near_witness`,
  `Optimization.Bilevel.not_differentiableAt_iInf_double_well_witness`.
-/

noncomputable section

open Filter Set Topology
open scoped InnerProductSpace

namespace Optimization.Bilevel

/-! ### Section 1: Danskin's Envelope Theorem at a Singleton Minimizer -/

section DanskinSingletonMin

private lemma bot_lt_of_mem_or_notMem {E F : Type*} {g : E × F → EReal} {D : Set (E × F)}
    {φ : E × F → ℝ} (hg_eq : ∀ p ∈ D, g p = (φ p : EReal)) (hg_top : ∀ p ∉ D, g p = ⊤)
    (p : E × F) : ⊥ < g p := by
  by_cases hp : p ∈ D
  · rw [hg_eq p hp]
    exact EReal.bot_lt_coe (φ p)
  · rw [hg_top p hp]
    exact bot_lt_top

/-- **Nearby infimum attainment**: under local uniform level-boundedness at `x₀`, joint lower
semicontinuity, and `C^1` smoothness on an open domain `D` containing `(x₀, y₀)`, for `x`
sufficiently close to `x₀`, `g (x, ·)` attains its finite global minimum on `F`. -/
public theorem exists_minimizer_near_of_unique {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {g : E × F → EReal} {D : Set (E × F)} {φ : E × F → ℝ} {x₀ : E} {y₀ : F}
    (hD : IsOpen D) (hp₀ : (x₀, y₀) ∈ D) (hφ : ContDiffOn ℝ 1 φ D)
    (hg_eq : ∀ p ∈ D, g p = (φ p : EReal)) (hg_top : ∀ p ∉ D, g p = ⊤)
    (hg_lb : ∀ α : ℝ, ∃ V ∈ 𝓝 x₀, ∃ R : ℝ,
      ∀ x ∈ V, ∀ y : F, g (x, y) ≤ (α : EReal) → ‖y‖ ≤ R)
    (hg_lsc : LowerSemicontinuous g) :
    ∀ᶠ x in 𝓝 x₀, ∃ y : F, (∀ z : F, g (x, y) ≤ g (x, z)) ∧
      (⨅ z : F, g (x, z)) = g (x, y) ∧ (⨅ z : F, g (x, z)) ≠ ⊤ ∧
      (⨅ z : F, g (x, z)) ≠ ⊥ := by
  set α : ℝ := φ (x₀, y₀) + 1
  obtain ⟨V, hV, R, hbound⟩ := hg_lb α
  have hpair_cont : ContinuousAt (fun x : E ↦ (x, y₀)) x₀ :=
    (continuous_id.prodMk continuous_const).continuousAt
  have hD_ev : ∀ᶠ x in 𝓝 x₀, (x, y₀) ∈ D := hpair_cont.preimage_mem_nhds (hD.mem_nhds hp₀)
  have hφ_cont : ContinuousAt (fun x : E ↦ φ (x, y₀)) x₀ :=
    ContinuousAt.comp (x := x₀) (hφ.continuousOn.continuousAt (hD.mem_nhds hp₀)) hpair_cont
  have hφ_ev : ∀ᶠ x in 𝓝 x₀, φ (x, y₀) < α :=
    (tendsto_order.1 hφ_cont.tendsto).2 α (by dsimp only [α]; linarith)
  filter_upwards [hV, hD_ev, hφ_ev] with x hxV hxD hxφ
  have hlsc_x : LowerSemicontinuous (fun y ↦ g (x, y)) :=
    hg_lsc.comp (continuous_const.prodMk continuous_id)
  have hbot_x : ∀ y : F, ⊥ < g (x, y) := fun y ↦ bot_lt_of_mem_or_notMem hg_eq hg_top (x, y)
  have hy₀_le : g (x, y₀) ≤ (α : EReal) := by
    rw [hg_eq (x, y₀) hxD, EReal.coe_le_coe_iff]
    exact hxφ.le
  exact exists_isMin_of_bounded_sublevel hlsc_x hbot_x ⟨y₀, hy₀_le⟩ (fun y hy ↦ hbound x hxV y hy)

/-- **Minimizer convergence at a singleton optimum**: if `y₀` is the unique global minimizer of
`g (x₀, ·)`, then any selector `yStar : E → F` of global minimizers near `x₀` satisfies
`Tendsto yStar (𝓝 x₀) (𝓝 y₀)`—without requiring uniqueness of minimizers for `x ≠ x₀`. -/
public theorem tendsto_minimizer_of_unique {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {g : E × F → EReal} {D : Set (E × F)} {φ : E × F → ℝ} {x₀ : E} {y₀ : F}
    (hD : IsOpen D) (hp₀ : (x₀, y₀) ∈ D) (hφ : ContDiffOn ℝ 1 φ D)
    (hg_eq : ∀ p ∈ D, g p = (φ p : EReal))
    (hg_lb : ∀ α : ℝ, ∃ V ∈ 𝓝 x₀, ∃ R : ℝ,
      ∀ x ∈ V, ∀ y : F, g (x, y) ≤ (α : EReal) → ‖y‖ ≤ R)
    (hg_lsc : LowerSemicontinuous g)
    (hg_uniq : ∀ y : F, y ≠ y₀ → g (x₀, y₀) < g (x₀, y))
    {yStar : E → F} (hyStar : ∀ᶠ x in 𝓝 x₀, ∀ y : F, g (x, yStar x) ≤ g (x, y)) :
    Tendsto yStar (𝓝 x₀) (𝓝 y₀) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  set α₀ : ℝ := φ (x₀, y₀) + 1
  obtain ⟨V₀, hV₀, R₀, hbound⟩ := hg_lb α₀
  have hpair_cont : ContinuousAt (fun x : E ↦ (x, y₀)) x₀ :=
    (continuous_id.prodMk continuous_const).continuousAt
  have hD_ev : ∀ᶠ x in 𝓝 x₀, (x, y₀) ∈ D := hpair_cont.preimage_mem_nhds (hD.mem_nhds hp₀)
  have hφ_cont : ContinuousAt (fun x : E ↦ φ (x, y₀)) x₀ :=
    ContinuousAt.comp (x := x₀) (hφ.continuousOn.continuousAt (hD.mem_nhds hp₀)) hpair_cont
  let K : Set F := Metric.closedBall (0 : F) R₀ \ Metric.ball y₀ ε
  rcases K.eq_empty_or_nonempty with hK_empty | hK_ne
  · have hφ_ev : ∀ᶠ x in 𝓝 x₀, φ (x, y₀) < α₀ :=
      (tendsto_order.1 hφ_cont.tendsto).2 α₀ (by dsimp only [α₀]; linarith)
    filter_upwards [hV₀, hD_ev, hφ_ev, hyStar] with x hxV₀ hxD hxφ hmin
    have hle : g (x, yStar x) ≤ (α₀ : EReal) :=
      (hmin y₀).trans (by rw [hg_eq (x, y₀) hxD, EReal.coe_le_coe_iff]; exact hxφ.le)
    have hcb : yStar x ∈ Metric.closedBall (0 : F) R₀ := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hbound x hxV₀ (yStar x) hle
    by_contra hnot
    have hmemK : yStar x ∈ K := ⟨hcb, hnot⟩
    rw [hK_empty] at hmemK
    exact hmemK
  · have hK_comp : IsCompact K := (isCompact_closedBall (0 : F) R₀).diff Metric.isOpen_ball
    have hlsc₀ : LowerSemicontinuous (fun y ↦ g (x₀, y)) :=
      hg_lsc.comp (continuous_const.prodMk continuous_id)
    obtain ⟨y₁, hy₁K, hy₁_min⟩ := (hlsc₀.lowerSemicontinuousOn K).exists_isMinOn hK_ne hK_comp
    have hy₁_ne : y₁ ≠ y₀ := fun heq ↦ hy₁K.2 (heq ▸ Metric.mem_ball_self hε)
    have hlt₁ : g (x₀, y₀) < g (x₀, y₁) := hg_uniq y₁ hy₁_ne
    obtain ⟨m, hm_gt, hm_lt⟩ : ∃ m : ℝ, φ (x₀, y₀) < m ∧ (m : EReal) < g (x₀, y₁) := by
      induction hgy₁ : g (x₀, y₁) with
      | bot =>
        rw [hg_eq (x₀, y₀) hp₀, hgy₁] at hlt₁
        exact False.elim (not_lt_bot hlt₁)
      | top => exact ⟨φ (x₀, y₀) + 1, by linarith, EReal.coe_lt_top _⟩
      | coe r =>
        rw [hg_eq (x₀, y₀) hp₀, hgy₁, EReal.coe_lt_coe_iff] at hlt₁
        exact ⟨(φ (x₀, y₀) + r) / 2, by linarith, EReal.coe_lt_coe_iff.2 (by linarith)⟩
    have hK_gt : ∀ y ∈ K, (m : EReal) < g (x₀, y) := fun y hy ↦
      hm_lt.trans_le (hy₁_min hy)
    have hK_closed : IsClosed K := Metric.isClosed_closedBall.sdiff Metric.isOpen_ball
    have hcov : ∀ y : F, ∃ U : Set E, ∃ W : Set F,
        IsOpen U ∧ x₀ ∈ U ∧ IsOpen W ∧ y ∈ W ∧
        (∀ x ∈ U, ∀ z ∈ W, z ∈ K → (m : EReal) < g (x, z)) := by
      intro y
      by_cases hyK : y ∈ K
      · have hnhds : g ⁻¹' Set.Ioi (m : EReal) ∈ 𝓝 (x₀, y) :=
          hg_lsc (x₀, y) (m : EReal) (hK_gt y hyK)
        rw [nhds_prod_eq] at hnhds
        obtain ⟨U₀, hU₀, W₀, hW₀, hUW⟩ := Filter.mem_prod_iff.1 hnhds
        obtain ⟨U, hUU₀, hU_open, hx₀U⟩ := mem_nhds_iff.1 hU₀
        obtain ⟨W, hWW₀, hW_open, hyW⟩ := mem_nhds_iff.1 hW₀
        exact ⟨U, W, hU_open, hx₀U, hW_open, hyW,
          fun x hx z hz _ ↦ hUW (Set.mk_mem_prod (hUU₀ hx) (hWW₀ hz))⟩
      · exact ⟨Set.univ, Kᶜ, isOpen_univ, trivial, hK_closed.isOpen_compl, hyK,
          fun _ _ z hz hzK ↦ False.elim (hz hzK)⟩
    choose U W hU_open hx₀U hW_open hyW hUW using hcov
    obtain ⟨s, hs⟩ := hK_comp.elim_finite_subcover W hW_open
      (fun y _ ↦ Set.mem_iUnion.2 ⟨y, hyW y⟩)
    let U_cov : Set E := ⋂ y ∈ s, U y
    have hU_cov : U_cov ∈ 𝓝 x₀ :=
      (Filter.biInter_mem s.finite_toSet).2 fun y _ ↦ (hU_open y).mem_nhds (hx₀U y)
    have hφ_ev : ∀ᶠ x in 𝓝 x₀, φ (x, y₀) < min α₀ m :=
      (tendsto_order.1 hφ_cont.tendsto).2 (min α₀ m) (lt_min (by dsimp only [α₀]; linarith) hm_gt)
    filter_upwards [hV₀, hU_cov, hD_ev, hφ_ev, hyStar] with x hxV₀ hxU hxD hxφ hmin
    have hlt_min : g (x, yStar x) < ((min α₀ m : ℝ) : EReal) :=
      (hmin y₀).trans_lt (by rw [hg_eq (x, y₀) hxD, EReal.coe_lt_coe_iff]; exact hxφ)
    have hle_α : g (x, yStar x) ≤ (α₀ : EReal) :=
      hlt_min.le.trans (EReal.coe_le_coe_iff.2 (min_le_left α₀ m))
    have hcb : yStar x ∈ Metric.closedBall (0 : F) R₀ := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hbound x hxV₀ (yStar x) hle_α
    by_contra hnot
    have hmemK : yStar x ∈ K := ⟨hcb, hnot⟩
    obtain ⟨y, hys, hyW_mem⟩ := Set.mem_iUnion₂.1 (hs hmemK)
    have hxUy : x ∈ U y := (Set.mem_iInter₂.1 hxU) y hys
    have hm_lt_star : (m : EReal) < g (x, yStar x) := hUW y x hxUy (yStar x) hyW_mem hmemK
    exact not_lt_of_ge (hlt_min.le.trans (EReal.coe_le_coe_iff.2 (min_le_right α₀ m))) hm_lt_star

/-- **Danskin's envelope theorem at a singleton minimizer (strict Fréchet derivative)**:
under local uniform level-boundedness at `x₀`, joint lower semicontinuity, `C^1` smoothness on an
open domain `D` containing `(x₀, y₀)`, and uniqueness of the global minimizer `y₀` of `g (x₀, ·)`
(without requiring uniqueness of minimizers for `x ≠ x₀`), the marginal value function
`v x = (⨅ y : F, g (x, y)).toReal` is strictly Fréchet differentiable at `x₀` with derivative
`(fderiv ℝ φ (x₀, y₀)).comp (ContinuousLinearMap.inl ℝ E F)`. -/
public theorem hasStrictFDerivAt_iInf_of_unique {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {g : E × F → EReal} {D : Set (E × F)} {φ : E × F → ℝ} {x₀ : E} {y₀ : F}
    (hD : IsOpen D) (hp₀ : (x₀, y₀) ∈ D) (hφ : ContDiffOn ℝ 1 φ D)
    (hg_eq : ∀ p ∈ D, g p = (φ p : EReal)) (hg_top : ∀ p ∉ D, g p = ⊤)
    (hg_lb : ∀ α : ℝ, ∃ V ∈ 𝓝 x₀, ∃ R : ℝ,
      ∀ x ∈ V, ∀ y : F, g (x, y) ≤ (α : EReal) → ‖y‖ ≤ R)
    (hg_lsc : LowerSemicontinuous g)
    (hg_uniq : ∀ y : F, y ≠ y₀ → g (x₀, y₀) < g (x₀, y)) :
    HasStrictFDerivAt (fun x : E ↦ (⨅ y : F, g (x, y)).toReal)
      ((fderiv ℝ φ (x₀, y₀)).comp (ContinuousLinearMap.inl ℝ E F)) x₀ := by
  classical
  let v : E → ℝ := fun x ↦ (⨅ y : F, g (x, y)).toReal
  let L : E × F →L[ℝ] ℝ := fderiv ℝ φ (x₀, y₀)
  let Lx : E →L[ℝ] ℝ := L.comp (ContinuousLinearMap.inl ℝ E F)
  have hex : ∀ᶠ x in 𝓝 x₀, ∃ y : F, (∀ z : F, g (x, y) ≤ g (x, z)) ∧
      (⨅ z : F, g (x, z)) = g (x, y) ∧ (⨅ z : F, g (x, z)) ≠ ⊤ ∧
      (⨅ z : F, g (x, z)) ≠ ⊥ :=
    exists_minimizer_near_of_unique hD hp₀ hφ hg_eq hg_top hg_lb hg_lsc
  let yStar : E → F := fun x ↦
    if hx : ∃ y : F, (∀ z : F, g (x, y) ≤ g (x, z)) ∧ (⨅ z : F, g (x, z)) = g (x, y) ∧
        (⨅ z : F, g (x, z)) ≠ ⊤ ∧ (⨅ z : F, g (x, z)) ≠ ⊥
    then hx.choose else y₀
  have hyStar_spec : ∀ᶠ x in 𝓝 x₀, (∀ z : F, g (x, yStar x) ≤ g (x, z)) ∧
      (⨅ z : F, g (x, z)) = g (x, yStar x) ∧ (⨅ z : F, g (x, z)) ≠ ⊤ ∧
      (⨅ z : F, g (x, z)) ≠ ⊥ := by
    filter_upwards [hex] with x hx
    have hyx : yStar x = hx.choose := dite_eq_left hx
    rw [hyx]
    exact hx.choose_spec
  have hyStar_tendsto : Tendsto yStar (𝓝 x₀) (𝓝 y₀) :=
    tendsto_minimizer_of_unique hD hp₀ hφ hg_eq hg_lb hg_lsc hg_uniq
      (hyStar_spec.mono fun _ hx ↦ hx.1)
  have hder : ∀ᶠ p in 𝓝 (x₀, y₀), HasFDerivAt φ (fderiv ℝ φ p) p :=
    ((hφ.differentiableOn one_ne_zero).eventually_differentiableAt (hD.mem_nhds hp₀)).mono
      fun _ hp ↦ hp.hasFDerivAt
  have hcont : ContinuousAt (fderiv ℝ φ) (x₀, y₀) :=
    (hφ.continuousOn_fderiv_of_isOpen hD le_rfl).continuousAt (hD.mem_nhds hp₀)
  rw [hasStrictFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  rw [Metric.eventually_nhds_iff_ball]
  rcases Metric.mem_nhds_iff.1
    (inter_mem (inter_mem hder (hcont <| Metric.ball_mem_nhds L hε)) (hD.mem_nhds hp₀)) with
    ⟨δ, hδpos, hδ⟩
  have hyStar_ball : ∀ᶠ x in 𝓝 x₀, yStar x ∈ Metric.ball y₀ δ :=
    hyStar_tendsto (Metric.ball_mem_nhds y₀ hδpos)
  rcases Metric.mem_nhds_iff.1
    (inter_mem (Metric.ball_mem_nhds x₀ hδpos) (inter_mem hyStar_spec hyStar_ball)) with
    ⟨δ₁, hδ₁pos, hδ₁⟩
  refine ⟨δ₁, hδ₁pos, fun ab hab ↦ ?_⟩
  rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff] at hab
  rcases hδ₁ (Metric.mem_ball.2 hab.1) with ⟨ha_ball, ⟨ha_min, ha_inf, _, _⟩, hya_ball⟩
  rcases hδ₁ (Metric.mem_ball.2 hab.2) with ⟨hb_ball, ⟨hb_min, hb_inf, _, _⟩, hyb_ball⟩
  have hmem_prod : ∀ x ∈ Metric.ball x₀ δ, ∀ y ∈ Metric.ball y₀ δ,
      (x, y) ∈ Metric.ball (x₀, y₀) δ := fun x hx y hy ↦ by
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    exact ⟨Metric.mem_ball.1 hx, Metric.mem_ball.1 hy⟩
  have hva_eq : v ab.1 = φ (ab.1, yStar ab.1) := by
    simp only [v, ha_inf, hg_eq (ab.1, yStar ab.1) (hδ (hmem_prod ab.1 ha_ball _ hya_ball)).2,
      EReal.toReal_coe]
  have hvb_eq : v ab.2 = φ (ab.2, yStar ab.2) := by
    simp only [v, hb_inf, hg_eq (ab.2, yStar ab.2) (hδ (hmem_prod ab.2 hb_ball _ hyb_ball)).2,
      EReal.toReal_coe]
  have hva_le : v ab.1 ≤ φ (ab.1, yStar ab.2) := by
    have hle := ha_min (yStar ab.2)
    rw [hg_eq (ab.1, yStar ab.1) (hδ (hmem_prod ab.1 ha_ball _ hya_ball)).2,
      hg_eq (ab.1, yStar ab.2) (hδ (hmem_prod ab.1 ha_ball _ hyb_ball)).2,
      EReal.coe_le_coe_iff] at hle
    linarith
  have hvb_le : v ab.2 ≤ φ (ab.2, yStar ab.1) := by
    have hle := hb_min (yStar ab.1)
    rw [hg_eq (ab.2, yStar ab.2) (hδ (hmem_prod ab.2 hb_ball _ hyb_ball)).2,
      hg_eq (ab.2, yStar ab.1) (hδ (hmem_prod ab.2 hb_ball _ hya_ball)).2,
      EReal.coe_le_coe_iff] at hle
    linarith
  have hmvt : ∀ y ∈ Metric.ball y₀ δ,
      ‖(φ (ab.1, y) - Lx ab.1) - (φ (ab.2, y) - Lx ab.2)‖ ≤ ε * ‖ab.1 - ab.2‖ := by
    intro y hy
    refine (convex_ball x₀ δ).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (f := fun x ↦ φ (x, y) - Lx x)
      (f' := fun x ↦ (fderiv ℝ φ (x, y) - L).comp (ContinuousLinearMap.inl ℝ E F))
      (fun x hx ↦ ?_) (fun x hx ↦ ?_) hb_ball ha_ball
    · have hpair : HasFDerivAt (fun w : E ↦ (w, y)) (ContinuousLinearMap.inl ℝ E F) x :=
        ((hasFDerivAt_id x).prodMk (hasFDerivAt_const y x)).congr_fderiv
          (ContinuousLinearMap.ext fun _ ↦ rfl)
      have hφx : HasFDerivAt (fun w : E ↦ φ (w, y))
          ((fderiv ℝ φ (x, y)).comp (ContinuousLinearMap.inl ℝ E F)) x :=
        (hδ (hmem_prod x hx y hy)).1.1.comp x hpair
      have hsub : ((fderiv ℝ φ (x, y)).comp (ContinuousLinearMap.inl ℝ E F)) - Lx =
          (fderiv ℝ φ (x, y) - L).comp (ContinuousLinearMap.inl ℝ E F) := by
        ext dx
        simp [Lx]
      exact (hsub ▸ (hφx.sub Lx.hasFDerivAt)).hasFDerivWithinAt
    · have hinl : ‖ContinuousLinearMap.inl ℝ E F‖ ≤ 1 :=
        ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun dx ↦ by simp
      have hdist : ‖fderiv ℝ φ (x, y) - L‖ < ε := by
        simpa [Metric.mem_ball, dist_eq_norm] using (hδ (hmem_prod x hx y hy)).1.2
      calc ‖(fderiv ℝ φ (x, y) - L).comp (ContinuousLinearMap.inl ℝ E F)‖
          ≤ ‖fderiv ℝ φ (x, y) - L‖ * ‖ContinuousLinearMap.inl ℝ E F‖ :=
            ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ ε * 1 := mul_le_mul hdist.le hinl (norm_nonneg _) hε.le
        _ = ε := mul_one ε
  have h1 := hmvt (yStar ab.2) hyb_ball
  have h2 := hmvt (yStar ab.1) hya_ball
  rw [Real.norm_eq_abs] at h1 h2
  have hupper : v ab.1 - v ab.2 - Lx (ab.1 - ab.2) ≤ ε * ‖ab.1 - ab.2‖ := by
    have habs := (abs_le.1 h1).2
    rw [map_sub]
    linarith
  have hlower : -(ε * ‖ab.1 - ab.2‖) ≤ v ab.1 - v ab.2 - Lx (ab.1 - ab.2) := by
    have habs := (abs_le.1 h2).1
    rw [map_sub]
    linarith
  simpa [v, Lx, L, Real.norm_eq_abs] using abs_le.2 ⟨hlower, hupper⟩

/-- **Danskin's envelope theorem at a singleton minimizer (Fréchet derivative)**:
under the hypotheses of `hasStrictFDerivAt_iInf_of_unique`, `x ↦ (⨅ y : F, g (x, y)).toReal` is
Fréchet differentiable at `x₀` with derivative
`(fderiv ℝ φ (x₀, y₀)).comp (ContinuousLinearMap.inl ℝ E F)`. -/
public theorem hasFDerivAt_iInf_of_unique {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {g : E × F → EReal} {D : Set (E × F)} {φ : E × F → ℝ} {x₀ : E} {y₀ : F}
    (hD : IsOpen D) (hp₀ : (x₀, y₀) ∈ D) (hφ : ContDiffOn ℝ 1 φ D)
    (hg_eq : ∀ p ∈ D, g p = (φ p : EReal)) (hg_top : ∀ p ∉ D, g p = ⊤)
    (hg_lb : ∀ α : ℝ, ∃ V ∈ 𝓝 x₀, ∃ R : ℝ,
      ∀ x ∈ V, ∀ y : F, g (x, y) ≤ (α : EReal) → ‖y‖ ≤ R)
    (hg_lsc : LowerSemicontinuous g)
    (hg_uniq : ∀ y : F, y ≠ y₀ → g (x₀, y₀) < g (x₀, y)) :
    HasFDerivAt (fun x : E ↦ (⨅ y : F, g (x, y)).toReal)
      ((fderiv ℝ φ (x₀, y₀)).comp (ContinuousLinearMap.inl ℝ E F)) x₀ :=
  (hasStrictFDerivAt_iInf_of_unique hD hp₀ hφ hg_eq hg_top hg_lb hg_lsc hg_uniq).hasFDerivAt

/-- **Danskin's envelope theorem at a singleton minimizer (Hilbert-space gradient)**:
on a complete real inner product space `E`, under the hypotheses of
`hasStrictFDerivAt_iInf_of_unique`, `x ↦ (⨅ y : F, g (x, y)).toReal` has gradient
`(InnerProductSpace.toDual ℝ E).symm ((fderiv ℝ φ (x₀, y₀)).comp (ContinuousLinearMap.inl ℝ E F))`
at `x₀`. -/
public theorem hasGradientAt_iInf_of_unique {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {g : E × F → EReal} {D : Set (E × F)} {φ : E × F → ℝ} {x₀ : E} {y₀ : F}
    (hD : IsOpen D) (hp₀ : (x₀, y₀) ∈ D) (hφ : ContDiffOn ℝ 1 φ D)
    (hg_eq : ∀ p ∈ D, g p = (φ p : EReal)) (hg_top : ∀ p ∉ D, g p = ⊤)
    (hg_lb : ∀ α : ℝ, ∃ V ∈ 𝓝 x₀, ∃ R : ℝ,
      ∀ x ∈ V, ∀ y : F, g (x, y) ≤ (α : EReal) → ‖y‖ ≤ R)
    (hg_lsc : LowerSemicontinuous g)
    (hg_uniq : ∀ y : F, y ≠ y₀ → g (x₀, y₀) < g (x₀, y)) :
    HasGradientAt (fun x : E ↦ (⨅ y : F, g (x, y)).toReal)
      ((InnerProductSpace.toDual ℝ E).symm
        ((fderiv ℝ φ (x₀, y₀)).comp (ContinuousLinearMap.inl ℝ E F))) x₀ := by
  rw [hasGradientAt_iff_hasFDerivAt, LinearIsometryEquiv.apply_symm_apply]
  exact hasFDerivAt_iInf_of_unique hD hp₀ hφ hg_eq hg_top hg_lb hg_lsc hg_uniq

/-- **Unconstrained `C^1` Danskin envelope theorem at a singleton minimizer**:
for a globally `C^1` function `φ : E × F → ℝ` that is locally uniformly level-bounded in `y` at
`x₀` with unique global minimizer `y₀` of `φ (x₀, ·)`, `x ↦ (⨅ y : F, (φ (x, y) : EReal)).toReal`
is strictly Fréchet differentiable at `x₀` with derivative
`(fderiv ℝ φ (x₀, y₀)).comp (ContinuousLinearMap.inl ℝ E F)`. -/
public theorem hasStrictFDerivAt_iInf_of_unique_of_contDiff {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {φ : E × F → ℝ} {x₀ : E} {y₀ : F} (hφ : ContDiff ℝ 1 φ)
    (hφ_lb : ∀ α : ℝ, ∃ V ∈ 𝓝 x₀, ∃ R : ℝ,
      ∀ x ∈ V, ∀ y : F, (φ (x, y) : EReal) ≤ (α : EReal) → ‖y‖ ≤ R)
    (hφ_uniq : ∀ y : F, y ≠ y₀ → φ (x₀, y₀) < φ (x₀, y)) :
    HasStrictFDerivAt (fun x : E ↦ (⨅ y : F, (φ (x, y) : EReal)).toReal)
      ((fderiv ℝ φ (x₀, y₀)).comp (ContinuousLinearMap.inl ℝ E F)) x₀ :=
  hasStrictFDerivAt_iInf_of_unique isOpen_univ trivial hφ.contDiffOn
    (fun _ _ ↦ rfl) (fun _ hp ↦ False.elim (hp trivial)) hφ_lb
    (continuous_coe_real_ereal.comp hφ.continuous).lowerSemicontinuous
    (fun y hy ↦ EReal.coe_lt_coe_iff.2 (hφ_uniq y hy))

/-- **Parametric Danskin composition with a strictly differentiable inner value function**:
if `Φ : (E × ℝ) × F → EReal` satisfies the `C^1`, local uniform level-boundedness, lower
semicontinuity, and singleton-minimizer hypotheses at `((x₀, r₀), y₀)`, and `r : E → ℝ` satisfies
`r x₀ = r₀` and `HasStrictFDerivAt r Lr x₀`, then `x ↦ (⨅ y : F, Φ ((x, r x), y)).toReal` is
strictly Fréchet differentiable at `x₀` with derivative `Lx + Lr_scalar • Lr`. -/
public theorem hasStrictFDerivAt_iInf_comp {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {Φ : (E × ℝ) × F → EReal} {D : Set ((E × ℝ) × F)} {φ : (E × ℝ) × F → ℝ}
    {x₀ : E} {r₀ : ℝ} {y₀ : F}
    (hD : IsOpen D) (hp₀ : ((x₀, r₀), y₀) ∈ D) (hφ : ContDiffOn ℝ 1 φ D)
    (hΦ_eq : ∀ p ∈ D, Φ p = (φ p : EReal)) (hΦ_top : ∀ p ∉ D, Φ p = ⊤)
    (hΦ_lb : ∀ α : ℝ, ∃ V ∈ 𝓝 (x₀, r₀), ∃ R : ℝ,
      ∀ p ∈ V, ∀ y : F, Φ (p, y) ≤ (α : EReal) → ‖y‖ ≤ R)
    (hΦ_lsc : LowerSemicontinuous Φ)
    (hΦ_uniq : ∀ y : F, y ≠ y₀ → Φ ((x₀, r₀), y₀) < Φ ((x₀, r₀), y))
    {r : E → ℝ} {Lr : E →L[ℝ] ℝ} (hr₀ : r x₀ = r₀) (hr : HasStrictFDerivAt r Lr x₀) :
    HasStrictFDerivAt (fun x : E ↦ (⨅ y : F, Φ ((x, r x), y)).toReal)
      ((fderiv ℝ φ ((x₀, r₀), y₀)).comp
        ((ContinuousLinearMap.inl ℝ (E × ℝ) F).comp (ContinuousLinearMap.inl ℝ E ℝ)) +
        (fderiv ℝ φ ((x₀, r₀), y₀) (((0 : E), (1 : ℝ)), (0 : F))) • Lr) x₀ := by
  have hV : HasStrictFDerivAt (fun p : E × ℝ ↦ (⨅ y : F, Φ (p, y)).toReal)
      ((fderiv ℝ φ ((x₀, r₀), y₀)).comp (ContinuousLinearMap.inl ℝ (E × ℝ) F)) (x₀, r x₀) := by
    rw [hr₀]
    exact hasStrictFDerivAt_iInf_of_unique hD hp₀ hφ hΦ_eq hΦ_top hΦ_lb hΦ_lsc hΦ_uniq
  have hcomp := hV.comp x₀ ((hasStrictFDerivAt_id x₀).prodMk hr)
  refine hcomp.congr_fderiv ?_
  ext dx
  have hdecomp : ((dx, Lr dx), (0 : F)) =
      ((dx, (0 : ℝ)), (0 : F)) + Lr dx • (((0 : E), (1 : ℝ)), (0 : F)) := by
    ext <;> simp
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.inl_apply, add_apply, smul_apply,
    smul_eq_mul]
  rw [hdecomp, map_add, map_smul, smul_eq_mul, mul_comm (Lr dx)]

end DanskinSingletonMin

/-! ### Section 2: Parametric Sup-Marginal Dual -/

section DanskinSingletonMax

private lemma iSup_eq_neg_iInf_neg {α : Type*} (f : α → EReal) :
    (⨆ y : α, f y) = -(⨅ y : α, -f y) := by
  refine le_antisymm (iSup_le fun y ↦ ?_) ?_
  · calc f y = -(-f y) := (neg_neg (f y)).symm
      _ ≤ -(⨅ z : α, -f z) := EReal.neg_le_neg_iff.2 (iInf_le (fun z ↦ -f z) y)
  · rw [← neg_neg (⨆ y : α, f y)]
    exact EReal.neg_le_neg_iff.2 (le_iInf fun y ↦ EReal.neg_le_neg_iff.2 (le_iSup f y))

private lemma lowerSemicontinuous_neg_of_upperSemicontinuous {α : Type*} [TopologicalSpace α]
    {h : α → EReal} (hh : UpperSemicontinuous h) : LowerSemicontinuous (fun x ↦ -h x) := by
  intro x c hc
  change c < -h x at hc
  have hlt : h x < -c := EReal.lt_neg_of_lt_neg hc
  filter_upwards [hh x (-c) hlt] with z hz
  exact EReal.lt_neg_of_lt_neg hz

/-- **Maximizer convergence at a singleton optimum**: dual to `tendsto_minimizer_of_unique`, if
`-h` is locally uniformly level-bounded at `x₀`, `h` is jointly upper semicontinuous, `h = ψ` on
an open set `D` containing `(x₀, y₀)` with `ContDiffOn ℝ 1 ψ D`, and `y₀` is the unique global
maximizer of `h (x₀, ·)`, then any selector `yStar` of global maximizers near `x₀` satisfies
`Tendsto yStar (𝓝 x₀) (𝓝 y₀)`. -/
public theorem tendsto_maximizer_of_unique {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {h : E × F → EReal} {D : Set (E × F)} {ψ : E × F → ℝ} {x₀ : E} {y₀ : F}
    (hD : IsOpen D) (hp₀ : (x₀, y₀) ∈ D) (hψ : ContDiffOn ℝ 1 ψ D)
    (hh_eq : ∀ p ∈ D, h p = (ψ p : EReal))
    (hh_ub : ∀ α : ℝ, ∃ V ∈ 𝓝 x₀, ∃ R : ℝ,
      ∀ x ∈ V, ∀ y : F, -h (x, y) ≤ (α : EReal) → ‖y‖ ≤ R)
    (hh_usc : UpperSemicontinuous h)
    (hh_uniq : ∀ y : F, y ≠ y₀ → h (x₀, y) < h (x₀, y₀))
    {yStar : E → F} (hyStar : ∀ᶠ x in 𝓝 x₀, ∀ y : F, h (x, y) ≤ h (x, yStar x)) :
    Tendsto yStar (𝓝 x₀) (𝓝 y₀) :=
  tendsto_minimizer_of_unique hD hp₀ hψ.neg
    (fun p hp ↦ by simp [hh_eq p hp])
    hh_ub (lowerSemicontinuous_neg_of_upperSemicontinuous hh_usc)
    (fun y hy ↦ EReal.neg_lt_neg_iff.2 (hh_uniq y hy))
    (hyStar.mono fun _ hx y ↦ EReal.neg_le_neg_iff.2 (hx y))

/-- **Danskin's envelope theorem at a singleton maximizer (strict Fréchet derivative)**:
dual to `hasStrictFDerivAt_iInf_of_unique`, for `w x = (⨆ y : F, h (x, y)).toReal`,
`HasStrictFDerivAt w ((fderiv ℝ ψ (x₀, y₀)).comp (ContinuousLinearMap.inl ℝ E F)) x₀`. -/
public theorem hasStrictFDerivAt_iSup_of_unique {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {h : E × F → EReal} {D : Set (E × F)} {ψ : E × F → ℝ} {x₀ : E} {y₀ : F}
    (hD : IsOpen D) (hp₀ : (x₀, y₀) ∈ D) (hψ : ContDiffOn ℝ 1 ψ D)
    (hh_eq : ∀ p ∈ D, h p = (ψ p : EReal)) (hh_bot : ∀ p ∉ D, h p = ⊥)
    (hh_ub : ∀ α : ℝ, ∃ V ∈ 𝓝 x₀, ∃ R : ℝ,
      ∀ x ∈ V, ∀ y : F, -h (x, y) ≤ (α : EReal) → ‖y‖ ≤ R)
    (hh_usc : UpperSemicontinuous h)
    (hh_uniq : ∀ y : F, y ≠ y₀ → h (x₀, y) < h (x₀, y₀)) :
    HasStrictFDerivAt (fun x : E ↦ (⨆ y : F, h (x, y)).toReal)
      ((fderiv ℝ ψ (x₀, y₀)).comp (ContinuousLinearMap.inl ℝ E F)) x₀ := by
  have hmin := hasStrictFDerivAt_iInf_of_unique hD hp₀ hψ.neg
    (fun p hp ↦ by simp [hh_eq p hp])
    (fun p hp ↦ by simp [hh_bot p hp])
    hh_ub (lowerSemicontinuous_neg_of_upperSemicontinuous hh_usc)
    (fun y hy ↦ EReal.neg_lt_neg_iff.2 (hh_uniq y hy))
  have heq : (fun x : E ↦ (⨆ y : F, h (x, y)).toReal) =
      (fun x : E ↦ -(⨅ y : F, -h (x, y)).toReal) := by
    ext x
    rw [iSup_eq_neg_iInf_neg, EReal.toReal_neg_eq]
  rw [heq]
  refine hmin.fun_neg.congr_fderiv ?_
  ext dx
  simp

/-- **Danskin's envelope theorem at a singleton maximizer (Fréchet derivative)**:
under the hypotheses of `hasStrictFDerivAt_iSup_of_unique`, `x ↦ (⨆ y : F, h (x, y)).toReal` is
Fréchet differentiable at `x₀` with derivative
`(fderiv ℝ ψ (x₀, y₀)).comp (ContinuousLinearMap.inl ℝ E F)`. -/
public theorem hasFDerivAt_iSup_of_unique {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {h : E × F → EReal} {D : Set (E × F)} {ψ : E × F → ℝ} {x₀ : E} {y₀ : F}
    (hD : IsOpen D) (hp₀ : (x₀, y₀) ∈ D) (hψ : ContDiffOn ℝ 1 ψ D)
    (hh_eq : ∀ p ∈ D, h p = (ψ p : EReal)) (hh_bot : ∀ p ∉ D, h p = ⊥)
    (hh_ub : ∀ α : ℝ, ∃ V ∈ 𝓝 x₀, ∃ R : ℝ,
      ∀ x ∈ V, ∀ y : F, -h (x, y) ≤ (α : EReal) → ‖y‖ ≤ R)
    (hh_usc : UpperSemicontinuous h)
    (hh_uniq : ∀ y : F, y ≠ y₀ → h (x₀, y) < h (x₀, y₀)) :
    HasFDerivAt (fun x : E ↦ (⨆ y : F, h (x, y)).toReal)
      ((fderiv ℝ ψ (x₀, y₀)).comp (ContinuousLinearMap.inl ℝ E F)) x₀ :=
  (hasStrictFDerivAt_iSup_of_unique hD hp₀ hψ hh_eq hh_bot hh_ub hh_usc hh_uniq).hasFDerivAt

/-- **Danskin's envelope theorem at a singleton maximizer (Hilbert-space gradient)**:
on a complete real inner product space `E`, under the hypotheses of
`hasStrictFDerivAt_iSup_of_unique`, `x ↦ (⨆ y : F, h (x, y)).toReal` has gradient
`(InnerProductSpace.toDual ℝ E).symm ((fderiv ℝ ψ (x₀, y₀)).comp (ContinuousLinearMap.inl ℝ E F))`
at `x₀`. -/
public theorem hasGradientAt_iSup_of_unique {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {h : E × F → EReal} {D : Set (E × F)} {ψ : E × F → ℝ} {x₀ : E} {y₀ : F}
    (hD : IsOpen D) (hp₀ : (x₀, y₀) ∈ D) (hψ : ContDiffOn ℝ 1 ψ D)
    (hh_eq : ∀ p ∈ D, h p = (ψ p : EReal)) (hh_bot : ∀ p ∉ D, h p = ⊥)
    (hh_ub : ∀ α : ℝ, ∃ V ∈ 𝓝 x₀, ∃ R : ℝ,
      ∀ x ∈ V, ∀ y : F, -h (x, y) ≤ (α : EReal) → ‖y‖ ≤ R)
    (hh_usc : UpperSemicontinuous h)
    (hh_uniq : ∀ y : F, y ≠ y₀ → h (x₀, y) < h (x₀, y₀)) :
    HasGradientAt (fun x : E ↦ (⨆ y : F, h (x, y)).toReal)
      ((InnerProductSpace.toDual ℝ E).symm
        ((fderiv ℝ ψ (x₀, y₀)).comp (ContinuousLinearMap.inl ℝ E F))) x₀ := by
  rw [hasGradientAt_iff_hasFDerivAt, LinearIsometryEquiv.apply_symm_apply]
  exact hasFDerivAt_iSup_of_unique hD hp₀ hψ hh_eq hh_bot hh_ub hh_usc hh_uniq

/-- **Parametric Danskin sup-marginal composition with a strictly differentiable inner value
function**: dual to `hasStrictFDerivAt_iInf_comp`, for `x ↦ (⨆ y : F, Ψ ((x, r x), y)).toReal`
when `r x₀ = r₀` and `HasStrictFDerivAt r Lr x₀`. -/
public theorem hasStrictFDerivAt_iSup_comp {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {Ψ : (E × ℝ) × F → EReal} {D : Set ((E × ℝ) × F)} {ψ : (E × ℝ) × F → ℝ}
    {x₀ : E} {r₀ : ℝ} {y₀ : F}
    (hD : IsOpen D) (hp₀ : ((x₀, r₀), y₀) ∈ D) (hψ : ContDiffOn ℝ 1 ψ D)
    (hΨ_eq : ∀ p ∈ D, Ψ p = (ψ p : EReal)) (hΨ_bot : ∀ p ∉ D, Ψ p = ⊥)
    (hΨ_ub : ∀ α : ℝ, ∃ V ∈ 𝓝 (x₀, r₀), ∃ R : ℝ,
      ∀ p ∈ V, ∀ y : F, -Ψ (p, y) ≤ (α : EReal) → ‖y‖ ≤ R)
    (hΨ_usc : UpperSemicontinuous Ψ)
    (hΨ_uniq : ∀ y : F, y ≠ y₀ → Ψ ((x₀, r₀), y) < Ψ ((x₀, r₀), y₀))
    {r : E → ℝ} {Lr : E →L[ℝ] ℝ} (hr₀ : r x₀ = r₀) (hr : HasStrictFDerivAt r Lr x₀) :
    HasStrictFDerivAt (fun x : E ↦ (⨆ y : F, Ψ ((x, r x), y)).toReal)
      ((fderiv ℝ ψ ((x₀, r₀), y₀)).comp
        ((ContinuousLinearMap.inl ℝ (E × ℝ) F).comp (ContinuousLinearMap.inl ℝ E ℝ)) +
        (fderiv ℝ ψ ((x₀, r₀), y₀) (((0 : E), (1 : ℝ)), (0 : F))) • Lr) x₀ := by
  have hmin := hasStrictFDerivAt_iInf_comp hD hp₀ hψ.neg
    (fun p hp ↦ by simp [hΨ_eq p hp])
    (fun p hp ↦ by simp [hΨ_bot p hp])
    hΨ_ub (lowerSemicontinuous_neg_of_upperSemicontinuous hΨ_usc)
    (fun y hy ↦ EReal.neg_lt_neg_iff.2 (hΨ_uniq y hy)) hr₀ hr
  have heq : (fun x : E ↦ (⨆ y : F, Ψ ((x, r x), y)).toReal) =
      (fun x : E ↦ -(⨅ y : F, -Ψ ((x, r x), y)).toReal) := by
    ext x
    rw [iSup_eq_neg_iInf_neg, EReal.toReal_neg_eq]
  rw [heq]
  refine hmin.fun_neg.congr_fderiv ?_
  ext dx
  simp [add_comm]

end DanskinSingletonMax

/-! ### Section 3: Concrete Danskin Witnesses on `ℝ × ℝ` -/

section Witnesses

/-- Positive witness for `hasStrictFDerivAt_iInf_of_unique` on `ℝ × ℝ` without nearby uniqueness:
for `φ (x, y) = (y ^ 2 - x) ^ 2 + x`, `y₀ = 0` is the unique global minimizer at `x₀ = 0`, while
for every `x > 0` there are two distinct global minimizers `±√x` (so no minimizer selector is
differentiable at `0`). Nevertheless, `x ↦ (⨅ y : ℝ, (φ (x, y) : EReal)).toReal` is strictly
Fréchet differentiable at `0` with derivative `ContinuousLinearMap.id ℝ ℝ`. -/
public theorem hasStrictFDerivAt_iInf_nonunique_near_witness :
    let φ : ℝ × ℝ → ℝ := fun p ↦ (p.2 ^ 2 - p.1) ^ 2 + p.1
    (∀ x : ℝ, 0 < x → φ (x, Real.sqrt x) = x ∧ φ (x, -Real.sqrt x) = x) ∧
      HasStrictFDerivAt (fun x : ℝ ↦ (⨅ y : ℝ, (φ (x, y) : EReal)).toReal)
        (ContinuousLinearMap.id ℝ ℝ) 0 := by
  intro φ
  refine ⟨fun x hx ↦ ⟨by simp [φ, Real.sq_sqrt hx.le], by simp [φ, Real.sq_sqrt hx.le]⟩, ?_⟩
  have hφ : ContDiff ℝ 1 φ := by fun_prop
  have hlb : ∀ α : ℝ, ∃ V ∈ 𝓝 (0 : ℝ), ∃ R : ℝ,
      ∀ x ∈ V, ∀ y : ℝ, (φ (x, y) : EReal) ≤ (α : EReal) → ‖y‖ ≤ R := by
    intro α
    refine ⟨Metric.ball 0 1, Metric.ball_mem_nhds 0 zero_lt_one,
      Real.sqrt (1 + Real.sqrt (max (α + 1) 0)), fun x hx y hy ↦ ?_⟩
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hx
    rw [EReal.coe_le_coe_iff] at hy
    have hsq1 : (y ^ 2 - x) ^ 2 ≤ max (α + 1) 0 := by
      have hx1 : -1 < x := (abs_lt.1 hx).1
      exact le_max_of_le_left (by dsimp only [φ] at hy; linarith)
    have habs1 : |y ^ 2 - x| ≤ Real.sqrt (max (α + 1) 0) := by
      calc |y ^ 2 - x| = Real.sqrt ((y ^ 2 - x) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
        _ ≤ Real.sqrt (max (α + 1) 0) := Real.sqrt_le_sqrt hsq1
    have hy2 : y ^ 2 ≤ 1 + Real.sqrt (max (α + 1) 0) := by
      have hx2 : x < 1 := (abs_lt.1 hx).2
      linarith [(abs_le.1 habs1).2]
    rw [Real.norm_eq_abs]
    calc |y| = Real.sqrt (y ^ 2) := (Real.sqrt_sq_eq_abs y).symm
      _ ≤ Real.sqrt (1 + Real.sqrt (max (α + 1) 0)) := Real.sqrt_le_sqrt hy2
  have huniq : ∀ y : ℝ, y ≠ 0 → φ (0, 0) < φ (0, y) := fun y hy ↦ by
    have hy2 : 0 < y ^ 2 := sq_pos_of_ne_zero hy
    have hy4 : 0 < (y ^ 2) ^ 2 := sq_pos_of_pos hy2
    simpa [φ] using hy4
  have hstrict := hasStrictFDerivAt_iInf_of_unique_of_contDiff hφ hlb huniq
  refine hstrict.congr_fderiv ?_
  have hslice1 : HasFDerivAt (fun x : ℝ ↦ φ (x, 0))
      ((fderiv ℝ φ (0, 0)).comp (ContinuousLinearMap.inl ℝ ℝ ℝ)) 0 := by
    let f : ℝ → ℝ × ℝ := fun x ↦ (x, 0)
    have hinl : HasFDerivAt f (ContinuousLinearMap.inl ℝ ℝ ℝ) 0 :=
      ((hasFDerivAt_id (0 : ℝ)).prodMk (hasFDerivAt_const (0 : ℝ) 0)).congr_fderiv
        (ContinuousLinearMap.ext fun _ ↦ rfl)
    exact (hφ.differentiable (by norm_num) (f 0)).hasFDerivAt.comp 0 hinl
  have hslice2 : HasFDerivAt (fun x : ℝ ↦ φ (x, 0)) (ContinuousLinearMap.id ℝ ℝ) 0 := by
    have heq : (fun x : ℝ ↦ φ (x, 0)) = (fun x : ℝ ↦ x ^ 2 + x) := by
      ext x
      simp [φ]
    rw [heq]
    exact ((hasDerivAt_pow 2 (0 : ℝ)).add (hasDerivAt_id (0 : ℝ))).hasFDerivAt.congr_fderiv
      (by ext; simp)
  exact hslice1.unique hslice2

/-- Negative witness for `hasStrictFDerivAt_iInf_of_unique` on `ℝ × ℝ`:
when uniqueness at `x₀ = 0` fails (`φ (x, y) = (y ^ 2 - 1) ^ 2 + x * y` has two global minimizers
`±1` at `x₀ = 0`), the inf-marginal `v x = (⨅ y : ℝ, (φ (x, y) : EReal)).toReal` satisfies
`v 0 = 0` and `v x ≤ -|x|`, hence is not differentiable at `0`. -/
public theorem not_differentiableAt_iInf_double_well_witness :
    let φ : ℝ × ℝ → ℝ := fun p ↦ (p.2 ^ 2 - 1) ^ 2 + p.1 * p.2
    ¬ DifferentiableAt ℝ (fun x : ℝ ↦ (⨅ y : ℝ, (φ (x, y) : EReal)).toReal) 0 := by
  intro φ hd
  let v : ℝ → ℝ := fun x ↦ (⨅ y : ℝ, (φ (x, y) : EReal)).toReal
  have hd' : DifferentiableAt ℝ v 0 := hd
  have hv_coe : ∀ x : ℝ, ((v x : ℝ) : EReal) = ⨅ y : ℝ, (φ (x, y) : EReal) := fun x ↦ by
    refine EReal.coe_toReal ?_ ?_
    · exact ne_top_of_le_ne_top (EReal.coe_ne_top 1)
        (le_trans (iInf_le _ 0) (by simp [φ]))
    · refine ne_of_gt ((EReal.bot_lt_coe (-3 - x ^ 2 / 8)).trans_le (le_iInf fun y ↦ ?_))
      rw [EReal.coe_le_coe_iff]
      dsimp only [φ]
      nlinarith [sq_nonneg (y ^ 2 - 2), sq_nonneg (y + x / 4)]
  have hv0 : v 0 = 0 := by
    rw [← EReal.coe_eq_coe_iff, hv_coe 0]
    refine le_antisymm ((iInf_le _ 1).trans (by simp [φ])) (le_iInf fun y ↦ ?_)
    rw [EReal.coe_le_coe_iff]
    dsimp only [φ]
    rw [zero_mul, add_zero]
    positivity
  have hv_neg : ∀ x : ℝ, v x ≤ -x := fun x ↦ by
    rw [← EReal.coe_le_coe_iff, hv_coe x]
    exact (iInf_le _ (-1)).trans (by simp [φ])
  have hv_pos : ∀ x : ℝ, v x ≤ x := fun x ↦ by
    rw [← EReal.coe_le_coe_iff, hv_coe x]
    exact (iInf_le _ 1).trans (by simp [φ])
  let L : ℝ →L[ℝ] ℝ := fderiv ℝ v 0
  have hlittle := (Asymptotics.isLittleO_iff.1 (hasFDerivAt_iff_isLittleO.1 hd'.hasFDerivAt))
    (by norm_num : (0 : ℝ) < 1 / 2)
  obtain ⟨δ, hδpos, hδ⟩ := Metric.eventually_nhds_iff.1 hlittle
  set t : ℝ := min (δ / 2) 1
  have htpos : 0 < t := lt_min (half_pos hδpos) zero_lt_one
  have ht_dist : dist t 0 < δ := by
    rw [dist_zero_right, Real.norm_of_nonneg htpos.le]
    exact (min_le_left _ _).trans_lt (half_lt_self hδpos)
  have hnt_dist : dist (-t) 0 < δ := by
    rw [dist_zero_right, norm_neg, Real.norm_of_nonneg htpos.le]
    exact (min_le_left _ _).trans_lt (half_lt_self hδpos)
  have h1 := hδ ht_dist
  have h2 := hδ hnt_dist
  simp only [sub_zero, Real.norm_eq_abs, abs_of_pos htpos, abs_neg, hv0] at h1 h2
  have hL1 : L t = t * L 1 := by
    simpa [smul_eq_mul, mul_comm] using L.map_smul t (1 : ℝ)
  have hL2 : L (-t) = -(t * L 1) := by
    rw [map_neg, hL1]
  rw [hL1] at h1
  rw [hL2] at h2
  have hup : L 1 ≤ -(1 / 2 : ℝ) := by
    have hlow1 : -(1 / 2 * t) ≤ v t - t * L 1 := (abs_le.1 h1).1
    have hvt : v t ≤ -t := hv_neg t
    exact le_of_mul_le_mul_left (by linarith) htpos
  have hlo : (1 / 2 : ℝ) ≤ L 1 := by
    have hlow2 : -(1 / 2 * t) ≤ v (-t) - -(t * L 1) := (abs_le.1 h2).1
    have hvnt : v (-t) ≤ -t := hv_pos (-t)
    exact le_of_mul_le_mul_left (by linarith) htpos
  linarith

end Witnesses

end Optimization.Bilevel
