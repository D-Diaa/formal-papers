/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.Conic.ReflexiveCone
public import PaperLib.Optimization.VariationalAnalysis.BanachClarke
public import Mathlib.Analysis.RCLike.Basic

import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.RCLike.Lemmas
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Semicontinuity.Basic
import TauCeti.Analysis.Convex.Caratheodory

/-!
# Compact-Index Max Clarke Calculus and Cone-Linearized Dual Bridges

Calculus for compact-index pointwise suprema `G(x) = sSup ((fun t ↦ g t x) '' T₀)` and
cone-linearized weak-* compact dual bases on normed and Banach spaces, supporting nonsmooth
semi-infinite and conic vector optimization:

1. **Compact-index supremum and active set**: `compactMaxFun` and `compactMaxActiveSet`,
   attainment on compact `T₀`, upper-bound equivalences, and compactness of
   `compactMaxActiveSet`.
2. **Uniform local Lipschitzness and Clarke max calculus**: local Lipschitz inheritance for
   `compactMaxFun`, directional derivative upper bound
   `clarkeDirDeriv_compactMaxFun_le_of_forall_lt`, Clarke's compact-max subdifferential rule
   `clarkeSubdiff_compactMaxFun_subset`, and closed-graph specialization
   `clarkeSubdiff_compactMaxFun_subset_of_closedGraph` via Banach–Alaoglu and the tube lemma.
3. **Active subdifferential compactness**: dimension-free weak-* compactness and closedness of
   active subdifferential unions in arbitrary real normed spaces under upper semicontinuity,
   together with Carathéodory norm-compactness and weak-* closedness of their convex hull over
   any finite-dimensional normed space over an `RCLike` scalar field (in particular `ℝ` or `ℂ`).
4. **Cone-linearized dual unit slices and `K`-convexity**: `strongDualUnit K`, weak-*
   compactness via Banach–Alaoglu, hyperplane characterization `y ∈ -K`, `IsKConvex K g`,
   uniform local Lipschitzness of `(s ∘ g)_{s ∈ strongDualUnit K}`, and closed-graph Clarke
   calculus for cone-constrained mappings.
5. **Examples and sharpness**: a concrete finite-dimensional compact-max example and
   failure of continuity/boundedness when `T₀` is noncompact.

## Main declarations

- `VariationalAnalysis.compactMaxFun`, `VariationalAnalysis.compactMaxActiveSet`,
  `VariationalAnalysis.nonempty_compactMaxActiveSet`,
  `VariationalAnalysis.isCompact_compactMaxActiveSet`,
  `VariationalAnalysis.isLocallyLipschitzWithAt_compactMaxFun`,
  `VariationalAnalysis.isLocallyLipschitzAt_compactMaxFun`.
- `VariationalAnalysis.clarkeDirDeriv_compactMaxFun_le_of_forall_lt`,
  `VariationalAnalysis.clarkeSubdiff_compactMaxFun_subset`,
  `VariationalAnalysis.clarkeSubdiff_compactMaxFun_subset_of_closedGraph`.
- `VariationalAnalysis.isCompact_toWeakDual_biUnion_clarkeSubdiff_of_usc`,
  `VariationalAnalysis.isCompact_preimage_toStrongDual_biUnion_clarkeSubdiff`,
  `VariationalAnalysis.isClosed_preimage_toStrongDual_biUnion_clarkeSubdiff`,
  `VariationalAnalysis.isCompact_biUnion_clarkeSubdiff_of_rclike`,
  `VariationalAnalysis.isCompact_biUnion_clarkeSubdiff_of_finiteDimensional`,
  `VariationalAnalysis.isCompact_convexHull_biUnion_clarkeSubdiff_of_rclike`,
  `VariationalAnalysis.isCompact_convexHull_biUnion_clarkeSubdiff_of_finiteDimensional`,
  `VariationalAnalysis.isClosed_convexHull_biUnion_clarkeSubdiff_of_rclike`,
  `VariationalAnalysis.isClosed_convexHull_biUnion_clarkeSubdiff_of_finiteDimensional`.
- `VariationalAnalysis.strongDualUnit`, `VariationalAnalysis.isCompact_strongDualUnit`,
  `VariationalAnalysis.mem_neg_cone_iff_forall_mem_strongDualUnit_nonpos`,
  `VariationalAnalysis.IsKConvex`, `VariationalAnalysis.convexOn_strongDualPairing_of_isKConvex`,
  `VariationalAnalysis.exists_uniform_lipschitz_strongDualUnit_of_isKConvex`,
  `VariationalAnalysis.isClosed_graph_clarkeSubdiff_strongDualUnit_of_isKConvex`.
- `VariationalAnalysis.exists_compactMax_witness`,
  `VariationalAnalysis.not_compactMaxFun_continuous_of_noncompact`.
-/

@[expose] public section

open Filter Set
open scoped Topology Pointwise

namespace VariationalAnalysis

private lemma ereal_limsup_le_of_eventually_le {α : Type*} {l : Filter α} [l.NeBot]
    {u : α → EReal} {b : EReal} (h : ∀ᶠ x in l, u x ≤ b) : Filter.limsup u l ≤ b := by
  refine le_of_le_of_eq ?_ (Filter.limsup_const (f := l) b)
  rw [Filter.limsup_eq, Filter.limsup_eq]
  exact sInf_le_sInf fun _ hc ↦ (h.and hc).mono fun _ ⟨h₁, h₂⟩ ↦ h₁.trans h₂

/-! ### Section 1: Compact-Index Supremum and Active Index Sets -/

section CompactMaxDefs

variable {E T : Type*}

/-- Pointwise supremum `G(x) = sSup ((fun t ↦ g t x) '' T₀)` over an index set `T₀`. Guarded
by nonemptiness and compactness hypotheses in all calculus theorems (never relying on
`sSup ∅ = 0`). -/
noncomputable def compactMaxFun (g : T → E → ℝ) (T₀ : Set T) (x : E) : ℝ :=
  sSup ((fun t ↦ g t x) '' T₀)

/-- Definitional unfolding of `VariationalAnalysis.compactMaxFun`. -/
theorem compactMaxFun_def (g : T → E → ℝ) (T₀ : Set T) (x : E) :
    compactMaxFun g T₀ x = sSup ((fun t ↦ g t x) '' T₀) := rfl

/-- Active index set `T(x) = {t ∈ T₀ | g t x = compactMaxFun g T₀ x}`. -/
def compactMaxActiveSet (g : T → E → ℝ) (T₀ : Set T) (x : E) : Set T :=
  {t ∈ T₀ | g t x = compactMaxFun g T₀ x}

/-- Definitional unfolding of `VariationalAnalysis.compactMaxActiveSet`. -/
theorem compactMaxActiveSet_def (g : T → E → ℝ) (T₀ : Set T) (x : E) :
    compactMaxActiveSet g T₀ x = {t ∈ T₀ | g t x = compactMaxFun g T₀ x} := rfl

/-- Membership characterization for `VariationalAnalysis.compactMaxActiveSet`. -/
@[simp, grind =] theorem mem_compactMaxActiveSet_iff {g : T → E → ℝ} {T₀ : Set T} {x : E}
    {t : T} : t ∈ compactMaxActiveSet g T₀ x ↔ t ∈ T₀ ∧ g t x = compactMaxFun g T₀ x := Iff.rfl

section TopologicalMax

variable [TopologicalSpace T]

/-- When `T₀` is compact and `t ↦ g t x` is continuous on `T₀`, `g t x ≤ compactMaxFun g T₀ x`
for all `t ∈ T₀`. -/
theorem le_compactMaxFun {g : T → E → ℝ} {T₀ : Set T} (hT : IsCompact T₀) {x : E}
    (hg : ContinuousOn (fun t ↦ g t x) T₀) {t : T} (ht : t ∈ T₀) :
    g t x ≤ compactMaxFun g T₀ x :=
  le_csSup (hT.image_of_continuousOn hg).bddAbove ⟨t, ht, rfl⟩

/-- When `T₀` is nonempty and compact and `t ↦ g t x` is continuous on `T₀`, the active set
`compactMaxActiveSet g T₀ x` is nonempty. -/
theorem nonempty_compactMaxActiveSet {g : T → E → ℝ} {T₀ : Set T} (hT_ne : T₀.Nonempty)
    (hT : IsCompact T₀) {x : E} (hg : ContinuousOn (fun t ↦ g t x) T₀) :
    (compactMaxActiveSet g T₀ x).Nonempty := by
  obtain ⟨t₀, ht₀, hmax⟩ := hT.exists_isMaxOn hT_ne hg
  refine ⟨t₀, ht₀, le_antisymm (le_compactMaxFun hT hg ht₀) (csSup_le (hT_ne.image _) ?_)⟩
  rintro _ ⟨t, ht, rfl⟩
  exact hmax ht

/-- Upper bound equivalence `compactMaxFun g T₀ x ≤ r ↔ ∀ t ∈ T₀, g t x ≤ r`. -/
theorem compactMaxFun_le_iff {g : T → E → ℝ} {T₀ : Set T} (hT_ne : T₀.Nonempty)
    (hT : IsCompact T₀) {x : E} (hg : ContinuousOn (fun t ↦ g t x) T₀) {r : ℝ} :
    compactMaxFun g T₀ x ≤ r ↔ ∀ t ∈ T₀, g t x ≤ r :=
  ⟨fun h _ ht ↦ (le_compactMaxFun hT hg ht).trans h, fun h ↦
    csSup_le (hT_ne.image _) (by rintro _ ⟨t, ht, rfl⟩; exact h t ht)⟩

/-- Strict upper bound equivalence `compactMaxFun g T₀ x < r ↔ ∀ t ∈ T₀, g t x < r`. -/
theorem compactMaxFun_lt_iff {g : T → E → ℝ} {T₀ : Set T} (hT_ne : T₀.Nonempty)
    (hT : IsCompact T₀) {x : E} (hg : ContinuousOn (fun t ↦ g t x) T₀) {r : ℝ} :
    compactMaxFun g T₀ x < r ↔ ∀ t ∈ T₀, g t x < r := by
  refine ⟨fun h _ ht ↦ (le_compactMaxFun hT hg ht).trans_lt h, fun h ↦ ?_⟩
  obtain ⟨t₀, ht₀, heq⟩ := nonempty_compactMaxActiveSet hT_ne hT hg
  exact heq ▸ h t₀ ht₀

/-- When `T₀` is compact and `t ↦ g t x` is continuous on `T₀`, `compactMaxActiveSet g T₀ x`
is compact. -/
theorem isCompact_compactMaxActiveSet {g : T → E → ℝ} {T₀ : Set T} (hT : IsCompact T₀) {x : E}
    (hg : ContinuousOn (fun t ↦ g t x) T₀) : IsCompact (compactMaxActiveSet g T₀ x) := by
  have : CompactSpace T₀ := isCompact_iff_compactSpace.1 hT
  have hcl : IsClosed {t : ↥T₀ | g t.1 x = compactMaxFun g T₀ x} :=
    isClosed_singleton.preimage (continuousOn_iff_continuous_domRestrict.1 hg)
  have heq : compactMaxActiveSet g T₀ x =
      Subtype.val '' {t : ↥T₀ | g t.1 x = compactMaxFun g T₀ x} := by
    ext t; simp [compactMaxActiveSet, and_comm]
  rw [heq]
  exact hcl.isCompact.image continuous_subtype_val

end TopologicalMax

end CompactMaxDefs

/-! ### Section 2: Uniform Local Lipschitzness and Clarke Compact-Max Calculus -/

section UniformLipschitzAndClarke

section UniformLip

variable {E T : Type*} [SeminormedAddCommGroup E] [TopologicalSpace T]

/-- Uniform local Lipschitz inheritance: if `T₀` is nonempty and compact, `t ↦ g t y` is
continuous on `T₀` for all `y ∈ U ∈ 𝓝 x`, and `|g t y - g t z| ≤ K * ‖y - z‖` uniformly for
`t ∈ T₀` and `y, z ∈ U`, then `compactMaxFun g T₀` is locally `K`-Lipschitz at `x`. -/
theorem isLocallyLipschitzWithAt_compactMaxFun {g : T → E → ℝ} {T₀ : Set T} (hT_ne : T₀.Nonempty)
    (hT : IsCompact T₀) {x : E} {K : ℝ} (hK : 0 ≤ K) {U : Set E} (hU : U ∈ 𝓝 x)
    (hg_cont : ∀ y ∈ U, ContinuousOn (fun t ↦ g t y) T₀)
    (hg_lip : ∀ t ∈ T₀, ∀ y ∈ U, ∀ z ∈ U, |g t y - g t z| ≤ K * ‖y - z‖) :
    IsLocallyLipschitzWithAt K (compactMaxFun g T₀) x := by
  refine (isLocallyLipschitzWithAt_iff).2 ⟨hK, U, hU, fun y hy z hz ↦ ?_⟩
  have h1 : ∀ u ∈ U, ∀ v ∈ U, compactMaxFun g T₀ u - compactMaxFun g T₀ v ≤ K * ‖u - v‖ := by
    intro u hu v hv
    rw [sub_le_iff_le_add, compactMaxFun_le_iff hT_ne hT (hg_cont u hu)]
    intro t ht
    have hbd := (le_abs_self _).trans (hg_lip t ht u hu v hv)
    have hle := le_compactMaxFun hT (hg_cont v hv) ht
    linarith
  exact abs_sub_le_iff.2 ⟨h1 y hy z hz, norm_sub_rev y z ▸ h1 z hz y hy⟩

/-- Pointwise local Lipschitz continuity of `compactMaxFun g T₀` at `x`. -/
theorem isLocallyLipschitzAt_compactMaxFun {g : T → E → ℝ} {T₀ : Set T} (hT_ne : T₀.Nonempty)
    (hT : IsCompact T₀) {x : E}
    (hg_cont : ∃ U ∈ 𝓝 x, (∀ y ∈ U, ContinuousOn (fun t ↦ g t y) T₀) ∧
      ∃ K : ℝ, 0 ≤ K ∧ ∀ t ∈ T₀, ∀ y ∈ U, ∀ z ∈ U, |g t y - g t z| ≤ K * ‖y - z‖) :
    IsLocallyLipschitzAt (compactMaxFun g T₀) x := by
  rcases hg_cont with ⟨U, hU, hc, K, hK, hlip⟩
  exact ⟨K, isLocallyLipschitzWithAt_compactMaxFun hT_ne hT hK hU hc hlip⟩

private lemma eventually_activeSet_subset_of_isOpen {g : T → E → ℝ} {T₀ : Set T}
    (hT_ne : T₀.Nonempty) (hT : IsCompact T₀) {x : E} {K : ℝ} (hK : 0 ≤ K) {U : Set E}
    (hU : U ∈ 𝓝 x) (hg_cont : ∀ y ∈ U, ContinuousOn (fun t ↦ g t y) T₀)
    (hg_lip : ∀ t ∈ T₀, ∀ y ∈ U, ∀ z ∈ U, |g t y - g t z| ≤ K * ‖y - z‖)
    {V : Set T} (hV_open : IsOpen V) (hAV : compactMaxActiveSet g T₀ x ⊆ V) :
    ∀ᶠ y in 𝓝 x, compactMaxActiveSet g T₀ y ⊆ V := by
  have hLipG := isLocallyLipschitzWithAt_compactMaxFun hT_ne hT hK hU hg_cont hg_lip
  have hGx_cont : ContinuousAt (compactMaxFun g T₀) x := hLipG.continuousAt
  let S : Set T := T₀ \ V
  have hS_comp : IsCompact S := hT.diff hV_open
  rcases S.eq_empty_or_nonempty with hS_empty | hS_ne
  · filter_upwards with y t ht
    by_contra htV
    have htS : t ∈ S := ⟨ht.1, htV⟩
    rw [hS_empty] at htS
    exact htS
  · let gap : T → ℝ := fun t ↦ compactMaxFun g T₀ x - g t x
    have hgap_cont : ContinuousOn gap S :=
      continuousOn_const.sub ((hg_cont x (mem_of_mem_nhds hU)).mono sdiff_subset)
    obtain ⟨t₀, ht₀S, ht₀_min⟩ := hS_comp.exists_isMinOn hS_ne hgap_cont
    have hgap_pos : 0 < gap t₀ := by
      have hle := le_compactMaxFun hT (hg_cont x (mem_of_mem_nhds hU)) ht₀S.1
      have hne : g t₀ x ≠ compactMaxFun g T₀ x := fun heq ↦ ht₀S.2 (hAV ⟨ht₀S.1, heq⟩)
      exact sub_pos.2 (lt_of_le_of_ne hle hne)
    let ε : ℝ := gap t₀ / 3
    have hε : 0 < ε := by positivity
    have hε3 : 3 * ε = gap t₀ := by dsimp [ε]; ring
    have hG_nhds : ∀ᶠ y in 𝓝 x, |compactMaxFun g T₀ y - compactMaxFun g T₀ x| < ε := by
      have := hGx_cont.tendsto.eventually (Metric.ball_mem_nhds (compactMaxFun g T₀ x) hε)
      filter_upwards [this] with y hy
      simpa [Metric.mem_ball, Real.dist_eq] using hy
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (Filter.inter_mem hU hG_nhds)
    let δ : ℝ := min r (ε / (K + 1))
    have hδ : 0 < δ := lt_min hr (by positivity)
    filter_upwards [Metric.ball_mem_nhds x hδ] with y hy_ball t ht_act
    have hyU : y ∈ U := (hball (Metric.ball_subset_ball (min_le_left _ _) hy_ball)).1
    have hyG : |compactMaxFun g T₀ y - compactMaxFun g T₀ x| < ε :=
      (hball (Metric.ball_subset_ball (min_le_left _ _) hy_ball)).2
    by_contra htV
    have htS : t ∈ S := ⟨ht_act.1, htV⟩
    have hgap_le : gap t₀ ≤ gap t := ht₀_min htS
    have hdist_y : ‖y - x‖ < ε / (K + 1) := by
      have := Metric.mem_ball.1 hy_ball
      rw [dist_eq_norm] at this
      exact this.trans_le (min_le_right _ _)
    have hlip_yx : |g t y - g t x| ≤ K * ‖y - x‖ :=
      hg_lip t ht_act.1 y hyU x (mem_of_mem_nhds hU)
    have hK_lt : K * ‖y - x‖ < ε := by
      calc K * ‖y - x‖ ≤ K * (ε / (K + 1)) := mul_le_mul_of_nonneg_left hdist_y.le hK
        _ < (K + 1) * (ε / (K + 1)) := mul_lt_mul_of_pos_right (lt_add_one K) (by positivity)
        _ = ε := by field_simp
    have hgy_lt : g t y < compactMaxFun g T₀ y := by
      have h1 := (abs_lt.1 hyG).1
      have h2 := (le_abs_self _).trans hlip_yx
      have hact_eq : gap t = compactMaxFun g T₀ x - g t x := rfl
      linarith
    have hgt : g t y = compactMaxFun g T₀ y := ht_act.2
    linarith

end UniformLip

section ClarkeMaxNormed

variable {E T : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace T]

/-- Directional derivative upper bound for `compactMaxFun g T₀`: if `T₀` is nonempty and compact,
`t ↦ g t y` is continuous on `T₀` for `y ∈ U ∈ 𝓝 x`, `(g_t)` is uniformly `K`-Lipschitz on `U`,
and for every active `t` the directional derivative bound `(g_s)°(y; v) < r` persists near
`(t, x)` in `T₀ × E`, then `clarkeDirDeriv (compactMaxFun g T₀) x v ≤ r`. -/
theorem clarkeDirDeriv_compactMaxFun_le_of_forall_lt {g : T → E → ℝ} {T₀ : Set T}
    (hT_ne : T₀.Nonempty) (hT : IsCompact T₀) {x v : E} {K : ℝ} (hK : 0 ≤ K) {U : Set E}
    (hU : U ∈ 𝓝 x) (hg_cont : ∀ y ∈ U, ContinuousOn (fun t ↦ g t y) T₀)
    (hg_lip : ∀ t ∈ T₀, ∀ y ∈ U, ∀ z ∈ U, |g t y - g t z| ≤ K * ‖y - z‖) {r : ℝ}
    (husc : ∀ t ∈ compactMaxActiveSet g T₀ x,
      ∃ V, IsOpen V ∧ t ∈ V ∧ ∃ W ∈ 𝓝 x, ∀ s ∈ V ∩ T₀, ∀ y ∈ W,
        clarkeDirDeriv (g s) y v < (r : EReal)) :
    clarkeDirDeriv (compactMaxFun g T₀) x v ≤ (r : EReal) := by
  rcases eq_or_ne v 0 with rfl | hv_ne
  · rw [clarkeDirDeriv_zero_right]
    obtain ⟨t₀, ht₀⟩ := nonempty_compactMaxActiveSet hT_ne hT (hg_cont x (mem_of_mem_nhds hU))
    obtain ⟨V, _, ht₀V, W, hW, hlt⟩ := husc t₀ ht₀
    have h0 := hlt t₀ ⟨ht₀V, ht₀.1⟩ x (mem_of_mem_nhds hW)
    rw [clarkeDirDeriv_zero_right] at h0
    exact h0.le
  · have hv_pos : 0 < ‖v‖ := norm_pos_iff.2 hv_ne
    have hA_comp : IsCompact (compactMaxActiveSet g T₀ x) :=
      isCompact_compactMaxActiveSet hT (hg_cont x (mem_of_mem_nhds hU))
    choose V hV_open htV W hW hlt using
      fun t : compactMaxActiveSet g T₀ x ↦ husc t.1 t.2
    have hcov : compactMaxActiveSet g T₀ x ⊆ ⋃ t : compactMaxActiveSet g T₀ x, V t :=
      fun t ht ↦ mem_iUnion.2 ⟨⟨t, ht⟩, htV ⟨t, ht⟩⟩
    obtain ⟨F, hF⟩ := hA_comp.elim_finite_subcover (fun t : compactMaxActiveSet g T₀ x ↦ V t)
      (fun t ↦ hV_open t) hcov
    let V₀ : Set T := ⋃ t ∈ F, V t
    have hV₀_open : IsOpen V₀ := isOpen_biUnion fun t _ ↦ hV_open t
    let W₀ : Set E := U ∩ ⋂ t ∈ F, W t
    have hW₀ : W₀ ∈ 𝓝 x :=
      Filter.inter_mem hU ((Filter.biInter_mem F.finite_toSet).2 fun t _ ↦ hW t)
    have hact_ev : ∀ᶠ y in 𝓝 x, compactMaxActiveSet g T₀ y ⊆ V₀ :=
      eventually_activeSet_subset_of_isOpen hT_ne hT hK hU hg_cont hg_lip hV₀_open hF
    obtain ⟨r₀, hr₀, hball⟩ := Metric.mem_nhds_iff.1 (Filter.inter_mem hW₀ hact_ev)
    rw [clarkeDirDeriv_def]
    refine ereal_limsup_le_of_eventually_le ?_
    have hτ_pos : 0 < r₀ / (2 * ‖v‖) := by positivity
    filter_upwards [prod_mem_prod (Metric.ball_mem_nhds x (half_pos hr₀))
      (Ioo_mem_nhdsGT hτ_pos)] with p ⟨hp1, hτ0, hτ1⟩
    have hp1_ball : p.1 ∈ Metric.ball x r₀ := Metric.ball_subset_ball (half_le_self hr₀.le) hp1
    have hp2_ball : p.1 + p.2 • v ∈ Metric.ball x r₀ := by
      rw [Metric.mem_ball, dist_eq_norm] at hp1 ⊢
      rw [show p.1 + p.2 • v - x = (p.1 - x) + p.2 • v by abel]
      have htv : ‖p.2 • v‖ < r₀ / 2 := by
        rw [norm_smul, Real.norm_of_nonneg hτ0.le]
        calc p.2 * ‖v‖ < (r₀ / (2 * ‖v‖)) * ‖v‖ := mul_lt_mul_of_pos_right hτ1 hv_pos
          _ = r₀ / 2 := by field_simp [hv_pos.ne']
      exact (norm_add_le _ _).trans_lt ((add_lt_add hp1 htv).trans_eq (add_halves r₀))
    have hp2_U : p.1 + p.2 • v ∈ U := (hball hp2_ball).1.1
    have hp1_U : p.1 ∈ U := (hball hp1_ball).1.1
    obtain ⟨s, hs_act⟩ := nonempty_compactMaxActiveSet hT_ne hT (hg_cont _ hp2_U)
    have hs_V₀ : s ∈ V₀ := (hball hp2_ball).2 hs_act
    obtain ⟨t, htF, hsVt⟩ := mem_iUnion₂.1 hs_V₀
    have hgs_diff : compactMaxFun g T₀ (p.1 + p.2 • v) - compactMaxFun g T₀ p.1 ≤
        g s (p.1 + p.2 • v) - g s p.1 := by
      have hle := le_compactMaxFun hT (hg_cont _ hp1_U) hs_act.1
      rw [← hs_act.2]; linarith
    have hne_seg : p.1 ≠ p.1 + p.2 • v := by
      intro h; apply hv_ne
      have h0 : p.2 • v = 0 := by
        have := congrArg (· - p.1) h; simpa using this.symm
      exact (smul_eq_zero.1 h0).resolve_left hτ0.ne'
    have hgs_lip_seg : ∀ z ∈ segment ℝ p.1 (p.1 + p.2 • v), IsLocallyLipschitzAt (g s) z := by
      intro z hz
      have hz_ball : z ∈ Metric.ball x r₀ :=
        (convex_ball x r₀).segment_subset hp1_ball hp2_ball hz
      refine ⟨K, (isLocallyLipschitzWithAt_iff).2 ⟨hK, Metric.ball x r₀,
        Metric.isOpen_ball.mem_nhds hz_ball, fun a ha b hb ↦ ?_⟩⟩
      exact hg_lip s hs_act.1 a (hball ha).1.1 b (hball hb).1.1
    obtain ⟨z, hz_open, ξ, hξ_sub, heq⟩ :=
      exists_mem_openSegment_clarkeSubdiff_eq hne_seg hgs_lip_seg
    have hz_ball : z ∈ Metric.ball x r₀ :=
      (convex_ball x r₀).segment_subset hp1_ball hp2_ball
        (openSegment_subset_segment _ _ _ hz_open)
    have hzW : z ∈ W t := (mem_iInter₂.1 (hball hz_ball).1.2) t htF
    have hξv_lt : (ξ v : EReal) < (r : EReal) :=
      (hξ_sub v).trans_lt (hlt t s ⟨hsVt, hs_act.1⟩ z hzW)
    rw [EReal.coe_lt_coe_iff] at hξv_lt
    have hquot : (g s (p.1 + p.2 • v) - g s p.1) / p.2 = ξ v := by
      rw [heq, show (p.1 + p.2 • v) - p.1 = p.2 • v by abel, map_smul, smul_eq_mul,
        mul_div_cancel_left₀ _ hτ0.ne']
    rw [EReal.coe_le_coe_iff, div_le_iff₀ hτ0]
    have hle1 : g s (p.1 + p.2 • v) - g s p.1 = p.2 * ξ v := by
      rw [← hquot, mul_div_cancel₀ _ hτ0.ne']
    nlinarith

/-- **Clarke compact-max subdifferential rule** (generalizing Clarke Theorem 2.8.2 without
separability or metrizability): under uniform local Lipschitzness of `(g_t)` on `T₀ × U`,
continuity of `t ↦ g t y` on `T₀` for `y ∈ U`, and local persistence of directional derivatives,
`clarkeSubdiff (compactMaxFun g T₀) x` is contained in the weak-* closed convex hull of
`⋃ t ∈ compactMaxActiveSet g T₀ x, clarkeSubdiff (g t) x`. -/
theorem clarkeSubdiff_compactMaxFun_subset {g : T → E → ℝ} {T₀ : Set T} (hT_ne : T₀.Nonempty)
    (hT : IsCompact T₀) {x : E} {K : ℝ} (hK : 0 ≤ K) {U : Set E} (hU : U ∈ 𝓝 x)
    (hg_cont : ∀ y ∈ U, ContinuousOn (fun t ↦ g t y) T₀)
    (hg_lip : ∀ t ∈ T₀, ∀ y ∈ U, ∀ z ∈ U, |g t y - g t z| ≤ K * ‖y - z‖)
    (husc : ∀ v : E, ∀ r : ℝ, ∀ t ∈ compactMaxActiveSet g T₀ x,
      clarkeDirDeriv (g t) x v < (r : EReal) →
        ∃ V, IsOpen V ∧ t ∈ V ∧ ∃ W ∈ 𝓝 x, ∀ s ∈ V ∩ T₀, ∀ y ∈ W,
          clarkeDirDeriv (g s) y v < (r : EReal)) :
    clarkeSubdiff (compactMaxFun g T₀) x ⊆
      weakStarClosure
        (convexHull ℝ (⋃ t ∈ compactMaxActiveSet g T₀ x, clarkeSubdiff (g t) x)) := by
  let S : Set (StrongDual ℝ E) :=
    convexHull ℝ (⋃ t ∈ compactMaxActiveSet g T₀ x, clarkeSubdiff (g t) x)
  intro ξ hξ
  by_contra hnot
  obtain ⟨v, u, hlt, hu_lt⟩ :=
    exists_weakStar_sep_of_notMem_weakStarClosure (convex_convexHull ℝ _) hnot
  have hact_lt : ∀ t ∈ compactMaxActiveSet g T₀ x, clarkeDirDeriv (g t) x v < (u : EReal) := by
    intro t ht
    have hgt_lip : IsLocallyLipschitzWithAt K (g t) x :=
      (isLocallyLipschitzWithAt_iff).2 ⟨hK, U, hU, hg_lip t ht.1⟩
    obtain ⟨η, hη, heq⟩ := hgt_lip.exists_mem_clarkeSubdiff_apply_eq v
    have hηS : η ∈ weakStarClosure S :=
      subset_weakStarClosure (subset_convexHull ℝ _ (mem_biUnion ht hη))
    have hη_lt := hlt η hηS
    rwa [← heq, EReal.coe_lt_coe_iff]
  have hG_le := clarkeDirDeriv_compactMaxFun_le_of_forall_lt hT_ne hT hK hU hg_cont hg_lip
    fun t ht ↦ husc v u t ht (hact_lt t ht)
  have hξ_le := (mem_clarkeSubdiff_iff.1 hξ v).trans hG_le
  rw [EReal.coe_le_coe_iff] at hξ_le
  linarith

private lemma husc_of_closedGraph {g : T → E → ℝ} {T₀ : Set T} {x : E} {K : ℝ} (hK : 0 ≤ K)
    {U : Set E} (hU : IsOpen U) (hxU : x ∈ U)
    (hg_lip : ∀ t ∈ T₀, ∀ y ∈ U, ∀ z ∈ U, |g t y - g t z| ≤ K * ‖y - z‖)
    (hcg : IsClosed {q : (↥T₀ × ↥U) × WeakDual ℝ E |
      WeakDual.toStrongDual q.2 ∈ clarkeSubdiff (g q.1.1.1) q.1.2.1})
    (v : E) (r : ℝ) {t : T} (ht : t ∈ T₀) (hlt : clarkeDirDeriv (g t) x v < (r : EReal)) :
    ∃ V, IsOpen V ∧ t ∈ V ∧ ∃ W ∈ 𝓝 x, ∀ s ∈ V ∩ T₀, ∀ y ∈ W,
      clarkeDirDeriv (g s) y v < (r : EReal) := by
  classical
  have hB_comp :
      IsCompact (WeakDual.toStrongDual (𝕜 := ℝ) (E := E) ⁻¹' Metric.closedBall 0 K) :=
    WeakDual.isCompact_closedBall (𝕜 := ℝ) (E := E) 0 K
  have hO_closed : IsClosed ({η : WeakDual ℝ E | r ≤ η v}) :=
    isClosed_Ici.preimage (WeakDual.eval_continuous v)
  have hF_comp : IsCompact ((WeakDual.toStrongDual (𝕜 := ℝ) (E := E) ⁻¹' Metric.closedBall 0 K) ∩
      {η : WeakDual ℝ E | r ≤ η v}) :=
    hB_comp.inter_right hO_closed
  have hcover : ∀ η ∈ (WeakDual.toStrongDual (𝕜 := ℝ) (E := E) ⁻¹' Metric.closedBall 0 K) ∩
      {η : WeakDual ℝ E | r ≤ η v},
      ∃ V : Set T, IsOpen V ∧ t ∈ V ∧ ∃ W : Set E, IsOpen W ∧ x ∈ W ∧
      ∃ O : Set (WeakDual ℝ E), IsOpen O ∧ η ∈ O ∧
      ∀ s ∈ V ∩ T₀, ∀ y ∈ W ∩ U, ∀ η' ∈ O,
        WeakDual.toStrongDual η' ∉ clarkeSubdiff (g s) y := by
    intro η hη
    have hnot : (((⟨t, ht⟩ : ↥T₀), (⟨x, hxU⟩ : ↥U)), η) ∈
        ({q : (↥T₀ × ↥U) × WeakDual ℝ E |
          WeakDual.toStrongDual q.2 ∈ clarkeSubdiff (g q.1.1.1) q.1.2.1})ᶜ := by
      intro hmem
      have hη_le := (mem_clarkeSubdiff_iff.1 hmem v).trans_lt hlt
      rw [WeakDual.toStrongDual_apply, EReal.coe_lt_coe_iff] at hη_le
      linarith [show r ≤ η v from hη.2]
    have hnhds : ({q : (↥T₀ × ↥U) × WeakDual ℝ E |
        WeakDual.toStrongDual q.2 ∈ clarkeSubdiff (g q.1.1.1) q.1.2.1})ᶜ ∈
        𝓝 (((⟨t, ht⟩ : ↥T₀), (⟨x, hxU⟩ : ↥U)), η) :=
      hcg.isOpen_compl.mem_nhds hnot
    rw [nhds_prod_eq, Filter.mem_prod_iff] at hnhds
    rcases hnhds with ⟨A, hA, O, hO, hAO⟩
    rw [nhds_prod_eq, Filter.mem_prod_iff] at hA
    rcases hA with ⟨A₁, hA₁, A₂, hA₂, hA12⟩
    rcases mem_nhds_iff.1 hA₁ with ⟨Vsub, hVsub_sub, hVsub_open, htVsub⟩
    rcases mem_nhds_iff.1 hA₂ with ⟨Wsub, hWsub_sub, hWsub_open, hxWsub⟩
    rcases mem_nhds_iff.1 hO with ⟨O', hO'_sub, hO'_open, hηO'⟩
    rw [isOpen_induced_iff] at hVsub_open hWsub_open
    rcases hVsub_open with ⟨V, hV_open, hV_eq⟩
    rcases hWsub_open with ⟨W, hW_open, hW_eq⟩
    have htV : t ∈ V := by
      change (⟨t, ht⟩ : ↥T₀) ∈ Subtype.val ⁻¹' V
      rw [hV_eq]; exact htVsub
    have hxW : x ∈ W := by
      change (⟨x, hxU⟩ : ↥U) ∈ Subtype.val ⁻¹' W
      rw [hW_eq]; exact hxWsub
    refine ⟨V, hV_open, htV, W, hW_open, hxW, O', hO'_open, hηO', ?_⟩
    intro s ⟨hsV, hsT⟩ y ⟨hyW, hyU⟩ η' hη' hmem
    have hs₁ : (⟨s, hsT⟩ : ↥T₀) ∈ A₁ := by
      refine hVsub_sub ?_
      rw [← hV_eq]
      exact hsV
    have hy₂ : (⟨y, hyU⟩ : ↥U) ∈ A₂ := by
      refine hWsub_sub ?_
      rw [← hW_eq]
      exact hyW
    have hmemS : ((⟨s, hsT⟩, ⟨y, hyU⟩), η') ∈
        {q : (↥T₀ × ↥U) × WeakDual ℝ E |
          WeakDual.toStrongDual q.2 ∈ clarkeSubdiff (g q.1.1.1) q.1.2.1} := hmem
    exact hAO ⟨hA12 ⟨hs₁, hy₂⟩, hO'_sub hη'⟩ hmemS
  let F : Set (WeakDual ℝ E) :=
    (WeakDual.toStrongDual (𝕜 := ℝ) (E := E) ⁻¹' Metric.closedBall 0 K) ∩
      {η : WeakDual ℝ E | r ≤ η v}
  let V : WeakDual ℝ E → Set T := fun η ↦
    if hη : η ∈ F then (hcover η hη).choose else Set.univ
  let W : WeakDual ℝ E → Set E := fun η ↦
    if hη : η ∈ F then (hcover η hη).choose_spec.2.2.choose else Set.univ
  let O : WeakDual ℝ E → Set (WeakDual ℝ E) := fun η ↦
    if hη : η ∈ F then (hcover η hη).choose_spec.2.2.choose_spec.2.2.choose else Set.univ
  have hV_open : ∀ η ∈ F, IsOpen (V η) := fun η hη ↦ by
    simpa [V, hη] using (hcover η hη).choose_spec.1
  have htV : ∀ η ∈ F, t ∈ V η := fun η hη ↦ by
    simpa [V, hη] using (hcover η hη).choose_spec.2.1
  have hW_open : ∀ η ∈ F, IsOpen (W η) := fun η hη ↦ by
    simpa [W, hη] using (hcover η hη).choose_spec.2.2.choose_spec.1
  have hxW : ∀ η ∈ F, x ∈ W η := fun η hη ↦ by
    simpa [W, hη] using (hcover η hη).choose_spec.2.2.choose_spec.2.1
  have hO_open : ∀ η ∈ F, IsOpen (O η) := fun η hη ↦ by
    simpa [O, hη] using (hcover η hη).choose_spec.2.2.choose_spec.2.2.choose_spec.1
  have hηO : ∀ η ∈ F, η ∈ O η := fun η hη ↦ by
    simpa [O, hη] using (hcover η hη).choose_spec.2.2.choose_spec.2.2.choose_spec.2.1
  have hdisj : ∀ η ∈ F, ∀ s ∈ V η ∩ T₀, ∀ y ∈ W η ∩ U, ∀ η' ∈ O η,
      WeakDual.toStrongDual η' ∉ clarkeSubdiff (g s) y := fun η hη ↦ by
    simpa [V, W, O, hη] using
      (hcover η hη).choose_spec.2.2.choose_spec.2.2.choose_spec.2.2
  have hF_cov : F ⊆ ⋃ η ∈ F, O η := fun η hη ↦ mem_iUnion₂.2 ⟨η, hη, hηO η hη⟩
  obtain ⟨ι, hιF, hι_fin, hι_cov⟩ := hF_comp.elim_finite_subcover_image hO_open hF_cov
  let V₀ : Set T := ⋂ η ∈ ι, V η
  let W₀ : Set E := U ∩ ⋂ η ∈ ι, W η
  have hV₀_open : IsOpen V₀ := hι_fin.isOpen_biInter fun η hη ↦ hV_open η (hιF hη)
  have htV₀ : t ∈ V₀ := mem_iInter₂.2 fun η hη ↦ htV η (hιF hη)
  have hW₀_open : IsOpen W₀ :=
    hU.inter (hι_fin.isOpen_biInter fun η hη ↦ hW_open η (hιF hη))
  have hxW₀ : x ∈ W₀ := ⟨hxU, mem_iInter₂.2 fun η hη ↦ hxW η (hιF hη)⟩
  refine ⟨V₀, hV₀_open, htV₀, W₀, hW₀_open.mem_nhds hxW₀, fun s ⟨hsV₀, hsT⟩ y hyW₀ ↦ ?_⟩
  have hgs_lip : IsLocallyLipschitzWithAt K (g s) y :=
    (isLocallyLipschitzWithAt_iff).2 ⟨hK, U, hU.mem_nhds hyW₀.1, hg_lip s hsT⟩
  obtain ⟨ξ, hξ_mem, heq⟩ := hgs_lip.exists_mem_clarkeSubdiff_apply_eq v
  have hηB : StrongDual.toWeakDual ξ ∈
      (WeakDual.toStrongDual (𝕜 := ℝ) (E := E) ⁻¹' Metric.closedBall 0 K) := by
    change WeakDual.toStrongDual (StrongDual.toWeakDual ξ) ∈ Metric.closedBall 0 K
    rw [StrongDual.toStrongDual_toWeakDual, Metric.mem_closedBall, dist_zero_right]
    exact hgs_lip.norm_le_of_mem_clarkeSubdiff hξ_mem
  have hξ_lt : ξ v < r := by
    by_contra hnot
    push Not at hnot
    have hmemF : StrongDual.toWeakDual ξ ∈ F :=
      ⟨hηB, by simpa [StrongDual.toWeakDual_apply] using hnot⟩
    obtain ⟨η, hηι, hξη⟩ := mem_iUnion₂.1 (hι_cov hmemF)
    have hs_in : s ∈ V η ∩ T₀ := ⟨mem_iInter₂.1 hsV₀ η hηι, hsT⟩
    have hy_in : y ∈ W η ∩ U := ⟨mem_iInter₂.1 hyW₀.2 η hηι, hyW₀.1⟩
    have hξ_sub : WeakDual.toStrongDual (StrongDual.toWeakDual ξ) ∈ clarkeSubdiff (g s) y := by
      rwa [StrongDual.toStrongDual_toWeakDual]
    exact hdisj η (hιF hηι) s hs_in y hy_in (StrongDual.toWeakDual ξ) hξη hξ_sub
  rw [← heq, EReal.coe_lt_coe_iff]
  exact hξ_lt

/-- Closed-graph specialization of `clarkeSubdiff_compactMaxFun_subset`: if the weak-*
subdifferential graph on `(T₀ × U) × WeakDual ℝ E` is closed, then `husc` holds automatically via
Banach–Alaoglu compactness of `WeakDual.closedBall 0 K` and the tube lemma. -/
theorem clarkeSubdiff_compactMaxFun_subset_of_closedGraph {g : T → E → ℝ} {T₀ : Set T}
    (hT_ne : T₀.Nonempty) (hT : IsCompact T₀) {x : E} {K : ℝ} (hK : 0 ≤ K) {U : Set E}
    (hU : IsOpen U) (hxU : x ∈ U) (hg_cont : ∀ y ∈ U, ContinuousOn (fun t ↦ g t y) T₀)
    (hg_lip : ∀ t ∈ T₀, ∀ y ∈ U, ∀ z ∈ U, |g t y - g t z| ≤ K * ‖y - z‖)
    (hcg : IsClosed {q : (↥T₀ × ↥U) × WeakDual ℝ E |
      WeakDual.toStrongDual q.2 ∈ clarkeSubdiff (g q.1.1.1) q.1.2.1}) :
    clarkeSubdiff (compactMaxFun g T₀) x ⊆
      weakStarClosure
        (convexHull ℝ (⋃ t ∈ compactMaxActiveSet g T₀ x, clarkeSubdiff (g t) x)) :=
  clarkeSubdiff_compactMaxFun_subset hT_ne hT hK (hU.mem_nhds hxU) hg_cont hg_lip
    fun v r _ ht hlt ↦ husc_of_closedGraph hK hU hxU hg_lip hcg v r ht.1 hlt

end ClarkeMaxNormed

end UniformLipschitzAndClarke

/-! ### Section 3: Compactness and Closedness of Active Subdifferential Hulls -/

section ActiveSubdiffCompactness

variable {E T : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace T]

/-- Weak-* compactness of active subdifferential unions: if `S` is compact, `(g_t)` is uniformly
`K`-Lipschitz near `x`, and `t ↦ (clarkeDirDeriv (g t) x v).toReal` is upper semicontinuous on
`S` for every `v : E`, then `StrongDual.toWeakDual '' (⋃ t ∈ S, clarkeSubdiff (g t) x)` is
compact in `WeakDual ℝ E`. -/
theorem isCompact_toWeakDual_biUnion_clarkeSubdiff_of_usc {g : T → E → ℝ} {S : Set T}
    (hS : IsCompact S) {x : E} {K : ℝ} (hK : 0 ≤ K) {U : Set E} (hU : U ∈ 𝓝 x)
    (hg_lip : ∀ t ∈ S, ∀ y ∈ U, ∀ z ∈ U, |g t y - g t z| ≤ K * ‖y - z‖)
    (husc : ∀ v : E, UpperSemicontinuousOn (fun t ↦ (clarkeDirDeriv (g t) x v).toReal) S) :
    IsCompact (StrongDual.toWeakDual '' (⋃ t ∈ S, clarkeSubdiff (g t) x)) := by
  let B : Set (WeakDual ℝ E) :=
    WeakDual.toStrongDual (𝕜 := ℝ) (E := E) ⁻¹' Metric.closedBall 0 K
  have hB_comp : IsCompact B := WeakDual.isCompact_closedBall (𝕜 := ℝ) (E := E) 0 K
  let Γ : Set (T × WeakDual ℝ E) :=
    {p | p.1 ∈ S ∧ WeakDual.toStrongDual p.2 ∈ clarkeSubdiff (g p.1) x}
  have heq_img : StrongDual.toWeakDual '' (⋃ t ∈ S, clarkeSubdiff (g t) x) = Prod.snd '' Γ := by
    ext η; simp only [mem_image, mem_iUnion, exists_prop, Prod.exists, Γ, mem_ofPred_eq]
    refine ⟨?_, ?_⟩
    · rintro ⟨ξ, ⟨t, htS, hξ⟩, rfl⟩
      refine ⟨t, StrongDual.toWeakDual ξ, ⟨htS, ?_⟩, rfl⟩
      rwa [StrongDual.toStrongDual_toWeakDual]
    · rintro ⟨t, η', ⟨htS, hη'⟩, rfl⟩
      exact ⟨WeakDual.toStrongDual η', ⟨t, htS, hη'⟩, WeakDual.toWeakDual_toStrongDual η'⟩
  have hΓ_sub : Γ ⊆ S ×ˢ B := by
    rintro ⟨t, η⟩ ⟨htS, hη⟩
    refine ⟨htS, ?_⟩
    have hgt_lip : IsLocallyLipschitzWithAt K (g t) x :=
      (isLocallyLipschitzWithAt_iff).2 ⟨hK, U, hU, hg_lip t htS⟩
    simpa [B, Metric.mem_closedBall, dist_zero_right] using hgt_lip.norm_le_of_mem_clarkeSubdiff hη
  have hclosed_slice : ∀ v : E, ∃ V : Set (T × WeakDual ℝ E), IsClosed V ∧
      (S ×ˢ B) ∩ {p : T × WeakDual ℝ E | (0 : ℝ) ≤ (clarkeDirDeriv (g p.1) x v).toReal - p.2 v} =
        (S ×ˢ B) ∩ V := by
    intro v
    let φ : T × WeakDual ℝ E → ℝ := fun p ↦ (clarkeDirDeriv (g p.1) x v).toReal - p.2 v
    have hφ_usc : UpperSemicontinuousOn φ (S ×ˢ B) := by
      have h1 : UpperSemicontinuousOn (fun p : T × WeakDual ℝ E ↦
          (clarkeDirDeriv (g p.1) x v).toReal) (S ×ˢ B) :=
        (husc v).comp continuousOn_fst mapsTo_fst_prod
      have h2 : UpperSemicontinuousOn (fun p : T × WeakDual ℝ E ↦ -p.2 v) (S ×ˢ B) :=
        ((WeakDual.eval_continuous v).comp continuous_snd).neg.continuousOn.upperSemicontinuousOn
      simpa only [φ, sub_eq_add_neg] using h1.add h2
    exact upperSemicontinuousOn_iff_preimage_Ici.1 hφ_usc 0
  choose V hV_closed hV_eq using hclosed_slice
  have hΓ_eq : Γ = (S ×ˢ B) ∩ ⋂ v : E, V v := by
    ext ⟨t, η⟩
    refine ⟨fun ⟨htS, hη⟩ ↦ ?_, fun ⟨⟨htS, hηB⟩, hV⟩ ↦ ⟨htS, fun v ↦ ?_⟩⟩
    · have hSB : (t, η) ∈ S ×ˢ B := hΓ_sub ⟨htS, hη⟩
      refine ⟨hSB, mem_iInter.2 fun v ↦ ?_⟩
      have hgt_lip : IsLocallyLipschitzWithAt K (g t) x :=
        (isLocallyLipschitzWithAt_iff).2 ⟨hK, U, hU, hg_lip t htS⟩
      have hv := (mem_clarkeSubdiff_iff.1 hη v).trans_eq (hgt_lip.coe_toReal_clarkeDirDeriv v).symm
      rw [WeakDual.toStrongDual_apply, EReal.coe_le_coe_iff] at hv
      have hmem : (t, η) ∈ (S ×ˢ B) ∩
          {p : T × WeakDual ℝ E | (0 : ℝ) ≤ (clarkeDirDeriv (g p.1) x v).toReal - p.2 v} :=
        ⟨hSB, sub_nonneg.2 hv⟩
      rw [hV_eq v] at hmem
      exact hmem.2
    · have hmem : (t, η) ∈ (S ×ˢ B) ∩ V v := ⟨⟨htS, hηB⟩, mem_iInter.1 hV v⟩
      rw [← hV_eq v] at hmem
      have hle : η v ≤ (clarkeDirDeriv (g t) x v).toReal := sub_nonneg.1 hmem.2
      have hgt_lip : IsLocallyLipschitzWithAt K (g t) x :=
        (isLocallyLipschitzWithAt_iff).2 ⟨hK, U, hU, hg_lip t htS⟩
      rw [← hgt_lip.coe_toReal_clarkeDirDeriv v, WeakDual.toStrongDual_apply, EReal.coe_le_coe_iff]
      exact hle
  have hΓ_comp : IsCompact Γ := by
    rw [hΓ_eq]
    exact (hS.prod hB_comp).inter_right (isClosed_iInter hV_closed)
  rw [heq_img]
  exact hΓ_comp.image continuous_snd

/-- Weak-* compactness of the preimage of `⋃ t ∈ S, clarkeSubdiff (g t) x` in `WeakDual ℝ E`,
valid in arbitrary real normed spaces without finite-dimensionality. -/
theorem isCompact_preimage_toStrongDual_biUnion_clarkeSubdiff {g : T → E → ℝ} {S : Set T}
    (hS : IsCompact S) {x : E} {K : ℝ} (hK : 0 ≤ K) {U : Set E} (hU : U ∈ 𝓝 x)
    (hg_lip : ∀ t ∈ S, ∀ y ∈ U, ∀ z ∈ U, |g t y - g t z| ≤ K * ‖y - z‖)
    (husc : ∀ v : E, UpperSemicontinuousOn (fun t ↦ (clarkeDirDeriv (g t) x v).toReal) S) :
    IsCompact ((WeakDual.toStrongDual (𝕜 := ℝ) (E := E)) ⁻¹'
      (⋃ t ∈ S, clarkeSubdiff (g t) x)) := by
  have heq : (WeakDual.toStrongDual (𝕜 := ℝ) (E := E)) ⁻¹'
      (⋃ t ∈ S, clarkeSubdiff (g t) x) =
      StrongDual.toWeakDual '' (⋃ t ∈ S, clarkeSubdiff (g t) x) := by
    ext η
    exact ⟨fun h ↦ ⟨WeakDual.toStrongDual η, h, rfl⟩, fun ⟨_, hξ, h⟩ ↦ h ▸ hξ⟩
  exact heq ▸ isCompact_toWeakDual_biUnion_clarkeSubdiff_of_usc hS hK hU hg_lip husc

/-- Weak-* closedness of the preimage of `⋃ t ∈ S, clarkeSubdiff (g t) x` in `WeakDual ℝ E`,
valid in arbitrary real normed spaces without finite-dimensionality. -/
theorem isClosed_preimage_toStrongDual_biUnion_clarkeSubdiff {g : T → E → ℝ} {S : Set T}
    (hS : IsCompact S) {x : E} {K : ℝ} (hK : 0 ≤ K) {U : Set E} (hU : U ∈ 𝓝 x)
    (hg_lip : ∀ t ∈ S, ∀ y ∈ U, ∀ z ∈ U, |g t y - g t z| ≤ K * ‖y - z‖)
    (husc : ∀ v : E, UpperSemicontinuousOn (fun t ↦ (clarkeDirDeriv (g t) x v).toReal) S) :
    IsClosed ((WeakDual.toStrongDual (𝕜 := ℝ) (E := E)) ⁻¹'
      (⋃ t ∈ S, clarkeSubdiff (g t) x)) :=
  (isCompact_preimage_toStrongDual_biUnion_clarkeSubdiff hS hK hU hg_lip husc).isClosed

/-- In any finite-dimensional normed space over an `RCLike` scalar field `𝕜` (`ℝ` or `ℂ`),
`⋃ t ∈ S, clarkeSubdiff (g t) x` is norm-compact under compactness of `S`, uniform local
Lipschitzness near `x`, and upper semicontinuity in `t`. -/
theorem isCompact_biUnion_clarkeSubdiff_of_rclike {𝕜 : Type*} [RCLike 𝕜] [NormedSpace 𝕜 E]
    [IsScalarTower ℝ 𝕜 E] [FiniteDimensional 𝕜 E]
    {g : T → E → ℝ} {S : Set T} (hS : IsCompact S) {x : E} {K : ℝ} (hK : 0 ≤ K) {U : Set E}
    (hU : U ∈ 𝓝 x) (hg_lip : ∀ t ∈ S, ∀ y ∈ U, ∀ z ∈ U, |g t y - g t z| ≤ K * ‖y - z‖)
    (husc : ∀ v : E, UpperSemicontinuousOn (fun t ↦ (clarkeDirDeriv (g t) x v).toReal) S) :
    IsCompact (⋃ t ∈ S, clarkeSubdiff (g t) x) := by
  have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ 𝕜 E
  let _ : FiniteDimensional ℝ (StrongDual ℝ E) := ContinuousLinearMap.finiteDimensional
  have hw_comp := isCompact_toWeakDual_biUnion_clarkeSubdiff_of_usc hS hK hU hg_lip husc
  have hclosed : IsClosed (⋃ t ∈ S, clarkeSubdiff (g t) x) := by
    have heq : (⋃ t ∈ S, clarkeSubdiff (g t) x) =
        StrongDual.toWeakDual ⁻¹' (StrongDual.toWeakDual '' (⋃ t ∈ S, clarkeSubdiff (g t) x)) :=
      (Set.preimage_image_eq _ StrongDual.toWeakDual.injective).symm
    rw [heq]
    exact hw_comp.isClosed.preimage NormedSpace.Dual.toWeakDual_continuous
  have hsub : (⋃ t ∈ S, clarkeSubdiff (g t) x) ⊆ Metric.closedBall (0 : StrongDual ℝ E) K := by
    rintro ξ hξ
    obtain ⟨t, htS, hξt⟩ := mem_iUnion₂.1 hξ
    have hgt_lip : IsLocallyLipschitzWithAt K (g t) x :=
      (isLocallyLipschitzWithAt_iff).2 ⟨hK, U, hU, hg_lip t htS⟩
    simpa [Metric.mem_closedBall, dist_zero_right] using hgt_lip.norm_le_of_mem_clarkeSubdiff hξt
  exact (isCompact_closedBall (0 : StrongDual ℝ E) K).of_isClosed_subset hclosed hsub

/-- In finite dimensions, `⋃ t ∈ S, clarkeSubdiff (g t) x` is norm-compact under compactness of
`S`, uniform local Lipschitzness near `x`, and upper semicontinuity in `t`. -/
theorem isCompact_biUnion_clarkeSubdiff_of_finiteDimensional [FiniteDimensional ℝ E]
    {g : T → E → ℝ} {S : Set T} (hS : IsCompact S) {x : E} {K : ℝ} (hK : 0 ≤ K) {U : Set E}
    (hU : U ∈ 𝓝 x) (hg_lip : ∀ t ∈ S, ∀ y ∈ U, ∀ z ∈ U, |g t y - g t z| ≤ K * ‖y - z‖)
    (husc : ∀ v : E, UpperSemicontinuousOn (fun t ↦ (clarkeDirDeriv (g t) x v).toReal) S) :
    IsCompact (⋃ t ∈ S, clarkeSubdiff (g t) x) :=
  isCompact_biUnion_clarkeSubdiff_of_rclike (𝕜 := ℝ) hS hK hU hg_lip husc

/-- In any finite-dimensional normed space over an `RCLike` scalar field `𝕜` (`ℝ` or `ℂ`),
`convexHull ℝ (⋃ t ∈ S, clarkeSubdiff (g t) x)` is norm-compact by Carathéodory's theorem under
upper semicontinuity in `t`. -/
theorem isCompact_convexHull_biUnion_clarkeSubdiff_of_rclike {𝕜 : Type*} [RCLike 𝕜]
    [NormedSpace 𝕜 E] [IsScalarTower ℝ 𝕜 E] [FiniteDimensional 𝕜 E]
    {g : T → E → ℝ} {S : Set T} (hS : IsCompact S) {x : E} {K : ℝ} (hK : 0 ≤ K) {U : Set E}
    (hU : U ∈ 𝓝 x) (hg_lip : ∀ t ∈ S, ∀ y ∈ U, ∀ z ∈ U, |g t y - g t z| ≤ K * ‖y - z‖)
    (husc : ∀ v : E, UpperSemicontinuousOn (fun t ↦ (clarkeDirDeriv (g t) x v).toReal) S) :
    IsCompact (convexHull ℝ (⋃ t ∈ S, clarkeSubdiff (g t) x)) := by
  have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ 𝕜 E
  let _ : FiniteDimensional ℝ (StrongDual ℝ E) := ContinuousLinearMap.finiteDimensional
  exact (isCompact_biUnion_clarkeSubdiff_of_rclike (𝕜 := 𝕜) hS hK hU hg_lip husc).convexHull

/-- In finite dimensions, `convexHull ℝ (⋃ t ∈ S, clarkeSubdiff (g t) x)` is norm-compact by
Carathéodory's theorem under upper semicontinuity in `t`. -/
theorem isCompact_convexHull_biUnion_clarkeSubdiff_of_finiteDimensional [FiniteDimensional ℝ E]
    {g : T → E → ℝ} {S : Set T} (hS : IsCompact S) {x : E} {K : ℝ} (hK : 0 ≤ K) {U : Set E}
    (hU : U ∈ 𝓝 x) (hg_lip : ∀ t ∈ S, ∀ y ∈ U, ∀ z ∈ U, |g t y - g t z| ≤ K * ‖y - z‖)
    (husc : ∀ v : E, UpperSemicontinuousOn (fun t ↦ (clarkeDirDeriv (g t) x v).toReal) S) :
    IsCompact (convexHull ℝ (⋃ t ∈ S, clarkeSubdiff (g t) x)) :=
  isCompact_convexHull_biUnion_clarkeSubdiff_of_rclike (𝕜 := ℝ) hS hK hU hg_lip husc

/-- In any finite-dimensional normed space over an `RCLike` scalar field `𝕜` (`ℝ` or `ℂ`),
`convexHull ℝ (⋃ t ∈ S, clarkeSubdiff (g t) x)` has weak-* closed preimage in `WeakDual ℝ E`. -/
theorem isClosed_convexHull_biUnion_clarkeSubdiff_of_rclike {𝕜 : Type*} [RCLike 𝕜]
    [NormedSpace 𝕜 E] [IsScalarTower ℝ 𝕜 E] [FiniteDimensional 𝕜 E]
    {g : T → E → ℝ} {S : Set T} (hS : IsCompact S) {x : E} {K : ℝ} (hK : 0 ≤ K) {U : Set E}
    (hU : U ∈ 𝓝 x) (hg_lip : ∀ t ∈ S, ∀ y ∈ U, ∀ z ∈ U, |g t y - g t z| ≤ K * ‖y - z‖)
    (husc : ∀ v : E, UpperSemicontinuousOn (fun t ↦ (clarkeDirDeriv (g t) x v).toReal) S) :
    IsClosed ((WeakDual.toStrongDual (𝕜 := ℝ) (E := E)) ⁻¹'
      convexHull ℝ (⋃ t ∈ S, clarkeSubdiff (g t) x)) := by
  have hcomp := isCompact_convexHull_biUnion_clarkeSubdiff_of_rclike (𝕜 := 𝕜)
    hS hK hU hg_lip husc
  have hw_comp : IsCompact (StrongDual.toWeakDual ''
      convexHull ℝ (⋃ t ∈ S, clarkeSubdiff (g t) x)) :=
    hcomp.image NormedSpace.Dual.toWeakDual_continuous
  have heq : (WeakDual.toStrongDual (𝕜 := ℝ) (E := E)) ⁻¹'
      convexHull ℝ (⋃ t ∈ S, clarkeSubdiff (g t) x) =
      StrongDual.toWeakDual '' convexHull ℝ (⋃ t ∈ S, clarkeSubdiff (g t) x) := by
    ext η; exact ⟨fun h ↦ ⟨WeakDual.toStrongDual η, h, rfl⟩,
      fun ⟨_, hξ, h⟩ ↦ h ▸ hξ⟩
  exact heq ▸ hw_comp.isClosed

/-- In finite dimensions, `convexHull ℝ (⋃ t ∈ S, clarkeSubdiff (g t) x)` has weak-* closed
preimage in `WeakDual ℝ E`. -/
theorem isClosed_convexHull_biUnion_clarkeSubdiff_of_finiteDimensional [FiniteDimensional ℝ E]
    {g : T → E → ℝ} {S : Set T} (hS : IsCompact S) {x : E} {K : ℝ} (hK : 0 ≤ K) {U : Set E}
    (hU : U ∈ 𝓝 x) (hg_lip : ∀ t ∈ S, ∀ y ∈ U, ∀ z ∈ U, |g t y - g t z| ≤ K * ‖y - z‖)
    (husc : ∀ v : E, UpperSemicontinuousOn (fun t ↦ (clarkeDirDeriv (g t) x v).toReal) S) :
    IsClosed ((WeakDual.toStrongDual (𝕜 := ℝ) (E := E)) ⁻¹'
      convexHull ℝ (⋃ t ∈ S, clarkeSubdiff (g t) x)) :=
  isClosed_convexHull_biUnion_clarkeSubdiff_of_rclike (𝕜 := ℝ) hS hK hU hg_lip husc

end ActiveSubdiffCompactness

/-! ### Section 4: Cone-Linearized Dual Unit Slices and K-Convexity -/

section ConeLinearization

variable {E Y : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

section StrongDualUnit

variable [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- The weak-* compact unit-ball slice `strongDualUnit K := K^+ ∩ B_{Y^*}` of the strong dual cone
`K.strongDual` inside `WeakDual ℝ Y`. -/
noncomputable def strongDualUnit (K : ProperCone ℝ Y) : Set (WeakDual ℝ Y) :=
  WeakDual.toStrongDual (𝕜 := ℝ) (E := Y) ⁻¹'
    ((K.strongDual : Set (StrongDual ℝ Y)) ∩ Metric.closedBall 0 1)

/-- Definitional unfolding of `VariationalAnalysis.strongDualUnit`. -/
theorem strongDualUnit_def (K : ProperCone ℝ Y) :
    strongDualUnit K = WeakDual.toStrongDual (𝕜 := ℝ) (E := Y) ⁻¹'
      ((K.strongDual : Set (StrongDual ℝ Y)) ∩ Metric.closedBall 0 1) := rfl

/-- Membership characterization for `VariationalAnalysis.strongDualUnit`. -/
theorem mem_strongDualUnit_iff {K : ProperCone ℝ Y} {s : WeakDual ℝ Y} :
    s ∈ strongDualUnit K ↔
      (∀ ⦃y : Y⦄, y ∈ K → 0 ≤ s y) ∧ ‖WeakDual.toStrongDual s‖ ≤ 1 := by
  simp [strongDualUnit, Metric.mem_closedBall, dist_zero_right, WeakDual.toStrongDual_apply]

/-- The zero functional always lies in `strongDualUnit K`. -/
theorem zero_mem_strongDualUnit (K : ProperCone ℝ Y) : (0 : WeakDual ℝ Y) ∈ strongDualUnit K :=
  mem_strongDualUnit_iff.2 ⟨fun _ _ ↦ le_rfl, by simp⟩

/-- `strongDualUnit K` is always nonempty. -/
theorem nonempty_strongDualUnit (K : ProperCone ℝ Y) : (strongDualUnit K).Nonempty :=
  ⟨0, zero_mem_strongDualUnit K⟩

/-- By the Banach–Alaoglu theorem, `strongDualUnit K` is weak-* compact in `WeakDual ℝ Y`. -/
theorem isCompact_strongDualUnit (K : ProperCone ℝ Y) : IsCompact (strongDualUnit K) := by
  have hK_closed : IsClosed (WeakDual.toStrongDual (𝕜 := ℝ) (E := Y) ⁻¹'
      (K.strongDual : Set (StrongDual ℝ Y))) := by
    have heq : WeakDual.toStrongDual (𝕜 := ℝ) (E := Y) ⁻¹'
        (K.strongDual : Set (StrongDual ℝ Y)) =
        ⋂ y : ↥(K : Set Y), {s : WeakDual ℝ Y | 0 ≤ s y.1} := by
      ext s; simp [WeakDual.toStrongDual_apply]
    rw [heq]
    exact isClosed_iInter fun y ↦ isClosed_Ici.preimage (WeakDual.eval_continuous y.1)
  have hsub : strongDualUnit K =
      (WeakDual.toStrongDual (𝕜 := ℝ) (E := Y) ⁻¹' Metric.closedBall 0 1) ∩
      (WeakDual.toStrongDual (𝕜 := ℝ) (E := Y) ⁻¹' (K.strongDual : Set (StrongDual ℝ Y))) := by
    ext s; simp [strongDualUnit, and_comm]
  rw [hsub]
  exact (WeakDual.isCompact_closedBall (𝕜 := ℝ) (E := Y) 0 1).inter_right hK_closed

end StrongDualUnit

/-- Cone-membership characterization via the weak-* compact dual slice `strongDualUnit K`:
`y ∈ -(K : Set Y)` if and only if `s y ≤ 0` for every `s ∈ strongDualUnit K`. -/
theorem mem_neg_cone_iff_forall_mem_strongDualUnit_nonpos
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {K : ProperCone ℝ Y} {y : Y} :
    y ∈ -(K : Set Y) ↔ ∀ s ∈ strongDualUnit K, s y ≤ 0 := by
  refine ⟨fun hy s hs ↦ ?_, fun hle ↦ ?_⟩
  · have hneg : -y ∈ K := Set.mem_neg.1 hy
    have h0 := (mem_strongDualUnit_iff.1 hs).1 hneg
    rw [map_neg] at h0
    linarith
  · rw [Set.mem_neg]
    by_contra hnot
    obtain ⟨f, hfK, hf_lt⟩ := K.hyperplane_separation_point hnot
    let M : ℝ := max ‖f‖ 1
    have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    let s : WeakDual ℝ Y := (M⁻¹) • StrongDual.toWeakDual f
    have hs_mem : s ∈ strongDualUnit K := by
      rw [mem_strongDualUnit_iff]
      refine ⟨fun k hk ↦ ?_, ?_⟩
      · change 0 ≤ M⁻¹ * f k
        exact mul_nonneg (inv_nonneg.2 hM_pos.le) (hfK k hk)
      · rw [map_smul, StrongDual.toStrongDual_toWeakDual, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.2 hM_pos.le), inv_mul_le_iff₀ hM_pos, mul_one]
        exact le_max_left ‖f‖ 1
    have hsy := hle s hs_mem
    have hf_pos : 0 < f y := by rw [map_neg] at hf_lt; linarith
    change M⁻¹ * f y ≤ 0 at hsy
    have : 0 < M⁻¹ * f y := mul_pos (inv_pos.2 hM_pos) hf_pos
    linarith

section KConvex

variable [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- A mapping `g : E → Y` is `K`-convex with respect to a proper cone `K : ProperCone ℝ Y` if
`g (θ • x + (1 - θ) • y) - θ • g x - (1 - θ) • g y ∈ -(K : Set Y)` for all `x, y ∈ E` and
`θ ∈ [0, 1]`. -/
def IsKConvex (K : ProperCone ℝ Y) (g : E → Y) : Prop :=
  ∀ ⦃x y : E⦄ ⦃θ : ℝ⦄, 0 ≤ θ → θ ≤ 1 →
    g (θ • x + (1 - θ) • y) - θ • g x - (1 - θ) • g y ∈ -(K : Set Y)

/-- Definitional unfolding of `VariationalAnalysis.IsKConvex`. -/
theorem isKConvex_def (K : ProperCone ℝ Y) (g : E → Y) :
    IsKConvex K g = ∀ ⦃x y : E⦄ ⦃θ : ℝ⦄, 0 ≤ θ → θ ≤ 1 →
      g (θ • x + (1 - θ) • y) - θ • g x - (1 - θ) • g y ∈ -(K : Set Y) := rfl

/-- Positive-cone difference form of `IsKConvex K g`:
`θ • g x + (1 - θ) • g y - g (θ • x + (1 - θ) • y) ∈ K`. -/
theorem isKConvex_iff {K : ProperCone ℝ Y} {g : E → Y} :
    IsKConvex K g ↔ ∀ ⦃x y : E⦄ ⦃θ : ℝ⦄, 0 ≤ θ → θ ≤ 1 →
      θ • g x + (1 - θ) • g y - g (θ • x + (1 - θ) • y) ∈ K := by
  refine forall₄_congr fun x y θ _ ↦ forall_congr' fun _ ↦ ?_
  rw [Set.mem_neg, show -(g (θ • x + (1 - θ) • y) - θ • g x - (1 - θ) • g y) =
    θ • g x + (1 - θ) • g y - g (θ • x + (1 - θ) • y) by abel]
  rfl

/-- Every `s ∈ strongDualUnit K` composes with a `K`-convex mapping `g` to a convex real-valued
function `y ↦ s (g y)`. -/
theorem convexOn_strongDualPairing_of_isKConvex {K : ProperCone ℝ Y} {g : E → Y}
    (hg : IsKConvex K g) {s : WeakDual ℝ Y} (hs : s ∈ strongDualUnit K) :
    ConvexOn ℝ Set.univ (fun y ↦ s (g y)) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have h1 : b = 1 - a := by linarith
  subst h1
  have hmem := (isKConvex_iff.1 hg) (x := x) (y := y) ha (by linarith)
  have h0 := (mem_strongDualUnit_iff.1 hs).1 hmem
  rw [map_sub, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at h0
  change 0 ≤ a * s (g x) + (1 - a) * s (g y) - s (g (a • x + (1 - a) • y)) at h0
  change s (g (a • x + (1 - a) • y)) ≤ a * s (g x) + (1 - a) * s (g y)
  linarith

/-- Uniform local Lipschitzness of `(s ∘ g)_{s ∈ strongDualUnit K}`: if `g : E → Y` is
`K`-convex and continuous at `x₀`, there exists a ball `Metric.ball x₀ δ` (`δ > 0`) and a
uniform constant `L ≥ 0` such that `|s (g y) - s (g z)| ≤ L * ‖y - z‖` for all
`s ∈ strongDualUnit K` and all `y, z ∈ Metric.ball x₀ δ`. -/
theorem exists_uniform_lipschitz_strongDualUnit_of_isKConvex {K : ProperCone ℝ Y} {g : E → Y}
    (hg : IsKConvex K g) {x₀ : E} (hg_cont : ContinuousAt g x₀) :
    ∃ δ > 0, ∃ L ≥ 0, ∀ s ∈ strongDualUnit K, ∀ y ∈ Metric.ball x₀ δ, ∀ z ∈ Metric.ball x₀ δ,
      |s (g y) - s (g z)| ≤ L * ‖y - z‖ := by
  obtain ⟨r, hr, hball⟩ := Metric.continuousAt_iff.1 hg_cont 1 zero_lt_one
  let δ : ℝ := r / 2
  have hδ : 0 < δ := half_pos hr
  refine ⟨δ, hδ, 2 / δ, by positivity, fun s hs y hy z hz ↦ ?_⟩
  have hbd : ∀ u ∈ Metric.ball x₀ r, |s (g u) - s (g x₀)| ≤ 1 := fun u hu ↦ by
    have hnorm := (mem_strongDualUnit_iff.1 hs).2
    have hgu : ‖g u - g x₀‖ < 1 := by simpa [dist_eq_norm] using hball hu
    calc |s (g u) - s (g x₀)| = |WeakDual.toStrongDual s (g u - g x₀)| := by
          rw [← map_sub]; rfl
      _ ≤ ‖WeakDual.toStrongDual s‖ * ‖g u - g x₀‖ :=
          (WeakDual.toStrongDual s).le_opNorm _
      _ ≤ 1 * 1 := mul_le_mul hnorm hgu.le (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hone : ∀ u ∈ Metric.ball x₀ δ, ∀ v ∈ Metric.ball x₀ δ,
      s (g u) - s (g v) ≤ (2 / δ) * ‖u - v‖ := fun u hu v hv ↦ by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    let m : ℝ := max ‖u - v‖ (ε * δ / 2)
    have hm_pos : 0 < m := lt_of_lt_of_le (by positivity) (le_max_right _ _)
    let w : E := u + (δ / m) • (u - v)
    have hw_ball : w ∈ Metric.ball x₀ r := by
      rw [Metric.mem_ball, dist_eq_norm] at hu ⊢
      rw [show w - x₀ = (u - x₀) + (δ / m) • (u - v) by dsimp [w]; abel]
      have h1 : ‖(δ / m) • (u - v)‖ ≤ δ := by
        rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_eq_mul_div,
          div_le_iff₀ hm_pos]
        exact mul_le_mul_of_nonneg_left (le_max_left _ _) hδ.le
      exact (norm_add_le _ _).trans_lt (by linarith [show r / 2 + δ = r by dsimp [δ]; ring])
    let θ : ℝ := δ / (m + δ)
    have hθ0 : 0 < θ := by positivity
    have hθ1 : θ < 1 := (div_lt_one (by positivity)).2 (by linarith)
    have hu_eq : u = θ • v + (1 - θ) • w := by
      have hsum_pos : 0 < m + δ := by positivity
      have hcoeff : (1 - θ) * (δ / m) = θ := by
        dsimp [θ]; field_simp [hm_pos.ne', hsum_pos.ne']; ring
      symm
      calc θ • v + (1 - θ) • w
          = θ • v + (1 - θ) • u + ((1 - θ) * (δ / m)) • (u - v) := by
              dsimp [w]; rw [smul_add, smul_smul]; abel
        _ = θ • v + (1 - θ) • u + θ • (u - v) := by rw [hcoeff]
        _ = u := by rw [smul_sub, sub_smul, one_smul]; abel
    have hconv := (convexOn_strongDualPairing_of_isKConvex hg hs).2
      (mem_univ v) (mem_univ w) hθ0.le (sub_nonneg.2 hθ1.le) (add_sub_cancel θ 1)
    rw [← hu_eq, smul_eq_mul, smul_eq_mul] at hconv
    have h1 : s (g w) - s (g v) ≤ 2 := by
      have hw0 := hbd w hw_ball
      have hv0 := hbd v (Metric.ball_subset_ball (by dsimp [δ]; linarith) hv)
      linarith [(abs_le.1 hw0).2, (abs_le.1 hv0).1]
    have hstep : s (g u) - s (g v) ≤ (1 - θ) * (s (g w) - s (g v)) := by
      calc s (g u) - s (g v)
          ≤ (θ * s (g v) + (1 - θ) * s (g w)) - s (g v) := sub_le_sub_right hconv _
        _ = (1 - θ) * (s (g w) - s (g v)) := by ring
    have hone_sub : 1 - θ = m / (m + δ) := by
      dsimp [θ]; field_simp [show m + δ ≠ 0 by positivity]; ring
    have hdiv_le : s (g u) - s (g v) ≤ (m / δ) * 2 := by
      rcases le_or_gt 0 (s (g w) - s (g v)) with hnn | hneg
      · calc s (g u) - s (g v) ≤ (1 - θ) * (s (g w) - s (g v)) := hstep
          _ ≤ (1 - θ) * 2 := mul_le_mul_of_nonneg_left h1 (sub_nonneg.2 hθ1.le)
          _ = (m / (m + δ)) * 2 := by rw [hone_sub]
          _ ≤ (m / δ) * 2 := by
              gcongr
              linarith [hm_pos]
      · have hneg1 : s (g u) - s (g v) ≤ 0 :=
          hstep.trans (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 hθ1.le) hneg.le)
        exact hneg1.trans (by positivity)
    have hm_le : (m / δ) * 2 ≤ (2 / δ) * ‖u - v‖ + ε := by
      rw [show (m / δ) * 2 = (2 / δ) * m by ring]
      dsimp [m]
      rcases le_total ‖u - v‖ (ε * δ / 2) with hle | hle
      · rw [max_eq_right hle, show (2 / δ) * (ε * δ / 2) = ε by field_simp [hδ.ne']]
        linarith [mul_nonneg (show 0 ≤ 2 / δ by positivity) (norm_nonneg (u - v))]
      · rw [max_eq_left hle]; linarith
    linarith
  exact abs_sub_le_iff.2 ⟨hone y hy z hz, norm_sub_rev y z ▸ hone z hz y hy⟩

end KConvex

end ConeLinearization

section KConvexNormed

variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- For a continuous `K`-convex map `g : E → Y` on a normed space `E`, the weak-* subdifferential
graph over `strongDualUnit K ×ˢ U` is closed in `(strongDualUnit K × U) × WeakDual ℝ E`,
so Clarke's compact-max subdifferential rule applies without separability or metrizability. -/
theorem isClosed_graph_clarkeSubdiff_strongDualUnit_of_isKConvex {K : ProperCone ℝ Y} {g : E → Y}
    (hg : IsKConvex K g) (hg_cont : Continuous g) (U : Set E) :
    IsClosed {q : (↥(strongDualUnit K) × ↥U) × WeakDual ℝ E |
      WeakDual.toStrongDual q.2 ∈ clarkeSubdiff (fun y ↦ q.1.1.1 (g y)) q.1.2.1} := by
  have heq : {q : (↥(strongDualUnit K) × ↥U) × WeakDual ℝ E |
      WeakDual.toStrongDual q.2 ∈ clarkeSubdiff (fun y ↦ q.1.1.1 (g y)) q.1.2.1} =
      ⋂ w : E, {q : (↥(strongDualUnit K) × ↥U) × WeakDual ℝ E |
        q.2 w ≤ q.1.1.1 (g (q.1.2.1 + w)) - q.1.1.1 (g q.1.2.1)} := by
    ext ⟨⟨⟨s, hs⟩, ⟨y, _⟩⟩, η⟩
    simp only [mem_iInter, mem_ofPred_eq]
    have hs_conv := convexOn_strongDualPairing_of_isKConvex hg hs
    have hs_cont : Continuous (fun z ↦ s (g z)) := s.continuous.comp hg_cont
    have heq_sub :=
      clarkeSubdiff_eq_subdifferential_of_convexOn hs_conv (hs_cont.continuousAt (x := y))
    rw [heq_sub, TauCeti.mem_subdifferential_coe_iff]
    refine ⟨fun h w ↦ ?_, fun h z ↦ ?_⟩
    · have hz := h (y + w)
      rw [evalPairing_apply, add_sub_cancel_left] at hz
      change s (g y) + WeakDual.toStrongDual η w ≤ s (g (y + w)) at hz
      rw [WeakDual.toStrongDual_apply] at hz
      linarith
    · have hw := h (z - y)
      rw [add_sub_cancel] at hw
      rw [evalPairing_apply]
      change s (g y) + WeakDual.toStrongDual η (z - y) ≤ s (g z)
      rw [WeakDual.toStrongDual_apply]
      linarith
  rw [heq]
  refine isClosed_iInter fun w ↦ isClosed_le ?_ ?_
  · exact (WeakDual.eval_continuous w).comp continuous_snd
  · have hpair_cont : ∀ (hshift : E → E), Continuous hshift →
        Continuous (fun q : (↥(strongDualUnit K) × ↥U) × WeakDual ℝ E ↦
          q.1.1.1 (g (hshift q.1.2.1))) := fun hshift hh_cont ↦ by
      rw [continuous_iff_continuousAt]
      rintro ⟨⟨⟨s₀, hs₀⟩, ⟨y₀, hy₀⟩⟩, η₀⟩
      rw [ContinuousAt, Metric.tendsto_nhds]
      intro ε hε
      let q₀ : (↥(strongDualUnit K) × ↥U) × WeakDual ℝ E := ((⟨s₀, hs₀⟩, ⟨y₀, hy₀⟩), η₀)
      have h_eval : ∀ᶠ q : (↥(strongDualUnit K) × ↥U) × WeakDual ℝ E in 𝓝 q₀,
          |q.1.1.1 (g (hshift y₀)) - s₀ (g (hshift y₀))| < ε / 2 := by
        have hc : Continuous (fun q : (↥(strongDualUnit K) × ↥U) × WeakDual ℝ E ↦
            q.1.1.1 (g (hshift y₀))) :=
          (WeakDual.eval_continuous (g (hshift y₀))).comp
            (continuous_subtype_val.comp (continuous_fst.comp continuous_fst))
        simpa [Real.dist_eq] using (hc.tendsto q₀).eventually
          (Metric.ball_mem_nhds (s₀ (g (hshift y₀))) (half_pos hε))
      have h_g : ∀ᶠ q : (↥(strongDualUnit K) × ↥U) × WeakDual ℝ E in 𝓝 q₀,
          ‖g (hshift q.1.2.1) - g (hshift y₀)‖ < ε / 2 := by
        have hc : Continuous (fun q : (↥(strongDualUnit K) × ↥U) × WeakDual ℝ E ↦
            g (hshift q.1.2.1)) :=
          hg_cont.comp (hh_cont.comp
            (continuous_subtype_val.comp (continuous_snd.comp continuous_fst)))
        simpa [dist_eq_norm] using (hc.tendsto q₀).eventually
          (Metric.ball_mem_nhds (g (hshift y₀)) (half_pos hε))
      filter_upwards [h_eval, h_g] with ⟨⟨⟨s, hs⟩, ⟨y, hy⟩⟩, η⟩ h1 h2
      rw [Real.dist_eq]
      have htri : |s (g (hshift y)) - s₀ (g (hshift y₀))| ≤
          |s (g (hshift y)) - s (g (hshift y₀))| + |s (g (hshift y₀)) - s₀ (g (hshift y₀))| :=
        abs_sub_le _ _ _
      have hnorm :
          |s (g (hshift y)) - s (g (hshift y₀))| ≤ ‖g (hshift y) - g (hshift y₀)‖ := by
        rw [← map_sub]
        have hbd := (WeakDual.toStrongDual s).le_opNorm (g (hshift y) - g (hshift y₀))
        have hs_le := (mem_strongDualUnit_iff.1 hs).2
        calc |s (g (hshift y) - g (hshift y₀))|
            = ‖WeakDual.toStrongDual s (g (hshift y) - g (hshift y₀))‖ := rfl
          _ ≤ ‖WeakDual.toStrongDual s‖ * ‖g (hshift y) - g (hshift y₀)‖ := hbd
          _ ≤ 1 * ‖g (hshift y) - g (hshift y₀)‖ :=
              mul_le_mul_of_nonneg_right hs_le (norm_nonneg _)
          _ = ‖g (hshift y) - g (hshift y₀)‖ := one_mul _
      linarith
    exact (hpair_cont (fun y ↦ y + w) (continuous_id.add continuous_const)).sub
      (hpair_cont id continuous_id)

end KConvexNormed

/-! ### Section 5: Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Concrete compact-max witness on `ℝ` (`T₀ = [1, 2]`, `g t x = t * x`): at `x = 0`,
`compactMaxActiveSet g T₀ 0 = [1, 2]`, `clarkeSubdiff (compactMaxFun g T₀) 0` contains
`t • ContinuousLinearMap.id ℝ ℝ` for every `t ∈ [1, 2]`, and the active convex hull is compact. -/
theorem exists_compactMax_witness :
    let T₀ : Set ℝ := Set.Icc 1 2
    let g : ℝ → ℝ → ℝ := fun t x ↦ t * x
    compactMaxFun g T₀ 0 = 0 ∧
      compactMaxActiveSet g T₀ 0 = T₀ ∧
      IsCompact (convexHull ℝ (⋃ t ∈ compactMaxActiveSet g T₀ 0, clarkeSubdiff (g t) 0)) ∧
      (∀ t ∈ T₀, (t • ContinuousLinearMap.id ℝ ℝ) ∈
        clarkeSubdiff (compactMaxFun g T₀) 0) := by
  dsimp only
  let T₀ : Set ℝ := Set.Icc 1 2
  let g : ℝ → ℝ → ℝ := fun t x ↦ t * x
  have hT_ne : T₀.Nonempty := ⟨1, by norm_num, by norm_num⟩
  have hT : IsCompact T₀ := isCompact_Icc
  have hG0 : compactMaxFun g T₀ 0 = 0 := by
    have himg : (fun t ↦ g t 0) '' T₀ = {0} := by
      ext y
      simp only [mem_image, g, mul_zero, mem_singleton_iff]
      exact ⟨fun ⟨_, _, h⟩ ↦ h.symm, fun h ↦ ⟨1, ⟨by norm_num, by norm_num⟩, h.symm⟩⟩
    rw [compactMaxFun_def, himg, csSup_singleton]
  have hact0 : compactMaxActiveSet g T₀ 0 = T₀ := by
    ext t; simp [compactMaxActiveSet, g, hG0]
  have hG_lip : IsLocallyLipschitzWithAt 2 (compactMaxFun g T₀) 0 :=
    isLocallyLipschitzWithAt_compactMaxFun hT_ne hT (by norm_num) univ_mem
      (fun y _ ↦ (continuous_id.mul continuous_const).continuousOn)
      fun t ht y _ z _ ↦ by
        change |t * y - t * z| ≤ 2 * ‖y - z‖
        rw [← mul_sub, abs_mul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (abs_le.2 ⟨by linarith [ht.1], ht.2⟩) (abs_nonneg _)
  have hsub_comp : IsCompact (⋃ t ∈ T₀, clarkeSubdiff (g t) 0) := by
    refine isCompact_biUnion_clarkeSubdiff_of_finiteDimensional hT (K := 2) (by norm_num) univ_mem
      (fun t ht y _ z _ ↦ ?_) (fun v ↦ ?_)
    · change |t * y - t * z| ≤ 2 * ‖y - z‖
      rw [← mul_sub, abs_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (abs_le.2 ⟨by linarith [ht.1], ht.2⟩) (abs_nonneg _)
    · have hdir : ∀ t : ℝ, (clarkeDirDeriv (g t) 0 v).toReal = t * v := fun t ↦ by
        have hfun : g t = ⇑(t • ContinuousLinearMap.id ℝ ℝ) := by
          ext y; simp [g, smul_eq_mul]
        have hderiv : HasStrictFDerivAt (g t) (t • ContinuousLinearMap.id ℝ ℝ) 0 := by
          rw [hfun]
          exact (t • ContinuousLinearMap.id ℝ ℝ).hasStrictFDerivAt
        rw [hderiv.clarkeDirDeriv_eq v, EReal.toReal_coe]
        simp [smul_eq_mul]
      simp_rw [hdir]
      exact (continuous_id.mul continuous_const).continuousOn.upperSemicontinuousOn
  refine ⟨hG0, hact0, hact0 ▸ hsub_comp.convexHull, fun t ht v ↦ ?_⟩
  rw [← hG_lip.coe_toReal_clarkeDirDeriv v, EReal.coe_le_coe_iff]
  have hle_slice : ((t * v : ℝ) : EReal) ≤ clarkeDirDeriv (compactMaxFun g T₀) 0 v := by
    have h1 : ((t * v : ℝ) : EReal) ≤ Filter.limsup (fun τ : ℝ ↦
        (((compactMaxFun g T₀ (0 + τ • v) - compactMaxFun g T₀ 0) / τ : ℝ) : EReal))
          (𝓝[>] (0 : ℝ)) := by
      refine le_of_eq_of_le (Filter.limsup_const (f := 𝓝[>] (0 : ℝ)) ((t * v : ℝ) : EReal)).symm
        ?_
      rw [Filter.limsup_eq, Filter.limsup_eq]
      refine sInf_le_sInf fun a ha ↦ ?_
      filter_upwards [ha, self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with τ hτa (hτ0 : 0 < τ)
      refine le_trans ?_ hτa
      rw [EReal.coe_le_coe_iff, zero_add, hG0, sub_zero, le_div_iff₀ hτ0]
      have hgt := le_compactMaxFun hT (x := τ • v)
        (continuous_id.mul continuous_const).continuousOn ht
      change t * (τ • v) ≤ compactMaxFun g T₀ (τ • v) at hgt
      rw [smul_eq_mul] at hgt ⊢
      linarith [show t * (τ * v) = t * v * τ by ring]
    refine h1.trans ?_
    rw [clarkeDirDeriv_def, Filter.limsup_eq, Filter.limsup_eq]
    exact sInf_le_sInf fun _ ha ↦ (tendsto_const_nhds.prodMk tendsto_id).eventually ha
  rw [← hG_lip.coe_toReal_clarkeDirDeriv v, EReal.coe_le_coe_iff] at hle_slice
  simpa [smul_eq_mul] using hle_slice

/-- Sharpness witness showing compactness of `T₀` is essential: on `T₀ = Set.Ioi 0`,
`g t x = min 1 (|x| / t)` has each `g t` globally `(1 / t)`-Lipschitz and
`compactMaxFun g T₀ 0 = 0`, yet `compactMaxFun g T₀ x = 1` for every `x ≠ 0`, so
`compactMaxFun g T₀` fails continuity at `0`. -/
theorem not_compactMaxFun_continuous_of_noncompact :
    let T₀ : Set ℝ := Set.Ioi 0
    let g : ℝ → ℝ → ℝ := fun t x ↦ min 1 (|x| / t)
    (∀ t ∈ T₀, IsLocallyLipschitzAt (g t) 0) ∧
      compactMaxFun g T₀ 0 = 0 ∧
      (∀ x : ℝ, x ≠ 0 → compactMaxFun g T₀ x = 1) ∧
      ¬ ContinuousAt (compactMaxFun g T₀) 0 := by
  dsimp only
  let T₀ : Set ℝ := Set.Ioi 0
  let g : ℝ → ℝ → ℝ := fun t x ↦ min 1 (|x| / t)
  have hloc : ∀ t ∈ T₀, IsLocallyLipschitzAt (g t) 0 := fun t (ht : 0 < t) ↦ by
    refine ⟨t⁻¹,
      (isLocallyLipschitzWithAt_iff).2 ⟨by positivity, Set.univ, univ_mem, fun y _ z _ ↦ ?_⟩⟩
    have hbound : ∀ a b : ℝ, min 1 (|a| / t) - min 1 (|b| / t) ≤ t⁻¹ * |a - b| := fun a b ↦ by
      have hdiv : |a| / t - |b| / t ≤ t⁻¹ * |a - b| := by
        rw [← sub_div, div_eq_inv_mul]
        exact mul_le_mul_of_nonneg_left (abs_sub_abs_le_abs_sub a b) (inv_nonneg.2 ht.le)
      rcases min_cases 1 (|a| / t) with ⟨hma, _⟩ | ⟨hma, _⟩ <;>
        rcases min_cases 1 (|b| / t) with ⟨hmb, _⟩ | ⟨hmb, _⟩ <;>
        linarith [mul_nonneg (inv_nonneg.2 ht.le) (abs_nonneg (a - b))]
    rw [Real.norm_eq_abs]
    exact abs_sub_le_iff.2 ⟨hbound y z, abs_sub_comm y z ▸ hbound z y⟩
  have hG0 : compactMaxFun g T₀ 0 = 0 := by
    have himg : (fun t ↦ g t 0) '' T₀ = {0} := by
      ext y
      simp only [mem_image, g, abs_zero, zero_div, min_eq_right zero_le_one, mem_singleton_iff]
      exact ⟨fun ⟨_, _, h⟩ ↦ h.symm, fun h ↦ ⟨1, zero_lt_one, h.symm⟩⟩
    rw [compactMaxFun_def, himg, csSup_singleton]
  have hGx : ∀ x : ℝ, x ≠ 0 → compactMaxFun g T₀ x = 1 := fun x hx ↦ by
    refine le_antisymm (csSup_le ⟨g 1 x, ⟨1, zero_lt_one, rfl⟩⟩ ?_) ?_
    · rintro _ ⟨t, _, rfl⟩; exact min_le_left _ _
    · have hmem : 1 ∈ (fun t ↦ g t x) '' T₀ := by
        refine ⟨|x|, abs_pos.2 hx, ?_⟩
        simp [g, div_self (abs_pos.2 hx).ne']
      exact le_csSup ⟨1, by rintro _ ⟨t, _, rfl⟩; exact min_le_left _ _⟩ hmem
  refine ⟨hloc, hG0, hGx, fun hcont ↦ ?_⟩
  have hball := Metric.continuousAt_iff.1 hcont (1 / 2) (by norm_num)
  obtain ⟨δ, hδ, hlt⟩ := hball
  have hne : δ / 2 ≠ 0 := by linarith
  have hdist : dist (δ / 2) 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ)]
    exact half_lt_self hδ
  have h1 := hlt hdist
  rw [hGx (δ / 2) hne, hG0, Real.dist_eq] at h1
  norm_num at h1

end Witnesses

end VariationalAnalysis
