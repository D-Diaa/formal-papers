/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Order.Interval.Basic
public import Mathlib.Topology.Instances.ENNReal.Lemmas
public import Mathlib.Topology.Instances.Real.Lemmas

import Mathlib.Topology.Order.MonotoneContinuity

/-!
# Unimodal Functions on Subsets and Intervals of Preorders

This module defines `PaperLib.Order.IsUnimodalOn`, the property that a function `a : E → α`
between preorders is monotone nondecreasing on `J ∩ Set.Iic x₀` and antitone nonincreasing on
`J ∩ Set.Ici x₀` for some mode `x₀ ∈ J`. It develops the structural API for unimodal functions,
order-connectedness (`Set.OrdConnected`) of closed and strict superlevel sets on order-connected
subsets, existence of one-sided limits on real intervals and densely ordered intervals, and the
characterization of unimodality for concave functions attaining a maximum. All results are proved
unconditionally under standard Lean axioms.

## Main definitions

* `PaperLib.Order.IsUnimodalOn`: unimodality of `a : E → α` on a subset `J : Set E` with a mode
  `x₀ ∈ J`.
* `PaperLib.Order.IsUnimodalOn.mode`: a chosen mode `x₀ ∈ J` witnessing `IsUnimodalOn a J`.

## Main results

* `PaperLib.Order.IsUnimodalOn.le_mode`: every value on `J` is bounded above by `a ha.mode` when
  `E` is linearly ordered.
* `PaperLib.Order.IsUnimodalOn.of_monotoneOn`, `PaperLib.Order.IsUnimodalOn.of_antitoneOn`,
  `PaperLib.Order.IsUnimodalOn.const`: unimodality from monotonicity, antitonicity, or constancy.
* `PaperLib.Order.isUnimodalOn_comp_orderIso_iff`,
  `PaperLib.Order.isUnimodalOn_comp_orderIso_dom_iff`: invariance under codomain and domain order
  isomorphisms.
* `PaperLib.Order.IsUnimodalOn.ordConnected_preimage_Ici`,
  `PaperLib.Order.IsUnimodalOn.ordConnected_preimage_Ioi`: order-connectedness of closed and strict
  superlevel sets on order-connected subsets.
* `PaperLib.Order.IsUnimodalOn.exists_tendsto_nhdsGT`,
  `PaperLib.Order.IsUnimodalOn.exists_tendsto_nhdsLT`,
  `PaperLib.Order.IsUnimodalOn.exists_tendsto_nhdsGT_ennreal`,
  `PaperLib.Order.IsUnimodalOn.exists_tendsto_nhdsGT_real`: existence of one-sided limits for
  unimodal functions on intervals.
* `PaperLib.Order.concaveOn_ordConnected_preimage_Ici`,
  `PaperLib.Order.concaveOn_ordConnected_preimage_Ioi`,
  `PaperLib.Order.isUnimodalOn_of_concaveOn_of_exists_max`: order-connectedness of superlevel sets
  and unimodality of concave functions attaining a maximum.

## References

* S. P. Boyd and L. Vandenberghe, *Convex Optimization*, Cambridge University Press, 2004, §3.4,
  ISBN 978-0-521-83378-3.
* R. T. Rockafellar, *Convex Analysis*, Princeton University Press, 1970, §4,
  doi:10.1515/9781400873173.
* B. A. Davey and H. A. Priestley, *Introduction to Lattices and Order*, 2nd ed., Cambridge
  University Press, 2002, doi:10.1017/cbo9780511809088, ISBN 0-521-78451-4.

## Tags

unimodal, quasiconcave, monotone, order-connected, concave
-/

public section

namespace PaperLib.Order

open Filter Set Topology
open scoped ENNReal

section PreorderAPI

variable {E α : Type*} [Preorder E] [Preorder α]

/-- A function `a : E → α` between preorders is **unimodal** on `J : Set E` if there exists a
mode `x₀ ∈ J` such that `a` is nondecreasing on `J ∩ Set.Iic x₀` and nonincreasing on
`J ∩ Set.Ici x₀`. -/
def IsUnimodalOn (a : E → α) (J : Set E) : Prop :=
  ∃ x₀ ∈ J, MonotoneOn a (J ∩ Set.Iic x₀) ∧ AntitoneOn a (J ∩ Set.Ici x₀)

/-- Characterization of `IsUnimodalOn a J`. -/
theorem isUnimodalOn_iff {a : E → α} {J : Set E} :
    IsUnimodalOn a J ↔
      ∃ x₀ ∈ J, MonotoneOn a (J ∩ Set.Iic x₀) ∧ AntitoneOn a (J ∩ Set.Ici x₀) :=
  Iff.rfl

/-- An arbitrary mode of a unimodal function `a` on `J`. -/
noncomputable def IsUnimodalOn.mode {a : E → α} {J : Set E} (ha : IsUnimodalOn a J) : E :=
  ha.choose

/-- The chosen mode `ha.mode` belongs to `J`. -/
theorem IsUnimodalOn.mode_mem {a : E → α} {J : Set E} (ha : IsUnimodalOn a J) :
    ha.mode ∈ J :=
  ha.choose_spec.1

/-- The domain `J` of a unimodal function is nonempty. -/
theorem IsUnimodalOn.nonempty {a : E → α} {J : Set E} (ha : IsUnimodalOn a J) :
    J.Nonempty :=
  ⟨ha.mode, ha.mode_mem⟩

/-- `a` is nondecreasing on `J ∩ Set.Iic ha.mode`. -/
theorem IsUnimodalOn.monotoneOn_left {a : E → α} {J : Set E} (ha : IsUnimodalOn a J) :
    MonotoneOn a (J ∩ Set.Iic ha.mode) :=
  ha.choose_spec.2.1

/-- `a` is nonincreasing on `J ∩ Set.Ici ha.mode`. -/
theorem IsUnimodalOn.antitoneOn_right {a : E → α} {J : Set E} (ha : IsUnimodalOn a J) :
    AntitoneOn a (J ∩ Set.Ici ha.mode) :=
  ha.choose_spec.2.2

/-- No function is unimodal on the empty set, since unimodality requires a mode in the set. -/
@[simp]
theorem not_isUnimodalOn_empty (a : E → α) : ¬ IsUnimodalOn a ∅ :=
  fun ha ↦ Set.notMem_empty _ ha.mode_mem

/-- Every function is unimodal on a singleton set `{x}`. -/
@[simp]
theorem isUnimodalOn_singleton (a : E → α) (x : E) : IsUnimodalOn a {x} :=
  ⟨x, rfl, fun _ hx _ hy _ ↦ hx.1 ▸ hy.1 ▸ le_rfl, fun _ hx _ hy _ ↦ hx.1 ▸ hy.1 ▸ le_rfl⟩

/-- A function monotone nondecreasing on `J` is unimodal on `J` whenever `J` has a greatest
element `x₁ ∈ J`. -/
theorem IsUnimodalOn.of_monotoneOn {a : E → α} {J : Set E}
    (hmono : MonotoneOn a J) {x₁ : E} (hx₁ : x₁ ∈ J) (htop : ∀ x ∈ J, x ≤ x₁) :
    IsUnimodalOn a J := by
  refine ⟨x₁, hx₁, hmono.mono inter_subset_left, ?_⟩
  intro x hx y hy _hxy
  exact hmono hy.1 hx.1 ((htop y hy.1).trans hx.2)

/-- A function antitone nonincreasing on `J` is unimodal on `J` whenever `J` has a least
element `x₀ ∈ J`. -/
theorem IsUnimodalOn.of_antitoneOn {a : E → α} {J : Set E}
    (hanti : AntitoneOn a J) {x₀ : E} (hx₀ : x₀ ∈ J) (hbot : ∀ x ∈ J, x₀ ≤ x) :
    IsUnimodalOn a J := by
  refine ⟨x₀, hx₀, ?_, hanti.mono inter_subset_left⟩
  intro x hx y hy _hxy
  exact hanti hy.1 hx.1 (hy.2.trans (hbot x hx.1))

/-- Any constant function is unimodal on every nonempty subset `J`. -/
theorem IsUnimodalOn.const (c : α) {J : Set E} (hJ : J.Nonempty) :
    IsUnimodalOn (fun _ : E ↦ c) J := by
  obtain ⟨x₀, hx₀⟩ := hJ
  exact ⟨x₀, hx₀, fun _ _ _ _ _ ↦ le_rfl, fun _ _ _ _ _ ↦ le_rfl⟩

/-- Post-composition with an order isomorphism preserves `IsUnimodalOn`. -/
theorem isUnimodalOn_comp_orderIso_iff {β : Type*} [Preorder β] (e : α ≃o β)
    {a : E → α} {J : Set E} :
    IsUnimodalOn (e ∘ a) J ↔ IsUnimodalOn a J := by
  refine ⟨?_, ?_⟩ <;> rintro ⟨x₀, hx₀, hm, ha⟩ <;> refine ⟨x₀, hx₀, ?_, ?_⟩
  · exact fun x hx y hy hxy ↦ e.le_iff_le.mp (hm hx hy hxy)
  · exact fun x hx y hy hxy ↦ e.le_iff_le.mp (ha hx hy hxy)
  · exact fun x hx y hy hxy ↦ e.le_iff_le.mpr (hm hx hy hxy)
  · exact fun x hx y hy hxy ↦ e.le_iff_le.mpr (ha hx hy hxy)

/-- Pre-composition with an order isomorphism on the domain preserves `IsUnimodalOn`. -/
theorem isUnimodalOn_comp_orderIso_dom_iff {E' : Type*} [Preorder E'] (e : E' ≃o E)
    {a : E → α} {J : Set E'} :
    IsUnimodalOn (a ∘ e) J ↔ IsUnimodalOn a (e '' J) := by
  constructor
  · rintro ⟨x₀, hx₀, hm, ha⟩
    refine ⟨e x₀, ⟨x₀, hx₀, rfl⟩, ?_, ?_⟩
    · rintro _ ⟨⟨x, hxJ, rfl⟩, hxle⟩ _ ⟨⟨y, hyJ, rfl⟩, hyle⟩ hxy
      exact hm ⟨hxJ, e.le_iff_le.mp hxle⟩ ⟨hyJ, e.le_iff_le.mp hyle⟩ (e.le_iff_le.mp hxy)
    · rintro _ ⟨⟨x, hxJ, rfl⟩, hxge⟩ _ ⟨⟨y, hyJ, rfl⟩, hyge⟩ hxy
      exact ha ⟨hxJ, e.le_iff_le.mp hxge⟩ ⟨hyJ, e.le_iff_le.mp hyge⟩ (e.le_iff_le.mp hxy)
  · rintro ⟨y₀, ⟨x₀, hx₀, rfl⟩, hm, ha⟩
    refine ⟨x₀, hx₀, ?_, ?_⟩
    · intro x hx y hy hxy
      exact hm ⟨⟨x, hx.1, rfl⟩, e.le_iff_le.mpr hx.2⟩
        ⟨⟨y, hy.1, rfl⟩, e.le_iff_le.mpr hy.2⟩ (e.le_iff_le.mpr hxy)
    · intro x hx y hy hxy
      exact ha ⟨⟨x, hx.1, rfl⟩, e.le_iff_le.mpr hx.2⟩
        ⟨⟨y, hy.1, rfl⟩, e.le_iff_le.mpr hy.2⟩ (e.le_iff_le.mpr hxy)

/-- Reversing the order on the domain swaps left monotonicity and right antitonicity, preserving
unimodality. -/
theorem isUnimodalOn_comp_ofDual_iff {a : E → α} {J : Set E} :
    IsUnimodalOn (a ∘ OrderDual.ofDual) (OrderDual.ofDual ⁻¹' J) ↔ IsUnimodalOn a J := by
  constructor
  · rintro ⟨x₀, hx₀, hm, ha⟩
    refine ⟨OrderDual.ofDual x₀, hx₀, ?_, ?_⟩
    · intro x hx y hy hxy
      exact ha ⟨hy.1, OrderDual.toDual_le_toDual.mpr hy.2⟩
        ⟨hx.1, OrderDual.toDual_le_toDual.mpr hx.2⟩ (OrderDual.toDual_le_toDual.mpr hxy)
    · intro x hx y hy hxy
      exact hm ⟨hy.1, OrderDual.toDual_le_toDual.mpr hy.2⟩
        ⟨hx.1, OrderDual.toDual_le_toDual.mpr hx.2⟩ (OrderDual.toDual_le_toDual.mpr hxy)
  · rintro ⟨x₀, hx₀, hm, ha⟩
    refine ⟨OrderDual.toDual x₀, hx₀, ?_, ?_⟩
    · intro x hx y hy hxy
      exact ha ⟨hy.1, OrderDual.ofDual_le_ofDual.mpr hy.2⟩
        ⟨hx.1, OrderDual.ofDual_le_ofDual.mpr hx.2⟩ (OrderDual.ofDual_le_ofDual.mpr hxy)
    · intro x hx y hy hxy
      exact hm ⟨hy.1, OrderDual.ofDual_le_ofDual.mpr hy.2⟩
        ⟨hx.1, OrderDual.ofDual_le_ofDual.mpr hx.2⟩ (OrderDual.ofDual_le_ofDual.mpr hxy)

end PreorderAPI

section SuperlevelSets

variable {E α : Type*} [LinearOrder E] [Preorder α]

/-- Every value `a x` for `x ∈ J` is bounded above by the mode value `a ha.mode`. -/
theorem IsUnimodalOn.le_mode {a : E → α} {J : Set E} (ha : IsUnimodalOn a J) {x : E} (hx : x ∈ J) :
    a x ≤ a ha.mode := by
  rcases le_total x ha.mode with hle | hge
  · exact ha.monotoneOn_left ⟨hx, hle⟩ ⟨ha.mode_mem, le_rfl⟩ hle
  · exact ha.antitoneOn_right ⟨ha.mode_mem, le_rfl⟩ ⟨hx, hge⟩ hge

/-- If `x₀ ∈ J` satisfies `c ≤ a x₀` and `x₁ ∈ J` satisfies `c ≤ a x₁`, then `c ≤ a x` holds on
every `x ∈ J` with `x₀ ≤ x ≤ x₁`. -/
theorem IsUnimodalOn.mem_preimage_Ici_of_le {a : E → α} {J : Set E}
    (ha : IsUnimodalOn a J) {c : α} {x₀ x₁ x : E}
    (hx₀ : x₀ ∈ J) (hc₀ : c ≤ a x₀) (hx₁ : x₁ ∈ J) (hc₁ : c ≤ a x₁)
    (hx : x ∈ J) (hx₀x : x₀ ≤ x) (hxx₁ : x ≤ x₁) :
    c ≤ a x := by
  rcases le_total x ha.mode with hxm | hmx
  · exact hc₀.trans (ha.monotoneOn_left ⟨hx₀, hx₀x.trans hxm⟩ ⟨hx, hxm⟩ hx₀x)
  · exact hc₁.trans (ha.antitoneOn_right ⟨hx, hmx⟩ ⟨hx₁, hmx.trans hxx₁⟩ hxx₁)

/-- If `x₀ ∈ J` satisfies `c < a x₀` and `x₁ ∈ J` satisfies `c < a x₁`, then `c < a x` holds on
every `x ∈ J` with `x₀ ≤ x ≤ x₁`. -/
theorem IsUnimodalOn.mem_preimage_Ioi_of_le {a : E → α} {J : Set E}
    (ha : IsUnimodalOn a J) {c : α} {x₀ x₁ x : E}
    (hx₀ : x₀ ∈ J) (hc₀ : c < a x₀) (hx₁ : x₁ ∈ J) (hc₁ : c < a x₁)
    (hx : x ∈ J) (hx₀x : x₀ ≤ x) (hxx₁ : x ≤ x₁) :
    c < a x := by
  rcases le_total x ha.mode with hxm | hmx
  · exact hc₀.trans_le (ha.monotoneOn_left ⟨hx₀, hx₀x.trans hxm⟩ ⟨hx, hxm⟩ hx₀x)
  · exact hc₁.trans_le (ha.antitoneOn_right ⟨hx, hmx⟩ ⟨hx₁, hmx.trans hxx₁⟩ hxx₁)

/-- Every closed superlevel set `{x ∈ J | c ≤ a x}` of a unimodal function on an order-connected
set `J` is order-connected (`Set.OrdConnected`). -/
theorem IsUnimodalOn.ordConnected_preimage_Ici {a : E → α} {J : Set E} [J.OrdConnected]
    (ha : IsUnimodalOn a J) (c : α) :
    ({x ∈ J | c ≤ a x}).OrdConnected := by
  refine ⟨fun x hx y hy z hz ↦ ?_⟩
  have hzJ : z ∈ J := ‹J.OrdConnected›.out hx.1 hy.1 hz
  exact ⟨hzJ, ha.mem_preimage_Ici_of_le hx.1 hx.2 hy.1 hy.2 hzJ hz.1 hz.2⟩

/-- Every strict superlevel set `{x ∈ J | c < a x}` of a unimodal function on an order-connected
set `J` is order-connected (`Set.OrdConnected`). -/
theorem IsUnimodalOn.ordConnected_preimage_Ioi {a : E → α} {J : Set E} [J.OrdConnected]
    (ha : IsUnimodalOn a J) (c : α) :
    ({x ∈ J | c < a x}).OrdConnected := by
  refine ⟨fun x hx y hy z hz ↦ ?_⟩
  have hzJ : z ∈ J := ‹J.OrdConnected›.out hx.1 hy.1 hz
  exact ⟨hzJ, ha.mem_preimage_Ioi_of_le hx.1 hx.2 hy.1 hy.2 hzJ hz.1 hz.2⟩

end SuperlevelSets

section OneSidedLimits

private lemma monotoneOn_Ioo_right_of_lt_mode {E α : Type*} [LinearOrder E] [Preorder α]
    {a : E → α} {J : Set E} (ha : IsUnimodalOn a J) {x₀ y : E}
    (hIoo : Set.Ioo x₀ y ⊆ J) :
    MonotoneOn a (Set.Ioo x₀ (min y ha.mode)) := by
  intro x hx y' hy' hxy'
  have hxJ : x ∈ J := hIoo (Set.Ioo_subset_Ioo_right (min_le_left _ _) hx)
  have hyJ : y' ∈ J := hIoo (Set.Ioo_subset_Ioo_right (min_le_left _ _) hy')
  have hym : y' ≤ ha.mode := hy'.2.le.trans (min_le_right _ _)
  exact ha.monotoneOn_left ⟨hxJ, hxy'.trans hym⟩ ⟨hyJ, hym⟩ hxy'

private lemma antitoneOn_Ioo_right_of_mode_le {E α : Type*} [LinearOrder E] [Preorder α]
    {a : E → α} {J : Set E} (ha : IsUnimodalOn a J) {x₀ y : E}
    (hIoo : Set.Ioo x₀ y ⊆ J) (hge : ha.mode ≤ x₀) :
    AntitoneOn a (Set.Ioo x₀ y) := by
  intro x hx y' hy' hxy'
  have hmx : ha.mode ≤ x := hge.trans hx.1.le
  exact ha.antitoneOn_right ⟨hIoo hx, hmx⟩ ⟨hIoo hy', hmx.trans hxy'⟩ hxy'

/-- A bounded unimodal function on an open right neighborhood `Set.Ioo x₀ y ⊆ J` in a densely
ordered space admits a right limit in any conditionally complete linear order with the order
topology. -/
theorem IsUnimodalOn.exists_tendsto_nhdsGT {E α : Type*} [LinearOrder E] [TopologicalSpace E]
    [OrderTopology E] [DenselyOrdered E] [ConditionallyCompleteLinearOrder α] [TopologicalSpace α]
    [OrderTopology α] {a : E → α} {J : Set E} (ha : IsUnimodalOn a J) {x₀ y : E}
    (hxy : x₀ < y) (hIoo : Set.Ioo x₀ y ⊆ J) (hbdd : BddBelow (a '' Set.Ioo x₀ y))
    (hbda : BddAbove (a '' Set.Ioo x₀ y)) :
    ∃ l : α, Tendsto a (𝓝[>] x₀) (𝓝 l) := by
  rcases lt_or_ge x₀ ha.mode with hlt | hge
  · have hsub : Set.Ioo x₀ (min y ha.mode) ⊆ Set.Ioo x₀ y :=
      Set.Ioo_subset_Ioo_right (min_le_left _ _)
    exact ⟨_, MonotoneOn.tendsto_nhdsWithin_Ioo_right (nonempty_Ioo.mpr (lt_min hxy hlt))
      (monotoneOn_Ioo_right_of_lt_mode ha hIoo) (hbdd.mono (Set.image_mono hsub))⟩
  · exact ⟨_, AntitoneOn.tendsto_nhdsWithin_Ioo_right (nonempty_Ioo.mpr hxy)
      (antitoneOn_Ioo_right_of_mode_le ha hIoo hge) hbda⟩

/-- A bounded unimodal function on an open left neighborhood `Set.Ioo y x₀ ⊆ J` in a densely
ordered space admits a left limit in any conditionally complete linear order with the order
topology. -/
theorem IsUnimodalOn.exists_tendsto_nhdsLT {E α : Type*} [LinearOrder E] [TopologicalSpace E]
    [OrderTopology E] [DenselyOrdered E] [ConditionallyCompleteLinearOrder α] [TopologicalSpace α]
    [OrderTopology α] {a : E → α} {J : Set E} (ha : IsUnimodalOn a J) {y x₀ : E}
    (hyx : y < x₀) (hIoo : Set.Ioo y x₀ ⊆ J) (hbdd : BddBelow (a '' Set.Ioo y x₀))
    (hbda : BddAbove (a '' Set.Ioo y x₀)) :
    ∃ l : α, Tendsto a (𝓝[<] x₀) (𝓝 l) := by
  rcases le_or_gt x₀ ha.mode with hle | hgt
  · have hmono : MonotoneOn a (Set.Ioo y x₀) := by
      intro x hx y' hy' hxy'
      have hym : y' ≤ ha.mode := hy'.2.le.trans hle
      exact ha.monotoneOn_left ⟨hIoo hx, hxy'.trans hym⟩ ⟨hIoo hy', hym⟩ hxy'
    exact ⟨_, MonotoneOn.tendsto_nhdsWithin_Ioo_left (nonempty_Ioo.mpr hyx) hmono hbda⟩
  · have hsub : Set.Ioo (max y ha.mode) x₀ ⊆ Set.Ioo y x₀ :=
      Set.Ioo_subset_Ioo_left (le_max_left _ _)
    have hanti : AntitoneOn a (Set.Ioo (max y ha.mode) x₀) := by
      intro x hx y' hy' hxy'
      have hmx : ha.mode ≤ x := (le_max_right _ _).trans hx.1.le
      exact ha.antitoneOn_right ⟨hIoo (hsub hx), hmx⟩ ⟨hIoo (hsub hy'), hmx.trans hxy'⟩ hxy'
    exact ⟨_, AntitoneOn.tendsto_nhdsWithin_Ioo_left (nonempty_Ioo.mpr (max_lt hyx hgt))
      hanti (hbdd.mono (Set.image_mono hsub))⟩

/-- A unimodal `ℝ≥0∞`-valued function on a real interval `J` containing `(x₀, x₀ + δ)` admits a
right limit in `ℝ≥0∞` as `x → x₀` with `x > x₀`. -/
theorem IsUnimodalOn.exists_tendsto_nhdsGT_ennreal {a : ℝ → ℝ≥0∞} {J : Set ℝ}
    (ha : IsUnimodalOn a J) {x₀ : ℝ} (hsub : ∃ δ > 0, Set.Ioo x₀ (x₀ + δ) ⊆ J) :
    ∃ l : ℝ≥0∞, Tendsto a (𝓝[>] x₀) (𝓝 l) := by
  obtain ⟨δ, hδ, hIoo⟩ := hsub
  exact ha.exists_tendsto_nhdsGT (lt_add_of_pos_right x₀ hδ) hIoo
    (OrderBot.bddBelow _) (OrderTop.bddAbove _)

/-- A unimodal real-valued function on a real interval `J` that is bounded on a right
neighborhood of `x₀` admits a finite right limit in `ℝ` as `x → x₀` with `x > x₀`. -/
theorem IsUnimodalOn.exists_tendsto_nhdsGT_real {a : ℝ → ℝ} {J : Set ℝ}
    (ha : IsUnimodalOn a J) {x₀ : ℝ}
    (hsub : ∃ δ > 0, Set.Ioo x₀ (x₀ + δ) ⊆ J ∧ BddBelow (a '' Set.Ioo x₀ (x₀ + δ)) ∧
      BddAbove (a '' Set.Ioo x₀ (x₀ + δ))) :
    ∃ l : ℝ, Tendsto a (𝓝[>] x₀) (𝓝 l) := by
  obtain ⟨δ, hδ, hIoo, hbelow, habove⟩ := hsub
  exact ha.exists_tendsto_nhdsGT (lt_add_of_pos_right x₀ hδ) hIoo hbelow habove

end OneSidedLimits

section Concavity

/-- Every closed superlevel set `{x ∈ J | c ≤ g x}` of a concave function `g` on a convex subset
`J` of a linearly ordered field is convex, hence order-connected. -/
theorem concaveOn_ordConnected_preimage_Ici {𝕜 β : Type*} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] [AddCommMonoid β] [PartialOrder β] [IsOrderedAddMonoid β]
    [Module 𝕜 β] [PosSMulMono 𝕜 β] {g : 𝕜 → β} {J : Set 𝕜} (hg : ConcaveOn 𝕜 J g) (c : β) :
    ({x ∈ J | c ≤ g x}).OrdConnected :=
  (hg.convex_ge c).ordConnected

/-- Every strict superlevel set `{x ∈ J | c < g x}` of a concave function `g` on a convex subset
`J` of a linearly ordered field is convex, hence order-connected. -/
theorem concaveOn_ordConnected_preimage_Ioi {𝕜 β : Type*} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] [AddCommMonoid β] [PartialOrder β] [IsOrderedCancelAddMonoid β]
    [Module 𝕜 β] [PosSMulStrictMono 𝕜 β] {g : 𝕜 → β} {J : Set 𝕜} (hg : ConcaveOn 𝕜 J g)
    (c : β) :
    ({x ∈ J | c < g x}).OrdConnected :=
  (hg.convex_gt c).ordConnected

/-- A concave function `g` on a convex subset `J` of a linearly ordered field that attains its
maximum at some `x₀ ∈ J` is unimodal on `J` with mode `x₀`. -/
theorem isUnimodalOn_of_concaveOn_of_exists_max {𝕜 β : Type*} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] [AddCommMonoid β] [PartialOrder β] [IsOrderedAddMonoid β]
    [Module 𝕜 β] [PosSMulMono 𝕜 β] {g : 𝕜 → β} {J : Set 𝕜} (hg : ConcaveOn 𝕜 J g) {x₀ : 𝕜}
    (hx₀ : x₀ ∈ J) (hmax : ∀ x ∈ J, g x ≤ g x₀) :
    IsUnimodalOn g J := by
  refine ⟨x₀, hx₀, ?_, ?_⟩
  · intro x hx y hy hxy
    exact ((hg.convex_ge (g x)).ordConnected.out ⟨hx.1, le_rfl⟩ ⟨hx₀, hmax x hx.1⟩
      ⟨hxy, hy.2⟩).2
  · intro x hx y hy hxy
    exact ((hg.convex_ge (g y)).ordConnected.out ⟨hx₀, hmax y hy.1⟩ ⟨hy.1, le_rfl⟩
      ⟨hx.2, hxy⟩).2

end Concavity

section Examples

example : IsUnimodalOn (fun x : ℝ ↦ -x ^ 2) Set.univ := by
  refine isUnimodalOn_of_concaveOn_of_exists_max ⟨convex_univ, ?_⟩ (Set.mem_univ 0)
    fun x _ ↦ by simpa using neg_nonpos.mpr (sq_nonneg x)
  intro x _ y _ a b ha hb hab
  simp only [smul_eq_mul]
  have hsq : 0 ≤ a * b * (x - y) ^ 2 := mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
  have hid : (a * x + b * y) ^ 2 + a * b * (x - y) ^ 2 =
      (a + b) * (a * x ^ 2 + b * y ^ 2) := by ring
  rw [hab, one_mul] at hid
  linarith

example : ¬ IsUnimodalOn (fun x : ℝ ↦ x ^ 2) Set.univ := by
  rintro ⟨x₀, -, hm, ha⟩
  by_cases hx₀ : x₀ ≤ 0
  · have h := ha ⟨Set.mem_univ 0, hx₀⟩ ⟨Set.mem_univ 1, hx₀.trans zero_le_one⟩ zero_le_one
    norm_num at h
  · have hlt : (-1 : ℝ) < x₀ := by linarith
    have hle : (0 : ℝ) ≤ x₀ := by linarith
    have h := hm ⟨Set.mem_univ (-1), hlt.le⟩ ⟨Set.mem_univ 0, hle⟩ (by norm_num : (-1 : ℝ) ≤ 0)
    norm_num at h

end Examples

end PaperLib.Order
