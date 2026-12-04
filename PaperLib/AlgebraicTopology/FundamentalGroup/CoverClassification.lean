/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Topology.Covering.DoubleCover
public import TauCeti.AlgebraicTopology.UniversalCover.Classification.DeckGroup
public import TauCeti.AlgebraicTopology.UniversalCover.Classification.Pullback

import Mathlib.Data.ZMod.QuotientGroup
import Mathlib.GroupTheory.IndexNormal
import Mathlib.Topology.Algebra.Module.LocallyConvex
import TauCeti.AlgebraicTopology.SemilocallySimplyConnected.Covering
import TauCeti.AlgebraicTopology.UniversalCover.Circle.FundamentalGroup
import TauCeti.Topology.Covering.Clopen
import TauCeti.Topology.Covering.Factorization

/-!
# Subgroup Covering Classification, Covering Isomorphisms, and Double Covers

This module connects TauCeti's categorical covering-space classification machinery
(`TauCeti.ConnectedCoveringSpace`, `TauCeti.ConnectedCover`, `TauCeti.ConnectedPointedCover`,
`TauCeti.ConnectedPointedCoverIso`, `TauCeti.UniversalCover.SubgroupQuotient`,
`TauCeti.UniversalCover.subgroupQuotientProj`, `TauCeti.ConnectedCoveringSpace.pullback`) with
explicit over-base homeomorphisms, `TauCeti.Deck.conjMulEquiv`, and PaperLib's `IsDoubleCover`
APIs, all proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
All public declarations live in
`namespace PaperLib.AlgebraicTopology.FundamentalGroup.CoverClassification`.

## Main definitions

* `homeomorphOverOfConnectedCoverIso`, `connectedCoveringSpaceIsoOfHomeomorphOver`,
  `homeomorphOverEquivConnectedCoveringSpaceIso`, and `deckMulEquivOfConnectedCoverIso`:
  convert between categorical isomorphisms `c₁ ≅ c₂` in `TauCeti.ConnectedCoveringSpace X`
  and explicit over-base homeomorphisms, including conjugation of deck transformation groups
  via `TauCeti.Deck.conjMulEquiv`.
* `subgroupQuotientIndexTwoDeckMulEquivZMod2` and `subgroupQuotientIndexTwoQuotientMulEquivZMod2`:
  identify both the deck transformation group and the quotient group `FundamentalGroup X x₀ ⧸ H`
  with `Multiplicative (ZMod 2)` for an index-2 subgroup `H`.
* `subgroupInclusionMap`, `subgroupInclusionFiberEquivQuotient`, and
  `subgroupInclusionCoveringMorphism`: construct the intermediate covering map and categorical
  morphism induced by a subgroup inclusion `H ≤ K`, together with the bijection between its
  basepoint fiber and `K ⧸ H.subgroupOf K`.
* `unitAddCircleZMultiplesSubgroup` and `addCircleDoubleCoverConnected`: concrete circle-covering
  objects on `AddCircle (1 : ℝ)`.

## Main results

* `exists_homeomorphOver_of_connectedPointedCoverIso` and
  `nonempty_homeomorphOver_of_connectedCoverClass_eq`: extract over-base homeomorphisms from
  connected pointed cover isomorphisms and cover equivalence classes.
* `subgroupQuotient_indexTwo_isDoubleCover` and `subgroupQuotient_isDoubleCover_iff_indexTwo`:
  characterize double covers among subgroup quotients over a locally path-connected, semilocally
  simply connected, preconnected base by `H.index = 2`.
* `isDoubleCover_deckInvolution_free` and `isDoubleCover_existsUnique_deck_involution`:
  establish that every double cover over a preconnected base has a unique non-identity deck
  transformation (`hp.sheetSwap`), acting freely as an involution.
* `pullbackCover_preserves_isDoubleCover` and `pullbackCover_sheetSwapHomeomorph_apply`:
  prove pullback stability of `IsDoubleCover` and pointwise preservation of `sheetSwapHomeomorph`
  under base homeomorphisms.
* `isIso_subgroupInclusionCoveringMorphism_iff`, `natCard_fiber_subgroupInclusionMap`, and
  `isDoubleCover_subgroupInclusionMap_iff`: characterize isomorphisms and double covers among
  subgroup-inclusion covering maps via `H = K` and relative index `H.relIndex K = 2`.

## References

* [A. Hatcher, *Algebraic topology*][hatcher02] (2002), Cambridge: Cambridge University Press,
  Ch. 1, §1.3, ISBN 0-521-79540-0, Zbl 1044.55001.
* W. S. Massey, *A Basic Course in Algebraic Topology* (1991), Springer-Verlag,
  ISBN 0-387-97430-X, Zbl 0725.55001.
* J. R. Munkres, *Topology* (2nd ed., 2000), Prentice Hall, ISBN 978-0-13-181629-9,
  Zbl 0951.54001.

## Tags

fundamental group, covering space, Galois correspondence, double cover, deck transformation
-/

public section

open CategoryTheory Set Topology TopologicalSpace TauCeti
open TauCeti.UniversalCover

namespace PaperLib.AlgebraicTopology.FundamentalGroup.CoverClassification

universe u

/-! ### 1. Converting Between `ConnectedCoveringSpace` Isomorphisms and Over-Base Homeomorphisms -/

section OverHomeomorph

variable {X : TopCat.{u}}

/-- Extract an over-base homeomorphism `{ h : (c₁ : TopCat) ≃ₜ (c₂ : TopCat) // ⇑c₂.proj ∘ h =
⇑c₁.proj }` from any categorical isomorphism `e : c₁ ≅ c₂` in
`TauCeti.ConnectedCoveringSpace X`. -/
@[expose]
def homeomorphOverOfConnectedCoverIso {c₁ c₂ : ConnectedCoveringSpace X} (e : c₁ ≅ c₂) :
    { h : (c₁ : TopCat) ≃ₜ (c₂ : TopCat) // ⇑c₂.proj ∘ h = ⇑c₁.proj } :=
  ⟨TopCat.homeoOfIso ((ConnectedCoveringSpace.forget X ⋙
    CoveringSpace.totalSpace X).mapIso e), by
      ext x
      change c₂.proj (e.hom.hom.left x) = c₁.proj x
      exact congrFun (CoveringSpace.proj_hom_comp_hom_left_hom
        ((ConnectedCoveringSpace.forget X).map e.hom)) x⟩

@[simp, grind =]
theorem homeomorphOverOfConnectedCoverIso_apply {c₁ c₂ : ConnectedCoveringSpace X}
    (e : c₁ ≅ c₂) (x : (c₁ : TopCat)) :
    (homeomorphOverOfConnectedCoverIso e).1 x = e.hom.hom.left x :=
  rfl

@[simp, grind =]
theorem homeomorphOverOfConnectedCoverIso_symm_apply {c₁ c₂ : ConnectedCoveringSpace X}
    (e : c₁ ≅ c₂) (y : (c₂ : TopCat)) :
    (homeomorphOverOfConnectedCoverIso e).1.symm y = e.inv.hom.left y :=
  rfl

/-- Construct a categorical isomorphism `c₁ ≅ c₂` in `TauCeti.ConnectedCoveringSpace X` from an
explicit over-base homeomorphism `{ h : (c₁ : TopCat) ≃ₜ (c₂ : TopCat) // ⇑c₂.proj ∘ h =
⇑c₁.proj }`. -/
@[expose]
def connectedCoveringSpaceIsoOfHomeomorphOver {c₁ c₂ : ConnectedCoveringSpace X}
    (h : { h : (c₁ : TopCat) ≃ₜ (c₂ : TopCat) // ⇑c₂.proj ∘ h = ⇑c₁.proj }) :
    c₁ ≅ c₂ :=
  CoveringSpace.FullSubcategory.isoMk (TopCat.isoOfHomeo h.1) (by
    ext x
    change c₂.proj (h.1 x) = c₁.proj x
    exact congrFun h.2 x)

@[simp, grind =]
theorem connectedCoveringSpaceIsoOfHomeomorphOver_hom_left {c₁ c₂ : ConnectedCoveringSpace X}
    (h : { h : (c₁ : TopCat) ≃ₜ (c₂ : TopCat) // ⇑c₂.proj ∘ h = ⇑c₁.proj })
    (x : (c₁ : TopCat)) :
    (connectedCoveringSpaceIsoOfHomeomorphOver h).hom.hom.left x = h.1 x := by
  dsimp [connectedCoveringSpaceIsoOfHomeomorphOver]
  rw [CoveringSpace.FullSubcategory.isoMk_hom_hom_left]
  rfl

@[simp, grind =]
theorem connectedCoveringSpaceIsoOfHomeomorphOver_inv_left {c₁ c₂ : ConnectedCoveringSpace X}
    (h : { h : (c₁ : TopCat) ≃ₜ (c₂ : TopCat) // ⇑c₂.proj ∘ h = ⇑c₁.proj })
    (y : (c₂ : TopCat)) :
    (connectedCoveringSpaceIsoOfHomeomorphOver h).inv.hom.left y = h.1.symm y := by
  dsimp [connectedCoveringSpaceIsoOfHomeomorphOver]
  rw [CoveringSpace.FullSubcategory.isoMk_inv_hom_left]
  rfl

/-- Equivalence between categorical isomorphisms `c₁ ≅ c₂` in `ConnectedCoveringSpace X` and
over-base homeomorphisms `{ h : (c₁ : TopCat) ≃ₜ (c₂ : TopCat) // ⇑c₂.proj ∘ h = ⇑c₁.proj }`. -/
@[expose]
def homeomorphOverEquivConnectedCoveringSpaceIso (c₁ c₂ : ConnectedCoveringSpace X) :
    (c₁ ≅ c₂) ≃ { h : (c₁ : TopCat) ≃ₜ (c₂ : TopCat) // ⇑c₂.proj ∘ h = ⇑c₁.proj } where
  toFun := homeomorphOverOfConnectedCoverIso
  invFun := connectedCoveringSpaceIsoOfHomeomorphOver
  left_inv e := by
    apply CategoryTheory.Iso.ext
    ext x
    exact connectedCoveringSpaceIsoOfHomeomorphOver_hom_left
      (homeomorphOverOfConnectedCoverIso e) x
  right_inv h := by
    ext x
    exact connectedCoveringSpaceIsoOfHomeomorphOver_hom_left h x

@[simp, grind =]
theorem homeomorphOverEquivConnectedCoveringSpaceIso_apply {c₁ c₂ : ConnectedCoveringSpace X}
    (e : c₁ ≅ c₂) :
    homeomorphOverEquivConnectedCoveringSpaceIso c₁ c₂ e = homeomorphOverOfConnectedCoverIso e :=
  rfl

@[simp, grind =]
theorem homeomorphOverEquivConnectedCoveringSpaceIso_symm_apply
    {c₁ c₂ : ConnectedCoveringSpace X}
    (h : { h : (c₁ : TopCat) ≃ₜ (c₂ : TopCat) // ⇑c₂.proj ∘ h = ⇑c₁.proj }) :
    (homeomorphOverEquivConnectedCoveringSpaceIso c₁ c₂).symm h =
      connectedCoveringSpaceIsoOfHomeomorphOver h :=
  rfl

/-- Every `ConnectedPointedCoverIso c₁ c₂` induces a basepoint-preserving over-base homeomorphism
between the underlying covering projections `⇑c₁.cover.proj` and `⇑c₂.cover.proj`. -/
theorem exists_homeomorphOver_of_connectedPointedCoverIso {x : X} {n : ℕ}
    {c₁ c₂ : ConnectedPointedCover x n} (h : ConnectedPointedCoverIso c₁ c₂) :
    ∃ h₀ : { h₀ : (c₁.cover : TopCat) ≃ₜ (c₂.cover : TopCat) //
        ⇑c₂.cover.proj ∘ h₀ = ⇑c₁.cover.proj }, h₀.1 c₁.e.1 = c₂.e.1 := by
  obtain ⟨f, hf⟩ := connectedPointedCoverIso_def.mp h
  exact ⟨homeomorphOverOfConnectedCoverIso f, hf⟩

/-- Every `ConnectedCover` equivalence `ConnectedCoverClass.mk c₁ = ConnectedCoverClass.mk c₂`
yields an over-base homeomorphism between `⇑c₁.cover.proj` and `⇑c₂.cover.proj`. -/
theorem nonempty_homeomorphOver_of_connectedCoverClass_eq {x : X} {n : ℕ}
    {c₁ c₂ : ConnectedCover x n}
    (h : ConnectedCoverClass.mk c₁ = ConnectedCoverClass.mk c₂) :
    Nonempty { h₀ : (c₁.cover : TopCat) ≃ₜ (c₂.cover : TopCat) //
      ⇑c₂.cover.proj ∘ h₀ = ⇑c₁.cover.proj } := by
  obtain ⟨f⟩ := (ConnectedCoverClass.mk_eq_mk_iff (c := c₁) (c' := c₂)).mp h
  exact ⟨homeomorphOverOfConnectedCoverIso f⟩

/-- Any categorical isomorphism `e : c₁ ≅ c₂` in `ConnectedCoveringSpace X` conjugates deck
groups via `TauCeti.Deck.conjMulEquiv`. -/
@[expose]
def deckMulEquivOfConnectedCoverIso {c₁ c₂ : ConnectedCoveringSpace X} (e : c₁ ≅ c₂) :
    deck ⇑c₁.proj ≃* deck ⇑c₂.proj :=
  let h := homeomorphOverOfConnectedCoverIso e
  TauCeti.Deck.conjMulEquiv h.1 (fun x ↦ congrFun h.2 x)

@[simp, grind =]
theorem deckMulEquivOfConnectedCoverIso_apply_apply {c₁ c₂ : ConnectedCoveringSpace X}
    (e : c₁ ≅ c₂) (g : deck ⇑c₁.proj) (y : (c₂ : TopCat)) :
    ((deckMulEquivOfConnectedCoverIso e g : deck ⇑c₂.proj) : (c₂ : TopCat) ≃ₜ (c₂ : TopCat)) y =
      e.hom.hom.left ((g : (c₁ : TopCat) ≃ₜ (c₁ : TopCat)) (e.inv.hom.left y)) :=
  TauCeti.Deck.conjMulEquiv_apply_coe _ _ g y

@[simp, grind =]
theorem deckMulEquivOfConnectedCoverIso_symm_apply_apply {c₁ c₂ : ConnectedCoveringSpace X}
    (e : c₁ ≅ c₂) (h : deck ⇑c₂.proj) (x : (c₁ : TopCat)) :
    (((deckMulEquivOfConnectedCoverIso e).symm h : deck ⇑c₁.proj) :
        (c₁ : TopCat) ≃ₜ (c₁ : TopCat)) x =
      e.inv.hom.left ((h : (c₂ : TopCat) ≃ₜ (c₂ : TopCat)) (e.hom.hom.left x)) :=
  TauCeti.Deck.conjMulEquiv_symm_apply_coe _ _ h x

end OverHomeomorph

/-! ### 2. Index-2 Subgroup Quotients as Double Covers -/

section IndexTwoDoubleCover

variable {X : Type u} [TopologicalSpace X] [LocallyPathConnectedSpace X]
  [TauCeti.SemilocallySimplyConnectedSpace X]

omit [LocallyPathConnectedSpace X] [TauCeti.SemilocallySimplyConnectedSpace X] in
private theorem subgroupQuotient_pathConnectedSpace (x₀ : X)
    (H : Subgroup (FundamentalGroup X x₀)) :
    PathConnectedSpace (SubgroupQuotient x₀ H) :=
  Quotient.instPathConnectedSpace

omit [LocallyPathConnectedSpace X] [TauCeti.SemilocallySimplyConnectedSpace X] in
private theorem subgroupQuotient_connectedSpace (x₀ : X)
    (H : Subgroup (FundamentalGroup X x₀)) :
    ConnectedSpace (SubgroupQuotient x₀ H) :=
  let _ : PathConnectedSpace (SubgroupQuotient x₀ H) :=
    subgroupQuotient_pathConnectedSpace x₀ H
  PathConnectedSpace.connectedSpace

/-- Fiber cardinality of `subgroupQuotientProj x₀ H` at `x₀` equals `H.index`. -/
theorem natCard_fiber_subgroupQuotientProj (x₀ : X) (H : Subgroup (FundamentalGroup X x₀)) :
    Nat.card (subgroupQuotientProj x₀ H ⁻¹' {x₀}) = H.index := by
  let _ : PathConnectedSpace (SubgroupQuotient x₀ H) :=
    subgroupQuotient_pathConnectedSpace x₀ H
  have hcov := isCoveringMap_subgroupQuotientProj x₀ H
  let b : subgroupQuotientProj x₀ H ⁻¹' {x₀} :=
    ⟨SubgroupQuotient.basepoint x₀ H, subgroupQuotientProj_basepoint x₀ H⟩
  rw [hcov.card_fiber_eq_index b, range_mapOfEq_subgroupQuotientProj x₀ H]

/-- **Index-2 Subgroup Quotient is a Double Cover**: for any locally path-connected,
semilocally simply connected, preconnected space `X`, basepoint `x₀ : X`, and subgroup
`H ≤ FundamentalGroup X x₀` of index `2`, `subgroupQuotientProj x₀ H : SubgroupQuotient x₀ H → X`
is an `IsDoubleCover`. -/
theorem subgroupQuotient_indexTwo_isDoubleCover [PreconnectedSpace X] (x₀ : X)
    (H : Subgroup (FundamentalGroup X x₀)) (hH : H.index = 2) :
    IsDoubleCover (subgroupQuotientProj x₀ H) := by
  refine IsDoubleCover.of_natCard_fiber_eq_two (isCoveringMap_subgroupQuotientProj x₀ H)
    (x₀ := x₀) ?_
  rw [natCard_fiber_subgroupQuotientProj x₀ H, hH]

/-- Characterization of double covers among subgroup-quotient coverings over a preconnected base:
`subgroupQuotientProj x₀ H` is an `IsDoubleCover` if and only if `H.index = 2`. -/
theorem subgroupQuotient_isDoubleCover_iff_indexTwo [PreconnectedSpace X] (x₀ : X)
    (H : Subgroup (FundamentalGroup X x₀)) :
    IsDoubleCover (subgroupQuotientProj x₀ H) ↔ H.index = 2 := by
  constructor
  · intro hp
    rw [← natCard_fiber_subgroupQuotientProj x₀ H]
    exact hp.natCard_fiber x₀
  · exact subgroupQuotient_indexTwo_isDoubleCover x₀ H

/-- For any index-2 subgroup `H ≤ FundamentalGroup X x₀` over a preconnected base, the deck
transformation group of `subgroupQuotientProj x₀ H` is isomorphic to
`Multiplicative (ZMod 2)`. -/
@[expose]
noncomputable def subgroupQuotientIndexTwoDeckMulEquivZMod2 [PreconnectedSpace X] (x₀ : X)
    (H : Subgroup (FundamentalGroup X x₀)) (hH : H.index = 2) :
    Multiplicative (ZMod 2) ≃* deck (subgroupQuotientProj x₀ H) :=
  let _ : ConnectedSpace X := { toNonempty := ⟨x₀⟩ }
  (subgroupQuotient_indexTwo_isDoubleCover x₀ H hH).deckMulEquivOfPreconnectedSpace

/-- Definitional formula for `subgroupQuotientIndexTwoDeckMulEquivZMod2`. -/
theorem subgroupQuotientIndexTwoDeckMulEquivZMod2_def [PreconnectedSpace X] (x₀ : X)
    (H : Subgroup (FundamentalGroup X x₀)) (hH : H.index = 2) :
    subgroupQuotientIndexTwoDeckMulEquivZMod2 x₀ H hH =
      let _ : ConnectedSpace X := { toNonempty := ⟨x₀⟩ }
      (subgroupQuotient_indexTwo_isDoubleCover x₀ H hH).deckMulEquivOfPreconnectedSpace := by
  rfl

@[simp, grind =]
theorem subgroupQuotientIndexTwoDeckMulEquivZMod2_ofAdd_one [PreconnectedSpace X] (x₀ : X)
    (H : Subgroup (FundamentalGroup X x₀)) (hH : H.index = 2) :
    subgroupQuotientIndexTwoDeckMulEquivZMod2 x₀ H hH (Multiplicative.ofAdd 1) =
      (subgroupQuotient_indexTwo_isDoubleCover x₀ H hH).sheetSwap := by
  let _ : ConnectedSpace X := { toNonempty := ⟨x₀⟩ }
  exact (subgroupQuotient_indexTwo_isDoubleCover x₀ H hH).deckMulEquivOfPreconnectedSpace_ofAdd_one

@[simp, grind =]
theorem subgroupQuotientIndexTwoDeckMulEquivZMod2_symm_sheetSwap [PreconnectedSpace X] (x₀ : X)
    (H : Subgroup (FundamentalGroup X x₀)) (hH : H.index = 2) :
    (subgroupQuotientIndexTwoDeckMulEquivZMod2 x₀ H hH).symm
        (subgroupQuotient_indexTwo_isDoubleCover x₀ H hH).sheetSwap =
      Multiplicative.ofAdd 1 := by
  rw [← subgroupQuotientIndexTwoDeckMulEquivZMod2_ofAdd_one x₀ H hH, MulEquiv.symm_apply_apply]

/-- Any subgroup `H ≤ FundamentalGroup X x₀` whose subgroup-quotient projection over a
preconnected base is a double cover is normal in `FundamentalGroup X x₀`. -/
theorem subgroup_normal_of_isDoubleCover_subgroupQuotientProj [PreconnectedSpace X] (x₀ : X)
    (H : Subgroup (FundamentalGroup X x₀)) (hp : IsDoubleCover (subgroupQuotientProj x₀ H)) :
    H.Normal :=
  Subgroup.normal_of_index_eq_two ((subgroupQuotient_isDoubleCover_iff_indexTwo x₀ H).mp hp)

/-- For an index-2 subgroup `H ≤ FundamentalGroup X x₀` over a preconnected base,
`FundamentalGroup X x₀ ⧸ H` is canonically isomorphic to `Multiplicative (ZMod 2)`. -/
@[expose]
noncomputable def subgroupQuotientIndexTwoQuotientMulEquivZMod2 [PreconnectedSpace X] (x₀ : X)
    (H : Subgroup (FundamentalGroup X x₀)) [H.Normal] (hH : H.index = 2) :
    FundamentalGroup X x₀ ⧸ H ≃* Multiplicative (ZMod 2) :=
  let _ : ConnectedSpace X := { toNonempty := ⟨x₀⟩ }
  let _ : PathConnectedSpace X := PathConnectedSpace.of_locallyPathConnectedSpace
  (deckSubgroupQuotientProjEquivOfNormal x₀ H).trans
    (subgroupQuotientIndexTwoDeckMulEquivZMod2 x₀ H hH).symm

/-- Definitional formula for `subgroupQuotientIndexTwoQuotientMulEquivZMod2`. -/
theorem subgroupQuotientIndexTwoQuotientMulEquivZMod2_def [PreconnectedSpace X] (x₀ : X)
    (H : Subgroup (FundamentalGroup X x₀)) [H.Normal] (hH : H.index = 2) :
    subgroupQuotientIndexTwoQuotientMulEquivZMod2 x₀ H hH =
      let _ : ConnectedSpace X := { toNonempty := ⟨x₀⟩ }
      let _ : PathConnectedSpace X := PathConnectedSpace.of_locallyPathConnectedSpace
      (deckSubgroupQuotientProjEquivOfNormal x₀ H).trans
        (subgroupQuotientIndexTwoDeckMulEquivZMod2 x₀ H hH).symm := by
  rfl

/-- The kernel of `subgroupQuotientIndexTwoQuotientMulEquivZMod2 ∘ QuotientGroup.mk` is `H`. -/
@[grind =]
theorem subgroupQuotientIndexTwoQuotientMulEquivZMod2_eq_one_iff [PreconnectedSpace X] (x₀ : X)
    (H : Subgroup (FundamentalGroup X x₀)) [H.Normal] (hH : H.index = 2)
    (g : FundamentalGroup X x₀) :
    subgroupQuotientIndexTwoQuotientMulEquivZMod2 x₀ H hH (QuotientGroup.mk g) = 1 ↔ g ∈ H := by
  let _ : ConnectedSpace X := { toNonempty := ⟨x₀⟩ }
  let _ : PathConnectedSpace X := PathConnectedSpace.of_locallyPathConnectedSpace
  dsimp [subgroupQuotientIndexTwoQuotientMulEquivZMod2]
  rw [MulEquiv.symm_apply_eq, map_one, MulEquiv.map_eq_one_iff, QuotientGroup.eq_one_iff]

/-- Every element of `FundamentalGroup X x₀` outside an index-2 subgroup `H` maps under
`subgroupQuotientIndexTwoQuotientMulEquivZMod2` to `Multiplicative.ofAdd 1`. -/
theorem subgroupQuotientIndexTwoQuotientMulEquivZMod2_apply_of_notMem [PreconnectedSpace X]
    (x₀ : X) (H : Subgroup (FundamentalGroup X x₀)) [H.Normal] (hH : H.index = 2)
    {g : FundamentalGroup X x₀} (hg : g ∉ H) :
    subgroupQuotientIndexTwoQuotientMulEquivZMod2 x₀ H hH (QuotientGroup.mk g) =
      Multiplicative.ofAdd 1 := by
  have h2 : ∀ z : ZMod 2, z ≠ 0 → z = 1 := by decide
  have hy0 : (subgroupQuotientIndexTwoQuotientMulEquivZMod2 x₀ H hH
      (QuotientGroup.mk g)).toAdd ≠ 0 := by
    intro hzero
    have h1 : subgroupQuotientIndexTwoQuotientMulEquivZMod2 x₀ H hH (QuotientGroup.mk g) = 1 :=
      congrArg Multiplicative.ofAdd hzero
    exact hg ((subgroupQuotientIndexTwoQuotientMulEquivZMod2_eq_one_iff x₀ H hH g).1 h1)
  exact congrArg Multiplicative.ofAdd (h2 _ hy0)

/-- The inverse of `subgroupQuotientIndexTwoQuotientMulEquivZMod2` sends `Multiplicative.ofAdd 1`
to the coset of any `g ∉ H`. -/
theorem subgroupQuotientIndexTwoQuotientMulEquivZMod2_symm_ofAdd_one [PreconnectedSpace X]
    (x₀ : X) (H : Subgroup (FundamentalGroup X x₀)) [H.Normal] (hH : H.index = 2)
    {g : FundamentalGroup X x₀} (hg : g ∉ H) :
    (subgroupQuotientIndexTwoQuotientMulEquivZMod2 x₀ H hH).symm (Multiplicative.ofAdd 1) =
      QuotientGroup.mk g :=
  (subgroupQuotientIndexTwoQuotientMulEquivZMod2 x₀ H hH).symm_apply_eq.mpr
    (subgroupQuotientIndexTwoQuotientMulEquivZMod2_apply_of_notMem x₀ H hH hg).symm

/-- Applying `deckSubgroupQuotientProjEquivOfNormal` to the preimage of `Multiplicative.ofAdd 1`
under `subgroupQuotientIndexTwoQuotientMulEquivZMod2` yields `sheetSwap`. -/
@[simp, grind =]
theorem deckSubgroupQuotientProjEquivOfNormal_symm_ofAdd_one [PathConnectedSpace X] (x₀ : X)
    (H : Subgroup (FundamentalGroup X x₀)) [H.Normal] (hH : H.index = 2) :
    deckSubgroupQuotientProjEquivOfNormal x₀ H
        ((subgroupQuotientIndexTwoQuotientMulEquivZMod2 x₀ H hH).symm (Multiplicative.ofAdd 1)) =
      (subgroupQuotient_indexTwo_isDoubleCover x₀ H hH).sheetSwap := by
  have h1 : (subgroupQuotientIndexTwoDeckMulEquivZMod2 x₀ H hH) (Multiplicative.ofAdd 1) =
      (subgroupQuotient_indexTwo_isDoubleCover x₀ H hH).sheetSwap :=
    subgroupQuotientIndexTwoDeckMulEquivZMod2_ofAdd_one x₀ H hH
  dsimp [subgroupQuotientIndexTwoQuotientMulEquivZMod2]
  simp only [MulEquiv.apply_symm_apply, h1]

/-- When `H.index = 2`, the categorical `ConnectedCoveringSpace` object `subgroupCover x₀ H` has
an `IsDoubleCover` projection map. -/
theorem subgroupCover_indexTwo_isDoubleCover [PreconnectedSpace X] (x₀ : X)
    (H : Subgroup (FundamentalGroup X x₀)) (hH : H.index = 2) :
    IsDoubleCover ⇑(subgroupCover x₀ H).proj := by
  have hcomp : ⇑(subgroupCover x₀ H).proj =
      subgroupQuotientProj x₀ H ∘ subgroupCoverTotalSpaceHomeomorph x₀ H := by
    ext e
    exact (subgroupQuotientProj_subgroupCoverTotalSpaceHomeomorph x₀ H e).symm
  rw [hcomp]
  exact (subgroupQuotient_indexTwo_isDoubleCover x₀ H hH).comp_homeomorph
    (subgroupCoverTotalSpaceHomeomorph x₀ H)

end IndexTwoDoubleCover

/-! ### 3. Free Involutive Deck Action on Double Covers -/

section DoubleCoverDeckInvolution

variable {E X : Type*} [TopologicalSpace E] [TopologicalSpace X] {p : E → X}

/-- **Free Deck Involution of a Double Cover**: for every double cover `p : E → X` over a
preconnected base `X`, the deck group `deck p` consists precisely of `1` and the fixed-point-free
involution `hp.sheetSwap`:
1. `hp.sheetSwap` is a fixed-point-free involution on `E`;
2. for every `φ : deck p` and `e : E`, `φ • e = e` implies `φ = 1` (free action);
3. every `φ ≠ 1` in `deck p` equals `hp.sheetSwap`, has order `2`, and acts freely on `E`. -/
theorem isDoubleCover_deckInvolution_free [PreconnectedSpace X] (hp : IsDoubleCover p) :
    (∀ e : E, (hp.sheetSwap : E ≃ₜ E) ((hp.sheetSwap : E ≃ₜ E) e) = e) ∧
    (∀ e : E, (hp.sheetSwap : E ≃ₜ E) e ≠ e) ∧
    (∀ (φ : deck p) (e : E), φ • e = e → φ = 1) ∧
    (∀ φ : deck p, φ ≠ 1 → φ = hp.sheetSwap ∧ φ * φ = 1 ∧ ∀ e : E, (φ : E ≃ₜ E) e ≠ e) := by
  have hinv : ∀ e : E, (hp.sheetSwap : E ≃ₜ E) ((hp.sheetSwap : E ≃ₜ E) e) = e := fun e ↦ by
    rw [hp.sheetSwap_apply, hp.sheetSwap_apply, hp.sheetSwapFun_sheetSwapFun]
  have hfree_swap : ∀ e : E, (hp.sheetSwap : E ≃ₜ E) e ≠ e := fun e ↦ by
    rw [hp.sheetSwap_apply]
    exact hp.sheetSwapFun_ne_self e
  have hfree : ∀ (φ : deck p) (e : E), φ • e = e → φ = 1 := fun φ e hφ ↦ by
    rcases hp.deck_eq_pair_of_preconnectedSpace φ with rfl | rfl
    · rfl
    · exact absurd hφ (hfree_swap e)
  refine ⟨hinv, hfree_swap, hfree, fun φ hne ↦ ?_⟩
  rcases hp.deck_eq_pair_of_preconnectedSpace φ with rfl | rfl
  · exact absurd rfl hne
  · exact ⟨rfl, hp.sheetSwap_mul_self, hfree_swap⟩

/-- Under `IsDoubleCover p` over a preconnected base `X` with nonempty total space, there exists a
unique non-identity deck transformation, and it is a fixed-point-free involution. -/
theorem isDoubleCover_existsUnique_deck_involution [PreconnectedSpace X] (hp : IsDoubleCover p)
    [Nonempty E] :
    ∃! φ : deck p, φ ≠ 1 ∧ ∀ e : E, φ * φ = 1 ∧ (φ : E ≃ₜ E) e ≠ e := by
  refine ⟨hp.sheetSwap, ⟨hp.sheetSwap_ne_one, fun e ↦ ?_⟩, fun φ hφ ↦ ?_⟩
  · refine ⟨hp.sheetSwap_mul_self, ?_⟩
    rw [hp.sheetSwap_apply]
    exact hp.sheetSwapFun_ne_self e
  · exact ((isDoubleCover_deckInvolution_free hp).2.2.2 φ hφ.1).1

end DoubleCoverDeckInvolution

/-- Any over-base homeomorphism `h : E₁ ≃ₜ E₂` intertwining `p₁ : E₁ → X` and `p₂ : E₂ → X`
preserves the `IsDoubleCover` property. -/
theorem isDoubleCover_iff_of_homeomorph_comp_eq {E₁ E₂ X : Type*} [TopologicalSpace E₁]
    [TopologicalSpace E₂] [TopologicalSpace X] {p₁ : E₁ → X} {p₂ : E₂ → X}
    (h : E₁ ≃ₜ E₂) (hh : p₂ ∘ h = p₁) :
    IsDoubleCover p₁ ↔ IsDoubleCover p₂ := by
  rw [← hh, IsDoubleCover.comp_homeomorph_iff]

/-- Any categorical isomorphism `e : c₁ ≅ c₂` in `ConnectedCoveringSpace X` preserves the
`IsDoubleCover` property of the projection maps. -/
theorem isDoubleCover_iff_of_connectedCoverIso {X : TopCat.{u}}
    {c₁ c₂ : ConnectedCoveringSpace X} (e : c₁ ≅ c₂) :
    IsDoubleCover ⇑c₁.proj ↔ IsDoubleCover ⇑c₂.proj :=
  let h := homeomorphOverOfConnectedCoverIso e
  isDoubleCover_iff_of_homeomorph_comp_eq h.1 h.2

/-! ### 4. Pullback Stability of Double Covers -/

section PullbackDoubleCover

variable {X Y : TopCat.{u}}

/-- **Pullback Stability of Double Covers**: for any base homeomorphism `h : X ≃ₜ Y` and any
connected covering space `c : ConnectedCoveringSpace Y`, the pullback covering
`(ConnectedCoveringSpace.pullback h).obj c` is an `IsDoubleCover` if and only if `c.proj` is an
`IsDoubleCover`. -/
theorem pullbackCover_preserves_isDoubleCover (h : X ≃ₜ Y) (c : ConnectedCoveringSpace Y) :
    IsDoubleCover ⇑((ConnectedCoveringSpace.pullback h).obj c).proj ↔ IsDoubleCover ⇑c.proj := by
  have hcomp : ⇑((ConnectedCoveringSpace.pullback h).obj c).proj = h.symm ∘ ⇑c.proj := by
    ext e
    exact ConnectedCoveringSpace.pullback_obj_proj_apply h c e
  rw [hcomp]
  exact IsDoubleCover.homeomorph_comp_iff (p := ⇑c.proj) h.symm

/-- Forward implication of `pullbackCover_preserves_isDoubleCover`: pulling back a double cover
along `h : X ≃ₜ Y` produces a double cover. -/
theorem pullbackCover_isDoubleCover {h : X ≃ₜ Y} {c : ConnectedCoveringSpace Y}
    (hc : IsDoubleCover ⇑c.proj) :
    IsDoubleCover ⇑((ConnectedCoveringSpace.pullback h).obj c).proj :=
  (pullbackCover_preserves_isDoubleCover h c).2 hc

/-- Pulling back a double cover along a base homeomorphism `h : X ≃ₜ Y` preserves the sheet-swap
involution pointwise on the total space. -/
theorem pullbackCover_sheetSwapHomeomorph_apply (h : X ≃ₜ Y) (c : ConnectedCoveringSpace Y)
    (hc : IsDoubleCover ⇑c.proj) (e : ((ConnectedCoveringSpace.pullback h).obj c : TopCat)) :
    (pullbackCover_isDoubleCover (h := h) hc).sheetSwapHomeomorph e =
      (hc.sheetSwapHomeomorph (e : (c : TopCat)) : (c : TopCat)) := by
  have hpb := pullbackCover_isDoubleCover (h := h) hc
  let e' : (c : TopCat) := e
  let s : ((ConnectedCoveringSpace.pullback h).obj c : TopCat) := hc.sheetSwapHomeomorph e'
  have hneq : s ≠ e := by
    change hc.sheetSwapHomeomorph e' ≠ e'
    rw [hc.sheetSwapHomeomorph_apply]
    exact hc.sheetSwapFun_ne_self e'
  have hproj : ((ConnectedCoveringSpace.pullback h).obj c).proj s =
      ((ConnectedCoveringSpace.pullback h).obj c).proj e := by
    rw [ConnectedCoveringSpace.pullback_obj_proj_apply,
      ConnectedCoveringSpace.pullback_obj_proj_apply]
    congr 1
    exact congrFun hc.proj_comp_sheetSwapHomeomorph e'
  have hswap : s = hpb.sheetSwapFun e := hpb.eq_sheetSwapFun_iff.mpr ⟨hproj, hneq⟩
  rw [hpb.sheetSwapHomeomorph_apply]
  exact hswap.symm

/-- For a covering map `p : E → Y` and homeomorphism `h : X ≃ₜ Y`, `h.symm ∘ p` is an
`IsDoubleCover` if and only if `p` is. -/
theorem isDoubleCover_homeomorph_symm_comp_iff {E X Y : Type*} [TopologicalSpace E]
    [TopologicalSpace X] [TopologicalSpace Y] (h : X ≃ₜ Y) {p : E → Y} :
    IsDoubleCover (h.symm ∘ p) ↔ IsDoubleCover p :=
  IsDoubleCover.homeomorph_comp_iff h.symm

end PullbackDoubleCover

/-! ### 5. Subgroup Inclusions as Covering Morphisms and Intermediate Double Covers -/

section SubgroupInclusionMorphism

variable {X : Type u} [TopologicalSpace X]

private noncomputable def subgroupInclusionFun (x₀ : X) {H K : Subgroup (FundamentalGroup X x₀)}
    (hHK : H ≤ K) :
    SubgroupQuotient x₀ H → SubgroupQuotient x₀ K :=
  Quotient.lift Quotient.mk'' fun _ _ hab ↦ Quotient.sound' <| by
    obtain ⟨⟨h, hh⟩, rfl⟩ := hab
    exact ⟨⟨h, hHK hh⟩, rfl⟩

private theorem subgroupInclusionFun_mk (x₀ : X) {H K : Subgroup (FundamentalGroup X x₀)}
    (hHK : H ≤ K) (e : UniversalCover x₀) :
    subgroupInclusionFun x₀ hHK (Quotient.mk'' e) = Quotient.mk'' e :=
  rfl

private theorem continuous_subgroupInclusionFun (x₀ : X) {H K : Subgroup (FundamentalGroup X x₀)}
    (hHK : H ≤ K) : Continuous (subgroupInclusionFun x₀ hHK) :=
  Continuous.quotient_lift continuous_quotient_mk' _

private theorem subgroupQuotientProj_comp_subgroupInclusionFun (x₀ : X)
    {H K : Subgroup (FundamentalGroup X x₀)} (hHK : H ≤ K) :
    subgroupQuotientProj x₀ K ∘ subgroupInclusionFun x₀ hHK = subgroupQuotientProj x₀ H := by
  ext e
  refine Quotient.inductionOn' e fun u ↦ ?_
  rw [Function.comp_apply, subgroupInclusionFun_mk, subgroupQuotientProj_mk,
    subgroupQuotientProj_mk]

/-- The continuous intermediate map `SubgroupQuotient x₀ H → SubgroupQuotient x₀ K` induced by a
subgroup inclusion `hHK : H ≤ K` of subgroups of `FundamentalGroup X x₀`. -/
noncomputable def subgroupInclusionMap (x₀ : X) {H K : Subgroup (FundamentalGroup X x₀)}
    (hHK : H ≤ K) :
    C(SubgroupQuotient x₀ H, SubgroupQuotient x₀ K) :=
  ⟨subgroupInclusionFun x₀ hHK, continuous_subgroupInclusionFun x₀ hHK⟩

@[simp, grind =]
theorem subgroupInclusionMap_apply_mk (x₀ : X) {H K : Subgroup (FundamentalGroup X x₀)}
    (hHK : H ≤ K) (e : UniversalCover x₀) :
    subgroupInclusionMap x₀ hHK (Quotient.mk'' e) = Quotient.mk'' e := by
  rfl

/-- `subgroupInclusionMap` sends the basepoint of `SubgroupQuotient x₀ H` to that of
`SubgroupQuotient x₀ K`. -/
@[grind =]
theorem subgroupInclusionMap_basepoint (x₀ : X) {H K : Subgroup (FundamentalGroup X x₀)}
    (hHK : H ≤ K) :
    subgroupInclusionMap x₀ hHK (SubgroupQuotient.basepoint x₀ H) =
      SubgroupQuotient.basepoint x₀ K := by
  rw [SubgroupQuotient.basepoint_eq_mk, SubgroupQuotient.basepoint_eq_mk,
    subgroupInclusionMap_apply_mk]

@[simp, grind =]
theorem subgroupQuotientProj_comp_subgroupInclusionMap (x₀ : X)
    {H K : Subgroup (FundamentalGroup X x₀)} (hHK : H ≤ K) :
    subgroupQuotientProj x₀ K ∘ subgroupInclusionMap x₀ hHK = subgroupQuotientProj x₀ H :=
  subgroupQuotientProj_comp_subgroupInclusionFun x₀ hHK

@[simp, grind =]
theorem subgroupQuotientProj_subgroupInclusionMap_apply (x₀ : X)
    {H K : Subgroup (FundamentalGroup X x₀)} (hHK : H ≤ K) (z : SubgroupQuotient x₀ H) :
    subgroupQuotientProj x₀ K (subgroupInclusionMap x₀ hHK z) = subgroupQuotientProj x₀ H z :=
  congrFun (subgroupQuotientProj_comp_subgroupInclusionMap x₀ hHK) z

@[simp, grind =]
theorem subgroupInclusionMap_refl (x₀ : X) (H : Subgroup (FundamentalGroup X x₀)) :
    subgroupInclusionMap x₀ (le_refl H) = ContinuousMap.id (SubgroupQuotient x₀ H) := by
  ext z
  refine Quotient.inductionOn' z fun _ ↦ ?_
  rw [subgroupInclusionMap_apply_mk, ContinuousMap.id_apply]

@[simp, grind =]
theorem subgroupInclusionMap_comp (x₀ : X) {H K L : Subgroup (FundamentalGroup X x₀)}
    (hHK : H ≤ K) (hKL : K ≤ L) :
    (subgroupInclusionMap x₀ hKL).comp (subgroupInclusionMap x₀ hHK) =
      subgroupInclusionMap x₀ (hHK.trans hKL) := by
  ext z
  refine Quotient.inductionOn' z fun _ ↦ ?_
  rw [ContinuousMap.comp_apply, subgroupInclusionMap_apply_mk, subgroupInclusionMap_apply_mk,
    subgroupInclusionMap_apply_mk]

/-- The covering map `subgroupInclusionMap x₀ hHK` is surjective. -/
theorem subgroupInclusionMap_surjective (x₀ : X) {H K : Subgroup (FundamentalGroup X x₀)}
    (hHK : H ≤ K) : Function.Surjective (subgroupInclusionMap x₀ hHK) := by
  intro y
  refine Quotient.inductionOn' y fun e ↦ ?_
  exact ⟨Quotient.mk'' e, subgroupInclusionMap_apply_mk x₀ hHK e⟩

private theorem subgroupInclusionFiber_exists_orbit (x₀ : X)
    {H K : Subgroup (FundamentalGroup X x₀)} (hHK : H ≤ K)
    (e : (subgroupInclusionMap x₀ hHK ⁻¹' {SubgroupQuotient.basepoint x₀ K})) :
    ∃ k : K, e.1.out = (k : FundamentalGroup X x₀) • (UniversalCover.basepointLift x₀ :
      UniversalCover x₀) := by
  have huK : subgroupQuotientMap x₀ K e.1.out = SubgroupQuotient.basepoint x₀ K := by
    rw [subgroupQuotientMap_apply, ← subgroupInclusionMap_apply_mk x₀ hHK e.1.out]
    change subgroupInclusionMap x₀ hHK (Quotient.mk _ e.1.out) = SubgroupQuotient.basepoint x₀ K
    rw [Quotient.out_eq e.1]
    exact e.2
  have huorb : e.1.out ∈ MulAction.orbit K (UniversalCover.basepointLift x₀ : UniversalCover x₀) :=
    (subgroupQuotientMap_eq_iff x₀ K).1 (huK.trans (by
      rw [subgroupQuotientMap_apply, SubgroupQuotient.basepoint_eq_mk,
        UniversalCover.basepointLift_coe]))
  obtain ⟨k, hk⟩ := huorb
  exact ⟨k, hk.symm⟩

/-- Equivalence between the basepoint fiber `(subgroupInclusionMap x₀ hHK) ⁻¹' {basepoint x₀ K}`
and the coset quotient `K ⧸ H.subgroupOf K`, constructed via the free left action of
`FundamentalGroup X x₀` on `UniversalCover x₀`. -/
noncomputable def subgroupInclusionFiberEquivQuotient (x₀ : X)
    {H K : Subgroup (FundamentalGroup X x₀)} (hHK : H ≤ K) :
    (subgroupInclusionMap x₀ hHK ⁻¹' {SubgroupQuotient.basepoint x₀ K}) ≃ K ⧸ H.subgroupOf K where
  toFun e := QuotientGroup.mk (Classical.choose (subgroupInclusionFiber_exists_orbit x₀ hHK e))⁻¹
  invFun q :=
    Quotient.liftOn' q
      (fun k : K ↦ ⟨Quotient.mk'' ((k⁻¹ : K).1 • (UniversalCover.basepointLift x₀ :
        UniversalCover x₀)), by
          rw [mem_preimage, mem_singleton_iff, subgroupInclusionMap_apply_mk,
            SubgroupQuotient.basepoint_eq_mk, ← UniversalCover.basepointLift_coe]
          exact Quotient.sound' ⟨k⁻¹, rfl⟩⟩)
      (fun k₁ k₂ h ↦ by
        apply Subtype.ext
        rw [Quotient.eq'']
        have hrel : (k₁⁻¹ * k₂ : K) ∈ H.subgroupOf K :=
          (QuotientGroup.leftRel_apply (s := H.subgroupOf K)).mp h
        refine ⟨⟨(k₁⁻¹ * k₂ : K).1, hrel⟩, ?_⟩
        change ((k₁⁻¹ * k₂ : K).1) •
            ((k₂⁻¹ : K).1 • (UniversalCover.basepointLift x₀ : UniversalCover x₀)) =
          (k₁⁻¹ : K).1 • (UniversalCover.basepointLift x₀ : UniversalCover x₀)
        rw [← mul_smul]
        congr 1
        rw [← Subgroup.coe_mul]
        simp)
  left_inv e := by
    apply Subtype.ext
    dsimp only
    let k := Classical.choose (subgroupInclusionFiber_exists_orbit x₀ hHK e)
    have hk : e.1.out = (k : FundamentalGroup X x₀) •
        (UniversalCover.basepointLift x₀ : UniversalCover x₀) :=
      Classical.choose_spec (subgroupInclusionFiber_exists_orbit x₀ hHK e)
    change Quotient.mk'' (((k⁻¹)⁻¹ : K).1 • (UniversalCover.basepointLift x₀ :
        UniversalCover x₀)) = e.1
    rw [inv_inv, ← hk]
    exact Quotient.out_eq e.1
  right_inv q := by
    refine Quotient.inductionOn' q fun k ↦ ?_
    change QuotientGroup.mk (Classical.choose (subgroupInclusionFiber_exists_orbit x₀ hHK
      ⟨Quotient.mk'' ((k⁻¹ : K).1 • (UniversalCover.basepointLift x₀ : UniversalCover x₀)),
        _⟩))⁻¹ = QuotientGroup.mk k
    let e' : (subgroupInclusionMap x₀ hHK ⁻¹' {SubgroupQuotient.basepoint x₀ K}) :=
      ⟨Quotient.mk'' ((k⁻¹ : K).1 • (UniversalCover.basepointLift x₀ : UniversalCover x₀)), by
        rw [mem_preimage, mem_singleton_iff, subgroupInclusionMap_apply_mk,
          SubgroupQuotient.basepoint_eq_mk, ← UniversalCover.basepointLift_coe]
        exact Quotient.sound' ⟨k⁻¹, rfl⟩⟩
    let c := Classical.choose (subgroupInclusionFiber_exists_orbit x₀ hHK e')
    have hc : e'.1.out = (c : FundamentalGroup X x₀) •
        (UniversalCover.basepointLift x₀ : UniversalCover x₀) :=
      Classical.choose_spec (subgroupInclusionFiber_exists_orbit x₀ hHK e')
    have hrel : (e'.1.out : UniversalCover x₀) ∈
        MulAction.orbit H ((k⁻¹ : K).1 • (UniversalCover.basepointLift x₀ : UniversalCover x₀))
          := by
      rw [← MulAction.orbitRel_apply, ← Quotient.eq'']
      exact Quotient.out_eq e'.1
    obtain ⟨h, hh⟩ := hrel
    have hch : (c : FundamentalGroup X x₀) = (h : FundamentalGroup X x₀) * (k⁻¹ : K).1 :=
      IsCancelSMul.right_cancel _ _ (UniversalCover.basepointLift x₀ : UniversalCover x₀) <| by
        rw [mul_smul, ← hc, ← hh]
        rfl
    apply QuotientGroup.eq.mpr
    change (c⁻¹⁻¹ * k : K) ∈ H.subgroupOf K
    rw [inv_inv, Subgroup.mem_subgroupOf, Subgroup.coe_mul]
    have hck : (c : FundamentalGroup X x₀) * (k : FundamentalGroup X x₀) =
        (h : FundamentalGroup X x₀) := by
      rw [hch, mul_assoc]
      simp
    rw [hck]
    exact h.2

@[simp, grind =]
theorem subgroupInclusionFiberEquivQuotient_symm_apply_mk (x₀ : X)
    {H K : Subgroup (FundamentalGroup X x₀)} (hHK : H ≤ K) (k : K) :
    ((subgroupInclusionFiberEquivQuotient x₀ hHK).symm (QuotientGroup.mk k) :
        SubgroupQuotient x₀ H) =
      Quotient.mk'' ((k⁻¹ : K).1 • (UniversalCover.basepointLift x₀ : UniversalCover x₀)) := by
  rfl

/-- Evaluating `subgroupInclusionFiberEquivQuotient` on `k⁻¹ • basepointLift x₀` yields `[k]`. -/
@[grind =]
theorem subgroupInclusionFiberEquivQuotient_apply_inv_smul (x₀ : X)
    {H K : Subgroup (FundamentalGroup X x₀)} (hHK : H ≤ K) (k : K)
    (hk : Quotient.mk'' ((k⁻¹ : K).1 • (UniversalCover.basepointLift x₀ : UniversalCover x₀)) ∈
      subgroupInclusionMap x₀ hHK ⁻¹' {SubgroupQuotient.basepoint x₀ K}) :
    subgroupInclusionFiberEquivQuotient x₀ hHK ⟨_, hk⟩ = QuotientGroup.mk k := by
  have hsymm : (⟨Quotient.mk'' ((k⁻¹ : K).1 • (UniversalCover.basepointLift x₀ :
      UniversalCover x₀)), hk⟩ :
      subgroupInclusionMap x₀ hHK ⁻¹' {SubgroupQuotient.basepoint x₀ K}) =
      (subgroupInclusionFiberEquivQuotient x₀ hHK).symm (QuotientGroup.mk k) :=
    Subtype.ext (subgroupInclusionFiberEquivQuotient_symm_apply_mk x₀ hHK k).symm
  rw [hsymm, Equiv.apply_symm_apply]

/-- Evaluating `subgroupInclusionFiberEquivQuotient` on `k • basepointLift x₀` yields `[k⁻¹]`. -/
@[grind =]
theorem subgroupInclusionFiberEquivQuotient_apply_smul (x₀ : X)
    {H K : Subgroup (FundamentalGroup X x₀)} (hHK : H ≤ K) (k : K)
    (hk : Quotient.mk'' (k.1 • (UniversalCover.basepointLift x₀ : UniversalCover x₀)) ∈
      subgroupInclusionMap x₀ hHK ⁻¹' {SubgroupQuotient.basepoint x₀ K}) :
    subgroupInclusionFiberEquivQuotient x₀ hHK ⟨_, hk⟩ = QuotientGroup.mk k⁻¹ := by
  have h' : Quotient.mk'' (((k⁻¹)⁻¹ : K).1 • (UniversalCover.basepointLift x₀ :
      UniversalCover x₀)) ∈
      subgroupInclusionMap x₀ hHK ⁻¹' {SubgroupQuotient.basepoint x₀ K} := by
    simpa only [inv_inv] using hk
  simpa only [inv_inv] using subgroupInclusionFiberEquivQuotient_apply_inv_smul x₀ hHK k⁻¹ h'

@[simp, grind =]
theorem subgroupInclusionFiberEquivQuotient_apply_mk (x₀ : X)
    {H K : Subgroup (FundamentalGroup X x₀)} (hHK : H ≤ K) (k : K)
    (hk : Quotient.mk'' (UniversalCover.mk x₀ (k : FundamentalGroup X x₀).toPath) ∈
      subgroupInclusionMap x₀ hHK ⁻¹' {SubgroupQuotient.basepoint x₀ K}) :
    subgroupInclusionFiberEquivQuotient x₀ hHK ⟨_, hk⟩ = QuotientGroup.mk k := by
  have hk' : Quotient.mk'' ((k⁻¹ : K).1 • (UniversalCover.basepointLift x₀ : UniversalCover x₀)) ∈
      subgroupInclusionMap x₀ hHK ⁻¹' {SubgroupQuotient.basepoint x₀ K} := by
    simpa [UniversalCover.basepointLift_coe, UniversalCover.smul_mk] using hk
  have heq : (⟨Quotient.mk'' (UniversalCover.mk x₀ (k : FundamentalGroup X x₀).toPath), hk⟩ :
      subgroupInclusionMap x₀ hHK ⁻¹' {SubgroupQuotient.basepoint x₀ K}) =
      ⟨Quotient.mk'' ((k⁻¹ : K).1 • (UniversalCover.basepointLift x₀ : UniversalCover x₀)),
        hk'⟩ := by
    apply Subtype.ext
    simp [UniversalCover.basepointLift_coe, UniversalCover.smul_mk]
  rw [heq]
  exact subgroupInclusionFiberEquivQuotient_apply_inv_smul x₀ hHK k hk'

section CategoricalMorphism

variable [LocallyPathConnectedSpace X] [TauCeti.SemilocallySimplyConnectedSpace X]

/-- Every inclusion `hHK : H ≤ K` of subgroups of `FundamentalGroup X x₀` induces a covering map
`subgroupInclusionMap x₀ hHK : SubgroupQuotient x₀ H → SubgroupQuotient x₀ K`. -/
theorem isCoveringMap_subgroupInclusionMap (x₀ : X) {H K : Subgroup (FundamentalGroup X x₀)}
    (hHK : H ≤ K) : IsCoveringMap (subgroupInclusionMap x₀ hHK) := by
  have : LocallyPathConnectedSpace (SubgroupQuotient x₀ K) :=
    locallyPathConnectedSpace_subgroupQuotient x₀ K
  exact IsCoveringMap.of_comp_eq
    (isCoveringMap_subgroupQuotientProj x₀ H)
    (isCoveringMap_subgroupQuotientProj x₀ K)
    (subgroupInclusionMap x₀ hHK).continuous
    (subgroupQuotientProj_comp_subgroupInclusionMap x₀ hHK)

/-- **Categorical Morphism from Subgroup Inclusion**: every inclusion `hHK : H ≤ K` of subgroups
of `FundamentalGroup X x₀` induces a canonical morphism
`subgroupCover x₀ H ⟶ subgroupCover x₀ K` in `TauCeti.ConnectedCoveringSpace (TopCat.of X)`. -/
noncomputable def subgroupInclusionCoveringMorphism (x₀ : X)
    {H K : Subgroup (FundamentalGroup X x₀)} (hHK : H ≤ K) :
    subgroupCover x₀ H ⟶ subgroupCover x₀ K :=
  CoveringSpace.FullSubcategory.homMk
    ((TopCat.isoOfHomeo (subgroupCoverTotalSpaceHomeomorph x₀ H)).hom ≫
      TopCat.ofHom (subgroupInclusionMap x₀ hHK) ≫
      (TopCat.isoOfHomeo (subgroupCoverTotalSpaceHomeomorph x₀ K)).inv)
    (by
      ext e
      change (subgroupCover x₀ K).proj
        ((subgroupCoverTotalSpaceHomeomorph x₀ K).symm
          (subgroupInclusionMap x₀ hHK (subgroupCoverTotalSpaceHomeomorph x₀ H e))) =
        (subgroupCover x₀ H).proj e
      rw [← subgroupQuotientProj_subgroupCoverTotalSpaceHomeomorph x₀ K,
        Homeomorph.apply_symm_apply, subgroupQuotientProj_subgroupInclusionMap_apply,
        subgroupQuotientProj_subgroupCoverTotalSpaceHomeomorph])

@[simp, grind =]
theorem subgroupInclusionCoveringMorphism_apply (x₀ : X)
    {H K : Subgroup (FundamentalGroup X x₀)} (hHK : H ≤ K)
    (e : (subgroupCover x₀ H : TopCat)) :
    subgroupCoverTotalSpaceHomeomorph x₀ K
        ((subgroupInclusionCoveringMorphism x₀ hHK).hom.left e) =
      subgroupInclusionMap x₀ hHK (subgroupCoverTotalSpaceHomeomorph x₀ H e) := by
  dsimp [subgroupInclusionCoveringMorphism]
  rw [CoveringSpace.FullSubcategory.homMk_hom_left, TopCat.comp_app, TopCat.comp_app]
  change subgroupCoverTotalSpaceHomeomorph x₀ K
    ((subgroupCoverTotalSpaceHomeomorph x₀ K).symm
      (subgroupInclusionMap x₀ hHK (subgroupCoverTotalSpaceHomeomorph x₀ H e))) = _
  exact (subgroupCoverTotalSpaceHomeomorph x₀ K).apply_symm_apply _

@[simp, grind =]
theorem subgroupInclusionCoveringMorphism_refl (x₀ : X)
    (H : Subgroup (FundamentalGroup X x₀)) :
    subgroupInclusionCoveringMorphism x₀ (le_refl H) = 𝟙 (subgroupCover x₀ H) := by
  ext e
  have h1 := subgroupInclusionCoveringMorphism_apply x₀ (le_refl H) e
  rw [subgroupInclusionMap_refl, ContinuousMap.id_apply] at h1
  exact (subgroupCoverTotalSpaceHomeomorph x₀ H).injective h1

@[simp, grind =]
theorem subgroupInclusionCoveringMorphism_comp (x₀ : X)
    {H K L : Subgroup (FundamentalGroup X x₀)} (hHK : H ≤ K) (hKL : K ≤ L) :
    subgroupInclusionCoveringMorphism x₀ hHK ≫
        subgroupInclusionCoveringMorphism x₀ hKL =
      subgroupInclusionCoveringMorphism x₀ (hHK.trans hKL) := by
  ext e
  have hcomp : ((subgroupInclusionCoveringMorphism x₀ hHK ≫
      subgroupInclusionCoveringMorphism x₀ hKL).hom.left :
        (subgroupCover x₀ H : TopCat) ⟶ (subgroupCover x₀ L : TopCat)) =
      (subgroupInclusionCoveringMorphism x₀ hHK).hom.left ≫
        (subgroupInclusionCoveringMorphism x₀ hKL).hom.left := rfl
  have hL : subgroupCoverTotalSpaceHomeomorph x₀ L
      ((subgroupInclusionCoveringMorphism x₀ hHK ≫
        subgroupInclusionCoveringMorphism x₀ hKL).hom.left e) =
      subgroupCoverTotalSpaceHomeomorph x₀ L
        ((subgroupInclusionCoveringMorphism x₀ (hHK.trans hKL)).hom.left e) := by
    rw [hcomp, TopCat.comp_app, subgroupInclusionCoveringMorphism_apply,
      subgroupInclusionCoveringMorphism_apply, subgroupInclusionCoveringMorphism_apply,
      ← subgroupInclusionMap_comp x₀ hHK hKL, ContinuousMap.comp_apply]
  exact (subgroupCoverTotalSpaceHomeomorph x₀ L).injective hL

private theorem subgroupInclusionCoveringMorphism_isIso_of_eq (x₀ : X)
    {H K : Subgroup (FundamentalGroup X x₀)} (hHK : H = K) :
    IsIso (subgroupInclusionCoveringMorphism x₀ hHK.le) := by
  subst hHK
  rw [subgroupInclusionCoveringMorphism_refl]
  infer_instance

/-- The covering morphism induced by `hHK : H ≤ K` is a categorical isomorphism in
`ConnectedCoveringSpace (TopCat.of X)` if and only if `H = K`. -/
theorem isIso_subgroupInclusionCoveringMorphism_iff (x₀ : X)
    {H K : Subgroup (FundamentalGroup X x₀)} (hHK : H ≤ K) :
    IsIso (subgroupInclusionCoveringMorphism x₀ hHK) ↔ H = K := by
  refine ⟨fun hiso ↦ le_antisymm hHK fun k hk ↦ ?_,
    fun h ↦ subgroupInclusionCoveringMorphism_isIso_of_eq x₀ h⟩
  have hhomeo : IsHomeomorph (subgroupInclusionCoveringMorphism x₀ hHK).hom.left :=
    (TauCeti.Over.isIso_iff_isHomeomorph_hom_left
      (subgroupInclusionCoveringMorphism x₀ hHK)).1 hiso
  have hinj : Function.Injective (subgroupInclusionMap x₀ hHK) := by
    intro a b hab
    let ea := (subgroupCoverTotalSpaceHomeomorph x₀ H).symm a
    let eb := (subgroupCoverTotalSpaceHomeomorph x₀ H).symm b
    have hcomp : (subgroupInclusionCoveringMorphism x₀ hHK).hom.left ea =
        (subgroupInclusionCoveringMorphism x₀ hHK).hom.left eb := by
      apply (subgroupCoverTotalSpaceHomeomorph x₀ K).injective
      rw [subgroupInclusionCoveringMorphism_apply, subgroupInclusionCoveringMorphism_apply]
      simpa [ea, eb] using hab
    have hinv := congrArg (subgroupCoverTotalSpaceHomeomorph x₀ H) (hhomeo.injective hcomp)
    simpa [ea, eb] using hinv
  let u₀ : UniversalCover x₀ := UniversalCover.basepointLift x₀
  have hmk : subgroupInclusionMap x₀ hHK (Quotient.mk'' (k • u₀)) =
      subgroupInclusionMap x₀ hHK (Quotient.mk'' u₀) := by
    rw [subgroupInclusionMap_apply_mk, subgroupInclusionMap_apply_mk, Quotient.eq'']
    exact ⟨⟨k, hk⟩, rfl⟩
  have heq : (Quotient.mk'' (k • u₀) : SubgroupQuotient x₀ H) = Quotient.mk'' u₀ := hinj hmk
  rw [Quotient.eq''] at heq
  obtain ⟨⟨h, hh⟩, heq'⟩ := heq
  have hkh : k = h := IsCancelSMul.right_cancel k h u₀ heq'.symm
  exact hkh ▸ hh

/-- Every fiber of the covering map `subgroupInclusionMap x₀ hHK` has cardinality equal to the
relative index `H.relIndex K`. -/
theorem natCard_fiber_subgroupInclusionMap (x₀ : X)
    {H K : Subgroup (FundamentalGroup X x₀)} (hHK : H ≤ K) (y : SubgroupQuotient x₀ K) :
    Nat.card (subgroupInclusionMap x₀ hHK ⁻¹' {y}) = H.relIndex K := by
  let _ : PreconnectedSpace (SubgroupQuotient x₀ K) :=
    (subgroupQuotient_connectedSpace x₀ K).toPreconnectedSpace
  have hcov := isCoveringMap_subgroupInclusionMap x₀ hHK
  obtain ⟨e⟩ := IsCoveringMap.nonempty_fiber_equiv hcov y (SubgroupQuotient.basepoint x₀ K)
  rw [Nat.card_congr (e.trans (subgroupInclusionFiberEquivQuotient x₀ hHK)),
    ← Subgroup.index_eq_card]
  simpa [Subgroup.relIndex_self] using
    Subgroup.relIndex_subgroupOf (H := H) (K := K) (L := K) le_rfl

/-- **Intermediate Double Cover from Relative Index 2**: whenever `H ≤ K` has relative index
`H.relIndex K = 2`, the covering map `subgroupInclusionMap x₀ hHK` is an `IsDoubleCover`. -/
theorem isDoubleCover_subgroupInclusionMap_of_relIndex_eq_two (x₀ : X)
    {H K : Subgroup (FundamentalGroup X x₀)} (hHK : H ≤ K) (hidx : H.relIndex K = 2) :
    IsDoubleCover (subgroupInclusionMap x₀ hHK) := by
  let _ : PreconnectedSpace (SubgroupQuotient x₀ K) :=
    (subgroupQuotient_connectedSpace x₀ K).toPreconnectedSpace
  refine IsDoubleCover.of_natCard_fiber_eq_two (isCoveringMap_subgroupInclusionMap x₀ hHK)
    (x₀ := SubgroupQuotient.basepoint x₀ K) ?_
  rw [natCard_fiber_subgroupInclusionMap x₀ hHK, hidx]

/-- Characterization of double covers among intermediate subgroup-quotient covering maps:
`subgroupInclusionMap x₀ hHK` is an `IsDoubleCover` if and only if `H.relIndex K = 2`. -/
theorem isDoubleCover_subgroupInclusionMap_iff (x₀ : X)
    {H K : Subgroup (FundamentalGroup X x₀)} (hHK : H ≤ K) :
    IsDoubleCover (subgroupInclusionMap x₀ hHK) ↔ H.relIndex K = 2 := by
  constructor
  · intro hp
    rw [← natCard_fiber_subgroupInclusionMap x₀ hHK (SubgroupQuotient.basepoint x₀ K)]
    exact hp.natCard_fiber (SubgroupQuotient.basepoint x₀ K)
  · exact isDoubleCover_subgroupInclusionMap_of_relIndex_eq_two x₀ hHK

end CategoricalMorphism

end SubgroupInclusionMorphism

/-! ### 6. Non-Vacuity and Nontrivial Witnesses -/

section Witnesses

private theorem locallyPathConnectedSpace_unitAddCircle :
    LocallyPathConnectedSpace (AddCircle (1 : ℝ)) :=
  (AddCircle.isCoveringMap_coe (1 : ℝ)).isQuotientMap QuotientAddGroup.mk_surjective
    |>.locallyPathConnectedSpace

private theorem semilocallySimplyConnectedSpace_unitAddCircle :
    TauCeti.SemilocallySimplyConnectedSpace (AddCircle (1 : ℝ)) :=
  TauCeti.SemilocallySimplyConnectedSpace.of_isCoveringMap (AddCircle.isCoveringMap_coe (1 : ℝ))
    QuotientAddGroup.mk_surjective

/-- The subgroup of `FundamentalGroup (AddCircle (1 : ℝ)) 0` corresponding to `mℤ ≤ ℤ` under
`AddCircle.fundamentalGroupMulEquivZero (1 : ℝ) one_ne_zero`. -/
noncomputable def unitAddCircleZMultiplesSubgroup (m : ℤ) :
    Subgroup (FundamentalGroup (AddCircle (1 : ℝ)) 0) :=
  (AddSubgroup.zmultiples m).toSubgroup.comap
    (AddCircle.fundamentalGroupMulEquivZero (p := (1 : ℝ)) one_ne_zero).toMonoidHom

/-- The subgroup `unitAddCircleZMultiplesSubgroup m` has index `m.natAbs`. -/
theorem unitAddCircleZMultiplesSubgroup_index (m : ℤ) :
    (unitAddCircleZMultiplesSubgroup m).index = m.natAbs := by
  dsimp only [unitAddCircleZMultiplesSubgroup]
  have hsurj : Function.Surjective
      (AddCircle.fundamentalGroupMulEquivZero (p := (1 : ℝ)) one_ne_zero).toMonoidHom :=
    (AddCircle.fundamentalGroupMulEquivZero (p := (1 : ℝ)) one_ne_zero).surjective
  have hidx := Subgroup.index_comap_of_surjective (AddSubgroup.zmultiples m).toSubgroup hsurj
  rw [AddSubgroup.index_toSubgroup, Int.index_zmultiples] at hidx
  exact hidx

/-- Concrete index-2 subgroup quotient double-cover witness on `AddCircle (1 : ℝ)`: the subgroup
corresponding to `2ℤ ≤ ℤ ≃* π₁(AddCircle 1, 0)` has index `2`, so its `SubgroupQuotient`
projection is an `IsDoubleCover`. -/
theorem addCircle_indexTwoSubgroupQuotient_isDoubleCover :
    IsDoubleCover (subgroupQuotientProj (0 : AddCircle (1 : ℝ))
      (unitAddCircleZMultiplesSubgroup 2)) := by
  let _ : LocallyPathConnectedSpace (AddCircle (1 : ℝ)) := locallyPathConnectedSpace_unitAddCircle
  let _ : TauCeti.SemilocallySimplyConnectedSpace (AddCircle (1 : ℝ)) :=
    semilocallySimplyConnectedSpace_unitAddCircle
  exact subgroupQuotient_indexTwo_isDoubleCover 0 (unitAddCircleZMultiplesSubgroup 2)
    (unitAddCircleZMultiplesSubgroup_index 2)

/-- Concrete intermediate double-cover witness on `AddCircle (1 : ℝ)`: the subgroup `4ℤ` inside
`2ℤ` has relative index `2`, so `subgroupInclusionMap 0 (h42 : 4ℤ ≤ 2ℤ)` is a nontrivial
double cover between the 4-fold and 2-fold coverings of the circle. -/
theorem addCircle_fourCover_to_doubleCover_isDoubleCover :
    ∃ (H K : Subgroup (FundamentalGroup (AddCircle (1 : ℝ)) 0)) (hHK : H ≤ K),
      H ≠ K ∧ IsDoubleCover (subgroupInclusionMap (0 : AddCircle (1 : ℝ)) hHK) := by
  let _ : LocallyPathConnectedSpace (AddCircle (1 : ℝ)) := locallyPathConnectedSpace_unitAddCircle
  let _ : TauCeti.SemilocallySimplyConnectedSpace (AddCircle (1 : ℝ)) :=
    semilocallySimplyConnectedSpace_unitAddCircle
  let H := unitAddCircleZMultiplesSubgroup 4
  let K := unitAddCircleZMultiplesSubgroup 2
  have hHK : H ≤ K := by
    intro g hg
    obtain ⟨k, hk⟩ := hg
    refine ⟨2 * k, ?_⟩
    change (2 * k) • (2 : ℤ) =
      (AddCircle.fundamentalGroupMulEquivZero (1 : ℝ) one_ne_zero g).toAdd
    have hk' : k • (4 : ℤ) =
        (AddCircle.fundamentalGroupMulEquivZero (1 : ℝ) one_ne_zero g).toAdd := hk
    rw [← hk']
    change (2 * k) * 2 = k * 4
    ring
  have hidx : H.relIndex K = 2 := by
    have hmul := Subgroup.relIndex_mul_index hHK
    have hH : H.index = 4 := unitAddCircleZMultiplesSubgroup_index 4
    have hK : K.index = 2 := unitAddCircleZMultiplesSubgroup_index 2
    rw [hH, hK] at hmul
    omega
  have hne : H ≠ K := by
    intro heq
    have hidxEq := congrArg Subgroup.index heq
    rw [unitAddCircleZMultiplesSubgroup_index 4, unitAddCircleZMultiplesSubgroup_index 2] at hidxEq
    omega
  exact ⟨H, K, hHK, hne, isDoubleCover_subgroupInclusionMap_of_relIndex_eq_two 0 hHK hidx⟩

/-- Concrete connected double-cover object for `z ↦ (2 : ℕ) • z` on `AddCircle (1 : ℝ)` in
`TauCeti.ConnectedCoveringSpace (TopCat.of (AddCircle 1))`. -/
@[expose]
noncomputable def addCircleDoubleCoverConnected :
    ConnectedCoveringSpace (TopCat.of (AddCircle (1 : ℝ))) :=
  ConnectedCoveringSpace.mk
    (TopCat.ofHom ⟨fun z : AddCircle (1 : ℝ) ↦ (2 : ℕ) • z, continuous_nsmul 2⟩)
    AddCircle.isDoubleCover_two_nsmul.isCoveringMap

/-- Underlying total-space identification for `addCircleDoubleCoverConnected`. -/
theorem addCircleDoubleCoverConnected_coe :
    (addCircleDoubleCoverConnected : TopCat) = TopCat.of (AddCircle (1 : ℝ)) := by
  rfl

/-- Projection morphism formula for `addCircleDoubleCoverConnected`. -/
theorem addCircleDoubleCoverConnected_proj :
    addCircleDoubleCoverConnected.proj =
      TopCat.ofHom ⟨fun z : AddCircle (1 : ℝ) ↦ (2 : ℕ) • z, continuous_nsmul 2⟩ := by
  rfl

/-- Pointwise evaluation of the projection map of `addCircleDoubleCoverConnected`. -/
@[simp, grind =]
theorem addCircleDoubleCoverConnected_proj_apply (z : (addCircleDoubleCoverConnected : TopCat)) :
    addCircleDoubleCoverConnected.proj z =
      (2 : ℕ) • (eqToHom addCircleDoubleCoverConnected_coe z) := by
  rfl

/-- `addCircleDoubleCoverConnected.proj` is an `IsDoubleCover`. -/
theorem isDoubleCover_addCircleDoubleCoverConnected :
    IsDoubleCover ⇑addCircleDoubleCoverConnected.proj :=
  AddCircle.isDoubleCover_two_nsmul

/-- Concrete pullback double-cover witness: pulling back the double cover `z ↦ (2 : ℕ) • z` on
`AddCircle (1 : ℝ)` along the negation homeomorphism `Homeomorph.neg` yields a nontrivial
`IsDoubleCover` in `ConnectedCoveringSpace (TopCat.of (AddCircle 1))`. -/
theorem addCircle_antipodalPullback_isDoubleCover :
    IsDoubleCover ⇑((ConnectedCoveringSpace.pullback
      (X := TopCat.of (AddCircle (1 : ℝ))) (Y := TopCat.of (AddCircle (1 : ℝ)))
      (Homeomorph.neg (AddCircle (1 : ℝ)))).obj
      addCircleDoubleCoverConnected).proj :=
  pullbackCover_isDoubleCover isDoubleCover_addCircleDoubleCoverConnected

end Witnesses

end PaperLib.AlgebraicTopology.FundamentalGroup.CoverClassification
