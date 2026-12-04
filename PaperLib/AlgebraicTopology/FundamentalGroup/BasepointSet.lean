/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
public import TauCeti.AlgebraicTopology.FundamentalGroupoid.BasepointSet
public import TauCeti.CategoryTheory.Groupoid.SingleObj
public import TauCeti.CategoryTheory.InducedCategory

import TauCeti.AlgebraicTopology.FundamentalGroupoid.Pushout

/-!
# Representative Basepoint Sets, Retractions, Homotopy Invariance, and Products for `Π₁(X, S)`

For `S : Set X`, `TauCeti.FundamentalGroupoidOn S` is the full subgroupoid `Π₁(X, S)` of
`FundamentalGroupoid X` on `S` (R. Brown, *Topology and Groupoids*, §§6.4–6.7): we develop
`PaperLib.FundamentalGroupoid.MeetsPathComponents`,
`PaperLib.FundamentalGroupoid.MeetsPathComponentsIn`, subset monotonicity, vertex groups,
`{x₀}`/`Set.univ`/`∅` specializations, equivalence criteria, retractions, relative homotopy
invariance, and products `Π₁(X, S) × Π₁(Y, T) ≅ Π₁(X × Y, S ×ˢ T)`.

All results are proved unconditionally under standard Lean axioms.

## Main definitions

- `PaperLib.FundamentalGroupoid.MeetsPathComponents`,
  `PaperLib.FundamentalGroupoid.MeetsPathComponentsIn`: representative basepoint-set predicates
  for a space and for a subspace.
- `PaperLib.FundamentalGroupoidOn.inclusion`,
  `PaperLib.FundamentalGroupoidOn.fullyFaithfulInclusion`: full and faithful inclusion functor
  `Π₁(X, S₁) ⥤ Π₁(X, S₂)` for `S₁ ⊆ S₂`.
- `PaperLib.FundamentalGroupoidOn.endMulEquivFundamentalGroup`: vertex-group isomorphism
  `End s ≃* FundamentalGroup X s.1`.
- `PaperLib.FundamentalGroupoidOn.fromSingleObj`, `PaperLib.FundamentalGroupoidOn.toSingleObj`,
  `PaperLib.FundamentalGroupoidOn.singletonEquiv`, `PaperLib.FundamentalGroupoidOn.singletonIso`,
  `PaperLib.FundamentalGroupoidOn.fromFundamentalGroupoid`,
  `PaperLib.FundamentalGroupoidOn.univIso`,
  `PaperLib.FundamentalGroupoidOn.emptyToGrpd`, `PaperLib.FundamentalGroupoidOn.isInitialEmpty`:
  specializations at `{x₀}`, `Set.univ`, and `∅`.
- `PaperLib.FundamentalGroupoidOn.fullyFaithfulIncl`,
  `PaperLib.FundamentalGroupoidOn.retraction`,
  `PaperLib.FundamentalGroupoidOn.retractionCompInclNatIso`: full faithfulness of `incl` and
  deformation retraction functors onto `Π₁(X, S)`.
- `PaperLib.FundamentalGroupoidOn.homotopicMapsNatIso`,
  `PaperLib.FundamentalGroupoidOn.equivOfHomotopy`,
  `PaperLib.FundamentalGroupoidOn.isoOfHomotopyRel`: free homotopy natural isomorphisms and
  pair homotopy equivalences / strict `Grpd` isomorphisms.
- `PaperLib.FundamentalGroupoidOn.prodToProdOn`, `PaperLib.FundamentalGroupoidOn.prodOnToProd`,
  `PaperLib.FundamentalGroupoidOn.prodEquiv`, `PaperLib.FundamentalGroupoidOn.prodIso`:
  product functors, equivalence, and strict `Grpd` isomorphism
  `Π₁(X, S) × Π₁(Y, T) ≅ Π₁(X × Y, S ×ˢ T)`.

## Main results

- `PaperLib.FundamentalGroupoid.meetsPathComponents_iff`,
  `PaperLib.FundamentalGroupoid.meetsPathComponents_iff_surjective_zerothHomotopy`,
  `PaperLib.FundamentalGroupoid.meetsPathComponentsIn_iff`,
  `PaperLib.FundamentalGroupoid.meetsPathComponentsIn_univ`,
  `PaperLib.FundamentalGroupoid.meetsPathComponentsIn_iff_preimage`,
  `PaperLib.FundamentalGroupoid.MeetsPathComponents.mono`,
  `PaperLib.FundamentalGroupoid.MeetsPathComponentsIn.mono_basepoints`,
  `PaperLib.FundamentalGroupoid.MeetsPathComponents.image_of_surjective`,
  `PaperLib.FundamentalGroupoid.MeetsPathComponents.image_of_homotopy_right_inv`,
  `PaperLib.FundamentalGroupoid.MeetsPathComponents.image_of_homotopyEquiv`,
  `PaperLib.FundamentalGroupoid.isPushout_fundamentalGroupoidOn_of_meetsPathComponentsIn`:
  characterizations, functorial transport, and two-set Seifert–van Kampen pushout.
- `PaperLib.FundamentalGroupoidOn.inclusion_eq_map_id`,
  `PaperLib.FundamentalGroupoidOn.inclusion_refl`,
  `PaperLib.FundamentalGroupoidOn.inclusion_comp_inclusion`,
  `PaperLib.FundamentalGroupoidOn.inclusion_comp_incl`,
  `PaperLib.FundamentalGroupoidOn.inclusion_comp_map`,
  `PaperLib.FundamentalGroupoidOn.endMulEquivFundamentalGroup_map`,
  `PaperLib.FundamentalGroupoidOn.endMulEquivFundamentalGroup_map_eq_mapOfEq`,
  `PaperLib.FundamentalGroupoidOn.endMulEquivFundamentalGroup_conj`,
  `PaperLib.FundamentalGroupoidOn.endMulEquivFundamentalGroup_conj_mk`:
  subset inclusion laws and vertex-group transport.
- `PaperLib.FundamentalGroupoidOn.fromSingleObj_comp_toSingleObj`,
  `PaperLib.FundamentalGroupoidOn.toSingleObj_comp_fromSingleObj`,
  `PaperLib.FundamentalGroupoidOn.fromSingleObj_comp_incl`: strict inverse and compatibility laws
  for `{x₀}`.
- `PaperLib.FundamentalGroupoidOn.isEquivalence_incl_iff`,
  `PaperLib.FundamentalGroupoidOn.isEquivalence_inclusion_iff`,
  `PaperLib.FundamentalGroupoidOn.incl_comp_retraction`,
  `PaperLib.FundamentalGroupoidOn.exists_retraction_iff_meetsPathComponents`,
  `PaperLib.FundamentalGroupoid.meetsPathComponents_singleton_zero_real`,
  `PaperLib.FundamentalGroupoid.not_meetsPathComponents_empty_real`,
  `PaperLib.FundamentalGroupoid.meetsPathComponents_one_neg_one_realNeZero`,
  `PaperLib.FundamentalGroupoid.not_meetsPathComponents_singleton_one_realNeZero`:
  equivalence and retraction criteria with concrete `ℝ` and `ℝ \ {0}` witnesses.
- `PaperLib.FundamentalGroupoidOn.whiskerRight_homotopicMapsNatIso_incl_hom`,
  `PaperLib.FundamentalGroupoidOn.isoWhiskerRight_homotopicMapsNatIso_incl`,
  `PaperLib.FundamentalGroupoidOn.eq_on_basepoints_of_homotopyRel`,
  `PaperLib.FundamentalGroupoidOn.map_eq_of_homotopyRel`:
  whiskering, basepoint agreement, and strict relative homotopy invariance.
- `PaperLib.FundamentalGroupoidOn.prodToProdOn_comp_prodOnToProd`,
  `PaperLib.FundamentalGroupoidOn.prodToProdOn_comp_incl`,
  `PaperLib.FundamentalGroupoidOn.prodOnToProd_comp_prodToProdOn`,
  `PaperLib.FundamentalGroupoidOn.prodOnToProd_comp_incl`:
  strict inverse and inclusion compatibility for product groupoids.

## References

* R. Brown, *Topology and Groupoids*, 3rd ed. (2006), Sections 6.4–6.7.
* [A. Hatcher, *Algebraic topology*][hatcher02] (2002), Cambridge: Cambridge University Press,
  Ch. 1, §§1.1–1.2, ISBN 0-521-79540-0, Zbl 1044.55001.

## Tags

fundamental groupoid, basepoint set, Seifert–van Kampen, deformation retraction,
homotopy invariance, product groupoid
-/

public section

noncomputable section

open CategoryTheory Set
open scoped ContinuousMap unitInterval

universe u v

namespace PaperLib

namespace FundamentalGroupoid

/-! ### 1. Representative basepoint sets -/

section RepresentativeBasepoints
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A subset `S : Set X` *meets every path component* of `X` if every point of `X` can be joined by
a continuous path in `X` to some basepoint in `S`. -/
def MeetsPathComponents (S : Set X) : Prop := ∀ x : X, ∃ s ∈ S, Joined x s

/-- Pointwise characterization of `PaperLib.FundamentalGroupoid.MeetsPathComponents`. -/
@[grind =]
theorem meetsPathComponents_iff {S : Set X} :
    MeetsPathComponents S ↔ ∀ x : X, ∃ s ∈ S, Joined x s := Iff.rfl

/-- A subset `S : Set X` *meets every path component of `A`* if every point `x ∈ A` can be joined
inside `A` to some basepoint in `S` (which necessarily also lies in `A`). -/
def MeetsPathComponentsIn (S A : Set X) : Prop := ∀ x ∈ A, ∃ s ∈ S, JoinedIn A x s

/-- Pointwise characterization of `PaperLib.FundamentalGroupoid.MeetsPathComponentsIn`. -/
@[grind =]
theorem meetsPathComponentsIn_iff {S A : Set X} :
    MeetsPathComponentsIn S A ↔ ∀ x ∈ A, ∃ s ∈ S, JoinedIn A x s := Iff.rfl

/-- Meeting every path component of `Set.univ` is equivalent to `MeetsPathComponents`. -/
@[simp, grind =]
theorem meetsPathComponentsIn_univ {S : Set X} :
    MeetsPathComponentsIn S univ ↔ MeetsPathComponents S := by
  simp [meetsPathComponentsIn_iff, meetsPathComponents_iff]

/-- A subset `S` meets every path component of `A ⊆ X` if and only if its preimage `S ∩ A` in the
subspace `↥A` meets every path component of `↥A`. -/
theorem meetsPathComponentsIn_iff_preimage {S A : Set X} :
    MeetsPathComponentsIn S A ↔ MeetsPathComponents (Subtype.val ⁻¹' S : Set A) := by
  refine ⟨fun h ⟨x, hx⟩ ↦ ?_, fun h x hx ↦ ?_⟩
  · obtain ⟨s, hs, hxs⟩ := h x hx
    exact ⟨⟨s, hxs.target_mem⟩, hs, hxs.joined_subtype⟩
  · obtain ⟨⟨s, hsA⟩, hs, hxs⟩ := h ⟨x, hx⟩
    exact ⟨s, hs, (joinedIn_iff_joined hx hsA).mpr hxs⟩

/-- `MeetsPathComponents` is monotone under enlarging the basepoint set. -/
theorem MeetsPathComponents.mono {S₁ S₂ : Set X} (hS : MeetsPathComponents S₁) (h : S₁ ⊆ S₂) :
    MeetsPathComponents S₂ := fun x ↦ let ⟨s, hs, hxs⟩ := hS x; ⟨s, h hs, hxs⟩

/-- `MeetsPathComponentsIn` is monotone in the basepoint set. -/
theorem MeetsPathComponentsIn.mono_basepoints {S₁ S₂ A : Set X}
    (hS : MeetsPathComponentsIn S₁ A) (h : S₁ ⊆ S₂) : MeetsPathComponentsIn S₂ A :=
  fun x hx ↦ let ⟨s, hs, hxs⟩ := hS x hx; ⟨s, h hs, hxs⟩

/-- A subset `S : Set X` meets every path component of `X` if and only if the restriction of the
path-component projection `ZerothHomotopy.mk` to `S` is surjective. -/
theorem meetsPathComponents_iff_surjective_zerothHomotopy {S : Set X} :
    MeetsPathComponents S ↔ Function.Surjective (fun s : S ↦ ZerothHomotopy.mk (s : X)) := by
  refine ⟨fun h c ↦ ?_, fun h x ↦ ?_⟩
  · induction c using ZerothHomotopy.rec with
    | mk x => obtain ⟨s, hs, hxs⟩ := h x; exact ⟨⟨s, hs⟩, Quotient.sound hxs.symm⟩
  · obtain ⟨⟨s, hs⟩, hxs⟩ := h (ZerothHomotopy.mk x)
    exact ⟨s, hs, (Quotient.exact hxs).symm⟩

/-- The image of a representative basepoint set under a continuous surjection is a representative
basepoint set of the target space. -/
theorem MeetsPathComponents.image_of_surjective {S : Set X} (hS : MeetsPathComponents S)
    {f : X → Y} (hf : Continuous f) (hsurj : Function.Surjective f) :
    MeetsPathComponents (f '' S) := fun y ↦ by
  obtain ⟨x, rfl⟩ := hsurj y
  obtain ⟨s, hs, hxs⟩ := hS x
  exact ⟨f s, mem_image_of_mem f hs, hxs.map hf⟩

/-- If `f : C(X, Y)` admits a homotopy right inverse `g : C(Y, X)` and `S` meets every path
component of `X`, then `f '' S` meets every path component of `Y`. -/
theorem MeetsPathComponents.image_of_homotopy_right_inv {S : Set X} (hS : MeetsPathComponents S)
    {f : C(X, Y)} {g : C(Y, X)} (H : (f.comp g).Homotopy (.id Y)) :
    MeetsPathComponents (f '' S) := fun y ↦ by
  obtain ⟨s, hs, hgs⟩ := hS (g y)
  have hy : Joined (f (g y)) y := ⟨H.evalAt y⟩
  exact ⟨f s, mem_image_of_mem f hs, hy.symm.trans (hgs.map f.continuous)⟩

/-- The image of a representative basepoint set under a homotopy equivalence `X ≃ₕ Y` meets every
path component of `Y`. -/
theorem MeetsPathComponents.image_of_homotopyEquiv {S : Set X} (hS : MeetsPathComponents S)
    (e : X ≃ₕ Y) : MeetsPathComponents (e '' S) :=
  hS.image_of_homotopy_right_inv e.right_inv.some

end RepresentativeBasepoints

section PushoutBridge
open TauCeti (FundamentalGroupoidOn isPushout_fundamentalGroupoidOn)
variable {X : Type u} [TopologicalSpace X] {A B S : Set X}

/-- **Two-set Seifert–van Kampen theorem on a representative basepoint set.** If the interiors of
`A` and `B` cover `X` and `S` meets every path component of `A`, of `B`, and of `A ∩ B`
(`MeetsPathComponentsIn`), then the induced square of fundamental groupoids on `S` is a pushout in
`Grpd`. -/
theorem isPushout_fundamentalGroupoidOn_of_meetsPathComponentsIn
    (hSA : MeetsPathComponentsIn S A) (hSB : MeetsPathComponentsIn S B)
    (hSAB : MeetsPathComponentsIn S (A ∩ B)) (hCover : interior A ∪ interior B = univ) :
    IsPushout (C := Grpd.{u, u})
      (Z := Grpd.of (FundamentalGroupoidOn (Subtype.val ⁻¹' S : Set ↥(A ∩ B))))
      (X := Grpd.of (FundamentalGroupoidOn (Subtype.val ⁻¹' S : Set A)))
      (Y := Grpd.of (FundamentalGroupoidOn (Subtype.val ⁻¹' S : Set B)))
      (P := Grpd.of (FundamentalGroupoidOn S))
      (FundamentalGroupoidOn.map (ContinuousMap.inclusion inter_subset_left) fun _ h ↦ h)
      (FundamentalGroupoidOn.map (ContinuousMap.inclusion inter_subset_right) fun _ h ↦ h)
      (FundamentalGroupoidOn.map (ContinuousMap.subtypeVal A) fun _ h ↦ h)
      (FundamentalGroupoidOn.map (ContinuousMap.subtypeVal B) fun _ h ↦ h) :=
  isPushout_fundamentalGroupoidOn hSA hSB hSAB hCover

end PushoutBridge

end FundamentalGroupoid

namespace FundamentalGroupoidOn
open TauCeti.FundamentalGroupoidOn (incl map map_id map_comp map_map_hom)

/-! ### 2. Basepoint-set monotonicity and vertex groups -/

section Inclusion
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- The full and faithful inclusion functor `Π₁(X, S₁) ⥤ Π₁(X, S₂)` induced by `h : S₁ ⊆ S₂`. -/
@[expose]
def inclusion {S₁ S₂ : Set X} (h : S₁ ⊆ S₂) :
    TauCeti.FundamentalGroupoidOn S₁ ⥤ TauCeti.FundamentalGroupoidOn S₂ where
  obj s := ⟨s.1, h s.2⟩
  map g := InducedCategory.homMk g.hom
  map_id _ := rfl
  map_comp _ _ := rfl

/-- On objects, `inclusion h` acts as the subtype inclusion `S₁ ↪ S₂`. -/
@[simp, grind =]
theorem inclusion_obj {S₁ S₂ : Set X} (h : S₁ ⊆ S₂) (s : TauCeti.FundamentalGroupoidOn S₁) :
    (inclusion h).obj s = ⟨s.1, h s.2⟩ := rfl

/-- On morphisms, `inclusion h` preserves the underlying path homotopy class. -/
@[simp, grind =]
theorem inclusion_map_hom {S₁ S₂ : Set X} (h : S₁ ⊆ S₂)
    {s t : TauCeti.FundamentalGroupoidOn S₁} (g : s ⟶ t) : ((inclusion h).map g).hom = g.hom :=
  rfl

/-- `inclusion h` agrees with the functor `map (.id X)` induced by the identity continuous map. -/
theorem inclusion_eq_map_id {S₁ S₂ : Set X} (h : S₁ ⊆ S₂) :
    inclusion h = map (ContinuousMap.id X) (fun _ hx ↦ h hx) := by
  refine CategoryTheory.Functor.hext (fun _ ↦ rfl) fun _ _ g ↦ heq_of_eq ?_
  ext
  change g.hom = (_root_.FundamentalGroupoid.map (ContinuousMap.id X)).map g.hom
  obtain ⟨g'⟩ := g; induction g' using Path.Homotopic.Quotient.ind; rfl

/-- Basepoint-set inclusion along `Subset.rfl` is the identity functor. -/
@[simp]
theorem inclusion_refl (S : Set X) : inclusion (Subset.rfl : S ⊆ S) = 𝟭 _ := rfl

/-- Basepoint-set inclusions compose strictly. -/
@[simp]
theorem inclusion_comp_inclusion {S₁ S₂ S₃ : Set X} (h₁₂ : S₁ ⊆ S₂) (h₂₃ : S₂ ⊆ S₃) :
    inclusion h₁₂ ⋙ inclusion h₂₃ = inclusion (h₁₂.trans h₂₃) := rfl

/-- Composing a basepoint-set inclusion with `incl` gives `incl`. -/
@[simp]
theorem inclusion_comp_incl {S₁ S₂ : Set X} (h : S₁ ⊆ S₂) :
    inclusion h ⋙ incl S₂ = incl S₁ := rfl

/-- Basepoint-set inclusions commute strictly with `TauCeti.FundamentalGroupoidOn.map`. -/
theorem inclusion_comp_map {S₁ S₂ : Set X} {T₁ T₂ : Set Y} (f : C(X, Y))
    (hS : S₁ ⊆ S₂) (hT : T₁ ⊆ T₂) (hf₁ : MapsTo f S₁ T₁) (hf₂ : MapsTo f S₂ T₂) :
    inclusion hS ⋙ map f hf₂ = map f hf₁ ⋙ inclusion hT := rfl

/-- The inclusion functor `Π₁(X, S₁) ⥤ Π₁(X, S₂)` for `h : S₁ ⊆ S₂` is fully faithful. -/
def fullyFaithfulInclusion {S₁ S₂ : Set X} (h : S₁ ⊆ S₂) :
    (inclusion h).FullyFaithful where preimage f := InducedCategory.homMk f.hom

/-- `PaperLib.FundamentalGroupoidOn.inclusion h` is full. -/
instance instFullInclusion {S₁ S₂ : Set X} (h : S₁ ⊆ S₂) : (inclusion h).Full :=
  (fullyFaithfulInclusion h).full

/-- `PaperLib.FundamentalGroupoidOn.inclusion h` is faithful. -/
instance instFaithfulInclusion {S₁ S₂ : Set X} (h : S₁ ⊆ S₂) : (inclusion h).Faithful :=
  (fullyFaithfulInclusion h).faithful

end Inclusion

section VertexGroup
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {S : Set X} {T : Set Y}

/-- The canonical multiplicative isomorphism identifying the vertex group `End s` of `Π₁(X, S)` at
`s : S` with the fundamental group `FundamentalGroup X s.1`. -/
@[expose]
def endMulEquivFundamentalGroup (s : TauCeti.FundamentalGroupoidOn S) :
    End s ≃* FundamentalGroup X s.1 := InducedCategory.endEquiv

/-- Evaluation formula for `endMulEquivFundamentalGroup s` on an endomorphism `g : End s`. -/
@[simp, grind =]
theorem endMulEquivFundamentalGroup_apply (s : TauCeti.FundamentalGroupoidOn S) (g : End s) :
    endMulEquivFundamentalGroup s g = .of g.asHom.hom := rfl

/-- Evaluation formula for `(endMulEquivFundamentalGroup s).symm` on `g : FundamentalGroup X s.1`.
-/
@[simp, grind =]
theorem endMulEquivFundamentalGroup_symm_apply (s : TauCeti.FundamentalGroupoidOn S)
    (g : FundamentalGroup X s.1) :
    (endMulEquivFundamentalGroup s).symm g = .of (InducedCategory.homMk g.asHom) := rfl

/-- `endMulEquivFundamentalGroup` intertwines the vertex-group homomorphism induced by
`TauCeti.FundamentalGroupoidOn.map f hf` with `FundamentalGroup.map f s.1`. -/
theorem endMulEquivFundamentalGroup_map (f : C(X, Y)) (hf : MapsTo f S T)
    (s : TauCeti.FundamentalGroupoidOn S) (g : End s) :
    endMulEquivFundamentalGroup ((map f hf).obj s) ((map f hf).mapEnd s g) =
      FundamentalGroup.map f s.1 (endMulEquivFundamentalGroup s g) := rfl

/-- `endMulEquivFundamentalGroup` intertwines vertex-group transport along an object equality
`(map f hf).obj s = t` with `FundamentalGroup.mapOfEq`. -/
theorem endMulEquivFundamentalGroup_map_eq_mapOfEq (f : C(X, Y)) (hf : MapsTo f S T)
    (s : TauCeti.FundamentalGroupoidOn S) {t : TauCeti.FundamentalGroupoidOn T}
    (hst : (map f hf).obj s = t) (g : End s) :
    endMulEquivFundamentalGroup t ((eqToIso hst).conj ((map f hf).mapEnd s g)) =
      FundamentalGroup.mapOfEq f (show f s.1 = t.1 from congrArg Subtype.val hst)
        (endMulEquivFundamentalGroup s g) := by
  subst hst; ext
  change ((eqToIso rfl).conj ((map f hf).mapEnd s g)).asHom.hom =
    ((FundamentalGroup.mapOfEq f rfl) (.of g.asHom.hom)).asHom
  rw [eqToIso_refl, Iso.refl_conj, FundamentalGroup.mapOfEq_apply]
  exact (Path.Homotopic.Quotient.cast_rfl_rfl _).symm

/-- `endMulEquivFundamentalGroup` intertwines conjugation along any morphism `p : s ⟶ t` in
`Π₁(X, S)` with conjugation along `p.hom` in `FundamentalGroupoid X`. -/
theorem endMulEquivFundamentalGroup_conj {s t : TauCeti.FundamentalGroupoidOn S} (p : s ⟶ t)
    (g : End s) :
    endMulEquivFundamentalGroup t ((asIso p).conj g) =
      (asIso p.hom).conj (endMulEquivFundamentalGroup s g) := by
  have hp : (incl S).mapIso (asIso p) = asIso p.hom := Iso.ext rfl
  ext
  have h1 := (incl S).map_conj (asIso p) g
  rw [hp] at h1; exact h1

/-- Basepoint-change conjugation along the morphism in `Π₁(X, S)` represented by `γ : Path s.1 t.1`
agrees under `endMulEquivFundamentalGroup` with `FundamentalGroup.fundamentalGroupMulEquivOfPath`.
-/
theorem endMulEquivFundamentalGroup_conj_mk {s t : TauCeti.FundamentalGroupoidOn S}
    (γ : Path s.1 t.1) (g : End s) :
    endMulEquivFundamentalGroup t
        ((asIso (InducedCategory.homMk (Path.Homotopic.Quotient.mk γ) : s ⟶ t)).conj g) =
      FundamentalGroup.fundamentalGroupMulEquivOfPath γ (endMulEquivFundamentalGroup s g) := by
  have hp : (incl S).mapIso
        (asIso (InducedCategory.homMk (Path.Homotopic.Quotient.mk γ) : s ⟶ t)) =
      (Groupoid.isoEquivHom (_root_.FundamentalGroupoid.mk s.1)
        (_root_.FundamentalGroupoid.mk t.1)).symm (Path.Homotopic.Quotient.mk γ) := Iso.ext rfl
  ext
  have h1 := (incl S).map_conj
    (asIso (InducedCategory.homMk (Path.Homotopic.Quotient.mk γ) : s ⟶ t)) g
  rw [hp] at h1; exact h1

end VertexGroup

/-! ### 3. Specializations at `{x₀}`, `Set.univ`, and `∅` -/

section Specializations
variable {X : Type u} [TopologicalSpace X]

/-- The functor sending the unique object of `SingleObj (FundamentalGroup X x₀)` to
`⟨x₀, mem_singleton x₀⟩` in `Π₁(X, {x₀})` and a loop class to itself. -/
@[expose]
def fromSingleObj (x₀ : X) :
    SingleObj (FundamentalGroup X x₀) ⥤ TauCeti.FundamentalGroupoidOn ({x₀} : Set X) where
  obj _ := ⟨x₀, mem_singleton x₀⟩
  map g := InducedCategory.homMk g.asHom
  map_id _ := rfl
  map_comp _ _ := rfl

/-- On objects, `fromSingleObj x₀` maps the unique object to `⟨x₀, mem_singleton x₀⟩`. -/
@[simp, grind =]
theorem fromSingleObj_obj (x₀ : X) (a : SingleObj (FundamentalGroup X x₀)) :
    (fromSingleObj x₀).obj a = ⟨x₀, mem_singleton x₀⟩ := rfl

/-- On morphisms, `fromSingleObj x₀` sends a loop class `g` to `g.asHom`. -/
@[simp, grind =]
theorem fromSingleObj_map_hom (x₀ : X)
    {a b : SingleObj (FundamentalGroup X x₀)} (g : a ⟶ b) :
    ((fromSingleObj x₀).map g).hom = g.asHom := rfl

/-- Composing `fromSingleObj x₀` with `incl {x₀}` recovers
`TauCeti.Groupoid.singleObjFunctor (_root_.FundamentalGroupoid.mk x₀)`. -/
@[simp]
theorem fromSingleObj_comp_incl (x₀ : X) :
    fromSingleObj x₀ ⋙ incl ({x₀} : Set X) =
      TauCeti.Groupoid.singleObjFunctor (_root_.FundamentalGroupoid.mk x₀) := rfl

/-- The inverse functor from `Π₁(X, {x₀})` to `SingleObj (FundamentalGroup X x₀)`. -/
@[expose]
def toSingleObj (x₀ : X) :
    TauCeti.FundamentalGroupoidOn ({x₀} : Set X) ⥤ SingleObj (FundamentalGroup X x₀) where
  obj _ := SingleObj.star (FundamentalGroup X x₀)
  map {s t} g :=
    .of (eqToHom (congrArg _root_.FundamentalGroupoid.mk (mem_singleton_iff.mp s.2).symm) ≫
      g.hom ≫ eqToHom (congrArg _root_.FundamentalGroupoid.mk (mem_singleton_iff.mp t.2)))
  map_id s := by
    obtain ⟨x, hx⟩ := s; rw [mem_singleton_iff] at hx; subst hx
    change End.of _ = 1; ext; simp
  map_comp {r s t} f g := by
    obtain ⟨rx, hrx⟩ := r; obtain ⟨sx, hsx⟩ := s; obtain ⟨tx, htx⟩ := t
    rw [mem_singleton_iff] at hrx hsx htx; subst hrx hsx htx
    change End.of _ = End.of _ * End.of _; ext; simp

/-- On objects, `toSingleObj x₀` sends every object of `Π₁(X, {x₀})` to `SingleObj.star`. -/
@[simp, grind =]
theorem toSingleObj_obj (x₀ : X) (s : TauCeti.FundamentalGroupoidOn ({x₀} : Set X)) :
    (toSingleObj x₀).obj s = SingleObj.star (FundamentalGroup X x₀) := rfl

/-- On morphisms, `toSingleObj x₀` transports the underlying path class to an endomorphism at `x₀`.
-/
@[simp, grind =]
theorem toSingleObj_map (x₀ : X)
    {s t : TauCeti.FundamentalGroupoidOn ({x₀} : Set X)} (g : s ⟶ t) :
    (toSingleObj x₀).map g =
      .of (eqToHom (congrArg _root_.FundamentalGroupoid.mk (mem_singleton_iff.mp s.2).symm) ≫
        g.hom ≫ eqToHom (congrArg _root_.FundamentalGroupoid.mk (mem_singleton_iff.mp t.2))) :=
  rfl

/-- `fromSingleObj x₀` followed by `toSingleObj x₀` is strictly the identity functor. -/
@[simp]
theorem fromSingleObj_comp_toSingleObj (x₀ : X) :
    fromSingleObj x₀ ⋙ toSingleObj x₀ = 𝟭 _ := by
  refine CategoryTheory.Functor.hext (fun _ ↦ rfl) fun a b f ↦ heq_of_eq ?_
  cases a; cases b
  change (toSingleObj x₀).map ((fromSingleObj x₀).map f) = f
  rw [toSingleObj_map]; refine End.ext ?_
  change eqToHom rfl ≫ f.asHom ≫ eqToHom rfl = f.asHom; simp

/-- `toSingleObj x₀` followed by `fromSingleObj x₀` is strictly the identity functor. -/
@[simp]
theorem toSingleObj_comp_fromSingleObj (x₀ : X) :
    toSingleObj x₀ ⋙ fromSingleObj x₀ = 𝟭 _ := by
  have hsub : ∀ s : TauCeti.FundamentalGroupoidOn ({x₀} : Set X),
      (⟨x₀, mem_singleton x₀⟩ : TauCeti.FundamentalGroupoidOn ({x₀} : Set X)) = s :=
    fun s ↦ Subtype.ext (mem_singleton_iff.mp s.2).symm
  refine CategoryTheory.Functor.ext hsub fun s t f ↦ ?_
  ext
  simp only [Functor.comp_map, Functor.id_map, InducedCategory.comp_hom,
    InducedCategory.eqToHom_hom, fromSingleObj_map_hom, toSingleObj_map]
  obtain ⟨sx, hsx⟩ := s; obtain ⟨tx, htx⟩ := t
  rw [mem_singleton_iff] at hsx htx; subst hsx htx; simp

/-- Equivalence of categories between `SingleObj (FundamentalGroup X x₀)` and `Π₁(X, {x₀})` for
`X` in any universe. -/
def singletonEquiv (x₀ : X) :
    SingleObj (FundamentalGroup X x₀) ≌ TauCeti.FundamentalGroupoidOn ({x₀} : Set X) :=
  CategoryTheory.Equivalence.mk (fromSingleObj x₀) (toSingleObj x₀)
    (eqToIso (fromSingleObj_comp_toSingleObj x₀).symm)
    (eqToIso (toSingleObj_comp_fromSingleObj x₀))

/-- The forward functor of `singletonEquiv x₀` is `fromSingleObj x₀`. -/
@[simp]
theorem singletonEquiv_functor (x₀ : X) : (singletonEquiv x₀).functor = fromSingleObj x₀ := by rfl

/-- The inverse functor of `singletonEquiv x₀` is `toSingleObj x₀`. -/
@[simp]
theorem singletonEquiv_inverse (x₀ : X) : (singletonEquiv x₀).inverse = toSingleObj x₀ := by rfl

/-- Strict isomorphism in `Grpd` between `SingleObj (FundamentalGroup X₀ x₀)` and
`TauCeti.FundamentalGroupoidOn {x₀}`. -/
def singletonIso {X₀ : Type} [TopologicalSpace X₀] (x₀ : X₀) :
    Grpd.of (SingleObj (FundamentalGroup X₀ x₀)) ≅
      Grpd.of (TauCeti.FundamentalGroupoidOn ({x₀} : Set X₀)) where
  hom := fromSingleObj x₀
  inv := toSingleObj x₀
  hom_inv_id := fromSingleObj_comp_toSingleObj x₀
  inv_hom_id := toSingleObj_comp_fromSingleObj x₀

/-- The forward morphism of `singletonIso x₀` is `fromSingleObj x₀`. -/
@[simp]
theorem singletonIso_hom {X₀ : Type} [TopologicalSpace X₀] (x₀ : X₀) :
    (singletonIso x₀).hom = fromSingleObj x₀ := by rfl

/-- The inverse morphism of `singletonIso x₀` is `toSingleObj x₀`. -/
@[simp]
theorem singletonIso_inv {X₀ : Type} [TopologicalSpace X₀] (x₀ : X₀) :
    (singletonIso x₀).inv = toSingleObj x₀ := by rfl

variable (X) in
/-- The functor from `FundamentalGroupoid X` to `TauCeti.FundamentalGroupoidOn Set.univ` inverse
to `incl Set.univ`. -/
@[expose]
def fromFundamentalGroupoid :
    _root_.FundamentalGroupoid X ⥤ TauCeti.FundamentalGroupoidOn (Set.univ : Set X) where
  obj x := ⟨x.as, mem_univ x.as⟩
  map f := InducedCategory.homMk f
  map_id _ := rfl
  map_comp _ _ := rfl

/-- On objects, `fromFundamentalGroupoid X` attaches membership in `Set.univ`. -/
@[simp, grind =]
theorem fromFundamentalGroupoid_obj (x : _root_.FundamentalGroupoid X) :
    (fromFundamentalGroupoid X).obj x = ⟨x.as, mem_univ x.as⟩ := rfl

/-- On morphisms, `fromFundamentalGroupoid X` preserves the underlying path homotopy class. -/
@[simp, grind =]
theorem fromFundamentalGroupoid_map_hom {x y : _root_.FundamentalGroupoid X} (f : x ⟶ y) :
    ((fromFundamentalGroupoid X).map f).hom = f := rfl

variable (X) in
/-- Strict isomorphism in `Grpd` between `TauCeti.FundamentalGroupoidOn Set.univ` and
`FundamentalGroupoid X`, whose forward morphism is `incl Set.univ`. -/
def univIso :
    Grpd.of (TauCeti.FundamentalGroupoidOn (Set.univ : Set X)) ≅
      Grpd.of (_root_.FundamentalGroupoid X) where
  hom := incl Set.univ
  inv := fromFundamentalGroupoid X
  hom_inv_id := by
    change incl Set.univ ⋙ fromFundamentalGroupoid X = 𝟭 _
    refine CategoryTheory.Functor.hext (fun _ ↦ Subtype.ext rfl) fun _ _ _ ↦ heq_of_eq ?_
    ext; rfl
  inv_hom_id := CategoryTheory.Functor.hext (fun _ ↦ rfl) fun _ _ _ ↦ heq_of_eq rfl

variable (X) in
/-- The forward morphism of `univIso X` is `incl Set.univ`. -/
@[simp]
theorem univIso_hom : (univIso X).hom = incl Set.univ := by rfl

variable (X) in
/-- The inverse morphism of `univIso X` is `fromFundamentalGroupoid X`. -/
@[simp]
theorem univIso_inv : (univIso X).inv = fromFundamentalGroupoid X := by rfl

/-- The fundamental groupoid on the empty set of basepoints has no objects. -/
scoped instance instIsEmptyEmpty : IsEmpty (TauCeti.FundamentalGroupoidOn (∅ : Set X)) :=
  inferInstanceAs (IsEmpty (∅ : Set X))

/-- The unique functor out of `TauCeti.FundamentalGroupoidOn ∅` into any groupoid `G` in
`Grpd.{u, u}`. -/
def emptyToGrpd (G : Grpd.{u, u}) : Grpd.of (TauCeti.FundamentalGroupoidOn (∅ : Set X)) ⟶ G where
  obj s := s.2.elim
  map {s} := s.2.elim
  map_id s := s.2.elim
  map_comp {s} := s.2.elim

/-- `TauCeti.FundamentalGroupoidOn (∅ : Set X)` is an initial object in `Grpd.{u, u}`. -/
def isInitialEmpty : Limits.IsInitial (Grpd.of (TauCeti.FundamentalGroupoidOn (∅ : Set X))) :=
  Limits.IsInitial.ofUniqueHom emptyToGrpd fun _ _ ↦
    CategoryTheory.Functor.ext (fun s ↦ s.2.elim) (fun s ↦ s.2.elim)

end Specializations

/-! ### 4. Equivalence criterion and deformation retractions onto `Π₁(X, S)` -/

section EquivalenceAndRetraction
variable {X : Type*} [TopologicalSpace X]

/-- The inclusion `incl S : Π₁(X, S) ⥤ Π₁(X)` is fully faithful. -/
def fullyFaithfulIncl (S : Set X) : (incl S).FullyFaithful := fullyFaithfulInducedFunctor _

/-- `TauCeti.FundamentalGroupoidOn.incl S` is full. -/
scoped instance instFullIncl (S : Set X) : (incl S).Full := (fullyFaithfulIncl S).full

/-- `TauCeti.FundamentalGroupoidOn.incl S` is faithful. -/
scoped instance instFaithfulIncl (S : Set X) : (incl S).Faithful := (fullyFaithfulIncl S).faithful

/-- **Equivalence criterion for `incl S` (Brown, §6.7).** The full subgroupoid inclusion
`incl S : Π₁(X, S) ⥤ Π₁(X)` is an equivalence of categories if and only if `S` meets every path
component of `X`. -/
theorem isEquivalence_incl_iff {S : Set X} :
    (incl S).IsEquivalence ↔ FundamentalGroupoid.MeetsPathComponents S := by
  refine ⟨fun heq x ↦ ?_, fun hS ↦ ?_⟩
  · obtain ⟨s, ⟨e⟩⟩ := heq.essSurj.mem_essImage (_root_.FundamentalGroupoid.mk x)
    exact ⟨s.1, s.2, ⟨Quotient.out e.inv⟩⟩
  · have : (incl S).EssSurj := ⟨fun x ↦
      let ⟨s, hs, hxs⟩ := hS x.as
      ⟨⟨s, hs⟩, ⟨asIso (Path.Homotopic.Quotient.mk hxs.somePath.symm)⟩⟩⟩
    exact { }

/-- **Equivalence criterion for `inclusion h`.** For `h : S₁ ⊆ S₂`, the inclusion functor
`inclusion h : Π₁(X, S₁) ⥤ Π₁(X, S₂)` is an equivalence of categories if and only if every point of
`S₂` can be joined by a path in `X` to some point of `S₁`. -/
theorem isEquivalence_inclusion_iff {S₁ S₂ : Set X} (h : S₁ ⊆ S₂) :
    (inclusion h).IsEquivalence ↔ ∀ s₂ ∈ S₂, ∃ s₁ ∈ S₁, Joined s₂ s₁ := by
  refine ⟨fun heq s₂ hs₂ ↦ ?_, fun hj ↦ ?_⟩
  · obtain ⟨s₁, ⟨e⟩⟩ := heq.essSurj.mem_essImage ⟨s₂, hs₂⟩
    exact ⟨s₁.1, s₁.2, ⟨Quotient.out e.inv.hom⟩⟩
  · have : (inclusion h).EssSurj := ⟨fun s₂ ↦
      let ⟨s₁, hs₁, hjs⟩ := hj s₂.1 s₂.2
      ⟨⟨s₁, hs₁⟩, ⟨InducedCategory.isoMk (asIso (Path.Homotopic.Quotient.mk hjs.somePath.symm))⟩⟩⟩
    exact { }

/-- **Deformation retraction functor onto `Π₁(X, S)`.** Given `r : X → X` landing in `S` and
connecting path classes `c x : mk x ⟶ mk (r x)`, conjugation by `c` defines a functor
`FundamentalGroupoid X ⥤ TauCeti.FundamentalGroupoidOn S` via `TauCeti.InducedCategory.retraction`.
-/
@[expose]
def retraction {S : Set X} (r : X → X) (hrS : ∀ x, r x ∈ S)
    (c : ∀ x : X, _root_.FundamentalGroupoid.mk x ⟶ _root_.FundamentalGroupoid.mk (r x)) :
    _root_.FundamentalGroupoid X ⥤ TauCeti.FundamentalGroupoidOn S :=
  TauCeti.InducedCategory.retraction _ (fun x ↦ ⟨r x.as, hrS x.as⟩) fun x ↦ asIso (c x.as)

/-- Defining formula for `PaperLib.FundamentalGroupoidOn.retraction`. -/
theorem retraction_def {S : Set X} (r : X → X) (hrS : ∀ x, r x ∈ S)
    (c : ∀ x : X, _root_.FundamentalGroupoid.mk x ⟶ _root_.FundamentalGroupoid.mk (r x)) :
    retraction r hrS c =
      TauCeti.InducedCategory.retraction _ (fun x ↦ ⟨r x.as, hrS x.as⟩) fun x ↦ asIso (c x.as) :=
  rfl

/-- On objects, `retraction r hrS c` sends `x` to the basepoint `⟨r x.as, hrS x.as⟩`. -/
@[simp, grind =]
theorem retraction_obj {S : Set X} (r : X → X) (hrS : ∀ x, r x ∈ S)
    (c : ∀ x : X, _root_.FundamentalGroupoid.mk x ⟶ _root_.FundamentalGroupoid.mk (r x))
    (x : _root_.FundamentalGroupoid X) : (retraction r hrS c).obj x = ⟨r x.as, hrS x.as⟩ := rfl

/-- On morphisms, `retraction r hrS c` conjugates `f : x ⟶ y` by the connecting paths `c`. -/
@[simp, grind =]
theorem retraction_map_hom {S : Set X} (r : X → X) (hrS : ∀ x, r x ∈ S)
    (c : ∀ x : X, _root_.FundamentalGroupoid.mk x ⟶ _root_.FundamentalGroupoid.mk (r x))
    {x y : _root_.FundamentalGroupoid X} (f : x ⟶ y) :
    ((retraction r hrS c).map f).hom = inv (c x.as) ≫ f ≫ c y.as := by
  change (asIso (c x.as)).inv ≫ f ≫ (asIso (c y.as)).hom = _; simp

/-- When `r` fixes `S` pointwise and `c` is `eqToHom` on `S`, `retraction r hrS c` is a strict
retraction of `incl S`: `incl S ⋙ retraction r hrS c = 𝟭 _`. -/
theorem incl_comp_retraction {S : Set X} (r : X → X) (hrS : ∀ x, r x ∈ S)
    (hr_id : ∀ x ∈ S, r x = x)
    (c : ∀ x : X, _root_.FundamentalGroupoid.mk x ⟶ _root_.FundamentalGroupoid.mk (r x))
    (hc_id : ∀ (x : X) (hx : x ∈ S),
      c x = eqToHom (congrArg _root_.FundamentalGroupoid.mk (hr_id x hx).symm)) :
    incl S ⋙ retraction r hrS c = 𝟭 _ :=
  TauCeti.InducedCategory.inducedFunctor_comp_retraction _ _ _
    (fun s ↦ Subtype.ext (hr_id s.1 s.2)) fun s ↦ hc_id s.1 s.2

/-- The natural isomorphism `retraction r hrS c ⋙ incl S ≅ 𝟭 (FundamentalGroupoid X)` whose
component at `x` has forward morphism `inv (c x.as)` and inverse `c x.as`. -/
def retractionCompInclNatIso {S : Set X} (r : X → X) (hrS : ∀ x, r x ∈ S)
    (c : ∀ x : X, _root_.FundamentalGroupoid.mk x ⟶ _root_.FundamentalGroupoid.mk (r x)) :
    retraction r hrS c ⋙ incl S ≅ 𝟭 (_root_.FundamentalGroupoid X) :=
  NatIso.ofComponents (fun x ↦ (asIso (c x.as)).symm) fun {x y} f ↦ by
    change ((retraction r hrS c).map f).hom ≫ (asIso (c y.as)).symm.hom =
      (asIso (c x.as)).symm.hom ≫ f
    rw [retraction_map_hom]; simp

/-- The forward component of `retractionCompInclNatIso r hrS c` at `x` is `inv (c x.as)`. -/
@[simp]
theorem retractionCompInclNatIso_hom_app {S : Set X} (r : X → X) (hrS : ∀ x, r x ∈ S)
    (c : ∀ x : X, _root_.FundamentalGroupoid.mk x ⟶ _root_.FundamentalGroupoid.mk (r x))
    (x : _root_.FundamentalGroupoid X) :
    (retractionCompInclNatIso r hrS c).hom.app x = inv (c x.as) := by
  change (asIso (c x.as)).symm.hom = _; simp

/-- The inverse component of `retractionCompInclNatIso r hrS c` at `x` is `c x.as`. -/
@[simp]
theorem retractionCompInclNatIso_inv_app {S : Set X} (r : X → X) (hrS : ∀ x, r x ∈ S)
    (c : ∀ x : X, _root_.FundamentalGroupoid.mk x ⟶ _root_.FundamentalGroupoid.mk (r x))
    (x : _root_.FundamentalGroupoid X) :
    (retractionCompInclNatIso r hrS c).inv.app x = c x.as := by
  change (asIso (c x.as)).symm.inv = _; simp

/-- `FundamentalGroupoid X` admits a strict retraction `R` onto `TauCeti.FundamentalGroupoidOn S`
with `R ⋙ incl S` naturally isomorphic to `𝟭 _` if and only if `S` meets every path component of
`X`. -/
theorem exists_retraction_iff_meetsPathComponents {S : Set X} :
    (∃ R : _root_.FundamentalGroupoid X ⥤ TauCeti.FundamentalGroupoidOn S,
      incl S ⋙ R = 𝟭 _ ∧ Nonempty (R ⋙ incl S ≅ 𝟭 _)) ↔
      FundamentalGroupoid.MeetsPathComponents S := by
  refine ⟨?_, fun hS ↦ ?_⟩
  · rintro ⟨R, -, ⟨η⟩⟩ x
    exact ⟨(R.obj (_root_.FundamentalGroupoid.mk x)).1,
      (R.obj (_root_.FundamentalGroupoid.mk x)).2,
      ⟨Quotient.out (η.app (_root_.FundamentalGroupoid.mk x)).inv⟩⟩
  · classical
    let r : X → X := fun x ↦ if x ∈ S then x else (hS x).choose
    have hrS : ∀ x, r x ∈ S := fun x ↦ by
      dsimp only [r]; split_ifs with hx; exacts [hx, (hS x).choose_spec.1]
    have hr_id : ∀ x ∈ S, r x = x := fun _ hx ↦ ite_eq_left hx
    let c : ∀ x : X, _root_.FundamentalGroupoid.mk x ⟶ _root_.FundamentalGroupoid.mk (r x) :=
      fun x ↦
      if hx : x ∈ S then eqToHom (congrArg _root_.FundamentalGroupoid.mk (hr_id x hx).symm)
      else Path.Homotopic.Quotient.mk (hS x).choose_spec.2.somePath ≫
        eqToHom (congrArg _root_.FundamentalGroupoid.mk (ite_eq_right hx).symm)
    exact ⟨retraction r hrS c,
      incl_comp_retraction r hrS hr_id c (fun _ hx ↦ dite_eq_left hx),
      ⟨retractionCompInclNatIso r hrS c⟩⟩

end EquivalenceAndRetraction

end FundamentalGroupoidOn

/-! ### 5. Non-vacuity witnesses on `[Nontrivial]` spaces -/

namespace FundamentalGroupoid

section Witnesses

/-- On the path-connected `[Nontrivial]` space `ℝ`, `{(0 : ℝ)}` meets every path component. -/
theorem meetsPathComponents_singleton_zero_real : MeetsPathComponents ({(0 : ℝ)} : Set ℝ) :=
  fun x ↦ ⟨0, mem_singleton 0, PathConnectedSpace.joined x 0⟩

/-- On the nonempty `[Nontrivial]` space `ℝ`, `∅` does not meet every path component. -/
theorem not_meetsPathComponents_empty_real : ¬ MeetsPathComponents (∅ : Set ℝ) :=
  fun h ↦ let ⟨_, hs, _⟩ := h 0; hs

/-- The punctured real line `{x : ℝ // x ≠ 0}` is `[Nontrivial]`. -/
scoped instance instNontrivialRealNeZero : Nontrivial {x : ℝ // x ≠ 0} :=
  ⟨⟨1, one_ne_zero⟩, ⟨-1, neg_ne_zero.mpr one_ne_zero⟩,
    fun h ↦ by linarith [congrArg Subtype.val h]⟩

private lemma joined_one_of_pos {x : ℝ} (hx : 0 < x) :
    Joined (⟨x, hx.ne'⟩ : {z : ℝ // z ≠ 0}) ⟨1, one_ne_zero⟩ :=
  ⟨{ toFun := fun t ↦ ⟨(1 - (t : ℝ)) * x + (t : ℝ), by
       rcases eq_or_lt_of_le (t.2.2 : (t : ℝ) ≤ 1) with h1 | h1
       · rw [h1]; norm_num
       · exact (add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr h1) hx) t.2.1).ne'⟩
     continuous_toFun := by fun_prop
     source' := Subtype.ext (by simp)
     target' := Subtype.ext (by simp) }⟩

private lemma joined_neg_one_of_neg {x : ℝ} (hx : x < 0) :
    Joined (⟨x, hx.ne⟩ : {z : ℝ // z ≠ 0}) ⟨-1, neg_ne_zero.mpr one_ne_zero⟩ :=
  ⟨{ toFun := fun t ↦ ⟨(1 - (t : ℝ)) * x - (t : ℝ), by
       rcases eq_or_lt_of_le (t.2.2 : (t : ℝ) ≤ 1) with h1 | h1
       · rw [h1]; norm_num
       · exact (by linarith [mul_neg_of_pos_of_neg (sub_pos.mpr h1) hx, t.2.1] :
           (1 - (t : ℝ)) * x - (t : ℝ) < 0).ne⟩
     continuous_toFun := by fun_prop
     source' := Subtype.ext (by simp)
     target' := Subtype.ext (by simp) }⟩

/-- On `{x : ℝ // x ≠ 0}`, the two-point set `{1, -1}` meets both path components. -/
theorem meetsPathComponents_one_neg_one_realNeZero :
    MeetsPathComponents ({⟨1, one_ne_zero⟩, ⟨-1, neg_ne_zero.mpr one_ne_zero⟩} :
      Set {x : ℝ // x ≠ 0}) := by
  rintro ⟨x, hx⟩
  rcases lt_trichotomy x 0 with hx_neg | rfl | hx_pos
  · exact ⟨⟨-1, neg_ne_zero.mpr one_ne_zero⟩, Or.inr (mem_singleton _),
      joined_neg_one_of_neg hx_neg⟩
  · exact (hx rfl).elim
  · exact ⟨⟨1, one_ne_zero⟩, Or.inl rfl, joined_one_of_pos hx_pos⟩

/-- On `{x : ℝ // x ≠ 0}`, the singleton `{1}` does not meet every path component, by the
intermediate value theorem on `ℝ`. -/
theorem not_meetsPathComponents_singleton_one_realNeZero :
    ¬ MeetsPathComponents ({⟨1, one_ne_zero⟩} : Set {x : ℝ // x ≠ 0}) := by
  intro h
  obtain ⟨s, hs, ⟨γ⟩⟩ := h ⟨-1, neg_ne_zero.mpr one_ne_zero⟩
  rw [mem_singleton_iff] at hs; subst hs
  let f : I → ℝ := fun t ↦ (γ t).1
  have hmem : (0 : ℝ) ∈ Icc (f 0) (f 1) := by
    rw [show f 0 = -1 from congrArg Subtype.val γ.source,
      show f 1 = 1 from congrArg Subtype.val γ.target]
    constructor <;> norm_num
  have hrange : Icc (f 0) (f 1) ⊆ range f :=
    (isPreconnected_univ.intermediate_value (mem_univ 0) (mem_univ 1)
      (continuous_subtype_val.comp γ.continuous).continuousOn).trans (image_subset_range f univ)
  obtain ⟨t, ht⟩ := hrange hmem
  exact (γ t).2 ht

end Witnesses

end FundamentalGroupoid

namespace FundamentalGroupoidOn
open TauCeti (FundamentalGroupoidOn)
open TauCeti.FundamentalGroupoidOn (incl map map_id map_comp map_map_hom)

/-! ### 6. Free homotopy natural isomorphisms and strict relative homotopy invariance -/

section Homotopy
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {S : Set X} {T : Set Y}

/-- **Free homotopy natural isomorphism on `(X, S) → (Y, T)`.** Given `f₀, f₁ : C(X, Y)` mapping
`S` into `T` and `H : f₀.Homotopy f₁`, `map f₀ hf₀` and `map f₁ hf₁` are naturally isomorphic via
the trace paths `H.evalAt s` at `s ∈ S`. -/
def homotopicMapsNatIso {f₀ f₁ : C(X, Y)} (hf₀ : MapsTo f₀ S T) (hf₁ : MapsTo f₁ S T)
    (H : f₀.Homotopy f₁) : map f₀ hf₀ ≅ map f₁ hf₁ where
  hom :=
    { app := fun s ↦ InducedCategory.homMk
        (FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk (H.evalAt s.1)))
      naturality := fun {_ _} g ↦ InducedCategory.hom_ext <|
        (FundamentalGroupoidFunctor.homotopicMapsNatIso H).naturality g.hom }
  inv :=
    { app := fun s ↦ InducedCategory.homMk
        (FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk (H.evalAt s.1).symm))
      naturality := fun {_ _} g ↦ InducedCategory.hom_ext <|
        (FundamentalGroupoidFunctor.homotopicMapsNatIso H.symm).naturality g.hom }
  hom_inv_id := by ext s; exact Path.Homotopic.Quotient.trans_symm (Path.Homotopic.Quotient.mk _)
  inv_hom_id := by ext s; exact Path.Homotopic.Quotient.symm_trans (Path.Homotopic.Quotient.mk _)

/-- Forward component of `homotopicMapsNatIso` at `s : FundamentalGroupoidOn S` is the trace path
class `⟦H.evalAt s.1⟧`. -/
@[simp, grind =]
theorem homotopicMapsNatIso_hom_app_hom {f₀ f₁ : C(X, Y)} (hf₀ : MapsTo f₀ S T)
    (hf₁ : MapsTo f₁ S T) (H : f₀.Homotopy f₁) (s : FundamentalGroupoidOn S) :
    ((homotopicMapsNatIso hf₀ hf₁ H).hom.app s).hom =
      FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk (H.evalAt s.1)) := by rfl

/-- Inverse component of `homotopicMapsNatIso` at `s : FundamentalGroupoidOn S` is the reversed
trace path class `⟦(H.evalAt s.1).symm⟧`. -/
@[simp, grind =]
theorem homotopicMapsNatIso_inv_app_hom {f₀ f₁ : C(X, Y)} (hf₀ : MapsTo f₀ S T)
    (hf₁ : MapsTo f₁ S T) (H : f₀.Homotopy f₁) (s : FundamentalGroupoidOn S) :
    ((homotopicMapsNatIso hf₀ hf₁ H).inv.app s).hom =
      FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk (H.evalAt s.1).symm) := by rfl

/-- Whiskering the forward morphism of `homotopicMapsNatIso` on the right by `incl T` agrees with
whiskering `FundamentalGroupoidFunctor.homotopicMapsNatIso H` on the left by `incl S`. -/
@[simp]
theorem whiskerRight_homotopicMapsNatIso_incl_hom {f₀ f₁ : C(X, Y)} (hf₀ : MapsTo f₀ S T)
    (hf₁ : MapsTo f₁ S T) (H : f₀.Homotopy f₁) :
    Functor.whiskerRight (homotopicMapsNatIso hf₀ hf₁ H).hom (incl T) =
      Functor.whiskerLeft (incl S) (FundamentalGroupoidFunctor.homotopicMapsNatIso H) := by
  ext s; rfl

/-- Whiskering `homotopicMapsNatIso` on the right by `incl T` agrees with whiskering
`asIso (FundamentalGroupoidFunctor.homotopicMapsNatIso H)` on the left by `incl S`. -/
theorem isoWhiskerRight_homotopicMapsNatIso_incl {f₀ f₁ : C(X, Y)} (hf₀ : MapsTo f₀ S T)
    (hf₁ : MapsTo f₁ S T) (H : f₀.Homotopy f₁) :
    Functor.isoWhiskerRight (homotopicMapsNatIso hf₀ hf₁ H) (incl T) =
      Functor.isoWhiskerLeft (incl S)
        (asIso (FundamentalGroupoidFunctor.homotopicMapsNatIso H)) :=
  Iso.ext (whiskerRight_homotopicMapsNatIso_incl_hom hf₀ hf₁ H)

/-- Maps related by a homotopy relative to `S` agree pointwise on `S`. -/
theorem eq_on_basepoints_of_homotopyRel {f₀ f₁ : C(X, Y)} (H : f₀.HomotopyRel f₁ S) :
    ∀ s ∈ S, f₀ s = f₁ s := fun _ hs ↦ H.fst_eq_snd hs

private lemma map_hom_eq_conj_of_homotopyRel {f₀ f₁ : C(X, Y)} (H : f₀.HomotopyRel f₁ S)
    {x y : X} (hx : x ∈ S) (hy : y ∈ S) (p : Path.Homotopic.Quotient x y) :
    (p.map f₀ : FundamentalGroupoid.mk (f₀ x) ⟶ FundamentalGroupoid.mk (f₀ y)) =
      eqToHom (congrArg FundamentalGroupoid.mk (H.fst_eq_snd hx)) ≫
        (p.map f₁ : FundamentalGroupoid.mk (f₁ x) ⟶ FundamentalGroupoid.mk (f₁ y)) ≫
        eqToHom (congrArg FundamentalGroupoid.mk (H.fst_eq_snd hy).symm) := by
  rw [FundamentalGroupoid.conj_eqToHom (H.fst_eq_snd hx) (H.fst_eq_snd hy)]
  induction p using Path.Homotopic.Quotient.ind with
  | mk p =>
    change Path.Homotopic.Quotient.mk (p.map f₀.continuous) =
      Path.Homotopic.Quotient.mk ((p.map f₁.continuous).cast (H.fst_eq_snd hx) (H.fst_eq_snd hy))
    rw [Path.Homotopic.Quotient.eq]
    exact Path.homotopic_of_continuous_square (fun ts ↦ H (ts.1, p ts.2))
      (H.continuous.comp (continuous_fst.prodMk (p.continuous.comp continuous_snd)))
      (fun s ↦ H.apply_zero (p s)) (fun s ↦ H.apply_one (p s))
      (fun t ↦ (congrArg (fun z ↦ H (t, z)) p.source).trans (H.eq_fst t hx))
      (fun t ↦ (congrArg (fun z ↦ H (t, z)) p.target).trans (H.eq_fst t hy))

/-- **Strict relative homotopy invariance (Brown, §6.5).** If `H : f₀.HomotopyRel f₁ S` is a
homotopy stationary on `S`, then `f₀` and `f₁` induce *strictly equal* functors
`FundamentalGroupoidOn S ⥤ FundamentalGroupoidOn T`. -/
theorem map_eq_of_homotopyRel {f₀ f₁ : C(X, Y)} (hf₀ : MapsTo f₀ S T) (hf₁ : MapsTo f₁ S T)
    (H : f₀.HomotopyRel f₁ S) : map f₀ hf₀ = map f₁ hf₁ := by
  refine CategoryTheory.Functor.ext (fun s ↦ Subtype.ext (H.fst_eq_snd s.2)) fun s t g ↦ ?_
  ext; simp only [InducedCategory.comp_hom, InducedCategory.eqToHom_hom, map_map_hom]
  exact map_hom_eq_conj_of_homotopyRel H s.2 t.2 g.hom

/-- **Pair homotopy equivalence of fundamental groupoids on basepoint sets.** Maps of pairs
`f : (X, S) → (Y, T)` and `g : (Y, T) → (X, S)` whose composites `g ∘ f` and `f ∘ g` are freely
homotopic to the identities induce an equivalence `Π₁(X, S) ≌ Π₁(Y, T)`. -/
def equivOfHomotopy (f : C(X, Y)) (hf : MapsTo f S T) (g : C(Y, X)) (hg : MapsTo g T S)
    (H₁ : (g.comp f).Homotopy (.id X)) (H₂ : (f.comp g).Homotopy (.id Y)) :
    FundamentalGroupoidOn S ≌ FundamentalGroupoidOn T :=
  have hgf : MapsTo (g.comp f) S S := hg.comp hf
  have hfg : MapsTo (f.comp g) T T := hf.comp hg
  CategoryTheory.Equivalence.mk (map f hf) (map g hg)
    (eqToIso map_id.symm ≪≫ (homotopicMapsNatIso hgf (mapsTo_id S) H₁).symm ≪≫
      eqToIso (map_comp g f hg hf))
    (eqToIso (map_comp f g hf hg).symm ≪≫ homotopicMapsNatIso hfg (mapsTo_id T) H₂ ≪≫
      eqToIso map_id)

/-- The forward functor of `equivOfHomotopy` is `map f hf`. -/
@[simp]
theorem equivOfHomotopy_functor (f : C(X, Y)) (hf : MapsTo f S T) (g : C(Y, X))
    (hg : MapsTo g T S) (H₁ : (g.comp f).Homotopy (.id X)) (H₂ : (f.comp g).Homotopy (.id Y)) :
    (equivOfHomotopy f hf g hg H₁ H₂).functor = map f hf := by rfl

/-- The inverse functor of `equivOfHomotopy` is `map g hg`. -/
@[simp]
theorem equivOfHomotopy_inverse (f : C(X, Y)) (hf : MapsTo f S T) (g : C(Y, X))
    (hg : MapsTo g T S) (H₁ : (g.comp f).Homotopy (.id X)) (H₂ : (f.comp g).Homotopy (.id Y)) :
    (equivOfHomotopy f hf g hg H₁ H₂).inverse = map g hg := by rfl

end Homotopy

section IsoRel
variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] {S : Set X} {T : Set Y}

/-- **Strict `Grpd` isomorphism from relative homotopy equivalences.** Maps of pairs
`f : (X, S) → (Y, T)` and `g : (Y, T) → (X, S)` whose composites are homotopic to the identities
relative to `S` and `T` induce a strict isomorphism `Π₁(X, S) ≅ Π₁(Y, T)` in `Grpd`. -/
def isoOfHomotopyRel (f : C(X, Y)) (hf : MapsTo f S T) (g : C(Y, X)) (hg : MapsTo g T S)
    (H₁ : (g.comp f).HomotopyRel (.id X) S) (H₂ : (f.comp g).HomotopyRel (.id Y) T) :
    Grpd.of (FundamentalGroupoidOn S) ≅ Grpd.of (FundamentalGroupoidOn T) :=
  have hgf : MapsTo (g.comp f) S S := hg.comp hf
  have hfg : MapsTo (f.comp g) T T := hf.comp hg
  { hom := map f hf
    inv := map g hg
    hom_inv_id := (map_comp g f hg hf).symm.trans
      ((map_eq_of_homotopyRel hgf (mapsTo_id S) H₁).trans map_id)
    inv_hom_id := (map_comp f g hf hg).symm.trans
      ((map_eq_of_homotopyRel hfg (mapsTo_id T) H₂).trans map_id) }

/-- The forward morphism of `isoOfHomotopyRel` is `map f hf`. -/
@[simp]
theorem isoOfHomotopyRel_hom (f : C(X, Y)) (hf : MapsTo f S T) (g : C(Y, X)) (hg : MapsTo g T S)
    (H₁ : (g.comp f).HomotopyRel (.id X) S) (H₂ : (f.comp g).HomotopyRel (.id Y) T) :
    (isoOfHomotopyRel f hf g hg H₁ H₂).hom = map f hf := by rfl

/-- The inverse morphism of `isoOfHomotopyRel` is `map g hg`. -/
@[simp]
theorem isoOfHomotopyRel_inv (f : C(X, Y)) (hf : MapsTo f S T) (g : C(Y, X)) (hg : MapsTo g T S)
    (H₁ : (g.comp f).HomotopyRel (.id X) S) (H₂ : (f.comp g).HomotopyRel (.id Y) T) :
    (isoOfHomotopyRel f hf g hg H₁ H₂).inv = map g hg := by rfl

end IsoRel

/-! ### 7. Products of fundamental groupoids on basepoint sets -/

section Product
variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]

/-- The functor `Π₁(X, S) × Π₁(Y, T) ⥤ Π₁(X × Y, S ×ˢ T)` pairing basepoints and taking pointwise
products of path homotopy classes. -/
@[expose]
def prodToProdOn (S : Set X) (T : Set Y) :
    FundamentalGroupoidOn S × FundamentalGroupoidOn T ⥤ FundamentalGroupoidOn (S ×ˢ T) where
  obj p := ⟨(p.1.1, p.2.1), ⟨p.1.2, p.2.2⟩⟩
  map f := InducedCategory.homMk (Path.Homotopic.prod f.1.hom f.2.hom)
  map_id _ := InducedCategory.hom_ext rfl
  map_comp f g := InducedCategory.hom_ext
    (Path.Homotopic.comp_prod_eq_prod_comp f.1.hom f.2.hom g.1.hom g.2.hom).symm

/-- On objects, `prodToProdOn S T` pairs basepoints in `S` and `T` into `S ×ˢ T`. -/
@[simp, grind =]
theorem prodToProdOn_obj (S : Set X) (T : Set Y)
    (p : FundamentalGroupoidOn S × FundamentalGroupoidOn T) :
    (prodToProdOn S T).obj p = ⟨(p.1.1, p.2.1), ⟨p.1.2, p.2.2⟩⟩ := rfl

/-- On morphisms, `prodToProdOn S T` takes the product of underlying path homotopy classes. -/
@[simp, grind =]
theorem prodToProdOn_map_hom (S : Set X) (T : Set Y)
    {p q : FundamentalGroupoidOn S × FundamentalGroupoidOn T} (f : p ⟶ q) :
    ((prodToProdOn S T).map f).hom = Path.Homotopic.prod f.1.hom f.2.hom := rfl

/-- The functor `Π₁(X × Y, S ×ˢ T) ⥤ Π₁(X, S) × Π₁(Y, T)` induced by the coordinate projections. -/
@[expose]
def prodOnToProd (S : Set X) (T : Set Y) :
    FundamentalGroupoidOn (S ×ˢ T) ⥤ FundamentalGroupoidOn S × FundamentalGroupoidOn T :=
  (map .fst mapsTo_fst_prod).prod' (map .snd mapsTo_snd_prod)

/-- On objects, `prodOnToProd S T` projects a basepoint in `S ×ˢ T` to its two coordinates. -/
@[simp, grind =]
theorem prodOnToProd_obj (S : Set X) (T : Set Y) (p : FundamentalGroupoidOn (S ×ˢ T)) :
    (prodOnToProd S T).obj p = (⟨p.1.1, p.2.1⟩, ⟨p.1.2, p.2.2⟩) := rfl

/-- The first coordinate of `(prodOnToProd S T).map f` has underlying path class `projLeft f.hom`.
-/
@[simp, grind =]
theorem prodOnToProd_map_fst_hom (S : Set X) (T : Set Y)
    {p q : FundamentalGroupoidOn (S ×ˢ T)} (f : p ⟶ q) :
    (((prodOnToProd S T).map f).1).hom = Path.Homotopic.projLeft f.hom := rfl

/-- The second coordinate of `(prodOnToProd S T).map f` has underlying path class
`projRight f.hom`. -/
@[simp, grind =]
theorem prodOnToProd_map_snd_hom (S : Set X) (T : Set Y)
    {p q : FundamentalGroupoidOn (S ×ˢ T)} (f : p ⟶ q) :
    (((prodOnToProd S T).map f).2).hom = Path.Homotopic.projRight f.hom := rfl

/-- `prodToProdOn S T` followed by `prodOnToProd S T` is strictly the identity functor. -/
@[simp]
theorem prodToProdOn_comp_prodOnToProd (S : Set X) (T : Set Y) :
    prodToProdOn S T ⋙ prodOnToProd S T = 𝟭 _ :=
  CategoryTheory.Functor.hext (fun _ ↦ rfl) fun ⟨_, _⟩ ⟨_, _⟩ ⟨f, g⟩ ↦ heq_of_eq <|
    Prod.ext (InducedCategory.hom_ext (Path.Homotopic.projLeft_prod f.hom g.hom))
      (InducedCategory.hom_ext (Path.Homotopic.projRight_prod f.hom g.hom))

/-- `prodOnToProd S T` followed by `prodToProdOn S T` is strictly the identity functor. -/
@[simp]
theorem prodOnToProd_comp_prodToProdOn (S : Set X) (T : Set Y) :
    prodOnToProd S T ⋙ prodToProdOn S T = 𝟭 _ :=
  CategoryTheory.Functor.hext (fun _ ↦ Subtype.ext rfl) fun _ _ f ↦
    heq_of_eq (InducedCategory.hom_ext (Path.Homotopic.prod_projLeft_projRight f.hom))

/-- `prodToProdOn S T` commutes strictly with `incl` and
`FundamentalGroupoidFunctor.prodToProdTop`. -/
@[simp]
theorem prodToProdOn_comp_incl (S : Set X) (T : Set Y) :
    prodToProdOn S T ⋙ incl (S ×ˢ T) =
      (incl S).prod (incl T) ⋙
        FundamentalGroupoidFunctor.prodToProdTop (TopCat.of X) (TopCat.of Y) :=
  CategoryTheory.Functor.hext (fun _ ↦ rfl) fun ⟨_, _⟩ ⟨_, _⟩ ⟨_, _⟩ ↦ heq_of_eq rfl

/-- `prodOnToProd S T` commutes strictly with `incl` and `(projLeft).prod' (projRight)`. -/
theorem prodOnToProd_comp_incl (S : Set X) (T : Set Y) :
    prodOnToProd S T ⋙ (incl S).prod (incl T) =
      incl (S ×ˢ T) ⋙
        (FundamentalGroupoidFunctor.projLeft (TopCat.of X) (TopCat.of Y)).prod'
          (FundamentalGroupoidFunctor.projRight (TopCat.of X) (TopCat.of Y)) :=
  CategoryTheory.Functor.hext (fun _ ↦ rfl) fun _ _ _ ↦ heq_of_eq rfl

/-- Equivalence `Π₁(X, S) × Π₁(Y, T) ≌ Π₁(X × Y, S ×ˢ T)` across arbitrary universes. -/
def prodEquiv (S : Set X) (T : Set Y) :
    FundamentalGroupoidOn S × FundamentalGroupoidOn T ≌ FundamentalGroupoidOn (S ×ˢ T) :=
  CategoryTheory.Equivalence.mk (prodToProdOn S T) (prodOnToProd S T)
    (eqToIso (prodToProdOn_comp_prodOnToProd S T).symm)
    (eqToIso (prodOnToProd_comp_prodToProdOn S T))

/-- The forward functor of `prodEquiv S T` is `prodToProdOn S T`. -/
@[simp]
theorem prodEquiv_functor (S : Set X) (T : Set Y) :
    (prodEquiv S T).functor = prodToProdOn S T := by rfl

/-- The inverse functor of `prodEquiv S T` is `prodOnToProd S T`. -/
@[simp]
theorem prodEquiv_inverse (S : Set X) (T : Set Y) :
    (prodEquiv S T).inverse = prodOnToProd S T := by rfl

end Product

section ProductGrpd
variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

/-- **Product isomorphism in `Grpd` for fundamental groupoids on basepoint sets.** For subsets
`S : Set X` and `T : Set Y`, `prodToProdOn S T` and `prodOnToProd S T` assemble into a strict
isomorphism `Grpd.of (Π₁(X, S) × Π₁(Y, T)) ≅ Grpd.of (Π₁(X × Y, S ×ˢ T))` in `Grpd`. -/
def prodIso (S : Set X) (T : Set Y) :
    Grpd.of (FundamentalGroupoidOn S × FundamentalGroupoidOn T) ≅
      Grpd.of (FundamentalGroupoidOn (S ×ˢ T)) where
  hom := prodToProdOn S T
  inv := prodOnToProd S T
  hom_inv_id := prodToProdOn_comp_prodOnToProd S T
  inv_hom_id := prodOnToProd_comp_prodToProdOn S T

/-- The forward morphism of `prodIso S T` is `prodToProdOn S T`. -/
@[simp]
theorem prodIso_hom (S : Set X) (T : Set Y) : (prodIso S T).hom = prodToProdOn S T := by rfl

/-- The inverse morphism of `prodIso S T` is `prodOnToProd S T`. -/
@[simp]
theorem prodIso_inv (S : Set X) (T : Set Y) : (prodIso S T).inv = prodOnToProd S T := by rfl

end ProductGrpd

end FundamentalGroupoidOn

end PaperLib

end

end
