/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicTopology.Reedy.LatchingMatching
public import PaperLib.AlgebraicTopology.SimplicialObject.Skeletal
public import TauCeti.AlgebraicTopology.SimplicialObject.Matching

import PaperLib.AlgebraicTopology.Reedy.Orthogonal

/-!
# Kan-Extension Cofinality and Simplicial Skeleton–Coskeleton Comparison

This module establishes reflectivity, coreflectivity, finality, and initiality of latching and
matching category embeddings into strict-degree comma categories of an arbitrary Reedy structure,
deduces the canonical comparison isomorphisms between Reedy latching/matching objects and pointwise
Kan-extension (co)limits from lower degrees, and identifies simplicial skeleta and coskeleta in
degree `n + 1` with the Reedy latching and matching objects on `SimplexCategoryᵒᵖ`. All results are
proved under standard Lean axioms.

## Main definitions

* `PaperLib.HomotopicalAlgebra.ReedyStructure.latchingToCostructuredArrow`,
  `PaperLib.HomotopicalAlgebra.ReedyStructure.latchingReflector`,
  `PaperLib.HomotopicalAlgebra.ReedyStructure.latchingReflectorAdjunction`,
  `PaperLib.HomotopicalAlgebra.ReedyStructure.reflectiveLatchingToCostructuredArrow`,
  `PaperLib.HomotopicalAlgebra.ReedyStructure.latchingObjIsoKanColimit`:
  reflective full embedding into `CostructuredArrow (r.degLT (r.deg x)).ι x` and colimit
  comparison isomorphism with `latchingObj W₂ F x`.
* `PaperLib.HomotopicalAlgebra.ReedyStructure.matchingToStructuredArrow`,
  `PaperLib.HomotopicalAlgebra.ReedyStructure.matchingCoreflector`,
  `PaperLib.HomotopicalAlgebra.ReedyStructure.matchingCoreflectorAdjunction`,
  `PaperLib.HomotopicalAlgebra.ReedyStructure.coreflectiveMatchingToStructuredArrow`,
  `PaperLib.HomotopicalAlgebra.ReedyStructure.matchingObjIsoKanLimit`:
  coreflective full embedding into `StructuredArrow x (r.degLT (r.deg x)).ι` and limit comparison
  isomorphism with `matchingObj W₁ F x`.
* `PaperLib.CategoryTheory.SimplicialObject.truncatedOpEquivDegLT`,
  `PaperLib.CategoryTheory.SimplicialObject.costructuredArrowTruncatedEquivDegLT`,
  `PaperLib.CategoryTheory.SimplicialObject.structuredArrowTruncatedEquivDegLT`,
  `PaperLib.CategoryTheory.SimplicialObject.reedyLatchingObjIso`,
  `PaperLib.CategoryTheory.SimplicialObject.reedyMatchingObjIso`,
  `PaperLib.CategoryTheory.SimplicialObject.reedyLatchingObjZeroIso`,
  `PaperLib.CategoryTheory.SimplicialObject.reedyMatchingObjZeroIso`:
  comma-category equivalences for `n`-truncated simplicial objects, canonical isomorphisms
  `((sk n).obj X) _⦋n + 1⦌ ≅ latchingObj ...` and `((cosk n).obj X) _⦋n + 1⦌ ≅ matchingObj ...`,
  and degree-`1` (`n = 0`) identifications with `X _⦋0⦌` and `X _⦋0⦌ ⨯ X _⦋0⦌`.

## Main results

* `PaperLib.HomotopicalAlgebra.ReedyStructure.final_latchingToCostructuredArrow`,
  `PaperLib.HomotopicalAlgebra.ReedyStructure.hasColimit_latchingDiagram_iff`,
  `PaperLib.HomotopicalAlgebra.ReedyStructure.latchingObjIsoKanColimit_inv_latchingMap`:
  finality of the latching embedding and Kan-extension colimit comparison intertwining the latching
  morphism.
* `PaperLib.HomotopicalAlgebra.ReedyStructure.initial_matchingToStructuredArrow`,
  `PaperLib.HomotopicalAlgebra.ReedyStructure.hasLimit_matchingDiagram_iff`,
  `PaperLib.HomotopicalAlgebra.ReedyStructure.matchingMap_matchingObjIsoKanLimit_hom`:
  initiality of the matching embedding and Kan-extension limit comparison intertwining the matching
  morphism.
* `PaperLib.CategoryTheory.SimplicialObject.reedyLatchingObjIso_inv_latchingMap`,
  `PaperLib.CategoryTheory.SimplicialObject.matchingMap_reedyMatchingObjIso_hom`,
  `PaperLib.CategoryTheory.SimplicialObject.isIso_reedyLatchingMap_zero_iff`,
  `PaperLib.CategoryTheory.SimplicialObject.epi_reedyMatchingMap_zero_iff`,
  `PaperLib.CategoryTheory.SimplicialObject.reedySimplicialBoolDichotomy`:
  simplicial skeleton/coskeleton comparison, degree-`1` characterizations, and `[Nontrivial]`
  separation witnesses on `Bool`.

## References

* Philip S. Hirschhorn, *Model Categories and Their Localizations*, Mathematical Surveys and
  Monographs, vol. 99, American Mathematical Society, 2003, doi:10.1090/surv/099.
-/

open CategoryTheory Limits Opposite HomotopicalAlgebra

public section

namespace PaperLib

namespace HomotopicalAlgebra.ReedyStructure

universe v₁ u₁ v₂ u₂

/-! ### Reflectivity, coreflectivity, finality, and initiality
(`\label{thm:simplicial_set_reedy_kan_cofinality}`) -/

section KanCofinality

variable {C : Type u₁} [Category.{v₁} C]
  {W₁ W₂ : MorphismProperty C} [W₁.IsMultiplicative] [W₂.IsMultiplicative]
  {α : Type*} [LinearOrder α] [OrderBot α] [SuccOrder α] [WellFoundedLT α]
  (r : ReedyStructure W₁ W₂ α) (x : C)

/-- Canonical full embedding `LatchingCategory W₂ x ⥤ CostructuredArrow (r.degLT (r.deg x)).ι x`. -/
@[expose, simps] def latchingToCostructuredArrow :
    LatchingCategory W₂ x ⥤ CostructuredArrow (r.degLT (r.deg x)).ι x where
  obj u := CostructuredArrow.mk (S := (r.degLT (r.deg x)).ι) (T := x)
    (Y := (⟨u.obj.left, r.latching_deg_lt u⟩ : (r.degLT (r.deg x)).FullSubcategory)) u.obj.hom
  map k := CostructuredArrow.homMk (ObjectProperty.homMk k.hom.left) (Over.w k.hom)

/-- Unfolding equation for `ReedyStructure.latchingToCostructuredArrow`. -/
lemma latchingToCostructuredArrow_def :
    latchingToCostructuredArrow r x =
      { obj := fun u ↦ CostructuredArrow.mk (S := (r.degLT (r.deg x)).ι) (T := x)
          (Y := (⟨u.obj.left, r.latching_deg_lt u⟩ : (r.degLT (r.deg x)).FullSubcategory))
          u.obj.hom
        map := fun k ↦ CostructuredArrow.homMk (ObjectProperty.homMk k.hom.left) (Over.w k.hom) } :=
  rfl

/-- Full faithfulness data for `latchingToCostructuredArrow r x`. -/
def fullyFaithfulLatchingToCostructuredArrow :
    (latchingToCostructuredArrow r x).FullyFaithful where
  preimage φ := ObjectProperty.homMk (Over.homMk φ.left.hom (CostructuredArrow.w φ))
  map_preimage _ := CostructuredArrow.hom_ext _ _ (ObjectProperty.hom_ext _ rfl)
  preimage_map _ := ObjectProperty.hom_ext _ (Over.OverMorphism.ext rfl)

/-- `latchingToCostructuredArrow r x` is full. -/
instance instFullLatchingToCostructuredArrow : (latchingToCostructuredArrow r x).Full :=
  (fullyFaithfulLatchingToCostructuredArrow r x).full

/-- `latchingToCostructuredArrow r x` is faithful. -/
instance instFaithfulLatchingToCostructuredArrow : (latchingToCostructuredArrow r x).Faithful :=
  (fullyFaithfulLatchingToCostructuredArrow r x).faithful

private lemma latchingReflector_obj_prop (a : CostructuredArrow (r.degLT (r.deg x)).ι x) :
    latchingObjProp W₂ x (Over.mk (r.mapFactorizationData a.hom).p) :=
  (mem_latchingObjProp_iff_deg_lt r (f := Over.mk (r.mapFactorizationData a.hom).p)
    (r.mapFactorizationData a.hom).hp).mpr
    (lt_of_le_of_lt (r.le₁ (r.mapFactorizationData a.hom).i (r.mapFactorizationData a.hom).hi)
      a.left.property)

private noncomputable abbrev latchingReflectorObj (a : CostructuredArrow (r.degLT (r.deg x)).ι x) :
    LatchingCategory W₂ x :=
  ⟨Over.mk (r.mapFactorizationData a.hom).p, latchingReflector_obj_prop r x a⟩

private noncomputable def latchingReflectorHomEquiv
    (a : CostructuredArrow (r.degLT (r.deg x)).ι x) (u : LatchingCategory W₂ x) :
    (latchingReflectorObj r x a ⟶ u) ≃ (a ⟶ (latchingToCostructuredArrow r x).obj u) := by
  have huniq := r.hasUniqueLiftingProperty _ _ (r.mapFactorizationData a.hom).hi u.property.1
  have hlift := huniq.toHasLiftingProperty
  exact
    { toFun := fun k ↦ CostructuredArrow.homMk (S := (r.degLT (r.deg x)).ι) (T := x)
        (f := a) (f' := (latchingToCostructuredArrow r x).obj u)
        (ObjectProperty.homMk ((r.mapFactorizationData a.hom).i ≫ k.hom.left)) (by
          have hw : k.hom.left ≫ u.obj.hom = (r.mapFactorizationData a.hom).p := Over.w k.hom
          change ((r.mapFactorizationData a.hom).i ≫ k.hom.left) ≫ u.obj.hom = a.hom
          rw [Category.assoc, hw, (r.mapFactorizationData a.hom).fac])
      invFun := fun φ ↦
        let sq : CommSq φ.left.hom (r.mapFactorizationData a.hom).i u.obj.hom
            (r.mapFactorizationData a.hom).p :=
          ⟨(CostructuredArrow.w φ).trans (r.mapFactorizationData a.hom).fac.symm⟩
        have : sq.HasLift := hlift.sq_hasLift sq
        ObjectProperty.homMk (Over.homMk sq.lift sq.fac_right)
      left_inv := fun k ↦ ObjectProperty.hom_ext _ <| Over.OverMorphism.ext <| by
        have hw : k.hom.left ≫ u.obj.hom = (r.mapFactorizationData a.hom).p := Over.w k.hom
        let sq : CommSq ((r.mapFactorizationData a.hom).i ≫ k.hom.left)
            (r.mapFactorizationData a.hom).i u.obj.hom (r.mapFactorizationData a.hom).p :=
          ⟨by rw [Category.assoc, hw]⟩
        have : sq.HasLift := hlift.sq_hasLift sq
        exact HasUniqueLiftingProperty.lift_eq_of_fac sq sq.lift k.hom.left
          sq.fac_left sq.fac_right rfl hw
      right_inv := fun φ ↦ CostructuredArrow.hom_ext _ _ <| ObjectProperty.hom_ext _ <| by
        let sq : CommSq φ.left.hom (r.mapFactorizationData a.hom).i u.obj.hom
            (r.mapFactorizationData a.hom).p :=
          ⟨(CostructuredArrow.w φ).trans (r.mapFactorizationData a.hom).fac.symm⟩
        have : sq.HasLift := hlift.sq_hasLift sq
        exact sq.fac_left }

private lemma latchingReflectorHomEquiv_naturality
    (a : CostructuredArrow (r.degLT (r.deg x)).ι x) {u v : LatchingCategory W₂ x}
    (g : u ⟶ v) (h : latchingReflectorObj r x a ⟶ u) :
    latchingReflectorHomEquiv r x a v (h ≫ g) =
      latchingReflectorHomEquiv r x a u h ≫ (latchingToCostructuredArrow r x).map g :=
  CostructuredArrow.hom_ext _ _ <| ObjectProperty.hom_ext _ <|
    (Category.assoc (r.mapFactorizationData a.hom).i h.hom.left g.hom.left).symm

/-- Left adjoint reflector `CostructuredArrow (r.degLT (r.deg x)).ι x ⥤ LatchingCategory W₂ x`
sending `a` to `Over.mk (r.mapFactorizationData a.hom).p` via unique Reedy diagonal lifting. -/
noncomputable def latchingReflector :
    CostructuredArrow (r.degLT (r.deg x)).ι x ⥤ LatchingCategory W₂ x :=
  Adjunction.leftAdjointOfEquiv (latchingReflectorHomEquiv r x)
    (fun a _ _ g h ↦ latchingReflectorHomEquiv_naturality r x a g h)

/-- On objects, `latchingReflector r x` takes `a` to `Over.mk (r.mapFactorizationData a.hom).p`. -/
@[simp] lemma latchingReflector_obj_obj (a : CostructuredArrow (r.degLT (r.deg x)).ι x) :
    ((latchingReflector r x).obj a).obj = Over.mk (r.mapFactorizationData a.hom).p := by rfl

/-- Underlying object of `(latchingReflector r x).obj a` is `(r.mapFactorizationData a.hom).Z`. -/
lemma latchingReflector_obj_left (a : CostructuredArrow (r.degLT (r.deg x)).ι x) :
    ((latchingReflector r x).obj a).obj.left = (r.mapFactorizationData a.hom).Z := by rfl

/-- The reflection adjunction `latchingReflector r x ⊣ latchingToCostructuredArrow r x`. -/
noncomputable def latchingReflectorAdjunction :
    latchingReflector r x ⊣ latchingToCostructuredArrow r x :=
  Adjunction.adjunctionOfEquivLeft (latchingReflectorHomEquiv r x)
    (fun a _ _ g h ↦ latchingReflectorHomEquiv_naturality r x a g h)

/-- The unit component of `latchingReflectorAdjunction r x` at `a` acts on the underlying object in
`C` as the inverse Reedy factor `(r.mapFactorizationData a.hom).i`. -/
@[reassoc] lemma latchingReflectorAdjunction_unit_app_left_hom_comp_eqToHom
    (a : CostructuredArrow (r.degLT (r.deg x)).ι x) :
    (((latchingReflectorAdjunction r x).unit.app a).left.hom :
      a.left.obj ⟶ ((latchingReflector r x).obj a).obj.left) ≫
      eqToHom (latchingReflector_obj_left r x a) = (r.mapFactorizationData a.hom).i := by
  change ((r.mapFactorizationData a.hom).i ≫ 𝟙 _) ≫ 𝟙 _ = _; rw [Category.comp_id, Category.comp_id]

/-- Explicit formula for the underlying `C`-morphism of `(latchingReflectorAdjunction r x).unit`. -/
@[simp] lemma latchingReflectorAdjunction_unit_app_left_hom
    (a : CostructuredArrow (r.degLT (r.deg x)).ι x) :
    (((latchingReflectorAdjunction r x).unit.app a).left.hom :
      a.left.obj ⟶ ((latchingReflector r x).obj a).obj.left) =
      (r.mapFactorizationData a.hom).i ≫ eqToHom (latchingReflector_obj_left r x a).symm := by rfl

/-- `latchingToCostructuredArrow r x` is a reflective subcategory inclusion. -/
@[instance_reducible] noncomputable def reflectiveLatchingToCostructuredArrow :
    Reflective (latchingToCostructuredArrow r x) :=
  { L := latchingReflector r x, adj := latchingReflectorAdjunction r x }

/-- `Reflective` instance on `latchingToCostructuredArrow r x`. -/
noncomputable instance instReflectiveLatchingToCostructuredArrow :
    Reflective (latchingToCostructuredArrow r x) := reflectiveLatchingToCostructuredArrow r x

/-- `latchingToCostructuredArrow r x` is a right adjoint functor. -/
theorem isRightAdjoint_latchingToCostructuredArrow :
    (latchingToCostructuredArrow r x).IsRightAdjoint :=
  (latchingReflectorAdjunction r x).isRightAdjoint

/-- Every latching embedding `latchingToCostructuredArrow r x` is a final functor. -/
theorem final_latchingToCostructuredArrow : Functor.Final (latchingToCostructuredArrow r x) :=
  Functor.final_of_adjunction (latchingReflectorAdjunction r x)

/-- `Functor.Final` instance on `latchingToCostructuredArrow r x`. -/
instance instFinalLatchingToCostructuredArrow : Functor.Final (latchingToCostructuredArrow r x) :=
  final_latchingToCostructuredArrow r x

/-- Canonical full embedding `MatchingCategory W₁ x ⥤ StructuredArrow x (r.degLT (r.deg x)).ι`. -/
@[expose, simps] def matchingToStructuredArrow :
    MatchingCategory W₁ x ⥤ StructuredArrow x (r.degLT (r.deg x)).ι where
  obj u := StructuredArrow.mk (S := x) (T := (r.degLT (r.deg x)).ι)
    (Y := (⟨u.obj.right, r.matching_deg_lt u⟩ : (r.degLT (r.deg x)).FullSubcategory)) u.obj.hom
  map k := StructuredArrow.homMk (ObjectProperty.homMk k.hom.right) (Under.w k.hom)

/-- Unfolding equation for `ReedyStructure.matchingToStructuredArrow`. -/
lemma matchingToStructuredArrow_def :
    matchingToStructuredArrow r x =
      { obj := fun u ↦ StructuredArrow.mk (S := x) (T := (r.degLT (r.deg x)).ι)
          (Y := (⟨u.obj.right, r.matching_deg_lt u⟩ : (r.degLT (r.deg x)).FullSubcategory))
          u.obj.hom
        map := fun k ↦ StructuredArrow.homMk (ObjectProperty.homMk k.hom.right) (Under.w k.hom) } :=
  rfl

/-- Full faithfulness data for `matchingToStructuredArrow r x`. -/
def fullyFaithfulMatchingToStructuredArrow :
    (matchingToStructuredArrow r x).FullyFaithful where
  preimage φ := ObjectProperty.homMk (Under.homMk φ.right.hom (StructuredArrow.w φ))
  map_preimage _ := StructuredArrow.hom_ext _ _ (ObjectProperty.hom_ext _ rfl)
  preimage_map _ := ObjectProperty.hom_ext _ (Under.UnderMorphism.ext rfl)

/-- `matchingToStructuredArrow r x` is full. -/
instance instFullMatchingToStructuredArrow : (matchingToStructuredArrow r x).Full :=
  (fullyFaithfulMatchingToStructuredArrow r x).full

/-- `matchingToStructuredArrow r x` is faithful. -/
instance instFaithfulMatchingToStructuredArrow : (matchingToStructuredArrow r x).Faithful :=
  (fullyFaithfulMatchingToStructuredArrow r x).faithful

private lemma matchingCoreflector_obj_prop (a : StructuredArrow x (r.degLT (r.deg x)).ι) :
    matchingObjProp W₁ x (Under.mk (r.mapFactorizationData a.hom).i) :=
  (mem_matchingObjProp_iff_deg_lt r (f := Under.mk (r.mapFactorizationData a.hom).i)
    (r.mapFactorizationData a.hom).hi).mpr
    (lt_of_le_of_lt (r.le₂ (r.mapFactorizationData a.hom).p (r.mapFactorizationData a.hom).hp)
      a.right.property)

private noncomputable abbrev matchingCoreflectorObj
    (a : StructuredArrow x (r.degLT (r.deg x)).ι) : MatchingCategory W₁ x :=
  ⟨Under.mk (r.mapFactorizationData a.hom).i, matchingCoreflector_obj_prop r x a⟩

private noncomputable def matchingCoreflectorHomEquiv
    (u : MatchingCategory W₁ x) (a : StructuredArrow x (r.degLT (r.deg x)).ι) :
    ((matchingToStructuredArrow r x).obj u ⟶ a) ≃ (u ⟶ matchingCoreflectorObj r x a) := by
  have huniq := r.hasUniqueLiftingProperty _ _ u.property.1 (r.mapFactorizationData a.hom).hp
  have hlift := huniq.toHasLiftingProperty
  exact
    { toFun := fun φ ↦
        let sq : CommSq (r.mapFactorizationData a.hom).i u.obj.hom
            (r.mapFactorizationData a.hom).p φ.right.hom :=
          ⟨(r.mapFactorizationData a.hom).fac.trans (StructuredArrow.w φ).symm⟩
        have : sq.HasLift := hlift.sq_hasLift sq
        ObjectProperty.homMk (Under.homMk sq.lift sq.fac_left)
      invFun := fun k ↦ StructuredArrow.homMk (S := x) (T := (r.degLT (r.deg x)).ι)
        (f := (matchingToStructuredArrow r x).obj u) (f' := a)
        (ObjectProperty.homMk (k.hom.right ≫ (r.mapFactorizationData a.hom).p)) (by
          have hw : u.obj.hom ≫ k.hom.right = (r.mapFactorizationData a.hom).i := Under.w k.hom
          change u.obj.hom ≫ k.hom.right ≫ (r.mapFactorizationData a.hom).p = a.hom
          rw [← Category.assoc, hw, (r.mapFactorizationData a.hom).fac])
      left_inv := fun φ ↦ StructuredArrow.hom_ext _ _ <| ObjectProperty.hom_ext _ <| by
        let sq : CommSq (r.mapFactorizationData a.hom).i u.obj.hom
            (r.mapFactorizationData a.hom).p φ.right.hom :=
          ⟨(r.mapFactorizationData a.hom).fac.trans (StructuredArrow.w φ).symm⟩
        have : sq.HasLift := hlift.sq_hasLift sq
        exact sq.fac_right
      right_inv := fun k ↦ ObjectProperty.hom_ext _ <| Under.UnderMorphism.ext <| by
        have hw : u.obj.hom ≫ k.hom.right = (r.mapFactorizationData a.hom).i := Under.w k.hom
        let sq : CommSq (r.mapFactorizationData a.hom).i u.obj.hom
            (r.mapFactorizationData a.hom).p (k.hom.right ≫ (r.mapFactorizationData a.hom).p) :=
          ⟨by rw [← Category.assoc, hw]⟩
        have : sq.HasLift := hlift.sq_hasLift sq
        exact HasUniqueLiftingProperty.lift_eq_of_fac sq sq.lift k.hom.right
          sq.fac_left sq.fac_right hw rfl }

private lemma matchingCoreflectorHomEquiv_naturality
    {u' u : MatchingCategory W₁ x} (a : StructuredArrow x (r.degLT (r.deg x)).ι)
    (f : u' ⟶ u) (g : (matchingToStructuredArrow r x).obj u ⟶ a) :
    matchingCoreflectorHomEquiv r x u' a ((matchingToStructuredArrow r x).map f ≫ g) =
      f ≫ matchingCoreflectorHomEquiv r x u a g :=
  ObjectProperty.hom_ext _ <| Under.UnderMorphism.ext <| by
    have huniq' := r.hasUniqueLiftingProperty _ _ u'.property.1 (r.mapFactorizationData a.hom).hp
    have hlift' := huniq'.toHasLiftingProperty
    have hlift := r.hasLiftingProperty _ _ u.property.1 (r.mapFactorizationData a.hom).hp
    let sq' : CommSq (r.mapFactorizationData a.hom).i u'.obj.hom
        (r.mapFactorizationData a.hom).p (f.hom.right ≫ g.right.hom) :=
      ⟨(r.mapFactorizationData a.hom).fac.trans
        (StructuredArrow.w ((matchingToStructuredArrow r x).map f ≫ g)).symm⟩
    let sq : CommSq (r.mapFactorizationData a.hom).i u.obj.hom
        (r.mapFactorizationData a.hom).p g.right.hom :=
      ⟨(r.mapFactorizationData a.hom).fac.trans (StructuredArrow.w g).symm⟩
    have : sq'.HasLift := hlift'.sq_hasLift sq'
    have : sq.HasLift := hlift.sq_hasLift sq
    exact HasUniqueLiftingProperty.lift_eq_of_fac sq' sq'.lift (f.hom.right ≫ sq.lift)
      sq'.fac_left sq'.fac_right
      (by rw [← Category.assoc, Under.w f.hom, sq.fac_left])
      (by rw [Category.assoc, sq.fac_right])

/-- Right adjoint coreflector `StructuredArrow x (r.degLT (r.deg x)).ι ⥤ MatchingCategory W₁ x`
sending `a` to `Under.mk (r.mapFactorizationData a.hom).i` via unique Reedy diagonal lifting. -/
noncomputable def matchingCoreflector :
    StructuredArrow x (r.degLT (r.deg x)).ι ⥤ MatchingCategory W₁ x :=
  Adjunction.rightAdjointOfEquiv (matchingCoreflectorHomEquiv r x)
    (fun _ _ a f g ↦ matchingCoreflectorHomEquiv_naturality r x a f g)

/-- `matchingCoreflector r x` sends `a` to `Under.mk (r.mapFactorizationData a.hom).i`. -/
@[simp] lemma matchingCoreflector_obj_obj (a : StructuredArrow x (r.degLT (r.deg x)).ι) :
    ((matchingCoreflector r x).obj a).obj = Under.mk (r.mapFactorizationData a.hom).i := by rfl

/-- Underlying object of `(matchingCoreflector r x).obj a` is `(r.mapFactorizationData a.hom).Z`. -/
lemma matchingCoreflector_obj_right (a : StructuredArrow x (r.degLT (r.deg x)).ι) :
    ((matchingCoreflector r x).obj a).obj.right = (r.mapFactorizationData a.hom).Z := by rfl

/-- The coreflection adjunction `matchingToStructuredArrow r x ⊣ matchingCoreflector r x`. -/
noncomputable def matchingCoreflectorAdjunction :
    matchingToStructuredArrow r x ⊣ matchingCoreflector r x :=
  Adjunction.adjunctionOfEquivRight (matchingCoreflectorHomEquiv r x)
    (fun _ _ a f g ↦ matchingCoreflectorHomEquiv_naturality r x a f g)

/-- The counit component of `matchingCoreflectorAdjunction r x` at `a` acts on the underlying
object in `C` as the direct Reedy factor `(r.mapFactorizationData a.hom).p`. -/
@[reassoc] lemma eqToHom_comp_matchingCoreflectorAdjunction_counit_app_right_hom
    (a : StructuredArrow x (r.degLT (r.deg x)).ι) :
    eqToHom (matchingCoreflector_obj_right r x a).symm ≫
      (((matchingCoreflectorAdjunction r x).counit.app a).right.hom :
        ((matchingCoreflector r x).obj a).obj.right ⟶ a.right.obj) =
      (r.mapFactorizationData a.hom).p := by
  change 𝟙 _ ≫ 𝟙 _ ≫ (r.mapFactorizationData a.hom).p = _; rw [Category.id_comp, Category.id_comp]

/-- Explicit formula for the underlying `C`-morphism of
`(matchingCoreflectorAdjunction r x).counit`. -/
@[simp] lemma matchingCoreflectorAdjunction_counit_app_right_hom
    (a : StructuredArrow x (r.degLT (r.deg x)).ι) :
    (((matchingCoreflectorAdjunction r x).counit.app a).right.hom :
      ((matchingCoreflector r x).obj a).obj.right ⟶ a.right.obj) =
      eqToHom (matchingCoreflector_obj_right r x a) ≫ (r.mapFactorizationData a.hom).p := by rfl

/-- `matchingToStructuredArrow r x` is a coreflective subcategory inclusion. -/
@[instance_reducible] noncomputable def coreflectiveMatchingToStructuredArrow :
    Coreflective (matchingToStructuredArrow r x) :=
  { R := matchingCoreflector r x, adj := matchingCoreflectorAdjunction r x }

/-- `Coreflective` instance on `matchingToStructuredArrow r x`. -/
noncomputable instance instCoreflectiveMatchingToStructuredArrow :
    Coreflective (matchingToStructuredArrow r x) := coreflectiveMatchingToStructuredArrow r x

/-- `matchingToStructuredArrow r x` is a left adjoint functor. -/
theorem isLeftAdjoint_matchingToStructuredArrow :
    (matchingToStructuredArrow r x).IsLeftAdjoint :=
  (matchingCoreflectorAdjunction r x).isLeftAdjoint

/-- Every matching embedding `matchingToStructuredArrow r x` is an initial functor. -/
theorem initial_matchingToStructuredArrow : Functor.Initial (matchingToStructuredArrow r x) :=
  Functor.initial_of_adjunction (matchingCoreflectorAdjunction r x)

/-- `Functor.Initial` instance on `matchingToStructuredArrow r x`. -/
instance instInitialMatchingToStructuredArrow : Functor.Initial (matchingToStructuredArrow r x) :=
  initial_matchingToStructuredArrow r x

/-! ### Kan-extension colimit and limit comparison
(`\label{thm:simplicial_set_reedy_kan_cofinality}`) -/

section Comparison

variable {D : Type u₂} [Category.{v₂} D]

/-- Mutual colimit existence across `latchingToCostructuredArrow r x` for any
`F₀ : (r.degLT (r.deg x)).FullSubcategory ⥤ D`. -/
theorem hasColimit_costructuredArrow_proj_iff (F₀ : (r.degLT (r.deg x)).FullSubcategory ⥤ D) :
    HasColimit (latchingToCostructuredArrow r x ⋙
        CostructuredArrow.proj (r.degLT (r.deg x)).ι x ⋙ F₀) ↔
      HasColimit (CostructuredArrow.proj (r.degLT (r.deg x)).ι x ⋙ F₀) :=
  Functor.Final.hasColimit_comp_iff (latchingToCostructuredArrow r x)

/-- Finality isomorphism identifying the colimit of `F₀` over `LatchingCategory W₂ x` with its
pointwise left Kan-extension colimit over `CostructuredArrow (r.degLT (r.deg x)).ι x`. -/
noncomputable def latchingToCostructuredArrowColimitIso
    (F₀ : (r.degLT (r.deg x)).FullSubcategory ⥤ D)
    [HasColimit (CostructuredArrow.proj (r.degLT (r.deg x)).ι x ⋙ F₀)] :
    colimit (latchingToCostructuredArrow r x ⋙
        (CostructuredArrow.proj (r.degLT (r.deg x)).ι x ⋙ F₀)) ≅
      colimit (CostructuredArrow.proj (r.degLT (r.deg x)).ι x ⋙ F₀) :=
  Functor.Final.colimitIso (latchingToCostructuredArrow r x)
    (CostructuredArrow.proj (r.degLT (r.deg x)).ι x ⋙ F₀)

/-- For `F : C ⥤ D`, `latchingDiagram W₂ F x` has a colimit iff the pointwise left Kan-extension
diagram from `r.degLT (r.deg x)` at `x` has a colimit. -/
theorem hasColimit_latchingDiagram_iff (F : C ⥤ D) :
    HasColimit (latchingDiagram W₂ F x) ↔
      HasColimit (CostructuredArrow.proj (r.degLT (r.deg x)).ι x ⋙ (r.degLT (r.deg x)).ι ⋙ F) :=
  Functor.Final.hasColimit_comp_iff (latchingToCostructuredArrow r x)
    (G := CostructuredArrow.proj (r.degLT (r.deg x)).ι x ⋙ (r.degLT (r.deg x)).ι ⋙ F)

/-- Existence of the pointwise left Kan-extension colimit at `x` gives the latching colimit. -/
theorem hasColimit_latchingDiagram_of_hasColimit_costructuredArrow (F : C ⥤ D)
    [HasColimit (CostructuredArrow.proj (r.degLT (r.deg x)).ι x ⋙ (r.degLT (r.deg x)).ι ⋙ F)] :
    HasColimit (latchingDiagram W₂ F x) := (hasColimit_latchingDiagram_iff r x F).mpr inferInstance

/-- `HasColimit (latchingDiagram W₂ F x)` implies existence of the Kan-extension colimit at `x`. -/
theorem hasColimit_costructuredArrow_of_hasColimit_latchingDiagram (F : C ⥤ D)
    [HasColimit (latchingDiagram W₂ F x)] :
    HasColimit (CostructuredArrow.proj (r.degLT (r.deg x)).ι x ⋙ (r.degLT (r.deg x)).ι ⋙ F) :=
  (hasColimit_latchingDiagram_iff r x F).mp inferInstance

/-- Canonical isomorphism identifying `latchingObj W₂ F x` with the pointwise left Kan-extension
colimit at `x`. -/
noncomputable def latchingObjIsoKanColimit (F : C ⥤ D)
    [HasColimit (CostructuredArrow.proj (r.degLT (r.deg x)).ι x ⋙ (r.degLT (r.deg x)).ι ⋙ F)]
    [HasColimit (latchingDiagram W₂ F x)] :
    latchingObj W₂ F x ≅
      colimit (CostructuredArrow.proj (r.degLT (r.deg x)).ι x ⋙ (r.degLT (r.deg x)).ι ⋙ F) :=
  (colimit.isColimit (latchingDiagram W₂ F x)).coconePointUniqueUpToIso
    ((Functor.Final.isColimitWhiskerEquiv (latchingToCostructuredArrow r x)
      (colimit.cocone (CostructuredArrow.proj (r.degLT (r.deg x)).ι x ⋙
        (r.degLT (r.deg x)).ι ⋙ F))).symm (colimit.isColimit _))

/-- `(latchingObjIsoKanColimit r x F).hom` maps latching coprojections to Kan coprojections. -/
@[reassoc (attr := simp)] lemma ι_latchingObjIsoKanColimit_hom (F : C ⥤ D)
    [HasColimit (CostructuredArrow.proj (r.degLT (r.deg x)).ι x ⋙ (r.degLT (r.deg x)).ι ⋙ F)]
    [HasColimit (latchingDiagram W₂ F x)] (u : LatchingCategory W₂ x) :
    colimit.ι (latchingDiagram W₂ F x) u ≫ (latchingObjIsoKanColimit r x F).hom =
      colimit.ι (CostructuredArrow.proj (r.degLT (r.deg x)).ι x ⋙ (r.degLT (r.deg x)).ι ⋙ F)
        ((latchingToCostructuredArrow r x).obj u) :=
  (colimit.isColimit (latchingDiagram W₂ F x)).comp_coconePointUniqueUpToIso_hom _ u

/-- `(latchingObjIsoKanColimit r x F).inv` maps Kan coprojections to latching coprojections. -/
@[reassoc (attr := simp)] lemma ι_latchingObjIsoKanColimit_inv (F : C ⥤ D)
    [HasColimit (CostructuredArrow.proj (r.degLT (r.deg x)).ι x ⋙ (r.degLT (r.deg x)).ι ⋙ F)]
    [HasColimit (latchingDiagram W₂ F x)] (u : LatchingCategory W₂ x) :
    colimit.ι (CostructuredArrow.proj (r.degLT (r.deg x)).ι x ⋙ (r.degLT (r.deg x)).ι ⋙ F)
        ((latchingToCostructuredArrow r x).obj u) ≫
      (latchingObjIsoKanColimit r x F).inv = colimit.ι (latchingDiagram W₂ F x) u :=
  ((Functor.Final.isColimitWhiskerEquiv (latchingToCostructuredArrow r x)
    (colimit.cocone _)).symm (colimit.isColimit _)).comp_coconePointUniqueUpToIso_hom
    (colimit.isColimit (latchingDiagram W₂ F x)) u

/-- Under `latchingObjIsoKanColimit`, `latchingMap W₂ F x` identifies with the canonical morphism
from the pointwise left Kan-extension colimit at `x` to `F.obj x`. -/
@[reassoc (attr := simp)] lemma latchingObjIsoKanColimit_inv_latchingMap (F : C ⥤ D)
    [HasColimit (CostructuredArrow.proj (r.degLT (r.deg x)).ι x ⋙ (r.degLT (r.deg x)).ι ⋙ F)]
    [HasColimit (latchingDiagram W₂ F x)] :
    (latchingObjIsoKanColimit r x F).inv ≫ latchingMap W₂ F x =
      colimit.desc (CostructuredArrow.proj (r.degLT (r.deg x)).ι x ⋙ (r.degLT (r.deg x)).ι ⋙ F)
        ((Functor.LeftExtension.mk _ (𝟙 ((r.degLT (r.deg x)).ι ⋙ F))).coconeAt x) := by
  rw [Iso.inv_comp_eq]; apply latchingObj_hom_ext; intro u
  rw [ι_latchingMap, ι_latchingObjIsoKanColimit_hom_assoc]
  have hd := colimit.ι_desc
    ((Functor.LeftExtension.mk _ (𝟙 ((r.degLT (r.deg x)).ι ⋙ F))).coconeAt x)
    ((latchingToCostructuredArrow r x).obj u)
  dsimp [Functor.LeftExtension.coconeAt] at hd
  exact (hd.trans (Category.id_comp _)).symm

/-- Mutual limit existence across `matchingToStructuredArrow r x` for any
`F₀ : (r.degLT (r.deg x)).FullSubcategory ⥤ D`. -/
theorem hasLimit_structuredArrow_proj_iff (F₀ : (r.degLT (r.deg x)).FullSubcategory ⥤ D) :
    HasLimit (matchingToStructuredArrow r x ⋙
        StructuredArrow.proj x (r.degLT (r.deg x)).ι ⋙ F₀) ↔
      HasLimit (StructuredArrow.proj x (r.degLT (r.deg x)).ι ⋙ F₀) :=
  Functor.Initial.hasLimit_comp_iff (matchingToStructuredArrow r x)

/-- Initiality isomorphism identifying the limit of `F₀` over `MatchingCategory W₁ x` with its
pointwise right Kan-extension limit over `StructuredArrow x (r.degLT (r.deg x)).ι`. -/
noncomputable def matchingToStructuredArrowLimitIso
    (F₀ : (r.degLT (r.deg x)).FullSubcategory ⥤ D)
    [HasLimit (StructuredArrow.proj x (r.degLT (r.deg x)).ι ⋙ F₀)] :
    limit (matchingToStructuredArrow r x ⋙
        (StructuredArrow.proj x (r.degLT (r.deg x)).ι ⋙ F₀)) ≅
      limit (StructuredArrow.proj x (r.degLT (r.deg x)).ι ⋙ F₀) :=
  Functor.Initial.limitIso (matchingToStructuredArrow r x)
    (StructuredArrow.proj x (r.degLT (r.deg x)).ι ⋙ F₀)

/-- For `F : C ⥤ D`, `matchingDiagram W₁ F x` has a limit iff the pointwise right Kan-extension
diagram from `r.degLT (r.deg x)` at `x` has a limit. -/
theorem hasLimit_matchingDiagram_iff (F : C ⥤ D) :
    HasLimit (matchingDiagram W₁ F x) ↔
      HasLimit (StructuredArrow.proj x (r.degLT (r.deg x)).ι ⋙ (r.degLT (r.deg x)).ι ⋙ F) :=
  Functor.Initial.hasLimit_comp_iff (matchingToStructuredArrow r x)
    (G := StructuredArrow.proj x (r.degLT (r.deg x)).ι ⋙ (r.degLT (r.deg x)).ι ⋙ F)

/-- Existence of the pointwise right Kan-extension limit at `x` gives the matching limit. -/
theorem hasLimit_matchingDiagram_of_hasLimit_structuredArrow (F : C ⥤ D)
    [HasLimit (StructuredArrow.proj x (r.degLT (r.deg x)).ι ⋙ (r.degLT (r.deg x)).ι ⋙ F)] :
    HasLimit (matchingDiagram W₁ F x) := (hasLimit_matchingDiagram_iff r x F).mpr inferInstance

/-- `HasLimit (matchingDiagram W₁ F x)` implies existence of the Kan-extension limit at `x`. -/
theorem hasLimit_structuredArrow_of_hasLimit_matchingDiagram (F : C ⥤ D)
    [HasLimit (matchingDiagram W₁ F x)] :
    HasLimit (StructuredArrow.proj x (r.degLT (r.deg x)).ι ⋙ (r.degLT (r.deg x)).ι ⋙ F) :=
  (hasLimit_matchingDiagram_iff r x F).mp inferInstance

/-- Canonical isomorphism identifying `matchingObj W₁ F x` with the pointwise right Kan-extension
limit at `x`. -/
noncomputable def matchingObjIsoKanLimit (F : C ⥤ D)
    [HasLimit (StructuredArrow.proj x (r.degLT (r.deg x)).ι ⋙ (r.degLT (r.deg x)).ι ⋙ F)]
    [HasLimit (matchingDiagram W₁ F x)] :
    matchingObj W₁ F x ≅
      limit (StructuredArrow.proj x (r.degLT (r.deg x)).ι ⋙ (r.degLT (r.deg x)).ι ⋙ F) :=
  (limit.isLimit (matchingDiagram W₁ F x)).conePointUniqueUpToIso
    ((Functor.Initial.isLimitWhiskerEquiv (matchingToStructuredArrow r x)
      (limit.cone (StructuredArrow.proj x (r.degLT (r.deg x)).ι ⋙
        (r.degLT (r.deg x)).ι ⋙ F))).symm (limit.isLimit _))

/-- `(matchingObjIsoKanLimit r x F).inv` maps matching projections to Kan projections. -/
@[reassoc (attr := simp)] lemma matchingObjIsoKanLimit_inv_pi (F : C ⥤ D)
    [HasLimit (StructuredArrow.proj x (r.degLT (r.deg x)).ι ⋙ (r.degLT (r.deg x)).ι ⋙ F)]
    [HasLimit (matchingDiagram W₁ F x)] (u : MatchingCategory W₁ x) :
    (matchingObjIsoKanLimit r x F).inv ≫ limit.π (matchingDiagram W₁ F x) u =
      limit.π (StructuredArrow.proj x (r.degLT (r.deg x)).ι ⋙ (r.degLT (r.deg x)).ι ⋙ F)
        ((matchingToStructuredArrow r x).obj u) :=
  (limit.isLimit (matchingDiagram W₁ F x)).conePointUniqueUpToIso_inv_comp _ u

/-- `(matchingObjIsoKanLimit r x F).hom` maps Kan projections to matching projections. -/
@[reassoc (attr := simp)] lemma matchingObjIsoKanLimit_hom_pi (F : C ⥤ D)
    [HasLimit (StructuredArrow.proj x (r.degLT (r.deg x)).ι ⋙ (r.degLT (r.deg x)).ι ⋙ F)]
    [HasLimit (matchingDiagram W₁ F x)] (u : MatchingCategory W₁ x) :
    (matchingObjIsoKanLimit r x F).hom ≫
      limit.π (StructuredArrow.proj x (r.degLT (r.deg x)).ι ⋙ (r.degLT (r.deg x)).ι ⋙ F)
        ((matchingToStructuredArrow r x).obj u) = limit.π (matchingDiagram W₁ F x) u :=
  (limit.isLimit (matchingDiagram W₁ F x)).conePointUniqueUpToIso_hom_comp _ u

/-- Under `matchingObjIsoKanLimit`, `matchingMap W₁ F x` identifies with the canonical morphism
from `F.obj x` to the pointwise right Kan-extension limit at `x`. -/
@[reassoc (attr := simp)] lemma matchingMap_matchingObjIsoKanLimit_hom (F : C ⥤ D)
    [HasLimit (StructuredArrow.proj x (r.degLT (r.deg x)).ι ⋙ (r.degLT (r.deg x)).ι ⋙ F)]
    [HasLimit (matchingDiagram W₁ F x)] :
    matchingMap W₁ F x ≫ (matchingObjIsoKanLimit r x F).hom =
      limit.lift (StructuredArrow.proj x (r.degLT (r.deg x)).ι ⋙ (r.degLT (r.deg x)).ι ⋙ F)
        ((Functor.RightExtension.mk _ (𝟙 ((r.degLT (r.deg x)).ι ⋙ F))).coneAt x) := by
  rw [← Iso.eq_comp_inv]; apply matchingObj_hom_ext; intro u
  rw [matchingMap_π, Category.assoc, matchingObjIsoKanLimit_inv_pi]
  have hl := limit.lift_π
    ((Functor.RightExtension.mk _ (𝟙 ((r.degLT (r.deg x)).ι ⋙ F))).coneAt x)
    ((matchingToStructuredArrow r x).obj u)
  dsimp [Functor.RightExtension.coneAt] at hl
  exact (hl.trans (Category.comp_id _)).symm

end Comparison
end KanCofinality
end HomotopicalAlgebra.ReedyStructure

/-! ### Simplicial skeleton and coskeleton comparison
(`\label{cor:simplicial_set_reedy_simplicial_bridge}`) -/

section SimplicialComparisonSection

open SimplicialObject

namespace CategoryTheory.SimplicialObject

open scoped Simplicial

universe v u

section TruncatedDegLTEquivalences

variable (n : ℕ)

/-- Equivalence `(SimplexCategory.Truncated n)ᵒᵖ ≌
(SimplexCategory.reedyStructure.op.degLT (n + 1)).FullSubcategory` via `len ≤ n ↔ len < n + 1`. -/
@[expose, simps] def truncatedOpEquivDegLT :
    (SimplexCategory.Truncated n)ᵒᵖ ≌
      (SimplexCategory.reedyStructure.op.degLT (n + 1)).FullSubcategory where
  functor := { obj := fun a ↦ ⟨op a.unop.obj, Nat.lt_succ_of_le a.unop.property⟩
               map := fun φ ↦ ObjectProperty.homMk φ.unop.hom.op }
  inverse := { obj := fun b ↦ op ⟨b.obj.unop, Nat.le_of_lt_succ b.property⟩
               map := fun ψ ↦ (ObjectProperty.homMk ψ.hom.unop).op }
  unitIso := Iso.refl _
  counitIso := Iso.refl _

/-- Equivalence between `CostructuredArrow` over `(SimplexCategory.Truncated.inclusion n).op` and
over `(SimplexCategory.reedyStructure.op.degLT (n + 1)).ι` at `op ⦋n + 1⦌`. -/
@[expose, simps] def costructuredArrowTruncatedEquivDegLT :
    CostructuredArrow (SimplexCategory.Truncated.inclusion n).op (op ⦋n + 1⦌) ≌
      CostructuredArrow (SimplexCategory.reedyStructure.op.degLT (n + 1)).ι (op ⦋n + 1⦌) where
  functor :=
    { obj := fun f ↦ CostructuredArrow.mk (S := (SimplexCategory.reedyStructure.op.degLT (n + 1)).ι)
        (T := op ⦋n + 1⦌) (Y := ((truncatedOpEquivDegLT n).functor.obj f.left :
          (SimplexCategory.reedyStructure.op.degLT (n + 1)).FullSubcategory)) f.hom
      map := fun φ ↦ CostructuredArrow.homMk ((truncatedOpEquivDegLT n).functor.map φ.left)
        (CostructuredArrow.w φ) }
  inverse :=
    { obj := fun g ↦ CostructuredArrow.mk (S := (SimplexCategory.Truncated.inclusion n).op)
        (T := op ⦋n + 1⦌) (Y := (truncatedOpEquivDegLT n).inverse.obj g.left) g.hom
      map := fun ψ ↦ CostructuredArrow.homMk ((truncatedOpEquivDegLT n).inverse.map ψ.left)
        (CostructuredArrow.w ψ) }
  unitIso := NatIso.ofComponents (fun _ ↦ CostructuredArrow.isoMk (Iso.refl _))
  counitIso := NatIso.ofComponents (fun _ ↦ CostructuredArrow.isoMk (Iso.refl _))

/-- Equivalence between `StructuredArrow` over `(SimplexCategory.Truncated.inclusion n).op` and
over `(SimplexCategory.reedyStructure.op.degLT (n + 1)).ι` at `op ⦋n + 1⦌`. -/
@[expose, simps] def structuredArrowTruncatedEquivDegLT :
    StructuredArrow (op ⦋n + 1⦌) (SimplexCategory.Truncated.inclusion n).op ≌
      StructuredArrow (op ⦋n + 1⦌) (SimplexCategory.reedyStructure.op.degLT (n + 1)).ι where
  functor :=
    { obj := fun f ↦ StructuredArrow.mk (S := op ⦋n + 1⦌)
        (T := (SimplexCategory.reedyStructure.op.degLT (n + 1)).ι)
        (Y := ((truncatedOpEquivDegLT n).functor.obj f.right :
          (SimplexCategory.reedyStructure.op.degLT (n + 1)).FullSubcategory)) f.hom
      map := fun φ ↦ StructuredArrow.homMk ((truncatedOpEquivDegLT n).functor.map φ.right)
        (StructuredArrow.w φ) }
  inverse :=
    { obj := fun g ↦ StructuredArrow.mk (S := op ⦋n + 1⦌)
        (T := (SimplexCategory.Truncated.inclusion n).op)
        (Y := (truncatedOpEquivDegLT n).inverse.obj g.right) g.hom
      map := fun ψ ↦ StructuredArrow.homMk ((truncatedOpEquivDegLT n).inverse.map ψ.right)
        (StructuredArrow.w ψ) }
  unitIso := NatIso.ofComponents (fun _ ↦ StructuredArrow.isoMk (Iso.refl _))
  counitIso := NatIso.ofComponents (fun _ ↦ StructuredArrow.isoMk (Iso.refl _))

/-- Full embedding of the simplicial Reedy latching category at `op ⦋n + 1⦌` into
`CostructuredArrow (SimplexCategory.Truncated.inclusion n).op (op ⦋n + 1⦌)`. -/
@[expose, simps!] def latchingToTruncatedCostructuredArrow :
    HomotopicalAlgebra.LatchingCategory (MorphismProperty.epimorphisms SimplexCategory).op
      (op ⦋n + 1⦌) ⥤
    CostructuredArrow (SimplexCategory.Truncated.inclusion n).op (op ⦋n + 1⦌) :=
  HomotopicalAlgebra.ReedyStructure.latchingToCostructuredArrow
    SimplexCategory.reedyStructure.op (op ⦋n + 1⦌) ⋙
    (costructuredArrowTruncatedEquivDegLT n).inverse

/-- `latchingToTruncatedCostructuredArrow n` is a final functor. -/
instance instFinalLatchingToTruncatedCostructuredArrow :
    Functor.Final (latchingToTruncatedCostructuredArrow n) :=
  Functor.final_of_adjunction ((costructuredArrowTruncatedEquivDegLT n).toAdjunction.comp
    (HomotopicalAlgebra.ReedyStructure.latchingReflectorAdjunction
      SimplexCategory.reedyStructure.op (op ⦋n + 1⦌)))

/-- Full embedding of the simplicial Reedy matching category at `op ⦋n + 1⦌` into
`StructuredArrow (op ⦋n + 1⦌) (SimplexCategory.Truncated.inclusion n).op`. -/
@[expose, simps!] def matchingToTruncatedStructuredArrow :
    HomotopicalAlgebra.MatchingCategory (MorphismProperty.monomorphisms SimplexCategory).op
      (op ⦋n + 1⦌) ⥤
    StructuredArrow (op ⦋n + 1⦌) (SimplexCategory.Truncated.inclusion n).op :=
  HomotopicalAlgebra.ReedyStructure.matchingToStructuredArrow
    SimplexCategory.reedyStructure.op (op ⦋n + 1⦌) ⋙
    (structuredArrowTruncatedEquivDegLT n).inverse

/-- `matchingToTruncatedStructuredArrow n` is an initial functor. -/
instance instInitialMatchingToTruncatedStructuredArrow :
    Functor.Initial (matchingToTruncatedStructuredArrow n) :=
  Functor.initial_of_adjunction
    ((HomotopicalAlgebra.ReedyStructure.matchingCoreflectorAdjunction
      SimplexCategory.reedyStructure.op (op ⦋n + 1⦌)).comp
      (structuredArrowTruncatedEquivDegLT n).symm.toAdjunction)

end TruncatedDegLTEquivalences

section SimplicialLatchingComparison

variable {D : Type u} [Category.{v} D] (X : SimplicialObject D) (n : ℕ)
  [∀ (F : (SimplexCategory.Truncated n)ᵒᵖ ⥤ D),
    (SimplexCategory.Truncated.inclusion n).op.HasPointwiseLeftKanExtension F]

/-- Under pointwise left Kan extensions along `(SimplexCategory.Truncated.inclusion n).op`, the
Reedy latching diagram of `X` at `op ⦋n + 1⦌` automatically has a colimit in `D`. -/
instance instHasColimitSimplicialReedyLatchingDiagram :
    HasColimit (HomotopicalAlgebra.latchingDiagram
      (MorphismProperty.epimorphisms SimplexCategory).op X (op ⦋n + 1⦌)) :=
  have : HasColimit (CostructuredArrow.proj (SimplexCategory.Truncated.inclusion n).op (op ⦋n + 1⦌)
      ⋙ (truncation n).obj X) := ⟨⟨⟨_, X.isColimitLatchingCocone n⟩⟩⟩
  Functor.Final.comp_hasColimit (latchingToTruncatedCostructuredArrow n)
    (G := CostructuredArrow.proj (SimplexCategory.Truncated.inclusion n).op (op ⦋n + 1⦌) ⋙
      (truncation n).obj X)

/-- Whiskering `X.latchingCocone n` along `latchingToTruncatedCostructuredArrow n` exhibits
`((sk n).obj X) _⦋n + 1⦌` as a colimit of the Reedy latching diagram at `op ⦋n + 1⦌`. -/
noncomputable def isColimitWhiskerLatchingCocone :
    IsColimit ((X.latchingCocone n).whisker (latchingToTruncatedCostructuredArrow n)) :=
  (Functor.Final.isColimitWhiskerEquiv (latchingToTruncatedCostructuredArrow n)
    (X.latchingCocone n)).symm (X.isColimitLatchingCocone n)

/-- Canonical isomorphism identifying `((sk n).obj X) _⦋n + 1⦌` with the Reedy latching object at
`op ⦋n + 1⦌`. -/
noncomputable def reedyLatchingObjIso :
    ((SimplicialObject.sk n).obj X) _⦋n + 1⦌ ≅
      HomotopicalAlgebra.latchingObj (MorphismProperty.epimorphisms SimplexCategory).op X
        (op ⦋n + 1⦌) :=
  (isColimitWhiskerLatchingCocone X n).coconePointUniqueUpToIso
    (colimit.isColimit (HomotopicalAlgebra.latchingDiagram
      (MorphismProperty.epimorphisms SimplexCategory).op X (op ⦋n + 1⦌)))

/-- `(reedyLatchingObjIso X n).inv` sends Reedy latching legs to `X.latchingCocone n` legs. -/
@[reassoc (attr := simp)] lemma ι_reedyLatchingObjIso_inv
    (u : HomotopicalAlgebra.LatchingCategory (MorphismProperty.epimorphisms SimplexCategory).op
      (op ⦋n + 1⦌)) :
    colimit.ι (HomotopicalAlgebra.latchingDiagram
      (MorphismProperty.epimorphisms SimplexCategory).op X (op ⦋n + 1⦌)) u ≫
      (reedyLatchingObjIso X n).inv =
    (X.latchingCocone n).ι.app ((latchingToTruncatedCostructuredArrow n).obj u) :=
  (colimit.isColimit _).comp_coconePointUniqueUpToIso_hom (isColimitWhiskerLatchingCocone X n) u

/-- `(reedyLatchingObjIso X n).hom` sends `X.latchingCocone n` legs to Reedy latching legs. -/
@[reassoc] lemma ι_reedyLatchingObjIso_hom
    (u : HomotopicalAlgebra.LatchingCategory (MorphismProperty.epimorphisms SimplexCategory).op
      (op ⦋n + 1⦌)) :
    (X.latchingCocone n).ι.app ((latchingToTruncatedCostructuredArrow n).obj u) ≫
      (reedyLatchingObjIso X n).hom =
    colimit.ι (HomotopicalAlgebra.latchingDiagram
      (MorphismProperty.epimorphisms SimplexCategory).op X (op ⦋n + 1⦌)) u :=
  (isColimitWhiskerLatchingCocone X n).comp_coconePointUniqueUpToIso_hom (colimit.isColimit _) u

/-- `(reedyLatchingObjIso X n).inv` intertwines `X.latchingMap n` with the Reedy latching map. -/
@[reassoc (attr := simp)] lemma reedyLatchingObjIso_inv_latchingMap :
    (reedyLatchingObjIso X n).inv ≫ X.latchingMap n =
      HomotopicalAlgebra.latchingMap (MorphismProperty.epimorphisms SimplexCategory).op X
        (op ⦋n + 1⦌) :=
  HomotopicalAlgebra.latchingObj_hom_ext _ _ _ fun u ↦ by
    rw [ι_reedyLatchingObjIso_inv_assoc, HomotopicalAlgebra.ι_latchingMap]
    exact X.ι_latchingMap n ((latchingToTruncatedCostructuredArrow n).obj u)

/-- `(reedyLatchingObjIso X n).hom` intertwines the Reedy latching map with `X.latchingMap n`. -/
@[reassoc (attr := simp)] lemma reedyLatchingObjIso_hom_latchingMap :
    (reedyLatchingObjIso X n).hom ≫
      HomotopicalAlgebra.latchingMap (MorphismProperty.epimorphisms SimplexCategory).op X
        (op ⦋n + 1⦌) = X.latchingMap n := by
  rw [← reedyLatchingObjIso_inv_latchingMap, Iso.hom_inv_id_assoc]

end SimplicialLatchingComparison

section SimplicialMatchingComparison

variable {D : Type u} [Category.{v} D] (X : SimplicialObject D) (n : ℕ)
  [∀ (F : (SimplexCategory.Truncated n)ᵒᵖ ⥤ D),
    (SimplexCategory.Truncated.inclusion n).op.HasPointwiseRightKanExtension F]

/-- Under pointwise right Kan extensions along `(SimplexCategory.Truncated.inclusion n).op`, the
Reedy matching diagram of `X` at `op ⦋n + 1⦌` automatically has a limit in `D`. -/
instance instHasLimitSimplicialReedyMatchingDiagram :
    HasLimit (HomotopicalAlgebra.matchingDiagram
      (MorphismProperty.monomorphisms SimplexCategory).op X (op ⦋n + 1⦌)) :=
  have : HasLimit (StructuredArrow.proj (op ⦋n + 1⦌) (SimplexCategory.Truncated.inclusion n).op ⋙
      (truncation n).obj X) := ⟨⟨⟨_, X.isLimitMatchingCone n⟩⟩⟩
  Functor.Initial.comp_hasLimit (matchingToTruncatedStructuredArrow n)
    (G := StructuredArrow.proj (op ⦋n + 1⦌) (SimplexCategory.Truncated.inclusion n).op ⋙
      (truncation n).obj X)

/-- Whiskering `X.matchingCone n` along `matchingToTruncatedStructuredArrow n` exhibits
`((cosk n).obj X) _⦋n + 1⦌` as a limit of the Reedy matching diagram at `op ⦋n + 1⦌`. -/
noncomputable def isLimitWhiskerMatchingCone :
    IsLimit ((X.matchingCone n).whisker (matchingToTruncatedStructuredArrow n)) :=
  (Functor.Initial.isLimitWhiskerEquiv (matchingToTruncatedStructuredArrow n)
    (X.matchingCone n)).symm (X.isLimitMatchingCone n)

/-- Canonical isomorphism identifying `((cosk n).obj X) _⦋n + 1⦌` with the Reedy matching object at
`op ⦋n + 1⦌`. -/
noncomputable def reedyMatchingObjIso :
    ((SimplicialObject.cosk n).obj X) _⦋n + 1⦌ ≅
      HomotopicalAlgebra.matchingObj (MorphismProperty.monomorphisms SimplexCategory).op X
        (op ⦋n + 1⦌) :=
  (isLimitWhiskerMatchingCone X n).conePointUniqueUpToIso
    (limit.isLimit (HomotopicalAlgebra.matchingDiagram
      (MorphismProperty.monomorphisms SimplexCategory).op X (op ⦋n + 1⦌)))

/-- `(reedyMatchingObjIso X n).hom` sends `X.matchingCone n` legs to Reedy matching legs. -/
@[reassoc (attr := simp)] lemma reedyMatchingObjIso_hom_pi
    (u : HomotopicalAlgebra.MatchingCategory (MorphismProperty.monomorphisms SimplexCategory).op
      (op ⦋n + 1⦌)) :
    (reedyMatchingObjIso X n).hom ≫
      limit.π (HomotopicalAlgebra.matchingDiagram
        (MorphismProperty.monomorphisms SimplexCategory).op X (op ⦋n + 1⦌)) u =
    (X.matchingCone n).π.app ((matchingToTruncatedStructuredArrow n).obj u) :=
  (isLimitWhiskerMatchingCone X n).conePointUniqueUpToIso_hom_comp (limit.isLimit _) u

/-- `(reedyMatchingObjIso X n).inv` sends Reedy matching legs to `X.matchingCone n` legs. -/
@[reassoc] lemma reedyMatchingObjIso_inv_pi
    (u : HomotopicalAlgebra.MatchingCategory (MorphismProperty.monomorphisms SimplexCategory).op
      (op ⦋n + 1⦌)) :
    (reedyMatchingObjIso X n).inv ≫
      (X.matchingCone n).π.app ((matchingToTruncatedStructuredArrow n).obj u) =
    limit.π (HomotopicalAlgebra.matchingDiagram
      (MorphismProperty.monomorphisms SimplexCategory).op X (op ⦋n + 1⦌)) u :=
  (limit.isLimit _).conePointUniqueUpToIso_hom_comp (isLimitWhiskerMatchingCone X n) u

/-- `(reedyMatchingObjIso X n).hom` intertwines `X.matchingMap n` with the Reedy matching map. -/
@[reassoc (attr := simp)] lemma matchingMap_reedyMatchingObjIso_hom :
    X.matchingMap n ≫ (reedyMatchingObjIso X n).hom =
      HomotopicalAlgebra.matchingMap (MorphismProperty.monomorphisms SimplexCategory).op X
        (op ⦋n + 1⦌) :=
  HomotopicalAlgebra.matchingObj_hom_ext _ _ _ fun u ↦ by
    rw [Category.assoc, reedyMatchingObjIso_hom_pi, HomotopicalAlgebra.matchingMap_π]
    exact X.matchingMap_π n ((matchingToTruncatedStructuredArrow n).obj u)

/-- `(reedyMatchingObjIso X n).inv` intertwines the Reedy matching map with `X.matchingMap n`. -/
@[reassoc (attr := simp)] lemma reedyMatchingMap_reedyMatchingObjIso_inv :
    HomotopicalAlgebra.matchingMap (MorphismProperty.monomorphisms SimplexCategory).op X
      (op ⦋n + 1⦌) ≫ (reedyMatchingObjIso X n).inv = X.matchingMap n := by
  rw [← matchingMap_reedyMatchingObjIso_hom, Category.assoc, Iso.hom_inv_id, Category.comp_id]

end SimplicialMatchingComparison

/-! ### Degree-`1` (`n = 0`) corollaries and `Bool` simplicial-set witnesses -/

section DegreeOneLatching

variable {D : Type u} [Category.{v} D] (X : SimplicialObject D)
  [∀ (F : (SimplexCategory.Truncated 0)ᵒᵖ ⥤ D),
    (SimplexCategory.Truncated.inclusion 0).op.HasPointwiseLeftKanExtension F]

/-- In degree `1`, the Reedy latching object of `X` at `op ⦋1⦌` is isomorphic to `X _⦋0⦌`. -/
noncomputable def reedyLatchingObjZeroIso :
    HomotopicalAlgebra.latchingObj (MorphismProperty.epimorphisms SimplexCategory).op X (op ⦋1⦌) ≅
      X _⦋0⦌ := (reedyLatchingObjIso X 0).symm ≪≫ X.latchingObjectZeroIso

/-- Under `reedyLatchingObjZeroIso`, the Reedy latching map at `op ⦋1⦌` identifies with
`X.σ 0 : X _⦋0⦌ ⟶ X _⦋1⦌`. -/
@[reassoc (attr := simp)] lemma reedyLatchingObjZeroIso_hom_sigma :
    (reedyLatchingObjZeroIso X).hom ≫ X.σ 0 =
      HomotopicalAlgebra.latchingMap (MorphismProperty.epimorphisms SimplexCategory).op X
        (op ⦋1⦌) := by
  dsimp [reedyLatchingObjZeroIso]
  rw [Category.assoc, ← latchingObjectZeroIso_inv_comp_latchingMap_zero, Iso.hom_inv_id_assoc,
    reedyLatchingObjIso_inv_latchingMap]

/-- Composing `(reedyLatchingObjZeroIso X).inv` with the Reedy latching map at `op ⦋1⦌` recovers
`X.σ 0`. -/
@[reassoc (attr := simp)] lemma reedyLatchingObjZeroIso_inv_latchingMap :
    (reedyLatchingObjZeroIso X).inv ≫
      HomotopicalAlgebra.latchingMap (MorphismProperty.epimorphisms SimplexCategory).op X
        (op ⦋1⦌) = X.σ 0 := by rw [← reedyLatchingObjZeroIso_hom_sigma, Iso.inv_hom_id_assoc]

/-- The Reedy latching map of `X` at `op ⦋1⦌` is always a split monomorphism. -/
noncomputable instance instIsSplitMonoReedyLatchingMapZero :
    IsSplitMono (HomotopicalAlgebra.latchingMap
      (MorphismProperty.epimorphisms SimplexCategory).op X (op ⦋1⦌)) :=
  IsSplitMono.mk'
    { retraction := X.δ 0 ≫ (reedyLatchingObjZeroIso X).inv
      id := by
        have h0 : X.σ (n := 0) 0 ≫ X.δ (n := 0) 0 = 𝟙 (X _⦋0⦌) := X.δ_comp_σ_self' (i := 0) rfl
        rw [← reedyLatchingObjZeroIso_hom_sigma, Category.assoc, ← Category.assoc (X.σ 0), h0,
          Category.id_comp, Iso.hom_inv_id] }

/-- The Reedy latching map of `X` at `op ⦋1⦌` is an isomorphism iff `X.σ 0` is an isomorphism. -/
theorem isIso_reedyLatchingMap_zero_iff :
    IsIso (HomotopicalAlgebra.latchingMap
      (MorphismProperty.epimorphisms SimplexCategory).op X (op ⦋1⦌)) ↔
      IsIso (X.σ (n := 0) 0) := by
  rw [← reedyLatchingObjIso_inv_latchingMap X 0, ← X.isIso_latchingMap_zero_iff]
  exact ⟨fun h ↦ by
    have : IsIso ((reedyLatchingObjIso X 0).inv ≫ X.latchingMap 0) := h
    exact IsIso.of_isIso_comp_left (reedyLatchingObjIso X 0).inv _,
    fun _ ↦ inferInstance⟩

end DegreeOneLatching

section DegreeOneMatching

variable {D : Type u} [Category.{v} D] (X : SimplicialObject D)
  [HasBinaryProduct (X _⦋0⦌) (X _⦋0⦌)]
  [∀ (F : (SimplexCategory.Truncated 0)ᵒᵖ ⥤ D),
    (SimplexCategory.Truncated.inclusion 0).op.HasPointwiseRightKanExtension F]

/-- At `op ⦋1⦌`, the Reedy matching object of `X` is isomorphic to `X _⦋0⦌ ⨯ X _⦋0⦌`. -/
noncomputable def reedyMatchingObjZeroIso :
    HomotopicalAlgebra.matchingObj (MorphismProperty.monomorphisms SimplexCategory).op X (op ⦋1⦌) ≅
      X _⦋0⦌ ⨯ X _⦋0⦌ := (reedyMatchingObjIso X 0).symm ≪≫ X.matchingObjectZeroIso

/-- Under `reedyMatchingObjZeroIso`, the Reedy matching map at `op ⦋1⦌` sends an edge to
`prod.lift (X.δ 1) (X.δ 0)`. -/
@[reassoc (attr := simp)] lemma reedyMatchingMap_zero_comp_reedyMatchingObjZeroIso_hom :
    HomotopicalAlgebra.matchingMap (MorphismProperty.monomorphisms SimplexCategory).op X (op ⦋1⦌) ≫
      (reedyMatchingObjZeroIso X).hom = prod.lift (X.δ (n := 0) 1) (X.δ 0) := by
  dsimp [reedyMatchingObjZeroIso]
  rw [reedyMatchingMap_reedyMatchingObjIso_inv_assoc,
    matchingMap_zero_comp_matchingObjectZeroIso_hom]

/-- The Reedy matching map of `X` at `op ⦋1⦌` is an epimorphism iff
`prod.lift (X.δ 1) (X.δ 0) : X _⦋1⦌ ⟶ X _⦋0⦌ ⨯ X _⦋0⦌` is an epimorphism. -/
theorem epi_reedyMatchingMap_zero_iff :
    Epi (HomotopicalAlgebra.matchingMap
      (MorphismProperty.monomorphisms SimplexCategory).op X (op ⦋1⦌)) ↔
      Epi (prod.lift (X.δ (n := 0) 1) (X.δ 0)) := by
  rw [← reedyMatchingMap_zero_comp_reedyMatchingObjZeroIso_hom X]
  exact (epi_comp_iff_of_isIso _ (reedyMatchingObjZeroIso X).hom).symm

end DegreeOneMatching

section BoolWitnesses

/-- `SimplicialObject (Type 0)` is nontrivial, witnessed by `(SimplicialObject.const _).obj Bool`
and `cechNerveTerminalFrom Bool`. -/
theorem nontrivial_simplicialObject_type : Nontrivial (SimplicialObject (Type 0)) :=
  ⟨(SimplicialObject.const (Type 0)).obj Bool, cechNerveTerminalFrom Bool, fun h ↦
    not_isCoskeletal_const_bool_zero (h ▸ isCoskeletal_cechNerveTerminalFrom_bool_zero)⟩

/-- The degree-`1` Reedy latching map of `(SimplicialObject.const (Type 0)).obj Bool` is an iso. -/
theorem isIso_reedyLatchingMap_const_bool_zero :
    IsIso (HomotopicalAlgebra.latchingMap (MorphismProperty.epimorphisms SimplexCategory).op
      ((SimplicialObject.const (Type 0)).obj Bool) (op ⦋1⦌)) := by
  rw [isIso_reedyLatchingMap_zero_iff]; change IsIso (𝟙 Bool); infer_instance

/-- The degree-`1` Reedy matching map of `(SimplicialObject.const (Type 0)).obj Bool` is not epi. -/
theorem not_epi_reedyMatchingMap_const_bool_zero :
    ¬ Epi (HomotopicalAlgebra.matchingMap (MorphismProperty.monomorphisms SimplexCategory).op
      ((SimplicialObject.const (Type 0)).obj Bool) (op ⦋1⦌)) := by
  rw [epi_reedyMatchingMap_zero_iff]; intro hepi
  let X := (SimplicialObject.const (Type 0)).obj Bool
  let s : PUnit ⟶ X _⦋0⦌ ⨯ X _⦋0⦌ :=
    prod.lift (TypeCat.ofHom fun _ : PUnit ↦ false) (TypeCat.ofHom fun _ : PUnit ↦ true)
  obtain ⟨b, hb⟩ :=
    (epi_iff_surjective (prod.lift (X.δ (n := 0) 1) (X.δ 0))).mp hepi (s PUnit.unit)
  let bMap : PUnit ⟶ X _⦋1⦌ := TypeCat.ofHom fun _ ↦ b
  have hbMap : bMap ≫ prod.lift (X.δ (n := 0) 1) (X.δ 0) = s :=
    ConcreteCategory.hom_ext _ _ fun ⟨⟩ ↦ hb
  have h0 : (bMap ≫ X.δ (n := 0) 1) PUnit.unit = false := by
    simpa [s] using congrArg (fun g : PUnit ⟶ X _⦋0⦌ ⨯ X _⦋0⦌ ↦ (g ≫ prod.fst) PUnit.unit) hbMap
  have h1 : (bMap ≫ X.δ (n := 0) 0) PUnit.unit = true := by
    simpa [s] using congrArg (fun g : PUnit ⟶ X _⦋0⦌ ⨯ X _⦋0⦌ ↦ (g ≫ prod.snd) PUnit.unit) hbMap
  exact Bool.false_ne_true (h0.symm.trans h1)

/-- The degree-`1` Reedy matching map of `(SimplicialObject.const (Type 0)).obj Bool` is not iso. -/
theorem not_isIso_reedyMatchingMap_const_bool_zero :
    ¬ IsIso (HomotopicalAlgebra.matchingMap (MorphismProperty.monomorphisms SimplexCategory).op
      ((SimplicialObject.const (Type 0)).obj Bool) (op ⦋1⦌)) := fun _ ↦
  not_epi_reedyMatchingMap_const_bool_zero inferInstance

/-- For `cechNerveTerminalFrom Bool`, the degree-`1` Reedy matching map is an isomorphism. -/
theorem isIso_reedyMatchingMap_cechNerveTerminalFrom_bool_zero :
    IsIso (HomotopicalAlgebra.matchingMap (MorphismProperty.monomorphisms SimplexCategory).op
      (cechNerveTerminalFrom Bool) (op ⦋1⦌)) := by
  let Y := cechNerveTerminalFrom Bool
  have : IsIso ((coskAdj 0).unit.app Y) :=
    (isCoskeletal_iff_isIso Y 0).mp isCoskeletal_cechNerveTerminalFrom_bool_zero
  have hEq : Y.matchingMap 0 = ((coskAdj 0).unit.app Y).app (op ⦋1⦌) :=
    Y.cosk_obj_hom_ext fun f ↦ by
      rw [Y.matchingMap_π 0 f]
      have h := congr_app ((coskAdj (C := Type 0) 0).left_triangle_components Y) f.right
      have h' := ((coskAdj (C := Type 0) 0).unit.app Y).naturality f.hom
      dsimp at h h' ⊢; rw [← Category.assoc, ← h', Category.assoc]
      exact ((congrArg (Y.map f.hom ≫ ·) h).trans (Category.comp_id _)).symm
  have : IsIso (Y.matchingMap 0) := by rw [hEq]; infer_instance
  rw [← matchingMap_reedyMatchingObjIso_hom Y 0]; infer_instance

/-- For `cechNerveTerminalFrom Bool`, the degree-`1` Reedy latching map is not an isomorphism. -/
theorem not_isIso_reedyLatchingMap_cechNerveTerminalFrom_bool_zero :
    ¬ IsIso (HomotopicalAlgebra.latchingMap (MorphismProperty.epimorphisms SimplexCategory).op
      (cechNerveTerminalFrom Bool) (op ⦋1⦌)) := by
  rw [isIso_reedyLatchingMap_zero_iff]; intro hIso
  let Y := cechNerveTerminalFrom Bool
  have hcomp (k : Fin 2) : Y.σ (n := 0) 0 ≫ Y.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ k).op =
      𝟙 (Y _⦋0⦌) := by
    have h : SimplexCategory.const ⦋0⦌ ⦋1⦌ k ≫ SimplexCategory.σ (n := 0) 0 = 𝟙 ⦋0⦌ :=
      Subsingleton.elim _ _
    dsimp [σ]; rw [← Y.map_comp, ← op_comp, h, op_id, Y.map_id]
  have hmap : Y.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op =
      Y.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op :=
    (cancel_epi (Y.σ (n := 0) 0)).mp ((hcomp 0).trans (hcomp 1).symm)
  let b₀ : PUnit ⟶ Y _⦋0⦌ := Pi.lift fun _ : Fin 1 ↦ TypeCat.ofHom fun _ : PUnit ↦ false
  let b₁ : PUnit ⟶ Y _⦋0⦌ := Pi.lift fun _ : Fin 1 ↦ TypeCat.ofHom fun _ : PUnit ↦ true
  let s : PUnit ⟶ Y _⦋1⦌ := cechNerveTerminalFrom.lift Bool (Fin.cases b₀ fun _ ↦ b₁)
  have hb : b₀ = b₁ := by
    have h01 := congrArg (s ≫ ·) hmap; dsimp only [s, Y] at h01
    rwa [cechNerveTerminalFrom.lift_map_const, cechNerveTerminalFrom.lift_map_const] at h01
  have hπ := congrArg (fun f : PUnit ⟶ ∏ᶜ (fun _ : Fin 1 ↦ Bool) ↦ (f ≫ Pi.π _ 0) PUnit.unit) hb
  simp [b₀, b₁] at hπ

/-- Concrete `[Nontrivial]` separation witness on `SimplicialObject (Type 0)`:
`(SimplicialObject.const (Type 0)).obj Bool` and `cechNerveTerminalFrom Bool` separate
invertibility of the degree-`1` Reedy latching and matching maps. -/
theorem reedySimplicialBoolDichotomy :
    Nontrivial (SimplicialObject (Type 0)) ∧
      IsIso (HomotopicalAlgebra.latchingMap (MorphismProperty.epimorphisms SimplexCategory).op
        ((SimplicialObject.const (Type 0)).obj Bool) (op ⦋1⦌)) ∧
      ¬ IsIso (HomotopicalAlgebra.matchingMap (MorphismProperty.monomorphisms SimplexCategory).op
        ((SimplicialObject.const (Type 0)).obj Bool) (op ⦋1⦌)) ∧
      IsIso (HomotopicalAlgebra.matchingMap (MorphismProperty.monomorphisms SimplexCategory).op
        (cechNerveTerminalFrom Bool) (op ⦋1⦌)) ∧
      ¬ IsIso (HomotopicalAlgebra.latchingMap (MorphismProperty.epimorphisms SimplexCategory).op
        (cechNerveTerminalFrom Bool) (op ⦋1⦌)) :=
  ⟨nontrivial_simplicialObject_type, isIso_reedyLatchingMap_const_bool_zero,
    not_isIso_reedyMatchingMap_const_bool_zero,
    isIso_reedyMatchingMap_cechNerveTerminalFrom_bool_zero,
    not_isIso_reedyLatchingMap_cechNerveTerminalFrom_bool_zero⟩

end BoolWitnesses
end CategoryTheory.SimplicialObject
end SimplicialComparisonSection

end PaperLib
