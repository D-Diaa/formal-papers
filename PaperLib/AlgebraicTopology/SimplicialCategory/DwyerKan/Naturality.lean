module

public import PaperLib.AlgebraicTopology.SimplicialCategory.DwyerKan.Whiskering
public import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic
public import TauCeti.CategoryTheory.Enriched.EnrichedCat
public import TauCeti.CategoryTheory.Enriched.NaturalTransformation

import PaperLib.AlgebraicTopology.SimplicialCategory.DwyerKan.Closure

/-!
# Unit-Graded Enriched Natural Transformations, Equivalences, and Witnesses

Any unit-graded enriched natural transformation `α : TauCeti.UnitGradedNatTrans F G` induces a
natural transformation `TauCeti.UnitGradedNatTrans.mapHomotopyCategory`
(`F.mapHomotopyCategory ⟶ G.mapHomotopyCategory`). When its components project to isomorphisms in
the homotopy category, `F` is a Dwyer–Kan equivalence if and only if `G` is
(`TauCeti.UnitGradedNatTrans.isDwyerKanEquivalence_iff_of_unitGradedNatTrans`). Consequently every
unit-graded homotopy equivalence, unit-graded equivalence, and enriched bicategorical equivalence
lifting to unit-graded transformations is a Dwyer–Kan equivalence, while nontrivial codiscrete and
discrete simplicial enrichments on `Bool` witness both non-bijective Dwyer–Kan equivalences and
non-Dwyer–Kan enriched functors.

## Main declarations

- `TauCeti.UnitGradedNatTrans.map_comp_vertexPostcomp_eq`,
  `TauCeti.UnitGradedNatTrans.mapHomotopyCategory`,
  `TauCeti.UnitGradedNatTrans.isIso_mapHomotopyCategory_of_forall_isIso`,
  `TauCeti.UnitGradedNatTrans.isDwyerKanEquivalence_iff_of_unitGradedNatTrans`: homotopy naturality
  and invariance of Dwyer–Kan equivalences under homotopy natural isomorphisms.
- `CategoryTheory.EnrichedFunctor.IsDwyerKanEquivalence.of_unitGradedHomotopyEquivalence`,
  `CategoryTheory.EnrichedFunctor.IsDwyerKanEquivalence.of_unitGradedEquivalence`,
  `CategoryTheory.EnrichedCat.isDwyerKanEquivalence_of_equivalence`: Dwyer–Kan equivalences from
  unit-graded and bicategorical enriched equivalences.
- `CategoryTheory.EnrichedCat.codiscreteBoolEnrichedCat`,
  `CategoryTheory.EnrichedCat.codiscreteBoolConstFalse`,
  `CategoryTheory.EnrichedCat.discreteBoolEnrichedCat`,
  `CategoryTheory.EnrichedCat.discreteBoolConstFalse`: nontrivial positive and negative witnesses on
  `Bool`.
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory HomotopicalAlgebra
  Opposite Simplicial TauCeti SimplicialHomotopyCategory

open scoped SSet.modelCategoryQuillen

universe v u u₁ u₂

namespace TauCeti.UnitGradedNatTrans

section HomotopyCategory

variable {C : Type u₁} {D : Type u₂} [EnrichedCategory SSet.{v} C] [EnrichedCategory SSet.{v} D]

/-- A unit-graded enriched natural transformation `α : UnitGradedNatTrans F G` induces a commuting
mapping-space square between `vertexPostcomp` and `vertexPrecomp`. -/
@[reassoc]
theorem map_comp_vertexPostcomp_eq {F G : EnrichedFunctor SSet.{v} C D}
    (α : UnitGradedNatTrans F G) (X Y : C) :
    F.map X Y ≫ vertexPostcomp (F.obj X) (SSet.unitHomEquiv _ (α.app Y : 𝟙_ SSet.{v} ⟶ _)) =
      G.map X Y ≫ vertexPrecomp (SSet.unitHomEquiv _ (α.app X : 𝟙_ SSet.{v} ⟶ _)) (G.obj Y) := by
  let aX : 𝟙_ SSet.{v} ⟶ F.obj X ⟶[SSet.{v}] G.obj X := α.app X
  let aY : 𝟙_ SSet.{v} ⟶ F.obj Y ⟶[SSet.{v}] G.obj Y := α.app Y
  have h := (TauCeti.unitGradedNaturality_iff F G X Y aX aY).mp (α.naturality X Y)
  change F.map X Y ≫ vertexPostcomp (F.obj X) (SSet.unitHomEquiv _ aY) =
    G.map X Y ≫ vertexPrecomp (SSet.unitHomEquiv _ aX) (G.obj Y)
  rw [vertexPostcomp_eq_eHomWhiskerLeft, vertexPrecomp_eq_eHomWhiskerRight,
    Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  exact h

/-- The natural transformation `F.mapHomotopyCategory ⟶ G.mapHomotopyCategory` induced by a
unit-graded enriched natural transformation `α : UnitGradedNatTrans F G`. -/
noncomputable def mapHomotopyCategory {F G : EnrichedFunctor SSet.{v} C D}
    (α : UnitGradedNatTrans F G) :
    F.mapHomotopyCategory ⟶ G.mapHomotopyCategory where
  app X := SimplicialHomotopyCategory.homMk (SSet.unitHomEquiv _ (α.app X.as : 𝟙_ SSet.{v} ⟶ _))
  naturality := by
    rintro ⟨X⟩ ⟨Y⟩ f
    obtain ⟨u, rfl⟩ := SimplicialHomotopyCategory.homMk_surjective (X := X) (Y := Y) f
    rw [EnrichedFunctor.mapHomotopyCategory_map_homMk,
      EnrichedFunctor.mapHomotopyCategory_map_homMk]
    change SimplicialHomotopyCategory.homMk ((F.map X Y).app (op ⦋0⦌) u) ≫
        SimplicialHomotopyCategory.homMk (SSet.unitHomEquiv _ (α.app Y : 𝟙_ SSet.{v} ⟶ _)) =
      SimplicialHomotopyCategory.homMk (SSet.unitHomEquiv _ (α.app X : 𝟙_ SSet.{v} ⟶ _)) ≫
        SimplicialHomotopyCategory.homMk ((G.map X Y).app (op ⦋0⦌) u)
    rw [SimplicialHomotopyCategory.homMk_comp_homMk, SimplicialHomotopyCategory.homMk_comp_homMk]
    have h := ConcreteCategory.congr_hom
      (NatTrans.congr_app (α.map_comp_vertexPostcomp_eq X Y) (op ⦋0⦌)) u
    simpa only [NatTrans.comp_app, ConcreteCategory.comp_apply, vertexPostcomp_app_zero,
      vertexPrecomp_app_zero] using congrArg SimplicialHomotopyCategory.homMk h

/-- Component formula for `UnitGradedNatTrans.mapHomotopyCategory` at an object of
`SimplicialHomotopyCategory C`. -/
@[simp, grind =]
theorem mapHomotopyCategory_app {F G : EnrichedFunctor SSet.{v} C D}
    (α : UnitGradedNatTrans F G) (X : SimplicialHomotopyCategory C) :
    α.mapHomotopyCategory.app X =
      SimplicialHomotopyCategory.homMk (SSet.unitHomEquiv _ (α.app X.as : 𝟙_ SSet.{v} ⟶ _)) := (rfl)

/-- The identity unit-graded natural transformation induces the identity natural transformation on
homotopy categories. -/
@[simp, grind =]
theorem mapHomotopyCategory_id (F : EnrichedFunctor SSet.{v} C D) :
    (UnitGradedNatTrans.id F).mapHomotopyCategory = 𝟙 F.mapHomotopyCategory := by
  ext ⟨X⟩
  rw [mapHomotopyCategory_app, NatTrans.id_app]
  change SimplicialHomotopyCategory.homMk (SSet.unitHomEquiv _ ((UnitGradedNatTrans.id F).app X)) =
    𝟙 (SimplicialHomotopyCategory.of (F.obj X))
  rw [UnitGradedNatTrans.id_app]
  exact SimplicialHomotopyCategory.homMk_eId (F.obj X)

/-- Passing to `SimplicialHomotopyCategory` preserves vertical composition of unit-graded natural
transformations. -/
@[simp, grind =]
theorem mapHomotopyCategory_unitComp {F G H : EnrichedFunctor SSet.{v} C D}
    (α : UnitGradedNatTrans F G) (γ : UnitGradedNatTrans G H) :
    (UnitGradedNatTrans.comp α γ).mapHomotopyCategory =
      α.mapHomotopyCategory ≫ γ.mapHomotopyCategory := by
  ext ⟨X⟩
  rw [mapHomotopyCategory_app, NatTrans.comp_app, mapHomotopyCategory_app, mapHomotopyCategory_app]
  change SimplicialHomotopyCategory.homMk
      (SSet.unitHomEquiv _ ((UnitGradedNatTrans.comp α γ).app X)) =
    SimplicialHomotopyCategory.homMk (SSet.unitHomEquiv _ (α.app X : 𝟙_ SSet.{v} ⟶ _)) ≫
      SimplicialHomotopyCategory.homMk (SSet.unitHomEquiv _ (γ.app X : 𝟙_ SSet.{v} ⟶ _))
  rw [SimplicialHomotopyCategory.homMk_comp_homMk]
  congr 1
  let aX : 𝟙_ SSet.{v} ⟶ F.obj X ⟶[SSet.{v}] G.obj X := α.app X
  let cX : 𝟙_ SSet.{v} ⟶ G.obj X ⟶[SSet.{v}] H.obj X := γ.app X
  have hcomp : ((UnitGradedNatTrans.comp α γ).app X : 𝟙_ SSet.{v} ⟶ _) =
      ForgetEnrichment.homTo SSet.{v}
        (ForgetEnrichment.homOf SSet.{v} aX ≫ ForgetEnrichment.homOf SSet.{v} cX) := by
    rw [← ForgetEnrichment.homTo_homOf SSet.{v} ((UnitGradedNatTrans.comp α γ).app X),
      UnitGradedNatTrans.comp_app_homOf]
  have heq := congrArg (fun φ : 𝟙_ SSet.{v} ⟶ _ ↦ φ.app (op ⦋0⦌) PUnit.unit) hcomp
  rw [ForgetEnrichment.homTo_comp, ForgetEnrichment.homTo_homOf, ForgetEnrichment.homTo_homOf,
    NatTrans.comp_app, ConcreteCategory.comp_apply, NatTrans.comp_app, ConcreteCategory.comp_apply]
    at heq
  exact heq

/-- If every component of `α : UnitGradedNatTrans F G` projects to an isomorphism in
`SimplicialHomotopyCategory D`, then `α.mapHomotopyCategory` is a natural isomorphism. -/
theorem isIso_mapHomotopyCategory_of_forall_isIso {F G : EnrichedFunctor SSet.{v} C D}
    (α : UnitGradedNatTrans F G)
    (hα : ∀ X : C, IsIso (SimplicialHomotopyCategory.homMk (SSet.unitHomEquiv _ (α.app X)))) :
    IsIso α.mapHomotopyCategory := by
  have : ∀ X : SimplicialHomotopyCategory C, IsIso (α.mapHomotopyCategory.app X) := fun X ↦ hα X.as
  exact NatIso.isIso_of_isIso_app α.mapHomotopyCategory

/-- If every component of `α : UnitGradedNatTrans F G` projects to an isomorphism in
`SimplicialHomotopyCategory D`, then `F` is a Dwyer–Kan equivalence if and only if `G` is. -/
theorem isDwyerKanEquivalence_iff_of_unitGradedNatTrans {F G : EnrichedFunctor SSet.{v} C D}
    (α : UnitGradedNatTrans F G)
    (hα : ∀ X : C, IsIso (SimplicialHomotopyCategory.homMk (SSet.unitHomEquiv _ (α.app X)))) :
    F.IsDwyerKanEquivalence ↔ G.IsDwyerKanEquivalence := by
  have hIso : IsIso α.mapHomotopyCategory := α.isIso_mapHomotopyCategory_of_forall_isIso hα
  have hMap (X Y : C) : WeakEquivalence (F.map X Y) ↔ WeakEquivalence (G.map X Y) := by
    have := weakEquivalence_vertexPostcomp_of_isIso_homMk (F.obj X) (hα Y)
    have := weakEquivalence_vertexPrecomp_of_isIso_homMk (hα X) (G.obj Y)
    rw [← weakEquivalence_postcomp_iff (F.map X Y)
        (vertexPostcomp (F.obj X) (SSet.unitHomEquiv _ (α.app Y))),
      α.map_comp_vertexPostcomp_eq X Y,
      weakEquivalence_postcomp_iff (G.map X Y)
        (vertexPrecomp (SSet.unitHomEquiv _ (α.app X)) (G.obj Y))]
  refine ⟨fun _ ↦ ⟨fun X Y ↦ (hMap X Y).1 inferInstance,
      Functor.essSurj_of_iso (asIso α.mapHomotopyCategory)⟩,
    fun _ ↦ ⟨fun X Y ↦ (hMap X Y).2 inferInstance,
      Functor.essSurj_of_iso (asIso α.mapHomotopyCategory).symm⟩⟩

end HomotopyCategory

end TauCeti.UnitGradedNatTrans

namespace CategoryTheory.EnrichedFunctor.IsDwyerKanEquivalence

section UnitGradedEquivalence

variable {C : Type u₁} {D : Type u₂} [EnrichedCategory SSet.{v} C] [EnrichedCategory SSet.{v} D]

/-- If `F : EnrichedFunctor SSet C D` and `G : EnrichedFunctor SSet D C` are quasi-inverse up to
unit-graded transformations whose components project to isomorphisms in
`SimplicialHomotopyCategory`, then `F` is a Dwyer–Kan equivalence. -/
theorem of_unitGradedHomotopyEquivalence (F : EnrichedFunctor SSet.{v} C D)
    (G : EnrichedFunctor SSet.{v} D C)
    (η : UnitGradedNatTrans (EnrichedFunctor.id SSet.{v} C) (F.comp SSet.{v} G))
    (ε : UnitGradedNatTrans (G.comp SSet.{v} F) (EnrichedFunctor.id SSet.{v} D))
    (hη : ∀ X : C, IsIso (SimplicialHomotopyCategory.homMk (SSet.unitHomEquiv _ (η.app X))))
    (hε : ∀ Y : D, IsIso (SimplicialHomotopyCategory.homMk (SSet.unitHomEquiv _ (ε.app Y)))) :
    F.IsDwyerKanEquivalence := by
  have : (F.comp SSet.{v} G).IsDwyerKanEquivalence :=
    (η.isDwyerKanEquivalence_iff_of_unitGradedNatTrans hη).1 inferInstance
  have : (G.comp SSet.{v} F).IsDwyerKanEquivalence :=
    (ε.isDwyerKanEquivalence_iff_of_unitGradedNatTrans hε).2 inferInstance
  exact of_two_out_of_six_first F G F

/-- If `F : EnrichedFunctor SSet C D` and `G : EnrichedFunctor SSet D C` are quasi-inverse up to
unit-graded transformations whose components are isomorphisms in `ForgetEnrichment SSet`, then `F`
is a Dwyer–Kan equivalence. -/
theorem of_unitGradedEquivalence (F : EnrichedFunctor SSet.{v} C D)
    (G : EnrichedFunctor SSet.{v} D C)
    (η : UnitGradedNatTrans (EnrichedFunctor.id SSet.{v} C) (F.comp SSet.{v} G))
    (ε : UnitGradedNatTrans (G.comp SSet.{v} F) (EnrichedFunctor.id SSet.{v} D))
    (hη : ∀ X : C, IsIso (ForgetEnrichment.homOf SSet.{v} (η.app X)))
    (hε : ∀ Y : D, IsIso (ForgetEnrichment.homOf SSet.{v} (ε.app Y))) :
    F.IsDwyerKanEquivalence :=
  of_unitGradedHomotopyEquivalence F G η ε
    (fun X ↦ have := hη X; isIso_homMk_unitHomEquiv_of_isIso (η.app X))
    (fun Y ↦ have := hε Y; isIso_homMk_unitHomEquiv_of_isIso (ε.app Y))

end UnitGradedEquivalence

end CategoryTheory.EnrichedFunctor.IsDwyerKanEquivalence

namespace CategoryTheory.EnrichedCat

open scoped Bicategory

/-- Every equivalence `e : C ≌ D` in the bicategory `EnrichedCat.{v, v + 1, u} SSet.{v}` whose unit
and counit lift to unit-graded enriched natural transformations is a Dwyer–Kan equivalence. -/
theorem isDwyerKanEquivalence_of_equivalence {C D : EnrichedCat.{v, v + 1, u} SSet.{v}}
    (e : C ≌ D)
    (hη : ∃ η : UnitGradedNatTrans (𝟙 C) (e.hom ≫ e.inv), η.toOrdinary = e.unit.hom.out)
    (hε : ∃ ε : UnitGradedNatTrans (e.inv ≫ e.hom) (𝟙 D), ε.toOrdinary = e.counit.hom.out) :
    e.hom.IsDwyerKanEquivalence := by
  obtain ⟨η, hη_eq⟩ := hη
  obtain ⟨ε, hε_eq⟩ := hε
  have hUnitIso : IsIso e.unit.hom.out :=
    ⟨⟨e.unit.inv.out, congrArg EnrichedNatTrans.out e.unit.hom_inv_id,
      congrArg EnrichedNatTrans.out e.unit.inv_hom_id⟩⟩
  have hCounitIso : IsIso e.counit.hom.out :=
    ⟨⟨e.counit.inv.out, congrArg EnrichedNatTrans.out e.counit.hom_inv_id,
      congrArg EnrichedNatTrans.out e.counit.inv_hom_id⟩⟩
  refine EnrichedFunctor.IsDwyerKanEquivalence.of_unitGradedEquivalence e.hom e.inv η ε
    (fun X ↦ ?_) (fun Y ↦ ?_)
  · rw [← UnitGradedNatTrans.toOrdinary_app, hη_eq]; infer_instance
  · rw [← UnitGradedNatTrans.toOrdinary_app, hε_eq]; infer_instance

section Witnesses

/-- The `[Nontrivial]` codiscrete simplicially enriched category on `Bool`, in which every mapping
simplicial set is the terminal object `𝟙_ SSet.{v}`. -/
noncomputable def codiscreteBoolEnrichedCat : EnrichedCat.{v, v + 1, 0} SSet.{v} :=
  ⟨Bool,
    { Hom := fun _ _ ↦ 𝟙_ SSet.{v}
      id := fun _ ↦ 𝟙 (𝟙_ SSet.{v})
      comp := fun _ _ _ ↦ (λ_ (𝟙_ SSet.{v})).hom
      id_comp := fun _ _ ↦ toUnit_unique _ _
      comp_id := fun _ _ ↦ toUnit_unique _ _
      assoc := fun _ _ _ _ ↦ toUnit_unique _ _ }⟩

/-- `codiscreteBoolEnrichedCat` has nontrivial underlying object type `Bool`. -/
instance instNontrivialCodiscreteBoolEnrichedCat : Nontrivial codiscreteBoolEnrichedCat.{v} :=
  inferInstanceAs (Nontrivial Bool)

/-- The constant enriched endofunctor sending every object of `codiscreteBoolEnrichedCat` to
`false`. -/
noncomputable def codiscreteBoolConstFalse :
    codiscreteBoolEnrichedCat.{v} ⟶ codiscreteBoolEnrichedCat.{v} where
  obj _ := false
  map _ _ := 𝟙 (𝟙_ SSet.{v})
  map_id _ := toUnit_unique _ _
  map_comp _ _ _ := toUnit_unique _ _

private lemma isoOfSubsingletonHom₀ {A : Type*} [EnrichedCategory SSet.{v} A] (x y : A)
    (u : (x ⟶[SSet.{v}] y) _⦋0⦌) (w : (y ⟶[SSet.{v}] x) _⦋0⦌)
    (hx : ∀ a b : (x ⟶[SSet.{v}] x) _⦋0⦌, a = b)
    (hy : ∀ a b : (y ⟶[SSet.{v}] y) _⦋0⦌, a = b) :
    Nonempty (SimplicialHomotopyCategory.of x ≅ SimplicialHomotopyCategory.of y) :=
  ⟨{ hom := SimplicialHomotopyCategory.homMk u
     inv := SimplicialHomotopyCategory.homMk w
     hom_inv_id := by
       rw [SimplicialHomotopyCategory.homMk_comp_homMk, ← SimplicialHomotopyCategory.homMk_eId]
       exact congrArg SimplicialHomotopyCategory.homMk (hx _ _)
     inv_hom_id := by
       rw [SimplicialHomotopyCategory.homMk_comp_homMk, ← SimplicialHomotopyCategory.homMk_eId]
       exact congrArg SimplicialHomotopyCategory.homMk (hy _ _) }⟩

/-- Positive non-vacuity witness: `codiscreteBoolConstFalse` on `[Nontrivial]` `Bool` is a
Dwyer–Kan equivalence even though it is neither bijective on objects nor an isomorphism in
`EnrichedCat`. -/
instance isDwyerKanEquivalence_codiscreteBoolConstFalse :
    codiscreteBoolConstFalse.{v}.IsDwyerKanEquivalence where
  weakEquivalence_map _ _ := inferInstanceAs (WeakEquivalence (𝟙 (𝟙_ SSet.{v})))
  essSurj := ⟨fun ⟨y⟩ ↦
    ⟨SimplicialHomotopyCategory.of true,
      isoOfSubsingletonHom₀ (A := codiscreteBoolEnrichedCat.{v}) false y PUnit.unit PUnit.unit
        (fun ⟨⟩ ⟨⟩ ↦ rfl) (fun ⟨⟩ ⟨⟩ ↦ rfl)⟩⟩

/-- `codiscreteBoolConstFalse` is not bijective on objects. -/
theorem not_bijective_codiscreteBoolConstFalse_obj :
    ¬ Function.Bijective codiscreteBoolConstFalse.{v}.obj :=
  fun h ↦ Bool.false_ne_true (h.1 rfl)

/-- `codiscreteBoolConstFalse` is a Dwyer–Kan equivalence that is not an isomorphism in
`EnrichedCat`. -/
theorem not_isIso_codiscreteBoolConstFalse :
    ¬ IsIso codiscreteBoolConstFalse.{v} := by
  intro h
  have hfalse : (codiscreteBoolConstFalse.{v} ≫ inv codiscreteBoolConstFalse.{v}).obj false =
      false := congrArg (fun K : codiscreteBoolEnrichedCat.{v} ⟶ _ ↦ K.obj false)
    (IsIso.hom_inv_id codiscreteBoolConstFalse.{v})
  have htrue : (codiscreteBoolConstFalse.{v} ≫ inv codiscreteBoolConstFalse.{v}).obj true =
      true := congrArg (fun K : codiscreteBoolEnrichedCat.{v} ⟶ _ ↦ K.obj true)
    (IsIso.hom_inv_id codiscreteBoolConstFalse.{v})
  exact Bool.false_ne_true (hfalse.symm.trans htrue)

/-- The `[Nontrivial]` discrete simplicially enriched category on `Bool`, whose mapping simplicial
sets are discrete on `ULift (PLift (x = y))` (empty for `x ≠ y`, terminal for `x = y`). -/
noncomputable def discreteBoolEnrichedCat : EnrichedCat.{v, v + 1, 0} SSet.{v} :=
  ⟨Bool,
    { Hom := fun x y ↦ (Functor.const SimplexCategoryᵒᵖ).obj (ULift.{v} (PLift (x = y)))
      id := fun _ ↦ { app := fun _ ↦ ↾fun _ ↦ ULift.up (PLift.up rfl) }
      comp := fun _ _ _ ↦
        { app := fun _ ↦ ↾fun p ↦ ULift.up (PLift.up (p.1.down.down.trans p.2.down.down)) }
      id_comp := fun _ _ ↦ by ext _ ⟨⟨⟨⟩⟩⟩; rfl
      comp_id := fun _ _ ↦ by ext _ ⟨⟨⟨⟩⟩⟩; rfl
      assoc := fun _ _ _ _ ↦ by ext _ ⟨⟨⟨⟨⟩⟩, ⟨⟨⟩⟩⟩, ⟨⟨⟩⟩⟩; rfl }⟩

/-- `discreteBoolEnrichedCat` has nontrivial underlying object type `Bool`. -/
instance instNontrivialDiscreteBoolEnrichedCat : Nontrivial discreteBoolEnrichedCat.{v} :=
  inferInstanceAs (Nontrivial Bool)

/-- The constant enriched endofunctor sending every object of `discreteBoolEnrichedCat` to
`false`. -/
noncomputable def discreteBoolConstFalse :
    discreteBoolEnrichedCat.{v} ⟶ discreteBoolEnrichedCat.{v} where
  obj _ := false
  map _ _ := { app := fun _ ↦ ↾fun _ ↦ ULift.up (PLift.up rfl) }
  map_id _ := by ext _ ⟨⟩; rfl
  map_comp _ _ _ := by ext _ ⟨⟨⟨⟩⟩, ⟨⟨⟩⟩⟩; rfl

/-- Negative non-vacuity witness: the constant enriched endofunctor on `[Nontrivial]` discrete
simplicially enriched `Bool` is not a Dwyer–Kan equivalence. -/
theorem not_isDwyerKanEquivalence_discreteBoolConstFalse :
    ¬ discreteBoolConstFalse.{v}.IsDwyerKanEquivalence := by
  intro h
  have hfull : discreteBoolConstFalse.{v}.mapHomotopyCategory.Full := inferInstance
  obtain ⟨f, _⟩ := hfull.map_surjective
    (X := SimplicialHomotopyCategory.of (C := discreteBoolEnrichedCat.{v}) false)
    (Y := SimplicialHomotopyCategory.of (C := discreteBoolEnrichedCat.{v}) true)
    (𝟙 (SimplicialHomotopyCategory.of (C := discreteBoolEnrichedCat.{v}) false))
  obtain ⟨u, _⟩ := SimplicialHomotopyCategory.homMk_surjective
    (C := discreteBoolEnrichedCat.{v}) (X := false) (Y := true) f
  exact Bool.false_ne_true u.down.down

end Witnesses

end CategoryTheory.EnrichedCat
