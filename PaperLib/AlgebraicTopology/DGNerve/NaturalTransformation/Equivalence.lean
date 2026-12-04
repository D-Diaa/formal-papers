module

public import PaperLib.AlgebraicTopology.DGNerve.NaturalTransformation.TwoHom
public import PaperLib.CategoryTheory.DG.QuasiEquivalence
public import PaperLib.CategoryTheory.InfinityCategory.EssentialImage
public import TauCeti.CategoryTheory.DG.CochainComplex.Basic
public import TauCeti.CategoryTheory.Enriched.EnrichedCat

import TauCeti.AlgebraicTopology.DGNerve.Equivalence

/-!
# Natural Isomorphisms and Equivalence Preservation on `dgNerve`

This module characterizes isomorphisms in `DGFunctor R C D` objectwise, constructs the induced
invertible `2`-morphisms `DGFunctor.isoMapDGNerve` in `SSet.QCat`, proves that equivalences
of differential graded categories (both in `DGFunctor` and in `CategoryTheory.EnrichedCat`) induce
categorical equivalences of quasicategories on `TauCeti.dgNerve`, and constructs nontrivial
invertible and non-invertible examples over `ℤ` and cochain complexes.

## Main declarations

* `DGNatTrans.neg_neg`: pointwise double negation on `DGNatTrans F G`.
* `DGFunctor.isIso_iff_forall_exists_dgCompZero`,
  `DGFunctor.isIso_iff_forall_isIso_app`: objectwise invertibility characterizations in
  `DGFunctor R C D`.
* `DGFunctor.isIso_toQCatHom_map_of_forall_isIso_app`,
  `DGFunctor.isoMapDGNerve`, `DGFunctor.isoMapDGNerve_hom`,
  `DGFunctor.isoMapDGNerve_inv`: invertible `2`-morphisms in `SSet.QCat`.
* `DGFunctor.isCategoricalEquivalence_mapDGNerve_of_dgFunctorIso`,
  `DGFunctor.isEssentiallySurjective_mapDGNerve_of_dgFunctorIso`,
  `DGFunctor.isEquivalence_mapHomotopyCategory_mapDGNerve_of_dgFunctorIso`,
  `DGFunctor.isCategoricalEquivalence_mapDGNerve_of_categoryEquivalence`: equivalence
  preservation for DG functors up to natural isomorphism.
* `CategoryTheory.EnrichedCat.isCategoricalEquivalence_mapDGNerve_of_isIso`,
  `CategoryTheory.EnrichedCat.isEssentiallySurjective_mapDGNerve_of_isIso`,
  `CategoryTheory.EnrichedCat.isEquivalence_mapHomotopyCategory_mapDGNerve_of_isIso`,
  `CategoryTheory.EnrichedCat.isCategoricalEquivalence_mapDGNerve_of_equivalence`,
  `CategoryTheory.EnrichedCat.isEssentiallySurjective_mapDGNerve_of_equivalence`,
  `CategoryTheory.EnrichedCat.isEquivalence_mapHomotopyCategory_mapDGNerve_of_equivalence`:
  equivalence preservation for isomorphisms and unit-graded equivalences in `EnrichedCat`.
* `DGFunctor.IntSingleObj`, `DGFunctor.idIntSingleObj`,
  `DGFunctor.negEndIntSingleObj`, `DGFunctor.zeroEndIntSingleObj`,
  `DGFunctor.constZeroCochainDGFunctor`, `DGFunctor.idCochainDGFunctor`,
  `DGFunctor.zeroToConstZeroCochainNatTrans`: nontrivial invertible and non-invertible
  examples over `ℤ` and cochain complexes.
-/

public section

universe v u u₁ u₂

/-! ### 1. Algebraic operations on closed degree-zero DG natural transformations -/

namespace DGNatTrans

section Operations

open CategoryTheory TauCeti TauCeti.DGNerve SSet

variable {R : Type v} [CommRing R] {C : Type u₁} {D : Type u₂} [DGCategory R C] [DGCategory R D]

/-- Pointwise double negation `TauCeti.DGNatTrans.neg (TauCeti.DGNatTrans.neg α) = α` on
`DGNatTrans F G`. -/
@[simp, grind =]
theorem neg_neg {F G : EnrichedFunctor (CochainComplex (ModuleCat.{v} R) ℤ) C D}
    (α : DGNatTrans F G) : TauCeti.DGNatTrans.neg (TauCeti.DGNatTrans.neg α) = α :=
  TauCeti.DGNatTrans.ext_dgApp fun X ↦ by
    rw [TauCeti.DGNatTrans.dgApp_neg, TauCeti.DGNatTrans.dgApp_neg, _root_.neg_neg]

end Operations

end DGNatTrans

/-! ### 2. Natural isomorphisms in `DGFunctor` and categorical equivalences on `dgNerve` -/

namespace DGFunctor

section NaturalIsomorphisms

open CategoryTheory TauCeti TauCeti.DGNerve SSet

variable {R : Type v} [CommRing R] {C : Type u₁} {D : Type u₂} [DGCategory R C] [DGCategory R D]

/-- A morphism `α : F ⟶ G` in `DGFunctor R C D` is an isomorphism if and only if for every object
`X : C` its closed degree-zero component `α.dgApp X` admits a two-sided closed degree-zero inverse
under `dgCompZero`. -/
theorem isIso_iff_forall_exists_dgCompZero {F G : DGFunctor R C D} (α : F ⟶ G) :
    IsIso α ↔
      ∀ X : C, ∃ βX ∈ dgCycles R (G.toEnrichedFunctor.obj X) (F.toEnrichedFunctor.obj X),
        dgCompZero R (α.dgApp X) βX = dgId R (F.toEnrichedFunctor.obj X) ∧
          dgCompZero R βX (α.dgApp X) = dgId R (G.toEnrichedFunctor.obj X) := by
  constructor
  · intro hα X; let e := asIso α
    refine ⟨e.inv.dgApp X, e.inv.dgApp_mem_dgCycles X, ?_, ?_⟩
    · have h1 := congrArg (fun γ : F ⟶ F ↦ DGNatTrans.dgApp γ X) e.hom_inv_id
      rwa [show e.hom ≫ e.inv = DGNatTrans.comp α e.inv from rfl,
        show 𝟙 F = DGNatTrans.id F.toEnrichedFunctor from rfl,
        DGNatTrans.dgApp_comp, DGNatTrans.dgApp_id] at h1
    · have h2 := congrArg (fun γ : G ⟶ G ↦ DGNatTrans.dgApp γ X) e.inv_hom_id
      rwa [show e.inv ≫ e.hom = DGNatTrans.comp e.inv α from rfl,
        show 𝟙 G = DGNatTrans.id G.toEnrichedFunctor from rfl,
        DGNatTrans.dgApp_comp, DGNatTrans.dgApp_id] at h2
  · intro h; choose βX hβX hleft hright using h
    have hnat : ∀ {X Y : C} (n : ℤ) (f : DGHom R n X Y),
        dgComp R (G.toEnrichedFunctor.dgMap n f) (βX Y) (add_zero n) =
          dgComp R (βX X) (F.toEnrichedFunctor.dgMap n f) (zero_add n) := fun {X Y} n f ↦ by
      have hlY := (dgCompZero_def R (α.dgApp Y) (βX Y)).symm.trans (hleft Y)
      have hrX := (dgCompZero_def R (βX X) (α.dgApp X)).symm.trans (hright X)
      calc dgComp R (G.toEnrichedFunctor.dgMap n f) (βX Y) (add_zero n)
          = dgComp R (dgComp R (βX X) (α.dgApp X) (zero_add 0))
              (dgComp R (G.toEnrichedFunctor.dgMap n f) (βX Y) (add_zero n)) (zero_add n) := by
            rw [hrX, dgId_dgComp]
        _ = dgComp R (βX X) (dgComp R (F.toEnrichedFunctor.dgMap n f)
              (dgComp R (α.dgApp Y) (βX Y) (zero_add 0)) (add_zero n)) (zero_add n) := by
            rw [dgComp_assoc R _ _ _ (zero_add 0) (zero_add n) (by omega),
              ← dgComp_assoc R (α.dgApp X) _ (βX Y) (zero_add n) (add_zero n) (by omega),
              ← DGNatTrans.dgComp_dgMap_dgApp α f,
              dgComp_assoc R _ (α.dgApp Y) (βX Y) (add_zero n) (zero_add 0) (by omega)]
        _ = dgComp R (βX X) (F.toEnrichedFunctor.dgMap n f) (zero_add n) := by
            rw [hlY, dgComp_dgId]
    refine ⟨⟨DGNatTrans.ofDGApp βX hβX hnat, DGNatTrans.ext_dgApp fun X ↦ ?_,
      DGNatTrans.ext_dgApp fun X ↦ ?_⟩⟩
    · change (DGNatTrans.comp α _).dgApp X = (DGNatTrans.id F.toEnrichedFunctor).dgApp X
      rw [DGNatTrans.dgApp_comp, DGNatTrans.dgApp_ofDGApp, DGNatTrans.dgApp_id, hleft]
    · change (DGNatTrans.comp _ α).dgApp X = (DGNatTrans.id G.toEnrichedFunctor).dgApp X
      rw [DGNatTrans.dgApp_comp, DGNatTrans.dgApp_ofDGApp, DGNatTrans.dgApp_id, hright]

/-- A morphism `α : F ⟶ G` in `DGFunctor R C D` is an isomorphism if and only if for every object
`X : C` its underlying closed degree-zero morphism `ForgetEnrichment.homOf _ (α.app X)` is an
isomorphism in `ForgetEnrichment (CochainComplex (ModuleCat.{v} R) ℤ) D`. -/
theorem isIso_iff_forall_isIso_app {F G : DGFunctor R C D} (α : F ⟶ G) :
    IsIso α ↔
      ∀ X : C, IsIso (ForgetEnrichment.homOf (C := D)
        (CochainComplex (ModuleCat.{v} R) ℤ) (α.app X)) := by
  rw [isIso_iff_forall_exists_dgCompZero]
  refine forall_congr' fun X ↦ ⟨fun ⟨βX, hβX, hl, hr⟩ ↦ ?_, fun hX ↦ ?_⟩
  · refine ⟨⟨dgClosedHomOf R βX hβX, dgClosedHom_injective R ?_, dgClosedHom_injective R ?_⟩⟩
    · rw [dgClosedHom_comp, ← α.dgApp_eq_dgClosedHom, dgClosedHom_dgClosedHomOf,
        dgClosedHom_id, hl]; rfl
    · rw [dgClosedHom_comp, ← α.dgApp_eq_dgClosedHom, dgClosedHom_dgClosedHomOf,
        dgClosedHom_id, hr]; rfl
  · let e := asIso (ForgetEnrichment.homOf (C := D)
      (CochainComplex (ModuleCat.{v} R) ℤ) (α.app X))
    refine ⟨dgClosedHom R e.inv, dgClosedHom_mem_dgCycles R e.inv, ?_, ?_⟩
    · have h1 := congrArg (dgClosedHom R) e.hom_inv_id
      rw [dgClosedHom_comp, dgClosedHom_id] at h1
      change dgCompZero R (dgClosedHom R (ForgetEnrichment.homOf _ (α.app X)))
        (dgClosedHom R e.inv) = dgId R (F.toEnrichedFunctor.obj X) at h1
      rwa [← α.dgApp_eq_dgClosedHom] at h1
    · have h2 := congrArg (dgClosedHom R) e.inv_hom_id
      rw [dgClosedHom_comp, dgClosedHom_id] at h2
      change dgCompZero R (dgClosedHom R e.inv)
        (dgClosedHom R (ForgetEnrichment.homOf _ (α.app X))) =
        dgId R (G.toEnrichedFunctor.obj X) at h2
      rwa [← α.dgApp_eq_dgClosedHom] at h2

end NaturalIsomorphisms

section EquivalencePreservation

open CategoryTheory TauCeti TauCeti.DGNerve SSet

variable {R : Type v} [CommRing R] {C D : Type u} [DGCategory R C] [DGCategory R D]

/-- Whenever every component of `α : F ⟶ G` is an isomorphism in `ForgetEnrichment`, the induced
`2`-morphism `(toQCatHom R C D).map α` is invertible in `SSet.QCat`. -/
theorem isIso_toQCatHom_map_of_forall_isIso_app {F G : DGFunctor R C D} (α : F ⟶ G)
    (hα : ∀ X : C, IsIso (ForgetEnrichment.homOf (C := D)
      (CochainComplex (ModuleCat.{v} R) ℤ) (α.app X))) :
    IsIso ((toQCatHom R C D).map α) := by
  have : IsIso α := (isIso_iff_forall_isIso_app α).2 hα
  infer_instance

/-- A natural isomorphism `α : F ≅ G` in `DGFunctor R C D` induces an invertible `2`-morphism
between `F.toEnrichedFunctor.mapDGNerve` and `G.toEnrichedFunctor.mapDGNerve` in `SSet.QCat`. -/
noncomputable def isoMapDGNerve {F G : DGFunctor R C D} (α : F ≅ G) :
    (ObjectProperty.homMk F.toEnrichedFunctor.mapDGNerve :
      (⟨dgNerve R C, inferInstance⟩ : QCat.{max u v}) ⟶ ⟨dgNerve R D, inferInstance⟩) ≅
      ObjectProperty.homMk G.toEnrichedFunctor.mapDGNerve :=
  eqToIso (toQCatHom_obj F).symm ≪≫ (toQCatHom R C D).mapIso α ≪≫ eqToIso (toQCatHom_obj G)

/-- The forward `2`-morphism of `isoMapDGNerve α` is `DGNatTrans.toQCatTwoHom α.hom`. -/
@[simp]
theorem isoMapDGNerve_hom {F G : DGFunctor R C D} (α : F ≅ G) :
    (isoMapDGNerve α).hom = DGNatTrans.toQCatTwoHom α.hom := by
  dsimp only [isoMapDGNerve, Iso.trans_hom, eqToIso.hom, Functor.mapIso_hom]
  rw [toQCatHom_map]
  simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id,
    eqToHom_trans_assoc, Category.id_comp]

/-- The inverse `2`-morphism of `isoMapDGNerve α` is `DGNatTrans.toQCatTwoHom α.inv`. -/
@[simp]
theorem isoMapDGNerve_inv {F G : DGFunctor R C D} (α : F ≅ G) :
    (isoMapDGNerve α).inv = DGNatTrans.toQCatTwoHom α.inv := by
  dsimp only [isoMapDGNerve, Iso.trans_inv, eqToIso.inv, Functor.mapIso_inv]
  rw [toQCatHom_map]
  simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id,
    eqToHom_trans_assoc, Category.id_comp]

/-- If `F : C → D` and `G : D → C` form an equivalence of differential graded categories up to
natural isomorphism in `DGFunctor`, then `F.mapDGNerve` is a categorical equivalence of
quasicategories in `SSet.QCat`. -/
theorem isCategoricalEquivalence_mapDGNerve_of_dgFunctorIso
    (F : EnrichedFunctor (CochainComplex (ModuleCat.{v} R) ℤ) C D)
    (G : EnrichedFunctor (CochainComplex (ModuleCat.{v} R) ℤ) D C)
    (η : (⟨EnrichedFunctor.id (CochainComplex (ModuleCat.{v} R) ℤ) C⟩ : DGFunctor R C C) ≅
      ⟨F.comp (CochainComplex (ModuleCat.{v} R) ℤ) G⟩)
    (ε : (⟨G.comp (CochainComplex (ModuleCat.{v} R) ℤ) F⟩ : DGFunctor R D D) ≅
      ⟨EnrichedFunctor.id (CochainComplex (ModuleCat.{v} R) ℤ) D⟩) :
    QCat.IsCategoricalEquivalence
      (X := (⟨dgNerve R C, inferInstance⟩ : QCat.{max u v}))
      (Y := ⟨dgNerve R D, inferInstance⟩) (ObjectProperty.homMk F.mapDGNerve) := by
  let XC : QCat.{max u v} := ⟨dgNerve R C, inferInstance⟩
  let XD : QCat.{max u v} := ⟨dgNerve R D, inferInstance⟩
  have hidC : (ObjectProperty.homMk
      (EnrichedFunctor.id (CochainComplex (ModuleCat.{v} R) ℤ) C).mapDGNerve : XC ⟶ XC) = 𝟙 XC :=
    InducedCategory.hom_ext (EnrichedFunctor.id_mapDGNerve (R := R) (C := C))
  have hidD : (ObjectProperty.homMk
      (EnrichedFunctor.id (CochainComplex (ModuleCat.{v} R) ℤ) D).mapDGNerve : XD ⟶ XD) = 𝟙 XD :=
    InducedCategory.hom_ext (EnrichedFunctor.id_mapDGNerve (R := R) (C := D))
  have hFG : (ObjectProperty.homMk
      (F.comp (CochainComplex (ModuleCat.{v} R) ℤ) G).mapDGNerve : XC ⟶ XC) =
      (ObjectProperty.homMk F.mapDGNerve : XC ⟶ XD) ≫ ObjectProperty.homMk G.mapDGNerve :=
    InducedCategory.hom_ext (F.comp_mapDGNerve G)
  have hGF : (ObjectProperty.homMk
      (G.comp (CochainComplex (ModuleCat.{v} R) ℤ) F).mapDGNerve : XD ⟶ XD) =
      (ObjectProperty.homMk G.mapDGNerve : XD ⟶ XC) ≫ ObjectProperty.homMk F.mapDGNerve :=
    InducedCategory.hom_ext (G.comp_mapDGNerve F)
  exact (QCat.isCategoricalEquivalence_iff_exists_equivalence _).2
    ⟨Bicategory.Equivalence.mkOfAdjointifyCounit
      (eqToIso hidC.symm ≪≫ isoMapDGNerve η ≪≫ eqToIso hFG)
      (eqToIso hGF.symm ≪≫ isoMapDGNerve ε ≪≫ eqToIso hidD), rfl⟩

/-- Every equivalence of differential graded categories up to natural isomorphism in `DGFunctor`
induces an essentially surjective morphism on `dgNerve`. -/
theorem isEssentiallySurjective_mapDGNerve_of_dgFunctorIso
    (F : EnrichedFunctor (CochainComplex (ModuleCat.{v} R) ℤ) C D)
    (G : EnrichedFunctor (CochainComplex (ModuleCat.{v} R) ℤ) D C)
    (η : (⟨EnrichedFunctor.id (CochainComplex (ModuleCat.{v} R) ℤ) C⟩ : DGFunctor R C C) ≅
      ⟨F.comp (CochainComplex (ModuleCat.{v} R) ℤ) G⟩)
    (ε : (⟨G.comp (CochainComplex (ModuleCat.{v} R) ℤ) F⟩ : DGFunctor R D D) ≅
      ⟨EnrichedFunctor.id (CochainComplex (ModuleCat.{v} R) ℤ) D⟩) :
    SSet.IsEssentiallySurjective F.mapDGNerve :=
  (isCategoricalEquivalence_mapDGNerve_of_dgFunctorIso F G η ε).isEssentiallySurjective

/-- Every equivalence of differential graded categories up to natural isomorphism in `DGFunctor`
induces an equivalence `(SSet.mapHomotopyCategory F.mapDGNerve).IsEquivalence`. -/
theorem isEquivalence_mapHomotopyCategory_mapDGNerve_of_dgFunctorIso
    (F : EnrichedFunctor (CochainComplex (ModuleCat.{v} R) ℤ) C D)
    (G : EnrichedFunctor (CochainComplex (ModuleCat.{v} R) ℤ) D C)
    (η : (⟨EnrichedFunctor.id (CochainComplex (ModuleCat.{v} R) ℤ) C⟩ : DGFunctor R C C) ≅
      ⟨F.comp (CochainComplex (ModuleCat.{v} R) ℤ) G⟩)
    (ε : (⟨G.comp (CochainComplex (ModuleCat.{v} R) ℤ) F⟩ : DGFunctor R D D) ≅
      ⟨EnrichedFunctor.id (CochainComplex (ModuleCat.{v} R) ℤ) D⟩) :
    (SSet.mapHomotopyCategory F.mapDGNerve).IsEquivalence :=
  (isCategoricalEquivalence_mapDGNerve_of_dgFunctorIso F G η ε).isEquivalence_mapHomotopyCategory

/-- If `F` and `G` carry closed degree-zero natural transformations `η : Id ⟶ G ∘ F` and
`ε : F ∘ G ⟶ Id` whose components are invertible in `ForgetEnrichment`, then `F.mapDGNerve` is a
categorical equivalence of quasicategories. -/
theorem isCategoricalEquivalence_mapDGNerve_of_categoryEquivalence
    (F : EnrichedFunctor (CochainComplex (ModuleCat.{v} R) ℤ) C D)
    (G : EnrichedFunctor (CochainComplex (ModuleCat.{v} R) ℤ) D C)
    (η : DGNatTrans (EnrichedFunctor.id (CochainComplex (ModuleCat.{v} R) ℤ) C)
      (F.comp (CochainComplex (ModuleCat.{v} R) ℤ) G))
    (ε : DGNatTrans (G.comp (CochainComplex (ModuleCat.{v} R) ℤ) F)
      (EnrichedFunctor.id (CochainComplex (ModuleCat.{v} R) ℤ) D))
    (hη : ∀ X : C, IsIso (ForgetEnrichment.homOf (C := C)
      (CochainComplex (ModuleCat.{v} R) ℤ) (η.app X)))
    (hε : ∀ Y : D, IsIso (ForgetEnrichment.homOf (C := D)
      (CochainComplex (ModuleCat.{v} R) ℤ) (ε.app Y))) :
    QCat.IsCategoricalEquivalence
      (X := (⟨dgNerve R C, inferInstance⟩ : QCat.{max u v}))
      (Y := ⟨dgNerve R D, inferInstance⟩) (ObjectProperty.homMk F.mapDGNerve) :=
  let η' : (⟨EnrichedFunctor.id (CochainComplex (ModuleCat.{v} R) ℤ) C⟩ : DGFunctor R C C) ⟶
      ⟨F.comp (CochainComplex (ModuleCat.{v} R) ℤ) G⟩ := η
  let ε' : (⟨G.comp (CochainComplex (ModuleCat.{v} R) ℤ) F⟩ : DGFunctor R D D) ⟶
      ⟨EnrichedFunctor.id (CochainComplex (ModuleCat.{v} R) ℤ) D⟩ := ε
  isCategoricalEquivalence_mapDGNerve_of_dgFunctorIso F G
    (@asIso _ _ _ _ η' ((isIso_iff_forall_isIso_app η').2 hη))
    (@asIso _ _ _ _ ε' ((isIso_iff_forall_isIso_app ε').2 hε))

end EquivalencePreservation

end DGFunctor

namespace CategoryTheory.EnrichedCat

section DGCategoryEquivalence

open CategoryTheory TauCeti TauCeti.DGNerve SSet
open scoped Bicategory

variable {R : Type v} [CommRing R]
  {C D : EnrichedCat.{v, v + 1, u} (CochainComplex (ModuleCat.{v} R) ℤ)}

/-- Every isomorphism `F : C ⟶ D` in the `1`-category `EnrichedCat (CochainComplex (ModuleCat R) ℤ)`
of differential graded categories induces a categorical equivalence on `dgNerve`. -/
theorem isCategoricalEquivalence_mapDGNerve_of_isIso (F : C ⟶ D) [IsIso F] :
    QCat.IsCategoricalEquivalence
      (X := (⟨dgNerve R C, inferInstance⟩ : QCat.{max u v}))
      (Y := ⟨dgNerve R D, inferInstance⟩) (ObjectProperty.homMk F.mapDGNerve) :=
  let e := asIso F
  _root_.DGFunctor.isCategoricalEquivalence_mapDGNerve_of_dgFunctorIso F e.inv
    (eqToIso (congrArg DGFunctor.mk e.hom_inv_id).symm)
    (eqToIso (congrArg DGFunctor.mk e.inv_hom_id))

/-- Every isomorphism `F : C ⟶ D` in `EnrichedCat (CochainComplex (ModuleCat R) ℤ)` induces an
essentially surjective morphism on `dgNerve`. -/
theorem isEssentiallySurjective_mapDGNerve_of_isIso (F : C ⟶ D) [IsIso F] :
    SSet.IsEssentiallySurjective F.mapDGNerve :=
  (isCategoricalEquivalence_mapDGNerve_of_isIso F).isEssentiallySurjective

/-- Every isomorphism `F : C ⟶ D` in `EnrichedCat (CochainComplex (ModuleCat R) ℤ)` induces an
equivalence of homotopy categories on `dgNerve`. -/
theorem isEquivalence_mapHomotopyCategory_mapDGNerve_of_isIso (F : C ⟶ D) [IsIso F] :
    (SSet.mapHomotopyCategory F.mapDGNerve).IsEquivalence :=
  (isCategoricalEquivalence_mapDGNerve_of_isIso F).isEquivalence_mapHomotopyCategory

/-- Every equivalence `e : C ≌ D` in the bicategory `EnrichedCat (CochainComplex (ModuleCat R) ℤ)`
whose unit and counit lift to closed degree-zero differential graded natural transformations
(`DGNatTrans`) induces a categorical equivalence of quasicategories on `dgNerve`. -/
theorem isCategoricalEquivalence_mapDGNerve_of_equivalence (e : C ≌ D)
    (hη : ∃ η : DGNatTrans (𝟙 C) (e.hom ≫ e.inv), η.toOrdinary = e.unit.hom.out)
    (hε : ∃ ε : DGNatTrans (e.inv ≫ e.hom) (𝟙 D), ε.toOrdinary = e.counit.hom.out) :
    QCat.IsCategoricalEquivalence
      (X := (⟨dgNerve R C, inferInstance⟩ : QCat.{max u v}))
      (Y := ⟨dgNerve R D, inferInstance⟩) (ObjectProperty.homMk e.hom.mapDGNerve) := by
  obtain ⟨η, hη_eq⟩ := hη; obtain ⟨ε, hε_eq⟩ := hε
  have : IsIso e.unit.hom.out := ⟨⟨e.unit.inv.out,
    congrArg EnrichedNatTrans.out e.unit.hom_inv_id,
    congrArg EnrichedNatTrans.out e.unit.inv_hom_id⟩⟩
  have : IsIso e.counit.hom.out := ⟨⟨e.counit.inv.out,
    congrArg EnrichedNatTrans.out e.counit.hom_inv_id,
    congrArg EnrichedNatTrans.out e.counit.inv_hom_id⟩⟩
  refine _root_.DGFunctor.isCategoricalEquivalence_mapDGNerve_of_categoryEquivalence
    e.hom e.inv η ε (fun X ↦ ?_) (fun Y ↦ ?_)
  · rw [← UnitGradedNatTrans.toOrdinary_app, hη_eq]; infer_instance
  · rw [← UnitGradedNatTrans.toOrdinary_app, hε_eq]; infer_instance

/-- Every unit-graded equivalence `e : C ≌ D` in `EnrichedCat (CochainComplex (ModuleCat R) ℤ)`
induces an essentially surjective morphism on `dgNerve`. -/
theorem isEssentiallySurjective_mapDGNerve_of_equivalence (e : C ≌ D)
    (hη : ∃ η : DGNatTrans (𝟙 C) (e.hom ≫ e.inv), η.toOrdinary = e.unit.hom.out)
    (hε : ∃ ε : DGNatTrans (e.inv ≫ e.hom) (𝟙 D), ε.toOrdinary = e.counit.hom.out) :
    SSet.IsEssentiallySurjective e.hom.mapDGNerve :=
  (isCategoricalEquivalence_mapDGNerve_of_equivalence e hη hε).isEssentiallySurjective

/-- Every unit-graded equivalence `e : C ≌ D` in `EnrichedCat (CochainComplex (ModuleCat R) ℤ)`
induces an equivalence of homotopy categories on `dgNerve`. -/
theorem isEquivalence_mapHomotopyCategory_mapDGNerve_of_equivalence (e : C ≌ D)
    (hη : ∃ η : DGNatTrans (𝟙 C) (e.hom ≫ e.inv), η.toOrdinary = e.unit.hom.out)
    (hε : ∃ ε : DGNatTrans (e.inv ≫ e.hom) (𝟙 D), ε.toOrdinary = e.counit.hom.out) :
    (SSet.mapHomotopyCategory e.hom.mapDGNerve).IsEquivalence :=
  (isCategoricalEquivalence_mapDGNerve_of_equivalence e hη hε).isEquivalence_mapHomotopyCategory

end DGCategoryEquivalence

end CategoryTheory.EnrichedCat

/-! ### 3. Examples over `ℤ` and cochain complexes -/

namespace DGFunctor

section Witnesses

open CategoryTheory TauCeti TauCeti.DGNerve SSet

/-- The single-object differential graded category over `ℤ` associated to `ℤ` with its trivial
grading and zero differential (`TauCeti.isDGAlgebra_trivialGrading ℤ`). -/
abbrev IntSingleObj : Type := DGSingleObj (isDGAlgebra_trivialGrading ℤ)

/-- The identity differential graded endofunctor of `IntSingleObj` as an object of
`DGFunctor ℤ IntSingleObj IntSingleObj`. -/
@[expose]
noncomputable def idIntSingleObj : DGFunctor ℤ IntSingleObj IntSingleObj :=
  ⟨EnrichedFunctor.id (CochainComplex (ModuleCat.{0} ℤ) ℤ) IntSingleObj⟩

/-- Negation `-𝟙 : idIntSingleObj ⟶ idIntSingleObj` on `IntSingleObj`, acting by `-1 ∈ ℤˣ` on the
unique object. -/
@[expose]
noncomputable def negEndIntSingleObj : idIntSingleObj ⟶ idIntSingleObj :=
  DGNatTrans.neg (DGNatTrans.id idIntSingleObj.toEnrichedFunctor)

/-- Propositional unfolding of `DGFunctor.negEndIntSingleObj`. -/
lemma negEndIntSingleObj_def :
    negEndIntSingleObj = DGNatTrans.neg (DGNatTrans.id idIntSingleObj.toEnrichedFunctor) := rfl

/-- Negation `negEndIntSingleObj` is distinct from the identity `𝟙 idIntSingleObj`. -/
theorem negEndIntSingleObj_ne_id : negEndIntSingleObj ≠ 𝟙 idIntSingleObj := by
  intro h
  have h1 := congrArg (fun α : idIntSingleObj ⟶ idIntSingleObj ↦
    (DGSingleObj.dgHomEquiv (DGSingleObj.star (isDGAlgebra_trivialGrading ℤ))
      (DGSingleObj.star (isDGAlgebra_trivialGrading ℤ)) 0 (DGNatTrans.dgApp α _)).1) h
  change (DGSingleObj.dgHomEquiv _ _ 0 (negEndIntSingleObj.dgApp _)).1 =
    (DGSingleObj.dgHomEquiv _ _ 0 ((DGNatTrans.id _).dgApp _)).1 at h1
  rw [negEndIntSingleObj_def, DGNatTrans.dgApp_neg, DGNatTrans.dgApp_id,
    map_neg, Submodule.coe_neg, DGSingleObj.dgHomEquiv_dgId] at h1
  omega

/-- The endomorphism hom-type `idIntSingleObj ⟶ idIntSingleObj` in `DGFunctor` is nontrivial. -/
scoped instance instNontrivialHomIdIntSingleObj : Nontrivial (idIntSingleObj ⟶ idIntSingleObj) :=
  ⟨⟨negEndIntSingleObj, 𝟙 idIntSingleObj, negEndIntSingleObj_ne_id⟩⟩

/-- Negation `negEndIntSingleObj` is an isomorphism in `DGFunctor ℤ IntSingleObj IntSingleObj`
(squaring to the identity). -/
theorem isIso_negEndIntSingleObj : IsIso negEndIntSingleObj := by
  refine ⟨⟨negEndIntSingleObj, ?_, ?_⟩⟩ <;>
  · apply DGNatTrans.ext_dgApp; intro X
    change (DGNatTrans.comp negEndIntSingleObj negEndIntSingleObj).dgApp X =
      (DGNatTrans.id _).dgApp X
    rw [DGNatTrans.dgApp_comp, negEndIntSingleObj_def, DGNatTrans.dgApp_neg,
      DGNatTrans.dgApp_id, dgCompZero_def, neg_dgComp, dgComp_neg, neg_neg, dgComp_dgId]

/-- Negation `negEndIntSingleObj` induces an invertible `2`-morphism in `SSet.QCat` on
`dgNerve ℤ IntSingleObj`. -/
theorem isIso_toQCatTwoHom_negEndIntSingleObj :
    IsIso (DGNatTrans.toQCatTwoHom negEndIntSingleObj) := by
  let e : idIntSingleObj ≅ idIntSingleObj := @asIso _ _ _ _ _ isIso_negEndIntSingleObj
  rw [show DGNatTrans.toQCatTwoHom negEndIntSingleObj = (isoMapDGNerve e).hom from
    (isoMapDGNerve_hom e).symm]
  infer_instance

/-- The zero endomorphism `0 : idIntSingleObj ⟶ idIntSingleObj` on `IntSingleObj`, acting by
`0 : ℤ` on the unique object. -/
@[expose]
noncomputable def zeroEndIntSingleObj : idIntSingleObj ⟶ idIntSingleObj :=
  DGNatTrans.zero idIntSingleObj.toEnrichedFunctor idIntSingleObj.toEnrichedFunctor

/-- Propositional unfolding of `DGFunctor.zeroEndIntSingleObj`. -/
lemma zeroEndIntSingleObj_def :
    zeroEndIntSingleObj =
      DGNatTrans.zero idIntSingleObj.toEnrichedFunctor idIntSingleObj.toEnrichedFunctor := rfl

/-- The `2`-morphism in `SSet.QCat` induced by `zeroEndIntSingleObj` on `dgNerve ℤ IntSingleObj`
is not invertible. -/
theorem not_isIso_toQCatTwoHom_zeroEndIntSingleObj :
    ¬ IsIso (DGNatTrans.toQCatTwoHom zeroEndIntSingleObj) := by
  intro h
  let s := DGSingleObj.star (isDGAlgebra_trivialGrading ℤ)
  have heq := @DGNatTrans.isEquivalence_edgeMk_dgApp_of_isIso_toQCatTwoHom ℤ _
    IntSingleObj IntSingleObj _ _ _ _ zeroEndIntSingleObj h s
  rw [dgNerve.isEquivalence_edgeMk_iff] at heq
  have hz : zeroEndIntSingleObj.dgApp s = 0 := by
    rw [zeroEndIntSingleObj_def, DGNatTrans.dgApp_zero]
  have hhom : DGHomotopyCategory.homOf ℤ (zeroEndIntSingleObj.dgApp s)
      (zeroEndIntSingleObj.dgApp_mem_dgCycles s) = 0 :=
    (DGHomotopyCategory.homOf_eq_zero_iff ℤ _).2 (by rw [hz]; exact zero_mem _)
  rw [hhom] at heq
  obtain ⟨_, hcomp, -⟩ := heq.out
  rw [Limits.zero_comp] at hcomp
  have hid0 : (𝟙 (DGHomotopyCategory.of ℤ s) :
      DGHomotopyCategory.of ℤ s ⟶ DGHomotopyCategory.of ℤ s) = 0 := hcomp.symm
  rw [← DGHomotopyCategory.homOf_dgId ℤ s, DGHomotopyCategory.homOf_eq_zero_iff,
    mem_dgBoundaries] at hid0
  obtain ⟨η, hη⟩ := hid0
  have h2 := congrArg (fun g ↦ (DGSingleObj.dgHomEquiv s s 0 g).1) hη
  change (DGSingleObj.dgHomEquiv s s (-1 + 1) (dgDifferential ℤ (-1) η) : ℤ) =
    (DGSingleObj.dgHomEquiv s s 0 (dgId ℤ s) : ℤ) at h2
  rw [DGSingleObj.dgHomEquiv_dgDifferential (-1) η, LinearMap.zero_apply,
    DGSingleObj.dgHomEquiv_dgId] at h2
  omega

/-- The zero endomorphism `zeroEndIntSingleObj` is not an isomorphism in
`DGFunctor ℤ IntSingleObj IntSingleObj`. -/
theorem not_isIso_zeroEndIntSingleObj : ¬ IsIso zeroEndIntSingleObj := fun h ↦ by
  let e := asIso zeroEndIntSingleObj
  refine not_isIso_toQCatTwoHom_zeroEndIntSingleObj ?_
  rw [show DGNatTrans.toQCatTwoHom zeroEndIntSingleObj = (isoMapDGNerve e).hom from
    (isoMapDGNerve_hom e).symm]
  infer_instance

section CochainZeroFunctor

variable (R : Type v) [CommRing R]

private noncomputable def zeroCochainComplex : CochainComplex (ModuleCat.{v} R) ℤ :=
  (HomologicalComplex.single (ModuleCat.{v} R) (ComplexShape.up ℤ) 0).obj
    (ModuleCat.of R (R ⧸ (⊤ : Submodule R R)))

private lemma subsingleton_zeroCochainComplex_X (n : ℤ) :
    Subsingleton ((zeroCochainComplex R).X n) := by
  by_cases hn : n = 0
  · subst hn
    exact (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0
      (ModuleCat.of R (R ⧸ (⊤ : Submodule R R)))).toLinearEquiv.subsingleton
  · exact ModuleCat.subsingleton_of_isZero (HomologicalComplex.isZero_single_obj_X
      (ComplexShape.up ℤ) 0 (ModuleCat.of R (R ⧸ (⊤ : Submodule R R))) n hn)

/-- The constant zero differential graded endofunctor on `CochainComplex (ModuleCat.{v} R) ℤ`,
sending every complex to the zero complex and every homogeneous cochain to `0` (valid as a unital
DG functor because `dgId` on the zero complex vanishes). -/
noncomputable def constZeroCochainDGFunctor :
    DGFunctor R (CochainComplex (ModuleCat.{v} R) ℤ) (CochainComplex (ModuleCat.{v} R) ℤ) :=
  ⟨EnrichedFunctor.ofDGMap (R := R) (fun _ ↦ zeroCochainComplex R) (fun _ ↦ 0)
    (fun _ _ ↦ by simp)
    (fun _ ↦ by
      rw [LinearMap.zero_apply, dgId_linearHomComplex]
      apply CochainComplex.HomComplex.Cochain.ext; intro _ q _
      have := subsingleton_zeroCochainComplex_X R q
      ext x; exact Subsingleton.elim _ _)
    (fun _ _ _ ↦ by simp)⟩

/-- The identity differential graded endofunctor on `CochainComplex (ModuleCat.{v} R) ℤ`. -/
@[expose]
noncomputable def idCochainDGFunctor :
    DGFunctor R (CochainComplex (ModuleCat.{v} R) ℤ) (CochainComplex (ModuleCat.{v} R) ℤ) :=
  ⟨EnrichedFunctor.id (CochainComplex (ModuleCat.{v} R) ℤ) (CochainComplex (ModuleCat.{v} R) ℤ)⟩

/-- The zero DG natural transformation `0 : idCochainDGFunctor R ⟶ constZeroCochainDGFunctor R`
from the identity DG functor to the constant zero DG functor on cochain complexes. -/
@[expose]
noncomputable def zeroToConstZeroCochainNatTrans :
    idCochainDGFunctor R ⟶ constZeroCochainDGFunctor R :=
  DGNatTrans.zero (idCochainDGFunctor R).toEnrichedFunctor
    (constZeroCochainDGFunctor R).toEnrichedFunctor

/-- Propositional unfolding of `DGFunctor.zeroToConstZeroCochainNatTrans`. -/
lemma zeroToConstZeroCochainNatTrans_def :
    zeroToConstZeroCochainNatTrans R =
      DGNatTrans.zero (idCochainDGFunctor R).toEnrichedFunctor
        (constZeroCochainDGFunctor R).toEnrichedFunctor := rfl

/-- Over any `[Nontrivial R]` commutative ring (in particular `R = ℤ`), the `2`-morphism in
`SSet.QCat` induced by `zeroToConstZeroCochainNatTrans R` is not invertible. -/
theorem not_isIso_toQCatTwoHom_zeroToConstZeroCochainNatTrans [Nontrivial R] :
    ¬ IsIso (DGNatTrans.toQCatTwoHom (zeroToConstZeroCochainNatTrans R)) := by
  intro h
  let K : CochainComplex (ModuleCat.{v} R) ℤ :=
    (HomologicalComplex.single (ModuleCat.{v} R) (ComplexShape.up ℤ) 0).obj (ModuleCat.of R R)
  let oneK : K.X 0 :=
    (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (ModuleCat.of R R)).inv 1
  have heq := @DGNatTrans.isEquivalence_edgeMk_dgApp_of_isIso_toQCatTwoHom R _
    (CochainComplex (ModuleCat.{v} R) ℤ) (CochainComplex (ModuleCat.{v} R) ℤ) _ _ _ _
    (zeroToConstZeroCochainNatTrans R) h K
  rw [dgNerve.isEquivalence_edgeMk_iff] at heq
  have hz : (zeroToConstZeroCochainNatTrans R).dgApp K = 0 := by
    rw [zeroToConstZeroCochainNatTrans_def, DGNatTrans.dgApp_zero]
  have hhom : DGHomotopyCategory.homOf R ((zeroToConstZeroCochainNatTrans R).dgApp K)
      ((zeroToConstZeroCochainNatTrans R).dgApp_mem_dgCycles K) = 0 :=
    (DGHomotopyCategory.homOf_eq_zero_iff R _).2 (by rw [hz]; exact zero_mem _)
  rw [hhom] at heq
  obtain ⟨_, hcomp, -⟩ := heq.out
  rw [Limits.zero_comp] at hcomp
  have hid0 : (𝟙 (DGHomotopyCategory.of R K) :
      DGHomotopyCategory.of R K ⟶ DGHomotopyCategory.of R K) = 0 := hcomp.symm
  rw [← DGHomotopyCategory.homOf_dgId R K, DGHomotopyCategory.homOf_eq_zero_iff,
    mem_dgBoundaries] at hid0
  obtain ⟨η, hη⟩ := hid0
  have h2 := congrArg (cochainEval R oneK 0 0 (add_zero 0)) hη
  rw [cochainEval_apply, cochainEval_apply, dgDifferential_linearHomComplex] at h2
  have hdK : (K.d 0 (0 + 1)).hom oneK = 0 := by
    have hd0 : K.d 0 1 = 0 := (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0
      (ModuleCat.of R R) 1 (by decide)).eq_of_tgt _ _
    rw [show (0 : ℤ) + 1 = 1 from rfl, hd0]; rfl
  rw [CochainComplex.HomComplex.δ_v_apply_of_d_eq_zero
      (η : CochainComplex.HomComplex.Cochain K K (-1))
      (show (0 : ℤ) + -1 = -1 by omega) (show (0 : ℤ) + (-1 + 1) = 0 by omega) hdK] at h2
  have hd0' : K.d (-1) 0 = 0 := (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0
    (ModuleCat.of R R) (-1) (by decide)).eq_of_src _ _
  rw [hd0', ModuleCat.hom_zero, LinearMap.zero_apply, dgId_linearHomComplex,
    CochainComplex.HomComplex.Cochain.ofHom_v, HomologicalComplex.id_f, ModuleCat.hom_id,
    LinearMap.id_apply] at h2
  have h0 := congrArg (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0
    (ModuleCat.of R R)).hom h2.symm
  simp only [oneK, Iso.inv_hom_id_apply, map_zero] at h0
  exact one_ne_zero h0

/-- Over any `[Nontrivial R]` commutative ring (in particular `R = ℤ`), the zero natural
transformation `zeroToConstZeroCochainNatTrans R` from the identity DG functor to the zero DG
functor is not an isomorphism in `DGFunctor`. -/
theorem not_isIso_zeroToConstZeroCochainNatTrans [Nontrivial R] :
    ¬ IsIso (zeroToConstZeroCochainNatTrans R) := fun h ↦ by
  let e := asIso (zeroToConstZeroCochainNatTrans R)
  refine not_isIso_toQCatTwoHom_zeroToConstZeroCochainNatTrans R ?_
  rw [show DGNatTrans.toQCatTwoHom (zeroToConstZeroCochainNatTrans R) = (isoMapDGNerve e).hom from
    (isoMapDGNerve_hom e).symm]
  infer_instance

end CochainZeroFunctor

end Witnesses

end DGFunctor

end
