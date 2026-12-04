module

public import TauCeti.AlgebraicTopology.DGNerve.Functor
public import TauCeti.AlgebraicTopology.DGNerve.Quasicategory
public import TauCeti.AlgebraicTopology.Quasicategory.CategoricalEquivalence
public import TauCeti.AlgebraicTopology.Quasicategory.Core
public import TauCeti.CategoryTheory.DG.Functor.Category

import PaperLib.AlgebraicTopology.DGNerve.NaturalTransformation.Cylinder
import TauCeti.AlgebraicTopology.DGNerve.Equivalence
import TauCeti.CategoryTheory.EqToHom

/-!
# Bicategorical 2-Morphisms in `SSet.QCat` and Homotopy-Category Compatibility

This module constructs the functor `DGFunctor.toQCatHom` from `DGFunctor R C D` into the
hom-category of the strict bicategory `SSet.QCat` from `dgNerve R C` to `dgNerve R D`, and the
induced `2`-morphisms `DGNatTrans.toQCatTwoHom` for closed degree-zero differential graded
natural transformations `α : DGNatTrans F G`.

We prove that `toQCatTwoHom` preserves identities and composition, is compatible with
`SSet.QCat.homotopyCategoryFunctor` and `TauCeti.DGNatTrans.mapDGHomotopyCategory` via
`dgNerve.fromHomotopyCategory` and `dgNerve.toHomotopyCategory`, and detects invertibility on `H⁰`
and objectwise equivalences in `dgNerve R D`.

## Main declarations

* `DGFunctor.toQCatHom`, `DGFunctor.toQCatHom_obj`,
  `DGFunctor.toQCatHom_map`: functor from `DGFunctor R C D` into the hom-category of
  `SSet.QCat` from `dgNerve R C` to `dgNerve R D`.
* `DGNatTrans.toQCatTwoHom`, `DGNatTrans.toQCatTwoHom_id`,
  `DGNatTrans.toQCatTwoHom_comp`: `2`-morphisms in `SSet.QCat` induced by closed
  degree-zero DG natural transformations.
* `DGNatTrans.homotopyCategoryFunctor_map_toQCatTwoHom_app_heq`,
  `DGNatTrans.whiskerRight_homotopyCategoryFunctor_map_toQCatTwoHom`,
  `DGNatTrans.toHomotopyCategory_comp_homotopyCategoryFunctor_comp_fromHomotopyCategory`,
  `DGNatTrans.whiskerLeft_toHomotopyCategory_whiskerRight_fromHomotopyCategory`:
  compatibility of `toQCatTwoHom` with `H⁰` and `ho`.
* `DGNatTrans.isIso_mapDGHomotopyCategory_of_isIso_toQCatTwoHom`,
  `DGNatTrans.isEquivalence_edgeMk_dgApp_of_isIso_toQCatTwoHom`: detection of
  homotopy-category natural isomorphisms and objectwise equivalences from invertible `2`-morphisms.
-/

public section

universe v u

namespace DGFunctor

section QCatHomFunctor

open CategoryTheory MonoidalCategory MonoidalClosed CartesianMonoidalCategory
  Simplicial Opposite TauCeti TauCeti.DGNerve SSet

private noncomputable def mapDGNerveToIhom {R : Type v} [CommRing R] {C D : Type u}
    [DGCategory R C] [DGCategory R D] (F : DGFunctor R C D) :
    𝟙_ SSet ⟶ (ihom (dgNerve R C)).obj (dgNerve R D) :=
  Functor.natTransEquiv.symm F.toEnrichedFunctor.mapDGNerve

private lemma nerveToIhom_app_eq {R : Type v} [CommRing R] {C D : Type u}
    [DGCategory R C] [DGCategory R D] (F : DGFunctor R C D) :
    (nerveToIhom R C D).app (op ⦋0⦌) (nerveEquiv.symm F) =
      unitHomEquiv ((ihom (dgNerve R C)).obj (dgNerve R D)) (mapDGNerveToIhom F) :=
  nerveToIhom_app_nerveEquiv_symm_unitHomEquiv F

variable (R : Type v) [CommRing R] (C D : Type u) [DGCategory R C] [DGCategory R D]

private noncomputable def nerveToIhomHoFunctor :
    DGFunctor R C D ⥤ ((ihom (dgNerve R C)).obj (dgNerve R D)).HomotopyCategory where
  obj F := HomotopyCategory.mk
    (unitHomEquiv ((ihom (dgNerve R C)).obj (dgNerve R D)) (mapDGNerveToIhom F))
  map {F G} α :=
    eqToHom (congrArg HomotopyCategory.mk (nerveToIhom_app_eq F)).symm ≫
      HomotopyCategory.homMk ((nerve.edgeMk α).map (nerveToIhom R C D)) ≫
      eqToHom (congrArg HomotopyCategory.mk (nerveToIhom_app_eq G))
  map_id F := by
    have hid : (nerve.edgeMk (𝟙 F)).map (nerveToIhom R C D) =
        Edge.id ((nerveToIhom R C D).app (op ⦋0⦌) (nerveEquiv.symm F)) := by
      rw [nerve.edgeMk_id]; exact Edge.map_id _ _
    rw [hid, HomotopyCategory.homMk_id, Category.id_comp, eqToHom_trans, eqToHom_refl]
  map_comp {F G H} α β := by
    have hc : Nonempty (Edge.CompStruct (nerve.edgeMk α) (nerve.edgeMk β)
        (nerve.edgeMk (α ≫ β))) := (nerve.nonempty_compStruct_iff _ _ _).2 rfl
    rw [← HomotopyCategory.homMk_comp_homMk (hc.some.map (nerveToIhom R C D))]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

/-- The functor from `DGFunctor R C D` into the hom-category of the strict bicategory `SSet.QCat`
from `dgNerve R C` to `dgNerve R D`, sending each `F` to
`ObjectProperty.homMk F.toEnrichedFunctor.mapDGNerve` and each `α : F ⟶ G` to the `2`-morphism
classified by `(nerve.edgeMk α).map (nerveToIhom R C D)`. -/
noncomputable def toQCatHom :
    DGFunctor R C D ⥤
      ((⟨dgNerve R C, inferInstance⟩ : QCat.{max u v}) ⟶ ⟨dgNerve R D, inferInstance⟩) where
  obj F := ObjectProperty.homMk F.toEnrichedFunctor.mapDGNerve
  map α := CatEnrichedOrdinary.Hom.mk ((nerveToIhomHoFunctor R C D).map α)
  map_id F := CatEnrichedOrdinary.Hom.ext _ _ ((nerveToIhomHoFunctor R C D).map_id F)
  map_comp α β := CatEnrichedOrdinary.Hom.ext _ _ ((nerveToIhomHoFunctor R C D).map_comp α β)

variable {R C D}

/-- On objects, `DGFunctor.toQCatHom R C D` sends `F` to
`ObjectProperty.homMk F.toEnrichedFunctor.mapDGNerve`. -/
@[simp, grind =]
theorem toQCatHom_obj (F : DGFunctor R C D) :
    (toQCatHom R C D).obj F = ObjectProperty.homMk F.toEnrichedFunctor.mapDGNerve := by
  exact rfl

end QCatHomFunctor

end DGFunctor

namespace DGNatTrans

section QCatTwoHom

open CategoryTheory MonoidalCategory MonoidalClosed CartesianMonoidalCategory
  Simplicial Opposite TauCeti TauCeti.DGNerve SSet

variable {R : Type v} [CommRing R] {C D : Type u} [DGCategory R C] [DGCategory R D]
  {F G H : EnrichedFunctor (CochainComplex (ModuleCat.{v} R) ℤ) C D}

/-- The `2`-morphism in `SSet.QCat` from `ObjectProperty.homMk F.mapDGNerve` to
`ObjectProperty.homMk G.mapDGNerve` induced by a closed degree-zero differential graded natural
transformation `α : DGNatTrans F G`. -/
noncomputable def toQCatTwoHom (α : DGNatTrans F G) :
    (ObjectProperty.homMk F.mapDGNerve :
      (⟨dgNerve R C, inferInstance⟩ : QCat.{max u v}) ⟶ ⟨dgNerve R D, inferInstance⟩) ⟶
      ObjectProperty.homMk G.mapDGNerve :=
  CatEnrichedOrdinary.Hom.mk
    ((_root_.DGFunctor.nerveToIhomHoFunctor R C D).map (X := ⟨F⟩) (Y := ⟨G⟩) α)

/-- `toQCatTwoHom` sends the identity DG natural transformation `DGNatTrans.id F` to the identity
`2`-morphism in `SSet.QCat`. -/
@[simp, grind =]
theorem toQCatTwoHom_id (F : EnrichedFunctor (CochainComplex (ModuleCat.{v} R) ℤ) C D) :
    toQCatTwoHom (DGNatTrans.id F) = 𝟙 _ :=
  CatEnrichedOrdinary.Hom.ext _ _ ((_root_.DGFunctor.nerveToIhomHoFunctor R C D).map_id ⟨F⟩)

/-- `toQCatTwoHom` sends vertical composition `DGNatTrans.comp α β` to composition of `2`-morphisms
in `SSet.QCat`. -/
@[simp, grind =]
theorem toQCatTwoHom_comp (α : DGNatTrans F G) (β : DGNatTrans G H) :
    toQCatTwoHom (DGNatTrans.comp α β) = toQCatTwoHom α ≫ toQCatTwoHom β :=
  CatEnrichedOrdinary.Hom.ext _ _
    ((_root_.DGFunctor.nerveToIhomHoFunctor R C D).map_comp (X := ⟨F⟩) (Y := ⟨G⟩) (Z := ⟨H⟩) α β)

/-- Applying `SSet.QCat.homotopyCategoryFunctor` to `toQCatTwoHom α` and evaluating at the vertex
`(dgNerveEquiv R C).symm X` produces `HomotopyCategory.homMk (dgNerve.edgeMk R D ⟨α.dgApp X, ...⟩)`
up to heterogeneous equality along the vertex identifications. -/
theorem homotopyCategoryFunctor_map_toQCatTwoHom_app_heq (α : DGNatTrans F G) (X : C) :
    ((QCat.homotopyCategoryFunctor
        (⟨dgNerve R C, inferInstance⟩ : QCat.{max u v})
        ⟨dgNerve R D, inferInstance⟩).map (toQCatTwoHom α)).app
      (HomotopyCategory.mk ((dgNerveEquiv R C).symm X)) ≍
    HomotopyCategory.homMk (dgNerve.edgeMk R D ⟨α.dgApp X, α.dgApp_mem_dgCycles X⟩) := by
  let x₀ : (dgNerve R C) _⦋0⦌ := (dgNerveEquiv R C).symm X
  let e := (nerve.edgeMk (x := (⟨F⟩ : DGFunctor R C D)) (y := ⟨G⟩) α).map
    (DGFunctor.nerveToIhom R C D)
  have hmap : ((QCat.homotopyCategoryFunctor
        (⟨dgNerve R C, inferInstance⟩ : QCat.{max u v})
        ⟨dgNerve R D, inferInstance⟩).map (toQCatTwoHom α)).app (HomotopyCategory.mk x₀) ≍
      ((ihomHoFunctor (dgNerve R C) (dgNerve R D)).map
        ((DGFunctor.nerveToIhomHoFunctor R C D).map (X := ⟨F⟩) (Y := ⟨G⟩) α)).app
        (HomotopyCategory.mk x₀) := by
    rw [QCat.homotopyCategoryFunctor_map]
    simp only [NatTrans.comp_app, eqToHom_app, eqToHom_comp_heq_iff, comp_eqToHom_heq_iff]; rfl
  refine hmap.trans ?_
  dsimp only [DGFunctor.nerveToIhomHoFunctor]
  rw [Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map,
    NatTrans.comp_app, NatTrans.comp_app, eqToHom_app, eqToHom_app, ihomHoFunctor_map_homMk_app]
  simp only [Category.assoc, eqToHom_trans, eqToHom_comp_heq_iff, comp_eqToHom_heq_iff]
  set eL := (Edge.mk (X := dgNerve R C ⊗ (ihom (dgNerve R C)).obj (dgNerve R D))
    (x₀ := (x₀, _)) (x₁ := (x₀, _)) ((dgNerve R C).σ 0 x₀, e.edge) _ _).map
      ((ihom.ev (dgNerve R C)).app (dgNerve R D))
  have hedge : eL.edge = (dgNerve.edgeMk R D ⟨α.dgApp X, α.dgApp_mem_dgCycles X⟩).edge := by
    let p₁ := ((dgNerve R C).σ 0 x₀,
      ComposableArrows.mk₁ (X₀ := (⟨F⟩ : DGFunctor R C D)) (X₁ := ⟨G⟩) α)
    have h1 := congrArg (fun φ : dgNerve R C ⊗ nerve (DGFunctor R C D) ⟶ dgNerve R D ↦
        φ.app (op ⦋1⦌) p₁)
      (by rw [DGFunctor.nerveToIhom_def, whiskerLeft_curry_ihom_ev_app] :
        dgNerve R C ◁ DGFunctor.nerveToIhom R C D ≫ (ihom.ev (dgNerve R C)).app (dgNerve R D) =
          (β_ (dgNerve R C) (nerve (DGFunctor R C D))).hom ≫ DGFunctor.nerveEval R C D)
    have h2 : stdSimplex.asOrderHom (SSet.verticalEdge x₀).2 = OrderHom.id := by
      apply OrderHom.ext; funext k; fin_cases k
      · change (SSet.verticalEdge x₀).2 0 = 0
        rw [SSet.verticalEdge_snd, stdSimplex.edge_apply_zero]
      · change (SSet.verticalEdge x₀).2 1 = 1
        rw [SSet.verticalEdge_snd, stdSimplex.edge_apply_one]
    have h3 : (((β_ (dgNerve R C) (nerve (DGFunctor R C D))).hom ≫
        DGFunctor.nerveEval R C D).app (op ⦋1⦌)) p₁ =
        (dgNerveCylinder α).app (op ⦋1⦌) (SSet.verticalEdge x₀) := by
      rw [dgNerveCylinder_def, h2, SSet.verticalEdge_fst]
      exact (DGFunctor.nerveEval_def R C D
        ((ComposableArrows.mk₁ (X₀ := (⟨F⟩ : DGFunctor R C D)) (X₁ := ⟨G⟩) α,
          (dgNerve R C).σ 0 x₀) :
          (nerve (DGFunctor R C D) ⊗ dgNerve R C).obj (op ⦋1⦌))).symm
    exact h1.trans (h3.trans (dgNerveCylinder_app_verticalEdge α X))
  obtain ⟨hs, ht, hh⟩ := (Arrow.mk_eq_mk_iff _ _).1
    (Truncated.HomotopyCategory.congr_arrowMk_homMk eL.toTruncated
      (dgNerve.edgeMk R D ⟨α.dgApp X, α.dgApp_mem_dgCycles X⟩).toTruncated hedge)
  exact (conj_eqToHom_iff_heq _ _ hs ht).1 hh

/-- Whiskering the image of `toQCatTwoHom α` under `SSet.QCat.homotopyCategoryFunctor` on the right
with `dgNerve.fromHomotopyCategory R D` recovers `α.mapDGHomotopyCategory` whiskered on the left
with `dgNerve.fromHomotopyCategory R C`. -/
theorem whiskerRight_homotopyCategoryFunctor_map_toQCatTwoHom (α : DGNatTrans F G) :
    Functor.whiskerRight
      ((QCat.homotopyCategoryFunctor
        (⟨dgNerve R C, inferInstance⟩ : QCat.{max u v})
        ⟨dgNerve R D, inferInstance⟩).map (toQCatTwoHom α))
      (dgNerve.fromHomotopyCategory R D) =
    eqToHom ((congrArg (· ⋙ dgNerve.fromHomotopyCategory R D)
        (QCat.homotopyCategoryFunctor_obj
          (X := (⟨dgNerve R C, inferInstance⟩ : QCat.{max u v}))
          (Y := ⟨dgNerve R D, inferInstance⟩) (ObjectProperty.homMk F.mapDGNerve))).trans
        F.mapDGNerve_comp_fromHomotopyCategory) ≫
      Functor.whiskerLeft (dgNerve.fromHomotopyCategory R C) α.mapDGHomotopyCategory ≫
      eqToHom ((congrArg (· ⋙ dgNerve.fromHomotopyCategory R D)
        (QCat.homotopyCategoryFunctor_obj
          (X := (⟨dgNerve R C, inferInstance⟩ : QCat.{max u v}))
          (Y := ⟨dgNerve R D, inferInstance⟩) (ObjectProperty.homMk G.mapDGNerve))).trans
        G.mapDGNerve_comp_fromHomotopyCategory).symm := by
  ext x
  obtain ⟨x, rfl⟩ := Truncated.HomotopyCategory.mk_surjective x
  obtain ⟨X, rfl⟩ := (dgNerveEquiv R C).symm.surjective x
  simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app, eqToHom_app]
  refine (conj_eqToHom_iff_heq' _ _ _ _).2 ?_
  have hObj (J : EnrichedFunctor (CochainComplex (ModuleCat.{v} R) ℤ) C D) :
      ((QCat.homotopyCategoryFunctor
        (⟨dgNerve R C, inferInstance⟩ : QCat.{max u v})
        ⟨dgNerve R D, inferInstance⟩).obj (ObjectProperty.homMk J.mapDGNerve)).obj
        (HomotopyCategory.mk ((dgNerveEquiv R C).symm X)) =
        HomotopyCategory.mk ((dgNerveEquiv R D).symm (J.obj X)) := by
    refine (Functor.congr_obj (QCat.homotopyCategoryFunctor_obj
      (X := (⟨dgNerve R C, inferInstance⟩ : QCat.{max u v}))
      (Y := ⟨dgNerve R D, inferInstance⟩) (ObjectProperty.homMk J.mapDGNerve)) _).trans ?_
    dsimp only [ObjectProperty.homMk_hom]
    rw [mapHomotopyCategory_obj_mk, EnrichedFunctor.mapDGNerve_app,
      dgNerveEquiv_symm_apply, EnrichedFunctor.mapDGNerveSimplex_vertex, ← dgNerveEquiv_symm_apply]
  have h1 := (dgNerve.fromHomotopyCategory R D).map_heq (hObj F) (hObj G)
    (homotopyCategoryFunctor_map_toQCatTwoHom_app_heq α X)
  rw [dgNerve.fromHomotopyCategory_map_homMk_edgeMk] at h1
  simp only [heq_eqToHom_comp_iff, heq_comp_eqToHom_iff] at h1
  have hobj : (dgNerve.fromHomotopyCategory R C).obj
      (HomotopyCategory.mk ((dgNerveEquiv R C).symm X)) = DGHomotopyCategory.of R X := by
    rw [dgNerve.fromHomotopyCategory_obj_mk, Equiv.apply_symm_apply]
  have ha : α.mapDGHomotopyCategory.app
      ((dgNerve.fromHomotopyCategory R C).obj (HomotopyCategory.mk ((dgNerveEquiv R C).symm X))) ≍
      α.mapDGHomotopyCategory.app (DGHomotopyCategory.of R X) := by rw [hobj]
  refine h1.trans (ha.trans (heq_of_eq ?_)).symm
  rw [TauCeti.DGNatTrans.mapDGHomotopyCategory_app]
  exact (DGHomotopyCategory.homOf_eq_iff R _ _).2
    (by rw [← α.dgApp_eq_dgClosedHom, sub_self]; exact zero_mem _)

/-- Conjugating `(QCat.homotopyCategoryFunctor _ _).obj (ObjectProperty.homMk J.mapDGNerve)` by
`dgNerve.toHomotopyCategory R C` and `dgNerve.fromHomotopyCategory R D` recovers
`J.mapDGHomotopyCategory`. -/
theorem toHomotopyCategory_comp_homotopyCategoryFunctor_comp_fromHomotopyCategory
    (J : EnrichedFunctor (CochainComplex (ModuleCat.{v} R) ℤ) C D) :
    dgNerve.toHomotopyCategory R C ⋙
      ((QCat.homotopyCategoryFunctor
        (⟨dgNerve R C, inferInstance⟩ : QCat.{max u v})
        ⟨dgNerve R D, inferInstance⟩).obj (ObjectProperty.homMk J.mapDGNerve) ⋙
        dgNerve.fromHomotopyCategory R D) =
      J.mapDGHomotopyCategory := by
  have h0 : (QCat.homotopyCategoryFunctor
      (⟨dgNerve R C, inferInstance⟩ : QCat.{max u v})
      ⟨dgNerve R D, inferInstance⟩).obj (ObjectProperty.homMk J.mapDGNerve) =
      SSet.mapHomotopyCategory J.mapDGNerve :=
    QCat.homotopyCategoryFunctor_obj
      (X := (⟨dgNerve R C, inferInstance⟩ : QCat.{max u v}))
      (Y := ⟨dgNerve R D, inferInstance⟩) (ObjectProperty.homMk J.mapDGNerve)
  rw [h0, J.mapDGNerve_comp_fromHomotopyCategory, ← Functor.assoc,
    dgNerve.toHomotopyCategory_comp_fromHomotopyCategory, Functor.id_comp]

/-- Transporting `(QCat.homotopyCategoryFunctor _ _).map (toQCatTwoHom α)` across both
`dgNerve.toHomotopyCategory R C` and `dgNerve.fromHomotopyCategory R D` recovers the induced
homotopy-category natural transformation `α.mapDGHomotopyCategory : H⁰(F) ⟶ H⁰(G)`. -/
theorem whiskerLeft_toHomotopyCategory_whiskerRight_fromHomotopyCategory (α : DGNatTrans F G) :
    Functor.whiskerLeft (dgNerve.toHomotopyCategory R C)
      (Functor.whiskerRight
        ((QCat.homotopyCategoryFunctor
          (⟨dgNerve R C, inferInstance⟩ : QCat.{max u v})
          ⟨dgNerve R D, inferInstance⟩).map (toQCatTwoHom α))
        (dgNerve.fromHomotopyCategory R D)) =
    eqToHom (toHomotopyCategory_comp_homotopyCategoryFunctor_comp_fromHomotopyCategory F) ≫
      α.mapDGHomotopyCategory ≫
      eqToHom
        (toHomotopyCategory_comp_homotopyCategoryFunctor_comp_fromHomotopyCategory G).symm := by
  ext ⟨X⟩
  rw [whiskerRight_homotopyCategoryFunctor_map_toQCatTwoHom]
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app, eqToHom_app]
  refine (conj_eqToHom_iff_heq' _ _ _ _).2 ?_
  simp only [eqToHom_comp_heq_iff, comp_eqToHom_heq_iff]
  have hobj : (dgNerve.fromHomotopyCategory R C).obj
      ((dgNerve.toHomotopyCategory R C).obj (DGHomotopyCategory.of R X)) =
      DGHomotopyCategory.of R X := by
    rw [dgNerve.toHomotopyCategory_obj, DGHomotopyCategory.underlying_of,
      dgNerve.fromHomotopyCategory_obj_mk, Equiv.apply_symm_apply]
  change α.mapDGHomotopyCategory.app
      ((dgNerve.fromHomotopyCategory R C).obj
        ((dgNerve.toHomotopyCategory R C).obj (DGHomotopyCategory.of R X))) ≍
    α.mapDGHomotopyCategory.app (DGHomotopyCategory.of R X)
  rw [hobj]

private lemma isIso_of_eqToHom_conj {E : Type*} [Category* E] {a b a' b' : E}
    (ha : a' = a) (hb : b = b') (f : a ⟶ b) (hf : IsIso (eqToHom ha ≫ f ≫ eqToHom hb)) :
    IsIso f := by subst ha hb; simpa using hf

/-- If `toQCatTwoHom α` is an invertible `2`-morphism in `SSet.QCat`, then `α.mapDGHomotopyCategory`
is a natural isomorphism in `DGHomotopyCategory R C ⥤ DGHomotopyCategory R D`. -/
theorem isIso_mapDGHomotopyCategory_of_isIso_toQCatTwoHom (α : DGNatTrans F G)
    [IsIso (toQCatTwoHom α)] : IsIso α.mapDGHomotopyCategory := by
  let φ := (QCat.homotopyCategoryFunctor
    (⟨dgNerve R C, inferInstance⟩ : QCat.{max u v})
    ⟨dgNerve R D, inferInstance⟩).map (toQCatTwoHom α)
  have h2 : IsIso (Functor.whiskerRight φ (dgNerve.fromHomotopyCategory R D)) :=
    ((Functor.whiskeringRight _ _ _).obj (dgNerve.fromHomotopyCategory R D)).map_isIso _
  have h3 : IsIso (Functor.whiskerLeft (dgNerve.toHomotopyCategory R C)
      (Functor.whiskerRight φ (dgNerve.fromHomotopyCategory R D))) :=
    ((Functor.whiskeringLeft _ _ _).obj (dgNerve.toHomotopyCategory R C)).map_isIso _
  rw [whiskerLeft_toHomotopyCategory_whiskerRight_fromHomotopyCategory] at h3
  exact isIso_of_eqToHom_conj _ _ _ h3

/-- If `toQCatTwoHom α` is invertible in `SSet.QCat`, then for every object `X : C` the edge of
`dgNerve R D` classified by `α.dgApp X` is an equivalence in `dgNerve R D`. -/
theorem isEquivalence_edgeMk_dgApp_of_isIso_toQCatTwoHom (α : DGNatTrans F G)
    [IsIso (toQCatTwoHom α)] (X : C) :
    (dgNerve.edgeMk R D ⟨α.dgApp X, α.dgApp_mem_dgCycles X⟩).IsEquivalence := by
  have := isIso_mapDGHomotopyCategory_of_isIso_toQCatTwoHom α
  rw [dgNerve.isEquivalence_edgeMk_iff]
  have happ : IsIso (α.mapDGHomotopyCategory.app (DGHomotopyCategory.of R X)) := inferInstance
  rw [TauCeti.DGNatTrans.mapDGHomotopyCategory_app] at happ
  have hcl : DGHomotopyCategory.homOf R
      (dgClosedHom R (ForgetEnrichment.homOf (C := D)
        (CochainComplex (ModuleCat.{v} R) ℤ) (α.app X)))
      (dgClosedHom_mem_dgCycles R _) =
      DGHomotopyCategory.homOf R (α.dgApp X) (α.dgApp_mem_dgCycles X) :=
    (DGHomotopyCategory.homOf_eq_iff R _ _).2
      (by rw [← α.dgApp_eq_dgClosedHom, sub_self]; exact zero_mem _)
  rwa [hcl] at happ

end QCatTwoHom

end DGNatTrans

namespace DGFunctor

section QCatHomMap

open CategoryTheory MonoidalCategory MonoidalClosed CartesianMonoidalCategory
  Simplicial Opposite TauCeti TauCeti.DGNerve SSet

variable {R : Type v} [CommRing R] {C D : Type u} [DGCategory R C] [DGCategory R D]

/-- `DGFunctor.toQCatHom` acts on morphisms by `_root_.DGNatTrans.toQCatTwoHom`. -/
theorem toQCatHom_map {F' G' : DGFunctor R C D} (α : F' ⟶ G') :
    (toQCatHom R C D).map α =
      eqToHom (toQCatHom_obj F') ≫
        _root_.DGNatTrans.toQCatTwoHom α ≫ eqToHom (toQCatHom_obj G').symm :=
  CatEnrichedOrdinary.Hom.ext _ _ ((Category.id_comp _).trans (Category.comp_id _)).symm

end QCatHomMap

end DGFunctor

end
