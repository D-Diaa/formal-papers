/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.CategoryTheory.Functor.Derived.Adjunction
public import Mathlib.CategoryTheory.Functor.Derived.PointwiseLeftDerived
public import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLEGT
public import PaperLib.AlgebraicGeometry.Cohomology.Etale.ProjBundle.HigherDirectImage

/-!
# Derived Adjunctions on $D^+$, Shifted `Ext` Morphisms, and Truncation Bijectivity

Following A. Grothendieck (*Tohoku Math. J.* **9** (1957), Ch. V) and J.-L. Verdier (*Catégories
dérivées*, SGA 4½), this module develops general homological infrastructure on bounded-below
derived categories `DerivedCategory.Plus`:

1. **Exact Functors and Derived Adjunction on $D^+$**: lifts any exact additive functor
   `G : C₁ ⥤ C₂` to `mapDerivedCategoryPlus G : DerivedCategory.Plus C₁ ⥤ DerivedCategory.Plus C₂`,
   constructs the derived adjunction `derivedPlusAdjunction : mapDerivedCategoryPlus G ⊣
   F.rightDerivedFunctorPlus` for `G ⊣ F`, and evaluates its `homEquiv.symm` on
   `singlePlusRightDerivedComparison`.
2. **Shifted `Ext` Composition and Truncation Bijectivity**: lifts `Ext X Y p` to shifted
   morphisms `extToSinglePlusShiftHom : X[-t] ⟶ Y[-s]` (`p + s = t`), proves compatibility with
   `Ext.comp` and exact functors, and proves `bijective_comp_of_isLE_of_homology_isIso` for
   `t`-truncated derived morphisms.

All proofs use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public noncomputable section

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits CategoryTheory.Abelian
  CategoryTheory.Triangulated CategoryTheory.Pretriangulated PaperLib

namespace PaperLib.AlgebraicGeometry.Cohomology.Etale.ProjBundle.DerivedPlusAdj

universe u

/-! ### 1. Exact Functors and Derived Adjunction on $D^+$ -/

section DerivedPlusAdjunction

variable {C₁ C₂ : Type*} [Category* C₁] [Category* C₂] [Abelian C₁] [Abelian C₂]
  [HasDerivedCategory C₁] [HasDerivedCategory C₂]

/-- Lift an exact additive functor `G : C₁ ⥤ C₂` to `DerivedCategory.Plus C₁ ⥤
DerivedCategory.Plus C₂`. -/
@[expose] def mapDerivedCategoryPlus (G : C₁ ⥤ C₂) [G.Additive] [PreservesFiniteLimits G]
    [PreservesFiniteColimits G] : DerivedCategory.Plus C₁ ⥤ DerivedCategory.Plus C₂ :=
  ObjectProperty.lift _ (DerivedCategory.Plus.ι ⋙ G.mapDerivedCategory) fun K ↦ by
    obtain ⟨n, hn⟩ := K.property; have : K.obj.IsGE n := hn
    obtain ⟨K₀, _, ⟨eK⟩⟩ := DerivedCategory.exists_iso_Q_obj_of_isGE K.obj n
    have : CochainComplex.IsStrictlyGE ((G.mapHomologicalComplex (.up ℤ)).obj K₀) n := inferInstance
    let eObj : DerivedCategory.Q.obj ((G.mapHomologicalComplex (.up ℤ)).obj K₀) ≅
        G.mapDerivedCategory.obj (DerivedCategory.Plus.ι.obj K) :=
      G.mapDerivedCategoryFactors.symm.app K₀ ≪≫ G.mapDerivedCategory.mapIso eK.symm
    exact ⟨n, DerivedCategory.TStructure.t.isGE_of_iso eObj n⟩

/-- `mapDerivedCategoryPlus G` commutes with `DerivedCategory.Plus.ι`. -/
@[expose] def mapDerivedCategoryPlusCompιIso (G : C₁ ⥤ C₂) [G.Additive] [PreservesFiniteLimits G]
    [PreservesFiniteColimits G] :
    mapDerivedCategoryPlus G ⋙ DerivedCategory.Plus.ι ≅
      DerivedCategory.Plus.ι ⋙ G.mapDerivedCategory := Iso.refl _

instance additive_mapDerivedCategoryPlus (G : C₁ ⥤ C₂) [G.Additive] [PreservesFiniteLimits G]
    [PreservesFiniteColimits G] : (mapDerivedCategoryPlus G).Additive :=
  have := Functor.additive_of_iso (mapDerivedCategoryPlusCompιIso G).symm
  Functor.additive_of_comp_faithful _ DerivedCategory.Plus.ι

/-- Natural isomorphism `G.mapCochainComplexPlus ⋙ Q ≅ Q ⋙ mapDerivedCategoryPlus G`. -/
@[expose] def mapDerivedCategoryPlusFactors (G : C₁ ⥤ C₂) [G.Additive] [PreservesFiniteLimits G]
    [PreservesFiniteColimits G] :
    G.mapCochainComplexPlus ⋙ DerivedCategory.Plus.Q ≅
      DerivedCategory.Plus.Q ⋙ mapDerivedCategoryPlus G :=
  ((DerivedCategory.TStructure.t (C := C₂)).plus.fullyFaithfulι.whiskeringRight _).preimageIso <|
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft G.mapCochainComplexPlus
      (DerivedCategory.Plus.QCompιIso C₂) ≪≫ (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight G.mapCochainComplexPlusCompι DerivedCategory.Q ≪≫
      Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft (CochainComplex.Plus.ι C₁)
        G.mapDerivedCategoryFactors.symm ≪≫ (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (DerivedCategory.Plus.QCompιIso C₁).symm G.mapDerivedCategory ≪≫
      Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft DerivedCategory.Plus.Q (mapDerivedCategoryPlusCompιIso G).symm

/-- Natural isomorphism `singleFunctor C₁ p ⋙ mapDerivedCategoryPlus G ≅
G ⋙ singleFunctor C₂ p`. -/
@[expose] def mapDerivedCategoryPlusSingleIso (G : C₁ ⥤ C₂) [G.Additive] [PreservesFiniteLimits G]
    [PreservesFiniteColimits G] (p : ℤ) :
    DerivedCategory.Plus.singleFunctor C₁ p ⋙ mapDerivedCategoryPlus G ≅
      G ⋙ DerivedCategory.Plus.singleFunctor C₂ p :=
  ((DerivedCategory.TStructure.t (C := C₂)).plus.fullyFaithfulι.whiskeringRight _).preimageIso <|
    Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft (DerivedCategory.Plus.singleFunctor C₁ p)
        (mapDerivedCategoryPlusCompιIso G) ≪≫ (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (DerivedCategory.Plus.singleFunctorιIso C₁ p) G.mapDerivedCategory ≪≫
      G.mapDerivedCategorySingleFunctor p ≪≫
      Functor.isoWhiskerLeft G (DerivedCategory.Plus.singleFunctorιIso C₂ p).symm ≪≫
      (Functor.associator _ _ _).symm

/-- Natural isomorphism `mapDerivedCategoryPlus G ⋙ homologyFunctor C₂ p ≅
homologyFunctor C₁ p ⋙ G`. -/
@[expose] def mapDerivedCategoryPlusHomologyIso (G : C₁ ⥤ C₂) [G.Additive]
    [PreservesFiniteLimits G] [PreservesFiniteColimits G] (p : ℤ) :
    mapDerivedCategoryPlus G ⋙ DerivedCategory.Plus.homologyFunctor C₂ p ≅
      DerivedCategory.Plus.homologyFunctor C₁ p ⋙ G :=
  have _ : G.PreservesHomology :=
    ((Functor.exact_tfae G).out 4 3 rfl rfl).mp ⟨inferInstance, inferInstance⟩
  let _ : Localization.Lifting DerivedCategory.Q (HomologicalComplex.quasiIso C₁ (.up ℤ))
      (G.mapHomologicalComplex (.up ℤ) ⋙ HomologicalComplex.homologyFunctor C₂ (.up ℤ) p)
      (G.mapDerivedCategory ⋙ DerivedCategory.homologyFunctor C₂ p) :=
    ⟨(Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight G.mapDerivedCategoryFactors _ ≪≫ Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ (DerivedCategory.homologyFunctorFactors C₂ p)⟩
  let _ : Localization.Lifting DerivedCategory.Q (HomologicalComplex.quasiIso C₁ (.up ℤ))
      (HomologicalComplex.homologyFunctor C₁ (.up ℤ) p ⋙ G)
      (DerivedCategory.homologyFunctor C₁ p ⋙ G) :=
    ⟨(Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (DerivedCategory.homologyFunctorFactors C₁ p) G⟩
  let eD : G.mapDerivedCategory ⋙ DerivedCategory.homologyFunctor C₂ p ≅
      DerivedCategory.homologyFunctor C₁ p ⋙ G :=
    Localization.liftNatIso DerivedCategory.Q (HomologicalComplex.quasiIso C₁ (.up ℤ))
      (G.mapHomologicalComplex (.up ℤ) ⋙ HomologicalComplex.homologyFunctor C₂ (.up ℤ) p)
      (HomologicalComplex.homologyFunctor C₁ (.up ℤ) p ⋙ G)
      (G.mapDerivedCategory ⋙ DerivedCategory.homologyFunctor C₂ p)
      (DerivedCategory.homologyFunctor C₁ p ⋙ G)
      (G.mapHomologicalComplexCompHomologyFunctorIso (.up ℤ) p)
  (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (mapDerivedCategoryPlusCompιIso G) _ ≪≫ Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft DerivedCategory.Plus.ι eD ≪≫ (Functor.associator _ _ _).symm

/-- `mapDerivedCategoryPlus G` commutes with shifts. -/
instance instCommShiftMapDerivedCategoryPlus (G : C₁ ⥤ C₂) [G.Additive] [PreservesFiniteLimits G]
    [PreservesFiniteColimits G] : (mapDerivedCategoryPlus G).CommShift ℤ :=
  ObjectProperty.commShiftLift _ _ _

/-- Single-degree bounded-below cochain complex concentrated in degree `p`. -/
@[expose] def singlePlusObj (C : Type*) [Category* C] [Abelian C] (p : ℤ) (X : C) :
    CochainComplex.Plus C := ⟨(CochainComplex.singleFunctor C p).obj X, p, inferInstance⟩

/-- Canonical isomorphism `(singleFunctor C p).obj X ≅ Q.obj (singlePlusObj C p X)` in $D^+(C)$. -/
@[expose] def singlePlusToQ (C : Type*) [Category* C] [Abelian C] [HasDerivedCategory C]
    (p : ℤ) (X : C) :
    (DerivedCategory.Plus.singleFunctor C p).obj X ≅
      DerivedCategory.Plus.Q.obj (singlePlusObj C p X) :=
  DerivedCategory.TStructure.t.plus.fullyFaithfulι.preimageIso
    ((DerivedCategory.Plus.singleFunctorιIso C p).app X ≪≫
      (DerivedCategory.singleFunctorIsoCompQ C p).app X ≪≫
      (DerivedCategory.Plus.QCompιIso C).symm.app (singlePlusObj C p X))

/-- Naturality of `(singlePlusToQ C p).hom`. -/
theorem singlePlusToQ_hom_naturality {C : Type*} [Category* C] [Abelian C]
    [HasDerivedCategory C] (p : ℤ) {X Y : C} (φ : X ⟶ Y) :
    (DerivedCategory.Plus.singleFunctor C p).map φ ≫ (singlePlusToQ C p Y).hom =
      (singlePlusToQ C p X).hom ≫
        DerivedCategory.Plus.Q.map (ObjectProperty.homMk
          ((CochainComplex.singleFunctor C p).map φ) :
            singlePlusObj C p X ⟶ singlePlusObj C p Y) := by
  ext1
  let e1 := DerivedCategory.Plus.singleFunctorιIso C p
  let e2 := DerivedCategory.singleFunctorIsoCompQ C p; let e3 := DerivedCategory.Plus.QCompιIso C
  let φ' : singlePlusObj C p X ⟶ singlePlusObj C p Y :=
    ObjectProperty.homMk ((CochainComplex.singleFunctor C p).map φ)
  exact ((assoc _ _ _).symm.trans <|
    (congrArg (· ≫ e2.hom.app Y ≫ e3.inv.app (singlePlusObj C p Y)) (e1.hom.naturality φ)).trans <|
    (assoc _ _ _).trans <| (congrArg (e1.hom.app X ≫ ·) <|
      (assoc _ _ _).symm.trans <|
      (congrArg (· ≫ e3.inv.app (singlePlusObj C p Y)) (e2.hom.naturality φ)).trans <|
      (assoc _ _ _).trans <| (congrArg (e2.hom.app X ≫ ·) (e3.inv.naturality φ')).trans
        (assoc _ _ _).symm).trans (assoc _ _ _).symm)

/-- Naturality of `(singlePlusToQ C p).inv`. -/
theorem singlePlusToQ_inv_naturality {C : Type*} [Category* C] [Abelian C]
    [HasDerivedCategory C] (p : ℤ) {X Y : C} (φ : X ⟶ Y) :
    (singlePlusToQ C p X).inv ≫ (DerivedCategory.Plus.singleFunctor C p).map φ =
      DerivedCategory.Plus.Q.map (ObjectProperty.homMk
          ((CochainComplex.singleFunctor C p).map φ) :
            singlePlusObj C p X ⟶ singlePlusObj C p Y) ≫
        (singlePlusToQ C p Y).inv := by
  rw [← cancel_epi (singlePlusToQ C p X).hom, Iso.hom_inv_id_assoc,
    ← cancel_mono (singlePlusToQ C p Y).hom, assoc, assoc,
    Iso.inv_hom_id, comp_id, singlePlusToQ_hom_naturality]

private lemma mapDerivedCategoryPlusSingleIso_inv_app_hom (G : C₁ ⥤ C₂) [G.Additive]
    [PreservesFiniteLimits G] [PreservesFiniteColimits G] (p : ℤ) (X : C₁) :
    ((mapDerivedCategoryPlusSingleIso G p).inv.app X).hom =
      (G.mapDerivedCategorySingleFunctor p).inv.app X := by
  simp only [mapDerivedCategoryPlusSingleIso, mapDerivedCategoryPlusCompιIso,
    DerivedCategory.Plus.singleFunctorιIso, Functor.comp_obj, Functor.whiskeringRight_obj_obj,
    Functor.FullyFaithful.preimageIso_inv, Iso.trans_inv, Iso.symm_inv, Functor.isoWhiskerLeft_inv,
    assoc, Functor.FullyFaithful.whiskeringRight_preimage_app, NatTrans.comp_app,
    ObjectProperty.ι_obj, Functor.associator_hom_app, Functor.whiskerLeft_app,
    Functor.associator_inv_app, comp_id, id_comp, ObjectProperty.homMk_hom]
  change 𝟙 _ ≫ (G.mapDerivedCategorySingleFunctor p).inv.app X ≫
    G.mapDerivedCategory.map (𝟙 _) ≫ 𝟙 _ = _
  simp

/-- Compatibility between `singlePlusToQ`, `mapDerivedCategoryPlusFactors`, and
`mapDerivedCategoryPlusSingleIso`. -/
theorem singlePlus_Q_mapDerivedCategoryPlusFactors (G : C₁ ⥤ C₂) [G.Additive]
    [PreservesFiniteLimits G] [PreservesFiniteColimits G] (p : ℤ) (X : C₁) :
    let E_p := singlePlusObj C₁ p X
    let GE_p := singlePlusObj C₂ p (G.obj X)
    let φG : GE_p ⟶ G.mapCochainComplexPlus.obj E_p :=
      ObjectProperty.homMk
        ((HomologicalComplex.singleMapHomologicalComplex G (.up ℤ) p).inv.app X)
    DerivedCategory.Plus.Q.map φG ≫ (mapDerivedCategoryPlusFactors G).hom.app E_p ≫
        (mapDerivedCategoryPlus G).map (singlePlusToQ C₁ p X).inv =
      (singlePlusToQ C₂ p (G.obj X)).inv ≫ (mapDerivedCategoryPlusSingleIso G p).inv.app X := by
  intro E_p GE_p φG; ext1
  let Q2 := DerivedCategory.Plus.QCompιIso C₂; let Q1 := DerivedCategory.Plus.QCompιIso C₁
  have hF_hom : ((mapDerivedCategoryPlusFactors G).hom.app E_p).hom =
      Q2.hom.app (G.mapCochainComplexPlus.obj E_p) ≫
        DerivedCategory.Q.map (G.mapCochainComplexPlusCompι.hom.app E_p) ≫
        G.mapDerivedCategoryFactors.inv.app E_p.obj ≫
        G.mapDerivedCategory.map (Q1.inv.app E_p) := by
    dsimp [Q1, Q2, mapDerivedCategoryPlusFactors, mapDerivedCategoryPlusCompιIso]
    simp only [Functor.FullyFaithful.preimageIso_hom, Functor.whiskeringRight_obj_obj,
      Iso.trans_hom, Functor.isoWhiskerLeft_hom, Iso.symm_hom, Functor.isoWhiskerRight_hom,
      Functor.FullyFaithful.whiskeringRight_preimage_app, Functor.comp_obj, NatTrans.comp_app,
      ObjectProperty.ι_obj, Functor.associator_hom_app, Functor.mapCochainComplexPlus_obj_obj,
      Functor.whiskerLeft_app, DerivedCategory.Plus.QCompιIso_hom_app, Functor.associator_inv_app,
      Functor.whiskerRight_app, Functor.mapCochainComplexPlusCompι_hom_app,
      CategoryTheory.Functor.map_id, DerivedCategory.Plus.QCompιIso_inv_app, id_comp,
      ObjectProperty.homMk_hom, comp_id]
    exact congrArg (𝟙 _ ≫ ·) (comp_id _)
  have hQ1 : ((singlePlusToQ C₁ p X).inv).hom =
      Q1.hom.app E_p ≫ (DerivedCategory.singleFunctorIsoCompQ C₁ p).inv.app X := comp_id _
  have hQ2 : ((singlePlusToQ C₂ p (G.obj X)).inv).hom =
      Q2.hom.app GE_p ≫ (DerivedCategory.singleFunctorIsoCompQ C₂ p).inv.app (G.obj X) := comp_id _
  have hStep1 : DerivedCategory.Plus.ι.map (DerivedCategory.Plus.Q.map φG) ≫
      Q2.hom.app (G.mapCochainComplexPlus.obj E_p) ≫
        DerivedCategory.Q.map (G.mapCochainComplexPlusCompι.hom.app E_p) ≫
        G.mapDerivedCategoryFactors.inv.app E_p.obj ≫ G.mapDerivedCategory.map (Q1.inv.app E_p) =
      Q2.hom.app GE_p ≫ DerivedCategory.Q.map ((CochainComplex.Plus.ι C₂).map φG) ≫
        G.mapDerivedCategoryFactors.inv.app E_p.obj ≫ G.mapDerivedCategory.map (Q1.inv.app E_p) :=
    ((assoc _ _ _).symm.trans <| (congrArg (· ≫ _) (Q2.hom.naturality φG)).trans
      (assoc _ _ _)).trans <| congrArg (Q2.hom.app GE_p ≫ ·) <|
        congrArg (DerivedCategory.Q.map ((CochainComplex.Plus.ι C₂).map φG) ≫ ·) <|
          (congrArg (· ≫ _) ((congrArg DerivedCategory.Q.map
            (Functor.mapCochainComplexPlusCompι_hom_app G E_p)).trans
              (CategoryTheory.Functor.map_id DerivedCategory.Q _))).trans (id_comp _)
  have hL1 : G.mapDerivedCategory.map (Q1.inv.app E_p) ≫ G.mapDerivedCategory.map
      (Q1.hom.app E_p ≫ (DerivedCategory.singleFunctorIsoCompQ C₁ p).inv.app X) =
      G.mapDerivedCategory.map ((DerivedCategory.singleFunctorIsoCompQ C₁ p).inv.app X) :=
    (G.mapDerivedCategory.map_comp _ _).symm.trans <| congrArg G.mapDerivedCategory.map <|
      (assoc _ _ _).symm.trans <| (congrArg (· ≫ _) (Iso.inv_hom_id_app Q1 E_p)).trans (id_comp _)
  have hR1 : (DerivedCategory.singleFunctorIsoCompQ C₂ p).inv.app (G.obj X) ≫
      (G.mapDerivedCategorySingleFunctor p).inv.app X =
      DerivedCategory.Q.map ((CochainComplex.Plus.ι C₂).map φG) ≫
        G.mapDerivedCategoryFactors.inv.app E_p.obj ≫
        G.mapDerivedCategory.map ((DerivedCategory.singleFunctorIsoCompQ C₁ p).inv.app X) := by
    rw [Functor.mapDerivedCategorySingleFunctor_inv_app]; simp only [Iso.inv_hom_id_app_assoc]; rfl
  have hStep2 : (Q2.hom.app GE_p ≫ DerivedCategory.Q.map ((CochainComplex.Plus.ι C₂).map φG) ≫
        G.mapDerivedCategoryFactors.inv.app E_p.obj ≫ G.mapDerivedCategory.map (Q1.inv.app E_p)) ≫
      G.mapDerivedCategory.map (Q1.hom.app E_p ≫
        (DerivedCategory.singleFunctorIsoCompQ C₁ p).inv.app X) =
      (Q2.hom.app GE_p ≫ (DerivedCategory.singleFunctorIsoCompQ C₂ p).inv.app (G.obj X)) ≫
        (G.mapDerivedCategorySingleFunctor p).inv.app X :=
    ((assoc _ _ _).trans <| congrArg (Q2.hom.app GE_p ≫ ·) <|
      (assoc _ _ _).trans <| congrArg (_ ≫ ·) <|
        (assoc _ _ _).trans <| congrArg (_ ≫ ·) hL1).trans <|
      (congrArg (Q2.hom.app GE_p ≫ ·) hR1.symm).trans (assoc _ _ _).symm
  exact ((congrArg (DerivedCategory.Plus.ι.map (DerivedCategory.Plus.Q.map φG) ≫ ·)
      (congrArg₂ (· ≫ ·) hF_hom (congrArg G.mapDerivedCategory.map hQ1))).trans <|
    (assoc _ _ _).symm.trans <| (congrArg (· ≫ G.mapDerivedCategory.map _) hStep1).trans <|
    hStep2.trans (congrArg₂ (· ≫ ·) hQ2.symm
      (mapDerivedCategoryPlusSingleIso_inv_app_hom G p X).symm))

/-- Lift an adjunction `G ⊣ F` of additive functors to `CochainComplex.Plus`. -/
private def adjMapCochainComplexPlus {G : C₁ ⥤ C₂} {F : C₂ ⥤ C₁} (adj : G ⊣ F) [G.Additive]
    [F.Additive] : G.mapCochainComplexPlus ⊣ F.mapCochainComplexPlus where
  unit :=
    { app K := ObjectProperty.homMk { f i := adj.unit.app (K.obj.X i) }
      naturality _ _ φ := by ext i; exact adj.unit.naturality (φ.hom.f i) }
  counit :=
    { app L := ObjectProperty.homMk { f i := adj.counit.app (L.obj.X i) }
      naturality _ _ ψ := by ext i; exact adj.counit.naturality (ψ.hom.f i) }
  left_triangle_components K := by ext i; exact adj.left_triangle_components (K.obj.X i)
  right_triangle_components L := by ext i; exact adj.right_triangle_components (L.obj.X i)

/-- **Derived Adjunction on $D^+$**: if `G ⊣ F` with exact left adjoint `G : C₁ ⥤ C₂` and
`[EnoughInjectives C₂]`, then `mapDerivedCategoryPlus G ⊣ F.rightDerivedFunctorPlus`. -/
def derivedPlusAdjunction {G : C₁ ⥤ C₂} {F : C₂ ⥤ C₁} (adj : G ⊣ F) [G.Additive]
    [PreservesFiniteLimits G] [PreservesFiniteColimits G] [F.Additive] [EnoughInjectives C₂] :
    mapDerivedCategoryPlus G ⊣ F.rightDerivedFunctorPlus := by
  let G' := mapDerivedCategoryPlus G; let F' := F.rightDerivedFunctorPlus
  let α : DerivedCategory.Plus.Q ⋙ G' ⟶ G.mapCochainComplexPlus ⋙ DerivedCategory.Plus.Q :=
    (mapDerivedCategoryPlusFactors G).inv
  let β : F.mapCochainComplexPlus ⋙ DerivedCategory.Plus.Q ⟶ DerivedCategory.Plus.Q ⋙ F' :=
    F.rightDerivedFunctorPlusUnit
  have _ : G'.IsLeftDerivedFunctor α (CochainComplex.Plus.quasiIso C₁) :=
    Functor.isLeftDerivedFunctor_of_inverts (CochainComplex.Plus.quasiIso C₁) G'
      (mapDerivedCategoryPlusFactors G).symm
  have _ : (G' ⋙ F').IsLeftDerivedFunctor ((Functor.associator _ _ _).inv ≫ Functor.whiskerRight α
      F') (CochainComplex.Plus.quasiIso C₁) :=
    Functor.isLeftDerivedFunctor_of_inverts (CochainComplex.Plus.quasiIso C₁) (G' ⋙ F')
      ((Functor.associator _ _ _).symm ≪≫
        Functor.isoWhiskerRight (mapDerivedCategoryPlusFactors G).symm F')
  have hDer : (CochainComplex.Plus.localizerMorphism C₂).Derives
      ((F.mapCochainComplexPlus ⋙ DerivedCategory.Plus.Q) ⋙ G') := fun K L f hf ↦ by
    have : IsIso ((F.mapCochainComplexPlus ⋙ DerivedCategory.Plus.Q).map
        ((CochainComplex.Plus.localizerMorphism C₂).functor.map f)) :=
      CochainComplex.Plus.localizerMorphism_derives_mapCochainComplexPlus F f hf
    change IsIso (G'.map ((F.mapCochainComplexPlus ⋙ DerivedCategory.Plus.Q).map
      ((CochainComplex.Plus.localizerMorphism C₂).functor.map f)))
    infer_instance
  have _ : (F' ⋙ G').IsRightDerivedFunctor
      (Functor.whiskerRight β G' ≫ (Functor.associator _ _ _).hom)
      (CochainComplex.Plus.quasiIso C₂) :=
    hDer.isRightDerivedFunctor_of_isIso _ fun L ↦ by
      change IsIso (G'.map (F.rightDerivedFunctorPlusUnit.app
        ((InjectiveObject.ι C₂).mapCochainComplexPlus.obj L)) ≫ 𝟙 _)
      rw [comp_id]; infer_instance
  exact (adjMapCochainComplexPlus adj).derived (CochainComplex.Plus.quasiIso C₁)
    (CochainComplex.Plus.quasiIso C₂) α β

/-- Evaluating `derivedPlusAdjunction` on `singlePlusRightDerivedComparison` recovers the
underived adjunction on `singleFunctor`. -/
theorem derivedPlusAdjunction_homEquiv_symm_single {G : C₁ ⥤ C₂} {F : C₂ ⥤ C₁} (adj : G ⊣ F)
    [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G] [F.Additive]
    [EnoughInjectives C₂] (p : ℤ) (X : C₁) (Y : C₂) (φ : X ⟶ F.obj Y) :
    ((derivedPlusAdjunction adj).homEquiv ((DerivedCategory.Plus.singleFunctor C₁ p).obj X)
        ((DerivedCategory.Plus.singleFunctor C₂ p).obj Y)).symm
      ((DerivedCategory.Plus.singleFunctor C₁ p).map φ ≫ singlePlusRightDerivedComparison F p Y) =
      (mapDerivedCategoryPlusSingleIso G p).hom.app X ≫
        (DerivedCategory.Plus.singleFunctor C₂ p).map ((adj.homEquiv X Y).symm φ) := by
  let G' := mapDerivedCategoryPlus G; let F' := F.rightDerivedFunctorPlus
  let adjD := derivedPlusAdjunction adj; let adjP := adjMapCochainComplexPlus adj
  let α := (mapDerivedCategoryPlusFactors G).inv; let β := F.rightDerivedFunctorPlusUnit
  let objX := singlePlusObj C₁ p X; let objY := singlePlusObj C₂ p Y
  let objFY := singlePlusObj C₁ p (F.obj Y)
  let φF : objFY ⟶ F.mapCochainComplexPlus.obj objY :=
    ObjectProperty.homMk ((HomologicalComplex.singleMapHomologicalComplex F (.up ℤ) p).inv.app Y)
  let φG_FY : singlePlusObj C₂ p (G.obj (F.obj Y)) ⟶ G.mapCochainComplexPlus.obj objFY :=
    ObjectProperty.homMk
      ((HomologicalComplex.singleMapHomologicalComplex G (.up ℤ) p).inv.app (F.obj Y))
  have _ : G'.IsLeftDerivedFunctor α (CochainComplex.Plus.quasiIso C₁) :=
    Functor.isLeftDerivedFunctor_of_inverts (CochainComplex.Plus.quasiIso C₁) G'
      (mapDerivedCategoryPlusFactors G).symm
  have _ : (G' ⋙ F').IsLeftDerivedFunctor ((Functor.associator _ _ _).inv ≫ Functor.whiskerRight α
      F') (CochainComplex.Plus.quasiIso C₁) :=
    Functor.isLeftDerivedFunctor_of_inverts (CochainComplex.Plus.quasiIso C₁) (G' ⋙ F')
      ((Functor.associator _ _ _).symm ≪≫
        Functor.isoWhiskerRight (mapDerivedCategoryPlusFactors G).symm F')
  have hDer : (CochainComplex.Plus.localizerMorphism C₂).Derives
      ((F.mapCochainComplexPlus ⋙ DerivedCategory.Plus.Q) ⋙ G') := fun K L f hf ↦ by
    have : IsIso ((F.mapCochainComplexPlus ⋙ DerivedCategory.Plus.Q).map
        ((CochainComplex.Plus.localizerMorphism C₂).functor.map f)) :=
      CochainComplex.Plus.localizerMorphism_derives_mapCochainComplexPlus F f hf
    change IsIso (G'.map ((F.mapCochainComplexPlus ⋙ DerivedCategory.Plus.Q).map
      ((CochainComplex.Plus.localizerMorphism C₂).functor.map f)))
    infer_instance
  have _ : (F' ⋙ G').IsRightDerivedFunctor
      (Functor.whiskerRight β G' ≫ (Functor.associator _ _ _).hom)
      (CochainComplex.Plus.quasiIso C₂) :=
    hDer.isRightDerivedFunctor_of_isIso _ fun L ↦ by
      change IsIso (G'.map (F.rightDerivedFunctorPlusUnit.app
        ((InjectiveObject.ι C₂).mapCochainComplexPlus.obj L)) ≫ 𝟙 _)
      rw [comp_id]; infer_instance
  have hCounit : G'.map (β.app objY) ≫ adjD.counit.app (DerivedCategory.Plus.Q.obj objY) =
      α.app (F.mapCochainComplexPlus.obj objY) ≫
        DerivedCategory.Plus.Q.map (adjP.counit.app objY) :=
    adjP.derivedε_fac_app (CochainComplex.Plus.quasiIso C₂) α β objY
  have hMid : φG_FY ≫ G.mapCochainComplexPlus.map φF ≫ adjP.counit.app objY =
      (ObjectProperty.homMk ((CochainComplex.singleFunctor C₂ p).map (adj.counit.app Y)) :
        singlePlusObj C₂ p (G.obj (F.obj Y)) ⟶ objY) := by
    ext k : 2; by_cases hk : k = p
    · subst hk
      change ((HomologicalComplex.singleMapHomologicalComplex G (.up ℤ) k).inv.app (F.obj Y)).f k ≫
          G.map (((HomologicalComplex.singleMapHomologicalComplex F (.up ℤ) k).inv.app Y).f k) ≫
          adj.counit.app (((CochainComplex.singleFunctor C₂ k).obj Y).X k) =
        ((CochainComplex.singleFunctor C₂ k).map (adj.counit.app Y)).f k
      rw [HomologicalComplex.singleMapHomologicalComplex_inv_app_self,
        HomologicalComplex.singleMapHomologicalComplex_inv_app_self,
        HomologicalComplex.single_map_f_self, G.map_comp, assoc, assoc]
      have hnat := adj.counit.naturality (HomologicalComplex.singleObjXSelf (.up ℤ) k Y).inv
      dsimp only [Functor.comp_map, Functor.id_map] at hnat
      rw [← G.map_comp_assoc, Iso.inv_hom_id, G.map_id, id_comp, hnat]; rfl
    · exact (HomologicalComplex.isZero_single_obj_X (.up ℤ) p _ k hk).eq_of_src _ _
  have hQφG_FY : (singlePlusToQ C₂ p (G.obj (F.obj Y))).hom ≫ DerivedCategory.Plus.Q.map φG_FY =
      (mapDerivedCategoryPlusSingleIso G p).inv.app (F.obj Y) ≫
        G'.map (singlePlusToQ C₁ p (F.obj Y)).hom ≫ α.app objFY := by
    have h := singlePlus_Q_mapDerivedCategoryPlusFactors G p (F.obj Y)
    rw [← cancel_epi (singlePlusToQ C₂ p (G.obj (F.obj Y))).hom, Iso.hom_inv_id_assoc] at h
    rw [← cancel_mono ((mapDerivedCategoryPlusFactors G).hom.app objFY),
      ← cancel_mono (G'.map (singlePlusToQ C₁ p (F.obj Y)).inv)]
    simp only [assoc]
    rw [Iso.inv_hom_id_app_assoc, ← G'.map_comp, Iso.hom_inv_id, G'.map_id]
    change _ = (mapDerivedCategoryPlusSingleIso G p).inv.app (F.obj Y) ≫ 𝟙 _
    rw [comp_id]; exact h
  have hC1 : G'.map (singlePlusRightDerivedComparison F p Y) ≫
      adjD.counit.app ((DerivedCategory.Plus.singleFunctor C₂ p).obj Y) =
      (mapDerivedCategoryPlusSingleIso G p).hom.app (F.obj Y) ≫
        (DerivedCategory.Plus.singleFunctor C₂ p).map (adj.counit.app Y) := by
    rw [← cancel_epi ((mapDerivedCategoryPlusSingleIso G p).inv.app (F.obj Y)),
      Iso.inv_hom_id_app_assoc]
    change _ ≫ G'.map ((singlePlusToQ C₁ p (F.obj Y)).hom ≫ DerivedCategory.Plus.Q.map φF ≫
        β.app objY ≫ F'.map (singlePlusToQ C₂ p Y).inv) ≫ _ = _
    simp only [G'.map_comp, assoc]
    have hnatC := adjD.counit.naturality (singlePlusToQ C₂ p Y).inv
    dsimp only [Functor.comp_map, Functor.id_map] at hnatC
    have hnatα := α.naturality φF
    dsimp only [Functor.comp_map] at hnatα
    have hnatQ : DerivedCategory.Plus.Q.map (ObjectProperty.homMk
          ((CochainComplex.singleFunctor C₂ p).map (adj.counit.app Y)) :
          singlePlusObj C₂ p (G.obj (F.obj Y)) ⟶ objY) ≫ (singlePlusToQ C₂ p Y).inv =
        (singlePlusToQ C₂ p (G.obj (F.obj Y))).inv ≫
          (DerivedCategory.Plus.singleFunctor C₂ p).map (adj.counit.app Y) :=
      (singlePlusToQ_inv_naturality p (adj.counit.app Y)).symm
    rw [hnatC, reassoc_of% hCounit, reassoc_of% hnatα, ← reassoc_of% hQφG_FY,
      ← DerivedCategory.Plus.Q.map_comp_assoc, ← DerivedCategory.Plus.Q.map_comp_assoc, assoc,
      hMid, hnatQ, Iso.hom_inv_id_assoc]
  have hnatS := (mapDerivedCategoryPlusSingleIso G p).hom.naturality φ
  dsimp only [Functor.comp_map] at hnatS
  rw [adjD.homEquiv_counit, G'.map_comp, assoc, hC1, reassoc_of% hnatS,
    ← (DerivedCategory.Plus.singleFunctor C₂ p).map_comp, adj.homEquiv_counit]

end DerivedPlusAdjunction

/-! ### 2. `Ext` Composition on `DerivedCategory.Plus` and Truncation Bijectivity -/

section ExtShiftAndTruncation

variable {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory C]

/-- Shifted version of `extToSinglePlusHom`: sends `α : Ext X Y p` to a morphism
`X[-t] ⟶ Y[-s]` in `DerivedCategory.Plus C` whenever `p + s = t`. -/
@[expose] def extToSinglePlusShiftHom [HasExt.{u} C] {X Y : C} {p : ℕ} (α : Ext.{u} X Y p)
    (s t : ℤ) (h : (p : ℤ) + s = t) :
    (DerivedCategory.Plus.singleFunctor C t).obj X ⟶
      (DerivedCategory.Plus.singleFunctor C s).obj Y :=
  (DerivedCategory.TStructure.t (C := C)).plus.fullyFaithfulι.preimage <|
    ((DerivedCategory.singleFunctors C).shiftIso (-s) t (p : ℤ) (by omega)).inv.app X ≫
      (shiftFunctor (DerivedCategory C) (-s)).map (DerivedCategory.Plus.ι.map
        (extToSinglePlusHom α)) ≫
      ((DerivedCategory.singleFunctors C).shiftIso (-s) s 0 (by omega)).hom.app Y

/-- At `s = 0`, `extToSinglePlusShiftHom` agrees with `extToSinglePlusHom`. -/
theorem extToSinglePlusHom_eq_shift_zero [HasExt.{u} C] {X Y : C} {p : ℕ}
    (α : Ext.{u} X Y p) :
    extToSinglePlusShiftHom α 0 (p : ℤ) (add_zero _) = extToSinglePlusHom α := by
  ext1
  let SF := DerivedCategory.singleFunctors C
  have h1 := SF.shiftIso_zero (p : ℤ)
  have h2 := SF.shiftIso_zero (0 : ℤ)
  let f : (SF.functor (p : ℤ)).obj X ⟶ (SF.functor 0).obj Y :=
    DerivedCategory.Plus.ι.map (extToSinglePlusHom α)
  change (SF.shiftIso 0 (p : ℤ) (p : ℤ) (zero_add _)).inv.app X ≫
      (shiftFunctor (DerivedCategory C) 0).map f ≫
      (SF.shiftIso 0 0 0 (zero_add _)).hom.app Y = f
  rw [h1, h2]
  simp only [Functor.isoWhiskerLeft_inv, Functor.isoWhiskerLeft_hom, Functor.whiskerLeft_app]
  have hnat := (shiftFunctorZero (DerivedCategory C) ℤ).hom.naturality f
  dsimp only [Functor.comp_map, Functor.id_map] at hnat
  rw [hnat, Iso.inv_hom_id_app_assoc]

/-- Composition of `extToSinglePlusShiftHom` and `extToSinglePlusHom` matches `Ext.comp`. -/
theorem extToSinglePlusShiftHom_comp_extToSinglePlusHom [HasExt.{u} C] {X Y Z : C}
    {p q r : ℕ} (α : Ext.{u} X Y p) (β : Ext.{u} Y Z q) (h : p + q = r) :
    extToSinglePlusShiftHom α (q : ℤ) (r : ℤ) (by omega) ≫ extToSinglePlusHom β =
      extToSinglePlusHom (α.comp β h) := by
  ext1
  let D := DerivedCategory C; let SF := DerivedCategory.singleFunctors C
  let S0 := DerivedCategory.singleFunctor C 0
  let pZ : ℤ := p; let qZ : ℤ := q; let rZ : ℤ := r
  let e1 := SF.shiftIso (-qZ) rZ pZ (by omega)
  let e2 := SF.shiftIso (-pZ) pZ 0 (neg_add_cancel pZ)
  let e3 := SF.shiftIso (-qZ) qZ 0 (neg_add_cancel qZ)
  let e4 := SF.shiftIso (-rZ) rZ 0 (neg_add_cancel rZ)
  let cP := shiftFunctorCompIsoId D pZ (-pZ) (add_neg_cancel pZ)
  let cQ := shiftFunctorCompIsoId D qZ (-qZ) (add_neg_cancel qZ)
  let cR := shiftFunctorCompIsoId D rZ (-rZ) (add_neg_cancel rZ)
  have hSF : e1.inv.app X ≫ (shiftFunctor D (-qZ)).map (e2.inv.app X) =
      e4.inv.app X ≫ (shiftFunctorAdd' D (-pZ) (-qZ) (-rZ) (by omega)).hom.app (S0.obj X) := by
    have hadd := SF.shiftIso_add'_inv_app (-qZ) (-pZ) (-rZ) (by omega) rZ pZ 0 (by omega)
      (neg_add_cancel pZ) X
    rw [← cancel_mono ((shiftFunctorAdd' D (-pZ) (-qZ) (-rZ) (by omega)).inv.app (S0.obj X)),
      assoc, assoc, Iso.hom_inv_id_app]
    change _ = e4.inv.app X ≫ 𝟙 _
    rw [comp_id]
    exact hadd.symm
  change (e1.inv.app X ≫ (shiftFunctor D (-qZ)).map (e2.inv.app X ≫ (shiftFunctor D (-pZ)).map α.hom
      ≫ cP.hom.app (S0.obj Y)) ≫ e3.hom.app Y) ≫ (e3.inv.app Y ≫
      (shiftFunctor D (-qZ)).map β.hom ≫ cQ.hom.app (S0.obj Z)) =
    e4.inv.app X ≫ (shiftFunctor D (-rZ)).map (α.comp β h).hom ≫ cR.hom.app (S0.obj Z)
  rw [Functor.map_comp, Functor.map_comp, assoc, assoc, assoc, assoc,
    Iso.hom_inv_id_app_assoc, ← assoc (e1.inv.app X), hSF, assoc, Ext.comp_hom]
  congr 1
  change (shiftFunctorAdd' D (-pZ) (-qZ) (-rZ) (by omega)).hom.app (S0.obj X) ≫
      (shiftFunctor D (-qZ)).map ((shiftFunctor D (-pZ)).map α.hom) ≫
      (shiftFunctor D (-qZ)).map (cP.hom.app (S0.obj Y)) ≫
      (shiftFunctor D (-qZ)).map β.hom ≫ cQ.hom.app (S0.obj Z) =
    (shiftFunctor D (-rZ)).map (α.hom ≫ (shiftFunctor D pZ).map β.hom ≫
        (shiftFunctorAdd' D qZ pZ rZ (by omega)).inv.app (S0.obj Z)) ≫ cR.hom.app (S0.obj Z)
  have hnatAdd := (shiftFunctorAdd' D (-pZ) (-qZ) (-rZ) (by omega)).hom.naturality α.hom
  dsimp only [Functor.comp_map] at hnatAdd
  rw [← reassoc_of% hnatAdd, Functor.map_comp, Functor.map_comp, assoc, assoc]
  congr 1
  have hnatCP : (shiftFunctorAdd' D (-pZ) (-qZ) (-rZ) (by omega)).hom.app ((S0.obj Y)⟦pZ⟧) ≫
      (shiftFunctor D (-qZ)).map (cP.hom.app (S0.obj Y)) =
      (shiftFunctor D (-rZ)).map ((shiftFunctor D pZ).map (𝟙 (S0.obj Y))) ≫
        (shiftFunctorAdd' D pZ (-rZ) (-qZ) (by omega)).inv.app (S0.obj Y) := by
    rw [(shiftFunctor D pZ).map_id, (shiftFunctor D (-rZ)).map_id, id_comp]
    have h1 := shiftFunctorAdd'_assoc_inv_app (C := D) pZ (-pZ) (-qZ) (0 : ℤ) (-rZ) (-qZ)
      (add_neg_cancel pZ) (by omega) (by omega) (S0.obj Y)
    rw [← cancel_epi ((shiftFunctorAdd' D (-pZ) (-qZ) (-rZ) (by omega)).inv.app ((S0.obj Y)⟦pZ⟧)),
      Iso.inv_hom_id_app_assoc, ← h1]
    simp [cP, shiftFunctorCompIsoId, shiftFunctorAdd', shiftFunctorAdd_zero_add_inv_app]
  rw [← assoc ((shiftFunctorAdd' D (-pZ) (-qZ) (-rZ) (by omega)).hom.app _), hnatCP,
    (shiftFunctor D pZ).map_id, (shiftFunctor D (-rZ)).map_id, id_comp]
  have hnatB := (shiftFunctorAdd' D pZ (-rZ) (-qZ) (by omega)).inv.naturality β.hom
  dsimp only [Functor.comp_map] at hnatB
  rw [← reassoc_of% hnatB]
  congr 1
  have hA1 := shiftFunctorAdd'_assoc_inv_app (C := D) qZ pZ (-rZ) rZ (-qZ) (0 : ℤ)
    (by omega) (by omega) (by omega) (S0.obj Z)
  rw [← cancel_mono ((shiftFunctorZero D ℤ).inv.app (S0.obj Z)), assoc, assoc]
  have hcQ : cQ.hom.app (S0.obj Z) ≫ (shiftFunctorZero D ℤ).inv.app (S0.obj Z) =
      (shiftFunctorAdd' D qZ (-qZ) 0 (add_neg_cancel qZ)).inv.app (S0.obj Z) := by
    simp [cQ, shiftFunctorCompIsoId, shiftFunctorAdd']
  have hcR : cR.hom.app (S0.obj Z) ≫ (shiftFunctorZero D ℤ).inv.app (S0.obj Z) =
      (shiftFunctorAdd' D rZ (-rZ) 0 (add_neg_cancel rZ)).inv.app (S0.obj Z) := by
    simp [cR, shiftFunctorCompIsoId, shiftFunctorAdd']
  rw [hcQ, hcR]
  exact hA1.symm

/-- `extToSinglePlusHom` is an additive equivalence `Ext X Y m ≃+ (X[-m] ⟶ Y[0])`. -/
@[expose] def extToSinglePlusAddEquiv [HasExt.{u} C] (X Y : C) (m : ℕ) :
    Ext.{u} X Y m ≃+
      ((DerivedCategory.Plus.singleFunctor C (m : ℤ)).obj X ⟶
        (DerivedCategory.Plus.singleFunctor C 0).obj Y) :=
  let sIso := (DerivedCategory.singleFunctors C).shiftIso (-(m : ℤ)) (m : ℤ) 0
    (neg_add_cancel (m : ℤ))
  let cIso := shiftFunctorCompIsoId (DerivedCategory C) (m : ℤ) (-(m : ℤ))
    (add_neg_cancel (m : ℤ))
  let e1 : Ext.{u} X Y m ≃+
      ((DerivedCategory.singleFunctor C 0).obj X ⟶
        ((DerivedCategory.singleFunctor C 0).obj Y)⟦(m : ℤ)⟧) :=
    AddEquiv.mk' Ext.homEquiv (fun _ _ ↦ Ext.add_hom _ _)
  let e2 : ((DerivedCategory.singleFunctor C 0).obj X ⟶
        ((DerivedCategory.singleFunctor C 0).obj Y)⟦(m : ℤ)⟧) ≃+
      (((DerivedCategory.singleFunctor C 0).obj X)⟦-(m : ℤ)⟧ ⟶
        (((DerivedCategory.singleFunctor C 0).obj Y)⟦(m : ℤ)⟧)⟦-(m : ℤ)⟧) :=
    AddEquiv.mk'
      ((shiftFunctor (DerivedCategory C) (-(m : ℤ))).asEquivalence.fullyFaithfulFunctor.homEquiv)
      (fun _ _ ↦ (shiftFunctor (DerivedCategory C) (-(m : ℤ))).map_add)
  let e3 : (((DerivedCategory.singleFunctor C 0).obj X)⟦-(m : ℤ)⟧ ⟶
        (((DerivedCategory.singleFunctor C 0).obj Y)⟦(m : ℤ)⟧)⟦-(m : ℤ)⟧) ≃+
      ((DerivedCategory.singleFunctor C (m : ℤ)).obj X ⟶
        (DerivedCategory.singleFunctor C 0).obj Y) :=
    { toFun := fun f ↦
        sIso.inv.app X ≫ f ≫ cIso.hom.app ((DerivedCategory.singleFunctor C 0).obj Y)
      invFun := fun g ↦
        sIso.hom.app X ≫ g ≫ cIso.inv.app ((DerivedCategory.singleFunctor C 0).obj Y)
      left_inv := fun f ↦ by simp [assoc]
      right_inv := fun g ↦ by simp [assoc]
      map_add' := fun f g ↦ by simp [Preadditive.add_comp, Preadditive.comp_add] }
  let e4 : ((DerivedCategory.singleFunctor C (m : ℤ)).obj X ⟶
        (DerivedCategory.singleFunctor C 0).obj Y) ≃+
      ((DerivedCategory.Plus.singleFunctor C (m : ℤ)).obj X ⟶
        (DerivedCategory.Plus.singleFunctor C 0).obj Y) :=
    (AddEquiv.mk'
      ((DerivedCategory.TStructure.t (C := C)).plus.fullyFaithfulι.homEquiv
        (X := (DerivedCategory.Plus.singleFunctor C (m : ℤ)).obj X)
        (Y := (DerivedCategory.Plus.singleFunctor C 0).obj Y))
      (fun _ _ ↦ rfl)).symm
  (e1.trans (e2.trans (e3.trans e4)))

@[simp] theorem extToSinglePlusAddEquiv_apply [HasExt.{u} C] {X Y : C} {m : ℕ}
    (α : Ext.{u} X Y m) : extToSinglePlusAddEquiv X Y m α = extToSinglePlusHom α := by
  ext1; rfl

/-- `extToSinglePlusShiftHom` is an additive equivalence `Ext X Y p ≃+ (X[-t] ⟶ Y[-s])`. -/
@[expose] def extToSinglePlusShiftAddEquiv [HasExt.{u} C] (X Y : C) (p : ℕ) (s t : ℤ)
    (h : (p : ℤ) + s = t) :
    Ext.{u} X Y p ≃+
      ((DerivedCategory.Plus.singleFunctor C t).obj X ⟶
        (DerivedCategory.Plus.singleFunctor C s).obj Y) :=
  let s1 := (DerivedCategory.singleFunctors C).shiftIso (-s) t (p : ℤ) (by omega)
  let s2 := (DerivedCategory.singleFunctors C).shiftIso (-s) s 0 (by omega)
  let eι1 : ((DerivedCategory.Plus.singleFunctor C (p : ℤ)).obj X ⟶
        (DerivedCategory.Plus.singleFunctor C 0).obj Y) ≃+
      ((DerivedCategory.singleFunctor C (p : ℤ)).obj X ⟶
        (DerivedCategory.singleFunctor C 0).obj Y) :=
    AddEquiv.mk'
      ((DerivedCategory.TStructure.t (C := C)).plus.fullyFaithfulι.homEquiv
        (X := (DerivedCategory.Plus.singleFunctor C (p : ℤ)).obj X)
        (Y := (DerivedCategory.Plus.singleFunctor C 0).obj Y))
      (fun _ _ ↦ rfl)
  let eShift : ((DerivedCategory.singleFunctor C (p : ℤ)).obj X ⟶
        (DerivedCategory.singleFunctor C 0).obj Y) ≃+
      (((DerivedCategory.singleFunctor C (p : ℤ)).obj X)⟦-s⟧ ⟶
        ((DerivedCategory.singleFunctor C 0).obj Y)⟦-s⟧) :=
    AddEquiv.mk'
      ((shiftFunctor (DerivedCategory C) (-s)).asEquivalence.fullyFaithfulFunctor.homEquiv)
      (fun _ _ ↦ (shiftFunctor (DerivedCategory C) (-s)).map_add)
  let eConj : (((DerivedCategory.singleFunctor C (p : ℤ)).obj X)⟦-s⟧ ⟶
        ((DerivedCategory.singleFunctor C 0).obj Y)⟦-s⟧) ≃+
      ((DerivedCategory.singleFunctor C t).obj X ⟶
        (DerivedCategory.singleFunctor C s).obj Y) :=
    { toFun := fun f ↦ s1.inv.app X ≫ f ≫ s2.hom.app Y
      invFun := fun g ↦ s1.hom.app X ≫ g ≫ s2.inv.app Y
      left_inv := fun f ↦ by simp [assoc]
      right_inv := fun g ↦ by simp [assoc]
      map_add' := fun f g ↦ by simp [Preadditive.add_comp, Preadditive.comp_add] }
  let eι2 : ((DerivedCategory.singleFunctor C t).obj X ⟶
        (DerivedCategory.singleFunctor C s).obj Y) ≃+
      ((DerivedCategory.Plus.singleFunctor C t).obj X ⟶
        (DerivedCategory.Plus.singleFunctor C s).obj Y) :=
    (AddEquiv.mk'
      ((DerivedCategory.TStructure.t (C := C)).plus.fullyFaithfulι.homEquiv
        (X := (DerivedCategory.Plus.singleFunctor C t).obj X)
        (Y := (DerivedCategory.Plus.singleFunctor C s).obj Y))
      (fun _ _ ↦ rfl)).symm
  (extToSinglePlusAddEquiv X Y p).trans (eι1.trans (eShift.trans (eConj.trans eι2)))

@[simp] theorem extToSinglePlusShiftAddEquiv_apply [HasExt.{u} C] {X Y : C} {p : ℕ}
    (α : Ext.{u} X Y p) (s t : ℤ) (h : (p : ℤ) + s = t) :
    extToSinglePlusShiftAddEquiv X Y p s t h α = extToSinglePlusShiftHom α s t h := by
  ext1; rfl

/-- Exact functor compatibility for `extToSinglePlusShiftHom`. -/
theorem mapDerivedCategoryPlus_extToSinglePlusShiftHom {C₁ C₂ : Type*} [Category* C₁]
    [Category* C₂] [Abelian C₁] [Abelian C₂] [HasDerivedCategory C₁] [HasDerivedCategory C₂]
    [HasExt.{u} C₁] [HasExt.{u} C₂] (G : C₁ ⥤ C₂) [G.Additive] [PreservesFiniteLimits G]
    [PreservesFiniteColimits G] {X Y : C₁} {p : ℕ} (α : Ext.{u} X Y p) (s t : ℤ)
    (h : (p : ℤ) + s = t) :
    (mapDerivedCategoryPlusSingleIso G t).inv.app X ≫
        (mapDerivedCategoryPlus G).map (extToSinglePlusShiftHom α s t h) =
      extToSinglePlusShiftHom (α.mapExactFunctor G) s t h ≫
        (mapDerivedCategoryPlusSingleIso G s).inv.app Y := by
  have hShift0 : ∀ (a b c : ℤ) (hab : a + b = c) (Z : C₁),
      (G.mapDerivedCategorySingleFunctor b).inv.app Z ≫
        G.mapDerivedCategory.map
          (((DerivedCategory.singleFunctors C₁).shiftIso a b c hab).inv.app Z) =
        ((DerivedCategory.singleFunctors C₂).shiftIso a b c hab).inv.app (G.obj Z) ≫
          (shiftFunctor (DerivedCategory C₂) a).map
            ((G.mapDerivedCategorySingleFunctor c).inv.app Z) ≫
          (G.mapDerivedCategory.commShiftIso a).inv.app
            ((DerivedCategory.singleFunctor C₁ c).obj Z) := by
    intro a b c hab Z
    let K := (CochainComplex.singleFunctor C₁ c).obj Z
    have hCochain : (HomologicalComplex.singleMapHomologicalComplex G (.up ℤ) b).inv.app Z ≫
        (G.mapHomologicalComplex (.up ℤ)).map
          (((CochainComplex.singleFunctors C₁).shiftIso a b c hab).inv.app Z) =
        ((CochainComplex.singleFunctors C₂).shiftIso a b c hab).inv.app (G.obj Z) ≫
          (shiftFunctor (CochainComplex C₂ ℤ) a).map
            ((HomologicalComplex.singleMapHomologicalComplex G (.up ℤ) c).inv.app Z) ≫
          ((G.mapHomologicalComplex (.up ℤ)).commShiftIso a).inv.app K := by
      ext k; by_cases hk : k = b
      · subst hk
        have hAt (z : ℤ) (hz : z = c) :
            ((HomologicalComplex.singleMapHomologicalComplex G (.up ℤ) c).inv.app Z).f z =
              eqToHom (by subst hz; simp) := by
          subst hz
          simp [HomologicalComplex.singleMapHomologicalComplex_inv_app_self,
            HomologicalComplex.singleObjXSelf, HomologicalComplex.singleObjXIsoOfEq,
            eqToHom_map, eqToHom_trans]
        have hAt' : ((HomologicalComplex.singleMapHomologicalComplex G (.up ℤ) c).inv.app
              Z⟦a⟧').f k ≫ 𝟙 (((G.mapHomologicalComplex (.up ℤ) ⋙
              shiftFunctor (HomologicalComplex C₂ (.up ℤ)) a).obj K).X k) =
            eqToHom (by simp [K, CochainComplex.singleFunctor, show k + a = c by omega]) :=
          (comp_id _).trans (hAt (k + a) (by omega))
        simp only [HomologicalComplex.comp_f, Functor.mapHomologicalComplex_map_f,
          CochainComplex.singleFunctors, HomologicalComplex.singleObjXSelf,
          HomologicalComplex.singleMapHomologicalComplex_inv_app_self,
          HomologicalComplex.singleObjXIsoOfEq, eqToIso.hom, eqToIso.inv, eqToHom_map,
          eqToHom_trans, NatIso.ofComponents_inv_app, HomologicalComplex.Hom.isoOfComponents_inv_f,
          Functor.mapHomologicalComplex_commShiftIso_inv_app_f]
        exact ((congrArg (_ ≫ ·) hAt').trans (eqToHom_trans _ _)).symm
      · have hk' : k + a ≠ c := by omega
        simp [CochainComplex.singleFunctors,
          HomologicalComplex.singleMapHomologicalComplex_inv_app_ne G (.up ℤ) hk,
          HomologicalComplex.singleMapHomologicalComplex_inv_app_ne G (.up ℤ) hk']
    have hQ := congrArg DerivedCategory.Q.map hCochain; simp only [Functor.map_comp] at hQ
    have hCS : (G.mapDerivedCategory.commShiftIso a).inv.app
          ((DerivedCategory.singleFunctor C₁ c).obj Z) ≫
        G.mapDerivedCategory.map ((DerivedCategory.Q.commShiftIso a).inv.app K) ≫
        G.mapDerivedCategoryFactors.hom.app (K⟦a⟧) =
        (G.mapDerivedCategoryFactors.hom.app K)⟦a⟧' ≫
          (DerivedCategory.Q.commShiftIso a).inv.app
            ((G.mapHomologicalComplex (.up ℤ)).obj K) ≫
          DerivedCategory.Q.map
            (((G.mapHomologicalComplex (.up ℤ)).commShiftIso a).inv.app K) := by
      have h1 := NatTrans.shift_app G.mapDerivedCategoryFactors.hom a K
      simp only [Functor.commShiftIso_comp_inv_app, Functor.commShiftIso_comp_hom_app, assoc] at h1
      rw [h1, assoc, assoc, assoc, assoc, Iso.hom_inv_id_app_assoc, ← DerivedCategory.Q.map_comp,
        Iso.hom_inv_id_app]
      exact congrArg (_ ≫ ·) (congrArg (_ ≫ ·) ((comp_id _).symm.trans
        (congrArg (_ ≫ ·) (CategoryTheory.Functor.map_id DerivedCategory.Q _).symm)))
    rw [← cancel_mono (G.mapDerivedCategory.map ((DerivedCategory.Q.commShiftIso a).inv.app K) ≫
        G.mapDerivedCategoryFactors.hom.app (K⟦a⟧))]
    simp only [DerivedCategory.singleFunctors, SingleFunctors.postcomp_shiftIso_inv_app, assoc]
    have hMid {A : DerivedCategory C₁} (f : A ⟶ DerivedCategory.Q.obj (K⟦a⟧)) :
        G.mapDerivedCategory.map (f ≫ (DerivedCategory.Q.commShiftIso a).hom.app K) ≫
          G.mapDerivedCategory.map ((DerivedCategory.Q.commShiftIso a).inv.app K) =
        G.mapDerivedCategory.map f := by
      rw [← G.mapDerivedCategory.map_comp]
      exact congrArg G.mapDerivedCategory.map ((assoc _ _ _).trans <|
        (congrArg (f ≫ ·) (Iso.hom_inv_id_app (DerivedCategory.Q.commShiftIso a) K)).trans
          (comp_id _))
    rw [← assoc (G.mapDerivedCategory.map _), hMid,
      G.mapDerivedCategoryFactors_hom_naturality, hCS]
    have hSin (d : ℤ) : (G.mapDerivedCategorySingleFunctor d).inv.app Z ≫
        G.mapDerivedCategoryFactors.hom.app ((CochainComplex.singleFunctor C₁ d).obj Z) =
        DerivedCategory.Q.map
          ((HomologicalComplex.singleMapHomologicalComplex G (.up ℤ) d).inv.app Z) := by
      simp [Functor.mapDerivedCategorySingleFunctor, DerivedCategory.singleFunctorIsoCompQ]
    have hNatQ := (DerivedCategory.Q.commShiftIso a).hom.naturality
      ((HomologicalComplex.singleMapHomologicalComplex G (.up ℤ) c).inv.app Z)
    dsimp only [Functor.comp_map] at hNatQ
    rw [reassoc_of% (hSin b), ← Functor.map_comp_assoc, hSin c,
      ← reassoc_of% hNatQ, Iso.hom_inv_id_app_assoc]; exact hQ
  have hBase : (G.mapDerivedCategorySingleFunctor (p : ℤ)).inv.app X ≫
      G.mapDerivedCategory.map (DerivedCategory.Plus.ι.map (extToSinglePlusHom α)) =
      DerivedCategory.Plus.ι.map (extToSinglePlusHom (α.mapExactFunctor G)) ≫
        (G.mapDerivedCategorySingleFunctor 0).inv.app Y := by
    let s1 := (DerivedCategory.singleFunctors C₁).shiftIso (-(p : ℤ)) (p : ℤ) 0 (neg_add_cancel _)
    let c1 := shiftFunctorCompIsoId (DerivedCategory C₁) (p : ℤ) (-(p : ℤ)) (add_neg_cancel _)
    let s2 := (DerivedCategory.singleFunctors C₂).shiftIso (-(p : ℤ)) (p : ℤ) 0 (neg_add_cancel _)
    let c2 := shiftFunctorCompIsoId (DerivedCategory C₂) (p : ℤ) (-(p : ℤ)) (add_neg_cancel _)
    have hNatCS := (G.mapDerivedCategory.commShiftIso (-(p : ℤ))).inv.naturality α.hom
    have hNatC2 := c2.hom.naturality ((G.mapDerivedCategorySingleFunctor 0).hom.app Y)
    dsimp only [Functor.comp_map, Functor.id_map] at hNatCS hNatC2
    change (G.mapDerivedCategorySingleFunctor (p : ℤ)).inv.app X ≫
        G.mapDerivedCategory.map (s1.inv.app X ≫ (shiftFunctor _ (-(p : ℤ))).map α.hom ≫
          c1.hom.app ((DerivedCategory.singleFunctor C₁ 0).obj Y)) =
      (s2.inv.app (G.obj X) ≫ (shiftFunctor _ (-(p : ℤ))).map (α.mapExactFunctor G).hom ≫
          c2.hom.app ((DerivedCategory.singleFunctor C₂ 0).obj (G.obj Y))) ≫
        (G.mapDerivedCategorySingleFunctor 0).inv.app Y
    simp only [Functor.map_comp, assoc, Ext.mapExactFunctor_hom, ShiftedHom.map]
    rw [reassoc_of% (hShift0 (-(p : ℤ)) (p : ℤ) 0 (neg_add_cancel _) X), ← reassoc_of% hNatCS,
      Functor.map_shiftFunctorCompIsoId_hom_app, Iso.inv_hom_id_app_assoc, reassoc_of% hNatC2,
      Iso.hom_inv_id_app]
    dsimp only [Functor.comp_obj]; rw [comp_id]
  ext1
  let f1 : (DerivedCategory.singleFunctor C₁ (p : ℤ)).obj X ⟶
      (DerivedCategory.singleFunctor C₁ 0).obj Y :=
    DerivedCategory.Plus.ι.map (extToSinglePlusHom α)
  let f2 : (DerivedCategory.singleFunctor C₂ (p : ℤ)).obj (G.obj X) ⟶
      (DerivedCategory.singleFunctor C₂ 0).obj (G.obj Y) :=
    DerivedCategory.Plus.ι.map (extToSinglePlusHom (α.mapExactFunctor G))
  have hBase' : (G.mapDerivedCategorySingleFunctor (p : ℤ)).inv.app X ≫
      G.mapDerivedCategory.map f1 =
      f2 ≫ (G.mapDerivedCategorySingleFunctor 0).inv.app Y := hBase
  have hGoal : (G.mapDerivedCategorySingleFunctor t).inv.app X ≫
      G.mapDerivedCategory.map (((DerivedCategory.singleFunctors C₁).shiftIso (-s) t (p : ℤ)
        (by omega)).inv.app X ≫ (shiftFunctor _ (-s)).map f1 ≫
        ((DerivedCategory.singleFunctors C₁).shiftIso (-s) s 0 (by omega)).hom.app Y) =
      (((DerivedCategory.singleFunctors C₂).shiftIso (-s) t (p : ℤ) (by omega)).inv.app (G.obj X) ≫
        (shiftFunctor _ (-s)).map f2 ≫
        ((DerivedCategory.singleFunctors C₂).shiftIso (-s) s 0 (by omega)).hom.app (G.obj Y)) ≫
        (G.mapDerivedCategorySingleFunctor s).inv.app Y := by
    rw [G.mapDerivedCategory.map_comp, G.mapDerivedCategory.map_comp,
      reassoc_of% (hShift0 (-s) t (p : ℤ) (by omega) X)]
    have hNatCS := (G.mapDerivedCategory.commShiftIso (-s)).inv.naturality f1
    dsimp only [Functor.comp_map] at hNatCS
    rw [← reassoc_of% hNatCS, ← Functor.map_comp_assoc, hBase', Functor.map_comp_assoc]
    have hS := hShift0 (-s) s 0 (by omega) Y
    have hS' : (shiftFunctor (DerivedCategory C₂) (-s)).map
          ((G.mapDerivedCategorySingleFunctor 0).inv.app Y) ≫
        (G.mapDerivedCategory.commShiftIso (-s)).inv.app
          ((DerivedCategory.singleFunctor C₁ 0).obj Y) ≫ G.mapDerivedCategory.map
            (((DerivedCategory.singleFunctors C₁).shiftIso (-s) s 0 (by omega)).hom.app Y) =
        ((DerivedCategory.singleFunctors C₂).shiftIso (-s) s 0 (by omega)).hom.app (G.obj Y) ≫
          (G.mapDerivedCategorySingleFunctor s).inv.app Y := by
      rw [← cancel_epi (((DerivedCategory.singleFunctors C₂).shiftIso (-s) s 0
        (by omega)).inv.app (G.obj Y)), Iso.inv_hom_id_app_assoc, reassoc_of% hS.symm,
        ← G.mapDerivedCategory.map_comp, Iso.inv_hom_id_app, G.mapDerivedCategory.map_id, comp_id]
    simp only [assoc, hS']
  change ((mapDerivedCategoryPlusSingleIso G t).inv.app X).hom ≫
      G.mapDerivedCategory.map _ = _ ≫ ((mapDerivedCategoryPlusSingleIso G s).inv.app Y).hom
  rw [mapDerivedCategoryPlusSingleIso_inv_app_hom, mapDerivedCategoryPlusSingleIso_inv_app_hom]
  exact hGoal

/-- **Truncation Bijectivity Criterion**: if `Ψ : L ⟶ K` in `DerivedCategory.Plus C` has
`L.IsLE n` and induces isomorphisms on homology in all degrees `m ≤ n`, then for every
`P : DerivedCategory.Plus C` with `P.IsLE n`, postcomposition `f ↦ f ≫ Ψ` is bijective
`(P ⟶ L) → (P ⟶ K)`. -/
theorem bijective_comp_of_isLE_of_homology_isIso {L K : DerivedCategory.Plus C} (Ψ : L ⟶ K)
    (n : ℤ) [DerivedCategory.Plus.IsLE L n] (hIso : ∀ m : ℤ, m ≤ n →
      IsIso ((DerivedCategory.Plus.homologyFunctor C m).map Ψ))
    (P : DerivedCategory.Plus C) [DerivedCategory.Plus.IsLE P n] :
    Function.Bijective (fun f : P ⟶ L ↦ f ≫ Ψ) := by
  let t := DerivedCategory.Plus.TStructure.t (C := C)
  let Ψ' : L ⟶ (t.truncLE n).obj K := t.liftTruncLE Ψ n
  have hfac : Ψ' ≫ (t.truncLEι n).app K = Ψ := t.liftTruncLE_ι Ψ n
  have hΨ'_iso : IsIso Ψ' := by
    rw [DerivedCategory.Plus.isIso_iff]; intro m
    by_cases hm : m ≤ n
    · have hι : IsIso ((DerivedCategory.Plus.homologyFunctor C m).map ((t.truncLEι n).app K)) := by
        have hT := DerivedCategory.Plus.ι.map_distinguished _ (t.triangleLEGT_distinguished n K)
        let G := DerivedCategory.Plus.ι.obj ((t.truncGT n).obj K)
        let φ := (DerivedCategory.homologyFunctor C m).map
          (DerivedCategory.Plus.ι.map ((t.truncLEι n).app K))
        have : Mono φ := (DerivedCategory.HomologySequence.mono_homologyMap_mor₁_iff _ hT (m - 1) m
          (by omega)).2
          ((DerivedCategory.isZero_of_isGE G (n + 1) (m - 1) (by omega)).eq_of_src _ _)
        have : Epi φ := (DerivedCategory.HomologySequence.epi_homologyMap_mor₁_iff _ hT m).2
          ((DerivedCategory.isZero_of_isGE G (n + 1) m (by omega)).eq_of_tgt _ _)
        exact isIso_of_mono_of_epi φ
      have hcomp : IsIso ((DerivedCategory.Plus.homologyFunctor C m).map Ψ' ≫
          (DerivedCategory.Plus.homologyFunctor C m).map ((t.truncLEι n).app K)) := by
        rw [← Functor.map_comp, hfac]; exact hIso m hm
      exact IsIso.of_isIso_comp_right _ ((DerivedCategory.Plus.homologyFunctor C m).map
        ((t.truncLEι n).app K))
    · have hZL : IsZero ((DerivedCategory.Plus.homologyFunctor C m).obj L) :=
        DerivedCategory.Plus.isZero_homology_of_isLE L n m (by omega)
      have hZK : IsZero ((DerivedCategory.Plus.homologyFunctor C m).obj ((t.truncLE n).obj K)) :=
        DerivedCategory.Plus.isZero_homology_of_isLE ((t.truncLE n).obj K) n m (by omega)
      exact ⟨⟨0, hZL.eq_of_src _ _, hZK.eq_of_src _ _⟩⟩
  have h1 : Function.Bijective (fun f : P ⟶ L ↦ f ≫ Ψ') :=
    Function.bijective_iff_has_inverse.mpr ⟨fun g ↦ g ≫ inv Ψ', fun f ↦ by simp, fun g ↦ by simp⟩
  have h2 : Function.Bijective (fun g : P ⟶ (t.truncLE n).obj K ↦ g ≫ (t.truncLEι n).app K) :=
    Function.bijective_iff_has_inverse.mpr ⟨fun k ↦ t.liftTruncLE k n,
      fun g ↦ t.to_truncLE_obj_ext (t.liftTruncLE_ι _ n), fun k ↦ t.liftTruncLE_ι k n⟩
  have hcomp : (fun f : P ⟶ L ↦ f ≫ Ψ) =
      (fun g : P ⟶ (t.truncLE n).obj K ↦ g ≫ (t.truncLEι n).app K) ∘ (fun f ↦ f ≫ Ψ') :=
    funext fun f ↦ by simp [hfac]
  exact hcomp ▸ h2.comp h1

end ExtShiftAndTruncation

end PaperLib.AlgebraicGeometry.Cohomology.Etale.ProjBundle.DerivedPlusAdj
