module

public import PaperLib.AlgebraicGeometry.DerivedSheaves.Hypercohomology.Basic
public import Mathlib.CategoryTheory.Abelian.RightDerived

import Mathlib.Algebra.Homology.Embedding.ExtendHomotopy
import Mathlib.CategoryTheory.Abelian.Injective.Extend

/-!
# Single-Complex Comparisons and Acyclic Object Collapse on `D⁺`

Natural comparison isomorphisms between hyper-derived cohomology `ℝⁿF : D⁺(C) ⥤ D` evaluated on
single complexes and classical right derived functors `RⁱF : C ⥤ D`, together with the canonical
derived-unit comparison `(F E)[0]⁺ ⟶ RF(E[0]⁺)` and its isomorphism criterion on `F`-acyclic
objects:

* **Single-complex comparison**: natural isomorphism
  `singleZeroCompRightDerivedPlusCohomologyIso` (`ℝⁱF ∘ (-)[0]⁺ ≅ RⁱF`), lower vanishing
  `isZero_rightDerivedPlusCohomology_single_of_lt` (`n < p`), and shifted comparison
  `singleCompRightDerivedPlusCohomologyIso` (`ℝ^{p + i}F ∘ (-)[p]⁺ ≅ RⁱF`).
* **Single-object acyclic collapse**: canonical comparison natural transformation
  `singleZeroRightDerivedFunctorPlusComparison` (`(F E)[0]⁺ ⟶ RF(E[0]⁺)`), component formula
  `singleZeroRightDerivedFunctorPlusComparison_app`, isomorphism criterion
  `isIso_singleZeroRightDerivedFunctorPlusComparison_app`, and bundled isomorphism
  `singleZeroRightDerivedFunctorPlusIso`.

## Main declarations

* `CategoryTheory.Functor.singleZeroCompRightDerivedPlusCohomologyIso`,
  `CategoryTheory.Functor.isZero_rightDerivedPlusCohomology_single_of_lt`,
  `CategoryTheory.Functor.singleCompRightDerivedPlusCohomologyIso`,
  `CategoryTheory.Functor.singleZeroRightDerivedFunctorPlusComparison`,
  `CategoryTheory.Functor.singleZeroRightDerivedFunctorPlusComparison_app`,
  `CategoryTheory.Functor.isIso_singleZeroRightDerivedFunctorPlusComparison_app`,
  `CategoryTheory.Functor.singleZeroRightDerivedFunctorPlusIso`.
-/

public section

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Functor

section SingleComparison

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]

/-- Extension by zero in negative degrees from `CochainComplex C ℕ` to `CochainComplex.Plus C`. -/
private noncomputable def extendPlusFunctor : CochainComplex C ℕ ⥤ CochainComplex.Plus C :=
  ObjectProperty.lift _ (ComplexShape.embeddingUpNat.extendFunctor C)
    (fun K ↦ ⟨0, inferInstanceAs
      (CochainComplex.IsStrictlyGE (K.extend ComplexShape.embeddingUpNat) 0)⟩)

/-- Extension by zero in negative degrees from `HomotopyCategory C (.up ℕ)` to
`HomotopyCategory.Plus C`. -/
private noncomputable def extendHomotopyPlusFunctor :
    HomotopyCategory C (.up ℕ) ⥤ HomotopyCategory.Plus C :=
  CategoryTheory.Quotient.lift _ (extendPlusFunctor (C := C) ⋙ HomotopyCategory.Plus.quotient C)
    (fun _ _ _ _ ⟨h⟩ ↦ by
      ext1; exact HomotopyCategory.eq_of_homotopy _ _ (h.extend ComplexShape.embeddingUpNat))

/-- The degree-`p` single-complex functor into `CochainComplex.Plus C`. -/
private noncomputable def singlePlusFunctor (p : ℤ) : C ⥤ CochainComplex.Plus C :=
  ObjectProperty.lift _ (CochainComplex.singleFunctor C p) (fun _ ↦ ⟨p, inferInstance⟩)

/-- Compatibility isomorphism identifying `DerivedCategory.Plus.singleFunctor C p` with
`singlePlusFunctor p ⋙ DerivedCategory.Plus.Q`. -/
private noncomputable def singleFunctorIsoCompQ [HasDerivedCategory C] (p : ℤ) :
    DerivedCategory.Plus.singleFunctor C p ≅
      singlePlusFunctor (C := C) p ⋙ DerivedCategory.Plus.Q :=
  ((DerivedCategory.TStructure.t (C := C)).plus.fullyFaithfulι.whiskeringRight _).preimageIso
    (DerivedCategory.Plus.singleFunctorιIso C p ≪≫ DerivedCategory.singleFunctorIsoCompQ C p ≪≫
      Functor.isoWhiskerLeft (singlePlusFunctor p) (DerivedCategory.Plus.QCompιIso C).symm)

/-- Canonical quasi-isomorphism `(singlePlusFunctor 0).obj X ⟶ extendPlusFunctor.obj
(injectiveResolution X).cocomplex` in `CochainComplex.Plus C`. -/
private noncomputable def irιPlus (X : C) [EnoughInjectives C] :
    (singlePlusFunctor 0).obj X ⟶ extendPlusFunctor.obj (injectiveResolution X).cocomplex :=
  ObjectProperty.homMk (injectiveResolution X).ι'

/-- `DerivedCategory.Plus.Q` maps `irιPlus X` to an isomorphism in `DerivedCategory.Plus C`. -/
private instance isIso_Q_map_irιPlus (X : C) [EnoughInjectives C] [HasDerivedCategory C] :
    IsIso (DerivedCategory.Plus.Q.map (irιPlus X)) := by
  have : IsIso (DerivedCategory.Plus.ι.map (DerivedCategory.Plus.Q.map (irιPlus X))) :=
    (NatIso.isIso_map_iff (DerivedCategory.Plus.QCompιIso C) (irιPlus X)).mpr
      (inferInstanceAs (IsIso (DerivedCategory.Q.map (injectiveResolution X).ι')))
  exact isIso_of_fully_faithful DerivedCategory.Plus.ι (DerivedCategory.Plus.Q.map (irιPlus X))

/-- Natural isomorphism identifying `DerivedCategory.Plus.singleFunctor C 0` with injective
resolutions pushed into `DerivedCategory.Plus C`. -/
private noncomputable def singleZeroIsoInjectiveResolutionsQh
    [EnoughInjectives C] [HasDerivedCategory C] :
    DerivedCategory.Plus.singleFunctor C 0 ≅
      injectiveResolutions C ⋙ extendHomotopyPlusFunctor ⋙ DerivedCategory.Plus.Qh :=
  NatIso.ofComponents
    (fun X ↦ (singleFunctorIsoCompQ 0).app X ≪≫ asIso (DerivedCategory.Plus.Q.map (irιPlus X)) ≪≫
      (DerivedCategory.Plus.quotientCompQhIso C).symm.app
        (extendPlusFunctor.obj (injectiveResolution X).cocomplex))
    (fun {X Y} f ↦ by
      let I := injectiveResolution X; let J := injectiveResolution Y
      let φ : I.cocomplex ⟶ J.cocomplex := InjectiveResolution.desc f J I
      let ψ : I.Hom J f := ⟨φ, (InjectiveResolution.desc_commutes_zero f J I).trans (by simp)⟩
      have hcomm : (singlePlusFunctor 0).map f ≫ irιPlus Y = irιPlus X ≫ extendPlusFunctor.map φ :=
        by ext1; exact ψ.ι'_comp_hom'.symm
      have h1 := (singleFunctorIsoCompQ 0).hom.naturality f
      have hmap : (singlePlusFunctor 0 ⋙ DerivedCategory.Plus.Q).map f ≫
          DerivedCategory.Plus.Q.map (irιPlus Y) = DerivedCategory.Plus.Q.map (irιPlus X) ≫
            DerivedCategory.Plus.Q.map (extendPlusFunctor.map φ) := by
        rw [Functor.comp_map, ← Functor.map_comp, hcomm, Functor.map_comp]
      have h2 := (DerivedCategory.Plus.quotientCompQhIso C).inv.naturality
        (extendPlusFunctor.map φ)
      change (DerivedCategory.Plus.singleFunctor C 0).map f ≫
          ((singleFunctorIsoCompQ 0).hom.app Y ≫ DerivedCategory.Plus.Q.map (irιPlus Y) ≫
            (DerivedCategory.Plus.quotientCompQhIso C).inv.app
              (extendPlusFunctor.obj J.cocomplex)) =
        ((singleFunctorIsoCompQ 0).hom.app X ≫ DerivedCategory.Plus.Q.map (irιPlus X) ≫
          (DerivedCategory.Plus.quotientCompQhIso C).inv.app (extendPlusFunctor.obj I.cocomplex)) ≫
          (HomotopyCategory.Plus.quotient C ⋙ DerivedCategory.Plus.Qh).map
            (extendPlusFunctor.map φ)
      rw [reassoc_of% h1, reassoc_of% hmap, h2, Category.assoc, Category.assoc])

/-- Degreewise isomorphism commuting `F.mapHomologicalComplex` with extension by zero along
`embeddingUpNat`. -/
private noncomputable def mapExtendObjCompIso (F : C ⥤ D) [F.PreservesZeroMorphisms]
    (K : HomologicalComplex C (.up ℕ)) (i : ℤ) :
    ((F.mapHomologicalComplex (.up ℤ)).obj (K.extend ComplexShape.embeddingUpNat)).X i ≅
      (((F.mapHomologicalComplex (.up ℕ)).obj K).extend ComplexShape.embeddingUpNat).X i :=
  if hi : 0 ≤ i then
    F.mapIso (K.extendXIso ComplexShape.embeddingUpNat (Int.toNat_of_nonneg hi)) ≪≫
      (((F.mapHomologicalComplex (.up ℕ)).obj K).extendXIso
        ComplexShape.embeddingUpNat (Int.toNat_of_nonneg hi)).symm
  else
    (F.map_isZero (K.isZero_extend_X ComplexShape.embeddingUpNat i
      (fun k hk ↦ hi (hk ▸ Int.natCast_nonneg k)))).iso
      (((F.mapHomologicalComplex (.up ℕ)).obj K).isZero_extend_X ComplexShape.embeddingUpNat i
        (fun k hk ↦ hi (hk ▸ Int.natCast_nonneg k)))

private lemma mapExtendObjCompIso_hom_pos (F : C ⥤ D) [F.PreservesZeroMorphisms]
    (K : HomologicalComplex C (.up ℕ)) {i : ℤ} (hi : 0 ≤ i) :
    (mapExtendObjCompIso F K i).hom =
      F.map (K.extendXIso ComplexShape.embeddingUpNat (Int.toNat_of_nonneg hi)).hom ≫
        (((F.mapHomologicalComplex (.up ℕ)).obj K).extendXIso
          ComplexShape.embeddingUpNat (Int.toNat_of_nonneg hi)).inv := by
  dsimp only [mapExtendObjCompIso]; rw [dite_eq_left_of_eq_true (eq_true hi)]; rfl

/-- Natural isomorphism commuting `F.mapHomologicalComplex` with
`ComplexShape.embeddingUpNat.extendFunctor`. -/
private noncomputable def mapExtendNatIso (F : C ⥤ D) [F.PreservesZeroMorphisms] :
    ComplexShape.embeddingUpNat.extendFunctor C ⋙ F.mapHomologicalComplex (.up ℤ) ≅
      F.mapHomologicalComplex (.up ℕ) ⋙ ComplexShape.embeddingUpNat.extendFunctor D :=
  NatIso.ofComponents
    (fun K ↦ HomologicalComplex.Hom.isoOfComponents (mapExtendObjCompIso F K) fun i j hij ↦ by
      by_cases hi : 0 ≤ i
      · have hj : 0 ≤ j := by simp at hij; lia
        change (mapExtendObjCompIso F K i).hom ≫
            (((F.mapHomologicalComplex (.up ℕ)).obj K).extend ComplexShape.embeddingUpNat).d i j =
          F.map ((K.extend ComplexShape.embeddingUpNat).d i j) ≫ (mapExtendObjCompIso F K j).hom
        rw [mapExtendObjCompIso_hom_pos F K hi, mapExtendObjCompIso_hom_pos F K hj,
          K.extend_d_eq ComplexShape.embeddingUpNat
            (Int.toNat_of_nonneg hi) (Int.toNat_of_nonneg hj),
          ((F.mapHomologicalComplex (.up ℕ)).obj K).extend_d_eq ComplexShape.embeddingUpNat
            (Int.toNat_of_nonneg hi) (Int.toNat_of_nonneg hj), F.map_comp, F.map_comp]
        simp only [Functor.mapHomologicalComplex_obj_d, Category.assoc, Iso.inv_hom_id_assoc,
          ← F.map_comp_assoc, Iso.inv_hom_id, F.map_id, Category.id_comp]
      · exact (F.map_isZero (K.isZero_extend_X ComplexShape.embeddingUpNat i
          (fun k hk ↦ hi (hk ▸ Int.natCast_nonneg k)))).eq_of_src _ _)
    (fun {K L} φ ↦ by
      ext i; by_cases hi : 0 ≤ i
      · change F.map ((HomologicalComplex.extendMap φ ComplexShape.embeddingUpNat).f i) ≫
            (mapExtendObjCompIso F L i).hom = (mapExtendObjCompIso F K i).hom ≫
          (HomologicalComplex.extendMap ((F.mapHomologicalComplex (.up ℕ)).map φ)
            ComplexShape.embeddingUpNat).f i
        rw [mapExtendObjCompIso_hom_pos F K hi, mapExtendObjCompIso_hom_pos F L hi,
          HomologicalComplex.extendMap_f φ ComplexShape.embeddingUpNat (Int.toNat_of_nonneg hi),
          HomologicalComplex.extendMap_f ((F.mapHomologicalComplex (.up ℕ)).map φ)
            ComplexShape.embeddingUpNat (Int.toNat_of_nonneg hi), F.map_comp, F.map_comp]
        simp only [Functor.mapHomologicalComplex_map_f, Category.assoc, Iso.inv_hom_id_assoc,
          ← F.map_comp_assoc, Iso.inv_hom_id, F.map_id, Category.id_comp]
      · exact (F.map_isZero (K.isZero_extend_X ComplexShape.embeddingUpNat i
          (fun k hk ↦ hi (hk ▸ Int.natCast_nonneg k)))).eq_of_src _ _)

/-- Natural isomorphism commuting `extendHomotopyPlusFunctor` with additive functors on homotopy
categories. -/
private noncomputable def extendHomotopyPlusMapNatIso (F : C ⥤ D) [F.Additive] :
    extendHomotopyPlusFunctor ⋙ F.mapHomotopyCategoryPlus ≅
      F.mapHomotopyCategory (.up ℕ) ⋙ extendHomotopyPlusFunctor :=
  let ePlus : extendPlusFunctor ⋙ F.mapCochainComplexPlus ≅
      F.mapHomologicalComplex (.up ℕ) ⋙ extendPlusFunctor :=
    ((CochainComplex.Plus.fullyFaithfulι D).whiskeringRight _).preimageIso
      (Functor.associator _ _ _ ≪≫
        Functor.isoWhiskerLeft extendPlusFunctor F.mapCochainComplexPlusCompι ≪≫
        (Functor.associator _ _ _).symm ≪≫ mapExtendNatIso F)
  CategoryTheory.Quotient.natIsoLift _
    ((Functor.associator _ _ _).symm ≪≫
      Functor.associator extendPlusFunctor
        (HomotopyCategory.Plus.quotient C) F.mapHomotopyCategoryPlus ≪≫
      Functor.isoWhiskerLeft extendPlusFunctor F.quotientCompMapHomotopyCategoryPlusIso ≪≫
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight ePlus (HomotopyCategory.Plus.quotient D) ≪≫
      Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerRight (F.mapHomotopyCategoryFactors (.up ℕ)).symm
        extendHomotopyPlusFunctor ≪≫ Functor.associator _ _ _)

/-- Natural isomorphism identifying homology in `DerivedCategory.Plus D` of an extended
`ℕ`-indexed complex with homology in `HomotopyCategory D (.up ℕ)`. -/
private noncomputable def extendHomotopyHomologyNatIso [HasDerivedCategory D] (i : ℕ) :
    extendHomotopyPlusFunctor (C := D) ⋙ DerivedCategory.Plus.Qh ⋙
      DerivedCategory.Plus.ι ⋙ DerivedCategory.homologyFunctor D (i : ℤ) ≅
      HomotopyCategory.homologyFunctor D (.up ℕ) i :=
  let eHom : (extendPlusFunctor (C := D) ⋙ CochainComplex.Plus.ι D) ⋙
      HomologicalComplex.homologyFunctor D (.up ℤ) (i : ℤ) ≅
      HomologicalComplex.homologyFunctor D (.up ℕ) i :=
    NatIso.ofComponents
      (fun K ↦ K.extendHomologyIso ComplexShape.embeddingUpNat (j := i) (j' := (i : ℤ)) rfl)
      (fun φ ↦ HomologicalComplex.extendHomologyIso_hom_naturality
        φ ComplexShape.embeddingUpNat (j := i) (j' := (i : ℤ)) rfl)
  CategoryTheory.Quotient.natIsoLift _
    ((Functor.associator _ _ _).symm ≪≫
      Functor.associator extendPlusFunctor (HomotopyCategory.Plus.quotient D) _ ≪≫
      Functor.isoWhiskerLeft extendPlusFunctor
        ((Functor.associator _ _ _).symm ≪≫
          Functor.isoWhiskerRight (DerivedCategory.Plus.quotientCompQhIso D)
            (DerivedCategory.Plus.ι ⋙ DerivedCategory.homologyFunctor D (i : ℤ)) ≪≫
          (Functor.associator _ _ _).symm ≪≫
          Functor.isoWhiskerRight (DerivedCategory.Plus.QCompιIso D)
            (DerivedCategory.homologyFunctor D (i : ℤ)) ≪≫
          Functor.associator _ _ _ ≪≫
          Functor.isoWhiskerLeft (CochainComplex.Plus.ι D)
            (DerivedCategory.homologyFunctorFactors D (i : ℤ))) ≪≫
      (Functor.associator _ _ _).symm ≪≫ eHom ≪≫
      (HomotopyCategory.homologyFunctorFactors D (.up ℕ) i).symm)

/-- Natural isomorphism evaluating `F.rightDerivedFunctorPlus` on extended injective resolutions
via termwise application of `F`. -/
private noncomputable def injectiveResolutionsRightDerivedPlusIso (F : C ⥤ D) [F.Additive]
    [EnoughInjectives C] [HasDerivedCategory C] [HasDerivedCategory D] :
    (injectiveResolutions C ⋙ extendHomotopyPlusFunctor ⋙ DerivedCategory.Plus.Qh) ⋙
      F.rightDerivedFunctorPlus ≅
      injectiveResolutions C ⋙ F.mapHomotopyCategory (.up ℕ) ⋙
        extendHomotopyPlusFunctor ⋙ DerivedCategory.Plus.Qh := by
  have hIso (X : C) : IsIso (F.rightDerivedFunctorPlusUnith.app
      (extendHomotopyPlusFunctor.obj ((injectiveResolutions C).obj X))) := by
    have (n : ℤ) : Injective
        ((extendHomotopyPlusFunctor.obj ((injectiveResolutions C).obj X)).obj.as.X n) :=
      inferInstanceAs (Injective ((injectiveResolution X).cochainComplex.X n))
    infer_instance
  let eUnit : (injectiveResolutions C ⋙ extendHomotopyPlusFunctor) ⋙
      (F.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh) ≅
      (injectiveResolutions C ⋙ extendHomotopyPlusFunctor) ⋙
        (DerivedCategory.Plus.Qh ⋙ F.rightDerivedFunctorPlus) :=
    NatIso.ofComponents (fun X ↦ @asIso _ _ _ _ _ (hIso X))
      (fun f ↦ F.rightDerivedFunctorPlusUnith.naturality
        ((injectiveResolutions C ⋙ extendHomotopyPlusFunctor).map f))
  exact Functor.isoWhiskerRight (Functor.associator _ _ _).symm F.rightDerivedFunctorPlus ≪≫
    Functor.associator _ _ _ ≪≫ eUnit.symm ≪≫ (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft (injectiveResolutions C) (extendHomotopyPlusMapNatIso F))
      DerivedCategory.Plus.Qh ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (injectiveResolutions C) (Functor.associator _ _ _)

private noncomputable def extendInjObj [EnoughInjectives C] (X : C) :
    CochainComplex (InjectiveObject C) ℤ where
  X n := ⟨((ComplexShape.embeddingUpNat.extendFunctor C).obj (injectiveResolution X).cocomplex).X n,
    inferInstanceAs (Injective ((injectiveResolution X).cochainComplex.X n))⟩
  d i j := ObjectProperty.homMk
    (((ComplexShape.embeddingUpNat.extendFunctor C).obj (injectiveResolution X).cocomplex).d i j)
  shape i j hij := ObjectProperty.hom_ext _
    (((ComplexShape.embeddingUpNat.extendFunctor C).obj
      (injectiveResolution X).cocomplex).shape i j hij)
  d_comp_d' i j k _ _ := ObjectProperty.hom_ext _
    (((ComplexShape.embeddingUpNat.extendFunctor C).obj
      (injectiveResolution X).cocomplex).d_comp_d i j k)

private noncomputable def extendInjPlus [EnoughInjectives C] (X : C) :
    CochainComplex.Plus (InjectiveObject C) where
  obj := extendInjObj X
  property := ⟨0, (CochainComplex.isStrictlyGE_iff _ 0).2 fun n hn ↦ by
    rw [IsZero.iff_id_eq_zero]
    exact ObjectProperty.hom_ext _
      (((injectiveResolution X).cochainComplex.isZero_of_isStrictlyGE 0 n hn).eq_of_src _ _)⟩

private lemma map_extendInjPlus_eq [EnoughInjectives C] (X : C) :
    (InjectiveObject.ι C).mapCochainComplexPlus.obj (extendInjPlus X) =
      extendPlusFunctor.obj (injectiveResolution X).cocomplex := by
  ext1; rfl

private lemma isIso_homologyMap_map_ι_zero
    (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F]
    {E : C} (I : InjectiveResolution E) :
    QuasiIsoAt ((F.mapHomologicalComplex (.up ℕ)).map I.ι) 0 := by
  rw [quasiIsoAt_iff_isIso_homologyMap]
  let α : ((CochainComplex.single₀ D).obj (F.obj E)) ⟶
      (F.mapHomologicalComplex (.up ℕ)).obj ((CochainComplex.single₀ C).obj E) :=
    (HomologicalComplex.singleMapHomologicalComplex F (.up ℕ) 0).inv.app E
  let g₁ := (HomologicalComplex.singleObjHomologySelfIso (.up ℕ) 0 (F.obj E)).inv
  have hcomm : (g₁ ≫ HomologicalComplex.homologyMap α 0) ≫
      HomologicalComplex.homologyMap ((F.mapHomologicalComplex (.up ℕ)).map I.ι) 0 =
      I.toRightDerivedZero' F ≫ (CochainComplex.isoHomologyπ₀ _).hom := by
    rw [Category.assoc, ← cancel_mono (CochainComplex.isoHomologyπ₀ _).inv,
      Category.assoc, Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id,
      CochainComplex.isoHomologyπ₀_inv_naturality,
      CochainComplex.isoHomologyπ₀_inv_naturality_assoc α,
      ← cancel_mono (HomologicalComplex.iCycles _ 0)]
    simp only [Category.assoc, HomologicalComplex.cyclesMap_i]
    have h1 : g₁ ≫ (CochainComplex.isoHomologyπ₀ ((CochainComplex.single₀ D).obj (F.obj E))).inv ≫
        ((CochainComplex.single₀ D).obj (F.obj E)).iCycles 0 =
        (HomologicalComplex.singleObjXSelf (.up ℕ) 0 (F.obj E)).inv := by
      rw [← cancel_epi (HomologicalComplex.singleObjCyclesSelfIso (.up ℕ) 0 (F.obj E)).hom,
        HomologicalComplex.singleObjHomologySelfIso_hom_singleObjHomologySelfIso_inv_assoc]
      change ((CochainComplex.single₀ D).obj (F.obj E)).isoHomologyπ₀.hom ≫
          ((CochainComplex.single₀ D).obj (F.obj E)).isoHomologyπ₀.inv ≫
          ((CochainComplex.single₀ D).obj (F.obj E)).iCycles 0 = _
      rw [Iso.hom_inv_id_assoc, HomologicalComplex.singleObjCyclesSelfIso_hom,
        Category.assoc, Iso.hom_inv_id, Category.comp_id]
    rw [HomologicalComplex.cyclesMap_i_assoc, reassoc_of% h1]
    have hRHS : I.toRightDerivedZero' F ≫
        ((F.mapHomologicalComplex (.up ℕ)).obj I.cocomplex).iCycles 0 =
        F.map (HomologicalComplex.singleObjXSelf (.up ℕ) 0 E).inv ≫ F.map (I.ι.f 0) := by
      rw [InjectiveResolution.toRightDerivedZero'_comp_iCycles]
      change F.map (I.ι.f 0) = _
      rw [← F.map_comp]; exact congrArg F.map (Category.id_comp (I.ι.f 0)).symm
    rw [hRHS]
    change (HomologicalComplex.singleObjXSelf (.up ℕ) 0 (F.obj E)).inv ≫
        ((HomologicalComplex.singleMapHomologicalComplex F (.up ℕ) 0).inv.app E).f 0 ≫
        F.map (I.ι.f 0) = _
    rw [HomologicalComplex.singleMapHomologicalComplex_inv_app_self, Category.assoc,
      Iso.inv_hom_id_assoc]
  exact IsIso.of_isIso_fac_left hcomm

private lemma isIso_homologyMap_map_ι'_zero
    (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F]
    {E : C} (I : InjectiveResolution E) :
    QuasiIsoAt ((F.mapHomologicalComplex (.up ℤ)).map I.ι') 0 := by
  let u : (CochainComplex.singleFunctor C 0).obj E ⟶
      (ComplexShape.embeddingUpNat.extendFunctor C).obj ((CochainComplex.single₀ C).obj E) :=
    (HomologicalComplex.extendSingleIso ComplexShape.embeddingUpNat E 0 0 (by simp)).inv
  have : IsIso u := inferInstanceAs
    (IsIso (HomologicalComplex.extendSingleIso ComplexShape.embeddingUpNat E 0 0 (by simp)).inv)
  let v : (ComplexShape.embeddingUpNat.extendFunctor C).obj ((CochainComplex.single₀ C).obj E) ⟶
      I.cochainComplex :=
    (ComplexShape.embeddingUpNat.extendFunctor C).map I.ι
  have hfac : I.ι' = u ≫ v := (rfl)
  rw [hfac, (F.mapHomologicalComplex (.up ℤ)).map_comp u v]
  have h2 : QuasiIsoAt ((F.mapHomologicalComplex (.up ℤ)).map v) 0 := by
    have hQI : QuasiIsoAt (HomologicalComplex.extendMap
        ((F.mapHomologicalComplex (.up ℕ)).map I.ι) ComplexShape.embeddingUpNat) 0 :=
      (HomologicalComplex.quasiIsoAt_extendMap_iff
        ((F.mapHomologicalComplex (.up ℕ)).map I.ι) ComplexShape.embeddingUpNat
        (j := 0) (j' := 0) rfl).mpr (isIso_homologyMap_map_ι_zero F I)
    rw [quasiIsoAt_iff_isIso_homologyMap] at hQI ⊢
    exact (NatIso.isIso_map_iff (Functor.isoWhiskerRight (mapExtendNatIso F)
      (HomologicalComplex.homologyFunctor D (.up ℤ) 0)) I.ι).mpr hQI
  exact @quasiIsoAt_comp _ _ _ _ _ _ _ _
    ((F.mapHomologicalComplex (.up ℤ)).map u) ((F.mapHomologicalComplex (.up ℤ)).map v)
    0 _ _ _ inferInstance h2

/-- Natural isomorphism commuting an additive functor `F : C ⥤ D` with `singlePlusFunctor p`. -/
private noncomputable def mapSinglePlusIso (F : C ⥤ D) [F.Additive] (p : ℤ) :
    F ⋙ singlePlusFunctor p ≅ singlePlusFunctor p ⋙ F.mapCochainComplexPlus :=
  ((CochainComplex.Plus.fullyFaithfulι D).whiskeringRight _).preimageIso
    (Functor.associator _ _ _ ≪≫
      (HomologicalComplex.singleMapHomologicalComplex F (.up ℤ) p).symm ≪≫
      Functor.isoWhiskerLeft (singlePlusFunctor p) F.mapCochainComplexPlusCompι.symm ≪≫
      (Functor.associator _ _ _).symm)

section MainComparison

variable [HasDerivedCategory C] [HasDerivedCategory D] [EnoughInjectives C]
  (F : C ⥤ D) [F.Additive]

/-- **Natural comparison on degree-zero single complexes.** Precomposing
`F.rightDerivedPlusCohomology i` (`i : ℕ`) with `DerivedCategory.Plus.singleFunctor C 0` is
naturally isomorphic to `F.rightDerived i`. -/
noncomputable def singleZeroCompRightDerivedPlusCohomologyIso (i : ℕ) :
    DerivedCategory.Plus.singleFunctor C 0 ⋙ F.rightDerivedPlusCohomology i ≅
      F.rightDerived i :=
  Functor.isoWhiskerRight singleZeroIsoInjectiveResolutionsQh (F.rightDerivedPlusCohomology i) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (injectiveResolutionsRightDerivedPlusIso F)
      (DerivedCategory.Plus.ι ⋙ DerivedCategory.homologyFunctor D i) ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (injectiveResolutions C) (Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft (F.mapHomotopyCategory (.up ℕ))
        (Functor.associator _ _ _ ≪≫ extendHomotopyHomologyNatIso i)) ≪≫
    (Functor.associator _ _ _).symm

/-- Shift-reduction isomorphism identifying `singleFunctor C p ⋙ F.rightDerivedPlusCohomology n`
with `singleFunctor C 0 ⋙ F.rightDerivedPlusCohomology m` whenever `-p + n = m`. -/
private noncomputable def singleCompRightDerivedPlusCohomologyShiftIso (p n m : ℤ)
    (h : -p + n = m) :
    DerivedCategory.Plus.singleFunctor C p ⋙ F.rightDerivedPlusCohomology n ≅
      DerivedCategory.Plus.singleFunctor C 0 ⋙ F.rightDerivedPlusCohomology m :=
  Functor.isoWhiskerRight
      ((DerivedCategory.Plus.singleFunctors C).shiftIso (-p) p 0 (neg_add_cancel p)).symm
      (F.rightDerivedPlusCohomology n) ≪≫ Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (DerivedCategory.Plus.singleFunctor C 0)
      (Functor.isoWhiskerRight (F.rightDerivedFunctorPlus.commShiftIso (-p))
        (DerivedCategory.Plus.ι ⋙ DerivedCategory.homologyFunctor D n) ≪≫
      Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft F.rightDerivedFunctorPlus ((Functor.associator _ _ _).symm ≪≫
        Functor.isoWhiskerRight (DerivedCategory.Plus.ι.commShiftIso (-p))
          (DerivedCategory.homologyFunctor D n) ≪≫ Functor.associator _ _ _ ≪≫
        Functor.isoWhiskerLeft DerivedCategory.Plus.ι
          ((DerivedCategory.homologyFunctor D 0).shiftIso (-p) n m h))) ≪≫
    (Functor.associator _ _ _).symm

/-- For `n < p`, `ℝⁿF` vanishes on a single complex concentrated in degree `p`. -/
theorem isZero_rightDerivedPlusCohomology_single_of_lt (E : C) {p n : ℤ} (hnp : n < p) :
    IsZero ((F.rightDerivedPlusCohomology n).obj
      ((DerivedCategory.Plus.singleFunctor C p).obj E)) :=
  F.isZero_rightDerivedPlusCohomology_of_isGE
    ((DerivedCategory.Plus.singleFunctor C p).obj E) p hnp

/-- **Natural comparison on shifted single complexes.** For `p, n : ℤ` and `i : ℕ` with
`p + i = n`, precomposing `F.rightDerivedPlusCohomology n` with `singleFunctor C p` is naturally
isomorphic to `F.rightDerived i`. -/
noncomputable def singleCompRightDerivedPlusCohomologyIso (p n : ℤ) (i : ℕ)
    (h : p + (i : ℤ) = n := by lia) :
    DerivedCategory.Plus.singleFunctor C p ⋙ F.rightDerivedPlusCohomology n ≅
      F.rightDerived i :=
  F.singleCompRightDerivedPlusCohomologyShiftIso p n i (by lia) ≪≫
    F.singleZeroCompRightDerivedPlusCohomologyIso i

/-- The canonical derived-unit comparison natural transformation sending `E : C` to
`(F.obj E)[0]⁺ ⟶ RF(E[0]⁺)`. -/
noncomputable def singleZeroRightDerivedFunctorPlusComparison :
    F ⋙ DerivedCategory.Plus.singleFunctor D 0 ⟶
      DerivedCategory.Plus.singleFunctor C 0 ⋙ F.rightDerivedFunctorPlus :=
  Functor.whiskerLeft F (singleFunctorIsoCompQ 0).hom ≫ (Functor.associator _ _ _).inv ≫
    Functor.whiskerRight (mapSinglePlusIso F 0).hom DerivedCategory.Plus.Q ≫
    (Functor.associator _ _ _).hom ≫
    Functor.whiskerLeft (singlePlusFunctor 0) F.rightDerivedFunctorPlusUnit ≫
    (Functor.associator _ _ _).inv ≫
    Functor.whiskerRight (singleFunctorIsoCompQ 0).inv F.rightDerivedFunctorPlus

private lemma singleZeroRightDerivedFunctorPlusComparison_app_eq (E : C) :
    F.singleZeroRightDerivedFunctorPlusComparison.app E =
      (singleFunctorIsoCompQ 0).hom.app (F.obj E) ≫
        DerivedCategory.Plus.Q.map ((mapSinglePlusIso F 0).hom.app E) ≫
        F.rightDerivedFunctorPlusUnit.app ((singlePlusFunctor 0).obj E) ≫
        F.rightDerivedFunctorPlus.map ((singleFunctorIsoCompQ 0).inv.app E) := by
  simp [singleZeroRightDerivedFunctorPlusComparison]

/-- Component formula for `F.singleZeroRightDerivedFunctorPlusComparison.app E` in `D⁺(D)`. -/
lemma singleZeroRightDerivedFunctorPlusComparison_app (E : C) :
    let E₀ : CochainComplex.Plus C := ⟨(CochainComplex.singleFunctor C 0).obj E, 0, inferInstance⟩
    let FE₀ : CochainComplex.Plus D :=
      ⟨(CochainComplex.singleFunctor D 0).obj (F.obj E), 0, inferInstance⟩
    let φF : FE₀ ⟶ F.mapCochainComplexPlus.obj E₀ :=
      ObjectProperty.homMk ((HomologicalComplex.singleMapHomologicalComplex F (.up ℤ) 0).inv.app E)
    let eD : (DerivedCategory.Plus.singleFunctor D 0).obj (F.obj E) ≅
        DerivedCategory.Plus.Q.obj FE₀ :=
      DerivedCategory.TStructure.t.plus.fullyFaithfulι.preimageIso
        ((DerivedCategory.Plus.singleFunctorιIso D 0).app (F.obj E) ≪≫
          (DerivedCategory.singleFunctorIsoCompQ D 0).app (F.obj E) ≪≫
          (DerivedCategory.Plus.QCompιIso D).symm.app FE₀)
    let eC : (DerivedCategory.Plus.singleFunctor C 0).obj E ≅ DerivedCategory.Plus.Q.obj E₀ :=
      DerivedCategory.TStructure.t.plus.fullyFaithfulι.preimageIso
        ((DerivedCategory.Plus.singleFunctorιIso C 0).app E ≪≫
          (DerivedCategory.singleFunctorIsoCompQ C 0).app E ≪≫
          (DerivedCategory.Plus.QCompιIso C).symm.app E₀)
    F.singleZeroRightDerivedFunctorPlusComparison.app E =
      eD.hom ≫ DerivedCategory.Plus.Q.map φF ≫
        F.rightDerivedFunctorPlusUnit.app E₀ ≫ F.rightDerivedFunctorPlus.map eC.inv := by
  intro E₀ FE₀ φF eD eC
  have h1 : (singleFunctorIsoCompQ 0).hom.app (F.obj E) = eD.hom := by
    ext1; rfl
  have h2 : (mapSinglePlusIso F 0).hom.app E = φF := by
    ext n : 2
    change 𝟙 _ ≫ (φF.hom.f n ≫ 𝟙 _ ≫ 𝟙 _) = φF.hom.f n
    simp only [Category.id_comp, Category.comp_id]
  have h3 : (singleFunctorIsoCompQ 0).inv.app E = eC.inv := by
    ext1; rfl
  rw [singleZeroRightDerivedFunctorPlusComparison_app_eq, h1, h2, h3]; rfl

/-- **Acyclic object collapse.** When `F : C ⥤ D` preserves finite limits and `E : C` satisfies
`IsZero ((F.rightDerived (i + 1)).obj E)` for all `i : ℕ`, the canonical comparison morphism
`(F.obj E)[0]⁺ ⟶ RF(E[0]⁺)` in `DerivedCategory.Plus D` is an isomorphism. -/
theorem isIso_singleZeroRightDerivedFunctorPlusComparison_app [PreservesFiniteLimits F] (E : C)
    (hE : ∀ i : ℕ, IsZero ((F.rightDerived (i + 1)).obj E)) :
    IsIso (F.singleZeroRightDerivedFunctorPlusComparison.app E) := by
  rw [DerivedCategory.Plus.isIso_iff]
  intro n
  rcases lt_trichotomy n 0 with hn | rfl | hn
  · have : ((DerivedCategory.Plus.singleFunctor C 0).obj E).IsGE 0 := inferInstance
    have : (F.rightDerivedFunctorPlus.obj
        ((DerivedCategory.Plus.singleFunctor C 0).obj E)).IsGE 0 :=
      F.isGE_rightDerivedFunctorPlus_obj ((DerivedCategory.Plus.singleFunctor C 0).obj E) 0
    have : ((DerivedCategory.Plus.singleFunctor D 0).obj (F.obj E)).IsGE 0 := inferInstance
    exact ⟨⟨0,
      (DerivedCategory.Plus.isZero_homology_of_isGE
        ((DerivedCategory.Plus.singleFunctor D 0).obj (F.obj E)) 0 n hn).eq_of_src _ _,
      (DerivedCategory.Plus.isZero_homology_of_isGE
        (F.rightDerivedFunctorPlus.obj ((DerivedCategory.Plus.singleFunctor C 0).obj E))
        0 n hn).eq_of_tgt _ _⟩⟩
  · have : IsIso (F.rightDerivedFunctorPlusUnit.app
        (extendPlusFunctor.obj (injectiveResolution E).cocomplex)) := by
      rw [← map_extendInjPlus_eq E]
      infer_instance
    have hQI' : QuasiIsoAt
        ((F.mapCochainComplexPlus ⋙ CochainComplex.Plus.ι D).map (irιPlus E)) 0 :=
      isIso_homologyMap_map_ι'_zero F (injectiveResolution E)
    have : IsIso ((DerivedCategory.Plus.homologyFunctor D 0).map
        (DerivedCategory.Plus.Q.map (F.mapCochainComplexPlus.map (irιPlus E)))) := by
      let eFactors : DerivedCategory.Plus.Q ⋙ DerivedCategory.Plus.homologyFunctor D 0 ≅
          CochainComplex.Plus.ι D ⋙ HomologicalComplex.homologyFunctor D (.up ℤ) 0 :=
        (Functor.associator _ _ _).symm ≪≫
          Functor.isoWhiskerRight (DerivedCategory.Plus.QCompιIso D) _ ≪≫
          Functor.associator _ _ _ ≪≫
          Functor.isoWhiskerLeft _ (DerivedCategory.homologyFunctorFactors D 0)
      change IsIso ((DerivedCategory.Plus.Q ⋙ DerivedCategory.Plus.homologyFunctor D 0).map
        (F.mapCochainComplexPlus.map (irιPlus E)))
      rw [NatIso.isIso_map_iff eFactors]
      exact (quasiIsoAt_iff_isIso_homologyMap _ 0).mp hQI'
    have : IsIso ((DerivedCategory.Plus.homologyFunctor D 0).map
        (F.rightDerivedFunctorPlusUnit.app ((singlePlusFunctor 0).obj E))) := by
      have hNatMap := congrArg (DerivedCategory.Plus.homologyFunctor D 0).map
        (F.rightDerivedFunctorPlusUnit.naturality (irιPlus E))
      simp only [Functor.map_comp, Functor.comp_map] at hNatMap
      exact IsIso.of_isIso_fac_right hNatMap.symm
    rw [singleZeroRightDerivedFunctorPlusComparison_app_eq F E,
      Functor.map_comp, Functor.map_comp, Functor.map_comp]
    infer_instance
  · obtain ⟨i, rfl⟩ : ∃ i : ℕ, n = (i + 1 : ℕ) := ⟨(n - 1).toNat, by lia⟩
    have : ((DerivedCategory.Plus.singleFunctor D 0).obj (F.obj E)).IsLE 0 := inferInstance
    exact ⟨⟨0,
      (DerivedCategory.Plus.isZero_homology_of_isLE
        ((DerivedCategory.Plus.singleFunctor D 0).obj (F.obj E))
        0 (i + 1 : ℕ) (by lia)).eq_of_src _ _,
      ((hE i).of_iso
        ((F.singleZeroCompRightDerivedPlusCohomologyIso (i + 1)).app E)).eq_of_tgt _ _⟩⟩

/-- Bundled isomorphism `(F.obj E)[0]⁺ ≅ RF(E[0]⁺)` in `DerivedCategory.Plus D` for an `F`-acyclic
object `E` under `[PreservesFiniteLimits F]`. -/
noncomputable def singleZeroRightDerivedFunctorPlusIso [PreservesFiniteLimits F] (E : C)
    (hE : ∀ i : ℕ, IsZero ((F.rightDerived (i + 1)).obj E)) :
    (DerivedCategory.Plus.singleFunctor D 0).obj (F.obj E) ≅
      F.rightDerivedFunctorPlus.obj ((DerivedCategory.Plus.singleFunctor C 0).obj E) :=
  have := F.isIso_singleZeroRightDerivedFunctorPlusComparison_app E hE
  asIso (F.singleZeroRightDerivedFunctorPlusComparison.app E)

/-- The forward morphism of `F.singleZeroRightDerivedFunctorPlusIso E hE` is the canonical
comparison component `F.singleZeroRightDerivedFunctorPlusComparison.app E`. -/
@[simp, grind =]
lemma singleZeroRightDerivedFunctorPlusIso_hom [PreservesFiniteLimits F] (E : C)
    (hE : ∀ i : ℕ, IsZero ((F.rightDerived (i + 1)).obj E)) :
    (F.singleZeroRightDerivedFunctorPlusIso E hE).hom =
      F.singleZeroRightDerivedFunctorPlusComparison.app E := (rfl)

end MainComparison

end SingleComparison

end CategoryTheory.Functor
