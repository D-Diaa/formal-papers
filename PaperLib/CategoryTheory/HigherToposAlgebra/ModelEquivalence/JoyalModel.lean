module

public import PaperLib.AlgebraicTopology.ModelCategory.Monoidal
public import PaperLib.AlgebraicTopology.ModelCategory.Proper.Basic
public import PaperLib.AlgebraicTopology.ModelCategory.Proper.Gluing
public import PaperLib.AlgebraicTopology.ModelCategory.Proper.Separation
public import PaperLib.CategoryTheory.HigherToposAlgebra.HigherFoundations
public import PaperLib.CategoryTheory.HigherToposAlgebra.ModelEquivalence.JoyalGenerating
public import Mathlib.CategoryTheory.Monoidal.Cartesian.FunctorCategory
public import TauCeti.AlgebraicTopology.Quasicategory.CategoricalEquivalence

import TauCeti.AlgebraicTopology.Quasicategory.HomotopyCategory

/-!
# Packaging and Characterization of the Joyal Model Structure

This module completes the model-categorical packaging of the Joyal model structure
`SSet.modelCategoryJoyal` on `SSet.{u}` (building on `SSet.isLeftProper_modelCategoryJoyal`
and `SSet.modelCategoryJoyal` from `JoyalGenerating`):

* `SSet.isMonoidalModelCategory_modelCategoryJoyal`: Cartesian monoidal model category structure
  (`IsMonoidalModelCategory SSet.{u}`) for `SSet.modelCategoryJoyal`.
* `SSet.isLocallyPresentable_sset_and_generators`: local presentability and small generating sets
  matching `HomotopicalAlgebra.IsCombinatorialModelCategory`.
* `SSet.isFibrant_modelCategoryJoyal_iff`: Joyal-fibrant simplicial sets are precisely
  quasicategories.
* `SSet.areNaturallyEquivalent_iff_nonempty_qcat_iso`: natural equivalence of maps between
  quasicategories coincides with `2`-isomorphism in `SSet.QCat`.
* `SSet.joyalWeakEquivalences_iff_isCategoricalEquivalenceMap` and
  `SSet.modelCategoryJoyal_weakEquivalences_iff_isCategoricalEquivalenceMap`: between
  quasicategories, Joyal weak equivalences coincide with `SSet.IsCategoricalEquivalenceMap`.
* `SSet.joyalWeakEquivalences_iff_isEquivalence_mapHomotopyCategory` and
  `SSet.modelCategoryJoyal_weakEquivalences_iff_isEquivalence_mapHomotopyCategory`: Joyal weak
  equivalences coincide with maps inducing equivalences on homotopy categories of functor
  quasicategories `ho Fun(-, Z)`.
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
  MonoidalClosed Opposite Simplicial HomotopicalAlgebra PaperLib.HomotopicalAlgebra

open scoped MonoidalCategory

universe u

namespace SSet

/-! ### 1. Cartesian Monoidal Model Structure -/

section MonoidalModelStructure

private theorem mono_pushoutProduct_hom_functor {J : Type*} [SmallCategory J]
    {D : Type*} [Category* D] [CartesianMonoidalCategory D] [HasColimits D] [HasPullbacks D]
    (hD : ∀ {A B X Y : D} (f : A ⟶ B) (g : X ⟶ Y) [Mono f] [Mono g],
      Mono (Arrow.mk f □ Arrow.mk g).hom)
    {A B X Y : J ⥤ D} (f : A ⟶ B) (g : X ⟶ Y) [Mono f] [Mono g] :
    Mono (Arrow.mk f □ Arrow.mk g).hom := by
  rw [NatTrans.mono_iff_mono_app]
  intro j
  have hf : Mono (f.app j) := (NatTrans.mono_iff_mono_app f).mp inferInstance j
  have hg : Mono (g.app j) := (NatTrans.mono_iff_mono_app g).mp inferInstance j
  let E : (J ⥤ D) ⥤ D := (evaluation J D).obj j
  let sq := Functor.PushoutObjObj.ofHasPushout (curriedTensor (J ⥤ D)) f g
  let sqj := Functor.PushoutObjObj.ofHasPushout (curriedTensor D) (f.app j) (g.app j)
  have hpo : IsPushout (f.app j ▷ X.obj j) (A.obj j ◁ g.app j)
      (E.map sq.inl) (E.map sq.inr) :=
    sq.isPushout.map E
  let e : sqj.pt ≅ E.obj sq.pt := sqj.isPushout.isoIsPushout _ _ hpo
  let fE : E.obj sq.pt ⟶ ((curriedTensor D).obj (B.obj j)).obj (Y.obj j) := E.map sq.ι
  have hfac : e.hom ≫ fE = sqj.ι := by
    apply sqj.isPushout.hom_ext
    · rw [← Category.assoc]
      have hl : sqj.inl ≫ e.hom = E.map sq.inl := sqj.isPushout.inl_isoIsPushout_hom _ _ hpo
      rw [hl]
      exact (E.map_comp sq.inl sq.ι).symm.trans (by rw [sq.inl_ι, sqj.inl_ι]; rfl)
    · rw [← Category.assoc]
      have hr : sqj.inr ≫ e.hom = E.map sq.inr := sqj.isPushout.inr_isoIsPushout_hom _ _ hpo
      rw [hr]
      exact (E.map_comp sq.inr sq.ι).symm.trans (by rw [sq.inr_ι, sqj.inr_ι]; rfl)
  have hmono_sqj : Mono sqj.ι := hD (f.app j) (g.app j)
  have hcomp : Mono (e.hom ≫ fE) := by rwa [hfac]
  have hmono_fE : Mono fE := by
    rw [← Iso.inv_hom_id_assoc e fE]
    exact mono_comp e.inv (e.hom ≫ fE)
  exact hmono_fE

private theorem mono_pushoutProduct_hom_sset {A B X Y : SSet.{u}} (f : A ⟶ B) (g : X ⟶ Y)
    [Mono f] [Mono g] : Mono (Arrow.mk f □ Arrow.mk g).hom :=
  mono_pushoutProduct_hom_functor (fun f g _ _ ↦ mono_pushoutProduct_hom f g) f g

/-- The Joyal model structure on `SSet.{u}` is a Cartesian monoidal model category. -/
theorem isMonoidalModelCategory_modelCategoryJoyal :
    @IsMonoidalModelCategory SSet.{u} _ _ SSet.modelCategoryJoyal := by
  let _ : ModelCategory SSet.{u} := SSet.modelCategoryJoyal
  have hcof_all (X : SSet.{u}) : IsCofibrant X := by
    rw [isCofibrant_iff, cofibration_iff, modelCategoryJoyal_cofibrations]
    exact MorphismProperty.monomorphisms.infer_property _
  have : HasMonoidalCofibrations SSet.{u} :=
    { cofibration_pushoutProduct := fun {A B X Y} f g hf hg ↦ by
        have : Mono f := by simpa [modelCategoryJoyal_cofibrations] using hf.mem
        have : Mono g := by simpa [modelCategoryJoyal_cofibrations] using hg.mem
        exact (cofibration_iff _).mpr (by
          simpa [modelCategoryJoyal_cofibrations] using mono_pushoutProduct_hom_sset f g) }
  have hleft (X : SSet.{u}) {A B : SSet.{u}} (g : A ⟶ B) [Cofibration g] [WeakEquivalence g] :
      Cofibration (X ◁ g) ∧ WeakEquivalence (X ◁ g) := by
    have : Mono g := by
      have h := (cofibration_iff g).mp inferInstance
      rwa [modelCategoryJoyal_cofibrations] at h
    have hg_weq : joyalWeakEquivalences g := by
      have h := (weakEquivalence_iff g).mp inferInstance
      rwa [modelCategoryJoyal_weakEquivalences] at h
    have : Mono (X ◁ g) := mono_whiskerLeft_sset X g
    refine ⟨(cofibration_iff _).mpr ?_, (weakEquivalence_iff _).mpr ?_⟩
    · rw [modelCategoryJoyal_cofibrations]
      exact MorphismProperty.monomorphisms.infer_property _
    · rw [modelCategoryJoyal_weakEquivalences]
      exact whiskerLeft_mem_joyalWeakEquivalences X g hg_weq
  have hright (X : SSet.{u}) {A B : SSet.{u}} (f : A ⟶ B) [Cofibration f] [WeakEquivalence f] :
      Cofibration (f ▷ X) ∧ WeakEquivalence (f ▷ X) := by
    obtain ⟨hc, hw⟩ := hleft X f
    have he : Arrow.mk (X ◁ f) ≅ Arrow.mk (f ▷ X) := Arrow.isoMk (β_ X A) (β_ X B) (by simp)
    exact ⟨(cofibration_iff _).mpr (((cofibrations SSet.{u}).arrow_mk_iso_iff he).mp hc.mem),
      (weakEquivalence_iff _).mpr (((weakEquivalences SSet.{u}).arrow_mk_iso_iff he).mp hw.mem)⟩
  have : HasMonoidalTrivialCofibrations SSet.{u} := by
    refine ⟨fun {A B X Y} f g _ _ _ ↦ ?_, fun {A B X Y} f g _ _ _ ↦ ?_⟩
    · let sq := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet.{u}) f g
      obtain ⟨hcX, hwX⟩ := hright X f
      obtain ⟨_, hwY⟩ := hright Y f
      have hinr : (trivialCofibrations SSet.{u}) sq.inr :=
        (trivialCofibrations SSet.{u}).of_isPushout sq.isPushout.flip ⟨hcX.mem, hwX.mem⟩
      have : WeakEquivalence sq.inr := (weakEquivalence_iff _).mpr hinr.2
      have : WeakEquivalence (sq.inr ≫ sq.ι) := by simpa [sq.inr_ι] using hwY
      exact weakEquivalence_of_precomp sq.inr sq.ι
    · let sq := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet.{u}) f g
      obtain ⟨hcA, hwA⟩ := hleft A g
      obtain ⟨_, hwB⟩ := hleft B g
      have hinl : (trivialCofibrations SSet.{u}) sq.inl :=
        (trivialCofibrations SSet.{u}).of_isPushout sq.isPushout ⟨hcA.mem, hwA.mem⟩
      have : WeakEquivalence sq.inl := (weakEquivalence_iff _).mpr hinl.2
      have : WeakEquivalence (sq.inl ≫ sq.ι) := by simpa [sq.inl_ι] using hwB
      exact weakEquivalence_of_precomp sq.inl sq.ι
  have : IsCofibrant (𝟙_ SSet.{u}) := hcof_all (𝟙_ SSet.{u})
  exact IsMonoidalModelCategory.of_isCofibrant_unit SSet.{u}

end MonoidalModelStructure

/-! ### 2. Combinatoriality and Fibrant Objects -/

section CombinatorialAndFibrant

/-- `SSet.{u}` is locally presentable and the Joyal model structure is cofibrantly generated by
the small sets `modelCategoryQuillen.I` and `joyalGeneratingTrivialCofibrations`. -/
theorem isLocallyPresentable_sset_and_generators :
    IsLocallyPresentable.{u} SSet.{u} ∧
      ∃ (I J : MorphismProperty SSet.{u}),
        I.IsSmall.{u} ∧ J.IsSmall.{u} ∧
          I.rlp = @trivialFibrations SSet.{u} _
            SSet.modelCategoryJoyal.categoryWithFibrations
            SSet.modelCategoryJoyal.categoryWithWeakEquivalences ∧
          J.rlp = @fibrations SSet.{u} _ SSet.modelCategoryJoyal.categoryWithFibrations := by
  refine ⟨inferInstance, modelCategoryQuillen.I.{u}, joyalGeneratingTrivialCofibrations.{u},
    inferInstance, inferInstance, ?_, ?_⟩
  · rw [modelCategoryJoyal_trivialFibrations, rlp_monomorphisms]
  · rw [modelCategoryJoyal_fibrations]

/-- An object of `SSet.{u}` is fibrant in the Joyal model structure iff it is a quasicategory. -/
theorem isFibrant_modelCategoryJoyal_iff (X : SSet.{u}) :
    @IsFibrant SSet.{u} _ SSet.modelCategoryJoyal.categoryWithFibrations _ X ↔
      SSet.Quasicategory X := by
  let _ : ModelCategory SSet.{u} := SSet.modelCategoryJoyal
  rw [isFibrant_iff, fibration_iff, modelCategoryJoyal_fibrations]
  let eTerm : ⊤_ SSet.{u} ≅ Δ[0] := terminalIsTerminal.uniqueUpToIso stdSimplex.isTerminalObj₀
  have hArr : Arrow.mk (terminal.from X) ≅ Arrow.mk (stdSimplex.isTerminalObj₀.from X) :=
    Arrow.isoMk (Iso.refl X) eTerm (stdSimplex.isTerminalObj₀.hom_ext _ _)
  rw [joyalGeneratingTrivialCofibrations.{u}.rlp.arrow_mk_iso_iff hArr]
  exact rlp_joyalGeneratingTrivialCofibrations_terminal_iff_quasicategory X

end CombinatorialAndFibrant

/-! ### 3. Weak Equivalences, Categorical Equivalences, and Homotopy Categories -/

section WeakEquivalenceCharacterizations

private lemma ihomObj₀Equiv_unitHomEquiv {X Y : SSet.{u}} (φ : 𝟙_ SSet.{u} ⟶ (ihom X).obj Y) :
    ihomObj₀Equiv X Y (unitHomEquiv _ φ) = MonoidalClosed.uncurry' φ := by
  rw [ihomObj₀Equiv_apply]
  have hc : (const (unitHomEquiv _ φ) : X ⟶ (ihom X).obj Y) = toUnit X ≫ φ := by
    apply NatTrans.ext; funext d; ext x
    change ((ihom X).obj Y).map (SimplexCategory.const d.unop ⦋0⦌ 0).op
      (φ.app (op ⦋0⦌) PUnit.unit) = φ.app d PUnit.unit
    rw [← NatTrans.naturality_apply φ]; rfl
  rw [hc]
  have hl : lift (𝟙 X) (toUnit X ≫ φ) = (ρ_ X).inv ≫ (X ◁ φ) := by
    ext : 1
    · simp
    · simp only [Category.assoc, lift_snd, whiskerLeft_snd]
      rw [← Category.assoc,
        show (ρ_ X).inv ≫ snd X (𝟙_ SSet.{u}) = toUnit X from toUnit_unique _ _]
  rw [hl, Category.assoc]
  rfl

private lemma unitHomEquiv_natTransEquiv_symm {A B : SSet.{u}} (f : A ⟶ B) :
    unitHomEquiv _ (Functor.natTransEquiv.symm f) = (ihomObj₀Equiv A B).symm f := by
  let ψ : 𝟙_ SSet.{u} ⟶ (ihom A).obj B := Functor.natTransEquiv.symm f
  apply (ihomObj₀Equiv A B).injective
  rw [Equiv.apply_symm_apply]
  exact ihomObj₀Equiv_unitHomEquiv ψ

private lemma nonempty_homotopyCategory_iso_iff {W : SSet.{u}} [Quasicategory W]
    (x y : W _⦋0⦌) :
    Nonempty (HomotopyCategory.mk x ≅ HomotopyCategory.mk y) ↔
      ∃ e : W.Edge x y, e.IsEquivalence := by
  constructor
  · rintro ⟨i⟩
    let i₂ : Truncated.HomotopyCategory₂.mk (X := (truncation 2).obj W) x ≅
        Truncated.HomotopyCategory₂.mk (X := (truncation 2).obj W) y :=
      eqToIso (Truncated.HomotopyCategory.toHomotopyCategory₂_obj_mk
        ((truncation 2).obj W) x).symm ≪≫
      (Truncated.HomotopyCategory.toHomotopyCategory₂ ((truncation 2).obj W)).mapIso i ≪≫
      eqToIso (Truncated.HomotopyCategory.toHomotopyCategory₂_obj_mk
        ((truncation 2).obj W) y)
    obtain ⟨e, he⟩ := Truncated.HomotopyCategory₂.homMk_surjective i₂.hom
    let e' : W.Edge x y := Edge.ofTruncated e
    have he' : e'.IsEquivalence := by
      rw [Edge.isEquivalence_iff_isIso]
      change IsIso (Truncated.HomotopyCategory₂.homMk e)
      rw [he]; infer_instance
    exact ⟨e', he'⟩
  · rintro ⟨e, he⟩
    have : IsIso (HomotopyCategory.homMk e) :=
      (Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk e).1 he
    exact ⟨asIso (HomotopyCategory.homMk e)⟩

/-- Natural equivalence of morphisms between quasicategories coincides with existence of a
`2`-isomorphism in the bicategory `SSet.QCat`. -/
theorem areNaturallyEquivalent_iff_nonempty_qcat_iso
    {A B : SSet.{u}} [Quasicategory A] [Quasicategory B] (f g : A ⟶ B) :
    AreNaturallyEquivalent f g ↔
      Nonempty ((ObjectProperty.homMk f :
          (⟨A, inferInstance⟩ : QCat.{u}) ⟶ ⟨B, inferInstance⟩) ≅
        ObjectProperty.homMk g) := by
  let fQ : (⟨A, inferInstance⟩ : QCat.{u}) ⟶ ⟨B, inferInstance⟩ := ObjectProperty.homMk f
  let gQ : (⟨A, inferInstance⟩ : QCat.{u}) ⟶ ⟨B, inferInstance⟩ := ObjectProperty.homMk g
  have hf_eq : CatEnrichedOrdinary.homEquiv fQ =
      HomotopyCategory.mk ((ihomObj₀Equiv A B).symm f) := by
    change HomotopyCategory.mk (unitHomEquiv _ (Functor.natTransEquiv.symm f)) = _
    rw [unitHomEquiv_natTransEquiv_symm]; rfl
  have hg_eq : CatEnrichedOrdinary.homEquiv gQ =
      HomotopyCategory.mk ((ihomObj₀Equiv A B).symm g) := by
    change HomotopyCategory.mk (unitHomEquiv _ (Functor.natTransEquiv.symm g)) = _
    rw [unitHomEquiv_natTransEquiv_symm]; rfl
  rw [areNaturallyEquivalent_iff, ← nonempty_homotopyCategory_iso_iff]
  constructor
  · rintro ⟨β⟩
    let β' : CatEnrichedOrdinary.homEquiv fQ ≅ CatEnrichedOrdinary.homEquiv gQ :=
      eqToIso hf_eq ≪≫ β ≪≫ eqToIso hg_eq.symm
    exact ⟨{
      hom := .mk β'.hom
      inv := .mk β'.inv
      hom_inv_id := CatEnrichedOrdinary.Hom.ext _ _ β'.hom_inv_id
      inv_hom_id := CatEnrichedOrdinary.Hom.ext _ _ β'.inv_hom_id }⟩
  · rintro ⟨α⟩
    let β' : CatEnrichedOrdinary.homEquiv fQ ≅ CatEnrichedOrdinary.homEquiv gQ :=
      { hom := α.hom.base
        inv := α.inv.base
        hom_inv_id := congrArg CatEnrichedOrdinary.Hom.base α.hom_inv_id
        inv_hom_id := congrArg CatEnrichedOrdinary.Hom.base α.inv_hom_id }
    exact ⟨eqToIso hf_eq.symm ≪≫ β' ≪≫ eqToIso hg_eq⟩

/-- Between quasicategories, a morphism is a weak categorical (Joyal) equivalence iff it is a
categorical equivalence (`SSet.IsCategoricalEquivalenceMap`). -/
theorem joyalWeakEquivalences_iff_isCategoricalEquivalenceMap
    ⦃C D : SSet.{u}⦄ [Quasicategory C] [Quasicategory D] (f : C ⟶ D) :
    joyalWeakEquivalences f ↔ SSet.IsCategoricalEquivalenceMap f := by
  rw [isCategoricalEquivalenceMap_iff, QCat.isCategoricalEquivalence_iff_exists_equivalence]
  constructor
  · intro hf
    obtain ⟨qg, hqg⟩ := (hf C).2 (Quotient.mk (joyalHomotopySetoid C C) (𝟙 C))
    obtain ⟨g, rfl⟩ := Quotient.exists_rep qg
    have hfg : AreNaturallyEquivalent (f ≫ g) (𝟙 C) := (joyalHomotopy_mk_eq_iff _ _).1 hqg
    have hgf : AreNaturallyEquivalent (g ≫ f) (𝟙 D) := by
      have h1 : joyalHomotopyPre f D (Quotient.mk (joyalHomotopySetoid D D) (g ≫ f)) =
          joyalHomotopyPre f D (Quotient.mk (joyalHomotopySetoid D D) (𝟙 D)) := by
        simp only [joyalHomotopyPre_mk, joyalHomotopy_mk_eq_iff, ← Category.assoc, Category.comp_id]
        simpa using hfg.whiskerRight f
      exact (joyalHomotopy_mk_eq_iff _ _).1 ((hf D).1 h1)
    let fQ : (⟨C, inferInstance⟩ : QCat.{u}) ⟶ ⟨D, inferInstance⟩ := ObjectProperty.homMk f
    let gQ : (⟨D, inferInstance⟩ : QCat.{u}) ⟶ ⟨C, inferInstance⟩ := ObjectProperty.homMk g
    obtain ⟨η⟩ := (areNaturallyEquivalent_iff_nonempty_qcat_iso (𝟙 C) (f ≫ g)).1 hfg.symm
    obtain ⟨ε⟩ := (areNaturallyEquivalent_iff_nonempty_qcat_iso (g ≫ f) (𝟙 D)).1 hgf
    exact ⟨Bicategory.Equivalence.mkOfAdjointifyCounit η ε, rfl⟩
  · rintro ⟨e, he⟩ Z _
    have hfg : AreNaturallyEquivalent (f ≫ e.inv.hom) (𝟙 C) := by
      have hunit : (𝟙 (⟨C, inferInstance⟩ : QCat.{u})) ≅ ObjectProperty.homMk f ≫ e.inv :=
        he ▸ e.unit
      have hη : Nonempty ((ObjectProperty.homMk (𝟙 C) :
          (⟨C, inferInstance⟩ : QCat.{u}) ⟶ ⟨C, inferInstance⟩) ≅
          ObjectProperty.homMk (f ≫ e.inv.hom)) := ⟨hunit⟩
      exact ((areNaturallyEquivalent_iff_nonempty_qcat_iso (𝟙 C) (f ≫ e.inv.hom)).2 hη).symm
    have hgf : AreNaturallyEquivalent (e.inv.hom ≫ f) (𝟙 D) := by
      have hcounit : e.inv ≫ ObjectProperty.homMk f ≅ 𝟙 (⟨D, inferInstance⟩ : QCat.{u}) :=
        he ▸ e.counit
      have hε : Nonempty ((ObjectProperty.homMk (e.inv.hom ≫ f) :
          (⟨D, inferInstance⟩ : QCat.{u}) ⟶ ⟨D, inferInstance⟩) ≅
          ObjectProperty.homMk (𝟙 D)) := ⟨hcounit⟩
      exact (areNaturallyEquivalent_iff_nonempty_qcat_iso (e.inv.hom ≫ f) (𝟙 D)).2 hε
    refine Function.bijective_iff_has_inverse.2
      ⟨joyalHomotopyPre e.inv.hom Z, fun q ↦ ?_, fun q ↦ ?_⟩
    · refine Quotient.inductionOn q fun u ↦ ?_
      simp only [joyalHomotopyPre_mk, joyalHomotopy_mk_eq_iff, ← Category.assoc]
      simpa using hgf.whiskerRight u
    · refine Quotient.inductionOn q fun u ↦ ?_
      simp only [joyalHomotopyPre_mk, joyalHomotopy_mk_eq_iff, ← Category.assoc]
      simpa using hfg.whiskerRight u

/-- A morphism `f : K ⟶ L` of simplicial sets lies in `joyalWeakEquivalences` iff
`mapHomotopyCategory ((MonoidalClosed.pre f).app Z)` is an equivalence of categories for every
quasicategory `Z`. -/
theorem joyalWeakEquivalences_iff_isEquivalence_mapHomotopyCategory
    ⦃K L : SSet.{u}⦄ (f : K ⟶ L) :
    joyalWeakEquivalences f ↔
      ∀ (Z : SSet.{u}) [Quasicategory Z],
        (mapHomotopyCategory ((MonoidalClosed.pre f).app Z)).IsEquivalence :=
  joyalWeakEquivalences_iff_isEquivalence_mapHomotopyCategory_pre f

/-- Weak equivalences in `SSet.modelCategoryJoyal` coincide with maps inducing equivalences on
homotopy categories of functor quasicategories `ho Fun(-, Z)`. -/
theorem modelCategoryJoyal_weakEquivalences_iff_isEquivalence_mapHomotopyCategory
    ⦃K L : SSet.{u}⦄ (f : K ⟶ L) :
    @weakEquivalences SSet.{u} _ SSet.modelCategoryJoyal.categoryWithWeakEquivalences _ _ f ↔
      ∀ (Z : SSet.{u}) [Quasicategory Z],
        (mapHomotopyCategory ((MonoidalClosed.pre f).app Z)).IsEquivalence := by
  rw [modelCategoryJoyal_weakEquivalences]
  exact joyalWeakEquivalences_iff_isEquivalence_mapHomotopyCategory f

/-- Between quasicategories, weak equivalences in `SSet.modelCategoryJoyal` coincide with
categorical equivalences (`SSet.IsCategoricalEquivalenceMap`). -/
theorem modelCategoryJoyal_weakEquivalences_iff_isCategoricalEquivalenceMap
    ⦃C D : SSet.{u}⦄ [Quasicategory C] [Quasicategory D] (f : C ⟶ D) :
    @weakEquivalences SSet.{u} _ SSet.modelCategoryJoyal.categoryWithWeakEquivalences _ _ f ↔
      SSet.IsCategoricalEquivalenceMap f := by
  rw [modelCategoryJoyal_weakEquivalences]
  exact joyalWeakEquivalences_iff_isCategoricalEquivalenceMap f

end WeakEquivalenceCharacterizations

end SSet
