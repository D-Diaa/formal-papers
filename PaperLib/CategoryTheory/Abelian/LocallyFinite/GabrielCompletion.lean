module

public import PaperLib.CategoryTheory.Abelian.LocallyFinite.SubobjectAB5
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Indization
public import Mathlib.CategoryTheory.Abelian.Subcategory

import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
import Mathlib.CategoryTheory.Generator.Indization
import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
import Mathlib.CategoryTheory.Preadditive.LeftExact
import Mathlib.Order.Bounds.OrderIso
import TauCeti.CategoryTheory.Subobject.Equivalence
import TauCeti.CategoryTheory.Subobject.Image

/-!
# Subobject-Closed Embeddings, Indization, and Gabriel's Lex Completion

This module develops transfer of chain conditions, well-poweredness, subobject LUBs, `(AB5)`, and
local Noetherianity/local finiteness along fully faithful monomorphism-preserving functors with
subobject-closed essential image (`Functor.subobjectOrderIsoOfEssImage`), the equivalence
`Ind D ≌ (Dᵒᵖ ⥤ₗ AddCommGrpCat)` and `Ind.noetherianEquivalence`, and Gabriel's left-exact
completion `GabrielCompletion.{w} A = (NoetherianSmallModel.{w} A)ᵒᵖ ⥤ₗ AddCommGrpCat.{w}` with
its exact fully faithful subobject-closed embedding `gabrielLexFunctor` and equivalence on
Noetherian objects `gabrielNoetherianEquivalence`.

## Main declarations

- `CategoryTheory.Functor.subobjectOrderIsoOfEssImage`,
  `CategoryTheory.Functor.isLocallyNoetherianAbelian_of_essImage`,
  `CategoryTheory.Functor.isLocallyFiniteAbelian_of_essImage`: subobject order isomorphism and
  chain-condition transfer across subobject-closed embeddings and functor-category whiskering.
- `CategoryTheory.indEquivLeftExactAddCommGrp`,
  `CategoryTheory.Ind.instIsClosedUnderSubobjectsEssImageYoneda`,
  `CategoryTheory.Ind.instIsLocallyNoetherianCat`, `CategoryTheory.Ind.instIsLocallyFiniteCat`,
  `CategoryTheory.Ind.mem_essImage_yoneda_of_isNoetherianObject`,
  `CategoryTheory.Ind.noetherianEquivalence`: `Ind` completion of small Noetherian and length
  abelian categories.
- `CategoryTheory.NoetherianSmallModel`, `CategoryTheory.GabrielCompletion`,
  `CategoryTheory.gabrielIndFunctor`, `CategoryTheory.gabrielLexFunctor`,
  `CategoryTheory.gabrielNoetherianEquivalence`: Gabriel's completion `Lex((Noeth A)ᵒᵖ, Ab)`
  and exact subobject-closed embedding for locally Noetherian abelian categories with subobject
  LUBs and `(AB5)`.
-/

@[expose] public section

universe w v u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor Opposite ZeroObject

namespace CategoryTheory

/-! ### Subobject-closed embeddings, Ind, and Gabriel's Lex completion -/

section SubobjectClosedEmbeddingsAndInd

section SubobjectClosedEmbedding

variable {C : Type*} [Category* C] {D : Type*} [Category* D]

/-- A fully faithful monomorphism-preserving functor `F : C ⥤ D` whose essential image is closed
under subobjects induces an order isomorphism `Subobject X ≃o Subobject (F.obj X)`. -/
noncomputable def Functor.subobjectOrderIsoOfEssImage (F : C ⥤ D) [F.Full] [F.Faithful]
    [F.PreservesMonomorphisms] [F.essImage.IsClosedUnderSubobjects] (X : C) :
    Subobject X ≃o Subobject (F.obj X) :=
  OrderIso.ofSurjective
    { toFun S := Subobject.mk (F.map S.arrow)
      inj' S₁ S₂ h := le_antisymm
        (Subobject.le_of_comm (F.preimage (Subobject.ofMkLEMk _ _ h.le))
          (F.map_injective (by simp)))
        (Subobject.le_of_comm (F.preimage (Subobject.ofMkLEMk _ _ h.ge))
          (F.map_injective (by simp)))
      map_rel_iff' {S₁ S₂} :=
        ⟨fun h ↦ Subobject.le_of_comm (F.preimage (Subobject.ofMkLEMk _ _ h))
          (F.map_injective (by simp)),
         fun h ↦ Subobject.mk_le_mk_of_comm (F.map (Subobject.ofLE S₁ S₂ h))
          (by rw [← F.map_comp, Subobject.ofLE_arrow])⟩ }
    fun T ↦ by
      have hT : F.essImage (T : D) := F.essImage.prop_of_mono T.arrow (F.obj_mem_essImage X)
      let m : hT.witness ⟶ X := F.preimage (hT.getIso.hom ≫ T.arrow)
      have : Mono (F.map m) := by rw [F.map_preimage]; exact mono_comp _ _
      have : Mono m := ⟨fun g₁ g₂ hg ↦ F.map_injective ((cancel_mono (F.map m)).mp
        (by simpa only [F.map_comp] using F.congr_map hg))⟩
      refine ⟨Subobject.mk m, ?_⟩
      have hm : (F.mapIso (Subobject.underlyingIso m) ≪≫ hT.getIso).hom ≫ T.arrow =
          F.map (Subobject.mk m).arrow := by
        dsimp; rw [Category.assoc, ← F.map_preimage (hT.getIso.hom ≫ T.arrow), ← F.map_comp,
          Subobject.underlyingIso_hom_comp_eq_mk]
      exact (Subobject.mk_eq_mk_of_comm (F.map (Subobject.mk m).arrow) T.arrow
        (F.mapIso (Subobject.underlyingIso m) ≪≫ hT.getIso) hm).trans (Subobject.mk_arrow T)

@[simp, grind =]
theorem Functor.subobjectOrderIsoOfEssImage_apply (F : C ⥤ D) [F.Full] [F.Faithful]
    [F.PreservesMonomorphisms] [F.essImage.IsClosedUnderSubobjects] (X : C) (S : Subobject X) :
    F.subobjectOrderIsoOfEssImage X S = Subobject.mk (F.map S.arrow) := rfl

@[simp, grind =]
theorem Functor.isNoetherianObject_obj_iff_of_essImage (F : C ⥤ D) [F.Full] [F.Faithful]
    [F.PreservesMonomorphisms] [F.essImage.IsClosedUnderSubobjects] (X : C) :
    IsNoetherianObject (F.obj X) ↔ IsNoetherianObject X := by
  simp only [IsNoetherianObject, ObjectProperty.is_iff, isNoetherianObject]
  exact ⟨fun _ ↦ (F.subobjectOrderIsoOfEssImage X).strictMono.wellFoundedGT,
    fun _ ↦ (F.subobjectOrderIsoOfEssImage X).symm.strictMono.wellFoundedGT⟩

@[simp, grind =]
theorem Functor.isArtinianObject_obj_iff_of_essImage (F : C ⥤ D) [F.Full] [F.Faithful]
    [F.PreservesMonomorphisms] [F.essImage.IsClosedUnderSubobjects] (X : C) :
    IsArtinianObject (F.obj X) ↔ IsArtinianObject X := by
  simp only [IsArtinianObject, ObjectProperty.is_iff, isArtinianObject]
  exact ⟨fun _ ↦ (F.subobjectOrderIsoOfEssImage X).strictMono.wellFoundedLT,
    fun _ ↦ (F.subobjectOrderIsoOfEssImage X).symm.strictMono.wellFoundedLT⟩

@[simp, grind =]
theorem Functor.isFiniteLengthObject_obj_iff_of_essImage (F : C ⥤ D) [F.Full] [F.Faithful]
    [F.PreservesMonomorphisms] [F.essImage.IsClosedUnderSubobjects] (X : C) :
    IsFiniteLengthObject (F.obj X) ↔ IsFiniteLengthObject X := by
  rw [isFiniteLengthObject_iff, isFiniteLengthObject_iff, F.isArtinianObject_obj_iff_of_essImage,
    F.isNoetherianObject_obj_iff_of_essImage]

@[simp, grind =]
theorem Functor.isFGObject_obj_iff_of_essImage (F : C ⥤ D) [F.Full] [F.Faithful]
    [F.PreservesMonomorphisms] [F.essImage.IsClosedUnderSubobjects] (X : C) :
    IsFGObject (F.obj X) ↔ IsFGObject X :=
  (IsFGObject.iff_of_subobjectOrderIso (F.subobjectOrderIsoOfEssImage X)).symm

theorem Functor.wellPowered_of_essImage (F : C ⥤ D) [F.Full] [F.Faithful]
    [F.PreservesMonomorphisms] [F.essImage.IsClosedUnderSubobjects] [LocallySmall.{w} C]
    [LocallySmall.{w} D] [WellPowered.{w} D] : WellPowered.{w} C :=
  ⟨fun X ↦ small_of_injective (F.subobjectOrderIsoOfEssImage X).injective⟩

theorem Functor.hasSubobjectLUB_of_essImage (F : C ⥤ D) [F.Full] [F.Faithful]
    [F.PreservesMonomorphisms] [F.essImage.IsClosedUnderSubobjects]
    [∀ Y : D, HasSubobjectLUB Y] (X : C) : HasSubobjectLUB X :=
  ⟨fun S ↦ by
    let e := F.subobjectOrderIsoOfEssImage X
    obtain ⟨U, hU⟩ := HasSubobjectLUB.exists_isLUB (e '' S)
    exact ⟨e.symm U, by rw [← OrderIso.isLUB_image (f := e)]; simpa [Set.image_image] using hU⟩⟩

theorem Functor.hasSubobjectAB5_of_essImage {A B : Type*} [Category* A] [Abelian A]
    [Category* B] [Abelian B] (F : A ⥤ B) [F.Full] [F.Faithful] [F.PreservesMonomorphisms]
    [F.essImage.IsClosedUnderSubobjects] [HasSubobjectAB5 B] : HasSubobjectAB5 A :=
  HasSubobjectAB5.of_orderIso F.obj F.subobjectOrderIsoOfEssImage

private lemma isLUB_pullback_of_essImage {A B : Type*} [Category* A]
    [Category* B] (F : A ⥤ B) [F.Full] [F.Faithful] [F.PreservesMonomorphisms]
    [F.essImage.IsClosedUnderSubobjects] {PA : ObjectProperty A} {PB : ObjectProperty B}
    [PB.IsClosedUnderIsomorphisms] (hPB : ∀ Z : A, PB (F.obj Z) ↔ PA Z) {X : A}
    (hlub : IsLUB {T : Subobject (F.obj X) | PB (T : B)} ⊤) :
    IsLUB {S : Subobject X | PA (S : A)} ⊤ := by
  let e := F.subobjectOrderIsoOfEssImage X
  have heTop : e ⊤ = ⊤ := top_unique (e.symm_apply_le.mp le_top)
  refine ⟨fun _ _ ↦ le_top, fun U hU ↦ e.le_iff_le.mp (heTop ▸ hlub.2 fun T hT ↦ ?_)⟩
  rw [← e.apply_symm_apply T]
  refine e.monotone (hU ((hPB _).mp (PB.prop_of_iso (Subobject.underlyingIso _)
    ((e.apply_symm_apply T).symm ▸ (show PB (T : B) from hT)))))

theorem Functor.isLocallyNoetherianAbelian_of_essImage {A B : Type*} [Category* A] [Abelian A]
    [Category* B] [Abelian B] (F : A ⥤ B) [F.Full] [F.Faithful] [F.PreservesMonomorphisms]
    [F.essImage.IsClosedUnderSubobjects] [IsLocallyNoetherianAbelian B] :
    IsLocallyNoetherianAbelian A where
  isLUB_isNoetherianObject X := isLUB_pullback_of_essImage F (PB := isNoetherianObject (C := B))
    (fun Z ↦ by
      simp only [← isNoetherianObject.is_iff]; exact F.isNoetherianObject_obj_iff_of_essImage Z)
    (by simpa only [← isNoetherianObject.is_iff] using
      IsLocallyNoetherianAbelian.isLUB_isNoetherianObject (F.obj X))

theorem Functor.isLocallyFiniteAbelian_of_essImage {A B : Type*} [Category* A] [Abelian A]
    [Category* B] [Abelian B] (F : A ⥤ B) [F.Full] [F.Faithful] [F.PreservesMonomorphisms]
    [F.essImage.IsClosedUnderSubobjects] [IsLocallyFiniteAbelian B] :
    IsLocallyFiniteAbelian A where
  isLUB_isFiniteLengthObject X := isLUB_pullback_of_essImage F (PB := isFiniteLengthObject (C := B))
    (fun Z ↦ F.isFiniteLengthObject_obj_iff_of_essImage Z)
    (IsLocallyFiniteAbelian.isLUB_isFiniteLengthObject (F.obj X))

/-- Composing a functor with an equivalence preserves subobject-closedness of `essImage`. -/
theorem Functor.isClosedUnderSubobjects_essImage_comp_equivalence {E : Type*} [Category* E]
    (F : C ⥤ D) [F.essImage.IsClosedUnderSubobjects] (e : D ≌ E) :
    (F ⋙ e.functor).essImage.IsClosedUnderSubobjects where
  prop_of_mono {Z Y} m _ hY := by
    obtain ⟨X, ⟨eY⟩⟩ := hY
    have _ : Mono (e.inverse.map (m ≫ eY.inv) ≫ e.unitIso.inv.app (F.obj X)) := mono_comp _ _
    obtain ⟨W, ⟨eW⟩⟩ := F.essImage.prop_of_mono
      (e.inverse.map (m ≫ eY.inv) ≫ e.unitIso.inv.app (F.obj X)) (F.obj_mem_essImage X)
    exact ⟨W, ⟨e.functor.mapIso eW ≪≫ e.counitIso.app Z⟩⟩

/-- Whiskering on the right by a monomorphism-preserving functor between categories with pullbacks
preserves monomorphisms, and preserves subobject-closedness of the essential image. -/
instance Functor.instPreservesMonomorphismsWhiskeringRight {J A B : Type*} [Category* J]
    [Category* A] [Category* B] [HasLimitsOfShape WalkingCospan A] (F : A ⥤ B)
    [F.PreservesMonomorphisms] :
    ((Functor.whiskeringRight J A B).obj F).PreservesMonomorphisms where
  preserves f _ :=
    have (j : J) : Mono ((((Functor.whiskeringRight J A B).obj F).map f).app j) :=
      have : Mono (f.app j) := inferInstanceAs (Mono (((evaluation J A).obj j).map f))
      F.map_mono (f.app j)
    NatTrans.mono_of_mono_app (((Functor.whiskeringRight J A B).obj F).map f)

instance Functor.instIsClosedUnderSubobjectsEssImageWhiskeringRight {J A B : Type*} [Category* J]
    [Category* A] [Category* B] [HasLimitsOfShape WalkingCospan B] (F : A ⥤ B) [F.Full]
    [F.Faithful] [F.essImage.IsClosedUnderSubobjects] :
    (((Functor.whiskeringRight J A B).obj F).essImage).IsClosedUnderSubobjects where
  prop_of_mono {K H} μ _ hH := by
    obtain ⟨G, ⟨eH⟩⟩ := hH
    have hK (j : J) : F.essImage (K.obj j) :=
      have : Mono ((μ ≫ eH.inv).app j) :=
        inferInstanceAs (Mono (((evaluation J B).obj j).map (μ ≫ eH.inv)))
      F.essImage.prop_of_mono ((μ ≫ eH.inv).app j) (F.obj_mem_essImage (G.obj j))
    exact ⟨F.essImage.lift K hK ⋙ F.toEssImage.inv,
      ⟨isoWhiskerLeft (F.essImage.lift K hK ⋙ F.toEssImage.inv) F.toEssImageCompι.symm ≪≫
        Functor.associator _ _ _ ≪≫
        isoWhiskerLeft (F.essImage.lift K hK) ((Functor.associator _ _ _).symm ≪≫
          isoWhiskerRight F.toEssImage.asEquivalence.counitIso F.essImage.ι) ≪≫
        ObjectProperty.liftCompιIso _ _ _⟩⟩

/-- Any left-exact epimorphism-preserving functor between abelian categories is right-exact. -/
theorem Functor.preservesFiniteColimits_of_preservesFiniteLimits_of_preservesEpimorphisms
    {A B : Type*} [Category* A] [Abelian A] [Category* B] [Abelian B] (G : A ⥤ B)
    [PreservesFiniteLimits G] [G.PreservesEpimorphisms] : PreservesFiniteColimits G := by
  have : G.Additive := Functor.additive_of_preserves_binary_products G
  rw [G.preservesFiniteColimits_iff_forall_exact_map_and_epi]
  exact fun S hS ↦ have := hS.epi_g
    ⟨(G.preservesFiniteLimits_iff_forall_exact_map_and_mono.mp inferInstance S hS).1, inferInstance⟩

end SubobjectClosedEmbedding

section SerreSubcategoryAndAbelianClosure

variable {A : Type*} [Category* A] [Abelian A]

/-- An isomorphism-closed object property containing zero and closed under binary biproducts in an
abelian category is closed under all finite products. -/
theorem ObjectProperty.isClosedUnderFiniteProducts_of_biprod (P : ObjectProperty A)
    [P.ContainsZero] [P.IsClosedUnderIsomorphisms]
    (hbiprod : ∀ ⦃X Y : A⦄, P X → P Y → P (X ⊞ Y)) : P.IsClosedUnderFiniteProducts := by
  have : P.IsClosedUnderBinaryProducts := ObjectProperty.IsClosedUnderLimitsOfShape.mk' <| by
    rintro _ ⟨F, hF⟩
    exact P.prop_of_iso (HasLimit.isoOfNatIso (diagramIsoPair F) ≪≫ (biprod.isoProd _ _).symm).symm
      (hbiprod (hF ⟨WalkingPair.left⟩) (hF ⟨WalkingPair.right⟩))
  exact ObjectProperty.IsClosedUnderFiniteProducts.mk'

instance ObjectProperty.instIsClosedUnderFiniteProductsOfIsSerreClass (P : ObjectProperty A)
    [P.IsSerreClass] : P.IsClosedUnderFiniteProducts :=
  ObjectProperty.isClosedUnderFiniteProducts_of_biprod P fun _ _ hX hY ↦ P.prop_biprod hX hY

instance ObjectProperty.instIsClosedUnderSubobjectsEssImageι (P : ObjectProperty A)
    [P.IsClosedUnderSubobjects] : P.ι.essImage.IsClosedUnderSubobjects where
  prop_of_mono {Z _Y} m _ hY :=
    let ⟨W, ⟨eW⟩⟩ := hY; ⟨⟨Z, P.prop_of_mono (m ≫ eW.inv) W.2⟩, ⟨Iso.refl Z⟩⟩

noncomputable instance ObjectProperty.instPreservesFiniteLimitsι (P : ObjectProperty A)
    [P.ContainsZero] [P.IsClosedUnderKernels] [P.IsClosedUnderCokernels]
    [P.IsClosedUnderFiniteProducts] : PreservesFiniteLimits P.ι :=
  have := P.preservesKernels_ι; Functor.preservesFiniteLimits_of_preservesKernels P.ι

noncomputable instance ObjectProperty.instPreservesFiniteColimitsι (P : ObjectProperty A)
    [P.ContainsZero] [P.IsClosedUnderKernels] [P.IsClosedUnderCokernels]
    [P.IsClosedUnderFiniteProducts] : PreservesFiniteColimits P.ι :=
  have := P.preservesCokernels_ι; Functor.preservesFiniteColimits_of_preservesCokernels P.ι

instance ObjectProperty.instIsNoetherianAbelianCatFullSubcategory :
    IsNoetherianAbelianCat (isNoetherianObject (C := A)).FullSubcategory where
  isNoetherianObject M := ((isNoetherianObject (C := A)).ι.isNoetherianObject_obj_iff_of_essImage
    M).mp ((isNoetherianObject.is_iff M.1).mpr M.2)

instance ObjectProperty.instIsLengthAbelianCatNoetherianOfLocallyFinite [IsLocallyFiniteAbelian A] :
    IsLengthAbelianCat (isNoetherianObject (C := A)).FullSubcategory where
  isFiniteLengthObject M :=
    ((isNoetherianObject (C := A)).ι.isFiniteLengthObject_obj_iff_of_essImage M).mp
      ((IsLocallyFiniteAbelian.isFiniteLengthObject_iff_isNoetherianObject M.1).mpr
        ((isNoetherianObject.is_iff M.1).mpr M.2))

end SerreSubcategoryAndAbelianClosure

section IndAndLeftExactAddCommGrp

section Equiv

variable (D : Type w) [SmallCategory D] [Abelian D]

attribute [local instance] HasFiniteBiproducts.of_hasFiniteProducts in
/-- Canonical equivalence `Ind D ≌ (Dᵒᵖ ⥤ₗ AddCommGrpCat.{w})` for a small abelian category `D`. -/
noncomputable def indEquivLeftExactAddCommGrp : Ind D ≌ (Dᵒᵖ ⥤ₗ AddCommGrpCat.{w}) :=
  (Ind.leftExactFunctorEquivalence D).trans
    (AddCommGrpCat.leftExactFunctorForgetEquivalence Dᵒᵖ).symm

noncomputable instance instHasFiniteProductsLeftExactAddCommGrp :
    HasFiniteProducts (Dᵒᵖ ⥤ₗ AddCommGrpCat.{w}) :=
  ⟨fun _ ↦ Adjunction.hasLimitsOfShape_of_equivalence (indEquivLeftExactAddCommGrp D).inverse⟩

/-- For any small abelian category `D`, `Dᵒᵖ ⥤ₗ AddCommGrpCat.{w}` is abelian. -/
noncomputable instance instAbelianLeftExactAddCommGrp : Abelian (Dᵒᵖ ⥤ₗ AddCommGrpCat.{w}) :=
  abelianOfEquivalence (indEquivLeftExactAddCommGrp D).inverse

/-- For any small abelian category `D`, `Dᵒᵖ ⥤ₗ AddCommGrpCat.{w}` is `w`-Grothendieck abelian. -/
instance instIsGrothendieckAbelianLeftExactAddCommGrp :
    IsGrothendieckAbelian.{w} (Dᵒᵖ ⥤ₗ AddCommGrpCat.{w}) :=
  IsGrothendieckAbelian.of_equivalence (indEquivLeftExactAddCommGrp D)

end Equiv

section IndProperties

variable {D : Type w} [SmallCategory D] [Abelian D]

private lemma comp_cokernel_π_mk {B : Type*} [Category* B] [Abelian B] {Z Y : B} (f : Z ⟶ Y)
    [Mono f] : f ≫ cokernel.π (Subobject.mk f).arrow = 0 := by
  rw [← cancel_epi (Subobject.underlyingIso f).hom, comp_zero,
    Subobject.underlyingIso_hom_comp_eq_mk_assoc, cokernel.condition]

/-- When `D` is a small Noetherian abelian category, the Yoneda embedding `Ind.yoneda : D ⥤ Ind D`
has subobject-closed essential image. -/
instance Ind.instIsClosedUnderSubobjectsEssImageYoneda [IsNoetherianAbelianCat D] :
    (Ind.yoneda (C := D)).essImage.IsClosedUnderSubobjects where
  prop_of_mono {Z Y} m _ hY := by
    obtain ⟨d, ⟨eY⟩⟩ := hY
    let m' : Z ⟶ Ind.yoneda.obj d := m ≫ eY.inv
    let I : Type w := Z.presentation.I
    let G : I ⥤ D := Z.presentation.F
    let eZ : colimit (G ⋙ Ind.yoneda) ≅ Z := Ind.colimitPresentationCompYoneda Z
    let g (i : I) : G.obj i ⟶ d :=
      Ind.yoneda.preimage (colimit.ι (G ⋙ Ind.yoneda) i ≫ eZ.hom ≫ m')
    let S (i : I) : Subobject d := imageSubobject (g i)
    have hdir : Directed (· ≤ ·) S := fun i₁ i₂ ↦ by
      let k : I := IsFiltered.max i₁ i₂
      have hk (i : I) (φ : i ⟶ k) : G.map φ ≫ g k = g i := Ind.yoneda.map_injective <| by
        have hw := colimit.w (G ⋙ Ind.yoneda) φ; dsimp at hw; simp [g, ← Category.assoc, hw]
      exact ⟨k,
        by simpa only [S, ← hk i₁ (IsFiltered.leftToMax i₁ i₂)] using imageSubobject_comp_le _ _,
        by simpa only [S, ← hk i₂ (IsFiltered.rightToMax i₁ i₂)] using imageSubobject_comp_le _ _⟩
    have : WellFoundedGT (Subobject d) := isNoetherianObject.prop_of_is d
    have : Nonempty I := IsFiltered.nonempty
    obtain ⟨_, hmax⟩ := exists_maximal_of_wellFoundedGT (· ∈ Set.range S) (Set.range_nonempty S)
    obtain ⟨i₀, rfl⟩ := hmax.1
    have hle_max (i : I) : S i ≤ S i₀ :=
      let ⟨k, hi₀k, hik⟩ := hdir i₀ i; hik.trans (hmax.eq_of_ge ⟨k, rfl⟩ hi₀k).le
    let u : (S i₀ : D) ⟶ d := (S i₀).arrow
    have heq : Subobject.mk (Ind.yoneda.map u) = Subobject.mk m' := by
      refine le_antisymm ?_ ?_
      · refine (Subobject.mk_le_iff_factors _ _).mpr
          (Subobject.factors_of_comp_cokernel_π_eq_zero _ _ ?_)
        rw [← cancel_epi (Ind.yoneda.map (factorThruImageSubobject (g i₀))), comp_zero,
          ← Functor.map_comp_assoc, imageSubobject_arrow_comp]
        simp [g, m', Category.assoc, comp_cokernel_π_mk]
      · refine (Subobject.mk_le_iff_factors _ _).mpr
          (Subobject.factors_of_comp_cokernel_π_eq_zero _ _ ?_)
        rw [← cancel_epi eZ.hom, comp_zero]
        refine colimit.hom_ext fun i ↦ ?_
        have hfac : g i =
            (factorThruImageSubobject (g i) ≫ Subobject.ofLE _ _ (hle_max i)) ≫ u := by
          rw [Category.assoc, Subobject.ofLE_arrow, imageSubobject_arrow_comp]
        have hgi : colimit.ι (G ⋙ Ind.yoneda) i ≫ eZ.hom ≫ m' = Ind.yoneda.map (g i) := by simp [g]
        rw [comp_zero, ← Category.assoc (eZ.hom), ← Category.assoc (colimit.ι _ i), hgi, hfac,
          Functor.map_comp_assoc, comp_cokernel_π_mk, comp_zero]
    exact ⟨(S i₀ : D), ⟨Subobject.isoOfMkEqMk (Ind.yoneda.map u) m' heq⟩⟩

/-- When `D` is a small Noetherian abelian category, `Ind D` is locally Noetherian. -/
instance Ind.instIsLocallyNoetherianCat [IsNoetherianAbelianCat D] :
    IsLocallyNoetherianCat.{w} (Ind D) :=
  IsLocallyNoetherianCat.of_isSeparating_family
    (fun d ↦ (Ind.yoneda.isNoetherianObject_obj_iff_of_essImage d).mpr inferInstance)
    Ind.isSeparating_range_yoneda

/-- When `D` is a small length category, `Ind D` is locally finite. -/
instance Ind.instIsLocallyFiniteCat [IsLengthAbelianCat D] : IsLocallyFiniteCat.{w} (Ind D) :=
  IsLocallyFiniteCat.of_isSeparating_family
    (fun d ↦ (Ind.yoneda.isFiniteLengthObject_obj_iff_of_essImage d).mpr inferInstance)
    Ind.isSeparating_range_yoneda

/-- Every Noetherian object of `Ind D` lies in `(Ind.yoneda (C := D)).essImage` when `D` is
Noetherian. -/
theorem Ind.mem_essImage_yoneda_of_isNoetherianObject [IsNoetherianAbelianCat D] (M : Ind D)
    [IsNoetherianObject M] : (Ind.yoneda (C := D)).essImage M := by
  let S : Set (Subobject M) := {U | ∃ (d : D) (p : Ind.yoneda.obj d ⟶ (U : Ind D)), Epi p}
  have hbot : (⊥ : Subobject M) ∈ S := ⟨0, 0, ⟨fun g₁ g₂ _ ↦
    (IsZero.of_iso (isZero_zero (Ind D)) Subobject.botCoeIsoZero).eq_of_src g₁ g₂⟩⟩
  have hdir : DirectedOn (· ≤ ·) S := by
    rintro U₁ ⟨d₁, p₁, _⟩ U₂ ⟨d₂, p₂, _⟩
    let q : Ind.yoneda.obj d₁ ⨿ Ind.yoneda.obj d₂ ⟶ ((U₁ ⊔ U₂ : Subobject M) : Ind D) :=
      coprod.desc (p₁ ≫ Subobject.ofLE _ _ le_sup_left) (p₂ ≫ Subobject.ofLE _ _ le_sup_right)
    have hq_fac : coprod.map p₁ p₂ ≫
        coprod.desc (Subobject.ofLE U₁ (U₁ ⊔ U₂) le_sup_left)
          (Subobject.ofLE U₂ (U₁ ⊔ U₂) le_sup_right) = q := by ext <;> simp [q]
    have : Epi (coprod.map p₁ p₂) :=
      ⟨fun g₁ g₂ h ↦ by ext <;> [exact (cancel_epi p₁).mp (by simpa using coprod.inl ≫= h);
        exact (cancel_epi p₂).mp (by simpa using coprod.inr ≫= h)]⟩
    have : Epi q := hq_fac ▸ epi_comp _ _
    exact ⟨U₁ ⊔ U₂, ⟨d₁ ⨿ d₂, (PreservesColimitPair.iso Ind.yoneda d₁ d₂).symm.hom ≫ q,
      epi_comp _ _⟩, le_sup_left, le_sup_right⟩
  have : WellFoundedGT (Subobject M) := isNoetherianObject.prop_of_is M
  have : Nonempty S := ⟨⟨⊥, hbot⟩⟩
  obtain ⟨⟨U₀, d₀, p₀, _⟩, rfl⟩ :=
    (directedOn_iff_directed.mp hdir).exists_eq_top_of_unique_upperBound fun V hV ↦
      Subobject.eq_top_of_isSeparating_imageSubobject_le Ind.isSeparating_range_yoneda V
        (by rintro _ ⟨d⟩ f
            exact hV ⟨imageSubobject f, d, factorThruImageSubobject f, inferInstance⟩)
  have : IsIso (⊤ : Subobject M).arrow := (Subobject.isIso_arrow_iff_eq_top _).mpr rfl
  let p : Ind.yoneda.obj d₀ ⟶ M := p₀ ≫ (⊤ : Subobject M).arrow
  have : Epi p := epi_comp _ _
  obtain ⟨k, ⟨ek⟩⟩ := (Ind.yoneda (C := D)).essImage.prop_of_mono (kernel.ι p)
    (Ind.yoneda.obj_mem_essImage d₀)
  let f : k ⟶ d₀ := Ind.yoneda.preimage (ek.hom ≫ kernel.ι p)
  exact ⟨cokernel f, ⟨PreservesCokernel.iso Ind.yoneda f ≪≫
    cokernel.mapIso (Ind.yoneda.map f) (kernel.ι p) ek (Iso.refl _) (by simp [f]) ≪≫
    IsColimit.coconePointUniqueUpToIso (cokernelIsCokernel _)
      (Abelian.epiIsCokernelOfKernel _ (kernelIsKernel p))⟩⟩

end IndProperties

/-- When `D` is a small Noetherian abelian category, `Ind.yoneda` restricts to an equivalence
`D ≌ (isNoetherianObject (C := Ind D)).FullSubcategory`. -/
noncomputable def Ind.noetherianEquivalence (D : Type w) [SmallCategory D] [Abelian D]
    [IsNoetherianAbelianCat D] : D ≌ (isNoetherianObject (C := Ind D)).FullSubcategory :=
  let F : D ⥤ (isNoetherianObject (C := Ind D)).FullSubcategory :=
    ObjectProperty.lift (isNoetherianObject (C := Ind D)) Ind.yoneda fun d ↦
      (isNoetherianObject.is_iff _).mp
        ((Ind.yoneda.isNoetherianObject_obj_iff_of_essImage d).mpr inferInstance)
  have : F.EssSurj := ⟨fun ⟨M, hM⟩ ↦
    have : IsNoetherianObject M := (isNoetherianObject.is_iff M).mpr hM
    let ⟨d, ⟨ed⟩⟩ := Ind.mem_essImage_yoneda_of_isNoetherianObject M
    ⟨d, ⟨ObjectProperty.isoMk _ ed⟩⟩⟩
  have : F.IsEquivalence := {}
  F.asEquivalence

end IndAndLeftExactAddCommGrp

section GabrielCompletion

private lemma isLUB_subobjectMk_of_isColimit {B : Type*} [Category* B] [Abelian B]
    {J : Type*} [Category* J] {F : J ⥤ B} {c : Cocone F} (hc : IsColimit c) {Y : B}
    (f : c.pt ⟶ Y) [Mono f] [∀ j : J, Mono (c.ι.app j ≫ f)] :
    IsLUB (Set.range fun j ↦ Subobject.mk (c.ι.app j ≫ f)) (Subobject.mk f) := by
  refine ⟨fun _ ⟨j, hj⟩ ↦ hj ▸ Subobject.mk_le_mk_of_comm (c.ι.app j) rfl,
    fun V hV ↦ (Subobject.mk_le_iff_factors f V).mpr ?_⟩
  refine Subobject.factors_of_comp_cokernel_π_eq_zero V f (hc.hom_ext fun j ↦ ?_)
  have hfac : V.Factors (c.ι.app j ≫ f) := (Subobject.mk_le_iff_factors _ V).mp (hV ⟨j, rfl⟩)
  rw [comp_zero, ← Category.assoc, ← V.factorThru_arrow _ hfac, Category.assoc,
    cokernel.condition, comp_zero]

private lemma isLUB_mapCocone_subobjectMk {A B : Type*} [Category* A]
    [Category* B] [Abelian B] (G : A ⥤ B) [G.PreservesMonomorphisms]
    {J : Type*} [Preorder J] {X₀ : A} {v : J → Subobject X₀} {hv : Monotone v}
    (hc : IsColimit (G.mapCocone (Subobject.directedCocone v hv)))
    {Y : B} (f : G.obj X₀ ⟶ Y) [Mono f] :
    IsLUB (Set.range fun j ↦ Subobject.mk (G.map (v j).arrow ≫ f)) (Subobject.mk f) :=
  have : ∀ j : J, Mono ((G.mapCocone (Subobject.directedCocone v hv)).ι.app j ≫ f) :=
    fun j ↦ mono_comp (G.map (v j).arrow) f
  @isLUB_subobjectMk_of_isColimit B _ _ J _ _ (G.mapCocone (Subobject.directedCocone v hv)) hc Y f
    ‹_› ‹_›

variable (A : Type u) [Category.{v} A] [Abelian A] [LocallySmall.{w} A]
  [EssentiallySmall.{w} (isNoetherianObject (C := A)).FullSubcategory]

/-- Chosen `w`-small model of `(isNoetherianObject (C := A)).FullSubcategory`. -/
@[pp_with_univ]
def NoetherianSmallModel : Type w :=
  SmallModel.{w} (isNoetherianObject (C := A)).FullSubcategory

noncomputable instance instSmallCategoryNoetherianSmallModel :
    SmallCategory (NoetherianSmallModel.{w} A) :=
  inferInstanceAs
    (SmallCategory (SmallModel.{w} (isNoetherianObject (C := A)).FullSubcategory))

/-- Canonical equivalence `(isNoetherianObject (C := A)).FullSubcategory ≌
NoetherianSmallModel A`. -/
noncomputable def equivNoetherianSmallModel :
    (isNoetherianObject (C := A)).FullSubcategory ≌ NoetherianSmallModel.{w} A :=
  equivSmallModel.{w} (isNoetherianObject (C := A)).FullSubcategory

noncomputable instance instPreadditiveNoetherianSmallModel :
    Preadditive (NoetherianSmallModel.{w} A) :=
  .ofFullyFaithful (equivNoetherianSmallModel.{w} A).fullyFaithfulInverse

noncomputable instance instHasFiniteProductsNoetherianSmallModel :
    HasFiniteProducts (NoetherianSmallModel.{w} A) :=
  ⟨fun _ ↦ Adjunction.hasLimitsOfShape_of_equivalence (equivNoetherianSmallModel.{w} A).inverse⟩

noncomputable instance instAbelianNoetherianSmallModel : Abelian (NoetherianSmallModel.{w} A) :=
  abelianOfEquivalence (equivNoetherianSmallModel.{w} A).inverse

instance instIsNoetherianAbelianCatNoetherianSmallModel :
    IsNoetherianAbelianCat (NoetherianSmallModel.{w} A) :=
  (equivNoetherianSmallModel.{w} A).isNoetherianAbelianCat_iff.mp inferInstance

instance instIsLengthAbelianCatNoetherianSmallModel [IsLocallyFiniteAbelian A] :
    IsLengthAbelianCat (NoetherianSmallModel.{w} A) :=
  (equivNoetherianSmallModel.{w} A).isLengthAbelianCat_iff.mp inferInstance

/-- Gabriel's left-exact functor category completion `Lex((Noeth A)ᵒᵖ, Ab)`. -/
@[pp_with_univ]
abbrev GabrielCompletion : Type (w + 1) := (NoetherianSmallModel.{w} A)ᵒᵖ ⥤ₗ AddCommGrpCat.{w}

instance instIsLocallyNoetherianCatGabrielCompletion :
    IsLocallyNoetherianCat.{w} (GabrielCompletion.{w} A) :=
  (indEquivLeftExactAddCommGrp (NoetherianSmallModel.{w} A)).isLocallyNoetherianCat_iff.mp
    inferInstance

instance instIsLocallyFiniteCatGabrielCompletion [IsLocallyFiniteAbelian A] :
    IsLocallyFiniteCat.{w} (GabrielCompletion.{w} A) :=
  (indEquivLeftExactAddCommGrp (NoetherianSmallModel.{w} A)).isLocallyFiniteCat_iff.mp inferInstance

/-- Exact fully faithful inclusion `NoetherianSmallModel.{w} A ⥤ A`. -/
noncomputable def noetherianSmallModelInclusion : NoetherianSmallModel.{w} A ⥤ A :=
  (equivNoetherianSmallModel.{w} A).inverse ⋙ (isNoetherianObject (C := A)).ι

instance instFullNoetherianSmallModelInclusion : (noetherianSmallModelInclusion.{w} A).Full :=
  inferInstanceAs (((equivNoetherianSmallModel.{w} A).inverse ⋙ _).Full)

instance instFaithfulNoetherianSmallModelInclusion :
    (noetherianSmallModelInclusion.{w} A).Faithful :=
  inferInstanceAs (((equivNoetherianSmallModel.{w} A).inverse ⋙ _).Faithful)

noncomputable instance instPreservesFiniteLimitsNoetherianSmallModelInclusion :
    PreservesFiniteLimits (noetherianSmallModelInclusion.{w} A) := comp_preservesFiniteLimits _ _

noncomputable instance instPreservesFiniteColimitsNoetherianSmallModelInclusion :
    PreservesFiniteColimits (noetherianSmallModelInclusion.{w} A) :=
  comp_preservesFiniteColimits _ _

/-- Restricted Yoneda functor `A ⥤ ((NoetherianSmallModel.{w} A)ᵒᵖ ⥤ₗ Type w)`. -/
noncomputable def gabrielTypeFunctor : A ⥤ ((NoetherianSmallModel.{w} A)ᵒᵖ ⥤ₗ Type w) :=
  ObjectProperty.lift ObjectProperty.preservesFiniteLimits
    (ShrinkHoms.functor.{w} A ⋙ yoneda ⋙ (Functor.whiskeringLeft _ _ (Type w)).obj
      (noetherianSmallModelInclusion.{w} A ⋙ ShrinkHoms.functor.{w} A).op)
    fun _ ↦
      have := preservesFiniteLimits_op
        (noetherianSmallModelInclusion.{w} A ⋙ ShrinkHoms.functor.{w} A)
      comp_preservesFiniteLimits _ _

/-- Restricted Yoneda functor `A ⥤ Ind (NoetherianSmallModel.{w} A)`. -/
noncomputable def gabrielIndFunctor : A ⥤ Ind (NoetherianSmallModel.{w} A) :=
  gabrielTypeFunctor.{w} A ⋙ (Ind.leftExactFunctorEquivalence (NoetherianSmallModel.{w} A)).inverse

/-- Restricted Yoneda functor `A ⥤ GabrielCompletion.{w} A`. -/
noncomputable def gabrielLexFunctor : A ⥤ GabrielCompletion.{w} A :=
  gabrielIndFunctor.{w} A ⋙ (indEquivLeftExactAddCommGrp (NoetherianSmallModel.{w} A)).functor

/-- Compatibility of `gabrielIndFunctor.{w} A` with `Ind.inclusion`. -/
noncomputable def gabrielIndFunctorCompInclusion :
    gabrielIndFunctor.{w} A ⋙ Ind.inclusion (NoetherianSmallModel.{w} A) ≅
      ShrinkHoms.functor.{w} A ⋙ yoneda ⋙
        (Functor.whiskeringLeft _ _ (Type w)).obj
          (noetherianSmallModelInclusion.{w} A ⋙ ShrinkHoms.functor.{w} A).op := by
  let D := NoetherianSmallModel.{w} A
  have heq : (Ind.leftExactFunctorEquivalence D).functor ⋙ LeftExactFunctor.forget Dᵒᵖ (Type w) ≅
      Ind.inclusion D :=
    NatIso.ofComponents (fun _ ↦ Iso.refl _) fun _ ↦ by
      simp [Ind.leftExactFunctorEquivalence, Ind.inclusion]
  exact Functor.associator _ _ _ ≪≫ isoWhiskerLeft (gabrielTypeFunctor.{w} A)
    (isoWhiskerLeft _ heq.symm ≪≫ (Functor.associator _ _ _).symm ≪≫
      isoWhiskerRight (Ind.leftExactFunctorEquivalence D).counitIso _ ≪≫
      Functor.leftUnitor _) ≪≫ ObjectProperty.liftCompιIso _ _ _

/-- `gabrielIndFunctor.{w} A` preserves finite limits. -/
noncomputable instance instPreservesFiniteLimitsGabrielIndFunctor :
    PreservesFiniteLimits (gabrielIndFunctor.{w} A) :=
  have : PreservesFiniteLimits
      (gabrielIndFunctor.{w} A ⋙ Ind.inclusion (NoetherianSmallModel.{w} A)) :=
    preservesFiniteLimits_of_natIso (gabrielIndFunctorCompInclusion.{w} A).symm
  preservesFiniteLimits_of_reflects_of_preserves (gabrielIndFunctor.{w} A)
    (Ind.inclusion (NoetherianSmallModel.{w} A))

/-- `gabrielLexFunctor.{w} A` preserves finite limits. -/
noncomputable instance instPreservesFiniteLimitsGabrielLexFunctor :
    PreservesFiniteLimits (gabrielLexFunctor.{w} A) := comp_preservesFiniteLimits _ _

instance instAdditiveGabrielIndFunctor : (gabrielIndFunctor.{w} A).Additive :=
  Functor.additive_of_preserves_binary_products _

instance instAdditiveGabrielLexFunctor : (gabrielLexFunctor.{w} A).Additive :=
  Functor.additive_of_preserves_binary_products _

/-- Restriction of `gabrielIndFunctor.{w} A` to `NoetherianSmallModel.{w} A` identifies with
`Ind.yoneda`. -/
noncomputable def noetherianSmallModelInclusionCompGabrielInd :
    noetherianSmallModelInclusion.{w} A ⋙ gabrielIndFunctor.{w} A ≅
      Ind.yoneda (C := NoetherianSmallModel.{w} A) := by
  let D := NoetherianSmallModel.{w} A
  let jS := noetherianSmallModelInclusion.{w} A ⋙ ShrinkHoms.functor.{w} A
  let yIso : jS ⋙ yoneda ⋙ (Functor.whiskeringLeft _ _ (Type w)).obj jS.op ≅ yoneda :=
    NatIso.ofComponents
      (fun d₁ ↦ NatIso.ofComponents
        (fun d₂ ↦ Equiv.toIso ⟨jS.preimage, jS.map,
          fun _ ↦ jS.map_preimage _, fun _ ↦ jS.preimage_map _⟩)
        fun {d₂ d₂'} φ ↦ by
          ext f; exact jS.map_injective (by
            change jS.map (jS.preimage (jS.map φ.unop ≫ f)) = jS.map (φ.unop ≫ jS.preimage f)
            rw [jS.map_preimage, jS.map_comp, jS.map_preimage]))
      fun {d₁ d₁'} ψ ↦ by
        ext d₂ f; exact jS.map_injective (by
          change jS.map (jS.preimage (f ≫ jS.map ψ)) = jS.map (jS.preimage f ≫ ψ)
          rw [jS.map_preimage, jS.map_comp, jS.map_preimage])
  let e : (noetherianSmallModelInclusion.{w} A ⋙ gabrielIndFunctor.{w} A) ⋙ Ind.inclusion D ≅
      Ind.yoneda ⋙ Ind.inclusion D :=
    Functor.associator _ _ _ ≪≫ isoWhiskerLeft _ (gabrielIndFunctorCompInclusion.{w} A) ≪≫
      (Functor.associator _ _ _).symm ≪≫ yIso ≪≫ Ind.yonedaCompInclusion.symm
  refine NatIso.ofComponents
    (fun d ↦ (Functor.FullyFaithful.ofFullyFaithful (Ind.inclusion D)).preimageIso (e.app d))
    fun {d₁ d₂} φ ↦ (Ind.inclusion D).map_injective ?_
  have hIso (d) : (Ind.inclusion D).map ((Functor.FullyFaithful.ofFullyFaithful
      (Ind.inclusion D)).preimageIso (e.app d)).hom = e.hom.app d := by simp
  rw [Functor.map_comp, Functor.map_comp, hIso d₁, hIso d₂]
  exact e.hom.naturality φ

/-- Under `HasSubobjectAB5 A`, `gabrielIndFunctor.{w} A` sends any `w`-small nonempty directed
subobject union cocone in `A` to a colimit cocone in `Ind (NoetherianSmallModel.{w} A)`. -/
noncomputable def gabrielIndFunctorIsColimitDirectedCocone [HasSubobjectAB5 A]
    {J : Type w} [Preorder J] [Nonempty J] [IsDirectedOrder J] {X : A}
    (v : J → Subobject X) (hv : Monotone v) (hlub : IsLUB (Set.range v) ⊤) :
    IsColimit ((gabrielIndFunctor.{w} A).mapCocone (Subobject.directedCocone v hv)) := by
  let D := NoetherianSmallModel.{w} A
  let jS := noetherianSmallModelInclusion.{w} A ⋙ ShrinkHoms.functor.{w} A
  let R : A ⥤ (Dᵒᵖ ⥤ Type w) :=
    ShrinkHoms.functor.{w} A ⋙ yoneda ⋙ (Functor.whiskeringLeft _ _ (Type w)).obj jS.op
  refine isColimitOfReflects (Ind.inclusion D) ?_
  have hc_iso : (Cocone.precompose (isoWhiskerLeft (Subobject.directedDiagram v hv)
      (gabrielIndFunctorCompInclusion.{w} A)).inv).obj
      ((Ind.inclusion D).mapCocone ((gabrielIndFunctor.{w} A).mapCocone
        (Subobject.directedCocone v hv))) ≅ R.mapCocone (Subobject.directedCocone v hv) :=
    Cocone.ext ((gabrielIndFunctorCompInclusion.{w} A).app X) fun j ↦ by
      dsimp [R, jS]
      change (gabrielIndFunctorCompInclusion.{w} A).inv.app _ ≫
          ((gabrielIndFunctor.{w} A ⋙ Ind.inclusion D).map (v j).arrow ≫
            (gabrielIndFunctorCompInclusion.{w} A).hom.app X) = R.map (v j).arrow
      rw [(gabrielIndFunctorCompInclusion.{w} A).hom.naturality (v j).arrow,
        Iso.inv_hom_id_app_assoc]
  refine (IsColimit.equivOfNatIsoOfIso
    (isoWhiskerLeft (Subobject.directedDiagram v hv) (gabrielIndFunctorCompInclusion.{w} A))
    ((Ind.inclusion D).mapCocone ((gabrielIndFunctor.{w} A).mapCocone
      (Subobject.directedCocone v hv)))
    (R.mapCocone (Subobject.directedCocone v hv)) hc_iso).symm ?_
  refine evaluationJointlyReflectsColimits _ fun d ↦ ?_
  refine Types.FilteredColimit.isColimitOf' _ _ (fun fS ↦ ?_) (fun j g₁ g₂ h ↦ ?_)
  · let M : A := (noetherianSmallModelInclusion.{w} A).obj d.unop
    have : IsNoetherianObject M :=
      (isNoetherianObject.is_iff M).mpr ((equivNoetherianSmallModel.{w} A).inverse.obj d.unop).2
    let f : M ⟶ X := (ShrinkHoms.functor.{w} A).preimage fS
    obtain ⟨j, g, hg⟩ := IsFGObject.exists_factors_of_isLUB_top hv.directed_le hlub f
    refine ⟨j, (ShrinkHoms.functor.{w} A).map g, ((ShrinkHoms.functor.{w} A).map_preimage
      fS).symm.trans ((congrArg (ShrinkHoms.functor.{w} A).map hg.symm).trans
        ((ShrinkHoms.functor.{w} A).map_comp g (v j).arrow))⟩
  · refine ⟨j, 𝟙 j, ?_⟩
    rw [Functor.map_id, ConcreteCategory.id_apply, ConcreteCategory.id_apply]
    exact (cancel_mono ((ShrinkHoms.functor.{w} A).map (v j).arrow)).mp h

section GabrielMainTheorem

variable [∀ Z : A, HasSubobjectLUB Z] [HasSubobjectAB5 A] [IsLocallyNoetherianAbelian A]

private noncomputable def noetherianModelIso (M : A) (hM : isNoetherianObject M) :
    (noetherianSmallModelInclusion.{w} A).obj
      ((equivNoetherianSmallModel.{w} A).functor.obj ⟨M, hM⟩) ≅ M :=
  (isNoetherianObject (C := A)).ι.mapIso
    ((equivNoetherianSmallModel.{w} A).unitIso.app ⟨M, hM⟩).symm

omit [LocallySmall.{w} A] [EssentiallySmall.{w} (isNoetherianObject (C := A)).FullSubcategory]
  [∀ Z : A, HasSubobjectLUB Z] [HasSubobjectAB5 A] in
private lemma serreNoetherian_isLUB (X : A)
    [Small.{w} {S : Subobject X // isNoetherianObject (S : A)}] :
    IsLUB (Set.range (SerreSubobject.toSubobject.{w}
      (P := isNoetherianObject (C := A)) (X := X))) ⊤ := by
  rw [SerreSubobject.range_toSubobject]
  simpa only [← isNoetherianObject.is_iff] using
    IsLocallyNoetherianAbelian.isLUB_isNoetherianObject X

instance instFaithfulGabrielIndFunctor : (gabrielIndFunctor.{w} A).Faithful where
  map_injective {X Y} f₁ f₂ h := by
    refine (isLocallyNoetherianAbelian_iff_isSeparating.mp inferInstance) f₁ f₂ fun M hM u ↦ ?_
    let d := (equivNoetherianSmallModel.{w} A).functor.obj ⟨M, hM⟩
    let e := noetherianModelIso.{w} A M hM
    have hT : (gabrielTypeFunctor.{w} A).map f₁ = (gabrielTypeFunctor.{w} A).map f₂ :=
      (Ind.leftExactFunctorEquivalence (NoetherianSmallModel.{w} A)).inverse.map_injective h
    have happ := ConcreteCategory.congr_hom
      (congr_app ((LeftExactFunctor.forget _ _).congr_map hT) (op d))
      ((ShrinkHoms.functor.{w} A).map (e.hom ≫ u))
    change (ShrinkHoms.functor.{w} A).map (e.hom ≫ u) ≫ (ShrinkHoms.functor.{w} A).map f₁ =
      (ShrinkHoms.functor.{w} A).map (e.hom ≫ u) ≫ (ShrinkHoms.functor.{w} A).map f₂ at happ
    rw [← Functor.map_comp, ← Functor.map_comp] at happ
    exact (cancel_epi e.hom).mp (by
      simpa only [Category.assoc] using (ShrinkHoms.functor.{w} A).map_injective happ)

instance instFullGabrielIndFunctor : (gabrielIndFunctor.{w} A).Full where
  map_surjective {X Y} ψ := by
    have hsmall (d : NoetherianSmallModel.{w} A)
        (α : (gabrielIndFunctor.{w} A).obj ((noetherianSmallModelInclusion.{w} A).obj d) ⟶
          (gabrielIndFunctor.{w} A).obj Y) :
        ∃ g : (noetherianSmallModelInclusion.{w} A).obj d ⟶ Y,
          (gabrielIndFunctor.{w} A).map g = α := by
      let eInd := Ind.leftExactFunctorEquivalence (NoetherianSmallModel.{w} A)
      let η := (eInd.fullyFaithfulInverse.preimage α).hom
      let gS := η.app (op d) (𝟙 _)
      let g : (noetherianSmallModelInclusion.{w} A).obj d ⟶ Y :=
        (ShrinkHoms.functor.{w} A).preimage gS
      have hgS : (ShrinkHoms.functor.{w} A).map g = gS := (ShrinkHoms.functor.{w} A).map_preimage gS
      refine ⟨g, Eq.trans (congrArg eInd.inverse.map <| (LeftExactFunctor.forget _ _).map_injective
        <| NatTrans.ext <| funext fun d' ↦ ConcreteCategory.hom_ext _ _ fun φS ↦ ?_)
        (eInd.fullyFaithfulInverse.map_preimage α)⟩
      let jS := noetherianSmallModelInclusion.{w} A ⋙ ShrinkHoms.functor.{w} A
      let φ : d'.unop ⟶ d := jS.preimage φS
      have hφ : jS.map φ = φS := jS.map_preimage φS
      have hLHS : ((gabrielTypeFunctor.{w} A).map g).hom.app d' φS =
          (ShrinkHoms.functor.{w} A).map ((noetherianSmallModelInclusion.{w} A).map φ ≫ g) := by
        change φS ≫ (ShrinkHoms.functor.{w} A).map g = _
        rw [← hφ, Functor.comp_map, ← Functor.map_comp]
      have hnat := ConcreteCategory.congr_hom (η.naturality φ.op) (𝟙 (jS.obj d))
      change η.app (op d'.unop) (jS.map φ ≫ 𝟙 (jS.obj d)) = jS.map φ ≫ gS at hnat
      rw [Category.comp_id, hφ] at hnat
      have hRHS : η.app d' φS =
          (ShrinkHoms.functor.{w} A).map ((noetherianSmallModelInclusion.{w} A).map φ ≫ g) := by
        change η.app (op d'.unop) φS = _
        rw [hnat, ← hφ, Functor.comp_map, ← hgS, ← Functor.map_comp]
      exact hLHS.trans hRHS.symm
    have : Small.{w} {S : Subobject X // isNoetherianObject (S : A)} :=
      Subobject.small_subtype_of_essentiallySmall (isNoetherianObject (C := A)) X
    let IX := SerreSubobject.{w} (isNoetherianObject (C := A)) X
    have hlubX := serreNoetherian_isLUB.{w} A X
    have hex (S : IX) : ∃ gS : (S.toSubobject : A) ⟶ Y,
        (gabrielIndFunctor.{w} A).map gS =
          (gabrielIndFunctor.{w} A).map S.toSubobject.arrow ≫ ψ := by
      let e := noetherianModelIso.{w} A (S.toSubobject : A) S.prop_obj
      obtain ⟨gd, hgd⟩ := hsmall ((equivNoetherianSmallModel.{w} A).functor.obj ⟨_, S.prop_obj⟩)
        ((gabrielIndFunctor.{w} A).map (e.hom ≫ S.toSubobject.arrow) ≫ ψ)
      exact ⟨e.inv ≫ gd,
        by rw [Functor.map_comp, hgd, ← Functor.map_comp_assoc, Iso.inv_hom_id_assoc]⟩
    choose gS hgS using hex
    let cY : Cocone (SerreSubobject.diagram.{w} (isNoetherianObject (C := A)) X) :=
      { pt := Y
        ι :=
          { app S := gS S
            naturality S₁ S₂ h := (gabrielIndFunctor.{w} A).map_injective <| by
              change (gabrielIndFunctor.{w} A).map (Subobject.ofLE S₁.toSubobject S₂.toSubobject
                (SerreSubobject.monotone_toSubobject _ _ h.le) ≫ gS S₂) =
                (gabrielIndFunctor.{w} A).map (gS S₁ ≫ 𝟙 Y)
              rw [Category.comp_id, Functor.map_comp, hgS S₂, hgS S₁, ← Category.assoc,
                ← Functor.map_comp, Subobject.ofLE_arrow] } }
    let hcX := Subobject.isColimitDirectedCocone _
      (SerreSubobject.monotone_toSubobject.{w} (isNoetherianObject (C := A)) X) hlubX
    let hcGX := gabrielIndFunctorIsColimitDirectedCocone.{w} A _
      (SerreSubobject.monotone_toSubobject.{w} (isNoetherianObject (C := A)) X) hlubX
    refine ⟨hcX.desc cY, hcGX.hom_ext fun S ↦ ?_⟩
    have hfac := ((gabrielIndFunctor.{w} A).congr_map (hcX.fac cY S)).trans (hgS S)
    rw [Functor.map_comp] at hfac; exact hfac

instance instPreservesEpimorphismsGabrielIndFunctor :
    (gabrielIndFunctor.{w} A).PreservesEpimorphisms where
  preserves {X Y} p _ := ⟨fun {Z} g₁ g₂ hg ↦ by
    have : Small.{w} {T : Subobject Y // isNoetherianObject (T : A)} :=
      Subobject.small_subtype_of_essentiallySmall (isNoetherianObject (C := A)) Y
    let hcGY := gabrielIndFunctorIsColimitDirectedCocone.{w} A _
      (SerreSubobject.monotone_toSubobject.{w} (isNoetherianObject (C := A)) Y)
      (serreNoetherian_isLUB.{w} A Y)
    refine hcGY.hom_ext fun T ↦ ?_
    change (gabrielIndFunctor.{w} A).map T.toSubobject.arrow ≫ g₁ =
      (gabrielIndFunctor.{w} A).map T.toSubobject.arrow ≫ g₂
    let U : Subobject X := (Subobject.pullback p).obj T.toSubobject
    let q : (U : A) ⟶ (T.toSubobject : A) := factorThruImageSubobject (U.arrow ≫ p) ≫
      (Subobject.isoOfEq _ _ (Subobject.imageSubobject_pullback_arrow_comp_of_epi p _)).hom
    have hq_comm : q ≫ T.toSubobject.arrow = U.arrow ≫ p := by
      dsimp [q]; rw [Category.assoc, Subobject.isoOfEq_hom, Subobject.ofLE_arrow,
        imageSubobject_arrow_comp]
    have : Epi q := epi_comp _ _
    have : IsNoetherianObject (T.toSubobject : A) := (isNoetherianObject.is_iff _).mpr T.prop_obj
    let s : {S : Subobject (U : A) // IsNoetherianObject (S : A)} → Subobject (T.toSubobject : A) :=
      fun S ↦ imageSubobject (S.1.arrow ≫ q)
    have : Nonempty {S : Subobject (U : A) // IsNoetherianObject (S : A)} :=
      (Subobject.nonempty_setOf_isNoetherianObject (U : A)).to_subtype
    have hs_dir : Directed (· ≤ ·) s := fun S₁ S₂ ↦
      have := S₁.2; have := S₂.2
      ⟨⟨S₁.1 ⊔ S₂.1, Subobject.isNoetherianObject_sup S₁.1 S₂.1⟩,
        by dsimp [s]; rw [← Subobject.ofLE_arrow le_sup_left, Category.assoc]
           exact imageSubobject_comp_le _ _,
        by dsimp [s]; rw [← Subobject.ofLE_arrow le_sup_right, Category.assoc]
           exact imageSubobject_comp_le _ _⟩
    have hs_lub : IsLUB (Set.range s) ⊤ := by
      refine ⟨fun _ _ ↦ le_top, fun W hW ↦ ?_⟩
      have hUW : (⊤ : Subobject (U : A)) ≤ (Subobject.pullback q).obj W :=
        (IsLocallyNoetherianAbelian.isLUB_isNoetherianObject (U : A)).2 fun S hS ↦ by
          rw [← Subobject.arrow_factors_iff_le, pullback_factors_iff]
          exact Subobject.factors_of_le _ (hW ⟨⟨S, hS⟩, rfl⟩)
            ((Subobject.factors_iff (imageSubobject (S.arrow ≫ q)) _).mpr
              ⟨factorThruImageSubobject (S.arrow ≫ q), imageSubobject_arrow_comp _⟩)
      rw [← Subobject.imageSubobject_pullback_arrow_comp_of_epi q W, top_unique hUW]
      have : IsIso (⊤ : Subobject (U : A)).arrow := (Subobject.isIso_arrow_iff_eq_top _).mpr rfl
      have : Epi ((⊤ : Subobject (U : A)).arrow ≫ q) := epi_comp _ _
      have : Epi (imageSubobject ((⊤ : Subobject (U : A)).arrow ≫ q)).arrow :=
        epi_of_epi_fac (imageSubobject_arrow_comp _)
      exact le_of_eq ((Subobject.isIso_arrow_iff_eq_top _).mp (isIso_of_mono_of_epi _)).symm
    obtain ⟨S₀, hS₀_top⟩ := IsFGObject.exists_eq_top_of_isLUB hs_dir hs_lub
    let r : (S₀.1 : A) ⟶ (T.toSubobject : A) := S₀.1.arrow ≫ q
    have : IsIso (imageSubobject r).arrow := (Subobject.isIso_arrow_iff_eq_top _).mpr hS₀_top
    have : Epi r := by rw [← imageSubobject_arrow_comp r]; exact epi_comp _ _
    let d₁ := (equivNoetherianSmallModel.{w} A).functor.obj
      ⟨_, (isNoetherianObject.is_iff _).mp S₀.2⟩
    let d₂ := (equivNoetherianSmallModel.{w} A).functor.obj ⟨_, T.prop_obj⟩
    let e₁ := noetherianModelIso.{w} A (S₀.1 : A) ((isNoetherianObject.is_iff _).mp S₀.2)
    let e₂ := noetherianModelIso.{w} A (T.toSubobject : A) T.prop_obj
    let r₀ := (noetherianSmallModelInclusion.{w} A).preimage (e₁.hom ≫ r ≫ e₂.inv)
    have hr₀_map : (noetherianSmallModelInclusion.{w} A).map r₀ = e₁.hom ≫ r ≫ e₂.inv :=
      (noetherianSmallModelInclusion.{w} A).map_preimage _
    have : Epi ((noetherianSmallModelInclusion.{w} A).map r₀) := by rw [hr₀_map]; exact epi_comp _ _
    have : Epi r₀ := ⟨fun a₁ a₂ ha ↦ (noetherianSmallModelInclusion.{w} A).map_injective
      ((cancel_epi ((noetherianSmallModelInclusion.{w} A).map r₀)).mp (by
        simpa only [Functor.map_comp] using (noetherianSmallModelInclusion.{w} A).congr_map ha))⟩
    let ηIso := noetherianSmallModelInclusionCompGabrielInd.{w} A
    have hGr₀ : (gabrielIndFunctor.{w} A).map ((noetherianSmallModelInclusion.{w} A).map r₀) =
        ηIso.hom.app d₁ ≫ Ind.yoneda.map r₀ ≫ ηIso.inv.app d₂ := by
      have hnat := ηIso.hom.naturality r₀; dsimp at hnat
      rw [← Category.assoc, ← hnat, Category.assoc, Iso.hom_inv_id_app]
      exact (Category.comp_id _).symm
    have : Epi ((gabrielIndFunctor.{w} A).map ((noetherianSmallModelInclusion.{w} A).map r₀)) :=
      hGr₀ ▸ epi_comp _ _
    have : Epi ((gabrielIndFunctor.{w} A).map r) := by
      have hr_eq : r = e₁.inv ≫ (noetherianSmallModelInclusion.{w} A).map r₀ ≫ e₂.hom := by
        simp [hr₀_map]
      rw [hr_eq, Functor.map_comp, Functor.map_comp]; exact epi_comp _ _
    refine (cancel_epi ((gabrielIndFunctor.{w} A).map r)).mp ?_
    have hr_p : r ≫ T.toSubobject.arrow = (S₀.1.arrow ≫ U.arrow) ≫ p := by
      simp [r, Category.assoc, hq_comm]
    rw [← Functor.map_comp_assoc, ← Functor.map_comp_assoc, hr_p, Functor.map_comp_assoc, hg,
      ← Functor.map_comp_assoc]⟩

noncomputable instance instPreservesFiniteColimitsGabrielIndFunctor :
    PreservesFiniteColimits (gabrielIndFunctor.{w} A) :=
  Functor.preservesFiniteColimits_of_preservesFiniteLimits_of_preservesEpimorphisms _

instance instFullGabrielLexFunctor : (gabrielLexFunctor.{w} A).Full :=
  inferInstanceAs ((gabrielIndFunctor.{w} A ⋙ _).Full)

instance instFaithfulGabrielLexFunctor : (gabrielLexFunctor.{w} A).Faithful :=
  inferInstanceAs ((gabrielIndFunctor.{w} A ⋙ _).Faithful)

noncomputable instance instPreservesFiniteColimitsGabrielLexFunctor :
    PreservesFiniteColimits (gabrielLexFunctor.{w} A) := comp_preservesFiniteColimits _ _

instance instIsClosedUnderSubobjectsEssImageGabrielIndFunctor :
    (gabrielIndFunctor.{w} A).essImage.IsClosedUnderSubobjects where
  prop_of_mono {Z Y} m _ hY := by
    obtain ⟨X, ⟨eY⟩⟩ := hY
    let G := gabrielIndFunctor.{w} A
    let m' : Z ⟶ G.obj X := m ≫ eY.inv
    let T : Subobject (G.obj X) := Subobject.mk m'
    have : Small.{w} {S : Subobject X // isNoetherianObject (S : A)} :=
      Subobject.small_subtype_of_essentiallySmall (isNoetherianObject (C := A)) X
    let IX := SerreSubobject.{w} (isNoetherianObject (C := A)) X
    have hlubX := serreNoetherian_isLUB.{w} A X
    have hmem_yoneda (S : IX) :
        (Ind.yoneda (C := NoetherianSmallModel.{w} A)).essImage (G.obj (S.toSubobject : A)) :=
      let d := (equivNoetherianSmallModel.{w} A).functor.obj ⟨(S.toSubobject : A), S.prop_obj⟩
      ⟨d, ⟨(noetherianSmallModelInclusionCompGabrielInd.{w} A).symm.app d ≪≫
        G.mapIso (noetherianModelIso.{w} A (S.toSubobject : A) S.prop_obj)⟩⟩
    have hex_u (S : IX) : ∃ u : Subobject X, Subobject.mk (G.map u.arrow) =
        Subobject.mk (G.map S.toSubobject.arrow) ⊓ T := by
      let W : Subobject (G.obj (S.toSubobject : A)) :=
        (Subobject.pullback (G.map S.toSubobject.arrow)).obj T
      obtain ⟨dW, ⟨edW⟩⟩ := (Ind.yoneda (C := NoetherianSmallModel.{w} A)).essImage.prop_of_mono
        W.arrow (hmem_yoneda S)
      let eGW : G.obj ((noetherianSmallModelInclusion.{w} A).obj dW) ≅ (W : Ind _) :=
        (noetherianSmallModelInclusionCompGabrielInd.{w} A).app dW ≪≫ edW
      let f : (noetherianSmallModelInclusion.{w} A).obj dW ⟶ X :=
        G.preimage (eGW.hom ≫ W.arrow ≫ G.map S.toSubobject.arrow)
      have hf_map : G.map f = eGW.hom ≫ W.arrow ≫ G.map S.toSubobject.arrow := G.map_preimage _
      have : Mono (G.map f) := hf_map ▸ mono_comp _ _
      have : Mono f := ⟨fun a₁ a₂ ha ↦ G.map_injective
        ((cancel_mono (G.map f)).mp (by simpa only [Functor.map_comp] using G.congr_map ha))⟩
      refine ⟨Subobject.mk f, ?_⟩
      rw [Subobject.mk_eq_mk_of_comm (G.map (Subobject.mk f).arrow)
        (W.arrow ≫ G.map S.toSubobject.arrow)
        (G.mapIso (Subobject.underlyingIso f) ≪≫ eGW) (by
          rw [Iso.trans_hom, Functor.mapIso_hom, Category.assoc, ← hf_map,
            ← G.map_comp, Subobject.underlyingIso_hom_comp_eq_mk])]
      refine le_antisymm (le_inf (Subobject.mk_le_mk_of_comm W.arrow rfl)
          ((Subobject.mk_le_iff_factors _ _).mpr ((pullback_factors_iff _ _ _).mp
            (Subobject.factors_self W)))) ?_
      have hfacS : (Subobject.mk (G.map S.toSubobject.arrow)).Factors
          (Subobject.mk (G.map S.toSubobject.arrow) ⊓ T).arrow :=
        Subobject.factors_of_le _ inf_le_left (Subobject.factors_self _)
      let k := (Subobject.mk (G.map S.toSubobject.arrow)).factorThru _ hfacS ≫
        (Subobject.underlyingIso (G.map S.toSubobject.arrow)).hom
      have hk : k ≫ G.map S.toSubobject.arrow =
          (Subobject.mk (G.map S.toSubobject.arrow) ⊓ T).arrow := by simp [k, Category.assoc]
      have hfacW : W.Factors k := (pullback_factors_iff _ _ _).mpr
        (hk ▸ Subobject.factors_of_le _ inf_le_right (Subobject.factors_self _))
      exact Subobject.le_of_comm
        (W.factorThru k hfacW ≫ (Subobject.underlyingIso (W.arrow ≫ G.map S.toSubobject.arrow)).inv)
        (by rw [Category.assoc, ← Subobject.underlyingIso_hom_comp_eq_mk, Iso.inv_hom_id_assoc,
          ← Category.assoc, W.factorThru_arrow, hk])
    choose u hu using hex_u
    have hu_mono : Monotone u := fun S₁ S₂ h ↦
      have hG : Subobject.mk (G.map (u S₁).arrow) ≤ Subobject.mk (G.map (u S₂).arrow) :=
        (hu S₁ ▸ hu S₂ ▸ inf_le_inf_right T (Subobject.mk_le_mk_of_comm
          (G.map (Subobject.ofLE _ _ h)) (by rw [← G.map_comp, Subobject.ofLE_arrow])))
      Subobject.le_of_comm (G.preimage (Subobject.ofMkLEMk _ _ hG)) (G.map_injective (by simp))
    obtain ⟨U, hU⟩ := HasSubobjectLUB.exists_isLUB (Set.range u)
    let mS (S : IX) : (u S : A) ⟶ (U : A) := Subobject.ofLE (u S) U (hU.1 ⟨S, rfl⟩)
    have hmS (S : IX) : mS S ≫ U.arrow = (u S).arrow := Subobject.ofLE_arrow (hU.1 ⟨S, rfl⟩)
    let u' : IX → Subobject (U : A) := fun S ↦ Subobject.mk (mS S)
    have hu'_mono : Monotone u' := fun S₁ S₂ h ↦
      Subobject.mk_le_mk_of_comm (Subobject.ofLE (u S₁) (u S₂) (hu_mono h)) (by simp [mS])
    have hu'_lub : IsLUB (Set.range u') ⊤ := by
      refine ⟨fun _ _ ↦ le_top, fun V hV ↦ ?_⟩
      have hUV : U ≤ Subobject.mk (V.arrow ≫ U.arrow) := hU.2 fun _ ⟨S, hS⟩ ↦ hS ▸
        Subobject.le_of_comm ((Subobject.underlyingIso _).inv ≫ Subobject.ofLE (u' S) V
          (hV ⟨S, rfl⟩) ≫ (Subobject.underlyingIso _).inv) (by simp [u', mS, Category.assoc])
      rw [← (Subobject.isIso_iff_mk_eq_top (𝟙 (U : A))).mp inferInstance, ← Subobject.mk_arrow V]
      refine Subobject.mk_le_mk_of_comm
        (Subobject.ofLE U _ hUV ≫ (Subobject.underlyingIso (V.arrow ≫ U.arrow)).hom) ?_
      rw [← cancel_mono U.arrow, Category.id_comp, Category.assoc, Category.assoc,
        Subobject.underlyingIso_hom_comp_eq_mk, Subobject.ofLE_arrow]
    let hcGX := gabrielIndFunctorIsColimitDirectedCocone.{w} A _
      (SerreSubobject.monotone_toSubobject.{w} (isNoetherianObject (C := A)) X) hlubX
    let hcGU := gabrielIndFunctorIsColimitDirectedCocone.{w} A u' hu'_mono hu'_lub
    have hlub1 : IsLUB (Set.range fun S : IX ↦ Subobject.mk (G.map S.toSubobject.arrow)) ⊤ :=
      (Subobject.isIso_iff_mk_eq_top (𝟙 (G.obj X))).mp (inferInstanceAs (IsIso (𝟙 (G.obj X)))) ▸
        by simpa only [Category.comp_id] using isLUB_mapCocone_subobjectMk G hcGX (𝟙 (G.obj X))
    have hmono (S₁ S₂ : IX) (h : S₁ ≤ S₂) :
        Subobject.mk (G.map S₁.toSubobject.arrow) ≤ Subobject.mk (G.map S₂.toSubobject.arrow) :=
      Subobject.mk_le_mk_of_comm (G.map (Subobject.ofLE _ _ (SerreSubobject.monotone_toSubobject
        _ _ h))) (by rw [← G.map_comp, Subobject.ofLE_arrow])
    have hlub2 : IsLUB (Set.range fun S : IX ↦ Subobject.mk (G.map S.toSubobject.arrow) ⊓ T) T := by
      simpa only [top_inf_eq] using HasSubobjectAB5.isLUB_range_inf
        (fun S₁ S₂ ↦ ⟨S₁ ⊔ S₂, hmono S₁ _ le_sup_left, hmono S₂ _ le_sup_right⟩) hlub1 T
    have hlub3 : IsLUB (Set.range fun S : IX ↦ Subobject.mk (G.map (u S).arrow))
        (Subobject.mk (G.map U.arrow)) := by
      have hmk (S : IX) :
          Subobject.mk (G.map (u' S).arrow ≫ G.map U.arrow) = Subobject.mk (G.map (u S).arrow) :=
        Subobject.mk_eq_mk_of_comm (G.map (u' S).arrow ≫ G.map U.arrow) (G.map (u S).arrow)
          (G.mapIso (Subobject.underlyingIso (mS S))) (by
            rw [Functor.mapIso_hom, ← G.map_comp, ← G.map_comp, ← hmS S, ← Category.assoc]
            dsimp [u']; rw [Subobject.underlyingIso_hom_comp_eq_mk])
      simpa only [hmk] using isLUB_mapCocone_subobjectMk G hcGU (G.map U.arrow)
    have hrange : (Set.range fun S : IX ↦ Subobject.mk (G.map (u S).arrow)) =
        (Set.range fun S : IX ↦ Subobject.mk (G.map S.toSubobject.arrow) ⊓ T) :=
      Set.ext fun W ↦ by simp only [Set.mem_range, hu]
    exact ⟨(U : A), ⟨Subobject.isoOfMkEqMk (G.map U.arrow) m' (hlub3.unique (hrange ▸ hlub2))⟩⟩

/-- `gabrielLexFunctor.{w} A` has subobject-closed essential image. -/
instance instIsClosedUnderSubobjectsEssImageGabrielLexFunctor :
    (gabrielLexFunctor.{w} A).essImage.IsClosedUnderSubobjects :=
  Functor.isClosedUnderSubobjects_essImage_comp_equivalence (gabrielIndFunctor.{w} A)
    (indEquivLeftExactAddCommGrp (NoetherianSmallModel.{w} A))

/-- `gabrielLexFunctor.{w} A` restricts to an equivalence
`(isNoetherianObject (C := A)).FullSubcategory ≌
  (isNoetherianObject (C := GabrielCompletion.{w} A)).FullSubcategory`. -/
noncomputable def gabrielNoetherianEquivalence :
    (isNoetherianObject (C := A)).FullSubcategory ≌
      (isNoetherianObject (C := GabrielCompletion.{w} A)).FullSubcategory :=
  let F : (isNoetherianObject (C := A)).FullSubcategory ⥤
      (isNoetherianObject (C := GabrielCompletion.{w} A)).FullSubcategory :=
    ObjectProperty.lift _ ((isNoetherianObject (C := A)).ι ⋙ gabrielLexFunctor.{w} A) fun M ↦
      (isNoetherianObject.is_iff _).mp
        (((gabrielLexFunctor.{w} A).isNoetherianObject_obj_iff_of_essImage M.1).mpr
          ((isNoetherianObject.is_iff M.1).mpr M.2))
  have : F.EssSurj := ⟨fun ⟨N, hN⟩ ↦
    let eInd := indEquivLeftExactAddCommGrp (NoetherianSmallModel.{w} A)
    have : IsNoetherianObject (eInd.inverse.obj N) :=
      (eInd.symm.isNoetherianObject_functor_obj_iff N).mpr ((isNoetherianObject.is_iff N).mpr hN)
    let ⟨d, ⟨ed⟩⟩ := Ind.mem_essImage_yoneda_of_isNoetherianObject (eInd.inverse.obj N)
    let M := (equivNoetherianSmallModel.{w} A).inverse.obj d
    ⟨M, ⟨ObjectProperty.isoMk _ (eInd.functor.mapIso
      (((noetherianSmallModelInclusionCompGabrielInd.{w} A).app d) ≪≫ ed) ≪≫
        eInd.counitIso.app N)⟩⟩⟩
  have : F.IsEquivalence := {}
  F.asEquivalence

end GabrielMainTheorem

end GabrielCompletion

end SubobjectClosedEmbeddingsAndInd

end CategoryTheory
