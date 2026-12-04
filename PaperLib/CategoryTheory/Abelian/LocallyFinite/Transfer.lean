module

public import PaperLib.CategoryTheory.Abelian.LocallyFinite.GabrielCompletion
public import Mathlib.Data.ZMod.Basic

import Mathlib.Algebra.EuclideanDomain.Int
import TauCeti.CategoryTheory.Subobject.Image

/-!
# Subquotient Closure, Functor-Category Transfer, and Separation Witnesses

This module develops Krause's essential-smallness reduction via `subquotientClosure`, derives
universal and fixed-universe functor-category transfer of `IsLocallyNoetherianAbelian` and
`IsLocallyFiniteAbelian` from Grothendieck categories via `GabrielCompletion`, and provides
`[Nontrivial]` and separating witnesses over `ModuleCat`.

## Main declarations

- `CategoryTheory.listBiprod`, `CategoryTheory.listBiprodAppendIso`,
  `CategoryTheory.subquotientClosure`, `CategoryTheory.instEssentiallySmallSubquotientClosure`:
  finite-biproduct subquotient closure and essential smallness for locally small well-powered
  abelian categories.
- `CategoryTheory.IsLocallyNoetherianAbelian.functor_of_grothendieck`,
  `CategoryTheory.IsLocallyFiniteAbelian.functor_of_grothendieck`,
  `CategoryTheory.IsLocallyNoetherianAbelian.functor_of_grothendieck_fixedUniv`,
  `CategoryTheory.IsLocallyFiniteAbelian.functor_of_grothendieck_fixedUniv`: functor-category
  transfer of local Noetherianity and local finiteness from Grothendieck categories.
- `CategoryTheory.isLocallyFiniteCat_zmod_two`,
  `CategoryTheory.isLocallyNoetherianAbelian_and_not_isLocallyFiniteAbelian_int`,
  `CategoryTheory.isFGObject_and_not_isNoetherianObject_nat_arrow_int`,
  `CategoryTheory.not_isFGObject_finsupp_nat_int`,
  `CategoryTheory.isLocallyFiniteAbelian_and_not_hasCoproducts_noeth_zmod_two`,
  `CategoryTheory.not_hasSubobjectAB5_moduleCat_int_op`: non-vacuity and separation witnesses.
-/

@[expose] public section

universe w v u u_c v_c

open CategoryTheory CategoryTheory.Limits Opposite ZeroObject

namespace CategoryTheory

/-! ### Subquotient closure and functor-category transfer -/

section SubquotientClosure

variable {A : Type u} [Category.{v} A] [Abelian A] {I : Type*}

/-- Iterated binary biproduct of a list of objects indexed by `L : List I`. -/
noncomputable def listBiprod (M_obj : I → A) : List I → A
  | [] => 0
  | i :: L => M_obj i ⊞ listBiprod M_obj L

@[simp]
theorem listBiprod_nil (M_obj : I → A) : listBiprod M_obj [] = 0 := rfl

@[simp]
theorem listBiprod_cons (M_obj : I → A) (i : I) (L : List I) :
    listBiprod M_obj (i :: L) = (M_obj i ⊞ listBiprod M_obj L) := rfl

/-- Canonical isomorphism
`listBiprod M_obj (L₁ ++ L₂) ≅ listBiprod M_obj L₁ ⊞ listBiprod M_obj L₂`. -/
noncomputable def listBiprodAppendIso (M_obj : I → A) :
    ∀ L₁ L₂ : List I, listBiprod M_obj (L₁ ++ L₂) ≅ listBiprod M_obj L₁ ⊞ listBiprod M_obj L₂
  | [], L₂ =>
      { hom := biprod.lift 0 (𝟙 _)
        inv := biprod.snd
        hom_inv_id := biprod.lift_snd _ _
        inv_hom_id := by
          apply biprod.hom_ext
          · exact (isZero_zero A).eq_of_tgt _ _
          · simp [-listBiprod_nil] }
  | i :: L₁, L₂ =>
      let assoc : M_obj i ⊞ (listBiprod M_obj L₁ ⊞ listBiprod M_obj L₂) ≅
          (M_obj i ⊞ listBiprod M_obj L₁) ⊞ listBiprod M_obj L₂ :=
        { hom := biprod.lift (biprod.lift biprod.fst (biprod.snd ≫ biprod.fst))
            (biprod.snd ≫ biprod.snd)
          inv := biprod.lift (biprod.fst ≫ biprod.fst)
            (biprod.lift (biprod.fst ≫ biprod.snd) biprod.snd)
          hom_inv_id := by
            apply biprod.hom_ext
            · simp
            · apply biprod.hom_ext <;> simp
          inv_hom_id := by
            apply biprod.hom_ext
            · apply biprod.hom_ext <;> simp
            · simp }
      biprod.mapIso (Iso.refl (M_obj i)) (listBiprodAppendIso M_obj L₁ L₂) ≪≫ assoc

/-- `subquotientClosure M_obj` is the full subcategory of objects of `A` occurring as quotients of
subobjects of finite biproducts of objects in the family `M_obj : I → A`. -/
def subquotientClosure (M_obj : I → A) : ObjectProperty A :=
  fun X ↦ ∃ (L : List I) (U : Subobject (listBiprod M_obj L)) (q : (U : A) ⟶ X), Epi q

@[simp, grind =]
theorem mem_subquotientClosure_iff (M_obj : I → A) (X : A) :
    subquotientClosure M_obj X ↔
      ∃ (L : List I) (U : Subobject (listBiprod M_obj L)) (q : (U : A) ⟶ X), Epi q :=
  Iff.rfl

theorem mem_subquotientClosure_self (M_obj : I → A) (i : I) :
    subquotientClosure M_obj (M_obj i) := by
  have : IsIso (⊤ : Subobject (listBiprod M_obj [i])).arrow :=
    (Subobject.isIso_arrow_iff_eq_top _).mpr rfl
  let f : listBiprod M_obj [i] ⟶ M_obj i := biprod.fst
  have : Epi f := ⟨fun g₁ g₂ h ↦ by
    have h1 := (biprod.inl : M_obj i ⟶ M_obj i ⊞ listBiprod M_obj []) ≫= h
    simpa [f, ← Category.assoc] using h1⟩
  exact ⟨[i], ⊤, (⊤ : Subobject (listBiprod M_obj [i])).arrow ≫ f,
    epi_comp (⊤ : Subobject (listBiprod M_obj [i])).arrow f⟩

instance instContainsZeroSubquotientClosure (M_obj : I → A) :
    (subquotientClosure M_obj).ContainsZero where
  exists_zero := ⟨0, isZero_zero A, [], ⊤, 0,
    ⟨fun _ _ _ ↦ (isZero_zero A).eq_of_src _ _⟩⟩

instance instIsClosedUnderQuotientsSubquotientClosure (M_obj : I → A) :
    (subquotientClosure M_obj).IsClosedUnderQuotients where
  prop_of_epi f _ := fun ⟨L, U, q, _⟩ ↦ ⟨L, U, q ≫ f, epi_comp _ _⟩

instance instIsClosedUnderSubobjectsSubquotientClosure (M_obj : I → A) :
    (subquotientClosure M_obj).IsClosedUnderSubobjects where
  prop_of_mono {Z X} m _ := fun ⟨L, U, q, _⟩ ↦ by
    let V : Subobject (U : A) := (Subobject.pullback q).obj (Subobject.mk m)
    let U' : Subobject (listBiprod M_obj L) := Subobject.mk (V.arrow ≫ U.arrow)
    have him : imageSubobject (V.arrow ≫ q) = Subobject.mk m :=
      Subobject.imageSubobject_pullback_arrow_comp_of_epi q (Subobject.mk m)
    let p : (V : A) ⟶ Z :=
      factorThruImageSubobject (V.arrow ≫ q) ≫ (Subobject.isoOfEq _ _ him).hom ≫
        (Subobject.underlyingIso m).hom
    have : Epi p := epi_comp _ _
    exact ⟨L, U', (Subobject.underlyingIso (V.arrow ≫ U.arrow)).hom ≫ p, epi_comp _ _⟩

instance instIsClosedUnderFiniteProductsSubquotientClosure (M_obj : I → A) :
    (subquotientClosure M_obj).IsClosedUnderFiniteProducts :=
  ObjectProperty.isClosedUnderFiniteProducts_of_biprod (subquotientClosure M_obj)
    fun {X₁ X₂} ⟨L₁, U₁, q₁, _⟩ ⟨L₂, U₂, q₂, _⟩ ↦ by
      let m : (U₁ : A) ⊞ (U₂ : A) ⟶ listBiprod M_obj (L₁ ++ L₂) :=
        biprod.map U₁.arrow U₂.arrow ≫ (listBiprodAppendIso M_obj L₁ L₂).inv
      have : Mono (biprod.map U₁.arrow U₂.arrow) := ⟨fun g₁ g₂ h ↦ by
        apply biprod.hom_ext
        · exact (cancel_mono U₁.arrow).mp (by simpa using h =≫ biprod.fst)
        · exact (cancel_mono U₂.arrow).mp (by simpa using h =≫ biprod.snd)⟩
      have : Mono m := mono_comp _ _
      have : Epi (biprod.map q₁ q₂) := ⟨fun g₁ g₂ h ↦ by
        apply biprod.hom_ext'
        · exact (cancel_epi q₁).mp (by simpa using biprod.inl ≫= h)
        · exact (cancel_epi q₂).mp (by simpa using biprod.inr ≫= h)⟩
      exact ⟨L₁ ++ L₂, Subobject.mk m, (Subobject.underlyingIso m).hom ≫ biprod.map q₁ q₂,
        epi_comp _ _⟩

/-- Krause's essential-smallness reduction: when `I : Type w` and `A` is `w`-locally small and
`w`-well-powered, `subquotientClosure M_obj` is `w`-essentially small. -/
instance instEssentiallySmallSubquotientClosure [LocallySmall.{w} A] [WellPowered.{w} A]
    {I : Type w} (M_obj : I → A) :
    ObjectProperty.EssentiallySmall.{w} (subquotientClosure M_obj) where
  exists_small_le' := by
    let Idx : Type w :=
      Σ (L : List I) (u : Shrink.{w} (Subobject (listBiprod M_obj L))),
        Shrink.{w} (Subobject (((equivShrink.{w} _).symm u : Subobject _) : A))
    let rep : Idx → A := fun p ↦ cokernel (((equivShrink.{w} _).symm p.2.2).arrow)
    refine ⟨ObjectProperty.ofObj rep, inferInstance, fun X ⟨L, U, q, _⟩ ↦ ?_⟩
    let U₀ : Subobject (listBiprod M_obj L) := (equivShrink.{w} _).symm (equivShrink.{w} _ U)
    let eU : (U₀ : A) ≅ (U : A) :=
      Subobject.isoOfEq U₀ U ((equivShrink.{w} _).symm_apply_apply U)
    let K₀ : Subobject (U₀ : A) := kernelSubobject (eU.hom ≫ q)
    let idx : Idx := ⟨L, equivShrink.{w} _ U, equivShrink.{w} _ K₀⟩
    let K₁ : Subobject (U₀ : A) := (equivShrink.{w} _).symm (equivShrink.{w} _ K₀)
    let eK₁ : (K₁ : A) ≅ (K₀ : A) :=
      Subobject.isoOfEq K₁ K₀ ((equivShrink.{w} _).symm_apply_apply K₀)
    have hK_arrow : eK₁.hom ≫ K₀.arrow = K₁.arrow := by
      dsimp [eK₁]; rw [Subobject.isoOfEq_hom, Subobject.ofLE_arrow]
    let e₀ : (K₁ : A) ≅ kernel (eU.hom ≫ q) := eK₁ ≪≫ kernelSubobjectIso (eU.hom ≫ q)
    have he₀ : K₁.arrow ≫ (Iso.refl (U₀ : A)).hom = e₀.hom ≫ kernel.ι (eU.hom ≫ q) := by
      dsimp [e₀]
      rw [Category.comp_id, Category.assoc]
      calc
        K₁.arrow = eK₁.hom ≫ K₀.arrow := hK_arrow.symm
        _ = eK₁.hom ≫ (kernelSubobjectIso (eU.hom ≫ q)).hom ≫ kernel.ι (eU.hom ≫ q) := by
              simp [K₀]
    let e₁ : rep idx ≅ cokernel (kernel.ι (eU.hom ≫ q)) :=
      cokernel.mapIso K₁.arrow (kernel.ι (eU.hom ≫ q)) e₀ (Iso.refl _) he₀
    have : Epi (eU.hom ≫ q) := epi_comp _ _
    let e₂ : cokernel (kernel.ι (eU.hom ≫ q)) ≅ X :=
      IsColimit.coconePointUniqueUpToIso (cokernelIsCokernel _)
        (Abelian.epiIsCokernelOfKernel _ (kernelIsKernel (eU.hom ≫ q)))
    exact ⟨rep idx, ObjectProperty.ofObj_apply rep idx, ⟨(e₁ ≪≫ e₂).symm⟩⟩

end SubquotientClosure

section FunctorCategoryTransfer

/-- Universal functor-category transfer of `IsLocallyNoetherianAbelian`: if `C ⥤ B` is locally
Noetherian for every `(max u v)`-Grothendieck locally Noetherian category `B`, then `C ⥤ A` is
locally Noetherian for every locally Noetherian abelian category `A` with subobject LUBs and
`HasSubobjectAB5` (requiring zero smallness or well-poweredness hypotheses on `A` or `C`). -/
theorem IsLocallyNoetherianAbelian.functor_of_grothendieck
    {C : Type u_c} [Category.{v_c} C] {A : Type u} [Category.{v} A] [Abelian A]
    [∀ Z : A, HasSubobjectLUB Z] [HasSubobjectAB5 A] [IsLocallyNoetherianAbelian A]
    (hGroth : ∀ (B : Type (max u v + 1)) [Category.{max u v} B] [Abelian B]
      [IsGrothendieckAbelian.{max u v} B] [IsLocallyNoetherianCat.{max u v} B],
      IsLocallyNoetherianAbelian (C ⥤ B)) :
    IsLocallyNoetherianAbelian (C ⥤ A) := by
  have : LocallySmall.{max u v} A :=
    ⟨fun X Y ↦ ⟨ULift.{u} (X ⟶ Y), ⟨Equiv.ulift.symm⟩⟩⟩
  have : Small.{max u v} (isNoetherianObject (C := A)).FullSubcategory :=
    ⟨ULift.{v} (isNoetherianObject (C := A)).FullSubcategory, ⟨Equiv.ulift.symm⟩⟩
  have : LocallySmall.{max u v} (isNoetherianObject (C := A)).FullSubcategory :=
    ⟨fun X Y ↦ ⟨ULift.{u} (X ⟶ Y), ⟨Equiv.ulift.symm⟩⟩⟩
  have : EssentiallySmall.{max u v} (isNoetherianObject (C := A)).FullSubcategory :=
    essentiallySmall_of_small_of_locallySmall _
  have : IsLocallyNoetherianAbelian (C ⥤ GabrielCompletion.{max u v} A) :=
    hGroth (GabrielCompletion.{max u v} A)
  exact Functor.isLocallyNoetherianAbelian_of_essImage
    ((Functor.whiskeringRight C A (GabrielCompletion.{max u v} A)).obj
      (gabrielLexFunctor.{max u v} A))

/-- Universal functor-category transfer of `IsLocallyFiniteAbelian`: if `C ⥤ B` is locally finite
for every `(max u v)`-Grothendieck locally finite category `B`, then `C ⥤ A` is locally finite for
every locally finite abelian category `A` with subobject LUBs and `HasSubobjectAB5`. -/
theorem IsLocallyFiniteAbelian.functor_of_grothendieck
    {C : Type u_c} [Category.{v_c} C] {A : Type u} [Category.{v} A] [Abelian A]
    [∀ Z : A, HasSubobjectLUB Z] [HasSubobjectAB5 A] [IsLocallyFiniteAbelian A]
    (hGroth : ∀ (B : Type (max u v + 1)) [Category.{max u v} B] [Abelian B]
      [IsGrothendieckAbelian.{max u v} B] [IsLocallyFiniteCat.{max u v} B],
      IsLocallyFiniteAbelian (C ⥤ B)) :
    IsLocallyFiniteAbelian (C ⥤ A) := by
  have : LocallySmall.{max u v} A :=
    ⟨fun X Y ↦ ⟨ULift.{u} (X ⟶ Y), ⟨Equiv.ulift.symm⟩⟩⟩
  have : Small.{max u v} (isNoetherianObject (C := A)).FullSubcategory :=
    ⟨ULift.{v} (isNoetherianObject (C := A)).FullSubcategory, ⟨Equiv.ulift.symm⟩⟩
  have : LocallySmall.{max u v} (isNoetherianObject (C := A)).FullSubcategory :=
    ⟨fun X Y ↦ ⟨ULift.{u} (X ⟶ Y), ⟨Equiv.ulift.symm⟩⟩⟩
  have : EssentiallySmall.{max u v} (isNoetherianObject (C := A)).FullSubcategory :=
    essentiallySmall_of_small_of_locallySmall _
  have : IsLocallyFiniteAbelian (C ⥤ GabrielCompletion.{max u v} A) :=
    hGroth (GabrielCompletion.{max u v} A)
  exact Functor.isLocallyFiniteAbelian_of_essImage
    ((Functor.whiskeringRight C A (GabrielCompletion.{max u v} A)).obj
      (gabrielLexFunctor.{max u v} A))

/-- Fixed-universe functor-category transfer of `IsLocallyNoetherianAbelian` via Krause's
subquotient closure reduction (`subquotientClosure M.obj`). -/
theorem IsLocallyNoetherianAbelian.functor_of_grothendieck_fixedUniv
    {C : Type w} [SmallCategory C] {A : Type u} [Category.{v} A] [Abelian A]
    [LocallySmall.{w} A] [WellPowered.{w} A] [∀ Z : A, HasSubobjectLUB Z] [HasSubobjectAB5 A]
    [IsLocallyNoetherianAbelian A]
    (hGroth : ∀ (B : Type (w + 1)) [Category.{w} B] [Abelian B]
      [IsGrothendieckAbelian.{w} B] [IsLocallyNoetherianCat.{w} B],
      IsLocallyNoetherianAbelian (C ⥤ B)) :
    IsLocallyNoetherianAbelian (C ⥤ A) where
  isLUB_isNoetherianObject M := by
    let P := subquotientClosure M.obj
    let A₀ := P.FullSubcategory
    have : LocallySmall.{w} A₀ :=
      ⟨fun X Y ↦ small_of_injective (f := fun f : X ⟶ Y ↦ f.hom)
        fun _ _ h ↦ InducedCategory.hom_ext h⟩
    have : ∀ Z : A₀, HasSubobjectLUB Z := Functor.hasSubobjectLUB_of_essImage P.ι
    have : HasSubobjectAB5 A₀ := Functor.hasSubobjectAB5_of_essImage P.ι
    have : IsLocallyNoetherianAbelian A₀ := Functor.isLocallyNoetherianAbelian_of_essImage P.ι
    have : ObjectProperty.EssentiallySmall.{w} (isNoetherianObject (C := A₀)) :=
      ObjectProperty.EssentiallySmall.of_le (le_top (a := isNoetherianObject (C := A₀)))
    have : LocallySmall.{w} (isNoetherianObject (C := A₀)).FullSubcategory :=
      ⟨fun X Y ↦ small_of_injective (f := fun f : X ⟶ Y ↦ f.hom)
        fun _ _ h ↦ InducedCategory.hom_ext h⟩
    have : IsLocallyNoetherianAbelian (C ⥤ GabrielCompletion.{w} A₀) :=
      hGroth (GabrielCompletion.{w} A₀)
    have : IsLocallyNoetherianAbelian (C ⥤ A₀) :=
      Functor.isLocallyNoetherianAbelian_of_essImage
        ((Functor.whiskeringRight C A₀ (GabrielCompletion.{w} A₀)).obj
          (gabrielLexFunctor.{w} A₀))
    let M₀ : C ⥤ A₀ := P.lift M (mem_subquotientClosure_self M.obj)
    let W := (Functor.whiskeringRight C A₀ A).obj P.ι
    have hWM : W.obj M₀ = M := rfl
    have hlub₀ := IsLocallyNoetherianAbelian.isLUB_isNoetherianObject M₀
    let e := W.subobjectOrderIsoOfEssImage M₀
    have heTop : e ⊤ = ⊤ := top_unique (e.symm_apply_le.mp le_top)
    refine ⟨fun _ _ ↦ le_top, fun U hU ↦ ?_⟩
    have hle : (⊤ : Subobject M₀) ≤ e.symm U := hlub₀.2 fun S₀ hS₀ ↦
      e.le_symm_apply.mpr (hU <| by
        have h1 : IsNoetherianObject (W.obj (S₀ : C ⥤ A₀)) :=
          (W.isNoetherianObject_obj_iff_of_essImage _).mpr hS₀
        exact (isNoetherianObject_iff_of_iso (Subobject.underlyingIso (W.map S₀.arrow)).symm).mp h1)
    exact (heTop ▸ e.le_symm_apply.mp hle)

/-- Fixed-universe functor-category transfer of `IsLocallyFiniteAbelian` via Krause's subquotient
closure reduction (`subquotientClosure M.obj`). -/
theorem IsLocallyFiniteAbelian.functor_of_grothendieck_fixedUniv
    {C : Type w} [SmallCategory C] {A : Type u} [Category.{v} A] [Abelian A]
    [LocallySmall.{w} A] [WellPowered.{w} A] [∀ Z : A, HasSubobjectLUB Z] [HasSubobjectAB5 A]
    [IsLocallyFiniteAbelian A]
    (hGroth : ∀ (B : Type (w + 1)) [Category.{w} B] [Abelian B]
      [IsGrothendieckAbelian.{w} B] [IsLocallyFiniteCat.{w} B],
      IsLocallyFiniteAbelian (C ⥤ B)) :
    IsLocallyFiniteAbelian (C ⥤ A) where
  isLUB_isFiniteLengthObject M := by
    let P := subquotientClosure M.obj
    let A₀ := P.FullSubcategory
    have : LocallySmall.{w} A₀ :=
      ⟨fun X Y ↦ small_of_injective (f := fun f : X ⟶ Y ↦ f.hom)
        fun _ _ h ↦ InducedCategory.hom_ext h⟩
    have : ∀ Z : A₀, HasSubobjectLUB Z := Functor.hasSubobjectLUB_of_essImage P.ι
    have : HasSubobjectAB5 A₀ := Functor.hasSubobjectAB5_of_essImage P.ι
    have : IsLocallyFiniteAbelian A₀ := Functor.isLocallyFiniteAbelian_of_essImage P.ι
    have : ObjectProperty.EssentiallySmall.{w} (isNoetherianObject (C := A₀)) :=
      ObjectProperty.EssentiallySmall.of_le (le_top (a := isNoetherianObject (C := A₀)))
    have : LocallySmall.{w} (isNoetherianObject (C := A₀)).FullSubcategory :=
      ⟨fun X Y ↦ small_of_injective (f := fun f : X ⟶ Y ↦ f.hom)
        fun _ _ h ↦ InducedCategory.hom_ext h⟩
    have : IsLocallyFiniteAbelian (C ⥤ GabrielCompletion.{w} A₀) :=
      hGroth (GabrielCompletion.{w} A₀)
    have : IsLocallyFiniteAbelian (C ⥤ A₀) :=
      Functor.isLocallyFiniteAbelian_of_essImage
        ((Functor.whiskeringRight C A₀ (GabrielCompletion.{w} A₀)).obj
          (gabrielLexFunctor.{w} A₀))
    let M₀ : C ⥤ A₀ := P.lift M (mem_subquotientClosure_self M.obj)
    let W := (Functor.whiskeringRight C A₀ A).obj P.ι
    have hlub₀ := IsLocallyFiniteAbelian.isLUB_isFiniteLengthObject M₀
    let e := W.subobjectOrderIsoOfEssImage M₀
    have heTop : e ⊤ = ⊤ := top_unique (e.symm_apply_le.mp le_top)
    refine ⟨fun _ _ ↦ le_top, fun U hU ↦ ?_⟩
    have hle : (⊤ : Subobject M₀) ≤ e.symm U := hlub₀.2 fun S₀ hS₀ ↦
      e.le_symm_apply.mpr (hU <| by
        have h1 : IsFiniteLengthObject (W.obj (S₀ : C ⥤ A₀)) :=
          (W.isFiniteLengthObject_obj_iff_of_essImage _).mpr hS₀
        exact (isFiniteLengthObject_iff_of_iso (Subobject.underlyingIso (W.map S₀.arrow)).symm).mp
          h1)
    exact (heTop ▸ e.le_symm_apply.mp hle)

end FunctorCategoryTransfer

/-! ### Non-vacuity and separation witnesses -/

section SeparationWitnesses

/-- `ModuleCat.{0} (ZMod 2)` is a nontrivial `0`-locally finite Grothendieck abelian category. -/
theorem isLocallyFiniteCat_zmod_two :
    Nontrivial (ModuleCat.{0} (ZMod 2)) ∧ IsLocallyFiniteCat.{0} (ModuleCat.{0} (ZMod 2)) := by
  refine ⟨⟨0, ModuleCat.of (ZMod 2) (ZMod 2), fun h ↦ ?_⟩, inferInstance⟩
  have h0 : IsZero (ModuleCat.of (ZMod 2) (ZMod 2)) := h ▸ isZero_zero _
  have hid := ConcreteCategory.congr_hom (h0.eq_of_src (𝟙 _) 0) (1 : ZMod 2)
  exact one_ne_zero hid

/-- `ModuleCat.{0} ℤ` is locally Noetherian and not locally finite. -/
theorem isLocallyNoetherianAbelian_and_not_isLocallyFiniteAbelian_int :
    IsLocallyNoetherianAbelian (ModuleCat.{0} ℤ) ∧ ¬ IsLocallyFiniteAbelian (ModuleCat.{0} ℤ) :=
  ⟨inferInstance, fun _ ↦
    ModuleCat.not_isArtinianObject_int
      ((IsLocallyFiniteAbelian.isFiniteLengthObject_iff_isFGObject (ModuleCat.of ℤ ℤ)).mpr
        inferInstance).isArtinianObject⟩

/-- `ModuleCat.{0} (ℕ → ℤ)` is a Grothendieck abelian category that is not locally Noetherian, and
its regular module is finitely generated (`IsFGObject`) without being Noetherian. -/
theorem isFGObject_and_not_isNoetherianObject_nat_arrow_int :
    ¬ IsLocallyNoetherianAbelian (ModuleCat.{0} (ℕ → ℤ)) ∧
      IsFGObject (ModuleCat.of (ℕ → ℤ) (ℕ → ℤ)) ∧
      ¬ IsNoetherianObject (ModuleCat.of (ℕ → ℤ) (ℕ → ℤ)) :=
  ⟨by rw [ModuleCat.isLocallyNoetherianAbelian_iff]
      exact ModuleCat.not_isNoetherianRing_nat_arrow_int,
   inferInstance,
   by rw [ModuleCat.isNoetherianObject_iff, ← isNoetherianRing_iff]
      exact ModuleCat.not_isNoetherianRing_nat_arrow_int⟩

/-- `ModuleCat.of ℤ (ℕ →₀ ℤ)` is not finitely generated in `ModuleCat.{0} ℤ`. -/
theorem not_isFGObject_finsupp_nat_int : ¬ IsFGObject (ModuleCat.of ℤ (ℕ →₀ ℤ)) :=
  fun h ↦ ModuleCat.not_isNoetherianObject_finsupp_nat_int
    ((IsLocallyNoetherianAbelian.isNoetherianObject_iff_isFGObject _).mpr h)

/-- The category of finite-dimensional `ZMod 2`-vector spaces is a nontrivial length (hence locally
finite and locally Noetherian) abelian category that does not admit countable coproducts. -/
theorem isLocallyFiniteAbelian_and_not_hasCoproducts_noeth_zmod_two :
    IsLocallyFiniteAbelian (isNoetherianObject (C := ModuleCat.{0} (ZMod 2))).FullSubcategory ∧
      ¬ HasCoproducts.{0} (isNoetherianObject (C := ModuleCat.{0} (ZMod 2))).FullSubcategory := by
  let C₀ := (isNoetherianObject (C := ModuleCat.{0} (ZMod 2))).FullSubcategory
  refine ⟨inferInstance, fun hcoprod ↦ ?_⟩
  let V : C₀ := ⟨ModuleCat.of (ZMod 2) (ZMod 2),
    (isNoetherianObject.is_iff _).mp ModuleCat.isNoetherianObject_self⟩
  have hV_ne : (𝟙 V : V ⟶ V) ≠ 0 := fun h0 ↦ by
    have hid := ConcreteCategory.congr_hom (congrArg (fun f : V ⟶ V ↦ f.hom) h0) (1 : ZMod 2)
    exact one_ne_zero hid
  let S : C₀ := ∐ (fun _ : ℕ ↦ V)
  let p (n : ℕ) : S ⟶ V := Sigma.desc fun k : ℕ ↦ if k = n then 𝟙 V else 0
  let U : ℕ → Subobject S := Nat.rec ⊥ fun n Un ↦
    Un ⊔ imageSubobject (Sigma.ι (fun _ : ℕ ↦ V) n)
  have hU_le (n : ℕ) : ∀ m ≥ n, U n ≤ kernelSubobject (p m) := by
    induction n with
    | zero => intro _ _; exact bot_le
    | succ n ih =>
        intro m hm
        refine sup_le (ih m (Nat.le_of_succ_le hm)) ?_
        rw [← Subobject.arrow_factors_iff_le, kernelSubobject_factors_iff,
          ← cancel_epi (factorThruImageSubobject _), comp_zero, imageSubobject_arrow_comp_assoc]
        have hne : n ≠ m := Nat.ne_of_lt hm
        simp [p, hne]
  have hwf : WellFoundedGT (Subobject S) := isNoetherianObject.prop_of_is S
  refine not_strictMono_of_wellFoundedGT U (strictMono_nat_of_lt_succ fun n ↦ ?_)
  refine lt_of_le_of_ne le_sup_left fun heq ↦ hV_ne ?_
  have hle_ker : imageSubobject (Sigma.ι (fun _ : ℕ ↦ V) n) ≤ kernelSubobject (p n) :=
    le_sup_right.trans (heq.symm.le.trans (hU_le n n le_rfl))
  have hzero : Sigma.ι (fun _ : ℕ ↦ V) n ≫ p n = 0 := by
    rw [← imageSubobject_arrow_comp (Sigma.ι (fun _ : ℕ ↦ V) n), Category.assoc]
    rw [(kernelSubobject_factors_iff _ _).mp
      ((Subobject.arrow_factors_iff_le _ _).mpr hle_ker), comp_zero]
  simpa [p] using hzero

/-- `(ModuleCat.{0} ℤ)ᵒᵖ` is an abelian category that violates `HasSubobjectAB5`. -/
theorem not_hasSubobjectAB5_moduleCat_int_op : ¬ HasSubobjectAB5 ((ModuleCat.{0} ℤ)ᵒᵖ) := by
  intro hab5
  let Z : ModuleCat.{0} ℤ := ModuleCat.of ℤ ℤ
  let qPow (n : ℕ) : Z ⟶ ModuleCat.of ℤ (ℤ ⧸ Ideal.span {((2 : ℤ) ^ n)}) :=
    ModuleCat.ofHom (Ideal.span {((2 : ℤ) ^ n)}).mkQ
  have hqPow_epi (n : ℕ) : Epi (qPow n) :=
    (ModuleCat.epi_iff_surjective _).mpr Ideal.Quotient.mk_surjective
  have _ (n : ℕ) : Mono (qPow n).op := inferInstance
  let s (n : ℕ) : Subobject (op Z) := Subobject.mk (qPow n).op
  have hs_mono : Monotone s := monotone_nat_of_le_succ fun n ↦ by
    have hle : Ideal.span {((2 : ℤ) ^ (n + 1))} ≤ Ideal.span {((2 : ℤ) ^ n)} :=
      Ideal.span_singleton_le_span_singleton.mpr ⟨2, by ring⟩
    refine Subobject.mk_le_mk_of_comm
      (ModuleCat.ofHom (Submodule.mapQ _ _ LinearMap.id hle)).op ?_
    apply Quiver.Hom.unop_inj
    ext1
    rfl
  have hs_lub : IsLUB (Set.range s) ⊤ := by
    refine ⟨fun _ _ ↦ le_top, fun U hU ↦ le_of_eq ?_⟩
    let u : Z ⟶ (U : (ModuleCat.{0} ℤ)ᵒᵖ).unop := U.arrow.unop
    have : Epi u := inferInstanceAs (Epi U.arrow.unop)
    have hu_inj : Function.Injective u.hom := by
      rw [injective_iff_map_eq_zero]
      intro x hx
      by_contra hx0
      have hdvd (n : ℕ) : ((2 : ℤ) ^ n) ∣ x := by
        have hfac : U.Factors (qPow n).op :=
          (Subobject.mk_le_iff_factors _ _).mp (hU ⟨n, rfl⟩)
        have hcomm : qPow n = u ≫ (U.factorThru (qPow n).op hfac).unop :=
          Quiver.Hom.op_inj (U.factorThru_arrow (qPow n).op hfac).symm
        have hqx : (qPow n).hom x = 0 := by
          rw [hcomm, ModuleCat.hom_comp, LinearMap.comp_apply, hx, map_zero]
        exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hqx)
      have hle_abs : (2 : ℕ) ^ (x.natAbs + 1) ≤ x.natAbs :=
        Nat.le_of_dvd (Int.natAbs_pos.mpr hx0)
          (by simpa [Int.natAbs_pow] using Int.natAbs_dvd_natAbs.mpr (hdvd (x.natAbs + 1)))
      exact absurd hle_abs (Nat.not_le_of_gt (lt_of_lt_of_le (Nat.lt_succ_self x.natAbs)
        (Nat.lt_two_pow_self.le)))
    have : Mono u := (ModuleCat.mono_iff_injective u).mpr hu_inj
    have : IsIso u := isIso_of_mono_of_epi u
    have : IsIso U.arrow := inferInstanceAs (IsIso u.op)
    exact ((Subobject.isIso_arrow_iff_eq_top U).mp inferInstance).symm
  let q3 : Z ⟶ ModuleCat.of ℤ (ℤ ⧸ Ideal.span {(3 : ℤ)}) :=
    ModuleCat.ofHom (Ideal.span {(3 : ℤ)}).mkQ
  have : Epi q3 := (ModuleCat.epi_iff_surjective _).mpr Ideal.Quotient.mk_surjective
  have : Mono q3.op := inferInstance
  let T : Subobject (op Z) := Subobject.mk q3.op
  have hbezout (n : ℕ) : ∃ a b : ℤ, a * (2 : ℤ) ^ n + b * 3 = 1 := by
    induction n with
    | zero => exact ⟨1, 0, by norm_num⟩
    | succ n ih =>
        obtain ⟨a, b, hab⟩ := ih
        exact ⟨-a, b + a * (2 : ℤ) ^ n, by rw [← hab]; ring⟩
  have hinf_bot (n : ℕ) : s n ⊓ T = ⊥ := le_bot_iff.mp <| by
    rw [← Subobject.arrow_factors_iff_le]
    let w : Z ⟶ ((s n ⊓ T : Subobject (op Z)) : (ModuleCat.{0} ℤ)ᵒᵖ).unop :=
      (s n ⊓ T).arrow.unop
    have hfac1 : (s n).Factors (s n ⊓ T).arrow :=
      Subobject.factors_of_le _ (Subobject.inf_le_left (s n) T) (Subobject.factors_self _)
    have hfac2 : T.Factors (s n ⊓ T).arrow :=
      Subobject.factors_of_le _ (Subobject.inf_le_right (s n) T) (Subobject.factors_self _)
    have hw1 : w = (s n).arrow.unop ≫ ((s n).factorThru _ hfac1).unop :=
      Quiver.Hom.op_inj ((s n).factorThru_arrow _ hfac1).symm
    have hw2 : w = T.arrow.unop ≫ (T.factorThru _ hfac2).unop :=
      Quiver.Hom.op_inj (T.factorThru_arrow _ hfac2).symm
    have hpow0 : w.hom ((2 : ℤ) ^ n) = 0 := by
      have hp : (qPow n).hom ((2 : ℤ) ^ n) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
      have hs_eq :
          (s n).arrow.unop = qPow n ≫ (Subobject.underlyingIso (qPow n).op).hom.unop := by
        dsimp [s]
        exact Quiver.Hom.op_inj (Subobject.underlyingIso_hom_comp_eq_mk (qPow n).op).symm
      have hsn0 : (s n).arrow.unop.hom ((2 : ℤ) ^ n) = 0 := by
        rw [hs_eq, ModuleCat.hom_comp, LinearMap.comp_apply, hp, map_zero]
      rw [hw1, ModuleCat.hom_comp, LinearMap.comp_apply, hsn0, map_zero]
    have h3_0 : w.hom 3 = 0 := by
      have hq3_0 : q3.hom 3 = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
      have ht_eq : T.arrow.unop = q3 ≫ (Subobject.underlyingIso q3.op).hom.unop := by
        dsimp [T]
        exact Quiver.Hom.op_inj (Subobject.underlyingIso_hom_comp_eq_mk q3.op).symm
      have ht0 : T.arrow.unop.hom 3 = 0 := by
        rw [ht_eq, ModuleCat.hom_comp, LinearMap.comp_apply, hq3_0, map_zero]
      rw [hw2, ModuleCat.hom_comp, LinearMap.comp_apply, ht0, map_zero]
    obtain ⟨a, b, hab⟩ := hbezout n
    have hw_one : w.hom 1 = 0 := by
      have h1 := w.hom.map_add (a • (2 : ℤ) ^ n) (b • (3 : ℤ))
      rw [w.hom.map_smul, w.hom.map_smul, smul_eq_mul, smul_eq_mul, hab, hpow0, h3_0] at h1
      simpa using h1
    have hw_zero : w = 0 := by
      ext1; apply LinearMap.ext_ring; exact hw_one
    exact ⟨0, by rw [zero_comp]; exact Quiver.Hom.unop_inj (by simpa [w] using hw_zero.symm)⟩
  have hlub_inf := HasSubobjectAB5.isLUB_range_inf hs_mono.directed_le hs_lub T
  have hT_le_bot : T ≤ ⊥ := by
    simpa only [top_inf_eq] using hlub_inf.2 (by rintro _ ⟨n, rfl⟩; exact (hinf_bot n).le)
  have hq3_zero : q3 = 0 := by
    have hfac : (⊥ : Subobject (op Z)).Factors q3.op :=
      (Subobject.mk_le_iff_factors q3.op ⊥).mp hT_le_bot
    have h0 : q3.op = 0 := by
      rw [← (⊥ : Subobject (op Z)).factorThru_arrow q3.op hfac,
        (IsZero.of_iso (isZero_zero _) Subobject.botCoeIsoZero).eq_of_tgt
          ((⊥ : Subobject (op Z)).factorThru q3.op hfac) 0, zero_comp]
    exact Quiver.Hom.op_inj h0
  have h1_zero : q3.hom 1 = 0 := by rw [hq3_zero]; rfl
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h1_zero)
  omega

end SeparationWitnesses

end CategoryTheory
