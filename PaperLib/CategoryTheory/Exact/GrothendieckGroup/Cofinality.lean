module

public import Mathlib.CategoryTheory.Limits.Preserves.Opposites
public import TauCeti.CategoryTheory.Exact.Karoubi
public import TauCeti.CategoryTheory.GrothendieckGroup.FiniteDimensionalVectorSpace
public import TauCeti.CategoryTheory.GrothendieckGroup.Monoidal.Basic
public import TauCeti.CategoryTheory.GrothendieckGroup.Triangulated

import Mathlib.CategoryTheory.Idempotents.FunctorExtension
import TauCeti.CategoryTheory.Preadditive.EilenbergSwindle

/-!
# Opposite Duality, Eilenberg Swindle Vanishing, Additive Cofinality, and Karoubi Stabilization

Opposite-category duality, Eilenberg swindle vanishing, additive cofinality, Thomason's subgroup
classification, and Karoubi stabilization for `SplitK0`, `ExactK0`, `AbelianK0`, `TriangulatedK0`.

## Main definitions

* `PaperLib.SplitK0.opEquiv`, `PaperLib.SplitK0.opRingEquiv`, `PaperLib.ExactK0.opEquiv`,
  `PaperLib.AbelianK0.opEquiv`, `PaperLib.TriangulatedK0.opEquiv`: opposite duality `[Xᵒᵖ] ↦ [X]`.
* `PaperLib.CategoryTheory.Functor.IsAdditivelyCofinal`,
  `PaperLib.CategoryTheory.ObjectProperty.IsAdditivelyCofinal`,
  `PaperLib.CategoryTheory.ObjectProperty.IsSummandCancelable`: additive cofinality and summand
  cancellation predicates.
* `PaperLib.SplitK0.classPreimage`, `PaperLib.SplitK0.thomasonCofinalOrderIso`: Thomason's order
  isomorphism classifying summand-cancelable cofinal subcategories by subgroups of `SplitK0`.
* `PaperLib.SplitK0.toKaroubiEquiv`, `PaperLib.ExactK0.toKaroubiEquiv`: Karoubi-completion
  equivalences for idempotent-complete categories.
* `PaperLib.CategoryTheory.ObjectProperty.evenFinrankProp`: even-dimensional `ℚ`-vector space
  separation witness.

## Main results

* `PaperLib.SplitK0.of_eq_zero_of_retract_hasCoproduct`,
  `PaperLib.SplitK0.subsingleton_of_hasProduct` (and `PaperLib.ExactK0`, `PaperLib.AbelianK0`,
  `PaperLib.TriangulatedK0` analogues): Eilenberg swindle vanishing.
* `PaperLib.SplitK0.map_injective_of_isAdditivelyCofinal`,
  `PaperLib.SplitK0.of_mem_range_map_iff_of_isAdditivelyCofinal`: cofinal injectivity and
  stabilization criterion.
* `PaperLib.CategoryTheory.Idempotents.instEssentiallySmallKaroubi`,
  `PaperLib.SplitK0.map_toKaroubi_injective`,
  `PaperLib.SplitK0.of_mem_range_map_toKaroubi_iff`: Karoubi stabilization and Wall's criterion.

## References

* Charles A. Weibel, *The K-Book: An Introduction to Algebraic K-theory*, AMS, 2013.
* R. W. Thomason, *The classification of triangulated subcategories*, Compositio Math. 105 (1997),
  1–27, DOI `10.1023/a:1017932514274`.
* C. T. C. Wall, *Finiteness Conditions for CW-Complexes*, Ann. of Math. 81 (1965), 56–69,
  DOI `10.2307/1970382`.
* Richard G. Swan, *Algebraic K-theory*, Lecture Notes in Mathematics 76, Springer, 1968,
  DOI `10.1007/bfb0080281`.
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.Pretriangulated CategoryTheory.Idempotents ZeroObject Opposite

universe w w' v v' u u'
namespace PaperLib.CategoryTheory

/-- The covariant opposite monoidal structure on `Cᵒᵖ` inherits preadditivity of tensoring. -/
scoped instance instMonoidalPreadditiveOpposite {C : Type u} [Category.{v} C] [Preadditive C]
    [MonoidalCategory C] [MonoidalPreadditive C] : MonoidalPreadditive Cᵒᵖ where
  whiskerLeft_zero := Quiver.Hom.unop_inj (by simp)
  zero_whiskerRight := Quiver.Hom.unop_inj (by simp)
  whiskerLeft_add _ _ := Quiver.Hom.unop_inj (by simp)
  add_whiskerRight _ _ := Quiver.Hom.unop_inj (by simp)

/-- Zero-morphism preservation passes to opposite functors. -/
scoped instance instPreservesZeroMorphismsOpposite {B : Type u'} [Category.{v'} B]
    [HasZeroMorphisms B] {C : Type u} [Category.{v} C] [HasZeroMorphisms C]
    (F : B ⥤ C) [F.PreservesZeroMorphisms] :
    F.op.PreservesZeroMorphisms := ⟨fun _ _ ↦ Quiver.Hom.unop_inj (by simp)⟩

/-- Preserving all binary biproducts implies preserving pair-indexed biproducts. -/
scoped instance instPreservesPairBiproductsOfBinaryBiproducts
    {B : Type u'} [Category.{v'} B] [HasZeroMorphisms B] {C : Type u} [Category.{v} C]
    [HasZeroMorphisms C] (F : B ⥤ C) [F.PreservesZeroMorphisms] [PreservesBinaryBiproducts F] :
    PreservesBiproductsOfShape WalkingPair F :=
  ⟨fun {f} ↦ by
    rw [show f = pairFunction (f .left) (f .right) by ext j; cases j <;> rfl]
    refine ⟨fun {b} hb ↦ ?_⟩
    have hb' := (F.mapBinaryBicone b.toBinaryBicone).toBiconeIsBilimit.invFun
      (isBinaryBilimitOfPreserves F (b.toBinaryBiconeIsBilimit.invFun hb))
    let e : Discrete.functor (pairFunction (F.obj (f .left)) (F.obj (f .right))) ≅
        Discrete.functor (F.obj ∘ pairFunction (f .left) (f .right)) :=
      Discrete.natIso fun ⟨j⟩ ↦ by cases j <;> exact Iso.refl _
    exact ⟨⟨IsLimit.ofIsoLimit ((IsLimit.postcomposeHomEquiv e _).symm hb'.isLimit)
        (Cone.ext (Iso.refl _) fun ⟨j⟩ ↦ by
          cases j <;> (change F.map _ ≫ 𝟙 _ = 𝟙 _ ≫ F.map _; simp)),
      IsColimit.ofIsoColimit ((IsColimit.precomposeInvEquiv e _).symm hb'.isColimit)
        (Cocone.ext (Iso.refl _) fun ⟨j⟩ ↦ by
          cases j <;> (change (𝟙 _ ≫ F.map _) ≫ 𝟙 _ = F.map _; simp))⟩⟩⟩

/-- Binary-biproduct preservation passes to opposite functors. -/
scoped instance instPreservesBinaryBiproductsOpposite {B : Type u'} [Category.{v'} B]
    [HasZeroMorphisms B] {C : Type u} [Category.{v} C] [HasZeroMorphisms C]
    (F : B ⥤ C) [F.PreservesZeroMorphisms] [PreservesBinaryBiproducts F] :
    PreservesBinaryBiproducts F.op :=
  ⟨fun {X Y} ↦ ⟨fun {b} hb ↦ by
    let b' : BinaryBicone X.unop Y.unop :=
      { pt := b.pt.unop, fst := b.inl.unop, snd := b.inr.unop, inl := b.fst.unop, inr := b.snd.unop,
        inl_fst := Quiver.Hom.op_inj (by simp), inl_snd := Quiver.Hom.op_inj (by simp),
        inr_fst := Quiver.Hom.op_inj (by simp), inr_snd := Quiver.Hom.op_inj (by simp) }
    have hF := (isBinaryBilimitOfPreserves F (b := b')
      ⟨BinaryCofan.IsColimit.unop hb.isColimit, BinaryFan.IsLimit.unop hb.isLimit⟩).op
    exact ⟨⟨IsLimit.ofIsoLimit hF.isLimit
        (Cone.ext (Iso.refl _) fun ⟨j⟩ ↦ by cases j <;> exact (Category.id_comp _).symm),
      IsColimit.ofIsoColimit hF.isColimit
        (Cocone.ext (Iso.refl _) fun ⟨j⟩ ↦ by cases j <;> exact Category.comp_id _)⟩⟩⟩⟩

/-- Any additive functor preserves binary biproducts. -/
scoped instance instPreservesBinaryBiproductsOfAdditive {B : Type u'} [Category.{v'} B]
    [Preadditive B] {C : Type u} [Category.{v} C] [Preadditive C] (F : B ⥤ C) [F.Additive] :
    PreservesBinaryBiproducts F := preservesBinaryBiproducts_of_preservesBiproducts F

section FullSubcategoryBiproducts
open _root_.CategoryTheory.ObjectProperty
variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C] [HasBinaryBiproducts C]
  (P : ObjectProperty C) [P.IsClosedUnderIsomorphisms] [P.IsClosedUnderBinaryProducts]

/-- A full subcategory closed under isomorphisms and binary products inherits binary biproducts. -/
noncomputable scoped instance ObjectProperty.instHasBinaryBiproductsFullSubcategory :
    HasBinaryBiproducts P.FullSubcategory :=
  ⟨fun X Y ↦ HasBinaryBiproduct.mk
    ⟨{ pt := ⟨X.obj ⊞ Y.obj, P.prop_biprod_of_isClosedUnderBinaryProducts X.property Y.property⟩
       fst := homMk biprod.fst, snd := homMk biprod.snd
       inl := homMk biprod.inl, inr := homMk biprod.inr
       inl_fst := hom_ext _ biprod.inl_fst, inl_snd := hom_ext _ biprod.inl_snd
       inr_fst := hom_ext _ biprod.inr_fst, inr_snd := hom_ext _ biprod.inr_snd },
    ⟨BinaryFan.IsLimit.mk _ (fun f g ↦ homMk (biprod.lift f.hom g.hom))
        (fun f g ↦ hom_ext _ (biprod.lift_fst f.hom g.hom))
        (fun f g ↦ hom_ext _ (biprod.lift_snd f.hom g.hom))
        (fun f g m h₁ h₂ ↦ hom_ext _ <| biprod.hom_ext m.hom (biprod.lift f.hom g.hom)
          ((congrArg InducedCategory.Hom.hom h₁).trans (biprod.lift_fst f.hom g.hom).symm)
          ((congrArg InducedCategory.Hom.hom h₂).trans (biprod.lift_snd f.hom g.hom).symm)),
      BinaryCofan.IsColimit.mk _ (fun f g ↦ homMk (biprod.desc f.hom g.hom))
        (fun f g ↦ hom_ext _ (biprod.inl_desc f.hom g.hom))
        (fun f g ↦ hom_ext _ (biprod.inr_desc f.hom g.hom))
        (fun f g m h₁ h₂ ↦ hom_ext _ <| biprod.hom_ext' m.hom (biprod.desc f.hom g.hom)
          ((congrArg InducedCategory.Hom.hom h₁).trans (biprod.inl_desc f.hom g.hom).symm)
          ((congrArg InducedCategory.Hom.hom h₂).trans (biprod.inr_desc f.hom g.hom).symm))⟩⟩⟩

/-- Full-subcategory inclusions closed under isomorphisms and binary products preserve binary
biproducts. -/
scoped instance ObjectProperty.instPreservesBinaryBiproductsFullSubcategory :
    PreservesBinaryBiproducts P.ι := by
  have : P.IsClosedUnderBinaryCoproducts :=
    _root_.CategoryTheory.ObjectProperty.IsClosedUnderColimitsOfShape.mk'
      fun _ ⟨F, hF⟩ ↦ P.prop_of_iso
        ((biprod.isoCoprod _ _).trans (HasColimit.isoOfNatIso (diagramIsoPair F)).symm)
        (P.prop_biprod_of_isClosedUnderBinaryProducts (hF ⟨.left⟩) (hF ⟨.right⟩))
  have : HasLimitsOfShape (Discrete WalkingPair) C := hasBinaryProducts_of_hasBinaryBiproducts
  have : HasColimitsOfShape (Discrete WalkingPair) C := hasBinaryCoproducts_of_hasBinaryBiproducts
  have : PreservesBiproductsOfShape WalkingPair P.ι := inferInstance
  exact preservesBinaryBiproducts_of_preservesBiproducts P.ι
end FullSubcategoryBiproducts
end PaperLib.CategoryTheory

/-! ### 1. Opposite duality for categorical Grothendieck groups -/
namespace PaperLib
open TauCeti
open scoped PaperLib.CategoryTheory

section SplitOpposite
variable (C : Type u) [Category.{v} C] [HasZeroMorphisms C] [HasBinaryBiproducts C]
  [EssentiallySmall.{w} C]
private noncomputable def SplitK0.opToUnopInv : SplitK0.AdditiveInvariant Cᵒᵖ (SplitK0 C) :=
  ⟨fun X ↦ SplitK0.of X.unop, fun _ _ e ↦ SplitK0.of_congr e.unop.symm, fun X Y ↦
    (SplitK0.of_congr ((biprod.opIso X.unop Y.unop).trans
      (biprod.mapIso (Iso.refl X) (Iso.refl Y))).unop).trans (SplitK0.of_biprod X.unop Y.unop)⟩

private noncomputable def SplitK0.unopToOpInv : SplitK0.AdditiveInvariant C (SplitK0 Cᵒᵖ) :=
  ⟨fun X ↦ SplitK0.of (op X), fun _ _ e ↦ SplitK0.of_congr e.op.symm, fun X Y ↦
    (SplitK0.of_congr (biprod.opIso X Y)).trans (SplitK0.of_biprod (op X) (op Y))⟩

/-- Opposite-category duality for split Grothendieck groups: `[Xᵒᵖ] ↦ [X]`. -/
noncomputable def SplitK0.opEquiv : SplitK0 Cᵒᵖ ≃+ SplitK0 C :=
  AddMonoidHom.toAddEquiv (SplitK0.lift (SplitK0.opToUnopInv C))
    (SplitK0.lift (SplitK0.unopToOpInv C))
    (SplitK0.hom_ext fun _ ↦ by simp [SplitK0.lift_of, SplitK0.opToUnopInv, SplitK0.unopToOpInv])
    (SplitK0.hom_ext fun _ ↦ by simp [SplitK0.lift_of, SplitK0.opToUnopInv, SplitK0.unopToOpInv])

variable {C}
/-- `SplitK0.opEquiv` sends the class of `op X` to the class of `X`. -/
lemma SplitK0.opEquiv_of_op (X : C) :
    SplitK0.opEquiv C (SplitK0.of (op X)) = (SplitK0.of X : SplitK0 C) :=
  SplitK0.lift_of (SplitK0.opToUnopInv C) (op X)

@[simp] lemma SplitK0.opEquiv_of (Y : Cᵒᵖ) :
    SplitK0.opEquiv C (SplitK0.of Y) = (SplitK0.of Y.unop : SplitK0 C) :=
  SplitK0.lift_of (SplitK0.opToUnopInv C) Y

@[simp] lemma SplitK0.opEquiv_symm_of (X : C) :
    (SplitK0.opEquiv C).symm (SplitK0.of X) = (SplitK0.of (op X) : SplitK0 Cᵒᵖ) :=
  SplitK0.lift_of (SplitK0.unopToOpInv C) X

/-- Naturality of `SplitK0.opEquiv` in functors preserving zero morphisms and binary biproducts. -/
theorem SplitK0.opEquiv_map {D : Type u'} [Category.{v'} D] [HasZeroMorphisms D]
    [HasBinaryBiproducts D] [EssentiallySmall.{w'} D] (F : C ⥤ D) [F.PreservesZeroMorphisms]
    [PreservesBinaryBiproducts F] (x : SplitK0 Cᵒᵖ) :
    SplitK0.opEquiv D (SplitK0.map F.op x) = SplitK0.map F (SplitK0.opEquiv C x) :=
  DFunLike.congr_fun (SplitK0.hom_ext
    (f := (SplitK0.opEquiv D).toAddMonoidHom.comp (SplitK0.map F.op))
    (g := (SplitK0.map F).comp (SplitK0.opEquiv C).toAddMonoidHom) fun _ ↦ by simp) x
end SplitOpposite
section SplitOppositeRing
variable (C : Type u) [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  [MonoidalPreadditive C] [HasBinaryBiproducts C] [EssentiallySmall.{w} C]

/-- Monoidal upgrade of `SplitK0.opEquiv` under the covariant opposite monoidal structure. -/
noncomputable def SplitK0.opRingEquiv : SplitK0 Cᵒᵖ ≃+* SplitK0 C :=
  AddEquiv.toRingEquiv (SplitK0.opEquiv C) fun x y ↦ by
    let lhs : SplitK0 Cᵒᵖ →+ SplitK0 Cᵒᵖ →+ SplitK0 C :=
      AddMonoidHom.compr₂ (AddMonoidHom.mul : SplitK0 Cᵒᵖ →+ SplitK0 Cᵒᵖ →+ SplitK0 Cᵒᵖ)
        (SplitK0.opEquiv C).toAddMonoidHom
    let rhs : SplitK0 Cᵒᵖ →+ SplitK0 Cᵒᵖ →+ SplitK0 C :=
      (AddMonoidHom.compl₂ (AddMonoidHom.mul : SplitK0 C →+ SplitK0 C →+ SplitK0 C)
        (SplitK0.opEquiv C).toAddMonoidHom).comp (SplitK0.opEquiv C).toAddMonoidHom
    have h : lhs = rhs := SplitK0.hom_ext fun X ↦ SplitK0.hom_ext fun Y ↦ by simp [lhs, rhs]
    exact DFunLike.congr_fun (DFunLike.congr_fun h x) y

variable {C}
@[simp] lemma SplitK0.opRingEquiv_apply (x : SplitK0 Cᵒᵖ) :
    SplitK0.opRingEquiv C x = SplitK0.opEquiv C x := by rfl

/-- `SplitK0.opRingEquiv` sends the class of `op X` to the class of `X`. -/
lemma SplitK0.opRingEquiv_of_op (X : C) :
    SplitK0.opRingEquiv C (SplitK0.of (op X)) = SplitK0.of X := SplitK0.opEquiv_of_op X

@[simp] lemma SplitK0.opRingEquiv_symm_of (X : C) :
    (SplitK0.opRingEquiv C).symm (SplitK0.of X) = SplitK0.of (op X) := SplitK0.opEquiv_symm_of X
end SplitOppositeRing
section ExactOpposite
variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]
  [EssentiallySmall.{w} C] (E : ExactStructure C)
private noncomputable def ExactK0.opToUnopInv : ExactK0.AdditiveInvariant E.op (ExactK0 E) where
  obj X := ExactK0.of X.unop
  map_conflation {S} hS := (ExactK0.of_conflation ((E.op_conflation S).mp hS)).trans (add_comm _ _)

private noncomputable def ExactK0.unopToOpInv : ExactK0.AdditiveInvariant E (ExactK0 E.op) where
  obj X := ExactK0.of (op X)
  map_conflation {S} hS :=
    (ExactK0.of_conflation ((E.op_conflation_op_iff S).mpr hS)).trans (add_comm _ _)

/-- Opposite-category duality for Quillen exact Grothendieck groups: `[Xᵒᵖ] ↦ [X]`. -/
noncomputable def ExactK0.opEquiv : ExactK0 E.op ≃+ ExactK0 E :=
  AddMonoidHom.toAddEquiv (ExactK0.lift (ExactK0.opToUnopInv E))
    (ExactK0.lift (ExactK0.unopToOpInv E))
    (ExactK0.hom_ext fun _ ↦ by simp [ExactK0.lift_of, ExactK0.opToUnopInv, ExactK0.unopToOpInv])
    (ExactK0.hom_ext fun _ ↦ by simp [ExactK0.lift_of, ExactK0.opToUnopInv, ExactK0.unopToOpInv])

/-- `ExactK0.opEquiv` sends the class of `op X` to the class of `X`. -/
lemma ExactK0.opEquiv_of_op (X : C) :
    ExactK0.opEquiv E (ExactK0.of (op X)) = (ExactK0.of X : ExactK0 E) :=
  ExactK0.lift_of (ExactK0.opToUnopInv E) (op X)

@[simp] lemma ExactK0.opEquiv_of (Y : Cᵒᵖ) :
    ExactK0.opEquiv E (ExactK0.of Y) = (ExactK0.of Y.unop : ExactK0 E) :=
  ExactK0.lift_of (ExactK0.opToUnopInv E) Y

@[simp] lemma ExactK0.opEquiv_symm_of (X : C) :
    (ExactK0.opEquiv E).symm (ExactK0.of X) = (ExactK0.of (op X) : ExactK0 E.op) :=
  ExactK0.lift_of (ExactK0.unopToOpInv E) X

/-- Naturality of `ExactK0.opEquiv` in conflation-exact functors. -/
theorem ExactK0.opEquiv_map {D : Type u'} [Category.{v'} D] [Preadditive D] [HasZeroObject D]
    [HasBinaryBiproducts D] [EssentiallySmall.{w'} D] {E' : ExactStructure D}
    (F : C ⥤ D) [F.Additive] (hF : E.IsConflationExact E' F) (x : ExactK0 E.op) :
    ExactK0.opEquiv E' (ExactK0.map F.op hF.op x) = ExactK0.map F hF (ExactK0.opEquiv E x) :=
  DFunLike.congr_fun (ExactK0.hom_ext
    (f := (ExactK0.opEquiv E').toAddMonoidHom.comp (ExactK0.map F.op hF.op))
    (g := (ExactK0.map F hF).comp (ExactK0.opEquiv E).toAddMonoidHom) fun _ ↦ by simp) x

/-- Compatibility of `ExactK0.opEquiv` with `ExactK0.fromSplit`. -/
theorem ExactK0.opEquiv_fromSplit (x : SplitK0 Cᵒᵖ) :
    ExactK0.opEquiv E (ExactK0.fromSplit E.op x) = ExactK0.fromSplit E (SplitK0.opEquiv C x) :=
  DFunLike.congr_fun (SplitK0.hom_ext
    (f := (ExactK0.opEquiv E).toAddMonoidHom.comp (ExactK0.fromSplit E.op))
    (g := (ExactK0.fromSplit E).comp (SplitK0.opEquiv C).toAddMonoidHom) fun _ ↦ by simp) x
end ExactOpposite
section AbelianOpposite
variable (C : Type u) [Category.{v} C] [Abelian C]
private lemma AbelianK0.abelian_op_conflation_iff (S : ShortComplex Cᵒᵖ) :
    (ExactStructure.abelian Cᵒᵖ).Conflation S ↔ (ExactStructure.abelian C).op.Conflation S := by
  rw [ExactStructure.op_conflation, ExactStructure.abelian_conflation_unop_iff]
variable [EssentiallySmall.{w} C]
/-- Opposite-category duality for abelian Grothendieck groups: `[Xᵒᵖ] ↦ [X]`. -/
noncomputable def AbelianK0.opEquiv : AbelianK0 Cᵒᵖ ≃+ AbelianK0 C :=
  (AbelianK0.toExactK0 Cᵒᵖ).trans <|
    (ExactK0.ofLEEquiv (AbelianK0.abelian_op_conflation_iff C)).trans <|
      (ExactK0.opEquiv (ExactStructure.abelian C)).trans (AbelianK0.toExactK0 C).symm

variable {C}
/-- `AbelianK0.opEquiv` sends the class of `op X` to the class of `X`. -/
lemma AbelianK0.opEquiv_of_op (X : C) :
    AbelianK0.opEquiv C (AbelianK0.of (op X)) = (AbelianK0.of X : AbelianK0 C) := by
  simp [AbelianK0.opEquiv]

@[simp] lemma AbelianK0.opEquiv_of (Y : Cᵒᵖ) :
    AbelianK0.opEquiv C (AbelianK0.of Y) = (AbelianK0.of Y.unop : AbelianK0 C) := by
  simp [AbelianK0.opEquiv]

@[simp] lemma AbelianK0.opEquiv_symm_of (X : C) :
    (AbelianK0.opEquiv C).symm (AbelianK0.of X) = (AbelianK0.of (op X) : AbelianK0 Cᵒᵖ) :=
  (AbelianK0.opEquiv C).injective (by simp)

/-- Naturality of `AbelianK0.opEquiv` with respect to exact functors. -/
theorem AbelianK0.opEquiv_map {D : Type u'} [Category.{v'} D] [Abelian D] [EssentiallySmall.{w'} D]
    (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (x : AbelianK0 Cᵒᵖ) :
    have : PreservesFiniteLimits F.op := Limits.preservesFiniteLimits_op F
    have : PreservesFiniteColimits F.op := Limits.preservesFiniteColimits_op F
    AbelianK0.opEquiv D (AbelianK0.map F.op x) = AbelianK0.map F (AbelianK0.opEquiv C x) := by
  have : PreservesFiniteLimits F.op := Limits.preservesFiniteLimits_op F
  have : PreservesFiniteColimits F.op := Limits.preservesFiniteColimits_op F
  exact DFunLike.congr_fun (AbelianK0.hom_ext
    (f := (AbelianK0.opEquiv D).toAddMonoidHom.comp (AbelianK0.map F.op))
    (g := (AbelianK0.map F).comp (AbelianK0.opEquiv C).toAddMonoidHom) fun _ ↦ by simp) x

/-- Compatibility of `AbelianK0.opEquiv` with `AbelianK0.fromSplit`. -/
theorem AbelianK0.opEquiv_fromSplit (x : SplitK0 Cᵒᵖ) :
    AbelianK0.opEquiv C (AbelianK0.fromSplit Cᵒᵖ x) =
      AbelianK0.fromSplit C (SplitK0.opEquiv C x) :=
  DFunLike.congr_fun (SplitK0.hom_ext
    (f := (AbelianK0.opEquiv C).toAddMonoidHom.comp (AbelianK0.fromSplit Cᵒᵖ))
    (g := (AbelianK0.fromSplit C).comp (SplitK0.opEquiv C).toAddMonoidHom) fun _ ↦ by simp) x
end AbelianOpposite
section TriangulatedOpposite
open scoped CategoryTheory.Pretriangulated.Opposite
variable (C : Type u) [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [EssentiallySmall.{w} C]
private noncomputable def TriangulatedK0.opToUnopInv :
    TriangulatedK0.AdditiveInvariant Cᵒᵖ (TriangulatedK0 C) :=
  ⟨fun X ↦ TriangulatedK0.of X.unop, fun {T} hT ↦ by
    have h := TriangulatedK0.of_distTriang (unop_distinguished T hT)
    dsimp [triangleOpEquivalence] at h; exact h.trans (add_comm _ _)⟩

private noncomputable def TriangulatedK0.unopToOpInv :
    TriangulatedK0.AdditiveInvariant C (TriangulatedK0 Cᵒᵖ) :=
  ⟨fun X ↦ TriangulatedK0.of (op X), fun {T} hT ↦ by
    have h := TriangulatedK0.of_distTriang (op_distinguished T hT)
    dsimp [triangleOpEquivalence] at h; exact h.trans (add_comm _ _)⟩

/-- Opposite-category duality for triangulated Grothendieck groups: `[Xᵒᵖ] ↦ [X]`. -/
noncomputable def TriangulatedK0.opEquiv : TriangulatedK0 Cᵒᵖ ≃+ TriangulatedK0 C :=
  AddMonoidHom.toAddEquiv (TriangulatedK0.lift (TriangulatedK0.opToUnopInv C))
    (TriangulatedK0.lift (TriangulatedK0.unopToOpInv C))
    (TriangulatedK0.hom_ext fun _ ↦ by
      simp [TriangulatedK0.lift_of, TriangulatedK0.opToUnopInv, TriangulatedK0.unopToOpInv])
    (TriangulatedK0.hom_ext fun _ ↦ by
      simp [TriangulatedK0.lift_of, TriangulatedK0.opToUnopInv, TriangulatedK0.unopToOpInv])

variable {C}
/-- `TriangulatedK0.opEquiv` sends the class of `op X` to the class of `X`. -/
lemma TriangulatedK0.opEquiv_of_op (X : C) :
    TriangulatedK0.opEquiv C (TriangulatedK0.of (op X)) =
      (TriangulatedK0.of X : TriangulatedK0 C) :=
  TriangulatedK0.lift_of (TriangulatedK0.opToUnopInv C) (op X)

@[simp] lemma TriangulatedK0.opEquiv_of (Y : Cᵒᵖ) :
    TriangulatedK0.opEquiv C (TriangulatedK0.of Y) =
      (TriangulatedK0.of Y.unop : TriangulatedK0 C) :=
  TriangulatedK0.lift_of (TriangulatedK0.opToUnopInv C) Y

@[simp] lemma TriangulatedK0.opEquiv_symm_of (X : C) :
    (TriangulatedK0.opEquiv C).symm (TriangulatedK0.of X) =
      (TriangulatedK0.of (op X) : TriangulatedK0 Cᵒᵖ) :=
  TriangulatedK0.lift_of (TriangulatedK0.unopToOpInv C) X

/-- Naturality of `TriangulatedK0.opEquiv` with respect to triangulated functors. -/
theorem TriangulatedK0.opEquiv_map {D : Type u'} [Category.{v'} D] [Preadditive D]
    [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
    [EssentiallySmall.{w'} D] (F : C ⥤ D) [F.CommShift ℤ] [F.IsTriangulated]
    (x : TriangulatedK0 Cᵒᵖ) :
    TriangulatedK0.opEquiv D (TriangulatedK0.map F.op x) =
      TriangulatedK0.map F (TriangulatedK0.opEquiv C x) :=
  DFunLike.congr_fun (TriangulatedK0.hom_ext
    (f := (TriangulatedK0.opEquiv D).toAddMonoidHom.comp (TriangulatedK0.map F.op))
    (g := (TriangulatedK0.map F).comp (TriangulatedK0.opEquiv C).toAddMonoidHom) fun _ ↦ by simp) x

/-- Compatibility of `TriangulatedK0.opEquiv` with `TriangulatedK0.fromSplit`. -/
theorem TriangulatedK0.opEquiv_fromSplit (x : SplitK0 Cᵒᵖ) :
    TriangulatedK0.opEquiv C (TriangulatedK0.fromSplit Cᵒᵖ x) =
      TriangulatedK0.fromSplit C (SplitK0.opEquiv C x) :=
  DFunLike.congr_fun (SplitK0.hom_ext
    (f := (TriangulatedK0.opEquiv C).toAddMonoidHom.comp (TriangulatedK0.fromSplit Cᵒᵖ))
    (g := (TriangulatedK0.fromSplit C).comp (SplitK0.opEquiv C).toAddMonoidHom) fun _ ↦ by simp) x

/-- Shift compatibility in `TriangulatedK0 Cᵒᵖ`: `[op X⟦n⟧] = (-1)^n • [op X]`. -/
theorem TriangulatedK0.of_op_shift (n : ℤ) (X : C) :
    (TriangulatedK0.of ((op X)⟦n⟧) : TriangulatedK0 Cᵒᵖ) =
      (n.negOnePow : ℤ) • TriangulatedK0.of (op X) := TriangulatedK0.of_shift n (op X)

/-- `TriangulatedK0.opEquiv` intertwines the shift action on `Cᵒᵖ` with `(-1)^n`. -/
theorem TriangulatedK0.opEquiv_of_shift (n : ℤ) (Y : Cᵒᵖ) :
    TriangulatedK0.opEquiv C (TriangulatedK0.of (Y⟦n⟧)) =
      (n.negOnePow : ℤ) • TriangulatedK0.opEquiv C (TriangulatedK0.of Y) := by
  rw [TriangulatedK0.of_shift, map_zsmul]
end TriangulatedOpposite

/-! ### 2. Eilenberg swindle vanishing and vector-space separation -/

section EilenbergSwindle
variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]
  [EssentiallySmall.{w} C]

omit [HasZeroObject C] in
/-- Retract Eilenberg swindle (coproduct form) for `SplitK0`. -/
theorem SplitK0.of_eq_zero_of_retract_hasCoproduct {X Y : C} (r : Retract X Y)
    [HasCoproduct fun _ : ℕ ↦ Y] : (SplitK0.of X : SplitK0 C) = 0 :=
  add_eq_right.mp ((SplitK0.of_biprod _ _).symm.trans (SplitK0.of_congr r.biprodSigmaIso))

omit [HasZeroObject C] in
/-- Retract Eilenberg swindle (product form) for `SplitK0`. -/
theorem SplitK0.of_eq_zero_of_retract_hasProduct {X Y : C} (r : Retract X Y)
    [HasProduct fun _ : ℕ ↦ Y] : (SplitK0.of X : SplitK0 C) = 0 := by
  have rop : Retract (op X) (op Y) := ⟨r.r.op, r.i.op, Quiver.Hom.unop_inj (by simp)⟩
  rw [← SplitK0.opEquiv_of_op (C := C) X, SplitK0.of_eq_zero_of_retract_hasCoproduct rop, map_zero]

omit [HasZeroObject C] in
/-- Global Eilenberg swindle (coproduct form) for `SplitK0`. -/
theorem SplitK0.subsingleton_of_hasCoproduct [∀ X : C, HasCoproduct fun _ : ℕ ↦ X] :
    Subsingleton (SplitK0 C) :=
  subsingleton_of_forall_eq 0 fun x ↦ SplitK0.induction_on x rfl
    (fun X ↦ SplitK0.of_eq_zero_of_retract_hasCoproduct (Retract.refl X))
    (fun _ _ ha hb ↦ by rw [ha, hb, add_zero]) (fun _ ha ↦ by rw [ha, neg_zero])

omit [HasZeroObject C] in
/-- Global Eilenberg swindle (product form) for `SplitK0`. -/
theorem SplitK0.subsingleton_of_hasProduct [∀ X : C, HasProduct fun _ : ℕ ↦ X] :
    Subsingleton (SplitK0 C) :=
  subsingleton_of_forall_eq 0 fun x ↦ SplitK0.induction_on x rfl
    (fun X ↦ SplitK0.of_eq_zero_of_retract_hasProduct (Retract.refl X))
    (fun _ _ ha hb ↦ by rw [ha, hb, add_zero]) (fun _ ha ↦ by rw [ha, neg_zero])

/-- Retract Eilenberg swindle (coproduct form) for `ExactK0`. -/
theorem ExactK0.of_eq_zero_of_retract_hasCoproduct (E : ExactStructure C) {X Y : C}
    (r : Retract X Y) [HasCoproduct fun _ : ℕ ↦ Y] : (ExactK0.of X : ExactK0 E) = 0 := by
  rw [← ExactK0.fromSplit_of (E := E), SplitK0.of_eq_zero_of_retract_hasCoproduct r, map_zero]

/-- Retract Eilenberg swindle (product form) for `ExactK0`. -/
theorem ExactK0.of_eq_zero_of_retract_hasProduct (E : ExactStructure C) {X Y : C}
    (r : Retract X Y) [HasProduct fun _ : ℕ ↦ Y] : (ExactK0.of X : ExactK0 E) = 0 := by
  rw [← ExactK0.fromSplit_of (E := E), SplitK0.of_eq_zero_of_retract_hasProduct r, map_zero]

/-- Global Eilenberg swindle (coproduct form) for `ExactK0`. -/
theorem ExactK0.subsingleton_of_hasCoproduct (E : ExactStructure C)
    [∀ X : C, HasCoproduct fun _ : ℕ ↦ X] : Subsingleton (ExactK0 E) :=
  have := SplitK0.subsingleton_of_hasCoproduct (C := C)
  (ExactK0.fromSplit_surjective (E := E)).subsingleton

/-- Global Eilenberg swindle (product form) for `ExactK0`. -/
theorem ExactK0.subsingleton_of_hasProduct (E : ExactStructure C)
    [∀ X : C, HasProduct fun _ : ℕ ↦ X] : Subsingleton (ExactK0 E) :=
  have := SplitK0.subsingleton_of_hasProduct (C := C)
  (ExactK0.fromSplit_surjective (E := E)).subsingleton
end EilenbergSwindle
section AbelianSwindle
variable {C : Type u} [Category.{v} C] [Abelian C] [EssentiallySmall.{w} C]
/-- Retract Eilenberg swindle (coproduct form) for `AbelianK0`. -/
theorem AbelianK0.of_eq_zero_of_retract_hasCoproduct {X Y : C} (r : Retract X Y)
    [HasCoproduct fun _ : ℕ ↦ Y] : (AbelianK0.of X : AbelianK0 C) = 0 :=
  (AbelianK0.toExactK0 C).injective <| (AbelianK0.toExactK0_of X).trans <|
    (ExactK0.of_eq_zero_of_retract_hasCoproduct (.abelian C) r).trans (map_zero _).symm

/-- Retract Eilenberg swindle (product form) for `AbelianK0`. -/
theorem AbelianK0.of_eq_zero_of_retract_hasProduct {X Y : C} (r : Retract X Y)
    [HasProduct fun _ : ℕ ↦ Y] : (AbelianK0.of X : AbelianK0 C) = 0 :=
  (AbelianK0.toExactK0 C).injective <| (AbelianK0.toExactK0_of X).trans <|
    (ExactK0.of_eq_zero_of_retract_hasProduct (.abelian C) r).trans (map_zero _).symm

/-- Global Eilenberg swindle (coproduct form) for `AbelianK0`. -/
theorem AbelianK0.subsingleton_of_hasCoproduct [∀ X : C, HasCoproduct fun _ : ℕ ↦ X] :
    Subsingleton (AbelianK0 C) :=
  have := ExactK0.subsingleton_of_hasCoproduct (ExactStructure.abelian C)
  (AbelianK0.toExactK0 C).toEquiv.subsingleton

/-- Global Eilenberg swindle (product form) for `AbelianK0`. -/
theorem AbelianK0.subsingleton_of_hasProduct [∀ X : C, HasProduct fun _ : ℕ ↦ X] :
    Subsingleton (AbelianK0 C) :=
  have := ExactK0.subsingleton_of_hasProduct (ExactStructure.abelian C)
  (AbelianK0.toExactK0 C).toEquiv.subsingleton
end AbelianSwindle
section TriangulatedSwindle
variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [EssentiallySmall.{w} C]
/-- Retract Eilenberg swindle (coproduct form) for `TriangulatedK0`. -/
theorem TriangulatedK0.of_eq_zero_of_retract_hasCoproduct {X Y : C} (r : Retract X Y)
    [HasCoproduct fun _ : ℕ ↦ Y] : (TriangulatedK0.of X : TriangulatedK0 C) = 0 := by
  rw [← TriangulatedK0.fromSplit_of, SplitK0.of_eq_zero_of_retract_hasCoproduct r, map_zero]

/-- Retract Eilenberg swindle (product form) for `TriangulatedK0`. -/
theorem TriangulatedK0.of_eq_zero_of_retract_hasProduct {X Y : C} (r : Retract X Y)
    [HasProduct fun _ : ℕ ↦ Y] : (TriangulatedK0.of X : TriangulatedK0 C) = 0 := by
  rw [← TriangulatedK0.fromSplit_of, SplitK0.of_eq_zero_of_retract_hasProduct r, map_zero]

/-- Global Eilenberg swindle (coproduct form) for `TriangulatedK0`. -/
theorem TriangulatedK0.subsingleton_of_hasCoproduct [∀ X : C, HasCoproduct fun _ : ℕ ↦ X] :
    Subsingleton (TriangulatedK0 C) :=
  have := SplitK0.subsingleton_of_hasCoproduct (C := C)
  (TriangulatedK0.fromSplit_surjective (C := C)).subsingleton

/-- Global Eilenberg swindle (product form) for `TriangulatedK0`. -/
theorem TriangulatedK0.subsingleton_of_hasProduct [∀ X : C, HasProduct fun _ : ℕ ↦ X] :
    Subsingleton (TriangulatedK0 C) :=
  have := SplitK0.subsingleton_of_hasProduct (C := C)
  (TriangulatedK0.fromSplit_surjective (C := C)).subsingleton
end TriangulatedSwindle

/-- The 1-dimensional `ℚ`-vector space `ModuleCat.of ℚ ℚ` is nonzero in `ModuleCat.{0} ℚ`. -/
theorem not_isZero_moduleCat_rat : ¬ IsZero (ModuleCat.of ℚ ℚ) := fun h ↦
  one_ne_zero (LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp (h.eq_of_src (𝟙 _) 0)) (1 : ℚ))

/-- Arbitrary countable coproducts force `SplitK0 (ModuleCat.{0} ℚ)` to vanish. -/
theorem SplitK0.subsingleton_moduleCat_rat : Subsingleton (SplitK0.{1} (ModuleCat.{0} ℚ)) :=
  SplitK0.subsingleton_of_hasCoproduct

/-- Arbitrary countable coproducts force `AbelianK0 (ModuleCat.{0} ℚ)` to vanish. -/
theorem AbelianK0.subsingleton_moduleCat_rat : Subsingleton (AbelianK0.{1} (ModuleCat.{0} ℚ)) :=
  AbelianK0.subsingleton_of_hasCoproduct

/-- Restricting to finite-dimensional `ℚ`-vector spaces restores nontrivial `SplitK0`. -/
scoped instance SplitK0.instNontrivialFGModuleCatRat : Nontrivial (SplitK0 (FGModuleCat.{0} ℚ)) :=
  (SplitK0.finrankEquiv.{0, 0} ℚ).toEquiv.nontrivial

/-- Restricting to finite-dimensional `ℚ`-vector spaces restores nontrivial `AbelianK0`. -/
scoped instance AbelianK0.instNontrivialFGModuleCatRat :
    Nontrivial (AbelianK0 (FGModuleCat.{0} ℚ)) :=
  (AbelianK0.finrankEquiv.{0, 0} ℚ).toEquiv.nontrivial

end PaperLib

/-! ### 3. Additive cofinality and Thomason's subgroup classification -/

namespace PaperLib.CategoryTheory

/-- A functor `F : B ⥤ C` into a category with zero morphisms and binary biproducts is *additively
cofinal* if every `X : C` is a biproduct summand of some `F.obj A` (`X ⊞ Y ≅ F.obj A`). -/
class Functor.IsAdditivelyCofinal {B : Type u'} [Category.{v'} B] {C : Type u} [Category.{v} C]
    [HasZeroMorphisms C] [HasBinaryBiproducts C] (F : B ⥤ C) : Prop where
  /-- Every object of `C` admits a biproduct complement isomorphic to an object in `F`'s image. -/
  exists_biprod_iso_obj : ∀ X : C, ∃ (Y : C) (A : B), Nonempty (X ⊞ Y ≅ F.obj A)

@[grind =] theorem Functor.isAdditivelyCofinal_iff {B : Type u'} [Category.{v'} B]
    {C : Type u} [Category.{v} C] [HasZeroMorphisms C] [HasBinaryBiproducts C] (F : B ⥤ C) :
    Functor.IsAdditivelyCofinal F ↔ ∀ X : C, ∃ (Y : C) (A : B), Nonempty (X ⊞ Y ≅ F.obj A) :=
  ⟨fun h ↦ h.exists_biprod_iso_obj, fun h ↦ ⟨h⟩⟩

namespace ObjectProperty
section Defs
variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C] [HasBinaryBiproducts C]

/-- An object property `P : ObjectProperty C` is *additively cofinal* if for every `X : C` there
exists `Y : C` such that `P (X ⊞ Y)` holds. -/
class IsAdditivelyCofinal (P : ObjectProperty C) : Prop where
  /-- Every object admits a binary biproduct complement placing the direct sum in `P`. -/
  exists_biprod_prop : ∀ X : C, ∃ Y : C, P (X ⊞ Y)

@[grind =] theorem isAdditivelyCofinal_iff (P : ObjectProperty C) :
    IsAdditivelyCofinal P ↔ ∀ X : C, ∃ Y : C, P (X ⊞ Y) :=
  ⟨fun h ↦ h.exists_biprod_prop, fun h ↦ ⟨h⟩⟩

/-- The full-subcategory inclusion of an additively cofinal property is additively cofinal. -/
instance instIsAdditivelyCofinalFullSubcategoryInclusion (P : ObjectProperty C)
    [IsAdditivelyCofinal P] : Functor.IsAdditivelyCofinal P.ι :=
  ⟨fun X ↦ let ⟨Y, hXY⟩ := IsAdditivelyCofinal.exists_biprod_prop (P := P) X
    ⟨Y, ⟨X ⊞ Y, hXY⟩, ⟨Iso.refl _⟩⟩⟩

/-- An object property `P : ObjectProperty C` is *summand-cancelable* if `P Z` and `P (X ⊞ Z)`
imply `P X` for all `X, Z : C`. -/
class IsSummandCancelable (P : ObjectProperty C) : Prop where
  /-- Cancelling a right biproduct summand in `P` preserves membership in `P`. -/
  prop_left_of_biprod : ∀ ⦃X Z : C⦄, P Z → P (X ⊞ Z) → P X

@[grind =] theorem isSummandCancelable_iff (P : ObjectProperty C) :
    IsSummandCancelable P ↔ ∀ ⦃X Z : C⦄, P Z → P (X ⊞ Z) → P X :=
  ⟨fun h ↦ h.prop_left_of_biprod, fun h ↦ ⟨h⟩⟩
end Defs
/-- If an object property `P` is both additively cofinal and closed under retracts, then `P = ⊤`. -/
theorem eq_top_of_isAdditivelyCofinal {C : Type u} [Category.{v} C]
    [Preadditive C] [HasBinaryBiproducts C] (P : ObjectProperty C)
    [IsAdditivelyCofinal P] [P.IsStableUnderRetracts] : P = ⊤ := by
  ext X; simp only [Pi.top_apply, Prop.top_eq_true, iff_true]
  obtain ⟨Y, hXY⟩ := IsAdditivelyCofinal.exists_biprod_prop (P := P) X
  exact _root_.CategoryTheory.ObjectProperty.IsStableUnderRetracts.of_biprod_left P hXY
end ObjectProperty
end PaperLib.CategoryTheory

namespace PaperLib.SplitK0
open TauCeti TauCeti.SplitK0
open PaperLib.CategoryTheory
open scoped PaperLib.CategoryTheory.ObjectProperty

section CofinalFunctor
variable {B : Type u'} [Category.{v'} B] [HasZeroMorphisms B] [HasZeroObject B]
  [HasBinaryBiproducts B] [EssentiallySmall.{w'} B]
  {C : Type u} [Category.{v} C] [HasZeroMorphisms C] [HasZeroObject C]
  [HasBinaryBiproducts C] [EssentiallySmall.{w} C]

/-- A fully faithful additively cofinal functor preserving zero morphisms and binary biproducts
induces an injective homomorphism `SplitK0.map F : SplitK0 B →+ SplitK0 C`. -/
theorem map_injective_of_isAdditivelyCofinal (F : B ⥤ C) [F.Full] [F.Faithful]
    [F.PreservesZeroMorphisms] [PreservesBinaryBiproducts F] [Functor.IsAdditivelyCofinal F] :
    Function.Injective (map F) := by
  rw [injective_iff_map_eq_zero]; intro x hx; obtain ⟨B₁, B₂, rfl⟩ := exists_eq_sub x
  rw [map_sub, map_of, map_of, sub_eq_zero, of_eq_of_iff] at hx; obtain ⟨T, ⟨eT⟩⟩ := hx
  obtain ⟨T', B₃, ⟨eT'⟩⟩ := Functor.IsAdditivelyCofinal.exists_biprod_iso_obj (F := F) T
  exact sub_eq_zero.mpr <| of_eq_of_iff.mpr ⟨B₃,
    ⟨(_root_.CategoryTheory.Functor.FullyFaithful.ofFullyFaithful F).preimageIso
      (F.mapBiprod B₁ B₃ ≪≫ biprod.mapIso (Iso.refl _) eT'.symm ≪≫
        (biprod.associator _ _ _).symm ≪≫ biprod.mapIso eT (Iso.refl _) ≪≫
        biprod.associator _ _ _ ≪≫ biprod.mapIso (Iso.refl _) eT' ≪≫ (F.mapBiprod B₂ B₃).symm)⟩⟩

omit [HasZeroObject B] in
/-- Every coset in `SplitK0 C ⧸ (SplitK0.map F).range` for an additively cofinal functor `F` is
represented by `[W]` for a single object `W : C`. -/
theorem exists_mk_of_eq_of_isAdditivelyCofinal (F : B ⥤ C) [F.PreservesZeroMorphisms]
    [PreservesBinaryBiproducts F] [Functor.IsAdditivelyCofinal F]
    (q : TauCeti.SplitK0 C ⧸ (map F).range) :
    ∃ W : C, QuotientAddGroup.mk (of W) = q := by
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q; obtain ⟨U, V, rfl⟩ := exists_eq_sub x
  obtain ⟨V', A, ⟨eV⟩⟩ := Functor.IsAdditivelyCofinal.exists_biprod_iso_obj (F := F) V
  refine ⟨U ⊞ V', ?_⟩; rw [QuotientAddGroup.eq, of_biprod]
  have hVV' : of V + of V' = of (F.obj A) := (of_biprod V V').symm.trans (of_congr eV)
  rw [show -(of U + of V') + (of U - of V) = -(of V + of V') by abel, hVV']
  exact neg_mem ⟨of A, map_of F A⟩

/-- Stabilization criterion for an additively cofinal functor `F : B ⥤ C`: `[Y]`
lies in `(SplitK0.map F).range` iff `Y ⊞ F.obj B₁ ≅ F.obj B₂` for some `B₁, B₂ : B`. -/
theorem of_mem_range_map_iff_of_isAdditivelyCofinal (F : B ⥤ C)
    [F.PreservesZeroMorphisms] [PreservesBinaryBiproducts F] [Functor.IsAdditivelyCofinal F]
    (Y : C) :
    of Y ∈ (map F).range ↔ ∃ B₁ B₂ : B, Nonempty (Y ⊞ F.obj B₁ ≅ F.obj B₂) := by
  constructor
  · rintro ⟨x, hx⟩; obtain ⟨A₂, A₁, rfl⟩ := exists_eq_sub x; rw [map_sub, map_of, map_of] at hx
    have hY : of (Y ⊞ F.obj A₁) = of (F.obj A₂) := by rw [of_biprod, ← hx]; abel
    obtain ⟨T, ⟨eT⟩⟩ := of_eq_of_iff.mp hY
    obtain ⟨T', A₃, ⟨eT'⟩⟩ := Functor.IsAdditivelyCofinal.exists_biprod_iso_obj (F := F) T
    exact ⟨A₁ ⊞ A₃, A₂ ⊞ A₃, ⟨biprod.mapIso (Iso.refl Y)
      (F.mapBiprod A₁ A₃ ≪≫ biprod.mapIso (Iso.refl _) eT'.symm) ≪≫
      (biprod.associator Y (F.obj A₁) (T ⊞ T')).symm ≪≫
      (biprod.associator (Y ⊞ F.obj A₁) T T').symm ≪≫ biprod.mapIso eT (Iso.refl T') ≪≫
      biprod.associator (F.obj A₂) T T' ≪≫ biprod.mapIso (Iso.refl _) eT' ≪≫
      (F.mapBiprod A₂ A₃).symm⟩⟩
  · rintro ⟨B₁, B₂, ⟨e⟩⟩
    exact ⟨of B₂ - of B₁, by
      rw [map_sub, map_of, map_of, ← of_congr e, of_biprod, add_sub_cancel_right]⟩
end CofinalFunctor
section ThomasonClassification
variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C] [HasBinaryBiproducts C]
  [EssentiallySmall.{w} C]

/-- The object property `P_H` attached to `H ≤ SplitK0 C` (`X ↦ [X] ∈ H`). -/
def classPreimage (H : AddSubgroup (TauCeti.SplitK0 C)) : ObjectProperty C := fun X ↦ of X ∈ H

lemma classPreimage_def (H : AddSubgroup (TauCeti.SplitK0 C)) :
    classPreimage H = fun X ↦ of X ∈ H := by rfl

@[simp, grind =] lemma classPreimage_iff (H : AddSubgroup (TauCeti.SplitK0 C)) (X : C) :
    classPreimage H X ↔ of X ∈ H := by rfl

/-- `SplitK0.classPreimage H` is closed under isomorphisms. -/
instance instIsClosedUnderIsomorphismsClassPreimage (H : AddSubgroup (TauCeti.SplitK0 C)) :
    (classPreimage H).IsClosedUnderIsomorphisms :=
  ⟨fun e hX ↦ by rw [classPreimage_iff] at hX ⊢; rwa [← of_congr e]⟩

/-- `SplitK0.classPreimage H` is closed under binary products. -/
instance instIsClosedUnderBinaryProductsClassPreimage (H : AddSubgroup (TauCeti.SplitK0 C)) :
    (classPreimage H).IsClosedUnderBinaryProducts :=
  (classPreimage H).isClosedUnderBinaryProducts_of_prop_biprod fun _ _ hX hY ↦ by
    rw [classPreimage_iff] at hX hY ⊢; rw [of_biprod]; exact H.add_mem hX hY

/-- `SplitK0.classPreimage H` is summand-cancelable. -/
instance instIsSummandCancelableClassPreimage (H : AddSubgroup (TauCeti.SplitK0 C)) :
    ObjectProperty.IsSummandCancelable (classPreimage H) :=
  ⟨fun {X Z} hZ hXZ ↦ by
    rw [classPreimage_iff] at hZ hXZ ⊢; rw [of_biprod] at hXZ
    exact (by abel : of X = (of X + of Z) - of Z) ▸ H.sub_mem hXZ hZ⟩

variable [HasZeroObject C]
/-- `SplitK0.classPreimage H` contains zero objects. -/
instance instContainsZeroClassPreimage (H : AddSubgroup (TauCeti.SplitK0 C)) :
    (classPreimage H).ContainsZero :=
  ⟨⟨0, isZero_zero C, by rw [classPreimage_iff, of_zero]; exact H.zero_mem⟩⟩

/-- `SplitK0.classPreimage H` is additively cofinal iff every coset in `SplitK0 C ⧸ H` is
represented by `[Y]` for a single object `Y : C`. -/
theorem isAdditivelyCofinal_classPreimage_iff (H : AddSubgroup (TauCeti.SplitK0 C)) :
    ObjectProperty.IsAdditivelyCofinal (classPreimage H) ↔
      ∀ q : TauCeti.SplitK0 C ⧸ H, ∃ Y : C, QuotientAddGroup.mk (of Y) = q := by
  constructor
  · intro h q
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q; obtain ⟨U, V, rfl⟩ := exists_eq_sub x
    obtain ⟨V', hVV'⟩ := h.exists_biprod_prop V; rw [classPreimage_iff, of_biprod] at hVV'
    refine ⟨U ⊞ V', ?_⟩; rw [QuotientAddGroup.eq, of_biprod]
    exact (by abel : -(of U + of V') + (of U - of V) = -(of V + of V')) ▸ H.neg_mem hVV'
  · refine fun h ↦ ⟨fun X ↦ ?_⟩; obtain ⟨Y, hY⟩ := h (QuotientAddGroup.mk (-of X))
    refine ⟨Y, ?_⟩; rw [classPreimage_iff, of_biprod]; rw [QuotientAddGroup.eq] at hY
    exact (by abel : of X + of Y = -(-of Y + -of X)) ▸ H.neg_mem hY

private noncomputable def biproductPow : ℕ → C → C
  | 0, _ => 0
  | n + 1, X => X ⊞ biproductPow n X

private lemma of_biproductPow (n : ℕ) (X : C) :
    of (biproductPow n X) = n • (of X : TauCeti.SplitK0 C) := by
  induction n with
  | zero => simp [biproductPow]
  | succ n ih => rw [biproductPow, of_biprod, ih, succ_nsmul, add_comm]

/-- Whenever `SplitK0 C ⧸ H` is torsion, `SplitK0.classPreimage H` is additively cofinal. -/
theorem isAdditivelyCofinal_classPreimage_of_torsion (H : AddSubgroup (TauCeti.SplitK0 C))
    (h : ∀ q : TauCeti.SplitK0 C ⧸ H, ∃ n : ℕ, 0 < n ∧ n • q = 0) :
    ObjectProperty.IsAdditivelyCofinal (classPreimage H) :=
  ⟨fun X ↦ by
    obtain ⟨n, hn, hnq⟩ := h (QuotientAddGroup.mk (of X))
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    refine ⟨biproductPow k X, ?_⟩; rw [classPreimage_iff, of_biprod, of_biproductPow]
    rw [show of X + k • (of X : TauCeti.SplitK0 C) = (k + 1) • of X by rw [succ_nsmul, add_comm],
      ← QuotientAddGroup.eq_zero_iff]
    exact (QuotientAddGroup.mk_nsmul H (of X) (k + 1)).trans hnq⟩

private noncomputable def classSubgroup (P : ObjectProperty C) [P.ContainsZero]
    [P.IsClosedUnderIsomorphisms] [P.IsClosedUnderBinaryProducts] :
    AddSubgroup (TauCeti.SplitK0 C) :=
  (map.{w, w} P.ι).range

private lemma isAdditivelyCofinal_classPreimage_classSubgroup (P : ObjectProperty C)
    [P.ContainsZero] [P.IsClosedUnderIsomorphisms] [P.IsClosedUnderBinaryProducts]
    [ObjectProperty.IsAdditivelyCofinal P] :
    ObjectProperty.IsAdditivelyCofinal (classPreimage (classSubgroup P)) :=
  ⟨fun X ↦ let ⟨Y, hXY⟩ := ObjectProperty.IsAdditivelyCofinal.exists_biprod_prop (P := P) X
    ⟨Y, ⟨of (⟨X ⊞ Y, hXY⟩ : P.FullSubcategory), map_of P.ι _⟩⟩⟩

private lemma classPreimage_classSubgroup_eq (P : ObjectProperty C) [P.ContainsZero]
    [P.IsClosedUnderIsomorphisms] [P.IsClosedUnderBinaryProducts]
    [ObjectProperty.IsAdditivelyCofinal P] [ObjectProperty.IsSummandCancelable P] :
    classPreimage (classSubgroup P) = P := by
  ext X; rw [classPreimage_iff]
  refine ⟨fun hmem ↦ ?_, fun hX ↦ ⟨of (⟨X, hX⟩ : P.FullSubcategory), map_of P.ι ⟨X, hX⟩⟩⟩
  obtain ⟨Y₁, Y₂, ⟨e⟩⟩ :=
    (of_mem_range_map_iff_of_isAdditivelyCofinal (B := P.FullSubcategory) P.ι X).mp hmem
  exact ObjectProperty.IsSummandCancelable.prop_left_of_biprod (P := P) Y₁.property
    (P.prop_of_iso e.symm Y₂.property)

private lemma classSubgroup_classPreimage_eq (H : AddSubgroup (TauCeti.SplitK0 C))
    [hcof : ObjectProperty.IsAdditivelyCofinal (classPreimage H)] :
    classSubgroup (classPreimage H) = H := by
  ext x; constructor
  · rintro ⟨y, rfl⟩
    exact induction_on y (by rw [map_zero]; exact H.zero_mem) (fun A ↦ by rw [map_of]; exact A.2)
      (fun _ _ ha hb ↦ by rw [map_add]; exact H.add_mem ha hb)
      (fun _ ha ↦ by rw [map_neg]; exact H.neg_mem ha)
  · intro hx; obtain ⟨U, V, rfl⟩ := exists_eq_sub x; obtain ⟨V', hVV'⟩ := hcof.exists_biprod_prop V
    have hVV'_mem : of (V ⊞ V') ∈ H := hVV'
    have hUV'_mem : of (U ⊞ V') ∈ H :=
      (by rw [of_biprod, of_biprod]; abel : of (U ⊞ V') = (of U - of V) + of (V ⊞ V')) ▸
        H.add_mem hx hVV'_mem
    refine ⟨of (⟨U ⊞ V', hUV'_mem⟩ : (classPreimage H).FullSubcategory) -
        of (⟨V ⊞ V', hVV'_mem⟩ : (classPreimage H).FullSubcategory), ?_⟩
    rw [map_sub, map_of, map_of]; change of (U ⊞ V') - of (V ⊞ V') = of U - of V
    rw [of_biprod, of_biprod]; abel

private lemma classSubgroup_le_iff {P₁ P₂ : ObjectProperty C}
    [P₁.ContainsZero] [P₁.IsClosedUnderIsomorphisms] [P₁.IsClosedUnderBinaryProducts]
    [P₂.ContainsZero] [P₂.IsClosedUnderIsomorphisms] [P₂.IsClosedUnderBinaryProducts]
    [ObjectProperty.IsAdditivelyCofinal P₂] [ObjectProperty.IsSummandCancelable P₂] :
    classSubgroup P₁ ≤ classSubgroup P₂ ↔ P₁ ≤ P₂ := by
  refine ⟨fun hle X hX ↦ ?_, ?_⟩
  · have hmem : of X ∈ classSubgroup P₂ :=
      hle ⟨of (⟨X, hX⟩ : P₁.FullSubcategory), map_of P₁.ι ⟨X, hX⟩⟩
    rwa [← classPreimage_iff, classPreimage_classSubgroup_eq P₂] at hmem
  · rintro hle _ ⟨x, rfl⟩
    exact induction_on x (by rw [map_zero]; exact (classSubgroup P₂).zero_mem)
      (fun A ↦ by rw [map_of]; exact ⟨of (⟨A.obj, hle A.obj A.2⟩ : P₂.FullSubcategory), map_of _ _⟩)
      (fun _ _ ha hb ↦ by rw [map_add]; exact (classSubgroup P₂).add_mem ha hb)
      (fun _ ha ↦ by rw [map_neg]; exact (classSubgroup P₂).neg_mem ha)

variable (C) in
/-- Thomason's subgroup classification for split Grothendieck groups: `P ↦ (SplitK0.map P.ι).range`
and `H ↦ SplitK0.classPreimage H` form an order isomorphism. -/
noncomputable def thomasonCofinalOrderIso :
    {P : ObjectProperty C // P.ContainsZero ∧ P.IsClosedUnderIsomorphisms ∧
      P.IsClosedUnderBinaryProducts ∧ ObjectProperty.IsAdditivelyCofinal P ∧
      ObjectProperty.IsSummandCancelable P} ≃o
    {H : AddSubgroup (TauCeti.SplitK0 C) //
      ObjectProperty.IsAdditivelyCofinal (classPreimage H)} :=
  { toFun := fun P ↦
      let _ := P.2.1; let _ := P.2.2.1; let _ := P.2.2.2.1; let _ := P.2.2.2.2.1
      ⟨classSubgroup P.1, isAdditivelyCofinal_classPreimage_classSubgroup P.1⟩
    invFun := fun H ↦
      let _ := H.2
      ⟨classPreimage H.1, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance⟩
    left_inv := fun ⟨P, _, _, _, _, _⟩ ↦ Subtype.ext (classPreimage_classSubgroup_eq P)
    right_inv := fun ⟨H, _⟩ ↦ Subtype.ext (classSubgroup_classPreimage_eq H)
    map_rel_iff' := @fun ⟨_, _, _, _, _, _⟩ ⟨_, _, _, _, _, _⟩ ↦ classSubgroup_le_iff }

@[simp] lemma thomasonCofinalOrderIso_apply_coe
    (P : {P : ObjectProperty C // P.ContainsZero ∧ P.IsClosedUnderIsomorphisms ∧
      P.IsClosedUnderBinaryProducts ∧ ObjectProperty.IsAdditivelyCofinal P ∧
      ObjectProperty.IsSummandCancelable P}) :
    let _ : P.1.ContainsZero := P.2.1
    let _ : P.1.IsClosedUnderIsomorphisms := P.2.2.1
    let _ : P.1.IsClosedUnderBinaryProducts := P.2.2.2.1
    (thomasonCofinalOrderIso C P).1 = (map.{w, w} P.1.ι).range := by rfl

@[simp] lemma thomasonCofinalOrderIso_symm_apply_coe
    (H : {H : AddSubgroup (TauCeti.SplitK0 C) //
      ObjectProperty.IsAdditivelyCofinal (classPreimage H)}) :
    ((thomasonCofinalOrderIso C).symm H).1 = classPreimage H.1 := by rfl
end ThomasonClassification
end PaperLib.SplitK0

/-! ### 4. Karoubi idempotent completion, Wall's stabilization criterion, and witnesses -/
namespace PaperLib.CategoryTheory.Idempotents

/-- The Karoubi idempotent completion of a `w`-essentially small category is `w`-essentially
small. -/
scoped instance instEssentiallySmallKaroubi (C : Type u) [Category.{v} C] [EssentiallySmall.{w} C] :
    EssentiallySmall.{w} (Karoubi C) := by
  let e := equivSmallModel.{w} C
  let F := (functorExtension₂ C (SmallModel.{w} C)).obj e.functor
  let G := (functorExtension₂ (SmallModel.{w} C) C).obj e.inverse
  have hFG : F ⋙ G ≅ 𝟭 (Karoubi C) :=
    (functorExtension₁Comp C (SmallModel.{w} C) C
        (e.functor ⋙ toKaroubi (SmallModel.{w} C)) (e.inverse ⋙ toKaroubi C)).symm ≪≫
      (functorExtension₁ C C).mapIso (_root_.CategoryTheory.Functor.isoWhiskerLeft e.functor
          ((functorExtension₂CompWhiskeringLeftToKaroubiIso (SmallModel.{w} C) C).app e.inverse) ≪≫
        (_root_.CategoryTheory.Functor.associator _ _ _).symm ≪≫
        _root_.CategoryTheory.Functor.isoWhiskerRight e.unitIso.symm (toKaroubi C) ≪≫
        _root_.CategoryTheory.Functor.leftUnitor (toKaroubi C)) ≪≫
      (KaroubiUniversal₁.counitIso C C).app (𝟭 (Karoubi C))
  have hGF : G ⋙ F ≅ 𝟭 (Karoubi (SmallModel.{w} C)) :=
    (functorExtension₁Comp (SmallModel.{w} C) C (SmallModel.{w} C)
        (e.inverse ⋙ toKaroubi C) (e.functor ⋙ toKaroubi (SmallModel.{w} C))).symm ≪≫
      (functorExtension₁ (SmallModel.{w} C) (SmallModel.{w} C)).mapIso
        (_root_.CategoryTheory.Functor.isoWhiskerLeft e.inverse
          ((functorExtension₂CompWhiskeringLeftToKaroubiIso
            C (SmallModel.{w} C)).app e.functor) ≪≫
          (_root_.CategoryTheory.Functor.associator _ _ _).symm ≪≫
          _root_.CategoryTheory.Functor.isoWhiskerRight e.counitIso
            (toKaroubi (SmallModel.{w} C)) ≪≫
          _root_.CategoryTheory.Functor.leftUnitor (toKaroubi (SmallModel.{w} C))) ≪≫
      (KaroubiUniversal₁.counitIso (SmallModel.{w} C) (SmallModel.{w} C)).app (𝟭 _)
  exact EssentiallySmall.mk' (_root_.CategoryTheory.Equivalence.mk F G hFG.symm hGF)

/-- The canonical embedding `toKaroubi C : C ⥤ Karoubi C` is additively cofinal, via the
complementary idempotent decomposition `P ⊞ P.complement ≅ (toKaroubi C).obj P.X`. -/
instance instIsAdditivelyCofinalToKaroubi (C : Type u) [Category.{v} C] [Preadditive C]
    [HasZeroObject C] [HasBinaryBiproducts C] :
    Functor.IsAdditivelyCofinal (toKaroubi C) :=
  ⟨fun P ↦ ⟨P.complement, P.X, ⟨P.decomposition⟩⟩⟩

end PaperLib.CategoryTheory.Idempotents
namespace PaperLib
open TauCeti
open scoped PaperLib.CategoryTheory PaperLib.CategoryTheory.Idempotents
section KaroubiStabilization
variable (C : Type u) [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]
  [EssentiallySmall.{w} C]

/-- The canonical embedding `toKaroubi C` induces an injection on split Grothendieck groups. -/
theorem SplitK0.map_toKaroubi_injective :
    Function.Injective (TauCeti.SplitK0.map (toKaroubi C)) :=
  PaperLib.SplitK0.map_injective_of_isAdditivelyCofinal (toKaroubi C)

variable {C} in
/-- Wall's biproduct stabilization criterion in `SplitK0 (Karoubi C)`. -/
theorem SplitK0.of_mem_range_map_toKaroubi_iff (P : Karoubi C) :
    TauCeti.SplitK0.of P ∈ (TauCeti.SplitK0.map (toKaroubi C)).range ↔
      ∃ X Y : C, Nonempty (P ⊞ (toKaroubi C).obj X ≅ (toKaroubi C).obj Y) :=
  PaperLib.SplitK0.of_mem_range_map_iff_of_isAdditivelyCofinal (toKaroubi C) P

/-- When `C` is idempotent complete, `toKaroubi C` induces `SplitK0 C ≃+ SplitK0 (Karoubi C)`. -/
noncomputable def SplitK0.toKaroubiEquiv [IsIdempotentComplete C] :
    TauCeti.SplitK0 C ≃+ TauCeti.SplitK0 (Karoubi C) :=
  TauCeti.SplitK0.mapEquiv (toKaroubiEquivalence C)

variable {C}
@[simp] lemma SplitK0.toKaroubiEquiv_of [IsIdempotentComplete C] (X : C) :
    PaperLib.SplitK0.toKaroubiEquiv C (TauCeti.SplitK0.of X) =
      TauCeti.SplitK0.of ((toKaroubi C).obj X) :=
  TauCeti.SplitK0.mapEquiv_of (toKaroubiEquivalence C) X

omit [EssentiallySmall.{w} C] in
private lemma conflation_of_retract (E : ExactStructure C) {S T : ShortComplex C}
    (hT : E.Conflation T) (r : Retract S T) : E.Conflation S := by
  have hS : IsKernelCokernelPair S := (E.isKernelCokernelPair T hT).of_retract r
  have h₁ : r.i.τ₁ ≫ r.r.τ₁ = 𝟙 S.X₁ := (r.map ShortComplex.π₁).retract
  have h₂ : r.i.τ₂ ≫ r.r.τ₂ = 𝟙 S.X₂ := (r.map ShortComplex.π₂).retract
  have h₃ : r.i.τ₃ ≫ r.r.τ₃ = 𝟙 S.X₃ := (r.map ShortComplex.π₃).retract
  have : HasPushout T.f r.r.τ₁ := E.hasPushouts_inflations.hasPushout r.r.τ₁ (E.isInflation_f hT)
  have hpo := IsPushout.of_hasPushout T.f r.r.τ₁
  have hT' : E.Conflation (cobaseChange T hpo) := E.conflation_cobaseChange hT hpo
  have : HasPullback (cobaseChangeπ T hpo) r.i.τ₃ := E.hasPullbacks_deflations.hasPullback r.i.τ₃
    (by have hg := E.isDeflation_g hT'; rwa [cobaseChange_def] at hg)
  have hpb := IsPullback.of_hasPullback (cobaseChangeπ T hpo) r.i.τ₃
  let S' := ShortComplex.mk (pushout.inr T.f r.r.τ₁) (cobaseChangeπ T hpo) (by simp)
  have hT'' : E.Conflation (baseChange S' hpb) :=
    E.conflation_baseChange (by rwa [cobaseChange_def] at hT') hpb
  let S'' := ShortComplex.mk (baseChangeι S' hpb) (pullback.snd (cobaseChangeπ T hpo) r.i.τ₃)
    (by simp)
  have hS''_conf : E.Conflation S'' := by rwa [baseChange_def] at hT''
  have hpair'' : IsKernelCokernelPair S'' := E.isKernelCokernelPair S'' hS''_conf
  let u : pushout T.f r.r.τ₁ ⟶ S.X₂ := hpo.desc r.r.τ₂ S.f r.r.comm₁₂.symm
  have hu_g : u ≫ S.g = cobaseChangeπ T hpo ≫ r.r.τ₃ := hpo.hom_ext
    (by rw [← Category.assoc, hpo.inl_desc, r.r.comm₂₃, ← Category.assoc, inl_cobaseChangeπ])
    (by rw [← Category.assoc, hpo.inr_desc, S.zero, ← Category.assoc, inr_cobaseChangeπ, zero_comp])
  let i₂ : S.X₂ ⟶ pullback (cobaseChangeπ T hpo) r.i.τ₃ := hpb.lift
    (r.i.τ₂ ≫ pushout.inl T.f r.r.τ₁) S.g (by rw [Category.assoc, inl_cobaseChangeπ, ← r.i.comm₂₃])
  let r₂ : pullback (cobaseChangeπ T hpo) r.i.τ₃ ⟶ S.X₂ :=
    pullback.fst (cobaseChangeπ T hpo) r.i.τ₃ ≫ u
  have hi₂r₂ : i₂ ≫ r₂ = 𝟙 S.X₂ := by
    dsimp [i₂, r₂, u]; rw [← Category.assoc, hpb.lift_fst, Category.assoc, hpo.inl_desc, h₂]
  have hfi₂ : S.f ≫ i₂ = baseChangeι S' hpb := hpb.hom_ext
    (by rw [Category.assoc, hpb.lift_fst, baseChangeι_fst]; dsimp [S']
        rw [← Category.assoc, ← r.i.comm₁₂, Category.assoc, pushout.condition,
          ← Category.assoc, h₁, Category.id_comp])
    (by rw [Category.assoc, hpb.lift_snd, baseChangeι_snd, S.zero])
  have hi₂g : i₂ ≫ pullback.snd (cobaseChangeπ T hpo) r.i.τ₃ = S.g := hpb.lift_snd _ _ _
  have hr₂g : r₂ ≫ S.g = pullback.snd (cobaseChangeπ T hpo) r.i.τ₃ := by
    dsimp [r₂]; rw [Category.assoc, hu_g, ← Category.assoc, hpb.w, Category.assoc, h₃,
      Category.comp_id]
  have hd_zero : (𝟙 _ - r₂ ≫ i₂) ≫ S''.g = 0 := by
    dsimp [S'']; rw [Preadditive.sub_comp, Category.id_comp, Category.assoc, hi₂g, hr₂g, sub_self]
  let k : pullback (cobaseChangeπ T hpo) r.i.τ₃ ⟶ S.X₁ := hpair''.lift (𝟙 _ - r₂ ≫ i₂) hd_zero
  have hk : k ≫ baseChangeι S' hpb = 𝟙 _ - r₂ ≫ i₂ := hpair''.lift_f _ hd_zero
  have hf_r₂ : baseChangeι S' hpb ≫ r₂ = S.f := by
    rw [← hfi₂, Category.assoc, hi₂r₂, Category.comp_id]
  have hk0 : k = 0 := by
    have := hS.mono_f; refine (cancel_mono S.f).mp ?_; rw [zero_comp, ← hf_r₂, ← Category.assoc, hk]
    rw [Preadditive.sub_comp, Category.id_comp, Category.assoc, hi₂r₂, Category.comp_id, sub_self]
  have hr₂i₂ : r₂ ≫ i₂ = 𝟙 _ :=
    (sub_eq_zero.mp (by rw [← hk, hk0, zero_comp] : 𝟙 _ - r₂ ≫ i₂ = 0)).symm
  exact E.conflation_of_iso (e := ShortComplex.isoMk (S₁ := S'') (S₂ := S) (Iso.refl S.X₁)
    ⟨r₂, i₂, hr₂i₂, hi₂r₂⟩ (Iso.refl S.X₃)
    (by dsimp [S'']; rw [Category.id_comp]; exact hf_r₂.symm)
    (by dsimp [S'']; rw [Category.comp_id]; exact hr₂g)) hS''_conf

omit [EssentiallySmall.{w} C] in
private lemma isConflationExact_toKaroubiEquivalence_inverse [IsIdempotentComplete C]
    (E : ExactStructure C) :
    E.karoubi.IsConflationExact E (toKaroubiEquivalence C).inverse :=
  ⟨fun {S} hS ↦ by
    obtain ⟨T, hT, ⟨r⟩⟩ := (E.karoubi_conflation_iff S).mp hS
    let u := (toKaroubiEquivalence C).unitIso
    exact conflation_of_retract E (E.conflation_of_iso
      (ShortComplex.isoMk (u.app T.X₁) (u.app T.X₂) (u.app T.X₃)
        (u.hom.naturality T.f).symm (u.hom.naturality T.g).symm) hT)
      (r.map (toKaroubiEquivalence C).inverse.mapShortComplex)⟩

/-- When `C` is idempotent complete, `toKaroubi C` induces `ExactK0 E ≃+ ExactK0 E.karoubi`. -/
noncomputable def ExactK0.toKaroubiEquiv [IsIdempotentComplete C] (E : ExactStructure C) :
    TauCeti.ExactK0 E ≃+ TauCeti.ExactK0 E.karoubi :=
  TauCeti.ExactK0.mapEquiv (toKaroubiEquivalence C) E.isConflationExact_toKaroubi
    (isConflationExact_toKaroubiEquivalence_inverse E)

@[simp] lemma ExactK0.toKaroubiEquiv_of [IsIdempotentComplete C] (E : ExactStructure C) (X : C) :
    PaperLib.ExactK0.toKaroubiEquiv E (TauCeti.ExactK0.of X) =
      TauCeti.ExactK0.of ((toKaroubi C).obj X) :=
  TauCeti.ExactK0.mapEquiv_of (toKaroubiEquivalence C) _ _ X
end KaroubiStabilization
end PaperLib
namespace PaperLib.CategoryTheory.ObjectProperty
section EvenFinrankWitnesses

private lemma finrank_rat_of_isZero {V : FGModuleCat.{0} ℚ} (hV : IsZero V) :
    Module.finrank ℚ V = 0 := by
  let _ : Subsingleton (V : Type) :=
    ModuleCat.subsingleton_of_isZero ((forget₂ (FGModuleCat.{0} ℚ) (ModuleCat.{0} ℚ)).map_isZero hV)
  exact Module.finrank_zero_of_subsingleton

/-- The object property on `FGModuleCat.{0} ℚ` cutting out even-dimensional `ℚ`-vector spaces. -/
def evenFinrankProp : ObjectProperty (FGModuleCat.{0} ℚ) := fun V ↦ Even (Module.finrank ℚ V)

lemma evenFinrankProp_def (V : FGModuleCat.{0} ℚ) :
    evenFinrankProp V = Even (Module.finrank ℚ V) := by rfl

@[simp, grind =] lemma evenFinrankProp_iff (V : FGModuleCat.{0} ℚ) :
    evenFinrankProp V ↔ Even (Module.finrank ℚ V) := by rfl

/-- `evenFinrankProp` contains zero objects. -/
instance instContainsZeroEvenFinrankProp : evenFinrankProp.ContainsZero :=
  ⟨⟨0, isZero_zero _, by
    rw [evenFinrankProp_iff, finrank_rat_of_isZero (isZero_zero _)]; exact Even.zero⟩⟩

/-- `evenFinrankProp` is closed under isomorphisms. -/
instance instIsClosedUnderIsomorphismsEvenFinrankProp :
    evenFinrankProp.IsClosedUnderIsomorphisms :=
  ⟨fun e h ↦ by
    rw [evenFinrankProp_iff] at h ⊢; rwa [← (FGModuleCat.isoToLinearEquiv e).finrank_eq]⟩

/-- `evenFinrankProp` is closed under binary products. -/
instance instIsClosedUnderBinaryProductsEvenFinrankProp :
    evenFinrankProp.IsClosedUnderBinaryProducts :=
  evenFinrankProp.isClosedUnderBinaryProducts_of_prop_biprod fun _ _ hX hY ↦ by
    rw [evenFinrankProp_iff] at hX hY ⊢; rw [FGModuleCat.finrank_biprod]; exact hX.add hY

/-- `evenFinrankProp` is additively cofinal on `FGModuleCat.{0} ℚ` via `V ⊞ V`. -/
instance instIsAdditivelyCofinalEvenFinrankProp : IsAdditivelyCofinal evenFinrankProp :=
  ⟨fun V ↦ ⟨V, by
    rw [evenFinrankProp_iff, FGModuleCat.finrank_biprod]; exact ⟨Module.finrank ℚ V, rfl⟩⟩⟩

/-- `evenFinrankProp` is summand-cancelable on `FGModuleCat.{0} ℚ`. -/
instance instIsSummandCancelableEvenFinrankProp : IsSummandCancelable evenFinrankProp :=
  ⟨fun {_ _} hW hVW ↦ by
    rw [evenFinrankProp_iff] at hW hVW ⊢; rw [FGModuleCat.finrank_biprod] at hVW
    obtain ⟨a, ha⟩ := hW; obtain ⟨b, hb⟩ := hVW; exact ⟨b - a, by omega⟩⟩

/-- `evenFinrankProp` is not closed under retracts (`ℚ` is a retract of `ℚ ⊞ ℚ`). -/
theorem not_isStableUnderRetracts_evenFinrankProp :
    ¬ evenFinrankProp.IsStableUnderRetracts := fun _ ↦ by
  let L : FGModuleCat.{0} ℚ := FGModuleCat.of ℚ ℚ
  have hL : Module.finrank ℚ L = 1 := Module.finrank_self ℚ
  have hLL : evenFinrankProp (L ⊞ L) := by
    rw [evenFinrankProp_iff, FGModuleCat.finrank_biprod, hL]; exact ⟨1, rfl⟩
  have h1 : evenFinrankProp L :=
    _root_.CategoryTheory.ObjectProperty.IsStableUnderRetracts.of_biprod_left evenFinrankProp hLL
  rw [evenFinrankProp_iff, hL] at h1; exact Nat.not_even_one h1

/-- The image of `SplitK0.map evenFinrankProp.ι` consists of `2 • y` (`2 · K_0^⊕`). -/
theorem mem_range_map_evenFinrankProp_iff (x : TauCeti.SplitK0.{0} (FGModuleCat.{0} ℚ)) :
    x ∈ (TauCeti.SplitK0.map.{0, 0} evenFinrankProp.ι).range ↔
      ∃ y : TauCeti.SplitK0.{0} (FGModuleCat.{0} ℚ), x = 2 • y := by
  refine ⟨?_, fun ⟨y, hy⟩ ↦ hy ▸ TauCeti.SplitK0.induction_on y (by simp)
    (fun V ↦ ⟨TauCeti.SplitK0.of ⟨V ⊞ V, by
      rw [evenFinrankProp_iff, FGModuleCat.finrank_biprod]; exact ⟨Module.finrank ℚ V, rfl⟩⟩, by
      rw [TauCeti.SplitK0.map_of, _root_.CategoryTheory.ObjectProperty.ι_obj,
        TauCeti.SplitK0.of_biprod, two_nsmul]⟩)
    (fun _ _ h₁ h₂ ↦ by rw [smul_add]; exact AddSubgroup.add_mem _ h₁ h₂)
    (fun _ hy ↦ by rw [smul_neg]; exact AddSubgroup.neg_mem _ hy)⟩
  rintro ⟨z, rfl⟩
  refine TauCeti.SplitK0.induction_on z ⟨0, by simp⟩ (fun A ↦ ?_)
    (fun _ _ ⟨y₁, h₁⟩ ⟨y₂, h₂⟩ ↦ ⟨y₁ + y₂, by rw [map_add, h₁, h₂, smul_add]⟩)
    (fun _ ⟨y, hy⟩ ↦ ⟨-y, by rw [map_neg, hy, smul_neg]⟩)
  obtain ⟨k, hk⟩ := A.property
  refine ⟨k • TauCeti.SplitK0.of (FGModuleCat.of ℚ ℚ),
    (TauCeti.SplitK0.finrankEquiv.{0, 0} ℚ).injective ?_⟩
  rw [TauCeti.SplitK0.finrankEquiv_apply, TauCeti.SplitK0.finrankEquiv_apply, map_nsmul,
    map_nsmul, TauCeti.SplitK0.map_of, _root_.CategoryTheory.ObjectProperty.ι_obj,
    TauCeti.SplitK0.finrank_of, TauCeti.SplitK0.finrank_of, Module.finrank_self, hk]; simp; omega

/-- The inclusion of even-dimensional `ℚ`-vector spaces induces an injective, non-surjective map
on `SplitK0`. -/
theorem injective_and_not_surjective_map_evenFinrankProp :
    Function.Injective (TauCeti.SplitK0.map.{0, 0} evenFinrankProp.ι) ∧
      ¬ Function.Surjective (TauCeti.SplitK0.map.{0, 0} evenFinrankProp.ι) := by
  refine ⟨PaperLib.SplitK0.map_injective_of_isAdditivelyCofinal.{0, 0} evenFinrankProp.ι,
    fun hs ↦ ?_⟩
  obtain ⟨y, hy⟩ := (mem_range_map_evenFinrankProp_iff _).mp
    (hs (TauCeti.SplitK0.of (FGModuleCat.of ℚ ℚ)))
  have hf := congrArg (TauCeti.SplitK0.finrank ℚ) hy
  rw [TauCeti.SplitK0.finrank_of, Module.finrank_self, two_nsmul, map_add] at hf
  exact Int.not_even_one ⟨TauCeti.SplitK0.finrank ℚ y, hf⟩

/-- `FGModuleCat.{0} ℚ` is a nontrivial carrier (`0` and `ℚ` have distinct dimensions). -/
scoped instance instNontrivialFGModuleCatRat : Nontrivial (FGModuleCat.{0} ℚ) :=
  ⟨⟨0, FGModuleCat.of ℚ ℚ, fun h ↦ zero_ne_one <| (finrank_rat_of_isZero (isZero_zero _)).symm.trans
    ((congrArg (fun V : FGModuleCat.{0} ℚ ↦ Module.finrank ℚ V) h).trans (Module.finrank_self ℚ))⟩⟩

/-- Positive and negative `[Nontrivial]` witnesses for `Functor.IsAdditivelyCofinal`. -/
theorem exists_functor_isAdditivelyCofinal_and_not :
    (∃ F : evenFinrankProp.FullSubcategory ⥤ FGModuleCat.{0} ℚ,
      Functor.IsAdditivelyCofinal F) ∧
      ∃ G : _root_.CategoryTheory.ObjectProperty.FullSubcategory
          (IsZero (C := FGModuleCat.{0} ℚ)) ⥤ FGModuleCat.{0} ℚ,
        ¬ Functor.IsAdditivelyCofinal G := by
  refine ⟨⟨evenFinrankProp.ι, inferInstance⟩,
    ⟨_root_.CategoryTheory.ObjectProperty.ι (IsZero (C := FGModuleCat.{0} ℚ)), fun h ↦ ?_⟩⟩
  obtain ⟨Y, A, ⟨e⟩⟩ := h.exists_biprod_iso_obj (FGModuleCat.of ℚ ℚ)
  have hZ := (biprod_isZero_iff _ _).mp (A.property.of_iso e)
  exact zero_ne_one ((finrank_rat_of_isZero hZ.1).symm.trans (Module.finrank_self ℚ))

/-- Positive and negative `[Nontrivial]` witnesses for `ObjectProperty.IsAdditivelyCofinal`. -/
theorem exists_isAdditivelyCofinal_and_not :
    (∃ P : ObjectProperty (FGModuleCat.{0} ℚ), IsAdditivelyCofinal P) ∧
      ∃ Q : ObjectProperty (FGModuleCat.{0} ℚ), ¬ IsAdditivelyCofinal Q := by
  refine ⟨⟨evenFinrankProp, inferInstance⟩, ⟨IsZero, fun h ↦ ?_⟩⟩
  obtain ⟨Y, hZ⟩ := h.exists_biprod_prop (FGModuleCat.of ℚ ℚ)
  exact zero_ne_one
    ((finrank_rat_of_isZero ((biprod_isZero_iff _ _).mp hZ).1).symm.trans (Module.finrank_self ℚ))

/-- Positive and negative `[Nontrivial]` witnesses for `ObjectProperty.IsSummandCancelable`. -/
theorem exists_isSummandCancelable_and_not :
    (∃ P : ObjectProperty (FGModuleCat.{0} ℚ), IsSummandCancelable P) ∧
      ∃ Q : ObjectProperty (FGModuleCat.{0} ℚ), ¬ IsSummandCancelable Q := by
  let Q : ObjectProperty (FGModuleCat.{0} ℚ) := fun V ↦ Module.finrank ℚ V ≠ 1
  refine ⟨⟨evenFinrankProp, inferInstance⟩, ⟨Q, fun h ↦ ?_⟩⟩
  let L : FGModuleCat.{0} ℚ := FGModuleCat.of ℚ ℚ
  let L2 : FGModuleCat.{0} ℚ := L ⊞ L
  let L3 : FGModuleCat.{0} ℚ := L ⊞ L2
  have hL : Module.finrank ℚ L = 1 := Module.finrank_self ℚ
  have hLL : Q L2 := by
    change Module.finrank ℚ L2 ≠ 1; rw [FGModuleCat.finrank_biprod ℚ L L, hL]; decide
  have hLLL : Q L3 := by
    change Module.finrank ℚ L3 ≠ 1
    rw [FGModuleCat.finrank_biprod ℚ L L2, FGModuleCat.finrank_biprod ℚ L L, hL]; decide
  exact h.prop_left_of_biprod hLL hLLL hL

end EvenFinrankWitnesses
end PaperLib.CategoryTheory.ObjectProperty
