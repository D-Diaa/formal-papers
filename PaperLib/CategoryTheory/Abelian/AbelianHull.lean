/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.CategoryTheory.Preadditive.FreydCategory.RightFreyd
public import Mathlib.CategoryTheory.Preadditive.Mat
public import PaperLib.CategoryTheory.FinitelyPresentedFunctor.UniversalProperty.Extension
public import TauCeti.CategoryTheory.FinitelyPresentedFunctor.WeakKernels

import Mathlib.CategoryTheory.Limits.Preserves.Opposites
import PaperLib.CategoryTheory.FinitelyPresentedFunctor.RightFreyd
import PaperLib.CategoryTheory.FinitelyPresentedFunctor.UniversalProperty.Exactness

/-!
# The Freyd–Gruson Abelian Hull of an Additive Category

For an additive category `C` (`[Preadditive C] [HasFiniteBiproducts C]`), Freyd and Gruson
constructed the universal abelian category receiving `C` via the iterated finitely presented
functor completion
$$\mathrm{Ab}(C) := \mathrm{mod}((\mathrm{mod}\,C)^{\mathrm{op}})^{\mathrm{op}}.$$
Because `mod C = (TauCeti.isFinitelyPresentedFunctor C).FullSubcategory` is additive with cokernels,
its opposite `(mod C)ᵒᵖ` is additive with kernels (and hence weak kernels), so `mod((mod C)ᵒᵖ)` and
its opposite `AbelianHull C` are abelian categories by the Freyd–Auslander criterion. Moreover, even
when `C` is a large category whose ambient presheaf category `Cᵒᵖ ⥤ AddCommGrpCat` is not locally
`w`-small, the synthetic equivalence `RightFreyd C ≌ mod C` shows that `mod C` and `AbelianHull C`
preserve local `w`-smallness for every universe `w`.

For any abelian category `A` (in completely independent universes), precomposition with the
canonical fully faithful additive embedding `AbelianHull.of C : C ⥤ AbelianHull C` induces an
equivalence of categories `(AbelianHull C ⥤ₑ A) ≌ (C ⥤+ A)` between exact functors out of
`AbelianHull C` and additive functors out of `C`. All results in this module are proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `PaperLib.CategoryTheory.AbelianHull`: the Freyd–Gruson abelian hull `mod((mod C)ᵒᵖ)ᵒᵖ` of a
  preadditive category `C`.
- `PaperLib.CategoryTheory.AbelianHull.of`,
  `PaperLib.CategoryTheory.AbelianHull.fullyFaithfulOf`: the canonical fully faithful additive
  embedding `C ⥤ AbelianHull C`.
- `PaperLib.CategoryTheory.AbelianHull.precomp`, `PaperLib.CategoryTheory.AbelianHull.extend`:
  restriction `(AbelianHull C ⥤ₑ A) ⥤ (C ⥤+ A)` and exact extension
  `(C ⥤+ A) ⥤ (AbelianHull C ⥤ₑ A)`.
- `PaperLib.CategoryTheory.AbelianHull.ofCompExtendIso`,
  `PaperLib.CategoryTheory.AbelianHull.extendCompOfIso`,
  `PaperLib.CategoryTheory.AbelianHull.exactFunctorEquivalence`: unit/counit natural
  isomorphisms and the Freyd–Gruson universal equivalence `(AbelianHull C ⥤ₑ A) ≌ (C ⥤+ A)`.
- `PaperLib.CategoryTheory.AbelianHull.matSingleObjIntUnit`: rank-one free object in
  `AbelianHull (Mat_ (SingleObj ℤ))`.

## Main results

- `PaperLib.CategoryTheory.AbelianHull.Arrow.instLocallySmall`,
  `PaperLib.CategoryTheory.AbelianHull.Preadditive.RightFreyd.instLocallySmall`,
  `PaperLib.CategoryTheory.AbelianHull.instLocallySmallFinitelyPresentedFunctor`,
  `PaperLib.CategoryTheory.locallySmall_finitelyPresentedFunctor_iff`: local `w`-smallness of
  `Arrow C`, `RightFreyd C`, and `mod C`, and equivalence
  `LocallySmall.{w} (mod C) ↔ LocallySmall.{w} C`.
- `PaperLib.CategoryTheory.AbelianHull.instAbelian`,
  `PaperLib.CategoryTheory.AbelianHull.fullyFaithfulOf_map_preimage`,
  `PaperLib.CategoryTheory.AbelianHull.locallySmall_iff`: global `Abelian` structure on
  `AbelianHull C`, full-faithfulness preimage equation, and local `w`-smallness invariance
  `LocallySmall.{w} (AbelianHull C) ↔ LocallySmall.{w} C`.
- `PaperLib.CategoryTheory.AbelianHull.additive_exactFunctor_obj`,
  `PaperLib.CategoryTheory.AbelianHull.preservesFiniteLimits_extendObj`,
  `PaperLib.CategoryTheory.AbelianHull.preservesFiniteColimits_extendObj`,
  `PaperLib.CategoryTheory.AbelianHull.extendCompOfIso_inv_naturality`,
  `PaperLib.CategoryTheory.AbelianHull.whiskerLeft_of_extendCompOfIso_inv_comp_ofCompExtendIso`,
  `PaperLib.CategoryTheory.AbelianHull.instIsEquivalencePrecomp`,
  `PaperLib.CategoryTheory.AbelianHull.instIsEquivalenceExtend`: additivity, exactness of the
  extension functor, unit naturality and triangle equations, and equivalence properties of
  `precomp` and `extend`.
- `PaperLib.CategoryTheory.AbelianHull.not_isZero_matSingleObjIntUnit`,
  `PaperLib.CategoryTheory.AbelianHull.instNontrivialEndMatSingleObjIntUnit`,
  `PaperLib.CategoryTheory.AbelianHull.instNontrivialMatSingleObjInt`: concrete non-vacuity
  witnesses on `AbelianHull (Mat_ (SingleObj ℤ))`.

## References

- P. Freyd, *Abelian Categories*, Harper & Row, New York, 1964.
- P. Freyd, *Representations in Abelian categories*, Proc. Conf. Categorical Algebra (La Jolla,
  1965), Springer, 1966, pp. 95–120, `Zbl 0202.32402`.
- M. Auslander, *Coherent functors*, Proc. Conf. Categorical Algebra (La Jolla, 1965), Springer,
  1966, pp. 189–231.
- L. Gruson, *Foncteurs cohérents simples*, Lecture Notes in Math., Vol. 488, Springer, 1975,
  pp. 156–159.
- A. Beligiannis, *On the Freyd categories of an additive category*, Homology Homotopy Appl. **2**
  (2000), 147–185, `doi:10.4310/hha.2000.v2.n1.a11`.
- H. Krause, *Homological Theory of Representations*, Cambridge University Press, 2022, Proposition
  12.4.1, `doi:10.1017/9781108979108`.

## Tags

abelian hull, Freyd–Gruson completion, finitely presented functors, exact functors, additive
categories
-/

public section

universe w v₁ v₂ u₁ u₂

open CategoryTheory Limits Opposite

namespace PaperLib

/-! ### Local `w`-smallness of `Arrow C`, `RightFreyd C`, and `mod C` -/

namespace CategoryTheory

namespace AbelianHull

/-- If `C` is locally `w`-small, then `Arrow C` is locally `w`-small, since any arrow morphism
`u ⟶ v` is determined by its pair of components in `(u.left ⟶ v.left) × (u.right ⟶ v.right)`. -/
scoped instance Arrow.instLocallySmall
    {C : Type u₁} [Category.{v₁} C] [LocallySmall.{w} C] :
    LocallySmall.{w} (Arrow C) where
  hom_small u v := small_of_injective.{w}
    (f := fun φ : u ⟶ v ↦ ((φ.left, φ.right) : (u.left ⟶ v.left) × (u.right ⟶ v.right)))
    fun _ _ h ↦ CommaMorphism.ext (Prod.mk.inj h).1 (Prod.mk.inj h).2

/-- If a preadditive category `C` is locally `w`-small, then its right Freyd category
`Preadditive.RightFreyd C` is locally `w`-small as a quotient category of `Arrow C`. -/
scoped instance Preadditive.RightFreyd.instLocallySmall
    {C : Type u₁} [Category.{v₁} C] [Preadditive C] [LocallySmall.{w} C] :
    LocallySmall.{w} (Preadditive.RightFreyd C) :=
  have : LocallySmall.{w} (Arrow C) := Arrow.instLocallySmall
  { hom_small := fun _ _ ↦ small_of_surjective (Preadditive.RightFreyd.quotient C).map_surjective }

/-- If a preadditive category `C` is locally `w`-small, then the category
`mod C = (TauCeti.isFinitelyPresentedFunctor C).FullSubcategory` of finitely presented contravariant
additive functors is locally `w`-small, transferred along
`Preadditive.RightFreyd.equivalenceMod C`. -/
scoped instance instLocallySmallFinitelyPresentedFunctor
    {C : Type u₁} [Category.{v₁} C] [Preadditive C] [LocallySmall.{w} C] :
    LocallySmall.{w} (TauCeti.isFinitelyPresentedFunctor C).FullSubcategory :=
  have : LocallySmall.{w} (Preadditive.RightFreyd C) := Preadditive.RightFreyd.instLocallySmall
  (locallySmall_congr (Preadditive.RightFreyd.equivalenceMod C)).1 inferInstance

end AbelianHull

open scoped AbelianHull

/-- For any preadditive category `C` and universe `w`, the finitely presented functor category
`mod C = (TauCeti.isFinitelyPresentedFunctor C).FullSubcategory` is locally `w`-small if and only if
`C` is locally `w`-small. -/
theorem locallySmall_finitelyPresentedFunctor_iff (C : Type u₁) [Category.{v₁} C] [Preadditive C] :
    LocallySmall.{w} (TauCeti.isFinitelyPresentedFunctor C).FullSubcategory ↔ LocallySmall.{w} C :=
  ⟨fun _ ↦ locallySmall_of_faithful TauCeti.modYoneda, fun _ ↦ inferInstance⟩

/-! ### The Freyd–Gruson abelian hull `AbelianHull C := mod((mod C)ᵒᵖ)ᵒᵖ` -/

/-- The **Freyd–Gruson abelian hull**
$\mathrm{Ab}(C) := \mathrm{mod}((\mathrm{mod}\,C)^{\mathrm{op}})^{\mathrm{op}}$ of a preadditive
category `C` (an abelian category whenever `[HasFiniteBiproducts C]`). -/
@[expose] def AbelianHull (C : Type u₁) [Category.{v₁} C] [Preadditive C] :=
  ((TauCeti.isFinitelyPresentedFunctor
    ((TauCeti.isFinitelyPresentedFunctor C).FullSubcategory)ᵒᵖ).FullSubcategory)ᵒᵖ

namespace AbelianHull

/-- Category structure on `AbelianHull C`. -/
instance instCategory (C : Type u₁) [Category.{v₁} C] [Preadditive C] :
    Category (AbelianHull C) :=
  inferInstanceAs (Category
    (((TauCeti.isFinitelyPresentedFunctor
      ((TauCeti.isFinitelyPresentedFunctor C).FullSubcategory)ᵒᵖ).FullSubcategory)ᵒᵖ))

/-- Preadditive structure on `AbelianHull C`. -/
instance instPreadditive (C : Type u₁) [Category.{v₁} C] [Preadditive C] :
    Preadditive (AbelianHull C) :=
  inferInstanceAs (Preadditive
    (((TauCeti.isFinitelyPresentedFunctor
      ((TauCeti.isFinitelyPresentedFunctor C).FullSubcategory)ᵒᵖ).FullSubcategory)ᵒᵖ))

section Basic

variable (C : Type u₁) [Category.{v₁} C] [Preadditive C] [HasFiniteBiproducts C]

/-- When `C` has finite biproducts, `(TauCeti.isFinitelyPresentedFunctor C).FullSubcategory`
(`mod C`) is nonempty, derived directly from a zero object of `C` without traversing `Abelian`. -/
scoped instance instNonemptyMod : Nonempty (TauCeti.isFinitelyPresentedFunctor C).FullSubcategory :=
  ⟨TauCeti.modYoneda.obj HasZeroObject.zero.choose⟩

/-- When `C` has finite biproducts, `mod C` has binary biproducts. -/
noncomputable scoped instance instHasBinaryBiproductsMod :
    HasBinaryBiproducts (TauCeti.isFinitelyPresentedFunctor C).FullSubcategory :=
  have : HasBinaryBiproducts C := hasBinaryBiproducts_of_finite_biproducts C
  .of_hasBinaryProducts

/-- When `C` has finite biproducts, `(mod C)ᵒᵖ` has kernels (dual to cokernels in `mod C`). -/
scoped instance instHasKernelsModOp :
    HasKernels ((TauCeti.isFinitelyPresentedFunctor C).FullSubcategory)ᵒᵖ :=
  have : HasBinaryBiproducts C := hasBinaryBiproducts_of_finite_biproducts C
  have : HasCoequalizers (TauCeti.isFinitelyPresentedFunctor C).FullSubcategory :=
    Preadditive.hasCoequalizers_of_hasCokernels
  hasKernels_of_hasEqualizers _

/-- For an additive category `C`, the category `mod((mod C)ᵒᵖ)` is abelian by the Freyd–Auslander
criterion, since `(mod C)ᵒᵖ` is nonempty, has binary biproducts, and has kernels (dual to cokernels
in `mod C`). Consequently `AbelianHull C = mod((mod C)ᵒᵖ)ᵒᵖ` is abelian via
`CategoryTheory.instAbelianOpposite`. -/
noncomputable scoped instance instAbelianUnop :
    Abelian
      ((TauCeti.isFinitelyPresentedFunctor
        ((TauCeti.isFinitelyPresentedFunctor C).FullSubcategory)ᵒᵖ).FullSubcategory) :=
  inferInstance

/-- For an additive category `C` (`[Preadditive C] [HasFiniteBiproducts C]`), its Freyd–Gruson
abelian hull `AbelianHull C` is an `Abelian` category. -/
noncomputable instance instAbelian : Abelian (AbelianHull C) :=
  inferInstanceAs (Abelian
    (((TauCeti.isFinitelyPresentedFunctor
      ((TauCeti.isFinitelyPresentedFunctor C).FullSubcategory)ᵒᵖ).FullSubcategory)ᵒᵖ))

end Basic

section Embedding

variable (C : Type u₁) [Category.{v₁} C] [Preadditive C]

/-- The canonical covariant Yoneda-type embedding `C ⥤ AbelianHull C` of a preadditive category `C`
into its Freyd–Gruson abelian hull. -/
@[expose] def of : C ⥤ AbelianHull C :=
  ((TauCeti.modYoneda (C := C)).op ⋙ TauCeti.modYoneda).rightOp

/-- Defining equation for `AbelianHull.of C`. -/
theorem of_def :
    of C = ((TauCeti.modYoneda (C := C)).op ⋙ TauCeti.modYoneda).rightOp :=
  rfl

/-- The canonical embedding `AbelianHull.of C` is additive. -/
instance instAdditiveOf : (of C).Additive :=
  inferInstanceAs (((TauCeti.modYoneda (C := C)).op ⋙ TauCeti.modYoneda).rightOp.Additive)

/-- The canonical embedding `AbelianHull.of C` is full. -/
instance instFullOf : (of C).Full :=
  inferInstanceAs (((TauCeti.modYoneda (C := C)).op ⋙ TauCeti.modYoneda).rightOp.Full)

/-- The canonical embedding `AbelianHull.of C` is faithful. -/
instance instFaithfulOf : (of C).Faithful :=
  inferInstanceAs (((TauCeti.modYoneda (C := C)).op ⋙ TauCeti.modYoneda).rightOp.Faithful)

/-- Bundled full and faithful witness for `AbelianHull.of C : C ⥤ AbelianHull C`. -/
noncomputable def fullyFaithfulOf : (of C).FullyFaithful :=
  Functor.FullyFaithful.ofFullyFaithful (of C)

/-- The underlying map equivalence of `AbelianHull.fullyFaithfulOf C` agrees with `(of C).map`
on `preimage`. -/
@[grind =]
theorem fullyFaithfulOf_map_preimage {X Y : C} (f : (of C).obj X ⟶ (of C).obj Y) :
    (of C).map ((fullyFaithfulOf C).preimage f) = f :=
  (fullyFaithfulOf C).map_preimage f

variable {C} in
/-- If `C` is locally `w`-small, then `AbelianHull C` is locally `w`-small. -/
instance instLocallySmall [LocallySmall.{w} C] :
    LocallySmall.{w} (AbelianHull C) :=
  inferInstanceAs (LocallySmall.{w}
    (((TauCeti.isFinitelyPresentedFunctor
      ((TauCeti.isFinitelyPresentedFunctor C).FullSubcategory)ᵒᵖ).FullSubcategory)ᵒᵖ))

/-- For any preadditive category `C` and universe `w`, the Freyd–Gruson abelian hull `AbelianHull C`
is locally `w`-small if and only if `C` is locally `w`-small. -/
theorem locallySmall_iff : LocallySmall.{w} (AbelianHull C) ↔ LocallySmall.{w} C :=
  ⟨fun _ ↦ locallySmall_of_faithful (of C), fun _ ↦ inferInstance⟩

end Embedding

/-! ### Universal property of `AbelianHull C` for exact functors into abelian categories -/

section ColimitHelpers

variable {C : Type u₁} [Category.{v₁} C] [Preadditive C]
variable {A : Type u₂} [Category.{v₂} A]

private lemma preservesColimit_unop_modYoneda_comp_rightOp (G : AbelianHull C ⥤ₑ A)
    {X Y : C} (f : X ⟶ Y) :
    PreservesColimit (parallelPair (TauCeti.modYoneda.map f) 0)
      ((TauCeti.modYoneda ⋙
        (G.obj : (((TauCeti.isFinitelyPresentedFunctor
          ((TauCeti.isFinitelyPresentedFunctor C).FullSubcategory)ᵒᵖ).FullSubcategory)ᵒᵖ ⥤
            A)).rightOp).unop) := by
  let G₀ : (((TauCeti.isFinitelyPresentedFunctor
      ((TauCeti.isFinitelyPresentedFunctor C).FullSubcategory)ᵒᵖ).FullSubcategory)ᵒᵖ) ⥤ A := G.obj
  have : PreservesFiniteColimits G₀ := G.property.2
  have : PreservesFiniteLimits G₀.rightOp := preservesFiniteLimits_rightOp G₀
  have : PreservesColimitsOfShape WalkingParallelPair
      ((TauCeti.modYoneda ⋙ G₀.rightOp).unop) :=
    preservesColimitsOfShape_unop WalkingParallelPair (TauCeti.modYoneda ⋙ G₀.rightOp)
  infer_instance

private lemma preservesColimit_rightOp_exactFunctor (G : AbelianHull C ⥤ₑ A)
    {X Y : ((TauCeti.isFinitelyPresentedFunctor C).FullSubcategory)ᵒᵖ} (f : X ⟶ Y) :
    PreservesColimit (parallelPair (TauCeti.modYoneda.map f) 0)
      (G.obj : (((TauCeti.isFinitelyPresentedFunctor
        ((TauCeti.isFinitelyPresentedFunctor C).FullSubcategory)ᵒᵖ).FullSubcategory)ᵒᵖ ⥤
          A)).rightOp := by
  let G₀ : (((TauCeti.isFinitelyPresentedFunctor
      ((TauCeti.isFinitelyPresentedFunctor C).FullSubcategory)ᵒᵖ).FullSubcategory)ᵒᵖ) ⥤ A := G.obj
  have : PreservesFiniteLimits G₀ := G.property.1
  have : PreservesFiniteColimits G₀.rightOp := preservesFiniteColimits_rightOp G₀
  infer_instance

private noncomputable def modExtendIso {C' : Type u₁} [Category.{v₁} C'] [Preadditive C']
    {D' : Type u₂} [Category.{v₂} D'] [Preadditive D'] [Limits.HasCokernels D']
    {Φ Φ' : C' ⥤ D'} [Φ.Additive] [Φ'.Additive] (e : Φ ≅ Φ') :
    TauCeti.modExtend Φ ≅ TauCeti.modExtend Φ' where
  hom := TauCeti.modExtendNatTrans e.hom
  inv := TauCeti.modExtendNatTrans e.inv
  hom_inv_id := by
    rw [← TauCeti.modExtendNatTrans_comp, Iso.hom_inv_id, TauCeti.modExtendNatTrans_id]
  inv_hom_id := by
    rw [← TauCeti.modExtendNatTrans_comp, Iso.inv_hom_id, TauCeti.modExtendNatTrans_id]

end ColimitHelpers

section UniversalProperty

variable (C : Type u₁) [Category.{v₁} C] [Preadditive C] [HasFiniteBiproducts C]
variable (A : Type u₂) [Category.{v₂} A] [Abelian A]

variable {C A} in
/-- Every bundled exact functor `F : AbelianHull C ⥤ₑ A` into an abelian category `A` has an
additive underlying functor `F.obj`. -/
theorem additive_exactFunctor_obj (F : AbelianHull C ⥤ₑ A) : F.obj.Additive :=
  F.obj.additive_of_preserves_binary_products

/-- Precomposition functor `(AbelianHull C ⥤ₑ A) ⥤ (C ⥤+ A)` restricting an exact functor
`F : AbelianHull C ⥤ₑ A` along `AbelianHull.of C : C ⥤ AbelianHull C`. -/
@[expose] def precomp : (AbelianHull C ⥤ₑ A) ⥤ (C ⥤+ A) where
  obj F :=
    have := additive_exactFunctor_obj F
    AdditiveFunctor.of (of C ⋙ F.obj)
  map α := ObjectProperty.homMk (Functor.whiskerLeft (of C) α.hom)

/-- Defining equation for `AbelianHull.precomp C A`. -/
theorem precomp_def :
    precomp C A =
      { obj := fun F ↦
          have := additive_exactFunctor_obj F
          AdditiveFunctor.of (of C ⋙ F.obj)
        map := fun α ↦ ObjectProperty.homMk (Functor.whiskerLeft (of C) α.hom) } :=
  rfl

/-- The underlying functor of `(AbelianHull.precomp C A).obj F` is `AbelianHull.of C ⋙ F.obj`. -/
@[simp, grind =]
theorem precomp_obj_obj (F : AbelianHull C ⥤ₑ A) :
    ((precomp C A).obj F).obj = of C ⋙ F.obj :=
  rfl

/-- The underlying natural transformation of `(AbelianHull.precomp C A).map α` is
`Functor.whiskerLeft (AbelianHull.of C) α.hom`. -/
@[simp, grind =]
theorem precomp_map_hom {F G : AbelianHull C ⥤ₑ A} (α : F ⟶ G) :
    ((precomp C A).map α).hom = Functor.whiskerLeft (of C) α.hom :=
  rfl

/-- Additivity of the restriction functor `AbelianHull.precomp C A`. -/
instance instAdditivePrecomp : (precomp C A).Additive where
  map_add := rfl

variable {C A} in
/-- For any additive functor `Φ : C ⥤ A` into an abelian category `A`, the Freyd–Gruson extension
`(TauCeti.modExtend (TauCeti.modExtend Φ).op).leftOp : AbelianHull C ⥤ A` preserves finite
limits. -/
theorem preservesFiniteLimits_extendObj (Φ : C ⥤ A) [Φ.Additive] :
    PreservesFiniteLimits
      ((TauCeti.modExtend (TauCeti.modExtend Φ).op).leftOp : AbelianHull C ⥤ A) := by
  have : Nonempty C := HasZeroObject.zero.nonempty
  have : HasBinaryBiproducts C := hasBinaryBiproducts_of_finite_biproducts C
  exact preservesFiniteLimits_leftOp (TauCeti.modExtend (TauCeti.modExtend Φ).op)

variable {C A} in
/-- For any additive functor `Φ : C ⥤ A` into an abelian category `A`, the Freyd–Gruson extension
`(TauCeti.modExtend (TauCeti.modExtend Φ).op).leftOp : AbelianHull C ⥤ A` preserves finite
colimits. -/
theorem preservesFiniteColimits_extendObj (Φ : C ⥤ A) [Φ.Additive] :
    PreservesFiniteColimits
      ((TauCeti.modExtend (TauCeti.modExtend Φ).op).leftOp : AbelianHull C ⥤ A) := by
  have : Nonempty C := HasZeroObject.zero.nonempty
  have : HasBinaryBiproducts C := hasBinaryBiproducts_of_finite_biproducts C
  have : PreservesFiniteLimits (TauCeti.modExtend Φ).op :=
    preservesFiniteLimits_op (TauCeti.modExtend Φ)
  have : PreservesFiniteLimits (TauCeti.modExtend (TauCeti.modExtend Φ).op) :=
    (TauCeti.preservesFiniteLimits_modExtend_iff_preservesKernels (TauCeti.modExtend Φ).op).2
      fun _ _ _ ↦ inferInstance
  exact preservesFiniteColimits_leftOp (TauCeti.modExtend (TauCeti.modExtend Φ).op)

/-- Exact extension functor `(C ⥤+ A) ⥤ (AbelianHull C ⥤ₑ A)` sending an additive functor
`Φ : C ⥤+ A` to `((TauCeti.modExtend (TauCeti.modExtend Φ.obj).op).leftOp)`. -/
@[expose] noncomputable def extend : (C ⥤+ A) ⥤ (AbelianHull C ⥤ₑ A) where
  obj Φ := ⟨(TauCeti.modExtend (TauCeti.modExtend Φ.obj).op).leftOp,
    ⟨preservesFiniteLimits_extendObj Φ.obj, preservesFiniteColimits_extendObj Φ.obj⟩⟩
  map τ := ObjectProperty.homMk
    (NatTrans.leftOp (TauCeti.modExtendNatTrans (NatTrans.op (TauCeti.modExtendNatTrans τ.hom))))
  map_id Φ := ObjectProperty.hom_ext _ (by
    change NatTrans.leftOp
        (TauCeti.modExtendNatTrans (NatTrans.op (TauCeti.modExtendNatTrans (𝟙 Φ.obj)))) =
      𝟙 ((TauCeti.modExtend (TauCeti.modExtend Φ.obj).op).leftOp)
    rw [TauCeti.modExtendNatTrans_id, NatTrans.op_id, TauCeti.modExtendNatTrans_id,
      NatTrans.leftOp_id])
  map_comp {Φ₁ Φ₂ Φ₃} τ₁ τ₂ := ObjectProperty.hom_ext _ (by
    change NatTrans.leftOp
        (TauCeti.modExtendNatTrans (NatTrans.op (TauCeti.modExtendNatTrans (τ₁.hom ≫ τ₂.hom)))) =
      NatTrans.leftOp
          (TauCeti.modExtendNatTrans (NatTrans.op (TauCeti.modExtendNatTrans τ₁.hom))) ≫
        NatTrans.leftOp
          (TauCeti.modExtendNatTrans (NatTrans.op (TauCeti.modExtendNatTrans τ₂.hom)))
    rw [TauCeti.modExtendNatTrans_comp, NatTrans.op_comp, TauCeti.modExtendNatTrans_comp,
      NatTrans.leftOp_comp])

/-- Defining equation for `AbelianHull.extend C A` on objects. -/
theorem extend_def (Φ : C ⥤+ A) :
    ((extend C A).obj Φ).obj = (TauCeti.modExtend (TauCeti.modExtend Φ.obj).op).leftOp :=
  rfl

/-- The underlying functor of `(AbelianHull.extend C A).obj Φ` is
`(TauCeti.modExtend (TauCeti.modExtend Φ.obj).op).leftOp`. -/
@[simp, grind =]
theorem extend_obj_obj (Φ : C ⥤+ A) :
    ((extend C A).obj Φ).obj = (TauCeti.modExtend (TauCeti.modExtend Φ.obj).op).leftOp :=
  rfl

/-- The underlying natural transformation of `(AbelianHull.extend C A).map τ` is
`(TauCeti.modExtendNatTrans (TauCeti.modExtendNatTrans τ.hom).op).leftOp`. -/
@[simp, grind =]
theorem extend_map_hom {Φ Φ' : C ⥤+ A} (τ : Φ ⟶ Φ') :
    ((extend C A).map τ).hom =
      NatTrans.leftOp (TauCeti.modExtendNatTrans
        (NatTrans.op (TauCeti.modExtendNatTrans τ.hom))) :=
  rfl

variable {C A} in
private noncomputable def ofCompExtendMidIso (Φ : C ⥤+ A) :
    of C ⋙ ((extend C A).obj Φ).obj ≅ TauCeti.modYoneda ⋙ TauCeti.modExtend Φ.obj :=
  (NatIso.unop
    (Functor.isoWhiskerLeft (TauCeti.modYoneda (C := C)).op
      (TauCeti.modYonedaCompModExtendIso (TauCeti.modExtend Φ.obj).op))).symm

variable {C A} in
/-- Canonical natural isomorphism `AbelianHull.of C ⋙ ((AbelianHull.extend C A).obj Φ).obj ≅ Φ.obj`
identifying the exact extension on `AbelianHull.of C` with `Φ.obj`. -/
noncomputable def ofCompExtendIso (Φ : C ⥤+ A) :
    of C ⋙ ((extend C A).obj Φ).obj ≅ Φ.obj :=
  ofCompExtendMidIso Φ ≪≫ TauCeti.modYonedaCompModExtendIso Φ.obj

variable {C A} in
private lemma ofCompExtendIso_hom_app (Φ : C ⥤+ A) (X : C) :
    (ofCompExtendIso Φ).hom.app X =
      ((TauCeti.modYonedaCompModExtendIso (TauCeti.modExtend Φ.obj).op).inv.app
        (op (TauCeti.modYoneda.obj X))).unop ≫
        (TauCeti.modYonedaCompModExtendIso Φ.obj).hom.app X :=
  rfl

variable {C A} in
private abbrev rawUnderlying (G : AbelianHull C ⥤ₑ A) :
    (((TauCeti.isFinitelyPresentedFunctor
      ((TauCeti.isFinitelyPresentedFunctor C).FullSubcategory)ᵒᵖ).FullSubcategory)ᵒᵖ) ⥤ A :=
  G.obj

variable {C A} in
private lemma additive_rawUnderlying (G : AbelianHull C ⥤ₑ A) : (rawUnderlying G).Additive :=
  additive_exactFunctor_obj G

variable {C A} in
private def modYonedaCompUnopRightOpIso (G : AbelianHull C ⥤ₑ A) :
    TauCeti.modYoneda ⋙ (TauCeti.modYoneda ⋙ (rawUnderlying G).rightOp).unop ≅ of C ⋙ G.obj :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) fun f ↦ by
    change G.obj.map ((of C).map f) ≫ 𝟙 _ = 𝟙 _ ≫ G.obj.map ((of C).map f)
    rw [Category.comp_id, Category.id_comp]

variable {C A} in
private def opUnopModYonedaRightOpIso (G : AbelianHull C ⥤ₑ A) :
    ((TauCeti.modYoneda ⋙ (rawUnderlying G).rightOp).unop).op ≅
      TauCeti.modYoneda ⋙ (rawUnderlying G).rightOp :=
  Functor.unopOpIso (TauCeti.modYoneda ⋙ (rawUnderlying G).rightOp)

variable {C A} in
private noncomputable def extendOfCompIsoUnopRightOp (G : AbelianHull C ⥤ₑ A) :
    have := additive_exactFunctor_obj G
    TauCeti.modExtend (of C ⋙ G.obj) ≅
      (TauCeti.modYoneda ⋙ (rawUnderlying G).rightOp).unop :=
  have := additive_exactFunctor_obj G
  have := additive_rawUnderlying G
  let Θ : (TauCeti.isFinitelyPresentedFunctor C).FullSubcategory ⥤ A :=
    (TauCeti.modYoneda ⋙ (rawUnderlying G).rightOp).unop
  have : ∀ {X Y : C} (f : X ⟶ Y),
      PreservesColimit (parallelPair (TauCeti.modYoneda.map f) 0) Θ :=
    fun f ↦ preservesColimit_unop_modYoneda_comp_rightOp G f
  modExtendIso (modYonedaCompUnopRightOpIso G).symm ≪≫ TauCeti.modExtendCompModYonedaIso Θ

variable {C A} in
private lemma whiskerLeft_modYoneda_extendOfCompIsoUnopRightOp_inv (G : AbelianHull C ⥤ₑ A) :
    have := additive_exactFunctor_obj G
    Functor.whiskerLeft TauCeti.modYoneda (extendOfCompIsoUnopRightOp G).inv =
      (modYonedaCompUnopRightOpIso G).hom ≫
        (TauCeti.modYonedaCompModExtendIso (of C ⋙ G.obj)).inv := by
  have := additive_exactFunctor_obj G
  have := additive_rawUnderlying G
  let Θ : (TauCeti.isFinitelyPresentedFunctor C).FullSubcategory ⥤ A :=
    (TauCeti.modYoneda ⋙ (rawUnderlying G).rightOp).unop
  have : ∀ {X Y : C} (f : X ⟶ Y),
      PreservesColimit (parallelPair (TauCeti.modYoneda.map f) 0) Θ :=
    fun f ↦ preservesColimit_unop_modYoneda_comp_rightOp G f
  dsimp only [extendOfCompIsoUnopRightOp, Iso.trans_inv, modExtendIso]
  rw [Functor.whiskerLeft_comp, TauCeti.whiskerLeft_modYoneda_modExtendCompModYonedaIso_inv,
    TauCeti.whiskerLeft_modYoneda_modExtendNatTrans, Iso.inv_hom_id_assoc]
  rfl

variable {C A} in
private noncomputable def extendOfCompOpIsoRightOp (G : AbelianHull C ⥤ₑ A) :
    have := additive_exactFunctor_obj G
    (TauCeti.modExtend (of C ⋙ G.obj)).op ≅ TauCeti.modYoneda ⋙ (rawUnderlying G).rightOp :=
  have := additive_exactFunctor_obj G
  (NatIso.op (extendOfCompIsoUnopRightOp G)).symm ≪≫ opUnopModYonedaRightOpIso G

variable {C A} in
private noncomputable def extendCompOfRightOpIso (G : AbelianHull C ⥤ₑ A) :
    have := additive_exactFunctor_obj G
    TauCeti.modExtend (TauCeti.modExtend (of C ⋙ G.obj)).op ≅ (rawUnderlying G).rightOp :=
  have := additive_exactFunctor_obj G
  have := additive_rawUnderlying G
  have : ∀ {X Y : ((TauCeti.isFinitelyPresentedFunctor C).FullSubcategory)ᵒᵖ} (f : X ⟶ Y),
      PreservesColimit (parallelPair (TauCeti.modYoneda.map f) 0) (rawUnderlying G).rightOp :=
    fun f ↦ preservesColimit_rightOp_exactFunctor G f
  modExtendIso (extendOfCompOpIsoRightOp G) ≪≫
    TauCeti.modExtendCompModYonedaIso (rawUnderlying G).rightOp

variable {C A} in
private lemma whiskerLeft_modYoneda_extendCompOfRightOpIso_hom (G : AbelianHull C ⥤ₑ A) :
    have := additive_exactFunctor_obj G
    Functor.whiskerLeft TauCeti.modYoneda (extendCompOfRightOpIso G).hom =
      (TauCeti.modYonedaCompModExtendIso (TauCeti.modExtend (of C ⋙ G.obj)).op).hom ≫
        (extendOfCompOpIsoRightOp G).hom := by
  have := additive_exactFunctor_obj G
  have := additive_rawUnderlying G
  have : ∀ {X Y : ((TauCeti.isFinitelyPresentedFunctor C).FullSubcategory)ᵒᵖ} (f : X ⟶ Y),
      PreservesColimit (parallelPair (TauCeti.modYoneda.map f) 0) (rawUnderlying G).rightOp :=
    fun f ↦ preservesColimit_rightOp_exactFunctor G f
  dsimp only [extendCompOfRightOpIso, Iso.trans_hom, modExtendIso]
  rw [Functor.whiskerLeft_comp, TauCeti.whiskerLeft_modYoneda_modExtendNatTrans,
    TauCeti.whiskerLeft_modYoneda_modExtendCompModYonedaIso_hom, Category.assoc, Category.assoc,
    Iso.inv_hom_id, Category.comp_id]

variable {C A} in
/-- Canonical natural isomorphism
`((AbelianHull.extend C A).obj ((AbelianHull.precomp C A).obj G)).obj ≅ G.obj` reconstructing any
exact functor `G : AbelianHull C ⥤ₑ A` from its restriction to `C`. -/
noncomputable def extendCompOfIso (G : AbelianHull C ⥤ₑ A) :
    ((extend C A).obj ((precomp C A).obj G)).obj ≅ G.obj :=
  have := additive_exactFunctor_obj G
  { hom := NatTrans.leftOp (extendCompOfRightOpIso G).inv
    inv := NatTrans.leftOp (extendCompOfRightOpIso G).hom
    hom_inv_id := by
      change NatTrans.leftOp (extendCompOfRightOpIso G).inv ≫
          NatTrans.leftOp (extendCompOfRightOpIso G).hom = _
      rw [← NatTrans.leftOp_comp, Iso.hom_inv_id, NatTrans.leftOp_id]
      rfl
    inv_hom_id := by
      change NatTrans.leftOp (extendCompOfRightOpIso G).hom ≫
          NatTrans.leftOp (extendCompOfRightOpIso G).inv = _
      rw [← NatTrans.leftOp_comp, Iso.inv_hom_id, NatTrans.leftOp_id]
      rfl }

variable {C A} in
private lemma extendOfCompIsoUnopRightOp_inv_naturality
    {G G' : AbelianHull C ⥤ₑ A} (α : G ⟶ G') :
    let _ := additive_exactFunctor_obj G
    let _ := additive_exactFunctor_obj G'
    NatTrans.unop (Functor.whiskerLeft TauCeti.modYoneda
        (NatTrans.rightOp (α.hom : rawUnderlying G ⟶ rawUnderlying G'))) ≫
      (extendOfCompIsoUnopRightOp G').inv =
      (extendOfCompIsoUnopRightOp G).inv ≫
        TauCeti.modExtendNatTrans (Functor.whiskerLeft (of C) α.hom) := by
  have := additive_exactFunctor_obj G
  have := additive_exactFunctor_obj G'
  have := additive_rawUnderlying G
  have := additive_rawUnderlying G'
  let γ : of C ⋙ G.obj ⟶ of C ⋙ G'.obj := Functor.whiskerLeft (of C) α.hom
  let ΘG : (TauCeti.isFinitelyPresentedFunctor C).FullSubcategory ⥤ A :=
    (TauCeti.modYoneda ⋙ (rawUnderlying G).rightOp).unop
  let ΘG' : (TauCeti.isFinitelyPresentedFunctor C).FullSubcategory ⥤ A :=
    (TauCeti.modYoneda ⋙ (rawUnderlying G').rightOp).unop
  refine Eq.symm <| (TauCeti.modExtend_natTrans_ext (Ψ := ΘG)
    (Ψ' := TauCeti.modExtend (of C ⋙ G'.obj))
    (fun _ _ f ↦ preservesColimit_unop_modYoneda_comp_rightOp G f)).2 ?_
  dsimp only [ΘG, ΘG']
  rw [Functor.whiskerLeft_comp, Functor.whiskerLeft_comp,
    whiskerLeft_modYoneda_extendOfCompIsoUnopRightOp_inv G,
    whiskerLeft_modYoneda_extendOfCompIsoUnopRightOp_inv G',
    TauCeti.whiskerLeft_modYoneda_modExtendNatTrans, Category.assoc, Iso.inv_hom_id_assoc]
  ext X
  change 𝟙 ((of C ⋙ G.obj).obj X) ≫ γ.app X ≫
      (TauCeti.modYonedaCompModExtendIso (of C ⋙ G'.obj)).inv.app X =
    γ.app X ≫ 𝟙 ((of C ⋙ G'.obj).obj X) ≫
      (TauCeti.modYonedaCompModExtendIso (of C ⋙ G'.obj)).inv.app X
  rw [Category.id_comp, Category.id_comp]

variable {C A} in
/-- Naturality of `(extendCompOfIso _).inv` with respect to morphisms `α : G ⟶ G'` in
`AbelianHull C ⥤ₑ A`. -/
theorem extendCompOfIso_inv_naturality {G G' : AbelianHull C ⥤ₑ A} (α : G ⟶ G') :
    α.hom ≫ (extendCompOfIso G').inv =
      (extendCompOfIso G).inv ≫ ((extend C A).map ((precomp C A).map α)).hom := by
  have := additive_exactFunctor_obj G
  have := additive_exactFunctor_obj G'
  have := additive_rawUnderlying G
  have := additive_rawUnderlying G'
  rw [extend_map_hom, precomp_map_hom]
  -- Step 1: Pass to `RightOp` and cancel `modExtend_natTrans_ext` on `TauCeti.modYoneda`.
  let γ : of C ⋙ G.obj ⟶ of C ⋙ G'.obj := Functor.whiskerLeft (of C) α.hom
  change NatTrans.leftOp ((extendCompOfRightOpIso G').hom ≫
      NatTrans.rightOp (α.hom : rawUnderlying G ⟶ rawUnderlying G')) =
    NatTrans.leftOp (TauCeti.modExtendNatTrans (NatTrans.op (TauCeti.modExtendNatTrans γ)) ≫
      (extendCompOfRightOpIso G).hom)
  congr 1
  refine (TauCeti.modExtend_natTrans_ext (fun _ _ _ ↦ inferInstance)).2 ?_
  rw [Functor.whiskerLeft_comp, Functor.whiskerLeft_comp,
    whiskerLeft_modYoneda_extendCompOfRightOpIso_hom G',
    TauCeti.whiskerLeft_modYoneda_modExtendNatTrans,
    whiskerLeft_modYoneda_extendCompOfRightOpIso_hom G]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  congr 1
  -- Step 2: Reduce pointwise to `extendOfCompIsoUnopRightOp_inv_naturality`.
  ext F
  have hF := congrArg (fun η ↦ η.app F.unop) (extendOfCompIsoUnopRightOp_inv_naturality α)
  change (NatTrans.unop (Functor.whiskerLeft TauCeti.modYoneda
      (NatTrans.rightOp (α.hom : rawUnderlying G ⟶ rawUnderlying G')))).app F.unop ≫
      𝟙 _ ≫ (extendOfCompIsoUnopRightOp G').inv.app F.unop =
    (𝟙 _ ≫ (extendOfCompIsoUnopRightOp G).inv.app F.unop) ≫
      (TauCeti.modExtendNatTrans γ).app F.unop
  rwa [Category.id_comp, Category.id_comp]

variable {C A} in
private lemma counit_naturality_aux {Φ Φ' : C ⥤+ A} (τ : Φ ⟶ Φ') :
    ((precomp C A).map ((extend C A).map τ)).hom ≫ (ofCompExtendIso Φ').hom =
      (ofCompExtendIso Φ).hom ≫ τ.hom := by
  ext X
  change ((TauCeti.modExtendNatTrans (NatTrans.op (TauCeti.modExtendNatTrans τ.hom))).app
      (TauCeti.modYoneda.obj (op (TauCeti.modYoneda.obj X)))).unop ≫
      (((TauCeti.modYonedaCompModExtendIso (TauCeti.modExtend Φ'.obj).op).inv.app
        (op (TauCeti.modYoneda.obj X))).unop ≫
      (TauCeti.modYonedaCompModExtendIso Φ'.obj).hom.app X) =
    (((TauCeti.modYonedaCompModExtendIso (TauCeti.modExtend Φ.obj).op).inv.app
      (op (TauCeti.modYoneda.obj X))).unop ≫
      (TauCeti.modYonedaCompModExtendIso Φ.obj).hom.app X) ≫ τ.hom.app X
  rw [← Category.assoc, ← unop_comp,
    TauCeti.modYonedaCompModExtendIso_inv_comp_modExtendNatTrans_app]
  change (((TauCeti.modExtendNatTrans τ.hom).app (TauCeti.modYoneda.obj X)).op ≫
      (TauCeti.modYonedaCompModExtendIso (TauCeti.modExtend Φ.obj).op).inv.app
        (op (TauCeti.modYoneda.obj X))).unop ≫
      (TauCeti.modYonedaCompModExtendIso Φ'.obj).hom.app X = _
  rw [unop_comp, Quiver.Hom.unop_op, Category.assoc,
    TauCeti.modExtendNatTrans_app_modYoneda_comp_hom, ← Category.assoc]

variable {C A} in
/-- Triangle identity relating `Functor.whiskerLeft (AbelianHull.of C) (extendCompOfIso G).inv`
and `(ofCompExtendIso ((precomp C A).obj G)).hom`. -/
theorem whiskerLeft_of_extendCompOfIso_inv_comp_ofCompExtendIso (G : AbelianHull C ⥤ₑ A) :
    Functor.whiskerLeft (of C) (extendCompOfIso G).inv ≫
      (ofCompExtendIso ((precomp C A).obj G)).hom = 𝟙 (of C ⋙ G.obj) := by
  have := additive_exactFunctor_obj G
  ext X
  let u : (of C ⋙ G.obj).obj X ⟶
      (TauCeti.modExtend (of C ⋙ G.obj)).obj (TauCeti.modYoneda.obj X) :=
    (TauCeti.modYonedaCompModExtendIso (of C ⋙ G.obj)).inv.app X
  let v : (TauCeti.modExtend (of C ⋙ G.obj)).obj (TauCeti.modYoneda.obj X) ⟶
      (of C ⋙ G.obj).obj X :=
    (TauCeti.modYonedaCompModExtendIso (of C ⋙ G.obj)).hom.app X
  let a : (TauCeti.modExtend (of C ⋙ G.obj)).obj (TauCeti.modYoneda.obj X) ⟶
      unop ((TauCeti.modExtend (TauCeti.modExtend (of C ⋙ G.obj)).op).obj
        (TauCeti.modYoneda.obj (op (TauCeti.modYoneda.obj X)))) :=
    ((TauCeti.modYonedaCompModExtendIso (TauCeti.modExtend (of C ⋙ G.obj)).op).hom.app
      (op (TauCeti.modYoneda.obj X))).unop
  let b : unop ((TauCeti.modExtend (TauCeti.modExtend (of C ⋙ G.obj)).op).obj
        (TauCeti.modYoneda.obj (op (TauCeti.modYoneda.obj X)))) ⟶
      (TauCeti.modExtend (of C ⋙ G.obj)).obj (TauCeti.modYoneda.obj X) :=
    ((TauCeti.modYonedaCompModExtendIso (TauCeti.modExtend (of C ⋙ G.obj)).op).inv.app
      (op (TauCeti.modYoneda.obj X))).unop
  have hab : a ≫ b = 𝟙 _ :=
    Quiver.Hom.op_inj
      ((TauCeti.modYonedaCompModExtendIso (TauCeti.modExtend (of C ⋙ G.obj)).op).inv_hom_id_app
        (op (TauCeti.modYoneda.obj X)))
  have huv : u ≫ v = 𝟙 _ :=
    (TauCeti.modYonedaCompModExtendIso (of C ⋙ G.obj)).inv_hom_id_app X
  have h₂ : ((extendCompOfRightOpIso G).hom.app
      (TauCeti.modYoneda.obj (op (TauCeti.modYoneda.obj X)))).unop =
      (((TauCeti.modYonedaCompModExtendIso (TauCeti.modExtend (of C ⋙ G.obj)).op).hom ≫
        (extendOfCompOpIsoRightOp G).hom).app (op (TauCeti.modYoneda.obj X))).unop :=
    congrArg (fun η ↦ (η.app (op (TauCeti.modYoneda.obj X))).unop)
      (whiskerLeft_modYoneda_extendCompOfRightOpIso_hom G)
  have h₁ : (extendOfCompIsoUnopRightOp G).inv.app (TauCeti.modYoneda.obj X) = u :=
    (congrArg (fun η ↦ η.app X)
      (whiskerLeft_modYoneda_extendOfCompIsoUnopRightOp_inv G)).trans (Category.id_comp u)
  have h₃ : (((TauCeti.modYonedaCompModExtendIso (TauCeti.modExtend (of C ⋙ G.obj)).op).hom ≫
      (extendOfCompOpIsoRightOp G).hom).app (op (TauCeti.modYoneda.obj X))).unop = u ≫ a :=
    congrArg (· ≫ a) ((Category.id_comp
      ((extendOfCompIsoUnopRightOp G).inv.app (TauCeti.modYoneda.obj X))).trans h₁)
  exact (congrArg (· ≫ (b ≫ v)) (h₂.trans h₃)).trans
    ((Category.assoc u a (b ≫ v)).trans
      ((congrArg (u ≫ ·) ((Category.assoc a b v).symm.trans
        ((congrArg (· ≫ v) hab).trans (Category.id_comp v)))).trans huv))

/-- **Universal property of the Freyd–Gruson abelian hull**
(Freyd 1966; Gruson 1975; Krause 2022, Proposition 12.4.1). For any additive category `C`
(`[Preadditive C] [HasFiniteBiproducts C]`) and any abelian category `A`, restriction along
`AbelianHull.of C : C ⥤ AbelianHull C` defines an equivalence of categories
`(AbelianHull C ⥤ₑ A) ≌ (C ⥤+ A)` with quasi-inverse `AbelianHull.extend C A`. -/
@[expose] noncomputable def exactFunctorEquivalence : (AbelianHull C ⥤ₑ A) ≌ (C ⥤+ A) where
  functor := precomp C A
  inverse := extend C A
  unitIso := NatIso.ofComponents
    (fun G ↦ ObjectProperty.isoMk _ (extendCompOfIso G).symm)
    (fun α ↦ by
      ext1
      exact extendCompOfIso_inv_naturality α)
  counitIso := NatIso.ofComponents
    (fun Φ ↦ ObjectProperty.isoMk _ (ofCompExtendIso Φ))
    (fun τ ↦ by
      ext1
      exact counit_naturality_aux τ)
  functor_unitIso_comp G := by
    ext1
    exact whiskerLeft_of_extendCompOfIso_inv_comp_ofCompExtendIso G

/-- The forward functor of `AbelianHull.exactFunctorEquivalence C A` is
`AbelianHull.precomp C A`. -/
@[simp, grind =]
theorem exactFunctorEquivalence_functor :
    (exactFunctorEquivalence C A).functor = precomp C A :=
  rfl

/-- The quasi-inverse functor of `AbelianHull.exactFunctorEquivalence C A` is
`AbelianHull.extend C A`. -/
@[simp, grind =]
theorem exactFunctorEquivalence_inverse :
    (exactFunctorEquivalence C A).inverse = extend C A :=
  rfl

/-- Precomposition with `AbelianHull.of C` is an equivalence of categories
`(AbelianHull C ⥤ₑ A) ⥤ (C ⥤+ A)` for every abelian category `A`. -/
instance instIsEquivalencePrecomp : (precomp C A).IsEquivalence := by
  rw [← exactFunctorEquivalence_functor C A]
  exact (exactFunctorEquivalence C A).isEquivalence_functor

/-- Exact extension `AbelianHull.extend C A` is an equivalence of categories
`(C ⥤+ A) ⥤ (AbelianHull C ⥤ₑ A)` for every abelian category `A`. -/
instance instIsEquivalenceExtend : (extend C A).IsEquivalence := by
  rw [← exactFunctorEquivalence_inverse C A]
  exact (exactFunctorEquivalence C A).isEquivalence_inverse

end UniversalProperty

/-! ### Concrete non-vacuity witnesses on `Mat_ (SingleObj ℤ)` -/

section Witnesses

/-- The rank-one free object in `AbelianHull (Mat_ (SingleObj ℤ))`, obtained as the image of
`SingleObj.star ℤ` under `Mat_.embedding (SingleObj ℤ) ⋙ AbelianHull.of (Mat_ (SingleObj ℤ))`. -/
@[expose] noncomputable def matSingleObjIntUnit : AbelianHull (Mat_ (SingleObj ℤ)) :=
  (of (Mat_ (SingleObj ℤ))).obj ((Mat_.embedding (SingleObj ℤ)).obj (SingleObj.star ℤ))

/-- Defining equation for `AbelianHull.matSingleObjIntUnit`. -/
theorem matSingleObjIntUnit_def :
    matSingleObjIntUnit =
      (of (Mat_ (SingleObj ℤ))).obj ((Mat_.embedding (SingleObj ℤ)).obj (SingleObj.star ℤ)) :=
  rfl

/-- The rank-one object `matSingleObjIntUnit` is nonzero in `AbelianHull (Mat_ (SingleObj ℤ))`. -/
theorem not_isZero_matSingleObjIntUnit : ¬ IsZero matSingleObjIntUnit := by
  intro h0
  let E : SingleObj ℤ ⥤ AbelianHull (Mat_ (SingleObj ℤ)) :=
    Mat_.embedding (SingleObj ℤ) ⋙ of (Mat_ (SingleObj ℤ))
  have hid : E.map (𝟙 (SingleObj.star ℤ)) = E.map 0 := by
    rw [E.map_id, E.map_zero]
    exact (IsZero.iff_id_eq_zero _).1 h0
  have h10 : (1 : ℤ) = (0 : ℤ) := E.map_injective hid
  exact one_ne_zero h10

/-- The endomorphism group of `matSingleObjIntUnit` in `AbelianHull (Mat_ (SingleObj ℤ))` is
nontrivial, via full faithfulness of `AbelianHull.of` and `Mat_.embedding` on `SingleObj ℤ`. -/
scoped instance instNontrivialEndMatSingleObjIntUnit :
    Nontrivial (matSingleObjIntUnit ⟶ matSingleObjIntUnit) :=
  ⟨0, 𝟙 matSingleObjIntUnit, fun h ↦
    not_isZero_matSingleObjIntUnit ((IsZero.iff_id_eq_zero _).2 h.symm)⟩

/-- `AbelianHull (Mat_ (SingleObj ℤ))` is nontrivial on objects. -/
scoped instance instNontrivialMatSingleObjInt :
    Nontrivial (AbelianHull (Mat_ (SingleObj ℤ))) := by
  obtain ⟨Z, hZ⟩ := HasZeroObject.zero (C := AbelianHull (Mat_ (SingleObj ℤ)))
  exact ⟨Z, matSingleObjIntUnit, fun h ↦ not_isZero_matSingleObjIntUnit (h ▸ hZ)⟩

end Witnesses

end AbelianHull

end CategoryTheory

end PaperLib
