module

public import Mathlib.CategoryTheory.Category.PartialFun
public import Mathlib.CategoryTheory.Distributive.Monoidal
public import Mathlib.CategoryTheory.Monad.Algebra
public import Mathlib.CategoryTheory.Monad.Types
public import Mathlib.CategoryTheory.Monoidal.Types.Basic
public import TauCeti.CategoryTheory.Category.Pointed.Closed
public import TauCeti.CategoryTheory.Category.Pointed.Limits

import Mathlib.CategoryTheory.Adjunction.Basic
import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.Category.Basic
import Mathlib.CategoryTheory.Category.KleisliCat
import Mathlib.CategoryTheory.Category.Pointed
import Mathlib.CategoryTheory.Equivalence
import Mathlib.CategoryTheory.EssentialImage
import Mathlib.CategoryTheory.Functor.Basic
import Mathlib.CategoryTheory.Functor.FullyFaithful
import Mathlib.CategoryTheory.Iso
import Mathlib.CategoryTheory.Limits.HasLimits
import Mathlib.CategoryTheory.Limits.IsLimit
import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.BinaryFan
import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.BinaryProducts
import Mathlib.CategoryTheory.Monad.Basic
import Mathlib.CategoryTheory.Monad.Kleisli
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Monoidal.Category
import Mathlib.CategoryTheory.Monoidal.Closed.Basic
import Mathlib.CategoryTheory.Monoidal.Functor
import Mathlib.CategoryTheory.NatIso
import Mathlib.CategoryTheory.Types.Basic
import Mathlib.Data.Bool.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Option.Basic
import Mathlib.Data.PFun
import Mathlib.Data.Quot
import Mathlib.Data.Sum.Basic
import Mathlib.Logic.Equiv.Defs
import Mathlib.Logic.Equiv.Option
import Mathlib.Logic.Function.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.NormNum
import TauCeti.CategoryTheory.Category.Pointed.Smash.Basic

/-!
# Pointed Option Types, Wedge Sums, Smash Products, Kleisli Partiality, and Free Pointed Algebras

This module develops the unified categorical, monoidal, and algebraic theory of pointed types
`Pointed.{u}`, free pointed types `typeToPointed` (`Option` pointed at `none`), wedge sums,
smash products, internal pointed homs, partial functions `PartialFun.{u}`, and the Maybe/Option
monad `ofTypeMonad Option.{u}` under standard Lean axioms.

## Main definitions

* `PaperLib.Data.Option.PointedSmashAlgebra.WedgeSum`, `wedgeInl`, `wedgeInr`, `wedgeDesc`,
  `wedgeCofan`, `wedgeMap`: wedge sums of pointed types and their universal mediating morphisms.
* `PaperLib.Data.Option.PointedSmashAlgebra.typeToPointedCoreMonoidal`,
  `typeToPointedMonoidal`, `typeToPointedBraided`: strong symmetric monoidal structure on
  `typeToPointed` from `(Type u, ×, PUnit)` to `(Pointed.{u}, ∧, Option PUnit)`.
* `PaperLib.Data.Option.PointedSmashAlgebra.pointedToOptionAlgebra`,
  `optionAlgebraToPointed`, `optionAlgebraEquivPointed`: equivalence between Eilenberg--Moore
  algebras of `ofTypeMonad Option.{u}` and `Pointed.{u}`.
* `PaperLib.Data.Option.PointedSmashAlgebra.smashLeftDistribWedge`,
  `smashRightDistribWedge`, `smashCurryEquiv`: explicit left and right distributivity of the
  smash product over wedge sums and pointed smash-hom currying.
* `PaperLib.Data.Option.PointedSmashAlgebra.optionKleisliHomEquivPointedHom`,
  `optionKleisliToPointed`, `pointedToOptionKleisli`, `optionKleisliEquivPointed`,
  `optionKleisliEquivPartialFun`: equivalences identifying `KleisliCat Option.{u}` with
  `Pointed.{u}` and `PartialFun.{u}`.
* `PaperLib.Data.Option.PointedSmashAlgebra.wedgeOptionEquiv`, `smashOptionEquiv`,
  `predOptKleisli`: explicit equivalences with `Option` and the predecessor Kleisli morphism.

## Main results

* `PaperLib.Data.Option.PointedSmashAlgebra.isColimitWedgeCofan`, `wedgeSumIsoCoprod`:
  the wedge sum is the binary coproduct in `Pointed.{u}`.
* `PaperLib.Data.Option.PointedSmashAlgebra.optionPointed_wedgeCoproduct_smashMonoidal`:
  unites wedge coproducts, Boolean identification of the smash unit (`smashUnitIsoBool`),
  strong symmetric monoidality of `typeToPointed`, and the Eilenberg--Moore equivalence.
* `PaperLib.Data.Option.PointedSmashAlgebra.smashProduct_distributesOver_wedgeSum`:
  unites left and right smash-over-wedge distributivity, braiding compatibility,
  `IsMonoidalDistrib Pointed.{u}`, and closed unit/counit triangle coherence.
* `PaperLib.Data.Option.PointedSmashAlgebra.optionKleisli_equiv_partialFunCategory`:
  unites the Kleisli--pointed hom bijection, full faithfulness and essential surjectivity of
  `optionKleisliToPointed`, and equivalences with `Pointed.{u}`, `PartialFun.{u}`, and
  `Kleisli (ofTypeMonad Option.{u})`.
* `PaperLib.Data.Option.PointedSmashAlgebra.card_wedgeOption_finTwo_finThree`,
  `not_iso_wedgeSum_smash_finTwo_finThree`, `not_iso_wedgeSum_smash_finThree_self`:
  concrete finite-type cardinality separations between wedge sums and smash products.

## References

* E. Riehl, *Category Theory in Context*, Dover Publications, 2017, ISBN 048680903X.
* F. Borceux, *Handbook of Categorical Algebra: Volume 1, Basic Category Theory*,
  Cambridge University Press, 1994, ISBN 978-0-521-44178-0.
* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, ISBN 0-521-79540-0.
* J. P. May, *The Geometry of Iterated Loop Spaces*, Lecture Notes in Mathematics,
  Springer, 1972, DOI 10.1007/bfb0067491.
* E. G. Manes and M. A. Arbib, *Algebraic Approaches to Program Semantics*,
  Springer, 1986, DOI 10.1007/978-1-4612-4962-7, ISBN 978-1-4612-9377-4.
* E. Moggi, *Notions of computation and monads*, Information and Computation, 1991,
  DOI 10.1016/0890-5401(91)90052-4.
-/

public section

namespace PaperLib.Data.Option.PointedSmashAlgebra

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

universe u

section WedgeAndMonoidal

/-! ### 1. Wedge Sum as Binary Coproduct in `Pointed` -/

private def wedgeSetoid (X Y : Pointed.{u}) : Setoid (X ⊕ Y) where
  r p q :=
    p = q ∨
      (p = Sum.inl X.point ∨ p = Sum.inr Y.point) ∧
      (q = Sum.inl X.point ∨ q = Sum.inr Y.point)
  iseqv :=
    { refl _ := .inl rfl
      symm := by rintro p q (rfl | ⟨hp, hq⟩); exacts [.inl rfl, .inr ⟨hq, hp⟩]
      trans := by
        rintro p q r (rfl | ⟨hp, hq⟩) hqr
        · exact hqr
        rcases hqr with rfl | ⟨-, hr⟩
        exacts [.inr ⟨hp, hq⟩, .inr ⟨hp, hr⟩] }

/-- The wedge sum `X ∨ Y` of two pointed types as a quotient of `X ⊕ Y` identifying the two
basepoints `Sum.inl X.point` and `Sum.inr Y.point`. -/
def WedgeSum (X Y : Pointed.{u}) : Pointed.{u} :=
  Pointed.of (Quotient.mk (wedgeSetoid X Y) (Sum.inl X.point))

/-- Left canonical inclusion `X ⟶ WedgeSum X Y`. -/
def wedgeInl (X Y : Pointed.{u}) : X ⟶ WedgeSum X Y where
  toFun x := Quotient.mk (wedgeSetoid X Y) (Sum.inl x)
  map_point := rfl

/-- Right canonical inclusion `Y ⟶ WedgeSum X Y`. -/
def wedgeInr (X Y : Pointed.{u}) : Y ⟶ WedgeSum X Y where
  toFun y := Quotient.mk (wedgeSetoid X Y) (Sum.inr y)
  map_point := Quotient.sound (.inr ⟨.inr rfl, .inl rfl⟩)

@[simp, grind =]
theorem wedgeInl_point (X Y : Pointed.{u}) :
    (wedgeInl X Y).toFun X.point = (WedgeSum X Y).point :=
  (wedgeInl X Y).map_point

@[simp, grind =]
theorem wedgeInr_point (X Y : Pointed.{u}) :
    (wedgeInr X Y).toFun Y.point = (WedgeSum X Y).point :=
  (wedgeInr X Y).map_point

/-- Induction principle for elements of `WedgeSum X Y`. -/
theorem wedgeSum_ind {X Y : Pointed.{u}} {motive : WedgeSum X Y → Prop}
    (hl : ∀ x : X, motive ((wedgeInl X Y).toFun x))
    (hr : ∀ y : Y, motive ((wedgeInr X Y).toFun y))
    (w : WedgeSum X Y) : motive w := by
  refine Quotient.ind (fun s ↦ ?_) w
  rcases s with x | y
  · exact hl x
  · exact hr y

/-- Extensionality for morphisms out of `WedgeSum X Y`. -/
@[ext]
theorem wedgeSum_hom_ext {X Y Z : Pointed.{u}} {f g : WedgeSum X Y ⟶ Z}
    (hl : wedgeInl X Y ≫ f = wedgeInl X Y ≫ g)
    (hr : wedgeInr X Y ≫ f = wedgeInr X Y ≫ g) : f = g := by
  apply Pointed.Hom.ext
  funext w
  induction w using wedgeSum_ind with
  | hl x => exact congrArg (fun φ : X ⟶ Z ↦ φ.toFun x) hl
  | hr y => exact congrArg (fun φ : Y ⟶ Z ↦ φ.toFun y) hr

theorem wedgeInl_eq_wedgeInr_iff {X Y : Pointed.{u}} {x : X} {y : Y} :
    (wedgeInl X Y).toFun x = (wedgeInr X Y).toFun y ↔ x = X.point ∧ y = Y.point := by
  change Quotient.mk (wedgeSetoid X Y) (Sum.inl x) =
      Quotient.mk (wedgeSetoid X Y) (Sum.inr y) ↔ x = X.point ∧ y = Y.point
  rw [Quotient.eq]
  refine ⟨?_, ?_⟩
  · rintro (h | ⟨hx, hy⟩)
    · cases h
    · refine ⟨?_, ?_⟩
      · rcases hx with hx | hx; exacts [Sum.inl.inj hx, False.elim (by cases hx)]
      · rcases hy with hy | hy; exacts [False.elim (by cases hy), Sum.inr.inj hy]
  · rintro ⟨rfl, rfl⟩; exact .inr ⟨.inl rfl, .inr rfl⟩

theorem wedgeInl_injective (X Y : Pointed.{u}) : Function.Injective (wedgeInl X Y).toFun := by
  intro x₁ x₂ h
  change Quotient.mk (wedgeSetoid X Y) (Sum.inl x₁) =
    Quotient.mk (wedgeSetoid X Y) (Sum.inl x₂) at h
  rw [Quotient.eq] at h
  rcases h with h | ⟨h₁, h₂⟩
  · exact Sum.inl.inj h
  · have hx₁ : x₁ = X.point := by
      rcases h₁ with h₁ | h₁; exacts [Sum.inl.inj h₁, False.elim (by cases h₁)]
    have hx₂ : x₂ = X.point := by
      rcases h₂ with h₂ | h₂; exacts [Sum.inl.inj h₂, False.elim (by cases h₂)]
    exact hx₁.trans hx₂.symm

theorem wedgeInr_injective (X Y : Pointed.{u}) : Function.Injective (wedgeInr X Y).toFun := by
  intro y₁ y₂ h
  change Quotient.mk (wedgeSetoid X Y) (Sum.inr y₁) =
    Quotient.mk (wedgeSetoid X Y) (Sum.inr y₂) at h
  rw [Quotient.eq] at h
  rcases h with h | ⟨h₁, h₂⟩
  · exact Sum.inr.inj h
  · have hy₁ : y₁ = Y.point := by
      rcases h₁ with h₁ | h₁; exacts [False.elim (by cases h₁), Sum.inr.inj h₁]
    have hy₂ : y₂ = Y.point := by
      rcases h₂ with h₂ | h₂; exacts [False.elim (by cases h₂), Sum.inr.inj h₂]
    exact hy₁.trans hy₂.symm

/-- Universal mediating morphism out of `WedgeSum X Y` induced by `f : X ⟶ Z` and `g : Y ⟶ Z`. -/
def wedgeDesc {X Y Z : Pointed.{u}} (f : X ⟶ Z) (g : Y ⟶ Z) : WedgeSum X Y ⟶ Z where
  toFun := Quotient.lift (Sum.elim f.toFun g.toFun) <| by
    have hpt : ∀ s : X ⊕ Y,
        s = Sum.inl X.point ∨ s = Sum.inr Y.point → Sum.elim f.toFun g.toFun s = Z.point := by
      rintro s (rfl | rfl); exacts [f.map_point, g.map_point]
    rintro s t (rfl | ⟨hs, ht⟩); exacts [rfl, (hpt s hs).trans (hpt t ht).symm]
  map_point := f.map_point

@[simp, grind =] theorem wedgeDesc_inl {X Y Z : Pointed.{u}} (f : X ⟶ Z) (g : Y ⟶ Z) :
    wedgeInl X Y ≫ wedgeDesc f g = f := Pointed.Hom.ext rfl

@[simp, grind =] theorem wedgeDesc_inr {X Y Z : Pointed.{u}} (f : X ⟶ Z) (g : Y ⟶ Z) :
    wedgeInr X Y ≫ wedgeDesc f g = g := Pointed.Hom.ext rfl

@[simp, grind =] theorem wedgeDesc_apply_inl {X Y Z : Pointed.{u}} (f : X ⟶ Z) (g : Y ⟶ Z)
    (x : X) : (wedgeDesc f g).toFun ((wedgeInl X Y).toFun x) = f.toFun x :=
  congrArg (fun φ : X ⟶ Z ↦ φ.toFun x) (wedgeDesc_inl f g)

@[simp, grind =] theorem wedgeDesc_apply_inr {X Y Z : Pointed.{u}} (f : X ⟶ Z) (g : Y ⟶ Z)
    (y : Y) : (wedgeDesc f g).toFun ((wedgeInr X Y).toFun y) = g.toFun y :=
  congrArg (fun φ : Y ⟶ Z ↦ φ.toFun y) (wedgeDesc_inr f g)

/-- Binary cofan on `X` and `Y` in `Pointed.{u}` with vertex `WedgeSum X Y`. -/
@[expose] def wedgeCofan (X Y : Pointed.{u}) : BinaryCofan X Y :=
  BinaryCofan.mk (wedgeInl X Y) (wedgeInr X Y)

@[simp, grind =] theorem wedgeCofan_pt (X Y : Pointed.{u}) :
    (wedgeCofan X Y).pt = WedgeSum X Y := (rfl)

@[simp, grind =] theorem wedgeCofan_inl (X Y : Pointed.{u}) :
    (wedgeCofan X Y).inl = wedgeInl X Y := (rfl)

@[simp, grind =] theorem wedgeCofan_inr (X Y : Pointed.{u}) :
    (wedgeCofan X Y).inr = wedgeInr X Y := (rfl)

/-- `wedgeCofan X Y` is a colimit cocone in `Pointed.{u}`. -/
def isColimitWedgeCofan (X Y : Pointed.{u}) : IsColimit (wedgeCofan X Y) :=
  BinaryCofan.IsColimit.mk (wedgeCofan X Y)
    (fun f g ↦ wedgeDesc f g) (fun f g ↦ wedgeDesc_inl f g) (fun f g ↦ wedgeDesc_inr f g)
    (fun f g _ hm₁ hm₂ ↦ wedgeSum_hom_ext
      (hm₁.trans (wedgeDesc_inl f g).symm) (hm₂.trans (wedgeDesc_inr f g).symm))

/-- Canonical isomorphism `WedgeSum X Y ≅ X ⨿ Y` in `Pointed.{u}`. -/
noncomputable def wedgeSumIsoCoprod (X Y : Pointed.{u}) : WedgeSum X Y ≅ X ⨿ Y where
  hom := wedgeDesc coprod.inl coprod.inr
  inv := coprod.desc (wedgeInl X Y) (wedgeInr X Y)
  hom_inv_id := by
    apply wedgeSum_hom_ext
    · change wedgeInl X Y ≫ wedgeDesc coprod.inl coprod.inr ≫
          coprod.desc (wedgeInl X Y) (wedgeInr X Y) = wedgeInl X Y
      rw [← Category.assoc, wedgeDesc_inl, coprod.inl_desc]
    · change wedgeInr X Y ≫ wedgeDesc coprod.inl coprod.inr ≫
          coprod.desc (wedgeInl X Y) (wedgeInr X Y) = wedgeInr X Y
      rw [← Category.assoc, wedgeDesc_inr, coprod.inr_desc]
  inv_hom_id := by apply coprod.hom_ext <;> simp

@[simp, grind =] theorem wedgeInl_comp_wedgeSumIsoCoprod_hom (X Y : Pointed.{u}) :
    wedgeInl X Y ≫ (wedgeSumIsoCoprod X Y).hom = coprod.inl := wedgeDesc_inl _ _

@[simp, grind =] theorem wedgeInr_comp_wedgeSumIsoCoprod_hom (X Y : Pointed.{u}) :
    wedgeInr X Y ≫ (wedgeSumIsoCoprod X Y).hom = coprod.inr := wedgeDesc_inr _ _

@[simp, grind =] theorem coprod_inl_comp_wedgeSumIsoCoprod_inv (X Y : Pointed.{u}) :
    coprod.inl ≫ (wedgeSumIsoCoprod X Y).inv = wedgeInl X Y := coprod.inl_desc _ _

@[simp, grind =] theorem coprod_inr_comp_wedgeSumIsoCoprod_inv (X Y : Pointed.{u}) :
    coprod.inr ≫ (wedgeSumIsoCoprod X Y).inv = wedgeInr X Y := coprod.inr_desc _ _

/-- Functorial action of `WedgeSum` on pointed morphisms. -/
def wedgeMap {X X' Y Y' : Pointed.{u}} (f : X ⟶ X') (g : Y ⟶ Y') :
    WedgeSum X Y ⟶ WedgeSum X' Y' :=
  wedgeDesc (f ≫ wedgeInl X' Y') (g ≫ wedgeInr X' Y')

@[simp, grind =] theorem wedgeInl_comp_wedgeMap {X X' Y Y' : Pointed.{u}} (f : X ⟶ X')
    (g : Y ⟶ Y') : wedgeInl X Y ≫ wedgeMap f g = f ≫ wedgeInl X' Y' := wedgeDesc_inl _ _

@[simp, grind =] theorem wedgeInr_comp_wedgeMap {X X' Y Y' : Pointed.{u}} (f : X ⟶ X')
    (g : Y ⟶ Y') : wedgeInr X Y ≫ wedgeMap f g = g ≫ wedgeInr X' Y' := wedgeDesc_inr _ _

/-- Because `typeToPointed` is left adjoint to `forget Pointed`, it preserves all colimits. -/
theorem typeToPointed_preservesColimits : PreservesColimitsOfSize.{u, u} typeToPointed.{u} :=
  typeToPointedForgetAdjunction.leftAdjoint_preservesColimits

private def coprodToWedgeFun (α β : Type u) :
    Option (α ⊕ β) → WedgeSum (typeToPointed.obj α) (typeToPointed.obj β)
  | none => (WedgeSum (typeToPointed.obj α) (typeToPointed.obj β)).point
  | some (Sum.inl a) => (wedgeInl (typeToPointed.obj α) (typeToPointed.obj β)).toFun (some a)
  | some (Sum.inr b) => (wedgeInr (typeToPointed.obj α) (typeToPointed.obj β)).toFun (some b)

/-- Canonical isomorphism `typeToPointed.obj (α ⊕ β) ≅ WedgeSum (typeToPointed.obj α)
(typeToPointed.obj β)`. -/
def typeToPointedCoprodIso (α β : Type u) :
    typeToPointed.obj (α ⊕ β) ≅ WedgeSum (typeToPointed.obj α) (typeToPointed.obj β) where
  hom := { toFun := coprodToWedgeFun α β, map_point := rfl }
  inv := wedgeDesc (typeToPointed.map (↾(Sum.inl : α → α ⊕ β)))
    (typeToPointed.map (↾(Sum.inr : β → α ⊕ β)))
  hom_inv_id := by
    apply Pointed.Hom.ext; funext (o : Option (α ⊕ β))
    rcases o with _ | (a | b)
    · rfl
    · exact wedgeDesc_apply_inl (typeToPointed.map (↾(Sum.inl : α → α ⊕ β)))
        (typeToPointed.map (↾(Sum.inr : β → α ⊕ β))) (some a : typeToPointed.obj α)
    · exact wedgeDesc_apply_inr (typeToPointed.map (↾(Sum.inl : α → α ⊕ β)))
        (typeToPointed.map (↾(Sum.inr : β → α ⊕ β))) (some b : typeToPointed.obj β)
  inv_hom_id := by
    apply wedgeSum_hom_ext <;> apply Pointed.Hom.ext
    · funext (o : Option α)
      have hc := congrArg (coprodToWedgeFun α β)
        (wedgeDesc_apply_inl (typeToPointed.map (↾(Sum.inl : α → α ⊕ β)))
          (typeToPointed.map (↾(Sum.inr : β → α ⊕ β))) (o : typeToPointed.obj α))
      cases o with
      | none => exact hc.trans (wedgeInl_point (typeToPointed.obj α) (typeToPointed.obj β)).symm
      | some _ => exact hc
    · funext (o : Option β)
      have hc := congrArg (coprodToWedgeFun α β)
        (wedgeDesc_apply_inr (typeToPointed.map (↾(Sum.inl : α → α ⊕ β)))
          (typeToPointed.map (↾(Sum.inr : β → α ⊕ β))) (o : typeToPointed.obj β))
      cases o with
      | none => exact hc.trans (wedgeInr_point (typeToPointed.obj α) (typeToPointed.obj β)).symm
      | some _ => exact hc

@[simp, grind =] theorem typeToPointedCoprodIso_hom_none (α β : Type u) :
    (typeToPointedCoprodIso α β).hom.toFun (none : Option (α ⊕ β)) =
      (WedgeSum (typeToPointed.obj α) (typeToPointed.obj β)).point := (rfl)

@[simp, grind =] theorem typeToPointedCoprodIso_hom_some_inl (α β : Type u) (a : α) :
    (typeToPointedCoprodIso α β).hom.toFun (some (Sum.inl a)) =
      (wedgeInl (typeToPointed.obj α) (typeToPointed.obj β)).toFun (some a) := (rfl)

@[simp, grind =] theorem typeToPointedCoprodIso_hom_some_inr (α β : Type u) (b : β) :
    (typeToPointedCoprodIso α β).hom.toFun (some (Sum.inr b)) =
      (wedgeInr (typeToPointed.obj α) (typeToPointed.obj β)).toFun (some b) := (rfl)

@[simp, grind =] theorem typeToPointedCoprodIso_inv_inl (α β : Type u) :
    wedgeInl (typeToPointed.obj α) (typeToPointed.obj β) ≫ (typeToPointedCoprodIso α β).inv =
      typeToPointed.map (↾(Sum.inl : α → α ⊕ β)) := wedgeDesc_inl _ _

@[simp, grind =] theorem typeToPointedCoprodIso_inv_inr (α β : Type u) :
    wedgeInr (typeToPointed.obj α) (typeToPointed.obj β) ≫ (typeToPointedCoprodIso α β).inv =
      typeToPointed.map (↾(Sum.inr : β → α ⊕ β)) := wedgeDesc_inr _ _

/-! ### 2. Smash Tensor Unit, Strong Symmetric Monoidality of `typeToPointed`,
  and `Option`-Algebras -/

/-- Canonical isomorphism `𝟙_ Pointed.{0} ≅ Pointed.of (false : Bool)`. -/
def smashUnitIsoBool : 𝟙_ Pointed.{0} ≅ Pointed.of (false : Bool) :=
  Pointed.Iso.mk
    { toFun := fun | none => false | some _ => true
      invFun := fun | false => none | true => some PUnit.unit
      left_inv o := by cases o with | none => rfl | some u => cases u; rfl
      right_inv b := by cases b <;> rfl } rfl

@[simp, grind =] theorem smashUnitIsoBool_hom_none : smashUnitIsoBool.hom.toFun none = false :=
  (rfl)

@[simp, grind =]
theorem smashUnitIsoBool_hom_some (u : PUnit.{1}) : smashUnitIsoBool.hom.toFun (some u) = true :=
  (rfl)

@[simp, grind =] theorem smashUnitIsoBool_inv_false : smashUnitIsoBool.inv.toFun false = none :=
  (rfl)

@[simp, grind =]
theorem smashUnitIsoBool_inv_true : smashUnitIsoBool.inv.toFun true = some PUnit.unit := (rfl)

private def optionProdToSmashFun (α β : Type u) :
    typeToPointed.obj (α × β) → ↥(typeToPointed.obj α ⊗ typeToPointed.obj β)
  | (none : Option (α × β)) => (typeToPointed.obj α ⊗ typeToPointed.obj β).point
  | (some (a, b) : Option (α × β)) =>
      Pointed.smash.mk (X := typeToPointed.obj α) (Y := typeToPointed.obj β) (some a) (some b)

private def smashToOptionProdFun (α β : Type u) :
    typeToPointed.obj α → typeToPointed.obj β → typeToPointed.obj (α × β)
  | (some a : Option α), (some b : Option β) => (some (a, b) : Option (α × β))
  | _, _ => (none : Option (α × β))

private theorem smashToOptionProdFun_left {α β : Type u} (o : typeToPointed.obj β) :
    smashToOptionProdFun α β (typeToPointed.obj α).point o = (typeToPointed.obj (α × β)).point :=
  rfl

private theorem smashToOptionProdFun_right {α β : Type u} (o : typeToPointed.obj α) :
    smashToOptionProdFun α β o (typeToPointed.obj β).point = (typeToPointed.obj (α × β)).point := by
  cases (o : Option α) <;> rfl

/-- Strong monoidal comparison
`typeToPointed.obj α ⊗ typeToPointed.obj β ≅ typeToPointed.obj (α × β)`. -/
def typeToPointedSmashIsoProd (α β : Type u) :
    typeToPointed.obj α ⊗ typeToPointed.obj β ≅ typeToPointed.obj (α × β) where
  hom := Pointed.smash.lift (smashToOptionProdFun α β)
    (smashToOptionProdFun_left (α := α) (β := β))
    (smashToOptionProdFun_right (α := α) (β := β))
  inv := { toFun := optionProdToSmashFun α β, map_point := rfl }
  hom_inv_id := by
    apply Pointed.tensor_ext; intro (x : Option α) (y : Option β)
    have hl : (Pointed.smash.lift (smashToOptionProdFun α β)
        (smashToOptionProdFun_left (α := α) (β := β))
        (smashToOptionProdFun_right (α := α) (β := β))).toFun
        (Pointed.smash.mk (X := typeToPointed.obj α) (Y := typeToPointed.obj β) x y) =
        smashToOptionProdFun α β x y :=
      Pointed.smash.lift_mk (smashToOptionProdFun α β) _ _ x y
    change optionProdToSmashFun α β ((Pointed.smash.lift (smashToOptionProdFun α β) _ _).toFun
      (Pointed.smash.mk (X := typeToPointed.obj α) (Y := typeToPointed.obj β) x y)) =
      Pointed.smash.mk (X := typeToPointed.obj α) (Y := typeToPointed.obj β) x y
    rw [hl]
    rcases x with _ | a <;> rcases y with _ | b
    · exact (Pointed.smash.mk_point_left _).symm
    · exact (Pointed.smash.mk_point_left _).symm
    · exact (Pointed.smash.mk_point_right _).symm
    · rfl
  inv_hom_id := by
    apply Pointed.Hom.ext; funext (p : Option (α × β))
    rcases p with _ | ⟨a, b⟩
    · exact (Pointed.smash.lift (smashToOptionProdFun α β)
        (smashToOptionProdFun_left (α := α) (β := β))
        (smashToOptionProdFun_right (α := α) (β := β))).map_point
    · exact Pointed.smash.lift_mk (smashToOptionProdFun α β) _ _ (some a) (some b)

/-- Strong symmetric monoidal comparison
`typeToPointed.obj (α × β) ≅ typeToPointed.obj α ⊗ typeToPointed.obj β`. -/
def typeToPointedProdIso (α β : Type u) :
    typeToPointed.obj (α × β) ≅ typeToPointed.obj α ⊗ typeToPointed.obj β :=
  (typeToPointedSmashIsoProd α β).symm

@[simp, grind =]
theorem typeToPointedProdIso_hom_none (α β : Type u) :
    (typeToPointedProdIso α β).hom.toFun (none : Option (α × β)) =
      (typeToPointed.obj α ⊗ typeToPointed.obj β).point := (rfl)

@[simp, grind =]
theorem typeToPointedProdIso_hom_some (α β : Type u) (a : α) (b : β) :
    (typeToPointedProdIso α β).hom.toFun (some (a, b)) =
      Pointed.smash.mk (X := typeToPointed.obj α) (Y := typeToPointed.obj β)
        (some a) (some b) := (rfl)

private theorem typeToPointedProdIso_inv_mk (α β : Type u) (x : typeToPointed.obj α)
    (y : typeToPointed.obj β) :
    (typeToPointedProdIso α β).inv.toFun (Pointed.smash.mk x y) =
      smashToOptionProdFun α β x y :=
  Pointed.smash.lift_mk (smashToOptionProdFun α β) _ _ x y

@[simp, grind =]
theorem typeToPointedProdIso_inv_mk_some (α β : Type u) (a : α) (b : β) :
    (typeToPointedProdIso α β).inv.toFun
        (Pointed.smash.mk (X := typeToPointed.obj α) (Y := typeToPointed.obj β)
          (some a) (some b)) = (some (a, b) : Option (α × β)) :=
  typeToPointedProdIso_inv_mk α β (some a) (some b)

@[simp, grind =]
theorem typeToPointedProdIso_inv_mk_none_left (α β : Type u) (y : Option β) :
    (typeToPointedProdIso α β).inv.toFun
        (Pointed.smash.mk (X := typeToPointed.obj α) (Y := typeToPointed.obj β) none y) =
      (none : Option (α × β)) :=
  typeToPointedProdIso_inv_mk α β none y

@[simp, grind =]
theorem typeToPointedProdIso_inv_mk_none_right (α β : Type u) (x : Option α) :
    (typeToPointedProdIso α β).inv.toFun
        (Pointed.smash.mk (X := typeToPointed.obj α) (Y := typeToPointed.obj β) x none) =
      (none : Option (α × β)) := by
  rw [typeToPointedProdIso_inv_mk α β x none]
  cases (x : Option α) <;> rfl

private lemma typeToPointedSmashIsoProd_hom_mk {α β : Type u}
    (x : typeToPointed.obj α) (y : typeToPointed.obj β) :
    (typeToPointedSmashIsoProd α β).hom.toFun (Pointed.smash.mk x y) =
      smashToOptionProdFun α β x y :=
  Pointed.smash.lift_mk (smashToOptionProdFun α β) _ _ x y

/-- Core strong monoidal structure on `typeToPointed : Type u ⥤ Pointed.{u}` with respect to
`(Type u, ×, PUnit)` and `(Pointed.{u}, ∧, Option PUnit)`. -/
noncomputable def typeToPointedCoreMonoidal : typeToPointed.{u}.CoreMonoidal where
  εIso := Iso.refl (𝟙_ Pointed.{u})
  μIso α β := typeToPointedSmashIsoProd α β
  μIso_hom_natural_left {α β} f γ := by
    apply Pointed.tensor_ext; intro x y
    rw [Pointed.Hom.comp_toFun', Function.comp_apply, Pointed.whiskerRight_mk,
      Pointed.Hom.comp_toFun', Function.comp_apply,
      typeToPointedSmashIsoProd_hom_mk, typeToPointedSmashIsoProd_hom_mk]
    rcases (x : Option α) with _ | a <;> rcases (y : Option γ) with _ | c <;> rfl
  μIso_hom_natural_right α {β γ} g := by
    apply Pointed.tensor_ext; intro x y
    rw [Pointed.Hom.comp_toFun', Function.comp_apply, Pointed.whiskerLeft_mk,
      Pointed.Hom.comp_toFun', Function.comp_apply,
      typeToPointedSmashIsoProd_hom_mk, typeToPointedSmashIsoProd_hom_mk]
    cases x <;> cases y <;> rfl
  associativity α β γ := by
    apply Pointed.tensor_ext₃'; intro x y z
    simp only [Pointed.Hom.comp_toFun', Function.comp_apply, Pointed.whiskerRight_mk,
      Pointed.whiskerLeft_mk, Pointed.associator_hom_mk, typeToPointedSmashIsoProd_hom_mk]
    cases x <;> cases y <;> cases z <;> rfl
  left_unitality α := by
    apply Pointed.tensor_ext; intro o x
    rw [Pointed.Hom.comp_toFun', Function.comp_apply, Pointed.leftUnitor_hom_mk,
      Pointed.Hom.comp_toFun', Function.comp_apply, Pointed.whiskerRight_mk,
      Iso.refl_hom, Pointed.Hom.id_toFun', id_eq]
    let o' : (typeToPointed.obj (𝟙_ (Type u))).X := o
    change Option.elim o' (typeToPointed.obj α).point (fun _ ↦ x) =
      (typeToPointed.map (λ_ α).hom).toFun
        ((typeToPointedSmashIsoProd (𝟙_ (Type u)) α).hom.toFun (Pointed.smash.mk o' x))
    rw [typeToPointedSmashIsoProd_hom_mk]
    cases o' with | none => cases x <;> rfl | some u => cases u; cases x <;> rfl
  right_unitality α := by
    apply Pointed.tensor_ext; intro x o
    rw [Pointed.Hom.comp_toFun', Function.comp_apply, Pointed.rightUnitor_hom_mk,
      Pointed.Hom.comp_toFun', Function.comp_apply, Pointed.whiskerLeft_mk,
      Iso.refl_hom, Pointed.Hom.id_toFun', id_eq]
    let o' : (typeToPointed.obj (𝟙_ (Type u))).X := o
    change Option.elim o' (typeToPointed.obj α).point (fun _ ↦ x) =
      (typeToPointed.map (ρ_ α).hom).toFun
        ((typeToPointedSmashIsoProd α (𝟙_ (Type u))).hom.toFun (Pointed.smash.mk x o'))
    rw [typeToPointedSmashIsoProd_hom_mk]
    cases o' with | none => cases x <;> rfl | some u => cases u; cases x <;> rfl

/-- Explicit `Functor.Monoidal` structure on `typeToPointed.{u}` (`scoped instance`). -/
@[implicit_reducible]
noncomputable scoped instance typeToPointedMonoidal : typeToPointed.{u}.Monoidal :=
  typeToPointedCoreMonoidal.toMonoidal

/-- Explicit `Functor.Braided` structure on `typeToPointed.{u}` (`scoped instance`). -/
@[implicit_reducible]
noncomputable scoped instance typeToPointedBraided : typeToPointed.{u}.Braided where
  toMonoidal := typeToPointedMonoidal
  braided α β := by
    apply Pointed.tensor_ext; intro x y
    rw [Pointed.Hom.comp_toFun', Function.comp_apply, Pointed.Hom.comp_toFun',
      Function.comp_apply, Pointed.braiding_hom_mk]
    change (typeToPointed.map (β_ α β).hom).toFun
        ((typeToPointedSmashIsoProd α β).hom.toFun (Pointed.smash.mk x y)) =
      (typeToPointedSmashIsoProd β α).hom.toFun (Pointed.smash.mk y x)
    rw [typeToPointedSmashIsoProd_hom_mk, typeToPointedSmashIsoProd_hom_mk]
    rcases (x : Option α) with _ | a <;> rcases (y : Option β) with _ | b <;> rfl

@[simp, grind =] theorem typeToPointed_ε :
    Functor.LaxMonoidal.ε typeToPointed.{u} = 𝟙 (𝟙_ Pointed.{u}) := (rfl)

@[simp, grind =] theorem typeToPointed_η :
    Functor.OplaxMonoidal.η typeToPointed.{u} = 𝟙 (𝟙_ Pointed.{u}) := (rfl)

@[simp, grind =] theorem typeToPointed_μ (α β : Type u) :
    Functor.LaxMonoidal.μ typeToPointed.{u} α β = (typeToPointedProdIso α β).inv := (rfl)

@[simp, grind =] theorem typeToPointed_δ (α β : Type u) :
    Functor.OplaxMonoidal.δ typeToPointed.{u} α β = (typeToPointedProdIso α β).hom := (rfl)

@[simp, grind =]
theorem typeToPointed_map_associator (α β γ : Type u) :
    (typeToPointedProdIso α β).inv ▷ typeToPointed.obj γ ≫
        (typeToPointedProdIso (α × β) γ).inv ≫ typeToPointed.map (α_ α β γ).hom =
      (α_ (typeToPointed.obj α) (typeToPointed.obj β) (typeToPointed.obj γ)).hom ≫
        typeToPointed.obj α ◁ (typeToPointedProdIso β γ).inv ≫
          (typeToPointedProdIso α (β × γ)).inv :=
  typeToPointedCoreMonoidal.associativity α β γ

@[simp, grind =]
theorem typeToPointed_map_braiding (α β : Type u) :
    (typeToPointedProdIso α β).inv ≫ typeToPointed.map (β_ α β).hom =
      (β_ (typeToPointed.obj α) (typeToPointed.obj β)).hom ≫
        (typeToPointedProdIso β α).inv :=
  typeToPointedBraided.braided α β

/-! ### 3. Eilenberg--Moore Algebras of `ofTypeMonad Option` and Equivalence with `Pointed` -/

/-- Functor sending `X : Pointed.{u}` to the Eilenberg--Moore `ofTypeMonad Option`-algebra
`(X, none ↦ X.point, some x ↦ x)`. -/
@[expose] def pointedToOptionAlgebra : Pointed.{u} ⥤ (ofTypeMonad Option.{u}).Algebra where
  obj X :=
    { A := X
      a := ↾fun o : Option X ↦ o.elim X.point id
      unit := by apply TypeCat.Hom.ext; apply TypeCat.Fun.ext; funext x; rfl
      assoc := by
        apply TypeCat.Hom.ext; apply TypeCat.Fun.ext; funext o
        rcases o with _ | (_ | x) <;> rfl }
  map f :=
    { f := ↾f.toFun
      h := by
        apply TypeCat.Hom.ext; apply TypeCat.Fun.ext; funext o
        rcases o with _ | x; exacts [f.map_point.symm, rfl] }
  map_id _ := by apply Monad.Algebra.Hom.ext; rfl
  map_comp _ _ := by apply Monad.Algebra.Hom.ext; rfl

@[simp, grind =]
theorem pointedToOptionAlgebra_obj_A (X : Pointed.{u}) :
    (pointedToOptionAlgebra.obj X).A = X := rfl

@[grind =]
theorem pointedToOptionAlgebra_obj_a_none (X : Pointed.{u}) :
    (pointedToOptionAlgebra.obj X).a none = X.point := rfl

@[grind =]
theorem pointedToOptionAlgebra_obj_a_some (X : Pointed.{u}) (x : X) :
    (pointedToOptionAlgebra.obj X).a (some x) = x := rfl

@[grind =]
theorem pointedToOptionAlgebra_map_f {X Y : Pointed.{u}} (f : X ⟶ Y) (x : X) :
    (pointedToOptionAlgebra.map f).f x = f.toFun x := rfl

private theorem optionAlgebra_unit_some {M : (ofTypeMonad Option.{u}).Algebra} (x : M.A) :
    M.a (some x) = x :=
  congrArg (fun φ : M.A ⟶ M.A ↦ φ x) M.unit

/-- Functor sending an Eilenberg--Moore `ofTypeMonad Option`-algebra `M` to `(M.A, M.a none)`. -/
@[expose] def optionAlgebraToPointed : (ofTypeMonad Option.{u}).Algebra ⥤ Pointed.{u} where
  obj M := Pointed.of (M.a none)
  map {M N} f := { toFun := f.f, map_point :=
    (congrArg (fun φ : Option M.A ⟶ N.A ↦ φ none) f.h).symm }
  map_id _ := rfl
  map_comp _ _ := rfl

@[simp, grind =]
theorem optionAlgebraToPointed_obj (M : (ofTypeMonad Option.{u}).Algebra) :
    optionAlgebraToPointed.obj M = Pointed.of (M.a none) := rfl

@[simp, grind =]
theorem optionAlgebraToPointed_map {M N : (ofTypeMonad Option.{u}).Algebra}
    (f : M ⟶ N) (x : M.A) : (optionAlgebraToPointed.map f).toFun x = f.f x := rfl

/-- Canonical categorical equivalence `(ofTypeMonad Option.{u}).Algebra ≌ Pointed.{u}`. -/
def optionAlgebraEquivPointed : (ofTypeMonad Option.{u}).Algebra ≌ Pointed.{u} where
  functor := optionAlgebraToPointed
  inverse := pointedToOptionAlgebra
  unitIso :=
    NatIso.ofComponents
      (fun M ↦ Monad.Algebra.isoMk (Iso.refl M.A) <| by
        apply TypeCat.Hom.ext; apply TypeCat.Fun.ext; funext o
        rcases o with _ | x; exacts [rfl, (optionAlgebra_unit_some x).symm])
      (fun _ ↦ by apply Monad.Algebra.Hom.ext; rfl)
  counitIso := NatIso.ofComponents (fun X ↦ Iso.refl X) (fun _ ↦ rfl)
  functor_unitIso_comp _ := by apply Pointed.Hom.ext; rfl

@[simp, grind =] theorem optionAlgebraEquivPointed_functor :
    optionAlgebraEquivPointed.{u}.functor = optionAlgebraToPointed := (rfl)

@[simp, grind =] theorem optionAlgebraEquivPointed_inverse :
    optionAlgebraEquivPointed.{u}.inverse = pointedToOptionAlgebra := (rfl)

/-- Summary theorem uniting wedge coproducts, symmetric monoidality of `Pointed`, strong monoidal
compatibility of `typeToPointed`, and the Eilenberg--Moore equivalence for `Option`. -/
theorem optionPointed_wedgeCoproduct_smashMonoidal :
    (∀ X Y : Pointed.{u},
      Nonempty (IsColimit (wedgeCofan X Y)) ∧ Nonempty (WedgeSum X Y ≅ X ⨿ Y)) ∧
    Nonempty (𝟙_ Pointed.{0} ≅ Pointed.of (false : Bool)) ∧
    (∀ α β : Type u,
      Nonempty (typeToPointed.obj (α ⊕ β) ≅
        WedgeSum (typeToPointed.obj α) (typeToPointed.obj β)) ∧
      Nonempty (typeToPointed.obj (α × β) ≅ typeToPointed.obj α ⊗ typeToPointed.obj β)) ∧
    (∀ X Y _Z : Pointed.{u},
      (α_ X Y _Z).hom ≫ (α_ X Y _Z).inv = 𝟙 ((X ⊗ Y) ⊗ _Z) ∧
      (λ_ X).hom ≫ (λ_ X).inv = 𝟙 (𝟙_ Pointed.{u} ⊗ X) ∧
      (ρ_ X).hom ≫ (ρ_ X).inv = 𝟙 (X ⊗ 𝟙_ Pointed.{u}) ∧
      (β_ X Y).hom ≫ (β_ Y X).hom = 𝟙 (X ⊗ Y)) ∧
    Nonempty ((ofTypeMonad Option.{u}).Algebra ≌ Pointed.{u}) :=
  ⟨fun X Y ↦ ⟨⟨isColimitWedgeCofan X Y⟩, ⟨wedgeSumIsoCoprod X Y⟩⟩,
    ⟨smashUnitIsoBool⟩,
    fun α β ↦ ⟨⟨typeToPointedCoprodIso α β⟩, ⟨typeToPointedProdIso α β⟩⟩,
    fun X Y _Z ↦ ⟨Iso.hom_inv_id _, Iso.hom_inv_id _, Iso.hom_inv_id _,
      SymmetricCategory.symmetry X Y⟩,
    ⟨optionAlgebraEquivPointed⟩⟩

end WedgeAndMonoidal

section ClosedDistributivity

/-! ### 4. Distributivity of Smash Product over Wedge Sum and Closed Adjunction Coherence -/

private def smashLeftDistribHomFun (X Y Z : Pointed.{u}) (x : X) (w : WedgeSum Y Z) :
    WedgeSum (X ⊗ Y) (X ⊗ Z) :=
  (wedgeDesc
    { toFun y := (wedgeInl (X ⊗ Y) (X ⊗ Z)).toFun (Pointed.smash.mk x y)
      map_point := by rw [Pointed.smash.mk_point_right, ← Pointed.tensorObj_point, wedgeInl_point] }
    { toFun z := (wedgeInr (X ⊗ Y) (X ⊗ Z)).toFun (Pointed.smash.mk x z)
      map_point := by
        rw [Pointed.smash.mk_point_right, ← Pointed.tensorObj_point, wedgeInr_point] }).toFun w

private lemma smashLeftDistribHomFun_left (X Y Z : Pointed.{u}) (w : WedgeSum Y Z) :
    smashLeftDistribHomFun X Y Z X.point w = (WedgeSum (X ⊗ Y) (X ⊗ Z)).point := by
  induction w using wedgeSum_ind with
  | hl y =>
    simp only [smashLeftDistribHomFun, wedgeDesc_apply_inl]
    rw [Pointed.smash.mk_point_left, ← Pointed.tensorObj_point, wedgeInl_point]
  | hr z =>
    simp only [smashLeftDistribHomFun, wedgeDesc_apply_inr]
    rw [Pointed.smash.mk_point_left, ← Pointed.tensorObj_point, wedgeInr_point]

private lemma smashLeftDistribHomFun_right (X Y Z : Pointed.{u}) (x : X) :
    smashLeftDistribHomFun X Y Z x (WedgeSum Y Z).point =
      (WedgeSum (X ⊗ Y) (X ⊗ Z)).point := by
  rw [← wedgeInl_point Y Z]; simp only [smashLeftDistribHomFun, wedgeDesc_apply_inl]
  rw [Pointed.smash.mk_point_right, ← Pointed.tensorObj_point, wedgeInl_point]

/-- Explicit left distributivity isomorphism `X ⊗ WedgeSum Y Z ≅ WedgeSum (X ⊗ Y) (X ⊗ Z)`. -/
def smashLeftDistribWedge (X Y Z : Pointed.{u}) :
    X ⊗ WedgeSum Y Z ≅ WedgeSum (X ⊗ Y) (X ⊗ Z) where
  hom := Pointed.smash.lift (smashLeftDistribHomFun X Y Z)
    (smashLeftDistribHomFun_left X Y Z) (smashLeftDistribHomFun_right X Y Z)
  inv := wedgeDesc (X ◁ wedgeInl Y Z) (X ◁ wedgeInr Y Z)
  hom_inv_id := by
    apply Pointed.tensor_ext; intro x w
    induction w using wedgeSum_ind with
    | hl y =>
      erw [Pointed.Hom.comp_toFun', Function.comp_apply, Pointed.smash.lift_mk]
      simp only [smashLeftDistribHomFun, wedgeDesc_apply_inl, Pointed.whiskerLeft_mk]; rfl
    | hr z =>
      erw [Pointed.Hom.comp_toFun', Function.comp_apply, Pointed.smash.lift_mk]
      simp only [smashLeftDistribHomFun, wedgeDesc_apply_inr, Pointed.whiskerLeft_mk]; rfl
  inv_hom_id := by
    apply wedgeSum_hom_ext <;> apply Pointed.tensor_ext
    · intro x y
      have h1 := congrArg (fun φ : X ⊗ Y ⟶ X ⊗ WedgeSum Y Z ↦ φ.toFun (Pointed.smash.mk x y))
        (wedgeDesc_inl (X ◁ wedgeInl Y Z) (X ◁ wedgeInr Y Z))
      simp only [Pointed.Hom.comp_toFun', Function.comp_apply, Pointed.whiskerLeft_mk] at h1 ⊢
      change (Pointed.smash.lift (smashLeftDistribHomFun X Y Z) _ _).toFun
          ((wedgeDesc (X ◁ wedgeInl Y Z) (X ◁ wedgeInr Y Z)).toFun
            ((wedgeInl (X ⊗ Y) (X ⊗ Z)).toFun (Pointed.smash.mk x y))) = _
      rw [h1, Pointed.smash.lift_mk]; rfl
    · intro x z
      have h2 := congrArg (fun φ : X ⊗ Z ⟶ X ⊗ WedgeSum Y Z ↦ φ.toFun (Pointed.smash.mk x z))
        (wedgeDesc_inr (X ◁ wedgeInl Y Z) (X ◁ wedgeInr Y Z))
      simp only [Pointed.Hom.comp_toFun', Function.comp_apply, Pointed.whiskerLeft_mk] at h2 ⊢
      change (Pointed.smash.lift (smashLeftDistribHomFun X Y Z) _ _).toFun
          ((wedgeDesc (X ◁ wedgeInl Y Z) (X ◁ wedgeInr Y Z)).toFun
            ((wedgeInr (X ⊗ Y) (X ⊗ Z)).toFun (Pointed.smash.mk x z))) = _
      rw [h2, Pointed.smash.lift_mk]; rfl

@[simp, grind =] theorem smashLeftDistribWedge_hom_mk_inl (X Y Z : Pointed.{u}) (x : X) (y : Y) :
    (smashLeftDistribWedge X Y Z).hom.toFun (Pointed.smash.mk x ((wedgeInl Y Z).toFun y)) =
      (wedgeInl (X ⊗ Y) (X ⊗ Z)).toFun (Pointed.smash.mk x y) :=
  (Pointed.smash.lift_mk (smashLeftDistribHomFun X Y Z) _ _ x ((wedgeInl Y Z).toFun y)).trans rfl

@[simp, grind =] theorem smashLeftDistribWedge_hom_mk_inr (X Y Z : Pointed.{u}) (x : X) (z : Z) :
    (smashLeftDistribWedge X Y Z).hom.toFun (Pointed.smash.mk x ((wedgeInr Y Z).toFun z)) =
      (wedgeInr (X ⊗ Y) (X ⊗ Z)).toFun (Pointed.smash.mk x z) :=
  (Pointed.smash.lift_mk (smashLeftDistribHomFun X Y Z) _ _ x ((wedgeInr Y Z).toFun z)).trans rfl

@[simp, grind =] theorem smashLeftDistribWedge_inv_inl (X Y Z : Pointed.{u}) :
    wedgeInl (X ⊗ Y) (X ⊗ Z) ≫ (smashLeftDistribWedge X Y Z).inv = X ◁ wedgeInl Y Z :=
  wedgeDesc_inl _ _

@[simp, grind =] theorem smashLeftDistribWedge_inv_inr (X Y Z : Pointed.{u}) :
    wedgeInr (X ⊗ Y) (X ⊗ Z) ≫ (smashLeftDistribWedge X Y Z).inv = X ◁ wedgeInr Y Z :=
  wedgeDesc_inr _ _

@[simp, grind =] theorem smashLeftDistribWedge_inv_inl_mk (X Y Z : Pointed.{u}) (x : X) (y : Y) :
    (smashLeftDistribWedge X Y Z).inv.toFun
        ((wedgeInl (X ⊗ Y) (X ⊗ Z)).toFun (Pointed.smash.mk x y)) =
      Pointed.smash.mk x ((wedgeInl Y Z).toFun y) := by
  have h := congrArg (fun φ : X ⊗ Y ⟶ X ⊗ WedgeSum Y Z ↦ φ.toFun (Pointed.smash.mk x y))
    (smashLeftDistribWedge_inv_inl X Y Z)
  simpa only [Pointed.Hom.comp_toFun', Function.comp_apply, Pointed.whiskerLeft_mk] using h

@[simp, grind =] theorem smashLeftDistribWedge_inv_inr_mk (X Y Z : Pointed.{u}) (x : X) (z : Z) :
    (smashLeftDistribWedge X Y Z).inv.toFun
        ((wedgeInr (X ⊗ Y) (X ⊗ Z)).toFun (Pointed.smash.mk x z)) =
      Pointed.smash.mk x ((wedgeInr Y Z).toFun z) := by
  have h := congrArg (fun φ : X ⊗ Z ⟶ X ⊗ WedgeSum Y Z ↦ φ.toFun (Pointed.smash.mk x z))
    (smashLeftDistribWedge_inv_inr X Y Z)
  simpa only [Pointed.Hom.comp_toFun', Function.comp_apply, Pointed.whiskerLeft_mk] using h

private def smashRightDistribHomFun (X Y Z : Pointed.{u}) (w : WedgeSum X Y) (z : Z) :
    WedgeSum (X ⊗ Z) (Y ⊗ Z) :=
  (wedgeDesc
    { toFun x := (wedgeInl (X ⊗ Z) (Y ⊗ Z)).toFun (Pointed.smash.mk x z)
      map_point := by rw [Pointed.smash.mk_point_left, ← Pointed.tensorObj_point, wedgeInl_point] }
    { toFun y := (wedgeInr (X ⊗ Z) (Y ⊗ Z)).toFun (Pointed.smash.mk y z)
      map_point := by
        rw [Pointed.smash.mk_point_left, ← Pointed.tensorObj_point, wedgeInr_point] }).toFun w

private lemma smashRightDistribHomFun_left (X Y Z : Pointed.{u}) (z : Z) :
    smashRightDistribHomFun X Y Z (WedgeSum X Y).point z =
      (WedgeSum (X ⊗ Z) (Y ⊗ Z)).point := by
  rw [← wedgeInl_point X Y]; simp only [smashRightDistribHomFun, wedgeDesc_apply_inl]
  rw [Pointed.smash.mk_point_left, ← Pointed.tensorObj_point, wedgeInl_point]

private lemma smashRightDistribHomFun_right (X Y Z : Pointed.{u}) (w : WedgeSum X Y) :
    smashRightDistribHomFun X Y Z w Z.point = (WedgeSum (X ⊗ Z) (Y ⊗ Z)).point := by
  induction w using wedgeSum_ind with
  | hl x =>
    simp only [smashRightDistribHomFun, wedgeDesc_apply_inl]
    rw [Pointed.smash.mk_point_right, ← Pointed.tensorObj_point, wedgeInl_point]
  | hr y =>
    simp only [smashRightDistribHomFun, wedgeDesc_apply_inr]
    rw [Pointed.smash.mk_point_right, ← Pointed.tensorObj_point, wedgeInr_point]

/-- Explicit right distributivity isomorphism `WedgeSum X Y ⊗ Z ≅ WedgeSum (X ⊗ Z) (Y ⊗ Z)`. -/
def smashRightDistribWedge (X Y Z : Pointed.{u}) :
    WedgeSum X Y ⊗ Z ≅ WedgeSum (X ⊗ Z) (Y ⊗ Z) where
  hom := Pointed.smash.lift (smashRightDistribHomFun X Y Z)
    (smashRightDistribHomFun_left X Y Z) (smashRightDistribHomFun_right X Y Z)
  inv := wedgeDesc (wedgeInl X Y ▷ Z) (wedgeInr X Y ▷ Z)
  hom_inv_id := by
    apply Pointed.tensor_ext; intro w z
    induction w using wedgeSum_ind with
    | hl x =>
      erw [Pointed.Hom.comp_toFun', Function.comp_apply, Pointed.smash.lift_mk]
      simp only [smashRightDistribHomFun, wedgeDesc_apply_inl, Pointed.whiskerRight_mk]; rfl
    | hr y =>
      erw [Pointed.Hom.comp_toFun', Function.comp_apply, Pointed.smash.lift_mk]
      simp only [smashRightDistribHomFun, wedgeDesc_apply_inr, Pointed.whiskerRight_mk]; rfl
  inv_hom_id := by
    apply wedgeSum_hom_ext <;> apply Pointed.tensor_ext
    · intro x z
      have h1 := congrArg (fun φ : X ⊗ Z ⟶ WedgeSum X Y ⊗ Z ↦ φ.toFun (Pointed.smash.mk x z))
        (wedgeDesc_inl (wedgeInl X Y ▷ Z) (wedgeInr X Y ▷ Z))
      simp only [Pointed.Hom.comp_toFun', Function.comp_apply, Pointed.whiskerRight_mk] at h1 ⊢
      change (Pointed.smash.lift (smashRightDistribHomFun X Y Z) _ _).toFun
          ((wedgeDesc (wedgeInl X Y ▷ Z) (wedgeInr X Y ▷ Z)).toFun
            ((wedgeInl (X ⊗ Z) (Y ⊗ Z)).toFun (Pointed.smash.mk x z))) = _
      rw [h1, Pointed.smash.lift_mk]; rfl
    · intro y z
      have h2 := congrArg (fun φ : Y ⊗ Z ⟶ WedgeSum X Y ⊗ Z ↦ φ.toFun (Pointed.smash.mk y z))
        (wedgeDesc_inr (wedgeInl X Y ▷ Z) (wedgeInr X Y ▷ Z))
      simp only [Pointed.Hom.comp_toFun', Function.comp_apply, Pointed.whiskerRight_mk] at h2 ⊢
      change (Pointed.smash.lift (smashRightDistribHomFun X Y Z) _ _).toFun
          ((wedgeDesc (wedgeInl X Y ▷ Z) (wedgeInr X Y ▷ Z)).toFun
            ((wedgeInr (X ⊗ Z) (Y ⊗ Z)).toFun (Pointed.smash.mk y z))) = _
      rw [h2, Pointed.smash.lift_mk]; rfl

@[simp, grind =] theorem smashRightDistribWedge_hom_mk_inl (X Y Z : Pointed.{u}) (x : X) (z : Z) :
    (smashRightDistribWedge X Y Z).hom.toFun (Pointed.smash.mk ((wedgeInl X Y).toFun x) z) =
      (wedgeInl (X ⊗ Z) (Y ⊗ Z)).toFun (Pointed.smash.mk x z) :=
  (Pointed.smash.lift_mk (smashRightDistribHomFun X Y Z) _ _ ((wedgeInl X Y).toFun x) z).trans rfl

@[simp, grind =] theorem smashRightDistribWedge_hom_mk_inr (X Y Z : Pointed.{u}) (y : Y) (z : Z) :
    (smashRightDistribWedge X Y Z).hom.toFun (Pointed.smash.mk ((wedgeInr X Y).toFun y) z) =
      (wedgeInr (X ⊗ Z) (Y ⊗ Z)).toFun (Pointed.smash.mk y z) :=
  (Pointed.smash.lift_mk (smashRightDistribHomFun X Y Z) _ _ ((wedgeInr X Y).toFun y) z).trans rfl

@[simp, grind =] theorem smashRightDistribWedge_inv_inl (X Y Z : Pointed.{u}) :
    wedgeInl (X ⊗ Z) (Y ⊗ Z) ≫ (smashRightDistribWedge X Y Z).inv = wedgeInl X Y ▷ Z :=
  wedgeDesc_inl _ _

@[simp, grind =] theorem smashRightDistribWedge_inv_inr (X Y Z : Pointed.{u}) :
    wedgeInr (X ⊗ Z) (Y ⊗ Z) ≫ (smashRightDistribWedge X Y Z).inv = wedgeInr X Y ▷ Z :=
  wedgeDesc_inr _ _

@[simp, grind =] theorem smashRightDistribWedge_inv_inl_mk (X Y Z : Pointed.{u}) (x : X) (z : Z) :
    (smashRightDistribWedge X Y Z).inv.toFun
        ((wedgeInl (X ⊗ Z) (Y ⊗ Z)).toFun (Pointed.smash.mk x z)) =
      Pointed.smash.mk ((wedgeInl X Y).toFun x) z := by
  have h := congrArg (fun φ : X ⊗ Z ⟶ WedgeSum X Y ⊗ Z ↦ φ.toFun (Pointed.smash.mk x z))
    (smashRightDistribWedge_inv_inl X Y Z)
  simpa only [Pointed.Hom.comp_toFun', Function.comp_apply, Pointed.whiskerRight_mk] using h

@[simp, grind =] theorem smashRightDistribWedge_inv_inr_mk (X Y Z : Pointed.{u}) (y : Y) (z : Z) :
    (smashRightDistribWedge X Y Z).inv.toFun
        ((wedgeInr (X ⊗ Z) (Y ⊗ Z)).toFun (Pointed.smash.mk y z)) =
      Pointed.smash.mk ((wedgeInr X Y).toFun y) z := by
  have h := congrArg (fun φ : Y ⊗ Z ⟶ WedgeSum X Y ⊗ Z ↦ φ.toFun (Pointed.smash.mk y z))
    (smashRightDistribWedge_inv_inr X Y Z)
  simpa only [Pointed.Hom.comp_toFun', Function.comp_apply, Pointed.whiskerRight_mk] using h

/-- Compatibility between `smashRightDistribWedge` and `smashLeftDistribWedge` via braiding. -/
theorem smashRightDistribWedge_eq_braiding (X Y Z : Pointed.{u}) :
    (smashRightDistribWedge X Y Z).inv =
      wedgeMap (β_ X Z).hom (β_ Y Z).hom ≫
        (smashLeftDistribWedge Z X Y).inv ≫ (β_ Z (WedgeSum X Y)).hom := by
  apply wedgeSum_hom_ext <;> apply Pointed.tensor_ext
  · intro x z
    have h1 := congrArg (fun φ : X ⊗ Z ⟶ WedgeSum (Z ⊗ X) (Z ⊗ Y) ↦
      φ.toFun (Pointed.smash.mk x z)) (wedgeInl_comp_wedgeMap (β_ X Z).hom (β_ Y Z).hom)
    simp only [Pointed.Hom.comp_toFun', Function.comp_apply, Pointed.braiding_hom_mk] at h1
    change ((wedgeInl (X ⊗ Z) (Y ⊗ Z) ≫ (smashRightDistribWedge X Y Z).inv).toFun
        (Pointed.smash.mk x z)) =
      (β_ Z (WedgeSum X Y)).hom.toFun ((smashLeftDistribWedge Z X Y).inv.toFun
        ((wedgeMap (β_ X Z).hom (β_ Y Z).hom).toFun
          ((wedgeInl (X ⊗ Z) (Y ⊗ Z)).toFun (Pointed.smash.mk x z))))
    rw [Pointed.Hom.comp_toFun', Function.comp_apply, smashRightDistribWedge_inv_inl_mk, h1,
      smashLeftDistribWedge_inv_inl_mk, Pointed.braiding_hom_mk]
  · intro y z
    have h2 := congrArg (fun φ : Y ⊗ Z ⟶ WedgeSum (Z ⊗ X) (Z ⊗ Y) ↦
      φ.toFun (Pointed.smash.mk y z)) (wedgeInr_comp_wedgeMap (β_ X Z).hom (β_ Y Z).hom)
    simp only [Pointed.Hom.comp_toFun', Function.comp_apply, Pointed.braiding_hom_mk] at h2
    change ((wedgeInr (X ⊗ Z) (Y ⊗ Z) ≫ (smashRightDistribWedge X Y Z).inv).toFun
        (Pointed.smash.mk y z)) =
      (β_ Z (WedgeSum X Y)).hom.toFun ((smashLeftDistribWedge Z X Y).inv.toFun
        ((wedgeMap (β_ X Z).hom (β_ Y Z).hom).toFun
          ((wedgeInr (X ⊗ Z) (Y ⊗ Z)).toFun (Pointed.smash.mk y z))))
    rw [Pointed.Hom.comp_toFun', Function.comp_apply, smashRightDistribWedge_inv_inr_mk, h2,
      smashLeftDistribWedge_inv_inr_mk, Pointed.braiding_hom_mk]

/-- Categorical binary coproduct distributivity `IsMonoidalDistrib Pointed.{u}`. -/
theorem pointedIsMonoidalDistrib : IsMonoidalDistrib Pointed.{u} :=
  inferInstance

theorem smashLeftDistribWedge_comp_wedgeSumIsoCoprod (X Y Z : Pointed.{u}) :
    (smashLeftDistribWedge X Y Z).inv ≫ (X ◁ (wedgeSumIsoCoprod Y Z).hom) =
      (wedgeSumIsoCoprod (X ⊗ Y) (X ⊗ Z)).hom ≫
        (let _ := pointedIsMonoidalDistrib.{u}
        leftDistrib X Y Z).hom := by
  apply wedgeSum_hom_ext
  · rw [← Category.assoc, smashLeftDistribWedge_inv_inl, ← MonoidalCategory.whiskerLeft_comp,
      wedgeInl_comp_wedgeSumIsoCoprod_hom, ← Category.assoc, wedgeInl_comp_wedgeSumIsoCoprod_hom,
      coprod_inl_leftDistrib_hom]
  · rw [← Category.assoc, smashLeftDistribWedge_inv_inr, ← MonoidalCategory.whiskerLeft_comp,
      wedgeInr_comp_wedgeSumIsoCoprod_hom, ← Category.assoc, wedgeInr_comp_wedgeSumIsoCoprod_hom,
      coprod_inr_leftDistrib_hom]

/-- Currying equivalence `(X ⊗ Y ⟶ Z) ≃ (X ⟶ (Pointed.ihom Y).obj Z)`. -/
def smashCurryEquiv (X Y Z : Pointed.{u}) :
    (X ⊗ Y ⟶ Z) ≃ (X ⟶ (Pointed.ihom Y).obj Z) where
  toFun f := Pointed.tensorHomEquiv Y X Z ((β_ Y X).hom ≫ f)
  invFun g := (β_ X Y).hom ≫ (Pointed.tensorHomEquiv Y X Z).symm g
  left_inv f := by apply Pointed.tensor_ext; intro x y; simp
  right_inv g := by apply Pointed.Hom.ext; funext x; apply Pointed.Hom.ext; funext y; simp

@[simp, grind =]
theorem smashCurryEquiv_apply_apply (X Y Z : Pointed.{u}) (f : X ⊗ Y ⟶ Z) (x : X) (y : Y) :
    ((smashCurryEquiv X Y Z f).toFun x).toFun y = f.toFun (Pointed.smash.mk x y) := by
  change ((Pointed.tensorHomEquiv Y X Z ((β_ Y X).hom ≫ f)).toFun x).toFun y = _; simp

@[simp, grind =]
theorem smashCurryEquiv_symm_apply_mk (X Y Z : Pointed.{u})
    (g : X ⟶ (Pointed.ihom Y).obj Z) (x : X) (y : Y) :
    ((smashCurryEquiv X Y Z).symm g).toFun (Pointed.smash.mk x y) = (g.toFun x).toFun y := by
  change ((β_ X Y).hom ≫ (Pointed.tensorHomEquiv Y X Z).symm g).toFun (Pointed.smash.mk x y) = _
  simp

theorem smashCurryEquiv_natural_left {X' X Y Z : Pointed.{u}} (h : X' ⟶ X) (f : X ⊗ Y ⟶ Z) :
    smashCurryEquiv X' Y Z ((h ▷ Y) ≫ f) = h ≫ smashCurryEquiv X Y Z f := by
  apply Pointed.Hom.ext; funext x'; apply Pointed.Hom.ext; funext y; simp

theorem smashCurryEquiv_natural_right {X Y Z Z' : Pointed.{u}} (f : X ⊗ Y ⟶ Z) (k : Z ⟶ Z') :
    smashCurryEquiv X Y Z' (f ≫ k) = smashCurryEquiv X Y Z f ≫ (Pointed.ihom Y).map k := by
  apply Pointed.Hom.ext; funext x; apply Pointed.Hom.ext; funext y
  rw [smashCurryEquiv_apply_apply, Pointed.Hom.comp_toFun', Function.comp_apply,
    Pointed.Hom.comp_toFun', Function.comp_apply]
  have h : (((Pointed.ihom Y).map k).toFun ((smashCurryEquiv X Y Z f).toFun x)).toFun y =
      k.toFun (((smashCurryEquiv X Y Z f).toFun x).toFun y) := by
    rw [← Pointed.ihom_map_def]; exact Pointed.ihom_map_apply_apply k _ y
  rw [h, smashCurryEquiv_apply_apply]

/-- Unit/counit triangle coherence for `(tensorLeft Y) ⊣ ihom Y` and `smashCurryEquiv`. -/
theorem smashProduct_closed_unit_counit_coherence (X Y Z : Pointed.{u}) :
    ((Y ◁ (ihom.coev Y).app X) ≫ (ihom.ev Y).app (Y ⊗ X) = 𝟙 (Y ⊗ X)) ∧
    ((ihom.coev Y).app ((ihom Y).obj Z) ≫ (ihom Y).map ((ihom.ev Y).app Z) =
      𝟙 ((ihom Y).obj Z)) ∧
    (∀ f : X ⊗ Y ⟶ Z,
      (smashCurryEquiv X Y Z f ▷ Y) ≫ (β_ ((Pointed.ihom Y).obj Z) Y).hom ≫
        (ihom.ev Y).app Z = f) ∧
    (∀ g : X ⟶ (Pointed.ihom Y).obj Z,
      smashCurryEquiv X Y Z
        ((g ▷ Y) ≫ (β_ ((Pointed.ihom Y).obj Z) Y).hom ≫ (ihom.ev Y).app Z) = g) := by
  refine ⟨ihom.ev_coev Y X, ihom.coev_ev Y Z, fun f ↦ ?_, fun g ↦ ?_⟩
  · apply Pointed.tensor_ext; intro x y
    erw [Pointed.Hom.comp_toFun', Function.comp_apply, Pointed.Hom.comp_toFun',
      Function.comp_apply, Pointed.whiskerRight_mk, Pointed.braiding_hom_mk]
    have hev : ∀ g : (ihom Y).obj Z,
        ((ihom.ev Y).app Z).toFun (Pointed.smash.mk y g) = g.toFun y :=
      Pointed.ihom_ev_app_mk y
    erw [hev ((smashCurryEquiv X Y Z f).toFun x)]
    exact smashCurryEquiv_apply_apply X Y Z f x y
  · apply Pointed.Hom.ext; funext x; apply Pointed.Hom.ext; funext y
    rw [smashCurryEquiv_apply_apply]
    erw [Pointed.Hom.comp_toFun', Function.comp_apply, Pointed.Hom.comp_toFun',
      Function.comp_apply, Pointed.whiskerRight_mk, Pointed.braiding_hom_mk]
    exact Pointed.ihom_ev_app_mk y (g.toFun x)

/-- Main bundled theorem for Section 2: distributivity of smash over `WedgeSum`, braiding
compatibility, `IsMonoidalDistrib Pointed.{u}`, and closed currying coherence. -/
theorem smashProduct_distributesOver_wedgeSum :
    (∀ X Y Z : Pointed.{u},
      Nonempty (X ⊗ WedgeSum Y Z ≅ WedgeSum (X ⊗ Y) (X ⊗ Z)) ∧
      Nonempty (WedgeSum X Y ⊗ Z ≅ WedgeSum (X ⊗ Z) (Y ⊗ Z)) ∧
      ((smashLeftDistribWedge X Y Z).hom ≫ (smashLeftDistribWedge X Y Z).inv =
        𝟙 (X ⊗ WedgeSum Y Z)) ∧
      ((smashRightDistribWedge X Y Z).hom ≫ (smashRightDistribWedge X Y Z).inv =
        𝟙 (WedgeSum X Y ⊗ Z)) ∧
      ((smashRightDistribWedge X Y Z).inv =
        wedgeMap (β_ X Z).hom (β_ Y Z).hom ≫
          (smashLeftDistribWedge Z X Y).inv ≫ (β_ Z (WedgeSum X Y)).hom)) ∧
    Nonempty (IsMonoidalDistrib Pointed.{u}) ∧
    (∀ X Y Z : Pointed.{u},
      Nonempty ((X ⊗ Y ⟶ Z) ≃ (X ⟶ (Pointed.ihom Y).obj Z)) ∧
      ((Y ◁ (ihom.coev Y).app X) ≫ (ihom.ev Y).app (Y ⊗ X) = 𝟙 (Y ⊗ X)) ∧
      ((ihom.coev Y).app ((ihom Y).obj Z) ≫ (ihom Y).map ((ihom.ev Y).app Z) =
        𝟙 ((ihom Y).obj Z))) :=
  ⟨fun X Y Z ↦ ⟨⟨smashLeftDistribWedge X Y Z⟩, ⟨smashRightDistribWedge X Y Z⟩,
      (smashLeftDistribWedge X Y Z).hom_inv_id, (smashRightDistribWedge X Y Z).hom_inv_id,
      smashRightDistribWedge_eq_braiding X Y Z⟩,
    ⟨pointedIsMonoidalDistrib⟩,
    fun X Y Z ↦ ⟨⟨smashCurryEquiv X Y Z⟩, ihom.ev_coev Y X, ihom.coev_ev Y Z⟩⟩

end ClosedDistributivity

section KleisliAndPartialFun

/-! ### 5. Kleisli Category of `Option`, Pointed Sets, and `PartialFun` -/

/-- Exact bijection `(α → Option β) ≃ (typeToPointed.obj α ⟶ typeToPointed.obj β)`. -/
def optionKleisliHomEquivPointedHom (α β : Type u) :
    (α → Option β) ≃ (typeToPointed.obj α ⟶ typeToPointed.obj β) where
  toFun f := { toFun o := Option.elim o none f, map_point := rfl }
  invFun g a := g.toFun (some a)
  left_inv _ := rfl
  right_inv g := by
    apply Pointed.Hom.ext; funext (o : Option α)
    cases o with | none => exact g.map_point.symm | some a => rfl

@[simp, grind =] theorem optionKleisliHomEquivPointedHom_apply_none {α β : Type u}
    (f : α → Option β) : (optionKleisliHomEquivPointedHom α β f).toFun (none : Option α) = none :=
  (rfl)

@[simp, grind =] theorem optionKleisliHomEquivPointedHom_apply_some {α β : Type u}
    (f : α → Option β) (a : α) :
    (optionKleisliHomEquivPointedHom α β f).toFun (some a) = f a := (rfl)

@[simp, grind =] theorem optionKleisliHomEquivPointedHom_symm_apply {α β : Type u}
    (g : typeToPointed.obj α ⟶ typeToPointed.obj β) (a : α) :
    (optionKleisliHomEquivPointedHom α β).symm g a = g.toFun (some a) := (rfl)

theorem optionKleisliHomEquivPointedHom_pure (α : Type u) :
    optionKleisliHomEquivPointedHom α α (pure : α → Option α) = 𝟙 (typeToPointed.obj α) := by
  apply Pointed.Hom.ext; funext (o : Option α); cases o <;> rfl

theorem optionKleisliHomEquivPointedHom_fish {α β γ : Type u}
    (f : α → Option β) (g : β → Option γ) :
    optionKleisliHomEquivPointedHom α γ (f >=> g) =
      optionKleisliHomEquivPointedHom α β f ≫ optionKleisliHomEquivPointedHom β γ g := by
  apply Pointed.Hom.ext; funext (o : Option α)
  cases o with
  | none => rfl
  | some a =>
    change (f a).bind g = Option.elim (f a) none g; cases f a <;> rfl

/-- Canonical functor from `KleisliCat Option.{u}` to `Pointed.{u}`. -/
@[expose] def optionKleisliToPointed : KleisliCat Option.{u} ⥤ Pointed.{u} where
  obj α := typeToPointed.obj α
  map {α β} f := optionKleisliHomEquivPointedHom α β f
  map_id α := optionKleisliHomEquivPointedHom_pure α
  map_comp f g := optionKleisliHomEquivPointedHom_fish f g

@[simp, grind =] theorem optionKleisliToPointed_obj (α : KleisliCat Option.{u}) :
    optionKleisliToPointed.obj α = typeToPointed.obj α := rfl

@[simp, grind =] theorem optionKleisliToPointed_map {α β : KleisliCat Option.{u}} (f : α ⟶ β) :
    optionKleisliToPointed.map f = optionKleisliHomEquivPointedHom α β f := rfl

/-- `optionKleisliToPointed` is fully faithful via `optionKleisliHomEquivPointedHom`. -/
def optionKleisliToPointedFullyFaithful : optionKleisliToPointed.{u}.FullyFaithful where
  preimage {α β} g := (optionKleisliHomEquivPointedHom α β).symm g
  map_preimage {α β} g := (optionKleisliHomEquivPointedHom α β).right_inv g
  preimage_map {α β} f := (optionKleisliHomEquivPointedHom α β).left_inv f

instance instOptionKleisliToPointedFull : optionKleisliToPointed.{u}.Full :=
  optionKleisliToPointedFullyFaithful.full

instance instOptionKleisliToPointedFaithful : optionKleisliToPointed.{u}.Faithful :=
  optionKleisliToPointedFullyFaithful.faithful

/-- Every pointed type `X` is isomorphic to `typeToPointed.obj { x : X // x ≠ X.point }`. -/
noncomputable def pointedIsoOptionSubtypeNe (X : Pointed.{u}) :
    typeToPointed.obj { x : X // x ≠ X.point } ≅ X := by
  classical
  exact Pointed.Iso.mk (Equiv.optionSubtypeNe X.point) rfl

/-- `optionKleisliToPointed` is classically essentially surjective. -/
noncomputable instance instOptionKleisliToPointedEssSurj :
    optionKleisliToPointed.{u}.EssSurj where
  mem_essImage X :=
    ⟨KleisliCat.mk Option { x : X // x ≠ X.point }, ⟨pointedIsoOptionSubtypeNe X⟩⟩

/-- Canonical quasi-inverse functor `Pointed.{u} ⥤ KleisliCat Option.{u}`. -/
noncomputable def pointedToOptionKleisli : Pointed.{u} ⥤ KleisliCat Option.{u} := by
  classical
  exact
    { obj X := KleisliCat.mk Option { x : X // x ≠ X.point }
      map {X Y} f (x : { x : X // x ≠ X.point }) :=
        (if h : f.toFun x.1 = Y.point then none else some (⟨f.toFun x.1, h⟩ :
          { y : Y // y ≠ Y.point }) : Option { y : Y // y ≠ Y.point })
      map_id X := by
        apply KleisliCat.ext; intro (x : { x : X // x ≠ X.point })
        change (if h : x.1 = X.point then none else some (⟨x.1, h⟩ :
          { y : X // y ≠ X.point })) = some x
        split_ifs with h
        · exact (x.2 h).elim
        · rfl
      map_comp {X Y Z} f g := by
        apply KleisliCat.ext; intro (x : { x : X // x ≠ X.point })
        change (if h : g.toFun (f.toFun x.1) = Z.point then none
            else some (⟨g.toFun (f.toFun x.1), h⟩ : { z : Z // z ≠ Z.point })) =
          (if h : f.toFun x.1 = Y.point then none
            else some (⟨f.toFun x.1, h⟩ : { y : Y // y ≠ Y.point })) >>=
            fun y : { y : Y // y ≠ Y.point } ↦
              if h' : g.toFun y.1 = Z.point then none
              else some (⟨g.toFun y.1, h'⟩ : { z : Z // z ≠ Z.point })
        by_cases hfx : f.toFun x.1 = Y.point
        · have hgfx : g.toFun Y.point = Z.point := g.map_point
          simp [hfx, hgfx]
        · by_cases hgfx : g.toFun (f.toFun x.1) = Z.point <;> simp [hfx, hgfx] }

/-- Explicit categorical equivalence `KleisliCat Option.{u} ≌ Pointed.{u}`. -/
noncomputable def optionKleisliEquivPointed : KleisliCat Option.{u} ≌ Pointed.{u} := by
  classical
  refine CategoryTheory.Equivalence.mk optionKleisliToPointed pointedToOptionKleisli
    (NatIso.ofComponents
      (fun (α : Type u) ↦
        { hom := (fun a : α ↦ some (⟨some a, Option.some_ne_none a⟩ :
            { x : Option α // x ≠ none }) :
            KleisliCat.mk Option α ⟶ KleisliCat.mk Option { x : Option α // x ≠ none })
          inv := (fun x : { x : Option α // x ≠ none } ↦ match x.1 with
            | none => none
            | some a => some a :
            KleisliCat.mk Option { x : Option α // x ≠ none } ⟶ KleisliCat.mk Option α)
          hom_inv_id := by apply KleisliCat.ext; intro _; rfl
          inv_hom_id := by
            apply KleisliCat.ext; rintro ⟨(_ | a), ha⟩
            · exact (ha rfl).elim
            · rfl })
      (fun {α β} f ↦ by
        apply KleisliCat.ext; intro a
        dsimp only [Functor.id_obj, Functor.id_map, Functor.comp_obj, Functor.comp_map]
        change Option.bind (f a)
            (fun b ↦ some (⟨some b, Option.some_ne_none b⟩ : { y : Option β // y ≠ none })) =
          Option.bind (some (⟨some a, Option.some_ne_none a⟩ : { x : Option α // x ≠ none }))
            (fun x ↦ if h : Option.elim x.1 none f = none then none
              else some (⟨Option.elim x.1 none f, h⟩ : { y : Option β // y ≠ none }))
        rw [Option.bind_some]
        change Option.bind (f a) _ =
          (if h : f a = none then none else some (⟨f a, h⟩ : { y : Option β // y ≠ none }))
        cases hfa : f a with
        | none => simp only [↓reduceDIte]; rfl
        | some b => simp only [Option.some_ne_none b, ↓reduceDIte]; rfl))
    (NatIso.ofComponents pointedIsoOptionSubtypeNe
      (fun {X Y} f ↦ by
        apply Pointed.Hom.ext; funext (o : Option { x : X // x ≠ X.point })
        rcases o with _ | x
        · exact (pointedIsoOptionSubtypeNe Y).hom.map_point.symm ▸ f.map_point.symm
        · change (pointedIsoOptionSubtypeNe Y).hom.toFun
              ((pointedToOptionKleisli.map f : { x : X // x ≠ X.point } →
                Option { y : Y // y ≠ Y.point }) x) =
            f.toFun ((pointedIsoOptionSubtypeNe X).hom.toFun (some x))
          dsimp [pointedToOptionKleisli, pointedIsoOptionSubtypeNe]
          split_ifs with h
          · exact h.symm
          · rfl))

@[simp, grind =] theorem optionKleisliEquivPointed_functor :
    optionKleisliEquivPointed.{u}.functor = optionKleisliToPointed := (rfl)

@[simp, grind =] theorem optionKleisliEquivPointed_inverse :
    optionKleisliEquivPointed.{u}.inverse = pointedToOptionKleisli := (rfl)

/-- Explicit categorical equivalence `KleisliCat Option.{u} ≌ PartialFun.{u}`. -/
noncomputable def optionKleisliEquivPartialFun : KleisliCat Option.{u} ≌ PartialFun.{u} :=
  optionKleisliEquivPointed.trans partialFunEquivPointed.symm

@[simp, grind =]
theorem optionKleisliEquivPartialFun_functor_obj (α : KleisliCat Option.{u}) :
    optionKleisliEquivPartialFun.functor.obj α = PartialFun.of { x : Option α // x ≠ none } :=
  (rfl)

/-- Direct comparison between `KleisliCat Option.{u}` and `PartialFun.{u}` on morphisms. -/
theorem optionKleisliToPointed_comp_pointedToPartialFun_map {α β : Type u}
    (f : α → Option β) (a : { x : Option α // x ≠ none })
    (b : { y : Option β // y ≠ none }) :
    Part.Mem ((optionKleisliToPointed ⋙ pointedToPartialFun).map
          (f : KleisliCat.mk Option α ⟶ KleisliCat.mk Option β) ⟨a.1, a.2⟩) ⟨b.1, b.2⟩ ↔
      b.1 = Option.elim a.1 none f :=
  PFun.mem_toSubtype_iff (p := fun y : (typeToPointed.obj β).X ↦ y ≠ (typeToPointed.obj β).point)
    (f := (optionKleisliHomEquivPointedHom α β f).toFun) (a := a.1) (b := ⟨b.1, b.2⟩)

/-- Main bundled theorem for Section 3: Kleisli–pointed hom bijection, full faithfulness and
essential surjectivity of `optionKleisliToPointed`, and categorical equivalences with
`Pointed.{u}`, `PartialFun.{u}`, and `Kleisli (ofTypeMonad Option.{u})`. -/
theorem optionKleisli_equiv_partialFunCategory :
    (∀ α β : Type u,
      Nonempty ((α → Option β) ≃ (typeToPointed.obj α ⟶ typeToPointed.obj β)) ∧
      optionKleisliHomEquivPointedHom α α (pure : α → Option α) = 𝟙 (typeToPointed.obj α) ∧
      ∀ (γ : Type u) (f : α → Option β) (g : β → Option γ),
        optionKleisliHomEquivPointedHom α γ (f >=> g) =
          optionKleisliHomEquivPointedHom α β f ≫
            optionKleisliHomEquivPointedHom β γ g) ∧
    (optionKleisliToPointed.{u}.Full ∧ optionKleisliToPointed.{u}.Faithful ∧
      optionKleisliToPointed.{u}.EssSurj) ∧
    Nonempty (KleisliCat Option.{u} ≌ Pointed.{u}) ∧
    Nonempty (KleisliCat Option.{u} ≌ PartialFun.{u}) ∧
    Nonempty (KleisliCat Option.{u} ≌ Kleisli (ofTypeMonad Option.{u})) ∧
    Nonempty (typeToPartialFun ⋙ partialFunToPointed ≅ typeToPointed.{u}) :=
  ⟨fun α β ↦ ⟨⟨optionKleisliHomEquivPointedHom α β⟩, optionKleisliHomEquivPointedHom_pure α,
      fun _ f g ↦ optionKleisliHomEquivPointedHom_fish f g⟩,
    ⟨inferInstance, inferInstance, inferInstance⟩,
    ⟨optionKleisliEquivPointed⟩, ⟨optionKleisliEquivPartialFun⟩,
    ⟨kleisliCatEquivKleisli Option.{u}⟩, ⟨typeToPartialFunIsoPartialFunToPointed⟩⟩

end KleisliAndPartialFun

section Witnesses

/-! ### 6. Concrete Positive and Negative Non-Vacuity / Sharpness Witnesses -/

/-- Explicit equivalence `WedgeSum (typeToPointed.obj α) (typeToPointed.obj β) ≃ Option (α ⊕ β)`. -/
def wedgeOptionEquiv (α β : Type u) :
    WedgeSum (typeToPointed.obj α) (typeToPointed.obj β) ≃ Option (α ⊕ β) where
  toFun := (typeToPointedCoprodIso α β).inv.toFun
  invFun := (typeToPointedCoprodIso α β).hom.toFun
  left_inv w := congrArg (fun φ : WedgeSum (typeToPointed.obj α) (typeToPointed.obj β) ⟶
    WedgeSum (typeToPointed.obj α) (typeToPointed.obj β) ↦ φ.toFun w)
    (typeToPointedCoprodIso α β).inv_hom_id
  right_inv o := congrArg (fun φ : typeToPointed.obj (α ⊕ β) ⟶ typeToPointed.obj (α ⊕ β) ↦
    φ.toFun o) (typeToPointedCoprodIso α β).hom_inv_id

/-- Explicit equivalence `↥(typeToPointed.obj α ⊗ typeToPointed.obj β) ≃ Option (α × β)`. -/
def smashOptionEquiv (α β : Type u) :
    ↥(typeToPointed.obj α ⊗ typeToPointed.obj β) ≃ Option (α × β) where
  toFun := (typeToPointedProdIso α β).inv.toFun
  invFun := (typeToPointedProdIso α β).hom.toFun
  left_inv s := congrArg (fun φ : typeToPointed.obj α ⊗ typeToPointed.obj β ⟶
    typeToPointed.obj α ⊗ typeToPointed.obj β ↦ φ.toFun s)
    (typeToPointedProdIso α β).inv_hom_id
  right_inv o := congrArg (fun φ : typeToPointed.obj (α × β) ⟶ typeToPointed.obj (α × β) ↦
    φ.toFun o) (typeToPointedProdIso α β).hom_inv_id

private def pointedIsoEquiv {X Y : Pointed.{u}} (e : X ≅ Y) : X ≃ Y where
  toFun := e.hom.toFun
  invFun := e.inv.toFun
  left_inv x := congrArg (fun φ : X ⟶ X ↦ φ.toFun x) e.hom_inv_id
  right_inv y := congrArg (fun φ : Y ⟶ Y ↦ φ.toFun y) e.inv_hom_id

/-- Positive cardinality witness: `(Fin 2)_+ ∨ (Fin 3)_+` has cardinality `6`, whereas
`(Fin 2)_+ ∧ (Fin 3)_+` has cardinality `7`. -/
theorem card_wedgeOption_finTwo_finThree :
    let X := typeToPointed.obj (Fin 2)
    let Y := typeToPointed.obj (Fin 3)
    Nonempty (WedgeSum X Y ≃ Fin 6) ∧ Nonempty (↥(X ⊗ Y) ≃ Fin 7) ∧
    Nonempty (WedgeSum X Y ≃ Option (Fin 2 ⊕ Fin 3)) ∧
    Nonempty (↥(X ⊗ Y) ≃ Option (Fin 2 × Fin 3)) := by
  have eW := wedgeOptionEquiv (Fin 2) (Fin 3)
  have eS := smashOptionEquiv (Fin 2) (Fin 3)
  exact ⟨⟨eW.trans (Fintype.equivFinOfCardEq (by simp))⟩,
    ⟨eS.trans (Fintype.equivFinOfCardEq (by simp))⟩, ⟨eW⟩, ⟨eS⟩⟩

/-- Negative sharpness witness: `(Fin 2)_+ ∨ (Fin 3)_+` (`6` points) is not isomorphic to
`(Fin 2)_+ ∧ (Fin 3)_+` (`7` points). -/
theorem not_iso_wedgeSum_smash_finTwo_finThree :
    IsEmpty (WedgeSum (typeToPointed.obj (Fin 2)) (typeToPointed.obj (Fin 3)) ≅
      (typeToPointed.obj (Fin 2) ⊗ typeToPointed.obj (Fin 3))) := by
  refine ⟨fun e ↦ ?_⟩
  have hc := Nat.card_congr ((wedgeOptionEquiv (Fin 2) (Fin 3)).symm.trans
    ((pointedIsoEquiv e).trans (smashOptionEquiv (Fin 2) (Fin 3))))
  simp only [Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_sum,
    Fintype.card_prod, Fintype.card_fin] at hc
  norm_num at hc

/-- Self-wedge vs self-smash sharpness witness on `Fin 3` (`7` points vs `10` points). -/
theorem not_iso_wedgeSum_smash_finThree_self :
    IsEmpty (WedgeSum (typeToPointed.obj (Fin 3)) (typeToPointed.obj (Fin 3)) ≅
      (typeToPointed.obj (Fin 3) ⊗ typeToPointed.obj (Fin 3))) := by
  refine ⟨fun e ↦ ?_⟩
  have hc := Nat.card_congr ((wedgeOptionEquiv (Fin 3) (Fin 3)).symm.trans
    ((pointedIsoEquiv e).trans (smashOptionEquiv (Fin 3) (Fin 3))))
  simp only [Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_sum,
    Fintype.card_prod, Fintype.card_fin] at hc
  norm_num at hc

/-- Predecessor partial map on `ℕ` in `KleisliCat Option.{0}`. -/
@[expose] def predOptKleisli : KleisliCat.mk Option ℕ ⟶ KleisliCat.mk Option ℕ :=
  fun n : ℕ ↦ match n with | 0 => none | k + 1 => some k

private theorem predOptKleisli_witness :
    (predOptKleisli : KleisliCat.mk Option ℕ ⟶ KleisliCat.mk Option ℕ) (0 : ℕ) = none ∧
    (predOptKleisli : KleisliCat.mk Option ℕ ⟶ KleisliCat.mk Option ℕ) (1 : ℕ) = some (0 : ℕ) ∧
    (optionKleisliToPointed.map predOptKleisli).toFun (none : Option ℕ) = none ∧
    (optionKleisliToPointed.map predOptKleisli).toFun (some (0 : ℕ)) = none ∧
    ¬ Function.Injective (optionKleisliToPointed.map predOptKleisli).toFun ∧
    (predOptKleisli ≫ (fun (n : ℕ) ↦ some (n + 1) :
      KleisliCat.mk Option ℕ ⟶ KleisliCat.mk Option ℕ)) (0 : ℕ) = none ∧
    (predOptKleisli ≫ (fun (n : ℕ) ↦ some (n + 1) :
      KleisliCat.mk Option ℕ ⟶ KleisliCat.mk Option ℕ)) (1 : ℕ) = some (1 : ℕ) := by
  refine ⟨rfl, rfl, rfl, rfl, fun hinj ↦ ?_, rfl, rfl⟩
  exact absurd (hinj (show (optionKleisliToPointed.map predOptKleisli).toFun (none : Option ℕ) =
    (optionKleisliToPointed.map predOptKleisli).toFun (some (0 : ℕ)) from rfl)) (by simp)

/-- Nontrivial `Option`-algebra witnesses on `Bool` and `ℕ`. -/
private theorem optionAlgebra_bool_nat_witness :
    pointedToOptionAlgebra.obj (Pointed.of (false : Bool)) ≠
      pointedToOptionAlgebra.obj (Pointed.of (true : Bool)) ∧
    pointedToOptionAlgebra.obj (Pointed.of (0 : ℕ)) ≠
      pointedToOptionAlgebra.obj (Pointed.of (1 : ℕ)) ∧
    (pointedToOptionAlgebra.obj (Pointed.of (false : Bool))).a (none : Option Bool) = false ∧
    (pointedToOptionAlgebra.obj (Pointed.of (false : Bool))).a (some true : Option Bool) =
      true := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, rfl, rfl⟩
  · have h_heq : HEq (pointedToOptionAlgebra.obj (Pointed.of (false : Bool))).a
        (pointedToOptionAlgebra.obj (Pointed.of (true : Bool))).a := by rw [h]
    cases congrArg (fun φ : Option Bool ⟶ Bool ↦ φ none) (eq_of_heq h_heq)
  · have h_heq : HEq (pointedToOptionAlgebra.obj (Pointed.of (0 : ℕ))).a
        (pointedToOptionAlgebra.obj (Pointed.of (1 : ℕ))).a := by rw [h]
    cases congrArg (fun φ : Option ℕ ⟶ ℕ ↦ φ none) (eq_of_heq h_heq)

/-- Non-triviality witness on `Pointed.of (false : Bool)`: `3` distinct elements in `B ∨ B`
versus `2` elements in `B ∧ B`. -/
private theorem wedge_and_smash_bool_separation_witness :
    let B := Pointed.of (false : Bool)
    (wedgeInl B B).toFun true ≠ (wedgeInr B B).toFun true ∧
    (wedgeInl B B).toFun true ≠ (WedgeSum B B).point ∧
    (wedgeInr B B).toFun true ≠ (WedgeSum B B).point ∧
    Pointed.smash.mk (X := B) (Y := B) true true ≠ (B ⊗ B).point ∧
    IsEmpty (WedgeSum B B ≅ (B ⊗ B)) := by
  intro B
  refine ⟨?_, ?_, ?_, ?_, ⟨fun e ↦ ?_⟩⟩
  · exact fun h ↦ Bool.false_ne_true ((wedgeInl_eq_wedgeInr_iff (X := B) (Y := B)).mp h).1.symm
  · exact fun h ↦ Bool.false_ne_true
      (wedgeInl_injective B B (h.trans (wedgeInl_point B B).symm)).symm
  · exact fun h ↦ Bool.false_ne_true
      (wedgeInr_injective B B (h.trans (wedgeInr_point B B).symm)).symm
  · intro h
    rw [Pointed.tensorObj_point, Pointed.smash.mk_eq_point_iff] at h
    rcases h with h | h <;> exact Bool.false_ne_true h.symm
  · let f := pointedIsoEquiv e
    have hpt : f (WedgeSum B B).point = (B ⊗ B).point := e.hom.map_point
    have hfl : f ((wedgeInl B B).toFun true) ≠ (B ⊗ B).point := fun h ↦ Bool.false_ne_true
      (wedgeInl_injective B B ((f.injective (h.trans hpt.symm)).trans
        (wedgeInl_point B B).symm)).symm
    have hfr : f ((wedgeInr B B).toFun true) ≠ (B ⊗ B).point := fun h ↦ Bool.false_ne_true
      (wedgeInr_injective B B ((f.injective (h.trans hpt.symm)).trans
        (wedgeInr_point B B).symm)).symm
    have hflr : f ((wedgeInl B B).toFun true) ≠ f ((wedgeInr B B).toFun true) := fun h ↦
      Bool.false_ne_true
        ((wedgeInl_eq_wedgeInr_iff (X := B) (Y := B)).mp (f.injective h)).1.symm
    have hsub : ∀ s : Pointed.smash B B, s = (Pointed.smash B B).point ∨
        s = Pointed.smash.mk (X := B) (Y := B) true true := by
      intro s; induction s using Pointed.smash.ind with | h b₁ b₂ =>
        cases b₁ <;> cases b₂
        · exact .inl (Pointed.smash.mk_point_left _)
        · exact .inl (Pointed.smash.mk_point_left _)
        · exact .inl (Pointed.smash.mk_point_right _)
        · exact .inr rfl
    rcases hsub (f ((wedgeInl B B).toFun true)) with h1 | h1
    · exact hfl h1
    · rcases hsub (f ((wedgeInr B B).toFun true)) with h2 | h2
      · exact hfr h2
      · exact hflr (h1.trans h2.symm)

end Witnesses

end PaperLib.Data.Option.PointedSmashAlgebra
