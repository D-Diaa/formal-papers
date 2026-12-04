module

public import PaperLib.CategoryTheory.Monoidal.CartesianLens.Basic
public import PaperLib.CategoryTheory.Functor.PolynomialCoalgebra
public import Mathlib.CategoryTheory.CopyDiscardCategory.Cartesian
public import Mathlib.CategoryTheory.Monad.Algebra

import PaperLib.CategoryTheory.Monoidal.MarkovCategory
import PaperLib.CategoryTheory.Functor.PolynomialFunctor.Basic
import PaperLib.CategoryTheory.Monad.ComonadicComparison
import Mathlib.CategoryTheory.Adjunction.Basic
import Mathlib.CategoryTheory.Equivalence
import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.BinaryFan
import Mathlib.CategoryTheory.Limits.Shapes.Terminal
import Mathlib.CategoryTheory.Limits.Types.Coproducts
import Mathlib.CategoryTheory.MarkovCategory.Basic
import Mathlib.CategoryTheory.Monad.Adjunction
import Mathlib.CategoryTheory.Monad.Basic
import Mathlib.CategoryTheory.Monad.Kleisli
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Monoidal.Category
import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas
import Mathlib.CategoryTheory.Monoidal.OfHasFiniteProducts
import Mathlib.CategoryTheory.NatIso
import Mathlib.CategoryTheory.Types.Basic
import Mathlib.Logic.Equiv.Prod
import Mathlib.Tactic.CategoryTheory.Monoidal.PureCoherence
import Mathlib.Tactic.CategoryTheory.Slice

/-!
# Symmetric Monoidal Products, Fox's Theorem, Store Comonad Coalgebras, and Lawful Lenses

This module develops three tightly connected structural theorems around cartesian monoidal
categories, comonoid objects, and asymmetric lenses under standard Lean axioms:

1. **Symmetric monoidal coherence of `Prod` and coincidence with `Type u`**:
   explicit structural maps `prodAssoc`, `prodAssocInv`, `prodLeftUnit`, `prodLeftUnitInv`,
   `prodRightUnit`, `prodRightUnitInv`, and `prodSwap` (with `Iso` counterparts in `Type u`),
   direct proofs of the pentagon, triangle, forward/reverse hexagons, and swap involution, and
   exact agreement with `MonoidalCategory (Type u)` and `SymmetricCategory (Type u)`
   (`prodSwapAssoc_symmetricMonoidal_pentagon`).
2. **Fox's Theorem (`IsCartesianMonoidal ↔ NaturalCocommComonoid`)**:
   characterization of cartesian monoidal categories (`IsCartesianMonoidal`) as symmetric
   monoidal categories with a natural commutative comonoid structure on every object
   (`NaturalCocommComonoid`), constructing both directions, proving uniqueness
   (`Subsingleton (NaturalCocommComonoid C)`), and giving negative sharpness witnesses via
   cocartesian `(Type u, ⊕, Empty)` and the `NonemptySet` Kleisli Markov category.
3. **O'Connor's equivalence for `Store` comonad coalgebras and very well-behaved lenses**:
   decomposition of `PolynomialFunctor.storeComonad σ` via `(σ × ·) ⊣ (σ → ·)`
   (`Types.tensorProductAdjunction σ` and `storeAdjComonad σ`), equivalence of counit with
   `IsGetPut` and coassociativity with `IsPutGet ∧ IsPutPut`, the bijection
   `storeComonadCoalgebraEquivLawfulLens`, the categorical equivalence
   `storeComonadCoalgebraEquivLawfulLensOver` between `Comonad.Coalgebra (storeComonad σ)` and
   `LawfulLensOver σ`, and positive/negative sharpness witnesses on `Bool` and `ℕ`.

## Main declarations

- `PaperLib.Data.Prod.StoreComonadLens.prodSwapAssoc_symmetricMonoidal_pentagon`
- `PaperLib.Data.Prod.StoreComonadLens.IsCartesianMonoidal`,
  `PaperLib.Data.Prod.StoreComonadLens.NaturalCocommComonoid`,
  `PaperLib.Data.Prod.StoreComonadLens.cartesianMonoidalCategoryOfCopyDiscardDeterministic`,
  `PaperLib.Data.Prod.StoreComonadLens.comonEquivOfCopyDiscardDeterministic`,
  `PaperLib.Data.Prod.StoreComonadLens.foxTheorem_cartesian_iff_naturalComonoid`
- `PaperLib.Data.Prod.StoreComonadLens.StoreCarrier`,
  `PaperLib.Data.Prod.StoreComonadLens.storeAdjComonad`,
  `PaperLib.Data.Prod.StoreComonadLens.StoreCoalgStruct`,
  `PaperLib.Data.Prod.StoreComonadLens.StoreAdjCoalgStruct`,
  `PaperLib.Data.Prod.StoreComonadLens.LawfulLensOver`,
  `PaperLib.Data.Prod.StoreComonadLens.storeComonadCoalgebraEquivLawfulLens`,
  `PaperLib.Data.Prod.StoreComonadLens.storeComonadCoalgebraEquivLawfulLensOver`
-/

public section

namespace PaperLib.Data.Prod.StoreComonadLens

open _root_.CategoryTheory MonoidalCategory BraidedCategory SymmetricCategory
open ComonObj Limits
open PaperLib.CategoryTheory

universe u v

/-! ### Section 1: Explicit Symmetric Monoidal Coherence for `Prod` and `Type u` -/

section ProdSymmetricMonoidal

/-- Explicit right-associating map `(X × Y) × Z → X × (Y × Z)` on cartesian products. -/
@[expose] def prodAssoc (X Y Z : Type u) : (X × Y) × Z → X × (Y × Z) :=
  fun p ↦ (p.1.1, (p.1.2, p.2))

lemma prodAssoc_def (X Y Z : Type u) :
    prodAssoc X Y Z = fun p ↦ (p.1.1, (p.1.2, p.2)) := rfl

@[simp, grind =] lemma prodAssoc_apply (X Y Z : Type u) (p : (X × Y) × Z) :
    prodAssoc X Y Z p = (p.1.1, (p.1.2, p.2)) := rfl

/-- Explicit left-associating inverse `X × (Y × Z) → (X × Y) × Z` on cartesian products. -/
@[expose] def prodAssocInv (X Y Z : Type u) : X × (Y × Z) → (X × Y) × Z :=
  fun p ↦ ((p.1, p.2.1), p.2.2)

lemma prodAssocInv_def (X Y Z : Type u) :
    prodAssocInv X Y Z = fun p ↦ ((p.1, p.2.1), p.2.2) := rfl

@[simp, grind =] lemma prodAssocInv_apply (X Y Z : Type u) (p : X × (Y × Z)) :
    prodAssocInv X Y Z p = ((p.1, p.2.1), p.2.2) := rfl

/-- Explicit left unitor map `PUnit × X → X`. -/
@[expose] def prodLeftUnit (X : Type u) : PUnit.{u + 1} × X → X := fun p ↦ p.2

lemma prodLeftUnit_def (X : Type u) :
    prodLeftUnit X = fun (p : PUnit.{u + 1} × X) ↦ p.2 := rfl

@[simp, grind =] lemma prodLeftUnit_apply (X : Type u) (p : PUnit.{u + 1} × X) :
    prodLeftUnit X p = p.2 := rfl

/-- Explicit left unitor inverse `X → PUnit × X`. -/
@[expose] def prodLeftUnitInv (X : Type u) : X → PUnit.{u + 1} × X := fun x ↦ (PUnit.unit, x)

lemma prodLeftUnitInv_def (X : Type u) :
    prodLeftUnitInv X = fun x ↦ (PUnit.unit, x) := rfl

@[simp, grind =] lemma prodLeftUnitInv_apply (X : Type u) (x : X) :
    prodLeftUnitInv X x = (PUnit.unit, x) := rfl

/-- Explicit right unitor map `X × PUnit → X`. -/
@[expose] def prodRightUnit (X : Type u) : X × PUnit.{u + 1} → X := fun p ↦ p.1

lemma prodRightUnit_def (X : Type u) :
    prodRightUnit X = fun (p : X × PUnit.{u + 1}) ↦ p.1 := rfl

@[simp, grind =] lemma prodRightUnit_apply (X : Type u) (p : X × PUnit.{u + 1}) :
    prodRightUnit X p = p.1 := rfl

/-- Explicit right unitor inverse `X → X × PUnit`. -/
@[expose] def prodRightUnitInv (X : Type u) : X → X × PUnit.{u + 1} := fun x ↦ (x, PUnit.unit)

lemma prodRightUnitInv_def (X : Type u) :
    prodRightUnitInv X = fun x ↦ (x, PUnit.unit) := rfl

@[simp, grind =] lemma prodRightUnitInv_apply (X : Type u) (x : X) :
    prodRightUnitInv X x = (x, PUnit.unit) := rfl

/-- Explicit symmetry swap `X × Y → Y × X`. -/
@[expose] def prodSwap (X Y : Type u) : X × Y → Y × X := _root_.Prod.swap

lemma prodSwap_def (X Y : Type u) : prodSwap X Y = _root_.Prod.swap := rfl

@[simp, grind =] lemma prodSwap_apply (X Y : Type u) (p : X × Y) :
    prodSwap X Y p = (p.2, p.1) := rfl

/-- Involution law `prodSwap Y X ∘ prodSwap X Y = id`. -/
theorem prodSwap_comp_prodSwap (X Y : Type u) :
    prodSwap Y X ∘ prodSwap X Y = _root_.id :=
  funext fun ⟨_, _⟩ ↦ rfl

/-- Pentagon identity for explicit cartesian product associators. -/
theorem prodAssoc_pentagon (W X Y Z : Type u) :
    _root_.Prod.map _root_.id (prodAssoc X Y Z) ∘ prodAssoc W (X × Y) Z ∘
        _root_.Prod.map (prodAssoc W X Y) _root_.id =
      prodAssoc W X (Y × Z) ∘ prodAssoc (W × X) Y Z := by
  funext ⟨⟨⟨_, _⟩, _⟩, _⟩; rfl

/-- Triangle identity for explicit cartesian product associator and unitors. -/
theorem prodAssoc_triangle (X Y : Type u) :
    _root_.Prod.map _root_.id (prodLeftUnit Y) ∘ prodAssoc X PUnit.{u + 1} Y =
      _root_.Prod.map (prodRightUnit X) _root_.id := by
  funext ⟨⟨_, _⟩, _⟩; rfl

/-- Forward hexagon identity for explicit cartesian product associators and swap. -/
theorem prodSwap_hexagon_forward (X Y Z : Type u) :
    prodAssoc Y Z X ∘ prodSwap X (Y × Z) ∘ prodAssoc X Y Z =
      _root_.Prod.map _root_.id (prodSwap X Z) ∘ prodAssoc Y X Z ∘
        _root_.Prod.map (prodSwap X Y) _root_.id := by
  funext ⟨⟨_, _⟩, _⟩; rfl

/-- Reverse hexagon identity for explicit cartesian product inverse associators and swap. -/
theorem prodSwap_hexagon_reverse (X Y Z : Type u) :
    prodAssocInv Z X Y ∘ prodSwap (X × Y) Z ∘ prodAssocInv X Y Z =
      _root_.Prod.map (prodSwap X Z) _root_.id ∘ prodAssocInv X Z Y ∘
        _root_.Prod.map _root_.id (prodSwap Y Z) := by
  funext ⟨_, ⟨_, _⟩⟩; rfl

/-- Categorical associator isomorphism in `Type u` from `prodAssoc` and `prodAssocInv`. -/
@[expose] def prodAssocIso (X Y Z : Type u) : (X ⊗ Y) ⊗ Z ≅ X ⊗ (Y ⊗ Z) where
  hom := ↾prodAssoc X Y Z
  inv := ↾prodAssocInv X Y Z
  hom_inv_id := TypeCat.Hom.ext <| TypeCat.Fun.ext <| funext fun ⟨⟨_, _⟩, _⟩ ↦ rfl
  inv_hom_id := TypeCat.Hom.ext <| TypeCat.Fun.ext <| funext fun ⟨_, ⟨_, _⟩⟩ ↦ rfl

@[simp, grind =] lemma prodAssocIso_hom_apply (X Y Z : Type u) (p : (X ⊗ Y) ⊗ Z) :
    (prodAssocIso X Y Z).hom p = prodAssoc X Y Z p := rfl

@[simp, grind =] lemma prodAssocIso_inv_apply (X Y Z : Type u) (p : X ⊗ (Y ⊗ Z)) :
    (prodAssocIso X Y Z).inv p = prodAssocInv X Y Z p := rfl

/-- Categorical left unitor isomorphism in `Type u` from `prodLeftUnit` and `prodLeftUnitInv`. -/
@[expose] def prodLeftUnitIso (X : Type u) : 𝟙_ (Type u) ⊗ X ≅ X where
  hom := ↾prodLeftUnit X
  inv := ↾prodLeftUnitInv X
  hom_inv_id := TypeCat.Hom.ext <| TypeCat.Fun.ext <| funext fun ⟨⟨⟩, _⟩ ↦ rfl
  inv_hom_id := TypeCat.Hom.ext <| TypeCat.Fun.ext <| funext fun _ ↦ rfl

@[simp, grind =] lemma prodLeftUnitIso_hom_apply (X : Type u) (p : 𝟙_ (Type u) ⊗ X) :
    (prodLeftUnitIso X).hom p = prodLeftUnit X p := rfl

@[simp, grind =] lemma prodLeftUnitIso_inv_apply (X : Type u) (x : X) :
    (prodLeftUnitIso X).inv x = prodLeftUnitInv X x := rfl

/-- Categorical right unitor isomorphism in `Type u` from `prodRightUnit` and
`prodRightUnitInv`. -/
@[expose] def prodRightUnitIso (X : Type u) : X ⊗ 𝟙_ (Type u) ≅ X where
  hom := ↾prodRightUnit X
  inv := ↾prodRightUnitInv X
  hom_inv_id := TypeCat.Hom.ext <| TypeCat.Fun.ext <| funext fun ⟨_, ⟨⟩⟩ ↦ rfl
  inv_hom_id := TypeCat.Hom.ext <| TypeCat.Fun.ext <| funext fun _ ↦ rfl

@[simp, grind =] lemma prodRightUnitIso_hom_apply (X : Type u) (p : X ⊗ 𝟙_ (Type u)) :
    (prodRightUnitIso X).hom p = prodRightUnit X p := rfl

@[simp, grind =] lemma prodRightUnitIso_inv_apply (X : Type u) (x : X) :
    (prodRightUnitIso X).inv x = prodRightUnitInv X x := rfl

/-- Categorical symmetry isomorphism in `Type u` constructed from `prodSwap`. -/
@[expose] def prodSwapIso (X Y : Type u) : X ⊗ Y ≅ Y ⊗ X where
  hom := ↾prodSwap X Y
  inv := ↾prodSwap Y X
  hom_inv_id := TypeCat.Hom.ext <| TypeCat.Fun.ext <| funext fun ⟨_, _⟩ ↦ rfl
  inv_hom_id := TypeCat.Hom.ext <| TypeCat.Fun.ext <| funext fun ⟨_, _⟩ ↦ rfl

@[simp, grind =] lemma prodSwapIso_hom_apply (X Y : Type u) (p : X ⊗ Y) :
    (prodSwapIso X Y).hom p = prodSwap X Y p := rfl

@[simp, grind =] lemma prodSwapIso_inv_apply (X Y : Type u) (p : Y ⊗ X) :
    (prodSwapIso X Y).inv p = prodSwap Y X p := rfl

/-- `prodAssocIso` agrees with `Equiv.prodAssoc`. -/
theorem prodAssocIso_toEquiv (X Y Z : Type u) :
    (prodAssocIso X Y Z).toEquiv = Equiv.prodAssoc X Y Z := by ext ⟨⟨_, _⟩, _⟩; rfl

/-- `prodLeftUnitIso` agrees with `Equiv.punitProd`. -/
theorem prodLeftUnitIso_toEquiv (X : Type u) :
    (prodLeftUnitIso X).toEquiv = Equiv.punitProd X := by ext ⟨⟨⟩, _⟩; rfl

/-- `prodRightUnitIso` agrees with `Equiv.prodPUnit`. -/
theorem prodRightUnitIso_toEquiv (X : Type u) :
    (prodRightUnitIso X).toEquiv = Equiv.prodPUnit X := by ext ⟨_, ⟨⟩⟩; rfl

/-- `prodSwapIso` agrees with `Equiv.prodComm`. -/
theorem prodSwapIso_toEquiv (X Y : Type u) :
    (prodSwapIso X Y).toEquiv = Equiv.prodComm X Y := by ext ⟨_, _⟩; rfl

/-- Exact coincidence of `MonoidalCategory (Type u)` associator `α_` with `prodAssocIso`. -/
theorem associator_eq_prodAssocIso (X Y Z : Type u) : α_ X Y Z = prodAssocIso X Y Z :=
  Iso.ext <| TypeCat.Hom.ext <| TypeCat.Fun.ext <| funext fun ⟨⟨_, _⟩, _⟩ ↦ rfl

/-- Exact coincidence of `MonoidalCategory (Type u)` left unitor `λ_` with `prodLeftUnitIso`. -/
theorem leftUnitor_eq_prodLeftUnitIso (X : Type u) : λ_ X = prodLeftUnitIso X :=
  Iso.ext <| TypeCat.Hom.ext <| TypeCat.Fun.ext <| funext fun ⟨⟨⟩, _⟩ ↦ rfl

/-- Exact coincidence of `MonoidalCategory (Type u)` right unitor `ρ_` with `prodRightUnitIso`. -/
theorem rightUnitor_eq_prodRightUnitIso (X : Type u) : ρ_ X = prodRightUnitIso X :=
  Iso.ext <| TypeCat.Hom.ext <| TypeCat.Fun.ext <| funext fun ⟨_, ⟨⟩⟩ ↦ rfl

/-- Exact coincidence of `SymmetricCategory (Type u)` braiding `β_` with `prodSwapIso`. -/
theorem braiding_eq_prodSwapIso (X Y : Type u) : β_ X Y = prodSwapIso X Y :=
  Iso.ext <| TypeCat.Hom.ext <| TypeCat.Fun.ext <| funext fun ⟨_, _⟩ ↦ rfl

/-- Symmetry involution in `SymmetricCategory (Type u)` matches `prodSwap_comp_prodSwap`. -/
theorem braiding_symmetry_types (X Y : Type u) : (β_ X Y).hom ≫ (β_ Y X).hom = 𝟙 (X ⊗ Y) := by
  rw [braiding_eq_prodSwapIso, braiding_eq_prodSwapIso]
  exact TypeCat.Hom.ext <| TypeCat.Fun.ext <| prodSwap_comp_prodSwap X Y

/-- Master coherence theorem for cartesian products: `Prod` satisfies the pentagon, triangle,
forward/reverse hexagons, and swap involution, and coincides componentwise with `α_`, `λ_`, `ρ_`,
and `β_` of `MonoidalCategory (Type u)` and `SymmetricCategory (Type u)`. -/
theorem prodSwapAssoc_symmetricMonoidal_pentagon (W X Y Z : Type u) :
    (_root_.Prod.map _root_.id (prodAssoc X Y Z) ∘ prodAssoc W (X × Y) Z ∘
        _root_.Prod.map (prodAssoc W X Y) _root_.id =
      prodAssoc W X (Y × Z) ∘ prodAssoc (W × X) Y Z) ∧
    (_root_.Prod.map _root_.id (prodLeftUnit Y) ∘ prodAssoc X PUnit.{u + 1} Y =
      _root_.Prod.map (prodRightUnit X) _root_.id) ∧
    (prodAssoc Y Z X ∘ prodSwap X (Y × Z) ∘ prodAssoc X Y Z =
      _root_.Prod.map _root_.id (prodSwap X Z) ∘ prodAssoc Y X Z ∘
        _root_.Prod.map (prodSwap X Y) _root_.id) ∧
    (prodAssocInv Z X Y ∘ prodSwap (X × Y) Z ∘ prodAssocInv X Y Z =
      _root_.Prod.map (prodSwap X Z) _root_.id ∘ prodAssocInv X Z Y ∘
        _root_.Prod.map _root_.id (prodSwap Y Z)) ∧
    (prodSwap Y X ∘ prodSwap X Y = _root_.id) ∧
    (α_ W X Y = prodAssocIso W X Y ∧ λ_ W = prodLeftUnitIso W ∧
      ρ_ W = prodRightUnitIso W ∧ β_ W X = prodSwapIso W X) :=
  ⟨prodAssoc_pentagon W X Y Z, prodAssoc_triangle X Y, prodSwap_hexagon_forward X Y Z,
    prodSwap_hexagon_reverse X Y Z, prodSwap_comp_prodSwap X Y,
    ⟨associator_eq_prodAssocIso W X Y, leftUnitor_eq_prodLeftUnitIso W,
      rightUnitor_eq_prodRightUnitIso W, braiding_eq_prodSwapIso W X⟩⟩

end ProdSymmetricMonoidal

/-! ### Section 2: Fox's Theorem (`IsCartesianMonoidal ↔ NaturalCocommComonoid`) -/

section FoxTheorem

/-- A monoidal category `C` is *cartesian monoidal* (`IsCartesianMonoidal C`) when its unit
object `𝟙_ C` is terminal and for every `X, Y : C`, the canonical projections
`(X ◁ t.from Y) ≫ (ρ_ X).hom` and `(t.from X ▷ Y) ≫ (λ_ Y).hom` form a binary product limit
cone on `X ⊗ Y`. -/
@[expose] def IsCartesianMonoidal (C : Type u) [Category.{v} C] [MonoidalCategory.{v} C] : Prop :=
  Nonempty (Limits.IsTerminal (𝟙_ C)) ∧
    ∀ X Y : C, ∃ (t : Limits.IsTerminal (𝟙_ C)),
      Nonempty (Limits.IsLimit (Limits.BinaryFan.mk
        ((X ◁ t.from Y) ≫ (ρ_ X).hom)
        ((t.from X ▷ Y) ≫ (λ_ Y).hom)))

/-- Definitional unfolding of `IsCartesianMonoidal`. -/
lemma isCartesianMonoidal_def (C : Type u) [Category.{v} C] [MonoidalCategory.{v} C] :
    IsCartesianMonoidal C =
      (Nonempty (Limits.IsTerminal (𝟙_ C)) ∧
        ∀ X Y : C, ∃ (t : Limits.IsTerminal (𝟙_ C)),
          Nonempty (Limits.IsLimit (Limits.BinaryFan.mk
            ((X ◁ t.from Y) ≫ (ρ_ X).hom)
            ((t.from X ▷ Y) ≫ (λ_ Y).hom)))) := rfl

/-- Characterization of `IsCartesianMonoidal`. -/
lemma isCartesianMonoidal_iff (C : Type u) [Category.{v} C] [MonoidalCategory.{v} C] :
    IsCartesianMonoidal C ↔
      Nonempty (Limits.IsTerminal (𝟙_ C)) ∧
        ∀ X Y : C, ∃ (t : Limits.IsTerminal (𝟙_ C)),
          Nonempty (Limits.IsLimit (Limits.BinaryFan.mk
            ((X ◁ t.from Y) ≫ (ρ_ X).hom)
            ((t.from X ▷ Y) ≫ (λ_ Y).hom))) := Iff.rfl

/-- An explicit `CopyDiscardCategory` structure on a symmetric monoidal category `C` in which
every morphism is a comonoid homomorphism (`IsComonHom`), i.e., both copying `Δ` and discarding
`ε` are natural transformations. -/
@[ext]
structure NaturalCocommComonoid (C : Type u) [Category.{v} C]
    [MonoidalCategory.{v} C] [instSym : SymmetricCategory.{v} C] : Type (max u v) where
  /-- Commutative comonoid structure on each object of `C`. -/
  comonObj : (X : C) → ComonObj X
  /-- Commutativity of comultiplication on each object. -/
  isCommComonObj : ∀ X : C, @IsCommComonObj C _ _ instSym.toBraidedCategory X (comonObj X)
  /-- Compatibility of comultiplication with tensor products. -/
  copy_tensor : ∀ X Y : C,
    @ComonObj.comul C _ _ (X ⊗ Y) (comonObj (X ⊗ Y)) =
      (@ComonObj.comul C _ _ X (comonObj X) ⊗ₘ @ComonObj.comul C _ _ Y (comonObj Y)) ≫
        MonoidalCategory.tensorμ X X Y Y
  /-- Compatibility of counit with tensor products. -/
  discard_tensor : ∀ X Y : C,
    @ComonObj.counit C _ _ (X ⊗ Y) (comonObj (X ⊗ Y)) =
      (@ComonObj.counit C _ _ X (comonObj X) ⊗ₘ @ComonObj.counit C _ _ Y (comonObj Y)) ≫
        (λ_ (𝟙_ C)).hom
  /-- Compatibility of comultiplication with the tensor unit. -/
  copy_unit :
    @ComonObj.comul C _ _ (𝟙_ C) (comonObj (𝟙_ C)) = (λ_ (𝟙_ C)).inv
  /-- Compatibility of counit with the tensor unit. -/
  discard_unit :
    @ComonObj.counit C _ _ (𝟙_ C) (comonObj (𝟙_ C)) = 𝟙 (𝟙_ C)
  /-- Naturality: every morphism in `C` preserves both `counit` and `comul`. -/
  isComonHom : ∀ ⦃X Y : C⦄ (f : X ⟶ Y),
    @IsComonHom C _ _ X Y (comonObj X) (comonObj Y) f

namespace NaturalCocommComonoid

/-- Convert a `NaturalCocommComonoid C` into a `CopyDiscardCategory C` whose underlying
`SymmetricCategory C` coincides with the ambient symmetric monoidal structure. -/
@[expose, instance_reducible]
def toCopyDiscardCategory {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C]
    [instSym : SymmetricCategory.{v} C] (N : NaturalCocommComonoid C) :
    CopyDiscardCategory.{v} C where
  toSymmetricCategory := instSym
  comonObj := N.comonObj
  isCommComonObj := N.isCommComonObj
  copy_tensor := N.copy_tensor
  discard_tensor := N.discard_tensor
  copy_unit := N.copy_unit
  discard_unit := N.discard_unit

lemma toCopyDiscardCategory_toSymmetricCategory {C : Type u} [Category.{v} C]
    [MonoidalCategory.{v} C] [instSym : SymmetricCategory.{v} C]
    (N : NaturalCocommComonoid C) :
    N.toCopyDiscardCategory.toSymmetricCategory = instSym := rfl

lemma toCopyDiscardCategory_comonObj {C : Type u} [Category.{v} C]
    [MonoidalCategory.{v} C] [SymmetricCategory.{v} C]
    (N : NaturalCocommComonoid C) (X : C) :
    N.toCopyDiscardCategory.comonObj X = N.comonObj X := rfl

/-- Build a `NaturalCocommComonoid C` from a `CopyDiscardCategory C` in which every morphism is
deterministic (`IsComonHom`). -/
@[expose] def ofCopyDiscard (C : Type u) [Category.{v} C] [MonoidalCategory.{v} C]
    [cd : CopyDiscardCategory.{v} C]
    (hDet : ∀ ⦃X Y : C⦄ (f : X ⟶ Y), Deterministic f) :
    @NaturalCocommComonoid C _ _ cd.toSymmetricCategory where
  comonObj := cd.comonObj
  isCommComonObj := cd.isCommComonObj
  copy_tensor := cd.copy_tensor
  discard_tensor := cd.discard_tensor
  copy_unit := cd.copy_unit
  discard_unit := cd.discard_unit
  isComonHom := hDet

end NaturalCocommComonoid

section ForwardFox

/-- Every `CartesianMonoidalCategory C` satisfies `IsCartesianMonoidal C`. -/
theorem isCartesianMonoidal_of_cartesianMonoidalCategory (C : Type u) [Category.{v} C]
    [CartesianMonoidalCategory.{v} C] : IsCartesianMonoidal C := by
  refine ⟨⟨CartesianMonoidalCategory.isTerminalTensorUnit⟩, fun X Y ↦ ?_⟩
  refine ⟨CartesianMonoidalCategory.isTerminalTensorUnit, ⟨?_⟩⟩
  have hfst : (X ◁ CartesianMonoidalCategory.isTerminalTensorUnit.from Y) ≫ (ρ_ X).hom =
      CartesianMonoidalCategory.fst X Y :=
    (CartesianMonoidalCategory.fst_def X Y).symm
  have hsnd : (CartesianMonoidalCategory.isTerminalTensorUnit.from X ▷ Y) ≫ (λ_ Y).hom =
      CartesianMonoidalCategory.snd X Y :=
    (CartesianMonoidalCategory.snd_def X Y).symm
  rw [hfst, hsnd]
  exact CartesianMonoidalCategory.tensorProductIsBinaryProduct X Y

/-- In a cartesian monoidal category, every object carries the canonical `NaturalCocommComonoid`
structure with counit `toUnit X` and comultiplication `lift (𝟙 X) (𝟙 X)`. -/
@[expose] def naturalCocommComonoidOfCartesian (C : Type u) [Category.{v} C]
    [CartesianMonoidalCategory.{v} C] [instSym : SymmetricCategory.{v} C] :
    NaturalCocommComonoid C := by
  have hEq : @CartesianMonoidalCategory.toSymmetricCategory C _ ‹_›
      instSym.toBraidedCategory = instSym := Subsingleton.elim _ _
  let cd : CopyDiscardCategory C := CartesianCopyDiscard.ofCartesianMonoidalCategory
  exact
    { comonObj := cd.comonObj
      isCommComonObj := fun X ↦ hEq ▸ cd.isCommComonObj X
      copy_tensor := fun X Y ↦ cd.copy_tensor X Y
      discard_tensor := fun X Y ↦ cd.discard_tensor X Y
      copy_unit := cd.copy_unit
      discard_unit := cd.discard_unit
      isComonHom := fun _ _ f ↦ CartesianCopyDiscard.instDeterministic f }

theorem naturalCocommComonoidOfCartesian_counit (C : Type u) [Category.{v} C]
    [CartesianMonoidalCategory.{v} C] [SymmetricCategory.{v} C] (X : C) :
    @ComonObj.counit C _ _ X ((naturalCocommComonoidOfCartesian C).comonObj X) =
      CartesianMonoidalCategory.toUnit X := by
  unfold naturalCocommComonoidOfCartesian
  rfl

theorem naturalCocommComonoidOfCartesian_comul (C : Type u) [Category.{v} C]
    [CartesianMonoidalCategory.{v} C] [SymmetricCategory.{v} C] (X : C) :
    @ComonObj.comul C _ _ X ((naturalCocommComonoidOfCartesian C).comonObj X) =
      CartesianMonoidalCategory.lift (𝟙 X) (𝟙 X) := by
  unfold naturalCocommComonoidOfCartesian
  rfl

/-- Any `ComonObj X` in a cartesian monoidal category coincides with the canonical
diagonal-terminal comonoid structure `(lift (𝟙 X) (𝟙 X), toUnit X)`. -/
theorem cartesian_comonObj_eq_canonical (C : Type u) [Category.{v} C]
    [CartesianMonoidalCategory.{v} C] (X : C) (c : ComonObj X) :
    c = CartesianCopyDiscard.instComonObjOfCartesian X := by
  have hε : @ComonObj.counit C _ _ X c = CartesianMonoidalCategory.toUnit X :=
    counit_eq_toUnit X
  have hΔ : @ComonObj.comul C _ _ X c = CartesianMonoidalCategory.lift (𝟙 X) (𝟙 X) :=
    comul_eq_lift X
  cases c
  dsimp at hε hΔ
  subst hε hΔ
  rfl

/-- `Comon C ≌ C` via `CategoryTheory.comonEquiv` in any cartesian monoidal category. -/
noncomputable def cartesianComonEquiv (C : Type u) [Category.{v} C]
    [CartesianMonoidalCategory.{v} C] : Comon C ≌ C :=
  comonEquiv (C := C)

end ForwardFox

section BackwardFox

lemma copyDiscard_tensorμ_unitors {C : Type u} [Category.{v} C]
    [MonoidalCategory.{v} C] [SymmetricCategory.{v} C] (X Y : C) :
    ((ρ_ X).inv ⊗ₘ (λ_ Y).inv) ≫ tensorμ X (𝟙_ C) (𝟙_ C) Y ≫ ((ρ_ X).hom ⊗ₘ (λ_ Y).hom) =
      𝟙 (X ⊗ Y) := by
  have hβ : (β_ (𝟙_ C) (𝟙_ C)).hom = 𝟙 (𝟙_ C ⊗ 𝟙_ C) := by
    rw [braiding_tensorUnit_left, unitors_equal, Iso.hom_inv_id]
  simp only [tensorμ, hβ, whiskerLeft_id, id_whiskerRight, Category.id_comp]
  monoidal_coherence

lemma copyDiscard_comul_fst_snd (C : Type u) [Category.{v} C]
    [MonoidalCategory.{v} C] [cd : CopyDiscardCategory.{v} C] (X Y : C) :
    @ComonObj.comul C _ _ (X ⊗ Y) (cd.comonObj (X ⊗ Y)) ≫
        (((X ◁ ε[Y]) ≫ (ρ_ X).hom) ⊗ₘ ((ε[X] ▷ Y) ≫ (λ_ Y).hom)) =
      𝟙 (X ⊗ Y) := by
  rw [cd.copy_tensor X Y, Category.assoc]
  have hnat := tensorμ_natural (𝟙 X) ε[X] ε[Y] (𝟙 Y)
  simp only [id_tensorHom, tensorHom_id] at hnat
  rw [← tensorHom_comp_tensorHom, ← Category.assoc (tensorμ X X Y Y), ← hnat]
  slice_lhs 1 2 =>
    rw [tensorHom_comp_tensorHom, ComonObj.comul_counit, ComonObj.counit_comul]
  rw [Category.assoc]
  exact copyDiscard_tensorμ_unitors X Y

/-- Converse of Fox's Theorem: any `CopyDiscardCategory C` in which every morphism is
deterministic (`IsComonHom`) yields a full `CartesianMonoidalCategory C` instance keeping the
exact underlying `MonoidalCategory C` data. -/
@[expose, instance_reducible]
def cartesianMonoidalCategoryOfCopyDiscardDeterministic (C : Type u) [Category.{v} C]
    [M : MonoidalCategory.{v} C] [cd : CopyDiscardCategory.{v} C]
    (hDet : ∀ ⦃X Y : C⦄ (f : X ⟶ Y), Deterministic f) :
    CartesianMonoidalCategory.{v} C where
  toMonoidalCategory := M
  isTerminalTensorUnit :=
    Limits.IsTerminal.ofUniqueHom (fun X ↦ ε[X]) fun X f ↦ by
      have hf : f ≫ ε[𝟙_ C] = ε[X] := (hDet f).hom_counit
      rw [cd.discard_unit, Category.comp_id] at hf
      exact hf
  fst X Y := (X ◁ ε[Y]) ≫ (ρ_ X).hom
  snd X Y := (ε[X] ▷ Y) ≫ (λ_ Y).hom
  fst_def _ _ := rfl
  snd_def _ _ := rfl
  tensorProductIsBinaryProduct X Y :=
    Limits.BinaryFan.isLimitMk (fun s ↦ Δ[s.pt] ≫ (s.fst ⊗ₘ s.snd))
      (fun s ↦ by
        rw [Category.assoc, tensorHom_comp_whiskerLeft_assoc,
          (hDet s.snd).hom_counit, ComonObj.comul_counit_hom_assoc,
          Iso.inv_hom_id, Category.comp_id])
      (fun s ↦ by
        rw [Category.assoc, tensorHom_comp_whiskerRight_assoc,
          (hDet s.fst).hom_counit, ComonObj.counit_comul_hom_assoc,
          Iso.inv_hom_id, Category.comp_id])
      (fun s m hf hg ↦ by
        have hm : m ≫ @ComonObj.comul C _ _ (X ⊗ Y) (cd.comonObj (X ⊗ Y)) =
            Δ[s.pt] ≫ (m ⊗ₘ m) :=
          @IsComonHom.hom_comul C _ _ s.pt (X ⊗ Y)
            (cd.comonObj s.pt) (cd.comonObj (X ⊗ Y)) m (hDet m)
        calc
          m = m ≫ 𝟙 (X ⊗ Y) := (Category.comp_id m).symm
          _ = m ≫ @ComonObj.comul C _ _ (X ⊗ Y) (cd.comonObj (X ⊗ Y)) ≫
              (((X ◁ ε[Y]) ≫ (ρ_ X).hom) ⊗ₘ ((ε[X] ▷ Y) ≫ (λ_ Y).hom)) := by
            rw [copyDiscard_comul_fst_snd C]
          _ = Δ[s.pt] ≫ (m ⊗ₘ m) ≫
              (((X ◁ ε[Y]) ≫ (ρ_ X).hom) ⊗ₘ ((ε[X] ▷ Y) ≫ (λ_ Y).hom)) := by
            rw [← Category.assoc, hm, Category.assoc]
          _ = Δ[s.pt] ≫ (s.fst ⊗ₘ s.snd) := by
            rw [tensorHom_comp_tensorHom, hf, hg])

theorem cartesianMonoidalCategoryOfCopyDiscardDeterministic_toMonoidalCategory
    (C : Type u) [Category.{v} C] [M : MonoidalCategory.{v} C] [CopyDiscardCategory.{v} C]
    (hDet : ∀ ⦃X Y : C⦄ (f : X ⟶ Y), Deterministic f) :
    (cartesianMonoidalCategoryOfCopyDiscardDeterministic C hDet).toMonoidalCategory = M := rfl

theorem cartesianMonoidalCategoryOfCopyDiscardDeterministic_toUnit
    (C : Type u) [Category.{v} C] [MonoidalCategory.{v} C] [CopyDiscardCategory.{v} C]
    (hDet : ∀ ⦃X Y : C⦄ (f : X ⟶ Y), Deterministic f) (X : C) :
    @CartesianMonoidalCategory.toUnit C _
      (cartesianMonoidalCategoryOfCopyDiscardDeterministic C hDet).toSemiCartesianMonoidalCategory
      X = ε[X] := rfl

theorem cartesianMonoidalCategoryOfCopyDiscardDeterministic_fst
    (C : Type u) [Category.{v} C] [MonoidalCategory.{v} C] [CopyDiscardCategory.{v} C]
    (hDet : ∀ ⦃X Y : C⦄ (f : X ⟶ Y), Deterministic f) (X Y : C) :
    @CartesianMonoidalCategory.fst C _
      (cartesianMonoidalCategoryOfCopyDiscardDeterministic C hDet).toSemiCartesianMonoidalCategory
      X Y = (X ◁ ε[Y]) ≫ (ρ_ X).hom := rfl

theorem cartesianMonoidalCategoryOfCopyDiscardDeterministic_snd
    (C : Type u) [Category.{v} C] [MonoidalCategory.{v} C] [CopyDiscardCategory.{v} C]
    (hDet : ∀ ⦃X Y : C⦄ (f : X ⟶ Y), Deterministic f) (X Y : C) :
    @CartesianMonoidalCategory.snd C _
      (cartesianMonoidalCategoryOfCopyDiscardDeterministic C hDet).toSemiCartesianMonoidalCategory
      X Y = (ε[X] ▷ Y) ≫ (λ_ Y).hom := rfl

theorem cartesianMonoidalCategoryOfCopyDiscardDeterministic_lift
    (C : Type u) [Category.{v} C] [MonoidalCategory.{v} C] [CopyDiscardCategory.{v} C]
    (hDet : ∀ ⦃X Y : C⦄ (f : X ⟶ Y), Deterministic f) {Z X Y : C}
    (f : Z ⟶ X) (g : Z ⟶ Y) :
    @CartesianMonoidalCategory.lift C _
      (cartesianMonoidalCategoryOfCopyDiscardDeterministic C hDet) Z X Y f g =
      Δ[Z] ≫ (f ⊗ₘ g) := rfl

/-- Variant of `cartesianMonoidalCategoryOfCopyDiscardDeterministic` packaged for an explicit
`NaturalCocommComonoid C`. -/
@[expose, instance_reducible]
def cartesianMonoidalCategoryOfNaturalCocommComonoid (C : Type u) [Category.{v} C]
    [MonoidalCategory.{v} C] [SymmetricCategory.{v} C] (N : NaturalCocommComonoid C) :
    CartesianMonoidalCategory.{v} C :=
  let _ : CopyDiscardCategory.{v} C := N.toCopyDiscardCategory
  cartesianMonoidalCategoryOfCopyDiscardDeterministic C N.isComonHom

/-- Equivalence `Comon C ≌ C` whose forward functor is `Comon.forget C`, constructed directly
from a `CopyDiscardCategory C` in which every morphism is deterministic. -/
@[expose] def comonEquivOfCopyDiscardDeterministic (C : Type u) [Category.{v} C]
    [MonoidalCategory.{v} C] [cd : CopyDiscardCategory.{v} C]
    (hDet : ∀ ⦃X Y : C⦄ (f : X ⟶ Y), Deterministic f) :
    Comon C ≌ C :=
  let cart : CartesianMonoidalCategory C :=
    cartesianMonoidalCategoryOfCopyDiscardDeterministic C hDet
  { functor := Comon.forget C
    inverse :=
      { obj := fun X ↦ @Comon.mk C _ _ X (cd.comonObj X)
        map := fun f ↦ @Comon.Hom.mk C _ _
          (@Comon.mk C _ _ _ (cd.comonObj _)) (@Comon.mk C _ _ _ (cd.comonObj _)) f (hDet f) }
    unitIso := NatIso.ofComponents
      (fun A ↦ @Comon.mkIso C _ _ A (@Comon.mk C _ _ A.X (cd.comonObj A.X)) (Iso.refl A.X)
        (by
          dsimp; rw [Category.id_comp]
          exact (@counit_eq_toUnit C _ cart A.X (cd.comonObj A.X)).trans
            (@counit_eq_toUnit C _ cart A.X A.comon).symm)
        (by
          dsimp; rw [Category.id_comp, id_tensorHom_id, Category.comp_id]
          exact (@comul_eq_lift C _ cart A.X (cd.comonObj A.X)).trans
            (@comul_eq_lift C _ cart A.X A.comon).symm))
      (fun f ↦ by
        apply Comon.ext
        change f.hom ≫ 𝟙 _ = 𝟙 _ ≫ f.hom
        rw [Category.comp_id, Category.id_comp])
    counitIso := NatIso.ofComponents (fun _ ↦ Iso.refl _) fun f ↦ by
      dsimp; change f ≫ 𝟙 _ = 𝟙 _ ≫ f; rw [Category.comp_id, Category.id_comp]
    functor_unitIso_comp := fun A ↦ by
      dsimp; change (𝟙 A.X) ≫ (𝟙 A.X) = 𝟙 A.X; rw [Category.comp_id] }

@[simp] theorem comonEquivOfCopyDiscardDeterministic_functor (C : Type u) [Category.{v} C]
    [MonoidalCategory.{v} C] [CopyDiscardCategory.{v} C]
    (hDet : ∀ ⦃X Y : C⦄ (f : X ⟶ Y), Deterministic f) :
    (comonEquivOfCopyDiscardDeterministic C hDet).functor = Comon.forget C := rfl

/-- `Comon.forget C` is an equivalence whenever every morphism preserves the copy-discard
comonoid structure. -/
theorem isEquivalence_comonForget_of_copyDiscardDeterministic (C : Type u) [Category.{v} C]
    [MonoidalCategory.{v} C] [CopyDiscardCategory.{v} C]
    (hDet : ∀ ⦃X Y : C⦄ (f : X ⟶ Y), Deterministic f) :
    (Comon.forget C).IsEquivalence :=
  (comonEquivOfCopyDiscardDeterministic C hDet).isEquivalence_functor

/-- Any two `NaturalCocommComonoid` structures on `C` agree on counits. -/
theorem naturalCocommComonoid_counit_eq {C : Type u} [Category.{v} C]
    [MonoidalCategory.{v} C] [SymmetricCategory.{v} C]
    (N₁ N₂ : NaturalCocommComonoid C) (X : C) :
    @ComonObj.counit C _ _ X (N₁.comonObj X) =
      @ComonObj.counit C _ _ X (N₂.comonObj X) := by
  have hnat := (N₂.isComonHom (@ComonObj.counit C _ _ X (N₁.comonObj X))).hom_counit
  rw [N₂.discard_unit, Category.comp_id] at hnat
  exact hnat

/-- Any two `NaturalCocommComonoid` structures on `C` agree on comultiplications. -/
theorem naturalCocommComonoid_comul_eq {C : Type u} [Category.{v} C]
    [MonoidalCategory.{v} C] [SymmetricCategory.{v} C]
    (N₁ N₂ : NaturalCocommComonoid C) (X : C) :
    @ComonObj.comul C _ _ X (N₁.comonObj X) =
      @ComonObj.comul C _ _ X (N₂.comonObj X) := by
  let cart := cartesianMonoidalCategoryOfNaturalCocommComonoid C N₂
  exact (@comul_eq_lift C _ cart X (N₁.comonObj X)).trans
    (@comul_eq_lift C _ cart X (N₂.comonObj X)).symm

private lemma naturalCocommComonoid_eq_of_comonObj_eq {C : Type u} [Category.{v} C]
    [MonoidalCategory.{v} C] [instSym : SymmetricCategory.{v} C]
    {N₁ N₂ : NaturalCocommComonoid C} (h : N₁.comonObj = N₂.comonObj) : N₁ = N₂ := by
  obtain ⟨c₁, hc₁, _, _, _, _, _⟩ := N₁
  obtain ⟨c₂, hc₂, _, _, _, _, _⟩ := N₂
  dsimp at h; subst h
  have hhc : hc₁ = hc₂ := funext fun X ↦
    @Subsingleton.elim _ ⟨fun a b ↦ by cases a; cases b; rfl⟩ _ _
  subst hhc; rfl

/-- Uniqueness of `NaturalCocommComonoid C` on a symmetric monoidal category `C`. -/
instance instSubsingletonNaturalCocommComonoid {C : Type u} [Category.{v} C]
    [MonoidalCategory.{v} C] [SymmetricCategory.{v} C] :
    Subsingleton (NaturalCocommComonoid C) where
  allEq N₁ N₂ := by
    apply naturalCocommComonoid_eq_of_comonObj_eq; funext X
    have hε := naturalCocommComonoid_counit_eq N₁ N₂ X
    have hΔ := naturalCocommComonoid_comul_eq N₁ N₂ X
    cases c₁ : N₁.comonObj X; cases c₂ : N₂.comonObj X
    rw [c₁, c₂] at hε hΔ; dsimp at hε hΔ; subst hε hΔ; rfl

end BackwardFox

section FoxEquivalence

/-- Construct a `CartesianMonoidalCategory C` from `IsCartesianMonoidal C` via `Classical.choice`,
keeping the exact underlying `MonoidalCategory C` data. -/
@[instance_reducible]
noncomputable def cartesianMonoidalCategoryOfIsCartesianMonoidal (C : Type u) [Category.{v} C]
    [M : MonoidalCategory.{v} C] (h : IsCartesianMonoidal C) :
    CartesianMonoidalCategory.{v} C :=
  let t₀ : Limits.IsTerminal (𝟙_ C) := Classical.choice h.1
  { toMonoidalCategory := M
    isTerminalTensorUnit := t₀
    fst X Y := (X ◁ t₀.from Y) ≫ (ρ_ X).hom
    snd X Y := (t₀.from X ▷ Y) ≫ (λ_ Y).hom
    fst_def _ _ := rfl
    snd_def _ _ := rfl
    tensorProductIsBinaryProduct X Y := by
      let hex := h.2 X Y; let t₁ : Limits.IsTerminal (𝟙_ C) := Classical.choose hex
      rw [t₁.hom_ext (t₀.from Y) (t₁.from Y), t₁.hom_ext (t₀.from X) (t₁.from X)]
      exact Classical.choice (Classical.choose_spec hex) }

/-- **Fox's Theorem**: a symmetric monoidal category `C` is cartesian monoidal iff it admits a
(necessarily unique) natural commutative comonoid structure (`NaturalCocommComonoid C`). -/
theorem foxTheorem_cartesian_iff_naturalComonoid (C : Type u) [Category.{v} C]
    [MonoidalCategory.{v} C] [SymmetricCategory.{v} C] :
    IsCartesianMonoidal C ↔ Nonempty (NaturalCocommComonoid C) := by
  constructor
  · intro h; let _ := cartesianMonoidalCategoryOfIsCartesianMonoidal C h
    exact ⟨naturalCocommComonoidOfCartesian C⟩
  · rintro ⟨N⟩; let _ := cartesianMonoidalCategoryOfNaturalCocommComonoid C N
    exact isCartesianMonoidal_of_cartesianMonoidalCategory C

/-- Uniqueness refinement of Fox's Theorem. -/
theorem foxTheorem_cartesian_iff_unique_naturalComonoid (C : Type u) [Category.{v} C]
    [MonoidalCategory.{v} C] [SymmetricCategory.{v} C] :
    IsCartesianMonoidal C ↔
      Nonempty (NaturalCocommComonoid C) ∧ Subsingleton (NaturalCocommComonoid C) :=
  ⟨fun h ↦ ⟨(foxTheorem_cartesian_iff_naturalComonoid C).mp h, inferInstance⟩,
    fun ⟨h, _⟩ ↦ (foxTheorem_cartesian_iff_naturalComonoid C).mpr h⟩

/-- Positive non-degenerate witness for Fox's Theorem on `Type u`. -/
theorem types_isCartesianMonoidal_and_naturalComonoid :
    IsCartesianMonoidal (Type u) ∧ Nonempty (NaturalCocommComonoid (Type u)) :=
  ⟨isCartesianMonoidal_of_cartesianMonoidalCategory (Type u),
    ⟨naturalCocommComonoidOfCartesian (Type u)⟩⟩

end FoxEquivalence

section FoxSharpnessWitnesses

/-- Negative sharpness witness 1 for Fox's Theorem: cocartesian `(Type u, ⊕, Empty)` is NOT
cartesian monoidal because its tensor unit `⊥_ (Type u)` is initial (`≅ PEmpty`), not terminal. -/
theorem not_isCartesianMonoidal_types_coprod :
    ¬ @IsCartesianMonoidal (Type u) _ (monoidalOfHasFiniteCoproducts (Type u)) := by
  let _ : MonoidalCategory (Type u) := monoidalOfHasFiniteCoproducts (Type u)
  rintro ⟨⟨t⟩, -⟩
  exact PEmpty.elim (Types.initialIso.hom (t.from PUnit.{u + 1} PUnit.unit))

/-- Consequently, `(Type u, ⊕, Empty)` admits no `NaturalCocommComonoid` structure. -/
theorem isEmpty_naturalCocommComonoid_types_coprod :
    IsEmpty (@NaturalCocommComonoid (Type u) _
      (monoidalOfHasFiniteCoproducts (Type u))
      (symmetricOfHasFiniteCoproducts (Type u))) := by
  let _ : MonoidalCategory (Type u) := monoidalOfHasFiniteCoproducts (Type u)
  let _ : SymmetricCategory (Type u) := symmetricOfHasFiniteCoproducts (Type u)
  exact ⟨fun N ↦ not_isCartesianMonoidal_types_coprod.{u}
    ((foxTheorem_cartesian_iff_naturalComonoid (Type u)).mpr ⟨N⟩)⟩

/-- Negative sharpness witness 2 for Fox's Theorem: the `NonemptySet` Kleisli category is a
genuine `MarkovCategory` (natural `ε`, terminal unit), yet `nonemptySetFairCoin` fails
`Deterministic`, and the category is neither cartesian monoidal nor admits a
`NaturalCocommComonoid`. -/
theorem exists_copyDiscard_naturalCounit_not_naturalComonoid :
    ∃ (C : Type 1) (_instCat : Category.{0} C) (_instMon : MonoidalCategory.{0} C)
      (instCD : CopyDiscardCategory.{0} C),
      (∀ ⦃X Y : C⦄ (f : X ⟶ Y), f ≫ ε[Y] = ε[X]) ∧
      (∃ (X Y : C) (f : X ⟶ Y), ¬ Deterministic f) ∧
      ¬ IsCartesianMonoidal C ∧
      IsEmpty (@NaturalCocommComonoid C _ _ instCD.toSymmetricCategory) := by
  let _ : MonoidalCategory.{0} (Kleisli Monad.nonemptySetMonad.{0}) :=
    Kleisli.monoidalCategory Monad.nonemptySetRightStrength.{0}
      Monad.isCommutative_nonemptySetRightStrength.{0}
  let _ : MarkovCategory (Kleisli Monad.nonemptySetMonad.{0}) :=
    MarkovCategory.nonemptySetKleisli.{0}
  have hnotcart : ¬ IsCartesianMonoidal (Kleisli Monad.nonemptySetMonad.{0}) := by
    intro hcart
    let B : Kleisli Monad.nonemptySetMonad.{0} := Kleisli.mk Monad.nonemptySetMonad.{0} Bool
    let U : Kleisli Monad.nonemptySetMonad.{0} := Kleisli.mk Monad.nonemptySetMonad.{0} PUnit
    obtain ⟨t, ⟨hlim⟩⟩ := hcart.2 B B
    let sDiag : NonemptySet (Bool × Bool) :=
      ⟨{ s | s = (true, true) ∨ s = (false, false) }, ⟨(true, true), Or.inl rfl⟩⟩
    let sFull : NonemptySet (Bool × Bool) := ⟨Set.univ, Set.univ_nonempty⟩
    let m₁ : U ⟶ B ⊗ B := Kleisli.Hom.mk (↾fun _ ↦ sDiag)
    let m₂ : U ⟶ B ⊗ B := Kleisli.Hom.mk (↾fun _ ↦ sFull)
    let _ : (Kleisli.Adjunction.toKleisli Monad.nonemptySetMonad.{0}).Monoidal :=
      Kleisli.Adjunction.toKleisliMonoidal Monad.nonemptySetRightStrength.{0}
        Monad.isCommutative_nonemptySetRightStrength.{0}
    have hcomp_toKleisli {Y : Type} (m : U ⟶ B ⊗ B) (g : Bool × Bool ⟶ Y) :
        (m ≫ (Kleisli.Adjunction.toKleisli Monad.nonemptySetMonad.{0}).map g).of =
          m.of ≫ Monad.nonemptySetMonad.{0}.map g := by
      change m.of ≫ Monad.nonemptySetMonad.{0}.map (g ≫ Monad.nonemptySetMonad.{0}.η.app Y) ≫
          Monad.nonemptySetMonad.{0}.μ.app Y = m.of ≫ Monad.nonemptySetMonad.{0}.map g
      rw [Functor.map_comp, Category.assoc, Monad.right_unit, Category.comp_id]
    have hfst_map : (B ◁ ε[B]) ≫ (ρ_ B).hom =
        (Kleisli.Adjunction.toKleisli Monad.nonemptySetMonad.{0}).map
          (CartesianMonoidalCategory.fst Bool Bool) := by
      rw [CartesianMonoidalCategory.fst_def Bool Bool, Functor.map_comp,
        Functor.Monoidal.map_whiskerLeft, Kleisli.Adjunction.toKleisliMonoidal_δ,
        Kleisli.Adjunction.toKleisliMonoidal_μ]
      simp only [Category.comp_id]; erw [Category.id_comp]; rfl
    have hsnd_map : (ε[B] ▷ B) ≫ (λ_ B).hom =
        (Kleisli.Adjunction.toKleisli Monad.nonemptySetMonad.{0}).map
          (CartesianMonoidalCategory.snd Bool Bool) := by
      rw [CartesianMonoidalCategory.snd_def Bool Bool, Functor.map_comp,
        Functor.Monoidal.map_whiskerRight, Kleisli.Adjunction.toKleisliMonoidal_δ,
        Kleisli.Adjunction.toKleisliMonoidal_μ]
      simp only [Category.comp_id]; erw [Category.id_comp]; rfl
    have ht : t.from B = ε[B] := MarkovCategory.eq_discard B (t.from B)
    have hm_fst : m₁ ≫ ((B ◁ t.from B) ≫ (ρ_ B).hom) =
        m₂ ≫ ((B ◁ t.from B) ≫ (ρ_ B).hom) := by
      rw [ht, hfst_map]; apply Kleisli.Hom.ext; rw [hcomp_toKleisli, hcomp_toKleisli]
      apply TypeCat.Hom.ext; apply TypeCat.Fun.ext; funext _; apply Subtype.ext; apply Set.ext
      intro b; change b ∈ (NonemptySet.map _ sDiag).1 ↔ b ∈ (NonemptySet.map _ sFull).1
      rw [NonemptySet.mem_map_iff, NonemptySet.mem_map_iff]; cases b
      · exact ⟨fun _ ↦ ⟨(false, true), Set.mem_univ _, rfl⟩,
          fun _ ↦ ⟨(false, false), Or.inr rfl, rfl⟩⟩
      · exact ⟨fun _ ↦ ⟨(true, false), Set.mem_univ _, rfl⟩,
          fun _ ↦ ⟨(true, true), Or.inl rfl, rfl⟩⟩
    have hm_snd : m₁ ≫ ((t.from B ▷ B) ≫ (λ_ B).hom) =
        m₂ ≫ ((t.from B ▷ B) ≫ (λ_ B).hom) := by
      rw [ht, hsnd_map]; apply Kleisli.Hom.ext; rw [hcomp_toKleisli, hcomp_toKleisli]
      apply TypeCat.Hom.ext; apply TypeCat.Fun.ext; funext _; apply Subtype.ext; apply Set.ext
      intro b; change b ∈ (NonemptySet.map _ sDiag).1 ↔ b ∈ (NonemptySet.map _ sFull).1
      rw [NonemptySet.mem_map_iff, NonemptySet.mem_map_iff]; cases b
      · exact ⟨fun _ ↦ ⟨(true, false), Set.mem_univ _, rfl⟩,
          fun _ ↦ ⟨(false, false), Or.inr rfl, rfl⟩⟩
      · exact ⟨fun _ ↦ ⟨(false, true), Set.mem_univ _, rfl⟩,
          fun _ ↦ ⟨(true, true), Or.inl rfl, rfl⟩⟩
    have heq : m₁ = m₂ := BinaryFan.IsLimit.hom_ext hlim hm_fst hm_snd
    have hmem : (true, false) ∈ (m₁.of PUnit.unit).1 := by rw [heq]; exact Set.mem_univ _
    rcases hmem with h | h <;> simp at h
  refine ⟨Kleisli Monad.nonemptySetMonad.{0}, inferInstance, inferInstance,
    MarkovCategory.nonemptySetKleisli.{0}.toCopyDiscardCategory,
    fun _ _ f ↦ MarkovCategory.discard_natural f,
    ⟨_, _, MarkovCategory.nonemptySetFairCoin,
      MarkovCategory.not_deterministic_nonemptySetFairCoin⟩,
    hnotcart, ⟨fun N ↦ hnotcart ((foxTheorem_cartesian_iff_naturalComonoid _).mpr ⟨N⟩)⟩⟩

end FoxSharpnessWitnesses

end FoxTheorem

/-! ### Section 3: Store Comonad Coalgebras and Very Well-Behaved Lenses -/

section StoreComonadLenses

/-- Explicit product-exponential carrier `σ × (σ → α)` for the store comonad on `Type u`. -/
@[expose] def StoreCarrier (σ α : Type u) : Type u := σ × (σ → α)

lemma storeCarrier_def (σ α : Type u) : StoreCarrier σ α = (σ × (σ → α)) := rfl

/-- Canonical equivalence `(store σ).evalObj α ≃ StoreCarrier σ α`. -/
@[expose] def storeCarrierEquivStore (σ α : Type u) :
    (PolynomialFunctor.store σ).evalObj α ≃ StoreCarrier σ α :=
  PolynomialFunctor.evalObjStoreEquiv σ α

@[simp, grind =] lemma storeCarrierEquivStore_apply (σ α : Type u)
    (p : (PolynomialFunctor.store σ).evalObj α) :
    storeCarrierEquivStore σ α p = (p.1, p.2) := rfl

@[simp, grind =] lemma storeCarrierEquivStore_symm_apply (σ α : Type u) (p : StoreCarrier σ α) :
    (storeCarrierEquivStore σ α).symm p = ⟨p.1, p.2⟩ := rfl

/-- The comonad on `Type u` induced by `(σ × ·) ⊣ (σ → ·)` (`Types.tensorProductAdjunction σ`).
-/
noncomputable abbrev storeAdjComonad (σ : Type u) : Comonad (Type u) :=
  (Types.tensorProductAdjunction σ).toComonad

lemma storeAdjComonad_def (σ : Type u) :
    storeAdjComonad σ = (Types.tensorProductAdjunction σ).toComonad := rfl

@[simp] lemma storeAdjComonad_obj (σ α : Type u) :
    (storeAdjComonad σ).obj α = (σ × (σ ⟶ α)) := rfl

@[simp] lemma storeAdjComonad_ε_app_apply (σ α : Type u) (p : σ × (σ ⟶ α)) :
    dsimp% (storeAdjComonad σ).ε.app α p = p.2 p.1 := rfl

@[simp] lemma storeAdjComonad_δ_app_apply (σ α : Type u) (p : σ × (σ ⟶ α)) :
    dsimp% (storeAdjComonad σ).δ.app α p = (p.1, ↾fun s' ↦ (s', p.2)) := rfl

@[simp] lemma storeAdjComonad_map_apply (σ : Type u) {α β : Type u} (f : α ⟶ β)
    (p : σ × (σ ⟶ α)) : dsimp% (storeAdjComonad σ).map f p = (p.1, p.2 ≫ f) := rfl

@[simp] lemma storeComonadIsoAdjunction_hom_app_apply (σ α : Type u)
    (p : (PolynomialFunctor.storeComonad σ).obj α) :
    dsimp% (PolynomialFunctor.storeComonadIsoAdjunction σ).hom.app α p = (p.1, ↾p.2) := rfl

@[simp] lemma storeComonadIsoAdjunction_inv_app_apply (σ α : Type u) (q : σ × (σ ⟶ α)) :
    dsimp% (PolynomialFunctor.storeComonadIsoAdjunction σ).inv.app α q =
      ⟨q.1, fun s' ↦ q.2 s'⟩ := rfl

@[simp] lemma storeComonad_map_apply (σ : Type u) {α β : Type u} (f : α ⟶ β)
    (p : (PolynomialFunctor.storeComonad σ).obj α) :
    dsimp% (PolynomialFunctor.storeComonad σ).map f p = ⟨p.1, fun s' ↦ f (p.2 s')⟩ := rfl

/-- Eilenberg–Moore coalgebra structure over `PolynomialFunctor.storeComonad σ` with fixed
carrier `α : Type u`. -/
@[ext]
structure StoreCoalgStruct (σ α : Type u) : Type u where
  /-- Coalgebra structure map `α ⟶ (storeComonad σ).obj α`. -/
  str : α ⟶ (PolynomialFunctor.storeComonad σ).obj α
  /-- Eilenberg–Moore counit law `str ≫ ε = 𝟙 α`. -/
  counit : str ≫ (PolynomialFunctor.storeComonad σ).ε.app α = 𝟙 α := by cat_disch
  /-- Eilenberg–Moore coassociativity law `str ≫ δ = str ≫ T.map str`. -/
  coassoc : str ≫ (PolynomialFunctor.storeComonad σ).δ.app α =
    str ≫ (PolynomialFunctor.storeComonad σ).map str := by cat_disch

/-- Eilenberg–Moore coalgebra structure over `storeAdjComonad σ` with fixed carrier `α : Type u`. -/
@[ext]
structure StoreAdjCoalgStruct (σ α : Type u) : Type u where
  /-- Coalgebra structure map `α ⟶ (storeAdjComonad σ).obj α`. -/
  str : α ⟶ (storeAdjComonad σ).obj α
  /-- Eilenberg–Moore counit law `str ≫ ε = 𝟙 α`. -/
  counit : str ≫ (storeAdjComonad σ).ε.app α = 𝟙 α := by cat_disch
  /-- Eilenberg–Moore coassociativity law `str ≫ δ = str ≫ T.map str`. -/
  coassoc : str ≫ (storeAdjComonad σ).δ.app α =
    str ≫ (storeAdjComonad σ).map str := by cat_disch

@[reassoc]
private lemma comonadIso_hom_inv_app {C : Type u} [Category.{v} C] {T₁ T₂ : Comonad C}
    (e : T₁ ≅ T₂) (X : C) : e.hom.app X ≫ e.inv.app X = 𝟙 (T₁.obj X) :=
  congrArg (fun η : T₁ ⟶ T₁ ↦ η.app X) e.hom_inv_id

@[reassoc]
private lemma comonadIso_inv_hom_app {C : Type u} [Category.{v} C] {T₁ T₂ : Comonad C}
    (e : T₁ ≅ T₂) (X : C) : e.inv.app X ≫ e.hom.app X = 𝟙 (T₂.obj X) :=
  congrArg (fun η : T₂ ⟶ T₂ ↦ η.app X) e.inv_hom_id

private lemma comonadHom_coassoc_transport {C : Type u} [Category.{v} C] {T₁ T₂ : Comonad C}
    (e : T₁ ⟶ T₂) {α : C} (str : α ⟶ T₁.obj α)
    (h : str ≫ T₁.δ.app α = str ≫ T₁.map str) :
    (str ≫ e.app α) ≫ T₂.δ.app α = (str ≫ e.app α) ≫ T₂.map (str ≫ e.app α) := by
  rw [Category.assoc, e.app_δ α, ← Category.assoc, h, Category.assoc, e.naturality_assoc str,
    ← T₂.toFunctor.map_comp, Category.assoc]

/-- Canonical equivalence between `StoreCoalgStruct σ α` and `StoreAdjCoalgStruct σ α`
induced by `PolynomialFunctor.storeComonadIsoAdjunction σ`. -/
noncomputable def storeCoalgStructEquivAdj (σ α : Type u) :
    StoreCoalgStruct σ α ≃ StoreAdjCoalgStruct σ α where
  toFun c :=
    { str := c.str ≫ (PolynomialFunctor.storeComonadIsoAdjunction σ).hom.app α
      counit := by
        rw [Category.assoc, (PolynomialFunctor.storeComonadIsoAdjunction σ).hom.app_ε, c.counit]
      coassoc := comonadHom_coassoc_transport
        (PolynomialFunctor.storeComonadIsoAdjunction σ).hom c.str c.coassoc }
  invFun d :=
    { str := d.str ≫ (PolynomialFunctor.storeComonadIsoAdjunction σ).inv.app α
      counit := by
        rw [Category.assoc, (PolynomialFunctor.storeComonadIsoAdjunction σ).inv.app_ε, d.counit]
      coassoc := comonadHom_coassoc_transport
        (PolynomialFunctor.storeComonadIsoAdjunction σ).inv d.str d.coassoc }
  left_inv c := by
    ext : 1; dsimp only; rw [Category.assoc, comonadIso_hom_inv_app, Category.comp_id]
  right_inv d := by
    ext : 1; dsimp only; rw [Category.assoc, comonadIso_inv_hom_app, Category.comp_id]

/-- Convert a coalgebra candidate `α ⟶ (storeComonad σ).obj α` to `CartesianLens (Type u) σ α`. -/
@[expose] def storeMapToLens {σ α : Type u}
    (str : α ⟶ (PolynomialFunctor.storeComonad σ).obj α) : CartesianLens (Type u) σ α :=
  CartesianLens.mkType (fun a ↦ (str a).1) (fun p ↦ (str p.1).2 p.2)

lemma storeMapToLens_def {σ α : Type u} (str : α ⟶ (PolynomialFunctor.storeComonad σ).obj α) :
    storeMapToLens str =
      CartesianLens.mkType (fun a ↦ (str a).1) (fun p ↦ (str p.1).2 p.2) := rfl

@[simp, grind =] lemma storeMapToLens_get_apply {σ α : Type u}
    (str : α ⟶ (PolynomialFunctor.storeComonad σ).obj α) (a : α) :
    (storeMapToLens str).get a = (str a).1 := rfl

@[simp, grind =] lemma storeMapToLens_put_apply {σ α : Type u}
    (str : α ⟶ (PolynomialFunctor.storeComonad σ).obj α) (p : α ⊗ σ) :
    dsimp% (storeMapToLens str).put p = (str p.1).2 p.2 := rfl

/-- Convert `CartesianLens (Type u) σ α` to a store coalgebra candidate. -/
@[expose] def lensToStoreMap {σ α : Type u} (l : CartesianLens (Type u) σ α) :
    α ⟶ (PolynomialFunctor.storeComonad σ).obj α :=
  ↾fun a ↦ ⟨l.get a, fun s ↦ l.put (a, s)⟩

lemma lensToStoreMap_def {σ α : Type u} (l : CartesianLens (Type u) σ α) :
    lensToStoreMap l = ↾fun a ↦ ⟨l.get a, fun s ↦ l.put (a, s)⟩ := rfl

@[grind =] lemma lensToStoreMap_apply {σ α : Type u}
    (l : CartesianLens (Type u) σ α) (a : α) :
    lensToStoreMap l a = ⟨l.get a, fun s ↦ l.put (a, s)⟩ := rfl

/-- Raw bijection between store structure candidates and cartesian lenses. -/
@[expose] def storeMapEquivLens (σ α : Type u) :
    (α ⟶ (PolynomialFunctor.storeComonad σ).obj α) ≃ CartesianLens (Type u) σ α where
  toFun := storeMapToLens
  invFun := lensToStoreMap
  left_inv str := by ext a; rfl
  right_inv l := by ext a <;> rfl

@[grind =] lemma storeMapEquivLens_apply {σ α : Type u}
    (str : α ⟶ (PolynomialFunctor.storeComonad σ).obj α) :
    storeMapEquivLens σ α str = storeMapToLens str := rfl

@[grind =] lemma storeMapEquivLens_symm_apply {σ α : Type u}
    (l : CartesianLens (Type u) σ α) :
    (storeMapEquivLens σ α).symm l = lensToStoreMap l := rfl

/-- Convert an adjunction-store candidate `α ⟶ (storeAdjComonad σ).obj α` to a lens. -/
@[expose] noncomputable def storeAdjMapToLens {σ α : Type u}
    (str : α ⟶ (storeAdjComonad σ).obj α) : CartesianLens (Type u) σ α :=
  storeMapToLens (str ≫ (PolynomialFunctor.storeComonadIsoAdjunction σ).inv.app α)

/-- Convert a lens to an adjunction-store candidate `α ⟶ (storeAdjComonad σ).obj α`. -/
@[expose] noncomputable def lensToStoreAdjMap {σ α : Type u} (l : CartesianLens (Type u) σ α) :
    α ⟶ (storeAdjComonad σ).obj α :=
  lensToStoreMap l ≫ (PolynomialFunctor.storeComonadIsoAdjunction σ).hom.app α

@[simp, grind =] lemma storeAdjMapToLens_get_apply {σ α : Type u}
    (str : α ⟶ (storeAdjComonad σ).obj α) (a : α) :
    (storeAdjMapToLens str).get a = (str a).1 := rfl

@[simp, grind =] lemma storeAdjMapToLens_put_apply {σ α : Type u}
    (str : α ⟶ (storeAdjComonad σ).obj α) (p : α ⊗ σ) :
    dsimp% (storeAdjMapToLens str).put p = (show σ ⟶ α from (str p.1).2) p.2 := rfl

@[grind =] lemma lensToStoreAdjMap_apply {σ α : Type u}
    (l : CartesianLens (Type u) σ α) (a : α) :
    lensToStoreAdjMap l a = (l.get a, ↾fun s ↦ l.put (a, s)) := rfl

/-- Exact equivalence: the Eilenberg–Moore counit axiom for `str : α ⟶ (storeComonad σ).obj α`
holds iff `storeMapToLens str` satisfies `IsGetPut`. -/
theorem storeMap_counit_iff_isGetPut {σ α : Type u}
    (str : α ⟶ (PolynomialFunctor.storeComonad σ).obj α) :
    str ≫ (PolynomialFunctor.storeComonad σ).ε.app α = 𝟙 α ↔ (storeMapToLens str).IsGetPut := by
  rw [CartesianLens.isGetPut_type_iff]
  exact ⟨fun h a ↦ congrArg (fun f : α ⟶ α ↦ f a) h, fun h ↦ by ext a; exact h a⟩

/-- Exact equivalence: the Eilenberg–Moore coassociativity axiom for
`str : α ⟶ (storeComonad σ).obj α` holds iff `storeMapToLens str` satisfies `IsPutGet` and
`IsPutPut`. -/
theorem storeMap_coassoc_iff_isPutGet_and_isPutPut {σ α : Type u}
    (str : α ⟶ (PolynomialFunctor.storeComonad σ).obj α) :
    str ≫ (PolynomialFunctor.storeComonad σ).δ.app α =
        str ≫ (PolynomialFunctor.storeComonad σ).map str ↔
      (storeMapToLens str).IsPutGet ∧ (storeMapToLens str).IsPutPut := by
  rw [CartesianLens.isPutGet_type_iff, CartesianLens.isPutPut_type_iff]
  constructor
  · intro h; refine ⟨fun a s ↦ ?_, fun a s₁ s₂ ↦ ?_⟩
    · have ha := congrArg (fun f ↦ (f a).2 s) h; dsimp at ha
      exact (congrArg Sigma.fst ha).symm
    · have ha := congrArg (fun f ↦ (f a).2 s₁) h; dsimp at ha
      have hfun : (str a).2 = (str ((str a).2 s₁)).2 := eq_of_heq (Sigma.ext_iff.mp ha).2
      exact (congrFun hfun s₂).symm
  · rintro ⟨hpg, hpp⟩; ext a; dsimp
    refine Sigma.ext rfl (heq_of_eq (funext fun s₁ ↦ ?_))
    exact Sigma.ext (hpg a s₁).symm (heq_of_eq (funext fun s₂ ↦ (hpp a s₁ s₂).symm))

/-- Dual lens-first form of `storeMap_counit_iff_isGetPut`. -/
theorem lensToStoreMap_counit_iff_isGetPut {σ α : Type u} (l : CartesianLens (Type u) σ α) :
    lensToStoreMap l ≫ (PolynomialFunctor.storeComonad σ).ε.app α = 𝟙 α ↔ l.IsGetPut := by
  have heq : storeMapToLens (lensToStoreMap l) = l := (storeMapEquivLens σ α).right_inv l
  simpa [heq] using storeMap_counit_iff_isGetPut (lensToStoreMap l)

/-- Dual lens-first form of `storeMap_coassoc_iff_isPutGet_and_isPutPut`. -/
theorem lensToStoreMap_coassoc_iff_isPutGet_and_isPutPut {σ α : Type u}
    (l : CartesianLens (Type u) σ α) :
    lensToStoreMap l ≫ (PolynomialFunctor.storeComonad σ).δ.app α =
        lensToStoreMap l ≫ (PolynomialFunctor.storeComonad σ).map (lensToStoreMap l) ↔
      l.IsPutGet ∧ l.IsPutPut := by
  have heq : storeMapToLens (lensToStoreMap l) = l := (storeMapEquivLens σ α).right_inv l
  simpa [heq] using storeMap_coassoc_iff_isPutGet_and_isPutPut (lensToStoreMap l)

/-- Adjunction-comonad version: `counit` holds for `storeAdjComonad σ` iff `IsGetPut`. -/
theorem storeAdjMap_counit_iff_isGetPut {σ α : Type u} (str : α ⟶ (storeAdjComonad σ).obj α) :
    str ≫ (storeAdjComonad σ).ε.app α = 𝟙 α ↔ (storeAdjMapToLens str).IsGetPut := by
  rw [storeAdjMapToLens, ← storeMap_counit_iff_isGetPut, Category.assoc,
    (PolynomialFunctor.storeComonadIsoAdjunction σ).inv.app_ε]

/-- Adjunction-comonad version: `coassoc` holds for `storeAdjComonad σ` iff
`IsPutGet ∧ IsPutPut`. -/
theorem storeAdjMap_coassoc_iff_isPutGet_and_isPutPut {σ α : Type u}
    (str : α ⟶ (storeAdjComonad σ).obj α) :
    str ≫ (storeAdjComonad σ).δ.app α = str ≫ (storeAdjComonad σ).map str ↔
      (storeAdjMapToLens str).IsPutGet ∧ (storeAdjMapToLens str).IsPutPut := by
  let e := PolynomialFunctor.storeComonadIsoAdjunction σ
  rw [storeAdjMapToLens, ← storeMap_coassoc_iff_isPutGet_and_isPutPut]
  refine ⟨fun h ↦ comonadHom_coassoc_transport e.inv str h, fun h ↦ ?_⟩
  simpa only [Category.assoc, comonadIso_inv_hom_app, comonadIso_inv_hom_app_assoc,
    Category.comp_id] using comonadHom_coassoc_transport e.hom (str ≫ e.inv.app α) h

/-- **O'Connor's bijection**: Eilenberg–Moore coalgebra structures on `α` for
`PolynomialFunctor.storeComonad σ` are in bijection with very well-behaved lenses
`CartesianLens (Type u) σ α`. -/
def storeComonadCoalgebraEquivLawfulLens (σ α : Type u) :
    StoreCoalgStruct σ α ≃ { l : CartesianLens (Type u) σ α // l.IsVeryWellBehaved } where
  toFun c :=
    ⟨storeMapToLens c.str, by
      rw [CartesianLens.isVeryWellBehaved_iff]
      have hgp := (storeMap_counit_iff_isGetPut c.str).mp c.counit
      have hpp := (storeMap_coassoc_iff_isPutGet_and_isPutPut c.str).mp c.coassoc
      exact ⟨hpp.1, hgp, hpp.2⟩⟩
  invFun l :=
    { str := lensToStoreMap l.1
      counit := (lensToStoreMap_counit_iff_isGetPut l.1).mpr l.2.toIsGetPut
      coassoc := (lensToStoreMap_coassoc_iff_isPutGet_and_isPutPut l.1).mpr
        ⟨l.2.toIsPutGet, l.2.toIsPutPut⟩ }
  left_inv c := by ext a; rfl
  right_inv l := by ext a <;> rfl

/-- **O'Connor's bijection (adjunction form)** for `storeAdjComonad σ`. -/
noncomputable def storeAdjComonadCoalgebraEquivLawfulLens (σ α : Type u) :
    StoreAdjCoalgStruct σ α ≃ { l : CartesianLens (Type u) σ α // l.IsVeryWellBehaved } :=
  (storeCoalgStructEquivAdj σ α).symm.trans (storeComonadCoalgebraEquivLawfulLens σ α)

/-- Category of very well-behaved cartesian lenses with fixed view `σ : Type u`. -/
structure LawfulLensOver (σ : Type u) : Type (u + 1) where
  /-- The underlying state space. -/
  state : Type u
  /-- The cartesian lens with view `σ` and global state `state`. -/
  lens : CartesianLens (Type u) σ state
  /-- Witness that `lens` is very well-behaved (`IsPutGet`, `IsGetPut`, `IsPutPut`). -/
  [lawful : lens.IsVeryWellBehaved]

attribute [instance] LawfulLensOver.lawful

namespace LawfulLensOver

/-- Morphisms in `LawfulLensOver σ`: state maps commuting with both `get` and `put`. -/
@[ext]
structure Hom {σ : Type u} (L₁ L₂ : LawfulLensOver σ) : Type u where
  /-- The underlying state morphism `L₁.state ⟶ L₂.state`. -/
  hom : L₁.state ⟶ L₂.state
  /-- Compatibility with `get`: `hom ≫ L₂.lens.get = L₁.lens.get`. -/
  get_comp : hom ≫ L₂.lens.get = L₁.lens.get := by cat_disch
  /-- Compatibility with `put`: `L₁.lens.put ≫ hom = (hom ▷ σ) ≫ L₂.lens.put`. -/
  put_comp : L₁.lens.put ≫ hom = (hom ▷ σ) ≫ L₂.lens.put := by cat_disch

attribute [reassoc (attr := simp)] Hom.get_comp Hom.put_comp

/-- Identity morphism in `LawfulLensOver σ`. -/
@[expose] def Hom.id {σ : Type u} (L : LawfulLensOver σ) : Hom L L where hom := 𝟙 L.state

/-- Composition of morphisms in `LawfulLensOver σ`. -/
@[expose] def Hom.comp {σ : Type u} {L₁ L₂ L₃ : LawfulLensOver σ}
    (f : Hom L₁ L₂) (g : Hom L₂ L₃) : Hom L₁ L₃ where
  hom := f.hom ≫ g.hom
  put_comp := by
    rw [← Category.assoc, f.put_comp, Category.assoc, g.put_comp, ← comp_whiskerRight_assoc]

@[instance_reducible]
instance instCategory (σ : Type u) : Category.{u, u + 1} (LawfulLensOver σ) where
  Hom := Hom
  id := Hom.id
  comp := Hom.comp
  id_comp _ := Hom.ext (Category.id_comp _)
  comp_id _ := Hom.ext (Category.comp_id _)
  assoc _ _ _ := Hom.ext (Category.assoc _ _ _)

@[simp] lemma id_hom {σ : Type u} (L : LawfulLensOver σ) : (𝟙 L : L ⟶ L).hom = 𝟙 L.state := rfl

@[simp] lemma comp_hom {σ : Type u} {L₁ L₂ L₃ : LawfulLensOver σ}
    (f : L₁ ⟶ L₂) (g : L₂ ⟶ L₃) : (f ≫ g).hom = f.hom ≫ g.hom := rfl

@[ext] lemma hom_ext {σ : Type u} {L₁ L₂ : LawfulLensOver σ} {f g : L₁ ⟶ L₂}
    (h : f.hom = g.hom) : f = g := Hom.ext h

/-- Construct an isomorphism in `LawfulLensOver σ` from a state isomorphism commuting with
`get` and `put`. -/
def isoMk {σ : Type u} {L₁ L₂ : LawfulLensOver σ} (e : L₁.state ≅ L₂.state)
    (hget : e.hom ≫ L₂.lens.get = L₁.lens.get := by cat_disch)
    (hput : L₁.lens.put ≫ e.hom = (e.hom ▷ σ) ≫ L₂.lens.put := by cat_disch) : L₁ ≅ L₂ where
  hom := { hom := e.hom }
  inv :=
    { hom := e.inv
      get_comp := by rw [e.inv_comp_eq, hget]
      put_comp := by
        rw [e.comp_inv_eq, Category.assoc, hput, ← comp_whiskerRight_assoc, e.inv_hom_id,
          id_whiskerRight, Category.id_comp] }

/-- Forgetful functor `LawfulLensOver σ ⥤ Type u` projecting out the state space. -/
@[expose] def forget (σ : Type u) : LawfulLensOver σ ⥤ Type u where
  obj L := L.state
  map f := f.hom

@[simp] lemma forget_obj {σ : Type u} (L : LawfulLensOver σ) : (forget σ).obj L = L.state := rfl

@[simp] lemma forget_map {σ : Type u} {L₁ L₂ : LawfulLensOver σ} (f : L₁ ⟶ L₂) :
    (forget σ).map f = f.hom := rfl

instance instFaithfulForget (σ : Type u) : (forget σ).Faithful where
  map_injective h := hom_ext h

end LawfulLensOver

/-- **Categorical O'Connor equivalence**: `Comonad.Coalgebra (storeComonad σ) ≌ LawfulLensOver σ`,
compatibly with the forgetful functors to `Type u`. -/
@[expose] def storeComonadCoalgebraEquivLawfulLensOver (σ : Type u) :
    Comonad.Coalgebra (PolynomialFunctor.storeComonad σ) ≌ LawfulLensOver σ where
  functor :=
    { obj := fun c ↦
        { state := c.A
          lens := storeMapToLens c.a
          lawful := by
            rw [CartesianLens.isVeryWellBehaved_iff]
            have hgp := (storeMap_counit_iff_isGetPut c.a).mp c.counit
            have hpp := (storeMap_coassoc_iff_isPutGet_and_isPutPut c.a).mp c.coassoc
            exact ⟨hpp.1, hgp, hpp.2⟩ }
      map := fun {c₁ c₂} φ ↦
        { hom := φ.f
          get_comp := by ext a; exact (congrArg (fun g ↦ (g a).1) φ.h).symm
          put_comp := by
            ext ⟨a, s⟩
            have ha := congrArg (fun g ↦ g a) φ.h; dsimp at ha
            have hfun : (fun s' ↦ φ.f ((c₁.a a).2 s')) = (c₂.a (φ.f a)).2 :=
              eq_of_heq (Sigma.ext_iff.mp ha).2
            exact congrFun hfun s } }
  inverse :=
    { obj := fun L ↦
        { A := L.state
          a := lensToStoreMap L.lens
          counit := (lensToStoreMap_counit_iff_isGetPut L.lens).mpr L.lawful.toIsGetPut
          coassoc := (lensToStoreMap_coassoc_iff_isPutGet_and_isPutPut L.lens).mpr
            ⟨L.lawful.toIsPutGet, L.lawful.toIsPutPut⟩ }
      map := fun {L₁ L₂} ψ ↦
        { f := ψ.hom
          h := by
            ext a; dsimp
            refine Sigma.ext ?_ (heq_of_eq (funext fun s ↦ ?_))
            · exact (congrArg (fun g : L₁.state ⟶ σ ↦ g a) ψ.get_comp).symm
            · exact congrArg (fun g : L₁.state ⊗ σ ⟶ L₂.state ↦ g (a, s)) ψ.put_comp } }
  unitIso := NatIso.ofComponents fun c ↦ Comonad.Coalgebra.isoMk (Iso.refl c.A) (by ext a; rfl)
  counitIso := NatIso.ofComponents fun L ↦ LawfulLensOver.isoMk (Iso.refl L.state)
    (by ext a; rfl) (by ext ⟨a, s⟩; rfl)

@[simp] theorem storeComonadCoalgebraEquivLawfulLensOver_comp_forget (σ : Type u) :
    (storeComonadCoalgebraEquivLawfulLensOver σ).functor ⋙ LawfulLensOver.forget σ =
      Comonad.forget (PolynomialFunctor.storeComonad σ) := rfl

@[simp] theorem storeComonadCoalgebraEquivLawfulLensOver_inverse_comp_forget (σ : Type u) :
    (storeComonadCoalgebraEquivLawfulLensOver σ).inverse ⋙
        Comonad.forget (PolynomialFunctor.storeComonad σ) = LawfulLensOver.forget σ := rfl

/-- Adjunction-comonad categorical equivalence:
`Comonad.Coalgebra (storeAdjComonad σ) ≌ LawfulLensOver σ`. -/
noncomputable def storeAdjComonadCoalgebraEquivLawfulLensOver (σ : Type u) :
    Comonad.Coalgebra (storeAdjComonad σ) ≌ LawfulLensOver σ :=
  (Comonad.coalgebraEquivOfIsoComonads
    (PolynomialFunctor.storeComonadIsoAdjunction σ).symm).trans
    (storeComonadCoalgebraEquivLawfulLensOver σ)

section StoreWitnesses

/-- Positive witness: first-coordinate projection lens on `Bool × ℕ` as a very well-behaved
`LawfulLensOver Bool` and Eilenberg–Moore `StoreCoalgStruct Bool (Bool × ℕ)`. -/
@[expose] def boolNatFstLens : CartesianLens Type Bool (Bool × ℕ) :=
  CartesianLens.fstProj Bool ℕ

instance instIsVeryWellBehavedBoolNatFstLens : boolNatFstLens.IsVeryWellBehaved :=
  CartesianLens.instIsVeryWellBehavedFstProj Bool ℕ

/-- Store coalgebra structure associated to `boolNatFstLens`. -/
def boolNatFstStoreCoalg : StoreCoalgStruct Bool (Bool × ℕ) :=
  (storeComonadCoalgebraEquivLawfulLens Bool (Bool × ℕ)).symm ⟨boolNatFstLens, inferInstance⟩

/-- `LawfulLensOver Bool` object wrapping `boolNatFstLens`. -/
def boolNatFstLawfulLensOver : LawfulLensOver Bool := ⟨Bool × ℕ, boolNatFstLens⟩

theorem boolNatFst_nondegenerate :
    Nontrivial Bool ∧ Nontrivial (Bool × ℕ) ∧
      boolNatFstStoreCoalg.str (false, 7) = ⟨false, fun b ↦ (b, 7)⟩ :=
  ⟨inferInstance, inferInstance, rfl⟩

/-- Negative sharpness witness 1 (`PutGet`-only lens): `CartesianLens.counterBumpLens` fails
both `counit` and `coassoc` of `PolynomialFunctor.storeComonad Bool`. -/
theorem counterBump_putGetOnly_fails_counit_and_coassoc :
    CartesianLens.counterBumpLens.IsPutGet ∧
      (¬ lensToStoreMap CartesianLens.counterBumpLens ≫
          (PolynomialFunctor.storeComonad Bool).ε.app (ℕ × Bool) = 𝟙 (ℕ × Bool)) ∧
      (¬ lensToStoreMap CartesianLens.counterBumpLens ≫
          (PolynomialFunctor.storeComonad Bool).δ.app (ℕ × Bool) =
        lensToStoreMap CartesianLens.counterBumpLens ≫
          (PolynomialFunctor.storeComonad Bool).map
            (lensToStoreMap CartesianLens.counterBumpLens)) := by
  refine ⟨inferInstance, ?_, ?_⟩
  · rw [lensToStoreMap_counit_iff_isGetPut]; exact CartesianLens.not_isGetPut_counterBumpLens
  · rw [lensToStoreMap_coassoc_iff_isPutGet_and_isPutPut]
    exact fun h ↦ CartesianLens.not_isPutPut_counterBumpLens h.2

/-- A concrete `GetPut`-only lens on `Bool` / `ℕ × Bool`. -/
@[expose] def getPutOnlyCounterLens : CartesianLens Type Bool (ℕ × Bool) :=
  CartesianLens.mkType _root_.Prod.snd
    (fun sv ↦ (if sv.2 == sv.1.2 then sv.1.1 else sv.1.1 + 1, sv.1.2))

@[simp, grind =] lemma getPutOnlyCounterLens_get_apply (s : ℕ × Bool) :
    getPutOnlyCounterLens.get s = s.2 := rfl

@[simp, grind =] lemma getPutOnlyCounterLens_put_apply (sv : (ℕ × Bool) ⊗ Bool) :
    dsimp% getPutOnlyCounterLens.put sv =
      (if sv.2 == sv.1.2 then sv.1.1 else sv.1.1 + 1, sv.1.2) := rfl

instance instIsGetPutGetPutOnlyCounterLens : getPutOnlyCounterLens.IsGetPut := by
  rw [CartesianLens.isGetPut_type_iff]; rintro ⟨n, b⟩; simp

theorem not_isPutGet_getPutOnlyCounterLens : ¬ getPutOnlyCounterLens.IsPutGet := by
  rw [CartesianLens.isPutGet_type_iff]; exact fun h ↦ Bool.noConfusion (h (0, false) true)

theorem not_isPutPut_getPutOnlyCounterLens : ¬ getPutOnlyCounterLens.IsPutPut := by
  rw [CartesianLens.isPutPut_type_iff]
  exact fun h ↦ Nat.succ_ne_zero 0 (congrArg _root_.Prod.fst (h (0, false) true false))

/-- Negative sharpness witness 2 (`GetPut`-only lens): `getPutOnlyCounterLens` satisfies
`counit` yet fails `coassoc` of `storeComonad Bool`. -/
theorem getPutOnly_satisfies_counit_fails_coassoc :
    getPutOnlyCounterLens.IsGetPut ∧
      (lensToStoreMap getPutOnlyCounterLens ≫
          (PolynomialFunctor.storeComonad Bool).ε.app (ℕ × Bool) = 𝟙 (ℕ × Bool)) ∧
      (¬ lensToStoreMap getPutOnlyCounterLens ≫
          (PolynomialFunctor.storeComonad Bool).δ.app (ℕ × Bool) =
        lensToStoreMap getPutOnlyCounterLens ≫
          (PolynomialFunctor.storeComonad Bool).map (lensToStoreMap getPutOnlyCounterLens)) := by
  refine ⟨inferInstance, (lensToStoreMap_counit_iff_isGetPut _).mpr inferInstance, ?_⟩
  rw [lensToStoreMap_coassoc_iff_isPutGet_and_isPutPut]
  exact fun h ↦ not_isPutGet_getPutOnlyCounterLens h.1

/-- Negative sharpness witness 3 (`PutGet ∧ PutPut` without `GetPut`):
`CartesianLens.resetCounterLens` satisfies `coassoc` of `storeComonad Bool` yet fails `counit`.
-/
theorem resetCounter_satisfies_coassoc_fails_counit :
    (lensToStoreMap CartesianLens.resetCounterLens ≫
        (PolynomialFunctor.storeComonad Bool).δ.app (ℕ × Bool) =
      lensToStoreMap CartesianLens.resetCounterLens ≫
        (PolynomialFunctor.storeComonad Bool).map
          (lensToStoreMap CartesianLens.resetCounterLens)) ∧
      (¬ lensToStoreMap CartesianLens.resetCounterLens ≫
          (PolynomialFunctor.storeComonad Bool).ε.app (ℕ × Bool) = 𝟙 (ℕ × Bool)) := by
  refine ⟨(lensToStoreMap_coassoc_iff_isPutGet_and_isPutPut _).mpr
      ⟨inferInstance, inferInstance⟩, ?_⟩
  rw [lensToStoreMap_counit_iff_isGetPut]; exact CartesianLens.not_isGetPut_resetCounterLens

end StoreWitnesses

end StoreComonadLenses

end PaperLib.Data.Prod.StoreComonadLens
