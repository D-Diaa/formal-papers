module

public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Basic
public import Mathlib.Order.Heyting.Hom

import Mathlib.CategoryTheory.Limits.Types.Pullbacks
import Mathlib.Tactic.TFAE

/-!
# Lawvere Hyperdoctrines, Frobenius Reciprocity, and Internal Equality

This module develops Lawvere's axiomatic theory of first-order hyperdoctrines over an arbitrary
category `C`. From Heyting-algebra fibers `P.fiber X`, contravariant monotone substitution
`P.reindex f : P.fiber Y →o P.fiber X`, and quantifier Galois connections
`P.existsQuant f ⊣ P.reindex f ⊣ P.forallQuant f`, we derive bounded-lattice preservation,
quantifier functoriality, the unconditional universal-implication law, adjoint mate duality of
existential and universal Beck–Chevalley squares, Lawvere's three-way equivalence for Frobenius
reciprocity, internal equality `P.lawvereEq X` with Leibniz indiscernibility, quantifier
elimination, and transitivity over any `CartesianMonoidalCategory C`, and nontrivial classical,
intuitionistic Kripke, and non-Frobenius models.

## Main declarations

- `CategoryTheory.Hyperdoctrine`: Lawvere first-order hyperdoctrine over a category `C`.
- `CategoryTheory.Hyperdoctrine.SatisfiesFrobenius`, `CategoryTheory.Hyperdoctrine.HasFrobenius`,
  `CategoryTheory.Hyperdoctrine.HasExistentialBeckChevalley`,
  `CategoryTheory.Hyperdoctrine.HasUniversalBeckChevalley`,
  `CategoryTheory.Hyperdoctrine.HasPullbackBeckChevalley`: Frobenius reciprocity and existential,
  universal, and pullback Beck–Chevalley predicates.
- `CategoryTheory.Hyperdoctrine.reindexBoundedLatticeHom`,
  `CategoryTheory.Hyperdoctrine.reindexIsoOrderIso`,
  `CategoryTheory.Hyperdoctrine.forallQuant_himp_left`,
  `CategoryTheory.Hyperdoctrine.hasExistentialBeckChevalley_iff_hasUniversalBeckChevalley`,
  `CategoryTheory.Hyperdoctrine.HasPullbackBeckChevalley.reindex_forallQuant`: bounded-lattice
  promotion, order-isomorphism action, universal-implication law, and Beck–Chevalley mate duality.
- `CategoryTheory.Hyperdoctrine.satisfiesFrobenius_iff_map_himp`,
  `CategoryTheory.Hyperdoctrine.satisfiesFrobenius_iff_forallQuant_himp`,
  `CategoryTheory.Hyperdoctrine.satisfiesFrobenius_tfae`,
  `CategoryTheory.Hyperdoctrine.SatisfiesFrobenius.reindexHeytingHom`: Lawvere's three-way
  equivalence and bundled `HeytingHom` promotion.
- `CategoryTheory.Hyperdoctrine.lawvereEq`,
  `CategoryTheory.Hyperdoctrine.isPullback_diag_whiskerRight`,
  `CategoryTheory.Hyperdoctrine.lawvereEq_leibniz`,
  `CategoryTheory.Hyperdoctrine.existsQuant_fst_lawvereEq_inf_snd`,
  `CategoryTheory.Hyperdoctrine.forallQuant_fst_lawvereEq_himp_snd`,
  `CategoryTheory.Hyperdoctrine.lawvereEq_trans_of_local`,
  `CategoryTheory.Hyperdoctrine.lawvereEq_trans`: Lawvere equality, Leibniz indiscernibility,
  quantifier elimination, and internal transitivity.
- `CategoryTheory.Hyperdoctrine.powerSetHyperdoctrine`, `CategoryTheory.KripkeUpperSet`,
  `CategoryTheory.Hyperdoctrine.kripkeHyperdoctrine`,
  `CategoryTheory.Hyperdoctrine.nonFrobeniusFin3Hyperdoctrine`: classical Boolean, intuitionistic
  Kripke, and non-Frobenius hyperdoctrine models and nontrivial separation witnesses.
-/

@[expose] public section

namespace CategoryTheory

open Limits MonoidalCategory CartesianMonoidalCategory

universe w v u

/-- A Lawvere first-order hyperdoctrine over a category `C`: an assignment of a Heyting algebra
`fiber X` to every object `X : C`, contravariant monotone substitution maps
`reindex f : fiber Y →o fiber X` respecting identities and composition, and existential and
universal quantifiers `existsQuant f` and `forallQuant f` forming Galois connections
`existsQuant f ⊣ reindex f ⊣ forallQuant f`. -/
structure Hyperdoctrine (C : Type u) [Category.{v} C] : Type (max u v (w + 1)) where
  /-- The fiber of formulas (or predicates) over an object `X : C`. -/
  fiber : C → Type w
  /-- Each fiber `fiber X` carries a Heyting algebra structure. -/
  [instHeytingAlgebra : ∀ X, HeytingAlgebra (fiber X)]
  /-- Contravariant monotone substitution (reindexing) along a morphism `f : X ⟶ Y`. -/
  reindex : ∀ {X Y : C}, (X ⟶ Y) → (fiber Y →o fiber X)
  /-- Reindexing along an identity morphism acts as the identity on each fiber. -/
  reindex_id : ∀ (X : C) (φ : fiber X), reindex (𝟙 X) φ = φ
  /-- Reindexing is contravariantly functorial on composable morphisms `f ≫ g`. -/
  reindex_comp : ∀ {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) (φ : fiber Z),
    reindex (f ≫ g) φ = reindex f (reindex g φ)
  /-- Existential quantification `∃_f : fiber X → fiber Y` along a morphism `f : X ⟶ Y`. -/
  existsQuant : ∀ {X Y : C}, (X ⟶ Y) → (fiber X → fiber Y)
  /-- Existential quantification is left Galois adjoint to substitution `reindex f`. -/
  gc_exists : ∀ {X Y : C} (f : X ⟶ Y), GaloisConnection (existsQuant f) (reindex f)
  /-- Universal quantification `∀_f : fiber X → fiber Y` along a morphism `f : X ⟶ Y`. -/
  forallQuant : ∀ {X Y : C}, (X ⟶ Y) → (fiber X → fiber Y)
  /-- Universal quantification is right Galois adjoint to substitution `reindex f`. -/
  gc_forall : ∀ {X Y : C} (f : X ⟶ Y), GaloisConnection (reindex f) (forallQuant f)

attribute [instance] Hyperdoctrine.instHeytingAlgebra
attribute [simp, grind =] Hyperdoctrine.reindex_id Hyperdoctrine.reindex_comp

namespace Hyperdoctrine

section BasicAPI

variable {C : Type u} [Category.{v} C] (P : Hyperdoctrine.{w} C)

/-- Reindexing along `𝟙 X` equals `OrderHom.id` as an order homomorphism. -/
lemma reindex_id_hom (X : C) : P.reindex (𝟙 X) = OrderHom.id := by ext φ; exact P.reindex_id X φ

/-- Reindexing along `f ≫ g` equals the composite order homomorphism `(P.reindex f).comp
(P.reindex g)`. -/
lemma reindex_comp_hom {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    P.reindex (f ≫ g) = (P.reindex f).comp (P.reindex g) := by ext φ; exact P.reindex_comp f g φ

/-- Galois adjunction characterization `P.existsQuant f φ ≤ ψ ↔ φ ≤ P.reindex f ψ`. -/
@[simp, grind =]
lemma existsQuant_le_iff {X Y : C} (f : X ⟶ Y) (φ : P.fiber X) (ψ : P.fiber Y) :
    P.existsQuant f φ ≤ ψ ↔ φ ≤ P.reindex f ψ := P.gc_exists f φ ψ

/-- Galois adjunction characterization `ψ ≤ P.forallQuant f φ ↔ P.reindex f ψ ≤ φ`. -/
@[simp, grind =]
lemma le_forallQuant_iff {X Y : C} (f : X ⟶ Y) (ψ : P.fiber Y) (φ : P.fiber X) :
    ψ ≤ P.forallQuant f φ ↔ P.reindex f ψ ≤ φ := (P.gc_forall f ψ φ).symm

/-- A morphism `f : X ⟶ Y` satisfies Frobenius reciprocity in `P` if existential quantification
commutes with meet against reindexed formulas:
`P.existsQuant f (φ ⊓ P.reindex f ψ) = P.existsQuant f φ ⊓ ψ`. -/
def SatisfiesFrobenius {X Y : C} (f : X ⟶ Y) : Prop :=
  ∀ (φ : P.fiber X) (ψ : P.fiber Y), P.existsQuant f (φ ⊓ P.reindex f ψ) = P.existsQuant f φ ⊓ ψ

/-- Definitional unfolding of `P.SatisfiesFrobenius f`. -/
lemma satisfiesFrobenius_def {X Y : C} (f : X ⟶ Y) :
    P.SatisfiesFrobenius f =
      ∀ (φ : P.fiber X) (ψ : P.fiber Y),
        P.existsQuant f (φ ⊓ P.reindex f ψ) = P.existsQuant f φ ⊓ ψ := rfl

/-- Characterization of `P.SatisfiesFrobenius f` by the Frobenius identity. -/
@[simp, grind =]
lemma satisfiesFrobenius_iff {X Y : C} {f : X ⟶ Y} :
    P.SatisfiesFrobenius f ↔
      ∀ (φ : P.fiber X) (ψ : P.fiber Y),
        P.existsQuant f (φ ⊓ P.reindex f ψ) = P.existsQuant f φ ⊓ ψ := Iff.rfl

/-- A hyperdoctrine `P` has Frobenius reciprocity if every morphism in `C` satisfies
`P.SatisfiesFrobenius`. -/
def HasFrobenius : Prop := ∀ ⦃X Y : C⦄ (f : X ⟶ Y), P.SatisfiesFrobenius f

/-- Definitional unfolding of `P.HasFrobenius`. -/
lemma hasFrobenius_def : P.HasFrobenius = ∀ ⦃X Y : C⦄ (f : X ⟶ Y), P.SatisfiesFrobenius f := rfl

/-- Characterization of `P.HasFrobenius` by `P.SatisfiesFrobenius` on every morphism. -/
@[simp, grind =]
lemma hasFrobenius_iff : P.HasFrobenius ↔ ∀ ⦃X Y : C⦄ (f : X ⟶ Y), P.SatisfiesFrobenius f :=
  Iff.rfl

/-- A commutative square `sq : CommSq g' f' f g` (`g' ≫ f = f' ≫ g`) satisfies the existential
Beck–Chevalley condition in `P` if `P.reindex g (P.existsQuant f φ) =
P.existsQuant f' (P.reindex g' φ)` for all `φ : P.fiber X`. -/
structure HasExistentialBeckChevalley {W X Y' Y : C} {g' : W ⟶ X} {f' : W ⟶ Y'} {f : X ⟶ Y}
    {g : Y' ⟶ Y} (sq : CommSq g' f' f g) : Prop where
  /-- Commutation of substitution along `g` with existential quantification along `f`. -/
  reindex_existsQuant :
    ∀ φ : P.fiber X, P.reindex g (P.existsQuant f φ) = P.existsQuant f' (P.reindex g' φ)

/-- Characterization of `P.HasExistentialBeckChevalley sq` by pointwise commutation of reindexing
and existential quantification. -/
@[simp, grind =]
lemma hasExistentialBeckChevalley_iff {W X Y' Y : C} {g' : W ⟶ X} {f' : W ⟶ Y'} {f : X ⟶ Y}
    {g : Y' ⟶ Y} {sq : CommSq g' f' f g} :
    P.HasExistentialBeckChevalley sq ↔
      ∀ φ : P.fiber X, P.reindex g (P.existsQuant f φ) = P.existsQuant f' (P.reindex g' φ) :=
  ⟨fun h ↦ h.reindex_existsQuant, fun h ↦ ⟨h⟩⟩

/-- A commutative square `sq : CommSq g' f' f g` (`g' ≫ f = f' ≫ g`) satisfies the universal
Beck–Chevalley condition in `P` if `P.reindex f (P.forallQuant g ψ) =
P.forallQuant g' (P.reindex f' ψ)` for all `ψ : P.fiber Y'`. -/
structure HasUniversalBeckChevalley {W X Y' Y : C} {g' : W ⟶ X} {f' : W ⟶ Y'} {f : X ⟶ Y}
    {g : Y' ⟶ Y} (sq : CommSq g' f' f g) : Prop where
  /-- Commutation of substitution along `f` with universal quantification along `g`. -/
  reindex_forallQuant :
    ∀ ψ : P.fiber Y', P.reindex f (P.forallQuant g ψ) = P.forallQuant g' (P.reindex f' ψ)

/-- Characterization of `P.HasUniversalBeckChevalley sq` by pointwise commutation of reindexing
and universal quantification. -/
@[simp, grind =]
lemma hasUniversalBeckChevalley_iff {W X Y' Y : C} {g' : W ⟶ X} {f' : W ⟶ Y'} {f : X ⟶ Y}
    {g : Y' ⟶ Y} {sq : CommSq g' f' f g} :
    P.HasUniversalBeckChevalley sq ↔
      ∀ ψ : P.fiber Y', P.reindex f (P.forallQuant g ψ) = P.forallQuant g' (P.reindex f' ψ) :=
  ⟨fun h ↦ h.reindex_forallQuant, fun h ↦ ⟨h⟩⟩

/-- A hyperdoctrine `P` has pullback Beck–Chevalley if every pullback square in `C` satisfies the
existential Beck–Chevalley condition in `P`. -/
def HasPullbackBeckChevalley : Prop :=
  ∀ ⦃W X Y' Y : C⦄ {g' : W ⟶ X} {f' : W ⟶ Y'} {f : X ⟶ Y} {g : Y' ⟶ Y}
    (h : IsPullback g' f' f g), P.HasExistentialBeckChevalley h.toCommSq

/-- Definitional unfolding of `P.HasPullbackBeckChevalley`. -/
lemma hasPullbackBeckChevalley_def :
    P.HasPullbackBeckChevalley =
      ∀ ⦃W X Y' Y : C⦄ {g' : W ⟶ X} {f' : W ⟶ Y'} {f : X ⟶ Y} {g : Y' ⟶ Y}
        (h : IsPullback g' f' f g), P.HasExistentialBeckChevalley h.toCommSq := rfl

/-- Characterization of `P.HasPullbackBeckChevalley` by existential Beck–Chevalley on every
pullback square. -/
@[simp, grind =]
lemma hasPullbackBeckChevalley_iff :
    P.HasPullbackBeckChevalley ↔
      ∀ ⦃W X Y' Y : C⦄ {g' : W ⟶ X} {f' : W ⟶ Y'} {f : X ⟶ Y} {g : Y' ⟶ Y}
        (h : IsPullback g' f' f g), P.HasExistentialBeckChevalley h.toCommSq := Iff.rfl

end BasicAPI

section LatticeAndBeckChevalley

variable {C : Type u} [Category.{v} C] (P : Hyperdoctrine.{w} C)

/-- Because `P.reindex f` is right adjoint to `P.existsQuant f`, it preserves `⊤`. -/
@[simp, grind =]
theorem reindex_top {X Y : C} (f : X ⟶ Y) : P.reindex f ⊤ = ⊤ := (P.gc_exists f).u_top

/-- Because `P.reindex f` is left adjoint to `P.forallQuant f`, it preserves `⊥`. -/
@[simp, grind =]
theorem reindex_bot {X Y : C} (f : X ⟶ Y) : P.reindex f ⊥ = ⊥ := (P.gc_forall f).l_bot

/-- Because `P.reindex f` is right adjoint to `P.existsQuant f`, it preserves binary meets `⊓`. -/
@[simp, grind =]
theorem reindex_inf {X Y : C} (f : X ⟶ Y) (φ ψ : P.fiber Y) :
    P.reindex f (φ ⊓ ψ) = P.reindex f φ ⊓ P.reindex f ψ := (P.gc_exists f).u_inf

/-- Because `P.reindex f` is left adjoint to `P.forallQuant f`, it preserves binary joins `⊔`. -/
@[simp, grind =]
theorem reindex_sup {X Y : C} (f : X ⟶ Y) (φ ψ : P.fiber Y) :
    P.reindex f (φ ⊔ ψ) = P.reindex f φ ⊔ P.reindex f ψ := (P.gc_forall f).l_sup

/-- Reindexing along any morphism `f : X ⟶ Y` promoted to a bundled `BoundedLatticeHom`. -/
def reindexBoundedLatticeHom {X Y : C} (f : X ⟶ Y) :
    BoundedLatticeHom (P.fiber Y) (P.fiber X) where
  toFun := P.reindex f
  map_sup' := P.reindex_sup f
  map_inf' := P.reindex_inf f
  map_top' := P.reindex_top f
  map_bot' := P.reindex_bot f

/-- Definitional unfolding of `P.reindexBoundedLatticeHom f`. -/
lemma reindexBoundedLatticeHom_def {X Y : C} (f : X ⟶ Y) :
    P.reindexBoundedLatticeHom f =
      ⟨⟨⟨P.reindex f, P.reindex_sup f⟩, P.reindex_inf f⟩, P.reindex_top f, P.reindex_bot f⟩ := rfl

/-- Evaluation of `P.reindexBoundedLatticeHom f` on a formula `ψ : P.fiber Y`. -/
@[simp, grind =]
lemma reindexBoundedLatticeHom_apply {X Y : C} (f : X ⟶ Y) (ψ : P.fiber Y) :
    P.reindexBoundedLatticeHom f ψ = P.reindex f ψ := rfl

/-- Existential quantification `P.existsQuant f` is monotone on every fiber. -/
theorem monotone_existsQuant {X Y : C} (f : X ⟶ Y) : Monotone (P.existsQuant f) :=
  (P.gc_exists f).monotone_l

/-- Existential quantification preserves `⊥`. -/
@[simp, grind =]
theorem existsQuant_bot {X Y : C} (f : X ⟶ Y) : P.existsQuant f ⊥ = ⊥ := (P.gc_exists f).l_bot

/-- Existential quantification preserves binary joins `⊔`. -/
@[simp, grind =]
theorem existsQuant_sup {X Y : C} (f : X ⟶ Y) (φ ψ : P.fiber X) :
    P.existsQuant f (φ ⊔ ψ) = P.existsQuant f φ ⊔ P.existsQuant f ψ := (P.gc_exists f).l_sup

/-- Universal quantification `P.forallQuant f` is monotone on every fiber. -/
theorem monotone_forallQuant {X Y : C} (f : X ⟶ Y) : Monotone (P.forallQuant f) :=
  (P.gc_forall f).monotone_u

/-- Universal quantification preserves `⊤`. -/
@[simp, grind =]
theorem forallQuant_top {X Y : C} (f : X ⟶ Y) : P.forallQuant f ⊤ = ⊤ := (P.gc_forall f).u_top

/-- Universal quantification preserves binary meets `⊓`. -/
@[simp, grind =]
theorem forallQuant_inf {X Y : C} (f : X ⟶ Y) (φ ψ : P.fiber X) :
    P.forallQuant f (φ ⊓ ψ) = P.forallQuant f φ ⊓ P.forallQuant f ψ := (P.gc_forall f).u_inf

/-- Unit inequality `φ ≤ P.reindex f (P.existsQuant f φ)` of `P.existsQuant f ⊣ P.reindex f`. -/
theorem le_reindex_existsQuant {X Y : C} (f : X ⟶ Y) (φ : P.fiber X) :
    φ ≤ P.reindex f (P.existsQuant f φ) := (P.gc_exists f).le_u_l φ

/-- Counit inequality `P.existsQuant f (P.reindex f ψ) ≤ ψ` of `P.existsQuant f ⊣ P.reindex f`. -/
theorem existsQuant_reindex_le {X Y : C} (f : X ⟶ Y) (ψ : P.fiber Y) :
    P.existsQuant f (P.reindex f ψ) ≤ ψ := (P.gc_exists f).l_u_le ψ

/-- Counit inequality `P.reindex f (P.forallQuant f φ) ≤ φ` of `P.reindex f ⊣ P.forallQuant f`. -/
theorem reindex_forallQuant_le {X Y : C} (f : X ⟶ Y) (φ : P.fiber X) :
    P.reindex f (P.forallQuant f φ) ≤ φ := (P.gc_forall f).l_u_le φ

/-- Unit inequality `ψ ≤ P.forallQuant f (P.reindex f ψ)` of `P.reindex f ⊣ P.forallQuant f`. -/
theorem le_forallQuant_reindex {X Y : C} (f : X ⟶ Y) (ψ : P.fiber Y) :
    ψ ≤ P.forallQuant f (P.reindex f ψ) := (P.gc_forall f).le_u_l ψ

/-- Unconditional universal-implication law in any first-order hyperdoctrine:
`P.forallQuant f (P.reindex f ψ ⇨ φ) = ψ ⇨ P.forallQuant f φ` without assuming Frobenius
reciprocity. -/
theorem forallQuant_himp_left {X Y : C} (f : X ⟶ Y) (ψ : P.fiber Y) (φ : P.fiber X) :
    P.forallQuant f (P.reindex f ψ ⇨ φ) = ψ ⇨ P.forallQuant f φ := by
  refine le_antisymm ?_ ?_
  · rw [le_himp_iff, P.le_forallQuant_iff f, P.reindex_inf, ← le_himp_iff]
    exact P.reindex_forallQuant_le f (P.reindex f ψ ⇨ φ)
  · rw [P.le_forallQuant_iff f, le_himp_iff, ← P.reindex_inf, ← P.le_forallQuant_iff f,
      ← le_himp_iff]

/-- Existential quantification along an identity morphism is the identity on the fiber. -/
@[simp, grind =]
theorem existsQuant_id (X : C) (φ : P.fiber X) : P.existsQuant (𝟙 X) φ = φ := by
  refine le_antisymm ?_ (by simpa using P.le_reindex_existsQuant (𝟙 X) φ)
  rw [P.existsQuant_le_iff, P.reindex_id]

/-- Existential quantification is covariantly functorial on composable morphisms `f ≫ g`. -/
@[simp, grind =]
theorem existsQuant_comp {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) (φ : P.fiber X) :
    P.existsQuant (f ≫ g) φ = P.existsQuant g (P.existsQuant f φ) := by
  refine le_antisymm ?_ ?_
  · rw [P.existsQuant_le_iff, P.reindex_comp, ← P.existsQuant_le_iff, ← P.existsQuant_le_iff]
  · rw [P.existsQuant_le_iff, P.existsQuant_le_iff, ← P.reindex_comp, ← P.existsQuant_le_iff]

/-- Universal quantification along an identity morphism is the identity on the fiber. -/
@[simp, grind =]
theorem forallQuant_id (X : C) (φ : P.fiber X) : P.forallQuant (𝟙 X) φ = φ := by
  refine le_antisymm (by simpa using P.reindex_forallQuant_le (𝟙 X) φ) ?_
  rw [P.le_forallQuant_iff, P.reindex_id]

/-- Universal quantification is covariantly functorial on composable morphisms `f ≫ g`. -/
@[simp, grind =]
theorem forallQuant_comp {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) (φ : P.fiber X) :
    P.forallQuant (f ≫ g) φ = P.forallQuant g (P.forallQuant f φ) := by
  refine le_antisymm ?_ ?_
  · rw [P.le_forallQuant_iff, P.le_forallQuant_iff, ← P.reindex_comp, ← P.le_forallQuant_iff]
  · rw [P.le_forallQuant_iff, P.reindex_comp, ← P.le_forallQuant_iff, ← P.le_forallQuant_iff]

/-- Any categorical isomorphism `e : X ≅ Y` induces an `OrderIso` `P.fiber Y ≃o P.fiber X` by
reindexing along `e.hom` with inverse reindexing along `e.inv`. -/
def reindexIsoOrderIso {X Y : C} (e : X ≅ Y) : P.fiber Y ≃o P.fiber X :=
  OrderIso.ofHomInv (P.reindex e.hom) (P.reindex e.inv)
    (by rw [← P.reindex_comp_hom, e.hom_inv_id, P.reindex_id_hom])
    (by rw [← P.reindex_comp_hom, e.inv_hom_id, P.reindex_id_hom])

/-- Definitional unfolding of the forward function of `P.reindexIsoOrderIso e`. -/
lemma reindexIsoOrderIso_def {X Y : C} (e : X ≅ Y) :
    (P.reindexIsoOrderIso e : P.fiber Y → P.fiber X) = P.reindex e.hom := rfl

/-- Evaluation of `P.reindexIsoOrderIso e` on a formula `ψ : P.fiber Y`. -/
@[simp, grind =]
lemma reindexIsoOrderIso_apply {X Y : C} (e : X ≅ Y) (ψ : P.fiber Y) :
    P.reindexIsoOrderIso e ψ = P.reindex e.hom ψ := rfl

/-- Evaluation of the inverse `(P.reindexIsoOrderIso e).symm` on a formula `φ : P.fiber X`. -/
@[simp, grind =]
lemma reindexIsoOrderIso_symm_apply {X Y : C} (e : X ≅ Y) (φ : P.fiber X) :
    (P.reindexIsoOrderIso e).symm φ = P.reindex e.inv φ := rfl

/-- Canonical existential Beck–Chevalley lax inequality for any commutative square
`sq : CommSq g' f' f g`. -/
theorem existsQuant_reindex_le_reindex_existsQuant
    {W X Y' Y : C} {g' : W ⟶ X} {f' : W ⟶ Y'} {f : X ⟶ Y} {g : Y' ⟶ Y}
    (sq : CommSq g' f' f g) (φ : P.fiber X) :
    P.existsQuant f' (P.reindex g' φ) ≤ P.reindex g (P.existsQuant f φ) := by
  rw [P.existsQuant_le_iff, ← P.reindex_comp, ← sq.w, P.reindex_comp]
  exact (P.reindex g').monotone (P.le_reindex_existsQuant f φ)

/-- Canonical universal Beck–Chevalley lax inequality for any commutative square
`sq : CommSq g' f' f g`. -/
theorem reindex_forallQuant_le_forallQuant_reindex
    {W X Y' Y : C} {g' : W ⟶ X} {f' : W ⟶ Y'} {f : X ⟶ Y} {g : Y' ⟶ Y}
    (sq : CommSq g' f' f g) (ψ : P.fiber Y') :
    P.reindex f (P.forallQuant g ψ) ≤ P.forallQuant g' (P.reindex f' ψ) := by
  rw [P.le_forallQuant_iff, ← P.reindex_comp, sq.w, P.reindex_comp]
  exact (P.reindex f').monotone (P.reindex_forallQuant_le g ψ)

/-- **Adjoint mate duality of Beck–Chevalley**: on any commutative square `sq : CommSq g' f' f g`,
the existential Beck–Chevalley condition holds if and only if the universal Beck–Chevalley
condition holds. -/
theorem hasExistentialBeckChevalley_iff_hasUniversalBeckChevalley
    {W X Y' Y : C} {g' : W ⟶ X} {f' : W ⟶ Y'} {f : X ⟶ Y} {g : Y' ⟶ Y}
    (sq : CommSq g' f' f g) :
    P.HasExistentialBeckChevalley sq ↔ P.HasUniversalBeckChevalley sq := by
  constructor <;> intro h
  · refine ⟨fun ψ ↦ le_antisymm (P.reindex_forallQuant_le_forallQuant_reindex sq ψ) ?_⟩
    refine le_of_forall_le fun φ hle ↦ ?_
    rwa [P.le_forallQuant_iff, ← P.existsQuant_le_iff, ← h.reindex_existsQuant φ,
      ← P.le_forallQuant_iff, P.existsQuant_le_iff] at hle
  · refine ⟨fun φ ↦ le_antisymm ?_ (P.existsQuant_reindex_le_reindex_existsQuant sq φ)⟩
    refine le_of_forall_ge fun ψ hle ↦ ?_
    rwa [P.existsQuant_le_iff, ← P.le_forallQuant_iff, ← h.reindex_forallQuant ψ,
      ← P.existsQuant_le_iff, P.le_forallQuant_iff] at hle

/-- If `P` has pullback Beck–Chevalley, then every pullback square `IsPullback g' f' f g` also
commutes with universal quantification:
`P.reindex g (P.forallQuant f φ) = P.forallQuant f' (P.reindex g' φ)`. -/
theorem HasPullbackBeckChevalley.reindex_forallQuant {P : Hyperdoctrine.{w} C}
    (hBC : P.HasPullbackBeckChevalley)
    {W X Y' Y : C} {g' : W ⟶ X} {f' : W ⟶ Y'} {f : X ⟶ Y} {g : Y' ⟶ Y}
    (h : IsPullback g' f' f g) (φ : P.fiber X) :
    P.reindex g (P.forallQuant f φ) = P.forallQuant f' (P.reindex g' φ) :=
  ((P.hasExistentialBeckChevalley_iff_hasUniversalBeckChevalley h.flip.toCommSq).mp
    (hBC h.flip)).reindex_forallQuant φ

end LatticeAndBeckChevalley

section FrobeniusEquivalence

variable {C : Type u} [Category.{v} C] (P : Hyperdoctrine.{w} C)

/-- In any hyperdoctrine, the lax Frobenius inequality
`P.existsQuant f (φ ⊓ P.reindex f ψ) ≤ P.existsQuant f φ ⊓ ψ` holds unconditionally. -/
theorem existsQuant_inf_reindex_le {X Y : C} (f : X ⟶ Y) (φ : P.fiber X) (ψ : P.fiber Y) :
    P.existsQuant f (φ ⊓ P.reindex f ψ) ≤ P.existsQuant f φ ⊓ ψ :=
  le_inf (P.monotone_existsQuant f inf_le_left) ((P.existsQuant_le_iff f _ ψ).mpr inf_le_right)

/-- Frobenius reciprocity along `f` is equivalent to preservation of Heyting implication by
`P.reindex f`. -/
theorem satisfiesFrobenius_iff_map_himp {X Y : C} (f : X ⟶ Y) :
    P.SatisfiesFrobenius f ↔
      ∀ ψ χ : P.fiber Y, P.reindex f (ψ ⇨ χ) = P.reindex f ψ ⇨ P.reindex f χ := by
  constructor
  · intro hFrob ψ χ
    refine le_antisymm ?_ ?_
    · rw [le_himp_iff, ← P.reindex_inf]
      exact (P.reindex f).monotone himp_inf_le
    · rw [← P.existsQuant_le_iff, le_himp_iff, ← hFrob, P.existsQuant_le_iff, ← le_himp_iff]
  · intro hImp φ ψ
    refine le_antisymm (P.existsQuant_inf_reindex_le f φ ψ) (le_of_forall_ge fun χ hle ↦ ?_)
    rwa [P.existsQuant_le_iff, ← le_himp_iff, ← hImp, ← P.existsQuant_le_iff, le_himp_iff] at hle

/-- Frobenius reciprocity along `f` is equivalent to universal–existential residuation
`P.forallQuant f (φ ⇨ P.reindex f χ) = P.existsQuant f φ ⇨ χ`. -/
theorem satisfiesFrobenius_iff_forallQuant_himp {X Y : C} (f : X ⟶ Y) :
    P.SatisfiesFrobenius f ↔
      ∀ (φ : P.fiber X) (χ : P.fiber Y),
        P.forallQuant f (φ ⇨ P.reindex f χ) = P.existsQuant f φ ⇨ χ := by
  constructor
  · intro hFrob φ χ
    refine le_antisymm (le_of_forall_le fun θ hle ↦ ?_) ?_
    · rwa [P.le_forallQuant_iff, le_himp_iff, inf_comm, ← P.existsQuant_le_iff, hFrob, inf_comm,
        ← le_himp_iff] at hle
    · rw [P.le_forallQuant_iff, le_himp_iff, inf_comm, ← P.existsQuant_le_iff, hFrob]
      exact inf_himp_le
  · intro hRes φ ψ
    refine le_antisymm (P.existsQuant_inf_reindex_le f φ ψ) (le_of_forall_ge fun χ hle ↦ ?_)
    rwa [P.existsQuant_le_iff, inf_comm, ← le_himp_iff, ← P.le_forallQuant_iff, hRes,
      le_himp_iff, inf_comm] at hle

/-- **Lawvere's three-way equivalence**: for any morphism `f : X ⟶ Y` in a first-order
hyperdoctrine `P`, Frobenius reciprocity, preservation of Heyting implication by `P.reindex f`, and
universal–existential residuation are equivalent (`List.TFAE`). -/
theorem satisfiesFrobenius_tfae {X Y : C} (f : X ⟶ Y) :
    [P.SatisfiesFrobenius f,
     ∀ ψ χ : P.fiber Y, P.reindex f (ψ ⇨ χ) = P.reindex f ψ ⇨ P.reindex f χ,
     ∀ (φ : P.fiber X) (χ : P.fiber Y),
       P.forallQuant f (φ ⇨ P.reindex f χ) = P.existsQuant f φ ⇨ χ].TFAE := by
  tfae_have 1 ↔ 2 := P.satisfiesFrobenius_iff_map_himp f
  tfae_have 1 ↔ 3 := P.satisfiesFrobenius_iff_forallQuant_himp f
  tfae_finish

/-- If `f` satisfies Frobenius reciprocity, `P.reindex f` preserves Heyting implication `⇨`. -/
theorem SatisfiesFrobenius.reindex_himp {P : Hyperdoctrine.{w} C} {X Y : C} {f : X ⟶ Y}
    (hf : P.SatisfiesFrobenius f) (ψ χ : P.fiber Y) :
    P.reindex f (ψ ⇨ χ) = P.reindex f ψ ⇨ P.reindex f χ :=
  (P.satisfiesFrobenius_iff_map_himp f).mp hf ψ χ

/-- If `f` satisfies Frobenius reciprocity, `P.reindex f` preserves Heyting negation `ᶜ`. -/
theorem SatisfiesFrobenius.reindex_compl {P : Hyperdoctrine.{w} C} {X Y : C} {f : X ⟶ Y}
    (hf : P.SatisfiesFrobenius f) (ψ : P.fiber Y) :
    P.reindex f ψᶜ = (P.reindex f ψ)ᶜ := by
  rw [← himp_bot, hf.reindex_himp, P.reindex_bot, himp_bot]

/-- If `f` satisfies Frobenius reciprocity, `f` satisfies universal–existential residuation. -/
theorem SatisfiesFrobenius.forallQuant_himp {P : Hyperdoctrine.{w} C} {X Y : C} {f : X ⟶ Y}
    (hf : P.SatisfiesFrobenius f) (φ : P.fiber X) (χ : P.fiber Y) :
    P.forallQuant f (φ ⇨ P.reindex f χ) = P.existsQuant f φ ⇨ χ :=
  (P.satisfiesFrobenius_iff_forallQuant_himp f).mp hf φ χ

/-- Bundled `HeytingHom` induced by `P.reindex f` when `f` satisfies Frobenius reciprocity. -/
def SatisfiesFrobenius.reindexHeytingHom {P : Hyperdoctrine.{w} C} {X Y : C} {f : X ⟶ Y}
    (hf : P.SatisfiesFrobenius f) : HeytingHom (P.fiber Y) (P.fiber X) where
  toFun := P.reindex f
  map_sup' := P.reindex_sup f
  map_inf' := P.reindex_inf f
  map_bot' := P.reindex_bot f
  map_himp' := hf.reindex_himp

/-- Definitional unfolding of the underlying function of `hf.reindexHeytingHom`. -/
lemma SatisfiesFrobenius.reindexHeytingHom_def {P : Hyperdoctrine.{w} C} {X Y : C} {f : X ⟶ Y}
    (hf : P.SatisfiesFrobenius f) :
    (hf.reindexHeytingHom : P.fiber Y → P.fiber X) = P.reindex f := rfl

/-- Evaluation of `hf.reindexHeytingHom` on a formula `ψ : P.fiber Y`. -/
@[simp, grind =]
lemma SatisfiesFrobenius.reindexHeytingHom_apply {P : Hyperdoctrine.{w} C} {X Y : C} {f : X ⟶ Y}
    (hf : P.SatisfiesFrobenius f) (ψ : P.fiber Y) :
    hf.reindexHeytingHom ψ = P.reindex f ψ := rfl

/-- Identity morphisms always satisfy Frobenius reciprocity. -/
theorem satisfiesFrobenius_id (X : C) : P.SatisfiesFrobenius (𝟙 X) := fun _ _ ↦ by simp

/-- Frobenius reciprocity is closed under composition of morphisms. -/
theorem SatisfiesFrobenius.comp {P : Hyperdoctrine.{w} C} {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z}
    (hf : P.SatisfiesFrobenius f) (hg : P.SatisfiesFrobenius g) :
    P.SatisfiesFrobenius (f ≫ g) := fun φ χ ↦ by
  rw [P.existsQuant_comp, P.reindex_comp, hf, hg, P.existsQuant_comp]

end FrobeniusEquivalence

section LawvereEquality

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] (P : Hyperdoctrine.{w} C)

attribute [local instance] BraidedCategory.ofCartesianMonoidalCategory

/-- Lawvere's internal equality predicate `δ_X = ∃_{Δ_X}(⊤_X) ∈ P.fiber (X ⊗ X)` defined by
existentially quantifying `⊤` along the diagonal morphism `lift (𝟙 X) (𝟙 X) : X ⟶ X ⊗ X`. -/
def lawvereEq (X : C) : P.fiber (X ⊗ X) := P.existsQuant (lift (𝟙 X) (𝟙 X)) ⊤

/-- Definitional unfolding of `P.lawvereEq X`. -/
lemma lawvereEq_def (X : C) : P.lawvereEq X = P.existsQuant (lift (𝟙 X) (𝟙 X)) ⊤ := rfl

/-- Unconditional universal property of Lawvere equality: `P.lawvereEq X ≤ ψ` if and only if
diagonal substitution `P.reindex (lift (𝟙 X) (𝟙 X)) ψ` equals `⊤`. -/
@[simp, grind =]
theorem lawvereEq_le_iff (X : C) (ψ : P.fiber (X ⊗ X)) :
    P.lawvereEq X ≤ ψ ↔ P.reindex (lift (𝟙 X) (𝟙 X)) ψ = ⊤ := by
  rw [lawvereEq, P.existsQuant_le_iff, top_le_iff]

/-- Internal reflexivity along the diagonal: `P.reindex (lift (𝟙 X) (𝟙 X)) (P.lawvereEq X) = ⊤`. -/
theorem reindex_diag_lawvereEq (X : C) :
    P.reindex (lift (𝟙 X) (𝟙 X)) (P.lawvereEq X) = ⊤ :=
  (P.lawvereEq_le_iff X (P.lawvereEq X)).mp le_rfl

/-- Term-level reflexivity: substituting identical terms `lift t t : Γ ⟶ X ⊗ X` into `P.lawvereEq X`
yields `⊤`. -/
@[simp, grind =]
theorem reindex_lift_self_lawvereEq {Γ X : C} (t : Γ ⟶ X) :
    P.reindex (lift t t) (P.lawvereEq X) = ⊤ := by
  have hfac : t ≫ lift (𝟙 X) (𝟙 X) = lift t t := by simp
  rw [← hfac, P.reindex_comp, P.reindex_diag_lawvereEq, P.reindex_top]

/-- Internal symmetry of Lawvere equality: reindexing `P.lawvereEq X` along the Cartesian symmetry
braiding `(β_ X X).hom` leaves `P.lawvereEq X` invariant. -/
@[simp, grind =]
theorem reindex_braiding_lawvereEq (X : C) :
    P.reindex (β_ X X).hom (P.lawvereEq X) = P.lawvereEq X := by
  have hle : P.lawvereEq X ≤ P.reindex (β_ X X).hom (P.lawvereEq X) := by
    rw [P.lawvereEq_le_iff, ← P.reindex_comp, lift_braiding_hom, P.reindex_diag_lawvereEq]
  refine le_antisymm ?_ hle
  have hle' := (P.reindex (β_ X X).hom).monotone hle
  rwa [← P.reindex_comp, SymmetricCategory.symmetry, P.reindex_id] at hle'

/-- **Leibniz indiscernibility** from diagonal Frobenius reciprocity:
`P.lawvereEq X ⊓ P.reindex (fst X X) φ ≤ P.reindex (snd X X) φ`. -/
theorem lawvereEq_leibniz {X : C} (hΔ : P.SatisfiesFrobenius (lift (𝟙 X) (𝟙 X)))
    (φ : P.fiber X) :
    P.lawvereEq X ⊓ P.reindex (fst X X) φ ≤ P.reindex (snd X X) φ := by
  rw [← le_himp_iff, P.lawvereEq_le_iff, hΔ.reindex_himp, ← P.reindex_comp, ← P.reindex_comp,
    lift_fst, lift_snd, P.reindex_id, himp_self]

/-- Symmetric Leibniz meet identity:
`P.lawvereEq X ⊓ P.reindex (fst X X) φ = P.lawvereEq X ⊓ P.reindex (snd X X) φ`. -/
theorem lawvereEq_inf_fst_eq_inf_snd {X : C} (hΔ : P.SatisfiesFrobenius (lift (𝟙 X) (𝟙 X)))
    (φ : P.fiber X) :
    P.lawvereEq X ⊓ P.reindex (fst X X) φ = P.lawvereEq X ⊓ P.reindex (snd X X) φ := by
  refine le_antisymm (le_inf inf_le_left (P.lawvereEq_leibniz hΔ φ)) (le_inf inf_le_left ?_)
  have hsym := (P.reindex (β_ X X).hom).monotone (P.lawvereEq_leibniz hΔ φ)
  rwa [P.reindex_inf, P.reindex_braiding_lawvereEq, ← P.reindex_comp, ← P.reindex_comp,
    braiding_hom_fst, braiding_hom_snd] at hsym

/-- Existential quantifier elimination against Lawvere equality:
`P.existsQuant (fst X X) (P.lawvereEq X ⊓ P.reindex (snd X X) φ) = φ`. -/
theorem existsQuant_fst_lawvereEq_inf_snd {X : C} (hΔ : P.SatisfiesFrobenius (lift (𝟙 X) (𝟙 X)))
    (φ : P.fiber X) :
    P.existsQuant (fst X X) (P.lawvereEq X ⊓ P.reindex (snd X X) φ) = φ := by
  rw [lawvereEq, ← hΔ, ← P.existsQuant_comp, lift_fst, P.existsQuant_id, top_inf_eq,
    ← P.reindex_comp, lift_snd, P.reindex_id]

/-- Universal quantifier elimination against Lawvere equality:
`P.forallQuant (fst X X) (P.lawvereEq X ⇨ P.reindex (snd X X) φ) = φ`. -/
theorem forallQuant_fst_lawvereEq_himp_snd {X : C} (hΔ : P.SatisfiesFrobenius (lift (𝟙 X) (𝟙 X)))
    (φ : P.fiber X) :
    P.forallQuant (fst X X) (P.lawvereEq X ⇨ P.reindex (snd X X) φ) = φ := by
  rw [lawvereEq, ← hΔ.forallQuant_himp, ← P.forallQuant_comp, lift_fst, P.forallQuant_id,
    top_himp, ← P.reindex_comp, lift_snd, P.reindex_id]

/-- In any `CartesianMonoidalCategory C`, whiskering the diagonal `lift (𝟙 X) (𝟙 X) ▷ X` forms a
pullback square against `fst (X ⊗ X) X` and `lift (𝟙 X) (𝟙 X)` over `fst X X`. -/
theorem isPullback_diag_whiskerRight (X : C) :
    IsPullback (lift (𝟙 X) (𝟙 X) ▷ X) (fst X X) (fst (X ⊗ X) X) (lift (𝟙 X) (𝟙 X)) := by
  refine IsPullback.of_isLimit' ⟨by simp⟩ ?_
  refine PullbackCone.IsLimit.mk _ (fun s ↦ lift s.snd (s.fst ≫ snd (X ⊗ X) X))
    (fun s ↦ ?_) (fun s ↦ by simp) (fun s m hm₁ hm₂ ↦ ?_)
  · apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, whiskerRight_fst, lift_fst_assoc, s.condition.symm]
    · simp
  · apply CartesianMonoidalCategory.hom_ext
    · simpa using hm₂
    · simpa using hm₁ =≫ snd (X ⊗ X) X

/-- Local internal transitivity of Lawvere equality on `(X ⊗ X) ⊗ X`: assuming Frobenius
reciprocity for `lift (𝟙 X) (𝟙 X) ▷ X` and existential Beck–Chevalley on the pullback square
`(isPullback_diag_whiskerRight X).flip`, one has `p₁₂^*(δ_X) ⊓ p₂₃^*(δ_X) ≤ p₁₃^*(δ_X)`. -/
theorem lawvereEq_trans_of_local {X : C}
    (hFrob : P.SatisfiesFrobenius (lift (𝟙 X) (𝟙 X) ▷ X))
    (hBC : P.HasExistentialBeckChevalley (isPullback_diag_whiskerRight X).flip.toCommSq) :
    P.reindex (fst (X ⊗ X) X) (P.lawvereEq X) ⊓
        P.reindex (lift (fst (X ⊗ X) X ≫ snd X X) (snd (X ⊗ X) X)) (P.lawvereEq X) ≤
      P.reindex (lift (fst (X ⊗ X) X ≫ fst X X) (snd (X ⊗ X) X)) (P.lawvereEq X) := by
  rw [← le_himp_iff, lawvereEq_def, hBC.reindex_existsQuant ⊤, P.reindex_top,
    P.existsQuant_le_iff, top_le_iff, hFrob.reindex_himp, ← P.reindex_comp, ← P.reindex_comp]
  have hp₂₃ : (lift (𝟙 X) (𝟙 X) ▷ X) ≫ lift (fst (X ⊗ X) X ≫ snd X X) (snd (X ⊗ X) X) =
      𝟙 (X ⊗ X) := by ext <;> simp
  have hp₁₃ : (lift (𝟙 X) (𝟙 X) ▷ X) ≫ lift (fst (X ⊗ X) X ≫ fst X X) (snd (X ⊗ X) X) =
      𝟙 (X ⊗ X) := by ext <;> simp
  rw [hp₂₃, hp₁₃, himp_self]

/-- Global internal transitivity of Lawvere equality on `(X ⊗ X) ⊗ X` for any hyperdoctrine with
Frobenius reciprocity and pullback Beck–Chevalley. -/
theorem lawvereEq_trans (hFrob : P.HasFrobenius) (hBC : P.HasPullbackBeckChevalley) (X : C) :
    P.reindex (fst (X ⊗ X) X) (P.lawvereEq X) ⊓
        P.reindex (lift (fst (X ⊗ X) X ≫ snd X X) (snd (X ⊗ X) X)) (P.lawvereEq X) ≤
      P.reindex (lift (fst (X ⊗ X) X ≫ fst X X) (snd (X ⊗ X) X)) (P.lawvereEq X) :=
  P.lawvereEq_trans_of_local (hFrob _) (hBC (isPullback_diag_whiskerRight X).flip)

end LawvereEquality

section PowerSetModel

/-- The classical Boolean power-set hyperdoctrine over `Type u`, with fibers `Set X`, preimage
substitution `f ⁻¹' ·`, direct image `f '' ·`, and dual image `{y | ∀ x, f x = y → x ∈ S}`. -/
def powerSetHyperdoctrine : Hyperdoctrine.{u} (Type u) where
  fiber X := Set X
  reindex f := ⟨fun S ↦ f ⁻¹' S, fun _ _ h ↦ Set.preimage_mono h⟩
  reindex_id _ _ := rfl
  reindex_comp _ _ _ := rfl
  existsQuant f S := f '' S
  gc_exists _ _ _ := Set.image_subset_iff
  forallQuant f S := {y | ∀ x, f x = y → x ∈ S}
  gc_forall f T _ :=
    ⟨fun h _ hy x hfx ↦ h (show f x ∈ T from hfx.symm ▸ hy), fun h _ hx ↦ h hx _ rfl⟩

/-- The fiber of `powerSetHyperdoctrine` over a type `X : Type u` is `Set X`. -/
lemma powerSetHyperdoctrine_fiber (X : Type u) :
    powerSetHyperdoctrine.{u}.fiber X = Set X := rfl

/-- Reindexing in `powerSetHyperdoctrine` along `f : X ⟶ Y` acts as set preimage `f ⁻¹' S`. -/
@[simp, grind =]
lemma powerSetHyperdoctrine_reindex_apply {X Y : Type u} (f : X ⟶ Y) (S : Set Y) :
    (powerSetHyperdoctrine.{u}.reindex f S : Set X) = f ⁻¹' S := rfl

/-- Existential quantification in `powerSetHyperdoctrine` along `f : X ⟶ Y` acts as direct image
`f '' S`. -/
@[simp, grind =]
lemma powerSetHyperdoctrine_existsQuant_apply {X Y : Type u} (f : X ⟶ Y) (S : Set X) :
    (powerSetHyperdoctrine.{u}.existsQuant f S : Set Y) = f '' S := rfl

/-- Universal quantification in `powerSetHyperdoctrine` along `f : X ⟶ Y` acts as the dual image
`{y | ∀ x, f x = y → x ∈ S}`. -/
@[simp, grind =]
lemma powerSetHyperdoctrine_forallQuant_apply {X Y : Type u} (f : X ⟶ Y) (S : Set X) :
    (powerSetHyperdoctrine.{u}.forallQuant f S : Set Y) = {y | ∀ x, f x = y → x ∈ S} := rfl

/-- The classical power-set hyperdoctrine satisfies Frobenius reciprocity for all maps. -/
theorem hasFrobenius_powerSetHyperdoctrine :
    powerSetHyperdoctrine.{u}.HasFrobenius := fun _ _ f S T ↦ Set.image_inter_preimage f S T

/-- The classical power-set hyperdoctrine satisfies pullback Beck–Chevalley over `Type u`. -/
theorem hasPullbackBeckChevalley_powerSetHyperdoctrine :
    powerSetHyperdoctrine.{u}.HasPullbackBeckChevalley := by
  intro W X Y' Y g' f' f g h
  refine ⟨fun (S : Set X) ↦ le_antisymm ?_
    (powerSetHyperdoctrine.existsQuant_reindex_le_reindex_existsQuant h.toCommSq S)⟩
  change g ⁻¹' (f '' S) ⊆ f' '' (g' ⁻¹' S)
  rintro y' ⟨x, hxS, hfx⟩
  obtain ⟨w, hgw, hfw⟩ := ((Types.isPullback_iff g' f f' g).mp h).2.2 x y' hfx
  exact ⟨w, show g' w ∈ S from hgw.symm ▸ hxS, hfw⟩

/-- Every fiber of `powerSetHyperdoctrine` satisfies the Boolean law of excluded middle
`S ⊔ Sᶜ = ⊤`. -/
theorem powerSetHyperdoctrine_sup_compl {X : Type u} (S : powerSetHyperdoctrine.{u}.fiber X) :
    S ⊔ Sᶜ = ⊤ := Set.union_compl_self S

end PowerSetModel

end Hyperdoctrine

/-- Subsets `U ⊆ X × W` upward-closed in the Kripke world coordinate `W` (`(x, w) ∈ U` and
`w ≤ w'` imply `(x, w') ∈ U`), ordered by set inclusion `⊆`. -/
@[ext]
structure KripkeUpperSet (X : Type u) (W : Type w) [Preorder W] where
  /-- Underlying subset of `X × W`. -/
  carrier : Set (X × W)
  /-- Upward closure in the `W`-coordinate along `≤`. -/
  upper' : ∀ ⦃x : X⦄ ⦃w w' : W⦄, (x, w) ∈ carrier → w ≤ w' → (x, w') ∈ carrier

namespace KripkeUpperSet

variable {X : Type u} {W : Type w} [Preorder W]

/-- `SetLike` coercion of a Kripke upper set to `Set (X × W)`. -/
instance instSetLike : SetLike (KripkeUpperSet X W) (X × W) where
  coe := carrier
  coe_injective s t h := by cases s; cases t; congr

/-- Membership in a `KripkeUpperSet` constructed from a carrier `s`. -/
@[simp, grind =]
lemma mem_mk {s : Set (X × W)}
    {hs : ∀ ⦃x : X⦄ ⦃w w' : W⦄, (x, w) ∈ s → w ≤ w' → (x, w') ∈ s} {p : X × W} :
    p ∈ (⟨s, hs⟩ : KripkeUpperSet X W) ↔ p ∈ s := Iff.rfl

/-- Inclusion partial order `U ≤ V ↔ (U : Set (X × W)) ⊆ V` on `KripkeUpperSet X W`. -/
instance instPartialOrder : PartialOrder (KripkeUpperSet X W) :=
  PartialOrder.lift SetLike.coe SetLike.coe_injective

/-- Characterization of the order on `KripkeUpperSet X W` by pointwise membership. -/
@[simp, grind =]
lemma le_iff_subset {U V : KripkeUpperSet X W} : U ≤ V ↔ ∀ ⦃p : X × W⦄, p ∈ U → p ∈ V := Iff.rfl

/-- Intuitionistic Heyting algebra structure on `KripkeUpperSet X W` ordered by `⊆`, with Kripke
implication `(U ⇨ V)(x, w) ↔ ∀ w' ≥ w, (x, w') ∈ U → (x, w') ∈ V`. -/
instance instHeytingAlgebra : HeytingAlgebra (KripkeUpperSet X W) where
  top := ⟨Set.univ, fun _ _ _ _ _ ↦ trivial⟩
  bot := ⟨∅, fun _ _ _ h _ ↦ h⟩
  sup U V := ⟨U.carrier ∪ V.carrier, fun _ _ _ h hw ↦
    h.elim (fun hU ↦ Or.inl (U.upper' hU hw)) (fun hV ↦ Or.inr (V.upper' hV hw))⟩
  inf U V := ⟨U.carrier ∩ V.carrier, fun _ _ _ h hw ↦ ⟨U.upper' h.1 hw, V.upper' h.2 hw⟩⟩
  himp U V := ⟨{p | ∀ ⦃w' : W⦄, p.2 ≤ w' → (p.1, w') ∈ U.carrier → (p.1, w') ∈ V.carrier},
    fun _ _ _ h hw _ hw' hU ↦ h (hw.trans hw') hU⟩
  compl U := ⟨{p | ∀ ⦃w' : W⦄, p.2 ≤ w' → (p.1, w') ∉ U.carrier},
    fun _ _ _ h hw _ hw' hU ↦ h (hw.trans hw') hU⟩
  le_top _ _ _ := trivial
  bot_le _ _ h := h.elim
  le_sup_left _ _ _ := Or.inl
  le_sup_right _ _ _ := Or.inr
  sup_le _ _ _ h₁ h₂ _ h := h.elim (fun hx ↦ h₁ hx) (fun hx ↦ h₂ hx)
  inf_le_left _ _ _ h := h.1
  inf_le_right _ _ _ h := h.2
  le_inf _ _ _ h₁ h₂ _ h := ⟨h₁ h, h₂ h⟩
  le_himp_iff R _ _ :=
    ⟨fun h ⟨_, _⟩ ⟨hR, hU⟩ ↦ h hR le_rfl hU, fun h ⟨_, _⟩ hR _ hw hU ↦ h ⟨R.upper' hR hw, hU⟩⟩
  himp_bot _ := rfl

/-- Every pair `p : X × W` belongs to `⊤ : KripkeUpperSet X W`. -/
@[simp]
lemma mem_top (p : X × W) : p ∈ (⊤ : KripkeUpperSet X W) := trivial

/-- No pair `p : X × W` belongs to `⊥ : KripkeUpperSet X W`. -/
@[simp]
lemma notMem_bot (p : X × W) : p ∉ (⊥ : KripkeUpperSet X W) := id

/-- Membership in the join `U ⊔ V` of Kripke upper sets is disjunction of membership. -/
@[simp, grind =]
lemma mem_sup {U V : KripkeUpperSet X W} {p : X × W} : p ∈ U ⊔ V ↔ p ∈ U ∨ p ∈ V := Iff.rfl

/-- Membership in the meet `U ⊓ V` of Kripke upper sets is conjunction of membership. -/
@[simp, grind =]
lemma mem_inf {U V : KripkeUpperSet X W} {p : X × W} : p ∈ U ⊓ V ↔ p ∈ U ∧ p ∈ V := Iff.rfl

/-- Membership in the Kripke Heyting implication `U ⇨ V`. -/
@[simp, grind =]
lemma mem_himp {U V : KripkeUpperSet X W} {p : X × W} :
    p ∈ U ⇨ V ↔ ∀ ⦃w' : W⦄, p.2 ≤ w' → (p.1, w') ∈ U → (p.1, w') ∈ V := Iff.rfl

/-- Membership in the Kripke Heyting pseudocomplement `Uᶜ`. -/
@[simp, grind =]
lemma mem_compl {U : KripkeUpperSet X W} {p : X × W} :
    p ∈ Uᶜ ↔ ∀ ⦃w' : W⦄, p.2 ≤ w' → (p.1, w') ∉ U := Iff.rfl

end KripkeUpperSet

namespace Hyperdoctrine

section KripkeModel

/-- The intuitionistic Kripke upper-set hyperdoctrine over `Type u` indexed by a preorder `W :
Type w`: each fiber `X ↦ KripkeUpperSet X W` consists of subsets of `X × W` upward-closed in `W`
ordered by inclusion `⊆`, with fiberwise preimage, existential image, and universal image along
`X ⟶ Y`. -/
def kripkeHyperdoctrine (W : Type w) [Preorder W] : Hyperdoctrine.{max u w} (Type u) where
  fiber X := KripkeUpperSet X W
  reindex f :=
    { toFun := fun U ↦ ⟨{p | (f p.1, p.2) ∈ U}, fun _ _ _ h hw ↦ U.upper' h hw⟩
      monotone' := fun _ _ hUV _ hp ↦ hUV hp }
  reindex_id _ _ := rfl
  reindex_comp _ _ _ := rfl
  existsQuant f U :=
    ⟨{q | ∃ x : _, f x = q.1 ∧ (x, q.2) ∈ U},
     fun _ _ _ ⟨x, hfx, hxU⟩ hw ↦ ⟨x, hfx, U.upper' hxU hw⟩⟩
  gc_exists f _ V :=
    ⟨fun h ⟨x, _⟩ hxU ↦ h ⟨x, rfl, hxU⟩,
     fun h ⟨y, w⟩ ⟨x, (hfx : f x = y), hxU⟩ ↦ show (y, w) ∈ V from hfx ▸ (h hxU : (f x, w) ∈ V)⟩
  forallQuant f U :=
    ⟨{q | ∀ x : _, f x = q.1 → (x, q.2) ∈ U}, fun _ _ _ h hw x hfx ↦ U.upper' (h x hfx) hw⟩
  gc_forall f V _ :=
    ⟨fun h ⟨_, w⟩ hyV x hfx ↦ h (show (f x, w) ∈ V from hfx.symm ▸ hyV),
     fun h ⟨x, _⟩ hxV ↦ h hxV x rfl⟩

/-- The fiber of `kripkeHyperdoctrine W` over a type `X : Type u` is `KripkeUpperSet X W`. -/
lemma kripkeHyperdoctrine_fiber (W : Type w) [Preorder W] (X : Type u) :
    (kripkeHyperdoctrine.{w, u} W).fiber X = KripkeUpperSet X W := rfl

/-- Underlying carrier of reindexing `U` along `f : X ⟶ Y` in `kripkeHyperdoctrine W`. -/
@[simp, grind =]
lemma kripkeHyperdoctrine_reindex_carrier {W : Type w} [Preorder W] {X Y : Type u}
    (f : X ⟶ Y) (U : KripkeUpperSet Y W) :
    ((kripkeHyperdoctrine.{w, u} W).reindex f U : KripkeUpperSet X W).carrier =
      {p | (f p.1, p.2) ∈ U} := rfl

/-- Underlying carrier of existential quantification of `U` along `f : X ⟶ Y` in
`kripkeHyperdoctrine W`. -/
@[simp, grind =]
lemma kripkeHyperdoctrine_existsQuant_carrier {W : Type w} [Preorder W] {X Y : Type u}
    (f : X ⟶ Y) (U : KripkeUpperSet X W) :
    ((kripkeHyperdoctrine.{w, u} W).existsQuant f U : KripkeUpperSet Y W).carrier =
      {q | ∃ x : X, f x = q.1 ∧ (x, q.2) ∈ U} := rfl

/-- Underlying carrier of universal quantification of `U` along `f : X ⟶ Y` in
`kripkeHyperdoctrine W`. -/
@[simp, grind =]
lemma kripkeHyperdoctrine_forallQuant_carrier {W : Type w} [Preorder W] {X Y : Type u}
    (f : X ⟶ Y) (U : KripkeUpperSet X W) :
    ((kripkeHyperdoctrine.{w, u} W).forallQuant f U : KripkeUpperSet Y W).carrier =
      {q | ∀ x : X, f x = q.1 → (x, q.2) ∈ U} := rfl

/-- For every preorder `W`, `kripkeHyperdoctrine W` satisfies Frobenius reciprocity. -/
theorem hasFrobenius_kripkeHyperdoctrine (W : Type w) [Preorder W] :
    (kripkeHyperdoctrine.{w, u} W).HasFrobenius := by
  intro X Y f (U : KripkeUpperSet X W) (V : KripkeUpperSet Y W)
  apply KripkeUpperSet.ext
  ext ⟨y, w⟩
  change (∃ x : X, f x = y ∧ (x, w) ∈ U ∧ (f x, w) ∈ V) ↔
    (∃ x : X, f x = y ∧ (x, w) ∈ U) ∧ (y, w) ∈ V
  exact ⟨fun ⟨x, hfx, hxU, hfxV⟩ ↦ ⟨⟨x, hfx, hxU⟩, by simpa [hfx] using hfxV⟩,
    fun ⟨⟨x, hfx, hxU⟩, hyV⟩ ↦ ⟨x, hfx, hxU, by simpa [hfx] using hyV⟩⟩

/-- For every preorder `W`, `kripkeHyperdoctrine W` satisfies pullback Beck–Chevalley over
`Type u`. -/
theorem hasPullbackBeckChevalley_kripkeHyperdoctrine (W : Type w) [Preorder W] :
    (kripkeHyperdoctrine.{w, u} W).HasPullbackBeckChevalley := by
  intro P₀ X Y' Y g' f' f g h
  refine ⟨fun (U : KripkeUpperSet X W) ↦ le_antisymm ?_
    ((kripkeHyperdoctrine W).existsQuant_reindex_le_reindex_existsQuant h.toCommSq U)⟩
  change ∀ ⦃q : Y' × W⦄,
    (∃ x : X, f x = g q.1 ∧ (x, q.2) ∈ U) → ∃ p : P₀, f' p = q.1 ∧ (g' p, q.2) ∈ U
  rintro ⟨y', w⟩ ⟨x, hfx, hxU⟩
  obtain ⟨p, hgp, hfp⟩ := ((Types.isPullback_iff g' f f' g).mp h).2.2 x y' hfx
  exact ⟨p, hfp, show (g' p, w) ∈ U from hgp.symm ▸ hxU⟩

/-- Whenever a preorder `W` contains `w₀ ≤ w₁` with `¬ w₁ ≤ w₀` and `X` is nonempty, the fiber
`(kripkeHyperdoctrine W).fiber X` fails the law of excluded middle `U ⊔ Uᶜ = ⊤`. -/
theorem exists_not_em_kripkeHyperdoctrine_of_lt {W : Type w} [Preorder W] {X : Type u}
    [Nonempty X] {w₀ w₁ : W} (hle : w₀ ≤ w₁) (hnle : ¬ w₁ ≤ w₀) :
    ∃ U : (kripkeHyperdoctrine.{w, u} W).fiber X, U ⊔ Uᶜ ≠ ⊤ := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  let U : KripkeUpperSet X W := ⟨{p | w₁ ≤ p.2}, fun _ _ _ hw hw' ↦ hw.trans hw'⟩
  refine ⟨U, fun htop ↦ ?_⟩
  have hmem : (x₀, w₀) ∈ (U ⊔ Uᶜ : KripkeUpperSet X W) := by
    rw [show (U ⊔ Uᶜ : KripkeUpperSet X W) = ⊤ from htop]
    exact KripkeUpperSet.mem_top (x₀, w₀)
  rcases hmem with hU | hUc
  · exact hnle hU
  · exact hUc hle le_rfl

/-- Concrete nontrivial separation witness: on `Bool` (`[Nontrivial Bool]`) over the two-element
chain `Fin 2` (`0 < 1`), `(kripkeHyperdoctrine (Fin 2)).fiber Bool` fails the law of excluded
middle. -/
theorem exists_not_em_kripkeHyperdoctrine_fin2_bool :
    ∃ U : (kripkeHyperdoctrine.{0, 0} (Fin 2)).fiber Bool, U ⊔ Uᶜ ≠ ⊤ :=
  exists_not_em_kripkeHyperdoctrine_of_lt (w₀ := (0 : Fin 2)) (w₁ := (1 : Fin 2))
    (by decide) (by decide)

end KripkeModel

section NonFrobeniusWitness

/-- Bounded-lattice endomorphism `w : Fin 3 →o Fin 3` (`0 ↦ 0`, `1 ↦ 0`, `2 ↦ 2`) on the
three-element Heyting chain `Fin 3`, failing Heyting implication preservation (`w(1 ⇨ 0) = 0 ≠ 2 =
w 1 ⇨ w 0`). -/
def fin3Weakening : Fin 3 →o Fin 3 where
  toFun | 0 => 0 | 1 => 0 | 2 => 2
  monotone' := by decide

/-- Definitional unfolding of `fin3Weakening`. -/
lemma fin3Weakening_def (a : Fin 3) :
    fin3Weakening a = match a with | 0 => 0 | 1 => 0 | 2 => 2 := rfl

/-- Left Galois adjoint `ℓ_w : Fin 3 → Fin 3` (`0 ↦ 0`, `1 ↦ 2`, `2 ↦ 2`) to `fin3Weakening`. -/
def fin3WeakeningExists : Fin 3 → Fin 3 | 0 => 0 | 1 => 2 | 2 => 2

/-- Definitional unfolding of `fin3WeakeningExists`. -/
lemma fin3WeakeningExists_def (a : Fin 3) :
    fin3WeakeningExists a = match a with | 0 => 0 | 1 => 2 | 2 => 2 := rfl

/-- Right Galois adjoint `r_w : Fin 3 → Fin 3` (`0 ↦ 1`, `1 ↦ 1`, `2 ↦ 2`) to `fin3Weakening`. -/
def fin3WeakeningForall : Fin 3 → Fin 3 | 0 => 1 | 1 => 1 | 2 => 2

/-- Definitional unfolding of `fin3WeakeningForall`. -/
lemma fin3WeakeningForall_def (a : Fin 3) :
    fin3WeakeningForall a = match a with | 0 => 1 | 1 => 1 | 2 => 2 := rfl

/-- Galois connection `fin3WeakeningExists ⊣ fin3Weakening` on `Fin 3`. -/
lemma gc_fin3WeakeningExists : GaloisConnection fin3WeakeningExists fin3Weakening :=
  show ∀ a b : Fin 3, fin3WeakeningExists a ≤ b ↔ a ≤ fin3Weakening b by decide

/-- Galois connection `fin3Weakening ⊣ fin3WeakeningForall` on `Fin 3`. -/
lemma gc_fin3WeakeningForall : GaloisConnection fin3Weakening fin3WeakeningForall :=
  show ∀ a b : Fin 3, fin3Weakening a ≤ b ↔ a ≤ fin3WeakeningForall b by decide

/-- Walking-arrow hyperdoctrine over `Fin 2` (`0 ≤ 1`) with nontrivial three-element Heyting chain
fibers `Fin 3`, acting as the identity on `0` and `1` and via `fin3Weakening` along the unique
non-identity arrow `0 ⟶ 1`. -/
def nonFrobeniusFin3Hyperdoctrine : Hyperdoctrine.{0} (Fin 2) where
  fiber _ := Fin 3
  reindex {X Y} _ := if X = Y then OrderHom.id else fin3Weakening
  reindex_id _ _ := by simp
  reindex_comp {X Y Z} f g φ :=
    (show ∀ (X Y Z : Fin 2) (φ : Fin 3), X ≤ Y → Y ≤ Z →
        (if X = Z then OrderHom.id else fin3Weakening) φ =
          (if X = Y then OrderHom.id else fin3Weakening)
            ((if Y = Z then OrderHom.id else fin3Weakening) φ) by decide)
      X Y Z φ (leOfHom f) (leOfHom g)
  existsQuant {X Y} _ := if X = Y then id else fin3WeakeningExists
  gc_exists {X Y} _ := by split_ifs; exacts [GaloisConnection.id, gc_fin3WeakeningExists]
  forallQuant {X Y} _ := if X = Y then id else fin3WeakeningForall
  gc_forall {X Y} _ := by split_ifs; exacts [GaloisConnection.id, gc_fin3WeakeningForall]

/-- Every fiber of `nonFrobeniusFin3Hyperdoctrine` over `X : Fin 2` is `Fin 3`. -/
lemma nonFrobeniusFin3Hyperdoctrine_fiber (X : Fin 2) :
    nonFrobeniusFin3Hyperdoctrine.fiber X = Fin 3 := rfl

/-- Evaluation of reindexing along `f : X ⟶ Y` in `nonFrobeniusFin3Hyperdoctrine`. -/
@[simp, grind =]
lemma nonFrobeniusFin3Hyperdoctrine_reindex_apply {X Y : Fin 2} (f : X ⟶ Y) (φ : Fin 3) :
    nonFrobeniusFin3Hyperdoctrine.reindex f φ =
      (if X = Y then OrderHom.id else fin3Weakening) φ := rfl

/-- Evaluation of existential quantification along `f : X ⟶ Y` in
`nonFrobeniusFin3Hyperdoctrine`. -/
@[simp, grind =]
lemma nonFrobeniusFin3Hyperdoctrine_existsQuant_apply {X Y : Fin 2} (f : X ⟶ Y) (φ : Fin 3) :
    nonFrobeniusFin3Hyperdoctrine.existsQuant f φ =
      (if X = Y then id else fin3WeakeningExists) φ := rfl

/-- Evaluation of universal quantification along `f : X ⟶ Y` in
`nonFrobeniusFin3Hyperdoctrine`. -/
@[simp, grind =]
lemma nonFrobeniusFin3Hyperdoctrine_forallQuant_apply {X Y : Fin 2} (f : X ⟶ Y) (φ : Fin 3) :
    nonFrobeniusFin3Hyperdoctrine.forallQuant f φ =
      (if X = Y then id else fin3WeakeningForall) φ := rfl

/-- Along `0 ⟶ 1` in `Fin 2`, `nonFrobeniusFin3Hyperdoctrine` fails both Heyting implication
preservation and Frobenius reciprocity (`ℓ_w(1 ⊓ w 1) = 0 ≠ 1 = ℓ_w 1 ⊓ 1`). -/
theorem not_satisfiesFrobenius_nonFrobeniusFin3Hyperdoctrine :
    ¬ nonFrobeniusFin3Hyperdoctrine.SatisfiesFrobenius
      (homOfLE (by decide : (0 : Fin 2) ≤ 1)) := by
  intro hFrob
  have h1 : fin3WeakeningExists ((1 : Fin 3) ⊓ fin3Weakening 1) = fin3WeakeningExists 1 ⊓ 1 :=
    hFrob (show nonFrobeniusFin3Hyperdoctrine.fiber 0 from (1 : Fin 3))
      (show nonFrobeniusFin3Hyperdoctrine.fiber 1 from (1 : Fin 3))
  revert h1
  decide

/-- Nontrivial negative separation witness: `nonFrobeniusFin3Hyperdoctrine` is a valid Lawvere
first-order hyperdoctrine with `[Nontrivial (Fin 3)]` fibers that fails `HasFrobenius`. -/
theorem not_hasFrobenius_nonFrobeniusFin3Hyperdoctrine :
    ¬ nonFrobeniusFin3Hyperdoctrine.HasFrobenius := fun h ↦
  not_satisfiesFrobenius_nonFrobeniusFin3Hyperdoctrine (h _)

/-- Nontrivial negative separation witness for `HasPullbackBeckChevalley`: in `Fin 2`, the
monomorphism pullback square `(0 ⟶ 1) ×_{(1)} (0 ⟶ 1)` fails existential Beck–Chevalley in
`nonFrobeniusFin3Hyperdoctrine` (`w(ℓ_w 1) = 2 ≠ 1`). -/
theorem not_hasPullbackBeckChevalley_nonFrobeniusFin3Hyperdoctrine :
    ¬ nonFrobeniusFin3Hyperdoctrine.HasPullbackBeckChevalley := by
  intro hBC
  let f : (0 : Fin 2) ⟶ 1 := homOfLE (by decide)
  have hpb : IsPullback (𝟙 (0 : Fin 2)) (𝟙 (0 : Fin 2)) f f := IsPullback.of_horiz_isIso_mono ⟨rfl⟩
  have h : fin3Weakening (fin3WeakeningExists 1) = (1 : Fin 3) :=
    (hBC hpb).reindex_existsQuant (show nonFrobeniusFin3Hyperdoctrine.fiber 0 from (1 : Fin 3))
  revert h
  decide

end NonFrobeniusWitness

end Hyperdoctrine

end CategoryTheory
