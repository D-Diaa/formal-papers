module

public import Mathlib.Order.Category.HeytAlg
public import Mathlib.Order.CompleteBooleanAlgebra
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import Mathlib.CategoryTheory.Monoidal.Types.Basic

import Mathlib.CategoryTheory.CommSq
import Mathlib.CategoryTheory.ConcreteCategory.Basic
import Mathlib.CategoryTheory.Functor.Basic
import Mathlib.CategoryTheory.Limits.Cones
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Cospan
import Mathlib.CategoryTheory.Limits.Types.Pullbacks
import Mathlib.CategoryTheory.Monoidal.Category
import Mathlib.CategoryTheory.Opposites
import Mathlib.Data.Fin.Basic
import Mathlib.Data.List.Basic
import Mathlib.Data.Set.BooleanAlgebra
import Mathlib.Data.Set.Image
import Mathlib.Data.Set.Lattice.Image
import Mathlib.Data.Set.Lattice.Order
import Mathlib.Order.BooleanAlgebra.Defs
import Mathlib.Order.BoundedOrder.Basic
import Mathlib.Order.CompleteLattice.Basic
import Mathlib.Order.CompleteLattice.Lemmas
import Mathlib.Order.GaloisConnection.Basic
import Mathlib.Order.Heyting.Basic
import Mathlib.Order.Heyting.Hom
import Mathlib.Order.Hom.BoundedLattice
import Mathlib.Order.Hom.Lattice
import Mathlib.Order.Lattice
import Mathlib.Order.Monotone.Basic

/-!
# Lawvere Heyting Hyperdoctrines, Beck–Chevalley, Frobenius Reciprocity, and Soundness

This module develops Lawvere's first-order intuitionistic hyperdoctrines with Heyting-algebra
fibers, existential and universal quantifiers adjoint to substitution, and pullback Beck–Chevalley
stability, and establishes their core logical metatheory under standard Lean axioms:

1. **Beck–Chevalley conditions and mate duality**: `SatisfiesBeckChevalley`,
   `SatisfiesUniversalBeckChevalley`, lax Beck–Chevalley inequalities, mate equivalence
   `satisfiesBeckChevalley_iff_universal`, and universal pullback Beck–Chevalley
   `universalBeckChevalley_of_isPullback`.
2. **Automatic Frobenius reciprocity**: `frobeniusReciprocity_exists_inf`,
   `frobeniusReciprocity_inf_exists`, `universal_himp_subst`, and `universal_subst_himp`, derived
   solely from Heyting implication adjunction and `map_himp`.
3. **Lawvere equality**: `lawvereEquality` along the diagonal in a Cartesian monoidal base
   category, with reflexivity, symmetry, Leibniz substitutivity, transitivity, quantifier
   elimination, and congruence.
4. **Intuitionistic first-order sequent calculus and soundness**: de Bruijn contexts, variables,
   terms, simultaneous substitutions, formulas, semantic evaluation (`evalFormula`, `evalCtx`),
   syntactic substitution (`evalFormula_substFormula`), a 22-rule sequent calculus (`Entails`),
   and `sequent_soundness`.
5. **Concrete models and non-Boolean separation**: `powerSetHeytingHyperdoctrine`,
   `heytingValuedHyperdoctrine` for any `Order.Frame`, and a nontrivial non-Boolean separation
   witness on `Fin 3` refuting excluded middle.
-/

public section

universe u v w

namespace CategoryTheory.ClosedHyperdoctrine

open CategoryTheory Opposite
open scoped MonoidalCategory

variable {C : Type u} [Category.{v} C]

/-! ## Beck–Chevalley Conditions -/

/-- A commutative square `g' ≫ f = f' ≫ g` satisfies the existential Beck–Chevalley condition for
a contravariant Heyting predicate functor `P` and existential quantifiers `existsQ` if reindexing
along `g'` followed by `existsQ f'` agrees with `existsQ f` followed by reindexing along `g`. -/
def SatisfiesBeckChevalley (P : Cᵒᵖ ⥤ HeytAlg.{w})
    (existsQ : ∀ {A B : C}, (A ⟶ B) → P.obj (op A) → P.obj (op B))
    {W X Y' Y : C} {g' : W ⟶ X} {f' : W ⟶ Y'} {f : X ⟶ Y} {g : Y' ⟶ Y}
    (_sq : CommSq g' f' f g) : Prop :=
  ∀ φ : P.obj (op X), existsQ f' (P.map g'.op φ) = P.map g.op (existsQ f φ)

/-- A commutative square `g' ≫ f = f' ≫ g` satisfies the universal Beck–Chevalley condition for a
contravariant Heyting predicate functor `P` and universal quantifiers `forallQ` if `forallQ f`
followed by reindexing along `g` agrees with reindexing along `g'` followed by `forallQ f'`. -/
def SatisfiesUniversalBeckChevalley (P : Cᵒᵖ ⥤ HeytAlg.{w})
    (forallQ : ∀ {A B : C}, (A ⟶ B) → P.obj (op A) → P.obj (op B))
    {W X Y' Y : C} {g' : W ⟶ X} {f' : W ⟶ Y'} {f : X ⟶ Y} {g : Y' ⟶ Y}
    (_sq : CommSq g' f' f g) : Prop :=
  ∀ φ : P.obj (op X), P.map g.op (forallQ f φ) = forallQ f' (P.map g'.op φ)

/-- Unfolding characterization of `SatisfiesBeckChevalley`. -/
theorem satisfiesBeckChevalley_iff (P : Cᵒᵖ ⥤ HeytAlg.{w})
    (existsQ : ∀ {A B : C}, (A ⟶ B) → P.obj (op A) → P.obj (op B))
    {W X Y' Y : C} {g' : W ⟶ X} {f' : W ⟶ Y'} {f : X ⟶ Y} {g : Y' ⟶ Y}
    (sq : CommSq g' f' f g) :
    SatisfiesBeckChevalley P existsQ sq ↔
      ∀ φ : P.obj (op X), existsQ f' (P.map g'.op φ) = P.map g.op (existsQ f φ) := by
  unfold SatisfiesBeckChevalley
  rfl

/-- Unfolding characterization of `SatisfiesUniversalBeckChevalley`. -/
theorem satisfiesUniversalBeckChevalley_iff (P : Cᵒᵖ ⥤ HeytAlg.{w})
    (forallQ : ∀ {A B : C}, (A ⟶ B) → P.obj (op A) → P.obj (op B))
    {W X Y' Y : C} {g' : W ⟶ X} {f' : W ⟶ Y'} {f : X ⟶ Y} {g : Y' ⟶ Y}
    (sq : CommSq g' f' f g) :
    SatisfiesUniversalBeckChevalley P forallQ sq ↔
      ∀ φ : P.obj (op X), P.map g.op (forallQ f φ) = forallQ f' (P.map g'.op φ) := by
  unfold SatisfiesUniversalBeckChevalley
  rfl

/-! ## Lawvere First-Order Heyting Hyperdoctrines -/

/-- A Lawvere first-order Heyting hyperdoctrine over `C` consists of a contravariant Heyting
predicate functor `pred : Cᵒᵖ ⥤ HeytAlg`, existential and universal quantifiers `existsQ` and
`forallQ` left and right adjoint to reindexing along every morphism, and the existential
Beck–Chevalley condition on all pullback squares. -/
structure HeytingHyperdoctrine.{w', u', v'} (C : Type u') [Category.{v'} C] where
  /-- Contravariant functor assigning Heyting algebras of predicates and substitution maps. -/
  pred : Cᵒᵖ ⥤ HeytAlg.{w'}
  /-- Existential quantifier along a morphism (left adjoint to reindexing). -/
  existsQ : ∀ {X Y : C}, (X ⟶ Y) → pred.obj (op X) → pred.obj (op Y)
  /-- Universal quantifier along a morphism (right adjoint to reindexing). -/
  forallQ : ∀ {X Y : C}, (X ⟶ Y) → pred.obj (op X) → pred.obj (op Y)
  /-- Adjunction `∃_f ⊣ f*`. -/
  gc_exists : ∀ {X Y : C} (f : X ⟶ Y),
    GaloisConnection (existsQ f) (fun ψ => pred.map f.op ψ)
  /-- Adjunction `f* ⊣ ∀_f`. -/
  gc_forall : ∀ {X Y : C} (f : X ⟶ Y),
    GaloisConnection (fun ψ => pred.map f.op ψ) (forallQ f)
  /-- Existential Beck–Chevalley condition on every pullback square in `C`. -/
  beckChevalley :
    ∀ {W X Y' Y : C} {g' : W ⟶ X} {f' : W ⟶ Y'} {f : X ⟶ Y} {g : Y' ⟶ Y}
      (h : IsPullback g' f' f g), SatisfiesBeckChevalley pred existsQ h.toCommSq

namespace HeytingHyperdoctrine

/-- Two Heyting hyperdoctrines over `C` are equal as soon as their predicate functors coincide,
since existential and universal quantifiers are uniquely determined by their adjunctions. -/
@[ext]
theorem ext {P Q : HeytingHyperdoctrine.{w} C} (hpred : P.pred = Q.pred) : P = Q := by
  cases P with
  | mk pred₁ ex₁ fa₁ gce₁ gcf₁ bc₁ =>
    cases Q with
    | mk pred₂ ex₂ fa₂ gce₂ gcf₂ bc₂ =>
      dsimp at hpred
      subst hpred
      have hex : @ex₁ = @ex₂ := by
        funext X Y f φ
        exact (gce₁ f).l_unique (gce₂ f) (fun _ => rfl)
      have hfa : @fa₁ = @fa₂ := by
        funext X Y f φ
        exact (gcf₁ f).u_unique (gcf₂ f) (fun _ => rfl)
      subst hex
      subst hfa
      rfl

/-- The Heyting algebra fiber of predicates over an object `X : C`. -/
abbrev fiber (P : HeytingHyperdoctrine.{w} C) (X : C) : Type w :=
  P.pred.obj (op X)

/-- Definitional characterization of `HeytingHyperdoctrine.fiber`. -/
theorem fiber_def (P : HeytingHyperdoctrine.{w} C) (X : C) :
    P.fiber X = P.pred.obj (op X) :=
  rfl

/-- Reindexing (substitution) along `f : X ⟶ Y`, packaged as a `HeytingHom`. -/
def subst (P : HeytingHyperdoctrine.{w} C) {X Y : C} (f : X ⟶ Y) :
    HeytingHom (P.fiber Y) (P.fiber X) :=
  (P.pred.map f.op).hom

/-- Unapplied definitional characterization of `HeytingHyperdoctrine.subst`. -/
theorem subst_def (P : HeytingHyperdoctrine.{w} C) {X Y : C} (f : X ⟶ Y) :
    P.subst f = (P.pred.map f.op).hom := by
  unfold subst
  rfl

/-- Application of `HeytingHyperdoctrine.subst` agrees with functorial reindexing. -/
theorem subst_apply (P : HeytingHyperdoctrine.{w} C) {X Y : C} (f : X ⟶ Y) (φ : P.fiber Y) :
    P.subst f φ = P.pred.map f.op φ := by
  unfold subst
  rfl

/-- Substitution preserves `⊤`. -/
theorem subst_top (P : HeytingHyperdoctrine.{w} C) {X Y : C} (f : X ⟶ Y) :
    P.subst f ⊤ = ⊤ :=
  map_top (P.subst f)

/-- Substitution preserves `⊥`. -/
theorem subst_bot (P : HeytingHyperdoctrine.{w} C) {X Y : C} (f : X ⟶ Y) :
    P.subst f ⊥ = ⊥ :=
  map_bot (P.subst f)

/-- Substitution preserves binary meets. -/
theorem subst_inf (P : HeytingHyperdoctrine.{w} C) {X Y : C} (f : X ⟶ Y) (φ ψ : P.fiber Y) :
    P.subst f (φ ⊓ ψ) = P.subst f φ ⊓ P.subst f ψ :=
  map_inf (P.subst f) φ ψ

/-- Substitution preserves binary joins. -/
theorem subst_sup (P : HeytingHyperdoctrine.{w} C) {X Y : C} (f : X ⟶ Y) (φ ψ : P.fiber Y) :
    P.subst f (φ ⊔ ψ) = P.subst f φ ⊔ P.subst f ψ :=
  map_sup (P.subst f) φ ψ

/-- Substitution preserves Heyting implication. -/
theorem subst_himp (P : HeytingHyperdoctrine.{w} C) {X Y : C} (f : X ⟶ Y) (φ ψ : P.fiber Y) :
    P.subst f (φ ⇨ ψ) = P.subst f φ ⇨ P.subst f ψ :=
  map_himp (P.subst f) φ ψ

/-- Substitution preserves Heyting negation (pseudocomplement). -/
theorem subst_compl (P : HeytingHyperdoctrine.{w} C) {X Y : C} (f : X ⟶ Y) (φ : P.fiber Y) :
    P.subst f φᶜ = (P.subst f φ)ᶜ :=
  map_compl (P.subst f) φ

/-- Substitution is monotone. -/
theorem subst_mono (P : HeytingHyperdoctrine.{w} C) {X Y : C} (f : X ⟶ Y) :
    Monotone (P.subst f) :=
  (P.gc_exists f).monotone_u

/-- Substitution along an identity morphism is the identity Heyting homomorphism. -/
theorem subst_id (P : HeytingHyperdoctrine.{w} C) (X : C) :
    P.subst (𝟙 X) = HeytingHom.id (P.fiber X) := by
  ext φ
  change P.pred.map (𝟙 (op X)) φ = φ
  rw [P.pred.map_id]
  rfl

/-- Applying substitution along an identity morphism leaves predicates unchanged. -/
@[simp]
theorem subst_id_apply (P : HeytingHyperdoctrine.{w} C) {X : C} (φ : P.fiber X) :
    P.subst (𝟙 X) φ = φ := by
  simpa [HeytingHom.id_apply] using DFunLike.congr_fun (P.subst_id X) φ

/-- Substitution is contravariantly functorial on composition. -/
theorem subst_comp (P : HeytingHyperdoctrine.{w} C) {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    P.subst (f ≫ g) = (P.subst f).comp (P.subst g) := by
  ext φ
  change P.pred.map (g.op ≫ f.op) φ = P.pred.map f.op (P.pred.map g.op φ)
  rw [P.pred.map_comp]
  rfl

/-- Applying substitution along a composite morphism equals iterated substitution. -/
@[simp]
theorem subst_comp_apply (P : HeytingHyperdoctrine.{w} C) {X Y Z : C}
    (f : X ⟶ Y) (g : Y ⟶ Z) (φ : P.fiber Z) :
    P.subst (f ≫ g) φ = P.subst f (P.subst g φ) := by
  simpa [HeytingHom.comp_apply] using DFunLike.congr_fun (P.subst_comp f g) φ

/-- Adjunction equivalence for existential quantification: `∃_f φ ≤ ψ ↔ φ ≤ f* ψ`. -/
theorem existsQ_le_iff (P : HeytingHyperdoctrine.{w} C) {X Y : C}
    (f : X ⟶ Y) (φ : P.fiber X) (ψ : P.fiber Y) :
    P.existsQ f φ ≤ ψ ↔ φ ≤ P.subst f ψ :=
  P.gc_exists f φ ψ

/-- Adjunction equivalence for universal quantification: `ψ ≤ ∀_f φ ↔ f* ψ ≤ φ`. -/
theorem le_forallQ_iff (P : HeytingHyperdoctrine.{w} C) {X Y : C}
    (f : X ⟶ Y) (ψ : P.fiber Y) (φ : P.fiber X) :
    ψ ≤ P.forallQ f φ ↔ P.subst f ψ ≤ φ :=
  (P.gc_forall f ψ φ).symm

/-- Unit of `∃_f ⊣ f*`. -/
theorem le_subst_existsQ (P : HeytingHyperdoctrine.{w} C) {X Y : C}
    (f : X ⟶ Y) (φ : P.fiber X) : φ ≤ P.subst f (P.existsQ f φ) :=
  (P.gc_exists f).le_u_l φ

/-- Counit of `∃_f ⊣ f*`. -/
theorem existsQ_subst_le (P : HeytingHyperdoctrine.{w} C) {X Y : C}
    (f : X ⟶ Y) (ψ : P.fiber Y) : P.existsQ f (P.subst f ψ) ≤ ψ :=
  (P.gc_exists f).l_u_le ψ

/-- Counit of `f* ⊣ ∀_f`. -/
theorem subst_forallQ_le (P : HeytingHyperdoctrine.{w} C) {X Y : C}
    (f : X ⟶ Y) (φ : P.fiber X) : P.subst f (P.forallQ f φ) ≤ φ :=
  (P.gc_forall f).l_u_le φ

/-- Unit of `f* ⊣ ∀_f`. -/
theorem le_forallQ_subst (P : HeytingHyperdoctrine.{w} C) {X Y : C}
    (f : X ⟶ Y) (ψ : P.fiber Y) : ψ ≤ P.forallQ f (P.subst f ψ) :=
  (P.gc_forall f).le_u_l ψ

/-- Existential quantification is monotone. -/
theorem existsQ_mono (P : HeytingHyperdoctrine.{w} C) {X Y : C} (f : X ⟶ Y) :
    Monotone (P.existsQ f) :=
  (P.gc_exists f).monotone_l

/-- Universal quantification is monotone. -/
theorem forallQ_mono (P : HeytingHyperdoctrine.{w} C) {X Y : C} (f : X ⟶ Y) :
    Monotone (P.forallQ f) :=
  (P.gc_forall f).monotone_u

/-- Existential quantification preserves `⊥`. -/
@[simp]
theorem existsQ_bot (P : HeytingHyperdoctrine.{w} C) {X Y : C} (f : X ⟶ Y) :
    P.existsQ f ⊥ = ⊥ :=
  (P.gc_exists f).l_bot

/-- Existential quantification preserves binary joins. -/
@[simp]
theorem existsQ_sup (P : HeytingHyperdoctrine.{w} C) {X Y : C} (f : X ⟶ Y) (φ ψ : P.fiber X) :
    P.existsQ f (φ ⊔ ψ) = P.existsQ f φ ⊔ P.existsQ f ψ :=
  (P.gc_exists f).l_sup

/-- Universal quantification preserves `⊤`. -/
@[simp]
theorem forallQ_top (P : HeytingHyperdoctrine.{w} C) {X Y : C} (f : X ⟶ Y) :
    P.forallQ f ⊤ = ⊤ :=
  (P.gc_forall f).u_top

/-- Universal quantification preserves binary meets. -/
@[simp]
theorem forallQ_inf (P : HeytingHyperdoctrine.{w} C) {X Y : C} (f : X ⟶ Y) (φ ψ : P.fiber X) :
    P.forallQ f (φ ⊓ ψ) = P.forallQ f φ ⊓ P.forallQ f ψ :=
  (P.gc_forall f).u_inf

/-- Existential quantification along an identity morphism is the identity. -/
@[simp]
theorem existsQ_id (P : HeytingHyperdoctrine.{w} C) {X : C} (φ : P.fiber X) :
    P.existsQ (𝟙 X) φ = φ :=
  le_antisymm ((P.existsQ_le_iff (𝟙 X) φ φ).2 (by simp)) (by simpa using P.le_subst_existsQ (𝟙 X) φ)

/-- Existential quantification is covariantly functorial on composition. -/
@[simp]
theorem existsQ_comp (P : HeytingHyperdoctrine.{w} C) {X Y Z : C}
    (f : X ⟶ Y) (g : Y ⟶ Z) (φ : P.fiber X) :
    P.existsQ (f ≫ g) φ = P.existsQ g (P.existsQ f φ) := by
  have hgc : GaloisConnection (fun a => P.existsQ g (P.existsQ f a)) (fun c => P.subst (f ≫ g) c) :=
    fun a c => by dsimp only; rw [P.existsQ_le_iff, P.existsQ_le_iff, P.subst_comp_apply]
  exact (P.gc_exists (f ≫ g)).l_unique hgc (fun _ => rfl)

/-- Universal quantification along an identity morphism is the identity. -/
@[simp]
theorem forallQ_id (P : HeytingHyperdoctrine.{w} C) {X : C} (φ : P.fiber X) :
    P.forallQ (𝟙 X) φ = φ :=
  le_antisymm (by simpa using P.subst_forallQ_le (𝟙 X) φ) ((P.le_forallQ_iff (𝟙 X) φ φ).2 (by simp))

/-- Universal quantification is covariantly functorial on composition. -/
@[simp]
theorem forallQ_comp (P : HeytingHyperdoctrine.{w} C) {X Y Z : C}
    (f : X ⟶ Y) (g : Y ⟶ Z) (φ : P.fiber X) :
    P.forallQ (f ≫ g) φ = P.forallQ g (P.forallQ f φ) := by
  have hgc : GaloisConnection (fun c => P.subst (f ≫ g) c) (fun a => P.forallQ g (P.forallQ f a)) :=
    fun c a => by dsimp only; rw [P.le_forallQ_iff, P.le_forallQ_iff, P.subst_comp_apply]
  exact (P.gc_forall (f ≫ g)).u_unique hgc (fun _ => rfl)

/-- Lax existential Beck–Chevalley inequality on an arbitrary commutative square. -/
theorem existsQ_subst_le_subst_existsQ (P : HeytingHyperdoctrine.{w} C)
    {W X Y' Y : C} {g' : W ⟶ X} {f' : W ⟶ Y'} {f : X ⟶ Y} {g : Y' ⟶ Y}
    (sq : CommSq g' f' f g) (φ : P.fiber X) :
    P.existsQ f' (P.subst g' φ) ≤ P.subst g (P.existsQ f φ) := by
  rw [P.existsQ_le_iff, ← P.subst_comp_apply, ← sq.w, P.subst_comp_apply]
  exact P.subst_mono g' (P.le_subst_existsQ f φ)

/-- Lax universal Beck–Chevalley inequality on an arbitrary commutative square. -/
theorem subst_forallQ_le_forallQ_subst (P : HeytingHyperdoctrine.{w} C)
    {W X Y' Y : C} {g' : W ⟶ X} {f' : W ⟶ Y'} {f : X ⟶ Y} {g : Y' ⟶ Y}
    (sq : CommSq g' f' f g) (φ : P.fiber X) :
    P.subst g (P.forallQ f φ) ≤ P.forallQ f' (P.subst g' φ) := by
  rw [P.le_forallQ_iff, ← P.subst_comp_apply, ← sq.w, P.subst_comp_apply]
  exact P.subst_mono g' (P.subst_forallQ_le f φ)

/-- Existential Beck–Chevalley equality on a pullback square, written using `P.subst`. -/
theorem existsQ_beckChevalley (P : HeytingHyperdoctrine.{w} C)
    {W X Y' Y : C} {g' : W ⟶ X} {f' : W ⟶ Y'} {f : X ⟶ Y} {g : Y' ⟶ Y}
    (h : IsPullback g' f' f g) (φ : P.fiber X) :
    P.existsQ f' (P.subst g' φ) = P.subst g (P.existsQ f φ) :=
  P.beckChevalley h φ

end HeytingHyperdoctrine

/-! ## Beck–Chevalley Mate Duality -/

/-- Mate duality between existential and universal Beck–Chevalley conditions: a commutative square
`sq : CommSq g' f' f g` satisfies the existential Beck–Chevalley condition if and only if its
transposed square `sq.flip : CommSq f' g' g f` satisfies the universal Beck–Chevalley condition. -/
theorem satisfiesBeckChevalley_iff_universal (P : HeytingHyperdoctrine.{w} C)
    {W X Y' Y : C} {g' : W ⟶ X} {f' : W ⟶ Y'} {f : X ⟶ Y} {g : Y' ⟶ Y}
    (sq : CommSq g' f' f g) :
    SatisfiesBeckChevalley P.pred P.existsQ sq ↔
      SatisfiesUniversalBeckChevalley P.pred P.forallQ sq.flip := by
  constructor
  · intro hBC ψ
    apply le_antisymm (P.subst_forallQ_le_forallQ_subst sq.flip ψ)
    have hle : ∀ φ : P.fiber X, φ ≤ P.forallQ g' (P.subst f' ψ) →
        φ ≤ P.subst f (P.forallQ g ψ) := by
      intro φ hφ
      rw [← P.existsQ_le_iff, P.le_forallQ_iff, P.subst_apply, ← hBC φ,
        ← P.subst_apply, P.existsQ_le_iff]
      exact (P.le_forallQ_iff g' φ (P.subst f' ψ)).1 hφ
    exact hle _ le_rfl
  · intro hUBC φ
    apply le_antisymm (P.existsQ_subst_le_subst_existsQ sq φ)
    have hle : ∀ ψ : P.fiber Y', P.existsQ f' (P.subst g' φ) ≤ ψ →
        P.subst g (P.existsQ f φ) ≤ ψ := by
      intro ψ hψ
      rw [P.existsQ_le_iff, ← P.le_forallQ_iff] at hψ
      rw [← P.le_forallQ_iff (f := g), P.existsQ_le_iff, P.subst_apply, hUBC ψ, ← P.subst_apply]
      exact hψ
    exact hle _ le_rfl

/-- Every pullback square in a Heyting hyperdoctrine automatically satisfies the universal
Beck–Chevalley condition, obtained from mate duality on the flipped pullback square. -/
theorem universalBeckChevalley_of_isPullback (P : HeytingHyperdoctrine.{w} C)
    {W X Y' Y : C} {g' : W ⟶ X} {f' : W ⟶ Y'} {f : X ⟶ Y} {g : Y' ⟶ Y}
    (h : IsPullback g' f' f g) :
    SatisfiesUniversalBeckChevalley P.pred P.forallQ h.toCommSq :=
  (satisfiesBeckChevalley_iff_universal P h.flip.toCommSq).1 (P.beckChevalley h.flip)

/-- Universal Beck–Chevalley equality on a pullback square, written using `P.subst`. -/
theorem HeytingHyperdoctrine.forallQ_beckChevalley (P : HeytingHyperdoctrine.{w} C)
    {W X Y' Y : C} {g' : W ⟶ X} {f' : W ⟶ Y'} {f : X ⟶ Y} {g : Y' ⟶ Y}
    (h : IsPullback g' f' f g) (φ : P.fiber X) :
    P.subst g (P.forallQ f φ) = P.forallQ f' (P.subst g' φ) :=
  universalBeckChevalley_of_isPullback P h φ

/-! ## Automatic Frobenius Reciprocity -/

/-- Automatic Frobenius reciprocity in any Heyting hyperdoctrine:
`∃_f (φ ⊓ f* ψ) = (∃_f φ) ⊓ ψ`, proved purely from Heyting implication adjunction and
`map_himp (P.subst f)`. -/
theorem frobeniusReciprocity_exists_inf (P : HeytingHyperdoctrine.{w} C) {X Y : C}
    (f : X ⟶ Y) (φ : P.fiber X) (ψ : P.fiber Y) :
    P.existsQ f (φ ⊓ P.subst f ψ) = P.existsQ f φ ⊓ ψ := by
  apply le_antisymm
  · exact le_inf (P.existsQ_mono f inf_le_left) ((P.existsQ_le_iff f _ _).2 inf_le_right)
  · rw [← le_himp_iff, P.existsQ_le_iff, P.subst_himp, le_himp_iff]
    exact P.le_subst_existsQ f (φ ⊓ P.subst f ψ)

/-- Commuted form of Frobenius reciprocity: `∃_f (f* ψ ⊓ φ) = ψ ⊓ ∃_f φ`. -/
theorem frobeniusReciprocity_inf_exists (P : HeytingHyperdoctrine.{w} C) {X Y : C}
    (f : X ⟶ Y) (ψ : P.fiber Y) (φ : P.fiber X) :
    P.existsQ f (P.subst f ψ ⊓ φ) = ψ ⊓ P.existsQ f φ := by
  rw [inf_comm, frobeniusReciprocity_exists_inf, inf_comm]

/-- Implication-existential duality: `∀_f (φ ⇨ f* ψ) = (∃_f φ) ⇨ ψ`. -/
theorem universal_himp_subst (P : HeytingHyperdoctrine.{w} C) {X Y : C}
    (f : X ⟶ Y) (φ : P.fiber X) (ψ : P.fiber Y) :
    P.forallQ f (φ ⇨ P.subst f ψ) = P.existsQ f φ ⇨ ψ := by
  apply le_antisymm
  · rw [le_himp_iff, ← frobeniusReciprocity_inf_exists, P.existsQ_le_iff, ← le_himp_iff]
    exact P.subst_forallQ_le f (φ ⇨ P.subst f ψ)
  · rw [P.le_forallQ_iff, le_himp_iff, ← P.existsQ_le_iff, frobeniusReciprocity_inf_exists]
    exact himp_inf_le

/-- Universal-implication reciprocity: `∀_f (f* ψ ⇨ φ) = ψ ⇨ ∀_f φ`. -/
theorem universal_subst_himp (P : HeytingHyperdoctrine.{w} C) {X Y : C}
    (f : X ⟶ Y) (ψ : P.fiber Y) (φ : P.fiber X) :
    P.forallQ f (P.subst f ψ ⇨ φ) = ψ ⇨ P.forallQ f φ := by
  apply le_antisymm
  · rw [le_himp_iff, P.le_forallQ_iff, P.subst_inf, ← le_himp_iff]
    exact P.subst_forallQ_le f (P.subst f ψ ⇨ φ)
  · rw [P.le_forallQ_iff, le_himp_iff, ← P.subst_inf, ← P.le_forallQ_iff]
    exact himp_inf_le

/-! ## Lawvere Equality in Cartesian Monoidal Base Categories -/

section LawvereEquality

open CartesianMonoidalCategory

variable [CartesianMonoidalCategory C]

/-- Lawvere equality on an object `X`, defined as `∃_{⟨𝟙 X, 𝟙 X⟩} ⊤ : P.fiber (X ⊗ X)`. -/
def lawvereEquality (P : HeytingHyperdoctrine.{w} C) (X : C) : P.fiber (X ⊗ X) :=
  P.existsQ (lift (𝟙 X) (𝟙 X)) ⊤

/-- Definitional identity expressing `lawvereEquality` as existential image of `⊤` along the
diagonal morphism. -/
theorem lawvereEquality_eq_diagonalExists (P : HeytingHyperdoctrine.{w} C) (X : C) :
    lawvereEquality P X = P.existsQ (lift (𝟙 X) (𝟙 X)) ⊤ := by
  unfold lawvereEquality
  rfl

/-- Universal property of Lawvere equality: `Eq_X ≤ φ ↔ Δ_X* φ = ⊤`. -/
theorem lawvereEquality_le_iff (P : HeytingHyperdoctrine.{w} C) {X : C} (φ : P.fiber (X ⊗ X)) :
    lawvereEquality P X ≤ φ ↔ P.subst (lift (𝟙 X) (𝟙 X)) φ = ⊤ := by
  rw [lawvereEquality_eq_diagonalExists, P.existsQ_le_iff, top_le_iff]

/-- Reflexivity of Lawvere equality along the diagonal. -/
theorem lawvereEquality_refl (P : HeytingHyperdoctrine.{w} C) (X : C) :
    P.subst (lift (𝟙 X) (𝟙 X)) (lawvereEquality P X) = ⊤ :=
  (lawvereEquality_le_iff P (lawvereEquality P X)).1 le_rfl

/-- Reflexivity of Lawvere equality for any generalized element `t : Γ ⟶ X`. -/
@[simp]
theorem lawvereEquality_refl_term (P : HeytingHyperdoctrine.{w} C) {Γ X : C} (t : Γ ⟶ X) :
    P.subst (lift t t) (lawvereEquality P X) = ⊤ := by
  have hcomp : lift t t = t ≫ lift (𝟙 X) (𝟙 X) := by
    apply CartesianMonoidalCategory.hom_ext <;> simp
  rw [hcomp, P.subst_comp_apply, lawvereEquality_refl, P.subst_top]

/-- Symmetry of Lawvere equality under swapping factors `⟨snd, fst⟩ : X ⊗ X ⟶ X ⊗ X`. -/
@[simp]
theorem lawvereEquality_symm (P : HeytingHyperdoctrine.{w} C) (X : C) :
    P.subst (lift (snd X X) (fst X X)) (lawvereEquality P X) = lawvereEquality P X := by
  have hdiag : lift (𝟙 X) (𝟙 X) ≫ lift (snd X X) (fst X X) = lift (𝟙 X) (𝟙 X) := by
    apply CartesianMonoidalCategory.hom_ext <;> simp
  have hle : lawvereEquality P X ≤ P.subst (lift (snd X X) (fst X X)) (lawvereEquality P X) := by
    rw [lawvereEquality_le_iff, ← P.subst_comp_apply, hdiag, lawvereEquality_refl]
  apply le_antisymm _ hle
  have hinv : lift (snd X X) (fst X X) ≫ lift (snd X X) (fst X X) = 𝟙 (X ⊗ X) := by
    apply CartesianMonoidalCategory.hom_ext <;> simp
  calc
    P.subst (lift (snd X X) (fst X X)) (lawvereEquality P X)
        ≤ P.subst (lift (snd X X) (fst X X))
            (P.subst (lift (snd X X) (fst X X)) (lawvereEquality P X)) :=
          P.subst_mono (lift (snd X X) (fst X X)) hle
    _ = lawvereEquality P X := by rw [← P.subst_comp_apply, hinv, P.subst_id_apply]

/-- Symmetry of Lawvere equality for any pair of terms `t, u : Γ ⟶ X`. -/
theorem lawvereEquality_symm_terms (P : HeytingHyperdoctrine.{w} C) {Γ X : C} (t u : Γ ⟶ X) :
    P.subst (lift t u) (lawvereEquality P X) = P.subst (lift u t) (lawvereEquality P X) := by
  have hswap : lift t u ≫ lift (snd X X) (fst X X) = lift u t := by
    apply CartesianMonoidalCategory.hom_ext <;> simp
  calc
    P.subst (lift t u) (lawvereEquality P X)
        = P.subst (lift t u) (P.subst (lift (snd X X) (fst X X)) (lawvereEquality P X)) := by
          rw [lawvereEquality_symm]
    _ = P.subst (lift u t) (lawvereEquality P X) := by
          rw [← P.subst_comp_apply, hswap]

/-- Helper pullback square `(f ▷ Γ) ≫ fst B Γ = fst A Γ ≫ f`. -/
private theorem isPullback_whiskerRight_fst {A B : C} (f : A ⟶ B) (Γ : C) :
    IsPullback (fst A Γ) (f ▷ Γ) f (fst B Γ) := by
  refine IsPullback.of_isLimit (Limits.PullbackCone.isLimitAux'
    (Limits.PullbackCone.mk (fst A Γ) (f ▷ Γ) (by simp)) fun s => ?_)
  refine ⟨lift s.fst (s.snd ≫ snd B Γ), by simp, ?_, ?_⟩
  · apply CartesianMonoidalCategory.hom_ext
    · simpa [Category.assoc] using s.condition
    · simp
  · intro m hm₁ hm₂
    apply CartesianMonoidalCategory.hom_ext
    · simpa using hm₁
    · simpa [Category.assoc] using congrArg (· ≫ snd B Γ) hm₂

/-- Helper pullback square `(X ◁ f) ≫ snd X B = snd X A ≫ f`. -/
private theorem isPullback_whiskerLeft_snd (X : C) {A B : C} (f : A ⟶ B) :
    IsPullback (X ◁ f) (snd X A) (snd X B) f := by
  refine IsPullback.of_isLimit (Limits.PullbackCone.isLimitAux'
    (Limits.PullbackCone.mk (X ◁ f) (snd X A) (by simp)) fun s => ?_)
  refine ⟨lift (s.fst ≫ fst X B) s.snd, ?_, by simp, ?_⟩
  · apply CartesianMonoidalCategory.hom_ext
    · simp
    · simpa [Category.assoc] using s.condition.symm
  · intro m hm₁ hm₂
    apply CartesianMonoidalCategory.hom_ext
    · simpa [Category.assoc] using congrArg (· ≫ fst X B) hm₁
    · simpa using hm₂

/-- Leibniz substitutivity of Lawvere equality on `(X ⊗ X) ⊗ Γ`. -/
theorem lawvereEquality_leibniz (P : HeytingHyperdoctrine.{w} C) {X Γ : C}
    (φ : P.fiber (X ⊗ Γ)) :
    P.subst (fst (X ⊗ X) Γ) (lawvereEquality P X) ⊓ P.subst (fst X X ▷ Γ) φ ≤
      P.subst (snd X X ▷ Γ) φ := by
  have hpb := isPullback_whiskerRight_fst (lift (𝟙 X) (𝟙 X)) Γ
  have hbc : P.subst (fst (X ⊗ X) Γ) (lawvereEquality P X) =
      P.existsQ (lift (𝟙 X) (𝟙 X) ▷ Γ) ⊤ := by
    rw [lawvereEquality_eq_diagonalExists, ← P.existsQ_beckChevalley hpb, P.subst_top]
  rw [hbc, ← frobeniusReciprocity_exists_inf, P.existsQ_le_iff]
  have h₁ : (lift (𝟙 X) (𝟙 X) ▷ Γ) ≫ (fst X X ▷ Γ) = 𝟙 (X ⊗ Γ) := by
    apply CartesianMonoidalCategory.hom_ext <;> simp
  have h₂ : (lift (𝟙 X) (𝟙 X) ▷ Γ) ≫ (snd X X ▷ Γ) = 𝟙 (X ⊗ Γ) := by
    apply CartesianMonoidalCategory.hom_ext <;> simp
  rw [← P.subst_comp_apply, h₁, P.subst_id_apply, ← P.subst_comp_apply, h₂, P.subst_id_apply]
  exact inf_le_right

/-- Term-level Leibniz substitutivity for `t, u : Γ ⟶ X` and `φ : P.fiber (X ⊗ Γ)`. -/
theorem lawvereEquality_subst_terms (P : HeytingHyperdoctrine.{w} C) {Γ X : C}
    (t u : Γ ⟶ X) (φ : P.fiber (X ⊗ Γ)) :
    P.subst (lift t u) (lawvereEquality P X) ⊓ P.subst (lift t (𝟙 Γ)) φ ≤
      P.subst (lift u (𝟙 Γ)) φ := by
  let g : Γ ⟶ (X ⊗ X) ⊗ Γ := lift (lift t u) (𝟙 Γ)
  have h₀ : g ≫ fst (X ⊗ X) Γ = lift t u := by simp [g]
  have h₁ : g ≫ (fst X X ▷ Γ) = lift t (𝟙 Γ) := by
    apply CartesianMonoidalCategory.hom_ext <;> simp [g]
  have h₂ : g ≫ (snd X X ▷ Γ) = lift u (𝟙 Γ) := by
    apply CartesianMonoidalCategory.hom_ext <;> simp [g]
  simpa [P.subst_inf, ← P.subst_comp_apply, h₀, h₁, h₂] using
    P.subst_mono g (lawvereEquality_leibniz P φ)

/-- Transitivity of Lawvere equality for any three terms `t, u, v : Γ ⟶ X`. -/
theorem lawvereEquality_trans_terms (P : HeytingHyperdoctrine.{w} C) {Γ X : C}
    (t u v : Γ ⟶ X) :
    P.subst (lift t u) (lawvereEquality P X) ⊓ P.subst (lift u v) (lawvereEquality P X) ≤
      P.subst (lift t v) (lawvereEquality P X) := by
  let ψ : P.fiber (X ⊗ Γ) :=
    P.subst (lift (fst X Γ) (snd X Γ ≫ v)) (lawvereEquality P X)
  have hle := lawvereEquality_subst_terms P u t ψ
  have hu : lift u (𝟙 Γ) ≫ lift (fst X Γ) (snd X Γ ≫ v) = lift u v := by
    apply CartesianMonoidalCategory.hom_ext <;> simp
  have ht : lift t (𝟙 Γ) ≫ lift (fst X Γ) (snd X Γ ≫ v) = lift t v := by
    apply CartesianMonoidalCategory.hom_ext <;> simp
  rw [lawvereEquality_symm_terms P u t] at hle
  simpa [ψ, ← P.subst_comp_apply, hu, ht] using hle

/-- Object-level transitivity of Lawvere equality on `(X ⊗ X) ⊗ X`. -/
theorem lawvereEquality_trans (P : HeytingHyperdoctrine.{w} C) (X : C) :
    P.subst (fst (X ⊗ X) X) (lawvereEquality P X) ⊓
        P.subst (lift (fst (X ⊗ X) X ≫ snd X X) (snd (X ⊗ X) X)) (lawvereEquality P X) ≤
      P.subst (lift (fst (X ⊗ X) X ≫ fst X X) (snd (X ⊗ X) X)) (lawvereEquality P X) := by
  have hfst : lift (fst (X ⊗ X) X ≫ fst X X) (fst (X ⊗ X) X ≫ snd X X) = fst (X ⊗ X) X := by
    apply CartesianMonoidalCategory.hom_ext <;> simp
  simpa [hfst] using lawvereEquality_trans_terms P
    (fst (X ⊗ X) X ≫ fst X X) (fst (X ⊗ X) X ≫ snd X X) (snd (X ⊗ X) X)

/-- Existential quantifier elimination against Lawvere equality:
`∃_{fst} (Eq_X ⊓ snd* φ) = φ`. -/
@[simp]
theorem existsQ_fst_lawvereEquality_inf_snd (P : HeytingHyperdoctrine.{w} C) {X : C}
    (φ : P.fiber X) :
    P.existsQ (fst X X) (lawvereEquality P X ⊓ P.subst (snd X X) φ) = φ := by
  rw [lawvereEquality_eq_diagonalExists, ← frobeniusReciprocity_exists_inf,
    ← P.subst_comp_apply, lift_snd, P.subst_id_apply, top_inf_eq, ← P.existsQ_comp,
    lift_fst, P.existsQ_id]

/-- Universal quantifier elimination against Lawvere equality:
`∀_{fst} (Eq_X ⇨ snd* φ) = φ`. -/
@[simp]
theorem forallQ_fst_lawvereEquality_himp_snd (P : HeytingHyperdoctrine.{w} C) {X : C}
    (φ : P.fiber X) :
    P.forallQ (fst X X) (lawvereEquality P X ⇨ P.subst (snd X X) φ) = φ := by
  have haux : ∀ ψ : P.fiber X,
      P.existsQ (snd X X) (lawvereEquality P X ⊓ P.subst (fst X X) ψ) = ψ := fun ψ => by
    rw [lawvereEquality_eq_diagonalExists, ← frobeniusReciprocity_exists_inf,
      ← P.subst_comp_apply, lift_fst, P.subst_id_apply, top_inf_eq, ← P.existsQ_comp,
      lift_snd, P.existsQ_id]
  apply le_antisymm
  · have hle : lawvereEquality P X ⊓ P.subst (fst X X)
        (P.forallQ (fst X X) (lawvereEquality P X ⇨ P.subst (snd X X) φ)) ≤
        P.subst (snd X X) φ := by
      rw [inf_comm, ← le_himp_iff]
      exact P.subst_forallQ_le (fst X X) (lawvereEquality P X ⇨ P.subst (snd X X) φ)
    rw [← P.existsQ_le_iff, haux] at hle
    exact hle
  · rw [P.le_forallQ_iff, le_himp_iff, inf_comm, ← P.existsQ_le_iff, haux]

/-- Congruence of Lawvere equality under any morphism `f : X ⟶ Y`. -/
theorem lawvereEquality_congr (P : HeytingHyperdoctrine.{w} C) {X Y : C} (f : X ⟶ Y) :
    lawvereEquality P X ≤ P.subst (f ⊗ₘ f) (lawvereEquality P Y) := by
  rw [lawvereEquality_le_iff, ← P.subst_comp_apply]
  have hdiag : lift (𝟙 X) (𝟙 X) ≫ (f ⊗ₘ f) = lift f f := by
    apply CartesianMonoidalCategory.hom_ext <;> simp
  rw [hdiag, lawvereEquality_refl_term]

/-- Term-level congruence of Lawvere equality under any morphism `f : X ⟶ Y`. -/
theorem lawvereEquality_congr_terms (P : HeytingHyperdoctrine.{w} C) {Γ X Y : C}
    (f : X ⟶ Y) (t u : Γ ⟶ X) :
    P.subst (lift t u) (lawvereEquality P X) ≤
      P.subst (lift (t ≫ f) (u ≫ f)) (lawvereEquality P Y) := by
  have hcomp : lift t u ≫ (f ⊗ₘ f) = lift (t ≫ f) (u ≫ f) := by
    apply CartesianMonoidalCategory.hom_ext <;> simp
  calc
    P.subst (lift t u) (lawvereEquality P X)
        ≤ P.subst (lift t u) (P.subst (f ⊗ₘ f) (lawvereEquality P Y)) :=
          P.subst_mono (lift t u) (lawvereEquality_congr P f)
    _ = P.subst (lift (t ≫ f) (u ≫ f)) (lawvereEquality P Y) := by
          rw [← P.subst_comp_apply, hcomp]

end LawvereEquality

/-! ## Intuitionistic First-Order Sequent Calculus and Soundness -/

section FirstOrderLogic

open CartesianMonoidalCategory

variable [CartesianMonoidalCategory C]

/-- Semantic object interpreting a typed context `Γ : List C` as a right-nested Cartesian
product, with the empty context interpreted as the terminal object `𝟙_ C`. -/
@[expose] def evalObj : List C → C
  | [] => 𝟙_ C
  | X :: Γ => X ⊗ evalObj Γ

/-- Unfolding lemma for `evalObj` on the empty context. -/
@[simp] theorem evalObj_nil : evalObj ([] : List C) = 𝟙_ C := rfl

/-- Unfolding lemma for `evalObj` on a cons context. -/
@[simp] theorem evalObj_cons (X : C) (Γ : List C) : evalObj (X :: Γ) = X ⊗ evalObj Γ := rfl

/-- Typed de Bruijn variables indexing into a context `Γ : List C`. -/
inductive Var : List C → C → Type u
  /-- The head variable of type `X` in context `X :: Γ`. -/
  | zero {Γ : List C} {X : C} : Var (X :: Γ) X
  /-- Weakening a variable of type `Y` from context `Γ` to `X :: Γ`. -/
  | succ {Γ : List C} {X Y : C} : Var Γ Y → Var (X :: Γ) Y

/-- Semantic projection morphism interpreting a typed de Bruijn variable. -/
def evalVar : ∀ {Γ : List C} {X : C}, Var Γ X → (evalObj Γ ⟶ X)
  | _ :: _, _, .zero => fst _ _
  | _ :: _, _, .succ v => snd _ _ ≫ evalVar v

/-- Unfolding lemma for `evalVar` on `Var.zero`. -/
@[simp] theorem evalVar_zero {Γ : List C} {X : C} :
    evalVar (Var.zero (Γ := Γ) (X := X)) = fst X (evalObj Γ) := by
  rw [evalVar]; rfl

/-- Unfolding lemma for `evalVar` on `Var.succ`. -/
@[simp] theorem evalVar_succ {Γ : List C} {X Y : C} (v : Var Γ Y) :
    evalVar (Var.succ (X := X) v) = snd X (evalObj Γ) ≫ evalVar v := by
  rw [evalVar]; rfl

/-- Typed terms in a context `Γ : List C` built from de Bruijn variables, morphisms of `C`,
the terminal constant, and Cartesian pairs. -/
inductive Term : List C → C → Type (max u v)
  /-- A variable term. -/
  | var {Γ : List C} {X : C} : Var Γ X → Term Γ X
  /-- Application of a morphism `f : X ⟶ Y` to a term of sort `X`. -/
  | app {Γ : List C} {X Y : C} : (X ⟶ Y) → Term Γ X → Term Γ Y
  /-- The unique term of terminal sort `𝟙_ C`. -/
  | unit {Γ : List C} : Term Γ (𝟙_ C)
  /-- Pairing two terms into a product sort. -/
  | pair {Γ : List C} {X Y : C} : Term Γ X → Term Γ Y → Term Γ (X ⊗ Y)

/-- Semantic interpretation of a typed term as a morphism `evalObj Γ ⟶ X`. -/
def evalTerm : ∀ {Γ : List C} {X : C}, Term Γ X → (evalObj Γ ⟶ X)
  | _, _, .var v => evalVar v
  | _, _, .app f t => evalTerm t ≫ f
  | _, _, .unit => toUnit _
  | _, _, .pair t u => lift (evalTerm t) (evalTerm u)

/-- Unfolding lemma for `evalTerm` on variables. -/
@[simp] theorem evalTerm_var {Γ : List C} {X : C} (v : Var Γ X) :
    evalTerm (Term.var v) = evalVar v := by
  rw [evalTerm]

/-- Unfolding lemma for `evalTerm` on morphism application. -/
@[simp] theorem evalTerm_app {Γ : List C} {X Y : C} (f : X ⟶ Y) (t : Term Γ X) :
    evalTerm (Term.app f t) = evalTerm t ≫ f := by
  rw [evalTerm]

/-- Unfolding lemma for `evalTerm` on the terminal term. -/
@[simp] theorem evalTerm_unit {Γ : List C} :
    evalTerm (Term.unit (Γ := Γ)) = toUnit (evalObj Γ) := by
  rw [evalTerm]

/-- Unfolding lemma for `evalTerm` on pairs. -/
@[simp] theorem evalTerm_pair {Γ : List C} {X Y : C} (t : Term Γ X) (u : Term Γ Y) :
    evalTerm (Term.pair t u) = lift (evalTerm t) (evalTerm u) := by
  rw [evalTerm]

/-- Weakening a term from context `Γ` to `X :: Γ` by shifting all de Bruijn indices. -/
def weakenTerm {Γ : List C} {X Y : C} : Term Γ Y → Term (X :: Γ) Y
  | .var v => .var (.succ v)
  | .app f t => .app f (weakenTerm t)
  | .unit => .unit
  | .pair t u => .pair (weakenTerm t) (weakenTerm u)

/-- Semantic effect of weakening a term: precomposition with `snd X (evalObj Γ)`. -/
@[simp]
theorem evalTerm_weakenTerm {Γ : List C} {X Y : C} (t : Term Γ Y) :
    evalTerm (weakenTerm (X := X) t) = snd X (evalObj Γ) ≫ evalTerm t := by
  induction t with
  | var v => simp [weakenTerm]
  | app f t ih => simp [weakenTerm, ih, Category.assoc]
  | unit => exact toUnit_unique _ _
  | pair t u iht ihu => apply CartesianMonoidalCategory.hom_ext <;> simp [weakenTerm, iht, ihu]

/-- Simultaneous substitutions `Subst Δ Γ` assigning a `Δ`-term to each variable in `Γ`. -/
inductive Subst : List C → List C → Type (max u v)
  /-- The empty substitution into the empty context. -/
  | nil {Δ : List C} : Subst Δ []
  /-- Extending a substitution by a term for the head variable. -/
  | cons {Δ Γ : List C} {X : C} : Term Δ X → Subst Δ Γ → Subst Δ (X :: Γ)

/-- Semantic interpretation of a simultaneous substitution as `evalObj Δ ⟶ evalObj Γ`. -/
def evalSubst : ∀ {Δ Γ : List C}, Subst Δ Γ → (evalObj Δ ⟶ evalObj Γ)
  | _, _, .nil => toUnit _
  | _, _, .cons t σ => lift (evalTerm t) (evalSubst σ)

/-- Unfolding lemma for `evalSubst` on `Subst.nil`. -/
@[simp] theorem evalSubst_nil {Δ : List C} :
    evalSubst (Subst.nil (Δ := Δ)) = toUnit (evalObj Δ) := by
  rw [evalSubst]

/-- Unfolding lemma for `evalSubst` on `Subst.cons`. -/
@[simp] theorem evalSubst_cons {Δ Γ : List C} {X : C} (t : Term Δ X) (σ : Subst Δ Γ) :
    evalSubst (Subst.cons t σ) = lift (evalTerm t) (evalSubst σ) := by
  rw [evalSubst]

/-- Looking up a de Bruijn variable in a simultaneous substitution. -/
def applySubstVar : ∀ {Δ Γ : List C} {X : C}, Subst Δ Γ → Var Γ X → Term Δ X
  | _, _, _, .cons t _, .zero => t
  | _, _, _, .cons _ σ, .succ v => applySubstVar σ v

/-- Applying a simultaneous substitution to a term. -/
def substTerm {Δ Γ : List C} {X : C} (σ : Subst Δ Γ) : Term Γ X → Term Δ X
  | .var v => applySubstVar σ v
  | .app f t => .app f (substTerm σ t)
  | .unit => .unit
  | .pair t u => .pair (substTerm σ t) (substTerm σ u)

/-- Semantic substitution lemma for variables. -/
theorem evalTerm_applySubstVar {Δ Γ : List C} {X : C} (σ : Subst Δ Γ) (v : Var Γ X) :
    evalTerm (applySubstVar σ v) = evalSubst σ ≫ evalVar v := by
  induction v with
  | zero => cases σ with | cons t σ' => simp [applySubstVar]
  | succ v ih => cases σ with | cons t σ' => simp [applySubstVar, ih]

/-- Semantic substitution lemma for typed terms. -/
@[simp]
theorem evalTerm_substTerm {Δ Γ : List C} {X : C} (σ : Subst Δ Γ) (t : Term Γ X) :
    evalTerm (substTerm σ t) = evalSubst σ ≫ evalTerm t := by
  induction t with
  | var v => simp [substTerm, evalTerm_applySubstVar]
  | app f t ih => simp [substTerm, ih, Category.assoc]
  | unit => exact toUnit_unique _ _
  | pair t u iht ihu => apply CartesianMonoidalCategory.hom_ext <;> simp [substTerm, iht, ihu]

/-- Weakening the target context of a substitution from `Δ` to `X :: Δ`. -/
def weakenSubst {Δ Γ : List C} {X : C} : Subst Δ Γ → Subst (X :: Δ) Γ
  | .nil => .nil
  | .cons t σ => .cons (weakenTerm t) (weakenSubst σ)

/-- Semantic effect of weakening a substitution. -/
@[simp]
theorem evalSubst_weakenSubst {Δ Γ : List C} {X : C} (σ : Subst Δ Γ) :
    evalSubst (weakenSubst (X := X) σ) = snd X (evalObj Δ) ≫ evalSubst σ := by
  induction σ with
  | nil => exact toUnit_unique _ _
  | cons t σ ih => apply CartesianMonoidalCategory.hom_ext <;> simp [weakenSubst, ih]

/-- The identity substitution on a context `Γ`. -/
def idSubst : (Γ : List C) → Subst Γ Γ
  | [] => .nil
  | X :: Γ => .cons (.var .zero) (weakenSubst (X := X) (idSubst Γ))

/-- The identity substitution evaluates to `𝟙 (evalObj Γ)`. -/
@[simp]
theorem evalSubst_idSubst (Γ : List C) : evalSubst (idSubst Γ) = 𝟙 (evalObj Γ) := by
  induction Γ with
  | nil => exact toUnit_unique _ _
  | cons X Γ ih => apply CartesianMonoidalCategory.hom_ext <;> simp [idSubst, ih]

/-- Lifting a substitution `σ : Subst Δ Γ` under a newly bound variable of sort `X`. -/
def liftSubst (X : C) {Δ Γ : List C} (σ : Subst Δ Γ) : Subst (X :: Δ) (X :: Γ) :=
  .cons (.var .zero) (weakenSubst (X := X) σ)

/-- Lifting a substitution under a binder of sort `X` evaluates to `X ◁ evalSubst σ`. -/
@[simp]
theorem evalSubst_liftSubst (X : C) {Δ Γ : List C} (σ : Subst Δ Γ) :
    evalSubst (liftSubst X σ) = X ◁ evalSubst σ := by
  apply CartesianMonoidalCategory.hom_ext <;> simp [liftSubst]

/-- Substitution instantiating the head variable of `X :: Γ` with `t : Term Γ X`. -/
def singleSubst {Γ : List C} {X : C} (t : Term Γ X) : Subst Γ (X :: Γ) :=
  .cons t (idSubst Γ)

/-- Semantic evaluation of `singleSubst t`. -/
@[simp]
theorem evalSubst_singleSubst {Γ : List C} {X : C} (t : Term Γ X) :
    evalSubst (singleSubst t) = lift (evalTerm t) (𝟙 (evalObj Γ)) := by
  simp [singleSubst]

/-- Weakening substitution from `X :: Γ` to `Γ`. -/
def weaken1Subst (X : C) (Γ : List C) : Subst (X :: Γ) Γ :=
  weakenSubst (X := X) (idSubst Γ)

/-- Semantic evaluation of `weaken1Subst X Γ` is `snd X (evalObj Γ)`. -/
@[simp]
theorem evalSubst_weaken1Subst (X : C) (Γ : List C) :
    evalSubst (weaken1Subst X Γ) = snd X (evalObj Γ) := by
  simp [weaken1Subst]

/-- First-order intuitionistic formulas in context `Γ` over a Heyting hyperdoctrine `P`. -/
inductive Formula (P : HeytingHyperdoctrine.{w} C) : List C → Type (max u v w)
  /-- Atomic predicate `α ∈ P(X)` applied to a term `t : Term Γ X`. -/
  | atom {Γ : List C} {X : C} : P.fiber X → Term Γ X → Formula P Γ
  /-- Lawvere equality formula `t =_X u`. -/
  | eq {Γ : List C} {X : C} : Term Γ X → Term Γ X → Formula P Γ
  /-- Logical truth `⊤`. -/
  | top {Γ : List C} : Formula P Γ
  /-- Logical falsity `⊥`. -/
  | bot {Γ : List C} : Formula P Γ
  /-- Conjunction `φ ∧ ψ`. -/
  | conj {Γ : List C} : Formula P Γ → Formula P Γ → Formula P Γ
  /-- Disjunction `φ ∨ ψ`. -/
  | disj {Γ : List C} : Formula P Γ → Formula P Γ → Formula P Γ
  /-- Intuitionistic implication `φ → ψ`. -/
  | imp {Γ : List C} : Formula P Γ → Formula P Γ → Formula P Γ
  /-- Intuitionistic negation `¬φ`. -/
  | neg {Γ : List C} : Formula P Γ → Formula P Γ
  /-- Existential quantification `∃ x : X, φ`. -/
  | ex {Γ : List C} (X : C) : Formula P (X :: Γ) → Formula P Γ
  /-- Universal quantification `∀ x : X, φ`. -/
  | all {Γ : List C} (X : C) : Formula P (X :: Γ) → Formula P Γ

/-- Capture-avoiding simultaneous substitution on first-order formulas. -/
def substFormula {P : HeytingHyperdoctrine.{w} C} {Δ Γ : List C} (σ : Subst Δ Γ) :
    Formula P Γ → Formula P Δ
  | .atom α t => .atom α (substTerm σ t)
  | .eq t u => .eq (substTerm σ t) (substTerm σ u)
  | .top => .top
  | .bot => .bot
  | .conj φ ψ => .conj (substFormula σ φ) (substFormula σ ψ)
  | .disj φ ψ => .disj (substFormula σ φ) (substFormula σ ψ)
  | .imp φ ψ => .imp (substFormula σ φ) (substFormula σ ψ)
  | .neg φ => .neg (substFormula σ φ)
  | .ex X φ => .ex X (substFormula (liftSubst X σ) φ)
  | .all X φ => .all X (substFormula (liftSubst X σ) φ)

/-- Weakening a formula from context `Γ` to `X :: Γ`. -/
def weakenFormula {P : HeytingHyperdoctrine.{w} C} {Γ : List C} (X : C) (φ : Formula P Γ) :
    Formula P (X :: Γ) :=
  substFormula (weaken1Subst X Γ) φ

/-- Instantiating the head variable of `φ : Formula P (X :: Γ)` with `t : Term Γ X`. -/
def instFormula {P : HeytingHyperdoctrine.{w} C} {Γ : List C} {X : C}
    (t : Term Γ X) (φ : Formula P (X :: Γ)) : Formula P Γ :=
  substFormula (singleSubst t) φ

/-- Semantic interpretation of a formula `φ : Formula P Γ` in `P.fiber (evalObj Γ)`. -/
def evalFormula (P : HeytingHyperdoctrine.{w} C) :
    ∀ {Γ : List C}, Formula P Γ → P.fiber (evalObj Γ)
  | _, .atom α t => P.subst (evalTerm t) α
  | _, .eq (X := X) t u => P.subst (lift (evalTerm t) (evalTerm u)) (lawvereEquality P X)
  | _, .top => ⊤
  | _, .bot => ⊥
  | _, .conj φ ψ => evalFormula P φ ⊓ evalFormula P ψ
  | _, .disj φ ψ => evalFormula P φ ⊔ evalFormula P ψ
  | _, .imp φ ψ => evalFormula P φ ⇨ evalFormula P ψ
  | _, .neg φ => (evalFormula P φ)ᶜ
  | Γ, .ex X φ => P.existsQ (snd X (evalObj Γ)) (evalFormula P φ)
  | Γ, .all X φ => P.forallQ (snd X (evalObj Γ)) (evalFormula P φ)

/-- Semantic interpretation of an assumption list `Δ : List (Formula P Γ)` as the finite meet of
its formulas in `P.fiber (evalObj Γ)`. -/
def evalCtx (P : HeytingHyperdoctrine.{w} C) {Γ : List C} :
    List (Formula P Γ) → P.fiber (evalObj Γ)
  | [] => ⊤
  | φ :: Δ => evalFormula P φ ⊓ evalCtx P Δ

/-- Unfolding lemma for `evalCtx` on the empty assumption list. -/
@[simp] theorem evalCtx_nil (P : HeytingHyperdoctrine.{w} C) {Γ : List C} :
    evalCtx P ([] : List (Formula P Γ)) = ⊤ := by
  rw [evalCtx]

/-- Unfolding lemma for `evalCtx` on a cons assumption list. -/
@[simp] theorem evalCtx_cons (P : HeytingHyperdoctrine.{w} C) {Γ : List C}
    (φ : Formula P Γ) (Δ : List (Formula P Γ)) :
    evalCtx P (φ :: Δ) = evalFormula P φ ⊓ evalCtx P Δ := by
  rw [evalCtx]

/-- Syntactic substitution commutes with semantic interpretation, proved by structural induction
using functoriality of `P`, Heyting homomorphisms, and pullback Beck–Chevalley on
`(X ◁ evalSubst σ) ≫ snd = snd ≫ evalSubst σ`. -/
theorem evalFormula_substFormula (P : HeytingHyperdoctrine.{w} C)
    {Δ Γ : List C} (σ : Subst Δ Γ) (φ : Formula P Γ) :
    evalFormula P (substFormula σ φ) = P.subst (evalSubst σ) (evalFormula P φ) := by
  induction φ generalizing Δ with
  | atom α t =>
    simp only [substFormula, evalFormula, evalTerm_substTerm, P.subst_comp_apply]
  | eq t u =>
    have hpair : lift (evalSubst σ ≫ evalTerm t) (evalSubst σ ≫ evalTerm u) =
        evalSubst σ ≫ lift (evalTerm t) (evalTerm u) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp
    simp only [substFormula, evalFormula, evalTerm_substTerm, hpair, P.subst_comp_apply]
  | top =>
    simp only [substFormula, evalFormula, P.subst_top]
  | bot =>
    simp only [substFormula, evalFormula, P.subst_bot]
  | conj φ ψ ihφ ihψ =>
    simp only [substFormula, evalFormula, P.subst_inf, ihφ, ihψ]
  | disj φ ψ ihφ ihψ =>
    simp only [substFormula, evalFormula, P.subst_sup, ihφ, ihψ]
  | imp φ ψ ihφ ihψ =>
    simp only [substFormula, evalFormula, P.subst_himp, ihφ, ihψ]
  | neg φ ihφ =>
    simp only [substFormula, evalFormula, P.subst_compl, ihφ]
  | ex X φ ih =>
    have hpb := isPullback_whiskerLeft_snd X (evalSubst σ)
    simp only [substFormula, evalFormula]
    rw [ih (liftSubst X σ), evalSubst_liftSubst]
    exact P.existsQ_beckChevalley hpb (evalFormula P φ)
  | all X φ ih =>
    have hpb := isPullback_whiskerLeft_snd X (evalSubst σ)
    simp only [substFormula, evalFormula]
    rw [ih (liftSubst X σ), evalSubst_liftSubst]
    exact (P.forallQ_beckChevalley hpb (evalFormula P φ)).symm

/-- Semantic effect of weakening a formula: reindexing along `snd X (evalObj Γ)`. -/
@[simp]
theorem evalFormula_weakenFormula (P : HeytingHyperdoctrine.{w} C) {Γ : List C}
    (X : C) (φ : Formula P Γ) :
    evalFormula P (weakenFormula X φ) = P.subst (snd X (evalObj Γ)) (evalFormula P φ) := by
  rw [weakenFormula, evalFormula_substFormula, evalSubst_weaken1Subst]; rfl

/-- Semantic effect of instantiating a head variable with a term `t`. -/
@[simp]
theorem evalFormula_instFormula (P : HeytingHyperdoctrine.{w} C) {Γ : List C} {X : C}
    (t : Term Γ X) (φ : Formula P (X :: Γ)) :
    evalFormula P (instFormula t φ) =
      P.subst (lift (evalTerm t) (𝟙 (evalObj Γ))) (evalFormula P φ) := by
  rw [instFormula, evalFormula_substFormula, evalSubst_singleSubst]; rfl

/-- Syntactic substitution commutes with semantic evaluation of assumption lists. -/
theorem evalCtx_map_substFormula (P : HeytingHyperdoctrine.{w} C)
    {Δ Γ : List C} (σ : Subst Δ Γ) (Φ : List (Formula P Γ)) :
    evalCtx P (Φ.map (substFormula σ)) = P.subst (evalSubst σ) (evalCtx P Φ) := by
  induction Φ with
  | nil => simp
  | cons φ Φ ih => simp [evalFormula_substFormula, ih]

/-- Weakening an assumption list reindexes its interpretation along `snd X (evalObj Γ)`. -/
@[simp]
theorem evalCtx_map_weakenFormula (P : HeytingHyperdoctrine.{w} C) {Γ : List C}
    (X : C) (Δ : List (Formula P Γ)) :
    evalCtx P (Δ.map (weakenFormula X)) = P.subst (snd X (evalObj Γ)) (evalCtx P Δ) := by
  change evalCtx P (Δ.map (substFormula (weaken1Subst X Γ))) =
    P.subst (snd X (evalObj Γ)) (evalCtx P Δ)
  rw [evalCtx_map_substFormula, evalSubst_weaken1Subst]; rfl

/-- Intuitionistic first-order sequent calculus with equality in a typed context `Γ`. -/
inductive Entails (P : HeytingHyperdoctrine.{w} C) :
    ∀ {Γ : List C}, List (Formula P Γ) → Formula P Γ → Prop
  /-- Identity axiom. -/
  | ax {Γ : List C} {Δ : List (Formula P Γ)} {φ : Formula P Γ} : φ ∈ Δ → Entails P Δ φ
  /-- Structural weakening. -/
  | weak {Γ : List C} {Δ : List (Formula P Γ)} {ψ φ : Formula P Γ} :
      Entails P Δ φ → Entails P (ψ :: Δ) φ
  /-- Structural cut. -/
  | cut {Γ : List C} {Δ : List (Formula P Γ)} {ψ φ : Formula P Γ} :
      Entails P Δ ψ → Entails P (ψ :: Δ) φ → Entails P Δ φ
  /-- Explicit simultaneous substitution rule. -/
  | substRule {Δ' Γ : List C} {Φ : List (Formula P Γ)} {φ : Formula P Γ} (σ : Subst Δ' Γ) :
      Entails P Φ φ → Entails P (Φ.map (substFormula σ)) (substFormula σ φ)
  /-- Right introduction of `⊤`. -/
  | topR {Γ : List C} {Δ : List (Formula P Γ)} : Entails P Δ .top
  /-- Left elimination of `⊥`. -/
  | botL {Γ : List C} {Δ : List (Formula P Γ)} {φ : Formula P Γ} :
      Entails P Δ .bot → Entails P Δ φ
  /-- Right introduction of conjunction. -/
  | conjR {Γ : List C} {Δ : List (Formula P Γ)} {φ ψ : Formula P Γ} :
      Entails P Δ φ → Entails P Δ ψ → Entails P Δ (.conj φ ψ)
  /-- First projection of conjunction. -/
  | conjL₁ {Γ : List C} {Δ : List (Formula P Γ)} {φ ψ : Formula P Γ} :
      Entails P Δ (.conj φ ψ) → Entails P Δ φ
  /-- Second projection of conjunction. -/
  | conjL₂ {Γ : List C} {Δ : List (Formula P Γ)} {φ ψ : Formula P Γ} :
      Entails P Δ (.conj φ ψ) → Entails P Δ ψ
  /-- First right introduction of disjunction. -/
  | disjR₁ {Γ : List C} {Δ : List (Formula P Γ)} {φ ψ : Formula P Γ} :
      Entails P Δ φ → Entails P Δ (.disj φ ψ)
  /-- Second right introduction of disjunction. -/
  | disjR₂ {Γ : List C} {Δ : List (Formula P Γ)} {φ ψ : Formula P Γ} :
      Entails P Δ ψ → Entails P Δ (.disj φ ψ)
  /-- Left elimination of disjunction. -/
  | disjL {Γ : List C} {Δ : List (Formula P Γ)} {φ ψ χ : Formula P Γ} :
      Entails P Δ (.disj φ ψ) → Entails P (φ :: Δ) χ → Entails P (ψ :: Δ) χ → Entails P Δ χ
  /-- Right introduction of implication. -/
  | impR {Γ : List C} {Δ : List (Formula P Γ)} {φ ψ : Formula P Γ} :
      Entails P (φ :: Δ) ψ → Entails P Δ (.imp φ ψ)
  /-- Left elimination of implication (modus ponens). -/
  | impL {Γ : List C} {Δ : List (Formula P Γ)} {φ ψ : Formula P Γ} :
      Entails P Δ (.imp φ ψ) → Entails P Δ φ → Entails P Δ ψ
  /-- Right introduction of negation. -/
  | negR {Γ : List C} {Δ : List (Formula P Γ)} {φ : Formula P Γ} :
      Entails P (φ :: Δ) .bot → Entails P Δ (.neg φ)
  /-- Left elimination of negation. -/
  | negL {Γ : List C} {Δ : List (Formula P Γ)} {φ : Formula P Γ} :
      Entails P Δ (.neg φ) → Entails P Δ φ → Entails P Δ .bot
  /-- Right introduction of existential quantification. -/
  | exR {Γ : List C} {X : C} {Δ : List (Formula P Γ)} {φ : Formula P (X :: Γ)} (t : Term Γ X) :
      Entails P Δ (instFormula t φ) → Entails P Δ (.ex X φ)
  /-- Left elimination of existential quantification. -/
  | exL {Γ : List C} {X : C} {Δ : List (Formula P Γ)} {φ : Formula P (X :: Γ)}
      {ψ : Formula P Γ} :
      Entails P Δ (.ex X φ) →
      Entails P (φ :: Δ.map (weakenFormula X)) (weakenFormula X ψ) →
      Entails P Δ ψ
  /-- Right introduction of universal quantification. -/
  | allR {Γ : List C} {X : C} {Δ : List (Formula P Γ)} {φ : Formula P (X :: Γ)} :
      Entails P (Δ.map (weakenFormula X)) φ → Entails P Δ (.all X φ)
  /-- Left elimination of universal quantification. -/
  | allL {Γ : List C} {X : C} {Δ : List (Formula P Γ)} {φ : Formula P (X :: Γ)} (t : Term Γ X) :
      Entails P Δ (.all X φ) → Entails P Δ (instFormula t φ)
  /-- Reflexivity of equality. -/
  | eqRefl {Γ : List C} {X : C} {Δ : List (Formula P Γ)} (t : Term Γ X) :
      Entails P Δ (.eq t t)
  /-- Substitutivity (Leibniz rule) for equality. -/
  | eqSubst {Γ : List C} {X : C} {Δ : List (Formula P Γ)}
      (t u : Term Γ X) (φ : Formula P (X :: Γ)) :
      Entails P Δ (.eq t u) → Entails P Δ (instFormula t φ) → Entails P Δ (instFormula u φ)

/-- Helper lemma: membership in an assumption list yields semantic entailment. -/
private theorem evalCtx_le_of_mem (P : HeytingHyperdoctrine.{w} C) {Γ : List C}
    {Δ : List (Formula P Γ)} {φ : Formula P Γ} (h : φ ∈ Δ) :
    evalCtx P Δ ≤ evalFormula P φ := by
  induction Δ with
  | nil => cases h
  | cons ψ Δ ih =>
    simp only [List.mem_cons] at h
    rcases h with rfl | hmem
    · exact inf_le_left
    · exact inf_le_right.trans (ih hmem)

/-- Soundness of the intuitionistic first-order sequent calculus in any Lawvere Heyting
hyperdoctrine over a Cartesian monoidal base category. -/
theorem sequent_soundness (P : HeytingHyperdoctrine.{w} C)
    {Γ : List C} {Δ : List (Formula P Γ)} {φ : Formula P Γ}
    (h : Entails P Δ φ) :
    evalCtx P Δ ≤ evalFormula P φ := by
  induction h with
  | ax hmem => exact evalCtx_le_of_mem P hmem
  | weak _ ih => exact inf_le_right.trans ih
  | cut _ _ ih₁ ih₂ => exact (le_inf ih₁ le_rfl).trans ih₂
  | substRule σ _ ih =>
    rw [evalCtx_map_substFormula, evalFormula_substFormula]
    exact P.subst_mono (evalSubst σ) ih
  | topR => exact le_top
  | botL _ ih => exact ih.trans bot_le
  | conjR _ _ ih₁ ih₂ => exact le_inf ih₁ ih₂
  | conjL₁ _ ih => exact ih.trans inf_le_left
  | conjL₂ _ ih => exact ih.trans inf_le_right
  | disjR₁ _ ih => exact ih.trans le_sup_left
  | disjR₂ _ ih => exact ih.trans le_sup_right
  | disjL _ _ _ ih ih₁ ih₂ =>
    have hsup : evalCtx P _ ≤ evalCtx P _ ⇨ evalFormula P _ :=
      ih.trans (sup_le (le_himp_iff.2 ih₁) (le_himp_iff.2 ih₂))
    rw [le_himp_iff, inf_idem] at hsup
    exact hsup
  | impR _ ih => rw [evalFormula, le_himp_iff, inf_comm]; exact ih
  | impL _ _ ih₁ ih₂ =>
    rw [evalFormula, le_himp_iff] at ih₁
    exact (le_inf le_rfl ih₂).trans ih₁
  | negR _ ih => rw [evalFormula, ← himp_bot, le_himp_iff, inf_comm]; exact ih
  | negL _ _ ih₁ ih₂ =>
    rw [evalFormula, ← himp_bot, le_himp_iff] at ih₁
    exact (le_inf le_rfl ih₂).trans ih₁
  | exR t _ ih =>
    rename_i Γ X Δ φ _
    rw [evalFormula_instFormula] at ih
    have hunit := P.subst_mono (lift (evalTerm t) (𝟙 (evalObj Γ)))
      (P.le_subst_existsQ (snd X (evalObj Γ)) (evalFormula P φ))
    rw [← P.subst_comp_apply, lift_snd, P.subst_id_apply] at hunit
    exact ih.trans hunit
  | exL _ _ ih₁ ih₂ =>
    rename_i Γ X Δ φ ψ _ _
    simp only [evalCtx_cons, evalCtx_map_weakenFormula, evalFormula_weakenFormula] at ih₂
    have hle : P.existsQ (snd X (evalObj Γ))
        (evalFormula P φ ⊓ P.subst (snd X (evalObj Γ)) (evalCtx P Δ)) ≤ evalFormula P ψ :=
      (P.existsQ_le_iff (snd X (evalObj Γ)) _ _).2 ih₂
    have hfrob := frobeniusReciprocity_exists_inf P (snd X (evalObj Γ))
      (evalFormula P φ) (evalCtx P Δ)
    exact (le_inf ih₁ le_rfl).trans (hfrob.symm.trans_le hle)
  | allR _ ih =>
    rename_i Γ X Δ φ _
    rw [evalCtx_map_weakenFormula] at ih
    exact (P.le_forallQ_iff (snd X (evalObj Γ)) (evalCtx P Δ) (evalFormula P φ)).2 ih
  | allL t _ ih =>
    rename_i Γ X Δ φ _
    rw [evalFormula_instFormula]
    have hle : P.subst (snd X (evalObj Γ)) (evalCtx P Δ) ≤ evalFormula P φ :=
      (P.le_forallQ_iff (snd X (evalObj Γ)) (evalCtx P Δ) (evalFormula P φ)).1 ih
    have hstep := P.subst_mono (lift (evalTerm t) (𝟙 (evalObj Γ))) hle
    rw [← P.subst_comp_apply, lift_snd, P.subst_id_apply] at hstep
    exact hstep
  | eqRefl t => simp [evalFormula]
  | eqSubst t u φ _ _ ih₁ ih₂ =>
    simp only [evalFormula, evalFormula_instFormula] at ih₁ ih₂ ⊢
    exact (le_inf ih₁ ih₂).trans (lawvereEquality_subst_terms P (evalTerm t) (evalTerm u)
      (evalFormula P φ))

end FirstOrderLogic

/-! ## Concrete Models and Non-Boolean Separation Witness -/

section ConcreteModels

open CartesianMonoidalCategory

/-- The classical powerset Heyting hyperdoctrine over `Type u`: fibers are powersets `Set X`,
substitution is preimage, existential quantification is direct image, and universal quantification
is dual image. -/
@[expose] def powerSetHeytingHyperdoctrine : HeytingHyperdoctrine.{u} (Type u) where
  pred :=
    { obj := fun X => HeytAlg.of (Set (unop X))
      map := fun f => HeytAlg.ofHom
        { toFun := fun s => f.unop ⁻¹' s
          map_sup' := fun _ _ => rfl
          map_inf' := fun _ _ => rfl
          map_bot' := rfl
          map_himp' := fun s t => by ext x; simp [himp_eq] }
      map_id := fun _ => by ext s; rfl
      map_comp := fun _ _ => by ext s; rfl }
  existsQ := fun f s => f '' s
  forallQ := fun f s => {y | ∀ x, f x = y → x ∈ s}
  gc_exists := fun _ _ _ => Set.image_subset_iff
  gc_forall := fun f t s =>
    ⟨fun h y hy x hx => h (show x ∈ f ⁻¹' t by change f x ∈ t; rw [hx]; exact hy),
     fun h x hx => h hx x rfl⟩
  beckChevalley := fun {W X Y' Y g' f' f g} h => (satisfiesBeckChevalley_iff _ _ _).2 fun φ => by
    obtain ⟨hw, _, hsurj⟩ := (Limits.Types.isPullback_iff g' f f' g).1 h
    ext y'
    constructor
    · rintro ⟨w, hwφ, rfl⟩
      exact ⟨g' w, hwφ, ConcreteCategory.congr_hom hw w⟩
    · rintro ⟨x, hxφ, hfx⟩
      obtain ⟨w, hwg, hwf⟩ := hsurj x y' hfx
      exact ⟨w, by change g' w ∈ φ; rw [hwg]; exact hxφ, hwf⟩

/-- Computed Lawvere equality in `powerSetHeytingHyperdoctrine` is the diagonal subset. -/
theorem powerSetHeytingHyperdoctrine_lawvereEquality (X : Type u) :
    lawvereEquality powerSetHeytingHyperdoctrine.{u} X = {p : X ⊗ X | p.1 = p.2} := by
  apply Set.ext
  rintro ⟨x, y⟩
  constructor
  · rintro ⟨z, -, hz⟩
    have hpair : (z, z) = (x, y) := hz
    cases hpair
    rfl
  · intro hxy
    dsimp at hxy
    subst hxy
    exact ⟨x, trivial, rfl⟩

/-- Instantiation of `sequent_soundness` on the classical powerset hyperdoctrine. -/
theorem powerSetHeytingHyperdoctrine_sequent_soundness
    {Γ : List (Type u)} {Δ : List (Formula powerSetHeytingHyperdoctrine.{u} Γ)}
    {φ : Formula powerSetHeytingHyperdoctrine.{u} Γ}
    (h : Entails powerSetHeytingHyperdoctrine.{u} Δ φ) :
    evalCtx powerSetHeytingHyperdoctrine.{u} Δ ≤
      evalFormula powerSetHeytingHyperdoctrine.{u} φ :=
  sequent_soundness powerSetHeytingHyperdoctrine.{u} h

/-- Non-vacuity witness: the universally quantified reflexivity sentence `∀ x : X, x = x` is
derivable in `Entails` and evaluates to `⊤` in `powerSetHeytingHyperdoctrine`. -/
theorem powerSetHeytingHyperdoctrine_entails_all_eq_refl (X : Type u) :
    evalFormula powerSetHeytingHyperdoctrine.{u}
      (Formula.all (Γ := []) X (Formula.eq (Term.var Var.zero) (Term.var Var.zero))) = ⊤ := by
  have hder : Entails powerSetHeytingHyperdoctrine.{u} ([] : List _)
      (Formula.all (Γ := []) X (Formula.eq (Term.var Var.zero) (Term.var Var.zero))) :=
    Entails.allR (Entails.eqRefl (Term.var Var.zero))
  exact top_le_iff.1 (powerSetHeytingHyperdoctrine_sequent_soundness hder)

/-- The `Ω`-valued Heyting hyperdoctrine over `Type u` associated to any frame `Ω`, with fibers
`X → Ω`, substitution by precomposition, existential quantification by fiberwise supremum `⨆`,
and universal quantification by fiberwise infimum `⨅`. -/
@[expose] def heytingValuedHyperdoctrine.{w', u'} (Ω : Type w') [Order.Frame Ω] :
    HeytingHyperdoctrine.{max u' w'} (Type u') where
  pred :=
    { obj := fun X => HeytAlg.of (unop X → Ω)
      map := fun f => HeytAlg.ofHom
        { toFun := fun φ x => φ (f.unop x)
          map_sup' := fun _ _ => rfl
          map_inf' := fun _ _ => rfl
          map_bot' := rfl
          map_himp' := fun _ _ => rfl }
      map_id := fun _ => by ext φ; rfl
      map_comp := fun _ _ => by ext φ; rfl }
  existsQ := fun f φ y => ⨆ (x) (_ : f x = y), φ x
  forallQ := fun f φ y => ⨅ (x) (_ : f x = y), φ x
  gc_exists := fun f φ ψ =>
    ⟨fun h x => by
      change φ x ≤ ψ (f x)
      have hle : φ x ≤ ⨆ (x') (_ : f x' = f x), φ x' :=
        le_iSup₂ (f := fun x' (_ : f x' = f x) => φ x') x rfl
      exact hle.trans (h (f x)),
     fun h _ => iSup₂_le fun x hx => by subst hx; exact h x⟩
  gc_forall := fun f ψ φ =>
    ⟨fun h _ => le_iInf₂ fun x hx => by subst hx; exact h x,
     fun h x => (h (f x)).trans (iInf₂_le_of_le x rfl le_rfl)⟩
  beckChevalley := fun {W X Y' Y g' f' f g} h => (satisfiesBeckChevalley_iff _ _ _).2 fun φ => by
    obtain ⟨hw, _, hsurj⟩ := (Limits.Types.isPullback_iff g' f f' g).1 h
    funext y'
    apply le_antisymm
    · refine iSup₂_le fun w hw' => le_iSup₂_of_le (g' w) ?_ le_rfl
      rw [← hw']
      exact ConcreteCategory.congr_hom hw w
    · refine iSup₂_le fun x hx => ?_
      obtain ⟨w, hwg, hwf⟩ := hsurj x y' hx
      refine le_iSup₂_of_le w hwf ?_
      change φ x ≤ φ (g' w)
      rw [hwg]

/-- Pointwise formula for Lawvere equality in the `Ω`-valued Heyting hyperdoctrine. -/
theorem heytingValuedHyperdoctrine_lawvereEquality (Ω : Type w) [Order.Frame Ω]
    (X : Type u) (p : X ⊗ X) :
    lawvereEquality (heytingValuedHyperdoctrine.{w, u} Ω) X p = ⨆ (_ : p.1 = p.2), (⊤ : Ω) := by
  change (⨆ (x : X) (_ : lift (𝟙 X) (𝟙 X) x = p), (⊤ : Ω)) = ⨆ (_ : p.1 = p.2), (⊤ : Ω)
  apply le_antisymm
  · refine iSup₂_le fun x hx => ?_
    have hpair : (x, x) = p := hx
    have heq : p.1 = p.2 := by cases hpair; rfl
    exact le_iSup (fun _ : p.1 = p.2 => (⊤ : Ω)) heq
  · refine iSup_le fun heq => le_iSup₂_of_le p.1 ?_ le_rfl
    cases p with
    | mk a b => dsimp at heq; subst heq; rfl

/-- On the diagonal, Lawvere equality in `heytingValuedHyperdoctrine Ω` takes the value `⊤`. -/
theorem heytingValuedHyperdoctrine_lawvereEquality_eq (Ω : Type w) [Order.Frame Ω]
    {X : Type u} {p : X ⊗ X} (h : p.1 = p.2) :
    lawvereEquality (heytingValuedHyperdoctrine.{w, u} Ω) X p = ⊤ := by
  rw [heytingValuedHyperdoctrine_lawvereEquality]
  exact le_antisymm le_top (le_iSup (fun _ : p.1 = p.2 => (⊤ : Ω)) h)

/-- Off the diagonal, Lawvere equality in `heytingValuedHyperdoctrine Ω` takes the value `⊥`. -/
theorem heytingValuedHyperdoctrine_lawvereEquality_ne (Ω : Type w) [Order.Frame Ω]
    {X : Type u} {p : X ⊗ X} (h : p.1 ≠ p.2) :
    lawvereEquality (heytingValuedHyperdoctrine.{w, u} Ω) X p = ⊥ := by
  rw [heytingValuedHyperdoctrine_lawvereEquality]
  exact le_antisymm (iSup_le fun heq => absurd heq h) bot_le

/-- Complete lattice structure on the three-element chain `Fin 3`, extending its native lattice
with explicit `sSup` and `sInf`. -/
@[instance_reducible] private noncomputable def finThreeCompleteLattice :
    CompleteLattice (Fin 3) := by
  classical
  exact
    { (inferInstance : Lattice (Fin 3)) with
      top := 2
      le_top := fun a => by change a.val ≤ 2; omega
      bot := 0
      bot_le := fun a => by change 0 ≤ a.val; omega
      sSup := fun s => if (2 : Fin 3) ∈ s then 2 else if (1 : Fin 3) ∈ s then 1 else 0
      isLUB_sSup := fun s => by
        refine ⟨fun a ha => ?_, fun b hb => ?_⟩
        · split_ifs with h2 h1
          · change a.val ≤ 2; omega
          · have hne : a ≠ 2 := fun h => h2 (h ▸ ha)
            change a.val ≤ 1; omega
          · have hne2 : a ≠ 2 := fun h => h2 (h ▸ ha)
            have hne1 : a ≠ 1 := fun h => h1 (h ▸ ha)
            change a.val ≤ 0; omega
        · split_ifs with h2 h1
          · exact hb h2
          · exact hb h1
          · change 0 ≤ b.val; omega
      sInf := fun s => if (0 : Fin 3) ∈ s then 0 else if (1 : Fin 3) ∈ s then 1 else 2
      isGLB_sInf := fun s => by
        refine ⟨fun a ha => ?_, fun b hb => ?_⟩
        · split_ifs with h0 h1
          · change 0 ≤ a.val; omega
          · have hne : a ≠ 0 := fun h => h0 (h ▸ ha)
            change 1 ≤ a.val; omega
          · have hne0 : a ≠ 0 := fun h => h0 (h ▸ ha)
            have hne1 : a ≠ 1 := fun h => h1 (h ▸ ha)
            change 2 ≤ a.val; omega
        · split_ifs with h0 h1
          · exact hb h0
          · exact hb h1
          · change b.val ≤ 2; omega }

/-- The three-element chain `Fin 3` equipped with its canonical frame structure. -/
@[instance_reducible] noncomputable def finThreeFrame : Order.Frame (Fin 3) :=
  @Order.Frame.ofMinimalAxioms (Fin 3) finThreeCompleteLattice
    (@Order.Frame.MinimalAxioms.mk (Fin 3) finThreeCompleteLattice fun a s => by
      let _ : CompleteLattice (Fin 3) := finThreeCompleteLattice
      dsimp [sSup, finThreeCompleteLattice]
      split_ifs with h2 h1
      · exact le_iSup₂_of_le (2 : Fin 3) h2 le_rfl
      · exact le_iSup₂_of_le (1 : Fin 3) h1 le_rfl
      · have h0 : a ⊓ (0 : Fin 3) = (0 : Fin 3) := inf_eq_right.2 (by change 0 ≤ a.val; omega)
        rw [h0]
        exact bot_le)

/-- The fiber over `PUnit` in `heytingValuedHyperdoctrine (Fin 3)` is nontrivial. -/
theorem heytingValuedHyperdoctrine_finThree_nontrivial :
    Nontrivial ((@heytingValuedHyperdoctrine.{0, u} (Fin 3) finThreeFrame).fiber PUnit) := by
  refine ⟨⟨fun _ => (0 : Fin 3), fun _ => (2 : Fin 3), fun h => ?_⟩⟩
  have h02 : (0 : Fin 3) = (2 : Fin 3) := congrFun h PUnit.unit
  exact absurd h02 (by decide)

/-- Non-Boolean separation witness: `heytingValuedHyperdoctrine (Fin 3)` is genuinely
intuitionistic, failing excluded middle in its fiber over `PUnit`. -/
theorem heytingValuedHyperdoctrine_finThree_not_excluded_middle :
    ∃ φ : (@heytingValuedHyperdoctrine.{0, u} (Fin 3) finThreeFrame).fiber PUnit,
      φ ⊔ φᶜ ≠ ⊤ := by
  let φ : (@heytingValuedHyperdoctrine.{0, u} (Fin 3) finThreeFrame).fiber PUnit :=
    fun _ => (1 : Fin 3)
  refine ⟨φ, fun h => ?_⟩
  have hdisj : φ ⊓ φᶜ = ⊥ := inf_compl_eq_bot
  have hpt_disj : (1 : Fin 3) ⊓ φᶜ PUnit.unit = (0 : Fin 3) := congrFun hdisj PUnit.unit
  have hpt_top : (1 : Fin 3) ⊔ φᶜ PUnit.unit = (2 : Fin 3) := congrFun h PUnit.unit
  have hval_disj : min 1 (φᶜ PUnit.unit).val = 0 := congrArg Fin.val hpt_disj
  have hval_top : max 1 (φᶜ PUnit.unit).val = 2 := congrArg Fin.val hpt_top
  omega

end ConcreteModels

end CategoryTheory.ClosedHyperdoctrine
