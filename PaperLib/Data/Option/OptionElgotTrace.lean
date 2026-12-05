module

public import Mathlib.CategoryTheory.Category.KleisliCat
public import Mathlib.CategoryTheory.Category.Pointed

import TauCeti.Data.Option.Iterate
import Mathlib.CategoryTheory.Equivalence
import Mathlib.CategoryTheory.Functor.FullyFaithful
import Mathlib.CategoryTheory.NatIso
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Find
import Mathlib.Data.Option.Basic
import Mathlib.Data.Sum.Basic
import Mathlib.Logic.Equiv.Option
import Mathlib.Logic.Equiv.Sum
import Mathlib.Logic.Function.Basic

/-!
# Option Kleisli Categories, Distributive Sums, Elgot Iteration, and Partial Traces

Algebraic and categorical theory of partial computations modeled by `Option` under standard Lean
axioms.

## Main definitions

* `PaperLib.Data.Option.OptionElgotTrace.kleisliComp`, `kleisliLift`, `kleisliCopair`,
  `kleisliSumMap`, `kleisliProdLeft`: Kleisli composition, total lifting, sum copairing, sum
  bifunctoriality, and left tensorial strength on `Option`.
* `PaperLib.Data.Option.OptionElgotTrace.prodSumDistribEquiv`, `sumAssocEquiv`, `sumCommEquiv`,
  `sumEmptyEquiv`: canonical distributive and symmetric monoidal sum equivalences.
* `PaperLib.Data.Option.OptionElgotTrace.optionPointed`, `kleisliHomEquivPointedHom`,
  `optionPointedFunctor`, `pointedOptionFunctor`, `kleisliOptionEquivPointed`: pointed partial-map
  embedding and full categorical equivalence `KleisliCat Option ≌ Pointed`.
* `PaperLib.Data.Option.OptionElgotTrace.elgotStep`, `elgotContinue`, `elgotContinueIter`,
  `elgotHaltsAt`, `elgotHalts`, `elgotIter`, `elgotLeastStep`: guarded Elgot iteration and its
  bridge to `Option.iterate`.
* `PaperLib.Data.Option.OptionElgotTrace.partialTrace`: Arbib–Manes partial-sum trace operator.
* `PaperLib.Data.Option.OptionElgotTrace.countdownBody`: concrete countdown loop body.

## Main results

* `PaperLib.Data.Option.OptionElgotTrace.kleisliCopair_unique`,
  `prodSumDistribEquiv_naturality`, `kleisliProdLeft_copair`: universal property of Kleisli
  coproducts and distributive naturality.
* `PaperLib.Data.Option.OptionElgotTrace.optionPointedFunctor_essSurj`,
  `kleisliOptionEquivPointed`: categorical equivalence between `KleisliCat Option` and `Pointed`.
* `PaperLib.Data.Option.OptionElgotTrace.least_elgotStep_iff_continueIter_bind`,
  `elgotIter_eq_some_iff_continueIter`, `elgotIter_le_of_prefixpoint`: equivalence with terminating
  `Option.iterate` steps and least pre-fixpoint minimality.
* `PaperLib.Data.Option.OptionElgotTrace.elgotIter_fixpoint`, `elgotIter_naturality`,
  `elgotIter_codiagonal`, `elgotIter_uniformity`, `elgotIter_kleisli_uniformity`,
  `elgotIter_dinaturality`, `elgotIter_bekic`, `optionSum_elgotIteration_conwayAxioms`:
  Bloom–Ésik Elgot monad laws, strong Kleisli uniformity, Conway dinaturality, and Bekić pairing.
* `PaperLib.Data.Option.OptionElgotTrace.partialTrace_natural_left`, `partialTrace_natural_right`,
  `partialTrace_dinatural`, `partialTrace_vanishing_empty`, `partialTrace_vanishing_sum`,
  `partialTrace_superposing`, `partialTrace_yanking`: all seven Joyal–Street–Verity trace axioms.
* `PaperLib.Data.Option.OptionElgotTrace.countdownBody_halts_exact`, `selfLoop_fixpoint_not_unique`,
  `elgotIter_partialDomain_uniformity_counterexample`: non-vacuity and sharpness results.

## References

* C. C. Elgot, *Monadic Computation and Iterative Algebraic Theories*, Studies in Logic and the
  Foundations of Mathematics, 1975, DOI `10.1016/s0049-237x(08)71949-9`.
* E. G. Manes and M. A. Arbib, *Algebraic Approaches to Program Semantics*, Springer, 1986,
  DOI `10.1007/978-1-4612-4962-7`, ISBN `978-1-4612-9377-4`.
* E. Moggi, *Notions of computation and monads*, Information and Computation, 1991,
  DOI `10.1016/0890-5401(91)90052-4`.
* S. L. Bloom and Z. Ésik, *Iteration Theories*, Springer, 1993,
  DOI `10.1007/978-3-642-78034-9`.
* A. Joyal, R. Street, and D. Verity, *Traced monoidal categories*, Mathematical Proceedings of the
  Cambridge Philosophical Society, 1996, DOI `10.1017/s0305004100074338`.
-/

public section

namespace PaperLib.Data.Option.OptionElgotTrace

open CategoryTheory

universe u

/-! ### 1. Kleisli Composition, Sum Copairing, and Distributive Interaction -/

/-- Kleisli composition of partial functions in the `Option` monad. -/
def kleisliComp {α β γ : Type*} (f : α → Option β) (g : β → Option γ) : α → Option γ :=
  fun a => (f a).bind g

/-- Unapplied definitional equation for `kleisliComp`. -/
theorem kleisliComp_def {α β γ : Type*} (f : α → Option β) (g : β → Option γ) :
    kleisliComp f g = fun a => (f a).bind g := by unfold kleisliComp; rfl

/-- Evaluation of `kleisliComp` at a point. -/
@[simp] theorem kleisliComp_apply {α β γ : Type*}
    (f : α → Option β) (g : β → Option γ) (a : α) :
    kleisliComp f g a = (f a).bind g := by unfold kleisliComp; rfl

/-- Left unit law for `Option` Kleisli composition. -/
@[simp] theorem kleisliComp_some_left {α β : Type*} (f : α → Option β) :
    kleisliComp some f = f := by funext a; simp

/-- Right unit law for `Option` Kleisli composition. -/
@[simp] theorem kleisliComp_some_right {α β : Type*} (f : α → Option β) :
    kleisliComp f some = f := by funext a; rw [kleisliComp_apply]; cases f a <;> rfl

/-- Associativity of `Option` Kleisli composition. -/
theorem kleisliComp_assoc {α β γ δ : Type*}
    (f : α → Option β) (g : β → Option γ) (h : γ → Option δ) :
    kleisliComp (kleisliComp f g) h = kleisliComp f (kleisliComp g h) := by
  funext a; simp only [kleisliComp_apply, Option.bind_assoc]

/-- Left absorption of constant `none` under Kleisli composition. -/
@[simp] theorem kleisliComp_none_left {α β γ : Type*} (g : β → Option γ) :
    kleisliComp (fun _ : α => (none : Option β)) g = fun _ => none := by funext a; simp

/-- Right absorption of constant `none` under Kleisli composition. -/
@[simp] theorem kleisliComp_none_right {α β γ : Type*} (f : α → Option β) :
    kleisliComp f (fun _ : β => (none : Option γ)) = fun _ => none := by
  funext a; rw [kleisliComp_apply]; cases f a <;> rfl

/-- Characterization of when a Kleisli composition produces `some c`. -/
theorem kleisliComp_eq_some_iff {α β γ : Type*}
    (f : α → Option β) (g : β → Option γ) (a : α) (c : γ) :
    kleisliComp f g a = some c ↔ ∃ b, f a = some b ∧ g b = some c := by
  simp only [kleisliComp_apply, Option.bind_eq_some_iff]

/-- Characterization of when a Kleisli composition produces `none`. -/
theorem kleisliComp_eq_none_iff {α β γ : Type*}
    (f : α → Option β) (g : β → Option γ) (a : α) :
    kleisliComp f g a = none ↔ f a = none ∨ ∃ b, f a = some b ∧ g b = none := by
  rw [kleisliComp_apply]; cases f a <;> simp

/-- Lifting a total function into a Kleisli morphism for `Option`. -/
def kleisliLift {α β : Type*} (f : α → β) : α → Option β := fun a => some (f a)

/-- Unapplied definitional equation for `kleisliLift`. -/
theorem kleisliLift_def {α β : Type*} (f : α → β) :
    kleisliLift f = fun a => some (f a) := by unfold kleisliLift; rfl

/-- Evaluation of `kleisliLift` at a point. -/
@[simp] theorem kleisliLift_apply {α β : Type*} (f : α → β) (a : α) :
    kleisliLift f a = some (f a) := by unfold kleisliLift; rfl

/-- Lifting the identity function gives `some`. -/
@[simp] theorem kleisliLift_id {α : Type*} : kleisliLift (id : α → α) = some := by
  funext a; simp

/-- Precomposing a Kleisli morphism with a lifted total function. -/
@[simp] theorem kleisliComp_kleisliLift_left {α β γ : Type*} (f : α → β) (g : β → Option γ) :
    kleisliComp (kleisliLift f) g = g ∘ f := by funext a; simp

/-- Postcomposing a Kleisli morphism with a lifted total function maps the `Option` value. -/
theorem kleisliComp_kleisliLift_right {α β γ : Type*} (f : α → Option β) (g : β → γ)
    (a : α) : kleisliComp f (kleisliLift g) a = (f a).map g := by
  rw [kleisliComp_apply]; cases f a <;> simp

/-- Functoriality of `kleisliLift` with respect to function composition. -/
theorem kleisliLift_comp {α β γ : Type*} (f : α → β) (g : β → γ) :
    kleisliComp (kleisliLift f) (kleisliLift g) = kleisliLift (g ∘ f) := by funext a; simp

/-- Copairing `[f, g] : α ⊕ β → Option γ` in the Kleisli category of `Option`. -/
def kleisliCopair {α β γ : Type*} (f : α → Option γ) (g : β → Option γ) : α ⊕ β → Option γ :=
  Sum.elim f g

/-- Unapplied definitional equation for `kleisliCopair`. -/
theorem kleisliCopair_def {α β γ : Type*} (f : α → Option γ) (g : β → Option γ) :
    kleisliCopair f g = Sum.elim f g := by unfold kleisliCopair; rfl

/-- Evaluation of `kleisliCopair` on a left summand. -/
@[simp] theorem kleisliCopair_inl {α β γ : Type*}
    (f : α → Option γ) (g : β → Option γ) (a : α) :
    kleisliCopair f g (Sum.inl a) = f a := by unfold kleisliCopair; rfl

/-- Evaluation of `kleisliCopair` on a right summand. -/
@[simp] theorem kleisliCopair_inr {α β γ : Type*}
    (f : α → Option γ) (g : β → Option γ) (b : β) :
    kleisliCopair f g (Sum.inr b) = g b := by unfold kleisliCopair; rfl

/-- Left injection law for Kleisli copairing. -/
theorem kleisliCopair_comp_inl {α β γ : Type*} (f : α → Option γ) (g : β → Option γ) :
    kleisliComp (kleisliLift Sum.inl) (kleisliCopair f g) = f := by funext a; simp

/-- Right injection law for Kleisli copairing. -/
theorem kleisliCopair_comp_inr {α β γ : Type*} (f : α → Option γ) (g : β → Option γ) :
    kleisliComp (kleisliLift Sum.inr) (kleisliCopair f g) = g := by funext b; simp

/-- Universal property of binary coproducts in the Kleisli category of `Option`. -/
theorem kleisliCopair_unique {α β γ : Type*}
    {f : α → Option γ} {g : β → Option γ} {h : α ⊕ β → Option γ}
    (hl : kleisliComp (kleisliLift Sum.inl) h = f)
    (hr : kleisliComp (kleisliLift Sum.inr) h = g) : h = kleisliCopair f g := by
  funext x; cases x with | inl a => exact congrFun hl a | inr b => exact congrFun hr b

/-- Postcomposition distributes over Kleisli copairing. -/
theorem kleisliComp_kleisliCopair {α β γ δ : Type*}
    (f : α → Option γ) (g : β → Option γ) (h : γ → Option δ) :
    kleisliComp (kleisliCopair f g) h = kleisliCopair (kleisliComp f h) (kleisliComp g h) := by
  funext x; cases x <;> simp

/-- Copairing of the canonical injections is the Kleisli identity. -/
@[simp] theorem kleisliCopair_inl_inr {α β : Type*} :
    kleisliCopair (kleisliLift (Sum.inl : α → α ⊕ β)) (kleisliLift Sum.inr) = some := by
  funext x; cases x <;> simp

/-- Swap symmetry for `kleisliCopair`. -/
theorem kleisliCopair_swap {α β γ : Type*} (f : α → Option γ) (g : β → Option γ) :
    kleisliComp (kleisliLift Sum.swap) (kleisliCopair f g) = kleisliCopair g f := by
  funext x; rw [kleisliComp_kleisliLift_left, kleisliCopair_def, kleisliCopair_def]
  exact congrFun (Sum.elim_swap (f := f) (g := g)) x

/-- Bifunctorial sum action `f ⊕ g : α ⊕ β → Option (γ ⊕ δ)` in the `Option` Kleisli category. -/
def kleisliSumMap {α β γ δ : Type*}
    (f : α → Option γ) (g : β → Option δ) : α ⊕ β → Option (γ ⊕ δ) :=
  kleisliCopair (fun a => (f a).map Sum.inl) (fun b => (g b).map Sum.inr)

/-- Unapplied definitional equation for `kleisliSumMap`. -/
theorem kleisliSumMap_def {α β γ δ : Type*} (f : α → Option γ) (g : β → Option δ) :
    kleisliSumMap f g =
      kleisliCopair (fun a => (f a).map Sum.inl) (fun b => (g b).map Sum.inr) := by
  unfold kleisliSumMap; rfl

/-- Evaluation of `kleisliSumMap` on a left summand. -/
@[simp] theorem kleisliSumMap_inl {α β γ δ : Type*}
    (f : α → Option γ) (g : β → Option δ) (a : α) :
    kleisliSumMap f g (Sum.inl a) = (f a).map Sum.inl := by
  rw [kleisliSumMap_def, kleisliCopair_inl]

/-- Evaluation of `kleisliSumMap` on a right summand. -/
@[simp] theorem kleisliSumMap_inr {α β γ δ : Type*}
    (f : α → Option γ) (g : β → Option δ) (b : β) :
    kleisliSumMap f g (Sum.inr b) = (g b).map Sum.inr := by
  rw [kleisliSumMap_def, kleisliCopair_inr]

/-- Identity law for `kleisliSumMap`. -/
@[simp] theorem kleisliSumMap_id {α β : Type*} :
    kleisliSumMap (some : α → Option α) (some : β → Option β) = some := by
  funext x; cases x <;> simp

/-- Functoriality of `kleisliSumMap` under Kleisli composition. -/
theorem kleisliSumMap_comp {α₁ α₂ α₃ β₁ β₂ β₃ : Type*}
    (f₁ : α₁ → Option α₂) (g₁ : β₁ → Option β₂)
    (f₂ : α₂ → Option α₃) (g₂ : β₂ → Option β₃) :
    kleisliComp (kleisliSumMap f₁ g₁) (kleisliSumMap f₂ g₂) =
      kleisliSumMap (kleisliComp f₁ f₂) (kleisliComp g₁ g₂) := by
  funext x; cases x with
  | inl a => simp only [kleisliComp_apply, kleisliSumMap_inl]; cases f₁ a <;> simp
  | inr b => simp only [kleisliComp_apply, kleisliSumMap_inr]; cases g₁ b <;> simp

/-- Fusion of `kleisliSumMap` followed by `kleisliCopair`. -/
theorem kleisliSumMap_copair {α β γ δ ε : Type*}
    (f : α → Option γ) (g : β → Option δ) (h₁ : γ → Option ε) (h₂ : δ → Option ε) :
    kleisliComp (kleisliSumMap f g) (kleisliCopair h₁ h₂) =
      kleisliCopair (kleisliComp f h₁) (kleisliComp g h₂) := by
  funext x; cases x with
  | inl a => simp only [kleisliComp_apply, kleisliSumMap_inl, kleisliCopair_inl]; cases f a <;> simp
  | inr b => simp only [kleisliComp_apply, kleisliSumMap_inr, kleisliCopair_inr]; cases g b <;> simp

/-- `kleisliSumMap` on lifted total functions agrees with lifting `Sum.map`. -/
@[simp] theorem kleisliSumMap_kleisliLift {α β γ δ : Type*} (f : α → γ) (g : β → δ) :
    kleisliSumMap (kleisliLift f) (kleisliLift g) = kleisliLift (Sum.map f g) := by
  funext x; cases x <;> simp

/-- Left tensorial strength `γ × -` on Kleisli morphisms for `Option`. -/
def kleisliProdLeft (γ : Type*) {α β : Type*} (f : α → Option β) : γ × α → Option (γ × β) :=
  fun p => (f p.2).map (Prod.mk p.1)

/-- Unapplied definitional equation for `kleisliProdLeft`. -/
theorem kleisliProdLeft_def (γ : Type*) {α β : Type*} (f : α → Option β) :
    kleisliProdLeft γ f = fun p => (f p.2).map (Prod.mk p.1) := by unfold kleisliProdLeft; rfl

/-- Evaluation of `kleisliProdLeft` on a pair. -/
@[simp] theorem kleisliProdLeft_apply (γ : Type*) {α β : Type*}
    (f : α → Option β) (c : γ) (a : α) :
    kleisliProdLeft γ f (c, a) = (f a).map (Prod.mk c) := by unfold kleisliProdLeft; rfl

/-- Identity law for `kleisliProdLeft`. -/
@[simp] theorem kleisliProdLeft_id (γ α : Type*) :
    kleisliProdLeft γ (some : α → Option α) = some := by funext ⟨_, _⟩; simp

/-- Composition law for `kleisliProdLeft`. -/
theorem kleisliProdLeft_comp (γ : Type*) {α β δ : Type*}
    (f : α → Option β) (g : β → Option δ) :
    kleisliComp (kleisliProdLeft γ f) (kleisliProdLeft γ g) =
      kleisliProdLeft γ (kleisliComp f g) := by
  funext ⟨c, a⟩; simp only [kleisliComp_apply, kleisliProdLeft_apply]; cases f a <;> simp

/-- Distributive equivalence `γ × (α ⊕ β) ≃ (γ × α) ⊕ (γ × β)` via `Equiv.prodSumDistrib`. -/
def prodSumDistribEquiv (γ α β : Type*) : γ × (α ⊕ β) ≃ (γ × α) ⊕ (γ × β) :=
  Equiv.prodSumDistrib γ α β

/-- Action of `prodSumDistribEquiv` on a left summand. -/
@[simp] theorem prodSumDistribEquiv_inl {γ α β : Type*} (c : γ) (a : α) :
    prodSumDistribEquiv γ α β (c, Sum.inl a) = Sum.inl (c, a) := by
  unfold prodSumDistribEquiv; rfl

/-- Action of `prodSumDistribEquiv` on a right summand. -/
@[simp] theorem prodSumDistribEquiv_inr {γ α β : Type*} (c : γ) (b : β) :
    prodSumDistribEquiv γ α β (c, Sum.inr b) = Sum.inr (c, b) := by
  unfold prodSumDistribEquiv; rfl

/-- Action of `(prodSumDistribEquiv γ α β).symm` on a left summand. -/
@[simp] theorem prodSumDistribEquiv_symm_inl {γ α β : Type*} (p : γ × α) :
    (prodSumDistribEquiv γ α β).symm (Sum.inl p) = (p.1, Sum.inl p.2) := by
  unfold prodSumDistribEquiv; rfl

/-- Action of `(prodSumDistribEquiv γ α β).symm` on a right summand. -/
@[simp] theorem prodSumDistribEquiv_symm_inr {γ α β : Type*} (p : γ × β) :
    (prodSumDistribEquiv γ α β).symm (Sum.inr p) = (p.1, Sum.inr p.2) := by
  unfold prodSumDistribEquiv; rfl

/-- Associativity equivalence `(α ⊕ β) ⊕ γ ≃ α ⊕ (β ⊕ γ)` via `Equiv.sumAssoc`. -/
def sumAssocEquiv (α β γ : Type*) : (α ⊕ β) ⊕ γ ≃ α ⊕ (β ⊕ γ) := Equiv.sumAssoc α β γ

/-- Left-left evaluation of `sumAssocEquiv`. -/
@[simp] theorem sumAssocEquiv_inl_inl {α β γ : Type*} (a : α) :
    sumAssocEquiv α β γ (Sum.inl (Sum.inl a)) = Sum.inl a := by unfold sumAssocEquiv; rfl

/-- Left-right evaluation of `sumAssocEquiv`. -/
@[simp] theorem sumAssocEquiv_inl_inr {α β γ : Type*} (b : β) :
    sumAssocEquiv α β γ (Sum.inl (Sum.inr b)) = Sum.inr (Sum.inl b) := by unfold sumAssocEquiv; rfl

/-- Right evaluation of `sumAssocEquiv`. -/
@[simp] theorem sumAssocEquiv_inr {α β γ : Type*} (c : γ) :
    sumAssocEquiv α β γ (Sum.inr c) = Sum.inr (Sum.inr c) := by unfold sumAssocEquiv; rfl

/-- Left evaluation of `(sumAssocEquiv α β γ).symm`. -/
@[simp] theorem sumAssocEquiv_symm_inl {α β γ : Type*} (a : α) :
    (sumAssocEquiv α β γ).symm (Sum.inl a) = Sum.inl (Sum.inl a) := by unfold sumAssocEquiv; rfl

/-- Right-left evaluation of `(sumAssocEquiv α β γ).symm`. -/
@[simp] theorem sumAssocEquiv_symm_inr_inl {α β γ : Type*} (b : β) :
    (sumAssocEquiv α β γ).symm (Sum.inr (Sum.inl b)) = Sum.inl (Sum.inr b) := by
  unfold sumAssocEquiv; rfl

/-- Right-right evaluation of `(sumAssocEquiv α β γ).symm`. -/
@[simp] theorem sumAssocEquiv_symm_inr_inr {α β γ : Type*} (c : γ) :
    (sumAssocEquiv α β γ).symm (Sum.inr (Sum.inr c)) = Sum.inr c := by unfold sumAssocEquiv; rfl

/-- Commutativity equivalence `α ⊕ β ≃ β ⊕ α` via `Equiv.sumComm`. -/
def sumCommEquiv (α β : Type*) : α ⊕ β ≃ β ⊕ α := Equiv.sumComm α β

/-- Left evaluation of `sumCommEquiv`. -/
@[simp] theorem sumCommEquiv_inl {α β : Type*} (a : α) :
    sumCommEquiv α β (Sum.inl a) = Sum.inr a := by unfold sumCommEquiv; rfl

/-- Right evaluation of `sumCommEquiv`. -/
@[simp] theorem sumCommEquiv_inr {α β : Type*} (b : β) :
    sumCommEquiv α β (Sum.inr b) = Sum.inl b := by unfold sumCommEquiv; rfl

/-- Right unit equivalence `α ⊕ β ≃ α` for `[IsEmpty β]` via `Equiv.sumEmpty`. -/
def sumEmptyEquiv (α β : Type*) [IsEmpty β] : α ⊕ β ≃ α := Equiv.sumEmpty α β

/-- Left evaluation of `sumEmptyEquiv`. -/
@[simp] theorem sumEmptyEquiv_inl {α β : Type*} [IsEmpty β] (a : α) :
    sumEmptyEquiv α β (Sum.inl a) = a := by unfold sumEmptyEquiv; rfl

/-- Inverse evaluation of `sumEmptyEquiv`. -/
@[simp] theorem sumEmptyEquiv_symm_apply {α β : Type*} [IsEmpty β] (a : α) :
    (sumEmptyEquiv α β).symm a = Sum.inl a := by apply (sumEmptyEquiv α β).injective; simp

/-- Distributive-category naturality of `prodSumDistribEquiv` for Kleisli sum maps. -/
theorem prodSumDistribEquiv_naturality (γ : Type*) {α₁ α₂ β₁ β₂ : Type*}
    (f : α₁ → Option α₂) (g : β₁ → Option β₂) :
    kleisliComp (kleisliProdLeft γ (kleisliSumMap f g))
        (kleisliLift (prodSumDistribEquiv γ α₂ β₂)) =
      kleisliComp (kleisliLift (prodSumDistribEquiv γ α₁ β₁))
        (kleisliSumMap (kleisliProdLeft γ f) (kleisliProdLeft γ g)) := by
  funext ⟨c, x⟩; cases x with
  | inl a => cases hfa : f a <;> simp [kleisliComp_apply, kleisliProdLeft_apply, hfa]
  | inr b => cases hgb : g b <;> simp [kleisliComp_apply, kleisliProdLeft_apply, hgb]

/-- Compatibility of `prodSumDistribEquiv` with Kleisli copairing and left product strength. -/
theorem kleisliProdLeft_copair (γ : Type*) {α β δ : Type*}
    (f : α → Option δ) (g : β → Option δ) :
    kleisliComp (kleisliLift (prodSumDistribEquiv γ α β).symm)
        (kleisliProdLeft γ (kleisliCopair f g)) =
      kleisliCopair (kleisliProdLeft γ f) (kleisliProdLeft γ g) := by
  funext x; cases x with
  | inl p => obtain ⟨c, a⟩ := p; simp [kleisliComp_apply, kleisliProdLeft_apply]
  | inr p => obtain ⟨c, b⟩ := p; simp [kleisliComp_apply, kleisliProdLeft_apply]

/-! ### 2. Pointed Partial-Map Category Equivalence -/

/-- The pointed set `Option α` with distinguished basepoint `none`. -/
@[expose] def optionPointed (α : Type u) : Pointed.{u} := Pointed.of (none : Option α)

/-- Underlying carrier of `optionPointed α`. -/
@[simp] theorem optionPointed_coe (α : Type u) : ↥(optionPointed α) = Option α := rfl

/-- Distinguished basepoint of `optionPointed α`. -/
@[simp] theorem optionPointed_point (α : Type u) :
    (optionPointed α).point = (none : Option α) := rfl

/-- Bijection between partial functions `α → Option β` and pointed maps
`optionPointed α ⟶ optionPointed β`. -/
def kleisliHomEquivPointedHom (α β : Type u) :
    (α → Option β) ≃ (optionPointed α ⟶ optionPointed β) where
  toFun f := (⟨fun x => x.bind f, rfl⟩ : Pointed.Hom (optionPointed α) (optionPointed β))
  invFun g := fun a => g.toFun (some a)
  left_inv _ := rfl
  right_inv g := by
    apply Pointed.Hom.ext; funext x; cases x with | none => exact g.map_point.symm | some _ => rfl

/-- Evaluation of `kleisliHomEquivPointedHom` on `none`. -/
@[simp] theorem kleisliHomEquivPointedHom_apply_none {α β : Type u} (f : α → Option β) :
    (kleisliHomEquivPointedHom α β f).toFun none = none := by unfold kleisliHomEquivPointedHom; rfl

/-- Evaluation of `kleisliHomEquivPointedHom` on `some a`. -/
@[simp] theorem kleisliHomEquivPointedHom_apply_some {α β : Type u} (f : α → Option β) (a : α) :
    (kleisliHomEquivPointedHom α β f).toFun (some a) = f a := by
  unfold kleisliHomEquivPointedHom; rfl

/-- Inverse evaluation of `kleisliHomEquivPointedHom`. -/
@[simp] theorem kleisliHomEquivPointedHom_symm_apply {α β : Type u}
    (g : optionPointed α ⟶ optionPointed β) (a : α) :
    (kleisliHomEquivPointedHom α β).symm g a = g.toFun (some a) := by
  unfold kleisliHomEquivPointedHom; rfl

/-- `kleisliHomEquivPointedHom` preserves identities. -/
theorem kleisliHomEquivPointedHom_some (α : Type u) :
    kleisliHomEquivPointedHom α α some = 𝟙 (optionPointed α) := by
  apply Pointed.Hom.ext; funext x; rw [Pointed.Hom.id_toFun']; cases x <;> simp

/-- `kleisliHomEquivPointedHom` preserves Kleisli composition. -/
theorem kleisliHomEquivPointedHom_comp {α β γ : Type u}
    (f : α → Option β) (g : β → Option γ) :
    kleisliHomEquivPointedHom α γ (kleisliComp f g) =
      kleisliHomEquivPointedHom α β f ≫ kleisliHomEquivPointedHom β γ g := by
  apply Pointed.Hom.ext; funext x; rw [Pointed.Hom.comp_toFun']
  change (kleisliHomEquivPointedHom α γ (kleisliComp f g)).toFun x =
    (kleisliHomEquivPointedHom β γ g).toFun ((kleisliHomEquivPointedHom α β f).toFun x)
  cases x with
  | none => simp
  | some a =>
    simp only [kleisliHomEquivPointedHom_apply_some, kleisliComp_apply]; cases f a <;> simp

/-- Canonical functor `KleisliCat Option.{u} ⥤ Pointed.{u}` sending `α` to `(Option α, none)`. -/
@[expose] def optionPointedFunctor : KleisliCat Option.{u} ⥤ Pointed.{u} where
  obj α := optionPointed α
  map {α β} f := kleisliHomEquivPointedHom α β f
  map_id α := by rw [KleisliCat.id_def]; exact kleisliHomEquivPointedHom_some α
  map_comp {α β γ} f g := by
    have hfg : (f ≫ g : α ⟶ γ) = kleisliComp (α := α) (β := β) (γ := γ) f g := by
      apply KleisliCat.ext; intro a; rw [KleisliCat.comp_def]; unfold kleisliComp; rfl
    rw [hfg]; exact kleisliHomEquivPointedHom_comp f g

/-- Action of `optionPointedFunctor` on objects. -/
@[simp] theorem optionPointedFunctor_obj (α : KleisliCat Option.{u}) :
    optionPointedFunctor.obj α = optionPointed α := rfl

/-- Action of `optionPointedFunctor` on morphisms. -/
@[simp] theorem optionPointedFunctor_map {α β : KleisliCat Option.{u}} (f : α ⟶ β) :
    optionPointedFunctor.map f = kleisliHomEquivPointedHom α β f := rfl

/-- `optionPointedFunctor` is fully faithful. -/
def optionPointedFunctorFullyFaithful : optionPointedFunctor.{u}.FullyFaithful where
  preimage {α β} g := (kleisliHomEquivPointedHom α β).symm g
  map_preimage {α β} g := (kleisliHomEquivPointedHom α β).apply_symm_apply g
  preimage_map {α β} f := (kleisliHomEquivPointedHom α β).symm_apply_apply f

/-- `optionPointedFunctor` is full. -/
theorem optionPointedFunctor_full : optionPointedFunctor.{u}.Full :=
  optionPointedFunctorFullyFaithful.full

/-- `optionPointedFunctor` is faithful. -/
theorem optionPointedFunctor_faithful : optionPointedFunctor.{u}.Faithful :=
  optionPointedFunctorFullyFaithful.faithful

/-- Classical quasi-inverse functor `Pointed.{u} ⥤ KleisliCat Option.{u}` removing basepoints. -/
noncomputable def pointedOptionFunctor : Pointed.{u} ⥤ KleisliCat Option.{u} where
  obj X := KleisliCat.mk Option { x : X // x ≠ X.point }
  map {X Y} f := fun x => by
    classical exact (Equiv.optionSubtypeNe Y.point).symm (f.toFun x.1)
  map_id X := by
    apply KleisliCat.ext; intro x; classical
    change (Equiv.optionSubtypeNe X.point).symm x.1 = some x
    rw [Equiv.optionSubtypeNe_symm_of_ne x.2]; rfl
  map_comp {X Y Z} f g := by
    apply KleisliCat.ext; intro x; classical
    change (Equiv.optionSubtypeNe Z.point).symm (g.toFun (f.toFun x.1)) =
      ((Equiv.optionSubtypeNe Y.point).symm (f.toFun x.1)).bind
        (fun y => (Equiv.optionSubtypeNe Z.point).symm (g.toFun y.1))
    by_cases hy : f.toFun x.1 = Y.point
    · rw [hy, Equiv.optionSubtypeNe_symm_self, g.map_point, Equiv.optionSubtypeNe_symm_self]; rfl
    · rw [Equiv.optionSubtypeNe_symm_of_ne hy]; rfl

/-- `optionPointedFunctor` is classically essentially surjective. -/
theorem optionPointedFunctor_essSurj : optionPointedFunctor.{u}.EssSurj := by
  classical
  refine ⟨fun X => ⟨KleisliCat.mk Option { x : X // x ≠ X.point }, ⟨?_⟩⟩⟩
  exact Pointed.Iso.mk (Equiv.optionSubtypeNe X.point) (Equiv.optionSubtypeNe_none X.point)

private noncomputable def kleisliOptionUnitIso :
    𝟭 (KleisliCat Option.{u}) ≅ optionPointedFunctor.{u} ⋙ pointedOptionFunctor.{u} :=
  NatIso.ofComponents
    (fun α =>
      { hom := fun a => some ⟨some a, Option.some_ne_none a⟩
        inv := fun x => match x with
          | ⟨none, hx⟩ => False.elim (hx rfl) | ⟨some a, _⟩ => some a
        hom_inv_id := KleisliCat.ext _ _ _ _ fun _ => rfl
        inv_hom_id := KleisliCat.ext _ _ _ _ fun x => by
          rcases x with ⟨_ | a, hx⟩; exacts [False.elim (hx rfl), rfl] })
    (fun {α β} f => by
      apply KleisliCat.ext; intro a; classical
      change (f a).bind (fun b => some ⟨some b, Option.some_ne_none b⟩) =
        (Equiv.optionSubtypeNe (none : Option β)).symm (f a)
      cases hfa : f a with
      | none => rw [Equiv.optionSubtypeNe_symm_self]; rfl
      | some b => rw [Equiv.optionSubtypeNe_symm_of_ne (Option.some_ne_none b)]; rfl)

private noncomputable def kleisliOptionCounitIso :
    pointedOptionFunctor.{u} ⋙ optionPointedFunctor.{u} ≅ 𝟭 Pointed.{u} :=
  NatIso.ofComponents
    (fun X => by
      classical
      exact Pointed.Iso.mk (Equiv.optionSubtypeNe X.point) (Equiv.optionSubtypeNe_none X.point))
    (fun {X Y} f => by
      classical
      apply Pointed.Hom.ext; funext x; cases x with
      | none =>
        change (Equiv.optionSubtypeNe Y.point) none = f.toFun ((Equiv.optionSubtypeNe X.point) none)
        simp [f.map_point]
      | some y =>
        change (Equiv.optionSubtypeNe Y.point)
            ((Equiv.optionSubtypeNe Y.point).symm (f.toFun y.1)) = f.toFun y.1
        exact (Equiv.optionSubtypeNe Y.point).apply_symm_apply (f.toFun y.1))

/-- Full categorical equivalence `KleisliCat Option.{u} ≌ Pointed.{u}` between partial maps
and basepoint-preserving maps. -/
noncomputable def kleisliOptionEquivPointed : KleisliCat Option.{u} ≌ Pointed.{u} :=
  CategoryTheory.Equivalence.mk optionPointedFunctor pointedOptionFunctor
    kleisliOptionUnitIso kleisliOptionCounitIso

/-- The forward functor of `kleisliOptionEquivPointed` is `optionPointedFunctor`. -/
@[simp] theorem kleisliOptionEquivPointed_functor :
    kleisliOptionEquivPointed.{u}.functor = optionPointedFunctor.{u} := by
  unfold kleisliOptionEquivPointed; rfl

/-- The inverse functor of `kleisliOptionEquivPointed` is `pointedOptionFunctor`. -/
@[simp] theorem kleisliOptionEquivPointed_inverse :
    kleisliOptionEquivPointed.{u}.inverse = pointedOptionFunctor.{u} := by
  unfold kleisliOptionEquivPointed; rfl

/-! ### 3. Guarded Elgot Iteration and `Option.iterate` Bridge -/

/-- `n`-step absorbing unfolding of a guarded step map `f : α → Option (β ⊕ α)`. -/
def elgotStep {α β : Type*} (f : α → Option (β ⊕ α)) : ℕ → α → Option (β ⊕ α)
  | 0, a => f a
  | n + 1, a => (elgotStep f n a).bind (Sum.elim (fun b => some (Sum.inl b)) f)

/-- Zero-step unfolding of `elgotStep`. -/
@[simp] theorem elgotStep_zero {α β : Type*} (f : α → Option (β ⊕ α)) (a : α) :
    elgotStep f 0 a = f a := elgotStep.eq_1 f a

/-- Right-unfolding recurrence for `elgotStep`. -/
@[simp] theorem elgotStep_succ {α β : Type*} (f : α → Option (β ⊕ α)) (n : ℕ) (a : α) :
    elgotStep f (n + 1) a =
      (elgotStep f n a).bind (Sum.elim (fun b => some (Sum.inl b)) f) := elgotStep.eq_2 f a n

/-- Left-unfolding recurrence for `elgotStep`. -/
theorem elgotStep_succ_left {α β : Type*} (f : α → Option (β ⊕ α)) (n : ℕ) (a : α) :
    elgotStep f (n + 1) a =
      (f a).bind (Sum.elim (fun b => some (Sum.inl b)) (elgotStep f n)) := by
  induction n with
  | zero =>
    rw [elgotStep_succ, elgotStep_zero]
    cases f a with | none => rfl | some x => cases x <;> simp
  | succ n ih =>
    rw [elgotStep_succ, ih, Option.bind_assoc]
    cases f a with | none => rfl | some x => cases x with | inl _ => rfl | inr _ => simp

/-- Once `elgotStep` exits with `some (Sum.inl b)`, all later steps stay at `some (Sum.inl b)`. -/
theorem elgotStep_mono_inl {α β : Type*} {f : α → Option (β ⊕ α)} {a : α} {b : β}
    {m n : ℕ} (hmn : m ≤ n) (hm : elgotStep f m a = some (Sum.inl b)) :
    elgotStep f n a = some (Sum.inl b) := by
  induction hmn with | refl => exact hm | step _ ih => simp [elgotStep_succ, ih]

/-- Once `elgotStep` fails with `none`, all later steps stay at `none`. -/
theorem elgotStep_mono_none {α β : Type*} {f : α → Option (β ⊕ α)} {a : α}
    {m n : ℕ} (hmn : m ≤ n) (hm : elgotStep f m a = none) :
    elgotStep f n a = none := by
  induction hmn with | refl => exact hm | step _ ih => simp [elgotStep_succ, ih]

/-- Uniqueness of exit values across step indices for `elgotStep`. -/
theorem elgotStep_inl_unique {α β : Type*} {f : α → Option (β ⊕ α)} {a : α}
    {m n : ℕ} {b₁ b₂ : β} (hm : elgotStep f m a = some (Sum.inl b₁))
    (hn : elgotStep f n a = some (Sum.inl b₂)) : b₁ = b₂ := by
  rcases Nat.le_total m n with hmn | hnm
  · have h := elgotStep_mono_inl hmn hm; rw [hn] at h
    exact Sum.inl_injective (Option.some.inj h).symm
  · have h := elgotStep_mono_inl hnm hn; rw [hm] at h
    exact Sum.inl_injective (Option.some.inj h)

/-- Continuation transition `α → Option α` advancing only on `Sum.inr` loop states. -/
def elgotContinue {α β : Type*} (f : α → Option (β ⊕ α)) : α → Option α :=
  fun a => (f a).bind (Sum.elim (fun _ => none) some)

/-- Unapplied definitional equation for `elgotContinue`. -/
theorem elgotContinue_def {α β : Type*} (f : α → Option (β ⊕ α)) :
    elgotContinue f = fun a => (f a).bind (Sum.elim (fun _ => none) some) := by
  unfold elgotContinue; rfl

/-- Evaluation of `elgotContinue` at a point. -/
@[simp] theorem elgotContinue_apply {α β : Type*} (f : α → Option (β ⊕ α)) (a : α) :
    elgotContinue f a = (f a).bind (Sum.elim (fun _ => none) some) := by unfold elgotContinue; rfl

/-- Characterization of when `elgotContinue f a = some a'`. -/
theorem elgotContinue_eq_some_iff {α β : Type*} (f : α → Option (β ⊕ α)) (a a' : α) :
    elgotContinue f a = some a' ↔ f a = some (Sum.inr a') := by
  rw [elgotContinue_apply]; cases f a with | none => simp | some x => cases x <;> simp

/-- `n`-fold partial continuation iterate of `elgotContinue f`, via `Option.iterate`. -/
def elgotContinueIter {α β : Type*} (f : α → Option (β ⊕ α)) : ℕ → α → Option α :=
  Option.iterate (elgotContinue f)

/-- Unapplied zero-step specification of `elgotContinueIter`. -/
theorem elgotContinueIter_zero_eq {α β : Type*} (f : α → Option (β ⊕ α)) :
    elgotContinueIter f 0 = some := by
  funext a; unfold elgotContinueIter; exact Option.iterate_zero _ a

/-- Unapplied successor specification of `elgotContinueIter` via `kleisliComp`. -/
theorem elgotContinueIter_succ_eq {α β : Type*} (f : α → Option (β ⊕ α)) (n : ℕ) :
    elgotContinueIter f (n + 1) = kleisliComp (elgotContinue f) (elgotContinueIter f n) := by
  funext a; unfold elgotContinueIter; rw [kleisliComp_apply]; exact Option.iterate_succ _ n a

/-- Zero-step evaluation of `elgotContinueIter`. -/
@[simp] theorem elgotContinueIter_zero {α β : Type*} (f : α → Option (β ⊕ α)) (a : α) :
    elgotContinueIter f 0 a = some a := by unfold elgotContinueIter; exact Option.iterate_zero _ a

/-- Left successor recurrence for `elgotContinueIter`. -/
@[simp] theorem elgotContinueIter_succ {α β : Type*}
    (f : α → Option (β ⊕ α)) (n : ℕ) (a : α) :
    elgotContinueIter f (n + 1) a = (elgotContinue f a).bind (elgotContinueIter f n) := by
  unfold elgotContinueIter; exact Option.iterate_succ _ n a

/-- Right successor recurrence for `elgotContinueIter`. -/
theorem elgotContinueIter_succ' {α β : Type*} (f : α → Option (β ⊕ α)) (n : ℕ) (a : α) :
    elgotContinueIter f (n + 1) a = (elgotContinueIter f n a).bind (elgotContinue f) := by
  unfold elgotContinueIter; exact Option.iterate_succ' _ n a

/-- Additivity of `elgotContinueIter` across step counts. -/
theorem elgotContinueIter_add {α β : Type*} (f : α → Option (β ⊕ α)) (m n : ℕ) (a : α) :
    elgotContinueIter f (m + n) a = (elgotContinueIter f m a).bind (elgotContinueIter f n) := by
  unfold elgotContinueIter; exact Option.iterate_add _ m n a

/-- Predicate asserting that `f` exits with a `β` value by step `n`. -/
def elgotHaltsAt {α β : Type*} (f : α → Option (β ⊕ α)) (n : ℕ) (a : α) : Prop :=
  ∃ b : β, elgotStep f n a = some (Sum.inl b)

/-- Predicate asserting that `f` eventually exits from starting state `a`. -/
def elgotHalts {α β : Type*} (f : α → Option (β ⊕ α)) (a : α) : Prop :=
  ∃ n : ℕ, elgotHaltsAt f n a

/-- Definitional equivalence for `elgotHaltsAt`. -/
theorem elgotHaltsAt_iff {α β : Type*} (f : α → Option (β ⊕ α)) (n : ℕ) (a : α) :
    elgotHaltsAt f n a ↔ ∃ b : β, elgotStep f n a = some (Sum.inl b) := by
  unfold elgotHaltsAt; exact Iff.rfl

/-- Definitional equivalence for `elgotHalts`. -/
theorem elgotHalts_iff {α β : Type*} (f : α → Option (β ⊕ α)) (a : α) :
    elgotHalts f a ↔ ∃ n : ℕ, ∃ b : β, elgotStep f n a = some (Sum.inl b) := by
  unfold elgotHalts elgotHaltsAt; exact Iff.rfl

/-- If `elgotContinueIter f n a = some a'`, then earlier steps stay in `Sum.inr` and
`elgotStep f n a = f a'`. -/
theorem elgotStep_eq_of_continueIter_eq_some {α β : Type*} (f : α → Option (β ⊕ α)) :
    ∀ (n : ℕ) (a a' : α), elgotContinueIter f n a = some a' →
      elgotStep f n a = f a' ∧ ∀ k < n, ¬ elgotHaltsAt f k a := by
  intro n; induction n with
  | zero =>
    intro a a' h; rw [elgotContinueIter_zero] at h; cases Option.some.inj h
    exact ⟨elgotStep_zero f a, fun _ hk => by omega⟩
  | succ n ih =>
    intro a a' h; rw [elgotContinueIter_succ, Option.bind_eq_some_iff] at h
    rcases h with ⟨a₁, ha₁, hiter⟩; rw [elgotContinue_eq_some_iff] at ha₁
    obtain ⟨hstep, hlt⟩ := ih a₁ a' hiter
    refine ⟨by rw [elgotStep_succ_left, ha₁]; exact hstep, fun k hk ⟨b, hb⟩ => ?_⟩
    cases k with
    | zero => rw [elgotStep_zero, ha₁] at hb; cases hb
    | succ k => rw [elgotStep_succ_left, ha₁] at hb; exact hlt k (by omega) ⟨b, hb⟩

/-- At the least exit step `n`, `(elgotContinueIter f n a).bind f = some (Sum.inl b)`. -/
theorem continueIter_bind_eq_some_of_least_elgotStep {α β : Type*} (f : α → Option (β ⊕ α)) :
    ∀ (n : ℕ) (a : α) (b : β), elgotStep f n a = some (Sum.inl b) →
      (∀ k < n, ¬ elgotHaltsAt f k a) → (elgotContinueIter f n a).bind f = some (Sum.inl b) := by
  intro n; induction n with
  | zero => intro a b hb _; rw [elgotContinueIter_zero]; exact (elgotStep_zero f a).symm.trans hb
  | succ n ih =>
    intro a b hb hmin; rw [elgotContinueIter_succ]
    cases hfa : f a with
    | none => rw [elgotStep_succ_left, hfa] at hb; cases hb
    | some x => cases x with
      | inl b₀ => exact False.elim (hmin 0 (Nat.zero_lt_succ n) ⟨b₀, hfa⟩)
      | inr a₁ =>
        rw [(elgotContinue_eq_some_iff f a a₁).2 hfa]; rw [elgotStep_succ_left, hfa] at hb
        exact ih a₁ b hb fun k hk ⟨b', hb'⟩ =>
          hmin (k + 1) (Nat.succ_lt_succ hk) ⟨b', by rw [elgotStep_succ_left, hfa]; exact hb'⟩

/-- Once `(elgotContinueIter f n a).bind f = some (Sum.inl b)`, all larger iterates vanish. -/
theorem continueIter_eq_none_of_gt_exit {α β : Type*} {f : α → Option (β ⊕ α)}
    {a : α} {b : β} {n m : ℕ} (hn : (elgotContinueIter f n a).bind f = some (Sum.inl b))
    (hnm : n < m) : elgotContinueIter f m a = none := by
  rw [Option.bind_eq_some_iff] at hn; rcases hn with ⟨aₙ, haₙ, hfaₙ⟩
  have hsucc : elgotContinueIter f (n + 1) a = none := by
    rw [elgotContinueIter_succ', haₙ]; simp [elgotContinue_apply, hfaₙ]
  obtain ⟨d, rfl⟩ : ∃ d, m = n + 1 + d := ⟨m - (n + 1), by omega⟩
  rw [elgotContinueIter_add, hsucc]; rfl

/-- Bridge: `n` is the least exit step of `elgotStep f` iff `(elgotContinueIter f n a).bind f`
exits with `some (Sum.inl b)`. -/
theorem least_elgotStep_iff_continueIter_bind {α β : Type*} (f : α → Option (β ⊕ α))
    (n : ℕ) (a : α) (b : β) :
    (elgotStep f n a = some (Sum.inl b) ∧ ∀ k < n, ¬ elgotHaltsAt f k a) ↔
      (elgotContinueIter f n a).bind f = some (Sum.inl b) := by
  constructor
  · rintro ⟨hb, hmin⟩; exact continueIter_bind_eq_some_of_least_elgotStep f n a b hb hmin
  · intro h; rw [Option.bind_eq_some_iff] at h; rcases h with ⟨a', ha', hfa'⟩
    obtain ⟨hstep, hmin⟩ := elgotStep_eq_of_continueIter_eq_some f n a a' ha'
    exact ⟨hstep.trans hfa', hmin⟩

/-- Guarded Elgot iteration `f† : α → Option β` via `Nat.find` at the least exit index. -/
noncomputable def elgotIter {α β : Type*} (f : α → Option (β ⊕ α)) (a : α) : Option β := by
  classical
  exact if h : ∃ n, elgotHaltsAt f n a then (elgotStep f (Nat.find h) a).bind Sum.getLeft? else none

/-- Least terminating step index when `elgotHalts f a` holds. -/
noncomputable def elgotLeastStep {α β : Type*} (f : α → Option (β ⊕ α)) {a : α}
    (h : elgotHalts f a) : ℕ := by
  classical exact Nat.find ((elgotHalts_iff f a).1 h)

/-- Characterization of `elgotIter f a = some b` via `elgotStep`. -/
theorem elgotIter_eq_some_iff {α β : Type*} (f : α → Option (β ⊕ α)) (a : α) (b : β) :
    elgotIter f a = some b ↔ ∃ n : ℕ, elgotStep f n a = some (Sum.inl b) := by
  classical
  constructor
  · intro h; unfold elgotIter at h; split at h
    · rename_i hhalt; rcases Nat.find_spec hhalt with ⟨b', hb'⟩
      rw [hb'] at h; cases Option.some.inj h; exact ⟨Nat.find hhalt, hb'⟩
    · cases h
  · rintro ⟨n, hn⟩; unfold elgotIter; split
    · rename_i hhalt; rcases Nat.find_spec hhalt with ⟨b', hb'⟩
      rw [hb', elgotStep_inl_unique hb' hn]; rfl
    · exact False.elim (‹¬ ∃ m, elgotHaltsAt f m a› ⟨n, b, hn⟩)

/-- Characterization of `elgotIter f a = none` via `elgotStep`. -/
theorem elgotIter_eq_none_iff {α β : Type*} (f : α → Option (β ⊕ α)) (a : α) :
    elgotIter f a = none ↔ ∀ n b, elgotStep f n a ≠ some (Sum.inl b) := by
  constructor
  · intro h n b hnb; have hs := (elgotIter_eq_some_iff f a b).2 ⟨n, hnb⟩; rw [h] at hs; cases hs
  · intro h; cases hiter : elgotIter f a with
    | none => rfl
    | some b =>
      rcases (elgotIter_eq_some_iff f a b).1 hiter with ⟨n, hn⟩; exact False.elim (h n b hn)

/-- Equivalence between `elgotIter` and termination of `elgotContinueIter f`. -/
theorem elgotIter_eq_some_iff_continueIter {α β : Type*} (f : α → Option (β ⊕ α))
    (a : α) (b : β) :
    elgotIter f a = some b ↔ ∃ n : ℕ, (elgotContinueIter f n a).bind f = some (Sum.inl b) := by
  classical
  rw [elgotIter_eq_some_iff]; constructor
  · rintro ⟨m, hm⟩
    have hhalt : ∃ k, elgotHaltsAt f k a := ⟨m, b, hm⟩
    rcases Nat.find_spec hhalt with ⟨b', hb'⟩; rw [elgotStep_inl_unique hb' hm] at hb'
    exact ⟨Nat.find hhalt, (least_elgotStep_iff_continueIter_bind f (Nat.find hhalt) a b).1
      ⟨hb', fun k hk => Nat.find_min hhalt hk⟩⟩
  · rintro ⟨n, hn⟩; exact ⟨n, ((least_elgotStep_iff_continueIter_bind f n a b).2 hn).1⟩

/-- `elgotLeastStep` is the unique terminating step of `elgotContinueIter f`. -/
theorem elgotLeastStep_eq_iff_continueIter {α β : Type*} (f : α → Option (β ⊕ α))
    {a : α} (h : elgotHalts f a) (n : ℕ) :
    elgotLeastStep f h = n ↔ ∃ b : β, (elgotContinueIter f n a).bind f = some (Sum.inl b) := by
  classical
  unfold elgotLeastStep; rw [Nat.find_eq_iff]; constructor
  · rintro ⟨⟨b, hb⟩, hmin⟩; exact ⟨b, (least_elgotStep_iff_continueIter_bind f n a b).1 ⟨hb, hmin⟩⟩
  · rintro ⟨b, hb⟩
    have ⟨hstep, hmin⟩ := (least_elgotStep_iff_continueIter_bind f n a b).2 hb
    exact ⟨⟨b, hstep⟩, hmin⟩

private theorem option_eq_of_eq_some_iff {α : Type*} {x y : Option α}
    (h : ∀ a, x = some a ↔ y = some a) : x = y := by
  cases x with
  | none => cases y with | none => rfl | some b => exact False.elim (by simpa using (h b).2 rfl)
  | some a => exact ((h a).1 rfl).symm

/-- Least-fixpoint minimality: `elgotIter f` lies below every pre-fixpoint of `f`. -/
theorem elgotIter_le_of_prefixpoint {α β : Type*} (f : α → Option (β ⊕ α)) (r : α → Option β)
    (hr : ∀ a b, kleisliComp f (kleisliCopair some r) a = some b → r a = some b)
    {a : α} {b : β} (h : elgotIter f a = some b) : r a = some b := by
  rcases (elgotIter_eq_some_iff f a b).1 h with ⟨n, hn⟩
  clear h; induction n generalizing a with
  | zero => apply hr; rw [kleisliComp_apply, ← elgotStep_zero f a, hn]; simp
  | succ n ih =>
    rw [elgotStep_succ_left] at hn; cases hfa : f a with
    | none => rw [hfa] at hn; cases hn
    | some x => cases x with
      | inl _ =>
        rw [hfa] at hn; cases Sum.inl_injective (Option.some.inj hn)
        apply hr; rw [kleisliComp_apply, hfa]; simp
      | inr _ =>
        rw [hfa] at hn; simp only [Option.bind_some, Sum.elim_inr] at hn
        apply hr; rw [kleisliComp_apply, hfa]; simp [ih hn]

/-! ### 4. Bloom–Ésik Elgot Monad Laws and Conway Axioms -/

/-- **Elgot Law 1 (Fixpoint / Unfolding)**: `f† = f ≫ [some, f†]`. -/
theorem elgotIter_fixpoint {α β : Type*} (f : α → Option (β ⊕ α)) :
    elgotIter f = kleisliComp f (kleisliCopair some (elgotIter f)) := by
  funext a; apply option_eq_of_eq_some_iff; intro b; rw [elgotIter_eq_some_iff]
  cases hfa : f a with
  | none =>
    simp only [kleisliComp_apply, hfa, Option.bind_none, reduceCtorEq, iff_false, not_exists]
    intro n hn
    rw [elgotStep_mono_none (Nat.zero_le n) ((elgotStep_zero f a).trans hfa)] at hn; cases hn
  | some x => cases x with
    | inl _ =>
      simp only [kleisliComp_apply, hfa, Option.bind_some, kleisliCopair_inl, Option.some.injEq]
      exact ⟨fun ⟨_, hn⟩ => elgotStep_inl_unique ((elgotStep_zero f a).trans hfa) hn,
        fun h => h ▸ ⟨0, (elgotStep_zero f a).trans hfa⟩⟩
    | inr _ =>
      simp only [kleisliComp_apply, hfa, Option.bind_some, kleisliCopair_inr, elgotIter_eq_some_iff]
      constructor
      · rintro ⟨n, hn⟩; cases n with
        | zero => rw [elgotStep_zero, hfa] at hn; cases hn
        | succ n => rw [elgotStep_succ_left, hfa] at hn; exact ⟨n, hn⟩
      · rintro ⟨n, hn⟩; exact ⟨n + 1, by rw [elgotStep_succ_left, hfa]; exact hn⟩

/-- Evaluation of `elgotIter` when `f a = none`. -/
@[simp] theorem elgotIter_of_none {α β : Type*} {f : α → Option (β ⊕ α)} {a : α}
    (h : f a = none) : elgotIter f a = none := by rw [elgotIter_fixpoint, kleisliComp_apply, h]; rfl

/-- Evaluation of `elgotIter` when `f a = some (Sum.inl b)`. -/
@[simp] theorem elgotIter_of_inl {α β : Type*} {f : α → Option (β ⊕ α)} {a : α} {b : β}
    (h : f a = some (Sum.inl b)) : elgotIter f a = some b := by
  rw [elgotIter_fixpoint, kleisliComp_apply, h]; simp

/-- Evaluation of `elgotIter` when `f a = some (Sum.inr a')`. -/
theorem elgotIter_of_inr {α β : Type*} {f : α → Option (β ⊕ α)} {a a' : α}
    (h : f a = some (Sum.inr a')) : elgotIter f a = elgotIter f a' := by
  conv_lhs => rw [elgotIter_fixpoint]
  rw [kleisliComp_apply, h]; simp

private theorem elgotStep_naturality_aux {α β γ : Type*}
    (f : α → Option (β ⊕ α)) (g : β → Option γ) (n : ℕ) (a : α) :
    elgotStep (kleisliComp f (kleisliSumMap g some)) n a =
      (elgotStep f n a).bind (kleisliSumMap g some) := by
  induction n with
  | zero => simp [kleisliComp_apply]
  | succ n ih =>
    rw [elgotStep_succ, ih, elgotStep_succ, Option.bind_assoc, Option.bind_assoc]
    cases elgotStep f n a with
    | none => rfl
    | some x => cases x with
      | inl b => simp only [Option.bind_some, kleisliSumMap_inl, Sum.elim_inl]; cases g b <;> simp
      | inr _ => simp [kleisliComp_apply]

/-- **Elgot Law 2 (Naturality)**: `f† ≫ g = (f ≫ (g ⊕ some))†`. -/
theorem elgotIter_naturality {α β γ : Type*}
    (f : α → Option (β ⊕ α)) (g : β → Option γ) :
    kleisliComp (elgotIter f) g = elgotIter (kleisliComp f (kleisliSumMap g some)) := by
  funext a; apply option_eq_of_eq_some_iff; intro c
  rw [kleisliComp_eq_some_iff, elgotIter_eq_some_iff]; constructor
  · rintro ⟨b, hb, hgb⟩; rcases (elgotIter_eq_some_iff f a b).1 hb with ⟨n, hn⟩
    exact ⟨n, by rw [elgotStep_naturality_aux, hn]; simp [kleisliSumMap_inl, hgb]⟩
  · rintro ⟨n, hn⟩; rw [elgotStep_naturality_aux, Option.bind_eq_some_iff] at hn
    rcases hn with ⟨x, hx, hgx⟩; cases x with
    | inl b =>
      simp only [kleisliSumMap_inl, Option.map_eq_some_iff] at hgx
      rcases hgx with ⟨c', hgb, hc'⟩; cases Sum.inl_injective hc'
      exact ⟨b, (elgotIter_eq_some_iff f a b).2 ⟨n, hx⟩, hgb⟩
    | inr _ => simp at hgx

private theorem codiagonal_inner_aux {α β : Type*} (f : α → Option ((β ⊕ α) ⊕ α)) :
    ∀ (k : ℕ) (a : α) (y : β ⊕ α), elgotStep f k a = some (Sum.inl y) →
      elgotIter (kleisliComp f (kleisliLift (Sum.elim id Sum.inr))) a =
        Sum.elim some (elgotIter (kleisliComp f (kleisliLift (Sum.elim id Sum.inr)))) y := by
  intro k; induction k with
  | zero =>
    intro a y h
    have h' : kleisliComp f (kleisliLift (Sum.elim id Sum.inr)) a = some y := by
      rw [kleisliComp_apply, ← elgotStep_zero f a, h]; simp
    cases y with | inl _ => exact elgotIter_of_inl h' | inr _ => exact elgotIter_of_inr h'
  | succ k ih =>
    intro a y h; rw [elgotStep_succ_left] at h; cases hfa : f a with
    | none => rw [hfa] at h; cases h
    | some x => cases x with
      | inl _ =>
        rw [hfa] at h; cases Sum.inl_injective (Option.some.inj h)
        have h' : kleisliComp f (kleisliLift (Sum.elim id Sum.inr)) a = some y := by
          rw [kleisliComp_apply, hfa]; simp
        cases y with | inl _ => exact elgotIter_of_inl h' | inr _ => exact elgotIter_of_inr h'
      | inr a₁ =>
        rw [hfa] at h; simp only [Option.bind_some, Sum.elim_inr] at h
        rw [elgotIter_of_inr (a' := a₁) (by rw [kleisliComp_apply, hfa]; simp)]; exact ih a₁ y h

/-- **Elgot Law 3 (Codiagonal)**: `(f†)† = (f ≫ [some, inr])†`. -/
theorem elgotIter_codiagonal {α β : Type*} (f : α → Option ((β ⊕ α) ⊕ α)) :
    elgotIter (elgotIter f) = elgotIter (kleisliComp f (kleisliLift (Sum.elim id Sum.inr))) := by
  set g := kleisliComp f (kleisliLift (Sum.elim id Sum.inr))
  funext a; apply option_eq_of_eq_some_iff; intro b; constructor
  · intro h; apply elgotIter_le_of_prefixpoint (elgotIter f) (elgotIter g) _ h
    intro a₀ _ h₀; rw [kleisliComp_eq_some_iff] at h₀; rcases h₀ with ⟨y, hy, hyb⟩
    rcases (elgotIter_eq_some_iff f a₀ y).1 hy with ⟨k, hk⟩
    have haux := codiagonal_inner_aux f k a₀ y hk
    cases y with
    | inl _ => simp only [kleisliCopair_inl, Option.some.injEq] at hyb; subst hyb; exact haux
    | inr _ => simp only [kleisliCopair_inr] at hyb; rw [haux]; exact hyb
  · intro h; apply elgotIter_le_of_prefixpoint g (elgotIter (elgotIter f)) _ h
    intro a₀ _ h₀; rw [kleisliComp_eq_some_iff] at h₀; rcases h₀ with ⟨x, hx, hxb⟩
    cases hfa : f a₀ with
    | none => simp [g, kleisliComp_apply, hfa] at hx
    | some u => cases u with
      | inl y =>
        simp only [g, kleisliComp_apply, hfa, Option.bind_some, kleisliLift_apply, Sum.elim_inl,
          id_eq, Option.some.injEq] at hx; subst hx
        cases y with
        | inl _ =>
          simp only [kleisliCopair_inl, Option.some.injEq] at hxb; subst hxb
          exact elgotIter_of_inl (elgotIter_of_inl hfa)
        | inr _ =>
          simp only [kleisliCopair_inr] at hxb; rw [elgotIter_of_inr (elgotIter_of_inl hfa)]
          exact hxb
      | inr _ =>
        simp only [g, kleisliComp_apply, hfa, Option.bind_some, kleisliLift_apply, Sum.elim_inr,
          Option.some.injEq] at hx; subst hx; simp only [kleisliCopair_inr] at hxb
        conv_lhs => rw [elgotIter_fixpoint (elgotIter f)]
        rw [kleisliComp_apply, elgotIter_of_inr hfa, ← kleisliComp_apply,
          ← elgotIter_fixpoint (elgotIter f)]
        exact hxb

private theorem elgotStep_uniformity_aux {α β γ : Type*}
    (f : α → Option (β ⊕ α)) (g : γ → Option (β ⊕ γ)) (h : α → γ)
    (hcomm : kleisliComp f (kleisliLift (Sum.map id h)) = g ∘ h) (n : ℕ) (a : α) :
    (elgotStep f n a).map (Sum.map id h) = elgotStep g n (h a) := by
  induction n with
  | zero =>
    rw [elgotStep_zero, elgotStep_zero, ← kleisliComp_kleisliLift_right]; exact congrFun hcomm a
  | succ n ih =>
    rw [elgotStep_succ, elgotStep_succ, ← ih]
    cases elgotStep f n a with
    | none => rfl
    | some x => cases x with
      | inl _ => rfl
      | inr a' =>
        simp only [Option.map_some, Sum.map_inr, Option.bind_some, Sum.elim_inr]
        rw [← kleisliComp_kleisliLift_right]; exact congrFun hcomm a'

/-- **Elgot Law 4 (Uniformity)**: for total `h : α → γ` intertwining `f` and `g`, `f† = g† ∘ h`. -/
theorem elgotIter_uniformity {α β γ : Type*}
    (f : α → Option (β ⊕ α)) (g : γ → Option (β ⊕ γ)) (h : α → γ)
    (hcomm : kleisliComp f (kleisliLift (Sum.map id h)) = g ∘ h) :
    elgotIter f = elgotIter g ∘ h := by
  funext a; apply option_eq_of_eq_some_iff; intro b
  rw [elgotIter_eq_some_iff, Function.comp_apply, elgotIter_eq_some_iff]; constructor
  · rintro ⟨n, hn⟩; exact ⟨n, by rw [← elgotStep_uniformity_aux f g h hcomm n a, hn]; rfl⟩
  · rintro ⟨n, hn⟩
    have hmap := elgotStep_uniformity_aux f g h hcomm n a; rw [hn] at hmap
    cases hstep : elgotStep f n a with
    | none => rw [hstep] at hmap; cases hmap
    | some x => cases x with
      | inl _ =>
        rw [hstep] at hmap; cases Sum.inl_injective (Option.some.inj hmap); exact ⟨n, hstep⟩
      | inr _ => rw [hstep] at hmap; cases hmap

/-- Strong Kleisli uniformity in `Option`: `f ≫ (some ⊕ h) = h ≫ g` implies `f† = h ≫ g†`. -/
theorem elgotIter_kleisli_uniformity {α β γ : Type*}
    (f : α → Option (β ⊕ α)) (g : γ → Option (β ⊕ γ)) (h : α → Option γ)
    (hcomm : kleisliComp f (kleisliSumMap some h) = kleisliComp h g) :
    elgotIter f = kleisliComp h (elgotIter g) := by
  have hbase : ∀ (a : α) (c : γ) (b : β),
      h a = some c → g c = some (Sum.inl b) → elgotIter f a = some b := by
    intro a c b hha hgc; have hc := congrFun hcomm a
    rw [kleisliComp_apply, kleisliComp_apply, hha, Option.bind_some, hgc] at hc
    cases hfa : f a with
    | none => simp [hfa] at hc
    | some x => cases x with
      | inl _ =>
        simp only [hfa, Option.bind_some, kleisliSumMap_inl, Option.map_some,
          Option.some.injEq, Sum.inl.injEq] at hc; exact elgotIter_of_inl (hc ▸ hfa)
      | inr a' => rw [hfa] at hc; cases hha' : h a' <;> simp [kleisliSumMap_inr, hha'] at hc
  have hback : ∀ (n : ℕ) (a : α) (c : γ) (b : β),
      h a = some c → elgotStep g n c = some (Sum.inl b) → elgotIter f a = some b := by
    intro n; induction n with
    | zero => intro a c b hha hgc; rw [elgotStep_zero] at hgc; exact hbase a c b hha hgc
    | succ n ih =>
      intro a c b hha hn; rw [elgotStep_succ_left] at hn; cases hgc : g c with
      | none => simp [hgc] at hn
      | some y => cases y with
        | inl b' =>
          simp only [hgc, Option.bind_some, Sum.elim_inl, Option.some.injEq, Sum.inl.injEq] at hn
          subst hn; exact hbase a c b' hha hgc
        | inr c' =>
          simp only [hgc, Option.bind_some, Sum.elim_inr] at hn
          have hc := congrFun hcomm a
          rw [kleisliComp_apply, kleisliComp_apply, hha, Option.bind_some, hgc] at hc
          cases hfa : f a with
          | none => simp [hfa] at hc
          | some x => cases x with
            | inl _ => simp [hfa] at hc
            | inr a' =>
              simp only [hfa, Option.bind_some, kleisliSumMap_inr, Option.map_eq_some_iff] at hc
              rcases hc with ⟨_, hha', hc''⟩; cases Sum.inr_injective hc''
              rw [elgotIter_of_inr hfa]; exact ih a' c' b hha' hn
  funext a; apply option_eq_of_eq_some_iff; intro b; constructor
  · intro hf; apply elgotIter_le_of_prefixpoint f (kleisliComp h (elgotIter g)) _ hf
    intro a₀ _ h₀; rw [kleisliComp_eq_some_iff] at h₀; rcases h₀ with ⟨x, hfa, hx⟩
    have hc := (congrFun hcomm a₀).symm; rw [kleisliComp_apply, kleisliComp_apply, hfa] at hc
    cases x with
    | inl b₁ =>
      simp only [kleisliCopair_inl, Option.some.injEq] at hx; subst hx
      simp only [Option.bind_some, kleisliSumMap_inl, Option.map_some] at hc
      rcases (kleisliComp_eq_some_iff h g a₀ (Sum.inl b₁)).1 hc with ⟨c, hha, hgc⟩
      rw [kleisliComp_apply, hha]; exact elgotIter_of_inl hgc
    | inr _ =>
      simp only [kleisliCopair_inr, kleisliComp_eq_some_iff] at hx; rcases hx with ⟨c₁, hha₁, hgc₁⟩
      simp only [Option.bind_some, kleisliSumMap_inr, hha₁, Option.map_some] at hc
      rcases (kleisliComp_eq_some_iff h g a₀ (Sum.inr c₁)).1 hc with ⟨c, hha, hgc⟩
      rw [kleisliComp_apply, hha, Option.bind_some, elgotIter_of_inr hgc]; exact hgc₁
  · intro hg; rw [kleisliComp_eq_some_iff] at hg; rcases hg with ⟨c, hha, hgc⟩
    rcases (elgotIter_eq_some_iff g c b).1 hgc with ⟨n, hn⟩; exact hback n a c b hha hn

private theorem dinaturality_le {α β γ : Type*}
    (f : α → Option (β ⊕ γ)) (g : γ → Option (β ⊕ α)) {a : α} {b : β}
    (h : elgotIter (kleisliComp f (kleisliCopair (kleisliLift Sum.inl) g)) a = some b) :
    kleisliComp f (kleisliCopair some
      (elgotIter (kleisliComp g (kleisliCopair (kleisliLift Sum.inl) f)))) a = some b := by
  set F := kleisliComp f (kleisliCopair (kleisliLift Sum.inl) g)
  set G := kleisliComp g (kleisliCopair (kleisliLift Sum.inl) f)
  set R := kleisliComp f (kleisliCopair some (elgotIter G))
  apply elgotIter_le_of_prefixpoint F R _ h
  intro a₀ _ h₀; rw [kleisliComp_eq_some_iff] at h₀; rcases h₀ with ⟨x, hFa, hx⟩
  rw [kleisliComp_eq_some_iff] at hFa; rcases hFa with ⟨y, hfa, hy⟩
  cases y with
  | inl _ =>
    simp only [kleisliCopair_inl, kleisliLift_apply, Option.some.injEq] at hy; subst hy
    simp only [kleisliCopair_inl, Option.some.injEq] at hx; subst hx; simp [R, kleisliComp_apply,
      hfa]
  | inr c =>
    simp only [kleisliCopair_inr] at hy
    cases x with
    | inl _ =>
      simp only [kleisliCopair_inl, Option.some.injEq] at hx; subst hx
      simp only [R, kleisliComp_apply, hfa, Option.bind_some, kleisliCopair_inr]
      exact elgotIter_of_inl (by simp [G, kleisliComp_apply, hy])
    | inr a₁ =>
      simp only [kleisliCopair_inr] at hx
      simp only [R, kleisliComp_apply, hfa, Option.bind_some, kleisliCopair_inr]
      rw [elgotIter_fixpoint G, kleisliComp_apply]
      have hGc : G c = f a₁ := by simp [G, kleisliComp_apply, hy]
      rw [hGc]; exact hx

/-- **Conway Dinaturality**: `(f ≫ [inl, g])† = f ≫ [some, (g ≫ [inl, f])†]`. -/
theorem elgotIter_dinaturality {α β γ : Type*}
    (f : α → Option (β ⊕ γ)) (g : γ → Option (β ⊕ α)) :
    elgotIter (kleisliComp f (kleisliCopair (kleisliLift Sum.inl) g)) =
      kleisliComp f (kleisliCopair some
        (elgotIter (kleisliComp g (kleisliCopair (kleisliLift Sum.inl) f)))) := by
  funext a; apply option_eq_of_eq_some_iff; intro b; constructor
  · exact dinaturality_le f g
  · intro h; rw [kleisliComp_eq_some_iff] at h; rcases h with ⟨y, hfa, hy⟩
    cases y with
    | inl _ =>
      simp only [kleisliCopair_inl, Option.some.injEq] at hy; subst hy
      exact elgotIter_of_inl (by simp [kleisliComp_apply, hfa])
    | inr _ =>
      simp only [kleisliCopair_inr] at hy
      rw [elgotIter_fixpoint, kleisliComp_apply, kleisliComp_apply, hfa, Option.bind_some,
        kleisliCopair_inr]
      exact dinaturality_le g f hy

private theorem bekic_gStar_compat {α β γ : Type*}
    (f : α → Option (γ ⊕ (α ⊕ β))) (g : β → Option (γ ⊕ (α ⊕ β))) :
    ∀ (n : ℕ) (b : β) (y : γ ⊕ α),
      elgotStep (kleisliComp g (kleisliLift (sumAssocEquiv γ α β).symm)) n b = some (Sum.inl y) →
      elgotIter (kleisliCopair f g) (Sum.inr b) =
        Sum.elim some (fun a => elgotIter (kleisliCopair f g) (Sum.inl a)) y := by
  set g' := kleisliComp g (kleisliLift (sumAssocEquiv γ α β).symm)
  intro n; induction n with
  | zero =>
    intro b y h
    simp only [elgotStep_zero, g', kleisliComp_kleisliLift_right, Option.map_eq_some_iff] at h
    rcases h with ⟨z, hgb, hz⟩; cases z with
    | inl _ =>
      simp only [sumAssocEquiv_symm_inl, Sum.inl.injEq] at hz; subst hz
      exact elgotIter_of_inl (a := Sum.inr b) hgb
    | inr ab => cases ab with
      | inl _ =>
        simp only [sumAssocEquiv_symm_inr_inl, Sum.inl.injEq] at hz; subst hz
        exact elgotIter_of_inr (a := Sum.inr b) hgb
      | inr _ => simp at hz
  | succ n ih =>
    intro b y h; rw [elgotStep_succ_left] at h; cases hgb : g b with
    | none => simp [g', kleisliComp_apply, hgb] at h
    | some z => cases z with
      | inl _ =>
        simp only [g', kleisliComp_apply, hgb, Option.bind_some, kleisliLift_apply,
          sumAssocEquiv_symm_inl, Sum.elim_inl, Option.some.injEq, Sum.inl.injEq] at h
        subst h; exact elgotIter_of_inl (a := Sum.inr b) hgb
      | inr ab => cases ab with
        | inl _ =>
          simp only [g', kleisliComp_apply, hgb, Option.bind_some, kleisliLift_apply,
            sumAssocEquiv_symm_inr_inl, Sum.elim_inl, Option.some.injEq, Sum.inl.injEq] at h
          subst h; exact elgotIter_of_inr (a := Sum.inr b) hgb
        | inr b' =>
          simp only [g', kleisliComp_apply, hgb, Option.bind_some, kleisliLift_apply,
            sumAssocEquiv_symm_inr_inr, Sum.elim_inr] at h
          rw [elgotIter_of_inr (a := Sum.inr b) hgb]; exact ih b' y h

/-- **Conway Bekić Pairing Identity**: simultaneous iteration on `α ⊕ β` decomposes into iterating
the `β` component first and substituting into the `α` component. -/
theorem elgotIter_bekic {α β γ : Type*}
    (f : α → Option (γ ⊕ (α ⊕ β))) (g : β → Option (γ ⊕ (α ⊕ β))) :
    let gStar : β → Option (γ ⊕ α) :=
      elgotIter (kleisliComp g (kleisliLift (sumAssocEquiv γ α β).symm))
    let fStar : α → Option γ :=
      elgotIter (kleisliComp (kleisliComp f (kleisliLift (sumAssocEquiv γ α β).symm))
        (kleisliCopair some gStar))
    elgotIter (kleisliCopair f g) =
      kleisliCopair fStar (kleisliComp gStar (kleisliCopair some fStar)) := by
  intro gStar fStar
  set H := kleisliCopair f g
  set g' := kleisliComp g (kleisliLift (sumAssocEquiv γ α β).symm)
  set fHat := kleisliComp (kleisliComp f (kleisliLift (sumAssocEquiv γ α β).symm))
    (kleisliCopair some gStar)
  set R := kleisliCopair fStar (kleisliComp gStar (kleisliCopair some fStar))
  have hfixR : ∀ x, kleisliComp H (kleisliCopair some R) x = R x := by
    intro x; cases x with
    | inl a =>
      simp only [H, R, kleisliComp_apply, kleisliCopair_inl]
      change (f a).bind (kleisliCopair some R) = elgotIter fHat a
      rw [elgotIter_fixpoint fHat, kleisliComp_apply]
      cases hfa : f a with
      | none => simp [fHat, kleisliComp_apply, hfa]
      | some z => cases z with
        | inl _ => simp [fHat, kleisliComp_apply, hfa]
        | inr ab => cases ab <;> simp [fHat, R, kleisliComp_apply, hfa, fStar]
    | inr b =>
      simp only [H, R, kleisliComp_apply, kleisliCopair_inr]
      change (g b).bind (kleisliCopair some R) = (elgotIter g' b).bind (kleisliCopair some fStar)
      rw [elgotIter_fixpoint g', kleisliComp_apply, Option.bind_assoc]
      cases hgb : g b with
      | none => simp [g', kleisliComp_apply, hgb]
      | some z => cases z with
        | inl _ => simp [g', kleisliComp_apply, hgb]
        | inr ab => cases ab with
          | inl _ => simp [g', R, kleisliComp_apply, hgb, fStar]
          | inr _ => simp [g', R, kleisliComp_apply, hgb, gStar]
  have hfStar_le : ∀ a c, fStar a = some c → elgotIter H (Sum.inl a) = some c := by
    intro a c h; apply elgotIter_le_of_prefixpoint fHat (fun a' => elgotIter H (Sum.inl a')) _ h
    intro a₀ _ h₀; cases hfa : f a₀ with
    | none => simp [fHat, kleisliComp_apply, hfa] at h₀
    | some z => cases z with
      | inl _ =>
        simp only [fHat, kleisliComp_apply, hfa, Option.bind_some, kleisliLift_apply,
          sumAssocEquiv_symm_inl, kleisliCopair_inl, Option.some.injEq] at h₀
        subst h₀; exact elgotIter_of_inl (a := Sum.inl a₀) hfa
      | inr ab => cases ab with
        | inl _ =>
          simp only [fHat, kleisliComp_apply, hfa, Option.bind_some, kleisliLift_apply,
            sumAssocEquiv_symm_inr_inl, kleisliCopair_inl, kleisliCopair_inr] at h₀
          rw [elgotIter_of_inr (a := Sum.inl a₀) hfa]; exact h₀
        | inr b₁ =>
          simp only [fHat, kleisliComp_apply, hfa, Option.bind_some, kleisliLift_apply,
            sumAssocEquiv_symm_inr_inr, kleisliCopair_inr] at h₀
          rw [Option.bind_eq_some_iff] at h₀; rcases h₀ with ⟨y, hy, hyc⟩
          rcases (elgotIter_eq_some_iff g' b₁ y).1 hy with ⟨n, hn⟩
          rw [elgotIter_of_inr (a := Sum.inl a₀) hfa, bekic_gStar_compat f g n b₁ y hn]
          cases y <;> simpa using hyc
  funext x; apply option_eq_of_eq_some_iff; intro c; constructor
  · exact elgotIter_le_of_prefixpoint H R fun x₀ _ hx => (hfixR x₀).symm.trans hx
  · intro h; cases x with
    | inl a => exact hfStar_le a c h
    | inr b =>
      simp only [R, kleisliCopair_inr, kleisliComp_eq_some_iff] at h
      rcases h with ⟨y, hy, hyc⟩; rcases (elgotIter_eq_some_iff g' b y).1 hy with ⟨n, hn⟩
      rw [bekic_gStar_compat f g n b y hn]
      cases y with | inl _ => simpa using hyc | inr a' => exact hfStar_le a' c (by simpa using hyc)

/-- **Master Theorem**: `elgotIter` on `Option` satisfies all four Bloom–Ésik Elgot monad laws
(fixpoint, naturality, codiagonal, uniformity) together with Conway dinaturality and Bekić
pairing. -/
theorem optionSum_elgotIteration_conwayAxioms :
    (∀ {α β : Type u} (f : α → Option (β ⊕ α)),
      elgotIter f = kleisliComp f (kleisliCopair some (elgotIter f))) ∧
    (∀ {α β γ : Type u} (f : α → Option (β ⊕ α)) (g : β → Option γ),
      kleisliComp (elgotIter f) g = elgotIter (kleisliComp f (kleisliSumMap g some))) ∧
    (∀ {α β : Type u} (f : α → Option ((β ⊕ α) ⊕ α)),
      elgotIter (elgotIter f) =
        elgotIter (kleisliComp f (kleisliLift (Sum.elim id Sum.inr)))) ∧
    (∀ {α β γ : Type u} (f : α → Option (β ⊕ α)) (g : γ → Option (β ⊕ γ)) (h : α → γ),
      kleisliComp f (kleisliLift (Sum.map id h)) = g ∘ h → elgotIter f = elgotIter g ∘ h) ∧
    (∀ {α β γ : Type u} (f : α → Option (β ⊕ γ)) (g : γ → Option (β ⊕ α)),
      elgotIter (kleisliComp f (kleisliCopair (kleisliLift Sum.inl) g)) =
        kleisliComp f (kleisliCopair some
          (elgotIter (kleisliComp g (kleisliCopair (kleisliLift Sum.inl) f))))) ∧
    (∀ {α β γ : Type u} (f : α → Option (γ ⊕ (α ⊕ β))) (g : β → Option (γ ⊕ (α ⊕ β))),
      let gStar := elgotIter (kleisliComp g (kleisliLift (sumAssocEquiv γ α β).symm))
      let fStar := elgotIter (kleisliComp
        (kleisliComp f (kleisliLift (sumAssocEquiv γ α β).symm))
        (kleisliCopair some gStar))
      elgotIter (kleisliCopair f g) =
        kleisliCopair fStar (kleisliComp gStar (kleisliCopair some fStar))) :=
  ⟨elgotIter_fixpoint, elgotIter_naturality, elgotIter_codiagonal,
   elgotIter_uniformity, elgotIter_dinaturality, elgotIter_bekic⟩

/-! ### 5. Arbib–Manes Partial-Sum Symmetric Monoidal Trace Axioms -/

/-- Arbib–Manes partial-sum trace operator on Kleisli morphisms `X ⊕ U → Option (Y ⊕ U)`. -/
noncomputable def partialTrace {X Y U : Type*} (f : X ⊕ U → Option (Y ⊕ U)) : X → Option Y :=
  kleisliComp (fun x => f (Sum.inl x))
    (kleisliCopair some (elgotIter (fun u => f (Sum.inr u))))

/-- Unapplied definitional equation for `partialTrace`. -/
theorem partialTrace_def {X Y U : Type*} (f : X ⊕ U → Option (Y ⊕ U)) :
    partialTrace f =
      kleisliComp (fun x => f (Sum.inl x))
        (kleisliCopair some (elgotIter (fun u => f (Sum.inr u)))) := by unfold partialTrace; rfl

/-- Pointwise evaluation of `partialTrace`. -/
theorem partialTrace_apply {X Y U : Type*} (f : X ⊕ U → Option (Y ⊕ U)) (x : X) :
    partialTrace f x =
      (f (Sum.inl x)).bind (Sum.elim some (elgotIter (fun u => f (Sum.inr u)))) := by
  rw [partialTrace_def, kleisliComp_apply, kleisliCopair_def]

/-- **JSV Trace Axiom 1 (Left Tightening)**: naturality in the input `X`. -/
theorem partialTrace_natural_left {X' X Y U : Type*}
    (g : X' → Option X) (f : X ⊕ U → Option (Y ⊕ U)) :
    partialTrace (kleisliComp (kleisliSumMap g some) f) = kleisliComp g (partialTrace f) := by
  have hright : (fun u : U => kleisliComp (kleisliSumMap g some) f (Sum.inr u)) =
      fun u => f (Sum.inr u) := by funext u; simp [kleisliComp_apply]
  funext x'; rw [partialTrace_apply, hright, kleisliComp_apply, kleisliComp_apply,
    kleisliSumMap_inl]
  cases g x' <;> simp [partialTrace_apply]

/-- **JSV Trace Axiom 2 (Right Tightening)**: naturality in the output `Y`. -/
theorem partialTrace_natural_right {X Y Y' U : Type*}
    (f : X ⊕ U → Option (Y ⊕ U)) (h : Y → Option Y') :
    partialTrace (kleisliComp f (kleisliSumMap h some)) = kleisliComp (partialTrace f) h := by
  have hiter : elgotIter (fun u => kleisliComp f (kleisliSumMap h some) (Sum.inr u)) =
      kleisliComp (elgotIter (fun u => f (Sum.inr u))) h :=
    (elgotIter_naturality (fun u => f (Sum.inr u)) h).symm
  funext x; rw [partialTrace_apply, hiter, kleisliComp_apply, kleisliComp_apply, partialTrace_apply]
  cases f (Sum.inl x) with
  | none => rfl
  | some z => cases z with
    | inl y => simp only [Option.bind_some, kleisliSumMap_inl, Sum.elim_inl]; cases h y <;> simp
    | inr _ => simp [kleisliComp_apply]

/-- **JSV Trace Axiom 3 (Dinaturality / Sliding)**:
`Tr^U(f ≫ (some ⊕ g)) = Tr^V((some ⊕ g) ≫ f)`. -/
theorem partialTrace_dinatural {X Y U V : Type*}
    (f : X ⊕ U → Option (Y ⊕ V)) (g : V → Option U) :
    partialTrace (kleisliComp f (kleisliSumMap some g)) =
      partialTrace (kleisliComp (kleisliSumMap some g) f) := by
  set fR : U → Option (Y ⊕ V) := fun u => f (Sum.inr u)
  set gR : V → Option (Y ⊕ U) := fun v => (g v).map Sum.inr
  have h1 : (fun u => kleisliComp f (kleisliSumMap some g) (Sum.inr u)) =
      kleisliComp fR (kleisliCopair (kleisliLift Sum.inl) gR) := by
    funext u; cases hfu : f (Sum.inr u) with
    | none => simp [fR, kleisliComp_apply, hfu]
    | some z => cases z <;> simp [fR, gR, kleisliComp_apply, hfu]
  have h2 : (fun v => kleisliComp (kleisliSumMap some g) f (Sum.inr v)) =
      kleisliComp gR (kleisliCopair (kleisliLift Sum.inl) fR) := by
    funext v; cases hgv : g v <;> simp [gR, fR, kleisliComp_apply, hgv]
  have hdinat := elgotIter_dinaturality fR gR
  funext x; rw [partialTrace_apply, partialTrace_apply, h1, h2, hdinat]
  simp only [kleisliComp_apply, kleisliSumMap_inl, Option.map_some, Option.bind_some]
  cases hfx : f (Sum.inl x) with
  | none => rfl
  | some z => cases z with
    | inl _ => rfl
    | inr v =>
      simp only [Option.bind_some, kleisliSumMap_inr, Sum.elim_inr]
      conv_rhs => rw [elgotIter_fixpoint]
      rw [kleisliComp_apply, kleisliComp_apply]
      cases hgv : g v <;> simp [gR, fR, hgv, kleisliCopair_def]

/-- **JSV Trace Axiom 4 (Vanishing I)**: tracing over an empty type is trivial. -/
theorem partialTrace_vanishing_empty {X Y U : Type*} [IsEmpty U]
    (f : X ⊕ U → Option (Y ⊕ U)) :
    partialTrace f =
      kleisliComp (kleisliLift (sumEmptyEquiv X U).symm)
        (kleisliComp f (kleisliLift (sumEmptyEquiv Y U))) := by
  funext x
  simp only [partialTrace_apply, kleisliComp_apply, kleisliLift_apply, Option.bind_some,
    sumEmptyEquiv_symm_apply]
  cases f (Sum.inl x) with
  | none => rfl
  | some z => cases z with | inl _ => simp | inr u => exact IsEmpty.elim ‹IsEmpty U› u

/-- **JSV Trace Axiom 5 (Vanishing II)**: iterated tracing over `V` then `U` equals tracing over
`U ⊕ V` along `sumAssocEquiv`. -/
theorem partialTrace_vanishing_sum {X Y U V : Type*}
    (f : (X ⊕ U) ⊕ V → Option ((Y ⊕ U) ⊕ V)) :
    partialTrace (partialTrace f) =
      partialTrace (kleisliComp (kleisliLift (sumAssocEquiv X U V).symm)
        (kleisliComp f (kleisliLift (sumAssocEquiv Y U V)))) := by
  set F := kleisliComp (kleisliLift (sumAssocEquiv X U V).symm)
    (kleisliComp f (kleisliLift (sumAssocEquiv Y U V)))
  set fU : U → Option (Y ⊕ (U ⊕ V)) := fun u => F (Sum.inr (Sum.inl u))
  set gV : V → Option (Y ⊕ (U ⊕ V)) := fun v => F (Sum.inr (Sum.inr v))
  have hcop : (fun uv : U ⊕ V => F (Sum.inr uv)) = kleisliCopair fU gV :=
    funext fun uv => by cases uv <;> simp [fU, gV]
  have hg' : kleisliComp gV (kleisliLift (sumAssocEquiv Y U V).symm) =
      fun v => f (Sum.inr v) := by
    funext v; simp only [gV, F, kleisliComp_apply, kleisliLift_apply, Option.bind_some,
      sumAssocEquiv_symm_inr_inr]; cases f (Sum.inr v) <;> simp
  have hfHat : kleisliComp (kleisliComp fU (kleisliLift (sumAssocEquiv Y U V).symm))
        (kleisliCopair some (elgotIter (fun v => f (Sum.inr v)))) =
      fun u => partialTrace f (Sum.inr u) := by
    funext u; simp only [fU, F, partialTrace_apply, kleisliComp_apply, kleisliLift_apply,
      Option.bind_some, sumAssocEquiv_symm_inr_inl]
    cases f (Sum.inl (Sum.inr u)) with
    | none => rfl | some _ => simp only [Option.bind_some, Equiv.symm_apply_apply,
      kleisliCopair_def]
  have hbekic := elgotIter_bekic fU gV
  dsimp only at hbekic; rw [hg', hfHat] at hbekic
  funext x; rw [partialTrace_apply, partialTrace_apply, partialTrace_apply, hcop, hbekic]
  have hFx : F (Sum.inl x) = (f (Sum.inl (Sum.inl x))).map (sumAssocEquiv Y U V) := by
    simp only [F, kleisliComp_apply, kleisliLift_apply, Option.bind_some, sumAssocEquiv_symm_inl]
    cases f (Sum.inl (Sum.inl x)) <;> rfl
  rw [hFx]; cases f (Sum.inl (Sum.inl x)) with
  | none => rfl
  | some z => cases z with
    | inl yu => cases yu <;> simp
    | inr _ => simp [kleisliComp_apply, kleisliCopair_def]

/-- **JSV Trace Axiom 6 (Superposing)**: tensoring a trace on the left with `some : Z → Option Z`
commutes with tracing over `U`. -/
theorem partialTrace_superposing {Z X Y U : Type*} (f : X ⊕ U → Option (Y ⊕ U)) :
    kleisliSumMap (some : Z → Option Z) (partialTrace f) =
      partialTrace (kleisliComp (kleisliLift (sumAssocEquiv Z X U))
        (kleisliComp (kleisliSumMap some f) (kleisliLift (sumAssocEquiv Z Y U).symm))) := by
  set F := kleisliComp (kleisliLift (sumAssocEquiv Z X U))
    (kleisliComp (kleisliSumMap some f) (kleisliLift (sumAssocEquiv Z Y U).symm))
  have hright : (fun u : U => F (Sum.inr u)) =
      kleisliComp (fun u => f (Sum.inr u)) (kleisliSumMap (kleisliLift Sum.inr) some) := by
    funext u; simp only [F, kleisliComp_apply, kleisliLift_apply, Option.bind_some,
      sumAssocEquiv_inr, kleisliSumMap_inr]
    cases f (Sum.inr u) with | none => rfl | some z => cases z <;> simp
  have hiter : elgotIter (fun u => F (Sum.inr u)) =
      kleisliComp (elgotIter (fun u => f (Sum.inr u))) (kleisliLift Sum.inr) := by
    rw [hright]; exact (elgotIter_naturality (fun u => f (Sum.inr u)) (kleisliLift Sum.inr)).symm
  funext zx; cases zx with
  | inl _ => simp [partialTrace_apply, F, kleisliComp_apply]
  | inr x =>
    rw [kleisliSumMap_inr, partialTrace_apply, partialTrace_apply, hiter]
    have hFx : F (Sum.inl (Sum.inr x)) = (f (Sum.inl x)).map (Sum.map Sum.inr id) := by
      simp only [F, kleisliComp_apply, kleisliLift_apply, Option.bind_some,
        sumAssocEquiv_inl_inr, kleisliSumMap_inr]
      cases f (Sum.inl x) with | none => rfl | some z => cases z <;> simp
    rw [hFx]; cases f (Sum.inl x) with
    | none => rfl
    | some z => cases z with
      | inl _ => rfl
      | inr _ =>
        simp only [Option.map_some, Sum.map_inr, id_eq, Option.bind_some, Sum.elim_inr,
          kleisliComp_kleisliLift_right]

/-- **JSV Trace Axiom 7 (Yanking)**: tracing `sumCommEquiv U U` yields the Kleisli identity. -/
theorem partialTrace_yanking (U : Type*) :
    partialTrace (kleisliLift (sumCommEquiv U U)) = (some : U → Option U) := by
  funext u
  simp only [partialTrace_apply, kleisliLift_apply, sumCommEquiv_inl, Option.bind_some,
    Sum.elim_inr]
  exact elgotIter_of_inl (a := u) (b := u) (by simp)

/-! ### 6. Non-Vacuity and Sharpness Witnesses -/

/-- Countdown loop step returning `Sum.inl ()` at `0` and looping to `Sum.inr k` at `k + 1`. -/
def countdownBody : ℕ → Option (Unit ⊕ ℕ)
  | 0 => some (Sum.inl ())
  | k + 1 => some (Sum.inr k)

/-- Evaluation of `countdownBody` at `0`. -/
@[simp] theorem countdownBody_zero : countdownBody 0 = some (Sum.inl ()) := by
  unfold countdownBody; rfl

/-- Evaluation of `countdownBody` at `k + 1`. -/
@[simp] theorem countdownBody_succ (k : ℕ) : countdownBody (k + 1) = some (Sum.inr k) := by
  unfold countdownBody; rfl

private theorem elgotStep_countdownBody_add (m k : ℕ) :
    elgotStep countdownBody m (m + k) = countdownBody k := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.succ_add, elgotStep_succ_left, countdownBody_succ]; exact ih

/-- Concrete non-vacuity witness: `countdownBody` halts at exact least step `n` with `()`. -/
theorem countdownBody_halts_exact (n : ℕ) :
    ∃ h : elgotHalts countdownBody n,
      elgotLeastStep countdownBody h = n ∧ elgotIter countdownBody n = some () := by
  have hstep : elgotStep countdownBody n n = some (Sum.inl ()) := by
    simpa [countdownBody_zero] using elgotStep_countdownBody_add n 0
  have hhalt : elgotHalts countdownBody n := ⟨n, (), hstep⟩
  refine ⟨hhalt, ?_, (elgotIter_eq_some_iff countdownBody n ()).2 ⟨n, hstep⟩⟩
  rw [elgotLeastStep_eq_iff_continueIter]
  refine ⟨(), (least_elgotStep_iff_continueIter_bind countdownBody n n ()).1 ⟨hstep, ?_⟩⟩
  intro k hk ⟨_, hb⟩
  obtain ⟨d, hd⟩ : ∃ d, n = k + (d + 1) := ⟨n - k - 1, by omega⟩
  rw [hd, elgotStep_countdownBody_add, countdownBody_succ] at hb; cases hb

/-- Concrete non-vacuity witness: a self-looping body diverges and returns `none`. -/
theorem selfLoop_elgotIter_none (α β : Type*) (a : α) :
    elgotIter (fun x : α => (some (Sum.inr x) : Option (β ⊕ α))) a = none := by
  rw [elgotIter_eq_none_iff]; intro n b
  have hstep : ∀ m, elgotStep (fun x : α => (some (Sum.inr x) : Option (β ⊕ α))) m a =
      some (Sum.inr a) := by
    intro m; induction m with | zero => rfl | succ m ih => simp [elgotStep_succ, ih]
  rw [hstep n]; intro h; cases h

/-- Concrete non-vacuity witness: an immediately failing body returns `none`. -/
theorem failLoop_elgotIter_none (α β : Type*) (a : α) :
    elgotIter (fun _ : α => (none : Option (β ⊕ α))) a = none := elgotIter_of_none rfl

/-- Sharpness witness (non-uniqueness of fixpoints): the self-loop satisfies the fixpoint equation
for distinct partial functions, confirming `elgotIter` selects the least fixpoint. -/
theorem selfLoop_fixpoint_not_unique :
    ∃ (f : Unit → Option (Bool ⊕ Unit)) (r₁ r₂ : Unit → Option Bool),
      r₁ = kleisliComp f (kleisliCopair some r₁) ∧
      r₂ = kleisliComp f (kleisliCopair some r₂) ∧ r₁ ≠ r₂ := by
  refine ⟨fun _ => some (Sum.inr ()), fun _ => none, fun _ => some true,
    by funext _; simp, by funext _; simp, fun h => by cases congrFun h ()⟩

/-- Sharpness witness for partial `h : α → Option γ`: if the uniformity intertwining equation is
only assumed on the defined domain `{ a | h a = some c }` of a non-total partial `h`, uniformity
fails (`elgotIter f true = some () ≠ none = kleisliComp h (elgotIter g) true`). -/
theorem elgotIter_partialDomain_uniformity_counterexample :
    ∃ (f : Bool → Option (Unit ⊕ Bool)) (g : Unit → Option (Unit ⊕ Unit))
      (h : Bool → Option Unit),
      (∀ a c, h a = some c → kleisliComp f (kleisliSumMap some h) a = g c) ∧
      elgotIter f ≠ kleisliComp h (elgotIter g) := by
  refine ⟨fun b => if b then some (Sum.inr false) else some (Sum.inl ()),
    fun _ => none, fun b => if b then some () else none, ?_, ?_⟩
  · intro a _ hac; cases a with | false => simp at hac | true => simp [kleisliComp_apply]
  · intro heq; have htrue := congrFun heq true
    have hlhs : elgotIter
        (fun b => if b then some (Sum.inr false) else some (Sum.inl ())) true = some () := by
      rw [elgotIter_of_inr (a' := false) rfl]; exact elgotIter_of_inl rfl
    have hrhs : kleisliComp (fun b => if b then some () else none)
        (elgotIter (fun _ : Unit => (none : Option (Unit ⊕ Unit)))) true = none := by
      simp [kleisliComp_apply]
    rw [hlhs, hrhs] at htrue; cases htrue

end PaperLib.Data.Option.OptionElgotTrace
