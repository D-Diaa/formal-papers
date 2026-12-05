module

public import Mathlib.ModelTheory.Syntax

/-!
# First-Order and Second-Order Logic with Simultaneous Least Fixed Points: Syntax

This module defines the syntax of second-order logic with simultaneous least fixed points
$\mathrm{SO}[\mathrm{LFP}^{\mathrm{SIM}}]$ (`PaperLib.Logic.SecondOrder.FixedPoint.SOLFPFormula`)
over an arbitrary single-sorted first-order language `L : FirstOrder.Language.{u, v}`, encompassing
classical first-order logic ($\mathrm{FO}$), second-order logic ($\mathrm{SO}$), and least
fixed-point logics ($\mathrm{FO}[\mathrm{LFP}]$ and $\mathrm{FO}[\mathrm{LFP}^{\mathrm{SIM}}]$) as
syntactic fragments.

## Main definitions

- `PaperLib.Logic.SecondOrder.FixedPoint.PredSig`,
  `PaperLib.Logic.SecondOrder.FixedPoint.EmptyPred`,
  `PaperLib.Logic.SecondOrder.FixedPoint.FinPred`,
  `PaperLib.Logic.SecondOrder.FixedPoint.SimPred`,
  `PaperLib.Logic.SecondOrder.FixedPoint.OptionPred`,
  `PaperLib.Logic.SecondOrder.FixedPoint.PredHom`: arity-indexed predicate-variable signatures,
  finite and simultaneous extensions, and signature morphisms.
- `PaperLib.Logic.SecondOrder.FixedPoint.SOLFPFormula`: inductive syntax of
  $\mathrm{SO}[\mathrm{LFP}^{\mathrm{SIM}}]$ formulas over `L` with free individual variables
  `α`, predicate variables `P : PredSig`, and `n` de Bruijn bound individual variables (`Fin n`).
- Derived connectives and quantifiers (`neg`, `top`, `and`, `or`, `iff`, `ex`, `exPred`,
  `conjList`, `disjList`, `alls`, `exs`, `exsPred`, `allsPred`), embeddings from and into
  `L.BoundedFormula` (`ofBoundedFormula`, `toBoundedFormula`), individual and predicate
  substitutions (`relabel`, `castLE`, `substBound`, `mapPred`, `substPredHom`, `substPred`), and
  syntactic dualization (`dualPred`).
- Syntactic fragment predicates (`IsQF`, `IsPrenexExistential`, `IsFO`, `IsPureFO`, `IsSO`,
  `IsUnaryLFP`, `IsLFP`), free-variable predicates (`Term.NoFreeVars`, `SOLFPFormula.NoFreeVars`),
  and polarity / well-formedness predicates (`OccursPos`, `OccursNeg`, `IsWellFormed`).

## Main results

- `PaperLib.Logic.SecondOrder.FixedPoint.SOLFPFormula.occursPos_dualPred_iff`: syntactic
  dualization swaps positive and negative predicate-variable occurrences.
- `PaperLib.Logic.SecondOrder.FixedPoint.SOLFPFormula.isWellFormed_mapPred`,
  `PaperLib.Logic.SecondOrder.FixedPoint.SOLFPFormula.isWellFormed_substBound`,
  `PaperLib.Logic.SecondOrder.FixedPoint.SOLFPFormula.isWellFormed_substPred_of_isSO`:
  preservation of positivity well-formedness under predicate renaming, bound-variable substitution,
  and simultaneous predicate substitution.
- `PaperLib.Logic.SecondOrder.FixedPoint.SOLFPFormula.noFreeVars_substBound`,
  `PaperLib.Logic.SecondOrder.FixedPoint.SOLFPFormula.noFreeVars_substPred`: closure of
  free-variable-free formulas under individual and predicate substitutions.

## References

- Y. N. Moschovakis, *Elementary Induction on Abstract Structures*, Studies in Logic and the
  Foundations of Mathematics, North-Holland, 1974. DOI: `10.1016/s0049-237x(08)x7092-2`.
- Y. Gurevich and S. Shelah, *Fixed-point extensions of first-order logic*, Annals of Pure and
  Applied Logic, 32 (1986), 265–280. DOI: `10.1016/0168-0072(86)90055-2`.
- E. Grädel and I. Walukiewicz, *Guarded fixed point logic*, Proceedings of the 14th Annual IEEE
  Symposium on Logic in Computer Science (LICS 1999), 45–54. DOI: `10.1109/lics.1999.782585`.
- L. Libkin, *Elements of Finite Model Theory*, Texts in Theoretical Computer Science, Springer,
  2004. DOI: `10.1007/978-3-662-07003-1`.
-/

public section

universe u v w z

namespace PaperLib.Logic.SecondOrder.FixedPoint

open FirstOrder FirstOrder.Language

/-! ### 1. Arity-Indexed Predicate Signatures and Morphisms -/

/-- An arity-indexed family of predicate variable symbols. -/
abbrev PredSig : Type 1 := ℕ → Type

/-- The empty predicate-variable signature. -/
@[expose] def EmptyPred : PredSig := fun _ ↦ Empty

/-- Predicate-variable signature with `n` predicate variables of arities `ks : Fin n → ℕ`. -/
@[expose] def FinPred {n : ℕ} (ks : Fin n → ℕ) : PredSig :=
  fun k ↦ { j : Fin n // ks j = k }

/-- Extension of a predicate-variable signature `P` by `m` fresh predicate variables of arities
`ks : Fin m → ℕ`. -/
@[expose] def SimPred (P : PredSig) {m : ℕ} (ks : Fin m → ℕ) : PredSig :=
  fun k ↦ P k ⊕ { j : Fin m // ks j = k }

/-- Extension of a predicate-variable signature `P` by a single fresh `k`-ary predicate
variable. -/
abbrev OptionPred (P : PredSig) (k : ℕ) : PredSig :=
  SimPred P ![k]

/-- The `i`-th fresh predicate variable in `SimPred P ks`. -/
@[expose] def simVar {P : PredSig} {m : ℕ} {ks : Fin m → ℕ} (i : Fin m) :
    SimPred P ks (ks i) :=
  Sum.inr ⟨i, rfl⟩

/-- The unique fresh `k`-ary predicate variable in `OptionPred P k`. -/
@[expose] def optionVar {P : PredSig} (k : ℕ) : OptionPred P k k :=
  simVar (P := P) (ks := ![k]) 0

/-- An arity-preserving morphism between predicate-variable signatures. -/
abbrev PredHom (P Q : PredSig) : Type :=
  ∀ {k : ℕ}, P k → Q k

namespace PredHom

/-- Identity predicate-signature morphism. -/
@[expose] def id (P : PredSig) : PredHom P P := fun p ↦ p

/-- Composition of predicate-signature morphisms. -/
@[expose] def comp {P Q R : PredSig} (g : PredHom Q R) (f : PredHom P Q) : PredHom P R :=
  fun p ↦ g (f p)

/-- Canonical inclusion of `EmptyPred` into any predicate-variable signature. -/
@[expose] def ofEmpty (P : PredSig) : PredHom EmptyPred P :=
  fun p ↦ Empty.elim p

/-- Canonical inclusion of `P` into `SimPred P ks`. -/
@[expose] def inl (P : PredSig) {m : ℕ} (ks : Fin m → ℕ) : PredHom P (SimPred P ks) :=
  fun p ↦ Sum.inl p

/-- Elimination of `SimPred P ks` when `m = 0`. -/
@[expose] def simZeroElim (P : PredSig) (ks : Fin 0 → ℕ) : PredHom (SimPred P ks) P
  | _, Sum.inl p => p
  | _, Sum.inr ⟨j, _⟩ => Fin.elim0 j

/-- Splitting `SimPred P ks` for `ks : Fin (m + 1) → ℕ` into an `OptionPred` over
`SimPred P (Fin.tail ks)`. -/
@[expose] def simSuccSplit (P : PredSig) {m : ℕ} (ks : Fin (m + 1) → ℕ) :
    PredHom (SimPred P ks) (OptionPred (SimPred P (Fin.tail ks)) (ks 0))
  | _, Sum.inl p => Sum.inl (Sum.inl p)
  | _, Sum.inr ⟨⟨0, _⟩, h⟩ => Sum.inr ⟨0, h⟩
  | _, Sum.inr ⟨⟨j + 1, hj⟩, h⟩ =>
    Sum.inl (Sum.inr ⟨⟨j, Nat.succ_lt_succ_iff.mp hj⟩, h⟩)

/-- Canonical isomorphism between `FinPred ks` and `SimPred EmptyPred ks`. -/
@[expose] def finToSimEmpty {n : ℕ} (ks : Fin n → ℕ) :
    PredHom (FinPred ks) (SimPred EmptyPred ks) :=
  fun j ↦ Sum.inr j

/-- Canonical inverse isomorphism between `SimPred EmptyPred ks` and `FinPred ks`. -/
@[expose] def simEmptyToFin {n : ℕ} (ks : Fin n → ℕ) :
    PredHom (SimPred EmptyPred ks) (FinPred ks)
  | _, Sum.inl e => Empty.elim e
  | _, Sum.inr j => j

/-- Functorial extension of a predicate-signature morphism across `SimPred`. -/
@[expose] def simMap {P Q : PredSig} (f : PredHom P Q) {m : ℕ} (ks : Fin m → ℕ) :
    PredHom (SimPred P ks) (SimPred Q ks)
  | _, Sum.inl p => Sum.inl (f p)
  | _, Sum.inr j => Sum.inr j

end PredHom

/-! ### 2. Syntax of Second-Order Simultaneous Least Fixed-Point Logic -/

/-- Formulas of second-order logic with simultaneous least fixed points
$\mathrm{SO}[\mathrm{LFP}^{\mathrm{SIM}}]$ over a first-order language `L`, free individual
variables `α`, predicate-variable signature `P`, and `n` bound individual variables. -/
inductive SOLFPFormula (L : Language.{u, v}) (α : Type w) :
    PredSig → ℕ → Type (max 1 u v w)
  | falsum {P : PredSig} {n : ℕ} : SOLFPFormula L α P n
  | equal {P : PredSig} {n : ℕ}
      (t₁ t₂ : L.Term (α ⊕ Fin n)) : SOLFPFormula L α P n
  | rel {P : PredSig} {n k : ℕ}
      (R : L.Relations k) (ts : Fin k → L.Term (α ⊕ Fin n)) : SOLFPFormula L α P n
  | predVar {P : PredSig} {n k : ℕ}
      (X : P k) (ts : Fin k → L.Term (α ⊕ Fin n)) : SOLFPFormula L α P n
  | imp {P : PredSig} {n : ℕ}
      (φ₁ φ₂ : SOLFPFormula L α P n) : SOLFPFormula L α P n
  | all {P : PredSig} {n : ℕ}
      (φ : SOLFPFormula L α P (n + 1)) : SOLFPFormula L α P n
  | allPred {P : PredSig} {n : ℕ}
      (k : ℕ) (φ : SOLFPFormula L α (OptionPred P k) n) : SOLFPFormula L α P n
  | lfp {P : PredSig} {n m : ℕ} (ks : Fin m → ℕ) (i : Fin m)
      (Φ : ∀ j : Fin m, SOLFPFormula L α (SimPred P ks) (ks j))
      (ts : Fin (ks i) → L.Term (α ⊕ Fin n)) : SOLFPFormula L α P n

namespace SOLFPFormula

variable {L : Language.{u, v}} {P Q R : PredSig} {α β γ : Type w} {n : ℕ}

/-- Negation `∼φ` defined as `φ ⟹ ⊥`. -/
@[expose] def neg (φ : SOLFPFormula L α P n) : SOLFPFormula L α P n :=
  φ.imp .falsum

/-- Truth `⊤` defined as `∼⊥`. -/
@[expose] def top : SOLFPFormula L α P n :=
  (.falsum : SOLFPFormula L α P n).neg

/-- Conjunction `φ₁ ⊓ φ₂` defined as `∼(φ₁ ⟹ ∼φ₂)`. -/
@[expose] def and (φ₁ φ₂ : SOLFPFormula L α P n) : SOLFPFormula L α P n :=
  (φ₁.imp φ₂.neg).neg

/-- Disjunction `φ₁ ⊔ φ₂` defined as `∼φ₁ ⟹ φ₂`. -/
@[expose] def or (φ₁ φ₂ : SOLFPFormula L α P n) : SOLFPFormula L α P n :=
  φ₁.neg.imp φ₂

/-- Biconditional `φ₁ ⇔ φ₂` defined as `(φ₁ ⟹ φ₂) ⊓ (φ₂ ⟹ φ₁)`. -/
@[expose] def iff (φ₁ φ₂ : SOLFPFormula L α P n) : SOLFPFormula L α P n :=
  (φ₁.imp φ₂).and (φ₂.imp φ₁)

/-- Existential first-order quantification `∃' φ` defined as `∼∀' ∼φ`. -/
@[expose] def ex (φ : SOLFPFormula L α P (n + 1)) : SOLFPFormula L α P n :=
  φ.neg.all.neg

/-- Existential second-order quantification `∃ᴾ k φ` defined as `∼∀ᴾ k ∼φ`. -/
@[expose] def exPred (k : ℕ) (φ : SOLFPFormula L α (OptionPred P k) n) : SOLFPFormula L α P n :=
  (SOLFPFormula.allPred k φ.neg).neg

/-- Finite conjunction of a list of formulas. -/
@[expose] def conjList : List (SOLFPFormula L α P n) → SOLFPFormula L α P n
  | [] => top
  | φ :: φs => φ.and (conjList φs)

/-- Finite disjunction of a list of formulas. -/
@[expose] def disjList : List (SOLFPFormula L α P n) → SOLFPFormula L α P n
  | [] => .falsum
  | φ :: φs => φ.or (disjList φs)

/-- Block of `k` universal first-order quantifiers closing bound variables `Fin (n + k)` down to
`Fin n`. -/
@[expose] def alls : ∀ {n : ℕ} (k : ℕ), SOLFPFormula L α P (n + k) → SOLFPFormula L α P n
  | _, 0, φ => φ
  | _, k + 1, φ => alls k φ.all

/-- Block of `k` existential first-order quantifiers closing bound variables `Fin (n + k)` down to
`Fin n`. -/
@[expose] def exs : ∀ {n : ℕ} (k : ℕ), SOLFPFormula L α P (n + k) → SOLFPFormula L α P n
  | _, 0, φ => φ
  | _, k + 1, φ => exs k φ.ex

/-- Rename predicate variables along a predicate-signature morphism `f : PredHom P Q`. -/
@[expose] def mapPred {P Q : PredSig} (f : PredHom P Q) :
    ∀ {n : ℕ}, SOLFPFormula L α P n → SOLFPFormula L α Q n
  | _, .falsum => .falsum
  | _, .equal t₁ t₂ => .equal t₁ t₂
  | _, .rel r ts => .rel r ts
  | _, .predVar X ts => .predVar (f X) ts
  | _, .imp φ₁ φ₂ => .imp (φ₁.mapPred f) (φ₂.mapPred f)
  | _, .all φ => .all (φ.mapPred f)
  | _, .allPred k φ => .allPred k (φ.mapPred (PredHom.simMap f ![k]))
  | _, .lfp ks i Φ ts => .lfp ks i (fun j ↦ (Φ j).mapPred (PredHom.simMap f ks)) ts

/-- Block of `m` existential second-order quantifiers over arities `ks : Fin m → ℕ`. -/
@[expose] def exsPred : ∀ {m : ℕ} (ks : Fin m → ℕ) {P : PredSig},
    SOLFPFormula L α (SimPred P ks) n → SOLFPFormula L α P n
  | 0, ks, P, φ => φ.mapPred (PredHom.simZeroElim P ks)
  | _ + 1, ks, P, φ =>
    exsPred (Fin.tail ks) (exPred (ks 0) (φ.mapPred (PredHom.simSuccSplit P ks)))

/-- Block of `m` universal second-order quantifiers over arities `ks : Fin m → ℕ`. -/
@[expose] def allsPred : ∀ {m : ℕ} (ks : Fin m → ℕ) {P : PredSig},
    SOLFPFormula L α (SimPred P ks) n → SOLFPFormula L α P n
  | 0, ks, P, φ => φ.mapPred (PredHom.simZeroElim P ks)
  | _ + 1, ks, P, φ =>
    allsPred (Fin.tail ks) (.allPred (ks 0) (φ.mapPred (PredHom.simSuccSplit P ks)))

/-! ### 3. Relabeling, Bound-Variable Substitution, and Predicate Substitution -/

/-- Relabel free individual variables along `g : α → β`. -/
@[expose] def relabel (g : α → β) :
    ∀ {P : PredSig} {n : ℕ}, SOLFPFormula L α P n → SOLFPFormula L β P n
  | _, _, .falsum => .falsum
  | _, _, .equal t₁ t₂ => .equal (t₁.relabel (Sum.map g id)) (t₂.relabel (Sum.map g id))
  | _, _, .rel r ts => .rel r (fun i ↦ (ts i).relabel (Sum.map g id))
  | _, _, .predVar X ts => .predVar X (fun i ↦ (ts i).relabel (Sum.map g id))
  | _, _, .imp φ₁ φ₂ => .imp (φ₁.relabel g) (φ₂.relabel g)
  | _, _, .all φ => .all (φ.relabel g)
  | _, _, .allPred k φ => .allPred k (φ.relabel g)
  | _, _, .lfp ks i Φ ts =>
    .lfp ks i (fun j ↦ (Φ j).relabel g) (fun r ↦ (ts r).relabel (Sum.map g id))

/-- Simultaneous substitution of terms `σ : Fin n → L.Term (α ⊕ Fin m)` for all `n` bound
variables of a formula `SOLFPFormula L α P n`. -/
@[expose] def substBound :
    ∀ {P : PredSig} {n m : ℕ}, SOLFPFormula L α P n →
      (Fin n → L.Term (α ⊕ Fin m)) → SOLFPFormula L α P m
  | _, _, _, .falsum, _ => .falsum
  | _, _, _, .equal t₁ t₂, σ =>
    .equal (t₁.subst (Sum.elim (Language.Term.var ∘ Sum.inl) σ))
      (t₂.subst (Sum.elim (Language.Term.var ∘ Sum.inl) σ))
  | _, _, _, .rel r ts, σ =>
    .rel r (fun i ↦ (ts i).subst (Sum.elim (Language.Term.var ∘ Sum.inl) σ))
  | _, _, _, .predVar X ts, σ =>
    .predVar X (fun i ↦ (ts i).subst (Sum.elim (Language.Term.var ∘ Sum.inl) σ))
  | _, _, _, .imp φ₁ φ₂, σ => .imp (φ₁.substBound σ) (φ₂.substBound σ)
  | _, _, m, .all φ, σ =>
    .all (φ.substBound
      (Fin.snoc (fun i ↦ (σ i).relabel (Sum.map id Fin.castSucc))
        (Language.Term.var (Sum.inr (Fin.last m)))))
  | _, _, _, .allPred k φ, σ => .allPred k (φ.substBound σ)
  | _, _, _, .lfp ks i Φ ts, σ =>
    .lfp ks i Φ (fun r ↦ (ts r).subst (Sum.elim (Language.Term.var ∘ Sum.inl) σ))

/-- Cast the bound-variable index `m ≤ n` to `n` via capture-avoiding bound-variable
substitution. -/
@[expose] def castLE {P : PredSig} {m n : ℕ} (h : m ≤ n) (φ : SOLFPFormula L α P m) :
    SOLFPFormula L α P n :=
  φ.substBound (fun i ↦ Language.Term.var (Sum.inr (Fin.castLE h i)))

/-- Lift a general predicate substitution `σ : ∀ {k}, P k → SOLFPFormula L α Q k` across
`SimPred P ks → SimPred Q ks`. -/
@[expose] def liftPredSubst {P Q : PredSig} (σ : ∀ {k}, P k → SOLFPFormula L α Q k)
    {m : ℕ} (ks : Fin m → ℕ) : ∀ {k}, SimPred P ks k → SOLFPFormula L α (SimPred Q ks) k
  | _, Sum.inl p => (σ p).mapPred (PredHom.inl Q ks)
  | _, Sum.inr j => .predVar (Sum.inr j) (fun i ↦ Language.Term.var (Sum.inr i))

/-- Simultaneous structural substitution of predicate-variable definitions
`σ : ∀ {k}, P k → SOLFPFormula L α Q k` throughout `φ : SOLFPFormula L α P n`. -/
@[expose] def substPredHom :
    ∀ {P Q : PredSig} {n : ℕ},
      (∀ {k}, P k → SOLFPFormula L α Q k) → SOLFPFormula L α P n → SOLFPFormula L α Q n
  | _, _, _, _, .falsum => .falsum
  | _, _, _, _, .equal t₁ t₂ => .equal t₁ t₂
  | _, _, _, _, .rel r ts => .rel r ts
  | _, _, _, σ, .predVar X ts => (σ X).substBound ts
  | _, _, _, σ, .imp φ₁ φ₂ => .imp (substPredHom σ φ₁) (substPredHom σ φ₂)
  | _, _, _, σ, .all φ => .all (substPredHom σ φ)
  | _, _, _, σ, .allPred k φ => .allPred k (substPredHom (liftPredSubst σ ![k]) φ)
  | _, _, _, σ, .lfp ks i Φ ts =>
    .lfp ks i (fun j ↦ substPredHom (liftPredSubst σ ks) (Φ j)) ts

/-- Simultaneous substitution of formulas `χ : ∀ j : Fin m, SOLFPFormula L α P (ks j)` for the `m`
fresh predicate variables in `SOLFPFormula L α (SimPred P ks) n`. -/
@[expose] def substPred {P : PredSig} {m : ℕ} {ks : Fin m → ℕ}
    (φ : SOLFPFormula L α (SimPred P ks) n)
    (χ : ∀ j : Fin m, SOLFPFormula L α P (ks j)) : SOLFPFormula L α P n :=
  substPredHom (Q := P)
    (fun {_} x ↦ match x with
      | Sum.inl p => .predVar p (fun i ↦ Language.Term.var (Sum.inr i))
      | Sum.inr ⟨j, h⟩ => h ▸ χ j)
    φ

/-- Syntactic dualization `φᴰ` replacing every predicate-variable atom `X(t̄)` by `∼X(t̄)`. -/
@[expose] def dualPred : ∀ {P : PredSig} {n : ℕ}, SOLFPFormula L α P n → SOLFPFormula L α P n
  | _, _, .falsum => .falsum
  | _, _, .equal t₁ t₂ => .equal t₁ t₂
  | _, _, .rel r ts => .rel r ts
  | _, _, .predVar X ts => (SOLFPFormula.predVar X ts).neg
  | _, _, .imp φ₁ φ₂ => .imp φ₁.dualPred φ₂.dualPred
  | _, _, .all φ => .all φ.dualPred
  | _, _, .allPred k φ => .allPred k φ.dualPred
  | _, _, .lfp ks i Φ ts => .lfp ks i (fun j ↦ (Φ j).dualPred) ts

/-! ### 4. Embeddings with Mathlib First-Order Formulas and Syntactic Fragments -/

/-- Canonical embedding of a Mathlib `L.BoundedFormula α n` into `SOLFPFormula L α P n`. -/
@[expose] def ofBoundedFormula : ∀ {n : ℕ}, L.BoundedFormula α n → SOLFPFormula L α P n
  | _, .falsum => .falsum
  | _, .equal t₁ t₂ => .equal t₁ t₂
  | _, .rel r ts => .rel r ts
  | _, .imp φ₁ φ₂ => .imp (ofBoundedFormula φ₁) (ofBoundedFormula φ₂)
  | _, .all φ => .all (ofBoundedFormula φ)

/-- Quantifier-free formulas (no first-order or second-order quantifiers and no `lfp`). -/
@[expose] def IsQF : ∀ {P : PredSig} {n : ℕ}, SOLFPFormula L α P n → Prop
  | _, _, .falsum => True
  | _, _, .equal _ _ => True
  | _, _, .rel _ _ => True
  | _, _, .predVar _ _ => True
  | _, _, .imp φ₁ φ₂ => φ₁.IsQF ∧ φ₂.IsQF
  | _, _, .all _ => False
  | _, _, .allPred _ _ => False
  | _, _, .lfp _ _ _ _ => False

/-- First-order formulas (containing no second-order quantifiers and no `lfp` operators, though
possibly containing free predicate variables from `P`). -/
@[expose] def IsFO : ∀ {P : PredSig} {n : ℕ}, SOLFPFormula L α P n → Prop
  | _, _, .falsum => True
  | _, _, .equal _ _ => True
  | _, _, .rel _ _ => True
  | _, _, .predVar _ _ => True
  | _, _, .imp φ₁ φ₂ => φ₁.IsFO ∧ φ₂.IsFO
  | _, _, .all φ => φ.IsFO
  | _, _, .allPred _ _ => False
  | _, _, .lfp _ _ _ _ => False

/-- Pure first-order formulas containing neither predicate variables nor higher-order / `lfp`
constructs. -/
@[expose] def IsPureFO : ∀ {P : PredSig} {n : ℕ}, SOLFPFormula L α P n → Prop
  | _, _, .falsum => True
  | _, _, .equal _ _ => True
  | _, _, .rel _ _ => True
  | _, _, .predVar _ _ => False
  | _, _, .imp φ₁ φ₂ => φ₁.IsPureFO ∧ φ₂.IsPureFO
  | _, _, .all φ => φ.IsPureFO
  | _, _, .allPred _ _ => False
  | _, _, .lfp _ _ _ _ => False

/-- Second-order formulas (containing no `lfp` operators). -/
@[expose] def IsSO : ∀ {P : PredSig} {n : ℕ}, SOLFPFormula L α P n → Prop
  | _, _, .falsum => True
  | _, _, .equal _ _ => True
  | _, _, .rel _ _ => True
  | _, _, .predVar _ _ => True
  | _, _, .imp φ₁ φ₂ => φ₁.IsSO ∧ φ₂.IsSO
  | _, _, .all φ => φ.IsSO
  | _, _, .allPred _ φ => φ.IsSO
  | _, _, .lfp _ _ _ _ => False

/-- First-order simultaneous least fixed-point ($\mathrm{FO}[\mathrm{LFP}^{\mathrm{SIM}}]$)
formulas: no second-order quantifiers and first-order fixed-point bodies. -/
@[expose] def IsLFP : ∀ {P : PredSig} {n : ℕ}, SOLFPFormula L α P n → Prop
  | _, _, .falsum => True
  | _, _, .equal _ _ => True
  | _, _, .rel _ _ => True
  | _, _, .predVar _ _ => True
  | _, _, .imp φ₁ φ₂ => φ₁.IsLFP ∧ φ₂.IsLFP
  | _, _, .all φ => φ.IsLFP
  | _, _, .allPred _ _ => False
  | _, _, .lfp _ _ Φ _ => ∀ j, (Φ j).IsFO

/-- Ordinary (non-simultaneous) $\mathrm{FO}[\mathrm{LFP}]$ formulas where every `lfp` operator
binds a single predicate variable (`m = 1`). -/
@[expose] def IsUnaryLFP : ∀ {P : PredSig} {n : ℕ}, SOLFPFormula L α P n → Prop
  | _, _, .falsum => True
  | _, _, .equal _ _ => True
  | _, _, .rel _ _ => True
  | _, _, .predVar _ _ => True
  | _, _, .imp φ₁ φ₂ => φ₁.IsUnaryLFP ∧ φ₂.IsUnaryLFP
  | _, _, .all φ => φ.IsUnaryLFP
  | _, _, .allPred _ _ => False
  | _, _, .lfp (m := m) _ _ Φ _ => m = 1 ∧ ∀ j, (Φ j).IsFO

/-- Prenex existential first-order formulas (`∃' ... ∃' ψ` with `ψ` quantifier-free). -/
@[expose] def IsPrenexExistential (φ : SOLFPFormula L α P n) : Prop :=
  ∃ (k : ℕ) (ψ : SOLFPFormula L α P (n + k)), ψ.IsQF ∧ φ = exs k ψ

/-- Retract a pure first-order formula `IsPureFO` back to Mathlib's `L.BoundedFormula α n`. -/
@[expose] def toBoundedFormula :
    ∀ {P : PredSig} {n : ℕ} (φ : SOLFPFormula L α P n), φ.IsPureFO → L.BoundedFormula α n
  | _, _, .falsum, _ => .falsum
  | _, _, .equal t₁ t₂, _ => .equal t₁ t₂
  | _, _, .rel r ts, _ => .rel r ts
  | _, _, .imp φ₁ φ₂, h => (φ₁.toBoundedFormula h.1).imp (φ₂.toBoundedFormula h.2)
  | _, _, .all φ, h => (φ.toBoundedFormula h).all

/-! ### 5. Syntactic Polarity and Well-Formedness -/

/-- Lift a predicate-variable subset `S` on `P` to `SimPred P ks` (false on freshly bound
fixed-point variables). -/
@[expose] def liftPredSetSim {P : PredSig} (S : ∀ {k}, P k → Prop) {m : ℕ} (ks : Fin m → ℕ) :
    ∀ {k}, SimPred P ks k → Prop
  | _, Sum.inl p => S p
  | _, Sum.inr _ => False

/-- Predicate subset selecting only the freshly bound fixed-point variables `Sum.inr _` in
`SimPred P ks`. -/
@[expose] def simBoundSet (P : PredSig) {m : ℕ} (ks : Fin m → ℕ) : ∀ {k}, SimPred P ks k → Prop
  | _, Sum.inl _ => False
  | _, Sum.inr _ => True

mutual
  /-- Predicate variables in `S` occur only positively in `φ`. -/
  @[expose] def OccursPos : ∀ {P : PredSig}, (∀ {k}, P k → Prop) →
      ∀ {n : ℕ}, SOLFPFormula L α P n → Prop
    | _, _, _, .falsum => True
    | _, _, _, .equal _ _ => True
    | _, _, _, .rel _ _ => True
    | _, _, _, .predVar _ _ => True
    | _, S, _, .imp φ₁ φ₂ => OccursNeg S φ₁ ∧ OccursPos S φ₂
    | _, S, _, .all φ => OccursPos S φ
    | _, S, _, .allPred k φ => OccursPos (liftPredSetSim S ![k]) φ
    | _, S, _, .lfp ks _ Φ _ => ∀ j, OccursPos (liftPredSetSim S ks) (Φ j)

  /-- Predicate variables in `S` occur only negatively in `φ`. -/
  @[expose] def OccursNeg : ∀ {P : PredSig}, (∀ {k}, P k → Prop) →
      ∀ {n : ℕ}, SOLFPFormula L α P n → Prop
    | _, _, _, .falsum => True
    | _, _, _, .equal _ _ => True
    | _, _, _, .rel _ _ => True
    | _, S, _, .predVar X _ => ¬ S X
    | _, S, _, .imp φ₁ φ₂ => OccursPos S φ₁ ∧ OccursNeg S φ₂
    | _, S, _, .all φ => OccursNeg S φ
    | _, S, _, .allPred k φ => OccursNeg (liftPredSetSim S ![k]) φ
    | _, S, _, .lfp ks _ Φ _ => ∀ j, OccursNeg (liftPredSetSim S ks) (Φ j)
end

/-- Well-formedness of an $\mathrm{SO}[\mathrm{LFP}^{\mathrm{SIM}}]$ formula: every `lfp` subformula
has first-order bodies in which all bound fixed-point predicate variables occur only positively. -/
@[expose] def IsWellFormed : ∀ {P : PredSig} {n : ℕ}, SOLFPFormula L α P n → Prop
  | _, _, .falsum => True
  | _, _, .equal _ _ => True
  | _, _, .rel _ _ => True
  | _, _, .predVar _ _ => True
  | _, _, .imp φ₁ φ₂ => φ₁.IsWellFormed ∧ φ₂.IsWellFormed
  | _, _, .all φ => φ.IsWellFormed
  | _, _, .allPred _ φ => φ.IsWellFormed
  | P, _, .lfp ks _ Φ _ =>
    (∀ j, (Φ j).IsFO) ∧ (∀ j, OccursPos (simBoundSet P ks) (Φ j))

/-! ### 6. Syntactic Identities and Closure Lemmas -/

@[grind =]
theorem neg_def (φ : SOLFPFormula L α P n) : φ.neg = φ.imp .falsum := rfl

@[grind =]
theorem top_def : (top : SOLFPFormula L α P n) = (.falsum : SOLFPFormula L α P n).neg := rfl

@[grind =]
theorem and_def (φ₁ φ₂ : SOLFPFormula L α P n) : φ₁.and φ₂ = (φ₁.imp φ₂.neg).neg := rfl

@[grind =]
theorem or_def (φ₁ φ₂ : SOLFPFormula L α P n) : φ₁.or φ₂ = φ₁.neg.imp φ₂ := rfl

@[grind =]
theorem iff_def (φ₁ φ₂ : SOLFPFormula L α P n) :
    φ₁.iff φ₂ = (φ₁.imp φ₂).and (φ₂.imp φ₁) := rfl

@[grind =]
theorem ex_def (φ : SOLFPFormula L α P (n + 1)) : φ.ex = φ.neg.all.neg := rfl

@[grind =]
theorem exPred_def (k : ℕ) (φ : SOLFPFormula L α (OptionPred P k) n) :
    exPred k φ = (SOLFPFormula.allPred k φ.neg).neg := rfl

@[simp]
theorem isFO_ofBoundedFormula :
    ∀ {n : ℕ} (φ : L.BoundedFormula α n), (ofBoundedFormula (P := P) φ).IsFO
  | _, .falsum => trivial
  | _, .equal _ _ => trivial
  | _, .rel _ _ => trivial
  | _, .imp φ₁ φ₂ => ⟨isFO_ofBoundedFormula φ₁, isFO_ofBoundedFormula φ₂⟩
  | _, .all φ => isFO_ofBoundedFormula φ

@[simp]
theorem isPureFO_ofBoundedFormula :
    ∀ {n : ℕ} (φ : L.BoundedFormula α n), (ofBoundedFormula (P := P) φ).IsPureFO
  | _, .falsum => trivial
  | _, .equal _ _ => trivial
  | _, .rel _ _ => trivial
  | _, .imp φ₁ φ₂ => ⟨isPureFO_ofBoundedFormula φ₁, isPureFO_ofBoundedFormula φ₂⟩
  | _, .all φ => isPureFO_ofBoundedFormula φ

theorem isFO_of_isQF : ∀ {P : PredSig} {n : ℕ} {φ : SOLFPFormula L α P n}, φ.IsQF → φ.IsFO
  | _, _, .falsum, _ => trivial
  | _, _, .equal _ _, _ => trivial
  | _, _, .rel _ _, _ => trivial
  | _, _, .predVar _ _, _ => trivial
  | _, _, .imp _ _, h => ⟨isFO_of_isQF h.1, isFO_of_isQF h.2⟩
  | _, _, .all _, h => False.elim h
  | _, _, .allPred _ _, h => False.elim h
  | _, _, .lfp _ _ _ _, h => False.elim h

theorem isLFP_of_isFO : ∀ {P : PredSig} {n : ℕ} (φ : SOLFPFormula L α P n), φ.IsFO → φ.IsLFP
  | _, _, .falsum, _ => trivial
  | _, _, .equal _ _, _ => trivial
  | _, _, .rel _ _, _ => trivial
  | _, _, .predVar _ _, _ => trivial
  | _, _, .imp φ₁ φ₂, h => ⟨isLFP_of_isFO φ₁ h.1, isLFP_of_isFO φ₂ h.2⟩
  | _, _, .all φ, h => isLFP_of_isFO φ h
  | _, _, .allPred _ _, h => False.elim h
  | _, _, .lfp _ _ _ _, h => False.elim h

theorem isSO_of_isFO : ∀ {P : PredSig} {n : ℕ} (φ : SOLFPFormula L α P n), φ.IsFO → φ.IsSO
  | _, _, .falsum, _ => trivial
  | _, _, .equal _ _, _ => trivial
  | _, _, .rel _ _, _ => trivial
  | _, _, .predVar _ _, _ => trivial
  | _, _, .imp φ₁ φ₂, h => ⟨isSO_of_isFO φ₁ h.1, isSO_of_isFO φ₂ h.2⟩
  | _, _, .all φ, h => isSO_of_isFO φ h
  | _, _, .allPred _ _, h => False.elim h
  | _, _, .lfp _ _ _ _, h => False.elim h

theorem isWellFormed_of_isSO :
    ∀ {P : PredSig} {n : ℕ} (φ : SOLFPFormula L α P n), φ.IsSO → φ.IsWellFormed
  | _, _, .falsum, _ => trivial
  | _, _, .equal _ _, _ => trivial
  | _, _, .rel _ _, _ => trivial
  | _, _, .predVar _ _, _ => trivial
  | _, _, .imp φ₁ φ₂, h => ⟨isWellFormed_of_isSO φ₁ h.1, isWellFormed_of_isSO φ₂ h.2⟩
  | _, _, .all φ, h => isWellFormed_of_isSO φ h
  | _, _, .allPred _ φ, h => isWellFormed_of_isSO φ h
  | _, _, .lfp _ _ _ _, h => False.elim h

theorem occursPos_dualPred_iff :
    ∀ {P : PredSig} (S : ∀ {k}, P k → Prop) {n : ℕ} (φ : SOLFPFormula L α P n),
      (OccursPos S φ.dualPred ↔ OccursNeg S φ) ∧
      (OccursNeg S φ.dualPred ↔ OccursPos S φ)
  | _, _, _, .falsum => ⟨Iff.rfl, Iff.rfl⟩
  | _, _, _, .equal _ _ => ⟨Iff.rfl, Iff.rfl⟩
  | _, _, _, .rel _ _ => ⟨Iff.rfl, Iff.rfl⟩
  | _, S, _, .predVar X _ => by
    simp only [dualPred, neg_def, OccursPos, OccursNeg]
    exact ⟨⟨fun h ↦ h.1, fun h ↦ ⟨h, trivial⟩⟩, ⟨fun _ ↦ trivial, fun h ↦ ⟨trivial, h⟩⟩⟩
  | _, S, _, .imp φ₁ φ₂ => by
    obtain ⟨ih₁p, ih₁n⟩ := occursPos_dualPred_iff S φ₁
    obtain ⟨ih₂p, ih₂n⟩ := occursPos_dualPred_iff S φ₂
    simp only [dualPred, OccursPos, OccursNeg]
    exact ⟨and_congr ih₁n ih₂p, and_congr ih₁p ih₂n⟩
  | _, S, _, .all φ => occursPos_dualPred_iff S φ
  | _, S, _, .allPred k φ => occursPos_dualPred_iff (liftPredSetSim S ![k]) φ
  | _, S, _, .lfp ks _ Φ _ => by
    simp only [dualPred, OccursPos, OccursNeg]
    exact ⟨forall_congr' fun j ↦ (occursPos_dualPred_iff (liftPredSetSim S ks) (Φ j)).1,
      forall_congr' fun j ↦ (occursPos_dualPred_iff (liftPredSetSim S ks) (Φ j)).2⟩

@[simp]
theorem occursPos_dualPred {P : PredSig} (S : ∀ {k}, P k → Prop) (φ : SOLFPFormula L α P n) :
    OccursPos S φ.dualPred ↔ OccursNeg S φ :=
  (occursPos_dualPred_iff S φ).1

@[simp]
theorem occursNeg_dualPred {P : PredSig} (S : ∀ {k}, P k → Prop) (φ : SOLFPFormula L α P n) :
    OccursNeg S φ.dualPred ↔ OccursPos S φ :=
  (occursPos_dualPred_iff S φ).2

@[simp]
theorem isFO_dualPred :
    ∀ {P : PredSig} {n : ℕ} (φ : SOLFPFormula L α P n), φ.dualPred.IsFO ↔ φ.IsFO
  | _, _, .falsum => Iff.rfl
  | _, _, .equal _ _ => Iff.rfl
  | _, _, .rel _ _ => Iff.rfl
  | _, _, .predVar _ _ => by simp [dualPred, neg, IsFO]
  | _, _, .imp φ₁ φ₂ => and_congr (isFO_dualPred φ₁) (isFO_dualPred φ₂)
  | _, _, .all φ => isFO_dualPred φ
  | _, _, .allPred _ _ => Iff.rfl
  | _, _, .lfp _ _ _ _ => Iff.rfl

@[simp]
theorem isSO_dualPred :
    ∀ {P : PredSig} {n : ℕ} (φ : SOLFPFormula L α P n), φ.dualPred.IsSO ↔ φ.IsSO
  | _, _, .falsum => Iff.rfl
  | _, _, .equal _ _ => Iff.rfl
  | _, _, .rel _ _ => Iff.rfl
  | _, _, .predVar _ _ => by simp [dualPred, neg, IsSO]
  | _, _, .imp φ₁ φ₂ => and_congr (isSO_dualPred φ₁) (isSO_dualPred φ₂)
  | _, _, .all φ => isSO_dualPred φ
  | _, _, .allPred _ φ => isSO_dualPred φ
  | _, _, .lfp _ _ _ _ => Iff.rfl

@[simp]
theorem isQF_substBound {P : PredSig} {n m : ℕ} (φ : SOLFPFormula L α P n)
    (σ : Fin n → L.Term (α ⊕ Fin m)) : (φ.substBound σ).IsQF ↔ φ.IsQF := by
  induction φ generalizing m with
  | falsum => rfl
  | equal => rfl
  | rel => rfl
  | predVar => rfl
  | imp _ _ ih₁ ih₂ => simp [substBound, IsQF, ih₁, ih₂]
  | all => simp [substBound, IsQF]
  | allPred => simp [substBound, IsQF]
  | lfp => simp [substBound, IsQF]

@[simp]
theorem isFO_substBound {P : PredSig} {n m : ℕ} (φ : SOLFPFormula L α P n)
    (σ : Fin n → L.Term (α ⊕ Fin m)) : (φ.substBound σ).IsFO ↔ φ.IsFO := by
  induction φ generalizing m with
  | falsum => rfl
  | equal => rfl
  | rel => rfl
  | predVar => rfl
  | imp _ _ ih₁ ih₂ => simp [substBound, IsFO, ih₁, ih₂]
  | all _ ih => exact ih _
  | allPred => simp [substBound, IsFO]
  | lfp => simp [substBound, IsFO]

@[simp]
theorem isFO_mapPred {P Q : PredSig} (f : PredHom P Q) :
    ∀ {n : ℕ} (φ : SOLFPFormula L α P n), (φ.mapPred f).IsFO ↔ φ.IsFO
  | _, .falsum => Iff.rfl
  | _, .equal _ _ => Iff.rfl
  | _, .rel _ _ => Iff.rfl
  | _, .predVar _ _ => Iff.rfl
  | _, .imp φ₁ φ₂ => and_congr (isFO_mapPred f φ₁) (isFO_mapPred f φ₂)
  | _, .all φ => isFO_mapPred f φ
  | _, .allPred _ _ => Iff.rfl
  | _, .lfp _ _ _ _ => Iff.rfl

@[simp]
theorem isQF_mapPred {P Q : PredSig} (f : PredHom P Q) :
    ∀ {n : ℕ} (φ : SOLFPFormula L α P n), (φ.mapPred f).IsQF ↔ φ.IsQF
  | _, .falsum => Iff.rfl
  | _, .equal _ _ => Iff.rfl
  | _, .rel _ _ => Iff.rfl
  | _, .predVar _ _ => Iff.rfl
  | _, .imp φ₁ φ₂ => and_congr (isQF_mapPred f φ₁) (isQF_mapPred f φ₂)
  | _, .all _ => Iff.rfl
  | _, .allPred _ _ => Iff.rfl
  | _, .lfp _ _ _ _ => Iff.rfl

@[simp]
theorem isSO_mapPred {P Q : PredSig} (f : PredHom P Q) :
    ∀ {n : ℕ} (φ : SOLFPFormula L α P n), (φ.mapPred f).IsSO ↔ φ.IsSO
  | _, .falsum => Iff.rfl
  | _, .equal _ _ => Iff.rfl
  | _, .rel _ _ => Iff.rfl
  | _, .predVar _ _ => Iff.rfl
  | _, .imp φ₁ φ₂ => and_congr (isSO_mapPred f φ₁) (isSO_mapPred f φ₂)
  | _, .all φ => isSO_mapPred f φ
  | _, .allPred k φ => isSO_mapPred (PredHom.simMap f ![k]) φ
  | _, .lfp _ _ _ _ => Iff.rfl

theorem isFO_substPredHom :
    ∀ {P Q : PredSig} {n : ℕ} (σ : ∀ {k}, P k → SOLFPFormula L α Q k)
      (φ : SOLFPFormula L α P n),
      φ.IsFO → (∀ {k} (p : P k), (σ p).IsFO) → (substPredHom σ φ).IsFO
  | _, _, _, _, .falsum, _, _ => trivial
  | _, _, _, _, .equal _ _, _, _ => trivial
  | _, _, _, _, .rel _ _, _, _ => trivial
  | _, _, _, σ, .predVar X ts, _, hσ => (isFO_substBound (σ X) ts).mpr (hσ X)
  | _, _, _, σ, .imp φ₁ φ₂, hφ, hσ =>
    ⟨isFO_substPredHom σ φ₁ hφ.1 hσ, isFO_substPredHom σ φ₂ hφ.2 hσ⟩
  | _, _, _, σ, .all φ, hφ, hσ => isFO_substPredHom σ φ hφ hσ
  | _, _, _, _, .allPred _ _, hφ, _ => False.elim hφ
  | _, _, _, _, .lfp _ _ _ _, hφ, _ => False.elim hφ

theorem isQF_substPredHom :
    ∀ {P Q : PredSig} {n : ℕ} (σ : ∀ {k}, P k → SOLFPFormula L α Q k)
      (φ : SOLFPFormula L α P n),
      φ.IsQF → (∀ {k} (p : P k), (σ p).IsQF) → (substPredHom σ φ).IsQF
  | _, _, _, _, .falsum, _, _ => trivial
  | _, _, _, _, .equal _ _, _, _ => trivial
  | _, _, _, _, .rel _ _, _, _ => trivial
  | _, _, _, σ, .predVar X ts, _, hσ => (isQF_substBound (σ X) ts).mpr (hσ X)
  | _, _, _, σ, .imp φ₁ φ₂, hφ, hσ =>
    ⟨isQF_substPredHom σ φ₁ hφ.1 hσ, isQF_substPredHom σ φ₂ hφ.2 hσ⟩
  | _, _, _, _, .all _, hφ, _ => False.elim hφ
  | _, _, _, _, .allPred _ _, hφ, _ => False.elim hφ
  | _, _, _, _, .lfp _ _ _ _, hφ, _ => False.elim hφ

theorem isFO_substPred {P : PredSig} {m : ℕ} {ks : Fin m → ℕ}
    (φ : SOLFPFormula L α (SimPred P ks) n)
    (χ : ∀ j : Fin m, SOLFPFormula L α P (ks j))
    (hφ : φ.IsFO) (hχ : ∀ j, (χ j).IsFO) : (φ.substPred χ).IsFO := by
  refine isFO_substPredHom
    (fun {_} x ↦ match x with
      | Sum.inl p => .predVar p (fun i ↦ Language.Term.var (Sum.inr i))
      | Sum.inr ⟨j, h⟩ => h ▸ χ j)
    φ hφ fun {_} x ↦ ?_
  rcases x with _ | ⟨j, h⟩
  · trivial
  · subst h
    exact hχ j

theorem isQF_substPred {P : PredSig} {m : ℕ} {ks : Fin m → ℕ}
    (φ : SOLFPFormula L α (SimPred P ks) n)
    (χ : ∀ j : Fin m, SOLFPFormula L α P (ks j))
    (hφ : φ.IsQF) (hχ : ∀ j, (χ j).IsQF) : (φ.substPred χ).IsQF := by
  refine isQF_substPredHom
    (fun {_} x ↦ match x with
      | Sum.inl p => .predVar p (fun i ↦ Language.Term.var (Sum.inr i))
      | Sum.inr ⟨j, h⟩ => h ▸ χ j)
    φ hφ fun {_} x ↦ ?_
  rcases x with _ | ⟨j, h⟩
  · trivial
  · subst h
    exact hχ j

@[simp]
theorem conjList_nil : (conjList ([] : List (SOLFPFormula L α P n))) = top := rfl

@[simp]
theorem conjList_cons (φ : SOLFPFormula L α P n) (φs : List (SOLFPFormula L α P n)) :
    conjList (φ :: φs) = φ.and (conjList φs) := rfl

@[simp]
theorem disjList_nil : (disjList ([] : List (SOLFPFormula L α P n))) = .falsum := rfl

@[simp]
theorem disjList_cons (φ : SOLFPFormula L α P n) (φs : List (SOLFPFormula L α P n)) :
    disjList (φ :: φs) = φ.or (disjList φs) := rfl

@[simp]
theorem alls_zero (φ : SOLFPFormula L α P n) : alls 0 φ = φ := rfl

@[simp]
theorem alls_succ (k : ℕ) (φ : SOLFPFormula L α P (n + k + 1)) :
    alls (k + 1) φ = alls k φ.all := rfl

@[simp]
theorem exs_zero (φ : SOLFPFormula L α P n) : exs 0 φ = φ := rfl

@[simp]
theorem exs_succ (k : ℕ) (φ : SOLFPFormula L α P (n + k + 1)) :
    exs (k + 1) φ = exs k φ.ex := rfl

@[simp]
theorem substBound_falsum {k : ℕ} (σ : Fin n → L.Term (α ⊕ Fin k)) :
    (.falsum : SOLFPFormula L α P n).substBound σ = .falsum := rfl

@[simp]
theorem substBound_equal {k : ℕ} (t₁ t₂ : L.Term (α ⊕ Fin n))
    (σ : Fin n → L.Term (α ⊕ Fin k)) :
    (SOLFPFormula.equal (P := P) t₁ t₂).substBound σ =
      SOLFPFormula.equal (t₁.subst (Sum.elim (Language.Term.var ∘ Sum.inl) σ))
        (t₂.subst (Sum.elim (Language.Term.var ∘ Sum.inl) σ)) := rfl

@[simp]
theorem substBound_rel {k l : ℕ} (r : L.Relations l) (ts : Fin l → L.Term (α ⊕ Fin n))
    (σ : Fin n → L.Term (α ⊕ Fin k)) :
    (SOLFPFormula.rel (P := P) r ts).substBound σ =
      SOLFPFormula.rel r (fun i ↦ (ts i).subst (Sum.elim (Language.Term.var ∘ Sum.inl) σ)) := rfl

@[simp]
theorem substBound_predVar {k l : ℕ} (X : P l) (ts : Fin l → L.Term (α ⊕ Fin n))
    (σ : Fin n → L.Term (α ⊕ Fin k)) :
    (SOLFPFormula.predVar X ts).substBound σ =
      SOLFPFormula.predVar X
        (fun i ↦ (ts i).subst (Sum.elim (Language.Term.var ∘ Sum.inl) σ)) := rfl

@[simp]
theorem substBound_imp {k : ℕ} (φ₁ φ₂ : SOLFPFormula L α P n)
    (σ : Fin n → L.Term (α ⊕ Fin k)) :
    (φ₁.imp φ₂).substBound σ = (φ₁.substBound σ).imp (φ₂.substBound σ) := rfl

@[simp]
theorem substBound_neg {k : ℕ} (φ : SOLFPFormula L α P n) (σ : Fin n → L.Term (α ⊕ Fin k)) :
    φ.neg.substBound σ = (φ.substBound σ).neg := rfl

@[simp]
theorem substBound_and {k : ℕ} (φ₁ φ₂ : SOLFPFormula L α P n)
    (σ : Fin n → L.Term (α ⊕ Fin k)) :
    (φ₁.and φ₂).substBound σ = (φ₁.substBound σ).and (φ₂.substBound σ) := rfl

@[simp]
theorem substBound_or {k : ℕ} (φ₁ φ₂ : SOLFPFormula L α P n)
    (σ : Fin n → L.Term (α ⊕ Fin k)) :
    (φ₁.or φ₂).substBound σ = (φ₁.substBound σ).or (φ₂.substBound σ) := rfl

@[simp] theorem substPredHom_falsum (σ : ∀ {k}, P k → SOLFPFormula L α Q k) :
    substPredHom σ (.falsum : SOLFPFormula L α P n) = .falsum := rfl

@[simp] theorem substPredHom_equal (σ : ∀ {k}, P k → SOLFPFormula L α Q k)
    (t₁ t₂ : L.Term (α ⊕ Fin n)) :
    substPredHom σ (SOLFPFormula.equal (P := P) t₁ t₂) = SOLFPFormula.equal t₁ t₂ := rfl

@[simp] theorem substPredHom_rel (σ : ∀ {k}, P k → SOLFPFormula L α Q k) {l : ℕ}
    (r : L.Relations l) (ts : Fin l → L.Term (α ⊕ Fin n)) :
    substPredHom σ (SOLFPFormula.rel (P := P) r ts) = SOLFPFormula.rel r ts := rfl

@[simp] theorem substPredHom_predVar (σ : ∀ {k}, P k → SOLFPFormula L α Q k) {l : ℕ}
    (X : P l) (ts : Fin l → L.Term (α ⊕ Fin n)) :
    substPredHom σ (SOLFPFormula.predVar X ts) = (σ X).substBound ts := rfl

@[simp] theorem substPredHom_imp (σ : ∀ {k}, P k → SOLFPFormula L α Q k)
    (φ₁ φ₂ : SOLFPFormula L α P n) :
    substPredHom σ (φ₁.imp φ₂) = (substPredHom σ φ₁).imp (substPredHom σ φ₂) := rfl

@[simp] theorem substPredHom_neg (σ : ∀ {k}, P k → SOLFPFormula L α Q k)
    (φ : SOLFPFormula L α P n) :
    substPredHom σ φ.neg = (substPredHom σ φ).neg := rfl

@[simp] theorem substPredHom_and (σ : ∀ {k}, P k → SOLFPFormula L α Q k)
    (φ₁ φ₂ : SOLFPFormula L α P n) :
    substPredHom σ (φ₁.and φ₂) = (substPredHom σ φ₁).and (substPredHom σ φ₂) := rfl

@[simp] theorem substPredHom_or (σ : ∀ {k}, P k → SOLFPFormula L α Q k)
    (φ₁ φ₂ : SOLFPFormula L α P n) :
    substPredHom σ (φ₁.or φ₂) = (substPredHom σ φ₁).or (substPredHom σ φ₂) := rfl

@[simp] theorem substPredHom_all (σ : ∀ {k}, P k → SOLFPFormula L α Q k)
    (φ : SOLFPFormula L α P (n + 1)) :
    substPredHom σ φ.all = (substPredHom σ φ).all := rfl

@[simp] theorem substPred_simVar {m : ℕ} {ks : Fin m → ℕ} (j : Fin m)
    (ts : Fin (ks j) → L.Term (α ⊕ Fin n)) (χ : ∀ i : Fin m, SOLFPFormula L α P (ks i)) :
    (SOLFPFormula.predVar (simVar (P := P) j) ts).substPred χ = (χ j).substBound ts := rfl

@[simp] theorem substPred_inl {m : ℕ} {ks : Fin m → ℕ} {l : ℕ} (p : P l)
    (ts : Fin l → L.Term (α ⊕ Fin n)) (χ : ∀ i : Fin m, SOLFPFormula L α P (ks i)) :
    (SOLFPFormula.predVar (Sum.inl p : SimPred P ks l) ts).substPred χ =
      SOLFPFormula.predVar p ts := by dsimp [substPred, substPredHom, substBound]

@[simp] theorem substPred_falsum {m : ℕ} {ks : Fin m → ℕ}
    (χ : ∀ i : Fin m, SOLFPFormula L α P (ks i)) :
    (.falsum : SOLFPFormula L α (SimPred P ks) n).substPred χ = .falsum := rfl

@[simp] theorem substPred_equal {m : ℕ} {ks : Fin m → ℕ} (t₁ t₂ : L.Term (α ⊕ Fin n))
    (χ : ∀ i : Fin m, SOLFPFormula L α P (ks i)) :
    (SOLFPFormula.equal (P := SimPred P ks) t₁ t₂).substPred χ = SOLFPFormula.equal t₁ t₂ := rfl

@[simp] theorem substPred_rel {m : ℕ} {ks : Fin m → ℕ} {l : ℕ} (r : L.Relations l)
    (ts : Fin l → L.Term (α ⊕ Fin n)) (χ : ∀ i : Fin m, SOLFPFormula L α P (ks i)) :
    (SOLFPFormula.rel (P := SimPred P ks) r ts).substPred χ = SOLFPFormula.rel r ts := rfl

@[simp] theorem substPred_imp {m : ℕ} {ks : Fin m → ℕ}
    (φ₁ φ₂ : SOLFPFormula L α (SimPred P ks) n) (χ : ∀ i : Fin m, SOLFPFormula L α P (ks i)) :
    (φ₁.imp φ₂).substPred χ = (φ₁.substPred χ).imp (φ₂.substPred χ) := rfl

@[simp] theorem substPred_neg {m : ℕ} {ks : Fin m → ℕ}
    (φ : SOLFPFormula L α (SimPred P ks) n) (χ : ∀ i : Fin m, SOLFPFormula L α P (ks i)) :
    φ.neg.substPred χ = (φ.substPred χ).neg := rfl

@[simp] theorem substPred_and {m : ℕ} {ks : Fin m → ℕ}
    (φ₁ φ₂ : SOLFPFormula L α (SimPred P ks) n) (χ : ∀ i : Fin m, SOLFPFormula L α P (ks i)) :
    (φ₁.and φ₂).substPred χ = (φ₁.substPred χ).and (φ₂.substPred χ) := rfl

@[simp] theorem substPred_or {m : ℕ} {ks : Fin m → ℕ}
    (φ₁ φ₂ : SOLFPFormula L α (SimPred P ks) n) (χ : ∀ i : Fin m, SOLFPFormula L α P (ks i)) :
    (φ₁.or φ₂).substPred χ = (φ₁.substPred χ).or (φ₂.substPred χ) := rfl

@[simp] theorem substPred_all {m : ℕ} {ks : Fin m → ℕ}
    (φ : SOLFPFormula L α (SimPred P ks) (n + 1)) (χ : ∀ i : Fin m, SOLFPFormula L α P (ks i)) :
    φ.all.substPred χ = (φ.substPred χ).all := rfl

@[simp] theorem substPred_ex {m : ℕ} {ks : Fin m → ℕ}
    (φ : SOLFPFormula L α (SimPred P ks) (n + 1)) (χ : ∀ i : Fin m, SOLFPFormula L α P (ks i)) :
    φ.ex.substPred χ = (φ.substPred χ).ex := rfl

@[simp] theorem isFO_neg (φ : SOLFPFormula L α P n) : φ.neg.IsFO ↔ φ.IsFO := by simp [neg, IsFO]

@[simp] theorem isFO_top : (top : SOLFPFormula L α P n).IsFO ↔ True := by simp [top, neg, IsFO]

@[simp] theorem isFO_and (φ₁ φ₂ : SOLFPFormula L α P n) :
    (φ₁.and φ₂).IsFO ↔ φ₁.IsFO ∧ φ₂.IsFO := by simp [and, IsFO]

@[simp] theorem isFO_or (φ₁ φ₂ : SOLFPFormula L α P n) :
    (φ₁.or φ₂).IsFO ↔ φ₁.IsFO ∧ φ₂.IsFO := by simp [or, IsFO]

@[simp] theorem isFO_iff (φ₁ φ₂ : SOLFPFormula L α P n) :
    (φ₁.iff φ₂).IsFO ↔ φ₁.IsFO ∧ φ₂.IsFO := by simp [SOLFPFormula.iff, IsFO, and_comm]

@[simp] theorem isFO_ex (φ : SOLFPFormula L α P (n + 1)) :
    φ.ex.IsFO ↔ φ.IsFO := by simp [ex, IsFO]

@[simp] theorem isFO_conjList (φs : List (SOLFPFormula L α P n)) :
    (conjList φs).IsFO ↔ ∀ φ ∈ φs, φ.IsFO := by
  induction φs with
  | nil => simp
  | cons φ φs ih => simp [ih]

@[simp] theorem isFO_disjList (φs : List (SOLFPFormula L α P n)) :
    (disjList φs).IsFO ↔ ∀ φ ∈ φs, φ.IsFO := by
  induction φs with
  | nil => simp [IsFO]
  | cons φ φs ih => simp [ih]

@[simp] theorem isFO_alls : ∀ {n : ℕ} (k : ℕ) (φ : SOLFPFormula L α P (n + k)),
    (alls k φ).IsFO ↔ φ.IsFO
  | _, 0, _ => Iff.rfl
  | _, k + 1, φ => isFO_alls k φ.all

@[simp] theorem isFO_exs : ∀ {n : ℕ} (k : ℕ) (φ : SOLFPFormula L α P (n + k)),
    (exs k φ).IsFO ↔ φ.IsFO
  | _, 0, _ => Iff.rfl
  | _, k + 1, φ => (isFO_exs k φ.ex).trans (isFO_ex φ)

@[simp] theorem dualPred_falsum : (.falsum : SOLFPFormula L α P n).dualPred = .falsum := rfl

@[simp] theorem dualPred_equal (t₁ t₂ : L.Term (α ⊕ Fin n)) :
    (SOLFPFormula.equal (P := P) t₁ t₂).dualPred = SOLFPFormula.equal t₁ t₂ := rfl

@[simp] theorem dualPred_rel {l : ℕ} (r : L.Relations l) (ts : Fin l → L.Term (α ⊕ Fin n)) :
    (SOLFPFormula.rel (P := P) r ts).dualPred = SOLFPFormula.rel r ts := rfl

@[simp] theorem dualPred_predVar {l : ℕ} (X : P l) (ts : Fin l → L.Term (α ⊕ Fin n)) :
    (SOLFPFormula.predVar X ts).dualPred = (SOLFPFormula.predVar X ts).neg := rfl

@[simp] theorem dualPred_imp (φ₁ φ₂ : SOLFPFormula L α P n) :
    (φ₁.imp φ₂).dualPred = φ₁.dualPred.imp φ₂.dualPred := rfl

@[simp] theorem dualPred_neg (φ : SOLFPFormula L α P n) :
    φ.neg.dualPred = φ.dualPred.neg := rfl

@[simp] theorem dualPred_and (φ₁ φ₂ : SOLFPFormula L α P n) :
    (φ₁.and φ₂).dualPred = φ₁.dualPred.and φ₂.dualPred := rfl

@[simp] theorem dualPred_or (φ₁ φ₂ : SOLFPFormula L α P n) :
    (φ₁.or φ₂).dualPred = φ₁.dualPred.or φ₂.dualPred := rfl

@[simp] theorem dualPred_all (φ : SOLFPFormula L α P (n + 1)) :
    φ.all.dualPred = φ.dualPred.all := rfl

end SOLFPFormula

/-! ### 7. Free-Variable Freedom and Polarity Stability -/

namespace Term

variable {L : Language.{u, v}} {α β : Type w} {n : ℕ}

/-- A term over `α ⊕ Fin n` contains no free individual variables from `α` (all variables in the
term are bound indices in `Fin n`). -/
@[expose] def NoFreeVars : L.Term (α ⊕ Fin n) → Prop
  | .var (Sum.inl _) => False
  | .var (Sum.inr _) => True
  | .func _ ts => ∀ i, NoFreeVars (ts i)

@[simp]
theorem noFreeVars_var_inl (a : α) :
    NoFreeVars (Language.Term.var (Sum.inl a) : L.Term (α ⊕ Fin n)) ↔ False := Iff.rfl

@[simp]
theorem noFreeVars_var_inr (i : Fin n) :
    NoFreeVars (Language.Term.var (Sum.inr i) : L.Term (α ⊕ Fin n)) ↔ True := Iff.rfl

@[simp]
theorem noFreeVars_func {l : ℕ} (f : L.Functions l)
    (ts : Fin l → L.Term (α ⊕ Fin n)) :
    NoFreeVars (Language.Term.func f ts) ↔ ∀ i, NoFreeVars (ts i) := Iff.rfl

theorem noFreeVars_of_isEmpty [IsEmpty α] (t : L.Term (α ⊕ Fin n)) : NoFreeVars t := by
  induction t with
  | var x => rcases x with a | _ <;> [exact IsEmpty.false a; trivial]
  | func _ _ ih => exact ih

theorem noFreeVars_relabel_sumMap {k : ℕ} (g : α → β) (h : Fin n → Fin k)
    (t : L.Term (α ⊕ Fin n)) (ht : NoFreeVars t) :
    NoFreeVars (t.relabel (Sum.map g h)) := by
  induction t with
  | var x => rcases x with a | _ <;> [exact False.elim ht; trivial]
  | func _ _ ih => exact fun i ↦ ih i (ht i)

theorem noFreeVars_subst {k : ℕ} (t : L.Term (α ⊕ Fin n))
    (σ : Fin n → L.Term (α ⊕ Fin k))
    (ht : NoFreeVars t) (hσ : ∀ i, NoFreeVars (σ i)) :
    NoFreeVars (t.subst (Sum.elim (Language.Term.var ∘ Sum.inl) σ)) := by
  induction t with
  | var x => rcases x with a | i <;> [exact False.elim ht; exact hσ i]
  | func _ _ ih => exact fun i ↦ ih i (ht i)

end Term

namespace SOLFPFormula

variable {L : Language.{u, v}} {P Q : PredSig} {α : Type w} {n : ℕ}

/-- A formula `φ : SOLFPFormula L α P n` contains no free individual variables from `α`. -/
@[expose] def NoFreeVars : ∀ {P : PredSig} {n : ℕ}, SOLFPFormula L α P n → Prop
  | _, _, .falsum => True
  | _, _, .equal t₁ t₂ => Term.NoFreeVars t₁ ∧ Term.NoFreeVars t₂
  | _, _, .rel _ ts => ∀ i, Term.NoFreeVars (ts i)
  | _, _, .predVar _ ts => ∀ i, Term.NoFreeVars (ts i)
  | _, _, .imp φ₁ φ₂ => φ₁.NoFreeVars ∧ φ₂.NoFreeVars
  | _, _, .all φ => φ.NoFreeVars
  | _, _, .allPred _ φ => φ.NoFreeVars
  | _, _, .lfp _ _ Φ ts => (∀ j, (Φ j).NoFreeVars) ∧ (∀ i, Term.NoFreeVars (ts i))

theorem noFreeVars_of_isEmpty [IsEmpty α] :
    ∀ {P : PredSig} {n : ℕ} (φ : SOLFPFormula L α P n), φ.NoFreeVars
  | _, _, .falsum => trivial
  | _, _, .equal t₁ t₂ => ⟨Term.noFreeVars_of_isEmpty t₁, Term.noFreeVars_of_isEmpty t₂⟩
  | _, _, .rel _ ts => fun i ↦ Term.noFreeVars_of_isEmpty (ts i)
  | _, _, .predVar _ ts => fun i ↦ Term.noFreeVars_of_isEmpty (ts i)
  | _, _, .imp φ₁ φ₂ => ⟨noFreeVars_of_isEmpty φ₁, noFreeVars_of_isEmpty φ₂⟩
  | _, _, .all φ => noFreeVars_of_isEmpty φ
  | _, _, .allPred _ φ => noFreeVars_of_isEmpty φ
  | _, _, .lfp _ _ Φ ts =>
    ⟨fun j ↦ noFreeVars_of_isEmpty (Φ j), fun i ↦ Term.noFreeVars_of_isEmpty (ts i)⟩

@[simp]
theorem noFreeVars_mapPred {P Q : PredSig} (f : PredHom P Q) :
    ∀ {n : ℕ} (φ : SOLFPFormula L α P n), (φ.mapPred f).NoFreeVars ↔ φ.NoFreeVars
  | _, .falsum => Iff.rfl
  | _, .equal _ _ => Iff.rfl
  | _, .rel _ _ => Iff.rfl
  | _, .predVar _ _ => Iff.rfl
  | _, .imp φ₁ φ₂ => and_congr (noFreeVars_mapPred f φ₁) (noFreeVars_mapPred f φ₂)
  | _, .all φ => noFreeVars_mapPred f φ
  | _, .allPred k φ => noFreeVars_mapPred (PredHom.simMap f ![k]) φ
  | _, .lfp ks _ Φ _ =>
    and_congr (forall_congr' fun j ↦ noFreeVars_mapPred (PredHom.simMap f ks) (Φ j)) Iff.rfl

theorem noFreeVars_substBound :
    ∀ {P : PredSig} {n k : ℕ} (φ : SOLFPFormula L α P n)
      (σ : Fin n → L.Term (α ⊕ Fin k)),
      φ.NoFreeVars → (∀ i, Term.NoFreeVars (σ i)) → (φ.substBound σ).NoFreeVars
  | _, _, _, .falsum, _, _, _ => trivial
  | _, _, _, .equal t₁ t₂, σ, hφ, hσ =>
    ⟨Term.noFreeVars_subst t₁ σ hφ.1 hσ, Term.noFreeVars_subst t₂ σ hφ.2 hσ⟩
  | _, _, _, .rel _ ts, σ, hφ, hσ => fun i ↦ Term.noFreeVars_subst (ts i) σ (hφ i) hσ
  | _, _, _, .predVar _ ts, σ, hφ, hσ => fun i ↦ Term.noFreeVars_subst (ts i) σ (hφ i) hσ
  | _, _, _, .imp φ₁ φ₂, σ, hφ, hσ =>
    ⟨noFreeVars_substBound φ₁ σ hφ.1 hσ, noFreeVars_substBound φ₂ σ hφ.2 hσ⟩
  | _, _, k, .all φ, σ, hφ, hσ => by
    refine noFreeVars_substBound φ _ hφ fun i ↦ ?_
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simp
    · simp only [Fin.snoc_castSucc]
      exact Term.noFreeVars_relabel_sumMap id Fin.castSucc (σ j) (hσ j)
  | _, _, _, .allPred _ φ, σ, hφ, hσ => noFreeVars_substBound φ σ hφ hσ
  | _, _, _, .lfp _ _ Φ ts, σ, hφ, hσ =>
    ⟨hφ.1, fun i ↦ Term.noFreeVars_subst (ts i) σ (hφ.2 i) hσ⟩

theorem noFreeVars_liftPredSubst {P Q : PredSig}
    (σ : ∀ {k}, P k → SOLFPFormula L α Q k)
    (hσ : ∀ {k} (p : P k), (σ p).NoFreeVars) {m : ℕ} (ks : Fin m → ℕ) :
    ∀ {k} (p : SimPred P ks k), (liftPredSubst σ ks p).NoFreeVars
  | _, Sum.inl p => (noFreeVars_mapPred (PredHom.inl Q ks) (σ p)).mpr (hσ p)
  | _, Sum.inr _ => fun _ ↦ trivial

theorem noFreeVars_substPredHom :
    ∀ {P Q : PredSig} {n : ℕ} (σ : ∀ {k}, P k → SOLFPFormula L α Q k)
      (φ : SOLFPFormula L α P n),
      φ.NoFreeVars → (∀ {k} (p : P k), (σ p).NoFreeVars) →
      (substPredHom σ φ).NoFreeVars
  | _, _, _, _, .falsum, _, _ => trivial
  | _, _, _, _, .equal _ _, hφ, _ => hφ
  | _, _, _, _, .rel _ _, hφ, _ => hφ
  | _, _, _, σ, .predVar X ts, hφ, hσ => noFreeVars_substBound (σ X) ts (hσ X) hφ
  | _, _, _, σ, .imp φ₁ φ₂, hφ, hσ =>
    ⟨noFreeVars_substPredHom σ φ₁ hφ.1 hσ, noFreeVars_substPredHom σ φ₂ hφ.2 hσ⟩
  | _, _, _, σ, .all φ, hφ, hσ => noFreeVars_substPredHom σ φ hφ hσ
  | _, _, _, σ, .allPred k φ, hφ, hσ =>
    noFreeVars_substPredHom (liftPredSubst σ ![k]) φ hφ (noFreeVars_liftPredSubst σ hσ ![k])
  | _, _, _, σ, .lfp ks _ Φ _, hφ, hσ =>
    ⟨fun j ↦ noFreeVars_substPredHom (liftPredSubst σ ks) (Φ j) (hφ.1 j)
      (noFreeVars_liftPredSubst σ hσ ks), hφ.2⟩

theorem noFreeVars_substPred {m : ℕ} {ks : Fin m → ℕ}
    (φ : SOLFPFormula L α (SimPred P ks) n)
    (χ : ∀ j : Fin m, SOLFPFormula L α P (ks j))
    (hφ : φ.NoFreeVars) (hχ : ∀ j, (χ j).NoFreeVars) :
    (φ.substPred χ).NoFreeVars := by
  refine noFreeVars_substPredHom _ φ hφ fun {_} x ↦ ?_
  rcases x with _ | ⟨j, rfl⟩
  · exact fun _ ↦ trivial
  · exact hχ j

theorem occursPos_substBound_iff_aux :
    ∀ {P : PredSig} (S : ∀ {k}, P k → Prop) {n m : ℕ}
      (φ : SOLFPFormula L α P n) (σ : Fin n → L.Term (α ⊕ Fin m)),
      (OccursPos S (φ.substBound σ) ↔ OccursPos S φ) ∧
      (OccursNeg S (φ.substBound σ) ↔ OccursNeg S φ)
  | _, _, _, _, .falsum, _ => ⟨Iff.rfl, Iff.rfl⟩
  | _, _, _, _, .equal _ _, _ => ⟨Iff.rfl, Iff.rfl⟩
  | _, _, _, _, .rel _ _, _ => ⟨Iff.rfl, Iff.rfl⟩
  | _, _, _, _, .predVar _ _, _ => ⟨Iff.rfl, Iff.rfl⟩
  | _, S, _, _, .imp φ₁ φ₂, σ => by
    obtain ⟨ih₁p, ih₁n⟩ := occursPos_substBound_iff_aux S φ₁ σ
    obtain ⟨ih₂p, ih₂n⟩ := occursPos_substBound_iff_aux S φ₂ σ
    exact ⟨and_congr ih₁n ih₂p, and_congr ih₁p ih₂n⟩
  | _, S, _, _, .all φ, σ => occursPos_substBound_iff_aux S φ _
  | _, S, _, _, .allPred k φ, σ => occursPos_substBound_iff_aux (liftPredSetSim S ![k]) φ σ
  | _, _, _, _, .lfp _ _ _ _, _ => ⟨Iff.rfl, Iff.rfl⟩

@[simp]
theorem occursPos_substBound {P : PredSig} (S : ∀ {k}, P k → Prop) {n m : ℕ}
    (φ : SOLFPFormula L α P n) (σ : Fin n → L.Term (α ⊕ Fin m)) :
    OccursPos S (φ.substBound σ) ↔ OccursPos S φ :=
  (occursPos_substBound_iff_aux S φ σ).1

@[simp]
theorem occursNeg_substBound {P : PredSig} (S : ∀ {k}, P k → Prop) {n m : ℕ}
    (φ : SOLFPFormula L α P n) (σ : Fin n → L.Term (α ⊕ Fin m)) :
    OccursNeg S (φ.substBound σ) ↔ OccursNeg S φ :=
  (occursPos_substBound_iff_aux S φ σ).2

theorem occursPos_mapPred_iff_aux :
    ∀ {P Q : PredSig} (f : PredHom P Q)
      (S₁ : ∀ {k}, P k → Prop) (S₂ : ∀ {k}, Q k → Prop),
      (∀ {k} (p : P k), S₂ (f p) ↔ S₁ p) →
      ∀ {n : ℕ} (φ : SOLFPFormula L α P n),
        (OccursPos S₂ (φ.mapPred f) ↔ OccursPos S₁ φ) ∧
        (OccursNeg S₂ (φ.mapPred f) ↔ OccursNeg S₁ φ)
  | _, _, _, _, _, _, _, .falsum => ⟨Iff.rfl, Iff.rfl⟩
  | _, _, _, _, _, _, _, .equal _ _ => ⟨Iff.rfl, Iff.rfl⟩
  | _, _, _, _, _, _, _, .rel _ _ => ⟨Iff.rfl, Iff.rfl⟩
  | _, _, f, S₁, S₂, hS, _, .predVar X _ => ⟨Iff.rfl, not_congr (hS X)⟩
  | _, _, f, S₁, S₂, hS, _, .imp φ₁ φ₂ => by
    obtain ⟨ih₁p, ih₁n⟩ := occursPos_mapPred_iff_aux f S₁ S₂ hS φ₁
    obtain ⟨ih₂p, ih₂n⟩ := occursPos_mapPred_iff_aux f S₁ S₂ hS φ₂
    exact ⟨and_congr ih₁n ih₂p, and_congr ih₁p ih₂n⟩
  | _, _, f, S₁, S₂, hS, _, .all φ => occursPos_mapPred_iff_aux f S₁ S₂ hS φ
  | _, _, f, S₁, S₂, hS, _, .allPred k φ => by
    refine occursPos_mapPred_iff_aux (PredHom.simMap f ![k])
      (liftPredSetSim S₁ ![k]) (liftPredSetSim S₂ ![k]) ?_ φ
    intro _ x
    rcases x with p | ⟨j, rfl⟩
    · exact hS p
    · exact Iff.rfl
  | P, Q, f, S₁, S₂, hS, _, .lfp ks _ Φ _ => by
    have hSim : ∀ {k} (p : SimPred P ks k),
        liftPredSetSim S₂ ks (PredHom.simMap f ks p) ↔ liftPredSetSim S₁ ks p := by
      intro _ x
      rcases x with p | ⟨j, rfl⟩
      · exact hS p
      · exact Iff.rfl
    exact ⟨forall_congr' fun j ↦ (occursPos_mapPred_iff_aux (PredHom.simMap f ks) _ _ hSim (Φ j)).1,
      forall_congr' fun j ↦ (occursPos_mapPred_iff_aux (PredHom.simMap f ks) _ _ hSim (Φ j)).2⟩

@[simp]
theorem isWellFormed_mapPred {P Q : PredSig} (f : PredHom P Q) :
    ∀ {n : ℕ} (φ : SOLFPFormula L α P n), (φ.mapPred f).IsWellFormed ↔ φ.IsWellFormed
  | _, .falsum => Iff.rfl
  | _, .equal _ _ => Iff.rfl
  | _, .rel _ _ => Iff.rfl
  | _, .predVar _ _ => Iff.rfl
  | _, .imp φ₁ φ₂ => and_congr (isWellFormed_mapPred f φ₁) (isWellFormed_mapPred f φ₂)
  | _, .all φ => isWellFormed_mapPred f φ
  | _, .allPred k φ => isWellFormed_mapPred (PredHom.simMap f ![k]) φ
  | _, .lfp ks _ Φ _ => by
    have hSimMap : ∀ {k} (p : SimPred P ks k),
        simBoundSet Q ks (PredHom.simMap f ks p) ↔ simBoundSet P ks p := by
      intro _ x
      rcases x with _ | ⟨_, rfl⟩ <;> exact Iff.rfl
    simp only [mapPred, IsWellFormed, isFO_mapPred]
    exact and_congr Iff.rfl (forall_congr' fun j ↦
      (occursPos_mapPred_iff_aux (PredHom.simMap f ks) (simBoundSet P ks) (simBoundSet Q ks)
        hSimMap (Φ j)).1)

theorem isWellFormed_substBound :
    ∀ {P : PredSig} {n m : ℕ} (φ : SOLFPFormula L α P n)
      (σ : Fin n → L.Term (α ⊕ Fin m)),
      φ.IsWellFormed → (φ.substBound σ).IsWellFormed
  | _, _, _, .falsum, _, _ => trivial
  | _, _, _, .equal _ _, _, _ => trivial
  | _, _, _, .rel _ _, _, _ => trivial
  | _, _, _, .predVar _ _, _, _ => trivial
  | _, _, _, .imp φ₁ φ₂, σ, h =>
    ⟨isWellFormed_substBound φ₁ σ h.1, isWellFormed_substBound φ₂ σ h.2⟩
  | _, _, _, .all φ, _σ, h => isWellFormed_substBound φ _ h
  | _, _, _, .allPred _ φ, σ, h => isWellFormed_substBound φ σ h
  | _, _, _, .lfp _ _ _ _, _, h => h

theorem isWellFormed_substPredHom_of_isSO :
    ∀ {P Q : PredSig} {n : ℕ} (σ : ∀ {k}, P k → SOLFPFormula L α Q k)
      (φ : SOLFPFormula L α P n),
      φ.IsSO → (∀ {k} (p : P k), (σ p).IsWellFormed) →
      (substPredHom σ φ).IsWellFormed
  | _, _, _, _, .falsum, _, _ => trivial
  | _, _, _, _, .equal _ _, _, _ => trivial
  | _, _, _, _, .rel _ _, _, _ => trivial
  | _, _, _, σ, .predVar X ts, _, hσ => isWellFormed_substBound (σ X) ts (hσ X)
  | _, _, _, σ, .imp φ₁ φ₂, hφ, hσ =>
    ⟨isWellFormed_substPredHom_of_isSO σ φ₁ hφ.1 hσ,
     isWellFormed_substPredHom_of_isSO σ φ₂ hφ.2 hσ⟩
  | _, _, _, σ, .all φ, hφ, hσ => isWellFormed_substPredHom_of_isSO σ φ hφ hσ
  | _, Q, _, σ, .allPred k φ, hφ, hσ =>
    isWellFormed_substPredHom_of_isSO (liftPredSubst σ ![k]) φ hφ fun {_} x ↦ by
      rcases x with p | ⟨j, rfl⟩
      · exact (isWellFormed_mapPred (PredHom.inl Q ![k]) (σ p)).mpr (hσ p)
      · trivial
  | _, _, _, _, .lfp _ _ _ _, hφ, _ => False.elim hφ

theorem isWellFormed_substPred_of_isSO {m : ℕ} {ks : Fin m → ℕ}
    (φ : SOLFPFormula L α (SimPred P ks) n)
    (χ : ∀ j : Fin m, SOLFPFormula L α P (ks j))
    (hφ : φ.IsSO) (hχ : ∀ j, (χ j).IsWellFormed) :
    (φ.substPred χ).IsWellFormed := by
  refine isWellFormed_substPredHom_of_isSO _ φ hφ fun {_} x ↦ ?_
  rcases x with _ | ⟨j, rfl⟩
  · trivial
  · exact hχ j

@[simp]
theorem noFreeVars_falsum : (.falsum : SOLFPFormula L α P n).NoFreeVars ↔ True := Iff.rfl

@[simp]
theorem noFreeVars_equal (t₁ t₂ : L.Term (α ⊕ Fin n)) :
    (SOLFPFormula.equal (P := P) t₁ t₂).NoFreeVars ↔
      Term.NoFreeVars t₁ ∧ Term.NoFreeVars t₂ := Iff.rfl

@[simp]
theorem noFreeVars_rel {l : ℕ} (r : L.Relations l) (ts : Fin l → L.Term (α ⊕ Fin n)) :
    (SOLFPFormula.rel (P := P) r ts).NoFreeVars ↔ ∀ i, Term.NoFreeVars (ts i) := Iff.rfl

@[simp]
theorem noFreeVars_predVar {l : ℕ} (X : P l) (ts : Fin l → L.Term (α ⊕ Fin n)) :
    (SOLFPFormula.predVar X ts).NoFreeVars ↔ ∀ i, Term.NoFreeVars (ts i) := Iff.rfl

@[simp]
theorem noFreeVars_imp (φ₁ φ₂ : SOLFPFormula L α P n) :
    (φ₁.imp φ₂).NoFreeVars ↔ φ₁.NoFreeVars ∧ φ₂.NoFreeVars := Iff.rfl

@[simp]
theorem noFreeVars_neg (φ : SOLFPFormula L α P n) : φ.neg.NoFreeVars ↔ φ.NoFreeVars := by
  simp [neg]

@[simp]
theorem noFreeVars_top : (top : SOLFPFormula L α P n).NoFreeVars ↔ True := by
  simp [top]

@[simp]
theorem noFreeVars_and (φ₁ φ₂ : SOLFPFormula L α P n) :
    (φ₁.and φ₂).NoFreeVars ↔ φ₁.NoFreeVars ∧ φ₂.NoFreeVars := by
  simp [and]

@[simp]
theorem noFreeVars_or (φ₁ φ₂ : SOLFPFormula L α P n) :
    (φ₁.or φ₂).NoFreeVars ↔ φ₁.NoFreeVars ∧ φ₂.NoFreeVars := by
  simp [or]

@[simp]
theorem noFreeVars_iff (φ₁ φ₂ : SOLFPFormula L α P n) :
    (φ₁.iff φ₂).NoFreeVars ↔ φ₁.NoFreeVars ∧ φ₂.NoFreeVars := by
  simp [iff, and_comm]

@[simp]
theorem noFreeVars_all (φ : SOLFPFormula L α P (n + 1)) :
    φ.all.NoFreeVars ↔ φ.NoFreeVars := Iff.rfl

@[simp]
theorem noFreeVars_ex (φ : SOLFPFormula L α P (n + 1)) :
    φ.ex.NoFreeVars ↔ φ.NoFreeVars := by
  simp [ex]

@[simp]
theorem noFreeVars_allPred (k : ℕ) (φ : SOLFPFormula L α (OptionPred P k) n) :
    (SOLFPFormula.allPred k φ).NoFreeVars ↔ φ.NoFreeVars := Iff.rfl

@[simp]
theorem noFreeVars_conjList (φs : List (SOLFPFormula L α P n)) :
    (conjList φs).NoFreeVars ↔ ∀ φ ∈ φs, φ.NoFreeVars := by
  induction φs with
  | nil => simp
  | cons φ φs ih => simp [ih]

@[simp]
theorem noFreeVars_disjList (φs : List (SOLFPFormula L α P n)) :
    (disjList φs).NoFreeVars ↔ ∀ φ ∈ φs, φ.NoFreeVars := by
  induction φs with
  | nil => simp
  | cons φ φs ih => simp [ih]

@[simp]
theorem noFreeVars_alls : ∀ {n : ℕ} (k : ℕ) (φ : SOLFPFormula L α P (n + k)),
    (alls k φ).NoFreeVars ↔ φ.NoFreeVars
  | _, 0, _ => Iff.rfl
  | _, k + 1, φ => noFreeVars_alls k φ.all

@[simp]
theorem noFreeVars_exs : ∀ {n : ℕ} (k : ℕ) (φ : SOLFPFormula L α P (n + k)),
    (exs k φ).NoFreeVars ↔ φ.NoFreeVars
  | _, 0, _ => Iff.rfl
  | _, k + 1, φ => (noFreeVars_exs k φ.ex).trans (noFreeVars_ex φ)

@[simp]
theorem relabel_falsum {β : Type w} (g : α → β) :
    (.falsum : SOLFPFormula L α P n).relabel g = .falsum := rfl

@[simp]
theorem relabel_equal {β : Type w} (g : α → β) (t₁ t₂ : L.Term (α ⊕ Fin n)) :
    (SOLFPFormula.equal (P := P) t₁ t₂).relabel g =
      SOLFPFormula.equal (t₁.relabel (Sum.map g id)) (t₂.relabel (Sum.map g id)) := rfl

@[simp]
theorem relabel_rel {β : Type w} (g : α → β) {l : ℕ} (r : L.Relations l)
    (ts : Fin l → L.Term (α ⊕ Fin n)) :
    (SOLFPFormula.rel (P := P) r ts).relabel g =
      SOLFPFormula.rel r (fun i ↦ (ts i).relabel (Sum.map g id)) := rfl

@[simp]
theorem relabel_predVar {β : Type w} (g : α → β) {l : ℕ} (X : P l)
    (ts : Fin l → L.Term (α ⊕ Fin n)) :
    (SOLFPFormula.predVar X ts).relabel g =
      SOLFPFormula.predVar X (fun i ↦ (ts i).relabel (Sum.map g id)) := rfl

@[simp]
theorem relabel_imp {β : Type w} (g : α → β) (φ₁ φ₂ : SOLFPFormula L α P n) :
    (φ₁.imp φ₂).relabel g = (φ₁.relabel g).imp (φ₂.relabel g) := rfl

@[simp]
theorem relabel_neg {β : Type w} (g : α → β) (φ : SOLFPFormula L α P n) :
    φ.neg.relabel g = (φ.relabel g).neg := rfl

@[simp]
theorem relabel_and {β : Type w} (g : α → β) (φ₁ φ₂ : SOLFPFormula L α P n) :
    (φ₁.and φ₂).relabel g = (φ₁.relabel g).and (φ₂.relabel g) := rfl

@[simp]
theorem relabel_or {β : Type w} (g : α → β) (φ₁ φ₂ : SOLFPFormula L α P n) :
    (φ₁.or φ₂).relabel g = (φ₁.relabel g).or (φ₂.relabel g) := rfl

@[simp]
theorem relabel_all {β : Type w} (g : α → β) (φ : SOLFPFormula L α P (n + 1)) :
    φ.all.relabel g = (φ.relabel g).all := rfl

@[simp]
theorem relabel_ex {β : Type w} (g : α → β) (φ : SOLFPFormula L α P (n + 1)) :
    φ.ex.relabel g = (φ.relabel g).ex := rfl

@[simp]
theorem ofBoundedFormula_falsum :
    (ofBoundedFormula (P := P) (.falsum : L.BoundedFormula α n)) = .falsum := rfl

@[simp]
theorem ofBoundedFormula_equal (t₁ t₂ : L.Term (α ⊕ Fin n)) :
    (ofBoundedFormula (P := P) (.equal t₁ t₂)) = SOLFPFormula.equal t₁ t₂ := rfl

@[simp]
theorem ofBoundedFormula_rel {l : ℕ} (r : L.Relations l)
    (ts : Fin l → L.Term (α ⊕ Fin n)) :
    (ofBoundedFormula (P := P) (.rel r ts)) = SOLFPFormula.rel r ts := rfl

@[simp]
theorem ofBoundedFormula_imp (φ₁ φ₂ : L.BoundedFormula α n) :
    (ofBoundedFormula (P := P) (φ₁.imp φ₂)) =
      (ofBoundedFormula φ₁).imp (ofBoundedFormula φ₂) := rfl

@[simp]
theorem ofBoundedFormula_all (φ : L.BoundedFormula α (n + 1)) :
    (ofBoundedFormula (P := P) φ.all) = (ofBoundedFormula φ).all := rfl

@[simp]
theorem mapPred_lfp {f : PredHom P Q} {m : ℕ} (ks : Fin m → ℕ) (i : Fin m)
    (Φ : ∀ j : Fin m, SOLFPFormula L α (SimPred P ks) (ks j))
    (ts : Fin (ks i) → L.Term (α ⊕ Fin n)) :
    (SOLFPFormula.lfp ks i Φ ts).mapPred f =
      SOLFPFormula.lfp ks i (fun j ↦ (Φ j).mapPred (PredHom.simMap f ks)) ts := rfl

@[simp]
theorem relabel_lfp {β : Type w} (g : α → β) {m : ℕ} (ks : Fin m → ℕ) (i : Fin m)
    (Φ : ∀ j : Fin m, SOLFPFormula L α (SimPred P ks) (ks j))
    (ts : Fin (ks i) → L.Term (α ⊕ Fin n)) :
    (SOLFPFormula.lfp ks i Φ ts).relabel g =
      SOLFPFormula.lfp ks i (fun j ↦ (Φ j).relabel g)
        (fun r ↦ (ts r).relabel (Sum.map g id)) := rfl

theorem castLE_def {m k : ℕ} (h : m ≤ k) (φ : SOLFPFormula L α P m) :
    φ.castLE h = φ.substBound (fun i ↦ Language.Term.var (Sum.inr (Fin.castLE h i))) := rfl

@[simp]
theorem substBound_lfp {k m : ℕ} (ks : Fin m → ℕ) (i : Fin m)
    (Φ : ∀ j : Fin m, SOLFPFormula L α (SimPred P ks) (ks j))
    (ts : Fin (ks i) → L.Term (α ⊕ Fin n)) (σ : Fin n → L.Term (α ⊕ Fin k)) :
    (SOLFPFormula.lfp ks i Φ ts).substBound σ =
      SOLFPFormula.lfp ks i Φ
        (fun r ↦ (ts r).subst (Sum.elim (Language.Term.var ∘ Sum.inl) σ)) := rfl

@[simp]
theorem liftPredSubst_inl (σ : ∀ {k}, P k → SOLFPFormula L α Q k)
    {m : ℕ} (ks : Fin m → ℕ) {l : ℕ} (p : P l) :
    liftPredSubst σ ks (Sum.inl p) = (σ p).mapPred (PredHom.inl Q ks) := rfl

@[simp]
theorem liftPredSubst_inr (σ : ∀ {k}, P k → SOLFPFormula L α Q k)
    {m : ℕ} (ks : Fin m → ℕ) {l : ℕ} (j : { i : Fin m // ks i = l }) :
    liftPredSubst σ ks (Sum.inr j) =
      SOLFPFormula.predVar (Sum.inr j) (fun i ↦ Language.Term.var (Sum.inr i)) := rfl

@[simp]
theorem substPredHom_lfp (σ : ∀ {k}, P k → SOLFPFormula L α Q k)
    {m : ℕ} (ks : Fin m → ℕ) (i : Fin m)
    (Φ : ∀ j : Fin m, SOLFPFormula L α (SimPred P ks) (ks j))
    (ts : Fin (ks i) → L.Term (α ⊕ Fin n)) :
    substPredHom σ (SOLFPFormula.lfp ks i Φ ts) =
      SOLFPFormula.lfp ks i (fun j ↦ substPredHom (liftPredSubst σ ks) (Φ j)) ts := rfl

theorem substPred_def {m : ℕ} {ks : Fin m → ℕ}
    (φ : SOLFPFormula L α (SimPred P ks) n)
    (χ : ∀ j : Fin m, SOLFPFormula L α P (ks j)) :
    φ.substPred χ = substPredHom (Q := P)
      (fun {_} x ↦ match x with
        | Sum.inl p => .predVar p (fun i ↦ Language.Term.var (Sum.inr i))
        | Sum.inr ⟨j, h⟩ => h ▸ χ j) φ := rfl

@[simp]
theorem dualPred_allPred (k : ℕ) (φ : SOLFPFormula L α (OptionPred P k) n) :
    (SOLFPFormula.allPred k φ).dualPred = SOLFPFormula.allPred k φ.dualPred := rfl

@[simp]
theorem exsPred_zero (ks : Fin 0 → ℕ) (φ : SOLFPFormula L α (SimPred P ks) n) :
    exsPred ks φ = φ.mapPred (PredHom.simZeroElim P ks) := rfl

@[simp]
theorem exsPred_succ {m : ℕ} (ks : Fin (m + 1) → ℕ)
    (φ : SOLFPFormula L α (SimPred P ks) n) :
    exsPred ks φ =
      exsPred (Fin.tail ks) (exPred (ks 0) (φ.mapPred (PredHom.simSuccSplit P ks))) := rfl

end SOLFPFormula

end PaperLib.Logic.SecondOrder.FixedPoint
