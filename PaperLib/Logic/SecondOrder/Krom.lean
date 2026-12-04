/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CslibFrontier.Logics.FirstOrder.Ordered.QFNumeric
public import CslibFrontier.Logics.FirstOrder.Ordered.Query
public import CslibFrontier.Logics.FirstOrder.Ordered.TransitiveClosure
public import CslibFrontier.Logics.SecondOrder.Existential
public import PaperLib.Logic.SecondOrder.AlternationHierarchy
import CslibFrontier.Computability.Complexity.Classes.LogSpace.FirstOrder.TransitiveClosure
import CslibFrontier.Logics.FirstOrder.DefinitionalExpansion
import CslibFrontier.Logics.FirstOrder.Operator.Quantifiers
import CslibFrontier.Logics.FirstOrder.Operator.TransitiveClosure
import CslibFrontier.Logics.Propositional.CNF.TwoCNF
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Pi

/-!
# Second-Order Krom Logic and Grädel's Upper Bound (`Σ¹_1-KROM ⊆ NL`)

This module defines second-order Krom logic (`SO-KROM`) and its existential fragment
(`Σ¹_1-KROM`), proves substructure closure for arbitrary `SO-KROM` sentences
(`KromSentence.realize_of_embedding`), and establishes the upper-bound half of Grädel's
theorem (1992): every existential second-order Krom sentence over a finite relational
vocabulary expanded with `FO.Ordered.qfNumericLanguage` (`≤`, successor, `0`, `max`, without
`BIT`) defines an ordered query whose encoded language lies in `NL`
(`ESOKromSentence.encodedLanguage_mem_NL`).

The upper bound grounds any `Σ¹_1-KROM` sentence on `Fin n` (`2 ≤ n`) into a propositional
2-CNF formula, applies the Aspvall–Plass–Tarjan implication-graph characterization
(`Cslib.Logic.PL.CNF.not_satisfiable_iff_of_width_le_two`), and translates unsatisfiability
into an `FO(TC)` sentence over `FO.Ordered.language L` (unfolding `qfNumericLanguage` via
`Cslib.Logic.FO.unfoldSymbols`), then invokes `TCDefinable.encodedLanguage_mem_NL`.

## Main definitions

* `PaperLib.Logic.SecondOrder.KromAtom`, `PaperLib.Logic.SecondOrder.KromLit`,
  `PaperLib.Logic.SecondOrder.KromClause`: second-order Krom atoms, literals, and clauses
  with quantifier-free first-order guards and at most two second-order literals.
* `PaperLib.Logic.SecondOrder.KromPrefix`, `PaperLib.Logic.SecondOrder.KromSentence`:
  general prenex second-order Krom sentences (`SO-KROM`).
* `PaperLib.Logic.SecondOrder.ESOKromSentence`: existential second-order Krom sentences
  (`Σ¹_1-KROM`).
* `PaperLib.Logic.SecondOrder.QFOrderedKromDefinable`: definability of ordered queries by
  `ESOKromSentence` over `L.sum FO.Ordered.qfNumericLanguage` (without `BIT`).

## Main results

* `PaperLib.Logic.SecondOrder.KromSentence.realize_of_embedding`: `SO-KROM` is closed under
  substructures (embeddings).
* `PaperLib.Logic.SecondOrder.ESOKromSentence.tcDefinable`: every `Σ¹_1-KROM` sentence over
  `L.sum FO.Ordered.qfNumericLanguage` is `FO(TC)`-definable.
* `PaperLib.Logic.SecondOrder.ESOKromSentence.encodedLanguage_mem_NL`: **Grädel's upper
  bound** (`Σ¹_1-KROM ⊆ NL`) on canonically ordered finite structures.

## References

* E. Grädel, *Capturing complexity classes by fragments of second-order logic*, Theoretical
  Computer Science 101 (1992), 35–57. DOI: `10.1016/0304-3975(92)90149-A`.
* B. Aspvall, M. F. Plass, and R. E. Tarjan, *A linear-time algorithm for testing the truth of
  certain quantified boolean formulas*, Information Processing Letters 8 (1979), 121–123.
  DOI: `10.1016/0020-0190(79)90002-4`.
-/

public section

namespace PaperLib.Logic.SecondOrder

open FirstOrder Language Structure
open Cslib.Logic Cslib.Logic.PL

universe u v w w'

/-! ### Second-order Krom atoms, literals, and clauses -/

/-- A second-order atomic formula `R(t₁, …, t_r)` built from `L`-terms over variables `β`. -/
@[ext]
structure KromAtom (L : Language.{u, v}) {Var : Type} (arity : Var → ℕ) (β : Type w) where
  /-- The second-order relation variable. -/
  rel : Var
  /-- The `L`-term arguments. -/
  args : Fin (arity rel) → L.Term β

/-- Satisfaction of a `KromAtom` under a relation valuation `R` and variable assignment `x`. -/
@[expose]
def KromAtom.Realize {L : Language.{u, v}} {Var : Type} {arity : Var → ℕ} {β : Type w}
    {M : Type w'} [L.Structure M] (a : KromAtom L arity β)
    (R : ∀ i : Var, Set (Fin (arity i) → M)) (x : β → M) : Prop :=
  (fun j => (a.args j).realize x) ∈ R a.rel

theorem KromAtom.realize_iff {L : Language.{u, v}} {Var : Type} {arity : Var → ℕ} {β : Type w}
    {M : Type w'} [L.Structure M] (a : KromAtom L arity β)
    (R : ∀ i : Var, Set (Fin (arity i) → M)) (x : β → M) :
    a.Realize R x ↔ (fun j => (a.args j).realize x) ∈ R a.rel := Iff.rfl

@[simp]
theorem KromAtom.realize_mk {L : Language.{u, v}} {Var : Type} {arity : Var → ℕ} {β : Type w}
    {M : Type w'} [L.Structure M] (r : Var) (ts : Fin (arity r) → L.Term β)
    (R : ∀ i : Var, Set (Fin (arity i) → M)) (x : β → M) :
    ({ rel := r, args := ts } : KromAtom L arity β).Realize R x ↔
      (fun j => (ts j).realize x) ∈ R r := Iff.rfl

/-- A second-order literal: either `R(t̄)` (`pos = true`) or `¬R(t̄)` (`pos = false`). -/
@[ext]
structure KromLit (L : Language.{u, v}) {Var : Type} (arity : Var → ℕ) (β : Type w) where
  /-- The underlying second-order atom. -/
  atom : KromAtom L arity β
  /-- Polarity (`true` for positive, `false` for negated). -/
  pos : Bool

/-- Satisfaction of a `KromLit` under a relation valuation `R` and variable assignment `x`. -/
@[expose]
def KromLit.Realize {L : Language.{u, v}} {Var : Type} {arity : Var → ℕ} {β : Type w}
    {M : Type w'} [L.Structure M] (l : KromLit L arity β)
    (R : ∀ i : Var, Set (Fin (arity i) → M)) (x : β → M) : Prop :=
  if l.pos then l.atom.Realize R x else ¬ l.atom.Realize R x

theorem KromLit.realize_iff {L : Language.{u, v}} {Var : Type} {arity : Var → ℕ} {β : Type w}
    {M : Type w'} [L.Structure M] (l : KromLit L arity β)
    (R : ∀ i : Var, Set (Fin (arity i) → M)) (x : β → M) :
    l.Realize R x ↔ if l.pos then l.atom.Realize R x else ¬ l.atom.Realize R x := Iff.rfl

@[simp]
theorem KromLit.realize_pos {L : Language.{u, v}} {Var : Type} {arity : Var → ℕ} {β : Type w}
    {M : Type w'} [L.Structure M] (a : KromAtom L arity β)
    (R : ∀ i : Var, Set (Fin (arity i) → M)) (x : β → M) :
    ({ atom := a, pos := true } : KromLit L arity β).Realize R x ↔ a.Realize R x := Iff.rfl

@[simp]
theorem KromLit.realize_neg {L : Language.{u, v}} {Var : Type} {arity : Var → ℕ} {β : Type w}
    {M : Type w'} [L.Structure M] (a : KromAtom L arity β)
    (R : ∀ i : Var, Set (Fin (arity i) → M)) (x : β → M) :
    ({ atom := a, pos := false } : KromLit L arity β).Realize R x ↔ ¬ a.Realize R x := Iff.rfl

/-- Convert a `KromLit` to a first-order formula over `L.sum (ESO.varLanguage arity)`. -/
def KromLit.toFO {L : Language.{u, v}} {Var : Type} {arity : Var → ℕ} {β : Type w}
    (l : KromLit L arity β) : (L.sum (ESO.varLanguage arity)).Formula β :=
  let r : (L.sum (ESO.varLanguage arity)).Relations (arity l.atom.rel) :=
    Sum.inr (⟨l.atom.rel, rfl⟩ : (ESO.varLanguage arity).Relations _)
  let atomFO : (L.sum (ESO.varLanguage arity)).Formula β :=
    Relations.formula r
      (fun j => (LHom.sumInl : L →ᴸ L.sum (ESO.varLanguage arity)).onTerm (l.atom.args j))
  if l.pos then atomFO else ∼atomFO

theorem KromLit.realize_toFO {L : Language.{u, v}} {Var : Type} {arity : Var → ℕ}
    {β : Type w} {M : Type w'} [L.Structure M] (l : KromLit L arity β)
    (R : ∀ i : Var, Set (Fin (arity i) → M)) (x : β → M) :
    @Formula.Realize _ M (@Language.sumStructure _ _ M _ (ESO.varLanguage.structure R)) _
      l.toFO x ↔ l.Realize R x := by
  let _ := ESO.varLanguage.structure R
  let r : (L.sum (ESO.varLanguage arity)).Relations (arity l.atom.rel) :=
    Sum.inr (⟨l.atom.rel, rfl⟩ : (ESO.varLanguage arity).Relations _)
  have hatom : Formula.Realize
      (Relations.formula r
        (fun j => (LHom.sumInl : L →ᴸ L.sum (ESO.varLanguage arity)).onTerm (l.atom.args j)))
      x ↔ l.atom.Realize R x := by
    rw [Formula.realize_rel]
    simp only [KromAtom.Realize, LHom.realize_onTerm]
    rfl
  unfold toFO Realize
  cases l.pos
  · simp only [Bool.false_eq_true, ↓reduceIte, Formula.realize_not]
    exact not_congr hatom
  · simp only [↓reduceIte]
    exact hatom

/-- A second-order Krom clause `guard → ⋁ l ∈ lits, l` over `width` first-order variables, with
a quantifier-free `L`-formula guard and at most two second-order literals. -/
@[ext]
structure KromClause (L : Language.{u, v}) {Var : Type} (arity : Var → ℕ) (width : ℕ) where
  /-- Quantifier-free first-order guard formula (negated FO part of the clause). -/
  guard : L.Formula (Fin width)
  /-- Proof that the guard is quantifier-free. -/
  guard_isQF : guard.IsQF
  /-- The second-order literals of the clause (at most two). -/
  lits : List (KromLit L arity (Fin width))
  /-- Krom width bound: at most two second-order literals. -/
  lits_length_le : lits.length ≤ 2

/-- Satisfaction of a `KromClause` at relation valuation `R` and assignment `x`. -/
@[expose]
def KromClause.Realize {L : Language.{u, v}} {Var : Type} {arity : Var → ℕ} {width : ℕ}
    {M : Type w'} [L.Structure M] (c : KromClause L arity width)
    (R : ∀ i : Var, Set (Fin (arity i) → M)) (x : Fin width → M) : Prop :=
  c.guard.Realize x → ∃ l ∈ c.lits, l.Realize R x

theorem KromClause.realize_iff {L : Language.{u, v}} {Var : Type} {arity : Var → ℕ} {width : ℕ}
    {M : Type w'} [L.Structure M] (c : KromClause L arity width)
    (R : ∀ i : Var, Set (Fin (arity i) → M)) (x : Fin width → M) :
    c.Realize R x ↔ (c.guard.Realize x → ∃ l ∈ c.lits, l.Realize R x) := Iff.rfl

/-! ### General `SO-KROM` and existential `Σ¹_1-KROM` sentences -/

/-- Alternating second-order quantifier prefix for `SO-KROM` (`q = true` starts with `∃`,
`q = false` starts with `∀`). -/
inductive KromPrefix : Bool → ℕ → Type 1 where
  /-- Empty prefix. -/
  | nil {q : Bool} : KromPrefix q 0
  /-- One finite block of relation quantifiers followed by an alternating suffix. -/
  | cons {q : Bool} {k : ℕ} {Var : Type} [Finite Var] (arity : Var → ℕ)
      (rest : KromPrefix (!q) k) : KromPrefix q (k + 1)

namespace KromPrefix

/-- The combined type of all relation variables bound in a `KromPrefix`. -/
@[expose]
def Var : {q : Bool} → {k : ℕ} → KromPrefix q k → Type
  | _, _, .nil => Empty
  | _, _, @cons _ _ V _ _ rest => V ⊕ rest.Var

instance instFiniteVar {q : Bool} {k : ℕ} (p : KromPrefix q k) : Finite p.Var := by
  induction p with
  | nil => dsimp only [Var]; infer_instance
  | @cons _ _ V hfin _ rest ih => let _ := hfin; dsimp only [Var]; infer_instance

/-- The arity function on all relation variables bound in a `KromPrefix`. -/
@[expose]
def arity : {q : Bool} → {k : ℕ} → (p : KromPrefix q k) → p.Var → ℕ
  | _, _, .nil => Empty.elim
  | _, _, @cons _ _ _ _ ar rest => Sum.elim ar rest.arity

/-- Combine valuations on the head block and the tail of a `KromPrefix`. -/
@[expose]
def sumRel {V₁ V₂ : Type} {a₁ : V₁ → ℕ} {a₂ : V₂ → ℕ} {M : Type w}
    (R₁ : ∀ i : V₁, Set (Fin (a₁ i) → M)) (R₂ : ∀ j : V₂, Set (Fin (a₂ j) → M)) :
    ∀ s : V₁ ⊕ V₂, Set (Fin (Sum.elim a₁ a₂ s) → M)
  | .inl i => R₁ i
  | .inr j => R₂ j

@[simp]
theorem sumRel_inl {V₁ V₂ : Type} {a₁ : V₁ → ℕ} {a₂ : V₂ → ℕ} {M : Type w}
    (R₁ : ∀ i : V₁, Set (Fin (a₁ i) → M)) (R₂ : ∀ j : V₂, Set (Fin (a₂ j) → M)) (i : V₁) :
    sumRel R₁ R₂ (.inl i) = R₁ i := rfl

@[simp]
theorem sumRel_inr {V₁ V₂ : Type} {a₁ : V₁ → ℕ} {a₂ : V₂ → ℕ} {M : Type w}
    (R₁ : ∀ i : V₁, Set (Fin (a₁ i) → M)) (R₂ : ∀ j : V₂, Set (Fin (a₂ j) → M)) (j : V₂) :
    sumRel R₁ R₂ (.inr j) = R₂ j := rfl

/-- Evaluate a second-order prefix on a property of valuations over `M`. -/
@[expose]
def eval {M : Type w} : {q : Bool} → {k : ℕ} → (p : KromPrefix q k) →
    ((∀ i : p.Var, Set (Fin (p.arity i) → M)) → Prop) → Prop
  | _, _, .nil, P => P (fun i => i.elim)
  | true, _, @cons _ _ _ _ _ rest, P =>
      ∃ R, rest.eval fun R' => P (sumRel R R')
  | false, _, @cons _ _ _ _ _ rest, P =>
      ∀ R, rest.eval fun R' => P (sumRel R R')

@[simp]
theorem eval_nil {M : Type w} {q : Bool}
    (P : (∀ i : Empty, Set (Fin (Empty.elim i) → M)) → Prop) :
    (nil (q := q)).eval P ↔ P (fun i => i.elim) := Iff.rfl

theorem eval_cons_true {M : Type w} {k : ℕ} {V : Type} [Finite V] (ar : V → ℕ)
    (rest : KromPrefix false k)
    (P : (∀ i : V ⊕ rest.Var, Set (Fin (Sum.elim ar rest.arity i) → M)) → Prop) :
    (cons (q := true) ar rest).eval P ↔ ∃ R, rest.eval fun R' => P (sumRel R R') := Iff.rfl

theorem eval_cons_false {M : Type w} {k : ℕ} {V : Type} [Finite V] (ar : V → ℕ)
    (rest : KromPrefix true k)
    (P : (∀ i : V ⊕ rest.Var, Set (Fin (Sum.elim ar rest.arity i) → M)) → Prop) :
    (cons (q := false) ar rest).eval P ↔ ∀ R, rest.eval fun R' => P (sumRel R R') := Iff.rfl

theorem eval_congr {M : Type w} {q : Bool} {k : ℕ} (p : KromPrefix q k)
    {P Q : (∀ i : p.Var, Set (Fin (p.arity i) → M)) → Prop} (h : ∀ R, P R ↔ Q R) :
    p.eval P ↔ p.eval Q := by
  induction p with
  | nil => exact h _
  | @cons q' _ _ _ _ _ ih =>
    cases q'
    · exact forall_congr' fun R => ih fun R' => h _
    · exact exists_congr fun R => ih fun R' => h _

end KromPrefix

/-- A general prenex second-order Krom sentence (`SO-KROM`) with prefix `prefix_` and universal
first-order matrix `∀ x : Fin width, ⋀ c ∈ clauses, c`. -/
structure KromSentence (q : Bool) (k : ℕ) (L : Language.{u, v}) where
  /-- The alternating second-order quantifier prefix. -/
  prefix_ : KromPrefix q k
  /-- The number of universally quantified first-order variables. -/
  width : ℕ
  /-- The conjunction of Krom clauses. -/
  clauses : List (KromClause L prefix_.arity width)

/-- Satisfaction of a `KromSentence` in a structure `M`. -/
@[expose]
def KromSentence.Realize {q : Bool} {k : ℕ} {L : Language.{u, v}}
    (Φ : KromSentence q k L) (M : Type w) [L.Structure M] : Prop :=
  Φ.prefix_.eval fun R => ∀ c ∈ Φ.clauses, ∀ x : Fin Φ.width → M, c.Realize R x

theorem KromSentence.realize_iff {q : Bool} {k : ℕ} {L : Language.{u, v}}
    (Φ : KromSentence q k L) (M : Type w) [L.Structure M] :
    Φ.Realize M ↔ Φ.prefix_.eval fun R => ∀ c ∈ Φ.clauses, ∀ x : Fin Φ.width → M, c.Realize R x :=
  Iff.rfl

/-- An existential second-order Krom sentence (`Σ¹_1-KROM`): `∃ R ∀ x, ⋀ c ∈ clauses, c`. -/
structure ESOKromSentence (L : Language.{u, v}) where
  /-- Finite type indexing the existentially quantified relation variables. -/
  Var : Type
  /-- Finiteness of the relation variable index type. -/
  varFinite : Finite Var
  /-- Arity of each relation variable. -/
  arity : Var → ℕ
  /-- Number of universally quantified first-order variables. -/
  width : ℕ
  /-- Conjunction of Krom clauses. -/
  clauses : List (KromClause L arity width)

attribute [instance] ESOKromSentence.varFinite

/-- Satisfaction of an `ESOKromSentence` in a structure `M`. -/
@[expose]
def ESOKromSentence.Realize {L : Language.{u, v}} (Φ : ESOKromSentence L)
    (M : Type w) [L.Structure M] : Prop :=
  ∃ R : ∀ i : Φ.Var, Set (Fin (Φ.arity i) → M),
    ∀ c ∈ Φ.clauses, ∀ x : Fin Φ.width → M, c.Realize R x

theorem ESOKromSentence.realize_iff {L : Language.{u, v}} (Φ : ESOKromSentence L)
    (M : Type w) [L.Structure M] :
    Φ.Realize M ↔
      ∃ R : ∀ i : Φ.Var, Set (Fin (Φ.arity i) → M),
        ∀ c ∈ Φ.clauses, ∀ x : Fin Φ.width → M, c.Realize R x := Iff.rfl

/-- Convert an `ESOKromSentence` into a `KromSentence true 1 L`. -/
def ESOKromSentence.toKromSentence {L : Language.{u, v}} (Φ : ESOKromSentence L) :
    KromSentence true 1 L where
  prefix_ := .cons Φ.arity .nil
  width := Φ.width
  clauses := Φ.clauses.map fun c =>
    { guard := c.guard
      guard_isQF := c.guard_isQF
      lits := c.lits.map fun l =>
        { atom := { rel := Sum.inl l.atom.rel, args := l.atom.args }, pos := l.pos }
      lits_length_le := by simpa using c.lits_length_le }

theorem ESOKromSentence.realize_toKromSentence {L : Language.{u, v}} (Φ : ESOKromSentence L)
    (M : Type w) [L.Structure M] : Φ.toKromSentence.Realize M ↔ Φ.Realize M := by
  unfold KromSentence.Realize ESOKromSentence.Realize toKromSentence KromPrefix.eval
  constructor
  · rintro ⟨R, hR⟩
    refine ⟨R, fun c hc x hguard => ?_⟩
    obtain ⟨l', hl', hl'sat⟩ := hR _ (List.mem_map_of_mem hc) x hguard
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hl'
    exact ⟨l, hl, hl'sat⟩
  · rintro ⟨R, hR⟩
    refine ⟨R, fun c' hc' x hguard => ?_⟩
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hc'
    obtain ⟨l, hl, hlsat⟩ := hR c hc x hguard
    exact ⟨{ atom := { rel := Sum.inl l.atom.rel, args := l.atom.args }, pos := l.pos },
      List.mem_map_of_mem hl, hlsat⟩

/-- Ordered definability by an existential second-order Krom sentence over
`L.sum FO.Ordered.qfNumericLanguage` (with `≤`, successor, `0`, `max`, and no `BIT`). -/
@[expose]
def QFOrderedKromDefinable {L : Language} (K : FO.Ordered.Query L) : Prop :=
  ∃ Φ : ESOKromSentence (L.sum FO.Ordered.qfNumericLanguage),
    ∀ M : FO.Ordered.Structure L, M ∈ K ↔ Φ.Realize M

/-! ### Conversion to `ESO.Sentence` and `PrenexSentence` -/

private noncomputable def listAndFO {L : Language.{u, v}} {α : Type w} :
    List (L.Formula α) → L.Formula α
  | [] => ⊤
  | φ :: φs => φ ⊓ listAndFO φs

private theorem realize_listAndFO {L : Language.{u, v}} {α : Type w} {M : Type w'}
    [L.Structure M] (φs : List (L.Formula α)) (x : α → M) :
    (listAndFO φs).Realize x ↔ ∀ φ ∈ φs, φ.Realize x := by
  induction φs with
  | nil => simp [listAndFO]
  | cons φ φs ih => simp [listAndFO, ih]

private noncomputable def listOrFO {L : Language.{u, v}} {α : Type w} :
    List (L.Formula α) → L.Formula α
  | [] => ⊥
  | φ :: φs => φ ⊔ listOrFO φs

private theorem realize_listOrFO {L : Language.{u, v}} {α : Type w} {M : Type w'}
    [L.Structure M] (φs : List (L.Formula α)) (x : α → M) :
    (listOrFO φs).Realize x ↔ ∃ φ ∈ φs, φ.Realize x := by
  induction φs with
  | nil => simp [listOrFO]
  | cons φ φs ih => simp [listOrFO, ih]

/-- First-order formula corresponding to a `KromClause`. -/
noncomputable def KromClause.toFO {L : Language.{u, v}} {Var : Type} {arity : Var → ℕ}
    {width : ℕ} (c : KromClause L arity width) :
    (L.sum (ESO.varLanguage arity)).Formula (Fin width) :=
  ((LHom.sumInl : L →ᴸ L.sum (ESO.varLanguage arity)).onFormula c.guard).imp
    (listOrFO (c.lits.map KromLit.toFO))

theorem KromClause.realize_toFO {L : Language.{u, v}} {Var : Type} {arity : Var → ℕ}
    {width : ℕ} {M : Type w'} [L.Structure M] (c : KromClause L arity width)
    (R : ∀ i : Var, Set (Fin (arity i) → M)) (x : Fin width → M) :
    @Formula.Realize _ M (@Language.sumStructure _ _ M _ (ESO.varLanguage.structure R)) _
      c.toFO x ↔ c.Realize R x := by
  let _ := ESO.varLanguage.structure R
  simp only [toFO, Realize, Formula.realize_imp, LHom.realize_onFormula, realize_listOrFO,
    List.mem_map]
  refine imp_congr_right fun _ => ?_
  constructor
  · rintro ⟨_, ⟨l, hl, rfl⟩, hsat⟩
    exact ⟨l, hl, (l.realize_toFO R x).mp hsat⟩
  · rintro ⟨l, hl, hsat⟩
    exact ⟨l.toFO, ⟨l, hl, rfl⟩, (l.realize_toFO R x).mpr hsat⟩

/-- Embed an `ESOKromSentence` into `Cslib.Logic.ESO.Sentence`. -/
noncomputable def ESOKromSentence.toESO {L : Language.{u, v}} (Φ : ESOKromSentence L) :
    ESO.Sentence L where
  Var := Φ.Var
  arity := Φ.arity
  matrix := Formula.iAlls (Fin Φ.width)
    ((listAndFO (Φ.clauses.map KromClause.toFO)).relabel Sum.inr)

theorem ESOKromSentence.realize_toESO {L : Language.{u, v}} (Φ : ESOKromSentence L)
    (M : Type w) [L.Structure M] : Φ.toESO.Realize M ↔ Φ.Realize M := by
  unfold ESO.Sentence.Realize Realize toESO
  refine exists_congr fun R => ?_
  let _ := ESO.varLanguage.structure R
  simp only [Sentence.Realize, Formula.realize_iAlls, Formula.realize_relabel, Sum.elim_comp_inr,
    realize_listAndFO, List.mem_map]
  constructor
  · intro h c hc x
    exact (c.realize_toFO R x).mp (h x c.toFO ⟨c, hc, rfl⟩)
  · rintro h x _ ⟨c, hc, rfl⟩
    exact (c.realize_toFO R x).mpr (h c hc x)

/-! ### Substructure closure of `SO-KROM` -/

private theorem term_realize_embedding {L : Language.{u, v}} {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] (f : M ↪[L] N) {β : Type*} (t : L.Term β) (x : β → M) :
    t.realize (f ∘ x) = f (t.realize x) := by
  induction t with
  | var _ => rfl
  | func fn ts ih =>
    simp only [Term.realize, f.map_fun]
    congr 1
    funext j
    exact ih j

private theorem isQF_realize_embedding {L : Language.{u, v}} {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] (f : M ↪[L] N) {α : Type*} {m : ℕ}
    {φ : L.BoundedFormula α m} (h : φ.IsQF) (v : α → M) (xs : Fin m → M) :
    φ.Realize (f ∘ v) (f ∘ xs) ↔ φ.Realize v xs := by
  induction h with
  | falsum => rfl
  | of_isAtomic ha =>
    cases ha with
    | equal t₁ t₂ =>
      have hcomp : Sum.elim (f ∘ v) (f ∘ xs) = f ∘ Sum.elim v xs := by
        funext s; cases s <;> rfl
      change Term.realize (Sum.elim (f ∘ v) (f ∘ xs)) t₁ =
          Term.realize (Sum.elim (f ∘ v) (f ∘ xs)) t₂ ↔ _
      rw [hcomp, term_realize_embedding, term_realize_embedding]
      exact f.injective.eq_iff
    | rel r ts =>
      have hcomp : Sum.elim (f ∘ v) (f ∘ xs) = f ∘ Sum.elim v xs := by
        funext s; cases s <;> rfl
      simp only [BoundedFormula.realize_rel, hcomp, term_realize_embedding]
      exact f.map_rel r (fun i => (ts i).realize (Sum.elim v xs))
  | imp _ _ ih₁ ih₂ => exact imp_congr ih₁ ih₂

private theorem kromPrefix_eval_downward {M : Type w} {N : Type w'} (f : M → N)
    (hf : Function.Injective f) :
    ∀ {q : Bool} {k : ℕ} (p : KromPrefix q k)
      {PM : (∀ i : p.Var, Set (Fin (p.arity i) → M)) → Prop}
      {PN : (∀ i : p.Var, Set (Fin (p.arity i) → N)) → Prop},
      (∀ RN, PN RN → PM (fun i => {u | f ∘ u ∈ RN i})) →
      p.eval PN → p.eval PM
  | _, _, .nil, _, _, himp, hN => by
    dsimp only [KromPrefix.eval] at hN ⊢
    have hEq : (fun i : Empty => {u : Fin (Empty.elim i) → M | f ∘ u ∈ (i.elim : Set _)}) =
        fun i => i.elim := funext fun i => i.elim
    exact hEq ▸ himp _ hN
  | true, _, @KromPrefix.cons _ _ _ _ ar rest, _, _, himp, hN => by
    obtain ⟨RN, hRN⟩ := hN
    exact ⟨fun i => {u | f ∘ u ∈ RN i},
      kromPrefix_eval_downward f hf rest (fun RN' h => by
        have hEq : (fun i => {u | f ∘ u ∈ KromPrefix.sumRel RN RN' i}) =
            KromPrefix.sumRel (fun j => {u | f ∘ u ∈ RN j}) (fun j => {u | f ∘ u ∈ RN' j}) := by
          funext s; cases s <;> rfl
        exact hEq ▸ himp (KromPrefix.sumRel RN RN') h) hRN⟩
  | false, _, @KromPrefix.cons _ _ _ _ ar rest, _, _, himp, hN => fun RM => by
    let RN : ∀ i, Set (Fin (ar i) → N) := fun i => {v | ∃ u, f ∘ u = v ∧ u ∈ RM i}
    have hres : (fun i => {u | f ∘ u ∈ RN i}) = RM := by
      funext i; ext u
      simp only [RN, Set.mem_ofPred_eq]
      exact ⟨fun ⟨u', hu', hmem⟩ => (funext fun j => hf (congrFun hu' j)) ▸ hmem,
        fun hu => ⟨u, rfl, hu⟩⟩
    exact kromPrefix_eval_downward f hf rest (fun RN' h => by
      have hEq : (fun i => {u | f ∘ u ∈ KromPrefix.sumRel RN RN' i}) =
          KromPrefix.sumRel RM (fun j => {u | f ∘ u ∈ RN' j}) := by
        funext s
        cases s with
        | inl i => exact congrFun hres i
        | inr _ => rfl
      exact hEq ▸ himp (KromPrefix.sumRel RN RN') h) (hN RN)

/-- **Substructure closure of `SO-KROM`** (Grädel 1992): every `SO-KROM` sentence is preserved
along arbitrary `L`-embeddings (in particular, substructures). -/
theorem KromSentence.realize_of_embedding {q : Bool} {k : ℕ} {L : Language.{u, v}}
    (Φ : KromSentence q k L) {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N]
    (f : M ↪[L] N) (hN : Φ.Realize N) : Φ.Realize M := by
  refine kromPrefix_eval_downward f f.injective Φ.prefix_ (fun RN hRN c hc x hguard => ?_) hN
  have hgN : c.guard.Realize (f ∘ x) := by
    have h := isQF_realize_embedding f c.guard_isQF x default
    have hdef : (f ∘ (default : Fin 0 → M)) = default := funext fun j => j.elim0
    rw [hdef] at h
    exact h.mpr hguard
  obtain ⟨l, hl, hlsat⟩ := hRN c hc (f ∘ x) hgN
  refine ⟨l, hl, ?_⟩
  have hatom : l.atom.Realize (fun i => {u | f ∘ u ∈ RN i}) x ↔ l.atom.Realize RN (f ∘ x) := by
    simp only [KromAtom.Realize, Set.mem_ofPred_eq]
    have hcomp : (fun j => (l.atom.args j).realize (f ∘ x)) =
        f ∘ fun j => (l.atom.args j).realize x := funext fun j => term_realize_embedding f _ x
    rw [hcomp]
  cases hpos : l.pos <;>
    simp only [KromLit.Realize, hpos, Bool.false_eq_true, ↓reduceIte, hatom] at hlsat ⊢ <;>
    exact hlsat

/-! ### Unfolding `L.sum qfNumericLanguage` into `FO.Ordered.language L` -/

private def qfOrderedToNumericFun (L : Language) :
    ∀ {m : ℕ}, (L.sum FO.Ordered.qfNumericLanguage).Functions m →
      (FO.Ordered.language L).Term (Fin m)
  | _, .inl f => Functions.term (.inl f)
  | _, .inr (.inl .zero) => FO.Ordered.zero L
  | _, .inr (.inl .max) => FO.Ordered.max L
  | _, .inr (.inr e) => Empty.elim e

private noncomputable def qfOrderedToNumericRel (L : Language) :
    ∀ {m : ℕ}, (L.sum FO.Ordered.qfNumericLanguage).Relations m →
      (FO.Ordered.language L).Formula (Fin m)
  | _, .inl r => Relations.formula (.inl r) Term.var
  | _, .inr (.inl .le) => FO.Ordered.le L (.var 0) (.var 1)
  | _, .inr (.inr .succ) =>
      (LHom.sumInr : FO.Ordered.numericLanguage →ᴸ FO.Ordered.language L).onFormula
        FO.Ordered.numericSuccessor

private def qfOrderedToNumericTerm {L : Language} {α : Type*}
    (t : (L.sum FO.Ordered.qfNumericLanguage).Term α) : (FO.Ordered.language L).Term α :=
  t.substFunc (qfOrderedToNumericFun L)

private noncomputable def qfOrderedToNumeric {L : Language} {α : Type*}
    (φ : (L.sum FO.Ordered.qfNumericLanguage).Formula α) : (FO.Ordered.language L).Formula α :=
  FO.unfoldSymbols (qfOrderedToNumericFun L) (qfOrderedToNumericRel L) φ

private theorem realize_qfOrderedToNumericFun {L : Language} {n : ℕ} [Fact (2 ≤ n)]
    [L.Structure (Fin n)] {m : ℕ}
    (f : (L.sum FO.Ordered.qfNumericLanguage).Functions m) (x : Fin m → Fin n) :
    (qfOrderedToNumericFun L f).realize x = funMap f x := by
  rcases f with f | (f | f)
  · rfl
  · cases f with
    | zero =>
      have hx : x = Fin.elim0 := funext fun i => i.elim0
      subst hx
      apply Fin.ext
      rw [qfOrderedToNumericFun, FO.Ordered.realize_zero_val]
      have h := FO.Ordered.QFNumeric.realize_zero_val (α := Fin 0) (n := n) Fin.elim0
      rw [FO.Ordered.QFNumeric.zero_eq] at h
      exact h.symm
    | max =>
      have hx : x = Fin.elim0 := funext fun i => i.elim0
      subst hx
      apply Fin.ext
      rw [qfOrderedToNumericFun, FO.Ordered.realize_max_val]
      have h := FO.Ordered.QFNumeric.realize_max_val (α := Fin 0) (n := n) Fin.elim0
      rw [FO.Ordered.QFNumeric.max_eq] at h
      exact h.symm
  · exact Empty.elim f

private theorem realize_qfOrderedToNumericRel {L : Language} {n : ℕ} [Fact (2 ≤ n)]
    [L.Structure (Fin n)] {m : ℕ}
    (R : (L.sum FO.Ordered.qfNumericLanguage).Relations m) (x : Fin m → Fin n) :
    (qfOrderedToNumericRel L R).Realize x ↔ RelMap R x := by
  rcases R with R | (R | R)
  · exact Formula.realize_rel
  · cases R
    rw [qfOrderedToNumericRel, FO.Ordered.realize_le, Term.realize_var, Term.realize_var]
    have h := FO.Ordered.QFNumeric.realize_boundedFormula_le (n := n) (fun i => .var (.inl i)) x
    have hrel : Formula.Realize
        (Relations.boundedFormula (L := FO.Ordered.qfNumericLanguage)
          (Sum.inl FO.Ordered.EndpointRelation.le) (fun i => .var (.inl i))) x ↔
        RelMap (L := L.sum FO.Ordered.qfNumericLanguage)
          (Sum.inr (Sum.inl FO.Ordered.EndpointRelation.le)) x :=
      BoundedFormula.realize_rel (L := FO.Ordered.qfNumericLanguage)
    exact show x 0 ≤ x 1 ↔ _ from (h.symm.trans hrel)
  · cases R
    rw [qfOrderedToNumericRel, LHom.realize_onFormula, FO.Ordered.realize_numericSuccessor]
    exact eq_comm

private theorem realize_qfOrderedToNumericTerm {L : Language} {α : Type*} {n : ℕ} [Fact (2 ≤ n)]
    [L.Structure (Fin n)] (t : (L.sum FO.Ordered.qfNumericLanguage).Term α) (x : α → Fin n) :
    (qfOrderedToNumericTerm t).realize x = t.realize x :=
  Term.realize_substFunc (fun g y => (realize_qfOrderedToNumericFun g y).symm) x t

private theorem realize_qfOrderedToNumeric_formula {L : Language} {α : Type*} {n : ℕ}
    [Fact (2 ≤ n)] [L.Structure (Fin n)] (φ : (L.sum FO.Ordered.qfNumericLanguage).Formula α)
    (x : α → Fin n) :
    (qfOrderedToNumeric φ).Realize x ↔ φ.Realize x :=
  FO.realize_unfoldSymbols_formula realize_qfOrderedToNumericFun realize_qfOrderedToNumericRel φ x

/-! ### Grounding and `FO(TC)` upper bound (`Σ¹_1-KROM ⊆ NL`) -/

section UpperBound

variable {L : Language}

private abbrev GroundVar (Φ : ESOKromSentence (L.sum FO.Ordered.qfNumericLanguage)) (n : ℕ) :=
  Σ r : Φ.Var, Fin (Φ.arity r) → Fin n

private noncomputable def groundClause {Φ : ESOKromSentence (L.sum FO.Ordered.qfNumericLanguage)}
    {n : ℕ} [Fact (2 ≤ n)] [L.Structure (Fin n)]
    (c : KromClause (L.sum FO.Ordered.qfNumericLanguage) Φ.arity Φ.width)
    (x : Fin Φ.width → Fin n) : Clause (GroundVar Φ n) :=
  c.lits.map fun l => (⟨l.atom.rel, fun j => (l.atom.args j).realize x⟩, l.pos)

private def matchesPrefix {w p : ℕ} (hp : p ≤ w) {α : Type*} (x : Fin w → α) (y : Fin p → α) :
    Prop :=
  ∀ j : Fin p, x ⟨j.val, lt_of_lt_of_le j.isLt hp⟩ = y j

private noncomputable def groundCNF (Φ : ESOKromSentence (L.sum FO.Ordered.qfNumericLanguage))
    (M : FO.Ordered.Structure L) {p : ℕ} (hp : p ≤ Φ.width) (y : Fin p → Fin M.size) :
    CNF (GroundVar Φ M.size) := by
  classical
  exact Φ.clauses.flatMap fun c =>
    (Finset.univ.toList.filter fun x : Fin Φ.width → Fin M.size =>
      decide (matchesPrefix hp x y ∧ c.guard.Realize x)).map (groundClause c)

private theorem mem_groundCNF_iff (Φ : ESOKromSentence (L.sum FO.Ordered.qfNumericLanguage))
    (M : FO.Ordered.Structure L) {p : ℕ} (hp : p ≤ Φ.width) (y : Fin p → Fin M.size)
    (cl : Clause (GroundVar Φ M.size)) :
    cl ∈ groundCNF Φ M hp y ↔
      ∃ c ∈ Φ.clauses, ∃ x : Fin Φ.width → Fin M.size,
        matchesPrefix hp x y ∧ c.guard.Realize x ∧ groundClause c x = cl := by
  classical
  simp only [groundCNF, List.mem_flatMap, List.mem_map, List.mem_filter, Finset.mem_toList,
    Finset.mem_univ, true_and, decide_eq_true_eq]
  constructor
  · rintro ⟨c, hc, x, ⟨hpre, hx⟩, rfl⟩; exact ⟨c, hc, x, hpre, hx, rfl⟩
  · rintro ⟨c, hc, x, hpre, hx, rfl⟩; exact ⟨c, hc, x, ⟨hpre, hx⟩, rfl⟩

private theorem groundCNF_width_le_two (Φ : ESOKromSentence (L.sum FO.Ordered.qfNumericLanguage))
    (M : FO.Ordered.Structure L) {p : ℕ} (hp : p ≤ Φ.width) (y : Fin p → Fin M.size) :
    ∀ cl ∈ groundCNF Φ M hp y, cl.length ≤ 2 := by
  intro cl hcl
  obtain ⟨c, _, _, _, _, rfl⟩ := (mem_groundCNF_iff Φ M hp y cl).mp hcl
  simpa [groundClause] using c.lits_length_le

private theorem realize_iff_groundCNF_satisfiable
    (Φ : ESOKromSentence (L.sum FO.Ordered.qfNumericLanguage)) (M : FO.Ordered.Structure L)
    {p : ℕ} (hp : p ≤ Φ.width) (y : Fin p → Fin M.size) :
    (∃ R : ∀ i : Φ.Var, Set (Fin (Φ.arity i) → Fin M.size),
      ∀ c ∈ Φ.clauses, ∀ x : Fin Φ.width → Fin M.size, matchesPrefix hp x y → c.Realize R x) ↔
      (groundCNF Φ M hp y).Satisfiable := by
  classical
  constructor
  · rintro ⟨R, hR⟩
    refine ⟨fun v => decide (v.2 ∈ R v.1), (CNF.eval_eq_true_iff _ _).mpr fun cl hcl => ?_⟩
    obtain ⟨c, hc, x, hpre, hx, rfl⟩ := (mem_groundCNF_iff Φ M hp y cl).mp hcl
    obtain ⟨l, hl, hlsat⟩ := hR c hc x hpre hx
    refine (Clause.eval_eq_true_iff _ _).mpr ⟨(⟨l.atom.rel, fun j => (l.atom.args j).realize x⟩,
      l.pos), List.mem_map_of_mem hl, ?_⟩
    unfold KromLit.Realize KromAtom.Realize at hlsat
    cases h : l.pos <;> simp_all
  · rintro ⟨σ, hσ⟩
    refine ⟨fun r => {u | σ ⟨r, u⟩ = true}, fun c hc x hpre hx => ?_⟩
    have hmem : groundClause c x ∈ groundCNF Φ M hp y :=
      (mem_groundCNF_iff Φ M hp y _).mpr ⟨c, hc, x, hpre, hx, rfl⟩
    obtain ⟨m, hm, hmσ⟩ := (Clause.eval_eq_true_iff σ _).mp
      ((CNF.eval_eq_true_iff σ _).mp hσ _ hmem)
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hm
    refine ⟨l, hl, ?_⟩
    unfold KromLit.Realize KromAtom.Realize
    cases h : l.pos <;> simp_all

private theorem groundCNF_implies_iff (Φ : ESOKromSentence (L.sum FO.Ordered.qfNumericLanguage))
    (M : FO.Ordered.Structure L) {p : ℕ} (hp : p ≤ Φ.width) (y : Fin p → Fin M.size)
    (ℓ₁ ℓ₂ : Literal (GroundVar Φ M.size)) :
    (groundCNF Φ M hp y).Implies ℓ₁ ℓ₂ ↔
      ∃ c ∈ Φ.clauses, ∃ x : Fin Φ.width → Fin M.size,
        matchesPrefix hp x y ∧ c.guard.Realize x ∧
        match c.lits with
        | [] => False
        | [l] =>
            let m : Literal (GroundVar Φ M.size) :=
              (⟨l.atom.rel, fun j => (l.atom.args j).realize x⟩, l.pos)
            ℓ₁ = m.negate ∧ ℓ₂ = m
        | [l₁, l₂] =>
            let m₁ : Literal (GroundVar Φ M.size) :=
              (⟨l₁.atom.rel, fun j => (l₁.atom.args j).realize x⟩, l₁.pos)
            let m₂ : Literal (GroundVar Φ M.size) :=
              (⟨l₂.atom.rel, fun j => (l₂.atom.args j).realize x⟩, l₂.pos)
            (ℓ₁ = m₁.negate ∧ ℓ₂ = m₂) ∨ (ℓ₁ = m₂.negate ∧ ℓ₂ = m₁)
        | _ :: _ :: _ :: _ => False := by
  have hneg_neg : ∀ ℓ : Literal (GroundVar Φ M.size), ℓ.negate.negate = ℓ :=
    fun ⟨_, b⟩ => by cases b <;> rfl
  constructor
  · rintro ⟨cl, hcl, h1, h2, hall⟩
    obtain ⟨c, hc, x, hpre, hx, rfl⟩ := (mem_groundCNF_iff Φ M hp y cl).mp hcl
    refine ⟨c, hc, x, hpre, hx, ?_⟩
    have hlen := c.lits_length_le
    rcases hlits : c.lits with _ | ⟨l₁, _ | ⟨l₂, _ | ⟨_, _⟩⟩⟩
    · simp [groundClause, hlits] at h1
    · simp only [groundClause, hlits, List.map_cons, List.map_nil, List.mem_singleton] at h1 h2
      exact ⟨by rw [← h1, hneg_neg], h2⟩
    · simp only [groundClause, hlits, List.map_cons, List.map_nil, List.mem_cons,
        List.not_mem_nil, or_false] at h1 h2 hall
      rcases h1 with h1 | h1
      · rcases h2 with h2 | h2
        · have hother := hall _ (Or.inr rfl)
          rcases hother with hother | hother
          · exact Or.inl ⟨by rw [← h1, hneg_neg], h2.trans (h1.symm.trans hother.symm)⟩
          · exact Or.inl ⟨by rw [← h1, hneg_neg], hother.symm⟩
        · exact Or.inl ⟨by rw [← h1, hneg_neg], h2⟩
      · rcases h2 with h2 | h2
        · exact Or.inr ⟨by rw [← h1, hneg_neg], h2⟩
        · have hother := hall _ (Or.inl rfl)
          rcases hother with hother | hother
          · exact Or.inr ⟨by rw [← h1, hneg_neg], h2.trans (h1.symm.trans hother.symm)⟩
          · exact Or.inr ⟨by rw [← h1, hneg_neg], hother.symm⟩
    · simp [hlits] at hlen
  · rintro ⟨c, hc, x, hpre, hx, hmatch⟩
    refine ⟨groundClause c x, (mem_groundCNF_iff Φ M hp y _).mpr ⟨c, hc, x, hpre, hx, rfl⟩, ?_⟩
    rcases hlits : c.lits with _ | ⟨l₁, _ | ⟨l₂, _ | ⟨_, _⟩⟩⟩
    · simp [hlits] at hmatch
    · simp only [hlits] at hmatch
      rcases hmatch with ⟨rfl, rfl⟩
      simp [groundClause, hlits, hneg_neg]
    · simp only [hlits] at hmatch
      rcases hmatch with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        simp [groundClause, hlits, hneg_neg, or_comm]
    · simp [hlits] at hmatch

/-- One-hot + polarity + padded-argument tuple encoding of a ground literal into `Fin W → Fin n`. -/
private noncomputable def kromLitWidth
    (Φ : ESOKromSentence (L.sum FO.Ordered.qfNumericLanguage)) : ℕ :=
  let m := Nat.card Φ.Var
  let eVar : Φ.Var ≃ Fin m := Finite.equivFin Φ.Var
  m + 1 + Finset.univ.sup (fun i : Fin m => Φ.arity (eVar.symm i))

private noncomputable def encodeLitVal
    (Φ : ESOKromSentence (L.sum FO.Ordered.qfNumericLanguage)) {n : ℕ} [Fact (2 ≤ n)]
    (ℓ : Literal (GroundVar Φ n)) : Fin (kromLitWidth Φ) → Fin n :=
  let m := Nat.card Φ.Var
  let eVar : Φ.Var ≃ Fin m := Finite.equivFin Φ.Var
  let z : Fin n := ⟨0, by have := (Fact.out : 2 ≤ n); omega⟩
  let mx : Fin n := ⟨n - 1, by have := (Fact.out : 2 ≤ n); omega⟩
  fun j =>
    if j.val < m then
      if j.val = (eVar ℓ.1.1).val then mx else z
    else if j.val = m then
      if ℓ.2 then mx else z
    else
      if hd : j.val - (m + 1) < Φ.arity ℓ.1.1 then ℓ.1.2 ⟨j.val - (m + 1), hd⟩ else z

private theorem encodeLitVal_injective
    (Φ : ESOKromSentence (L.sum FO.Ordered.qfNumericLanguage)) {n : ℕ} [Fact (2 ≤ n)] :
    Function.Injective (encodeLitVal Φ (n := n)) := by
  intro ℓ₁ ℓ₂ h
  have hn : 2 ≤ n := Fact.out
  let m := Nat.card Φ.Var
  let eVar : Φ.Var ≃ Fin m := Finite.equivFin Φ.Var
  let A := Finset.univ.sup (fun i : Fin m => Φ.arity (eVar.symm i))
  have hrel : ℓ₁.1.1 = ℓ₂.1.1 := by
    have hj := congrArg Fin.val (congrFun h ⟨(eVar ℓ₁.1.1).val, by
      change (eVar ℓ₁.1.1).val < m + 1 + A; have := (eVar ℓ₁.1.1).isLt; omega⟩)
    have hlt : (Finite.equivFin Φ.Var ℓ₁.1.1).val < Nat.card Φ.Var :=
      (Finite.equivFin Φ.Var ℓ₁.1.1).isLt
    dsimp only [encodeLitVal, eVar] at hj
    simp only [hlt, ↓reduceIte] at hj
    split_ifs at hj with heq
    · exact (Finite.equivFin Φ.Var).injective (Fin.ext heq)
    · dsimp only at hj; omega
  rcases ℓ₁ with ⟨⟨r₁, u₁⟩, b₁⟩
  rcases ℓ₂ with ⟨⟨r₂, u₂⟩, b₂⟩
  dsimp only at hrel
  subst hrel
  have hpol : b₁ = b₂ := by
    have hj := congrArg Fin.val (congrFun h ⟨m, by
      change m < m + 1 + A; omega⟩)
    have hlt : ¬ (Nat.card Φ.Var < Nat.card Φ.Var) := lt_irrefl _
    dsimp only [encodeLitVal, m] at hj
    simp only [hlt, ↓reduceIte] at hj
    cases b₁ <;> cases b₂ <;> simp only [↓reduceIte, Bool.false_eq_true] at hj ⊢ <;> omega
  subst hpol
  have hargs : u₁ = u₂ := by
    funext k
    have hkA : k.val < A := by
      have hle : Φ.arity r₁ ≤ A := by
        simpa [A] using Finset.le_sup (f := fun i : Fin m => Φ.arity (eVar.symm i))
          (Finset.mem_univ (eVar r₁))
      exact lt_of_lt_of_le k.isLt hle
    have hj := congrFun h ⟨m + 1 + k.val, by
      change m + 1 + k.val < m + 1 + A; omega⟩
    have hlt1 : ¬ (m + 1 + k.val < Nat.card Φ.Var) := by dsimp only [m]; omega
    have hne1 : ¬ (m + 1 + k.val = Nat.card Φ.Var) := by dsimp only [m]; omega
    have hsub : m + 1 + k.val - (Nat.card Φ.Var + 1) = k.val := by dsimp only [m]; omega
    change (if m + 1 + k.val < Nat.card Φ.Var then _ else
        if m + 1 + k.val = Nat.card Φ.Var then _ else
        if hd : m + 1 + k.val - (Nat.card Φ.Var + 1) < Φ.arity r₁ then
          u₁ ⟨m + 1 + k.val - (Nat.card Φ.Var + 1), hd⟩ else _) =
      (if m + 1 + k.val < Nat.card Φ.Var then _ else
        if m + 1 + k.val = Nat.card Φ.Var then _ else
        if hd : m + 1 + k.val - (Nat.card Φ.Var + 1) < Φ.arity r₁ then
          u₂ ⟨m + 1 + k.val - (Nat.card Φ.Var + 1), hd⟩ else _) at hj
    simp only [hlt1, hne1, ↓reduceIte, hsub, k.isLt, ↓reduceDIte, Fin.eta] at hj
    exact hj
  subst hargs
  rfl

private noncomputable def encodeLitTerm
    (Φ : ESOKromSentence (L.sum FO.Ordered.qfNumericLanguage)) {α : Type*}
    (r : Φ.Var) (pos : Bool) (args : Fin (Φ.arity r) → (FO.Ordered.language L).Term α) :
    Fin (kromLitWidth Φ) → (FO.Ordered.language L).Term α :=
  let m := Nat.card Φ.Var
  let eVar : Φ.Var ≃ Fin m := Finite.equivFin Φ.Var
  fun j =>
    if j.val < m then
      if j.val = (eVar r).val then FO.Ordered.max L else FO.Ordered.zero L
    else if j.val = m then
      if pos then FO.Ordered.max L else FO.Ordered.zero L
    else
      if hd : j.val - (m + 1) < Φ.arity r then args ⟨j.val - (m + 1), hd⟩ else FO.Ordered.zero L

private theorem realize_encodeLitTerm
    (Φ : ESOKromSentence (L.sum FO.Ordered.qfNumericLanguage)) {α : Type*}
    {n : ℕ} [Fact (2 ≤ n)] [L.Structure (Fin n)]
    (r : Φ.Var) (pos : Bool) (args : Fin (Φ.arity r) → (FO.Ordered.language L).Term α)
    (v : α → Fin n) :
    (fun j => (encodeLitTerm Φ r pos args j).realize v) =
      encodeLitVal Φ (⟨r, fun k => (args k).realize v⟩, pos) := by
  funext j
  simp only [encodeLitTerm, encodeLitVal]
  split_ifs with h1 h2 h3 h4 h5
  · exact Fin.ext (FO.Ordered.realize_max_val v)
  · exact Fin.ext (FO.Ordered.realize_zero_val v)
  · exact Fin.ext (FO.Ordered.realize_max_val v)
  · exact Fin.ext (FO.Ordered.realize_zero_val v)
  · rfl
  · exact Fin.ext (FO.Ordered.realize_zero_val v)

private noncomputable def tupleEqFO {α : Type*} {k : ℕ}
    (s t : Fin k → (FO.Ordered.language L).Term α) : (FO.Ordered.language L).Formula α :=
  listAndFO (List.ofFn fun i : Fin k => (s i).equal (t i))

private theorem realize_tupleEqFO {α : Type*} {k n : ℕ} [Fact (2 ≤ n)] [L.Structure (Fin n)]
    (s t : Fin k → (FO.Ordered.language L).Term α) (v : α → Fin n) :
    (tupleEqFO s t).Realize v ↔ (fun i => (s i).realize v) = fun i => (t i).realize v := by
  simp only [tupleEqFO, realize_listAndFO, List.mem_ofFn, forall_exists_index,
    forall_apply_eq_imp_iff, Formula.realize_equal, funext_iff]

private noncomputable def encodeKromLitTerm
    (Φ : ESOKromSentence (L.sum FO.Ordered.qfNumericLanguage)) {α : Type*}
    (l : KromLit (L.sum FO.Ordered.qfNumericLanguage) Φ.arity (Fin Φ.width))
    (neg : Bool) (x : Fin Φ.width → (FO.Ordered.language L).Term α) :
    Fin (kromLitWidth Φ) → (FO.Ordered.language L).Term α :=
  encodeLitTerm Φ l.atom.rel (if neg then !l.pos else l.pos)
    (fun j => (qfOrderedToNumericTerm (l.atom.args j)).subst x)

private theorem realize_encodeKromLitTerm
    (Φ : ESOKromSentence (L.sum FO.Ordered.qfNumericLanguage)) {α : Type*}
    {n : ℕ} [Fact (2 ≤ n)] [L.Structure (Fin n)]
    (l : KromLit (L.sum FO.Ordered.qfNumericLanguage) Φ.arity (Fin Φ.width))
    (neg : Bool) (x : Fin Φ.width → (FO.Ordered.language L).Term α) (v : α → Fin n) :
    (fun j => (encodeKromLitTerm Φ l neg x j).realize v) =
      encodeLitVal Φ (let m : Literal (GroundVar Φ n) :=
        (⟨l.atom.rel, fun j => (l.atom.args j).realize (fun i => (x i).realize v)⟩, l.pos)
        if neg then m.negate else m) := by
  rw [encodeKromLitTerm, realize_encodeLitTerm]
  congr 1
  have harg : (fun k => ((qfOrderedToNumericTerm (l.atom.args k)).subst x).realize v) =
      fun k => (l.atom.args k).realize (fun i => (x i).realize v) := by
    funext k
    rw [Term.realize_subst, realize_qfOrderedToNumericTerm]
  cases neg <;> simp only [Bool.false_eq_true, ↓reduceIte, Std.Sat.Literal.negate, harg]

private noncomputable def matchesPrefixFO {α : Type*} {w p : ℕ} (hp : p ≤ w)
    (x : Fin w → (FO.Ordered.language L).Term α) (y : Fin p → (FO.Ordered.language L).Term α) :
    (FO.Ordered.language L).Formula α :=
  listAndFO (List.ofFn fun j : Fin p => (x ⟨j.val, lt_of_lt_of_le j.isLt hp⟩).equal (y j))

private theorem realize_matchesPrefixFO {α : Type*} {w p n : ℕ} (hp : p ≤ w) [Fact (2 ≤ n)]
    [L.Structure (Fin n)] (x : Fin w → (FO.Ordered.language L).Term α)
    (y : Fin p → (FO.Ordered.language L).Term α) (v : α → Fin n) :
    (matchesPrefixFO hp x y).Realize v ↔
      matchesPrefix hp (fun i => (x i).realize v) (fun j => (y j).realize v) := by
  simp only [matchesPrefixFO, matchesPrefix, realize_listAndFO, List.mem_ofFn,
    forall_exists_index, forall_apply_eq_imp_iff, Formula.realize_equal]

private noncomputable def clauseEdgeFO
    (Φ : ESOKromSentence (L.sum FO.Ordered.qfNumericLanguage)) {p : ℕ} (hp : p ≤ Φ.width)
    (c : KromClause (L.sum FO.Ordered.qfNumericLanguage) Φ.arity Φ.width) :
    (FO.Ordered.language L).Formula (Fin p ⊕ Fin (2 * kromLitWidth Φ)) :=
  let src : Fin (kromLitWidth Φ) →
      (FO.Ordered.language L).Term ((Fin p ⊕ Fin (2 * kromLitWidth Φ)) ⊕ Fin Φ.width) :=
    fun i => .var (.inl (.inr (Fin.cast (Nat.two_mul _).symm (Fin.castAdd _ i))))
  let dst : Fin (kromLitWidth Φ) →
      (FO.Ordered.language L).Term ((Fin p ⊕ Fin (2 * kromLitWidth Φ)) ⊕ Fin Φ.width) :=
    fun i => .var (.inl (.inr (Fin.cast (Nat.two_mul _).symm (Fin.natAdd _ i))))
  let yVar : Fin p →
      (FO.Ordered.language L).Term ((Fin p ⊕ Fin (2 * kromLitWidth Φ)) ⊕ Fin Φ.width) :=
    fun j => .var (.inl (.inl j))
  let xVar : Fin Φ.width →
      (FO.Ordered.language L).Term ((Fin p ⊕ Fin (2 * kromLitWidth Φ)) ⊕ Fin Φ.width) :=
    fun i => .var (.inr i)
  let matchPair := match c.lits with
    | [] => ⊥
    | [l] =>
        tupleEqFO src (encodeKromLitTerm Φ l true xVar) ⊓
        tupleEqFO dst (encodeKromLitTerm Φ l false xVar)
    | [l₁, l₂] =>
        (tupleEqFO src (encodeKromLitTerm Φ l₁ true xVar) ⊓
          tupleEqFO dst (encodeKromLitTerm Φ l₂ false xVar)) ⊔
        (tupleEqFO src (encodeKromLitTerm Φ l₂ true xVar) ⊓
          tupleEqFO dst (encodeKromLitTerm Φ l₁ false xVar))
    | _ :: _ :: _ :: _ => ⊥
  Formula.iExs (Fin Φ.width)
    (matchesPrefixFO hp xVar yVar ⊓ (qfOrderedToNumeric c.guard).relabel Sum.inr ⊓ matchPair)

private noncomputable def kromEdgeFO
    (Φ : ESOKromSentence (L.sum FO.Ordered.qfNumericLanguage)) {p : ℕ} (hp : p ≤ Φ.width) :
    (FO.Ordered.language L).Formula (Fin p ⊕ Fin (2 * kromLitWidth Φ)) :=
  listOrFO (Φ.clauses.map (clauseEdgeFO Φ hp))

private theorem realize_kromEdgeFO
    (Φ : ESOKromSentence (L.sum FO.Ordered.qfNumericLanguage))
    (M : FO.Ordered.Structure L) {p : ℕ} (hp : p ≤ Φ.width) (y : Fin p → Fin M.size)
    (u v : Fin (kromLitWidth Φ) → Fin M.size) :
    (kromEdgeFO Φ hp).Realize (Sum.elim y (FO.TC.pair u v)) ↔
      ∃ ℓ₁ ℓ₂ : Literal (GroundVar Φ M.size),
        u = encodeLitVal Φ ℓ₁ ∧ v = encodeLitVal Φ ℓ₂ ∧ (groundCNF Φ M hp y).Implies ℓ₁ ℓ₂ := by
  simp only [kromEdgeFO, realize_listOrFO, List.mem_map, groundCNF_implies_iff]
  constructor
  · rintro ⟨_, ⟨c, hc, rfl⟩, hsat⟩
    dsimp only [clauseEdgeFO] at hsat
    rw [Formula.realize_iExs] at hsat
    obtain ⟨x, hsat⟩ := hsat
    change Formula.Realize _ _ at hsat
    simp only [Formula.realize_inf, realize_matchesPrefixFO, Formula.realize_relabel,
      Sum.elim_comp_inr, realize_qfOrderedToNumeric_formula] at hsat
    rcases hsat with ⟨⟨hpre, hx⟩, hmatch⟩
    have hsrc : (fun i =>
        (Term.var (.inl (.inr (Fin.cast (Nat.two_mul _).symm (Fin.castAdd _ i)))) :
          (FO.Ordered.language L).Term _).realize (Sum.elim (Sum.elim y (FO.TC.pair u v)) x)) =
            u := by
      funext i; exact congrFun (FO.TC.left_pair u v) i
    have hdst : (fun i =>
        (Term.var (.inl (.inr (Fin.cast (Nat.two_mul _).symm (Fin.natAdd _ i)))) :
          (FO.Ordered.language L).Term _).realize (Sum.elim (Sum.elim y (FO.TC.pair u v)) x)) =
            v := by
      funext i; exact congrFun (FO.TC.right_pair u v) i
    rcases hlits : c.lits with _ | ⟨l₁, _ | ⟨l₂, _ | ⟨_, _⟩⟩⟩
    · simp [hlits] at hmatch
    · simp only [hlits, Formula.realize_inf, realize_tupleEqFO, hsrc, hdst,
        realize_encodeKromLitTerm, ↓reduceIte, Bool.false_eq_true] at hmatch
      exact ⟨_, _, hmatch.1, hmatch.2, c, hc, x, hpre, hx, by simp [hlits]⟩
    · simp only [hlits, Formula.realize_sup, Formula.realize_inf, realize_tupleEqFO, hsrc, hdst,
        realize_encodeKromLitTerm, ↓reduceIte, Bool.false_eq_true] at hmatch
      rcases hmatch with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨_, _, h1, h2, c, hc, x, hpre, hx, by simp [hlits]⟩
      · exact ⟨_, _, h1, h2, c, hc, x, hpre, hx, by simp [hlits]⟩
    · simp [hlits] at hmatch
  · rintro ⟨ℓ₁, ℓ₂, rfl, rfl, c, hc, x, hpre, hx, hmatch⟩
    refine ⟨clauseEdgeFO Φ hp c, ⟨c, hc, rfl⟩, ?_⟩
    dsimp only [clauseEdgeFO]
    rw [Formula.realize_iExs]
    refine ⟨x, ?_⟩
    simp only [Formula.realize_inf, realize_matchesPrefixFO, Formula.realize_relabel,
      Sum.elim_comp_inr, realize_qfOrderedToNumeric_formula]
    refine ⟨⟨hpre, hx⟩, ?_⟩
    have hsrc : (fun i =>
        (Term.var (.inl (.inr (Fin.cast (Nat.two_mul _).symm (Fin.castAdd _ i)))) :
          (FO.Ordered.language L).Term _).realize
            (Sum.elim (Sum.elim y (FO.TC.pair (encodeLitVal Φ ℓ₁) (encodeLitVal Φ ℓ₂))) x)) =
        encodeLitVal Φ ℓ₁ := by
      funext i; exact congrFun (FO.TC.left_pair _ _) i
    have hdst : (fun i =>
        (Term.var (.inl (.inr (Fin.cast (Nat.two_mul _).symm (Fin.natAdd _ i)))) :
          (FO.Ordered.language L).Term _).realize
            (Sum.elim (Sum.elim y (FO.TC.pair (encodeLitVal Φ ℓ₁) (encodeLitVal Φ ℓ₂))) x)) =
        encodeLitVal Φ ℓ₂ := by
      funext i; exact congrFun (FO.TC.right_pair _ _) i
    rcases hlits : c.lits with _ | ⟨l₁, _ | ⟨l₂, _ | ⟨_, _⟩⟩⟩
    · simp [hlits] at hmatch
    · simp only [hlits] at hmatch
      rcases hmatch with ⟨rfl, rfl⟩
      rw [Formula.realize_inf, realize_tupleEqFO, realize_tupleEqFO, hsrc, hdst,
        realize_encodeKromLitTerm, realize_encodeKromLitTerm]
      simp only [Term.realize_var, Sum.elim_inr, ↓reduceIte, Bool.false_eq_true, and_self]
    · simp only [hlits] at hmatch
      simp only [Formula.realize_sup, Formula.realize_inf, realize_tupleEqFO, hsrc, hdst,
        realize_encodeKromLitTerm, ↓reduceIte, Bool.false_eq_true]
      rcases hmatch with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
    · simp [hlits] at hmatch

private theorem reflTransGen_kromEdgeFO_iff
    (Φ : ESOKromSentence (L.sum FO.Ordered.qfNumericLanguage))
    (M : FO.Ordered.Structure L) {p : ℕ} (hp : p ≤ Φ.width) (y : Fin p → Fin M.size)
    (ℓ₁ ℓ₂ : Literal (GroundVar Φ M.size)) :
    Relation.ReflTransGen
      (fun u v => (kromEdgeFO Φ hp).Realize (Sum.elim y (FO.TC.pair u v)))
      (encodeLitVal Φ ℓ₁) (encodeLitVal Φ ℓ₂) ↔
      Relation.ReflTransGen (groundCNF Φ M hp y).Implies ℓ₁ ℓ₂ := by
  constructor
  · intro h
    suffices ∀ u v, Relation.ReflTransGen
        (fun a b => (kromEdgeFO Φ hp).Realize (Sum.elim y (FO.TC.pair a b))) u v →
        ∀ a, u = encodeLitVal Φ a → ∃ b, v = encodeLitVal Φ b ∧
          Relation.ReflTransGen (groundCNF Φ M hp y).Implies a b by
      obtain ⟨b, hb, hpath⟩ := this _ _ h ℓ₁ rfl
      exact (encodeLitVal_injective Φ hb) ▸ hpath
    intro u v huv
    induction huv with
    | refl => intro a ha; exact ⟨a, ha, .refl⟩
    | @tail b c _ hbc ih =>
      intro a ha
      obtain ⟨b', hb', hpath⟩ := ih a ha
      obtain ⟨ℓb, ℓc, h1, h2, himp⟩ := (realize_kromEdgeFO Φ M hp y b c).mp hbc
      have heq : b' = ℓb := encodeLitVal_injective Φ (hb'.symm.trans h1)
      exact ⟨ℓc, h2, hpath.tail (heq ▸ himp)⟩
  · intro h
    induction h with
    | refl => exact .refl
    | @tail b c _ hbc ih =>
      exact ih.tail ((realize_kromEdgeFO Φ M hp y _ _).mpr ⟨b, c, rfl, rfl, hbc⟩)

private noncomputable def isValidPosLitFO
    (Φ : ESOKromSentence (L.sum FO.Ordered.qfNumericLanguage)) :
    (FO.Ordered.language L).Formula (Fin (kromLitWidth Φ)) :=
  let m := Nat.card Φ.Var
  let eVar : Φ.Var ≃ Fin m := Finite.equivFin Φ.Var
  listOrFO ((List.finRange m).map fun i : Fin m =>
    let r := eVar.symm i
    listAndFO (List.ofFn fun j : Fin (kromLitWidth Φ) =>
      if j.val < m then
        Term.equal (.var j) (if j.val = i.val then FO.Ordered.max L else FO.Ordered.zero L)
      else if j.val = m then
        Term.equal (.var j) (FO.Ordered.max L)
      else if j.val - (m + 1) < Φ.arity r then ⊤
      else Term.equal (.var j) (FO.Ordered.zero L)))

private theorem realize_isValidPosLitFO
    (Φ : ESOKromSentence (L.sum FO.Ordered.qfNumericLanguage))
    (M : FO.Ordered.Structure L) (v : Fin (kromLitWidth Φ) → Fin M.size) :
    (isValidPosLitFO Φ).Realize v ↔
      ∃ g : GroundVar Φ M.size, v = encodeLitVal Φ (g, true) := by
  let m := Nat.card Φ.Var
  let eVar : Φ.Var ≃ Fin m := Finite.equivFin Φ.Var
  simp only [isValidPosLitFO, realize_listOrFO, List.mem_map, List.mem_finRange, true_and]
  constructor
  · rintro ⟨_, ⟨i, rfl⟩, hall⟩
    simp only [realize_listAndFO, List.mem_ofFn, forall_exists_index,
      forall_apply_eq_imp_iff] at hall
    let r := eVar.symm i
    refine ⟨⟨r, fun k => v ⟨m + 1 + k.val, by
      have hle : Φ.arity r ≤ Finset.univ.sup (fun i : Fin m => Φ.arity (eVar.symm i)) := by
        simpa using Finset.le_sup (f := fun i : Fin m => Φ.arity (eVar.symm i))
          (Finset.mem_univ i)
      have hk := k.isLt; dsimp only [m, eVar] at hle ⊢
      change m + 1 + k.val < m + 1 + _; omega⟩⟩, ?_⟩
    funext j
    have hj := hall j
    have hir : (Finite.equivFin Φ.Var r).val = i.val := by simp [r, eVar]
    simp only [encodeLitVal, hir]
    split_ifs at hj ⊢ with h1 h2 h3 h4
    · simpa only [Formula.realize_equal, Term.realize_var, Fin.ext_iff,
        FO.Ordered.realize_max_val] using hj
    · simpa only [Formula.realize_equal, Term.realize_var, Fin.ext_iff,
        FO.Ordered.realize_zero_val] using hj
    · simpa only [Formula.realize_equal, Term.realize_var, Fin.ext_iff,
        FO.Ordered.realize_max_val] using hj
    · congr 1; apply Fin.ext; simp; omega
    · simpa only [Formula.realize_equal, Term.realize_var, Fin.ext_iff,
        FO.Ordered.realize_zero_val] using hj
  · rintro ⟨⟨r, u⟩, rfl⟩
    refine ⟨_, ⟨eVar r, rfl⟩, ?_⟩
    simp only [realize_listAndFO, List.mem_ofFn, forall_exists_index, forall_apply_eq_imp_iff]
    intro j
    dsimp only [eVar]
    simp only [encodeLitVal, Equiv.symm_apply_apply]
    split_ifs with h1 h2 h3 h4
    · simp only [Formula.realize_equal, Term.realize_var, h2, (Finite.equivFin Φ.Var r).isLt,
        ↓reduceIte, Fin.ext_iff, FO.Ordered.realize_max_val]
    · simp only [Formula.realize_equal, Term.realize_var, h1, h2, ↓reduceIte, Fin.ext_iff,
        FO.Ordered.realize_zero_val]
    · simp only [Formula.realize_equal, Term.realize_var, h3, lt_irrefl, ↓reduceIte, Fin.ext_iff,
        FO.Ordered.realize_max_val]
    · exact Formula.realize_top.mpr trivial
    · simp only [Formula.realize_equal, Term.realize_var, h1, h3, h4, ↓reduceIte, ↓reduceDIte,
        Fin.ext_iff, FO.Ordered.realize_zero_val]

private noncomputable def emptyClauseFO
    (Φ : ESOKromSentence (L.sum FO.Ordered.qfNumericLanguage)) {p : ℕ} (hp : p ≤ Φ.width) :
    (FO.Ordered.language L).Formula (Fin p) :=
  listOrFO ((Φ.clauses.filter fun c => c.lits.isEmpty).map fun c =>
    Formula.iExs (Fin Φ.width)
      (matchesPrefixFO hp (fun i => .var (.inr i)) (fun j => .var (.inl j)) ⊓
        (qfOrderedToNumeric c.guard).relabel Sum.inr))

private theorem realize_emptyClauseFO
    (Φ : ESOKromSentence (L.sum FO.Ordered.qfNumericLanguage)) (M : FO.Ordered.Structure L)
    {p : ℕ} (hp : p ≤ Φ.width) (y : Fin p → Fin M.size) :
    (emptyClauseFO Φ hp).Realize y ↔
      ([] : Clause (GroundVar Φ M.size)) ∈ groundCNF Φ M hp y := by
  simp only [emptyClauseFO, realize_listOrFO, List.mem_map, List.mem_filter,
    List.isEmpty_iff, mem_groundCNF_iff]
  constructor
  · rintro ⟨_, ⟨c, ⟨hc, hnil⟩, rfl⟩, hsat⟩
    rw [Formula.realize_iExs] at hsat
    obtain ⟨x, hsat⟩ := hsat
    change Formula.Realize _ _ at hsat
    rw [Formula.realize_inf] at hsat
    obtain ⟨hpre, hx⟩ := hsat
    rw [realize_matchesPrefixFO] at hpre
    simp only [Formula.realize_relabel, Sum.elim_comp_inr,
      realize_qfOrderedToNumeric_formula] at hx
    exact ⟨c, hc, x, hpre, hx, by simp [groundClause, hnil]⟩
  · rintro ⟨c, hc, x, hpre, hx, hnil⟩
    have hle : c.lits = [] := by
      simpa [groundClause] using congrArg List.length hnil
    refine ⟨_, ⟨c, ⟨hc, hle⟩, rfl⟩, ?_⟩
    rw [Formula.realize_iExs]
    refine ⟨x, ?_⟩
    rw [Formula.realize_inf]
    exact ⟨(realize_matchesPrefixFO hp _ _ _).mpr hpre,
      by simpa [realize_qfOrderedToNumeric_formula] using hx⟩

private noncomputable def kromParamTCSentence
    (Φ : ESOKromSentence (L.sum FO.Ordered.qfNumericLanguage)) {p : ℕ} (hp : p ≤ Φ.width) :
    FO.Operator.Formula (FO.Ordered.language L) FO.TC.shape [] Empty :=
  let W := kromLitWidth Φ
  let m := Nat.card Φ.Var
  let posT : Fin W → (FO.Ordered.language L).Term ((Empty ⊕ Fin p) ⊕ Fin W) :=
    fun i => .var (.inr i)
  let negT : Fin W → (FO.Ordered.language L).Term ((Empty ⊕ Fin p) ⊕ Fin W) :=
    fun i => if i.val = m then FO.Ordered.zero L else .var (.inr i)
  let body : FO.Operator.Formula (FO.Ordered.language L) FO.TC.shape []
      (((Empty ⊕ Fin p) ⊕ Fin W) ⊕ Fin (2 * W)) :=
    .ofFO ((kromEdgeFO Φ hp).relabel
      (Sum.elim (fun j => .inl (.inl (.inr j))) (fun k => .inr k)))
  let cycle : FO.Operator.Formula (FO.Ordered.language L) FO.TC.shape [] (Empty ⊕ Fin p) :=
    FO.Operator.Formula.exs W (.conj (.ofFO ((isValidPosLitFO Φ).relabel Sum.inr))
      (.conj (FO.TC.tc body (FO.TC.pair posT negT)) (FO.TC.tc body (FO.TC.pair negT posT))))
  FO.Operator.Formula.exs p
    (.conj (.neg (.ofFO ((emptyClauseFO Φ hp).relabel Sum.inr))) (.neg cycle))

/-- **Parameterized Grädel `FO(TC)` reduction**: an existential second-order Krom formula with
`p` outer existential first-order parameters `∃ y : Fin p, ∃ R, ∀ x, (x|_p = y) → φ(x)` is
`FO(TC)`-definable on canonically ordered structures. -/
theorem ESOKromSentence.exists_params_tcDefinable
    (Φ : ESOKromSentence (L.sum FO.Ordered.qfNumericLanguage)) {p : ℕ} (hp : p ≤ Φ.width) :
    FO.Ordered.TCDefinable {M : FO.Ordered.Structure L |
      ∃ y : Fin p → Fin M.size,
        ∃ R : ∀ i : Φ.Var, Set (Fin (Φ.arity i) → Fin M.size),
          ∀ c ∈ Φ.clauses, ∀ x : Fin Φ.width → Fin M.size,
            (∀ j : Fin p, x ⟨j.val, lt_of_lt_of_le j.isLt hp⟩ = y j) → c.Realize R x} := by
  refine ⟨kromParamTCSentence Φ hp, fun M => ?_⟩
  simp only [Set.mem_ofPred_eq, kromParamTCSentence, FO.Operator.Formula.realize_exs]
  refine exists_congr fun y => ?_
  change (∃ R, ∀ c ∈ Φ.clauses, ∀ x, matchesPrefix hp x y → c.Realize R x) ↔ _
  rw [realize_iff_groundCNF_satisfiable Φ M hp y, ← not_iff_not,
    CNF.not_satisfiable_iff_of_width_le_two (groundCNF_width_le_two Φ M hp y)]
  simp only [FO.Operator.Formula.realize_conj, FO.Operator.Formula.realize_neg,
    FO.Operator.Formula.realize_ofFO, FO.Operator.Formula.realize_exs, FO.TC.realize_tc_pair,
    Formula.realize_relabel, Sum.elim_comp_inr]
  have hbody : ∀ (xs : Fin (kromLitWidth Φ) → Fin M.size) (us vs : Fin (kromLitWidth Φ) →
    Fin M.size),
      (kromEdgeFO Φ hp).Realize
        (Sum.elim (Sum.elim (Sum.elim Empty.elim y) xs) (FO.TC.pair us vs) ∘
          Sum.elim (fun j => Sum.inl (Sum.inl (Sum.inr j))) Sum.inr) ↔
      (kromEdgeFO Φ hp).Realize (Sum.elim y (FO.TC.pair us vs)) := by
    intro xs us vs
    have hcomp : Sum.elim (Sum.elim (Sum.elim (Empty.elim : Empty → Fin M.size) y) xs)
        (FO.TC.pair us vs) ∘
        Sum.elim (fun j => Sum.inl (Sum.inl (Sum.inr j))) Sum.inr =
        Sum.elim y (FO.TC.pair us vs) := by
      funext s; cases s <;> rfl
    rw [hcomp]
  have hcyc : (∃ xs : Fin (kromLitWidth Φ) → Fin M.size,
      (isValidPosLitFO Φ).Realize xs ∧
      Relation.ReflTransGen (fun us vs => (kromEdgeFO Φ hp).Realize (Sum.elim y (FO.TC.pair us vs)))
        xs (fun i => if i.val = Nat.card Φ.Var then ⟨0, (by
          have := M.size_ge_two; omega)⟩ else xs i) ∧
      Relation.ReflTransGen (fun us vs => (kromEdgeFO Φ hp).Realize (Sum.elim y (FO.TC.pair us vs)))
        (fun i => if i.val = Nat.card Φ.Var then ⟨0, (by
          have := M.size_ge_two; omega)⟩ else xs i) xs) ↔
      ∃ v : GroundVar Φ M.size,
        Relation.ReflTransGen (groundCNF Φ M hp y).Implies (v, true) (v, false) ∧
        Relation.ReflTransGen (groundCNF Φ M hp y).Implies (v, false) (v, true) := by
    constructor
    · rintro ⟨xs, hval, h1, h2⟩
      obtain ⟨v, rfl⟩ := (realize_isValidPosLitFO Φ M xs).mp hval
      have hflip : (fun i : Fin (kromLitWidth Φ) =>
          if i.val = Nat.card Φ.Var then ⟨0, (by have := M.size_ge_two; omega)⟩
          else encodeLitVal Φ (v, true) i) = encodeLitVal Φ (v, false) := by
        funext i; simp only [encodeLitVal]; split_ifs with hlt heq <;> simp_all
      rw [hflip] at h1 h2
      exact ⟨v, (reflTransGen_kromEdgeFO_iff Φ M hp y _ _).mp h1,
        (reflTransGen_kromEdgeFO_iff Φ M hp y _ _).mp h2⟩
    · rintro ⟨v, h1, h2⟩
      refine ⟨encodeLitVal Φ (v, true), (realize_isValidPosLitFO Φ M _).mpr ⟨v, rfl⟩, ?_⟩
      have hflip : (fun i : Fin (kromLitWidth Φ) =>
          if i.val = Nat.card Φ.Var then ⟨0, (by have := M.size_ge_two; omega)⟩
          else encodeLitVal Φ (v, true) i) = encodeLitVal Φ (v, false) := by
        funext i; simp only [encodeLitVal]; split_ifs with hlt heq <;> simp_all
      rw [hflip]
      exact ⟨(reflTransGen_kromEdgeFO_iff Φ M hp y _ _).mpr h1,
        (reflTransGen_kromEdgeFO_iff Φ M hp y _ _).mpr h2⟩
  have hflipEq : ∀ xs : Fin (kromLitWidth Φ) → Fin M.size,
      (fun i => (if i.val = Nat.card Φ.Var then FO.Ordered.zero L else Term.var (.inr i)).realize
        (Sum.elim (Sum.elim (Empty.elim : Empty → Fin M.size) y) xs)) =
      fun i => if i.val = Nat.card Φ.Var then ⟨0, (by have := M.size_ge_two; omega)⟩ else xs i :=
    fun xs => funext fun i => by
      split_ifs <;> [exact Fin.ext (FO.Ordered.realize_zero_val _); rfl]
  simp_rw [hbody, hflipEq, Term.realize_var, Sum.elim_inr]
  rw [realize_emptyClauseFO Φ M hp y, hcyc]
  simp only [not_and, not_not]
  exact ⟨fun h hn => h.resolve_left hn, fun h => Classical.byCases Or.inl fun hn => Or.inr (h hn)⟩

/-- **Grädel's `FO(TC)` reduction**: every `Σ¹_1-KROM` sentence over
`L.sum FO.Ordered.qfNumericLanguage` is `FO(TC)`-definable on canonically ordered structures. -/
theorem ESOKromSentence.tcDefinable
    (Φ : ESOKromSentence (L.sum FO.Ordered.qfNumericLanguage)) :
    FO.Ordered.TCDefinable {M : FO.Ordered.Structure L | Φ.Realize M} := by
  obtain ⟨ψ, hψ⟩ := Φ.exists_params_tcDefinable (p := 0) (Nat.zero_le _)
  refine ⟨ψ, fun M => ?_⟩
  rw [← hψ M]
  simp only [Set.mem_ofPred_eq, ESOKromSentence.Realize]
  exact ⟨fun h => ⟨Fin.elim0, h.imp fun _ hR c hc x _ => hR c hc x⟩,
    fun ⟨_, R, hR⟩ => ⟨R, fun c hc x => hR c hc x (fun j => j.elim0)⟩⟩

/-- **Grädel's upper bound (`Σ¹_1-KROM ⊆ NL`)**: every existential second-order Krom sentence
over a finite relational vocabulary expanded by `FO.Ordered.qfNumericLanguage` has its ordered
encoded query language in `NL`. -/
theorem ESOKromSentence.encodedLanguage_mem_NL [L.IsRelational] (v : Vocabulary L)
    (Φ : ESOKromSentence (L.sum FO.Ordered.qfNumericLanguage)) :
    FO.Ordered.Query.encodedLanguage {M : FO.Ordered.Structure L | Φ.Realize M} v ∈
      Cslib.Complexity.NL encStructure :=
  Φ.tcDefinable.encodedLanguage_mem_NL v

end UpperBound

/-! ### Non-vacuity witness -/

private example :
    let Φ : ESOKromSentence (Language.empty.sum FO.Ordered.qfNumericLanguage) :=
      { Var := Unit
        varFinite := inferInstance
        arity := fun _ => 1
        width := 1
        clauses :=
          [{ guard := ⊤
             guard_isQF := BoundedFormula.isQF_bot.not
             lits := [{ atom := { rel := (), args := fun _ => .var 0 }, pos := true }]
             lits_length_le := by decide }] }
    @ESOKromSentence.Realize _ Φ (Fin 2)
      (@Language.sumStructure _ _ (Fin 2) ⟨fun f => f.elim, fun r => r.elim⟩
        (by let _ : Fact (2 ≤ 2) := ⟨le_rfl⟩; exact inferInstance)) := by
  let _ : Fact (2 ≤ 2) := ⟨le_rfl⟩
  let _ : Language.empty.Structure (Fin 2) := ⟨fun f => f.elim, fun r => r.elim⟩
  exact ⟨fun _ => Set.univ, fun c hc x _ => by
    simp only [List.mem_singleton] at hc
    subst hc
    exact ⟨_, List.mem_singleton.mpr rfl, Set.mem_univ _⟩⟩

end PaperLib.Logic.SecondOrder
