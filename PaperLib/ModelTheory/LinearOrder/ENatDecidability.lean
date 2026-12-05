module

public import PaperLib.ModelTheory.LinearOrder.AtomicDNF
public import PaperLib.ModelTheory.LinearOrder.EffectiveQE
public import Mathlib.Order.SuccPred.ENat

import PaperLib.ModelTheory.LinearOrder.IntervalWitness

/-!
# Effective Quantifier Elimination and Decidability for the Extended Natural Numbers `ℕ∞`

This module establishes effective quantifier elimination, model completeness, and decidability for
the first-order theory of the extended natural numbers `ℕ∞` ($\omega^+ = \omega \cup \{\omega\}$)
in the expanded successor-order signature `FirstOrder.Language.enatOrder`
($\tau = \{\le, \mathrm{succ}, 0, \top\}$) and deduces decidability of the first-order theory of
`(ℕ∞, ≤)` in `FirstOrder.Language.order` together with explicit parameter-free `{≤}`-definability
of `0`, `⊤`, and `succ`.

## Main declarations

- `FirstOrder.Language.ENatOrderFunc`, `FirstOrder.Language.ENatOrderRel`,
  `FirstOrder.Language.enatOrder`, `ENat.instENatOrderStructure`: the signature
  `{≤, succ, 0, ⊤}` and its canonical structure on `ℕ∞`.
- `FirstOrder.Language.enatOrder.zeroTerm`, `FirstOrder.Language.enatOrder.topTerm`,
  `FirstOrder.Language.enatOrder.succTerm`, `FirstOrder.Language.enatOrder.iterSucc`,
  `FirstOrder.Language.enatOrder.leFormula`, `FirstOrder.Language.enatOrder.ltFormula`:
  syntactic term and formula constructors with complete `@[simp]` realization lemmas on `ℕ∞`.
- `FirstOrder.Language.enatOrder.TermNorm`, `FirstOrder.Language.enatOrder.TermNorm.ofTerm`,
  `FirstOrder.Language.enatOrder.TermNorm.toTerm`, `FirstOrder.Language.enatOrder.ENatLit`,
  `FirstOrder.Language.enatOrder.toDNFPair`: canonical term normal forms (`0 + k`, `⊤`, `v + k`),
  positive/finiteness literals, exact literal negation, and simultaneous positive/negative DNF
  compilation on `ℕ∞`.
- `FirstOrder.Language.enatOrder.elimClause`, `FirstOrder.Language.enatOrder.elimEx`,
  `FirstOrder.Language.enatOrder.isQF_elimEx`, `FirstOrder.Language.enatOrder.realize_elimEx`,
  `FirstOrder.Language.enatOrder.iff_elimEx`: exact single-existential elimination splitting over
  `x = ⊤` and finite `x = (m : ℕ)` with Fourier–Motzkin offset bounds and lifting to every model of
  `enatOrder.completeTheory ℕ∞`.
- `FirstOrder.Language.enatOrder.effectiveQE`,
  `FirstOrder.Language.enatOrder.isSound_effectiveQE`,
  `FirstOrder.Language.enatOrder.hasQuantifierElimination`,
  `FirstOrder.Language.enatOrder.isModelComplete`,
  `FirstOrder.Language.enatOrder.realize_sentence_iff_decideSentence`,
  `FirstOrder.Language.enatOrder.decidableRealize`,
  `FirstOrder.Language.enatOrder.decidableExistsQF`: bundled sound `EffectiveQE` procedure,
  quantifier elimination, model completeness, and computable sentence / existential decision
  procedures for `ℕ∞`.
- `FirstOrder.Language.orderToENatOrder`, `ENat.decidableRealizeOrder`,
  `ENat.isZeroOrderFormula`, `ENat.isTopOrderFormula`, `ENat.isSuccOrderFormula`,
  `ENat.realize_isZeroOrderFormula`, `ENat.realize_isTopOrderFormula`,
  `ENat.realize_isSuccOrderFormula`: canonical `{≤} →ᴸ {≤, succ, 0, ⊤}` reduct, decidability of
  `Language.order` sentences on `(ℕ∞, ≤)`, and parameter-free `{≤}`-definability of `0`, `⊤`, and
  `succ` in `ℕ∞`.
-/

@[expose] public section

universe w

namespace FirstOrder.Language

open FirstOrder Structure BoundedFormula

/-- Function symbols of `FirstOrder.Language.enatOrder`: constants `0` and `⊤`, and unary `succ`. -/
inductive ENatOrderFunc : ℕ → Type
  /-- The constant symbol representing `0 : ℕ∞`. -/
  | zero : ENatOrderFunc 0
  /-- The constant symbol representing `⊤ : ℕ∞`. -/
  | top : ENatOrderFunc 0
  /-- The unary successor symbol representing `x ↦ x + 1` on `ℕ∞`. -/
  | succ : ENatOrderFunc 1
  deriving DecidableEq

/-- Relation symbols of `FirstOrder.Language.enatOrder`: binary weak inequality `le`. -/
inductive ENatOrderRel : ℕ → Type
  /-- The binary relation symbol representing `≤` on `ℕ∞`. -/
  | le : ENatOrderRel 2
  deriving DecidableEq

/-- The first-order language `{≤, succ, 0, ⊤}` of the extended natural numbers `ℕ∞`. -/
def enatOrder : Language.{0, 0} := ⟨ENatOrderFunc, ENatOrderRel⟩

/-- Definitional expansion of `FirstOrder.Language.enatOrder`. -/
lemma enatOrder_def : enatOrder = ⟨ENatOrderFunc, ENatOrderRel⟩ := rfl

/-- `FirstOrder.Language.enatOrder` is an ordered language with `leSymb := ENatOrderRel.le`. -/
instance instIsOrderedENatOrder : IsOrdered enatOrder := ⟨ENatOrderRel.le⟩

end FirstOrder.Language

namespace ENat

open FirstOrder FirstOrder.Language

/-- Canonical `enatOrder`-structure `(ℕ∞, ≤, (· + 1), 0, ⊤)` on the extended natural numbers. -/
instance instENatOrderStructure : enatOrder.Structure ℕ∞ where
  funMap {k} f x := match k, f with
    | 0, .zero => (0 : ℕ∞)
    | 0, .top => (⊤ : ℕ∞)
    | 1, .succ => x 0 + 1
  RelMap {k} r x := match k, r with
    | 2, .le => x 0 ≤ x 1

/-- `(ℕ∞, ≤, (· + 1), 0, ⊤)` is an ordered structure with respect to `enatOrder`. -/
instance instOrderedStructureENatOrder : enatOrder.OrderedStructure ℕ∞ where
  relMap_leSymb _ := Iff.rfl

@[simp, grind =] lemma funMap_enatOrder_zero (x : Fin 0 → ℕ∞) :
    Structure.funMap (L := enatOrder) (M := ℕ∞) ENatOrderFunc.zero x = 0 := rfl

@[simp, grind =] lemma funMap_enatOrder_top (x : Fin 0 → ℕ∞) :
    Structure.funMap (L := enatOrder) (M := ℕ∞) ENatOrderFunc.top x = ⊤ := rfl

@[simp, grind =] lemma funMap_enatOrder_succ (x : Fin 1 → ℕ∞) :
    Structure.funMap (L := enatOrder) (M := ℕ∞) ENatOrderFunc.succ x = x 0 + 1 := rfl

@[simp, grind =] lemma relMap_enatOrder_le (x : Fin 2 → ℕ∞) :
    Structure.RelMap (L := enatOrder) (M := ℕ∞) ENatOrderRel.le x ↔ x 0 ≤ x 1 := Iff.rfl

end ENat

namespace FirstOrder.Language.enatOrder

open FirstOrder Structure BoundedFormula

section TermAndFormulaConstructors

variable {α β : Type*} {n : ℕ}

/-- The constant term `0` in `enatOrder.Term β`. -/
def zeroTerm : enatOrder.Term β := Constants.term (L := enatOrder) ENatOrderFunc.zero

/-- Definitional expansion of `enatOrder.zeroTerm`. -/
lemma zeroTerm_def :
    (zeroTerm : enatOrder.Term β) = Constants.term (L := enatOrder) ENatOrderFunc.zero := rfl

/-- The constant term `⊤` in `enatOrder.Term β`. -/
def topTerm : enatOrder.Term β := Constants.term (L := enatOrder) ENatOrderFunc.top

/-- Definitional expansion of `enatOrder.topTerm`. -/
lemma topTerm_def :
    (topTerm : enatOrder.Term β) = Constants.term (L := enatOrder) ENatOrderFunc.top := rfl

/-- The unary successor term `succ(t)` in `enatOrder.Term β`. -/
def succTerm (t : enatOrder.Term β) : enatOrder.Term β :=
  Functions.apply₁ (L := enatOrder) ENatOrderFunc.succ t

/-- Definitional expansion of `enatOrder.succTerm`. -/
lemma succTerm_def (t : enatOrder.Term β) :
    succTerm t = Functions.apply₁ (L := enatOrder) ENatOrderFunc.succ t := rfl

/-- `k`-fold iterated successor `succ^[k](t)` in `enatOrder.Term β`. -/
def iterSucc : ℕ → enatOrder.Term β → enatOrder.Term β
  | 0, t => t
  | k + 1, t => succTerm (iterSucc k t)

@[simp, grind =] lemma iterSucc_zero (t : enatOrder.Term β) : iterSucc 0 t = t := rfl

@[simp, grind =]
lemma iterSucc_succ (k : ℕ) (t : enatOrder.Term β) :
    iterSucc (k + 1) t = succTerm (iterSucc k t) := rfl

/-- The atomic weak inequality bounded formula `t₁ ≤ t₂` in `enatOrder`. -/
def leFormula (t₁ t₂ : enatOrder.Term (α ⊕ Fin n)) : enatOrder.BoundedFormula α n :=
  Relations.boundedFormula₂ (L := enatOrder) ENatOrderRel.le t₁ t₂

/-- Definitional expansion of `enatOrder.leFormula`. -/
lemma leFormula_def (t₁ t₂ : enatOrder.Term (α ⊕ Fin n)) :
    leFormula t₁ t₂ = Relations.boundedFormula₂ (L := enatOrder) ENatOrderRel.le t₁ t₂ := rfl

/-- The strict inequality bounded formula `t₁ < t₂` (`t₁ ≤ t₂ ∧ ¬(t₂ ≤ t₁)`) in `enatOrder`. -/
def ltFormula (t₁ t₂ : enatOrder.Term (α ⊕ Fin n)) : enatOrder.BoundedFormula α n :=
  leFormula t₁ t₂ ⊓ ∼(leFormula t₂ t₁)

/-- Definitional expansion of `enatOrder.ltFormula`. -/
lemma ltFormula_def (t₁ t₂ : enatOrder.Term (α ⊕ Fin n)) :
    ltFormula t₁ t₂ = leFormula t₁ t₂ ⊓ ∼(leFormula t₂ t₁) := rfl

/-- `leFormula t₁ t₂` is atomic. -/
lemma isAtomic_leFormula (t₁ t₂ : enatOrder.Term (α ⊕ Fin n)) : (leFormula t₁ t₂).IsAtomic :=
  IsAtomic.rel (L := enatOrder) ENatOrderRel.le ![t₁, t₂]

/-- `leFormula t₁ t₂` is quantifier-free. -/
lemma isQF_leFormula (t₁ t₂ : enatOrder.Term (α ⊕ Fin n)) : (leFormula t₁ t₂).IsQF :=
  (isAtomic_leFormula t₁ t₂).isQF

/-- `ltFormula t₁ t₂` is quantifier-free. -/
lemma isQF_ltFormula (t₁ t₂ : enatOrder.Term (α ⊕ Fin n)) : (ltFormula t₁ t₂).IsQF :=
  (isQF_leFormula t₁ t₂).inf (isQF_leFormula t₂ t₁).not

@[simp, grind =] theorem realize_zeroTerm (v : β → ℕ∞) :
    (zeroTerm : enatOrder.Term β).realize v = 0 := rfl

@[simp, grind =] theorem realize_topTerm (v : β → ℕ∞) :
    (topTerm : enatOrder.Term β).realize v = ⊤ := rfl

@[simp, grind =] theorem realize_succTerm (t : enatOrder.Term β) (v : β → ℕ∞) :
    (succTerm t).realize v = t.realize v + 1 :=
  Term.realize_functions_apply₁ (L := enatOrder) (f := ENatOrderFunc.succ) (t := t) (v := v)

@[simp, grind =] theorem realize_iterSucc (k : ℕ) (t : enatOrder.Term β) (v : β → ℕ∞) :
    (iterSucc k t).realize v = t.realize v + (k : ℕ∞) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iterSucc_succ, realize_succTerm, ih, add_assoc, Nat.cast_add, Nat.cast_one]

@[simp, grind =]
theorem realize_leFormula (t₁ t₂ : enatOrder.Term (α ⊕ Fin n)) (v : α → ℕ∞) (xs : Fin n → ℕ∞) :
    (leFormula t₁ t₂).Realize v xs ↔
      t₁.realize (Sum.elim v xs) ≤ t₂.realize (Sum.elim v xs) :=
  BoundedFormula.realize_rel₂ (L := enatOrder) (R := ENatOrderRel.le)
    (t₁ := t₁) (t₂ := t₂) (v := v) (xs := xs)

@[simp, grind =]
theorem realize_ltFormula (t₁ t₂ : enatOrder.Term (α ⊕ Fin n)) (v : α → ℕ∞) (xs : Fin n → ℕ∞) :
    (ltFormula t₁ t₂).Realize v xs ↔
      t₁.realize (Sum.elim v xs) < t₂.realize (Sum.elim v xs) := by
  rw [ltFormula, BoundedFormula.realize_inf, BoundedFormula.realize_not, realize_leFormula,
    realize_leFormula, lt_iff_le_not_ge]

end TermAndFormulaConstructors

section TermNormAndLiteralDNF

/-- Canonical normal form for `enatOrder`-terms over variables `β`:
`zero k` represents `0 + k = (k : ℕ∞)`, `top` represents `⊤`, and `var k v` represents `v + k`. -/
inductive TermNorm (β : Type*)
  /-- Finite constant `(k : ℕ∞)`. -/
  | zero (k : ℕ)
  /-- Top constant `⊤ : ℕ∞`. -/
  | top
  /-- Variable `v` shifted by `+ (k : ℕ∞)`. -/
  | var (k : ℕ) (v : β)
  deriving DecidableEq

namespace TermNorm

variable {β : Type*}

/-- Successor operation on normalized terms: increments finite offsets and fixes `⊤`. -/
def succ : TermNorm β → TermNorm β
  | .zero k => .zero (k + 1)
  | .top => .top
  | .var k v => .var (k + 1) v

@[simp, grind =] lemma succ_zero (k : ℕ) : (zero k : TermNorm β).succ = zero (k + 1) := rfl

@[simp, grind =] lemma succ_top : (top : TermNorm β).succ = top := rfl

@[simp, grind =] lemma succ_var (k : ℕ) (v : β) : (var k v).succ = var (k + 1) v := rfl

/-- Compiles any `enatOrder.Term β` into its canonical `TermNorm β`. -/
def ofTerm : enatOrder.Term β → TermNorm β
  | .var v => .var 0 v
  | @Term.func _ _ 0 .zero _ => .zero 0
  | @Term.func _ _ 0 .top _ => .top
  | @Term.func _ _ 1 .succ ts => (ofTerm (ts 0)).succ

@[simp, grind =] lemma ofTerm_var (v : β) : ofTerm (.var v : enatOrder.Term β) = .var 0 v := rfl

@[simp, grind =] lemma ofTerm_zeroTerm : ofTerm (zeroTerm : enatOrder.Term β) = .zero 0 := rfl

@[simp, grind =] lemma ofTerm_topTerm : ofTerm (topTerm : enatOrder.Term β) = .top := rfl

@[simp, grind =]
lemma ofTerm_succTerm (t : enatOrder.Term β) : ofTerm (succTerm t) = (ofTerm t).succ := rfl

/-- Embeds a `TermNorm β` back into `enatOrder.Term β`. -/
def toTerm : TermNorm β → enatOrder.Term β
  | .zero k => iterSucc k zeroTerm
  | .top => topTerm
  | .var k v => iterSucc k (.var v)

@[simp, grind =]
lemma toTerm_zero (k : ℕ) : (TermNorm.zero k : TermNorm β).toTerm = iterSucc k zeroTerm := rfl

@[simp, grind =] lemma toTerm_top : (TermNorm.top : TermNorm β).toTerm = topTerm := rfl

@[simp, grind =]
lemma toTerm_var (k : ℕ) (v : β) : (TermNorm.var k v).toTerm = iterSucc k (.var v) := rfl

/-- Semantic evaluation of a normalized term in `ℕ∞` under valuation `v : β → ℕ∞`. -/
def eval (v : β → ℕ∞) : TermNorm β → ℕ∞
  | .zero k => (k : ℕ∞)
  | .top => ⊤
  | .var k x => v x + (k : ℕ∞)

@[simp, grind =]
lemma eval_zero (v : β → ℕ∞) (k : ℕ) : (TermNorm.zero k).eval v = (k : ℕ∞) := rfl

@[simp, grind =] lemma eval_top (v : β → ℕ∞) : (TermNorm.top : TermNorm β).eval v = ⊤ := rfl

@[simp, grind =]
lemma eval_var (v : β → ℕ∞) (k : ℕ) (x : β) : (TermNorm.var k x).eval v = v x + (k : ℕ∞) := rfl

@[simp, grind =]
theorem eval_succ (t : TermNorm β) (v : β → ℕ∞) : t.succ.eval v = t.eval v + 1 := by
  cases t with
  | zero k => simp [Nat.cast_add, Nat.cast_one]
  | top => simp
  | var k x => simp [add_assoc, Nat.cast_add, Nat.cast_one]

/-- Realizing `t.toTerm` on `ℕ∞` agrees with `t.eval`. -/
@[simp, grind =]
theorem realize_toTerm (t : TermNorm β) (v : β → ℕ∞) : t.toTerm.realize v = t.eval v := by
  cases t <;> simp

/-- `TermNorm.ofTerm` preserves `ℕ∞`-semantics: `(ofTerm t).eval v = t.realize v`. -/
@[simp, grind =]
theorem eval_ofTerm (t : enatOrder.Term β) (v : β → ℕ∞) : (ofTerm t).eval v = t.realize v := by
  induction t with
  | var _ => simp
  | @func l fn ts ih =>
    match l, fn with
    | 0, .zero => rfl
    | 0, .top => rfl
    | 1, .succ =>
      change (ofTerm (ts 0)).succ.eval v = (ts 0).realize v + 1
      rw [eval_succ, ih 0]

/-- Round-trip semantic soundness of `TermNorm`: `(ofTerm t).toTerm` realizes identically to `t`
on `ℕ∞`. -/
@[grind =]
theorem realize_toTerm_ofTerm (t : enatOrder.Term β) (v : β → ℕ∞) :
    (ofTerm t).toTerm.realize v = t.realize v := by
  rw [realize_toTerm, eval_ofTerm]

end TermNorm

/-- Normalized quantifier-free literals over `ℕ∞`: weak inequalities `t₁ ≤ t₂` between normalized
terms and finiteness constraints `v < ⊤` (`¬(⊤ ≤ v)`). -/
inductive ENatLit (β : Type*)
  /-- Normalized weak inequality `t₁ ≤ t₂`. -/
  | le (t₁ t₂ : TermNorm β)
  /-- Strict finiteness constraint `v < ⊤`. -/
  | ltTop (v : β)
  deriving DecidableEq

namespace ENatLit

variable {α β : Type*} {n : ℕ}

/-- Semantic evaluation of an `ENatLit β` on `ℕ∞`. -/
def eval (v : β → ℕ∞) : ENatLit β → Prop
  | .le t₁ t₂ => t₁.eval v ≤ t₂.eval v
  | .ltTop x => v x < ⊤

@[simp, grind =]
lemma eval_le (v : β → ℕ∞) (t₁ t₂ : TermNorm β) :
    (ENatLit.le t₁ t₂).eval v ↔ t₁.eval v ≤ t₂.eval v := Iff.rfl

@[simp, grind =]
lemma eval_ltTop (v : β → ℕ∞) (x : β) : (ENatLit.ltTop x).eval v ↔ v x < ⊤ := Iff.rfl

/-- Syntactic translation of an `ENatLit (α ⊕ Fin n)` into a quantifier-free bounded formula of
`enatOrder`. -/
def toFormula : ENatLit (α ⊕ Fin n) → enatOrder.BoundedFormula α n
  | .le t₁ t₂ => leFormula t₁.toTerm t₂.toTerm
  | .ltTop x => ∼(leFormula topTerm (.var x))

@[simp, grind =]
lemma toFormula_le (t₁ t₂ : TermNorm (α ⊕ Fin n)) :
    (ENatLit.le t₁ t₂).toFormula = leFormula t₁.toTerm t₂.toTerm := rfl

@[simp, grind =]
lemma toFormula_ltTop (x : α ⊕ Fin n) :
    (ENatLit.ltTop x).toFormula = ∼(leFormula topTerm (.var x)) := rfl

/-- `lit.toFormula` is quantifier-free. -/
theorem isQF_toFormula (lit : ENatLit (α ⊕ Fin n)) : lit.toFormula.IsQF := by
  cases lit with
  | le _ _ => exact isQF_leFormula _ _
  | ltTop _ => exact (isQF_leFormula _ _).not

/-- Realizing `lit.toFormula` on `ℕ∞` agrees with `lit.eval`. -/
@[simp, grind =]
theorem realize_toFormula (lit : ENatLit (α ⊕ Fin n)) (v : α → ℕ∞) (xs : Fin n → ℕ∞) :
    lit.toFormula.Realize v xs ↔ lit.eval (Sum.elim v xs) := by
  cases lit <;> simp

/-- Exact positive DNF representation of `¬(t₁ ≤ t₂)` on `ℕ∞`. -/
def negLe (t₁ t₂ : TermNorm β) : List (List (ENatLit β)) :=
  match t₂ with
  | .top => []
  | .zero k => [ [.le (.zero (k + 1)) t₁] ]
  | .var k x => [ [.ltTop x, .le (.var (k + 1) x) t₁] ]

@[simp, grind =] lemma negLe_top (t₁ : TermNorm β) : negLe t₁ .top = [] := rfl

@[simp, grind =] lemma negLe_zero (t₁ : TermNorm β) (k : ℕ) :
    negLe t₁ (.zero k) = [ [.le (.zero (k + 1)) t₁] ] := rfl

@[simp, grind =] lemma negLe_var (t₁ : TermNorm β) (k : ℕ) (x : β) :
    negLe t₁ (.var k x) = [ [.ltTop x, .le (.var (k + 1) x) t₁] ] := rfl

/-- Exact positive DNF representation of `¬(x < ⊤)` (`⊤ ≤ x`) on `ℕ∞`. -/
def negLtTop (x : β) : List (List (ENatLit β)) := [ [.le .top (.var 0 x)] ]

@[simp, grind =] lemma negLtTop_def (x : β) : negLtTop x = [ [.le .top (.var 0 x)] ] := rfl

end ENatLit

/-- Evaluates a conjunctive clause of `ENatLit`s on `ℕ∞`. -/
def evalClause {β : Type*} (C : List (ENatLit β)) (v : β → ℕ∞) : Prop :=
  ∀ lit ∈ C, lit.eval v

@[simp] lemma evalClause_nil {β : Type*} (v : β → ℕ∞) : evalClause ([] : List (ENatLit β)) v := by
  simp [evalClause]

@[simp, grind =]
lemma evalClause_cons {β : Type*} (lit : ENatLit β) (C : List (ENatLit β)) (v : β → ℕ∞) :
    evalClause (lit :: C) v ↔ lit.eval v ∧ evalClause C v := by simp [evalClause]

@[simp, grind =]
lemma evalClause_append {β : Type*} (C₁ C₂ : List (ENatLit β)) (v : β → ℕ∞) :
    evalClause (C₁ ++ C₂) v ↔ evalClause C₁ v ∧ evalClause C₂ v := by
  simp [evalClause, or_imp, forall_and]

/-- Evaluates a DNF list of `ENatLit` clauses on `ℕ∞`. -/
def evalDNF {β : Type*} (D : List (List (ENatLit β))) (v : β → ℕ∞) : Prop :=
  ∃ C ∈ D, evalClause C v

@[simp]
lemma evalDNF_nil {β : Type*} (v : β → ℕ∞) : ¬ evalDNF ([] : List (List (ENatLit β))) v := by
  simp [evalDNF]

@[simp, grind =]
lemma evalDNF_cons {β : Type*} (C : List (ENatLit β)) (D : List (List (ENatLit β))) (v : β → ℕ∞) :
    evalDNF (C :: D) v ↔ evalClause C v ∨ evalDNF D v := by simp [evalDNF]

@[simp, grind =]
lemma evalDNF_append {β : Type*} (D₁ D₂ : List (List (ENatLit β))) (v : β → ℕ∞) :
    evalDNF (D₁ ++ D₂) v ↔ evalDNF D₁ v ∨ evalDNF D₂ v := by
  simp [evalDNF, or_and_right, exists_or]

/-- Distributive conjunction of two DNF clause lists. -/
def conjDNF {β : Type*} (D₁ D₂ : List (List (ENatLit β))) : List (List (ENatLit β)) :=
  D₁.flatMap fun c₁ ↦ D₂.map fun c₂ ↦ c₁ ++ c₂

/-- Definitional expansion of `enatOrder.conjDNF`. -/
lemma conjDNF_def {β : Type*} (D₁ D₂ : List (List (ENatLit β))) :
    conjDNF D₁ D₂ = D₁.flatMap fun c₁ ↦ D₂.map fun c₂ ↦ c₁ ++ c₂ := rfl

@[simp, grind =]
theorem evalDNF_conjDNF {β : Type*} (D₁ D₂ : List (List (ENatLit β))) (v : β → ℕ∞) :
    evalDNF (conjDNF D₁ D₂) v ↔ evalDNF D₁ v ∧ evalDNF D₂ v := by
  simp only [evalDNF, conjDNF, List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨_, ⟨c₁, hc₁, c₂, hc₂, rfl⟩, hc⟩
    rw [evalClause_append] at hc
    exact ⟨⟨c₁, hc₁, hc.1⟩, ⟨c₂, hc₂, hc.2⟩⟩
  · rintro ⟨⟨c₁, hc₁, h₁⟩, ⟨c₂, hc₂, h₂⟩⟩
    exact ⟨c₁ ++ c₂, ⟨c₁, hc₁, c₂, hc₂, rfl⟩, (evalClause_append c₁ c₂ v).mpr ⟨h₁, h₂⟩⟩

/-- Soundness of `ENatLit.negLe` on `ℕ∞`: `evalDNF (negLe t₁ t₂) v` holds iff
`¬(t₁.eval v ≤ t₂.eval v)`. -/
@[simp, grind =]
theorem evalDNF_negLe {β : Type*} (t₁ t₂ : TermNorm β) (v : β → ℕ∞) :
    evalDNF (ENatLit.negLe t₁ t₂) v ↔ ¬ (t₁.eval v ≤ t₂.eval v) := by
  cases t₂ with
  | top => simp
  | zero k =>
    simp only [ENatLit.negLe_zero, evalDNF_cons, evalClause_cons, ENatLit.eval_le,
      TermNorm.eval_zero, evalClause_nil, and_true, evalDNF_nil, or_false, not_le]
    rw [Nat.cast_add, Nat.cast_one, ENat.natCast_add_one_le_iff]
  | var k x =>
    simp only [ENatLit.negLe_var, evalDNF_cons, evalClause_cons, ENatLit.eval_ltTop,
      ENatLit.eval_le, TermNorm.eval_var, evalClause_nil, and_true, evalDNF_nil, or_false, not_le]
    cases hx : v x with
    | top => simp
    | coe nx =>
      simp only [ENat.natCast_lt_top, true_and]
      have hcast1 : (nx : ℕ∞) + ((k + 1 : ℕ) : ℕ∞) = ((nx + k : ℕ) : ℕ∞) + 1 := by
        rw [Nat.cast_add, Nat.cast_one, ← add_assoc, Nat.cast_add]
      have hcast0 : (nx : ℕ∞) + (k : ℕ∞) = ((nx + k : ℕ) : ℕ∞) := (Nat.cast_add nx k).symm
      rw [hcast1, hcast0, ENat.natCast_add_one_le_iff]

/-- Soundness of `ENatLit.negLtTop` on `ℕ∞`. -/
@[grind =]
theorem evalDNF_negLtTop {β : Type*} (x : β) (v : β → ℕ∞) :
    evalDNF (ENatLit.negLtTop x) v ↔ ¬ (v x < ⊤) := by
  simp [ENatLit.negLtTop]

/-- Simultaneous positive and negative normalized-literal DNF compilation for quantifier-free
bounded formulas of `enatOrder`. -/
def toDNFPair {α : Type*} {n : ℕ} : enatOrder.BoundedFormula α n →
    List (List (ENatLit (α ⊕ Fin n))) × List (List (ENatLit (α ⊕ Fin n)))
  | .falsum => ([], [ [] ])
  | .equal t₁ t₂ =>
    let n₁ := TermNorm.ofTerm t₁
    let n₂ := TermNorm.ofTerm t₂
    ([ [.le n₁ n₂, .le n₂ n₁] ], ENatLit.negLe n₁ n₂ ++ ENatLit.negLe n₂ n₁)
  | @BoundedFormula.rel _ _ _ 2 .le ts =>
    let n₁ := TermNorm.ofTerm (ts 0)
    let n₂ := TermNorm.ofTerm (ts 1)
    ([ [.le n₁ n₂] ], ENatLit.negLe n₁ n₂)
  | .imp φ₁ φ₂ =>
    let p₁ := toDNFPair φ₁
    let p₂ := toDNFPair φ₂
    (p₁.2 ++ p₂.1, conjDNF p₁.1 p₂.2)
  | .all _ => ([], [])

@[simp, grind =] lemma toDNFPair_falsum {α : Type*} {n : ℕ} :
    toDNFPair (.falsum : enatOrder.BoundedFormula α n) = ([], [ [] ]) := rfl

@[simp, grind =] lemma toDNFPair_equal {α : Type*} {n : ℕ} (t₁ t₂ : enatOrder.Term (α ⊕ Fin n)) :
    toDNFPair (t₁.bdEqual t₂) =
      ([ [.le (TermNorm.ofTerm t₁) (TermNorm.ofTerm t₂),
          .le (TermNorm.ofTerm t₂) (TermNorm.ofTerm t₁)] ],
        ENatLit.negLe (TermNorm.ofTerm t₁) (TermNorm.ofTerm t₂) ++
          ENatLit.negLe (TermNorm.ofTerm t₂) (TermNorm.ofTerm t₁)) := rfl

@[simp, grind =]
lemma toDNFPair_rel_le {α : Type*} {n : ℕ} (ts : Fin 2 → enatOrder.Term (α ⊕ Fin n)) :
    toDNFPair (BoundedFormula.rel (L := enatOrder) ENatOrderRel.le ts) =
      ([ [.le (TermNorm.ofTerm (ts 0)) (TermNorm.ofTerm (ts 1))] ],
        ENatLit.negLe (TermNorm.ofTerm (ts 0)) (TermNorm.ofTerm (ts 1))) := rfl

@[simp, grind =] lemma toDNFPair_imp {α : Type*} {n : ℕ} (φ₁ φ₂ : enatOrder.BoundedFormula α n) :
    toDNFPair (φ₁.imp φ₂) =
      ((toDNFPair φ₁).2 ++ (toDNFPair φ₂).1, conjDNF (toDNFPair φ₁).1 (toDNFPair φ₂).2) := rfl

@[simp, grind =] lemma toDNFPair_all {α : Type*} {n : ℕ} (φ : enatOrder.BoundedFormula α (n + 1)) :
    toDNFPair φ.all = ([], []) := rfl

/-- Semantic soundness of `toDNFPair` on `ℕ∞`: for every quantifier-free formula `ψ`,
`(toDNFPair ψ).1` evaluates to `ψ` and `(toDNFPair ψ).2` evaluates to `¬ψ`. -/
theorem evalDNF_toDNFPair {α : Type*} {n : ℕ} {ψ : enatOrder.BoundedFormula α n} (hψ : ψ.IsQF)
    (v : α → ℕ∞) (xs : Fin n → ℕ∞) :
    (evalDNF (toDNFPair ψ).1 (Sum.elim v xs) ↔ ψ.Realize v xs) ∧
      (evalDNF (toDNFPair ψ).2 (Sum.elim v xs) ↔ ¬ ψ.Realize v xs) := by
  induction hψ with
  | falsum =>
    have hbot : ¬ (falsum : enatOrder.BoundedFormula α n).Realize v xs := False.elim
    simp [toDNFPair, hbot]
  | of_isAtomic hA =>
    cases hA with
    | equal t₁ t₂ =>
      simp only [toDNFPair_equal, evalDNF_cons, evalClause_cons, ENatLit.eval_le,
        TermNorm.eval_ofTerm, evalClause_nil, and_true, evalDNF_nil, or_false, evalDNF_append,
        evalDNF_negLe, realize_bdEqual, le_antisymm_iff]
      tauto
    | @rel l R ts =>
      rcases R with _ | _
      have hrel : (Relations.boundedFormula (L := enatOrder) ENatOrderRel.le ts).Realize v xs ↔
          (ts 0).realize (Sum.elim v xs) ≤ (ts 1).realize (Sum.elim v xs) := Iff.rfl
      rw [hrel]
      simp [Relations.boundedFormula]
  | imp _ _ ih₁ ih₂ =>
    rw [toDNFPair_imp, evalDNF_append, evalDNF_conjDNF, realize_imp, ih₁.1, ih₁.2, ih₂.1, ih₂.2]
    tauto

end TermNormAndLiteralDNF

section SingleExistentialElimination

variable {α : Type*} {n : ℕ}

/-- Converts a list of `ENatLit`s into a quantifier-free conjunctive bounded formula. -/
def clauseToFormula (C : List (ENatLit (α ⊕ Fin n))) : enatOrder.BoundedFormula α n :=
  listInf (C.map ENatLit.toFormula)

@[simp, grind =]
lemma clauseToFormula_nil : clauseToFormula ([] : List (ENatLit (α ⊕ Fin n))) = ⊤ := rfl

@[simp, grind =]
lemma clauseToFormula_cons (lit : ENatLit (α ⊕ Fin n)) (C : List (ENatLit (α ⊕ Fin n))) :
    clauseToFormula (lit :: C) = lit.toFormula ⊓ clauseToFormula C := rfl

/-- `clauseToFormula C` is quantifier-free for every literal clause `C`. -/
theorem isQF_clauseToFormula (C : List (ENatLit (α ⊕ Fin n))) : (clauseToFormula C).IsQF := by
  refine IsQF.listInf fun φ hφ ↦ ?_
  rcases List.mem_map.mp hφ with ⟨lit, _, rfl⟩
  exact lit.isQF_toFormula

@[simp, grind =]
theorem realize_clauseToFormula (C : List (ENatLit (α ⊕ Fin n))) (v : α → ℕ∞) (xs : Fin n → ℕ∞) :
    (clauseToFormula C).Realize v xs ↔ evalClause C (Sum.elim v xs) := by
  simp [clauseToFormula, evalClause]

/-- Substitutes the innermost bound variable `Sum.inr (Fin.last n)` with `⊤` in a `TermNorm`. -/
def substTopTermNorm (t : TermNorm (α ⊕ Fin (n + 1))) : TermNorm (α ⊕ Fin n) :=
  match t with
  | .zero k => .zero k
  | .top => .top
  | .var k v =>
    match splitLastVar v with
    | none => .top
    | some w => .var k w

/-- Evaluates `substTopTermNorm t` at `(v, xs)` as `t` evaluated at `(v, snoc xs ⊤)`. -/
@[simp, grind =]
theorem eval_substTopTermNorm (t : TermNorm (α ⊕ Fin (n + 1))) (v : α → ℕ∞) (xs : Fin n → ℕ∞) :
    (substTopTermNorm t).eval (Sum.elim v xs) = t.eval (Sum.elim v (Fin.snoc xs ⊤)) := by
  cases t with
  | zero k => rfl
  | top => rfl
  | var k u =>
    dsimp only [substTopTermNorm]
    rcases h : splitLastVar u with _ | w
    · rw [splitLastVar_eq_none_iff.mp h]; simp
    · rw [← splitLastVar_eq_some_iff.mp h]; simp [sum_elim_snoc_map_castSucc]

/-- Substitutes `x ↦ ⊤` in a single `ENatLit`, returning `none` if `⊤ < ⊤` arises. -/
def substTopLit (lit : ENatLit (α ⊕ Fin (n + 1))) : Option (ENatLit (α ⊕ Fin n)) :=
  match lit with
  | .le t₁ t₂ => some (.le (substTopTermNorm t₁) (substTopTermNorm t₂))
  | .ltTop u =>
    match splitLastVar u with
    | none => none
    | some w => some (.ltTop w)

/-- Substitutes `x ↦ ⊤` across an entire conjunctive clause, returning `none` if `x < ⊤` appears. -/
def substTopClause : List (ENatLit (α ⊕ Fin (n + 1))) → Option (List (ENatLit (α ⊕ Fin n)))
  | [] => some []
  | lit :: C =>
    match substTopLit lit, substTopClause C with
    | some lit', some C' => some (lit' :: C')
    | _, _ => none

/-- Disjunct 1 of existential elimination (`x = ⊤`). -/
def elimClauseTop (C : List (ENatLit (α ⊕ Fin (n + 1)))) : enatOrder.BoundedFormula α n :=
  match substTopClause C with
  | none => ⊥
  | some C' => clauseToFormula C'

/-- `elimClauseTop C` is quantifier-free for every literal clause `C`. -/
theorem isQF_elimClauseTop (C : List (ENatLit (α ⊕ Fin (n + 1)))) : (elimClauseTop C).IsQF := by
  dsimp only [elimClauseTop]
  cases substTopClause C with
  | none => exact isQF_bot
  | some C' => exact isQF_clauseToFormula C'

/-- Soundness of Disjunct 1 (`x = ⊤`) on `ℕ∞`. -/
theorem realize_elimClauseTop (C : List (ENatLit (α ⊕ Fin (n + 1))))
    (v : α → ℕ∞) (xs : Fin n → ℕ∞) :
    (elimClauseTop C).Realize v xs ↔ evalClause C (Sum.elim v (Fin.snoc xs ⊤)) := by
  dsimp only [elimClauseTop]
  induction C with
  | nil => simp [substTopClause]
  | cons lit C ih =>
    have hlit : match substTopLit lit with
        | none => ¬ lit.eval (Sum.elim v (Fin.snoc xs ⊤))
        | some lit' => lit'.eval (Sum.elim v xs) ↔ lit.eval (Sum.elim v (Fin.snoc xs ⊤)) := by
      cases lit with
      | le t₁ t₂ => simp [substTopLit]
      | ltTop u =>
        dsimp only [substTopLit]
        rcases h : splitLastVar u with _ | w
        · rw [splitLastVar_eq_none_iff.mp h]; simp
        · rw [← splitLastVar_eq_some_iff.mp h]; simp [sum_elim_snoc_map_castSucc]
    dsimp only [substTopClause]
    rcases h1 : substTopLit lit with _ | lit' <;> rcases h2 : substTopClause C with _ | C'
    · rw [h1] at hlit; dsimp only at hlit; simp [hlit]
    · rw [h1] at hlit; dsimp only at hlit; simp [hlit]
    · rw [h2] at ih
      simp only [realize_bot, evalClause_cons, false_iff, not_and]
      intro _; rwa [realize_bot, false_iff] at ih
    · rw [h1] at hlit; dsimp only at hlit
      rw [h2, realize_clauseToFormula] at ih
      rw [realize_clauseToFormula, evalClause_cons, evalClause_cons, hlit, ih]

/-- Builds a `TermNorm` from an offset `k` and optional outer variable `Option (α ⊕ Fin n)`. -/
def mkTermNorm (k : ℕ) : Option (α ⊕ Fin n) → TermNorm (α ⊕ Fin n)
  | none => .zero k
  | some w => .var k w

@[simp, grind =]
lemma mkTermNorm_none (k : ℕ) : mkTermNorm k (none : Option (α ⊕ Fin n)) = .zero k := rfl

@[simp, grind =]
lemma mkTermNorm_some (k : ℕ) (w : α ⊕ Fin n) : mkTermNorm k (some w) = .var k w := rfl

/-- Accumulator state for eliminating a finite witness `x = (m : ℕ) < ⊤` from a literal clause. -/
structure FiniteElimState (α : Type*) (n : ℕ) where
  /-- Whether a direct contradiction with `x < ⊤` has been detected. -/
  contradiction : Bool
  /-- Outer side-condition literals over `α ⊕ Fin n`. -/
  side : List (ENatLit (α ⊕ Fin n))
  /-- Lower bounds `(c, d, wOpt)` representing `(wOpt + c) ≤ x + d`. -/
  lowers : List (ℕ × ℕ × Option (α ⊕ Fin n))
  /-- Upper bounds `(a, b, uOpt)` representing `x + a ≤ (uOpt + b)`. -/
  uppers : List (ℕ × ℕ × Option (α ⊕ Fin n))

/-- Processes one literal under the finite-witness assumption `x = (m : ℕ) < ⊤`. -/
def stepFiniteLit (lit : ENatLit (α ⊕ Fin (n + 1))) (st : FiniteElimState α n) :
    FiniteElimState α n :=
  match lit with
  | .ltTop u =>
    match splitLastVar u with
    | none => st
    | some w => { st with side := .ltTop w :: st.side }
  | .le t₁ t₂ =>
    match t₁, t₂ with
    | _, .top => st
    | .top, .zero _ => { st with side := .le .top (.zero 0) :: st.side }
    | .top, .var d u =>
      match splitLastVar u with
      | none => { st with contradiction := true }
      | some u' => { st with side := .le .top (.var d u') :: st.side }
    | .zero c, .zero d => { st with side := .le (.zero c) (.zero d) :: st.side }
    | .zero c, .var d u =>
      match splitLastVar u with
      | none => { st with lowers := (c, d, none) :: st.lowers }
      | some u' => { st with side := .le (.zero c) (.var d u') :: st.side }
    | .var a v, .zero b =>
      match splitLastVar v with
      | none =>
        { st with
          side := .le (.zero a) (.zero b) :: st.side
          uppers := (a, b, none) :: st.uppers }
      | some v' => { st with side := .le (.var a v') (.zero b) :: st.side }
    | .var a v, .var b u =>
      match splitLastVar v, splitLastVar u with
      | none, none => if a ≤ b then st else { st with contradiction := true }
      | none, some u' =>
        { st with
          side := .le (.zero a) (.var b u') :: st.side
          uppers := (a, b, some u') :: st.uppers }
      | some v', none =>
        { st with
          side := .ltTop v' :: st.side
          lowers := (a, b, some v') :: st.lowers }
      | some v', some u' => { st with side := .le (.var a v') (.var b u') :: st.side }

/-- Folds `stepFiniteLit` across a clause `C` starting from the empty state. -/
def scanFiniteClause (C : List (ENatLit (α ⊕ Fin (n + 1)))) : FiniteElimState α n :=
  C.foldr stepFiniteLit ⟨false, [], [], []⟩

@[simp] private lemma scanFiniteClause_nil :
    scanFiniteClause ([] : List (ENatLit (α ⊕ Fin (n + 1)))) = ⟨false, [], [], []⟩ := rfl

@[simp] private lemma scanFiniteClause_cons (lit : ENatLit (α ⊕ Fin (n + 1)))
    (C : List (ENatLit (α ⊕ Fin (n + 1)))) :
    scanFiniteClause (lit :: C) = stepFiniteLit lit (scanFiniteClause C) := rfl

/-- Disjunct 2 of existential elimination (`x < ⊤`, i.e., `x = (m : ℕ)`). -/
def elimClauseFin (C : List (ENatLit (α ⊕ Fin (n + 1)))) : enatOrder.BoundedFormula α n :=
  let st := scanFiniteClause C
  if st.contradiction then ⊥
  else
    let pairs := st.lowers.flatMap fun ⟨c, d, wOpt⟩ ↦
      st.uppers.map fun ⟨a, b, uOpt⟩ ↦
        ENatLit.le (mkTermNorm (c + a) wOpt) (mkTermNorm (d + b) uOpt)
    clauseToFormula (st.side ++ pairs)

/-- `elimClauseFin C` is quantifier-free for every literal clause `C`. -/
theorem isQF_elimClauseFin (C : List (ENatLit (α ⊕ Fin (n + 1)))) : (elimClauseFin C).IsQF := by
  dsimp only [elimClauseFin]
  split_ifs
  · exact isQF_bot
  · exact isQF_clauseToFormula _

private def FiniteStateHoldsAt (st : FiniteElimState α n) (env : α ⊕ Fin n → ℕ∞) (m : ℕ) : Prop :=
  st.contradiction = false ∧
    evalClause st.side env ∧
    (∀ e ∈ st.lowers, (mkTermNorm e.1 e.2.2).eval env ≤ (m + e.2.1 : ℕ) ∧
      ∀ w, e.2.2 = some w → env w < ⊤) ∧
    (∀ u ∈ st.uppers, ((m + u.1 : ℕ) : ℕ∞) ≤ (mkTermNorm u.2.1 u.2.2).eval env)

private lemma finiteStateHoldsAt_stepFiniteLit (lit : ENatLit (α ⊕ Fin (n + 1)))
    (st : FiniteElimState α n) (v : α → ℕ∞) (xs : Fin n → ℕ∞) (m : ℕ) :
    FiniteStateHoldsAt (stepFiniteLit lit st) (Sum.elim v xs) m ↔
      lit.eval (Sum.elim v (Fin.snoc xs (m : ℕ∞))) ∧
        FiniteStateHoldsAt st (Sum.elim v xs) m := by
  have hcast_add : ∀ k : ℕ, (m : ℕ∞) + (k : ℕ∞) = ((m + k : ℕ) : ℕ∞) :=
    fun k ↦ (Nat.cast_add m k).symm
  cases lit with
  | ltTop u =>
    dsimp only [stepFiniteLit]
    rcases h : splitLastVar u with _ | w
    · rw [splitLastVar_eq_none_iff.mp h]; simp [FiniteStateHoldsAt]
    · rw [← splitLastVar_eq_some_iff.mp h]
      simp only [FiniteStateHoldsAt, evalClause_cons, ENatLit.eval_ltTop,
        sum_elim_snoc_map_castSucc]
      tauto
  | le t₁ t₂ =>
    cases t₂ with
    | top => cases t₁ <;> simp [stepFiniteLit, FiniteStateHoldsAt]
    | zero d =>
      cases t₁ with
      | top =>
        simp only [stepFiniteLit, FiniteStateHoldsAt, evalClause_cons, ENatLit.eval_le,
          TermNorm.eval_top, TermNorm.eval_zero, top_le_iff, ENat.natCast_ne_top,
          Nat.cast_zero, ENat.zero_ne_top]
        tauto
      | zero c =>
        simp only [stepFiniteLit, FiniteStateHoldsAt, evalClause_cons, ENatLit.eval_le,
          TermNorm.eval_zero]
        tauto
      | var a u =>
        dsimp only [stepFiniteLit]
        rcases h : splitLastVar u with _ | u'
        · rw [splitLastVar_eq_none_iff.mp h]
          simp only [FiniteStateHoldsAt, evalClause_cons, ENatLit.eval_le, TermNorm.eval_zero,
            TermNorm.eval_var, Sum.elim_inr, Fin.snoc_last, List.mem_cons, forall_eq_or_imp,
            mkTermNorm_none, hcast_add, ENat.natCast_le_natCast]
          exact ⟨fun ⟨hc, ⟨_, hs⟩, hl, hu1, hu⟩ ↦ ⟨hu1, hc, hs, hl, hu⟩,
            fun ⟨hm, hc, hs, hl, hu⟩ ↦ ⟨hc, ⟨by omega, hs⟩, hl, hm, hu⟩⟩
        · rw [← splitLastVar_eq_some_iff.mp h]
          simp only [FiniteStateHoldsAt, evalClause_cons, ENatLit.eval_le, TermNorm.eval_var,
            TermNorm.eval_zero, sum_elim_snoc_map_castSucc]
          tauto
    | var b u =>
      cases t₁ with
      | top =>
        dsimp only [stepFiniteLit]
        rcases h : splitLastVar u with _ | u'
        · rw [splitLastVar_eq_none_iff.mp h]
          simp only [FiniteStateHoldsAt, Bool.true_eq_false, false_and, ENatLit.eval_le,
            TermNorm.eval_top, TermNorm.eval_var, Sum.elim_inr, Fin.snoc_last, hcast_add,
            top_le_iff, ENat.natCast_ne_top]
        · rw [← splitLastVar_eq_some_iff.mp h]
          simp only [FiniteStateHoldsAt, evalClause_cons, ENatLit.eval_le, TermNorm.eval_top,
            TermNorm.eval_var, sum_elim_snoc_map_castSucc]
          tauto
      | zero c =>
        dsimp only [stepFiniteLit]
        rcases h : splitLastVar u with _ | u'
        · rw [splitLastVar_eq_none_iff.mp h]
          simp only [FiniteStateHoldsAt, ENatLit.eval_le, TermNorm.eval_zero, TermNorm.eval_var,
            Sum.elim_inr, Fin.snoc_last, List.mem_cons, forall_eq_or_imp, mkTermNorm_none,
            reduceCtorEq, false_implies, implies_true, and_true, hcast_add]
          tauto
        · rw [← splitLastVar_eq_some_iff.mp h]
          simp only [FiniteStateHoldsAt, evalClause_cons, ENatLit.eval_le, TermNorm.eval_zero,
            TermNorm.eval_var, sum_elim_snoc_map_castSucc]
          tauto
      | var a w =>
        dsimp only [stepFiniteLit]
        rcases hw : splitLastVar w with _ | w' <;> rcases hu : splitLastVar u with _ | u'
        · rw [splitLastVar_eq_none_iff.mp hw, splitLastVar_eq_none_iff.mp hu]
          split_ifs with hab
          · simp only [ENatLit.eval_le, TermNorm.eval_var, Sum.elim_inr, Fin.snoc_last, hcast_add,
              ENat.natCast_le_natCast]
            exact ⟨fun h ↦ ⟨by omega, h⟩, fun ⟨_, h⟩ ↦ h⟩
          · simp only [FiniteStateHoldsAt, Bool.true_eq_false, false_and, ENatLit.eval_le,
              TermNorm.eval_var, Sum.elim_inr, Fin.snoc_last, hcast_add, ENat.natCast_le_natCast,
              false_iff, not_and]
            intro hm; omega
        · rw [splitLastVar_eq_none_iff.mp hw, ← splitLastVar_eq_some_iff.mp hu]
          simp only [FiniteStateHoldsAt, evalClause_cons, ENatLit.eval_le, TermNorm.eval_zero,
            TermNorm.eval_var, Sum.elim_inr, Fin.snoc_last, sum_elim_snoc_map_castSucc,
            List.mem_cons, forall_eq_or_imp, mkTermNorm_some, hcast_add]
          refine ⟨fun ⟨hc, ⟨_, hs⟩, hl, hu1, hu⟩ ↦ ⟨hu1, hc, hs, hl, hu⟩,
            fun ⟨hm, hc, hs, hl, hu⟩ ↦ ?_⟩
          have ha : (a : ℕ∞) ≤ Sum.elim v xs u' + (b : ℕ∞) :=
            le_trans (ENat.natCast_le_natCast.mpr (Nat.le_add_left a m)) hm
          exact ⟨hc, ⟨ha, hs⟩, hl, hm, hu⟩
        · rw [← splitLastVar_eq_some_iff.mp hw, splitLastVar_eq_none_iff.mp hu]
          simp only [FiniteStateHoldsAt, evalClause_cons, ENatLit.eval_ltTop, ENatLit.eval_le,
            TermNorm.eval_var, Sum.elim_inr, Fin.snoc_last, sum_elim_snoc_map_castSucc,
            List.mem_cons, forall_eq_or_imp, mkTermNorm_some, Option.some.injEq, forall_eq',
            hcast_add]
          refine ⟨fun ⟨hc, ⟨_, hs⟩, ⟨⟨hl1, _⟩, hl⟩, hu⟩ ↦ ⟨hl1, hc, hs, hl, hu⟩,
            fun ⟨hm, hc, hs, hl, hu⟩ ↦ ?_⟩
          have hw_lt : Sum.elim v xs w' < ⊤ :=
            (ENat.add_lt_top.mp (lt_of_le_of_lt hm (ENat.natCast_lt_top _))).1
          exact ⟨hc, ⟨hw_lt, hs⟩, ⟨⟨hm, hw_lt⟩, hl⟩, hu⟩
        · rw [← splitLastVar_eq_some_iff.mp hw, ← splitLastVar_eq_some_iff.mp hu]
          simp only [FiniteStateHoldsAt, evalClause_cons, ENatLit.eval_le, TermNorm.eval_var,
            sum_elim_snoc_map_castSucc]
          tauto

private lemma finiteStateHoldsAt_scanFiniteClause (C : List (ENatLit (α ⊕ Fin (n + 1))))
    (v : α → ℕ∞) (xs : Fin n → ℕ∞) (m : ℕ) :
    FiniteStateHoldsAt (scanFiniteClause C) (Sum.elim v xs) m ↔
      evalClause C (Sum.elim v (Fin.snoc xs (m : ℕ∞))) := by
  induction C with
  | nil => simp [FiniteStateHoldsAt]
  | cons lit C ih =>
    rw [scanFiniteClause_cons, finiteStateHoldsAt_stepFiniteLit, ih, evalClause_cons]

private lemma ltTop_mem_side_stepFiniteLit (lit : ENatLit (α ⊕ Fin (n + 1)))
    (st : FiniteElimState α n)
    (hst : ∀ e ∈ st.lowers, ∀ w, e.2.2 = some w → ENatLit.ltTop w ∈ st.side) :
    ∀ e ∈ (stepFiniteLit lit st).lowers, ∀ w, e.2.2 = some w →
      ENatLit.ltTop w ∈ (stepFiniteLit lit st).side := by
  intro e he w hw
  cases lit with
  | ltTop u =>
    cases h : splitLastVar u <;> simp only [stepFiniteLit, h] at he ⊢
    · exact hst e he w hw
    · exact List.mem_cons_of_mem _ (hst e he w hw)
  | le t₁ t₂ =>
    cases t₂ with
    | top => cases t₁ <;> exact hst e he w hw
    | zero d =>
      cases t₁ with
      | top => exact List.mem_cons_of_mem _ (hst e he w hw)
      | zero c => exact List.mem_cons_of_mem _ (hst e he w hw)
      | var a u =>
        cases h : splitLastVar u <;> simp only [stepFiniteLit, h] at he ⊢ <;>
          exact List.mem_cons_of_mem _ (hst e he w hw)
    | var b u =>
      cases t₁ with
      | top =>
        cases h : splitLastVar u <;> simp only [stepFiniteLit, h] at he ⊢
        · exact hst e he w hw
        · exact List.mem_cons_of_mem _ (hst e he w hw)
      | zero c =>
        cases h : splitLastVar u <;> simp only [stepFiniteLit, h] at he ⊢
        · rcases List.mem_cons.mp he with rfl | he'
          · simp at hw
          · exact hst e he' w hw
        · exact List.mem_cons_of_mem _ (hst e he w hw)
      | var a u₁ =>
        cases h₁ : splitLastVar u₁ <;> cases h₂ : splitLastVar u <;>
          simp only [stepFiniteLit, h₁, h₂] at he ⊢
        · split_ifs at he ⊢ <;> exact hst e he w hw
        · exact List.mem_cons_of_mem _ (hst e he w hw)
        · rcases List.mem_cons.mp he with rfl | he'
          · simp only [Option.some.injEq] at hw; subst hw; exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (hst e he' w hw)
        · exact List.mem_cons_of_mem _ (hst e he w hw)

private lemma ltTop_mem_side_of_mem_lowers (C : List (ENatLit (α ⊕ Fin (n + 1)))) :
    ∀ e ∈ (scanFiniteClause C).lowers, ∀ w, e.2.2 = some w →
      ENatLit.ltTop w ∈ (scanFiniteClause C).side := by
  induction C with
  | nil => simp
  | cons lit C ih => exact ltTop_mem_side_stepFiniteLit lit (scanFiniteClause C) ih

private lemma nonneg_mem_side_stepFiniteLit (lit : ENatLit (α ⊕ Fin (n + 1)))
    (st : FiniteElimState α n)
    (hst : ∀ u ∈ st.uppers, ENatLit.le (.zero u.1) (mkTermNorm u.2.1 u.2.2) ∈ st.side) :
    ∀ u ∈ (stepFiniteLit lit st).uppers,
      ENatLit.le (.zero u.1) (mkTermNorm u.2.1 u.2.2) ∈ (stepFiniteLit lit st).side := by
  intro u hu
  cases lit with
  | ltTop x =>
    cases h : splitLastVar x <;> simp only [stepFiniteLit, h] at hu ⊢
    · exact hst u hu
    · exact List.mem_cons_of_mem _ (hst u hu)
  | le t₁ t₂ =>
    cases t₂ with
    | top => cases t₁ <;> exact hst u hu
    | zero b =>
      cases t₁ with
      | top => exact List.mem_cons_of_mem _ (hst u hu)
      | zero c => exact List.mem_cons_of_mem _ (hst u hu)
      | var a x =>
        cases h : splitLastVar x <;> simp only [stepFiniteLit, h] at hu ⊢
        · rcases List.mem_cons.mp hu with rfl | hu'
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (hst u hu')
        · exact List.mem_cons_of_mem _ (hst u hu)
    | var b x₂ =>
      cases t₁ with
      | top =>
        cases h : splitLastVar x₂ <;> simp only [stepFiniteLit, h] at hu ⊢
        · exact hst u hu
        · exact List.mem_cons_of_mem _ (hst u hu)
      | zero c =>
        cases h : splitLastVar x₂ <;> simp only [stepFiniteLit, h] at hu ⊢
        · exact hst u hu
        · exact List.mem_cons_of_mem _ (hst u hu)
      | var a x₁ =>
        cases h₁ : splitLastVar x₁ <;> cases h₂ : splitLastVar x₂ <;>
          simp only [stepFiniteLit, h₁, h₂] at hu ⊢
        · split_ifs at hu ⊢ <;> exact hst u hu
        · rcases List.mem_cons.mp hu with rfl | hu'
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (hst u hu')
        · exact List.mem_cons_of_mem _ (hst u hu)
        · exact List.mem_cons_of_mem _ (hst u hu)

private lemma nonneg_mem_side_of_mem_uppers (C : List (ENatLit (α ⊕ Fin (n + 1)))) :
    ∀ u ∈ (scanFiniteClause C).uppers,
      ENatLit.le (.zero u.1) (mkTermNorm u.2.1 u.2.2) ∈ (scanFiniteClause C).side := by
  induction C with
  | nil => simp
  | cons lit C ih => exact nonneg_mem_side_stepFiniteLit lit (scanFiniteClause C) ih

private def lowerBoundNat (env : α ⊕ Fin n → ℕ∞) (e : ℕ × ℕ × Option (α ⊕ Fin n)) : ℕ :=
  match e.2.2 with
  | none => e.1 - e.2.1
  | some w => (env w).toNat + e.1 - e.2.1

/-- Soundness of Disjunct 2 (`x = (m : ℕ) < ⊤`) on `ℕ∞`: a finite natural witness `m : ℕ`
satisfies `C` if and only if `elimClauseFin C` holds. -/
theorem realize_elimClauseFin (C : List (ENatLit (α ⊕ Fin (n + 1))))
    (v : α → ℕ∞) (xs : Fin n → ℕ∞) :
    (elimClauseFin C).Realize v xs ↔
      ∃ m : ℕ, evalClause C (Sum.elim v (Fin.snoc xs (m : ℕ∞))) := by
  simp_rw [← finiteStateHoldsAt_scanFiniteClause]
  let st := scanFiniteClause C
  let env := Sum.elim v xs
  change (elimClauseFin C).Realize v xs ↔ ∃ m : ℕ, FiniteStateHoldsAt st env m
  dsimp only [elimClauseFin]
  split_ifs with hcontra
  · refine ⟨False.elim, fun ⟨_, hc, _⟩ ↦ ?_⟩
    rw [hcontra] at hc
    exact Bool.noConfusion hc
  · have hcf : st.contradiction = false := Bool.eq_false_iff.mpr hcontra
    rw [realize_clauseToFormula, evalClause_append]
    constructor
    · rintro ⟨hside, hpairs⟩
      have hfin_lowers : ∀ e ∈ st.lowers, ∀ w, e.2.2 = some w → env w < ⊤ :=
        fun e he w hw ↦ hside (.ltTop w) (ltTop_mem_side_of_mem_lowers C e he w hw)
      have hnonneg_uppers : ∀ u ∈ st.uppers,
          ((u.1 : ℕ) : ℕ∞) ≤ (mkTermNorm u.2.1 u.2.2).eval env :=
        fun u hu ↦ hside _ (nonneg_mem_side_of_mem_uppers C u hu)
      let m : ℕ := (st.lowers.map (lowerBoundNat env)).foldr max 0
      refine ⟨m, hcf, hside, ?_, ?_⟩
      · intro e he
        refine ⟨?_, hfin_lowers e he⟩
        have hm_ge : lowerBoundNat env e ≤ m :=
          List.le_foldr_max_of_mem 0 _ _ (List.mem_cons_of_mem 0 (List.mem_map_of_mem he))
        rcases he_opt : e.2.2 with _ | w
        · simp only [lowerBoundNat, he_opt] at hm_ge
          rw [mkTermNorm_none, TermNorm.eval_zero, ENat.natCast_le_natCast]
          omega
        · have hw_lt : env w < ⊤ := hfin_lowers e he w he_opt
          have hw_cast : ((env w).toNat : ℕ∞) = env w := ENat.natCast_toNat hw_lt.ne
          simp only [lowerBoundNat, he_opt] at hm_ge
          rw [mkTermNorm_some, TermNorm.eval_var, ← hw_cast, ← Nat.cast_add,
            ENat.natCast_le_natCast]
          omega
      · intro u hu
        have hm_mem : m ∈ 0 :: st.lowers.map (lowerBoundNat env) :=
          List.foldr_max_mem 0 (st.lowers.map (lowerBoundNat env))
        rcases List.mem_cons.mp hm_mem with hm0 | hm_low
        · rw [hm0, Nat.zero_add]; exact hnonneg_uppers u hu
        · rcases List.mem_map.mp hm_low with ⟨e, he, hm_eq⟩
          by_cases hm_zero : m = 0
          · rw [hm_zero, Nat.zero_add]; exact hnonneg_uppers u hu
          · have hpair_mem :
                ENatLit.le (mkTermNorm (e.1 + u.1) e.2.2) (mkTermNorm (e.2.1 + u.2.1) u.2.2) ∈
                  st.lowers.flatMap (fun ⟨c, d, wOpt⟩ ↦
                    st.uppers.map fun ⟨a, b, uOpt⟩ ↦
                      ENatLit.le (mkTermNorm (c + a) wOpt) (mkTermNorm (d + b) uOpt)) :=
              List.mem_flatMap.mpr ⟨e, he, List.mem_map_of_mem hu⟩
            have hp : (mkTermNorm (e.1 + u.1) e.2.2).eval env ≤
                (mkTermNorm (e.2.1 + u.2.1) u.2.2).eval env := hpairs _ hpair_mem
            have hlhs_val : ((m + u.1 + e.2.1 : ℕ) : ℕ∞) =
                (mkTermNorm (e.1 + u.1) e.2.2).eval env := by
              rcases he_opt : e.2.2 with _ | w
              · simp only [lowerBoundNat, he_opt] at hm_eq
                rw [mkTermNorm_none, TermNorm.eval_zero, ENat.natCast_inj]
                omega
              · have hw_lt : env w < ⊤ := hfin_lowers e he w he_opt
                have hw_cast : ((env w).toNat : ℕ∞) = env w := ENat.natCast_toNat hw_lt.ne
                simp only [lowerBoundNat, he_opt] at hm_eq
                rw [mkTermNorm_some, TermNorm.eval_var, ← hw_cast, ← Nat.cast_add,
                  ENat.natCast_inj]
                omega
            have hrhs_val : (mkTermNorm (e.2.1 + u.2.1) u.2.2).eval env =
                (mkTermNorm u.2.1 u.2.2).eval env + (e.2.1 : ℕ∞) := by
              rcases u.2.2 with _ | u_var
              · simp [Nat.cast_add, add_comm]
              · simp [Nat.cast_add, add_assoc, add_comm (e.2.1 : ℕ∞)]
            rw [← hlhs_val, hrhs_val, Nat.cast_add] at hp
            exact (ENat.add_le_add_iff_right (ENat.natCast_ne_top e.2.1)).mp hp
    · rintro ⟨m, _, hside, hlow, hupp⟩
      refine ⟨hside, ?_⟩
      intro lit hlit
      simp only [List.mem_flatMap, List.mem_map] at hlit
      rcases hlit with ⟨⟨c, d, wOpt⟩, he, ⟨a, b, uOpt⟩, hu, rfl⟩
      rw [ENatLit.eval_le]
      have hl : (mkTermNorm c wOpt).eval env ≤ ((m + d : ℕ) : ℕ∞) := (hlow (c, d, wOpt) he).1
      have hr : ((m + a : ℕ) : ℕ∞) ≤ (mkTermNorm b uOpt).eval env := hupp (a, b, uOpt) hu
      have hl_add : (mkTermNorm (c + a) wOpt).eval env ≤ ((m + d + a : ℕ) : ℕ∞) := by
        rcases wOpt with _ | w
        · rw [mkTermNorm_none, TermNorm.eval_zero, ENat.natCast_le_natCast] at hl ⊢
          omega
        · rw [mkTermNorm_some, TermNorm.eval_var] at hl ⊢
          rw [Nat.cast_add c a, ← add_assoc, Nat.cast_add (m + d) a]
          exact add_le_add hl le_rfl
      have hr_add : ((m + d + a : ℕ) : ℕ∞) ≤ (mkTermNorm (d + b) uOpt).eval env := by
        have hma : ((m + d + a : ℕ) : ℕ∞) = ((m + a : ℕ) : ℕ∞) + (d : ℕ∞) := by
          rw [show m + d + a = m + a + d by omega, Nat.cast_add]
        have hrhs : (mkTermNorm (d + b) uOpt).eval env =
            (mkTermNorm b uOpt).eval env + (d : ℕ∞) := by
          rcases uOpt with _ | u_var
          · simp [Nat.cast_add, add_comm]
          · simp [Nat.cast_add, add_assoc, add_comm (d : ℕ∞)]
        rw [hma, hrhs]
        exact add_le_add hr le_rfl
      exact hl_add.trans hr_add

/-- Eliminates `∃ x` from a single conjunctive clause `C` as `elimClauseTop C ⊔ elimClauseFin C`. -/
def elimClause (C : List (ENatLit (α ⊕ Fin (n + 1)))) : enatOrder.BoundedFormula α n :=
  elimClauseTop C ⊔ elimClauseFin C

/-- Definitional expansion of `enatOrder.elimClause`. -/
lemma elimClause_def (C : List (ENatLit (α ⊕ Fin (n + 1)))) :
    elimClause C = elimClauseTop C ⊔ elimClauseFin C := rfl

/-- `elimClause C` is quantifier-free. -/
theorem isQF_elimClause (C : List (ENatLit (α ⊕ Fin (n + 1)))) : (elimClause C).IsQF :=
  (isQF_elimClauseTop C).sup (isQF_elimClauseFin C)

/-- Exactness of `elimClause` on `ℕ∞`. -/
theorem realize_elimClause (C : List (ENatLit (α ⊕ Fin (n + 1))))
    (v : α → ℕ∞) (xs : Fin n → ℕ∞) :
    (elimClause C).Realize v xs ↔
      ∃ x : ℕ∞, evalClause C (Sum.elim v (Fin.snoc xs x)) := by
  rw [elimClause, realize_sup, realize_elimClauseTop, realize_elimClauseFin]
  refine ⟨fun h ↦ h.elim (fun htop ↦ ⟨⊤, htop⟩) (fun ⟨m, hm⟩ ↦ ⟨(m : ℕ∞), hm⟩), fun ⟨x, hx⟩ ↦ ?_⟩
  cases x with
  | top => exact Or.inl hx
  | coe m => exact Or.inr ⟨m, hx⟩

/-- Computable single-existential quantifier elimination operator for `enatOrder`: compiles `ψ` via
`toDNFPair` and takes the finite disjunction of `elimClause` over all positive DNF clauses. -/
def elimEx (ψ : enatOrder.BoundedFormula α (n + 1)) : enatOrder.BoundedFormula α n :=
  listSup ((toDNFPair ψ).1.map elimClause)

/-- Definitional expansion of `enatOrder.elimEx`. -/
lemma elimEx_def (ψ : enatOrder.BoundedFormula α (n + 1)) :
    elimEx ψ = listSup ((toDNFPair ψ).1.map elimClause) := rfl

/-- `enatOrder.elimEx ψ` is unconditionally quantifier-free for every bounded formula `ψ`. -/
theorem isQF_elimEx (ψ : enatOrder.BoundedFormula α (n + 1)) : (elimEx ψ).IsQF := by
  refine IsQF.listSup fun χ hχ ↦ ?_
  rcases List.mem_map.mp hχ with ⟨C, _, rfl⟩
  exact isQF_elimClause C

/-- Exactness of `enatOrder.elimEx` on `ℕ∞` for every quantifier-free bounded formula `ψ`. -/
theorem realize_elimEx {ψ : enatOrder.BoundedFormula α (n + 1)} (hψ : ψ.IsQF)
    (v : α → ℕ∞) (xs : Fin n → ℕ∞) :
    (elimEx ψ).Realize v xs ↔ ψ.ex.Realize v xs := by
  rw [elimEx, realize_listSup, realize_ex]
  simp only [List.mem_map, exists_exists_and_eq_and, realize_elimClause]
  have hDNF : ∀ x : ℕ∞,
      evalDNF (toDNFPair ψ).1 (Sum.elim v (Fin.snoc xs x)) ↔ ψ.Realize v (Fin.snoc xs x) :=
    fun x ↦ (evalDNF_toDNFPair hψ v (Fin.snoc xs x)).1
  simp_rw [← hDNF, evalDNF]
  exact ⟨fun ⟨C, hC, x, hx⟩ ↦ ⟨x, C, hC, hx⟩, fun ⟨x, C, hC, hx⟩ ↦ ⟨C, hC, x, hx⟩⟩

private lemma realize_alls_relabel_sumInr_enatOrder {P : Type w} [enatOrder.Structure P]
    {k n : ℕ} (θ₀ : enatOrder.BoundedFormula (Fin k) n) :
    P ⊨ (θ₀.relabel (Sum.inr : Fin k → Empty ⊕ Fin k)).alls ↔
      ∀ (w : Fin k → P) (xs : Fin n → P), θ₀.Realize w xs := by
  simp only [Sentence.Realize, BoundedFormula.realize_alls, BoundedFormula.realize_relabel,
    Sum.elim_comp_inr]
  refine ⟨fun h w xs ↦ ?_, fun h tup ↦ h (tup ∘ Fin.castAdd n) (tup ∘ Fin.natAdd k)⟩
  have hwx := h (Fin.append w xs)
  have hl : Fin.append w xs ∘ Fin.castAdd n = w := funext (Fin.append_left w xs)
  have hr : Fin.append w xs ∘ Fin.natAdd k = xs := funext (Fin.append_right w xs)
  rwa [hl, hr] at hwx

private lemma completeTheory_enat_modelsBoundedFormula_iff {α : Type*} {n : ℕ}
    (θ : enatOrder.BoundedFormula α n) :
    enatOrder.completeTheory ℕ∞ ⊨ᵇ θ ↔ ∀ (v : α → ℕ∞) (xs : Fin n → ℕ∞), θ.Realize v xs := by
  refine ⟨fun h v xs ↦ h.realize_boundedFormula ℕ∞, fun hENat ↦ ?_⟩
  classical
  let s : Finset α := θ.freeVarFinset
  let e : ↥s ≃ Fin s.card := s.equivFin
  let θ₀ : enatOrder.BoundedFormula (Fin s.card) n := θ.restrictFreeVar e
  let σ : enatOrder.Sentence := (θ₀.relabel (Sum.inr : Fin s.card → Empty ⊕ Fin s.card)).alls
  have hσ : ℕ∞ ⊨ σ := by
    rw [realize_alls_relabel_sumInr_enatOrder]
    intro w xs
    let v : α → ℕ∞ := fun a ↦ if ha : a ∈ s then w (e ⟨a, ha⟩) else 0
    exact (BoundedFormula.realize_restrictFreeVar v (fun a ↦ by simp [v])).mpr (hENat v xs)
  intro N v xs
  have hσN : (N : Type _) ⊨ σ := Theory.realize_sentence_of_mem (enatOrder.completeTheory ℕ∞) hσ
  let g : Fin s.card → α := fun k ↦ (e.symm k).1
  exact (BoundedFormula.realize_restrictFreeVar v (f := e) (v := v ∘ g)
    (fun a ↦ by simp [g])).mp ((realize_alls_relabel_sumInr_enatOrder θ₀).mp hσN (v ∘ g) xs)

/-- For every quantifier-free bounded formula `ψ`, `ψ.ex` is semantically equivalent over
`enatOrder.completeTheory ℕ∞` to `enatOrder.elimEx ψ`. -/
theorem iff_elimEx {α : Type*} {n : ℕ} {ψ : enatOrder.BoundedFormula α (n + 1)} (hψ : ψ.IsQF) :
    ψ.ex ⇔[enatOrder.completeTheory ℕ∞] elimEx ψ := by
  rw [Theory.Iff, completeTheory_enat_modelsBoundedFormula_iff]
  intro v xs
  rw [BoundedFormula.realize_iff, realize_elimEx hψ v xs]

end SingleExistentialElimination

section EffectiveQEAndDecidability

/-- Evaluates a closed normalized term `TermNorm Empty` to `Option ℕ` (`none` for `⊤`, `some k`
for `(k : ℕ∞)`). -/
def evalClosedTermNorm : TermNorm Empty → Option ℕ
  | .zero k => some k
  | .top => none
  | .var _ v => Empty.elim v

/-- Boolean equality decision procedure for closed terms `enatOrder.Term Empty`. -/
def decideEq (t₁ t₂ : enatOrder.Term Empty) : Bool :=
  evalClosedTermNorm (TermNorm.ofTerm t₁) == evalClosedTermNorm (TermNorm.ofTerm t₂)

/-- Definitional expansion of `enatOrder.decideEq`. -/
lemma decideEq_def (t₁ t₂ : enatOrder.Term Empty) :
    decideEq t₁ t₂ =
      (evalClosedTermNorm (TermNorm.ofTerm t₁) == evalClosedTermNorm (TermNorm.ofTerm t₂)) := rfl

/-- Boolean weak-inequality comparison on `Option ℕ` (`none` represents `⊤`). -/
def decideOptionLE : Option ℕ → Option ℕ → Bool
  | _, none => true
  | none, some _ => false
  | some k₁, some k₂ => decide (k₁ ≤ k₂)

/-- Boolean atomic relation decision procedure for closed terms in `enatOrder`. -/
def decideRel : ∀ {l : ℕ}, enatOrder.Relations l → (Fin l → enatOrder.Term Empty) → Bool
  | 2, .le, ts =>
    decideOptionLE (evalClosedTermNorm (TermNorm.ofTerm (ts 0)))
      (evalClosedTermNorm (TermNorm.ofTerm (ts 1)))

private lemma realize_closedTerm_enat (t : enatOrder.Term Empty) :
    t.realize (default : Empty → ℕ∞) =
      match evalClosedTermNorm (TermNorm.ofTerm t) with
      | none => ⊤
      | some k => (k : ℕ∞) := by
  rw [← TermNorm.eval_ofTerm]
  rcases TermNorm.ofTerm t with k | _ | ⟨_, v⟩ <;> [rfl; rfl; exact Empty.elim v]

private lemma decideEq_iff_enat (t₁ t₂ : enatOrder.Term Empty) :
    t₁.realize (default : Empty → ℕ∞) = t₂.realize (default : Empty → ℕ∞) ↔
      decideEq t₁ t₂ = true := by
  rw [realize_closedTerm_enat t₁, realize_closedTerm_enat t₂, decideEq, beq_iff_eq]
  rcases evalClosedTermNorm (TermNorm.ofTerm t₁) with _ | k₁ <;>
    rcases evalClosedTermNorm (TermNorm.ofTerm t₂) with _ | k₂ <;> simp

private lemma decideRel_iff_enat {l : ℕ} (R : enatOrder.Relations l)
    (ts : Fin l → enatOrder.Term Empty) :
    RelMap (M := ℕ∞) R (fun i ↦ (ts i).realize (default : Empty → ℕ∞)) ↔
      decideRel R ts = true := by
  rcases R with _ | _
  change (ts 0).realize (default : Empty → ℕ∞) ≤ (ts 1).realize (default : Empty → ℕ∞) ↔
    decideOptionLE (evalClosedTermNorm (TermNorm.ofTerm (ts 0)))
      (evalClosedTermNorm (TermNorm.ofTerm (ts 1))) = true
  rw [realize_closedTerm_enat (ts 0), realize_closedTerm_enat (ts 1)]
  rcases evalClosedTermNorm (TermNorm.ofTerm (ts 0)) with _ | k₁ <;>
    rcases evalClosedTermNorm (TermNorm.ofTerm (ts 1)) with _ | k₂ <;> simp [decideOptionLE]

/-- Bundled computable `EffectiveQE` procedure for `enatOrder.completeTheory ℕ∞`. -/
def effectiveQE : (enatOrder.completeTheory ℕ∞).EffectiveQE :=
  Theory.EffectiveQE.ofElimEx elimEx decideEq decideRel

/-- Definitional expansion of `enatOrder.effectiveQE`. -/
lemma effectiveQE_def :
    effectiveQE =
      Theory.EffectiveQE.ofElimEx (T := enatOrder.completeTheory ℕ∞) elimEx decideEq decideRel :=
  rfl

/-- `enatOrder.effectiveQE` is sound over `enatOrder.completeTheory ℕ∞`. -/
theorem isSound_effectiveQE : effectiveQE.IsSound := by
  refine Theory.EffectiveQE.IsSound.ofElimEx elimEx
    (fun ψ _ ↦ isQF_elimEx ψ) (fun _ hψ ↦ iff_elimEx hψ) decideEq decideRel ?_ ?_
  · intro t₁ t₂ M
    let σ : enatOrder.Sentence := t₁.equal t₂
    have hM : (M : Type) ⊨ σ ↔ ℕ∞ ⊨ σ := realize_iff_of_model_completeTheory ℕ∞ (M : Type) σ
    have hrealM : (M : Type) ⊨ σ ↔
        t₁.realize (default : Empty → M) = t₂.realize (default : Empty → M) := by
      rw [Sentence.Realize, Formula.realize_equal]
    have hrealENat : ℕ∞ ⊨ σ ↔
        t₁.realize (default : Empty → ℕ∞) = t₂.realize (default : Empty → ℕ∞) := by
      rw [Sentence.Realize, Formula.realize_equal]
      exact iff_of_eq (by congr 2 <;> exact Subsingleton.elim _ _)
    exact hrealM.symm.trans (hM.trans (hrealENat.trans (decideEq_iff_enat t₁ t₂)))
  · intro l R ts M
    let σ : enatOrder.Sentence := R.formula ts
    have hM : (M : Type) ⊨ σ ↔ ℕ∞ ⊨ σ := realize_iff_of_model_completeTheory ℕ∞ (M : Type) σ
    have hrealM : (M : Type) ⊨ σ ↔ RelMap R (fun i ↦ (ts i).realize (default : Empty → M)) := by
      rw [Sentence.Realize, Formula.realize_rel]
    have hrealENat : ℕ∞ ⊨ σ ↔ RelMap R (fun i ↦ (ts i).realize (default : Empty → ℕ∞)) := by
      rw [Sentence.Realize, Formula.realize_rel]
      exact iff_of_eq (congrArg (RelMap R) (funext fun i ↦ by
        congr 1; exact Subsingleton.elim _ _))
    exact hrealM.symm.trans (hM.trans (hrealENat.trans (decideRel_iff_enat R ts)))

/-- The complete theory `enatOrder.completeTheory ℕ∞` of `(ℕ∞, ≤, succ, 0, ⊤)` admits quantifier
elimination. -/
theorem hasQuantifierElimination : (enatOrder.completeTheory ℕ∞).HasQuantifierElimination :=
  effectiveQE.hasQuantifierElimination isSound_effectiveQE

/-- Structure-level quantifier elimination for `(ℕ∞, ≤, succ, 0, ⊤)`. -/
theorem structureHasQuantifierElimination : Structure.HasQuantifierElimination enatOrder ℕ∞ :=
  hasQuantifierElimination.structure_of_model ℕ∞

/-- The complete theory `enatOrder.completeTheory ℕ∞` is model-complete. -/
theorem isModelComplete : (enatOrder.completeTheory ℕ∞).IsModelComplete :=
  effectiveQE.isModelComplete isSound_effectiveQE

/-- A sentence `φ : enatOrder.Sentence` holds in `(ℕ∞, ≤, succ, 0, ⊤)` if and only if
`enatOrder.effectiveQE.decideSentence φ = true`. -/
theorem realize_sentence_iff_decideSentence (φ : enatOrder.Sentence) :
    ℕ∞ ⊨ φ ↔ effectiveQE.decideSentence φ = true :=
  effectiveQE.realize_sentence_iff_decideSentence isSound_effectiveQE ℕ∞ φ

/-- Computable `DecidablePred` decision procedure for `ℕ∞ ⊨ φ` over `enatOrder.Sentence`. -/
@[instance_reducible]
def decidableRealize : DecidablePred (fun φ : enatOrder.Sentence ↦ ℕ∞ ⊨ φ) :=
  effectiveQE.decidableRealize isSound_effectiveQE ℕ∞

/-- Computable decision procedure for existential satisfiability `∃ v : Fin k → ℕ∞, φ.Realize _ v`
of any bounded formula (in particular any quantifier-free formula) in `enatOrder`. -/
@[instance_reducible]
def decidableExistsQF {k : ℕ} (φ : enatOrder.BoundedFormula Empty k) :
    Decidable (∃ v : Fin k → ℕ∞, φ.Realize Empty.elim v) :=
  let _ : Decidable (ℕ∞ ⊨ φ.exs) := decidableRealize φ.exs
  decidable_of_iff (ℕ∞ ⊨ φ.exs) (by
    rw [Sentence.Realize, BoundedFormula.realize_exs]
    exact exists_congr fun v ↦ iff_of_eq (by congr 1; exact Subsingleton.elim _ _))

/-- The sentence `∃ x, 0 < x ∧ x < ⊤` in `enatOrder`. -/
def existsBetweenZeroTopSentence : enatOrder.Sentence :=
  ∃' (ltFormula zeroTerm (&0) ⊓ ltFormula (&0) topTerm)

/-- The sentence `∃ x, ⊤ < x` in `enatOrder`. -/
def existsGtTopSentence : enatOrder.Sentence := ∃' ltFormula topTerm (&0)

/-- Positive benchmark: `decideSentence` evaluates to `true` on `∃ x, 0 < x ∧ x < ⊤` in `ℕ∞`. -/
theorem decideSentence_existsBetweenZeroTop_eq_true :
    effectiveQE.decideSentence existsBetweenZeroTopSentence = true := by
  rw [← realize_sentence_iff_decideSentence]
  simp only [existsBetweenZeroTopSentence, Sentence.Realize, Formula.Realize, realize_ex,
    realize_inf, realize_ltFormula, realize_zeroTerm, realize_topTerm]
  refine ⟨(1 : ℕ∞), ?_⟩
  simp [Fin.snoc_zero]

/-- Negative benchmark: `decideSentence` evaluates to `false` on `∃ x, ⊤ < x` in `ℕ∞`. -/
theorem decideSentence_existsGtTop_eq_false :
    effectiveQE.decideSentence existsGtTopSentence = false := by
  rw [Bool.eq_false_iff, ne_eq, ← realize_sentence_iff_decideSentence]
  simp only [existsGtTopSentence, Sentence.Realize, Formula.Realize, realize_ex,
    realize_ltFormula, realize_topTerm, not_exists]
  intro x
  simp [Fin.snoc_zero]

end EffectiveQEAndDecidability

end FirstOrder.Language.enatOrder

section OrderBridgeAndDefinability

open FirstOrder FirstOrder.Language BoundedFormula

/-- Canonical language homomorphism `Language.order →ᴸ enatOrder` mapping `≤` to `≤`. -/
def FirstOrder.Language.orderToENatOrder : Language.order →ᴸ enatOrder := orderLHom enatOrder

/-- Definitional expansion of `FirstOrder.Language.orderToENatOrder`. -/
lemma FirstOrder.Language.orderToENatOrder_def : orderToENatOrder = orderLHom enatOrder := rfl

/-- `orderToENatOrder` is injective on symbols. -/
theorem FirstOrder.Language.orderToENatOrder_injective : orderToENatOrder.Injective where
  onFunction {_} f _ _ := Empty.elim f
  onRelation {_} R₁ R₂ _ := Subsingleton.elim R₁ R₂

section WithENatOrderStructure

attribute [local instance] orderStructure

/-- `ℕ∞` with `instENatOrderStructure` is an expansion of `(ℕ∞, ≤)` along `orderToENatOrder`. -/
theorem ENat.isExpansionOn_orderToENatOrder :
    @LHom.IsExpansionOn Language.order enatOrder orderToENatOrder ℕ∞ (orderStructure ℕ∞)
      ENat.instENatOrderStructure := by
  rw [orderToENatOrder_def]
  infer_instance

/-- Translating any `Language.order`-sentence along `orderToENatOrder` preserves truth on `ℕ∞`. -/
theorem ENat.realize_onSentence_orderToENatOrder (φ : Language.order.Sentence) :
    ℕ∞ ⊨ orderToENatOrder.onSentence φ ↔
      @Sentence.Realize Language.order ℕ∞ (orderStructure ℕ∞) φ := by
  have _ : orderToENatOrder.IsExpansionOn ℕ∞ := ENat.isExpansionOn_orderToENatOrder
  exact LHom.realize_onSentence (M := ℕ∞) orderToENatOrder φ

end WithENatOrderStructure

/-- Computable `DecidablePred` decision procedure for sentences of `Language.order` (`{≤}`) on
`(ℕ∞, ≤)`, obtained by translating along `orderToENatOrder` into `enatOrder.decidableRealize`. -/
@[instance_reducible]
def ENat.decidableRealizeOrder :
    DecidablePred (fun φ : Language.order.Sentence ↦
      @Sentence.Realize Language.order ℕ∞ (orderStructure ℕ∞) φ) :=
  fun φ ↦
    let _ : Decidable (ℕ∞ ⊨ orderToENatOrder.onSentence φ) :=
      enatOrder.decidableRealize (orderToENatOrder.onSentence φ)
    decidable_of_iff (ℕ∞ ⊨ orderToENatOrder.onSentence φ)
      (ENat.realize_onSentence_orderToENatOrder φ)

/-- Parameter-free `Language.order` formula `∀ y, x ≤ y` defining `0` in `(ℕ∞, ≤)`. -/
def ENat.isZeroOrderFormula : Language.order.Formula (Fin 1) :=
  ∀' ((Term.var (Sum.inl 0) : Language.order.Term (Fin 1 ⊕ Fin 1)).le (Term.var (Sum.inr 0)))

/-- Definitional expansion of `ENat.isZeroOrderFormula`. -/
lemma ENat.isZeroOrderFormula_def :
    ENat.isZeroOrderFormula =
      ∀' ((Term.var (Sum.inl 0) : Language.order.Term (Fin 1 ⊕ Fin 1)).le
        (Term.var (Sum.inr 0))) := rfl

/-- Parameter-free `Language.order` formula `∀ y, y ≤ x` defining `⊤` in `(ℕ∞, ≤)`. -/
def ENat.isTopOrderFormula : Language.order.Formula (Fin 1) :=
  ∀' ((Term.var (Sum.inr 0) : Language.order.Term (Fin 1 ⊕ Fin 1)).le (Term.var (Sum.inl 0)))

/-- Definitional expansion of `ENat.isTopOrderFormula`. -/
lemma ENat.isTopOrderFormula_def :
    ENat.isTopOrderFormula =
      ∀' ((Term.var (Sum.inr 0) : Language.order.Term (Fin 1 ⊕ Fin 1)).le
        (Term.var (Sum.inl 0))) := rfl

/-- Parameter-free `Language.order` formula defining the graph `v 1 = v 0 + 1` of `succ` in
`(ℕ∞, ≤)`: either both `v 0` and `v 1` are maximal (`⊤`), or `v 1` is the immediate successor
(`v 0 < v 1 ∧ ∀ z, v 0 < z → v 1 ≤ z`). -/
def ENat.isSuccOrderFormula : Language.order.Formula (Fin 2) :=
  let x₀ : Language.order.Term (Fin 2 ⊕ Fin 0) := Term.var (Sum.inl 0)
  let x₁ : Language.order.Term (Fin 2 ⊕ Fin 0) := Term.var (Sum.inl 1)
  let x₀' : Language.order.Term (Fin 2 ⊕ Fin 1) := Term.var (Sum.inl 0)
  let x₁' : Language.order.Term (Fin 2 ⊕ Fin 1) := Term.var (Sum.inl 1)
  let z : Language.order.Term (Fin 2 ⊕ Fin 1) := Term.var (Sum.inr 0)
  ((∀' (z.le x₀')) ⊓ (∀' (z.le x₁'))) ⊔ (x₀.lt x₁ ⊓ ∀' (x₀'.lt z ⟹ x₁'.le z))

/-- `ENat.isZeroOrderFormula` defines `{v | v 0 = 0}` in `(ℕ∞, ≤)`. -/
@[simp, grind =]
theorem ENat.realize_isZeroOrderFormula (v : Fin 1 → ℕ∞) :
    @Formula.Realize Language.order ℕ∞ (orderStructure ℕ∞) _ ENat.isZeroOrderFormula v ↔
      v 0 = 0 := by
  let _ : Language.order.Structure ℕ∞ := orderStructure ℕ∞
  simp only [ENat.isZeroOrderFormula, Formula.Realize, realize_all, Term.realize_le,
    Term.realize_var, Sum.elim_inl, Sum.elim_inr]
  refine ⟨fun h ↦ le_antisymm (by simpa [Fin.snoc_zero] using h 0) bot_le, fun hv y ↦ ?_⟩
  rw [hv]
  exact bot_le

/-- `ENat.isTopOrderFormula` defines `{v | v 0 = ⊤}` in `(ℕ∞, ≤)`. -/
@[simp, grind =]
theorem ENat.realize_isTopOrderFormula (v : Fin 1 → ℕ∞) :
    @Formula.Realize Language.order ℕ∞ (orderStructure ℕ∞) _ ENat.isTopOrderFormula v ↔
      v 0 = ⊤ := by
  let _ : Language.order.Structure ℕ∞ := orderStructure ℕ∞
  simp only [ENat.isTopOrderFormula, Formula.Realize, realize_all, Term.realize_le,
    Term.realize_var, Sum.elim_inl, Sum.elim_inr]
  refine ⟨fun h ↦ le_antisymm le_top (by simpa [Fin.snoc_zero] using h ⊤), fun hv y ↦ ?_⟩
  rw [hv]
  exact le_top

/-- `ENat.isSuccOrderFormula` defines the successor graph `{v | v 1 = v 0 + 1}` in `(ℕ∞, ≤)`. -/
@[simp, grind =]
theorem ENat.realize_isSuccOrderFormula (v : Fin 2 → ℕ∞) :
    @Formula.Realize Language.order ℕ∞ (orderStructure ℕ∞) _ ENat.isSuccOrderFormula v ↔
      v 1 = v 0 + 1 := by
  let _ : Language.order.Structure ℕ∞ := orderStructure ℕ∞
  simp only [ENat.isSuccOrderFormula, Formula.Realize, realize_sup, realize_inf, realize_all,
    realize_imp, Term.realize_le, Term.realize_lt, Term.realize_var, Sum.elim_inl, Sum.elim_inr]
  simp_rw [Fin.snoc_zero]
  constructor
  · rintro (⟨hx₀, hx₁⟩ | ⟨hlt, hmin⟩)
    · have h0 : v 0 = ⊤ := le_antisymm le_top (hx₀ ⊤)
      have h1 : v 1 = ⊤ := le_antisymm le_top (hx₁ ⊤)
      rw [h0, h1, top_add]
    · have hv0_ne : v 0 ≠ ⊤ := fun htop ↦ not_lt_of_ge le_top (htop ▸ hlt)
      exact le_antisymm (hmin (v 0 + 1) ((ENat.lt_add_one_iff hv0_ne).mpr le_rfl))
        ((ENat.add_one_le_iff hv0_ne).mpr hlt)
  · intro hEq
    cases hv0 : v 0 with
    | top =>
      left
      rw [hv0, top_add] at hEq
      exact ⟨fun _ ↦ le_top, fun _ ↦ hEq ▸ le_top⟩
    | coe n =>
      right
      rw [hv0] at hEq
      refine ⟨by rw [hEq]; exact ENat.natCast_lt_succ, fun z hz ↦ ?_⟩
      rw [hEq]
      exact ENat.natCast_add_one_le_iff.mpr hz

/-- The singleton `{0}` is `∅`-definable in `(ℕ∞, ≤)` over `Language.order`. -/
theorem ENat.definable_zero_order :
    @Set.Definable ℕ∞ ∅ Language.order (orderStructure ℕ∞) (Fin 1) {v | v 0 = 0} := by
  let _ : Language.order.Structure ℕ∞ := orderStructure ℕ∞
  refine Set.empty_definable_iff.mpr ⟨ENat.isZeroOrderFormula, ?_⟩
  ext v; simp

/-- The singleton `{⊤}` is `∅`-definable in `(ℕ∞, ≤)` over `Language.order`. -/
theorem ENat.definable_top_order :
    @Set.Definable ℕ∞ ∅ Language.order (orderStructure ℕ∞) (Fin 1) {v | v 0 = ⊤} := by
  let _ : Language.order.Structure ℕ∞ := orderStructure ℕ∞
  refine Set.empty_definable_iff.mpr ⟨ENat.isTopOrderFormula, ?_⟩
  ext v; simp

/-- The successor graph `{(x, y) | y = x + 1}` is `∅`-definable in `(ℕ∞, ≤)` over
`Language.order`. -/
theorem ENat.definable_succ_order :
    @Set.Definable ℕ∞ ∅ Language.order (orderStructure ℕ∞) (Fin 2) {v | v 1 = v 0 + 1} := by
  let _ : Language.order.Structure ℕ∞ := orderStructure ℕ∞
  refine Set.empty_definable_iff.mpr ⟨ENat.isSuccOrderFormula, ?_⟩
  ext v; simp

end OrderBridgeAndDefinability
