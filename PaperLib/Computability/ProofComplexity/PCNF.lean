module

public import CslibFrontier.Logics.Propositional.CNF
public import CslibFrontier.Logics.Propositional.QBF
public import PaperLib.Computability.ProofComplexity.FregeCompleteness

import Mathlib.Data.Bool.Basic
import Mathlib.Data.List.Nodup

/-!
# PCNF Quantified Boolean Formulas, Game Semantics, Strategies, and Policies

Syntax and two-player evaluation-game semantics for closed prenex conjunctive normal form
Quantified Boolean Formulas (PCNF QBFs) built directly on `Cslib.Logic.PL.{Literal, Clause, CNF}`
and bridged to `Cslib.Logic.PL.QBF`, together with universal strategies (countermodels),
existential strategies, partial universal policies, and the game-theoretic characterization of
QBF truth and falsity.

## Main definitions

- `PaperLib.ProofComplexity.QBF.Quant`, `PaperLib.ProofComplexity.QBF.Prefix`: quantifier blocks
  and prefixes ordered left-to-right by position `0, ..., N - 1`.
- `PaperLib.ProofComplexity.QBF.PCNF`: closed prenex CNF QBFs over `Cslib.Logic.PL.CNF ℕ`, with
  `PCNF.toQBF` embedding into `Cslib.Logic.PL.QBF ℕ`, recursive evaluation `PCNF.eval`, `IsTrue`,
  and `IsFalse`.
- `PaperLib.ProofComplexity.QBF.Strategy`, `PaperLib.ProofComplexity.QBF.ExistStrategy`,
  `PaperLib.ProofComplexity.QBF.Policy`: prefix-respecting universal strategies, existential
  strategies, and partial universal policies.

## Main results

- `PaperLib.ProofComplexity.QBF.PCNF.eval_toQBF`: `PCNF.eval` agrees with `Cslib.Logic.PL.QBF.eval`.
- `PaperLib.ProofComplexity.QBF.PCNF.isFalse_iff_exists_winning_strategy`: a closed PCNF is false
  iff there exists a winning universal strategy.
- `PaperLib.ProofComplexity.QBF.PCNF.isTrue_iff_exists_winning_existStrategy`: a closed PCNF is
  true iff there exists a winning existential strategy.

## References

- H. Kleine Büning and T. Lettmann, *Propositional Logic: Deduction and Algorithms*, Cambridge
  University Press, 1999, ISBN 978-0-521-63017-7.
- O. Beyersdorff, M. Janota, F. Lonsing, and M. Seidl, *Quantified Boolean Formulas*, in
  *Handbook of Satisfiability* (2nd ed.), IOS Press, 2021, doi:10.3233/FAIA201015.
-/

public section

namespace PaperLib.ProofComplexity.QBF

open Cslib.Logic.PL

/-! ### Quantifier Prefixes and Variable Enumeration -/

/-- Quantifier kind for a variable in a QBF prefix: existential (`ex`) or universal (`fa`). -/
inductive Quant : Type
  /-- Existential quantifier `∃`. -/
  | ex : Quant
  /-- Universal quantifier `∀`. -/
  | fa : Quant
  deriving DecidableEq, Repr

/-- A QBF quantifier prefix is a list of quantifiers indexed by variable position `0, ..., N - 1`,
ordered strictly left-to-right by their natural-number index. -/
abbrev Prefix : Type := List Quant

namespace Prefix

/-- `isUniv qpref v` holds iff `v < qpref.length` and the quantifier at position `v` is
universal. -/
@[expose] def isUniv (qpref : Prefix) (v : ℕ) : Bool :=
  qpref[v]? == some .fa

/-- `isExist qpref v` holds iff `v < qpref.length` and the quantifier at position `v` is
existential. -/
@[expose] def isExist (qpref : Prefix) (v : ℕ) : Bool :=
  qpref[v]? == some .ex

/-- If `isUniv qpref v = true`, then `v < qpref.length`. -/
theorem lt_length_of_isUniv {qpref : Prefix} {v : ℕ} (h : isUniv qpref v = true) :
    v < qpref.length := by
  simp only [isUniv, beq_iff_eq] at h
  by_contra hge
  rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at h
  cases h

/-- If `isExist qpref v = true`, then `v < qpref.length`. -/
theorem lt_length_of_isExist {qpref : Prefix} {v : ℕ} (h : isExist qpref v = true) :
    v < qpref.length := by
  simp only [isExist, beq_iff_eq] at h
  by_contra hge
  rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at h
  cases h

/-- A variable cannot be both universal and existential in `qpref`. -/
theorem isExist_eq_false_of_isUniv {qpref : Prefix} {v : ℕ} (h : isUniv qpref v = true) :
    isExist qpref v = false := by
  simp only [isUniv, beq_iff_eq] at h
  simp [isExist, h]

/-- A variable cannot be both existential and universal in `qpref`. -/
theorem isUniv_eq_false_of_isExist {qpref : Prefix} {v : ℕ} (h : isExist qpref v = true) :
    isUniv qpref v = false := by
  simp only [isExist, beq_iff_eq] at h
  simp [isUniv, h]

/-- Every variable `v < qpref.length` is either existential or universal. -/
theorem isExist_or_isUniv {qpref : Prefix} {v : ℕ} (hv : v < qpref.length) :
    isExist qpref v = true ∨ isUniv qpref v = true := by
  simp only [isExist, isUniv, List.getElem?_eq_getElem hv, beq_iff_eq]
  cases qpref[v] with
  | ex => exact Or.inl rfl
  | fa => exact Or.inr rfl

/-- Strictly increasing list of all universal variable indices in `qpref`. -/
@[expose] def univVars (qpref : Prefix) : List ℕ :=
  (List.range qpref.length).filter (fun v ↦ isUniv qpref v)

/-- Membership characterization of `univVars qpref`. -/
@[simp] theorem mem_univVars_iff {qpref : Prefix} {v : ℕ} :
    v ∈ univVars qpref ↔ isUniv qpref v = true := by
  simp only [univVars, List.mem_filter, List.mem_range]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨lt_length_of_isUniv h, h⟩⟩

/-- `univVars qpref` is strictly sorted (pairwise `<`). -/
theorem pairwise_lt_univVars (qpref : Prefix) : (univVars qpref).Pairwise (· < ·) :=
  List.Pairwise.filter _ List.pairwise_lt_range

/-- `univVars qpref` has no duplicate entries. -/
theorem nodup_univVars (qpref : Prefix) : (univVars qpref).Nodup :=
  (pairwise_lt_univVars qpref).imp (fun h ↦ Nat.ne_of_lt h)

/-- Number of universal variables in `qpref`. -/
@[expose] def numUniv (qpref : Prefix) : ℕ := (univVars qpref).length

/-- The number of universal variables is at most the length of the prefix. -/
theorem numUniv_le_length (qpref : Prefix) : numUniv qpref ≤ qpref.length := by
  simpa [numUniv, univVars] using List.length_filter_le (fun v ↦ isUniv qpref v)
    (List.range qpref.length)

/-- Number of universal variables strictly to the left of position `v` in `qpref`. -/
@[expose] def univCountBefore (qpref : Prefix) (v : ℕ) : ℕ :=
  ((univVars qpref).filter (fun u ↦ decide (u < v))).length

/-- Number of universal variables at or to the left of position `v` in `qpref`. -/
@[expose] def univCountLe (qpref : Prefix) (v : ℕ) : ℕ :=
  ((univVars qpref).filter (fun u ↦ decide (u ≤ v))).length

/-- `univCountBefore qpref v ≤ numUniv qpref`. -/
theorem univCountBefore_le_numUniv (qpref : Prefix) (v : ℕ) :
    univCountBefore qpref v ≤ numUniv qpref :=
  List.length_filter_le _ _

/-- `univCountBefore qpref v` is at most `univCountLe qpref v`. -/
theorem univCountBefore_le_univCountLe (qpref : Prefix) (v : ℕ) :
    univCountBefore qpref v ≤ univCountLe qpref v := by
  dsimp only [univCountBefore, univCountLe]
  rw [← List.countP_eq_length_filter, ← List.countP_eq_length_filter]
  exact List.countP_mono_left fun _ _ h ↦ by simp_all; omega

/-- `univCountLe qpref v ≤ numUniv qpref`. -/
theorem univCountLe_le_numUniv (qpref : Prefix) (v : ℕ) :
    univCountLe qpref v ≤ numUniv qpref :=
  List.length_filter_le _ _

/-- For any index `i < (univVars qpref).length`, the `i`-th universal variable `uᵢ` satisfies
`uᵢ < v` iff `i < univCountBefore qpref v`. -/
theorem getElem_univVars_lt_iff (qpref : Prefix) (v : ℕ) {i : ℕ}
    (hi : i < (univVars qpref).length) :
    (univVars qpref)[i] < v ↔ i < univCountBefore qpref v := by
  have hsorted : (univVars qpref).Pairwise (· < ·) := pairwise_lt_univVars qpref
  suffices ∀ (L : List ℕ), L.Pairwise (· < ·) → ∀ {i : ℕ} (hi : i < L.length),
      L[i] < v ↔ i < (L.filter (fun u ↦ decide (u < v))).length from
    this (univVars qpref) hsorted hi
  intro L
  induction L with
  | nil => intro _ i hi; cases hi
  | cons a t ih =>
    intro hpw i hi
    rw [List.pairwise_cons] at hpw
    rcases hpw with ⟨ha_lt, ht_pw⟩
    by_cases hav : a < v
    · simp only [List.filter_cons, decide_eq_true hav, ↓reduceIte, List.length_cons]
      cases i with
      | zero => simp [hav]
      | succ i' =>
        simp only [List.getElem_cons_succ, Nat.add_lt_add_iff_right]
        exact ih ht_pw (Nat.lt_of_succ_lt_succ hi)
    · have htail : t.filter (fun u ↦ decide (u < v)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro u hu
        have hau : a < u := ha_lt u hu
        simp only [decide_eq_true_eq]; omega
      simp only [List.filter_cons, decide_eq_false hav, Bool.false_eq_true, ↓reduceIte,
        htail, List.length_nil]
      constructor
      · intro hlt
        cases i with
        | zero => exact absurd hlt hav
        | succ i' =>
          have hmem : t[i']'(Nat.lt_of_succ_lt_succ hi) ∈ t := List.getElem_mem _
          have := ha_lt _ hmem
          simp only [List.getElem_cons_succ] at hlt
          omega
      · intro h; omega

/-- For any index `i < (univVars qpref).length`, `uᵢ ≤ v` iff `i < univCountLe qpref v`. -/
theorem getElem_univVars_le_iff (qpref : Prefix) (v : ℕ) {i : ℕ}
    (hi : i < (univVars qpref).length) :
    (univVars qpref)[i] ≤ v ↔ i < univCountLe qpref v := by
  have h1 : (univVars qpref)[i] ≤ v ↔ (univVars qpref)[i] < v + 1 := Nat.lt_succ_iff.symm
  have h2 : univCountLe qpref v = univCountBefore qpref (v + 1) := by
    simp only [univCountLe, univCountBefore, Nat.lt_succ_iff]
  rw [h1, h2, getElem_univVars_lt_iff qpref (v + 1) hi]

/-- Strict monotonicity of the universal variable enumeration `i ↦ (univVars qpref)[i]`. -/
theorem getElem_univVars_lt_of_lt (qpref : Prefix) {i j : ℕ} (hij : i < j)
    (hj : j < (univVars qpref).length) :
    (univVars qpref)[i]'(Nat.lt_trans hij hj) < (univVars qpref)[j]'hj :=
  List.pairwise_iff_getElem.mp (pairwise_lt_univVars qpref) i j (Nat.lt_trans hij hj) hj hij

end Prefix

/-! ### Propositional Formula Encodings of `Cslib.Logic.PL.Literal` and `Clause` -/

/-- Propositional formula encoding of a `Cslib.Logic.PL.Literal ℕ`. -/
@[expose] def literalToProp (l : Literal ℕ) : Proposition ℕ :=
  if l.2 then .atom l.1 else Proposition.neg (.atom l.1)

@[simp] theorem literalToProp_true (v : ℕ) : literalToProp (v, true) = .atom v := rfl

@[simp] theorem literalToProp_false (v : ℕ) :
    literalToProp (v, false) = Proposition.neg (.atom v) := rfl

theorem propSize_literalToProp_le (l : Literal ℕ) : propSize (literalToProp l) ≤ 3 := by
  rcases l with ⟨v, b⟩; cases b <;> simp [literalToProp]

@[simp] theorem eval_literalToProp_bool (σ : ℕ → Bool) (l : Literal ℕ) :
    (literalToProp l).eval σ = Literal.eval σ l := by
  rcases l with ⟨v, p⟩
  cases p <;> cases σ v <;> simp [literalToProp, Literal.eval]

@[simp] theorem propVars_literalToProp (l : Literal ℕ) :
    propVars (literalToProp l) = [l.1] := by
  rcases l with ⟨v, p⟩
  cases p <;> simp [literalToProp]

/-- Disjunctive `Proposition ℕ` encoding of a `Cslib.Logic.PL.Clause ℕ` (`[] ↦ ⊥`). -/
@[expose] def clauseToProp : Clause ℕ → Proposition ℕ
  | [] => ⊥
  | l :: C => Proposition.or (literalToProp l) (clauseToProp C)

@[simp] theorem clauseToProp_nil : clauseToProp [] = ⊥ := rfl

@[simp] theorem clauseToProp_cons (l : Literal ℕ) (C : Clause ℕ) :
    clauseToProp (l :: C) = Proposition.or (literalToProp l) (clauseToProp C) := rfl

@[simp] theorem eval_clauseToProp_bool (σ : ℕ → Bool) (C : Clause ℕ) :
    (clauseToProp C).eval σ = Clause.eval σ C := by
  induction C with
  | nil => rfl
  | cons l C ih => simp [clauseToProp_cons, ih]

theorem mem_propVars_clauseToProp_iff {C : Clause ℕ} {v : ℕ} :
    v ∈ propVars (clauseToProp C) ↔ ∃ l ∈ C, l.1 = v := by
  induction C with
  | nil => simp
  | cons l rest ih =>
    simp only [clauseToProp_cons, propVars_or, propVars_literalToProp, List.mem_append,
      List.mem_cons, List.not_mem_nil, or_false, ih]
    exact ⟨fun h ↦ h.elim (fun heq ↦ ⟨l, Or.inl rfl, heq.symm⟩)
      (fun ⟨l', hl', heq⟩ ↦ ⟨l', Or.inr hl', heq⟩),
      fun ⟨l', hl', heq⟩ ↦ hl'.elim (fun h ↦ Or.inl (h ▸ heq.symm))
        (fun h ↦ Or.inr ⟨l', h, heq⟩)⟩

/-- A clause is tautological if it contains both a literal and its negation. -/
@[expose] def ClauseIsTautology (C : Clause ℕ) : Prop :=
  ∃ l ∈ C, l.negate ∈ C

/-! ### Closed PCNF QBFs and Game Semantics -/

/-- A prenex conjunctive normal form Quantified Boolean Formula (PCNF QBF) `Π φ` over
`Cslib.Logic.PL.CNF ℕ`. -/
@[ext] structure PCNF : Type where
  /-- Quantifier prefix `Π`. -/
  prefix_ : Prefix
  /-- Propositional CNF matrix `φ`. -/
  matrix : CNF ℕ
  deriving DecidableEq

namespace PCNF

/-- Syntactic size of a PCNF: prefix length plus total literal count plus clause count plus `1`. -/
@[expose] def size (Φ : PCNF) : ℕ :=
  Φ.prefix_.length + (Φ.matrix.map List.length).sum + Φ.matrix.length + 1

/-- Prefix length is bounded by `Φ.size`. -/
theorem length_le_size (Φ : PCNF) : Φ.prefix_.length ≤ Φ.size := by
  dsimp only [size]; omega

/-- `Prefix.numUniv Φ.prefix_ + 1 ≤ Φ.size`. -/
theorem numUniv_add_one_le_size (Φ : PCNF) : Prefix.numUniv Φ.prefix_ + 1 ≤ Φ.size := by
  have := Prefix.numUniv_le_length Φ.prefix_
  dsimp only [size]; omega

/-- Matrix clause count is bounded by `Φ.size`. -/
theorem matrix_length_le_size (Φ : PCNF) : Φ.matrix.length ≤ Φ.size := by
  dsimp only [size]; omega

/-- Every clause in `Φ.matrix` has length bounded by `Φ.size`. -/
theorem clause_length_le_size {Φ : PCNF} {C : Clause ℕ} (hC : C ∈ Φ.matrix) :
    C.length ≤ Φ.size := by
  have hmem : C.length ∈ Φ.matrix.map List.length := List.mem_map_of_mem hC
  have hle : ∀ (L : List ℕ) (x : ℕ), x ∈ L → x ≤ L.sum := by
    intro L
    induction L with
    | nil => intro _ h; cases h
    | cons a t ih =>
      intro x hx
      simp only [List.mem_cons, List.sum_cons] at hx ⊢
      rcases hx with rfl | hx
      · omega
      · have := ih x hx; omega
  have := hle _ _ hmem
  dsimp only [size]; omega

/-- A PCNF is closed if every literal in every clause uses a variable bound in `prefix_`. -/
@[expose] def IsClosed (Φ : PCNF) : Prop :=
  ∀ C ∈ Φ.matrix, ∀ l ∈ C, l.1 < Φ.prefix_.length

/-- Helper folding a quantifier list from position `k` over `QBF.ofCNF Φ.matrix`. -/
@[expose] def toQBFGo (Φ : PCNF) (k : ℕ) : List Quant → Cslib.Logic.PL.QBF ℕ
  | [] => Cslib.Logic.PL.QBF.ofCNF Φ.matrix
  | .ex :: rest => .ex k (Φ.toQBFGo (k + 1) rest)
  | .fa :: rest => .all k (Φ.toQBFGo (k + 1) rest)

/-- Embed a `PCNF` into `Cslib.Logic.PL.QBF ℕ` by folding quantifiers over `QBF.ofCNF`. -/
@[expose] def toQBF (Φ : PCNF) : Cslib.Logic.PL.QBF ℕ :=
  Φ.toQBFGo 0 Φ.prefix_

/-- Recursive truth evaluation of `Φ` from quantifier position `k` onwards under accumulated
assignment `α : ℕ → Bool`. -/
def evalFrom (Φ : PCNF) (k : ℕ) (α : ℕ → Bool) : Bool :=
  if h : k < Φ.prefix_.length then
    let b0 := Φ.evalFrom (k + 1) (Function.update α k false)
    let b1 := Φ.evalFrom (k + 1) (Function.update α k true)
    match Φ.prefix_[k] with
    | .ex => b0 || b1
    | .fa => b0 && b1
  else
    CNF.eval α Φ.matrix
termination_by Φ.prefix_.length - k

/-- Unfolding of `PCNF.evalFrom` for `k < Φ.prefix_.length`. -/
theorem evalFrom_lt (Φ : PCNF) {k : ℕ} (hk : k < Φ.prefix_.length) (α : ℕ → Bool) :
    Φ.evalFrom k α =
      match Φ.prefix_[k] with
      | .ex => Φ.evalFrom (k + 1) (Function.update α k false) ||
               Φ.evalFrom (k + 1) (Function.update α k true)
      | .fa => Φ.evalFrom (k + 1) (Function.update α k false) &&
               Φ.evalFrom (k + 1) (Function.update α k true) := by
  rw [evalFrom]; simp only [hk, ↓reduceDIte]; rfl

/-- Unfolding of `PCNF.evalFrom` for `Φ.prefix_.length ≤ k`. -/
theorem evalFrom_ge (Φ : PCNF) {k : ℕ} (hk : Φ.prefix_.length ≤ k) (α : ℕ → Bool) :
    Φ.evalFrom k α = CNF.eval α Φ.matrix := by
  rw [evalFrom]; simp [Nat.not_lt.mpr hk]

/-- Truth evaluation of a closed PCNF QBF. -/
@[expose] def eval (Φ : PCNF) : Bool :=
  Φ.evalFrom 0 (fun _ ↦ false)

/-- `Φ` is a true QBF. -/
@[expose] def IsTrue (Φ : PCNF) : Prop := Φ.eval = true

/-- `Φ` is a false QBF. -/
@[expose] def IsFalse (Φ : PCNF) : Prop := Φ.eval = false

/-- A PCNF is false iff it is not true. -/
theorem isFalse_iff_not_isTrue (Φ : PCNF) : Φ.IsFalse ↔ ¬ Φ.IsTrue := by
  simp [IsFalse, IsTrue]

/-- Semantic agreement between `PCNF.eval` and `Cslib.Logic.PL.QBF.eval` on `PCNF.toQBF`. -/
theorem eval_toQBF (Φ : PCNF) : Φ.eval = Φ.toQBF.eval (fun _ ↦ false) := by
  suffices ∀ (k : ℕ) (rest : List Quant) (α : ℕ → Bool),
      Φ.prefix_.drop k = rest →
      Φ.evalFrom k α = (Φ.toQBFGo k rest).eval α from
    this 0 Φ.prefix_ (fun _ ↦ false) (List.drop_zero)
  intro k rest
  induction rest generalizing k with
  | nil =>
    intro α hdrop
    have hge : Φ.prefix_.length ≤ k := by
      have := congrArg List.length hdrop
      simp only [List.length_drop, List.length_nil] at this
      omega
    rw [evalFrom_ge Φ hge α]
    simp [toQBFGo]
  | cons q rest ih =>
    intro α hdrop
    have hk : k < Φ.prefix_.length := by
      have := congrArg List.length hdrop
      simp only [List.length_drop, List.length_cons] at this
      omega
    have hqk : Φ.prefix_[k]'hk = q := by
      have h1 : (Φ.prefix_.drop k)[0]? = some q := by rw [hdrop]; rfl
      rw [List.getElem?_drop, Nat.add_zero, List.getElem?_eq_getElem hk] at h1
      exact Option.some.inj h1
    have hdrop' : Φ.prefix_.drop (k + 1) = rest := by
      rw [← List.drop_drop, hdrop]; rfl
    rw [evalFrom_lt Φ hk α, hqk]
    cases q with
    | ex =>
      simp only [toQBFGo, Cslib.Logic.PL.QBF.eval_ex]
      rw [ih (k + 1) _ hdrop', ih (k + 1) _ hdrop']
    | fa =>
      simp only [toQBFGo, Cslib.Logic.PL.QBF.eval_all]
      rw [ih (k + 1) _ hdrop', ih (k + 1) _ hdrop']

/-- Closed matrix evaluation depends only on variables `< Φ.prefix_.length`. -/
theorem evalMatrix_congr {Φ : PCNF} (hclosed : Φ.IsClosed) {α β : ℕ → Bool}
    (h : ∀ v < Φ.prefix_.length, α v = β v) :
    CNF.eval α Φ.matrix = CNF.eval β Φ.matrix :=
  CNF.eval_congr fun v hv ↦ by
    rcases CNF.mem_vars.mp hv with ⟨C, hC, b, hl⟩
    exact h v (hclosed C hC (v, b) hl)

/-- `evalFrom k` depends only on variables `< k`. -/
theorem evalFrom_congr {Φ : PCNF} (hclosed : Φ.IsClosed) {k : ℕ} {α β : ℕ → Bool}
    (h : ∀ v < k, α v = β v) :
    Φ.evalFrom k α = Φ.evalFrom k β := by
  by_cases hk : k < Φ.prefix_.length
  · rw [evalFrom_lt Φ hk α, evalFrom_lt Φ hk β]
    have h0 := evalFrom_congr (Φ := Φ) hclosed (k := k + 1)
      (α := Function.update α k false) (β := Function.update β k false) fun v hv ↦ by
        by_cases hvk : v = k
        · subst hvk; simp
        · simp [Function.update_of_ne hvk, h v (by omega)]
    have h1 := evalFrom_congr (Φ := Φ) hclosed (k := k + 1)
      (α := Function.update α k true) (β := Function.update β k true) fun v hv ↦ by
        by_cases hvk : v = k
        · subst hvk; simp
        · simp [Function.update_of_ne hvk, h v (by omega)]
    rw [h0, h1]
  · rw [evalFrom_ge Φ (Nat.le_of_not_lt hk) α, evalFrom_ge Φ (Nat.le_of_not_lt hk) β]
    exact evalMatrix_congr hclosed fun v hv ↦ h v (by omega)
termination_by Φ.prefix_.length - k

end PCNF

/-! ### Universal Strategies, Existential Strategies, and Partial Policies -/

/-- A universal strategy for prefix `qpref`: assigns each universal variable `u` a Boolean function
of existential variables strictly to the left of `u` in `qpref`. -/
structure Strategy (qpref : Prefix) : Type where
  /-- Strategy function for each variable index `u` (meaningful when `Prefix.isUniv qpref u`). -/
  fn : ℕ → (ℕ → Bool) → Bool
  /-- Prefix-dependency law: `fn u α` depends only on existential variables `x < u`. -/
  dep : ∀ u, Prefix.isUniv qpref u = true → ∀ α β : ℕ → Bool,
    (∀ x < u, Prefix.isExist qpref x = true → α x = β x) → fn u α = fn u β

namespace Strategy

/-- Total assignment induced by universal strategy `s` against existential play `α`. -/
@[expose] def play {qpref : Prefix} (s : Strategy qpref) (α : ℕ → Bool) (v : ℕ) : Bool :=
  if Prefix.isUniv qpref v then s.fn v α else α v

/-- Play value of a universal strategy at a universal variable. -/
theorem play_of_isUniv {qpref : Prefix} (s : Strategy qpref) (α : ℕ → Bool) {v : ℕ}
    (hv : Prefix.isUniv qpref v = true) : s.play α v = s.fn v α := by
  simp [play, hv]

/-- Play value of a universal strategy at a non-universal variable. -/
theorem play_of_isUniv_false {qpref : Prefix} (s : Strategy qpref) (α : ℕ → Bool) {v : ℕ}
    (hv : Prefix.isUniv qpref v = false) : s.play α v = α v := by
  simp [play, hv]

/-- A universal strategy `s` is winning for `Φ` if every induced play falsifies `Φ.matrix`. -/
@[expose] def IsWinning {Φ : PCNF} (s : Strategy Φ.prefix_) : Prop :=
  ∀ α : ℕ → Bool, CNF.eval (s.play α) Φ.matrix = false

end Strategy

/-- An existential strategy for prefix `qpref`: assigns each existential variable `x` a Boolean
function of universal variables strictly to the left of `x` in `qpref`. -/
structure ExistStrategy (qpref : Prefix) : Type where
  /-- Strategy function for each variable index `x` (meaningful when `Prefix.isExist qpref x`). -/
  fn : ℕ → (ℕ → Bool) → Bool
  /-- Prefix-dependency law: `fn x β` depends only on universal variables `u < x`. -/
  dep : ∀ x, Prefix.isExist qpref x = true → ∀ α β : ℕ → Bool,
    (∀ u < x, Prefix.isUniv qpref u = true → α u = β u) → fn x α = fn x β

namespace ExistStrategy

/-- Total assignment induced by existential strategy `g` against universal play `β`. -/
@[expose] def play {qpref : Prefix} (g : ExistStrategy qpref) (β : ℕ → Bool) (v : ℕ) : Bool :=
  if Prefix.isExist qpref v then g.fn v β else β v

/-- Play value of an existential strategy at an existential variable. -/
theorem play_of_isExist {qpref : Prefix} (g : ExistStrategy qpref) (β : ℕ → Bool) {v : ℕ}
    (hv : Prefix.isExist qpref v = true) : g.play β v = g.fn v β := by
  simp [play, hv]

/-- Play value of an existential strategy at a non-existential variable. -/
theorem play_of_isExist_false {qpref : Prefix} (g : ExistStrategy qpref) (β : ℕ → Bool) {v : ℕ}
    (hv : Prefix.isExist qpref v = false) : g.play β v = β v := by
  simp [play, hv]

/-- An existential strategy `g` is winning for `Φ` if every induced play satisfies `Φ.matrix`. -/
@[expose] def IsWinning {Φ : PCNF} (g : ExistStrategy Φ.prefix_) : Prop :=
  ∀ β : ℕ → Bool, CNF.eval (g.play β) Φ.matrix = true

end ExistStrategy

/-- A partial universal policy for prefix `qpref`: assigns each universal variable `u` a partial
function (`Option Bool`) depending only on existential variables strictly to the left of `u`. -/
structure Policy (qpref : Prefix) : Type where
  /-- Partial strategy function for each variable index `u`. -/
  fn : ℕ → (ℕ → Bool) → Option Bool
  /-- Prefix-dependency law: `fn u α` depends only on existential variables `x < u`. -/
  dep : ∀ u, Prefix.isUniv qpref u = true → ∀ α β : ℕ → Bool,
    (∀ x < u, Prefix.isExist qpref x = true → α x = β x) → fn u α = fn u β

/-! ### Game-Theoretic Characterization of QBF Truth and Falsity -/

private theorem evalFrom_eq_false_iff_exists_strategy (Φ : PCNF) (hclosed : Φ.IsClosed)
    (k : ℕ) (α₀ : ℕ → Bool) :
    Φ.evalFrom k α₀ = false ↔
      ∃ f : ℕ → (ℕ → Bool) → Bool,
        (∀ u, k ≤ u → Prefix.isUniv Φ.prefix_ u = true → ∀ α β : ℕ → Bool,
          (∀ x, k ≤ x → x < u → Prefix.isExist Φ.prefix_ x = true → α x = β x) →
            f u α = f u β) ∧
        ∀ α : ℕ → Bool,
          CNF.eval
            (fun v ↦ if v < k then α₀ v else if Prefix.isUniv Φ.prefix_ v then f v α else α v)
            Φ.matrix = false := by
  by_cases hk : k < Φ.prefix_.length
  · rw [PCNF.evalFrom_lt Φ hk α₀]
    cases hqk : Φ.prefix_[k] with
    | ex =>
      simp only [Bool.or_eq_false_iff]
      have ih0 := evalFrom_eq_false_iff_exists_strategy Φ hclosed (k + 1)
        (Function.update α₀ k false)
      have ih1 := evalFrom_eq_false_iff_exists_strategy Φ hclosed (k + 1)
        (Function.update α₀ k true)
      rw [ih0, ih1]
      have hnotu : Prefix.isUniv Φ.prefix_ k = false := by
        simp [Prefix.isUniv, List.getElem?_eq_getElem hk, hqk]
      have hxk : Prefix.isExist Φ.prefix_ k = true := by
        simp [Prefix.isExist, List.getElem?_eq_getElem hk, hqk]
      constructor
      · rintro ⟨⟨f0, hd0, hw0⟩, ⟨f1, hd1, hw1⟩⟩
        refine ⟨fun u α ↦ if α k then f1 u α else f0 u α, ?_, ?_⟩
        · intro u hku hu α β hagree
          have hku_lt : k < u := by
            by_contra hle
            have heq : u = k := by omega
            subst heq; rw [hnotu] at hu; cases hu
          have hak : α k = β k := hagree k (le_refl k) hku_lt hxk
          dsimp only; rw [hak]
          cases β k
          · exact hd0 u (by omega) hu α β (fun x hx1 hx2 hxe ↦ hagree x (by omega) hx2 hxe)
          · exact hd1 u (by omega) hu α β (fun x hx1 hx2 hxe ↦ hagree x (by omega) hx2 hxe)
        · intro α
          cases hak : α k with
          | false =>
            refine (PCNF.evalMatrix_congr hclosed fun v _ ↦ ?_).trans (hw0 α)
            by_cases hvk : v < k
            · simp [hvk, show v < k + 1 by omega, Function.update_of_ne (by omega : v ≠ k)]
            · by_cases hveq : v = k
              · subst hveq; simp [hnotu, hak]
              · simp [hvk, show ¬ v < k + 1 by omega, hak]
          | true =>
            refine (PCNF.evalMatrix_congr hclosed fun v _ ↦ ?_).trans (hw1 α)
            by_cases hvk : v < k
            · simp [hvk, show v < k + 1 by omega, Function.update_of_ne (by omega : v ≠ k)]
            · by_cases hveq : v = k
              · subst hveq; simp [hnotu, hak]
              · simp [hvk, show ¬ v < k + 1 by omega, hak]
      · rintro ⟨f, hd, hw⟩
        refine ⟨⟨fun u α ↦ f u (Function.update α k false), ?_, ?_⟩,
                ⟨fun u α ↦ f u (Function.update α k true), ?_, ?_⟩⟩
        · intro u hku hu α β hagree
          apply hd u (by omega) hu
          intro x hx1 hx2 hxe
          by_cases hxk' : x = k
          · subst hxk'; simp
          · simp [Function.update_of_ne hxk', hagree x (by omega) hx2 hxe]
        · intro α
          refine (PCNF.evalMatrix_congr hclosed fun v _ ↦ ?_).trans
            (hw (Function.update α k false))
          by_cases hvk : v < k
          · simp [hvk, show v < k + 1 by omega, Function.update_of_ne (by omega : v ≠ k)]
          · by_cases hveq : v = k
            · subst hveq; simp [hnotu]
            · simp [hvk, show ¬ v < k + 1 by omega, Function.update_of_ne hveq]
        · intro u hku hu α β hagree
          apply hd u (by omega) hu
          intro x hx1 hx2 hxe
          by_cases hxk' : x = k
          · subst hxk'; simp
          · simp [Function.update_of_ne hxk', hagree x (by omega) hx2 hxe]
        · intro α
          refine (PCNF.evalMatrix_congr hclosed fun v _ ↦ ?_).trans
            (hw (Function.update α k true))
          by_cases hvk : v < k
          · simp [hvk, show v < k + 1 by omega, Function.update_of_ne (by omega : v ≠ k)]
          · by_cases hveq : v = k
            · subst hveq; simp [hnotu]
            · simp [hvk, show ¬ v < k + 1 by omega, Function.update_of_ne hveq]
    | fa =>
      simp only [Bool.and_eq_false_iff]
      have ih0 := evalFrom_eq_false_iff_exists_strategy Φ hclosed (k + 1)
        (Function.update α₀ k false)
      have ih1 := evalFrom_eq_false_iff_exists_strategy Φ hclosed (k + 1)
        (Function.update α₀ k true)
      rw [ih0, ih1]
      have hu_k : Prefix.isUniv Φ.prefix_ k = true := by
        simp [Prefix.isUniv, List.getElem?_eq_getElem hk, hqk]
      constructor
      · intro h
        rcases h with ⟨f, hd, hw⟩ | ⟨f, hd, hw⟩
        · refine ⟨fun u α ↦ if u = k then false else f u α, ?_, ?_⟩
          · intro u hku hu α β hagree
            by_cases huk : u = k
            · simp [huk]
            · simp only [huk, ↓reduceIte]
              exact hd u (by omega) hu α β (fun x hx1 hx2 hxe ↦ hagree x (by omega) hx2 hxe)
          · intro α
            refine (PCNF.evalMatrix_congr hclosed fun v _ ↦ ?_).trans (hw α)
            by_cases hvk : v < k
            · simp [hvk, show v < k + 1 by omega, Function.update_of_ne (by omega : v ≠ k)]
            · by_cases hveq : v = k
              · subst hveq; simp [hu_k]
              · simp [hvk, show ¬ v < k + 1 by omega, hveq]
        · refine ⟨fun u α ↦ if u = k then true else f u α, ?_, ?_⟩
          · intro u hku hu α β hagree
            by_cases huk : u = k
            · simp [huk]
            · simp only [huk, ↓reduceIte]
              exact hd u (by omega) hu α β (fun x hx1 hx2 hxe ↦ hagree x (by omega) hx2 hxe)
          · intro α
            refine (PCNF.evalMatrix_congr hclosed fun v _ ↦ ?_).trans (hw α)
            by_cases hvk : v < k
            · simp [hvk, show v < k + 1 by omega, Function.update_of_ne (by omega : v ≠ k)]
            · by_cases hveq : v = k
              · subst hveq; simp [hu_k]
              · simp [hvk, show ¬ v < k + 1 by omega, hveq]
      · rintro ⟨f, hd, hw⟩
        have hconst : ∀ α, f k α = f k (fun _ ↦ false) := fun α ↦
          hd k (le_refl k) hu_k α (fun _ ↦ false) (fun x hx1 hx2 _ ↦ by omega)
        cases hfk : f k (fun _ ↦ false) with
        | false =>
          left
          refine ⟨f, fun u hku hu α β hagree ↦ hd u (by omega) hu α β fun x hx1 hx2 hxe ↦ ?_,
            fun α ↦ ?_⟩
          · by_cases hxk' : x = k
            · subst hxk'; rw [Prefix.isExist_eq_false_of_isUniv hu_k] at hxe; cases hxe
            · exact hagree x (by omega) hx2 hxe
          · refine (PCNF.evalMatrix_congr hclosed fun v _ ↦ ?_).trans (hw α)
            by_cases hvk : v < k
            · simp [hvk, show v < k + 1 by omega, Function.update_of_ne (by omega : v ≠ k)]
            · by_cases hveq : v = k
              · subst hveq; simp [hu_k, hconst α, hfk]
              · simp [hvk, show ¬ v < k + 1 by omega]
        | true =>
          right
          refine ⟨f, fun u hku hu α β hagree ↦ hd u (by omega) hu α β fun x hx1 hx2 hxe ↦ ?_,
            fun α ↦ ?_⟩
          · by_cases hxk' : x = k
            · subst hxk'; rw [Prefix.isExist_eq_false_of_isUniv hu_k] at hxe; cases hxe
            · exact hagree x (by omega) hx2 hxe
          · refine (PCNF.evalMatrix_congr hclosed fun v _ ↦ ?_).trans (hw α)
            by_cases hvk : v < k
            · simp [hvk, show v < k + 1 by omega, Function.update_of_ne (by omega : v ≠ k)]
            · by_cases hveq : v = k
              · subst hveq; simp [hu_k, hconst α, hfk]
              · simp [hvk, show ¬ v < k + 1 by omega]
  · rw [PCNF.evalFrom_ge Φ (Nat.le_of_not_lt hk) α₀]
    constructor
    · intro hmat
      refine ⟨fun _ _ ↦ false, fun _ _ _ _ _ _ ↦ rfl, fun α ↦ ?_⟩
      exact (PCNF.evalMatrix_congr hclosed fun v hv ↦ by simp [show v < k by omega]).trans hmat
    · rintro ⟨f, _, hw⟩
      exact (PCNF.evalMatrix_congr hclosed fun v hv ↦ by simp [show v < k by omega]).trans
        (hw (fun _ ↦ false))
termination_by Φ.prefix_.length - k

/-- Game-theoretic characterization of false closed PCNF QBFs: `Φ` evaluates to false iff there
exists a winning universal strategy for `Φ`. -/
theorem PCNF.isFalse_iff_exists_winning_strategy {Φ : PCNF} (hclosed : Φ.IsClosed) :
    Φ.IsFalse ↔ ∃ s : Strategy Φ.prefix_, s.IsWinning := by
  rw [PCNF.IsFalse, PCNF.eval, evalFrom_eq_false_iff_exists_strategy Φ hclosed 0]
  constructor
  · rintro ⟨f, hd, hw⟩
    refine ⟨⟨f, fun u hu α β hagree ↦ hd u (Nat.zero_le u) hu α β
      (fun x _ hx2 hxe ↦ hagree x hx2 hxe)⟩, fun α ↦ ?_⟩
    exact (PCNF.evalMatrix_congr hclosed fun v _ ↦ by simp [Strategy.play]).trans (hw α)
  · rintro ⟨s, hs⟩
    refine ⟨s.fn, fun u _ hu α β hagree ↦ s.dep u hu α β (fun x hx2 hxe ↦ hagree x (Nat.zero_le x)
      hx2 hxe), fun α ↦ ?_⟩
    exact (PCNF.evalMatrix_congr hclosed fun v _ ↦ by simp [Strategy.play]).trans (hs α)

private theorem evalFrom_eq_true_iff_exists_existStrategy (Φ : PCNF) (hclosed : Φ.IsClosed)
    (k : ℕ) (α₀ : ℕ → Bool) :
    Φ.evalFrom k α₀ = true ↔
      ∃ f : ℕ → (ℕ → Bool) → Bool,
        (∀ x, k ≤ x → Prefix.isExist Φ.prefix_ x = true → ∀ α β : ℕ → Bool,
          (∀ u, k ≤ u → u < x → Prefix.isUniv Φ.prefix_ u = true → α u = β u) →
            f x α = f x β) ∧
        ∀ β : ℕ → Bool,
          CNF.eval
            (fun v ↦ if v < k then α₀ v else if Prefix.isExist Φ.prefix_ v then f v β else β v)
            Φ.matrix = true := by
  by_cases hk : k < Φ.prefix_.length
  · rw [PCNF.evalFrom_lt Φ hk α₀]
    cases hqk : Φ.prefix_[k] with
    | fa =>
      simp only [Bool.and_eq_true]
      have ih0 := evalFrom_eq_true_iff_exists_existStrategy Φ hclosed (k + 1)
        (Function.update α₀ k false)
      have ih1 := evalFrom_eq_true_iff_exists_existStrategy Φ hclosed (k + 1)
        (Function.update α₀ k true)
      rw [ih0, ih1]
      have hnote : Prefix.isExist Φ.prefix_ k = false := by
        simp [Prefix.isExist, List.getElem?_eq_getElem hk, hqk]
      have huk : Prefix.isUniv Φ.prefix_ k = true := by
        simp [Prefix.isUniv, List.getElem?_eq_getElem hk, hqk]
      constructor
      · rintro ⟨⟨f0, hd0, hw0⟩, ⟨f1, hd1, hw1⟩⟩
        refine ⟨fun x β ↦ if β k then f1 x β else f0 x β, ?_, ?_⟩
        · intro x hkx hx α β hagree
          have hkx_lt : k < x := by
            by_contra hle
            have heq : x = k := by omega
            subst heq; rw [hnote] at hx; cases hx
          have hak : α k = β k := hagree k (le_refl k) hkx_lt huk
          dsimp only; rw [hak]
          cases β k
          · exact hd0 x (by omega) hx α β (fun u hu1 hu2 huu ↦ hagree u (by omega) hu2 huu)
          · exact hd1 x (by omega) hx α β (fun u hu1 hu2 huu ↦ hagree u (by omega) hu2 huu)
        · intro β
          cases hbk : β k with
          | false =>
            refine (PCNF.evalMatrix_congr hclosed fun v _ ↦ ?_).trans (hw0 β)
            by_cases hvk : v < k
            · simp [hvk, show v < k + 1 by omega, Function.update_of_ne (by omega : v ≠ k)]
            · by_cases hveq : v = k
              · subst hveq; simp [hnote, hbk]
              · simp [hvk, show ¬ v < k + 1 by omega, hbk]
          | true =>
            refine (PCNF.evalMatrix_congr hclosed fun v _ ↦ ?_).trans (hw1 β)
            by_cases hvk : v < k
            · simp [hvk, show v < k + 1 by omega, Function.update_of_ne (by omega : v ≠ k)]
            · by_cases hveq : v = k
              · subst hveq; simp [hnote, hbk]
              · simp [hvk, show ¬ v < k + 1 by omega, hbk]
      · rintro ⟨f, hd, hw⟩
        refine ⟨⟨fun x β ↦ f x (Function.update β k false), ?_, ?_⟩,
                ⟨fun x β ↦ f x (Function.update β k true), ?_, ?_⟩⟩
        · intro x hkx hx α β hagree
          apply hd x (by omega) hx
          intro u hu1 hu2 huu
          by_cases huk' : u = k
          · subst huk'; simp
          · simp [Function.update_of_ne huk', hagree u (by omega) hu2 huu]
        · intro β
          refine (PCNF.evalMatrix_congr hclosed fun v _ ↦ ?_).trans
            (hw (Function.update β k false))
          by_cases hvk : v < k
          · simp [hvk, show v < k + 1 by omega, Function.update_of_ne (by omega : v ≠ k)]
          · by_cases hveq : v = k
            · subst hveq; simp [hnote]
            · simp [hvk, show ¬ v < k + 1 by omega, Function.update_of_ne hveq]
        · intro x hkx hx α β hagree
          apply hd x (by omega) hx
          intro u hu1 hu2 huu
          by_cases huk' : u = k
          · subst huk'; simp
          · simp [Function.update_of_ne huk', hagree u (by omega) hu2 huu]
        · intro β
          refine (PCNF.evalMatrix_congr hclosed fun v _ ↦ ?_).trans
            (hw (Function.update β k true))
          by_cases hvk : v < k
          · simp [hvk, show v < k + 1 by omega, Function.update_of_ne (by omega : v ≠ k)]
          · by_cases hveq : v = k
            · subst hveq; simp [hnote]
            · simp [hvk, show ¬ v < k + 1 by omega, Function.update_of_ne hveq]
    | ex =>
      simp only [Bool.or_eq_true]
      have ih0 := evalFrom_eq_true_iff_exists_existStrategy Φ hclosed (k + 1)
        (Function.update α₀ k false)
      have ih1 := evalFrom_eq_true_iff_exists_existStrategy Φ hclosed (k + 1)
        (Function.update α₀ k true)
      rw [ih0, ih1]
      have he_k : Prefix.isExist Φ.prefix_ k = true := by
        simp [Prefix.isExist, List.getElem?_eq_getElem hk, hqk]
      constructor
      · intro h
        rcases h with ⟨f, hd, hw⟩ | ⟨f, hd, hw⟩
        · refine ⟨fun x β ↦ if x = k then false else f x β, ?_, ?_⟩
          · intro x hkx hx α β hagree
            by_cases hxk : x = k
            · simp [hxk]
            · simp only [hxk, ↓reduceIte]
              exact hd x (by omega) hx α β (fun u hu1 hu2 huu ↦ hagree u (by omega) hu2 huu)
          · intro β
            refine (PCNF.evalMatrix_congr hclosed fun v _ ↦ ?_).trans (hw β)
            by_cases hvk : v < k
            · simp [hvk, show v < k + 1 by omega, Function.update_of_ne (by omega : v ≠ k)]
            · by_cases hveq : v = k
              · subst hveq; simp [he_k]
              · simp [hvk, show ¬ v < k + 1 by omega, hveq]
        · refine ⟨fun x β ↦ if x = k then true else f x β, ?_, ?_⟩
          · intro x hkx hx α β hagree
            by_cases hxk : x = k
            · simp [hxk]
            · simp only [hxk, ↓reduceIte]
              exact hd x (by omega) hx α β (fun u hu1 hu2 huu ↦ hagree u (by omega) hu2 huu)
          · intro β
            refine (PCNF.evalMatrix_congr hclosed fun v _ ↦ ?_).trans (hw β)
            by_cases hvk : v < k
            · simp [hvk, show v < k + 1 by omega, Function.update_of_ne (by omega : v ≠ k)]
            · by_cases hveq : v = k
              · subst hveq; simp [he_k]
              · simp [hvk, show ¬ v < k + 1 by omega, hveq]
      · rintro ⟨f, hd, hw⟩
        have hconst : ∀ β, f k β = f k (fun _ ↦ false) := fun β ↦
          hd k (le_refl k) he_k β (fun _ ↦ false) (fun u hu1 hu2 _ ↦ by omega)
        cases hfk : f k (fun _ ↦ false) with
        | false =>
          left
          refine ⟨f, fun x hkx hx α β hagree ↦ hd x (by omega) hx α β fun u hu1 hu2 huu ↦ ?_,
            fun β ↦ ?_⟩
          · by_cases huk' : u = k
            · subst huk'; rw [Prefix.isUniv_eq_false_of_isExist he_k] at huu; cases huu
            · exact hagree u (by omega) hu2 huu
          · refine (PCNF.evalMatrix_congr hclosed fun v _ ↦ ?_).trans (hw β)
            by_cases hvk : v < k
            · simp [hvk, show v < k + 1 by omega, Function.update_of_ne (by omega : v ≠ k)]
            · by_cases hveq : v = k
              · subst hveq; simp [he_k, hconst β, hfk]
              · simp [hvk, show ¬ v < k + 1 by omega]
        | true =>
          right
          refine ⟨f, fun x hkx hx α β hagree ↦ hd x (by omega) hx α β fun u hu1 hu2 huu ↦ ?_,
            fun β ↦ ?_⟩
          · by_cases huk' : u = k
            · subst huk'; rw [Prefix.isUniv_eq_false_of_isExist he_k] at huu; cases huu
            · exact hagree u (by omega) hu2 huu
          · refine (PCNF.evalMatrix_congr hclosed fun v _ ↦ ?_).trans (hw β)
            by_cases hvk : v < k
            · simp [hvk, show v < k + 1 by omega, Function.update_of_ne (by omega : v ≠ k)]
            · by_cases hveq : v = k
              · subst hveq; simp [he_k, hconst β, hfk]
              · simp [hvk, show ¬ v < k + 1 by omega]
  · rw [PCNF.evalFrom_ge Φ (Nat.le_of_not_lt hk) α₀]
    constructor
    · intro hmat
      refine ⟨fun _ _ ↦ false, fun _ _ _ _ _ _ ↦ rfl, fun β ↦ ?_⟩
      exact (PCNF.evalMatrix_congr hclosed fun v hv ↦ by simp [show v < k by omega]).trans hmat
    · rintro ⟨f, _, hw⟩
      exact (PCNF.evalMatrix_congr hclosed fun v hv ↦ by simp [show v < k by omega]).trans
        (hw (fun _ ↦ false))
termination_by Φ.prefix_.length - k

/-- Game-theoretic characterization of true closed PCNF QBFs: `Φ` evaluates to true iff there
exists a winning existential strategy for `Φ`. -/
theorem PCNF.isTrue_iff_exists_winning_existStrategy {Φ : PCNF} (hclosed : Φ.IsClosed) :
    Φ.IsTrue ↔ ∃ g : ExistStrategy Φ.prefix_, g.IsWinning := by
  rw [PCNF.IsTrue, PCNF.eval, evalFrom_eq_true_iff_exists_existStrategy Φ hclosed 0]
  constructor
  · rintro ⟨f, hd, hw⟩
    refine ⟨⟨f, fun x hx α β hagree ↦ hd x (Nat.zero_le x) hx α β
      (fun u _ hu2 huu ↦ hagree u hu2 huu)⟩, fun β ↦ ?_⟩
    exact (PCNF.evalMatrix_congr hclosed fun v _ ↦ by simp [ExistStrategy.play]).trans (hw β)
  · rintro ⟨g, hg⟩
    refine ⟨g.fn, fun x _ hx α β hagree ↦ g.dep x hx α β (fun u hu2 huu ↦ hagree u (Nat.zero_le u)
      hu2 huu), fun β ↦ ?_⟩
    exact (PCNF.evalMatrix_congr hclosed fun v _ ↦ by simp [ExistStrategy.play]).trans (hg β)

end PaperLib.ProofComplexity.QBF
