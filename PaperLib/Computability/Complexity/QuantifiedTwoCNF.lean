/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CslibFrontier.Computability.Complexity.Classes.NP
public import CslibFrontier.Computability.Complexity.Classes.PH
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Logics.Propositional.CNF.TwoCNF
import CslibFrontier.Computability.Complexity.Classes.PH.Closure
import CslibFrontier.Computability.Complexity.Classes.PH.Reduction
import CslibFrontier.Computability.Complexity.Problems.TwoSAT.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.GetD
import PaperLib.Computability.Complexity.TwoCNFProjection

/-!
# Quantified Extended 2-CNF and the Flögel–Karpinski–Kleine Büning Theorem

This module formalizes quantified extended 2-CNF formulas (`QE-2CNF`) with a fixed number of
quantifier alternations and proves the theorem of Flögel, Karpinski, and Kleine Büning (1991):
for every fixed alternation depth `k`, evaluating `QE-2CNF` formulas with `k` universal–existential
blocks lies in `coNP` (and its complement lies in `NP`).

In a `QE-2CNF` formula
`∀ X₁ ∃ Y₁ … ∀ Xₖ ∃ Yₖ, φ`,
each clause of `φ` may contain arbitrarily many universal literals (from `X₁, …, Xₖ`) and at most
two existential literals (from `Y₁, …, Yₖ`).

Using `PaperLib.Computability.Complexity.exists_twoCNF_elim` and
`PaperLib.Computability.Complexity.exists_sublist_of_reach`, the proof proceeds in two steps:

1. **Bounded universal instantiation**: By induction on alternation depth, every existential-first
   `EQ-2CNF` formula `∃ Y₀ ∀ X₁ ∃ Y₁ … ∀ X_d ∃ Y_d, φ` is false iff there exists a list `S` of
   `4 * |Y₀| + 1` assignments to `X₁` such that the depth-`d` expanded formula `expandEQ Φ S`
   is already false (`not_evalEQ_succ_iff`).
2. **Polynomial-time verification in `NP`**: Because `expandEQ` is polynomial-time computable and
   reduces depth by one, induction on fixed depth places unsatisfiability of `EQ-2CNF` in `NP`,
   and hence `QE-2CNF` evaluation in `coNP` (`qe2cnf_mem_coNP`).

## Main definitions

* `PaperLib.Computability.Complexity.QEClause`: clauses with arbitrary universal literals and
  existential literals tagged by `(block, variable)`.
* `PaperLib.Computability.Complexity.QE2CNF`, `PaperLib.Computability.Complexity.EQ2CNF`:
  quantified extended 2-CNF instances with unary block sizes and clauses, together with their
  binary encoding `encQE2CNF`.
* `PaperLib.Computability.Complexity.QE2CNF.WellFormed`,
  `PaperLib.Computability.Complexity.EQ2CNF.WellFormed`: syntactic well-formedness.
* `PaperLib.Computability.Complexity.EvalEQ`, `PaperLib.Computability.Complexity.EvalQE`:
  alternating Boolean evaluation semantics.
* `PaperLib.Computability.Complexity.expandEQ`: one-step universal instantiation and variable-copy
  expansion reducing alternation depth by one.

## Main results

* `PaperLib.Computability.Complexity.evalEQ_expandEQ_iff`: semantic characterization of `expandEQ`.
* `PaperLib.Computability.Complexity.not_evalEQ_succ_iff`: bounded universal instantiation witness
  characterization with `4 * |Y₀| + 1` universal assignments.
* `PaperLib.Computability.Complexity.eq2cnfUnsat_mem_NP`: for every fixed depth `d`, unsatisfiable
  well-formed `EQ-2CNF` formulas of depth `d` belong to `NP`.
* `PaperLib.Computability.Complexity.qe2cnf_mem_coNP`: **Flögel–Karpinski–Kleine Büning theorem**:
  for every fixed alternation count `k`, true well-formed `QE-2CNF` formulas of depth `k` belong to
  `coNP`.

## References

* A. Flögel, M. Karpinski, and H. Kleine Büning, *Subclasses of Quantified 2-SAT*, in:
  *CSL '90: 4th Workshop on Computer Science Logic*, Lecture Notes in Computer Science, vol. 533,
  Springer, 1991, pp. 145–155. DOI: `10.1007/3-540-54487-9_58`.
-/

public section

namespace PaperLib.Computability.Complexity

open Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM

/-! ### Syntax, well-formedness, and binary encoding -/

/-- A clause of a quantified extended 2-CNF formula: universal literals `uLits` and existential
literals `eLits`, each pairing `(block, varIndex)` with a Boolean polarity. -/
public abbrev QEClause : Type :=
  List (Literal (ℕ × ℕ)) × List (Literal (ℕ × ℕ))

/-- A quantified extended 2-CNF instance: `((uCounts, eCounts), clauses)`, where `uCounts` and
`eCounts` list the numbers of variables in each universal and existential block. -/
public abbrev QE2CNF : Type :=
  (List ℕ × List ℕ) × List QEClause

/-- Existential-first quantified extended 2-CNF instance (same underlying representation as
`QE2CNF`, with `d` universal blocks and `d + 1` existential blocks). -/
public abbrev EQ2CNF : Type := QE2CNF

/-- Binary encoding of a `QEClause`, with block and variable indices in unary. -/
@[expose]
public def encQEClause : QEClause ↪ List Bool :=
  encPair
    (encList (encPair (encPair encUnary encUnary) encBool))
    (encList (encPair (encPair encUnary encUnary) encBool))

/-- Binary encoding of a `QE2CNF` (or `EQ2CNF`) instance, with block sizes and variable indices in
unary. -/
@[expose]
public def encQE2CNF : QE2CNF ↪ List Bool :=
  encPair (encPair (encList encUnary) (encList encUnary)) (encList encQEClause)

/-- Well-formedness of an existential-first `EQ2CNF` formula of depth `d`: `d` universal blocks,
`d + 1` existential blocks, existential clause width at most `2`, and all variable indices within
the declared block sizes. -/
def EQ2CNF.WellFormed (d : ℕ) (Φ : EQ2CNF) : Prop :=
  Φ.1.1.length = d ∧ Φ.1.2.length = d + 1 ∧
  ∀ c ∈ Φ.2, c.2.length ≤ 2 ∧ (∀ l ∈ c.1, l.1.1 < d ∧ l.1.2 < Φ.1.1.getD l.1.1 0) ∧
    (∀ l ∈ c.2, l.1.1 < d + 1 ∧ l.1.2 < Φ.1.2.getD l.1.1 0)

/-- Well-formedness of a universal-first `QE2CNF` formula with `k` universal–existential blocks. -/
def QE2CNF.WellFormed (k : ℕ) (Φ : QE2CNF) : Prop :=
  Φ.1.1.length = k ∧ Φ.1.2.length = k ∧
  ∀ c ∈ Φ.2, c.2.length ≤ 2 ∧ (∀ l ∈ c.1, l.1.1 < k ∧ l.1.2 < Φ.1.1.getD l.1.1 0) ∧
    (∀ l ∈ c.2, l.1.1 < k ∧ l.1.2 < Φ.1.2.getD l.1.1 0)

/-- Executable well-formedness check for `EQ2CNF` of depth `d`. -/
def EQ2CNF.checkWF (d : ℕ) (Φ : EQ2CNF) : Bool :=
  (Φ.1.1.length == d) && (Φ.1.2.length == d + 1) &&
  Φ.2.all fun c => decide (c.2.length ≤ 2) &&
    c.1.all (fun l => decide (l.1.1 < d) && decide (l.1.2 < Φ.1.1.getD l.1.1 0)) &&
    c.2.all (fun l => decide (l.1.1 < d + 1) && decide (l.1.2 < Φ.1.2.getD l.1.1 0))

/-- Executable well-formedness check for `QE2CNF` of depth `k`. -/
def QE2CNF.checkWF (k : ℕ) (Φ : QE2CNF) : Bool :=
  (Φ.1.1.length == k) && (Φ.1.2.length == k) &&
  Φ.2.all fun c => decide (c.2.length ≤ 2) &&
    c.1.all (fun l => decide (l.1.1 < k) && decide (l.1.2 < Φ.1.1.getD l.1.1 0)) &&
    c.2.all (fun l => decide (l.1.1 < k) && decide (l.1.2 < Φ.1.2.getD l.1.1 0))

theorem QE2CNF.wellFormed_iff (k : ℕ) (Φ : QE2CNF) :
    QE2CNF.WellFormed k Φ ↔ Φ.1.1.length = k ∧ Φ.1.2.length = k ∧
      ∀ c ∈ Φ.2, c.2.length ≤ 2 ∧ (∀ l ∈ c.1, l.1.1 < k ∧ l.1.2 < Φ.1.1.getD l.1.1 0) ∧
        (∀ l ∈ c.2, l.1.1 < k ∧ l.1.2 < Φ.1.2.getD l.1.1 0) := by
  exact Iff.rfl

theorem EQ2CNF.checkWF_eq_true_iff (d : ℕ) (Φ : EQ2CNF) :
    EQ2CNF.checkWF d Φ = true ↔ EQ2CNF.WellFormed d Φ := by
  simp [EQ2CNF.checkWF, EQ2CNF.WellFormed, and_assoc]

theorem QE2CNF.checkWF_eq_true_iff (k : ℕ) (Φ : QE2CNF) :
    QE2CNF.checkWF k Φ = true ↔ QE2CNF.WellFormed k Φ := by
  simp [QE2CNF.checkWF, QE2CNF.WellFormed, and_assoc]

/-! ### Substitution and alternating semantics -/

/-- Substitute an assignment `x` into universal block `0` and decrement remaining universal block
indices (`b + 1 ↦ b`). Clauses satisfied by `x` are dropped. -/
def substU0 (x : ℕ → Bool) (cs : List QEClause) : List QEClause :=
  cs.filterMap fun c =>
    if c.1.any fun l => l.1.1 == 0 && (x l.1.2 == l.2) then none
    else some (c.1.filterMap (fun l =>
      if l.1.1 == 0 then none else some ((l.1.1 - 1, l.1.2), l.2)), c.2)

/-- Substitute an assignment `y` into existential block `0` and decrement remaining existential
block indices (`b + 1 ↦ b`). Clauses satisfied by `y` are dropped. -/
def substE0 (y : ℕ → Bool) (cs : List QEClause) : List QEClause :=
  cs.filterMap fun c =>
    if c.2.any fun l => l.1.1 == 0 && (y l.1.2 == l.2) then none
    else some (c.1, c.2.filterMap (fun l =>
      if l.1.1 == 0 then none else some ((l.1.1 - 1, l.1.2), l.2)))

@[simp] theorem substU0_nil (x : ℕ → Bool) : substU0 x [] = [] := by rfl

@[simp] theorem substE0_nil (y : ℕ → Bool) : substE0 y [] = [] := by rfl

theorem mem_substU0_iff (x : ℕ → Bool) (cs : List QEClause) (c' : QEClause) :
    c' ∈ substU0 x cs ↔ ∃ c ∈ cs, (¬ c.1.any (fun l => l.1.1 == 0 && (x l.1.2 == l.2)) = true) ∧
      c' = (c.1.filterMap (fun l =>
        if l.1.1 == 0 then none else some ((l.1.1 - 1, l.1.2), l.2)), c.2) := by
  simp only [substU0, List.mem_filterMap]
  refine ⟨fun ⟨c, hc, h⟩ => ?_, fun ⟨c, hc, h1, hc'⟩ => ⟨c, hc, by rw [hc']; simp [h1]⟩⟩
  by_cases h1 : c.1.any (fun l => l.1.1 == 0 && (x l.1.2 == l.2)) = true
  · simp [h1] at h
  · simp only [Bool.eq_false_iff.mpr h1, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
    exact ⟨c, hc, h1, h.symm⟩

theorem mem_substE0_iff (y : ℕ → Bool) (cs : List QEClause) (c' : QEClause) :
    c' ∈ substE0 y cs ↔ ∃ c ∈ cs, (¬ c.2.any (fun l => l.1.1 == 0 && (y l.1.2 == l.2)) = true) ∧
      c' = (c.1, c.2.filterMap (fun l =>
        if l.1.1 == 0 then none else some ((l.1.1 - 1, l.1.2), l.2))) := by
  simp only [substE0, List.mem_filterMap]
  refine ⟨fun ⟨c, hc, h⟩ => ?_, fun ⟨c, hc, h1, hc'⟩ => ⟨c, hc, by rw [hc']; simp [h1]⟩⟩
  by_cases h1 : c.2.any (fun l => l.1.1 == 0 && (y l.1.2 == l.2)) = true
  · simp [h1] at h
  · simp only [Bool.eq_false_iff.mpr h1, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
    exact ⟨c, hc, h1, h.symm⟩

/-- Substitution into universal block `0` using a concrete bit vector `x : List Bool`. -/
def substU0Vec (x : List Bool) (cs : List QEClause) : List QEClause :=
  substU0 (fun i => x.getD i false) cs

/-- Existential-first evaluation `∃ Y₀ ∀ X₁ ∃ Y₁ … ∀ X_d ∃ Y_d, cs`. -/
def EvalEQ : ℕ → List QEClause → Prop
  | 0, cs => ∃ y : ℕ → Bool, ∀ c ∈ cs, (c.2.any fun l => y l.1.2 == l.2) = true
  | d + 1, cs => ∃ y : ℕ → Bool, ∀ x : ℕ → Bool, EvalEQ d (substU0 x (substE0 y cs))

/-- Universal-first evaluation `∀ X₁ ∃ Y₁ … ∀ X_k ∃ Y_k, cs`. -/
def EvalQE : ℕ → List QEClause → Prop
  | 0, cs => cs = []
  | k + 1, cs => ∀ x : ℕ → Bool, EvalEQ k (substU0 x cs)

@[simp] theorem evalQE_zero (cs : List QEClause) : EvalQE 0 cs ↔ cs = [] := by exact Iff.rfl

theorem evalQE_succ (k : ℕ) (cs : List QEClause) :
    EvalQE (k + 1) cs ↔ ∀ x : ℕ → Bool, EvalEQ k (substU0 x cs) := by exact Iff.rfl

theorem evalEQ_zero (cs : List QEClause) :
    EvalEQ 0 cs ↔ ∃ y : ℕ → Bool, ∀ c ∈ cs, (c.2.any fun l => y l.1.2 == l.2) = true := by
  exact Iff.rfl

theorem evalQE_succ_succ (d : ℕ) (cs : List QEClause) :
    EvalQE (d + 2) cs ↔
      ∀ x₀ : ℕ → Bool, ∃ y₀ : ℕ → Bool, EvalQE (d + 1) (substE0 y₀ (substU0 x₀ cs)) := by
  exact Iff.rfl

/-- Existential-first semantics restricted to well-formed instances of depth `d`. -/
def eq2cnfUnsat (d : ℕ) : Set EQ2CNF := {Φ | EQ2CNF.WellFormed d Φ ∧ ¬ EvalEQ d Φ.2}

/-- Universal-first semantics restricted to well-formed instances of depth `k`. -/
def qe2cnfTrue (k : ℕ) : Set QE2CNF := {Φ | QE2CNF.WellFormed k Φ ∧ EvalQE k Φ.2}

theorem mem_qe2cnfTrue_iff (k : ℕ) (Φ : QE2CNF) :
    Φ ∈ qe2cnfTrue k ↔ QE2CNF.WellFormed k Φ ∧ EvalQE k Φ.2 := by exact Iff.rfl

/-- Convert a depth-`0` clause list into a plain propositional `CNF ℕ` on block-`0` existential
variables. -/
def toCNF (cs : List QEClause) : CNF ℕ :=
  cs.map fun c => c.2.map fun l => (l.1.2, l.2)

theorem evalEQ_zero_iff_satisfiable (cs : List QEClause) :
    EvalEQ 0 cs ↔ (toCNF cs).Satisfiable := by
  simp only [EvalEQ, toCNF, CNF.Satisfiable, CNF.eval_eq_true_iff, List.mem_map,
    forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, Clause.eval_eq_true_iff,
    List.any_eq_true, beq_iff_eq]
  refine exists_congr fun y => forall_congr' fun c => imp_congr_right fun _ => ?_
  constructor
  · rintro ⟨l, hl, hly⟩
    exact ⟨(l.1.2, l.2), ⟨l, hl, rfl⟩, hly⟩
  · rintro ⟨_, ⟨l, hl, rfl⟩, hly⟩
    exact ⟨l, hl, hly⟩

/-! ### Shared substitution and list-index helpers -/

private theorem getD_drop_eq (l : List ℕ) (k i : ℕ) :
    (l.drop k).getD i 0 = l.getD (k + i) 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]

private theorem substU0_cons (x : ℕ → Bool) (c : QEClause) (t : List QEClause) :
    substU0 x (c :: t) =
      if c.1.any fun l => l.1.1 == 0 && (x l.1.2 == l.2) then substU0 x t
      else (c.1.filterMap (fun l =>
        if l.1.1 == 0 then none else some ((l.1.1 - 1, l.1.2), l.2)), c.2) :: substU0 x t := by
  simp only [substU0, List.filterMap_cons]; split_ifs <;> rfl

private theorem substE0_cons (y : ℕ → Bool) (c : QEClause) (t : List QEClause) :
    substE0 y (c :: t) =
      if c.2.any fun l => l.1.1 == 0 && (y l.1.2 == l.2) then substE0 y t
      else (c.1, c.2.filterMap (fun l =>
        if l.1.1 == 0 then none else some ((l.1.1 - 1, l.1.2), l.2))) :: substE0 y t := by
  simp only [substE0, List.filterMap_cons]; split_ifs <;> rfl

private theorem substE0_substU0_comm (x y : ℕ → Bool) (cs : List QEClause) :
    substU0 x (substE0 y cs) = substE0 y (substU0 x cs) := by
  induction cs with
  | nil => rfl
  | cons c t ih =>
    rw [substE0_cons, substU0_cons]
    by_cases hu : c.1.any (fun l => l.1.1 == 0 && (x l.1.2 == l.2)) = true <;>
    by_cases he : c.2.any (fun l => l.1.1 == 0 && (y l.1.2 == l.2)) = true <;>
    simp [hu, he, substU0_cons, substE0_cons, ih]

private theorem substU0_congr {x₁ x₂ : ℕ → Bool} {cs : List QEClause}
    (h : ∀ c ∈ cs, ∀ l ∈ c.1, l.1.1 = 0 → x₁ l.1.2 = x₂ l.1.2) :
    substU0 x₁ cs = substU0 x₂ cs := by
  induction cs with
  | nil => rfl
  | cons c t ih =>
    rw [substU0_cons, substU0_cons]
    have ha : (c.1.any fun l => l.1.1 == 0 && (x₁ l.1.2 == l.2)) =
        (c.1.any fun l => l.1.1 == 0 && (x₂ l.1.2 == l.2)) := by
      rw [Bool.eq_iff_iff]
      simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq]
      exact ⟨fun ⟨l, hl, h0, hv⟩ => ⟨l, hl, h0, by rwa [← h c List.mem_cons_self l hl h0]⟩,
        fun ⟨l, hl, h0, hv⟩ => ⟨l, hl, h0, by rwa [h c List.mem_cons_self l hl h0]⟩⟩
    rw [ha, ih (fun d hd => h d (List.mem_cons_of_mem c hd))]

private theorem substE0_congr {y₁ y₂ : ℕ → Bool} {cs : List QEClause}
    (h : ∀ c ∈ cs, ∀ l ∈ c.2, l.1.1 = 0 → y₁ l.1.2 = y₂ l.1.2) :
    substE0 y₁ cs = substE0 y₂ cs := by
  induction cs with
  | nil => rfl
  | cons c t ih =>
    rw [substE0_cons, substE0_cons]
    have ha : (c.2.any fun l => l.1.1 == 0 && (y₁ l.1.2 == l.2)) =
        (c.2.any fun l => l.1.1 == 0 && (y₂ l.1.2 == l.2)) := by
      rw [Bool.eq_iff_iff]
      simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq]
      exact ⟨fun ⟨l, hl, h0, hv⟩ => ⟨l, hl, h0, by rwa [← h c List.mem_cons_self l hl h0]⟩,
        fun ⟨l, hl, h0, hv⟩ => ⟨l, hl, h0, by rwa [h c List.mem_cons_self l hl h0]⟩⟩
    rw [ha, ih (fun d hd => h d (List.mem_cons_of_mem c hd))]

private theorem substU0_map_e {f : List (Literal (ℕ × ℕ)) → List (Literal (ℕ × ℕ))}
    (x : ℕ → Bool) (cs : List QEClause) :
    substU0 x (cs.map fun c => (c.1, f c.2)) = (substU0 x cs).map fun c => (c.1, f c.2) := by
  induction cs with
  | nil => rfl
  | cons c t ih =>
    simp only [List.map_cons, substU0_cons]
    by_cases hu : c.1.any (fun l => l.1.1 == 0 && (x l.1.2 == l.2)) = true <;>
    simp [hu, ih]

private theorem mem_substU0_eBounds {x : ℕ → Bool} {cs : List QEClause} {c : QEClause}
    (hc : c ∈ substU0 x cs) : ∃ c₀ ∈ cs, c.2 = c₀.2 := by
  obtain ⟨c₀, hc₀, _, rfl⟩ := (mem_substU0_iff x cs c).mp hc; exact ⟨c₀, hc₀, rfl⟩

private theorem mem_substU0_uBounds {x : ℕ → Bool} {cs : List QEClause} {c : QEClause}
    (hc : c ∈ substU0 x cs) {l : Literal (ℕ × ℕ)} (hl : l ∈ c.1) :
    ∃ c₀ ∈ cs, ∃ l₀ ∈ c₀.1, l₀.1.1 ≠ 0 ∧ l = ((l₀.1.1 - 1, l₀.1.2), l₀.2) := by
  obtain ⟨c₀, hc₀, _, rfl⟩ := (mem_substU0_iff x cs c).mp hc
  obtain ⟨l₀, hl₀, hle⟩ := List.mem_filterMap.mp hl
  split_ifs at hle with hl0; cases hle; exact ⟨c₀, hc₀, l₀, hl₀, beq_iff_eq.not.mp hl0, rfl⟩

private theorem mem_substE0_eBounds {y : ℕ → Bool} {cs : List QEClause} {c : QEClause}
    (hc : c ∈ substE0 y cs) {l : Literal (ℕ × ℕ)} (hl : l ∈ c.2) :
    ∃ c₀ ∈ cs, ∃ l₀ ∈ c₀.2, l₀.1.1 ≠ 0 ∧ l = ((l₀.1.1 - 1, l₀.1.2), l₀.2) := by
  obtain ⟨c₀, hc₀, _, rfl⟩ := (mem_substE0_iff y cs c).mp hc
  obtain ⟨l₀, hl₀, hle⟩ := List.mem_filterMap.mp hl
  split_ifs at hle with hl0; cases hle; exact ⟨c₀, hc₀, l₀, hl₀, beq_iff_eq.not.mp hl0, rfl⟩

private theorem mem_substE0_uBounds {y : ℕ → Bool} {cs : List QEClause} {c : QEClause}
    (hc : c ∈ substE0 y cs) : ∃ c₀ ∈ cs, c.1 = c₀.1 := by
  obtain ⟨c₀, hc₀, _, rfl⟩ := (mem_substE0_iff y cs c).mp hc; exact ⟨c₀, hc₀, rfl⟩

/-! ### Depth-reducing expansion and bounded universal instantiation -/

/-- Remap existential block/variable coordinates when instantiating `X₀` by `S.length` copies:
block `0` is shared, block `1` is merged into block `0` after `e₀`, and block `b + 2` becomes
block `b + 1` in disjoint slices of width `eCounts.getD (b + 2) 0`. -/
def expandELit (eCounts : List ℕ) (idx : ℕ) (l : Literal (ℕ × ℕ)) : Literal (ℕ × ℕ) :=
  let e₀ := eCounts.getD 0 0
  let e₁ := eCounts.getD 1 0
  if l.1.1 == 0 then l
  else if l.1.1 == 1 then ((0, e₀ + idx * e₁ + l.1.2), l.2)
  else ((l.1.1 - 1, idx * eCounts.getD l.1.1 0 + l.1.2), l.2)

/-- Remap all existential literals of a clause for copy `idx`. -/
def expandClause (eCounts : List ℕ) (idx : ℕ) (c : QEClause) : QEClause :=
  (c.1, c.2.map (expandELit eCounts idx))

/-- One-step depth-reducing expansion of an `EQ2CNF` formula `Φ` along a list `S` of assignments
to universal block `0`. -/
def expandEQ (Φ : EQ2CNF) (S : List (List Bool)) : EQ2CNF :=
  let e₀ := Φ.1.2.getD 0 0
  let e₁ := Φ.1.2.getD 1 0
  let k := S.length
  let uCounts' := Φ.1.1.drop 1
  let eCounts' := (e₀ + k * e₁) :: (Φ.1.2.drop 2).map (k * ·)
  let clauses' := (List.range k).flatMap fun idx =>
    (substU0Vec (S.getD idx []) Φ.2).map (expandClause Φ.1.2 idx)
  ((uCounts', eCounts'), clauses')

private theorem any_filterMap_e0_iff (y : ℕ → Bool) (lits : List (Literal (ℕ × ℕ))) :
    (lits.filterMap fun l =>
      if l.1.1 == 0 then none else some ((l.1.1 - 1, l.1.2), l.2)).any
      (fun l => l.1.1 == 0 && (y l.1.2 == l.2)) = true ↔
    lits.any (fun l => l.1.1 == 1 && (y l.1.2 == l.2)) = true := by
  simp only [List.any_eq_true, List.mem_filterMap, Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨_, ⟨l, hl, hle⟩, h0, hv⟩
    split_ifs at hle with hl0; cases hle
    exact ⟨l, hl, by dsimp only at h0; omega, hv⟩
  · rintro ⟨l, hl, h1, hv⟩
    exact ⟨((0, l.1.2), l.2), ⟨l, hl, by simp [h1]⟩, rfl, hv⟩

private theorem substE0_expandClause (eCounts : List ℕ) (idx : ℕ)
    (y₀ y₁ : ℕ → Bool) (c : QEClause)
    (hbounds : ∀ l ∈ c.2, l.1.2 < eCounts.getD l.1.1 0) :
    let e₀ := eCounts.getD 0 0
    let e₁ := eCounts.getD 1 0
    let y' : ℕ → Bool := fun j =>
      if j < e₀ then y₀ j else y₁ (j - (e₀ + idx * e₁))
    substE0 y' [expandClause eCounts idx c] =
      (substE0 y₁ (substE0 y₀ [c])).map fun d =>
        (d.1, d.2.map fun l => ((l.1.1, idx * (eCounts.drop 2).getD l.1.1 0 + l.1.2), l.2)) := by
  intro e₀ e₁ y'
  have hy0 : ∀ l ∈ c.2, l.1.1 = 0 → y' l.1.2 = y₀ l.1.2 := fun l hl hb => by
    simp [y', show l.1.2 < e₀ by simpa [e₀, hb] using hbounds l hl]
  have hy1 : ∀ l ∈ c.2, l.1.1 = 1 → y' (e₀ + idx * e₁ + l.1.2) = y₁ l.1.2 := fun l _ _ => by
    simp [y', show ¬ e₀ + idx * e₁ + l.1.2 < e₀ by omega]
  have hcond :
      ((c.2.map (expandELit eCounts idx)).any fun l => l.1.1 == 0 && (y' l.1.2 == l.2)) ↔
      (c.2.any (fun l => l.1.1 == 0 && (y₀ l.1.2 == l.2)) ∨
       c.2.any (fun l => l.1.1 == 1 && (y₁ l.1.2 == l.2))) := by
    simp only [List.any_eq_true, List.mem_map, Bool.and_eq_true, beq_iff_eq]
    constructor
    · rintro ⟨_, ⟨l, hl, rfl⟩, hb, hv⟩
      unfold expandELit at hb hv
      by_cases h0 : l.1.1 = 0
      · simp only [h0, beq_self_eq_true, ↓reduceIte] at hv
        exact .inl ⟨l, hl, h0, (hy0 l hl h0).symm.trans hv⟩
      · by_cases h1 : l.1.1 = 1
        · simp only [beq_iff_eq, ↓reduceIte, h1, beq_self_eq_true] at hv
          exact .inr ⟨l, hl, h1, (hy1 l hl h1).symm.trans hv⟩
        · simp only [h0, beq_iff_eq, ↓reduceIte, h1] at hb; omega
    · rintro (⟨l, hl, h0, hv⟩ | ⟨l, hl, h1, hv⟩)
      · exact ⟨expandELit eCounts idx l, ⟨l, hl, rfl⟩, by simp [expandELit, h0],
          by dsimp only [expandELit]; simp only [h0, beq_self_eq_true, ↓reduceIte];
             exact (hy0 l hl h0).trans hv⟩
      · exact ⟨expandELit eCounts idx l, ⟨l, hl, rfl⟩, by simp [expandELit, h1],
          by dsimp only [expandELit]
             simp only [h1, beq_iff_eq, one_ne_zero, ↓reduceIte, beq_self_eq_true]
             exact (hy1 l hl h1).trans hv⟩
  rw [substE0_cons, substE0_cons]
  change (if ((c.2.map (expandELit eCounts idx)).any fun l => l.1.1 == 0 && (y' l.1.2 == l.2))
      then [] else _) = _
  by_cases h0 : c.2.any (fun l => l.1.1 == 0 && (y₀ l.1.2 == l.2)) = true
  · simp [h0, hcond.mpr (.inl h0), substE0]
  · simp only [h0, Bool.false_eq_true, ↓reduceIte, substE0_cons]
    by_cases h1 : c.2.any (fun l => l.1.1 == 1 && (y₁ l.1.2 == l.2)) = true
    · have hL := hcond.mpr (.inr h1)
      have h1' := (any_filterMap_e0_iff y₁ c.2).mpr h1
      simp only [hL, h1', ↓reduceIte, substE0, List.filterMap_nil, List.map_nil]
    · have hL : ¬ ((c.2.map (expandELit eCounts idx)).any fun l =>
          l.1.1 == 0 && (y' l.1.2 == l.2)) = true := by rw [hcond]; simp [h0, h1]
      have h1' := mt (any_filterMap_e0_iff y₁ c.2).mp h1
      simp only [hL, h1', Bool.false_eq_true, ↓reduceIte, substE0, expandClause,
        List.filterMap_nil, List.map_cons, List.map_nil, List.cons.injEq, Prod.mk.injEq,
        true_and, and_true]
      rw [List.filterMap_map, List.map_filterMap, List.filterMap_filterMap]
      refine List.filterMap_congr fun l _ => ?_
      dsimp only [Function.comp_def, expandELit]
      by_cases hl0 : l.1.1 = 0
      · simp [hl0]
      · by_cases hl1 : l.1.1 = 1
        · simp [hl1]
        · have hdrop : (eCounts.drop 2).getD (l.1.1 - 1 - 1) 0 = eCounts.getD l.1.1 0 := by
            rw [getD_drop_eq]; congr 1; omega
          simp only [hl0, hl1, beq_iff_eq, ↓reduceIte, show l.1.1 - 1 ≠ 0 by omega,
            Option.bind_some, Option.map_some, hdrop]

private theorem div_mod_block {e₀ e₁ idx x : ℕ} (hx : x < e₁) :
    let j := e₀ + idx * e₁ + x
    ¬ j < e₀ ∧ (j - e₀) / e₁ = idx ∧ (j - e₀) % e₁ = x ∧ j - (e₀ + idx * e₁) = x := by
  have he1 : 0 < e₁ := Nat.zero_lt_of_lt hx
  have hsub : e₀ + idx * e₁ + x - e₀ = idx * e₁ + x := by omega
  refine ⟨by omega, ?_, ?_, by omega⟩
  · rw [hsub, Nat.mul_comm, Nat.mul_add_div he1, Nat.div_eq_of_lt hx, Nat.add_zero]
  · rw [hsub, Nat.mul_add_mod', Nat.mod_eq_of_lt hx]

/-- Shifting existential variables into disjoint blocks of widths `widths` preserves `EvalEQ`. -/
private theorem evalEQ_disjoint_blocks :
    ∀ (m : ℕ) (widths : List ℕ) (K : ℕ) (cs_i : ℕ → List QEClause),
      widths.length = m + 1 →
      (∀ idx < K, ∀ c ∈ cs_i idx,
        ∀ l ∈ c.2, l.1.1 < m + 1 ∧ l.1.2 < widths.getD l.1.1 0) →
      (EvalEQ m ((List.range K).flatMap fun idx =>
          (cs_i idx).map fun c => (c.1, c.2.map fun l =>
            ((l.1.1, idx * widths.getD l.1.1 0 + l.1.2), l.2))) ↔
        ∀ idx < K, EvalEQ m (cs_i idx))
  | 0, widths, K, cs_i, _, hbounds => by
    simp only [EvalEQ, List.mem_flatMap, List.mem_range, List.mem_map,
      forall_exists_index, and_imp]
    constructor
    · rintro ⟨Y, hY⟩ idx hidx
      refine ⟨fun j => Y (idx * widths.getD 0 0 + j), fun c hc => ?_⟩
      have h := hY _ idx hidx c hc rfl
      simp only [List.any_eq_true, List.mem_map, beq_iff_eq] at h ⊢
      obtain ⟨_, ⟨l, hl, rfl⟩, hlY⟩ := h
      have hb0 : l.1.1 = 0 := Nat.lt_one_iff.mp (hbounds idx hidx c hc l hl).1
      exact ⟨l, hl, by rwa [hb0] at hlY⟩
    · intro hall
      choose y hy using hall
      let w0 := widths.getD 0 0
      refine ⟨fun j => if w0 = 0 then false else
        if hk : j / w0 < K then y (j / w0) hk (j % w0) else false, ?_⟩
      rintro _ idx hidx c hc rfl
      obtain ⟨l, hl, hly⟩ := List.any_eq_true.mp (hy idx hidx c hc)
      refine List.any_eq_true.mpr ⟨_, List.mem_map_of_mem hl, ?_⟩
      have hb := hbounds idx hidx c hc l hl
      have hb0 : l.1.1 = 0 := Nat.lt_one_iff.mp hb.1
      have hlt : l.1.2 < w0 := by simpa [w0, hb0] using hb.2
      have hne : w0 ≠ 0 := Nat.ne_of_gt (Nat.zero_lt_of_lt hlt)
      obtain ⟨_, hdiv, hmod, _⟩ := div_mod_block (e₀ := 0) (idx := idx) hlt
      simp only [Nat.zero_add, Nat.sub_zero] at hdiv hmod
      simp only [beq_iff_eq] at hly ⊢
      rw [hb0]
      change (if w0 = 0 then false else if hk : (idx * w0 + l.1.2) / w0 < K
        then y ((idx * w0 + l.1.2) / w0) hk ((idx * w0 + l.1.2) % w0) else false) = l.2
      simp only [hne, ↓reduceIte, ↓reduceDIte, hdiv, hmod, hidx, hly]
  | m + 1, widths, K, cs_i, hwlen, hbounds => by
    let w0 := widths.getD 0 0
    let remap (idx : ℕ) (c : QEClause) : QEClause :=
      (c.1, c.2.map fun l => ((l.1.1, idx * widths.getD l.1.1 0 + l.1.2), l.2))
    have hcomm_e (Y : ℕ → Bool) (idx : ℕ) (cs : List QEClause) :
        substE0 Y (cs.map (remap idx)) =
          (substE0 (fun j => Y (idx * w0 + j)) cs).map fun c =>
            (c.1, c.2.map fun l =>
              ((l.1.1, idx * (widths.drop 1).getD l.1.1 0 + l.1.2), l.2)) := by
      induction cs with
      | nil => rfl
      | cons c t iht =>
        simp only [List.map_cons, substE0_cons]
        have hcond :
            ((c.2.map fun l => ((l.1.1, idx * widths.getD l.1.1 0 + l.1.2), l.2)).any
              fun l => l.1.1 == 0 && (Y l.1.2 == l.2)) =
            (c.2.any fun l => l.1.1 == 0 && (Y (idx * w0 + l.1.2) == l.2)) := by
          rw [Bool.eq_iff_iff]
          simp only [List.any_eq_true, List.mem_map, Bool.and_eq_true, beq_iff_eq]
          constructor
          · rintro ⟨_, ⟨l, hl, rfl⟩, h0, hv⟩
            refine ⟨l, hl, h0, ?_⟩
            dsimp only [w0]; rwa [h0] at hv
          · rintro ⟨l, hl, h0, hv⟩
            refine ⟨_, ⟨l, hl, rfl⟩, h0, ?_⟩
            dsimp only [w0] at hv; rwa [h0]
        change (if ((c.2.map fun l => ((l.1.1, idx * widths.getD l.1.1 0 + l.1.2), l.2)).any
            fun l => l.1.1 == 0 && (Y l.1.2 == l.2)) = true then _ else _) = _
        rw [hcond]
        by_cases he : c.2.any (fun l => l.1.1 == 0 && (Y (idx * w0 + l.1.2) == l.2)) = true
        · simp [he, iht]
        · simp only [he, Bool.false_eq_true, ↓reduceIte, remap, List.map_cons, iht,
            List.cons.injEq, Prod.mk.injEq, true_and, and_true]
          rw [List.filterMap_map, List.map_filterMap]
          refine List.filterMap_congr fun l _ => ?_
          by_cases hl0 : l.1.1 = 0
          · simp [hl0]
          · have hdrop : (widths.drop 1).getD (l.1.1 - 1) 0 = widths.getD l.1.1 0 := by
              rw [getD_drop_eq]; congr 1; omega
            simp only [Function.comp_apply, beq_iff_eq, hl0, ↓reduceIte, Option.map_some, hdrop]
    have hstep_bounds (y_fn : ℕ → ℕ → Bool) (x : ℕ → Bool) :
        ∀ idx < K, ∀ c ∈ substU0 x (substE0 (y_fn idx) (cs_i idx)),
          ∀ l ∈ c.2, l.1.1 < m + 1 ∧ l.1.2 < (widths.drop 1).getD l.1.1 0 := by
      intro idx hidx c hc l hl
      obtain ⟨c₀, hc₀, hce⟩ := mem_substU0_eBounds hc
      obtain ⟨c₁, hc₁, l₀, hl₀, hl0, rfl⟩ := mem_substE0_eBounds hc₀ (hce ▸ hl)
      have hb := hbounds idx hidx c₁ hc₁ l₀ hl₀
      have hdrop : (widths.drop 1).getD (l₀.1.1 - 1) 0 = widths.getD l₀.1.1 0 := by
        rw [getD_drop_eq]; congr 1; omega
      exact ⟨by dsimp only; omega, by dsimp only; rw [hdrop]; exact hb.2⟩
    simp only [EvalEQ]
    constructor
    · rintro ⟨Y, hY⟩
      have hall (x : ℕ → Bool) : ∀ idx < K,
          EvalEQ m (substU0 x (substE0 (fun j => Y (idx * w0 + j)) (cs_i idx))) := by
        have hYx := hY x
        have hflat : substU0 x (substE0 Y ((List.range K).flatMap fun idx =>
            (cs_i idx).map (remap idx))) =
          (List.range K).flatMap fun idx =>
            (substU0 x (substE0 (fun j => Y (idx * w0 + j)) (cs_i idx))).map fun c =>
              (c.1, c.2.map fun l =>
                ((l.1.1, idx * (widths.drop 1).getD l.1.1 0 + l.1.2), l.2)) := by
          have h1 : substE0 Y ((List.range K).flatMap fun idx => (cs_i idx).map (remap idx)) =
              (List.range K).flatMap fun idx => substE0 Y ((cs_i idx).map (remap idx)) := by
            simp only [substE0, List.filterMap_flatMap]
          rw [h1]; simp only [substU0, List.filterMap_flatMap]
          refine List.flatMap_congr fun idx _ => ?_
          change substU0 x (substE0 Y ((cs_i idx).map (remap idx))) = _
          rw [hcomm_e Y idx (cs_i idx), substU0_map_e]; rfl
        rw [hflat] at hYx
        exact (evalEQ_disjoint_blocks m (widths.drop 1) K _ (by simp [hwlen])
          (hstep_bounds (fun idx j => Y (idx * w0 + j)) x)).mp hYx
      exact fun idx hidx => ⟨fun j => Y (idx * w0 + j), fun x => hall x idx hidx⟩
    · intro hall
      choose y hy using hall
      let Y : ℕ → Bool := fun j =>
        if w0 = 0 then false else if hk : j / w0 < K then y (j / w0) hk (j % w0) else false
      refine ⟨Y, fun x => ?_⟩
      let y' : ℕ → ℕ → Bool := fun idx j => if h : idx < K then y idx h j else false
      have hflat : substU0 x (substE0 Y ((List.range K).flatMap fun idx =>
          (cs_i idx).map (remap idx))) =
        (List.range K).flatMap fun idx =>
          (substU0 x (substE0 (y' idx) (cs_i idx))).map fun c =>
            (c.1, c.2.map fun l =>
              ((l.1.1, idx * (widths.drop 1).getD l.1.1 0 + l.1.2), l.2)) := by
        have h1 : substE0 Y ((List.range K).flatMap fun idx => (cs_i idx).map (remap idx)) =
            (List.range K).flatMap fun idx => substE0 Y ((cs_i idx).map (remap idx)) := by
          simp only [substE0, List.filterMap_flatMap]
        rw [h1]; simp only [substU0, List.filterMap_flatMap]
        refine List.flatMap_congr fun idx hidx => ?_
        have hidx' : idx < K := List.mem_range.mp hidx
        change substU0 x (substE0 Y ((cs_i idx).map (remap idx))) = _
        rw [hcomm_e Y idx (cs_i idx), substU0_map_e]
        congr 1; congr 1
        refine substE0_congr fun c hc l hl hl0 => ?_
        have hlt : l.1.2 < w0 := by simpa [w0, hl0] using (hbounds idx hidx' c hc l hl).2
        have hne : w0 ≠ 0 := Nat.ne_of_gt (Nat.zero_lt_of_lt hlt)
        obtain ⟨_, hdiv, hmod, _⟩ := div_mod_block (e₀ := 0) (idx := idx) hlt
        simp only [Nat.zero_add, Nat.sub_zero] at hdiv hmod
        simp [Y, y', hne, hdiv, hmod, hidx']
      rw [hflat]
      refine (evalEQ_disjoint_blocks m (widths.drop 1) K _ (by simp [hwlen])
        (hstep_bounds y' x)).mpr fun idx hidx => ?_
      simpa only [y', hidx, ↓reduceDIte] using hy idx hidx x

/-- Key structural property of `expandEQ`: expanding `Φ` by a list `S` of assignments to `X₀`
is semantically equivalent to `∃ y₀, ∀ x ∈ S, EvalEQ d (substU0Vec x (substE0 y₀ Φ.2))`. -/
theorem evalEQ_expandEQ_iff (d : ℕ) (Φ : EQ2CNF) (hWF : EQ2CNF.WellFormed (d + 1) Φ)
    (S : List (List Bool)) :
    EvalEQ d (expandEQ Φ S).2 ↔
      ∃ y₀ : ℕ → Bool, ∀ idx < S.length,
        EvalEQ d (substU0Vec (S.getD idx []) (substE0 y₀ Φ.2)) := by
  let e₀ := Φ.1.2.getD 0 0
  let e₁ := Φ.1.2.getD 1 0
  let K := S.length
  have hpeel (y₀ : ℕ → Bool) (y₁ : ℕ → ℕ → Bool) :
      let y' : ℕ → Bool := fun j =>
        if j < e₀ then y₀ j
        else if e₁ = 0 then false
        else y₁ ((j - e₀) / e₁) ((j - e₀) % e₁)
      substE0 y' (expandEQ Φ S).2 =
        (List.range K).flatMap fun idx =>
          (substE0 (y₁ idx) (substU0Vec (S.getD idx []) (substE0 y₀ Φ.2))).map fun c =>
            (c.1, c.2.map fun l =>
              ((l.1.1, idx * (Φ.1.2.drop 2).getD l.1.1 0 + l.1.2), l.2)) := by
    intro y'
    simp only [expandEQ, substE0, List.filterMap_flatMap]
    refine List.flatMap_congr fun idx _ => ?_
    change substE0 y' ((substU0Vec (S.getD idx []) Φ.2).map (expandClause Φ.1.2 idx)) =
      (substE0 (y₁ idx) (substU0Vec (S.getD idx []) (substE0 y₀ Φ.2))).map fun c =>
        (c.1, c.2.map fun l => ((l.1.1, idx * (Φ.1.2.drop 2).getD l.1.1 0 + l.1.2), l.2))
    unfold substU0Vec
    rw [substE0_substU0_comm]
    have hbounds_u : ∀ c ∈ substU0 (fun i => (S.getD idx []).getD i false) Φ.2,
        ∀ l ∈ c.2, l.1.2 < Φ.1.2.getD l.1.1 0 := fun c hc l hl => by
      obtain ⟨c₀, hc₀, hce⟩ := mem_substU0_eBounds hc; rw [hce] at hl
      exact ((hWF.2.2 c₀ hc₀).2.2 l hl).2
    generalize substU0 (fun i => (S.getD idx []).getD i false) Φ.2 = cs at hbounds_u ⊢
    induction cs with
    | nil => rfl
    | cons c t ihc =>
      have hstep := substE0_expandClause Φ.1.2 idx y₀ (y₁ idx) c (hbounds_u c List.mem_cons_self)
      have hhead : substE0 y' [expandClause Φ.1.2 idx c] =
          substE0 (fun j => if j < e₀ then y₀ j else y₁ idx (j - (e₀ + idx * e₁)))
            [expandClause Φ.1.2 idx c] := by
        refine substE0_congr fun _ hcm l hl hl0 => ?_
        simp only [List.mem_singleton] at hcm; subst hcm
        obtain ⟨l₀, hl₀, rfl⟩ := List.mem_map.mp hl
        have hb := hbounds_u c List.mem_cons_self l₀ hl₀
        unfold expandELit at hl0 ⊢
        by_cases h0 : l₀.1.1 = 0
        · simp [h0, y', show l₀.1.2 < e₀ by simpa [e₀, h0] using hb]
        · by_cases h1 : l₀.1.1 = 1
          · have hlt1 : l₀.1.2 < e₁ := by simpa [e₁, h1] using hb
            obtain ⟨hge, hdiv, hmod, hsub⟩ := div_mod_block (e₀ := e₀) (idx := idx) hlt1
            simp only [h1, beq_iff_eq, one_ne_zero, ↓reduceIte, beq_self_eq_true]
            change y' (e₀ + idx * e₁ + l₀.1.2) =
              if e₀ + idx * e₁ + l₀.1.2 < e₀ then y₀ (e₀ + idx * e₁ + l₀.1.2)
              else y₁ idx (e₀ + idx * e₁ + l₀.1.2 - (e₀ + idx * e₁))
            simp only [y', hge, ↓reduceIte, Nat.ne_of_gt (Nat.zero_lt_of_lt hlt1), hdiv, hmod, hsub]
          · simp [h0, h1] at hl0; omega
      have hcons_split : ∀ (y : ℕ → Bool) (x : QEClause) (xs : List QEClause),
          substE0 y (x :: xs) = substE0 y [x] ++ substE0 y xs := fun y x xs => by
        simp only [substE0, List.filterMap_cons, List.filterMap_nil]; split_ifs <;> simp
      change substE0 y' (expandClause Φ.1.2 idx c :: t.map (expandClause Φ.1.2 idx)) = _
      rw [hcons_split y' (expandClause Φ.1.2 idx c), hhead, hstep,
        ihc (fun d hd => hbounds_u d (List.mem_cons_of_mem c hd)), ← List.map_append]
      congr 1; rw [hcons_split y₀ c t]; simp only [substE0, List.filterMap_append]
  cases d with
  | zero =>
    constructor
    · rintro ⟨Y, hY⟩
      refine ⟨Y, fun idx hidx => ⟨fun j => Y (e₀ + idx * e₁ + j), fun c hc => ?_⟩⟩
      unfold substU0Vec at hc
      rw [substE0_substU0_comm] at hc
      obtain ⟨c₀, hc₀, hsub0⟩ := List.mem_filterMap.mp hc
      split_ifs at hsub0 with hy0_c; cases hsub0
      obtain ⟨l', hl', hl'Y⟩ := List.any_eq_true.mp
        (hY _ (List.mem_flatMap.mpr ⟨idx, List.mem_range.mpr hidx, List.mem_map_of_mem hc₀⟩))
      obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hl'
      obtain ⟨c_orig, hc_orig, hce⟩ := mem_substU0_eBounds hc₀
      have hlb := (hWF.2.2 c_orig hc_orig).2.2 l (hce ▸ hl)
      unfold expandELit at hl'Y
      by_cases hb0 : l.1.1 = 0
      · simp only [hb0, beq_self_eq_true, ↓reduceIte] at hl'Y
        exact absurd (List.any_eq_true.mpr ⟨l, hl, by simp [hb0, hl'Y]⟩) hy0_c
      · have hb1 : l.1.1 = 1 := by omega
        simp only [hb1, beq_iff_eq, one_ne_zero, ↓reduceIte, beq_self_eq_true] at hl'Y
        exact List.any_eq_true.mpr ⟨((0, l.1.2), l.2),
          List.mem_filterMap.mpr ⟨l, hl, by simp [hb1]⟩, beq_iff_eq.mpr hl'Y⟩
    · rintro ⟨y₀, hall⟩
      choose y₁ hy₁ using hall
      let Y : ℕ → Bool := fun j =>
        if j < e₀ then y₀ j else if e₁ = 0 then false
        else if hidx : (j - e₀) / e₁ < K then y₁ ((j - e₀) / e₁) hidx ((j - e₀) % e₁)
        else false
      refine ⟨Y, fun c hc => ?_⟩
      obtain ⟨idx, hidx, hcm⟩ := List.mem_flatMap.mp hc
      have hidx' : idx < K := List.mem_range.mp hidx
      obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hcm
      obtain ⟨c_orig, hc_orig, hce⟩ := mem_substU0_eBounds hc₀
      by_cases hy0_c : c₀.2.any (fun l => l.1.1 == 0 && (y₀ l.1.2 == l.2)) = true
      · obtain ⟨l, hl, hl0⟩ := List.any_eq_true.mp hy0_c
        simp only [Bool.and_eq_true, beq_iff_eq] at hl0
        have hlt : l.1.2 < e₀ := by
          have := ((hWF.2.2 c_orig hc_orig).2.2 l (hce ▸ hl)).2; simpa [e₀, hl0.1] using this
        exact List.any_eq_true.mpr ⟨expandELit Φ.1.2 idx l, List.mem_map_of_mem hl,
          by simp [expandELit, hl0.1, Y, hlt, hl0.2]⟩
      · have hmem_e : (c₀.1, c₀.2.filterMap fun l =>
            if l.1.1 == 0 then none else some ((l.1.1 - 1, l.1.2), l.2)) ∈
            substU0Vec (S.getD idx []) (substE0 y₀ Φ.2) := by
          unfold substU0Vec
          rw [substE0_substU0_comm]; exact List.mem_filterMap.mpr ⟨c₀, hc₀, by simp [hy0_c]⟩
        obtain ⟨l', hl', hl'y⟩ := List.any_eq_true.mp (hy₁ idx hidx' _ hmem_e)
        obtain ⟨l, hl, hl_eq⟩ := List.mem_filterMap.mp hl'
        split_ifs at hl_eq with hl0; cases hl_eq
        simp only [beq_iff_eq] at hl0
        have hlb := (hWF.2.2 c_orig hc_orig).2.2 l (hce ▸ hl)
        have hb1 : l.1.1 = 1 := by omega
        have hlt1 : l.1.2 < e₁ := by simpa [e₁, hb1] using hlb.2
        obtain ⟨hge, hdiv, hmod, _⟩ := div_mod_block (e₀ := e₀) (idx := idx) hlt1
        refine List.any_eq_true.mpr ⟨expandELit Φ.1.2 idx l, List.mem_map_of_mem hl, ?_⟩
        simp only [expandELit, hb1, beq_iff_eq, one_ne_zero, ↓reduceIte, beq_self_eq_true]
        change Y (e₀ + idx * e₁ + l.1.2) = l.2
        simp only [Y, hge, ↓reduceIte, Nat.ne_of_gt (Nat.zero_lt_of_lt hlt1), hdiv, hmod, hidx',
          ↓reduceDIte]
        exact beq_iff_eq.mp hl'y
  | succ d =>
    have hstep_bounds (y₀ : ℕ → Bool) (y₁ : ℕ → ℕ → Bool) (x : ℕ → Bool) :
        ∀ idx < K, ∀ c ∈ substU0 x (substE0 (y₁ idx)
            (substU0Vec (S.getD idx []) (substE0 y₀ Φ.2))),
          ∀ l ∈ c.2, l.1.1 < d + 1 ∧ l.1.2 < (Φ.1.2.drop 2).getD l.1.1 0 := by
      intro idx _ c hc l hl
      obtain ⟨c₀, hc₀, hce⟩ := mem_substU0_eBounds hc; rw [hce] at hl
      obtain ⟨c₁, hc₁, l₁, hl₁, hl10, rfl⟩ := mem_substE0_eBounds hc₀ hl
      obtain ⟨c₂, hc₂, hce2⟩ := mem_substU0_eBounds hc₁; rw [hce2] at hl₁
      obtain ⟨c₃, hc₃, l₀, hl₀, _, hle0⟩ := mem_substE0_eBounds hc₂ hl₁
      cases hle0
      have hb := (hWF.2.2 c₃ hc₃).2.2 l₀ hl₀
      dsimp only at hl10 ⊢
      have hdrop : (Φ.1.2.drop 2).getD (l₀.1.1 - 1 - 1) 0 = Φ.1.2.getD l₀.1.1 0 := by
        rw [getD_drop_eq]; congr 1; omega
      exact ⟨by omega, by rw [hdrop]; exact hb.2⟩
    have hpush_flat (x : ℕ → Bool) (cs_i : ℕ → List QEClause) :
        substU0 x ((List.range K).flatMap fun idx => (cs_i idx).map fun c =>
          (c.1, c.2.map fun l => ((l.1.1, idx * (Φ.1.2.drop 2).getD l.1.1 0 + l.1.2), l.2))) =
        (List.range K).flatMap fun idx => (substU0 x (cs_i idx)).map fun c =>
          (c.1, c.2.map fun l => ((l.1.1, idx * (Φ.1.2.drop 2).getD l.1.1 0 + l.1.2), l.2)) := by
      simp only [substU0, List.filterMap_flatMap]
      exact List.flatMap_congr fun idx _ => substU0_map_e x (cs_i idx)
    constructor
    · rintro ⟨Y, hY⟩
      refine ⟨Y, fun idx hidx => ⟨fun j => Y (e₀ + idx * e₁ + j), fun x => ?_⟩⟩
      have hY_eq : substE0 Y (expandEQ Φ S).2 =
          (List.range K).flatMap fun idx =>
            (substE0 (fun j => Y (e₀ + idx * e₁ + j))
              (substU0Vec (S.getD idx []) (substE0 Y Φ.2))).map fun c =>
              (c.1, c.2.map fun l =>
                ((l.1.1, idx * (Φ.1.2.drop 2).getD l.1.1 0 + l.1.2), l.2)) := by
        have hp := hpeel Y (fun idx j => Y (e₀ + idx * e₁ + j))
        dsimp only at hp; rw [← hp]
        refine substE0_congr fun c hc l hl hl0 => ?_
        obtain ⟨idx', _, hcm⟩ := List.mem_flatMap.mp hc
        obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hcm
        obtain ⟨l₀, hl₀, rfl⟩ := List.mem_map.mp hl
        obtain ⟨c_orig, hc_orig, hce⟩ := mem_substU0_eBounds hc₀
        have hb := (hWF.2.2 c_orig hc_orig).2.2 l₀ (hce ▸ hl₀)
        unfold expandELit at hl0 ⊢
        by_cases h0 : l₀.1.1 = 0
        · simp [h0, show l₀.1.2 < e₀ by simpa [e₀, h0] using hb.2]
        · by_cases h1 : l₀.1.1 = 1
          · have hlt1 : l₀.1.2 < e₁ := by simpa [e₁, h1] using hb.2
            obtain ⟨hge, hdiv, hmod, _⟩ := div_mod_block (e₀ := e₀) (idx := idx') hlt1
            simp only [h1, beq_iff_eq, one_ne_zero, ↓reduceIte, beq_self_eq_true]
            change Y (e₀ + idx' * e₁ + l₀.1.2) =
              if e₀ + idx' * e₁ + l₀.1.2 < e₀ then Y (e₀ + idx' * e₁ + l₀.1.2)
              else if e₁ = 0 then false
              else Y (e₀ + (e₀ + idx' * e₁ + l₀.1.2 - e₀) / e₁ * e₁ +
                (e₀ + idx' * e₁ + l₀.1.2 - e₀) % e₁)
            simp only [hge, ↓reduceIte, Nat.ne_of_gt (Nat.zero_lt_of_lt hlt1), hdiv, hmod]
          · simp [h0, h1] at hl0; omega
      have hYx := hY x
      rw [hY_eq, hpush_flat] at hYx
      exact (evalEQ_disjoint_blocks d (Φ.1.2.drop 2) K _ (by have := hWF.2.1; simp [this])
        (hstep_bounds Y (fun idx j => Y (e₀ + idx * e₁ + j)) x)).mp hYx idx hidx
    · rintro ⟨y₀, hall⟩
      choose y₁ hy₁ using hall
      let y₁' : ℕ → ℕ → Bool := fun idx j => if h : idx < K then y₁ idx h j else false
      let Y' : ℕ → Bool := fun j =>
        if j < e₀ then y₀ j else if e₁ = 0 then false else y₁' ((j - e₀) / e₁) ((j - e₀) % e₁)
      refine ⟨Y', fun x => ?_⟩
      rw [hpeel y₀ y₁', hpush_flat]
      refine (evalEQ_disjoint_blocks d (Φ.1.2.drop 2) K _ (by have := hWF.2.1; simp [this])
        (hstep_bounds y₀ y₁' x)).mpr fun idx hidx => ?_
      simpa only [y₁', hidx, ↓reduceDIte] using hy₁ idx hidx x

/-- `expandEQ` preserves syntactic well-formedness (reducing depth from `d + 1` to `d`). -/
theorem wellFormed_expandEQ {d : ℕ} {Φ : EQ2CNF} (hWF : EQ2CNF.WellFormed (d + 1) Φ)
    (S : List (List Bool)) :
    EQ2CNF.WellFormed d (expandEQ Φ S) := by
  let e₀ := Φ.1.2.getD 0 0
  let e₁ := Φ.1.2.getD 1 0
  let K := S.length
  refine ⟨by simp [expandEQ, hWF.1], by simp [expandEQ, hWF.2.1], fun c hc => ?_⟩
  simp only [expandEQ] at hc
  obtain ⟨idx, hidx, hcm⟩ := List.mem_flatMap.mp hc
  have hidx' : idx < K := List.mem_range.mp hidx
  obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hcm
  obtain ⟨c_orig, hc_orig, hce⟩ := mem_substU0_eBounds hc₀
  have hco := hWF.2.2 c_orig hc_orig
  refine ⟨by simpa [expandClause, hce] using hco.1, ?_, ?_⟩
  · intro l hl
    obtain ⟨c₁, hc₁, l₀, hl₀, hl0, rfl⟩ := mem_substU0_uBounds hc₀ hl
    have hb := (hWF.2.2 c₁ hc₁).2.1 l₀ hl₀
    have hdrop : (Φ.1.1.drop 1).getD (l₀.1.1 - 1) 0 = Φ.1.1.getD l₀.1.1 0 := by
      rw [getD_drop_eq]; congr 1; omega
    dsimp only [expandEQ]
    exact ⟨by omega, by rw [hdrop]; exact hb.2⟩
  · intro l hl
    obtain ⟨l₀, hl₀, rfl⟩ := List.mem_map.mp hl
    have hb := hco.2.2 l₀ (hce ▸ hl₀)
    dsimp only [expandEQ]
    unfold expandELit
    by_cases h0 : l₀.1.1 = 0
    · simp only [h0, beq_self_eq_true, ↓reduceIte]
      have : l₀.1.2 < e₀ := by simpa [e₀, h0] using hb.2
      exact ⟨Nat.zero_lt_succ d, by simp only [List.getD_cons_zero]; omega⟩
    · by_cases h1 : l₀.1.1 = 1
      · simp only [h1, beq_iff_eq, one_ne_zero, ↓reduceIte, beq_self_eq_true]
        have hlt1 : l₀.1.2 < e₁ := by simpa [e₁, h1] using hb.2
        have : idx * e₁ + l₀.1.2 < (idx + 1) * e₁ := by rw [Nat.add_mul, Nat.one_mul]; omega
        have : (idx + 1) * e₁ ≤ K * e₁ := Nat.mul_le_mul_right e₁ hidx'
        exact ⟨Nat.zero_lt_succ d, by
          simp only [List.getD_cons_zero]
          change e₀ + idx * e₁ + l₀.1.2 < e₀ + K * e₁; omega⟩
      · simp only [h0, beq_iff_eq, ↓reduceIte, h1]
        have hget : (((e₀ + K * e₁) :: (Φ.1.2.drop 2).map (K * ·)).getD (l₀.1.1 - 1) 0) =
            K * Φ.1.2.getD l₀.1.1 0 := by
          obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (show 2 ≤ l₀.1.1 by omega)
          have hsub : l₀.1.1 - 1 = m + 1 := by omega
          rw [hsub, List.getD_cons_succ, List.getD_eq_getElem?_getD, List.getElem?_map,
            List.getElem?_drop, show 2 + m = l₀.1.1 by omega,
            List.getElem?_eq_getElem (by have := hWF.2.1; omega)]
          simp only [Option.map_some, Option.getD_some]
          rw [List.getD_eq_getElem _ _ (by have := hWF.2.1; omega)]
        rw [hget]
        have : idx * Φ.1.2.getD l₀.1.1 0 + l₀.1.2 < (idx + 1) * Φ.1.2.getD l₀.1.1 0 := by
          rw [Nat.add_mul, Nat.one_mul]; omega
        have : (idx + 1) * Φ.1.2.getD l₀.1.1 0 ≤ K * Φ.1.2.getD l₀.1.1 0 :=
          Nat.mul_le_mul_right _ hidx'
        exact ⟨by omega, by omega⟩

/-- Merge existential block `0` (indices `< zSize`) and existential block `1` into a single
block `0`, shifting blocks `b + 2 ↦ b + 1`. -/
private def mergeE01 (zSize : ℕ) (cs : List QEClause) : List QEClause :=
  cs.map fun c =>
    (c.1, c.2.map fun l =>
      if l.1.1 == 0 then l
      else if l.1.1 == 1 then ((0, zSize + l.1.2), l.2)
      else ((l.1.1 - 1, l.1.2), l.2))

private theorem substE0_mergeE01 (zSize : ℕ) (z y : ℕ → Bool) (cs : List QEClause)
    (hz : ∀ c ∈ cs, ∀ l ∈ c.2, l.1.1 = 0 → l.1.2 < zSize) :
    substE0 (fun j => if j < zSize then z j else y (j - zSize)) (mergeE01 zSize cs) =
      substE0 y (substE0 z cs) := by
  induction cs with
  | nil => rfl
  | cons c t ih =>
    have hzc := hz c List.mem_cons_self
    have hzt : ∀ d ∈ t, ∀ l ∈ d.2, l.1.1 = 0 → l.1.2 < zSize :=
      fun d hd => hz d (List.mem_cons_of_mem c hd)
    let zy : ℕ → Bool := fun j => if j < zSize then z j else y (j - zSize)
    let f : Literal (ℕ × ℕ) → Literal (ℕ × ℕ) := fun l =>
      if l.1.1 == 0 then l
      else if l.1.1 == 1 then ((0, zSize + l.1.2), l.2)
      else ((l.1.1 - 1, l.1.2), l.2)
    have hcond :
        ((c.2.map f).any fun l => l.1.1 == 0 && (zy l.1.2 == l.2)) ↔
        (c.2.any (fun l => l.1.1 == 0 && (z l.1.2 == l.2)) ∨
         c.2.any (fun l => l.1.1 == 1 && (y l.1.2 == l.2))) := by
      simp only [List.any_eq_true, List.mem_map, Bool.and_eq_true, beq_iff_eq]
      constructor
      · rintro ⟨_, ⟨l, hl, rfl⟩, hb, hv⟩
        dsimp only [f] at hb hv
        by_cases h0 : l.1.1 = 0
        · simp only [h0, beq_self_eq_true, ↓reduceIte, zy, hzc l hl h0] at hv
          exact .inl ⟨l, hl, h0, hv⟩
        · by_cases h1 : l.1.1 = 1
          · have hge : ¬ zSize + l.1.2 < zSize := by omega
            simp only [h1, beq_iff_eq, one_ne_zero, ↓reduceIte, beq_self_eq_true, zy, hge,
              Nat.add_sub_cancel_left] at hv
            exact .inr ⟨l, hl, h1, hv⟩
          · simp only [h0, beq_iff_eq, ↓reduceIte, h1] at hb; omega
      · rintro (⟨l, hl, h0, hv⟩ | ⟨l, hl, h1, hv⟩)
        · exact ⟨l, ⟨l, hl, by dsimp only [f]; simp [h0]⟩, h0, by simp [zy, hzc l hl h0, hv]⟩
        · exact ⟨((0, zSize + l.1.2), l.2), ⟨l, hl, by dsimp only [f]; simp [h1]⟩, rfl,
            by simp [zy, show ¬ zSize + l.1.2 < zSize by omega, hv]⟩
    simp only [mergeE01, List.map_cons]
    rw [substE0_cons, substE0_cons]
    change (if ((c.2.map f).any fun l => l.1.1 == 0 && (zy l.1.2 == l.2)) = true then _ else _) = _
    by_cases h0 : c.2.any (fun l => l.1.1 == 0 && (z l.1.2 == l.2)) = true
    · simp only [hcond.mpr (.inl h0), ↓reduceIte, h0]; exact ih hzt
    · simp only [h0, Bool.false_eq_true, ↓reduceIte, substE0_cons]
      by_cases h1 : c.2.any (fun l => l.1.1 == 1 && (y l.1.2 == l.2)) = true
      · simp only [hcond.mpr (.inr h1), (any_filterMap_e0_iff y c.2).mpr h1, ↓reduceIte]
        exact ih hzt
      · have hL : ¬ ((c.2.map f).any fun l => l.1.1 == 0 && (zy l.1.2 == l.2)) = true := by
          rw [hcond]; simp [h0, h1]
        have h1' := mt (any_filterMap_e0_iff y c.2).mp h1
        simp only [hL, h1', Bool.false_eq_true, ↓reduceIte, List.cons.injEq, Prod.mk.injEq,
          true_and]
        refine ⟨?_, ih hzt⟩
        rw [List.filterMap_map, List.filterMap_filterMap]
        refine List.filterMap_congr fun l _ => ?_
        dsimp only [Function.comp_def, f]
        by_cases hl0 : l.1.1 = 0
        · simp [hl0]
        · by_cases hl1 : l.1.1 = 1
          · simp [hl1]
          · simp [hl0, hl1, show l.1.1 - 1 ≠ 0 by omega]

/-- **2-CNF projection for arbitrary depth**: for every depth `d`, eliminating the inner blocks
of `EvalEQ d (substE0 z cs)` leaves an equivalent 2-CNF over the outer variables `< zSize`. -/
private theorem exists_twoCNF_of_evalEQ :
    ∀ (d : ℕ) (zSize : ℕ) (uCounts : List ℕ) (cs : List QEClause),
      uCounts.length = d →
      (∀ c ∈ cs, c.2.length ≤ 2 ∧
        (∀ l ∈ c.1, l.1.1 < d ∧ l.1.2 < uCounts.getD l.1.1 0) ∧
        (∀ l ∈ c.2, l.1.1 = 0 → l.1.2 < zSize)) →
      ∃ ψ : CNF ℕ, (∀ c ∈ ψ, c.length ≤ 2) ∧
        (∀ c ∈ ψ, ∀ l ∈ c, l.1 < zSize) ∧
        ∀ z : ℕ → Bool, EvalEQ d (substE0 z cs) ↔ ψ.eval z = true
  | 0, zSize, _, cs, _, hcs => by
    let φ : CNF (ℕ ⊕ ℕ) := cs.map fun c => c.2.map fun l =>
      if l.1.1 == 0 then (Sum.inl l.1.2, l.2) else (Sum.inr l.1.2, l.2)
    have hw : ∀ c ∈ φ, c.length ≤ 2 := fun c hc => by
      obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc; simpa using (hcs c₀ hc₀).1
    obtain ⟨ψ, hψw, hψv, hψeq⟩ := exists_twoCNF_elim φ hw
    refine ⟨ψ, hψw, fun c hc l hl => ?_, fun z => ?_⟩
    · obtain ⟨c', hc', hm⟩ := hψv c hc l hl
      obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc'
      obtain ⟨l₀, hl₀, hl_eq⟩ := List.mem_map.mp hm
      split_ifs at hl_eq with h0
      · have h1 := Prod.mk.inj hl_eq
        have h2 := Sum.inl.inj h1.1
        rw [← h2]
        exact (hcs c₀ hc₀).2.2 l₀ hl₀ (beq_iff_eq.mp h0)
      · exact nomatch (Prod.mk.inj hl_eq).1
    · rw [← hψeq z]
      simp only [EvalEQ, φ, substE0, CNF.eval_eq_true_iff, List.mem_map,
        forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, List.mem_filterMap,
        Clause.eval_eq_true_iff]
      refine exists_congr fun y => ⟨fun h c hc => ?_, fun h c' c hc hcf => ?_⟩
      · by_cases hz : c.2.any (fun l => l.1.1 == 0 && (z l.1.2 == l.2)) = true
        · obtain ⟨l, hl, hlz⟩ := List.any_eq_true.mp hz
          simp only [Bool.and_eq_true, beq_iff_eq] at hlz
          exact ⟨(Sum.inl l.1.2, l.2), ⟨l, hl, by simp [hlz.1]⟩, hlz.2⟩
        · obtain ⟨l', hl', hl'y⟩ := List.any_eq_true.mp (h _ c hc (by simp [hz]; rfl))
          obtain ⟨l, hl, hle⟩ := List.mem_filterMap.mp hl'
          split_ifs at hle with hl0; cases hle
          simp only [beq_iff_eq] at hl'y
          exact ⟨(Sum.inr l.1.2, l.2), ⟨l, hl, by simp [hl0]⟩, hl'y⟩
      · split_ifs at hcf with hz; cases hcf
        obtain ⟨_, ⟨l, hl, rfl⟩, hlval⟩ := h c hc
        by_cases hl0 : l.1.1 = 0
        · simp only [hl0, beq_self_eq_true, ↓reduceIte, Sum.elim_inl] at hlval
          exact absurd (List.any_eq_true.mpr ⟨l, hl, by simp [hl0, hlval]⟩) hz
        · simp only [hl0, beq_iff_eq, ↓reduceIte, Sum.elim_inr] at hlval
          exact List.any_eq_true.mpr ⟨((l.1.1 - 1, l.1.2), l.2),
            List.mem_filterMap.mpr ⟨l, hl, by simp [hl0]⟩, by simp [hlval]⟩
  | d + 1, zSize, uCounts, cs, huLen, hcs => by
    classical
    let u₀ := uCounts.getD 0 0
    let eSize : ℕ := (cs.flatMap fun c => c.2.map fun l => l.1.2 + 1).foldr max 0
    have heSize : ∀ c ∈ cs, ∀ l ∈ c.2, l.1.2 < eSize := fun c hc l hl => by
      have hmem : l.1.2 + 1 ∈ cs.flatMap (fun c => c.2.map fun l => l.1.2 + 1) :=
        List.mem_flatMap.mpr ⟨c, hc, List.mem_map.mpr ⟨l, hl, rfl⟩⟩
      have := List.le_max_of_le' 0 hmem le_rfl; omega
    have hstep (x : Fin u₀ → Bool) :
        ∃ ψx : CNF ℕ, (∀ c ∈ ψx, c.length ≤ 2) ∧
          (∀ c ∈ ψx, ∀ l ∈ c, l.1 < zSize + eSize) ∧
          ∀ zy : ℕ → Bool,
            EvalEQ d (substE0 zy (substU0 (fun i => if h : i < u₀ then x ⟨i, h⟩ else false)
              (mergeE01 zSize cs))) ↔ ψx.eval zy = true := by
      refine exists_twoCNF_of_evalEQ d (zSize + eSize) (uCounts.drop 1) _ (by simp [huLen]) ?_
      intro c hc
      obtain ⟨c₁, hc₁, hce⟩ := mem_substU0_eBounds hc
      obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc₁
      have hco := hcs c₀ hc₀
      refine ⟨by simpa [hce] using hco.1, ?_, ?_⟩
      · intro l hl
        obtain ⟨c₂, hc₂, l₀, hl₀, hl0, rfl⟩ := mem_substU0_uBounds hc hl
        obtain ⟨c₀', hc₀', rfl⟩ := List.mem_map.mp hc₂
        have hb := (hcs c₀' hc₀').2.1 l₀ hl₀
        have hdrop : (uCounts.drop 1).getD (l₀.1.1 - 1) 0 = uCounts.getD l₀.1.1 0 := by
          rw [getD_drop_eq]; congr 1; omega
        dsimp only
        exact ⟨by omega, by rw [hdrop]; exact hb.2⟩
      · intro l hl hb0
        rw [hce] at hl
        obtain ⟨l₀, hl₀, rfl⟩ := List.mem_map.mp hl
        by_cases h0 : l₀.1.1 = 0
        · simp only [h0, beq_self_eq_true, ↓reduceIte]
          have := hco.2.2 l₀ hl₀ h0; omega
        · by_cases h1 : l₀.1.1 = 1
          · simp only [h1, beq_iff_eq, one_ne_zero, ↓reduceIte, beq_self_eq_true]
            have := heSize c₀ hc₀ l₀ hl₀; omega
          · simp only [h0, beq_iff_eq, ↓reduceIte, h1] at hb0; omega
    choose ψx hψx_w _ hψx_eq using hstep
    let allX : List (Fin u₀ → Bool) := (Finset.univ : Finset (Fin u₀ → Bool)).toList
    let ψAll : CNF ℕ := allX.flatMap ψx
    let φ : CNF (ℕ ⊕ ℕ) := ψAll.map fun c => c.map fun l =>
      if l.1 < zSize then (Sum.inl l.1, l.2) else (Sum.inr (l.1 - zSize), l.2)
    have hφw : ∀ c ∈ φ, c.length ≤ 2 := fun c hc => by
      obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
      obtain ⟨x, _, hcx⟩ := List.mem_flatMap.mp hc₀
      simpa using hψx_w x c₀ hcx
    obtain ⟨ψ, hψw, hψv, hψeq⟩ := exists_twoCNF_elim φ hφw
    refine ⟨ψ, hψw, fun c hc l hl => ?_, fun z => ?_⟩
    · obtain ⟨c', hc', hm⟩ := hψv c hc l hl
      obtain ⟨c₀, _, rfl⟩ := List.mem_map.mp hc'
      obtain ⟨l₀, _, hl_eq⟩ := List.mem_map.mp hm
      split_ifs at hl_eq with hlt
      · have h1 := Prod.mk.inj hl_eq
        have h2 := Sum.inl.inj h1.1
        rw [← h2]; exact hlt
      · exact nomatch (Prod.mk.inj hl_eq).1
    · rw [← hψeq z]
      have hφ_eval (y : ℕ → Bool) :
          φ.eval (Sum.elim z y) = true ↔
            ∀ x : Fin u₀ → Bool, (ψx x).eval
              (fun j => if j < zSize then z j else y (j - zSize)) = true := by
        simp only [φ, ψAll, CNF.eval_eq_true_iff, List.mem_map, List.mem_flatMap,
          Clause.eval_eq_true_iff]
        constructor
        · intro h x c hc
          obtain ⟨_, hmem, hlval⟩ :=
            h _ ⟨c, ⟨x, Finset.mem_toList.mpr (Finset.mem_univ x), hc⟩, rfl⟩
          obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hmem
          refine ⟨l, hl, ?_⟩
          split_ifs at hlval with hlt <;> simpa [hlt] using hlval
        · rintro h _ ⟨c, ⟨x, _, hc⟩, rfl⟩
          obtain ⟨l, hl, hlval⟩ := h x c hc
          refine ⟨_, List.mem_map.mpr ⟨l, hl, rfl⟩, ?_⟩
          split_ifs with hlt <;> simpa [hlt] using hlval
      simp only [hφ_eval, EvalEQ]
      refine exists_congr fun y => ⟨fun h x => ?_, fun h x => ?_⟩
      · have hx := h (fun i => if hi : i < u₀ then x ⟨i, hi⟩ else false)
        rw [← hψx_eq x, ← substE0_substU0_comm,
          substE0_mergeE01 zSize z y cs (fun c hc => (hcs c hc).2.2)]
        exact hx
      · have hx := (hψx_eq (fun i => x i.1) _).mpr (h (fun i => x i.1))
        rw [← substE0_substU0_comm,
          substE0_mergeE01 zSize z y cs (fun c hc => (hcs c hc).2.2)] at hx
        have hag : substU0 x (substE0 y (substE0 z cs)) =
            substU0 (fun i => if i < u₀ then x i else false) (substE0 y (substE0 z cs)) := by
          refine substU0_congr fun c hc l hl hl0 => ?_
          obtain ⟨c₁, hc₁, hcu1⟩ := mem_substE0_uBounds hc
          obtain ⟨c₀, hc₀, hcu0⟩ := mem_substE0_uBounds hc₁
          rw [hcu1, hcu0] at hl
          have hlt : l.1.2 < u₀ := by simpa [u₀, hl0] using ((hcs c₀ hc₀).2.1 l hl).2
          simp [hlt]
        rw [hag]
        exact hx

/-- **Bounded universal instantiation** (main combinatorial lemma of Flögel, Karpinski, and
Kleine Büning): a well-formed `EQ2CNF` formula `Φ` of depth `d + 1` is false if and only if there
exists a list `S` of `4 * e₀ + 1` assignments to `X₀` (each of length `u₀`) such that
`expandEQ Φ S` is already false. -/
theorem not_evalEQ_succ_iff (d : ℕ) (Φ : EQ2CNF) (hWF : EQ2CNF.WellFormed (d + 1) Φ) :
    ¬ EvalEQ (d + 1) Φ.2 ↔
      ∃ S : List (List Bool),
        S.length = 4 * Φ.1.2.getD 0 0 + 1 ∧
        (∀ x ∈ S, x.length = Φ.1.1.getD 0 0) ∧
        ¬ EvalEQ d (expandEQ Φ S).2 := by
  classical
  let u₀ := Φ.1.1.getD 0 0
  let e₀ := Φ.1.2.getD 0 0
  constructor
  · intro hnot
    have hstep (x : Fin u₀ → Bool) :
        ∃ ψx : CNF ℕ, (∀ c ∈ ψx, c.length ≤ 2) ∧
          (∀ c ∈ ψx, ∀ l ∈ c, l.1 < e₀) ∧
          ∀ y₀ : ℕ → Bool,
            EvalEQ d (substU0Vec (List.ofFn x) (substE0 y₀ Φ.2)) ↔ ψx.eval y₀ = true := by
      have hcomm : ∀ y₀, substU0Vec (List.ofFn x) (substE0 y₀ Φ.2) =
          substE0 y₀ (substU0Vec (List.ofFn x) Φ.2) := fun y₀ => substE0_substU0_comm _ y₀ Φ.2
      simp_rw [hcomm]
      refine exists_twoCNF_of_evalEQ d e₀ (Φ.1.1.drop 1) _ (by simp [hWF.1]) fun c hc => ?_
      obtain ⟨c₀, hc₀, hce⟩ := mem_substU0_eBounds hc
      have hco := hWF.2.2 c₀ hc₀
      refine ⟨hce ▸ hco.1, ?_, fun l hl hb0 => by
          simpa [e₀, hb0] using (hco.2.2 l (hce ▸ hl)).2⟩
      intro l hl
      obtain ⟨c₁, hc₁, l₀, hl₀, hl0, rfl⟩ := mem_substU0_uBounds hc hl
      have hb := (hWF.2.2 c₁ hc₁).2.1 l₀ hl₀
      have hdrop : (Φ.1.1.drop 1).getD (l₀.1.1 - 1) 0 = Φ.1.1.getD l₀.1.1 0 := by
        rw [getD_drop_eq]; congr 1; omega
      dsimp only; exact ⟨by omega, by rw [hdrop]; exact hb.2⟩
    choose ψx hψx_w hψx_v hψx_eq using hstep
    let allX : List (Fin u₀ → Bool) := (Finset.univ : Finset (Fin u₀ → Bool)).toList
    let ψAll : CNF ℕ := allX.flatMap ψx
    have hψAll_w : ∀ c ∈ ψAll, c.length ≤ 2 := fun c hc => by
      obtain ⟨x, _, hcx⟩ := List.mem_flatMap.mp hc; exact hψx_w x c hcx
    have hψAll_v : ∀ c ∈ ψAll, ∀ l ∈ c, l.1 < e₀ := fun c hc => by
      obtain ⟨x, _, hcx⟩ := List.mem_flatMap.mp hc; exact hψx_v x c hcx
    have hunsat : ¬ ψAll.Satisfiable := by
      rintro ⟨y₀, hy₀⟩
      apply hnot
      refine ⟨y₀, fun x => ?_⟩
      let xf : Fin u₀ → Bool := fun i => x i.1
      have hev : (ψx xf).eval y₀ = true :=
        (CNF.eval_eq_true_iff y₀ _).mpr fun c hc =>
          (CNF.eval_eq_true_iff y₀ _).mp hy₀ c
            (List.mem_flatMap.mpr ⟨xf, Finset.mem_toList.mpr (Finset.mem_univ xf), hc⟩)
      have hag : substU0 x (substE0 y₀ Φ.2) = substU0Vec (List.ofFn xf) (substE0 y₀ Φ.2) := by
        refine substU0_congr fun c hc l hl hl0 => ?_
        obtain ⟨c₀, hc₀, hcu⟩ := mem_substE0_uBounds hc
        have hlt : l.1.2 < u₀ := by simpa [u₀, hl0] using ((hWF.2.2 c₀ hc₀).2.1 l (hcu ▸ hl)).2
        rw [List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact hlt), List.getElem_ofFn]
      rw [hag]
      exact (hψx_eq xf y₀).mpr hev
    have hexS0 : ∃ S₀ : List (List Bool),
        S₀.length ≤ 4 * e₀ + 1 ∧ (∀ x ∈ S₀, x.length = u₀) ∧
        ¬ EvalEQ d (expandEQ Φ S₀).2 := by
      rcases (CNF.not_satisfiable_iff_of_width_le_two hψAll_w).mp hunsat with hnil | ⟨v, h1, h2⟩
      · obtain ⟨x, _, hnx⟩ := List.mem_flatMap.mp hnil
        refine ⟨[List.ofFn x], by simp, fun w hw => by
            simp only [List.mem_singleton] at hw; subst hw; simp, ?_⟩
        rw [evalEQ_expandEQ_iff d Φ hWF]
        rintro ⟨y₀, hy₀⟩
        have h0 := (hψx_eq x y₀).mp (hy₀ 0 (by simp))
        simpa [Clause.eval] using (CNF.eval_eq_true_iff y₀ _).mp h0 [] hnx
      · obtain ⟨φ₁, hφ₁sub, hφ₁len, hφ₁r⟩ := exists_sublist_of_reach hψAll_v h1
        obtain ⟨φ₂, hφ₂sub, hφ₂len, hφ₂r⟩ := exists_sublist_of_reach hψAll_v h2
        have hchoose (c : Clause ℕ) (hc : c ∈ φ₁ ++ φ₂) : ∃ x : Fin u₀ → Bool, c ∈ ψx x := by
          obtain ⟨x, _, hcx⟩ := List.mem_flatMap.mp
            ((List.mem_append.mp hc).elim (hφ₁sub c) (hφ₂sub c))
          exact ⟨x, hcx⟩
        let S₀ : List (List Bool) := (φ₁ ++ φ₂).attach.map fun ⟨c, hc⟩ =>
          List.ofFn (hchoose c hc).choose
        refine ⟨S₀, by simp only [S₀, List.length_map, List.length_attach,
          List.length_append]; omega,
          fun w hw => by obtain ⟨⟨c, hc⟩, _, rfl⟩ := List.mem_map.mp hw; simp, ?_⟩
        rw [evalEQ_expandEQ_iff d Φ hWF]
        rintro ⟨y₀, hy₀⟩
        let φ₁₂ : CNF ℕ := (φ₁ ++ φ₂).attach.flatMap fun ⟨c, hc⟩ => ψx (hchoose c hc).choose
        have hφ₁₂_sat : φ₁₂.eval y₀ = true := by
          refine (CNF.eval_eq_true_iff y₀ _).mpr fun c hc => ?_
          obtain ⟨⟨c₀, hc₀⟩, _, hc_mem⟩ := List.mem_flatMap.mp hc
          have hidx_lt : (φ₁ ++ φ₂).attach.idxOf ⟨c₀, hc₀⟩ < S₀.length := by
            simp only [S₀, List.length_map]
            exact List.idxOf_lt_length_iff.mpr (List.mem_attach _ _)
          have hget : S₀.getD ((φ₁ ++ φ₂).attach.idxOf ⟨c₀, hc₀⟩) [] =
              List.ofFn (hchoose c₀ hc₀).choose := by
            rw [List.getD_eq_getElem _ _ hidx_lt]
            simp only [S₀, List.getElem_map]
            rw [List.getElem_idxOf (List.idxOf_lt_length_iff.mpr (List.mem_attach _ _))]
          have hhy := hy₀ _ hidx_lt
          rw [hget] at hhy
          exact (CNF.eval_eq_true_iff y₀ _).mp ((hψx_eq _ y₀).mp hhy) c hc_mem
        have hsub₁ : ∀ c ∈ φ₁, c ∈ φ₁₂ := fun c hc =>
          List.mem_flatMap.mpr ⟨⟨c, List.mem_append_left _ hc⟩, List.mem_attach _ _,
            (hchoose c (List.mem_append_left _ hc)).choose_spec⟩
        have hsub₂ : ∀ c ∈ φ₂, c ∈ φ₁₂ := fun c hc =>
          List.mem_flatMap.mpr ⟨⟨c, List.mem_append_right _ hc⟩, List.mem_attach _ _,
            (hchoose c (List.mem_append_right _ hc)).choose_spec⟩
        exact CNF.not_satisfiable_of_reach
          (Relation.ReflTransGen.mono (fun _ _ (h : φ₁.Implies _ _) => h.mono hsub₁) _ _ hφ₁r)
          (Relation.ReflTransGen.mono (fun _ _ (h : φ₂.Implies _ _) => h.mono hsub₂) _ _ hφ₂r)
          ⟨y₀, hφ₁₂_sat⟩
    obtain ⟨S₀, hS₀len, hS₀w, hS₀unsat⟩ := hexS0
    let pad := List.replicate (4 * e₀ + 1 - S₀.length) (List.replicate u₀ false)
    refine ⟨S₀ ++ pad, by simp only [pad, List.length_append, List.length_replicate]; omega,
      fun w hw => (List.mem_append.mp hw).elim (hS₀w w) fun hr => by
        obtain rfl := List.eq_of_mem_replicate hr; simp [u₀],
      fun hsat => ?_⟩
    rw [evalEQ_expandEQ_iff d Φ hWF] at hsat hS₀unsat
    obtain ⟨y₀, hy₀⟩ := hsat
    refine hS₀unsat ⟨y₀, fun idx hidx => ?_⟩
    have h := hy₀ idx (by simp only [List.length_append]; omega)
    have hget : (S₀ ++ pad).getD idx [] = S₀.getD idx [] := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hidx]
    rwa [hget] at h
  · rintro ⟨S, -, -, hSunsat⟩ ⟨y₀, hy₀⟩
    apply hSunsat
    rw [evalEQ_expandEQ_iff d Φ hWF]
    exact ⟨y₀, fun idx _ => hy₀ (fun i => (S.getD idx []).getD i false)⟩

/-! ### Polynomial-time verification and the Flögel–Karpinski–Kleine Büning theorem -/

/-- Split a bit vector `w` into `count` consecutive slices of length `len`. -/
def splitChunks (len count : ℕ) (w : List Bool) : List (List Bool) :=
  (List.range count).map fun i => (w.drop (i * len)).take len

theorem length_splitChunks (len count : ℕ) (w : List Bool) :
    (splitChunks len count w).length = count := by
  simp [splitChunks]

theorem mem_splitChunks_length {len count : ℕ} {w : List Bool} (hw : w.length = count * len)
    {x : List Bool} (hx : x ∈ splitChunks len count w) : x.length = len := by
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
  have hi' := List.mem_range.mp hi
  simp only [List.length_take, List.length_drop, hw]
  have : (i + 1) * len ≤ count * len := Nat.mul_le_mul_right len hi'
  rw [Nat.add_mul, Nat.one_mul] at this
  omega

private theorem map_length_eq_replicate {len count : ℕ} {S : List (List Bool)}
    (hS : S.length = count) (hlen : ∀ x ∈ S, x.length = len) :
    S.map List.length = List.replicate count len :=
  List.ext_getElem (by simp [hS]) fun j hj _ => by
    have hj' : j < S.length := by simpa using hj
    simp [hlen S[j] (List.getElem_mem hj')]

theorem splitChunks_flatten {len count : ℕ} {S : List (List Bool)}
    (hS : S.length = count) (hlen : ∀ x ∈ S, x.length = len) :
    splitChunks len count S.flatten = S := by
  refine List.ext_getElem (by simp [length_splitChunks, hS]) fun i hi₁ hi₂ => ?_
  have hi : i < count := by simpa [length_splitChunks] using hi₁
  have hpref : (S.take i).flatten.length = i * len := by
    rw [List.length_flatten, List.map_take, map_length_eq_replicate hS hlen, List.take_replicate,
      List.sum_replicate, smul_eq_mul, min_eq_left (Nat.le_of_lt hi)]
  have hsplit : S.flatten = (S.take i).flatten ++ S[i] ++ (S.drop (i + 1)).flatten := by
    conv_lhs => rw [← List.take_append_drop i S]
    rw [List.flatten_append, List.drop_eq_getElem_cons hi₂, List.flatten_cons, List.append_assoc]
  simp only [splitChunks, List.getElem_map, List.getElem_range]
  rw [hsplit, List.append_assoc, List.drop_left' hpref,
    List.take_left' (hlen S[i] (List.getElem_mem hi₂))]

private theorem length_flatten_of_forall {len count : ℕ} {S : List (List Bool)}
    (hS : S.length = count) (hlen : ∀ x ∈ S, x.length = len) :
    S.flatten.length = count * len := by
  rw [List.length_flatten, map_length_eq_replicate hS hlen, List.sum_replicate, smul_eq_mul]

section PolyTime

open ComputableInPolyTime

private theorem computableInPolyTime_splitChunks {γ : Type} {encIn : γ ↪ List Bool}
    {len count : γ → ℕ} {w : γ → List Bool}
    (hlen : ComputableInPolyTime len encIn encUnary)
    (hcount : ComputableInPolyTime count encIn encUnary)
    (hw : ComputableInPolyTime w encIn encBits) :
    ComputableInPolyTime (fun x => splitChunks (len x) (count x) (w x)) encIn (encList encBits)
      := by
  unfold splitChunks
  have h1 := ComputableInPolyTime.fst encIn encUnary
  have h2 := ComputableInPolyTime.snd encIn encUnary
  refine ComputableInPolyTime.mapWithInput (range.comp hcount) ?_
  exact bitsTakeWithInput (bitsDropWithInput (hw.comp h1) (unary_mul' h2 (hlen.comp h1)))
    (hlen.comp h1)

private theorem computableInPolyTime_substU0Vec {γ : Type} {encIn : γ ↪ List Bool}
    {x : γ → List Bool} {cs : γ → List QEClause}
    (hx : ComputableInPolyTime x encIn encBits)
    (hcs : ComputableInPolyTime cs encIn (encList encQEClause)) :
    ComputableInPolyTime (fun a => substU0Vec (x a) (cs a)) encIn (encList encQEClause) := by
  unfold substU0Vec substU0
  have hrewrite : ∀ (v : List Bool) (l : List QEClause),
      l.filterMap (fun c =>
        if c.1.any (fun l => l.1.1 == 0 && (v.getD l.1.2 false == l.2)) then none
        else some (c.1.filterMap (fun l =>
          if l.1.1 == 0 then none else some ((l.1.1 - 1, l.1.2), l.2)), c.2)) =
      (l.filter fun c => !(c.1.any fun l => l.1.1 == 0 && (v.getD l.1.2 false == l.2))).map
        fun c => ((c.1.filter fun l => !(l.1.1 == 0)).map
          fun l => ((l.1.1 - 1, l.1.2), l.2), c.2) := by
    intro v l
    induction l with
    | nil => rfl
    | cons c t ih =>
      simp only [List.filterMap_cons, List.filter_cons]
      by_cases hc : c.1.any (fun l => l.1.1 == 0 && (v.getD l.1.2 false == l.2)) = true
      · simp only [hc, Bool.false_eq_true, ↓reduceIte, Bool.not_true, ih]
      · simp only [hc, Bool.false_eq_true, ↓reduceIte, Bool.not_false, List.map_cons, ih,
          List.cons.injEq, Prod.mk.injEq, and_true]
        clear ih hc
        induction c.1 with
        | nil => rfl
        | cons l r ihr =>
          simp only [List.filterMap_cons, List.filter_cons]
          by_cases hl : (l.1.1 == 0) = true
          · simp only [hl, Bool.false_eq_true, ↓reduceIte, Bool.not_true, ihr]
          · simp only [hl, Bool.false_eq_true, ↓reduceIte, Bool.not_false, List.map_cons, ihr]
  simp_rw [hrewrite]
  unfold encQEClause
  fun_prop

private theorem computableInPolyTime_expandEQ {γ : Type} {encIn : γ ↪ List Bool}
    {Φ : γ → EQ2CNF} {S : γ → List (List Bool)}
    (hΦ : ComputableInPolyTime Φ encIn encQE2CNF)
    (hS : ComputableInPolyTime S encIn (encList encBits)) :
    ComputableInPolyTime (fun a => expandEQ (Φ a) (S a)) encIn encQE2CNF := by
  let encL := encPair (encPair encUnary encUnary) encBool
  let encH := encPair (encList encUnary) (encList encUnary)
  have hu : ComputableInPolyTime (fun a => (Φ a).1.1) encIn (encList encUnary) :=
    (fst (encList encUnary) (encList encUnary)).comp ((fst encH (encList encQEClause)).comp hΦ)
  have he : ComputableInPolyTime (fun a => (Φ a).1.2) encIn (encList encUnary) :=
    (snd (encList encUnary) (encList encUnary)).comp ((fst encH (encList encQEClause)).comp hΦ)
  have hc : ComputableInPolyTime (fun a => (Φ a).2) encIn (encList encQEClause) :=
    (snd encH (encList encQEClause)).comp hΦ
  have hExpandLit : ComputableInPolyTime
      (fun p : (List ℕ × ℕ) × Literal (ℕ × ℕ) => expandELit p.1.1 p.1.2 p.2)
      (encPair (encPair (encList encUnary) encUnary) encL) encL := by
    unfold expandELit; fun_prop
  have hExpandClause : ComputableInPolyTime
      (fun p : (List ℕ × ℕ) × QEClause => expandClause p.1.1 p.1.2 p.2)
      (encPair (encPair (encList encUnary) encUnary) encQEClause) encQEClause :=
    ((fst (encList encL) (encList encL)).comp
      (snd (encPair (encList encUnary) encUnary) encQEClause)).prod
      (mapWith hExpandLit (fst (encPair (encList encUnary) encUnary) encQEClause)
        ((snd (encList encL) (encList encL)).comp
          (snd (encPair (encList encUnary) encUnary) encQEClause)))
  have hstep : ComputableInPolyTime
      (fun p : γ × ℕ => (substU0Vec ((S p.1).getD p.2 []) (Φ p.1).2).map
        (expandClause (Φ p.1).1.2 p.2))
      (encPair encIn encUnary) (encList encQEClause) :=
    mapWith hExpandClause ((he.comp (fst encIn encUnary)).prod (snd encIn encUnary))
      (computableInPolyTime_substU0Vec
        (listGetDWithInput (hS.comp (fst encIn encUnary)) (snd encIn encUnary) [])
        (hc.comp (fst encIn encUnary)))
  have hlenS : ComputableInPolyTime (fun a => (S a).length) encIn encUnary :=
    (ComputableInPolyTime.length_list encBits).comp hS
  have he' := cons' (unary_add' (listGetDWithInput he (const 0) 0)
      (unary_mul' hlenS (listGetDWithInput he (const 1) 0)))
    (mapWith unary_mul hlenS (listDropWithInput he (const 2)))
  exact ((listDropWithInput hu (const 1)).prod he').prod
    (flatMapWithInput (range.comp hlenS) hstep)

private theorem computableInPolyTime_checkWF_EQ (d : ℕ) :
    ComputableInPolyTime (EQ2CNF.checkWF d) encQE2CNF encBool := by
  unfold EQ2CNF.checkWF encQE2CNF encQEClause; fun_prop

private theorem computableInPolyTime_checkWF_QE (k : ℕ) :
    ComputableInPolyTime (QE2CNF.checkWF k) encQE2CNF encBool := by
  unfold QE2CNF.checkWF encQE2CNF encQEClause; fun_prop

end PolyTime

private theorem guard_mem_SigmaP_one {α : Type} {enc : α ↪ List Bool}
    {P : α → Prop} {chk : α → Bool} {B : Set (α × List Bool)}
    (hchk : ComputableInPolyTime chk enc encBool) (hiff : ∀ a, chk a = true ↔ P a)
    (hB : B ∈ SigmaP 1 (encPair enc encBits)) :
    {p : α × List Bool | P p.1 ∧ p ∈ B} ∈ SigmaP 1 (encPair enc encBits) := by
  obtain ⟨ps, V, hps, hV, hV_iff⟩ := hB
  refine ⟨ps, fun q => chk q.1.1 && V q, hps,
    ComputableInPolyTime.bool_and'
      (hchk.comp ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))) hV,
    fun p => ?_⟩
  simp only [Set.mem_ofPred_eq, Bool.and_eq_true, hiff]
  by_cases hp : P p.1
  · simp only [hp, true_and]; exact hV_iff p
  · simp only [hp, false_and, false_iff]
    obtain ⟨r, rfl⟩ := List.length_eq_one_iff.mp hps
    simp [alternation_singleton_true]

open ComputableInPolyTime in
/-- **Existential-first `EQ-2CNF` unsatisfiability is in `NP`** for every fixed alternation depth
`d`. -/
theorem eq2cnfUnsat_mem_NP (d : ℕ) : eq2cnfUnsat d ∈ NP encQE2CNF := by
  induction d with
  | zero =>
    have hdec : eq2cnfUnsat 0 ∈ P encQE2CNF := by
      refine ⟨fun Φ => EQ2CNF.checkWF 0 Φ && !TwoSAT.solve (toCNF Φ.2), ?_, fun Φ => ?_⟩
      · have htoCNF : ComputableInPolyTime (fun Φ : EQ2CNF => toCNF Φ.2) encQE2CNF encCNF := by
          have hc : ComputableInPolyTime (fun Φ : EQ2CNF => Φ.2) encQE2CNF (encList encQEClause) :=
            snd _ _
          have hlit : ComputableInPolyTime (fun l : Literal (ℕ × ℕ) => (l.1.2, l.2))
              (encPair (encPair encUnary encUnary) encBool) (encPair encNat encBool) :=
            (ComputableInPolyTime.unary_to_binary.comp
              ((snd encUnary encUnary).comp (fst (encPair encUnary encUnary) encBool))).prod
              (snd _ _)
          exact (ComputableInPolyTime.map ((ComputableInPolyTime.map hlit).comp (snd _ _))).comp hc
        exact ComputableInPolyTime.bool_and' (computableInPolyTime_checkWF_EQ 0)
          (ComputableInPolyTime.bool_not.comp (TwoSAT.computableInPolyTime_solve.comp htoCNF))
      · simp only [eq2cnfUnsat, Set.mem_ofPred_eq, Bool.and_eq_true, EQ2CNF.checkWF_eq_true_iff,
          Bool.not_eq_true', evalEQ_zero_iff_satisfiable]
        refine and_congr_right fun hWF => ?_
        have hw : ∀ c ∈ toCNF Φ.2, c.length ≤ 2 := fun c hc => by
          obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc; simpa using (hWF.2.2 c₀ hc₀).1
        rw [← Bool.not_eq_true, TwoSAT.solve_eq_true_iff]
        tauto
    exact P_subset_NP hdec
  | succ d ih =>
    rw [← SigmaP_one] at ih ⊢
    let g : EQ2CNF × List Bool → EQ2CNF := fun p =>
      expandEQ p.1 (splitChunks (p.1.1.1.getD 0 0) (4 * p.1.1.2.getD 0 0 + 1) p.2)
    have hg : ComputableInPolyTime g (encPair encQE2CNF encBits) encQE2CNF :=
      computableInPolyTime_expandEQ (fst _ _) (computableInPolyTime_splitChunks
        (listGetDWithInput ((fst _ _).comp ((fst _ _).comp (fst _ _))) (const 0) 0)
        (unary_add' (unary_mul' (const 4)
          (listGetDWithInput ((snd _ _).comp ((fst _ _).comp (fst _ _))) (const 0) 0)) (const 1))
        (snd _ _))
    have hpre : {p : EQ2CNF × List Bool | g p ∈ eq2cnfUnsat d} ∈
        SigmaP 1 (encPair encQE2CNF encBits) :=
      PolyTimeReducible.mem_SigmaP ⟨g, hg, fun _ => Iff.rfl⟩ ih
    have hC := guard_mem_SigmaP_one (computableInPolyTime_checkWF_EQ (d + 1))
      (EQ2CNF.checkWF_eq_true_iff (d + 1)) hpre
    have hN : ComputableInPolyTime
        (fun Φ : EQ2CNF => (4 * Φ.1.2.getD 0 0 + 1) * Φ.1.1.getD 0 0) encQE2CNF encUnary := by
      unfold encQE2CNF; fun_prop
    have hex := mem_SigmaP_of_exists_length (hk := le_rfl) hN hC
    convert hex using 1
    ext Φ
    simp only [eq2cnfUnsat, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hWF, hnot⟩
      obtain ⟨S, hSlen, hSw, hSunsat⟩ := (not_evalEQ_succ_iff d Φ hWF).mp hnot
      refine ⟨S.flatten, length_flatten_of_forall hSlen hSw, hWF, wellFormed_expandEQ hWF _, ?_⟩
      simpa only [g, splitChunks_flatten hSlen hSw] using hSunsat
    · rintro ⟨w, hw, hWF, _, hgunsat⟩
      exact ⟨hWF, (not_evalEQ_succ_iff d Φ hWF).mpr
        ⟨splitChunks (Φ.1.1.getD 0 0) (4 * Φ.1.2.getD 0 0 + 1) w,
          length_splitChunks _ _ _, fun x hx => mem_splitChunks_length hw hx, hgunsat⟩⟩

open ComputableInPolyTime in
/-- **Flögel–Karpinski–Kleine Büning theorem (1991)**: for every fixed alternation count `k`,
the evaluation problem for well-formed `QE-2CNF` formulas with `k` universal–existential blocks
belongs to `coNP`. -/
theorem qe2cnf_mem_coNP (k : ℕ) : qe2cnfTrue k ∈ coNP encQE2CNF := by
  have hunsat : {Φ : QE2CNF | QE2CNF.WellFormed k Φ ∧ ¬ EvalQE k Φ.2} ∈ NP encQE2CNF := by
    cases k with
    | zero =>
      refine P_subset_NP ⟨fun Φ => QE2CNF.checkWF 0 Φ && !Φ.2.isEmpty, ?_, fun Φ => ?_⟩
      · have hne : ComputableInPolyTime (fun Φ : QE2CNF => Φ.2.isEmpty) encQE2CNF encBool := by
          unfold encQE2CNF; fun_prop
        exact ComputableInPolyTime.bool_and' (computableInPolyTime_checkWF_QE 0)
          (ComputableInPolyTime.bool_not.comp hne)
      · simp [EvalQE, QE2CNF.checkWF_eq_true_iff]
    | succ k =>
      rw [← SigmaP_one]
      let g : QE2CNF × List Bool → EQ2CNF := fun p =>
        ((p.1.1.1.drop 1, p.1.1.2), substU0Vec p.2 p.1.2)
      have hg : ComputableInPolyTime g (encPair encQE2CNF encBits) encQE2CNF :=
        (((listDropWithInput ((fst _ _).comp ((fst _ _).comp (fst _ _))) (const 1)).prod
          ((snd _ _).comp ((fst _ _).comp (fst _ _)))).prod
          (computableInPolyTime_substU0Vec (snd _ _) ((snd _ _).comp (fst _ _))))
      have hpre : {p : QE2CNF × List Bool | g p ∈ eq2cnfUnsat k} ∈
          SigmaP 1 (encPair encQE2CNF encBits) :=
        PolyTimeReducible.mem_SigmaP ⟨g, hg, fun _ => Iff.rfl⟩ (SigmaP_one ▸ eq2cnfUnsat_mem_NP k)
      have hC := guard_mem_SigmaP_one (computableInPolyTime_checkWF_QE (k + 1))
        (QE2CNF.checkWF_eq_true_iff (k + 1)) hpre
      have hN : ComputableInPolyTime (fun Φ : QE2CNF => Φ.1.1.getD 0 0) encQE2CNF encUnary := by
        unfold encQE2CNF; fun_prop
      have hex := mem_SigmaP_of_exists_length (hk := le_rfl) hN hC
      convert hex using 1
      ext Φ
      simp only [Set.mem_ofPred_eq, EvalQE, not_forall]
      constructor
      · rintro ⟨hWF, x, hnot⟩
        let u₀ := Φ.1.1.getD 0 0
        let xVec : List Bool := (List.range u₀).map x
        have hwf_g : EQ2CNF.WellFormed k (g (Φ, xVec)) := by
          refine ⟨by simp [g, hWF.1], by simp [g, hWF.2.1], fun c hc => ?_⟩
          dsimp only [g, substU0Vec] at hc
          obtain ⟨c₀, hc₀, hce⟩ := mem_substU0_eBounds hc
          have hco := hWF.2.2 c₀ hc₀
          refine ⟨hce ▸ hco.1, fun l hl => ?_, hce ▸ hco.2.2⟩
          obtain ⟨c₁, hc₁, l₀, hl₀, hl0, rfl⟩ := mem_substU0_uBounds hc hl
          have hdrop : (Φ.1.1.drop 1).getD (l₀.1.1 - 1) 0 = Φ.1.1.getD l₀.1.1 0 := by
            rw [getD_drop_eq]; congr 1; omega
          have hb := (hWF.2.2 c₁ hc₁).2.1 l₀ hl₀
          dsimp only; exact ⟨by omega, by rw [hdrop]; exact hb.2⟩
        have hag : substU0 x Φ.2 = substU0Vec xVec Φ.2 :=
          substU0_congr fun c hc l hl hl0 => by
            have hlt : l.1.2 < u₀ := by simpa [u₀, hl0] using ((hWF.2.2 c hc).2.1 l hl).2
            rw [List.getD_eq_getElem _ _ (by simp [xVec, hlt]), List.getElem_map,
              List.getElem_range]
        exact ⟨xVec, by simp [xVec, u₀], hWF, hwf_g, by dsimp only [g]; rwa [← hag]⟩
      · rintro ⟨w, _, hWF, _, hnot⟩; exact ⟨hWF, fun i => w.getD i false, hnot⟩
  have hcompl_mem : {Φ : QE2CNF | QE2CNF.WellFormed k Φ ∧ ¬ EvalQE k Φ.2}ᶜ ∈ coNP encQE2CNF :=
    mem_coNP.mpr (by simpa using hunsat)
  have hwf_coNP : {Φ : QE2CNF | QE2CNF.WellFormed k Φ} ∈ coNP encQE2CNF :=
    P_subset_coNP ⟨QE2CNF.checkWF k, computableInPolyTime_checkWF_QE k,
      fun Φ => (QE2CNF.checkWF_eq_true_iff k Φ).symm⟩
  rw [← PiP_one_eq_coNP] at hcompl_mem hwf_coNP ⊢
  convert inter_mem_PiP hwf_coNP hcompl_mem using 1
  ext Φ; simp only [qe2cnfTrue, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_ofPred_eq]; tauto

/-! ### Non-vacuity witness -/

private example : (([1], [1]), [([((0, 0), false)], [((0, 0), true)]),
    ([((0, 0), true)], [((0, 0), false)])]) ∈ qe2cnfTrue 1 := by
  refine ⟨⟨rfl, rfl, fun c hc => by rcases List.mem_cons.mp hc with rfl | hc' <;> simp_all⟩,
    fun x => ⟨x, fun c hc => ?_⟩⟩
  obtain ⟨c₀, hc₀, hsub, rfl⟩ := (mem_substU0_iff x _ c).mp hc
  rcases List.mem_cons.mp hc₀ with rfl | hc₁
  · cases hx : x 0 <;> simp_all
  · rw [List.mem_singleton] at hc₁; subst hc₁; cases hx : x 0 <;> simp_all

end PaperLib.Computability.Complexity
