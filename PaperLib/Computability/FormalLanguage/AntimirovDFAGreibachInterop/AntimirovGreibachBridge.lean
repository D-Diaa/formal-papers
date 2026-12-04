/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Computability.Automata.AntimirovChart
public import PaperLib.Computability.Automata.AutomaticStructure
public import PaperLib.Computability.ContextFree.GreibachNormalForm
public import PaperLib.Computability.Quantum.DFAOneWayApproxRankInterop.HankelRankBridge

import PaperLib.Computability.CommunicationComplexity.ApproximateRank
import PaperLib.Computability.ContextFree.Basic
import Mathlib.Computability.ContextFreeGrammar
import Mathlib.Computability.Language
import Mathlib.Computability.RegularExpressions
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Count
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.OfFn
import Mathlib.Logic.Equiv.Basic
import Mathlib.Logic.Relation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Antimirov Partial Derivatives, Finite Automata, and Right-Linear Greibach Normal Form

This module unifies Antimirov regular-expression partial-derivative systems (`AntimirovChart`),
finite deterministic automata (`FinDFA`, `FinDFA.ofEquiv`, `FinDFA.boolFunEquivFin`), and
right-linear Greibach normal form grammars (`IsGreibachNormalForm`, `IsGreibachTwoNormalForm`)
under standard Lean axioms:

1. **Antimirov star height, finite sums, and partial-derivative semantics**: exact formulas for
   `PaperLib.RegularExpression.starHeight` over `PaperLib.RegularExpression.sumList` and
   `PaperLib.RegularExpression.sumExpr` (`antimirov_starHeight_sumExpr_max_simp`), monotonicity
   of star height under `PaperLib.RegularExpression.ExprStep` and
   `PaperLib.RegularExpression.pderivBound`, and the Antimirov language characterization linking
   `RegularExpression.matches'` to `PaperLib.RegularExpression.ExprTerminates` and
   `PaperLib.RegularExpression.ExprStep`.
2. **Exact `|w|`-step derivation lengths in Greibach normal form**: step-indexed derivations
   `DerivesN`, terminal-count invariance, and `greibachNormalForm_wordLen_derivBound` proving that
   every Greibach-normal-form derivation of a word `w` has length exactly `w.length`, with a
   concrete witness on `ContextFreeGrammar.sampleGNFGrammar`.
3. **Explicit translation from `ε`-free `FinDFA` and `FinDFA.ofEquiv` to right-linear Greibach
   2-normal form**: `IsRightLinearGNF`, `finDFAToRightLinearGrammar`, exact language equality, and
   `finDFA_toRightLinear_isGreibachNormal`.
4. **Antimirov partial-derivative right-linear GNF grammar and powerset `FinDFA` determinization**:
   `antimirovToRightLinearGrammar`, `antimirovDeterminizeDFA`, and the resulting Hankel
   communication-matrix rank bound via `finDFA_communicationMatrix_rankBound`.
5. **Cross-stack parity witness**: `parityRegex`, `parityDFA_hankel_rank_eq_two`,
   `parityDFA_toRightLinear_derivesN_three`, and `parityRegex_antimirov_toRightLinear_bridge`,
   unifying `parityDFA`, `parityHankelMatrix` (rank and approximate rank `2`), right-linear
   Greibach normal form with exact `|w|`-step derivations, and an explicit Antimirov regular
   expression, together with a strict separation witness showing `sampleGNFGrammar` is in Greibach
   2-normal form without being right-linear.

## Main definitions

- `PaperLib.Computability.AntimirovGreibachRankInterop.DerivesN`: exact `n`-step derivation
  relation in a context-free grammar.
- `PaperLib.Computability.AntimirovGreibachRankInterop.terminalCount`: number of terminal symbols
  occurring in a sentential form.
- `PaperLib.Computability.AntimirovGreibachRankInterop.IsRightLinearGNF`: predicate selecting
  right-linear Greibach normal form grammars (`A → a` or `A → a B`).
- `PaperLib.Computability.AntimirovGreibachRankInterop.finDFAToRightLinearGrammar`: explicit
  right-linear Greibach 2-normal form grammar constructed from a `FinDFA`.
- `PaperLib.Computability.AntimirovGreibachRankInterop.antimirovToRightLinearGrammar`: direct
  right-linear Greibach 2-normal form grammar built from the Antimirov partial-derivative closure.
- `PaperLib.Computability.AntimirovGreibachRankInterop.antimirovDeterminizeDFA`: powerset
  determinization of the Antimirov partial-derivative system as a `FinDFA`.
- `PaperLib.Computability.AntimirovGreibachRankInterop.parityRegex`: explicit regular expression
  over `Bool` recognizing words with an odd number of `true` entries.

## Main results

- `PaperLib.Computability.AntimirovGreibachRankInterop.starHeight_le_of_exprStep`,
  `PaperLib.Computability.AntimirovGreibachRankInterop.starHeight_le_of_mem_pderivBound`:
  star-height monotonicity under Antimirov partial-derivative steps and `pderivBound`.
- `PaperLib.Computability.AntimirovGreibachRankInterop.nil_mem_matches'_iff_exprTerminates`,
  `PaperLib.Computability.AntimirovGreibachRankInterop.cons_mem_matches'_iff_exists_exprStep`:
  Antimirov's partial-derivative language characterization.
- `PaperLib.Computability.AntimirovGreibachRankInterop.greibachNormalForm_wordLen_derivBound`,
  `PaperLib.Computability.AntimirovGreibachRankInterop.greibachNormalForm_language_derivBound`:
  exact `|w|`-step derivation-length theorem in Greibach normal form grammars.
- `PaperLib.Computability.AntimirovGreibachRankInterop.IsRightLinearGNF.isGreibachTwoNormalForm`,
  `PaperLib.Computability.AntimirovGreibachRankInterop.IsRightLinearGNF.isGreibachNormalForm`:
  inclusion of right-linear Greibach grammars in Greibach 2-normal and Greibach normal forms.
- `PaperLib.Computability.AntimirovGreibachRankInterop.finDFA_toRightLinear_isGreibachNormal`,
  `finDFA_ofEquiv_toRightLinear_isGreibachNormal`,
  `PaperLib.Computability.AntimirovGreibachRankInterop.finDFA_comap_toRightLinear_language`:
  language-preserving translation from `ε`-free `FinDFA`s to right-linear Greibach 2-normal form.
- `PaperLib.Computability.AntimirovGreibachRankInterop.antimirov_toRightLinear_isGreibachNormal`,
  `PaperLib.Computability.AntimirovGreibachRankInterop.antimirovDeterminizeDFA_accepts`,
  `PaperLib.Computability.AntimirovGreibachRankInterop.antimirov_hankelMatrix_rankBound`:
  Antimirov right-linear GNF translation, powerset determinization, and Hankel matrix rank bound.
- `PaperLib.Computability.AntimirovGreibachRankInterop.parityRegex_matches'_eq_parityDFA_accepts`,
  `PaperLib.Computability.AntimirovGreibachRankInterop.parityDFA_hankel_rank_eq_two`,
  `PaperLib.Computability.AntimirovGreibachRankInterop.parityDFA_toRightLinear_derivesN_three`,
  `PaperLib.Computability.AntimirovGreibachRankInterop.parityRegex_antimirov_toRightLinear_bridge`:
  cross-stack equivalence between `parityRegex`, `parityDFA`, Hankel rank `2`, and Greibach forms.

## References

* J. E. Hopcroft and J. D. Ullman, *Introduction to Automata Theory, Languages, and Computation*
  (1979), Addison-Wesley, Reading, MA, ISBN 0-201-02988-X.
* S. Eilenberg, *Automata, Languages, and Machines, Vol. A* (1974), Academic Press, New York,
  ISBN 0-12-234001-9.
* D. Kozen, *A Completeness Theorem for Kleene Algebras and the Algebra of Regular Events* (1994),
  Information and Computation 110(2), 366–390, doi:10.1006/inco.1994.1037.

## Source correspondence

Corresponds to `AntimirovGreibachBridge.tex`, `\label{anti-gnf:sec:main}`.
-/

public section
namespace PaperLib.Computability.AntimirovGreibachRankInterop
noncomputable section
open scoped _root_.Computability
open _root_.Computability.AntimirovGreibachRankInterop (langHankelMatrix
  finDFAHankelMatrix_eq_langHankelMatrix finDFA_communicationMatrix_rankBound
  parityDFA parityHankelMatrix evalBool_parityDFA_iff_odd_count
  nil_notMem_parityDFA parityDFA_stateCount parityHankelMatrix_rank_eq_two
  parityHankelMatrix_approxRank_eq_two)

/-! ### Section 1: Antimirov Star Height, Finite Sums, and Partial-Derivative Semantics -/

private theorem starHeight_foldl_add {α : Type*} (acc : RegularExpression α)
    (l : List (RegularExpression α)) :
    PaperLib.RegularExpression.starHeight (l.foldl (· + ·) acc) =
      l.foldl (fun m e ↦ max m (PaperLib.RegularExpression.starHeight e))
        (PaperLib.RegularExpression.starHeight acc) := by
  induction l generalizing acc with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldl_cons]
    rw [ih (acc + x), PaperLib.RegularExpression.starHeight_add]

private theorem foldl_max_eq_max_foldr {α : Type*} (init : ℕ) (l : List (RegularExpression α)) :
    l.foldl (fun m e ↦ max m (PaperLib.RegularExpression.starHeight e)) init =
      max init (l.foldr (fun e acc ↦ max (PaperLib.RegularExpression.starHeight e) acc) 0) := by
  induction l generalizing init with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.foldr_cons]
    rw [ih (max init (PaperLib.RegularExpression.starHeight x)), max_assoc]

/-- Star height of `PaperLib.RegularExpression.sumList l` equals the right fold of `max` over
entries. -/
theorem starHeight_sumList_eq_foldr {α : Type*} (l : List (RegularExpression α)) :
    PaperLib.RegularExpression.starHeight (PaperLib.RegularExpression.sumList l) =
      l.foldr (fun e acc ↦ max (PaperLib.RegularExpression.starHeight e) acc) 0 := by
  cases l with
  | nil => rfl
  | cons x xs =>
    change PaperLib.RegularExpression.starHeight (xs.foldl (· + ·) x) =
      max (PaperLib.RegularExpression.starHeight x)
        (xs.foldr (fun e acc ↦ max (PaperLib.RegularExpression.starHeight e) acc) 0)
    rw [starHeight_foldl_add, foldl_max_eq_max_foldr]

/-- `starHeight (sumList l) ≤ k` holds iff every element of `l` has star height at most `k`. -/
theorem starHeight_sumList_le_iff {α : Type*} (l : List (RegularExpression α)) (k : ℕ) :
    PaperLib.RegularExpression.starHeight (PaperLib.RegularExpression.sumList l) ≤ k ↔
      ∀ e ∈ l, PaperLib.RegularExpression.starHeight e ≤ k := by
  rw [starHeight_sumList_eq_foldr]
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldr_cons, max_le_iff, List.mem_cons, forall_eq_or_imp, ih]

/-- Every member of `l` has star height at most `starHeight (sumList l)`. -/
theorem starHeight_le_sumList_of_mem {α : Type*} {e : RegularExpression α}
    {l : List (RegularExpression α)} (h : e ∈ l) :
    PaperLib.RegularExpression.starHeight e ≤
      PaperLib.RegularExpression.starHeight (PaperLib.RegularExpression.sumList l) :=
  (starHeight_sumList_le_iff l _).mp le_rfl e h

/-- Star height of an `n`-ary Antimirov sum `PaperLib.RegularExpression.sumExpr n f` equals the
supremum of the component star heights over `Fin n`. -/
@[simp] theorem antimirov_starHeight_sumExpr_max_simp {α : Type*} (n : ℕ)
    (f : Fin n → RegularExpression α) :
    PaperLib.RegularExpression.starHeight (PaperLib.RegularExpression.sumExpr n f) =
      Finset.univ.sup (fun i : Fin n ↦ PaperLib.RegularExpression.starHeight (f i)) := by
  apply le_antisymm
  · rw [PaperLib.RegularExpression.sumExpr_eq_sumList, starHeight_sumList_le_iff]
    intro e he
    rw [List.mem_ofFn] at he
    rcases he with ⟨i, rfl⟩
    exact Finset.le_sup
      (f := fun j : Fin n ↦ PaperLib.RegularExpression.starHeight (f j)) (Finset.mem_univ i)
  · rw [Finset.sup_le_iff]
    intro i _
    rw [PaperLib.RegularExpression.sumExpr_eq_sumList]
    exact starHeight_le_sumList_of_mem (List.mem_ofFn.mpr ⟨i, rfl⟩)

/-- `starHeight (sumExpr n f) ≤ k` iff every component has star height `≤ k`. -/
theorem starHeight_sumExpr_le_iff {α : Type*} (n : ℕ) (f : Fin n → RegularExpression α) (k : ℕ) :
    PaperLib.RegularExpression.starHeight (PaperLib.RegularExpression.sumExpr n f) ≤ k ↔
      ∀ i : Fin n, PaperLib.RegularExpression.starHeight (f i) ≤ k := by
  rw [antimirov_starHeight_sumExpr_max_simp, Finset.sup_le_iff]
  simp

/-- Each summand `f i` has star height at most `starHeight (sumExpr n f)`. -/
theorem starHeight_le_sumExpr {α : Type*} (n : ℕ) (f : Fin n → RegularExpression α) (i : Fin n) :
    PaperLib.RegularExpression.starHeight (f i) ≤
      PaperLib.RegularExpression.starHeight (PaperLib.RegularExpression.sumExpr n f) :=
  (starHeight_sumExpr_le_iff n f _).mp le_rfl i

/-- Antimirov partial-derivative steps never increase syntactic star height. -/
theorem starHeight_le_of_exprStep {α : Type*} {e e' : RegularExpression α} {a : α}
    (h : PaperLib.RegularExpression.ExprStep e a e') :
    PaperLib.RegularExpression.starHeight e' ≤ PaperLib.RegularExpression.starHeight e := by
  induction h with
  | char _ => simp
  | plus_left _ ih => exact ih.trans (le_max_left _ _)
  | plus_right _ ih => exact ih.trans (le_max_right _ _)
  | comp_left _ ih =>
    simp only [PaperLib.RegularExpression.starHeight_mul]
    exact max_le_max_right _ ih
  | comp_right _ _ ih => exact ih.trans (le_max_right _ _)
  | star _ ih =>
    simp only [PaperLib.RegularExpression.starHeight_mul,
      PaperLib.RegularExpression.starHeight_star]
    exact max_le (ih.trans (Nat.le_add_left _ _)) le_rfl

/-- Every expression in the Antimirov partial-derivative bound `pderivBound e` has star height at
most `starHeight e`. -/
theorem starHeight_le_of_mem_pderivBound {α : Type*} {e e' : RegularExpression α}
    (h : e' ∈ PaperLib.RegularExpression.pderivBound e) :
    PaperLib.RegularExpression.starHeight e' ≤ PaperLib.RegularExpression.starHeight e := by
  induction e generalizing e' with
  | zero =>
    change e' ∈ ([] : List (RegularExpression α)) at h
    exact False.elim (List.not_mem_nil h)
  | epsilon =>
    change e' ∈ ([] : List (RegularExpression α)) at h
    exact False.elim (List.not_mem_nil h)
  | char _ =>
    change e' ∈ ([1] : List (RegularExpression α)) at h
    rw [List.mem_singleton] at h
    subst h; simp
  | plus e₁ e₂ ih₁ ih₂ =>
    change e' ∈ PaperLib.RegularExpression.pderivBound e₁ ++
      PaperLib.RegularExpression.pderivBound e₂ at h
    rcases List.mem_append.mp h with h₁ | h₂
    · exact (ih₁ h₁).trans (le_max_left _ _)
    · exact (ih₂ h₂).trans (le_max_right _ _)
  | comp e₁ e₂ ih₁ ih₂ =>
    change e' ∈ (PaperLib.RegularExpression.pderivBound e₁).map (· * e₂) ++
      PaperLib.RegularExpression.pderivBound e₂ at h
    rcases List.mem_append.mp h with h₁ | h₂
    · rcases List.mem_map.mp h₁ with ⟨d, hd, rfl⟩
      simp only [PaperLib.RegularExpression.starHeight_mul]
      exact max_le_max_right _ (ih₁ hd)
    · exact (ih₂ h₂).trans (le_max_right _ _)
  | star e ih =>
    change e' ∈ (PaperLib.RegularExpression.pderivBound e).map (· * e.star) at h
    rcases List.mem_map.mp h with ⟨d, hd, rfl⟩
    simp only [PaperLib.RegularExpression.starHeight_mul,
      PaperLib.RegularExpression.starHeight_star]
    exact max_le ((ih hd).trans (Nat.le_add_left _ _)) le_rfl

private theorem exprTerminates_foldl_add_iff {α : Type*} (acc : RegularExpression α)
    (l : List (RegularExpression α)) :
    PaperLib.RegularExpression.ExprTerminates (l.foldl (· + ·) acc) ↔
      PaperLib.RegularExpression.ExprTerminates acc ∨
        ∃ e ∈ l, PaperLib.RegularExpression.ExprTerminates e := by
  induction l generalizing acc with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.mem_cons]
    rw [ih (acc + x), PaperLib.RegularExpression.exprTerminates_add_iff]
    constructor
    · rintro ((hacc | hx) | ⟨e, he, hte⟩)
      · exact Or.inl hacc
      · exact Or.inr ⟨x, Or.inl rfl, hx⟩
      · exact Or.inr ⟨e, Or.inr he, hte⟩
    · rintro (hacc | ⟨e, rfl | he, hte⟩)
      · exact Or.inl (Or.inl hacc)
      · exact Or.inl (Or.inr hte)
      · exact Or.inr ⟨e, he, hte⟩

/-- Immediate termination of `sumList l` holds iff some entry in `l` terminates immediately. -/
theorem exprTerminates_sumList_iff {α : Type*} (l : List (RegularExpression α)) :
    PaperLib.RegularExpression.ExprTerminates (PaperLib.RegularExpression.sumList l) ↔
      ∃ e ∈ l, PaperLib.RegularExpression.ExprTerminates e := by
  cases l with
  | nil => simp
  | cons x xs =>
    change PaperLib.RegularExpression.ExprTerminates (xs.foldl (· + ·) x) ↔ _
    rw [exprTerminates_foldl_add_iff]
    simp

/-- Immediate termination of `sumExpr n f` holds iff some component `f i` terminates immediately. -/
theorem exprTerminates_sumExpr_iff {α : Type*} (n : ℕ) (f : Fin n → RegularExpression α) :
    PaperLib.RegularExpression.ExprTerminates (PaperLib.RegularExpression.sumExpr n f) ↔
      ∃ i : Fin n, PaperLib.RegularExpression.ExprTerminates (f i) := by
  rw [PaperLib.RegularExpression.sumExpr_eq_sumList, exprTerminates_sumList_iff]
  simp [List.mem_ofFn]

private theorem exprStep_foldl_add_iff {α : Type*} (acc : RegularExpression α)
    (l : List (RegularExpression α)) (a : α) (e' : RegularExpression α) :
    PaperLib.RegularExpression.ExprStep (l.foldl (· + ·) acc) a e' ↔
      PaperLib.RegularExpression.ExprStep acc a e' ∨
        ∃ e ∈ l, PaperLib.RegularExpression.ExprStep e a e' := by
  induction l generalizing acc with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.mem_cons]
    rw [ih (acc + x), PaperLib.RegularExpression.exprStep_add_iff]
    constructor
    · rintro ((hacc | hx) | ⟨e, he, hse⟩)
      · exact Or.inl hacc
      · exact Or.inr ⟨x, Or.inl rfl, hx⟩
      · exact Or.inr ⟨e, Or.inr he, hse⟩
    · rintro (hacc | ⟨e, rfl | he, hse⟩)
      · exact Or.inl (Or.inl hacc)
      · exact Or.inl (Or.inr hse)
      · exact Or.inr ⟨e, he, hse⟩

/-- An Antimirov step from `sumList l` exists iff some entry in `l` makes that step. -/
theorem exprStep_sumList_iff {α : Type*} (l : List (RegularExpression α)) (a : α)
    (e' : RegularExpression α) :
    PaperLib.RegularExpression.ExprStep (PaperLib.RegularExpression.sumList l) a e' ↔
      ∃ e ∈ l, PaperLib.RegularExpression.ExprStep e a e' := by
  cases l with
  | nil => simp
  | cons x xs =>
    change PaperLib.RegularExpression.ExprStep (xs.foldl (· + ·) x) a e' ↔ _
    rw [exprStep_foldl_add_iff]
    simp

/-- An Antimirov step from `sumExpr n f` exists iff some component `f i` makes that step. -/
theorem exprStep_sumExpr_iff {α : Type*} (n : ℕ) (f : Fin n → RegularExpression α) (a : α)
    (e' : RegularExpression α) :
    PaperLib.RegularExpression.ExprStep (PaperLib.RegularExpression.sumExpr n f) a e' ↔
      ∃ i : Fin n, PaperLib.RegularExpression.ExprStep (f i) a e' := by
  rw [PaperLib.RegularExpression.sumExpr_eq_sumList, exprStep_sumList_iff]
  simp [List.mem_ofFn]

/-- The empty word belongs to `e.matches'` iff `PaperLib.RegularExpression.ExprTerminates e`. -/
theorem nil_mem_matches'_iff_exprTerminates {α : Type*} (e : RegularExpression α) :
    ([] : List α) ∈ e.matches' ↔ PaperLib.RegularExpression.ExprTerminates e := by
  let _ : DecidableEq α := Classical.decEq α
  rw [← RegularExpression.rmatch_iff_matches',
    PaperLib.RegularExpression.exprTerminates_iff_matchEpsilon]
  rfl

private theorem mem_kstar_of_cons_mul {α : Type*} {L : Language α} {u v : List α}
    (hu : u ∈ L) (hv : v ∈ L∗) : u ++ v ∈ L∗ := by
  rcases Language.mem_kstar.mp hv with ⟨S, rfl, hS⟩
  exact Language.mem_kstar.mpr ⟨u :: S, rfl, fun t ht ↦ by
    rcases List.mem_cons.mp ht with rfl | ht'
    · exact hu
    · exact hS t ht'⟩

/-- Antimirov's fundamental partial-derivative language theorem: a nonempty word `a :: w` belongs
to `e.matches'` iff `e` admits a partial-derivative step `e →_a e'` with `w ∈ e'.matches'`. -/
theorem cons_mem_matches'_iff_exists_exprStep {α : Type*} (e : RegularExpression α) (a : α)
    (w : List α) :
    a :: w ∈ e.matches' ↔
      ∃ e' : RegularExpression α,
        PaperLib.RegularExpression.ExprStep e a e' ∧ w ∈ e'.matches' := by
  induction e generalizing w with
  | zero => simp
  | epsilon => simp [Language.mem_one]
  | char b =>
    simp only [RegularExpression.matches'_char, PaperLib.RegularExpression.exprStep_char_iff]
    constructor
    · intro h
      have h' : a :: w = [b] := h
      rcases List.cons.inj h' with ⟨rfl, rfl⟩
      exact ⟨1, ⟨rfl, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨rfl, rfl⟩, hw⟩
      have hw' : w = [] := hw
      subst hw'
      rfl
  | plus e₁ e₂ ih₁ ih₂ =>
    rw [RegularExpression.plus_def, RegularExpression.matches'_add]
    change a :: w ∈ e₁.matches' ∨ a :: w ∈ e₂.matches' ↔ _
    simp only [ih₁, ih₂, PaperLib.RegularExpression.exprStep_add_iff]
    constructor
    · rintro (⟨e', hs, hm⟩ | ⟨e', hs, hm⟩)
      · exact ⟨e', Or.inl hs, hm⟩
      · exact ⟨e', Or.inr hs, hm⟩
    · rintro ⟨e', hs | hs, hm⟩
      · exact Or.inl ⟨e', hs, hm⟩
      · exact Or.inr ⟨e', hs, hm⟩
  | comp e₁ e₂ ih₁ ih₂ =>
    rw [RegularExpression.comp_def, RegularExpression.matches'_mul, Language.mem_mul]
    simp only [PaperLib.RegularExpression.exprStep_mul_iff]
    constructor
    · rintro ⟨u, hu, v, hv, huv⟩
      cases u with
      | nil =>
        have hterm : PaperLib.RegularExpression.ExprTerminates e₁ :=
          (nil_mem_matches'_iff_exprTerminates e₁).mp hu
        rw [List.nil_append] at huv
        have hv' : a :: w ∈ e₂.matches' := huv ▸ hv
        obtain ⟨e₂', hs₂, hm₂⟩ := (ih₂ w).mp hv'
        exact ⟨e₂', Or.inr ⟨hterm, hs₂⟩, hm₂⟩
      | cons b u' =>
        simp only [List.cons_append, List.cons.injEq] at huv
        rcases huv with ⟨rfl, rfl⟩
        obtain ⟨e₁', hs₁, hm₁⟩ := (ih₁ u').mp hu
        refine ⟨e₁' * e₂, Or.inl ⟨e₁', rfl, hs₁⟩, ?_⟩
        rw [RegularExpression.matches'_mul]
        exact ⟨u', hm₁, v, hv, rfl⟩
    · rintro ⟨e', (⟨e₁', rfl, hs₁⟩ | ⟨hterm, hs₂⟩), hm⟩
      · rw [RegularExpression.matches'_mul] at hm
        rcases hm with ⟨u', hu', v, hv, rfl⟩
        exact ⟨a :: u', (ih₁ u').mpr ⟨e₁', hs₁, hu'⟩, v, hv, rfl⟩
      · exact ⟨[], (nil_mem_matches'_iff_exprTerminates e₁).mpr hterm, a :: w,
          (ih₂ w).mpr ⟨e', hs₂, hm⟩, rfl⟩
  | star e ih =>
    let _ : DecidableEq α := Classical.decEq α
    simp only [PaperLib.RegularExpression.exprStep_star_iff]
    constructor
    · intro hmem
      rw [← RegularExpression.rmatch_iff_matches', RegularExpression.star_rmatch_iff] at hmem
      rcases hmem with ⟨S, hS, hS_all⟩
      cases S with
      | nil => simp at hS
      | cons u S' =>
        have hu_ne : u ≠ [] := (hS_all u (List.mem_cons_self ..)).1
        have hu_m : u ∈ e.matches' :=
          (RegularExpression.rmatch_iff_matches' e u).mp (hS_all u (List.mem_cons_self ..)).2
        cases u with
        | nil => exact absurd rfl hu_ne
        | cons b u' =>
          simp only [List.flatten_cons, List.cons_append, List.cons.injEq] at hS
          rcases hS with ⟨rfl, rfl⟩
          obtain ⟨f, hf_step, hf_mem⟩ := (ih u').mp hu_m
          refine ⟨f * e.star, ⟨f, rfl, hf_step⟩, ?_⟩
          rw [RegularExpression.matches'_mul]
          have hS'_mem : S'.flatten ∈ e.star.matches' :=
            (RegularExpression.rmatch_iff_matches' e.star S'.flatten).mp
              ((RegularExpression.star_rmatch_iff e S'.flatten).mpr
                ⟨S', rfl, fun t ht ↦ hS_all t (List.mem_cons_of_mem _ ht)⟩)
          exact ⟨u', hf_mem, S'.flatten, hS'_mem, rfl⟩
    · rintro ⟨e', ⟨f, rfl, hf_step⟩, hm⟩
      rw [RegularExpression.matches'_mul] at hm
      rcases hm with ⟨u', hu', v, hv, rfl⟩
      rw [RegularExpression.matches'_star] at hv ⊢
      have hau : a :: u' ∈ e.matches' := (ih u').mpr ⟨f, hf_step, hu'⟩
      exact mem_kstar_of_cons_mul hau hv

/-- Language of `sumList l` equals the union of the languages of its elements. -/
theorem mem_matches'_sumList_iff {α : Type*} (l : List (RegularExpression α)) (w : List α) :
    w ∈ (PaperLib.RegularExpression.sumList l).matches' ↔ ∃ e ∈ l, w ∈ e.matches' := by
  cases w with
  | nil =>
    simp only [nil_mem_matches'_iff_exprTerminates, exprTerminates_sumList_iff]
  | cons a w =>
    simp only [cons_mem_matches'_iff_exists_exprStep, exprStep_sumList_iff]
    constructor
    · rintro ⟨e', ⟨e, he, hs⟩, hm⟩; exact ⟨e, he, e', hs, hm⟩
    · rintro ⟨e, he, e', hs, hm⟩; exact ⟨e', ⟨e, he, hs⟩, hm⟩

/-- Language of `sumExpr n f` equals the indexed union of the languages of its components. -/
theorem mem_matches'_sumExpr_iff {α : Type*} (n : ℕ) (f : Fin n → RegularExpression α)
    (w : List α) :
    w ∈ (PaperLib.RegularExpression.sumExpr n f).matches' ↔
      ∃ i : Fin n, w ∈ (f i).matches' := by
  rw [PaperLib.RegularExpression.sumExpr_eq_sumList, mem_matches'_sumList_iff]
  simp [List.mem_ofFn]

/-! ### Section 2: Step-Indexed Derivations and Exact `|w|`-Step Greibach Bounds -/

/-- Exact `n`-step derivation relation in a context-free grammar `g`. -/
inductive DerivesN {T : Type*} (g : ContextFreeGrammar T) :
    ℕ → List (Symbol T g.NT) → List (Symbol T g.NT) → Prop where
  /-- Zero-step reflexive derivation. -/
  | refl (s : List (Symbol T g.NT)) : DerivesN g 0 s s
  /-- Prepending a single production step to an `n`-step derivation. -/
  | step {n : ℕ} {s₁ s₂ s₃ : List (Symbol T g.NT)} :
      g.Produces s₁ s₂ → DerivesN g n s₂ s₃ → DerivesN g (n + 1) s₁ s₃

/-- Characterization of `0`-step derivations. -/
@[simp] theorem derivesN_zero_iff {T : Type*} {g : ContextFreeGrammar T}
    {s t : List (Symbol T g.NT)} : DerivesN g 0 s t ↔ s = t :=
  ⟨fun h ↦ by cases h; rfl, fun h ↦ h ▸ DerivesN.refl s⟩

/-- Characterization of `(n + 1)`-step derivations. -/
theorem derivesN_succ_iff {T : Type*} {g : ContextFreeGrammar T} {n : ℕ}
    {s t : List (Symbol T g.NT)} :
    DerivesN g (n + 1) s t ↔ ∃ u, g.Produces s u ∧ DerivesN g n u t :=
  ⟨fun h ↦ by cases h with | step hp hd => exact ⟨_, hp, hd⟩,
   fun ⟨_, hp, hd⟩ ↦ DerivesN.step hp hd⟩

/-- Composition of step-indexed derivations adds step counts. -/
theorem DerivesN.trans {T : Type*} {g : ContextFreeGrammar T} {m n : ℕ}
    {s u t : List (Symbol T g.NT)} (h₁ : DerivesN g m s u) (h₂ : DerivesN g n u t) :
    DerivesN g (m + n) s t := by
  induction h₁ with
  | refl => simpa using h₂
  | step hp _ ih =>
    rw [Nat.succ_add]
    exact DerivesN.step hp (ih h₂)

/-- A single production yields a `1`-step derivation. -/
theorem DerivesN.single {T : Type*} {g : ContextFreeGrammar T}
    {s t : List (Symbol T g.NT)} (h : g.Produces s t) : DerivesN g 1 s t :=
  DerivesN.step h (DerivesN.refl t)

/-- Left context preservation for step-indexed derivations. -/
theorem DerivesN.append_left {T : Type*} {g : ContextFreeGrammar T} {n : ℕ}
    {s t : List (Symbol T g.NT)} (h : DerivesN g n s t) (p : List (Symbol T g.NT)) :
    DerivesN g n (p ++ s) (p ++ t) := by
  induction h with
  | refl => exact DerivesN.refl _
  | step hp _ ih => exact DerivesN.step (hp.append_left p) ih

/-- Right context preservation for step-indexed derivations. -/
theorem DerivesN.append_right {T : Type*} {g : ContextFreeGrammar T} {n : ℕ}
    {s t : List (Symbol T g.NT)} (h : DerivesN g n s t) (p : List (Symbol T g.NT)) :
    DerivesN g n (s ++ p) (t ++ p) := by
  induction h with
  | refl => exact DerivesN.refl _
  | step hp _ ih => exact DerivesN.step (hp.append_right p) ih

/-- Every `n`-step derivation is a `ContextFreeGrammar.Derives` derivation. -/
theorem DerivesN.toDerives {T : Type*} {g : ContextFreeGrammar T} {n : ℕ}
    {s t : List (Symbol T g.NT)} (h : DerivesN g n s t) : g.Derives s t := by
  induction h with
  | refl => exact ContextFreeGrammar.Derives.refl _
  | step hp _ ih => exact hp.trans_derives ih

/-- `g.Derives s t` holds iff `DerivesN g n s t` holds for some finite step count `n`. -/
theorem derives_iff_exists_derivesN {T : Type*} {g : ContextFreeGrammar T}
    {s t : List (Symbol T g.NT)} : g.Derives s t ↔ ∃ n : ℕ, DerivesN g n s t := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨0, DerivesN.refl s⟩
    | tail _ hp ih =>
      rcases ih with ⟨n, hn⟩
      exact ⟨n + 1, hn.trans (DerivesN.single hp)⟩
  · rintro ⟨_, hn⟩; exact hn.toDerives

/-- Number of terminal symbols occurring in a sentential form. -/
def terminalCount {T N : Type*} : List (Symbol T N) → ℕ
  | [] => 0
  | .terminal _ :: xs => terminalCount xs + 1
  | .nonterminal _ :: xs => terminalCount xs

/-- Definitional unfolding of `terminalCount` on the empty list. -/
@[simp] theorem terminalCount_nil {T N : Type*} :
    terminalCount ([] : List (Symbol T N)) = 0 := by rfl

/-- Definitional unfolding of `terminalCount` on a leading terminal. -/
@[simp] theorem terminalCount_cons_terminal {T N : Type*} (a : T) (xs : List (Symbol T N)) :
    terminalCount (.terminal a :: xs) = terminalCount xs + 1 := by rfl

/-- Definitional unfolding of `terminalCount` on a leading nonterminal. -/
@[simp] theorem terminalCount_cons_nonterminal {T N : Type*} (A : N) (xs : List (Symbol T N)) :
    terminalCount (.nonterminal A :: xs) = terminalCount xs := by rfl

/-- `terminalCount` is additive over list concatenation. -/
@[simp] theorem terminalCount_append {T N : Type*} (s₁ s₂ : List (Symbol T N)) :
    terminalCount (s₁ ++ s₂) = terminalCount s₁ + terminalCount s₂ := by
  induction s₁ with
  | nil => simp
  | cons x xs ih =>
    cases x with
    | terminal a => simp [ih]; omega
    | nonterminal A => simp [ih]

/-- A purely terminal sentential form `w.map .terminal` has `terminalCount` equal to `w.length`. -/
@[simp] theorem terminalCount_map_terminal {T N : Type*} (w : List T) :
    terminalCount (w.map (Symbol.terminal : T → Symbol T N)) = w.length := by
  induction w with
  | nil => rfl
  | cons a ws ih => simp [ih]

/-- A purely nonterminal sentential form `Bs.map .nonterminal` has `terminalCount = 0`. -/
@[simp] theorem terminalCount_map_nonterminal {T N : Type*} (Bs : List N) :
    terminalCount (Bs.map (Symbol.nonterminal : N → Symbol T N)) = 0 := by
  induction Bs with
  | nil => rfl
  | cons B Bs ih => simp [ih]

/-- Every single production step in a Greibach normal form grammar increases `terminalCount` by
exactly `1`. -/
theorem terminalCount_produces_of_gnf {T : Type*} {g : ContextFreeGrammar T}
    (hg : g.IsGreibachNormalForm) {s₁ s₂ : List (Symbol T g.NT)} (hp : g.Produces s₁ s₂) :
    terminalCount s₂ = terminalCount s₁ + 1 := by
  rcases hp with ⟨r, hr, hrew⟩
  obtain ⟨p, q, rfl, rfl⟩ := hrew.exists_parts
  obtain ⟨a, Bs, hout⟩ := (ContextFreeGrammar.isGreibachNormalForm_iff g).mp hg r hr
  simp [hout]
  omega

/-- Every `n`-step derivation in a Greibach normal form grammar increases `terminalCount` by
exactly `n`. -/
theorem terminalCount_derivesN_of_gnf {T : Type*} {g : ContextFreeGrammar T}
    (hg : g.IsGreibachNormalForm) {n : ℕ} {s₁ s₂ : List (Symbol T g.NT)}
    (hd : DerivesN g n s₁ s₂) :
    terminalCount s₂ = terminalCount s₁ + n := by
  induction hd with
  | refl => simp
  | step hp _ ih =>
    rw [ih, terminalCount_produces_of_gnf hg hp]
    omega

/-- Exact `|w|`-step derivation-length theorem for Greibach normal form grammars: a word `w`
belongs to `g.languageAt A` iff it is derived in exactly `w.length` steps from `[.nonterminal A]`,
every derivation of `w` from `[.nonterminal A]` has length exactly `w.length`, and every generated
word has positive length. -/
theorem greibachNormalForm_wordLen_derivBound {T : Type*} {g : ContextFreeGrammar T}
    (hg : g.IsGreibachNormalForm) (A : g.NT) (w : List T) :
    (w ∈ g.languageAt A ↔ DerivesN g w.length [.nonterminal A] (w.map .terminal)) ∧
      (∀ n : ℕ, DerivesN g n [.nonterminal A] (w.map .terminal) → n = w.length) ∧
      (w ∈ g.languageAt A → 1 ≤ w.length) := by
  have hexact : ∀ n : ℕ, DerivesN g n [.nonterminal A] (w.map .terminal) → n = w.length := by
    intro n hn
    have hc := terminalCount_derivesN_of_gnf hg hn
    simp only [terminalCount_map_terminal, terminalCount_cons_nonterminal, terminalCount_nil,
      zero_add] at hc
    exact hc.symm
  refine ⟨⟨fun hmem ↦ ?_, fun hd ↦ ?_⟩, hexact, fun hmem ↦ ?_⟩
  · rw [ContextFreeGrammar.mem_languageAt_iff, derives_iff_exists_derivesN] at hmem
    rcases hmem with ⟨n, hn⟩
    rwa [hexact n hn] at hn
  · rw [ContextFreeGrammar.mem_languageAt_iff]
    exact hd.toDerives
  · cases w with
    | nil => exact absurd hmem (hg.nil_notMem_languageAt A)
    | cons _ _ => simp

/-- Language-level specialization of `greibachNormalForm_wordLen_derivBound` at `g.initial`. -/
theorem greibachNormalForm_language_derivBound {T : Type*} {g : ContextFreeGrammar T}
    (hg : g.IsGreibachNormalForm) (w : List T) :
    (w ∈ g.language ↔ DerivesN g w.length [.nonterminal g.initial] (w.map .terminal)) ∧
      (∀ n : ℕ, DerivesN g n [.nonterminal g.initial] (w.map .terminal) → n = w.length) := by
  rw [ContextFreeGrammar.language_eq_languageAt_initial]
  have h := greibachNormalForm_wordLen_derivBound hg g.initial w
  exact ⟨h.1, h.2.1⟩

/-- Concrete witness on `ContextFreeGrammar.sampleGNFGrammar`: `[false, false, true, true]` is
derived in exactly `4` steps, and no other step count derives it. -/
theorem sampleGNFGrammar_derivesN_four :
    DerivesN ContextFreeGrammar.sampleGNFGrammar 4
        [.nonterminal ContextFreeGrammar.sampleGNFGrammar.initial]
        ([false, false, true, true].map .terminal) ∧
      ∀ n : ℕ, DerivesN ContextFreeGrammar.sampleGNFGrammar n
        [.nonterminal ContextFreeGrammar.sampleGNFGrammar.initial]
        ([false, false, true, true].map .terminal) → n = 4 := by
  have h := greibachNormalForm_language_derivBound
    ContextFreeGrammar.sampleGNFGrammar_isGreibachNormalForm [false, false, true, true]
  exact ⟨h.1.mp ContextFreeGrammar.sampleGNFGrammar_mem, h.2⟩

/-! ### Section 3: Right-Linear Greibach Normal Form from `FinDFA` and `FinDFA.ofEquiv` -/

/-- A context-free grammar `g` is in right-linear Greibach normal form if every production has the
form `A → a` or `A → a B`. -/
def IsRightLinearGNF {T : Type*} (g : ContextFreeGrammar T) : Prop :=
  ∀ r ∈ g.rules, ∃ a : T,
    r.output = [.terminal a] ∨ ∃ B : g.NT, r.output = [.terminal a, .nonterminal B]

/-- Definitional unfolding of `IsRightLinearGNF`. -/
theorem isRightLinearGNF_def {T : Type*} (g : ContextFreeGrammar T) :
    IsRightLinearGNF g =
      ∀ r ∈ g.rules, ∃ a : T,
        r.output = [.terminal a] ∨ ∃ B : g.NT, r.output = [.terminal a, .nonterminal B] := by rfl

/-- Characterization of `IsRightLinearGNF`. -/
theorem isRightLinearGNF_iff {T : Type*} (g : ContextFreeGrammar T) :
    IsRightLinearGNF g ↔
      ∀ r ∈ g.rules, ∃ a : T,
        r.output = [.terminal a] ∨ ∃ B : g.NT, r.output = [.terminal a, .nonterminal B] := Iff.rfl

/-- Every right-linear Greibach grammar is in Greibach 2-normal form. -/
theorem IsRightLinearGNF.isGreibachTwoNormalForm {T : Type*} {g : ContextFreeGrammar T}
    (hg : IsRightLinearGNF g) : g.IsGreibachTwoNormalForm := by
  rw [ContextFreeGrammar.isGreibachTwoNormalForm_iff]
  intro r hr
  obtain ⟨a, h1 | ⟨B, h2⟩⟩ := hg r hr
  · exact ⟨a, Or.inl h1⟩
  · exact ⟨a, Or.inr (Or.inl ⟨B, h2⟩)⟩

/-- Every right-linear Greibach grammar is in Greibach normal form. -/
theorem IsRightLinearGNF.isGreibachNormalForm {T : Type*} {g : ContextFreeGrammar T}
    (hg : IsRightLinearGNF g) : g.IsGreibachNormalForm :=
  hg.isGreibachTwoNormalForm.isGreibachNormalForm

/-- Separation witness: `ContextFreeGrammar.sampleGNFGrammar` is in Greibach 2-normal form but is
not right-linear Greibach (its production `0 → false 0 1` has two nonterminals). -/
theorem not_isRightLinearGNF_sampleGNFGrammar :
    ¬ IsRightLinearGNF ContextFreeGrammar.sampleGNFGrammar := by
  intro h
  have hmem : (⟨0, [.terminal false, .nonterminal 0, .nonterminal 1]⟩ :
      ContextFreeRule Bool (Fin 2)) ∈ ContextFreeGrammar.sampleGNFGrammar.rules := by
    change _ ∈ ({ ⟨0, [.terminal false, .nonterminal 1]⟩,
      ⟨0, [.terminal false, .nonterminal 0, .nonterminal 1]⟩,
      ⟨1, [.terminal true]⟩ } : Finset (ContextFreeRule Bool (Fin 2)))
    simp
  obtain ⟨a, h1 | ⟨B, h2⟩⟩ := h _ hmem
  · simp at h1
  · simp at h2

/-- One-step decomposition of a word derived in a right-linear Greibach grammar. -/
theorem mem_languageAt_rightLinearGNF_iff {T : Type*} {g : ContextFreeGrammar T}
    (hg : IsRightLinearGNF g) (A : g.NT) (w : List T) :
    w ∈ g.languageAt A ↔
      (∃ a : T, w = [a] ∧ ⟨A, [.terminal a]⟩ ∈ g.rules) ∨
        (∃ (a : T) (B : g.NT) (u : List T),
          w = a :: u ∧ ⟨A, [.terminal a, .nonterminal B]⟩ ∈ g.rules ∧ u ∈ g.languageAt B) := by
  constructor
  · intro hmem
    rw [ContextFreeGrammar.mem_languageAt_iff] at hmem
    rcases hmem.eq_or_head with heq | ⟨v, hp, hder⟩
    · cases w with
      | nil => simp at heq
      | cons a ws => simp at heq
    · rcases hp with ⟨r, hr, hrew⟩
      obtain ⟨p, q, hpq, rfl⟩ := hrew.exists_parts
      have hlen := congrArg List.length hpq
      simp only [List.length_singleton, List.length_append] at hlen
      have hp0 : p = [] := List.length_eq_zero_iff.mp (by omega)
      have hq0 : q = [] := List.length_eq_zero_iff.mp (by omega)
      subst hp0; subst hq0
      simp only [List.nil_append, List.append_nil] at hder
      simp only [List.nil_append, List.append_nil, List.cons.injEq, Symbol.nonterminal.injEq,
        and_true] at hpq
      have hrin : r.input = A := hpq.symm
      obtain ⟨a, h1 | ⟨B, h2⟩⟩ := hg r hr
      · rw [h1] at hder
        have hterm := ContextFreeGrammar.derives_terminal_iff.mp hder
        cases w with
        | nil => simp at hterm
        | cons b ws =>
          simp only [List.map_cons, List.cons.injEq, Symbol.terminal.injEq,
            List.map_eq_nil_iff] at hterm
          rcases hterm with ⟨hab, hws⟩
          subst hab; subst hws
          refine Or.inl ⟨b, rfl, ?_⟩
          have hr_eq : r = ⟨A, [.terminal b]⟩ := by cases r; simp_all
          exact hr_eq ▸ hr
      · rw [h2] at hder
        have hsplit : [Symbol.terminal a, Symbol.nonterminal B] =
            [Symbol.terminal a] ++ [Symbol.nonterminal B] := rfl
        rw [hsplit, ContextFreeGrammar.derives_append_iff] at hder
        rcases hder with ⟨t₁, t₂, hmap, hd₁, hd₂⟩
        rw [ContextFreeGrammar.derives_terminal_iff] at hd₁
        subst hd₁
        cases w with
        | nil => simp at hmap
        | cons b ws =>
          simp only [List.map_cons, List.cons_append, List.nil_append, List.cons.injEq,
            Symbol.terminal.injEq] at hmap
          rcases hmap with ⟨hab, ht₂⟩
          subst hab
          refine Or.inr ⟨b, B, ws, rfl, ?_, ?_⟩
          · have hr_eq : r = ⟨A, [.terminal b, .nonterminal B]⟩ := by cases r; simp_all
            exact hr_eq ▸ hr
          · rw [ContextFreeGrammar.mem_languageAt_iff]
            exact ht₂ ▸ hd₂
  · rintro (⟨a, rfl, hr⟩ | ⟨a, B, u, rfl, hr, hu⟩)
    · exact ContextFreeGrammar.mem_languageAt_of_terminal_rule hr
    · rw [ContextFreeGrammar.mem_languageAt_iff] at hu ⊢
      have hstep : g.Produces [.nonterminal A] [.terminal a, .nonterminal B] :=
        ⟨⟨A, [.terminal a, .nonterminal B]⟩, hr, ContextFreeRule.Rewrites.input_output⟩
      have htail : g.Derives ([.terminal a] ++ [.nonterminal B])
          ([.terminal a] ++ u.map .terminal) := hu.append_left [.terminal a]
      exact hstep.trans_derives htail

/-- Explicit right-linear Greibach 2-normal form grammar constructed from a finite deterministic
automaton `M : FinDFA α` over a finite alphabet `α`. Nonterminals are states `Fin M.stateCount`,
the initial symbol is `M.start`, and for every `(q, a)` the grammar has the continuation rule
`q → a (M.step q a)` and, whenever `M.accept (M.step q a) = true`, the terminating rule `q → a`. -/
@[expose, reducible] def finDFAToRightLinearGrammar {α : Type*} [Fintype α] (M : FinDFA α) :
    ContextFreeGrammar α :=
  let _ : DecidableEq α := Classical.decEq α
  { NT := Fin M.stateCount
    initial := M.start
    rules :=
      (Finset.univ.image fun p : Fin M.stateCount × α ↦
        (⟨p.1, [.terminal p.2, .nonterminal (M.step p.1 p.2)]⟩ :
          ContextFreeRule α (Fin M.stateCount))) ∪
      ((Finset.univ.filter fun p : Fin M.stateCount × α ↦
          M.accept (M.step p.1 p.2) = true).image fun p ↦
        (⟨p.1, [.terminal p.2]⟩ : ContextFreeRule α (Fin M.stateCount))) }

/-- Initial nonterminal of `finDFAToRightLinearGrammar M` equals `M.start`. -/
theorem finDFAToRightLinearGrammar_initial {α : Type*} [Fintype α] (M : FinDFA α) :
    (finDFAToRightLinearGrammar M).initial = M.start := rfl

private theorem mem_rules_finDFAToRightLinear_iff {α : Type*} [Fintype α] (M : FinDFA α)
    (r : ContextFreeRule α (Fin M.stateCount)) :
    r ∈ (finDFAToRightLinearGrammar M).rules ↔
      (∃ (q : Fin M.stateCount) (a : α),
          r = ⟨q, [.terminal a, .nonterminal (M.step q a)]⟩) ∨
        (∃ (q : Fin M.stateCount) (a : α),
          M.accept (M.step q a) = true ∧ r = ⟨q, [.terminal a]⟩) := by
  let _ : DecidableEq α := Classical.decEq α
  dsimp only [finDFAToRightLinearGrammar]
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter,
    Prod.exists]
  constructor
  · rintro (⟨q, a, rfl⟩ | ⟨q, a, hacc, rfl⟩)
    · exact Or.inl ⟨q, a, rfl⟩
    · exact Or.inr ⟨q, a, hacc, rfl⟩
  · rintro (⟨q, a, rfl⟩ | ⟨q, a, hacc, rfl⟩)
    · exact Or.inl ⟨q, a, rfl⟩
    · exact Or.inr ⟨q, a, hacc, rfl⟩

/-- `finDFAToRightLinearGrammar M` is in right-linear Greibach normal form. -/
theorem finDFAToRightLinearGrammar_isRightLinearGNF {α : Type*} [Fintype α] (M : FinDFA α) :
    IsRightLinearGNF (finDFAToRightLinearGrammar M) := by
  intro r hr
  rcases (mem_rules_finDFAToRightLinear_iff M r).mp hr with ⟨q, a, rfl⟩ | ⟨q, a, _, rfl⟩
  · exact ⟨a, Or.inr ⟨M.step q a, rfl⟩⟩
  · exact ⟨a, Or.inl rfl⟩

/-- `finDFAToRightLinearGrammar M` is in Greibach 2-normal form. -/
theorem finDFAToRightLinearGrammar_isGreibachTwoNormalForm {α : Type*} [Fintype α]
    (M : FinDFA α) : (finDFAToRightLinearGrammar M).IsGreibachTwoNormalForm :=
  (finDFAToRightLinearGrammar_isRightLinearGNF M).isGreibachTwoNormalForm

/-- `finDFAToRightLinearGrammar M` is in Greibach normal form. -/
theorem finDFAToRightLinearGrammar_isGreibachNormalForm {α : Type*} [Fintype α]
    (M : FinDFA α) : (finDFAToRightLinearGrammar M).IsGreibachNormalForm :=
  (finDFAToRightLinearGrammar_isRightLinearGNF M).isGreibachNormalForm

/-- State-by-state language characterization of `finDFAToRightLinearGrammar M`: from state `q`,
the grammar generates precisely the nonempty words accepted from `q`. -/
theorem mem_languageAt_finDFAToRightLinear_iff {α : Type*} [Fintype α] (M : FinDFA α)
    (q : Fin M.stateCount) (w : List α) :
    w ∈ (finDFAToRightLinearGrammar M).languageAt q ↔
      w ≠ [] ∧ M.accept (M.evalFrom q w) = true := by
  have hrl := finDFAToRightLinearGrammar_isRightLinearGNF M
  induction w generalizing q with
  | nil =>
    exact ⟨fun h ↦ absurd h
        ((finDFAToRightLinearGrammar_isGreibachNormalForm M).nil_notMem_languageAt q),
      fun h ↦ absurd rfl h.1⟩
  | cons a ws ih =>
    rw [mem_languageAt_rightLinearGNF_iff hrl]
    cases ws with
    | nil =>
      simp only [List.cons.injEq, and_true, FinDFA.evalFrom_cons, FinDFA.evalFrom_nil]
      constructor
      · rintro (⟨b, rfl, hr⟩ | ⟨b, B, u, ⟨_, hu0⟩, _, hu⟩)
        · rcases (mem_rules_finDFAToRightLinear_iff M _).mp hr with ⟨_, _, h⟩ | ⟨_, _, hacc, h⟩
          · cases h
          · cases h; exact ⟨List.cons_ne_nil _ _, hacc⟩
        · subst hu0
          exact absurd hu
            ((finDFAToRightLinearGrammar_isGreibachNormalForm M).nil_notMem_languageAt B)
      · rintro ⟨_, hacc⟩
        refine Or.inl ⟨a, rfl, (mem_rules_finDFAToRightLinear_iff M _).mpr ?_⟩
        exact Or.inr ⟨q, a, hacc, rfl⟩
    | cons b ws' =>
      simp only [List.cons.injEq, List.cons_ne_nil, and_false, FinDFA.evalFrom_cons]
      constructor
      · rintro (⟨_, hbot, _⟩ | ⟨a', B, u, ⟨rfl, rfl⟩, hr, hu⟩)
        · exact False.elim hbot
        · rcases (mem_rules_finDFAToRightLinear_iff M _).mp hr with ⟨_, _, h⟩ | ⟨_, _, _, h⟩
          · cases h
            exact ⟨List.cons_ne_nil _ _, ((ih (M.step q a)).mp hu).2⟩
          · cases h
      · rintro ⟨_, hacc⟩
        refine Or.inr ⟨a, M.step q a, b :: ws', ⟨rfl, rfl⟩, ?_, ?_⟩
        · exact (mem_rules_finDFAToRightLinear_iff M _).mpr (Or.inl ⟨q, a, rfl⟩)
        · exact (ih (M.step q a)).mpr ⟨List.cons_ne_nil _ _, hacc⟩

/-- The language of `finDFAToRightLinearGrammar M` consists of all nonempty words in `M.accepts`. -/
theorem finDFAToRightLinearGrammar_language {α : Type*} [Fintype α] (M : FinDFA α) :
    (finDFAToRightLinearGrammar M).language = { w : List α | w ≠ [] ∧ w ∈ M.accepts } := by
  ext w
  rw [ContextFreeGrammar.language_eq_languageAt_initial]
  change w ∈ (finDFAToRightLinearGrammar M).languageAt M.start ↔ w ≠ [] ∧ w ∈ M.accepts
  rw [mem_languageAt_finDFAToRightLinear_iff, FinDFA.mem_accepts_iff, FinDFA.evalBool_def,
    FinDFA.eval_def]

/-- For an `ε`-free `FinDFA M`, `finDFAToRightLinearGrammar M` generates the exact language
`M.accepts`. -/
theorem finDFAToRightLinearGrammar_language_of_nil_notMem {α : Type*} [Fintype α]
    (M : FinDFA α) (hε : ([] : List α) ∉ M.accepts) :
    (finDFAToRightLinearGrammar M).language = M.accepts := by
  rw [finDFAToRightLinearGrammar_language]
  ext w
  exact ⟨fun h ↦ h.2, fun hw ↦ ⟨fun hnil ↦ hε (hnil ▸ hw), hw⟩⟩

/-- Main `FinDFA`-to-right-linear Greibach theorem: every `ε`-free `FinDFA M` over a finite
alphabet translates explicitly to a right-linear Greibach 2-normal form grammar accepting the
exact language `M.accepts` with exact `|w|`-step derivations. -/
theorem finDFA_toRightLinear_isGreibachNormal {α : Type*} [Fintype α] (M : FinDFA α)
    (hε : ([] : List α) ∉ M.accepts) :
    IsRightLinearGNF (finDFAToRightLinearGrammar M) ∧
      (finDFAToRightLinearGrammar M).IsGreibachTwoNormalForm ∧
      (finDFAToRightLinearGrammar M).IsGreibachNormalForm ∧
      (finDFAToRightLinearGrammar M).language = M.accepts ∧
      ∀ w : List α, w ∈ M.accepts ↔
        DerivesN (finDFAToRightLinearGrammar M) w.length
          [.nonterminal (finDFAToRightLinearGrammar M).initial] (w.map .terminal) := by
  have hrl := finDFAToRightLinearGrammar_isRightLinearGNF M
  have hgnf := hrl.isGreibachNormalForm
  have hlang := finDFAToRightLinearGrammar_language_of_nil_notMem M hε
  refine ⟨hrl, hrl.isGreibachTwoNormalForm, hgnf, hlang, fun w ↦ ?_⟩
  rw [← hlang]
  exact (greibachNormalForm_language_derivBound hgnf w).1

/-- Transport of `finDFA_toRightLinear_isGreibachNormal` along `FinDFA.ofEquiv`. -/
theorem finDFA_ofEquiv_toRightLinear_isGreibachNormal {α Q : Type*} [Fintype α] {N : ℕ}
    (e : Q ≃ Fin N) (step : Q → α → Q) (start : Q) (accept : Q → Bool)
    (hstart : accept start = false) :
    let M := FinDFA.ofEquiv e step start accept
    IsRightLinearGNF (finDFAToRightLinearGrammar M) ∧
      (finDFAToRightLinearGrammar M).IsGreibachTwoNormalForm ∧
      (finDFAToRightLinearGrammar M).IsGreibachNormalForm ∧
      (finDFAToRightLinearGrammar M).language =
        { w : List α | accept (w.foldl step start) = true } := by
  intro M
  have hε : ([] : List α) ∉ M.accepts := by
    rw [FinDFA.mem_accepts_iff, FinDFA.evalBool_ofEquiv]
    simp [hstart]
  have hmain := finDFA_toRightLinear_isGreibachNormal M hε
  refine ⟨hmain.1, hmain.2.1, hmain.2.2.1, ?_⟩
  rw [hmain.2.2.2.1]
  ext w
  rw [FinDFA.mem_accepts_iff, FinDFA.evalBool_ofEquiv]
  exact Iff.rfl

/-- Functoriality of `finDFAToRightLinearGrammar` under alphabet pullback `FinDFA.comap`. -/
theorem finDFA_comap_toRightLinear_language {α β : Type*} [Fintype β] (f : β → α)
    (M : FinDFA α) (hε : ([] : List α) ∉ M.accepts) :
    (finDFAToRightLinearGrammar (M.comap f)).language =
      { w : List β | w.map f ∈ M.accepts } := by
  have hε' : ([] : List β) ∉ (M.comap f).accepts := by
    rw [FinDFA.mem_accepts_iff, FinDFA.evalBool_comap, List.map_nil, ← FinDFA.mem_accepts_iff]
    exact hε
  rw [finDFAToRightLinearGrammar_language_of_nil_notMem (M.comap f) hε']
  ext w
  rw [FinDFA.mem_accepts_iff, FinDFA.evalBool_comap, ← FinDFA.mem_accepts_iff]
  exact Iff.rfl

/-! ### Section 4: Antimirov Partial-Derivative GNF Grammar and Powerset `FinDFA` Determinization -/

private def antimirovStateList {α : Type*} (e : RegularExpression α) :
    List (RegularExpression α) :=
  e :: PaperLib.RegularExpression.pderivBound e

private theorem antimirovStateList_length_pos {α : Type*} (e : RegularExpression α) :
    0 < (antimirovStateList e).length := by
  simp [antimirovStateList]

private theorem antimirovStateList_zero {α : Type*} (e : RegularExpression α) :
    (antimirovStateList e)[(⟨0, antimirovStateList_length_pos e⟩ :
      Fin (antimirovStateList e).length)] = e := rfl

private theorem mem_antimirovStateList_of_step {α : Type*} {e d d' : RegularExpression α} {a : α}
    (hd : d ∈ antimirovStateList e) (hs : PaperLib.RegularExpression.ExprStep d a d') :
    d' ∈ antimirovStateList e := by
  simp only [antimirovStateList, List.mem_cons] at hd ⊢
  rcases hd with rfl | hd'
  · exact Or.inr (PaperLib.RegularExpression.mem_pderivBound_of_step hs)
  · exact Or.inr (PaperLib.RegularExpression.pderivBound_subset_of_mem hd'
      (PaperLib.RegularExpression.mem_pderivBound_of_step hs))

/-- Direct right-linear Greibach 2-normal form grammar built from the finite Antimirov
partial-derivative closure `e :: PaperLib.RegularExpression.pderivBound e` of a regular
expression `e`, requiring no `[Fintype α]` assumption on the alphabet. -/
@[expose, reducible] def antimirovToRightLinearGrammar {α : Type*} (e : RegularExpression α) :
    ContextFreeGrammar α :=
  let _ : DecidableEq α := Classical.decEq α
  let _ : DecidableEq (RegularExpression α) := Classical.decEq _
  let L := e :: PaperLib.RegularExpression.pderivBound e
  { NT := Fin L.length
    initial := ⟨0, List.length_pos_of_mem (List.mem_cons_self ..)⟩
    rules :=
      (Finset.univ.biUnion fun i : Fin L.length ↦
        (PaperLib.RegularExpression.actDerivsList L[i]).toFinset.biUnion fun p ↦
          let cont : Finset (ContextFreeRule α (Fin L.length)) :=
            (Finset.univ.filter fun j : Fin L.length ↦ L[j] = p.2).image fun j ↦
              ⟨i, [.terminal p.1, .nonterminal j]⟩
          let term : Finset (ContextFreeRule α (Fin L.length)) :=
            if p.2.matchEpsilon then {⟨i, [.terminal p.1]⟩} else ∅
          cont ∪ term) }

private theorem mem_rules_antimirovToRightLinear_iff {α : Type*} (e : RegularExpression α)
    (r : ContextFreeRule α (Fin (e :: PaperLib.RegularExpression.pderivBound e).length)) :
    let L := e :: PaperLib.RegularExpression.pderivBound e
    r ∈ (antimirovToRightLinearGrammar e).rules ↔
      (∃ (i j : Fin L.length) (a : α),
          PaperLib.RegularExpression.ExprStep L[i] a L[j] ∧
            r = ⟨i, [.terminal a, .nonterminal j]⟩) ∨
        (∃ (i : Fin L.length) (a : α) (d' : RegularExpression α),
          PaperLib.RegularExpression.ExprStep L[i] a d' ∧
            PaperLib.RegularExpression.ExprTerminates d' ∧ r = ⟨i, [.terminal a]⟩) := by
  let _ : DecidableEq α := Classical.decEq α
  let _ : DecidableEq (RegularExpression α) := Classical.decEq _
  intro L
  dsimp only [antimirovToRightLinearGrammar]
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, List.mem_toFinset,
    Finset.mem_union, Finset.mem_image, Finset.mem_filter, Prod.exists,
    PaperLib.RegularExpression.mem_actDerivsList_iff]
  constructor
  · rintro ⟨i, a, d', hstep, (⟨j, rfl, rfl⟩ | hterm)⟩
    · exact Or.inl ⟨i, j, a, hstep, rfl⟩
    · split_ifs at hterm with hme
      · simp only [Finset.mem_singleton] at hterm
        exact Or.inr ⟨i, a, d', hstep,
          (PaperLib.RegularExpression.exprTerminates_iff_matchEpsilon d').mpr hme, hterm⟩
      · simp at hterm
  · rintro (⟨i, j, a, hstep, rfl⟩ | ⟨i, a, d', hstep, hterm, rfl⟩)
    · exact ⟨i, a, L[j], hstep, Or.inl ⟨j, rfl, rfl⟩⟩
    · refine ⟨i, a, d', hstep, Or.inr ?_⟩
      have hme := (PaperLib.RegularExpression.exprTerminates_iff_matchEpsilon d').mp hterm
      simp [hme]

/-- `antimirovToRightLinearGrammar e` is in right-linear Greibach normal form. -/
theorem antimirovToRightLinearGrammar_isRightLinearGNF {α : Type*} (e : RegularExpression α) :
    IsRightLinearGNF (antimirovToRightLinearGrammar e) := by
  intro r hr
  rcases (mem_rules_antimirovToRightLinear_iff e r).mp hr with
    ⟨_, j, a, _, rfl⟩ | ⟨_, a, _, _, _, rfl⟩
  · exact ⟨a, Or.inr ⟨j, rfl⟩⟩
  · exact ⟨a, Or.inl rfl⟩

/-- `antimirovToRightLinearGrammar e` is in Greibach 2-normal form. -/
theorem antimirovToRightLinearGrammar_isGreibachTwoNormalForm {α : Type*}
    (e : RegularExpression α) :
    (antimirovToRightLinearGrammar e).IsGreibachTwoNormalForm :=
  (antimirovToRightLinearGrammar_isRightLinearGNF e).isGreibachTwoNormalForm

/-- `antimirovToRightLinearGrammar e` is in Greibach normal form. -/
theorem antimirovToRightLinearGrammar_isGreibachNormalForm {α : Type*}
    (e : RegularExpression α) :
    (antimirovToRightLinearGrammar e).IsGreibachNormalForm :=
  (antimirovToRightLinearGrammar_isRightLinearGNF e).isGreibachNormalForm

private theorem mem_languageAt_antimirovToRightLinear_iff {α : Type*} (e : RegularExpression α)
    (i : Fin (e :: PaperLib.RegularExpression.pderivBound e).length) (w : List α) :
    w ∈ (antimirovToRightLinearGrammar e).languageAt i ↔
      w ≠ [] ∧ w ∈ (e :: PaperLib.RegularExpression.pderivBound e)[i].matches' := by
  have hrl := antimirovToRightLinearGrammar_isRightLinearGNF e
  induction w generalizing i with
  | nil =>
    exact ⟨fun h ↦ absurd h
        ((antimirovToRightLinearGrammar_isGreibachNormalForm e).nil_notMem_languageAt i),
      fun h ↦ absurd rfl h.1⟩
  | cons a ws ih =>
    rw [mem_languageAt_rightLinearGNF_iff hrl]
    cases ws with
    | nil =>
      simp only [List.cons.injEq, and_true,
        cons_mem_matches'_iff_exists_exprStep, nil_mem_matches'_iff_exprTerminates]
      constructor
      · rintro (⟨b, rfl, hr⟩ | ⟨b, j, u, ⟨_, hu0⟩, _, hu⟩)
        · rcases (mem_rules_antimirovToRightLinear_iff e _).mp hr with
            ⟨_, _, _, _, h⟩ | ⟨_, _, d', hstep, hterm, h⟩
          · cases h
          · cases h; exact ⟨List.cons_ne_nil _ _, ⟨d', hstep, hterm⟩⟩
        · subst hu0
          exact absurd hu
            ((antimirovToRightLinearGrammar_isGreibachNormalForm e).nil_notMem_languageAt j)
      · rintro ⟨_, d', hstep, hterm⟩
        refine Or.inl ⟨a, rfl, (mem_rules_antimirovToRightLinear_iff e _).mpr ?_⟩
        exact Or.inr ⟨i, a, d', hstep, hterm, rfl⟩
    | cons b ws' =>
      rw [cons_mem_matches'_iff_exists_exprStep]
      simp only [List.cons.injEq, List.cons_ne_nil, and_false]
      constructor
      · rintro (⟨_, hbot, _⟩ | ⟨a', j, u, ⟨rfl, rfl⟩, hr, hu⟩)
        · exact False.elim hbot
        · rcases (mem_rules_antimirovToRightLinear_iff e _).mp hr with
            ⟨_, _, _, hstep, h⟩ | ⟨_, _, _, _, _, h⟩
          · cases h
            exact ⟨List.cons_ne_nil _ _,
              ⟨(e :: PaperLib.RegularExpression.pderivBound e)[j], hstep, ((ih j).mp hu).2⟩⟩
          · cases h
      · rintro ⟨_, d', hstep, hm'⟩
        have hd'_mem : d' ∈ e :: PaperLib.RegularExpression.pderivBound e :=
          mem_antimirovStateList_of_step (List.getElem_mem i.isLt) hstep
        obtain ⟨j, hj_lt, hj⟩ := List.getElem_of_mem hd'_mem
        let jf : Fin (e :: PaperLib.RegularExpression.pderivBound e).length := ⟨j, hj_lt⟩
        have hjf : (e :: PaperLib.RegularExpression.pderivBound e)[jf] = d' := hj
        refine Or.inr ⟨a, jf, b :: ws', ⟨rfl, rfl⟩, ?_, ?_⟩
        · exact (mem_rules_antimirovToRightLinear_iff e _).mpr
            (Or.inl ⟨i, jf, a, hjf.symm ▸ hstep, rfl⟩)
        · exact (ih jf).mpr ⟨List.cons_ne_nil _ _, hjf.symm ▸ hm'⟩

/-- The language of `antimirovToRightLinearGrammar e` consists of all nonempty words matched
by `e`. -/
theorem antimirovToRightLinearGrammar_language {α : Type*} (e : RegularExpression α) :
    (antimirovToRightLinearGrammar e).language = { w : List α | w ≠ [] ∧ w ∈ e.matches' } := by
  ext w
  rw [ContextFreeGrammar.language_eq_languageAt_initial]
  change w ∈ (antimirovToRightLinearGrammar e).languageAt
    ⟨0, List.length_pos_of_mem (List.mem_cons_self ..)⟩ ↔ w ≠ [] ∧ w ∈ e.matches'
  rw [mem_languageAt_antimirovToRightLinear_iff]
  rfl

/-- For an `ε`-free regular expression (`¬ PaperLib.RegularExpression.ExprTerminates e`),
`antimirovToRightLinearGrammar e` is a right-linear Greibach 2-normal form grammar accepting
`e.matches'` with exact `|w|`-step derivations. -/
theorem antimirov_toRightLinear_isGreibachNormal {α : Type*} (e : RegularExpression α)
    (hε : ¬ PaperLib.RegularExpression.ExprTerminates e) :
    IsRightLinearGNF (antimirovToRightLinearGrammar e) ∧
      (antimirovToRightLinearGrammar e).IsGreibachTwoNormalForm ∧
      (antimirovToRightLinearGrammar e).IsGreibachNormalForm ∧
      (antimirovToRightLinearGrammar e).language = e.matches' ∧
      ∀ w : List α, w ∈ e.matches' ↔
        DerivesN (antimirovToRightLinearGrammar e) w.length
          [.nonterminal (antimirovToRightLinearGrammar e).initial] (w.map .terminal) := by
  have hrl := antimirovToRightLinearGrammar_isRightLinearGNF e
  have hgnf := hrl.isGreibachNormalForm
  have hlang : (antimirovToRightLinearGrammar e).language = e.matches' := by
    rw [antimirovToRightLinearGrammar_language]
    ext w
    exact ⟨fun h ↦ h.2,
      fun hw ↦ ⟨fun hnil ↦ hε ((nil_mem_matches'_iff_exprTerminates e).mp (hnil ▸ hw)), hw⟩⟩
  refine ⟨hrl, hrl.isGreibachTwoNormalForm, hgnf, hlang, fun w ↦ ?_⟩
  rw [← hlang]
  exact (greibachNormalForm_language_derivBound hgnf w).1

/-- Powerset determinization of the Antimirov partial-derivative system of `e` as a `FinDFA α`
via `FinDFA.ofEquiv` and `FinDFA.boolFunEquivFin`. -/
def antimirovDeterminizeDFA {α : Type*} (e : RegularExpression α) : FinDFA α :=
  let L := antimirovStateList e
  FinDFA.ofEquiv (FinDFA.boolFunEquivFin L.length)
    (fun (S : Fin L.length → Bool) (a : α) (j : Fin L.length) ↦
      @decide (∃ i : Fin L.length, S i = true ∧ PaperLib.RegularExpression.ExprStep L[i] a L[j])
        (Classical.propDecidable _))
    (fun i : Fin L.length ↦ decide (i.val = 0))
    (fun S : Fin L.length → Bool ↦
      @decide (∃ i : Fin L.length, S i = true ∧ PaperLib.RegularExpression.ExprTerminates L[i])
        (Classical.propDecidable _))

/-- State count of `antimirovDeterminizeDFA e` equals `2 ^ (e :: pderivBound e).length`. -/
theorem antimirovDeterminizeDFA_stateCount {α : Type*} (e : RegularExpression α) :
    (antimirovDeterminizeDFA e).stateCount =
      2 ^ (e :: PaperLib.RegularExpression.pderivBound e).length := by
  change (FinDFA.ofEquiv (FinDFA.boolFunEquivFin (antimirovStateList e).length) _ _ _).stateCount =
    _
  rw [FinDFA.ofEquiv_def]; rfl

private theorem foldl_antimirovDetStep_iff {α : Type*} (e : RegularExpression α) :
    ∀ (w : List α) (S : Fin (antimirovStateList e).length → Bool),
      (∃ j : Fin (antimirovStateList e).length,
          (w.foldl (fun (T : Fin (antimirovStateList e).length → Bool) (a : α)
            (k : Fin (antimirovStateList e).length) ↦
            @decide (∃ i : Fin (antimirovStateList e).length,
              T i = true ∧ PaperLib.RegularExpression.ExprStep (antimirovStateList e)[i] a
                (antimirovStateList e)[k]) (Classical.propDecidable _)) S) j = true ∧
          PaperLib.RegularExpression.ExprTerminates (antimirovStateList e)[j]) ↔
      ∃ i : Fin (antimirovStateList e).length,
        S i = true ∧ w ∈ (antimirovStateList e)[i].matches' := by
  intro w
  induction w with
  | nil =>
    intro S
    simp only [List.foldl_nil, nil_mem_matches'_iff_exprTerminates]
  | cons a ws ih =>
    intro S
    simp only [List.foldl_cons]
    rw [ih]
    constructor
    · rintro ⟨j, hj, hmem⟩
      have hj' : ∃ i : Fin (antimirovStateList e).length,
          S i = true ∧ PaperLib.RegularExpression.ExprStep (antimirovStateList e)[i] a
            (antimirovStateList e)[j] := @of_decide_eq_true _ (Classical.propDecidable _) hj
      rcases hj' with ⟨i, hi, hstep⟩
      exact ⟨i, hi, (cons_mem_matches'_iff_exists_exprStep _ a ws).mpr ⟨_, hstep, hmem⟩⟩
    · rintro ⟨i, hi, hmem⟩
      obtain ⟨d', hstep, hm'⟩ := (cons_mem_matches'_iff_exists_exprStep _ a ws).mp hmem
      have hd'_mem : d' ∈ antimirovStateList e :=
        mem_antimirovStateList_of_step (List.getElem_mem i.isLt) hstep
      obtain ⟨j, hj_lt, hj⟩ := List.getElem_of_mem hd'_mem
      let jf : Fin (antimirovStateList e).length := ⟨j, hj_lt⟩
      have hjf : (antimirovStateList e)[jf] = d' := hj
      refine ⟨jf, ?_, hjf.symm ▸ hm'⟩
      exact @decide_eq_true _ (Classical.propDecidable _) ⟨i, hi, hjf.symm ▸ hstep⟩

/-- `antimirovDeterminizeDFA e` accepts a word `w` iff `w ∈ e.matches'`. -/
theorem evalBool_antimirovDeterminizeDFA_iff {α : Type*} (e : RegularExpression α) (w : List α) :
    (antimirovDeterminizeDFA e).evalBool w = true ↔ w ∈ e.matches' := by
  change (FinDFA.ofEquiv (FinDFA.boolFunEquivFin (antimirovStateList e).length) _ _ _).evalBool w =
    true ↔ _
  rw [FinDFA.evalBool_ofEquiv]
  have hdec : ∀ (P : Prop) [Decidable P], (@decide P ‹_› = true) ↔ P := fun P _ ↦ decide_eq_true_iff
  rw [hdec, foldl_antimirovDetStep_iff]
  constructor
  · rintro ⟨i, hi, hm⟩
    have hi0 : i = ⟨0, antimirovStateList_length_pos e⟩ := Fin.ext (of_decide_eq_true hi)
    subst hi0
    have h0 : (antimirovStateList e)[(⟨0, antimirovStateList_length_pos e⟩ :
        Fin (antimirovStateList e).length)] = e := antimirovStateList_zero e
    exact h0 ▸ hm
  · intro hm
    refine ⟨⟨0, antimirovStateList_length_pos e⟩, by simp, ?_⟩
    have h0 : (antimirovStateList e)[(⟨0, antimirovStateList_length_pos e⟩ :
        Fin (antimirovStateList e).length)] = e := antimirovStateList_zero e
    exact h0.symm ▸ hm

/-- Language equality `(antimirovDeterminizeDFA e).accepts = e.matches'`. -/
theorem antimirovDeterminizeDFA_accepts {α : Type*} (e : RegularExpression α) :
    (antimirovDeterminizeDFA e).accepts = e.matches' := by
  ext w
  rw [FinDFA.mem_accepts_iff, evalBool_antimirovDeterminizeDFA_iff]

/-- Cross-stack Hankel communication rank bound for any regular expression `e`: both the exact
rank and every `ε`-approximate rank (`ε ≥ 0`) of `langHankelMatrix e.matches' rows cols` are
bounded above by `2 ^ (e :: PaperLib.RegularExpression.pderivBound e).length`. -/
theorem antimirov_hankelMatrix_rankBound {α ι κ : Type*} [Fintype ι] [Fintype κ]
    (e : RegularExpression α) (rows : ι → List α) (cols : κ → List α) :
    (langHankelMatrix e.matches' rows cols).rank ≤
        2 ^ (e :: PaperLib.RegularExpression.pderivBound e).length ∧
      ∀ ε : ℝ, 0 ≤ ε →
        (langHankelMatrix e.matches' rows cols).approxRank ε ≤
          2 ^ (e :: PaperLib.RegularExpression.pderivBound e).length := by
  rw [← antimirovDeterminizeDFA_accepts e, ← finDFAHankelMatrix_eq_langHankelMatrix,
    ← antimirovDeterminizeDFA_stateCount e]
  exact finDFA_communicationMatrix_rankBound (antimirovDeterminizeDFA e) rows cols

/-! ### Section 5: Explicit Cross-Stack Parity Witness (`parityDFA_rankTwo_greibach_witness`) -/

/-- Explicit regular expression over `Bool` recognizing all words with an odd number of `true`
entries: `false* · true · (false + true · false* · true)*`. -/
def parityRegex : RegularExpression Bool :=
  (RegularExpression.char false).star * RegularExpression.char true *
    (RegularExpression.char false +
      RegularExpression.char true * (RegularExpression.char false).star *
        RegularExpression.char true).star

/-- Definitional unfolding of `parityRegex`. -/
theorem parityRegex_def :
    parityRegex =
      (RegularExpression.char false).star * RegularExpression.char true *
        (RegularExpression.char false +
          RegularExpression.char true * (RegularExpression.char false).star *
            RegularExpression.char true).star := by rfl

/-- Syntactic star height of `parityRegex` equals `2`. -/
@[simp] theorem parityRegex_starHeight :
    PaperLib.RegularExpression.starHeight parityRegex = 2 := by
  simp [parityRegex_def]

/-- `parityRegex` does not terminate immediately (`[] ∉ parityRegex.matches'`). -/
theorem not_exprTerminates_parityRegex :
    ¬ PaperLib.RegularExpression.ExprTerminates parityRegex := by
  simp [parityRegex_def]

private theorem mem_matches'_star_char_false_iff (w : List Bool) :
    w ∈ ((RegularExpression.char false).star).matches' ↔ w.count true = 0 := by
  let _ : DecidableEq Bool := inferInstance
  rw [← RegularExpression.rmatch_iff_matches', RegularExpression.star_rmatch_iff]
  constructor
  · rintro ⟨S, rfl, hS⟩
    induction S with
    | nil => simp
    | cons t ts ih =>
      simp only [List.flatten_cons, List.count_append]
      have ht : t = [false] :=
        (RegularExpression.char_rmatch_iff false t).mp (hS t (List.mem_cons_self ..)).2
      subst ht
      have hts := ih (fun u hu ↦ hS u (List.mem_cons_of_mem _ hu))
      simp [hts]
  · intro h0
    induction w with
    | nil => exact ⟨[], rfl, by simp⟩
    | cons b ws ih =>
      cases b
      · simp only [List.count_cons] at h0
        have h0' : ws.count true = 0 := by simpa using h0
        obtain ⟨S, hS, hS_all⟩ := ih h0'
        refine ⟨[false] :: S, by simp [hS], ?_⟩
        intro t ht
        rcases List.mem_cons.mp ht with rfl | ht'
        · exact ⟨List.cons_ne_nil _ _, (RegularExpression.char_rmatch_iff false [false]).mpr rfl⟩
        · exact hS_all t ht'
      · simp at h0

private theorem list_split_first_true {w : List Bool} (h : 0 < w.count true) :
    ∃ u v : List Bool, w = u ++ true :: v ∧ u.count true = 0 := by
  induction w with
  | nil => simp at h
  | cons b ws ih =>
    cases b
    · have h' : 0 < ws.count true := by simpa using h
      obtain ⟨u, v, rfl, hu⟩ := ih h'
      exact ⟨false :: u, v, rfl, by simp [hu]⟩
    · exact ⟨[], ws, rfl, rfl⟩

private def evenParityAtom : RegularExpression Bool :=
  RegularExpression.char false +
    RegularExpression.char true * (RegularExpression.char false).star *
      RegularExpression.char true

private theorem mem_matches'_evenParityAtom_iff (w : List Bool) :
    w ∈ evenParityAtom.matches' ↔
      w = [false] ∨ ∃ u : List Bool, w = true :: u ++ [true] ∧ u.count true = 0 := by
  simp only [evenParityAtom, RegularExpression.matches'_add, Language.mem_add,
    RegularExpression.matches'_char, RegularExpression.matches'_mul,
    Language.mem_mul, mem_matches'_star_char_false_iff]
  constructor
  · rintro (h | ⟨x, ⟨a, ha, u, hu, rfl⟩, b, hb, rfl⟩)
    · exact Or.inl h
    · have ha' : a = [true] := ha
      have hb' : b = [true] := hb
      subst ha'; subst hb'
      exact Or.inr ⟨u, by simp, hu⟩
  · rintro (rfl | ⟨u, rfl, hu⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨[true] ++ u, ⟨[true], rfl, u, hu, rfl⟩, [true], rfl, by simp⟩

private theorem mem_matches'_star_evenParityAtom_iff (w : List Bool) :
    w ∈ evenParityAtom.star.matches' ↔ Even (w.count true) := by
  let _ : DecidableEq Bool := inferInstance
  constructor
  · intro hmem
    rw [← RegularExpression.rmatch_iff_matches', RegularExpression.star_rmatch_iff] at hmem
    rcases hmem with ⟨S, rfl, hS⟩
    induction S with
    | nil => simp
    | cons t ts ih =>
      simp only [List.flatten_cons, List.count_append]
      have ht := (mem_matches'_evenParityAtom_iff t).mp
        ((RegularExpression.rmatch_iff_matches' _ _).mp (hS t (List.mem_cons_self ..)).2)
      have hts := ih (fun u hu ↦ hS u (List.mem_cons_of_mem _ hu))
      rcases ht with rfl | ⟨u, rfl, hu⟩
      · simpa using hts
      · simp only [List.count_cons_self, List.count_append, hu, zero_add, List.count_nil]
        rcases hts with ⟨k, hk⟩
        exact ⟨k + 1, by omega⟩
  · intro hev
    have hstrong : ∀ n : ℕ, ∀ v : List Bool, v.length ≤ n → Even (v.count true) →
        v ∈ evenParityAtom.star.matches' := by
      intro n
      induction n with
      | zero =>
        intro v hlen _
        have hv : v = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hlen)
        subst hv
        exact (nil_mem_matches'_iff_exprTerminates _).mpr
          (PaperLib.RegularExpression.ExprTerminates.star _)
      | succ n ih =>
        intro v hlen hev'
        cases v with
        | nil =>
          exact (nil_mem_matches'_iff_exprTerminates _).mpr
            (PaperLib.RegularExpression.ExprTerminates.star _)
        | cons b vs =>
          cases b
          · simp only [List.length_cons, Nat.succ_le_succ_iff] at hlen
            have hev_vs : Even (vs.count true) := by simpa using hev'
            have htail := ih vs hlen hev_vs
            have hhead : [false] ∈ evenParityAtom.matches' :=
              (mem_matches'_evenParityAtom_iff [false]).mpr (Or.inl rfl)
            rw [RegularExpression.matches'_star] at htail ⊢
            exact mem_kstar_of_cons_mul hhead htail
          · simp only [List.length_cons, Nat.succ_le_succ_iff] at hlen
            simp only [List.count_cons_self] at hev'
            have hpos : 0 < vs.count true := by
              rcases hev' with ⟨k, hk⟩; omega
            obtain ⟨u, v', rfl, hu⟩ := list_split_first_true hpos
            have hlen' : v'.length ≤ n := by
              simp only [List.length_append, List.length_cons] at hlen; omega
            have hev_v' : Even (v'.count true) := by
              simp only [List.count_append, hu, zero_add, List.count_cons_self] at hev'
              rcases hev' with ⟨k, hk⟩
              exact ⟨k - 1, by omega⟩
            have htail := ih v' hlen' hev_v'
            have hhead : true :: u ++ [true] ∈ evenParityAtom.matches' :=
              (mem_matches'_evenParityAtom_iff _).mpr (Or.inr ⟨u, rfl, hu⟩)
            rw [RegularExpression.matches'_star] at htail ⊢
            have hcat : true :: (u ++ true :: v') = (true :: u ++ [true]) ++ v' := by simp
            rw [hcat]
            exact mem_kstar_of_cons_mul hhead htail
    exact hstrong w.length w le_rfl hev

/-- `parityRegex` matches precisely the language accepted by `parityDFA`. -/
theorem parityRegex_matches'_eq_parityDFA_accepts :
    parityRegex.matches' = parityDFA.accepts := by
  ext w
  rw [FinDFA.mem_accepts_iff, evalBool_parityDFA_iff_odd_count]
  change w ∈ ((RegularExpression.char false).star * RegularExpression.char true *
      evenParityAtom.star).matches' ↔ Odd (w.count true)
  simp only [RegularExpression.matches'_mul, Language.mem_mul,
    RegularExpression.matches'_char,
    mem_matches'_star_char_false_iff, mem_matches'_star_evenParityAtom_iff]
  constructor
  · rintro ⟨x, ⟨u, hu, b, hb, rfl⟩, v, hv, rfl⟩
    have hb' : b = [true] := hb
    subst hb'
    simp only [List.count_append, hu, zero_add, List.count_cons_self, List.count_nil]
    rcases hv with ⟨k, hk⟩
    exact ⟨k, by omega⟩
  · intro hodd
    have hpos : 0 < w.count true := by rcases hodd with ⟨k, hk⟩; omega
    obtain ⟨u, v, rfl, hu⟩ := list_split_first_true hpos
    have hv : Even (v.count true) := by
      simp only [List.count_append, hu, zero_add, List.count_cons_self] at hodd
      rcases hodd with ⟨k, hk⟩
      exact ⟨k, by omega⟩
    exact ⟨u ++ [true], ⟨u, hu, [true], rfl, rfl⟩, v, hv, by simp⟩

/-- `parityDFA` has `2` states and `parityHankelMatrix` has exact rank `2` and `ε`-approximate
rank `2` for every `0 ≤ ε < 1 / 2`. -/
theorem parityDFA_hankel_rank_eq_two :
    parityDFA.stateCount = 2 ∧
      parityHankelMatrix.rank = 2 ∧
      (∀ ε : ℝ, 0 ≤ ε → ε < 1 / 2 → parityHankelMatrix.approxRank ε = 2) :=
  ⟨parityDFA_stateCount, parityHankelMatrix_rank_eq_two,
    fun _ h0 h12 ↦ parityHankelMatrix_approxRank_eq_two h0 h12⟩

/-- The right-linear Greibach grammar `finDFAToRightLinearGrammar parityDFA` derives
`[false, true, false]` in `3` steps and in no other step count. -/
theorem parityDFA_toRightLinear_derivesN_three :
    let gDFA := finDFAToRightLinearGrammar parityDFA
    DerivesN gDFA 3 [.nonterminal gDFA.initial] ([false, true, false].map .terminal) ∧
      (∀ n : ℕ, DerivesN gDFA n [.nonterminal gDFA.initial]
        ([false, true, false].map .terminal) → n = 3) := by
  intro gDFA
  have hdfa := finDFA_toRightLinear_isGreibachNormal parityDFA nil_notMem_parityDFA
  have hword : [false, true, false] ∈ parityDFA.accepts := by
    rw [FinDFA.mem_accepts_iff, evalBool_parityDFA_iff_odd_count]
    simp
  have hbound := greibachNormalForm_language_derivBound hdfa.2.2.1 [false, true, false]
  exact ⟨hbound.1.mp (hdfa.2.2.2.1.symm ▸ hword), hbound.2⟩

/-- The Antimirov right-linear grammar `antimirovToRightLinearGrammar parityRegex` is in
right-linear Greibach `2`-normal form and generates `parityDFA.accepts`. -/
theorem parityRegex_antimirov_toRightLinear_bridge :
    let gAnti := antimirovToRightLinearGrammar parityRegex
    IsRightLinearGNF gAnti ∧
      gAnti.IsGreibachTwoNormalForm ∧
      gAnti.language = parityDFA.accepts := by
  intro gAnti
  have hanti :=
    antimirov_toRightLinear_isGreibachNormal parityRegex not_exprTerminates_parityRegex
  exact ⟨hanti.1, hanti.2.1, hanti.2.2.2.1.trans parityRegex_matches'_eq_parityDFA_accepts⟩

end
end PaperLib.Computability.AntimirovGreibachRankInterop
