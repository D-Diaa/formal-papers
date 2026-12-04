module

public import PaperLib.Logic.Propositional.Basic
public import Mathlib.Combinatorics.Colex
public import Mathlib.Computability.Primrec.List
public import Mathlib.Computability.RE
public import Mathlib.Data.Finset.Fold

import Mathlib.Data.Finset.Sort
import TauCeti.Computability.Primrec.FiniteSet

/-!
# Propositional Formula Classes, Controlling Subsets, and Multi-Valued Positive Formulas
This module extends `PropositionalLogic.PropFormula` over natural-number variables `ℕ` with the
syntactic and semantic foundations of truth-table reducibility, Post's lattice, Degtev's
truth-table subclasses, and multi-valued positive formulas:
- **Variable support and false substitution**: `PropFormula.vars`, `eval_eq_of_eqOn_vars`,
  `PropFormula.substFalse`, `vars_substFalse`, `eval_substFalse`.
- **Post's lattice and Degtev classes**: `PropFormula.IsManyOne`, `PropFormula.IsConjunctive`,
  `PropFormula.IsDisjunctive`, `PropFormula.IsPositive` (`PropFormula.IsPositive.mono`),
  `PropFormula.IsLinear` (`PropFormula.linearSupport`, `IsLinear.eval_eq_xor_linearSupport`,
  `IsLinear.eval_flip`), `PropFormula.IsBTT` (`IsBTT.mono`, `IsBTT.substFalse`), and Degtev's
  syntactic implications.
- **Controlling variable subsets**: `PropFormula.Controls`, `exists_eval_eq_of_not_controls`,
  `PropFormula.instDecidablePredControls`,
  `PaperLib.Computability.computablePred_propFormulaControls`.
- **Multi-valued positive formulas**: `PaperLib.PropositionalLogic.FinFormula`, `FinFormula.eval`,
  `FinFormula.vars`, `FinFormula.IsPositive`, `FinFormula.IsPositive.mono`.
- **Effective Gödel encodings and primitive recursiveness**: `Denumerable` and `Primcodable`
  instances for `PropFormula ℕ` and `FinFormula k`, `Primrec` certificates for constructors,
  structural recursion, evaluation, `vars`, `substFalse`, and `linearSupport`, and separation
  witnesses across all formula classes.
-/

public section

namespace PaperLib.PropositionalLogic

open _root_.PropositionalLogic

/-! ### Variable sets, locality, and false substitution on `PropFormula ℕ` -/

section VariablesAndSubstitution

namespace PropFormula

open _root_.PropositionalLogic.PropFormula

/-- The finite set of variable indices occurring in `φ : PropFormula ℕ`. -/
@[expose] def vars : PropFormula ℕ → Finset ℕ
  | .var v => {v} | .top => ∅ | .bot => ∅
  | .neg φ => vars φ | .and φ ψ => vars φ ∪ vars ψ | .or φ ψ => vars φ ∪ vars ψ
/-- Definitional unfolding of `PropFormula.vars`. -/
lemma vars_def (φ : PropFormula ℕ) :
    vars φ = match φ with
      | .var v => {v} | .top => ∅ | .bot => ∅
      | .neg ψ => vars ψ | .and ψ χ => vars ψ ∪ vars χ
      | .or ψ χ => vars ψ ∪ vars χ := by cases φ <;> rfl
/-- Variable set of `PropFormula.var v`. -/
@[simp, grind =] lemma vars_var (v : ℕ) : vars (var v) = {v} := rfl
/-- Variable set of `PropFormula.top`. -/
@[simp, grind =] lemma vars_top : vars (top : PropFormula ℕ) = ∅ := rfl
/-- Variable set of `PropFormula.bot`. -/
@[simp, grind =] lemma vars_bot : vars (bot : PropFormula ℕ) = ∅ := rfl
/-- Variable set of `PropFormula.neg φ`. -/
@[simp, grind =] lemma vars_neg (φ : PropFormula ℕ) : vars (neg φ) = vars φ := rfl
/-- Variable set of `PropFormula.and φ ψ`. -/
@[simp, grind =] lemma vars_and (φ ψ : PropFormula ℕ) : vars (and φ ψ) = vars φ ∪ vars ψ := rfl
/-- Variable set of `PropFormula.or φ ψ`. -/
@[simp, grind =] lemma vars_or (φ ψ : PropFormula ℕ) : vars (or φ ψ) = vars φ ∪ vars ψ := rfl

end PropFormula

/-- Evaluation of `φ : PropFormula ℕ` depends only on `X` restricted to `PropFormula.vars φ`. -/
theorem eval_eq_of_eqOn_vars {φ : PropFormula ℕ} {X Y : ℕ → Bool}
    (h : ∀ v ∈ PropFormula.vars φ, X v = Y v) : eval X φ = eval Y φ := by
  induction φ with
  | var v => exact h v (Finset.mem_singleton_self v)
  | top | bot => rfl
  | neg ψ ih => exact congrArg (! ·) (ih fun v hv ↦ h v (by simpa using hv))
  | and ψ χ ihψ ihχ =>
    exact congrArg₂ (· && ·) (ihψ fun v hv ↦ h v (Finset.mem_union_left _ hv))
      (ihχ fun v hv ↦ h v (Finset.mem_union_right _ hv))
  | or ψ χ ihψ ihχ =>
    exact congrArg₂ (· || ·) (ihψ fun v hv ↦ h v (Finset.mem_union_left _ hv))
      (ihχ fun v hv ↦ h v (Finset.mem_union_right _ hv))

namespace PropFormula

open _root_.PropositionalLogic.PropFormula

/-- Substitute `.bot` (`false`) for every variable `v ∈ H` in `φ : PropFormula ℕ`. -/
@[expose] def substFalse (H : Finset ℕ) : PropFormula ℕ → PropFormula ℕ
  | .var v => if v ∈ H then .bot else .var v
  | .top => .top | .bot => .bot | .neg φ => .neg (substFalse H φ)
  | .and φ ψ => .and (substFalse H φ) (substFalse H ψ)
  | .or φ ψ => .or (substFalse H φ) (substFalse H ψ)
/-- Definitional unfolding of `PropFormula.substFalse`. -/
lemma substFalse_def (H : Finset ℕ) (φ : PropFormula ℕ) :
    substFalse H φ = match φ with
      | .var v => if v ∈ H then .bot else .var v
      | .top => .top | .bot => .bot | .neg ψ => .neg (substFalse H ψ)
      | .and ψ χ => .and (substFalse H ψ) (substFalse H χ)
      | .or ψ χ => .or (substFalse H ψ) (substFalse H χ) := by cases φ <;> rfl
/-- Substituting `false` on `H` replaces `.var v` by `.bot` iff `v ∈ H`. -/
@[simp, grind =] lemma substFalse_var (H : Finset ℕ) (v : ℕ) :
    substFalse H (var v) = if v ∈ H then bot else var v := rfl
/-- Substituting `false` on `H` fixes `.top`. -/
@[simp, grind =] lemma substFalse_top (H : Finset ℕ) :
    substFalse H (top : PropFormula ℕ) = top := rfl
/-- Substituting `false` on `H` fixes `.bot`. -/
@[simp, grind =] lemma substFalse_bot (H : Finset ℕ) :
    substFalse H (bot : PropFormula ℕ) = bot := rfl
/-- Substituting `false` on `H` commutes with `.neg`. -/
@[simp, grind =] lemma substFalse_neg (H : Finset ℕ) (φ : PropFormula ℕ) :
    substFalse H (neg φ) = neg (substFalse H φ) := rfl
/-- Substituting `false` on `H` distributes over `.and`. -/
@[simp, grind =] lemma substFalse_and (H : Finset ℕ) (φ ψ : PropFormula ℕ) :
    substFalse H (and φ ψ) = and (substFalse H φ) (substFalse H ψ) := rfl
/-- Substituting `false` on `H` distributes over `.or`. -/
@[simp, grind =] lemma substFalse_or (H : Finset ℕ) (φ ψ : PropFormula ℕ) :
    substFalse H (or φ ψ) = or (substFalse H φ) (substFalse H ψ) := rfl

end PropFormula

/-- Substituting `.bot` for variables in `H` removes `H` from `PropFormula.vars φ`. -/
theorem vars_substFalse (φ : PropFormula ℕ) (H : Finset ℕ) :
    PropFormula.vars (PropFormula.substFalse H φ) = PropFormula.vars φ \ H := by
  induction φ with
  | var v =>
    rw [PropFormula.substFalse_var]; split_ifs with h
    · rw [PropFormula.vars_bot, PropFormula.vars_var,
        Finset.sdiff_eq_empty_iff_subset.mpr (Finset.singleton_subset_iff.mpr h)]
    · rw [PropFormula.vars_var]; ext x; simp only [Finset.mem_singleton, Finset.mem_sdiff]
      exact ⟨fun hx ↦ ⟨hx, hx ▸ h⟩, fun ⟨hx, _⟩ ↦ hx⟩
  | top | bot => simp
  | neg ψ ih => simp [ih]
  | and ψ χ ihψ ihχ => simp [ihψ, ihχ, Finset.union_sdiff_distrib]
  | or ψ χ ihψ ihχ => simp [ihψ, ihχ, Finset.union_sdiff_distrib]
/-- Evaluating `PropFormula.substFalse H φ` under `X` forces variables in `H` to `false`. -/
theorem eval_substFalse (X : ℕ → Bool) (H : Finset ℕ) (φ : PropFormula ℕ) :
    eval X (PropFormula.substFalse H φ) = eval (fun v ↦ if v ∈ H then false else X v) φ := by
  induction φ with
  | var v => by_cases hv : v ∈ H <;> simp [hv]
  | top | bot => simp
  | neg ψ ih => simp [ih]
  | and ψ χ ihψ ihχ => simp [ihψ, ihχ]
  | or ψ χ ihψ ihχ => simp [ihψ, ihχ]

end VariablesAndSubstitution

/-! ### Post's lattice and Degtev formula classes -/

section FormulaClasses

namespace PropFormula

open _root_.PropositionalLogic.PropFormula

/-- Many-one formulas: single propositional variables `PropFormula.var v`. -/
@[expose] def IsManyOne (φ : PropFormula ℕ) : Prop := ∃ v, φ = .var v
/-- Definitional equality for `PropFormula.IsManyOne`. -/
lemma isManyOne_def (φ : PropFormula ℕ) : IsManyOne φ = (∃ v, φ = .var v) := rfl
/-- Unfolding equivalence for `PropFormula.IsManyOne`. -/
@[grind =]
theorem isManyOne_iff {φ : PropFormula ℕ} : IsManyOne φ ↔ ∃ v, φ = .var v := Iff.rfl
/-- Conjunctive formulas: positive conjunctions generated by variables and `.and`. -/
inductive IsConjunctive : PropFormula ℕ → Prop
  | var (v : ℕ) : IsConjunctive (.var v)
  | and {φ ψ : PropFormula ℕ} : IsConjunctive φ → IsConjunctive ψ → IsConjunctive (.and φ ψ)
/-- Structural characterization of `PropFormula.IsConjunctive`. -/
lemma isConjunctive_def (φ : PropFormula ℕ) :
    IsConjunctive φ ↔
      (∃ v, φ = .var v) ∨ ∃ ψ χ, φ = .and ψ χ ∧ IsConjunctive ψ ∧ IsConjunctive χ := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · cases h with
    | var v => exact Or.inl ⟨v, rfl⟩ | and hψ hχ => exact Or.inr ⟨_, _, rfl, hψ, hχ⟩
  · rintro (⟨v, rfl⟩ | ⟨ψ, χ, rfl, hψ, hχ⟩); exacts [.var v, .and hψ hχ]
/-- Every variable `PropFormula.var v` is conjunctive. -/
@[simp] theorem isConjunctive_var (v : ℕ) : IsConjunctive (var v) := .var v
/-- `PropFormula.top` is not conjunctive. -/
@[simp] theorem not_isConjunctive_top : ¬ IsConjunctive (top : PropFormula ℕ) := by rintro ⟨⟩
/-- `PropFormula.bot` is not conjunctive. -/
@[simp] theorem not_isConjunctive_bot : ¬ IsConjunctive (bot : PropFormula ℕ) := by rintro ⟨⟩
/-- No negation `.neg φ` is conjunctive. -/
@[simp] theorem not_isConjunctive_neg (φ : PropFormula ℕ) : ¬ IsConjunctive (neg φ) := by rintro ⟨⟩
/-- A conjunction `.and φ ψ` is conjunctive iff both conjuncts are conjunctive. -/
@[simp, grind =] theorem isConjunctive_and {φ ψ : PropFormula ℕ} :
    IsConjunctive (and φ ψ) ↔ IsConjunctive φ ∧ IsConjunctive ψ :=
  ⟨fun h ↦ by cases h with | and hφ hψ => exact ⟨hφ, hψ⟩, fun ⟨hφ, hψ⟩ ↦ .and hφ hψ⟩
/-- No disjunction `.or φ ψ` is conjunctive. -/
@[simp] theorem not_isConjunctive_or (φ ψ : PropFormula ℕ) :
    ¬ IsConjunctive (or φ ψ) := by rintro ⟨⟩
/-- Disjunctive formulas: positive disjunctions generated by variables and `.or`. -/
inductive IsDisjunctive : PropFormula ℕ → Prop
  | var (v : ℕ) : IsDisjunctive (.var v)
  | or {φ ψ : PropFormula ℕ} : IsDisjunctive φ → IsDisjunctive ψ → IsDisjunctive (.or φ ψ)
/-- Structural characterization of `PropFormula.IsDisjunctive`. -/
lemma isDisjunctive_def (φ : PropFormula ℕ) :
    IsDisjunctive φ ↔
      (∃ v, φ = .var v) ∨ ∃ ψ χ, φ = .or ψ χ ∧ IsDisjunctive ψ ∧ IsDisjunctive χ := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · cases h with
    | var v => exact Or.inl ⟨v, rfl⟩ | or hψ hχ => exact Or.inr ⟨_, _, rfl, hψ, hχ⟩
  · rintro (⟨v, rfl⟩ | ⟨ψ, χ, rfl, hψ, hχ⟩); exacts [.var v, .or hψ hχ]
/-- Every variable `PropFormula.var v` is disjunctive. -/
@[simp] theorem isDisjunctive_var (v : ℕ) : IsDisjunctive (var v) := .var v
/-- `PropFormula.top` is not disjunctive. -/
@[simp] theorem not_isDisjunctive_top : ¬ IsDisjunctive (top : PropFormula ℕ) := by rintro ⟨⟩
/-- `PropFormula.bot` is not disjunctive. -/
@[simp] theorem not_isDisjunctive_bot : ¬ IsDisjunctive (bot : PropFormula ℕ) := by rintro ⟨⟩
/-- No negation `.neg φ` is disjunctive. -/
@[simp] theorem not_isDisjunctive_neg (φ : PropFormula ℕ) : ¬ IsDisjunctive (neg φ) := by rintro ⟨⟩
/-- No conjunction `.and φ ψ` is disjunctive. -/
@[simp] theorem not_isDisjunctive_and (φ ψ : PropFormula ℕ) :
    ¬ IsDisjunctive (and φ ψ) := by rintro ⟨⟩
/-- A disjunction `.or φ ψ` is disjunctive iff both disjuncts are disjunctive. -/
@[simp, grind =] theorem isDisjunctive_or {φ ψ : PropFormula ℕ} :
    IsDisjunctive (or φ ψ) ↔ IsDisjunctive φ ∧ IsDisjunctive ψ :=
  ⟨fun h ↦ by cases h with | or hφ hψ => exact ⟨hφ, hψ⟩, fun ⟨hφ, hψ⟩ ↦ .or hφ hψ⟩
/-- Positive formulas: negation-free and constant-free formulas built from variables, `.and`, and
`.or`. -/
inductive IsPositive : PropFormula ℕ → Prop
  | var (v : ℕ) : IsPositive (.var v)
  | and {φ ψ : PropFormula ℕ} : IsPositive φ → IsPositive ψ → IsPositive (.and φ ψ)
  | or {φ ψ : PropFormula ℕ} : IsPositive φ → IsPositive ψ → IsPositive (.or φ ψ)
/-- Structural characterization of `PropFormula.IsPositive`. -/
lemma isPositive_def (φ : PropFormula ℕ) :
    IsPositive φ ↔
      (∃ v, φ = .var v) ∨ (∃ ψ χ, φ = .and ψ χ ∧ IsPositive ψ ∧ IsPositive χ) ∨
        (∃ ψ χ, φ = .or ψ χ ∧ IsPositive ψ ∧ IsPositive χ) := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · cases h with
    | var v => exact Or.inl ⟨v, rfl⟩
    | and hψ hχ => exact Or.inr (Or.inl ⟨_, _, rfl, hψ, hχ⟩)
    | or hψ hχ => exact Or.inr (Or.inr ⟨_, _, rfl, hψ, hχ⟩)
  · rintro (⟨v, rfl⟩ | ⟨ψ, χ, rfl, hψ, hχ⟩ | ⟨ψ, χ, rfl, hψ, hχ⟩)
    exacts [.var v, .and hψ hχ, .or hψ hχ]
/-- Every variable `PropFormula.var v` is positive. -/
@[simp] theorem isPositive_var (v : ℕ) : IsPositive (var v) := .var v
/-- `PropFormula.top` is not positive. -/
@[simp] theorem not_isPositive_top : ¬ IsPositive (top : PropFormula ℕ) := by rintro ⟨⟩
/-- `PropFormula.bot` is not positive. -/
@[simp] theorem not_isPositive_bot : ¬ IsPositive (bot : PropFormula ℕ) := by rintro ⟨⟩
/-- No negation `.neg φ` is positive. -/
@[simp] theorem not_isPositive_neg (φ : PropFormula ℕ) : ¬ IsPositive (neg φ) := by rintro ⟨⟩
/-- A conjunction `.and φ ψ` is positive iff both conjuncts are positive. -/
@[simp, grind =] theorem isPositive_and {φ ψ : PropFormula ℕ} :
    IsPositive (and φ ψ) ↔ IsPositive φ ∧ IsPositive ψ :=
  ⟨fun h ↦ by cases h with | and hφ hψ => exact ⟨hφ, hψ⟩, fun ⟨hφ, hψ⟩ ↦ .and hφ hψ⟩
/-- A disjunction `.or φ ψ` is positive iff both disjuncts are positive. -/
@[simp, grind =] theorem isPositive_or {φ ψ : PropFormula ℕ} :
    IsPositive (or φ ψ) ↔ IsPositive φ ∧ IsPositive ψ :=
  ⟨fun h ↦ by cases h with | or hφ hψ => exact ⟨hφ, hψ⟩, fun ⟨hφ, hψ⟩ ↦ .or hφ hψ⟩

end PropFormula

private lemma bool_and_le_and {a₁ a₂ b₁ b₂ : Bool} (h₁ : a₁ ≤ b₁) (h₂ : a₂ ≤ b₂) :
    (a₁ && a₂) ≤ (b₁ && b₂) := by cases a₁ <;> cases a₂ <;> cases b₁ <;> cases b₂ <;> simp_all
private lemma bool_or_le_or {a₁ a₂ b₁ b₂ : Bool} (h₁ : a₁ ≤ b₁) (h₂ : a₂ ≤ b₂) :
    (a₁ || a₂) ≤ (b₁ || b₂) := by cases a₁ <;> cases a₂ <;> cases b₁ <;> cases b₂ <;> simp_all
/-- Monotonicity of positive formulas: if `PropFormula.IsPositive φ` and `∀ v, X v ≤ Y v`, then
`eval X φ ≤ eval Y φ`. -/
theorem PropFormula.IsPositive.mono {φ : PropFormula ℕ} (hφ : PropFormula.IsPositive φ)
    {X Y : ℕ → Bool} (hXY : ∀ v, X v ≤ Y v) : eval X φ ≤ eval Y φ := by
  induction hφ with
  | var v => exact hXY v
  | and _ _ ihψ ihχ => simp only [eval_and]; exact bool_and_le_and ihψ ihχ
  | or _ _ ihψ ihχ => simp only [eval_or]; exact bool_or_le_or ihψ ihχ
/-- Every positive formula evaluates to `false` under the all-`false` assignment. -/
theorem PropFormula.IsPositive.eval_false {φ : PropFormula ℕ} (hφ : PropFormula.IsPositive φ) :
    eval (fun _ ↦ false) φ = false := by induction hφ <;> simp [*]
/-- Every positive formula evaluates to `true` under the all-`true` assignment. -/
theorem PropFormula.IsPositive.eval_true {φ : PropFormula ℕ} (hφ : PropFormula.IsPositive φ) :
    eval (fun _ ↦ true) φ = true := by induction hφ <;> simp [*]
/-- Boolean `xor` is commutative. -/
scoped instance instCommutativeXor : Std.Commutative (xor : Bool → Bool → Bool) :=
  ⟨Bool.xor_comm⟩
/-- Boolean `xor` is associative. -/
scoped instance instAssociativeXor : Std.Associative (xor : Bool → Bool → Bool) :=
  ⟨Bool.xor_assoc⟩
/-- Linear (affine Boolean) formulas: formulas whose truth table is an affine XOR sum
`c ⊕ ⨁_{v ∈ S} X v` over a subset `S ⊆ PropFormula.vars φ`. -/
@[expose] def PropFormula.IsLinear (φ : PropFormula ℕ) : Prop :=
  ∃ (c : Bool) (S : Finset ℕ),
    S ⊆ PropFormula.vars φ ∧ ∀ X, eval X φ = xor c (S.fold xor false X)
/-- Definitional equality for `PropFormula.IsLinear`. -/
lemma PropFormula.isLinear_def (φ : PropFormula ℕ) :
    PropFormula.IsLinear φ =
      ∃ (c : Bool) (S : Finset ℕ),
        S ⊆ PropFormula.vars φ ∧ ∀ X, eval X φ = xor c (S.fold xor false X) := rfl
/-- Unfolding equivalence for `PropFormula.IsLinear`. -/
theorem PropFormula.isLinear_iff {φ : PropFormula ℕ} :
    PropFormula.IsLinear φ ↔
      ∃ (c : Bool) (S : Finset ℕ),
        S ⊆ PropFormula.vars φ ∧ ∀ X, eval X φ = xor c (S.fold xor false X) := Iff.rfl
/-- The computable linear support of `φ : PropFormula ℕ`. -/
@[expose] def PropFormula.linearSupport (φ : PropFormula ℕ) : Finset ℕ :=
  (PropFormula.vars φ).filter fun v ↦ eval (fun k ↦ decide (k = v)) φ != eval (fun _ ↦ false) φ
/-- Definitional equality for `PropFormula.linearSupport`. -/
lemma PropFormula.linearSupport_def (φ : PropFormula ℕ) :
    PropFormula.linearSupport φ =
      (PropFormula.vars φ).filter fun v ↦
        eval (fun k ↦ decide (k = v)) φ != eval (fun _ ↦ false) φ := rfl
/-- Membership characterization for `PropFormula.linearSupport`. -/
@[simp, grind =] theorem PropFormula.mem_linearSupport_iff {φ : PropFormula ℕ} {v : ℕ} :
    v ∈ PropFormula.linearSupport φ ↔
      v ∈ PropFormula.vars φ ∧ eval (fun k ↦ decide (k = v)) φ ≠ eval (fun _ ↦ false) φ := by
  simp [PropFormula.linearSupport, bne_iff_ne]
private lemma finset_fold_xor_const_false (S : Finset ℕ) :
    S.fold xor false (fun _ ↦ false) = false := by
  induction S using Finset.induction_on with
  | empty => rfl | insert a s ha ih => rw [Finset.fold_insert ha, ih]; rfl
private lemma finset_fold_xor_decide_eq (S : Finset ℕ) (v : ℕ) :
    S.fold xor false (fun k ↦ decide (k = v)) = decide (v ∈ S) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.fold_insert ha, ih]
    by_cases hav : a = v
    · subst hav; simp [ha]
    · simp [decide_eq_false hav, Ne.symm hav]
private lemma finset_fold_xor_flip (S : Finset ℕ) {v : ℕ} (hv : v ∈ S)
    {X Y : ℕ → Bool} (h_ne : ∀ k, k ≠ v → Y k = X k) (h_at : Y v = !(X v)) :
    S.fold xor false Y = !(S.fold xor false X) := by
  rw [← Finset.insert_erase hv]; have hnot : v ∉ S.erase v := Finset.notMem_erase v S
  rw [Finset.fold_insert hnot, Finset.fold_insert hnot,
    Finset.fold_congr fun k hk ↦ h_ne k (Finset.ne_of_mem_erase hk), h_at]
  cases X v <;> cases (S.erase v).fold xor false X <;> rfl
/-- Canonical affine representation of a linear formula via `eval (fun _ ↦ false) φ` and
`PropFormula.linearSupport φ`. -/
theorem PropFormula.IsLinear.eval_eq_xor_linearSupport {φ : PropFormula ℕ}
    (hφ : PropFormula.IsLinear φ) (X : ℕ → Bool) :
    eval X φ =
      xor (eval (fun _ ↦ false) φ) ((PropFormula.linearSupport φ).fold xor false X) := by
  rcases hφ with ⟨c, S, hSsub, hS⟩
  have hc : eval (fun _ ↦ false) φ = c := by rw [hS, finset_fold_xor_const_false]; cases c <;> rfl
  have hsupp : S = PropFormula.linearSupport φ := by
    ext v; rw [PropFormula.mem_linearSupport_iff, hc, hS, finset_fold_xor_decide_eq]
    refine ⟨fun hv ↦ ⟨hSsub hv, ?_⟩, fun ⟨_, hne⟩ ↦ ?_⟩
    · simp only [hv, decide_true]; cases c <;> decide
    · by_contra hv; rw [decide_eq_false hv] at hne; exact hne (by cases c <;> rfl)
  rw [hc, ← hsupp, hS X]
/-- Generalized flip sensitivity for linear formulas: if `PropFormula.IsLinear φ` and
`v ∈ PropFormula.linearSupport φ`, then any assignment agreeing with `X` away from `v` and taking
`!(X v)` at `v` flips `eval X φ`. -/
theorem PropFormula.IsLinear.eval_flip_of_eq {φ : PropFormula ℕ} (hφ : PropFormula.IsLinear φ)
    {v : ℕ} (hv : v ∈ PropFormula.linearSupport φ) {X Y : ℕ → Bool}
    (h_ne : ∀ k, k ≠ v → Y k = X k) (h_at : Y v = !(X v)) :
    eval Y φ = !(eval X φ) := by
  rw [hφ.eval_eq_xor_linearSupport Y, hφ.eval_eq_xor_linearSupport X,
    finset_fold_xor_flip (PropFormula.linearSupport φ) hv h_ne h_at]
  generalize (PropFormula.linearSupport φ).fold xor false X = b
  cases eval (fun _ ↦ false) φ <;> cases b <;> rfl
/-- Flip sensitivity for linear formulas using `Function.update`: flipping `X v` at
`v ∈ PropFormula.linearSupport φ` flips `eval X φ`. -/
theorem PropFormula.IsLinear.eval_flip {φ : PropFormula ℕ} (hφ : PropFormula.IsLinear φ)
    {v : ℕ} (hv : v ∈ PropFormula.linearSupport φ) (X : ℕ → Bool) :
    eval (Function.update X v (!X v)) φ = !(eval X φ) :=
  hφ.eval_flip_of_eq hv (fun _ hk ↦ Function.update_of_ne hk _ _) (Function.update_self _ _ _)
/-- Flip sensitivity for linear formulas using conditional update: flipping `X v` at
`v ∈ PropFormula.linearSupport φ` flips `eval X φ`. -/
theorem PropFormula.IsLinear.eval_flip_ite {φ : PropFormula ℕ} (hφ : PropFormula.IsLinear φ)
    {v : ℕ} (hv : v ∈ PropFormula.linearSupport φ) (X : ℕ → Bool) :
    eval (fun k ↦ if k = v then !X k else X k) φ = !(eval X φ) :=
  hφ.eval_flip_of_eq hv (fun _ hk ↦ ite_eq_right (fun h ↦ absurd h hk)) (by simp)
/-- Bounded truth-table formulas of norm `≤ c`: formulas with `(PropFormula.vars φ).card ≤ c`. -/
@[expose] def PropFormula.IsBTT (c : ℕ) (φ : PropFormula ℕ) : Prop :=
  (PropFormula.vars φ).card ≤ c
/-- Definitional equality for `PropFormula.IsBTT`. -/
lemma PropFormula.isBTT_def (c : ℕ) (φ : PropFormula ℕ) :
    PropFormula.IsBTT c φ = ((PropFormula.vars φ).card ≤ c) := rfl
/-- Unfolding equivalence for `PropFormula.IsBTT`. -/
@[simp, grind =]
theorem PropFormula.isBTT_iff {c : ℕ} {φ : PropFormula ℕ} :
    PropFormula.IsBTT c φ ↔ (PropFormula.vars φ).card ≤ c := Iff.rfl
/-- Norm monotonicity for bounded truth-table formulas:
`IsBTT c` implies `IsBTT d` for `c ≤ d`. -/
theorem PropFormula.IsBTT.mono {c d : ℕ} (hcd : c ≤ d) {φ : PropFormula ℕ}
    (hφ : PropFormula.IsBTT c φ) : PropFormula.IsBTT d φ := hφ.trans hcd
/-- Substituting `false` on a set `H` intersecting `PropFormula.vars φ` reduces `IsBTT (c + 1)`
to `IsBTT c`. -/
theorem PropFormula.IsBTT.substFalse {c : ℕ} {φ : PropFormula ℕ} {H : Finset ℕ}
    (hne : (PropFormula.vars φ ∩ H).Nonempty) (hφ : PropFormula.IsBTT (c + 1) φ) :
    PropFormula.IsBTT c (PropFormula.substFalse H φ) := by
  rw [PropFormula.isBTT_iff, vars_substFalse]
  rcases hne with ⟨v, hv⟩; rw [Finset.mem_inter] at hv
  have hcard : (PropFormula.vars φ \ H).card ≤ ((PropFormula.vars φ).erase v).card :=
    Finset.card_le_card fun w hw ↦ by
      rw [Finset.mem_sdiff] at hw
      exact Finset.mem_erase.mpr ⟨fun hweq ↦ hw.2 (hweq ▸ hv.2), hw.1⟩
  rw [Finset.card_erase_of_mem hv.1] at hcard; have hle : (PropFormula.vars φ).card ≤ c + 1 := hφ
  omega

/-! #### Degtev syntactic implications -/

/-- Every many-one formula is conjunctive. -/
theorem PropFormula.IsManyOne.isConjunctive {φ : PropFormula ℕ} (h : PropFormula.IsManyOne φ) :
    PropFormula.IsConjunctive φ := by rcases h with ⟨v, rfl⟩; exact .var v
/-- Every many-one formula is disjunctive. -/
theorem PropFormula.IsManyOne.isDisjunctive {φ : PropFormula ℕ} (h : PropFormula.IsManyOne φ) :
    PropFormula.IsDisjunctive φ := by rcases h with ⟨v, rfl⟩; exact .var v
/-- Every conjunctive formula is positive. -/
theorem PropFormula.IsConjunctive.isPositive {φ : PropFormula ℕ}
    (h : PropFormula.IsConjunctive φ) : PropFormula.IsPositive φ := by
  induction h with | var v => exact .var v | and _ _ ih₁ ih₂ => exact .and ih₁ ih₂
/-- Every disjunctive formula is positive. -/
theorem PropFormula.IsDisjunctive.isPositive {φ : PropFormula ℕ}
    (h : PropFormula.IsDisjunctive φ) : PropFormula.IsPositive φ := by
  induction h with | var v => exact .var v | or _ _ ih₁ ih₂ => exact .or ih₁ ih₂
/-- Every many-one formula is a `1`-bounded truth-table formula (`IsBTT 1`). -/
theorem PropFormula.IsManyOne.isBTT_one {φ : PropFormula ℕ} (h : PropFormula.IsManyOne φ) :
    PropFormula.IsBTT 1 φ := by rcases h with ⟨v, rfl⟩; simp
/-- Every `1`-bounded truth-table formula (`IsBTT 1`) is linear. -/
theorem PropFormula.IsBTT.isLinear_of_le_one {φ : PropFormula ℕ} (h : PropFormula.IsBTT 1 φ) :
    PropFormula.IsLinear φ := by
  rw [PropFormula.isBTT_iff] at h
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h with h0 | h1
  · rw [Finset.card_eq_zero] at h0
    refine ⟨eval (fun _ ↦ false) φ, ∅, Finset.empty_subset _, fun X ↦ ?_⟩
    rw [Finset.fold_empty,
      eval_eq_of_eqOn_vars (X := X) (Y := fun _ ↦ false) fun v hv ↦ by simp [h0] at hv]
    cases eval (fun _ ↦ false) φ <;> rfl
  · obtain ⟨v, hv⟩ := Finset.card_eq_one.mp h1
    let X₀ : ℕ → Bool := fun _ ↦ false; let X₁ : ℕ → Bool := fun k ↦ decide (k = v)
    have hX : ∀ X : ℕ → Bool, eval X φ = if X v then eval X₁ φ else eval X₀ φ := fun X ↦ by
      cases hXv : X v <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
        · apply eval_eq_of_eqOn_vars; intro w hw
          rw [hv, Finset.mem_singleton] at hw; subst hw; simp [X₀, X₁, hXv]
    refine ⟨eval X₀ φ, if eval X₀ φ != eval X₁ φ then {v} else ∅,
      by split_ifs <;> simp [hv], fun X ↦ ?_⟩
    rw [hX X]; cases h0 : eval X₀ φ <;> cases h1 : eval X₁ φ <;> cases hXv : X v <;> simp [hXv]
/-- Every many-one formula is linear. -/
theorem PropFormula.IsManyOne.isLinear {φ : PropFormula ℕ} (h : PropFormula.IsManyOne φ) :
    PropFormula.IsLinear φ := h.isBTT_one.isLinear_of_le_one

end FormulaClasses

/-! ### Controlling variable subsets -/

section ControllingSubsets

/-- A finite variable set `C : Finset ℕ` *controls* `φ : PropFormula ℕ` if some partial assignment
`a` on `C` determines `eval X φ` for all total assignments `X` agreeing with `a` on `C`. -/
@[expose] def PropFormula.Controls (φ : PropFormula ℕ) (C : Finset ℕ) : Prop :=
  ∃ a : ℕ → Bool, ∀ X Y : ℕ → Bool,
    (∀ v ∈ C, X v = a v) → (∀ v ∈ C, Y v = a v) → eval X φ = eval Y φ
/-- Definitional equality for `PropFormula.Controls`. -/
lemma PropFormula.controls_def (φ : PropFormula ℕ) (C : Finset ℕ) :
    PropFormula.Controls φ C =
      (∃ a : ℕ → Bool, ∀ X Y : ℕ → Bool,
        (∀ v ∈ C, X v = a v) → (∀ v ∈ C, Y v = a v) → eval X φ = eval Y φ) := rfl
/-- Unfolding equivalence for `PropFormula.Controls`. -/
theorem PropFormula.controls_iff {φ : PropFormula ℕ} {C : Finset ℕ} :
    PropFormula.Controls φ C ↔
      ∃ a : ℕ → Bool, ∀ X Y : ℕ → Bool,
        (∀ v ∈ C, X v = a v) → (∀ v ∈ C, Y v = a v) → eval X φ = eval Y φ := Iff.rfl
/-- If `C` does not control `φ`, then every assignment `X₀` can be modified outside `C` to make
`φ` evaluate to any prescribed Boolean truth value `b`. -/
theorem exists_eval_eq_of_not_controls {φ : PropFormula ℕ} {C : Finset ℕ}
    (h : ¬ PropFormula.Controls φ C) (X₀ : ℕ → Bool) (b : Bool) :
    ∃ X : ℕ → Bool, (∀ v ∈ C, X v = X₀ v) ∧ eval X φ = b := by
  rw [PropFormula.controls_iff] at h; push Not at h; obtain ⟨X, Y, hX, hY, hne⟩ := h X₀
  cases hb : b <;> cases h1 : eval X φ <;> cases h2 : eval Y φ <;>
    first | exact ⟨X, hX, h1⟩ | exact ⟨Y, hY, h2⟩ | exact absurd (h1.trans h2.symm) hne
private lemma eval_indicator_union_eq {φ : PropFormula ℕ} {C A B : Finset ℕ}
    (hA : A ⊆ C ∩ PropFormula.vars φ) (hB : B ⊆ PropFormula.vars φ \ C) (X : ℕ → Bool)
    (hXC : ∀ v ∈ C ∩ PropFormula.vars φ, X v = decide (v ∈ A))
    (hXO : ∀ v ∈ PropFormula.vars φ \ C, X v = decide (v ∈ B)) :
    eval (fun v ↦ decide (v ∈ A ∪ B)) φ = eval X φ := by
  apply eval_eq_of_eqOn_vars; intro v hv
  by_cases hvC : v ∈ C
  · have hvNotB : v ∉ B := fun hvB ↦ (Finset.mem_sdiff.mp (hB hvB)).2 hvC
    rw [hXC v (Finset.mem_inter.mpr ⟨hvC, hv⟩)]; by_cases hvA : v ∈ A <;> simp [hvA, hvNotB]
  · have hvNotA : v ∉ A := fun hvA ↦ hvC (Finset.mem_inter.mp (hA hvA)).1
    rw [hXO v (Finset.mem_sdiff.mpr ⟨hv, hvC⟩)]; by_cases hvB : v ∈ B <;> simp [hvNotA, hvB]
/-- Finite powerset characterization of `PropFormula.Controls`. -/
theorem PropFormula.controls_iff_powerset (φ : PropFormula ℕ) (C : Finset ℕ) :
    PropFormula.Controls φ C ↔
      ∃ A ∈ (C ∩ PropFormula.vars φ).powerset,
        ∀ B₁ ∈ (PropFormula.vars φ \ C).powerset, ∀ B₂ ∈ (PropFormula.vars φ \ C).powerset,
          eval (fun v ↦ decide (v ∈ A ∪ B₁)) φ = eval (fun v ↦ decide (v ∈ A ∪ B₂)) φ := by
  refine ⟨fun ⟨a, ha⟩ ↦ ?_, fun ⟨A, hA, hB⟩ ↦ ?_⟩
  · let A : Finset ℕ := (C ∩ PropFormula.vars φ).filter fun v ↦ a v = true
    have hAsub : A ⊆ C ∩ PropFormula.vars φ := Finset.filter_subset _ _
    have hX : ∀ B ⊆ PropFormula.vars φ \ C, eval (fun v ↦ decide (v ∈ A ∪ B)) φ =
        eval (fun v ↦ if v ∈ C then a v else decide (v ∈ B)) φ := fun B hB ↦
      eval_indicator_union_eq hAsub hB _
        (fun v hv ↦ by
          simp only [A, Finset.mem_filter, hv, true_and, (Finset.mem_inter.mp hv).1, ↓reduceIte]
          cases a v <;> rfl)
        (fun v hv ↦ by simp [(Finset.mem_sdiff.mp hv).2])
    refine ⟨A, Finset.mem_powerset.mpr hAsub, fun B₁ hB₁ B₂ hB₂ ↦ ?_⟩
    rw [Finset.mem_powerset] at hB₁ hB₂; rw [hX B₁ hB₁, hX B₂ hB₂]
    exact ha _ _ (fun v hv ↦ by split_ifs; rfl) (fun v hv ↦ by split_ifs; rfl)
  · rw [Finset.mem_powerset] at hA
    refine ⟨fun v ↦ decide (v ∈ A), fun X Y hX hY ↦ ?_⟩
    have hXY : ∀ Z : ℕ → Bool, (∀ v ∈ C, Z v = decide (v ∈ A)) →
        eval (fun v ↦ decide (v ∈ A ∪ ((PropFormula.vars φ \ C).filter fun v ↦ Z v = true))) φ =
          eval Z φ := fun Z hZ ↦
      eval_indicator_union_eq hA (Finset.filter_subset _ _) Z
        (fun v hv ↦ hZ v (Finset.mem_inter.mp hv).1)
        (fun v hv ↦ by simp only [Finset.mem_filter, hv, true_and]; cases Z v <;> rfl)
    rw [← hXY X hX, ← hXY Y hY]
    exact hB _ (Finset.mem_powerset.mpr (Finset.filter_subset _ _))
      _ (Finset.mem_powerset.mpr (Finset.filter_subset _ _))
/-- Constructive decidability of `PropFormula.Controls φ` via finite powerset search. -/
instance PropFormula.instDecidablePredControls (φ : PropFormula ℕ) :
    DecidablePred (PropFormula.Controls φ) :=
  fun C ↦ decidable_of_iff _ (PropFormula.controls_iff_powerset φ C).symm

end ControllingSubsets

/-! ### Multi-valued positive formulas over `Fin k` -/

section MultiValuedFormulas

/-- Multi-valued lattice formulas over `Fin k` built from `var`, `const`, `max`, and `min`. -/
inductive FinFormula (k : ℕ) : Type
  | var : ℕ → FinFormula k | const : Fin k → FinFormula k
  | max : FinFormula k → FinFormula k → FinFormula k
  | min : FinFormula k → FinFormula k → FinFormula k
  deriving DecidableEq

namespace FinFormula

/-- Default multi-valued formula `FinFormula.var 0`. -/
instance instInhabited (k : ℕ) : Inhabited (FinFormula k) := ⟨.var 0⟩
/-- Every `FinFormula k` is nontrivial (`var 0 ≠ var 1`). -/
instance instNontrivial (k : ℕ) : Nontrivial (FinFormula k) := ⟨⟨.var 0, .var 1, nofun⟩⟩
/-- Evaluation of `φ : FinFormula k` under an assignment `X : ℕ → Fin k`. -/
@[expose] def eval {k : ℕ} (X : ℕ → Fin k) : FinFormula k → Fin k
  | .var v => X v | .const c => c
  | .max φ ψ => Max.max (eval X φ) (eval X ψ) | .min φ ψ => Min.min (eval X φ) (eval X ψ)
/-- Definitional unfolding of `FinFormula.eval`. -/
lemma eval_def {k : ℕ} (X : ℕ → Fin k) (φ : FinFormula k) :
    φ.eval X = match φ with
      | .var v => X v | .const c => c
      | .max ψ χ => Max.max (ψ.eval X) (χ.eval X)
      | .min ψ χ => Min.min (ψ.eval X) (χ.eval X) := by cases φ <;> rfl
/-- Evaluation of `FinFormula.var v`. -/
@[simp, grind =] lemma eval_var {k : ℕ} (X : ℕ → Fin k) (v : ℕ) : (var v).eval X = X v := rfl
/-- Evaluation of `FinFormula.const c`. -/
@[simp, grind =] lemma eval_const {k : ℕ} (X : ℕ → Fin k) (c : Fin k) : (const c).eval X = c := rfl
/-- Evaluation of `FinFormula.max φ ψ`. -/
@[simp, grind =] lemma eval_max {k : ℕ} (X : ℕ → Fin k) (φ ψ : FinFormula k) :
    (max φ ψ).eval X = Max.max (φ.eval X) (ψ.eval X) := rfl
/-- Evaluation of `FinFormula.min φ ψ`. -/
@[simp, grind =] lemma eval_min {k : ℕ} (X : ℕ → Fin k) (φ ψ : FinFormula k) :
    (min φ ψ).eval X = Min.min (φ.eval X) (ψ.eval X) := rfl
/-- Finite variable set of `φ : FinFormula k`. -/
@[expose] def vars {k : ℕ} : FinFormula k → Finset ℕ
  | .var v => {v} | .const _ => ∅ | .max φ ψ => φ.vars ∪ ψ.vars | .min φ ψ => φ.vars ∪ ψ.vars
/-- Definitional unfolding of `FinFormula.vars`. -/
lemma vars_def {k : ℕ} (φ : FinFormula k) :
    φ.vars = match φ with
      | .var v => {v} | .const _ => ∅
      | .max ψ χ => ψ.vars ∪ χ.vars | .min ψ χ => ψ.vars ∪ χ.vars := by cases φ <;> rfl
/-- Variable set of `FinFormula.var v`. -/
@[simp, grind =] lemma vars_var {k : ℕ} (v : ℕ) : (var v : FinFormula k).vars = {v} := rfl
/-- Variable set of `FinFormula.const c`. -/
@[simp, grind =] lemma vars_const {k : ℕ} (c : Fin k) : (const c).vars = ∅ := rfl
/-- Variable set of `FinFormula.max φ ψ`. -/
@[simp, grind =] lemma vars_max {k : ℕ} (φ ψ : FinFormula k) :
    (max φ ψ).vars = φ.vars ∪ ψ.vars := rfl
/-- Variable set of `FinFormula.min φ ψ`. -/
@[simp, grind =] lemma vars_min {k : ℕ} (φ ψ : FinFormula k) :
    (min φ ψ).vars = φ.vars ∪ ψ.vars := rfl
/-- Evaluation of `φ : FinFormula k` depends only on `X` restricted to `φ.vars`. -/
theorem eval_eq_of_eqOn_vars {k : ℕ} {φ : FinFormula k} {X Y : ℕ → Fin k}
    (h : ∀ v ∈ φ.vars, X v = Y v) : φ.eval X = φ.eval Y := by
  induction φ with
  | var v => exact h v (Finset.mem_singleton_self v)
  | const _ => rfl
  | max ψ χ ihψ ihχ =>
    exact congrArg₂ Max.max (ihψ fun v hv ↦ h v (Finset.mem_union_left _ hv))
      (ihχ fun v hv ↦ h v (Finset.mem_union_right _ hv))
  | min ψ χ ihψ ihχ =>
    exact congrArg₂ Min.min (ihψ fun v hv ↦ h v (Finset.mem_union_left _ hv))
      (ihχ fun v hv ↦ h v (Finset.mem_union_right _ hv))
/-- Positive (constant-free) multi-valued formulas built from `var`, `max`, and `min`. -/
inductive IsPositive {k : ℕ} : FinFormula k → Prop
  | var (v : ℕ) : IsPositive (.var v)
  | max {φ ψ : FinFormula k} : IsPositive φ → IsPositive ψ → IsPositive (.max φ ψ)
  | min {φ ψ : FinFormula k} : IsPositive φ → IsPositive ψ → IsPositive (.min φ ψ)
/-- Structural characterization of `FinFormula.IsPositive`. -/
lemma isPositive_def {k : ℕ} (φ : FinFormula k) :
    φ.IsPositive ↔
      (∃ v, φ = .var v) ∨ (∃ ψ χ, φ = .max ψ χ ∧ ψ.IsPositive ∧ χ.IsPositive) ∨
        (∃ ψ χ, φ = .min ψ χ ∧ ψ.IsPositive ∧ χ.IsPositive) := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · cases h with
    | var v => exact Or.inl ⟨v, rfl⟩
    | max hψ hχ => exact Or.inr (Or.inl ⟨_, _, rfl, hψ, hχ⟩)
    | min hψ hχ => exact Or.inr (Or.inr ⟨_, _, rfl, hψ, hχ⟩)
  · rintro (⟨v, rfl⟩ | ⟨ψ, χ, rfl, hψ, hχ⟩ | ⟨ψ, χ, rfl, hψ, hχ⟩)
    exacts [.var v, .max hψ hχ, .min hψ hχ]
/-- Every variable `FinFormula.var v` is positive. -/
@[simp] theorem isPositive_var {k : ℕ} (v : ℕ) : (var v : FinFormula k).IsPositive := .var v
/-- No constant `FinFormula.const c` is positive. -/
@[simp] theorem not_isPositive_const {k : ℕ} (c : Fin k) : ¬ (const c).IsPositive := by rintro ⟨⟩
/-- A lattice join `.max φ ψ` is positive iff both operands are positive. -/
@[simp, grind =] theorem isPositive_max {k : ℕ} {φ ψ : FinFormula k} :
    (max φ ψ).IsPositive ↔ φ.IsPositive ∧ ψ.IsPositive :=
  ⟨fun h ↦ by cases h with | max hφ hψ => exact ⟨hφ, hψ⟩, fun ⟨hφ, hψ⟩ ↦ .max hφ hψ⟩
/-- A lattice meet `.min φ ψ` is positive iff both operands are positive. -/
@[simp, grind =] theorem isPositive_min {k : ℕ} {φ ψ : FinFormula k} :
    (min φ ψ).IsPositive ↔ φ.IsPositive ∧ ψ.IsPositive :=
  ⟨fun h ↦ by cases h with | min hφ hψ => exact ⟨hφ, hψ⟩, fun ⟨hφ, hψ⟩ ↦ .min hφ hψ⟩
/-- Pointwise monotonicity of positive multi-valued formulas over `Fin k`. -/
theorem IsPositive.mono {k : ℕ} {φ : FinFormula k} (hφ : φ.IsPositive)
    {X Y : ℕ → Fin k} (hXY : ∀ v, X v ≤ Y v) : φ.eval X ≤ φ.eval Y := by
  induction hφ with
  | var v => exact hXY v
  | max _ _ ihψ ihχ =>
    simp only [eval_max, max_le_iff]; exact ⟨le_max_of_le_left ihψ, le_max_of_le_right ihχ⟩
  | min _ _ ihψ ihχ =>
    simp only [eval_min, le_min_iff]; exact ⟨min_le_of_left_le ihψ, min_le_of_right_le ihχ⟩

end FinFormula

end MultiValuedFormulas

end PaperLib.PropositionalLogic

/-! ### Effective Gödel encodings, `Primcodable`, `Primrec`, and `ComputablePred` -/

namespace PaperLib.Computability

open Encodable Denumerable Primrec _root_.PropositionalLogic PaperLib.PropositionalLogic

private lemma primrec₂_of_eq {α β γ : Type*} [Primcodable α] [Primcodable β] [Primcodable γ]
    {f : α × β → γ} {g : α → β → γ} (hf : Primrec f) (h : ∀ a b, f (a, b) = g a b) :
    Primrec₂ g :=
  to₂ (hf.of_eq (g := Function.uncurry g) fun ⟨a, b⟩ ↦ h a b)

section PropFormulaPrimcodable

/-- Explicit Gödel numbering `PropFormula ℕ → ℕ`. -/
@[expose] def encodePropFormula : PropFormula ℕ → ℕ
  | .top => 0 | .bot => 1 | .var v => 4 * v + 2
  | .neg φ => 4 * encodePropFormula φ + 3
  | .and φ ψ => 4 * Nat.pair (encodePropFormula φ) (encodePropFormula ψ) + 4
  | .or φ ψ => 4 * Nat.pair (encodePropFormula φ) (encodePropFormula ψ) + 5
/-- Gödel code of `.top`. -/
@[simp, grind =] lemma encodePropFormula_top : encodePropFormula .top = 0 := rfl
/-- Gödel code of `.bot`. -/
@[simp, grind =] lemma encodePropFormula_bot : encodePropFormula .bot = 1 := rfl
/-- Gödel code of `.var v`. -/
@[simp, grind =] lemma encodePropFormula_var (v : ℕ) : encodePropFormula (.var v) = 4 * v + 2 := rfl
/-- Gödel code of `.neg φ`. -/
@[simp, grind =] lemma encodePropFormula_neg (φ : PropFormula ℕ) :
    encodePropFormula (.neg φ) = 4 * encodePropFormula φ + 3 := rfl
/-- Gödel code of `.and φ ψ`. -/
@[simp, grind =] lemma encodePropFormula_and (φ ψ : PropFormula ℕ) :
    encodePropFormula (.and φ ψ) =
      4 * Nat.pair (encodePropFormula φ) (encodePropFormula ψ) + 4 := rfl
/-- Gödel code of `.or φ ψ`. -/
@[simp, grind =] lemma encodePropFormula_or (φ ψ : PropFormula ℕ) :
    encodePropFormula (.or φ ψ) =
      4 * Nat.pair (encodePropFormula φ) (encodePropFormula ψ) + 5 := rfl
/-- Explicit inverse Gödel decoder `ℕ → PropFormula ℕ`. -/
@[expose] def ofNatPropFormula : ℕ → PropFormula ℕ
  | 0 => .top | 1 => .bot
  | m + 2 =>
    let q := m / 4
    match m % 4 with
    | 0 => .var q | 1 => .neg (ofNatPropFormula q)
    | 2 => .and (ofNatPropFormula q.unpair.1) (ofNatPropFormula q.unpair.2)
    | _ => .or (ofNatPropFormula q.unpair.1) (ofNatPropFormula q.unpair.2)
termination_by n => n
decreasing_by
  all_goals first
    | exact (Nat.unpair_left_le _).trans_lt (by omega)
    | exact (Nat.unpair_right_le _).trans_lt (by omega)
    | omega
/-- Decoding the Gödel code of any `φ : PropFormula ℕ` recovers `φ`. -/
@[simp, grind =] theorem ofNatPropFormula_encodePropFormula (φ : PropFormula ℕ) :
    ofNatPropFormula (encodePropFormula φ) = φ := by
  induction φ with
  | top => rw [encodePropFormula_top, ofNatPropFormula]
  | bot => rw [encodePropFormula_bot, ofNatPropFormula]
  | var v =>
    rw [encodePropFormula_var, show 4 * v + 2 = (4 * v) + 2 from rfl, ofNatPropFormula]
    simp [show (4 * v) / 4 = v by omega, show (4 * v) % 4 = 0 by omega]
  | neg ψ ih =>
    rw [encodePropFormula_neg,
      show 4 * encodePropFormula ψ + 3 = (4 * encodePropFormula ψ + 1) + 2 from rfl,
      ofNatPropFormula]
    simp [show (4 * encodePropFormula ψ + 1) / 4 = encodePropFormula ψ by omega,
      show (4 * encodePropFormula ψ + 1) % 4 = 1 by omega, ih]
  | and ψ χ ihψ ihχ =>
    let e := Nat.pair (encodePropFormula ψ) (encodePropFormula χ)
    rw [encodePropFormula_and, show 4 * e + 4 = (4 * e + 2) + 2 from rfl, ofNatPropFormula]
    simp [e, show (4 * e + 2) / 4 = e by omega, show (4 * e + 2) % 4 = 2 by omega, ihψ, ihχ]
  | or ψ χ ihψ ihχ =>
    let e := Nat.pair (encodePropFormula ψ) (encodePropFormula χ)
    rw [encodePropFormula_or, show 4 * e + 5 = (4 * e + 3) + 2 from rfl, ofNatPropFormula]
    simp [e, show (4 * e + 3) / 4 = e by omega, show (4 * e + 3) % 4 = 3 by omega, ihψ, ihχ]
/-- Encoding the decoded formula `ofNatPropFormula n` recovers `n`. -/
@[simp, grind =]
theorem encodePropFormula_ofNatPropFormula : ∀ n, encodePropFormula (ofNatPropFormula n) = n
  | 0 => by rw [ofNatPropFormula, encodePropFormula_top]
  | 1 => by rw [ofNatPropFormula, encodePropFormula_bot]
  | m + 2 => by
    have hq : m / 4 < m + 2 := by omega
    have _hq1 : (m / 4).unpair.1 < m + 2 := (Nat.unpair_left_le _).trans_lt hq
    have _hq2 : (m / 4).unpair.2 < m + 2 := (Nat.unpair_right_le _).trans_lt hq
    have ihq := encodePropFormula_ofNatPropFormula (m / 4)
    have ih1 := encodePropFormula_ofNatPropFormula (m / 4).unpair.1
    have ih2 := encodePropFormula_ofNatPropFormula (m / 4).unpair.2
    rw [ofNatPropFormula]
    rcases (by omega : m % 4 = 0 ∨ m % 4 = 1 ∨ m % 4 = 2 ∨ m % 4 = 3) with h | h | h | h <;>
      simp only [h, encodePropFormula, ihq, ih1, ih2, Nat.pair_unpair] <;> omega
/-- Explicit Gödel bijection `PropFormula ℕ ≃ ℕ`. -/
@[expose] def propFormulaEquivNat : PropFormula ℕ ≃ ℕ :=
  ⟨encodePropFormula, ofNatPropFormula,
    ofNatPropFormula_encodePropFormula, encodePropFormula_ofNatPropFormula⟩
/-- Forward direction of `propFormulaEquivNat`. -/
@[simp, grind =] lemma propFormulaEquivNat_apply (φ : PropFormula ℕ) :
    propFormulaEquivNat φ = encodePropFormula φ := rfl
/-- Inverse direction of `propFormulaEquivNat`. -/
@[simp, grind =] lemma propFormulaEquivNat_symm_apply (n : ℕ) :
    propFormulaEquivNat.symm n = ofNatPropFormula n := rfl
/-- Effective denumerability of `PropFormula ℕ` via `propFormulaEquivNat`. -/
instance PropFormula.instDenumerable : Denumerable (PropFormula ℕ) :=
  Denumerable.mk' propFormulaEquivNat
/-- `Primcodable` instance on `PropFormula ℕ`. -/
instance PropFormula.instPrimcodable : Primcodable (PropFormula ℕ) :=
  Primcodable.ofDenumerable (PropFormula ℕ)
private theorem primrec_four_mul_pair :
    Primrec fun p : ℕ × ℕ ↦ 4 * Nat.pair (encode (ofNat (PropFormula ℕ) p.1))
      (encode (ofNat (PropFormula ℕ) p.2)) :=
  nat_mul.comp (const 4) <| Primrec₂.natPair.comp
    (encode_iff.2 <| (Primrec.ofNat (PropFormula ℕ)).comp fst)
    (encode_iff.2 <| (Primrec.ofNat (PropFormula ℕ)).comp snd)
/-- The variable constructor `PropFormula.var : ℕ → PropFormula ℕ` is primitive recursive. -/
theorem primrec_propFormulaVar : Primrec (PropFormula.var : ℕ → PropFormula ℕ) :=
  encode_iff.1 <| (nat_add.comp (nat_mul.comp (const 4) .id) (const 2)).of_eq fun _ ↦ rfl
/-- Constant `.top : PropFormula ℕ` is primitive recursive. -/
theorem primrec_propFormulaTop : Primrec (fun _ : ℕ ↦ (PropFormula.top : PropFormula ℕ)) :=
  const (PropFormula.top : PropFormula ℕ)
/-- Constant `.bot : PropFormula ℕ` is primitive recursive. -/
theorem primrec_propFormulaBot : Primrec (fun _ : ℕ ↦ (PropFormula.bot : PropFormula ℕ)) :=
  const (PropFormula.bot : PropFormula ℕ)
/-- The negation constructor `PropFormula.neg` is primitive recursive. -/
theorem primrec_propFormulaNeg : Primrec (PropFormula.neg : PropFormula ℕ → PropFormula ℕ) :=
  encode_iff.1 <| (nat_add.comp (nat_mul.comp (const 4) Primrec.encode) (const 3)).of_eq
    fun _ ↦ rfl
/-- The conjunction constructor `PropFormula.and` is binary primitive recursive. -/
theorem primrec₂_propFormulaAnd :
    Primrec₂ (PropFormula.and : PropFormula ℕ → PropFormula ℕ → PropFormula ℕ) :=
  Primrec₂.ofNat_iff.2 <| Primrec₂.encode_iff.1 <| nat_add.comp primrec_four_mul_pair (const 4)
/-- The disjunction constructor `PropFormula.or` is binary primitive recursive. -/
theorem primrec₂_propFormulaOr :
    Primrec₂ (PropFormula.or : PropFormula ℕ → PropFormula ℕ → PropFormula ℕ) :=
  Primrec₂.ofNat_iff.2 <| Primrec₂.encode_iff.1 <| nat_add.comp primrec_four_mul_pair (const 5)
private theorem primrec_propFormulaRecOn' {α σ : Type*} [Primcodable α] [Primcodable σ]
    {φ : α → PropFormula ℕ} (hφ : Primrec φ) {v : α → ℕ → σ} (hv : Primrec₂ v)
    {t b : α → σ} (ht : Primrec t) (hb : Primrec b)
    {n : α → PropFormula ℕ × σ → σ} (hn : Primrec₂ n)
    {a o : α → PropFormula ℕ × PropFormula ℕ × σ × σ → σ}
    (ha : Primrec₂ a) (ho : Primrec₂ o) :
    Primrec fun x ↦ PropFormula.rec (motive := fun _ ↦ σ) (v x) (t x) (b x)
      (fun ψ h ↦ n x (ψ, h)) (fun ψ χ h₁ h₂ ↦ a x (ψ, χ, h₁, h₂))
      (fun ψ χ h₁ h₂ ↦ o x (ψ, χ, h₁, h₂)) (φ x) := by
  let F (x : α) (f : PropFormula ℕ) : σ :=
    PropFormula.rec (motive := fun _ ↦ σ) (v x) (t x) (b x) (fun ψ h ↦ n x (ψ, h))
      (fun ψ χ h₁ h₂ ↦ a x (ψ, χ, h₁, h₂)) (fun ψ χ h₁ h₂ ↦ o x (ψ, χ, h₁, h₂)) f
  let G₂ : (α × List σ) × ℕ × ℕ → Option σ := fun p ↦
    let x := p.1.1; let IH := p.1.2; let m := p.2.1; let q := p.2.2
    IH[q.unpair.1]?.bind fun s₁ ↦ IH[q.unpair.2]?.map fun s₂ ↦
    let args := (ofNat (PropFormula ℕ) q.unpair.1, ofNat (PropFormula ℕ) q.unpair.2, s₁, s₂)
    if m % 4 = 2 then a x args else o x args
  have hG₂ : Primrec G₂ :=
    option_bind
      (list_getElem?.comp (snd.comp fst) (fst.comp <| Primrec.unpair.comp (snd.comp snd))) <|
      .mk <| option_map ((list_getElem?.comp (snd.comp fst)
        (snd.comp <| Primrec.unpair.comp (snd.comp snd))).comp fst) <| .mk <|
    have hq : Primrec fun p : (((α × List σ) × ℕ × ℕ) × σ) × σ ↦ p.1.1.2.2 :=
      snd.comp (snd.comp <| fst.comp fst)
    have hargs :=
      ((Primrec.ofNat (PropFormula ℕ)).comp (fst.comp (Primrec.unpair.comp hq))).pair <|
      ((Primrec.ofNat (PropFormula ℕ)).comp (snd.comp (Primrec.unpair.comp hq))).pair <|
      (snd.comp fst).pair snd
    Primrec.ite (Primrec.eq.comp (nat_mod.comp (fst.comp <| snd.comp <| fst.comp fst) (const 4))
      (const 2)) (ha.comp (fst.comp <| fst.comp <| fst.comp fst) hargs)
      (ho.comp (fst.comp <| fst.comp <| fst.comp fst) hargs)
  let G₁ : (α × List σ) × ℕ × ℕ → Option σ := fun p ↦
    let x := p.1.1; let IH := p.1.2; let m := p.2.1; let q := p.2.2
    if m % 4 = 0 then some (v x q)
    else if m % 4 = 1 then IH[q]?.map fun s ↦ n x (ofNat (PropFormula ℕ) q, s) else G₂ p
  have hG₁ : Primrec G₁ :=
    have hmod := nat_mod.comp (fst.comp (snd (α := α × List σ) (β := ℕ × ℕ))) (const 4)
    Primrec.ite (Primrec.eq.comp hmod (const 0))
      (option_some_iff.2 (hv.comp (fst.comp fst) (snd.comp snd)))
      (Primrec.ite (Primrec.eq.comp hmod (const 1))
        (option_map (list_getElem?.comp (snd.comp fst) (snd.comp snd)) (.mk <| hn.comp
          (fst.comp <| fst.comp fst)
          (((Primrec.ofNat (PropFormula ℕ)).comp (snd.comp <| snd.comp fst)).pair snd))) hG₂)
  let G : α → List σ → Option σ := fun x IH ↦
    IH.length.casesOn (some (t x)) fun m ↦ m.casesOn (some (b x)) fun m ↦ G₁ ((x, IH), m, m / 4)
  have hG : Primrec₂ G := .mk <|
    nat_casesOn (list_length.comp snd) (option_some_iff.2 (ht.comp fst)) <| .mk <|
    nat_casesOn snd (option_some_iff.2 (hb.comp (fst.comp fst))) <| .mk <|
    hG₁.comp <| ((fst.pair snd).comp <| fst.comp fst).pair <| snd.pair <| nat_div.comp snd (const 4)
  have hrec : Primrec₂ fun x e ↦ F x (ofNat (PropFormula ℕ) e) := by
    refine nat_strong_rec (fun x e ↦ F x (ofNat (PropFormula ℕ) e)) hG fun x e ↦ ?_
    rcases e with - | - | e
    · change some (t x) = some (F x (ofNatPropFormula 0)); simp [F, ofNatPropFormula]
    · change some (b x) = some (F x (ofNatPropFormula 1)); simp [F, ofNatPropFormula]
    · simp only [G, List.length_map, List.length_range]; let q := e / 4
      have hq : q < e + 2 := by omega
      have hq1 : q.unpair.1 < e + 2 := (Nat.unpair_left_le q).trans_lt hq
      have hq2 : q.unpair.2 < e + 2 := (Nat.unpair_right_le q).trans_lt hq
      change G₁ ((x, (List.range (e + 2)).map fun k ↦ F x (ofNat (PropFormula ℕ) k)), e, q) =
        some (F x (ofNatPropFormula (e + 2)))
      rw [ofNatPropFormula]
      rcases (by omega : e % 4 = 0 ∨ e % 4 = 1 ∨ e % 4 = 2 ∨ e % 4 = 3) with h | h | h | h <;>
        simp [G₁, G₂, q, h, hq, hq1, hq2] <;> rfl
  exact (hrec.comp .id (encode_iff.2 hφ)).of_eq fun x ↦ by simp [F]
/-- Structural recursion on `PropFormula ℕ` is primitive recursive uniformly in a `Primcodable`
parameter `x : α`. -/
theorem primrec_propFormulaRecOn {α σ : Type*} [Primcodable α] [Primcodable σ]
    {φ : α → PropFormula ℕ} (hφ : Primrec φ) {v : α → ℕ → σ} (hv : Primrec₂ v)
    {t b : α → σ} (ht : Primrec t) (hb : Primrec b)
    {n : α → PropFormula ℕ → σ → σ}
    (hn : Primrec fun p : α × PropFormula ℕ × σ ↦ n p.1 p.2.1 p.2.2)
    {a o : α → PropFormula ℕ → PropFormula ℕ → σ → σ → σ}
    (ha : Primrec fun p : α × PropFormula ℕ × PropFormula ℕ × σ × σ ↦
      a p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
    (ho : Primrec fun p : α × PropFormula ℕ × PropFormula ℕ × σ × σ ↦
      o p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) :
    Primrec fun x ↦ PropFormula.rec (motive := fun _ ↦ σ)
      (v x) (t x) (b x) (n x) (a x) (o x) (φ x) :=
  primrec_propFormulaRecOn' hφ hv ht hb (n := fun x p ↦ n x p.1 p.2) (.mk hn)
    (a := fun x p ↦ a x p.1 p.2.1 p.2.2.1 p.2.2.2) (.mk ha)
    (o := fun x p ↦ o x p.1 p.2.1 p.2.2.1 p.2.2.2) (.mk ho)
private theorem primrec_propFormulaEvalParam {α : Type*} [Primcodable α]
    {X : α → ℕ → Bool} (hX : Primrec₂ X) :
    Primrec₂ fun (x : α) (φ : PropFormula ℕ) ↦ eval (X x) φ := by
  have hb₁ : Primrec fun p : (α × PropFormula ℕ) × PropFormula ℕ ×
      PropFormula ℕ × Bool × Bool ↦ p.2.2.2.1 := fst.comp <| snd.comp <| snd.comp snd
  have hb₂ : Primrec fun p : (α × PropFormula ℕ) × PropFormula ℕ ×
      PropFormula ℕ × Bool × Bool ↦ p.2.2.2.2 := snd.comp <| snd.comp <| snd.comp snd
  refine primrec₂_of_eq (primrec_propFormulaRecOn (φ := Prod.snd) snd
    (v := fun p v ↦ X p.1 v) (hX.comp (fst.comp fst) snd).to₂ (const true) (const false)
    (n := fun _ _ b ↦ !b) (Primrec.not.comp (snd.comp snd))
    (a := fun _ _ _ b₁ b₂ ↦ b₁ && b₂) (Primrec.and.comp hb₁ hb₂)
    (o := fun _ _ _ b₁ b₂ ↦ b₁ || b₂) (Primrec.or.comp hb₁ hb₂)) fun x φ ↦ ?_
  induction φ <;> simp [*]
/-- Evaluation `eval X` on `PropFormula ℕ` is primitive recursive whenever `X` is. -/
theorem primrec_propFormulaEval {X : ℕ → Bool} (hX : Primrec X) :
    Primrec (eval X : PropFormula ℕ → Bool) :=
  (primrec_propFormulaEvalParam (α := Unit) (hX.comp snd).to₂).comp (const ()) .id
/-- Evaluation of `φ : PropFormula ℕ` on `m.testBit` is binary primitive recursive. -/
theorem primrec₂_propFormulaEvalTestBit :
    Primrec₂ fun (m : ℕ) (φ : PropFormula ℕ) ↦ eval m.testBit φ :=
  primrec_propFormulaEvalParam nat_testBit

end PropFormulaPrimcodable

/-! ### Primitive recursive operations on `Finset ℕ` and formula operations -/

section FinsetAndFormulaPrimrec

private def seqStep (up : Bool) (p : ℕ × List ℕ) (m : ℕ) : ℕ × List ℕ :=
  if up then (p.1 + m + 1, (p.1 + m) :: p.2) else (m + 1, (m - p.1) :: p.2)
private lemma foldl_seqStep_raise (l : List ℕ) (acc : ℕ × List ℕ) :
    (l.foldl (seqStep true) acc).2.reverse = acc.2.reverse ++ Denumerable.raise' l acc.1 := by
  induction l generalizing acc with
  | nil => simp [Denumerable.raise']
  | cons m l ih =>
    simp only [List.foldl_cons, seqStep, ↓reduceIte, Denumerable.raise']
    rw [show acc.1 + m = m + acc.1 by omega, ih (m + acc.1 + 1, (m + acc.1) :: acc.2),
      List.reverse_cons, List.append_assoc, List.singleton_append]
private lemma foldl_seqStep_lower (l : List ℕ) (acc : ℕ × List ℕ) :
    (l.foldl (seqStep false) acc).2.reverse = acc.2.reverse ++ Denumerable.lower' l acc.1 := by
  induction l generalizing acc with
  | nil => simp [Denumerable.lower']
  | cons m l ih =>
    simp only [List.foldl_cons, seqStep, Bool.false_eq_true, ↓reduceIte, Denumerable.lower']
    rw [ih (m + 1, (m - acc.1) :: acc.2), List.reverse_cons, List.append_assoc,
      List.singleton_append]
private lemma primrec₂_seqStep (up : Bool) : Primrec₂ (seqStep up) := by
  cases up
  · exact Primrec.pair (nat_add.comp snd (const 1))
      (list_cons.comp (nat_sub.comp snd (fst.comp fst)) (snd.comp fst))
  · exact Primrec.pair (nat_add.comp (nat_add.comp (fst.comp fst) snd) (const 1))
      (list_cons.comp (nat_add.comp (fst.comp fst) snd) (snd.comp fst))
private theorem primrec₂_denumerableRaise : Primrec₂ Denumerable.raise' := by
  have hstep : Primrec₂ fun (_ : List ℕ × ℕ) (x : (ℕ × List ℕ) × ℕ) ↦ seqStep true x.1 x.2 :=
    Primrec₂.mk ((primrec₂_seqStep true).comp (fst.comp snd) (snd.comp snd))
  exact (list_reverse.comp <| snd.comp <| list_foldl fst (pair snd (const [])) hstep).of_eq
    fun p ↦ by simp [foldl_seqStep_raise]
private theorem primrec₂_denumerableLower : Primrec₂ Denumerable.lower' := by
  have hstep : Primrec₂ fun (_ : List ℕ × ℕ) (x : (ℕ × List ℕ) × ℕ) ↦ seqStep false x.1 x.2 :=
    Primrec₂.mk ((primrec₂_seqStep false).comp (fst.comp snd) (snd.comp snd))
  exact (list_reverse.comp <| snd.comp <| list_foldl fst (pair snd (const [])) hstep).of_eq
    fun p ↦ by simp [foldl_seqStep_lower]
private lemma eqv_nat_toEmbedding :
    (Denumerable.eqv ℕ).toEmbedding = Function.Embedding.refl ℕ := by ext x; rfl
/-- The binary finite-set bijection `Finset.equivBitIndices : ℕ → Finset ℕ` is primitive
recursive. -/
theorem primrec_equivBitIndices : Primrec (Finset.equivBitIndices : ℕ → Finset ℕ) := by
  rw [← encode_iff]
  refine (Primrec.encode.comp (primrec₂_denumerableLower.comp nat_bitIndices (const 0))).of_eq
    fun n ↦ ?_
  have hsort : (Finset.equivBitIndices n).sort (· ≤ ·) = n.bitIndices :=
    (List.toFinset_sort (· ≤ ·) n.bitIndices_sorted.nodup).mpr
      n.bitIndices_sorted.sortedLE.pairwise
  change encode (Denumerable.lower' n.bitIndices 0) = encode (Denumerable.lower'
    ((Finset.equivBitIndices n).map (Denumerable.eqv ℕ).toEmbedding).sort 0)
  rw [eqv_nat_toEmbedding, Finset.map_refl, hsort]
/-- The inverse binary finite-set encoding `Finset.equivBitIndices.symm : Finset ℕ → ℕ` is
primitive recursive. -/
theorem primrec_equivBitIndicesSymm : Primrec (Finset.equivBitIndices.symm : Finset ℕ → ℕ) := by
  let enc : Encodable (Finset ℕ) := Primcodable.toEncodable
  let toList : Finset ℕ → List ℕ := fun s ↦
    Denumerable.raise' (ofNat (List ℕ) (@encode (Finset ℕ) enc s)) 0
  have htoList : Primrec toList :=
    primrec₂_denumerableRaise.comp ((Primrec.ofNat (List ℕ)).comp Primrec.encode) (const 0)
  refine (equivBitIndices_symm_toFinset.comp htoList).of_eq fun s ↦ ?_
  have henc : @encode (Finset ℕ) enc s =
      encode (Denumerable.lower' (s.map (Denumerable.eqv ℕ).toEmbedding).sort 0) := rfl
  have hraise : toList s = (s.map (Denumerable.eqv ℕ).toEmbedding).sort := by
    dsimp [toList]; rw [henc, ofNat_encode]
    exact Denumerable.raise_lower' (fun _ _ ↦ Nat.zero_le _) (Finset.sortedLT_sort _)
  rw [hraise, eqv_nat_toEmbedding, Finset.map_refl, Finset.sort_toFinset]
/-- Singleton `{v} : Finset ℕ` is primitive recursive. -/
theorem primrec_finsetSingleton : Primrec (singleton : ℕ → Finset ℕ) := by
  refine (primrec_equivBitIndices.comp (nat_pow.comp (const 2) .id)).of_eq fun v ↦ ?_
  change Finset.equivBitIndices (2 ^ v) = {v}; ext x
  rw [Finset.equivBitIndices_apply, List.mem_toFinset, Nat.mem_bitIndices, Nat.testBit_two_pow,
    Finset.mem_singleton, decide_eq_true_iff]; exact eq_comm
/-- Insertion `insert v s` on `Finset ℕ` is binary primitive recursive. -/
theorem primrec₂_finsetInsert : Primrec₂ (insert : ℕ → Finset ℕ → Finset ℕ) :=
  primrec₂_of_eq (primrec_equivBitIndices.comp
    (nat_lor.comp (primrec_equivBitIndicesSymm.comp snd) (nat_pow.comp (const 2) fst)))
    fun v s ↦ by
      change Finset.equivBitIndices (Finset.equivBitIndices.symm s ||| 2 ^ v) = insert v s
      rw [← Finset.equivBitIndices_symm_insert, Equiv.apply_symm_apply]
/-- Finite-set union `s ∪ t` on `Finset ℕ` is binary primitive recursive. -/
theorem primrec₂_finsetUnion : Primrec₂ ((· ∪ ·) : Finset ℕ → Finset ℕ → Finset ℕ) :=
  primrec₂_of_eq (primrec_equivBitIndices.comp
    (nat_lor.comp (primrec_equivBitIndicesSymm.comp fst) (primrec_equivBitIndicesSymm.comp snd)))
    fun s t ↦ by
      change Finset.equivBitIndices
        (Finset.equivBitIndices.symm s ||| Finset.equivBitIndices.symm t) = s ∪ t
      rw [Finset.equivBitIndices_lor, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
/-- Finite-set intersection `s ∩ t` on `Finset ℕ` is binary primitive recursive. -/
theorem primrec₂_finsetInter : Primrec₂ ((· ∩ ·) : Finset ℕ → Finset ℕ → Finset ℕ) :=
  primrec₂_of_eq (primrec_equivBitIndices.comp
    (nat_land.comp (primrec_equivBitIndicesSymm.comp fst) (primrec_equivBitIndicesSymm.comp snd)))
    fun s t ↦ by
      change Finset.equivBitIndices
        (Finset.equivBitIndices.symm s &&& Finset.equivBitIndices.symm t) = s ∩ t
      rw [Finset.equivBitIndices_land, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
/-- Finite-set difference `s \ t` on `Finset ℕ` is binary primitive recursive. -/
theorem primrec₂_finsetSdiff : Primrec₂ ((· \ ·) : Finset ℕ → Finset ℕ → Finset ℕ) :=
  primrec₂_of_eq (primrec_equivBitIndices.comp
    (nat_ldiff.comp (primrec_equivBitIndicesSymm.comp fst) (primrec_equivBitIndicesSymm.comp snd)))
    fun s t ↦ by
      dsimp only; rw [Finset.equivBitIndices_ldiff, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
/-- Membership `v ∈ s` in `Finset ℕ` is a primitive recursive relation. -/
theorem primrecRel_finsetMem : PrimrecRel ((· ∈ ·) : ℕ → Finset ℕ → Prop) :=
  (mem_equivBitIndices.comp (primrec_equivBitIndicesSymm.comp snd) fst).of_eq fun ⟨_, _⟩ ↦ by simp
/-- Sorted list `s.sort (· ≤ ·)` of `s : Finset ℕ` is primitive recursive. -/
theorem primrec_finsetSort : Primrec (fun s : Finset ℕ ↦ s.sort (· ≤ ·)) :=
  (nat_bitIndices.comp primrec_equivBitIndicesSymm).of_eq fun s ↦ by
    let n := Finset.equivBitIndices.symm s
    simpa [n] using ((List.toFinset_sort (· ≤ ·) n.bitIndices_sorted.nodup).mpr
      n.bitIndices_sorted.sortedLE.pairwise).symm
/-- `List.toFinset` on `List ℕ` is primitive recursive. -/
theorem primrec_listToFinset : Primrec (List.toFinset : List ℕ → Finset ℕ) :=
  (primrec_equivBitIndices.comp equivBitIndices_symm_toFinset).of_eq fun l ↦
    Finset.equivBitIndices.apply_symm_apply l.toFinset
/-- Filtering `s : Finset ℕ` by a binary primitive recursive predicate is binary primitive
recursive. -/
theorem primrec₂_finsetFilter {α : Type*} {p : α → ℕ → Prop} [Primcodable α] [DecidableRel p]
    (hp : PrimrecRel p) : Primrec₂ fun (x : α) (s : Finset ℕ) ↦ s.filter (p x) := by
  have hflip : PrimrecRel fun (v : ℕ) (x : α) ↦ p x v := hp.comp snd fst
  refine primrec₂_of_eq
    (primrec_listToFinset.comp (hflip.listFilter.comp (primrec_finsetSort.comp snd) fst))
    fun x s ↦ by ext v; simp
/-- Evaluation of `φ : PropFormula ℕ` on `fun v ↦ decide (v ∈ S)` is binary primitive recursive. -/
theorem primrec₂_propFormulaEvalFinset :
    Primrec₂ fun (S : Finset ℕ) (φ : PropFormula ℕ) ↦ eval (fun v ↦ decide (v ∈ S)) φ :=
  (primrec₂_propFormulaEvalTestBit.comp (primrec_equivBitIndicesSymm.comp fst) snd).of_eq
    fun ⟨S, _⟩ ↦ eval_eq_of_eqOn_vars fun v _ ↦ Nat.testBit_sum_two_pow S v
/-- `PropFormula.vars : PropFormula ℕ → Finset ℕ` is primitive recursive. -/
theorem primrec_propFormulaVars : Primrec PropFormula.vars := by
  have hunion : Primrec fun p : PropFormula ℕ × PropFormula ℕ × PropFormula ℕ ×
      Finset ℕ × Finset ℕ ↦ p.2.2.2.1 ∪ p.2.2.2.2 :=
    primrec₂_finsetUnion.comp (fst.comp <| snd.comp <| snd.comp snd)
      (snd.comp <| snd.comp <| snd.comp snd)
  refine (primrec_propFormulaRecOn (φ := fun x : PropFormula ℕ ↦ x) Primrec.id
    (v := fun _ v ↦ {v}) (primrec_finsetSingleton.comp snd).to₂ (const ∅) (const ∅)
    (n := fun _ _ s ↦ s) (snd.comp snd) (a := fun _ _ _ s₁ s₂ ↦ s₁ ∪ s₂) hunion
    (o := fun _ _ _ s₁ s₂ ↦ s₁ ∪ s₂) hunion).of_eq fun φ ↦ ?_
  induction φ <;> simp [*]
/-- `PropFormula.substFalse : Finset ℕ → PropFormula ℕ → PropFormula ℕ` is binary primitive
recursive. -/
theorem primrec₂_propFormulaSubstFalse : Primrec₂ PropFormula.substFalse := by
  have hf₁ : Primrec fun p : (Finset ℕ × PropFormula ℕ) × PropFormula ℕ ×
      PropFormula ℕ × PropFormula ℕ × PropFormula ℕ ↦ p.2.2.2.1 :=
    fst.comp <| snd.comp <| snd.comp snd
  have hf₂ : Primrec fun p : (Finset ℕ × PropFormula ℕ) × PropFormula ℕ ×
      PropFormula ℕ × PropFormula ℕ × PropFormula ℕ ↦ p.2.2.2.2 :=
    snd.comp <| snd.comp <| snd.comp snd
  refine primrec₂_of_eq (primrec_propFormulaRecOn (φ := Prod.snd) snd
    (v := fun p v ↦ if v ∈ p.1 then .bot else .var v)
      (Primrec.ite (primrecRel_finsetMem.comp snd (fst.comp fst))
        (const (PropFormula.bot : PropFormula ℕ)) (primrec_propFormulaVar.comp snd)).to₂
    (const (PropFormula.top : PropFormula ℕ)) (const (PropFormula.bot : PropFormula ℕ))
    (n := fun _ _ ψ ↦ .neg ψ) (primrec_propFormulaNeg.comp (snd.comp snd))
    (a := fun _ _ _ ψ χ ↦ .and ψ χ) (primrec₂_propFormulaAnd.comp hf₁ hf₂)
    (o := fun _ _ _ ψ χ ↦ .or ψ χ) (primrec₂_propFormulaOr.comp hf₁ hf₂)) fun H φ ↦ ?_
  induction φ <;> simp [*]
/-- `PropFormula.linearSupport : PropFormula ℕ → Finset ℕ` is primitive recursive. -/
theorem primrec_propFormulaLinearSupport : Primrec PropFormula.linearSupport := by
  have hev1 : Primrec fun p : PropFormula ℕ × ℕ ↦ eval (fun k ↦ decide (k = p.2)) p.1 :=
    (primrec₂_propFormulaEvalFinset.comp (primrec_finsetSingleton.comp snd) fst).of_eq
      fun ⟨_, _⟩ ↦ by simp [eq_comm]
  have hev0 : Primrec fun p : PropFormula ℕ × ℕ ↦ eval (fun _ ↦ false) p.1 :=
    (primrec₂_propFormulaEvalFinset.comp (const ∅) fst).of_eq fun ⟨_, _⟩ ↦ by simp
  have hrel : PrimrecRel fun (φ : PropFormula ℕ) (v : ℕ) ↦
      (eval (fun k ↦ decide (k = v)) φ != eval (fun _ ↦ false) φ) = true :=
    Primrec.eq.comp (Primrec.not.comp (Primrec.beq.comp hev1 hev0)) (const true)
  exact ((primrec₂_finsetFilter hrel).comp Primrec.id primrec_propFormulaVars).of_eq fun _ ↦ rfl

end FinsetAndFormulaPrimrec

/-! ### Computability of `PropFormula.Controls` -/

section ControlsComputable

private def listPowerset : List ℕ → List (Finset ℕ)
  | [] => [∅]
  | a :: l => listPowerset l ++ (listPowerset l).map (insert a)
private lemma primrec_listPowerset : Primrec listPowerset := by
  have hins : Primrec fun p : ℕ × Finset ℕ ↦ insert p.1 p.2 := primrec₂_finsetInsert
  have hstep : Primrec₂ fun (_ : List ℕ) (x : ℕ × List ℕ × List (Finset ℕ)) ↦
      x.2.2 ++ x.2.2.map (insert x.1) :=
    Primrec₂.mk <| list_append.comp (snd.comp <| snd.comp snd) (list_map
      (snd.comp <| snd.comp snd) (Primrec₂.mk <| hins.comp ((fst.comp (snd.comp fst)).pair snd)))
  refine (list_rec (α := List ℕ) (β := ℕ) Primrec.id (const [∅]) hstep).of_eq fun l ↦ ?_
  induction l with | nil => rfl | cons a l ih => simp only [id, listPowerset, ← ih]
private lemma mem_listPowerset_iff (l : List ℕ) (A : Finset ℕ) :
    A ∈ listPowerset l ↔ A ⊆ l.toFinset := by
  induction l generalizing A with
  | nil => simp [listPowerset]
  | cons a l ih =>
    simp only [listPowerset, List.mem_append, List.mem_map, ih, List.toFinset_cons]
    refine ⟨?_, fun hsub ↦ ?_⟩
    · rintro (h | ⟨A', hA', rfl⟩)
      exacts [h.trans (Finset.subset_insert a _), Finset.insert_subset_insert a hA']
    · by_cases ha : a ∈ A
      · right; refine ⟨A.erase a, fun x hx ↦ ?_, Finset.insert_erase ha⟩
        rcases Finset.mem_insert.mp (hsub (Finset.erase_subset a A hx)) with hxa | hxl
        exacts [absurd (hxa ▸ hx) (Finset.notMem_erase a A), hxl]
      · left; intro x hx
        rcases Finset.mem_insert.mp (hsub hx) with rfl | hxl; exacts [absurd hx ha, hxl]
private theorem controls_iff_listPowerset (φ : PropFormula ℕ) (C : Finset ℕ) :
    PropFormula.Controls φ C ↔
      ∃ A ∈ listPowerset ((C ∩ PropFormula.vars φ).sort (· ≤ ·)),
        ∀ B₁ ∈ listPowerset ((PropFormula.vars φ \ C).sort (· ≤ ·)),
          ∀ B₂ ∈ listPowerset ((PropFormula.vars φ \ C).sort (· ≤ ·)),
            eval (fun v ↦ decide (v ∈ A ∪ B₁)) φ = eval (fun v ↦ decide (v ∈ A ∪ B₂)) φ := by
  rw [PropFormula.controls_iff_powerset φ C]
  simp only [Finset.mem_powerset, mem_listPowerset_iff, Finset.sort_toFinset]
/-- The controlling-subset relation `(φ, C) ↦ PropFormula.Controls φ C` on
`PropFormula ℕ × Finset ℕ` is primitive recursive. -/
theorem primrecPred_propFormulaControls :
    PrimrecPred (fun p : PropFormula ℕ × Finset ℕ ↦ PropFormula.Controls p.1 p.2) := by
  let R₀ : Finset ℕ → (PropFormula ℕ × Finset ℕ) × Finset ℕ × Finset ℕ → Prop := fun B₂ x ↦
    eval (fun v ↦ decide (v ∈ x.2.1 ∪ x.2.2)) x.1.1 = eval (fun v ↦ decide (v ∈ x.2.1 ∪ B₂)) x.1.1
  have hR₀ : PrimrecRel R₀ := Primrec.eq.comp
    (primrec₂_propFormulaEvalFinset.comp (primrec₂_finsetUnion.comp
      (fst.comp <| snd.comp snd) (snd.comp <| snd.comp snd)) (fst.comp <| fst.comp snd))
    (primrec₂_propFormulaEvalFinset.comp (primrec₂_finsetUnion.comp
      (fst.comp <| snd.comp snd) fst) (fst.comp <| fst.comp snd))
  let listO : PropFormula ℕ × Finset ℕ → List (Finset ℕ) :=
    fun p ↦ listPowerset ((PropFormula.vars p.1 \ p.2).sort (· ≤ ·))
  have hlistO : Primrec listO := primrec_listPowerset.comp <| primrec_finsetSort.comp <|
    primrec₂_finsetSdiff.comp (primrec_propFormulaVars.comp fst) snd
  have hR₂ : PrimrecRel fun (B₁ : Finset ℕ) (y : (PropFormula ℕ × Finset ℕ) × Finset ℕ) ↦
      ∀ B₂ ∈ listO y.1, R₀ B₂ (y.1, y.2, B₁) := hR₀.forall_mem_list.comp
    (hlistO.comp <| fst.comp snd) ((fst.comp snd).pair ((snd.comp snd).pair fst))
  have hR₄ : PrimrecRel fun (A : Finset ℕ) (p : PropFormula ℕ × Finset ℕ) ↦
      ∀ B₁ ∈ listO p, ∀ B₂ ∈ listO p, R₀ B₂ (p, A, B₁) :=
    hR₂.forall_mem_list.comp (hlistO.comp snd) (snd.pair fst)
  have hlistI : Primrec fun p : PropFormula ℕ × Finset ℕ ↦
      listPowerset ((p.2 ∩ PropFormula.vars p.1).sort (· ≤ ·)) := primrec_listPowerset.comp <|
    primrec_finsetSort.comp <| primrec₂_finsetInter.comp snd (primrec_propFormulaVars.comp fst)
  exact (hR₄.exists_mem_list.comp hlistI Primrec.id).of_eq fun ⟨φ, C⟩ ↦
    (controls_iff_listPowerset φ C).symm
/-- The controlling-subset relation `(φ, C) ↦ PropFormula.Controls φ C` on
`PropFormula ℕ × Finset ℕ` is computable. -/
theorem computablePred_propFormulaControls :
    ComputablePred (fun p : PropFormula ℕ × Finset ℕ ↦ PropFormula.Controls p.1 p.2) :=
  primrecPred_propFormulaControls.computablePred

end ControlsComputable

/-! ### Gödel encoding, `Primcodable`, and `Primrec` for `FinFormula k` -/

section FinFormulaPrimcodable

/-- Explicit Gödel encoding `FinFormula k → ℕ`. -/
@[expose] def encodeFinFormula {k : ℕ} : FinFormula k → ℕ
  | .var v => 4 * v
  | .max φ ψ => 4 * Nat.pair (encodeFinFormula φ) (encodeFinFormula ψ) + 1
  | .min φ ψ => 4 * Nat.pair (encodeFinFormula φ) (encodeFinFormula ψ) + 2
  | .const c => 4 * c.val + 3
/-- Partial Gödel decoder `ℕ → Option (FinFormula k)`. -/
@[expose] def decodeFinFormula (k : ℕ) : ℕ → Option (FinFormula k)
  | 0 => some (.var 0)
  | m + 1 =>
    let q := (m + 1) / 4
    match (m + 1) % 4 with
    | 0 => some (.var q)
    | 1 => (decodeFinFormula k q.unpair.1).bind fun φ ↦
        (decodeFinFormula k q.unpair.2).map fun ψ ↦ .max φ ψ
    | 2 => (decodeFinFormula k q.unpair.1).bind fun φ ↦
        (decodeFinFormula k q.unpair.2).map fun ψ ↦ .min φ ψ
    | _ => if h : q < k then some (.const ⟨q, h⟩) else none
termination_by n => n
decreasing_by
  all_goals first
    | exact (Nat.unpair_left_le _).trans_lt (Nat.div_lt_self (Nat.succ_pos _) (by decide))
    | exact (Nat.unpair_right_le _).trans_lt (Nat.div_lt_self (Nat.succ_pos _) (by decide))
private lemma decodeFinFormula_succ {k : ℕ} (n : ℕ) (hn : 0 < n) :
    decodeFinFormula k n =
      let q := n / 4
      match n % 4 with
      | 0 => some (.var q)
      | 1 => (decodeFinFormula k q.unpair.1).bind fun φ ↦
          (decodeFinFormula k q.unpair.2).map fun ψ ↦ .max φ ψ
      | 2 => (decodeFinFormula k q.unpair.1).bind fun φ ↦
          (decodeFinFormula k q.unpair.2).map fun ψ ↦ .min φ ψ
      | _ => if h : q < k then some (.const ⟨q, h⟩) else none := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn); rw [decodeFinFormula]
/-- Decoding the Gödel code of any `φ : FinFormula k` recovers `some φ`. -/
@[simp, grind =]
theorem decodeFinFormula_encodeFinFormula {k : ℕ} (φ : FinFormula k) :
    decodeFinFormula k (encodeFinFormula φ) = some φ := by
  induction φ with
  | var v =>
    rcases v with - | v
    · rw [encodeFinFormula, decodeFinFormula]
    · rw [encodeFinFormula, decodeFinFormula_succ _ (by omega)]
      simp [show (4 * (v + 1)) % 4 = 0 by omega, show (4 * (v + 1)) / 4 = v + 1 by omega]
  | const c =>
    rw [encodeFinFormula, decodeFinFormula_succ _ (by omega)]
    simp [show (4 * c.val + 3) % 4 = 3 by omega, show (4 * c.val + 3) / 4 = c.val by omega, c.isLt]
  | max ψ χ ihψ ihχ =>
    let e := Nat.pair (encodeFinFormula ψ) (encodeFinFormula χ)
    rw [encodeFinFormula, decodeFinFormula_succ _ (by omega)]
    simp [e, show (4 * e + 1) % 4 = 1 by omega, show (4 * e + 1) / 4 = e by omega, ihψ, ihχ]
  | min ψ χ ihψ ihχ =>
    let e := Nat.pair (encodeFinFormula ψ) (encodeFinFormula χ)
    rw [encodeFinFormula, decodeFinFormula_succ _ (by omega)]
    simp [e, show (4 * e + 2) % 4 = 2 by omega, show (4 * e + 2) / 4 = e by omega, ihψ, ihχ]
/-- `Encodable` instance on `FinFormula k`. -/
instance FinFormula.instEncodable (k : ℕ) : Encodable (FinFormula k) :=
  ⟨encodeFinFormula, decodeFinFormula k, decodeFinFormula_encodeFinFormula⟩
lemma encode_decodeFinFormula_eq (k n : ℕ) :
    encode (decodeFinFormula k n) =
      let q := n / 4
      if n % 4 = 0 then n + 1
      else if n % 4 = 1 then
        let a := encode (decodeFinFormula k q.unpair.1)
        let b := encode (decodeFinFormula k q.unpair.2)
        if a = 0 ∨ b = 0 then 0 else 4 * Nat.pair (a - 1) (b - 1) + 2
      else if n % 4 = 2 then
        let a := encode (decodeFinFormula k q.unpair.1)
        let b := encode (decodeFinFormula k q.unpair.2)
        if a = 0 ∨ b = 0 then 0 else 4 * Nat.pair (a - 1) (b - 1) + 3
      else if q < k then n + 1 else 0 := by
  rcases n with - | m
  · rw [decodeFinFormula]; rfl
  · rw [decodeFinFormula_succ (m + 1) (Nat.succ_pos m)]
    have hpair : ∀ (f : FinFormula k → FinFormula k → FinFormula k) (off : ℕ),
        (∀ ψ χ, encodeFinFormula (f ψ χ) + 1 =
          4 * Nat.pair (encodeFinFormula ψ) (encodeFinFormula χ) + off) →
        encode ((decodeFinFormula k ((m + 1) / 4).unpair.1).bind fun φ ↦
          (decodeFinFormula k ((m + 1) / 4).unpair.2).map fun ψ ↦ f φ ψ) =
        let a := encode (decodeFinFormula k ((m + 1) / 4).unpair.1)
        let b := encode (decodeFinFormula k ((m + 1) / 4).unpair.2)
        if a = 0 ∨ b = 0 then 0 else 4 * Nat.pair (a - 1) (b - 1) + off := fun f off hf ↦ by
      rcases decodeFinFormula k ((m + 1) / 4).unpair.1 with - | φ <;>
        rcases decodeFinFormula k ((m + 1) / 4).unpair.2 with - | ψ <;> try rfl
      simp only [Option.bind_some, Option.map_some, encode_some, Nat.succ_eq_add_one,
        Nat.add_eq_zero_iff, one_ne_zero, and_false, or_self, ↓reduceIte, Nat.add_sub_cancel]
      exact hf φ ψ
    rcases (by omega : (m + 1) % 4 = 0 ∨ (m + 1) % 4 = 1 ∨
        (m + 1) % 4 = 2 ∨ (m + 1) % 4 = 3) with h | h | h | h
    · simp only [h, ↓reduceIte, encode_some]
      change encodeFinFormula (.var ((m + 1) / 4)) + 1 = m + 1 + 1; rw [encodeFinFormula]; omega
    · simp only [h, one_ne_zero, ↓reduceIte]
      exact hpair FinFormula.max 2 fun ψ χ ↦ by rw [encodeFinFormula]
    · simp only [h, (by decide : (2 : ℕ) ≠ 0), (by decide : (2 : ℕ) ≠ 1), ↓reduceIte]
      exact hpair FinFormula.min 3 fun ψ χ ↦ by rw [encodeFinFormula]
    · simp only [h, (by decide : (3 : ℕ) ≠ 0), (by decide : (3 : ℕ) ≠ 1),
        (by decide : (3 : ℕ) ≠ 2), ↓reduceIte]
      split_ifs with hk
      · simp only [encode_some]
        change encodeFinFormula (.const ⟨(m + 1) / 4, hk⟩) + 1 = m + 1 + 1
        rw [encodeFinFormula]; dsimp only; omega
      · rfl
/-- `Primcodable` instance on `FinFormula k` for every `k : ℕ`. -/
instance FinFormula.instPrimcodable (k : ℕ) : Primcodable (FinFormula k) := by
  refine ⟨nat_iff.1 ?_⟩
  let stepPair : List ℕ → ℕ → ℕ → Option ℕ := fun IH q offset ↦
    (IH[q.unpair.1]?).bind fun a ↦ (IH[q.unpair.2]?).map fun b ↦
    if a = 0 ∨ b = 0 then 0 else 4 * Nat.pair (a - 1) (b - 1) + offset
  have hstepPair : Primrec fun p : (List ℕ × ℕ) × ℕ ↦ stepPair p.1.1 p.1.2 p.2 :=
    option_bind (list_getElem?.comp (fst.comp fst)
      (fst.comp <| Primrec.unpair.comp (snd.comp fst))) <| .mk <|
    option_map ((list_getElem?.comp (fst.comp fst)
      (snd.comp <| Primrec.unpair.comp (snd.comp fst))).comp fst) <| .mk <|
    Primrec.ite (PrimrecPred.or (Primrec.eq.comp (snd.comp fst) (const 0))
      (Primrec.eq.comp snd (const 0))) (const 0)
      (nat_add.comp (nat_mul.comp (const 4) (Primrec₂.natPair.comp
        (pred.comp (snd.comp fst)) (pred.comp snd))) (snd.comp <| fst.comp fst))
  let G : Unit → List ℕ → Option ℕ := fun _ IH ↦
    let n := IH.length; let q := n / 4
    if n % 4 = 0 then some (n + 1) else if n % 4 = 1 then stepPair IH q 2
    else if n % 4 = 2 then stepPair IH q 3 else some (if q < k then n + 1 else 0)
  have hG : Primrec₂ G := .mk <|
    have hn : Primrec fun p : Unit × List ℕ ↦ p.2.length := list_length.comp snd
    have hq : Primrec fun p : Unit × List ℕ ↦ p.2.length / 4 := nat_div.comp hn (const 4)
    have hm : Primrec fun p : Unit × List ℕ ↦ p.2.length % 4 := nat_mod.comp hn (const 4)
    Primrec.ite (Primrec.eq.comp hm (const 0)) (option_some_iff.2 (nat_add.comp hn (const 1)))
      (Primrec.ite (Primrec.eq.comp hm (const 1)) (hstepPair.comp ((snd.pair hq).pair (const 2)))
        (Primrec.ite (Primrec.eq.comp hm (const 2)) (hstepPair.comp ((snd.pair hq).pair (const 3)))
          (option_some_iff.2 (Primrec.ite (nat_lt.comp hq (const k))
            (nat_add.comp hn (const 1)) (const 0)))))
  refine (nat_strong_rec (fun (_ : Unit) n ↦ encode (decodeFinFormula k n)) hG
    fun _ n ↦ ?_).comp (const ()) .id
  simp only [G, List.length_map, List.length_range]; rw [encode_decodeFinFormula_eq k n]; dsimp only
  rcases n with - | m
  · simp
  · have hq : (m + 1) / 4 < m + 1 := Nat.div_lt_self (Nat.succ_pos m) (by decide)
    have hq1 : ((m + 1) / 4).unpair.1 < m + 1 := (Nat.unpair_left_le _).trans_lt hq
    have hq2 : ((m + 1) / 4).unpair.2 < m + 1 := (Nat.unpair_right_le _).trans_lt hq
    rcases (by omega : (m + 1) % 4 = 0 ∨ (m + 1) % 4 = 1 ∨
        (m + 1) % 4 = 2 ∨ (m + 1) % 4 = 3) with h | h | h | h <;> simp [h, stepPair, hq1, hq2]
/-- `FinFormula.var` is primitive recursive. -/
theorem primrec_finFormulaVar (k : ℕ) : Primrec (FinFormula.var : ℕ → FinFormula k) :=
  encode_iff.1 <| (nat_mul.comp (const 4) .id).of_eq fun _ ↦ rfl
/-- `FinFormula.const` is primitive recursive. -/
theorem primrec_finFormulaConst (k : ℕ) : Primrec (FinFormula.const : Fin k → FinFormula k) :=
  encode_iff.1 <| (nat_add.comp (nat_mul.comp (const 4) fin_val) (const 3)).of_eq fun _ ↦ rfl
/-- `FinFormula.max` is binary primitive recursive. -/
theorem primrec₂_finFormulaMax (k : ℕ) :
    Primrec₂ (FinFormula.max : FinFormula k → FinFormula k → FinFormula k) :=
  Primrec₂.encode_iff.1 <| (nat_add.comp (nat_mul.comp (const 4)
    (Primrec₂.natPair.comp (Primrec.encode.comp fst) (Primrec.encode.comp snd))) (const 1)).to₂
/-- `FinFormula.min` is binary primitive recursive. -/
theorem primrec₂_finFormulaMin (k : ℕ) :
    Primrec₂ (FinFormula.min : FinFormula k → FinFormula k → FinFormula k) :=
  Primrec₂.encode_iff.1 <| (nat_add.comp (nat_mul.comp (const 4)
    (Primrec₂.natPair.comp (Primrec.encode.comp fst) (Primrec.encode.comp snd))) (const 2)).to₂
/-- Structural recursion on `FinFormula k` is primitive recursive uniformly in `x : α`. -/
theorem primrec_finFormulaRecOn {k : ℕ} {α σ : Type*} [Primcodable α] [Primcodable σ]
    {φ : α → FinFormula k} (hφ : Primrec φ) {v : α → ℕ → σ} (hv : Primrec₂ v)
    {c : α → Fin k → σ} (hc : Primrec₂ c)
    {mx mn : α → FinFormula k → FinFormula k → σ → σ → σ}
    (hmx : Primrec fun p : α × FinFormula k × FinFormula k × σ × σ ↦
      mx p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
    (hmn : Primrec fun p : α × FinFormula k × FinFormula k × σ × σ ↦
      mn p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) :
    Primrec fun x ↦ FinFormula.rec (motive := fun _ ↦ σ) (v x) (c x) (mx x) (mn x) (φ x) := by
  let F (x : α) (f : FinFormula k) : σ :=
    FinFormula.rec (motive := fun _ ↦ σ) (v x) (c x) (mx x) (mn x) f
  let decodePair : ℕ → Option (FinFormula k × FinFormula k) := fun q ↦
    (decode (α := FinFormula k) q.unpair.1).bind fun ψ ↦
      (decode (α := FinFormula k) q.unpair.2).map fun χ ↦ (ψ, χ)
  have hdecPair : Primrec decodePair :=
    option_bind ((Primrec.decode (α := FinFormula k)).comp (fst.comp Primrec.unpair)) <| .mk <|
      option_map ((Primrec.decode (α := FinFormula k)).comp (snd.comp (Primrec.unpair.comp fst)))
        (.mk <| (snd.comp fst).pair snd)
  let valPair : List (Option σ) × ℕ → Option (σ × σ) := fun p ↦
    (p.1[p.2.unpair.1]?).bind id |>.bind fun s₁ ↦
      (p.1[p.2.unpair.2]?).bind id |>.map fun s₂ ↦ (s₁, s₂)
  have hvalPair : Primrec valPair :=
    option_bind (option_bind (list_getElem?.comp fst (fst.comp <| Primrec.unpair.comp snd)) snd) <|
      .mk <| option_map (option_bind (list_getElem?.comp (fst.comp fst)
        (snd.comp <| Primrec.unpair.comp (snd.comp fst))) snd) (.mk <| (snd.comp fst).pair snd)
  let stepBin : (α × List (Option σ)) × ℕ × ℕ → Option (Option σ) := fun p ↦
    let x := p.1.1; let IH := p.1.2; let m := p.2.1; let q := p.2.2
    some <| (decodePair q).bind fun fc ↦ (valPair (IH, q)).map fun ss ↦
      if m = 1 then mx x fc.1 fc.2 ss.1 ss.2 else mn x fc.1 fc.2 ss.1 ss.2
  have hstepBin : Primrec stepBin :=
    option_some_iff.2 <| option_bind (hdecPair.comp (snd.comp snd)) <| .mk <|
    option_map (hvalPair.comp ((snd.comp <| fst.comp fst).pair (snd.comp <| snd.comp fst))) <|
      .mk <|
    have hargs := (fst.comp <| fst.comp <| fst.comp fst).pair
      ((fst.comp <| snd.comp fst).pair ((snd.comp <| snd.comp fst).pair
        ((fst.comp snd).pair (snd.comp snd))))
    Primrec.ite (Primrec.eq.comp (fst.comp <| snd.comp <| fst.comp fst) (const 1))
      (hmx.comp hargs) (hmn.comp hargs)
  let G : α → List (Option σ) → Option (Option σ) := fun x IH ↦
    let n := IH.length; let q := n / 4; let m := n % 4
    if m = 0 then some (some (v x q))
    else if m = 1 ∨ m = 2 then stepBin ((x, IH), m, q)
    else some ((decode (α := Fin k) q).map (c x))
  have hG : Primrec₂ G := .mk <|
    have hn : Primrec fun p : α × List (Option σ) ↦ p.2.length := list_length.comp snd
    have hq : Primrec fun p : α × List (Option σ) ↦ p.2.length / 4 := nat_div.comp hn (const 4)
    have hm : Primrec fun p : α × List (Option σ) ↦ p.2.length % 4 := nat_mod.comp hn (const 4)
    Primrec.ite (Primrec.eq.comp hm (const 0))
      (option_some_iff.2 (option_some_iff.2 (hv.comp fst hq)))
      (Primrec.ite (PrimrecPred.or (Primrec.eq.comp hm (const 1)) (Primrec.eq.comp hm (const 2)))
        (hstepBin.comp ((fst.pair snd).pair (hm.pair hq))) (option_some_iff.2
          (option_map ((Primrec.decode (α := Fin k)).comp hq) (.mk <| hc.comp (fst.comp fst) snd))))
  have hrec : Primrec₂ fun x n ↦ (decode (α := FinFormula k) n).map (F x) := by
    refine nat_strong_rec (fun x n ↦ (decode (α := FinFormula k) n).map (F x)) hG fun x n ↦ ?_
    simp only [G, List.length_map, List.length_range]
    have hdec_eq : (decode : ℕ → Option (FinFormula k)) = decodeFinFormula k := rfl
    rcases n with - | m
    · simp only [Nat.zero_mod, ↓reduceIte, Nat.zero_div]; rw [hdec_eq, decodeFinFormula]; rfl
    · have hq : (m + 1) / 4 < m + 1 := Nat.div_lt_self (Nat.succ_pos m) (by decide)
      have hq1 : ((m + 1) / 4).unpair.1 < m + 1 := (Nat.unpair_left_le _).trans_lt hq
      have hq2 : ((m + 1) / 4).unpair.2 < m + 1 := (Nat.unpair_right_le _).trans_lt hq
      rcases (by omega : (m + 1) % 4 = 0 ∨ (m + 1) % 4 = 1 ∨
          (m + 1) % 4 = 2 ∨ (m + 1) % 4 = 3) with h | h | h | h
      · simp only [h, ↓reduceIte]
        rw [hdec_eq, decodeFinFormula_succ (m + 1) (Nat.succ_pos m)]; simp [h, F]
      · simp only [h, one_ne_zero, true_or, ↓reduceIte, stepBin, decodePair, valPair]
        rw [hdec_eq, decodeFinFormula_succ (m + 1) (Nat.succ_pos m)]
        simp only [h, List.getElem?_map, List.getElem?_range hq1, List.getElem?_range hq2]
        rcases h₁ : decodeFinFormula k ((m + 1) / 4).unpair.1 with - | ψ <;>
          rcases h₂ : decodeFinFormula k ((m + 1) / 4).unpair.2 with - | χ <;> simp [F, h₁, h₂]
      · simp only [h, (by decide : (2 : ℕ) ≠ 0), (by decide : (2 : ℕ) ≠ 1), or_true, ↓reduceIte,
          stepBin, decodePair, valPair]
        rw [hdec_eq, decodeFinFormula_succ (m + 1) (Nat.succ_pos m)]
        simp only [h, List.getElem?_map, List.getElem?_range hq1, List.getElem?_range hq2]
        rcases h₁ : decodeFinFormula k ((m + 1) / 4).unpair.1 with - | ψ <;>
          rcases h₂ : decodeFinFormula k ((m + 1) / 4).unpair.2 with - | χ <;> simp [F, h₁, h₂]
      · simp only [h, (by decide : (3 : ℕ) ≠ 0), (by decide : (3 : ℕ) ≠ 1),
          (by decide : (3 : ℕ) ≠ 2), or_self, ↓reduceIte]
        rw [hdec_eq, decodeFinFormula_succ (m + 1) (Nat.succ_pos m)]; simp only [h]
        by_cases hk : (m + 1) / 4 < k <;> simp [decode, decodeSubtype, hk, F]
  exact option_some_iff.1 <| (hrec.comp .id (encode_iff.2 hφ)).of_eq fun x ↦ by simp [F]
/-- `FinFormula.vars : FinFormula k → Finset ℕ` is primitive recursive. -/
theorem primrec_finFormulaVars (k : ℕ) : Primrec (FinFormula.vars : FinFormula k → Finset ℕ) := by
  have hunion : Primrec fun p : FinFormula k × FinFormula k × FinFormula k ×
      Finset ℕ × Finset ℕ ↦ p.2.2.2.1 ∪ p.2.2.2.2 := primrec₂_finsetUnion.comp
    (fst.comp <| snd.comp <| snd.comp snd) (snd.comp <| snd.comp <| snd.comp snd)
  refine (primrec_finFormulaRecOn (φ := fun x : FinFormula k ↦ x) Primrec.id
    (v := fun _ v ↦ {v}) (primrec_finsetSingleton.comp snd).to₂ (c := fun _ _ ↦ ∅) (const ∅).to₂
    (mx := fun _ _ _ s₁ s₂ ↦ s₁ ∪ s₂) hunion (mn := fun _ _ _ s₁ s₂ ↦ s₁ ∪ s₂) hunion).of_eq
    fun φ ↦ ?_
  induction φ <;> simp [*]
/-- Evaluation `FinFormula.eval X` is primitive recursive whenever `X : ℕ → Fin k` is. -/
theorem primrec_finFormulaEval {k : ℕ} {X : ℕ → Fin k} (hX : Primrec X) :
    Primrec (FinFormula.eval X : FinFormula k → Fin k) := by
  have hpair : Primrec fun p : FinFormula k × FinFormula k × FinFormula k × Fin k × Fin k ↦
      (p.2.2.2.1, p.2.2.2.2) :=
    (fst.comp <| snd.comp <| snd.comp snd).pair (snd.comp <| snd.comp <| snd.comp snd)
  have hmax : Primrec fun p : Fin k × Fin k ↦ Max.max p.1 p.2 :=
    encode_iff.1 <| (nat_max.comp (fin_val.comp fst) (fin_val.comp snd)).of_eq fun ⟨_, _⟩ ↦ rfl
  have hmin : Primrec fun p : Fin k × Fin k ↦ Min.min p.1 p.2 :=
    encode_iff.1 <| (nat_min.comp (fin_val.comp fst) (fin_val.comp snd)).of_eq fun ⟨_, _⟩ ↦ rfl
  refine (primrec_finFormulaRecOn (φ := fun x : FinFormula k ↦ x) Primrec.id
    (v := fun _ v ↦ X v) (hX.comp snd).to₂ (c := fun _ d ↦ d) snd.to₂
    (mx := fun _ _ _ a b ↦ Max.max a b) (hmax.comp hpair)
    (mn := fun _ _ _ a b ↦ Min.min a b) (hmin.comp hpair)).of_eq fun φ ↦ ?_
  induction φ <;> simp [*]

end FinFormulaPrimcodable

end PaperLib.Computability

/-! ### Non-vacuity and sharpness separation witnesses -/

namespace PaperLib.PropositionalLogic

open _root_.PropositionalLogic

section SeparationWitnesses

/-- Two-variable parity formula `var u ⊕ var v` encoded in `PropFormula ℕ`. -/
@[expose] def PropFormula.xorVar (u v : ℕ) : PropFormula ℕ :=
  .or (.and (.var u) (.neg (.var v))) (.and (.neg (.var u)) (.var v))
/-- Definitional equality for `PropFormula.xorVar`. -/
lemma PropFormula.xorVar_def (u v : ℕ) : PropFormula.xorVar u v =
    .or (.and (.var u) (.neg (.var v))) (.and (.neg (.var u)) (.var v)) := rfl
/-- Boolean evaluation of `PropFormula.xorVar u v`. -/
@[simp, grind =] lemma eval_xorVar (X : ℕ → Bool) (u v : ℕ) :
    eval X (PropFormula.xorVar u v) = xor (X u) (X v) := by
  simp only [PropFormula.xorVar_def, eval_or, eval_and, eval_var, eval_neg]
  cases X u <;> cases X v <;> rfl
/-- Variable set of `PropFormula.xorVar u v`. -/
@[simp, grind =] lemma vars_xorVar (u v : ℕ) :
    PropFormula.vars (PropFormula.xorVar u v) = {u, v} := by
  rw [PropFormula.xorVar_def]; ext x; simp

open PaperLib.PropositionalLogic.PropFormula

private lemma not_isLinear_of_eval_false {φ : PropFormula ℕ}
    (h0 : eval (fun _ ↦ false) φ = false)
    (h1 : eval (fun _ ↦ true) φ ≠ (linearSupport φ).fold xor false (fun _ ↦ true)) :
    ¬ IsLinear φ := fun hlin ↦ h1 (by rw [hlin.eval_eq_xor_linearSupport, h0]; simp)
/-- `var 0` belongs to every syntactic class (`IsManyOne`, `IsConjunctive`, `IsDisjunctive`,
`IsPositive`, `IsLinear`, `IsBTT 1`). -/
private theorem witness_var_in_all_classes :
    let φ : PropFormula ℕ := .var 0
    IsManyOne φ ∧ IsConjunctive φ ∧ IsDisjunctive φ ∧ IsPositive φ ∧ IsLinear φ ∧ IsBTT 1 φ := by
  refine ⟨⟨0, rfl⟩, isConjunctive_var 0, isDisjunctive_var 0,
    isPositive_var 0, ⟨false, {0}, by simp, fun X ↦ ?_⟩, IsManyOne.isBTT_one ⟨0, rfl⟩⟩
  rw [eval_var, Finset.fold_singleton]; cases X 0 <;> rfl
/-- `and (var 0) (var 1)` separates `IsConjunctive` (and `IsPositive`, `IsBTT 2`) from
`IsManyOne`, `IsDisjunctive`, `IsLinear`, and `IsBTT 1`. -/
private theorem witness_and_separations :
    let φ : PropFormula ℕ := .and (.var 0) (.var 1)
    IsConjunctive φ ∧ IsPositive φ ∧ IsBTT 2 φ ∧
      ¬ IsManyOne φ ∧ ¬ IsDisjunctive φ ∧ ¬ IsLinear φ ∧ ¬ IsBTT 1 φ := by
  refine ⟨by simp, by simp, by simp [isBTT_iff],
    (by rintro ⟨v, h⟩; cases h), by simp, ?_, by simp [isBTT_iff]⟩
  have hsupp : linearSupport (.and (.var 0) (.var 1)) = ∅ := by
    ext v; simp only [mem_linearSupport_iff, vars_and, vars_var,
      Finset.mem_union, Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
    rintro (rfl | rfl) <;> decide
  exact not_isLinear_of_eval_false rfl (by rw [hsupp, Finset.fold_empty]; decide)
/-- `or (var 0) (var 1)` separates `IsDisjunctive` (and `IsPositive`, `IsBTT 2`) from
`IsManyOne`, `IsConjunctive`, `IsLinear`, and `IsBTT 1`. -/
private theorem witness_or_separations :
    let φ : PropFormula ℕ := .or (.var 0) (.var 1)
    IsDisjunctive φ ∧ IsPositive φ ∧ IsBTT 2 φ ∧
      ¬ IsManyOne φ ∧ ¬ IsConjunctive φ ∧ ¬ IsLinear φ ∧ ¬ IsBTT 1 φ := by
  refine ⟨by simp, by simp, by simp [isBTT_iff],
    (by rintro ⟨v, h⟩; cases h), by simp, ?_, by simp [isBTT_iff]⟩
  have hsupp : linearSupport (.or (.var 0) (.var 1)) = {0, 1} := by
    ext v; simp only [mem_linearSupport_iff, vars_or, vars_var,
      Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun ⟨hv, _⟩ ↦ hv, fun hv ↦ ?_⟩
    rcases hv with rfl | rfl; exacts [⟨Or.inl rfl, by decide⟩, ⟨Or.inr rfl, by decide⟩]
  refine not_isLinear_of_eval_false rfl ?_
  rw [hsupp, Finset.fold_insert (by decide), Finset.fold_singleton]; decide
/-- `or (and (var 0) (var 1)) (var 2)` separates `IsPositive` from both `IsConjunctive` and
`IsDisjunctive`. -/
private theorem witness_positive_not_conjunctive_not_disjunctive :
    let φ : PropFormula ℕ := .or (.and (.var 0) (.var 1)) (.var 2)
    IsPositive φ ∧ ¬ IsConjunctive φ ∧ ¬ IsDisjunctive φ := by simp
/-- `neg (var 0)` separates `IsBTT 1` and `IsLinear` from `IsPositive` and `IsManyOne`. -/
private theorem witness_neg_var_separations :
    let φ : PropFormula ℕ := .neg (.var 0)
    IsBTT 1 φ ∧ IsLinear φ ∧ ¬ IsPositive φ ∧ ¬ IsManyOne φ := by
  have hbtt : IsBTT 1 (.neg (.var 0)) := by simp [isBTT_iff]
  exact ⟨hbtt, hbtt.isLinear_of_le_one, by simp, by rintro ⟨v, h⟩; cases h⟩
/-- `xorVar 0 1` separates `IsLinear` (and `IsBTT 2`) from `IsBTT 1`, `IsPositive`, and
`IsManyOne`. -/
private theorem witness_xor_separations :
    let φ := xorVar 0 1
    IsLinear φ ∧ IsBTT 2 φ ∧ ¬ IsBTT 1 φ ∧ ¬ IsPositive φ ∧ ¬ IsManyOne φ := by
  refine ⟨⟨false, {0, 1}, by rw [vars_xorVar], fun X ↦ ?_⟩,
    by simp [isBTT_iff], by simp [isBTT_iff],
    by rw [xorVar_def]; simp, by rw [xorVar_def]; rintro ⟨v, h⟩; cases h⟩
  rw [eval_xorVar, Finset.fold_insert (by decide), Finset.fold_singleton]
  cases X 0 <;> cases X 1 <;> rfl
/-- `and (var 0) (neg (var 1))` lies in `IsBTT 2` outside `IsPositive ∪ IsLinear ∪ IsBTT 1`. -/
private theorem witness_general_formula_separations :
    let φ : PropFormula ℕ := .and (.var 0) (.neg (.var 1))
    IsBTT 2 φ ∧ ¬ IsPositive φ ∧ ¬ IsLinear φ ∧ ¬ IsBTT 1 φ := by
  refine ⟨by simp [isBTT_iff], by simp, ?_, by simp [isBTT_iff]⟩
  have hsupp : linearSupport (.and (.var 0) (.neg (.var 1))) = {0} := by
    ext v; simp only [mem_linearSupport_iff, vars_and, vars_var, vars_neg,
      Finset.mem_union, Finset.mem_singleton]
    exact ⟨fun ⟨hv, hne⟩ ↦ hv.elim id (fun h1 ↦ absurd (by subst h1; decide) hne),
      fun h0 ↦ ⟨Or.inl h0, by subst h0; decide⟩⟩
  exact not_isLinear_of_eval_false rfl (by rw [hsupp, Finset.fold_singleton]; decide)
/-- Controlling-subset separation witnesses: `{0}` controls `and (var 0) (var 1)` whereas
`{0}` does not control `xorVar 0 1`. -/
private theorem witness_controls_separations :
    Controls (.and (.var 0) (.var 1)) {0} ∧ ¬ Controls (xorVar 0 1) {0} := by
  refine ⟨⟨fun _ ↦ false, fun X Y hX hY ↦ ?_⟩, fun ⟨a, ha⟩ ↦ ?_⟩
  · simp [hX 0 (Finset.mem_singleton_self 0), hY 0 (Finset.mem_singleton_self 0)]
  · let X : ℕ → Bool := fun v ↦ if v = 0 then a 0 else false
    let Y : ℕ → Bool := fun v ↦ if v = 0 then a 0 else true
    have heq := ha X Y (fun v hv ↦ by simp [Finset.mem_singleton.mp hv, X])
      (fun v hv ↦ by simp [Finset.mem_singleton.mp hv, Y])
    simp only [eval_xorVar, X, Y, ↓reduceIte, show (1 : ℕ) ≠ 0 by decide] at heq
    cases ha0 : a 0 <;> simp [ha0] at heq
/-- Multi-valued positive formula separation witnesses over `Fin 3`: `max (var 0) (var 1)` is
positive, whereas `const 1` is not positive. -/
private theorem witness_finFormula_three_separations :
    (FinFormula.max (.var 0) (.var 1) : FinFormula 3).IsPositive ∧
      ¬ (FinFormula.const (1 : Fin 3)).IsPositive := by simp

end SeparationWitnesses

end PaperLib.PropositionalLogic
