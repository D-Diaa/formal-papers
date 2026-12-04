/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.ModelTheory.GuardedFragment.FormulaEncoding

import Mathlib.Algebra.BigOperators.Fin

/-!
# Guarded Subformula Closures and Boolean Chart-Pruning Operators

Develops the pre-order subformula and guard closure (`subformulas`, `guardFormula`,
`closureFormulas`), syntactic well-guardedness Boolean checker (`wellGuardedBool`), variable-tuple
and subset enumerations (`tupleVal`, `tupleAt`, `maskSet`), and deterministic Boolean chart-pruning
operators (`chartBit`, `atomEvalSig`, `localEntryOk`, `isLocalChart`, `chartAgree`,
`pruneWitnessOk`, `pruneStep`, `prunedCharts`, `gfDecideSat`) for the equality-free Guarded Fragment
over `GFArityLang` and `Fin k`, proving fixed-point stabilization (`pruneStep_prunedCharts`) under
standard Lean axioms.

## Main declarations

* `PaperLib.GuardedFragment.subformulas`, `PaperLib.GuardedFragment.guardFormula`,
  `PaperLib.GuardedFragment.closureFormulas`: pre-order subformula list and `2 * M`-element closure.
* `PaperLib.GuardedFragment.wellGuardedBool`: Boolean checker for `GFFormula.WellGuarded`.
* `PaperLib.GuardedFragment.tupleVal`, `PaperLib.GuardedFragment.tupleAt`,
  `PaperLib.GuardedFragment.maskSet`: enumerations of `Fin k → Fin k` and `Finset (Fin k)`.
* `PaperLib.GuardedFragment.chartBit`, `PaperLib.GuardedFragment.atomEvalSig`,
  `PaperLib.GuardedFragment.localEntryOk`, `PaperLib.GuardedFragment.isLocalChart`,
  `PaperLib.GuardedFragment.chartAgree`, `PaperLib.GuardedFragment.pruneWitnessOk`,
  `PaperLib.GuardedFragment.pruneStep`, `PaperLib.GuardedFragment.prunedCharts`,
  `PaperLib.GuardedFragment.gfDecideSat`: Boolean chart coherence, overlap agreement, fixed-point
  pruning, and satisfiability decision operator.
* `PaperLib.GuardedFragment.pruneStep_prunedCharts`: `prunedCharts k φ₀` is a fixed point of
  `pruneStep k φ₀`.

## References

* E. Grädel (1999), "On the Restraining Power of Guards", *Journal of Symbolic Logic* **64**(4),
  1719–1742.
* M. Marx and Y. Venema (2007), "Local Variations on a Loose Theme: Modal Logic and Decidability",
  in *Finite Model Theory and Its Applications*, Springer, 371–429.
-/

public section

namespace PaperLib.GuardedFragment

open Computability FirstOrder FirstOrder.Language PaperLib.ModelTheory.GuardedFragment

/-! ### Section 1: Pre-Order Subformula Closure and Syntactic Well-Guardedness -/

private theorem getD_map_range {α : Type*} (n : ℕ) (f : ℕ → α) (d : α) {i : ℕ} (hi : i < n) :
    ((List.range n).map f).getD i d = f i := by
  have hiR : i < (List.range n).length := by simpa using hi
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hiR,
    List.getElem_range, Option.map_some, Option.getD_some]

private theorem getD_append_left {α : Type*} (l₁ l₂ : List α) (d : α) {i : ℕ}
    (hi : i < l₁.length) : (l₁ ++ l₂).getD i d = l₁.getD i d := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

private theorem getD_append_right {α : Type*} (l₁ l₂ : List α) (d : α) {i : ℕ}
    (hi : l₁.length ≤ i) : (l₁ ++ l₂).getD i d = l₂.getD (i - l₁.length) d := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_right hi]

private theorem not_if_or_if_eq_true (p q : Prop) [Decidable p] [Decidable q] :
    (!(if p then true else false) || (if q then true else false)) = true ↔ (p → q) := by
  by_cases hp : p
  · by_cases hq : q
    · simp [hp, hq]
    · simp [hp, hq]
  · simp [hp]

/-- Pre-order list of subformulas of a `GFFormula GFArityLang (Fin k)`, aligned 1-to-1 with
`GFFormula.encodeTokens`. -/
def subformulas {k : ℕ} : GFFormula GFArityLang (Fin k) → List (GFFormula GFArityLang (Fin k))
  | .top => [.top]
  | .rel r ts => [.rel r ts]
  | .not ψ => .not ψ :: subformulas ψ
  | .and ψ₁ ψ₂ => .and ψ₁ ψ₂ :: (subformulas ψ₁ ++ subformulas ψ₂)
  | .existsGuarded Y G ψ => .existsGuarded Y G ψ :: subformulas ψ

/-- Definitional unfolding of `PaperLib.GuardedFragment.subformulas`. -/
theorem subformulas_def {k : ℕ} (φ : GFFormula GFArityLang (Fin k)) :
    subformulas φ = match φ with
      | .top => [.top]
      | .rel r ts => [.rel r ts]
      | .not ψ => .not ψ :: subformulas ψ
      | .and ψ₁ ψ₂ => .and ψ₁ ψ₂ :: (subformulas ψ₁ ++ subformulas ψ₂)
      | .existsGuarded Y G ψ => .existsGuarded Y G ψ :: subformulas ψ := by
  cases φ with
  | top | rel _ _ | not _ | and _ _ | existsGuarded _ _ _ => rfl

/-- `subformulas .top` is the singleton `[.top]`. -/
@[simp]
theorem subformulas_top {k : ℕ} :
    subformulas (.top : GFFormula GFArityLang (Fin k)) = [.top] := by rfl

/-- Every `subformulas φ` list is nonempty (`0 < length`). -/
theorem length_subformulas_pos {k : ℕ} (φ : GFFormula GFArityLang (Fin k)) :
    0 < (subformulas φ).length := by
  cases φ with
  | top | rel _ _ | not _ | and _ _ | existsGuarded _ _ _ => simp [subformulas]

/-- The head (`getD 0 .top`) of `subformulas φ` is `φ` itself. -/
theorem getD_zero_subformulas {k : ℕ} (φ : GFFormula GFArityLang (Fin k)) :
    (subformulas φ).getD 0 .top = φ := by
  cases φ with
  | top | rel _ _ | not _ | and _ _ | existsGuarded _ _ _ => rfl

/-- The length of `subformulas φ` equals `(GFFormula.encodeTokens φ).length`. -/
theorem length_subformulas_eq_length_encodeTokens {k : ℕ} (φ : GFFormula GFArityLang (Fin k)) :
    (subformulas φ).length = (GFFormula.encodeTokens φ).length := by
  induction φ with
  | top | rel _ _ => simp [subformulas]
  | not _ ih | existsGuarded _ _ _ ih => simp [subformulas, ih]
  | and _ _ ih₁ ih₂ => simp [subformulas, ih₁, ih₂]

/-- Contiguous subtree slice alignment between `subformulas φ` and `GFFormula.encodeTokens φ`. -/
theorem subformulas_slice_and_encodeTokens_drop {k : ℕ} (φ : GFFormula GFArityLang (Fin k))
    {i : ℕ} (hi : i < (subformulas φ).length) :
    let ψ := (subformulas φ).getD i .top
    i + (subformulas ψ).length ≤ (subformulas φ).length ∧
      (∀ j < (subformulas ψ).length,
        (subformulas φ).getD (i + j) .top = (subformulas ψ).getD j .top) ∧
      (GFFormula.encodeTokens φ).drop i =
        GFFormula.encodeTokens ψ ++
          (GFFormula.encodeTokens φ).drop (i + (subformulas ψ).length) := by
  induction φ generalizing i with
  | top =>
    simp only [subformulas, List.length_singleton] at hi
    obtain rfl : i = 0 := by omega
    rw [getD_zero_subformulas]
    refine ⟨le_rfl, fun j _ ↦ by rw [Nat.zero_add], ?_⟩
    rw [Nat.zero_add, List.drop_zero, length_subformulas_eq_length_encodeTokens,
      List.drop_length, List.append_nil]
  | rel r ts =>
    simp only [subformulas, List.length_singleton] at hi
    obtain rfl : i = 0 := by omega
    rw [getD_zero_subformulas]
    refine ⟨le_rfl, fun j _ ↦ by rw [Nat.zero_add], ?_⟩
    rw [Nat.zero_add, List.drop_zero, length_subformulas_eq_length_encodeTokens,
      List.drop_length, List.append_nil]
  | not χ ih =>
    cases i with
    | zero =>
      rw [getD_zero_subformulas]
      refine ⟨by omega, fun j _ ↦ by rw [Nat.zero_add], ?_⟩
      rw [Nat.zero_add, List.drop_zero, length_subformulas_eq_length_encodeTokens,
        List.drop_length, List.append_nil]
    | succ i' =>
      simp only [subformulas, List.length_cons] at hi
      have hhd : (subformulas (.not χ)).getD (i' + 1) .top = (subformulas χ).getD i' .top := rfl
      rw [hhd]
      obtain ⟨hb, hsl, htok⟩ := ih (i := i') (by omega)
      have hlen_c : (subformulas (.not χ)).length = (subformulas χ).length + 1 := rfl
      refine ⟨?_, fun j hj ↦ ?_, ?_⟩
      · rw [hlen_c]
        omega
      · rw [show i' + 1 + j = (i' + j) + 1 by omega]
        exact hsl j hj
      · rw [GFFormula.encodeTokens_not, List.drop_succ_cons,
          show i' + 1 + (subformulas ((subformulas χ).getD i' .top)).length =
            (i' + (subformulas ((subformulas χ).getD i' .top)).length) + 1 by omega,
          List.drop_succ_cons]
        exact htok
  | existsGuarded Y G χ ih =>
    cases i with
    | zero =>
      rw [getD_zero_subformulas]
      refine ⟨by omega, fun j _ ↦ by rw [Nat.zero_add], ?_⟩
      rw [Nat.zero_add, List.drop_zero, length_subformulas_eq_length_encodeTokens,
        List.drop_length, List.append_nil]
    | succ i' =>
      simp only [subformulas, List.length_cons] at hi
      have hhd : (subformulas (.existsGuarded Y G χ)).getD (i' + 1) .top =
          (subformulas χ).getD i' .top := rfl
      rw [hhd]
      obtain ⟨hb, hsl, htok⟩ := ih (i := i') (by omega)
      have hlen_c : (subformulas (.existsGuarded Y G χ)).length = (subformulas χ).length + 1 := rfl
      refine ⟨?_, fun j hj ↦ ?_, ?_⟩
      · rw [hlen_c]
        omega
      · rw [show i' + 1 + j = (i' + j) + 1 by omega]
        exact hsl j hj
      · rw [GFFormula.encodeTokens_existsGuarded, List.drop_succ_cons,
          show i' + 1 + (subformulas ((subformulas χ).getD i' .top)).length =
            (i' + (subformulas ((subformulas χ).getD i' .top)).length) + 1 by omega,
          List.drop_succ_cons]
        exact htok
  | and χ₁ χ₂ ih₁ ih₂ =>
    cases i with
    | zero =>
      rw [getD_zero_subformulas]
      refine ⟨by omega, fun j _ ↦ by rw [Nat.zero_add], ?_⟩
      rw [Nat.zero_add, List.drop_zero, length_subformulas_eq_length_encodeTokens,
        List.drop_length, List.append_nil]
    | succ i' =>
      simp only [subformulas, List.length_cons, List.length_append] at hi
      have hlen₁ := length_subformulas_eq_length_encodeTokens χ₁
      have hlen_c : (subformulas (.and χ₁ χ₂)).length =
          (subformulas χ₁).length + (subformulas χ₂).length + 1 := by simp [subformulas]
      by_cases hlt : i' < (subformulas χ₁).length
      · have hhead : (subformulas (.and χ₁ χ₂)).getD (i' + 1) .top =
            (subformulas χ₁).getD i' .top := getD_append_left _ _ GFFormula.top hlt
        rw [hhead]
        obtain ⟨hb, hsl, htok⟩ := ih₁ (i := i') hlt
        refine ⟨?_, fun j hj ↦ ?_, ?_⟩
        · rw [hlen_c]
          omega
        · rw [show i' + 1 + j = (i' + j) + 1 by omega]
          exact (getD_append_left (subformulas χ₁) (subformulas χ₂) GFFormula.top
            (by omega)).trans (hsl j hj)
        · rw [GFFormula.encodeTokens_and, List.drop_succ_cons,
            show i' + 1 + (subformulas ((subformulas χ₁).getD i' .top)).length =
              (i' + (subformulas ((subformulas χ₁).getD i' .top)).length) + 1 by omega,
            List.drop_succ_cons, List.drop_append_of_le_length (by omega),
            List.drop_append_of_le_length (by omega), htok, List.append_assoc]
      · let i₂ := i' - (subformulas χ₁).length
        have hi₂ : i₂ < (subformulas χ₂).length := by omega
        have hge : (subformulas χ₁).length ≤ i' := by omega
        have hhead : (subformulas (.and χ₁ χ₂)).getD (i' + 1) .top =
            (subformulas χ₂).getD i₂ .top := getD_append_right _ _ GFFormula.top hge
        rw [hhead]
        obtain ⟨hb, hsl, htok⟩ := ih₂ (i := i₂) hi₂
        refine ⟨?_, fun j hj ↦ ?_, ?_⟩
        · rw [hlen_c]
          omega
        · rw [show i' + 1 + j = (i' + j) + 1 by omega]
          have hgr := getD_append_right (subformulas χ₁) (subformulas χ₂) GFFormula.top
            (i := i' + j) (by omega)
          rw [show i' + j - (subformulas χ₁).length = i₂ + j by omega] at hgr
          exact hgr.trans (hsl j hj)
        · let Lψ := (subformulas ((subformulas χ₂).getD i₂ .top)).length
          have hd1 : (GFFormula.encodeTokens χ₁ ++ GFFormula.encodeTokens χ₂).drop i' =
              (GFFormula.encodeTokens χ₂).drop i₂ := by
            rw [List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append, ← hlen₁]
          have hd2 : (GFFormula.encodeTokens χ₁ ++ GFFormula.encodeTokens χ₂).drop (i' + Lψ) =
              (GFFormula.encodeTokens χ₂).drop (i₂ + Lψ) := by
            rw [List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append, ← hlen₁,
              show i' + Lψ - (subformulas χ₁).length = i₂ + Lψ by omega]
          rw [GFFormula.encodeTokens_and, List.drop_succ_cons,
            show i' + 1 + Lψ = (i' + Lψ) + 1 by omega, List.drop_succ_cons, hd1, hd2]
          exact htok

/-- Child-index lookup formulas in `subformulas φ₀` for `.not`, `.existsGuarded`, and `.and`. -/
theorem subformulas_children {k : ℕ} (φ₀ : GFFormula GFArityLang (Fin k)) {i : ℕ}
    (hi : i < (subformulas φ₀).length) :
    (∀ χ, (subformulas φ₀).getD i .top = .not χ →
      i + 1 < (subformulas φ₀).length ∧ (subformulas φ₀).getD (i + 1) .top = χ) ∧
    (∀ Y G χ, (subformulas φ₀).getD i .top = .existsGuarded Y G χ →
      i + 1 < (subformulas φ₀).length ∧ (subformulas φ₀).getD (i + 1) .top = χ) ∧
    (∀ χ₁ χ₂, (subformulas φ₀).getD i .top = .and χ₁ χ₂ →
      i + 1 < (subformulas φ₀).length ∧ (subformulas φ₀).getD (i + 1) .top = χ₁ ∧
      i + 1 + (subformulas χ₁).length < (subformulas φ₀).length ∧
      (subformulas φ₀).getD (i + 1 + (subformulas χ₁).length) .top = χ₂) := by
  obtain ⟨hb, hsl, _⟩ := subformulas_slice_and_encodeTokens_drop φ₀ hi
  refine ⟨fun χ hχ ↦ ?_, fun Y G χ hχ ↦ ?_, fun χ₁ χ₂ hχ ↦ ?_⟩
  · rw [hχ] at hb hsl
    have hpos := length_subformulas_pos χ
    have hb' : i + ((subformulas χ).length + 1) ≤ (subformulas φ₀).length := hb
    exact ⟨by omega, (hsl 1 (Nat.succ_lt_succ hpos)).trans (getD_zero_subformulas χ)⟩
  · rw [hχ] at hb hsl
    have hpos := length_subformulas_pos χ
    have hb' : i + ((subformulas χ).length + 1) ≤ (subformulas φ₀).length := hb
    exact ⟨by omega, (hsl 1 (Nat.succ_lt_succ hpos)).trans (getD_zero_subformulas χ)⟩
  · rw [hχ] at hb hsl
    have hpos₁ := length_subformulas_pos χ₁
    have hpos₂ := length_subformulas_pos χ₂
    simp only [subformulas, List.length_cons, List.length_append] at hb
    have hlt1 : 1 < (subformulas (.and χ₁ χ₂)).length := by
      simp only [subformulas, List.length_cons, List.length_append]
      omega
    have hlt2 : 1 + (subformulas χ₁).length < (subformulas (.and χ₁ χ₂)).length := by
      simp only [subformulas, List.length_cons, List.length_append]
      omega
    have hleft := hsl 1 hlt1
    have hright := hsl (1 + (subformulas χ₁).length) hlt2
    refine ⟨by omega, ?_, by omega, ?_⟩
    · exact hleft.trans ((getD_append_left (subformulas χ₁) (subformulas χ₂)
        GFFormula.top hpos₁).trans (getD_zero_subformulas χ₁))
    · rw [show i + (1 + (subformulas χ₁).length) = i + 1 + (subformulas χ₁).length by omega,
        Nat.add_comm 1 (subformulas χ₁).length] at hright
      have hr0 : (subformulas (.and χ₁ χ₂)).getD ((subformulas χ₁).length + 1) .top = χ₂ := by
        change (subformulas χ₁ ++ subformulas χ₂).getD (subformulas χ₁).length .top = χ₂
        rw [getD_append_right _ _ GFFormula.top le_rfl, Nat.sub_self, getD_zero_subformulas]
      exact hright.trans hr0

/-- Atomic guard formula extracted from an existential guarded formula (`.top` on non-quantifier
constructors). -/
def guardFormula {k : ℕ} : GFFormula GFArityLang (Fin k) → GFFormula GFArityLang (Fin k)
  | .existsGuarded _ G _ => .rel G.R G.ts
  | _ => .top

/-- Definitional unfolding of `PaperLib.GuardedFragment.guardFormula`. -/
theorem guardFormula_def {k : ℕ} (φ : GFFormula GFArityLang (Fin k)) :
    guardFormula φ = match φ with
      | .existsGuarded _ G _ => .rel G.R G.ts
      | _ => .top := by
  cases φ with
  | top | rel _ _ | not _ | and _ _ | existsGuarded _ _ _ => rfl

/-- `guardFormula` extracts `.rel G.R G.ts` on `.existsGuarded`. -/
@[simp]
theorem guardFormula_existsGuarded {k : ℕ} (Y : Finset (Fin k)) (G : GFGuard GFArityLang (Fin k))
    (ψ : GFFormula GFArityLang (Fin k)) :
    guardFormula (.existsGuarded Y G ψ) = .rel G.R G.ts := by rfl

/-- The `2 * M`-element closure list combining `subformulas φ₀` with its mapped guard atoms. -/
def closureFormulas {k : ℕ} (φ₀ : GFFormula GFArityLang (Fin k)) :
    List (GFFormula GFArityLang (Fin k)) :=
  subformulas φ₀ ++ (subformulas φ₀).map guardFormula

/-- Definitional unfolding of `PaperLib.GuardedFragment.closureFormulas`. -/
theorem closureFormulas_def {k : ℕ} (φ₀ : GFFormula GFArityLang (Fin k)) :
    closureFormulas φ₀ = subformulas φ₀ ++ (subformulas φ₀).map guardFormula := by rfl

/-- `(closureFormulas φ₀).length = 2 * (subformulas φ₀).length`. -/
@[simp]
theorem length_closureFormulas {k : ℕ} (φ₀ : GFFormula GFArityLang (Fin k)) :
    (closureFormulas φ₀).length = 2 * (subformulas φ₀).length := by
  simp [closureFormulas, Nat.two_mul]

/-- Lower-half lookup `i < M` in `closureFormulas φ₀` equals `(subformulas φ₀).getD i .top`. -/
theorem getD_closureFormulas_lt {k : ℕ} (φ₀ : GFFormula GFArityLang (Fin k)) {i : ℕ}
    (hi : i < (subformulas φ₀).length) :
    (closureFormulas φ₀).getD i .top = (subformulas φ₀).getD i .top :=
  getD_append_left _ _ GFFormula.top hi

/-- Upper-half lookup `M + i` (`i < M`) in `closureFormulas φ₀` equals `guardFormula` at `i`. -/
theorem getD_closureFormulas_add {k : ℕ} (φ₀ : GFFormula GFArityLang (Fin k)) {i : ℕ}
    (hi : i < (subformulas φ₀).length) :
    (closureFormulas φ₀).getD ((subformulas φ₀).length + i) .top =
      guardFormula ((subformulas φ₀).getD i .top) := by
  rw [closureFormulas_def, getD_append_right _ _ GFFormula.top (Nat.le_add_right _ _),
    Nat.add_sub_cancel_left]
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi, Option.map_some,
    Option.getD_some, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]

/-- Boolean checker for syntactic well-guardedness `GFFormula.WellGuarded`. -/
def wellGuardedBool {k : ℕ} : GFFormula GFArityLang (Fin k) → Bool
  | .top => true
  | .rel _ _ => true
  | .not ψ => wellGuardedBool ψ
  | .and ψ₁ ψ₂ => wellGuardedBool ψ₁ && wellGuardedBool ψ₂
  | .existsGuarded Y G ψ =>
      (List.finRange k).all (fun v ↦
        (!(if v ∈ ψ.freeVars then true else false) || (if v ∈ G.vars then true else false)) &&
        (!(if v ∈ Y then true else false) || (if v ∈ G.vars then true else false))) &&
      wellGuardedBool ψ

/-- Definitional unfolding of `PaperLib.GuardedFragment.wellGuardedBool`. -/
theorem wellGuardedBool_def {k : ℕ} (φ : GFFormula GFArityLang (Fin k)) :
    wellGuardedBool φ = match φ with
      | .top => true
      | .rel _ _ => true
      | .not ψ => wellGuardedBool ψ
      | .and ψ₁ ψ₂ => wellGuardedBool ψ₁ && wellGuardedBool ψ₂
      | .existsGuarded Y G ψ =>
          (List.finRange k).all (fun v ↦
            (!(if v ∈ ψ.freeVars then true else false) || (if v ∈ G.vars then true else false)) &&
            (!(if v ∈ Y then true else false) || (if v ∈ G.vars then true else false))) &&
          wellGuardedBool ψ := by
  cases φ with
  | top | rel _ _ | not _ | and _ _ | existsGuarded _ _ _ => rfl

/-- `wellGuardedBool .top = true`. -/
@[simp]
theorem wellGuardedBool_top {k : ℕ} :
    wellGuardedBool (.top : GFFormula GFArityLang (Fin k)) = true := by rfl

/-- `wellGuardedBool φ = true` if and only if `φ.WellGuarded`. -/
theorem wellGuardedBool_eq_true_iff {k : ℕ} (φ : GFFormula GFArityLang (Fin k)) :
    wellGuardedBool φ = true ↔ φ.WellGuarded := by
  induction φ with
  | top | rel _ _ => simp [wellGuardedBool]
  | not ψ ih => simpa [wellGuardedBool] using ih
  | and ψ₁ ψ₂ ih₁ ih₂ => simp [wellGuardedBool, ih₁, ih₂]
  | existsGuarded Y G ψ ih =>
    simp only [wellGuardedBool, Bool.and_eq_true, List.all_eq_true, List.mem_finRange,
      forall_const, not_if_or_if_eq_true, ih, GFFormula.wellGuarded_existsGuarded,
      Finset.subset_iff]
    exact ⟨fun ⟨h, hψ⟩ ↦ ⟨fun v hv ↦ (h v).1 hv, fun v hv ↦ (h v).2 hv, hψ⟩,
      fun ⟨hfv, hY, hψ⟩ ↦ ⟨fun v ↦ ⟨fun hv ↦ hfv hv, fun hv ↦ hY hv⟩, hψ⟩⟩

/-- Every subformula in `subformulas φ` of a well-guarded formula `φ` is well-guarded. -/
theorem wellGuarded_of_mem_subformulas {k : ℕ} {φ ψ : GFFormula GFArityLang (Fin k)}
    (hwg : φ.WellGuarded) (hmem : ψ ∈ subformulas φ) : ψ.WellGuarded := by
  induction φ with
  | top | rel _ _ =>
    simp only [subformulas, List.mem_singleton] at hmem
    exact hmem ▸ hwg
  | not χ ih =>
    rcases List.mem_cons.mp hmem with rfl | hm
    · exact hwg
    · exact ih hwg hm
  | and χ₁ χ₂ ih₁ ih₂ =>
    rcases List.mem_cons.mp hmem with rfl | hm
    · exact hwg
    · rcases List.mem_append.mp hm with hm₁ | hm₂
      · exact ih₁ hwg.1 hm₁
      · exact ih₂ hwg.2 hm₂
  | existsGuarded Y G χ ih =>
    rcases List.mem_cons.mp hmem with rfl | hm
    · exact hwg
    · exact ih hwg.2.2 hm

/-- Flat index-level characterization of `wellGuardedBool φ₀` over `subformulas φ₀`. -/
theorem wellGuardedBool_eq_all_subformulas {k : ℕ} (φ₀ : GFFormula GFArityLang (Fin k)) :
    wellGuardedBool φ₀ =
      (List.range (subformulas φ₀).length).all fun i ↦
        match (subformulas φ₀).getD i .top with
        | .existsGuarded Y G _ =>
            (List.finRange k).all fun v ↦
              (!(if v ∈ ((subformulas φ₀).getD (i + 1) .top).freeVars then true else false) ||
                (if v ∈ G.vars then true else false)) &&
              (!(if v ∈ Y then true else false) || (if v ∈ G.vars then true else false))
        | _ => true := by
  apply Bool.eq_iff_iff.mpr
  rw [wellGuardedBool_eq_true_iff, List.all_eq_true]
  constructor
  · intro hwg i hi
    rw [List.mem_range] at hi
    cases hψ : (subformulas φ₀).getD i .top with
    | top | rel _ _ | not _ | and _ _ => rfl
    | existsGuarded Y G χ =>
      have hmem : GFFormula.existsGuarded Y G χ ∈ subformulas φ₀ := by
        rw [← hψ, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
        exact List.getElem_mem hi
      obtain ⟨hfv, hY, _⟩ := wellGuarded_of_mem_subformulas hwg hmem
      obtain ⟨_, hch⟩ := (subformulas_children φ₀ hi).2.1 Y G χ hψ
      rw [hch]
      simp only [List.all_eq_true, List.mem_finRange, forall_const, Bool.and_eq_true,
        not_if_or_if_eq_true]
      exact fun v ↦ ⟨fun hv ↦ hfv hv, fun hv ↦ hY hv⟩
  · intro hall
    suffices hrec : ∀ i < (subformulas φ₀).length, ((subformulas φ₀).getD i .top).WellGuarded by
      have h0 := hrec 0 (length_subformulas_pos φ₀)
      rwa [getD_zero_subformulas] at h0
    intro i hi
    generalize hs : (subformulas ((subformulas φ₀).getD i .top)).length = s
    induction s using Nat.strong_induction_on generalizing i with
    | ind s ih =>
      cases hψ : (subformulas φ₀).getD i .top with
      | top | rel _ _ => trivial
      | not χ =>
        obtain ⟨hi1, h1⟩ := (subformulas_children φ₀ hi).1 χ hψ
        simp only [hψ, subformulas, List.length_cons] at hs
        have hch := ih (subformulas χ).length (by omega) (i + 1) hi1 (by rw [h1])
        rwa [h1] at hch
      | and χ₁ χ₂ =>
        obtain ⟨hi1, h1, hi2, h2⟩ := (subformulas_children φ₀ hi).2.2 χ₁ χ₂ hψ
        simp only [hψ, subformulas, List.length_cons, List.length_append] at hs
        have hch₁ := ih (subformulas χ₁).length (by omega) (i + 1) hi1 (by rw [h1])
        have hch₂ := ih (subformulas χ₂).length (by omega) (i + 1 + (subformulas χ₁).length)
          hi2 (by rw [h2])
        rw [h1] at hch₁
        rw [h2] at hch₂
        exact ⟨hch₁, hch₂⟩
      | existsGuarded Y G χ =>
        obtain ⟨hi1, h1⟩ := (subformulas_children φ₀ hi).2.1 Y G χ hψ
        simp only [hψ, subformulas, List.length_cons] at hs
        have hloc := hall i (List.mem_range.mpr hi)
        rw [hψ, h1] at hloc
        simp only [List.all_eq_true, List.mem_finRange, forall_const, Bool.and_eq_true,
          not_if_or_if_eq_true] at hloc
        have hch := ih (subformulas χ).length (by omega) (i + 1) hi1 (by rw [h1])
        rw [h1] at hch
        exact ⟨fun v hv ↦ (hloc v).1 hv, fun v hv ↦ (hloc v).2 hv, hch⟩

/-! ### Section 2: Variable-Tuple and Subset Enumerations -/

/-- Base-`k` digit `(t / k ^ v) % k` extracting coordinate `v` of tuple index `t`. -/
def tupleVal (k t v : ℕ) : ℕ :=
  (t / k ^ v) % k

/-- Definitional unfolding of `PaperLib.GuardedFragment.tupleVal`. -/
theorem tupleVal_def (k t v : ℕ) : tupleVal k t v = (t / k ^ v) % k := by rfl

private theorem tupleVal_lt {k : ℕ} (t : ℕ) (v : Fin k) : tupleVal k t v.1 < k :=
  Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) v.2)

/-- Variable-tuple map `Fin k → Fin k` indexed by `t : ℕ` (`0 ≤ t < k ^ k`). -/
def tupleAt (k t : ℕ) (v : Fin k) : Fin k :=
  ⟨tupleVal k t v.1, tupleVal_lt t v⟩

/-- Definitional unfolding of `PaperLib.GuardedFragment.tupleAt`. -/
theorem tupleAt_def (k t : ℕ) (v : Fin k) :
    (tupleAt k t v).1 = tupleVal k t v.1 := by rfl

private theorem baseDigits_lt_and_extract {b : ℕ} :
    ∀ (n : ℕ) (d : Fin n → ℕ), (∀ i : Fin n, d i < b) →
      (∑ i : Fin n, d i * b ^ i.1) < b ^ n ∧
        ∀ j : Fin n, ((∑ i : Fin n, d i * b ^ i.1) / b ^ j.1) % b = d j
  | 0, _, _ => ⟨by simp, fun j ↦ j.elim0⟩
  | n + 1, d, hd => by
    have hb : 0 < b := Nat.lt_of_le_of_lt (Nat.zero_le _) (hd 0)
    obtain ⟨hlt, hext⟩ := baseDigits_lt_and_extract n (fun i ↦ d i.succ) (fun i ↦ hd i.succ)
    let S := ∑ i : Fin n, d i.succ * b ^ i.1
    have hS1 : S + 1 ≤ b ^ n := hlt
    have hsum : (∑ i : Fin (n + 1), d i * b ^ i.1) = d 0 + S * b := by
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ, ← mul_assoc,
        Finset.sum_mul, S]
    refine ⟨?_, fun j ↦ ?_⟩
    · rw [hsum, pow_succ]
      calc d 0 + S * b < b + S * b := Nat.add_lt_add_right (hd 0) _
        _ = (S + 1) * b := by ring
        _ ≤ b ^ n * b := Nat.mul_le_mul_right b hS1
    · refine Fin.cases ?_ (fun j' ↦ ?_) j
      · rw [hsum, Fin.val_zero, pow_zero, Nat.div_one, Nat.add_mul_mod_self_right,
          Nat.mod_eq_of_lt (hd 0)]
      · rw [hsum, Fin.val_succ, pow_succ', ← Nat.div_div_eq_div_mul,
          Nat.add_mul_div_right _ _ hb, Nat.div_eq_of_lt (hd 0), zero_add]
        exact hext j'

/-- Every assignment `τ : Fin k → Fin k` is realized as `tupleAt k t` for some `t < k ^ k`. -/
theorem exists_tupleAt_eq {k : ℕ} (τ : Fin k → Fin k) :
    ∃ t < k ^ k, tupleAt k t = τ := by
  obtain ⟨hlt, hext⟩ := baseDigits_lt_and_extract k (fun v ↦ (τ v).1) (fun v ↦ (τ v).2)
  exact ⟨∑ v : Fin k, (τ v).1 * k ^ v.1, hlt, funext fun v ↦ Fin.ext (hext v)⟩

/-- Bit retrieval at `idx` from `encodeBinaryNat (natOfBits L)` agrees with `L.getD idx false`. -/
theorem getD_encodeBinaryNat_natOfBits (L : List Bool) (idx : ℕ) :
    (encodeBinaryNat (natOfBits L)).getD idx false = L.getD idx false := by
  rw [← stripTrailingFalse_eq_encodeBinaryNat]
  induction L using List.reverseRecOn with
  | nil => rfl
  | append_singleton xs b ih =>
    cases b
    · rw [stripTrailingFalse_append_false, ih]
      by_cases h : idx < xs.length
      · exact (getD_append_left xs [false] false h).symm
      · rw [getD_append_right xs [false] false (by omega), List.getD_eq_getElem?_getD,
          List.getElem?_eq_none (by omega), Option.getD_none]
        by_cases heq : idx - xs.length = 0
        · simp [heq]
        · have hge1 : [false].length ≤ idx - xs.length := by
            simp only [List.length_singleton]
            omega
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge1, Option.getD_none]
    · rw [stripTrailingFalse_append_true]

/-- Finite variable subset `U ⊆ Fin k` decoded from bitmask `u : ℕ` (`0 ≤ u < 2 ^ k`). -/
def maskSet (k u : ℕ) : Finset (Fin k) :=
  Finset.univ.filter (fun v : Fin k ↦ (encodeBinaryNat u).getD v.1 false = true)

/-- Definitional unfolding of `PaperLib.GuardedFragment.maskSet`. -/
theorem maskSet_def (k u : ℕ) :
    maskSet k u =
      Finset.univ.filter (fun v : Fin k ↦ (encodeBinaryNat u).getD v.1 false = true) := by
  rfl

/-- Membership in `maskSet k u` holds iff bit `v.1` of `encodeBinaryNat u` is `true`. -/
@[simp]
theorem mem_maskSet_iff {k u : ℕ} {v : Fin k} :
    v ∈ maskSet k u ↔ (encodeBinaryNat u).getD v.1 false = true := by
  simp [maskSet]

/-- Every finite subset `U : Finset (Fin k)` equals `maskSet k u` for some `u < 2 ^ k`. -/
theorem exists_maskSet_eq {k : ℕ} (U : Finset (Fin k)) :
    ∃ u < 2 ^ k, maskSet k u = U := by
  let L : List Bool := (List.finRange k).map fun v ↦ if v ∈ U then true else false
  have hlen : L.length = k := by simp [L]
  refine ⟨natOfBits L, by simpa only [hlen] using natOfBits_lt_two_pow L, ?_⟩
  ext v
  rw [mem_maskSet_iff, getD_encodeBinaryNat_natOfBits]
  simp [L, List.getD_eq_getElem?_getD]

/-! ### Section 3: Boolean Charts, Coherence, Overlap Agreement, and Fixed-Point Pruning -/

/-- Bit lookup `(encodeBinaryNat c).getD (i * K + t) false` for closure index `i` and tuple `t` in
chart `c`. -/
def chartBit (K c i t : ℕ) : Bool :=
  (encodeBinaryNat c).getD (i * K + t) false

/-- Definitional unfolding of `PaperLib.GuardedFragment.chartBit`. -/
theorem chartBit_def (K c i t : ℕ) :
    chartBit K c i t = (encodeBinaryNat c).getD (i * K + t) false := by rfl

/-- Evaluated relational signature `some (r, [τ(ts 0), ..., τ(ts (n - 1))])` on atomic formulas and
`none` on non-atomic formulas. -/
def atomEvalSig {k : ℕ} (t : ℕ) : GFFormula GFArityLang (Fin k) → Option (ℕ × List ℕ)
  | .rel (n := n) r ts => some (r, (List.finRange n).map fun j ↦ tupleVal k t (ts j).1)
  | _ => none

/-- Definitional unfolding of `PaperLib.GuardedFragment.atomEvalSig`. -/
theorem atomEvalSig_def {k : ℕ} (t : ℕ) (ψ : GFFormula GFArityLang (Fin k)) :
    atomEvalSig t ψ = match ψ with
      | .rel (n := n) r ts => some (r, (List.finRange n).map fun j ↦ tupleVal k t (ts j).1)
      | _ => none := by
  cases ψ with
  | top | rel _ _ | not _ | and _ _ | existsGuarded _ _ _ => rfl

/-- Entry-level Boolean coherence of chart `c` at closure index `i` and tuple `t`. -/
def localEntryOk (k : ℕ) (φ₀ : GFFormula GFArityLang (Fin k)) (c i t : ℕ) : Bool :=
  let M := (subformulas φ₀).length
  let K := k ^ k
  let C := closureFormulas φ₀
  let ψ := C.getD i .top
  (match ψ with
    | .top => chartBit K c i t
    | .rel _ _ => true
    | .not _ => chartBit K c i t == !chartBit K c (i + 1) t
    | .and χ₁ _ =>
        chartBit K c i t ==
          (chartBit K c (i + 1) t && chartBit K c (i + 1 + (subformulas χ₁).length) t)
    | .existsGuarded Y _ _ =>
        (List.range K).all fun t' ↦
          if (List.finRange k).all (fun v ↦
              (if v ∈ Y then true else false) || (tupleVal k t' v.1 == tupleVal k t v.1)) then
            !(chartBit K c (M + i) t' && chartBit K c (i + 1) t') || chartBit K c i t
          else true) &&
  ((List.range K).all fun t' ↦
    if (List.finRange k).all (fun v ↦
        !(if v ∈ ψ.freeVars then true else false) || (tupleVal k t v.1 == tupleVal k t' v.1)) then
      chartBit K c i t == chartBit K c i t'
    else true) &&
  ((List.range (2 * M)).all fun i' ↦
    (List.range K).all fun t' ↦
      match atomEvalSig t ψ, atomEvalSig t' (C.getD i' .top) with
      | some s₁, some s₂ => if s₁ == s₂ then chartBit K c i t == chartBit K c i' t' else true
      | _, _ => true)

/-- Definitional unfolding of `PaperLib.GuardedFragment.localEntryOk`. -/
theorem localEntryOk_def (k : ℕ) (φ₀ : GFFormula GFArityLang (Fin k)) (c i t : ℕ) :
    localEntryOk k φ₀ c i t =
      let M := (subformulas φ₀).length
      let K := k ^ k
      let C := closureFormulas φ₀
      let ψ := C.getD i .top
      (match ψ with
        | .top => chartBit K c i t
        | .rel _ _ => true
        | .not _ => chartBit K c i t == !chartBit K c (i + 1) t
        | .and χ₁ _ =>
            chartBit K c i t ==
              (chartBit K c (i + 1) t && chartBit K c (i + 1 + (subformulas χ₁).length) t)
        | .existsGuarded Y _ _ =>
            (List.range K).all fun t' ↦
              if (List.finRange k).all (fun v ↦
                  (if v ∈ Y then true else false) || (tupleVal k t' v.1 == tupleVal k t v.1)) then
                !(chartBit K c (M + i) t' && chartBit K c (i + 1) t') || chartBit K c i t
              else true) &&
      ((List.range K).all fun t' ↦
        if (List.finRange k).all (fun v ↦
            !(if v ∈ ψ.freeVars then true else false) ||
              (tupleVal k t v.1 == tupleVal k t' v.1)) then
          chartBit K c i t == chartBit K c i t'
        else true) &&
      ((List.range (2 * M)).all fun i' ↦
        (List.range K).all fun t' ↦
          match atomEvalSig t ψ, atomEvalSig t' (C.getD i' .top) with
          | some s₁, some s₂ => if s₁ == s₂ then chartBit K c i t == chartBit K c i' t' else true
          | _, _ => true) := by rfl

/-- Local Boolean coherence of chart `c` over all `(i, t)` in `closureFormulas φ₀`. -/
def isLocalChart (k : ℕ) (φ₀ : GFFormula GFArityLang (Fin k)) (c : ℕ) : Bool :=
  (List.range (2 * (subformulas φ₀).length)).all fun i ↦
    (List.range (k ^ k)).all fun t ↦ localEntryOk k φ₀ c i t

/-- Definitional unfolding of `PaperLib.GuardedFragment.isLocalChart`. -/
theorem isLocalChart_def (k : ℕ) (φ₀ : GFFormula GFArityLang (Fin k)) (c : ℕ) :
    isLocalChart k φ₀ c =
      (List.range (2 * (subformulas φ₀).length)).all fun i ↦
        (List.range (k ^ k)).all fun t ↦ localEntryOk k φ₀ c i t := by rfl

/-- Overlap agreement between charts `c` and `c'` on all closure formulas under tuples mapping free
variables into `maskSet k u`. -/
def chartAgree (k : ℕ) (φ₀ : GFFormula GFArityLang (Fin k)) (u c c' : ℕ) : Bool :=
  let M := (subformulas φ₀).length
  let K := k ^ k
  let C := closureFormulas φ₀
  (List.range (2 * M)).all fun i ↦
    let ψ := C.getD i .top
    (List.range K).all fun t ↦
      if (List.finRange k).all (fun v ↦
          !(if v ∈ ψ.freeVars then true else false) ||
            (if tupleAt k t v ∈ maskSet k u then true else false)) then
        chartBit K c i t == chartBit K c' i t
      else true

/-- Definitional unfolding of `PaperLib.GuardedFragment.chartAgree`. -/
theorem chartAgree_def (k : ℕ) (φ₀ : GFFormula GFArityLang (Fin k)) (u c c' : ℕ) :
    chartAgree k φ₀ u c c' =
      let M := (subformulas φ₀).length
      let K := k ^ k
      let C := closureFormulas φ₀
      (List.range (2 * M)).all fun i ↦
        let ψ := C.getD i .top
        (List.range K).all fun t ↦
          if (List.finRange k).all (fun v ↦
              !(if v ∈ ψ.freeVars then true else false) ||
                (if tupleAt k t v ∈ maskSet k u then true else false)) then
            chartBit K c i t == chartBit K c' i t
          else true := by rfl

/-- Existential witness check inside `S` for chart `c`, subformula index `i`, and tuple `t`. -/
def pruneWitnessOk (k : ℕ) (φ₀ : GFFormula GFArityLang (Fin k)) (S : List Bool)
    (c i t : ℕ) : Bool :=
  let M := (subformulas φ₀).length
  let K := k ^ k
  let B := 2 * M * K
  let ψ := (subformulas φ₀).getD i .top
  match ψ with
  | .existsGuarded Y _ _ =>
      if chartBit K c i t then
        (List.range (2 ^ B)).any fun c' ↦
          S.getD c' false &&
            (List.range (2 ^ k)).any fun u ↦
              (List.finRange k).all (fun v ↦
                !(if v ∈ ψ.freeVars then true else false) ||
                  (if tupleAt k t v ∈ maskSet k u then true else false)) &&
              chartAgree k φ₀ u c c' &&
              (List.range K).any fun t' ↦
                (List.finRange k).all (fun v ↦
                  (if v ∈ Y then true else false) || (tupleVal k t' v.1 == tupleVal k t v.1)) &&
                chartBit K c' (M + i) t' &&
                chartBit K c' (i + 1) t'
      else true
  | _ => true

/-- Definitional unfolding of `PaperLib.GuardedFragment.pruneWitnessOk`. -/
theorem pruneWitnessOk_def (k : ℕ) (φ₀ : GFFormula GFArityLang (Fin k)) (S : List Bool)
    (c i t : ℕ) :
    pruneWitnessOk k φ₀ S c i t =
      let M := (subformulas φ₀).length
      let K := k ^ k
      let B := 2 * M * K
      let ψ := (subformulas φ₀).getD i .top
      match ψ with
      | .existsGuarded Y _ _ =>
          if chartBit K c i t then
            (List.range (2 ^ B)).any fun c' ↦
              S.getD c' false &&
                (List.range (2 ^ k)).any fun u ↦
                  (List.finRange k).all (fun v ↦
                    !(if v ∈ ψ.freeVars then true else false) ||
                      (if tupleAt k t v ∈ maskSet k u then true else false)) &&
                  chartAgree k φ₀ u c c' &&
                  (List.range K).any fun t' ↦
                    (List.finRange k).all (fun v ↦
                      (if v ∈ Y then true else false) ||
                        (tupleVal k t' v.1 == tupleVal k t v.1)) &&
                    chartBit K c' (M + i) t' &&
                    chartBit K c' (i + 1) t'
          else true
      | _ => true := by rfl

/-- One deterministic existential-witness pruning step on a chart bitset `S`. -/
def pruneStep (k : ℕ) (φ₀ : GFFormula GFArityLang (Fin k)) (S : List Bool) : List Bool :=
  let M := (subformulas φ₀).length
  let K := k ^ k
  (List.range (2 ^ (2 * M * K))).map fun c ↦
    S.getD c false &&
      (List.range M).all fun i ↦ (List.range K).all fun t ↦ pruneWitnessOk k φ₀ S c i t

/-- Definitional unfolding of `PaperLib.GuardedFragment.pruneStep`. -/
theorem pruneStep_def (k : ℕ) (φ₀ : GFFormula GFArityLang (Fin k)) (S : List Bool) :
    pruneStep k φ₀ S =
      let M := (subformulas φ₀).length
      let K := k ^ k
      (List.range (2 ^ (2 * M * K))).map fun c ↦
        S.getD c false &&
          (List.range M).all fun i ↦ (List.range K).all fun t ↦ pruneWitnessOk k φ₀ S c i t := by
  rfl

/-- `pruneStep k φ₀ S` has length `2 ^ (2 * (subformulas φ₀).length * k ^ k)`. -/
@[simp]
theorem length_pruneStep (k : ℕ) (φ₀ : GFFormula GFArityLang (Fin k)) (S : List Bool) :
    (pruneStep k φ₀ S).length = 2 ^ (2 * (subformulas φ₀).length * k ^ k) := by
  simp [pruneStep]

/-- Greatest fixed-point chart bitset obtained after `2 ^ (2 * M * K)` pruning iterations. -/
def prunedCharts (k : ℕ) (φ₀ : GFFormula GFArityLang (Fin k)) : List Bool :=
  let B := 2 * (subformulas φ₀).length * k ^ k
  (pruneStep k φ₀)^[2 ^ B] ((List.range (2 ^ B)).map (isLocalChart k φ₀))

/-- Definitional unfolding of `PaperLib.GuardedFragment.prunedCharts`. -/
theorem prunedCharts_def (k : ℕ) (φ₀ : GFFormula GFArityLang (Fin k)) :
    prunedCharts k φ₀ =
      let B := 2 * (subformulas φ₀).length * k ^ k
      (pruneStep k φ₀)^[2 ^ B] ((List.range (2 ^ B)).map (isLocalChart k φ₀)) := by rfl

/-- Deterministic Boolean satisfiability decision procedure for well-guarded `GF` formulas. -/
def gfDecideSat (k : ℕ) (φ₀ : GFFormula GFArityLang (Fin k)) : Bool :=
  let M := (subformulas φ₀).length
  let K := k ^ k
  let B := 2 * M * K
  let S := prunedCharts k φ₀
  (List.range (2 ^ B)).any fun c ↦
    S.getD c false && (List.range K).any fun t ↦ chartBit K c 0 t

/-- Definitional unfolding of `PaperLib.GuardedFragment.gfDecideSat`. -/
theorem gfDecideSat_def (k : ℕ) (φ₀ : GFFormula GFArityLang (Fin k)) :
    gfDecideSat k φ₀ =
      let M := (subformulas φ₀).length
      let K := k ^ k
      let B := 2 * M * K
      let S := prunedCharts k φ₀
      (List.range (2 ^ B)).any fun c ↦
        S.getD c false && (List.range K).any fun t ↦ chartBit K c 0 t := by rfl

private theorem count_true_le_of_imp :
    ∀ {L₁ L₂ : List Bool}, L₁.length = L₂.length →
      (∀ i < L₁.length, L₁.getD i false = true → L₂.getD i false = true) →
      L₁.count true ≤ L₂.count true
  | [], [], _, _ => le_rfl
  | b₁ :: xs₁, b₂ :: xs₂, hlen, himp => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
    have h0 := himp 0 (by simp)
    have htl := count_true_le_of_imp hlen fun i hi ↦
      himp (i + 1) (Nat.succ_lt_succ hi)
    cases b₁
    · cases b₂
      · simpa using htl
      · simp only [List.count_cons_of_ne Bool.false_ne_true, List.count_cons_self]
        omega
    · have hb₂ : b₂ = true := h0 rfl
      subst hb₂
      simp only [List.count_cons_self]
      omega

private theorem count_true_lt_of_imp_of_ne :
    ∀ {L₁ L₂ : List Bool}, L₁.length = L₂.length →
      (∀ i < L₁.length, L₁.getD i false = true → L₂.getD i false = true) →
      L₁ ≠ L₂ → L₁.count true < L₂.count true
  | [], [], _, _, hne => False.elim (hne rfl)
  | b₁ :: xs₁, b₂ :: xs₂, hlen, himp, hne => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
    have h0 := himp 0 (by simp)
    have himp_tl : ∀ i < xs₁.length, xs₁.getD i false = true → xs₂.getD i false = true :=
      fun i hi ↦ himp (i + 1) (Nat.succ_lt_succ hi)
    by_cases hb : b₁ = b₂
    · subst hb
      have hlt := count_true_lt_of_imp_of_ne hlen himp_tl fun h ↦ hne (congrArg (b₁ :: ·) h)
      cases b₁
      · simpa using hlt
      · simp only [List.count_cons_self]
        omega
    · cases b₁
      · cases b₂
        · exact False.elim (hb rfl)
        · have hle := count_true_le_of_imp hlen himp_tl
          simp only [List.count_cons_of_ne Bool.false_ne_true, List.count_cons_self]
          omega
      · exact False.elim (hb (h0 rfl).symm)

/-- Monotonicity of `pruneStep`: every surviving chart `< 2 ^ (2 * M * K)` belonged to `S`. -/
theorem pruneStep_imp (k : ℕ) (φ₀ : GFFormula GFArityLang (Fin k)) (S : List Bool)
    {c : ℕ} (hc : c < 2 ^ (2 * (subformulas φ₀).length * k ^ k)) :
    (pruneStep k φ₀ S).getD c false = true → S.getD c false = true := by
  rw [pruneStep_def]
  dsimp only
  rw [getD_map_range _ _ false hc, Bool.and_eq_true]
  exact And.left

/-- `prunedCharts k φ₀` is a fixed point of `pruneStep k φ₀`. -/
theorem pruneStep_prunedCharts (k : ℕ) (φ₀ : GFFormula GFArityLang (Fin k)) :
    pruneStep k φ₀ (prunedCharts k φ₀) = prunedCharts k φ₀ := by
  let B := 2 * (subformulas φ₀).length * k ^ k
  let S₀ : List Bool := (List.range (2 ^ B)).map (isLocalChart k φ₀)
  let seq (n : ℕ) : List Bool := (pruneStep k φ₀)^[n] S₀
  have hlen : ∀ n, (seq n).length = 2 ^ B := fun n ↦ by
    cases n with
    | zero => simp [seq, S₀]
    | succ n =>
      dsimp only [seq]
      rw [Function.iterate_succ_apply']
      exact length_pruneStep k φ₀ _
  by_contra hne
  change pruneStep k φ₀ (seq (2 ^ B)) ≠ seq (2 ^ B) at hne
  have hstep_ne : ∀ m ≤ 2 ^ B, pruneStep k φ₀ (seq m) ≠ seq m := fun m hm heq ↦ by
    have hfix : ∀ d, seq (m + d) = seq m := fun d ↦ by
      induction d with
      | zero => rfl
      | succ d ih =>
        dsimp only [seq]
        rw [← Nat.add_assoc, Function.iterate_succ_apply']
        change pruneStep k φ₀ (seq (m + d)) = seq m
        rw [ih, heq]
    have hfin := hfix (2 ^ B - m)
    rw [Nat.add_sub_of_le hm] at hfin
    rw [hfin] at hne
    exact hne heq
  have hdec : ∀ m ≤ 2 ^ B + 1, (seq m).count true + m ≤ (seq 0).count true := fun m ↦ by
    induction m with
    | zero => exact fun _ ↦ le_rfl
    | succ m ih =>
      intro hm
      have prev := ih (by omega)
      have hlt : (seq (m + 1)).count true < (seq m).count true := by
        dsimp only [seq]
        rw [Function.iterate_succ_apply']
        exact count_true_lt_of_imp_of_ne ((length_pruneStep k φ₀ _).trans (hlen m).symm)
          (fun c hc ↦ pruneStep_imp k φ₀ (seq m) (by rwa [length_pruneStep] at hc))
          (hstep_ne m (by omega))
      omega
  have h0_le : (seq 0).count true ≤ 2 ^ B := List.count_le_length.trans_eq (hlen 0)
  have hbad := hdec (2 ^ B + 1) le_rfl
  omega

end PaperLib.GuardedFragment
