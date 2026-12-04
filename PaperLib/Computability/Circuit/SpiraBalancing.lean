/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Computability.Circuit.BinaryBasisFormula

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Spira's Formula-Balancing Theorem and Pratt's Cubic Bound

This module formalizes Spira's $1/3$--$2/3$ tree-separator rebalancing theorem for both De Morgan
($U_2$) formulas (`BooleanCircuit.Formula`) and full binary-basis ($B_2$) formulas (`B2Formula`),
together with Pratt's elementary cubic upper bound $L_{U_2}(f) \le L_{B_2}(f)^3$, under standard
Lean axioms:

- **One-hole formula contexts and constant-propagating plugging**: `FormulaContext` and
  `B2Context` with exact additive leaf accounting and constant-eliminating Boolean substitution
  (`FormulaContext.plugBool`, `B2Context.plugBool`).
- **Spira's $1/3$--$2/3$ tree separator** (`exists_split_formula`, `exists_split_b2`): every $U_2$
  or $B_2$ formula $\varphi$ with $2L < 3\,\mathrm{leafSize}(\varphi)$ ($L \ge 2$) contains a
  subformula $\gamma$ satisfying $L < 3\,\mathrm{leafSize}(\gamma) \le 2L$.
- **Spira's $O(\log L)$ depth rebalancing** (`spiraRebalanceFormula`, `spiraRebalanceB2`): every
  $U_2$ formula of leaf size $L$ has an equivalent $U_2$ formula of depth at most
  $6\,\lceil \log_2 L \rceil + 1$, and every $B_2$ formula of leaf size $L$ has an equivalent $B_2$
  formula of depth at most $4\,\lceil \log_2 L \rceil + 1$.
- **Pratt's cubic upper bound** (`prattB2ToU2`, `minU2LeafSize_le_minB2LeafSize_cube`): every $B_2$
  formula $\varphi$ has an equivalent $U_2$ formula $\psi$ satisfying simultaneously
  $\mathrm{leafSize}(\psi) \le \mathrm{leafSize}(\varphi)^3$ and
  $\mathrm{depth}(\psi) \le 6\,\lceil \log_2 \mathrm{leafSize}(\varphi) \rceil + 1$, yielding
  $L_{U_2}(f) \le L_{B_2}(f)^3$ for every Boolean function $f$ on a finite variable type.

## Main definitions

- `PaperLib.Computability.FormulaContext`, `PaperLib.Computability.B2Context`: one-hole syntax
  contexts with constant-propagating substitution.
- `PaperLib.Computability.spiraRebalanceFormula`, `PaperLib.Computability.spiraRebalanceB2`:
  depth-balanced $U_2$ and $B_2$ formula transforms.
- `PaperLib.Computability.prattB2ToU2`: Pratt's $B_2$-to-$U_2$ balancing transform.

## Main results

- `PaperLib.Computability.exists_split_formula`, `PaperLib.Computability.exists_split_b2`:
  Spira's $1/3$--$2/3$ tree-separator lemmas.
- `PaperLib.Computability.eval_spiraRebalanceFormula`,
  `PaperLib.Computability.depth_spiraRebalanceFormula_le`: Spira's $O(\log L)$ depth rebalancing
  for $U_2$ formulas.
- `PaperLib.Computability.eval_spiraRebalanceB2`,
  `PaperLib.Computability.depth_spiraRebalanceB2_le`: Spira's $O(\log L)$ depth rebalancing for
  $B_2$ formulas.
- `PaperLib.Computability.eval_prattB2ToU2`, `PaperLib.Computability.leafSize_prattB2ToU2_le`,
  `PaperLib.Computability.depth_prattB2ToU2_le`,
  `PaperLib.Computability.minU2LeafSize_le_minB2LeafSize_cube`: Pratt's cubic bound
  $L_{U_2}(f) \le L_{B_2}(f)^3$.

## References

- P. M. Spira, *On time-hardware complexity tradeoffs for Boolean functions*, Proc. Fourth Hawaii
  International Symposium on System Sciences, 1971, pp. 525–527.
- V. R. Pratt, *The effect of basis on size of Boolean expressions*, 16th Annual Symposium on
  Foundations of Computer Science (FOCS), 1975, pp. 119–121, doi:10.1109/SFCS.1975.33.
- S. Jukna, *Boolean Function Complexity: Advances and Frontiers*, Springer, 2012, Chapter 6,
  doi:10.1007/978-3-642-24508-4.
-/

public section

namespace PaperLib.Computability

open BooleanCircuit

/-! ### One-Hole De Morgan Contexts and Spira Separator -/

section FormulaContexts

variable {α : Type*}

/-- One-hole syntactic context over `BooleanCircuit.Formula α`. -/
inductive FormulaContext (α : Type*) : Type _ where
  /-- Context hole. -/
  | hole : FormulaContext α
  /-- Unary complement around a context. -/
  | compl (C : FormulaContext α) : FormulaContext α
  /-- Meet with hole on the left. -/
  | infLeft (C : FormulaContext α) (ψ : Formula α) : FormulaContext α
  /-- Meet with hole on the right. -/
  | infRight (φ : Formula α) (C : FormulaContext α) : FormulaContext α
  /-- Join with hole on the left. -/
  | supLeft (C : FormulaContext α) (ψ : Formula α) : FormulaContext α
  /-- Join with hole on the right. -/
  | supRight (φ : Formula α) (C : FormulaContext α) : FormulaContext α

namespace FormulaContext

/-- Plugs a De Morgan formula `γ` into the hole of `C`. -/
@[expose] def plug : FormulaContext α → Formula α → Formula α
  | .hole, γ => γ
  | .compl C, γ => .compl (C.plug γ)
  | .infLeft C ψ, γ => .inf (C.plug γ) ψ
  | .infRight φ C, γ => .inf φ (C.plug γ)
  | .supLeft C ψ, γ => .sup (C.plug γ) ψ
  | .supRight φ C, γ => .sup φ (C.plug γ)

/-- Number of leaves of `C` outside its hole. -/
@[expose] def leafSize : FormulaContext α → ℕ
  | .hole => 0
  | .compl C => C.leafSize
  | .infLeft C ψ => C.leafSize + ψ.leafSize
  | .infRight φ C => φ.leafSize + C.leafSize
  | .supLeft C ψ => C.leafSize + ψ.leafSize
  | .supRight φ C => φ.leafSize + C.leafSize

@[simp, grind =] lemma leafSize_plug (C : FormulaContext α) (γ : Formula α) :
    (C.plug γ).leafSize = C.leafSize + γ.leafSize := by
  induction C <;> simp [plug, leafSize, *] <;> omega

/-- Evaluates a context plugged with constant `b : Bool` while propagating constants bottom up so
no extra leaf is introduced when `C.leafSize ≥ 1`. -/
@[expose] def evalWithBool (b : Bool) : FormulaContext α → Bool ⊕ Formula α
  | .hole => .inl b
  | .compl C => match C.evalWithBool b with
    | .inl c => .inl (!c)
    | .inr φ => .inr φ.compl
  | .infLeft C ψ => match C.evalWithBool b with
    | .inl false => .inl false
    | .inl true => .inr ψ
    | .inr φ => .inr (φ.inf ψ)
  | .infRight φ C => match C.evalWithBool b with
    | .inl false => .inl false
    | .inl true => .inr φ
    | .inr ψ => .inr (φ.inf ψ)
  | .supLeft C ψ => match C.evalWithBool b with
    | .inl true => .inl true
    | .inl false => .inr ψ
    | .inr φ => .inr (φ.sup ψ)
  | .supRight φ C => match C.evalWithBool b with
    | .inl true => .inl true
    | .inl false => .inr φ
    | .inr ψ => .inr (φ.sup ψ)

/-- Simplified De Morgan formula obtained by plugging Boolean constant `b` into `C`. -/
@[expose] def plugBool (C : FormulaContext α) (b : Bool) : Formula α :=
  match C.evalWithBool b with
  | .inl false => .bot
  | .inl true => .top
  | .inr φ => φ

private lemma eval_evalWithBool (C : FormulaContext α) (b : Bool) (v : α → Bool) :
    (match C.evalWithBool b with
      | .inl c => c
      | .inr φ => φ.eval v) = (C.plug (if b then .top else .bot)).eval v := by
  induction C with
  | hole => cases b <;> rfl
  | compl C ih =>
    simp only [evalWithBool, plug, Formula.eval_compl]
    cases h : C.evalWithBool b <;> simp [h] at ih <;> simp [ih]
  | infLeft C ψ ih =>
    simp only [evalWithBool, plug, Formula.eval_inf]
    cases h : C.evalWithBool b with
    | inl c => cases c <;> simp [h] at ih <;> simp [ih]
    | inr φ => simp [h] at ih; simp [ih]
  | infRight φ C ih =>
    simp only [evalWithBool, plug, Formula.eval_inf]
    cases h : C.evalWithBool b with
    | inl c => cases c <;> simp [h] at ih <;> simp [ih]
    | inr ψ => simp [h] at ih; simp [ih]
  | supLeft C ψ ih =>
    simp only [evalWithBool, plug, Formula.eval_sup]
    cases h : C.evalWithBool b with
    | inl c => cases c <;> simp [h] at ih <;> simp [ih]
    | inr φ => simp [h] at ih; simp [ih]
  | supRight φ C ih =>
    simp only [evalWithBool, plug, Formula.eval_sup]
    cases h : C.evalWithBool b with
    | inl c => cases c <;> simp [h] at ih <;> simp [ih]
    | inr ψ => simp [h] at ih; simp [ih]

/-- Evaluating `C.plugBool b` agrees with plugging `.top`/`.bot` into `C`. -/
@[simp, grind =] lemma eval_plugBool (C : FormulaContext α) (b : Bool) (v : α → Bool) :
    (C.plugBool b).eval v = (C.plug (if b then .top else .bot)).eval v := by
  have h := eval_evalWithBool C b v
  unfold plugBool
  cases hres : C.evalWithBool b with
  | inl c => cases c <;> simp only [hres] at h <;> simpa using h
  | inr φ => simp only [hres] at h; exact h

private lemma leafSize_evalWithBool_le (C : FormulaContext α) (b : Bool) :
    (match C.evalWithBool b with
      | .inl _ => 0
      | .inr φ => φ.leafSize) ≤ C.leafSize := by
  induction C with
  | hole => simp [evalWithBool, leafSize]
  | compl C ih =>
    simp only [evalWithBool, leafSize]
    cases h : C.evalWithBool b <;> simp [h] at ih <;> simp [ih]
  | infLeft C ψ ih =>
    simp only [evalWithBool, leafSize]
    cases h : C.evalWithBool b with
    | inl c => cases c <;> simp
    | inr φ => simp [h] at ih; simp; omega
  | infRight φ C ih =>
    simp only [evalWithBool, leafSize]
    cases h : C.evalWithBool b with
    | inl c => cases c <;> simp
    | inr ψ => simp [h] at ih; simp; omega
  | supLeft C ψ ih =>
    simp only [evalWithBool, leafSize]
    cases h : C.evalWithBool b with
    | inl c => cases c <;> simp
    | inr φ => simp [h] at ih; simp; omega
  | supRight φ C ih =>
    simp only [evalWithBool, leafSize]
    cases h : C.evalWithBool b with
    | inl c => cases c <;> simp
    | inr ψ => simp [h] at ih; simp; omega

/-- Whenever `1 ≤ C.leafSize`, `(C.plugBool b).leafSize ≤ C.leafSize`. -/
lemma leafSize_plugBool_le (C : FormulaContext α) (hC : 1 ≤ C.leafSize) (b : Bool) :
    (C.plugBool b).leafSize ≤ C.leafSize := by
  have h := leafSize_evalWithBool_le C b
  unfold plugBool
  cases hres : C.evalWithBool b with
  | inl c => cases c <;> simpa using hC
  | inr φ => simp only [hres] at h; exact h

/-- Reconstructs `C.plug γ` semantically from `γ`, `C.plugBool true`, and `C.plugBool false`. -/
lemma eval_plug_eq_mux (C : FormulaContext α) (γ : Formula α) (v : α → Bool) :
    (C.plug γ).eval v =
      ((γ.eval v && (C.plugBool true).eval v) ||
        (!(γ.eval v) && (C.plugBool false).eval v)) := by
  rw [eval_plugBool, eval_plugBool]
  induction C with
  | hole => cases hγ : γ.eval v <;> simp [plug, hγ]
  | compl C ih =>
    simp only [plug, Formula.eval_compl] at ih ⊢
    cases hγ : γ.eval v <;> simp_all
  | infLeft C ψ ih =>
    simp only [plug, Formula.eval_inf] at ih ⊢
    cases hγ : γ.eval v <;> simp_all
  | infRight φ C ih =>
    simp only [plug, Formula.eval_inf] at ih ⊢
    cases hγ : γ.eval v <;> simp_all
  | supLeft C ψ ih =>
    simp only [plug, Formula.eval_sup] at ih ⊢
    cases hγ : γ.eval v <;> simp_all
  | supRight φ C ih =>
    simp only [plug, Formula.eval_sup] at ih ⊢
    cases hγ : γ.eval v <;> simp_all

end FormulaContext

/-- Walks toward the heavier child to extract a subformula and its one-hole context. -/
private def splitFormulaAux {α : Type*} (L : ℕ) : Formula α → Formula α × FormulaContext α
  | .bot => (.bot, .hole)
  | .top => (.top, .hole)
  | .var x => (.var x, .hole)
  | .compl φ =>
    let p := splitFormulaAux L φ
    (p.1, .compl p.2)
  | .inf φ₁ φ₂ =>
    if 2 * L < 3 * φ₁.leafSize then
      let p := splitFormulaAux L φ₁
      (p.1, .infLeft p.2 φ₂)
    else if 2 * L < 3 * φ₂.leafSize then
      let p := splitFormulaAux L φ₂
      (p.1, .infRight φ₁ p.2)
    else if φ₂.leafSize ≤ φ₁.leafSize then
      (φ₁, .infLeft .hole φ₂)
    else
      (φ₂, .infRight φ₁ .hole)
  | .sup φ₁ φ₂ =>
    if 2 * L < 3 * φ₁.leafSize then
      let p := splitFormulaAux L φ₁
      (p.1, .supLeft p.2 φ₂)
    else if 2 * L < 3 * φ₂.leafSize then
      let p := splitFormulaAux L φ₂
      (p.1, .supRight φ₁ p.2)
    else if φ₂.leafSize ≤ φ₁.leafSize then
      (φ₁, .supLeft .hole φ₂)
    else
      (φ₂, .supRight φ₁ .hole)

private lemma splitFormulaAux_spec {α : Type*} {L : ℕ} (hL : 2 ≤ L) (φ : Formula α)
    (hφ : 2 * L < 3 * φ.leafSize) :
    (splitFormulaAux L φ).2.plug (splitFormulaAux L φ).1 = φ ∧
      L < 3 * (splitFormulaAux L φ).1.leafSize ∧
      3 * (splitFormulaAux L φ).1.leafSize ≤ 2 * L := by
  induction φ with
  | bot | top | var => simp at hφ; omega
  | compl φ ih =>
    have hφ' : 2 * L < 3 * φ.leafSize := by simpa using hφ
    obtain ⟨hp, h1, h2⟩ := ih hφ'
    exact ⟨congrArg Formula.compl hp, h1, h2⟩
  | inf φ₁ φ₂ ih₁ ih₂ =>
    simp only [splitFormulaAux]
    split_ifs with h₁ h₂ hle
    · obtain ⟨hp, ha, hb⟩ := ih₁ h₁
      exact ⟨by simp [FormulaContext.plug, hp], ha, hb⟩
    · obtain ⟨hp, ha, hb⟩ := ih₂ h₂
      exact ⟨by simp [FormulaContext.plug, hp], ha, hb⟩
    · simp only [Formula.leafSize_inf] at hφ
      exact ⟨rfl, by dsimp only; omega, by dsimp only; omega⟩
    · simp only [Formula.leafSize_inf] at hφ
      exact ⟨rfl, by dsimp only; omega, by dsimp only; omega⟩
  | sup φ₁ φ₂ ih₁ ih₂ =>
    simp only [splitFormulaAux]
    split_ifs with h₁ h₂ hle
    · obtain ⟨hp, ha, hb⟩ := ih₁ h₁
      exact ⟨by simp [FormulaContext.plug, hp], ha, hb⟩
    · obtain ⟨hp, ha, hb⟩ := ih₂ h₂
      exact ⟨by simp [FormulaContext.plug, hp], ha, hb⟩
    · simp only [Formula.leafSize_sup] at hφ
      exact ⟨rfl, by dsimp only; omega, by dsimp only; omega⟩
    · simp only [Formula.leafSize_sup] at hφ
      exact ⟨rfl, by dsimp only; omega, by dsimp only; omega⟩

/-- **Spira's $1/3$--$2/3$ tree-separator lemma for De Morgan formulas**: for `L ≥ 2` and any
`φ : BooleanCircuit.Formula α` with `2 * L < 3 * φ.leafSize`, there exist a subformula `γ` and
a one-hole context `C` with `C.plug γ = φ` and `L < 3 * γ.leafSize ≤ 2 * L`. -/
theorem exists_split_formula {L : ℕ} (hL : 2 ≤ L) (φ : Formula α)
    (hφ : 2 * L < 3 * φ.leafSize) :
    ∃ (γ : Formula α) (C : FormulaContext α),
      C.plug γ = φ ∧ L < 3 * γ.leafSize ∧ 3 * γ.leafSize ≤ 2 * L :=
  ⟨(splitFormulaAux L φ).1, (splitFormulaAux L φ).2, splitFormulaAux_spec hL φ hφ⟩

end FormulaContexts

/-! ### One-Hole $B_2$ Contexts and Spira Separator -/

section B2Contexts

variable {α : Type*}

/-- One-hole syntactic context over `B2Formula α`. -/
inductive B2Context (α : Type*) : Type _ where
  /-- Context hole. -/
  | hole : B2Context α
  /-- Unary gate around a context. -/
  | unary (u : Bool → Bool) (C : B2Context α) : B2Context α
  /-- Binary gate with hole in left child. -/
  | gateLeft (op : Bool → Bool → Bool) (C : B2Context α) (ψ : B2Formula α) : B2Context α
  /-- Binary gate with hole in right child. -/
  | gateRight (op : Bool → Bool → Bool) (φ : B2Formula α) (C : B2Context α) : B2Context α

namespace B2Context

/-- Plugs a `B2Formula` `γ` into the hole of `C`. -/
@[expose] def plug : B2Context α → B2Formula α → B2Formula α
  | .hole, γ => γ
  | .unary u C, γ => .unary u (C.plug γ)
  | .gateLeft op C ψ, γ => .gate op (C.plug γ) ψ
  | .gateRight op φ C, γ => .gate op φ (C.plug γ)

/-- Number of leaves of `C` outside its hole. -/
@[expose] def leafSize : B2Context α → ℕ
  | .hole => 0
  | .unary _ C => C.leafSize
  | .gateLeft _ C ψ => C.leafSize + ψ.leafSize
  | .gateRight _ φ C => φ.leafSize + C.leafSize

@[simp, grind =] lemma leafSize_plug (C : B2Context α) (γ : B2Formula α) :
    (C.plug γ).leafSize = C.leafSize + γ.leafSize := by
  induction C <;> simp [plug, leafSize, *] <;> omega

/-- Evaluates a `B2Context` plugged with constant `b : Bool` while folding constants into unary
gates so no extra leaf is introduced when `1 ≤ C.leafSize`. -/
@[expose] def evalWithBool (b : Bool) : B2Context α → Bool ⊕ B2Formula α
  | .hole => .inl b
  | .unary u C => match C.evalWithBool b with
    | .inl c => .inl (u c)
    | .inr φ => .inr (φ.unary u)
  | .gateLeft op C ψ => match C.evalWithBool b with
    | .inl c => .inr (ψ.unary (op c))
    | .inr φ => .inr (.gate op φ ψ)
  | .gateRight op φ C => match C.evalWithBool b with
    | .inl c => .inr (φ.unary (fun a ↦ op a c))
    | .inr ψ => .inr (.gate op φ ψ)

/-- Simplified `B2Formula` obtained by plugging Boolean constant `b` into `C`. -/
@[expose] def plugBool (C : B2Context α) (b : Bool) : B2Formula α :=
  match C.evalWithBool b with
  | .inl c => .const c
  | .inr φ => φ

private lemma eval_evalWithBool (C : B2Context α) (b : Bool) (v : α → Bool) :
    (match C.evalWithBool b with
      | .inl c => c
      | .inr φ => φ.eval v) = (C.plug (.const b)).eval v := by
  induction C with
  | hole => simp [evalWithBool, plug]
  | unary u C ih =>
    simp only [evalWithBool, plug, B2Formula.eval_unary]
    cases h : C.evalWithBool b <;> simp [h] at ih <;> simp [ih]
  | gateLeft op C ψ ih =>
    simp only [evalWithBool, plug, B2Formula.eval_gate]
    cases h : C.evalWithBool b <;> simp [h] at ih <;> simp [ih]
  | gateRight op φ C ih =>
    simp only [evalWithBool, plug, B2Formula.eval_gate]
    cases h : C.evalWithBool b <;> simp [h] at ih <;> simp [ih]

/-- Evaluating `C.plugBool b` agrees with plugging `.const b` into `C`. -/
@[simp, grind =] lemma eval_plugBool (C : B2Context α) (b : Bool) (v : α → Bool) :
    (C.plugBool b).eval v = (C.plug (.const b)).eval v := by
  have h := eval_evalWithBool C b v
  unfold plugBool
  cases hres : C.evalWithBool b with
  | inl c => simp only [hres] at h; simpa using h
  | inr φ => simp only [hres] at h; exact h

private lemma leafSize_evalWithBool_le (C : B2Context α) (b : Bool) :
    (match C.evalWithBool b with
      | .inl _ => 0
      | .inr φ => φ.leafSize) ≤ C.leafSize := by
  induction C with
  | hole => simp [evalWithBool, leafSize]
  | unary u C ih =>
    simp only [evalWithBool, leafSize]
    cases h : C.evalWithBool b <;> simp [h] at ih <;> simp [ih]
  | gateLeft op C ψ ih =>
    simp only [evalWithBool, leafSize]
    cases h : C.evalWithBool b with
    | inl c => simp
    | inr φ => simp [h] at ih; simp; omega
  | gateRight op φ C ih =>
    simp only [evalWithBool, leafSize]
    cases h : C.evalWithBool b with
    | inl c => simp
    | inr ψ => simp [h] at ih; simp; omega

/-- Whenever `1 ≤ C.leafSize`, `(C.plugBool b).leafSize ≤ C.leafSize`. -/
lemma leafSize_plugBool_le (C : B2Context α) (hC : 1 ≤ C.leafSize) (b : Bool) :
    (C.plugBool b).leafSize ≤ C.leafSize := by
  have h := leafSize_evalWithBool_le C b
  unfold plugBool
  cases hres : C.evalWithBool b with
  | inl c => simpa using hC
  | inr φ => simp only [hres] at h; exact h

/-- Reconstructs `C.plug γ` semantically from `γ`, `C.plugBool true`, and `C.plugBool false`. -/
lemma eval_plug_eq_mux (C : B2Context α) (γ : B2Formula α) (v : α → Bool) :
    (C.plug γ).eval v =
      ((γ.eval v && (C.plugBool true).eval v) ||
        (!(γ.eval v) && (C.plugBool false).eval v)) := by
  rw [eval_plugBool, eval_plugBool]
  induction C with
  | hole => cases hγ : γ.eval v <;> simp [plug, hγ]
  | unary u C ih =>
    simp only [plug, B2Formula.eval_unary] at ih ⊢
    cases hγ : γ.eval v <;> simp_all
  | gateLeft op C ψ ih =>
    simp only [plug, B2Formula.eval_gate] at ih ⊢
    cases hγ : γ.eval v <;> simp_all
  | gateRight op φ C ih =>
    simp only [plug, B2Formula.eval_gate] at ih ⊢
    cases hγ : γ.eval v <;> simp_all

end B2Context

/-- Walks toward the heavier child to extract a `B2Formula` separator and its context. -/
private def splitB2Aux {α : Type*} (L : ℕ) : B2Formula α → B2Formula α × B2Context α
  | .bot => (.bot, .hole)
  | .top => (.top, .hole)
  | .var x => (.var x, .hole)
  | .unary u φ =>
    let p := splitB2Aux L φ
    (p.1, .unary u p.2)
  | .gate op φ₁ φ₂ =>
    if 2 * L < 3 * φ₁.leafSize then
      let p := splitB2Aux L φ₁
      (p.1, .gateLeft op p.2 φ₂)
    else if 2 * L < 3 * φ₂.leafSize then
      let p := splitB2Aux L φ₂
      (p.1, .gateRight op φ₁ p.2)
    else if φ₂.leafSize ≤ φ₁.leafSize then
      (φ₁, .gateLeft op .hole φ₂)
    else
      (φ₂, .gateRight op φ₁ .hole)

private lemma splitB2Aux_spec {α : Type*} {L : ℕ} (hL : 2 ≤ L) (φ : B2Formula α)
    (hφ : 2 * L < 3 * φ.leafSize) :
    (splitB2Aux L φ).2.plug (splitB2Aux L φ).1 = φ ∧
      L < 3 * (splitB2Aux L φ).1.leafSize ∧
      3 * (splitB2Aux L φ).1.leafSize ≤ 2 * L := by
  induction φ with
  | bot | top | var => simp at hφ; omega
  | unary u φ ih =>
    have hφ' : 2 * L < 3 * φ.leafSize := by simpa using hφ
    obtain ⟨hp, h1, h2⟩ := ih hφ'
    exact ⟨congrArg (B2Formula.unary u) hp, h1, h2⟩
  | gate op φ₁ φ₂ ih₁ ih₂ =>
    simp only [splitB2Aux]
    split_ifs with h₁ h₂ hle
    · obtain ⟨hp, ha, hb⟩ := ih₁ h₁
      exact ⟨by simp [B2Context.plug, hp], ha, hb⟩
    · obtain ⟨hp, ha, hb⟩ := ih₂ h₂
      exact ⟨by simp [B2Context.plug, hp], ha, hb⟩
    · simp only [B2Formula.leafSize_gate] at hφ
      exact ⟨rfl, by dsimp only; omega, by dsimp only; omega⟩
    · simp only [B2Formula.leafSize_gate] at hφ
      exact ⟨rfl, by dsimp only; omega, by dsimp only; omega⟩

/-- **Spira's $1/3$--$2/3$ tree-separator lemma for $B_2$ formulas**: for `L ≥ 2` and any
`φ : B2Formula α` with `2 * L < 3 * φ.leafSize`, there exist a subformula `γ` and a one-hole
context `C` with `C.plug γ = φ` and `L < 3 * γ.leafSize ≤ 2 * L`. -/
theorem exists_split_b2 {L : ℕ} (hL : 2 ≤ L) (φ : B2Formula α)
    (hφ : 2 * L < 3 * φ.leafSize) :
    ∃ (γ : B2Formula α) (C : B2Context α),
      C.plug γ = φ ∧ L < 3 * γ.leafSize ∧ 3 * γ.leafSize ≤ 2 * L :=
  ⟨(splitB2Aux L φ).1, (splitB2Aux L φ).2, splitB2Aux_spec hL φ hφ⟩

end B2Contexts

/-! ### Spira's $O(\log L)$ Depth-Rebalancing Theorems -/

section SpiraRebalancing

variable {α : Type*}

private lemma pow_two_mul_le_pow_three_clog (n : ℕ) :
    2 ^ (2 * Nat.clog 2 n) * n ≤ 3 ^ (2 * Nat.clog 2 n) := by
  have hlog : n ≤ 2 ^ Nat.clog 2 n := Nat.le_pow_clog (by decide) n
  have hmul : 2 ^ (2 * Nat.clog 2 n) * n ≤ 2 ^ (2 * Nat.clog 2 n) * 2 ^ Nat.clog 2 n :=
    Nat.mul_le_mul_left _ hlog
  have hpow : 2 ^ (2 * Nat.clog 2 n) * 2 ^ Nat.clog 2 n ≤ 3 ^ (2 * Nat.clog 2 n) := by
    calc 2 ^ (2 * Nat.clog 2 n) * 2 ^ Nat.clog 2 n
      _ = 2 ^ (3 * Nat.clog 2 n) := by rw [← pow_add]; ring_nf
      _ = (2 ^ 3) ^ Nat.clog 2 n := by rw [pow_mul]
      _ ≤ (3 ^ 2) ^ Nat.clog 2 n := Nat.pow_le_pow_left (by decide) _
      _ = 3 ^ (2 * Nat.clog 2 n) := by rw [← pow_mul]
  exact le_trans hmul hpow

/-- Collapses any chain of `.compl` nodes on a $1$-leaf De Morgan formula to depth at most `1`. -/
private def collapseOneLeaf : Formula α → Formula α
  | .bot => .bot
  | .top => .top
  | .var x => .var x
  | .compl φ => match collapseOneLeaf φ with
    | .bot => .top
    | .top => .bot
    | .compl ψ => ψ
    | ψ => .compl ψ
  | .inf φ₁ _ => collapseOneLeaf φ₁
  | .sup φ₁ _ => collapseOneLeaf φ₁

private lemma collapseOneLeaf_spec (φ : Formula α) (hφ : φ.leafSize ≤ 1) :
    (∀ (v : α → Bool), (collapseOneLeaf φ).eval v = φ.eval v) ∧
      (collapseOneLeaf φ).leafSize = 1 ∧ (collapseOneLeaf φ).depth ≤ 1 := by
  induction φ with
  | bot => exact ⟨fun _ ↦ rfl, rfl, Nat.zero_le _⟩
  | top => exact ⟨fun _ ↦ rfl, rfl, Nat.zero_le _⟩
  | var x => exact ⟨fun _ ↦ rfl, rfl, Nat.zero_le _⟩
  | compl φ ih =>
    have ⟨hev, hl, hd⟩ := ih (by simpa using hφ)
    dsimp [collapseOneLeaf]
    cases h : collapseOneLeaf φ with
    | bot => exact ⟨fun v ↦ by simp [← hev v, h], rfl, by simp⟩
    | top => exact ⟨fun v ↦ by simp [← hev v, h], rfl, by simp⟩
    | var x => exact ⟨fun v ↦ by simp [← hev v, h], rfl, by simp⟩
    | compl ψ =>
      rw [h] at hl hd
      have hψ : ψ.leafSize = 1 := by simpa using hl
      have hdψ : ψ.depth = 0 := by simp at hd; omega
      exact ⟨fun v ↦ by simp [← hev v, h], hψ, by dsimp only; omega⟩
    | inf φ₁ φ₂ =>
      rw [h] at hl
      have h1 := φ₁.one_le_leafSize
      have h2 := φ₂.one_le_leafSize
      simp only [Formula.leafSize_inf] at hl
      omega
    | sup φ₁ φ₂ =>
      rw [h] at hl
      have h1 := φ₁.one_le_leafSize
      have h2 := φ₂.one_le_leafSize
      simp only [Formula.leafSize_sup] at hl
      omega
  | inf φ₁ φ₂ =>
    have h1 := φ₁.one_le_leafSize
    have h2 := φ₂.one_le_leafSize
    simp only [Formula.leafSize_inf] at hφ
    omega
  | sup φ₁ φ₂ =>
    have h1 := φ₁.one_le_leafSize
    have h2 := φ₂.one_le_leafSize
    simp only [Formula.leafSize_sup] at hφ
    omega

/-- Collapses any chain of `.unary` nodes on a $1$-leaf `B2Formula` to depth at most `1`. -/
private def collapseOneLeafB2 : B2Formula α → B2Formula α
  | .bot => .bot
  | .top => .top
  | .var x => .var x
  | .unary u φ => match collapseOneLeafB2 φ with
    | .bot => .const (u false)
    | .top => .const (u true)
    | .unary u₀ ψ => .unary (u ∘ u₀) ψ
    | ψ => .unary u ψ
  | .gate _ φ₁ _ => collapseOneLeafB2 φ₁

private lemma collapseOneLeafB2_spec (φ : B2Formula α) (hφ : φ.leafSize ≤ 1) :
    (∀ (v : α → Bool), (collapseOneLeafB2 φ).eval v = φ.eval v) ∧
      (collapseOneLeafB2 φ).leafSize = 1 ∧ (collapseOneLeafB2 φ).depth ≤ 1 := by
  induction φ with
  | bot => exact ⟨fun _ ↦ rfl, rfl, Nat.zero_le _⟩
  | top => exact ⟨fun _ ↦ rfl, rfl, Nat.zero_le _⟩
  | var x => exact ⟨fun _ ↦ rfl, rfl, Nat.zero_le _⟩
  | unary u φ ih =>
    have ⟨hev, hl, hd⟩ := ih (by simpa using hφ)
    dsimp [collapseOneLeafB2]
    cases h : collapseOneLeafB2 φ with
    | bot =>
      refine ⟨fun v ↦ ?_, ?_, ?_⟩
      · simp [← hev v, h]
      · cases u false <;> rfl
      · cases u false <;> simp
    | top =>
      refine ⟨fun v ↦ ?_, ?_, ?_⟩
      · simp [← hev v, h]
      · cases u true <;> rfl
      · cases u true <;> simp
    | var x => exact ⟨fun v ↦ by simp [← hev v, h], rfl, by simp⟩
    | unary u₀ ψ =>
      rw [h] at hl hd
      have hψ : ψ.leafSize = 1 := by simpa using hl
      have hdψ : ψ.depth = 0 := by simp at hd; omega
      exact ⟨fun v ↦ by simp [← hev v, h], by simpa using hψ, by simp; omega⟩
    | gate _ φ₁ φ₂ =>
      rw [h] at hl
      have h1 := φ₁.one_le_leafSize
      have h2 := φ₂.one_le_leafSize
      simp only [B2Formula.leafSize_gate] at hl
      omega
  | gate _ φ₁ φ₂ =>
    have h1 := φ₁.one_le_leafSize
    have h2 := φ₂.one_le_leafSize
    simp only [B2Formula.leafSize_gate] at hφ
    omega

private lemma splitB2Aux_measures (φ : B2Formula α) (hL : ¬ φ.leafSize ≤ 1) :
    (splitB2Aux φ.leafSize φ).2.plug (splitB2Aux φ.leafSize φ).1 = φ ∧
      1 ≤ (splitB2Aux φ.leafSize φ).2.leafSize ∧
      (splitB2Aux φ.leafSize φ).1.leafSize < φ.leafSize ∧
      ((splitB2Aux φ.leafSize φ).2.plugBool true).leafSize < φ.leafSize ∧
      ((splitB2Aux φ.leafSize φ).2.plugBool false).leafSize < φ.leafSize ∧
      (splitB2Aux φ.leafSize φ).1.leafSize + (splitB2Aux φ.leafSize φ).2.leafSize = φ.leafSize ∧
      φ.leafSize < 3 * (splitB2Aux φ.leafSize φ).1.leafSize ∧
      3 * (splitB2Aux φ.leafSize φ).1.leafSize ≤ 2 * φ.leafSize := by
  have hspec := splitB2Aux_spec (L := φ.leafSize) (by omega) φ (by omega)
  have hplug := (splitB2Aux φ.leafSize φ).2.leafSize_plug (splitB2Aux φ.leafSize φ).1
  rw [hspec.1] at hplug
  have hC1 : 1 ≤ (splitB2Aux φ.leafSize φ).2.leafSize := by omega
  have h1 := (splitB2Aux φ.leafSize φ).2.leafSize_plugBool_le hC1 true
  have h0 := (splitB2Aux φ.leafSize φ).2.leafSize_plugBool_le hC1 false
  exact ⟨hspec.1, hC1, by omega, by omega, by omega, by omega, hspec.2.1, hspec.2.2⟩

/-- Spira's $1/3$--$2/3$ balanced De Morgan formula transform. -/
def spiraRebalanceFormula (φ : Formula α) : Formula α :=
  if h : φ.leafSize ≤ 1 then
    collapseOneLeaf φ
  else
    have hspec := splitFormulaAux_spec (L := φ.leafSize) (by omega) φ (by omega)
    have hplug := (splitFormulaAux φ.leafSize φ).2.leafSize_plug (splitFormulaAux φ.leafSize φ).1
    have hC1 : 1 ≤ (splitFormulaAux φ.leafSize φ).2.leafSize := by
      rw [hspec.1] at hplug; omega
    have hγ_lt : (splitFormulaAux φ.leafSize φ).1.leafSize < φ.leafSize := by omega
    have h1_lt : ((splitFormulaAux φ.leafSize φ).2.plugBool true).leafSize < φ.leafSize := by
      have hle := (splitFormulaAux φ.leafSize φ).2.leafSize_plugBool_le hC1 true
      rw [hspec.1] at hplug; omega
    have h0_lt : ((splitFormulaAux φ.leafSize φ).2.plugBool false).leafSize < φ.leafSize := by
      have hle := (splitFormulaAux φ.leafSize φ).2.leafSize_plugBool_le hC1 false
      rw [hspec.1] at hplug; omega
    let rγ := spiraRebalanceFormula (splitFormulaAux φ.leafSize φ).1
    let r₁ := spiraRebalanceFormula ((splitFormulaAux φ.leafSize φ).2.plugBool true)
    let r₀ := spiraRebalanceFormula ((splitFormulaAux φ.leafSize φ).2.plugBool false)
    .sup (.inf rγ r₁) (.inf (.compl rγ) r₀)
termination_by φ.leafSize

/-- Spira rebalancing preserves Boolean evaluation identically. -/
@[simp, grind =] theorem eval_spiraRebalanceFormula (φ : Formula α) (v : α → Bool) :
    (spiraRebalanceFormula φ).eval v = φ.eval v := by
  induction hn : φ.leafSize using Nat.strong_induction_on generalizing φ with
  | ind L ih =>
    unfold spiraRebalanceFormula
    split_ifs with hφ
    · exact (collapseOneLeaf_spec φ hφ).1 v
    · have hspec := splitFormulaAux_spec (L := φ.leafSize) (by omega) φ (by omega)
      have hplug := (splitFormulaAux φ.leafSize φ).2.leafSize_plug (splitFormulaAux φ.leafSize φ).1
      rw [hspec.1] at hplug
      have hC1 : 1 ≤ (splitFormulaAux φ.leafSize φ).2.leafSize := by omega
      have hγ_lt : (splitFormulaAux φ.leafSize φ).1.leafSize < L := by omega
      have h1_lt : ((splitFormulaAux φ.leafSize φ).2.plugBool true).leafSize < L := by
        have := (splitFormulaAux φ.leafSize φ).2.leafSize_plugBool_le hC1 true; omega
      have h0_lt : ((splitFormulaAux φ.leafSize φ).2.plugBool false).leafSize < L := by
        have := (splitFormulaAux φ.leafSize φ).2.leafSize_plugBool_le hC1 false; omega
      simp only [Formula.eval_sup, Formula.eval_inf, Formula.eval_compl]
      rw [ih _ hγ_lt _ rfl, ih _ h1_lt _ rfl, ih _ h0_lt _ rfl]
      have hmux := (splitFormulaAux φ.leafSize φ).2.eval_plug_eq_mux
        (splitFormulaAux φ.leafSize φ).1 v
      rw [hspec.1] at hmux
      exact hmux.symm

private lemma stepPow_of_pow_le {k L m : ℕ} (hk : 2 ^ (k + 1) * L ≤ 3 ^ (k + 1))
    (hm : 3 * m ≤ 2 * L) : 2 ^ k * m ≤ 3 ^ k := by
  have hmul : 3 * (2 ^ k * m) ≤ 3 ^ (k + 1) := by
    calc 3 * (2 ^ k * m)
      _ = 2 ^ k * (3 * m) := by ring
      _ ≤ 2 ^ k * (2 * L) := Nat.mul_le_mul_left _ hm
      _ = 2 ^ (k + 1) * L := by rw [pow_succ']; ring
      _ ≤ 3 ^ (k + 1) := hk
  rw [pow_succ'] at hmul
  exact Nat.le_of_mul_le_mul_left hmul (by decide)

private lemma depth_spiraRebalanceFormula_of_pow_le :
    ∀ k (φ : Formula α), 2 ^ k * φ.leafSize ≤ 3 ^ k →
      (spiraRebalanceFormula φ).depth ≤ 3 * k + 1
  | 0, φ, hk => by
    simp only [pow_zero, one_mul] at hk
    rw [spiraRebalanceFormula]
    split_ifs with hφ
    · exact (collapseOneLeaf_spec φ hk).2.2
    · exact absurd hk hφ
  | k + 1, φ, hk => by
    rw [spiraRebalanceFormula]
    split_ifs with hφ
    · exact le_trans (collapseOneLeaf_spec φ hφ).2.2 (by omega)
    · have hspec := splitFormulaAux_spec (L := φ.leafSize) (by omega) φ (by omega)
      have hplug := (splitFormulaAux φ.leafSize φ).2.leafSize_plug (splitFormulaAux φ.leafSize φ).1
      rw [hspec.1] at hplug
      have hC1 : 1 ≤ (splitFormulaAux φ.leafSize φ).2.leafSize := by omega
      have h3_1 :
          3 * ((splitFormulaAux φ.leafSize φ).2.plugBool true).leafSize ≤ 2 * φ.leafSize := by
        have := (splitFormulaAux φ.leafSize φ).2.leafSize_plugBool_le hC1 true; omega
      have h3_0 :
          3 * ((splitFormulaAux φ.leafSize φ).2.plugBool false).leafSize ≤ 2 * φ.leafSize := by
        have := (splitFormulaAux φ.leafSize φ).2.leafSize_plugBool_le hC1 false; omega
      have hdγ := depth_spiraRebalanceFormula_of_pow_le k
        (splitFormulaAux φ.leafSize φ).1 (stepPow_of_pow_le hk hspec.2.2)
      have hd1 := depth_spiraRebalanceFormula_of_pow_le k
        ((splitFormulaAux φ.leafSize φ).2.plugBool true) (stepPow_of_pow_le hk h3_1)
      have hd0 := depth_spiraRebalanceFormula_of_pow_le k
        ((splitFormulaAux φ.leafSize φ).2.plugBool false) (stepPow_of_pow_le hk h3_0)
      simp only [Formula.depth_sup, Formula.depth_inf, Formula.depth_compl]
      omega

/-- **Spira's $O(\log L)$ depth-rebalancing theorem for De Morgan formulas**:
`spiraRebalanceFormula φ` has syntactic depth at most `6 * Nat.clog 2 φ.leafSize + 1`. -/
theorem depth_spiraRebalanceFormula_le (φ : Formula α) :
    (spiraRebalanceFormula φ).depth ≤ 6 * Nat.clog 2 φ.leafSize + 1 := by
  have h := depth_spiraRebalanceFormula_of_pow_le (2 * Nat.clog 2 φ.leafSize) φ
    (pow_two_mul_le_pow_three_clog φ.leafSize)
  omega

/-- Spira's $1/3$--$2/3$ balanced `B2Formula` transform, absorbing negation into binary gates to
achieve depth `≤ 4 * Nat.clog 2 φ.leafSize + 1`. -/
def spiraRebalanceB2 (φ : B2Formula α) : B2Formula α :=
  if h : φ.leafSize ≤ 1 then
    collapseOneLeafB2 φ
  else
    have hm := splitB2Aux_measures φ h
    have _ := hm.2.2.1
    have _ := hm.2.2.2.1
    have _ := hm.2.2.2.2.1
    let rγ := spiraRebalanceB2 (splitB2Aux φ.leafSize φ).1
    let r₁ := spiraRebalanceB2 ((splitB2Aux φ.leafSize φ).2.plugBool true)
    let r₀ := spiraRebalanceB2 ((splitB2Aux φ.leafSize φ).2.plugBool false)
    .or (.and rγ r₁) (.gate (fun a b ↦ (!a) && b) rγ r₀)
termination_by φ.leafSize

/-- `spiraRebalanceB2` preserves Boolean evaluation identically. -/
@[simp, grind =] theorem eval_spiraRebalanceB2 (φ : B2Formula α) (v : α → Bool) :
    (spiraRebalanceB2 φ).eval v = φ.eval v := by
  induction hn : φ.leafSize using Nat.strong_induction_on generalizing φ with
  | ind L ih =>
    unfold spiraRebalanceB2
    split_ifs with hφ
    · exact (collapseOneLeafB2_spec φ hφ).1 v
    · have hm := splitB2Aux_measures φ hφ
      simp only [B2Formula.eval_or, B2Formula.eval_and, B2Formula.eval_gate]
      rw [ih _ (hn ▸ hm.2.2.1) _ rfl, ih _ (hn ▸ hm.2.2.2.1) _ rfl,
        ih _ (hn ▸ hm.2.2.2.2.1) _ rfl]
      have hmux := (splitB2Aux φ.leafSize φ).2.eval_plug_eq_mux (splitB2Aux φ.leafSize φ).1 v
      rw [hm.1] at hmux
      exact hmux.symm

private lemma depth_spiraRebalanceB2_of_pow_le :
    ∀ k (φ : B2Formula α), 2 ^ k * φ.leafSize ≤ 3 ^ k →
      (spiraRebalanceB2 φ).depth ≤ 2 * k + 1
  | 0, φ, hk => by
    simp only [pow_zero, one_mul] at hk
    rw [spiraRebalanceB2]
    split_ifs with hφ
    · exact (collapseOneLeafB2_spec φ hk).2.2
    · exact absurd hk hφ
  | k + 1, φ, hk => by
    rw [spiraRebalanceB2]
    split_ifs with hφ
    · exact le_trans (collapseOneLeafB2_spec φ hφ).2.2 (by omega)
    · have hspec := splitB2Aux_spec (L := φ.leafSize) (by omega) φ (by omega)
      have hplug := (splitB2Aux φ.leafSize φ).2.leafSize_plug (splitB2Aux φ.leafSize φ).1
      rw [hspec.1] at hplug
      have hC1 : 1 ≤ (splitB2Aux φ.leafSize φ).2.leafSize := by omega
      have h3_1 : 3 * ((splitB2Aux φ.leafSize φ).2.plugBool true).leafSize ≤ 2 * φ.leafSize := by
        have := (splitB2Aux φ.leafSize φ).2.leafSize_plugBool_le hC1 true; omega
      have h3_0 : 3 * ((splitB2Aux φ.leafSize φ).2.plugBool false).leafSize ≤ 2 * φ.leafSize := by
        have := (splitB2Aux φ.leafSize φ).2.leafSize_plugBool_le hC1 false; omega
      have hdγ := depth_spiraRebalanceB2_of_pow_le k
        (splitB2Aux φ.leafSize φ).1 (stepPow_of_pow_le hk hspec.2.2)
      have hd1 := depth_spiraRebalanceB2_of_pow_le k
        ((splitB2Aux φ.leafSize φ).2.plugBool true) (stepPow_of_pow_le hk h3_1)
      have hd0 := depth_spiraRebalanceB2_of_pow_le k
        ((splitB2Aux φ.leafSize φ).2.plugBool false) (stepPow_of_pow_le hk h3_0)
      simp only [B2Formula.depth_or, B2Formula.depth_and, B2Formula.depth_gate]
      omega

/-- **Spira's $O(\log L)$ depth-rebalancing theorem for $B_2$ formulas**:
`spiraRebalanceB2 φ` has depth at most `4 * Nat.clog 2 φ.leafSize + 1`. -/
theorem depth_spiraRebalanceB2_le (φ : B2Formula α) :
    (spiraRebalanceB2 φ).depth ≤ 4 * Nat.clog 2 φ.leafSize + 1 := by
  have h := depth_spiraRebalanceB2_of_pow_le (2 * Nat.clog 2 φ.leafSize) φ
    (pow_two_mul_le_pow_three_clog φ.leafSize)
  omega

end SpiraRebalancing

/-! ### Pratt's Cubic Upper Bound $L_{U_2}(f) \le L_{B_2}(f)^3$ -/

section PrattTheorem

variable {α : Type*}

private def b2OneLeafToU2 (φ : B2Formula α) : Formula α :=
  (collapseOneLeafB2 φ).toU2Direct

private lemma b2OneLeafToU2_spec (φ : B2Formula α) (hφ : φ.leafSize ≤ 1) :
    (∀ v, (b2OneLeafToU2 φ).eval v = φ.eval v) ∧
      (b2OneLeafToU2 φ).leafSize = 1 ∧ (b2OneLeafToU2 φ).depth ≤ 1 := by
  have ⟨hev, hl, hd⟩ := collapseOneLeafB2_spec φ hφ
  unfold b2OneLeafToU2
  have hle1 : (collapseOneLeafB2 φ).toU2Direct.leafSize ≤ 1 ∧
      (collapseOneLeafB2 φ).toU2Direct.depth ≤ 1 := by
    cases hc : collapseOneLeafB2 φ with
    | bot | top | var =>
      rw [hc] at hd
      have hl' := B2Formula.leafSize_toU2Direct_le (collapseOneLeafB2 φ)
      have hd' := B2Formula.depth_toU2Direct_le (collapseOneLeafB2 φ)
      rw [hc] at hl' hd'
      simp only [B2Formula.depth_bot, B2Formula.depth_top, B2Formula.depth_var,
        pow_zero, mul_zero] at hl' hd'
      exact ⟨hl', le_trans hd' (by decide)⟩
    | unary u ψ =>
      rw [hc] at hd
      simp only [B2Formula.depth_unary] at hd
      have hψ0 : ψ.depth = 0 := by omega
      have hψl := B2Formula.leafSize_toU2Direct_le ψ
      have hψd := B2Formula.depth_toU2Direct_le ψ
      rw [hψ0, pow_zero] at hψl
      rw [hψ0, mul_zero] at hψd
      rw [B2Formula.toU2Direct_unary]
      exact ⟨le_trans (leafSize_u2Unary_le u ψ.toU2Direct) hψl,
        le_trans (depth_u2Unary_le u ψ.toU2Direct) (by omega)⟩
    | gate _ φ₁ φ₂ =>
      rw [hc] at hl
      have h1 := φ₁.one_le_leafSize
      have h2 := φ₂.one_le_leafSize
      simp only [B2Formula.leafSize_gate] at hl
      omega
  refine ⟨fun v ↦ by rw [B2Formula.eval_toU2Direct, hev v], ?_, hle1.2⟩
  exact Nat.le_antisymm hle1.1 (Formula.one_le_leafSize _)

/-- Pratt's $B_2$-to-$U_2$ balancing transform converting any `φ : B2Formula α` into an equivalent
De Morgan formula `BooleanCircuit.Formula α` of leaf size `≤ φ.leafSize ^ 3` and depth
`≤ 6 * Nat.clog 2 φ.leafSize + 1`. -/
def prattB2ToU2 (φ : B2Formula α) : Formula α :=
  if h : φ.leafSize ≤ 1 then
    b2OneLeafToU2 φ
  else
    have hm := splitB2Aux_measures φ h
    have _ := hm.2.2.1
    have _ := hm.2.2.2.1
    have _ := hm.2.2.2.2.1
    let rγ := prattB2ToU2 (splitB2Aux φ.leafSize φ).1
    let r₁ := prattB2ToU2 ((splitB2Aux φ.leafSize φ).2.plugBool true)
    let r₀ := prattB2ToU2 ((splitB2Aux φ.leafSize φ).2.plugBool false)
    .sup (.inf rγ r₁) (.inf (.compl rγ) r₀)
termination_by φ.leafSize

/-- `prattB2ToU2 φ` preserves Boolean evaluation identically. -/
@[simp, grind =] theorem eval_prattB2ToU2 (φ : B2Formula α) (v : α → Bool) :
    (prattB2ToU2 φ).eval v = φ.eval v := by
  induction hn : φ.leafSize using Nat.strong_induction_on generalizing φ with
  | ind L ih =>
    unfold prattB2ToU2
    split_ifs with hφ
    · exact (b2OneLeafToU2_spec φ hφ).1 v
    · have hm := splitB2Aux_measures φ hφ
      simp only [Formula.eval_sup, Formula.eval_inf, Formula.eval_compl]
      rw [ih _ (hn ▸ hm.2.2.1) _ rfl, ih _ (hn ▸ hm.2.2.2.1) _ rfl,
        ih _ (hn ▸ hm.2.2.2.2.1) _ rfl]
      have hmux := (splitB2Aux φ.leafSize φ).2.eval_plug_eq_mux (splitB2Aux φ.leafSize φ).1 v
      rw [hm.1] at hmux
      exact hmux.symm

private lemma two_mul_cube_add_cube_le {L₁ L₂ L : ℕ} (hsum : L₁ + L₂ = L)
    (h1 : L < 3 * L₁) (h2 : 3 * L₁ ≤ 2 * L) :
    2 * L₁ ^ 3 + 2 * L₂ ^ 3 ≤ L ^ 3 := by
  subst hsum
  zify at h1 h2 ⊢
  have hprod : (0 : ℤ) ≤ (3 * (L₁ : ℤ) - (L₁ + L₂)) * (2 * (L₁ + L₂) - 3 * L₁) :=
    mul_nonneg (by omega) (by omega)
  have hsq : (0 : ℤ) ≤ ((L₁ : ℤ) + L₂) ^ 2 := sq_nonneg _
  have hL : (0 : ℤ) ≤ (L₁ : ℤ) + L₂ := by omega
  have hid :
      3 * (((L₁ : ℤ) + L₂) ^ 3 - (2 * L₁ ^ 3 + 2 * L₂ ^ 3)) =
        ((L₁ : ℤ) + L₂) *
          (2 * ((3 * L₁ - (L₁ + L₂)) * (2 * (L₁ + L₂) - 3 * L₁)) + (L₁ + L₂) ^ 2) := by
    ring
  have hrhs :
      (0 : ℤ) ≤ ((L₁ : ℤ) + L₂) *
        (2 * ((3 * L₁ - (L₁ + L₂)) * (2 * (L₁ + L₂) - 3 * L₁)) + (L₁ + L₂) ^ 2) :=
    mul_nonneg hL (add_nonneg (mul_nonneg (by norm_num) hprod) hsq)
  linarith

/-- **Pratt's leaf-size bound**: `(prattB2ToU2 φ).leafSize ≤ φ.leafSize ^ 3`. -/
theorem leafSize_prattB2ToU2_le (φ : B2Formula α) :
    (prattB2ToU2 φ).leafSize ≤ φ.leafSize ^ 3 := by
  induction hn : φ.leafSize using Nat.strong_induction_on generalizing φ with
  | ind L ih =>
    unfold prattB2ToU2
    split_ifs with hφ
    · have h1 := (b2OneLeafToU2_spec φ hφ).2.1
      have hL1 : 1 ≤ φ.leafSize := φ.one_le_leafSize
      have hcube : 1 ≤ L ^ 3 := one_le_pow₀ (by omega)
      omega
    · have hm := splitB2Aux_measures φ hφ
      have hC1 : 1 ≤ (splitB2Aux φ.leafSize φ).2.leafSize := hm.2.1
      have ihγ := ih _ (hn ▸ hm.2.2.1) _ rfl
      have ih1 := ih _ (hn ▸ hm.2.2.2.1) _ rfl
      have ih0 := ih _ (hn ▸ hm.2.2.2.2.1) _ rfl
      have hpb1 : ((splitB2Aux φ.leafSize φ).2.plugBool true).leafSize ^ 3 ≤
          (splitB2Aux φ.leafSize φ).2.leafSize ^ 3 :=
        Nat.pow_le_pow_left ((splitB2Aux φ.leafSize φ).2.leafSize_plugBool_le hC1 true) 3
      have hpb0 : ((splitB2Aux φ.leafSize φ).2.plugBool false).leafSize ^ 3 ≤
          (splitB2Aux φ.leafSize φ).2.leafSize ^ 3 :=
        Nat.pow_le_pow_left ((splitB2Aux φ.leafSize φ).2.leafSize_plugBool_le hC1 false) 3
      have hcube := two_mul_cube_add_cube_le
        (L₁ := (splitB2Aux φ.leafSize φ).1.leafSize)
        (L₂ := (splitB2Aux φ.leafSize φ).2.leafSize)
        (L := L) (by rw [← hn]; exact hm.2.2.2.2.2.1)
        (by rw [← hn]; exact hm.2.2.2.2.2.2.1) (by rw [← hn]; exact hm.2.2.2.2.2.2.2)
      simp only [Formula.leafSize_sup, Formula.leafSize_inf, Formula.leafSize_compl]
      rw [← hn] at ihγ ih1 ih0
      omega

private lemma depth_prattB2ToU2_of_pow_le :
    ∀ k (φ : B2Formula α), 2 ^ k * φ.leafSize ≤ 3 ^ k →
      (prattB2ToU2 φ).depth ≤ 3 * k + 1
  | 0, φ, hk => by
    simp only [pow_zero, one_mul] at hk
    rw [prattB2ToU2]
    split_ifs with hφ
    · exact (b2OneLeafToU2_spec φ hk).2.2
    · exact absurd hk hφ
  | k + 1, φ, hk => by
    rw [prattB2ToU2]
    split_ifs with hφ
    · exact le_trans (b2OneLeafToU2_spec φ hφ).2.2 (by omega)
    · have hspec := splitB2Aux_spec (L := φ.leafSize) (by omega) φ (by omega)
      have hplug := (splitB2Aux φ.leafSize φ).2.leafSize_plug (splitB2Aux φ.leafSize φ).1
      rw [hspec.1] at hplug
      have hC1 : 1 ≤ (splitB2Aux φ.leafSize φ).2.leafSize := by omega
      have h3_1 : 3 * ((splitB2Aux φ.leafSize φ).2.plugBool true).leafSize ≤ 2 * φ.leafSize := by
        have := (splitB2Aux φ.leafSize φ).2.leafSize_plugBool_le hC1 true; omega
      have h3_0 : 3 * ((splitB2Aux φ.leafSize φ).2.plugBool false).leafSize ≤ 2 * φ.leafSize := by
        have := (splitB2Aux φ.leafSize φ).2.leafSize_plugBool_le hC1 false; omega
      have hdγ := depth_prattB2ToU2_of_pow_le k
        (splitB2Aux φ.leafSize φ).1 (stepPow_of_pow_le hk hspec.2.2)
      have hd1 := depth_prattB2ToU2_of_pow_le k
        ((splitB2Aux φ.leafSize φ).2.plugBool true) (stepPow_of_pow_le hk h3_1)
      have hd0 := depth_prattB2ToU2_of_pow_le k
        ((splitB2Aux φ.leafSize φ).2.plugBool false) (stepPow_of_pow_le hk h3_0)
      simp only [Formula.depth_sup, Formula.depth_inf, Formula.depth_compl]
      omega

/-- `prattB2ToU2 φ` has logarithmic syntactic depth `≤ 6 * Nat.clog 2 φ.leafSize + 1`. -/
theorem depth_prattB2ToU2_le (φ : B2Formula α) :
    (prattB2ToU2 φ).depth ≤ 6 * Nat.clog 2 φ.leafSize + 1 := by
  have h := depth_prattB2ToU2_of_pow_le (2 * Nat.clog 2 φ.leafSize) φ
    (pow_two_mul_le_pow_three_clog φ.leafSize)
  omega

/-- **Pratt's theorem**: for every Boolean function `f : (α → Bool) → Bool` over a finite variable
type `α`, `minU2LeafSize f ≤ (minB2LeafSize f) ^ 3`. -/
theorem minU2LeafSize_le_minB2LeafSize_cube [Finite α] (f : (α → Bool) → Bool) :
    minU2LeafSize f ≤ (minB2LeafSize f) ^ 3 := by
  obtain ⟨φ, hφ, hL⟩ := exists_minB2LeafSize_eq f
  have hcomp : (prattB2ToU2 φ).Computes f := by
    intro v; rw [eval_prattB2ToU2, hφ v]
  exact le_trans (minU2LeafSize_le hcomp) (by rw [← hL]; exact leafSize_prattB2ToU2_le φ)

end PrattTheorem

end PaperLib.Computability
