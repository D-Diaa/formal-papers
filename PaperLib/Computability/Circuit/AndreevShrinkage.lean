/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Computability.Circuit.BinaryBasisFormula
public import PaperLib.Computability.Circuit.RandomRestriction
public import CslibFrontier.Computability.Circuit.Boolean.Formula
public import CslibFrontier.Computability.Circuit.Boolean.Formula.Andreev
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import CslibFrontier.Computability.Circuit.Boolean.Formula.Restriction
import CslibFrontier.Computability.Circuit.Boolean.Formula.Subbotovskaya
import CslibFrontier.Foundations.Data.BitString.PartialAssignment.Counting
import CslibFrontier.Foundations.Data.BitString.Parity
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Andreev's Function, Random-Restriction Shrinkage, and Formula Lower Bounds

This module connects `BooleanCircuit.Formula` with `Cslib.Circuits.Formula` over the De Morgan
signature, defines Andreev's universal truth-table block-parity function `andreevFunc` and
parameterized random-restriction shrinkage `HasFormulaShrinkage`, unconditionally proves
Subbotovskaya's exponent-`3 / 2` shrinkage (`hasFormulaShrinkage_three_halves`) and Andreev's
$\Omega(n^{5/2 - o(1)})$ lower bound under standard Lean axioms, and proves that any
random-restriction shrinkage of exponent $\Gamma \ge 1$ yields
$L_{U_2}(A_{b, m}) \ge \Omega\bigl((2^b m^\Gamma) / (b (\log b)^\Gamma)\bigr)$—in particular
$L_{U_2}(A_{b, \lfloor 2^b / b \rfloor}) \ge \Omega(n^{3 - o(1)})$ ($n = 2^b$) when $\Gamma = 2$.

## Main definitions

- `PaperLib.Computability.andreevFunc`: Andreev's universal block-parity function
  `Cslib.Circuits.Boolean.andreev`.
- `PaperLib.Computability.HasFormulaShrinkage`: parameterized `p`-random-restriction shrinkage
  predicate for `minU2LeafSize` using `randomRestrictionWeight`.

## Main results

- `PaperLib.Computability.minU2LeafSize_eq_max_one_formulaSize`: exact leaf-size correspondence
  between `BooleanCircuit.Formula` and `Cslib.Circuits.Formula`.
- `PaperLib.Computability.minU2LeafSize_le_of_andreevBlock_nonempty`: Andreev's block-restriction
  projection lemma.
- `PaperLib.Computability.hasFormulaShrinkage_three_halves`,
  `PaperLib.Computability.two_pow_five_mul_le_minU2LeafSize_andreev_sq`: unconditional
  Subbotovskaya shrinkage at $\Gamma = 3 / 2$ and Andreev's $\Omega(n^{5/2 - o(1)})$ bound.
- `PaperLib.Computability.andreev_lower_bound_of_shrinkage`,
  `PaperLib.Computability.andreev_cubic_lower_bound_of_exp2_shrinkage`,
  `PaperLib.Computability.andreev_rpow_lower_bound_of_exp2_shrinkage`: general shrinkage-to-Andreev
  lower bound reaching $n^{3 - o(1)}$ at $\Gamma = 2$.

## References

- A. E. Andreev, *On a method for obtaining more than quadratic effective lower bounds for the
  complexity of $\pi$-schemes*, Moscow Univ. Math. Bull. **42** (1987), 63–66.
- S. Jukna, *Boolean Function Complexity: Advances and Frontiers*, Springer, 2012, Section 6.5,
  doi:10.1007/978-3-642-24508-4.
- S. Arora and B. Barak, *Computational Complexity: A Modern Approach*, Cambridge Univ. Press,
  2009, Section 14.3, ISBN 978-0-521-42426-4.
-/

public section

namespace PaperLib.Computability

open BooleanCircuit
open Cslib.BitString
open Cslib.Circuits
open Cslib.Circuits.Boolean
open Finset

/-! ### Formula-Size Bridge Between `BooleanCircuit.Formula` and `Cslib.Circuits.Formula` -/

section FormulaBridge

private def toCslibFormula {n : ℕ} :
    BooleanCircuit.Formula (Fin n) → Cslib.Circuits.Formula Cslib.Circuits.Boolean.signature n
  | .bot => Cslib.Circuits.Formula.const false
  | .top => Cslib.Circuits.Formula.const true
  | .var i => Cslib.Circuits.Formula.input i
  | .compl φ => (toCslibFormula φ).not
  | .inf φ₁ φ₂ => (toCslibFormula φ₁).and (toCslibFormula φ₂)
  | .sup φ₁ φ₂ => (toCslibFormula φ₁).or (toCslibFormula φ₂)

private lemma eval_toCslibFormula {n : ℕ} (φ : BooleanCircuit.Formula (Fin n))
    (x : Fin n → Bool) :
    (toCslibFormula φ).eval Cslib.Circuits.Boolean.interpretation x = φ.eval x := by
  induction φ <;> simp [toCslibFormula, *]

private lemma leafSize_toCslibFormula_le {n : ℕ} (φ : BooleanCircuit.Formula (Fin n)) :
    (toCslibFormula φ).leafSize ≤ φ.leafSize := by
  induction φ <;> simp [toCslibFormula] <;> omega

private def ofCslibFormula {n : ℕ} :
    Cslib.Circuits.Formula Cslib.Circuits.Boolean.signature n → BooleanCircuit.Formula (Fin n)
  | .input i => .var i
  | .gate (.const b) _ => if b then .top else .bot
  | .gate .not args => .compl (ofCslibFormula (args 0))
  | .gate .and args => .inf (ofCslibFormula (args 0)) (ofCslibFormula (args 1))
  | .gate .or args => .sup (ofCslibFormula (args 0)) (ofCslibFormula (args 1))

private lemma eval_ofCslibFormula {n : ℕ}
    (F : Cslib.Circuits.Formula Cslib.Circuits.Boolean.signature n) (x : Fin n → Bool) :
    (ofCslibFormula F).eval x = F.eval Cslib.Circuits.Boolean.interpretation x := by
  induction F with
  | input i => rfl
  | gate op args ih =>
    cases op with
    | const b => cases b <;> rfl
    | not => simp [ofCslibFormula, ih 0, Cslib.Circuits.Formula.eval,
      Cslib.Circuits.Boolean.interpretation]
    | and => simp [ofCslibFormula, ih 0, ih 1, Cslib.Circuits.Formula.eval,
      Cslib.Circuits.Boolean.interpretation]
    | or => simp [ofCslibFormula, ih 0, ih 1, Cslib.Circuits.Formula.eval,
      Cslib.Circuits.Boolean.interpretation]

private lemma leafSize_ofCslibFormula_of_isSimplified {n : ℕ}
    {F : Cslib.Circuits.Formula Cslib.Circuits.Boolean.signature n}
    (hF : F.IsSimplified) :
    (ofCslibFormula F).leafSize = F.leafSize := by
  induction hF with
  | input i => rfl
  | not_input i =>
    simp [ofCslibFormula, Cslib.Circuits.Formula.not]
  | and h₁ h₂ ih₁ ih₂ =>
    simp [ofCslibFormula, Cslib.Circuits.Formula.and, Fin.sum_univ_two, ih₁, ih₂]
  | or h₁ h₂ ih₁ ih₂ =>
    simp [ofCslibFormula, Cslib.Circuits.Formula.or, Fin.sum_univ_two, ih₁, ih₂]
  | not_and h₁ h₂ ih₁ ih₂ =>
    simp [ofCslibFormula, Cslib.Circuits.Formula.not, Cslib.Circuits.Formula.and,
      Fin.sum_univ_two, ih₁, ih₂]
  | not_or h₁ h₂ ih₁ ih₂ =>
    simp [ofCslibFormula, Cslib.Circuits.Formula.not, Cslib.Circuits.Formula.or,
      Fin.sum_univ_two, ih₁, ih₂]

/-- Exact leaf-size identity between `minU2LeafSize` (`BooleanCircuit.Formula`, where constants have
leaf size `1`) and `Cslib.Circuits.Boolean.formulaSize` (where constants have leaf size `0`):
`minU2LeafSize f = max 1 (formulaSize f)`. -/
theorem minU2LeafSize_eq_max_one_formulaSize {n : ℕ} (f : (Fin n → Bool) → Bool) :
    minU2LeafSize f = max 1 (formulaSize f) := by
  apply le_antisymm
  · obtain ⟨F, hFcomp, hFleaf⟩ := exists_computes_leafSize_eq f
    set F' := F.restrict PartialAssignment.empty
    have hF'comp : F'.Computes interpretation f := by
      intro x
      simp [F', Cslib.Circuits.Formula.eval_restrict, hFcomp x]
    have hF'leaf : F'.leafSize ≤ formulaSize f := by
      have h1 := Cslib.Circuits.Formula.leafSize_restrict_le PartialAssignment.empty F
      have h2 : F.leafSizeIn PartialAssignment.empty.free ≤ F.leafSize :=
        Cslib.Circuits.Formula.leafSizeIn_le_leafSize _ _
      dsimp only [F']
      omega
    rcases Cslib.Circuits.Formula.restrict_eq_const_or_isSimplified PartialAssignment.empty F with
      ⟨b, hb⟩ | hsimp
    · have hfconst : ∀ x, f x = b := by
        intro x
        have hx := hF'comp x
        dsimp only [F'] at hx
        rw [hb] at hx
        simpa using hx.symm
      let φ : BooleanCircuit.Formula (Fin n) := if b then .top else .bot
      have hφcomp : φ.Computes f := by
        intro x
        rw [hfconst x]
        cases b <;> rfl
      have hφleaf : φ.leafSize = 1 := by cases b <;> rfl
      exact le_trans (minU2LeafSize_le hφcomp) (by rw [hφleaf]; exact le_max_left 1 _)
    · have hφcomp : (ofCslibFormula F').Computes f := by
        intro x
        rw [eval_ofCslibFormula, hF'comp x]
      have hφleaf : (ofCslibFormula F').leafSize ≤ formulaSize f := by
        rw [leafSize_ofCslibFormula_of_isSimplified hsimp]
        exact hF'leaf
      exact le_trans (minU2LeafSize_le hφcomp) (le_trans hφleaf (le_max_right 1 _))
  · refine max_le (one_le_minU2LeafSize f) ?_
    obtain ⟨φ, hφcomp, hφleaf⟩ := exists_minU2LeafSize_eq f
    have hcslib : (toCslibFormula φ).Computes interpretation f := by
      intro x
      rw [eval_toCslibFormula, hφcomp x]
    exact le_trans (formulaSize_le hcslib) (by rw [← hφleaf]; exact leafSize_toCslibFormula_le φ)

lemma formulaSize_le_minU2LeafSize {n : ℕ} (f : (Fin n → Bool) → Bool) :
    formulaSize f ≤ minU2LeafSize f := by
  rw [minU2LeafSize_eq_max_one_formulaSize]
  exact le_max_right 1 _

lemma minU2LeafSize_le_formulaSize_add_one {n : ℕ} (f : (Fin n → Bool) → Bool) :
    minU2LeafSize f ≤ formulaSize f + 1 := by
  rw [minU2LeafSize_eq_max_one_formulaSize]
  exact max_le (by omega) (by omega)

lemma minU2LeafSize_comp_fill_le {n : ℕ} (f : (Fin n → Bool) → Bool)
    (ρ : PartialAssignment (Fin n)) :
    minU2LeafSize (f ∘ ρ.fill) ≤ minU2LeafSize f := by
  rw [minU2LeafSize_eq_max_one_formulaSize, minU2LeafSize_eq_max_one_formulaSize]
  exact max_le_max_left 1 (formulaSize_comp_fill_le f ρ)

end FormulaBridge

/-! ### Andreev's Function and Parameterized Shrinkage -/

section AndreevAndShrinkage

/-- **Andreev's function** on `2 ^ b + b * m` bits: the first `2 ^ b` bits encode the truth table
of a `b`-bit function, and the remaining `b * m` bits are `b` blocks of `m` bits whose parities
index that truth table. -/
@[expose] def andreevFunc (b m : ℕ) : (Fin (2 ^ b + b * m) → Bool) → Bool :=
  Cslib.Circuits.Boolean.andreev b m

/-- Definitional unfolding of `andreevFunc`. -/
lemma andreevFunc_def (b m : ℕ) :
    andreevFunc b m = Cslib.Circuits.Boolean.andreev b m := rfl

/-- Parameterized random-restriction shrinkage predicate for De Morgan formulas under
`randomRestrictionWeight`: weighted expected `minU2LeafSize` after a `p`-random restriction
extending `ρ₀` is at most `C * (p ^ Γ * minU2LeafSize (f ∘ ρ₀.fill) + p * #ρ₀.free + 1)`
whenever `0 ≤ p ≤ 1` and `1 ≤ p * #ρ₀.free`. -/
@[expose] def HasFormulaShrinkage (Γ C : ℝ) : Prop :=
  ∀ (n : ℕ) (f : (Fin n → Bool) → Bool) (ρ₀ : PartialAssignment (Fin n)) (p : ℝ),
    0 ≤ p → p ≤ 1 → 1 ≤ p * (#ρ₀.free : ℝ) →
      ∑ ρ : PartialAssignment (Fin n),
          randomRestrictionWeight p ρ₀ ρ * (minU2LeafSize (f ∘ ρ.fill) : ℝ) ≤
        C * (p ^ Γ * (minU2LeafSize (f ∘ ρ₀.fill) : ℝ) + p * (#ρ₀.free : ℝ) + 1)

/-- **Andreev's block-restriction projection lemma**: if `ρ` extends `andreevFixTable b m h` and
leaves at least one free coordinate in each of the `b` parity blocks, then
`minU2LeafSize h ≤ minU2LeafSize (andreevFunc b m ∘ ρ.fill)`. -/
theorem minU2LeafSize_le_of_andreevBlock_nonempty {b m : ℕ}
    {h : (Fin b → Bool) → Bool}
    {ρ : PartialAssignment (Fin (2 ^ b + b * m))}
    (hext : ρ.Extends (andreevFixTable b m h))
    (hblocks : ∀ j : Fin b, (ρ.free ∩ andreevBlock b m j).Nonempty) :
    minU2LeafSize h ≤ minU2LeafSize (andreevFunc b m ∘ ρ.fill) := by
  rw [minU2LeafSize_eq_max_one_formulaSize, minU2LeafSize_eq_max_one_formulaSize]
  exact max_le_max_left 1 (formulaSize_le_of_andreevBlock_nonempty hext hblocks)

/-- **Andreev's unconditional $\Omega(n^{5/2 - o(1)})$ lower bound** via `minU2LeafSize`:
for all sufficiently large `b`,
`2 ^ (5 * b) ≤ 144 * b ^ 2 * (Nat.log 2 b + 2) ^ 3 * minU2LeafSize (andreevFunc b (2 ^ b)) ^ 2`. -/
theorem two_pow_five_mul_le_minU2LeafSize_andreev_sq :
    ∃ B : ℕ, ∀ b ≥ B,
      2 ^ (5 * b) ≤
        144 * b ^ 2 * (Nat.log 2 b + 2) ^ 3 *
          minU2LeafSize (andreevFunc b (2 ^ b)) ^ 2 := by
  obtain ⟨B, hB⟩ := two_pow_five_mul_le_formulaSize_andreev_sq
  refine ⟨B, fun b hb ↦ ?_⟩
  have h1 := hB b hb
  have hle : formulaSize (andreev b (2 ^ b)) ≤ minU2LeafSize (andreevFunc b (2 ^ b)) :=
    formulaSize_le_minU2LeafSize (andreev b (2 ^ b))
  have hsq : formulaSize (andreev b (2 ^ b)) ^ 2 ≤
      minU2LeafSize (andreevFunc b (2 ^ b)) ^ 2 :=
    Nat.pow_le_pow_left hle 2
  exact le_trans h1 (Nat.mul_le_mul_left _ hsq)

end AndreevAndShrinkage

/-! ### Unconditional Subbotovskaya Shrinkage at Exponent $\Gamma = 3 / 2$ -/

section SubbotovskayaWitness

private lemma sum_binomial_eq_one (N : ℕ) (p : ℝ) :
    ∑ k ∈ Finset.range (N + 1), (N.choose k : ℝ) * p ^ k * (1 - p) ^ (N - k) = 1 := by
  calc ∑ k ∈ Finset.range (N + 1), (N.choose k : ℝ) * p ^ k * (1 - p) ^ (N - k)
    _ = ∑ k ∈ Finset.range (N + 1), p ^ k * (1 - p) ^ (N - k) * (N.choose k : ℝ) :=
      Finset.sum_congr rfl fun k _ ↦ by ring
    _ = (p + (1 - p)) ^ N := (add_pow p (1 - p) N).symm
    _ = 1 := by rw [add_sub_cancel, one_pow]

private lemma sum_binomial_mul_eq (N : ℕ) (p : ℝ) :
    ∑ k ∈ Finset.range (N + 1), (N.choose k : ℝ) * p ^ k * (1 - p) ^ (N - k) * (k : ℝ) =
      p * N := by
  induction N with
  | zero => simp
  | succ M _ =>
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, mul_zero, add_zero]
    calc ∑ j ∈ Finset.range (M + 1),
          ((M + 1).choose (j + 1) : ℝ) * p ^ (j + 1) * (1 - p) ^ (M + 1 - (j + 1)) *
            ((j + 1 : ℕ) : ℝ)
      _ = ∑ j ∈ Finset.range (M + 1),
            ((M + 1 : ℕ) : ℝ) * p * ((M.choose j : ℝ) * p ^ j * (1 - p) ^ (M - j)) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hch : (M + 1).choose (j + 1) * (j + 1) = (M + 1) * M.choose j := by
            rw [Nat.add_one_mul_choose_eq]
          have hchR : ((M + 1).choose (j + 1) : ℝ) * ((j + 1 : ℕ) : ℝ) =
              ((M + 1 : ℕ) : ℝ) * (M.choose j : ℝ) := by
            exact_mod_cast hch
          rw [show M + 1 - (j + 1) = M - j by omega, pow_succ]
          calc ((M + 1).choose (j + 1) : ℝ) * (p ^ j * p) * (1 - p) ^ (M - j) * ((j + 1 : ℕ) : ℝ)
            _ = (((M + 1).choose (j + 1) : ℝ) * ((j + 1 : ℕ) : ℝ)) *
                  p * (p ^ j * (1 - p) ^ (M - j)) := by ring
            _ = ((M + 1 : ℕ) : ℝ) * (M.choose j : ℝ) * p * (p ^ j * (1 - p) ^ (M - j)) := by
                  rw [hchR]
            _ = ((M + 1 : ℕ) : ℝ) * p * ((M.choose j : ℝ) * p ^ j * (1 - p) ^ (M - j)) := by
                  ring
      _ = ((M + 1 : ℕ) : ℝ) * p *
            ∑ j ∈ Finset.range (M + 1), (M.choose j : ℝ) * p ^ j * (1 - p) ^ (M - j) := by
          rw [← Finset.mul_sum]
      _ = p * ((M + 1 : ℕ) : ℝ) := by
          rw [sum_binomial_eq_one M p, mul_one, mul_comm]

private lemma sum_binomial_mul_sq_le (N : ℕ) {p : ℝ} (_hp0 : 0 ≤ p) (_hp1 : p ≤ 1)
    (hpN : 1 ≤ p * N) :
    ∑ k ∈ Finset.range (N + 1), (N.choose k : ℝ) * p ^ k * (1 - p) ^ (N - k) * (k : ℝ) ^ 2 ≤
      2 * (p * N) ^ 2 := by
  have hlin : ∑ k ∈ Finset.range (N + 1),
      (N.choose k : ℝ) * p ^ k * (1 - p) ^ (N - k) * ((k : ℝ) * ((k : ℝ) - 1)) ≤
      (p * N) ^ 2 := by
    cases N with
    | zero => simp
    | succ M =>
      cases M with
      | zero =>
        have hzero :
            ∑ k ∈ Finset.range (0 + 1 + 1),
                ((0 + 1).choose k : ℝ) * p ^ k * (1 - p) ^ (0 + 1 - k) *
                  ((k : ℝ) * ((k : ℝ) - 1)) = 0 := by
          rw [Finset.sum_range_succ, Finset.sum_range_one]
          simp
        rw [hzero]
        positivity
      | succ K =>
        rw [Finset.sum_range_succ', Finset.sum_range_succ']
        simp only [Nat.cast_zero, mul_zero, zero_sub, zero_mul, add_zero, Nat.cast_add,
          Nat.cast_one]
        have hzero1 : ((K + 1 + 1).choose (0 + 1) : ℝ) * p ^ (0 + 1) *
            (1 - p) ^ (K + 1 + 1 - (0 + 1)) * (((0 : ℝ) + 1) * (((0 : ℝ) + 1) - 1)) = 0 := by
          ring
        rw [hzero1, add_zero]
        have hstep : ∑ j ∈ Finset.range (K + 1),
            ((K + 2).choose (j + 2) : ℝ) * p ^ (j + 2) * (1 - p) ^ (K + 2 - (j + 2)) *
              (((j + 2 : ℕ) : ℝ) * (((j + 2 : ℕ) : ℝ) - 1)) =
            ((K + 2 : ℕ) : ℝ) * ((K + 1 : ℕ) : ℝ) * p ^ 2 *
              ∑ j ∈ Finset.range (K + 1), (K.choose j : ℝ) * p ^ j * (1 - p) ^ (K - j) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hch1 : (K + 2).choose (j + 2) * (j + 2) = (K + 2) * (K + 1).choose (j + 1) :=
            (Nat.add_one_mul_choose_eq (K + 1) (j + 1)).symm
          have hch2 : (K + 1).choose (j + 1) * (j + 1) = (K + 1) * K.choose j :=
            (Nat.add_one_mul_choose_eq K j).symm
          have hch : (K + 2).choose (j + 2) * ((j + 2) * (j + 1)) =
              (K + 2) * (K + 1) * K.choose j := by
            calc (K + 2).choose (j + 2) * ((j + 2) * (j + 1))
              _ = ((K + 2).choose (j + 2) * (j + 2)) * (j + 1) := by ring
              _ = (K + 2) * ((K + 1).choose (j + 1) * (j + 1)) := by rw [hch1]; ring
              _ = (K + 2) * ((K + 1) * K.choose j) := by rw [hch2]
              _ = (K + 2) * (K + 1) * K.choose j := by ring
          have hchR : ((K + 2).choose (j + 2) : ℝ) *
                (((j + 2 : ℕ) : ℝ) * (((j + 2 : ℕ) : ℝ) - 1)) =
              ((K + 2 : ℕ) : ℝ) * ((K + 1 : ℕ) : ℝ) * (K.choose j : ℝ) := by
            have hsub : (((j + 2 : ℕ) : ℝ) - 1) = ((j + 1 : ℕ) : ℝ) := by
              push_cast; ring
            rw [hsub]
            exact_mod_cast hch
          rw [show K + 2 - (j + 2) = K - j by omega, show p ^ (j + 2) = p ^ j * p ^ 2 by ring]
          calc ((K + 2).choose (j + 2) : ℝ) * (p ^ j * p ^ 2) * (1 - p) ^ (K - j) *
                (((j + 2 : ℕ) : ℝ) * (((j + 2 : ℕ) : ℝ) - 1))
            _ = (((K + 2).choose (j + 2) : ℝ) *
                  (((j + 2 : ℕ) : ℝ) * (((j + 2 : ℕ) : ℝ) - 1))) *
                  p ^ 2 * p ^ j * (1 - p) ^ (K - j) := by ring
            _ = ((K + 2 : ℕ) : ℝ) * ((K + 1 : ℕ) : ℝ) * (K.choose j : ℝ) *
                  p ^ 2 * p ^ j * (1 - p) ^ (K - j) := by rw [hchR]
            _ = ((K + 2 : ℕ) : ℝ) * ((K + 1 : ℕ) : ℝ) * p ^ 2 *
                  ((K.choose j : ℝ) * p ^ j * (1 - p) ^ (K - j)) := by ring
        have hsum_cast :
            ∑ j ∈ Finset.range (K + 1),
              ((K + 1 + 1).choose (j + 1 + 1) : ℝ) * p ^ (j + 1 + 1) *
                (1 - p) ^ (K + 1 + 1 - (j + 1 + 1)) *
                ((((j : ℝ) + 1 + 1) * ((j : ℝ) + 1 + 1 - 1))) =
            ∑ j ∈ Finset.range (K + 1),
              ((K + 2).choose (j + 2) : ℝ) * p ^ (j + 2) * (1 - p) ^ (K + 2 - (j + 2)) *
                (((j + 2 : ℕ) : ℝ) * (((j + 2 : ℕ) : ℝ) - 1)) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          push_cast
          ring_nf
        rw [hsum_cast, hstep, sum_binomial_eq_one K p, mul_one]
        have hprod_nat : (K + 2) * (K + 1) ≤ (K + 2) ^ 2 := by nlinarith
        have hprodR : ((K + 2 : ℕ) : ℝ) * ((K + 1 : ℕ) : ℝ) ≤ ((K + 2 : ℕ) : ℝ) ^ 2 := by
          exact_mod_cast hprod_nat
        have hp2 : 0 ≤ p ^ 2 := sq_nonneg p
        calc ((K + 2 : ℕ) : ℝ) * ((K + 1 : ℕ) : ℝ) * p ^ 2
          _ ≤ ((K + 2 : ℕ) : ℝ) ^ 2 * p ^ 2 := mul_le_mul_of_nonneg_right hprodR hp2
          _ = (p * ((K : ℝ) + 1 + 1)) ^ 2 := by push_cast; ring
  have hsum :
      ∑ k ∈ Finset.range (N + 1), (N.choose k : ℝ) * p ^ k * (1 - p) ^ (N - k) * (k : ℝ) ^ 2 =
        (∑ k ∈ Finset.range (N + 1),
          (N.choose k : ℝ) * p ^ k * (1 - p) ^ (N - k) * ((k : ℝ) * ((k : ℝ) - 1))) +
        (∑ k ∈ Finset.range (N + 1),
          (N.choose k : ℝ) * p ^ k * (1 - p) ^ (N - k) * (k : ℝ)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  rw [hsum, sum_binomial_mul_eq]
  have hpN_sq : p * N ≤ (p * N) ^ 2 := by nlinarith
  linarith

private lemma sum_binomial_mul_rpow_three_halves_le (N : ℕ) {p : ℝ} (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) (hpN : 1 ≤ p * N) :
    ∑ k ∈ Finset.range (N + 1),
        (N.choose k : ℝ) * p ^ k * (1 - p) ^ (N - k) * (k : ℝ) ^ (3 / 2 : ℝ) ≤
      2 * (p * N) ^ (3 / 2 : ℝ) := by
  let B : ℕ → ℝ := fun k ↦ (N.choose k : ℝ) * p ^ k * (1 - p) ^ (N - k)
  have hB0 : ∀ k, 0 ≤ B k := fun k ↦ by
    dsimp [B]
    have h1 : 0 ≤ 1 - p := by linarith
    positivity
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range (N + 1))
    (fun k ↦ Real.sqrt (B k) * (k : ℝ)) (fun k ↦ Real.sqrt (B k) * Real.sqrt (k : ℝ))
  have hlhs :
      ∑ k ∈ Finset.range (N + 1),
          (Real.sqrt (B k) * (k : ℝ)) * (Real.sqrt (B k) * Real.sqrt (k : ℝ)) =
        ∑ k ∈ Finset.range (N + 1), B k * (k : ℝ) ^ (3 / 2 : ℝ) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hsqrtB : Real.sqrt (B k) * Real.sqrt (B k) = B k := Real.mul_self_sqrt (hB0 k)
    have hrpow : (k : ℝ) ^ (3 / 2 : ℝ) = (k : ℝ) * Real.sqrt (k : ℝ) := by
      cases k with
      | zero => simp
      | succ j =>
        have hkpos : (0 : ℝ) < (j + 1 : ℕ) := by positivity
        rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hkpos, Real.rpow_one,
          ← Real.sqrt_eq_rpow]
    rw [hrpow]
    calc (Real.sqrt (B k) * (k : ℝ)) * (Real.sqrt (B k) * Real.sqrt (k : ℝ))
      _ = (Real.sqrt (B k) * Real.sqrt (B k)) * ((k : ℝ) * Real.sqrt (k : ℝ)) := by ring
      _ = B k * ((k : ℝ) * Real.sqrt (k : ℝ)) := by rw [hsqrtB]
  have hsq1 :
      ∑ k ∈ Finset.range (N + 1), (Real.sqrt (B k) * (k : ℝ)) ^ 2 =
        ∑ k ∈ Finset.range (N + 1), B k * (k : ℝ) ^ 2 := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mul_pow, Real.sq_sqrt (hB0 k)]
  have hsq2 :
      ∑ k ∈ Finset.range (N + 1), (Real.sqrt (B k) * Real.sqrt (k : ℝ)) ^ 2 =
        ∑ k ∈ Finset.range (N + 1), B k * (k : ℝ) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mul_pow, Real.sq_sqrt (hB0 k), Real.sq_sqrt (Nat.cast_nonneg k)]
  rw [hlhs, hsq1, hsq2] at hcs
  have h1 := sum_binomial_mul_sq_le N hp0 hp1 hpN
  have h2 := sum_binomial_mul_eq N p
  have hrhs_sq :
      (∑ k ∈ Finset.range (N + 1), B k * (k : ℝ) ^ (3 / 2 : ℝ)) ^ 2 ≤
        (2 * (p * N) ^ (3 / 2 : ℝ)) ^ 2 := by
    have hpN0 : 0 ≤ p * N := by linarith
    have hpow2 : ((p * N) ^ (3 / 2 : ℝ)) ^ 2 = (p * N) ^ 3 := by
      rw [← Real.rpow_natCast ((p * N) ^ (3 / 2 : ℝ)) 2, ← Real.rpow_mul hpN0]
      norm_num
    have hmul : (∑ k ∈ Finset.range (N + 1), B k * (k : ℝ) ^ 2) *
          (∑ k ∈ Finset.range (N + 1), B k * (k : ℝ)) ≤
        (2 * (p * N) ^ 2) * (p * N) := by
      rw [h2]
      exact mul_le_mul_of_nonneg_right h1 hpN0
    have hrhs_eq : (2 * (p * N) ^ (3 / 2 : ℝ)) ^ 2 = 4 * (p * N) ^ 3 := by
      rw [mul_pow, hpow2]; ring
    rw [hrhs_eq]
    calc (∑ k ∈ Finset.range (N + 1), B k * (k : ℝ) ^ (3 / 2 : ℝ)) ^ 2
      _ ≤ (2 * (p * N) ^ 2) * (p * N) := le_trans hcs hmul
      _ = 2 * (p * N) ^ 3 := by ring
      _ ≤ 4 * (p * N) ^ 3 := by have : 0 ≤ (p * N) ^ 3 := pow_nonneg hpN0 3; linarith
  have hnonneg_lhs : 0 ≤ ∑ k ∈ Finset.range (N + 1), B k * (k : ℝ) ^ (3 / 2 : ℝ) :=
    Finset.sum_nonneg fun k _ ↦ mul_nonneg (hB0 k) (Real.rpow_nonneg (Nat.cast_nonneg k) _)
  have hnonneg_rhs : 0 ≤ 2 * (p * N) ^ (3 / 2 : ℝ) := by positivity
  exact le_of_sq_le_sq hrhs_sq hnonneg_rhs

/-- **Subbotovskaya's random-restriction shrinkage at $\Gamma = 3 / 2$** holds unconditionally
under standard Lean axioms with constant `C = 2`. -/
theorem hasFormulaShrinkage_three_halves : HasFormulaShrinkage (3 / 2 : ℝ) 2 := by
  intro n f ρ₀ p hp0 hp1 hpN
  set N := #ρ₀.free
  have hNpos : 1 ≤ N := by
    by_contra hN0
    have hNzero : N = 0 := by omega
    rw [hNzero] at hpN
    simp at hpN
    linarith
  have hNreal : (0 : ℝ) < N := by exact_mod_cast hNpos
  have hsum_ext :
      ∑ ρ : PartialAssignment (Fin n),
          randomRestrictionWeight p ρ₀ ρ * (minU2LeafSize (f ∘ ρ.fill) : ℝ) =
        ∑ k ∈ Finset.range (N + 1),
          ∑ ρ ∈ ρ₀.extensions k,
            randomRestrictionWeight p ρ₀ ρ * (minU2LeafSize (f ∘ ρ.fill) : ℝ) := by
    have hfilt :
        ∑ ρ : PartialAssignment (Fin n),
            randomRestrictionWeight p ρ₀ ρ * (minU2LeafSize (f ∘ ρ.fill) : ℝ) =
          ∑ ρ ∈ (Finset.univ : Finset (PartialAssignment (Fin n))).filter (·.Extends ρ₀),
            randomRestrictionWeight p ρ₀ ρ * (minU2LeafSize (f ∘ ρ.fill) : ℝ) := by
      rw [← Finset.sum_filter_add_sum_filter_not _ (·.Extends ρ₀)]
      have hzero :
          ∑ ρ ∈ (Finset.univ : Finset (PartialAssignment (Fin n))).filter (fun ρ ↦ ¬ρ.Extends ρ₀),
              randomRestrictionWeight p ρ₀ ρ * (minU2LeafSize (f ∘ ρ.fill) : ℝ) = 0 := by
        refine Finset.sum_eq_zero fun ρ hρ ↦ ?_
        have hnot : ¬ρ.Extends ρ₀ := (Finset.mem_filter.1 hρ).2
        rw [randomRestrictionWeight_eq_zero_of_not_extends hnot, zero_mul]
      rw [hzero, add_zero]
    rw [hfilt]
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun ρ ↦ #ρ.free)
      (t := Finset.range (N + 1)) (fun ρ hρ ↦ by
        have hext : ρ.Extends ρ₀ := (Finset.mem_filter.1 hρ).2
        exact Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.card_le_card hext.free_subset)))]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr (by
      ext ρ
      simp [PartialAssignment.mem_extensions]) fun _ _ ↦ rfl
  rw [hsum_ext]
  set L₀ := formulaSize (f ∘ ρ₀.fill)
  have hL₀_le : (L₀ : ℝ) ≤ (minU2LeafSize (f ∘ ρ₀.fill) : ℝ) := by
    exact_mod_cast formulaSize_le_minU2LeafSize (f ∘ ρ₀.fill)
  have hterm : ∀ k ∈ Finset.range (N + 1),
      ∑ ρ ∈ ρ₀.extensions k,
          randomRestrictionWeight p ρ₀ ρ * (minU2LeafSize (f ∘ ρ.fill) : ℝ) ≤
        ((N.choose k : ℝ) * p ^ k * (1 - p) ^ (N - k)) *
          ((L₀ : ℝ) * ((k : ℝ) / (N : ℝ)) ^ (3 / 2 : ℝ) + (k : ℝ) + 1) := by
    intro k hk
    have hkN : k ≤ N := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    have hweight : ∀ ρ ∈ ρ₀.extensions k,
        randomRestrictionWeight p ρ₀ ρ = p ^ k * ((1 - p) / 2) ^ (N - k) := by
      intro ρ hρ
      obtain ⟨hext, hcard⟩ := PartialAssignment.mem_extensions.1 hρ
      rw [randomRestrictionWeight_eq_of_extends hext, hcard]
    have hpull :
        ∑ ρ ∈ ρ₀.extensions k,
            randomRestrictionWeight p ρ₀ ρ * (minU2LeafSize (f ∘ ρ.fill) : ℝ) =
          (p ^ k * ((1 - p) / 2) ^ (N - k)) *
            ∑ ρ ∈ ρ₀.extensions k, (minU2LeafSize (f ∘ ρ.fill) : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ρ hρ ↦ ?_
      rw [hweight ρ hρ]
    rw [hpull]
    have hsum_leaf :
        ∑ ρ ∈ ρ₀.extensions k, (minU2LeafSize (f ∘ ρ.fill) : ℝ) ≤
          (#(ρ₀.extensions k) : ℝ) *
            ((L₀ : ℝ) * ((k : ℝ) / (N : ℝ)) ^ (3 / 2 : ℝ) + (k : ℝ) + 1) := by
      have h1 :
          ∑ ρ ∈ ρ₀.extensions k, (minU2LeafSize (f ∘ ρ.fill) : ℝ) ≤
            (∑ ρ ∈ ρ₀.extensions k, (formulaSize (f ∘ ρ.fill) : ℝ)) +
              (#(ρ₀.extensions k) : ℝ) := by
        calc ∑ ρ ∈ ρ₀.extensions k, (minU2LeafSize (f ∘ ρ.fill) : ℝ)
          _ ≤ ∑ ρ ∈ ρ₀.extensions k, ((formulaSize (f ∘ ρ.fill) : ℝ) + 1) := by
            refine Finset.sum_le_sum fun ρ _ ↦ ?_
            exact_mod_cast minU2LeafSize_le_formulaSize_add_one (f ∘ ρ.fill)
          _ = (∑ ρ ∈ ρ₀.extensions k, (formulaSize (f ∘ ρ.fill) : ℝ)) +
                (#(ρ₀.extensions k) : ℝ) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hsub_avg :
          ∑ ρ ∈ ρ₀.extensions k, (formulaSize (f ∘ ρ.fill) : ℝ) ≤
            (#(ρ₀.extensions k) : ℝ) *
              ((L₀ : ℝ) * ((k : ℝ) / (N : ℝ)) ^ (3 / 2 : ℝ) + (k : ℝ)) := by
        by_cases hk0 : k = 0
        · subst hk0
          have hz : ∀ ρ ∈ ρ₀.extensions 0, formulaSize (f ∘ ρ.fill) = 0 := by
            intro ρ hρ
            have hcard0 : #ρ.free = 0 := (PartialAssignment.mem_extensions.1 hρ).2
            have hfree0 : ρ.free = ∅ := Finset.card_eq_zero.1 hcard0
            apply formulaSize_eq_zero_of_dependsOn_empty
            intro x y _
            have hfill : ρ.fill x = ρ.fill y := by
              funext i
              have hi : i ∉ ρ.free := by rw [hfree0]; simp
              have hsome : ∃ b, ρ i = some b := by
                cases h : ρ i with
                | none => exact absurd (PartialAssignment.mem_free.2 h) hi
                | some b => exact ⟨b, rfl⟩
              obtain ⟨b, hb⟩ := hsome
              simp [PartialAssignment.fill, hb]
            simp [hfill]
          have hsum0 : ∑ ρ ∈ ρ₀.extensions 0, (formulaSize (f ∘ ρ.fill) : ℝ) = 0 :=
            Finset.sum_eq_zero fun ρ hρ ↦ by simp [hz ρ hρ]
          rw [hsum0]
          positivity
        · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.2 hk0
          have hsubb := sum_extensions_formulaSize_sub_sq_le f ρ₀ hk1 hkN
          set Sk := ∑ ρ ∈ ρ₀.extensions k, formulaSize (f ∘ ρ.fill)
          set Nk := #(ρ₀.extensions k)
          by_cases hle : Sk ≤ k * Nk
          · have hleR : (Sk : ℝ) ≤ (k : ℝ) * (Nk : ℝ) := by exact_mod_cast hle
            have hnorm : (∑ ρ ∈ ρ₀.extensions k, (formulaSize (f ∘ ρ.fill) : ℝ)) = (Sk : ℝ) := by
              push_cast [Sk]; rfl
            rw [hnorm]
            have hpos : 0 ≤ (Nk : ℝ) * ((L₀ : ℝ) * ((k : ℝ) / (N : ℝ)) ^ (3 / 2 : ℝ)) := by
              positivity
            linarith
          · have hgt : k * Nk ≤ Sk := Nat.le_of_not_ge hle
            have hsubbR : ((Sk : ℝ) - (k : ℝ) * (Nk : ℝ)) ^ 2 * (N : ℝ) ^ 3 ≤
                (L₀ : ℝ) ^ 2 * (k : ℝ) ^ 3 * (Nk : ℝ) ^ 2 := by
              have hcast : ((Sk - k * Nk : ℕ) : ℝ) = (Sk : ℝ) - (k : ℝ) * (Nk : ℝ) := by
                rw [Nat.cast_sub hgt, Nat.cast_mul]
              rw [← hcast]
              exact_mod_cast hsubb
            have hkN0 : 0 ≤ (k : ℝ) / (N : ℝ) := by positivity
            have hrpow_sq : (((k : ℝ) / (N : ℝ)) ^ (3 / 2 : ℝ)) ^ 2 = ((k : ℝ) / (N : ℝ)) ^ 3 := by
              rw [← Real.rpow_natCast (((k : ℝ) / (N : ℝ)) ^ (3 / 2 : ℝ)) 2,
                ← Real.rpow_mul hkN0]
              norm_num
            have hN3pos : (0 : ℝ) < (N : ℝ) ^ 3 := pow_pos hNreal 3
            have hdiv : ((Sk : ℝ) - (k : ℝ) * (Nk : ℝ)) ^ 2 ≤
                ((L₀ : ℝ) * (Nk : ℝ) * ((k : ℝ) / (N : ℝ)) ^ (3 / 2 : ℝ)) ^ 2 := by
              rw [mul_pow, mul_pow, hrpow_sq, div_pow, mul_div_assoc', le_div_iff₀ hN3pos]
              linarith
            have hdiff : (Sk : ℝ) - (k : ℝ) * (Nk : ℝ) ≤
                (L₀ : ℝ) * (Nk : ℝ) * ((k : ℝ) / (N : ℝ)) ^ (3 / 2 : ℝ) :=
              le_of_sq_le_sq hdiv (by positivity)
            have hnorm : (∑ ρ ∈ ρ₀.extensions k, (formulaSize (f ∘ ρ.fill) : ℝ)) = (Sk : ℝ) := by
              push_cast [Sk]; rfl
            rw [hnorm]
            linarith
      linarith
    have hw_nonneg : 0 ≤ p ^ k * ((1 - p) / 2) ^ (N - k) := by
      have h1 : 0 ≤ 1 - p := by linarith
      positivity
    have hmul := mul_le_mul_of_nonneg_left hsum_leaf hw_nonneg
    have hcard_eq : (p ^ k * ((1 - p) / 2) ^ (N - k)) * (#(ρ₀.extensions k) : ℝ) =
        (N.choose k : ℝ) * p ^ k * (1 - p) ^ (N - k) := by
      rw [PartialAssignment.card_extensions ρ₀ k]
      change (p ^ k * ((1 - p) / 2) ^ (N - k)) * ((N.choose k * 2 ^ (N - k) : ℕ) : ℝ) = _
      push_cast
      rw [div_pow]
      field_simp
    calc (p ^ k * ((1 - p) / 2) ^ (N - k)) *
          ∑ ρ ∈ ρ₀.extensions k, (minU2LeafSize (f ∘ ρ.fill) : ℝ)
      _ ≤ (p ^ k * ((1 - p) / 2) ^ (N - k)) * ((#(ρ₀.extensions k) : ℝ) *
            ((L₀ : ℝ) * ((k : ℝ) / (N : ℝ)) ^ (3 / 2 : ℝ) + (k : ℝ) + 1)) := hmul
      _ = ((p ^ k * ((1 - p) / 2) ^ (N - k)) * (#(ρ₀.extensions k) : ℝ)) *
            ((L₀ : ℝ) * ((k : ℝ) / (N : ℝ)) ^ (3 / 2 : ℝ) + (k : ℝ) + 1) := by ring
      _ = ((N.choose k : ℝ) * p ^ k * (1 - p) ^ (N - k)) *
            ((L₀ : ℝ) * ((k : ℝ) / (N : ℝ)) ^ (3 / 2 : ℝ) + (k : ℝ) + 1) := by
          rw [hcard_eq]
  have hsum_bound :
      ∑ k ∈ Finset.range (N + 1),
          ∑ ρ ∈ ρ₀.extensions k,
            randomRestrictionWeight p ρ₀ ρ * (minU2LeafSize (f ∘ ρ.fill) : ℝ) ≤
        (L₀ : ℝ) * (∑ k ∈ Finset.range (N + 1),
            ((N.choose k : ℝ) * p ^ k * (1 - p) ^ (N - k)) *
              ((k : ℝ) / (N : ℝ)) ^ (3 / 2 : ℝ)) +
          (∑ k ∈ Finset.range (N + 1),
            ((N.choose k : ℝ) * p ^ k * (1 - p) ^ (N - k)) * (k : ℝ)) +
          (∑ k ∈ Finset.range (N + 1),
            (N.choose k : ℝ) * p ^ k * (1 - p) ^ (N - k)) := by
    calc ∑ k ∈ Finset.range (N + 1),
          ∑ ρ ∈ ρ₀.extensions k,
            randomRestrictionWeight p ρ₀ ρ * (minU2LeafSize (f ∘ ρ.fill) : ℝ)
      _ ≤ ∑ k ∈ Finset.range (N + 1),
            ((N.choose k : ℝ) * p ^ k * (1 - p) ^ (N - k)) *
              ((L₀ : ℝ) * ((k : ℝ) / (N : ℝ)) ^ (3 / 2 : ℝ) + (k : ℝ) + 1) :=
          Finset.sum_le_sum hterm
      _ = _ := by
          simp only [mul_add, Finset.sum_add_distrib, mul_one]
          refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ rfl) rfl
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ by ring
  have hmom_rpow :
      ∑ k ∈ Finset.range (N + 1),
          ((N.choose k : ℝ) * p ^ k * (1 - p) ^ (N - k)) *
            ((k : ℝ) / (N : ℝ)) ^ (3 / 2 : ℝ) ≤
        2 * p ^ (3 / 2 : ℝ) := by
    have h1 := sum_binomial_mul_rpow_three_halves_le N hp0 hp1 hpN
    have hN3pos : (0 : ℝ) < (N : ℝ) ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hNreal _
    have hrew :
        (∑ k ∈ Finset.range (N + 1),
            ((N.choose k : ℝ) * p ^ k * (1 - p) ^ (N - k)) *
              ((k : ℝ) / (N : ℝ)) ^ (3 / 2 : ℝ)) * (N : ℝ) ^ (3 / 2 : ℝ) =
          ∑ k ∈ Finset.range (N + 1),
            ((N.choose k : ℝ) * p ^ k * (1 - p) ^ (N - k)) * (k : ℝ) ^ (3 / 2 : ℝ) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Real.div_rpow (Nat.cast_nonneg k) hNreal.le]
      field_simp
    have hmul_le :
        (∑ k ∈ Finset.range (N + 1),
            ((N.choose k : ℝ) * p ^ k * (1 - p) ^ (N - k)) *
              ((k : ℝ) / (N : ℝ)) ^ (3 / 2 : ℝ)) * (N : ℝ) ^ (3 / 2 : ℝ) ≤
          (2 * p ^ (3 / 2 : ℝ)) * (N : ℝ) ^ (3 / 2 : ℝ) := by
      rw [hrew]
      calc ∑ k ∈ Finset.range (N + 1),
            ((N.choose k : ℝ) * p ^ k * (1 - p) ^ (N - k)) * (k : ℝ) ^ (3 / 2 : ℝ)
        _ ≤ 2 * (p * (N : ℝ)) ^ (3 / 2 : ℝ) := h1
        _ = (2 * p ^ (3 / 2 : ℝ)) * (N : ℝ) ^ (3 / 2 : ℝ) := by
          rw [Real.mul_rpow hp0 hNreal.le]; ring
    exact le_of_mul_le_mul_right hmul_le hN3pos
  rw [sum_binomial_mul_eq N p, sum_binomial_eq_one N p] at hsum_bound
  have hL0_nonneg : (0 : ℝ) ≤ L₀ := Nat.cast_nonneg L₀
  have hrpow_p_nonneg : 0 ≤ p ^ (3 / 2 : ℝ) := Real.rpow_nonneg hp0 _
  have hfinal_lead : (L₀ : ℝ) * (2 * p ^ (3 / 2 : ℝ)) ≤
      2 * (p ^ (3 / 2 : ℝ) * (minU2LeafSize (f ∘ ρ₀.fill) : ℝ)) := by
    nlinarith [mul_le_mul_of_nonneg_left hL₀_le hrpow_p_nonneg]
  have hlead := mul_le_mul_of_nonneg_left hmom_rpow hL0_nonneg
  linarith

end SubbotovskayaWitness

/-! ### General Shrinkage-to-Andreev Lower Bound and $n^{3 - o(1)}$ at $\Gamma = 2$ -/

section ShrinkageToAndreev

private lemma two_mul_le_two_pow_sub_one {b : ℕ} (hb : 4 ≤ b) : 2 * b ≤ 2 ^ (b - 1) := by
  induction b, hb using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    calc 2 * (m + 1) ≤ 2 * (2 * m) := by omega
      _ ≤ 2 * 2 ^ (m - 1) := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ m := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]

private lemma exists_nat_mul_cube_le_two_pow (K : ℕ) :
    ∃ B : ℕ, ∀ b ≥ B, K * b ^ 3 ≤ 2 ^ b := by
  have hcube : ∀ q ≥ 10, q ^ 3 ≤ 2 ^ q := by
    intro q hq
    induction q, hq using Nat.le_induction with
    | base => decide
    | succ m hm ih =>
      have h1 : 3 * m ^ 2 + 3 * m + 1 ≤ 7 * m ^ 2 := by
        have hm1 : 1 ≤ m := by omega
        have hm2 : m ≤ m ^ 2 := Nat.le_self_pow (by decide) m
        have hm0 : 1 ≤ m ^ 2 := Nat.one_le_pow 2 m hm1
        omega
      have h2 : 7 * m ^ 2 ≤ m ^ 3 := by
        calc 7 * m ^ 2 ≤ m * m ^ 2 := Nat.mul_le_mul_right _ (by omega)
          _ = m ^ 3 := by ring
      calc (m + 1) ^ 3 = m ^ 3 + (3 * m ^ 2 + 3 * m + 1) := by ring
        _ ≤ m ^ 3 + m ^ 3 := Nat.add_le_add_left (le_trans h1 h2) _
        _ = 2 * m ^ 3 := by ring
        _ ≤ 2 * 2 ^ m := Nat.mul_le_mul_left 2 ih
        _ = 2 ^ (m + 1) := (pow_succ' 2 m).symm
  refine ⟨max 20 (2 * (27 * K + 1)), fun b hb ↦ ?_⟩
  have hb20 : 20 ≤ b := le_trans (le_max_left _ _) hb
  have hdiv : 10 ≤ b / 2 := by omega
  have hle : b ≤ 3 * (b / 2) := by omega
  have hbcube : b ^ 3 ≤ 27 * (b / 2) ^ 3 := by
    calc b ^ 3 ≤ (3 * (b / 2)) ^ 3 := Nat.pow_le_pow_left hle 3
      _ = 27 * (b / 2) ^ 3 := by ring
  have hpowK : 27 * K ≤ 2 ^ (b - b / 2) := by
    have hK : 27 * K ≤ b - b / 2 := by
      have : 2 * (27 * K + 1) ≤ b := le_trans (le_max_right _ _) hb
      omega
    exact le_trans hK (Nat.lt_pow_self (by decide : 1 < 2) (n := b - b / 2)).le
  calc K * b ^ 3
    _ ≤ K * (27 * (b / 2) ^ 3) := Nat.mul_le_mul_left K hbcube
    _ = (27 * K) * (b / 2) ^ 3 := by ring
    _ ≤ 2 ^ (b - b / 2) * 2 ^ (b / 2) := Nat.mul_le_mul hpowK (hcube (b / 2) hdiv)
    _ = 2 ^ (b - b / 2 + b / 2) := (pow_add 2 _ _).symm
    _ = 2 ^ b := by rw [Nat.sub_add_cancel (Nat.div_le_self b 2)]

private lemma sum_randomRestrictionWeight_not_nonempty_inter
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ₀ : PartialAssignment ι) {B : Finset ι} (hB : B ⊆ ρ₀.free)
    {p : ℝ} :
    ∑ ρ : PartialAssignment ι with ρ.Extends ρ₀ ∧ ¬ (ρ.free ∩ B).Nonempty,
        randomRestrictionWeight p ρ₀ ρ =
      (1 - p) ^ #B := by
  let f : ι → Option Bool → ℝ := fun i a ↦
    if ρ₀ i = none then
      match a with
      | none => p
      | some _ => (1 - p) / 2
    else if a = ρ₀ i then 1 else 0
  have hwt : ∀ ρ : PartialAssignment ι,
      randomRestrictionWeight p ρ₀ ρ = ∏ i : ι, f i (ρ i) := by
    intro ρ
    by_cases hext : ρ.Extends ρ₀
    · rw [randomRestrictionWeight_eq_of_extends hext]
      have hprod : ∏ i : ι, f i (ρ i) =
          (∏ i ∈ ρ₀.free, f i (ρ i)) * (∏ i ∈ Finset.univ \ ρ₀.free, f i (ρ i)) := by
        rw [← Finset.prod_sdiff (Finset.subset_univ ρ₀.free)]
        exact mul_comm _ _
      rw [hprod]
      have hfixed : ∏ i ∈ Finset.univ \ ρ₀.free, f i (ρ i) = 1 := by
        refine Finset.prod_eq_one fun i hi ↦ ?_
        have hni : i ∉ ρ₀.free := (Finset.mem_sdiff.1 hi).2
        have hnone : ρ₀ i ≠ none := fun h ↦ hni (PartialAssignment.mem_free.2 h)
        cases h0 : ρ₀ i with
        | none => exact absurd h0 hnone
        | some b =>
          have hρ : ρ i = some b := hext i b h0
          simp [f, h0, hρ]
      rw [hfixed, mul_one]
      have hsplit : ρ₀.free = ρ.free ∪ (ρ₀.free \ ρ.free) := by
        ext i
        simp only [Finset.mem_union, Finset.mem_sdiff]
        exact ⟨fun h ↦ by by_cases h' : i ∈ ρ.free <;> simp [h, h'],
          fun h ↦ h.elim (fun h' ↦ hext.free_subset h') (fun h' ↦ h'.1)⟩
      have hdisj : Disjoint ρ.free (ρ₀.free \ ρ.free) := disjoint_sdiff_self_right
      have hcs : #(ρ₀.free \ ρ.free) = #ρ₀.free - #ρ.free :=
        Finset.card_sdiff_of_subset hext.free_subset
      have hsplit_prod : ∏ i ∈ ρ₀.free, f i (ρ i) =
          (∏ i ∈ ρ.free, f i (ρ i)) * (∏ i ∈ ρ₀.free \ ρ.free, f i (ρ i)) := by
        rw [← Finset.prod_union hdisj, ← hsplit]
      have hfree_prod : ∏ i ∈ ρ.free, f i (ρ i) = p ^ #ρ.free := by
        calc ∏ i ∈ ρ.free, f i (ρ i)
          _ = ∏ _i ∈ ρ.free, p := by
            refine Finset.prod_congr rfl fun i hi ↦ ?_
            have h0 : ρ₀ i = none := PartialAssignment.mem_free.1 (hext.free_subset hi)
            have hρ : ρ i = none := PartialAssignment.mem_free.1 hi
            simp [f, h0, hρ]
          _ = p ^ #ρ.free := by simp
      have hset_prod : ∏ i ∈ ρ₀.free \ ρ.free, f i (ρ i) =
          ((1 - p) / 2) ^ (#ρ₀.free - #ρ.free) := by
        calc ∏ i ∈ ρ₀.free \ ρ.free, f i (ρ i)
          _ = ∏ _i ∈ ρ₀.free \ ρ.free, ((1 - p) / 2) := by
            refine Finset.prod_congr rfl fun i hi ↦ ?_
            have h0 : ρ₀ i = none := PartialAssignment.mem_free.1 (Finset.mem_sdiff.1 hi).1
            have hni : i ∉ ρ.free := (Finset.mem_sdiff.1 hi).2
            cases hρ : ρ i with
            | none => exact absurd (PartialAssignment.mem_free.2 hρ) hni
            | some b => simp [f, h0]
          _ = ((1 - p) / 2) ^ #(ρ₀.free \ ρ.free) := by simp [div_pow]
          _ = ((1 - p) / 2) ^ (#ρ₀.free - #ρ.free) := by rw [hcs]
      rw [hsplit_prod, hfree_prod, hset_prod]
    · rw [randomRestrictionWeight_eq_zero_of_not_extends hext]
      symm
      rw [Finset.prod_eq_zero_iff]
      simp only [PartialAssignment.Extends, not_forall] at hext
      obtain ⟨i, b, hi0, hne⟩ := hext
      exact ⟨i, Finset.mem_univ _, by simp [f, hi0, hne]⟩
  let S : ι → Finset (Option Bool) := fun i ↦
    if i ∈ B then {some false, some true} else Finset.univ
  have hmem : ∀ ρ : PartialAssignment ι,
      (ρ.Extends ρ₀ ∧ ¬ (ρ.free ∩ B).Nonempty) ↔
        (∀ i : ι, ρ i ∈ S i) ∧ ρ.Extends ρ₀ := by
    intro ρ
    constructor
    · rintro ⟨hext, hbad⟩
      refine ⟨fun i ↦ ?_, hext⟩
      simp only [S]
      split_ifs with hi
      · have hni : i ∉ ρ.free := fun h ↦ hbad ⟨i, Finset.mem_inter.2 ⟨h, hi⟩⟩
        cases hρ : ρ i with
        | none => exact absurd (PartialAssignment.mem_free.2 hρ) hni
        | some b => cases b <;> simp
      · exact Finset.mem_univ _
    · rintro ⟨hS, hext⟩
      refine ⟨hext, fun ⟨i, hi⟩ ↦ ?_⟩
      obtain ⟨hfree, hiB⟩ := Finset.mem_inter.1 hi
      have hiS := hS i
      simp only [S, hiB, ↓reduceIte] at hiS
      rw [PartialAssignment.mem_free.1 hfree] at hiS
      simp at hiS
  have hsum_eq :
      ∑ ρ : PartialAssignment ι with ρ.Extends ρ₀ ∧ ¬ (ρ.free ∩ B).Nonempty,
          randomRestrictionWeight p ρ₀ ρ =
        ∑ ρ ∈ Fintype.piFinset S, ∏ i : ι, f i (ρ i) := by
    rw [← Finset.sum_filter_add_sum_filter_not (Fintype.piFinset S)
      (fun ρ : PartialAssignment ι ↦ ρ.Extends ρ₀)]
    have hzero :
        ∑ ρ ∈ (Fintype.piFinset S).filter (fun ρ : PartialAssignment ι ↦ ¬ρ.Extends ρ₀),
          ∏ i : ι, f i (ρ i) = 0 := by
      refine Finset.sum_eq_zero fun ρ hρ ↦ ?_
      rw [← hwt ρ]
      exact randomRestrictionWeight_eq_zero_of_not_extends (Finset.mem_filter.1 hρ).2
    rw [hzero, add_zero]
    refine Finset.sum_congr ?_ fun ρ _ ↦ hwt ρ
    ext ρ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]
    exact hmem ρ
  rw [hsum_eq, ← Finset.prod_univ_sum (t := S) (f := f)]
  have hfactor : ∀ i : ι, ∑ a ∈ S i, f i a = if i ∈ B then 1 - p else 1 := by
    intro i
    by_cases hiB : i ∈ B
    · have h0 : ρ₀ i = none := PartialAssignment.mem_free.1 (hB hiB)
      simp only [S, hiB, ↓reduceIte, f, h0]
      rw [Finset.sum_pair (by decide)]
      ring
    · simp only [S, hiB, ↓reduceIte]
      cases h0 : ρ₀ i with
      | none =>
        have huniv : (Finset.univ : Finset (Option Bool)) = {none, some false, some true} := by
          decide
        rw [huniv]
        simp only [f, h0, ↓reduceIte]
        rw [Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
        ring
      | some b =>
        rw [Finset.sum_eq_single (some b)]
        · simp [f, h0]
        · intro a _ hne
          simp [f, h0, hne]
        · intro h
          exact absurd (Finset.mem_univ _) h
  calc ∏ i : ι, ∑ a ∈ S i, f i a
    _ = ∏ i : ι, if i ∈ B then 1 - p else 1 := Finset.prod_congr rfl fun i _ ↦ hfactor i
    _ = ∏ i ∈ B, (1 - p) := by
      rw [← Finset.prod_sdiff (Finset.subset_univ B)]
      have h1 : ∏ i ∈ Finset.univ \ B, (if i ∈ B then 1 - p else (1 : ℝ)) = 1 :=
        Finset.prod_eq_one fun i hi ↦ by simp [(Finset.mem_sdiff.1 hi).2]
      have h2 : ∏ i ∈ B, (if i ∈ B then 1 - p else (1 : ℝ)) = ∏ _i ∈ B, (1 - p) :=
        Finset.prod_congr rfl fun i hi ↦ by simp [hi]
      rw [h1, h2, one_mul]
    _ = (1 - p) ^ #B := by simp

private lemma one_sub_div_pow_le_inv_two_pow {r m : ℕ} (hr1 : 1 ≤ r) (hrm : r ≤ m) :
    (1 - (r : ℝ) / (m : ℝ)) ^ m ≤ (1 / 2 : ℝ) ^ r := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (lt_of_lt_of_le (by omega : 0 < r) hrm)
  have h1p : 0 ≤ 1 - (r : ℝ) / (m : ℝ) := by
    rw [sub_nonneg, div_le_one hm0]
    exact_mod_cast hrm
  have hexp_le : 1 - (r : ℝ) / (m : ℝ) ≤ Real.exp (-((r : ℝ) / (m : ℝ))) := by
    linarith [Real.add_one_le_exp (-((r : ℝ) / (m : ℝ)))]
  have hpow_le : (1 - (r : ℝ) / (m : ℝ)) ^ m ≤ (Real.exp (-((r : ℝ) / (m : ℝ)))) ^ m :=
    pow_le_pow_left₀ h1p hexp_le m
  have hexp_mul : (Real.exp (-((r : ℝ) / (m : ℝ)))) ^ m = Real.exp (-(r : ℝ)) := by
    rw [← Real.exp_nat_mul]
    congr 1
    field_simp
  have hexp_neg1 : Real.exp (-1 : ℝ) ≤ 1 / 2 := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (by norm_num) (le_trans (by norm_num) Real.exp_one_gt_d9.le)
  have hexp_r : Real.exp (-(r : ℝ)) = (Real.exp (-1 : ℝ)) ^ r := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  rw [hexp_mul, hexp_r] at hpow_le
  exact le_trans hpow_le (pow_le_pow_left₀ (Real.exp_pos (-1)).le hexp_neg1 r)

/-- **General Andreev lower bound from random-restriction shrinkage**:
given `HasFormulaShrinkage Γ C` with `Γ ≥ 1` and `C > 0`, there exists `B : ℕ` such that for all
`b ≥ B` and `m ≥ Nat.clog 2 (2 * b) + 1`,
`2 ^ b * m ^ Γ ≤ 12 * C * b * (Nat.clog 2 (2 * b) + 1) ^ Γ * minU2LeafSize (andreevFunc b m)`. -/
theorem andreev_lower_bound_of_shrinkage {Γ C : ℝ} (_hΓ : 1 ≤ Γ) (hC : 0 < C)
    (hshrink : HasFormulaShrinkage Γ C) :
    ∃ B : ℕ, ∀ b ≥ B, ∀ m ≥ Nat.clog 2 (2 * b) + 1,
      (2 : ℝ) ^ b * (m : ℝ) ^ Γ ≤
        12 * C * (b : ℝ) * ((Nat.clog 2 (2 * b) + 1 : ℕ) : ℝ) ^ Γ *
          (minU2LeafSize (andreevFunc b m) : ℝ) := by
  obtain ⟨B₀, hB₀⟩ := exists_hard_function_formulaSize
  let K : ℕ := Nat.ceil (48 * C) + 1
  obtain ⟨B₁, hB₁⟩ := exists_nat_mul_cube_le_two_pow K
  refine ⟨max (max B₀ B₁) 4, fun b hb m hm ↦ ?_⟩
  have hb₀ : B₀ ≤ b := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hb
  have hb₁ : B₁ ≤ b := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hb
  have hb4 : 4 ≤ b := le_trans (le_max_right _ _) hb
  have hb1 : 1 ≤ b := by omega
  obtain ⟨h, hh⟩ := hB₀ b hb₀
  have hh_u2 : (2 : ℝ) ^ b < 3 * (b : ℝ) * (minU2LeafSize h : ℝ) := by
    have h1 : 2 ^ b < 3 * b * minU2LeafSize h :=
      lt_of_lt_of_le hh (Nat.mul_le_mul_left _ (formulaSize_le_minU2LeafSize h))
    exact_mod_cast h1
  set r := Nat.clog 2 (2 * b) + 1
  have hr1 : 1 ≤ r := Nat.le_add_left 1 _
  have hm1 : 1 ≤ m := le_trans hr1 hm
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm1
  have hb_pos : (0 : ℝ) < b := by exact_mod_cast hb1
  let ρ₀ := andreevFixTable b m h
  set p := (r : ℝ) / (m : ℝ)
  have hp0 : 0 ≤ p := by positivity
  have hp1 : p ≤ 1 := by
    rw [div_le_one hm_pos]
    exact_mod_cast hm
  have hfree_eq : #ρ₀.free = b * m := card_free_andreevFixTable b m h
  have hpN : 1 ≤ p * (#ρ₀.free : ℝ) := by
    rw [hfree_eq, Nat.cast_mul]
    have hcalc : p * ((b : ℝ) * (m : ℝ)) = (r : ℝ) * (b : ℝ) := by
      dsimp [p]; field_simp
    rw [hcalc]
    have h1 : 1 ≤ r * b := Nat.mul_pos hr1 hb1
    exact_mod_cast h1
  have hshrink_applied := hshrink (2 ^ b + b * m) (andreevFunc b m) ρ₀ p hp0 hp1 hpN
  let Good : Finset (PartialAssignment (Fin (2 ^ b + b * m))) :=
    Finset.univ.filter fun ρ ↦ ρ.Extends ρ₀ ∧ ∀ j : Fin b, (ρ.free ∩ andreevBlock b m j).Nonempty
  let Bad : Finset (PartialAssignment (Fin (2 ^ b + b * m))) :=
    Finset.univ.filter fun ρ ↦ ρ.Extends ρ₀ ∧ ¬∀ j : Fin b, (ρ.free ∩ andreevBlock b m j).Nonempty
  have hbad_weight : ∑ ρ ∈ Bad, randomRestrictionWeight p ρ₀ ρ ≤ 1 / 2 := by
    have hsub : Bad ⊆ Finset.univ.biUnion fun j : Fin b ↦
        Finset.univ.filter fun ρ : PartialAssignment (Fin (2 ^ b + b * m)) ↦
          ρ.Extends ρ₀ ∧ ¬(ρ.free ∩ andreevBlock b m j).Nonempty := by
      intro ρ hρ
      obtain ⟨hext, hnot⟩ := (Finset.mem_filter.1 hρ).2
      push Not at hnot
      obtain ⟨j, hj⟩ := hnot
      exact Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _,
        Finset.mem_filter.2 ⟨Finset.mem_univ _, hext, Finset.not_nonempty_iff_eq_empty.2 hj⟩⟩
    have hle_union := Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun ρ _ _ ↦ randomRestrictionWeight_nonneg hp0 hp1 ρ₀ ρ)
    have hle_sum :
        ∑ ρ ∈ Finset.univ.biUnion (fun j : Fin b ↦
            Finset.univ.filter fun ρ : PartialAssignment (Fin (2 ^ b + b * m)) ↦
              ρ.Extends ρ₀ ∧ ¬(ρ.free ∩ andreevBlock b m j).Nonempty),
          randomRestrictionWeight p ρ₀ ρ ≤
        ∑ j : Fin b, ∑ ρ ∈ Finset.univ.filter (fun ρ : PartialAssignment (Fin (2 ^ b + b * m)) ↦
            ρ.Extends ρ₀ ∧ ¬(ρ.free ∩ andreevBlock b m j).Nonempty),
          randomRestrictionWeight p ρ₀ ρ := by
      let F : Fin b → Finset (PartialAssignment (Fin (2 ^ b + b * m))) := fun j ↦
        Finset.univ.filter fun ρ ↦ ρ.Extends ρ₀ ∧ ¬(ρ.free ∩ andreevBlock b m j).Nonempty
      change ∑ ρ ∈ Finset.univ.biUnion F, randomRestrictionWeight p ρ₀ ρ ≤
        ∑ j ∈ (Finset.univ : Finset (Fin b)), ∑ ρ ∈ F j, randomRestrictionWeight p ρ₀ ρ
      induction (Finset.univ : Finset (Fin b)) using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.biUnion_insert, Finset.sum_insert ha]
        have hu :
            ∑ ρ ∈ F a ∪ s.biUnion F, randomRestrictionWeight p ρ₀ ρ ≤
              (∑ ρ ∈ F a, randomRestrictionWeight p ρ₀ ρ) +
                ∑ ρ ∈ s.biUnion F, randomRestrictionWeight p ρ₀ ρ := by
          rw [← Finset.sdiff_union_self_eq_union (s := F a) (t := s.biUnion F),
            Finset.sum_union disjoint_sdiff_self_left]
          exact add_le_add
            (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
              fun ρ _ _ ↦ randomRestrictionWeight_nonneg hp0 hp1 ρ₀ ρ) le_rfl
        exact le_trans hu (add_le_add le_rfl ih)
    have hblock : ∀ j : Fin b,
        ∑ ρ ∈ Finset.univ.filter (fun ρ : PartialAssignment (Fin (2 ^ b + b * m)) ↦
            ρ.Extends ρ₀ ∧ ¬(ρ.free ∩ andreevBlock b m j).Nonempty),
          randomRestrictionWeight p ρ₀ ρ ≤ 1 / (2 * (b : ℝ)) := by
      intro j
      rw [sum_randomRestrictionWeight_not_nonempty_inter ρ₀
        (andreevBlock_subset_free_andreevFixTable b m h j), card_andreevBlock]
      have hpow := one_sub_div_pow_le_inv_two_pow hr1 hm
      have h2b_le : (2 * b : ℝ) ≤ (2 : ℝ) ^ r := by
        have hclog : 2 * b ≤ 2 ^ r :=
          le_trans (Nat.le_pow_clog (by decide) (2 * b))
            (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))
        exact_mod_cast hclog
      have h2r : (1 / 2 : ℝ) ^ r ≤ 1 / (2 * (b : ℝ)) := by
        rw [one_div_pow, one_div, one_div]
        exact inv_anti₀ (by positivity) h2b_le
      exact le_trans hpow h2r
    calc ∑ ρ ∈ Bad, randomRestrictionWeight p ρ₀ ρ
      _ ≤ ∑ j : Fin b, ∑ ρ ∈ Finset.univ.filter (fun ρ : PartialAssignment (Fin (2 ^ b + b * m)) ↦
            ρ.Extends ρ₀ ∧ ¬(ρ.free ∩ andreevBlock b m j).Nonempty),
          randomRestrictionWeight p ρ₀ ρ := le_trans hle_union hle_sum
      _ ≤ ∑ _j : Fin b, (1 / (2 * (b : ℝ))) := Finset.sum_le_sum fun j _ ↦ hblock j
      _ = (b : ℝ) * (1 / (2 * (b : ℝ))) := by simp
      _ = 1 / 2 := by field_simp
  have hsum_all :
      (∑ ρ ∈ Good, randomRestrictionWeight p ρ₀ ρ) +
        (∑ ρ ∈ Bad, randomRestrictionWeight p ρ₀ ρ) = 1 := by
    have hdisj : Disjoint Good Bad := by
      rw [Finset.disjoint_left]
      intro ρ hG hB
      exact (Finset.mem_filter.1 hB).2.2 (Finset.mem_filter.1 hG).2.2
    have hunion : Good ∪ Bad =
        Finset.univ.filter fun ρ : PartialAssignment (Fin (2 ^ b + b * m)) ↦ ρ.Extends ρ₀ := by
      ext ρ
      simp only [Good, Bad, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      tauto
    rw [← Finset.sum_union hdisj, hunion]
    have hnot :
        ∑ ρ ∈ Finset.univ.filter (fun ρ : PartialAssignment (Fin (2 ^ b + b * m)) ↦ ¬ρ.Extends ρ₀),
          randomRestrictionWeight p ρ₀ ρ = 0 :=
      Finset.sum_eq_zero fun ρ hρ ↦
        randomRestrictionWeight_eq_zero_of_not_extends (Finset.mem_filter.1 hρ).2
    have htot := sum_randomRestrictionWeight ρ₀ (p := p)
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun ρ : PartialAssignment (Fin (2 ^ b + b * m)) ↦ ρ.Extends ρ₀), hnot, add_zero] at htot
    exact htot
  have hgood_weight : 1 / 2 ≤ ∑ ρ ∈ Good, randomRestrictionWeight p ρ₀ ρ := by linarith
  have hex_good : ∃ ρ ∈ Good,
      (minU2LeafSize (andreevFunc b m ∘ ρ.fill) : ℝ) ≤
        2 * (C * (p ^ Γ * (minU2LeafSize (andreevFunc b m ∘ ρ₀.fill) : ℝ) +
          p * (#ρ₀.free : ℝ) + 1)) := by
    by_contra hcontra
    push Not at hcontra
    have hgood_ne : Good.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty.1 hempty, Finset.sum_empty] at hgood_weight
      linarith
    have hlt_sum :
        (∑ ρ ∈ Good, randomRestrictionWeight p ρ₀ ρ) *
            (2 * (C * (p ^ Γ * (minU2LeafSize (andreevFunc b m ∘ ρ₀.fill) : ℝ) +
              p * (#ρ₀.free : ℝ) + 1))) <
          ∑ ρ ∈ Good,
            randomRestrictionWeight p ρ₀ ρ * (minU2LeafSize (andreevFunc b m ∘ ρ.fill) : ℝ) := by
      have hpos_wt : ∃ ρ ∈ Good, 0 < randomRestrictionWeight p ρ₀ ρ := by
        by_contra hno
        push Not at hno
        have hzero : ∑ ρ ∈ Good, randomRestrictionWeight p ρ₀ ρ ≤ 0 :=
          Finset.sum_nonpos fun ρ hρ ↦ hno ρ hρ
        linarith
      rw [Finset.sum_mul]
      refine Finset.sum_lt_sum ?_ ?_
      · intro ρ hρ
        exact mul_le_mul_of_nonneg_left (hcontra ρ hρ).le
          (randomRestrictionWeight_nonneg hp0 hp1 ρ₀ ρ)
      · obtain ⟨ρ, hρ, hwt⟩ := hpos_wt
        exact ⟨ρ, hρ, mul_lt_mul_of_pos_left (hcontra ρ hρ) hwt⟩
    have hle_full :
        ∑ ρ ∈ Good,
            randomRestrictionWeight p ρ₀ ρ * (minU2LeafSize (andreevFunc b m ∘ ρ.fill) : ℝ) ≤
          ∑ ρ : PartialAssignment (Fin (2 ^ b + b * m)),
            randomRestrictionWeight p ρ₀ ρ * (minU2LeafSize (andreevFunc b m ∘ ρ.fill) : ℝ) := by
      refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ Good) ?_
      intro ρ _ _
      exact mul_nonneg (randomRestrictionWeight_nonneg hp0 hp1 ρ₀ ρ) (by positivity)
    have hRHS_nonneg : 0 ≤ C * (p ^ Γ * (minU2LeafSize (andreevFunc b m ∘ ρ₀.fill) : ℝ) +
        p * (#ρ₀.free : ℝ) + 1) := by positivity
    have hmul_half :
        C * (p ^ Γ * (minU2LeafSize (andreevFunc b m ∘ ρ₀.fill) : ℝ) +
            p * (#ρ₀.free : ℝ) + 1) ≤
          (∑ ρ ∈ Good, randomRestrictionWeight p ρ₀ ρ) *
            (2 * (C * (p ^ Γ * (minU2LeafSize (andreevFunc b m ∘ ρ₀.fill) : ℝ) +
              p * (#ρ₀.free : ℝ) + 1))) := by
      nlinarith
    linarith
  obtain ⟨ρ, hρG, hρ_bound⟩ := hex_good
  obtain ⟨hext, hblocks⟩ := (Finset.mem_filter.1 hρG).2
  have hproj : (minU2LeafSize h : ℝ) ≤ (minU2LeafSize (andreevFunc b m ∘ ρ.fill) : ℝ) := by
    exact_mod_cast minU2LeafSize_le_of_andreevBlock_nonempty hext hblocks
  have hcomp_fill : (minU2LeafSize (andreevFunc b m ∘ ρ₀.fill) : ℝ) ≤
      (minU2LeafSize (andreevFunc b m) : ℝ) := by
    exact_mod_cast minU2LeafSize_comp_fill_le (andreevFunc b m) ρ₀
  have hpr0 : 0 ≤ p ^ Γ := Real.rpow_nonneg hp0 _
  have hpN_eq : p * (#ρ₀.free : ℝ) = (r : ℝ) * (b : ℝ) := by
    rw [hfree_eq, Nat.cast_mul]
    dsimp [p]
    field_simp
  have hcomb : (minU2LeafSize h : ℝ) ≤
      2 * C * p ^ Γ * (minU2LeafSize (andreevFunc b m) : ℝ) +
        2 * C * ((r : ℝ) * (b : ℝ) + 1) := by
    nlinarith [mul_le_mul_of_nonneg_left hcomp_fill hpr0]
  have hr_le_b : r ≤ b := by
    have hclog_le : Nat.clog 2 (2 * b) ≤ b - 1 :=
      Nat.clog_le_of_le_pow (two_mul_le_two_pow_sub_one hb4)
    omega
  have hpoly_small : 24 * C * (b : ℝ) * ((r : ℝ) * (b : ℝ) + 1) ≤ (2 : ℝ) ^ b := by
    have hK_real : 48 * C ≤ (K : ℝ) := by
      have hceil : 48 * C ≤ (Nat.ceil (48 * C) : ℝ) := Nat.le_ceil (48 * C)
      have hK_le : (Nat.ceil (48 * C) : ℝ) ≤ (K : ℝ) := by exact_mod_cast Nat.le_succ _
      linarith
    have hrb1 : r * b + 1 ≤ 2 * b ^ 2 := by
      have : r * b ≤ b * b := Nat.mul_le_mul_right b hr_le_b
      have : 1 ≤ b * b := Nat.mul_pos hb1 hb1
      nlinarith
    have hB1R : ((K : ℝ) * (b : ℝ) ^ 3) ≤ (2 : ℝ) ^ b := by exact_mod_cast hB₁ b hb₁
    have hr_mul : (b : ℝ) * ((r : ℝ) * (b : ℝ) + 1) ≤ 2 * (b : ℝ) ^ 3 := by
      have hcast : b * (r * b + 1) ≤ 2 * b ^ 3 := by nlinarith [hrb1]
      exact_mod_cast hcast
    calc 24 * C * (b : ℝ) * ((r : ℝ) * (b : ℝ) + 1)
      _ = (24 * C) * ((b : ℝ) * ((r : ℝ) * (b : ℝ) + 1)) := by ring
      _ ≤ (24 * C) * (2 * (b : ℝ) ^ 3) := mul_le_mul_of_nonneg_left hr_mul (by positivity)
      _ = (48 * C) * (b : ℝ) ^ 3 := by ring
      _ ≤ (K : ℝ) * (b : ℝ) ^ 3 := mul_le_mul_of_nonneg_right hK_real (by positivity)
      _ ≤ (2 : ℝ) ^ b := hB1R
  have h2b_div : 2 * C * ((r : ℝ) * (b : ℝ) + 1) ≤ (2 : ℝ) ^ b / (12 * (b : ℝ)) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hmain_div : (2 : ℝ) ^ b / (6 * (b : ℝ)) ≤
      2 * C * p ^ Γ * (minU2LeafSize (andreevFunc b m) : ℝ) := by
    have hhalf : (2 : ℝ) ^ b / (3 * (b : ℝ)) < (minU2LeafSize h : ℝ) := by
      rw [div_lt_iff₀ (by positivity)]
      linarith
    have h12_6 : (2 : ℝ) ^ b / (6 * (b : ℝ)) + (2 : ℝ) ^ b / (12 * (b : ℝ)) ≤
        (2 : ℝ) ^ b / (3 * (b : ℝ)) := by
      have hpow0 : (0 : ℝ) ≤ (2 : ℝ) ^ b := by positivity
      have heq : (2 : ℝ) ^ b / (3 * (b : ℝ)) -
          ((2 : ℝ) ^ b / (6 * (b : ℝ)) + (2 : ℝ) ^ b / (12 * (b : ℝ))) =
          (2 : ℝ) ^ b / (12 * (b : ℝ)) := by field_simp; ring
      have hpos12 : 0 ≤ (2 : ℝ) ^ b / (12 * (b : ℝ)) := by positivity
      linarith
    linarith
  have hmΓ_pos : (0 : ℝ) < (m : ℝ) ^ Γ := Real.rpow_pos_of_pos hm_pos Γ
  have hpΓ : p ^ Γ = (r : ℝ) ^ Γ / (m : ℝ) ^ Γ := Real.div_rpow (by positivity) hm_pos.le Γ
  rw [hpΓ] at hmain_div
  have hmul := mul_le_mul_of_nonneg_right hmain_div
    (by positivity : (0 : ℝ) ≤ 6 * (b : ℝ) * (m : ℝ) ^ Γ)
  have hlhs :
      (2 : ℝ) ^ b / (6 * (b : ℝ)) * (6 * (b : ℝ) * (m : ℝ) ^ Γ) = (2 : ℝ) ^ b * (m : ℝ) ^ Γ := by
    field_simp
  have hrhs : 2 * C * ((r : ℝ) ^ Γ / (m : ℝ) ^ Γ) * (minU2LeafSize (andreevFunc b m) : ℝ) *
      (6 * (b : ℝ) * (m : ℝ) ^ Γ) =
      12 * C * (b : ℝ) * (r : ℝ) ^ Γ * (minU2LeafSize (andreevFunc b m) : ℝ) := by
    field_simp
    ring
  rw [hlhs, hrhs] at hmul
  exact hmul

/-- **Andreev's $n^{3 - o(1)}$ lower bound under exponent-$2$ shrinkage** (exact polylogarithmic
loss): if `HasFormulaShrinkage 2 C` holds with `C > 0`, then for all sufficiently large `b` and
`n := 2 ^ b`, `m := n / b`,
`n ^ 3 ≤ 48 * C * b ^ 3 * (Nat.clog 2 (2 * b) + 1) ^ 2 * minU2LeafSize (andreevFunc b m)`. -/
theorem andreev_cubic_lower_bound_of_exp2_shrinkage {C : ℝ} (hC : 0 < C)
    (hshrink : HasFormulaShrinkage 2 C) :
    ∃ B : ℕ, ∀ b ≥ B,
      ((2 ^ b : ℕ) : ℝ) ^ 3 ≤
        48 * C * (b : ℝ) ^ 3 * ((Nat.clog 2 (2 * b) + 1 : ℕ) : ℝ) ^ 2 *
          (minU2LeafSize (andreevFunc b (2 ^ b / b)) : ℝ) := by
  obtain ⟨B₀, hB₀⟩ := andreev_lower_bound_of_shrinkage (Γ := 2) (by norm_num) hC hshrink
  have hpow : ∀ b ≥ 8, b * (Nat.clog 2 (2 * b) + 1) ≤ 2 ^ b := by
    intro b hb
    have h4 : ∀ b ≥ 8, 2 * b ^ 2 ≤ 2 ^ b := by
      intro b hb
      induction b, hb using Nat.le_induction with
      | base => decide
      | succ k hk ih =>
        have h1 : 2 * (k + 1) ^ 2 ≤ 2 * (2 * k ^ 2) := by
          have hk8 : 8 ≤ k := hk
          nlinarith
        calc 2 * (k + 1) ^ 2 ≤ 2 * (2 * k ^ 2) := h1
          _ ≤ 2 * 2 ^ k := Nat.mul_le_mul_left 2 ih
          _ = 2 ^ (k + 1) := (pow_succ' 2 k).symm
    have hr : Nat.clog 2 (2 * b) + 1 ≤ b := by
      have := Nat.clog_le_of_le_pow (two_mul_le_two_pow_sub_one (b := b) (by omega))
      omega
    calc b * (Nat.clog 2 (2 * b) + 1) ≤ b * b := Nat.mul_le_mul_left b hr
      _ ≤ 2 * b ^ 2 := by nlinarith
      _ ≤ 2 ^ b := h4 b hb
  refine ⟨max B₀ 8, fun b hb ↦ ?_⟩
  have hb₀ : B₀ ≤ b := le_trans (le_max_left _ _) hb
  have hb8 : 8 ≤ b := le_trans (le_max_right _ _) hb
  have hm : Nat.clog 2 (2 * b) + 1 ≤ 2 ^ b / b :=
    (Nat.le_div_iff_mul_le (by omega)).2 (by rw [mul_comm]; exact hpow b hb8)
  have hlb := hB₀ b hb₀ (2 ^ b / b) hm
  simp only [Real.rpow_two] at hlb
  have h2b_le : (2 ^ b : ℕ) ≤ 2 * b * (2 ^ b / b) := by
    have hdiv := Nat.lt_div_mul_add (a := 2 ^ b) (b := b) (by omega)
    have hge1 : 1 ≤ 2 ^ b / b := le_trans (by omega) hm
    have hmul_comm : b * (2 ^ b / b) = 2 ^ b / b * b := mul_comm _ _
    nlinarith
  have h2bR : ((2 ^ b : ℕ) : ℝ) ≤ 2 * (b : ℝ) * ((2 ^ b / b : ℕ) : ℝ) := by
    exact_mod_cast h2b_le
  have hsq : ((2 ^ b : ℕ) : ℝ) ^ 2 ≤ 4 * (b : ℝ) ^ 2 * ((2 ^ b / b : ℕ) : ℝ) ^ 2 := by
    calc ((2 ^ b : ℕ) : ℝ) ^ 2
      _ ≤ (2 * (b : ℝ) * ((2 ^ b / b : ℕ) : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) h2bR 2
      _ = 4 * (b : ℝ) ^ 2 * ((2 ^ b / b : ℕ) : ℝ) ^ 2 := by ring
  calc ((2 ^ b : ℕ) : ℝ) ^ 3
    _ = ((2 ^ b : ℕ) : ℝ) * ((2 ^ b : ℕ) : ℝ) ^ 2 := by ring
    _ ≤ ((2 ^ b : ℕ) : ℝ) * (4 * (b : ℝ) ^ 2 * ((2 ^ b / b : ℕ) : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_left hsq (by positivity)
    _ = 4 * (b : ℝ) ^ 2 * (((2 : ℝ) ^ b) * ((2 ^ b / b : ℕ) : ℝ) ^ 2) := by
      push_cast; ring
    _ ≤ 4 * (b : ℝ) ^ 2 *
          (12 * C * (b : ℝ) * ((Nat.clog 2 (2 * b) + 1 : ℕ) : ℝ) ^ 2 *
            (minU2LeafSize (andreevFunc b (2 ^ b / b)) : ℝ)) :=
      mul_le_mul_of_nonneg_left hlb (by positivity)
    _ = 48 * C * (b : ℝ) ^ 3 * ((Nat.clog 2 (2 * b) + 1 : ℕ) : ℝ) ^ 2 *
          (minU2LeafSize (andreevFunc b (2 ^ b / b)) : ℝ) := by ring

private lemma exists_nat_mul_pow_five_le_two_pow (A : ℕ) :
    ∃ Q : ℕ, ∀ q ≥ Q, A * q ^ 5 ≤ 2 ^ q := by
  have h5 : ∀ q ≥ 40, q ^ 5 ≤ 2 ^ q := by
    intro q hq
    induction q, hq using Nat.le_induction with
    | base => decide
    | succ m hm ih =>
      have hpoly : (m + 1) ^ 5 ≤ 2 * m ^ 5 := by
        have h1 : 5 * m ^ 4 + 10 * m ^ 3 + 10 * m ^ 2 + 5 * m + 1 ≤ 31 * m ^ 4 := by
          have hm1 : 1 ≤ m := by omega
          have hm2 : m ^ 2 ≤ m ^ 4 := Nat.pow_le_pow_right hm1 (by decide)
          have hm3 : m ^ 3 ≤ m ^ 4 := Nat.pow_le_pow_right hm1 (by decide)
          have hm1' : m ≤ m ^ 4 := by simpa using Nat.pow_le_pow_right hm1 (by decide : 1 ≤ 4)
          have hm0 : 1 ≤ m ^ 4 := Nat.one_le_pow 4 m hm1
          omega
        have h2 : 31 * m ^ 4 ≤ m ^ 5 := by
          calc 31 * m ^ 4 ≤ m * m ^ 4 := Nat.mul_le_mul_right _ (by omega)
            _ = m ^ 5 := by ring
        calc (m + 1) ^ 5
          _ = m ^ 5 + (5 * m ^ 4 + 10 * m ^ 3 + 10 * m ^ 2 + 5 * m + 1) := by ring
          _ ≤ m ^ 5 + m ^ 5 := Nat.add_le_add_left (le_trans h1 h2) _
          _ = 2 * m ^ 5 := by ring
      calc (m + 1) ^ 5 ≤ 2 * m ^ 5 := hpoly
        _ ≤ 2 * 2 ^ m := Nat.mul_le_mul_left 2 ih
        _ = 2 ^ (m + 1) := (pow_succ' 2 m).symm
  refine ⟨max 80 (2 * (243 * A + 1)), fun q hq ↦ ?_⟩
  have hq80 : 80 ≤ q := le_trans (le_max_left _ _) hq
  have hdiv40 : 40 ≤ q / 2 := by omega
  have hpow_half : (q / 2) ^ 5 ≤ 2 ^ (q / 2) := h5 (q / 2) hdiv40
  have hq_le : q ≤ 3 * (q / 2) := by omega
  have hq5 : q ^ 5 ≤ 243 * (q / 2) ^ 5 := by
    calc q ^ 5 ≤ (3 * (q / 2)) ^ 5 := Nat.pow_le_pow_left hq_le 5
      _ = 243 * (q / 2) ^ 5 := by ring
  have hrem : 243 * A ≤ 2 ^ (q - q / 2) := by
    have hqA : 243 * A ≤ q - q / 2 := by
      have : 2 * (243 * A + 1) ≤ q := le_trans (le_max_right _ _) hq
      omega
    exact le_trans hqA (Nat.lt_pow_self (by decide : 1 < 2) (n := q - q / 2)).le
  calc A * q ^ 5
    _ ≤ A * (243 * (q / 2) ^ 5) := Nat.mul_le_mul_left A hq5
    _ = (243 * A) * (q / 2) ^ 5 := by ring
    _ ≤ 2 ^ (q - q / 2) * 2 ^ (q / 2) := Nat.mul_le_mul hrem hpow_half
    _ = 2 ^ (q - q / 2 + q / 2) := (pow_add 2 _ _).symm
    _ = 2 ^ q := by rw [Nat.sub_add_cancel (Nat.div_le_self q 2)]

/-- **Andreev's $n^{3 - o(1)}$ lower bound in `rpow` form** under exponent-$2$ shrinkage:
for any `ε > 0`, for all sufficiently large `b`,
`((2 ^ b : ℕ) : ℝ) ^ (3 - ε) ≤ minU2LeafSize (andreevFunc b (2 ^ b / b))`. -/
theorem andreev_rpow_lower_bound_of_exp2_shrinkage {C : ℝ} (hC : 0 < C)
    (hshrink : HasFormulaShrinkage 2 C) {ε : ℝ} (hε : 0 < ε) :
    ∃ B : ℕ, ∀ b ≥ B,
      ((2 ^ b : ℕ) : ℝ) ^ (3 - ε) ≤
        (minU2LeafSize (andreevFunc b (2 ^ b / b)) : ℝ) := by
  obtain ⟨B₀, hB₀⟩ := andreev_cubic_lower_bound_of_exp2_shrinkage hC hshrink
  have h2eps : 1 < (2 : ℝ) ^ ε := Real.one_lt_rpow (by norm_num) hε
  obtain ⟨k, hk2⟩ := pow_unbounded_of_one_lt (2 : ℝ) h2eps
  have hk1 : 1 ≤ k := by
    by_contra hk0
    have : k = 0 := by omega
    rw [this, pow_zero] at hk2
    linarith
  let A : ℕ := Nat.ceil (192 * C) * (2 * k) ^ 5 + 1
  obtain ⟨Q, hQ⟩ := exists_nat_mul_pow_five_le_two_pow A
  refine ⟨max (max B₀ 4) (k * max Q 1), fun b hb ↦ ?_⟩
  have hb₀ : B₀ ≤ b := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hb
  have hb4 : 4 ≤ b := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hb
  have hbk : k * max Q 1 ≤ b := le_trans (le_max_right _ _) hb
  set q := b / k
  have hq_ge : max Q 1 ≤ q := (Nat.le_div_iff_mul_le (by omega)).2 (by rw [mul_comm]; exact hbk)
  have hqQ : Q ≤ q := le_trans (le_max_left _ _) hq_ge
  have hq1 : 1 ≤ q := le_trans (le_max_right _ _) hq_ge
  have hb_le : b ≤ 2 * k * q := by
    have hdiv : b < k * q + k := by
      simpa [q, mul_comm] using Nat.lt_div_mul_add (a := b) (b := k) (by omega)
    have hkq_le : k * q + k ≤ 2 * k * q := by
      calc k * q + k = k * (q + 1) := by ring
        _ ≤ k * (2 * q) := Nat.mul_le_mul_left k (by omega)
        _ = 2 * k * q := by ring
    exact le_trans (Nat.le_of_lt hdiv) hkq_le
  have hpoly_nat : Nat.ceil (192 * C) * b ^ 5 ≤ 2 ^ q := by
    calc Nat.ceil (192 * C) * b ^ 5
      _ ≤ Nat.ceil (192 * C) * (2 * k * q) ^ 5 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hb_le 5)
      _ = (Nat.ceil (192 * C) * (2 * k) ^ 5) * q ^ 5 := by ring
      _ ≤ A * q ^ 5 := Nat.mul_le_mul_right _ (Nat.le_succ _)
      _ ≤ 2 ^ q := hQ q hqQ
  have hclog_le : Nat.clog 2 (2 * b) + 1 ≤ 2 * b := by
    have h2b_le : 2 * b ≤ 2 ^ (2 * b - 1) :=
      le_trans (two_mul_le_two_pow_sub_one hb4) (Nat.pow_le_pow_right (by decide) (by omega))
    have hc := Nat.clog_le_of_le_pow h2b_le
    omega
  have hpoly_real :
      48 * C * (b : ℝ) ^ 3 * ((Nat.clog 2 (2 * b) + 1 : ℕ) : ℝ) ^ 2 ≤
        ((2 ^ b : ℕ) : ℝ) ^ ε := by
    have hc1 : ((Nat.clog 2 (2 * b) + 1 : ℕ) : ℝ) ≤ 2 * (b : ℝ) := by exact_mod_cast hclog_le
    have h48 : 48 * C * (b : ℝ) ^ 3 * (2 * (b : ℝ)) ^ 2 = 192 * C * (b : ℝ) ^ 5 := by ring
    have hpowq : (2 : ℝ) ^ q ≤ ((2 ^ b : ℕ) : ℝ) ^ ε := by
      have hkq : k * q ≤ b := by
        rw [mul_comm]; exact Nat.div_mul_le_self b k
      have h2_le : (2 : ℝ) ^ q ≤ (((2 : ℝ) ^ ε) ^ k) ^ q :=
        pow_le_pow_left₀ (by norm_num) hk2.le q
      have hrhs_eq : (((2 : ℝ) ^ ε) ^ k) ^ q = (2 : ℝ) ^ (ε * (k * q : ℕ)) := by
        rw [← pow_mul, ← Real.rpow_natCast ((2 : ℝ) ^ ε) (k * q),
          ← Real.rpow_mul (by norm_num)]
      have hle_b : (2 : ℝ) ^ (ε * (k * q : ℕ)) ≤ (2 : ℝ) ^ (ε * (b : ℝ)) := by
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast hkq) hε.le
      have hcast_b : (2 : ℝ) ^ (ε * (b : ℝ)) = ((2 ^ b : ℕ) : ℝ) ^ ε := by
        rw [mul_comm, Real.rpow_mul (by norm_num), Real.rpow_natCast]
        push_cast; rfl
      exact le_trans h2_le (le_trans hrhs_eq.le (le_trans hle_b hcast_b.le))
    have hpolyR : (192 * C) * (b : ℝ) ^ 5 ≤ (2 : ℝ) ^ q := by
      have hNatR : ((Nat.ceil (192 * C) : ℝ) * (b : ℝ) ^ 5) ≤ (2 : ℝ) ^ q := by
        exact_mod_cast hpoly_nat
      have hceil : 192 * C ≤ (Nat.ceil (192 * C) : ℝ) := Nat.le_ceil (192 * C)
      exact le_trans (mul_le_mul_of_nonneg_right hceil (by positivity)) hNatR
    calc 48 * C * (b : ℝ) ^ 3 * ((Nat.clog 2 (2 * b) + 1 : ℕ) : ℝ) ^ 2
      _ ≤ 48 * C * (b : ℝ) ^ 3 * (2 * (b : ℝ)) ^ 2 := by
        gcongr
      _ = 192 * C * (b : ℝ) ^ 5 := h48
      _ ≤ (2 : ℝ) ^ q := hpolyR
      _ ≤ ((2 ^ b : ℕ) : ℝ) ^ ε := hpowq
  have hcubic := hB₀ b hb₀
  have hLpos : (0 : ℝ) ≤ (minU2LeafSize (andreevFunc b (2 ^ b / b)) : ℝ) := by positivity
  have hcomb : ((2 ^ b : ℕ) : ℝ) ^ 3 ≤
      ((2 ^ b : ℕ) : ℝ) ^ ε * (minU2LeafSize (andreevFunc b (2 ^ b / b)) : ℝ) :=
    le_trans hcubic (mul_le_mul_of_nonneg_right hpoly_real hLpos)
  have h2bpos : (0 : ℝ) < ((2 ^ b : ℕ) : ℝ) := by positivity
  have heps_pos : (0 : ℝ) < ((2 ^ b : ℕ) : ℝ) ^ ε := Real.rpow_pos_of_pos h2bpos ε
  have hrpow_sub : ((2 ^ b : ℕ) : ℝ) ^ (3 - ε) =
      ((2 ^ b : ℕ) : ℝ) ^ 3 / ((2 ^ b : ℕ) : ℝ) ^ ε := by
    rw [Real.rpow_sub h2bpos]
    norm_cast
  rw [hrpow_sub, div_le_iff₀ heps_pos, mul_comm]
  exact hcomb

end ShrinkageToAndreev

end PaperLib.Computability
