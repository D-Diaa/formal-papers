/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Algebra.GCDMonoid.Nat
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.NumberTheory.Bernoulli
public import Mathlib.Order.Interval.Finset.Nat

import PaperLib.NumberTheory.BernoulliPolynomial.ToddDenominator
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# The Erdős–Moser Equation and Integer-Coefficient Faulhaber Polynomials

This module develops the elementary theory of the **Erdős–Moser equation**
$$\sum_{i = 1}^{m - 1} i^k = m^k, \qquad k \ge 1,\; m \ge 3,$$
the canonical open **Erdős–Moser conjecture** (`PaperLib.Nat.ErdosMoserConjecture`), the
endpoint-centered Euler–Maclaurin / Faulhaber expansion of $\sum_{i = 1}^n i^k$ (both over
$\mathbb{Q}$ and in integral form over $\mathbb{R}$), and the LCM denominator
$D_k = \mathrm{faulhaberLcmDenominator}(k)$ that clears all Bernoulli and factorial denominators to
yield an integer-coefficient polynomial `PaperLib.Polynomial.faulhaberIntPoly k : ℤ[X]`.

## Main declarations

- `PaperLib.Nat.IsErdosMoserSolution`, `PaperLib.Nat.isErdosMoserSolution_def`,
  `PaperLib.Nat.isErdosMoserSolution_iff`, `PaperLib.Nat.isErdosMoserSolution_iff_sum_range`:
  predicate `1 ≤ k ∧ 3 ≤ m ∧ ∑ i ∈ Finset.Ico 1 m, i ^ k = m ^ k`, field projections, and
  equivalence with `Finset.range m` sums.
- `PaperLib.Nat.ErdosMoserConjecture`, `PaperLib.Nat.erdosMoserConjecture_def`,
  `PaperLib.Nat.erdosMoserConjecture_iff`: canonical open conjecture asserting that `(1, 3)` is the
  unique solution.
- `PaperLib.Nat.isErdosMoserSolution_one_three`, `PaperLib.Nat.isErdosMoserSolution_one_iff`, and
  boundary sharpness witnesses (`PaperLib.Nat.not_sum_Ico_pow_eq_pow_one`,
  `PaperLib.Nat.not_sum_Ico_pow_eq_pow_two`, `PaperLib.Nat.sum_Ico_pow_zero_two`,
  `PaperLib.Nat.sum_Ico_pow_base_zero`, `PaperLib.Nat.not_sum_Ico_pow_zero_zero`,
  `PaperLib.Nat.sum_Ico_pow_zero_iff`).
- `PaperLib.Bernoulli.sum_descFactorial_mul_bernoulli_div_factorial`: vanishing of the endpoint
  Bernoulli balance `-(1 / (k + 1)) + 1 / 2 - ∑ r ∈ Finset.Icc 1 (k / 2), (B_{2r} / (2r)!) *
  k^{\underline{2r-1}}`.
- `PaperLib.Nat.sum_Ico_pow_eq_bernoulli_eulerMaclaurin`,
  `PaperLib.Nat.sum_Ico_pow_eq_eulerMaclaurin`,
  `PaperLib.Nat.sum_Ico_pow_eq_integral_eulerMaclaurin`: unshifted and endpoint-centered
  Euler–Maclaurin power-sum formulas over $\mathbb{Q}$ and $\mathbb{R}$.
- `PaperLib.Nat.faulhaberLcmDenominator`,
  `PaperLib.Nat.faulhaberLcmDenominator_eq_lcm_factorial`,
  `PaperLib.Bernoulli.faulhaberLcmDenominator_mul_bernoulli_descFactorial_isInt`,
  `PaperLib.Bernoulli.faulhaberTermCoeff`, `PaperLib.Bernoulli.faulhaberTermCoeff_spec`: LCM
  denominator clearing via von Staudt–Clausen and squarefreeness of even Bernoulli denominators.
- `PaperLib.Polynomial.faulhaberIntPoly`, `PaperLib.Polynomial.aeval_natCast_faulhaberIntPoly`,
  `PaperLib.Polynomial.natDegree_faulhaberIntPoly`,
  `PaperLib.Polynomial.leadingCoeff_faulhaberIntPoly`,
  `PaperLib.Polynomial.coeff_zero_faulhaberIntPoly`: integer-coefficient Faulhaber polynomial in
  `X - 1`, its evaluations at natural numbers, degree, leading coefficient, and vanishing constant
  term.
-/

public section

namespace PaperLib.Nat

open _root_.Nat

/-! ### 1. Erdős–Moser Solutions, the Open Conjecture, and Boundary Sharpness -/

/-- A pair `(k, m)` of natural numbers is an *Erdős–Moser solution* if `1 ≤ k`, `3 ≤ m`, and
`∑ i ∈ Finset.Ico 1 m, i ^ k = m ^ k`. -/
@[expose]
def IsErdosMoserSolution (k m : ℕ) : Prop :=
  1 ≤ k ∧ 3 ≤ m ∧ ∑ i ∈ Finset.Ico 1 m, i ^ k = m ^ k

/-- Definitional equality for `PaperLib.Nat.IsErdosMoserSolution`. -/
lemma isErdosMoserSolution_def (k m : ℕ) :
    IsErdosMoserSolution k m = (1 ≤ k ∧ 3 ≤ m ∧ ∑ i ∈ Finset.Ico 1 m, i ^ k = m ^ k) :=
  rfl

/-- Unfolding characterization of `PaperLib.Nat.IsErdosMoserSolution`. -/
@[grind =]
theorem isErdosMoserSolution_iff {k m : ℕ} :
    IsErdosMoserSolution k m ↔ 1 ≤ k ∧ 3 ≤ m ∧ ∑ i ∈ Finset.Ico 1 m, i ^ k = m ^ k :=
  Iff.rfl

/-- Exponent lower bound `1 ≤ k` of an Erdős–Moser solution. -/
theorem IsErdosMoserSolution.one_le_exp {k m : ℕ} (h : IsErdosMoserSolution k m) : 1 ≤ k :=
  h.1

/-- Base lower bound `3 ≤ m` of an Erdős–Moser solution. -/
theorem IsErdosMoserSolution.three_le_base {k m : ℕ} (h : IsErdosMoserSolution k m) : 3 ≤ m :=
  h.2.1

/-- Power-sum identity `∑ i ∈ Finset.Ico 1 m, i ^ k = m ^ k` of an Erdős–Moser solution. -/
theorem IsErdosMoserSolution.sum_eq_pow {k m : ℕ} (h : IsErdosMoserSolution k m) :
    ∑ i ∈ Finset.Ico 1 m, i ^ k = m ^ k :=
  h.2.2

/-- Equivalence of `PaperLib.Nat.IsErdosMoserSolution` with the `0`-indexed `Finset.range m` power
sum when `1 ≤ k` (since `0 ^ k = 0`). -/
theorem isErdosMoserSolution_iff_sum_range {k m : ℕ} :
    IsErdosMoserSolution k m ↔ 1 ≤ k ∧ 3 ≤ m ∧ ∑ i ∈ Finset.range m, i ^ k = m ^ k := by
  rw [isErdosMoserSolution_iff]
  refine ⟨fun ⟨hk, hm, hsum⟩ ↦ ⟨hk, hm, ?_⟩, fun ⟨hk, hm, hsum⟩ ↦ ⟨hk, hm, ?_⟩⟩
  · rw [Finset.sum_range_eq_add_Ico (fun i ↦ i ^ k) (by omega : 1 ≤ m)]
    simpa [Nat.zero_pow (by omega : 0 < k)] using hsum
  · rw [Finset.sum_range_eq_add_Ico (fun i ↦ i ^ k) (by omega : 1 ≤ m)] at hsum
    simpa [Nat.zero_pow (by omega : 0 < k)] using hsum

/-- **The Erdős–Moser Conjecture (1950)**: the only solution `(k, m)` in integers `k ≥ 1`, `m ≥ 3`
to `1 ^ k + 2 ^ k + ... + (m - 1) ^ k = m ^ k` (equivalently `IsErdosMoserSolution k m`) is
`k = 1`, `m = 3`.

References:
* P. Erdős (1950), communicated to L. Moser.
* L. Moser, *On the Diophantine equation $1^n + 2^n + 3^n + \dots + (m-1)^n = m^n$*, Scripta
  Math. **19** (1953), 84–88.
* Y. Gallot, P. Moree, and W. Zudilin, *The Erdős–Moser equation
  $1^k + 2^k + \cdots + (m - 1)^k = m^k$ revisited using continued fractions*, Math. Comp. **80**
  (2011), 1221–1237.
* P. Moree, survey on the Erdős–Moser equation (2013). -/
@[expose]
def ErdosMoserConjecture : Prop :=
  ∀ k m : ℕ, IsErdosMoserSolution k m → k = 1 ∧ m = 3

/-- Definitional equality for `PaperLib.Nat.ErdosMoserConjecture`. -/
lemma erdosMoserConjecture_def :
    ErdosMoserConjecture = (∀ k m : ℕ, IsErdosMoserSolution k m → k = 1 ∧ m = 3) :=
  rfl

/-- Unfolding characterization of `PaperLib.Nat.ErdosMoserConjecture`. -/
theorem erdosMoserConjecture_iff :
    ErdosMoserConjecture ↔ ∀ k m : ℕ, IsErdosMoserSolution k m → k = 1 ∧ m = 3 :=
  Iff.rfl

/-- Concrete Erdős–Moser solution at `(k, m) = (1, 3)`: `1 + 2 = 3`. -/
theorem isErdosMoserSolution_one_three : IsErdosMoserSolution 1 3 := by
  rw [isErdosMoserSolution_iff]
  decide

/-- Classification of Erdős–Moser solutions at exponent `k = 1`: `IsErdosMoserSolution 1 m` holds
if and only if `m = 3`. -/
theorem isErdosMoserSolution_one_iff {m : ℕ} : IsErdosMoserSolution 1 m ↔ m = 3 := by
  constructor
  · intro h
    obtain ⟨_, hm, hsum⟩ := isErdosMoserSolution_iff_sum_range.mp h
    simp only [pow_one] at hsum
    have htri := Finset.sum_range_id_mul_two m
    rw [hsum] at htri
    have hm_pos : 0 < m := by omega
    have hpred : m - 1 = 2 := Nat.eq_of_mul_eq_mul_left hm_pos htri.symm
    omega
  · rintro rfl
    exact isErdosMoserSolution_one_three

/-- Boundary sharpness at `m = 1` for `k ≥ 1`: `∑ i ∈ Finset.Ico 1 1, i ^ k = 0 ≠ 1 ^ k`. -/
theorem not_sum_Ico_pow_eq_pow_one {k : ℕ} (hk : 1 ≤ k) :
    ∑ i ∈ Finset.Ico 1 1, i ^ k ≠ 1 ^ k := by
  have hpow : 1 ^ 1 ≤ 1 ^ k := Nat.pow_le_pow_right (by decide) hk
  rw [Finset.Ico_eq_empty_of_le le_rfl, Finset.sum_empty]
  omega

/-- Boundary sharpness at `m = 2` for `k ≥ 1`: `∑ i ∈ Finset.Ico 1 2, i ^ k = 1 ≠ 2 ^ k`. -/
theorem not_sum_Ico_pow_eq_pow_two {k : ℕ} (hk : 1 ≤ k) :
    ∑ i ∈ Finset.Ico 1 2, i ^ k ≠ 2 ^ k := by
  have hpow : 2 ^ 1 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
  simp only [Nat.Ico_succ_singleton, Finset.sum_singleton, one_pow]
  omega

/-- Exponent-guard witness at `(k, m) = (0, 2)`: allowing `k = 0` produces the spurious equality
`∑ i ∈ Finset.Ico 1 2, i ^ 0 = 2 ^ 0`. -/
theorem sum_Ico_pow_zero_two : ∑ i ∈ Finset.Ico 1 2, i ^ 0 = 2 ^ 0 := by
  decide

/-- Base-guard witness at `m = 0` for `k ≥ 1`: `∑ i ∈ Finset.Ico 1 0, i ^ k = 0 ^ k` holds
trivially when `m = 0` is not excluded. -/
theorem sum_Ico_pow_base_zero {k : ℕ} (hk : 1 ≤ k) :
    ∑ i ∈ Finset.Ico 1 0, i ^ k = 0 ^ k := by
  rw [Finset.Ico_eq_empty_of_le (by decide), Finset.sum_empty, Nat.zero_pow (by omega)]

/-- Non-solution at `(k, m) = (0, 0)`: `∑ i ∈ Finset.Ico 1 0, i ^ 0 ≠ 0 ^ 0`. -/
theorem not_sum_Ico_pow_zero_zero : ∑ i ∈ Finset.Ico 1 0, i ^ 0 ≠ 0 ^ 0 := by
  decide

/-- Classification at exponent `k = 0`: `∑ i ∈ Finset.Ico 1 m, i ^ 0 = m ^ 0` holds if and
only if `m = 2`. -/
theorem sum_Ico_pow_zero_iff {m : ℕ} :
    ∑ i ∈ Finset.Ico 1 m, i ^ 0 = m ^ 0 ↔ m = 2 := by
  simp only [pow_zero, Finset.sum_const, Nat.card_Ico, smul_eq_mul, mul_one]
  omega

end PaperLib.Nat

/-! ### 2. Endpoint-Centered Euler–Maclaurin Expansion and Bernoulli Vanishing Identity -/

section PrivatePowerSumHelpers

private lemma sum_Ico_two_even_eq_sum_Icc {α : Type*} [AddCommMonoid α] (k : ℕ) (f : ℕ → α)
    (hodd : ∀ j, 1 < j → Odd j → f j = 0) :
    ∑ j ∈ Finset.Ico 2 (k + 1), f j = ∑ r ∈ Finset.Icc 1 (k / 2), f (2 * r) := by
  classical
  have hfilt : ∑ j ∈ Finset.Ico 2 (k + 1), f j =
      ∑ j ∈ (Finset.Ico 2 (k + 1)).filter Even, f j := by
    rw [Finset.sum_filter_of_ne]
    intro j hj hfne
    rw [← Nat.not_odd_iff_even]
    intro hoddj
    exact hfne (hodd j (by have := (Finset.mem_Ico.mp hj).1; omega) hoddj)
  have himg : (Finset.Ico 2 (k + 1)).filter Even = (Finset.Icc 1 (k / 2)).image (2 * ·) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_image, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨hj2, hjk⟩, ⟨r, hjr⟩⟩
      exact ⟨r, ⟨by omega, by omega⟩, by omega⟩
    · rintro ⟨r, ⟨hr1, hrk⟩, rfl⟩
      exact ⟨⟨by omega, by omega⟩, ⟨r, by omega⟩⟩
  rw [hfilt, himg, Finset.sum_image]
  intro a _ b _ hab
  dsimp only at hab
  omega

private lemma add_one_mul_descFactorial_eq (k j : ℕ) (hj : 1 ≤ j) :
    (k + 1) * k.descFactorial (j - 1) = (k + 1).choose j * j.factorial := by
  obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
  rw [Nat.add_sub_cancel, Nat.descFactorial_eq_factorial_mul_choose]
  calc (k + 1) * (m.factorial * k.choose m) = m.factorial * ((k + 1) * k.choose m) := by ring
    _ = m.factorial * ((k + 1).choose (m + 1) * (m + 1)) := by rw [Nat.add_one_mul_choose_eq]
    _ = (k + 1).choose (m + 1) * ((m + 1) * m.factorial) := by ring
    _ = (k + 1).choose (m + 1) * (m + 1).factorial := by rw [Nat.factorial_succ]

private lemma choose_succ_div_add_one_eq_descFactorial_div_factorial (k j : ℕ) (hj : 1 ≤ j) :
    ((k + 1).choose j : ℚ) / ((k : ℚ) + 1) =
      (k.descFactorial (j - 1) : ℚ) / (j.factorial : ℚ) := by
  have hk1 : (k : ℚ) + 1 ≠ 0 := by positivity
  have hjf : (j.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  rw [div_eq_div_iff hk1 hjf, mul_comm ((k.descFactorial (j - 1) : ℕ) : ℚ)]
  exact_mod_cast (add_one_mul_descFactorial_eq k j hj).symm

end PrivatePowerSumHelpers

namespace PaperLib.Bernoulli

/-- Endpoint Bernoulli balance identity for `k ≥ 1`:
$$-\frac{1}{k + 1} + \frac{1}{2} - \sum_{r = 1}^{\lfloor k / 2 \rfloor}
\frac{B_{2r}}{(2r)!}\, k^{\underline{2r - 1}} = 0.$$ -/
theorem sum_descFactorial_mul_bernoulli_div_factorial {k : ℕ} (hk : 1 ≤ k) :
    -(1 / ((k : ℚ) + 1)) + 1 / 2 -
      ∑ r ∈ Finset.Icc 1 (k / 2),
        (bernoulli (2 * r) / ((2 * r).factorial : ℚ)) * (k.descFactorial (2 * r - 1) : ℚ) = 0 := by
  have hsum := sum_bernoulli (k + 1)
  have hk1_ne : k + 1 ≠ 1 := by omega
  rw [ite_eq_right hk1_ne, Finset.range_eq_Ico,
    Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < k + 1),
    Finset.sum_eq_sum_Ico_succ_bot (by omega : 1 < k + 1)] at hsum
  simp only [Nat.choose_zero_right, Nat.cast_one, bernoulli_zero, mul_one, Nat.choose_one_right,
    Nat.cast_add, bernoulli_one] at hsum
  rw [show (1 + 1 : ℕ) = 2 from rfl] at hsum
  have hk1Q : (k : ℚ) + 1 ≠ 0 := by positivity
  have hdiv := congrArg (· / ((k : ℚ) + 1)) hsum
  rw [zero_div] at hdiv
  have hrew : ∑ j ∈ Finset.Ico 2 (k + 1),
        (((k + 1).choose j : ℚ) * bernoulli j) / ((k : ℚ) + 1) =
      ∑ r ∈ Finset.Icc 1 (k / 2),
        (bernoulli (2 * r) / ((2 * r).factorial : ℚ)) * (k.descFactorial (2 * r - 1) : ℚ) := by
    have hterm : ∀ j ∈ Finset.Ico 2 (k + 1),
        (((k + 1).choose j : ℚ) * bernoulli j) / ((k : ℚ) + 1) =
          (bernoulli j / (j.factorial : ℚ)) * (k.descFactorial (j - 1) : ℚ) := by
      intro j hj
      have hj1 : 1 ≤ j := by have := (Finset.mem_Ico.mp hj).1; omega
      have hch := choose_succ_div_add_one_eq_descFactorial_div_factorial k j hj1
      linear_combination (bernoulli j) * hch
    rw [Finset.sum_congr rfl hterm]
    exact sum_Ico_two_even_eq_sum_Icc k
      (fun j ↦ (bernoulli j / (j.factorial : ℚ)) * (k.descFactorial (j - 1) : ℚ))
      (fun j hgt hodd ↦ by rw [bernoulli_eq_zero_of_odd hodd hgt, zero_div, zero_mul])
  rw [add_div, add_div, Finset.sum_div, hrew, mul_div_cancel_left₀ _ hk1Q] at hdiv
  linarith

end PaperLib.Bernoulli

namespace PaperLib.Nat

open _root_.Nat

/-- Unshifted endpoint-centered rational Euler–Maclaurin / Faulhaber formula for
`∑ i ∈ Finset.Ico 1 (n + 1), (i : ℚ) ^ k` when `1 ≤ k`. -/
theorem sum_Ico_pow_eq_bernoulli_eulerMaclaurin (n : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    (∑ i ∈ Finset.Ico 1 (n + 1), (i : ℚ) ^ k) =
      (n : ℚ) ^ (k + 1) / ((k : ℚ) + 1) + (n : ℚ) ^ k / 2 +
        ∑ r ∈ Finset.Icc 1 (k / 2),
          (bernoulli (2 * r) / ((2 * r).factorial : ℚ)) *
            (k.descFactorial (2 * r - 1) : ℚ) * (n : ℚ) ^ (k - (2 * r - 1)) := by
  have hs := sum_Ico_pow n k
  rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < k + 1),
    Finset.sum_eq_sum_Ico_succ_bot (by omega : 1 < k + 1)] at hs
  simp only [bernoulli'_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero,
    bernoulli'_one, Nat.choose_one_right, Nat.cast_add, Nat.add_sub_cancel] at hs
  rw [show (1 + 1 : ℕ) = 2 from rfl] at hs
  have hk1Q : (k : ℚ) + 1 ≠ 0 := by positivity
  have h1 : (1 / 2 : ℚ) * ((k : ℚ) + 1) * (n : ℚ) ^ k / ((k : ℚ) + 1) = (n : ℚ) ^ k / 2 := by
    field_simp
  have hrew : ∑ j ∈ Finset.Ico 2 (k + 1),
        bernoulli' j * ((k + 1).choose j : ℚ) * (n : ℚ) ^ (k + 1 - j) / ((k : ℚ) + 1) =
      ∑ r ∈ Finset.Icc 1 (k / 2),
        (bernoulli (2 * r) / ((2 * r).factorial : ℚ)) * (k.descFactorial (2 * r - 1) : ℚ) *
          (n : ℚ) ^ (k - (2 * r - 1)) := by
    have hterm : ∀ j ∈ Finset.Ico 2 (k + 1),
        bernoulli' j * ((k + 1).choose j : ℚ) * (n : ℚ) ^ (k + 1 - j) / ((k : ℚ) + 1) =
          (bernoulli j / (j.factorial : ℚ)) * (k.descFactorial (j - 1) : ℚ) *
            (n : ℚ) ^ (k - (j - 1)) := by
      intro j hj
      have hj2 : 2 ≤ j := (Finset.mem_Ico.mp hj).1
      have hj1 : 1 ≤ j := by omega
      have hch := choose_succ_div_add_one_eq_descFactorial_div_factorial k j hj1
      rw [← bernoulli_eq_bernoulli'_of_ne_one (by omega : j ≠ 1),
        show k + 1 - j = k - (j - 1) by omega]
      linear_combination (bernoulli j * (n : ℚ) ^ (k - (j - 1))) * hch
    rw [Finset.sum_congr rfl hterm]
    exact sum_Ico_two_even_eq_sum_Icc k
      (fun j ↦ (bernoulli j / (j.factorial : ℚ)) * (k.descFactorial (j - 1) : ℚ) *
        (n : ℚ) ^ (k - (j - 1)))
      (fun j hgt hodd ↦ by rw [bernoulli_eq_zero_of_odd hodd hgt, zero_div, zero_mul, zero_mul])
  rwa [h1, hrew, ← add_assoc] at hs

/-- Endpoint-centered rational Euler–Maclaurin / Faulhaber formula for `∑ i ∈ Finset.Ico 1 (n + 1),
(i : ℚ) ^ k` when `1 ≤ k`. -/
theorem sum_Ico_pow_eq_eulerMaclaurin (n : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    (∑ i ∈ Finset.Ico 1 (n + 1), (i : ℚ) ^ k) =
      ((n : ℚ) ^ (k + 1) - 1) / ((k : ℚ) + 1) + (1 + (n : ℚ) ^ k) / 2 +
        ∑ r ∈ Finset.Icc 1 (k / 2),
          (bernoulli (2 * r) / ((2 * r).factorial : ℚ)) * (k.descFactorial (2 * r - 1) : ℚ) *
            ((n : ℚ) ^ (k - (2 * r - 1)) - 1) := by
  have hs := sum_Ico_pow_eq_bernoulli_eulerMaclaurin n hk
  have hbal := PaperLib.Bernoulli.sum_descFactorial_mul_bernoulli_div_factorial hk
  have hsum_sub : ∑ r ∈ Finset.Icc 1 (k / 2),
        (bernoulli (2 * r) / ((2 * r).factorial : ℚ)) * (k.descFactorial (2 * r - 1) : ℚ) *
          ((n : ℚ) ^ (k - (2 * r - 1)) - 1) =
      (∑ r ∈ Finset.Icc 1 (k / 2),
        (bernoulli (2 * r) / ((2 * r).factorial : ℚ)) * (k.descFactorial (2 * r - 1) : ℚ) *
          (n : ℚ) ^ (k - (2 * r - 1))) -
      ∑ r ∈ Finset.Icc 1 (k / 2),
        (bernoulli (2 * r) / ((2 * r).factorial : ℚ)) * (k.descFactorial (2 * r - 1) : ℚ) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ by ring
  rw [hs, hsum_sub]
  linear_combination -hbal

/-- Endpoint-centered real integral Euler–Maclaurin formula for `∑ i ∈ Finset.Ico 1 (n + 1),
(i : ℝ) ^ k` when `1 ≤ k`. -/
theorem sum_Ico_pow_eq_integral_eulerMaclaurin (n : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    (∑ i ∈ Finset.Ico 1 (n + 1), (i : ℝ) ^ k) =
      (∫ x in (1 : ℝ)..(n : ℝ), x ^ k) + (1 + (n : ℝ) ^ k) / 2 +
        ∑ r ∈ Finset.Icc 1 (k / 2),
          ((bernoulli (2 * r) : ℝ) / ((2 * r).factorial : ℝ)) *
            (k.descFactorial (2 * r - 1) : ℝ) * ((n : ℝ) ^ (k - (2 * r - 1)) - 1) := by
  have hq := congrArg (Rat.cast : ℚ → ℝ) (sum_Ico_pow_eq_eulerMaclaurin n hk)
  push_cast at hq
  rw [_root_.integral_pow, one_pow]
  exact hq

/-! ### 3. LCM Denominator Clearing and Integer Faulhaber Coefficients -/

/-- The natural-number LCM denominator
$$D_k = \mathrm{lcm}\!\left(k + 1,\; 2,\;
\mathrm{lcm}_{1 \le r \le \lfloor k/2 \rfloor} (2r)!\right)$$
clearing all denominators in `PaperLib.Polynomial.faulhaberIntPoly k`. -/
@[expose]
def faulhaberLcmDenominator (k : ℕ) : ℕ :=
  _root_.Nat.lcm (_root_.Nat.lcm (k + 1) 2) ((Finset.Icc 1 (k / 2)).lcm fun r ↦ (2 * r).factorial)

/-- Definitional unfolding of `PaperLib.Nat.faulhaberLcmDenominator`. -/
lemma faulhaberLcmDenominator_def (k : ℕ) :
    faulhaberLcmDenominator k =
      _root_.Nat.lcm (_root_.Nat.lcm (k + 1) 2)
        ((Finset.Icc 1 (k / 2)).lcm fun r ↦ (2 * r).factorial) :=
  rfl

/-- Simplification of `PaperLib.Nat.faulhaberLcmDenominator`: the `Finset.lcm` of even factorials
collapses to `(2 * (k / 2)).factorial`. -/
theorem faulhaberLcmDenominator_eq_lcm_factorial (k : ℕ) :
    faulhaberLcmDenominator k =
      _root_.Nat.lcm (_root_.Nat.lcm (k + 1) 2) (2 * (k / 2)).factorial := by
  rw [faulhaberLcmDenominator_def]
  congr 1
  by_cases hk : k / 2 = 0
  · rw [hk, mul_zero, _root_.Nat.factorial_zero,
      Finset.Icc_eq_empty (by decide : ¬ (1 : ℕ) ≤ 0), Finset.lcm_empty]
  · apply _root_.Nat.dvd_antisymm
    · exact Finset.lcm_dvd fun r hr ↦
        _root_.Nat.factorial_dvd_factorial (by have := (Finset.mem_Icc.mp hr).2; omega)
    · exact Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)

/-- Positivity `0 < PaperLib.Nat.faulhaberLcmDenominator k` for every `k : ℕ`. -/
theorem faulhaberLcmDenominator_pos (k : ℕ) : 0 < faulhaberLcmDenominator k := by
  rw [faulhaberLcmDenominator_def]
  have h1 : _root_.Nat.lcm (k + 1) 2 ≠ 0 := _root_.Nat.lcm_ne_zero (by omega) (by decide)
  have h2 : ((Finset.Icc 1 (k / 2)).lcm fun r ↦ (2 * r).factorial) ≠ 0 :=
    Finset.lcm_ne_zero_iff.mpr fun r _ ↦ _root_.Nat.factorial_ne_zero (2 * r)
  exact _root_.Nat.pos_of_ne_zero (_root_.Nat.lcm_ne_zero h1 h2)

/-- Divisibility `k + 1 ∣ PaperLib.Nat.faulhaberLcmDenominator k`. -/
theorem add_one_dvd_faulhaberLcmDenominator (k : ℕ) : k + 1 ∣ faulhaberLcmDenominator k :=
  (_root_.Nat.dvd_lcm_left (k + 1) 2).trans (_root_.Nat.dvd_lcm_left _ _)

/-- Divisibility `2 ∣ PaperLib.Nat.faulhaberLcmDenominator k`. -/
theorem two_dvd_faulhaberLcmDenominator (k : ℕ) : 2 ∣ faulhaberLcmDenominator k :=
  (_root_.Nat.dvd_lcm_right (k + 1) 2).trans (_root_.Nat.dvd_lcm_left _ _)

/-- For `1 ≤ r ≤ k / 2`, `(2 * r).factorial ∣ PaperLib.Nat.faulhaberLcmDenominator k`. -/
theorem factorial_two_mul_dvd_faulhaberLcmDenominator {k r : ℕ} (hr1 : 1 ≤ r) (hrk : r ≤ k / 2) :
    (2 * r).factorial ∣ faulhaberLcmDenominator k :=
  (Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨hr1, hrk⟩)).trans (_root_.Nat.dvd_lcm_right _ _)

end PaperLib.Nat

namespace PaperLib.Bernoulli

private lemma prime_dvd_lcm_mul_descFactorial {k r p : ℕ} (hk : 1 ≤ k) (hr1 : 1 ≤ r)
    (hrk : r ≤ k / 2) (hp : p.Prime) (hp_dvd : p ∣ (bernoulli (2 * r)).den) :
    p ∣ (PaperLib.Nat.faulhaberLcmDenominator k / (2 * r).factorial) *
      k.descFactorial (2 * r - 1) := by
  set D := PaperLib.Nat.faulhaberLcmDenominator k
  have hfac_dvd : (2 * r).factorial ∣ D :=
    PaperLib.Nat.factorial_two_mul_dvd_faulhaberLcmDenominator hr1 hrk
  have hfac_pos : 0 < (2 * r).factorial := _root_.Nat.factorial_pos (2 * r)
  have hpk : p - 1 ∣ 2 * r :=
    (_root_.Bernoulli.prime_dvd_den_bernoulli_two_mul_iff hp hr1).mp hp_dvd
  have hple : p ≤ 2 * r + 1 := by
    have := _root_.Nat.le_of_dvd (by omega) hpk
    omega
  have hsplit : p ≤ 2 * r - 1 ∨ p = 2 * r ∨ p = 2 * r + 1 := by omega
  rcases hsplit with hp_le | hp_eq | hp_succ
  · have hpfac : p ∣ (2 * r - 1).factorial := hp.dvd_factorial.mpr hp_le
    have hpdesc : p ∣ k.descFactorial (2 * r - 1) := by
      rw [_root_.Nat.descFactorial_eq_factorial_mul_choose]
      exact dvd_mul_of_dvd_left hpfac _
    exact dvd_mul_of_dvd_right hpdesc _
  · have h2p : 2 ∣ p := ⟨r, by omega⟩
    have hp2 : p = 2 := (((_root_.Nat.dvd_prime hp).mp h2p).resolve_left (by decide)).symm
    have hr_eq : r = 1 := by omega
    subst hp2 hr_eq
    have hk2 : 2 ≤ k := by omega
    rcases (by omega : k = 2 ∨ k = 3 ∨ 4 ≤ k) with rfl | rfl | hk4
    · exact dvd_mul_of_dvd_right (by decide : 2 ∣ (2 : ℕ).descFactorial 1) _
    · have h4D : 2 * (2 * 1).factorial ∣ D := by
        simpa [_root_.Nat.factorial] using PaperLib.Nat.add_one_dvd_faulhaberLcmDenominator 3
      have h2q : 2 ∣ D / (2 * 1).factorial :=
        (_root_.Nat.dvd_div_iff_mul_dvd hfac_dvd).mpr (by simpa [mul_comm] using h4D)
      exact dvd_mul_of_dvd_left h2q _
    · have h4facD : (2 * 2).factorial ∣ D :=
        PaperLib.Nat.factorial_two_mul_dvd_faulhaberLcmDenominator (by decide) (by omega)
      have h4D : 2 * (2 * 1).factorial ∣ D :=
        dvd_trans (by decide : 2 * (2 * 1).factorial ∣ (2 * 2).factorial) h4facD
      have h2q : 2 ∣ D / (2 * 1).factorial :=
        (_root_.Nat.dvd_div_iff_mul_dvd hfac_dvd).mpr (by simpa [mul_comm] using h4D)
      exact dvd_mul_of_dvd_left h2q _
  · have h2rk : 2 * r ≤ k := by omega
    rcases (by omega : k = 2 * r ∨ k = 2 * r + 1 ∨ 2 * r + 2 ≤ k) with hkeq | hksucc | hkge
    · have hpD : p ∣ D := by
        rw [hp_succ, ← hkeq]
        exact PaperLib.Nat.add_one_dvd_faulhaberLcmDenominator k
      have hmul : p ∣ D / (2 * r).factorial * (2 * r).factorial := by
        rwa [_root_.Nat.div_mul_cancel hfac_dvd]
      have hnd_fac : ¬ p ∣ (2 * r).factorial := by
        rw [hp.dvd_factorial]
        omega
      exact dvd_mul_of_dvd_left ((hp.dvd_mul.mp hmul).resolve_right hnd_fac) _
    · have hpk_eq : p = k := by omega
      have hpdesc : p ∣ k.descFactorial (2 * r - 1) := by
        rw [hpk_eq]
        have hk_sub : (k - 1) + 1 = k := _root_.Nat.sub_add_cancel hk
        obtain ⟨b, hb⟩ : ∃ b, 2 * r - 1 = b + 1 := ⟨2 * r - 2, by omega⟩
        rw [← hk_sub, hb, _root_.Nat.succ_descFactorial_succ]
        exact dvd_mul_right _ _
      exact dvd_mul_of_dvd_right hpdesc _
    · have hnext : (2 * (r + 1)).factorial ∣ D :=
        PaperLib.Nat.factorial_two_mul_dvd_faulhaberLcmDenominator (by omega) (by omega)
      have hmul_fac : (2 * r).factorial * p ∣ (2 * (r + 1)).factorial := by
        rw [show 2 * (r + 1) = (2 * r + 1) + 1 by omega, _root_.Nat.factorial_succ,
          _root_.Nat.factorial_succ, ← hp_succ]
        exact ⟨p + 1, by ring⟩
      have h2q : p ∣ D / (2 * r).factorial :=
        (_root_.Nat.dvd_div_iff_mul_dvd hfac_dvd).mpr (hmul_fac.trans hnext)
      exact dvd_mul_of_dvd_left h2q _

/-- Denominator clearing for `PaperLib.Nat.faulhaberLcmDenominator k`: for `1 ≤ k` and
`1 ≤ r ≤ k / 2`, multiplying `(bernoulli (2 * r) / (2 * r)!) * k.descFactorial (2 * r - 1)` by
`PaperLib.Nat.faulhaberLcmDenominator k` yields an integer. -/
theorem faulhaberLcmDenominator_mul_bernoulli_descFactorial_isInt {k r : ℕ} (hk : 1 ≤ k)
    (hr1 : 1 ≤ r) (hrk : r ≤ k / 2) :
    ∃ z : ℤ, (z : ℚ) =
      (PaperLib.Nat.faulhaberLcmDenominator k : ℚ) * (bernoulli (2 * r) / ((2 * r).factorial : ℚ)) *
        (k.descFactorial (2 * r - 1) : ℚ) := by
  set D := PaperLib.Nat.faulhaberLcmDenominator k
  have hfac_dvd : (2 * r).factorial ∣ D :=
    PaperLib.Nat.factorial_two_mul_dvd_faulhaberLcmDenominator hr1 hrk
  let N : ℕ := (D / (2 * r).factorial) * k.descFactorial (2 * r - 1)
  have hq_pos : 0 < D / (2 * r).factorial := _root_.Nat.pos_of_ne_zero fun h0 ↦ by
    have hmul := _root_.Nat.div_mul_cancel hfac_dvd
    rw [h0, zero_mul] at hmul
    exact (PaperLib.Nat.faulhaberLcmDenominator_pos k).ne' hmul.symm
  have hdesc_pos : 0 < k.descFactorial (2 * r - 1) := _root_.Nat.descFactorial_pos.mpr (by omega)
  have hN_ne : N ≠ 0 := (_root_.Nat.mul_pos hq_pos hdesc_pos).ne'
  have hden_dvd : (bernoulli (2 * r)).den ∣ N := by
    rw [← _root_.Nat.factorization_prime_le_iff_dvd (bernoulli (2 * r)).den_nz hN_ne]
    intro p hp
    by_cases hp_dvd : p ∣ (bernoulli (2 * r)).den
    · have hnsq : ¬ p ^ 2 ∣ (bernoulli (2 * r)).den := by
        simpa [pow_two] using
          (_root_.Nat.squarefree_iff_prime_squarefree.mp
            (_root_.Bernoulli.squarefree_den_bernoulli_two_mul r)) p hp
      have hle1 : ((bernoulli (2 * r)).den).factorization p ≤ 1 := by
        by_contra hgt
        exact hnsq ((hp.pow_dvd_iff_le_factorization (bernoulli (2 * r)).den_nz).mpr (by omega))
      have hpN : p ∣ N := prime_dvd_lcm_mul_descFactorial hk hr1 hrk hp hp_dvd
      have hge1 : 1 ≤ N.factorization p := (hp.dvd_iff_one_le_factorization hN_ne).mp hpN
      exact hle1.trans hge1
    · rw [_root_.Nat.factorization_eq_zero_of_not_dvd hp_dvd]
      exact _root_.Nat.zero_le _
  rcases hden_dvd with ⟨t, ht⟩
  refine ⟨(bernoulli (2 * r)).num * (t : ℤ), ?_⟩
  have hD_eq : (D : ℚ) / ((2 * r).factorial : ℚ) = ((D / (2 * r).factorial : ℕ) : ℚ) := by
    rw [_root_.Nat.cast_div hfac_dvd (_root_.Nat.cast_ne_zero.mpr (_root_.Nat.factorial_ne_zero _))]
  have hN_eq : (N : ℚ) = ((bernoulli (2 * r)).den : ℚ) * (t : ℚ) := by exact_mod_cast ht
  have hden_ne : ((bernoulli (2 * r)).den : ℚ) ≠ 0 :=
    _root_.Nat.cast_ne_zero.mpr (bernoulli (2 * r)).den_nz
  calc (((bernoulli (2 * r)).num * (t : ℤ) : ℤ) : ℚ)
      = ((bernoulli (2 * r)).num : ℚ) * (t : ℚ) := by push_cast; ring
    _ = (((bernoulli (2 * r)).num : ℚ) / ((bernoulli (2 * r)).den : ℚ)) *
          (((bernoulli (2 * r)).den : ℚ) * (t : ℚ)) := by
        rw [← mul_assoc, div_mul_cancel₀ _ hden_ne]
    _ = bernoulli (2 * r) * (N : ℚ) := by rw [Rat.num_div_den, ← hN_eq]
    _ = (D : ℚ) * (bernoulli (2 * r) / ((2 * r).factorial : ℚ)) *
          (k.descFactorial (2 * r - 1) : ℚ) := by
        simp only [N, _root_.Nat.cast_mul, ← hD_eq]
        ring

/-- Integer coefficient of `(X - 1) ^ (k - (2 * r - 1))` in
`PaperLib.Polynomial.faulhaberIntPoly k`, defined as `0` outside `1 ≤ k ∧ 1 ≤ r ∧ r ≤ k / 2`. -/
@[expose]
def faulhaberTermCoeff (k r : ℕ) : ℤ :=
  if 1 ≤ k ∧ 1 ≤ r ∧ r ≤ k / 2 then
    ((PaperLib.Nat.faulhaberLcmDenominator k : ℚ) * (bernoulli (2 * r) / ((2 * r).factorial : ℚ)) *
      (k.descFactorial (2 * r - 1) : ℚ)).num
  else 0

/-- Definitional unfolding of `PaperLib.Bernoulli.faulhaberTermCoeff`. -/
lemma faulhaberTermCoeff_def (k r : ℕ) :
    faulhaberTermCoeff k r =
      if 1 ≤ k ∧ 1 ≤ r ∧ r ≤ k / 2 then
        ((PaperLib.Nat.faulhaberLcmDenominator k : ℚ) *
          (bernoulli (2 * r) / ((2 * r).factorial : ℚ)) *
          (k.descFactorial (2 * r - 1) : ℚ)).num
      else 0 :=
  rfl

/-- Exact rational characterization of `PaperLib.Bernoulli.faulhaberTermCoeff k r` for `1 ≤ k` and
`1 ≤ r ≤ k / 2`. -/
theorem faulhaberTermCoeff_spec {k r : ℕ} (hk : 1 ≤ k) (hr1 : 1 ≤ r) (hrk : r ≤ k / 2) :
    (faulhaberTermCoeff k r : ℚ) =
      (PaperLib.Nat.faulhaberLcmDenominator k : ℚ) * (bernoulli (2 * r) / ((2 * r).factorial : ℚ)) *
        (k.descFactorial (2 * r - 1) : ℚ) := by
  rw [faulhaberTermCoeff_def]
  split_ifs with h
  · obtain ⟨z, hz⟩ := faulhaberLcmDenominator_mul_bernoulli_descFactorial_isInt hk hr1 hrk
    rw [← hz, Rat.num_intCast]
  · exact False.elim (h ⟨hk, hr1, hrk⟩)

/-- Outside `1 ≤ k ∧ 1 ≤ r ∧ r ≤ k / 2`, `PaperLib.Bernoulli.faulhaberTermCoeff k r = 0`. -/
theorem faulhaberTermCoeff_of_not {k r : ℕ} (h : ¬ (1 ≤ k ∧ 1 ≤ r ∧ r ≤ k / 2)) :
    faulhaberTermCoeff k r = 0 := by
  rw [faulhaberTermCoeff_def]
  split_ifs
  rfl

end PaperLib.Bernoulli

/-! ### 4. Integer-Coefficient Faulhaber Polynomial in `X - 1` -/

namespace PaperLib.Polynomial

open _root_.Polynomial

/-- The integer-coefficient Faulhaber polynomial
$$\widetilde{S}_k(X) = \frac{D_k}{k + 1} (X - 1)^{k + 1} + \frac{D_k}{2} (X - 1)^k +
\sum_{r = 1}^{\lfloor k/2 \rfloor} c_{k, r}\, (X - 1)^{k - (2r - 1)} \in \mathbb{Z}[X],$$
whose evaluation at any integer $m \ge 1$ equals $D_k \sum_{i = 1}^{m - 1} i^k$. -/
@[expose]
noncomputable def faulhaberIntPoly (k : ℕ) : ℤ[X] :=
  C ((PaperLib.Nat.faulhaberLcmDenominator k / (k + 1) : ℕ) : ℤ) * (X - 1) ^ (k + 1) +
    C ((PaperLib.Nat.faulhaberLcmDenominator k / 2 : ℕ) : ℤ) * (X - 1) ^ k +
    ∑ r ∈ Finset.Icc 1 (k / 2),
      C (PaperLib.Bernoulli.faulhaberTermCoeff k r) * (X - 1) ^ (k - (2 * r - 1))

/-- Definitional unfolding of `PaperLib.Polynomial.faulhaberIntPoly`. -/
lemma faulhaberIntPoly_def (k : ℕ) :
    faulhaberIntPoly k =
      C ((PaperLib.Nat.faulhaberLcmDenominator k / (k + 1) : ℕ) : ℤ) * (X - 1) ^ (k + 1) +
        C ((PaperLib.Nat.faulhaberLcmDenominator k / 2 : ℕ) : ℤ) * (X - 1) ^ k +
        ∑ r ∈ Finset.Icc 1 (k / 2),
          C (PaperLib.Bernoulli.faulhaberTermCoeff k r) * (X - 1) ^ (k - (2 * r - 1)) :=
  rfl

/-- Rational evaluation of `PaperLib.Polynomial.faulhaberIntPoly k` at any natural number `m ≥ 1`
recovers `PaperLib.Nat.faulhaberLcmDenominator k * ∑ i ∈ Finset.Ico 1 m, i ^ k` (for `1 ≤ k`). -/
theorem aeval_natCast_faulhaberIntPoly {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) :
    aeval (m : ℚ) (faulhaberIntPoly k) =
      (PaperLib.Nat.faulhaberLcmDenominator k : ℚ) * ∑ i ∈ Finset.Ico 1 m, (i : ℚ) ^ k := by
  set D := PaperLib.Nat.faulhaberLcmDenominator k
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  have hx1 : aeval ((n + 1 : ℕ) : ℚ) (X - 1 : ℤ[X]) = (n : ℚ) := by
    simp only [map_sub, aeval_X, map_one, _root_.Nat.cast_add, _root_.Nat.cast_one]
    ring
  have hdiv1 : ((D / (k + 1) : ℕ) : ℚ) = (D : ℚ) / ((k : ℚ) + 1) := by
    rw [_root_.Nat.cast_div (PaperLib.Nat.add_one_dvd_faulhaberLcmDenominator k) (by positivity)]
    push_cast; rfl
  have hdiv2 : ((D / 2 : ℕ) : ℚ) = (D : ℚ) / 2 := by
    rw [_root_.Nat.cast_div (PaperLib.Nat.two_dvd_faulhaberLcmDenominator k) (by norm_num)]
    push_cast; rfl
  have hsum_coeff :
      (∑ r ∈ Finset.Icc 1 (k / 2),
        (PaperLib.Bernoulli.faulhaberTermCoeff k r : ℚ) * (n : ℚ) ^ (k - (2 * r - 1))) =
      (D : ℚ) * ∑ r ∈ Finset.Icc 1 (k / 2),
        (_root_.bernoulli (2 * r) / ((2 * r).factorial : ℚ)) *
          (k.descFactorial (2 * r - 1) : ℚ) * (n : ℚ) ^ (k - (2 * r - 1)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    obtain ⟨hr1, hrk⟩ := Finset.mem_Icc.mp hr
    rw [PaperLib.Bernoulli.faulhaberTermCoeff_spec hk hr1 hrk]
    ring
  have heval : aeval ((n + 1 : ℕ) : ℚ) (faulhaberIntPoly k) =
      (D : ℚ) * ((n : ℚ) ^ (k + 1) / ((k : ℚ) + 1) + (n : ℚ) ^ k / 2 +
        ∑ r ∈ Finset.Icc 1 (k / 2),
          (_root_.bernoulli (2 * r) / ((2 * r).factorial : ℚ)) *
            (k.descFactorial (2 * r - 1) : ℚ) * (n : ℚ) ^ (k - (2 * r - 1))) := by
    rw [faulhaberIntPoly_def]
    simp only [map_add, map_mul, map_pow, map_sum, eq_intCast, map_natCast, map_intCast, hx1]
    rw [hdiv1, hdiv2, hsum_coeff]
    ring
  rw [heval, PaperLib.Nat.sum_Ico_pow_eq_bernoulli_eulerMaclaurin n hk]

private lemma faulhaberIntPoly_tail_natDegree_lt {k : ℕ} (hk : 1 ≤ k) :
    (C ((PaperLib.Nat.faulhaberLcmDenominator k / 2 : ℕ) : ℤ) * (X - 1) ^ k +
      ∑ r ∈ Finset.Icc 1 (k / 2),
        C (PaperLib.Bernoulli.faulhaberTermCoeff k r) * (X - 1) ^ (k - (2 * r - 1))).natDegree <
      (C ((PaperLib.Nat.faulhaberLcmDenominator k / (k + 1) : ℕ) : ℤ) *
        (X - 1) ^ (k + 1)).natDegree := by
  set D := PaperLib.Nat.faulhaberLcmDenominator k
  have hk1_pos : 0 < k + 1 :=
    _root_.Nat.lt_of_lt_of_le (by decide : 0 < 2) (_root_.Nat.succ_le_succ hk)
  have ha_pos : 0 < D / (k + 1) :=
    _root_.Nat.div_pos (_root_.Nat.le_of_dvd (PaperLib.Nat.faulhaberLcmDenominator_pos k)
      (PaperLib.Nat.add_one_dvd_faulhaberLcmDenominator k)) hk1_pos
  have ha : ((D / (k + 1) : ℕ) : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr ha_pos.ne'
  have hX1 : (X - 1 : ℤ[X]).Monic := monic_X_sub_C (1 : ℤ)
  have hdeg_pow : ((X - 1 : ℤ[X]) ^ (k + 1)).natDegree = k + 1 := by
    rw [hX1.natDegree_pow (k + 1), show (1 : ℤ[X]) = C 1 from rfl, natDegree_X_sub_C, mul_one]
  have hdeg_lead : (C ((D / (k + 1) : ℕ) : ℤ) * (X - 1) ^ (k + 1)).natDegree = k + 1 := by
    rw [natDegree_C_mul ha, hdeg_pow]
  have hdeg_pow_le : ∀ d : ℕ, ((X - 1 : ℤ[X]) ^ d).natDegree ≤ d := fun d ↦ by
    calc ((X - 1 : ℤ[X]) ^ d).natDegree ≤ d * (X - 1 : ℤ[X]).natDegree := natDegree_pow_le
      _ ≤ d * 1 :=
        _root_.Nat.mul_le_mul_left d
          (by rw [show (1 : ℤ[X]) = C 1 from rfl, natDegree_X_sub_C])
      _ = d := mul_one d
  have hdeg_mid : (C ((D / 2 : ℕ) : ℤ) * (X - 1) ^ k).natDegree ≤ k :=
    (natDegree_C_mul_le _ _).trans (hdeg_pow_le k)
  have hdeg_sum : (∑ r ∈ Finset.Icc 1 (k / 2),
      C (PaperLib.Bernoulli.faulhaberTermCoeff k r) * (X - 1) ^ (k - (2 * r - 1))).natDegree ≤
      k := by
    refine natDegree_sum_le_of_forall_le _ _ fun r _ ↦ ?_
    exact ((natDegree_C_mul_le _ _).trans (hdeg_pow_le _)).trans (_root_.Nat.sub_le k _)
  rw [hdeg_lead]
  exact lt_of_le_of_lt (natDegree_add_le _ _) (_root_.Nat.lt_succ_of_le (max_le hdeg_mid hdeg_sum))

/-- Degree of `PaperLib.Polynomial.faulhaberIntPoly k` for `1 ≤ k`: `natDegree = k + 1`. -/
theorem natDegree_faulhaberIntPoly {k : ℕ} (hk : 1 ≤ k) :
    (faulhaberIntPoly k).natDegree = k + 1 := by
  have hk1_pos : 0 < k + 1 :=
    _root_.Nat.lt_of_lt_of_le (by decide : 0 < 2) (_root_.Nat.succ_le_succ hk)
  have ha_pos : 0 < PaperLib.Nat.faulhaberLcmDenominator k / (k + 1) :=
    _root_.Nat.div_pos (_root_.Nat.le_of_dvd (PaperLib.Nat.faulhaberLcmDenominator_pos k)
      (PaperLib.Nat.add_one_dvd_faulhaberLcmDenominator k)) hk1_pos
  have ha : ((PaperLib.Nat.faulhaberLcmDenominator k / (k + 1) : ℕ) : ℤ) ≠ 0 :=
    Int.natCast_ne_zero.mpr ha_pos.ne'
  have hX1 : (X - 1 : ℤ[X]).Monic := monic_X_sub_C (1 : ℤ)
  have hdeg_lead :
      (C ((PaperLib.Nat.faulhaberLcmDenominator k / (k + 1) : ℕ) : ℤ) *
        (X - 1) ^ (k + 1)).natDegree = k + 1 := by
    rw [natDegree_C_mul ha, hX1.natDegree_pow (k + 1), show (1 : ℤ[X]) = C 1 from rfl,
      natDegree_X_sub_C, mul_one]
  rw [faulhaberIntPoly_def, add_assoc]
  exact (natDegree_add_eq_left_of_natDegree_lt
    (faulhaberIntPoly_tail_natDegree_lt hk)).trans hdeg_lead

/-- Leading coefficient of `PaperLib.Polynomial.faulhaberIntPoly k` for `1 ≤ k`:
`leadingCoeff = (PaperLib.Nat.faulhaberLcmDenominator k / (k + 1) : ℤ)`. -/
theorem leadingCoeff_faulhaberIntPoly {k : ℕ} (hk : 1 ≤ k) :
    (faulhaberIntPoly k).leadingCoeff =
      ((PaperLib.Nat.faulhaberLcmDenominator k / (k + 1) : ℕ) : ℤ) := by
  have hmonic : ((X - 1 : ℤ[X]) ^ (k + 1)).Monic := (monic_X_sub_C (1 : ℤ)).pow (k + 1)
  have hdeg_tail := degree_lt_degree (faulhaberIntPoly_tail_natDegree_lt hk)
  rw [faulhaberIntPoly_def, add_assoc, leadingCoeff_add_of_degree_lt' hdeg_tail,
    leadingCoeff_mul_monic hmonic, leadingCoeff_C]

/-- Vanishing constant term `(faulhaberIntPoly k).coeff 0 = 0` for `1 ≤ k`. -/
theorem coeff_zero_faulhaberIntPoly {k : ℕ} (hk : 1 ≤ k) :
    (faulhaberIntPoly k).coeff 0 = 0 := by
  rw [coeff_zero_eq_eval_zero, ← Int.cast_inj (α := ℚ), Int.cast_zero, faulhaberIntPoly_def]
  set D := PaperLib.Nat.faulhaberLcmDenominator k
  simp only [eval_add, eval_mul, eval_C, eval_pow, eval_sub, eval_X, eval_one, eval_finsetSum,
    zero_sub, Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_sum,
    Int.cast_natCast]
  have hdiv1 : ((D / (k + 1) : ℕ) : ℚ) = (D : ℚ) / ((k : ℚ) + 1) := by
    rw [_root_.Nat.cast_div (PaperLib.Nat.add_one_dvd_faulhaberLcmDenominator k) (by positivity)]
    push_cast; rfl
  have hdiv2 : ((D / 2 : ℕ) : ℚ) = (D : ℚ) / 2 := by
    rw [_root_.Nat.cast_div (PaperLib.Nat.two_dvd_faulhaberLcmDenominator k) (by norm_num)]
    push_cast; rfl
  have hsum_coeff :
      (∑ r ∈ Finset.Icc 1 (k / 2),
        (PaperLib.Bernoulli.faulhaberTermCoeff k r : ℚ) * (-1 : ℚ) ^ (k - (2 * r - 1))) =
      (-1 : ℚ) ^ k * (D : ℚ) * (-∑ r ∈ Finset.Icc 1 (k / 2),
        (_root_.bernoulli (2 * r) / ((2 * r).factorial : ℚ)) *
          (k.descFactorial (2 * r - 1) : ℚ)) := by
    rw [mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    obtain ⟨hr1, hrk⟩ := Finset.mem_Icc.mp hr
    have h2rk : 2 * r - 1 ≤ k := by omega
    have hodd : Odd (2 * r - 1) := ⟨r - 1, by omega⟩
    have hpow_neg : (-1 : ℚ) ^ (k - (2 * r - 1)) = -((-1 : ℚ) ^ k) := by
      have hmul : (-1 : ℚ) ^ (k - (2 * r - 1)) * (-1 : ℚ) ^ (2 * r - 1) = (-1 : ℚ) ^ k := by
        rw [← pow_add, _root_.Nat.sub_add_cancel h2rk]
      rw [hodd.neg_one_pow] at hmul
      linarith
    rw [PaperLib.Bernoulli.faulhaberTermCoeff_spec hk hr1 hrk, hpow_neg]
    ring
  rw [hdiv1, hdiv2, hsum_coeff, pow_succ]
  have hbal := PaperLib.Bernoulli.sum_descFactorial_mul_bernoulli_div_factorial hk
  linear_combination ((-1 : ℚ) ^ k * (D : ℚ)) * hbal

end PaperLib.Polynomial
