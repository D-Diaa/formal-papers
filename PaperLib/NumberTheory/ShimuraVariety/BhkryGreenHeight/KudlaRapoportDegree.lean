/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ShimuraVariety.BhkryGreenHeight.ArchimedeanGreenDecay
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.NumberTheory.Divisors

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Data.Nat.Factorization.Divisors
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Local Kudla–Rapoport Multiplicities and Arithmetic Degree Decomposition

This module develops the local special-cycle intersection multiplicities and global arithmetic
degree decomposition in the Kudla–Rapoport and Bruinier–Howard–Kudla–Rapoport–Yang (BHKRY) theory
of special divisors on unitary Shimura varieties, proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Local Kudla–Rapoport / Gross–Keating special-cycle multiplicities**: Defines the split-prime
   divisor multiplicity `krSplitMult k = k + 1`, its logarithmic derivative sum
   `krSplitLogDerivMult k = ∑_{j=0}^k j`, the alternating inert geometric sum
   `krInertAlternating p k = ∑_{j=0}^k (-1)^(k - j) p^j` (and higher-dimensional extension
   `krInertAlternatingDim n p k`), the inert-prime local multiplicity
   `krInertMult p k = ∑_{j=0}^k (k - j + 1) p^j` (and `krInertMultDim n p k`), the complementary
   weight `krInertWeightedMult p k = ∑_{j=0}^k (j + 1) p^j`, and the alternating weighted
   multiplicity `krInertAltMult p k`. Proves exact closed-form geometric identities and universal
   non-negativity for all `k : ℕ`.
2. **Exact matching with local Siegel–Eisenstein representation-density derivatives**: Constructs
   the local representation-density polynomials `localSplitDensityPoly`, `localSiegelDensityPoly`,
   and the `p`-adic `s`-parameterized density function `localSiegelDensityFn p k s`, proving that
   the algebraic derivative at `X = 1` recovers `krInertMult p k` and the analytic derivative at
   `s = 0` equals `-(log p * krInertMult p k)`.
3. **Global finite and arithmetic Kudla–Rapoport degree decomposition**: Defines
   `krFiniteDegree localMult m = ∑ p ∈ m.primeFactors, log p * localMult p (m.factorization p)`
   (with inert and split specializations `krInertFiniteDegree`, `krSplitFiniteDegree`) and
   `krArithDegree localMult archGreenCoeff m y`, proving exact coprime additivity, comparisons
   against `Real.log m` and `∑ d ∈ m.divisors, Real.log d`, exponential convergence
   `|krArithDegree m y - krFiniteDegree m| ≤ |c_m| * exp (-(4π m y)) / (4π m y)` as `y → ∞`,
   and closed `0`-binder evaluations at `m = 1, 2, 3, 5, 4, 9, 25, 6, 10, 15` demonstrating
   non-triviality of both finite and archimedean components.

## Main definitions

* `krSplitMult`, `krSplitLogDerivMult`, `krInertAlternating`, `krInertAlternatingDim`,
  `krInertMult`, `krInertMultDim`, `krInertWeightedMult`, `krInertAltMult`: local Kudla–Rapoport
  and Gross–Keating special-cycle intersection multiplicities.
* `localSplitDensityPoly`, `localSiegelDensityPoly`, `localSiegelDensityFn`: local
  Siegel–Eisenstein representation-density polynomials and `p`-adic analytic functions.
* `krFiniteDegree`, `krInertFiniteDegree`, `krSplitFiniteDegree`, `krArithDegree`: global finite
  and arithmetic Kudla–Rapoport degree decompositions.

## Main results

* `mul_krInertAlternating`, `krInertAlternating_nonneg`, `sub_one_sq_mul_krInertMult`,
  `sub_one_sq_mul_krInertWeightedMult`, `add_one_sq_mul_krInertAltMult`,
  `krInertAltMult_nonneg`: exact closed-form geometric identities and non-negativity.
* `eval_one_deriv_localSiegelDensityPoly`, `hasDerivAt_localSiegelDensityFn_zero`: exact matching
  with the `p`-adic derivative of local Siegel–Eisenstein representation densities.
* `krFiniteDegree_mul_coprime`, `krFiniteDegree_valuation_eq_log`, `two_mul_sum_divisors_log`,
  `sum_divisors_log_eq_krFiniteDegree`, `krSplitFiniteDegree_le_two_mul_sum_divisors_log`: coprime
  additivity and exact comparisons against `Real.log m` and divisor-log sums.
* `abs_krArithDegree_sub_krFiniteDegree_le`, `tendsto_krArithDegree`,
  `isBigO_krArithDegree_sub_krFiniteDegree`: two-sided archimedean remainder bounds and asymptotic
  convergence as `y → ∞`.
* `krInertFiniteDegree_one`, `krInertFiniteDegree_two`, `krInertFiniteDegree_three`,
  `krInertFiniteDegree_five`, `krInertFiniteDegree_four`, `krInertFiniteDegree_nine`,
  `krInertFiniteDegree_twentyFive`, `krInertFiniteDegree_six`, `krInertFiniteDegree_ten`,
  `krInertFiniteDegree_fifteen`, `krArithDegree_two_nontrivial`,
  `krArithDegree_three_nontrivial`: closed `0`-binder evaluations and non-triviality witnesses.

## References

* S. S. Kudla, *Central derivatives of Eisenstein series and height pairings*, Ann. of Math. (2)
  **146** (1997), no. 3, 545–646.
* S. S. Kudla and M. Rapoport, *Special cycles on unitary Shimura varieties I. Unramified local
  theory*, Invent. Math. **184** (2011), no. 3, 629–682.
* J. H. Bruinier, B. Howard, S. S. Kudla, M. Rapoport, and T. Yang, *Modularity of generating
  series of divisors on unitary Shimura varieties*, Astérisque **421** (2020), 7–125.

## Tags

Kudla-Rapoport, Gross-Keating, Siegel-Eisenstein, representation density, arithmetic degree,
Shimura variety
-/

public noncomputable section

open Asymptotics Finset Filter Polynomial
open scoped Topology

namespace PaperLib.NumberTheory.ShimuraVariety.BhkryGreenHeight

/-! ### 1. Local Kudla–Rapoport and Gross–Keating Special-Cycle Multiplicities -/

section LocalMultiplicities

/-- Local split-prime divisor multiplicity `d(p^k) = k + 1` at valuation `k`. -/
@[expose]
def krSplitMult (k : ℕ) : ℕ :=
  k + 1

/-- Split-prime logarithmic-derivative valuation sum `∑_{j=0}^k j = k(k + 1)/2`. -/
@[expose]
def krSplitLogDerivMult (k : ℕ) : ℕ :=
  ∑ j ∈ Finset.range (k + 1), j

/-- Exact closed form `2 * krSplitLogDerivMult k = k * (k + 1)`. -/
theorem two_mul_krSplitLogDerivMult (k : ℕ) :
    2 * krSplitLogDerivMult k = k * (k + 1) := by
  induction k with
  | zero => simp [krSplitLogDerivMult]
  | succ m ih =>
    rw [krSplitLogDerivMult, Finset.sum_range_succ, mul_add]
    change 2 * krSplitLogDerivMult m + 2 * (m + 1) = (m + 1) * (m + 1 + 1)
    rw [ih]
    ring

/-- Alternating local inert-prime geometric sum `∑_{j=0}^k (-1)^(k - j) p^j`. -/
@[expose]
def krInertAlternating (p k : ℕ) : ℤ :=
  ∑ j ∈ Finset.range (k + 1), (-1 : ℤ) ^ (k - j) * (p : ℤ) ^ j

/-- Base evaluation `krInertAlternating p 0 = 1`. -/
@[simp]
theorem krInertAlternating_zero (p : ℕ) : krInertAlternating p 0 = 1 := by
  simp [krInertAlternating]

/-- Exact one-step recurrence for `krInertAlternating`. -/
theorem krInertAlternating_succ (p k : ℕ) :
    krInertAlternating p (k + 1) = (p : ℤ) ^ (k + 1) - krInertAlternating p k := by
  unfold krInertAlternating
  rw [Finset.sum_range_succ]
  simp only [Nat.sub_self, pow_zero, one_mul]
  have hsum :
      ∑ j ∈ Finset.range (k + 1), (-1 : ℤ) ^ (k + 1 - j) * (p : ℤ) ^ j =
        -(∑ j ∈ Finset.range (k + 1), (-1 : ℤ) ^ (k - j) * (p : ℤ) ^ j) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [Nat.succ_sub hjk, pow_succ]
    ring
  rw [hsum]
  ring

/-- Exact closed-form geometric identity
`(p + 1) * krInertAlternating p k = p^(k + 1) + (-1)^k`. -/
theorem mul_krInertAlternating (p k : ℕ) :
    ((p : ℤ) + 1) * krInertAlternating p k = (p : ℤ) ^ (k + 1) + (-1 : ℤ) ^ k := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [krInertAlternating_succ]
    have hmul :
        ((p : ℤ) + 1) * ((p : ℤ) ^ (m + 1) - krInertAlternating p m) =
          ((p : ℤ) + 1) * (p : ℤ) ^ (m + 1) - ((p : ℤ) + 1) * krInertAlternating p m := by
      ring
    rw [hmul, ih, pow_succ (-1 : ℤ) m, pow_succ (p : ℤ) (m + 1)]
    ring

/-- Universal non-negativity of `krInertAlternating p k` for all `p ≥ 1` and `k : ℕ`. -/
theorem krInertAlternating_nonneg {p : ℕ} (hp : 1 ≤ p) (k : ℕ) :
    0 ≤ krInertAlternating p k := by
  have hmul := mul_krInertAlternating p k
  have hp1 : (0 : ℤ) < (p : ℤ) + 1 := by omega
  have hpow : (1 : ℤ) ≤ (p : ℤ) ^ (k + 1) := by
    have hpz : (1 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp
    exact one_le_pow₀ hpz
  have hsign : (-1 : ℤ) ≤ (-1 : ℤ) ^ k := by
    rcases Nat.even_or_odd k with ⟨r, rfl⟩ | ⟨r, rfl⟩
    · simp [← two_mul]
    · simp [pow_succ, pow_mul]
  have hprod : 0 ≤ ((p : ℤ) + 1) * krInertAlternating p k := by linarith
  exact nonneg_of_mul_nonneg_right hprod hp1

/-- Strict positivity of `krInertAlternating p k` for all `p ≥ 2` and `k : ℕ`. -/
theorem krInertAlternating_pos {p : ℕ} (hp : 2 ≤ p) (k : ℕ) :
    0 < krInertAlternating p k := by
  have hmul := mul_krInertAlternating p k
  have hp1 : (0 : ℤ) < (p : ℤ) + 1 := by omega
  have hpow : (2 : ℤ) ≤ (p : ℤ) ^ (k + 1) := by
    have hpz : (2 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp
    have h1 : (p : ℤ) ^ 1 ≤ (p : ℤ) ^ (k + 1) :=
      pow_le_pow_right₀ (by omega : (1 : ℤ) ≤ p) (Nat.succ_le_succ (Nat.zero_le k))
    linarith [pow_one (p : ℤ), hpz]
  have hsign : (-1 : ℤ) ≤ (-1 : ℤ) ^ k := by
    rcases Nat.even_or_odd k with ⟨r, rfl⟩ | ⟨r, rfl⟩
    · simp [← two_mul]
    · simp [pow_succ, pow_mul]
  have hprod : 0 < ((p : ℤ) + 1) * krInertAlternating p k := by linarith
  exact pos_of_mul_pos_right hprod hp1.le

/-- General-dimension alternating inert geometric sum
`∑_{j=0}^k (-1)^(k - j) (p^n)^j` (specializing to `krInertAlternating` at `n = 1`). -/
@[expose]
def krInertAlternatingDim (n p k : ℕ) : ℤ :=
  ∑ j ∈ Finset.range (k + 1), (-1 : ℤ) ^ (k - j) * ((p : ℤ) ^ n) ^ j

/-- Reduction `krInertAlternatingDim 1 p k = krInertAlternating p k`. -/
@[simp]
theorem krInertAlternatingDim_one (p k : ℕ) :
    krInertAlternatingDim 1 p k = krInertAlternating p k := by
  simp [krInertAlternatingDim, krInertAlternating]

/-- Exact closed-form geometric identity for `krInertAlternatingDim`. -/
theorem mul_krInertAlternatingDim (n p k : ℕ) :
    ((p : ℤ) ^ n + 1) * krInertAlternatingDim n p k =
      ((p : ℤ) ^ n) ^ (k + 1) + (-1 : ℤ) ^ k := by
  have heq : krInertAlternatingDim n p k = krInertAlternating (p ^ n) k := by
    simp [krInertAlternatingDim, krInertAlternating]
  rw [heq]
  simpa using mul_krInertAlternating (p ^ n) k

/-- Universal non-negativity of `krInertAlternatingDim n p k` for `1 ≤ p`. -/
theorem krInertAlternatingDim_nonneg {n p : ℕ} (hp : 1 ≤ p) (k : ℕ) :
    0 ≤ krInertAlternatingDim n p k := by
  have heq : krInertAlternatingDim n p k = krInertAlternating (p ^ n) k := by
    simp [krInertAlternatingDim, krInertAlternating]
  rw [heq]
  exact krInertAlternating_nonneg (Nat.one_le_pow n p hp) k

/-- Local inert-prime Kudla–Rapoport / Gross–Keating intersection multiplicity
`∑_{j=0}^k (k - j + 1) p^j` matching the `p`-adic derivative of the local Siegel–Eisenstein
representation density. -/
@[expose]
def krInertMult (p k : ℕ) : ℕ :=
  ∑ j ∈ Finset.range (k + 1), (k - j + 1) * p ^ j

/-- Base evaluation `krInertMult p 0 = 1`. -/
@[simp]
theorem krInertMult_zero (p : ℕ) : krInertMult p 0 = 1 := by
  simp [krInertMult]

/-- Evaluation at valuation `k = 1`: `krInertMult p 1 = p + 2`. -/
theorem krInertMult_one (p : ℕ) : krInertMult p 1 = p + 2 := by
  simp [krInertMult, Finset.sum_range_succ]
  ring

/-- Evaluation at valuation `k = 2`: `krInertMult p 2 = p^2 + 2 * p + 3`. -/
theorem krInertMult_two (p : ℕ) : krInertMult p 2 = p ^ 2 + 2 * p + 3 := by
  simp [krInertMult, Finset.sum_range_succ]
  ring

/-- Exact recurrence `krInertMult p (k + 1) = p * krInertMult p k + (k + 2)`. -/
theorem krInertMult_succ (p k : ℕ) :
    krInertMult p (k + 1) = p * krInertMult p k + (k + 2) := by
  unfold krInertMult
  rw [Finset.sum_range_succ', Finset.mul_sum]
  simp only [Nat.sub_zero, pow_zero, mul_one]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Nat.succ_sub_succ, pow_succ']
  ring

/-- The inert-prime multiplicity dominates the split-prime divisor count:
`krSplitMult k ≤ krInertMult p k`. -/
theorem krSplitMult_le_krInertMult (p k : ℕ) : krSplitMult k ≤ krInertMult p k := by
  unfold krSplitMult krInertMult
  have h0 : 0 ∈ Finset.range (k + 1) := Finset.mem_range.mpr (Nat.succ_pos k)
  have hle := Finset.single_le_sum (f := fun j ↦ (k - j + 1) * p ^ j) (fun _ _ ↦ Nat.zero_le _) h0
  simpa using hle

/-- Strict positivity `0 < krInertMult p k` for all `p, k : ℕ`. -/
theorem krInertMult_pos (p k : ℕ) : 0 < krInertMult p k :=
  lt_of_lt_of_le (Nat.succ_pos k) (krSplitMult_le_krInertMult p k)

/-- First-order closed-form identity for `krInertMult` against the geometric sum `∑_{j=0}^k p^j`. -/
theorem sub_one_mul_krInertMult (p k : ℕ) :
    ((p : ℤ) - 1) * (krInertMult p k : ℤ) =
      (p : ℤ) * (∑ j ∈ Finset.range (k + 1), (p : ℤ) ^ j) - ((k : ℤ) + 1) := by
  induction k with
  | zero =>
    simp [krInertMult]
  | succ m ih =>
    rw [krInertMult_succ, Finset.sum_range_succ]
    push_cast
    have hstep :
        ((p : ℤ) - 1) * ((p : ℤ) * (krInertMult p m : ℤ) + ((m : ℤ) + 2)) =
          (p : ℤ) * (((p : ℤ) - 1) * (krInertMult p m : ℤ)) +
            ((p : ℤ) - 1) * ((m : ℤ) + 2) := by
      ring
    rw [hstep, ih]
    have htel :
        ((p : ℤ) - 1) * (∑ j ∈ Finset.range (m + 1), (p : ℤ) ^ j) =
          (p : ℤ) ^ (m + 1) - 1 := by
      simpa [mul_comm] using geom_sum_mul (p : ℤ) (m + 1)
    nlinarith [htel]

/-- Second-order closed-form geometric identity:
`(p - 1)^2 * krInertMult p k = p^(k + 2) - (k + 2) * p + (k + 1)`. -/
theorem sub_one_sq_mul_krInertMult (p k : ℕ) :
    ((p : ℤ) - 1) ^ 2 * (krInertMult p k : ℤ) =
      (p : ℤ) ^ (k + 2) - ((k : ℤ) + 2) * (p : ℤ) + ((k : ℤ) + 1) := by
  have h1 := sub_one_mul_krInertMult p k
  have htel :
      ((p : ℤ) - 1) * (∑ j ∈ Finset.range (k + 1), (p : ℤ) ^ j) =
        (p : ℤ) ^ (k + 1) - 1 := by
    simpa [mul_comm] using geom_sum_mul (p : ℤ) (k + 1)
  calc
    ((p : ℤ) - 1) ^ 2 * (krInertMult p k : ℤ)
        = ((p : ℤ) - 1) * (((p : ℤ) - 1) * (krInertMult p k : ℤ)) := by ring
    _ = ((p : ℤ) - 1) * ((p : ℤ) * (∑ j ∈ Finset.range (k + 1), (p : ℤ) ^ j) - ((k : ℤ) + 1)) := by
          rw [h1]
    _ = (p : ℤ) * (((p : ℤ) - 1) * (∑ j ∈ Finset.range (k + 1), (p : ℤ) ^ j)) -
          ((p : ℤ) - 1) * ((k : ℤ) + 1) := by ring
    _ = (p : ℤ) * ((p : ℤ) ^ (k + 1) - 1) - ((p : ℤ) - 1) * ((k : ℤ) + 1) := by rw [htel]
    _ = (p : ℤ) ^ (k + 2) - ((k : ℤ) + 2) * (p : ℤ) + ((k : ℤ) + 1) := by
          rw [pow_succ' (p : ℤ) (k + 1)]
          ring

/-- General-dimension inert local multiplicity `∑_{j=0}^k (k - j + 1) (p^n)^j`. -/
@[expose]
def krInertMultDim (n p k : ℕ) : ℕ :=
  ∑ j ∈ Finset.range (k + 1), (k - j + 1) * (p ^ n) ^ j

/-- Reduction `krInertMultDim 1 p k = krInertMult p k`. -/
@[simp]
theorem krInertMultDim_one (p k : ℕ) : krInertMultDim 1 p k = krInertMult p k := by
  simp [krInertMultDim, krInertMult]

/-- Second-order closed-form geometric identity for `krInertMultDim`. -/
theorem sub_one_sq_mul_krInertMultDim (n p k : ℕ) :
    ((p : ℤ) ^ n - 1) ^ 2 * (krInertMultDim n p k : ℤ) =
      ((p : ℤ) ^ n) ^ (k + 2) - ((k : ℤ) + 2) * (p : ℤ) ^ n + ((k : ℤ) + 1) := by
  have heq : krInertMultDim n p k = krInertMult (p ^ n) k := by
    simp [krInertMultDim, krInertMult]
  rw [heq]
  simpa using sub_one_sq_mul_krInertMult (p ^ n) k

/-- Complementary `j`-weighted local representation-density derivative sum
`∑_{j=0}^k (j + 1) p^j`. -/
@[expose]
def krInertWeightedMult (p k : ℕ) : ℕ :=
  ∑ j ∈ Finset.range (k + 1), (j + 1) * p ^ j

/-- Exact duality identity relating `krInertMult` and `krInertWeightedMult` to the geometric sum. -/
theorem krInertMult_add_krInertWeightedMult (p k : ℕ) :
    krInertMult p k + krInertWeightedMult p k =
      (k + 2) * ∑ j ∈ Finset.range (k + 1), p ^ j := by
  unfold krInertMult krInertWeightedMult
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hcoeff : (k - j + 1) + (j + 1) = k + 2 := by omega
  rw [← add_mul, hcoeff]

/-- First-order closed-form identity for `krInertWeightedMult`:
`(p - 1) * ∑_{j=0}^k (j + 1) p^j = (k + 1) p^(k + 1) - ∑_{j=0}^k p^j`. -/
theorem sub_one_mul_krInertWeightedMult (p k : ℕ) :
    ((p : ℤ) - 1) * (krInertWeightedMult p k : ℤ) =
      ((k : ℤ) + 1) * (p : ℤ) ^ (k + 1) - ∑ j ∈ Finset.range (k + 1), (p : ℤ) ^ j := by
  have hdual :
      (krInertMult p k : ℤ) + (krInertWeightedMult p k : ℤ) =
        ((k : ℤ) + 2) * ∑ j ∈ Finset.range (k + 1), (p : ℤ) ^ j := by
    exact_mod_cast krInertMult_add_krInertWeightedMult p k
  have h1 := sub_one_mul_krInertMult p k
  have htel :
      ((p : ℤ) - 1) * (∑ j ∈ Finset.range (k + 1), (p : ℤ) ^ j) =
        (p : ℤ) ^ (k + 1) - 1 := by
    simpa [mul_comm] using geom_sum_mul (p : ℤ) (k + 1)
  nlinarith [hdual, h1, htel]

/-- Second-order closed-form identity for `krInertWeightedMult`:
`(p - 1)^2 * ∑_{j=0}^k (j + 1) p^j = (k + 1) p^(k + 2) - (k + 2) p^(k + 1) + 1`. -/
theorem sub_one_sq_mul_krInertWeightedMult (p k : ℕ) :
    ((p : ℤ) - 1) ^ 2 * (krInertWeightedMult p k : ℤ) =
      ((k : ℤ) + 1) * (p : ℤ) ^ (k + 2) - ((k : ℤ) + 2) * (p : ℤ) ^ (k + 1) + 1 := by
  have h1 := sub_one_mul_krInertWeightedMult p k
  have htel :
      ((p : ℤ) - 1) * (∑ j ∈ Finset.range (k + 1), (p : ℤ) ^ j) =
        (p : ℤ) ^ (k + 1) - 1 := by
    simpa [mul_comm] using geom_sum_mul (p : ℤ) (k + 1)
  calc
    ((p : ℤ) - 1) ^ 2 * (krInertWeightedMult p k : ℤ)
        = ((p : ℤ) - 1) * (((p : ℤ) - 1) * (krInertWeightedMult p k : ℤ)) := by ring
    _ = ((p : ℤ) - 1) *
          (((k : ℤ) + 1) * (p : ℤ) ^ (k + 1) - ∑ j ∈ Finset.range (k + 1), (p : ℤ) ^ j) := by
          rw [h1]
    _ = ((p : ℤ) - 1) * (((k : ℤ) + 1) * (p : ℤ) ^ (k + 1)) -
          ((p : ℤ) - 1) * (∑ j ∈ Finset.range (k + 1), (p : ℤ) ^ j) := by ring
    _ = ((p : ℤ) - 1) * (((k : ℤ) + 1) * (p : ℤ) ^ (k + 1)) - ((p : ℤ) ^ (k + 1) - 1) := by
          rw [htel]
    _ = ((k : ℤ) + 1) * (p : ℤ) ^ (k + 2) - ((k : ℤ) + 2) * (p : ℤ) ^ (k + 1) + 1 := by
          rw [pow_succ' (p : ℤ) (k + 1)]
          ring

/-- Alternating weighted inert-prime multiplicity
`∑_{j=0}^k (k - j + 1) (-1)^(k - j) p^j`. -/
@[expose]
def krInertAltMult (p k : ℕ) : ℤ :=
  ∑ j ∈ Finset.range (k + 1), ((k - j + 1 : ℕ) : ℤ) * (-1 : ℤ) ^ (k - j) * (p : ℤ) ^ j

/-- Base evaluation `krInertAltMult p 0 = 1`. -/
@[simp]
theorem krInertAltMult_zero (p : ℕ) : krInertAltMult p 0 = 1 := by
  simp [krInertAltMult]

/-- Exact one-step recurrence for `krInertAltMult`:
`krInertAltMult p (k + 1) = (p : ℤ) * krInertAltMult p k + (-1)^(k + 1) * (k + 2)`. -/
theorem krInertAltMult_succ (p k : ℕ) :
    krInertAltMult p (k + 1) =
      (p : ℤ) * krInertAltMult p k + (-1 : ℤ) ^ (k + 1) * ((k : ℤ) + 2) := by
  unfold krInertAltMult
  rw [Finset.sum_range_succ', Finset.mul_sum]
  simp only [Nat.sub_zero, pow_zero, mul_one]
  have hhead :
      (((k + 1 + 1 : ℕ) : ℤ)) * (-1 : ℤ) ^ (k + 1) = (-1 : ℤ) ^ (k + 1) * ((k : ℤ) + 2) := by
    push_cast
    ring
  rw [hhead]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Nat.succ_sub_succ, pow_succ']
  ring

/-- Second-order closed-form geometric identity for `krInertAltMult`:
`(p + 1)^2 * krInertAltMult p k = p^(k + 2) + (-1)^k * ((k + 2) * p + (k + 1))`. -/
theorem add_one_sq_mul_krInertAltMult (p k : ℕ) :
    ((p : ℤ) + 1) ^ 2 * krInertAltMult p k =
      (p : ℤ) ^ (k + 2) + (-1 : ℤ) ^ k * (((k : ℤ) + 2) * (p : ℤ) + ((k : ℤ) + 1)) := by
  induction k with
  | zero =>
    simp
    ring
  | succ m ih =>
    rw [krInertAltMult_succ]
    have hstep :
        ((p : ℤ) + 1) ^ 2 *
            ((p : ℤ) * krInertAltMult p m + (-1 : ℤ) ^ (m + 1) * ((m : ℤ) + 2)) =
          (p : ℤ) * (((p : ℤ) + 1) ^ 2 * krInertAltMult p m) +
            ((p : ℤ) + 1) ^ 2 * ((-1 : ℤ) ^ (m + 1) * ((m : ℤ) + 2)) := by
      ring
    rw [hstep, ih, pow_succ (-1 : ℤ) m, pow_succ' (p : ℤ) (m + 2)]
    push_cast
    ring

private theorem linear_le_pow_add_two {p : ℕ} (hp : 2 ≤ p) :
    ∀ k : ℕ, 1 ≤ k → ((k : ℤ) + 2) * (p : ℤ) + ((k : ℤ) + 1) ≤ (p : ℤ) ^ (k + 2) := by
  intro k hk
  induction k with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      have hpz : (2 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp
      have hdiff :
          (p : ℤ) ^ 3 - (3 * (p : ℤ) + 2) = ((p : ℤ) - 2) * ((p : ℤ) + 1) ^ 2 := by
        ring
      have hnn : 0 ≤ ((p : ℤ) - 2) * ((p : ℤ) + 1) ^ 2 := by positivity
      norm_num
      linarith [hdiff, hnn]
    | succ r =>
      have hprev := ih (Nat.succ_pos r)
      have hpz : (2 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp
      have hpow_ge : (p : ℤ) + 1 ≤ (p : ℤ) ^ (r + 3) := by
        have h1 : (p : ℤ) ^ 2 ≤ (p : ℤ) ^ (r + 3) :=
          pow_le_pow_right₀ (by omega : (1 : ℤ) ≤ p) (by omega)
        nlinarith [hpz, h1]
      have hstep : (p : ℤ) ^ (r + 4) = (p : ℤ) * (p : ℤ) ^ (r + 3) := by
        rw [pow_succ']
      push_cast at hprev ⊢
      nlinarith [hpz, hprev, hpow_ge, hstep]

/-- Non-negativity of the alternating weighted multiplicity `krInertAltMult p k` for every prime
modulus `p ≥ 2` and every valuation `k : ℕ`. -/
theorem krInertAltMult_nonneg {p : ℕ} (hp : 2 ≤ p) (k : ℕ) :
    0 ≤ krInertAltMult p k := by
  cases k with
  | zero => simp
  | succ m =>
    have hmul := add_one_sq_mul_krInertAltMult p (m + 1)
    have hpos : (0 : ℤ) < ((p : ℤ) + 1) ^ 2 := by positivity
    have hlin := linear_le_pow_add_two hp (m + 1) (Nat.succ_pos m)
    have hprod : 0 ≤ ((p : ℤ) + 1) ^ 2 * krInertAltMult p (m + 1) := by
      rw [hmul]
      rcases Nat.even_or_odd (m + 1) with ⟨r, hr⟩ | ⟨r, hr⟩
      · have h1 : (-1 : ℤ) ^ (m + 1) = 1 := by
          rw [hr, ← two_mul, pow_mul]
          norm_num
        rw [h1, one_mul]
        have hnn1 : (0 : ℤ) ≤ (p : ℤ) ^ (m + 1 + 2) := by positivity
        have hnn2 : (0 : ℤ) ≤ (((m + 1 : ℕ) : ℤ) + 2) * (p : ℤ) + (((m + 1 : ℕ) : ℤ) + 1) := by
          positivity
        linarith
      · have h1 : (-1 : ℤ) ^ (m + 1) = -1 := by
          rw [hr, pow_succ, pow_mul]
          norm_num
        rw [h1]
        linarith
    exact nonneg_of_mul_nonneg_right hprod hpos

end LocalMultiplicities

/-! ### 2. Matching with Local Siegel–Eisenstein Representation-Density Derivatives -/

section LocalSiegelDensity

/-- Local split-prime representation-density polynomial `∑_{j=0}^k X^j`. -/
@[expose]
def localSplitDensityPoly (k : ℕ) : Polynomial ℝ :=
  ∑ j ∈ Finset.range (k + 1), Polynomial.X ^ j

/-- Evaluation at `X = 1` recovers the split-prime divisor multiplicity `krSplitMult k`. -/
theorem eval_one_localSplitDensityPoly (k : ℕ) :
    Polynomial.eval 1 (localSplitDensityPoly k) = (krSplitMult k : ℝ) := by
  simp [localSplitDensityPoly, krSplitMult]

/-- Derivative at `X = 1` recovers `krSplitLogDerivMult k = k(k + 1)/2`. -/
theorem eval_one_deriv_localSplitDensityPoly (k : ℕ) :
    Polynomial.eval 1 (Polynomial.derivative (localSplitDensityPoly k)) =
      (krSplitLogDerivMult k : ℝ) := by
  unfold localSplitDensityPoly krSplitLogDerivMult
  rw [map_sum, ← Polynomial.coe_evalRingHom, map_sum]
  simp [Polynomial.coe_evalRingHom, Polynomial.derivative_X_pow]

/-- Local Siegel–Eisenstein representation-density polynomial `∑_{j=0}^k p^j X^(k - j + 1)`. -/
@[expose]
def localSiegelDensityPoly (p k : ℕ) : Polynomial ℝ :=
  ∑ j ∈ Finset.range (k + 1), Polynomial.C ((p : ℝ) ^ j) * Polynomial.X ^ (k - j + 1)

/-- Evaluation at `X = 1` gives the local representation density `∑_{j=0}^k p^j`. -/
theorem eval_one_localSiegelDensityPoly (p k : ℕ) :
    Polynomial.eval 1 (localSiegelDensityPoly p k) =
      ∑ j ∈ Finset.range (k + 1), (p : ℝ) ^ j := by
  unfold localSiegelDensityPoly
  rw [← Polynomial.coe_evalRingHom, map_sum]
  simp [Polynomial.coe_evalRingHom]

/-- Algebraic derivative at `X = 1` matches `krInertMult p k = ∑_{j=0}^k (k - j + 1) p^j`. -/
theorem eval_one_deriv_localSiegelDensityPoly (p k : ℕ) :
    Polynomial.eval 1 (Polynomial.derivative (localSiegelDensityPoly p k)) =
      (krInertMult p k : ℝ) := by
  unfold localSiegelDensityPoly krInertMult
  rw [map_sum, ← Polynomial.coe_evalRingHom, map_sum]
  simp only [Polynomial.coe_evalRingHom, Polynomial.derivative_C_mul, Polynomial.derivative_X_pow,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, one_pow,
    mul_one, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- `p`-adic analytic local Siegel–Eisenstein representation density as a function of `s ∈ ℝ`,
evaluating `localSiegelDensityPoly p k` at `X = p^(-s)`. -/
@[expose]
def localSiegelDensityFn (p k : ℕ) (s : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (k + 1), (p : ℝ) ^ j * (p : ℝ) ^ (-(((k - j + 1 : ℕ) : ℝ) * s))

/-- Value at `s = 0` of `localSiegelDensityFn p k`. -/
theorem localSiegelDensityFn_zero (p k : ℕ) :
    localSiegelDensityFn p k 0 = ∑ j ∈ Finset.range (k + 1), (p : ℝ) ^ j := by
  simp [localSiegelDensityFn]

/-- Exact matching of the `p`-adic `s`-derivative at `s = 0` with `-(log p * krInertMult p k)`. -/
theorem hasDerivAt_localSiegelDensityFn_zero {p : ℕ} (hp : 0 < p) (k : ℕ) :
    HasDerivAt (localSiegelDensityFn p k) (-(Real.log p * (krInertMult p k : ℝ))) 0 := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have hterm :
      ∀ j ∈ Finset.range (k + 1),
        HasDerivAt (fun s : ℝ ↦ (p : ℝ) ^ j * (p : ℝ) ^ (-(((k - j + 1 : ℕ) : ℝ) * s)))
          ((p : ℝ) ^ j * (-(((k - j + 1 : ℕ) : ℝ) * Real.log p))) 0 := by
    intro j _
    have hlin :
        HasDerivAt (fun s : ℝ ↦ -(((k - j + 1 : ℕ) : ℝ) * s)) (-(((k - j + 1 : ℕ) : ℝ))) 0 := by
      have h := (hasDerivAt_id (0 : ℝ)).const_mul (-(((k - j + 1 : ℕ) : ℝ)))
      have heq :
          (fun s : ℝ ↦ -(((k - j + 1 : ℕ) : ℝ) * s)) =
            (fun s : ℝ ↦ (-(((k - j + 1 : ℕ) : ℝ))) * s) := by
        ext s
        ring
      rw [heq]
      simpa using h
    have hrpow :
        HasDerivAt (fun s : ℝ ↦ (p : ℝ) ^ (-(((k - j + 1 : ℕ) : ℝ) * s)))
          (-(((k - j + 1 : ℕ) : ℝ) * Real.log p)) 0 := by
      convert HasDerivAt.const_rpow hp_pos hlin using 1
      simp only [mul_zero, neg_zero, Real.rpow_zero]
      ring
    exact hrpow.const_mul ((p : ℝ) ^ j)
  have hsum := HasDerivAt.fun_sum hterm
  have hval :
      ∑ j ∈ Finset.range (k + 1), (p : ℝ) ^ j * (-(((k - j + 1 : ℕ) : ℝ) * Real.log p)) =
        -(Real.log p * (krInertMult p k : ℝ)) := by
    simp only [krInertMult, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, Finset.mul_sum,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hval] at hsum
  exact hsum

/-- Derivative formula `deriv (localSiegelDensityFn p k) 0 = -(log p * krInertMult p k)`. -/
theorem deriv_localSiegelDensityFn_zero {p : ℕ} (hp : 0 < p) (k : ℕ) :
    deriv (localSiegelDensityFn p k) 0 = -(Real.log p * (krInertMult p k : ℝ)) :=
  (hasDerivAt_localSiegelDensityFn_zero hp k).deriv

end LocalSiegelDensity

/-! ### 3. Global Finite and Arithmetic Kudla–Rapoport Degree Decomposition -/

section GlobalArithmeticDegree

/-- Global finite Kudla–Rapoport degree
`∑_{p ∣ m} log p * localMult p (v_p(m))` parameterized by a local multiplicity function. -/
@[expose]
def krFiniteDegree (localMult : ℕ → ℕ → ℝ) (m : ℕ) : ℝ :=
  ∑ p ∈ m.primeFactors, Real.log (p : ℝ) * localMult p (m.factorization p)

/-- Global inert-prime Kudla–Rapoport finite degree using `krInertMult`. -/
@[expose]
def krInertFiniteDegree (m : ℕ) : ℝ :=
  krFiniteDegree (fun p k ↦ (krInertMult p k : ℝ)) m

/-- Global split-prime Kudla–Rapoport finite degree using `krSplitMult`. -/
@[expose]
def krSplitFiniteDegree (m : ℕ) : ℝ :=
  krFiniteDegree (fun _ k ↦ (krSplitMult k : ℝ)) m

/-- Global arithmetic Kudla–Rapoport degree decomposing into the finite intersection degree plus
the archimedean Kudla Green contribution `c_m * E₁(4π m y)`. -/
@[expose]
def krArithDegree (localMult : ℕ → ℕ → ℝ) (archGreenCoeff : ℕ → ℝ) (m : ℕ) (y : ℝ) : ℝ :=
  krFiniteDegree localMult m + archGreenCoeff m * expIntegralOne (4 * Real.pi * (m : ℝ) * y)

/-- Vanishing of `krFiniteDegree` at `m = 0`. -/
@[simp]
theorem krFiniteDegree_zero (localMult : ℕ → ℕ → ℝ) : krFiniteDegree localMult 0 = 0 := by
  simp [krFiniteDegree]

/-- Vanishing of `krFiniteDegree` at `m = 1`. -/
@[simp]
theorem krFiniteDegree_one (localMult : ℕ → ℕ → ℝ) : krFiniteDegree localMult 1 = 0 := by
  simp [krFiniteDegree]

/-- Exact additivity of `krFiniteDegree` across coprime positive integers. -/
theorem krFiniteDegree_mul_coprime (localMult : ℕ → ℕ → ℝ) {m n : ℕ}
    (hm : m ≠ 0) (hn : n ≠ 0) (hcop : Nat.Coprime m n) :
    krFiniteDegree localMult (m * n) =
      krFiniteDegree localMult m + krFiniteDegree localMult n := by
  unfold krFiniteDegree
  rw [Nat.primeFactors_mul hm hn, Finset.sum_union hcop.disjoint_primeFactors]
  congr 1
  · refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hnp : p ∉ n.primeFactors := Finset.disjoint_left.mp hcop.disjoint_primeFactors hp
    have hnfac : n.factorization p = 0 := by
      by_contra hne
      exact hnp (Nat.mem_primeFactors.mpr ⟨(Nat.mem_primeFactors.mp hp).1,
        Nat.dvd_of_factorization_pos hne, hn⟩)
    rw [Nat.factorization_mul hm hn, Finsupp.add_apply, hnfac, add_zero]
  · refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hmp : p ∉ m.primeFactors := Finset.disjoint_right.mp hcop.disjoint_primeFactors hp
    have hmfac : m.factorization p = 0 := by
      by_contra hne
      exact hmp (Nat.mem_primeFactors.mpr ⟨(Nat.mem_primeFactors.mp hp).1,
        Nat.dvd_of_factorization_pos hne, hm⟩)
    rw [Nat.factorization_mul hm hn, Finsupp.add_apply, hmfac, zero_add]

/-- Evaluation of `krFiniteDegree` at a prime `p`. -/
theorem krFiniteDegree_prime (localMult : ℕ → ℕ → ℝ) {p : ℕ} (hp : p.Prime) :
    krFiniteDegree localMult p = Real.log (p : ℝ) * localMult p 1 := by
  simp [krFiniteDegree, hp.primeFactors, hp.factorization_self]

/-- Evaluation of `krFiniteDegree` at a prime power `p^k` (`k ≠ 0`). -/
theorem krFiniteDegree_prime_pow (localMult : ℕ → ℕ → ℝ) {p k : ℕ} (hp : p.Prime) (hk : k ≠ 0) :
    krFiniteDegree localMult (p ^ k) = Real.log (p : ℝ) * localMult p k := by
  simp [krFiniteDegree, Nat.primeFactors_pow p hk, hp.primeFactors, hp.factorization_pow]

/-- Evaluation of `krFiniteDegree` at a product `p * q` of distinct primes. -/
theorem krFiniteDegree_prime_mul_prime (localMult : ℕ → ℕ → ℝ) {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    krFiniteDegree localMult (p * q) =
      Real.log (p : ℝ) * localMult p 1 + Real.log (q : ℝ) * localMult q 1 := by
  rw [krFiniteDegree_mul_coprime localMult hp.ne_zero hq.ne_zero
    ((Nat.coprime_primes hp hq).mpr hpq),
    krFiniteDegree_prime localMult hp, krFiniteDegree_prime localMult hq]

/-- With the pure `p`-adic valuation multiplicity `localMult p k = k`, `krFiniteDegree` equals
`Real.log m` for every `m ≠ 0`. -/
theorem krFiniteDegree_valuation_eq_log {m : ℕ} (hm : m ≠ 0) :
    krFiniteDegree (fun _ k ↦ (k : ℝ)) m = Real.log (m : ℝ) := by
  have hprod : (∏ p ∈ m.primeFactors, (p : ℝ) ^ (m.factorization p)) = (m : ℝ) := by
    have hnat : (∏ p ∈ m.primeFactors, p ^ (m.factorization p)) = m := by
      simpa [Finsupp.prod, Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hm
    exact_mod_cast hnat
  rw [← hprod, Real.log_prod]
  · unfold krFiniteDegree
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Real.log_pow, mul_comm]
  · intro p hp
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Nat.mem_primeFactors.mp hp).1.pos
    exact (pow_pos hp_pos _).ne'

/-- Comparison against `Real.log m` whenever `localMult` dominates the `p`-adic valuation. -/
theorem log_le_krFiniteDegree {localMult : ℕ → ℕ → ℝ} {m : ℕ} (hm : m ≠ 0)
    (hge : ∀ p ∈ m.primeFactors, (m.factorization p : ℝ) ≤ localMult p (m.factorization p)) :
    Real.log (m : ℝ) ≤ krFiniteDegree localMult m := by
  rw [← krFiniteDegree_valuation_eq_log hm]
  unfold krFiniteDegree
  refine Finset.sum_le_sum fun p hp ↦ ?_
  have hlog_pos : 0 ≤ Real.log (p : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (Nat.mem_primeFactors.mp hp).1.one_lt.le)
  exact mul_le_mul_of_nonneg_left (hge p hp) hlog_pos

/-- Lower bound `Real.log m ≤ krSplitFiniteDegree m` for all `m ≠ 0`. -/
theorem log_le_krSplitFiniteDegree {m : ℕ} (hm : m ≠ 0) :
    Real.log (m : ℝ) ≤ krSplitFiniteDegree m := by
  refine log_le_krFiniteDegree hm fun p _ ↦ ?_
  exact_mod_cast Nat.le_succ (m.factorization p)

/-- Comparison `krSplitFiniteDegree m ≤ krInertFiniteDegree m` for all `m : ℕ`. -/
theorem krSplitFiniteDegree_le_krInertFiniteDegree (m : ℕ) :
    krSplitFiniteDegree m ≤ krInertFiniteDegree m := by
  unfold krSplitFiniteDegree krInertFiniteDegree krFiniteDegree
  refine Finset.sum_le_sum fun p hp ↦ ?_
  have hlog_pos : 0 ≤ Real.log (p : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (Nat.mem_primeFactors.mp hp).1.one_lt.le)
  refine mul_le_mul_of_nonneg_left ?_ hlog_pos
  dsimp only
  exact_mod_cast krSplitMult_le_krInertMult p (m.factorization p)

/-- Lower bound `Real.log m ≤ krInertFiniteDegree m` for all `m ≠ 0`. -/
theorem log_le_krInertFiniteDegree {m : ℕ} (hm : m ≠ 0) :
    Real.log (m : ℝ) ≤ krInertFiniteDegree m :=
  le_trans (log_le_krSplitFiniteDegree hm) (krSplitFiniteDegree_le_krInertFiniteDegree m)

/-- Upper bound `krSplitFiniteDegree m ≤ 2 * Real.log m` for all `m ≠ 0`. -/
theorem krSplitFiniteDegree_le_two_mul_log {m : ℕ} (hm : m ≠ 0) :
    krSplitFiniteDegree m ≤ 2 * Real.log (m : ℝ) := by
  rw [← krFiniteDegree_valuation_eq_log hm]
  unfold krSplitFiniteDegree krFiniteDegree
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun p hp ↦ ?_
  have hlog_pos : 0 ≤ Real.log (p : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (Nat.mem_primeFactors.mp hp).1.one_lt.le)
  have hfac_pos : 1 ≤ m.factorization p := by
    have hsupp : p ∈ m.factorization.support := by
      rwa [Nat.support_factorization]
    exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hsupp)
  have hle : (krSplitMult (m.factorization p) : ℝ) ≤ 2 * (m.factorization p : ℝ) := by
    unfold krSplitMult
    have hnat : m.factorization p + 1 ≤ 2 * m.factorization p := by omega
    exact_mod_cast hnat
  calc
    Real.log (p : ℝ) * (krSplitMult (m.factorization p) : ℝ)
        ≤ Real.log (p : ℝ) * (2 * (m.factorization p : ℝ)) :=
          mul_le_mul_of_nonneg_left hle hlog_pos
    _ = 2 * (Real.log (p : ℝ) * (m.factorization p : ℝ)) := by ring

/-- Exact divisor-pairing identity
`2 * ∑_{d ∣ m} log d = τ(m) * log m` for every `m ≠ 0`. -/
theorem two_mul_sum_divisors_log {m : ℕ} (hm : m ≠ 0) :
    2 * ∑ d ∈ m.divisors, Real.log (d : ℝ) = (m.divisors.card : ℝ) * Real.log (m : ℝ) := by
  have hswap :
      ∑ d ∈ m.divisors, Real.log ((m / d : ℕ) : ℝ) = ∑ d ∈ m.divisors, Real.log (d : ℝ) := by
    refine Finset.sum_nbij' (fun d ↦ m / d) (fun d ↦ m / d) ?_ ?_ ?_ ?_ ?_
    · intro d hd
      exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hd), hm⟩
    · intro d hd
      exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hd), hm⟩
    · intro d hd
      exact Nat.div_div_self (Nat.dvd_of_mem_divisors hd) hm
    · intro d hd
      exact Nat.div_div_self (Nat.dvd_of_mem_divisors hd) hm
    · intro _ _
      rfl
  have hadd :
      ∑ d ∈ m.divisors, Real.log (d : ℝ) + ∑ d ∈ m.divisors, Real.log ((m / d : ℕ) : ℝ) =
        (m.divisors.card : ℝ) * Real.log (m : ℝ) := by
    rw [← Finset.sum_add_distrib]
    have hconst :
        ∑ d ∈ m.divisors, (Real.log (d : ℝ) + Real.log ((m / d : ℕ) : ℝ)) =
          ∑ _ ∈ m.divisors, Real.log (m : ℝ) := by
      refine Finset.sum_congr rfl fun d hd ↦ ?_
      have hd_dvd : d ∣ m := Nat.dvd_of_mem_divisors hd
      have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd (Nat.pos_of_ne_zero hm)
      have hq_pos : 0 < m / d := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hm) hd_dvd) hd_pos
      have hd_ne : (d : ℝ) ≠ 0 := by exact_mod_cast hd_pos.ne'
      have hq_ne : ((m / d : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hq_pos.ne'
      rw [← Real.log_mul hd_ne hq_ne]
      congr 1
      exact_mod_cast Nat.mul_div_cancel' hd_dvd
    rw [hconst, Finset.sum_const, nsmul_eq_mul]
  linarith

/-- Exact divisor-log representation as a `krFiniteDegree`:
`∑_{d ∣ m} log d = krFiniteDegree (fun _ k ↦ (τ(m) / 2) * k) m`. -/
theorem sum_divisors_log_eq_krFiniteDegree {m : ℕ} (hm : m ≠ 0) :
    ∑ d ∈ m.divisors, Real.log (d : ℝ) =
      krFiniteDegree (fun _ k ↦ ((m.divisors.card : ℝ) / 2) * (k : ℝ)) m := by
  have hdiv := two_mul_sum_divisors_log hm
  have hval := krFiniteDegree_valuation_eq_log hm
  have hscale :
      krFiniteDegree (fun _ k ↦ ((m.divisors.card : ℝ) / 2) * (k : ℝ)) m =
        ((m.divisors.card : ℝ) / 2) * krFiniteDegree (fun _ k ↦ (k : ℝ)) m := by
    unfold krFiniteDegree
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    ring
  rw [hscale, hval]
  linarith

/-- Exact divisor-log evaluation at a prime power `p^k`, matching `krSplitLogDerivMult k`. -/
theorem sum_divisors_log_prime_pow {p k : ℕ} (hp : p.Prime) :
    ∑ d ∈ (p ^ k).divisors, Real.log (d : ℝ) =
      Real.log (p : ℝ) * (krSplitLogDerivMult k : ℝ) := by
  have hpow_ne : p ^ k ≠ 0 := pow_ne_zero k hp.ne_zero
  have hdiv := two_mul_sum_divisors_log hpow_ne
  have hcard : (p ^ k).divisors.card = k + 1 := by
    rw [Nat.divisors_prime_pow hp, Finset.card_map, Finset.card_range]
  have hlog : Real.log ((p ^ k : ℕ) : ℝ) = (k : ℝ) * Real.log (p : ℝ) := by
    rw [Nat.cast_pow, Real.log_pow]
  have h2 : 2 * (krSplitLogDerivMult k : ℝ) = (k : ℝ) * ((k : ℝ) + 1) := by
    exact_mod_cast two_mul_krSplitLogDerivMult k
  rw [hcard, hlog] at hdiv
  push_cast at hdiv
  have hmul :
      2 * (Real.log (p : ℝ) * (krSplitLogDerivMult k : ℝ)) =
        ((k : ℝ) + 1) * ((k : ℝ) * Real.log (p : ℝ)) := by
    calc
      2 * (Real.log (p : ℝ) * (krSplitLogDerivMult k : ℝ))
          = Real.log (p : ℝ) * (2 * (krSplitLogDerivMult k : ℝ)) := by ring
      _ = Real.log (p : ℝ) * ((k : ℝ) * ((k : ℝ) + 1)) := by rw [h2]
      _ = ((k : ℝ) + 1) * ((k : ℝ) * Real.log (p : ℝ)) := by ring
  linarith

/-- Product formula `∏_{p ∣ m} krSplitMult (v_p(m)) = τ(m)` for every `m ≠ 0`. -/
theorem prod_krSplitMult_factorization {m : ℕ} (hm : m ≠ 0) :
    ∏ p ∈ m.primeFactors, krSplitMult (m.factorization p) = m.divisors.card := by
  rw [Nat.divisors_eq_map_attach_Iic_factorization_prod_pow hm, Finset.card_map,
    Finset.card_attach, Finsupp.card_Iic, Nat.support_factorization]
  refine Finset.prod_congr rfl fun p _ ↦ ?_
  simp [krSplitMult]

/-- Global comparison `krSplitFiniteDegree m ≤ 2 * ∑_{d ∣ m} log d` valid for every `m ≠ 0`. -/
theorem krSplitFiniteDegree_le_two_mul_sum_divisors_log {m : ℕ} (hm : m ≠ 0) :
    krSplitFiniteDegree m ≤ 2 * ∑ d ∈ m.divisors, Real.log (d : ℝ) := by
  rw [two_mul_sum_divisors_log hm]
  rcases eq_or_ne m 1 with rfl | hm1
  · simp [krSplitFiniteDegree]
  · have hcard : 2 ≤ m.divisors.card := by
      have hsub : ({1, m} : Finset ℕ) ⊆ m.divisors := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact Nat.one_mem_divisors.mpr hm
        · exact Nat.mem_divisors.mpr ⟨dvd_rfl, hm⟩
      have h2 : ({1, m} : Finset ℕ).card = 2 := Finset.card_pair (Ne.symm hm1)
      exact h2 ▸ Finset.card_le_card hsub
    have hcard_r : (2 : ℝ) ≤ (m.divisors.card : ℝ) := by exact_mod_cast hcard
    have hlog_nn : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ m))
    calc
      krSplitFiniteDegree m ≤ 2 * Real.log (m : ℝ) := krSplitFiniteDegree_le_two_mul_log hm
      _ ≤ (m.divisors.card : ℝ) * Real.log (m : ℝ) :=
            mul_le_mul_of_nonneg_right hcard_r hlog_nn

/-- Explicit exponential convergence bound for the archimedean remainder of `krArithDegree`:
`|krArithDegree m y - krFiniteDegree m| ≤ |c_m| * exp (-(4π m y)) / (4π m y)`. -/
theorem abs_krArithDegree_sub_krFiniteDegree_le (localMult : ℕ → ℕ → ℝ)
    (archGreenCoeff : ℕ → ℝ) {m : ℕ} (hm : 1 ≤ m) {y : ℝ} (hy : 0 < y) :
    |krArithDegree localMult archGreenCoeff m y - krFiniteDegree localMult m| ≤
      |archGreenCoeff m| * Real.exp (-(4 * Real.pi * (m : ℝ) * y)) /
        (4 * Real.pi * (m : ℝ) * y) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hm)
  have ht_pos : 0 < 4 * Real.pi * (m : ℝ) * y :=
    mul_pos (mul_pos (mul_pos (by norm_num) Real.pi_pos) hm_pos) hy
  have hsub :
      krArithDegree localMult archGreenCoeff m y - krFiniteDegree localMult m =
        archGreenCoeff m * expIntegralOne (4 * Real.pi * (m : ℝ) * y) := by
    unfold krArithDegree
    ring
  rw [hsub, abs_mul, abs_of_pos (expIntegralOne_pos ht_pos), mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (expIntegralOne_le_exp_div ht_pos) (abs_nonneg _)

/-- Explicit positive lower bound for the archimedean remainder of `krArithDegree`:
`|c_m| * exp (-(4π m y)) / (4π m y + 1) ≤ |krArithDegree m y - krFiniteDegree m|`. -/
theorem le_abs_krArithDegree_sub_krFiniteDegree (localMult : ℕ → ℕ → ℝ)
    (archGreenCoeff : ℕ → ℝ) {m : ℕ} (hm : 1 ≤ m) {y : ℝ} (hy : 0 < y) :
    |archGreenCoeff m| * Real.exp (-(4 * Real.pi * (m : ℝ) * y)) /
        (4 * Real.pi * (m : ℝ) * y + 1) ≤
      |krArithDegree localMult archGreenCoeff m y - krFiniteDegree localMult m| := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hm)
  have ht_pos : 0 < 4 * Real.pi * (m : ℝ) * y :=
    mul_pos (mul_pos (mul_pos (by norm_num) Real.pi_pos) hm_pos) hy
  have hsub :
      krArithDegree localMult archGreenCoeff m y - krFiniteDegree localMult m =
        archGreenCoeff m * expIntegralOne (4 * Real.pi * (m : ℝ) * y) := by
    unfold krArithDegree
    ring
  rw [hsub, abs_mul, abs_of_pos (expIntegralOne_pos ht_pos), mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (exp_div_add_one_le_expIntegralOne ht_pos) (abs_nonneg _)

/-- Asymptotic `O(exp (-(4π m y)) / y)` convergence of `krArithDegree m y - krFiniteDegree m`
as `y → ∞`. -/
theorem isBigO_krArithDegree_sub_krFiniteDegree (localMult : ℕ → ℕ → ℝ)
    (archGreenCoeff : ℕ → ℝ) {m : ℕ} (hm : 1 ≤ m) :
    (fun y : ℝ ↦ krArithDegree localMult archGreenCoeff m y - krFiniteDegree localMult m)
      =O[atTop] (fun y : ℝ ↦ Real.exp (-(4 * Real.pi * (m : ℝ) * y)) / y) := by
  refine IsBigO.of_bound (|archGreenCoeff m| / (4 * Real.pi * (m : ℝ))) ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (div_pos (Real.exp_pos _) hy)]
  calc
    |krArithDegree localMult archGreenCoeff m y - krFiniteDegree localMult m|
        ≤ |archGreenCoeff m| * Real.exp (-(4 * Real.pi * (m : ℝ) * y)) /
            (4 * Real.pi * (m : ℝ) * y) :=
          abs_krArithDegree_sub_krFiniteDegree_le localMult archGreenCoeff hm hy
    _ = |archGreenCoeff m| / (4 * Real.pi * (m : ℝ)) *
          (Real.exp (-(4 * Real.pi * (m : ℝ) * y)) / y) := by ring

/-- Convergence `krArithDegree m y → krFiniteDegree m` as `y → ∞` for every `m ≥ 1`. -/
theorem tendsto_krArithDegree (localMult : ℕ → ℕ → ℝ) (archGreenCoeff : ℕ → ℝ)
    {m : ℕ} (hm : 1 ≤ m) :
    Tendsto (fun y : ℝ ↦ krArithDegree localMult archGreenCoeff m y) atTop
      (𝓝 (krFiniteDegree localMult m)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hm)
  have hbase : Tendsto (fun y : ℝ ↦ Real.exp (-(4 * Real.pi * (m : ℝ) * y)) / y) atTop (𝓝 0) := by
    have hnum : Tendsto (fun y : ℝ ↦ Real.exp (-(4 * Real.pi * (m : ℝ) * y))) atTop (𝓝 0) := by
      refine Real.tendsto_exp_atBot.comp ?_
      have hpos : (0 : ℝ) < 4 * Real.pi * (m : ℝ) :=
        mul_pos (mul_pos (by norm_num) Real.pi_pos) hm_pos
      simpa [neg_mul] using tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hpos)
    simpa [div_zero] using hnum.div_atTop tendsto_id
  have hdiff :
      Tendsto (fun y : ℝ ↦ krArithDegree localMult archGreenCoeff m y - krFiniteDegree localMult m)
        atTop (𝓝 0) :=
    (isBigO_krArithDegree_sub_krFiniteDegree localMult archGreenCoeff hm).trans_tendsto hbase
  have hadd := hdiff.add_const (krFiniteDegree localMult m)
  simpa using hadd

end GlobalArithmeticDegree

/-! ### 4. Closed `0`-Binder Evaluations at `m = 1, p, p², p·q` (`p = 2, 3, 5`) -/

section ConcreteEvaluations

/-- Closed evaluation `krInertFiniteDegree 1 = 0`. -/
theorem krInertFiniteDegree_one : krInertFiniteDegree 1 = 0 :=
  krFiniteDegree_one _

/-- Closed evaluation `krSplitFiniteDegree 1 = 0`. -/
theorem krSplitFiniteDegree_one : krSplitFiniteDegree 1 = 0 :=
  krFiniteDegree_one _

/-- Closed evaluation `krInertFiniteDegree 2 = 4 * Real.log 2`. -/
theorem krInertFiniteDegree_two : krInertFiniteDegree 2 = 4 * Real.log 2 := by
  unfold krInertFiniteDegree
  rw [krFiniteDegree_prime _ Nat.prime_two, krInertMult_one]
  norm_num
  ring

/-- Closed evaluation `krInertFiniteDegree 3 = 5 * Real.log 3`. -/
theorem krInertFiniteDegree_three : krInertFiniteDegree 3 = 5 * Real.log 3 := by
  unfold krInertFiniteDegree
  rw [krFiniteDegree_prime _ Nat.prime_three, krInertMult_one]
  norm_num
  ring

/-- Closed evaluation `krInertFiniteDegree 5 = 7 * Real.log 5`. -/
theorem krInertFiniteDegree_five : krInertFiniteDegree 5 = 7 * Real.log 5 := by
  unfold krInertFiniteDegree
  rw [krFiniteDegree_prime _ Nat.prime_five, krInertMult_one]
  norm_num
  ring

/-- Closed positivity `0 < krInertFiniteDegree 2`. -/
theorem krInertFiniteDegree_two_pos : 0 < krInertFiniteDegree 2 := by
  rw [krInertFiniteDegree_two]
  exact mul_pos (by norm_num) (Real.log_pos (by norm_num))

/-- Closed positivity `0 < krInertFiniteDegree 3`. -/
theorem krInertFiniteDegree_three_pos : 0 < krInertFiniteDegree 3 := by
  rw [krInertFiniteDegree_three]
  exact mul_pos (by norm_num) (Real.log_pos (by norm_num))

/-- Closed positivity `0 < krInertFiniteDegree 5`. -/
theorem krInertFiniteDegree_five_pos : 0 < krInertFiniteDegree 5 := by
  rw [krInertFiniteDegree_five]
  exact mul_pos (by norm_num) (Real.log_pos (by norm_num))

/-- Closed evaluation `krInertFiniteDegree 4 = 11 * Real.log 2` (`m = 2^2`). -/
theorem krInertFiniteDegree_four : krInertFiniteDegree 4 = 11 * Real.log 2 := by
  unfold krInertFiniteDegree
  rw [show (4 : ℕ) = 2 ^ 2 by norm_num, krFiniteDegree_prime_pow _ Nat.prime_two (by norm_num),
    krInertMult_two]
  norm_num
  ring

/-- Closed evaluation `krInertFiniteDegree 9 = 18 * Real.log 3` (`m = 3^2`). -/
theorem krInertFiniteDegree_nine : krInertFiniteDegree 9 = 18 * Real.log 3 := by
  unfold krInertFiniteDegree
  rw [show (9 : ℕ) = 3 ^ 2 by norm_num, krFiniteDegree_prime_pow _ Nat.prime_three (by norm_num),
    krInertMult_two]
  norm_num
  ring

/-- Closed evaluation `krInertFiniteDegree 25 = 38 * Real.log 5` (`m = 5^2`). -/
theorem krInertFiniteDegree_twentyFive : krInertFiniteDegree 25 = 38 * Real.log 5 := by
  unfold krInertFiniteDegree
  rw [show (25 : ℕ) = 5 ^ 2 by norm_num, krFiniteDegree_prime_pow _ Nat.prime_five (by norm_num),
    krInertMult_two]
  norm_num
  ring

/-- Closed evaluation `krInertFiniteDegree 6 = 4 * Real.log 2 + 5 * Real.log 3` (`m = 2 * 3`). -/
theorem krInertFiniteDegree_six :
    krInertFiniteDegree 6 = 4 * Real.log 2 + 5 * Real.log 3 := by
  unfold krInertFiniteDegree
  rw [show (6 : ℕ) = 2 * 3 by norm_num,
    krFiniteDegree_prime_mul_prime _ Nat.prime_two Nat.prime_three (by norm_num),
    krInertMult_one, krInertMult_one]
  norm_num
  ring

/-- Closed evaluation `krInertFiniteDegree 10 = 4 * Real.log 2 + 7 * Real.log 5` (`m = 2 * 5`). -/
theorem krInertFiniteDegree_ten :
    krInertFiniteDegree 10 = 4 * Real.log 2 + 7 * Real.log 5 := by
  unfold krInertFiniteDegree
  rw [show (10 : ℕ) = 2 * 5 by norm_num,
    krFiniteDegree_prime_mul_prime _ Nat.prime_two Nat.prime_five (by norm_num),
    krInertMult_one, krInertMult_one]
  norm_num
  ring

/-- Closed evaluation `krInertFiniteDegree 15 = 5 * Real.log 3 + 7 * Real.log 5` (`m = 3 * 5`). -/
theorem krInertFiniteDegree_fifteen :
    krInertFiniteDegree 15 = 5 * Real.log 3 + 7 * Real.log 5 := by
  unfold krInertFiniteDegree
  rw [show (15 : ℕ) = 3 * 5 by norm_num,
    krFiniteDegree_prime_mul_prime _ Nat.prime_three Nat.prime_five (by norm_num),
    krInertMult_one, krInertMult_one]
  norm_num
  ring

/-- Closed split evaluation `krSplitFiniteDegree 2 = 2 * Real.log 2`. -/
theorem krSplitFiniteDegree_two : krSplitFiniteDegree 2 = 2 * Real.log 2 := by
  unfold krSplitFiniteDegree
  rw [krFiniteDegree_prime _ Nat.prime_two]
  simp only [krSplitMult]
  norm_num
  ring

/-- Closed split evaluation `krSplitFiniteDegree 4 = 3 * Real.log 2`. -/
theorem krSplitFiniteDegree_four : krSplitFiniteDegree 4 = 3 * Real.log 2 := by
  unfold krSplitFiniteDegree
  rw [show (4 : ℕ) = 2 ^ 2 by norm_num, krFiniteDegree_prime_pow _ Nat.prime_two (by norm_num)]
  simp only [krSplitMult]
  norm_num
  ring

/-- Closed split evaluation `krSplitFiniteDegree 6 = 2 * Real.log 2 + 2 * Real.log 3`. -/
theorem krSplitFiniteDegree_six :
    krSplitFiniteDegree 6 = 2 * Real.log 2 + 2 * Real.log 3 := by
  unfold krSplitFiniteDegree
  rw [show (6 : ℕ) = 2 * 3 by norm_num,
    krFiniteDegree_prime_mul_prime _ Nat.prime_two Nat.prime_three (by norm_num)]
  simp only [krSplitMult]
  norm_num
  ring

/-- Closed `0`-binder non-triviality of both finite and archimedean components of `krArithDegree`
at `m = 2`, `y = 1 / (8 * π)` (where `4 * π * 2 * y = 1`). -/
theorem krArithDegree_two_nontrivial :
    0 < krInertFiniteDegree 2 ∧
      (9 / 50 : ℝ) <
        krArithDegree (fun p k ↦ (krInertMult p k : ℝ)) (fun _ ↦ 1) 2 (1 / (8 * Real.pi)) -
          krInertFiniteDegree 2 ∧
      krArithDegree (fun p k ↦ (krInertMult p k : ℝ)) (fun _ ↦ 1) 2 (1 / (8 * Real.pi)) -
          krInertFiniteDegree 2 < 37 / 100 := by
  have harg : 4 * Real.pi * ((2 : ℕ) : ℝ) * (1 / (8 * Real.pi)) = 1 := by
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    push_cast
    field_simp [hpi]
    ring
  have hdiff :
      krArithDegree (fun p k ↦ (krInertMult p k : ℝ)) (fun _ ↦ 1) 2 (1 / (8 * Real.pi)) -
          krInertFiniteDegree 2 = expIntegralOne 1 := by
    unfold krArithDegree krInertFiniteDegree
    rw [harg]
    ring
  rw [hdiff]
  exact ⟨krInertFiniteDegree_two_pos, expIntegralOne_one_rat_bounds.1,
    expIntegralOne_one_rat_bounds.2⟩

/-- Closed `0`-binder non-triviality of both finite and archimedean components of `krArithDegree`
at `m = 3`, `y = 1 / (6 * π)` (where `4 * π * 3 * y = 2`). -/
theorem krArithDegree_three_nontrivial :
    0 < krInertFiniteDegree 3 ∧
      (9 / 200 : ℝ) <
        krArithDegree (fun p k ↦ (krInertMult p k : ℝ)) (fun _ ↦ 1) 3 (1 / (6 * Real.pi)) -
          krInertFiniteDegree 3 ∧
      krArithDegree (fun p k ↦ (krInertMult p k : ℝ)) (fun _ ↦ 1) 3 (1 / (6 * Real.pi)) -
          krInertFiniteDegree 3 < 7 / 100 := by
  have harg : 4 * Real.pi * ((3 : ℕ) : ℝ) * (1 / (6 * Real.pi)) = 2 := by
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    push_cast
    field_simp [hpi]
    ring
  have hdiff :
      krArithDegree (fun p k ↦ (krInertMult p k : ℝ)) (fun _ ↦ 1) 3 (1 / (6 * Real.pi)) -
          krInertFiniteDegree 3 = expIntegralOne 2 := by
    unfold krArithDegree krInertFiniteDegree
    rw [harg]
    ring
  rw [hdiff]
  exact ⟨krInertFiniteDegree_three_pos, expIntegralOne_two_rat_bounds.1,
    expIntegralOne_two_rat_bounds.2⟩

end ConcreteEvaluations

end PaperLib.NumberTheory.ShimuraVariety.BhkryGreenHeight
