/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Sieve.Harman.HarmanSieveCore
public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic

/-!
# Dirichlet Polynomial Mean Values and Type I/II Estimates in Short Intervals

This module formalizes general analytic inputs for prime detection in short intervals
`(x - h, x]` and `(x - x^θ, x]` via Harman's sieve, proved entirely under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Heath-Brown Identity**: Decomposition of the von Mangoldt function `Λ(n)` into
   multilinear Dirichlet convolutions of `log`, `ζ`, and the truncated Möbius function `M_z`
   for all `n ≤ z^k`.
2. **Dirichlet Polynomial Mean-Value and Large-Value Bounds**: Exact `L²` mean-value
   identity on `[-T, T]`, unconditional continuous and discrete mean-value bounds (via a
   Gallagher/Sobolev inequality on well-spaced sets), large-value frequency bounds, bilinear
   Cauchy-Schwarz integral estimates, and interfaces for Huxley large-value and Watt
   fourth-moment bounds.
3. **Short-Interval Type I / Type II Verification and Sieve Integration**: Exact divisor counts
   and Type I distribution bounds for `WeightedSet`s supported on general half-open intervals
   `(x - h, x]` and short intervals `(x - x^θ, x]`, arbitrary-`θ` Type I, MVT Type II, extended
   Huxley Type II, and Watt admissibility range characterizations for `θ > 1/2`, and direct
   integration with `HarmanSieveCore.harman_fundamental_theorem_typeI_typeII`.

## Main definitions

- `PaperLib.NumberTheory.Sieve.Harman.ShortIntervalMeanValues.truncMoebius`, `hbRemainder`,
  `hbTerm`: truncated Möbius function and Heath-Brown decomposition terms.
- `PaperLib.NumberTheory.Sieve.Harman.ShortIntervalMeanValues.dirichletPoly`, `IsWellSpaced`,
  `largeValueSet`, `HasHuxleyLargeValueBound`, `HasWattMeanValueBound`: Dirichlet polynomials,
  large-value sets, and analytic mean-value/large-value interfaces.
- `PaperLib.NumberTheory.Sieve.Harman.ShortIntervalMeanValues.intervalWeightedSet`,
  `shortIntervalSet`, `longIntervalSet`, `shortIntervalWeightedSet`, `longIntervalWeightedSet`:
  integer sets and weighted sets for `(x - h, x]`, `(x - x^θ, x]`, and `(0, x]`.
- `PaperLib.NumberTheory.Sieve.Harman.ShortIntervalMeanValues.IsTypeIAdmissible`,
  `IsTypeIIMVTAdmissible`, `IsTypeIIExtendedAdmissible`, `IsWattAdmissible`: general Type I,
  Type II, and Watt admissibility predicates for arbitrary exponent `θ`.

## Main results

- `heath_brown_identity` and `heath_brown_weighted_sum`: Heath-Brown's decomposition of `Λ(n)`.
- `dirichletPoly_mean_value_exact`, `dirichletPoly_mean_value_bound`,
  `dirichletPoly_discrete_mean_value_bound`, `dirichletPoly_large_value_bound`, and
  `dirichletPoly_bilinear_integral_bound`: continuous, discrete, large-value, and bilinear bounds.
- `interval_hasTypeIBound`, `shortInterval_hasTypeIBound`, `shortInterval_typeI_typeII_ranges`,
  `interval_harman_sift_lower_bound`, and `shortInterval_harman_sift_lower_bound`: general
  interval Type I bounds, arbitrary-`θ` admissibility ranges, and Harman sieve lower bounds.

## References

* D. R. Heath-Brown, *Prime numbers in short intervals and a generalized Vaughan identity*,
  Canad. J. Math. **34** (1982), no. 6, 1365–1377.
* H. L. Montgomery, *Topics in Multiplicative Number Theory*, Lecture Notes in Math. **227**,
  Springer, 1971.
* P. X. Gallagher, *A large sieve density estimate near σ = 1*, Invent. Math. **11** (1970),
  329–339.
* G. Harman, *On the Distribution of αp Modulo One*, J. London Math. Soc. (2) **27** (1983), 9–18.
* R. C. Baker, G. Harman, and J. Pintz, *The difference between consecutive primes, II*,
  Proc. London Math. Soc. (3) **83** (2001), no. 3, 532–562.

## Tags

analytic number theory, Heath-Brown identity, Dirichlet polynomial, mean-value theorem,
large values, Harman sieve, Type I, Type II, short intervals
-/

public section

namespace PaperLib.NumberTheory.Sieve.Harman.ShortIntervalMeanValues

open scoped BigOperators ArithmeticFunction
open PaperLib.NumberTheory.Sieve.Harman.HarmanSieveCore

/-! ## Section 1: Heath-Brown Identity -/

/-- The Möbius function truncated at `z`: equals `μ(n)` for `n ≤ z` and `0` for `n > z`. -/
def truncMoebius (z : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun n => if n ≤ z then (ArithmeticFunction.moebius n : ℝ) else 0, by simp⟩

@[simp]
lemma truncMoebius_apply (z n : ℕ) :
    truncMoebius z n = if n ≤ z then (ArithmeticFunction.moebius n : ℝ) else 0 := by
  unfold truncMoebius
  rfl

/-- The Heath-Brown remainder `R_z = 1 - ζ * M_z` in the Dirichlet convolution ring. -/
def hbRemainder (z : ℕ) : ArithmeticFunction ℝ :=
  1 - (ArithmeticFunction.zeta : ArithmeticFunction ℝ) * truncMoebius z

/-- The `j`-th multilinear term in the Heath-Brown decomposition of `Λ`:
`(-1)^{j-1} * C(k, j) * (log * ζ^{j-1} * M_z^j)`. -/
noncomputable def hbTerm (k z j : ℕ) : ArithmeticFunction ℝ :=
  ((-1 : ℝ) ^ (j - 1) * (Nat.choose k j : ℝ)) •
    (ArithmeticFunction.log * (ArithmeticFunction.zeta : ArithmeticFunction ℝ) ^ (j - 1) *
      truncMoebius z ^ j)

/-- Definitional expansion of `hbRemainder`. -/
lemma hbRemainder_eq (z : ℕ) :
    hbRemainder z = 1 - (ArithmeticFunction.zeta : ArithmeticFunction ℝ) * truncMoebius z := by
  unfold hbRemainder
  rfl

/-- Definitional expansion of `hbTerm`. -/
lemma hbTerm_eq (k z j : ℕ) :
    hbTerm k z j =
      ((-1 : ℝ) ^ (j - 1) * (Nat.choose k j : ℝ)) •
        (ArithmeticFunction.log * (ArithmeticFunction.zeta : ArithmeticFunction ℝ) ^ (j - 1) *
          truncMoebius z ^ j) := by
  unfold hbTerm
  rfl

/-- For `n ≤ z`, the convolution `ζ * M_z` agrees with the Dirichlet identity `1`. -/
lemma zeta_mul_truncMoebius_eq_one_of_le (z : ℕ) {n : ℕ} (hn : n ≤ z) :
    ((ArithmeticFunction.zeta : ArithmeticFunction ℝ) * truncMoebius z) n =
      (1 : ArithmeticFunction ℝ) n := by
  have h : ((ArithmeticFunction.zeta : ArithmeticFunction ℝ) * truncMoebius z) n =
      ((ArithmeticFunction.zeta : ArithmeticFunction ℝ) *
        (ArithmeticFunction.moebius : ArithmeticFunction ℝ)) n := by
    rw [ArithmeticFunction.mul_apply, ArithmeticFunction.mul_apply]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [Nat.mem_divisorsAntidiagonal] at hx
    have hx2 : x.2 ≤ z :=
      (Nat.le_of_dvd (Nat.pos_of_ne_zero hx.2) ⟨x.1, by rw [mul_comm, hx.1]⟩).trans hn
    simp [truncMoebius_apply, hx2]
  rw [h]
  simp

/-- The Heath-Brown remainder `R_z = 1 - ζ * M_z` vanishes on all `n ≤ z`. -/
lemma hbRemainder_eq_zero_of_le (z : ℕ) {n : ℕ} (hn : n ≤ z) :
    hbRemainder z n = 0 := by
  simp [hbRemainder, zeta_mul_truncMoebius_eq_one_of_le z hn]

/-- The `k`-fold Dirichlet convolution power `R_z^k` vanishes on all `n ≤ z^k` for `k ≥ 1`. -/
lemma hbRemainder_pow_eq_zero_of_le (z : ℕ) {k : ℕ} (hk : 1 ≤ k) {n : ℕ} (hn : n ≤ z ^ k) :
    (hbRemainder z ^ k) n = 0 := by
  induction k, hk using Nat.le_induction generalizing n with
  | base =>
    simp only [pow_one] at hn ⊢
    exact hbRemainder_eq_zero_of_le z hn
  | succ k hk ih =>
    rw [pow_succ, ArithmeticFunction.mul_apply]
    apply Finset.sum_eq_zero
    intro x hx
    have hmul : x.1 * x.2 = n := (Nat.mem_divisorsAntidiagonal.mp hx).1
    by_cases h1 : x.1 ≤ z ^ k
    · rw [ih h1, zero_mul]
    · have h2 : x.2 ≤ z := by
        by_contra h2
        push Not at h1 h2
        have h3 : (z ^ k + 1) * (z + 1) ≤ x.1 * x.2 := Nat.mul_le_mul h1 h2
        have h4 : (z ^ k + 1) * (z + 1) = z ^ k * z + z ^ k + z + 1 := by ring
        rw [h4, hmul] at h3
        rw [pow_succ] at hn
        omega
      rw [hbRemainder_eq_zero_of_le z h2, mul_zero]

/-- Binomial expansion of `1 - (1 - ζ * M_z)^k` in the Dirichlet convolution ring. -/
lemma one_sub_hbRemainder_pow (z : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    (1 : ArithmeticFunction ℝ) - hbRemainder z ^ k =
      ∑ j ∈ Finset.Icc 1 k,
        ((-1 : ℝ) ^ (j - 1) * (Nat.choose k j : ℝ)) •
          (((ArithmeticFunction.zeta : ArithmeticFunction ℝ) * truncMoebius z) ^ j) := by
  set A : ArithmeticFunction ℝ := (ArithmeticFunction.zeta : ArithmeticFunction ℝ) * truncMoebius z
  have hhb : hbRemainder z ^ k =
      ∑ j ∈ Finset.range (k + 1), (-A) ^ j * (k.choose j : ArithmeticFunction ℝ) := by
    rw [hbRemainder, sub_eq_neg_add, add_pow]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [one_pow, mul_one, A]
  have hsplit : Finset.range (k + 1) = insert 0 (Finset.Icc 1 k) := by
    ext x
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  rw [hhb, hsplit, Finset.sum_insert (by simp)]
  simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, one_mul]
  rw [sub_add_cancel_left, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
  have hneg : ∀ m : ℕ, ((-1 : ℝ) ^ m) • A ^ j = (-1 : ArithmeticFunction ℝ) ^ m * A ^ j := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', pow_succ', mul_smul, neg_one_smul, ih]
      ring
  have hpow : (-1 : ArithmeticFunction ℝ) ^ j = -((-1 : ArithmeticFunction ℝ) ^ (j - 1)) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hj1
    rw [pow_succ, Nat.add_sub_cancel]
    ring
  have hnegA : (-A) ^ j = (-1 : ArithmeticFunction ℝ) ^ j * A ^ j := by
    rw [neg_eq_neg_one_mul A, mul_pow]
  rw [mul_comm ((-1 : ℝ) ^ (j - 1)), mul_smul, hneg, Nat.cast_smul_eq_nsmul ℝ, nsmul_eq_mul,
    hnegA, hpow]
  ring

/-- Algebraic Heath-Brown identity in `ArithmeticFunction ℝ` before truncation of `R_z^k`. -/
lemma vonMangoldt_sub_mul_hbRemainder_pow (z : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    ArithmeticFunction.vonMangoldt - ArithmeticFunction.vonMangoldt * hbRemainder z ^ k =
      ∑ j ∈ Finset.Icc 1 k, hbTerm k z j := by
  have h1 : ArithmeticFunction.vonMangoldt - ArithmeticFunction.vonMangoldt * hbRemainder z ^ k =
      ArithmeticFunction.vonMangoldt * (1 - hbRemainder z ^ k) := by
    rw [mul_sub, mul_one]
  rw [h1, one_sub_hbRemainder_pow z hk, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
  have hsmul : ∀ (c : ℝ) (f g : ArithmeticFunction ℝ), f * (c • g) = c • (f * g) := by
    intro c f g
    ext n
    simp [ArithmeticFunction.mul_apply, Finset.mul_sum]
  unfold hbTerm
  rw [hsmul, mul_pow]
  congr 1
  have hpow : (ArithmeticFunction.zeta : ArithmeticFunction ℝ) ^ j =
      (ArithmeticFunction.zeta : ArithmeticFunction ℝ) *
        (ArithmeticFunction.zeta : ArithmeticFunction ℝ) ^ (j - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hj1]
  rw [hpow, ← mul_assoc, ← mul_assoc, ArithmeticFunction.vonMangoldt_mul_zeta]

/-- **Heath-Brown Identity**: For every `k ≥ 1`, `z : ℕ`, and `n ≤ z^k`, the von Mangoldt
function decomposes into a finite alternating sum of multilinear Dirichlet convolutions
`log * ζ^{j-1} * M_z^j`. -/
theorem heath_brown_identity {k : ℕ} (hk : 1 ≤ k) (z : ℕ) {n : ℕ} (hn : n ≤ z ^ k) :
    ArithmeticFunction.vonMangoldt n =
      ∑ j ∈ Finset.Icc 1 k,
        (-1 : ℝ) ^ (j - 1) * (Nat.choose k j : ℝ) *
          (ArithmeticFunction.log * (ArithmeticFunction.zeta : ArithmeticFunction ℝ) ^ (j - 1) *
            truncMoebius z ^ j) n := by
  have h := congr_arg (fun f : ArithmeticFunction ℝ => f n)
    (vonMangoldt_sub_mul_hbRemainder_pow z hk)
  have hrem : (ArithmeticFunction.vonMangoldt * hbRemainder z ^ k) n = 0 := by
    rw [ArithmeticFunction.mul_apply]
    refine Finset.sum_eq_zero fun x hx => ?_
    rw [Nat.mem_divisorsAntidiagonal] at hx
    have hx2 : x.2 ≤ z ^ k :=
      le_trans (Nat.le_of_dvd (Nat.pos_of_ne_zero hx.2) ⟨x.1, by rw [mul_comm, hx.1]⟩) hn
    rw [hbRemainder_pow_eq_zero_of_le z hk hx2, mul_zero]
  simpa [hbTerm, hrem, smul_eq_mul] using h

/-- Weighted-sum form of the Heath-Brown identity over any finite set `S ⊆ [0, z^k]`. -/
theorem heath_brown_weighted_sum {k : ℕ} (hk : 1 ≤ k) (z : ℕ) (S : Finset ℕ)
    (hS : ∀ n ∈ S, n ≤ z ^ k) (f : ℕ → ℝ) :
    ∑ n ∈ S, ArithmeticFunction.vonMangoldt n * f n =
      ∑ j ∈ Finset.Icc 1 k,
        (-1 : ℝ) ^ (j - 1) * (Nat.choose k j : ℝ) *
          ∑ n ∈ S,
            (ArithmeticFunction.log * (ArithmeticFunction.zeta : ArithmeticFunction ℝ) ^ (j - 1) *
              truncMoebius z ^ j) n * f n := by
  calc
    ∑ n ∈ S, ArithmeticFunction.vonMangoldt n * f n
        = ∑ n ∈ S,
            (∑ j ∈ Finset.Icc 1 k,
              (-1 : ℝ) ^ (j - 1) * (Nat.choose k j : ℝ) *
                (ArithmeticFunction.log *
                  (ArithmeticFunction.zeta : ArithmeticFunction ℝ) ^ (j - 1) *
                  truncMoebius z ^ j) n) * f n := by
          refine Finset.sum_congr rfl fun n hn => ?_
          rw [heath_brown_identity hk z (hS n hn)]
    _ = ∑ n ∈ S, ∑ j ∈ Finset.Icc 1 k,
          (-1 : ℝ) ^ (j - 1) * (Nat.choose k j : ℝ) *
            ((ArithmeticFunction.log * (ArithmeticFunction.zeta : ArithmeticFunction ℝ) ^ (j - 1) *
              truncMoebius z ^ j) n * f n) := by
          refine Finset.sum_congr rfl fun n _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => ?_
          ring
    _ = ∑ j ∈ Finset.Icc 1 k, ∑ n ∈ S,
          (-1 : ℝ) ^ (j - 1) * (Nat.choose k j : ℝ) *
            ((ArithmeticFunction.log * (ArithmeticFunction.zeta : ArithmeticFunction ℝ) ^ (j - 1) *
              truncMoebius z ^ j) n * f n) := Finset.sum_comm
    _ = ∑ j ∈ Finset.Icc 1 k,
          (-1 : ℝ) ^ (j - 1) * (Nat.choose k j : ℝ) *
            ∑ n ∈ S,
              (ArithmeticFunction.log * (ArithmeticFunction.zeta : ArithmeticFunction ℝ) ^ (j - 1) *
                truncMoebius z ^ j) n * f n := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum]

/-- Bilinear factorization of each Heath-Brown term into `log * ζ^{j-1}` convolved with `M_z^j`. -/
lemma hbTerm_bilinear (k z j n : ℕ) :
    hbTerm k z j n =
      (-1 : ℝ) ^ (j - 1) * (Nat.choose k j : ℝ) *
        ∑ d ∈ n.divisorsAntidiagonal,
          (ArithmeticFunction.log *
            (ArithmeticFunction.zeta : ArithmeticFunction ℝ) ^ (j - 1)) d.1 *
            (truncMoebius z ^ j) d.2 := by
  unfold hbTerm
  rw [show ∀ (c : ℝ) (f : ArithmeticFunction ℝ), (c • f) n = c * f n from fun _ _ => rfl]
  rw [ArithmeticFunction.mul_apply]

/-! ## Section 2: Dirichlet Polynomial Mean-Value and Large-Value Bounds -/

/-- A Dirichlet polynomial `F(t) = ∑_{n ∈ S} a(n) * n^{-it}` evaluated on the vertical line
`s = it` via `exp(-i t log n)`. -/
noncomputable def dirichletPoly (a : ℕ → ℂ) (S : Finset ℕ) (t : ℝ) : ℂ :=
  ∑ n ∈ S, a n * Complex.exp (-Complex.I * (t : ℂ) * (Real.log (n : ℝ) : ℂ))

/-- Coefficient sequence for the derivative `F'(t)` of a Dirichlet polynomial. -/
noncomputable def dirichletPolyDerivCoeff (a : ℕ → ℂ) : ℕ → ℂ :=
  fun n => -Complex.I * (Real.log (n : ℝ) : ℂ) * a n

/-- Sum expansion of `dirichletPoly`. -/
lemma dirichletPoly_eq_sum (a : ℕ → ℂ) (S : Finset ℕ) (t : ℝ) :
    dirichletPoly a S t =
      ∑ n ∈ S, a n * Complex.exp (-Complex.I * (t : ℂ) * (Real.log (n : ℝ) : ℂ)) := by
  unfold dirichletPoly
  rfl

/-- Pointwise evaluation of `dirichletPolyDerivCoeff`. -/
lemma dirichletPolyDerivCoeff_apply (a : ℕ → ℂ) (n : ℕ) :
    dirichletPolyDerivCoeff a n = -Complex.I * (Real.log (n : ℝ) : ℂ) * a n := by
  unfold dirichletPolyDerivCoeff
  rfl

/-- Trivial `L^∞` triangle inequality bound for a Dirichlet polynomial. -/
lemma dirichletPoly_norm_le_sum (a : ℕ → ℂ) (S : Finset ℕ) (t : ℝ) :
    ‖dirichletPoly a S t‖ ≤ ∑ n ∈ S, ‖a n‖ := by
  unfold dirichletPoly
  refine (norm_sum_le _ _).trans_eq ?_
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [norm_mul]
  have h : -Complex.I * (t : ℂ) * (Real.log (n : ℝ) : ℂ) =
      ((-(t * Real.log (n : ℝ)) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [h, Complex.norm_exp_ofReal_mul_I, mul_one]

/-- Cauchy-Schwarz `L^∞` bound for a Dirichlet polynomial. -/
lemma dirichletPoly_norm_sq_le_card_mul_sum (a : ℕ → ℂ) (S : Finset ℕ) (t : ℝ) :
    ‖dirichletPoly a S t‖ ^ 2 ≤ (S.card : ℝ) * ∑ n ∈ S, ‖a n‖ ^ 2 := by
  calc
    ‖dirichletPoly a S t‖ ^ 2
        ≤ (∑ n ∈ S, ‖a n‖) ^ 2 := by
          gcongr
          exact dirichletPoly_norm_le_sum a S t
    _ = (∑ n ∈ S, (1 : ℝ) * ‖a n‖) ^ 2 := by simp
    _ ≤ (∑ _n ∈ S, (1 : ℝ) ^ 2) * ∑ n ∈ S, ‖a n‖ ^ 2 :=
          Finset.sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℝ)) (fun n => ‖a n‖)
    _ = (S.card : ℝ) * ∑ n ∈ S, ‖a n‖ ^ 2 := by simp

/-- Every Dirichlet polynomial is continuous in `t`. -/
lemma dirichletPoly_continuous (a : ℕ → ℂ) (S : Finset ℕ) :
    Continuous (dirichletPoly a S) := by
  unfold dirichletPoly
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact continuous_const
  | insert n s hns ih =>
    simp only [Finset.sum_insert hns]
    exact (continuous_const.mul
      (Complex.continuous_exp.comp
        ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const))).add ih

/-- The derivative of `dirichletPoly a S` at `t` is
`dirichletPoly (dirichletPolyDerivCoeff a) S t`. -/
lemma dirichletPoly_hasDerivAt (a : ℕ → ℂ) (S : Finset ℕ) (t : ℝ) :
    HasDerivAt (dirichletPoly a S) (dirichletPoly (dirichletPolyDerivCoeff a) S t) t := by
  unfold dirichletPoly dirichletPolyDerivCoeff
  apply HasDerivAt.fun_sum
  intro n _
  have h : HasDerivAt
      (fun z : ℂ => a n * Complex.exp (-Complex.I * z * (Real.log (n : ℝ) : ℂ)))
      (a n * (Complex.exp (-Complex.I * (t : ℂ) * (Real.log (n : ℝ) : ℂ)) *
        (-Complex.I * 1 * (Real.log (n : ℝ) : ℂ)))) (t : ℂ) :=
    ((((hasDerivAt_id (t : ℂ)).const_mul (-Complex.I)).mul_const
      (Real.log (n : ℝ) : ℂ)).cexp).const_mul (a n)
  convert h.comp_ofReal using 1
  ring

/-- Exact expansion of `‖dirichletPoly a S t‖^2` into diagonal and off-diagonal trigonometric
terms. -/
lemma dirichletPoly_normSq_eq (a : ℕ → ℂ) (S : Finset ℕ) (t : ℝ) :
    ‖dirichletPoly a S t‖ ^ 2 =
      (∑ n ∈ S, ‖a n‖ ^ 2) +
        ∑ m ∈ S, ∑ n ∈ S.erase m,
          ((a m * starRingEnd ℂ (a n)).re *
              Real.cos (t * (Real.log (n : ℝ) - Real.log (m : ℝ))) -
            (a m * starRingEnd ℂ (a n)).im *
              Real.sin (t * (Real.log (n : ℝ) - Real.log (m : ℝ)))) := by
  have hnorm (z : ℂ) : ‖z‖ ^ 2 = (z * starRingEnd ℂ z).re := by
    rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  rw [hnorm, dirichletPoly, map_sum, Finset.sum_mul_sum, Complex.re_sum]
  have hterm (m n : ℕ) :
      ((a m * Complex.exp (-Complex.I * (t : ℂ) * (Real.log (m : ℝ) : ℂ))) *
        starRingEnd ℂ (a n * Complex.exp (-Complex.I * (t : ℂ) * (Real.log (n : ℝ) : ℂ)))).re =
      (a m * starRingEnd ℂ (a n)).re * Real.cos (t * (Real.log (n : ℝ) - Real.log (m : ℝ))) -
        (a m * starRingEnd ℂ (a n)).im * Real.sin (t * (Real.log (n : ℝ) - Real.log (m : ℝ))) := by
    rw [map_mul, ← Complex.exp_conj]
    have hexp :
        Complex.exp (-Complex.I * (t : ℂ) * (Real.log (m : ℝ) : ℂ)) *
          Complex.exp (starRingEnd ℂ (-Complex.I * (t : ℂ) * (Real.log (n : ℝ) : ℂ))) =
        ↑(Real.cos (t * (Real.log (n : ℝ) - Real.log (m : ℝ)))) +
          ↑(Real.sin (t * (Real.log (n : ℝ) - Real.log (m : ℝ)))) * Complex.I := by
      rw [← Complex.exp_add]
      have harg :
          -Complex.I * (t : ℂ) * (Real.log (m : ℝ) : ℂ) +
            starRingEnd ℂ (-Complex.I * (t : ℂ) * (Real.log (n : ℝ) : ℂ)) =
          ((t * (Real.log (n : ℝ) - Real.log (m : ℝ)) : ℝ) : ℂ) * Complex.I := by
        simp only [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal, Complex.ofReal_mul,
          Complex.ofReal_sub]
        ring
      rw [harg, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
    have hmul :
        a m * Complex.exp (-Complex.I * (t : ℂ) * (Real.log (m : ℝ) : ℂ)) *
          (starRingEnd ℂ (a n) *
            Complex.exp (starRingEnd ℂ (-Complex.I * (t : ℂ) * (Real.log (n : ℝ) : ℂ)))) =
        (a m * starRingEnd ℂ (a n)) *
          (Complex.exp (-Complex.I * (t : ℂ) * (Real.log (m : ℝ) : ℂ)) *
            Complex.exp (starRingEnd ℂ (-Complex.I * (t : ℂ) * (Real.log (n : ℝ) : ℂ)))) := by
      ring
    rw [hmul, hexp]
    simp only [Complex.mul_re, Complex.add_re, Complex.add_im, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  calc
    ∑ m ∈ S, (∑ n ∈ S,
        a m * Complex.exp (-Complex.I * (t : ℂ) * (Real.log (m : ℝ) : ℂ)) *
          starRingEnd ℂ (a n * Complex.exp (-Complex.I * (t : ℂ) * (Real.log (n : ℝ) : ℂ)))).re
      = ∑ m ∈ S, ∑ n ∈ S,
          ((a m * starRingEnd ℂ (a n)).re *
              Real.cos (t * (Real.log (n : ℝ) - Real.log (m : ℝ))) -
            (a m * starRingEnd ℂ (a n)).im *
              Real.sin (t * (Real.log (n : ℝ) - Real.log (m : ℝ)))) := by
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [Complex.re_sum]
        exact Finset.sum_congr rfl fun n _ => hterm m n
    _ = ∑ m ∈ S, (‖a m‖ ^ 2 +
          ∑ n ∈ S.erase m,
            ((a m * starRingEnd ℂ (a n)).re *
                Real.cos (t * (Real.log (n : ℝ) - Real.log (m : ℝ))) -
              (a m * starRingEnd ℂ (a n)).im *
                Real.sin (t * (Real.log (n : ℝ) - Real.log (m : ℝ))))) := by
        refine Finset.sum_congr rfl fun m hm => ?_
        rw [← Finset.add_sum_erase _ _ hm]
        congr 1
        simp [sub_self, hnorm]
    _ = (∑ n ∈ S, ‖a n‖ ^ 2) +
          ∑ m ∈ S, ∑ n ∈ S.erase m,
            ((a m * starRingEnd ℂ (a n)).re *
                Real.cos (t * (Real.log (n : ℝ) - Real.log (m : ℝ))) -
              (a m * starRingEnd ℂ (a n)).im *
                Real.sin (t * (Real.log (n : ℝ) - Real.log (m : ℝ)))) := by
        rw [Finset.sum_add_distrib]

/-- Symmetric interval integral of `cos (α * t)` on `[-T, T]` for `α ≠ 0`. -/
lemma integral_cos_mul_symm {α : ℝ} (hα : α ≠ 0) (T : ℝ) :
    ∫ t in (-T)..T, Real.cos (t * α) = 2 * Real.sin (T * α) / α := by
  have hderiv : ∀ x ∈ Set.uIcc (-T) T,
      HasDerivAt (fun t => Real.sin (t * α) / α) (Real.cos (x * α)) x := by
    intro x _
    have h := (((hasDerivAt_id x).mul_const α).sin).div_const α
    simpa [hα] using h
  have hint : IntervalIntegrable (fun t => Real.cos (t * α)) MeasureTheory.volume (-T) T :=
    (Real.continuous_cos.comp (continuous_id.mul continuous_const)).intervalIntegrable (-T) T
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, neg_mul, Real.sin_neg]
  ring

/-- Symmetric interval integral of `sin (α * t)` on `[-T, T]` vanishes by oddness. -/
lemma integral_sin_mul_symm (α T : ℝ) :
    ∫ t in (-T)..T, Real.sin (t * α) = 0 := by
  by_cases hα : α = 0
  · subst hα
    simp
  · rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => -Real.cos (t * α) / α)]
    · rw [neg_mul, Real.cos_neg]
      ring
    · intro x _
      have h1 : HasDerivAt (fun t => t * α) (1 * α) x := (hasDerivAt_id x).mul_const α
      have h2 : HasDerivAt (fun t => -Real.cos (t * α) / α)
          (-(-Real.sin (x * α) * (1 * α)) / α) x :=
        (h1.cos.neg).div_const α
      refine h2.congr_deriv ?_
      field_simp
    · exact (Real.continuous_sin.comp (continuous_id.mul continuous_const)).intervalIntegrable _ _

/-- **Exact Mean-Value Identity for Dirichlet Polynomials**: For any finite set `S` of positive
integers and `T : ℝ`, the `L²` integral of `dirichletPoly a S` over `[-T, T]` equals the
diagonal `2T ∑ |a_n|²` plus an explicit off-diagonal sine sum. -/
theorem dirichletPoly_mean_value_exact (a : ℕ → ℂ) (S : Finset ℕ)
    (hS : ∀ n ∈ S, 0 < n) (T : ℝ) :
    ∫ t in (-T)..T, ‖dirichletPoly a S t‖ ^ 2 =
      2 * T * (∑ n ∈ S, ‖a n‖ ^ 2) +
        ∑ m ∈ S, ∑ n ∈ S.erase m,
          (a m * starRingEnd ℂ (a n)).re *
            (2 * Real.sin (T * (Real.log (n : ℝ) - Real.log (m : ℝ))) /
              (Real.log (n : ℝ) - Real.log (m : ℝ))) := by
  have integral_sum : ∀ (s : Finset ℕ) (f : ℕ → ℝ → ℝ),
      (∀ i ∈ s, Continuous (f i)) →
      ∫ t in (-T)..T, ∑ i ∈ s, f i t = ∑ i ∈ s, ∫ t in (-T)..T, f i t := by
    intro s f hf
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      have h1 : Continuous (f a) := hf a (Finset.mem_insert_self a s)
      have h2 : Continuous (fun t => ∑ i ∈ s, f i t) := by
        have := fun i hi => hf i (Finset.mem_insert_of_mem hi)
        fun_prop
      rw [intervalIntegral.integral_add
        (h1.intervalIntegrable _ _)
        (h2.intervalIntegrable _ _),
        ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]
  simp_rw [dirichletPoly_normSq_eq]
  rw [intervalIntegral.integral_add
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  rw [intervalIntegral.integral_const, smul_eq_mul]
  congr 1
  · ring
  · rw [integral_sum S _ (fun m _ => by fun_prop)]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [integral_sum (S.erase m) _ (fun n _ => by fun_prop)]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hnm : Real.log (n : ℝ) - Real.log (m : ℝ) ≠ 0 := by
      intro h
      have hlog : Real.log (n : ℝ) = Real.log (m : ℝ) := sub_eq_zero.mp h
      have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (hS n (Finset.mem_of_mem_erase hn))
      have hm0 : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (hS m hm)
      have heq : (n : ℝ) = (m : ℝ) := by
        rw [← Real.exp_log hn0, ← Real.exp_log hm0, hlog]
      exact (Finset.ne_of_mem_erase hn) (Nat.cast_injective heq)
    rw [intervalIntegral.integral_sub
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul,
      integral_cos_mul_symm hnm T,
      integral_sin_mul_symm _ T,
      mul_zero, sub_zero]

/-- Logarithmic separation bound: for `1 ≤ m < n ≤ N`, `(n - m) / N ≤ log n - log m`. -/
lemma log_sub_ge_div_max {m n N : ℕ} (hm : 1 ≤ m) (hmn : m < n) (hn : n ≤ N) :
    ((n : ℝ) - (m : ℝ)) / (N : ℝ) ≤ Real.log (n : ℝ) - Real.log (m : ℝ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hmn' : (m : ℝ) < (n : ℝ) := by exact_mod_cast hmn
  have hnN' : (n : ℝ) ≤ (N : ℝ) := by exact_mod_cast hn
  have h1 : Real.log ((m : ℝ) / (n : ℝ)) ≤ (m : ℝ) / (n : ℝ) - 1 :=
    Real.log_le_sub_one_of_pos (div_pos hm_pos hn_pos)
  rw [Real.log_div hm_pos.ne' hn_pos.ne'] at h1
  have h2 : ((n : ℝ) - (m : ℝ)) / (n : ℝ) ≤ Real.log (n : ℝ) - Real.log (m : ℝ) := by
    rw [sub_div, div_self hn_pos.ne']
    linarith
  exact le_trans (div_le_div_of_nonneg_left (sub_nonneg.mpr hmn'.le) hn_pos hnN') h2

/-- Upper bound for the `N`-th harmonic number: `∑_{k=1}^N 1/k ≤ 1 + log N` for `N ≥ 1`. -/
lemma harmonic_sum_le {N : ℕ} (hN : 1 ≤ N) :
    ∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / (k : ℝ) ≤ 1 + Real.log (N : ℝ) := by
  induction N, hN using Nat.le_induction with
  | base =>
    simp
  | succ N hN ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    have hlog := log_sub_ge_div_max hN (Nat.lt_succ_self N) (le_refl (N + 1))
    have hsub : ((N + 1 : ℕ) : ℝ) - (N : ℝ) = 1 := by push_cast; ring
    rw [hsub] at hlog
    linarith

/-- Reciprocal distance sum bound over `S.erase m` for `S ⊆ [1, N]`. -/
lemma sum_inv_abs_sub_le {N : ℕ} (hN : 1 ≤ N) {S : Finset ℕ} (hS : S ⊆ Finset.Icc 1 N)
    {m : ℕ} (hm : m ∈ S) :
    ∑ n ∈ S.erase m, (1 : ℝ) / |(n : ℝ) - (m : ℝ)| ≤ 2 * (1 + Real.log (N : ℝ)) := by
  have h1 : ∑ n ∈ (S.erase m).filter (· < m), (1 : ℝ) / |(n : ℝ) - (m : ℝ)| ≤
      ∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / (k : ℝ) := by
    calc ∑ n ∈ (S.erase m).filter (· < m), (1 : ℝ) / |(n : ℝ) - (m : ℝ)|
        = ∑ n ∈ (S.erase m).filter (· < m), (1 : ℝ) / ((m - n : ℕ) : ℝ) := by
          refine Finset.sum_congr rfl fun n hn => ?_
          simp only [Finset.mem_filter] at hn
          have hlt : (n : ℝ) < (m : ℝ) := Nat.cast_lt.mpr hn.2
          rw [abs_of_neg (sub_neg.mpr hlt), neg_sub, Nat.cast_sub hn.2.le]
      _ = ∑ k ∈ ((S.erase m).filter (· < m)).image (fun n => m - n), (1 : ℝ) / (k : ℝ) := by
          symm
          exact Finset.sum_image fun a ha b hb hab => by
            simp only [Finset.mem_coe, Finset.mem_filter] at ha hb
            omega
      _ ≤ ∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / (k : ℝ) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun k _ _ => by positivity)
          intro k hk
          simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_erase] at hk
          rcases hk with ⟨n, ⟨⟨_, _⟩, hnm⟩, rfl⟩
          have hmN : m ≤ N := (Finset.mem_Icc.mp (hS hm)).2
          exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have h2 : ∑ n ∈ (S.erase m).filter (fun n => ¬ n < m), (1 : ℝ) / |(n : ℝ) - (m : ℝ)| ≤
      ∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / (k : ℝ) := by
    calc ∑ n ∈ (S.erase m).filter (fun n => ¬ n < m), (1 : ℝ) / |(n : ℝ) - (m : ℝ)|
        = ∑ n ∈ (S.erase m).filter (fun n => ¬ n < m), (1 : ℝ) / ((n - m : ℕ) : ℝ) := by
          refine Finset.sum_congr rfl fun n hn => ?_
          simp only [Finset.mem_filter, Finset.mem_erase] at hn
          have hmn : m < n := by omega
          have hlt : (m : ℝ) < (n : ℝ) := Nat.cast_lt.mpr hmn
          rw [abs_of_pos (sub_pos.mpr hlt), Nat.cast_sub hmn.le]
      _ = ∑ k ∈ ((S.erase m).filter (fun n => ¬ n < m)).image (fun n => n - m),
            (1 : ℝ) / (k : ℝ) := by
          symm
          exact Finset.sum_image fun a ha b hb hab => by
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_erase] at ha hb
            omega
      _ ≤ ∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / (k : ℝ) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun k _ _ => by positivity)
          intro k hk
          simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_erase] at hk
          rcases hk with ⟨n, ⟨⟨hne, hnS⟩, hnm⟩, rfl⟩
          have hnN : n ≤ N := (Finset.mem_Icc.mp (hS hnS)).2
          exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  rw [← Finset.sum_filter_add_sum_filter_not (S.erase m) (· < m)]
  linarith [harmonic_sum_le hN]

/-- **Continuous Mean-Value Bound for Dirichlet Polynomials**: For `S ⊆ [1, N]` (`N ≥ 1`)
and `T ≥ 0`, the `L²` integral of `dirichletPoly a S` over `[-T, T]` is bounded by
`(2T + 4N(1 + log N)) * ∑_{n ∈ S} |a_n|²`. -/
theorem dirichletPoly_mean_value_bound (a : ℕ → ℂ) {N : ℕ} (hN : 1 ≤ N)
    {S : Finset ℕ} (hS : S ⊆ Finset.Icc 1 N) {T : ℝ} (_hT : 0 ≤ T) :
    ∫ t in (-T)..T, ‖dirichletPoly a S t‖ ^ 2 ≤
      (2 * T + 4 * (N : ℝ) * (1 + Real.log (N : ℝ))) * ∑ n ∈ S, ‖a n‖ ^ 2 := by
  have hSpos : ∀ n ∈ S, 0 < n := fun n hn =>
    lt_of_lt_of_le Nat.zero_lt_one (Finset.mem_Icc.mp (hS hn)).1
  have hNpos : (0 : ℝ) < (N : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hN)
  rw [dirichletPoly_mean_value_exact a S hSpos T]
  have hterm : ∀ m ∈ S, ∀ n ∈ S.erase m,
      (a m * starRingEnd ℂ (a n)).re *
        (2 * Real.sin (T * (Real.log (n : ℝ) - Real.log (m : ℝ))) /
          (Real.log (n : ℝ) - Real.log (m : ℝ))) ≤
        (N : ℝ) * (‖a m‖ ^ 2 * ((1 : ℝ) / |(n : ℝ) - (m : ℝ)|)) +
          (N : ℝ) * (‖a n‖ ^ 2 * ((1 : ℝ) / |(m : ℝ) - (n : ℝ)|)) := by
    intro m hm n hn
    have hnS : n ∈ S := Finset.mem_of_mem_erase hn
    have hnm : n ≠ m := Finset.ne_of_mem_erase hn
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp (hS hm)).1
    have hmN : m ≤ N := (Finset.mem_Icc.mp (hS hm)).2
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp (hS hnS)).1
    have hnN : n ≤ N := (Finset.mem_Icc.mp (hS hnS)).2
    have hdist_pos : (0 : ℝ) < |(n : ℝ) - (m : ℝ)| :=
      abs_pos.mpr (sub_ne_zero.mpr (Nat.cast_injective.ne hnm))
    have hlog_lb : |(n : ℝ) - (m : ℝ)| / (N : ℝ) ≤ |Real.log (n : ℝ) - Real.log (m : ℝ)| := by
      rcases lt_or_gt_of_ne hnm with hlt | hgt
      · have h := log_sub_ge_div_max hn1 hlt hmN
        have h1 : (0 : ℝ) < (m : ℝ) - (n : ℝ) := sub_pos.mpr (Nat.cast_lt.mpr hlt)
        have h2 : (0 : ℝ) < Real.log (m : ℝ) - Real.log (n : ℝ) :=
          lt_of_lt_of_le (div_pos h1 hNpos) h
        rw [abs_sub_comm (n : ℝ) (m : ℝ), abs_of_pos h1,
          abs_sub_comm (Real.log (n : ℝ)) (Real.log (m : ℝ)), abs_of_pos h2]
        exact h
      · have h := log_sub_ge_div_max hm1 hgt hnN
        have h1 : (0 : ℝ) < (n : ℝ) - (m : ℝ) := sub_pos.mpr (Nat.cast_lt.mpr hgt)
        have h2 : (0 : ℝ) < Real.log (n : ℝ) - Real.log (m : ℝ) :=
          lt_of_lt_of_le (div_pos h1 hNpos) h
        rw [abs_of_pos h1, abs_of_pos h2]
        exact h
    calc (a m * starRingEnd ℂ (a n)).re *
          (2 * Real.sin (T * (Real.log (n : ℝ) - Real.log (m : ℝ))) /
            (Real.log (n : ℝ) - Real.log (m : ℝ)))
        ≤ |(a m * starRingEnd ℂ (a n)).re *
            (2 * Real.sin (T * (Real.log (n : ℝ) - Real.log (m : ℝ))) /
              (Real.log (n : ℝ) - Real.log (m : ℝ)))| := le_abs_self _
      _ = |(a m * starRingEnd ℂ (a n)).re| *
            (2 * |Real.sin (T * (Real.log (n : ℝ) - Real.log (m : ℝ)))| /
              |Real.log (n : ℝ) - Real.log (m : ℝ)|) := by
            rw [abs_mul, abs_div, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      _ ≤ (‖a m‖ * ‖a n‖) * (2 / |Real.log (n : ℝ) - Real.log (m : ℝ)|) := by
            gcongr
            · calc |(a m * starRingEnd ℂ (a n)).re|
                  ≤ ‖a m * starRingEnd ℂ (a n)‖ := Complex.abs_re_le_norm _
                _ = ‖a m‖ * ‖a n‖ := by rw [norm_mul, Complex.norm_conj]
            · exact mul_le_of_le_one_right (by norm_num) (Real.abs_sin_le_one _)
      _ ≤ (‖a m‖ * ‖a n‖) * (2 / (|(n : ℝ) - (m : ℝ)| / (N : ℝ))) := by
            gcongr
      _ = (2 * ‖a m‖ * ‖a n‖) * ((N : ℝ) / |(n : ℝ) - (m : ℝ)|) := by
            rw [div_div_eq_mul_div]; ring
      _ ≤ (‖a m‖ ^ 2 + ‖a n‖ ^ 2) * ((N : ℝ) / |(n : ℝ) - (m : ℝ)|) := by
            gcongr
            nlinarith [sq_nonneg (‖a m‖ - ‖a n‖)]
      _ = (N : ℝ) * (‖a m‖ ^ 2 * ((1 : ℝ) / |(n : ℝ) - (m : ℝ)|)) +
            (N : ℝ) * (‖a n‖ ^ 2 * ((1 : ℝ) / |(m : ℝ) - (n : ℝ)|)) := by
            rw [abs_sub_comm (m : ℝ) (n : ℝ)]; ring
  have hfilt : ∀ m, S.filter (fun n => n ≠ m) = S.erase m := by
    intro m; ext n; simp [and_comm]
  have hswap : ∀ f : ℕ → ℕ → ℝ,
      ∑ m ∈ S, ∑ n ∈ S.erase m, f m n = ∑ n ∈ S, ∑ m ∈ S.erase n, f m n := by
    intro f
    calc ∑ m ∈ S, ∑ n ∈ S.erase m, f m n
        = ∑ m ∈ S, ∑ n ∈ S, if n ≠ m then f m n else 0 := by
            refine Finset.sum_congr rfl fun m _ => ?_
            rw [← hfilt m, Finset.sum_filter]
      _ = ∑ n ∈ S, ∑ m ∈ S, if n ≠ m then f m n else 0 := Finset.sum_comm
      _ = ∑ n ∈ S, ∑ m ∈ S.erase n, f m n := by
            refine Finset.sum_congr rfl fun n _ => ?_
            rw [← hfilt n, Finset.sum_filter]
            refine Finset.sum_congr rfl fun m _ => ?_
            simp [ne_comm]
  have hsum1 : ∑ m ∈ S, ∑ n ∈ S.erase m,
      (N : ℝ) * (‖a m‖ ^ 2 * ((1 : ℝ) / |(n : ℝ) - (m : ℝ)|)) ≤
      2 * (N : ℝ) * (1 + Real.log (N : ℝ)) * ∑ m ∈ S, ‖a m‖ ^ 2 := by
    calc ∑ m ∈ S, ∑ n ∈ S.erase m,
          (N : ℝ) * (‖a m‖ ^ 2 * ((1 : ℝ) / |(n : ℝ) - (m : ℝ)|))
        = (N : ℝ) * ∑ m ∈ S, ‖a m‖ ^ 2 * ∑ n ∈ S.erase m, (1 : ℝ) / |(n : ℝ) - (m : ℝ)| := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun m _ => ?_
            rw [← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ (N : ℝ) * ∑ m ∈ S, ‖a m‖ ^ 2 * (2 * (1 + Real.log (N : ℝ))) := by
            gcongr with m hm
            exact sum_inv_abs_sub_le hN hS hm
      _ = 2 * (N : ℝ) * (1 + Real.log (N : ℝ)) * ∑ m ∈ S, ‖a m‖ ^ 2 := by
            rw [← Finset.sum_mul]; ring
  have hoff : ∑ m ∈ S, ∑ n ∈ S.erase m,
      (a m * starRingEnd ℂ (a n)).re *
        (2 * Real.sin (T * (Real.log (n : ℝ) - Real.log (m : ℝ))) /
          (Real.log (n : ℝ) - Real.log (m : ℝ))) ≤
      4 * (N : ℝ) * (1 + Real.log (N : ℝ)) * ∑ n ∈ S, ‖a n‖ ^ 2 := by
    calc ∑ m ∈ S, ∑ n ∈ S.erase m,
          (a m * starRingEnd ℂ (a n)).re *
            (2 * Real.sin (T * (Real.log (n : ℝ) - Real.log (m : ℝ))) /
              (Real.log (n : ℝ) - Real.log (m : ℝ)))
        ≤ ∑ m ∈ S, ∑ n ∈ S.erase m,
            ((N : ℝ) * (‖a m‖ ^ 2 * ((1 : ℝ) / |(n : ℝ) - (m : ℝ)|)) +
              (N : ℝ) * (‖a n‖ ^ 2 * ((1 : ℝ) / |(m : ℝ) - (n : ℝ)|))) :=
            Finset.sum_le_sum fun m hm => Finset.sum_le_sum fun n hn => hterm m hm n hn
      _ = (∑ m ∈ S, ∑ n ∈ S.erase m,
            (N : ℝ) * (‖a m‖ ^ 2 * ((1 : ℝ) / |(n : ℝ) - (m : ℝ)|))) +
          (∑ m ∈ S, ∑ n ∈ S.erase m,
            (N : ℝ) * (‖a n‖ ^ 2 * ((1 : ℝ) / |(m : ℝ) - (n : ℝ)|))) := by
            simp_rw [Finset.sum_add_distrib]
      _ = 2 * ∑ m ∈ S, ∑ n ∈ S.erase m,
            (N : ℝ) * (‖a m‖ ^ 2 * ((1 : ℝ) / |(n : ℝ) - (m : ℝ)|)) := by
            rw [hswap (fun m n => (N : ℝ) * (‖a n‖ ^ 2 * ((1 : ℝ) / |(m : ℝ) - (n : ℝ)|)))]
            ring
      _ ≤ 2 * (2 * (N : ℝ) * (1 + Real.log (N : ℝ)) * ∑ m ∈ S, ‖a m‖ ^ 2) := by
            gcongr
      _ = 4 * (N : ℝ) * (1 + Real.log (N : ℝ)) * ∑ n ∈ S, ‖a n‖ ^ 2 := by ring
  linarith

/-- **Gallagher / Sobolev `L²` Inequality**: Pointwise squared norm of a `C¹` function is
controlled by local `L²` averages of the function and its derivative. -/
lemma sobolev_pointwise_sq_le_integral {f f' : ℝ → ℂ}
    (hderiv : ∀ t, HasDerivAt f (f' t) t) (hcont : Continuous f')
    (t₀ : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ‖f t₀‖ ^ 2 ≤
      (2 / δ) * (∫ t in (t₀ - δ / 2)..(t₀ + δ / 2), ‖f t‖ ^ 2) +
        2 * δ * (∫ t in (t₀ - δ / 2)..(t₀ + δ / 2), ‖f' t‖ ^ 2) := by
  have hf_cont : Continuous f :=
    continuous_iff_continuousAt.mpr fun t => (hderiv t).continuousAt
  set a : ℝ := t₀ - δ / 2
  set b : ℝ := t₀ + δ / 2
  have hab : a ≤ b := by dsimp only [a, b]; linarith
  have hba : b - a = δ := by dsimp only [a, b]; ring
  have hat₀ : a ≤ t₀ := by dsimp only [a]; linarith
  have ht₀b : t₀ ≤ b := by dsimp only [b]; linarith
  have hmono : ∀ {u₁ u₂ : ℝ}, a ≤ u₁ → u₁ ≤ u₂ → u₂ ≤ b →
      ∫ u in u₁..u₂, ‖f' u‖ ≤ ∫ u in a..b, ‖f' u‖ := by
    intro u₁ u₂ hu₁ h12 hu₂
    have hnn1 : 0 ≤ ∫ u in a..u₁, ‖f' u‖ :=
      intervalIntegral.integral_nonneg hu₁ fun _ _ => norm_nonneg _
    have hnn2 : 0 ≤ ∫ u in u₂..b, ‖f' u‖ :=
      intervalIntegral.integral_nonneg hu₂ fun _ _ => norm_nonneg _
    have hsplit1 : (∫ u in a..u₁, ‖f' u‖) + (∫ u in u₁..u₂, ‖f' u‖) = ∫ u in a..u₂, ‖f' u‖ :=
      intervalIntegral.integral_add_adjacent_intervals
        (hcont.norm.intervalIntegrable _ _) (hcont.norm.intervalIntegrable _ _)
    have hsplit2 : (∫ u in a..u₂, ‖f' u‖) + (∫ u in u₂..b, ‖f' u‖) = ∫ u in a..b, ‖f' u‖ :=
      intervalIntegral.integral_add_adjacent_intervals
        (hcont.norm.intervalIntegrable _ _) (hcont.norm.intervalIntegrable _ _)
    linarith
  set I₁ : ℝ := ∫ u in a..b, ‖f' u‖
  set I₂ : ℝ := ∫ u in a..b, ‖f' u‖ ^ 2
  have hcs : I₁ ^ 2 ≤ δ * I₂ := by
    set c : ℝ := I₁ / δ
    have hnn : 0 ≤ ∫ u in a..b, (‖f' u‖ - c) ^ 2 :=
      intervalIntegral.integral_nonneg hab fun _ _ => sq_nonneg _
    have hexp : (fun u => (‖f' u‖ - c) ^ 2) = fun u => ‖f' u‖ ^ 2 - (2 * c) * ‖f' u‖ + c ^ 2 := by
      funext u; ring
    rw [hexp] at hnn
    have hint1 : IntervalIntegrable (fun u => ‖f' u‖ ^ 2) MeasureTheory.volume a b :=
      (hcont.norm.pow 2).intervalIntegrable _ _
    have hint2 : IntervalIntegrable (fun u => (2 * c) * ‖f' u‖) MeasureTheory.volume a b :=
      (continuous_const.mul hcont.norm).intervalIntegrable _ _
    have hint3 : IntervalIntegrable (fun _ : ℝ => c ^ 2) MeasureTheory.volume a b :=
      continuous_const.intervalIntegrable _ _
    rw [intervalIntegral.integral_add (hint1.sub hint2) hint3,
      intervalIntegral.integral_sub hint1 hint2,
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const, smul_eq_mul, hba] at hnn
    have hmul : 0 ≤ δ * (I₂ - 2 * c * I₁ + δ * c ^ 2) := mul_nonneg (le_of_lt hδ) hnn
    have hsimp : δ * (I₂ - 2 * c * I₁ + δ * c ^ 2) = δ * I₂ - I₁ ^ 2 := by
      dsimp only [c]
      have hδ0 : δ ≠ 0 := ne_of_gt hδ
      field_simp [hδ0]
      ring
    linarith
  have hpt : ∀ t ∈ Set.Icc a b, ‖f t₀‖ ^ 2 ≤ 2 * ‖f t‖ ^ 2 + 2 * δ * I₂ := by
    intro t ht
    have hftc : ∫ u in t₀..t, f' u = f t - f t₀ :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun u _ => hderiv u) (hcont.intervalIntegrable _ _)
    have hnorm_le : ‖f t₀‖ ≤ ‖f t‖ + ‖∫ u in t₀..t, f' u‖ := by
      have hsub : f t₀ = f t - ∫ u in t₀..t, f' u := by
        rw [hftc]; abel
      rw [hsub]
      exact norm_sub_le _ _
    have hint_norm : ‖∫ u in t₀..t, f' u‖ ≤ I₁ := by
      rcases le_total t₀ t with hle | hle
      · exact (intervalIntegral.norm_integral_le_integral_norm hle).trans
          (hmono hat₀ hle ht.2)
      · rw [intervalIntegral.integral_symm, norm_neg]
        exact (intervalIntegral.norm_integral_le_integral_norm hle).trans
          (hmono ht.1 hle ht₀b)
    have hsum : ‖f t₀‖ ≤ ‖f t‖ + I₁ := by linarith
    have hsq : ‖f t₀‖ ^ 2 ≤ (‖f t‖ + I₁) ^ 2 := by
      nlinarith [norm_nonneg (f t₀)]
    nlinarith [sq_nonneg (‖f t‖ - I₁), hcs]
  have hint_f : IntervalIntegrable (fun t => 2 * ‖f t‖ ^ 2) MeasureTheory.volume a b :=
    (continuous_const.mul (hf_cont.norm.pow 2)).intervalIntegrable _ _
  have hint_c : IntervalIntegrable (fun _ : ℝ => 2 * δ * I₂) MeasureTheory.volume a b :=
    continuous_const.intervalIntegrable _ _
  have hint_le : ∫ _ in a..b, ‖f t₀‖ ^ 2 ≤ ∫ t in a..b, (2 * ‖f t‖ ^ 2 + 2 * δ * I₂) :=
    intervalIntegral.integral_mono_on hab
      (continuous_const.intervalIntegrable _ _) (hint_f.add hint_c) hpt
  rw [intervalIntegral.integral_const, smul_eq_mul, hba,
    intervalIntegral.integral_add hint_f hint_c,
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const, smul_eq_mul, hba] at hint_le
  have hdiv : ‖f t₀‖ ^ 2 ≤ (2 * (∫ t in a..b, ‖f t‖ ^ 2) + δ * (2 * δ * I₂)) / δ :=
    (le_div_iff₀' hδ).mpr hint_le
  have heq : (2 * (∫ t in a..b, ‖f t‖ ^ 2) + δ * (2 * δ * I₂)) / δ =
      (2 / δ) * (∫ t in a..b, ‖f t‖ ^ 2) + 2 * δ * I₂ := by
    have hδ0 : δ ≠ 0 := ne_of_gt hδ
    rw [add_div, mul_div_cancel_left₀ _ hδ0, mul_div_right_comm]
  rwa [heq] at hdiv

/-- A finite set of real points is `δ`-well-spaced if distinct points are at distance `≥ δ`. -/
def IsWellSpaced (δ : ℝ) (Tset : Finset ℝ) : Prop :=
  ∀ t₁ ∈ Tset, ∀ t₂ ∈ Tset, t₁ ≠ t₂ → δ ≤ |t₁ - t₂|

/-- The large-value subset of `Tset` where `‖dirichletPoly a S t‖ ≥ V`. -/
noncomputable def largeValueSet (a : ℕ → ℂ) (S : Finset ℕ) (Tset : Finset ℝ) (V : ℝ) :
    Finset ℝ :=
  Tset.filter (fun t => V ≤ ‖dirichletPoly a S t‖)

/-- Characterization of `IsWellSpaced δ Tset`. -/
lemma isWellSpaced_iff (δ : ℝ) (Tset : Finset ℝ) :
    IsWellSpaced δ Tset ↔ ∀ t₁ ∈ Tset, ∀ t₂ ∈ Tset, t₁ ≠ t₂ → δ ≤ |t₁ - t₂| := by
  unfold IsWellSpaced
  rfl

/-- Filter characterization of `largeValueSet`. -/
lemma largeValueSet_eq_filter (a : ℕ → ℂ) (S : Finset ℕ) (Tset : Finset ℝ) (V : ℝ) :
    largeValueSet a S Tset V = Tset.filter (fun t => V ≤ ‖dirichletPoly a S t‖) := by
  unfold largeValueSet
  rfl

/-- Membership characterization for `largeValueSet`. -/
lemma mem_largeValueSet {a : ℕ → ℂ} {S : Finset ℕ} {Tset : Finset ℝ} {V t : ℝ} :
    t ∈ largeValueSet a S Tset V ↔ t ∈ Tset ∧ V ≤ ‖dirichletPoly a S t‖ := by
  rw [largeValueSet_eq_filter, Finset.mem_filter]

/-- Sum of integrals of a nonnegative continuous function over disjoint half-intervals
centered at `1`-well-spaced points in `[-T, T]` is bounded by the integral over
`[-(T + 1/2), T + 1/2]`. -/
lemma sum_integral_unit_intervals_le {g : ℝ → ℝ} (hg_cont : Continuous g)
    (hg_nonneg : ∀ t, 0 ≤ g t) {T : ℝ} (hT : 0 ≤ T)
    {Tset : Finset ℝ} (hws : IsWellSpaced 1 Tset) (hsub : ∀ t ∈ Tset, |t| ≤ T) :
    ∑ t₀ ∈ Tset, ∫ t in (t₀ - 1 / 2)..(t₀ + 1 / 2), g t ≤
      ∫ t in (-(T + 1 / 2))..(T + 1 / 2), g t := by
  have hgen : ∀ (n : ℕ) (S : Finset ℝ) (a b : ℝ), S.card = n → a ≤ b → IsWellSpaced 1 S →
      (∀ t ∈ S, a ≤ t - 1 / 2 ∧ t + 1 / 2 ≤ b) →
      ∑ t₀ ∈ S, ∫ t in (t₀ - 1 / 2)..(t₀ + 1 / 2), g t ≤ ∫ t in a..b, g t := by
    intro n
    induction n with
    | zero =>
      intro S a b hcard hab _ _
      rw [Finset.card_eq_zero.mp hcard, Finset.sum_empty]
      exact intervalIntegral.integral_nonneg hab (fun t _ => hg_nonneg t)
    | succ n ih =>
      intro S a b hcard hab hwsS hsubS
      have hne : S.Nonempty := Finset.card_pos.mp (by omega)
      set m := S.max' hne
      have hm : m ∈ S := Finset.max'_mem S hne
      have hm_bounds := hsubS m hm
      have hcard' : (S.erase m).card = n := by
        rw [Finset.card_erase_of_mem hm, hcard]; omega
      have hws' : IsWellSpaced 1 (S.erase m) := by
        intro t₁ ht₁ t₂ ht₂ hne'
        exact hwsS t₁ (Finset.mem_of_mem_erase ht₁) t₂ (Finset.mem_of_mem_erase ht₂) hne'
      have hsub' : ∀ t ∈ S.erase m, a ≤ t - 1 / 2 ∧ t + 1 / 2 ≤ m - 1 / 2 := by
        intro t ht
        have htS : t ∈ S := Finset.mem_of_mem_erase ht
        have htm : t ≠ m := Finset.ne_of_mem_erase ht
        have hle : t ≤ m := Finset.le_max' S t htS
        have hdist : 1 ≤ |t - m| := hwsS t htS m hm htm
        rw [abs_of_nonpos (by linarith)] at hdist
        exact ⟨(hsubS t htS).1, by linarith⟩
      have h_ih := ih (S.erase m) a (m - 1 / 2) hcard' hm_bounds.1 hws' hsub'
      rw [← Finset.add_sum_erase S _ hm]
      have h_adj1 :
          (∫ t in a..(m - 1 / 2), g t) + (∫ t in (m - 1 / 2)..(m + 1 / 2), g t) =
            ∫ t in a..(m + 1 / 2), g t :=
        intervalIntegral.integral_add_adjacent_intervals
          (hg_cont.intervalIntegrable _ _) (hg_cont.intervalIntegrable _ _)
      have h_adj2 :
          (∫ t in a..(m + 1 / 2), g t) + (∫ t in (m + 1 / 2)..b, g t) =
            ∫ t in a..b, g t :=
        intervalIntegral.integral_add_adjacent_intervals
          (hg_cont.intervalIntegrable _ _) (hg_cont.intervalIntegrable _ _)
      have h_rem : 0 ≤ ∫ t in (m + 1 / 2)..b, g t :=
        intervalIntegral.integral_nonneg hm_bounds.2 (fun t _ => hg_nonneg t)
      linarith
  refine hgen Tset.card Tset (-(T + 1 / 2)) (T + 1 / 2) rfl (by linarith) hws ?_
  intro t ht
  have habs := abs_le.mp (hsub t ht)
  constructor <;> linarith

/-- **Discrete Mean-Value Bound for Dirichlet Polynomials**: For any `1`-well-spaced set
`Tset ⊆ [-T, T]` and `S ⊆ [1, N]`, the discrete `L²` sum of `dirichletPoly a S` is bounded
in terms of `N`, `T`, and `∑ |a_n|²`. -/
theorem dirichletPoly_discrete_mean_value_bound (a : ℕ → ℂ) {N : ℕ} (hN : 1 ≤ N)
    {S : Finset ℕ} (hS : S ⊆ Finset.Icc 1 N) {T : ℝ} (hT : 0 ≤ T)
    {Tset : Finset ℝ} (hws : IsWellSpaced 1 Tset) (hsub : ∀ t ∈ Tset, |t| ≤ T) :
    ∑ t ∈ Tset, ‖dirichletPoly a S t‖ ^ 2 ≤
      2 * (1 + (Real.log (N : ℝ)) ^ 2) *
        (2 * T + 1 + 4 * (N : ℝ) * (1 + Real.log (N : ℝ))) *
          ∑ n ∈ S, ‖a n‖ ^ 2 := by
  have h1 : ∑ t₀ ∈ Tset, ‖dirichletPoly a S t₀‖ ^ 2 ≤
      2 * (∑ t₀ ∈ Tset, ∫ t in (t₀ - 1 / 2)..(t₀ + 1 / 2), ‖dirichletPoly a S t‖ ^ 2) +
      2 * (∑ t₀ ∈ Tset, ∫ t in (t₀ - 1 / 2)..(t₀ + 1 / 2),
        ‖dirichletPoly (dirichletPolyDerivCoeff a) S t‖ ^ 2) := by
    calc ∑ t₀ ∈ Tset, ‖dirichletPoly a S t₀‖ ^ 2
        ≤ ∑ t₀ ∈ Tset,
            ((2 / 1) * (∫ t in (t₀ - 1 / 2)..(t₀ + 1 / 2), ‖dirichletPoly a S t‖ ^ 2) +
              2 * 1 * (∫ t in (t₀ - 1 / 2)..(t₀ + 1 / 2),
                ‖dirichletPoly (dirichletPolyDerivCoeff a) S t‖ ^ 2)) := by
          apply Finset.sum_le_sum
          intro t₀ _
          exact sobolev_pointwise_sq_le_integral
            (dirichletPoly_hasDerivAt a S)
            (dirichletPoly_continuous (dirichletPolyDerivCoeff a) S)
            t₀ (by positivity)
      _ = _ := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
          ring
  have h2 : ∑ t₀ ∈ Tset, ∫ t in (t₀ - 1 / 2)..(t₀ + 1 / 2), ‖dirichletPoly a S t‖ ^ 2 ≤
      ∫ t in (-(T + 1 / 2))..(T + 1 / 2), ‖dirichletPoly a S t‖ ^ 2 :=
    sum_integral_unit_intervals_le ((dirichletPoly_continuous a S).norm.pow 2)
      (fun _ => sq_nonneg _) hT hws hsub
  have h3 : ∑ t₀ ∈ Tset, ∫ t in (t₀ - 1 / 2)..(t₀ + 1 / 2),
        ‖dirichletPoly (dirichletPolyDerivCoeff a) S t‖ ^ 2 ≤
      ∫ t in (-(T + 1 / 2))..(T + 1 / 2),
        ‖dirichletPoly (dirichletPolyDerivCoeff a) S t‖ ^ 2 :=
    sum_integral_unit_intervals_le
      ((dirichletPoly_continuous (dirichletPolyDerivCoeff a) S).norm.pow 2)
      (fun _ => sq_nonneg _) hT hws hsub
  have hT' : 0 ≤ T + 1 / 2 := by linarith
  have h4 := dirichletPoly_mean_value_bound a hN hS hT'
  have h5 := dirichletPoly_mean_value_bound (dirichletPolyDerivCoeff a) hN hS hT'
  have h6 : ∑ n ∈ S, ‖dirichletPolyDerivCoeff a n‖ ^ 2 ≤
      (Real.log (N : ℝ)) ^ 2 * ∑ n ∈ S, ‖a n‖ ^ 2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro n hn
    have hn_mem := Finset.mem_Icc.mp (hS hn)
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_mem.1
    have hnN : (n : ℝ) ≤ (N : ℝ) := by exact_mod_cast hn_mem.2
    have hlog_nonneg : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn1
    have hlog_le : Real.log (n : ℝ) ≤ Real.log (N : ℝ) :=
      Real.log_le_log (by linarith) hnN
    have hnorm : ‖dirichletPolyDerivCoeff a n‖ = Real.log (n : ℝ) * ‖a n‖ := by
      simp only [dirichletPolyDerivCoeff, norm_mul, norm_neg, Complex.norm_I, one_mul,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hlog_nonneg]
    rw [hnorm, mul_pow]
    gcongr
  have hlogN : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN)
  have hfac : 0 ≤ 2 * (T + 1 / 2) + 4 * (N : ℝ) * (1 + Real.log (N : ℝ)) := by positivity
  have h5' : ∫ t in (-(T + 1 / 2))..(T + 1 / 2),
        ‖dirichletPoly (dirichletPolyDerivCoeff a) S t‖ ^ 2 ≤
      (2 * (T + 1 / 2) + 4 * (N : ℝ) * (1 + Real.log (N : ℝ))) *
        ((Real.log (N : ℝ)) ^ 2 * ∑ n ∈ S, ‖a n‖ ^ 2) :=
    h5.trans (mul_le_mul_of_nonneg_left h6 hfac)
  calc ∑ t ∈ Tset, ‖dirichletPoly a S t‖ ^ 2
      ≤ 2 * (∑ t₀ ∈ Tset, ∫ t in (t₀ - 1 / 2)..(t₀ + 1 / 2), ‖dirichletPoly a S t‖ ^ 2) +
        2 * (∑ t₀ ∈ Tset, ∫ t in (t₀ - 1 / 2)..(t₀ + 1 / 2),
          ‖dirichletPoly (dirichletPolyDerivCoeff a) S t‖ ^ 2) := h1
    _ ≤ 2 * ((2 * (T + 1 / 2) + 4 * (N : ℝ) * (1 + Real.log (N : ℝ))) * ∑ n ∈ S, ‖a n‖ ^ 2) +
        2 * ((2 * (T + 1 / 2) + 4 * (N : ℝ) * (1 + Real.log (N : ℝ))) *
          ((Real.log (N : ℝ)) ^ 2 * ∑ n ∈ S, ‖a n‖ ^ 2)) := by
        linarith [h2.trans h4, h3.trans h5']
    _ = 2 * (1 + (Real.log (N : ℝ)) ^ 2) *
          (2 * T + 1 + 4 * (N : ℝ) * (1 + Real.log (N : ℝ))) *
            ∑ n ∈ S, ‖a n‖ ^ 2 := by ring

/-- **Mean-Value Large-Value Bound for Dirichlet Polynomials**: The number of `1`-well-spaced
points in `[-T, T]` where `‖dirichletPoly a S t‖ ≥ V > 0` is bounded by `O((T + N log N) G / V²)`
up to logarithmic factors. -/
theorem dirichletPoly_large_value_bound (a : ℕ → ℂ) {N : ℕ} (hN : 1 ≤ N)
    {S : Finset ℕ} (hS : S ⊆ Finset.Icc 1 N) {T : ℝ} (hT : 0 ≤ T)
    {Tset : Finset ℝ} (hws : IsWellSpaced 1 Tset) (hsub : ∀ t ∈ Tset, |t| ≤ T)
    {V : ℝ} (hV : 0 < V) :
    ((largeValueSet a S Tset V).card : ℝ) ≤
      2 * (1 + (Real.log (N : ℝ)) ^ 2) *
        (2 * T + 1 + 4 * (N : ℝ) * (1 + Real.log (N : ℝ))) *
          (∑ n ∈ S, ‖a n‖ ^ 2) / V ^ 2 := by
  rw [le_div_iff₀ (sq_pos_of_pos hV)]
  calc
    ((largeValueSet a S Tset V).card : ℝ) * V ^ 2
        = ∑ _t ∈ largeValueSet a S Tset V, V ^ 2 := by
          rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ t ∈ largeValueSet a S Tset V, ‖dirichletPoly a S t‖ ^ 2 := by
          apply Finset.sum_le_sum
          intro t ht
          simp only [largeValueSet, Finset.mem_filter] at ht
          exact pow_le_pow_left₀ hV.le ht.2 2
    _ ≤ ∑ t ∈ Tset, ‖dirichletPoly a S t‖ ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun _ _ _ => sq_nonneg _)
    _ ≤ 2 * (1 + (Real.log (N : ℝ)) ^ 2) *
          (2 * T + 1 + 4 * (N : ℝ) * (1 + Real.log (N : ℝ))) *
            ∑ n ∈ S, ‖a n‖ ^ 2 :=
          dirichletPoly_discrete_mean_value_bound a hN hS hT hws hsub

/-- Bilinear `L¹` integral bound for a product of two Dirichlet polynomials via Cauchy-Schwarz
and the continuous mean-value bound. -/
theorem dirichletPoly_bilinear_integral_bound (a b : ℕ → ℂ) {M N : ℕ}
    (hM : 1 ≤ M) (hN : 1 ≤ N) {S₁ S₂ : Finset ℕ}
    (hS₁ : S₁ ⊆ Finset.Icc 1 M) (hS₂ : S₂ ⊆ Finset.Icc 1 N) {T : ℝ} (hT : 0 ≤ T) :
    (∫ t in (-T)..T, ‖dirichletPoly a S₁ t‖ * ‖dirichletPoly b S₂ t‖) ^ 2 ≤
      ((2 * T + 4 * (M : ℝ) * (1 + Real.log (M : ℝ))) * ∑ m ∈ S₁, ‖a m‖ ^ 2) *
        ((2 * T + 4 * (N : ℝ) * (1 + Real.log (N : ℝ))) * ∑ n ∈ S₂, ‖b n‖ ^ 2) := by
  set f : ℝ → ℝ := fun t => ‖dirichletPoly a S₁ t‖
  set g : ℝ → ℝ := fun t => ‖dirichletPoly b S₂ t‖
  have hf : Continuous f := (dirichletPoly_continuous a S₁).norm
  have hg : Continuous g := (dirichletPoly_continuous b S₂).norm
  have hT' : -T ≤ T := by linarith
  set A : ℝ := ∫ t in (-T)..T, f t ^ 2
  set B : ℝ := ∫ t in (-T)..T, g t ^ 2
  set C : ℝ := ∫ t in (-T)..T, f t * g t
  have hA_nonneg : 0 ≤ A :=
    intervalIntegral.integral_nonneg hT' (fun t _ => sq_nonneg (f t))
  have hB_nonneg : 0 ≤ B :=
    intervalIntegral.integral_nonneg hT' (fun t _ => sq_nonneg (g t))
  have hquad : ∀ r : ℝ, 0 ≤ r ^ 2 * A - 2 * r * C + B := by
    intro r
    have h0 : 0 ≤ ∫ t in (-T)..T, (r * f t - g t) ^ 2 :=
      intervalIntegral.integral_nonneg hT' (fun t _ => sq_nonneg _)
    have hexp : (fun t => (r * f t - g t) ^ 2) =
        (fun t => (r ^ 2 * f t ^ 2 - 2 * r * (f t * g t)) + g t ^ 2) := by
      funext t
      ring
    rw [hexp] at h0
    have hint1 : IntervalIntegrable (fun t => r ^ 2 * f t ^ 2) MeasureTheory.volume (-T) T :=
      (continuous_const.mul (hf.pow 2)).intervalIntegrable (-T) T
    have hint2 : IntervalIntegrable (fun t => 2 * r * (f t * g t)) MeasureTheory.volume (-T) T :=
      (continuous_const.mul (hf.mul hg)).intervalIntegrable (-T) T
    have hint3 : IntervalIntegrable (fun t => g t ^ 2) MeasureTheory.volume (-T) T :=
      (hg.pow 2).intervalIntegrable (-T) T
    rw [intervalIntegral.integral_add (hint1.sub hint2) hint3,
      intervalIntegral.integral_sub hint1 hint2,
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul] at h0
    exact h0
  have hCS : C ^ 2 ≤ A * B := by
    by_cases hA : A = 0
    · have hC : C = 0 := by
        by_contra hC
        have h := hquad ((B + 1) / (2 * C))
        rw [hA] at h
        have hsimp : 2 * ((B + 1) / (2 * C)) * C = B + 1 := by
          field_simp [hC]
        linarith
      rw [hA, hC]
      norm_num
    · have hA_pos : 0 < A := lt_of_le_of_ne hA_nonneg (Ne.symm hA)
      have h := hquad (C / A)
      have hmul : 0 ≤ A * ((C / A) ^ 2 * A - 2 * (C / A) * C + B) :=
        mul_nonneg hA_pos.le h
      have hsimp : A * ((C / A) ^ 2 * A - 2 * (C / A) * C + B) = A * B - C ^ 2 := by
        field_simp [hA]
        ring
      linarith
  have h1 : A ≤ (2 * T + 4 * (M : ℝ) * (1 + Real.log (M : ℝ))) * ∑ m ∈ S₁, ‖a m‖ ^ 2 :=
    dirichletPoly_mean_value_bound a hM hS₁ hT
  have h2 : B ≤ (2 * T + 4 * (N : ℝ) * (1 + Real.log (N : ℝ))) * ∑ n ∈ S₂, ‖b n‖ ^ 2 :=
    dirichletPoly_mean_value_bound b hN hS₂ hT
  exact le_trans hCS (mul_le_mul h1 h2 hB_nonneg (le_trans hA_nonneg h1))

/-- Analytic interface for a Huxley-type large-value estimate
`R ≤ C * (N * G / V² + T * N * G³ / V⁶)` on `1`-well-spaced points in `[-T, T]`. -/
def HasHuxleyLargeValueBound (a : ℕ → ℂ) (S : Finset ℕ) (N : ℕ) (T C : ℝ) : Prop :=
  ∀ Tset : Finset ℝ, IsWellSpaced 1 Tset → (∀ t ∈ Tset, |t| ≤ T) → ∀ V : ℝ, 0 < V →
    let G := ∑ n ∈ S, ‖a n‖ ^ 2
    ((largeValueSet a S Tset V).card : ℝ) ≤
      C * ((N : ℝ) * G / V ^ 2 + T * (N : ℝ) * G ^ 3 / V ^ 6)

/-- Analytic interface for a Watt-type twisted fourth-moment mean-value bound
`∫_{-T}^{T} |Z(t)|^4 |M(t)|^2 dt ≤ C * T * (1 + M² / √T) * G`. -/
def HasWattMeanValueBound (Z : ℝ → ℂ) (a : ℕ → ℂ) (S : Finset ℕ) (M : ℕ) (T C : ℝ) : Prop :=
  ∫ t in (-T)..T, ‖Z t‖ ^ 4 * ‖dirichletPoly a S t‖ ^ 2 ≤
    C * T * (1 + (M : ℝ) ^ 2 / Real.sqrt T) * ∑ n ∈ S, ‖a n‖ ^ 2

/-- Characterization of `HasHuxleyLargeValueBound`. -/
lemma hasHuxleyLargeValueBound_iff (a : ℕ → ℂ) (S : Finset ℕ) (N : ℕ) (T C : ℝ) :
    HasHuxleyLargeValueBound a S N T C ↔
      ∀ Tset : Finset ℝ, IsWellSpaced 1 Tset → (∀ t ∈ Tset, |t| ≤ T) → ∀ V : ℝ, 0 < V →
        let G := ∑ n ∈ S, ‖a n‖ ^ 2
        ((largeValueSet a S Tset V).card : ℝ) ≤
          C * ((N : ℝ) * G / V ^ 2 + T * (N : ℝ) * G ^ 3 / V ^ 6) := by
  unfold HasHuxleyLargeValueBound
  rfl

/-- Characterization of `HasWattMeanValueBound`. -/
lemma hasWattMeanValueBound_iff (Z : ℝ → ℂ) (a : ℕ → ℂ) (S : Finset ℕ) (M : ℕ) (T C : ℝ) :
    HasWattMeanValueBound Z a S M T C ↔
      ∫ t in (-T)..T, ‖Z t‖ ^ 4 * ‖dirichletPoly a S t‖ ^ 2 ≤
        C * T * (1 + (M : ℝ) ^ 2 / Real.sqrt T) * ∑ n ∈ S, ‖a n‖ ^ 2 := by
  unfold HasWattMeanValueBound
  rfl

/-- When `M ≤ T^{1/4}`, the Watt factor `1 + M² / √T` is bounded by `2`. -/
lemma watt_factor_le_two {M : ℕ} {T : ℝ} (hT : 0 < T) (hM : (M : ℝ) ≤ T ^ ((1 : ℝ) / 4)) :
    1 + (M : ℝ) ^ 2 / Real.sqrt T ≤ 2 := by
  have hsq : (M : ℝ) ^ 2 ≤ Real.sqrt T := by
    calc (M : ℝ) ^ 2
        ≤ (T ^ ((1 : ℝ) / 4)) ^ 2 := by gcongr
      _ = (T ^ ((1 : ℝ) / 4)) ^ ((2 : ℕ) : ℝ) := by rw [Real.rpow_natCast]
      _ = T ^ ((1 : ℝ) / 4 * ((2 : ℕ) : ℝ)) := by rw [← Real.rpow_mul hT.le]
      _ = Real.sqrt T := by rw [Real.sqrt_eq_rpow]; norm_num
  have hdiv : (M : ℝ) ^ 2 / Real.sqrt T ≤ 1 := by
    rw [div_le_one (Real.sqrt_pos.mpr hT)]
    exact hsq
  linarith

/-! ## Section 3: Short Intervals, Type I/II Bounds, and Sieve Range Verification -/

/-- The `WeightedSet` (from `HarmanSieveCore`) corresponding to a general half-open interval
`(x - h, x]`. -/
@[expose] noncomputable def intervalWeightedSet (x h : ℝ) : WeightedSet :=
  WeightedSet.ofFinset (Finset.Ioc ⌊x - h⌋₊ ⌊x⌋₊)

/-- The finite set of integers in the short interval `(x - x^θ, x]`. -/
@[expose] noncomputable def shortIntervalSet (x θ : ℝ) : Finset ℕ :=
  Finset.Ioc ⌊x - x ^ θ⌋₊ ⌊x⌋₊

/-- The finite set of positive integers in `(0, x]`. -/
@[expose] noncomputable def longIntervalSet (x : ℝ) : Finset ℕ :=
  Finset.Ioc 0 ⌊x⌋₊

/-- The `WeightedSet` (from `HarmanSieveCore`) corresponding to `(x - x^θ, x]`. -/
@[expose] noncomputable def shortIntervalWeightedSet (x θ : ℝ) : WeightedSet :=
  WeightedSet.ofFinset (shortIntervalSet x θ)

/-- The comparison `WeightedSet` corresponding to `(0, x]`. -/
@[expose] noncomputable def longIntervalWeightedSet (x : ℝ) : WeightedSet :=
  WeightedSet.ofFinset (longIntervalSet x)

lemma intervalWeightedSet_isNonneg (x h : ℝ) :
    (intervalWeightedSet x h).IsNonneg :=
  isNonneg_ofFinset (Finset.Ioc ⌊x - h⌋₊ ⌊x⌋₊)

lemma intervalWeightedSet_isPosSupported (x h : ℝ) :
    (intervalWeightedSet x h).IsPosSupported := by
  refine isPosSupported_ofFinset fun n hn => ?_
  rw [Finset.mem_Ioc] at hn
  omega

lemma shortIntervalWeightedSet_isNonneg (x θ : ℝ) :
    (shortIntervalWeightedSet x θ).IsNonneg :=
  isNonneg_ofFinset (shortIntervalSet x θ)

lemma shortIntervalWeightedSet_isPosSupported (x θ : ℝ) :
    (shortIntervalWeightedSet x θ).IsPosSupported :=
  intervalWeightedSet_isPosSupported x (x ^ θ)

lemma longIntervalWeightedSet_isPosSupported (x : ℝ) :
    (longIntervalWeightedSet x).IsPosSupported := by
  refine isPosSupported_ofFinset fun n hn => ?_
  rw [longIntervalSet, Finset.mem_Ioc] at hn
  exact hn.1

/-- Exact divisor count in an integer half-open interval `(a, b]`: for `d ≥ 1` and `a ≤ b`,
`divSum (ofFinset (Ioc a b)) d = ⌊b / d⌋ - ⌊a / d⌋`. -/
lemma divSum_ofFinset_Ioc {a b d : ℕ} (_hab : a ≤ b) (hd : 1 ≤ d) :
    divSum (WeightedSet.ofFinset (Finset.Ioc a b)) d = ((b / d - a / d : ℕ) : ℝ) := by
  have hd0 : 0 < d := by omega
  have hbij : (Finset.Ioc a b).filter (fun n => d ∣ n) =
      (Finset.Ioc (a / d) (b / d)).image (fun k => k * d) := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_image]
    constructor
    · rintro ⟨⟨han, hnb⟩, k, rfl⟩
      rw [mul_comm] at han hnb
      exact ⟨k, ⟨(Nat.div_lt_iff_lt_mul hd0).2 han, (Nat.le_div_iff_mul_le hd0).2 hnb⟩,
        mul_comm k d⟩
    · rintro ⟨k, ⟨hak, hkb⟩, rfl⟩
      exact ⟨⟨(Nat.div_lt_iff_lt_mul hd0).1 hak, (Nat.le_div_iff_mul_le hd0).1 hkb⟩,
        dvd_mul_left d k⟩
  have hcard : ((Finset.Ioc a b).filter (fun n => d ∣ n)).card = b / d - a / d := by
    rw [hbij, Finset.card_image_of_injective _ (fun _ _ h => Nat.eq_of_mul_eq_mul_right hd0 h),
      Nat.card_Ioc]
  rw [divSum_ofFinset, hcard]

/-- Uniform divisor-sum discrepancy bound between a general half-open interval `(x - h, x]`
(`0 < x`, `0 ≤ h ≤ x`) and the scaled long interval `(h / x) * (0, x]`. -/
lemma interval_divSum_approx {x h : ℝ} (hx : 0 < x) (hh0 : 0 ≤ h) (hhx : h ≤ x)
    {d : ℕ} (hd : 1 ≤ d) :
    |divSum (intervalWeightedSet x h) d -
      (h / x) * divSum (longIntervalWeightedSet x) d| ≤ 2 := by
  have hsub_nonneg : 0 ≤ x - h := by linarith
  have hfloor_le : ⌊x - h⌋₊ ≤ ⌊x⌋₊ := Nat.floor_mono (by linarith)
  have hA : divSum (intervalWeightedSet x h) d =
      ((⌊x⌋₊ / d : ℕ) : ℝ) - ((⌊x - h⌋₊ / d : ℕ) : ℝ) := by
    unfold intervalWeightedSet
    rw [divSum_ofFinset_Ioc hfloor_le hd]
    exact Nat.cast_sub (Nat.div_le_div_right hfloor_le)
  have hB : divSum (longIntervalWeightedSet x) d = ((⌊x⌋₊ / d : ℕ) : ℝ) := by
    unfold longIntervalWeightedSet longIntervalSet
    rw [divSum_ofFinset_Ioc (Nat.zero_le _) hd]
    simp
  have hdiv_bounds : ∀ y : ℝ, 0 ≤ y →
      y / (d : ℝ) - 1 ≤ ((⌊y⌋₊ / d : ℕ) : ℝ) ∧ ((⌊y⌋₊ / d : ℕ) : ℝ) ≤ y / (d : ℝ) := by
    intro y hy
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
    constructor
    · have hlt : ⌊y⌋₊ + 1 ≤ (⌊y⌋₊ / d + 1) * d := by
        have h1 := Nat.div_add_mod ⌊y⌋₊ d
        have h2 := Nat.mod_lt ⌊y⌋₊ (show 0 < d by omega)
        nlinarith
      have hcast : (⌊y⌋₊ : ℝ) + 1 ≤ (((⌊y⌋₊ / d : ℕ) : ℝ) + 1) * (d : ℝ) := by
        exact_mod_cast hlt
      have hylt : y < (⌊y⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one y
      have hdiv : y / (d : ℝ) ≤ ((⌊y⌋₊ / d : ℕ) : ℝ) + 1 := by
        rw [div_le_iff₀ hd_pos]
        linarith
      linarith
    · rw [le_div_iff₀ hd_pos]
      have hle : ⌊y⌋₊ / d * d ≤ ⌊y⌋₊ := Nat.div_mul_le_self ⌊y⌋₊ d
      have hcast : ((⌊y⌋₊ / d : ℕ) : ℝ) * (d : ℝ) ≤ (⌊y⌋₊ : ℝ) := by
        exact_mod_cast hle
      exact hcast.trans (Nat.floor_le hy)
  have ⟨hx_lo, hx_hi⟩ := hdiv_bounds x hx.le
  have ⟨hsub_lo, hsub_hi⟩ := hdiv_bounds (x - h) hsub_nonneg
  have hratio_nonneg : 0 ≤ h / x := div_nonneg hh0 hx.le
  have hratio_le : h / x ≤ 1 := (div_le_one hx).mpr hhx
  have hmul_eq : h / x * (x / (d : ℝ)) = h / (d : ℝ) := by
    field_simp [hx.ne']
  have hsub_eq : x / (d : ℝ) - (x - h) / (d : ℝ) = h / (d : ℝ) := by
    ring
  have hB_hi : h / x * ((⌊x⌋₊ / d : ℕ) : ℝ) ≤ h / (d : ℝ) := by
    calc h / x * ((⌊x⌋₊ / d : ℕ) : ℝ)
        ≤ h / x * (x / (d : ℝ)) := mul_le_mul_of_nonneg_left hx_hi hratio_nonneg
      _ = h / (d : ℝ) := hmul_eq
  have hB_lo : h / (d : ℝ) - 1 ≤ h / x * ((⌊x⌋₊ / d : ℕ) : ℝ) := by
    calc h / (d : ℝ) - 1
        ≤ h / (d : ℝ) - h / x := by linarith
      _ = h / x * (x / (d : ℝ) - 1) := by linarith [hmul_eq]
      _ ≤ h / x * ((⌊x⌋₊ / d : ℕ) : ℝ) := mul_le_mul_of_nonneg_left hx_lo hratio_nonneg
  rw [hA, hB, abs_le]
  constructor <;> linarith

/-- Uniform divisor-sum discrepancy bound between the short interval `(x - x^θ, x]` and the
scaled long interval `(x^θ / x) * (0, x]`. -/
lemma shortInterval_divSum_approx {x θ : ℝ} (hx : 1 ≤ x) (_hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    {d : ℕ} (hd : 1 ≤ d) :
    |divSum (shortIntervalWeightedSet x θ) d -
      (x ^ θ / x) * divSum (longIntervalWeightedSet x) d| ≤ 2 := by
  have hx_pos : (0 : ℝ) < x := by linarith
  have hxθ_le : x ^ θ ≤ x := by
    calc x ^ θ ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx hθ1
      _ = x := Real.rpow_one x
  exact interval_divSum_approx hx_pos (Real.rpow_pos_of_pos hx_pos θ).le hxθ_le hd

/-- **Type I Distribution Bound for General Half-Open Intervals**: For every `x > 0`,
`0 ≤ h ≤ x`, and level `M : ℕ`, the interval set `A = (x - h, x]` satisfies
`HarmanSieveCore.HasTypeIBound` against `B = (0, x]` with density `λ = h / x` and error `2 * M`. -/
theorem interval_hasTypeIBound {x h : ℝ} (hx : 0 < x) (hh0 : 0 ≤ h) (hhx : h ≤ x) (M : ℕ) :
    HasTypeIBound (intervalWeightedSet x h) (longIntervalWeightedSet x)
      (h / x) M (2 * (M : ℝ)) :=
  hasTypeIBound_of_divSum_bound _ _ _ 2 M fun _ hd =>
    interval_divSum_approx hx hh0 hhx (Finset.mem_Icc.mp hd).1

/-- **Type I Distribution Bound for Short Intervals**: For every `x ≥ 1`, `θ ∈ (0, 1]`, and
level `M : ℕ`, the short-interval set `A = (x - x^θ, x]` satisfies `HarmanSieveCore.HasTypeIBound`
against `B = (0, x]` with density `λ = x^θ / x` and explicit error `2 * M`. -/
theorem shortInterval_hasTypeIBound {x θ : ℝ} (hx : 1 ≤ x) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (M : ℕ) :
    HasTypeIBound (shortIntervalWeightedSet x θ) (longIntervalWeightedSet x)
      (x ^ θ / x) M (2 * (M : ℝ)) :=
  hasTypeIBound_of_divSum_bound _ _ _ 2 M fun _ hd =>
    shortInterval_divSum_approx hx hθ0 hθ1 (Finset.mem_Icc.mp hd).1

/-- Relative Type I error decay: when `M ≤ x^α` with `α < θ`, the relative error `2M / x^θ`
is bounded by `2 * x^(α - θ)`. -/
lemma shortInterval_typeI_relative_error {x θ α : ℝ} (hx : 1 ≤ x) {M : ℕ}
    (hM : (M : ℝ) ≤ x ^ α) :
    2 * (M : ℝ) / x ^ θ ≤ 2 * x ^ (α - θ) := by
  have hx0 : 0 < x := by linarith
  rw [Real.rpow_sub hx0, ← mul_div_assoc]
  gcongr

/-- Type I admissibility predicate for exponent `α` on `(x - x^θ, x]`. -/
def IsTypeIAdmissible (θ α : ℝ) : Prop :=
  0 ≤ α ∧ α < θ

/-- MVT Type II admissibility predicate for bilinear factor exponent `α` on `(x - x^θ, x]`:
both factors `M = x^α` and `N = x^{1-α}` strictly dominate the Perron cutoff `T = x^{1-θ}`. -/
def IsTypeIIMVTAdmissible (θ α : ℝ) : Prop :=
  1 - θ < α ∧ α < θ

/-- Extended Huxley Type II admissibility predicate for exponent `α` on `(x - x^θ, x]`. -/
def IsTypeIIExtendedAdmissible (θ α : ℝ) : Prop :=
  1 / 2 < θ ∧ (2 - 3 * θ < α ∧ α < 3 * θ - 1)

/-- Watt fourth-moment admissibility predicate `M ≤ T^{1/4}` with `T = x^{1-θ}`. -/
def IsWattAdmissible (θ α : ℝ) : Prop :=
  0 ≤ α ∧ α ≤ (1 - θ) / 4

/-- Characterization of `IsTypeIAdmissible`. -/
lemma isTypeIAdmissible_iff (θ α : ℝ) :
    IsTypeIAdmissible θ α ↔ 0 ≤ α ∧ α < θ := by
  unfold IsTypeIAdmissible
  rfl

/-- Characterization of `IsTypeIIMVTAdmissible`. -/
lemma isTypeIIMVTAdmissible_iff (θ α : ℝ) :
    IsTypeIIMVTAdmissible θ α ↔ 1 - θ < α ∧ α < θ := by
  unfold IsTypeIIMVTAdmissible
  rfl

/-- Characterization of `IsTypeIIExtendedAdmissible`. -/
lemma isTypeIIExtendedAdmissible_iff (θ α : ℝ) :
    IsTypeIIExtendedAdmissible θ α ↔ 1 / 2 < θ ∧ (2 - 3 * θ < α ∧ α < 3 * θ - 1) := by
  unfold IsTypeIIExtendedAdmissible
  rfl

/-- Characterization of `IsWattAdmissible`. -/
lemma isWattAdmissible_iff (θ α : ℝ) :
    IsWattAdmissible θ α ↔ 0 ≤ α ∧ α ≤ (1 - θ) / 4 := by
  unfold IsWattAdmissible
  rfl

/-- Symmetry `α ↔ 1 - α` of the MVT Type II admissibility range for arbitrary `θ`. -/
lemma isTypeIIMVTAdmissible_symm (θ α : ℝ) :
    IsTypeIIMVTAdmissible θ α ↔ IsTypeIIMVTAdmissible θ (1 - α) := by
  rw [isTypeIIMVTAdmissible_iff, isTypeIIMVTAdmissible_iff]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩

/-- Symmetry `α ↔ 1 - α` of the extended Type II admissibility range for arbitrary `θ`. -/
lemma isTypeIIExtendedAdmissible_symm (θ α : ℝ) :
    IsTypeIIExtendedAdmissible θ α ↔ IsTypeIIExtendedAdmissible θ (1 - α) := by
  rw [isTypeIIExtendedAdmissible_iff, isTypeIIExtendedAdmissible_iff]
  constructor <;> rintro ⟨hθ, h1, h2⟩ <;> exact ⟨hθ, by linarith, by linarith⟩

/-- For any `θ > 1/2`, the MVT Type II range `(1 - θ, θ)` is contained in the extended Type II
range `(2 - 3θ, 3θ - 1)`. -/
lemma isTypeIIMVTAdmissible_imp_extended {θ α : ℝ} (hθ : 1 / 2 < θ)
    (h : IsTypeIIMVTAdmissible θ α) : IsTypeIIExtendedAdmissible θ α := by
  rw [isTypeIIMVTAdmissible_iff] at h
  rw [isTypeIIExtendedAdmissible_iff]
  exact ⟨hθ, by linarith, by linarith⟩

/-- When `α` is MVT Type II admissible for `θ`, both bilinear scales `x^α` and `x^{1-α}`
exceed the Perron cutoff `x^{1-θ}` for all `x > 1`. -/
lemma typeII_mvt_scales_gt_cutoff {x θ α : ℝ} (hx : 1 < x)
    (hα : IsTypeIIMVTAdmissible θ α) :
    x ^ (1 - θ) < x ^ α ∧ x ^ (1 - θ) < x ^ (1 - α) := by
  exact ⟨Real.rpow_lt_rpow_of_exponent_lt hx hα.1,
    Real.rpow_lt_rpow_of_exponent_lt hx (by linarith [hα.2])⟩

/-- When `α` is Watt admissible for `θ`, `x^α ≤ (x^{1-θ})^{1/4}` for all `x ≥ 1`. -/
lemma watt_scale_le_quarter_power {x θ α : ℝ} (hx : 1 ≤ x) (hα : IsWattAdmissible θ α) :
    x ^ α ≤ (x ^ (1 - θ)) ^ ((1 : ℝ) / 4) := by
  rw [← Real.rpow_mul (by linarith : (0 : ℝ) ≤ x)]
  exact Real.rpow_le_rpow_of_exponent_le hx (by linarith [hα.2])

/-- **General Short-Interval Type I and Type II Admissibility Ranges**: For any exponent
`θ > 1/2`, verifies the admissible intervals for Type I (`[0, θ)`), MVT Type II (`(1 - θ, θ)`),
extended Huxley Type II (`(2 - 3θ, 3θ - 1)`), and Watt fourth-moment (`[0, (1 - θ)/4]`),
together with nesting of MVT Type II inside extended Type II and symmetry `α ↔ 1 - α`. -/
theorem shortInterval_typeI_typeII_ranges {θ : ℝ} (hθ : 1 / 2 < θ) :
    (∀ α : ℝ, 0 ≤ α → α < θ → IsTypeIAdmissible θ α) ∧
    (∀ α : ℝ, 1 - θ < α → α < θ → IsTypeIIMVTAdmissible θ α) ∧
    (∀ α : ℝ, 2 - 3 * θ < α → α < 3 * θ - 1 → IsTypeIIExtendedAdmissible θ α) ∧
    (∀ α : ℝ, 0 ≤ α → α ≤ (1 - θ) / 4 → IsWattAdmissible θ α) ∧
    (∀ α : ℝ, IsTypeIIMVTAdmissible θ α → IsTypeIIExtendedAdmissible θ α) ∧
    (∀ α : ℝ, IsTypeIIMVTAdmissible θ α ↔ IsTypeIIMVTAdmissible θ (1 - α)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro α h1 h2
    exact ⟨h1, h2⟩
  · intro α h1 h2
    exact ⟨h1, h2⟩
  · intro α h1 h2
    exact ⟨hθ, h1, h2⟩
  · intro α h1 h2
    exact ⟨h1, h2⟩
  · intro α h
    exact isTypeIIMVTAdmissible_imp_extended hθ h
  · intro α
    exact isTypeIIMVTAdmissible_symm θ α

/-- **Harman Sieve Lower Bound on General Half-Open Intervals `(x - h, x]`**: Combines
`interval_hasTypeIBound` with Type II bilinear bounds on `G₁`, `primesIn w₁ z \ G₁`, and `G₂`
via `HarmanSieveCore.harman_fundamental_theorem_typeI_typeII`. -/
theorem interval_harman_sift_lower_bound {x h : ℝ} (hx : 0 < x)
    (hh0 : 0 ≤ h) (hhx : h ≤ x)
    {E₁ E₂ E₃ : ℝ} {M w₁ w₂ z : ℕ}
    (hw₂₁ : w₂ ≤ w₁) (hw₁z : w₁ ≤ z) (hM : primorial w₁ ≤ M)
    (G₁ : Finset ℕ) (hG₁ : G₁ ⊆ primesIn w₁ z)
    (G₂ : ℕ → Finset ℕ) (hG₂ : ∀ p, G₂ p ⊆ primesIn w₂ p)
    (hII₁ : |(∑ p ∈ G₁, sift ((intervalWeightedSet x h).dilate p) p) -
              (h / x) * (∑ p ∈ G₁, sift ((longIntervalWeightedSet x).dilate p) p)| ≤ E₁)
    (hII₂ : HasTypeIIBound (intervalWeightedSet x h) (longIntervalWeightedSet x)
              (h / x) (primesIn w₁ z \ G₁) E₂)
    (hII₃ : |(∑ p ∈ primesIn w₁ z \ G₁,
                ∑ q ∈ G₂ p, sift ((intervalWeightedSet x h).dilate (p * q)) q) -
              (h / x) * (∑ p ∈ primesIn w₁ z \ G₁,
                ∑ q ∈ G₂ p, sift ((longIntervalWeightedSet x).dilate (p * q)) q)| ≤ E₃) :
    (h / x) * (sift (longIntervalWeightedSet x) z -
        ∑ p ∈ primesIn w₁ z \ G₁,
          ∑ q ∈ primesIn w₂ p \ G₂ p,
            sift ((longIntervalWeightedSet x).dilate (p * q)) q) -
        (2 * (M : ℝ) + E₁ + E₂ + E₃)
      ≤ sift (intervalWeightedSet x h) z := by
  have hbound := harman_fundamental_theorem_typeI_typeII
    (intervalWeightedSet x h) (longIntervalWeightedSet x)
    (intervalWeightedSet_isNonneg x h)
    (intervalWeightedSet_isPosSupported x h)
    (longIntervalWeightedSet_isPosSupported x)
    hw₂₁ hw₁z hM G₁ hG₁ G₂ hG₂
    (interval_hasTypeIBound hx hh0 hhx M) hII₁ hII₂ hII₃
  linarith

/-- **Harman Sieve Lower Bound on Short Intervals `(x - x^θ, x]`**: Combines
`shortInterval_hasTypeIBound` with Type II bilinear bounds on the sieve decomposition sets
`G₁`, `primesIn w₁ z \ G₁`, and `G₂` via
`HarmanSieveCore.harman_fundamental_theorem_typeI_typeII`. -/
theorem shortInterval_harman_sift_lower_bound {x θ : ℝ} (hx : 1 ≤ x)
    (_hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    {E₁ E₂ E₃ : ℝ} {M w₁ w₂ z : ℕ}
    (hw₂₁ : w₂ ≤ w₁) (hw₁z : w₁ ≤ z) (hM : primorial w₁ ≤ M)
    (G₁ : Finset ℕ) (hG₁ : G₁ ⊆ primesIn w₁ z)
    (G₂ : ℕ → Finset ℕ) (hG₂ : ∀ p, G₂ p ⊆ primesIn w₂ p)
    (hII₁ : |(∑ p ∈ G₁, sift ((shortIntervalWeightedSet x θ).dilate p) p) -
              (x ^ θ / x) * (∑ p ∈ G₁, sift ((longIntervalWeightedSet x).dilate p) p)| ≤ E₁)
    (hII₂ : HasTypeIIBound (shortIntervalWeightedSet x θ) (longIntervalWeightedSet x)
              (x ^ θ / x) (primesIn w₁ z \ G₁) E₂)
    (hII₃ : |(∑ p ∈ primesIn w₁ z \ G₁,
                ∑ q ∈ G₂ p, sift ((shortIntervalWeightedSet x θ).dilate (p * q)) q) -
              (x ^ θ / x) * (∑ p ∈ primesIn w₁ z \ G₁,
                ∑ q ∈ G₂ p, sift ((longIntervalWeightedSet x).dilate (p * q)) q)| ≤ E₃) :
    (x ^ θ / x) * (sift (longIntervalWeightedSet x) z -
        ∑ p ∈ primesIn w₁ z \ G₁,
          ∑ q ∈ primesIn w₂ p \ G₂ p,
            sift ((longIntervalWeightedSet x).dilate (p * q)) q) -
        (2 * (M : ℝ) + E₁ + E₂ + E₃)
      ≤ sift (shortIntervalWeightedSet x θ) z := by
  have hx_pos : (0 : ℝ) < x := by linarith
  have hxθ_le : x ^ θ ≤ x := by
    calc x ^ θ ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx hθ1
      _ = x := Real.rpow_one x
  exact interval_harman_sift_lower_bound hx_pos (Real.rpow_pos_of_pos hx_pos θ).le hxθ_le
    hw₂₁ hw₁z hM G₁ hG₁ G₂ hG₂ hII₁ hII₂ hII₃

/-! ## Non-Vacuity Witnesses (Unnamed) -/

/-- Non-vacuity witness for `heath_brown_identity` at `k = 2`, `z = 2`, `n = 3`. -/
example :
    ArithmeticFunction.vonMangoldt 3 =
      ∑ j ∈ Finset.Icc 1 2,
        (-1 : ℝ) ^ (j - 1) * (Nat.choose 2 j : ℝ) *
          (ArithmeticFunction.log * (ArithmeticFunction.zeta : ArithmeticFunction ℝ) ^ (j - 1) *
            truncMoebius 2 ^ j) 3 :=
  heath_brown_identity (k := 2) (by norm_num) 2 (n := 3) (by norm_num)

/-- Non-vacuity witness for `shortInterval_hasTypeIBound` and `shortInterval_typeI_typeII_ranges`
at `x = 16`, `θ = 3/5`, `M = 4`, `α = 1/2`. -/
example :
    HasTypeIBound (shortIntervalWeightedSet 16 (3 / 5)) (longIntervalWeightedSet 16)
      ((16 : ℝ) ^ ((3 : ℝ) / 5) / 16) 4 (2 * (4 : ℝ)) ∧
    IsTypeIIMVTAdmissible (3 / 5) (1 / 2) ∧
    IsTypeIIExtendedAdmissible (3 / 5) (1 / 2) ∧
    IsWattAdmissible (3 / 5) (1 / 10) := by
  have hR := shortInterval_typeI_typeII_ranges (θ := (3 : ℝ) / 5) (by norm_num)
  exact ⟨shortInterval_hasTypeIBound (by norm_num) (by norm_num) (by norm_num) 4,
    hR.2.1 (1 / 2) (by norm_num) (by norm_num),
    hR.2.2.1 (1 / 2) (by norm_num) (by norm_num),
    hR.2.2.2.1 (1 / 10) (by norm_num) (by norm_num)⟩

end PaperLib.NumberTheory.Sieve.Harman.ShortIntervalMeanValues
