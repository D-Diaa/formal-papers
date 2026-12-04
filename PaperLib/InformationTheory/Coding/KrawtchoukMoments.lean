/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.Krawtchouk.Basic
public import TauCeti.InformationTheory.Coding.EuclideanDual
public import TauCeti.InformationTheory.Coding.Krawtchouk
public import TauCeti.InformationTheory.Coding.Weight.Enumerator

import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Krawtchouk Bernoulli Moments and MacWilliams Weight-Moment Identities

This module expresses degree-1 and degree-2 Krawtchouk polynomials in terms of Bernoulli mean and
variance parameters (`Krawtchouk.bernoulliMean`, `Krawtchouk.bernoulliVar`) and derives exact
MacWilliams/Pless first-moment and centered second-moment formulas for finite linear codes.

## Main results

- **Degree-1 and degree-2 Krawtchouk identities**:
  `PaperLib.InformationTheory.Coding.coeff_one_eq_bernoulliMean`,
  `PaperLib.InformationTheory.Coding.coeff_one_eq_bernoulliGenMean`,
  `PaperLib.InformationTheory.Coding.coeff_one_eq_bernoulliMean_compl`,
  `PaperLib.InformationTheory.Coding.coeff_two_eq_centered_bernoulliVar`,
  `PaperLib.InformationTheory.Coding.krawtchouk_eq_coeff_bernoulli`,
  `PaperLib.InformationTheory.Coding.krawtchouk_one_eq_bernoulliMean`,
  `PaperLib.InformationTheory.Coding.krawtchouk_one_eq_sub_bernoulliMean`, and
  `PaperLib.InformationTheory.Coding.krawtchouk_two_eq_bernoulliVar`.
- **MacWilliams/Pless moment identities**:
  `PaperLib.InformationTheory.Coding.macwilliams_firstMoment_bernoulliMean`,
  `PaperLib.InformationTheory.Coding.macwilliams_secondCenteredMoment_bernoulliVar`,
  `PaperLib.InformationTheory.Coding.macwilliams_bernoulliMeanVar_of_strengthTwo`, and the
  non-zero dual weight-1 counterexample
  `PaperLib.InformationTheory.Coding.oneDimCoordCode_firstMoment_ne_bernoulliMean`.

## References

- F. J. MacWilliams, *A Theorem on the Distribution of Weights in a Systematic Code*, Bell System
  Technical Journal 42 (1963), 79–94.
- V. Pless, *Power moment identities on weight distributions in error correcting codes*,
  Information and Control 6 (1963), 147–152.
- W. C. Huffman and V. Pless, *Fundamentals of Error-Correcting Codes*, Cambridge University Press,
  2003, Chapter 7.

## Tags

Krawtchouk polynomial, MacWilliams identity, Pless power moments, linear code, Bernoulli moments
-/

public section

namespace PaperLib.InformationTheory.Coding

open Finset

section BernoulliMoments

private lemma two_mul_choose_two {R : Type*} [CommRing R] (m : ℕ) :
    (2 : R) * (m.choose 2 : R) = (m : R) * ((m : R) - 1) := by
  cases m with
  | zero => simp
  | succ k =>
    have hnat : 2 * (k + 1).choose 2 = (k + 1) * k := by
      rw [Nat.choose_two_right, Nat.add_sub_cancel]
      exact Nat.mul_div_cancel' (Nat.even_mul_pred_self (k + 1)).two_dvd
    have hcast := congrArg (Nat.cast (R := R)) hnat
    push_cast at hcast ⊢
    linear_combination hcast

/-- Degree-one Krawtchouk evaluation expressed via `1 - Krawtchouk.bernoulliMean 1 p`:
when `p + q = 1` and `j ≤ N`, `k_1(j, N) = lam * (N * (1 - bernoulliMean 1 p) - j)`. -/
theorem coeff_one_eq_bernoulliMean {R : Type*} [CommRing R] (lam : R) {p q : R}
    {j N : ℕ} (hj : j ≤ N) (hpq : p + q = 1) :
    Krawtchouk.coeff lam p q 1 j N =
      lam * ((N : R) * (1 - Krawtchouk.bernoulliMean 1 p) - (j : R)) := by
  rw [Krawtchouk.coeff_one_of_add_eq_one lam hj hpq, Krawtchouk.centered_bit_one hpq]

/-- Degree-one Krawtchouk evaluation expressed via `Krawtchouk.bernoulliGenMean p q 0 1`:
when `p + q = 1` and `j ≤ N`, `k_1(j, N) = lam * (N * bernoulliGenMean p q 0 1 - j)`. -/
theorem coeff_one_eq_bernoulliGenMean {R : Type*} [CommRing R] (lam : R) {p q : R}
    {j N : ℕ} (hj : j ≤ N) (hpq : p + q = 1) :
    Krawtchouk.coeff lam p q 1 j N =
      lam * ((N : R) * Krawtchouk.bernoulliGenMean p q 0 1 - (j : R)) := by
  rw [Krawtchouk.coeff_one_of_add_eq_one lam hj hpq, Krawtchouk.bernoulliGenMean_eq]
  ring

/-- Degree-one Krawtchouk evaluation expressed directly with `Krawtchouk.bernoulliMean 1 q`:
when `p + q = 1` and `j ≤ N`, `k_1(j, N) = lam * (N * bernoulliMean 1 q - j)`. -/
theorem coeff_one_eq_bernoulliMean_compl {R : Type*} [CommRing R] (lam : R) {p q : R}
    {j N : ℕ} (hj : j ≤ N) (hpq : p + q = 1) :
    Krawtchouk.coeff lam p q 1 j N =
      lam * ((N : R) * Krawtchouk.bernoulliMean (1 : R) q - (j : R)) := by
  rw [Krawtchouk.coeff_one_of_add_eq_one lam hj hpq, Krawtchouk.bernoulliMean_eq, one_mul]

/-- Centered variance quadratic identity for the degree-two Krawtchouk polynomial: when
`p + q = 1` and `j ≤ N`,
`2 * k_2(j, N) = (lam * (j - N * μ)) ^ 2 + lam ^ 2 * (q - p) * (j - N * μ) - N * σ^2`. -/
theorem coeff_two_eq_centered_bernoulliVar {R : Type*} [CommRing R] (lam : R) {p q : R}
    {j N : ℕ} (hj : j ≤ N) (hpq : p + q = 1) :
    (2 : R) * Krawtchouk.coeff lam p q 2 j N =
      (lam * ((j : R) - (N : R) * Krawtchouk.bernoulliMean (1 : R) q)) ^ 2 +
        lam ^ 2 * (q - p) * ((j : R) - (N : R) * Krawtchouk.bernoulliMean (1 : R) q) -
        (N : R) * Krawtchouk.bernoulliVar lam p q := by
  rw [Krawtchouk.coeff_def, Krawtchouk.bernoulliMean_eq, Krawtchouk.bernoulliVar_eq, one_mul,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one,
    one_mul, Nat.choose_one_right, pow_one, Nat.sub_self, Nat.reduceSub, Nat.cast_sub hj,
    neg_sq, one_pow]
  have h1 : (2 : R) * ((N - j).choose 2 : R) =
      ((N : R) - (j : R)) * ((N : R) - (j : R) - 1) := by
    rw [two_mul_choose_two, Nat.cast_sub hj]
  have h2 : (2 : R) * (j.choose 2 : R) = (j : R) * ((j : R) - 1) := two_mul_choose_two j
  have hp : p = 1 - q := by linear_combination hpq
  calc
    (2 : R) * (lam ^ 2 * (((N - j).choose 2 : R) * q ^ 2 +
        ((N : R) - (j : R)) * (j : R) * (-1 : R) * p * q + (j.choose 2 : R) * p ^ 2))
      = lam ^ 2 * (((2 : R) * ((N - j).choose 2 : R)) * q ^ 2 +
          2 * ((N : R) - (j : R)) * (j : R) * (-1 : R) * p * q +
          ((2 : R) * (j.choose 2 : R)) * p ^ 2) := by ring
    _ = lam ^ 2 * ((((N : R) - (j : R)) * ((N : R) - (j : R) - 1)) * q ^ 2 +
          2 * ((N : R) - (j : R)) * (j : R) * (-1 : R) * p * q +
          ((j : R) * ((j : R) - 1)) * p ^ 2) := by rw [h1, h2]
    _ = (lam * ((j : R) - (N : R) * q)) ^ 2 +
          lam ^ 2 * (q - p) * ((j : R) - (N : R) * q) - (N : R) * (lam ^ 2 * p * q) := by
        subst hp; ring

/-- Exact identification between `TauCeti.krawtchouk` and `Krawtchouk.coeff` with parameters
`(Q, 1 / Q, (Q - 1) / Q)` over any field `K` where `(Q : K) ≠ 0`. -/
theorem krawtchouk_eq_coeff_bernoulli {K : Type*} [Field K] {Q : ℕ}
    (hQ : (Q : K) ≠ 0) (N n j : ℕ) :
    (TauCeti.krawtchouk Q N n j : K) =
      Krawtchouk.coeff (Q : K) (1 / (Q : K)) (((Q : K) - 1) / (Q : K)) n j N := by
  rw [Krawtchouk.tauCeti_cast_eq_coeff, Krawtchouk.coeff_def, Krawtchouk.coeff_def,
    one_pow, one_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hpow : (Q : K) ^ n = (Q : K) ^ i * (Q : K) ^ (n - i) := by
    rw [← pow_add, Nat.add_sub_cancel' hin]
  have hterm :
      (Q : K) ^ n * (1 / (Q : K)) ^ i * (((Q : K) - 1) / (Q : K)) ^ (n - i) =
        ((Q : K) - 1) ^ (n - i) := by
    rw [hpow, div_pow, div_pow, one_pow]
    field_simp [hQ]
  calc
    ((N - j).choose (n - i) : K) * (j.choose i : K) * (-1 : K) ^ i * (1 : K) ^ i *
        ((Q : K) - 1) ^ (n - i)
      = ((N - j).choose (n - i) : K) * (j.choose i : K) * (-1 : K) ^ i *
          ((Q : K) ^ n * (1 / (Q : K)) ^ i * (((Q : K) - 1) / (Q : K)) ^ (n - i)) := by
        rw [one_pow, mul_one, hterm]
    _ = (Q : K) ^ n * (((N - j).choose (n - i) : K) * (j.choose i : K) * (-1 : K) ^ i *
          (1 / (Q : K)) ^ i * (((Q : K) - 1) / (Q : K)) ^ (n - i)) := by ring

private lemma inv_add_sub_one_div_self {K : Type*} [Field K] {Q : ℕ} (hQ : (Q : K) ≠ 0) :
    (1 / (Q : K)) + (((Q : K) - 1) / (Q : K)) = 1 := by
  field_simp [hQ]; ring

/-- Degree-one Krawtchouk evaluation in terms of `Krawtchouk.bernoulliMean`. -/
theorem krawtchouk_one_eq_bernoulliMean {K : Type*} [Field K] {Q : ℕ}
    (hQ : (Q : K) ≠ 0) {j N : ℕ} (hj : j ≤ N) :
    (TauCeti.krawtchouk Q N 1 j : K) =
      (Q : K) * ((N : K) * Krawtchouk.bernoulliMean (1 : K) (((Q : K) - 1) / (Q : K)) -
        (j : K)) := by
  rw [krawtchouk_eq_coeff_bernoulli hQ,
    coeff_one_eq_bernoulliMean_compl (Q : K) hj (inv_add_sub_one_div_self hQ)]

/-- Degree-one Krawtchouk evaluation via `1 - Krawtchouk.bernoulliMean 1 (1 / Q)`. -/
theorem krawtchouk_one_eq_sub_bernoulliMean {K : Type*} [Field K] {Q : ℕ}
    (hQ : (Q : K) ≠ 0) {j N : ℕ} (hj : j ≤ N) :
    (TauCeti.krawtchouk Q N 1 j : K) =
      (Q : K) * ((N : K) * (1 - Krawtchouk.bernoulliMean (1 : K) (1 / (Q : K))) - (j : K)) := by
  rw [krawtchouk_eq_coeff_bernoulli hQ,
    coeff_one_eq_bernoulliMean (Q : K) hj (inv_add_sub_one_div_self hQ)]

/-- Degree-two Krawtchouk centered variance identity via `Krawtchouk.bernoulliVar`. -/
theorem krawtchouk_two_eq_bernoulliVar {K : Type*} [Field K] {Q : ℕ}
    (hQ : (Q : K) ≠ 0) {j N : ℕ} (hj : j ≤ N) :
    (2 : K) * (TauCeti.krawtchouk Q N 2 j : K) =
      ((Q : K) * ((j : K) - (N : K) * Krawtchouk.bernoulliMean (1 : K)
          (((Q : K) - 1) / (Q : K)))) ^ 2 +
        (Q : K) ^ 2 * ((((Q : K) - 1) / (Q : K)) - 1 / (Q : K)) *
          ((j : K) - (N : K) * Krawtchouk.bernoulliMean (1 : K) (((Q : K) - 1) / (Q : K))) -
        (N : K) * Krawtchouk.bernoulliVar (Q : K) (1 / (Q : K)) (((Q : K) - 1) / (Q : K)) := by
  rw [krawtchouk_eq_coeff_bernoulli hQ,
    coeff_two_eq_centered_bernoulliVar (Q : K) hj (inv_add_sub_one_div_self hQ)]

private lemma cast_natCard_field_ne_zero (F K : Type*) [Field F] [Finite F]
    [Field K] [CharZero K] : (Nat.card F : K) ≠ 0 :=
  Nat.cast_ne_zero.mpr (Nat.card_pos (α := F)).ne'

private lemma sum_weightDistribution_cast {ι F K : Type*} [Fintype ι] [Field F] [Finite F]
    [DecidableEq F] [Field K] (C : Submodule F (ι → F)) :
    (∑ j ∈ Finset.range (Fintype.card ι + 1),
        ((C : Set (ι → F)).weightDistribution j : K)) = (Nat.card C : K) := by
  have h := congrArg (Nat.cast (R := K))
    (Set.sum_weightDistribution (C := (C : Set (ι → F))) (Set.toFinite _))
  push_cast at h
  exact h

private lemma macwilliams_cast {ι F K : Type*} [Fintype ι] [Field F] [Finite F]
    [DecidableEq F] [Field K] (w : ℕ) (C : Submodule F (ι → F)) :
    (Nat.card C : K) *
        ((Submodule.euclideanDual C : Set (ι → F)).weightDistribution w : K) =
      ∑ j ∈ Finset.range (Fintype.card ι + 1),
        ((C : Set (ι → F)).weightDistribution j : K) *
          (TauCeti.krawtchouk (Nat.card F) (Fintype.card ι) w j : K) := by
  have h := congrArg (Int.castRingHom K)
    (TauCeti.natCard_mul_weightDistribution_euclideanDual w C)
  simpa only [map_mul, map_natCast, map_sum, Int.coe_castRingHom] using h

/-- **MacWilliams first-moment Bernoulli identity**: for any finite linear code `C`, the first
Hamming-weight moment of `C` equals `|C| * μ₁ - (|C| / Q) * A₁(C⊥)`. -/
theorem macwilliams_firstMoment_bernoulliMean {ι F K : Type*} [Fintype ι] [Field F]
    [Finite F] [DecidableEq F] [Field K] [CharZero K] (C : Submodule F (ι → F)) :
    let Q : ℕ := Nat.card F
    let N : ℕ := Fintype.card ι
    let q : K := ((Q : K) - 1) / (Q : K)
    let μ₁ : K := (N : K) * Krawtchouk.bernoulliMean (1 : K) q
    ∑ j ∈ Finset.range (N + 1), (j : K) * ((C : Set (ι → F)).weightDistribution j : K) =
      (Nat.card C : K) * μ₁ -
        ((Nat.card C : K) / (Q : K)) *
          ((Submodule.euclideanDual C : Set (ι → F)).weightDistribution 1 : K) := by
  intro Q N q μ₁
  have hQ : (Q : K) ≠ 0 := cast_natCard_field_ne_zero F K
  have hmac := macwilliams_cast (K := K) 1 C
  have hsumK :
      (∑ j ∈ Finset.range (N + 1),
          ((C : Set (ι → F)).weightDistribution j : K) *
            (TauCeti.krawtchouk Q N 1 j : K)) =
        (Q : K) * (μ₁ * (Nat.card C : K) -
          ∑ j ∈ Finset.range (N + 1),
            (j : K) * ((C : Set (ι → F)).weightDistribution j : K)) := by
    have hcongr :
        (∑ j ∈ Finset.range (N + 1),
            ((C : Set (ι → F)).weightDistribution j : K) *
              (TauCeti.krawtchouk Q N 1 j : K)) =
          ∑ j ∈ Finset.range (N + 1),
            ((Q : K) * (μ₁ * ((C : Set (ι → F)).weightDistribution j : K)) -
              (Q : K) * ((j : K) * ((C : Set (ι → F)).weightDistribution j : K))) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [krawtchouk_one_eq_bernoulliMean hQ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]
      dsimp only [μ₁, q]; ring
    rw [hcongr, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
      sum_weightDistribution_cast]
    ring
  change (Nat.card C : K) *
      ((Submodule.euclideanDual C : Set (ι → F)).weightDistribution 1 : K) =
    ∑ j ∈ Finset.range (N + 1),
      ((C : Set (ι → F)).weightDistribution j : K) * (TauCeti.krawtchouk Q N 1 j : K) at hmac
  rw [hsumK] at hmac
  apply eq_sub_of_add_eq
  refine mul_left_cancel₀ hQ ?_
  field_simp [hQ]
  linear_combination hmac

/-- **MacWilliams centered second-moment Bernoulli identity**: expresses the centered variance
sum `∑ j, (j - μ₁)^2 * A_j(C)` through `|C| * σ²` plus linear terms in `A₁(C⊥)` and `A₂(C⊥)`. -/
theorem macwilliams_secondCenteredMoment_bernoulliVar {ι F K : Type*} [Fintype ι] [Field F]
    [Finite F] [DecidableEq F] [Field K] [CharZero K] (C : Submodule F (ι → F)) :
    let Q : ℕ := Nat.card F
    let N : ℕ := Fintype.card ι
    let μ₁ : K := (N : K) * Krawtchouk.bernoulliMean (1 : K) (((Q : K) - 1) / (Q : K))
    let σsq : K :=
      (N : K) * Krawtchouk.bernoulliVar (1 : K) (1 / (Q : K)) (((Q : K) - 1) / (Q : K))
    ∑ j ∈ Finset.range (N + 1),
        ((j : K) - μ₁) ^ 2 * ((C : Set (ι → F)).weightDistribution j : K) =
      (Nat.card C : K) * σsq +
        ((Q : K) - 2) / (Q : K) * ((Nat.card C : K) / (Q : K)) *
          ((Submodule.euclideanDual C : Set (ι → F)).weightDistribution 1 : K) +
        (2 * (Nat.card C : K) / (Q : K) ^ 2) *
          ((Submodule.euclideanDual C : Set (ι → F)).weightDistribution 2 : K) := by
  intro Q N μ₁ σsq
  let p : K := 1 / (Q : K)
  let q : K := ((Q : K) - 1) / (Q : K)
  have hQ : (Q : K) ≠ 0 := cast_natCard_field_ne_zero F K
  have hQ2 : (Q : K) ^ 2 ≠ 0 := pow_ne_zero 2 hQ
  have hfirst := macwilliams_firstMoment_bernoulliMean (K := K) C
  have hcenter1 :
      ∑ j ∈ Finset.range (N + 1),
          ((j : K) - μ₁) * ((C : Set (ι → F)).weightDistribution j : K) =
        -((Nat.card C : K) / (Q : K)) *
          ((Submodule.euclideanDual C : Set (ι → F)).weightDistribution 1 : K) := by
    have hsplit :
        (∑ j ∈ Finset.range (N + 1),
            ((j : K) - μ₁) * ((C : Set (ι → F)).weightDistribution j : K)) =
          ∑ j ∈ Finset.range (N + 1),
            ((j : K) * ((C : Set (ι → F)).weightDistribution j : K) -
              μ₁ * ((C : Set (ι → F)).weightDistribution j : K)) :=
      Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsplit, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_weightDistribution_cast, hfirst]
    ring
  have hmac2 := macwilliams_cast (K := K) 2 C
  change (Nat.card C : K) *
      ((Submodule.euclideanDual C : Set (ι → F)).weightDistribution 2 : K) =
    ∑ j ∈ Finset.range (N + 1),
      ((C : Set (ι → F)).weightDistribution j : K) * (TauCeti.krawtchouk Q N 2 j : K) at hmac2
  have h2sum :
      (2 : K) * ((Nat.card C : K) *
          ((Submodule.euclideanDual C : Set (ι → F)).weightDistribution 2 : K)) =
        (Q : K) ^ 2 * ∑ j ∈ Finset.range (N + 1),
            ((j : K) - μ₁) ^ 2 * ((C : Set (ι → F)).weightDistribution j : K) +
          (Q : K) ^ 2 * (q - p) * ∑ j ∈ Finset.range (N + 1),
            ((j : K) - μ₁) * ((C : Set (ι → F)).weightDistribution j : K) -
          (Q : K) ^ 2 * σsq * (Nat.card C : K) := by
    rw [hmac2, Finset.mul_sum]
    have hcongr :
        (∑ j ∈ Finset.range (N + 1), (2 : K) *
            (((C : Set (ι → F)).weightDistribution j : K) * (TauCeti.krawtchouk Q N 2 j : K))) =
          ∑ j ∈ Finset.range (N + 1),
            ((Q : K) ^ 2 * (((j : K) - μ₁) ^ 2 * ((C : Set (ι → F)).weightDistribution j : K)) +
              (Q : K) ^ 2 * (q - p) *
                (((j : K) - μ₁) * ((C : Set (ι → F)).weightDistribution j : K)) -
              (Q : K) ^ 2 * σsq * ((C : Set (ι → F)).weightDistribution j : K)) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have h2 := krawtchouk_two_eq_bernoulliVar hQ
        (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
      have hvar : Krawtchouk.bernoulliVar (Q : K) p q =
          (Q : K) ^ 2 * Krawtchouk.bernoulliVar (1 : K) p q := by
        simp only [Krawtchouk.bernoulliVar_eq]; ring
      dsimp only [μ₁, σsq, p, q] at h2 hvar ⊢
      rw [mul_left_comm (2 : K), h2, hvar]
      ring
    rw [hcongr, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, ← Finset.mul_sum, sum_weightDistribution_cast]
  rw [hcenter1, show q - p = ((Q : K) - 2) / (Q : K) by dsimp only [p, q]; field_simp [hQ]; ring]
    at h2sum
  refine mul_left_cancel₀ hQ2 ?_
  field_simp [hQ] at h2sum ⊢
  linear_combination -h2sum

/-- **Strength-2 exact moment corollary**: when `A₁(C⊥) = A₂(C⊥) = 0`, the first and centered
second moments of `C` equal `|C| * μ₁` and `|C| * σ²` identically. -/
theorem macwilliams_bernoulliMeanVar_of_strengthTwo {ι F K : Type*} [Fintype ι] [Field F]
    [Finite F] [DecidableEq F] [Field K] [CharZero K] (C : Submodule F (ι → F))
    (h1 : (Submodule.euclideanDual C : Set (ι → F)).weightDistribution 1 = 0)
    (h2 : (Submodule.euclideanDual C : Set (ι → F)).weightDistribution 2 = 0) :
    let Q : ℕ := Nat.card F
    let N : ℕ := Fintype.card ι
    let μ₁ : K := (N : K) * Krawtchouk.bernoulliMean (1 : K) (((Q : K) - 1) / (Q : K))
    let σsq : K :=
      (N : K) * Krawtchouk.bernoulliVar (1 : K) (1 / (Q : K)) (((Q : K) - 1) / (Q : K))
    ∑ j ∈ Finset.range (N + 1), (j : K) * ((C : Set (ι → F)).weightDistribution j : K) =
        (Nat.card C : K) * μ₁ ∧
      ∑ j ∈ Finset.range (N + 1),
          ((j : K) - μ₁) ^ 2 * ((C : Set (ι → F)).weightDistribution j : K) =
        (Nat.card C : K) * σsq := by
  have hfirst := macwilliams_firstMoment_bernoulliMean (K := K) C
  have hsecond := macwilliams_secondCenteredMoment_bernoulliVar (K := K) C
  rw [h1] at hfirst
  rw [h1, h2] at hsecond
  simp only [Nat.cast_zero, mul_zero, sub_zero, add_zero] at hfirst hsecond
  exact ⟨hfirst, hsecond⟩

/-- Counterexample showing necessity of `A₁(C⊥) = 0` for the mean weight to equal `N / 2`: for the
1-dimensional coordinate code `C₀ = span {e₀}` in `Fin 3 → ZMod 2`, `A₁(C₀⊥) ≠ 0` and its average
weight `1 / 2` strictly differs from `3 * bernoulliMean 1 (1 / 2) = 3 / 2`. -/
theorem oneDimCoordCode_firstMoment_ne_bernoulliMean :
    let e₀ : Fin 3 → ZMod 2 := fun i ↦ if i = 0 then (1 : ZMod 2) else 0
    let C₀ : Submodule (ZMod 2) (Fin 3 → ZMod 2) := Submodule.span (ZMod 2) {e₀}
    (Submodule.euclideanDual C₀ : Set (Fin 3 → ZMod 2)).weightDistribution 1 ≠ 0 ∧
      (∑ j ∈ Finset.range 4, (j : ℚ) *
          ((C₀ : Set (Fin 3 → ZMod 2)).weightDistribution j : ℚ)) / (Nat.card C₀ : ℚ) = 1 / 2 ∧
      (∑ j ∈ Finset.range 4, (j : ℚ) *
          ((C₀ : Set (Fin 3 → ZMod 2)).weightDistribution j : ℚ)) / (Nat.card C₀ : ℚ) ≠
        (3 : ℚ) * Krawtchouk.bernoulliMean (1 : ℚ) (1 / 2) := by
  let e₀ : Fin 3 → ZMod 2 := fun i ↦ if i = 0 then (1 : ZMod 2) else 0
  let C₀ : Submodule (ZMod 2) (Fin 3 → ZMod 2) := Submodule.span (ZMod 2) {e₀}
  let e₁ : Fin 3 → ZMod 2 := fun i ↦ if i = 1 then (1 : ZMod 2) else 0
  have he₁_dual : e₁ ∈ Submodule.euclideanDual C₀ := by
    rw [Submodule.mem_euclideanDual_span]
    rintro x rfl
    simp [dotProduct, e₀, e₁]
  have hdual1_ne : (Submodule.euclideanDual C₀ : Set (Fin 3 → ZMod 2)).weightDistribution 1 ≠ 0 :=
    (Set.weightDistribution_ne_zero_iff (Set.toFinite _)).mpr ⟨e₁, he₁_dual, by decide⟩
  have hmem_iff : ∀ x : Fin 3 → ZMod 2, x ∈ C₀ ↔ x = 0 ∨ x = e₀ := by
    intro x
    rw [Submodule.mem_span_singleton]
    refine ⟨fun ⟨c, hc⟩ ↦ ?_, ?_⟩
    · subst hc; fin_cases c
      · exact Or.inl (zero_smul (ZMod 2) e₀)
      · exact Or.inr (one_smul (ZMod 2) e₀)
    · rintro (rfl | rfl)
      · exact ⟨0, zero_smul (ZMod 2) e₀⟩
      · exact ⟨1, one_smul (ZMod 2) e₀⟩
  have hC₀_equiv : C₀ ≃ ZMod 2 :=
    { toFun := fun x ↦ x.1 0
      invFun := fun c ↦ ⟨c • e₀, Submodule.smul_mem C₀ c (Submodule.subset_span rfl)⟩
      left_inv := fun ⟨x, hx⟩ ↦ by
        rcases (hmem_iff x).mp hx with rfl | rfl
        · exact Subtype.ext (by simp)
        · exact Subtype.ext (by simp [e₀])
      right_inv := fun _ ↦ by simp [e₀] }
  have hcard : Nat.card C₀ = 2 := by rw [Nat.card_congr hC₀_equiv, Nat.card_zmod]
  have hw0 : (C₀ : Set (Fin 3 → ZMod 2)).weightDistribution 0 = 1 :=
    Set.weightDistribution_zero C₀.zero_mem
  have hw1 : (C₀ : Set (Fin 3 → ZMod 2)).weightDistribution 1 = 1 := by
    rw [Set.weightDistribution_def, Nat.card_eq_one_iff_exists]
    refine ⟨⟨e₀, Submodule.subset_span rfl, by decide⟩, fun ⟨x, hx, hwt⟩ ↦ Subtype.ext ?_⟩
    rcases (hmem_iff x).mp hx with rfl | rfl
    · simp at hwt
    · rfl
  have hw_zero (w : ℕ) (hw0' : w ≠ 0) (hw1' : w ≠ 1) :
      (C₀ : Set (Fin 3 → ZMod 2)).weightDistribution w = 0 := by
    rw [Set.weightDistribution_def, Nat.card_eq_zero]
    refine Or.inl ⟨fun ⟨x, hx, hwt⟩ ↦ ?_⟩
    rcases (hmem_iff x).mp hx with rfl | rfl
    · simp at hwt; exact hw0' hwt.symm
    · exact hw1' ((by decide : hammingNorm e₀ = 1) ▸ hwt.symm)
  have hmean :
      (∑ j ∈ Finset.range 4, (j : ℚ) *
          ((C₀ : Set (Fin 3 → ZMod 2)).weightDistribution j : ℚ)) / (Nat.card C₀ : ℚ) = 1 / 2 := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one, hw0, hw1, hw_zero 2 (by decide) (by decide),
      hw_zero 3 (by decide) (by decide), hcard]
    norm_num
  have hber : (3 : ℚ) * Krawtchouk.bernoulliMean (1 : ℚ) (1 / 2) = 3 / 2 := by
    norm_num [Krawtchouk.bernoulliMean_eq]
  refine ⟨hdual1_ne, hmean, ?_⟩
  rw [hmean, hber]
  norm_num

end BernoulliMoments

end PaperLib.InformationTheory.Coding

end
