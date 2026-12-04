/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.OrthogonalPolynomials.ChebyshevRescaled
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Eval.Defs

import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Chebyshev Divisibility Periodicity, Pascal-Reflection Positivity, and Cleared Meanders

This file establishes three elementary algebraic and combinatorial pillars used to specialize
Di Francesco's cleared polynomial meander determinant identity in `ℤ[X]` to arbitrary fields `K`
of characteristic zero, including at roots of the monic second-kind Chebyshev polynomials
`P_r ∈ R[X]`:

1. **Chebyshev algebraic identities, squarefreeness, and divisibility periodicity**: the Cassini
   identity `P_{r + 1}^2 - P_r P_{r + 2} = 1`, addition law, boundary values at `±2`, differential
   identity `(X^2 - 4) P_r' = r X P_r - 2(r + 1) P_{r - 1}`, squarefreeness of `P_r` over `ℚ[X]`,
   and divisibility periodicity `q ∣ P_r ↔ m ∣ (r + 1)` for irreducible `q ∈ ℚ[X]`.
2. **Pascal-reflection positivity of cyclotomic meander defect sums**: comparison between
   upper-half-plane ballot walks and strip-restricted signed walks, proving
   `1 ≤ ∑_{1 ≤ r ≤ k, m ∣ r + 1} d_{k, r}` for all `k ≥ 1` and `2 ≤ m ≤ k + 1`.
3. **Unconditional characteristic-zero specialization**: evaluating cleared identities
   `D(X) ∏ P_r(X)^{(-d_{k, r})^+} = ∏ P_r(X)^{(d_{k, r})^+}` at every `x : K` (both away from and
   at Chebyshev roots).

## Main declarations

* `PaperLib.Finpartition.meanderChebyshev_cassini`,
  `PaperLib.Finpartition.meanderChebyshev_add_shift`,
  `PaperLib.Finpartition.meanderChebyshev_eval_two`,
  `PaperLib.Finpartition.meanderChebyshev_eval_neg_two`,
  `PaperLib.Finpartition.X_sq_sub_four_mul_derivative_meanderChebyshev`,
  `PaperLib.Finpartition.not_sq_dvd_meanderChebyshev_rat`,
  `PaperLib.Finpartition.irreducible_dvd_meanderChebyshev_iff`
* `PaperLib.Finpartition.cInt`, `PaperLib.Finpartition.walkStep`, `PaperLib.Finpartition.walkPlus`,
  `PaperLib.Finpartition.walkStrip`, `PaperLib.Finpartition.walkDiff`,
  `PaperLib.Finpartition.ballotF`, `PaperLib.Finpartition.ballotF_def`,
  `PaperLib.Finpartition.ballotExpD`,
  `PaperLib.Finpartition.ballotF_int_eq`, `PaperLib.Finpartition.ballotExpD_eq_diff`,
  `PaperLib.Finpartition.walkPlus_nonneg`, `PaperLib.Finpartition.walkPlus_ballot_pos`,
  `PaperLib.Finpartition.walkDiff_two_mul_zero`,
  `PaperLib.Finpartition.one_le_sum_ballotExpD_dvd`
* `PaperLib.Finpartition.eval_cleared_meander_eq_zpow`,
  `PaperLib.Finpartition.eval_meander_eq_zpow_of_unit_walk`

## References

- P. Di Francesco, "Meander determinants," *Comm. Math. Phys.* **191** (1998), no. 3, 543–583,
  Theorem 1.
-/

open Finset Polynomial PaperLib.Polynomial.Chebyshev
open scoped Polynomial

namespace PaperLib.Finpartition

public section

/-! ### 1. Chebyshev Algebraic Identities, Squarefreeness, and Periodicity -/

section ChebyshevAlgebra

/-- Mapping coefficients along a ring homomorphism preserves `Finpartition.meanderChebyshev`. -/
theorem map_meanderChebyshev {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    ∀ r : ℕ, (meanderChebyshev R r).map f = meanderChebyshev S r
  | 0 => by rw [meanderChebyshev_zero, Polynomial.map_one, meanderChebyshev_zero]
  | 1 => by rw [meanderChebyshev_one, Polynomial.map_X, meanderChebyshev_one]
  | r + 2 => by
      rw [meanderChebyshev_add_two, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_X,
        map_meanderChebyshev f (r + 1), map_meanderChebyshev f r, meanderChebyshev_add_two]

private lemma monic_meanderChebyshev_local {R : Type*} [CommRing R] :
    ∀ r : ℕ, (meanderChebyshev R r).Monic
  | 0 => by rw [meanderChebyshev_zero]; exact Polynomial.monic_one
  | 1 => by rw [meanderChebyshev_one]; exact Polynomial.monic_X
  | r + 2 => by
      by_cases hN : Nontrivial R
      · have hdeg : ∀ s : ℕ,
            (meanderChebyshev R s).Monic ∧ (meanderChebyshev R s).natDegree = s := by
          intro s
          induction s using Nat.strongRecOn with
          | ind s ih =>
              match s with
              | 0 =>
                  rw [meanderChebyshev_zero]
                  exact ⟨Polynomial.monic_one, Polynomial.natDegree_one⟩
              | 1 =>
                  rw [meanderChebyshev_one]
                  exact ⟨Polynomial.monic_X, Polynomial.natDegree_X⟩
              | s + 2 =>
                  have hm1 := (ih (s + 1) (by omega)).1
                  have hd1 := (ih (s + 1) (by omega)).2
                  have hm0 := (ih s (by omega)).1
                  have hd0 := (ih s (by omega)).2
                  have hX_monic : (Polynomial.X * meanderChebyshev R (s + 1)).Monic :=
                    Polynomial.monic_X.mul hm1
                  have hX_deg :
                      (Polynomial.X * meanderChebyshev R (s + 1)).natDegree = s + 2 := by
                    rw [Polynomial.monic_X.natDegree_mul hm1, Polynomial.natDegree_X, hd1]
                    omega
                  have hlt_nat : (meanderChebyshev R s).natDegree <
                      (Polynomial.X * meanderChebyshev R (s + 1)).natDegree := by omega
                  have hlt : (meanderChebyshev R s).degree <
                      (Polynomial.X * meanderChebyshev R (s + 1)).degree := by
                    rw [Polynomial.degree_eq_natDegree hm0.ne_zero,
                      Polynomial.degree_eq_natDegree hX_monic.ne_zero]
                    exact WithBot.coe_lt_coe.mpr hlt_nat
                  rw [meanderChebyshev_add_two]
                  exact ⟨hX_monic.sub_of_left hlt,
                    (Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt_nat).trans hX_deg⟩
        exact (hdeg (r + 2)).1
      · rw [not_nontrivial_iff_subsingleton] at hN; exact Subsingleton.elim _ _

/-- **Cassini identity** for `meanderChebyshev`: `P_{r + 1}^2 - P_r * P_{r + 2} = 1` in `R[X]`. -/
theorem meanderChebyshev_cassini (R : Type*) [CommRing R] :
    ∀ r : ℕ,
      meanderChebyshev R (r + 1) ^ 2 - meanderChebyshev R r * meanderChebyshev R (r + 2) = 1
  | 0 => by
      rw [meanderChebyshev_zero, meanderChebyshev_one, meanderChebyshev_add_two,
        meanderChebyshev_one, meanderChebyshev_zero]
      ring
  | r + 1 => by
      have ih := meanderChebyshev_cassini R r
      have h1 := meanderChebyshev_add_two R r
      have h2 := meanderChebyshev_add_two R (r + 1)
      linear_combination ih + meanderChebyshev R (r + 2) * h1 -
        meanderChebyshev R (r + 1) * h2

private lemma meanderChebyshev_add_shift_pair (R : Type*) [CommRing R] (a b : ℕ) :
    meanderChebyshev R (a + b + 2) =
        meanderChebyshev R (a + 1) * meanderChebyshev R (b + 1) -
          meanderChebyshev R a * meanderChebyshev R b ∧
      meanderChebyshev R (a + (b + 1) + 2) =
        meanderChebyshev R (a + 1) * meanderChebyshev R (b + 2) -
          meanderChebyshev R a * meanderChebyshev R (b + 1) := by
  induction b with
  | zero =>
      refine ⟨?_, ?_⟩
      · rw [add_zero, meanderChebyshev_add_two, meanderChebyshev_one, meanderChebyshev_zero]
        ring
      · rw [show a + 1 + 2 = (a + 1) + 2 by omega, meanderChebyshev_add_two,
          meanderChebyshev_add_two R a, meanderChebyshev_add_two R 0,
          meanderChebyshev_one, meanderChebyshev_zero]
        ring
  | succ b ih =>
      refine ⟨ih.2, ?_⟩
      have hrec : meanderChebyshev R (a + (b + 2) + 2) =
          Polynomial.X * meanderChebyshev R (a + (b + 1) + 2) -
            meanderChebyshev R (a + b + 2) := by
        rw [show a + (b + 2) + 2 = (a + b + 2) + 2 by omega, meanderChebyshev_add_two,
          show a + b + 2 + 1 = a + (b + 1) + 2 by omega]
      rw [hrec, ih.2, ih.1, meanderChebyshev_add_two R (b + 1), meanderChebyshev_add_two R b]
      ring

/-- **Chebyshev addition law**: for `a ≥ 1` and `b : ℕ`,
`P_{a + b + 1} = P_a * P_{b + 1} - P_{a - 1} * P_b` in `R[X]`. -/
theorem meanderChebyshev_add_shift (R : Type*) [CommRing R] {a : ℕ} (ha : 1 ≤ a) (b : ℕ) :
    meanderChebyshev R (a + b + 1) =
      meanderChebyshev R a * meanderChebyshev R (b + 1) -
        meanderChebyshev R (a - 1) * meanderChebyshev R b := by
  obtain ⟨a', rfl⟩ := Nat.exists_eq_add_of_le' ha
  simpa [add_comm, add_left_comm, add_assoc] using
    (meanderChebyshev_add_shift_pair R a' b).1

private lemma meanderChebyshev_eval_two_pair (R : Type*) [CommRing R] (r : ℕ) :
    (meanderChebyshev R r).eval 2 = (r + 1 : R) ∧
      (meanderChebyshev R (r + 1)).eval 2 = (r + 2 : R) := by
  induction r with
  | zero =>
      rw [meanderChebyshev_zero, meanderChebyshev_one]
      simp only [eval_one, eval_X, Nat.cast_zero, zero_add]
      norm_num
  | succ r ih =>
      refine ⟨by rw [ih.2]; push_cast; ring, ?_⟩
      rw [meanderChebyshev_add_two, eval_sub, eval_mul, eval_X, ih.2, ih.1]
      push_cast; ring

/-- Boundary evaluation at `2`: `(meanderChebyshev R r).eval 2 = r + 1`. -/
theorem meanderChebyshev_eval_two (R : Type*) [CommRing R] (r : ℕ) :
    (meanderChebyshev R r).eval 2 = (r + 1 : R) :=
  (meanderChebyshev_eval_two_pair R r).1

private lemma meanderChebyshev_eval_neg_two_pair (R : Type*) [CommRing R] (r : ℕ) :
    (meanderChebyshev R r).eval (-2) = (-1 : R) ^ r * (r + 1 : R) ∧
      (meanderChebyshev R (r + 1)).eval (-2) = (-1 : R) ^ (r + 1) * (r + 2 : R) := by
  induction r with
  | zero =>
      rw [meanderChebyshev_zero, meanderChebyshev_one]
      simp only [eval_one, eval_X, pow_zero, pow_one, Nat.cast_zero, zero_add, mul_one]
      norm_num
  | succ r ih =>
      refine ⟨by rw [ih.2]; push_cast; ring, ?_⟩
      rw [meanderChebyshev_add_two, eval_sub, eval_mul, eval_X, ih.2, ih.1,
        pow_succ (-1 : R) (r + 1), pow_succ (-1 : R) r]
      push_cast; ring

/-- Boundary evaluation at `-2`: `(meanderChebyshev R r).eval (-2) = (-1)^r * (r + 1)`. -/
theorem meanderChebyshev_eval_neg_two (R : Type*) [CommRing R] (r : ℕ) :
    (meanderChebyshev R r).eval (-2) = (-1 : R) ^ r * (r + 1 : R) :=
  (meanderChebyshev_eval_neg_two_pair R r).1

private lemma derivative_meanderChebyshev_pair (R : Type*) [CommRing R] (m : ℕ) :
    (Polynomial.X ^ 2 - 4) * Polynomial.derivative (meanderChebyshev R (m + 1)) =
        (((m + 1 : ℕ) : R[X]) * Polynomial.X * meanderChebyshev R (m + 1) -
          (2 * ((m + 2 : ℕ) : R[X])) * meanderChebyshev R m) ∧
      (Polynomial.X ^ 2 - 4) * Polynomial.derivative (meanderChebyshev R (m + 2)) =
        (((m + 2 : ℕ) : R[X]) * Polynomial.X * meanderChebyshev R (m + 2) -
          (2 * ((m + 3 : ℕ) : R[X])) * meanderChebyshev R (m + 1)) := by
  induction m with
  | zero =>
      refine ⟨?_, ?_⟩
      · rw [zero_add, meanderChebyshev_one, meanderChebyshev_zero, Polynomial.derivative_X]
        push_cast; ring
      · rw [zero_add, meanderChebyshev_add_two, meanderChebyshev_one, meanderChebyshev_zero,
          Polynomial.derivative_sub, Polynomial.derivative_mul, Polynomial.derivative_X,
          Polynomial.derivative_one]
        push_cast; ring
  | succ m ih =>
      refine ⟨ih.2, ?_⟩
      have hderiv : Polynomial.derivative (meanderChebyshev R (m + 3)) =
          meanderChebyshev R (m + 2) +
            Polynomial.X * Polynomial.derivative (meanderChebyshev R (m + 2)) -
            Polynomial.derivative (meanderChebyshev R (m + 1)) := by
        rw [meanderChebyshev_add_two R (m + 1), Polynomial.derivative_sub,
          Polynomial.derivative_mul, Polynomial.derivative_X]
        ring
      have hrec0 : meanderChebyshev R m =
          Polynomial.X * meanderChebyshev R (m + 1) - meanderChebyshev R (m + 2) := by
        rw [meanderChebyshev_add_two R m]; ring
      have hrec1 : meanderChebyshev R (m + 3) =
          Polynomial.X * meanderChebyshev R (m + 2) - meanderChebyshev R (m + 1) :=
        meanderChebyshev_add_two R (m + 1)
      have hm1 := ih.1
      have hm2 := ih.2
      rw [hderiv, hrec1]
      have hlhs : (Polynomial.X ^ 2 - 4) *
          (meanderChebyshev R (m + 2) +
            Polynomial.X * Polynomial.derivative (meanderChebyshev R (m + 2)) -
            Polynomial.derivative (meanderChebyshev R (m + 1))) =
          (Polynomial.X ^ 2 - 4) * meanderChebyshev R (m + 2) +
            Polynomial.X * ((Polynomial.X ^ 2 - 4) *
              Polynomial.derivative (meanderChebyshev R (m + 2))) -
            (Polynomial.X ^ 2 - 4) * Polynomial.derivative (meanderChebyshev R (m + 1)) := by
        ring
      rw [hlhs, hm2, hm1, hrec0]
      push_cast
      ring

/-- **Differential identity** for `meanderChebyshev`: for `1 ≤ r`,
`(X^2 - 4) * P_r' = r * X * P_r - 2 * (r + 1) * P_{r - 1}` in `R[X]`. -/
theorem X_sq_sub_four_mul_derivative_meanderChebyshev (R : Type*) [CommRing R] {r : ℕ}
    (hr : 1 ≤ r) :
    (Polynomial.X ^ 2 - 4) * Polynomial.derivative (meanderChebyshev R r) =
      ((r : ℕ) : R[X]) * Polynomial.X * meanderChebyshev R r -
        2 * (((r + 1 : ℕ) : R[X])) * meanderChebyshev R (r - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hr
  rw [Nat.add_sub_cancel, show m + 1 + 1 = m + 2 by omega]
  exact (derivative_meanderChebyshev_pair R m).1

/-- **Squarefreeness over `ℚ`**: no irreducible polynomial `q ∈ ℚ[X]` has its square dividing
`meanderChebyshev ℚ r`. -/
theorem not_sq_dvd_meanderChebyshev_rat (q : ℚ[X]) (hq : Irreducible q) (r : ℕ) :
    ¬ (q ^ 2 ∣ meanderChebyshev ℚ r) := by
  cases r with
  | zero =>
      intro hdvd
      rw [meanderChebyshev_zero] at hdvd
      exact hq.not_isUnit (isUnit_of_dvd_one (dvd_trans (dvd_pow_self q (by decide : 2 ≠ 0)) hdvd))
  | succ r =>
      intro hdvd
      rcases hdvd with ⟨h, hP⟩
      have hqP : q ∣ meanderChebyshev ℚ (r + 1) :=
        dvd_trans (dvd_pow_self q (by decide : 2 ≠ 0)) ⟨h, hP⟩
      have hqD : q ∣ Polynomial.derivative (meanderChebyshev ℚ (r + 1)) := by
        rw [hP, pow_two, mul_assoc, Polynomial.derivative_mul]
        exact dvd_add (dvd_mul_of_dvd_right (dvd_mul_right q h) _) (dvd_mul_right q _)
      have hnot_eval : ∀ (a : ℚ), (Polynomial.X - Polynomial.C a ∣ q) →
          (meanderChebyshev ℚ (r + 1)).eval a ≠ 0 → False := by
        intro a ha hne
        have hq0 : q.eval a = 0 := by
          rcases ha with ⟨g, hg⟩
          rw [hg, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
            sub_self, zero_mul]
        have hP0 : (meanderChebyshev ℚ (r + 1)).eval a = 0 := by
          rcases hqP with ⟨g, hg⟩
          rw [hg, Polynomial.eval_mul, hq0, zero_mul]
        exact hne hP0
      have hnot_two : ¬ (Polynomial.X - Polynomial.C (2 : ℚ) ∣ q) := fun ha ↦
        hnot_eval 2 ha (by rw [meanderChebyshev_eval_two]; positivity)
      have hnot_neg_two : ¬ (Polynomial.X - Polynomial.C (-2 : ℚ) ∣ q) := fun ha ↦
        hnot_eval (-2) ha (by
          rw [meanderChebyshev_eval_neg_two]
          exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (by positivity))
      have hq_prime : Prime q := UniqueFactorizationMonoid.irreducible_iff_prime.mp hq
      have hnot_Xsq : ¬ (q ∣ Polynomial.X ^ 2 - 4) := by
        intro hqX
        have hfac : Polynomial.X ^ 2 - 4 =
            (Polynomial.X - Polynomial.C (2 : ℚ)) * (Polynomial.X - Polynomial.C (-2 : ℚ)) := by
          simp only [map_neg, map_ofNat, sub_neg_eq_add]
          ring
        rw [hfac] at hqX
        have hlin_dvd : ∀ {a : ℚ}, (q ∣ Polynomial.X - Polynomial.C a) →
            Polynomial.X - Polynomial.C a ∣ q := by
          intro a hqa
          rcases hqa with ⟨u, hu⟩
          have hu_unit : IsUnit u :=
            ((Polynomial.irreducible_X_sub_C a).isUnit_or_isUnit hu).resolve_left hq.not_isUnit
          obtain ⟨v, hv⟩ := hu_unit
          refine ⟨(v⁻¹ : (ℚ[X])ˣ), ?_⟩
          have hmul1 : (v : ℚ[X]) * ((v⁻¹ : (ℚ[X])ˣ) : ℚ[X]) = 1 := by
            rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
          calc q = q * ((v : ℚ[X]) * ((v⁻¹ : (ℚ[X])ˣ) : ℚ[X])) := by rw [hmul1, mul_one]
            _ = (q * u) * ((v⁻¹ : (ℚ[X])ˣ) : ℚ[X]) := by rw [hv]; ring
            _ = (Polynomial.X - Polynomial.C a) * ((v⁻¹ : (ℚ[X])ˣ) : ℚ[X]) := by rw [← hu]
        rcases hq_prime.dvd_or_dvd hqX with h1 | h2
        · exact hnot_two (hlin_dvd h1)
        · exact hnot_neg_two (hlin_dvd h2)
      have hdiff := X_sq_sub_four_mul_derivative_meanderChebyshev ℚ (r := r + 1) (by omega)
      have hq_cP : q ∣ Polynomial.C (2 * ((r + 2 : ℕ) : ℚ)) * meanderChebyshev ℚ r := by
        have heq : Polynomial.C (2 * ((r + 2 : ℕ) : ℚ)) * meanderChebyshev ℚ r =
            ((r + 1 : ℕ) : ℚ[X]) * Polynomial.X * meanderChebyshev ℚ (r + 1) -
              (Polynomial.X ^ 2 - 4) * Polynomial.derivative (meanderChebyshev ℚ (r + 1)) := by
          rw [hdiff, Nat.add_sub_cancel]
          push_cast
          simp only [map_mul, map_ofNat, map_add, map_natCast]
          ring
        rw [heq]
        exact dvd_sub (dvd_mul_of_dvd_right hqP _) (dvd_mul_of_dvd_right hqD _)
      have hc_unit : IsUnit (Polynomial.C (2 * ((r + 2 : ℕ) : ℚ))) :=
        Polynomial.isUnit_C.mpr (Ne.isUnit (by positivity))
      have hq_prev : q ∣ meanderChebyshev ℚ r := by
        rcases hq_prime.dvd_or_dvd hq_cP with hc | hp
        · exact absurd (isUnit_of_dvd_unit hc hc_unit) hq.not_isUnit
        · exact hp
      have hcas := meanderChebyshev_cassini ℚ r
      have hq1 : q ∣ 1 := by
        rw [← hcas]
        exact dvd_sub (dvd_pow hqP (by decide : 2 ≠ 0)) (dvd_mul_of_dvd_left hq_prev _)
      exact hq.not_isUnit (isUnit_of_dvd_one hq1)

/-- **Divisibility periodicity over `ℚ`**: for any irreducible `q ∈ ℚ[X]` dividing some
`P_{r₀}` (`r₀ ≥ 1`), taking `m ≥ 2` minimal with `q ∣ P_{m - 1}` yields `m ≤ r₀ + 1` and
`q ∣ P_r ↔ m ∣ (r + 1)` for every `r : ℕ`. -/
theorem irreducible_dvd_meanderChebyshev_iff (q : ℚ[X]) (hq : Irreducible q) {r₀ : ℕ}
    (hr₀ : 1 ≤ r₀) (hq₀ : q ∣ meanderChebyshev ℚ r₀) :
    ∃ m : ℕ, 2 ≤ m ∧ m ≤ r₀ + 1 ∧ ∀ r : ℕ, q ∣ meanderChebyshev ℚ r ↔ m ∣ (r + 1) := by
  classical
  have hex : ∃ n : ℕ, 2 ≤ n ∧ q ∣ meanderChebyshev ℚ (n - 1) :=
    ⟨r₀ + 1, by omega, by simpa using hq₀⟩
  let m : ℕ := Nat.find hex
  have hm_spec : 2 ≤ m ∧ q ∣ meanderChebyshev ℚ (m - 1) := Nat.find_spec hex
  have hm2 : 2 ≤ m := hm_spec.1
  have hm_dvd : q ∣ meanderChebyshev ℚ (m - 1) := hm_spec.2
  have hm_le : m ≤ r₀ + 1 := Nat.find_min' hex ⟨by omega, by simpa using hq₀⟩
  refine ⟨m, hm2, hm_le, fun r ↦ ?_⟩
  have hq_prime : Prime q := UniqueFactorizationMonoid.irreducible_iff_prime.mp hq
  have hm_prev_not : ¬ (q ∣ meanderChebyshev ℚ (m - 2)) := by
    intro hprev
    have hcas := meanderChebyshev_cassini ℚ (m - 2)
    have hm1_eq : m - 2 + 1 = m - 1 := by omega
    rw [hm1_eq] at hcas
    have hq1 : q ∣ 1 := by
      rw [← hcas]
      exact dvd_sub (dvd_pow hm_dvd (by decide : 2 ≠ 0)) (dvd_mul_of_dvd_left hprev _)
    exact hq.not_isUnit (isUnit_of_dvd_one hq1)
  induction r using Nat.strongRecOn with
  | ind r ih =>
      rcases lt_trichotomy (r + 1) m with hlt | heq | hgt
      · constructor
        · intro hqr
          by_cases hr0 : r = 0
          · subst hr0
            rw [meanderChebyshev_zero] at hqr
            exact absurd (isUnit_of_dvd_one hqr) hq.not_isUnit
          · exfalso
            exact Nat.find_min hex (hlt : r + 1 < m) ⟨by omega, by simpa using hqr⟩
        · intro hmd
          exact absurd (Nat.le_of_dvd (by omega) hmd) (by omega)
      · have hrm : r = m - 1 := by omega
        subst hrm
        have hdiv : m ∣ m - 1 + 1 := by
          rw [show m - 1 + 1 = m by omega]
        exact ⟨fun _ ↦ hdiv, fun _ ↦ hm_dvd⟩
      · set b : ℕ := r - m
        have hb_lt : b < r := by omega
        have hadd := meanderChebyshev_add_shift ℚ (a := m - 1) (by omega) b
        have hr_eq : m - 1 + b + 1 = r := by omega
        rw [hr_eq, show (m - 1) - 1 = m - 2 by omega] at hadd
        have hiff1 : q ∣ meanderChebyshev ℚ r ↔
            q ∣ meanderChebyshev ℚ (m - 2) * meanderChebyshev ℚ b := by
          rw [hadd]
          have hleft : q ∣ meanderChebyshev ℚ (m - 1) * meanderChebyshev ℚ (b + 1) :=
            dvd_mul_of_dvd_left hm_dvd _
          constructor
          · intro hqr
            have hsub : meanderChebyshev ℚ (m - 2) * meanderChebyshev ℚ b =
                meanderChebyshev ℚ (m - 1) * meanderChebyshev ℚ (b + 1) -
                  (meanderChebyshev ℚ (m - 1) * meanderChebyshev ℚ (b + 1) -
                    meanderChebyshev ℚ (m - 2) * meanderChebyshev ℚ b) := by ring
            rw [hsub]
            exact dvd_sub hleft hqr
          · intro hqb
            exact dvd_sub hleft hqb
        have hiff2 : q ∣ meanderChebyshev ℚ (m - 2) * meanderChebyshev ℚ b ↔
            q ∣ meanderChebyshev ℚ b := by
          constructor
          · intro hprod
            rcases hq_prime.dvd_or_dvd hprod with h1 | h2
            · exact absurd h1 hm_prev_not
            · exact h2
          · exact fun hqb ↦ dvd_mul_of_dvd_right hqb _
        have hiff3 : m ∣ (b + 1) ↔ m ∣ (r + 1) := by
          rw [show r + 1 = (b + 1) + m by omega]
          exact (Nat.dvd_add_self_right).symm
        exact hiff1.trans (hiff2.trans ((ih b hb_lt).trans hiff3))

end ChebyshevAlgebra

/-! ### 2. Pascal-Reflection Positivity of Cyclotomic Defect Sums -/

section PascalReflection

/-- Signed integer binomial coefficient `c(n, a)`, equal to `C(n, a)` for `a ≥ 0` and `0` for
`a < 0`. -/
def cInt (n : ℕ) (a : ℤ) : ℤ :=
  if 0 ≤ a then (n.choose a.toNat : ℤ) else 0

theorem cInt_def (n : ℕ) (a : ℤ) :
    cInt n a = if 0 ≤ a then (n.choose a.toNat : ℤ) else 0 := by
  unfold cInt; rfl

@[simp]
theorem cInt_zero_right (n : ℕ) : cInt n 0 = 1 := by
  simp [cInt_def]

private lemma cInt_neg (n : ℕ) {a : ℤ} (ha : a < 0) : cInt n a = 0 := by
  simp [cInt_def, show ¬ (0 ≤ a) by omega]

private lemma cInt_ofNat (n a : ℕ) : cInt n (a : ℤ) = (n.choose a : ℤ) := by
  simp [cInt_def]

private lemma cInt_eq_zero_of_lt (n : ℕ) {a : ℤ} (ha : (n : ℤ) < a) : cInt n a = 0 := by
  simp only [cInt_def, show (0 : ℤ) ≤ a by omega, ↓reduceIte]
  have hlt : n < a.toNat := by omega
  simp [Nat.choose_eq_zero_of_lt hlt]

private lemma cInt_pascal (n : ℕ) (a : ℤ) :
    cInt (n + 1) a = cInt n (a - 1) + cInt n a := by
  by_cases ha0 : a < 0
  · simp [cInt_neg, ha0, show a - 1 < 0 by omega]
  · by_cases haz : a = 0
    · subst haz
      simp [cInt_def]
    · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ a.toNat by omega)
      have ha_eq : a = ((k + 1 : ℕ) : ℤ) := by omega
      rw [ha_eq]
      have ha1 : ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) := by omega
      rw [ha1, cInt_ofNat, cInt_ofNat, cInt_ofNat, Nat.choose_succ_succ]
      push_cast; ring

private lemma cInt_symm (n : ℕ) (a : ℤ) : cInt n ((n : ℤ) - a) = cInt n a := by
  by_cases ha0 : a < 0
  · rw [cInt_neg n ha0, cInt_eq_zero_of_lt n (by omega)]
  · by_cases han : (n : ℤ) < a
    · rw [cInt_eq_zero_of_lt n han, cInt_neg n (by omega)]
    · have hle : a.toNat ≤ n := by omega
      have hsub : ((n : ℤ) - a).toNat = n - a.toNat := by omega
      simp only [cInt_def, show (0 : ℤ) ≤ (n : ℤ) - a by omega, show (0 : ℤ) ≤ a by omega,
        ↓reduceIte, hsub, Nat.choose_symm hle]

/-- Symmetric signed binomial walk coefficient `B(n, i)`: equal to `cInt n ((n + i) / 2)` when
`2 ∣ (n + i)`, and `0` otherwise. -/
def walkStep (n : ℕ) (i : ℤ) : ℤ :=
  if (n + i : ℤ) % 2 = 0 then cInt n (((n : ℤ) + i) / 2) else 0

theorem walkStep_def (n : ℕ) (i : ℤ) :
    walkStep n i = if (n + i : ℤ) % 2 = 0 then cInt n (((n : ℤ) + i) / 2) else 0 := by
  unfold walkStep; rfl

private lemma walkStep_pascal (n : ℕ) (i : ℤ) :
    walkStep (n + 1) i = walkStep n (i - 1) + walkStep n (i + 1) := by
  rw [walkStep_def, walkStep_def, walkStep_def]
  by_cases hev : (((n + 1 : ℕ) : ℤ) + i) % 2 = 0
  · have h1 : ((n : ℤ) + (i - 1)) % 2 = 0 := by omega
    have h2 : ((n : ℤ) + (i + 1)) % 2 = 0 := by omega
    simp only [hev, h1, h2, ↓reduceIte]
    have hd1 : (((n + 1 : ℕ) : ℤ) + i) / 2 = ((n : ℤ) + (i + 1)) / 2 := by omega
    have hd2 : ((n : ℤ) + (i - 1)) / 2 = ((n : ℤ) + (i + 1)) / 2 - 1 := by omega
    rw [hd1, hd2, cInt_pascal]
  · have h1 : ((n : ℤ) + (i - 1)) % 2 ≠ 0 := by omega
    have h2 : ((n : ℤ) + (i + 1)) % 2 ≠ 0 := by omega
    simp only [hev, h1, h2, ↓reduceIte, add_zero]

private lemma walkStep_eq_zero_of_abs_gt (n : ℕ) {i : ℤ} (hi : (n : ℤ) < |i|) :
    walkStep n i = 0 := by
  rw [walkStep_def]
  split_ifs with hev
  · by_cases hi0 : 0 ≤ i
    · have hgt : (n : ℤ) < ((n : ℤ) + i) / 2 := by
        have hab : i = |i| := (abs_of_nonneg hi0).symm
        omega
      exact cInt_eq_zero_of_lt n hgt
    · have hlt : ((n : ℤ) + i) / 2 < 0 := by
        have hab : -i = |i| := (abs_of_neg (lt_of_not_ge hi0)).symm
        omega
      exact cInt_neg n hlt
  · rfl

/-- Reflected upper-half-plane walk count `B_+(n, i) = B(n, i) - B(n, -i - 2)`. -/
def walkPlus (n : ℕ) (i : ℤ) : ℤ :=
  walkStep n i - walkStep n (-i - 2)

theorem walkPlus_def (n : ℕ) (i : ℤ) :
    walkPlus n i = walkStep n i - walkStep n (-i - 2) := by
  unfold walkPlus; rfl

private lemma walkPlus_pascal (n : ℕ) (i : ℤ) :
    walkPlus (n + 1) i = walkPlus n (i - 1) + walkPlus n (i + 1) := by
  rw [walkPlus_def, walkPlus_def, walkPlus_def, walkStep_pascal, walkStep_pascal]
  have h1 : -(i - 1) - 2 = -i - 2 + 1 := by omega
  have h2 : -(i + 1) - 2 = -i - 2 - 1 := by omega
  rw [h1, h2]
  ring

/-- Signed strip-walk sum `g_{m, R}(n, i)` over period `2 m` with cutoff `R`. -/
def walkStrip (m R n : ℕ) (i : ℤ) : ℤ :=
  ∑ j ∈ Finset.Icc (-(R : ℤ)) (R : ℤ),
    (walkStep n (i + 2 * (m : ℤ) * j) - walkStep n (-i - 2 + 2 * (m : ℤ) * j))

theorem walkStrip_def (m R n : ℕ) (i : ℤ) :
    walkStrip m R n i = ∑ j ∈ Finset.Icc (-(R : ℤ)) (R : ℤ),
      (walkStep n (i + 2 * (m : ℤ) * j) - walkStep n (-i - 2 + 2 * (m : ℤ) * j)) := by
  unfold walkStrip; rfl

private lemma walkStrip_pascal (m R n : ℕ) (i : ℤ) :
    walkStrip m R (n + 1) i = walkStrip m R n (i - 1) + walkStrip m R n (i + 1) := by
  simp only [walkStrip_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [walkStep_pascal, walkStep_pascal]
  have h1 : i + 2 * (m : ℤ) * j - 1 = (i - 1) + 2 * (m : ℤ) * j := by ring
  have h2 : i + 2 * (m : ℤ) * j + 1 = (i + 1) + 2 * (m : ℤ) * j := by ring
  have h3 : -i - 2 + 2 * (m : ℤ) * j - 1 = -(i + 1) - 2 + 2 * (m : ℤ) * j := by ring
  have h4 : -i - 2 + 2 * (m : ℤ) * j + 1 = -(i - 1) - 2 + 2 * (m : ℤ) * j := by ring
  rw [h1, h2, h3, h4]
  ring

/-- Excess strip difference `h_{m, R}(n, i) = B_+(n, i) - g_{m, R}(n, i)`. -/
def walkDiff (m R n : ℕ) (i : ℤ) : ℤ :=
  walkPlus n i - walkStrip m R n i

theorem walkDiff_def (m R n : ℕ) (i : ℤ) :
    walkDiff m R n i = walkPlus n i - walkStrip m R n i := by
  unfold walkDiff; rfl

private lemma walkDiff_pascal (m R n : ℕ) (i : ℤ) :
    walkDiff m R (n + 1) i = walkDiff m R n (i - 1) + walkDiff m R n (i + 1) := by
  rw [walkDiff_def, walkDiff_def, walkDiff_def, walkPlus_pascal, walkStrip_pascal]
  ring

private lemma add_one_mul_choose_eq :
    ∀ n k : ℕ, (k + 1) * n.choose (k + 1) = (n - k) * n.choose k
  | 0, k => by simp
  | n + 1, 0 => by simp
  | n + 1, k + 1 => by
      rw [Nat.choose_succ_succ]
      have h1 := add_one_mul_choose_eq n (k + 1)
      have h2 := add_one_mul_choose_eq n k
      by_cases hk : k + 1 ≤ n
      · have heq : n - k = (n - (k + 1)) + 1 := by omega
        rw [show n + 1 - (k + 1) = n - k by omega]
        calc (k + 1 + 1) * (n.choose (k + 1) + n.choose (k + 2))
            = (k + 1) * n.choose (k + 1) + n.choose (k + 1) +
                (k + 2) * n.choose (k + 2) := by ring
          _ = (n - k) * n.choose k + n.choose (k + 1) +
                (n - (k + 1)) * n.choose (k + 1) := by rw [h2, h1]
          _ = (n - k) * (n.choose k + n.choose (k + 1)) := by rw [heq]; ring
      · have hgt1 : n < k + 1 := by omega
        have hgt2 : n < k + 2 := by omega
        rw [Nat.choose_eq_zero_of_lt hgt1, Nat.choose_eq_zero_of_lt hgt2,
          show n + 1 - (k + 1) = 0 by omega]
        simp

/-- Reflected binomial positivity: `walkPlus n i ≥ 0` for all `n : ℕ` and `i ≥ 0`. -/
theorem walkPlus_nonneg (n : ℕ) {i : ℤ} (hi : 0 ≤ i) : 0 ≤ walkPlus n i := by
  rw [walkPlus_def, walkStep_def, walkStep_def]
  by_cases hev : ((n : ℤ) + i) % 2 = 0
  · have hev2 : ((n : ℤ) + (-i - 2)) % 2 = 0 := by omega
    simp only [hev, hev2, ↓reduceIte]
    set a : ℤ := ((n : ℤ) + i) / 2
    have ha_eq : ((n : ℤ) + (-i - 2)) / 2 = (n : ℤ) - a - 1 := by omega
    have ha_ge : (n : ℤ) ≤ 2 * a := by omega
    rw [ha_eq]
    by_cases han : (n : ℤ) < a
    · rw [cInt_eq_zero_of_lt n han, cInt_neg n (by omega), sub_zero]
    · have ha0 : 0 ≤ a := by omega
      have hsymm : cInt n ((n : ℤ) - a - 1) = cInt n (a + 1) := by
        simpa [sub_add_eq_sub_sub] using cInt_symm n (a + 1)
      rw [hsymm]
      set k : ℕ := a.toNat
      have hk_eq : a = (k : ℤ) := (Int.toNat_of_nonneg ha0).symm
      rw [hk_eq, show (k : ℤ) + 1 = ((k + 1 : ℕ) : ℤ) by omega, cInt_ofNat, cInt_ofNat]
      have hchoose_mul : (k + 1) * n.choose (k + 1) ≤ (k + 1) * n.choose k := by
        rw [add_one_mul_choose_eq n k]
        exact Nat.mul_le_mul_right _ (by omega)
      have hle : n.choose (k + 1) ≤ n.choose k :=
        Nat.le_of_mul_le_mul_left hchoose_mul (Nat.succ_pos k)
      exact sub_nonneg.mpr (Int.ofNat_le.mpr hle)
  · have hev2 : ((n : ℤ) + (-i - 2)) % 2 ≠ 0 := by omega
    simp only [hev, hev2, ↓reduceIte, sub_zero, le_refl]

/-- Strict ballot positivity: for `k ≥ 1` and `2 ≤ m ≤ k + 1`,
`walkPlus (2 * k - (m - 1)) (m - 1) ≥ 1`. -/
theorem walkPlus_ballot_pos {k m : ℕ} (hk : 1 ≤ k) (hm2 : 2 ≤ m) (hmk : m ≤ k + 1) :
    1 ≤ walkPlus (2 * k - (m - 1)) ((m : ℤ) - 1) := by
  set n₀ : ℕ := 2 * k - (m - 1)
  have hev1 : ((n₀ : ℤ) + ((m : ℤ) - 1)) % 2 = 0 := by omega
  have hev2 : ((n₀ : ℤ) + (-((m : ℤ) - 1) - 2)) % 2 = 0 := by omega
  simp only [walkPlus_def, walkStep_def, hev1, hev2, ↓reduceIte]
  have hd1 : ((n₀ : ℤ) + ((m : ℤ) - 1)) / 2 = (k : ℤ) := by omega
  have hd2 : ((n₀ : ℤ) + (-((m : ℤ) - 1) - 2)) / 2 = (n₀ : ℤ) - (k + 1 : ℕ) := by omega
  rw [hd1, hd2, cInt_symm, cInt_ofNat, cInt_ofNat]
  have hk_le_n₀ : k ≤ n₀ := by omega
  have hpos : 0 < n₀.choose k := Nat.choose_pos hk_le_n₀
  have hmul : (k + 1) * n₀.choose (k + 1) = (n₀ - k) * n₀.choose k := add_one_mul_choose_eq n₀ k
  have hlt : n₀ - k < k + 1 := by omega
  have hlt_mul : (k + 1) * n₀.choose (k + 1) < (k + 1) * n₀.choose k := by
    rw [hmul]; exact Nat.mul_lt_mul_of_pos_right hlt hpos
  have hlt_choose : n₀.choose (k + 1) < n₀.choose k :=
    Nat.lt_of_mul_lt_mul_left hlt_mul
  omega

@[simp]
theorem walkPlus_neg_one (n : ℕ) : walkPlus n (-1) = 0 := by
  rw [walkPlus_def, show -(-1 : ℤ) - 2 = -1 by ring, sub_self]

@[simp]
theorem walkStrip_neg_one (m R n : ℕ) : walkStrip m R n (-1) = 0 := by
  rw [walkStrip_def]
  simp only [show -(-1 : ℤ) - 2 = -1 by ring, sub_self, Finset.sum_const_zero]

private lemma sum_Icc_int_telescope (F : ℤ → ℤ) (a b : ℤ) (hab : a ≤ b) :
    (∑ j ∈ Finset.Icc a b, (F j - F (j - 1))) = F b - F (a - 1) := by
  obtain ⟨d, hd⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hab)
  have hb : b = a + (d : ℤ) := by omega
  subst hb
  clear hd hab
  induction d with
  | zero => simp
  | succ d ih =>
      rw [show a + ((d + 1 : ℕ) : ℤ) = (a + (d : ℤ)) + 1 by omega]
      have hsplit : Finset.Icc a ((a + (d : ℤ)) + 1) =
          insert ((a + (d : ℤ)) + 1) (Finset.Icc a (a + (d : ℤ))) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega),
        ih, show a + (d : ℤ) + 1 - 1 = a + (d : ℤ) by ring]
      ring

private lemma walkStrip_top {k m R n : ℕ} (hm : 2 ≤ m) (hn : n ≤ 2 * k) (hR : k + m + 2 ≤ R) :
    walkStrip m R n ((m : ℤ) - 1) = 0 := by
  rw [walkStrip_def]
  let F : ℤ → ℤ := fun j ↦ walkStep n ((m : ℤ) - 1 + 2 * (m : ℤ) * j)
  have hcongr :
      (∑ j ∈ Finset.Icc (-(R : ℤ)) (R : ℤ),
        (walkStep n ((m : ℤ) - 1 + 2 * (m : ℤ) * j) -
          walkStep n (-((m : ℤ) - 1) - 2 + 2 * (m : ℤ) * j))) =
        ∑ j ∈ Finset.Icc (-(R : ℤ)) (R : ℤ), (F j - F (j - 1)) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [F]
    congr 1; congr 1; ring
  rw [hcongr, sum_Icc_int_telescope F (-(R : ℤ)) (R : ℤ) (by omega)]
  have hFR : F (R : ℤ) = 0 := by
    apply walkStep_eq_zero_of_abs_gt n
    have hm1 : (2 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm
    have hRk : (k : ℤ) + (m : ℤ) + 2 ≤ (R : ℤ) := by exact_mod_cast hR
    have hn2 : (n : ℤ) ≤ 2 * (k : ℤ) := by exact_mod_cast hn
    have hpos : (2 : ℤ) ≤ (m : ℤ) - 1 + 2 * (m : ℤ) * (R : ℤ) := by nlinarith
    rw [abs_of_nonneg (by omega)]
    nlinarith
  have hFRm : F (-(R : ℤ) - 1) = 0 := by
    apply walkStep_eq_zero_of_abs_gt n
    have hm1 : (2 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm
    have hRk : (k : ℤ) + (m : ℤ) + 2 ≤ (R : ℤ) := by exact_mod_cast hR
    have hn2 : (n : ℤ) ≤ 2 * (k : ℤ) := by exact_mod_cast hn
    have hneg : (m : ℤ) - 1 + 2 * (m : ℤ) * (-(R : ℤ) - 1) < 0 := by nlinarith
    rw [abs_of_neg hneg]
    nlinarith
  rw [hFR, hFRm, sub_zero]

private lemma walkDiff_nonneg_of_le {k m R n : ℕ} (hm : 2 ≤ m) (hR : k + m + 2 ≤ R) :
    n ≤ 2 * k → ∀ i : ℤ, -1 ≤ i → i ≤ (m : ℤ) - 1 → 0 ≤ walkDiff m R n i := by
  induction n with
  | zero =>
      intro _ i hi1 hi2
      rw [walkDiff_def, walkPlus_def, walkStrip_def]
      have h0 : ∀ x : ℤ, x ≠ 0 → walkStep 0 x = 0 := fun x hx ↦
        walkStep_eq_zero_of_abs_gt 0 (abs_pos.mpr hx)
      have hterm : ∀ j ∈ Finset.Icc (-(R : ℤ)) (R : ℤ),
          walkStep 0 (i + 2 * (m : ℤ) * j) - walkStep 0 (-i - 2 + 2 * (m : ℤ) * j) =
            if j = 0 then walkStep 0 i - walkStep 0 (-i - 2) else 0 := by
        intro j _
        split_ifs with hj
        · subst hj; simp
        · have hx1 : i + 2 * (m : ℤ) * j ≠ 0 := by
            rcases lt_or_gt_of_ne hj with hjneg | hjpos
            · have hle : j ≤ -1 := by omega
              have hhm : (2 : ℤ) ≤ m := by exact_mod_cast hm
              have : 2 * (m : ℤ) * j ≤ -2 * (m : ℤ) := by nlinarith
              omega
            · have hge : 1 ≤ j := by omega
              have hhm : (2 : ℤ) ≤ m := by exact_mod_cast hm
              have : 2 * (m : ℤ) ≤ 2 * (m : ℤ) * j := by nlinarith
              omega
          have hx2 : -i - 2 + 2 * (m : ℤ) * j ≠ 0 := by
            rcases lt_or_gt_of_ne hj with hjneg | hjpos
            · have hle : j ≤ -1 := by omega
              have hhm : (2 : ℤ) ≤ m := by exact_mod_cast hm
              have : 2 * (m : ℤ) * j ≤ -2 * (m : ℤ) := by nlinarith
              omega
            · have hge : 1 ≤ j := by omega
              have hhm : (2 : ℤ) ≤ m := by exact_mod_cast hm
              have : 2 * (m : ℤ) ≤ 2 * (m : ℤ) * j := by nlinarith
              omega
          rw [h0 _ hx1, h0 _ hx2, sub_self]
      have hzero_in : (0 : ℤ) ∈ Finset.Icc (-(R : ℤ)) (R : ℤ) := by
        simp only [Finset.mem_Icc]; omega
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
      simp only [hzero_in, ↓reduceIte, sub_self]
      exact le_refl 0
  | succ n ih =>
      intro hn i hi1 hi2
      by_cases hb1 : i = -1
      · subst hb1
        rw [walkDiff_def, walkPlus_neg_one, walkStrip_neg_one, sub_self]
      · by_cases hb2 : i = (m : ℤ) - 1
        · subst hb2
          rw [walkDiff_def, walkStrip_top hm hn hR, sub_zero]
          exact walkPlus_nonneg (n + 1) (by omega)
        · rw [walkDiff_pascal]
          exact add_nonneg (ih (by omega) (i - 1) (by omega) (by omega))
            (ih (by omega) (i + 1) (by omega) (by omega))

private lemma walkDiff_le_succ_step {k m R n : ℕ} (hm : 2 ≤ m) (hR : k + m + 2 ≤ R)
    (hn : n + 1 ≤ 2 * k) {i : ℤ} (hi0 : 0 ≤ i) (hi2 : i ≤ (m : ℤ) - 2) :
    walkDiff m R n (i + 1) ≤ walkDiff m R (n + 1) i := by
  rw [walkDiff_pascal]
  have h1 := walkDiff_nonneg_of_le hm hR (by omega : n ≤ 2 * k) (i - 1) (by omega) (by omega)
  omega

/-- Meander ballot difference `f_{k, r}` in integer-walk form. -/
def ballotF (k r : ℕ) : ℕ :=
  if r < k then (2 * k).choose (k - r) - (2 * k).choose (k - r - 1)
  else if r = k then 1 else 0

theorem ballotF_def (k r : ℕ) :
    ballotF k r =
      if r < k then (2 * k).choose (k - r) - (2 * k).choose (k - r - 1)
      else if r = k then 1 else 0 := by
  unfold ballotF; rfl

@[simp]
theorem ballotF_self (k : ℕ) : ballotF k k = 1 := by
  simp [ballotF_def]

/-- Signed meander exponent `d_{k, r} = f_{k, r} - f_{k, r + 1} : ℤ`. -/
def ballotExpD (k r : ℕ) : ℤ :=
  (ballotF k r : ℤ) - (ballotF k (r + 1) : ℤ)

/-- Integer formula `ballotF k r = cInt (2 * k) (k - r) - cInt (2 * k) (k - r - 1)`. -/
theorem ballotF_int_eq (k r : ℕ) :
    (ballotF k r : ℤ) = cInt (2 * k) ((k : ℤ) - (r : ℤ)) -
      cInt (2 * k) ((k : ℤ) - (r : ℤ) - 1) := by
  unfold ballotF
  by_cases hlt : r < k
  · simp only [hlt, ↓reduceIte]
    have h1 : (2 * k).choose (k - r - 1) ≤ (2 * k).choose (k - r) := by
      have hmul : (k - r) * (2 * k).choose (k - r) =
          (2 * k - (k - r - 1)) * (2 * k).choose (k - r - 1) := by
        simpa [show k - r - 1 + 1 = k - r by omega] using
          add_one_mul_choose_eq (2 * k) (k - r - 1)
      have hmul2 : (2 * k - (k - r - 1)) * (2 * k).choose (k - r - 1) ≤
          (k - r) * (2 * k).choose (k - r) := by rw [hmul]
      have hge : k - r ≤ 2 * k - (k - r - 1) := by omega
      exact Nat.le_of_mul_le_mul_left
        (le_trans (Nat.mul_le_mul_right _ hge) hmul2) (by omega)
    rw [Int.ofNat_sub h1, show ((k : ℤ) - (r : ℤ) - 1) = ((k - r - 1 : ℕ) : ℤ) by omega,
      show ((k : ℤ) - (r : ℤ)) = ((k - r : ℕ) : ℤ) by omega, cInt_ofNat, cInt_ofNat]
  · simp only [hlt, ↓reduceIte]
    by_cases heq : r = k
    · subst heq
      simp only [↓reduceIte, Nat.cast_one, sub_self]
      rw [show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl, cInt_ofNat, Nat.choose_zero_right, Nat.cast_one,
        show (((0 : ℕ) : ℤ) - 1) = -1 by rfl, cInt_neg _ (by omega : (-1 : ℤ) < 0), sub_zero]
    · simp only [heq, ↓reduceIte]
      rw [cInt_neg _ (by omega), cInt_neg _ (by omega), sub_self]
      norm_num

/-- Signed exponent formula `ballotExpD k r = (ballotF k r : ℤ) - (ballotF k (r + 1) : ℤ)`. -/
theorem ballotExpD_eq_diff (k r : ℕ) :
    ballotExpD k r = (ballotF k r : ℤ) - (ballotF k (r + 1) : ℤ) := by
  unfold ballotExpD; rfl

private lemma ballotExpD_eq_pair_walkStep (k : ℕ) {s : ℕ} (hs : 1 ≤ s) :
    -ballotExpD k (s - 1) =
      (walkStep (2 * k) (2 * (s : ℤ)) - walkStep (2 * k) (-2 + 2 * (s : ℤ))) +
        (walkStep (2 * k) (-2 * (s : ℤ)) - walkStep (2 * k) (-2 - 2 * (s : ℤ))) := by
  have h1 : walkStep (2 * k) (2 * (s : ℤ)) = cInt (2 * k) ((k : ℤ) + (s : ℤ)) := by
    simp only [walkStep_def, show ((2 * k : ℕ) + 2 * (s : ℤ)) % 2 = 0 by omega, ↓reduceIte]
    congr 1; omega
  have h2 : walkStep (2 * k) (-2 + 2 * (s : ℤ)) = cInt (2 * k) ((k : ℤ) + (s : ℤ) - 1) := by
    simp only [walkStep_def, show ((2 * k : ℕ) + (-2 + 2 * (s : ℤ))) % 2 = 0 by omega, ↓reduceIte]
    congr 1; omega
  have h3 : walkStep (2 * k) (-2 * (s : ℤ)) = cInt (2 * k) ((k : ℤ) - (s : ℤ)) := by
    simp only [walkStep_def, show ((2 * k : ℕ) + -2 * (s : ℤ)) % 2 = 0 by omega, ↓reduceIte]
    congr 1; omega
  have h4 : walkStep (2 * k) (-2 - 2 * (s : ℤ)) = cInt (2 * k) ((k : ℤ) - (s : ℤ) - 1) := by
    simp only [walkStep_def, show ((2 * k : ℕ) + (-2 - 2 * (s : ℤ))) % 2 = 0 by omega, ↓reduceIte]
    congr 1; omega
  rw [h1, h2, h3, h4]
  have hs1 := cInt_symm (2 * k) ((k : ℤ) - (s : ℤ))
  rw [show ((2 * k : ℕ) : ℤ) - ((k : ℤ) - (s : ℤ)) = (k : ℤ) + (s : ℤ) by omega] at hs1
  have hs2 := cInt_symm (2 * k) ((k : ℤ) - (s : ℤ) + 1)
  rw [show ((2 * k : ℕ) : ℤ) - ((k : ℤ) - (s : ℤ) + 1) = (k : ℤ) + (s : ℤ) - 1 by omega] at hs2
  rw [hs1, hs2, ballotExpD_eq_diff, show s - 1 + 1 = s by omega,
    ballotF_int_eq k (s - 1), ballotF_int_eq k s]
  have hsm : ((s - 1 : ℕ) : ℤ) = (s : ℤ) - 1 := by omega
  rw [hsm]
  ring_nf

/-- Exact identification of `walkDiff m R (2 * k) 0` as the cyclotomic defect sum
`∑ r ∈ (Icc 1 k).filter (m ∣ · + 1), ballotExpD k r`. -/
theorem walkDiff_two_mul_zero {k m R : ℕ} (hk : 1 ≤ k) (hm : 2 ≤ m) (hR : k + m + 2 ≤ R) :
    walkDiff m R (2 * k) 0 =
      ∑ r ∈ (Icc 1 k).filter (fun r ↦ m ∣ r + 1), ballotExpD k r := by
  rw [walkDiff_def, walkStrip_def]
  have hzero : (0 : ℤ) ∈ Finset.Icc (-(R : ℤ)) (R : ℤ) := by
    simp only [Finset.mem_Icc]; omega
  have hsplit : Finset.Icc (-(R : ℤ)) (R : ℤ) =
      insert (0 : ℤ) (Finset.Icc (1 : ℤ) (R : ℤ) ∪
        (Finset.Icc (1 : ℤ) (R : ℤ)).image Neg.neg) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_union, Finset.mem_image]
    constructor
    · intro hx
      rcases lt_trichotomy x 0 with hlt | heq | hgt
      · right; right; exact ⟨-x, ⟨by omega, by omega⟩, by omega⟩
      · left; exact heq
      · right; left; exact ⟨by omega, by omega⟩
    · rintro (rfl | ⟨h1, h2⟩ | ⟨y, ⟨h1, h2⟩, rfl⟩) <;> omega
  have hdisj_union : Disjoint (Finset.Icc (1 : ℤ) (R : ℤ))
      ((Finset.Icc (1 : ℤ) (R : ℤ)).image Neg.neg) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_Icc, Finset.mem_image] at hx1 hx2
    rcases hx2 with ⟨y, hy, rfl⟩
    omega
  have hnot_mem : (0 : ℤ) ∉ Finset.Icc (1 : ℤ) (R : ℤ) ∪
      (Finset.Icc (1 : ℤ) (R : ℤ)).image Neg.neg := by
    simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_image, not_or]
    refine ⟨by omega, ?_⟩
    rintro ⟨y, hy, hy0⟩; omega
  rw [hsplit, Finset.sum_insert hnot_mem, Finset.sum_union hdisj_union,
    Finset.sum_image (fun a _ b _ hab ↦ neg_inj.mp hab)]
  simp only [mul_zero, add_zero, show -(0 : ℤ) - 2 = -2 by ring]
  rw [← Finset.sum_add_distrib]
  have hpair_sum :
      (∑ j ∈ Finset.Icc (1 : ℤ) (R : ℤ),
        ((walkStep (2 * k) (0 + 2 * (m : ℤ) * j) - walkStep (2 * k) (-2 + 2 * (m : ℤ) * j)) +
         (walkStep (2 * k) (0 + 2 * (m : ℤ) * (-j)) -
           walkStep (2 * k) (-2 + 2 * (m : ℤ) * (-j))))) =
        -∑ j ∈ Finset.Icc 1 R, ballotExpD k (m * j - 1) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_nbij' (fun j ↦ j.toNat) (fun j ↦ (j : ℤ)) ?_ ?_ ?_ ?_ ?_
    · intro j hj; simp only [Finset.mem_Icc] at hj ⊢; omega
    · intro j hj; simp only [Finset.mem_Icc] at hj ⊢; omega
    · intro j hj; simp only [Finset.mem_Icc] at hj; omega
    · intro j _; rfl
    · intro j hj
      simp only [Finset.mem_Icc] at hj
      have hj_pos : 1 ≤ j.toNat := by omega
      have hmj : 1 ≤ m * j.toNat := by nlinarith
      have hj_eq : (j.toNat : ℤ) = j := Int.toNat_of_nonneg (by omega)
      have hterm := ballotExpD_eq_pair_walkStep k hmj
      rw [show (0 : ℤ) + 2 * (m : ℤ) * j = 2 * ((m * j.toNat : ℕ) : ℤ) by
          push_cast; rw [hj_eq]; ring,
        show (-2 : ℤ) + 2 * (m : ℤ) * j = -2 + 2 * ((m * j.toNat : ℕ) : ℤ) by
          push_cast; rw [hj_eq]; ring,
        show (0 : ℤ) + 2 * (m : ℤ) * -j = -2 * ((m * j.toNat : ℕ) : ℤ) by
          push_cast; rw [hj_eq]; ring,
        show (-2 : ℤ) + 2 * (m : ℤ) * -j = -2 - 2 * ((m * j.toNat : ℕ) : ℤ) by
          push_cast; rw [hj_eq]; ring]
      exact hterm.symm
  rw [hpair_sum, show walkPlus (2 * k) 0 - (walkStep (2 * k) 0 - walkStep (2 * k) (-2) +
      -∑ j ∈ Finset.Icc 1 R, ballotExpD k (m * j - 1)) =
      ∑ j ∈ Finset.Icc 1 R, ballotExpD k (m * j - 1) by
    rw [walkPlus_def]; ring_nf]
  have hballot_gt : ∀ r : ℕ, k < r → ballotExpD k r = 0 := fun r hr ↦ by
    have hzero : ∀ s : ℕ, k < s → ballotF k s = 0 := fun s hs ↦ by
      simp [ballotF_def, show ¬ (s < k) by omega, show s ≠ k by omega]
    rw [ballotExpD_eq_diff, hzero r hr, hzero (r + 1) (by omega), sub_self]
  have hfilt :
      ∑ j ∈ Finset.Icc 1 R, ballotExpD k (m * j - 1) =
        ∑ j ∈ (Finset.Icc 1 R).filter (fun j ↦ m * j - 1 ≤ k), ballotExpD k (m * j - 1) := by
    refine (Finset.sum_subset (Finset.filter_subset _ _) fun j hj hnot ↦ ?_).symm
    simp only [Finset.mem_filter, hj, true_and, not_le] at hnot
    exact hballot_gt (m * j - 1) hnot
  rw [hfilt]
  refine Finset.sum_nbij' (fun j ↦ m * j - 1) (fun r ↦ (r + 1) / m) ?_ ?_ ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_Icc] at hj ⊢
    have hmj2 : 2 ≤ m * j := by nlinarith
    exact ⟨⟨by omega, hj.2⟩, ⟨j, by omega⟩⟩
  · intro r hr
    simp only [Finset.mem_filter, Finset.mem_Icc] at hr ⊢
    have hmul : m * ((r + 1) / m) = r + 1 := Nat.mul_div_cancel' hr.2
    have hdiv_pos : 1 ≤ (r + 1) / m :=
      Nat.div_pos (Nat.le_of_dvd (Nat.succ_pos r) hr.2) (by omega)
    have hdiv_le : (r + 1) / m ≤ R := le_trans (Nat.div_le_self (r + 1) m) (by omega)
    exact ⟨⟨hdiv_pos, hdiv_le⟩, by rw [hmul]; omega⟩
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_Icc] at hj
    have hmj1 : 1 ≤ m * j := by nlinarith
    rw [show m * j - 1 + 1 = m * j by omega]
    exact Nat.mul_div_cancel_left j (by omega)
  · intro r hr
    simp only [Finset.mem_filter, Finset.mem_Icc] at hr
    rw [Nat.mul_div_cancel' hr.2]
    omega
  · intro j _; rfl

/-- **Cyclotomic defect sum positivity**: for `k ≥ 1` and `2 ≤ m ≤ k + 1`, the sum of
`ballotExpD k r` over `r ∈ Icc 1 k` with `m ∣ (r + 1)` is at least `1`. -/
theorem one_le_sum_ballotExpD_dvd {k m : ℕ} (hk : 1 ≤ k) (hm2 : 2 ≤ m) (hmk : m ≤ k + 1) :
    1 ≤ ∑ r ∈ (Icc 1 k).filter (fun r ↦ m ∣ r + 1), ballotExpD k r := by
  let R : ℕ := k + m + 2
  let n₀ : ℕ := 2 * k - (m - 1)
  have hwalk : ∀ t : ℕ, t ≤ m - 1 →
      walkDiff m R n₀ ((m : ℤ) - 1) ≤ walkDiff m R (n₀ + t) ((m : ℤ) - 1 - (t : ℤ)) := by
    intro t
    induction t with
    | zero =>
        intro _
        simp
    | succ t ih =>
        intro ht
        refine le_trans (ih (by omega)) ?_
        have hstep := walkDiff_le_succ_step (k := k) (m := m) (R := R) hm2 (le_refl R)
          (n := n₀ + t) (by omega) (i := (m : ℤ) - 1 - ((t + 1 : ℕ) : ℤ)) (by omega) (by omega)
        have hi_eq : (m : ℤ) - 1 - ((t + 1 : ℕ) : ℤ) + 1 = (m : ℤ) - 1 - (t : ℤ) := by
          push_cast; ring
        rw [hi_eq] at hstep
        simpa [Nat.add_assoc] using hstep
  have hspec := hwalk (m - 1) (le_refl (m - 1))
  have hn_eq : n₀ + (m - 1) = 2 * k := by dsimp only [n₀]; omega
  have hi_eq : (m : ℤ) - 1 - ((m - 1 : ℕ) : ℤ) = 0 := by omega
  rw [hn_eq, hi_eq, walkDiff_two_mul_zero hk hm2 (le_refl R)] at hspec
  have hdiff0 : walkDiff m R n₀ ((m : ℤ) - 1) = walkPlus n₀ ((m : ℤ) - 1) := by
    rw [walkDiff_def, walkStrip_top hm2 (by dsimp only [n₀]; omega) (le_refl R), sub_zero]
  rw [hdiff0] at hspec
  exact le_trans (walkPlus_ballot_pos hk hm2 hmk) hspec

end PascalReflection

/-! ### 3. Characteristic-Zero Field Specialization at Roots and Non-Roots -/

section CharZeroSpecialization

private lemma eval_meanderChebyshev_eq_eval₂ {K : Type*} [CommRing K] (r : ℕ) (x : K) :
    (meanderChebyshev K r).eval x =
      Polynomial.eval₂ (Int.castRingHom K) x (meanderChebyshev ℤ r) := by
  rw [← map_meanderChebyshev (Int.castRingHom K) r, Polynomial.eval_map]

private lemma eval_meanderChebyshev_rat_eq_eval {K : Type*} [Field K] [CharZero K] (r : ℕ)
    (x : K) :
    Polynomial.eval₂ (Rat.castHom K) x (meanderChebyshev ℚ r) =
      (meanderChebyshev K r).eval x := by
  rw [← map_meanderChebyshev (Rat.castHom K) r, Polynomial.eval_map]

private lemma exists_irreducible_dvd_of_eval₂_eq_zero {K : Type*} [Field K] [CharZero K] (x : K) :
    ∀ n : ℕ, ∀ p : ℚ[X], p.natDegree = n → p ≠ 0 →
      Polynomial.eval₂ (Rat.castHom K) x p = 0 →
      ∃ q : ℚ[X], Irreducible q ∧ q ∣ p ∧ Polynomial.eval₂ (Rat.castHom K) x q = 0 := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
      intro p hdeg hpne hpeval
      by_cases hdeg0 : p.natDegree = 0
      · exfalso
        have hpC : p = Polynomial.C (p.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hdeg0
        have hc0 : p.coeff 0 ≠ 0 := by
          intro hcz
          rw [hcz, map_zero] at hpC
          exact hpne hpC
        rw [hpC, Polynomial.eval₂_C] at hpeval
        exact (map_ne_zero (Rat.castHom K)).mpr hc0 hpeval
      · by_cases hirr : Irreducible p
        · exact ⟨p, hirr, dvd_refl p, hpeval⟩
        · have hnot_unit : ¬ IsUnit p := fun hu ↦ hdeg0 (Polynomial.natDegree_eq_zero_of_isUnit hu)
          have hfac : ¬ ∀ ⦃a b : ℚ[X]⦄, p = a * b → IsUnit a ∨ IsUnit b := by
            intro h
            exact hirr (irreducible_iff.mpr ⟨hnot_unit, h⟩)
          push Not at hfac
          obtain ⟨a, b, hpab, ha_nu, hb_nu⟩ := hfac
          have hane : a ≠ 0 := fun ha0 ↦ by rw [ha0, zero_mul] at hpab; exact hpne hpab
          have hbne : b ≠ 0 := fun hb0 ↦ by rw [hb0, mul_zero] at hpab; exact hpne hpab
          have ha_deg : 0 < a.natDegree := by
            by_contra ha0
            have ha_eq : a = Polynomial.C (a.coeff 0) :=
              Polynomial.eq_C_of_natDegree_eq_zero (by omega)
            have hac0 : a.coeff 0 ≠ 0 := fun hz ↦ hane (by rw [ha_eq, hz, map_zero])
            exact ha_nu (ha_eq ▸ Polynomial.isUnit_C.mpr (Ne.isUnit hac0))
          have hb_deg : 0 < b.natDegree := by
            by_contra hb0
            have hb_eq : b = Polynomial.C (b.coeff 0) :=
              Polynomial.eq_C_of_natDegree_eq_zero (by omega)
            have hbc0 : b.coeff 0 ≠ 0 := fun hz ↦ hbne (by rw [hb_eq, hz, map_zero])
            exact hb_nu (hb_eq ▸ Polynomial.isUnit_C.mpr (Ne.isUnit hbc0))
          have hdeg_sum : p.natDegree = a.natDegree + b.natDegree := by
            rw [hpab, Polynomial.natDegree_mul hane hbne]
          have hmul_eval : Polynomial.eval₂ (Rat.castHom K) x a *
              Polynomial.eval₂ (Rat.castHom K) x b = 0 := by
            rw [← Polynomial.eval₂_mul, ← hpab]
            exact hpeval
          rcases mul_eq_zero.mp hmul_eval with haeval | hbeval
          · obtain ⟨q, hqirr, hqdvd, hqeval⟩ :=
              ih a.natDegree (by omega) a rfl hane haeval
            exact ⟨q, hqirr, dvd_trans hqdvd ⟨b, hpab⟩, hqeval⟩
          · obtain ⟨q, hqirr, hqdvd, hqeval⟩ :=
              ih b.natDegree (by omega) b rfl hbne hbeval
            exact ⟨q, hqirr, dvd_trans hqdvd ⟨a, by rw [hpab, mul_comm]⟩, hqeval⟩

/-- **Characteristic-zero evaluation theorem** for cleared Chebyshev--Gram identities:
if `D ∈ ℤ[X]` satisfies `D(X) ∏ P_r(X)^{(-d_{k,r})^+} = ∏ P_r(X)^{(d_{k,r})^+}` in `ℤ[X]`
(`k ≥ 1`), then for every field `K` of characteristic zero and every `x : K` (whether a root of some
`P_r` or not), `eval₂ (ℤ →+* K) x D = ∏ r ∈ Icc 1 k, (P_r(x)) ^ d_{k, r}`. -/
theorem eval_cleared_meander_eq_zpow (K : Type*) [Field K] [CharZero K]
    {k : ℕ} (hk : 1 ≤ k) (D : ℤ[X]) (x : K)
    (hcleared :
      D * ∏ r ∈ Icc 1 k, (meanderChebyshev ℤ r) ^ (-ballotExpD k r).toNat =
        ∏ r ∈ Icc 1 k, (meanderChebyshev ℤ r) ^ (ballotExpD k r).toNat) :
    Polynomial.eval₂ (Int.castRingHom K) x D =
      ∏ r ∈ Icc 1 k, ((meanderChebyshev K r).eval x) ^ (ballotExpD k r) := by
  classical
  by_cases hroot : ∃ r₀ ∈ Icc 1 k, (meanderChebyshev K r₀).eval x = 0
  · obtain ⟨r₀, hr₀_mem, hr₀_eval⟩ := hroot
    have hr₀_ge : 1 ≤ r₀ := (mem_Icc.mp hr₀_mem).1
    have hr₀_le : r₀ ≤ k := (mem_Icc.mp hr₀_mem).2
    let φ : ℚ[X] →+* K := Polynomial.eval₂RingHom (Rat.castHom K) x
    have hP₀_ne : meanderChebyshev ℚ r₀ ≠ 0 :=
      (monic_meanderChebyshev_local (R := ℚ) r₀).ne_zero
    have hP₀_eval : φ (meanderChebyshev ℚ r₀) = 0 := by
      change Polynomial.eval₂ (Rat.castHom K) x (meanderChebyshev ℚ r₀) = 0
      rw [eval_meanderChebyshev_rat_eq_eval, hr₀_eval]
    obtain ⟨q, hq_irr, hq_dvd_r₀, hq_eval⟩ :=
      exists_irreducible_dvd_of_eval₂_eq_zero x (meanderChebyshev ℚ r₀).natDegree
        (meanderChebyshev ℚ r₀) rfl hP₀_ne hP₀_eval
    obtain ⟨m, hm2, hm_le, hm_iff⟩ :=
      irreducible_dvd_meanderChebyshev_iff q hq_irr hr₀_ge hq_dvd_r₀
    have hmk : m ≤ k + 1 := by omega
    let S : Finset ℕ := (Icc 1 k).filter (fun r ↦ m ∣ r + 1)
    let T : Finset ℕ := (Icc 1 k).filter (fun r ↦ ¬ (m ∣ r + 1))
    have hq_dvd_S : ∀ r ∈ S, q ∣ meanderChebyshev ℚ r := fun r hr ↦
      (hm_iff r).mpr (mem_filter.mp hr).2
    let u : ℕ → ℚ[X] := fun r ↦
      if h : q ∣ meanderChebyshev ℚ r then h.choose else 1
    have hu_eq : ∀ r ∈ S, meanderChebyshev ℚ r = q * u r := fun r hr ↦ by
      have hdvd := hq_dvd_S r hr
      dsimp only [u]
      simp only [hdvd, ↓reduceDIte]
      exact hdvd.choose_spec
    have hu_not_dvd : ∀ r ∈ S, ¬ (q ∣ u r) := fun r hr hqu ↦ by
      apply not_sq_dvd_meanderChebyshev_rat q hq_irr r
      rw [hu_eq r hr, pow_two]
      exact mul_dvd_mul_left q hqu
    have hq_not_T : ∀ r ∈ T, ¬ (q ∣ meanderChebyshev ℚ r) := fun r hr hqr ↦
      (mem_filter.mp hr).2 ((hm_iff r).mp hqr)
    let mp : ℤ[X] →+* ℚ[X] := Polynomial.mapRingHom (Int.castRingHom ℚ)
    let DQ : ℚ[X] := mp D
    have hcleared_Q :
        DQ * ∏ r ∈ Icc 1 k, (meanderChebyshev ℚ r) ^ (-ballotExpD k r).toNat =
          ∏ r ∈ Icc 1 k, (meanderChebyshev ℚ r) ^ (ballotExpD k r).toNat := by
      have hm := congrArg mp hcleared
      have hmap_meander : ∀ r : ℕ, mp (meanderChebyshev ℤ r) = meanderChebyshev ℚ r := fun r ↦
        map_meanderChebyshev (Int.castRingHom ℚ) r
      simpa only [DQ, map_mul, map_prod, map_pow, hmap_meander] using hm
    let A : ℕ := ∑ r ∈ S, (-ballotExpD k r).toNat
    let B : ℕ := ∑ r ∈ S, (ballotExpD k r).toNat
    let U₁ : ℚ[X] :=
      (∏ r ∈ S, (u r) ^ (-ballotExpD k r).toNat) *
        (∏ r ∈ T, (meanderChebyshev ℚ r) ^ (-ballotExpD k r).toNat)
    let U₂ : ℚ[X] :=
      (∏ r ∈ S, (u r) ^ (ballotExpD k r).toNat) *
        (∏ r ∈ T, (meanderChebyshev ℚ r) ^ (ballotExpD k r).toNat)
    have hsplit_prod : ∀ e : ℕ → ℕ,
        (∏ r ∈ Icc 1 k, (meanderChebyshev ℚ r) ^ e r) =
          q ^ (∑ r ∈ S, e r) *
            ((∏ r ∈ S, (u r) ^ e r) * (∏ r ∈ T, (meanderChebyshev ℚ r) ^ e r)) := by
      intro e
      rw [← Finset.prod_filter_mul_prod_filter_not (Icc 1 k) (fun r ↦ m ∣ r + 1)]
      change (∏ r ∈ S, (meanderChebyshev ℚ r) ^ e r) *
          (∏ r ∈ T, (meanderChebyshev ℚ r) ^ e r) = _
      have hS_prod :
          (∏ r ∈ S, (meanderChebyshev ℚ r) ^ e r) =
            q ^ (∑ r ∈ S, e r) * (∏ r ∈ S, (u r) ^ e r) := by
        rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun r hr ↦ ?_
        rw [hu_eq r hr, mul_pow]
      rw [hS_prod, mul_assoc]
    rw [hsplit_prod (fun r ↦ (-ballotExpD k r).toNat),
      hsplit_prod (fun r ↦ (ballotExpD k r).toNat)] at hcleared_Q
    change DQ * (q ^ A * U₁) = q ^ B * U₂ at hcleared_Q
    have hsum_dvd : (1 : ℤ) ≤ ∑ r ∈ S, ballotExpD k r :=
      one_le_sum_ballotExpD_dvd hk hm2 hmk
    have hdiff_BA : (B : ℤ) - (A : ℤ) = ∑ r ∈ S, ballotExpD k r := by
      dsimp only [B, A]
      push_cast
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      omega
    have hA1_le_B : A + 1 ≤ B := by omega
    have hB_eq : B = A + (B - A) := by omega
    rw [hB_eq, pow_add, mul_assoc (q ^ A)] at hcleared_Q
    have hcleared_Q' : q ^ A * (DQ * U₁) = q ^ A * (q ^ (B - A) * U₂) := by
      calc q ^ A * (DQ * U₁) = DQ * (q ^ A * U₁) := by ring
        _ = q ^ A * (q ^ (B - A) * U₂) := hcleared_Q
    have hcancel := mul_left_cancel₀ (pow_ne_zero A hq_irr.ne_zero) hcleared_Q'
    have hq_prime : Prime q := UniqueFactorizationMonoid.irreducible_iff_prime.mp hq_irr
    have hq_dvd_pow : q ∣ q ^ (B - A) := by
      rw [show B - A = 1 + (B - A - 1) by omega, pow_add, pow_one]
      exact dvd_mul_right q _
    have hq_dvd_prod : q ∣ DQ * U₁ := by
      rw [hcancel]
      exact dvd_trans hq_dvd_pow (dvd_mul_right _ _)
    have hq_not_U₁ : ¬ (q ∣ U₁) := by
      have hdvd_pow_prod : ∀ (A : Finset ℕ) (g : ℕ → ℚ[X]) (e : ℕ → ℕ),
          (∀ r ∈ A, ¬ (q ∣ g r)) → ¬ (q ∣ ∏ r ∈ A, g r ^ e r) := by
        intro A g e hg hd
        induction A using Finset.induction_on with
        | empty =>
            rw [Finset.prod_empty] at hd
            exact hq_irr.not_isUnit (isUnit_of_dvd_one hd)
        | insert a A ha ih =>
            rw [Finset.prod_insert ha] at hd
            rcases hq_prime.dvd_or_dvd hd with hpow | hrest
            · exact hg a (mem_insert_self a A) (hq_prime.dvd_of_dvd_pow hpow)
            · exact ih (fun r hr ↦ hg r (mem_insert_of_mem hr)) hrest
      dsimp only [U₁]
      intro hd
      rcases hq_prime.dvd_or_dvd hd with hS | hT
      · exact hdvd_pow_prod S u _ hu_not_dvd hS
      · exact hdvd_pow_prod T (meanderChebyshev ℚ) _ hq_not_T hT
    have hq_phi : φ q = 0 := hq_eval
    have hq_dvd_DQ : q ∣ DQ := (hq_prime.dvd_or_dvd hq_dvd_prod).resolve_right hq_not_U₁
    have hDQ_eval : φ DQ = 0 := by
      rcases hq_dvd_DQ with ⟨g, hg⟩
      rw [hg, map_mul, hq_phi, zero_mul]
    have hLHS_zero : Polynomial.eval₂ (Int.castRingHom K) x D = 0 := by
      have hcomp : (Rat.castHom K).comp (Int.castRingHom ℚ) = Int.castRingHom K := by
        ext n; simp
      rw [← hcomp, ← Polynomial.eval₂_map (Int.castRingHom ℚ) (Rat.castHom K)]
      exact hDQ_eval
    have hsum_ne : ∑ r ∈ S, ballotExpD k r ≠ 0 := by omega
    obtain ⟨r₁, hr₁_S, hr₁_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum_ne
    have hr₁_mem : r₁ ∈ Icc 1 k := (mem_filter.mp hr₁_S).1
    have hr₁_eval : (meanderChebyshev K r₁).eval x = 0 := by
      rw [← eval_meanderChebyshev_rat_eq_eval]
      rcases hq_dvd_S r₁ hr₁_S with ⟨g, hg⟩
      change φ (meanderChebyshev ℚ r₁) = 0
      rw [hg, map_mul, hq_phi, zero_mul]
    have hRHS_zero : ∏ r ∈ Icc 1 k, ((meanderChebyshev K r).eval x) ^ (ballotExpD k r) = 0 := by
      refine Finset.prod_eq_zero hr₁_mem ?_
      rw [hr₁_eval, zero_zpow _ hr₁_ne]
    rw [hLHS_zero, hRHS_zero]
  · push Not at hroot
    let ψ : ℤ[X] →+* K := Polynomial.eval₂RingHom (Int.castRingHom K) x
    have heval := congrArg ψ hcleared
    have hmapP : ∀ r : ℕ, ψ (meanderChebyshev ℤ r) = (meanderChebyshev K r).eval x := fun r ↦ by
      exact (eval_meanderChebyshev_eq_eval₂ r x).symm
    simp only [map_mul, map_prod, map_pow, hmapP] at heval
    have hden_ne : (∏ r ∈ Icc 1 k, ((meanderChebyshev K r).eval x) ^ (-ballotExpD k r).toNat) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun r hr ↦ pow_ne_zero _ (hroot r hr)
    have hpow_div : ∀ r ∈ Icc 1 k,
        ((meanderChebyshev K r).eval x) ^ (ballotExpD k r) *
          ((meanderChebyshev K r).eval x) ^ (-ballotExpD k r).toNat =
          ((meanderChebyshev K r).eval x) ^ (ballotExpD k r).toNat := fun r hr ↦ by
      have hne := hroot r hr
      rw [← zpow_natCast (((meanderChebyshev K r).eval x)) (-ballotExpD k r).toNat,
        ← zpow_add₀ hne, ← zpow_natCast]
      congr 1
      omega
    have hprod_eq :
        (∏ r ∈ Icc 1 k, ((meanderChebyshev K r).eval x) ^ (ballotExpD k r)) *
          (∏ r ∈ Icc 1 k, ((meanderChebyshev K r).eval x) ^ (-ballotExpD k r).toNat) =
          ∏ r ∈ Icc 1 k, ((meanderChebyshev K r).eval x) ^ (ballotExpD k r).toNat := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl hpow_div
    exact mul_right_cancel₀ hden_ne (heval.trans hprod_eq.symm)

private lemma det_cancel_meanderChebyshev_shift {m : ℕ} (D : ℤ[X]) (f : ℕ → ℕ) (d : ℕ → ℤ)
    (hd : ∀ r ∈ Icc 1 m, d r = (f r : ℤ) - (f (r + 1) : ℤ))
    (hf_gt : f (m + 1) = 0)
    (h : D * ∏ r ∈ Icc 1 m, (meanderChebyshev ℤ (r - 1)) ^ f r =
      ∏ r ∈ Icc 1 m, (meanderChebyshev ℤ r) ^ f r) :
    D * ∏ r ∈ Icc 1 m, (meanderChebyshev ℤ r) ^ (-d r).toNat =
      ∏ r ∈ Icc 1 m, (meanderChebyshev ℤ r) ^ (d r).toNat := by
  have hshift :
      ∏ r ∈ Icc 1 m, (meanderChebyshev ℤ (r - 1)) ^ f r =
        ∏ r ∈ Icc 1 m, (meanderChebyshev ℤ r) ^ f (r + 1) := by
    cases m with
    | zero => simp
    | succ m =>
        have hL : Icc 1 (m + 1) = insert 1 (Icc 2 (m + 1)) := by
          ext r; simp only [mem_Icc, mem_insert]; omega
        have hR : Icc 1 (m + 1) = insert (m + 1) (Icc 1 m) := by
          ext r; simp only [mem_Icc, mem_insert]; omega
        conv_lhs => rw [hL]
        conv_rhs => rw [hR]
        rw [prod_insert (by simp only [mem_Icc]; omega), Nat.sub_self, meanderChebyshev_zero,
          one_pow, one_mul, prod_insert (by simp only [mem_Icc]; omega), hf_gt, pow_zero, one_mul]
        refine prod_nbij (fun r ↦ r - 1) ?_ ?_ ?_ ?_
        · intro r hr; simp only [mem_Icc] at hr ⊢; omega
        · intro r₁ hr₁ r₂ hr₂ hEq
          simp only [mem_coe, mem_Icc] at hr₁ hr₂; dsimp only at hEq; omega
        · intro r hr; simp only [mem_coe, mem_Icc] at hr
          exact ⟨r + 1, mem_coe.mpr (mem_Icc.mpr ⟨by omega, by omega⟩), by dsimp only; omega⟩
        · intro r hr; simp only [mem_Icc] at hr
          rw [show r - 1 + 1 = r by omega]
  rw [hshift] at h
  let g : ℕ → ℕ := fun r ↦ min (f r) (f (r + 1))
  have hLHS : ∏ r ∈ Icc 1 m, (meanderChebyshev ℤ r) ^ f (r + 1) =
      (∏ r ∈ Icc 1 m, (meanderChebyshev ℤ r) ^ (-d r).toNat) *
        ∏ r ∈ Icc 1 m, (meanderChebyshev ℤ r) ^ g r := by
    rw [← prod_mul_distrib]
    refine prod_congr rfl fun r hr ↦ ?_
    have hdr := hd r hr
    rw [← pow_add]
    congr 1; dsimp only [g]; omega
  have hRHS : ∏ r ∈ Icc 1 m, (meanderChebyshev ℤ r) ^ f r =
      (∏ r ∈ Icc 1 m, (meanderChebyshev ℤ r) ^ (d r).toNat) *
        ∏ r ∈ Icc 1 m, (meanderChebyshev ℤ r) ^ g r := by
    rw [← prod_mul_distrib]
    refine prod_congr rfl fun r hr ↦ ?_
    have hdr := hd r hr
    rw [← pow_add]
    congr 1; dsimp only [g]; omega
  rw [hLHS, hRHS, ← mul_assoc] at h
  have hC_ne : (∏ r ∈ Icc 1 m, (meanderChebyshev ℤ r) ^ g r) ≠ 0 :=
    prod_ne_zero_iff.mpr fun r _ ↦ pow_ne_zero _ (monic_meanderChebyshev_local r).ne_zero
  exact mul_right_cancel₀ hC_ne h

/-- Given `D ∈ ℤ[X]` and down-step multiplicity `f : ℕ → ℕ` matching the unit-colored Dyck walk
counts on `1 ≤ r` and satisfying Di Francesco's shift relation up to `2 * k`, evaluating `D` along
`ℤ →+* K` (`[Field K] [CharZero K]`) at any `x : K` yields `∏ r ∈ Icc 1 k, P_r(x) ^ d_{k, r}`. -/
theorem eval_meander_eq_zpow_of_unit_walk (K : Type*) [Field K] [CharZero K]
    {k : ℕ} (hk : 1 ≤ k) (D : ℤ[X]) (f : ℕ → ℕ) (x : K)
    (hunit : ∀ r : ℕ, 1 ≤ r → (f r : ℤ) =
      (if r ≤ k then ((2 * k).choose (k - r) : ℤ) else 0) -
        (if r + 1 ≤ k then ((2 * k).choose (k - r - 1) : ℤ) else 0))
    (huniv : D * ∏ r ∈ Icc 1 (2 * k), (meanderChebyshev ℤ (r - 1)) ^ f r =
      ∏ r ∈ Icc 1 (2 * k), (meanderChebyshev ℤ r) ^ f r) :
    Polynomial.eval₂ (Int.castRingHom K) x D =
      ∏ r ∈ Icc 1 k, ((meanderChebyshev K r).eval x) ^ (ballotExpD k r) := by
  have hf_eq : ∀ r : ℕ, 1 ≤ r → f r = ballotF k r := fun r hr ↦ by
    have hu := hunit r hr
    have hfb := ballotF_int_eq k r
    by_cases hrk : r ≤ k
    · by_cases hr1 : r + 1 ≤ k
      · have h0 : (0 : ℤ) ≤ (k : ℤ) - r := by omega
        have h1 : (0 : ℤ) ≤ (k : ℤ) - r - 1 := by omega
        simp only [hrk, hr1, ↓reduceIte] at hu
        simp only [cInt_def, h0, h1, ↓reduceIte] at hfb
        have hc0 : ((k : ℤ) - r).toNat = k - r := by omega
        have hc1 : ((k : ℤ) - r - 1).toNat = k - r - 1 := by omega
        rw [hc0, hc1] at hfb
        omega
      · have heqk : r = k := by omega
        simp only [hrk, hr1, ↓reduceIte] at hu
        rw [heqk] at hu ⊢
        simp only [Nat.sub_self, Nat.choose_zero_right, Nat.cast_one, sub_zero] at hu
        rw [ballotF_self k]
        omega
    · have hn1 : ¬ (r + 1 ≤ k) := by omega
      simp only [hrk, hn1, ↓reduceIte, sub_self] at hu
      simp only [cInt_def, show ¬ (0 : ℤ) ≤ (k : ℤ) - r by omega,
        show ¬ (0 : ℤ) ≤ (k : ℤ) - r - 1 by omega, ↓reduceIte, sub_self] at hfb
      omega
  have hf_zero : ∀ r : ℕ, k < r → f r = 0 := fun r hr ↦ by
    rw [hf_eq r (by omega)]
    simp [ballotF_def, show ¬ (r < k) by omega, show r ≠ k by omega]
  have hshrink : ∀ g : ℕ → ℤ[X],
      ∏ r ∈ Icc 1 (2 * k), g r ^ f r = ∏ r ∈ Icc 1 k, g r ^ f r := fun g ↦
    (prod_subset (Icc_subset_Icc_right (by omega : k ≤ 2 * k)) fun r hr hnot ↦ by
      have hgt : k < r := by simp only [mem_Icc] at hr hnot; omega
      rw [hf_zero r hgt, pow_zero]).symm
  rw [hshrink (fun r ↦ meanderChebyshev ℤ (r - 1)), hshrink (fun r ↦ meanderChebyshev ℤ r)] at huniv
  have hcleared := det_cancel_meanderChebyshev_shift D f (ballotExpD k)
    (fun r hr ↦ by
      have hr1 : 1 ≤ r := (mem_Icc.mp hr).1
      rw [ballotExpD_eq_diff, ← hf_eq r hr1, ← hf_eq (r + 1) (by omega)])
    (hf_zero (k + 1) (by omega)) huniv
  exact eval_cleared_meander_eq_zpow K hk D x hcleared

end CharZeroSpecialization

end

end PaperLib.Finpartition
