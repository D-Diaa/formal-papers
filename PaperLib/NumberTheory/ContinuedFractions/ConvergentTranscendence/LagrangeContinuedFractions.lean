/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.ContinuedFractions.QuadraticPeriodic
public import PaperLib.NumberTheory.DiophantineApproximation.BadlyApproximable
public import Mathlib.RingTheory.Algebraic.Defs

import PaperLib.Algebra.ContinuedFractions.Approximation
import PaperLib.Algebra.ContinuedFractions.DiophantineOptimality
import PaperLib.Algebra.ContinuedFractions.Evaluation
import PaperLib.Algebra.ContinuedFractions.PeriodicBinet
import PaperLib.Algebra.ContinuedFractions.PeriodicMatrix
import Mathlib.Algebra.ContinuedFractions.Determinant
import Mathlib.NumberTheory.DiophantineApproximation.ContinuedFractions
import Mathlib.NumberTheory.Real.GoldenRatio
import Mathlib.NumberTheory.Transcendental.Liouville.Basic
import Mathlib.NumberTheory.Transcendental.Liouville.LiouvilleNumber
import Mathlib.RingTheory.Localization.Integral
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.NumberTheory.DiophantineApproximation.ContinuedFractions.Basic
import TauCeti.NumberTheory.DiophantineApproximation.ContinuedFractions.PartialQuotients
import TauCeti.NumberTheory.DiophantineApproximation.Exponent

/-!
# Lagrange's Continued Fractions, Diophantine Approximations, and Convergent Transcendence

This module develops the classical regular continued-fraction theory underlying Diophantine
approximation and transcendence via convergent growth:

1. **Cassini / continuant determinant identities** (`continuedFraction_determinant_identity`,
   `continuedFraction_determinant_identity_int`, `continuedFraction_abs_convergent_succ_sub`):
   unimodularity of consecutive regular continued-fraction convergents over arbitrary ordered
   fields and in reduced integer form over `ℝ`.
2. **Strict two-sided convergent approximation sandwiches**
   (`continuedFraction_bestApprox_sandwich`, `continuedFraction_partialQuotient_sandwich`):
   strict upper and lower bounds on `|x - p_n / q_n|` in terms of consecutive convergent
   denominators `q_n, q_{n+1}` and the partial quotient `a_{n+1}` for every irrational `x : ℝ`.
3. **Legendre's theorem and Borel--Hurwitz theorems** (`legendre_halfInvSq_isConvergent_real`,
   `legendre_halfInvSq_sharpness`, `hurwitz_threeConsecutive_one_div_sqrt5`,
   `hurwitz_infinite_convergents_one_div_sqrt5`, `hurwitz_goldenRatio_sharpness`) together with
   exact sharpness at `1 / 2` and `1 / √5`.
4. **Full bidirectional Euler--Lagrange theorem** (`HasEventuallyPeriodicCF`,
   `eulerLagrange_infEvalInt_iff_quadratic`, `eulerLagrange_eventuallyPeriodic_iff_quadratic`):
   a real number `x` is a quadratic irrational if and only if `x` is irrational and its
   continued-fraction digit sequence `cfDigit (Int.fract x)` is eventually periodic.
5. **Rapid partial-quotient growth and transcendence** (`HasRapidPartialQuotientGrowth`,
   `unboundedRapidPartialQuotients_transcendental`,
   `unboundedRapidPartialQuotients_elem_transcendental`):
   five-way equivalence between `limsup (log a_{n+1} / log q_n) = ⊤`, super-polynomial
   partial-quotient growth `∀ M, ∃ᶠ n, q_n ^ M < a_{n+1}`, `Liouville x`, and
   `TauCeti.irrationalityExponent x = ⊤`, yielding `Transcendental ℚ x` via Liouville's theorem
   together with `PGL₂(ℚ)` Möbius invariance and vanishing `limsup` for bounded partial
   quotients.

All results are proved unconditionally under standard Lean axioms.

## Main definitions

* `PaperLib.NumberTheory.ContinuedFractions.HasEventuallyPeriodicCF`: predicate that a real
  number is irrational with eventually periodic fractional-part continued-fraction digits.
* `PaperLib.NumberTheory.ContinuedFractions.HasRapidPartialQuotientGrowth`: predicate that a real
  number is irrational with `limsup (log a_{n+1} / log q_n) = ⊤` in `ℝ≥0∞`.

## Main results

Inside `PaperLib.NumberTheory.ContinuedFractions`:

* **Cassini determinant identities**: `continuedFraction_determinant_identity`,
  `continuedFraction_determinant_identity_succ`, `continuedFraction_determinant_identity_int`,
  `continuedFraction_determinant_identity_int_succ`,
  `continuedFraction_determinant_identity_irrational`,
  `continuedFraction_abs_convergent_succ_sub`.
* **Two-sided approximation sandwiches**: `continuedFraction_abs_sub_convergent_lt`,
  `continuedFraction_bestApprox_sandwich`, `continuedFraction_partialQuotient_sandwich`.
* **Legendre and Borel--Hurwitz theorems**: `legendre_halfInvSq_isConvergent_real`,
  `legendre_halfInvSq_sharpness`, `hurwitz_threeConsecutive_one_div_sqrt5`,
  `hurwitz_infinite_convergents_one_div_sqrt5`, `hurwitz_goldenRatio_sharpness`.
* **Bidirectional Euler--Lagrange theorem**: `eulerLagrange_infEvalInt_iff_quadratic`,
  `eulerLagrange_eventuallyPeriodic_iff_quadratic`,
  `eulerLagrange_hasEventuallyPeriodicCF_iff_quadratic`,
  `eulerLagrange_eventuallyPeriodicFrom_iff_quadratic`,
  `eulerLagrange_eventuallyPeriodicFrom_even_iff_quadratic`,
  `HasEventuallyPeriodicCF.hasBoundedPartialQuotients`.
* **Rapid partial-quotient growth and transcendence**:
  `unboundedRapidPartialQuotients_irrationalityExponent_eq_top`,
  `unboundedRapidPartialQuotients_liouville`, `unboundedRapidPartialQuotients_transcendental`,
  `unboundedRapidPartialQuotients_elem_liouville`,
  `unboundedRapidPartialQuotients_elem_transcendental`,
  `unboundedRapidPartialQuotients_frequently_transcendental`,
  `hasRapidPartialQuotientGrowth_iff_irrationalityExponent_eq_top`,
  `hasRapidPartialQuotientGrowth_iff_liouville`,
  `hasRapidPartialQuotientGrowth_iff_forall_frequently_den_pow_lt`,
  `hasRapidPartialQuotientGrowth_iff_forall_exists_den_pow_lt`,
  `hasRapidPartialQuotientGrowth_mobius_iff`,
  `hasBoundedPartialQuotients_limsup_log_partialQuotient_eq_zero`,
  `not_hasRapidPartialQuotientGrowth_of_hasBoundedPartialQuotients`,
  `not_hasRapidPartialQuotientGrowth_of_isQuadraticIrrational`.

## References

* [G. H. Hardy, E. M. Wright, D. R. Heath-Brown, and J. H. Silverman, *An Introduction to the
  Theory of Numbers*][hardy2008introduction] (2008), 6th ed., Oxford University Press,
  Ch. X--XI (Continued Fractions; Liouville's Theorem), ISBN 978-0-19-921986-5.
* A. Ya. Khinchin, *Continued Fractions* (1997), Dover reprint of 1964 ed., Dover Publications,
  Ch. I--II, ISBN 0-486-69630-8.
* Y. Bugeaud, *Approximation by Algebraic Numbers* (2004), Cambridge Tracts in Mathematics 160,
  Cambridge University Press, Ch. 1 & Ch. 3.

## Tags

continued fractions, Cassini determinant, Legendre's theorem, Borel--Hurwitz theorem,
Euler--Lagrange theorem, quadratic irrationals, irrationality exponent, Liouville numbers,
transcendence
-/

public section

open Filter Set
open scoped ENNReal

namespace PaperLib.NumberTheory.ContinuedFractions

/-! ### Section 1: Cassini / Continuant Determinant Identities -/

section CassiniDeterminants

/-- Unimodular Cassini determinant identity for consecutive convergents of a simple continued
fraction `c : ContFract K` over an ordered field `K`: for `1 ≤ n` before termination,
`p_n * q_{n - 1} - p_{n - 1} * q_n = (-1) ^ (n - 1)`. -/
theorem continuedFraction_determinant_identity {K : Type*} [Field K] [LT K]
    (c : ContFract K) {n : ℕ} (hn : 1 ≤ n)
    (hterm : ¬(c : GenContFract K).TerminatedAt (n - 1)) :
    (c : GenContFract K).nums n * (c : GenContFract K).dens (n - 1) -
      (c : GenContFract K).nums (n - 1) * (c : GenContFract K).dens n =
      (-1 : K) ^ (n - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [Nat.add_sub_cancel] at hterm ⊢
  have hdet := (c : SimpContFract K).determinant hterm
  linear_combination -hdet

/-- Successor-indexed Cassini determinant identity for a simple continued fraction `c`:
`p_{n + 1} * q_n - p_n * q_{n + 1} = (-1) ^ n` whenever `¬(c : GenContFract K).TerminatedAt n`. -/
theorem continuedFraction_determinant_identity_succ {K : Type*} [Field K] [LT K]
    (c : ContFract K) (n : ℕ) (hterm : ¬(c : GenContFract K).TerminatedAt n) :
    (c : GenContFract K).nums (n + 1) * (c : GenContFract K).dens n -
      (c : GenContFract K).nums n * (c : GenContFract K).dens (n + 1) =
      (-1 : K) ^ n := by
  simpa using continuedFraction_determinant_identity c (Nat.succ_pos n) hterm

/-- Successor-indexed integer Cassini determinant identity for consecutive reduced rational
convergents of a real number `x` before termination. -/
theorem continuedFraction_determinant_identity_int_succ {x : ℝ} {n : ℕ}
    (hterm : ¬(GenContFract.of x).TerminatedAt n) :
    (x.convergent (n + 1)).num * ((x.convergent n).den : ℤ) -
      (x.convergent n).num * ((x.convergent (n + 1)).den : ℤ) =
      (-1 : ℤ) ^ n := by
  have hdet : (GenContFract.of x).nums (n + 1) * (GenContFract.of x).dens n -
      (GenContFract.of x).nums n * (GenContFract.of x).dens (n + 1) = (-1 : ℝ) ^ n :=
    continuedFraction_determinant_identity_succ (ContFract.of x) n hterm
  rw [← Real.num_convergent, ← Real.num_convergent,
    ← Real.den_convergent, ← Real.den_convergent] at hdet
  exact_mod_cast hdet

/-- Integer Cassini determinant identity for consecutive reduced rational convergents of a real
number `x` at index `n ≥ 1` before termination. -/
theorem continuedFraction_determinant_identity_int {x : ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hterm : ¬(GenContFract.of x).TerminatedAt (n - 1)) :
    (x.convergent n).num * ((x.convergent (n - 1)).den : ℤ) -
      (x.convergent (n - 1)).num * ((x.convergent n).den : ℤ) =
      (-1 : ℤ) ^ (n - 1) := by
  have hsub := continuedFraction_determinant_identity_int_succ (x := x) hterm
  rwa [Nat.sub_add_cancel hn] at hsub

/-- Integer Cassini determinant identity for consecutive convergents of an irrational real
number `x` at every index `n ≥ 1`. -/
theorem continuedFraction_determinant_identity_irrational {x : ℝ} (hx : Irrational x)
    {n : ℕ} (hn : 1 ≤ n) :
    (x.convergent n).num * ((x.convergent (n - 1)).den : ℤ) -
      (x.convergent (n - 1)).num * ((x.convergent n).den : ℤ) =
      (-1 : ℤ) ^ (n - 1) :=
  continuedFraction_determinant_identity_int hn (hx.not_of_terminatedAt (n - 1))

/-- Exact distance between consecutive convergents of an irrational real number `x`:
`|p_{n + 1} / q_{n + 1} - p_n / q_n| = 1 / (q_n * q_{n + 1})`. -/
theorem continuedFraction_abs_convergent_succ_sub {x : ℝ} (hx : Irrational x) (n : ℕ) :
    |(x.convergent (n + 1) : ℝ) - (x.convergent n : ℝ)| =
      1 / (((x.convergent n).den : ℝ) * ((x.convergent (n + 1)).den : ℝ)) := by
  have hdet :
      ((x.convergent (n + 1)).num : ℝ) * ((x.convergent n).den : ℝ) -
        ((x.convergent n).num : ℝ) * ((x.convergent (n + 1)).den : ℝ) =
        (-1 : ℝ) ^ n := by
    have h := continuedFraction_determinant_identity_int_succ (hx.not_of_terminatedAt n)
    exact_mod_cast h
  have hq0 : (0 : ℝ) < ((x.convergent n).den : ℝ) := by positivity
  have hq1 : (0 : ℝ) < ((x.convergent (n + 1)).den : ℝ) := by positivity
  have hdiff :
      (x.convergent (n + 1) : ℝ) - (x.convergent n : ℝ) =
        (-1 : ℝ) ^ n / (((x.convergent n).den : ℝ) * ((x.convergent (n + 1)).den : ℝ)) := by
    rw [Rat.cast_def, Rat.cast_def]
    field_simp [hq0.ne', hq1.ne']
    linarith
  rw [hdiff, abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_pos (mul_pos hq0 hq1)]

end CassiniDeterminants

/-! ### Section 2: Strict Two-Sided Convergent Approximation Sandwiches -/

section ApproximationSandwiches

/-- Strict upper approximation bound for every convergent of an irrational real number `x`:
`|x - p_n / q_n| < 1 / (q_n * q_{n + 1})`. -/
theorem continuedFraction_abs_sub_convergent_lt {x : ℝ} (hx : Irrational x) (n : ℕ) :
    |x - (x.convergent n : ℝ)| <
      1 / (((x.convergent n).den : ℝ) * ((x.convergent (n + 1)).den : ℝ)) := by
  have hsum := PaperLib.GenContFract.abs_sub_of_convs_add_abs_sub_of_convs_succ x n
  rw [Real.convs_eq_convergent x n, Real.convs_eq_convergent x (n + 1),
    continuedFraction_abs_convergent_succ_sub hx n] at hsum
  have hpos : 0 < |x - (x.convergent (n + 1) : ℝ)| :=
    abs_pos.mpr (sub_ne_zero.mpr (hx.ne_rat (x.convergent (n + 1))))
  linarith

/-- Strict two-sided denominator sandwich for every convergent of an irrational real number `x`:
`1 / (q_n * (q_{n + 1} + q_n)) < |x - p_n / q_n| < 1 / (q_n * q_{n + 1})`. -/
theorem continuedFraction_bestApprox_sandwich {x : ℝ} (hx : Irrational x) (n : ℕ) :
    1 / (((x.convergent n).den : ℝ) *
        (((x.convergent (n + 1)).den : ℝ) + ((x.convergent n).den : ℝ))) <
      |x - (x.convergent n : ℝ)| ∧
    |x - (x.convergent n : ℝ)| <
      1 / (((x.convergent n).den : ℝ) * ((x.convergent (n + 1)).den : ℝ)) := by
  refine ⟨?_, continuedFraction_abs_sub_convergent_lt hx n⟩
  have hlow := Real.one_div_lt_abs_sub_convergent hx n
  rwa [add_comm ((x.convergent n).den : ℝ) ((x.convergent (n + 1)).den : ℝ)] at hlow

/-- Strict two-sided partial-quotient sandwich for every convergent of an irrational real
number `x`:
`1 / ((a_{n + 1} + 2) * q_n ^ 2) < |x - p_n / q_n| < 1 / (a_{n + 1} * q_n ^ 2)`. -/
theorem continuedFraction_partialQuotient_sandwich {x : ℝ} (hx : Irrational x) (n : ℕ) :
    1 / (((x.partialQuotient n : ℝ) + 2) * ((x.convergent n).den : ℝ) ^ 2) <
      |x - (x.convergent n : ℝ)| ∧
    |x - (x.convergent n : ℝ)| <
      1 / ((x.partialQuotient n : ℝ) * ((x.convergent n).den : ℝ) ^ 2) := by
  refine ⟨hx.one_div_partialQuotient_add_two_mul_sq_lt_abs_sub_convergent n, ?_⟩
  have hlt := continuedFraction_abs_sub_convergent_lt hx n
  have ha1 : (1 : ℝ) ≤ (x.partialQuotient n : ℝ) := by
    exact_mod_cast hx.one_le_partialQuotient n
  have hqpos : (0 : ℝ) < ((x.convergent n).den : ℝ) := by positivity
  have hmul : (x.partialQuotient n : ℝ) * ((x.convergent n).den : ℝ) ≤
      ((x.convergent (n + 1)).den : ℝ) := by
    exact_mod_cast hx.partialQuotient_mul_den_convergent_le n
  have hden : (x.partialQuotient n : ℝ) * ((x.convergent n).den : ℝ) ^ 2 ≤
      ((x.convergent n).den : ℝ) * ((x.convergent (n + 1)).den : ℝ) := by
    have := mul_le_mul_of_nonneg_left hmul hqpos.le
    linarith
  have hpos_lhs : 0 < (x.partialQuotient n : ℝ) * ((x.convergent n).den : ℝ) ^ 2 := by
    positivity
  exact lt_of_lt_of_le hlt (one_div_le_one_div_of_le hpos_lhs hden)

end ApproximationSandwiches

/-! ### Section 3: Legendre's Theorem and Borel--Hurwitz Theorems -/

section LegendreHurwitz

/-- Legendre's theorem over `ℝ` in integer-fraction form: if `|x - p / q| < 1 / (2 * q ^ 2)` for
`p, q : ℤ` with `0 < q`, then `p / q` equals a convergent of `x`. -/
theorem legendre_halfInvSq_isConvergent_real {x : ℝ} {p q : ℤ} (hq : 0 < q)
    (happrox : |x - (p : ℝ) / q| < 1 / (2 * (q : ℝ) ^ 2)) :
    ∃ n : ℕ, (x.convergent n : ℝ) = (p : ℝ) / q := by
  set r : ℚ := Rat.divInt p q
  have hr_cast : (r : ℝ) = (p : ℝ) / (q : ℝ) := by simp [r, Rat.divInt_eq_div]
  have hden_le : (r.den : ℝ) ≤ (q : ℝ) := by
    exact_mod_cast Int.le_of_dvd hq (Rat.den_dvd p q)
  have hrpos : (0 : ℝ) < (r.den : ℝ) := Nat.cast_pos.mpr r.pos
  have hsq : 2 * (r.den : ℝ) ^ 2 ≤ 2 * (q : ℝ) ^ 2 := by nlinarith
  have happrox' : |x - (r : ℝ)| < 1 / (2 * (r.den : ℝ) ^ 2) := by
    rw [hr_cast]
    exact happrox.trans_le (one_div_le_one_div_of_le (by positivity) hsq)
  obtain ⟨n, hn⟩ := Real.exists_rat_eq_convergent happrox'
  exact ⟨n, by rw [← hn, hr_cast]⟩

/-- Sharpness of Legendre's constant `1 / 2`: for every `ε > 1 / 2`, there exist an irrational
`x` and a non-convergent rational `r` with `|x - r| < ε / r.den ^ 2`. -/
theorem legendre_halfInvSq_sharpness {ε : ℝ} (hε : 1 / 2 < ε) :
    ∃ x : ℝ, Irrational x ∧
      ∃ r : ℚ, |x - (r : ℝ)| < ε / (r.den : ℝ) ^ 2 ∧ ∀ n : ℕ, x.convergent n ≠ r := by
  obtain ⟨α, hα, r, hr, hne⟩ := Real.exists_irrational_rat_approxCoeff_lt_and_forall_convs_ne hε
  refine ⟨α, hα, r, Real.approxCoeff_lt_iff.mp hr, fun n hconv ↦ ?_⟩
  apply hne n
  rw [Real.convs_eq_convergent α n, hconv]

/-- Borel's three-convergent theorem: among any three consecutive convergents of `x : ℝ`, at
least one satisfies Hurwitz's `1 / (√5 * q ^ 2)` inequality. -/
theorem hurwitz_threeConsecutive_one_div_sqrt5 (x : ℝ) (n : ℕ) :
    |x - (x.convergent n : ℝ)| <
        1 / (Real.sqrt 5 * ((x.convergent n).den : ℝ) ^ 2) ∨
      |x - (x.convergent (n + 1) : ℝ)| <
        1 / (Real.sqrt 5 * ((x.convergent (n + 1)).den : ℝ) ^ 2) ∨
      |x - (x.convergent (n + 2) : ℝ)| <
        1 / (Real.sqrt 5 * ((x.convergent (n + 2)).den : ℝ) ^ 2) := by
  simpa only [← Real.convs_eq_convergent, Real.den_convergent] using
    PaperLib.GenContFract.borel_of_convs x n

/-- Convergent-index form of Hurwitz's theorem: infinitely many convergents of any irrational
`x : ℝ` satisfy `|x - p_k / q_k| < 1 / (√5 * q_k ^ 2)`. -/
theorem hurwitz_infinite_convergents_one_div_sqrt5 {x : ℝ} (hx : Irrational x) :
    {k : ℕ | |x - (x.convergent k : ℝ)| <
      1 / (Real.sqrt 5 * ((x.convergent k).den : ℝ) ^ 2)}.Infinite :=
  PaperLib.Real.infinite_convergent_abs_sub_lt_one_div_sqrt_five_mul_den_sq hx

/-- Sharpness of Hurwitz's constant `1 / √5` at the golden ratio: for every `c < 1 / √5`, only
finitely many rationals satisfy `|φ - r| < c / r.den ^ 2`. -/
theorem hurwitz_goldenRatio_sharpness {c : ℝ} (hc : c < 1 / Real.sqrt 5) :
    {r : ℚ | |Real.goldenRatio - (r : ℝ)| < c / (r.den : ℝ) ^ 2}.Finite := by
  have hfin0 : {r : ℚ | |((Real.sqrt 5 - 1) / 2 : ℝ) - (r : ℝ)| < c / (r.den : ℝ) ^ 2}.Finite := by
    have hfin := Real.finite_rat_approxCoeff_golden_sub_one_lt hc
    have hset : {r : ℚ | |((Real.sqrt 5 - 1) / 2 : ℝ) - (r : ℝ)| < c / (r.den : ℝ) ^ 2} =
        {r : ℚ | Real.approxCoeff ((Real.sqrt 5 - 1) / 2) r < c} := by
      ext r; simp only [Set.mem_ofPred_eq, Real.approxCoeff_lt_iff]
    rwa [hset]
  have hmap : {r : ℚ | |Real.goldenRatio - (r : ℝ)| < c / (r.den : ℝ) ^ 2} ⊆
      (fun r : ℚ ↦ r - 1) ⁻¹'
        {r : ℚ | |((Real.sqrt 5 - 1) / 2 : ℝ) - (r : ℝ)| < c / (r.den : ℝ) ^ 2} := by
    intro r hr
    simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hr ⊢
    have hden_eq : (r - 1).den = r.den := by
      have hsub : r - 1 = (((r.num - (r.den : ℤ)) : ℤ) : ℚ) / (r.den : ℤ) := by
        have hd : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.pos.ne'
        conv_lhs => rw [← Rat.num_div_den r]
        push_cast; rw [div_sub_one hd]
      rw [hsub]
      have hcop : (r.num - (r.den : ℤ)).natAbs.Coprime r.den := by
        rw [← Int.natAbs_natCast r.den, ← Int.isCoprime_iff_nat_coprime]
        have hcop0 : IsCoprime r.num (r.den : ℤ) := by
          rw [Int.isCoprime_iff_nat_coprime, Int.natAbs_natCast]; exact r.reduced
        simpa using
          (IsCoprime.sub_mul_right_left_iff (x := r.num) (y := (r.den : ℤ)) (z := 1)).mpr hcop0
      simpa using Rat.den_div_eq_of_coprime (Int.natCast_pos.mpr r.pos) hcop
    have hdiff : ((Real.sqrt 5 - 1) / 2 : ℝ) - ((r - 1 : ℚ) : ℝ) =
        Real.goldenRatio - (r : ℝ) := by
      rw [Real.goldenRatio]; push_cast; ring
    rwa [hden_eq, hdiff]
  exact (hfin0.preimage (fun a _ b _ hab ↦ sub_left_inj.mp hab)).subset hmap

end LegendreHurwitz

/-! ### Section 4: Full Bidirectional Euler--Lagrange Theorem -/

section EulerLagrange

/-- A real number `x` has an eventually periodic infinite regular continued fraction when `x` is
irrational and its partial-quotient digit sequence `GenContFract.cfDigit (Int.fract x)` is
eventually periodic. -/
def HasEventuallyPeriodicCF (x : ℝ) : Prop :=
  Irrational x ∧ GenContFract.IsEventuallyPeriodic (GenContFract.cfDigit (Int.fract x))

/-- Characterization of `HasEventuallyPeriodicCF` as irrationality plus eventual periodicity of
the fractional-part continued-fraction digits. -/
@[grind =]
theorem hasEventuallyPeriodicCF_iff {x : ℝ} :
    HasEventuallyPeriodicCF x ↔
      Irrational x ∧ GenContFract.IsEventuallyPeriodic (GenContFract.cfDigit (Int.fract x)) :=
  Iff.rfl

/-- Every real number with an eventually periodic infinite continued fraction is irrational. -/
theorem HasEventuallyPeriodicCF.irrational {x : ℝ} (h : HasEventuallyPeriodicCF x) :
    Irrational x :=
  h.1

/-- Extract eventual periodicity of `cfDigit (Int.fract x)` from `HasEventuallyPeriodicCF x`. -/
theorem HasEventuallyPeriodicCF.isEventuallyPeriodic {x : ℝ} (h : HasEventuallyPeriodicCF x) :
    GenContFract.IsEventuallyPeriodic (GenContFract.cfDigit (Int.fract x)) :=
  h.2

/-- Extract an explicit preperiod `s` and positive period `m ≥ 1` from
`HasEventuallyPeriodicCF x`. -/
theorem HasEventuallyPeriodicCF.exists_period {x : ℝ} (h : HasEventuallyPeriodicCF x) :
    ∃ s m : ℕ, 1 ≤ m ∧
      GenContFract.IsEventuallyPeriodicFrom (GenContFract.cfDigit (Int.fract x)) s m := by
  rcases h.2 with ⟨s, m, hper⟩
  exact ⟨s, m, hper.pos, hper⟩

/-- Extract an explicit preperiod `s` and positive even period `m` from
`HasEventuallyPeriodicCF x`. -/
theorem HasEventuallyPeriodicCF.exists_even_period {x : ℝ} (h : HasEventuallyPeriodicCF x) :
    ∃ s m : ℕ, 1 ≤ m ∧ Even m ∧
      GenContFract.IsEventuallyPeriodicFrom (GenContFract.cfDigit (Int.fract x)) s m := by
  rcases h.2 with ⟨s, m, hper⟩
  exact ⟨s, 2 * m, by have := hper.pos; omega, even_two_mul m, hper.two_mul⟩

/-- Integer translation invariance of `HasEventuallyPeriodicCF`. -/
@[grind =]
theorem hasEventuallyPeriodicCF_add_intCast_iff {x : ℝ} (m : ℤ) :
    HasEventuallyPeriodicCF (x + m) ↔ HasEventuallyPeriodicCF x := by
  simp only [hasEventuallyPeriodicCF_iff, Int.fract_add_intCast, irrational_add_intCast_iff]

/-- Fractional-part invariance of `HasEventuallyPeriodicCF`. -/
@[grind =]
theorem hasEventuallyPeriodicCF_fract_iff {x : ℝ} :
    HasEventuallyPeriodicCF (Int.fract x) ↔ HasEventuallyPeriodicCF x := by
  have hfr : Int.fract (Int.fract x) = Int.fract x := Int.fract_fract x
  have hirr : Irrational (Int.fract x) ↔ Irrational x := by
    rw [Int.fract, irrational_sub_intCast_iff]
  simp only [hasEventuallyPeriodicCF_iff, hfr, hirr]

/-- Full bidirectional Euler--Lagrange theorem in infinite-continued-fraction evaluation form:
for any integer floor `a₀` and positive digit sequence `a : ℕ → ℕ` (`∀ n ≥ 1, 1 ≤ a n`), the
value `GenContFract.infEvalInt a₀ a` is a quadratic irrational if and only if `a` is eventually
periodic. -/
theorem eulerLagrange_infEvalInt_iff_quadratic (a₀ : ℤ) {a : ℕ → ℕ}
    (ha : ∀ n, 1 ≤ n → 1 ≤ a n) :
    Real.IsQuadraticIrrational (GenContFract.infEvalInt a₀ a) ↔
      GenContFract.IsEventuallyPeriodic a := by
  constructor
  · intro hquad
    have hfr : Int.fract (GenContFract.infEvalInt a₀ a) = GenContFract.infEvalInt 0 a := by
      rw [GenContFract.infEvalInt_eq_add a₀ ha, add_comm, Int.fract_add_intCast,
        Int.fract_eq_self.mpr ⟨(GenContFract.infEvalInt_zero_pos ha).le,
          GenContFract.infEvalInt_zero_lt_one ha⟩]
    obtain ⟨s, m, _, _, hper⟩ := hquad.exists_isEventuallyPeriodicFrom_cfDigit
    rw [hfr] at hper
    refine ⟨s, m, hper.pos, fun n hn ↦ ?_⟩
    have hn1 : 1 ≤ n := by omega
    have hnm1 : 1 ≤ n + m := by omega
    have heq := hper.2 n hn
    rwa [GenContFract.cfDigit_infEvalInt_zero ha hnm1,
      GenContFract.cfDigit_infEvalInt_zero ha hn1] at heq
  · rintro ⟨s, m, hper⟩
    refine Real.isQuadraticIrrational_iff.mpr ⟨GenContFract.irrational_infEvalInt a₀ ha, ?_⟩
    obtain ⟨A, B, C, hA, _, hquad⟩ :=
      GenContFract.exists_quad_eq_zero_of_isEventuallyPeriodicFrom a₀ ha hper
    exact ⟨A, B, C, hA, hquad⟩

/-- Full bidirectional Euler--Lagrange theorem for every real number `x`:
`x` is a quadratic irrational if and only if `x` is irrational and its continued-fraction digit
sequence `GenContFract.cfDigit (Int.fract x)` is eventually periodic. -/
theorem eulerLagrange_eventuallyPeriodic_iff_quadratic (x : ℝ) :
    Real.IsQuadraticIrrational x ↔
      Irrational x ∧ GenContFract.IsEventuallyPeriodic (GenContFract.cfDigit (Int.fract x)) := by
  constructor
  · intro hx
    obtain ⟨s, m, _, _, hper⟩ := hx.exists_isEventuallyPeriodicFrom_cfDigit
    exact ⟨hx.irrational, hper.isEventuallyPeriodic⟩
  · rintro ⟨hx_irr, hper⟩
    have hfr_mem : Int.fract x ∈ Set.Ico (0 : ℝ) 1 :=
      ⟨Int.fract_nonneg x, Int.fract_lt_one x⟩
    have hfr_irr : Irrational (Int.fract x) := by
      rw [Int.fract]
      exact hx_irr.sub_intCast ⌊x⌋
    have ha : ∀ n, 1 ≤ n → 1 ≤ GenContFract.cfDigit (Int.fract x) n :=
      (GenContFract.irrational_iff_forall_one_le_cfDigit hfr_mem).mp hfr_irr
    have heval : GenContFract.infEvalInt ⌊x⌋ (GenContFract.cfDigit (Int.fract x)) = x :=
      GenContFract.infEvalInt_floor_cfDigit_fract_eq hx_irr
    rw [← heval]
    exact (eulerLagrange_infEvalInt_iff_quadratic ⌊x⌋ ha).mpr hper

/-- Equivalence between `Real.IsQuadraticIrrational` and `HasEventuallyPeriodicCF`. -/
theorem eulerLagrange_hasEventuallyPeriodicCF_iff_quadratic (x : ℝ) :
    Real.IsQuadraticIrrational x ↔ HasEventuallyPeriodicCF x := by
  rw [eulerLagrange_eventuallyPeriodic_iff_quadratic, hasEventuallyPeriodicCF_iff]

/-- Explicit preperiod/period form of the bidirectional Euler--Lagrange theorem. -/
theorem eulerLagrange_eventuallyPeriodicFrom_iff_quadratic (x : ℝ) :
    Real.IsQuadraticIrrational x ↔
      Irrational x ∧
        ∃ s m : ℕ, 0 < m ∧
          GenContFract.IsEventuallyPeriodicFrom (GenContFract.cfDigit (Int.fract x)) s m := by
  rw [eulerLagrange_eventuallyPeriodic_iff_quadratic]
  constructor
  · rintro ⟨hx, s, m, hper⟩
    exact ⟨hx, s, m, hper.pos, hper⟩
  · rintro ⟨hx, s, m, _, hper⟩
    exact ⟨hx, s, m, hper⟩

/-- Even-period form of the bidirectional Euler--Lagrange theorem. -/
theorem eulerLagrange_eventuallyPeriodicFrom_even_iff_quadratic (x : ℝ) :
    Real.IsQuadraticIrrational x ↔
      Irrational x ∧
        ∃ s m : ℕ, 0 < m ∧ Even m ∧
          GenContFract.IsEventuallyPeriodicFrom (GenContFract.cfDigit (Int.fract x)) s m := by
  rw [eulerLagrange_eventuallyPeriodic_iff_quadratic]
  constructor
  · rintro ⟨hx, hper⟩
    have hq := (eulerLagrange_eventuallyPeriodic_iff_quadratic x).mpr ⟨hx, hper⟩
    exact ⟨hx, hq.exists_isEventuallyPeriodicFrom_cfDigit⟩
  · rintro ⟨hx, s, m, _, _, hper⟩
    exact ⟨hx, s, m, hper⟩

/-- Every real number with an eventually periodic infinite regular continued fraction has bounded
partial quotients. -/
theorem HasEventuallyPeriodicCF.hasBoundedPartialQuotients {x : ℝ}
    (h : HasEventuallyPeriodicCF x) : x.HasBoundedPartialQuotients := by
  have hq : Real.IsQuadraticIrrational x :=
    (eulerLagrange_hasEventuallyPeriodicCF_iff_quadratic x).mpr h
  exact TauCeti.badlyApproximable_iff_hasBoundedPartialQuotients.mp hq.badlyApproximable

end EulerLagrange

/-! ### Section 5: Rapid Partial-Quotient Growth and Transcendence -/

section RapidPartialQuotientGrowth

private theorem transcendental_rat_of_transcendental_int {x : ℝ} (h : Transcendental ℤ x) :
    Transcendental ℚ x := by
  intro halg
  exact h ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℝ).mpr halg)

/-- A real number `x` has rapid partial-quotient growth when `x` is irrational and the
logarithmic ratio `log (a_{n + 1}) / log (q_n)` has `limsup = ⊤` in `ℝ≥0∞`. -/
def HasRapidPartialQuotientGrowth (x : ℝ) : Prop :=
  Irrational x ∧
    Filter.limsup
      (fun n : ℕ ↦ ENNReal.ofReal
        (Real.log (x.partialQuotient n : ℝ) / Real.log ((x.convergent n).den : ℝ)))
      Filter.atTop = ⊤

/-- Characterization of `HasRapidPartialQuotientGrowth`. -/
@[grind =]
theorem hasRapidPartialQuotientGrowth_iff {x : ℝ} :
    HasRapidPartialQuotientGrowth x ↔
      Irrational x ∧
        Filter.limsup
          (fun n : ℕ ↦ ENNReal.ofReal
            (Real.log (x.partialQuotient n : ℝ) / Real.log ((x.convergent n).den : ℝ)))
          Filter.atTop = ⊤ :=
  Iff.rfl

/-- Extract irrationality from `HasRapidPartialQuotientGrowth`. -/
theorem HasRapidPartialQuotientGrowth.irrational {x : ℝ}
    (h : HasRapidPartialQuotientGrowth x) : Irrational x :=
  h.1

/-- Extract the `limsup = ⊤` condition from `HasRapidPartialQuotientGrowth`. -/
theorem HasRapidPartialQuotientGrowth.limsup_eq_top {x : ℝ}
    (h : HasRapidPartialQuotientGrowth x) :
    Filter.limsup
      (fun n : ℕ ↦ ENNReal.ofReal
        (Real.log (x.partialQuotient n : ℝ) / Real.log ((x.convergent n).den : ℝ)))
      Filter.atTop = ⊤ :=
  h.2

private lemma partDens_getD_one_eq_partialQuotient {ξ : ℝ} (hξ : Irrational ξ) (k : ℕ) :
    ((GenContFract.of ξ).partDens.get? k).getD 1 = (ξ.partialQuotient k : ℝ) := by
  have ht : ¬(GenContFract.of ξ).TerminatedAt k := hξ.not_of_terminatedAt k
  have hne : (GenContFract.of ξ).partDens.get? k ≠ none :=
    mt GenContFract.terminatedAt_iff_partDen_none.mpr ht
  obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.mp hne
  have hcast := Real.cast_partialQuotient_of_not_terminatedAt ht
  rw [hb, Option.getD_some] at hcast ⊢
  exact hcast.symm

private lemma irrationalityExponent_eq_two_add_limsup_partialQuotient {ξ : ℝ}
    (hξ : Irrational ξ) :
    TauCeti.irrationalityExponent ξ = 2 + Filter.limsup (fun k : ℕ ↦ ENNReal.ofReal
      (Real.log (ξ.partialQuotient k : ℝ) / Real.log ((ξ.convergent k).den : ℝ)))
      Filter.atTop := by
  rw [hξ.irrationalityExponent_eq_two_add_limsup]
  simp_rw [partDens_getD_one_eq_partialQuotient hξ]

/-- If `x` is irrational and `limsup (log a_{n + 1} / log q_n) = ⊤`, then `x` has infinite
irrationality exponent. -/
theorem unboundedRapidPartialQuotients_irrationalityExponent_eq_top {x : ℝ}
    (hx : Irrational x)
    (hlim : Filter.limsup
      (fun n : ℕ ↦ ENNReal.ofReal
        (Real.log (x.partialQuotient n : ℝ) / Real.log ((x.convergent n).den : ℝ)))
      Filter.atTop = ⊤) :
    TauCeti.irrationalityExponent x = ⊤ := by
  rw [irrationalityExponent_eq_two_add_limsup_partialQuotient hx, hlim, add_top]

/-- If `x` is irrational and `limsup (log a_{n + 1} / log q_n) = ⊤`, then `x` is a Liouville
number. -/
theorem unboundedRapidPartialQuotients_liouville {x : ℝ} (hx : Irrational x)
    (hlim : Filter.limsup
      (fun n : ℕ ↦ ENNReal.ofReal
        (Real.log (x.partialQuotient n : ℝ) / Real.log ((x.convergent n).den : ℝ)))
      Filter.atTop = ⊤) :
    Liouville x :=
  (TauCeti.irrationalityExponent_eq_top_iff x).mp
    (unboundedRapidPartialQuotients_irrationalityExponent_eq_top hx hlim)

/-- Rapid partial-quotient growth transcendence criterion (`limsup = ⊤` form):
if `x : ℝ` is irrational and `limsup (log a_{n + 1} / log q_n) = ⊤`, then `x` is transcendental
over `ℚ`. -/
theorem unboundedRapidPartialQuotients_transcendental {x : ℝ} (hx : Irrational x)
    (hlim : Filter.limsup
      (fun n : ℕ ↦ ENNReal.ofReal
        (Real.log (x.partialQuotient n : ℝ) / Real.log ((x.convergent n).den : ℝ)))
      Filter.atTop = ⊤) :
    Transcendental ℚ x :=
  transcendental_rat_of_transcendental_int
    (unboundedRapidPartialQuotients_liouville hx hlim).transcendental

/-- Elementary super-polynomial partial-quotient growth criterion for `Liouville x`:
if `x` is irrational and for every `M : ℕ` there exists a convergent index `n` with
`2 ≤ q_n` and `q_n ^ M < a_{n + 1}`, then `Liouville x`. -/
theorem unboundedRapidPartialQuotients_elem_liouville {x : ℝ} (hx : Irrational x)
    (hgrow : ∀ M : ℕ, ∃ n : ℕ,
      2 ≤ (x.convergent n).den ∧ (x.convergent n).den ^ M < x.partialQuotient n) :
    Liouville x := by
  intro M
  obtain ⟨n, hq2, hpow⟩ := hgrow M
  have hcast : ((x.convergent n).num : ℝ) / ((x.convergent n).den : ℤ) =
      (x.convergent n : ℝ) := by
    rw [Rat.cast_def]; norm_cast
  refine ⟨(x.convergent n).num, ((x.convergent n).den : ℤ), by exact_mod_cast hq2, ?_, ?_⟩
  · rw [hcast]
    exact hx.ne_rat (x.convergent n)
  · rw [hcast]
    have hlt := (continuedFraction_partialQuotient_sandwich hx n).2
    have hq1 : (1 : ℝ) ≤ ((x.convergent n).den : ℝ) := by
      exact_mod_cast le_trans (by decide : 1 ≤ 2) hq2
    have hpowR : ((x.convergent n).den : ℝ) ^ M < (x.partialQuotient n : ℝ) := by
      exact_mod_cast hpow
    have hqsq : (1 : ℝ) ≤ ((x.convergent n).den : ℝ) ^ 2 := by nlinarith
    have hden_le : (((x.convergent n).den : ℤ) : ℝ) ^ M ≤
        (x.partialQuotient n : ℝ) * ((x.convergent n).den : ℝ) ^ 2 := by
      calc
        (((x.convergent n).den : ℤ) : ℝ) ^ M
            = ((x.convergent n).den : ℝ) ^ M := by norm_cast
        _ ≤ (x.partialQuotient n : ℝ) := hpowR.le
        _ = (x.partialQuotient n : ℝ) * 1 := (mul_one _).symm
        _ ≤ (x.partialQuotient n : ℝ) * ((x.convergent n).den : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_left hqsq (by positivity)
    have hpos_rhs : (0 : ℝ) < (((x.convergent n).den : ℤ) : ℝ) ^ M := by
      have hqpos : (0 : ℝ) < (((x.convergent n).den : ℤ) : ℝ) := by
        exact_mod_cast lt_of_lt_of_le (by decide : 0 < 2) hq2
      exact pow_pos hqpos M
    exact lt_of_lt_of_le hlt (one_div_le_one_div_of_le hpos_rhs hden_le)

/-- Elementary super-polynomial partial-quotient growth transcendence criterion:
if `x` is irrational and for every `M : ℕ` there exists `n` with `2 ≤ q_n` and
`q_n ^ M < a_{n + 1}`, then `Transcendental ℚ x`. -/
theorem unboundedRapidPartialQuotients_elem_transcendental {x : ℝ} (hx : Irrational x)
    (hgrow : ∀ M : ℕ, ∃ n : ℕ,
      2 ≤ (x.convergent n).den ∧ (x.convergent n).den ^ M < x.partialQuotient n) :
    Transcendental ℚ x :=
  transcendental_rat_of_transcendental_int
    (unboundedRapidPartialQuotients_elem_liouville hx hgrow).transcendental

/-- Frequent super-polynomial partial-quotient growth transcendence criterion:
if `x` is irrational and `∀ M : ℕ, ∃ᶠ n in atTop, q_n ^ M < a_{n + 1}`, then
`Transcendental ℚ x`. -/
theorem unboundedRapidPartialQuotients_frequently_transcendental {x : ℝ} (hx : Irrational x)
    (hgrow : ∀ M : ℕ,
      ∃ᶠ n : ℕ in Filter.atTop, (x.convergent n).den ^ M < x.partialQuotient n) :
    Transcendental ℚ x := by
  apply unboundedRapidPartialQuotients_elem_transcendental hx
  intro M
  have hev : ∀ᶠ n : ℕ in Filter.atTop, 2 ≤ (x.convergent n).den :=
    (Real.tendsto_den_convergent hx).eventually_ge_atTop 2
  obtain ⟨n, hn⟩ := (hev.and_frequently (hgrow M)).exists
  exact ⟨n, hn⟩

/-- Equivalence between `HasRapidPartialQuotientGrowth x` and
`TauCeti.irrationalityExponent x = ⊤`. -/
theorem hasRapidPartialQuotientGrowth_iff_irrationalityExponent_eq_top {x : ℝ} :
    HasRapidPartialQuotientGrowth x ↔ TauCeti.irrationalityExponent x = ⊤ := by
  constructor
  · intro h
    exact unboundedRapidPartialQuotients_irrationalityExponent_eq_top h.1 h.2
  · intro htop
    have hx : Irrational x :=
      TauCeti.irrational_of_one_lt_irrationalityExponent (by rw [htop]; exact ENNReal.one_lt_top)
    have hsum := irrationalityExponent_eq_two_add_limsup_partialQuotient hx
    rw [htop] at hsum
    have hlim :
        Filter.limsup
          (fun n : ℕ ↦ ENNReal.ofReal
            (Real.log (x.partialQuotient n : ℝ) / Real.log ((x.convergent n).den : ℝ)))
          Filter.atTop = ⊤ := by
      by_contra hne
      have hlt :
          (2 : ℝ≥0∞) +
            Filter.limsup
              (fun n : ℕ ↦ ENNReal.ofReal
                (Real.log (x.partialQuotient n : ℝ) / Real.log ((x.convergent n).den : ℝ)))
              Filter.atTop < ⊤ :=
        ENNReal.add_lt_top.mpr ⟨by simp, lt_top_iff_ne_top.mpr hne⟩
      rw [← hsum] at hlt
      exact (lt_irrefl ⊤) hlt
    exact ⟨hx, hlim⟩

/-- Equivalence between `HasRapidPartialQuotientGrowth x` and `Liouville x`. -/
theorem hasRapidPartialQuotientGrowth_iff_liouville {x : ℝ} :
    HasRapidPartialQuotientGrowth x ↔ Liouville x := by
  rw [hasRapidPartialQuotientGrowth_iff_irrationalityExponent_eq_top,
    TauCeti.irrationalityExponent_eq_top_iff]

/-- Equivalence between `HasRapidPartialQuotientGrowth x` and frequent super-polynomial growth
`∀ M : ℕ, ∃ᶠ n in atTop, q_n ^ M < a_{n + 1}` for irrational `x`. -/
theorem hasRapidPartialQuotientGrowth_iff_forall_frequently_den_pow_lt {x : ℝ} :
    HasRapidPartialQuotientGrowth x ↔
      Irrational x ∧
        ∀ M : ℕ, ∃ᶠ n : ℕ in Filter.atTop, (x.convergent n).den ^ M < x.partialQuotient n := by
  constructor
  · intro h
    refine ⟨h.irrational, fun M ↦ ?_⟩
    have hfreq : ∃ᶠ n : ℕ in Filter.atTop,
        ENNReal.ofReal ((M : ℝ) + 1) < ENNReal.ofReal
          (Real.log (x.partialQuotient n : ℝ) / Real.log ((x.convergent n).den : ℝ)) := by
      refine Filter.frequently_lt_of_lt_limsup (by isBoundedDefault) ?_
      rw [h.2]; exact ENNReal.ofReal_lt_top
    have hev : ∀ᶠ n : ℕ in Filter.atTop, 2 ≤ (x.convergent n).den :=
      (Real.tendsto_den_convergent h.irrational).eventually_ge_atTop 2
    refine (hev.and_frequently hfreq).mono fun n ⟨hq2, hlt⟩ ↦ ?_
    have hgt : (M : ℝ) + 1 < Real.log (x.partialQuotient n : ℝ) /
        Real.log ((x.convergent n).den : ℝ) := by
      by_contra hle; push Not at hle
      exact not_le_of_gt hlt (ENNReal.ofReal_le_ofReal hle)
    have hqR : (2 : ℝ) ≤ ((x.convergent n).den : ℝ) := by exact_mod_cast hq2
    have hlogq : 0 < Real.log ((x.convergent n).den : ℝ) := Real.log_pos (by linarith)
    have ha_pos : (0 : ℝ) < (x.partialQuotient n : ℝ) := by
      exact_mod_cast (h.irrational.one_le_partialQuotient n)
    have hlog_lt : Real.log (((x.convergent n).den : ℝ) ^ M) <
        Real.log (x.partialQuotient n : ℝ) := by
      rw [Real.log_pow]
      have hmul := (lt_div_iff₀ hlogq).mp hgt
      nlinarith
    have hltR : (((x.convergent n).den : ℝ) ^ M) < (x.partialQuotient n : ℝ) :=
      (Real.log_lt_log_iff (by positivity) ha_pos).mp hlog_lt
    exact_mod_cast hltR
  · rintro ⟨hx, hgrow⟩
    rw [hasRapidPartialQuotientGrowth_iff_liouville]
    apply unboundedRapidPartialQuotients_elem_liouville hx
    intro M
    have hev : ∀ᶠ n : ℕ in Filter.atTop, 2 ≤ (x.convergent n).den :=
      (Real.tendsto_den_convergent hx).eventually_ge_atTop 2
    exact (hev.and_frequently (hgrow M)).exists

/-- Equivalence between `HasRapidPartialQuotientGrowth x` and the elementary existential growth
condition `∀ M : ℕ, ∃ n, 2 ≤ q_n ∧ q_n ^ M < a_{n + 1}` for irrational `x`. -/
theorem hasRapidPartialQuotientGrowth_iff_forall_exists_den_pow_lt {x : ℝ} :
    HasRapidPartialQuotientGrowth x ↔
      Irrational x ∧
        ∀ M : ℕ, ∃ n : ℕ,
          2 ≤ (x.convergent n).den ∧ (x.convergent n).den ^ M < x.partialQuotient n := by
  constructor
  · intro h
    have ⟨hx, hfreq⟩ := hasRapidPartialQuotientGrowth_iff_forall_frequently_den_pow_lt.mp h
    refine ⟨hx, fun M ↦ ?_⟩
    have hev : ∀ᶠ n : ℕ in Filter.atTop, 2 ≤ (x.convergent n).den :=
      (Real.tendsto_den_convergent hx).eventually_ge_atTop 2
    exact (hev.and_frequently (hfreq M)).exists
  · rintro ⟨hx, hex⟩
    exact hasRapidPartialQuotientGrowth_iff_liouville.mpr
      (unboundedRapidPartialQuotients_elem_liouville hx hex)

/-- Every real number with rapid partial-quotient growth has `irrationalityExponent = ⊤`. -/
theorem HasRapidPartialQuotientGrowth.irrationalityExponent_eq_top {x : ℝ}
    (h : HasRapidPartialQuotientGrowth x) : TauCeti.irrationalityExponent x = ⊤ :=
  hasRapidPartialQuotientGrowth_iff_irrationalityExponent_eq_top.mp h

/-- Every real number with rapid partial-quotient growth is a Liouville number. -/
theorem HasRapidPartialQuotientGrowth.liouville {x : ℝ}
    (h : HasRapidPartialQuotientGrowth x) : Liouville x :=
  hasRapidPartialQuotientGrowth_iff_liouville.mp h

/-- Every real number with rapid partial-quotient growth is transcendental over `ℤ`. -/
theorem HasRapidPartialQuotientGrowth.transcendental_int {x : ℝ}
    (h : HasRapidPartialQuotientGrowth x) : Transcendental ℤ x :=
  h.liouville.transcendental

/-- Every real number with rapid partial-quotient growth is transcendental over `ℚ`. -/
theorem HasRapidPartialQuotientGrowth.transcendental {x : ℝ}
    (h : HasRapidPartialQuotientGrowth x) : Transcendental ℚ x :=
  transcendental_rat_of_transcendental_int h.transcendental_int

/-- Rational-shift invariance of `HasRapidPartialQuotientGrowth`. -/
@[grind =]
theorem hasRapidPartialQuotientGrowth_add_ratCast_iff {x : ℝ} (q : ℚ) :
    HasRapidPartialQuotientGrowth (x + q) ↔ HasRapidPartialQuotientGrowth x := by
  simp only [hasRapidPartialQuotientGrowth_iff_irrationalityExponent_eq_top,
    TauCeti.irrationalityExponent_add_ratCast]

/-- Negation invariance of `HasRapidPartialQuotientGrowth`. -/
@[grind =]
theorem hasRapidPartialQuotientGrowth_neg_iff {x : ℝ} :
    HasRapidPartialQuotientGrowth (-x) ↔ HasRapidPartialQuotientGrowth x := by
  simp only [hasRapidPartialQuotientGrowth_iff_irrationalityExponent_eq_top,
    TauCeti.irrationalityExponent_neg]

/-- Reciprocal invariance of `HasRapidPartialQuotientGrowth`. -/
@[grind =]
theorem hasRapidPartialQuotientGrowth_inv_iff {x : ℝ} :
    HasRapidPartialQuotientGrowth x⁻¹ ↔ HasRapidPartialQuotientGrowth x := by
  simp only [hasRapidPartialQuotientGrowth_iff_irrationalityExponent_eq_top,
    TauCeti.irrationalityExponent_inv]

/-- `PGL₂(ℚ)` Möbius invariance of `HasRapidPartialQuotientGrowth`. -/
theorem hasRapidPartialQuotientGrowth_mobius_iff {x : ℝ} {a b c d : ℚ}
    (h : a * d - b * c ≠ 0) :
    HasRapidPartialQuotientGrowth ((a * x + b) / (c * x + d)) ↔
      HasRapidPartialQuotientGrowth x := by
  simp only [hasRapidPartialQuotientGrowth_iff_irrationalityExponent_eq_top,
    TauCeti.irrationalityExponent_mul_add_div_mul_add x h]

/-- Every real number with bounded partial quotients has vanishing partial-quotient logarithmic
growth limit superior: `limsup (log a_{n + 1} / log q_n) = 0`. -/
theorem hasBoundedPartialQuotients_limsup_log_partialQuotient_eq_zero {x : ℝ}
    (hx : x.HasBoundedPartialQuotients) :
    Filter.limsup
      (fun n : ℕ ↦ ENNReal.ofReal
        (Real.log (x.partialQuotient n : ℝ) / Real.log ((x.convergent n).den : ℝ)))
      Filter.atTop = 0 := by
  have hle2 : TauCeti.irrationalityExponent x ≤ 2 := by
    by_contra hgt
    push Not at hgt
    have h0 := TauCeti.markovConstant_eq_zero_of_two_lt_irrationalityExponent hgt
    exact hx.markovConstant_pos.ne' h0
  have hsum := irrationalityExponent_eq_two_add_limsup_partialQuotient hx.irrational
  rw [hsum] at hle2
  by_contra hne0
  have hpos : (0 : ℝ≥0∞) <
      Filter.limsup
        (fun n : ℕ ↦ ENNReal.ofReal
          (Real.log (x.partialQuotient n : ℝ) / Real.log ((x.convergent n).den : ℝ)))
        Filter.atTop :=
    pos_iff_ne_zero.mpr hne0
  have hlt : (2 : ℝ≥0∞) <
      2 + Filter.limsup
        (fun n : ℕ ↦ ENNReal.ofReal
          (Real.log (x.partialQuotient n : ℝ) / Real.log ((x.convergent n).den : ℝ)))
        Filter.atTop := by
    simpa only [add_zero] using ENNReal.add_lt_add_left (by simp : (2 : ℝ≥0∞) ≠ ⊤) hpos
  exact not_lt_of_ge hle2 hlt

/-- Bounded partial quotients exclude rapid partial-quotient growth. -/
theorem not_hasRapidPartialQuotientGrowth_of_hasBoundedPartialQuotients {x : ℝ}
    (hx : x.HasBoundedPartialQuotients) : ¬ HasRapidPartialQuotientGrowth x := by
  intro hrap
  have h0 := hasBoundedPartialQuotients_limsup_log_partialQuotient_eq_zero hx
  have htop := hrap.limsup_eq_top
  rw [h0] at htop
  exact ENNReal.zero_ne_top htop

/-- Every quadratic irrational fails to have rapid partial-quotient growth. -/
theorem not_hasRapidPartialQuotientGrowth_of_isQuadraticIrrational {x : ℝ}
    (hx : Real.IsQuadraticIrrational x) : ¬ HasRapidPartialQuotientGrowth x :=
  not_hasRapidPartialQuotientGrowth_of_hasBoundedPartialQuotients
    (TauCeti.badlyApproximable_iff_hasBoundedPartialQuotients.mp hx.badlyApproximable)

/-- Every real number with rapid partial-quotient growth has unbounded partial quotients and is
not a quadratic irrational. -/
theorem HasRapidPartialQuotientGrowth.not_isQuadraticIrrational {x : ℝ}
    (h : HasRapidPartialQuotientGrowth x) : ¬ Real.IsQuadraticIrrational x :=
  fun hq ↦ not_hasRapidPartialQuotientGrowth_of_isQuadraticIrrational hq h

/-- Every real number with rapid partial-quotient growth fails to have an eventually periodic
infinite regular continued fraction. -/
theorem HasRapidPartialQuotientGrowth.not_hasEventuallyPeriodicCF {x : ℝ}
    (h : HasRapidPartialQuotientGrowth x) : ¬ HasEventuallyPeriodicCF x :=
  fun hper ↦ h.not_isQuadraticIrrational
    ((eulerLagrange_hasEventuallyPeriodicCF_iff_quadratic x).mpr hper)

end RapidPartialQuotientGrowth

/-! ### Section 6: Concrete Positive and Negative / Sharpness Witnesses -/

section Witnesses

private theorem gaussMap_zero_eq : GenContFract.gaussMap (0 : ℝ) = 0 := by
  rw [GenContFract.gaussMap_def]
  simp

private theorem cfDigit_two_thirds_eq_zero_of_three_le {n : ℕ} (hn : 3 ≤ n) :
    GenContFract.cfDigit (2 / 3 : ℝ) n = 0 := by
  have hmem : (2 / 3 : ℝ) ∈ Set.Ico (0 : ℝ) 1 := by norm_num
  have h3 : GenContFract.cfDigit (2 / 3 : ℝ) 3 = 0 := GenContFract.cfDigit_witness.2.2.2
  have hg2 : GenContFract.gaussMap^[2] (2 / 3 : ℝ) = 0 := by
    have hnonneg : 0 ≤ GenContFract.gaussMap^[2] (2 / 3 : ℝ) :=
      (GenContFract.iterate_gaussMap_mem_Ico hmem 2).1
    have hnotpos : ¬ 0 < GenContFract.gaussMap^[2] (2 / 3 : ℝ) := by
      intro hpos
      have hge1 : 1 ≤ GenContFract.cfDigit (2 / 3 : ℝ) 3 :=
        (GenContFract.one_le_cfDigit_succ_iff hmem 2).mpr hpos
      omega
    linarith
  have hg_zero : ∀ k : ℕ, GenContFract.gaussMap^[2 + k] (2 / 3 : ℝ) = 0 := by
    intro k
    induction k with
    | zero => simpa using hg2
    | succ k ih =>
      rw [show 2 + (k + 1) = (2 + k) + 1 by omega, Function.iterate_succ_apply', ih,
        gaussMap_zero_eq]
  obtain ⟨m, rfl⟩ : ∃ m, n = (2 + m) + 1 := ⟨n - 3, by omega⟩
  by_contra hne
  have hge1 : 1 ≤ GenContFract.cfDigit (2 / 3 : ℝ) ((2 + m) + 1) := Nat.pos_of_ne_zero hne
  have hpos : 0 < GenContFract.gaussMap^[2 + m] (2 / 3 : ℝ) :=
    (GenContFract.one_le_cfDigit_succ_iff hmem (2 + m)).mp hge1
  rw [hg_zero m] at hpos
  exact lt_irrefl 0 hpos

private theorem goldenRatio_quadratic_not_rapidQuotient_witness :
    Real.IsQuadraticIrrational Real.goldenRatio ∧
      HasEventuallyPeriodicCF Real.goldenRatio ∧
      Real.goldenRatio.HasBoundedPartialQuotients ∧
      ¬ HasRapidPartialQuotientGrowth Real.goldenRatio ∧
      Filter.limsup
        (fun n : ℕ ↦ ENNReal.ofReal
          (Real.log (Real.goldenRatio.partialQuotient n : ℝ) /
            Real.log ((Real.goldenRatio.convergent n).den : ℝ)))
        Filter.atTop = 0 ∧
      ¬ Transcendental ℚ Real.goldenRatio ∧
      ∀ c : ℝ, c < 1 / Real.sqrt 5 →
        {r : ℚ | |Real.goldenRatio - (r : ℝ)| < c / (r.den : ℝ) ^ 2}.Finite := by
  have hirr_phi : Irrational Real.goldenRatio :=
    Real.hasBoundedPartialQuotients_goldenRatio.irrational
  have hquad : Real.IsQuadraticIrrational Real.goldenRatio := by
    refine Real.isQuadraticIrrational_iff.mpr ⟨hirr_phi, 1, -1, -1, by norm_num, ?_⟩
    have hsq := Real.goldenRatio_sq
    push_cast
    linarith
  have hper : HasEventuallyPeriodicCF Real.goldenRatio :=
    (eulerLagrange_hasEventuallyPeriodicCF_iff_quadratic Real.goldenRatio).mp hquad
  have hbd : Real.goldenRatio.HasBoundedPartialQuotients :=
    Real.hasBoundedPartialQuotients_goldenRatio
  have hnot_rap : ¬ HasRapidPartialQuotientGrowth Real.goldenRatio :=
    not_hasRapidPartialQuotientGrowth_of_hasBoundedPartialQuotients hbd
  have hlim0 := hasBoundedPartialQuotients_limsup_log_partialQuotient_eq_zero hbd
  have hnot_trans : ¬ Transcendental ℚ Real.goldenRatio := by
    intro htr
    apply htr
    refine ⟨Polynomial.X ^ 2 - Polynomial.X - 1, ?_, ?_⟩
    · intro h0
      have h2 : (Polynomial.X ^ 2 - Polynomial.X - 1 : Polynomial ℚ).coeff 2 = 1 := by
        simp [Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_one]
      rw [h0] at h2
      norm_num at h2
    · simp only [map_sub, map_pow, Polynomial.aeval_X, map_one, Real.goldenRatio_sq]
      ring
  exact ⟨hquad, hper, hbd, hnot_rap, hlim0, hnot_trans, fun c hc ↦ hurwitz_goldenRatio_sharpness hc⟩

private theorem eulerLagrange_rat_eventuallyPeriodic_zero_witness :
    GenContFract.IsEventuallyPeriodic (GenContFract.cfDigit (Int.fract (2 / 3 : ℝ))) ∧
      ¬ Real.IsQuadraticIrrational (2 / 3 : ℝ) ∧
      ¬ HasEventuallyPeriodicCF (2 / 3 : ℝ) := by
  have hfr : Int.fract (2 / 3 : ℝ) = 2 / 3 := Int.fract_eq_self.mpr (by norm_num)
  have hper : GenContFract.IsEventuallyPeriodic (GenContFract.cfDigit (Int.fract (2 / 3 : ℝ))) := by
    rw [hfr]
    refine ⟨2, 1, by omega, fun n hn ↦ ?_⟩
    rw [cfDigit_two_thirds_eq_zero_of_three_le (by omega),
      cfDigit_two_thirds_eq_zero_of_three_le (by omega)]
  have hnot_irr : ¬ Irrational (2 / 3 : ℝ) := by
    intro hirr
    exact hirr.ne_rat (2 / 3 : ℚ) (by norm_num)
  refine ⟨hper, fun hq ↦ hnot_irr hq.irrational, fun hep ↦ hnot_irr hep.irrational⟩

private theorem sqrtTwo_eulerLagrange_and_sandwich_witness :
    Real.IsQuadraticIrrational (Real.sqrt 2) ∧
      HasEventuallyPeriodicCF (Real.sqrt 2) ∧
      ¬ HasRapidPartialQuotientGrowth (Real.sqrt 2) ∧
      (|Real.sqrt 2 - ((3 / 2 : ℚ) : ℝ)| < 1 / (2 * ((3 / 2 : ℚ).den : ℝ) ^ 2) ∧
        ∃ n : ℕ, (Real.sqrt 2).convergent n = 3 / 2) ∧
      ((Real.sqrt 2).convergent 1).num * (((Real.sqrt 2).convergent 0).den : ℤ) -
        ((Real.sqrt 2).convergent 0).num * (((Real.sqrt 2).convergent 1).den : ℤ) = 1 := by
  have hquad : Real.IsQuadraticIrrational (Real.sqrt 2) := Real.isQuadraticIrrational_sqrt_two
  have hper : HasEventuallyPeriodicCF (Real.sqrt 2) :=
    (eulerLagrange_hasEventuallyPeriodicCF_iff_quadratic (Real.sqrt 2)).mp hquad
  have hnot_rap : ¬ HasRapidPartialQuotientGrowth (Real.sqrt 2) :=
    not_hasRapidPartialQuotientGrowth_of_isQuadraticIrrational hquad
  have hleg_lt : |Real.sqrt 2 - ((3 / 2 : ℚ) : ℝ)| < 1 / (2 * ((3 / 2 : ℚ).den : ℝ) ^ 2) := by
    have hden : ((3 / 2 : ℚ).den : ℝ) = 2 := by norm_num
    have hcast : ((3 / 2 : ℚ) : ℝ) = 3 / 2 := by norm_num
    rw [hden, hcast, abs_lt]
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hpos : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
    constructor <;> nlinarith
  have hleg_conv : ∃ n : ℕ, (Real.sqrt 2).convergent n = 3 / 2 := by
    obtain ⟨n, hn⟩ := Real.exists_rat_eq_convergent hleg_lt
    exact ⟨n, hn.symm⟩
  have hdet := continuedFraction_determinant_identity_irrational hquad.irrational (n := 1) le_rfl
  exact ⟨hquad, hper, hnot_rap, ⟨hleg_lt, hleg_conv⟩, by simpa using hdet⟩

private theorem liouvilleNumber_rapidQuotient_transcendental_witness :
    HasRapidPartialQuotientGrowth (liouvilleNumber 2) ∧
      Transcendental ℚ (liouvilleNumber 2) ∧
      ¬ Real.IsQuadraticIrrational (liouvilleNumber 2) ∧
      ¬ HasEventuallyPeriodicCF (liouvilleNumber 2) ∧
      ∀ M : ℕ, ∃ᶠ n : ℕ in Filter.atTop,
        ((liouvilleNumber 2).convergent n).den ^ M < (liouvilleNumber 2).partialQuotient n := by
  have hliouv : Liouville (liouvilleNumber 2) := liouville_liouvilleNumber (by norm_num)
  have hrap : HasRapidPartialQuotientGrowth (liouvilleNumber 2) :=
    hasRapidPartialQuotientGrowth_iff_liouville.mpr hliouv
  have hfreq :=
    (hasRapidPartialQuotientGrowth_iff_forall_frequently_den_pow_lt.mp hrap).2
  exact ⟨hrap, hrap.transcendental, hrap.not_isQuadraticIrrational,
    hrap.not_hasEventuallyPeriodicCF, hfreq⟩

end Witnesses

end PaperLib.NumberTheory.ContinuedFractions
