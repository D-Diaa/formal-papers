/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Data.Int.Lucas
public import Mathlib.Algebra.Ring.NegOnePow
public import Mathlib.NumberTheory.Real.GoldenRatio

/-!
# Binet, Reflection, Vajda, and Hoggatt Identities for Bilateral Lucas Numbers

This module complements `PaperLib.Data.Int.Lucas` with division-ring sign-power reflection
identities for `Int.fib` and `Int.lucas`, the bilateral Binet formula for `Int.lucas`, Vajda's
four signed addition–subtraction identities and three quadratic product-to-sum linearization
formulas over `ℤ`, and Hoggatt's four mixed Fibonacci–Lucas golden-ratio power-shift identities
over `ℝ`. All results are proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main results

* `Int.coe_negOnePow_zpow`: evaluation of `((n.negOnePow : ℤ) : R)` as `(-1 : R) ^ n` over any
  division ring `R`.
* `Int.fib_neg_eq_neg_negOnePow_mul`, `Int.lucas_neg_eq_negOnePow_mul`, `Int.coe_fib_neg_zpow`,
  `Int.coe_lucas_neg_zpow`: signed reflection identities for `Int.fib` and `Int.lucas` over `ℤ`
  and over any division ring `R`.
* `Int.fib_add_add_negOnePow_mul_fib_sub`, `Int.fib_add_sub_negOnePow_mul_fib_sub`,
  `Int.lucas_add_add_negOnePow_mul_lucas_sub`, `Int.lucas_add_sub_negOnePow_mul_lucas_sub`:
  Vajda's four signed addition–subtraction identities over `ℤ`.
* `Int.five_mul_fib_add_mul_fib_add`, `Int.lucas_add_mul_fib_add`,
  `Int.lucas_add_mul_lucas_add`: Vajda's three quadratic product-to-sum linearization formulas.
* `Real.coe_intLucas_eq'`: bilateral Binet formula `(Int.lucas n : ℝ) = φ ^ n + ψ ^ n`.
* `Real.intLucas_add_sub_mul_goldenRatio_zpow`, `Real.intLucas_add_sub_mul_goldenConj_zpow`,
  `Real.intFib_add_sub_mul_goldenRatio_zpow`, `Real.intFib_add_sub_mul_goldenConj_zpow`:
  Hoggatt's four mixed golden-ratio shift identities over `ℝ`.

## References

* É. Lucas, *Théorie des fonctions numériques simplement périodiques* (1878), Amer. J. Math. 1,
  184–240, 289–321.
* S. Vajda, *Fibonacci & Lucas Numbers, and the Golden Section: Theory and Applications* (1989),
  Ellis Horwood, Chichester.
* R. L. Graham, D. E. Knuth, and O. Patashnik, *Concrete Mathematics: A Foundation for Computer
  Science* (1994), 2nd ed., Addison-Wesley, Chapter 6, ISBN 978-0-201-55802-9.
* [G. H. Hardy, E. M. Wright, D. R. Heath-Brown, and J. H. Silverman, *An Introduction to the
  Theory of Numbers*][hardy2008introduction] (2008), 6th ed., Oxford University Press,
  ISBN 978-0-19-921986-5.

## Tags

Lucas numbers, Fibonacci numbers, Binet formula, golden ratio, Vajda identities, Hoggatt identities
-/

public section

namespace Int

/-! ### Division-ring sign powers and bilateral reflection identities -/

/-- Over any division ring `R`, casting `(n.negOnePow : ℤ)` to `R` equals `(-1 : R) ^ n` for every
integer `n : ℤ`. -/
theorem coe_negOnePow_zpow {R : Type*} [DivisionRing R] (n : ℤ) :
    ((n.negOnePow : ℤ) : R) = (-1 : R) ^ n := by
  have hne : (-1 : R) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  have hsq : (-1 : R) ^ (2 : ℤ) = 1 := by
    rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast, neg_one_sq]
  rcases Int.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rw [Int.negOnePow_even _ ⟨k, rfl⟩, Units.val_one, Int.cast_one, ← two_mul, zpow_mul, hsq,
      one_zpow]
  · rw [Int.negOnePow_odd _ ⟨k, rfl⟩, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one,
      zpow_add₀ hne, zpow_mul, hsq, one_zpow, one_mul, zpow_one]

/-- Reflection symmetry for `Int.fib` expressed with `Int.negOnePow`:
`fib (-n) = -(n.negOnePow : ℤ) * fib n` for all `n : ℤ`. -/
theorem fib_neg_eq_neg_negOnePow_mul (n : ℤ) :
    fib (-n) = -(n.negOnePow : ℤ) * fib n := by
  rcases Int.even_or_odd n with hn | hn
  · rw [fib_neg, ite_eq_left hn, negOnePow_even _ hn, Units.val_one, neg_mul, one_mul]
  · have hnot : ¬ Even n := Int.not_even_iff_odd.mpr hn
    rw [fib_neg, ite_eq_right hnot, negOnePow_odd _ hn, Units.val_neg, Units.val_one, neg_neg,
      one_mul]

/-- Reflection symmetry for `Int.lucas` expressed with `Int.negOnePow`:
`lucas (-n) = (n.negOnePow : ℤ) * lucas n` for all `n : ℤ`. -/
theorem lucas_neg_eq_negOnePow_mul (n : ℤ) :
    lucas (-n) = (n.negOnePow : ℤ) * lucas n := by
  rcases Int.even_or_odd n with hn | hn
  · rw [lucas_neg_of_even hn, negOnePow_even _ hn, Units.val_one, one_mul]
  · rw [lucas_neg_of_odd hn, negOnePow_odd _ hn, Units.val_neg, Units.val_one, neg_one_mul]

/-- Over any division ring `R`, `(Int.fib (-n) : R) = (-1 : R) ^ (n - 1) * (Int.fib n : R)`
for every integer `n : ℤ`. -/
theorem coe_fib_neg_zpow {R : Type*} [DivisionRing R] (n : ℤ) :
    (fib (-n) : R) = (-1 : R) ^ (n - 1) * (fib n : R) := by
  have hne : (-1 : R) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  rw [fib_neg_eq_neg_negOnePow_mul, Int.cast_mul, Int.cast_neg, coe_negOnePow_zpow,
    zpow_sub₀ hne, zpow_one, div_neg, div_one, neg_mul]

/-- Over any division ring `R`, `(Int.lucas (-n) : R) = (-1 : R) ^ n * (Int.lucas n : R)`
for every integer `n : ℤ`. -/
theorem coe_lucas_neg_zpow {R : Type*} [DivisionRing R] (n : ℤ) :
    (lucas (-n) : R) = (-1 : R) ^ n * (lucas n : R) := by
  rw [lucas_neg_eq_negOnePow_mul, Int.cast_mul, coe_negOnePow_zpow]

/-! ### Vajda's signed addition–subtraction and quadratic product-to-sum identities -/

private lemma negOnePow_eq_neg_one_pow_natAbs (n : ℤ) :
    (n.negOnePow : ℤ) = (-1 : ℤ) ^ n.natAbs := by
  simpa only [Int.cast_id] using coe_negOnePow ℤ n

/-- Vajda addition identity for Fibonacci numbers:
`fib (r + s) + (s.negOnePow : ℤ) * fib (r - s) = lucas s * fib r` for all `r s : ℤ`. -/
theorem fib_add_add_negOnePow_mul_fib_sub (r s : ℤ) :
    fib (r + s) + (s.negOnePow : ℤ) * fib (r - s) = lucas s * fib r := by
  have hadd := two_mul_fib_add r s
  have hsub := two_mul_fib_sub r s
  rw [← negOnePow_eq_neg_one_pow_natAbs s] at hsub
  linarith

/-- Vajda subtraction identity for Fibonacci numbers:
`fib (r + s) - (s.negOnePow : ℤ) * fib (r - s) = fib s * lucas r` for all `r s : ℤ`. -/
theorem fib_add_sub_negOnePow_mul_fib_sub (r s : ℤ) :
    fib (r + s) - (s.negOnePow : ℤ) * fib (r - s) = fib s * lucas r := by
  have hadd := two_mul_fib_add r s
  have hsub := two_mul_fib_sub r s
  rw [← negOnePow_eq_neg_one_pow_natAbs s] at hsub
  linarith

/-- Vajda addition identity for Lucas numbers:
`lucas (r + s) + (s.negOnePow : ℤ) * lucas (r - s) = lucas s * lucas r` for all `r s : ℤ`. -/
theorem lucas_add_add_negOnePow_mul_lucas_sub (r s : ℤ) :
    lucas (r + s) + (s.negOnePow : ℤ) * lucas (r - s) = lucas s * lucas r := by
  have hadd := two_mul_lucas_add r s
  have hsub := two_mul_lucas_sub r s
  rw [← negOnePow_eq_neg_one_pow_natAbs s] at hsub
  linarith

/-- Vajda subtraction identity for Lucas numbers:
`lucas (r + s) - (s.negOnePow : ℤ) * lucas (r - s) = 5 * fib s * fib r` for all `r s : ℤ`. -/
theorem lucas_add_sub_negOnePow_mul_lucas_sub (r s : ℤ) :
    lucas (r + s) - (s.negOnePow : ℤ) * lucas (r - s) = 5 * fib s * fib r := by
  have hadd := two_mul_lucas_add r s
  have hsub := two_mul_lucas_sub r s
  rw [← negOnePow_eq_neg_one_pow_natAbs s] at hsub
  linarith

/-- Vajda quadratic product-to-sum linearization for Fibonacci pairs:
`5 * fib (k + r) * fib (k + s) = lucas (2 * k + r + s) - ((k + s).negOnePow : ℤ) * lucas (r - s)`
for all `k r s : ℤ`. -/
theorem five_mul_fib_add_mul_fib_add (k r s : ℤ) :
    5 * fib (k + r) * fib (k + s) =
      lucas (2 * k + r + s) - ((k + s).negOnePow : ℤ) * lucas (r - s) := by
  rw [mul_right_comm, ← lucas_add_sub_negOnePow_mul_lucas_sub (k + r) (k + s),
    show (k + r) + (k + s) = 2 * k + r + s by ring, show (k + r) - (k + s) = r - s by ring]

/-- Vajda quadratic product-to-sum linearization for mixed Lucas–Fibonacci pairs:
`lucas (k + r) * fib (k + s) = fib (2 * k + r + s) - ((k + s).negOnePow : ℤ) * fib (r - s)` for
all `k r s : ℤ`. -/
theorem lucas_add_mul_fib_add (k r s : ℤ) :
    lucas (k + r) * fib (k + s) =
      fib (2 * k + r + s) - ((k + s).negOnePow : ℤ) * fib (r - s) := by
  rw [mul_comm (lucas (k + r)), ← fib_add_sub_negOnePow_mul_fib_sub (k + r) (k + s),
    show (k + r) + (k + s) = 2 * k + r + s by ring, show (k + r) - (k + s) = r - s by ring]

/-- Vajda quadratic product-to-sum linearization for Lucas pairs:
`lucas (k + r) * lucas (k + s) = lucas (2 * k + r + s) + ((k + s).negOnePow : ℤ) * lucas (r - s)`
for all `k r s : ℤ`. -/
theorem lucas_add_mul_lucas_add (k r s : ℤ) :
    lucas (k + r) * lucas (k + s) =
      lucas (2 * k + r + s) + ((k + s).negOnePow : ℤ) * lucas (r - s) := by
  rw [mul_comm (lucas (k + r)), ← lucas_add_add_negOnePow_mul_lucas_sub (k + r) (k + s),
    show (k + r) + (k + s) = 2 * k + r + s by ring, show (k + r) - (k + s) = r - s by ring]

end Int

namespace Real

section GoldenRatio

open scoped goldenRatio

/-! ### Bilateral Binet formula for Lucas numbers and Hoggatt shift identities -/

private lemma sub_zpow_golden_eq_intFib_mul_sqrt_five (n : ℤ) :
    φ ^ n - ψ ^ n = (Int.fib n : ℝ) * √5 := by
  have h5 : (√5 : ℝ) ≠ 0 := by positivity
  rw [coe_intFib_eq, div_mul_cancel₀ _ h5]

/-- **Binet's formula for bilateral integer Lucas numbers**: for every integer `n : ℤ`,
`(Int.lucas n : ℝ) = φ ^ n + ψ ^ n`. -/
theorem coe_intLucas_eq' (n : ℤ) : (Int.lucas n : ℝ) = φ ^ n + ψ ^ n := by
  have h5 : (√5 : ℝ) ≠ 0 := by positivity
  have hφm1 : φ ^ (n - 1) = φ ^ n * (-ψ) := by
    rw [zpow_sub_one₀ goldenRatio_ne_zero, inv_goldenRatio]
  have hφp1 : φ ^ (n + 1) = φ ^ n * φ := zpow_add_one₀ goldenRatio_ne_zero n
  have hψm1 : ψ ^ (n - 1) = ψ ^ n * (-φ) := by
    rw [zpow_sub_one₀ goldenConj_ne_zero, inv_goldenConj]
  have hψp1 : ψ ^ (n + 1) = ψ ^ n * ψ := zpow_add_one₀ goldenConj_ne_zero n
  rw [Int.lucas_eq_fib_sub_one_add_fib_add_one, Int.cast_add, coe_intFib_eq, coe_intFib_eq,
    hφm1, hφp1, hψm1, hψp1, ← add_div]
  have hnum :
      (φ ^ n * (-ψ) - ψ ^ n * (-φ)) + (φ ^ n * φ - ψ ^ n * ψ) =
        √5 * (φ ^ n + ψ ^ n) := by
    rw [← goldenRatio_sub_goldenConj]
    ring
  rw [hnum, mul_div_cancel_left₀ _ h5]

/-- Hoggatt shift identity for `Int.lucas` and `φ`: for all integers `p` and `q`,
`(Int.lucas (p + q) : ℝ) - (Int.lucas p : ℝ) * φ ^ q = -√5 * ψ ^ p * (Int.fib q : ℝ)`. -/
theorem intLucas_add_sub_mul_goldenRatio_zpow (p q : ℤ) :
    (Int.lucas (p + q) : ℝ) - (Int.lucas p : ℝ) * φ ^ q =
      -√5 * ψ ^ p * (Int.fib q : ℝ) := by
  rw [coe_intLucas_eq' (p + q), coe_intLucas_eq' p,
    zpow_add₀ goldenRatio_ne_zero, zpow_add₀ goldenConj_ne_zero]
  calc
    (φ ^ p * φ ^ q + ψ ^ p * ψ ^ q) - (φ ^ p + ψ ^ p) * φ ^ q
      = -ψ ^ p * (φ ^ q - ψ ^ q) := by ring
    _ = -√5 * ψ ^ p * (Int.fib q : ℝ) := by
        rw [sub_zpow_golden_eq_intFib_mul_sqrt_five]
        ring

/-- Hoggatt shift identity for `Int.lucas` and `ψ`: for all integers `p` and `q`,
`(Int.lucas (p + q) : ℝ) - (Int.lucas p : ℝ) * ψ ^ q = √5 * φ ^ p * (Int.fib q : ℝ)`. -/
theorem intLucas_add_sub_mul_goldenConj_zpow (p q : ℤ) :
    (Int.lucas (p + q) : ℝ) - (Int.lucas p : ℝ) * ψ ^ q =
      √5 * φ ^ p * (Int.fib q : ℝ) := by
  rw [coe_intLucas_eq' (p + q), coe_intLucas_eq' p,
    zpow_add₀ goldenRatio_ne_zero, zpow_add₀ goldenConj_ne_zero]
  calc
    (φ ^ p * φ ^ q + ψ ^ p * ψ ^ q) - (φ ^ p + ψ ^ p) * ψ ^ q
      = φ ^ p * (φ ^ q - ψ ^ q) := by ring
    _ = √5 * φ ^ p * (Int.fib q : ℝ) := by
        rw [sub_zpow_golden_eq_intFib_mul_sqrt_five]
        ring

/-- Hoggatt shift identity for `Int.fib` and `φ`: for all integers `p` and `q`,
`(Int.fib (p + q) : ℝ) - (Int.fib p : ℝ) * φ ^ q = ψ ^ p * (Int.fib q : ℝ)`. -/
theorem intFib_add_sub_mul_goldenRatio_zpow (p q : ℤ) :
    (Int.fib (p + q) : ℝ) - (Int.fib p : ℝ) * φ ^ q = ψ ^ p * (Int.fib q : ℝ) := by
  have h5 : (√5 : ℝ) ≠ 0 := by positivity
  apply mul_right_cancel₀ h5
  calc
    ((Int.fib (p + q) : ℝ) - (Int.fib p : ℝ) * φ ^ q) * √5
      = (Int.fib (p + q) : ℝ) * √5 - (Int.fib p : ℝ) * √5 * φ ^ q := by ring
    _ = (φ ^ (p + q) - ψ ^ (p + q)) - (φ ^ p - ψ ^ p) * φ ^ q := by
        rw [← sub_zpow_golden_eq_intFib_mul_sqrt_five, ← sub_zpow_golden_eq_intFib_mul_sqrt_five]
    _ = ψ ^ p * (φ ^ q - ψ ^ q) := by
        rw [zpow_add₀ goldenRatio_ne_zero, zpow_add₀ goldenConj_ne_zero]
        ring
    _ = ψ ^ p * (Int.fib q : ℝ) * √5 := by
        rw [sub_zpow_golden_eq_intFib_mul_sqrt_five]
        ring

/-- Hoggatt shift identity for `Int.fib` and `ψ`: for all integers `p` and `q`,
`(Int.fib (p + q) : ℝ) - (Int.fib p : ℝ) * ψ ^ q = φ ^ p * (Int.fib q : ℝ)`. -/
theorem intFib_add_sub_mul_goldenConj_zpow (p q : ℤ) :
    (Int.fib (p + q) : ℝ) - (Int.fib p : ℝ) * ψ ^ q = φ ^ p * (Int.fib q : ℝ) := by
  have h5 : (√5 : ℝ) ≠ 0 := by positivity
  apply mul_right_cancel₀ h5
  calc
    ((Int.fib (p + q) : ℝ) - (Int.fib p : ℝ) * ψ ^ q) * √5
      = (Int.fib (p + q) : ℝ) * √5 - (Int.fib p : ℝ) * √5 * ψ ^ q := by ring
    _ = (φ ^ (p + q) - ψ ^ (p + q)) - (φ ^ p - ψ ^ p) * ψ ^ q := by
        rw [← sub_zpow_golden_eq_intFib_mul_sqrt_five, ← sub_zpow_golden_eq_intFib_mul_sqrt_five]
    _ = φ ^ p * (φ ^ q - ψ ^ q) := by
        rw [zpow_add₀ goldenRatio_ne_zero, zpow_add₀ goldenConj_ne_zero]
        ring
    _ = φ ^ p * (Int.fib q : ℝ) * √5 := by
        rw [sub_zpow_golden_eq_intFib_mul_sqrt_five]
        ring

end GoldenRatio

end Real
