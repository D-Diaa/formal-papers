module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.ConjExponents

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Conjugate Reverse Young Inequalities and Exponential Corollaries

This module develops classical **conjugate reverse Young inequalities** for real exponent pairs
satisfying `1 / p - 1 / q = 1` (equivalently `1 / p + 1 / q' = 1` with `q' = -q < 0`),
complementing the Kittaneh--Manasrah and Kantorovich reverse Young bounds in
`PaperLib.Analysis.MeanInequalities.ReverseYoung.Basic`. All results are proved under standard Lean
axioms from `Real.young_inequality_of_nonneg`.

For `0 < p`, `0 < q`, and `1 / p - 1 / q = 1`, multiplying by `p` yields `p + p / q = 1`, so
`P = 1 / p > 1` and `Q = q / p > 1` form a standard Hölder conjugate pair (`P.HolderConjugate Q`).
Applying Young's inequality to `X = (a * b) ^ p` and `Y = b ^ (-p)` for `0 ≤ a` and `0 < b` gives
`a ^ p ≤ p * (a * b) + (p / q) * b ^ (-q)`, and dividing by `p` yields the conjugate reverse Young
inequality `a ^ p / p - b ^ (-q) / q ≤ a * b`, with equality if and only if `a = b ^ (-(q + 1))`.

Specializing to `(p, q) = (1 / 2, 1)` gives `2 * √a - b⁻¹ ≤ a * b` for `0 ≤ a` and `0 < b`, and
substituting `a = exp u`, `b = exp (-v)` yields the exponential reverse Young inequality
`2 * exp (u / 2) - exp v ≤ exp (u - v)` used in logarithmic Lyapunov--Krasovskii functional bounds.

## Main results

* `PaperLib.Real.lt_one_of_inv_sub_inv_eq_one`,
  `PaperLib.Real.holderConjugate_inv_div_of_inv_sub_inv_eq_one`:
  exponent range `0 < p < 1` and Hölder conjugacy of `(p⁻¹, q / p)` when `p⁻¹ - q⁻¹ = 1`.
* `PaperLib.Real.reverse_young_of_inv_sub_inv_eq_one`: for `0 ≤ a`, `0 < b`, `0 < p`, `0 < q`,
  and `1 / p - 1 / q = 1`, `a ^ p / p - b ^ (-q) / q ≤ a * b`.
* `PaperLib.Real.reverse_young_neg_conj`: standard negative-exponent form
  `a ^ p / p + b ^ q' / q' ≤ a * b` for `0 < p < 1`, `q' < 0`, `1 / p + 1 / q' = 1`, `0 ≤ a`,
  and `0 < b`.
* `PaperLib.Real.reverse_young_of_neg_inv_sub_inv_eq_one`: symmetric negative-exponent branch
  (`p < 0`, `q < 0`, `1 / p - 1 / q = 1`, `0 < a`, `0 ≤ b`).
* `PaperLib.Real.reverse_young_half_one`, `PaperLib.Real.reverse_young_sqrt_sub_inv`:
  `(p, q) = (1 / 2, 1)` forms `2 * a ^ (1 / 2 : ℝ) - b ^ (-(1 : ℝ)) ≤ a * b` and
  `2 * √a - b⁻¹ ≤ a * b`.
* `PaperLib.Real.two_mul_exp_half_sub_exp_le`, `PaperLib.Real.two_mul_exp_div_two_sub_exp_le`:
  exponential reverse Young inequalities `2 * exp (u / 2) - exp v ≤ exp (u - v)` and scaled
  `D > 0` variant.
* `PaperLib.Real.reverse_young_sqrt_eq_iff`, `PaperLib.Real.two_mul_exp_half_sub_exp_eq_iff`,
  `PaperLib.Real.not_reverse_young_at_zero_right`: equality locus characterizations and boundary
  sharpness at `b = 0`.

## References

* H. Zuo, G. Shi, and M. Fujii, *Refined Young inequality with Kantorovich constant*,
  Journal of Mathematical Inequalities, 2011, `doi:10.7153/jmi-05-47`.
* S. Furuichi and N. Minculete, *Alternative reverse inequalities for Young's inequality*,
  Journal of Mathematical Inequalities, 2011, `doi:10.7153/jmi-05-51`.
* R. Bhatia, *Matrix Analysis*, Springer New York, 1997, `doi:10.1007/978-1-4612-0653-8`.
* R. A. Horn and C. R. Johnson, *Matrix Analysis*, Cambridge University Press, 1985,
  `doi:10.1017/cbo9780511810817`.
-/

public section

open Real

namespace PaperLib.Real

/-! ### 1. Conjugate Exponent Reduction -/

/-- If `0 < p`, `0 < q`, and `1 / p - 1 / q = 1`, then `p < 1`. -/
theorem lt_one_of_inv_sub_inv_eq_one {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hpq : 1 / p - 1 / q = 1) : p < 1 := by
  have hqinv : 0 < 1 / q := one_div_pos.mpr hq
  have h1p : 1 < 1 / p := by linarith
  exact (one_lt_div hp).mp h1p

/-- If `0 < p`, `0 < q`, and `1 / p - 1 / q = 1`, then `1 / p` and `q / p` are Hölder conjugate
exponents (`1 < 1 / p`, `1 < q / p`, and `(1 / p)⁻¹ + (q / p)⁻¹ = 1`). -/
theorem holderConjugate_inv_div_of_inv_sub_inv_eq_one {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hpq : 1 / p - 1 / q = 1) : (1 / p).HolderConjugate (q / p) := by
  have hp_ne : p ≠ 0 := hp.ne'
  have hq_ne : q ≠ 0 := hq.ne'
  have hsum : (1 / p)⁻¹ + (q / p)⁻¹ = 1⁻¹ := by
    have hmul := congrArg (p * ·) hpq
    field_simp at hmul ⊢
    linarith
  exact
    { left_pos := one_div_pos.mpr hp
      right_pos := div_pos hq hp
      inv_add_inv_eq_inv := hsum }

/-! ### 2. Conjugate Reverse Young Inequalities -/

/-- **Conjugate Reverse Young Inequality** (`0 < p`, `0 < q`, `1 / p - 1 / q = 1`):
for `0 ≤ a` and `0 < b`, `a ^ p / p - b ^ (-q) / q ≤ a * b`. -/
theorem reverse_young_of_inv_sub_inv_eq_one {a b p q : ℝ} (ha : 0 ≤ a) (hb : 0 < b)
    (hp : 0 < p) (hq : 0 < q) (hpq : 1 / p - 1 / q = 1) :
    a ^ p / p - b ^ (-q) / q ≤ a * b := by
  have hconj := holderConjugate_inv_div_of_inv_sub_inv_eq_one hp hq hpq
  let X : ℝ := (a * b) ^ p
  let Y : ℝ := b ^ (-p)
  have hX : 0 ≤ X := rpow_nonneg (mul_nonneg ha hb.le) p
  have hY : 0 ≤ Y := rpow_nonneg hb.le (-p)
  have hyoung := young_inequality_of_nonneg hX hY hconj
  have hXY : X * Y = a ^ p := by
    dsimp only [X, Y]
    rw [mul_rpow ha hb.le, mul_assoc, ← rpow_add hb, add_neg_cancel, rpow_zero, mul_one]
  have hXP : X ^ (1 / p) / (1 / p) = p * (a * b) := by
    dsimp only [X]
    rw [← rpow_mul (mul_nonneg ha hb.le), mul_one_div_cancel hp.ne', rpow_one]
    field_simp
  have hYQ : Y ^ (q / p) / (q / p) = p * (b ^ (-q) / q) := by
    dsimp only [Y]
    have hexp : -p * (q / p) = -q := by field_simp
    rw [← rpow_mul hb.le, hexp]
    field_simp
  rw [hXY, hXP, hYQ] at hyoung
  have hdiv : a ^ p / p ≤ (p * (a * b) + p * (b ^ (-q) / q)) / p :=
    div_le_div_of_nonneg_right hyoung hp.le
  have hrhs : (p * (a * b) + p * (b ^ (-q) / q)) / p = a * b + b ^ (-q) / q := by
    field_simp
  linarith

/-- **Negative-Exponent Reverse Young Inequality**: for `0 < p < 1`, `q' < 0`,
`1 / p + 1 / q' = 1`, `0 ≤ a`, and `0 < b`, `a ^ p / p + b ^ q' / q' ≤ a * b`. -/
theorem reverse_young_neg_conj {a b p q' : ℝ} (ha : 0 ≤ a) (hb : 0 < b)
    (hp : 0 < p) (hq' : q' < 0) (hpq' : 1 / p + 1 / q' = 1) :
    a ^ p / p + b ^ q' / q' ≤ a * b := by
  have hq : 0 < -q' := neg_pos.mpr hq'
  have hpq : 1 / p - 1 / (-q') = 1 := by
    rw [div_neg, sub_neg_eq_add]
    exact hpq'
  have h := reverse_young_of_inv_sub_inv_eq_one ha hb hp hq hpq
  rw [neg_neg, div_neg, sub_neg_eq_add] at h
  exact h

/-- **Symmetric Negative-Branch Reverse Young Inequality**: for `p < 0`, `q < 0`,
`1 / p - 1 / q = 1`, `0 < a`, and `0 ≤ b`, `a ^ p / p - b ^ (-q) / q ≤ a * b`. -/
theorem reverse_young_of_neg_inv_sub_inv_eq_one {a b p q : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (hp : p < 0) (hq : q < 0) (hpq : 1 / p - 1 / q = 1) :
    a ^ p / p - b ^ (-q) / q ≤ a * b := by
  have hr : 0 < -q := neg_pos.mpr hq
  have hs : 0 < -p := neg_pos.mpr hp
  have hrs : 1 / (-q) - 1 / (-p) = 1 := by
    simp only [div_neg]
    linarith
  have h := reverse_young_of_inv_sub_inv_eq_one hb ha hr hs hrs
  rw [neg_neg, div_neg, div_neg] at h
  linarith

/-! ### 3. Square-Root and Exponential Specializations -/

/-- `(p, q) = (1 / 2, 1)` reverse Young inequality in real-power form:
`2 * a ^ (1 / 2 : ℝ) - b ^ (-(1 : ℝ)) ≤ a * b` for `0 ≤ a` and `0 < b`. -/
theorem reverse_young_half_one {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    2 * a ^ (1 / 2 : ℝ) - b ^ (-(1 : ℝ)) ≤ a * b := by
  have h := reverse_young_of_inv_sub_inv_eq_one ha hb (p := 1 / 2) (q := 1)
    (by norm_num) (by norm_num) (by norm_num)
  linarith

/-- Square-root reverse Young inequality: `2 * √a - b⁻¹ ≤ a * b` for `0 ≤ a` and `0 < b`. -/
theorem reverse_young_sqrt_sub_inv {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    2 * √a - b⁻¹ ≤ a * b := by
  rw [sqrt_eq_rpow, ← rpow_neg_one]
  exact reverse_young_half_one ha hb

/-- **Exponential Reverse Young Inequality**: for all `u, v : ℝ`,
`2 * exp (u / 2) - exp v ≤ exp (u - v)`. -/
theorem two_mul_exp_half_sub_exp_le (u v : ℝ) :
    2 * exp (u / 2) - exp v ≤ exp (u - v) := by
  have h := reverse_young_sqrt_sub_inv (exp_nonneg u) (exp_pos (-v))
  have hsq : √(exp u) = exp (u / 2) := by
    have he : exp u = exp (u / 2) ^ 2 := by
      rw [sq, ← exp_add]
      congr 1
      ring
    rw [he, sqrt_sq (exp_pos (u / 2)).le]
  have hinv : (exp (-v))⁻¹ = exp v := by
    rw [exp_neg, inv_inv]
  have hprod : exp u * exp (-v) = exp (u - v) := by
    rw [← exp_add, sub_eq_add_neg]
  rwa [hsq, hinv, hprod] at h

/-- Scaled exponential reverse Young inequality for `0 < D`:
`2 * exp (W / (2 * D)) - exp c ≤ exp (W / D - c)`. -/
theorem two_mul_exp_div_two_sub_exp_le {D : ℝ} (hD : 0 < D) (W c : ℝ) :
    2 * exp (W / (2 * D)) - exp c ≤ exp (W / D - c) := by
  have h := two_mul_exp_half_sub_exp_le (W / D) c
  have hdiv : W / D / 2 = W / (2 * D) := by
    field_simp
  rwa [hdiv] at h

/-! ### 4. Equality Characterization and Boundary Sharpness -/

/-- Equality in `2 * √a - b⁻¹ ≤ a * b` (`0 ≤ a`, `0 < b`) holds if and only if `a = b⁻¹ ^ 2`. -/
theorem reverse_young_sqrt_eq_iff {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    2 * √a - b⁻¹ = a * b ↔ a = b⁻¹ ^ 2 := by
  have hb_ne : b ≠ 0 := hb.ne'
  have hdiff : a * b - (2 * √a - b⁻¹) = b * (√a - b⁻¹) ^ 2 := by
    have hsq : √a ^ 2 = a := sq_sqrt ha
    field_simp
    nlinarith
  constructor
  · intro heq
    have hzero : b * (√a - b⁻¹) ^ 2 = 0 := by linarith
    rcases mul_eq_zero.mp hzero with hb0 | hsq0
    · exact absurd hb0 hb_ne
    · have hsub : √a = b⁻¹ := sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
      rw [← sq_sqrt ha, hsub]
  · intro ha_eq
    have hsqrt : √a = b⁻¹ := by
      rw [ha_eq, sqrt_sq (inv_nonneg.mpr hb.le)]
    rw [hsqrt, sub_self, zero_pow two_ne_zero, mul_zero] at hdiff
    linarith

/-- Equality in `2 * exp (u / 2) - exp v ≤ exp (u - v)` holds if and only if `u = 2 * v`. -/
theorem two_mul_exp_half_sub_exp_eq_iff (u v : ℝ) :
    2 * exp (u / 2) - exp v = exp (u - v) ↔ u = 2 * v := by
  have hdiff : exp (u - v) - (2 * exp (u / 2) - exp v) =
      exp (-v) * (exp (u / 2) - exp v) ^ 2 := by
    have h1 : exp (u - v) = exp (-v) * exp (u / 2) ^ 2 := by
      rw [sq, ← exp_add, ← exp_add]
      congr 1
      ring
    have h2 : exp v = exp (-v) * exp v ^ 2 := by
      rw [sq, ← mul_assoc, ← exp_add, neg_add_cancel, exp_zero, one_mul]
    have h3 : 2 * exp (u / 2) = 2 * exp (-v) * exp (u / 2) * exp v := by
      calc 2 * exp (u / 2)
        _ = 2 * exp (u / 2) * (exp (-v) * exp v) := by
          rw [← exp_add, neg_add_cancel, exp_zero, mul_one]
        _ = 2 * exp (-v) * exp (u / 2) * exp v := by ring
    rw [h1]
    nlinarith [h2, h3]
  constructor
  · intro heq
    have hzero : exp (-v) * (exp (u / 2) - exp v) ^ 2 = 0 := by linarith
    rcases mul_eq_zero.mp hzero with hexp0 | hsq0
    · exact absurd hexp0 (exp_pos (-v)).ne'
    · have hexp_eq : exp (u / 2) = exp v := sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
      have huv := exp_injective hexp_eq
      linarith
  · intro huv
    subst huv
    have hhalf : 2 * v / 2 = v := by ring
    have hsub : 2 * v - v = v := by ring
    rw [hhalf, hsub]
    ring

/-- **Boundary Sharpness at `b = 0`**: under the totalized real power convention `0 ^ (-1 : ℝ) = 0`,
the unguarded inequality `a ^ p / p - b ^ (-q) / q ≤ a * b` fails at `a = 1`, `b = 0`,
`p = 1 / 2`, `q = 1`, confirming that strict positivity `0 < b` is essential. -/
theorem not_reverse_young_at_zero_right :
    ∃ a b p q : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 0 < p ∧ 0 < q ∧ 1 / p - 1 / q = 1 ∧
      ¬ (a ^ p / p - b ^ (-q) / q ≤ a * b) := by
  refine ⟨1, 0, 1 / 2, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  norm_num

end PaperLib.Real
