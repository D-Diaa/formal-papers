/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Complex.Exponential

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Taylor Truncation Bounds for the Complex and Real Exponential Functions

This module establishes quantitative geometric-decay remainder estimates for the `n`-term Maclaurin
polynomial `∑ m ∈ Finset.range n, z ^ m / m!` of `Complex.exp` and `Real.exp` on closed disks
`‖z‖ ≤ R` and closed intervals `|x| ≤ R` whenever `2 * R ≤ n`. All results are proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main results

* `PaperLib.Complex.norm_exp_sub_taylor_le`: for `‖z‖ ≤ R` and `2 * R ≤ n`,
  `‖Complex.exp z - ∑ m ∈ Finset.range n, z ^ m / (m.factorial : ℂ)‖ ≤`
  `2 * Real.exp (2 * R) / 2 ^ n`.
* `PaperLib.Complex.norm_exp_sub_taylor_le_self`: the self-radius specialization `R = ‖z‖`.
* `PaperLib.Complex.abs_exp_sub_taylor_le`: the real-argument specialization for `Real.exp`.

## References

* J. B. Conway, *Functions of One Complex Variable I*, 2nd ed., Graduate Texts in Mathematics,
  Springer, New York, 1978, doi:10.1007/978-1-4612-6313-5.
* J. B. Conway, *Functions of One Complex Variable II*, Graduate Texts in Mathematics,
  Springer, New York, 1995, doi:10.1007/978-1-4612-0817-4.

## Tags

complex exponential, Taylor polynomial, truncation error, remainder bound
-/

public section

namespace PaperLib.Complex

/-- Quantitative Taylor truncation bound for `Complex.exp` on the closed disk `‖z‖ ≤ R`:
whenever `2 * R ≤ n`, the `n`-term Maclaurin remainder is bounded by `2 * Real.exp (2 * R) / 2 ^ n`.
-/
theorem norm_exp_sub_taylor_le {z : ℂ} {R : ℝ} (hz : ‖z‖ ≤ R) {n : ℕ} (hn : 2 * R ≤ n) :
    ‖Complex.exp z - ∑ m ∈ Finset.range n, z ^ m / (m.factorial : ℂ)‖ ≤
      2 * Real.exp (2 * R) / (2 : ℝ) ^ n := by
  have hR : 0 ≤ R := (norm_nonneg z).trans hz
  have hcond : ‖z‖ / (n.succ : ℝ) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    push_cast [Nat.succ_eq_add_one]
    linarith
  have htail := Complex.exp_bound' hcond
  have hpow : ‖z‖ ^ n ≤ R ^ n := pow_le_pow_left₀ (norm_nonneg z) hz n
  have hexp : (2 * R) ^ n / (n.factorial : ℝ) ≤ Real.exp (2 * R) :=
    Real.pow_div_factorial_le_exp (2 * R) (by linarith) n
  calc
    ‖Complex.exp z - ∑ m ∈ Finset.range n, z ^ m / (m.factorial : ℂ)‖
      ≤ ‖z‖ ^ n / (n.factorial : ℝ) * 2 := htail
    _ ≤ R ^ n / (n.factorial : ℝ) * 2 := by gcongr
    _ = 2 * ((2 * R) ^ n / (n.factorial : ℝ)) / (2 : ℝ) ^ n := by
      rw [mul_pow]
      field_simp
    _ ≤ 2 * Real.exp (2 * R) / (2 : ℝ) ^ n := by gcongr

/-- Self-radius Taylor truncation bound for `Complex.exp`: whenever `2 * ‖z‖ ≤ n`, the `n`-term
Maclaurin remainder is bounded by `2 * Real.exp (2 * ‖z‖) / 2 ^ n`. -/
theorem norm_exp_sub_taylor_le_self {z : ℂ} {n : ℕ} (hn : 2 * ‖z‖ ≤ n) :
    ‖Complex.exp z - ∑ m ∈ Finset.range n, z ^ m / (m.factorial : ℂ)‖ ≤
      2 * Real.exp (2 * ‖z‖) / (2 : ℝ) ^ n :=
  norm_exp_sub_taylor_le le_rfl hn

/-- Quantitative Taylor truncation bound for `Real.exp` on the closed interval `|x| ≤ R`:
whenever `2 * R ≤ n`, the `n`-term Maclaurin remainder is bounded by `2 * Real.exp (2 * R) / 2 ^ n`.
-/
theorem abs_exp_sub_taylor_le {x R : ℝ} (hx : |x| ≤ R) {n : ℕ} (hn : 2 * R ≤ n) :
    |Real.exp x - ∑ m ∈ Finset.range n, x ^ m / (m.factorial : ℝ)| ≤
      2 * Real.exp (2 * R) / (2 : ℝ) ^ n := by
  have hz : ‖(x : ℂ)‖ ≤ R := by
    rwa [Complex.norm_real, Real.norm_eq_abs]
  have hC := norm_exp_sub_taylor_le hz hn
  have hsum :
      (∑ m ∈ Finset.range n, (x : ℂ) ^ m / (m.factorial : ℂ)) =
        ((∑ m ∈ Finset.range n, x ^ m / (m.factorial : ℝ) : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [← Complex.ofReal_exp, hsum, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs] at hC
  exact hC

end PaperLib.Complex

end
