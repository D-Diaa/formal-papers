module

public import PaperLib.Meta.Megatheorem
public import PaperLib.NumberTheory.Prime.LeastPrimeAP.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import PaperLib.NumberTheory.Prime.LinnikBounds

/-!
# Xylouris's Linnik Bound for `PaperLib.Nat.maxLeastPrimeAP`

This module derives asymptotic upper bounds on Linnik's extremal least prime function
`PaperLib.Nat.maxLeastPrimeAP n` ($P(n) = \max_{\gcd(a, n) = 1} p(n, a)$) from Xylouris's
peer-reviewed bound on Linnik's constant (`PaperLib.Nat.xylourisLinnikBound`,
*Acta Arithmetica* 150 (2011), 65–91, $L \le 5.18$, via
`PaperLib.Nat.exists_threshold_prime_modEq_lt_rpow_of_gt_xylouris`), together with unmarked
base-case and threshold-sharpness witnesses under standard Lean axioms.

## Main results

- Unmarked base-case (under standard Lean axioms) and threshold-sharpness witnesses:
  `PaperLib.Nat.maxLeastPrimeAP_two_le_pow_five`,
  `PaperLib.Nat.not_maxLeastPrimeAP_one_le_pow_five`,
  `PaperLib.Nat.maxLeastPrimeAP_two_lt_rpow_xylouris`,
  `PaperLib.Nat.not_maxLeastPrimeAP_one_lt_rpow_xylouris`.
- `@[megatheorem_corollary]` Xylouris bounds for `PaperLib.Nat.maxLeastPrimeAP`:
  `PaperLib.Nat.exists_threshold_maxLeastPrimeAP_lt_rpow_of_gt_xylouris`,
  `PaperLib.Nat.exists_threshold_maxLeastPrimeAP_lt_rpow_xylouris`.

## References

- T. Xylouris, *On the least prime in an arithmetic progression and estimates for the zeros of
  Dirichlet $L$-functions*, *Acta Arithmetica* 150 (2011), no. 1, 65–91, Theorem 1,
  DOI: `10.4064/aa150-1-4`.
-/

public section

namespace PaperLib.Nat

/-! ### Unmarked Base-Case and Threshold-Sharpness Witnesses -/

section StandardAxiomWitnesses

private lemma natCast_pow_five_lt_rpow_xylouris {n : ℕ} (hn : 2 ≤ n) :
    ((n ^ 5 : ℕ) : ℝ) < (n : ℝ) ^ (5.2 : ℝ) := by
  have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
  rw [Nat.cast_pow, ← Real.rpow_natCast]
  exact Real.rpow_lt_rpow_of_exponent_lt hn1 (by norm_num)

/-- Concrete base-case witness at $n = 2$: $P(2) = 3 \le 32 = 2^5$. -/
theorem maxLeastPrimeAP_two_le_pow_five : maxLeastPrimeAP 2 ≤ 2 ^ 5 := by
  rw [maxLeastPrimeAP_two]
  decide

/-- Threshold-sharpness witness at $n = 1$: $P(1) = 2 > 1 = 1^5$. -/
theorem not_maxLeastPrimeAP_one_le_pow_five : ¬ (maxLeastPrimeAP 1 ≤ 1 ^ 5) := by
  rw [maxLeastPrimeAP_one]
  decide

/-- Concrete base-case witness at $n = 2$: $P(2) = 3 < 2^{5.2}$. -/
theorem maxLeastPrimeAP_two_lt_rpow_xylouris :
    (maxLeastPrimeAP 2 : ℝ) < (2 : ℝ) ^ (5.2 : ℝ) := by
  have hle : (maxLeastPrimeAP 2 : ℝ) ≤ ((2 ^ 5 : ℕ) : ℝ) :=
    Nat.cast_le.mpr maxLeastPrimeAP_two_le_pow_five
  exact hle.trans_lt (by simpa using natCast_pow_five_lt_rpow_xylouris (n := 2) (by decide))

/-- Threshold-sharpness witness at $n = 1$: $P(1) = 2 > 1 = 1^{5.2}$, showing that $Q_0 \ge 2$ is
necessary in `PaperLib.Nat.exists_threshold_maxLeastPrimeAP_lt_rpow_xylouris`. -/
theorem not_maxLeastPrimeAP_one_lt_rpow_xylouris :
    ¬ ((maxLeastPrimeAP 1 : ℝ) < (1 : ℝ) ^ (5.2 : ℝ)) := by
  rw [maxLeastPrimeAP_one, Real.one_rpow]
  norm_num

end StandardAxiomWitnesses

/-! ### Xylouris Upper Bounds on `PaperLib.Nat.maxLeastPrimeAP` -/

section XylourisBounds

/-- Xylouris's bound on Linnik's function for any exponent $L > 5.18$: there exists $Q_0 \ge 2$
such that $P(n) < n^L$ for all $n \ge Q_0$ (via `PaperLib.Nat.xylourisLinnikBound`). -/
@[megatheorem_corollary]
theorem exists_threshold_maxLeastPrimeAP_lt_rpow_of_gt_xylouris {L : ℝ} (hL : 5.18 < L) :
    ∃ Q₀ ≥ (2 : ℕ), ∀ n ≥ Q₀, (maxLeastPrimeAP n : ℝ) < (n : ℝ) ^ L := by
  obtain ⟨Q₀, hQ₀_ge, hQ₀⟩ := PaperLib.Nat.exists_threshold_prime_modEq_lt_rpow_of_gt_xylouris hL
  refine ⟨Q₀, hQ₀_ge, fun n hn ↦ ?_⟩
  have hn_pos : 0 < n := by omega
  obtain ⟨a, _, ha, heq⟩ := exists_coprime_lt_maxLeastPrimeAP_eq hn_pos
  obtain ⟨l, hl_prime, hl_mod, hl_lt⟩ := hQ₀ n hn a ha
  have hle : maxLeastPrimeAP n ≤ l := by
    rw [heq]
    exact leastPrimeAP_le_of_prime_modEq hl_prime hl_mod
  exact (Nat.cast_le.mpr hle).trans_lt hl_lt

/-- Xylouris's Linnik exponent $5.2$ for `PaperLib.Nat.maxLeastPrimeAP`: there exists $Q_0 \ge 2$
such that $P(n) < n^{5.2}$ for all $n \ge Q_0$ (deduced from
`PaperLib.Nat.exists_threshold_maxLeastPrimeAP_lt_rpow_of_gt_xylouris`). -/
@[megatheorem_corollary]
theorem exists_threshold_maxLeastPrimeAP_lt_rpow_xylouris :
    ∃ Q₀ ≥ (2 : ℕ), ∀ n ≥ Q₀, (maxLeastPrimeAP n : ℝ) < (n : ℝ) ^ (5.2 : ℝ) :=
  exists_threshold_maxLeastPrimeAP_lt_rpow_of_gt_xylouris (by norm_num)

end XylourisBounds

end PaperLib.Nat
