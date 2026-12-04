module

public import PaperLib.NumberTheory.Diophantine.FixedRankMatrices

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PaperLib.NumberTheory.Diophantine.PrimitiveMatrixSieve
import PaperLib.NumberTheory.Diophantine.SiegelCylinderCount

/-!
# Katznelson's Fixed-Rank Integer Matrix Counting Theorem

This module proves Katznelson's asymptotic order for the number of `n × n` integer matrices of
fixed rational rank `k` (`1 ≤ k < n`) bounded by `H` in either the Frobenius ($\ell^2$) norm or
the entrywise supremum norm under standard Lean axioms.

Combining the Gram–Schmidt / Siegel cylinder upper bound
(`PaperLib.Diophantine.fixedRankIntCount_isBigO`) with the primitive congruence-shell cofactor
sieve lower bound (`PaperLib.Diophantine.mul_log_isBigO_fixedRankIntCount`) and the norm comparison
inequalities of `PaperLib.NumberTheory.Diophantine.FixedRankMatrices` yields both
`Matrix.katznelson_fixedRankIntL2Count_isTheta` and `Matrix.fixedRankIntCount_isTheta`.

## Main results

* `Matrix.katznelson_fixedRankIntL2Count_isTheta`: for `1 ≤ k < n`,
  `Matrix.fixedRankIntL2Count n k H = Θ(H ^ (k * n) * Real.log H)` as `H → ∞`.
* `Matrix.fixedRankIntCount_isTheta`: for `1 ≤ k < n`,
  `Matrix.fixedRankIntCount n k H = Θ(H ^ (k * n) * Real.log H)` as `H → ∞`.

## References

* Y. R. Katznelson, *Integral matrices of fixed rank*, Proc. Amer. Math. Soc. **120** (1994),
  no. 3, 667–675, Theorem 1.
-/

public section

namespace Matrix

open Asymptotics Filter

/-- **Katznelson's fixed-rank integer matrix counting theorem** (Y. R. Katznelson,
*Integral matrices of fixed rank*, Proc. Amer. Math. Soc. **120** (1994), 667–675, Theorem 1):
for integers `1 ≤ k < n`, the number `Matrix.fixedRankIntL2Count n k H` of `n × n` integer
matrices of rational rank `k` and Frobenius ($\ell^2$) norm at most `H` has asymptotic order
`Θ(H ^ (k * n) * Real.log H)` as `H → ∞`.

See `Matrix.fixedRankIntCount_one_isTheta` (base case `k = 1`, `2 ≤ n`) and
`Matrix.not_fixedRankIntCount_zero_isTheta`, `Matrix.not_fixedRankIntCount_self_isTheta`
(sharpness counterexamples for `k = 0` and `k = n`) in `FixedRankMatrices` for companion boundary
results under standard Lean axioms. -/
theorem katznelson_fixedRankIntL2Count_isTheta {n k : ℕ} (hk : 1 ≤ k) (hkn : k < n) :
    (fun H : ℝ ↦ (fixedRankIntL2Count n k H : ℝ)) =Θ[Filter.atTop]
      fun H ↦ H ^ (k * n) * Real.log H := by
  have hn2 : 2 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := by positivity
  -- Step 1: Upper bound via `N²(H) ≤ N^∞(H)` and `SiegelCylinderCount`.
  have hupper : (fun H : ℝ ↦ (fixedRankIntL2Count n k H : ℝ)) =O[Filter.atTop]
      fun H ↦ H ^ (k * n) * Real.log H := by
    have hle : (fun H : ℝ ↦ (fixedRankIntL2Count n k H : ℝ)) =O[Filter.atTop]
        fun H ↦ (fixedRankIntCount n k H : ℝ) := by
      refine IsBigO.of_bound 1 ?_
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with H hH
      rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _),
        one_mul]
      exact_mod_cast fixedRankIntL2Count_le_fixedRankIntCount hH
    exact hle.trans (PaperLib.Diophantine.fixedRankIntCount_isBigO hk hkn)
  -- Step 2: Lower bound via `N^∞(H / n) ≤ N²(H)` and `PrimitiveMatrixSieve`.
  have hlower : (fun H : ℝ ↦ H ^ (k * n) * Real.log H) =O[Filter.atTop]
      fun H ↦ (fixedRankIntL2Count n k H : ℝ) := by
    have hscale : (fun H : ℝ ↦ H ^ (k * n) * Real.log H) =O[Filter.atTop]
        fun H ↦ (H / n) ^ (k * n) * Real.log (H / n) := by
      refine IsBigO.of_bound (2 * (n : ℝ) ^ (k * n)) ?_
      filter_upwards [eventually_ge_atTop ((n : ℝ) ^ 2)] with H hH
      have hn_real : (2 : ℝ) ≤ n := by exact_mod_cast hn2
      have hH4 : (4 : ℝ) ≤ H := by nlinarith
      have hH_pos : 0 < H := by linarith
      have hHn : (n : ℝ) ≤ H / n := (le_div_iff₀ hn_pos).mpr (by nlinarith)
      have hlog_Hn : Real.log H / 2 ≤ Real.log (H / n) := by
        have h1 : Real.log ((n : ℝ) ^ 2) ≤ Real.log H := Real.log_le_log (by positivity) hH
        rw [Real.log_pow, Real.log_div hH_pos.ne' hn_pos.ne'] at *
        norm_num at h1
        linarith
      rw [Real.norm_of_nonneg
          (mul_nonneg (pow_nonneg hH_pos.le (k * n)) (Real.log_nonneg (by linarith))),
        Real.norm_of_nonneg (mul_nonneg (pow_nonneg (div_nonneg hH_pos.le hn_pos.le) (k * n))
          (Real.log_nonneg (by linarith)))]
      calc H ^ (k * n) * Real.log H
          = (n : ℝ) ^ (k * n) * (H / n) ^ (k * n) * Real.log H := by
            rw [div_pow, mul_div_cancel₀ _ (pow_ne_zero (k * n) hn_pos.ne')]
        _ ≤ (n : ℝ) ^ (k * n) * (H / n) ^ (k * n) * (2 * Real.log (H / n)) := by
            gcongr
            linarith
        _ = 2 * (n : ℝ) ^ (k * n) * ((H / n) ^ (k * n) * Real.log (H / n)) := by ring
    have hcomp : (fun H : ℝ ↦ (H / n) ^ (k * n) * Real.log (H / n)) =O[Filter.atTop]
        fun H ↦ (fixedRankIntCount n k (H / n) : ℝ) :=
      (PaperLib.Diophantine.mul_log_isBigO_fixedRankIntCount hk hkn).comp_tendsto
        (Filter.Tendsto.atTop_div_const hn_pos tendsto_id)
    have hle2 : (fun H : ℝ ↦ (fixedRankIntCount n k (H / n) : ℝ)) =O[Filter.atTop]
        fun H ↦ (fixedRankIntL2Count n k H : ℝ) := by
      refine IsBigO.of_bound 1 ?_
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with H hH
      rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _),
        one_mul]
      have hbd := fixedRankIntCount_le_fixedRankIntL2Count_mul (n := n) (k := k)
        (div_nonneg hH hn_pos.le)
      rw [mul_div_cancel₀ H hn_pos.ne'] at hbd
      exact_mod_cast hbd
    exact hscale.trans (hcomp.trans hle2)
  exact ⟨hupper, hlower⟩

/-- For integers `1 ≤ k < n`, the number `Matrix.fixedRankIntCount n k H` of `n × n` integer
matrices of rational rank `k` with supremum norm at most `H` has asymptotic order
`Θ(H ^ (k * n) * Real.log H)` as `H → ∞`. -/
theorem fixedRankIntCount_isTheta {n k : ℕ} (hk : 1 ≤ k) (hkn : k < n) :
    (fun H : ℝ ↦ (fixedRankIntCount n k H : ℝ)) =Θ[Filter.atTop]
      fun H ↦ H ^ (k * n) * Real.log H :=
  ⟨PaperLib.Diophantine.fixedRankIntCount_isBigO hk hkn,
    PaperLib.Diophantine.mul_log_isBigO_fixedRankIntCount hk hkn⟩

end Matrix
