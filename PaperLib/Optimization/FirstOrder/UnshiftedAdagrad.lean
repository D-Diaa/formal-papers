module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Real.Sqrt

import Mathlib.Tactic.Linarith

/-!
# Unshifted AdaGrad-Norm Square-Root Summation Bound

Discrete scalar inequality for unshifted AdaGrad-Norm denominators under the totalized convention
`0 / Real.sqrt 0 = 0`:

- `Optimization.sum_range_div_sqrt_partialSum_le_of_lt`: for any sequence `a : ℕ → ℝ` that is
  nonnegative on `{i | i < T}`,
  `∑ i ∈ Finset.range T, a i / √(∑ j ∈ Finset.range (i + 1), a j) ≤ 2 * √(∑ j ∈ Finset.range T,
  a j)`.
- `Optimization.sum_range_div_sqrt_partialSum_le`: corollary for globally nonnegative `a : ℕ → ℝ`.

## Main declarations

- `Optimization.sum_range_div_sqrt_partialSum_le_of_lt`.
- `Optimization.sum_range_div_sqrt_partialSum_le`.
-/

public section

namespace Optimization

section UnshiftedAdagrad

private lemma div_sqrt_le_two_mul_sqrt_sub_zeroShift {u v : ℝ} (hu : 0 ≤ u) (hv : 0 < v)
    (huv : u ≤ v) :
    (v - u) / Real.sqrt v ≤ 2 * (Real.sqrt v - Real.sqrt u) := by
  have hsqrt_v_pos : 0 < Real.sqrt v := Real.sqrt_pos.mpr hv
  have hsqrt_u_le : Real.sqrt u ≤ Real.sqrt v := Real.sqrt_le_sqrt huv
  rw [div_le_iff₀ hsqrt_v_pos]
  have hdiff : v - u = (Real.sqrt v - Real.sqrt u) * (Real.sqrt v + Real.sqrt u) := by
    nlinarith [Real.sq_sqrt hu, Real.sq_sqrt hv.le]
  have hsub_nonneg : 0 ≤ Real.sqrt v - Real.sqrt u := sub_nonneg.mpr hsqrt_u_le
  nlinarith

/-- Unshifted AdaGrad-Norm square-root cumulative sum bound over `Finset.range T`, requiring
nonnegativity only on the active summation range `i < T` (with Lean's totalized `0 / 0 = 0` when
partial sums vanish):
`∑ i ∈ Finset.range T, a i / √(∑ j ∈ Finset.range (i + 1), a j) ≤
2 * √(∑ j ∈ Finset.range T, a j)`. -/
theorem sum_range_div_sqrt_partialSum_le_of_lt {a : ℕ → ℝ} {T : ℕ} (ha : ∀ i < T, 0 ≤ a i) :
    ∑ i ∈ Finset.range T, a i / Real.sqrt (∑ j ∈ Finset.range (i + 1), a j) ≤
      2 * Real.sqrt (∑ j ∈ Finset.range T, a j) := by
  induction T with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    set S_k : ℝ := ∑ j ∈ Finset.range k, a j
    have hSk : 0 ≤ S_k :=
      Finset.sum_nonneg fun j hj ↦ ha j (Nat.lt_succ_of_lt (Finset.mem_range.mp hj))
    have hak : 0 ≤ a k := ha k (Nat.lt_succ_self k)
    have ih' := ih fun i hi ↦ ha i (Nat.lt_succ_of_lt hi)
    rcases eq_or_lt_of_le (add_nonneg hSk hak) with hzero | hpos
    · have ha0 : a k = 0 := by linarith
      rw [← hzero, ha0, Real.sqrt_zero, zero_div, add_zero, mul_zero]
      have hSk0 : S_k = 0 := by linarith
      simpa only [hSk0, Real.sqrt_zero, mul_zero] using ih'
    · have hstep := div_sqrt_le_two_mul_sqrt_sub_zeroShift hSk hpos (by linarith)
      rw [add_sub_cancel_left] at hstep
      linarith

/-- Unshifted AdaGrad-Norm square-root cumulative sum bound over `Finset.range T`: for any
nonnegative sequence `a : ℕ → ℝ` (with Lean's totalized `0 / 0 = 0` when partial sums vanish),
`∑ i ∈ Finset.range T, a i / √(∑ j ∈ Finset.range (i + 1), a j) ≤
2 * √(∑ j ∈ Finset.range T, a j)`. -/
theorem sum_range_div_sqrt_partialSum_le {a : ℕ → ℝ} (ha : ∀ i, 0 ≤ a i) (T : ℕ) :
    ∑ i ∈ Finset.range T, a i / Real.sqrt (∑ j ∈ Finset.range (i + 1), a j) ≤
      2 * Real.sqrt (∑ j ∈ Finset.range T, a j) :=
  sum_range_div_sqrt_partialSum_le_of_lt fun i _ ↦ ha i

end UnshiftedAdagrad

end Optimization
