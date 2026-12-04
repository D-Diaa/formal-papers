module

public import PaperLib.NumericalAnalysis.FiniteDifference.StaggeredMesh.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Integral Taylor Remainders and Arbitrary-Order Consistency of Staggered Operators

This module establishes explicit interval-integral remainder formulas and sharp $O(h^2)$ pointwise
consistency estimates under standard Lean axioms for staggered averages, staggered central
differences, and arbitrary iterated compositions $(A_h)^m (D_h)^n u$:

1. **Integral Taylor remainders** (`PaperLib.NumericalAnalysis.staggeredDiff_eq_intervalIntegral`,
   `PaperLib.NumericalAnalysis.staggeredAvg_sub_eq_intervalIntegral`,
   `PaperLib.NumericalAnalysis.staggeredDiff_sub_deriv_eq_intervalIntegral`).
2. **One-step stability and error bounds** (`PaperLib.NumericalAnalysis.abs_staggeredAvg_le`,
   `PaperLib.NumericalAnalysis.abs_staggeredDiff_le`,
   `PaperLib.NumericalAnalysis.abs_staggeredAvg_sub_le`,
   `PaperLib.NumericalAnalysis.abs_staggeredDiff_sub_deriv_le`) with sharp constants $1/8$ and
   $1/24$, attained on $y \mapsto y^2$ and $y \mapsto y^3$.
3. **Arbitrary-order iterated bounds and consistency**:
   `PaperLib.NumericalAnalysis.abs_staggeredAvg_iterate_le`,
   `PaperLib.NumericalAnalysis.abs_staggeredDiff_iterate_le`,
   `PaperLib.NumericalAnalysis.abs_staggeredAvg_iterate_sub_le`,
   `PaperLib.NumericalAnalysis.abs_staggeredDiff_iterate_sub_iteratedDeriv_le`,
   `PaperLib.NumericalAnalysis.abs_staggeredAvg_iterate_staggeredDiff_iterate_sub_iteratedDeriv_le`

## Main results

* `PaperLib.NumericalAnalysis.staggeredDiff_eq_intervalIntegral`,
  `PaperLib.NumericalAnalysis.staggeredAvg_sub_eq_intervalIntegral`,
  `PaperLib.NumericalAnalysis.staggeredDiff_sub_deriv_eq_intervalIntegral`.
* `PaperLib.NumericalAnalysis.abs_staggeredAvg_le`,
  `PaperLib.NumericalAnalysis.abs_staggeredDiff_le`,
  `PaperLib.NumericalAnalysis.abs_staggeredAvg_sub_le`,
  `PaperLib.NumericalAnalysis.abs_staggeredDiff_sub_deriv_le`.
* `PaperLib.NumericalAnalysis.abs_staggeredAvg_iterate_le`,
  `PaperLib.NumericalAnalysis.abs_staggeredDiff_iterate_le`,
  `PaperLib.NumericalAnalysis.abs_staggeredAvg_iterate_sub_le`,
  `PaperLib.NumericalAnalysis.abs_staggeredDiff_iterate_sub_iteratedDeriv_le`,
  `PaperLib.NumericalAnalysis.abs_staggeredAvg_iterate_staggeredDiff_iterate_sub_iteratedDeriv_le`
* `PaperLib.NumericalAnalysis.staggeredAvg_sq_zero`,
  `PaperLib.NumericalAnalysis.staggeredDiff_cube_zero`.

## References

* R. J. LeVeque, *Finite Difference Methods for Ordinary and Partial Differential Equations*,
  SIAM, 2007, doi:10.1137/1.9780898717839.
* B. Gustafsson, H.-O. Kreiss, and J. Oliger, *Time-Dependent Problems and Difference Methods*,
  2nd ed., Wiley, 2013, doi:10.1002/9781118548448.
-/

public section

open MeasureTheory Set NumericalAnalysis
open scoped Interval

namespace PaperLib.NumericalAnalysis

section IntegralRemainders

private theorem contDiff_shiftScale {n : ℕ} {u : ℝ → ℝ} (hu : ContDiff ℝ n u) (x c : ℝ) :
    ContDiff ℝ n (fun σ : ℝ ↦ u (x + σ * c)) :=
  hu.comp (contDiff_const.add (contDiff_id.mul contDiff_const))

private theorem iteratedDeriv_add_nat (m n : ℕ) (u : ℝ → ℝ) :
    iteratedDeriv m (iteratedDeriv n u) = iteratedDeriv (m + n) u := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [iteratedDeriv_succ, ih, ← iteratedDeriv_succ, Nat.succ_add]

private theorem contDiff_iteratedDeriv {k n : ℕ} {u : ℝ → ℝ}
    (hu : ContDiff ℝ (n + k : ℕ) u) : ContDiff ℝ k (iteratedDeriv n u) := by
  rw [contDiff_nat_iff_iteratedDeriv]
  refine ⟨fun m hm ↦ ?_, fun m hm ↦ ?_⟩
  · rw [iteratedDeriv_add_nat]
    exact hu.continuous_iteratedDeriv (m + n) (by exact_mod_cast (by omega : m + n ≤ n + k))
  · rw [iteratedDeriv_add_nat]
    exact hu.differentiable_iteratedDeriv (m + n) (by exact_mod_cast (by omega : m + n < n + k))

private theorem iteratedDeriv_shiftScale {k : ℕ} {u : ℝ → ℝ} (hu : ContDiff ℝ k u)
    (x c σ : ℝ) :
    iteratedDeriv k (fun t : ℝ ↦ u (x + t * c)) σ = c ^ k * iteratedDeriv k u (x + σ * c) := by
  have hrew : (fun t : ℝ ↦ u (x + t * c)) = fun t ↦ (fun z ↦ u (x + z)) (c * t) := by
    ext t; simp [mul_comm]
  rw [hrew]
  have htrans : ContDiff ℝ k (fun z : ℝ ↦ u (x + z)) := hu.comp (contDiff_const.add contDiff_id)
  rw [iteratedDeriv_comp_const_mul htrans c, iteratedDeriv_comp_const_add]
  simp [mul_comm]

private theorem iteratedDerivWithin_uIcc_shiftScale {k : ℕ} {u : ℝ → ℝ} (hu : ContDiff ℝ k u)
    (x c : ℝ) {σ : ℝ} (hσ : σ ∈ Icc (0 : ℝ) 1) :
    iteratedDerivWithin k (fun t : ℝ ↦ u (x + t * c)) [[(0 : ℝ), 1]] σ =
      c ^ k * iteratedDeriv k u (x + σ * c) := by
  rw [uIcc_of_le zero_le_one,
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one)
      ((contDiff_shiftScale hu x c).contDiffAt) hσ,
    iteratedDeriv_shiftScale hu x c σ]

private theorem shiftScale_taylorWithinEval_one {u : ℝ → ℝ} (hu : ContDiff ℝ 1 u) (x c : ℝ) :
    taylorWithinEval (fun t : ℝ ↦ u (x + t * c)) 1 [[(0 : ℝ), 1]] 0 1 =
      u x + c * deriv u x := by
  rw [taylorWithinEval_succ, taylor_within_zero_eval]
  have h1 : iteratedDerivWithin 1 (fun t : ℝ ↦ u (x + t * c)) [[(0 : ℝ), 1]] 0 =
      c * deriv u x := by
    simpa [iteratedDeriv_one] using
      iteratedDerivWithin_uIcc_shiftScale hu x c (left_mem_Icc.mpr zero_le_one)
  rw [h1]
  simp

private theorem shiftScale_taylorWithinEval_two {u : ℝ → ℝ} (hu : ContDiff ℝ 2 u) (x c : ℝ) :
    taylorWithinEval (fun t : ℝ ↦ u (x + t * c)) 2 [[(0 : ℝ), 1]] 0 1 =
      u x + c * deriv u x + (c ^ 2 / 2) * iteratedDeriv 2 u x := by
  rw [taylorWithinEval_succ, shiftScale_taylorWithinEval_one hu.of_succ x c]
  have h2 : iteratedDerivWithin 2 (fun t : ℝ ↦ u (x + t * c)) [[(0 : ℝ), 1]] 0 =
      c ^ 2 * iteratedDeriv 2 u x := by
    simpa using iteratedDerivWithin_uIcc_shiftScale hu x c (left_mem_Icc.mpr zero_le_one)
  rw [h2]
  simp only [Nat.factorial_one, Nat.cast_one, mul_one, sub_zero, one_pow, smul_eq_mul]
  ring

private theorem intervalIntegrable_shiftScale_deriv {k : ℕ} {u : ℝ → ℝ} (hu : ContDiff ℝ k u)
    (w : ℝ → ℝ) (hw : Continuous w) (x c : ℝ) :
    IntervalIntegrable (fun σ : ℝ ↦ w σ * iteratedDeriv k u (x + σ * c)) volume 0 1 :=
  (hw.mul ((hu.continuous_iteratedDeriv k le_rfl).comp
    (continuous_const.add (continuous_id.mul continuous_const)))).intervalIntegrable 0 1

private theorem shiftScale_taylor_integral_remainder {k : ℕ} {u : ℝ → ℝ}
    (hu : ContDiff ℝ (k + 1 : ℕ) u) (x c : ℝ) :
    u (x + c) - taylorWithinEval (fun t : ℝ ↦ u (x + t * c)) k [[(0 : ℝ), 1]] 0 1 =
      (c ^ (k + 1) / (Nat.factorial k : ℝ)) *
        ∫ σ in (0 : ℝ)..1, (1 - σ) ^ k * iteratedDeriv (k + 1) u (x + σ * c) := by
  have hrem := taylor_integral_remainder (n := k) (x₀ := (0 : ℝ)) (x := 1)
    ((contDiff_shiftScale hu x c).contDiffOn)
  have hint : ∫ σ in (0 : ℝ)..1, ((1 - σ) ^ k / (Nat.factorial k : ℝ)) •
        iteratedDerivWithin (k + 1) (fun t ↦ u (x + t * c)) [[(0 : ℝ), 1]] σ =
      (c ^ (k + 1) / (Nat.factorial k : ℝ)) *
        ∫ σ in (0 : ℝ)..1, (1 - σ) ^ k * iteratedDeriv (k + 1) u (x + σ * c) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun σ hσ ↦ ?_
    rw [uIcc_of_le zero_le_one] at hσ
    rw [iteratedDerivWithin_uIcc_shiftScale hu x c hσ, smul_eq_mul]
    ring
  rw [hint] at hrem
  simpa using hrem

private theorem integral_add_shiftScale {k : ℕ} {u : ℝ → ℝ} (hu : ContDiff ℝ k u)
    (w : ℝ → ℝ) (hw : Continuous w) (x c : ℝ) :
    ∫ σ in (0 : ℝ)..1, w σ * (iteratedDeriv k u (x + σ * c) + iteratedDeriv k u (x - σ * c)) =
      (∫ σ in (0 : ℝ)..1, w σ * iteratedDeriv k u (x + σ * c)) +
        (∫ σ in (0 : ℝ)..1, w σ * iteratedDeriv k u (x - σ * c)) := by
  rw [show (fun σ : ℝ ↦ w σ * (iteratedDeriv k u (x + σ * c) + iteratedDeriv k u (x - σ * c))) =
    fun σ ↦ w σ * iteratedDeriv k u (x + σ * c) + w σ * iteratedDeriv k u (x - σ * c) by
      ext σ; ring]
  apply intervalIntegral.integral_add
  · exact intervalIntegrable_shiftScale_deriv hu w hw x c
  · simpa [sub_eq_add_neg, mul_neg] using intervalIntegrable_shiftScale_deriv hu w hw x (-c)

/-- Mean-value integral representation for `staggeredDiff`:
$D_h u(x) = \frac{1}{2} \int_0^1 \bigl(u'(x + \sigma h/2) + u'(x - \sigma h/2)\bigr)\,d\sigma$. -/
theorem staggeredDiff_eq_intervalIntegral {h : ℝ} (hh : h ≠ 0) {u : ℝ → ℝ} (hu : ContDiff ℝ 1 u)
    (x : ℝ) :
    staggeredDiff h u x =
      (1 / 2 : ℝ) * ∫ σ in (0 : ℝ)..1,
        (deriv u (x + σ * (h / 2)) + deriv u (x - σ * (h / 2))) := by
  have hp := shiftScale_taylor_integral_remainder (k := 0) (by simpa using hu) x (h / 2)
  have hm := shiftScale_taylor_integral_remainder (k := 0) (by simpa using hu) x (-(h / 2))
  simp only [taylor_within_zero_eval, zero_mul, add_zero, zero_add, pow_one, Nat.factorial_zero,
    Nat.cast_one, div_one, pow_zero, one_mul, iteratedDeriv_one, ← sub_eq_add_neg, sub_zero,
    mul_neg] at hp hm
  have hint_add := integral_add_shiftScale hu (fun _ ↦ 1) continuous_const x (h / 2)
  simp only [iteratedDeriv_one, one_mul] at hint_add
  have hsub : u (x + h / 2) - u (x - h / 2) =
      (h / 2) * ((∫ σ in (0 : ℝ)..1, deriv u (x + σ * (h / 2))) +
        (∫ σ in (0 : ℝ)..1, deriv u (x - σ * (h / 2)))) := by
    linarith
  rw [staggeredDiff_apply, hsub, hint_add]
  field_simp [hh]

/-- Exact integral Taylor remainder for `staggeredAvg`:
$A_h u(x) - u(x) = \frac{h^2}{8} \int_0^1 (1 - \sigma) \bigl(u''(x + \sigma h/2) +
u''(x - \sigma h/2)\bigr)\,d\sigma$. -/
theorem staggeredAvg_sub_eq_intervalIntegral (h : ℝ) {u : ℝ → ℝ} (hu : ContDiff ℝ 2 u) (x : ℝ) :
    staggeredAvg h u x - u x =
      (h ^ 2 / 8) * ∫ σ in (0 : ℝ)..1, (1 - σ) *
        (iteratedDeriv 2 u (x + σ * (h / 2)) + iteratedDeriv 2 u (x - σ * (h / 2))) := by
  have hp := shiftScale_taylor_integral_remainder (k := 1) hu x (h / 2)
  have hm := shiftScale_taylor_integral_remainder (k := 1) hu x (-(h / 2))
  rw [shiftScale_taylorWithinEval_one hu.of_succ x (h / 2)] at hp
  rw [shiftScale_taylorWithinEval_one hu.of_succ x (-(h / 2))] at hm
  simp only [Nat.factorial_one, Nat.cast_one, div_one, pow_one, ← sub_eq_add_neg, neg_mul,
    mul_neg] at hp hm
  have hint_add := integral_add_shiftScale hu (fun σ ↦ 1 - σ) (by fun_prop) x (h / 2)
  rw [staggeredAvg_apply, hint_add]
  linarith

/-- Exact integral Taylor remainder for `staggeredDiff`:
$D_h u(x) - u'(x) = \frac{h^2}{16} \int_0^1 (1 - \sigma)^2 \bigl(u^{(3)}(x + \sigma h/2) +
u^{(3)}(x - \sigma h/2)\bigr)\,d\sigma$. -/
theorem staggeredDiff_sub_deriv_eq_intervalIntegral {h : ℝ} (hh : h ≠ 0) {u : ℝ → ℝ}
    (hu : ContDiff ℝ 3 u) (x : ℝ) :
    staggeredDiff h u x - deriv u x =
      (h ^ 2 / 16) * ∫ σ in (0 : ℝ)..1, (1 - σ) ^ 2 *
        (iteratedDeriv 3 u (x + σ * (h / 2)) + iteratedDeriv 3 u (x - σ * (h / 2))) := by
  have hp := shiftScale_taylor_integral_remainder (k := 2) hu x (h / 2)
  have hm := shiftScale_taylor_integral_remainder (k := 2) hu x (-(h / 2))
  rw [shiftScale_taylorWithinEval_two hu.of_succ x (h / 2)] at hp
  rw [shiftScale_taylorWithinEval_two hu.of_succ x (-(h / 2))] at hm
  simp only [Nat.factorial_two, Nat.cast_ofNat, ← sub_eq_add_neg, neg_mul, neg_sq, mul_neg]
    at hp hm
  have hint_add := integral_add_shiftScale hu (fun σ ↦ (1 - σ) ^ 2) (by fun_prop) x (h / 2)
  have hdiff : u (x + h / 2) - u (x - h / 2) - h * deriv u x =
      (h ^ 3 / 16) * ∫ σ in (0 : ℝ)..1, (1 - σ) ^ 2 *
        (iteratedDeriv 3 u (x + σ * (h / 2)) + iteratedDeriv 3 u (x - σ * (h / 2))) := by
    rw [hint_add]
    have hpow : (-(h / 2)) ^ 3 = -(h ^ 3 / 8) := by ring
    rw [hpow] at hm
    linarith
  rw [staggeredDiff_apply]
  have hdiv : (u (x + h / 2) - u (x - h / 2)) / h - deriv u x =
      (u (x + h / 2) - u (x - h / 2) - h * deriv u x) / h := by
    field_simp [hh]
  rw [hdiv, hdiff]
  field_simp [hh]

end IntegralRemainders

section UniformErrorBounds

private theorem add_shift_mem_Icc {x h σ r : ℝ} (hr : 0 ≤ r) (hσ : σ ∈ Icc (0 : ℝ) 1) :
    x + σ * (h / 2) ∈ Icc (x - (r + |h| / 2)) (x + (r + |h| / 2)) := by
  have hbound : |σ * (h / 2)| ≤ |h| / 2 := by
    rw [abs_mul, abs_of_nonneg hσ.1, abs_div, show |(2 : ℝ)| = 2 by norm_num]
    exact mul_le_of_le_one_left (by positivity) hσ.2
  have hpair := abs_le.mp hbound
  exact ⟨by linarith [hpair.1], by linarith [hpair.2]⟩

private theorem sub_shift_mem_Icc {x h σ r : ℝ} (hr : 0 ≤ r) (hσ : σ ∈ Icc (0 : ℝ) 1) :
    x - σ * (h / 2) ∈ Icc (x - (r + |h| / 2)) (x + (r + |h| / 2)) := by
  have hmem := add_shift_mem_Icc (h := -h) (x := x) (σ := σ) (r := r) hr hσ
  simpa [abs_neg, neg_div, mul_neg, sub_eq_add_neg] using hmem

private theorem Icc_shift_subset {x y h R : ℝ} (hy : y ∈ Icc (x - R) (x + R)) :
    Icc (y - |h| / 2) (y + |h| / 2) ⊆ Icc (x - (R + |h| / 2)) (x + (R + |h| / 2)) :=
  fun _ hz ↦ ⟨by linarith [hy.1, hz.1], by linarith [hy.2, hz.2]⟩

private theorem integral_one_sub_pow (k : ℕ) :
    ∫ σ in (0 : ℝ)..1, (1 - σ) ^ k = 1 / ((k : ℝ) + 1) := by
  have hd : ∀ σ ∈ [[(0 : ℝ), 1]],
      HasDerivAt (fun t : ℝ ↦ -(1 - t) ^ (k + 1) / ((k : ℝ) + 1)) ((1 - σ) ^ k) σ := by
    intro σ _
    have hsub : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) σ := by
      simpa using (hasDerivAt_id σ).const_sub 1
    convert ((HasDerivAt.pow hsub (k + 1)).neg.div_const ((k : ℝ) + 1)) using 1
    have hk : (k : ℝ) + 1 ≠ 0 := by positivity
    rw [Nat.add_sub_cancel]
    push_cast
    field_simp [hk]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous fun t : ℝ ↦ (1 - t) ^ k).intervalIntegrable 0 1)]
  simp only [sub_self, ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false, not_false_eq_true,
    zero_pow, neg_zero, zero_div, sub_zero, one_pow, zero_sub, one_div]
  ring

private theorem weighted_symm_integral_le {w g : ℝ → ℝ} (hw : Continuous w)
    (hw0 : ∀ σ ∈ Icc (0 : ℝ) 1, 0 ≤ w σ) {x h M : ℝ}
    (hM : ∀ y ∈ Icc (x - |h| / 2) (x + |h| / 2), |g y| ≤ M) :
    |∫ σ in (0 : ℝ)..1, w σ * (g (x + σ * (h / 2)) + g (x - σ * (h / 2)))| ≤
      (∫ σ in (0 : ℝ)..1, w σ) * (2 * M) := by
  have hint_le : |∫ σ in (0 : ℝ)..1, w σ * (g (x + σ * (h / 2)) + g (x - σ * (h / 2)))| ≤
      ∫ σ in (0 : ℝ)..1, w σ * (2 * M) := by
    rw [← Real.norm_eq_abs]
    refine intervalIntegral.norm_integral_le_of_norm_le zero_le_one ?_
      ((hw.mul continuous_const).intervalIntegrable 0 1)
    filter_upwards with σ hσ
    have hσ' : σ ∈ Icc (0 : ℝ) 1 := ⟨hσ.1.le, hσ.2⟩
    have hp : |g (x + σ * (h / 2))| ≤ M :=
      hM _ (by convert add_shift_mem_Icc (x := x) (h := h) le_rfl hσ' using 2 <;> ring)
    have hm : |g (x - σ * (h / 2))| ≤ M :=
      hM _ (by convert sub_shift_mem_Icc (x := x) (h := h) le_rfl hσ' using 2 <;> ring)
    have hwσ : 0 ≤ w σ := hw0 σ hσ'
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hwσ]
    exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (by linarith)) hwσ
  rwa [intervalIntegral.integral_mul_const] at hint_le

/-- Pointwise stability bound for `staggeredAvg`: $|A_h u(x)| \le M$ whenever $|u| \le M$ on
$[x - |h|/2, x + |h|/2]$. -/
theorem abs_staggeredAvg_le {h : ℝ} {u : ℝ → ℝ} {x M : ℝ}
    (hM : ∀ y ∈ Icc (x - |h| / 2) (x + |h| / 2), |u y| ≤ M) :
    |staggeredAvg h u x| ≤ M := by
  have hp : |u (x + h / 2)| ≤ M :=
    hM (x + h / 2) ⟨by linarith [neg_le_abs h], by linarith [le_abs_self h]⟩
  have hm : |u (x - h / 2)| ≤ M :=
    hM (x - h / 2) ⟨by linarith [le_abs_self h], by linarith [neg_le_abs h]⟩
  rw [staggeredAvg_apply, abs_div, show |(2 : ℝ)| = 2 by norm_num]
  exact div_le_of_le_mul₀ (by norm_num) (by linarith [abs_nonneg (u (x + h / 2)), hp])
    ((abs_add_le _ _).trans (by linarith))

/-- Pointwise stability bound for `staggeredDiff`: $|D_h u(x)| \le M$ whenever $h \ne 0$,
$u \in C^1$, and $|u'| \le M$ on $[x - |h|/2, x + |h|/2]$. -/
theorem abs_staggeredDiff_le {h : ℝ} (hh : h ≠ 0) {u : ℝ → ℝ} (hu : ContDiff ℝ 1 u) {x M : ℝ}
    (hM : ∀ y ∈ Icc (x - |h| / 2) (x + |h| / 2), |deriv u y| ≤ M) :
    |staggeredDiff h u x| ≤ M := by
  rw [staggeredDiff_eq_intervalIntegral hh hu x, abs_mul,
    show |(1 / 2 : ℝ)| = 1 / 2 by norm_num]
  have hw := weighted_symm_integral_le (w := fun _ : ℝ ↦ 1) (g := deriv u) continuous_const
    (fun _ _ ↦ zero_le_one) hM
  simp only [one_mul, intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hw
  nlinarith

/-- Sharp second-order consistency bound for `staggeredAvg`:
$|A_h u(x) - u(x)| \le \frac{h^2}{8} M$ whenever $u \in C^2$ and $|u''| \le M$ on
$[x - |h|/2, x + |h|/2]$. -/
theorem abs_staggeredAvg_sub_le (h : ℝ) {u : ℝ → ℝ} (hu : ContDiff ℝ 2 u) {x M : ℝ}
    (hM : ∀ y ∈ Icc (x - |h| / 2) (x + |h| / 2), |iteratedDeriv 2 u y| ≤ M) :
    |staggeredAvg h u x - u x| ≤ (h ^ 2 / 8) * M := by
  rw [staggeredAvg_sub_eq_intervalIntegral h hu x, abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ h ^ 2 / 8)]
  have hw := weighted_symm_integral_le (w := fun σ : ℝ ↦ 1 - σ) (g := iteratedDeriv 2 u)
    (by fun_prop) (fun _ hσ ↦ sub_nonneg.mpr hσ.2) hM
  have hint1 : ∫ σ in (0 : ℝ)..1, (1 - σ) = 1 / 2 := by
    simpa using (integral_one_sub_pow 1).trans (by norm_num)
  rw [hint1] at hw
  have hmul : (1 / 2 : ℝ) * (2 * M) = M := by ring
  rw [hmul] at hw
  exact mul_le_mul_of_nonneg_left hw (by positivity)

/-- Sharp second-order consistency bound for `staggeredDiff`:
$|D_h u(x) - u'(x)| \le \frac{h^2}{24} M$ whenever $h \ne 0$, $u \in C^3$, and $|u^{(3)}| \le M$ on
$[x - |h|/2, x + |h|/2]$. -/
theorem abs_staggeredDiff_sub_deriv_le {h : ℝ} (hh : h ≠ 0) {u : ℝ → ℝ} (hu : ContDiff ℝ 3 u)
    {x M : ℝ} (hM : ∀ y ∈ Icc (x - |h| / 2) (x + |h| / 2), |iteratedDeriv 3 u y| ≤ M) :
    |staggeredDiff h u x - deriv u x| ≤ (h ^ 2 / 24) * M := by
  rw [staggeredDiff_sub_deriv_eq_intervalIntegral hh hu x, abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ h ^ 2 / 16)]
  have hw := weighted_symm_integral_le (w := fun σ : ℝ ↦ (1 - σ) ^ 2) (g := iteratedDeriv 3 u)
    (by fun_prop) (fun _ _ ↦ sq_nonneg _) hM
  have hint2 : ∫ σ in (0 : ℝ)..1, (1 - σ) ^ 2 = 1 / 3 := by
    simpa using (integral_one_sub_pow 2).trans (by norm_num)
  rw [hint2] at hw
  nlinarith [show (0 : ℝ) ≤ h ^ 2 from sq_nonneg h]

/-- Iterated stability bound for `staggeredAvg`: $|A_h^m u(x)| \le M$ whenever $|u| \le M$ on
$[x - m|h|/2, x + m|h|/2]$. -/
theorem abs_staggeredAvg_iterate_le (m : ℕ) (h : ℝ) {u : ℝ → ℝ} {x M : ℝ}
    (hM : ∀ y ∈ Icc (x - (m : ℝ) * |h| / 2) (x + (m : ℝ) * |h| / 2), |u y| ≤ M) :
    |(staggeredAvg h)^[m] u x| ≤ M := by
  induction m generalizing u with
  | zero => exact hM x ⟨by simp, by simp⟩
  | succ m ih =>
    rw [Function.iterate_succ_apply]
    refine ih fun y hy ↦ abs_staggeredAvg_le fun z hz ↦ hM z ?_
    convert Icc_shift_subset hy hz using 2 <;> push_cast <;> ring

/-- Iterated stability bound for `staggeredDiff`: $|D_h^n u(x)| \le M$ whenever $h \ne 0$,
$u \in C^n$, and $|u^{(n)}| \le M$ on $[x - n|h|/2, x + n|h|/2]$. -/
theorem abs_staggeredDiff_iterate_le {n : ℕ} {h : ℝ} (hh : h ≠ 0) {u : ℝ → ℝ}
    (hu : ContDiff ℝ n u) {x M : ℝ}
    (hM : ∀ y ∈ Icc (x - (n : ℝ) * |h| / 2) (x + (n : ℝ) * |h| / 2),
      |iteratedDeriv n u y| ≤ M) :
    |(staggeredDiff h)^[n] u x| ≤ M := by
  induction n generalizing u with
  | zero => exact hM x ⟨by simp, by simp⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    have hcd : ContDiff ℝ n (staggeredDiff h u) := contDiff_staggeredDiff h hu.of_succ
    refine ih hcd fun y hy ↦ ?_
    rw [iteratedDeriv_staggeredDiff n h hu.of_succ]
    have hud1 : ContDiff ℝ 1 (iteratedDeriv n u) :=
      contDiff_iteratedDeriv (by simpa [add_comm] using hu)
    refine abs_staggeredDiff_le hh hud1 fun z hz ↦ ?_
    rw [← iteratedDeriv_succ]
    exact hM z (by convert Icc_shift_subset hy hz using 2 <;> push_cast <;> ring)

/-- Iterated consistency bound for `staggeredAvg`:
$|A_h^m u(x) - u(x)| \le m \frac{h^2}{8} M$ whenever $u \in C^2$ and $|u''| \le M$ on
$[x - m|h|/2, x + m|h|/2]$. -/
theorem abs_staggeredAvg_iterate_sub_le (m : ℕ) (h : ℝ) {u : ℝ → ℝ} (hu : ContDiff ℝ 2 u)
    {x M : ℝ} (hM : ∀ y ∈ Icc (x - (m : ℝ) * |h| / 2) (x + (m : ℝ) * |h| / 2),
      |iteratedDeriv 2 u y| ≤ M) :
    |(staggeredAvg h)^[m] u x - u x| ≤ (m : ℝ) * (h ^ 2 / 8) * M := by
  induction m generalizing u with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply]
    have hlin : (staggeredAvg h)^[m] (staggeredAvg h u) x - u x =
        ((staggeredAvg h)^[m] (fun y ↦ staggeredAvg h u y - u y) x) +
          ((staggeredAvg h)^[m] u x - u x) := by
      rw [staggeredAvg_iterate_sub m h (staggeredAvg h u) u]; ring
    rw [hlin]
    have h1 : |(staggeredAvg h)^[m] (fun y ↦ staggeredAvg h u y - u y) x| ≤ (h ^ 2 / 8) * M := by
      refine abs_staggeredAvg_iterate_le m h fun y hy ↦ abs_staggeredAvg_sub_le h hu fun z hz ↦ ?_
      exact hM z (by convert Icc_shift_subset hy hz using 2 <;> push_cast <;> ring)
    have hstep : ((m + 1 : ℕ) : ℝ) * |h| / 2 = (m : ℝ) * |h| / 2 + |h| / 2 := by
      push_cast; ring
    have h2 : |(staggeredAvg h)^[m] u x - u x| ≤ (m : ℝ) * (h ^ 2 / 8) * M := by
      refine ih hu fun y hy ↦ hM y ⟨?_, ?_⟩
      · linarith [hy.1, abs_nonneg h, hstep]
      · linarith [hy.2, abs_nonneg h, hstep]
    calc |(staggeredAvg h)^[m] (fun y ↦ staggeredAvg h u y - u y) x +
          ((staggeredAvg h)^[m] u x - u x)|
        ≤ |(staggeredAvg h)^[m] (fun y ↦ staggeredAvg h u y - u y) x| +
            |(staggeredAvg h)^[m] u x - u x| := abs_add_le _ _
      _ ≤ (h ^ 2 / 8) * M + (m : ℝ) * (h ^ 2 / 8) * M := add_le_add h1 h2
      _ = ((m + 1 : ℕ) : ℝ) * (h ^ 2 / 8) * M := by push_cast; ring

/-- Iterated consistency bound for `staggeredDiff`:
$|D_h^n u(x) - u^{(n)}(x)| \le n \frac{h^2}{24} M$ whenever $h \ne 0$, $u \in C^{n+2}$, and
$|u^{(n+2)}| \le M$ on $[x - n|h|/2, x + n|h|/2]$. -/
theorem abs_staggeredDiff_iterate_sub_iteratedDeriv_le {n : ℕ} {h : ℝ} (hh : h ≠ 0) {u : ℝ → ℝ}
    (hu : ContDiff ℝ (n + 2 : ℕ) u) {x M : ℝ}
    (hM : ∀ y ∈ Icc (x - (n : ℝ) * |h| / 2) (x + (n : ℝ) * |h| / 2),
      |iteratedDeriv (n + 2) u y| ≤ M) :
    |(staggeredDiff h)^[n] u x - iteratedDeriv n u x| ≤ (n : ℝ) * (h ^ 2 / 24) * M := by
  induction n generalizing u with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply, iteratedDeriv_succ']
    have hlin : (staggeredDiff h)^[n] (staggeredDiff h u) x - iteratedDeriv n (deriv u) x =
        ((staggeredDiff h)^[n] (fun y ↦ staggeredDiff h u y - deriv u y) x) +
          ((staggeredDiff h)^[n] (deriv u) x - iteratedDeriv n (deriv u) x) := by
      rw [staggeredDiff_iterate_sub n h (staggeredDiff h u) (deriv u)]; ring
    rw [hlin]
    have hu1 : ContDiff ℝ (n + 2 : ℕ) (deriv u) := by
      have hu' : ContDiff ℝ (1 + (n + 2) : ℕ) u := by convert hu using 2; omega
      simpa [iteratedDeriv_one] using contDiff_iteratedDeriv hu'
    have hu_n : ContDiff ℝ n u := hu.of_le (Nat.cast_le.mpr (by omega : n ≤ n + 1 + 2))
    have hcd : ContDiff ℝ n (fun y ↦ staggeredDiff h u y - deriv u y) :=
      (contDiff_staggeredDiff h hu_n).sub (hu1.of_le (Nat.cast_le.mpr (by omega : n ≤ n + 2)))
    have h1 : |(staggeredDiff h)^[n] (fun y ↦ staggeredDiff h u y - deriv u y) x| ≤
        (h ^ 2 / 24) * M := by
      refine abs_staggeredDiff_iterate_le hh hcd fun y hy ↦ ?_
      have hsdf := (contDiff_staggeredDiff h hu_n).contDiffAt (x := y)
      have hdv := (hu1.of_le (Nat.cast_le.mpr (by omega : n ≤ n + 2))).contDiffAt (x := y)
      rw [iteratedDeriv_fun_sub hsdf hdv, iteratedDeriv_staggeredDiff n h hu_n,
        ← iteratedDeriv_succ', iteratedDeriv_succ]
      have hun3 : ContDiff ℝ 3 (iteratedDeriv n u) :=
        contDiff_iteratedDeriv (by convert hu using 2)
      refine abs_staggeredDiff_sub_deriv_le hh hun3 fun z hz ↦ ?_
      rw [iteratedDeriv_add_nat]
      have hord : 3 + n = n + 1 + 2 := by omega
      rw [hord]
      exact hM z (by convert Icc_shift_subset hy hz using 2 <;> push_cast <;> ring)
    have hstep : ((n + 1 : ℕ) : ℝ) * |h| / 2 = (n : ℝ) * |h| / 2 + |h| / 2 := by
      push_cast; ring
    have h2 : |(staggeredDiff h)^[n] (deriv u) x - iteratedDeriv n (deriv u) x| ≤
        (n : ℝ) * (h ^ 2 / 24) * M := by
      refine ih hu1 fun y hy ↦ ?_
      rw [← iteratedDeriv_succ']
      exact hM y ⟨by linarith [hy.1, abs_nonneg h, hstep],
        by linarith [hy.2, abs_nonneg h, hstep]⟩
    calc |(staggeredDiff h)^[n] (fun y ↦ staggeredDiff h u y - deriv u y) x +
          ((staggeredDiff h)^[n] (deriv u) x - iteratedDeriv n (deriv u) x)|
        ≤ |(staggeredDiff h)^[n] (fun y ↦ staggeredDiff h u y - deriv u y) x| +
            |(staggeredDiff h)^[n] (deriv u) x - iteratedDeriv n (deriv u) x| := abs_add_le _ _
      _ ≤ (h ^ 2 / 24) * M + (n : ℝ) * (h ^ 2 / 24) * M := add_le_add h1 h2
      _ = ((n + 1 : ℕ) : ℝ) * (h ^ 2 / 24) * M := by push_cast; ring

/-- Arbitrary-order $O(h^2)$ consistency bound for composed staggered averages and central
differences:
$|A_h^m D_h^n u(x) - u^{(n)}(x)| \le \bigl(\frac{m}{8} + \frac{n}{24}\bigr) h^2 M$
whenever $h \ne 0$, $u \in C^{n+2}$, and $|u^{(n+2)}| \le M$ on
$[x - (m + n)|h|/2, x + (m + n)|h|/2]$. -/
theorem abs_staggeredAvg_iterate_staggeredDiff_iterate_sub_iteratedDeriv_le
    (m n : ℕ) {h : ℝ} (hh : h ≠ 0) {u : ℝ → ℝ} (hu : ContDiff ℝ (n + 2 : ℕ) u) {x M : ℝ}
    (hM : ∀ y ∈ Icc (x - (m + n : ℕ) * |h| / 2) (x + (m + n : ℕ) * |h| / 2),
      |iteratedDeriv (n + 2) u y| ≤ M) :
    |(staggeredAvg h)^[m] ((staggeredDiff h)^[n] u) x - iteratedDeriv n u x| ≤
      ((m : ℝ) / 8 + (n : ℝ) / 24) * h ^ 2 * M := by
  have hsplit : (staggeredAvg h)^[m] ((staggeredDiff h)^[n] u) x - iteratedDeriv n u x =
      (staggeredAvg h)^[m] (fun y ↦ (staggeredDiff h)^[n] u y - iteratedDeriv n u y) x +
        ((staggeredAvg h)^[m] (iteratedDeriv n u) x - iteratedDeriv n u x) := by
    rw [staggeredAvg_iterate_sub m h ((staggeredDiff h)^[n] u) (iteratedDeriv n u)]; ring
  rw [hsplit]
  have hmn : ((m + n : ℕ) : ℝ) * |h| / 2 = (m : ℝ) * |h| / 2 + (n : ℝ) * |h| / 2 := by
    push_cast; ring
  have h1 : |(staggeredAvg h)^[m] (fun y ↦ (staggeredDiff h)^[n] u y - iteratedDeriv n u y) x| ≤
      (n : ℝ) * (h ^ 2 / 24) * M := by
    refine abs_staggeredAvg_iterate_le m h fun y hy ↦
      abs_staggeredDiff_iterate_sub_iteratedDeriv_le hh hu fun z hz ↦ hM z ⟨?_, ?_⟩
    · linarith [hy.1, hz.1, hmn]
    · linarith [hy.2, hz.2, hmn]
  have hun2 : ContDiff ℝ 2 (iteratedDeriv n u) := contDiff_iteratedDeriv hu
  have h2 : |(staggeredAvg h)^[m] (iteratedDeriv n u) x - iteratedDeriv n u x| ≤
      (m : ℝ) * (h ^ 2 / 8) * M := by
    refine abs_staggeredAvg_iterate_sub_le m h hun2 fun y hy ↦ ?_
    rw [iteratedDeriv_add_nat, add_comm 2 n]
    have hn0 : 0 ≤ (n : ℝ) * |h| / 2 := by positivity
    exact hM y ⟨by linarith [hy.1, hn0, hmn], by linarith [hy.2, hn0, hmn]⟩
  calc |(staggeredAvg h)^[m] (fun y ↦ (staggeredDiff h)^[n] u y - iteratedDeriv n u y) x +
        ((staggeredAvg h)^[m] (iteratedDeriv n u) x - iteratedDeriv n u x)|
      ≤ |(staggeredAvg h)^[m] (fun y ↦ (staggeredDiff h)^[n] u y - iteratedDeriv n u y) x| +
          |(staggeredAvg h)^[m] (iteratedDeriv n u) x - iteratedDeriv n u x| := abs_add_le _ _
    _ ≤ (n : ℝ) * (h ^ 2 / 24) * M + (m : ℝ) * (h ^ 2 / 8) * M := add_le_add h1 h2
    _ = ((m : ℝ) / 8 + (n : ℝ) / 24) * h ^ 2 * M := by ring

/-- Exact quadratic attainment witness showing sharpness of the $1/8$ constant in
`abs_staggeredAvg_sub_le` ($M = 2$ on $y \mapsto y^2$ at $0$). -/
theorem staggeredAvg_sq_zero (h : ℝ) :
    staggeredAvg h (fun y : ℝ ↦ y ^ 2) 0 - (0 : ℝ) ^ 2 = h ^ 2 / 4 := by
  simp only [staggeredAvg_apply, zero_add, zero_sub]
  ring

/-- Exact cubic attainment witness showing sharpness of the $1/24$ constant in
`abs_staggeredDiff_sub_deriv_le` ($M = 6$ on $y \mapsto y^3$ at $0$). -/
theorem staggeredDiff_cube_zero (h : ℝ) :
    staggeredDiff h (fun y : ℝ ↦ y ^ 3) 0 - deriv (fun y : ℝ ↦ y ^ 3) 0 = h ^ 2 / 4 := by
  simp only [staggeredDiff_apply, zero_add, zero_sub]
  have hd : deriv (fun y : ℝ ↦ y ^ 3) 0 = 0 := by
    simp [(hasDerivAt_pow 3 (0 : ℝ)).deriv]
  rw [hd]
  field_simp
  ring

end UniformErrorBounds

end PaperLib.NumericalAnalysis
