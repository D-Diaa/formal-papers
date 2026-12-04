module

public import PaperLib.Analysis.SpecialFunctions.Bessel

import PaperLib.Analysis.SpecialFunctions.JacobiAnger

/-!
# Linear-Weighted Quadratic Bessel Sums and Low-Order Identities

This module develops absolute summability and exact closed-form evaluations for alternating and
unsigned linear-weighted quadratic sums of integer-order Bessel functions of the first kind `J_n`:

1. **Quadratic and linear-weighted Bessel summability**:
   building on the uniform factorial/exponential decay bounds and absolute summability of `J_n`
   from `PaperLib.Analysis.SpecialFunctions.JacobiAnger`, proves unconditional summability of
   `J_n^2`, `J_n * J_{n+1}`, `n * J_n^2`, and `n * (-1)^n * J_n^2`.
2. **Low-order Bessel ODE and quadratic derivative helpers**:
   complex and real order-`0`/`1` derivative identities (`Complex.hasDerivAt_besselJ_zero`,
   `Complex.deriv_besselJ_zero`, `Complex.hasDerivAt_mul_besselJ_one`,
   `Complex.mul_deriv_besselJ_one_add`, `Complex.besselJ_zero_ode`,
   `Real.mul_deriv_besselJ_one_add`, complementing `Real.hasDerivAt_besselJ_zero`,
   `Real.deriv_besselJ_zero`, and `Real.besselJ_zero_ode` from
   `PaperLib.Analysis.RadonTransform.BesselZero`) together with the quadratic primitives
   `hasDerivAt_half_sq_besselJ_zero_add_one` and `hasDerivAt_id_mul_besselJ_zero_mul_one`.
3. **Alternating linear-weighted Bessel square sum**:
   `∑_{n=0}^∞ n (-1)^n J_n(z)^2 = -(z / 2) J_0(z) J_1(z)` on `ℂ` and `ℝ` (including `tsum` and
   `n + 1`-shifted forms), proved via telescoping the three-term recurrence.
4. **Unsigned linear-weighted Bessel square sum**:
   `∑_{n=0}^∞ n J_n(z)^2 = (z^2 / 2)(J_0(z)^2 + J_1(z)^2) - (z / 2) J_0(z) J_1(z)` on `ℂ` and
   `ℝ` (including `tsum` and `n + 1`-shifted forms), proved by termwise differentiation on complex
   balls, telescoping `2 n J_n J_n' = (z / 2)(J_{n-1}^2 - J_{n+1}^2)`, and integrating from `0`.
5. **Origin values, strict positivity/negativity, and separation witnesses**:
   exact vanishing at `0`, strict positivity of the unsigned sum for every `x ≠ 0`, strict
   positivity of `J_0(1)` and `J_1(1)`, and strict sign separation at `x = 1`.

## Main declarations

* `Complex.summable_besselJ_sq_natCast`, `Real.summable_besselJ_sq_natCast`,
  `Complex.summable_besselJ_mul_besselJ_succ`, `Real.summable_besselJ_mul_besselJ_succ`,
  `Complex.summable_norm_nat_mul_besselJ_sq`, `Complex.summable_nat_mul_besselJ_sq`,
  `Real.summable_nat_mul_besselJ_sq`, `Complex.summable_nat_mul_neg_one_pow_besselJ_sq`,
  `Real.summable_nat_mul_neg_one_pow_besselJ_sq`: quadratic and linear-weighted summability.
* `Complex.hasDerivAt_besselJ_zero`, `Complex.deriv_besselJ_zero`,
  `Complex.hasDerivAt_mul_besselJ_one`, `Complex.mul_deriv_besselJ_one_add`,
  `Complex.besselJ_zero_ode`, `Complex.hasDerivAt_half_sq_besselJ_zero_add_one`,
  `Complex.hasDerivAt_id_mul_besselJ_zero_mul_one`, `Real.mul_deriv_besselJ_one_add`,
  `Real.hasDerivAt_half_sq_besselJ_zero_add_one`, `Real.hasDerivAt_id_mul_besselJ_zero_mul_one`:
  low-order Bessel ODE and quadratic derivative helpers.
* `Complex.hasSum_nat_mul_neg_one_pow_besselJ_sq`,
  `Complex.tsum_nat_mul_neg_one_pow_besselJ_sq`,
  `Complex.hasSum_succ_mul_neg_one_pow_besselJ_sq`,
  `Complex.tsum_succ_mul_neg_one_pow_besselJ_sq`,
  `Real.hasSum_nat_mul_neg_one_pow_besselJ_sq`, `Real.tsum_nat_mul_neg_one_pow_besselJ_sq`,
  `Real.hasSum_succ_mul_neg_one_pow_besselJ_sq`, `Real.tsum_succ_mul_neg_one_pow_besselJ_sq`:
  alternating linear-weighted Bessel square sums.
* `Complex.hasSum_nat_mul_besselJ_sq`, `Complex.tsum_nat_mul_besselJ_sq`,
  `Complex.hasSum_succ_mul_besselJ_sq`, `Complex.tsum_succ_mul_besselJ_sq`,
  `Real.hasSum_nat_mul_besselJ_sq`, `Real.tsum_nat_mul_besselJ_sq`,
  `Real.hasSum_succ_mul_besselJ_sq`, `Real.tsum_succ_mul_besselJ_sq`:
  unsigned linear-weighted Bessel square sums.
* `Complex.tsum_nat_mul_besselJ_sq_zero`, `Complex.tsum_nat_mul_neg_one_pow_besselJ_sq_zero`,
  `Real.tsum_nat_mul_besselJ_sq_zero`, `Real.tsum_nat_mul_neg_one_pow_besselJ_sq_zero`,
  `Real.besselJ_zero_one_pos`, `Real.besselJ_one_one_pos`, `Real.tsum_nat_mul_besselJ_sq_pos_iff`,
  `Real.tsum_nat_mul_besselJ_sq_one_pos`, `Real.tsum_nat_mul_neg_one_pow_besselJ_sq_one_neg`:
  zero evaluations and nontrivial separation witnesses.
-/

public section

noncomputable section

open Filter Set Metric
open scoped Nat Topology Real

/-! ### Quadratic and linear-weighted Bessel summability -/

namespace Complex

private lemma norm_besselJ_natCast_le_of_norm_le (n : ℕ) {z : ℂ} {R : ℝ} (hz : ‖z‖ ≤ R) :
    ‖besselJ n z‖ ≤ Real.exp ((R / 2) ^ 2) * (R / 2) ^ n / n.factorial := by
  have hz0 : 0 ≤ ‖z‖ / 2 := by positivity
  have hR0 : 0 ≤ R / 2 := by linarith [norm_nonneg z]
  refine (norm_besselJ_natCast_le n z).trans ?_
  rw [← mul_div_assoc]
  gcongr

/-- Summability of `Complex.besselJ n z ^ 2` over `n : ℕ`. -/
theorem summable_besselJ_sq_natCast (z : ℂ) : Summable fun n : ℕ ↦ besselJ n z ^ 2 := by
  have h := summable_norm_besselJ_natCast z
  have hprod := (h.mul_of_nonneg h (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)).comp_injective
    (fun (a b : ℕ) (hab : (a, a) = (b, b)) ↦ (Prod.mk.inj hab).1)
  refine Summable.of_norm ?_
  refine hprod.congr fun n ↦ ?_
  dsimp [Function.comp_def]
  rw [sq, norm_mul]

/-- Summability of `Complex.besselJ n z * Complex.besselJ (n + 1) z` over `n : ℕ`. -/
theorem summable_besselJ_mul_besselJ_succ (z : ℂ) :
    Summable fun n : ℕ ↦ besselJ n z * besselJ (n + 1) z := by
  have h := summable_norm_besselJ_natCast z
  have hprod := (h.mul_of_nonneg h (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)).comp_injective
    (fun (a b : ℕ) (hab : (a, a + 1) = (b, b + 1)) ↦ (Prod.mk.inj hab).1)
  refine Summable.of_norm ?_
  refine hprod.congr fun n ↦ ?_
  dsimp [Function.comp_def]
  rw [norm_mul, Nat.cast_add, Nat.cast_one]

private lemma norm_nat_mul_besselJ_sq_le_of_norm_le {R : ℝ} (hR : 0 ≤ R) {z : ℂ} (hz : ‖z‖ ≤ R) :
    ∀ n : ℕ, ‖(n : ℂ) * besselJ n z ^ 2‖ ≤
      match n with
      | 0 => 0
      | m + 1 => (Real.exp ((R / 2) ^ 2) ^ 2 * (R / 2) * Real.exp (R / 2)) *
          ((R / 2) ^ m / m.factorial) := by
  intro n
  rcases n with _ | m
  · simp
  · have hbound : ‖besselJ ((m : ℂ) + 1) z‖ ≤
        Real.exp ((R / 2) ^ 2) * (R / 2) ^ (m + 1) / (m + 1).factorial := by
      simpa [Nat.cast_add, Nat.cast_one] using norm_besselJ_natCast_le_of_norm_le (m + 1) hz
    have hexp_ge : (R / 2) ^ (m + 1) / ((m + 1).factorial : ℝ) ≤ Real.exp (R / 2) := by
      have hexp := Real.exp_eq_exp_ℝ ▸ NormedSpace.expSeries_div_hasSum_exp (R / 2)
      exact hexp.summable.le_tsum (m + 1) (fun k _ ↦ by positivity) |>.trans_eq hexp.tsum_eq
    have hfac : ((m + 1 : ℕ) : ℝ) / ((m + 1).factorial : ℝ) = (m.factorial : ℝ)⁻¹ := by
      rw [Nat.factorial_succ]
      push_cast
      field_simp
    rw [norm_mul, Complex.norm_natCast, norm_pow]
    calc
      ((m + 1 : ℕ) : ℝ) * ‖besselJ ((m + 1 : ℕ) : ℂ) z‖ ^ 2
          ≤ ((m + 1 : ℕ) : ℝ) *
              (Real.exp ((R / 2) ^ 2) * (R / 2) ^ (m + 1) / (m + 1).factorial) ^ 2 := by
            have hb : ‖besselJ ((m + 1 : ℕ) : ℂ) z‖ ≤
                Real.exp ((R / 2) ^ 2) * (R / 2) ^ (m + 1) / (m + 1).factorial := by
              simpa [Nat.cast_add, Nat.cast_one] using hbound
            gcongr
      _ = Real.exp ((R / 2) ^ 2) ^ 2 * (R / 2) *
            (((m + 1 : ℕ) : ℝ) / (m + 1).factorial) * (R / 2) ^ m *
            ((R / 2) ^ (m + 1) / (m + 1).factorial) := by
          rw [pow_succ']
          ring
      _ = Real.exp ((R / 2) ^ 2) ^ 2 * (R / 2) * ((R / 2) ^ m / m.factorial) *
            ((R / 2) ^ (m + 1) / (m + 1).factorial) := by
          rw [hfac]
          ring
      _ ≤ Real.exp ((R / 2) ^ 2) ^ 2 * (R / 2) * ((R / 2) ^ m / m.factorial) *
            Real.exp (R / 2) := by
          gcongr
      _ = (Real.exp ((R / 2) ^ 2) ^ 2 * (R / 2) * Real.exp (R / 2)) *
            ((R / 2) ^ m / m.factorial) := by ring

private lemma summable_quad_bound (R : ℝ) :
    Summable fun n : ℕ ↦
      match n with
      | 0 => (0 : ℝ)
      | m + 1 => (Real.exp ((R / 2) ^ 2) ^ 2 * (R / 2) * Real.exp (R / 2)) *
          ((R / 2) ^ m / m.factorial) := by
  rw [← summable_nat_add_iff 1]
  exact (Real.summable_pow_div_factorial (R / 2)).mul_left _

/-- Absolute summability of `(n : ℂ) * Complex.besselJ n z ^ 2` over `n : ℕ`. -/
theorem summable_norm_nat_mul_besselJ_sq (z : ℂ) :
    Summable fun n : ℕ ↦ ‖(n : ℂ) * besselJ n z ^ 2‖ :=
  (summable_quad_bound ‖z‖).of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (norm_nat_mul_besselJ_sq_le_of_norm_le (norm_nonneg z) le_rfl)

/-- Summability of `(n : ℂ) * Complex.besselJ n z ^ 2` over `n : ℕ`. -/
theorem summable_nat_mul_besselJ_sq (z : ℂ) :
    Summable fun n : ℕ ↦ (n : ℂ) * besselJ n z ^ 2 :=
  (summable_norm_nat_mul_besselJ_sq z).of_norm

/-- Summability of `(n : ℂ) * (-1 : ℂ) ^ n * Complex.besselJ n z ^ 2` over `n : ℕ`. -/
theorem summable_nat_mul_neg_one_pow_besselJ_sq (z : ℂ) :
    Summable fun n : ℕ ↦ (n : ℂ) * (-1 : ℂ) ^ n * besselJ n z ^ 2 := by
  refine Summable.of_norm ?_
  refine (summable_norm_nat_mul_besselJ_sq z).congr fun n ↦ ?_
  simp

end Complex

namespace Real

/-- Summability of `Real.besselJ (n : ℝ) x ^ 2` over `n : ℕ`. -/
theorem summable_besselJ_sq_natCast (x : ℝ) : Summable fun n : ℕ ↦ besselJ (n : ℝ) x ^ 2 := by
  refine (Complex.reCLM.summable (Complex.summable_besselJ_sq_natCast (x : ℂ))).congr fun n ↦ ?_
  dsimp only [Function.comp_def, Complex.reCLM_apply]
  rw [← ofReal_besselJ_natCast n x, ← Complex.ofReal_pow, Complex.ofReal_re]

/-- Summability of `Real.besselJ (n : ℝ) x * Real.besselJ (n + 1) x` over `n : ℕ`. -/
theorem summable_besselJ_mul_besselJ_succ (x : ℝ) :
    Summable fun n : ℕ ↦ besselJ (n : ℝ) x * besselJ (n + 1) x := by
  have hc := Complex.reCLM.summable (Complex.summable_besselJ_mul_besselJ_succ (x : ℂ))
  refine hc.congr fun n ↦ ?_
  dsimp only [Function.comp_def, Complex.reCLM_apply]
  have h1 : Complex.besselJ (n : ℂ) (x : ℂ) = (besselJ (n : ℝ) x : ℂ) :=
    (ofReal_besselJ_natCast n x).symm
  have h2 : Complex.besselJ ((n : ℂ) + 1) (x : ℂ) = (besselJ ((n : ℝ) + 1) x : ℂ) := by
    simpa [Nat.cast_add, Nat.cast_one] using (ofReal_besselJ_natCast (n + 1) x).symm
  rw [h1, h2, ← Complex.ofReal_mul, Complex.ofReal_re]

/-- Summability of `(n : ℝ) * Real.besselJ (n : ℝ) x ^ 2` over `n : ℕ`. -/
theorem summable_nat_mul_besselJ_sq (x : ℝ) :
    Summable fun n : ℕ ↦ (n : ℝ) * besselJ (n : ℝ) x ^ 2 := by
  have hc := Complex.reCLM.summable (Complex.summable_nat_mul_besselJ_sq (x : ℂ))
  refine hc.congr fun n ↦ ?_
  dsimp only [Function.comp_def, Complex.reCLM_apply]
  rw [← ofReal_besselJ_natCast n x, ← Complex.ofReal_natCast, ← Complex.ofReal_pow,
    ← Complex.ofReal_mul, Complex.ofReal_re]

/-- Summability of `(n : ℝ) * (-1 : ℝ) ^ n * Real.besselJ (n : ℝ) x ^ 2` over `n : ℕ`. -/
theorem summable_nat_mul_neg_one_pow_besselJ_sq (x : ℝ) :
    Summable fun n : ℕ ↦ (n : ℝ) * (-1 : ℝ) ^ n * besselJ (n : ℝ) x ^ 2 := by
  have hc := Complex.reCLM.summable (Complex.summable_nat_mul_neg_one_pow_besselJ_sq (x : ℂ))
  refine hc.congr fun n ↦ ?_
  dsimp only [Function.comp_def, Complex.reCLM_apply]
  rw [← ofReal_besselJ_natCast n x, ← Complex.ofReal_natCast, ← Complex.ofReal_one,
    ← Complex.ofReal_neg, ← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
    ← Complex.ofReal_mul, Complex.ofReal_re]

end Real

/-! ### Low-order Bessel ODE and quadratic derivative helpers -/

namespace Complex

/-- Derivative identity `J_0'(z) = -J_1(z)` for every `z : ℂ`. -/
theorem hasDerivAt_besselJ_zero (z : ℂ) : HasDerivAt (besselJ 0) (-besselJ 1 z) z := by
  have h := hasDerivAt_besselJ_int 0 z
  have hneg : besselJ (-1) z = -besselJ 1 z := by
    simpa using besselJ_neg_int 1 z
  rw [Int.cast_zero, zero_sub, zero_add, hneg] at h
  refine h.congr_deriv ?_
  ring

/-- Pointwise derivative `deriv (Complex.besselJ 0) z = -Complex.besselJ 1 z` on `ℂ`. -/
theorem deriv_besselJ_zero (z : ℂ) : deriv (besselJ 0) z = -besselJ 1 z :=
  (hasDerivAt_besselJ_zero z).deriv

/-- Derivative identity `d/dz (z * J_1(z)) = z * J_0(z)` for every `z : ℂ`. -/
theorem hasDerivAt_mul_besselJ_one (z : ℂ) :
    HasDerivAt (fun w : ℂ ↦ w * besselJ 1 w) (z * besselJ 0 z) z := by
  have h1 : HasDerivAt (besselJ 1) ((besselJ 0 z - besselJ 2 z) / 2) z := by
    simpa [Int.cast_one, show (1 : ℂ) + 1 = 2 by norm_num] using hasDerivAt_besselJ_int 1 z
  refine ((hasDerivAt_id' z).mul h1).congr_deriv ?_
  have hrec := two_mul_self_mul_besselJ (1 : ℂ) z
  norm_num at hrec ⊢
  linear_combination (1 / 2 : ℂ) * hrec

/-- Order-one derivative relation `z * J_1'(z) + J_1(z) = z * J_0(z)` for every `z : ℂ`. -/
theorem mul_deriv_besselJ_one_add (z : ℂ) :
    z * deriv (besselJ 1) z + besselJ 1 z = z * besselJ 0 z := by
  have hd : DifferentiableAt ℂ (besselJ 1) z := by
    simpa using (analyticAt_besselJ_int 1 z).differentiableAt
  have hprod := (hasDerivAt_id' z).mul hd.hasDerivAt
  have heq := hprod.unique (hasDerivAt_mul_besselJ_one z)
  linear_combination heq

/-- Zero-order Bessel ODE `z * J_0''(z) + J_0'(z) + z * J_0(z) = 0` for every `z : ℂ`. -/
theorem besselJ_zero_ode (z : ℂ) :
    z * deriv (deriv (besselJ 0)) z + deriv (besselJ 0) z + z * besselJ 0 z = 0 := by
  have hd : deriv (besselJ 0) = fun w : ℂ ↦ -besselJ 1 w := funext deriv_besselJ_zero
  rw [hd, deriv.fun_neg]
  linear_combination -mul_deriv_besselJ_one_add z

/-- Quadratic derivative identity `d/dz ((1 / 2) z^2 (J_0(z)^2 + J_1(z)^2)) = z J_0(z)^2`
for every `z : ℂ`. -/
theorem hasDerivAt_half_sq_besselJ_zero_add_one (z : ℂ) :
    HasDerivAt
      (fun w : ℂ ↦ (1 / 2 : ℂ) * w ^ 2 * besselJ 0 w ^ 2 + (1 / 2 : ℂ) * w ^ 2 * besselJ 1 w ^ 2)
      (z * besselJ 0 z ^ 2) z := by
  have hd0 : HasDerivAt (fun w : ℂ ↦ (1 / 2 : ℂ) * w ^ 2 * besselJ 0 w ^ 2)
      (z * besselJ 0 z ^ 2 - z ^ 2 * besselJ 0 z * besselJ 1 z) z := by
    have hpow := (((hasDerivAt_id' z).pow 2).const_mul (1 / 2 : ℂ))
    have hj0 := (hasDerivAt_besselJ_zero z).pow 2
    refine (hpow.mul hj0).congr_deriv ?_
    norm_num; ring
  have hd1 : HasDerivAt (fun w : ℂ ↦ (1 / 2 : ℂ) * w ^ 2 * besselJ 1 w ^ 2)
      (z ^ 2 * besselJ 0 z * besselJ 1 z) z := by
    have heq : (fun w : ℂ ↦ (1 / 2 : ℂ) * w ^ 2 * besselJ 1 w ^ 2) =
        fun w : ℂ ↦ (1 / 2 : ℂ) * (w * besselJ 1 w) ^ 2 := by
      ext w; ring
    rw [heq]
    refine (((hasDerivAt_mul_besselJ_one z).pow 2).const_mul (1 / 2 : ℂ)).congr_deriv ?_
    ring
  exact (hd0.add hd1).congr_deriv (by ring)

/-- Quadratic product derivative identity
`d/dz (z * J_0(z) * J_1(z)) = z * (J_0(z)^2 - J_1(z)^2)` for every `z : ℂ`. -/
theorem hasDerivAt_id_mul_besselJ_zero_mul_one (z : ℂ) :
    HasDerivAt (fun w : ℂ ↦ w * besselJ 0 w * besselJ 1 w)
      (z * (besselJ 0 z ^ 2 - besselJ 1 z ^ 2)) z := by
  have heq : (fun w : ℂ ↦ w * besselJ 0 w * besselJ 1 w) =
      fun w : ℂ ↦ besselJ 0 w * (w * besselJ 1 w) := by
    ext w; ring
  rw [heq]
  exact ((hasDerivAt_besselJ_zero z).mul (hasDerivAt_mul_besselJ_one z)).congr_deriv (by ring)

end Complex

namespace Real

/-- Order-one derivative relation `x * J_1'(x) + J_1(x) = x * J_0(x)` for every `x : ℝ`. -/
theorem mul_deriv_besselJ_one_add (x : ℝ) :
    x * deriv (besselJ 1) x + besselJ 1 x = x * besselJ 0 x := by
  have hd : DifferentiableAt ℝ (besselJ 1) x := by
    simpa using (analyticAt_besselJ_natCast 1 x).differentiableAt
  have hprod := (hasDerivAt_id' x).mul hd.hasDerivAt
  have heq := hprod.unique (hasDerivAt_mul_besselJ_one x)
  linear_combination heq

/-- Quadratic derivative identity `d/dx ((1 / 2) x^2 (J_0(x)^2 + J_1(x)^2)) = x J_0(x)^2`
for every `x : ℝ`. -/
theorem hasDerivAt_half_sq_besselJ_zero_add_one (x : ℝ) :
    HasDerivAt
      (fun y : ℝ ↦ (1 / 2 : ℝ) * y ^ 2 * besselJ 0 y ^ 2 + (1 / 2 : ℝ) * y ^ 2 * besselJ 1 y ^ 2)
      (x * besselJ 0 x ^ 2) x := by
  have hd0 : HasDerivAt (fun y : ℝ ↦ (1 / 2 : ℝ) * y ^ 2 * besselJ 0 y ^ 2)
      (x * besselJ 0 x ^ 2 - x ^ 2 * besselJ 0 x * besselJ 1 x) x := by
    have hpow := (((hasDerivAt_id' x).pow 2).const_mul (1 / 2 : ℝ))
    have hj0 := (hasDerivAt_besselJ_zero x).pow 2
    refine (hpow.mul hj0).congr_deriv ?_
    norm_num; ring
  have hd1 : HasDerivAt (fun y : ℝ ↦ (1 / 2 : ℝ) * y ^ 2 * besselJ 1 y ^ 2)
      (x ^ 2 * besselJ 0 x * besselJ 1 x) x := by
    have heq : (fun y : ℝ ↦ (1 / 2 : ℝ) * y ^ 2 * besselJ 1 y ^ 2) =
        fun y : ℝ ↦ (1 / 2 : ℝ) * (y * besselJ 1 y) ^ 2 := by
      ext y; ring
    rw [heq]
    refine (((hasDerivAt_mul_besselJ_one x).pow 2).const_mul (1 / 2 : ℝ)).congr_deriv ?_
    ring
  exact (hd0.add hd1).congr_deriv (by ring)

/-- Quadratic product derivative identity
`d/dx (x * J_0(x) * J_1(x)) = x * (J_0(x)^2 - J_1(x)^2)` for every `x : ℝ`. -/
theorem hasDerivAt_id_mul_besselJ_zero_mul_one (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ y * besselJ 0 y * besselJ 1 y)
      (x * (besselJ 0 x ^ 2 - besselJ 1 x ^ 2)) x := by
  have heq : (fun y : ℝ ↦ y * besselJ 0 y * besselJ 1 y) =
      fun y : ℝ ↦ besselJ 0 y * (y * besselJ 1 y) := by
    ext y; ring
  rw [heq]
  exact ((hasDerivAt_besselJ_zero x).mul (hasDerivAt_mul_besselJ_one x)).congr_deriv (by ring)

end Real

/-! ### Alternating linear-weighted Bessel square sum -/

namespace Complex

/-- Shifted alternating linear-weighted Bessel square sum starting at `n = 0` (`Complex`):
`∑_{n=0}^∞ (n + 1) (-1)^{n+1} J_{n+1}(z)^2 = -(1 / 2) z J_0(z) J_1(z)`. -/
theorem hasSum_succ_mul_neg_one_pow_besselJ_sq (z : ℂ) :
    HasSum (fun n : ℕ ↦ ((n : ℂ) + 1) * (-1 : ℂ) ^ (n + 1) * besselJ (n + 1) z ^ 2)
      (-(1 / 2 : ℂ) * z * besselJ 0 z * besselJ 1 z) := by
  let b : ℕ → ℂ := fun n ↦ (-1 : ℂ) ^ n * besselJ n z * besselJ (n + 1) z
  have hb : Summable b := by
    refine Summable.of_norm ?_
    refine (summable_besselJ_mul_besselJ_succ z).norm.congr fun n ↦ ?_
    simp [b]
  have hb_shift : HasSum (fun n : ℕ ↦ b (n + 1)) ((∑' n : ℕ, b n) - b 0) := by
    simpa only [Finset.sum_range_one] using (hasSum_nat_add_iff' 1).2 hb.hasSum
  have htel : HasSum (fun n : ℕ ↦ b (n + 1) - b n) (-b 0) := by
    simpa using hb_shift.sub hb.hasSum
  have hscaled := htel.mul_left (z / 2)
  have hrhs : (z / 2) * (-b 0) = -(1 / 2 : ℂ) * z * besselJ 0 z * besselJ 1 z := by
    simp [b]; ring
  rw [hrhs] at hscaled
  refine hscaled.congr_fun fun n ↦ ?_
  have hrec := two_mul_self_mul_besselJ ((n : ℂ) + 1) z
  rw [add_sub_cancel_right] at hrec
  have hterm : ((n : ℂ) + 1) * (-1 : ℂ) ^ (n + 1) * besselJ (n + 1) z ^ 2 =
      (1 / 2 : ℂ) * (-1 : ℂ) ^ (n + 1) *
        (2 * ((n : ℂ) + 1) * besselJ ((n : ℂ) + 1) z) * besselJ (n + 1) z := by
    ring
  rw [hterm, hrec]
  dsimp [b]
  have hsign : (-1 : ℂ) ^ (n + 1) = -((-1 : ℂ) ^ n) := by rw [pow_succ]; ring
  rw [Nat.cast_add, Nat.cast_one, show (n : ℂ) + 1 + 1 = (n : ℂ) + 2 by ring, hsign]
  ring

/-- Alternating linear-weighted Bessel square sum (`HasSum`, `Complex`):
`∑_{n=0}^∞ n (-1)^n J_n(z)^2 = -(1 / 2) z J_0(z) J_1(z)`. -/
theorem hasSum_nat_mul_neg_one_pow_besselJ_sq (z : ℂ) :
    HasSum (fun n : ℕ ↦ (n : ℂ) * (-1 : ℂ) ^ n * besselJ n z ^ 2)
      (-(1 / 2 : ℂ) * z * besselJ 0 z * besselJ 1 z) := by
  rw [← hasSum_nat_add_iff' 1]
  simpa [Nat.cast_add, Nat.cast_one] using hasSum_succ_mul_neg_one_pow_besselJ_sq z

/-- Alternating linear-weighted Bessel square sum (`tsum`, `Complex`). -/
theorem tsum_nat_mul_neg_one_pow_besselJ_sq (z : ℂ) :
    ∑' n : ℕ, (n : ℂ) * (-1 : ℂ) ^ n * besselJ n z ^ 2 =
      -(1 / 2 : ℂ) * z * besselJ 0 z * besselJ 1 z :=
  (hasSum_nat_mul_neg_one_pow_besselJ_sq z).tsum_eq

/-- Shifted alternating linear-weighted Bessel square sum (`tsum`, `Complex`). -/
theorem tsum_succ_mul_neg_one_pow_besselJ_sq (z : ℂ) :
    ∑' n : ℕ, ((n : ℂ) + 1) * (-1 : ℂ) ^ (n + 1) * besselJ (n + 1) z ^ 2 =
      -(1 / 2 : ℂ) * z * besselJ 0 z * besselJ 1 z :=
  (hasSum_succ_mul_neg_one_pow_besselJ_sq z).tsum_eq

end Complex

namespace Real

/-- Shifted alternating linear-weighted Bessel square sum starting at `n = 0` (`Real`):
`∑_{n=0}^∞ (n + 1) (-1)^{n+1} J_{n+1}(x)^2 = -(1 / 2) x J_0(x) J_1(x)`. -/
theorem hasSum_succ_mul_neg_one_pow_besselJ_sq (x : ℝ) :
    HasSum (fun n : ℕ ↦ ((n : ℝ) + 1) * (-1 : ℝ) ^ (n + 1) * besselJ (n + 1) x ^ 2)
      (-(1 / 2 : ℝ) * x * besselJ 0 x * besselJ 1 x) := by
  have hc := Complex.hasSum_re (Complex.hasSum_succ_mul_neg_one_pow_besselJ_sq (x : ℂ))
  have h0 : Complex.besselJ 0 (x : ℂ) = (besselJ 0 x : ℂ) := by
    simpa using (ofReal_besselJ_natCast 0 x).symm
  have h1 : Complex.besselJ 1 (x : ℂ) = (besselJ 1 x : ℂ) := by
    simpa using (ofReal_besselJ_natCast 1 x).symm
  convert hc using 1
  · ext n
    have hn1 : Complex.besselJ ((n : ℂ) + 1) (x : ℂ) = (besselJ ((n : ℝ) + 1) x : ℂ) := by
      simpa [Nat.cast_add, Nat.cast_one] using (ofReal_besselJ_natCast (n + 1) x).symm
    rw [hn1, ← Complex.ofReal_natCast, ← Complex.ofReal_one, ← Complex.ofReal_add,
      ← Complex.ofReal_neg, ← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
      ← Complex.ofReal_mul, Complex.ofReal_re]
  · rw [h0, h1, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num]
    norm_cast

/-- Alternating linear-weighted Bessel square sum (`HasSum`, `Real`):
`∑_{n=0}^∞ n (-1)^n J_n(x)^2 = -(1 / 2) x J_0(x) J_1(x)`. -/
theorem hasSum_nat_mul_neg_one_pow_besselJ_sq (x : ℝ) :
    HasSum (fun n : ℕ ↦ (n : ℝ) * (-1 : ℝ) ^ n * besselJ (n : ℝ) x ^ 2)
      (-(1 / 2 : ℝ) * x * besselJ 0 x * besselJ 1 x) := by
  rw [← hasSum_nat_add_iff' 1]
  simpa [Nat.cast_add, Nat.cast_one] using hasSum_succ_mul_neg_one_pow_besselJ_sq x

/-- Alternating linear-weighted Bessel square sum (`tsum`, `Real`). -/
theorem tsum_nat_mul_neg_one_pow_besselJ_sq (x : ℝ) :
    ∑' n : ℕ, (n : ℝ) * (-1 : ℝ) ^ n * besselJ (n : ℝ) x ^ 2 =
      -(1 / 2 : ℝ) * x * besselJ 0 x * besselJ 1 x :=
  (hasSum_nat_mul_neg_one_pow_besselJ_sq x).tsum_eq

/-- Shifted alternating linear-weighted Bessel square sum (`tsum`, `Real`). -/
theorem tsum_succ_mul_neg_one_pow_besselJ_sq (x : ℝ) :
    ∑' n : ℕ, ((n : ℝ) + 1) * (-1 : ℝ) ^ (n + 1) * besselJ (n + 1) x ^ 2 =
      -(1 / 2 : ℝ) * x * besselJ 0 x * besselJ 1 x :=
  (hasSum_succ_mul_neg_one_pow_besselJ_sq x).tsum_eq

end Real

/-! ### Unsigned linear-weighted Bessel square sum -/

namespace Complex

private lemma deriv_nat_mul_besselJ_sq_succ (m : ℕ) (z : ℂ) :
    deriv (fun w : ℂ ↦ ((m : ℂ) + 1) * besselJ (m + 1) w ^ 2) z =
      (z / 2) * (besselJ m z ^ 2 - besselJ (m + 2) z ^ 2) := by
  have hd : HasDerivAt (fun w : ℂ ↦ besselJ ((m : ℂ) + 1) w)
      ((besselJ m z - besselJ (m + 2) z) / 2) z := by
    have h := hasDerivAt_besselJ_int (m + 1 : ℤ) z
    rw [Int.cast_add, Int.cast_natCast, Int.cast_one, add_sub_cancel_right] at h
    simpa [show (m : ℂ) + 1 + 1 = (m : ℂ) + 2 by ring] using h
  have hpow := ((hd.pow 2).const_mul ((m : ℂ) + 1)).deriv
  change deriv (fun w : ℂ ↦ ((m : ℂ) + 1) * besselJ (m + 1) w ^ 2) z = _ at hpow
  rw [hpow]
  have hrec := two_mul_self_mul_besselJ ((m : ℂ) + 1) z
  rw [add_sub_cancel_right, show (m : ℂ) + 1 + 1 = (m : ℂ) + 2 by ring] at hrec
  linear_combination (besselJ m z - besselJ ((m : ℂ) + 2) z) / 2 * hrec

private lemma hasSum_deriv_nat_mul_besselJ_sq (z : ℂ) :
    HasSum (fun n : ℕ ↦ deriv (fun w : ℂ ↦ (n : ℂ) * besselJ n w ^ 2) z)
      ((z / 2) * (besselJ 0 z ^ 2 + besselJ 1 z ^ 2)) := by
  have hsq : Summable fun n : ℕ ↦ besselJ n z ^ 2 := summable_besselJ_sq_natCast z
  have hsq2 : HasSum (fun m : ℕ ↦ besselJ (m + 2) z ^ 2)
      ((∑' n : ℕ, besselJ n z ^ 2) - (besselJ 0 z ^ 2 + besselJ 1 z ^ 2)) := by
    have h := (hasSum_nat_add_iff' 2).2 hsq.hasSum
    rw [Finset.sum_range_succ, Finset.sum_range_one] at h
    simpa [Nat.cast_add, Nat.cast_ofNat, add_assoc] using h
  have hdiff : HasSum (fun m : ℕ ↦ besselJ m z ^ 2 - besselJ (m + 2) z ^ 2)
      (besselJ 0 z ^ 2 + besselJ 1 z ^ 2) := by
    simpa using hsq.hasSum.sub hsq2
  have hscaled := hdiff.mul_left (z / 2)
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.sum_range_one, Nat.cast_zero, zero_mul, deriv_const', sub_zero]
  refine hscaled.congr_fun fun m ↦ ?_
  have h := deriv_nat_mul_besselJ_sq_succ m z
  push_cast
  exact h

/-- Unsigned linear-weighted Bessel square sum (`HasSum`, `Complex`):
`∑_{n=0}^∞ n J_n(z)^2 = (1/2) z^2 J_0(z)^2 + (1/2) z^2 J_1(z)^2 - (1/2) z J_0(z) J_1(z)`. -/
theorem hasSum_nat_mul_besselJ_sq (z : ℂ) :
    HasSum (fun n : ℕ ↦ (n : ℂ) * besselJ n z ^ 2)
      ((1 / 2 : ℂ) * z ^ 2 * besselJ 0 z ^ 2 + (1 / 2 : ℂ) * z ^ 2 * besselJ 1 z ^ 2 -
        (1 / 2 : ℂ) * z * besselJ 0 z * besselJ 1 z) := by
  let S : ℂ → ℂ := fun w ↦ ∑' n : ℕ, (n : ℂ) * besselJ n w ^ 2
  let R : ℂ → ℂ := fun w ↦ (1 / 2 : ℂ) * w ^ 2 * besselJ 0 w ^ 2 +
      (1 / 2 : ℂ) * w ^ 2 * besselJ 1 w ^ 2 - (1 / 2 : ℂ) * w * besselJ 0 w * besselJ 1 w
  have hS_diff_deriv : ∀ w : ℂ, DifferentiableAt ℂ S w ∧
      deriv S w = (w / 2) * (besselJ 0 w ^ 2 + besselJ 1 w ^ 2) := by
    intro w
    set rad : ℝ := ‖w‖ + 1
    have hw_mem : w ∈ Metric.ball (0 : ℂ) rad := by simp [rad]
    have hF_diff : ∀ n : ℕ, DifferentiableOn ℂ (fun u : ℂ ↦ (n : ℂ) * besselJ n u ^ 2)
        (Metric.ball 0 rad) := fun n ↦ by
      refine Differentiable.differentiableOn fun u ↦ ?_
      have h_int : DifferentiableAt ℂ (besselJ (n : ℤ)) u :=
        (analyticAt_besselJ_int n u).differentiableAt
      simpa using ((h_int.pow 2).const_mul (n : ℂ))
    have hF_le : ∀ (n : ℕ) (u : ℂ), u ∈ Metric.ball (0 : ℂ) rad →
        ‖(n : ℂ) * besselJ n u ^ 2‖ ≤
          match n with
          | 0 => (0 : ℝ)
          | m + 1 => (Real.exp ((rad / 2) ^ 2) ^ 2 * (rad / 2) * Real.exp (rad / 2)) *
              ((rad / 2) ^ m / m.factorial) := fun n u hu ↦ by
      rw [Metric.mem_ball, dist_zero_right] at hu
      exact norm_nat_mul_besselJ_sq_le_of_norm_le (by positivity) hu.le n
    have hdiffOn := differentiableOn_tsum_of_summable_norm (summable_quad_bound rad) hF_diff
      Metric.isOpen_ball hF_le
    have hhasSum := hasSum_deriv_of_summable_norm (summable_quad_bound rad) hF_diff
      Metric.isOpen_ball hF_le hw_mem
    refine ⟨hdiffOn.differentiableAt (Metric.isOpen_ball.mem_nhds hw_mem), ?_⟩
    exact HasSum.unique hhasSum (hasSum_deriv_nat_mul_besselJ_sq w)
  have hR_deriv : ∀ w : ℂ, HasDerivAt R ((w / 2) * (besselJ 0 w ^ 2 + besselJ 1 w ^ 2)) w := by
    intro w
    have h1 := hasDerivAt_half_sq_besselJ_zero_add_one w
    have h2 := (hasDerivAt_id_mul_besselJ_zero_mul_one w).const_mul (1 / 2 : ℂ)
    refine (h1.sub h2).congr_of_eventuallyEq (Eventually.of_forall fun u ↦ ?_) |>.congr_deriv ?_
    · dsimp [R]; ring
    · ring
  have hSR_diff : Differentiable ℂ (fun w ↦ S w - R w) :=
    fun w ↦ (hS_diff_deriv w).1.sub (hR_deriv w).differentiableAt
  have hSR_deriv : ∀ w : ℂ, deriv (fun u ↦ S u - R u) w = 0 := fun w ↦ by
    have hsub := (hS_diff_deriv w).1.hasDerivAt.sub (hR_deriv w)
    change deriv (S - R) w = 0
    rw [hsub.deriv, (hS_diff_deriv w).2, sub_self]
  have hconst := is_const_of_deriv_eq_zero hSR_diff hSR_deriv z 0
  have hS0 : S 0 = 0 := by
    have hfun : ∀ n : ℕ, (n : ℂ) * besselJ n 0 ^ 2 = 0 := fun n ↦ by
      rcases n with _ | m
      · simp
      · simp [besselJ_zero, Nat.cast_add_one_ne_zero]
    simp [S, hfun]
  have hR0 : R 0 = 0 := by simp [R]
  have heq : S z = R z := sub_eq_zero.mp (hconst.trans (by rw [hS0, hR0, sub_zero]))
  change HasSum _ (R z)
  rw [← heq]
  exact (summable_nat_mul_besselJ_sq z).hasSum

/-- Unsigned linear-weighted Bessel square sum (`tsum`, `Complex`). -/
theorem tsum_nat_mul_besselJ_sq (z : ℂ) :
    ∑' n : ℕ, (n : ℂ) * besselJ n z ^ 2 =
      (1 / 2 : ℂ) * z ^ 2 * besselJ 0 z ^ 2 + (1 / 2 : ℂ) * z ^ 2 * besselJ 1 z ^ 2 -
        (1 / 2 : ℂ) * z * besselJ 0 z * besselJ 1 z :=
  (hasSum_nat_mul_besselJ_sq z).tsum_eq

/-- Shifted unsigned linear-weighted Bessel square sum starting at `n = 0` (`HasSum`, `Complex`). -/
theorem hasSum_succ_mul_besselJ_sq (z : ℂ) :
    HasSum (fun n : ℕ ↦ ((n : ℂ) + 1) * besselJ (n + 1) z ^ 2)
      ((1 / 2 : ℂ) * z ^ 2 * besselJ 0 z ^ 2 + (1 / 2 : ℂ) * z ^ 2 * besselJ 1 z ^ 2 -
        (1 / 2 : ℂ) * z * besselJ 0 z * besselJ 1 z) := by
  simpa [Nat.cast_add, Nat.cast_one] using (hasSum_nat_add_iff' 1).2 (hasSum_nat_mul_besselJ_sq z)

/-- Shifted unsigned linear-weighted Bessel square sum starting at `n = 0` (`tsum`, `Complex`). -/
theorem tsum_succ_mul_besselJ_sq (z : ℂ) :
    ∑' n : ℕ, ((n : ℂ) + 1) * besselJ (n + 1) z ^ 2 =
      (1 / 2 : ℂ) * z ^ 2 * besselJ 0 z ^ 2 + (1 / 2 : ℂ) * z ^ 2 * besselJ 1 z ^ 2 -
        (1 / 2 : ℂ) * z * besselJ 0 z * besselJ 1 z :=
  (hasSum_succ_mul_besselJ_sq z).tsum_eq

end Complex

namespace Real

/-- Unsigned linear-weighted Bessel square sum (`HasSum`, `Real`):
`∑_{n=0}^∞ n J_n(x)^2 = (1/2) x^2 J_0(x)^2 + (1/2) x^2 J_1(x)^2 - (1/2) x J_0(x) J_1(x)`. -/
theorem hasSum_nat_mul_besselJ_sq (x : ℝ) :
    HasSum (fun n : ℕ ↦ (n : ℝ) * besselJ (n : ℝ) x ^ 2)
      ((1 / 2 : ℝ) * x ^ 2 * besselJ 0 x ^ 2 + (1 / 2 : ℝ) * x ^ 2 * besselJ 1 x ^ 2 -
        (1 / 2 : ℝ) * x * besselJ 0 x * besselJ 1 x) := by
  have hc := Complex.hasSum_re (Complex.hasSum_nat_mul_besselJ_sq (x : ℂ))
  have h0 : Complex.besselJ 0 (x : ℂ) = (besselJ 0 x : ℂ) := by
    simpa using (ofReal_besselJ_natCast 0 x).symm
  have h1 : Complex.besselJ 1 (x : ℂ) = (besselJ 1 x : ℂ) := by
    simpa using (ofReal_besselJ_natCast 1 x).symm
  convert hc using 1
  · ext n
    rw [← ofReal_besselJ_natCast n x, ← Complex.ofReal_natCast, ← Complex.ofReal_pow,
      ← Complex.ofReal_mul, Complex.ofReal_re]
  · rw [h0, h1, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num]
    norm_cast

/-- Unsigned linear-weighted Bessel square sum (`tsum`, `Real`). -/
theorem tsum_nat_mul_besselJ_sq (x : ℝ) :
    ∑' n : ℕ, (n : ℝ) * besselJ (n : ℝ) x ^ 2 =
      (1 / 2 : ℝ) * x ^ 2 * besselJ 0 x ^ 2 + (1 / 2 : ℝ) * x ^ 2 * besselJ 1 x ^ 2 -
        (1 / 2 : ℝ) * x * besselJ 0 x * besselJ 1 x :=
  (hasSum_nat_mul_besselJ_sq x).tsum_eq

/-- Shifted unsigned linear-weighted Bessel square sum starting at `n = 0` (`HasSum`, `Real`). -/
theorem hasSum_succ_mul_besselJ_sq (x : ℝ) :
    HasSum (fun n : ℕ ↦ ((n : ℝ) + 1) * besselJ (n + 1) x ^ 2)
      ((1 / 2 : ℝ) * x ^ 2 * besselJ 0 x ^ 2 + (1 / 2 : ℝ) * x ^ 2 * besselJ 1 x ^ 2 -
        (1 / 2 : ℝ) * x * besselJ 0 x * besselJ 1 x) := by
  simpa [Nat.cast_add, Nat.cast_one] using (hasSum_nat_add_iff' 1).2 (hasSum_nat_mul_besselJ_sq x)

/-- Shifted unsigned linear-weighted Bessel square sum starting at `n = 0` (`tsum`, `Real`). -/
theorem tsum_succ_mul_besselJ_sq (x : ℝ) :
    ∑' n : ℕ, ((n : ℝ) + 1) * besselJ (n + 1) x ^ 2 =
      (1 / 2 : ℝ) * x ^ 2 * besselJ 0 x ^ 2 + (1 / 2 : ℝ) * x ^ 2 * besselJ 1 x ^ 2 -
        (1 / 2 : ℝ) * x * besselJ 0 x * besselJ 1 x :=
  (hasSum_succ_mul_besselJ_sq x).tsum_eq

end Real

/-! ### Origin values and nontrivial sign/separation witnesses -/

namespace Complex

/-- Vanishing of the unsigned linear-weighted Bessel square sum at `z = 0`. -/
theorem tsum_nat_mul_besselJ_sq_zero : ∑' n : ℕ, (n : ℂ) * besselJ n 0 ^ 2 = 0 := by
  rw [tsum_nat_mul_besselJ_sq]; simp

/-- Vanishing of the alternating linear-weighted Bessel square sum at `z = 0`. -/
theorem tsum_nat_mul_neg_one_pow_besselJ_sq_zero :
    ∑' n : ℕ, (n : ℂ) * (-1 : ℂ) ^ n * besselJ n 0 ^ 2 = 0 := by
  rw [tsum_nat_mul_neg_one_pow_besselJ_sq]; simp

end Complex

namespace Real

/-- Vanishing of the unsigned linear-weighted Bessel square sum at `x = 0`. -/
theorem tsum_nat_mul_besselJ_sq_zero : ∑' n : ℕ, (n : ℝ) * besselJ (n : ℝ) 0 ^ 2 = 0 := by
  rw [tsum_nat_mul_besselJ_sq]; simp

/-- Vanishing of the alternating linear-weighted Bessel square sum at `x = 0`. -/
theorem tsum_nat_mul_neg_one_pow_besselJ_sq_zero :
    ∑' n : ℕ, (n : ℝ) * (-1 : ℝ) ^ n * besselJ (n : ℝ) 0 ^ 2 = 0 := by
  rw [tsum_nat_mul_neg_one_pow_besselJ_sq]; simp

/-- Strict positivity `0 < J_0(1)` from the convergent alternating Bessel series. -/
theorem besselJ_zero_one_pos : 0 < besselJ 0 1 := by
  have hs := hasSum_besselJ_natCast 0 1
  have hsum : Summable fun j : ℕ ↦ (-1 : ℝ) ^ j * (1 / 2 : ℝ) ^ (2 * j + 0) / (j ! * (j + 0)!) :=
    hs.summable
  have hshift := ((hasSum_nat_add_iff' 1).2 hs).tsum_eq
  rw [Finset.sum_range_one] at hshift
  have htail_le : ∑' m : ℕ,
      |(-1 : ℝ) ^ (m + 1) * (1 / 2 : ℝ) ^ (2 * (m + 1) + 0) / ((m + 1)! * (m + 1 + 0)!)| ≤
        1 / 3 := by
    have hgeom : HasSum (fun m : ℕ ↦ (1 / 4 : ℝ) * (1 / 4 : ℝ) ^ m) (1 / 3 : ℝ) := by
      rw [show (1 / 3 : ℝ) = (1 / 4 : ℝ) * (1 - 1 / 4 : ℝ)⁻¹ by norm_num]
      exact (hasSum_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 4 : ℝ) < 1)).mul_left
        (1 / 4 : ℝ)
    have hpt (m : ℕ) :
        |(-1 : ℝ) ^ (m + 1) * (1 / 2 : ℝ) ^ (2 * (m + 1) + 0) / ((m + 1)! * (m + 1 + 0)!)| ≤
          (1 / 4 : ℝ) * (1 / 4 : ℝ) ^ m := by
      have hfac1 : (1 : ℝ) ≤ ((m + 1).factorial : ℝ) := Nat.one_le_cast.mpr (Nat.factorial_pos _)
      have hpow : (1 / 2 : ℝ) ^ (2 * (m + 1) + 0) = (1 / 4 : ℝ) * (1 / 4 : ℝ) ^ m := by
        rw [add_zero, pow_mul, pow_succ']; norm_num
      rw [abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_nonneg (by positivity), abs_of_pos (by positivity), hpow]
      exact div_le_self (by positivity) (by nlinarith)
    have hs_tail : Summable fun m : ℕ ↦
        |(-1 : ℝ) ^ (m + 1) * (1 / 2 : ℝ) ^ (2 * (m + 1) + 0) / ((m + 1)! * (m + 1 + 0)!)| :=
      hgeom.summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) hpt
    exact (Summable.tsum_le_tsum hpt hs_tail hgeom.summable).trans hgeom.tsum_eq.le
  have hnorm_tail :
      |∑' m : ℕ, (-1 : ℝ) ^ (m + 1) * (1 / 2 : ℝ) ^ (2 * (m + 1) + 0) /
          ((m + 1)! * (m + 1 + 0)!)| ≤ 1 / 3 := by
    have hs_tail_raw := (summable_nat_add_iff 1).2 hsum
    exact (norm_tsum_le_tsum_norm hs_tail_raw.norm).trans htail_le
  have h0 : (-1 : ℝ) ^ 0 * (1 / 2 : ℝ) ^ (2 * 0 + 0) / (0 ! * (0 + 0)!) = 1 := by norm_num
  linarith [hshift, h0, (abs_le.mp hnorm_tail).1]

/-- Strict positivity `0 < J_1(1)` from the convergent alternating Bessel series. -/
theorem besselJ_one_one_pos : 0 < besselJ 1 1 := by
  have hs := hasSum_besselJ_natCast 1 1
  have hsum : Summable fun j : ℕ ↦ (-1 : ℝ) ^ j * (1 / 2 : ℝ) ^ (2 * j + 1) / (j ! * (j + 1)!) :=
    hs.summable
  have hshift := ((hasSum_nat_add_iff' 1).2 hs).tsum_eq
  rw [Finset.sum_range_one] at hshift
  have htail_le : ∑' m : ℕ,
      |(-1 : ℝ) ^ (m + 1) * (1 / 2 : ℝ) ^ (2 * (m + 1) + 1) / ((m + 1)! * (m + 1 + 1)!)| ≤
        1 / 12 := by
    have hgeom : HasSum (fun m : ℕ ↦ (1 / 16 : ℝ) * (1 / 4 : ℝ) ^ m) (1 / 12 : ℝ) := by
      rw [show (1 / 12 : ℝ) = (1 / 16 : ℝ) * (1 - 1 / 4 : ℝ)⁻¹ by norm_num]
      exact (hasSum_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 4 : ℝ) < 1)).mul_left
        (1 / 16 : ℝ)
    have hpt (m : ℕ) :
        |(-1 : ℝ) ^ (m + 1) * (1 / 2 : ℝ) ^ (2 * (m + 1) + 1) / ((m + 1)! * (m + 1 + 1)!)| ≤
          (1 / 16 : ℝ) * (1 / 4 : ℝ) ^ m := by
      have hfac1 : (1 : ℝ) ≤ ((m + 1).factorial : ℝ) := Nat.one_le_cast.mpr (Nat.factorial_pos _)
      have hfac2 : (2 : ℝ) ≤ ((m + 2).factorial : ℝ) := by
        exact_mod_cast (by
          calc 2 = Nat.factorial 2 := by decide
            _ ≤ Nat.factorial (m + 2) := Nat.factorial_le (by omega))
      have hpow : (1 / 2 : ℝ) ^ (2 * (m + 1) + 1) = (1 / 8 : ℝ) * (1 / 4 : ℝ) ^ m := by
        rw [pow_add, pow_mul, pow_succ', pow_one]
        norm_num
        ring
      rw [abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_nonneg (by positivity), abs_of_pos (by positivity), hpow]
      calc
        (1 / 8 : ℝ) * (1 / 4 : ℝ) ^ m / (((m + 1).factorial : ℝ) * (m + 1 + 1).factorial)
            ≤ (1 / 8 : ℝ) * (1 / 4 : ℝ) ^ m / (1 * 2) := by
              gcongr
        _ = (1 / 16 : ℝ) * (1 / 4 : ℝ) ^ m := by ring
    have hs_tail : Summable fun m : ℕ ↦
        |(-1 : ℝ) ^ (m + 1) * (1 / 2 : ℝ) ^ (2 * (m + 1) + 1) / ((m + 1)! * (m + 1 + 1)!)| :=
      hgeom.summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) hpt
    exact (Summable.tsum_le_tsum hpt hs_tail hgeom.summable).trans hgeom.tsum_eq.le
  have hnorm_tail :
      |∑' m : ℕ, (-1 : ℝ) ^ (m + 1) * (1 / 2 : ℝ) ^ (2 * (m + 1) + 1) /
          ((m + 1)! * (m + 1 + 1)!)| ≤ 1 / 12 := by
    have hs_tail_raw := (summable_nat_add_iff 1).2 hsum
    exact (norm_tsum_le_tsum_norm hs_tail_raw.norm).trans htail_le
  have h0 : (-1 : ℝ) ^ 0 * (1 / 2 : ℝ) ^ (2 * 0 + 1) / (0 ! * (0 + 1)!) = 1 / 2 := by norm_num
  linarith [hshift, h0, (abs_le.mp hnorm_tail).1]

/-- The unsigned linear-weighted Bessel square sum is strictly positive if and only if `x ≠ 0`. -/
theorem tsum_nat_mul_besselJ_sq_pos_iff (x : ℝ) :
    0 < ∑' n : ℕ, (n : ℝ) * besselJ (n : ℝ) x ^ 2 ↔ x ≠ 0 := by
  constructor
  · rintro hpos rfl
    rw [tsum_nat_mul_besselJ_sq_zero] at hpos
    exact lt_irrefl 0 hpos
  · intro hx
    have hs := summable_nat_mul_besselJ_sq x
    have hnn : 0 ≤ ∑' n : ℕ, (n : ℝ) * besselJ (n : ℝ) x ^ 2 :=
      tsum_nonneg fun n ↦ by positivity
    refine hnn.lt_of_ne' fun hzero ↦ ?_
    have hle1 : (1 : ℝ) * besselJ 1 x ^ 2 ≤ 0 := by
      simpa [hzero] using hs.le_tsum 1 (fun n _ ↦ by positivity)
    have hle2 : (2 : ℝ) * besselJ 2 x ^ 2 ≤ 0 := by
      simpa [hzero] using hs.le_tsum 2 (fun n _ ↦ by positivity)
    have hj1 : besselJ 1 x = 0 := sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _))
    have hj2 : besselJ 2 x = 0 := sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _))
    have hrec := two_mul_self_mul_besselJ 1 x
    rw [hj1, show (1 : ℝ) - 1 = 0 by norm_num, show (1 : ℝ) + 1 = 2 by norm_num, hj2] at hrec
    have hj0 : besselJ 0 x = 0 := by
      have hmul : x * besselJ 0 x = 0 := by linarith
      exact (mul_eq_zero.mp hmul).resolve_left hx
    have hall : ∀ n : ℕ, besselJ (n : ℝ) x = 0 := fun n ↦ by
      rcases n with _ | m
      · simpa using hj0
      · have hlem := hs.le_tsum (m + 1) (fun k _ ↦ by positivity)
        rw [hzero] at hlem
        have hpos_c : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
        have hsq0 : besselJ ((m + 1 : ℕ) : ℝ) x ^ 2 = 0 :=
          le_antisymm (nonpos_of_mul_nonpos_right hlem hpos_c) (sq_nonneg _)
        exact sq_eq_zero_iff.mp hsq0
    have hall_int : ∀ n : ℤ, besselJ (n : ℝ) x = 0 := fun n ↦ by
      obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg n
      · simpa using hall m
      · rw [besselJ_neg_int, Int.cast_natCast, hall m, mul_zero]
    have h1 := (hasSum_besselJ_sq x).tsum_eq
    have h0 : ∑' n : ℤ, besselJ (n : ℝ) x ^ 2 = 0 := by
      simp [hall_int]
    linarith

/-- Strict positivity witness at `x = 1` for the unsigned linear-weighted Bessel square sum. -/
theorem tsum_nat_mul_besselJ_sq_one_pos :
    0 < ∑' n : ℕ, (n : ℝ) * besselJ (n : ℝ) 1 ^ 2 :=
  (tsum_nat_mul_besselJ_sq_pos_iff 1).mpr one_ne_zero

/-- Strict negativity witness at `x = 1` for the alternating linear-weighted Bessel square sum. -/
theorem tsum_nat_mul_neg_one_pow_besselJ_sq_one_neg :
    ∑' n : ℕ, (n : ℝ) * (-1 : ℝ) ^ n * besselJ (n : ℝ) 1 ^ 2 < 0 := by
  rw [tsum_nat_mul_neg_one_pow_besselJ_sq]
  have h0 := besselJ_zero_one_pos
  have h1 := besselJ_one_one_pos
  nlinarith

end Real

end
