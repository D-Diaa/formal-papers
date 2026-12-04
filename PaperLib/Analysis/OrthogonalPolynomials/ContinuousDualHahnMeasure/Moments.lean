module

public import PaperLib.Analysis.OrthogonalPolynomials.ContinuousDualHahnMeasure.TotalMass

import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

/-!
# Pochhammer Moment Identities for the Continuous Dual Hahn Orthogonality Measure

This module derives the one-step parameter shift identities and iterated Pochhammer moment
evaluations for the continuous dual Hahn orthogonality functional
`ContinuousDualHahn.functional`:
$$
  \Lambda_{a,b,c}\bigl((x + i y)_k (x - i y)_k\bigr)
$$
for `x ∈ {a, b, c}` and for simultaneous shifts in `(a, b)`, `(a, c)`, and `(b, c)`.

Each one-step shift multiplies a test function `f(y)` by `(x + i y)(x - i y)` (which equals
`x² + y²` on the continuous spectrum `y > 0` and `(x - c - j)(x + c + j)` at the discrete mass
points `y = i(c + j)`), transforming `functional a b c` into `functional` with the corresponding
parameter incremented by `1`. Combining iterated shifts with the master total-mass identity
`ContinuousDualHahn.functional_one_eq_gamma_prod` yields the closed-form Gamma product formulas
for all Pochhammer moments.

## Main declarations

* `ContinuousDualHahn.discreteMass_add_one_a`: one-step `a ↦ a + 1` shift identity for
  `discreteMass`.
* `ContinuousDualHahn.functional_mul_shift_a`, `ContinuousDualHahn.functional_mul_shift_b`,
  `ContinuousDualHahn.functional_mul_shift_c`: one-step functional shift identities for
  arbitrary test functions `f : ℂ → ℂ`.
* `ContinuousDualHahn.functional_pochhammer_shift_a`,
  `ContinuousDualHahn.functional_pochhammer_shift_b`,
  `ContinuousDualHahn.functional_pochhammer_shift_c`: iterated Pochhammer shift identities for
  arbitrary test functions `f : ℂ → ℂ`.
* `ContinuousDualHahn.functional_pochhammer_a`, `ContinuousDualHahn.functional_pochhammer_b`,
  `ContinuousDualHahn.functional_pochhammer_c`, `ContinuousDualHahn.functional_pochhammer_ac`,
  `ContinuousDualHahn.functional_pochhammer_ab`, `ContinuousDualHahn.functional_pochhammer_bc`:
  closed-form Pochhammer moment evaluations.
-/

public section

open Complex MeasureTheory Finset
open scoped Nat Real

namespace ContinuousDualHahn

/-! ### Section 1: Algebraic Helpers and Discrete-Mass Shift in `a` -/

private lemma prod_range_add_eq_pochhammer (z : ℂ) (k : ℕ) :
    ∏ m ∈ Finset.range k, (z + (m : ℂ)) = (ascPochhammer ℂ k).eval z := by
  induction k with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, ih, ascPochhammer_succ_right]
    simp

private lemma pochhammer_mul_pair_succ (x : ℝ) (k : ℕ) (z : ℂ) :
    (ascPochhammer ℂ (k + 1)).eval ((x : ℂ) + Complex.I * z) *
        (ascPochhammer ℂ (k + 1)).eval ((x : ℂ) - Complex.I * z) =
      (((x : ℂ) + Complex.I * z) * ((x : ℂ) - Complex.I * z)) *
        ((ascPochhammer ℂ k).eval (((x + 1 : ℝ) : ℂ) + Complex.I * z) *
          (ascPochhammer ℂ k).eval (((x + 1 : ℝ) : ℂ) - Complex.I * z)) := by
  have h1 : (ascPochhammer ℂ (k + 1)).eval ((x : ℂ) + Complex.I * z) =
      ((x : ℂ) + Complex.I * z) * (ascPochhammer ℂ k).eval (((x + 1 : ℝ) : ℂ) + Complex.I * z) := by
    rw [ascPochhammer_succ_left]
    simp only [Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_comp, Polynomial.eval_add,
      Polynomial.eval_one]
    congr 2; push_cast; ring
  have h2 : (ascPochhammer ℂ (k + 1)).eval ((x : ℂ) - Complex.I * z) =
      ((x : ℂ) - Complex.I * z) * (ascPochhammer ℂ k).eval (((x + 1 : ℝ) : ℂ) - Complex.I * z) := by
    rw [ascPochhammer_succ_left]
    simp only [Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_comp, Polynomial.eval_add,
      Polynomial.eval_one]
    congr 2; push_cast; ring
  rw [h1, h2]; ring

/-- One-step shift `a ↦ a + 1` of the `j`-th discrete mass:
`discreteMass (a + 1) b c j = (a - c - j)(a + c + j) discreteMass a b c j`
for `a > 0`, `a + c ≠ 0`, and `j < massCount c`. -/
theorem discreteMass_add_one_a {a b c : ℝ} (ha : 0 < a)
    (hac0 : a + c ≠ 0) {j : ℕ} (hj : j < massCount c) :
    discreteMass (a + 1) b c j =
      ((a : ℂ) - c - j) * ((a : ℂ) + c + j) * discreteMass a b c j := by
  have hcj : c + (j : ℝ) < 0 := (lt_massCount_iff c j).mp hj
  have hc : c < 0 := by linarith [Nat.cast_nonneg (α := ℝ) j]
  have hne_ac : (a : ℂ) + c ≠ 0 := by
    intro h
    have hre := congrArg Complex.re h
    simp only [Complex.add_re, Complex.ofReal_re, Complex.zero_re] at hre
    exact hac0 hre
  have hne_amc : (a : ℂ) - c ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have hne_cma : (c : ℂ) - a ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have hne_cmaj : (c : ℂ) - a + j ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have hGa_plus : Complex.Gamma (((a + 1 : ℝ) : ℂ) + c) =
      ((a : ℂ) + c) * Complex.Gamma ((a : ℂ) + c) := by
    rw [show ((a + 1 : ℝ) : ℂ) + c = ((a : ℂ) + c) + 1 by push_cast; ring,
      Complex.Gamma_add_one _ hne_ac]
  have hGa_minus : Complex.Gamma (((a + 1 : ℝ) : ℂ) - c) =
      ((a : ℂ) - c) * Complex.Gamma ((a : ℂ) - c) := by
    rw [show ((a + 1 : ℝ) : ℂ) - c = ((a : ℂ) - c) + 1 by push_cast; ring,
      Complex.Gamma_add_one _ hne_amc]
  have hP_ac : ((a : ℂ) + c) * (ascPochhammer ℂ j).eval (((a + 1 : ℝ) : ℂ) + c) =
      ((a : ℂ) + c + j) * (ascPochhammer ℂ j).eval ((a : ℂ) + c) := by
    have h := ascPochhammer_eval_succ (S := ℂ) j ((a : ℂ) + c)
    rw [show ((a + 1 : ℝ) : ℂ) + c = ((a : ℂ) + c) + 1 by push_cast; ring]
    linear_combination h
  have hP_ca : ((c : ℂ) - a) * (ascPochhammer ℂ j).eval ((c : ℂ) - a + 1) =
      ((c : ℂ) - a + j) * (ascPochhammer ℂ j).eval ((c : ℂ) - ((a + 1 : ℝ) : ℂ) + 1) := by
    have h := ascPochhammer_eval_succ (S := ℂ) j ((c : ℂ) - a)
    rw [show (c : ℂ) - ((a + 1 : ℝ) : ℂ) + 1 = (c : ℂ) - a by push_cast; ring]
    linear_combination h
  have hP_ne (r : ℝ) (hr : ∀ k : ℕ, k < j → r + k ≠ 0) :
      (ascPochhammer ℂ j).eval (r : ℂ) ≠ 0 := by
    rw [← prod_range_add_eq_pochhammer]
    refine Finset.prod_ne_zero_iff.mpr fun k hk h0 ↦ ?_
    have hre := congrArg Complex.re h0
    simp only [Complex.add_re, Complex.ofReal_re, Complex.natCast_re, Complex.zero_re] at hre
    exact hr k (Finset.mem_range.mp hk) hre
  have hne_Pca : (ascPochhammer ℂ j).eval ((c : ℂ) - a + 1) ≠ 0 := by
    rw [show (c : ℂ) - a + 1 = ((c - a + 1 : ℝ) : ℂ) by push_cast; ring]
    exact hP_ne (c - a + 1) fun k hk ↦ by
      have hk1 : (k + 1 : ℝ) ≤ j := by exact_mod_cast hk
      linarith
  have hP_ac_eq : (ascPochhammer ℂ j).eval (((a + 1 : ℝ) : ℂ) + c) =
      ((a : ℂ) + c + j) * (ascPochhammer ℂ j).eval ((a : ℂ) + c) / ((a : ℂ) + c) := by
    rw [eq_div_iff hne_ac]; linear_combination hP_ac
  have hP_ca_eq : (ascPochhammer ℂ j).eval ((c : ℂ) - ((a + 1 : ℝ) : ℂ) + 1) =
      ((c : ℂ) - a) * (ascPochhammer ℂ j).eval ((c : ℂ) - a + 1) / ((c : ℂ) - a + j) := by
    rw [eq_div_iff hne_cmaj]; linear_combination -hP_ca
  rw [discreteMass_def, discreteMass_def, hGa_plus, hGa_minus, hP_ac_eq, hP_ca_eq]
  have hne_den : (j ! : ℂ) * (ascPochhammer ℂ j).eval (c : ℂ) *
      (ascPochhammer ℂ j).eval ((c : ℂ) - a + 1) *
      (ascPochhammer ℂ j).eval ((c : ℂ) - b + 1) = 0 ∨
      (j ! : ℂ) * (ascPochhammer ℂ j).eval (c : ℂ) *
      (ascPochhammer ℂ j).eval ((c : ℂ) - a + 1) *
      (ascPochhammer ℂ j).eval ((c : ℂ) - b + 1) ≠ 0 := eq_or_ne _ 0
  rcases hne_den with hzero | hnz
  · -- If a shared denominator factor `(c-b+1)_j` vanished, both sides vanish (division by 0)
    have hzero' : (j ! : ℂ) * (ascPochhammer ℂ j).eval (c : ℂ) *
        (((c : ℂ) - a) * (ascPochhammer ℂ j).eval ((c : ℂ) - a + 1) / ((c : ℂ) - a + j)) *
        (ascPochhammer ℂ j).eval ((c : ℂ) - b + 1) = 0 := by
      have h1 : (j ! : ℂ) * (ascPochhammer ℂ j).eval (c : ℂ) *
          (((c : ℂ) - a) * (ascPochhammer ℂ j).eval ((c : ℂ) - a + 1) / ((c : ℂ) - a + j)) *
          (ascPochhammer ℂ j).eval ((c : ℂ) - b + 1) =
        (((c : ℂ) - a) / ((c : ℂ) - a + j)) *
          ((j ! : ℂ) * (ascPochhammer ℂ j).eval (c : ℂ) *
            (ascPochhammer ℂ j).eval ((c : ℂ) - a + 1) *
            (ascPochhammer ℂ j).eval ((c : ℂ) - b + 1)) := by ring
      rw [h1, hzero, mul_zero]
    rw [hzero, hzero', div_zero, div_zero, mul_zero, mul_zero, mul_zero]
  · have hGm2c : Complex.Gamma (-2 * (c : ℂ)) ≠ 0 :=
      Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)
    have hfac_ne : (j ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
    have hPc_ne : (ascPochhammer ℂ j).eval (c : ℂ) ≠ 0 := fun h ↦ hnz (by simp [h])
    have hPcb_ne : (ascPochhammer ℂ j).eval ((c : ℂ) - b + 1) ≠ 0 := fun h ↦ hnz (by simp [h])
    field_simp [hne_ac, hne_cma, hne_cmaj, hne_Pca, hGm2c, hfac_ne, hPc_ne, hPcb_ne]
    ring

/-! ### Section 2: One-Step Functional Shift Identities -/

/-- One-step shift `a ↦ a + 1` of `functional`:
`functional a b c (fun y ↦ (a + i y)(a - i y) f y) = functional (a + 1) b c f`
for `a > 0` and `a + c ≠ 0`. -/
theorem functional_mul_shift_a {a b c : ℝ} (ha : 0 < a) (hac0 : a + c ≠ 0) (f : ℂ → ℂ) :
    functional a b c (fun y ↦ ((a : ℂ) + Complex.I * y) * ((a : ℂ) - Complex.I * y) * f y) =
      functional (a + 1) b c f := by
  have hcont : contIntegral a b c
        (fun y ↦ ((a : ℂ) + Complex.I * y) * ((a : ℂ) - Complex.I * y) * f y) =
      contIntegral (a + 1) b c f := by
    simp only [contIntegral_def]
    congr 1
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
    rw [weight_add_one_a a b c y]
    have hpair : ((a : ℂ) + Complex.I * (y : ℂ)) * ((a : ℂ) - Complex.I * (y : ℂ)) =
        (((a ^ 2 + y ^ 2 : ℝ) : ℂ)) := by
      push_cast; linear_combination -((y : ℂ) ^ 2) * Complex.I_sq
    rw [hpair]
    push_cast
    ring
  rw [functional_def, functional_def, hcont]
  congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj_lt : j < massCount c := Finset.mem_range.mp hj
  rw [discreteMass_add_one_a ha hac0 hj_lt]
  have hpair : ((a : ℂ) + Complex.I * massPoint c j) * ((a : ℂ) - Complex.I * massPoint c j) =
      ((a : ℂ) - c - j) * ((a : ℂ) + c + j) := by
    rw [massPoint_def]
    have h1 : (a : ℂ) + Complex.I * (Complex.I * ((c : ℂ) + j)) = (a : ℂ) - c - j := by
      rw [← mul_assoc, Complex.I_mul_I]; ring
    have h2 : (a : ℂ) - Complex.I * (Complex.I * ((c : ℂ) + j)) = (a : ℂ) + c + j := by
      rw [← mul_assoc, Complex.I_mul_I]; ring
    rw [h1, h2]
  rw [hpair]
  ring

/-- One-step shift `b ↦ b + 1` of `functional`:
`functional a b c (fun y ↦ (b + i y)(b - i y) f y) = functional a (b + 1) c f`. -/
theorem functional_mul_shift_b {a b c : ℝ} (hb : 0 < b) (hbc0 : b + c ≠ 0) (f : ℂ → ℂ) :
    functional a b c (fun y ↦ ((b : ℂ) + Complex.I * y) * ((b : ℂ) - Complex.I * y) * f y) =
      functional a (b + 1) c f := by
  rw [functional_swap_ab a b c, functional_mul_shift_a hb hbc0 f, functional_swap_ab]

/-- One-step shift `c ↦ c + 1` of `functional`:
`functional a b c (fun y ↦ (c + i y)(c - i y) f y) = functional a b (c + 1) f`
for `a > 0`, `b > 0`, `a + c ≠ 0`, `b + c ≠ 0`. -/
theorem functional_mul_shift_c {a b c : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hac0 : a + c ≠ 0) (hbc0 : b + c ≠ 0) (f : ℂ → ℂ) :
    functional a b c (fun y ↦ ((c : ℂ) + Complex.I * y) * ((c : ℂ) - Complex.I * y) * f y) =
      functional a b (c + 1) f := by
  have hcont : contIntegral a b c
        (fun y ↦ ((c : ℂ) + Complex.I * y) * ((c : ℂ) - Complex.I * y) * f y) =
      contIntegral a b (c + 1) f := by
    simp only [contIntegral_def]
    congr 1
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
    rw [weight_add_one_c a b c y]
    have hpair : ((c : ℂ) + Complex.I * (y : ℂ)) * ((c : ℂ) - Complex.I * (y : ℂ)) =
        (((c ^ 2 + y ^ 2 : ℝ) : ℂ)) := by
      push_cast; linear_combination -((y : ℂ) ^ 2) * Complex.I_sq
    rw [hpair]
    push_cast
    ring
  rw [functional_def, functional_def, hcont]
  congr 1
  by_cases hc : c < 0
  · rw [massCount_add_one_of_neg hc, Finset.sum_range_succ']
    have hzero : ((c : ℂ) + Complex.I * massPoint c 0) * ((c : ℂ) - Complex.I * massPoint c 0) =
        0 := by
      rw [massPoint_def]
      have h1 : (c : ℂ) + Complex.I * (Complex.I * ((c : ℂ) + (0 : ℕ))) = 0 := by
        rw [← mul_assoc, Complex.I_mul_I]; simp
      rw [h1, zero_mul]
    rw [hzero, zero_mul, mul_zero, add_zero]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hm_lt : m < massCount (c + 1) := Finset.mem_range.mp hm
    rw [discreteMass_add_one_c_eq ha hb hac0 hbc0 m hm_lt]
    have hpt : massPoint c (m + 1) = massPoint (c + 1) m := by
      simp only [massPoint_def]; push_cast; ring
    have hpair : ((c : ℂ) + Complex.I * massPoint c (m + 1)) *
          ((c : ℂ) - Complex.I * massPoint c (m + 1)) =
        (-(m + 1 : ℂ)) * (2 * (c : ℂ) + (m + 1 : ℂ)) := by
      rw [massPoint_def]
      have h1 : (c : ℂ) + Complex.I * (Complex.I * ((c : ℂ) + ((m + 1 : ℕ) : ℂ))) =
          -(m + 1 : ℂ) := by
        rw [← mul_assoc, Complex.I_mul_I]; push_cast; ring
      have h2 : (c : ℂ) - Complex.I * (Complex.I * ((c : ℂ) + ((m + 1 : ℕ) : ℂ))) =
          2 * (c : ℂ) + (m + 1 : ℂ) := by
        rw [← mul_assoc, Complex.I_mul_I]; push_cast; ring
      rw [h1, h2]
    rw [hpair, hpt]
    ring
  · push Not at hc
    rw [massCount_eq_zero_of_nonneg hc, massCount_eq_zero_of_nonneg (by linarith)]
    simp

/-! ### Section 3: Iterated Pochhammer Shifts and Closed-Form Moments -/

/-- Iterated Pochhammer shift `a ↦ a + k` of `functional` for any test function `f`. -/
theorem functional_pochhammer_shift_a {a b c : ℝ} (ha : 0 < a) (k : ℕ)
    (hac : ∀ m : ℕ, m < k → a + c + m ≠ 0) (f : ℂ → ℂ) :
    functional a b c (fun y ↦
        (ascPochhammer ℂ k).eval ((a : ℂ) + Complex.I * y) *
        (ascPochhammer ℂ k).eval ((a : ℂ) - Complex.I * y) * f y) =
      functional (a + k) b c f := by
  induction k generalizing a with
  | zero => simp
  | succ n ih =>
    have hac0 : a + c ≠ 0 := by simpa using hac 0 (Nat.zero_lt_succ n)
    have h1 : (fun y : ℂ ↦
          (ascPochhammer ℂ (n + 1)).eval ((a : ℂ) + Complex.I * y) *
          (ascPochhammer ℂ (n + 1)).eval ((a : ℂ) - Complex.I * y) * f y) =
        fun y : ℂ ↦ (((a : ℂ) + Complex.I * y) * ((a : ℂ) - Complex.I * y)) *
          ((ascPochhammer ℂ n).eval (((a + 1 : ℝ) : ℂ) + Complex.I * y) *
            (ascPochhammer ℂ n).eval (((a + 1 : ℝ) : ℂ) - Complex.I * y) * f y) := by
      ext y
      rw [pochhammer_mul_pair_succ a n y, mul_assoc]
    rw [h1, functional_mul_shift_a ha hac0]
    have hih := ih (a := a + 1) (by linarith) (fun m hm h0 ↦
      hac (m + 1) (Nat.succ_lt_succ hm) (by push_cast; linarith))
    rw [hih, show a + 1 + (n : ℝ) = a + ((n + 1 : ℕ) : ℝ) by push_cast; ring]

/-- Iterated Pochhammer shift `b ↦ b + k` of `functional` for any test function `f`. -/
theorem functional_pochhammer_shift_b {a b c : ℝ} (hb : 0 < b) (k : ℕ)
    (hbc : ∀ m : ℕ, m < k → b + c + m ≠ 0) (f : ℂ → ℂ) :
    functional a b c (fun y ↦
        (ascPochhammer ℂ k).eval ((b : ℂ) + Complex.I * y) *
        (ascPochhammer ℂ k).eval ((b : ℂ) - Complex.I * y) * f y) =
      functional a (b + k) c f := by
  rw [functional_swap_ab a b c, functional_pochhammer_shift_a hb k hbc f, functional_swap_ab]

/-- Iterated Pochhammer shift `c ↦ c + k` of `functional` for any test function `f`. -/
theorem functional_pochhammer_shift_c {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (k : ℕ)
    (hac : ∀ m : ℕ, m < k → a + c + m ≠ 0) (hbc : ∀ m : ℕ, m < k → b + c + m ≠ 0) (f : ℂ → ℂ) :
    functional a b c (fun y ↦
        (ascPochhammer ℂ k).eval ((c : ℂ) + Complex.I * y) *
        (ascPochhammer ℂ k).eval ((c : ℂ) - Complex.I * y) * f y) =
      functional a b (c + k) f := by
  induction k generalizing c with
  | zero => simp
  | succ n ih =>
    have hac0 : a + c ≠ 0 := by simpa using hac 0 (Nat.zero_lt_succ n)
    have hbc0 : b + c ≠ 0 := by simpa using hbc 0 (Nat.zero_lt_succ n)
    have h1 : (fun y : ℂ ↦
          (ascPochhammer ℂ (n + 1)).eval ((c : ℂ) + Complex.I * y) *
          (ascPochhammer ℂ (n + 1)).eval ((c : ℂ) - Complex.I * y) * f y) =
        fun y : ℂ ↦ (((c : ℂ) + Complex.I * y) * ((c : ℂ) - Complex.I * y)) *
          ((ascPochhammer ℂ n).eval (((c + 1 : ℝ) : ℂ) + Complex.I * y) *
            (ascPochhammer ℂ n).eval (((c + 1 : ℝ) : ℂ) - Complex.I * y) * f y) := by
      ext y
      rw [pochhammer_mul_pair_succ c n y, mul_assoc]
    rw [h1, functional_mul_shift_c ha hb hac0 hbc0]
    have hih := ih (c := c + 1)
      (fun m hm h0 ↦ hac (m + 1) (Nat.succ_lt_succ hm) (by push_cast; linarith))
      (fun m hm h0 ↦ hbc (m + 1) (Nat.succ_lt_succ hm) (by push_cast; linarith))
    rw [hih, show c + 1 + (n : ℝ) = c + ((n + 1 : ℕ) : ℝ) by push_cast; ring]

/-- Pochhammer moment in `a`:
`functional a b c (fun y ↦ (a + i y)_k (a - i y)_k) = Γ(a + b + k) Γ(a + c + k) Γ(b + c)`. -/
theorem functional_pochhammer_a {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (k : ℕ)
    (hac : ∀ m : ℕ, a + c + m ≠ 0) (hbc : ∀ m : ℕ, b + c + m ≠ 0) :
    functional a b c (fun y ↦
        (ascPochhammer ℂ k).eval ((a : ℂ) + Complex.I * y) *
        (ascPochhammer ℂ k).eval ((a : ℂ) - Complex.I * y)) =
      Complex.Gamma (a + b + k) * Complex.Gamma (a + c + k) * Complex.Gamma (b + c) := by
  have hshift := functional_pochhammer_shift_a (b := b) (c := c) ha k (fun m _ ↦ hac m) (fun _ ↦ 1)
  simp only [mul_one] at hshift
  rw [hshift, functional_one_eq_gamma_prod (by positivity) hb
    (fun m h0 ↦ hac (k + m) (by push_cast; linarith)) hbc]
  push_cast
  have h1 : (a : ℂ) + (k : ℂ) + (b : ℂ) = (a : ℂ) + (b : ℂ) + (k : ℂ) := by ring
  have h2 : (a : ℂ) + (k : ℂ) + (c : ℂ) = (a : ℂ) + (c : ℂ) + (k : ℂ) := by ring
  rw [h1, h2]

/-- Pochhammer moment in `b`:
`functional a b c (fun y ↦ (b + i y)_k (b - i y)_k) = Γ(a + b + k) Γ(a + c) Γ(b + c + k)`. -/
theorem functional_pochhammer_b {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (k : ℕ)
    (hac : ∀ m : ℕ, a + c + m ≠ 0) (hbc : ∀ m : ℕ, b + c + m ≠ 0) :
    functional a b c (fun y ↦
        (ascPochhammer ℂ k).eval ((b : ℂ) + Complex.I * y) *
        (ascPochhammer ℂ k).eval ((b : ℂ) - Complex.I * y)) =
      Complex.Gamma (a + b + k) * Complex.Gamma (a + c) * Complex.Gamma (b + c + k) := by
  rw [functional_swap_ab, functional_pochhammer_a hb ha k hbc hac]
  have h1 : (b : ℂ) + (a : ℂ) + (k : ℂ) = (a : ℂ) + (b : ℂ) + (k : ℂ) := by ring
  rw [h1]
  ring

/-- Pochhammer moment in `c`:
`functional a b c (fun y ↦ (c + i y)_k (c - i y)_k) = Γ(a + b) Γ(a + c + k) Γ(b + c + k)`. -/
theorem functional_pochhammer_c {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (k : ℕ)
    (hac : ∀ m : ℕ, a + c + m ≠ 0) (hbc : ∀ m : ℕ, b + c + m ≠ 0) :
    functional a b c (fun y ↦
        (ascPochhammer ℂ k).eval ((c : ℂ) + Complex.I * y) *
        (ascPochhammer ℂ k).eval ((c : ℂ) - Complex.I * y)) =
      Complex.Gamma (a + b) * Complex.Gamma (a + c + k) * Complex.Gamma (b + c + k) := by
  have hshift := functional_pochhammer_shift_c ha hb k (fun m _ ↦ hac m) (fun m _ ↦ hbc m)
    (fun _ ↦ 1)
  simp only [mul_one] at hshift
  rw [hshift, functional_one_eq_gamma_prod ha hb
    (fun m h0 ↦ hac (k + m) (by push_cast; linarith))
    (fun m h0 ↦ hbc (k + m) (by push_cast; linarith))]
  push_cast
  have h1 : (a : ℂ) + ((c : ℂ) + (k : ℂ)) = (a : ℂ) + (c : ℂ) + (k : ℂ) := by ring
  have h2 : (b : ℂ) + ((c : ℂ) + (k : ℂ)) = (b : ℂ) + (c : ℂ) + (k : ℂ) := by ring
  rw [h1, h2]

/-- Joint Pochhammer moment in `(a, c)`:
`functional a b c (fun y ↦ (a + iy)_k (a - iy)_k (c + iy)_r (c - iy)_r) =
  Γ(a + b + k) Γ(a + c + k + r) Γ(b + c + r)`. -/
theorem functional_pochhammer_ac {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (k r : ℕ)
    (hac : ∀ m : ℕ, a + c + m ≠ 0) (hbc : ∀ m : ℕ, b + c + m ≠ 0) :
    functional a b c (fun y ↦
        (ascPochhammer ℂ k).eval ((a : ℂ) + Complex.I * y) *
        (ascPochhammer ℂ k).eval ((a : ℂ) - Complex.I * y) *
        ((ascPochhammer ℂ r).eval ((c : ℂ) + Complex.I * y) *
         (ascPochhammer ℂ r).eval ((c : ℂ) - Complex.I * y))) =
      Complex.Gamma (a + b + k) * Complex.Gamma (a + c + k + r) * Complex.Gamma (b + c + r) := by
  rw [functional_pochhammer_shift_a ha k (fun m _ ↦ hac m),
    functional_pochhammer_c (by positivity) hb r
      (fun m h0 ↦ hac (k + m) (by push_cast; linarith)) hbc]
  push_cast
  have h1 : (a : ℂ) + (k : ℂ) + (b : ℂ) = (a : ℂ) + (b : ℂ) + (k : ℂ) := by ring
  have h2 : (a : ℂ) + (k : ℂ) + (c : ℂ) + (r : ℂ) = (a : ℂ) + (c : ℂ) + (k : ℂ) + (r : ℂ) := by
    ring
  rw [h1, h2]

/-- Joint Pochhammer moment in `(a, b)`:
`functional a b c (fun y ↦ (a + iy)_k (a - iy)_k (b + iy)_r (b - iy)_r) =
  Γ(a + b + k + r) Γ(a + c + k) Γ(b + c + r)`. -/
theorem functional_pochhammer_ab {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (k r : ℕ)
    (hac : ∀ m : ℕ, a + c + m ≠ 0) (hbc : ∀ m : ℕ, b + c + m ≠ 0) :
    functional a b c (fun y ↦
        (ascPochhammer ℂ k).eval ((a : ℂ) + Complex.I * y) *
        (ascPochhammer ℂ k).eval ((a : ℂ) - Complex.I * y) *
        ((ascPochhammer ℂ r).eval ((b : ℂ) + Complex.I * y) *
         (ascPochhammer ℂ r).eval ((b : ℂ) - Complex.I * y))) =
      Complex.Gamma (a + b + k + r) * Complex.Gamma (a + c + k) * Complex.Gamma (b + c + r) := by
  rw [functional_pochhammer_shift_a ha k (fun m _ ↦ hac m),
    functional_pochhammer_b (by positivity) hb r
      (fun m h0 ↦ hac (k + m) (by push_cast; linarith)) hbc]
  push_cast
  have h1 : (a : ℂ) + (k : ℂ) + (b : ℂ) + (r : ℂ) = (a : ℂ) + (b : ℂ) + (k : ℂ) + (r : ℂ) := by
    ring
  have h2 : (a : ℂ) + (k : ℂ) + (c : ℂ) = (a : ℂ) + (c : ℂ) + (k : ℂ) := by ring
  rw [h1, h2]

/-- Joint Pochhammer moment in `(b, c)`:
`functional a b c (fun y ↦ (b + iy)_k (b - iy)_k (c + iy)_r (c - iy)_r) =
  Γ(a + b + k) Γ(a + c + r) Γ(b + c + k + r)`. -/
theorem functional_pochhammer_bc {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (k r : ℕ)
    (hac : ∀ m : ℕ, a + c + m ≠ 0) (hbc : ∀ m : ℕ, b + c + m ≠ 0) :
    functional a b c (fun y ↦
        (ascPochhammer ℂ k).eval ((b : ℂ) + Complex.I * y) *
        (ascPochhammer ℂ k).eval ((b : ℂ) - Complex.I * y) *
        ((ascPochhammer ℂ r).eval ((c : ℂ) + Complex.I * y) *
         (ascPochhammer ℂ r).eval ((c : ℂ) - Complex.I * y))) =
      Complex.Gamma (a + b + k) * Complex.Gamma (a + c + r) * Complex.Gamma (b + c + k + r) := by
  rw [functional_swap_ab, functional_pochhammer_ac hb ha k r hbc hac]
  have h1 : (b : ℂ) + (a : ℂ) + (k : ℂ) = (a : ℂ) + (b : ℂ) + (k : ℂ) := by ring
  rw [h1]
  ring

end ContinuousDualHahn
