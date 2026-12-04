module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Rat.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Algebra.BigOperators.ModEq
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Diagonal Padé Approximants to $(1 - z)^{1/4}$

This module constructs the explicit diagonal Padé approximants `(quarticPadeP r, quarticPadeQ r)`
to the binomial function $(1 - z)^{1/4}$, establishes the exact integral representation of the
Padé remainder via iterated integration by parts, derives sharp analytic upper bounds on the
remainder and on the scaled numerator polynomials, proves non-vanishing of the consecutive Padé
determinant away from zero, and proves the $8^r$ denominator-clearing divisibility property for
the binomial coefficients $\binom{r + 1/4}{m}$.

All results are proved unconditionally using only standard Lean axioms.
-/

public section

namespace Complex

open scoped BigOperators

/-- The `r`-th diagonal Padé denominator-side polynomial for $(1 - z)^{1/4}$. -/
noncomputable def quarticPadeP (r : ℕ) : Polynomial ℚ :=
  (-1 : ℚ) ^ r • ∑ j ∈ Finset.range (r + 1),
    Polynomial.C (((r + j).choose r : ℚ) *
      (∏ s ∈ Finset.range (r - j), ((r : ℚ) + 1 / 4 - (s : ℚ))) /
      (Nat.factorial (r - j) : ℚ)) *
    Polynomial.X ^ (r - j) * (1 - Polynomial.X) ^ j

/-- The `r`-th diagonal Padé numerator-side polynomial for $(1 - z)^{1/4}$. -/
noncomputable def quarticPadeQ (r : ℕ) : Polynomial ℚ :=
  ∑ j ∈ Finset.range (r + 1),
    Polynomial.C ((-1 : ℚ) ^ j * ((r + j).choose r : ℚ) *
      (∏ s ∈ Finset.range (r - j), ((r : ℚ) + 1 / 4 - (s : ℚ))) /
      (Nat.factorial (r - j) : ℚ)) *
    Polynomial.X ^ (r - j)

/-- Definitional unfolding lemma for `quarticPadeP`. -/
theorem quarticPadeP_def (r : ℕ) :
    quarticPadeP r =
      (-1 : ℚ) ^ r • ∑ j ∈ Finset.range (r + 1),
        Polynomial.C (((r + j).choose r : ℚ) *
          (∏ s ∈ Finset.range (r - j), ((r : ℚ) + 1 / 4 - (s : ℚ))) /
          (Nat.factorial (r - j) : ℚ)) *
        Polynomial.X ^ (r - j) * (1 - Polynomial.X) ^ j := by
  rfl

/-- Definitional unfolding lemma for `quarticPadeQ`. -/
theorem quarticPadeQ_def (r : ℕ) :
    quarticPadeQ r =
      ∑ j ∈ Finset.range (r + 1),
        Polynomial.C ((-1 : ℚ) ^ j * ((r + j).choose r : ℚ) *
          (∏ s ∈ Finset.range (r - j), ((r : ℚ) + 1 / 4 - (s : ℚ))) /
          (Nat.factorial (r - j) : ℚ)) *
        Polynomial.X ^ (r - j) := by
  rfl

private noncomputable def padeKernel (r : ℕ) : Polynomial ℂ :=
  Polynomial.X ^ r * (1 - Polynomial.X) ^ r

private lemma padeKernel_natDegree_le (r : ℕ) : (padeKernel r).natDegree ≤ 2 * r := by
  unfold padeKernel
  calc ((Polynomial.X : Polynomial ℂ) ^ r * (1 - Polynomial.X) ^ r).natDegree
      ≤ (Polynomial.X ^ r : Polynomial ℂ).natDegree +
          ((1 - Polynomial.X : Polynomial ℂ) ^ r).natDegree :=
        Polynomial.natDegree_mul_le
    _ ≤ r + r * (1 - Polynomial.X : Polynomial ℂ).natDegree := by
        gcongr
        · exact Polynomial.natDegree_X_pow_le r
        · exact Polynomial.natDegree_pow_le
    _ ≤ r + r * 1 := by
        gcongr
        exact Polynomial.natDegree_sub_le 1 Polynomial.X |>.trans (by simp)
    _ = 2 * r := by omega

private lemma padeKernel_comp_one_sub (r : ℕ) :
    (padeKernel r).comp (1 - Polynomial.X) = padeKernel r := by
  simp [padeKernel, Polynomial.mul_comp, Polynomial.pow_comp, mul_comm]

private lemma iterate_derivative_comp_one_sub (k : ℕ) (p : Polynomial ℂ) :
    Polynomial.derivative^[k] (p.comp (1 - Polynomial.X)) =
      (-1 : ℂ) ^ k • (Polynomial.derivative^[k] p).comp (1 - Polynomial.X) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, Polynomial.derivative_smul,
      Polynomial.derivative_comp, Polynomial.derivative_sub, Polynomial.derivative_one,
      Polynomial.derivative_X, zero_sub, neg_one_mul, smul_neg, ← neg_smul,
      ← neg_one_mul ((-1 : ℂ) ^ k), ← pow_succ', Function.iterate_succ_apply']

private lemma padeKernel_iterate_derivative_eval_one (r k : ℕ) :
    (Polynomial.derivative^[k] (padeKernel r)).eval 1 =
      (-1 : ℂ) ^ k * (Polynomial.derivative^[k] (padeKernel r)).eval 0 := by
  have h := congrArg (fun p : Polynomial ℂ ↦ p.eval 0)
    (iterate_derivative_comp_one_sub k (padeKernel r))
  rw [padeKernel_comp_one_sub] at h
  simp only [Polynomial.eval_smul, Polynomial.eval_comp, Polynomial.eval_sub,
    Polynomial.eval_one, Polynomial.eval_X, sub_zero, smul_eq_mul] at h
  have hsq : (-1 : ℂ) ^ k * (-1 : ℂ) ^ k = 1 := by
    rw [← mul_pow]
    norm_num
  calc (Polynomial.derivative^[k] (padeKernel r)).eval 1
      = (-1 : ℂ) ^ k * ((-1 : ℂ) ^ k *
          (Polynomial.derivative^[k] (padeKernel r)).eval 1) := by
        rw [← mul_assoc, hsq, one_mul]
    _ = (-1 : ℂ) ^ k * (Polynomial.derivative^[k] (padeKernel r)).eval 0 := by
        rw [← h]

private lemma one_sub_X_pow_coeff (r j : ℕ) :
    ((1 - Polynomial.X : Polynomial ℂ) ^ r).coeff j =
      if j ≤ r then (-1 : ℂ) ^ j * (r.choose j : ℂ) else 0 := by
  have h1 : (1 - Polynomial.X : Polynomial ℂ) ^ r =
      ∑ i ∈ Finset.range (r + 1),
        Polynomial.C ((-1 : ℂ) ^ i * (r.choose i : ℂ)) * Polynomial.X ^ i := by
    rw [sub_eq_neg_add, add_pow]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [one_pow, mul_one, neg_eq_neg_one_mul, mul_pow, Polynomial.C_mul,
      Polynomial.C_pow, Polynomial.C_neg, Polynomial.C_1, Polynomial.C_eq_natCast]
    ring
  rw [h1, ← Polynomial.lcoeff_apply, map_sum]
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    mul_ite, mul_one, mul_zero]
  split_ifs with hj
  · rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij
      simp [hij.symm]
    · intro hj'
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)) hj'
  · refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hi' : i ≤ r := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    have hne : j ≠ i := fun h ↦ hj (h ▸ hi')
    simp [hne]

private lemma padeKernel_iterate_derivative_eval_zero (r k : ℕ) :
    (Polynomial.derivative^[k] (padeKernel r)).eval 0 =
      if r ≤ k ∧ k ≤ 2 * r then
        (-1 : ℂ) ^ (k - r) * (r.choose (k - r) : ℂ) * (k.factorial : ℂ)
      else 0 := by
  have heval : (Polynomial.derivative^[k] (padeKernel r)).eval 0 =
      (k.factorial : ℂ) * (padeKernel r).coeff k := by
    rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_iterate_derivative, zero_add]
    simp [Nat.descFactorial_self]
  rw [heval]
  unfold padeKernel
  rw [Polynomial.coeff_X_pow_mul']
  split_ifs with h1 h2 h2
  · rw [one_sub_X_pow_coeff]
    have hle : k - r ≤ r := by omega
    simp [hle]
    ring
  · rw [one_sub_X_pow_coeff]
    have hgt : ¬ k - r ≤ r := by omega
    simp [hgt]
  · exact absurd h2.1 h1
  · simp

private lemma one_sub_mul_re_pos {z : ℂ} (hz : ‖z‖ < 1) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 < (1 - (t : ℂ) * z).re := by
  have h1 : t * z.re ≤ t * ‖z‖ :=
    mul_le_mul_of_nonneg_left (Complex.re_le_norm z) ht0
  have h2 : t * ‖z‖ ≤ 1 * ‖z‖ :=
    mul_le_mul_of_nonneg_right ht1 (norm_nonneg z)
  simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]
  linarith

private lemma one_sub_mul_mem_slitPlane {z : ℂ} (hz : ‖z‖ < 1) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (1 - (t : ℂ) * z) ∈ Complex.slitPlane :=
  Or.inl (one_sub_mul_re_pos hz ht0 ht1)

private noncomputable def padeH (r : ℕ) (z : ℂ) (m : ℕ) (t : ℝ) : ℂ :=
  (-z) ^ m * (∏ s ∈ Finset.range m, ((r : ℂ) + 1 / 4 - (s : ℂ))) *
    (1 - (t : ℂ) * z) ^ ((r : ℂ) + 1 / 4 - (m : ℂ))

private lemma hasDerivAt_padeH (r : ℕ) {z : ℂ} (hz : ‖z‖ < 1) (m : ℕ)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    HasDerivAt (padeH r z m) (padeH r z (m + 1) t) t := by
  unfold padeH
  have hlin : HasDerivAt (fun x : ℝ ↦ (1 : ℂ) - (x : ℂ) * z) (-z) t := by
    have h0 := ((hasDerivAt_id t).ofReal_comp.mul_const z).const_sub (1 : ℂ)
    simpa using h0
  have hcpow := (hasDerivAt_id (1 - (t : ℂ) * z)).cpow_const
    (c := (r : ℂ) + 1 / 4 - (m : ℂ)) (one_sub_mul_mem_slitPlane hz ht0 ht1)
  have hpow := hcpow.scomp t hlin
  have hmul := hpow.const_mul
    ((-z) ^ m * ∏ s ∈ Finset.range m, ((r : ℂ) + 1 / 4 - (s : ℂ)))
  refine hmul.congr_deriv ?_
  rw [Finset.prod_range_succ, pow_succ, Nat.cast_add, Nat.cast_one]
  have hexp : (r : ℂ) + 1 / 4 - ((m : ℂ) + 1) = (r : ℂ) + 1 / 4 - (m : ℂ) - 1 := by ring
  rw [hexp]
  simp only [id_eq, smul_eq_mul, mul_one]
  ring

private lemma hasDerivAt_padeF (r : ℕ) {z : ℂ} (hz : ‖z‖ < 1)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    HasDerivAt
      (fun x : ℝ ↦ ∑ k ∈ Finset.range (2 * r + 1),
        (-1 : ℂ) ^ k * (Polynomial.derivative^[k] (padeKernel r)).eval (x : ℂ) *
          padeH r z (2 * r - k) x)
      ((padeKernel r).eval (t : ℂ) * padeH r z (2 * r + 1) t) t := by
  have hterm : ∀ k ∈ Finset.range (2 * r + 1),
      HasDerivAt
        (fun x : ℝ ↦ (-1 : ℂ) ^ k * (Polynomial.derivative^[k] (padeKernel r)).eval (x : ℂ) *
          padeH r z (2 * r - k) x)
        ((-1 : ℂ) ^ k * (Polynomial.derivative^[k + 1] (padeKernel r)).eval (t : ℂ) *
            padeH r z (2 * r - k) t +
          (-1 : ℂ) ^ k * (Polynomial.derivative^[k] (padeKernel r)).eval (t : ℂ) *
            padeH r z (2 * r - k + 1) t) t := by
    intro k _
    have hp : HasDerivAt
        (fun x : ℝ ↦ (Polynomial.derivative^[k] (padeKernel r)).eval (x : ℂ))
        ((Polynomial.derivative^[k + 1] (padeKernel r)).eval (t : ℂ)) t := by
      rw [Function.iterate_succ_apply']
      exact ((Polynomial.derivative^[k] (padeKernel r)).hasDerivAt (t : ℂ)).comp_ofReal
    have hh := hasDerivAt_padeH r hz (2 * r - k) ht0 ht1
    have hprod := (hp.const_mul ((-1 : ℂ) ^ k)).mul hh
    convert hprod using 1
  have hsum := HasDerivAt.fun_sum hterm
  convert hsum using 1
  rw [Finset.sum_add_distrib]
  have hkill : (Polynomial.derivative^[2 * r + 1] (padeKernel r)).eval (t : ℂ) = 0 := by
    rw [Polynomial.iterate_derivative_eq_zero (lt_of_le_of_lt (padeKernel_natDegree_le r)
      (Nat.lt_succ_self (2 * r)))]
    simp
  rw [Finset.sum_range_succ, hkill, mul_zero, zero_mul, add_zero]
  rw [Finset.sum_range_succ']
  simp only [pow_zero, one_mul, Function.iterate_zero_apply, Nat.sub_zero]
  have hcancel :
      (∑ k ∈ Finset.range (2 * r),
          (-1 : ℂ) ^ k * (Polynomial.derivative^[k + 1] (padeKernel r)).eval (t : ℂ) *
            padeH r z (2 * r - k) t) +
        ∑ k ∈ Finset.range (2 * r),
          (-1 : ℂ) ^ (k + 1) * (Polynomial.derivative^[k + 1] (padeKernel r)).eval (t : ℂ) *
            padeH r z (2 * r - (k + 1) + 1) t = 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hk' : k < 2 * r := Finset.mem_range.mp hk
    have hsub : 2 * r - (k + 1) + 1 = 2 * r - k := by omega
    rw [hsub, pow_succ]
    ring
  linear_combination -hcancel

private lemma choose_factorial_identity (r j : ℕ) (hj : j ≤ r) :
    ((r.choose j : ℂ) * ((r + j).factorial : ℂ)) / ((r.factorial : ℂ) ^ 2) =
      (((r + j).choose r : ℂ)) / (((r - j).factorial : ℂ)) := by
  have h1 : (r.choose j : ℂ) * (j.factorial : ℂ) * ((r - j).factorial : ℂ) =
      (r.factorial : ℂ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hj
  have h2 : ((r + j).choose r : ℂ) * (r.factorial : ℂ) * (j.factorial : ℂ) =
      ((r + j).factorial : ℂ) := by
    have h := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right r j)
    rw [Nat.add_sub_cancel_left] at h
    exact_mod_cast h
  have hr : (r.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
  have hjf : (j.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  have hrmj : ((r - j).factorial : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (r - j))
  field_simp [hr, hrmj]
  have hkey : (r.choose j : ℂ) * ((r + j).factorial : ℂ) * ((r - j).factorial : ℂ) *
      (j.factorial : ℂ) =
      (r.factorial : ℂ) ^ 2 * ((r + j).choose r : ℂ) * (j.factorial : ℂ) := by
    calc (r.choose j : ℂ) * ((r + j).factorial : ℂ) * ((r - j).factorial : ℂ) *
          (j.factorial : ℂ)
        = ((r.choose j : ℂ) * (j.factorial : ℂ) * ((r - j).factorial : ℂ)) *
            ((r + j).factorial : ℂ) := by ring
      _ = (r.factorial : ℂ) * ((r + j).factorial : ℂ) := by rw [h1]
      _ = (r.factorial : ℂ) * (((r + j).choose r : ℂ) * (r.factorial : ℂ) *
            (j.factorial : ℂ)) := by rw [← h2]
      _ = (r.factorial : ℂ) ^ 2 * ((r + j).choose r : ℂ) * (j.factorial : ℂ) := by ring
  exact mul_right_cancel₀ hjf hkey

private lemma padeF_zero_div (r : ℕ) (z : ℂ) :
    (∑ k ∈ Finset.range (2 * r + 1),
      (-1 : ℂ) ^ k * (Polynomial.derivative^[k] (padeKernel r)).eval 0 *
        padeH r z (2 * r - k) 0) / ((r.factorial : ℂ) ^ 2) =
      Polynomial.aeval z (quarticPadeQ r) := by
  have hsum_split :
      (∑ k ∈ Finset.range (2 * r + 1),
        (-1 : ℂ) ^ k * (Polynomial.derivative^[k] (padeKernel r)).eval 0 *
          padeH r z (2 * r - k) 0) =
      ∑ j ∈ Finset.range (r + 1),
        (-1 : ℂ) ^ (r + j) *
          ((-1 : ℂ) ^ j * (r.choose j : ℂ) * ((r + j).factorial : ℂ)) *
          padeH r z (r - j) 0 := by
    rw [show 2 * r + 1 = r + (r + 1) by omega, Finset.sum_range_add]
    have hfirst : ∑ k ∈ Finset.range r,
        (-1 : ℂ) ^ k * (Polynomial.derivative^[k] (padeKernel r)).eval 0 *
          padeH r z (2 * r - k) 0 = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hk' : k < r := Finset.mem_range.mp hk
      rw [padeKernel_iterate_derivative_eval_zero]
      have hnot : ¬ (r ≤ k ∧ k ≤ 2 * r) := by omega
      simp [hnot]
    rw [hfirst, zero_add]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj' : j ≤ r := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    rw [padeKernel_iterate_derivative_eval_zero]
    have hcond : r ≤ r + j ∧ r + j ≤ 2 * r := by omega
    simp only [hcond, and_self, ↓reduceIte, Nat.add_sub_cancel_left]
    have hsub : 2 * r - (r + j) = r - j := by omega
    rw [hsub]
  rw [hsum_split, Finset.sum_div, quarticPadeQ_def, map_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj' : j ≤ r := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  unfold padeH
  simp only [Complex.ofReal_zero, zero_mul, sub_zero, Complex.one_cpow, mul_one,
    map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, eq_ratCast, Rat.cast_div,
    Rat.cast_mul, Rat.cast_pow, Rat.cast_neg, Rat.cast_one, Rat.cast_natCast, Rat.cast_prod,
    Rat.cast_sub, Rat.cast_add, Rat.cast_ofNat]
  have hcf := choose_factorial_identity r j hj'
  have hneg : (-1 : ℂ) ^ (r + j) * (-1 : ℂ) ^ j * (-z) ^ (r - j) =
      (-1 : ℂ) ^ j * z ^ (r - j) := by
    rw [neg_eq_neg_one_mul z, mul_pow]
    have hpow : (-1 : ℂ) ^ (r + j) * (-1 : ℂ) ^ j * (-1 : ℂ) ^ (r - j) = (-1 : ℂ) ^ j := by
      rw [← pow_add, ← pow_add]
      have heq : r + j + j + (r - j) = 2 * r + j := by omega
      rw [heq, pow_add, pow_mul]
      norm_num
    linear_combination z ^ (r - j) * hpow
  calc (-1 : ℂ) ^ (r + j) * ((-1 : ℂ) ^ j * (r.choose j : ℂ) * ((r + j).factorial : ℂ)) *
        ((-z) ^ (r - j) * ∏ s ∈ Finset.range (r - j), ((r : ℂ) + 1 / 4 - (s : ℂ))) /
        (r.factorial : ℂ) ^ 2
      = ((-1 : ℂ) ^ (r + j) * (-1 : ℂ) ^ j * (-z) ^ (r - j)) *
          ((r.choose j : ℂ) * ((r + j).factorial : ℂ) / (r.factorial : ℂ) ^ 2) *
          ∏ s ∈ Finset.range (r - j), ((r : ℂ) + 1 / 4 - (s : ℂ)) := by ring
    _ = ((-1 : ℂ) ^ j * z ^ (r - j)) *
          (((r + j).choose r : ℂ) / ((r - j).factorial : ℂ)) *
          ∏ s ∈ Finset.range (r - j), ((r : ℂ) + 1 / 4 - (s : ℂ)) := by
        rw [hneg, hcf]
    _ = (-1 : ℂ) ^ j * ((r + j).choose r : ℂ) *
          (∏ s ∈ Finset.range (r - j), ((r : ℂ) + 1 / 4 - (s : ℂ))) /
          ((r - j).factorial : ℂ) * z ^ (r - j) := by ring

private lemma padeF_one_div (r : ℕ) {z : ℂ} (hz : ‖z‖ < 1) :
    (∑ k ∈ Finset.range (2 * r + 1),
      (-1 : ℂ) ^ k * (Polynomial.derivative^[k] (padeKernel r)).eval 1 *
        padeH r z (2 * r - k) 1) / ((r.factorial : ℂ) ^ 2) =
      (Polynomial.aeval z (quarticPadeP r) : ℂ) * (1 - z) ^ (1 / 4 : ℂ) := by
  have h1z : (1 - z) ≠ 0 := by
    intro h
    have hre := one_sub_mul_re_pos hz (t := 1) zero_le_one le_rfl
    simp [h] at hre
  have hsum_split :
      (∑ k ∈ Finset.range (2 * r + 1),
        (-1 : ℂ) ^ k * (Polynomial.derivative^[k] (padeKernel r)).eval 1 *
          padeH r z (2 * r - k) 1) =
      ∑ j ∈ Finset.range (r + 1),
        ((-1 : ℂ) ^ j * (r.choose j : ℂ) * ((r + j).factorial : ℂ)) *
          padeH r z (r - j) 1 := by
    have hsimp : ∀ k ∈ Finset.range (2 * r + 1),
        (-1 : ℂ) ^ k * (Polynomial.derivative^[k] (padeKernel r)).eval 1 *
          padeH r z (2 * r - k) 1 =
        (Polynomial.derivative^[k] (padeKernel r)).eval 0 * padeH r z (2 * r - k) 1 := by
      intro k _
      rw [padeKernel_iterate_derivative_eval_one]
      have hsq : (-1 : ℂ) ^ k * (-1 : ℂ) ^ k = 1 := by
        rw [← mul_pow]
        norm_num
      linear_combination
        (Polynomial.derivative^[k] (padeKernel r)).eval 0 * padeH r z (2 * r - k) 1 * hsq
    rw [Finset.sum_congr rfl hsimp]
    rw [show 2 * r + 1 = r + (r + 1) by omega, Finset.sum_range_add]
    have hfirst : ∑ k ∈ Finset.range r,
        (Polynomial.derivative^[k] (padeKernel r)).eval 0 * padeH r z (2 * r - k) 1 = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hk' : k < r := Finset.mem_range.mp hk
      rw [padeKernel_iterate_derivative_eval_zero]
      have hnot : ¬ (r ≤ k ∧ k ≤ 2 * r) := by omega
      simp [hnot]
    rw [hfirst, zero_add]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj' : j ≤ r := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    rw [padeKernel_iterate_derivative_eval_zero]
    have hcond : r ≤ r + j ∧ r + j ≤ 2 * r := by omega
    simp only [hcond, and_self, ↓reduceIte, Nat.add_sub_cancel_left]
    have hsub : 2 * r - (r + j) = r - j := by omega
    rw [hsub]
  rw [hsum_split, Finset.sum_div, quarticPadeP_def, map_smul, map_sum,
    Algebra.smul_def, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj' : j ≤ r := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  unfold padeH
  simp only [Complex.ofReal_one, one_mul, map_mul, map_pow, map_sub, map_one,
    Polynomial.aeval_C, Polynomial.aeval_X, eq_ratCast, Rat.cast_div, Rat.cast_mul,
    Rat.cast_neg, Rat.cast_one, Rat.cast_natCast, Rat.cast_prod,
    Rat.cast_sub, Rat.cast_add, Rat.cast_ofNat]
  have hcf := choose_factorial_identity r j hj'
  have hpow_exp : (1 - z) ^ ((r : ℂ) + 1 / 4 - ((r - j : ℕ) : ℂ)) =
      (1 - z) ^ j * (1 - z) ^ (1 / 4 : ℂ) := by
    have hexp : (r : ℂ) + 1 / 4 - ((r - j : ℕ) : ℂ) = (j : ℂ) + (1 / 4 : ℂ) := by
      rw [Nat.cast_sub hj']
      ring
    rw [hexp, Complex.cpow_add _ _ h1z, Complex.cpow_natCast]
  have hneg : (-1 : ℂ) ^ j * (-z) ^ (r - j) = (-1 : ℂ) ^ r * z ^ (r - j) := by
    rw [neg_eq_neg_one_mul z, mul_pow]
    have hpow : (-1 : ℂ) ^ j * (-1 : ℂ) ^ (r - j) = (-1 : ℂ) ^ r := by
      rw [← pow_add, Nat.add_sub_of_le hj']
    linear_combination z ^ (r - j) * hpow
  rw [hpow_exp]
  calc ((-1 : ℂ) ^ j * (r.choose j : ℂ) * ((r + j).factorial : ℂ)) *
        ((-z) ^ (r - j) * (∏ s ∈ Finset.range (r - j), ((r : ℂ) + 1 / 4 - (s : ℂ))) *
          ((1 - z) ^ j * (1 - z) ^ (1 / 4 : ℂ))) / (r.factorial : ℂ) ^ 2
      = ((-1 : ℂ) ^ j * (-z) ^ (r - j)) *
          ((r.choose j : ℂ) * ((r + j).factorial : ℂ) / (r.factorial : ℂ) ^ 2) *
          (∏ s ∈ Finset.range (r - j), ((r : ℂ) + 1 / 4 - (s : ℂ))) *
          (1 - z) ^ j * (1 - z) ^ (1 / 4 : ℂ) := by ring
    _ = ((-1 : ℂ) ^ r * z ^ (r - j)) *
          (((r + j).choose r : ℂ) / ((r - j).factorial : ℂ)) *
          (∏ s ∈ Finset.range (r - j), ((r : ℂ) + 1 / 4 - (s : ℂ))) *
          (1 - z) ^ j * (1 - z) ^ (1 / 4 : ℂ) := by
        rw [hneg, hcf]
    _ = (-1 : ℂ) ^ r *
          (((r + j).choose r : ℂ) *
            (∏ s ∈ Finset.range (r - j), ((r : ℂ) + 1 / 4 - (s : ℂ))) /
            ((r - j).factorial : ℂ) * z ^ (r - j) * (1 - z) ^ j) *
          (1 - z) ^ (1 / 4 : ℂ) := by ring

private lemma continuousOn_padeIntegrand (r : ℕ) {z : ℂ} (hz : ‖z‖ < 1) :
    ContinuousOn
      (fun t : ℝ ↦ (t : ℂ) ^ r * (1 - (t : ℂ)) ^ r *
        (1 - (t : ℂ) * z) ^ (-(r : ℂ) - 3 / 4))
      (Set.uIcc 0 1) := by
  have h1 : ContinuousOn (fun t : ℝ ↦ (t : ℂ) ^ r * (1 - (t : ℂ)) ^ r) (Set.uIcc 0 1) := by
    fun_prop
  have h2 : ContinuousOn
      (fun t : ℝ ↦ (1 - (t : ℂ) * z) ^ (-(r : ℂ) - 3 / 4)) (Set.uIcc 0 1) := by
    intro t ht
    rw [Set.uIcc_of_le zero_le_one] at ht
    have hslit := one_sub_mul_mem_slitPlane hz ht.1 ht.2
    have hcont : ContinuousAt (fun x : ℝ ↦ (1 : ℂ) - (x : ℂ) * z) t := by fun_prop
    exact (hcont.cpow continuousAt_const hslit).continuousWithinAt
  exact h1.mul h2

/-- Exact integral representation of the `r`-th diagonal Padé remainder for $(1 - z)^{1/4}$
on the open unit disk `‖z‖ < 1`. -/
theorem quarticPade_eval_sub_eq_integral (r : ℕ) {z : ℂ} (hz : ‖z‖ < 1) :
    (Polynomial.aeval z (quarticPadeP r) : ℂ) * (1 - z) ^ (1 / 4 : ℂ) -
      Polynomial.aeval z (quarticPadeQ r) =
    (-z) ^ (2 * r + 1) *
      ((∏ s ∈ Finset.range (2 * r + 1), ((r : ℂ) + 1 / 4 - (s : ℂ))) /
        ((Nat.factorial r : ℂ) ^ 2)) *
      ∫ t in (0 : ℝ)..1,
        (t : ℂ) ^ r * (1 - (t : ℂ)) ^ r * (1 - (t : ℂ) * z) ^ (-(r : ℂ) - 3 / 4) := by
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt
        (fun x : ℝ ↦ ∑ k ∈ Finset.range (2 * r + 1),
          (-1 : ℂ) ^ k * (Polynomial.derivative^[k] (padeKernel r)).eval (x : ℂ) *
            padeH r z (2 * r - k) x)
        ((padeKernel r).eval (t : ℂ) * padeH r z (2 * r + 1) t) t := by
    intro t ht
    rw [Set.uIcc_of_le zero_le_one] at ht
    exact hasDerivAt_padeF r hz ht.1 ht.2
  have hfun_eq : (fun t : ℝ ↦ (padeKernel r).eval (t : ℂ) * padeH r z (2 * r + 1) t) =
      fun t : ℝ ↦ ((-z) ^ (2 * r + 1) *
        ∏ s ∈ Finset.range (2 * r + 1), ((r : ℂ) + 1 / 4 - (s : ℂ))) *
        ((t : ℂ) ^ r * (1 - (t : ℂ)) ^ r * (1 - (t : ℂ) * z) ^ (-(r : ℂ) - 3 / 4)) := by
    ext t
    unfold padeKernel padeH
    simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
      Polynomial.eval_one, Polynomial.eval_X]
    have hexp : (r : ℂ) + 1 / 4 - ((2 * r + 1 : ℕ) : ℂ) = -(r : ℂ) - 3 / 4 := by
      push_cast
      ring
    rw [hexp]
    ring
  have hint : IntervalIntegrable
      (fun t : ℝ ↦ (padeKernel r).eval (t : ℂ) * padeH r z (2 * r + 1) t)
      MeasureTheory.volume 0 1 := by
    rw [hfun_eq]
    exact ((continuousOn_padeIntegrand r hz).intervalIntegrable).const_mul _
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  rw [hfun_eq, intervalIntegral.integral_const_mul] at hftc
  have hdiv := congrArg (fun w : ℂ ↦ w / ((r.factorial : ℂ) ^ 2)) hftc
  rw [sub_div, Complex.ofReal_one, Complex.ofReal_zero,
    padeF_one_div r hz, padeF_zero_div r z] at hdiv
  rw [← hdiv]
  ring

private lemma prod_quarter_norm_le (r : ℕ) :
    ‖∏ s ∈ Finset.range (2 * r + 1), ((r : ℂ) + 1 / 4 - (s : ℂ))‖ /
      ((r.factorial : ℝ) ^ 2) ≤ ((r : ℝ) + 1) / 4 := by
  rw [norm_prod]
  have hreal : ∀ s : ℕ,
      ‖(r : ℂ) + 1 / 4 - (s : ℂ)‖ = |(r : ℝ) + 1 / 4 - (s : ℝ)| := by
    intro s
    have : ((r : ℂ) + 1 / 4 - (s : ℂ)) = (((r : ℝ) + 1 / 4 - (s : ℝ) : ℝ) : ℂ) := by
      push_cast
      ring
    rw [this, Complex.norm_real, Real.norm_eq_abs]
  simp_rw [hreal]
  rw [show 2 * r + 1 = (r + 1) + r by omega, Finset.prod_range_add]
  have hfirst : ∏ s ∈ Finset.range (r + 1), |(r : ℝ) + 1 / 4 - (s : ℝ)| ≤
      (1 / 4 : ℝ) * ((r + 1).factorial : ℝ) := by
    have hrefl : ∏ s ∈ Finset.range (r + 1), |(r : ℝ) + 1 / 4 - (s : ℝ)| =
        ∏ k ∈ Finset.range (r + 1), ((k : ℝ) + 1 / 4) := by
      rw [← Finset.prod_range_reflect]
      refine Finset.prod_congr rfl fun k hk ↦ ?_
      have hk' : k ≤ r := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
      have hsub : r + 1 - 1 - k = r - k := by omega
      rw [hsub, Nat.cast_sub hk']
      have hpos : 0 ≤ (k : ℝ) + 1 / 4 := by positivity
      have heq : (r : ℝ) + 1 / 4 - ((r : ℝ) - (k : ℝ)) = (k : ℝ) + 1 / 4 := by ring
      rw [heq, abs_of_nonneg hpos]
    rw [hrefl, Finset.prod_range_succ']
    simp only [Nat.cast_zero, zero_add]
    rw [mul_comm]
    have hfac : ∀ n : ℕ, ((n + 1).factorial : ℝ) =
        ∏ k ∈ Finset.range n, ((k + 2 : ℕ) : ℝ) := by
      intro n
      induction n with
      | zero => simp
      | succ m ih =>
        rw [Finset.prod_range_succ, ← ih, Nat.factorial_succ]
        push_cast
        ring
    rw [hfac r]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine Finset.prod_le_prod₀ (fun k _ ↦ by positivity) fun k _ ↦ ?_
    push_cast
    linarith
  have hsecond : ∏ k ∈ Finset.range r, |(r : ℝ) + 1 / 4 - ((r + 1 + k : ℕ) : ℝ)| ≤
      (r.factorial : ℝ) := by
    have hfac : ∀ n : ℕ, (n.factorial : ℝ) =
        ∏ k ∈ Finset.range n, ((k + 1 : ℕ) : ℝ) := by
      intro n
      induction n with
      | zero => simp
      | succ m ih =>
        rw [Finset.prod_range_succ, ← ih, Nat.factorial_succ]
        push_cast
        ring
    rw [hfac r]
    refine Finset.prod_le_prod₀ (fun k _ ↦ abs_nonneg _) fun k _ ↦ ?_
    have heq : (r : ℝ) + 1 / 4 - ((r + 1 + k : ℕ) : ℝ) = -((k : ℝ) + 3 / 4) := by
      push_cast
      ring
    rw [heq, abs_neg, abs_of_nonneg (by positivity)]
    push_cast
    linarith
  have hprod : (∏ s ∈ Finset.range (r + 1), |(r : ℝ) + 1 / 4 - (s : ℝ)|) *
      (∏ k ∈ Finset.range r, |(r : ℝ) + 1 / 4 - ((r + 1 + k : ℕ) : ℝ)|) ≤
      (1 / 4 : ℝ) * ((r + 1).factorial : ℝ) * (r.factorial : ℝ) :=
    mul_le_mul hfirst hsecond (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _) (by positivity)
  have hpos : (0 : ℝ) < (r.factorial : ℝ) ^ 2 := by positivity
  rw [div_le_iff₀ hpos]
  calc (∏ s ∈ Finset.range (r + 1), |(r : ℝ) + 1 / 4 - (s : ℝ)|) *
        (∏ k ∈ Finset.range r, |(r : ℝ) + 1 / 4 - ((r + 1 + k : ℕ) : ℝ)|)
      ≤ (1 / 4 : ℝ) * ((r + 1).factorial : ℝ) * (r.factorial : ℝ) := hprod
    _ = ((r : ℝ) + 1) / 4 * (r.factorial : ℝ) ^ 2 := by
        rw [Nat.factorial_succ]
        push_cast
        ring

private lemma norm_padeIntegrand_le (r : ℕ) {z : ℂ} (hz : ‖z‖ < 1) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ‖(t : ℂ) ^ r * (1 - (t : ℂ)) ^ r * (1 - (t : ℂ) * z) ^ (-(r : ℂ) - 3 / 4)‖ ≤
      (1 / 4 : ℝ) ^ r / (1 - ‖z‖) ^ (r + 1) := by
  have h1mz_pos : 0 < 1 - ‖z‖ := by linarith
  have h1mz_le : 1 - ‖z‖ ≤ 1 := by linarith [norm_nonneg z]
  have hnorm_ge : 1 - ‖z‖ ≤ ‖(1 : ℂ) - (t : ℂ) * z‖ := by
    have htri := norm_sub_norm_le (1 : ℂ) ((t : ℂ) * z)
    rw [norm_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht0] at htri
    have htz : t * ‖z‖ ≤ ‖z‖ := by nlinarith [norm_nonneg z]
    linarith
  have hcpow_norm :
      ‖(1 - (t : ℂ) * z) ^ (-(r : ℂ) - 3 / 4)‖ =
        ‖(1 : ℂ) - (t : ℂ) * z‖ ^ (-(r : ℝ) - 3 / 4) := by
    have hexp : (-(r : ℂ) - 3 / 4) = ((-(r : ℝ) - 3 / 4 : ℝ) : ℂ) := by
      push_cast
      ring
    rw [hexp, Complex.norm_cpow_real]
  have hpow_le : ‖(1 : ℂ) - (t : ℂ) * z‖ ^ (-(r : ℝ) - 3 / 4) ≤
      ((1 - ‖z‖) ^ (r + 1))⁻¹ := by
    have hstep1 : ‖(1 : ℂ) - (t : ℂ) * z‖ ^ (-(r : ℝ) - 3 / 4) ≤
        (1 - ‖z‖) ^ (-(r : ℝ) - 3 / 4) :=
      Real.rpow_le_rpow_of_nonpos h1mz_pos hnorm_ge (by linarith)
    have hstep2 : (1 - ‖z‖) ^ (-(r : ℝ) - 3 / 4) ≤ (1 - ‖z‖) ^ (-((r + 1 : ℕ) : ℝ)) := by
      refine Real.rpow_le_rpow_of_exponent_ge h1mz_pos h1mz_le ?_
      push_cast
      linarith
    have hstep3 : (1 - ‖z‖) ^ (-((r + 1 : ℕ) : ℝ)) = ((1 - ‖z‖) ^ (r + 1))⁻¹ := by
      rw [Real.rpow_neg h1mz_pos.le, Real.rpow_natCast]
    exact hstep1.trans (hstep2.trans_eq hstep3)
  have ht_prod : ‖(t : ℂ) ^ r * (1 - (t : ℂ)) ^ r‖ ≤ (1 / 4 : ℝ) ^ r := by
    rw [norm_mul, norm_pow, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht0]
    have h1mt : (1 : ℂ) - (t : ℂ) = ((1 - t : ℝ) : ℂ) := by push_cast; ring
    rw [h1mt, Complex.norm_real, Real.norm_of_nonneg (by linarith), ← mul_pow]
    refine pow_le_pow_left₀ (by nlinarith) ?_ r
    nlinarith [sq_nonneg (t - 1 / 2)]
  rw [norm_mul, hcpow_norm, div_eq_mul_inv]
  exact mul_le_mul ht_prod hpow_le (by positivity) (by positivity)

/-- Explicit analytic upper bound on the `r`-th diagonal Padé remainder for $(1 - z)^{1/4}$
on `‖z‖ < 1`. -/
theorem norm_quarticPade_remainder_le (r : ℕ) {z : ℂ} (hz : ‖z‖ < 1) :
    ‖(Polynomial.aeval z (quarticPadeP r) : ℂ) * (1 - z) ^ (1 / 4 : ℂ) -
      Polynomial.aeval z (quarticPadeQ r)‖ ≤
    ((r : ℝ) + 1) / 4 * (1 / 4 : ℝ) ^ r * ‖z‖ ^ (2 * r + 1) / (1 - ‖z‖) ^ (r + 1) := by
  rw [quarticPade_eval_sub_eq_integral r hz, norm_mul, norm_mul, norm_pow, norm_neg,
    norm_div, norm_pow, Complex.norm_natCast]
  have hint_le :
      ‖∫ t in (0 : ℝ)..1,
        (t : ℂ) ^ r * (1 - (t : ℂ)) ^ r * (1 - (t : ℂ) * z) ^ (-(r : ℂ) - 3 / 4)‖ ≤
        (1 / 4 : ℝ) ^ r / (1 - ‖z‖) ^ (r + 1) := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
      (C := (1 / 4 : ℝ) ^ r / (1 - ‖z‖) ^ (r + 1)) fun t ht ↦ by
        rw [Set.uIoc_of_le zero_le_one] at ht
        exact norm_padeIntegrand_le r hz ht.1.le ht.2
    simpa using h
  have h1 := prod_quarter_norm_le r
  have h1mz_pos : 0 < 1 - ‖z‖ := by linarith
  calc ‖z‖ ^ (2 * r + 1) *
        (‖∏ s ∈ Finset.range (2 * r + 1), ((r : ℂ) + 1 / 4 - (s : ℂ))‖ /
          (r.factorial : ℝ) ^ 2) *
        ‖∫ t in (0 : ℝ)..1,
          (t : ℂ) ^ r * (1 - (t : ℂ)) ^ r * (1 - (t : ℂ) * z) ^ (-(r : ℂ) - 3 / 4)‖
      ≤ ‖z‖ ^ (2 * r + 1) * (((r : ℝ) + 1) / 4) *
          ((1 / 4 : ℝ) ^ r / (1 - ‖z‖) ^ (r + 1)) := by
        gcongr
    _ = ((r : ℝ) + 1) / 4 * (1 / 4 : ℝ) ^ r * ‖z‖ ^ (2 * r + 1) / (1 - ‖z‖) ^ (r + 1) := by
        ring

private lemma quarticPadeP_natDegree_le (r : ℕ) : (quarticPadeP r).natDegree ≤ r := by
  rw [quarticPadeP_def]
  refine (Polynomial.natDegree_smul_le _ _).trans ?_
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j hj ↦ ?_
  have hj' : j ≤ r := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  calc (Polynomial.C _ * (Polynomial.X : Polynomial ℚ) ^ (r - j) *
          (1 - Polynomial.X) ^ j).natDegree
      ≤ (Polynomial.C _ * (Polynomial.X : Polynomial ℚ) ^ (r - j)).natDegree +
          ((1 - Polynomial.X : Polynomial ℚ) ^ j).natDegree := Polynomial.natDegree_mul_le
    _ ≤ ((Polynomial.C _ : Polynomial ℚ).natDegree +
          (Polynomial.X ^ (r - j) : Polynomial ℚ).natDegree) +
          j * (1 - Polynomial.X : Polynomial ℚ).natDegree := by
        gcongr
        · exact Polynomial.natDegree_mul_le
        · exact Polynomial.natDegree_pow_le
    _ ≤ (0 + (r - j)) + j * 1 := by
        gcongr
        · simp
        · exact Polynomial.natDegree_X_pow_le (r - j)
        · exact Polynomial.natDegree_sub_le 1 Polynomial.X |>.trans (by simp)
    _ = r := by omega

private lemma quarticPadeQ_natDegree_le (r : ℕ) : (quarticPadeQ r).natDegree ≤ r := by
  rw [quarticPadeQ_def]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j hj ↦ ?_
  have hj' : j ≤ r := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  calc (Polynomial.C _ * Polynomial.X ^ (r - j)).natDegree
      ≤ (Polynomial.C _ : Polynomial ℚ).natDegree +
          (Polynomial.X ^ (r - j) : Polynomial ℚ).natDegree := Polynomial.natDegree_mul_le
    _ ≤ 0 + (r - j) := by
        gcongr
        · simp
        · exact Polynomial.natDegree_X_pow_le (r - j)
    _ ≤ r := by omega

private lemma aeval_poly_norm_le_sum_coeffs (p : Polynomial ℚ) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ‖(Polynomial.aeval (x : ℂ) p : ℂ)‖ ≤
      ∑ i ∈ Finset.range (p.natDegree + 1), |(p.coeff i : ℝ)| := by
  have heval : (Polynomial.aeval (x : ℂ) p : ℂ) =
      ∑ i ∈ Finset.range (p.natDegree + 1), (p.coeff i : ℂ) * (x : ℂ) ^ i := by
    rw [Polynomial.aeval_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Algebra.smul_def]
  rw [heval]
  refine (norm_sum_le _ _).trans ?_
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [norm_mul, norm_pow, Complex.norm_ratCast, Complex.norm_real, Real.norm_of_nonneg hx0]
  have hxpow : x ^ i ≤ 1 := pow_le_one₀ hx0 hx1
  nlinarith [abs_nonneg (p.coeff i : ℝ)]

private lemma poly_coeff_eq_zero_of_bound (p : Polynomial ℚ) (N : ℕ) (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ x : ℝ, 0 < x → x < 1 / 2 →
      ‖(Polynomial.aeval (x : ℂ) p : ℂ)‖ ≤ C * x ^ N) :
    ∀ k < N, p.coeff k = 0 := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hkN
    by_contra hne
    have habs_pos : 0 < |(p.coeff k : ℝ)| := abs_pos.mpr (Rat.cast_ne_zero.mpr hne)
    let S : ℝ := ∑ i ∈ Finset.range (p.natDegree + 1), |(p.coeff i : ℝ)|
    have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    have hsmall : ∀ x : ℝ, 0 < x → x < 1 / 2 →
        |(p.coeff k : ℝ)| ≤ (C + S) * x := by
      intro x hx0 hx1
      have hdecomp : (Polynomial.aeval (x : ℂ) p : ℂ) =
          (p.coeff k : ℂ) * (x : ℂ) ^ k +
            ∑ i ∈ (Finset.range (p.natDegree + 1)).filter (k < ·),
              (p.coeff i : ℂ) * (x : ℂ) ^ i := by
        rw [Polynomial.aeval_eq_sum_range]
        by_cases hkle : k ≤ p.natDegree
        · have hkmem : k ∈ Finset.range (p.natDegree + 1) :=
            Finset.mem_range.mpr (Nat.lt_succ_of_le hkle)
          rw [← Finset.add_sum_erase _ _ hkmem]
          congr 1
          · simp [Algebra.smul_def]
          · rw [← Finset.sum_filter_add_sum_filter_not
              (s := (Finset.range (p.natDegree + 1)).erase k) (p := (k < ·))]
            have hzero : ∑ i ∈ ((Finset.range (p.natDegree + 1)).erase k).filter (¬ k < ·),
                p.coeff i • (x : ℂ) ^ i = 0 := by
              refine Finset.sum_eq_zero fun i hi ↦ ?_
              simp only [Finset.mem_filter, Finset.mem_erase] at hi
              have hilt : i < k := lt_of_le_of_ne (not_lt.mp hi.2) hi.1.1
              rw [ih i hilt (hilt.trans hkN), zero_smul]
            rw [hzero, add_zero]
            refine Finset.sum_congr ?_ fun i _ ↦ by simp [Algebra.smul_def]
            ext i
            simp only [Finset.mem_filter, Finset.mem_erase]
            constructor
            · rintro ⟨⟨_, hi2⟩, hi3⟩; exact ⟨hi2, hi3⟩
            · rintro ⟨hi1, hi2⟩; exact ⟨⟨ne_of_gt hi2, hi1⟩, hi2⟩
        · exfalso
          exact hne (Polynomial.coeff_eq_zero_of_natDegree_lt (not_le.mp hkle))
      have htail :
          ‖∑ i ∈ (Finset.range (p.natDegree + 1)).filter (k < ·),
            (p.coeff i : ℂ) * (x : ℂ) ^ i‖ ≤ S * x ^ (k + 1) := by
        refine (norm_sum_le _ _).trans ?_
        calc ∑ i ∈ (Finset.range (p.natDegree + 1)).filter (k < ·),
              ‖(p.coeff i : ℂ) * (x : ℂ) ^ i‖
            ≤ ∑ i ∈ (Finset.range (p.natDegree + 1)).filter (k < ·),
                |(p.coeff i : ℝ)| * x ^ (k + 1) := by
              refine Finset.sum_le_sum fun i hi ↦ ?_
              have hik : k + 1 ≤ i := (Finset.mem_filter.mp hi).2
              rw [norm_mul, norm_pow, Complex.norm_ratCast, Complex.norm_real,
                Real.norm_of_nonneg hx0.le]
              refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
              exact pow_le_pow_of_le_one hx0.le (by linarith) hik
          _ = (∑ i ∈ (Finset.range (p.natDegree + 1)).filter (k < ·), |(p.coeff i : ℝ)|) *
                x ^ (k + 1) := (Finset.sum_mul ..).symm
          _ ≤ S * x ^ (k + 1) := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                fun _ _ _ ↦ abs_nonneg _
      have hck : |(p.coeff k : ℝ)| * x ^ k = ‖(p.coeff k : ℂ) * (x : ℂ) ^ k‖ := by
        rw [norm_mul, norm_pow, Complex.norm_ratCast, Complex.norm_real,
          Real.norm_of_nonneg hx0.le]
      have htri : |(p.coeff k : ℝ)| * x ^ k ≤
          ‖(Polynomial.aeval (x : ℂ) p : ℂ)‖ +
            ‖∑ i ∈ (Finset.range (p.natDegree + 1)).filter (k < ·),
              (p.coeff i : ℂ) * (x : ℂ) ^ i‖ := by
        rw [hck]
        have hsub : (p.coeff k : ℂ) * (x : ℂ) ^ k =
            (Polynomial.aeval (x : ℂ) p : ℂ) -
              ∑ i ∈ (Finset.range (p.natDegree + 1)).filter (k < ·),
                (p.coeff i : ℂ) * (x : ℂ) ^ i := by
          rw [hdecomp, add_sub_cancel_right]
        rw [hsub]
        exact norm_sub_le _ _
      have hxN : x ^ N ≤ x ^ (k + 1) :=
        pow_le_pow_of_le_one hx0.le (by linarith) (Nat.succ_le_of_lt hkN)
      have hcomb : |(p.coeff k : ℝ)| * x ^ k ≤ (C + S) * x ^ (k + 1) := by
        have hb := hbound x hx0 hx1
        have hCx : C * x ^ N ≤ C * x ^ (k + 1) := mul_le_mul_of_nonneg_left hxN hC
        linarith
      rw [pow_succ, ← mul_assoc, mul_comm (C + S) (x ^ k), mul_assoc] at hcomb
      have hxk_pos : 0 < x ^ k := pow_pos hx0 k
      nlinarith
    let x₀ : ℝ := min (1 / 4) (|(p.coeff k : ℝ)| / (2 * (C + S) + 1))
    have hx₀_pos : 0 < x₀ := lt_min (by norm_num) (div_pos habs_pos (by linarith))
    have hx₀_lt : x₀ < 1 / 2 := (min_le_left _ _).trans_lt (by norm_num)
    have hx₀_le : x₀ ≤ |(p.coeff k : ℝ)| / (2 * (C + S) + 1) := min_le_right _ _
    have hcontra := hsmall x₀ hx₀_pos hx₀_lt
    have hle2 : (C + S) * x₀ ≤ (C + S) * (|(p.coeff k : ℝ)| / (2 * (C + S) + 1)) :=
      mul_le_mul_of_nonneg_left hx₀_le (by linarith)
    have hlt2 : (C + S) * (|(p.coeff k : ℝ)| / (2 * (C + S) + 1)) < |(p.coeff k : ℝ)| := by
      rw [mul_div_assoc', div_lt_iff₀ (by linarith)]
      nlinarith
    linarith

private lemma aeval_zero_quarticPadeP (r : ℕ) :
    (Polynomial.aeval (0 : ℂ) (quarticPadeP r) : ℂ) =
      (-1 : ℂ) ^ r * ((2 * r).choose r : ℂ) := by
  rw [quarticPadeP_def, map_smul, map_sum, Algebra.smul_def, eq_ratCast]
  simp only [Rat.cast_pow, Rat.cast_neg, Rat.cast_one]
  congr 1
  rw [Finset.sum_eq_single r]
  · simp [two_mul]
  · intro j hj hjne
    have hjlt : j < r := lt_of_le_of_ne (Nat.le_of_lt_succ (Finset.mem_range.mp hj)) hjne
    have hpos : 0 < r - j := by omega
    simp [zero_pow (Nat.ne_of_gt hpos)]
  · intro h
    exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self r)) h

private lemma norm_remainder_lower_bound (r : ℕ) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ x : ℝ, 0 < x → x < 1 / 2 →
      c₀ * x ^ (2 * r + 1) ≤
        ‖(Polynomial.aeval (x : ℂ) (quarticPadeP r) : ℂ) *
            (1 - (x : ℂ)) ^ (1 / 4 : ℂ) -
          Polynomial.aeval (x : ℂ) (quarticPadeQ r)‖ := by
  let P : ℝ := ‖∏ s ∈ Finset.range (2 * r + 1), ((r : ℂ) + 1 / 4 - (s : ℂ))‖ /
      ((r.factorial : ℝ) ^ 2)
  have hP_pos : 0 < P := by
    refine div_pos ?_ (by positivity)
    rw [norm_pos_iff, Finset.prod_ne_zero_iff]
    intro s _ hzero
    have h4 : (4 : ℂ) * ((r : ℂ) + 1 / 4 - (s : ℂ)) = 0 := by rw [hzero, mul_zero]
    have hre := congrArg Complex.re h4
    simp only [Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero,
      Complex.sub_re, Complex.add_re, Complex.natCast_re, Complex.div_ofNat_re,
      Complex.one_re, Complex.zero_re] at hre
    have hint : (4 * (r : ℤ) + 1 - 4 * (s : ℤ) : ℝ) = 0 := by
      push_cast
      linarith
    have hint' : (4 : ℤ) * (r : ℤ) + 1 - 4 * (s : ℤ) = 0 := by exact_mod_cast hint
    omega
  let I₀ : ℝ := ∫ t in (0 : ℝ)..1, t ^ r * (1 - t) ^ r
  have hI₀_pos : 0 < I₀ := by
    have hcont : ContinuousOn (fun t : ℝ ↦ t ^ r * (1 - t) ^ r) (Set.Icc 0 1) := by fun_prop
    exact intervalIntegral.integral_pos (a := (0 : ℝ)) (b := 1) zero_lt_one hcont
      (fun t ht ↦ mul_nonneg (pow_nonneg ht.1.le r) (pow_nonneg (by linarith [ht.2]) r))
      ⟨1 / 2, ⟨by norm_num, by norm_num⟩, by positivity⟩
  refine ⟨P * I₀, mul_pos hP_pos hI₀_pos, fun x hx0 hx1 ↦ ?_⟩
  have hxz : ‖(x : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg hx0.le]
    linarith
  rw [quarticPade_eval_sub_eq_integral r hxz, norm_mul, norm_mul, norm_pow, norm_neg,
    norm_div, norm_pow, Complex.norm_natCast, Complex.norm_real, Real.norm_of_nonneg hx0.le]
  have hint_real :
      (∫ t in (0 : ℝ)..1,
        (t : ℂ) ^ r * (1 - (t : ℂ)) ^ r * (1 - (t : ℂ) * (x : ℂ)) ^ (-(r : ℂ) - 3 / 4)) =
      ((∫ t in (0 : ℝ)..1,
        t ^ r * (1 - t) ^ r * (1 - t * x) ^ (-(r : ℝ) - 3 / 4) : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_ofReal]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le zero_le_one] at ht
    have hpos : 0 < 1 - t * x := by nlinarith [ht.1, ht.2]
    have h1 : (1 - (t : ℂ) * (x : ℂ)) = ((1 - t * x : ℝ) : ℂ) := by push_cast; ring
    have h2 : (-(r : ℂ) - 3 / 4) = ((-(r : ℝ) - 3 / 4 : ℝ) : ℂ) := by push_cast; ring
    rw [h1, h2, ← Complex.ofReal_cpow hpos.le]
    push_cast
    ring
  rw [hint_real, Complex.norm_real]
  have hint_ge : I₀ ≤ ∫ t in (0 : ℝ)..1,
      t ^ r * (1 - t) ^ r * (1 - t * x) ^ (-(r : ℝ) - 3 / 4) := by
    refine intervalIntegral.integral_mono_on zero_le_one ?_ ?_ fun t ht ↦ ?_
    · exact (ContinuousOn.intervalIntegrable (by fun_prop))
    · have hcont : ContinuousOn
          (fun t : ℝ ↦ t ^ r * (1 - t) ^ r * (1 - t * x) ^ (-(r : ℝ) - 3 / 4))
          (Set.uIcc 0 1) := by
        refine (by fun_prop : ContinuousOn (fun t : ℝ ↦ t ^ r * (1 - t) ^ r) _).mul ?_
        intro t ht
        rw [Set.uIcc_of_le zero_le_one] at ht
        have hpos : 0 < 1 - t * x := by nlinarith [ht.1, ht.2]
        have hc : ContinuousAt (fun u : ℝ ↦ 1 - u * x) t := by fun_prop
        exact (hc.rpow continuousAt_const (Or.inl hpos.ne')).continuousWithinAt
      exact hcont.intervalIntegrable
    · have hpos : 0 < 1 - t * x := by nlinarith [ht.1, ht.2]
      have hle1 : 1 - t * x ≤ 1 := by nlinarith [ht.1, ht.2]
      have hpow_ge : (1 : ℝ) ≤ (1 - t * x) ^ (-(r : ℝ) - 3 / 4) := by
        calc (1 : ℝ) = (1 - t * x) ^ (0 : ℝ) := (Real.rpow_zero _).symm
          _ ≤ (1 - t * x) ^ (-(r : ℝ) - 3 / 4) :=
            Real.rpow_le_rpow_of_exponent_ge hpos hle1 (by linarith)
      have hnn : 0 ≤ t ^ r * (1 - t) ^ r :=
        mul_nonneg (pow_nonneg ht.1 r) (pow_nonneg (by linarith [ht.2]) r)
      nlinarith
  have hnorm_ge : I₀ ≤ ‖∫ t in (0 : ℝ)..1,
      t ^ r * (1 - t) ^ r * (1 - t * x) ^ (-(r : ℝ) - 3 / 4)‖ := by
    rw [Real.norm_of_nonneg (hI₀_pos.le.trans hint_ge)]
    exact hint_ge
  calc P * I₀ * x ^ (2 * r + 1)
      = x ^ (2 * r + 1) * P * I₀ := by ring
    _ ≤ x ^ (2 * r + 1) * P * ‖∫ t in (0 : ℝ)..1,
          t ^ r * (1 - t) ^ r * (1 - t * x) ^ (-(r : ℝ) - 3 / 4)‖ := by
        gcongr

/-- Non-vanishing of the consecutive diagonal Padé determinant away from `z = 0`. -/
theorem quarticPade_det_ne_zero (r : ℕ) {z : ℂ} (hz : z ≠ 0) :
    (Polynomial.aeval z (quarticPadeP r) : ℂ) * Polynomial.aeval z (quarticPadeQ (r + 1)) -
      Polynomial.aeval z (quarticPadeP (r + 1)) * Polynomial.aeval z (quarticPadeQ r) ≠ 0 := by
  let D : Polynomial ℚ :=
    quarticPadeP r * quarticPadeQ (r + 1) - quarticPadeP (r + 1) * quarticPadeQ r
  have hD_deg : D.natDegree ≤ 2 * r + 1 := by
    refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · exact Polynomial.natDegree_mul_le.trans
        (by linarith [quarticPadeP_natDegree_le r, quarticPadeQ_natDegree_le (r + 1)])
    · exact Polynomial.natDegree_mul_le.trans
        (by linarith [quarticPadeP_natDegree_le (r + 1), quarticPadeQ_natDegree_le r])
  have hD_rem : ∀ w : ℂ,
      (Polynomial.aeval w D : ℂ) =
        Polynomial.aeval w (quarticPadeP (r + 1)) *
            ((Polynomial.aeval w (quarticPadeP r) : ℂ) * (1 - w) ^ (1 / 4 : ℂ) -
              Polynomial.aeval w (quarticPadeQ r)) -
          Polynomial.aeval w (quarticPadeP r) *
            ((Polynomial.aeval w (quarticPadeP (r + 1)) : ℂ) * (1 - w) ^ (1 / 4 : ℂ) -
              Polynomial.aeval w (quarticPadeQ (r + 1))) := by
    intro w
    simp only [D, map_sub, map_mul]
    ring
  let M₀ : ℝ := ∑ i ∈ Finset.range ((quarticPadeP r).natDegree + 1),
      |((quarticPadeP r).coeff i : ℝ)|
  let M₁ : ℝ := ∑ i ∈ Finset.range ((quarticPadeP (r + 1)).natDegree + 1),
      |((quarticPadeP (r + 1)).coeff i : ℝ)|
  have hM₀ : 0 ≤ M₀ := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hM₁ : 0 ≤ M₁ := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  let K₀ : ℝ := ((r : ℝ) + 1) / 4 * (1 / 4 : ℝ) ^ r * (2 : ℝ) ^ (r + 1)
  let K₁ : ℝ := (((r + 1 : ℕ) : ℝ) + 1) / 4 * (1 / 4 : ℝ) ^ (r + 1) * (2 : ℝ) ^ (r + 2)
  have hK₀ : 0 ≤ K₀ := by positivity
  have hK₁ : 0 ≤ K₁ := by positivity
  have hrem_x : ∀ (m : ℕ) (x : ℝ), 0 < x → x < 1 / 2 →
      ‖(Polynomial.aeval (x : ℂ) (quarticPadeP m) : ℂ) * (1 - (x : ℂ)) ^ (1 / 4 : ℂ) -
        Polynomial.aeval (x : ℂ) (quarticPadeQ m)‖ ≤
        (((m : ℝ) + 1) / 4 * (1 / 4 : ℝ) ^ m * (2 : ℝ) ^ (m + 1)) * x ^ (2 * m + 1) := by
    intro m x hx0 hx1
    have hxz : ‖(x : ℂ)‖ < 1 := by
      rw [Complex.norm_real, Real.norm_of_nonneg hx0.le]; linarith
    have hb := norm_quarticPade_remainder_le m hxz
    rw [Complex.norm_real, Real.norm_of_nonneg hx0.le] at hb
    have h1mx : (1 / 2 : ℝ) ^ (m + 1) ≤ (1 - x) ^ (m + 1) :=
      pow_le_pow_left₀ (by norm_num) (by linarith) (m + 1)
    have hinv : ((1 - x) ^ (m + 1))⁻¹ ≤ (2 : ℝ) ^ (m + 1) := by
      have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ (m + 1) := by positivity
      calc ((1 - x) ^ (m + 1))⁻¹ ≤ ((1 / 2 : ℝ) ^ (m + 1))⁻¹ :=
            inv_anti₀ hpos h1mx
        _ = (2 : ℝ) ^ (m + 1) := by rw [one_div, inv_pow, inv_inv]
    calc ‖(Polynomial.aeval (x : ℂ) (quarticPadeP m) : ℂ) * (1 - (x : ℂ)) ^ (1 / 4 : ℂ) -
            Polynomial.aeval (x : ℂ) (quarticPadeQ m)‖
        ≤ ((m : ℝ) + 1) / 4 * (1 / 4 : ℝ) ^ m * x ^ (2 * m + 1) * ((1 - x) ^ (m + 1))⁻¹ := by
          rw [← div_eq_mul_inv]; exact hb
      _ ≤ ((m : ℝ) + 1) / 4 * (1 / 4 : ℝ) ^ m * x ^ (2 * m + 1) * (2 : ℝ) ^ (m + 1) := by
          gcongr
      _ = (((m : ℝ) + 1) / 4 * (1 / 4 : ℝ) ^ m * (2 : ℝ) ^ (m + 1)) * x ^ (2 * m + 1) := by
          ring
  have hD_bound : ∀ x : ℝ, 0 < x → x < 1 / 2 →
      ‖(Polynomial.aeval (x : ℂ) D : ℂ)‖ ≤ (M₁ * K₀ + M₀ * K₁) * x ^ (2 * r + 1) := by
    intro x hx0 hx1
    rw [hD_rem (x : ℂ)]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    have hp₀ := aeval_poly_norm_le_sum_coeffs (quarticPadeP r) hx0.le (by linarith)
    have hp₁ := aeval_poly_norm_le_sum_coeffs (quarticPadeP (r + 1)) hx0.le (by linarith)
    have hr₀ := hrem_x r x hx0 hx1
    have hr₁ := hrem_x (r + 1) x hx0 hx1
    have hxpow : x ^ (2 * (r + 1) + 1) ≤ x ^ (2 * r + 1) :=
      pow_le_pow_of_le_one hx0.le (by linarith) (by omega)
    have h1 : ‖(Polynomial.aeval (x : ℂ) (quarticPadeP (r + 1)) : ℂ)‖ *
        ‖(Polynomial.aeval (x : ℂ) (quarticPadeP r) : ℂ) * (1 - (x : ℂ)) ^ (1 / 4 : ℂ) -
          Polynomial.aeval (x : ℂ) (quarticPadeQ r)‖ ≤ M₁ * K₀ * x ^ (2 * r + 1) := by
      calc _ ≤ M₁ * (K₀ * x ^ (2 * r + 1)) := mul_le_mul hp₁ hr₀ (norm_nonneg _) hM₁
        _ = M₁ * K₀ * x ^ (2 * r + 1) := by ring
    have h2 : ‖(Polynomial.aeval (x : ℂ) (quarticPadeP r) : ℂ)‖ *
        ‖(Polynomial.aeval (x : ℂ) (quarticPadeP (r + 1)) : ℂ) * (1 - (x : ℂ)) ^ (1 / 4 : ℂ) -
          Polynomial.aeval (x : ℂ) (quarticPadeQ (r + 1))‖ ≤ M₀ * K₁ * x ^ (2 * r + 1) := by
      calc _ ≤ M₀ * (K₁ * x ^ (2 * (r + 1) + 1)) := mul_le_mul hp₀ hr₁ (norm_nonneg _) hM₀
        _ ≤ M₀ * (K₁ * x ^ (2 * r + 1)) := by gcongr
        _ = M₀ * K₁ * x ^ (2 * r + 1) := by ring
    linarith
  have hcoeff_zero := poly_coeff_eq_zero_of_bound D (2 * r + 1) (M₁ * K₀ + M₀ * K₁)
    (by positivity) hD_bound
  have hD_monomial : D = Polynomial.C (D.coeff (2 * r + 1)) * Polynomial.X ^ (2 * r + 1) := by
    ext n
    rw [Polynomial.coeff_C_mul_X_pow]
    split_ifs with hn
    · rw [hn]
    · rcases lt_or_gt_of_ne hn with hlt | hgt
      · exact hcoeff_zero n hlt
      · exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hD_deg hgt)
  have hlead_ne : D.coeff (2 * r + 1) ≠ 0 := by
    intro hzero
    have hD0 : D = 0 := by rw [hD_monomial, hzero, map_zero, zero_mul]
    obtain ⟨c₀, hc₀_pos, hc₀⟩ := norm_remainder_lower_bound r
    have hp1_lower : ∃ δ : ℝ, 0 < δ ∧ δ < 1 / 2 ∧ ∀ x : ℝ, 0 < x → x < δ →
        (1 / 2 : ℝ) ≤ ‖(Polynomial.aeval (x : ℂ) (quarticPadeP (r + 1)) : ℂ)‖ := by
      let p1 := quarticPadeP (r + 1)
      have hp1_0 : (1 : ℝ) ≤ ‖(Polynomial.aeval (0 : ℂ) p1 : ℂ)‖ := by
        rw [aeval_zero_quarticPadeP (r + 1), norm_mul, norm_pow, norm_neg, norm_one, one_pow,
          one_mul, Complex.norm_natCast]
        exact_mod_cast Nat.choose_pos (by omega : r + 1 ≤ 2 * (r + 1))
      refine ⟨min (1 / 4) (1 / (2 * (M₁ + 1))),
        lt_min (by norm_num) (by positivity),
        (min_le_left _ _).trans_lt (by norm_num),
        fun x hx0 hxδ ↦ ?_⟩
      have hdiff :
          ‖(Polynomial.aeval (x : ℂ) p1 : ℂ) - Polynomial.aeval (0 : ℂ) p1‖ ≤ M₁ * x := by
        have hsub : (Polynomial.aeval (x : ℂ) p1 : ℂ) - Polynomial.aeval (0 : ℂ) p1 =
            ∑ i ∈ (Finset.range (p1.natDegree + 1)).filter (0 < ·),
              (p1.coeff i : ℂ) * (x : ℂ) ^ i := by
          rw [Polynomial.aeval_eq_sum_range, Finset.sum_range_succ', pow_zero]
          have h0 : (Polynomial.aeval (0 : ℂ) p1 : ℂ) = p1.coeff 0 • (1 : ℂ) := by
            rw [Polynomial.aeval_def, Polynomial.eval₂_at_zero, Algebra.smul_def, mul_one]
          rw [h0, add_sub_cancel_right]
          rw [Finset.sum_filter, Finset.sum_range_succ']
          simp only [lt_self_iff_false, ↓reduceIte, add_zero]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp [Algebra.smul_def]
        rw [hsub]
        refine (norm_sum_le _ _).trans ?_
        calc ∑ i ∈ (Finset.range (p1.natDegree + 1)).filter (0 < ·),
              ‖(p1.coeff i : ℂ) * (x : ℂ) ^ i‖
            ≤ ∑ i ∈ (Finset.range (p1.natDegree + 1)).filter (0 < ·),
                |(p1.coeff i : ℝ)| * x := by
              refine Finset.sum_le_sum fun i hi ↦ ?_
              have hi1 : 1 ≤ i := (Finset.mem_filter.mp hi).2
              rw [norm_mul, norm_pow, Complex.norm_ratCast, Complex.norm_real,
                Real.norm_of_nonneg hx0.le]
              refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
              have hle : x < 1 := hxδ.trans ((min_le_left _ _).trans_lt (by norm_num))
              calc x ^ i ≤ x ^ 1 := pow_le_pow_of_le_one hx0.le hle.le hi1
                _ = x := pow_one x
          _ = (∑ i ∈ (Finset.range (p1.natDegree + 1)).filter (0 < ·),
                |(p1.coeff i : ℝ)|) * x := (Finset.sum_mul ..).symm
          _ ≤ M₁ * x := by
              refine mul_le_mul_of_nonneg_right ?_ hx0.le
              exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                fun _ _ _ ↦ abs_nonneg _
      have hxle : x < 1 / (2 * (M₁ + 1)) := hxδ.trans_le (min_le_right _ _)
      have hMx : M₁ * x ≤ 1 / 2 := by
        have hpos : (0 : ℝ) < 2 * (M₁ + 1) := by linarith
        have : M₁ * x ≤ M₁ * (1 / (2 * (M₁ + 1))) :=
          mul_le_mul_of_nonneg_left hxle.le hM₁
        have : M₁ * (1 / (2 * (M₁ + 1))) ≤ 1 / 2 := by
          rw [mul_one_div, div_le_div_iff₀ hpos (by norm_num)]
          linarith
        linarith
      have htri := norm_sub_norm_le (Polynomial.aeval (0 : ℂ) p1 : ℂ)
        (Polynomial.aeval (x : ℂ) p1 : ℂ)
      rw [norm_sub_rev] at htri
      linarith
    obtain ⟨δ, hδ_pos, hδ_lt, hδ⟩ := hp1_lower
    let x : ℝ := min (δ / 2) (c₀ / (4 * (M₀ * K₁ + 1)))
    have hx_pos : 0 < x := lt_min (by linarith) (div_pos hc₀_pos (by positivity))
    have hx_lt_δ : x < δ := (min_le_left _ _).trans_lt (by linarith)
    have hx_lt_half : x < 1 / 2 := hx_lt_δ.trans hδ_lt
    have hEq0 : (Polynomial.aeval (x : ℂ) D : ℂ) = 0 := by rw [hD0, map_zero]
    rw [hD_rem (x : ℂ), sub_eq_zero] at hEq0
    have hnorm_eq := congrArg norm hEq0
    rw [norm_mul, norm_mul] at hnorm_eq
    have hlhs : (1 / 2 : ℝ) * (c₀ * x ^ (2 * r + 1)) ≤
        ‖(Polynomial.aeval (x : ℂ) (quarticPadeP (r + 1)) : ℂ)‖ *
          ‖(Polynomial.aeval (x : ℂ) (quarticPadeP r) : ℂ) * (1 - (x : ℂ)) ^ (1 / 4 : ℂ) -
            Polynomial.aeval (x : ℂ) (quarticPadeQ r)‖ :=
      mul_le_mul (hδ x hx_pos hx_lt_δ) (hc₀ x hx_pos hx_lt_half) (by positivity) (by positivity)
    have hrhs :
        ‖(Polynomial.aeval (x : ℂ) (quarticPadeP r) : ℂ)‖ *
          ‖(Polynomial.aeval (x : ℂ) (quarticPadeP (r + 1)) : ℂ) * (1 - (x : ℂ)) ^ (1 / 4 : ℂ) -
            Polynomial.aeval (x : ℂ) (quarticPadeQ (r + 1))‖ ≤
          M₀ * K₁ * x ^ (2 * r + 3) := by
      have hp₀ := aeval_poly_norm_le_sum_coeffs (quarticPadeP r) hx_pos.le (by linarith)
      have hr₁ := hrem_x (r + 1) x hx_pos hx_lt_half
      have heq : 2 * (r + 1) + 1 = 2 * r + 3 := by omega
      rw [heq] at hr₁
      calc _ ≤ M₀ * (K₁ * x ^ (2 * r + 3)) := mul_le_mul hp₀ hr₁ (norm_nonneg _) hM₀
        _ = M₀ * K₁ * x ^ (2 * r + 3) := by ring
    have hcomb : (1 / 2 : ℝ) * c₀ * x ^ (2 * r + 1) ≤ M₀ * K₁ * x ^ (2 * r + 3) := by
      linarith
    have hpow_split : x ^ (2 * r + 3) = x ^ (2 * r + 1) * x ^ 2 := by
      rw [← pow_add]
    rw [hpow_split] at hcomb
    have hxpow_pos : 0 < x ^ (2 * r + 1) := pow_pos hx_pos (2 * r + 1)
    have hineq : (1 / 2 : ℝ) * c₀ ≤ M₀ * K₁ * x ^ 2 := by
      nlinarith
    have hx_le : x ≤ c₀ / (4 * (M₀ * K₁ + 1)) := min_le_right _ _
    have hx2_le : x ^ 2 ≤ x := by nlinarith
    have hMKx : M₀ * K₁ * x ^ 2 ≤ M₀ * K₁ * (c₀ / (4 * (M₀ * K₁ + 1))) := by
      have hMK : 0 ≤ M₀ * K₁ := by positivity
      exact mul_le_mul_of_nonneg_left (hx2_le.trans hx_le) hMK
    have hlt : M₀ * K₁ * (c₀ / (4 * (M₀ * K₁ + 1))) < (1 / 2 : ℝ) * c₀ := by
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
      nlinarith
    linarith
  have hDz : (Polynomial.aeval z D : ℂ) =
      (Polynomial.aeval z (quarticPadeP r) : ℂ) * Polynomial.aeval z (quarticPadeQ (r + 1)) -
        Polynomial.aeval z (quarticPadeP (r + 1)) * Polynomial.aeval z (quarticPadeQ r) := by
    simp [D]
  rw [← hDz, hD_monomial, map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X, eq_ratCast]
  exact mul_ne_zero (Rat.cast_ne_zero.mpr hlead_ne) (pow_ne_zero _ hz)

private lemma abs_prod_quarter_div_factorial_le (r m : ℕ) (hm : m ≤ r) :
    |∏ s ∈ Finset.range m, ((r : ℝ) + 1 / 4 - (s : ℝ))| / (m.factorial : ℝ) ≤
      ((r + 1).choose m : ℝ) := by
  have hnonneg : ∀ s ∈ Finset.range m, 0 ≤ (r : ℝ) + 1 / 4 - (s : ℝ) := by
    intro s hs
    have hs' : s < m := Finset.mem_range.mp hs
    have : (s : ℝ) ≤ (r : ℝ) := by exact_mod_cast (hs'.le.trans hm)
    linarith
  rw [abs_of_nonneg (Finset.prod_nonneg hnonneg)]
  have hprod_le : ∏ s ∈ Finset.range m, ((r : ℝ) + 1 / 4 - (s : ℝ)) ≤
      ∏ s ∈ Finset.range m, (((r + 1 - s : ℕ) : ℝ)) := by
    refine Finset.prod_le_prod₀ hnonneg fun s hs ↦ ?_
    have hs' : s < m := Finset.mem_range.mp hs
    have hsle : s ≤ r + 1 := by omega
    rw [Nat.cast_sub hsle]
    push_cast
    linarith
  have hdesc : ∀ k : ℕ, ∏ s ∈ Finset.range k, (((r + 1 - s : ℕ) : ℝ)) =
      (((r + 1).descFactorial k : ℕ) : ℝ) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.prod_range_succ, ih, Nat.descFactorial_succ]
      push_cast
      ring
  have hchoose : (((r + 1).descFactorial m : ℕ) : ℝ) =
      ((r + 1).choose m : ℝ) * (m.factorial : ℝ) := by
    have h := Nat.descFactorial_eq_factorial_mul_choose (r + 1) m
    exact_mod_cast h.trans (mul_comm _ _)
  rw [div_le_iff₀ (by positivity)]
  calc ∏ s ∈ Finset.range m, ((r : ℝ) + 1 / 4 - (s : ℝ))
      ≤ ∏ s ∈ Finset.range m, (((r + 1 - s : ℕ) : ℝ)) := hprod_le
    _ = ((r + 1).choose m : ℝ) * (m.factorial : ℝ) := (hdesc m).trans hchoose

/-- Upper bound on the scaled Padé polynomial `M ^ r * aeval z (quarticPadeP r)`. -/
theorem norm_mul_pow_quarticPadeP_le (r : ℕ) (M z : ℂ) :
    ‖M ^ r * Polynomial.aeval z (quarticPadeP r)‖ ≤
    (4 : ℝ) ^ r * ∑ j ∈ Finset.range (r + 1),
      ((r + 1).choose (r - j) : ℝ) * ‖M * z‖ ^ (r - j) * ‖M * (1 - z)‖ ^ j := by
  rw [quarticPadeP_def, map_smul, map_sum, Algebra.smul_def, eq_ratCast,
    ← mul_assoc, mul_comm (M ^ r), mul_assoc, norm_mul]
  have hneg1 : ‖(((-1 : ℚ) ^ r : ℚ) : ℂ)‖ = 1 := by
    push_cast
    simp
  rw [hneg1, one_mul, Finset.mul_sum, Finset.mul_sum]
  refine (norm_sum_le _ _).trans ?_
  refine Finset.sum_le_sum fun j hj ↦ ?_
  have hj' : j ≤ r := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  simp only [map_mul, map_pow, map_sub, map_one, Polynomial.aeval_C, Polynomial.aeval_X,
    eq_ratCast]
  have hMsplit : M ^ r *
      (((((r + j).choose r : ℚ) *
          (∏ s ∈ Finset.range (r - j), ((r : ℚ) + 1 / 4 - (s : ℚ))) /
          ((r - j).factorial : ℚ) : ℚ) : ℂ) * z ^ (r - j) * (1 - z) ^ j) =
      ((((r + j).choose r : ℚ) *
          (∏ s ∈ Finset.range (r - j), ((r : ℚ) + 1 / 4 - (s : ℚ))) /
          ((r - j).factorial : ℚ) : ℚ) : ℂ) *
        (M * z) ^ (r - j) * (M * (1 - z)) ^ j := by
    rw [mul_pow, mul_pow]
    have hMr : M ^ (r - j) * M ^ j = M ^ r := by
      rw [← pow_add, Nat.sub_add_cancel hj']
    linear_combination
      (((((r + j).choose r : ℚ) *
          (∏ s ∈ Finset.range (r - j), ((r : ℚ) + 1 / 4 - (s : ℚ))) /
          ((r - j).factorial : ℚ) : ℚ) : ℂ) * z ^ (r - j) * (1 - z) ^ j) * (-hMr)
  rw [hMsplit, norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_ratCast]
  have hcoeff_le :
      |((((r + j).choose r : ℚ) *
          (∏ s ∈ Finset.range (r - j), ((r : ℚ) + 1 / 4 - (s : ℚ))) /
          ((r - j).factorial : ℚ) : ℚ) : ℝ)| ≤
        (4 : ℝ) ^ r * ((r + 1).choose (r - j) : ℝ) := by
    push_cast
    rw [abs_div, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((r + j).choose r : ℝ)),
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((r - j).factorial : ℝ)), mul_div_assoc]
    have hchoose_le : ((r + j).choose r : ℝ) ≤ (4 : ℝ) ^ r := by
      have h1 : (r + j).choose r ≤ (2 * r).choose r :=
        Nat.choose_le_choose r (by omega)
      have h2 : (2 * r).choose r ≤ 2 ^ (2 * r) := Nat.choose_le_two_pow (2 * r) r
      have h3 : (2 : ℝ) ^ (2 * r) = (4 : ℝ) ^ r := by
        rw [pow_mul]
        norm_num
      have h12 : ((r + j).choose r : ℝ) ≤ (2 : ℝ) ^ (2 * r) := by
        exact_mod_cast h1.trans h2
      linarith
    have hprod_le := abs_prod_quarter_div_factorial_le r (r - j) (Nat.sub_le r j)
    exact mul_le_mul hchoose_le hprod_le (by positivity) (by positivity)
  calc |((((r + j).choose r : ℚ) *
          (∏ s ∈ Finset.range (r - j), ((r : ℚ) + 1 / 4 - (s : ℚ))) /
          ((r - j).factorial : ℚ) : ℚ) : ℝ)| *
        ‖M * z‖ ^ (r - j) * ‖M * (1 - z)‖ ^ j
      ≤ ((4 : ℝ) ^ r * ((r + 1).choose (r - j) : ℝ)) *
          ‖M * z‖ ^ (r - j) * ‖M * (1 - z)‖ ^ j := by
        gcongr
    _ = (4 : ℝ) ^ r * (((r + 1).choose (r - j) : ℝ) *
          ‖M * z‖ ^ (r - j) * ‖M * (1 - z)‖ ^ j) := by ring

end Complex

namespace Rat

open scoped BigOperators

private lemma factorial_two_mul (k : ℕ) :
    (2 * k).factorial = 2 ^ k * k.factorial * ∏ j ∈ Finset.range k, (2 * j + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ,
      ih, Finset.prod_range_succ, pow_succ, Nat.factorial_succ]
    ring

private lemma factorial_factor_two_pow_mul_odd (m : ℕ) :
    ∃ e q : ℕ, m.factorial = 2 ^ e * q ∧ Odd q ∧ e ≤ m := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · rcases eq_or_ne k 0 with rfl | hk
      · exact ⟨0, 1, by simp, odd_one, le_rfl⟩
      · have hlt : k < k + k := by omega
        obtain ⟨e', q', hfac', hodd', he'⟩ := ih k hlt
        refine ⟨k + e', q' * ∏ j ∈ Finset.range k, (2 * j + 1), ?_, ?_, by omega⟩
        · rw [← two_mul, factorial_two_mul, hfac', pow_add]
          ring
        · refine hodd'.mul ?_
          clear ih hlt hfac' hodd' he' hk
          induction k with
          | zero => simp
          | succ n ihn =>
            rw [Finset.prod_range_succ]
            exact ihn.mul ⟨n, rfl⟩
    · have hlt : 2 * k < 2 * k + 1 := by omega
      obtain ⟨e, q, hfac, hodd, he⟩ := ih (2 * k) hlt
      refine ⟨e, (2 * k + 1) * q, ?_, Odd.mul ⟨k, rfl⟩ hodd, by omega⟩
      rw [Nat.factorial_succ, hfac]
      ring

private lemma factorial_dvd_two_pow_mul_prod_quarter (r m : ℕ) :
    ((m.factorial : ℕ) : ℤ) ∣
      (2 : ℤ) ^ m * ∏ s ∈ Finset.range m, (4 * (r : ℤ) + 1 - 4 * (s : ℤ)) := by
  obtain ⟨e, q, hfac, ⟨t, ht⟩, he⟩ := factorial_factor_two_pow_mul_odd m
  have hfacZ : (m.factorial : ℤ) = (2 : ℤ) ^ e * (q : ℤ) := by exact_mod_cast hfac
  rw [hfacZ]
  have hcop : IsCoprime ((2 : ℤ) ^ e) (q : ℤ) := by
    have h2q : IsCoprime (2 : ℤ) (q : ℤ) :=
      ⟨-(t : ℤ), 1, by rw [ht]; push_cast; ring⟩
    exact h2q.pow_left
  refine hcop.mul_dvd ?_ ?_
  · exact dvd_mul_of_dvd_left (pow_dvd_pow (2 : ℤ) he) _
  · refine dvd_mul_of_dvd_right ?_ _
    have hq_pos : (0 : ℤ) < (q : ℤ) := by omega
    let u : ℤ := -((t : ℤ) ^ 2 + (t : ℤ))
    have h4u : (4 : ℤ) * u ≡ 1 [ZMOD (q : ℤ)] := by
      rw [Int.modEq_iff_dvd]
      refine ⟨2 * (t : ℤ) + 1, ?_⟩
      have hqZ : (q : ℤ) = 2 * (t : ℤ) + 1 := by exact_mod_cast ht
      rw [hqZ]
      dsimp only [u]
      ring
    let b : ℤ := u * (4 * (r : ℤ) + 1)
    let n : ℕ := (b % (q : ℤ)).toNat + m * q
    have hn_ge : m ≤ n := by
      have hq1 : 1 ≤ q := by omega
      have : m ≤ m * q := Nat.le_mul_of_pos_right m (by omega)
      omega
    have hn_mod : (n : ℤ) ≡ b [ZMOD (q : ℤ)] := by
      have hmod_nn : 0 ≤ b % (q : ℤ) := Int.emod_nonneg b hq_pos.ne'
      have hnZ : (n : ℤ) = b % (q : ℤ) + (m : ℤ) * (q : ℤ) := by
        dsimp only [n]
        push_cast
        rw [Int.toNat_of_nonneg hmod_nn]
      rw [hnZ, Int.modEq_iff_dvd]
      have hdiv : (q : ℤ) ∣ b - b % (q : ℤ) := by
        rw [← Int.modEq_iff_dvd]
        exact Int.mod_modEq b (q : ℤ)
      obtain ⟨k, hk⟩ := hdiv
      refine ⟨k - (m : ℤ), ?_⟩
      linarith
    have hprod_mod :
        (∏ s ∈ Finset.range m, (4 * (r : ℤ) + 1 - 4 * (s : ℤ))) ≡
          (4 : ℤ) ^ m * (∏ s ∈ Finset.range m, ((n : ℤ) - (s : ℤ))) [ZMOD (q : ℤ)] := by
      have hmul : (4 : ℤ) ^ m * (∏ s ∈ Finset.range m, ((n : ℤ) - (s : ℤ))) =
          ∏ s ∈ Finset.range m, (4 * ((n : ℤ) - (s : ℤ))) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
      rw [hmul]
      refine Int.ModEq.prod fun s _ ↦ ?_
      have h1 : (4 : ℤ) * (n : ℤ) ≡ 4 * b [ZMOD (q : ℤ)] := hn_mod.mul_left 4
      have h2 : (4 : ℤ) * b ≡ 4 * (r : ℤ) + 1 [ZMOD (q : ℤ)] := by
        have := h4u.mul_right (4 * (r : ℤ) + 1)
        simpa [b, mul_assoc] using this
      have h3 : (4 : ℤ) * (r : ℤ) + 1 ≡ 4 * (n : ℤ) [ZMOD (q : ℤ)] := (h1.trans h2).symm
      have h4 : (4 : ℤ) * (r : ℤ) + 1 - 4 * (s : ℤ) ≡
          4 * (n : ℤ) - 4 * (s : ℤ) [ZMOD (q : ℤ)] := h3.sub_right (4 * (s : ℤ))
      simpa [mul_sub] using h4
    have hdesc : (∏ s ∈ Finset.range m, ((n : ℤ) - (s : ℤ))) =
        ((n.descFactorial m : ℕ) : ℤ) := by
      have hsub : ∀ k ≤ n, (∏ s ∈ Finset.range k, ((n : ℤ) - (s : ℤ))) =
          ((n.descFactorial k : ℕ) : ℤ) := by
        intro k hk
        induction k with
        | zero => simp
        | succ k ihk =>
          rw [Finset.prod_range_succ, ihk (Nat.le_of_succ_le hk), Nat.descFactorial_succ]
          have hkn : k ≤ n := Nat.le_of_succ_le hk
          rw [Nat.cast_mul, Nat.cast_sub hkn]
          ring
      exact hsub m hn_ge
    have hq_dvd_prod : (q : ℤ) ∣ ∏ s ∈ Finset.range m, ((n : ℤ) - (s : ℤ)) := by
      rw [hdesc]
      have h1 : (q : ℤ) ∣ (m.factorial : ℤ) := by rw [hfacZ]; exact dvd_mul_left _ _
      have h2 : (m.factorial : ℤ) ∣ ((n.descFactorial m : ℕ) : ℤ) := by
        exact_mod_cast Nat.factorial_dvd_descFactorial n m
      exact h1.trans h2
    have hmod0 : (∏ s ∈ Finset.range m, (4 * (r : ℤ) + 1 - 4 * (s : ℤ))) ≡ 0 [ZMOD (q : ℤ)] := by
      refine hprod_mod.trans ?_
      rw [Int.modEq_zero_iff_dvd]
      exact dvd_mul_of_dvd_right hq_dvd_prod _
    exact Int.modEq_zero_iff_dvd.mp hmod0

/-- The rational number `8^r * (r + 1/4) * ... * (r + 1/4 - (m - 1)) / m!` is an integer
whenever `m ≤ r`. -/
theorem exists_int_eight_pow_mul_choose_quarter (r m : ℕ) (hm : m ≤ r) :
    ∃ c : ℤ, (c : ℚ) =
      (8 : ℚ) ^ r * (∏ s ∈ Finset.range m, ((r : ℚ) + 1 / 4 - (s : ℚ))) /
        (Nat.factorial m : ℚ) := by
  obtain ⟨d, hd⟩ := factorial_dvd_two_pow_mul_prod_quarter r m
  refine ⟨(8 : ℤ) ^ (r - m) * d, ?_⟩
  have hprod : (∏ s ∈ Finset.range m, ((r : ℚ) + 1 / 4 - (s : ℚ))) =
      ((∏ s ∈ Finset.range m, (4 * (r : ℤ) + 1 - 4 * (s : ℤ)) : ℤ) : ℚ) / (4 : ℚ) ^ m := by
    rw [eq_div_iff (by positivity : (4 : ℚ) ^ m ≠ 0)]
    have h4 : (4 : ℚ) ^ m = ∏ _s ∈ Finset.range m, (4 : ℚ) := by
      rw [Finset.prod_const, Finset.card_range]
    rw [h4, ← Finset.prod_mul_distrib, Int.cast_prod]
    refine Finset.prod_congr rfl fun s _ ↦ ?_
    push_cast
    ring
  have hfac_ne : (m.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hdQ : (2 : ℚ) ^ m * ((∏ s ∈ Finset.range m, (4 * (r : ℤ) + 1 - 4 * (s : ℤ)) : ℤ) : ℚ) =
      (m.factorial : ℚ) * (d : ℚ) := by
    exact_mod_cast hd
  have h8 : (8 : ℚ) ^ r = (8 : ℚ) ^ (r - m) * (2 : ℚ) ^ m * (4 : ℚ) ^ m := by
    calc (8 : ℚ) ^ r = (8 : ℚ) ^ (r - m + m) := by rw [Nat.sub_add_cancel hm]
      _ = (8 : ℚ) ^ (r - m) * (8 : ℚ) ^ m := pow_add 8 (r - m) m
      _ = (8 : ℚ) ^ (r - m) * ((2 : ℚ) * 4) ^ m := by norm_num
      _ = (8 : ℚ) ^ (r - m) * (2 : ℚ) ^ m * (4 : ℚ) ^ m := by rw [mul_pow, mul_assoc]
  rw [hprod, h8]
  push_cast at hdQ ⊢
  field_simp [hfac_ne]
  linear_combination -hdQ

end Rat

end
