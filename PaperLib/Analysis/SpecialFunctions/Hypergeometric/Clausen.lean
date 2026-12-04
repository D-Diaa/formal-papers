module

public import PaperLib.Analysis.SpecialFunctions.Racah

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.ComplexSummation
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Summation
import Mathlib.RingTheory.PowerSeries.Derivative

/-!
# Clausen's Hypergeometric Product Formula

This module proves Clausen's (1828) product formula expressing the square of the Gauss
hypergeometric function `₂F₁(a, b; a + b + 1/2; z)` as the generalized hypergeometric series
`₃F₂(2a, 2b, a + b; a + b + 1/2, 2a + 2b; z)`:

1. **Algebraic Cauchy-product identity** (`Hypergeometric.clausen_cauchy_coeff_eq`,
   `Hypergeometric.clausen_cauchy_term_eq`): over any field `K` of characteristic zero, proved via
   Clausen's third-order formal power-series differential operator in `PowerSeries K` without any
   convergence hypotheses.
2. **Terminating polynomial Clausen formula** (`Hypergeometric.clausen_terminating_left`,
   `Hypergeometric.clausen_terminating_right`,
   `Hypergeometric.generalized_clausen_terminating_left`,
   `Hypergeometric.generalized_clausen_terminating_right`): valid for all `z : K` whenever `a` or
   `b` is a nonpositive integer `-m`.
3. **Analytic Clausen product formula and real nonnegativity**
   (`Hypergeometric.hasSum_clausen_of_summable_norm`,
   `Hypergeometric.generalized_clausen_of_summable_norm`,
   `Hypergeometric.hasSum_clausen_real_of_abs_le_one`,
   `Hypergeometric.generalized_clausen_real_of_abs_le_one`,
   `Hypergeometric.hasSum_clausen_complex_of_norm_le_one`,
   `Hypergeometric.generalized_clausen_complex_of_norm_le_one`,
   `Hypergeometric.generalized_clausen_real_nonneg`): over `[RCLike 𝕜]` under absolute summability,
   and unconditionally on the closed real interval `|x| ≤ 1` and closed complex unit disk `‖z‖ ≤ 1`
   via the automatic convergence excess `(a + b + 1/2) - a - b = 1/2 > 0`.
4. **Concrete witnesses and sharpness** (`Hypergeometric.clausen_terminating_witness_rat`,
   `Hypergeometric.clausen_real_nonneg_witness`, `Hypergeometric.clausen_cauchy_coeff_sharp_h2_rat`,
   `Hypergeometric.clausen_cauchy_coeff_sharp_hc_rat`).

## Main declarations

* `Hypergeometric.clausen_cauchy_coeff_eq`, `Hypergeometric.clausen_cauchy_term_eq`.
* `Hypergeometric.clausen_terminating_left`, `Hypergeometric.clausen_terminating_right`,
  `Hypergeometric.generalized_clausen_terminating_left`,
  `Hypergeometric.generalized_clausen_terminating_right`.
* `Hypergeometric.hasSum_clausen_of_summable_norm`,
  `Hypergeometric.generalized_clausen_of_summable_norm`,
  `Hypergeometric.hasSum_clausen_real_of_abs_le_one`,
  `Hypergeometric.generalized_clausen_real_of_abs_le_one`,
  `Hypergeometric.hasSum_clausen_complex_of_norm_le_one`,
  `Hypergeometric.generalized_clausen_complex_of_norm_le_one`,
  `Hypergeometric.generalized_clausen_real_nonneg`.
* `Hypergeometric.clausen_terminating_witness_rat`, `Hypergeometric.clausen_real_nonneg_witness`,
  `Hypergeometric.clausen_cauchy_coeff_sharp_h2_rat`,
  `Hypergeometric.clausen_cauchy_coeff_sharp_hc_rat`.
-/

public section

namespace Hypergeometric

open Finset Polynomial PowerSeries
open scoped Nat PowerSeries

/-! ### 1. Formal Power-Series Differential Identity and Algebraic Clausen Recurrence -/
section AlgebraicClausen

private lemma coeff_X_mul_derivative {R : Type*} [CommRing R] (f : R⟦X⟧) (m : ℕ) :
    PowerSeries.coeff m (PowerSeries.X * d⁄dX f) = (m : R) * PowerSeries.coeff m f := by
  cases m with
  | zero => simp
  | succ k =>
    rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative]
    push_cast; ring

private lemma coeff_X_mul_derivative_two {R : Type*} [CommRing R] (f : R⟦X⟧) (m : ℕ) :
    PowerSeries.coeff m (PowerSeries.X * d⁄dX (d⁄dX f)) =
      (m : R) * ((m : R) + 1) * PowerSeries.coeff (m + 1) f := by
  cases m with
  | zero => simp
  | succ k =>
    rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative, PowerSeries.coeff_derivative]
    push_cast; ring

private lemma coeff_X_mul_X_mul_derivative_two {R : Type*} [CommRing R] (f : R⟦X⟧) (m : ℕ) :
    PowerSeries.coeff m (PowerSeries.X * (PowerSeries.X * d⁄dX (d⁄dX f))) =
      (m : R) * ((m : R) - 1) * PowerSeries.coeff m f := by
  cases m with
  | zero => simp
  | succ k =>
    rw [PowerSeries.coeff_succ_X_mul, coeff_X_mul_derivative_two]
    push_cast; ring

private lemma coeff_mul_eq_zero_of_lt {R : Type*} [CommRing R] {f g : R⟦X⟧} {n : ℕ}
    (hg : ∀ k < n, PowerSeries.coeff k g = 0) {m : ℕ} (hm : m < n) :
    PowerSeries.coeff m (f * g) = 0 := by
  rw [PowerSeries.coeff_mul]
  refine sum_eq_zero fun p hp ↦ ?_
  have hp2 : p.2 < n := by
    have hsum := Finset.mem_antidiagonal.mp hp
    omega
  rw [hg p.2 hp2, mul_zero]

private lemma coeff_X_mul_mul_derivative_eq_zero_of_lt {R : Type*} [CommRing R] {f g : R⟦X⟧}
    {n : ℕ} (hg : ∀ k < n, PowerSeries.coeff k g = 0) {m : ℕ} (hm : m < n) :
    PowerSeries.coeff m (PowerSeries.X * (f * d⁄dX g)) = 0 := by
  cases m with
  | zero => simp
  | succ j =>
    rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mul]
    refine sum_eq_zero fun p hp ↦ ?_
    have hp2 : p.2 + 1 < n := by
      have hsum := Finset.mem_antidiagonal.mp hp
      omega
    rw [PowerSeries.coeff_derivative, hg (p.2 + 1) hp2, zero_mul, mul_zero]

private lemma coeff_gauss_operator {R : Type*} [CommRing R] (c s p : R) (f : R⟦X⟧) (m : ℕ) :
    PowerSeries.coeff m
        (PowerSeries.X * (1 - PowerSeries.X) * d⁄dX (d⁄dX f) +
          (PowerSeries.C c - PowerSeries.C (s + 1) * PowerSeries.X) * d⁄dX f -
          PowerSeries.C p * f) =
      ((m : R) + c) * ((m : R) + 1) * PowerSeries.coeff (m + 1) f -
        ((m : R) * ((m : R) - 1) + (s + 1) * (m : R) + p) * PowerSeries.coeff m f := by
  have hsplit : PowerSeries.X * (1 - PowerSeries.X) * d⁄dX (d⁄dX f) +
      (PowerSeries.C c - PowerSeries.C (s + 1) * PowerSeries.X) * d⁄dX f -
      PowerSeries.C p * f =
      PowerSeries.X * d⁄dX (d⁄dX f) - PowerSeries.X * (PowerSeries.X * d⁄dX (d⁄dX f)) +
        PowerSeries.C c * d⁄dX f - PowerSeries.C (s + 1) * (PowerSeries.X * d⁄dX f) -
        PowerSeries.C p * f := by ring
  rw [hsplit, map_sub, map_sub, map_add, map_sub, coeff_X_mul_derivative_two,
    coeff_X_mul_X_mul_derivative_two, PowerSeries.coeff_C_mul, PowerSeries.coeff_derivative,
    PowerSeries.coeff_C_mul, coeff_X_mul_derivative, PowerSeries.coeff_C_mul]
  ring

private lemma clausen_powerSeries_identity {K : Type*} [Field K] [CharZero K] (a b : K)
    (y : K⟦X⟧) :
    let c : K := a + b + (1 / 2 : K)
    let R : K⟦X⟧ := PowerSeries.X * (1 - PowerSeries.X) * d⁄dX (d⁄dX y) +
      (PowerSeries.C c - PowerSeries.C (a + b + 1) * PowerSeries.X) * d⁄dX y -
      PowerSeries.C (a * b) * y
    let w : K⟦X⟧ := y * y
    let U : K⟦X⟧ := PowerSeries.X * (1 - PowerSeries.X) * d⁄dX (d⁄dX w) +
      (PowerSeries.C c - PowerSeries.C (a + b + 1) * PowerSeries.X) * d⁄dX w -
      PowerSeries.C (2 * a * b) * w
    PowerSeries.X * d⁄dX U + PowerSeries.C (2 * (a + b)) * U -
        PowerSeries.C (2 * a * b) * PowerSeries.X * d⁄dX w =
      2 * PowerSeries.X * (3 * d⁄dX y * R + y * d⁄dX R) +
        PowerSeries.C (4 * (a + b)) * y * R := by
  intro c R w U
  have hd2 : d⁄dX (2 : K⟦X⟧) = 0 := by
    rw [← map_ofNat PowerSeries.C 2, PowerSeries.derivative_C]
  have hdw : d⁄dX w = 2 * y * d⁄dX y := by
    simp only [w, Derivation.leibniz, smul_eq_mul]; ring
  have hd2w : d⁄dX (d⁄dX w) = 2 * (d⁄dX y) ^ 2 + 2 * y * d⁄dX (d⁄dX y) := by
    rw [hdw]
    simp only [Derivation.leibniz, smul_eq_mul, hd2]; ring
  have hU_eq : U = 2 * PowerSeries.X * (1 - PowerSeries.X) * (d⁄dX y) ^ 2 + 2 * y * R := by
    have hC2 : PowerSeries.C (2 * a * b) = 2 * PowerSeries.C (a * b) := by
      rw [show (2 * a * b : K) = (2 : K) * (a * b) by ring, map_mul, map_ofNat]
    dsimp only [U, R]
    rw [hd2w, hdw, hC2]
    dsimp only [w]; ring
  have hdU : d⁄dX U =
      2 * (1 - 2 * PowerSeries.X) * (d⁄dX y) ^ 2 +
        4 * d⁄dX y * (PowerSeries.X * (1 - PowerSeries.X) * d⁄dX (d⁄dX y)) +
        2 * d⁄dX y * R + 2 * y * d⁄dX R := by
    rw [hU_eq]
    simp only [map_add, map_sub, Derivation.leibniz, smul_eq_mul, PowerSeries.derivative_X,
      PowerSeries.derivative_one, PowerSeries.derivative_pow, hd2]
    ring
  have hXd2y : PowerSeries.X * (1 - PowerSeries.X) * d⁄dX (d⁄dX y) =
      R - (PowerSeries.C c - PowerSeries.C (a + b + 1) * PowerSeries.X) * d⁄dX y +
        PowerSeries.C (a * b) * y := by
    simp only [R]; ring
  have hC4c : PowerSeries.C (4 * c) = PowerSeries.C (4 * (a + b)) + 2 := by
    have h4c : 4 * c = 4 * (a + b) + 2 := by
      dsimp only [c]
      have h2 : (2 : K) ≠ 0 := by norm_num
      field_simp [h2]; ring
    rw [h4c, map_add, map_ofNat]
  have hC4s1 : PowerSeries.C (4 * (a + b + 1)) = PowerSeries.C (4 * (a + b)) + 4 := by
    have h4s : 4 * (a + b + 1) = 4 * (a + b) + 4 := by ring
    rw [h4s, map_add, map_ofNat]
  have hC4 : (4 : K⟦X⟧) * PowerSeries.C c = PowerSeries.C (4 * (a + b)) + 2 := by
    rw [show (4 : K⟦X⟧) * PowerSeries.C c = PowerSeries.C (4 * c) by rw [map_mul, map_ofNat], hC4c]
  have hC4' : (4 : K⟦X⟧) * PowerSeries.C (a + b + 1) = PowerSeries.C (4 * (a + b)) + 4 := by
    rw [show (4 : K⟦X⟧) * PowerSeries.C (a + b + 1) = PowerSeries.C (4 * (a + b + 1)) by
      rw [map_mul, map_ofNat], hC4s1]
  have hC2s : (2 : K⟦X⟧) * PowerSeries.C (2 * (a + b)) = PowerSeries.C (4 * (a + b)) := by
    rw [← map_ofNat PowerSeries.C 2, ← map_mul]
    congr 1; ring
  have hC2p : (2 : K⟦X⟧) * PowerSeries.C (2 * a * b) = 4 * PowerSeries.C (a * b) := by
    rw [← map_ofNat PowerSeries.C 2, ← map_ofNat PowerSeries.C 4, ← map_mul, ← map_mul]
    congr 1; ring
  rw [hdU, hXd2y, hU_eq, hdw]
  linear_combination
    -PowerSeries.X * (d⁄dX y) ^ 2 * hC4 + PowerSeries.X ^ 2 * (d⁄dX y) ^ 2 * hC4' +
      (PowerSeries.X * (1 - PowerSeries.X) * (d⁄dX y) ^ 2 + y * R) * hC2s -
      PowerSeries.X * y * d⁄dX y * hC2p

private lemma ordinaryHypergeometricCoefficient_recurrence {K : Type*} [Field K] [CharZero K]
    (a b c : K) (m : ℕ) (hcm : c + (m : K) ≠ 0) :
    (c + (m : K)) * (((m : K) + 1) * ordinaryHypergeometricCoefficient a b c (m + 1)) =
      (a + (m : K)) * (b + (m : K)) * ordinaryHypergeometricCoefficient a b c m := by
  simp only [ordinaryHypergeometricCoefficient, ascPochhammer_succ_eval, Nat.factorial_succ,
    Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have hm1 : ((m : K) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
  rw [mul_inv, mul_inv]
  field_simp [hm1, hcm]

private lemma ascPochhammer_eval_ne_zero_of_forall {K : Type*} [Field K] {u : K} {n : ℕ}
    (hu : ∀ k < n, u + (k : K) ≠ 0) : (ascPochhammer K n).eval u ≠ 0 := by
  rw [Ne, ascPochhammer_eval_eq_zero_iff]
  rintro ⟨k, hk, hku⟩
  exact hu k hk (by linear_combination hku)

private lemma generalizedCoeff_eq_one_mul_pow {K : Type*} [Field K] {p q : ℕ}
    (a : Fin p → K) (b : Fin q → K) (z : K) (n : ℕ) :
    generalizedCoeff a b z n = generalizedCoeff a b 1 n * z ^ n := by
  rw [generalizedCoeff_def, generalizedCoeff_def, one_pow, mul_one, mul_div_right_comm]

/-- **Algebraic Clausen Cauchy-product identity**: over any field `K` of characteristic zero,
whenever `a + b + 1/2 + k ≠ 0` and `2*a + 2*b + k ≠ 0` for all `k < n`, the `n`-th Cauchy
convolution coefficient of `₂F₁(a, b; a + b + 1/2; ·)` with itself equals the `n`-th coefficient
of `₃F₂(2a, 2b, a + b; a + b + 1/2, 2a + 2b; 1)`. -/
theorem clausen_cauchy_coeff_eq {K : Type*} [Field K] [CharZero K] (a b : K) (n : ℕ)
    (hc : ∀ k < n, a + b + (1 / 2 : K) + k ≠ 0)
    (h2 : ∀ k < n, 2 * a + 2 * b + k ≠ 0) :
    ∑ k ∈ Finset.range (n + 1),
        ordinaryHypergeometricCoefficient a b (a + b + 1 / 2) k *
          ordinaryHypergeometricCoefficient a b (a + b + 1 / 2) (n - k) =
      generalizedCoeff ![2 * a, 2 * b, a + b] ![a + b + 1 / 2, 2 * a + 2 * b] 1 n := by
  let c : K := a + b + (1 / 2 : K)
  let d : ℕ → K := ordinaryHypergeometricCoefficient a b c
  let y : K⟦X⟧ := PowerSeries.mk d
  let R : K⟦X⟧ := PowerSeries.X * (1 - PowerSeries.X) * d⁄dX (d⁄dX y) +
    (PowerSeries.C c - PowerSeries.C (a + b + 1) * PowerSeries.X) * d⁄dX y -
    PowerSeries.C (a * b) * y
  let w : K⟦X⟧ := y * y
  let U : K⟦X⟧ := PowerSeries.X * (1 - PowerSeries.X) * d⁄dX (d⁄dX w) +
    (PowerSeries.C c - PowerSeries.C (a + b + 1) * PowerSeries.X) * d⁄dX w -
    PowerSeries.C (2 * a * b) * w
  have hR_zero : ∀ m < n, PowerSeries.coeff m R = 0 := by
    intro m hm
    rw [coeff_gauss_operator c (a + b) (a * b) y m]
    simp only [y, PowerSeries.coeff_mk]
    have hrec := ordinaryHypergeometricCoefficient_recurrence a b c m (hc m hm)
    linear_combination hrec
  have hw_rec : ∀ m < n,
      ((m : K) + 1) * (a + b + (1 / 2 : K) + (m : K)) * (2 * a + 2 * b + (m : K)) *
          PowerSeries.coeff (m + 1) w =
        (2 * a + (m : K)) * (2 * b + (m : K)) * (a + b + (m : K)) * PowerSeries.coeff m w := by
    intro m hm
    have hid := congrArg (PowerSeries.coeff m) (clausen_powerSeries_identity a b y)
    change PowerSeries.coeff m
        (PowerSeries.X * d⁄dX U + PowerSeries.C (2 * (a + b)) * U -
          PowerSeries.C (2 * a * b) * PowerSeries.X * d⁄dX w) =
      PowerSeries.coeff m
        (2 * PowerSeries.X * (3 * d⁄dX y * R + y * d⁄dX R) +
          PowerSeries.C (4 * (a + b)) * y * R) at hid
    have hrhs_zero : PowerSeries.coeff m
        (2 * PowerSeries.X * (3 * d⁄dX y * R + y * d⁄dX R) +
          PowerSeries.C (4 * (a + b)) * y * R) = 0 := by
      have hsplit : 2 * PowerSeries.X * (3 * d⁄dX y * R + y * d⁄dX R) +
          PowerSeries.C (4 * (a + b)) * y * R =
          (6 : K⟦X⟧) * (PowerSeries.X * (d⁄dX y * R)) +
            (2 : K⟦X⟧) * (PowerSeries.X * (y * d⁄dX R)) +
            PowerSeries.C (4 * (a + b)) * (y * R) := by ring
      rw [hsplit, map_add, map_add, PowerSeries.coeff_ofNat_mul, PowerSeries.coeff_ofNat_mul,
        PowerSeries.coeff_C_mul, coeff_mul_eq_zero_of_lt hR_zero hm,
        coeff_X_mul_mul_derivative_eq_zero_of_lt hR_zero hm]
      have hterm1 : PowerSeries.coeff m (PowerSeries.X * (d⁄dX y * R)) = 0 := by
        cases m with
        | zero => simp
        | succ j =>
          rw [PowerSeries.coeff_succ_X_mul]
          exact coeff_mul_eq_zero_of_lt hR_zero (Nat.lt_of_succ_lt hm)
      rw [hterm1]; ring
    rw [hrhs_zero] at hid
    have hlhs_split : PowerSeries.X * d⁄dX U + PowerSeries.C (2 * (a + b)) * U -
        PowerSeries.C (2 * a * b) * PowerSeries.X * d⁄dX w =
        PowerSeries.X * d⁄dX U + PowerSeries.C (2 * (a + b)) * U -
          PowerSeries.C (2 * a * b) * (PowerSeries.X * d⁄dX w) := by ring
    rw [hlhs_split, map_sub, map_add, coeff_X_mul_derivative, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_C_mul, coeff_X_mul_derivative,
      coeff_gauss_operator c (a + b) (2 * a * b) w m] at hid
    dsimp only [c] at hid
    linear_combination hid
  have hmain : ∀ m ≤ n, PowerSeries.coeff m w =
      generalizedCoeff ![2 * a, 2 * b, a + b] ![a + b + 1 / 2, 2 * a + 2 * b] 1 m := by
    intro m
    induction m with
    | zero =>
      intro _
      rw [generalizedCoeff_zero]
      simp [w, y, d, ordinaryHypergeometricCoefficient]
    | succ m ih =>
      intro hm
      have hmlt : m < n := Nat.lt_of_succ_le hm
      have hfac : ((m + 1)! : K) ≠ 0 := Nat.cast_ne_zero.mpr (m + 1).factorial_ne_zero
      have hb_ne : ∀ j : Fin 2,
          (ascPochhammer K (m + 1)).eval (![a + b + 1 / 2, 2 * a + 2 * b] j) ≠ 0 := by
        intro j
        fin_cases j
        · exact ascPochhammer_eval_ne_zero_of_forall fun k hk ↦ hc k (lt_of_lt_of_le hk hm)
        · exact ascPochhammer_eval_ne_zero_of_forall fun k hk ↦ h2 k (lt_of_lt_of_le hk hm)
      have hgen := mul_generalizedCoeff_succ
        ![2 * a, 2 * b, a + b] ![a + b + 1 / 2, 2 * a + 2 * b] 1 m hfac hb_ne
      simp only [Fin.prod_univ_three, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, mul_one] at hgen
      have hden_ne : ((m : K) + 1) * (a + b + (1 / 2 : K) + (m : K)) *
          (2 * a + 2 * b + (m : K)) ≠ 0 :=
        mul_ne_zero (mul_ne_zero (by exact_mod_cast Nat.succ_ne_zero m) (hc m hmlt)) (h2 m hmlt)
      apply mul_left_cancel₀ hden_ne
      rw [hw_rec m hmlt, ih (Nat.le_of_succ_le hm)]
      linear_combination -hgen
  have hw_eq := hmain n (le_refl n)
  rw [← hw_eq]
  change ∑ k ∈ range (n + 1), d k * d (n - k) = PowerSeries.coeff n (y * y)
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦
    PowerSeries.coeff i y * PowerSeries.coeff j y)]
  simp only [y, PowerSeries.coeff_mk]

/-- **Weighted algebraic Clausen Cauchy-product identity**: coefficientwise version of Clausen's
product identity with arbitrary argument `z : K`. -/
theorem clausen_cauchy_term_eq {K : Type*} [Field K] [CharZero K] (a b z : K) (n : ℕ)
    (hc : ∀ k < n, a + b + (1 / 2 : K) + k ≠ 0)
    (h2 : ∀ k < n, 2 * a + 2 * b + k ≠ 0) :
    ∑ k ∈ Finset.range (n + 1),
        (ordinaryHypergeometricCoefficient a b (a + b + 1 / 2) k * z ^ k) *
          (ordinaryHypergeometricCoefficient a b (a + b + 1 / 2) (n - k) * z ^ (n - k)) =
      generalizedCoeff ![2 * a, 2 * b, a + b] ![a + b + 1 / 2, 2 * a + 2 * b] z n := by
  have hsum : ∑ k ∈ range (n + 1),
        (ordinaryHypergeometricCoefficient a b (a + b + 1 / 2) k * z ^ k) *
          (ordinaryHypergeometricCoefficient a b (a + b + 1 / 2) (n - k) * z ^ (n - k)) =
      (∑ k ∈ range (n + 1),
        ordinaryHypergeometricCoefficient a b (a + b + 1 / 2) k *
          ordinaryHypergeometricCoefficient a b (a + b + 1 / 2) (n - k)) * z ^ n := by
    rw [sum_mul]
    refine sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
    calc (ordinaryHypergeometricCoefficient a b (a + b + 1 / 2) k * z ^ k) *
            (ordinaryHypergeometricCoefficient a b (a + b + 1 / 2) (n - k) * z ^ (n - k))
        = (ordinaryHypergeometricCoefficient a b (a + b + 1 / 2) k *
            ordinaryHypergeometricCoefficient a b (a + b + 1 / 2) (n - k)) *
            (z ^ k * z ^ (n - k)) := by ring
      _ = _ := by rw [← pow_add, Nat.add_sub_of_le hkn]
  rw [hsum, clausen_cauchy_coeff_eq a b n hc h2, ← generalizedCoeff_eq_one_mul_pow]

end AlgebraicClausen

/-! ### 2. Terminating Polynomial Clausen Formula -/
section TerminatingClausen

private lemma sum_range_cauchy_sq_of_eq_zero_of_lt {R : Type*} [CommSemiring R] {f : ℕ → R}
    {m : ℕ} (hf : ∀ k, m < k → f k = 0) :
    ∑ n ∈ range (2 * m + 1), ∑ k ∈ range (n + 1), f k * f (n - k) =
      (∑ k ∈ range (m + 1), f k) ^ 2 := by
  have hpad : ∀ n ∈ range (2 * m + 1),
      ∑ k ∈ range (n + 1), f k * f (n - k) =
        ∑ k ∈ range (2 * m + 1), if k ≤ n then f k * f (n - k) else 0 := by
    intro n hn
    rw [← sum_filter]
    refine sum_congr ?_ fun _ _ ↦ rfl
    ext k; simp only [mem_filter, mem_range] at hn ⊢; omega
  rw [sum_congr rfl hpad, sum_comm]
  have houter : ∑ k ∈ range (2 * m + 1),
        ∑ n ∈ range (2 * m + 1), (if k ≤ n then f k * f (n - k) else 0) =
      ∑ k ∈ range (m + 1),
        ∑ n ∈ range (2 * m + 1), (if k ≤ n then f k * f (n - k) else 0) := by
    symm
    refine sum_subset (range_mono (by omega)) fun k _ hkm ↦ ?_
    have hk_gt : m < k := by rw [mem_range, not_lt] at hkm; omega
    refine sum_eq_zero fun n _ ↦ ?_
    simp [hf k hk_gt]
  rw [houter]
  have hinner : ∀ k ∈ range (m + 1),
      ∑ n ∈ range (2 * m + 1), (if k ≤ n then f k * f (n - k) else 0) =
        f k * ∑ j ∈ range (m + 1), f j := by
    intro k hk
    have hkm : k ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hk)
    rw [← sum_filter]
    have hfilt : (range (2 * m + 1)).filter (fun n ↦ k ≤ n) = Ico k (2 * m + 1) := by
      ext n; simp only [mem_filter, mem_range, mem_Ico]; omega
    rw [hfilt, sum_Ico_eq_sum_range]
    simp only [Nat.add_sub_cancel_left]
    rw [mul_sum]
    symm
    refine sum_subset (range_mono (by omega)) fun j _ hjm ↦ ?_
    have hj_gt : m < j := by rw [mem_range, not_lt] at hjm; omega
    rw [hf j hj_gt, mul_zero]
  rw [sum_congr rfl hinner, ← sum_mul, sq]

/-- **Terminating polynomial Clausen formula (left parameter `a = -m`)**: over any field `K` of
characteristic zero, if `a = -(m : K)` and the denominator shifts `a + b + 1/2 + k` and
`2*a + 2*b + k` are nonzero for all `k < 2 * m`, then the degree-`2m` terminating `₃F₂` sum equals
the square of the degree-`m` terminating `₂F₁` polynomial for every `z : K`. -/
theorem clausen_terminating_left {K : Type*} [Field K] [CharZero K] (m : ℕ) (a b z : K)
    (ha : a = -(m : K))
    (hc : ∀ k < 2 * m, a + b + (1 / 2 : K) + k ≠ 0)
    (h2 : ∀ k < 2 * m, 2 * a + 2 * b + k ≠ 0) :
    terminatingGeneralized (2 * m) ![2 * a, 2 * b, a + b] ![a + b + 1 / 2, 2 * a + 2 * b] z =
      (∑ k ∈ Finset.range (m + 1),
        ordinaryHypergeometricCoefficient a b (a + b + 1 / 2) k * z ^ k) ^ 2 := by
  rw [terminatingGeneralized_def]
  have hterm : ∀ n ∈ range (2 * m + 1),
      generalizedCoeff ![2 * a, 2 * b, a + b] ![a + b + 1 / 2, 2 * a + 2 * b] z n =
        ∑ k ∈ range (n + 1),
          (ordinaryHypergeometricCoefficient a b (a + b + 1 / 2) k * z ^ k) *
            (ordinaryHypergeometricCoefficient a b (a + b + 1 / 2) (n - k) * z ^ (n - k)) := by
    intro n hn
    have hnm : n ≤ 2 * m := Nat.lt_succ_iff.mp (mem_range.mp hn)
    exact (clausen_cauchy_term_eq a b z n (fun k hk ↦ hc k (lt_of_lt_of_le hk hnm))
      (fun k hk ↦ h2 k (lt_of_lt_of_le hk hnm))).symm
  rw [sum_congr rfl hterm]
  refine sum_range_cauchy_sq_of_eq_zero_of_lt fun k hk ↦ ?_
  have h0 : (ascPochhammer K k).eval a = 0 := ha ▸ ascPochhammer_eval_neg_natCast_of_lt hk
  simp [ordinaryHypergeometricCoefficient, h0]

/-- **Terminating polynomial Clausen formula (right parameter `b = -m`)**: symmetric counterpart of
`Hypergeometric.clausen_terminating_left` when `b = -(m : K)`. -/
theorem clausen_terminating_right {K : Type*} [Field K] [CharZero K] (m : ℕ) (a b z : K)
    (hb : b = -(m : K))
    (hc : ∀ k < 2 * m, a + b + (1 / 2 : K) + k ≠ 0)
    (h2 : ∀ k < 2 * m, 2 * a + 2 * b + k ≠ 0) :
    terminatingGeneralized (2 * m) ![2 * a, 2 * b, a + b] ![a + b + 1 / 2, 2 * a + 2 * b] z =
      (∑ k ∈ Finset.range (m + 1),
        ordinaryHypergeometricCoefficient a b (a + b + 1 / 2) k * z ^ k) ^ 2 := by
  have hperm : (![2 * a, 2 * b, a + b] : Fin 3 → K) =
      ![2 * b, 2 * a, b + a] ∘ Equiv.swap 0 1 := by
    funext i
    fin_cases i
    · rfl
    · rfl
    · exact add_comm a b
  have hlow : (![a + b + (1 / 2 : K), 2 * a + 2 * b] : Fin 2 → K) =
      ![b + a + (1 / 2 : K), 2 * b + 2 * a] := by
    funext j; fin_cases j <;> simp [add_comm]
  rw [hperm, hlow, terminatingGeneralized_comp_perm_upper,
    clausen_terminating_left m b a z hb
      (fun k hk ↦ by simpa [add_comm b a] using hc k hk)
      (fun k hk ↦ by simpa [add_comm (2 * b) (2 * a)] using h2 k hk)]
  congr 1
  refine sum_congr rfl fun k _ ↦ ?_
  simp only [ordinaryHypergeometricCoefficient, add_comm b a]
  ring

/-- Terminating Clausen formula in `Hypergeometric.generalized` / `₂F₁` form over any topological
field `K` of characteristic zero when `a = -(m : K)`. -/
theorem generalized_clausen_terminating_left {K : Type*} [Field K] [CharZero K]
    [TopologicalSpace K] [IsTopologicalRing K] (m : ℕ) (a b z : K) (ha : a = -(m : K))
    (hc : ∀ k < 2 * m, a + b + (1 / 2 : K) + k ≠ 0)
    (h2 : ∀ k < 2 * m, 2 * a + 2 * b + k ≠ 0) :
    generalized ![2 * a, 2 * b, a + b] ![a + b + 1 / 2, 2 * a + 2 * b] z =
      (₂F₁ a b (a + b + 1 / 2) z) ^ 2 := by
  have h2a : (![2 * a, 2 * b, a + b] : Fin 3 → K) 0 = -((2 * m : ℕ) : K) := by
    change 2 * a = -((2 * m : ℕ) : K)
    rw [ha]; push_cast; ring
  rw [← terminatingGeneralized_eq_generalized _ z h2a, clausen_terminating_left m a b z ha hc h2]
  congr 1
  rw [ordinaryHypergeometric_eq_tsum]; dsimp only
  rw [tsum_eq_sum (s := range (m + 1))]
  · refine sum_congr rfl fun k _ ↦ ?_
    simp [ordinaryHypergeometricCoefficient]
  · intro k hk
    have h0 : (ascPochhammer K k).eval a = 0 :=
      ha ▸ ascPochhammer_eval_neg_natCast_of_lt (by rw [mem_range, not_lt] at hk; omega)
    simp [h0]

/-- Terminating Clausen formula in `Hypergeometric.generalized` / `₂F₁` form over any topological
field `K` of characteristic zero when `b = -(m : K)`. -/
theorem generalized_clausen_terminating_right {K : Type*} [Field K] [CharZero K]
    [TopologicalSpace K] [IsTopologicalRing K] (m : ℕ) (a b z : K) (hb : b = -(m : K))
    (hc : ∀ k < 2 * m, a + b + (1 / 2 : K) + k ≠ 0)
    (h2 : ∀ k < 2 * m, 2 * a + 2 * b + k ≠ 0) :
    generalized ![2 * a, 2 * b, a + b] ![a + b + 1 / 2, 2 * a + 2 * b] z =
      (₂F₁ a b (a + b + 1 / 2) z) ^ 2 := by
  have h2b : (![2 * a, 2 * b, a + b] : Fin 3 → K) 1 = -((2 * m : ℕ) : K) := by
    change 2 * b = -((2 * m : ℕ) : K)
    rw [hb]; push_cast; ring
  rw [← terminatingGeneralized_eq_generalized _ z h2b, clausen_terminating_right m a b z hb hc h2]
  congr 1
  rw [ordinaryHypergeometric_eq_tsum]; dsimp only
  rw [tsum_eq_sum (s := range (m + 1))]
  · refine sum_congr rfl fun k _ ↦ ?_
    simp [ordinaryHypergeometricCoefficient]
  · intro k hk
    have h0 : (ascPochhammer K k).eval b = 0 :=
      hb ▸ ascPochhammer_eval_neg_natCast_of_lt (by rw [mem_range, not_lt] at hk; omega)
    simp [h0]

end TerminatingClausen

/-! ### 3. Analytic Clausen Formula over `[RCLike 𝕜]`, `ℝ`, and `ℂ` -/
section AnalyticClausen

/-- **Analytic Clausen product formula (`HasSum` form over `[RCLike 𝕜]`)**: whenever the
denominator shifts `a + b + 1/2 + k` and `2*a + 2*b + k` are nonzero for all `k : ℕ` and the
`₂F₁(a, b; a + b + 1/2; z)` series is absolutely summable, the `₃F₂` series converges to
`(₂F₁(a, b; a + b + 1/2; z)) ^ 2`. -/
theorem hasSum_clausen_of_summable_norm {𝕜 : Type*} [RCLike 𝕜] (a b z : 𝕜)
    (hc : ∀ k : ℕ, a + b + (1 / 2 : 𝕜) + k ≠ 0)
    (h2 : ∀ k : ℕ, 2 * a + 2 * b + k ≠ 0)
    (hs : Summable
      (fun n : ℕ ↦ ‖ordinaryHypergeometricCoefficient a b (a + b + 1 / 2) n * z ^ n‖)) :
    HasSum (generalizedCoeff ![2 * a, 2 * b, a + b] ![a + b + 1 / 2, 2 * a + 2 * b] z)
      ((₂F₁ a b (a + b + 1 / 2) z) ^ 2) := by
  have hcauchy := hasSum_sum_range_mul_of_summable_norm hs hs
  have htsum : (∑' n : ℕ, ordinaryHypergeometricCoefficient a b (a + b + 1 / 2) n * z ^ n) =
      ₂F₁ a b (a + b + 1 / 2) z := by
    rw [ordinaryHypergeometric_eq_tsum]
    refine tsum_congr fun n ↦ ?_
    simp [ordinaryHypergeometricCoefficient]
  rw [htsum, ← sq] at hcauchy
  exact hcauchy.congr_fun fun n ↦
    (clausen_cauchy_term_eq a b z n (fun k _ ↦ hc k) (fun k _ ↦ h2 k)).symm

/-- **Analytic Clausen product formula (`generalized` form over `[RCLike 𝕜]`)**: under absolute
summability of `₂F₁(a, b; a + b + 1/2; z)` and the non-pole hypotheses on `a + b + 1/2` and
`2*a + 2*b`, `₃F₂(2a, 2b, a + b; a + b + 1/2, 2a + 2b; z) = (₂F₁(a, b; a + b + 1/2; z)) ^ 2`. -/
theorem generalized_clausen_of_summable_norm {𝕜 : Type*} [RCLike 𝕜] (a b z : 𝕜)
    (hc : ∀ k : ℕ, a + b + (1 / 2 : 𝕜) + k ≠ 0)
    (h2 : ∀ k : ℕ, 2 * a + 2 * b + k ≠ 0)
    (hs : Summable
      (fun n : ℕ ↦ ‖ordinaryHypergeometricCoefficient a b (a + b + 1 / 2) n * z ^ n‖)) :
    generalized ![2 * a, 2 * b, a + b] ![a + b + 1 / 2, 2 * a + 2 * b] z =
      (₂F₁ a b (a + b + 1 / 2) z) ^ 2 := by
  rw [generalized_def]
  exact (hasSum_clausen_of_summable_norm a b z hc h2 hs).tsum_eq

/-- **Real Clausen product formula on `|x| ≤ 1` (`HasSum` form)**: because the Gauss convergence
excess `(a + b + 1/2) - a - b = 1/2 > 0` is unconditionally positive, Clausen's formula holds on
the entire closed interval `[-1, 1]` whenever `a + b + 1/2` and `2*a + 2*b` avoid `-ℕ`. -/
theorem hasSum_clausen_real_of_abs_le_one (a b x : ℝ)
    (hc : ∀ k : ℕ, a + b + (1 / 2 : ℝ) + k ≠ 0)
    (h2 : ∀ k : ℕ, 2 * a + 2 * b + k ≠ 0) (hx : |x| ≤ 1) :
    HasSum (generalizedCoeff ![2 * a, 2 * b, a + b] ![a + b + 1 / 2, 2 * a + 2 * b] x)
      ((₂F₁ a b (a + b + 1 / 2) x) ^ 2) := by
  have h1 : Summable (fun n : ℕ ↦ |ordinaryHypergeometricCoefficient a b (a + b + 1 / 2) n|) :=
    Real.summable_ordinaryHypergeometricCoefficient hc (by linarith)
  have hs : Summable
      (fun n : ℕ ↦ ‖ordinaryHypergeometricCoefficient a b (a + b + 1 / 2) n * x ^ n‖) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) h1
    rw [Real.norm_eq_abs, abs_mul, abs_pow]
    exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (abs_nonneg x) hx)
  exact hasSum_clausen_of_summable_norm a b x hc h2 hs

/-- **Real Clausen product formula on `|x| ≤ 1`**:
`₃F₂(2a, 2b, a + b; a + b + 1/2, 2a + 2b; x) = (₂F₁(a, b; a + b + 1/2; x)) ^ 2`. -/
theorem generalized_clausen_real_of_abs_le_one (a b x : ℝ)
    (hc : ∀ k : ℕ, a + b + (1 / 2 : ℝ) + k ≠ 0)
    (h2 : ∀ k : ℕ, 2 * a + 2 * b + k ≠ 0) (hx : |x| ≤ 1) :
    generalized ![2 * a, 2 * b, a + b] ![a + b + 1 / 2, 2 * a + 2 * b] x =
      (₂F₁ a b (a + b + 1 / 2) x) ^ 2 := by
  rw [generalized_def]
  exact (hasSum_clausen_real_of_abs_le_one a b x hc h2 hx).tsum_eq

/-- **Complex Clausen product formula on `‖z‖ ≤ 1` (`HasSum` form)**: holds on the entire closed
unit disk `‖z‖ ≤ 1` whenever `a + b + 1/2` and `2*a + 2*b` avoid `-ℕ`. -/
theorem hasSum_clausen_complex_of_norm_le_one (a b z : ℂ)
    (hc : ∀ k : ℕ, a + b + (1 / 2 : ℂ) + k ≠ 0)
    (h2 : ∀ k : ℕ, 2 * a + 2 * b + k ≠ 0) (hz : ‖z‖ ≤ 1) :
    HasSum (generalizedCoeff ![2 * a, 2 * b, a + b] ![a + b + 1 / 2, 2 * a + 2 * b] z)
      ((₂F₁ a b (a + b + 1 / 2) z) ^ 2) := by
  have hexcess : 0 < ((a + b + (1 / 2 : ℂ)) - a - b).re := by
    rw [show a + b + (1 / 2 : ℂ) - a - b = (1 / 2 : ℂ) by ring]
    norm_num
  have h1 : Summable (fun n : ℕ ↦ ‖ordinaryHypergeometricCoefficient a b (a + b + 1 / 2) n‖) :=
    Complex.summable_norm_ordinaryHypergeometricCoefficient hc hexcess
  have hs : Summable
      (fun n : ℕ ↦ ‖ordinaryHypergeometricCoefficient a b (a + b + 1 / 2) n * z ^ n‖) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) h1
    rw [norm_mul, norm_pow]
    exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg z) hz)
  exact hasSum_clausen_of_summable_norm a b z hc h2 hs

/-- **Complex Clausen product formula on `‖z‖ ≤ 1`**:
`₃F₂(2a, 2b, a + b; a + b + 1/2, 2a + 2b; z) = (₂F₁(a, b; a + b + 1/2; z)) ^ 2`. -/
theorem generalized_clausen_complex_of_norm_le_one (a b z : ℂ)
    (hc : ∀ k : ℕ, a + b + (1 / 2 : ℂ) + k ≠ 0)
    (h2 : ∀ k : ℕ, 2 * a + 2 * b + k ≠ 0) (hz : ‖z‖ ≤ 1) :
    generalized ![2 * a, 2 * b, a + b] ![a + b + 1 / 2, 2 * a + 2 * b] z =
      (₂F₁ a b (a + b + 1 / 2) z) ^ 2 := by
  rw [generalized_def]
  exact (hasSum_clausen_complex_of_norm_le_one a b z hc h2 hz).tsum_eq

/-- **Clausen real nonnegativity**: for all `a, b, x : ℝ` with `|x| ≤ 1` and `a + b + 1/2`,
`2*a + 2*b` avoiding `-ℕ`, the real series `₃F₂(2a, 2b, a + b; a + b + 1/2, 2a + 2b; x)` is
nonnegative. -/
theorem generalized_clausen_real_nonneg (a b x : ℝ)
    (hc : ∀ k : ℕ, a + b + (1 / 2 : ℝ) + k ≠ 0)
    (h2 : ∀ k : ℕ, 2 * a + 2 * b + k ≠ 0) (hx : |x| ≤ 1) :
    0 ≤ generalized ![2 * a, 2 * b, a + b] ![a + b + 1 / 2, 2 * a + 2 * b] x := by
  rw [generalized_clausen_real_of_abs_le_one a b x hc h2 hx]
  exact sq_nonneg _

end AnalyticClausen

/-! ### 4. Concrete Positive and Sharpness Witnesses -/
section Witnesses

/-- Concrete rational polynomial witness at `(a, b, z) = (-1, 2, 1/2)` (`m = 1`): both sides of
`Hypergeometric.clausen_terminating_left` evaluate explicitly to `1 / 9`. -/
theorem clausen_terminating_witness_rat :
    terminatingGeneralized 2 ![-(2 : ℚ), 4, 1] ![(3 / 2 : ℚ), 2] (1 / 2) = 1 / 9 ∧
      (∑ k ∈ Finset.range 2,
        ordinaryHypergeometricCoefficient (-(1 : ℚ)) 2 (3 / 2) k * (1 / 2 : ℚ) ^ k) ^ 2 =
        1 / 9 := by
  have hrhs : (∑ k ∈ Finset.range 2,
      ordinaryHypergeometricCoefficient (-(1 : ℚ)) 2 (3 / 2) k * (1 / 2 : ℚ) ^ k) ^ 2 =
      1 / 9 := by
    rw [sum_range_succ, sum_range_one]
    simp only [ordinaryHypergeometricCoefficient, ascPochhammer_zero, ascPochhammer_one, eval_one,
      eval_X, Nat.factorial_zero, Nat.factorial_one, Nat.cast_one]
    norm_num
  refine ⟨?_, hrhs⟩
  have hcl := clausen_terminating_left (K := ℚ) 1 (-1) 2 (1 / 2) (by norm_num)
    (fun k _ ↦ by positivity) (fun k _ ↦ by positivity)
  have hu : (![2 * (-(1 : ℚ)), 2 * 2, -(1 : ℚ) + 2] : Fin 3 → ℚ) = ![-(2 : ℚ), 4, 1] := by
    funext i; fin_cases i <;> norm_num
  have hl : (![-(1 : ℚ) + 2 + 1 / 2, 2 * (-(1 : ℚ)) + 2 * 2] : Fin 2 → ℚ) =
      ![(3 / 2 : ℚ), 2] := by
    funext j; fin_cases j <;> norm_num
  have hc : (-(1 : ℚ) + 2 + 1 / 2) = 3 / 2 := by norm_num
  rw [hu, hl, hc, hrhs] at hcl
  exact hcl

/-- Concrete analytic real nonnegativity witness at `(a, b, x) = (1/2, 1/2, 1/2)`:
`0 ≤ ₃F₂(1, 1, 1; 3/2, 2; 1/2)`. -/
theorem clausen_real_nonneg_witness :
    0 ≤ generalized ![(1 : ℝ), 1, 1] ![(3 / 2 : ℝ), 2] (1 / 2) := by
  have h := generalized_clausen_real_nonneg (1 / 2) (1 / 2) (1 / 2)
    (fun k ↦ by positivity) (fun k ↦ by positivity) (by norm_num)
  have hu : (![2 * (1 / 2 : ℝ), 2 * (1 / 2), 1 / 2 + 1 / 2] : Fin 3 → ℝ) = ![(1 : ℝ), 1, 1] := by
    funext i; fin_cases i <;> norm_num
  have hl : (![(1 / 2 : ℝ) + 1 / 2 + 1 / 2, 2 * (1 / 2) + 2 * (1 / 2)] : Fin 2 → ℝ) =
      ![(3 / 2 : ℝ), 2] := by
    funext j; fin_cases j <;> norm_num
  rwa [hu, hl] at h

/-- Sharpness witness for `h2` (`2 * a + 2 * b + k ≠ 0`) in
`Hypergeometric.clausen_cauchy_coeff_eq`: at `(a, b, n) = (1/2, -1/2, 1)` over `ℚ`, the hypothesis
`a + b + 1/2 + k ≠ 0` holds for all `k : ℕ` while `2 * a + 2 * b = 0`, and the Cauchy product
equals `-1` whereas the `₃F₂` term evaluates (under `0 / 0 = 0`) to `0`. -/
theorem clausen_cauchy_coeff_sharp_h2_rat :
    (∀ k : ℕ, (1 / 2 : ℚ) + (-(1 / 2)) + 1 / 2 + k ≠ 0) ∧
      2 * (1 / 2 : ℚ) + 2 * (-(1 / 2)) + (0 : ℕ) = 0 ∧
      ∑ k ∈ Finset.range 2,
          ordinaryHypergeometricCoefficient (1 / 2 : ℚ) (-(1 / 2))
            ((1 / 2) + (-(1 / 2)) + 1 / 2) k *
          ordinaryHypergeometricCoefficient (1 / 2 : ℚ) (-(1 / 2))
            ((1 / 2) + (-(1 / 2)) + 1 / 2) (1 - k) ≠
        generalizedCoeff ![2 * (1 / 2 : ℚ), 2 * (-(1 / 2)), (1 / 2) + (-(1 / 2))]
          ![(1 / 2) + (-(1 / 2)) + 1 / 2, 2 * (1 / 2) + 2 * (-(1 / 2))] 1 1 := by
  refine ⟨fun k ↦ by
      rw [show (1 / 2 : ℚ) + -(1 / 2) + 1 / 2 = 1 / 2 by norm_num]; positivity,
    by norm_num, ?_⟩
  rw [sum_range_succ, sum_range_one, generalizedCoeff_def, Fin.prod_univ_three, Fin.prod_univ_two]
  simp only [ordinaryHypergeometricCoefficient, ascPochhammer_zero, ascPochhammer_one, eval_one,
    eval_X, Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, one_pow]
  norm_num

/-- Sharpness witness for `hc` (`a + b + 1/2 + k ≠ 0`) in
`Hypergeometric.clausen_cauchy_coeff_eq`: at `(a, b, n) = (-3/4, -3/4, 2)` over `ℚ`, the hypothesis
`2 * a + 2 * b + k ≠ 0` holds for all `k < 2` while `a + b + 1/2 + 1 = 0`, and the Cauchy product
equals `81 / 256` whereas the `₃F₂` term evaluates to `0`. -/
theorem clausen_cauchy_coeff_sharp_hc_rat :
    (∀ k : ℕ, k < 2 → 2 * (-(3 / 4 : ℚ)) + 2 * (-(3 / 4)) + k ≠ 0) ∧
      (-(3 / 4 : ℚ)) + (-(3 / 4)) + 1 / 2 + (1 : ℕ) = 0 ∧
      ∑ k ∈ Finset.range 3,
          ordinaryHypergeometricCoefficient (-(3 / 4 : ℚ)) (-(3 / 4))
            ((-(3 / 4)) + (-(3 / 4)) + 1 / 2) k *
          ordinaryHypergeometricCoefficient (-(3 / 4 : ℚ)) (-(3 / 4))
            ((-(3 / 4)) + (-(3 / 4)) + 1 / 2) (2 - k) ≠
        generalizedCoeff ![2 * (-(3 / 4 : ℚ)), 2 * (-(3 / 4)), (-(3 / 4)) + (-(3 / 4))]
          ![(-(3 / 4)) + (-(3 / 4)) + 1 / 2, 2 * (-(3 / 4)) + 2 * (-(3 / 4))] 1 2 := by
  refine ⟨fun k hk ↦ ?_, by norm_num, ?_⟩
  · interval_cases k <;> norm_num
  · rw [sum_range_succ, sum_range_succ, sum_range_one, generalizedCoeff_def, Fin.prod_univ_three,
      Fin.prod_univ_two]
    simp only [ordinaryHypergeometricCoefficient, ascPochhammer_succ_eval, ascPochhammer_zero,
      ascPochhammer_one, eval_one, eval_X, Nat.factorial_zero, Nat.factorial_one,
      Nat.factorial_two, Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, one_pow]
    norm_num

end Witnesses

end Hypergeometric
