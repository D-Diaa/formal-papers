module

public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.ParabolicCylinder
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import PaperLib.Analysis.SpecialFunctions.MultipleFresnel.WeberAsymptotics
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Order-Entireness and Gaussian Integral Representation of Parabolic Cylinder Functions

This module extends `Complex.parabolicCylinderD` (`D_ν(z)`) from
`PaperLib.Analysis.SpecialFunctions.Hypergeometric.ParabolicCylinder` with entire
holomorphicity in the complex order `ν` and the Gaussian Laplace–Fourier integral representation
on the open right half-plane `Re(λ) > 0`.

## Main declarations

* `Complex.differentiable_parabolicCylinderD_left`: for every fixed `z : ℂ`, the map
  `ν ↦ D_ν(z)` is entire on `ℂ`.
* `Complex.integrable_add_mul_I_cpow_mul_gaussian`: for every `ν : ℂ` and `lam : ℂ` with
  `0 < lam.re`, `t ↦ (lam + t * I) ^ ν * exp (-t^2 / 2)` is Lebesgue integrable on `ℝ`.
* `Complex.integral_cpow_mul_gaussian_eq_parabolicCylinderD`: for every `ν : ℂ` and `lam : ℂ` with
  `0 < lam.re`,
  `∫ t : ℝ, (lam + t * I) ^ ν * exp (-t^2 / 2) = √(2π) * exp (lam^2 / 4) * D_ν(lam)`.
-/

public section

open Filter MeasureTheory Set
open scoped Nat Topology

namespace Complex

private lemma parabolicCylinderD_eq_kummer (ν z : ℂ) :
    parabolicCylinderD ν z =
      (2 : ℂ) ^ (ν / 2) * Complex.exp (-z ^ 2 / 4) *
        ((Real.sqrt Real.pi : ℂ) / Complex.Gamma ((1 - ν) / 2) *
            Complex.kummerM (-ν / 2) (1 / 2) (z ^ 2 / 2) -
          (Real.sqrt (2 * Real.pi) : ℂ) * z / Complex.Gamma (-ν / 2) *
            Complex.kummerM ((1 - ν) / 2) (3 / 2) (z ^ 2 / 2)) := by
  rw [parabolicCylinderD_apply, parabolicCylinderEven_apply, parabolicCylinderOdd_apply, neg_div]
  ring_nf

private lemma ofReal_sqrt_two : (Real.sqrt 2 : ℂ) = (2 : ℂ) ^ (1 / 2 : ℂ) := by
  rw [Real.sqrt_eq_rpow]
  simpa using Complex.ofReal_cpow (by norm_num : (0 : ℝ) ≤ 2) (1 / 2)

private lemma half_add_nat_ne_zero (n : ℕ) : (1 / 2 : ℂ) + n ≠ 0 := by
  intro h
  have hre := congr_arg Complex.re h
  simp only [add_re, div_ofNat_re, one_re, natCast_re, zero_re] at hre
  linarith [Nat.cast_nonneg (α := ℝ) n]

private lemma three_halves_add_nat_ne_zero (n : ℕ) : (3 / 2 : ℂ) + n ≠ 0 := by
  intro h
  have hre := congr_arg Complex.re h
  simp only [add_re, natCast_re, zero_re] at hre
  have h32 : (3 / 2 : ℂ).re = 3 / 2 := by norm_num
  rw [h32] at hre
  linarith [Nat.cast_nonneg (α := ℝ) n]

private lemma ascPochhammer_half_mul_factorial (n : ℕ) :
    (ascPochhammer ℂ n).eval (1 / 2) * (n ! : ℂ) = ((2 * n)! : ℂ) / 4 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammer_succ_eval, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
    have hlhs : (ascPochhammer ℂ n).eval (1 / 2) * (1 / 2 + ↑n) * ((↑n + 1) * (n ! : ℂ)) =
        ((ascPochhammer ℂ n).eval (1 / 2) * (n ! : ℂ)) * ((1 / 2 + ↑n) * (↑n + 1)) := by ring
    rw [hlhs, ih, show 2 * (n + 1) = (2 * n + 1) + 1 by omega, Nat.factorial_succ (2 * n + 1),
      Nat.factorial_succ (2 * n), pow_succ]
    push_cast
    ring

private lemma ascPochhammer_three_halves_mul_factorial (n : ℕ) :
    (ascPochhammer ℂ n).eval (3 / 2) * (n ! : ℂ) = ((2 * n + 1)! : ℂ) / 4 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammer_succ_eval, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
    have hlhs : (ascPochhammer ℂ n).eval (3 / 2) * (3 / 2 + ↑n) * ((↑n + 1) * (n ! : ℂ)) =
        ((ascPochhammer ℂ n).eval (3 / 2) * (n ! : ℂ)) * ((3 / 2 + ↑n) * (↑n + 1)) := by ring
    rw [hlhs, ih, show 2 * (n + 1) + 1 = (2 * n + 2) + 1 by omega, Nat.factorial_succ (2 * n + 2),
      Nat.factorial_succ (2 * n + 1), pow_succ]
    push_cast
    ring

private lemma ascPochhammer_eval_nonneg_real (n : ℕ) {M : ℝ} (hM : 0 ≤ M) :
    0 ≤ (ascPochhammer ℝ n).eval M := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammer_succ_eval]
    exact mul_nonneg ih (add_nonneg hM (Nat.cast_nonneg n))

private lemma norm_ascPochhammer_eval_le (n : ℕ) {M : ℝ} (hM : 0 ≤ M) {a : ℂ} (ha : ‖a‖ ≤ M) :
    ‖(ascPochhammer ℂ n).eval a‖ ≤ (ascPochhammer ℝ n).eval M := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, norm_mul]
    have h1 : ‖a + n‖ ≤ M + n := by
      calc
        ‖a + n‖ ≤ ‖a‖ + ‖(n : ℂ)‖ := norm_add_le _ _
        _ = ‖a‖ + n := by simp
        _ ≤ M + n := add_le_add ha le_rfl
    exact mul_le_mul ih h1 (norm_nonneg _) (ascPochhammer_eval_nonneg_real n hM)

private lemma norm_ascPochhammer_deriv_eval_le (n : ℕ) {M : ℝ} (hM : 1 ≤ M) {a : ℂ}
    (ha : ‖a‖ ≤ M) :
    ‖(Polynomial.derivative (ascPochhammer ℂ n)).eval a‖ ≤ n * (ascPochhammer ℝ n).eval M := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hderiv : Polynomial.derivative (ascPochhammer ℂ (n + 1)) =
        Polynomial.derivative (ascPochhammer ℂ n) * (Polynomial.X + (n : Polynomial ℂ)) +
          ascPochhammer ℂ n := by
      simp [ascPochhammer_succ_right]
    rw [hderiv, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_natCast]
    have h1 : ‖a + n‖ ≤ M + n := by
      calc
        ‖a + n‖ ≤ ‖a‖ + ‖(n : ℂ)‖ := norm_add_le _ _
        _ = ‖a‖ + n := by simp
        _ ≤ M + n := add_le_add ha le_rfl
    have hMn : 1 ≤ M + n := le_add_of_le_of_nonneg hM (Nat.cast_nonneg n)
    have hnn : 0 ≤ (ascPochhammer ℝ n).eval M := ascPochhammer_eval_nonneg_real n (by linarith)
    have h2 : ‖(ascPochhammer ℂ n).eval a‖ ≤ (ascPochhammer ℝ n).eval M :=
      norm_ascPochhammer_eval_le n (by linarith) ha
    have h3 : (ascPochhammer ℝ n).eval M ≤ (ascPochhammer ℝ (n + 1)).eval M := by
      rw [ascPochhammer_succ_eval]
      exact le_mul_of_one_le_right hnn hMn
    calc
      ‖(Polynomial.derivative (ascPochhammer ℂ n)).eval a * (a + ↑n) +
          (ascPochhammer ℂ n).eval a‖
          ≤ ‖(Polynomial.derivative (ascPochhammer ℂ n)).eval a‖ * ‖a + ↑n‖ +
              ‖(ascPochhammer ℂ n).eval a‖ := (norm_add_le _ _).trans (by rw [norm_mul])
      _ ≤ (n * (ascPochhammer ℝ n).eval M) * (M + n) + (ascPochhammer ℝ n).eval M :=
          add_le_add (mul_le_mul ih h1 (norm_nonneg _) (by positivity)) h2
      _ = n * (ascPochhammer ℝ (n + 1)).eval M + (ascPochhammer ℝ n).eval M := by
          rw [ascPochhammer_succ_eval]; ring
      _ ≤ n * (ascPochhammer ℝ (n + 1)).eval M + (ascPochhammer ℝ (n + 1)).eval M :=
          add_le_add le_rfl h3
      _ = ((n + 1 : ℕ) : ℝ) * (ascPochhammer ℝ (n + 1)).eval M := by push_cast; ring

private lemma ascPochhammer_eval_nat_le_factorial (K n : ℕ) :
    (ascPochhammer ℝ n).eval (K : ℝ) ≤ ((K + n)! : ℝ) := by
  induction n with
  | zero =>
    simp only [ascPochhammer_zero, Polynomial.eval_one, add_zero]
    exact_mod_cast Nat.factorial_pos K
  | succ n ih =>
    rw [ascPochhammer_succ_eval, show K + (n + 1) = (K + n) + 1 by omega, Nat.factorial_succ,
      Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    have h1 : (K : ℝ) + n ≤ ((K + n : ℕ) : ℝ) + 1 := by push_cast; linarith
    have hnn : 0 ≤ (ascPochhammer ℝ n).eval (K : ℝ) :=
      ascPochhammer_eval_nonneg_real n (Nat.cast_nonneg K)
    have hmul : (ascPochhammer ℝ n).eval (K : ℝ) * ((K : ℝ) + n) ≤
        ((K + n)! : ℝ) * (((K + n : ℕ) : ℝ) + 1) :=
      mul_le_mul ih h1 (by positivity) (by positivity)
    linarith

private lemma ascPochhammer_mono_real (n : ℕ) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    (ascPochhammer ℝ n).eval x ≤ (ascPochhammer ℝ n).eval y := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval]
    exact mul_le_mul ih (add_le_add hxy le_rfl) (by positivity)
      (ascPochhammer_eval_nonneg_real n (hx.trans hxy))

private lemma differentiable_kummerM_left_of_half_or_three_halves
    {b : ℂ} (hb : ∀ n : ℕ, b + n ≠ 0)
    (hb_bound : ∀ n : ℕ, ((n ! : ℝ) ^ 2 / 4 ^ n) ≤ ‖(ascPochhammer ℂ n).eval b * (n ! : ℂ)‖)
    (w : ℂ) : Differentiable ℂ (fun a ↦ Complex.kummerM a b w) := by
  intro a₀
  let M : ℝ := ‖a₀‖ + 1
  let K : ℕ := Nat.ceil M
  have hM1 : 1 ≤ M := le_add_of_nonneg_left (norm_nonneg a₀)
  have hMK : M ≤ K := Nat.le_ceil M
  let u : ℕ → ℝ := fun n ↦ (2 ^ K * (K ! : ℝ)) * ((16 * ‖w‖) ^ n / (n ! : ℝ))
  have hu : Summable u := (Real.summable_pow_div_factorial (16 * ‖w‖)).mul_left _
  let g : ℕ → ℂ → ℂ := fun n a ↦
    (ascPochhammer ℂ n).eval a / ((ascPochhammer ℂ n).eval b * (n ! : ℂ)) * w ^ n
  let g' : ℕ → ℂ → ℂ := fun n a ↦
    (Polynomial.derivative (ascPochhammer ℂ n)).eval a /
      ((ascPochhammer ℂ n).eval b * (n ! : ℂ)) * w ^ n
  have hg : ∀ n a, a ∈ Metric.ball a₀ 1 → HasDerivAt (g n) (g' n a) a := fun n a _ ↦ by
    have hpoly : HasDerivAt (fun x : ℂ ↦ (ascPochhammer ℂ n).eval x)
        ((Polynomial.derivative (ascPochhammer ℂ n)).eval a) a :=
      (ascPochhammer ℂ n).hasDerivAt a
    exact (hpoly.div_const _).mul_const _
  have hg' : ∀ n a, a ∈ Metric.ball a₀ 1 → ‖g' n a‖ ≤ u n := fun n a ha ↦ by
    have haM : ‖a‖ ≤ M := by
      have hd : ‖a - a₀‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using ha
      have htri : ‖a‖ ≤ ‖a - a₀‖ + ‖a₀‖ := by
        simpa [sub_add_cancel] using norm_add_le (a - a₀) a₀
      dsimp only [M]
      linarith
    have hderiv_le : ‖(Polynomial.derivative (ascPochhammer ℂ n)).eval a‖ ≤
        n * (ascPochhammer ℝ n).eval M := norm_ascPochhammer_deriv_eval_le n hM1 haM
    have hpoch_le : (ascPochhammer ℝ n).eval M ≤ ((K + n)! : ℝ) :=
      (ascPochhammer_mono_real n (by linarith) hMK).trans (ascPochhammer_eval_nat_le_factorial K n)
    have hchoose : ((K + n)! : ℝ) ≤ 2 ^ (K + n) * (K ! : ℝ) * (n ! : ℝ) := by
      have hnat : (K + n)! = (K + n).choose K * K ! * n ! := by
        simpa [Nat.add_sub_cancel_left] using
          (Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right K n)).symm
      have hc : (K + n).choose K ≤ 2 ^ (K + n) := Nat.choose_le_two_pow (K + n) K
      have hnat' : (K + n)! ≤ 2 ^ (K + n) * K ! * n ! := by
        rw [hnat]
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hc)
      exact_mod_cast hnat'
    have hn_le : (n : ℝ) ≤ 2 ^ n := by exact_mod_cast (Nat.lt_two_pow_self (n := n)).le
    have hden_pos : 0 < ((n ! : ℝ) ^ 2 / 4 ^ n) := by positivity
    have hden_le : ((n ! : ℝ) ^ 2 / 4 ^ n) ≤ ‖(ascPochhammer ℂ n).eval b * (n ! : ℂ)‖ := hb_bound n
    have hpow16 : (2 : ℝ) ^ (n * 2) * 4 ^ n = 16 ^ n := by
      rw [mul_comm n 2, pow_mul, ← mul_pow]; norm_num
    dsimp only [g', u]
    rw [norm_mul, norm_div, norm_pow]
    calc
      ‖(Polynomial.derivative (ascPochhammer ℂ n)).eval a‖ /
          ‖(ascPochhammer ℂ n).eval b * (n ! : ℂ)‖ * ‖w‖ ^ n
          ≤ (n * (2 ^ (K + n) * (K ! : ℝ) * (n ! : ℝ))) / ((n ! : ℝ) ^ 2 / 4 ^ n) * ‖w‖ ^ n := by
            gcongr
            exact hderiv_le.trans (mul_le_mul_of_nonneg_left (hpoch_le.trans hchoose)
              (Nat.cast_nonneg n))
      _ ≤ (2 ^ n * (2 ^ (K + n) * (K ! : ℝ) * (n ! : ℝ))) / ((n ! : ℝ) ^ 2 / 4 ^ n) * ‖w‖ ^ n := by
            gcongr
      _ = (2 ^ K * (K ! : ℝ)) * ((16 * ‖w‖) ^ n / (n ! : ℝ)) := by
            have hn_ne : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
            rw [pow_add, mul_pow]
            field_simp [hn_ne]
            rw [← hpow16]
            ring
  have hg0 : Summable fun n ↦ g n a₀ := (Complex.hasSum_kummerM a₀ hb w).summable
  have hderiv := hasDerivAt_tsum_of_isPreconnected hu Metric.isOpen_ball
    (convex_ball a₀ 1).isPreconnected hg hg' (Metric.mem_ball_self zero_lt_one) hg0
    (Metric.mem_ball_self zero_lt_one)
  have heq : (fun a ↦ ∑' n, g n a) = fun a ↦ Complex.kummerM a b w := by
    ext a
    exact (Complex.kummerM_def a b w).symm
  rw [heq] at hderiv
  exact hderiv.differentiableAt

/-- For every fixed argument `z : ℂ`, the parabolic cylinder function `ν ↦ D_ν(z)` is entire. -/
theorem differentiable_parabolicCylinderD_left (z : ℂ) :
    Differentiable ℂ (fun ν ↦ parabolicCylinderD ν z) := by
  have h12_bound : ∀ n : ℕ, ((n ! : ℝ) ^ 2 / 4 ^ n) ≤
      ‖(ascPochhammer ℂ n).eval (1 / 2) * (n ! : ℂ)‖ := fun n ↦ by
    rw [ascPochhammer_half_mul_factorial n, norm_div, norm_natCast, norm_pow,
      show ‖(4 : ℂ)‖ = 4 by norm_num]
    have hnat : n ! * n ! ≤ (2 * n)! := by
      have h := (Nat.choose_mul_factorial_mul_factorial (by omega : n ≤ 2 * n)).symm
      rw [show 2 * n - n = n by omega] at h
      have hc : 1 ≤ (2 * n).choose n := Nat.choose_pos (by omega)
      calc
        n ! * n ! ≤ (2 * n).choose n * n ! * n ! := by nlinarith
        _ = (2 * n)! := h.symm
    have hreal : (n ! : ℝ) ^ 2 ≤ ((2 * n)! : ℝ) := by
      have h' : ((n ! * n ! : ℕ) : ℝ) ≤ ((2 * n)! : ℝ) := Nat.cast_le.mpr hnat
      push_cast at h'
      linarith
    exact div_le_div_of_nonneg_right hreal (by positivity)
  have h32_bound : ∀ n : ℕ, ((n ! : ℝ) ^ 2 / 4 ^ n) ≤
      ‖(ascPochhammer ℂ n).eval (3 / 2) * (n ! : ℂ)‖ := fun n ↦ by
    rw [ascPochhammer_three_halves_mul_factorial n, norm_div, norm_natCast, norm_pow,
      show ‖(4 : ℂ)‖ = 4 by norm_num]
    have hnat : n ! * n ! ≤ (2 * n + 1)! := by
      have h := (Nat.choose_mul_factorial_mul_factorial (by omega : n ≤ 2 * n)).symm
      rw [show 2 * n - n = n by omega] at h
      have hc : 1 ≤ (2 * n).choose n := Nat.choose_pos (by omega)
      have hle : (2 * n)! ≤ (2 * n + 1)! := Nat.factorial_le (by omega)
      calc
        n ! * n ! ≤ (2 * n).choose n * n ! * n ! := by nlinarith
        _ = (2 * n)! := h.symm
        _ ≤ (2 * n + 1)! := hle
    have hreal : (n ! : ℝ) ^ 2 ≤ ((2 * n + 1)! : ℝ) := by
      have h' : ((n ! * n ! : ℕ) : ℝ) ≤ ((2 * n + 1)! : ℝ) := Nat.cast_le.mpr hnat
      push_cast at h'
      linarith
    exact div_le_div_of_nonneg_right hreal (by positivity)
  have hk1 : Differentiable ℂ (fun ν ↦ Complex.kummerM (-ν / 2) (1 / 2) (z ^ 2 / 2)) :=
    (differentiable_kummerM_left_of_half_or_three_halves half_add_nat_ne_zero h12_bound
      (z ^ 2 / 2)).comp (differentiable_id.neg.div_const 2)
  have hk2 : Differentiable ℂ (fun ν ↦ Complex.kummerM ((1 - ν) / 2) (3 / 2) (z ^ 2 / 2)) :=
    (differentiable_kummerM_left_of_half_or_three_halves three_halves_add_nat_ne_zero h32_bound
      (z ^ 2 / 2)).comp ((differentiable_const 1 |>.sub differentiable_id).div_const 2)
  have h2pow : Differentiable ℂ (fun ν : ℂ ↦ (2 : ℂ) ^ (ν / 2)) :=
    (differentiable_id.div_const 2).const_cpow (Or.inl (by norm_num))
  have hG1 : Differentiable ℂ (fun ν : ℂ ↦ (Complex.Gamma ((1 - ν) / 2))⁻¹) :=
    Complex.differentiable_one_div_Gamma.comp
      ((differentiable_const 1 |>.sub differentiable_id).div_const 2)
  have hG2 : Differentiable ℂ (fun ν : ℂ ↦ (Complex.Gamma (-ν / 2))⁻¹) :=
    Complex.differentiable_one_div_Gamma.comp (differentiable_id.neg.div_const 2)
  have heq : (fun ν ↦ parabolicCylinderD ν z) = fun ν ↦
      (2 : ℂ) ^ (ν / 2) * Complex.exp (-z ^ 2 / 4) *
        ((Real.sqrt Real.pi : ℂ) * (Complex.Gamma ((1 - ν) / 2))⁻¹ *
            Complex.kummerM (-ν / 2) (1 / 2) (z ^ 2 / 2) -
          (Real.sqrt (2 * Real.pi) : ℂ) * z * (Complex.Gamma (-ν / 2))⁻¹ *
            Complex.kummerM ((1 - ν) / 2) (3 / 2) (z ^ 2 / 2)) := by
    ext ν
    rw [parabolicCylinderD_eq_kummer]
    simp only [div_eq_mul_inv]
  rw [heq]
  exact ((h2pow.mul_const _).fun_mul
    (((hG1.const_mul _).fun_mul hk1).fun_sub ((hG2.const_mul _).fun_mul hk2)))

private lemma add_mul_I_mem_slitPlane {lam : ℂ} (hlam : 0 < lam.re) (t : ℝ) :
    lam + (t : ℂ) * Complex.I ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  left
  simpa using hlam

private lemma norm_add_mul_I_cpow_le {lam : ℂ} (hlam : 0 < lam.re) {M : ℝ} (hM : 0 ≤ M)
    {ν : ℂ} (hν_re : |ν.re| ≤ M) (hν_im : |ν.im| ≤ M) (t : ℝ) :
    ‖(lam + (t : ℂ) * Complex.I) ^ ν‖ ≤
      max ((‖lam‖ + 1) ^ M) (max 1 (lam.re ^ (-M))) *
        Real.exp (Real.pi * M) * Real.exp (M * |t|) := by
  let w : ℂ := lam + (t : ℂ) * Complex.I
  have hw_re : w.re = lam.re := by simp [w]
  have hw_ne : w ≠ 0 := fun h ↦ by
    have := congr_arg Complex.re h
    rw [hw_re, Complex.zero_re] at this
    linarith
  have hw_lo : lam.re ≤ ‖w‖ := hw_re ▸ Complex.re_le_norm w
  have hw_hi : ‖w‖ ≤ (‖lam‖ + 1) * Real.exp |t| := by
    have h1 : ‖w‖ ≤ ‖lam‖ + |t| := by
      calc
        ‖lam + (t : ℂ) * Complex.I‖ ≤ ‖lam‖ + ‖(t : ℂ) * Complex.I‖ := norm_add_le _ _
        _ = ‖lam‖ + |t| := by simp
    have hexp : 1 + |t| ≤ Real.exp |t| := by linarith [Real.add_one_le_exp |t|]
    have h2 : ‖lam‖ + |t| ≤ (‖lam‖ + 1) * (1 + |t|) := by
      nlinarith [norm_nonneg lam, abs_nonneg t]
    exact h1.trans (h2.trans (mul_le_mul_of_nonneg_left hexp (by positivity)))
  have hnorm_rpow : ‖w‖ ^ ν.re ≤
      max ((‖lam‖ + 1) ^ M) (max 1 (lam.re ^ (-M))) * Real.exp (M * |t|) := by
    by_cases hsign : 0 ≤ ν.re
    · have hle : ν.re ≤ M := (abs_le.mp hν_re).2
      have hlam1 : 1 ≤ ‖lam‖ + 1 := by linarith [norm_nonneg lam]
      have hexp1 : 1 ≤ Real.exp |t| := Real.one_le_exp (abs_nonneg t)
      have hpow_le : ‖w‖ ^ ν.re ≤ (‖lam‖ + 1) ^ M * Real.exp (M * |t|) := by
        calc
          ‖w‖ ^ ν.re ≤ ((‖lam‖ + 1) * Real.exp |t|) ^ ν.re :=
            Real.rpow_le_rpow (norm_nonneg w) hw_hi hsign
          _ ≤ ((‖lam‖ + 1) * Real.exp |t|) ^ M :=
            Real.rpow_le_rpow_of_exponent_le (by nlinarith) hle
          _ = (‖lam‖ + 1) ^ M * Real.exp (M * |t|) := by
            rw [Real.mul_rpow (by linarith) (Real.exp_pos _).le, ← Real.exp_mul, mul_comm |t| M]
      exact hpow_le.trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
    · have hlt : ν.re < 0 := lt_of_not_ge hsign
      have hge : -M ≤ ν.re := (abs_le.mp hν_re).1
      have h1 : ‖w‖ ^ ν.re ≤ lam.re ^ ν.re :=
        Real.rpow_le_rpow_of_nonpos hlam hw_lo hlt.le
      have h2 : lam.re ^ ν.re ≤ max 1 (lam.re ^ (-M)) := by
        by_cases hlam_le : lam.re ≤ 1
        · exact (Real.rpow_le_rpow_of_exponent_ge hlam hlam_le hge).trans (le_max_right _ _)
        · have hlam_ge : 1 ≤ lam.re := le_of_not_ge hlam_le
          exact (Real.rpow_le_one_of_one_le_of_nonpos hlam_ge hlt.le).trans (le_max_left _ _)
      have hexp1 : 1 ≤ Real.exp (M * |t|) := Real.one_le_exp (mul_nonneg hM (abs_nonneg t))
      calc
        ‖w‖ ^ ν.re ≤ max 1 (lam.re ^ (-M)) := h1.trans h2
        _ ≤ max ((‖lam‖ + 1) ^ M) (max 1 (lam.re ^ (-M))) * 1 := by
          rw [mul_one]; exact le_max_right _ _
        _ ≤ max ((‖lam‖ + 1) ^ M) (max 1 (lam.re ^ (-M))) * Real.exp (M * |t|) :=
          mul_le_mul_of_nonneg_left hexp1 (by positivity)
  have harg : (Real.exp (Complex.arg w * ν.im))⁻¹ ≤ Real.exp (Real.pi * M) := by
    rw [← Real.exp_neg]
    refine Real.exp_le_exp.mpr ?_
    have h1 : -(Complex.arg w * ν.im) ≤ |Complex.arg w * ν.im| := neg_le_abs _
    have h2 : |Complex.arg w * ν.im| ≤ Real.pi * M := by
      rw [abs_mul]
      exact mul_le_mul (Complex.abs_arg_le_pi w) hν_im (abs_nonneg _) Real.pi_pos.le
    exact h1.trans h2
  rw [Complex.norm_cpow_of_ne_zero hw_ne, div_eq_mul_inv]
  calc
    ‖w‖ ^ ν.re * (Real.exp (Complex.arg w * ν.im))⁻¹
        ≤ (max ((‖lam‖ + 1) ^ M) (max 1 (lam.re ^ (-M))) * Real.exp (M * |t|)) *
            Real.exp (Real.pi * M) :=
          mul_le_mul hnorm_rpow harg (by positivity) (by positivity)
    _ = max ((‖lam‖ + 1) ^ M) (max 1 (lam.re ^ (-M))) *
          Real.exp (Real.pi * M) * Real.exp (M * |t|) := by ring

private lemma norm_exp_neg_half_sq (t : ℝ) :
    ‖Complex.exp (-((t : ℂ) ^ 2) / 2)‖ = Real.exp (-(t ^ 2 / 2)) := by
  rw [Complex.norm_exp]
  have hre : (-((t : ℂ) ^ 2) / 2).re = -(t ^ 2 / 2) := by
    have h : -((t : ℂ) ^ 2) / 2 = ((-(t ^ 2 / 2) : ℝ) : ℂ) := by push_cast; ring
    rw [h, Complex.ofReal_re]
  rw [hre]

/-- For every `ν : ℂ` and `lam : ℂ` with `0 < lam.re`, the integrand
`t ↦ (lam + t * I) ^ ν * exp (-t^2 / 2)` is Lebesgue integrable on `ℝ`. -/
theorem integrable_add_mul_I_cpow_mul_gaussian (ν : ℂ) {lam : ℂ} (hlam : 0 < lam.re) :
    Integrable (fun t : ℝ ↦
      (lam + (t : ℂ) * Complex.I) ^ ν * Complex.exp (-((t : ℂ) ^ 2) / 2)) := by
  let M : ℝ := ‖ν‖
  let C : ℝ := max ((‖lam‖ + 1) ^ M) (max 1 (lam.re ^ (-M))) * Real.exp (Real.pi * M)
  have hcont : Continuous
      (fun t : ℝ ↦ (lam + (t : ℂ) * Complex.I) ^ ν * Complex.exp (-((t : ℂ) ^ 2) / 2)) := by
    rw [continuous_iff_continuousAt]
    intro t
    have hlin : ContinuousAt (fun x : ℝ ↦ lam + (x : ℂ) * Complex.I) t := by fun_prop
    exact (ContinuousAt.comp (g := fun w : ℂ ↦ w ^ ν)
      (f := fun x : ℝ ↦ lam + (x : ℂ) * Complex.I)
      (continuousAt_cpow_const (add_mul_I_mem_slitPlane hlam t)) hlin).mul (by fun_prop)
  have hdom : Integrable
      (fun t : ℝ ↦ (C * Real.exp (M ^ 2)) * Real.exp (-(1 / 4 : ℝ) * t ^ 2)) :=
    (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 4)).const_mul _
  refine hdom.mono' hcont.aestronglyMeasurable ?_
  filter_upwards with t
  have hpow := norm_add_mul_I_cpow_le hlam (norm_nonneg ν) (Complex.abs_re_le_norm ν)
    (Complex.abs_im_le_norm ν) t
  rw [norm_mul, norm_exp_neg_half_sq]
  have hquad : M * |t| - t ^ 2 / 2 ≤ M ^ 2 - 1 / 4 * t ^ 2 := by
    nlinarith [sq_abs t, sq_nonneg (|t| / 2 - M)]
  calc
    ‖(lam + (t : ℂ) * Complex.I) ^ ν‖ * Real.exp (-(t ^ 2 / 2))
        ≤ (C * Real.exp (M * |t|)) * Real.exp (-(t ^ 2 / 2)) :=
          mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le
    _ = C * Real.exp (M * |t| - t ^ 2 / 2) := by
          rw [mul_assoc, ← Real.exp_add]; ring_nf
    _ ≤ C * Real.exp (M ^ 2 - 1 / 4 * t ^ 2) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hquad) (by positivity)
    _ = (C * Real.exp (M ^ 2)) * Real.exp (-(1 / 4 : ℝ) * t ^ 2) := by
          rw [sub_eq_add_neg, show -(1 / 4 * t ^ 2) = -(1 / 4 : ℝ) * t ^ 2 by ring, Real.exp_add]
          ring

private lemma integrableOn_rpow_mul_exp_neg_mul_local {p r : ℝ} (hp : -1 < p) (hr : 0 < r) :
    IntegrableOn (fun s : ℝ ↦ s ^ p * Real.exp (-r * s)) (Ioi 0) volume := by
  have hG : IntegrableOn (fun u : ℝ ↦ Real.exp (-u) * u ^ ((p + 1) - 1)) (Ioi 0) volume :=
    Real.GammaIntegral_convergent (by linarith)
  have hG' : IntegrableOn (fun u : ℝ ↦ u ^ p * Real.exp (-u)) (Ioi 0) volume :=
    hG.congr_fun (fun u _ ↦ by ring_nf) measurableSet_Ioi
  have hcomp : IntegrableOn (fun s : ℝ ↦ (r * s) ^ p * Real.exp (-(r * s))) (Ioi 0) volume :=
    (integrableOn_Ioi_comp_mul_left_iff (f := fun u : ℝ ↦ u ^ p * Real.exp (-u))
      (c := 0) hr).mpr (by simpa using hG')
  have hscale : IntegrableOn (fun s : ℝ ↦ r ^ (-p) * ((r * s) ^ p * Real.exp (-(r * s))))
      (Ioi 0) volume := hcomp.const_mul (r ^ (-p))
  refine hscale.congr_fun (fun s hs ↦ ?_) measurableSet_Ioi
  rw [mem_Ioi] at hs
  dsimp only
  rw [Real.mul_rpow hr.le hs.le, ← mul_assoc, ← mul_assoc, ← Real.rpow_add hr, neg_add_cancel,
    Real.rpow_zero, one_mul, neg_mul]

private lemma integrableOn_rpow_mul_exp_neg_half_sq_add {p b : ℝ} (hp : -1 < p) :
    IntegrableOn (fun s : ℝ ↦ s ^ p * Real.exp (-(s ^ 2 / 2) + b * s)) (Ioi 0) volume := by
  have h1 : IntegrableOn (fun s : ℝ ↦ s ^ p * Real.exp (-s)) (Ioi 0) volume := by
    simpa only [neg_one_mul] using integrableOn_rpow_mul_exp_neg_mul_local hp zero_lt_one
  have hcont : ContinuousOn (fun s : ℝ ↦ s ^ p * Real.exp (-(s ^ 2 / 2) + b * s)) (Ioi 0) :=
    fun s hs ↦ ((Real.continuousAt_rpow_const s p (Or.inl (ne_of_gt hs))).mul
      (by fun_prop)).continuousWithinAt
  refine (h1.const_mul (Real.exp ((b + 1) ^ 2 / 2))).mono'
    (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  rw [mem_Ioi] at hs
  rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hs.le _) (Real.exp_pos _).le)]
  have hexp : -(s ^ 2 / 2) + b * s ≤ (b + 1) ^ 2 / 2 - s := by
    nlinarith [sq_nonneg (s - (b + 1))]
  calc
    s ^ p * Real.exp (-(s ^ 2 / 2) + b * s)
        ≤ s ^ p * Real.exp ((b + 1) ^ 2 / 2 - s) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) (Real.rpow_nonneg hs.le _)
    _ = Real.exp ((b + 1) ^ 2 / 2) * (s ^ p * Real.exp (-s)) := by
          rw [sub_eq_add_neg, Real.exp_add]; ring

private lemma integral_Ioi_cpow_mul_exp_neg_half_sq {z : ℂ} (hz : 0 < z.re) :
    ∫ s : ℝ in Ioi 0, (s : ℂ) ^ (z - 1) * Complex.exp (-(s : ℂ) ^ 2 / 2) =
      (2 : ℂ) ^ (z / 2 - 1) * Complex.Gamma (z / 2) := by
  have hz2 : 0 < (z / 2).re := by simp [hz]
  have hG := Complex.integral_cpow_mul_exp_neg_mul_Ioi (a := z / 2) (r := 1 / 2) hz2 (by norm_num)
  have hcomp := MeasureTheory.integral_comp_rpow_Ioi_of_pos
    (g := fun u : ℝ ↦ (u : ℂ) ^ (z / 2 - 1) * Complex.exp (-((1 / 2 : ℝ) * (u : ℂ))))
    (p := 2) (by norm_num)
  have hlhs : ∫ s : ℝ in Ioi 0, (s : ℂ) ^ (z - 1) * Complex.exp (-(s : ℂ) ^ 2 / 2) =
      (1 / 2 : ℂ) * ∫ s : ℝ in Ioi 0, ((2 : ℝ) * s ^ ((2 : ℝ) - 1)) •
        ((s ^ (2 : ℝ) : ℝ) : ℂ) ^ (z / 2 - 1) *
          Complex.exp (-((1 / 2 : ℝ) * ((s ^ (2 : ℝ) : ℝ) : ℂ))) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
    rw [mem_Ioi] at hs
    have hsq : (s ^ (2 : ℝ) : ℝ) = s ^ 2 := Real.rpow_two s
    have hpow : ((s ^ 2 : ℝ) : ℂ) ^ (z / 2 - 1) = (s : ℂ) ^ (z - 2) := by
      rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 hs.ne')),
        Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hs.ne'),
        ← Complex.ofReal_log (sq_nonneg s), ← Complex.ofReal_log hs.le, Real.log_pow]
      push_cast; congr 1; ring
    have hs1 : (s : ℂ) ^ (z - 1) = (s : ℂ) ^ (z - 2) * (s : ℂ) := by
      rw [show z - 1 = (z - 2) + 1 by ring,
        Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hs.ne'), Complex.cpow_one]
    have hexp : -(s : ℂ) ^ 2 / 2 = -((1 / 2 : ℝ) * ((s ^ 2 : ℝ) : ℂ)) := by push_cast; ring
    rw [hsq, hpow, hs1, hexp]
    simp only [Complex.real_smul, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one]
    push_cast; ring
  have hcomp' : (∫ s : ℝ in Ioi 0, ((2 : ℝ) * s ^ ((2 : ℝ) - 1)) •
        ((s ^ (2 : ℝ) : ℝ) : ℂ) ^ (z / 2 - 1) *
          Complex.exp (-((1 / 2 : ℝ) * ((s ^ (2 : ℝ) : ℝ) : ℂ)))) =
      ∫ u : ℝ in Ioi 0, (u : ℂ) ^ (z / 2 - 1) * Complex.exp (-((1 / 2 : ℝ) * (u : ℂ))) := by
    simpa only [smul_mul_assoc] using hcomp
  rw [hlhs, hcomp', hG, show (1 / (1 / 2 : ℝ) : ℂ) = 2 by norm_num,
    show z / 2 - 1 = (-1 : ℂ) + z / 2 by ring,
    Complex.cpow_add _ _ (by norm_num : (2 : ℂ) ≠ 0), Complex.cpow_neg_one]
  ring

private lemma fubini_laplace_gaussian {ν lam : ℂ} (hν : ν.re < 0) (hlam : 0 < lam.re) :
    ∫ t : ℝ, (lam + (t : ℂ) * Complex.I) ^ ν * Complex.exp (-((t : ℂ) ^ 2) / 2) =
      (Real.sqrt (2 * Real.pi) : ℂ) / Complex.Gamma (-ν) *
        ∫ s : ℝ in Ioi 0, (s : ℂ) ^ (-ν - 1) * Complex.exp (-lam * (s : ℂ) - (s : ℂ) ^ 2 / 2) := by
  have hν_neg_re : 0 < (-ν).re := by simp [hν]
  have hΓ_ne : Complex.Gamma (-ν) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hν_neg_re
  have h_laplace : ∀ t : ℝ, (lam + (t : ℂ) * Complex.I) ^ ν =
      (Complex.Gamma (-ν))⁻¹ * ∫ s : ℝ in Ioi 0,
        (s : ℂ) ^ (-ν - 1) * Complex.exp (-(lam + (t : ℂ) * Complex.I) * (s : ℂ)) := fun t ↦ by
    have hc : 0 < (lam + (t : ℂ) * Complex.I).re := by simpa using hlam
    have h := Complex.integral_Ioi_cpow_mul_exp_neg_mul hν_neg_re hc
    rw [neg_neg] at h
    rw [h, mul_comm _ (Complex.Gamma (-ν)), ← mul_assoc, inv_mul_cancel₀ hΓ_ne, one_mul]
  let F : ℝ → ℝ → ℂ := fun t s ↦
    (s : ℂ) ^ (-ν - 1) * Complex.exp (-(lam + (t : ℂ) * Complex.I) * (s : ℂ)) *
      Complex.exp (-((t : ℂ) ^ 2) / 2)
  have hF_meas : AEStronglyMeasurable (Function.uncurry F)
      ((volume : Measure ℝ).prod (volume.restrict (Ioi (0 : ℝ)))) := by
    rw [← Measure.restrict_univ (μ := (volume : Measure ℝ)), Measure.prod_restrict]
    refine ContinuousOn.aestronglyMeasurable ?_ (MeasurableSet.univ.prod measurableSet_Ioi)
    intro ⟨t, s⟩ ⟨_, hs⟩
    rw [mem_Ioi] at hs
    have h1 : ContinuousAt (fun p : ℝ × ℝ ↦ (p.2 : ℂ) ^ (-ν - 1)) (t, s) :=
      ContinuousAt.comp (g := fun x : ℝ ↦ (x : ℂ) ^ (-ν - 1))
        (Complex.continuousAt_ofReal_cpow_const s (-ν - 1) (Or.inr hs.ne'))
        (continuousAt_snd (p := (t, s)))
    exact ((h1.mul (by fun_prop)).mul (by fun_prop)).continuousWithinAt
  have hF_int : Integrable (Function.uncurry F)
      ((volume : Measure ℝ).prod (volume.restrict (Ioi (0 : ℝ)))) := by
    have hf1 : Integrable (fun t : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * t ^ 2)) volume :=
      integrable_exp_neg_mul_sq (by norm_num)
    have hf2 : Integrable (fun s : ℝ ↦ s ^ (-ν.re - 1) * Real.exp (-lam.re * s))
        (volume.restrict (Ioi 0)) :=
      integrableOn_rpow_mul_exp_neg_mul_local (p := -ν.re - 1) (r := lam.re) (by linarith) hlam
    refine (hf1.mul_prod hf2).mono' hF_meas ?_
    rw [← Measure.restrict_univ (μ := (volume : Measure ℝ)), Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (MeasurableSet.univ.prod measurableSet_Ioi)] with ⟨t, s⟩ ⟨_, hs⟩
    rw [mem_Ioi] at hs
    dsimp only [Function.uncurry, F]
    rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hs, Complex.norm_exp,
      norm_exp_neg_half_sq]
    have hre1 : (-ν - 1 : ℂ).re = -ν.re - 1 := by simp
    have hre2 : (-(lam + (t : ℂ) * Complex.I) * (s : ℂ)).re = -lam.re * s := by
      simp [Complex.mul_re]
    rw [hre1, hre2, show -(1 / 2 : ℝ) * t ^ 2 = -(t ^ 2 / 2) by ring]
    exact le_of_eq (by ring)
  have h_swap :
      (∫ t : ℝ, (lam + (t : ℂ) * Complex.I) ^ ν * Complex.exp (-((t : ℂ) ^ 2) / 2)) =
        (Complex.Gamma (-ν))⁻¹ * ∫ s : ℝ in Ioi 0, ∫ t : ℝ, F t s := by
    have h1 : (fun t : ℝ ↦ (lam + (t : ℂ) * Complex.I) ^ ν * Complex.exp (-((t : ℂ) ^ 2) / 2)) =
        fun t : ℝ ↦ (Complex.Gamma (-ν))⁻¹ * ∫ s : ℝ in Ioi 0, F t s := by
      ext t
      rw [h_laplace t, mul_assoc, ← integral_mul_const]
    rw [h1, integral_const_mul, MeasureTheory.integral_integral_swap hF_int]
  have h_inner : ∀ s : ℝ, 0 < s →
      ∫ t : ℝ, F t s = (Real.sqrt (2 * Real.pi) : ℂ) *
        ((s : ℂ) ^ (-ν - 1) * Complex.exp (-lam * (s : ℂ) - (s : ℂ) ^ 2 / 2)) := fun s _ ↦ by
    have hexp : ∀ t : ℝ, Complex.exp (-(lam + (t : ℂ) * Complex.I) * (s : ℂ)) *
          Complex.exp (-((t : ℂ) ^ 2) / 2) =
        Complex.exp (-lam * (s : ℂ)) *
          (Complex.exp (Complex.I * (-(s : ℂ)) * (t : ℂ)) *
            Complex.exp (-(1 / 2 : ℂ) * (t : ℂ) ^ 2)) := fun t ↦ by
      rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
      congr 1; ring
    have hrew : (fun t : ℝ ↦ F t s) = fun t : ℝ ↦
        ((s : ℂ) ^ (-ν - 1) * Complex.exp (-lam * (s : ℂ))) *
          (Complex.exp (Complex.I * (-(s : ℂ)) * (t : ℂ)) *
            Complex.exp (-(1 / 2 : ℂ) * (t : ℂ) ^ 2)) := by
      ext t
      dsimp only [F]
      rw [mul_assoc, hexp t, ← mul_assoc]
    have hf := fourierIntegral_gaussian (b := (1 / 2 : ℂ)) (by norm_num) (-(s : ℂ))
    have hsqrt2pi : ((Real.pi : ℂ) / (1 / 2 : ℂ)) ^ (1 / 2 : ℂ) =
        (Real.sqrt (2 * Real.pi) : ℂ) := by
      rw [div_div_eq_mul_div, div_one, mul_comm, Real.sqrt_eq_rpow]
      have hpos : (0 : ℝ) ≤ 2 * Real.pi := by positivity
      have hcast : ((2 * Real.pi : ℝ) : ℂ) ^ ((1 / 2 : ℝ) : ℂ) =
          (((2 * Real.pi : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) := (Complex.ofReal_cpow hpos _).symm
      simpa using hcast
    rw [hrew, integral_const_mul, hf, hsqrt2pi]
    have hexp2 :
        Complex.exp (-lam * (s : ℂ)) * Complex.exp (-(-(s : ℂ)) ^ 2 / (4 * (1 / 2 : ℂ))) =
          Complex.exp (-lam * (s : ℂ) - (s : ℂ) ^ 2 / 2) := by
      rw [← Complex.exp_add]
      congr 1; ring
    calc
      (s : ℂ) ^ (-ν - 1) * Complex.exp (-lam * (s : ℂ)) *
          ((Real.sqrt (2 * Real.pi) : ℂ) * Complex.exp (-(-(s : ℂ)) ^ 2 / (4 * (1 / 2 : ℂ))))
          = (Real.sqrt (2 * Real.pi) : ℂ) * ((s : ℂ) ^ (-ν - 1) *
              (Complex.exp (-lam * (s : ℂ)) *
                Complex.exp (-(-(s : ℂ)) ^ 2 / (4 * (1 / 2 : ℂ))))) := by
            ring
      _ = _ := by rw [hexp2]
  have h_outer : ∫ s : ℝ in Ioi 0, ∫ t : ℝ, F t s =
      (Real.sqrt (2 * Real.pi) : ℂ) *
        ∫ s : ℝ in Ioi 0, (s : ℂ) ^ (-ν - 1) * Complex.exp (-lam * (s : ℂ) - (s : ℂ) ^ 2 / 2) := by
    rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ h_inner s hs
  rw [h_swap, h_outer]
  ring

private lemma hasSum_integral_Ioi_cpow_mul_exp_sub {ν lam : ℂ} (hν : ν.re < 0) :
    HasSum (fun m : ℕ ↦
      ((-lam) ^ m / (m ! : ℂ)) * ((2 : ℂ) ^ ((-ν + (m : ℂ)) / 2 - 1) *
        Complex.Gamma ((-ν + (m : ℂ)) / 2)))
      (∫ s : ℝ in Ioi 0, (s : ℂ) ^ (-ν - 1) * Complex.exp (-lam * (s : ℂ) - (s : ℂ) ^ 2 / 2)) := by
  let G : ℕ → ℝ → ℂ := fun m s ↦
    ((-lam) ^ m / (m ! : ℂ)) * ((s : ℂ) ^ (-ν + (m : ℂ) - 1) * Complex.exp (-(s : ℂ) ^ 2 / 2))
  let B : ℕ → ℝ → ℝ := fun m s ↦
    (‖lam‖ ^ m / (m ! : ℝ)) * (s ^ (-ν.re + (m : ℝ) - 1) * Real.exp (-(s ^ 2 / 2)))
  have hG_meas : ∀ m, AEStronglyMeasurable (G m) (volume.restrict (Ioi 0)) := fun m ↦ by
    refine ContinuousOn.aestronglyMeasurable (fun s hs ↦ ?_) measurableSet_Ioi
    rw [mem_Ioi] at hs
    have hcp := Complex.continuousAt_ofReal_cpow_const s (-ν + (m : ℂ) - 1) (Or.inr hs.ne')
    exact ((hcp.mul (by fun_prop)).const_mul _).continuousWithinAt
  have hG_bound : ∀ m, ∀ᵐ s ∂(volume.restrict (Ioi 0)), ‖G m s‖ ≤ B m s := fun m ↦ by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    rw [mem_Ioi] at hs
    dsimp only [G, B]
    rw [norm_mul, norm_div, norm_pow, norm_neg, norm_natCast, norm_mul,
      Complex.norm_cpow_eq_rpow_re_of_pos hs, norm_exp_neg_half_sq]
    have hre : (-ν + (m : ℂ) - 1).re = -ν.re + (m : ℝ) - 1 := by simp
    rw [hre]
  have hB_eq : ∀ s : ℝ, 0 < s → (fun m : ℕ ↦ B m s) = fun m : ℕ ↦
      ((‖lam‖ * s) ^ m / (m ! : ℝ)) * (s ^ (-ν.re - 1) * Real.exp (-(s ^ 2 / 2))) := fun s hs ↦ by
    ext m
    dsimp only [B]
    have hrp : s ^ (-ν.re + (m : ℝ) - 1) = s ^ (-ν.re - 1) * s ^ m := by
      rw [show -ν.re + (m : ℝ) - 1 = (-ν.re - 1) + (m : ℝ) by ring, Real.rpow_add hs,
        Real.rpow_natCast]
    rw [hrp, mul_pow]
    ring
  have hB_sum : ∀ᵐ s ∂(volume.restrict (Ioi 0)), Summable (fun m ↦ B m s) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    rw [mem_Ioi] at hs
    rw [hB_eq s hs]
    exact (Real.summable_pow_div_factorial (‖lam‖ * s)).mul_right _
  have hB_int : Integrable (fun s ↦ ∑' m, B m s) (volume.restrict (Ioi 0)) := by
    have hdom := integrableOn_rpow_mul_exp_neg_half_sq_add (p := -ν.re - 1) (b := ‖lam‖)
      (by linarith)
    refine hdom.congr_fun (fun s hs ↦ ?_) measurableSet_Ioi
    rw [mem_Ioi] at hs
    have hrexp : (∑' m : ℕ, (‖lam‖ * s) ^ m / (m ! : ℝ)) = Real.exp (‖lam‖ * s) := by
      have hexp := NormedSpace.expSeries_div_hasSum_exp (‖lam‖ * s)
      rw [← Real.exp_eq_exp_ℝ] at hexp
      exact hexp.tsum_eq
    rw [hB_eq s hs, tsum_mul_right, hrexp]
    have hexp_mul : Real.exp (‖lam‖ * s) * Real.exp (-(s ^ 2 / 2)) =
        Real.exp (-(s ^ 2 / 2) + ‖lam‖ * s) := by
      rw [← Real.exp_add, add_comm]
    calc
      s ^ (-ν.re - 1) * Real.exp (-(s ^ 2 / 2) + ‖lam‖ * s)
          = s ^ (-ν.re - 1) * (Real.exp (‖lam‖ * s) * Real.exp (-(s ^ 2 / 2))) := by
            rw [hexp_mul]
      _ = Real.exp (‖lam‖ * s) * (s ^ (-ν.re - 1) * Real.exp (-(s ^ 2 / 2))) := by ring
  have hG_lim : ∀ᵐ s ∂(volume.restrict (Ioi 0)), HasSum (fun m ↦ G m s)
      ((s : ℂ) ^ (-ν - 1) * Complex.exp (-lam * (s : ℂ) - (s : ℂ) ^ 2 / 2)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    rw [mem_Ioi] at hs
    have hexp : HasSum (fun m : ℕ ↦ (-lam * (s : ℂ)) ^ m / (m ! : ℂ))
        (Complex.exp (-lam * (s : ℂ))) := by
      rw [Complex.exp_eq_exp_ℂ]
      simpa only [div_eq_inv_mul, smul_eq_mul] using
        NormedSpace.expSeries_div_hasSum_exp (-lam * (s : ℂ))
    have hmul := hexp.mul_right ((s : ℂ) ^ (-ν - 1) * Complex.exp (-(s : ℂ) ^ 2 / 2))
    refine hmul.congr_fun (fun m ↦ ?_) |>.trans_eq ?_
    · dsimp only [G]
      have hcp : (s : ℂ) ^ (-ν + (m : ℂ) - 1) = (s : ℂ) ^ (-ν - 1) * (s : ℂ) ^ m := by
        rw [show -ν + (m : ℂ) - 1 = (-ν - 1) + (m : ℂ) by ring,
          Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hs.ne'), Complex.cpow_natCast]
      rw [hcp, mul_pow]
      ring
    · congr 1
      calc
        Complex.exp (-lam * (s : ℂ)) * ((s : ℂ) ^ (-ν - 1) * Complex.exp (-(s : ℂ) ^ 2 / 2))
            = (s : ℂ) ^ (-ν - 1) *
                (Complex.exp (-lam * (s : ℂ)) * Complex.exp (-(s : ℂ) ^ 2 / 2)) := by
              ring
        _ = (s : ℂ) ^ (-ν - 1) * Complex.exp (-lam * (s : ℂ) - (s : ℂ) ^ 2 / 2) := by
              rw [← Complex.exp_add]; congr 2; ring
  have h_dct := MeasureTheory.hasSum_integral_of_dominated_convergence B hG_meas hG_bound hB_sum
    hB_int hG_lim
  refine h_dct.congr_fun fun m ↦ ?_
  dsimp only [G]
  rw [integral_const_mul, show (-ν + (m : ℂ) - 1 : ℂ) = (-ν + (m : ℂ)) - 1 by ring,
    integral_Ioi_cpow_mul_exp_neg_half_sq (by simp; linarith)]

private lemma hasSum_even_parabolicCylinder {ν lam : ℂ} (hν : ν.re < 0) :
    HasSum (fun n : ℕ ↦
      (Real.sqrt (2 * Real.pi) : ℂ) / Complex.Gamma (-ν) *
        (((-lam) ^ (2 * n) / ((2 * n)! : ℂ)) *
          ((2 : ℂ) ^ ((-ν + ((2 * n : ℕ) : ℂ)) / 2 - 1) *
            Complex.Gamma ((-ν + ((2 * n : ℕ) : ℂ)) / 2))))
      ((Real.sqrt (2 * Real.pi) : ℂ) * (2 : ℂ) ^ (ν / 2) *
        ((Real.sqrt Real.pi : ℂ) / Complex.Gamma ((1 - ν) / 2) *
          Complex.kummerM (-ν / 2) (1 / 2) (lam ^ 2 / 2))) := by
  have hΓ_ne : Complex.Gamma (-ν) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by simp [hν])
  have hG_half_ne : Complex.Gamma (-ν / 2) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)
  have hG_one_half_ne : Complex.Gamma ((1 - ν) / 2) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)
  have h_dup : Complex.Gamma (-ν / 2) * Complex.Gamma ((1 - ν) / 2) =
      Complex.Gamma (-ν) * (2 : ℂ) ^ (1 + ν) * (Real.sqrt Real.pi : ℂ) := by
    have h := Complex.Gamma_mul_Gamma_add_half (-ν / 2)
    rw [show -ν / 2 + 1 / 2 = (1 - ν) / 2 by ring,
      show 2 * (-ν / 2) = -ν by ring, show 1 - -ν = 1 + ν by ring] at h
    exact h
  have hk := (Complex.hasSum_kummerM (-ν / 2) half_add_nat_ne_zero (lam ^ 2 / 2)).mul_left
    ((Real.sqrt (2 * Real.pi) : ℂ) * (2 : ℂ) ^ (ν / 2) *
      ((Real.sqrt Real.pi : ℂ) / Complex.Gamma ((1 - ν) / 2)))
  rw [← mul_assoc _ ((Real.sqrt Real.pi : ℂ) / Complex.Gamma ((1 - ν) / 2))]
  refine hk.congr_fun fun n ↦ ?_
  have hGn : Complex.Gamma (-ν / 2 + n) =
      (ascPochhammer ℂ n).eval (-ν / 2) * Complex.Gamma (-ν / 2) := by
    have h := Complex.Gamma_add_nat_div_Gamma_eq (n := n) (-ν / 2) fun k hk ↦ by
      have hre := congr_arg Complex.re hk
      simp only [div_ofNat_re, neg_re, natCast_re] at hre
      linarith [Nat.cast_nonneg (α := ℝ) k]
    exact (div_eq_iff hG_half_ne).mp h
  have h2pow : (2 : ℂ) ^ ((-ν + ((2 * n : ℕ) : ℂ)) / 2 - 1) =
      (2 : ℂ) ^ (-ν / 2 - 1) * (2 : ℂ) ^ n := by
    rw [show (-ν + ((2 * n : ℕ) : ℂ)) / 2 - 1 = (-ν / 2 - 1) + (n : ℂ) by push_cast; ring,
      Complex.cpow_add _ _ (by norm_num : (2 : ℂ) ≠ 0), Complex.cpow_natCast]
  have harg : (-ν + ((2 * n : ℕ) : ℂ)) / 2 = -ν / 2 + n := by push_cast; ring
  have h2combine : (2 : ℂ) ^ (-ν / 2 - 1) * (2 : ℂ) ^ (1 + ν) = (2 : ℂ) ^ (ν / 2) := by
    rw [← Complex.cpow_add _ _ (by norm_num : (2 : ℂ) ≠ 0)]
    congr 1; ring
  have hlam2 : (-lam) ^ (2 * n) = (lam ^ 2) ^ n := by
    rw [pow_mul, neg_sq]
  have hfact := ascPochhammer_half_mul_factorial n
  have h4ne : (4 : ℂ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
  have hpoch_ne : (ascPochhammer ℂ n).eval (1 / 2) ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hfact
    have hpos : ((2 * n)! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (2 * n).factorial_ne_zero
    exact div_ne_zero hpos h4ne hfact.symm
  have hn_ne : (n ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have h2n_eq : ((2 * n)! : ℂ) = 4 ^ n * ((ascPochhammer ℂ n).eval (1 / 2) * (n ! : ℂ)) := by
    rw [hfact]; field_simp [h4ne]
  rw [h2pow, harg, hGn, hlam2, h2n_eq,
    show (lam ^ 2 / 2) ^ n = (lam ^ 2) ^ n / 2 ^ n by rw [div_pow]]
  have hG_rel : Complex.Gamma (-ν / 2) =
      Complex.Gamma (-ν) * (2 : ℂ) ^ (1 + ν) * (Real.sqrt Real.pi : ℂ) /
        Complex.Gamma ((1 - ν) / 2) := by
    rw [eq_div_iff hG_one_half_ne]
    exact h_dup
  have h4eq : (4 : ℂ) ^ n = 2 ^ n * 2 ^ n := by rw [← mul_pow]; norm_num
  rw [h4eq]
  have h2n_ne : (2 : ℂ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
  rw [← h2combine, hG_rel]
  field_simp [h2n_ne, hpoch_ne, hn_ne, hΓ_ne, hG_one_half_ne]

private lemma hasSum_odd_parabolicCylinder {ν lam : ℂ} (hν : ν.re < 0) :
    HasSum (fun n : ℕ ↦
      (Real.sqrt (2 * Real.pi) : ℂ) / Complex.Gamma (-ν) *
        (((-lam) ^ (2 * n + 1) / ((2 * n + 1)! : ℂ)) *
          ((2 : ℂ) ^ ((-ν + ((2 * n + 1 : ℕ) : ℂ)) / 2 - 1) *
            Complex.Gamma ((-ν + ((2 * n + 1 : ℕ) : ℂ)) / 2))))
      (-(Real.sqrt (2 * Real.pi) : ℂ) * (2 : ℂ) ^ (ν / 2) *
        ((Real.sqrt (2 * Real.pi) : ℂ) * lam / Complex.Gamma (-ν / 2) *
          Complex.kummerM ((1 - ν) / 2) (3 / 2) (lam ^ 2 / 2))) := by
  have hΓ_ne : Complex.Gamma (-ν) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by simp [hν])
  have hG_half_ne : Complex.Gamma (-ν / 2) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)
  have hG_one_half_ne : Complex.Gamma ((1 - ν) / 2) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)
  have h_dup : Complex.Gamma (-ν / 2) * Complex.Gamma ((1 - ν) / 2) =
      Complex.Gamma (-ν) * (2 : ℂ) ^ (1 + ν) * (Real.sqrt Real.pi : ℂ) := by
    have h := Complex.Gamma_mul_Gamma_add_half (-ν / 2)
    rw [show -ν / 2 + 1 / 2 = (1 - ν) / 2 by ring,
      show 2 * (-ν / 2) = -ν by ring, show 1 - -ν = 1 + ν by ring] at h
    exact h
  have hk := (Complex.hasSum_kummerM ((1 - ν) / 2) three_halves_add_nat_ne_zero
    (lam ^ 2 / 2)).mul_left
    (-(Real.sqrt (2 * Real.pi) : ℂ) * (2 : ℂ) ^ (ν / 2) *
      ((Real.sqrt (2 * Real.pi) : ℂ) * lam / Complex.Gamma (-ν / 2)))
  rw [← mul_assoc _ ((Real.sqrt (2 * Real.pi) : ℂ) * lam / Complex.Gamma (-ν / 2))]
  refine hk.congr_fun fun n ↦ ?_
  have hGn : Complex.Gamma ((1 - ν) / 2 + n) =
      (ascPochhammer ℂ n).eval ((1 - ν) / 2) * Complex.Gamma ((1 - ν) / 2) := by
    have h := Complex.Gamma_add_nat_div_Gamma_eq (n := n) ((1 - ν) / 2) fun k hk ↦ by
      have hre := congr_arg Complex.re hk
      simp only [div_ofNat_re, sub_re, one_re, neg_re, natCast_re] at hre
      linarith [Nat.cast_nonneg (α := ℝ) k]
    exact (div_eq_iff hG_one_half_ne).mp h
  have h2pow : (2 : ℂ) ^ ((-ν + ((2 * n + 1 : ℕ) : ℂ)) / 2 - 1) =
      (2 : ℂ) ^ (-ν / 2 - 1 / 2) * (2 : ℂ) ^ n := by
    rw [show (-ν + ((2 * n + 1 : ℕ) : ℂ)) / 2 - 1 = (-ν / 2 - 1 / 2) + (n : ℂ) by
      push_cast; ring, Complex.cpow_add _ _ (by norm_num : (2 : ℂ) ≠ 0), Complex.cpow_natCast]
  have harg : (-ν + ((2 * n + 1 : ℕ) : ℂ)) / 2 = (1 - ν) / 2 + n := by push_cast; ring
  have h2combine : (2 : ℂ) ^ (-ν / 2 - 1 / 2) * (2 : ℂ) ^ (1 + ν) =
      (2 : ℂ) ^ (ν / 2) * (2 : ℂ) ^ (1 / 2 : ℂ) := by
    rw [← Complex.cpow_add _ _ (by norm_num : (2 : ℂ) ≠ 0),
      ← Complex.cpow_add _ _ (by norm_num : (2 : ℂ) ≠ 0)]
    congr 1; ring
  have hsqrt2pi : (2 : ℂ) ^ (1 / 2 : ℂ) * (Real.sqrt Real.pi : ℂ) =
      (Real.sqrt (2 * Real.pi) : ℂ) := by
    rw [← ofReal_sqrt_two, ← Complex.ofReal_mul, Real.sqrt_mul (by norm_num)]
  have hlam_odd : (-lam) ^ (2 * n + 1) = -lam * (lam ^ 2) ^ n := by
    rw [pow_succ', pow_mul, neg_sq]
  have hfact := ascPochhammer_three_halves_mul_factorial n
  have h4ne : (4 : ℂ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
  have hpoch_ne : (ascPochhammer ℂ n).eval (3 / 2) ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hfact
    have hpos : ((2 * n + 1)! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (2 * n + 1).factorial_ne_zero
    exact div_ne_zero hpos h4ne hfact.symm
  have hn_ne : (n ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have h2n1_eq : ((2 * n + 1)! : ℂ) =
      4 ^ n * ((ascPochhammer ℂ n).eval (3 / 2) * (n ! : ℂ)) := by
    rw [hfact]; field_simp [h4ne]
  rw [h2pow, harg, hGn, hlam_odd, h2n1_eq,
    show (lam ^ 2 / 2) ^ n = (lam ^ 2) ^ n / 2 ^ n by rw [div_pow]]
  have hG_rel : Complex.Gamma ((1 - ν) / 2) =
      Complex.Gamma (-ν) * (2 : ℂ) ^ (1 + ν) * (Real.sqrt Real.pi : ℂ) /
        Complex.Gamma (-ν / 2) := by
    rw [eq_div_iff hG_half_ne]
    linear_combination h_dup
  have h4eq : (4 : ℂ) ^ n = 2 ^ n * 2 ^ n := by rw [← mul_pow]; norm_num
  rw [h4eq]
  have h2n_ne : (2 : ℂ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
  have h2_half_ne : (2 : ℂ) ^ (1 / 2 : ℂ) ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (Or.inl (by norm_num))
  have h2nu : (2 : ℂ) ^ (ν / 2) =
      (2 : ℂ) ^ (-ν / 2 - 1 / 2) * (2 : ℂ) ^ (1 + ν) / (2 : ℂ) ^ (1 / 2 : ℂ) :=
    eq_div_of_mul_eq h2_half_ne h2combine.symm
  rw [hG_rel, h2nu, ← hsqrt2pi]
  field_simp [h2n_ne, hpoch_ne, hn_ne, hΓ_ne, hG_half_ne, h2_half_ne]

private lemma integral_cpow_mul_gaussian_of_re_neg {ν lam : ℂ} (hν : ν.re < 0)
    (hlam : 0 < lam.re) :
    ∫ t : ℝ, (lam + (t : ℂ) * Complex.I) ^ ν * Complex.exp (-((t : ℂ) ^ 2) / 2) =
      (Real.sqrt (2 * Real.pi) : ℂ) * Complex.exp (lam ^ 2 / 4) * parabolicCylinderD ν lam := by
  let f : ℕ → ℂ := fun m ↦
    (Real.sqrt (2 * Real.pi) : ℂ) / Complex.Gamma (-ν) *
      (((-lam) ^ m / (m ! : ℂ)) *
        ((2 : ℂ) ^ ((-ν + (m : ℂ)) / 2 - 1) * Complex.Gamma ((-ν + (m : ℂ)) / 2)))
  have h_sum_int : HasSum f _ :=
    (hasSum_integral_Ioi_cpow_mul_exp_sub hν (lam := lam)).mul_left
      ((Real.sqrt (2 * Real.pi) : ℂ) / Complex.Gamma (-ν))
  have h_even : HasSum (fun n : ℕ ↦ f (2 * n)) _ := hasSum_even_parabolicCylinder hν
  have h_odd : HasSum (fun n : ℕ ↦ f (2 * n + 1)) _ := hasSum_odd_parabolicCylinder hν
  have h_even_odd : HasSum f _ := HasSum.even_add_odd h_even h_odd
  have heq := h_sum_int.unique h_even_odd
  rw [fubini_laplace_gaussian hν hlam, heq, parabolicCylinderD_eq_kummer]
  have hexp_cancel : Complex.exp (lam ^ 2 / 4) * Complex.exp (-lam ^ 2 / 4) = 1 := by
    rw [← Complex.exp_add, show lam ^ 2 / 4 + -lam ^ 2 / 4 = 0 by ring, Complex.exp_zero]
  have hmul : ∀ a b c : ℂ,
      a * Complex.exp (lam ^ 2 / 4) * (b * Complex.exp (-lam ^ 2 / 4) * c) = a * b * c :=
    fun a b c ↦ by
      calc
        a * Complex.exp (lam ^ 2 / 4) * (b * Complex.exp (-lam ^ 2 / 4) * c)
            = a * b * c * (Complex.exp (lam ^ 2 / 4) * Complex.exp (-lam ^ 2 / 4)) := by ring
        _ = a * b * c := by rw [hexp_cancel, mul_one]
  rw [hmul]
  ring

private lemma norm_clog_add_mul_I_le {lam : ℂ} (hlam : 0 < lam.re) (t : ℝ) :
    ‖Complex.log (lam + (t : ℂ) * Complex.I)‖ ≤
      (|Real.log (lam.re)| + |Real.log (‖lam‖ + 1)| + Real.pi + 1) * Real.exp |t| := by
  let w : ℂ := lam + (t : ℂ) * Complex.I
  have hw_re : w.re = lam.re := by simp [w]
  have hw_lo : lam.re ≤ ‖w‖ := hw_re ▸ Complex.re_le_norm w
  have hw_hi : ‖w‖ ≤ (‖lam‖ + 1) * (1 + |t|) := by
    have h1 : ‖w‖ ≤ ‖lam‖ + |t| := by
      calc
        ‖lam + (t : ℂ) * Complex.I‖ ≤ ‖lam‖ + ‖(t : ℂ) * Complex.I‖ := norm_add_le _ _
        _ = ‖lam‖ + |t| := by simp
    nlinarith [norm_nonneg lam, abs_nonneg t]
  have hdecomp : Complex.log w = (Real.log ‖w‖ : ℂ) + (Complex.arg w : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [Complex.log_re, Complex.log_im]
  have htri : ‖Complex.log w‖ ≤ |Real.log ‖w‖| + |Complex.arg w| := by
    rw [hdecomp]
    exact (norm_add_le _ _).trans (by simp)
  have hlog_abs : |Real.log ‖w‖| ≤ |Real.log (lam.re)| + |Real.log (‖lam‖ + 1)| + |t| := by
    have hlo : Real.log (lam.re) ≤ Real.log ‖w‖ := Real.log_le_log hlam hw_lo
    have hhi : Real.log ‖w‖ ≤ Real.log (‖lam‖ + 1) + |t| := by
      have h1 : Real.log ‖w‖ ≤ Real.log ((‖lam‖ + 1) * (1 + |t|)) :=
        Real.log_le_log (lt_of_lt_of_le hlam hw_lo) hw_hi
      rw [Real.log_mul (by positivity) (by positivity)] at h1
      have h2 : Real.log (1 + |t|) ≤ |t| := by
        have := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + |t|)
        linarith
      linarith
    exact abs_le.mpr
      ⟨by linarith [neg_abs_le (Real.log (lam.re)),
          abs_nonneg (Real.log (‖lam‖ + 1)), abs_nonneg t],
       by linarith [le_abs_self (Real.log (‖lam‖ + 1)), abs_nonneg (Real.log (lam.re))]⟩
  have hexp1 : 1 ≤ Real.exp |t| := Real.one_le_exp (abs_nonneg t)
  have htexp : |t| ≤ Real.exp |t| := by linarith [Real.add_one_le_exp |t|]
  have hle_exp : |Real.log (lam.re)| + |Real.log (‖lam‖ + 1)| + Real.pi + |t| ≤
      (|Real.log (lam.re)| + |Real.log (‖lam‖ + 1)| + Real.pi + 1) * Real.exp |t| := by
    nlinarith [abs_nonneg (Real.log (lam.re)), abs_nonneg (Real.log (‖lam‖ + 1)), Real.pi_pos]
  exact htri.trans (by linarith [Complex.abs_arg_le_pi w])

private lemma norm_deriv_cpow_mul_gaussian_le {lam ν₀ ν : ℂ} (hlam : 0 < lam.re)
    (hν : ν ∈ Metric.ball ν₀ 1) (t : ℝ) :
    ‖(lam + (t : ℂ) * Complex.I) ^ ν * Complex.log (lam + (t : ℂ) * Complex.I) *
        Complex.exp (-((t : ℂ) ^ 2) / 2)‖ ≤
      (max ((‖lam‖ + 1) ^ (‖ν₀‖ + 1)) (max 1 (lam.re ^ (-(‖ν₀‖ + 1)))) *
          Real.exp (Real.pi * (‖ν₀‖ + 1)) *
        (|Real.log (lam.re)| + |Real.log (‖lam‖ + 1)| + Real.pi + 1) *
          Real.exp (((‖ν₀‖ + 1) + 1) ^ 2)) *
        Real.exp (-(1 / 4 : ℝ) * t ^ 2) := by
  set M : ℝ := ‖ν₀‖ + 1
  set C₀ : ℝ := max ((‖lam‖ + 1) ^ M) (max 1 (lam.re ^ (-M))) * Real.exp (Real.pi * M)
  set C₁ : ℝ := |Real.log (lam.re)| + |Real.log (‖lam‖ + 1)| + Real.pi + 1
  have hM : 0 ≤ M := by positivity
  have hC₀ : 0 ≤ C₀ := by positivity
  have hC₁ : 0 ≤ C₁ := by positivity
  have hν_norm : ‖ν‖ ≤ M := by
    have hd : ‖ν - ν₀‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hν
    have htri : ‖ν‖ ≤ ‖ν - ν₀‖ + ‖ν₀‖ := by
      simpa [sub_add_cancel] using norm_add_le (ν - ν₀) ν₀
    linarith
  have hpow := norm_add_mul_I_cpow_le hlam hM ((Complex.abs_re_le_norm ν).trans hν_norm)
    ((Complex.abs_im_le_norm ν).trans hν_norm) t
  have hlog := norm_clog_add_mul_I_le hlam t
  have hrexp : Real.exp (M * |t|) * Real.exp |t| * Real.exp (-(t ^ 2 / 2)) =
      Real.exp ((M + 1) * |t| - t ^ 2 / 2) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have hquad : (M + 1) * |t| - t ^ 2 / 2 ≤ (M + 1) ^ 2 - 1 / 4 * t ^ 2 := by
    nlinarith [sq_abs t, sq_nonneg (|t| / 2 - (M + 1))]
  rw [norm_mul, norm_mul, norm_exp_neg_half_sq]
  calc
    ‖(lam + (t : ℂ) * Complex.I) ^ ν‖ * ‖Complex.log (lam + (t : ℂ) * Complex.I)‖ *
        Real.exp (-(t ^ 2 / 2))
        ≤ (C₀ * Real.exp (M * |t|)) * (C₁ * Real.exp |t|) * Real.exp (-(t ^ 2 / 2)) := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
          exact mul_le_mul hpow hlog (norm_nonneg _) (by positivity)
    _ = (C₀ * C₁) * (Real.exp (M * |t|) * Real.exp |t| * Real.exp (-(t ^ 2 / 2))) := by ring
    _ = (C₀ * C₁) * Real.exp ((M + 1) * |t| - t ^ 2 / 2) := by rw [hrexp]
    _ ≤ (C₀ * C₁) * Real.exp ((M + 1) ^ 2 - 1 / 4 * t ^ 2) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hquad) (by positivity)
    _ = (C₀ * C₁ * Real.exp ((M + 1) ^ 2)) * Real.exp (-(1 / 4 : ℝ) * t ^ 2) := by
          rw [sub_eq_add_neg, show -((1 / 4 : ℝ) * t ^ 2) = -(1 / 4 : ℝ) * t ^ 2 by ring,
            Real.exp_add]
          ring

private lemma differentiable_integral_cpow_mul_gaussian {lam : ℂ} (hlam : 0 < lam.re) :
    Differentiable ℂ (fun ν : ℂ ↦
      ∫ t : ℝ, (lam + (t : ℂ) * Complex.I) ^ ν * Complex.exp (-((t : ℂ) ^ 2) / 2)) := by
  intro ν₀
  set K : ℝ := max ((‖lam‖ + 1) ^ (‖ν₀‖ + 1)) (max 1 (lam.re ^ (-(‖ν₀‖ + 1)))) *
      Real.exp (Real.pi * (‖ν₀‖ + 1)) *
    (|Real.log (lam.re)| + |Real.log (‖lam‖ + 1)| + Real.pi + 1) *
      Real.exp (((‖ν₀‖ + 1) + 1) ^ 2)
  let F : ℂ → ℝ → ℂ := fun ν t ↦
    (lam + (t : ℂ) * Complex.I) ^ ν * Complex.exp (-((t : ℂ) ^ 2) / 2)
  let F' : ℂ → ℝ → ℂ := fun ν t ↦
    (lam + (t : ℂ) * Complex.I) ^ ν * Complex.log (lam + (t : ℂ) * Complex.I) *
      Complex.exp (-((t : ℂ) ^ 2) / 2)
  have hball : Metric.ball ν₀ 1 ∈ 𝓝 ν₀ := Metric.ball_mem_nhds ν₀ zero_lt_one
  have hF_meas : ∀ᶠ ν in 𝓝 ν₀, AEStronglyMeasurable (F ν) volume :=
    Eventually.of_forall fun ν ↦
      (integrable_add_mul_I_cpow_mul_gaussian ν hlam).aestronglyMeasurable
  have hF_int : Integrable (F ν₀) volume := integrable_add_mul_I_cpow_mul_gaussian ν₀ hlam
  have hF'_meas : AEStronglyMeasurable (F' ν₀) volume := by
    have hcont : Continuous (F' ν₀) := by
      rw [continuous_iff_continuousAt]
      intro t
      have hlin : ContinuousAt (fun x : ℝ ↦ lam + (x : ℂ) * Complex.I) t := by fun_prop
      have hsl := add_mul_I_mem_slitPlane hlam t
      exact ((ContinuousAt.comp (g := fun w : ℂ ↦ w ^ ν₀)
        (f := fun x : ℝ ↦ lam + (x : ℂ) * Complex.I) (continuousAt_cpow_const hsl) hlin).mul
        (ContinuousAt.comp (g := Complex.log)
          (f := fun x : ℝ ↦ lam + (x : ℂ) * Complex.I) (continuousAt_clog hsl) hlin)).mul
        (by fun_prop)
    exact hcont.aestronglyMeasurable
  have hbound_int : Integrable (fun t : ℝ ↦ K * Real.exp (-(1 / 4 : ℝ) * t ^ 2)) volume :=
    (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 4)).const_mul _
  have hbound : ∀ᵐ t : ℝ ∂volume, ∀ ν ∈ Metric.ball ν₀ 1,
      ‖F' ν t‖ ≤ K * Real.exp (-(1 / 4 : ℝ) * t ^ 2) :=
    Eventually.of_forall fun t ν hν ↦ norm_deriv_cpow_mul_gaussian_le hlam hν t
  have hderiv : ∀ᵐ t : ℝ ∂volume, ∀ ν ∈ Metric.ball ν₀ 1,
      HasDerivAt (fun u : ℂ ↦ F u t) (F' ν t) ν := by
    filter_upwards with t ν _
    have hw_ne : lam + (t : ℂ) * Complex.I ≠ 0 :=
      Complex.slitPlane_ne_zero (add_mul_I_mem_slitPlane hlam t)
    have hcp : HasDerivAt (fun u : ℂ ↦ (lam + (t : ℂ) * Complex.I) ^ u)
        ((lam + (t : ℂ) * Complex.I) ^ ν * Complex.log (lam + (t : ℂ) * Complex.I)) ν :=
      (hasDerivAt_id ν).const_cpow (Or.inl hw_ne) |>.congr_deriv (by simp)
    exact hcp.mul_const (Complex.exp (-((t : ℂ) ^ 2) / 2))
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F' := F') hball hF_meas hF_int hF'_meas
    hbound hbound_int hderiv).2.differentiableAt

/-- **Gaussian integral representation of `Complex.parabolicCylinderD`**: for all `ν : ℂ` and
`lam : ℂ` with `0 < lam.re`,
`∫ t : ℝ, (lam + t * I) ^ ν * exp (-t^2 / 2) = √(2π) * exp (lam^2 / 4) * D_ν(lam)`. -/
theorem integral_cpow_mul_gaussian_eq_parabolicCylinderD (ν : ℂ) {lam : ℂ} (hlam : 0 < lam.re) :
    ∫ t : ℝ, (lam + (t : ℂ) * Complex.I) ^ ν * Complex.exp (-((t : ℂ) ^ 2) / 2) =
      (Real.sqrt (2 * Real.pi) : ℂ) * Complex.exp (lam ^ 2 / 4) * parabolicCylinderD ν lam := by
  let L : ℂ → ℂ := fun μ ↦
    ∫ t : ℝ, (lam + (t : ℂ) * Complex.I) ^ μ * Complex.exp (-((t : ℂ) ^ 2) / 2)
  let R : ℂ → ℂ := fun μ ↦
    (Real.sqrt (2 * Real.pi) : ℂ) * Complex.exp (lam ^ 2 / 4) * parabolicCylinderD μ lam
  have hL_an : AnalyticOnNhd ℂ L univ :=
    (differentiable_integral_cpow_mul_gaussian hlam).differentiableOn.analyticOnNhd isOpen_univ
  have hR_an : AnalyticOnNhd ℂ R univ :=
    ((differentiable_parabolicCylinderD_left lam).const_mul _).differentiableOn.analyticOnNhd
      isOpen_univ
  have hev : L =ᶠ[𝓝 (-1 : ℂ)] R := by
    refine Filter.eventually_of_mem (Metric.ball_mem_nhds (-1 : ℂ) (by norm_num : (0 : ℝ) < 1 / 2))
      fun μ hμ ↦ ?_
    have hre : μ.re < 0 := by
      have hd : ‖μ - (-1 : ℂ)‖ < 1 / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hμ
      have hre_le : μ.re + 1 ≤ ‖μ - (-1 : ℂ)‖ := by
        simpa [sub_neg_eq_add] using Complex.re_le_norm (μ - (-1 : ℂ))
      linarith
    exact integral_cpow_mul_gaussian_of_re_neg hre hlam
  exact congr_fun (hL_an.eq_of_eventuallyEq hR_an hev) ν

end Complex
