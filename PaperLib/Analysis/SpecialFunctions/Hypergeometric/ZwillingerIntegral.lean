module

public import PaperLib.Analysis.SpecialFunctions.Racah
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.Distributions.Beta

import PaperLib.Analysis.SpecialFunctions.CosinePower
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.ComplexSummation
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.ComplexTransform
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.OrdinaryHypergeometric
import TauCeti.Analysis.SpecialFunctions.Pow.Complex

/-!
# Zwillinger Trigonometric-Beta Integrals and Diagonal Vandermonde `₃F₂` Summation

This module establishes two classical hypergeometric identities and their complex and real
specializations under standard Lean axioms:

1. **Zwillinger / Gradshteyn–Ryzhik 3.665.2 trigonometric-beta integral**:
   - Complex quadratic transformation `Complex.ordinaryHypergeometric_quadratic_transform` on
     `‖z‖ < 1 / 9`, via Gauss's ODE and analytic uniqueness at `0`.
   - `Complex.integral_sin_rpow_div_one_add_two_mul_cos_add_sq` (`0 < μ.re`, `‖a‖ < 1`),
     `Real.integral_sin_rpow_div_one_add_two_mul_cos_add_sq` (`0 < μ`, `|a| < 1`), and
     `Real.integral_inv_one_add_two_mul_cos_add_sq_rpow` (`μ = 1 / 2`).
2. **Diagonal Vandermonde summation of `₂F₁` series into `₃F₂`**:
   - `Hypergeometric.hasSum_ascPochhammer_sq_mul_ordinaryHypergeometric_eq_three_two` over
     `[RCLike 𝕂]` (`‖x‖ < 1 / 4`), with real and Gamma specializations.
3. **Non-vacuity and sharpness witnesses**: exact Poisson-kernel evaluation `π / (1 - a ^ 2)` at
   `m = 1`, divergence at `(m, a) = (1, -1)`, exact `a = -1, x = 1 / 8` evaluation `9 / 8`, and
   boundary divergence at `a = 2, x = 1 / 4`.
-/

public section

noncomputable section

open Filter Finset MeasureTheory Polynomial Set
open scoped Asymptotics Nat Topology

section Helpers

private lemma ofReal_sq_cpow {r : ℝ} (hr : 0 < r) (z : ℂ) :
    ((r ^ 2 : ℝ) : ℂ) ^ z = (r : ℂ) ^ (2 * z) := by
  simpa [Real.rpow_two] using (Complex.cpow_mul_ofReal_nonneg hr.le (2 : ℝ) z).symm

private lemma ascPochhammer_eval_two_mul (k : ℕ) (m : ℂ) :
    (ascPochhammer ℂ (2 * k)).eval m =
      (4 : ℂ) ^ k * (ascPochhammer ℂ k).eval (m / 2) *
        (ascPochhammer ℂ k).eval ((m + 1) / 2) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by omega, ascPochhammer_succ_eval,
      ascPochhammer_succ_eval, ih, ascPochhammer_succ_eval, ascPochhammer_succ_eval, pow_succ]
    push_cast; ring

private lemma factorial_two_mul_complex (k : ℕ) :
    ((2 * k)! : ℂ) = (4 : ℂ) ^ k * (k ! : ℂ) * (ascPochhammer ℂ k).eval (1 / 2) := by
  have h := ascPochhammer_eval_two_mul k 1
  rw [ascPochhammer_eval_one, show (1 + 1 : ℂ) / 2 = 1 by norm_num, ascPochhammer_eval_one] at h
  linear_combination h

private lemma ascPochhammer_eval_add_nat_ring {R : Type*} [CommSemiring R] (m n : ℕ) (a : R) :
    (ascPochhammer R (m + n)).eval a =
      (ascPochhammer R m).eval a * (ascPochhammer R n).eval (a + m) := by
  have h1 : (X + (m : R[X])) = (X + (m : ℕ[X])).map (algebraMap ℕ R) := by simp
  rw [← ascPochhammer_mul, eval_mul, h1, ascPochhammer_eval_comp]; simp

private lemma ascPochhammer_eval_two_ring {R : Type*} [CommSemiring R] (n : ℕ) :
    (ascPochhammer R n).eval 2 = ((n + 1)! : R) := by
  induction n with
  | zero => simp
  | succ k ih => rw [ascPochhammer_succ_eval, ih, Nat.factorial_succ (k + 1)]; push_cast; ring

private lemma ascPochhammer_eval_three_ring {R : Type*} [CommSemiring R] (n : ℕ) :
    (2 : R) * (ascPochhammer R n).eval 3 = ((n + 2)! : R) := by
  induction n with
  | zero => norm_num [Nat.factorial_succ]
  | succ k ih =>
    rw [ascPochhammer_succ_eval, ← mul_assoc, ih, Nat.factorial_succ (k + 2)]
    push_cast; ring

private lemma choose_two_mul_add_two_mul_factorial {K : Type*} [Field K] [CharZero K] (N : ℕ) :
    ((2 * N + 2).choose (N + 1) : K) * ((N + 1)! : K) =
      2 * (4 : K) ^ N * (ascPochhammer K N).eval (3 / 2) := by
  induction N with
  | zero => norm_num [Nat.choose]
  | succ N ih =>
    have h1 := Nat.choose_mul_factorial_mul_factorial (n := 2 * N + 4) (k := N + 2) (by omega)
    have h2 := Nat.choose_mul_factorial_mul_factorial (n := 2 * N + 2) (k := N + 1) (by omega)
    rw [show 2 * N + 4 - (N + 2) = N + 2 by omega] at h1
    rw [show 2 * N + 2 - (N + 1) = N + 1 by omega] at h2
    have hnat : (((N + 2) * (2 * N + 4).choose (N + 2) : ℕ) : K) =
        ((2 * (2 * N + 3) * (2 * N + 2).choose (N + 1) : ℕ) : K) := by
      congr 1; apply Nat.mul_right_cancel (by positivity : 0 < (N + 2) * (N + 1)! * (N + 1)!)
      have h12 : (N + 2)! = (N + 2) * (N + 1)! := Nat.factorial_succ (N + 1)
      have h24 : (2 * N + 4)! = (2 * N + 4) * (2 * N + 3) * (2 * N + 2)! := by
        rw [Nat.factorial_succ (2 * N + 3), Nat.factorial_succ (2 * N + 2)]; ring
      calc (N + 2) * (2 * N + 4).choose (N + 2) * ((N + 2) * (N + 1)! * (N + 1)!)
          = (2 * N + 4).choose (N + 2) * (N + 2)! * (N + 2)! := by rw [h12]; ring
        _ = (2 * N + 4)! := h1
        _ = (2 * N + 4) * (2 * N + 3) *
              ((2 * N + 2).choose (N + 1) * (N + 1)! * (N + 1)!) := by rw [h24, h2]
        _ = 2 * (2 * N + 3) * (2 * N + 2).choose (N + 1) *
              ((N + 2) * (N + 1)! * (N + 1)!) := by ring
    push_cast at hnat
    rw [show 2 * (N + 1) + 2 = 2 * N + 4 by omega, show (N + 1) + 1 = N + 2 by omega,
      Nat.factorial_succ (N + 1), Nat.cast_mul, ascPochhammer_succ_eval, pow_succ]
    push_cast; linear_combination ((N + 1)! : K) * hnat + 4 * ((3 / 2 : K) + N) * ih

private lemma vandermonde_factorial_sum {K : Type*} [Field K] [CharZero K] (N : ℕ) :
    ∑ n ∈ range (N + 1),
        ((n ! : K) * ((n + 1)! : K) * ((N - n)! : K) * ((N - n + 1)! : K))⁻¹ =
      ((2 * N + 2).choose (N + 1) : K) / ((N ! : K) * ((N + 2)! : K)) := by
  have hne : ∀ m : ℕ, (m ! : K) ≠ 0 := fun m ↦ Nat.cast_ne_zero.mpr m.factorial_ne_zero
  rw [eq_div_iff (mul_ne_zero (hne N) (hne (N + 2))), sum_mul]
  have hterm : ∀ n ∈ range (N + 1),
      ((n ! : K) * ((n + 1)! : K) * ((N - n)! : K) * ((N - n + 1)! : K))⁻¹ *
        ((N ! : K) * ((N + 2)! : K)) =
      ((N.choose (N - n) * (N + 2).choose (n + 1) : ℕ) : K) := fun n hn ↦ by
    have hnN : n ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
    have h1 : ((N.choose n * n ! * (N - n)! : ℕ) : K) = (N ! : K) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hnN
    have h2 : (((N + 2).choose (n + 1) * (n + 1)! * (N - n + 1)! : ℕ) : K) = ((N + 2)! : K) := by
      have hc := Nat.choose_mul_factorial_mul_factorial (n := N + 2) (k := n + 1) (by omega)
      rw [show N + 2 - (n + 1) = N - n + 1 by omega] at hc; exact_mod_cast hc
    push_cast at h1 h2; rw [Nat.choose_symm hnN, Nat.cast_mul, ← h1, ← h2]
    field_simp [hne n, hne (n + 1), hne (N - n), hne (N - n + 1)]
  rw [sum_congr rfl hterm, ← Nat.cast_sum]; congr 1
  have hv := Nat.add_choose_eq N (N + 2) (N + 1)
  rw [show N + (N + 2) = 2 * N + 2 by omega,
    Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ N.choose i * (N + 2).choose j) (N + 1),
    sum_range_succ, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self N), zero_mul, add_zero,
    ← sum_range_reflect (fun j ↦ N.choose j * (N + 2).choose (N + 1 - j)) (N + 1)] at hv
  rw [hv]; refine sum_congr rfl fun n hn ↦ ?_
  have hnN : n ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
  rw [Nat.add_succ_sub_one, add_zero, show N + 1 - (N - n) = n + 1 by omega]

end Helpers

/-! ### 1. Complex Zwillinger Integral and Gauss Quadratic Transformation -/

namespace Complex

private lemma re_one_add_cexp_pos {a : ℂ} (ha : ‖a‖ < 1) (θ : ℝ) :
    0 < (1 + a * exp (θ * I)).re := by
  have hnorm : ‖a * exp (θ * I)‖ = ‖a‖ := by rw [norm_mul, norm_exp_ofReal_mul_I, mul_one]
  have hre : -‖a‖ ≤ (a * exp (θ * I)).re := by
    linarith [neg_abs_le (a * exp (θ * I)).re, abs_re_le_norm (a * exp (θ * I)), hnorm]
  simp only [add_re, one_re]; linarith

private lemma one_add_two_mul_cos_add_sq_eq_prod (a : ℂ) (x : ℝ) :
    1 + 2 * a * (Real.cos x : ℂ) + a ^ 2 =
      (1 + a * exp (x * I)) * (1 + a * exp ((-x : ℝ) * I)) := by
  have hcos : exp (x * I) + exp ((-x : ℝ) * I) = 2 * (Real.cos x : ℂ) := by
    rw [ofReal_cos, cos, ofReal_neg, neg_mul]; ring
  have hexp : exp (x * I) * exp ((-x : ℝ) * I) = 1 := by rw [← exp_add, ofReal_neg]; simp
  linear_combination -a * hcos - a ^ 2 * hexp

private lemma slitPlane_one_add_two_mul_cos_add_sq {a : ℂ} (ha : ‖a‖ < 1) (x : ℝ) :
    1 + 2 * a * (Real.cos x : ℂ) + a ^ 2 ∈ slitPlane := by
  rw [one_add_two_mul_cos_add_sq_eq_prod]
  set u := 1 + a * exp (x * I); set v := 1 + a * exp ((-x : ℝ) * I)
  have hu := re_one_add_cexp_pos ha x; have hv := re_one_add_cexp_pos ha (-x)
  by_contra hnot; rw [mem_slitPlane_iff, not_or, not_lt, not_ne_iff] at hnot
  rcases hnot with ⟨hre, him⟩; simp only [mul_re, mul_im] at hre him
  have hid : u.re ^ 2 * v.re ^ 2 + (u.re * v.im) ^ 2 =
      (u.re * v.re) * (u.re * v.re - u.im * v.im) +
        (u.re * v.im) * (u.re * v.im + u.im * v.re) := by ring
  have hle : u.re ^ 2 * v.re ^ 2 + (u.re * v.im) ^ 2 ≤ 0 := by
    rw [hid, him, mul_zero, add_zero]
    exact mul_nonpos_of_nonneg_of_nonpos (mul_pos hu hv).le hre
  linarith [show (0 : ℝ) < u.re ^ 2 * v.re ^ 2 + (u.re * v.im) ^ 2 by positivity]

private lemma norm_one_add_two_mul_cos_add_sq_bounds {a : ℂ} {r : ℝ} (har : ‖a‖ ≤ r)
    (hr1 : r < 1) (x : ℝ) :
    (1 - r) ^ 2 ≤ ‖1 + 2 * a * (Real.cos x : ℂ) + a ^ 2‖ ∧
      ‖1 + 2 * a * (Real.cos x : ℂ) + a ^ 2‖ ≤ 4 := by
  have hfac : ∀ θ : ℝ, 1 - r ≤ ‖1 + a * exp (θ * I)‖ := fun θ ↦ by
    have hsub := norm_sub_norm_le (1 : ℂ) (-(a * exp (θ * I)))
    rw [norm_one, sub_neg_eq_add, norm_neg, norm_mul, norm_exp_ofReal_mul_I, mul_one] at hsub
    linarith
  refine ⟨?_, ?_⟩
  · rw [one_add_two_mul_cos_add_sq_eq_prod, norm_mul, sq]
    exact mul_le_mul (hfac x) (hfac (-x)) (by linarith) (norm_nonneg _)
  · have ha1 : ‖a‖ ≤ 1 := har.trans hr1.le
    calc ‖1 + 2 * a * (Real.cos x : ℂ) + a ^ 2‖
        ≤ (‖(1 : ℂ)‖ + ‖2 * a * (Real.cos x : ℂ)‖) + ‖a ^ 2‖ := by grw [norm_add_le, norm_add_le]
      _ ≤ (1 + 2 * 1 * 1) + 1 ^ 2 := by
          rw [norm_one, norm_mul, norm_mul, norm_pow, show ‖(2 : ℂ)‖ = 2 by norm_num, norm_real,
            Real.norm_eq_abs]; gcongr; exact Real.abs_cos_le_one x
      _ = 4 := by norm_num

private lemma norm_cpow_bounded_of_bounds {z w : ℂ} {c C : ℝ} (hc : 0 < c) (hcz : c ≤ ‖z‖)
    (hzC : ‖z‖ ≤ C) :
    ‖z ^ w‖ ≤ max (c ^ w.re) (C ^ w.re) * Real.exp (Real.pi * |w.im|) := by
  have hrpow : ‖z‖ ^ w.re ≤ max (c ^ w.re) (C ^ w.re) := by
    by_cases hw : 0 ≤ w.re
    · exact (Real.rpow_le_rpow (norm_nonneg z) hzC hw).trans (le_max_right _ _)
    · exact (Real.rpow_le_rpow_of_nonpos hc hcz (le_of_not_ge hw)).trans (le_max_left _ _)
  have hexp : (Real.exp (arg z * w.im))⁻¹ ≤ Real.exp (Real.pi * |w.im|) := by
    rw [← Real.exp_neg, Real.exp_le_exp]
    calc -(arg z * w.im) ≤ |arg z * w.im| := neg_le_abs _
      _ = |arg z| * |w.im| := abs_mul _ _
      _ ≤ Real.pi * |w.im| := mul_le_mul_of_nonneg_right (abs_arg_le_pi z) (abs_nonneg w.im)
  calc ‖z ^ w‖ ≤ ‖z‖ ^ w.re / Real.exp (arg z * w.im) := norm_cpow_le z w
    _ = ‖z‖ ^ w.re * (Real.exp (arg z * w.im))⁻¹ := div_eq_mul_inv _ _
    _ ≤ max (c ^ w.re) (C ^ w.re) * Real.exp (Real.pi * |w.im|) := by gcongr

private lemma intervalIntegrable_sin_rpow_real {α : ℝ} (hα : -1 < α) :
    IntervalIntegrable (fun x : ℝ ↦ Real.sin x ^ α) volume 0 Real.pi := by
  have hcos := (Real.intervalIntegrable_cos_rpow hα
    ⟨le_rfl, by linarith [Real.pi_pos]⟩ ⟨by linarith [Real.pi_pos], le_rfl⟩).comp_sub_right
    (Real.pi / 2)
  rw [show -Real.pi / 2 + Real.pi / 2 = (0 : ℝ) by ring,
    show Real.pi / 2 + Real.pi / 2 = Real.pi by ring] at hcos
  exact hcos.congr fun x _ ↦ by rw [Real.cos_sub_pi_div_two]

private lemma integrableOn_Ioo_sin_rpow_real {α : ℝ} (hα : -1 < α) :
    IntegrableOn (fun x : ℝ ↦ Real.sin x ^ α) (Set.Ioo 0 Real.pi) volume :=
  (intervalIntegrable_iff_integrableOn_Ioo_of_le Real.pi_pos.le).mp
    (intervalIntegrable_sin_rpow_real hα)

/-- **Interval integrability of the Zwillinger trigonometric-beta integrand** on `[0, π]` for
`0 < μ.re`, `m : ℂ`, and `‖a‖ < 1`. -/
theorem intervalIntegrable_sin_rpow_mul_one_add_two_mul_cos_add_sq {μ : ℂ} (m : ℂ) {a : ℂ}
    (hμ : 0 < μ.re) (ha : ‖a‖ < 1) :
    IntervalIntegrable (fun x : ℝ ↦ (Real.sin x : ℂ) ^ (2 * μ - 1) *
        (1 + 2 * a * (Real.cos x : ℂ) + a ^ 2) ^ (-m)) volume 0 Real.pi := by
  let f : ℝ → ℂ := fun x ↦
    (Real.sin x : ℂ) ^ (2 * μ - 1) * (1 + 2 * a * (Real.cos x : ℂ) + a ^ 2) ^ (-m)
  have hf_cont : ContinuousOn f (Set.Ioo 0 Real.pi) := fun x hx ↦
    (((continuous_ofReal.comp Real.continuous_sin).continuousAt.cpow continuousAt_const
      (ofReal_mem_slitPlane.mpr (Real.sin_pos_of_pos_of_lt_pi hx.1 hx.2))).mul
      (((continuousAt_const.add (continuousAt_const.mul
        (continuous_ofReal.comp Real.continuous_cos).continuousAt)).add continuousAt_const).cpow
        continuousAt_const (slitPlane_one_add_two_mul_cos_add_sq ha x))).continuousWithinAt
  have h1a : 0 < (1 - ‖a‖) ^ 2 := sq_pos_of_pos (sub_pos.mpr ha)
  let C : ℝ := max (((1 - ‖a‖) ^ 2) ^ (-m).re) ((4 : ℝ) ^ (-m).re) *
    Real.exp (Real.pi * |(-m).im|)
  have hbound : ∀ᵐ x ∂(volume.restrict (Set.Ioo 0 Real.pi)),
      ‖f x‖ ≤ C * Real.sin x ^ (2 * μ.re - 1) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have hsin_pos : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi hx.1 hx.2
    have hb := norm_one_add_two_mul_cos_add_sq_bounds le_rfl ha x
    have hcp := norm_cpow_bounded_of_bounds (w := -m) h1a hb.1 hb.2
    dsimp only [f]
    rw [norm_mul, norm_cpow_eq_rpow_re_of_pos hsin_pos, sub_re, mul_re,
      show (2 : ℂ).re = 2 by rfl, show (2 : ℂ).im = 0 by rfl, zero_mul, sub_zero, one_re,
      mul_comm C]
    exact mul_le_mul_of_nonneg_left hcp (Real.rpow_nonneg hsin_pos.le _)
  exact (intervalIntegrable_iff_integrableOn_Ioo_of_le Real.pi_pos.le).mpr
    (((integrableOn_Ioo_sin_rpow_real (by linarith)).const_mul C).mono'
      (hf_cont.aestronglyMeasurable measurableSet_Ioo) hbound)

private lemma intervalIntegrable_sin_rpow_mul_cos_pow {μ : ℂ} (hμ : 0 < μ.re) (n : ℕ) :
    IntervalIntegrable (fun x : ℝ ↦ (Real.sin x : ℂ) ^ (2 * μ - 1) * (Real.cos x : ℂ) ^ n)
      volume 0 Real.pi := by
  have hsin : IntervalIntegrable (fun x ↦ (Real.sin x : ℂ) ^ (2 * μ - 1)) volume 0 Real.pi := by
    simpa only [neg_zero, cpow_zero, mul_one] using
      intervalIntegrable_sin_rpow_mul_one_add_two_mul_cos_add_sq (0 : ℂ) hμ (a := 0) (by simp)
  exact hsin.mul_continuousOn ((continuous_ofReal.comp Real.continuous_cos).pow n).continuousOn

private lemma integral_sin_rpow_mul_cos_pow_odd (μ : ℂ) (k : ℕ) :
    ∫ x in (0 : ℝ)..Real.pi, (Real.sin x : ℂ) ^ (2 * μ - 1) * (Real.cos x : ℂ) ^ (2 * k + 1) =
      0 := by
  let f : ℝ → ℂ := fun x ↦ (Real.sin x : ℂ) ^ (2 * μ - 1) * (Real.cos x : ℂ) ^ (2 * k + 1)
  have hcomp := intervalIntegral.integral_comp_sub_left f Real.pi (a := (0 : ℝ)) (b := Real.pi)
  rw [sub_self, sub_zero, show (fun x : ℝ ↦ f (Real.pi - x)) = fun x : ℝ ↦ -f x from
    funext fun x ↦ by
      dsimp only [f]
      rw [Real.sin_pi_sub, Real.cos_pi_sub, ofReal_neg, Odd.neg_pow ⟨k, rfl⟩, mul_neg],
    intervalIntegral.integral_neg] at hcomp
  exact (mul_eq_zero.mp (by linear_combination hcomp.symm : (2 : ℂ) * _ = 0)).resolve_left
    (by norm_num)

private lemma image_sin_sq_Ioo_zero_pi_div_two :
    (fun x : ℝ ↦ Real.sin x ^ 2) '' Set.Ioo 0 (Real.pi / 2) = Set.Ioo 0 1 := by
  ext y; refine ⟨?_, ?_⟩
  · rintro ⟨x, hx, rfl⟩
    have hs0 := Real.sin_pos_of_pos_of_lt_pi hx.1 (by linarith [hx.2, Real.pi_pos])
    have hs1 : Real.sin x < 1 := by
      simpa [Real.sin_pi_div_two] using Real.strictMonoOn_sin
        ⟨by linarith [hx.1, Real.pi_pos], by linarith [hx.2, Real.pi_pos]⟩
        ⟨by linarith [Real.pi_pos], le_rfl⟩ hx.2
    exact ⟨sq_pos_of_pos hs0, by nlinarith⟩
  · intro hy
    refine ⟨Real.arcsin (Real.sqrt y), ⟨Real.arcsin_pos.mpr (Real.sqrt_pos.mpr hy.1), ?_⟩, ?_⟩
    · rw [← Real.arcsin_one]
      exact Real.strictMonoOn_arcsin
        ⟨by linarith [Real.sqrt_nonneg y], Real.sqrt_le_one.mpr hy.2.le⟩
        ⟨by norm_num, le_rfl⟩ (by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt hy.1.le hy.2)
    · dsimp only; rw [Real.sin_arcsin (by linarith [Real.sqrt_nonneg y])
        (Real.sqrt_le_one.mpr hy.2.le), Real.sq_sqrt hy.1.le]

private lemma integral_sin_rpow_mul_cos_pow_even {μ : ℂ} (hμ : 0 < μ.re) (k : ℕ) :
    ∫ x in (0 : ℝ)..Real.pi, (Real.sin x : ℂ) ^ (2 * μ - 1) * (Real.cos x : ℂ) ^ (2 * k) =
      betaIntegral μ ((k : ℂ) + 1 / 2) := by
  let f : ℝ → ℂ := fun x ↦ (Real.sin x : ℂ) ^ (2 * μ - 1) * (Real.cos x : ℂ) ^ (2 * k)
  have hint := intervalIntegrable_sin_rpow_mul_cos_pow hμ (2 * k)
  have hpi2 : Real.pi / 2 ∈ Set.uIcc (0 : ℝ) Real.pi := by
    rw [Set.uIcc_of_le Real.pi_pos.le]; constructor <;> linarith [Real.pi_pos]
  have hsym : (∫ x in (Real.pi / 2)..Real.pi, f x) = ∫ x in (0 : ℝ)..(Real.pi / 2), f x := by
    have hcomp := intervalIntegral.integral_comp_sub_left f Real.pi (a := 0) (b := Real.pi / 2)
    rw [sub_zero, show Real.pi - Real.pi / 2 = Real.pi / 2 by ring,
      show (fun x : ℝ ↦ f (Real.pi - x)) = f from funext fun x ↦ by
        dsimp only [f]
        rw [Real.sin_pi_sub, Real.cos_pi_sub, ofReal_neg, Even.neg_pow ⟨k, two_mul k⟩]] at hcomp
    exact hcomp.symm
  have hsplit : (∫ x in (0 : ℝ)..Real.pi, f x) = 2 * ∫ x in (0 : ℝ)..(Real.pi / 2), f x := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hint.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc hpi2))
      (hint.mono_set (Set.uIcc_subset_uIcc hpi2 Set.right_mem_uIcc)), hsym]; ring
  have hinj : Set.InjOn (fun x : ℝ ↦ Real.sin x ^ 2) (Set.Ioo 0 (Real.pi / 2)) :=
    fun x hx y hy hxy ↦ by
      have hx_nn := (Real.sin_pos_of_pos_of_lt_pi hx.1 (by linarith [hx.2, Real.pi_pos])).le
      have hy_nn := (Real.sin_pos_of_pos_of_lt_pi hy.1 (by linarith [hy.2, Real.pi_pos])).le
      exact Real.strictMonoOn_sin.injOn ⟨by linarith [hx.1, Real.pi_pos], hx.2.le⟩
        ⟨by linarith [hy.1, Real.pi_pos], hy.2.le⟩ (by nlinarith)
  have hderiv : ∀ x ∈ Set.Ioo 0 (Real.pi / 2),
      HasDerivWithinAt (fun t : ℝ ↦ Real.sin t ^ 2) (2 * Real.sin x * Real.cos x)
        (Set.Ioo 0 (Real.pi / 2)) x := fun x _ ↦
    ((Real.hasDerivAt_sin x).pow 2).congr_deriv (by ring) |>.hasDerivWithinAt
  have himg := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hderiv hinj
    (fun u : ℝ ↦ (u : ℂ) ^ (μ - 1) * (1 - (u : ℂ)) ^ (((k : ℂ) + 1 / 2) - 1))
  rw [image_sin_sq_Ioo_zero_pi_div_two] at himg
  have hL : (∫ x in Set.Ioo 0 (Real.pi / 2), |2 * Real.sin x * Real.cos x| •
      (((Real.sin x ^ 2 : ℝ) : ℂ) ^ (μ - 1) *
        (1 - ((Real.sin x ^ 2 : ℝ) : ℂ)) ^ (((k : ℂ) + 1 / 2) - 1))) =
      2 * ∫ x in (0 : ℝ)..(Real.pi / 2), f x := by
    rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
      integral_Ioc_eq_integral_Ioo, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
    have hs := Real.sin_pos_of_pos_of_lt_pi hx.1 (by linarith [hx.2, Real.pi_pos])
    have hc := Real.cos_pos_of_mem_Ioo ⟨by linarith [hx.1, Real.pi_pos], hx.2⟩
    have h1s : (1 : ℂ) - ((Real.sin x ^ 2 : ℝ) : ℂ) = ((Real.cos x ^ 2 : ℝ) : ℂ) := by
      rw [← ofReal_one, ← ofReal_sub, Real.cos_sq']
    have hpow1 : (Real.sin x : ℂ) * (Real.sin x : ℂ) ^ (2 * (μ - 1)) =
        (Real.sin x : ℂ) ^ (2 * μ - 1) := by
      conv_lhs => arg 1; rw [← cpow_one (Real.sin x : ℂ)]
      rw [← cpow_add _ _ (ofReal_ne_zero.mpr hs.ne')]; congr 1; ring
    have hpow2 : (Real.cos x : ℂ) * (Real.cos x : ℂ) ^ (2 * (((k : ℂ) + 1 / 2) - 1)) =
        (Real.cos x : ℂ) ^ (2 * k) := by
      conv_lhs => arg 1; rw [← cpow_one (Real.cos x : ℂ)]
      rw [← cpow_add _ _ (ofReal_ne_zero.mpr hc.ne'),
        show (1 : ℂ) + 2 * (((k : ℂ) + 1 / 2) - 1) = ((2 * k : ℕ) : ℂ) by push_cast; ring,
        cpow_natCast]
    rw [real_smul, abs_of_pos (by positivity), ofReal_sq_cpow hs, h1s, ofReal_sq_cpow hc,
      ofReal_mul, ofReal_mul, ofReal_ofNat]
    dsimp only [f]
    linear_combination 2 * ((Real.cos x : ℂ) * (Real.cos x : ℂ) ^ (2 * (((k : ℂ) + 1 / 2) - 1)) *
      hpow1 + (Real.sin x : ℂ) ^ (2 * μ - 1) * hpow2)
  rw [hL] at himg
  rw [hsplit, ← himg, betaIntegral, intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo]

private lemma integral_sin_rpow_div_one_add_two_mul_cos_add_sq_small {μ : ℂ} (m : ℂ) {a : ℂ}
    (hμ : 0 < μ.re) (ha : ‖a‖ < 1 / 4) :
    ∫ x in (0 : ℝ)..Real.pi, (Real.sin x : ℂ) ^ (2 * μ - 1) *
        (1 + 2 * a * (Real.cos x : ℂ) + a ^ 2) ^ (-m) =
      betaIntegral μ (1 / 2) * (1 + a ^ 2) ^ (-m) *
        ordinaryHypergeometric (m / 2) ((m + 1) / 2) (μ + 1 / 2)
          (4 * a ^ 2 / (1 + a ^ 2) ^ 2) := by
  have h1a_re : 0 < (1 + a ^ 2).re := by
    have hnorm : ‖a ^ 2‖ < 1 / 16 := by rw [norm_pow]; nlinarith [norm_nonneg a]
    simp only [add_re, one_re]; linarith [neg_abs_le (a ^ 2).re, abs_re_le_norm (a ^ 2)]
  have h1a_ne : 1 + a ^ 2 ≠ 0 := fun h ↦ by rw [h, zero_re] at h1a_re; exact lt_irrefl 0 h1a_re
  have h1a_norm : 15 / 16 < ‖1 + a ^ 2‖ := by
    have hsub := norm_sub_norm_le (1 : ℂ) (-a ^ 2)
    rw [norm_one, sub_neg_eq_add, norm_neg, norm_pow] at hsub; nlinarith [norm_nonneg a]
  let w : ℂ := -2 * a / (1 + a ^ 2)
  have hw1 : ‖w‖ < 1 := by
    have h2 : ‖w‖ < 8 / 15 := by
      dsimp only [w]; rw [norm_div, norm_mul, norm_neg, show ‖(2 : ℂ)‖ = 2 by norm_num]
      calc 2 * ‖a‖ / ‖1 + a ^ 2‖ < 2 * (1 / 4) / ‖1 + a ^ 2‖ := by gcongr
        _ ≤ 2 * (1 / 4) / (15 / 16) := by gcongr
        _ = 8 / 15 := by norm_num
    linarith
  have hwsq : ‖4 * a ^ 2 / (1 + a ^ 2) ^ 2‖ < 1 := by
    rw [show 4 * a ^ 2 / (1 + a ^ 2) ^ 2 = w ^ 2 by dsimp only [w]; field_simp [h1a_ne]; ring,
      norm_pow]
    nlinarith [norm_nonneg w]
  let F : ℕ → ℝ → ℂ := fun n x ↦
    ((1 + a ^ 2) ^ (-m) * ((ascPochhammer ℂ n).eval m / (n ! : ℂ) * w ^ n)) *
      ((Real.sin x : ℂ) ^ (2 * μ - 1) * (Real.cos x : ℂ) ^ n)
  have hF_int : ∀ n : ℕ, Integrable (F n) (volume.restrict (Set.Ioo 0 Real.pi)) := fun n ↦
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le Real.pi_pos.le).mp
      (intervalIntegrable_sin_rpow_mul_cos_pow hμ n)).const_mul _
  have hreal_sin := integrableOn_Ioo_sin_rpow_real (α := 2 * μ.re - 1) (by linarith)
  have hcoeff_sum : Summable (fun n : ℕ ↦
      ‖(ascPochhammer ℂ n).eval m / (n ! : ℂ)‖ * ‖w‖ ^ n) := by
    have hmem : w ∈ Metric.eball (0 : ℂ) (ordinaryHypergeometricSeries ℂ m 1 1).radius :=
      Metric.eball_subset_eball (TauCeti.one_le_radius_ordinaryHypergeometricSeries ℂ m 1 1)
        (by
          rw [Metric.mem_eball, edist_dist, dist_zero_right]
          exact ENNReal.ofReal_lt_one.mpr hw1)
    refine ((ordinaryHypergeometricSeries ℂ m 1 1).summable_norm_apply hmem).congr fun n ↦ ?_
    have hn_ne : (n ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
    rw [ordinaryHypergeometricSeries_apply_eq, smul_eq_mul, ascPochhammer_eval_one, norm_mul,
      norm_pow]
    congr 2; field_simp [hn_ne]
  have hF_sum : Summable (fun n : ℕ ↦ ∫ x in Set.Ioo 0 Real.pi, ‖F n x‖) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      ((hcoeff_sum.mul_left ‖(1 + a ^ 2) ^ (-m)‖).mul_right
        (∫ x in Set.Ioo 0 Real.pi, Real.sin x ^ (2 * μ.re - 1)))
    have hle : ∀ x ∈ Set.Ioo 0 Real.pi, ‖F n x‖ ≤ (‖(1 + a ^ 2) ^ (-m)‖ *
        (‖(ascPochhammer ℂ n).eval m / (n ! : ℂ)‖ * ‖w‖ ^ n)) *
          Real.sin x ^ (2 * μ.re - 1) := fun x hx ↦ by
      have hsin_pos := Real.sin_pos_of_pos_of_lt_pi hx.1 hx.2
      have hcos_le : ‖(Real.cos x : ℂ)‖ ^ n ≤ 1 := by
        rw [norm_real, Real.norm_eq_abs]; exact pow_le_one₀ (abs_nonneg _) (Real.abs_cos_le_one x)
      dsimp only [F]; simp only [norm_mul, norm_pow, norm_cpow_eq_rpow_re_of_pos hsin_pos,
        sub_re, mul_re, show (2 : ℂ).re = 2 by rfl, show (2 : ℂ).im = 0 by rfl, zero_mul,
        sub_zero, one_re]
      calc _ ≤ ‖(1 + a ^ 2) ^ (-m)‖ * (‖(ascPochhammer ℂ n).eval m / (n ! : ℂ)‖ * ‖w‖ ^ n) *
            (Real.sin x ^ (2 * μ.re - 1) * 1) := by gcongr
        _ = _ := by ring
    exact (setIntegral_mono_on (hF_int n).norm (hreal_sin.const_mul _)
      measurableSet_Ioo hle).trans_eq (integral_const_mul _ _)
  have htsum := hasSum_integral_of_summable_integral_norm hF_int hF_sum
  have hpt : ∀ x ∈ Set.Ioo 0 Real.pi, (∑' n : ℕ, F n x) =
      (Real.sin x : ℂ) ^ (2 * μ - 1) * (1 + 2 * a * (Real.cos x : ℂ) + a ^ 2) ^ (-m) := by
    intro x _
    have hwx : ‖w * (Real.cos x : ℂ)‖ < 1 := by
      rw [norm_mul, norm_real, Real.norm_eq_abs]
      exact (mul_le_of_le_one_right (norm_nonneg w) (Real.abs_cos_le_one x)).trans_lt hw1
    have hre_wx : 0 < (1 - w * (Real.cos x : ℂ)).re := by
      simp only [sub_re, one_re]; linarith [re_le_norm (w * (Real.cos x : ℂ))]
    have hsplit : 1 + 2 * a * (Real.cos x : ℂ) + a ^ 2 =
        (1 + a ^ 2) * (1 - w * (Real.cos x : ℂ)) := by dsimp only [w]; field_simp [h1a_ne]; ring
    have hs := (hasSum_one_sub_cpow_neg m hwx).mul_left
      ((Real.sin x : ℂ) ^ (2 * μ - 1) * (1 + a ^ 2) ^ (-m))
    rw [hsplit, TauCeti.mul_cpow_of_re_pos h1a_re hre_wx, ← mul_assoc]
    exact (hs.congr_fun fun n ↦ by dsimp only [F]; rw [mul_pow]; ring).tsum_eq
  rw [show (∫ x in Set.Ioo 0 Real.pi, ∑' n : ℕ, F n x) = ∫ x in (0 : ℝ)..Real.pi,
      (Real.sin x : ℂ) ^ (2 * μ - 1) * (1 + 2 * a * (Real.cos x : ℂ) + a ^ 2) ^ (-m) by
    rw [intervalIntegral.integral_of_le Real.pi_pos.le, integral_Ioc_eq_integral_Ioo]
    exact setIntegral_congr_fun measurableSet_Ioo hpt] at htsum
  have hinj : Function.Injective (fun k : ℕ ↦ 2 * k) := fun _ _ h ↦ Nat.mul_left_cancel two_pos h
  have heven : HasSum (fun k : ℕ ↦ ∫ x in Set.Ioo 0 Real.pi, F (2 * k) x)
      (∫ x in (0 : ℝ)..Real.pi, (Real.sin x : ℂ) ^ (2 * μ - 1) *
        (1 + 2 * a * (Real.cos x : ℂ) + a ^ 2) ^ (-m)) := by
    change HasSum ((fun n : ℕ ↦ ∫ x in Set.Ioo 0 Real.pi, F n x) ∘ fun k : ℕ ↦ 2 * k) _
    rw [hinj.hasSum_iff fun n hn ↦ ?_]
    · exact htsum
    · rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · exact absurd ⟨k, two_mul k⟩ hn
      · dsimp only [F]
        rw [integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
          ← intervalIntegral.integral_of_le Real.pi_pos.le,
          integral_sin_rpow_mul_cos_pow_odd μ k, mul_zero]
  have hterm : ∀ k : ℕ, (∫ x in Set.Ioo 0 Real.pi, F (2 * k) x) =
      (betaIntegral μ (1 / 2) * (1 + a ^ 2) ^ (-m)) *
        (ordinaryHypergeometricCoefficient (m / 2) ((m + 1) / 2) (μ + 1 / 2) k *
          (4 * a ^ 2 / (1 + a ^ 2) ^ 2) ^ k) := fun k ↦ by
    have hbeta : betaIntegral μ ((k : ℂ) + 1 / 2) = betaIntegral μ (1 / 2) *
        ((ascPochhammer ℂ k).eval (1 / 2) / (ascPochhammer ℂ k).eval (μ + 1 / 2)) := by
      have hadd := betaIntegral_add_nat_left (b := (1 / 2 : ℂ)) (c := μ + 1 / 2)
        (by norm_num) (by simpa using hμ) k
      rw [add_sub_cancel_right] at hadd
      rw [betaIntegral_symm ((k : ℂ) + 1 / 2) μ, add_comm (k : ℂ) (1 / 2 : ℂ), hadd,
        betaIntegral_symm (1 / 2) μ]; ring
    have hhalf_ne : (ascPochhammer ℂ k).eval (1 / 2) ≠ 0 := by
      rw [Ne, ascPochhammer_eval_eq_zero_iff]; rintro ⟨j, _, hj⟩
      have hre := congrArg re hj; norm_num at hre; linarith [Nat.cast_nonneg (α := ℝ) j]
    have hmu_ne : (ascPochhammer ℂ k).eval (μ + 1 / 2) ≠ 0 := by
      rw [Ne, ascPochhammer_eval_eq_zero_iff]; rintro ⟨j, _, hj⟩
      have hre := congrArg re hj; simp only [natCast_re] at hre
      norm_num at hre; linarith [Nat.cast_nonneg (α := ℝ) j]
    have hw2k : w ^ (2 * k) = (4 * a ^ 2 / (1 + a ^ 2) ^ 2) ^ k := by
      rw [pow_mul]; congr 1; dsimp only [w]; field_simp [h1a_ne]; ring
    dsimp only [F]
    rw [integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le Real.pi_pos.le,
      integral_sin_rpow_mul_cos_pow_even hμ k, hbeta, hw2k, ascPochhammer_eval_two_mul,
      factorial_two_mul_complex]
    simp only [ordinaryHypergeometricCoefficient]
    field_simp [pow_ne_zero k (by norm_num : (4 : ℂ) ≠ 0),
      Nat.cast_ne_zero.mpr k.factorial_ne_zero, hhalf_ne, hmu_ne]
  exact heven.unique (((hasSum_ordinaryHypergeometric (m / 2) ((m + 1) / 2) (μ + 1 / 2) hwsq
    ).mul_left (betaIntegral μ (1 / 2) * (1 + a ^ 2) ^ (-m))).congr_fun fun k ↦ hterm k)

private lemma iteratedDeriv_id_mul_zero {g : ℂ → ℂ} (hg : AnalyticAt ℂ g 0) :
    ∀ n : ℕ, iteratedDeriv n (fun z : ℂ ↦ z * g z) 0 =
      if n = 0 then 0 else (n : ℂ) * iteratedDeriv (n - 1) g 0
  | 0 => by simp
  | m + 1 => by
    have hid_d : ∀ j : ℕ, 2 ≤ j → iteratedDeriv j (fun z : ℂ ↦ z) 0 = 0 := fun j hj ↦ by
      obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hj
      have hstep : ∀ s : ℕ, iteratedDeriv (s + 2) (fun z : ℂ ↦ z) = 0 := fun s ↦ by
        induction s with
        | zero =>
          funext z; rw [iteratedDeriv_succ', iteratedDeriv_succ',
            show deriv (fun z : ℂ ↦ z) = fun _ ↦ (1 : ℂ) from deriv_id'',
            show deriv (fun _ : ℂ ↦ (1 : ℂ)) = fun _ ↦ 0 from funext fun _ ↦ deriv_const _ _]
          simp
        | succ s ih => funext z; rw [iteratedDeriv_succ, ih]; simp
      exact congrFun (hstep r) 0
    rw [iteratedDeriv_fun_mul (f := fun z : ℂ ↦ z) contDiffAt_id hg.contDiffAt, sum_eq_single 1]
    · simp [iteratedDeriv_succ]
    · intro k _ hk1
      rcases k with _ | _ | s
      · simp
      · exact absurd rfl hk1
      · simp [hid_d (s + 2) (by omega)]
    · intro h1; exact absurd (Finset.mem_range.mpr (by omega)) h1

private lemma eq_zero_of_gauss_ode_ball {a b c : ℂ} {r : ℝ} (hr : 0 < r) (hc : ∀ n : ℕ, c + n ≠ 0)
    {h : ℂ → ℂ} (hh : AnalyticOnNhd ℂ h (Metric.ball 0 r)) (h0 : h 0 = 0)
    (hode : ∀ z ∈ Metric.ball 0 r,
      z * (1 - z) * deriv (deriv h) z + (c - (a + b + 1) * z) * deriv h z - a * b * h z = 0) :
    ∀ z ∈ Metric.ball 0 r, h z = 0 := by
  have hh0 := hh 0 (Metric.mem_ball_self hr)
  have hh1 := hh.deriv 0 (Metric.mem_ball_self hr)
  have hh2 := hh.deriv.deriv 0 (Metric.mem_ball_self hr)
  let g : ℂ → ℂ := fun z ↦ deriv (deriv h) z - z * deriv (deriv h) z - (a + b + 1) * deriv h z
  have hg : AnalyticAt ℂ g 0 := (hh2.sub (analyticAt_id.mul hh2)).sub (analyticAt_const.mul hh1)
  have hiter : ∀ n : ℕ, iteratedDeriv n h 0 = 0 := fun n ↦ by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      rcases n with _ | m
      · simpa using h0
      · have hode_nhd : (fun z : ℂ ↦ z * g z + c * deriv h z - a * b * h z) =ᶠ[𝓝 (0 : ℂ)] 0 := by
          filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr)] with z hz
          have h1 := hode z hz; dsimp only [Pi.zero_apply, g]; linear_combination h1
        have hder :
            iteratedDeriv m (fun z : ℂ ↦ z * g z + c * deriv h z - a * b * h z) 0 = 0 := by
          rw [hode_nhd.iteratedDeriv_eq]; simp
        have h1 : ContDiffAt ℂ m (fun z : ℂ ↦ z * g z) 0 := contDiffAt_id.mul hg.contDiffAt
        have h2 : ContDiffAt ℂ m (fun z : ℂ ↦ c * deriv h z) 0 :=
          contDiffAt_const.mul hh1.contDiffAt
        have h3 : ContDiffAt ℂ m (fun z : ℂ ↦ a * b * h z) 0 :=
          contDiffAt_const.mul hh0.contDiffAt
        rw [iteratedDeriv_fun_sub (h1.add h2) h3, iteratedDeriv_fun_add h1 h2,
          iteratedDeriv_id_mul_zero hg m, iteratedDeriv_const_mul c hh1.contDiffAt,
          iteratedDeriv_const_mul (a * b) hh0.contDiffAt, ih m (by omega),
          ← iteratedDeriv_succ'] at hder
        have hzg : (if m = 0 then (0 : ℂ) else (m : ℂ) * iteratedDeriv (m - 1) g 0) =
            (m : ℂ) * iteratedDeriv (m + 1) h 0 := by
          rcases m with _ | s
          · simp
          · simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
            have hm2 := hh2.contDiffAt (n := s)
            have hm2z : ContDiffAt ℂ s (fun z : ℂ ↦ z * deriv (deriv h) z) 0 :=
              contDiffAt_id.mul hm2
            have hm1 := (contDiffAt_const (c := a + b + 1)).mul (hh1.contDiffAt (n := s))
            have hz2 : (if s = 0 then (0 : ℂ)
                else (s : ℂ) * iteratedDeriv (s - 1) (deriv (deriv h)) 0) = 0 := by
              rcases s with _ | t
              · simp
              · simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
                rw [← iteratedDeriv_succ', ← iteratedDeriv_succ', ih (t + 2) (by omega), mul_zero]
            dsimp only [g]
            rw [iteratedDeriv_fun_sub (hm2.sub hm2z) hm1, iteratedDeriv_fun_sub hm2 hm2z,
              iteratedDeriv_id_mul_zero hh2 s,
              iteratedDeriv_const_mul (a + b + 1) hh1.contDiffAt, hz2, ← iteratedDeriv_succ',
              ← iteratedDeriv_succ', ← iteratedDeriv_succ', ih (s + 1) (by omega),
              show s + 1 + 1 = s + 2 from rfl]; ring
        rw [hzg] at hder
        exact (mul_eq_zero.mp (by linear_combination hder :
          (c + m) * iteratedDeriv (m + 1) h 0 = 0)).resolve_left (hc m)
  have hord : analyticOrderAt h 0 = ⊤ := by
    by_contra hne; obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp hne
    have hlt := (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hh0 (n := k + 1)).mpr
      fun i _ ↦ hiter i
    rw [← hk] at hlt; exact absurd (Nat.cast_le.mp hlt) (by omega)
  exact fun z hz ↦ hh.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (convex_ball (0 : ℂ) r).isPreconnected (Metric.mem_ball_self hr)
    (analyticOrderAt_eq_top.mp hord) hz

/-- **Gauss's quadratic transformation** on `‖z‖ < 1 / 9`: for `0 < μ.re` and `m : ℂ`,
`(1 + z) ^ (-m) * ₂F₁(m / 2, (m + 1) / 2; μ + 1 / 2; 4 z / (1 + z) ^ 2) =`
`₂F₁(m, m - μ + 1 / 2; μ + 1 / 2; z)`. -/
theorem ordinaryHypergeometric_quadratic_transform {μ : ℂ} (m : ℂ) {z : ℂ}
    (hμ : 0 < μ.re) (hz : ‖z‖ < 1 / 9) :
    (1 + z) ^ (-m) *
        ordinaryHypergeometric (m / 2) ((m + 1) / 2) (μ + 1 / 2) (4 * z / (1 + z) ^ 2) =
      ordinaryHypergeometric m (m - μ + 1 / 2) (μ + 1 / 2) z := by
  let c : ℂ := μ + 1 / 2
  have hc : ∀ n : ℕ, c + n ≠ 0 := fun n h ↦ by
    have hre := congrArg re h; simp only [c, add_re, natCast_re] at hre; norm_num at hre
    linarith [Nat.cast_nonneg (α := ℝ) n]
  let F : ℂ → ℂ := ordinaryHypergeometric (m / 2) ((m + 1) / 2) c
  let w : ℂ → ℂ := fun u ↦ 4 * u / (1 + u) ^ 2
  let v : ℂ → ℂ := fun u ↦ (1 + u) ^ (-m) * F (w u)
  let u : ℂ → ℂ := ordinaryHypergeometric m (m - μ + 1 / 2) c
  let U : Set ℂ := Metric.ball 0 (1 / 9)
  have h1_slit : ∀ t ∈ U, 1 + t ∈ slitPlane := fun t ht ↦ by
    rw [Metric.mem_ball, dist_zero_right] at ht
    exact Or.inl (by simp only [add_re, one_re]; linarith [neg_abs_le t.re, abs_re_le_norm t])
  have hw_ball : ∀ t ∈ U, ‖w t‖ < 1 := fun t ht ↦ by
    rw [Metric.mem_ball, dist_zero_right] at ht
    have h1t : 8 / 9 < ‖1 + t‖ := by
      have hsub := norm_sub_norm_le (1 : ℂ) (-t)
      rw [norm_one, sub_neg_eq_add, norm_neg] at hsub; linarith
    dsimp only [w]; rw [norm_div, norm_mul, norm_pow, show ‖(4 : ℂ)‖ = 4 by norm_num]
    calc 4 * ‖t‖ / ‖1 + t‖ ^ 2 < 4 * (1 / 9) / ‖1 + t‖ ^ 2 := by gcongr
      _ ≤ 4 * (1 / 9) / (8 / 9) ^ 2 := by gcongr
      _ < 1 := by norm_num
  have hF_ana := TauCeti.analyticOnNhd_ordinaryHypergeometric ℂ (m / 2) ((m + 1) / 2) c
  have hv_ana : AnalyticOnNhd ℂ v U := fun t ht ↦ by
    have h1 : AnalyticAt ℂ (fun s : ℂ ↦ (1 + s) ^ (-m)) t :=
      ((analyticAt_const (v := (1 : ℂ))).add analyticAt_id).cpow
        (analyticAt_const (v := -m)) (h1_slit t ht)
    have h1t_ne := slitPlane_ne_zero (h1_slit t ht)
    have hw : AnalyticAt ℂ w t :=
      ((analyticAt_const (v := (4 : ℂ))).mul analyticAt_id).div
        (((analyticAt_const (v := (1 : ℂ))).add analyticAt_id).pow 2) (pow_ne_zero 2 h1t_ne)
    exact h1.mul ((hF_ana (w t) (by simpa [Metric.mem_ball] using hw_ball t ht)).comp hw)
  have hu_ana : AnalyticOnNhd ℂ u U :=
    (TauCeti.analyticOnNhd_ordinaryHypergeometric ℂ m (m - μ + 1 / 2) c).mono
      (Metric.ball_subset_ball (by norm_num))
  have hv_ode : ∀ t ∈ U, t * (1 - t) * deriv (deriv v) t +
      (c - (m + (m - μ + 1 / 2) + 1) * t) * deriv v t -
      m * (m - μ + 1 / 2) * v t = 0 := fun t ht ↦ by
    have h1t_slit := h1_slit t ht; have h1t_ne := slitPlane_ne_zero h1t_slit
    have hwt := hw_ball t ht
    have hw_deriv : ∀ s ∈ U, HasDerivAt w (4 * (1 - s) / (1 + s) ^ 3) s := fun s hs ↦ by
      have h1s := slitPlane_ne_zero (h1_slit s hs)
      have hden : HasDerivAt (fun x : ℂ ↦ (1 + x) ^ 2) (2 * (1 + s)) s := by
        simpa using ((hasDerivAt_id s).const_add 1).fun_pow 2
      exact (((hasDerivAt_id s).const_mul 4).div hden (pow_ne_zero 2 h1s)).congr_deriv
        (by dsimp [id]; field_simp [h1s]; ring)
    have hF_diff : ∀ s ∈ U, DifferentiableAt ℂ F (w s) := fun s hs ↦
      (hF_ana (w s) (by simpa [Metric.mem_ball] using hw_ball s hs)).differentiableAt
    have hF'_diff : DifferentiableAt ℂ (deriv F) (w t) :=
      (hF_ana.deriv (w t) (by simpa [Metric.mem_ball] using hwt)).differentiableAt
    have hv_deriv : ∀ s ∈ U, HasDerivAt v (-m * (1 + s) ^ (-m - 1) * F (w s) +
        (1 + s) ^ (-m) * (4 * (1 - s) / (1 + s) ^ 3 * deriv F (w s))) s := fun s hs ↦ by
      have hp : HasDerivAt (fun x : ℂ ↦ (1 + x) ^ (-m)) (-m * (1 + s) ^ (-m - 1)) s := by
        simpa using ((hasDerivAt_id s).const_add 1).cpow_const (c := -m) (h1_slit s hs)
      have hFc : HasDerivAt (fun x ↦ F (w x)) (4 * (1 - s) / (1 + s) ^ 3 * deriv F (w s)) s :=
        ((hF_diff s hs).hasDerivAt.comp s (hw_deriv s hs)).congr_deriv (mul_comm _ _)
      exact (hp.fun_mul hFc).congr_deriv (by ring)
    have hv1_nhd : deriv v =ᶠ[𝓝 t] fun s : ℂ ↦ -m * (1 + s) ^ (-m - 1) * F (w s) +
        (1 + s) ^ (-m) * (4 * (1 - s) / (1 + s) ^ 3 * deriv F (w s)) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds ht] with s hs; exact (hv_deriv s hs).deriv
    have hp1 : HasDerivAt (fun x : ℂ ↦ (1 + x) ^ (-m)) (-m * (1 + t) ^ (-m - 1)) t := by
      simpa using ((hasDerivAt_id t).const_add 1).cpow_const (c := -m) h1t_slit
    have hp2 : HasDerivAt (fun x : ℂ ↦ (1 + x) ^ (-m - 1)) ((-m - 1) * (1 + t) ^ (-m - 2)) t := by
      simpa [show -m - 1 - 1 = -m - 2 by ring] using
        ((hasDerivAt_id t).const_add 1).cpow_const (c := -m - 1) h1t_slit
    have hrat : HasDerivAt (fun x : ℂ ↦ 4 * (1 - x) / (1 + x) ^ 3)
        (8 * (t - 2) / (1 + t) ^ 4) t := by
      have hnum : HasDerivAt (fun x : ℂ ↦ 4 * (1 - x)) (-4) t := by
        simpa using ((hasDerivAt_id t).const_sub 1).const_mul 4
      have hden : HasDerivAt (fun x : ℂ ↦ (1 + x) ^ 3) (3 * (1 + t) ^ 2) t := by
        simpa using ((hasDerivAt_id t).const_add 1).fun_pow 3
      exact (hnum.div hden (pow_ne_zero 3 h1t_ne)).congr_deriv (by field_simp [h1t_ne]; ring)
    have hFc1 : HasDerivAt (fun x : ℂ ↦ F (w x))
        (4 * (1 - t) / (1 + t) ^ 3 * deriv F (w t)) t :=
      ((hF_diff t ht).hasDerivAt.comp t (hw_deriv t ht)).congr_deriv (mul_comm _ _)
    have hFc2 : HasDerivAt (fun x : ℂ ↦ deriv F (w x))
        (4 * (1 - t) / (1 + t) ^ 3 * deriv (deriv F) (w t)) t :=
      (hF'_diff.hasDerivAt.comp t (hw_deriv t ht)).congr_deriv (mul_comm _ _)
    have hv2 := ((hp2.const_mul (-m)).fun_mul hFc1).fun_add (hp1.fun_mul (hrat.fun_mul hFc2))
    rw [hv1_nhd.deriv_eq, hv2.deriv, (hv_deriv t ht).deriv]
    have hpm1 : (1 + t) ^ (-m - 1) = (1 + t) ^ (-m) * (1 + t)⁻¹ := by
      rw [sub_eq_add_neg, cpow_add _ _ h1t_ne, cpow_neg_one]
    have hpm2 : (1 + t) ^ (-m - 2) = (1 + t) ^ (-m) * ((1 + t) ^ 2)⁻¹ := by
      rw [sub_eq_add_neg, cpow_add _ _ h1t_ne, show (-2 : ℂ) = -((2 : ℕ) : ℂ) by norm_num,
        cpow_neg (1 + t) ((2 : ℕ) : ℂ), cpow_natCast]
    have hF_ode := ordinaryHypergeometric_ode (m / 2) ((m + 1) / 2) hc hwt
    dsimp only [v, F] at hF_ode ⊢; rw [hpm1, hpm2]
    calc _ = (4 * (1 - t) / (1 + t) ^ 2 * (1 + t) ^ (-m)) *
          (w t * (1 - w t) * deriv (deriv F) (w t) +
            (c - (m / 2 + (m + 1) / 2 + 1) * w t) * deriv F (w t) -
            m / 2 * ((m + 1) / 2) * F (w t)) := by
          rw [show μ = c - 1 / 2 by dsimp [c]; ring]; dsimp only [w]; field_simp [h1t_ne]; ring
      _ = 0 := by rw [hF_ode, mul_zero]
  have hh_ode : ∀ t ∈ U, t * (1 - t) * deriv (deriv (fun s ↦ v s - u s)) t +
      (c - (m + (m - μ + 1 / 2) + 1) * t) * deriv (fun s ↦ v s - u s) t -
      m * (m - μ + 1 / 2) * (v t - u t) = 0 := fun t ht ↦ by
    have ht1 : ‖t‖ < 1 := lt_trans (by simpa [U, Metric.mem_ball] using ht) (by norm_num)
    have hu_ode := ordinaryHypergeometric_ode m (m - μ + 1 / 2) hc ht1
    have hd1 : deriv (fun s ↦ v s - u s) =ᶠ[𝓝 t] fun s ↦ deriv v s - deriv u s := by
      filter_upwards [Metric.isOpen_ball.mem_nhds ht] with s hs
      exact deriv_fun_sub (hv_ana s hs).differentiableAt (hu_ana s hs).differentiableAt
    have hd2 : deriv (deriv (fun s ↦ v s - u s)) t = deriv (deriv v) t - deriv (deriv u) t := by
      rw [hd1.deriv_eq, deriv_fun_sub (hv_ana.deriv t ht).differentiableAt
        (hu_ana.deriv t ht).differentiableAt]
    rw [hd2, hd1.eq_of_nhds]
    have hv1 := hv_ode t ht; dsimp only [u] at hu_ode ⊢; linear_combination hv1 - hu_ode
  exact sub_eq_zero.mp (eq_zero_of_gauss_ode_ball (by norm_num : (0 : ℝ) < 1 / 9) hc
    (hv_ana.sub hu_ana) (by simp [v, u, w, F, ordinaryHypergeometric_zero]) hh_ode z
    (by simpa [U, Metric.mem_ball] using hz))

/-- **Zwillinger / Gradshteyn–Ryzhik 3.665.2 trigonometric-beta integral (complex)**:
for `μ m a : ℂ` with `0 < μ.re` and `‖a‖ < 1`,
`∫ x in 0..π, (sin x) ^ (2 μ - 1) * (1 + 2 a cos x + a ^ 2) ^ (-m) =`
`Complex.betaIntegral μ (1 / 2) * ₂F₁(m, m - μ + 1 / 2; μ + 1 / 2; a ^ 2)`. -/
theorem integral_sin_rpow_div_one_add_two_mul_cos_add_sq {μ : ℂ} (m : ℂ) {a : ℂ}
    (hμ : 0 < μ.re) (ha : ‖a‖ < 1) :
    ∫ x in (0 : ℝ)..Real.pi, (Real.sin x : ℂ) ^ (2 * μ - 1) *
        (1 + 2 * a * (Real.cos x : ℂ) + a ^ 2) ^ (-m) =
      betaIntegral μ (1 / 2) *
        ordinaryHypergeometric m (m - μ + 1 / 2) (μ + 1 / 2) (a ^ 2) := by
  let lhs : ℂ → ℂ := fun b ↦ ∫ x in (0 : ℝ)..Real.pi,
    (Real.sin x : ℂ) ^ (2 * μ - 1) * (1 + 2 * b * (Real.cos x : ℂ) + b ^ 2) ^ (-m)
  let rhs : ℂ → ℂ := fun b ↦
    betaIntegral μ (1 / 2) * ordinaryHypergeometric m (m - μ + 1 / 2) (μ + 1 / 2) (b ^ 2)
  have hlhs_ana : AnalyticOnNhd ℂ lhs (Metric.ball 0 1) := by
    refine DifferentiableOn.analyticOnNhd (fun b₀ hb₀ ↦ ?_) Metric.isOpen_ball
    rw [Metric.mem_ball, dist_zero_right] at hb₀
    let r : ℝ := (‖b₀‖ + 1) / 2
    have hbr : b₀ ∈ Metric.ball (0 : ℂ) r := by
      rw [Metric.mem_ball, dist_zero_right]; dsimp only [r]; linarith
    have hr1 : r < 1 := by dsimp only [r]; linarith
    let μI : Measure ℝ := volume.restrict (Set.Ioo 0 Real.pi)
    let F : ℂ → ℝ → ℂ := fun b x ↦
      (Real.sin x : ℂ) ^ (2 * μ - 1) * (1 + 2 * b * (Real.cos x : ℂ) + b ^ 2) ^ (-m)
    let F' : ℂ → ℝ → ℂ := fun b x ↦ (Real.sin x : ℂ) ^ (2 * μ - 1) * ((-m) *
      (1 + 2 * b * (Real.cos x : ℂ) + b ^ 2) ^ (-m - 1) * (2 * (Real.cos x : ℂ) + 2 * b))
    have h1r : 0 < (1 - r) ^ 2 := sq_pos_of_pos (sub_pos.mpr hr1)
    let C : ℝ := ‖-m‖ * (max (((1 - r) ^ 2) ^ (-m - 1).re) ((4 : ℝ) ^ (-m - 1).re) *
      Real.exp (Real.pi * |(-m - 1).im|)) * 4
    have hF_meas : ∀ᶠ b in 𝓝 b₀, AEStronglyMeasurable (F b) μI := by
      filter_upwards [Metric.isOpen_ball.mem_nhds (show b₀ ∈ Metric.ball (0 : ℂ) 1 by
        simpa [Metric.mem_ball] using hb₀)] with b hb
      rw [Metric.mem_ball, dist_zero_right] at hb
      exact ((intervalIntegrable_iff_integrableOn_Ioo_of_le Real.pi_pos.le).mp
        (intervalIntegrable_sin_rpow_mul_one_add_two_mul_cos_add_sq m hμ hb)).1
    have hF_int : Integrable (F b₀) μI := (intervalIntegrable_iff_integrableOn_Ioo_of_le
      Real.pi_pos.le).mp (intervalIntegrable_sin_rpow_mul_one_add_two_mul_cos_add_sq m hμ hb₀)
    have hF'_meas : AEStronglyMeasurable (F' b₀) μI := by
      have hcont : ContinuousOn (F' b₀) (Set.Ioo 0 Real.pi) := fun x hx ↦ by
        have hsin : ContinuousAt (fun t : ℝ ↦ (Real.sin t : ℂ) ^ (2 * μ - 1)) x :=
          (continuous_ofReal.comp Real.continuous_sin).continuousAt.cpow continuousAt_const
            (ofReal_mem_slitPlane.mpr (Real.sin_pos_of_pos_of_lt_pi hx.1 hx.2))
        have hcos : ContinuousAt (fun t : ℝ ↦ 1 + 2 * b₀ * (Real.cos t : ℂ) + b₀ ^ 2) x := by
          fun_prop
        have hcp : ContinuousAt (fun t : ℝ ↦
            -m * (1 + 2 * b₀ * (Real.cos t : ℂ) + b₀ ^ 2) ^ (-m - 1)) x :=
          (hcos.cpow continuousAt_const
            (slitPlane_one_add_two_mul_cos_add_sq hb₀ x)).const_mul (-m)
        have hlin : ContinuousAt (fun t : ℝ ↦ 2 * (Real.cos t : ℂ) + 2 * b₀) x := by fun_prop
        exact (hsin.mul (hcp.mul hlin)).continuousWithinAt
      exact hcont.aestronglyMeasurable measurableSet_Ioo
    have hbound : ∀ᵐ x ∂μI, ∀ b ∈ Metric.ball (0 : ℂ) r,
        ‖F' b x‖ ≤ C * Real.sin x ^ (2 * μ.re - 1) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx b hb
      rw [Metric.mem_ball, dist_zero_right] at hb
      have hsin_pos := Real.sin_pos_of_pos_of_lt_pi hx.1 hx.2
      have hbd := norm_one_add_two_mul_cos_add_sq_bounds hb.le hr1 x
      have hcp := norm_cpow_bounded_of_bounds (w := -m - 1) h1r hbd.1 hbd.2
      have hlin : ‖2 * (Real.cos x : ℂ) + 2 * b‖ ≤ 4 := by
        calc ‖2 * (Real.cos x : ℂ) + 2 * b‖ ≤ ‖2 * (Real.cos x : ℂ)‖ + ‖2 * b‖ := norm_add_le _ _
          _ ≤ 2 * 1 + 2 * 1 := by
              rw [norm_mul, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num, norm_real, Real.norm_eq_abs]
              gcongr
              · exact Real.abs_cos_le_one x
              · exact hb.le.trans hr1.le
          _ = 4 := by norm_num
      have hsin_nn := Real.rpow_nonneg hsin_pos.le (2 * μ.re - 1)
      dsimp only [F', C]
      rw [norm_mul, norm_mul, norm_mul, norm_cpow_eq_rpow_re_of_pos hsin_pos, sub_re, mul_re,
        show (2 : ℂ).re = 2 by rfl, show (2 : ℂ).im = 0 by rfl, zero_mul, sub_zero, one_re,
        mul_comm _ (Real.sin x ^ (2 * μ.re - 1))]
      gcongr
    have hdiff : ∀ᵐ x ∂μI, ∀ b ∈ Metric.ball (0 : ℂ) r, HasDerivAt (F · x) (F' b x) b := by
      filter_upwards with x b hb; rw [Metric.mem_ball, dist_zero_right] at hb
      have hpoly : HasDerivAt (fun u : ℂ ↦ 1 + 2 * u * (Real.cos x : ℂ) + u ^ 2)
          (2 * (Real.cos x : ℂ) + 2 * b) b := by
        have h1 : HasDerivAt (fun u : ℂ ↦ 1 + 2 * u * (Real.cos x : ℂ))
            (2 * (Real.cos x : ℂ)) b := by
          simpa using (((hasDerivAt_id b).const_mul 2).mul_const (Real.cos x : ℂ)).const_add 1
        exact (h1.fun_add (by simpa using (hasDerivAt_id b).fun_pow 2)).congr_deriv (by ring)
      exact ((hpoly.cpow_const (c := -m)
        (slitPlane_one_add_two_mul_cos_add_sq (hb.trans hr1) x)).const_mul _).congr_deriv
        (by dsimp only [F'])
    have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.isOpen_ball.mem_nhds hbr)
      hF_meas hF_int hF'_meas hbound ((integrableOn_Ioo_sin_rpow_real (by linarith)).const_mul C)
      hdiff).2
    have hlhs_eq : lhs = fun b ↦ ∫ x, F b x ∂μI := funext fun b ↦ by
      dsimp only [lhs, F, μI]
      rw [intervalIntegral.integral_of_le Real.pi_pos.le, integral_Ioc_eq_integral_Ioo]
    rw [hlhs_eq]; exact hd.differentiableAt.differentiableWithinAt
  have hrhs_ana : AnalyticOnNhd ℂ rhs (Metric.ball 0 1) := fun b hb ↦ by
    rw [Metric.mem_ball, dist_zero_right] at hb
    have hb2 : b ^ 2 ∈ Metric.ball (0 : ℂ) 1 := by
      rw [Metric.mem_ball, dist_zero_right, norm_pow]; nlinarith [norm_nonneg b]
    have hsq : AnalyticAt ℂ (fun s : ℂ ↦ s ^ 2) b := by fun_prop
    have hF2 := TauCeti.analyticOnNhd_ordinaryHypergeometric ℂ m (m - μ + 1 / 2) (μ + 1 / 2)
      (b ^ 2) hb2
    have hcomp : AnalyticAt ℂ
        ((ordinaryHypergeometric m (m - μ + 1 / 2) (μ + 1 / 2)) ∘ fun s : ℂ ↦ s ^ 2) b :=
      AnalyticAt.comp hF2 hsq
    exact analyticAt_const.mul hcomp
  have hev : lhs =ᶠ[𝓝 (0 : ℂ)] rhs := by
    filter_upwards [Metric.isOpen_ball.mem_nhds
      (Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1 / 4))] with b hb
    rw [Metric.mem_ball, dist_zero_right] at hb
    have hb2 : ‖b ^ 2‖ < 1 / 9 := by rw [norm_pow]; nlinarith [norm_nonneg b]
    dsimp only [lhs, rhs]
    rw [integral_sin_rpow_div_one_add_two_mul_cos_add_sq_small m hμ hb, mul_assoc,
      ordinaryHypergeometric_quadratic_transform m hμ hb2]
  exact hlhs_ana.eqOn_of_preconnected_of_frequently_eq hrhs_ana
    (convex_ball (0 : ℂ) 1).isPreconnected (Metric.mem_ball_self zero_lt_one)
    (hev.filter_mono nhdsWithin_le_nhds).frequently (by simpa [Metric.mem_ball])

end Complex

namespace Real

private lemma one_add_two_mul_cos_add_sq_pos {a : ℝ} (ha : |a| < 1) (x : ℝ) :
    0 < 1 + 2 * a * Real.cos x + a ^ 2 := by
  have h1 : |2 * a * Real.cos x| ≤ 2 * |a| := by
    rw [abs_mul, abs_mul, show |(2 : ℝ)| = 2 by norm_num]
    calc 2 * |a| * |Real.cos x| ≤ 2 * |a| * 1 := by gcongr; exact Real.abs_cos_le_one x
      _ = 2 * |a| := mul_one _
  have h2 := neg_abs_le (2 * a * Real.cos x); have hsq : |a| ^ 2 = a ^ 2 := sq_abs a
  nlinarith [sq_pos_of_pos (sub_pos.mpr ha)]

/-- **Interval integrability of the real Zwillinger trigonometric-beta integrand** on `[0, π]`
for `0 < μ`, `m : ℝ`, and `|a| < 1`. -/
theorem intervalIntegrable_sin_rpow_mul_one_add_two_mul_cos_add_sq {μ : ℝ} (m : ℝ) {a : ℝ}
    (hμ : 0 < μ) (ha : |a| < 1) :
    IntervalIntegrable
      (fun x : ℝ ↦ Real.sin x ^ (2 * μ - 1) * (1 + 2 * a * Real.cos x + a ^ 2) ^ (-m))
      volume 0 Real.pi :=
  (Complex.intervalIntegrable_sin_rpow_real (by linarith)).mul_continuousOn fun x _ ↦
    ((continuousAt_const.add (continuousAt_const.mul
      Real.continuous_cos.continuousAt)).add continuousAt_const).rpow continuousAt_const
      (Or.inl (one_add_two_mul_cos_add_sq_pos ha x).ne') |>.continuousWithinAt

/-- **Zwillinger / Gradshteyn–Ryzhik 3.665.2 trigonometric-beta integral (real)**:
for `μ m a : ℝ` with `0 < μ` and `|a| < 1`,
`∫ x in 0..π, sin x ^ (2 μ - 1) * (1 + 2 a cos x + a ^ 2) ^ (-m) =`
`ProbabilityTheory.beta μ (1 / 2) * ₂F₁(m, m - μ + 1 / 2; μ + 1 / 2; a ^ 2)`. -/
theorem integral_sin_rpow_div_one_add_two_mul_cos_add_sq {μ : ℝ} (m : ℝ) {a : ℝ}
    (hμ : 0 < μ) (ha : |a| < 1) :
    ∫ x in (0 : ℝ)..Real.pi,
        Real.sin x ^ (2 * μ - 1) * (1 + 2 * a * Real.cos x + a ^ 2) ^ (-m) =
      ProbabilityTheory.beta μ (1 / 2) *
        ordinaryHypergeometric m (m - μ + 1 / 2) (μ + 1 / 2) (a ^ 2) := by
  apply Complex.ofReal_injective
  have hC := Complex.integral_sin_rpow_div_one_add_two_mul_cos_add_sq (μ := (μ : ℂ)) (m : ℂ)
    (a := (a : ℂ)) (by simpa using hμ) (by simpa [Complex.norm_real, Real.norm_eq_abs] using ha)
  have hlhs : ((∫ x in (0 : ℝ)..Real.pi,
      Real.sin x ^ (2 * μ - 1) * (1 + 2 * a * Real.cos x + a ^ 2) ^ (-m) : ℝ) : ℂ) =
      ∫ x in (0 : ℝ)..Real.pi, (Real.sin x : ℂ) ^ (2 * (μ : ℂ) - 1) *
        (1 + 2 * (a : ℂ) * (Real.cos x : ℂ) + (a : ℂ) ^ 2) ^ (-(m : ℂ)) := by
    rw [← intervalIntegral.integral_ofReal, intervalIntegral.integral_of_le Real.pi_pos.le,
      intervalIntegral.integral_of_le Real.pi_pos.le]
    refine setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ ?_
    rw [Complex.ofReal_mul, Complex.ofReal_cpow (Real.sin_nonneg_of_nonneg_of_le_pi hx.1.le hx.2),
      Complex.ofReal_cpow (one_add_two_mul_cos_add_sq_pos ha x).le]; push_cast; rfl
  have hbeta : ((ProbabilityTheory.beta μ (1 / 2) : ℝ) : ℂ) =
      Complex.betaIntegral (μ : ℂ) (1 / 2) := by
    have h12 : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
    rw [Complex.betaIntegral_eq_Gamma_mul_div (μ : ℂ) (1 / 2) (by simpa using hμ) (by norm_num),
      ProbabilityTheory.beta, h12, ← Complex.ofReal_add, Complex.Gamma_ofReal,
      Complex.Gamma_ofReal, Complex.Gamma_ofReal]; push_cast; rfl
  have h2F1 : ((ordinaryHypergeometric m (m - μ + 1 / 2) (μ + 1 / 2) (a ^ 2) : ℝ) : ℂ) =
      ordinaryHypergeometric (m : ℂ) ((m : ℂ) - μ + 1 / 2) (μ + 1 / 2) ((a : ℂ) ^ 2) := by
    rw [ordinaryHypergeometric_eq_tsum, ordinaryHypergeometric_eq_tsum, Complex.ofReal_tsum]
    refine tsum_congr fun n ↦ ?_
    have hpoch : ∀ r : ℝ, (((ascPochhammer ℝ n).eval r : ℝ) : ℂ) =
        (ascPochhammer ℂ n).eval (r : ℂ) := fun r ↦ by
      change Complex.ofRealHom ((ascPochhammer ℝ n).eval r) = _
      rw [← Polynomial.eval_map_apply, ascPochhammer_map]; rfl
    simp only [smul_eq_mul]; push_cast
    rw [hpoch m, hpoch (m - μ + 1 / 2), hpoch (μ + 1 / 2)]; push_cast; rfl
  rw [hlhs, hC, Complex.ofReal_mul, hbeta, h2F1]

/-- **Poisson-type cosine-power integral on `[0, π]`** (`μ = 1 / 2` specialization):
for `m a : ℝ` with `|a| < 1`,
`∫ x in 0..π, (1 + 2 a cos x + a ^ 2) ^ (-m) = π * ₂F₁(m, m; 1; a ^ 2)`. -/
theorem integral_inv_one_add_two_mul_cos_add_sq_rpow (m : ℝ) {a : ℝ} (ha : |a| < 1) :
    ∫ x in (0 : ℝ)..Real.pi, (1 + 2 * a * Real.cos x + a ^ 2) ^ (-m) =
      Real.pi * ordinaryHypergeometric m m 1 (a ^ 2) := by
  have h := integral_sin_rpow_div_one_add_two_mul_cos_add_sq (μ := (1 / 2 : ℝ)) m (by norm_num) ha
  rw [show 2 * (1 / 2 : ℝ) - 1 = 0 by norm_num, show m - 1 / 2 + 1 / 2 = m by ring,
    show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, ProbabilityTheory.beta_one_half_one_half] at h
  simpa using h

end Real

/-! ### 2. Diagonal Vandermonde Summation of `₂F₁` Series into `₃F₂` -/

namespace Hypergeometric

private def diagVandermondeTerm {K : Type*} [Field K] (a x : K) (n k : ℕ) : K :=
  ((ascPochhammer K (n + k)).eval a) ^ 2 /
    ((n ! : K) * ((n + 1)! : K) * (k ! : K) * ((k + 1)! : K)) * x ^ (n + k)

private lemma diagVandermondeTerm_row_hasSum {𝕂 : Type*} [RCLike 𝕂] (a : 𝕂) {x : 𝕂}
    (hx : ‖x‖ < 1) (n : ℕ) :
    HasSum (fun k : ℕ ↦ diagVandermondeTerm a x n k)
      (((ascPochhammer 𝕂 n).eval a) ^ 2 / ((n ! : 𝕂) * ((n + 1)! : 𝕂)) *
        x ^ n * ordinaryHypergeometric (a + n) (a + n) 2 x) := by
  have hrow := (hasSum_ordinaryHypergeometric (a + n) (a + n) (2 : 𝕂) hx).mul_left
    (((ascPochhammer 𝕂 n).eval a) ^ 2 / ((n ! : 𝕂) * ((n + 1)! : 𝕂)) * x ^ n)
  refine hrow.congr_fun fun k ↦ ?_
  dsimp only [diagVandermondeTerm]; simp only [ordinaryHypergeometricCoefficient]
  rw [ascPochhammer_eval_add_nat_ring n k a, ascPochhammer_eval_two_ring (R := 𝕂) k, pow_add]
  have hne : ∀ m : ℕ, (m ! : 𝕂) ≠ 0 := fun m ↦ Nat.cast_ne_zero.mpr m.factorial_ne_zero
  field_simp [hne n, hne (n + 1), hne k, hne (k + 1)]

private lemma choose_two_mul_add_two_div_eq {K : Type*} [Field K] [CharZero K] (N : ℕ) :
    ((2 * N + 2).choose (N + 1) : K) / ((N ! : K) * ((N + 2)! : K)) =
      (4 : K) ^ N * (ascPochhammer K N).eval (3 / 2) /
        ((N ! : K) * (ascPochhammer K N).eval 2 * (ascPochhammer K N).eval 3) := by
  have hch := choose_two_mul_add_two_mul_factorial (K := K) N
  have h2 := ascPochhammer_eval_two_ring (R := K) N
  have h3 := ascPochhammer_eval_three_ring (R := K) N
  have hN : (N ! : K) ≠ 0 := Nat.cast_ne_zero.mpr N.factorial_ne_zero
  have hN1 : ((N + 1)! : K) ≠ 0 := Nat.cast_ne_zero.mpr (N + 1).factorial_ne_zero
  have hN2 : ((N + 2)! : K) ≠ 0 := Nat.cast_ne_zero.mpr (N + 2).factorial_ne_zero
  have h3_ne : (ascPochhammer K N).eval 3 ≠ 0 := right_ne_zero_of_mul (h3.symm ▸ hN2)
  rw [h2, div_eq_div_iff (mul_ne_zero hN hN2) (mul_ne_zero (mul_ne_zero hN hN1) h3_ne)]
  calc ((2 * N + 2).choose (N + 1) : K) *
        ((N ! : K) * ((N + 1)! : K) * (ascPochhammer K N).eval 3)
      = (N ! : K) * (ascPochhammer K N).eval 3 *
          (((2 * N + 2).choose (N + 1) : K) * ((N + 1)! : K)) := by ring
    _ = (4 : K) ^ N * (ascPochhammer K N).eval (3 / 2) *
          ((N ! : K) * ((2 : K) * (ascPochhammer K N).eval 3)) := by rw [hch]; ring
    _ = (4 : K) ^ N * (ascPochhammer K N).eval (3 / 2) *
          ((N ! : K) * ((N + 2)! : K)) := by rw [h3]

private lemma diagVandermonde_sigma_sum_eq {K : Type*} [Field K] [CharZero K] (a x : K) (N : ℕ) :
    ∑ n : Fin (N + 1), diagVandermondeTerm a x n.1 (N - n.1) =
      generalizedCoeff ![3 / 2, a, a] ![2, 3] (4 * x) N := by
  have hterm : ∀ n : Fin (N + 1), diagVandermondeTerm a x n.1 (N - n.1) =
      ((ascPochhammer K N).eval a) ^ 2 * x ^ N *
        ((n.1 ! : K) * ((n.1 + 1)! : K) * ((N - n.1)! : K) * ((N - n.1 + 1)! : K))⁻¹ :=
    fun ⟨n, hn⟩ ↦ by
      dsimp only [diagVandermondeTerm]
      rw [Nat.add_sub_cancel' (Nat.lt_succ_iff.mp hn), div_eq_mul_inv]; ring
  rw [sum_congr rfl (fun n _ ↦ hterm n), ← mul_sum, Fin.sum_univ_eq_sum_range (fun n ↦
    ((n ! : K) * ((n + 1)! : K) * ((N - n)! : K) * ((N - n + 1)! : K))⁻¹) (N + 1),
    vandermonde_factorial_sum (K := K) N, choose_two_mul_add_two_div_eq (K := K) N,
    generalizedCoeff_def, Fin.prod_univ_three, Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, mul_pow]; ring

private lemma diagVandermonde_sigma_sum_norm {𝕂 : Type*} [RCLike 𝕂] (a x : 𝕂) (N : ℕ) :
    ∑ n : Fin (N + 1), ‖diagVandermondeTerm a x n.1 (N - n.1)‖ ≤
      generalizedCoeff (K := ℝ) ![3 / 2, ‖a‖ + 1, ‖a‖ + 1] ![2, 3] (4 * ‖x‖) N := by
  have hpoch_le : ∀ M : ℕ, ‖(ascPochhammer 𝕂 M).eval a‖ ≤ (ascPochhammer ℝ M).eval (‖a‖ + 1) := by
    intro M; induction M with
    | zero => simp
    | succ M ih =>
      rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, norm_mul]
      have hle : ‖a + (M : 𝕂)‖ ≤ (‖a‖ + 1) + (M : ℝ) := by
        have h1 := norm_add_le a (M : 𝕂); rw [norm_natCast] at h1; linarith
      exact mul_le_mul ih hle (norm_nonneg _) (ascPochhammer_pos M (‖a‖ + 1) (by positivity)).le
  calc ∑ n : Fin (N + 1), ‖diagVandermondeTerm a x n.1 (N - n.1)‖
      ≤ ∑ n : Fin (N + 1), diagVandermondeTerm (‖a‖ + 1) ‖x‖ n.1 (N - n.1) := by
        refine sum_le_sum fun n _ ↦ ?_
        dsimp only [diagVandermondeTerm]
        rw [norm_mul, norm_div, norm_pow, norm_pow, norm_mul, norm_mul, norm_mul, norm_natCast,
          norm_natCast, norm_natCast, norm_natCast]
        have hle := hpoch_le (n.1 + (N - n.1)); gcongr
    _ = generalizedCoeff (K := ℝ) ![3 / 2, ‖a‖ + 1, ‖a‖ + 1] ![2, 3] (4 * ‖x‖) N :=
        diagVandermonde_sigma_sum_eq (‖a‖ + 1) ‖x‖ N

private lemma summable_generalizedCoeff_three_two_real (A : ℝ) (hA : 0 < A) {r : ℝ} (hr0 : 0 ≤ r)
    (hr1 : r < 1 / 4) :
    Summable (generalizedCoeff (K := ℝ) ![3 / 2, A, A] ![2, 3] (4 * r)) := by
  by_cases hr : r = 0
  · subst hr
    exact summable_of_ne_finset_zero (s := {0}) fun N hN ↦ by
      rw [mul_zero, generalizedCoeff_zero_arg _ _ (by simpa using hN)]
  have hr_pos : 0 < r := lt_of_le_of_ne hr0 (Ne.symm hr)
  let c : ℕ → ℝ := generalizedCoeff (K := ℝ) ![3 / 2, A, A] ![2, 3] (4 * r)
  have hc_pos : ∀ N : ℕ, 0 < c N := fun N ↦ by
    dsimp only [c]; rw [generalizedCoeff_def, Fin.prod_univ_three, Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    have h1 := ascPochhammer_pos N (3 / 2 : ℝ) (by norm_num)
    have h2 := ascPochhammer_pos N A hA
    have h3 := ascPochhammer_pos N (2 : ℝ) (by norm_num)
    have h4 := ascPochhammer_pos N (3 : ℝ) (by norm_num); positivity
  have hdiv : ∀ᶠ N in atTop, ‖c (N + 1)‖ / ‖c N‖ = (4 * r) *
      ((1 + (3 / 2 : ℝ) / N) * (1 + A / N) * (1 + A / N) /
        ((1 + (1 : ℝ) / N) * (1 + (2 : ℝ) / N) * (1 + (3 : ℝ) / N))) := by
    filter_upwards [eventually_ne_atTop 0] with N hN
    have hrat := generalizedCoeff_succ_div_self (K := ℝ) ![3 / 2, A, A] ![2, 3] (4 * r) N
      (hc_pos N).ne' (by positivity) (fun j ↦ by fin_cases j <;> dsimp <;> positivity)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (hc_pos (N + 1)), abs_of_pos (hc_pos N),
      hrat, Fin.prod_univ_three, Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]; field_simp [Nat.cast_ne_zero.mpr hN]; ring
  have hlim1 : ∀ α : ℝ, Tendsto (fun N : ℕ ↦ 1 + α / (N : ℝ)) atTop (𝓝 1) := fun α ↦ by
    simpa only [add_zero] using tendsto_const_nhds.add
      ((tendsto_const_nhds (x := α)).div_atTop (tendsto_natCast_atTop_atTop (R := ℝ)))
  have hlim : Tendsto (fun N : ℕ ↦ ‖c (N + 1)‖ / ‖c N‖) atTop (𝓝 (4 * r)) := by
    refine Tendsto.congr' (EventuallyEq.symm hdiv) ?_
    have hnum := ((hlim1 (3 / 2)).mul (hlim1 A)).mul (hlim1 A)
    have hden := ((hlim1 1).mul (hlim1 2)).mul (hlim1 3)
    simpa only [Pi.div_apply, div_one, mul_one] using
      tendsto_const_nhds.mul (hnum.div hden (by norm_num))
  exact summable_of_ratio_test_tendsto_lt_one (by linarith)
    (Eventually.of_forall fun N ↦ (hc_pos N).ne') hlim

private def diagEquiv : (Σ N : ℕ, Fin (N + 1)) ≃ ℕ × ℕ where
  toFun s := (s.2.1, s.1 - s.2.1)
  invFun p := ⟨p.1 + p.2, ⟨p.1, Nat.lt_succ_of_le (Nat.le_add_right p.1 p.2)⟩⟩
  left_inv := fun ⟨N, ⟨n, hn⟩⟩ ↦ by
    have hN : n + (N - n) = N := Nat.add_sub_of_le (Nat.lt_succ_iff.mp hn)
    exact Sigma.ext hN ((Fin.heq_ext_iff (congrArg Nat.succ hN)).mpr rfl)
  right_inv := fun ⟨n, k⟩ ↦ by simp

/-- **Diagonal Vandermonde summation of `₂F₁` series into `₃F₂`**:
for `[RCLike 𝕂]`, `a : 𝕂`, and `x : 𝕂` with `‖x‖ < 1 / 4`,
`HasSum (fun n ↦ (a)_n^2 / (n! * (n + 1)!) * x^n * ₂F₁(a + n, a + n; 2; x))`
`(₃F₂(3 / 2, a, a; 2, 3; 4 x))`. -/
theorem hasSum_ascPochhammer_sq_mul_ordinaryHypergeometric_eq_three_two
    {𝕂 : Type*} [RCLike 𝕂] (a : 𝕂) {x : 𝕂} (hx : ‖x‖ < 1 / 4) :
    HasSum (fun n : ℕ ↦ ((ascPochhammer 𝕂 n).eval a) ^ 2 / ((n ! : 𝕂) * ((n + 1)! : 𝕂)) *
        x ^ n * ordinaryHypergeometric (a + n) (a + n) 2 x)
      (generalized ![3 / 2, a, a] ![2, 3] (4 * x)) := by
  let g : ℕ × ℕ → 𝕂 := fun p ↦ diagVandermondeTerm a x p.1 p.2
  have hsig_norm : Summable (fun s : Σ N : ℕ, Fin (N + 1) ↦ ‖g (diagEquiv s)‖) := by
    rw [summable_sigma_of_nonneg (fun _ ↦ norm_nonneg _)]
    refine ⟨fun _ ↦ Summable.of_finite, ?_⟩
    have hm := summable_generalizedCoeff_three_two_real (‖a‖ + 1) (by positivity)
      (norm_nonneg x) hx
    refine hm.of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _) fun N ↦ ?_
    rw [tsum_fintype]; exact diagVandermonde_sigma_sum_norm a x N
  have hF_sum : Summable g := ((diagEquiv.summable_iff (f := fun p ↦ ‖g p‖)).mp hsig_norm).of_norm
  have hsig_hasSum : HasSum (g ∘ diagEquiv) (∑' p : ℕ × ℕ, g p) :=
    (diagEquiv.hasSum_iff (f := g)).mpr hF_sum.hasSum
  have hdiag : HasSum (generalizedCoeff ![3 / 2, a, a] ![2, 3] (4 * x)) (∑' p : ℕ × ℕ, g p) := by
    refine hsig_hasSum.sigma fun N ↦ ?_
    rw [← diagVandermonde_sigma_sum_eq a x N]; exact hasSum_fintype _
  have htot : (∑' p : ℕ × ℕ, g p) = generalized ![3 / 2, a, a] ![2, 3] (4 * x) := by
    rw [generalized_def, hdiag.tsum_eq]
  rw [← htot]
  exact hF_sum.hasSum.prod_fiberwise fun n ↦
    diagVandermondeTerm_row_hasSum a (lt_trans hx (by norm_num)) n

end Hypergeometric

namespace Real

/-- **Real diagonal Vandermonde summation of `₂F₁` series into `₃F₂`**:
for `a x : ℝ` with `|x| < 1 / 4`,
`HasSum (fun n ↦ (a)_n^2 / (n! * (n + 1)!) * x^n * ₂F₁(a + n, a + n; 2; x))`
`(₃F₂(3 / 2, a, a; 2, 3; 4 x))`. -/
theorem hasSum_ascPochhammer_sq_mul_ordinaryHypergeometric_eq_three_two (a : ℝ) {x : ℝ}
    (hx : |x| < 1 / 4) :
    HasSum (fun n : ℕ ↦ ((ascPochhammer ℝ n).eval a) ^ 2 / ((n ! : ℝ) * ((n + 1)! : ℝ)) *
        x ^ n * ordinaryHypergeometric (a + n) (a + n) 2 x)
      (Hypergeometric.generalized ![3 / 2, a, a] ![2, 3] (4 * x)) :=
  Hypergeometric.hasSum_ascPochhammer_sq_mul_ordinaryHypergeometric_eq_three_two a
    (by simpa [Real.norm_eq_abs] using hx)

/-- **Gamma form of the real diagonal Vandermonde summation into `₃F₂`**:
for `0 < a` and `|x| < 1 / 4`,
`HasSum (fun n ↦ Γ(a + n)^2 / (n! * (n + 1)!) * x^n * ₂F₁(a + n, a + n; 2; x))`
`(Γ(a)^2 * ₃F₂(3 / 2, a, a; 2, 3; 4 x))`. -/
theorem hasSum_gamma_sq_mul_ordinaryHypergeometric_eq_three_two {a x : ℝ}
    (ha : 0 < a) (hx : |x| < 1 / 4) :
    HasSum (fun n : ℕ ↦ (Real.Gamma (a + n)) ^ 2 / ((n ! : ℝ) * ((n + 1)! : ℝ)) *
        x ^ n * ordinaryHypergeometric (a + n) (a + n) 2 x)
      ((Real.Gamma a) ^ 2 * Hypergeometric.generalized ![3 / 2, a, a] ![2, 3] (4 * x)) := by
  have h := (hasSum_ascPochhammer_sq_mul_ordinaryHypergeometric_eq_three_two a hx).mul_left
    ((Real.Gamma a) ^ 2)
  have hGa : Real.Gamma a ≠ 0 := (Real.Gamma_pos_of_pos ha).ne'
  refine h.congr_fun fun n ↦ ?_
  have hGan : Real.Gamma (a + n) = (ascPochhammer ℝ n).eval a * Real.Gamma a :=
    (div_eq_iff hGa).mp
      (Real.Gamma_add_nat_div_Gamma_eq a fun k ↦ by linarith [Nat.cast_nonneg (α := ℝ) k])
  rw [hGan, mul_pow]; ring

end Real

/-! ### 3. Non-Vacuity and Sharpness Witnesses -/

namespace Real

/-- **Exact Poisson-kernel evaluation witness** (`m = 1` specialization of
`Real.integral_inv_one_add_two_mul_cos_add_sq_rpow`): for `|a| < 1`,
`∫ x in 0..π, (1 + 2 a cos x + a ^ 2) ^ (-1 : ℝ) = π / (1 - a ^ 2)`. -/
theorem integral_inv_one_add_two_mul_cos_add_sq {a : ℝ} (ha : |a| < 1) :
    ∫ x in (0 : ℝ)..Real.pi, (1 + 2 * a * Real.cos x + a ^ 2) ^ (-1 : ℝ) =
      Real.pi / (1 - a ^ 2) := by
  rw [integral_inv_one_add_two_mul_cos_add_sq_rpow 1 ha, ordinaryHypergeometric_eq_tsum]
  have ha2 : a ^ 2 < 1 := by nlinarith [sq_abs a, abs_lt.mp ha]
  have hsum : (∑' n : ℕ, ordinaryHypergeometricCoefficient (1 : ℝ) 1 1 n • (a ^ 2) ^ n) =
      (1 - a ^ 2)⁻¹ := by
    refine (tsum_congr fun n ↦ ?_).trans (tsum_geometric_of_lt_one (sq_nonneg a) ha2)
    have hn_ne : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
    simp only [ordinaryHypergeometricCoefficient, ascPochhammer_eval_one, smul_eq_mul]
    field_simp [hn_ne]
  dsimp only; rw [hsum, div_eq_mul_inv]

/-- Concrete evaluation witness at `(m, a) = (1, 1 / 2)`:
`∫ x in 0..π, (1 + cos x + 1 / 4) ^ (-1 : ℝ) = 4 π / 3`. -/
theorem integral_inv_one_add_two_mul_cos_add_sq_half_witness :
    ∫ x in (0 : ℝ)..Real.pi, (1 + 2 * (1 / 2 : ℝ) * Real.cos x + (1 / 2 : ℝ) ^ 2) ^ (-1 : ℝ) =
      4 * Real.pi / 3 := by
  rw [integral_inv_one_add_two_mul_cos_add_sq (a := (1 / 2 : ℝ)) (by norm_num)]; ring

/-- **Boundary sharpness witness for the Zwillinger integral**: at `(m, a) = (1, -1)`,
`x ↦ (1 - 2 cos x + 1) ^ (-1 : ℝ)` fails to be interval integrable on `[0, π]`. -/
theorem not_intervalIntegrable_inv_one_sub_two_mul_cos_add_one :
    ¬ IntervalIntegrable
        (fun x : ℝ ↦ (1 + 2 * (-1 : ℝ) * Real.cos x + (-1 : ℝ) ^ 2) ^ (-1 : ℝ))
        volume 0 Real.pi := by
  intro hInt
  have hIoo := (intervalIntegrable_iff_integrableOn_Ioo_of_le Real.pi_pos.le).mp hInt
  have hrpow : ¬ IntegrableOn (fun x : ℝ ↦ x ^ (-2 : ℝ)) (Set.Ioo 0 Real.pi) volume := by
    rw [intervalIntegral.integrableOn_Ioo_rpow_iff Real.pi_pos]; norm_num
  apply hrpow
  refine hIoo.mono' (((continuousOn_id : ContinuousOn id (Set.Ioo 0 Real.pi)).rpow_const
    fun x hx ↦ Or.inl hx.1.ne').aestronglyMeasurable measurableSet_Ioo) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  have hsub : 1 - Real.cos x = 2 * Real.sin (x / 2) ^ 2 := by
    have h := Real.cos_two_mul (x / 2); have hsq := Real.sin_sq_add_cos_sq (x / 2)
    rw [show 2 * (x / 2) = x by ring] at h; linarith
  have hpos : 0 < 1 + 2 * (-1 : ℝ) * Real.cos x + (-1 : ℝ) ^ 2 := by
    have hcos_lt : Real.cos x < 1 := by
      simpa [Real.cos_zero] using Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
        ⟨hx.1.le, hx.2.le⟩ hx.1
    linarith
  have hle : 1 + 2 * (-1 : ℝ) * Real.cos x + (-1 : ℝ) ^ 2 ≤ x ^ 2 := by
    have hsq : Real.sin (x / 2) ^ 2 ≤ (x / 2) ^ 2 := sq_le_sq.mpr Real.abs_sin_le_abs; linarith
  rw [Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hx.1 _), Real.rpow_neg hx.1.le,
    Real.rpow_two, Real.rpow_neg_one, inv_eq_one_div, inv_eq_one_div]
  exact one_div_le_one_div_of_le hpos hle

end Real

namespace Hypergeometric

/-- **Non-trivial exact witness for diagonal Vandermonde `₃F₂` summation**:
at `a = -1` and `x = 1 / 8`, both sides terminate and evaluate to `9 / 8`. -/
theorem hasSum_ascPochhammer_sq_neg_one_witness :
    HasSum
      (fun n : ℕ ↦ ((ascPochhammer ℝ n).eval (-1)) ^ 2 / ((n ! : ℝ) * ((n + 1)! : ℝ)) *
        (1 / 8 : ℝ) ^ n * ordinaryHypergeometric (-1 + (n : ℝ)) (-1 + (n : ℝ)) 2 (1 / 8))
      (9 / 8 : ℝ) ∧
      generalized ![3 / 2, (-1 : ℝ), -1] ![2, 3] (4 * (1 / 8)) = (9 / 8 : ℝ) := by
  have hsum := Real.hasSum_ascPochhammer_sq_mul_ordinaryHypergeometric_eq_three_two (-1 : ℝ)
    (x := (1 / 8 : ℝ)) (by norm_num)
  have hrhs : generalized ![3 / 2, (-1 : ℝ), -1] ![2, 3] (4 * (1 / 8)) = (9 / 8 : ℝ) := by
    rw [generalized_def, tsum_eq_sum (s := range 2)]
    · rw [sum_range_succ, sum_range_one, generalizedCoeff_zero, generalizedCoeff_def,
        Fin.prod_univ_three, Fin.prod_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons, ascPochhammer_one, eval_X, Nat.factorial_one]; norm_num
    · intro k hk; rw [Finset.mem_range, not_lt] at hk
      exact generalizedCoeff_neg_natCast_eq_zero_of_lt ![2, 3] (4 * (1 / 8)) (i₀ := 1) (m := 1)
        (ha := show (![3 / 2, (-1 : ℝ), -1] : Fin 3 → ℝ) 1 = -(1 : ℕ) by norm_num) (by omega)
  exact ⟨hrhs ▸ hsum, hrhs⟩

/-- **Boundary sharpness witness for diagonal Vandermonde `₃F₂` summation**:
at `a = 2` and `x = 1 / 4` (so `4 * x = 1`), both the `₃F₂` series and the outer `₂F₁` series
diverge (`¬ Summable`). -/
theorem not_summable_three_two_quarter_sharp :
    ¬ Summable
        (fun n : ℕ ↦ ((ascPochhammer ℝ n).eval (2 : ℝ)) ^ 2 / ((n ! : ℝ) * ((n + 1)! : ℝ)) *
          (1 / 4 : ℝ) ^ n * ordinaryHypergeometric (2 + (n : ℝ)) (2 + (n : ℝ)) 2 (1 / 4)) ∧
      ¬ Summable (generalizedCoeff ![3 / 2, (2 : ℝ), 2] ![2, 3] (4 * (1 / 4))) := by
  have hge : ∀ k : ℕ, (1 / 2 : ℝ) * ((k : ℝ) + 1)⁻¹ ≤
      generalizedCoeff ![3 / 2, (2 : ℝ), 2] ![2, 3] (4 * (1 / 4)) k := fun k ↦ by
    have heq : generalizedCoeff ![3 / 2, (2 : ℝ), 2] ![2, 3] (4 * (1 / 4)) k =
        ((2 * k + 2).choose (k + 1) : ℝ) * ((k : ℝ) + 1) / ((4 : ℝ) ^ k * ((k : ℝ) + 2)) := by
      rw [show (4 : ℝ) * (1 / 4) = 1 by norm_num, generalizedCoeff_def, Fin.prod_univ_three,
        Fin.prod_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons, one_pow, mul_one]
      have h2 := ascPochhammer_eval_two_ring (R := ℝ) k
      have h3 := ascPochhammer_eval_three_ring (R := ℝ) k
      have hch := choose_two_mul_add_two_mul_factorial (K := ℝ) k
      have hfac1 : ((k + 1)! : ℝ) = ((k : ℝ) + 1) * (k ! : ℝ) := by
        rw [Nat.factorial_succ, Nat.cast_mul]; push_cast; ring
      have hfac2 : ((k + 2)! : ℝ) = ((k : ℝ) + 2) * ((k + 1)! : ℝ) := by
        rw [Nat.factorial_succ (k + 1), Nat.cast_mul]; push_cast; ring
      have h3_ne : (ascPochhammer ℝ k).eval 3 ≠ 0 := (ascPochhammer_pos k 3 (by norm_num)).ne'
      rw [h2]; rw [div_eq_div_iff (mul_ne_zero (Nat.cast_ne_zero.mpr k.factorial_ne_zero)
        (mul_ne_zero (Nat.cast_ne_zero.mpr (k + 1).factorial_ne_zero) h3_ne)) (by positivity)]
      calc (ascPochhammer ℝ k).eval (3 / 2) * ((k + 1)! : ℝ) * ((k + 1)! : ℝ) *
            ((4 : ℝ) ^ k * ((k : ℝ) + 2))
          = ((2 * (4 : ℝ) ^ k * (ascPochhammer ℝ k).eval (3 / 2)) *
              (((k : ℝ) + 2) * ((k + 1)! : ℝ)) * ((k + 1)! : ℝ)) / 2 := by ring
        _ = (((2 * k + 2).choose (k + 1) : ℝ) * ((k + 1)! : ℝ) * ((k + 2)! : ℝ) *
              ((k + 1)! : ℝ)) / 2 := by rw [← hch, ← hfac2]
        _ = (((2 * k + 2).choose (k + 1) : ℝ) * (((k : ℝ) + 1) * (k ! : ℝ)) *
              (2 * (ascPochhammer ℝ k).eval 3) * ((k + 1)! : ℝ)) / 2 := by
            nth_rw 1 [hfac1]; rw [← h3]
        _ = ((2 * k + 2).choose (k + 1) : ℝ) * ((k : ℝ) + 1) *
              ((k ! : ℝ) * (((k + 1)! : ℝ) * (ascPochhammer ℝ k).eval 3)) := by ring
    have hbin : (4 : ℝ) ^ (k + 1) ≤ (2 * k + 3 : ℝ) * ((2 * k + 2).choose (k + 1) : ℝ) := by
      have hle_nat : 2 ^ (2 * k + 2) ≤ (2 * k + 3) * (2 * k + 2).choose (k + 1) := by
        calc 2 ^ (2 * k + 2) = ∑ i ∈ range (2 * k + 3), (2 * k + 2).choose i :=
              (Nat.sum_range_choose (2 * k + 2)).symm
          _ ≤ ∑ _ ∈ range (2 * k + 3), (2 * k + 2).choose (k + 1) := sum_le_sum fun i _ ↦ by
              simpa [show (2 * k + 2) / 2 = k + 1 by omega] using
                Nat.choose_le_middle i (2 * k + 2)
          _ = (2 * k + 3) * (2 * k + 2).choose (k + 1) := by simp
      have hcast : ((2 ^ (2 * k + 2) : ℕ) : ℝ) ≤
          (((2 * k + 3) * (2 * k + 2).choose (k + 1) : ℕ) : ℝ) := by exact_mod_cast hle_nat
      push_cast at hcast
      rwa [show (2 : ℝ) ^ (2 * k + 2) = (4 : ℝ) ^ (k + 1) by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]; ring_nf] at hcast
    rw [heq, le_div_iff₀ (by positivity), mul_right_comm, mul_inv_le_iff₀ (by positivity)]
    have hpow : (4 : ℝ) ^ (k + 1) = 4 * (4 : ℝ) ^ k := by rw [pow_succ]; ring
    have h4nn : (0 : ℝ) ≤ (4 : ℝ) ^ k := by positivity
    have hpoly : (1 / 2 : ℝ) * ((k : ℝ) + 2) * (2 * (k : ℝ) + 3) ≤ 4 * ((k : ℝ) + 1) ^ 2 := by
      nlinarith [Nat.cast_nonneg (α := ℝ) k]
    have h1 : (2 * (k : ℝ) + 3) * ((1 / 2 : ℝ) * ((4 : ℝ) ^ k * ((k : ℝ) + 2))) ≤
        ((4 : ℝ) ^ (k + 1)) * ((k : ℝ) + 1) ^ 2 := by rw [hpow]; nlinarith [h4nn, hpoly]
    have h2 : ((4 : ℝ) ^ (k + 1)) * ((k : ℝ) + 1) ^ 2 ≤
        (2 * (k : ℝ) + 3) * (((2 * k + 2).choose (k + 1) : ℝ) * ((k : ℝ) + 1) *
          ((k : ℝ) + 1)) := by
      calc ((4 : ℝ) ^ (k + 1)) * ((k : ℝ) + 1) ^ 2
          ≤ ((2 * (k : ℝ) + 3) * ((2 * k + 2).choose (k + 1) : ℝ)) * ((k : ℝ) + 1) ^ 2 := by
            gcongr
        _ = (2 * (k : ℝ) + 3) * (((2 * k + 2).choose (k + 1) : ℝ) * ((k : ℝ) + 1) *
              ((k : ℝ) + 1)) := by ring
    nlinarith [show (0 : ℝ) < 2 * (k : ℝ) + 3 by positivity]
  have hnot_harm : ¬ Summable (fun k : ℕ ↦ (1 / 2 : ℝ) * ((k : ℝ) + 1)⁻¹) := fun hs ↦ by
    have hs1 : Summable (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) := by
      simpa [mul_assoc] using hs.mul_left (2 : ℝ)
    exact Real.not_summable_natCast_inv
      ((summable_nat_add_iff (f := fun k : ℕ ↦ (k : ℝ)⁻¹) 1).mp
        (by simpa [Nat.cast_add] using hs1))
  have hnot_rhs : ¬ Summable (generalizedCoeff ![3 / 2, (2 : ℝ), 2] ![2, 3] (4 * (1 / 4))) :=
    fun hs ↦ hnot_harm (hs.of_nonneg_of_le (fun _ ↦ by positivity) hge)
  refine ⟨fun hLHS ↦ hnot_harm ?_, hnot_rhs⟩
  have hrow_sum : ∀ n : ℕ, HasSum (fun k : ℕ ↦ diagVandermondeTerm (2 : ℝ) (1 / 4) n k)
      (((ascPochhammer ℝ n).eval (2 : ℝ)) ^ 2 / ((n ! : ℝ) * ((n + 1)! : ℝ)) *
        (1 / 4 : ℝ) ^ n * ordinaryHypergeometric (2 + (n : ℝ)) (2 + (n : ℝ)) 2 (1 / 4)) :=
    fun n ↦ diagVandermondeTerm_row_hasSum (2 : ℝ) (by norm_num) n
  have hnonneg : ∀ n k : ℕ, 0 ≤ diagVandermondeTerm (2 : ℝ) (1 / 4) n k := fun n k ↦ by
    dsimp only [diagVandermondeTerm]; positivity
  have hLHS_nn : ∀ n : ℕ, 0 ≤ ((ascPochhammer ℝ n).eval (2 : ℝ)) ^ 2 /
      ((n ! : ℝ) * ((n + 1)! : ℝ)) * (1 / 4 : ℝ) ^ n *
      ordinaryHypergeometric (2 + (n : ℝ)) (2 + (n : ℝ)) 2 (1 / 4) := fun n ↦ by
    rw [← (hrow_sum n).tsum_eq]; exact tsum_nonneg fun k ↦ hnonneg n k
  exact summable_of_sum_range_le
    (c := ∑' n : ℕ, ((ascPochhammer ℝ n).eval (2 : ℝ)) ^ 2 / ((n ! : ℝ) * ((n + 1)! : ℝ)) *
      (1 / 4 : ℝ) ^ n * ordinaryHypergeometric (2 + (n : ℝ)) (2 + (n : ℝ)) 2 (1 / 4))
    (fun _ ↦ by positivity) fun M ↦ by
    cases M with
    | zero => simp only [sum_range_zero]; exact tsum_nonneg hLHS_nn
    | succ M =>
      let A : Finset (Σ N : ℕ, ℕ) := (range (M + 1)).sigma (fun N ↦ range (N + 1))
      let idxMap : (Σ N : ℕ, ℕ) → ℕ × ℕ := fun x ↦ (x.2, x.1 - x.2)
      calc ∑ N ∈ range (M + 1), (1 / 2 : ℝ) * ((N : ℝ) + 1)⁻¹
        ≤ ∑ N ∈ range (M + 1),
            generalizedCoeff ![3 / 2, (2 : ℝ), 2] ![2, 3] (4 * (1 / 4)) N :=
          sum_le_sum fun N _ ↦ hge N
      _ = ∑ N ∈ range (M + 1), ∑ n ∈ range (N + 1),
            diagVandermondeTerm (2 : ℝ) (1 / 4) n (N - n) :=
          sum_congr rfl fun N _ ↦ by
            rw [← diagVandermonde_sigma_sum_eq (2 : ℝ) (1 / 4) N,
              Fin.sum_univ_eq_sum_range (fun n ↦ diagVandermondeTerm (2 : ℝ) (1 / 4) n (N - n))]
      _ = ∑ x ∈ A, diagVandermondeTerm (2 : ℝ) (1 / 4) (idxMap x).1 (idxMap x).2 :=
          (sum_sigma (range (M + 1)) (fun N ↦ range (N + 1))
            (fun x ↦ diagVandermondeTerm (2 : ℝ) (1 / 4) x.2 (x.1 - x.2))).symm
      _ = ∑ p ∈ A.image idxMap, diagVandermondeTerm (2 : ℝ) (1 / 4) p.1 p.2 := by
          rw [sum_image]; intro x hx y hy hxy
          rcases x with ⟨a, b⟩; rcases y with ⟨c, d⟩
          simp only [A, Finset.mem_coe, mem_sigma, Finset.mem_range] at hx hy
          have h1 : b = d := congrArg Prod.fst hxy
          have h2 : a - b = c - d := congrArg Prod.snd hxy
          obtain rfl : b = d := h1; obtain rfl : a = c := by omega
          exact Sigma.ext rfl (heq_of_eq rfl)
      _ ≤ ∑ p ∈ range (M + 1) ×ˢ range (M + 1),
            diagVandermondeTerm (2 : ℝ) (1 / 4) p.1 p.2 := by
          refine sum_le_sum_of_subset_of_nonneg ?_ fun p _ _ ↦ hnonneg p.1 p.2
          intro p hp; rcases mem_image.mp hp with ⟨x, hx, rfl⟩
          simp only [A, mem_sigma, Finset.mem_range] at hx
          simp only [mem_product, Finset.mem_range, idxMap]; omega
      _ = ∑ n ∈ range (M + 1), ∑ k ∈ range (M + 1),
            diagVandermondeTerm (2 : ℝ) (1 / 4) n k := sum_product' _ _ _
      _ ≤ ∑ n ∈ range (M + 1), ((ascPochhammer ℝ n).eval (2 : ℝ)) ^ 2 /
            ((n ! : ℝ) * ((n + 1)! : ℝ)) * (1 / 4 : ℝ) ^ n *
            ordinaryHypergeometric (2 + (n : ℝ)) (2 + (n : ℝ)) 2 (1 / 4) :=
          sum_le_sum fun n _ ↦ by
            rw [← (hrow_sum n).tsum_eq]
            exact (hrow_sum n).summable.sum_le_tsum (range (M + 1)) fun k _ ↦ hnonneg n k
      _ ≤ ∑' n : ℕ, ((ascPochhammer ℝ n).eval (2 : ℝ)) ^ 2 / ((n ! : ℝ) * ((n + 1)! : ℝ)) *
            (1 / 4 : ℝ) ^ n * ordinaryHypergeometric (2 + (n : ℝ)) (2 + (n : ℝ)) 2 (1 / 4) :=
          hLHS.sum_le_tsum (range (M + 1)) fun n _ ↦ hLHS_nn n

end Hypergeometric

end
