module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Cornu--Bloch Spinor Propagator and Volterra Equation

This module constructs the complexified $SU(2)$ spinor propagator associated with the Cornu--Bloch
sphere ODE
$$U'(s) = -\frac{\mu}{4} e^{-i s^2} V(s), \qquad V'(s) = e^{i s^2} U(s),$$
proves uniqueness, the conserved bilinear invariant, reflection and doubling symmetries, and the
Volterra integral equation for the diagonal propagator
$$Z(\mu; a, b) = 2\, U_a(\mu, b)\, \overline{U_a(\bar\mu, b)} - 1.$$

## Main declarations

- `Complex.cornuSpinorU`, `Complex.cornuSpinorV`: entire-in-$\mu$ fundamental spinor solutions
  satisfying $U_a(\mu, a) = 1$, $V_a(\mu, a) = 0$.
- `Complex.hasDerivAt_cornuSpinorU`, `Complex.hasDerivAt_cornuSpinorV`,
  `Complex.hasDerivAt_cornuSpinorU_adj`, `Complex.hasDerivAt_cornuSpinorV_adj`,
  `Complex.cornuSpinor_ode_unique_zero`, `Complex.cornuSpinor_bilinear_const`,
  `Complex.cornuSpinor_bilinear_eq_one`, `Complex.cornuSpinorU_zero_neg`,
  `Complex.cornuSpinorV_zero_neg`: spinor ODE, uniqueness, conserved bilinear invariant, and parity
  symmetries.
- `Complex.cornuSphereZ`, `Complex.cornuSphereZ_def`, `Complex.cornuSphereZ_self`,
  `Complex.cornuSphereZ_zero_param`, `Complex.cornuSphereZ_eq_sub`,
  `Complex.cornuSphereZ_neg_zero`, `Complex.cornuSphereZ_neg_self`,
  `Complex.cornuSphereZ_ofReal_im`, `Complex.continuous_cornuSphereZ`,
  `Complex.cornuSphereZ_volterra_eq`: complexified Cornu--Bloch sphere propagator, reflection and
  doubling identities, and Volterra integral equation.
- `Real.cornuSphereZ`, `Real.cornuSphereZ_def`, `Real.ofReal_cornuSphereZ`,
  `Real.cornuSphereZ_self`, `Real.cornuSphereZ_zero_lam`, `Real.cornuSphereZ_neg_zero`,
  `Real.cornuSphereZ_neg_self`: real Cornu--Bloch sphere propagator and its symmetries.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set
open scoped Nat Real Topology

namespace Complex

/-! ### Volterra-series construction of the fundamental spinors -/

private noncomputable def spinorUCoeff : ℕ → ℝ → ℝ → ℂ
  | 0, _, _ => 1
  | k + 1, a, s =>
    ∫ t in a..s, Complex.exp (-Complex.I * (t : ℂ) ^ 2) *
      (∫ u in a..t, Complex.exp (Complex.I * (u : ℂ) ^ 2) * spinorUCoeff k a u)

private noncomputable def spinorVCoeff (k : ℕ) (a s : ℝ) : ℂ :=
  ∫ t in a..s, Complex.exp (Complex.I * (t : ℂ) ^ 2) * spinorUCoeff k a t

private lemma spinorUCoeff_zero (a s : ℝ) : spinorUCoeff 0 a s = 1 := rfl

private lemma spinorUCoeff_succ (k : ℕ) (a s : ℝ) :
    spinorUCoeff (k + 1) a s =
      ∫ t in a..s, Complex.exp (-Complex.I * (t : ℂ) ^ 2) * spinorVCoeff k a t := rfl

private lemma spinorUCoeff_self_succ (k : ℕ) (a : ℝ) : spinorUCoeff (k + 1) a a = 0 := by
  simp [spinorUCoeff_succ]

private lemma spinorVCoeff_self (k : ℕ) (a : ℝ) : spinorVCoeff k a a = 0 := by
  simp [spinorVCoeff]

private lemma continuous_spinorUCoeff (k : ℕ) (a : ℝ) : Continuous (spinorUCoeff k a) := by
  induction k with
  | zero => exact continuous_const
  | succ k ih =>
    have hV : Continuous (spinorVCoeff k a) := by
      refine intervalIntegral.continuous_primitive (fun x y ↦ ?_) a
      exact (Continuous.mul (by fun_prop) ih).intervalIntegrable x y
    refine intervalIntegral.continuous_primitive (fun x y ↦ ?_) a
    exact (Continuous.mul (by fun_prop) hV).intervalIntegrable x y

private lemma continuous_spinorVCoeff (k : ℕ) (a : ℝ) : Continuous (spinorVCoeff k a) := by
  refine intervalIntegral.continuous_primitive (fun x y ↦ ?_) a
  exact (Continuous.mul (by fun_prop) (continuous_spinorUCoeff k a)).intervalIntegrable x y

private lemma hasDerivAt_spinorVCoeff (k : ℕ) (a s : ℝ) :
    HasDerivAt (spinorVCoeff k a)
      (Complex.exp (Complex.I * (s : ℂ) ^ 2) * spinorUCoeff k a s) s :=
  (Continuous.mul (by fun_prop) (continuous_spinorUCoeff k a)).integral_hasStrictDerivAt
    a s |>.hasDerivAt

private lemma hasDerivAt_spinorUCoeff_succ (k : ℕ) (a s : ℝ) :
    HasDerivAt (spinorUCoeff (k + 1) a)
      (Complex.exp (-Complex.I * (s : ℂ) ^ 2) * spinorVCoeff k a s) s :=
  (Continuous.mul (by fun_prop) (continuous_spinorVCoeff k a)).integral_hasStrictDerivAt
    a s |>.hasDerivAt

private lemma norm_exp_I_mul_sq (t : ℝ) : ‖Complex.exp (Complex.I * (t : ℂ) ^ 2)‖ = 1 := by
  rw [show Complex.I * (t : ℂ) ^ 2 = ((t ^ 2 : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I (t ^ 2)

private lemma norm_exp_neg_I_mul_sq (t : ℝ) : ‖Complex.exp (-Complex.I * (t : ℂ) ^ 2)‖ = 1 := by
  rw [show -Complex.I * (t : ℂ) ^ 2 = ((-(t ^ 2) : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I (-(t ^ 2))

private lemma intervalIntegral_abs_sub_pow (n : ℕ) (a s : ℝ) :
    ∫ t in a..s, |t - a| ^ n / (n.factorial : ℝ) ≤ |s - a| ^ (n + 1) / ((n + 1).factorial : ℝ) := by
  rcases le_total a s with has | hsa
  · have hEq : ∀ t ∈ uIcc a s, |t - a| ^ n / (n.factorial : ℝ) =
        (t - a) ^ n / (n.factorial : ℝ) := fun t ht ↦ by
      rw [uIcc_of_le has] at ht; rw [abs_of_nonneg (sub_nonneg.mpr ht.1)]
    rw [intervalIntegral.integral_congr hEq, abs_of_nonneg (sub_nonneg.mpr has)]
    have hderiv : ∀ t ∈ uIcc a s, HasDerivAt
        (fun x : ℝ ↦ (x - a) ^ (n + 1) / ((n + 1).factorial : ℝ))
        ((t - a) ^ n / (n.factorial : ℝ)) t := fun t _ ↦ by
      have h1 : HasDerivAt (fun x : ℝ ↦ (x - a) ^ (n + 1)) ((n + 1 : ℝ) * (t - a) ^ n) t := by
        simpa using ((hasDerivAt_id t).sub_const a).fun_pow (n + 1)
      refine (h1.div_const ((n + 1).factorial : ℝ)).congr_deriv ?_
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
      have hnf : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
      field_simp [hn1, hnf]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((by fun_prop : Continuous fun x : ℝ ↦ (x - a) ^ n / (n.factorial : ℝ)).intervalIntegrable
        a s)]
    simp
  · have hnonpos : ∫ t in a..s, |t - a| ^ n / (n.factorial : ℝ) ≤ 0 := by
      rw [intervalIntegral.integral_symm, neg_nonpos]
      exact intervalIntegral.integral_nonneg hsa fun t _ ↦ by positivity
    exact hnonpos.trans (by positivity)

private lemma norm_integral_step_bound {f : ℝ → ℂ} {n : ℕ} {a s : ℝ}
    (hf_bound : ∀ t, ‖f t‖ ≤ |t - a| ^ n / (n.factorial : ℝ)) :
    ‖∫ t in a..s, f t‖ ≤ |s - a| ^ (n + 1) / ((n + 1).factorial : ℝ) := by
  have hcont : Continuous fun t : ℝ ↦ |t - a| ^ n / (n.factorial : ℝ) := by fun_prop
  rcases le_total a s with has | hsa
  · exact (intervalIntegral.norm_integral_le_of_norm_le has
      (Eventually.of_forall fun t _ ↦ hf_bound t) (hcont.intervalIntegrable a s)).trans
      (intervalIntegral_abs_sub_pow n a s)
  · rw [intervalIntegral.integral_symm, norm_neg]
    refine (intervalIntegral.norm_integral_le_of_norm_le hsa
      (Eventually.of_forall fun t _ ↦ hf_bound t) (hcont.intervalIntegrable s a)).trans ?_
    have hEq : ∀ t ∈ uIcc s a, |t - a| ^ n / (n.factorial : ℝ) =
        (a - t) ^ n / (n.factorial : ℝ) := fun t ht ↦ by
      rw [uIcc_of_le hsa] at ht
      rw [abs_of_nonpos (sub_nonpos.mpr ht.2), neg_sub]
    rw [intervalIntegral.integral_congr hEq, abs_of_nonpos (sub_nonpos.mpr hsa), neg_sub]
    have hderiv : ∀ t ∈ uIcc s a, HasDerivAt
        (fun x : ℝ ↦ -((a - x) ^ (n + 1) / ((n + 1).factorial : ℝ)))
        ((a - t) ^ n / (n.factorial : ℝ)) t := fun t _ ↦ by
      have h1 : HasDerivAt (fun x : ℝ ↦ (a - x) ^ (n + 1))
          (-((n + 1 : ℝ) * (a - t) ^ n)) t := by
        simpa using ((hasDerivAt_const t a).fun_sub (hasDerivAt_id t)).fun_pow (n + 1)
      refine (h1.div_const ((n + 1).factorial : ℝ)).neg.congr_deriv ?_
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
      have hnf : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
      field_simp [hn1, hnf]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((by fun_prop : Continuous fun x : ℝ ↦ (a - x) ^ n / (n.factorial : ℝ)).intervalIntegrable
        s a)]
    simp

private lemma norm_spinorUCoeff_le (k : ℕ) (a s : ℝ) :
    ‖spinorUCoeff k a s‖ ≤ |s - a| ^ (2 * k) / ((2 * k).factorial : ℝ) := by
  induction k generalizing s with
  | zero => simp [spinorUCoeff_zero]
  | succ k ih =>
    have hV : ∀ t, ‖spinorVCoeff k a t‖ ≤ |t - a| ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ) := by
      intro t
      refine norm_integral_step_bound fun u ↦ ?_
      rw [norm_mul, norm_exp_I_mul_sq, one_mul]
      exact ih u
    rw [spinorUCoeff_succ, show 2 * (k + 1) = (2 * k + 1) + 1 by omega]
    refine norm_integral_step_bound fun t ↦ ?_
    rw [norm_mul, norm_exp_neg_I_mul_sq, one_mul]
    exact hV t

private lemma norm_spinorVCoeff_le (k : ℕ) (a s : ℝ) :
    ‖spinorVCoeff k a s‖ ≤ |s - a| ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ) := by
  refine norm_integral_step_bound fun u ↦ ?_
  rw [norm_mul, norm_exp_I_mul_sq, one_mul]
  exact norm_spinorUCoeff_le k a u

private lemma summable_spinorU_term (μ : ℂ) (a s : ℝ) :
    Summable fun k : ℕ ↦ (-(μ / 4)) ^ k * spinorUCoeff k a s := by
  refine Summable.of_norm_bounded
      (g := fun k : ℕ ↦ (‖μ / 4‖ * |s - a| ^ 2) ^ k / (k.factorial : ℝ))
      (Real.summable_pow_div_factorial _) fun k ↦ ?_
  rw [norm_mul, norm_pow, norm_neg]
  refine (mul_le_mul_of_nonneg_left (norm_spinorUCoeff_le k a s) (by positivity)).trans ?_
  have hfac : (k.factorial : ℝ) ≤ ((2 * k).factorial : ℝ) :=
    Nat.cast_le.mpr (Nat.factorial_le (by omega))
  rw [mul_pow, ← pow_mul, mul_div_assoc, show 2 * k = k * 2 by omega] at *
  gcongr

private lemma summable_spinorV_term (μ : ℂ) (a s : ℝ) :
    Summable fun k : ℕ ↦ (-(μ / 4)) ^ k * spinorVCoeff k a s := by
  refine Summable.of_norm_bounded
      (g := fun k : ℕ ↦ |s - a| * ((‖μ / 4‖ * |s - a| ^ 2) ^ k / (k.factorial : ℝ)))
      ((Real.summable_pow_div_factorial _).mul_left _) fun k ↦ ?_
  rw [norm_mul, norm_pow, norm_neg]
  refine (mul_le_mul_of_nonneg_left (norm_spinorVCoeff_le k a s) (by positivity)).trans ?_
  have hfac : (k.factorial : ℝ) ≤ ((2 * k + 1).factorial : ℝ) :=
    Nat.cast_le.mpr (Nat.factorial_le (by omega))
  have hpow : |s - a| ^ (2 * k + 1) = (|s - a| ^ 2) ^ k * |s - a| := by
    rw [pow_succ, ← pow_mul, mul_comm 2 k]
  rw [hpow, mul_pow]
  calc
    ‖μ / 4‖ ^ k * ((|s - a| ^ 2) ^ k * |s - a| / ((2 * k + 1).factorial : ℝ))
        = |s - a| * (‖μ / 4‖ ^ k * (|s - a| ^ 2) ^ k / ((2 * k + 1).factorial : ℝ)) := by ring
    _ ≤ |s - a| * (‖μ / 4‖ ^ k * (|s - a| ^ 2) ^ k / (k.factorial : ℝ)) := by gcongr

/-- First component `U_a(μ, s)` of the fundamental Cornu--Bloch spinor solution satisfying
`U' = -(μ / 4) * exp (-i s^2) * V`, `V' = exp (i s^2) * U` with `U_a(μ, a) = 1`, `V_a(μ, a) = 0`. -/
def cornuSpinorU (μ : ℂ) (a s : ℝ) : ℂ :=
  ∑' k : ℕ, (-(μ / 4)) ^ k * spinorUCoeff k a s

/-- Second component `V_a(μ, s)` of the fundamental Cornu--Bloch spinor solution satisfying
`U' = -(μ / 4) * exp (-i s^2) * V`, `V' = exp (i s^2) * U` with `U_a(μ, a) = 1`, `V_a(μ, a) = 0`. -/
def cornuSpinorV (μ : ℂ) (a s : ℝ) : ℂ :=
  ∑' k : ℕ, (-(μ / 4)) ^ k * spinorVCoeff k a s

@[simp]
theorem cornuSpinorU_self (μ : ℂ) (a : ℝ) : cornuSpinorU μ a a = 1 := by
  rw [cornuSpinorU, tsum_eq_single 0]
  · simp [spinorUCoeff_zero]
  · intro k hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
    simp [spinorUCoeff_self_succ]

@[simp]
theorem cornuSpinorV_self (μ : ℂ) (a : ℝ) : cornuSpinorV μ a a = 0 := by
  simp [cornuSpinorV, spinorVCoeff_self]

@[simp]
theorem cornuSpinorU_zero_param (a s : ℝ) : cornuSpinorU 0 a s = 1 := by
  rw [cornuSpinorU, tsum_eq_single 0]
  · simp [spinorUCoeff_zero]
  · intro k hk; simp [hk]

/-- Derivative of `cornuSpinorV μ a` with respect to `s`: `V'(s) = exp (i s^2) * U(s)`. -/
theorem hasDerivAt_cornuSpinorV (μ : ℂ) (a s : ℝ) :
    HasDerivAt (cornuSpinorV μ a)
      (Complex.exp (Complex.I * (s : ℂ) ^ 2) * cornuSpinorU μ a s) s := by
  set R : ℝ := |s - a| + 1
  have hR_pos : 0 < R := by positivity
  let bound : ℕ → ℝ := fun k ↦ (‖μ / 4‖ * R ^ 2) ^ k / (k.factorial : ℝ)
  have hsum_bound : Summable bound := Real.summable_pow_div_factorial _
  have hderiv : ∀ k : ℕ, ∀ x ∈ Metric.ball s 1,
      HasDerivAt (fun t : ℝ ↦ (-(μ / 4)) ^ k * spinorVCoeff k a t)
        ((-(μ / 4)) ^ k * (Complex.exp (Complex.I * (x : ℂ) ^ 2) * spinorUCoeff k a x)) x :=
    fun k x _ ↦ (hasDerivAt_spinorVCoeff k a x).const_mul _
  have hbound : ∀ k : ℕ, ∀ x ∈ Metric.ball s 1,
      ‖(-(μ / 4)) ^ k * (Complex.exp (Complex.I * (x : ℂ) ^ 2) * spinorUCoeff k a x)‖ ≤
        bound k := fun k x hx ↦ by
    have hxR : |x - a| ≤ R := by
      have hxs : |x - s| < 1 := by simpa [Metric.mem_ball, Real.dist_eq] using hx
      have htri : |x - a| ≤ |x - s| + |s - a| := by
        simpa [sub_add_sub_cancel] using abs_add_le (x - s) (s - a)
      linarith
    rw [norm_mul, norm_pow, norm_neg, norm_mul, norm_exp_I_mul_sq, one_mul]
    refine (mul_le_mul_of_nonneg_left (norm_spinorUCoeff_le k a x) (by positivity)).trans ?_
    dsimp only [bound]
    have hfac : (k.factorial : ℝ) ≤ ((2 * k).factorial : ℝ) :=
      Nat.cast_le.mpr (Nat.factorial_le (by omega))
    have hpow : |x - a| ^ (2 * k) ≤ (R ^ 2) ^ k := by
      rw [← pow_mul, mul_comm 2 k]; gcongr
    rw [mul_pow, mul_div_assoc]
    gcongr
  have hMain := hasDerivAt_tsum_of_isPreconnected
    (g := fun k t ↦ (-(μ / 4)) ^ k * spinorVCoeff k a t)
    (g' := fun k x ↦ (-(μ / 4)) ^ k * (Complex.exp (Complex.I * (x : ℂ) ^ 2) * spinorUCoeff k a x))
    (u := bound) hsum_bound Metric.isOpen_ball (convex_ball s 1).isPreconnected
    hderiv hbound (Metric.mem_ball_self zero_lt_one) (summable_spinorV_term μ a s)
    (Metric.mem_ball_self zero_lt_one)
  refine hMain.congr_deriv ?_
  rw [cornuSpinorU, ← tsum_mul_left]
  congr 1; ext k; ring

/-- Derivative of `cornuSpinorU μ a` with respect to `s`:
`U'(s) = -(μ / 4) * exp (-i s^2) * V(s)`. -/
theorem hasDerivAt_cornuSpinorU (μ : ℂ) (a s : ℝ) :
    HasDerivAt (cornuSpinorU μ a)
      (-(μ / 4) * Complex.exp (-Complex.I * (s : ℂ) ^ 2) * cornuSpinorV μ a s) s := by
  set R : ℝ := |s - a| + 1
  have hR_pos : 0 < R := by positivity
  let bound : ℕ → ℝ := fun k ↦
    ‖μ / 4‖ * R * ((‖μ / 4‖ * R ^ 2) ^ k / (k.factorial : ℝ))
  have hsum_bound : Summable bound := (Real.summable_pow_div_factorial _).mul_left _
  have hshift : cornuSpinorU μ a = fun t : ℝ ↦
      1 + ∑' k : ℕ, (-(μ / 4)) ^ (k + 1) * spinorUCoeff (k + 1) a t := by
    ext t
    rw [cornuSpinorU, (summable_spinorU_term μ a t).tsum_eq_zero_add]
    simp [spinorUCoeff_zero]
  rw [hshift]
  have hderiv : ∀ k : ℕ, ∀ x ∈ Metric.ball s 1,
      HasDerivAt (fun t : ℝ ↦ (-(μ / 4)) ^ (k + 1) * spinorUCoeff (k + 1) a t)
        ((-(μ / 4)) ^ (k + 1) *
          (Complex.exp (-Complex.I * (x : ℂ) ^ 2) * spinorVCoeff k a x)) x :=
    fun k x _ ↦ (hasDerivAt_spinorUCoeff_succ k a x).const_mul _
  have hbound : ∀ k : ℕ, ∀ x ∈ Metric.ball s 1,
      ‖(-(μ / 4)) ^ (k + 1) *
        (Complex.exp (-Complex.I * (x : ℂ) ^ 2) * spinorVCoeff k a x)‖ ≤ bound k :=
    fun k x hx ↦ by
      have hxR : |x - a| ≤ R := by
        have hxs : |x - s| < 1 := by simpa [Metric.mem_ball, Real.dist_eq] using hx
        have htri : |x - a| ≤ |x - s| + |s - a| := by
          simpa [sub_add_sub_cancel] using abs_add_le (x - s) (s - a)
        linarith
      rw [norm_mul, norm_pow, norm_neg, norm_mul, norm_exp_neg_I_mul_sq, one_mul]
      refine (mul_le_mul_of_nonneg_left (norm_spinorVCoeff_le k a x) (by positivity)).trans ?_
      dsimp only [bound]
      have hfac : (k.factorial : ℝ) ≤ ((2 * k + 1).factorial : ℝ) :=
        Nat.cast_le.mpr (Nat.factorial_le (by omega))
      have hpow : |x - a| ^ (2 * k + 1) = (|x - a| ^ 2) ^ k * |x - a| := by
        rw [pow_succ, ← pow_mul, mul_comm 2 k]
      rw [pow_succ, hpow, mul_pow]
      calc
        ‖μ / 4‖ ^ k * ‖μ / 4‖ *
            ((|x - a| ^ 2) ^ k * |x - a| / ((2 * k + 1).factorial : ℝ))
            = ‖μ / 4‖ * |x - a| *
                (‖μ / 4‖ ^ k * (|x - a| ^ 2) ^ k / ((2 * k + 1).factorial : ℝ)) := by
              ring
        _ ≤ ‖μ / 4‖ * R * (‖μ / 4‖ ^ k * (R ^ 2) ^ k / (k.factorial : ℝ)) := by gcongr
  have hsum_tail : Summable fun k : ℕ ↦ (-(μ / 4)) ^ (k + 1) * spinorUCoeff (k + 1) a s :=
    (summable_spinorU_term μ a s).comp_injective Nat.succ_injective
  have hMain := (hasDerivAt_tsum_of_isPreconnected
    (g := fun k t ↦ (-(μ / 4)) ^ (k + 1) * spinorUCoeff (k + 1) a t)
    (g' := fun k x ↦ (-(μ / 4)) ^ (k + 1) *
      (Complex.exp (-Complex.I * (x : ℂ) ^ 2) * spinorVCoeff k a x))
    (u := bound) hsum_bound Metric.isOpen_ball (convex_ball s 1).isPreconnected
    hderiv hbound (Metric.mem_ball_self zero_lt_one) hsum_tail
    (Metric.mem_ball_self zero_lt_one)).const_add 1
  refine hMain.congr_deriv ?_
  rw [cornuSpinorV, ← tsum_mul_left]
  congr 1; ext k; rw [pow_succ']; ring

/-! ### Uniqueness, conserved bilinear form, and reflection symmetries -/

/-- **Uniqueness for the Cornu--Bloch spinor ODE**: any solution `(U, V)` vanishing at a point `a`
vanishes identically on `ℝ`. -/
theorem cornuSpinor_ode_unique_zero {μ : ℂ} {U V : ℝ → ℂ} {a : ℝ}
    (hU : ∀ s : ℝ, HasDerivAt U (-(μ / 4) * Complex.exp (-Complex.I * (s : ℂ) ^ 2) * V s) s)
    (hV : ∀ s : ℝ, HasDerivAt V (Complex.exp (Complex.I * (s : ℂ) ^ 2) * U s) s)
    (hUa : U a = 0) (hVa : V a = 0) : ∀ s : ℝ, U s = 0 ∧ V s = 0 := by
  let E : ℝ → ℝ := fun s ↦ ‖U s‖ ^ 2 + ‖V s‖ ^ 2
  set C : ℝ := 1 + ‖μ / 4‖
  have hC_nonneg : 0 ≤ C := by positivity
  have hE_deriv : ∀ s : ℝ, HasDerivAt E
      (2 * (star (U s) * (-(μ / 4) * Complex.exp (-Complex.I * (s : ℂ) ^ 2) * V s)).re +
       2 * (star (V s) * (Complex.exp (Complex.I * (s : ℂ) ^ 2) * U s)).re) s := fun s ↦ by
    have hnormSq : ∀ (f : ℝ → ℂ) (f' : ℂ), HasDerivAt f f' s →
        HasDerivAt (fun t ↦ ‖f t‖ ^ 2) (2 * (star (f s) * f').re) s := by
      intro f f' hf
      have hre : HasDerivAt (fun t ↦ (f t).re) f'.re s :=
        Complex.reCLM.hasFDerivAt.comp_hasDerivAt s hf
      have him : HasDerivAt (fun t ↦ (f t).im) f'.im s :=
        Complex.imCLM.hasFDerivAt.comp_hasDerivAt s hf
      have hsq : (fun t ↦ ‖f t‖ ^ 2) = fun t ↦ (f t).re ^ 2 + (f t).im ^ 2 := by
        ext t; rw [Complex.sq_norm, Complex.normSq_apply]; ring
      rw [hsq]
      refine ((hre.fun_pow 2).fun_add (him.fun_pow 2)).congr_deriv ?_
      simp [Complex.mul_re]; ring
    exact (hnormSq U _ (hU s)).fun_add (hnormSq V _ (hV s))
  have hE_bound : ∀ s : ℝ,
      |2 * (star (U s) * (-(μ / 4) * Complex.exp (-Complex.I * (s : ℂ) ^ 2) * V s)).re +
       2 * (star (V s) * (Complex.exp (Complex.I * (s : ℂ) ^ 2) * U s)).re| ≤ C * E s := fun s ↦ by
    have h1 : |(star (U s) * (-(μ / 4) * Complex.exp (-Complex.I * (s : ℂ) ^ 2) * V s)).re| ≤
        ‖μ / 4‖ * (‖U s‖ * ‖V s‖) := by
      refine (Complex.abs_re_le_norm _).trans ?_
      rw [norm_mul, norm_star, norm_mul, norm_mul, norm_neg, norm_exp_neg_I_mul_sq, mul_one]
      exact le_of_eq (by ring)
    have h2 : |(star (V s) * (Complex.exp (Complex.I * (s : ℂ) ^ 2) * U s)).re| ≤
        ‖U s‖ * ‖V s‖ := by
      refine (Complex.abs_re_le_norm _).trans ?_
      rw [norm_mul, norm_star, norm_mul, norm_exp_I_mul_sq, one_mul]
      exact le_of_eq (by ring)
    have hAM : 2 * (‖U s‖ * ‖V s‖) ≤ E s := by
      dsimp only [E]; nlinarith [sq_nonneg (‖U s‖ - ‖V s‖)]
    calc
      |2 * (star (U s) * (-(μ / 4) * Complex.exp (-Complex.I * (s : ℂ) ^ 2) * V s)).re +
        2 * (star (V s) * (Complex.exp (Complex.I * (s : ℂ) ^ 2) * U s)).re|
          ≤ 2 * |(star (U s) * (-(μ / 4) * Complex.exp (-Complex.I * (s : ℂ) ^ 2) * V s)).re| +
            2 * |(star (V s) * (Complex.exp (Complex.I * (s : ℂ) ^ 2) * U s)).re| := by
            refine (abs_add_le _ _).trans ?_
            rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      _ ≤ 2 * (‖μ / 4‖ * (‖U s‖ * ‖V s‖)) + 2 * (‖U s‖ * ‖V s‖) := by linarith
      _ = C * (2 * (‖U s‖ * ‖V s‖)) := by dsimp only [C]; ring
      _ ≤ C * E s := mul_le_mul_of_nonneg_left hAM hC_nonneg
  have hEa : E a = 0 := by simp [E, hUa, hVa]
  intro s
  have hEs_le : E s ≤ 0 := by
    rcases le_total a s with has | hsa
    · let g : ℝ → ℝ := fun t ↦ Real.exp (-C * (t - a)) * E t
      have hg_deriv : ∀ t : ℝ, HasDerivAt g (Real.exp (-C * (t - a)) *
          ((2 * (star (U t) * (-(μ / 4) * Complex.exp (-Complex.I * (t : ℂ) ^ 2) * V t)).re +
            2 * (star (V t) * (Complex.exp (Complex.I * (t : ℂ) ^ 2) * U t)).re) - C * E t)) t :=
        fun t ↦ by
          have hexp : HasDerivAt (fun x ↦ Real.exp (-C * (x - a)))
              (-C * Real.exp (-C * (t - a))) t := by
            have hlin : HasDerivAt (fun x ↦ -C * (x - a)) (-C) t := by
              simpa using ((hasDerivAt_id t).sub_const a).const_mul (-C)
            simpa [mul_comm] using hlin.exp
          exact (hexp.fun_mul (hE_deriv t)).congr_deriv (by ring)
      have hg_anti : Antitone g := antitone_of_deriv_nonpos
        (fun t ↦ (hg_deriv t).differentiableAt) fun t ↦ by
          rw [(hg_deriv t).deriv]
          exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
            (sub_nonpos.mpr ((le_abs_self _).trans (hE_bound t)))
      have hgs : g s ≤ g a := hg_anti has
      have hga : g a = 0 := by simp [g, hEa]
      rw [hga] at hgs
      exact nonpos_of_mul_nonpos_right hgs (Real.exp_pos _)
    · let g : ℝ → ℝ := fun t ↦ Real.exp (C * (t - a)) * E t
      have hg_deriv : ∀ t : ℝ, HasDerivAt g (Real.exp (C * (t - a)) *
          ((2 * (star (U t) * (-(μ / 4) * Complex.exp (-Complex.I * (t : ℂ) ^ 2) * V t)).re +
            2 * (star (V t) * (Complex.exp (Complex.I * (t : ℂ) ^ 2) * U t)).re) + C * E t)) t :=
        fun t ↦ by
          have hexp : HasDerivAt (fun x ↦ Real.exp (C * (x - a)))
              (C * Real.exp (C * (t - a))) t := by
            have hlin : HasDerivAt (fun x ↦ C * (x - a)) C t := by
              simpa using ((hasDerivAt_id t).sub_const a).const_mul C
            simpa [mul_comm] using hlin.exp
          exact (hexp.fun_mul (hE_deriv t)).congr_deriv (by ring)
      have hg_mono : Monotone g := monotone_of_deriv_nonneg
        (fun t ↦ (hg_deriv t).differentiableAt) fun t ↦ by
          rw [(hg_deriv t).deriv]
          have hneg : -(C * E t) ≤
              2 * (star (U t) * (-(μ / 4) * Complex.exp (-Complex.I * (t : ℂ) ^ 2) * V t)).re +
              2 * (star (V t) * (Complex.exp (Complex.I * (t : ℂ) ^ 2) * U t)).re :=
            neg_le_of_neg_le ((neg_le_abs _).trans (hE_bound t))
          exact mul_nonneg (Real.exp_pos _).le (by linarith)
      have hgs : g s ≤ g a := hg_mono hsa
      have hga : g a = 0 := by simp [g, hEa]
      rw [hga] at hgs
      exact nonpos_of_mul_nonpos_right hgs (Real.exp_pos _)
  have hU0 : ‖U s‖ = 0 := by
    have : ‖U s‖ ^ 2 ≤ 0 := by dsimp only [E] at hEs_le; linarith [sq_nonneg ‖V s‖]
    nlinarith [norm_nonneg (U s)]
  have hV0 : ‖V s‖ = 0 := by
    have : ‖V s‖ ^ 2 ≤ 0 := by dsimp only [E] at hEs_le; linarith [sq_nonneg ‖U s‖]
    nlinarith [norm_nonneg (V s)]
  exact ⟨norm_eq_zero.mp hU0, norm_eq_zero.mp hV0⟩

private lemma hasDerivAt_star_comp {f : ℝ → ℂ} {f' : ℂ} {s : ℝ} (hf : HasDerivAt f f' s) :
    HasDerivAt (fun t ↦ star (f t)) (star f') s :=
  Complex.conjCLE.hasFDerivAt.comp_hasDerivAt s hf

/-- Derivative of the adjoint spinor `t ↦ star (U_a(star μ, t))`. -/
theorem hasDerivAt_cornuSpinorU_adj (μ : ℂ) (a s : ℝ) :
    HasDerivAt (fun t ↦ star (cornuSpinorU (star μ) a t))
      (-(μ / 4) * Complex.exp (Complex.I * (s : ℂ) ^ 2) *
        star (cornuSpinorV (star μ) a s)) s := by
  refine (hasDerivAt_star_comp (hasDerivAt_cornuSpinorU (star μ) a s)).congr_deriv ?_
  simp only [star_mul', star_neg, star_div₀, star_ofNat, Complex.star_def,
    ← Complex.exp_conj, map_mul, map_neg, map_pow, Complex.conj_I, Complex.conj_ofReal, neg_neg,
    RingHomCompTriple.comp_apply, RingHom.id_apply]

/-- Derivative of the adjoint spinor `t ↦ star (V_a(star μ, t))`. -/
theorem hasDerivAt_cornuSpinorV_adj (μ : ℂ) (a s : ℝ) :
    HasDerivAt (fun t ↦ star (cornuSpinorV (star μ) a t))
      (Complex.exp (-Complex.I * (s : ℂ) ^ 2) * star (cornuSpinorU (star μ) a s)) s := by
  refine (hasDerivAt_star_comp (hasDerivAt_cornuSpinorV (star μ) a s)).congr_deriv ?_
  simp only [star_mul', Complex.star_def, ← Complex.exp_conj, map_mul, map_pow,
    Complex.conj_I, Complex.conj_ofReal]

/-- **Conserved bilinear pairing** between any solution `(U, V)` of the spinor ODE and any solution
`(Ua, Va)` of the adjoint spinor ODE: `U * Ua + (μ / 4) * V * Va` is constant in `s`. -/
theorem cornuSpinor_bilinear_const {μ : ℂ} {U V Ua Va : ℝ → ℂ}
    (hU : ∀ s : ℝ, HasDerivAt U (-(μ / 4) * Complex.exp (-Complex.I * (s : ℂ) ^ 2) * V s) s)
    (hV : ∀ s : ℝ, HasDerivAt V (Complex.exp (Complex.I * (s : ℂ) ^ 2) * U s) s)
    (hUa : ∀ s : ℝ, HasDerivAt Ua (-(μ / 4) * Complex.exp (Complex.I * (s : ℂ) ^ 2) * Va s) s)
    (hVa : ∀ s : ℝ, HasDerivAt Va (Complex.exp (-Complex.I * (s : ℂ) ^ 2) * Ua s) s) (s t : ℝ) :
    U s * Ua s + (μ / 4) * V s * Va s = U t * Ua t + (μ / 4) * V t * Va t := by
  let B : ℝ → ℂ := fun x ↦ U x * Ua x + (μ / 4) * V x * Va x
  have hB : ∀ x : ℝ, HasDerivAt B 0 x := fun x ↦ by
    have h1 := (hU x).fun_mul (hUa x)
    have h2 := ((hV x).const_mul (μ / 4)).fun_mul (hVa x)
    exact (h1.fun_add h2).congr_deriv (by ring)
  exact is_const_of_deriv_eq_zero (fun x ↦ (hB x).differentiableAt)
    (fun x ↦ (hB x).deriv) s t

/-- **Conserved bilinear invariant** for the fundamental spinor solution:
`U_a(μ, s) * star (U_a(star μ, s)) + (μ / 4) * V_a(μ, s) * star (V_a(star μ, s)) = 1`. -/
theorem cornuSpinor_bilinear_eq_one (μ : ℂ) (a s : ℝ) :
    cornuSpinorU μ a s * star (cornuSpinorU (star μ) a s) +
      (μ / 4) * cornuSpinorV μ a s * star (cornuSpinorV (star μ) a s) = 1 := by
  have h := cornuSpinor_bilinear_const (hasDerivAt_cornuSpinorU μ a) (hasDerivAt_cornuSpinorV μ a)
    (hasDerivAt_cornuSpinorU_adj μ a) (hasDerivAt_cornuSpinorV_adj μ a) s a
  simpa using h

private lemma cornuSpinor_zero_neg (μ : ℂ) (s : ℝ) :
    cornuSpinorU μ 0 (-s) = cornuSpinorU μ 0 s ∧ cornuSpinorV μ 0 (-s) = -cornuSpinorV μ 0 s := by
  let U : ℝ → ℂ := fun t ↦ cornuSpinorU μ 0 (-t) - cornuSpinorU μ 0 t
  let V : ℝ → ℂ := fun t ↦ -cornuSpinorV μ 0 (-t) - cornuSpinorV μ 0 t
  have hU : ∀ t : ℝ, HasDerivAt U (-(μ / 4) * Complex.exp (-Complex.I * (t : ℂ) ^ 2) * V t) t :=
    fun t ↦ by
      have h1 : HasDerivAt (fun x : ℝ ↦ cornuSpinorU μ 0 (-x))
          ((-1 : ℝ) • (-(μ / 4) * Complex.exp (-Complex.I * ((-t : ℝ) : ℂ) ^ 2) *
            cornuSpinorV μ 0 (-t))) t :=
        HasDerivAt.scomp t (hasDerivAt_cornuSpinorU μ 0 (-t)) (hasDerivAt_neg t)
      refine (h1.fun_sub (hasDerivAt_cornuSpinorU μ 0 t)).congr_deriv ?_
      dsimp only [V]; simp only [neg_smul, one_smul, Complex.ofReal_neg, neg_sq]; ring
  have hV : ∀ t : ℝ, HasDerivAt V (Complex.exp (Complex.I * (t : ℂ) ^ 2) * U t) t := fun t ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ -cornuSpinorV μ 0 (-x))
        (-((-1 : ℝ) • (Complex.exp (Complex.I * ((-t : ℝ) : ℂ) ^ 2) *
          cornuSpinorU μ 0 (-t)))) t :=
      (HasDerivAt.scomp t (hasDerivAt_cornuSpinorV μ 0 (-t)) (hasDerivAt_neg t)).neg
    refine (h1.fun_sub (hasDerivAt_cornuSpinorV μ 0 t)).congr_deriv ?_
    dsimp only [U]; simp only [neg_smul, one_smul, neg_neg, Complex.ofReal_neg, neg_sq]; ring
  have h0 := cornuSpinor_ode_unique_zero (a := 0) hU hV (by simp [U]) (by simp [V]) s
  refine ⟨sub_eq_zero.mp h0.1, ?_⟩
  have h02 := h0.2
  dsimp only [V] at h02
  linear_combination -h02

/-- Even symmetry of `cornuSpinorU μ 0`: `U_0(μ, -s) = U_0(μ, s)`. -/
theorem cornuSpinorU_zero_neg (μ : ℂ) (s : ℝ) :
    cornuSpinorU μ 0 (-s) = cornuSpinorU μ 0 s :=
  (cornuSpinor_zero_neg μ s).1

/-- Odd symmetry of `cornuSpinorV μ 0`: `V_0(μ, -s) = -V_0(μ, s)`. -/
theorem cornuSpinorV_zero_neg (μ : ℂ) (s : ℝ) :
    cornuSpinorV μ 0 (-s) = -cornuSpinorV μ 0 s :=
  (cornuSpinor_zero_neg μ s).2

/-- Complexified Cornu--Bloch sphere diagonal propagator
`Z(μ; a, b) = 2 * U_a(μ, b) * star (U_a(star μ, b)) - 1`. -/
def cornuSphereZ (μ : ℂ) (a b : ℝ) : ℂ :=
  2 * cornuSpinorU μ a b * star (cornuSpinorU (star μ) a b) - 1

/-- Defining spinor-product formula for `Complex.cornuSphereZ`. -/
theorem cornuSphereZ_def (μ : ℂ) (a b : ℝ) :
    cornuSphereZ μ a b = 2 * cornuSpinorU μ a b * star (cornuSpinorU (star μ) a b) - 1 := by rfl

@[simp]
theorem cornuSphereZ_self (μ : ℂ) (a : ℝ) : cornuSphereZ μ a a = 1 := by
  simp [cornuSphereZ_def]; norm_num

@[simp]
theorem cornuSphereZ_zero_param (a b : ℝ) : cornuSphereZ 0 a b = 1 := by
  simp [cornuSphereZ_def]; norm_num

/-- Equivalent difference form
`Z(μ; a, b) = U_a(μ, b) * U_a^*(μ, b) - (μ / 4) * V_a(μ, b) * V_a^*(μ, b)`. -/
theorem cornuSphereZ_eq_sub (μ : ℂ) (a b : ℝ) :
    cornuSphereZ μ a b =
      cornuSpinorU μ a b * star (cornuSpinorU (star μ) a b) -
        (μ / 4) * cornuSpinorV μ a b * star (cornuSpinorV (star μ) a b) := by
  have h1 := cornuSpinor_bilinear_eq_one μ a b
  rw [cornuSphereZ_def]
  linear_combination h1

private lemma cornuSpinorU_neg_eq (μ : ℂ) (R s : ℝ) :
    cornuSpinorU μ (-R) s =
      star (cornuSpinorU (star μ) 0 R) * cornuSpinorU μ 0 s -
        (μ / 4) * cornuSpinorV μ 0 R * star (cornuSpinorV (star μ) 0 s) := by
  set A : ℂ := star (cornuSpinorU (star μ) 0 R)
  set B : ℂ := cornuSpinorV μ 0 R
  let U : ℝ → ℂ := fun t ↦ cornuSpinorU μ (-R) t -
    (A * cornuSpinorU μ 0 t - (μ / 4) * B * star (cornuSpinorV (star μ) 0 t))
  let V : ℝ → ℂ := fun t ↦ cornuSpinorV μ (-R) t -
    (A * cornuSpinorV μ 0 t + B * star (cornuSpinorU (star μ) 0 t))
  have hU : ∀ t : ℝ, HasDerivAt U (-(μ / 4) * Complex.exp (-Complex.I * (t : ℂ) ^ 2) * V t) t :=
    fun t ↦ by
      have h1 := hasDerivAt_cornuSpinorU μ (-R) t
      have h2 := (hasDerivAt_cornuSpinorU μ 0 t).const_mul A
      have h3 := (hasDerivAt_cornuSpinorV_adj μ 0 t).const_mul ((μ / 4) * B)
      refine (h1.fun_sub (h2.fun_sub h3)).congr_deriv ?_
      dsimp only [V]; ring
  have hV : ∀ t : ℝ, HasDerivAt V (Complex.exp (Complex.I * (t : ℂ) ^ 2) * U t) t := fun t ↦ by
    have h1 := hasDerivAt_cornuSpinorV μ (-R) t
    have h2 := (hasDerivAt_cornuSpinorV μ 0 t).const_mul A
    have h3 := (hasDerivAt_cornuSpinorU_adj μ 0 t).const_mul B
    refine (h1.fun_sub (h2.fun_add h3)).congr_deriv ?_
    dsimp only [U]; ring
  have hU_init : U (-R) = 0 := by
    dsimp only [U, A, B]
    rw [cornuSpinorU_self, cornuSpinorU_zero_neg, cornuSpinorV_zero_neg, star_neg]
    have h1 := cornuSpinor_bilinear_eq_one μ 0 R
    linear_combination -h1
  have hV_init : V (-R) = 0 := by
    dsimp only [V, A, B]
    rw [cornuSpinorV_self, cornuSpinorV_zero_neg, cornuSpinorU_zero_neg]
    ring
  exact sub_eq_zero.mp (cornuSpinor_ode_unique_zero hU hV hU_init hV_init s).1

/-- Reflection symmetry of the half-line propagator: `Z(μ; -R, 0) = Z(μ; 0, R)`. -/
theorem cornuSphereZ_neg_zero (μ : ℂ) (R : ℝ) :
    cornuSphereZ μ (-R) 0 = cornuSphereZ μ 0 R := by
  have h1 := cornuSpinorU_neg_eq μ R 0
  have h2 := cornuSpinorU_neg_eq (star μ) R 0
  simp only [cornuSpinorU_self, cornuSpinorV_self, mul_one, star_zero, mul_zero, sub_zero,
    star_star] at h1 h2
  rw [cornuSphereZ_def, cornuSphereZ_def, h1, h2, star_star]
  ring

/-- Doubling identity for the symmetric propagator:
`Z(μ; -R, R) = 2 * Z(μ; 0, R) ^ 2 - 1`. -/
theorem cornuSphereZ_neg_self (μ : ℂ) (R : ℝ) :
    cornuSphereZ μ (-R) R = 2 * cornuSphereZ μ 0 R ^ 2 - 1 := by
  have h1 : cornuSpinorU μ (-R) R = cornuSphereZ μ 0 R := by
    rw [cornuSpinorU_neg_eq μ R R, cornuSphereZ_eq_sub μ 0 R]; ring
  have h2 : star (cornuSpinorU (star μ) (-R) R) = cornuSphereZ μ 0 R := by
    have h2' := cornuSpinorU_neg_eq (star μ) R R
    rw [h2', star_sub, star_mul', star_mul', star_mul', star_star, star_div₀, star_ofNat,
      star_star, star_star, cornuSphereZ_eq_sub μ 0 R]
    ring
  rw [cornuSphereZ_def, h1, h2]; ring

/-- For real parameter `μ : ℝ`, `Complex.cornuSphereZ (μ : ℂ) a b` is real. -/
theorem cornuSphereZ_ofReal_im (μ a b : ℝ) : (cornuSphereZ (μ : ℂ) a b).im = 0 := by
  rw [cornuSphereZ_def, Complex.star_def, Complex.conj_ofReal]
  have h : cornuSpinorU (μ : ℂ) a b * starRingEnd ℂ (cornuSpinorU (μ : ℂ) a b) =
      ((‖cornuSpinorU (μ : ℂ) a b‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  rw [mul_assoc, h]
  simp only [Complex.sub_im, Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat,
    Complex.ofReal_im, Complex.one_im]
  ring

/-- `cornuSphereZ μ a` is continuous in its upper endpoint `b`. -/
@[fun_prop]
theorem continuous_cornuSphereZ (μ : ℂ) (a : ℝ) : Continuous (cornuSphereZ μ a) := by
  have hU : Continuous (cornuSpinorU μ a) :=
    continuous_iff_continuousAt.mpr fun s ↦ (hasDerivAt_cornuSpinorU μ a s).continuousAt
  have hUa : Continuous (fun s ↦ star (cornuSpinorU (star μ) a s)) :=
    continuous_iff_continuousAt.mpr fun s ↦ (hasDerivAt_cornuSpinorU_adj μ a s).continuousAt
  change Continuous fun b ↦ 2 * cornuSpinorU μ a b * star (cornuSpinorU (star μ) a b) - 1
  fun_prop

/-- **Volterra integral equation for `Complex.cornuSphereZ`**:
`Z(μ; a, b) = 1 - μ * ∫ s₁ in a..b, ∫ s₂ in a..s₁, cos(s₁² - s₂²) * Z(μ; a, s₂)`. -/
theorem cornuSphereZ_volterra_eq (μ : ℂ) (a b : ℝ) :
    cornuSphereZ μ a b =
      1 - μ * ∫ s₁ in a..b, ∫ s₂ in a..s₁,
        (Real.cos (s₁ ^ 2 - s₂ ^ 2) : ℂ) * cornuSphereZ μ a s₂ := by
  let P : ℝ → ℂ := fun s ↦ cornuSpinorU μ a s * star (cornuSpinorV (star μ) a s)
  let Q : ℝ → ℂ := fun s ↦ cornuSpinorV μ a s * star (cornuSpinorU (star μ) a s)
  have hP_deriv : ∀ s : ℝ, HasDerivAt P
      (Complex.exp (-Complex.I * (s : ℂ) ^ 2) * cornuSphereZ μ a s) s := fun s ↦ by
    refine ((hasDerivAt_cornuSpinorU μ a s).fun_mul
      (hasDerivAt_cornuSpinorV_adj μ a s)).congr_deriv ?_
    rw [cornuSphereZ_eq_sub]; ring
  have hQ_deriv : ∀ s : ℝ, HasDerivAt Q
      (Complex.exp (Complex.I * (s : ℂ) ^ 2) * cornuSphereZ μ a s) s := fun s ↦ by
    refine ((hasDerivAt_cornuSpinorV μ a s).fun_mul
      (hasDerivAt_cornuSpinorU_adj μ a s)).congr_deriv ?_
    rw [cornuSphereZ_eq_sub]; ring
  have hZ_deriv : ∀ s : ℝ, HasDerivAt (cornuSphereZ μ a)
      (-(μ / 2) * (Complex.exp (-Complex.I * (s : ℂ) ^ 2) * Q s +
        Complex.exp (Complex.I * (s : ℂ) ^ 2) * P s)) s := fun s ↦ by
    have h1 : HasDerivAt (fun t ↦ 2 * cornuSpinorU μ a t * star (cornuSpinorU (star μ) a t) - 1)
        (-(μ / 2) * (Complex.exp (-Complex.I * (s : ℂ) ^ 2) * Q s +
          Complex.exp (Complex.I * (s : ℂ) ^ 2) * P s)) s := by
      refine ((((hasDerivAt_cornuSpinorU μ a s).const_mul 2).fun_mul
        (hasDerivAt_cornuSpinorU_adj μ a s)).sub_const 1).congr_deriv ?_
      dsimp only [P, Q]; ring
    exact h1
  have hP_eq : ∀ s : ℝ, P s =
      ∫ s₂ in a..s, Complex.exp (-Complex.I * (s₂ : ℂ) ^ 2) * cornuSphereZ μ a s₂ := fun s ↦ by
    have hint : IntervalIntegrable
        (fun s₂ ↦ Complex.exp (-Complex.I * (s₂ : ℂ) ^ 2) * cornuSphereZ μ a s₂) volume a s :=
      (Continuous.mul (by fun_prop) (continuous_cornuSphereZ μ a)).intervalIntegrable a s
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hP_deriv x) hint
    simpa [P] using h.symm
  have hQ_eq : ∀ s : ℝ, Q s =
      ∫ s₂ in a..s, Complex.exp (Complex.I * (s₂ : ℂ) ^ 2) * cornuSphereZ μ a s₂ := fun s ↦ by
    have hint : IntervalIntegrable
        (fun s₂ ↦ Complex.exp (Complex.I * (s₂ : ℂ) ^ 2) * cornuSphereZ μ a s₂) volume a s :=
      (Continuous.mul (by fun_prop) (continuous_cornuSphereZ μ a)).intervalIntegrable a s
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hQ_deriv x) hint
    simpa [Q] using h.symm
  have hcomb : ∀ s₁ : ℝ,
      (Complex.exp (-Complex.I * (s₁ : ℂ) ^ 2) * Q s₁ +
        Complex.exp (Complex.I * (s₁ : ℂ) ^ 2) * P s₁) =
      2 * ∫ s₂ in a..s₁, (Real.cos (s₁ ^ 2 - s₂ ^ 2) : ℂ) * cornuSphereZ μ a s₂ := fun s₁ ↦ by
    have hI1 : IntervalIntegrable (fun s₂ : ℝ ↦
        Complex.exp (-Complex.I * (s₁ : ℂ) ^ 2) *
          (Complex.exp (Complex.I * (s₂ : ℂ) ^ 2) * cornuSphereZ μ a s₂)) volume a s₁ :=
      ((Continuous.mul (by fun_prop) (continuous_cornuSphereZ μ a)).const_mul _).intervalIntegrable
        a s₁
    have hI2 : IntervalIntegrable (fun s₂ : ℝ ↦
        Complex.exp (Complex.I * (s₁ : ℂ) ^ 2) *
          (Complex.exp (-Complex.I * (s₂ : ℂ) ^ 2) * cornuSphereZ μ a s₂)) volume a s₁ :=
      ((Continuous.mul (by fun_prop) (continuous_cornuSphereZ μ a)).const_mul _).intervalIntegrable
        a s₁
    rw [hQ_eq s₁, hP_eq s₁, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add hI1 hI2,
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s₂ _ ↦ ?_
    have hcos : 2 * (Real.cos (s₁ ^ 2 - s₂ ^ 2) : ℂ) =
        Complex.exp (-Complex.I * (s₁ : ℂ) ^ 2) * Complex.exp (Complex.I * (s₂ : ℂ) ^ 2) +
        Complex.exp (Complex.I * (s₁ : ℂ) ^ 2) * Complex.exp (-Complex.I * (s₂ : ℂ) ^ 2) := by
      rw [Complex.ofReal_cos, Complex.cos, ← Complex.exp_add, ← Complex.exp_add]
      have he1 : ((s₁ ^ 2 - s₂ ^ 2 : ℝ) : ℂ) * Complex.I =
          Complex.I * (s₁ : ℂ) ^ 2 + -Complex.I * (s₂ : ℂ) ^ 2 := by push_cast; ring
      have he2 : -((s₁ ^ 2 - s₂ ^ 2 : ℝ) : ℂ) * Complex.I =
          -Complex.I * (s₁ : ℂ) ^ 2 + Complex.I * (s₂ : ℂ) ^ 2 := by push_cast; ring
      rw [he1, he2]; ring
    linear_combination -cornuSphereZ μ a s₂ * hcos
  have hP_cont : Continuous P :=
    continuous_iff_continuousAt.mpr fun s ↦ (hP_deriv s).continuousAt
  have hQ_cont : Continuous Q :=
    continuous_iff_continuousAt.mpr fun s ↦ (hQ_deriv s).continuousAt
  have hZ_int : IntervalIntegrable
      (fun s₁ ↦ -(μ / 2) * (Complex.exp (-Complex.I * (s₁ : ℂ) ^ 2) * Q s₁ +
        Complex.exp (Complex.I * (s₁ : ℂ) ^ 2) * P s₁)) volume a b :=
    (Continuous.const_mul (Continuous.add (Continuous.mul (by fun_prop) hQ_cont)
      (Continuous.mul (by fun_prop) hP_cont)) _).intervalIntegrable a b
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hZ_deriv x) hZ_int
  rw [cornuSphereZ_self] at hFTC
  have hrew : ∫ s₁ in a..b, -(μ / 2) * (Complex.exp (-Complex.I * (s₁ : ℂ) ^ 2) * Q s₁ +
      Complex.exp (Complex.I * (s₁ : ℂ) ^ 2) * P s₁) =
      -μ * ∫ s₁ in a..b, ∫ s₂ in a..s₁,
        (Real.cos (s₁ ^ 2 - s₂ ^ 2) : ℂ) * cornuSphereZ μ a s₂ := by
    rw [intervalIntegral.integral_const_mul]
    simp_rw [hcomb, intervalIntegral.integral_const_mul]
    ring
  rw [hrew] at hFTC
  linear_combination -hFTC

end Complex

namespace Real

/-- The real Cornu--Bloch sphere diagonal propagator `Z_λ(a, b)` for coupling `λ : ℝ`,
realized as the real part of `Complex.cornuSphereZ (λ ^ 2) a b`. -/
def cornuSphereZ (lam a b : ℝ) : ℝ :=
  (Complex.cornuSphereZ ((lam ^ 2 : ℝ) : ℂ) a b).re

/-- Defining formula for `Real.cornuSphereZ`. -/
theorem cornuSphereZ_def (lam a b : ℝ) :
    cornuSphereZ lam a b = (Complex.cornuSphereZ ((lam ^ 2 : ℝ) : ℂ) a b).re := by rfl

/-- Complex lift of `Real.cornuSphereZ`. -/
theorem ofReal_cornuSphereZ (lam a b : ℝ) :
    (cornuSphereZ lam a b : ℂ) = Complex.cornuSphereZ ((lam ^ 2 : ℝ) : ℂ) a b := by
  apply Complex.ext
  · rw [Complex.ofReal_re, cornuSphereZ_def]
  · rw [Complex.ofReal_im, Complex.cornuSphereZ_ofReal_im]

@[simp]
theorem cornuSphereZ_self (lam a : ℝ) : cornuSphereZ lam a a = 1 := by
  simp [cornuSphereZ_def]

@[simp]
theorem cornuSphereZ_zero_lam (a b : ℝ) : cornuSphereZ 0 a b = 1 := by
  simp [cornuSphereZ_def]

/-- Half-line reflection symmetry: `Z_λ(-R, 0) = Z_λ(0, R)`. -/
theorem cornuSphereZ_neg_zero (lam R : ℝ) :
    cornuSphereZ lam (-R) 0 = cornuSphereZ lam 0 R := by
  simp [cornuSphereZ_def, Complex.cornuSphereZ_neg_zero]

/-- Symmetric doubling identity: `Z_λ(-R, R) = 2 * Z_λ(-R, 0) ^ 2 - 1`. -/
theorem cornuSphereZ_neg_self (lam R : ℝ) :
    cornuSphereZ lam (-R) R = 2 * cornuSphereZ lam (-R) 0 ^ 2 - 1 := by
  rw [cornuSphereZ_neg_zero]
  set z : ℂ := Complex.cornuSphereZ ((lam ^ 2 : ℝ) : ℂ) 0 R
  have h := congrArg Complex.re (Complex.cornuSphereZ_neg_self ((lam ^ 2 : ℝ) : ℂ) R)
  have him : z.im = 0 := Complex.cornuSphereZ_ofReal_im (lam ^ 2) 0 R
  rw [cornuSphereZ_def, cornuSphereZ_def, h]
  simp only [z, Complex.sub_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
    Complex.one_re, sq] at him ⊢
  rw [him]
  ring

end Real

