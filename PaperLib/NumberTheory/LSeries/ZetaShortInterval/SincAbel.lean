module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.Algebra.Order.LiminfLimsup

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Real.Pi.Wallis
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Sine-Sign Kernel, Abel-Regularized Oscillatory Integral, and Wallis Limit

This module supplies the foundational sine-sign definitions, the Abel-regularized oscillatory
integral $H_{w, \varepsilon} = \int_0^\infty e^{-\varepsilon y}\mathrm{sgn}_{\sin}(y)
\frac{\cos(w y) - 1}{y}\,dy$, and the Wallis alternating-harmonic limit
$\lim_{Y \to \infty} \int_1^Y \mathrm{sgn}_{\sin}(y)\,\frac{dy}{y} = \log 2$
supporting `PaperLib.NumberTheory.LSeries.ZetaShortInterval.SincDirichlet`.

## Main declarations

- `RiemannZeta.sinSign`, `RiemannZeta.sincPhaseKernel`
- `RiemannZeta.abelSincIntegral`, `RiemannZeta.tendsto_abelSincIntegral_zero`,
  `RiemannZeta.tendsto_abelSincIntegral_one`
- `RiemannZeta.tendsto_integral_sinSign_div_self`
-/

@[expose] public section

open Complex Filter MeasureTheory
open scoped Interval Real Topology

namespace RiemannZeta

/-! ### 1. Sine-Sign Function and Phase Kernel -/

/-- The sign of $\sin y$, taking $+1$ when $\sin y \ge 0$ and $-1$ when $\sin y < 0$. -/
noncomputable def sinSign (y : ℝ) : ℝ :=
  if 0 ≤ Real.sin y then 1 else -1

/-- Defining equation for `RiemannZeta.sinSign`. -/
lemma sinSign_def (y : ℝ) : sinSign y = if 0 ≤ Real.sin y then 1 else -1 := rfl

@[simp]
lemma abs_sinSign (y : ℝ) : |sinSign y| = 1 := by
  rw [sinSign_def]; split_ifs <;> norm_num

@[simp]
lemma sinSign_sq (y : ℝ) : sinSign y ^ 2 = 1 := by
  rw [sinSign_def]; split_ifs <;> norm_num

@[simp]
lemma sinSign_mul_sin (y : ℝ) : sinSign y * Real.sin y = |Real.sin y| := by
  rw [sinSign_def]; split_ifs with h
  · rw [one_mul, abs_of_nonneg h]
  · rw [neg_one_mul, abs_of_neg (lt_of_not_ge h)]

/-- On the open half-period $(k\pi, (k + 1)\pi)$, `sinSign` equals $(-1)^k$. -/
lemma sinSign_eq_neg_one_pow {k : ℕ} {y : ℝ} (h1 : (k : ℝ) * π < y)
    (h2 : y < ((k + 1 : ℕ) : ℝ) * π) : sinSign y = (-1 : ℝ) ^ k := by
  have ht : y - (k : ℝ) * π ∈ Set.Ioo (0 : ℝ) π := by
    push_cast at h2; constructor <;> linarith
  have hsin : Real.sin y = (-1 : ℝ) ^ k * Real.sin (y - (k : ℝ) * π) := by
    have h := Real.sin_add_nat_mul_pi (y - (k : ℝ) * π) k
    rwa [sub_add_cancel] at h
  have hpos : 0 < Real.sin (y - (k : ℝ) * π) := Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2
  rw [sinSign_def, hsin]
  rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
  · have hpow : (-1 : ℝ) ^ (2 * m) = 1 := Even.neg_one_pow ⟨m, by ring⟩
    rw [hpow, one_mul, ite_eq_left_iff.mpr fun h ↦ (h hpos.le).elim]
  · have hpow : (-1 : ℝ) ^ (2 * m + 1) = -1 := Odd.neg_one_pow ⟨m, rfl⟩
    rw [hpow, neg_one_mul, ite_eq_right_iff.mpr fun h ↦ by linarith]

/-- On $[0, \pi]$, `sinSign` equals $1$. -/
lemma sinSign_of_mem_Icc_zero_pi {y : ℝ} (h0 : 0 ≤ y) (hπ : y ≤ π) : sinSign y = 1 := by
  rw [sinSign_def, ite_eq_left_iff.mpr fun h ↦ (h (Real.sin_nonneg_of_nonneg_of_le_pi h0 hπ)).elim]

/-- Measurability of `RiemannZeta.sinSign`. -/
lemma measurable_sinSign : Measurable sinSign :=
  Measurable.ite (measurableSet_Ici.preimage Real.continuous_sin.measurable)
    measurable_const measurable_const

/-- The oscillatory phase kernel $\varphi_v(y) = \mathrm{sgn}_{\sin}(y)\cos(v y) - |\sin y| / y$. -/
noncomputable def sincPhaseKernel (v y : ℝ) : ℝ :=
  sinSign y * Real.cos (v * y) - |Real.sin y| / y

/-- Defining equation for `RiemannZeta.sincPhaseKernel`. -/
lemma sincPhaseKernel_def (v y : ℝ) :
    sincPhaseKernel v y = sinSign y * Real.cos (v * y) - |Real.sin y| / y := rfl

/-! ### 2. Elementary Trigonometric and Hyperbolic Bounds -/

/-- Elementary cosine bound $|1 - \cos x| \le x^2 / 2$. -/
lemma abs_one_sub_cos_le (x : ℝ) : |1 - Real.cos x| ≤ x ^ 2 / 2 := by
  rw [abs_of_nonneg (sub_nonneg.mpr (Real.cos_le_one x))]
  linarith [Real.one_sub_sq_div_two_le_cos (x := x)]

/-- Elementary sine bound $0 \le y - \sin y \le y^3 / 6$ for $y \ge 0$. -/
lemma zero_le_sub_sin_le_cube {y : ℝ} (hy : 0 ≤ y) :
    0 ≤ y - Real.sin y ∧ y - Real.sin y ≤ y ^ 3 / 6 := by
  refine ⟨by linarith [Real.sin_le hy], ?_⟩
  rcases eq_or_lt_of_le hy with rfl | hy0
  · simp
  · have := Real.sin_gt_sub_cube hy0
    linarith

/-- Elementary bound on $\mathrm{sinc}'(y)$: $|(y \cos y - \sin y) / y^2| \le \min(y / 3, 2 / y)$
for $y > 0$. -/
lemma abs_sinc_deriv_le {y : ℝ} (hy : 0 < y) :
    |(y * Real.cos y - Real.sin y) / y ^ 2| ≤ min (y / 3) (2 / y) := by
  have hd : ∀ t : ℝ, HasDerivAt (fun u ↦ Real.sin u - u * Real.cos u) (t * Real.sin t) t :=
    fun t ↦
      ((Real.hasDerivAt_sin t).sub ((hasDerivAt_id t).mul (Real.hasDerivAt_cos t))).congr_deriv
        (by simp only [id_eq]; ring)
  have h1 : |y * Real.cos y - Real.sin y| ≤ y ^ 3 / 3 := by
    have hmono1 : MonotoneOn (fun u ↦ u ^ 3 / 3 - (Real.sin u - u * Real.cos u)) (Set.Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop) fun t ht ↦ by
        have ht0 : 0 ≤ t := interior_subset ht
        have h' : HasDerivAt (fun u ↦ u ^ 3 / 3 - (Real.sin u - u * Real.cos u))
            (t ^ 2 - t * Real.sin t) t :=
          (((hasDerivAt_pow 3 t).div_const 3).congr_deriv (by ring)).sub (hd t)
        rw [h'.deriv]; nlinarith [Real.sin_le ht0]
    have hmono2 : MonotoneOn (fun u ↦ u ^ 3 / 3 + (Real.sin u - u * Real.cos u)) (Set.Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop) fun t ht ↦ by
        have ht0 : 0 ≤ t := interior_subset ht
        have h' : HasDerivAt (fun u ↦ u ^ 3 / 3 + (Real.sin u - u * Real.cos u))
            (t ^ 2 + t * Real.sin t) t :=
          (((hasDerivAt_pow 3 t).div_const 3).congr_deriv (by ring)).add (hd t)
        rw [h'.deriv]
        have hsin : -t ≤ Real.sin t := by
          linarith [(abs_le.mp (Real.abs_sin_le_abs (x := t))).1, abs_of_nonneg ht0]
        nlinarith
    have hv1 := hmono1 (le_rfl : (0 : ℝ) ∈ Set.Ici 0) hy.le hy.le
    have hv2 := hmono2 (le_rfl : (0 : ℝ) ∈ Set.Ici 0) hy.le hy.le
    simp only [zero_pow (by norm_num : 3 ≠ 0), zero_div, Real.sin_zero, zero_mul, sub_zero,
      add_zero] at hv1 hv2
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have h2 : |y * Real.cos y - Real.sin y| ≤ 2 * y := by
    have hsin : |Real.sin y| ≤ y := by simpa [abs_of_pos hy] using Real.abs_sin_le_abs (x := y)
    calc |y * Real.cos y - Real.sin y|
        ≤ |y * Real.cos y| + |Real.sin y| := abs_sub _ _
      _ = y * |Real.cos y| + |Real.sin y| := by rw [abs_mul, abs_of_pos hy]
      _ ≤ y * 1 + y := add_le_add (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one y) hy.le) hsin
      _ = 2 * y := by ring
  rw [abs_div, abs_of_pos (sq_pos_of_pos hy)]
  refine le_min ?_ ?_
  · calc |y * Real.cos y - Real.sin y| / y ^ 2 ≤ (y ^ 3 / 3) / y ^ 2 :=
          div_le_div_of_nonneg_right h1 (sq_nonneg y)
      _ = y / 3 := by field_simp [hy.ne']
  · calc |y * Real.cos y - Real.sin y| / y ^ 2 ≤ (2 * y) / y ^ 2 :=
          div_le_div_of_nonneg_right h2 (sq_nonneg y)
      _ = 2 / y := by field_simp [hy.ne']

/-- Pointwise bound $|\varphi_v(y) / y| \le 2$ for all $|v| \le 1$ and $y > 0$. -/
lemma abs_sincPhaseKernel_div_le {v : ℝ} (hv : |v| ≤ 1) {y : ℝ} (hy : 0 < y) :
    |sincPhaseKernel v y / y| ≤ 2 := by
  rw [sincPhaseKernel_def]
  by_cases hyπ : y < π
  · have hsin_nn : 0 ≤ Real.sin y := Real.sin_nonneg_of_nonneg_of_le_pi hy.le hyπ.le
    rw [sinSign_of_mem_Icc_zero_pi hy.le hyπ.le, one_mul, abs_of_nonneg hsin_nn]
    rw [show (Real.cos (v * y) - Real.sin y / y) / y =
        (Real.cos (v * y) - 1) / y + (1 - Real.sin y / y) / y by ring]
    have hcos : |(Real.cos (v * y) - 1) / y| ≤ 1 := by
      rw [abs_div, abs_of_pos hy, div_le_one hy, abs_sub_comm]
      by_cases hy2 : y ≤ 2
      · have hv_le := abs_le.mp hv
        have hvy2 : (v * y) ^ 2 ≤ y ^ 2 := by
          rw [mul_pow]; exact mul_le_of_le_one_left (sq_nonneg y) (by nlinarith)
        nlinarith [abs_one_sub_cos_le (v * y)]
      · rw [abs_of_nonneg (sub_nonneg.mpr (Real.cos_le_one _))]
        linarith [Real.neg_one_le_cos (v * y)]
    have hsin : |(1 - Real.sin y / y) / y| ≤ 1 := by
      rw [abs_div, abs_of_pos hy, div_le_one hy,
        abs_of_nonneg (sub_nonneg.mpr ((div_le_one hy).mpr (Real.sin_le hy.le)))]
      by_cases hy2 : y ≤ 2
      · have hgt := Real.sin_gt_sub_cube hy
        have h1y : 1 - y ≤ (y - y ^ 3 / 6) / y := by field_simp [hy.ne']; nlinarith
        linarith [h1y.trans ((div_le_div_iff_of_pos_right hy).mpr hgt.le)]
      · linarith [div_nonneg hsin_nn hy.le]
    exact (abs_add_le _ _).trans (by linarith)
  · push Not at hyπ
    have hy1 : 1 ≤ y := by linarith [Real.two_le_pi]
    rw [abs_div, abs_of_pos hy]
    calc |sinSign y * Real.cos (v * y) - |Real.sin y| / y| / y
        ≤ (|sinSign y * Real.cos (v * y)| + |(|Real.sin y| / y)|) / y := by
          gcongr; exact abs_sub _ _
      _ ≤ (1 + 1) / 1 := by
          have h1 : |sinSign y * Real.cos (v * y)| ≤ 1 := by
            rw [abs_mul, abs_sinSign, one_mul]; exact Real.abs_cos_le_one _
          have h2 : |(|Real.sin y| / y)| ≤ 1 := by
            rw [abs_div, abs_abs, abs_of_pos hy]
            exact (div_le_one hy).mpr ((Real.abs_sin_le_one y).trans hy1)
          exact div_le_div₀ (by norm_num) (add_le_add h1 h2) zero_lt_one hy1
      _ = 2 := by norm_num

/-- Interval integrability of $y \mapsto \varphi_v(y) / y$ on $[a, b]$
for $0 \le a \le b$ and $|v| \le 1$. -/
lemma intervalIntegrable_sincPhaseKernel_div {v : ℝ} (hv : |v| ≤ 1) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable (fun y : ℝ ↦ sincPhaseKernel v y / y) volume a b := by
  refine (intervalIntegrable_const (c := (2 : ℝ))).mono_fun ?_ ?_
  · exact ((measurable_sinSign.mul (by fun_prop)).sub (by fun_prop)).div
      measurable_id |>.aestronglyMeasurable
  · change ∀ᵐ y : ℝ ∂volume.restrict (Set.uIoc a b), ‖sincPhaseKernel v y / y‖ ≤ ‖(2 : ℝ)‖
    rw [ae_restrict_iff' measurableSet_uIoc]
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with y hy0 hy_mem
    rw [Set.uIoc_of_le hab] at hy_mem
    have hy_pos : 0 < y := lt_of_le_of_ne (ha.trans hy_mem.1.le) (Ne.symm hy0)
    rw [Real.norm_eq_abs, show ‖(2 : ℝ)‖ = 2 by norm_num]
    exact abs_sincPhaseKernel_div_le hv hy_pos

private lemma sinh_sub_self_bound {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    0 ≤ Real.sinh x - x ∧ Real.sinh x - x ≤ x ^ 2 := by
  have hge : 0 ≤ Real.sinh x - x := by
    have hd : ∀ t : ℝ, HasDerivAt (fun s ↦ Real.sinh s - s) (Real.cosh t - 1) t :=
      fun t ↦ (Real.hasDerivAt_sinh t).sub (hasDerivAt_id t)
    have hm := monotone_of_deriv_nonneg (fun t ↦ (hd t).differentiableAt) fun t ↦ by
      rw [(hd t).deriv]; linarith [Real.one_le_cosh t]
    have h0 := hm hx0
    simp only [Real.sinh_zero, sub_zero] at h0
    exact h0
  refine ⟨hge, ?_⟩
  have h1mx_pos : 0 < 1 - x := by linarith
  have hexp_neg : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
  have hexp_pos : Real.exp x ≤ 1 + x + 2 * x ^ 2 := by
    have hmul : 1 ≤ (1 - x) * (1 + x + 2 * x ^ 2) := by nlinarith
    have hmul2 : 1 ≤ Real.exp (-x) * (1 + x + 2 * x ^ 2) :=
      hmul.trans (mul_le_mul_of_nonneg_right hexp_neg (by positivity))
    have hcancel := mul_le_mul_of_nonneg_left hmul2 (Real.exp_pos x).le
    rw [mul_one, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at hcancel
    exact hcancel
  rw [Real.sinh_eq]
  linarith

/-! ### 3. Abel-Regularized Oscillatory Integral $H_{w, \varepsilon}$ -/

private lemma integrable_sinSign_mul_exp {ε : ℝ} (hε : 0 < ε) (w : ℝ) :
    IntegrableOn (fun y : ℝ ↦ (sinSign y : ℂ) * Complex.exp (((-ε : ℝ) + (w : ℂ) * I) * (y : ℂ)))
      (Set.Ioi (0 : ℝ)) := by
  refine (integrableOn_exp_mul_Ioi (by linarith : -ε < 0) 0).mono' ?_ ?_
  · have hm : Measurable (fun y : ℝ ↦ (sinSign y : ℂ) *
        Complex.exp (((-ε : ℝ) + (w : ℂ) * I) * (y : ℂ))) :=
      (Complex.continuous_ofReal.measurable.comp measurable_sinSign).mul (by fun_prop)
    exact hm.aestronglyMeasurable.restrict
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y _
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_sinSign, one_mul, Complex.norm_exp]
    simp

private lemma integral_Ioc_k_pi_sinSign_exp {ε : ℝ} (hε : 0 < ε) (w : ℝ) (k : ℕ) :
    ∫ y in ((k : ℝ) * π)..(((k + 1 : ℕ) : ℝ) * π),
      (sinSign y : ℂ) * Complex.exp (((-ε : ℝ) + (w : ℂ) * I) * (y : ℂ)) =
      (-Complex.exp (((-ε : ℝ) + (w : ℂ) * I) * (π : ℂ))) ^ k *
        ((Complex.exp (((-ε : ℝ) + (w : ℂ) * I) * (π : ℂ)) - 1) / ((-ε : ℝ) + (w : ℂ) * I)) := by
  set z : ℂ := (-ε : ℝ) + (w : ℂ) * I
  have hz : z ≠ 0 := by intro h; have := congrArg Complex.re h; simp [z] at this; linarith
  have hle : (k : ℝ) * π ≤ ((k + 1 : ℕ) : ℝ) * π := by push_cast; linarith [Real.pi_pos]
  have hcongr : ∫ y in ((k : ℝ) * π)..(((k + 1 : ℕ) : ℝ) * π),
      (sinSign y : ℂ) * Complex.exp (z * (y : ℂ)) =
      ((-1 : ℂ) ^ k) * ∫ y in ((k : ℝ) * π)..(((k + 1 : ℕ) : ℝ) * π),
        Complex.exp (z * (y : ℂ)) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (((k + 1 : ℕ) : ℝ) * π))] with
      y hy hyI
    rw [Set.uIoc_of_le hle] at hyI
    rw [sinSign_eq_neg_one_pow hyI.1 (lt_of_le_of_ne hyI.2 (by simpa using hy))]; push_cast; rfl
  rw [hcongr]
  have hd : ∀ y ∈ Set.uIcc ((k : ℝ) * π) (((k + 1 : ℕ) : ℝ) * π),
      HasDerivAt (fun u : ℝ ↦ Complex.exp (z * (u : ℂ)) / z) (Complex.exp (z * (y : ℂ))) y := by
    intro y _
    have h1 : HasDerivAt (fun u : ℝ ↦ z * (u : ℂ)) z y := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := y)).const_mul z
    exact ((h1.cexp).div_const z).congr_deriv (by field_simp [hz])
  have hint : IntervalIntegrable (fun u : ℝ ↦ Complex.exp (z * (u : ℂ))) volume
      ((k : ℝ) * π) (((k + 1 : ℕ) : ℝ) * π) :=
    (by fun_prop : Continuous (fun u : ℝ ↦ Complex.exp (z * (u : ℂ)))).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
  have hexp_k : Complex.exp (z * (((k : ℝ) * π : ℝ) : ℂ)) = Complex.exp (z * (π : ℂ)) ^ k := by
    rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have hexp_k1 : Complex.exp (z * ((((k + 1 : ℕ) : ℝ) * π : ℝ) : ℂ)) =
      Complex.exp (z * (π : ℂ)) ^ k * Complex.exp (z * (π : ℂ)) := by
    rw [← hexp_k, ← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp_k, hexp_k1, neg_eq_neg_one_mul (Complex.exp (z * (π : ℂ))), mul_pow]; ring

private lemma integral_Ioi_sinSign_mul_exp {ε : ℝ} (hε : 0 < ε) (w : ℝ) :
    ∫ y in Set.Ioi (0 : ℝ),
      (sinSign y : ℂ) * Complex.exp (((-ε : ℝ) + (w : ℂ) * I) * (y : ℂ)) =
      ((Complex.exp (((-ε : ℝ) + (w : ℂ) * I) * (π : ℂ)) - 1) /
        (1 + Complex.exp (((-ε : ℝ) + (w : ℂ) * I) * (π : ℂ)))) /
        ((-ε : ℝ) + (w : ℂ) * I) := by
  set z : ℂ := (-ε : ℝ) + (w : ℂ) * I
  set f : ℝ → ℂ := fun y ↦ (sinSign y : ℂ) * Complex.exp (z * (y : ℂ))
  have hint : IntegrableOn f (Set.Ioi (0 : ℝ)) := integrable_sinSign_mul_exp hε w
  have hlim_int : Tendsto (fun N : ℕ ↦ ∫ y in (0 : ℝ)..((N : ℝ) * π), f y) atTop
      (𝓝 (∫ y in Set.Ioi (0 : ℝ), f y)) :=
    (MeasureTheory.intervalIntegral_tendsto_integral_Ioi (a := (0 : ℝ)) hint tendsto_id).comp
      (Tendsto.atTop_mul_const Real.pi_pos tendsto_natCast_atTop_atTop)
  have hpart : ∀ N : ℕ, ∫ y in (0 : ℝ)..((N : ℝ) * π), f y =
      ∑ k ∈ Finset.range N, (-Complex.exp (z * (π : ℂ))) ^ k *
        ((Complex.exp (z * (π : ℂ)) - 1) / z) := by
    intro N
    induction N with
    | zero => simp
    | succ m ih =>
      have h0 : (0 : ℝ) ≤ (m : ℝ) * π := by positivity
      have h1 : (m : ℝ) * π ≤ ((m + 1 : ℕ) : ℝ) * π := by push_cast; linarith [Real.pi_pos]
      have hi1 : IntervalIntegrable f volume 0 ((m : ℝ) * π) :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le h0).mpr (hint.mono_set fun _ hx ↦ hx.1)
      have hi2 : IntervalIntegrable f volume ((m : ℝ) * π) (((m + 1 : ℕ) : ℝ) * π) :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le h1).mpr
          (hint.mono_set fun _ hx ↦ lt_of_le_of_lt h0 hx.1)
      rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2, ih, Finset.sum_range_succ,
        integral_Ioc_k_pi_sinSign_exp hε w m]
  set r : ℂ := -Complex.exp (z * (π : ℂ))
  have hr_norm : ‖r‖ < 1 := by
    have hre : (z * (π : ℂ)).re = -ε * π := by simp [z]
    rw [norm_neg, Complex.norm_exp, hre]
    exact Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos])
  have hlim_sum : Tendsto (fun N : ℕ ↦ ∫ y in (0 : ℝ)..((N : ℝ) * π), f y) atTop
      (𝓝 ((1 - r)⁻¹ * ((Complex.exp (z * (π : ℂ)) - 1) / z))) := by
    simp_rw [hpart]
    exact ((hasSum_geometric_of_norm_lt_one hr_norm).mul_right _).tendsto_sum_nat
  have h1r : 1 - r = 1 + Complex.exp (z * (π : ℂ)) := by dsimp [r]; ring
  rw [tendsto_nhds_unique hlim_int hlim_sum, h1r]
  ring

private lemma integral_Ioi_sinSign_mul_exp_sin {ε : ℝ} (hε : 0 < ε) (w : ℝ) :
    ∫ y in Set.Ioi (0 : ℝ), Real.exp (-ε * y) * sinSign y * Real.sin (w * y) =
      (w * Real.sinh (π * ε) - ε * Real.sin (π * w)) /
        ((ε ^ 2 + w ^ 2) * (Real.cosh (π * ε) + Real.cos (π * w))) := by
  have him_lhs : (∫ y in Set.Ioi (0 : ℝ),
      (sinSign y : ℂ) * Complex.exp (((-ε : ℝ) + (w : ℂ) * I) * (y : ℂ))).im =
      ∫ y in Set.Ioi (0 : ℝ), Real.exp (-ε * y) * sinSign y * Real.sin (w * y) := by
    have hcomm := Complex.imCLM.integral_comp_comm (integrable_sinSign_mul_exp hε w)
    change Complex.imCLM (∫ y in Set.Ioi (0 : ℝ),
      (sinSign y : ℂ) * Complex.exp (((-ε : ℝ) + (w : ℂ) * I) * (y : ℂ))) = _
    rw [← hcomm]
    refine setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
    change ((sinSign y : ℂ) * Complex.exp (((-ε : ℝ) + (w : ℂ) * I) * (y : ℂ))).im = _
    rw [show ((-ε : ℝ) + (w : ℂ) * I) * (y : ℂ) = ((-ε * y : ℝ) : ℂ) + ((w * y : ℝ) : ℂ) * I by
      push_cast; ring, Complex.exp_add, ← Complex.ofReal_exp, Complex.exp_mul_I]
    simp only [mul_im, ofReal_re, ofReal_im, zero_mul, add_zero, add_im, mul_re,
      Complex.cos_ofReal_im, Complex.sin_ofReal_re, Complex.sin_ofReal_im,
      I_re, I_im, mul_one, mul_zero, sub_zero, zero_add]
    ring
  rw [← him_lhs, integral_Ioi_sinSign_mul_exp hε w]
  set E : ℝ := Real.exp (-π * ε)
  have hE_pos : 0 < E := Real.exp_pos _
  set c : ℝ := Real.cos (π * w)
  set s : ℝ := Real.sin (π * w)
  have hexp_eq : Complex.exp (((-ε : ℝ) + (w : ℂ) * I) * (π : ℂ)) =
      ((E * c : ℝ) : ℂ) + ((E * s : ℝ) : ℂ) * I := by
    rw [show ((-ε : ℝ) + (w : ℂ) * I) * (π : ℂ) = ((-π * ε : ℝ) : ℂ) + ((π * w : ℝ) : ℂ) * I by
      push_cast; ring, Complex.exp_add, ← Complex.ofReal_exp, Complex.exp_mul_I]
    simp only [E, c, s, Complex.ofReal_cos, Complex.ofReal_sin, Complex.ofReal_mul]; ring
  have hsc : s ^ 2 + c ^ 2 = 1 := Real.sin_sq_add_cos_sq (π * w)
  have hcosh : Real.cosh (π * ε) = (E⁻¹ + E) / 2 := by
    rw [Real.cosh_eq]; dsimp [E]; rw [← Real.exp_neg]; ring_nf
  have hsinh : Real.sinh (π * ε) = (E⁻¹ - E) / 2 := by
    rw [Real.sinh_eq]; dsimp [E]; rw [← Real.exp_neg]; ring_nf
  have hdenom_pos : 0 < Real.cosh (π * ε) + c := by
    linarith [Real.one_lt_cosh.mpr (by positivity : π * ε ≠ 0),
      (abs_le.mp (Real.abs_cos_le_one (π * w))).1]
  have hnsq_eq : (1 + E * c) * (1 + E * c) + E * s * (E * s) =
      2 * E * (Real.cosh (π * ε) + c) := by
    rw [hcosh]
    have hEinv : E * E⁻¹ = 1 := mul_inv_cancel₀ hE_pos.ne'
    calc (1 + E * c) * (1 + E * c) + E * s * (E * s)
        = 1 + 2 * E * c + E ^ 2 * (s ^ 2 + c ^ 2) := by ring
      _ = E * E⁻¹ + 2 * E * c + E ^ 2 := by rw [hsc, hEinv]; ring
      _ = 2 * E * ((E⁻¹ + E) / 2 + c) := by ring
  have hzw_pos : 0 < ε ^ 2 + w ^ 2 := by positivity
  rw [hexp_eq]
  have hre1 : ((((E * c : ℝ) : ℂ) + ((E * s : ℝ) : ℂ) * I - 1) /
      (1 + (((E * c : ℝ) : ℂ) + ((E * s : ℝ) : ℂ) * I))).re =
      -Real.sinh (π * ε) / (Real.cosh (π * ε) + c) := by
    rw [Complex.div_re]
    simp only [Complex.normSq_apply, sub_re, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im,
      I_im, mul_one, sub_zero, one_re, sub_im, add_im, mul_im, add_zero, one_im, zero_add]
    have h1 : (E * c - 1) * (1 + E * c) + E * s * (E * s) = -2 * E * Real.sinh (π * ε) := by
      rw [hsinh]; have hEinv : E * E⁻¹ = 1 := mul_inv_cancel₀ hE_pos.ne'
      calc (E * c - 1) * (1 + E * c) + E * s * (E * s) = E ^ 2 * (s ^ 2 + c ^ 2) - 1 := by ring
        _ = E ^ 2 - E * E⁻¹ := by rw [hsc, hEinv]; ring
        _ = -2 * E * ((E⁻¹ - E) / 2) := by ring
    rw [hnsq_eq, ← add_div, h1]; field_simp [hE_pos.ne', hdenom_pos.ne']
  have him1 : ((((E * c : ℝ) : ℂ) + ((E * s : ℝ) : ℂ) * I - 1) /
      (1 + (((E * c : ℝ) : ℂ) + ((E * s : ℝ) : ℂ) * I))).im =
      s / (Real.cosh (π * ε) + c) := by
    rw [Complex.div_im]
    simp only [Complex.normSq_apply, sub_re, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im,
      I_im, mul_one, sub_zero, one_re, sub_im, add_im, mul_im, add_zero, one_im, zero_add]
    rw [hnsq_eq, ← sub_div, show E * s * (1 + E * c) - (E * c - 1) * (E * s) = 2 * E * s by ring]
    field_simp [hE_pos.ne', hdenom_pos.ne']
  rw [Complex.div_im, hre1, him1]
  simp only [Complex.normSq_apply, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im,
    mul_one, sub_zero, add_zero, add_im, mul_im, zero_add]
  rw [show -ε * -ε + w * w = ε ^ 2 + w ^ 2 by ring]
  field_simp [hzw_pos.ne', hdenom_pos.ne']; ring

/-- The Abel-regularized oscillatory integral
$H_{w, \varepsilon} = \int_0^\infty e^{-\varepsilon y}\mathrm{sgn}_{\sin}(y)
\frac{\cos(w y) - 1}{y}\,dy$. -/
noncomputable def abelSincIntegral (ε w : ℝ) : ℝ :=
  ∫ y in Set.Ioi (0 : ℝ), Real.exp (-ε * y) * sinSign y * ((Real.cos (w * y) - 1) / y)

/-- Defining equation for `RiemannZeta.abelSincIntegral`. -/
lemma abelSincIntegral_def (ε w : ℝ) :
    abelSincIntegral ε w =
      ∫ y in Set.Ioi (0 : ℝ), Real.exp (-ε * y) * sinSign y * ((Real.cos (w * y) - 1) / y) := rfl

/-- Integrability of the integrand of `abelSincIntegral` on $(0, \infty)$ for $\varepsilon > 0$. -/
lemma integrableOn_abelSincIntegral {ε : ℝ} (hε : 0 < ε) (w : ℝ) :
    IntegrableOn (fun y : ℝ ↦ Real.exp (-ε * y) * sinSign y * ((Real.cos (w * y) - 1) / y))
      (Set.Ioi (0 : ℝ)) := by
  refine ((integrableOn_exp_mul_Ioi (by linarith : -ε < 0) 0).const_mul (|w| + 1)).mono'
    ((((Real.continuous_exp.comp (continuous_const.mul continuous_id)).measurable.mul
      measurable_sinSign).mul (by fun_prop)).aestronglyMeasurable.restrict) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  have hy0 : 0 < y := hy
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_sinSign, mul_one,
    abs_div, abs_of_pos hy0]
  have hcos : |Real.cos (w * y) - 1| / y ≤ |w| + 1 := by
    have h1 : |Real.cos (w * y) - 1| ≤ |w * y| := by
      rw [abs_sub_comm]
      by_cases hwy : |w * y| ≤ 2
      · have h := abs_one_sub_cos_le (w * y)
        rw [← sq_abs] at h; nlinarith [abs_nonneg (w * y)]
      · push Not at hwy
        have h2 : |1 - Real.cos (w * y)| ≤ 2 := by
          rw [abs_of_nonneg (sub_nonneg.mpr (Real.cos_le_one _))]
          linarith [Real.neg_one_le_cos (w * y)]
        linarith
    calc |Real.cos (w * y) - 1| / y ≤ |w * y| / y := div_le_div_of_nonneg_right h1 hy0.le
      _ = |w| := by rw [abs_mul, abs_of_pos hy0, mul_div_cancel_right₀ _ hy0.ne']
      _ ≤ |w| + 1 := by linarith
  have hnn : 0 ≤ Real.exp (-ε * y) := (Real.exp_pos _).le
  nlinarith

private lemma hasDerivAt_abelSincIntegral {ε : ℝ} (hε : 0 < ε) (w : ℝ) :
    HasDerivAt (abelSincIntegral ε)
      (-(w * Real.sinh (π * ε) - ε * Real.sin (π * w)) /
        ((ε ^ 2 + w ^ 2) * (Real.cosh (π * ε) + Real.cos (π * w)))) w := by
  have h1 : HasDerivAt (abelSincIntegral ε)
      (∫ y in Set.Ioi (0 : ℝ), -(Real.exp (-ε * y) * sinSign y * Real.sin (w * y))) w := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun u y ↦ Real.exp (-ε * y) * sinSign y * ((Real.cos (u * y) - 1) / y))
      (F' := fun u y ↦ -(Real.exp (-ε * y) * sinSign y * Real.sin (u * y)))
      (bound := fun y ↦ Real.exp (-ε * y))
      (Metric.ball_mem_nhds w zero_lt_one) ?_ ?_ ?_ ?_ ?_ ?_).2
    · exact Eventually.of_forall fun u ↦ (integrableOn_abelSincIntegral hε u).aestronglyMeasurable
    · exact integrableOn_abelSincIntegral hε w
    · exact (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).measurable.mul
        measurable_sinSign).mul (by fun_prop)).neg.aestronglyMeasurable.restrict
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y _ u _
      rw [Real.norm_eq_abs, abs_neg, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_sinSign,
        mul_one]
      exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_sin_le_one _)
    · exact integrableOn_exp_mul_Ioi (by linarith) 0
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy u _
      have hy0 : (y : ℝ) ≠ 0 := (Set.mem_Ioi.mp hy).ne'
      have hd1 : HasDerivAt (fun x : ℝ ↦ Real.cos (x * y) - 1) (-Real.sin (u * y) * y) u := by
        simpa [one_mul] using
          ((Real.hasDerivAt_cos (u * y)).comp u ((hasDerivAt_id u).mul_const y)).sub_const 1
      exact ((hd1.div_const y).const_mul (Real.exp (-ε * y) * sinSign y)).congr_deriv
        (by field_simp [hy0])
  rw [MeasureTheory.integral_neg, integral_Ioi_sinSign_mul_exp_sin hε w] at h1
  exact h1.congr_deriv (by ring)

/-- For every $v \in (-1, 1)$, $\lim_{\varepsilon \to 0^+} H_{v, \varepsilon} = 0$. -/
theorem tendsto_abelSincIntegral_zero {v : ℝ} (hv : v ∈ Set.Ioo (-1 : ℝ) 1) :
    Tendsto (fun ε : ℝ ↦ abelSincIntegral ε v) (𝓝[>] 0) (𝓝 0) := by
  have heven : ∀ ε : ℝ, abelSincIntegral ε (-v) = abelSincIntegral ε v := fun ε ↦ by
    simp only [abelSincIntegral_def, neg_mul, Real.cos_neg]
  suffices hnn : ∀ u : ℝ, 0 ≤ u → u < 1 →
      Tendsto (fun ε : ℝ ↦ abelSincIntegral ε u) (𝓝[>] 0) (𝓝 0) by
    rcases le_total 0 v with hv0 | hv0
    · exact hnn v hv0 hv.2
    · simpa only [heven] using hnn (-v) (by linarith) (by linarith [hv.1])
  intro u hu0 hu1
  set c₀ : ℝ := 1 + Real.cos (π * u)
  have hc₀_pos : 0 < c₀ := by
    have hlt : π * u < π := by nlinarith [Real.pi_pos]
    have hcos : -1 < Real.cos (π * u) := by
      rw [← Real.cos_pi]
      exact Real.strictAntiOn_cos ⟨by nlinarith [Real.pi_pos], hlt.le⟩ ⟨Real.pi_pos.le, le_rfl⟩ hlt
    linarith
  have hbound : ∀ ε : ℝ, 0 < ε → ε ≤ 1 / (2 * π) → |abelSincIntegral ε u| ≤ (4 * π / c₀) * ε := by
    intro ε hε hε1
    have hπε : π * ε ≤ 1 / 2 := by
      have h := mul_le_mul_of_nonneg_left hε1 Real.pi_pos.le
      have hmul : π * (1 / (2 * π)) = 1 / 2 := by field_simp [Real.pi_pos.ne']
      rwa [hmul] at h
    have hcont : ContinuousOn (fun w : ℝ ↦
        -(w * Real.sinh (π * ε) - ε * Real.sin (π * w)) /
          ((ε ^ 2 + w ^ 2) * (Real.cosh (π * ε) + Real.cos (π * w)))) (Set.Icc 0 u) := by
      refine (by fun_prop : Continuous (fun w : ℝ ↦
        -(w * Real.sinh (π * ε) - ε * Real.sin (π * w)))).continuousOn.div
        (by fun_prop) fun w hw ↦ ?_
      have hcos_ge : Real.cos (π * u) ≤ Real.cos (π * w) :=
        Real.strictAntiOn_cos.antitoneOn
          ⟨by nlinarith [Real.pi_pos, hw.1], by nlinarith [Real.pi_pos, hw.2]⟩
          ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
          (by nlinarith [Real.pi_pos, hw.2])
      exact (mul_pos (by positivity : 0 < ε ^ 2 + w ^ 2)
        (by linarith [Real.one_le_cosh (π * ε)])).ne'
    have hftc : abelSincIntegral ε u = ∫ w in (0 : ℝ)..u,
        -(w * Real.sinh (π * ε) - ε * Real.sin (π * w)) /
          ((ε ^ 2 + w ^ 2) * (Real.cosh (π * ε) + Real.cos (π * w))) := by
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := abelSincIntegral ε) (fun w _ ↦ hasDerivAt_abelSincIntegral hε w)
        (hcont.intervalIntegrable_of_Icc hu0)
      have h0 : abelSincIntegral ε 0 = 0 := by simp [abelSincIntegral_def]
      linarith
    rw [hftc]
    have hsinh_err : |Real.sinh (π * ε) - π * ε| ≤ (π * ε) ^ 2 := by
      have h := sinh_sub_self_bound (by positivity : 0 ≤ π * ε) hπε
      rw [abs_of_nonneg h.1]; exact h.2
    have hpt : ∀ w ∈ Set.Icc (0 : ℝ) u,
        |-(w * Real.sinh (π * ε) - ε * Real.sin (π * w)) /
          ((ε ^ 2 + w ^ 2) * (Real.cosh (π * ε) + Real.cos (π * w)))| ≤
          (4 * π / c₀) * ε := by
      intro w hw
      have hw0 : 0 ≤ w := hw.1
      have hw1 : w ≤ 1 := hw.2.trans hu1.le
      have hzw : 0 < ε ^ 2 + w ^ 2 := by positivity
      have hcos_ge : Real.cos (π * u) ≤ Real.cos (π * w) :=
        Real.strictAntiOn_cos.antitoneOn
          ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
          ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
          (by nlinarith [Real.pi_pos, hw.2])
      have hch : c₀ ≤ Real.cosh (π * ε) + Real.cos (π * w) := by
        linarith [Real.one_le_cosh (π * ε)]
      have hsin_err : |π * w - Real.sin (π * w)| ≤ (π * w) ^ 3 / 6 := by
        have h := zero_le_sub_sin_le_cube (by positivity : 0 ≤ π * w)
        rw [abs_of_nonneg h.1]; exact h.2
      have hnum : |w * Real.sinh (π * ε) - ε * Real.sin (π * w)| ≤
          4 * π * ε * (ε ^ 2 + w ^ 2) := by
        rw [show w * Real.sinh (π * ε) - ε * Real.sin (π * w) =
            w * (Real.sinh (π * ε) - π * ε) + ε * (π * w - Real.sin (π * w)) by ring]
        have h2ew : 2 * ε * w ≤ ε ^ 2 + w ^ 2 := by nlinarith [sq_nonneg (ε - w)]
        have ht1 : |w * (Real.sinh (π * ε) - π * ε)| ≤ 2 * π * ε * (ε ^ 2 + w ^ 2) := by
          rw [abs_mul, abs_of_nonneg hw0]
          calc w * |Real.sinh (π * ε) - π * ε|
              ≤ w * (π * ε) ^ 2 := mul_le_mul_of_nonneg_left hsinh_err hw0
            _ = π ^ 2 * ε * (ε * w) := by ring
            _ ≤ π ^ 2 * ε * ((ε ^ 2 + w ^ 2) / 2) := by nlinarith [Real.pi_pos]
            _ ≤ 2 * π * ε * (ε ^ 2 + w ^ 2) := by
                have hpi : π ^ 2 / 2 ≤ 2 * π := by nlinarith [Real.pi_pos, Real.pi_lt_four]
                nlinarith [mul_pos hε hzw]
        have ht2 : |ε * (π * w - Real.sin (π * w))| ≤ 2 * π * ε * (ε ^ 2 + w ^ 2) := by
          rw [abs_mul, abs_of_pos hε]
          have hpi3 : π ^ 3 / 6 ≤ 2 * π := by
            have hpi2 : π ^ 2 ≤ 12 := by nlinarith [Real.pi_pos, Real.pi_lt_d2]
            nlinarith [Real.pi_pos]
          have hw3 : w ^ 3 ≤ w ^ 2 := by nlinarith [sq_nonneg w]
          calc ε * |π * w - Real.sin (π * w)|
              ≤ ε * ((π * w) ^ 3 / 6) := mul_le_mul_of_nonneg_left hsin_err hε.le
            _ = (π ^ 3 / 6 * ε) * w ^ 3 := by ring
            _ ≤ (π ^ 3 / 6 * ε) * w ^ 2 :=
                mul_le_mul_of_nonneg_left hw3 (by positivity)
            _ ≤ (2 * π * ε) * w ^ 2 :=
                mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg w)
            _ ≤ 2 * π * ε * (ε ^ 2 + w ^ 2) := by nlinarith [Real.pi_pos]
        exact (abs_add_le _ _).trans (by linarith)
      rw [abs_div, abs_neg, abs_of_pos (mul_pos hzw (hc₀_pos.trans_le hch))]
      calc |w * Real.sinh (π * ε) - ε * Real.sin (π * w)| /
            ((ε ^ 2 + w ^ 2) * (Real.cosh (π * ε) + Real.cos (π * w)))
          ≤ (4 * π * ε * (ε ^ 2 + w ^ 2)) / ((ε ^ 2 + w ^ 2) * c₀) := by gcongr
        _ = (4 * π / c₀) * ε := by field_simp [hzw.ne', hc₀_pos.ne']
    calc |∫ w in (0 : ℝ)..u, -(w * Real.sinh (π * ε) - ε * Real.sin (π * w)) /
            ((ε ^ 2 + w ^ 2) * (Real.cosh (π * ε) + Real.cos (π * w)))|
        ≤ ∫ w in (0 : ℝ)..u, |-(w * Real.sinh (π * ε) - ε * Real.sin (π * w)) /
            ((ε ^ 2 + w ^ 2) * (Real.cosh (π * ε) + Real.cos (π * w)))| :=
          intervalIntegral.abs_integral_le_integral_abs hu0
      _ ≤ ∫ _ in (0 : ℝ)..u, (4 * π / c₀) * ε :=
          intervalIntegral.integral_mono_on hu0 (hcont.intervalIntegrable_of_Icc hu0).abs
            intervalIntegrable_const hpt
      _ = u * ((4 * π / c₀) * ε) := by rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
      _ ≤ (4 * π / c₀) * ε := by nlinarith [show (0 : ℝ) ≤ (4 * π / c₀) * ε by positivity]
  have hlim_rhs : Tendsto (fun ε : ℝ ↦ (4 * π / c₀) * ε) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun ε : ℝ ↦ (4 * π / c₀) * ε) := by fun_prop
    simpa only [mul_zero] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  refine squeeze_zero_norm' ?_ hlim_rhs
  filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < 1 / (2 * π))] with ε hε
  rw [Real.norm_eq_abs]; exact hbound ε hε.1 hε.2.le

/-- At $v = 1$, $\lim_{\varepsilon \to 0^+} H_{1, \varepsilon} = -1$. -/
theorem tendsto_abelSincIntegral_one :
    Tendsto (fun ε : ℝ ↦ abelSincIntegral ε 1) (𝓝[>] 0) (𝓝 (-1)) := by
  let g : ℝ → ℝ → ℝ := fun ε w ↦
    -(w * Real.sinh (π * ε) - ε * Real.sin (π * w)) /
      ((ε ^ 2 + w ^ 2) * (Real.cosh (π * ε) + Real.cos (π * w)))
  have hsplit : ∀ ε : ℝ, 0 < ε →
      abelSincIntegral ε 1 = abelSincIntegral ε (1 / 2) + ∫ w in (1 / 2 : ℝ)..1, g ε w := by
    intro ε hε
    have hcont : ContinuousOn (g ε) (Set.Icc (1 / 2) 1) := by
      refine (by fun_prop : Continuous (fun w : ℝ ↦
        -(w * Real.sinh (π * ε) - ε * Real.sin (π * w)))).continuousOn.div
        (by fun_prop) fun w _ ↦ ?_
      have h2 : 0 < Real.cosh (π * ε) + Real.cos (π * w) := by
        linarith [Real.one_lt_cosh.mpr (by positivity : π * ε ≠ 0),
          (abs_le.mp (Real.abs_cos_le_one (π * w))).1]
      exact (mul_pos (by positivity : 0 < ε ^ 2 + w ^ 2) h2).ne'
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := abelSincIntegral ε) (fun w _ ↦ hasDerivAt_abelSincIntegral hε w)
      (hcont.intervalIntegrable_of_Icc (by norm_num))
    linarith
  let φ : ℝ → ℝ → ℝ := fun ε u ↦ if u ≤ 1 / (2 * ε) then ε * g ε (1 - ε * u) else 0
  have hsub : ∀ ε : ℝ, 0 < ε →
      ∫ w in (1 / 2 : ℝ)..1, g ε w = ∫ u in Set.Ioi (0 : ℝ), φ ε u := by
    intro ε hε
    have h1 : ∫ u in (0 : ℝ)..(1 / (2 * ε)), ε * g ε (1 - ε * u) =
        ∫ w in (1 / 2 : ℝ)..1, g ε w := by
      have h := intervalIntegral.integral_comp_sub_left (fun x ↦ g ε x) (1 : ℝ)
        (a := (0 : ℝ)) (b := 1 / 2)
      have h2 := intervalIntegral.integral_comp_mul_left (fun x ↦ g ε (1 - x)) (c := ε)
        (a := (0 : ℝ)) (b := 1 / (2 * ε)) hε.ne'
      have hmul : ε * (1 / (2 * ε)) = 1 / 2 := by field_simp [hε.ne']
      rw [mul_zero, hmul] at h2
      rw [sub_zero, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at h
      rw [intervalIntegral.integral_const_mul, h2, smul_eq_mul, h]
      field_simp [hε.ne']
    rw [← h1, intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 1 / (2 * ε)),
      ← MeasureTheory.integral_indicator measurableSet_Ioc,
      ← MeasureTheory.integral_indicator measurableSet_Ioi]
    congr 1; ext u
    by_cases hu0 : 0 < u <;> by_cases hu1 : u ≤ 1 / (2 * ε)
    · rw [Set.indicator_of_mem (Set.mem_Ioc.mpr ⟨hu0, hu1⟩),
        Set.indicator_of_mem (Set.mem_Ioi.mpr hu0)]
      exact (ite_eq_left_iff.mpr fun h ↦ (h hu1).elim).symm
    · rw [Set.indicator_of_notMem (fun h : u ∈ Set.Ioc _ _ ↦ hu1 h.2),
        Set.indicator_of_mem (Set.mem_Ioi.mpr hu0)]
      exact (ite_eq_right_iff.mpr fun h ↦ (hu1 h).elim).symm
    · rw [Set.indicator_of_notMem (fun h : u ∈ Set.Ioc _ _ ↦ hu0 h.1),
        Set.indicator_of_notMem (fun h : u ∈ Set.Ioi _ ↦ hu0 h)]
    · rw [Set.indicator_of_notMem (fun h : u ∈ Set.Ioc _ _ ↦ hu0 h.1),
        Set.indicator_of_notMem (fun h : u ∈ Set.Ioi _ ↦ hu0 h)]
  have hlim_tail : Tendsto (fun ε : ℝ ↦ ∫ u in Set.Ioi (0 : ℝ), φ ε u) (𝓝[>] 0)
      (𝓝 (∫ u in Set.Ioi (0 : ℝ), -(2 / π) / (1 + u ^ 2))) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (bound := fun u : ℝ ↦ 16 / (1 + u ^ 2)) ?_ ?_ ?_ ?_
    · filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < 1 / (2 * π))] with ε hε
      have hε0 : 0 < ε := hε.1
      have hcont : Continuous (fun u : ℝ ↦ ε * g ε (1 - ε * u)) := by
        refine continuous_const.mul ((by fun_prop : Continuous (fun u : ℝ ↦
          -((1 - ε * u) * Real.sinh (π * ε) - ε * Real.sin (π * (1 - ε * u))))).div
          (by fun_prop) fun u ↦ ?_)
        have h2 : 0 < Real.cosh (π * ε) + Real.cos (π * (1 - ε * u)) := by
          linarith [Real.one_lt_cosh.mpr (by positivity : π * ε ≠ 0),
            (abs_le.mp (Real.abs_cos_le_one (π * (1 - ε * u)))).1]
        exact (mul_pos (by positivity : 0 < ε ^ 2 + (1 - ε * u) ^ 2) h2).ne'
      exact (Measurable.ite (measurableSet_le measurable_id measurable_const)
        hcont.measurable measurable_const).aestronglyMeasurable.restrict
    · filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < 1 / (2 * π))] with ε hε
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have hε0 : 0 < ε := hε.1
      have hu0 : 0 < u := hu
      dsimp only [φ]
      split_ifs with hle
      · have hεu : ε * u ≤ 1 / 2 := by
          have h := mul_le_mul_of_nonneg_left hle hε0.le
          have hmul : ε * (1 / (2 * ε)) = 1 / 2 := by field_simp [hε0.ne']
          rwa [hmul] at h
        have hπε : π * ε ≤ 1 / 2 := by
          have h := mul_le_mul_of_nonneg_left hε.2.le Real.pi_pos.le
          have hmul : π * (1 / (2 * π)) = 1 / 2 := by field_simp [Real.pi_pos.ne']
          rwa [hmul] at h
        have hsinh_le : Real.sinh (π * ε) ≤ 2 * π * ε := by
          have h := (sinh_sub_self_bound (by positivity) hπε).2
          nlinarith [mul_pos Real.pi_pos hε0]
        have hnum : |ε * ((1 - ε * u) * Real.sinh (π * ε) - ε * Real.sin (π * (1 - ε * u)))| ≤
            8 * ε ^ 2 := by
          rw [abs_mul, abs_of_pos hε0, show π * (1 - ε * u) = π - π * ε * u by ring,
            Real.sin_pi_sub]
          have h1 : |(1 - ε * u) * Real.sinh (π * ε)| ≤ 2 * π * ε := by
            have hsn : 0 ≤ Real.sinh (π * ε) := Real.sinh_nonneg_iff.mpr (by positivity)
            rw [abs_mul, abs_of_nonneg (by linarith), abs_of_nonneg hsn]
            nlinarith [mul_pos hε0 hu0]
          have h2 : |ε * Real.sin (π * ε * u)| ≤ ε := by
            rw [abs_mul, abs_of_pos hε0]
            exact mul_le_of_le_one_right hε0.le (Real.abs_sin_le_one _)
          have htri := (abs_sub _ _).trans (add_le_add h1 h2)
          nlinarith [Real.pi_lt_d2]
        have hch_ge : 1 + (π * ε) ^ 2 / 2 ≤ Real.cosh (π * ε) := by
          have hd1 : ∀ t : ℝ, HasDerivAt (fun s ↦ Real.sinh s - s) (Real.cosh t - 1) t :=
            fun t ↦ (Real.hasDerivAt_sinh t).sub (hasDerivAt_id t)
          have hm1 := monotone_of_deriv_nonneg (fun t ↦ (hd1 t).differentiableAt) fun t ↦ by
            rw [(hd1 t).deriv]; linarith [Real.one_le_cosh t]
          have hd2 : ∀ t : ℝ, HasDerivAt (fun s ↦ Real.cosh s - (1 + s ^ 2 / 2))
              (Real.sinh t - t) t := fun t ↦
            (Real.hasDerivAt_cosh t).sub
              ((((hasDerivAt_pow 2 t).div_const 2).const_add 1).congr_deriv (by ring))
          have hm2 : MonotoneOn (fun s ↦ Real.cosh s - (1 + s ^ 2 / 2)) (Set.Ici 0) :=
            monotoneOn_of_deriv_nonneg (convex_Ici 0)
              (fun t _ ↦ (hd2 t).continuousAt.continuousWithinAt)
              (fun t _ ↦ (hd2 t).differentiableAt.differentiableWithinAt) fun t ht ↦ by
                rw [(hd2 t).deriv]
                have h0 := hm1 (interior_subset ht)
                simp only [Real.sinh_zero, sub_zero] at h0
                exact h0
          have h0 := hm2 (le_rfl : (0 : ℝ) ∈ Set.Ici 0)
            (Set.mem_Ici.mpr (by positivity : (0 : ℝ) ≤ π * ε)) (by positivity)
          simp only [Real.cosh_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
            zero_div, add_zero, sub_self] at h0
          linarith
        have h1mcos : 2 * ε ^ 2 * u ^ 2 ≤ 1 - Real.cos (π * ε * u) := by
          have h2 : 1 - Real.cos (π * ε * u) = 2 * Real.sin (π * ε * u / 2) ^ 2 := by
            have := Real.cos_two_mul' (π * ε * u / 2)
            rw [show 2 * (π * ε * u / 2) = π * ε * u by ring] at this
            linarith [Real.sin_sq_add_cos_sq (π * ε * u / 2)]
          rw [h2]
          have hle_sin : ε * u ≤ Real.sin (π * ε * u / 2) := by
            have h := Real.le_sin_mul (x := ε * u) (by positivity) (by linarith)
            rwa [show π / 2 * (ε * u) = π * ε * u / 2 by ring] at h
          nlinarith [pow_le_pow_left₀ (by positivity) hle_sin 2]
        have hdenom2 : 2 * ε ^ 2 * (1 + u ^ 2) ≤
            Real.cosh (π * ε) + Real.cos (π * (1 - ε * u)) := by
          rw [show π * (1 - ε * u) = π - π * ε * u by ring, Real.cos_pi_sub]
          have hpi2 : 4 ≤ π ^ 2 := by nlinarith [Real.pi_gt_three]
          nlinarith [sq_nonneg ε]
        have hdenom : (1 / 2 : ℝ) * ε ^ 2 * (1 + u ^ 2) ≤
            (ε ^ 2 + (1 - ε * u) ^ 2) * (Real.cosh (π * ε) + Real.cos (π * (1 - ε * u))) := by
          have h1 : (1 / 4 : ℝ) ≤ ε ^ 2 + (1 - ε * u) ^ 2 := by nlinarith
          nlinarith [mul_le_mul h1 hdenom2 (by positivity) (by positivity)]
        rw [Real.norm_eq_abs]; dsimp only [g]
        rw [mul_div_assoc', abs_div, mul_neg, abs_neg,
          abs_of_pos (lt_of_lt_of_le (by positivity) hdenom)]
        calc |ε * ((1 - ε * u) * Real.sinh (π * ε) - ε * Real.sin (π * (1 - ε * u)))| /
              ((ε ^ 2 + (1 - ε * u) ^ 2) * (Real.cosh (π * ε) + Real.cos (π * (1 - ε * u))))
            ≤ (8 * ε ^ 2) / ((1 / 2 : ℝ) * ε ^ 2 * (1 + u ^ 2)) := by gcongr
          _ = 16 / (1 + u ^ 2) := by
              field_simp [hε0.ne', (by positivity : 0 < 1 + u ^ 2).ne']; ring
      · rw [Real.norm_eq_abs, abs_zero]; positivity
    · simpa only [div_eq_mul_inv] using (integrable_inv_one_add_sq.integrableOn).const_mul 16
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have hu0 : 0 < u := hu
      have hev : ∀ᶠ ε : ℝ in 𝓝[>] 0, u ≤ 1 / (2 * ε) := by
        filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < 1 / (2 * u))] with ε hε
        have h2ε : 0 < 2 * ε := by linarith [hε.1]
        rw [le_div_iff₀ h2ε]
        linarith [(lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * u)).mp hε.2]
      refine Tendsto.congr' (f₁ := fun ε ↦ ε * g ε (1 - ε * u))
        (hev.mono fun ε hle ↦ (ite_eq_left_iff.mpr fun h ↦ (h hle).elim).symm) ?_
      have hnum_lim : Tendsto (fun ε : ℝ ↦
          -((1 - ε * u) * (Real.sinh (π * ε) / ε) - Real.sin (π * ε * u))) (𝓝[>] 0) (𝓝 (-π)) := by
        have h1 : Tendsto (fun ε : ℝ ↦ 1 - ε * u) (𝓝[>] 0) (𝓝 1) := by
          have hc : Continuous (fun ε : ℝ ↦ 1 - ε * u) := by fun_prop
          simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
        have h2 : Tendsto (fun ε : ℝ ↦ Real.sinh (π * ε) / ε) (𝓝[>] 0) (𝓝 π) := by
          have hd : HasDerivAt (fun x : ℝ ↦ Real.sinh (π * x)) π 0 :=
            ((Real.hasDerivAt_sinh (π * 0)).comp 0 ((hasDerivAt_id 0).const_mul π)).congr_deriv
              (by simp [Real.cosh_zero])
          simpa [Function.comp_def, smul_eq_mul, div_eq_inv_mul] using hd.tendsto_slope_zero_right
        have h3 : Tendsto (fun ε : ℝ ↦ Real.sin (π * ε * u)) (𝓝[>] 0) (𝓝 0) := by
          have hc : Continuous (fun ε : ℝ ↦ Real.sin (π * ε * u)) := by fun_prop
          simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
        simpa using ((h1.mul h2).sub h3).neg
      have hden1_lim : Tendsto (fun ε : ℝ ↦ ε ^ 2 + (1 - ε * u) ^ 2) (𝓝[>] 0) (𝓝 1) := by
        have hc : Continuous (fun ε : ℝ ↦ ε ^ 2 + (1 - ε * u) ^ 2) := by fun_prop
        simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
      have hden2_lim : Tendsto (fun ε : ℝ ↦
          (Real.cosh (π * ε) - Real.cos (π * ε * u)) / ε ^ 2) (𝓝[>] 0)
          (𝓝 (π ^ 2 / 2 * (1 + u ^ 2))) := by
        have hc1 : Tendsto (fun ε : ℝ ↦ (Real.cosh (π * ε) - 1) / ε ^ 2) (𝓝[>] 0)
            (𝓝 (π ^ 2 / 2)) := by
          have hsc : ∀ ε : ℝ, (Real.cosh (π * ε) - 1) / ε ^ 2 =
              2 * (Real.sinh (π * ε / 2) / ε) ^ 2 := fun ε ↦ by
            have hsub : Real.cosh (π * ε) - 1 = 2 * Real.sinh (π * ε / 2) ^ 2 := by
              have h := Real.cosh_sq_sub_sinh_sq (π * ε / 2)
              have h2 := Real.cosh_two_mul (π * ε / 2)
              rw [show 2 * (π * ε / 2) = π * ε by ring] at h2
              linarith
            rw [hsub]; ring
          simp_rw [hsc]
          have hd_in : HasDerivAt (fun x : ℝ ↦ π * x / 2) (π / 2) 0 := by
            simpa using ((hasDerivAt_id (0 : ℝ)).const_mul π).div_const 2
          have hd : HasDerivAt (fun x : ℝ ↦ Real.sinh (π * x / 2)) (π / 2) 0 :=
            hd_in.sinh.congr_deriv (by simp [Real.cosh_zero])
          have hsl : Tendsto (fun ε : ℝ ↦ Real.sinh (π * ε / 2) / ε) (𝓝[>] 0) (𝓝 (π / 2)) := by
            simpa [smul_eq_mul, div_eq_inv_mul] using hd.tendsto_slope_zero_right
          have hpow := (hsl.pow 2).const_mul 2
          rwa [show 2 * (π / 2) ^ 2 = π ^ 2 / 2 by ring] at hpow
        have hc2 : Tendsto (fun ε : ℝ ↦ (1 - Real.cos (π * ε * u)) / ε ^ 2) (𝓝[>] 0)
            (𝓝 (π ^ 2 / 2 * u ^ 2)) := by
          have hsc : ∀ ε : ℝ, (1 - Real.cos (π * ε * u)) / ε ^ 2 =
              2 * (Real.sin (π * ε * u / 2) / ε) ^ 2 := fun ε ↦ by
            have hsub : 1 - Real.cos (π * ε * u) = 2 * Real.sin (π * ε * u / 2) ^ 2 := by
              have h2 := Real.cos_two_mul' (π * ε * u / 2)
              rw [show 2 * (π * ε * u / 2) = π * ε * u by ring] at h2
              linarith [Real.sin_sq_add_cos_sq (π * ε * u / 2)]
            rw [hsub]; ring
          simp_rw [hsc]
          have hd_in : HasDerivAt (fun x : ℝ ↦ π * x * u / 2) (π * u / 2) 0 := by
            simpa [mul_assoc] using (((hasDerivAt_id (0 : ℝ)).const_mul π).mul_const u).div_const 2
          have hd : HasDerivAt (fun x : ℝ ↦ Real.sin (π * x * u / 2)) (π * u / 2) 0 :=
            hd_in.sin.congr_deriv (by simp [Real.cos_zero])
          have hsl : Tendsto (fun ε : ℝ ↦ Real.sin (π * ε * u / 2) / ε) (𝓝[>] 0)
              (𝓝 (π * u / 2)) := by
            simpa [smul_eq_mul, div_eq_inv_mul] using hd.tendsto_slope_zero_right
          have hpow := (hsl.pow 2).const_mul 2
          rwa [show 2 * (π * u / 2) ^ 2 = π ^ 2 / 2 * u ^ 2 by ring] at hpow
        have hadd := hc1.add hc2
        have hsum_eq : π ^ 2 / 2 + π ^ 2 / 2 * u ^ 2 = π ^ 2 / 2 * (1 + u ^ 2) := by ring
        rw [hsum_eq] at hadd
        exact hadd.congr' (Eventually.of_forall fun ε ↦ by ring)
      have hquot : Tendsto (fun ε : ℝ ↦
          (-((1 - ε * u) * (Real.sinh (π * ε) / ε) - Real.sin (π * ε * u))) /
            ((ε ^ 2 + (1 - ε * u) ^ 2) *
              ((Real.cosh (π * ε) - Real.cos (π * ε * u)) / ε ^ 2)))
          (𝓝[>] 0) (𝓝 (-(2 / π) / (1 + u ^ 2))) := by
        have h := Tendsto.div hnum_lim (hden1_lim.mul hden2_lim)
          (mul_ne_zero one_ne_zero (mul_pos (div_pos (sq_pos_of_pos Real.pi_pos) two_pos)
            (by positivity)).ne')
        have hdiv_eq : -π / (1 * (π ^ 2 / 2 * (1 + u ^ 2))) = -(2 / π) / (1 + u ^ 2) := by
          field_simp [Real.pi_pos.ne', (by positivity : 0 < 1 + u ^ 2).ne']
        rwa [hdiv_eq] at h
      refine hquot.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ε hε
      have hε0 : ε ≠ 0 := (Set.mem_Ioi.mp hε).ne'
      have hden_nz : ε ^ 2 + (1 - ε * u) ^ 2 ≠ 0 :=
        (by positivity : 0 < ε ^ 2 + (1 - ε * u) ^ 2).ne'
      have hch_nz : Real.cosh (π * ε) - Real.cos (π * ε * u) ≠ 0 := by
        have h1 := Real.one_lt_cosh.mpr (mul_ne_zero Real.pi_ne_zero hε0)
        linarith [Real.cos_le_one (π * ε * u)]
      dsimp only [g]
      rw [show π * (1 - ε * u) = π - π * ε * u by ring, Real.sin_pi_sub, Real.cos_pi_sub]
      field_simp [hε0, hden_nz, hch_nz]; ring
  have hint_eval : ∫ u in Set.Ioi (0 : ℝ), -(2 / π) / (1 + u ^ 2) = -1 := by
    rw [show (fun u : ℝ ↦ -(2 / π) / (1 + u ^ 2)) = fun u ↦ -(2 / π) * (1 + u ^ 2)⁻¹ by
      ext u; ring, MeasureTheory.integral_const_mul, integral_Ioi_inv_one_add_sq]
    simp only [Real.arctan_zero, sub_zero]
    field_simp [Real.pi_pos.ne']
  rw [hint_eval] at hlim_tail
  have h0_half : (1 / 2 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 := by norm_num
  have hcomb := (tendsto_abelSincIntegral_zero h0_half).add hlim_tail
  rw [zero_add] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact ((hsplit ε hε).trans (by rw [hsub ε hε])).symm

/-! ### 4. Wallis Alternating-Harmonic Limit -/

/-- Wallis-product evaluation
$\lim_{Y \to \infty} \int_1^Y \mathrm{sgn}_{\sin}(y)\,\frac{dy}{y} = \log 2$. -/
theorem tendsto_integral_sinSign_div_self :
    Tendsto (fun Y : ℝ ↦ ∫ y in (1 : ℝ)..Y, sinSign y / y) atTop (𝓝 (Real.log 2)) := by
  have hint_seg : ∀ a b : ℝ, 1 ≤ a → a ≤ b →
      IntervalIntegrable (fun y : ℝ ↦ sinSign y / y) volume a b := fun a b ha hab ↦ by
    refine (intervalIntegrable_const (c := (1 : ℝ))).mono_fun
      (measurable_sinSign.div measurable_id).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with y hy
    rw [Set.uIoc_of_le hab] at hy
    have hy1 : 1 ≤ y := ha.trans hy.1.le
    rw [Real.norm_eq_abs, abs_div, abs_sinSign, abs_of_pos (zero_lt_one.trans_le hy1),
      one_div, norm_one]
    exact inv_le_one_of_one_le₀ hy1
  have hseg_one_pi : ∫ y in (1 : ℝ)..π, sinSign y / y = Real.log π := by
    have heq : ∫ y in (1 : ℝ)..π, sinSign y / y = ∫ y in (1 : ℝ)..π, y⁻¹ :=
      intervalIntegral.integral_congr fun y hy ↦ by
        rw [Set.uIcc_of_le (by linarith [Real.two_le_pi])] at hy
        rw [sinSign_of_mem_Icc_zero_pi (by linarith [hy.1]) hy.2, one_div]
    rw [heq, integral_inv_of_pos zero_lt_one Real.pi_pos, div_one]
  have hseg_k : ∀ k : ℕ, 1 ≤ k →
      ∫ y in ((k : ℝ) * π)..(((k + 1 : ℕ) : ℝ) * π), sinSign y / y =
        (-1 : ℝ) ^ k * Real.log (((k + 1 : ℕ) : ℝ) / k) := by
    intro k hk
    have hk_pos : (0 : ℝ) < (k : ℝ) * π := mul_pos (Nat.cast_pos.mpr hk) Real.pi_pos
    have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) * π := by positivity
    have hle : (k : ℝ) * π ≤ ((k + 1 : ℕ) : ℝ) * π := by push_cast; nlinarith [Real.pi_pos]
    have hae : ∀ᵐ y : ℝ ∂volume, y ∈ Set.uIoc ((k : ℝ) * π) (((k + 1 : ℕ) : ℝ) * π) →
        sinSign y / y = (-1 : ℝ) ^ k * y⁻¹ := by
      filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (((k + 1 : ℕ) : ℝ) * π))]
        with y hy_ne hy_mem
      rw [Set.uIoc_of_le hle] at hy_mem
      rw [sinSign_eq_neg_one_pow hy_mem.1 (lt_of_le_of_ne hy_mem.2 hy_ne), div_eq_mul_inv]
    rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_const_mul,
      integral_inv_of_pos hk_pos hk1_pos]
    congr 2; field_simp [Real.pi_ne_zero]
  have hsum_N : ∀ N : ℕ, 1 ≤ N →
      ∫ y in (1 : ℝ)..((N : ℝ) * π), sinSign y / y =
        Real.log π + ∑ k ∈ Finset.Ico 1 N, (-1 : ℝ) ^ k * Real.log (((k + 1 : ℕ) : ℝ) / k) := by
    intro N hN
    induction N with
    | zero => omega
    | succ n ih =>
      rcases eq_or_ne n 0 with rfl | hn0
      · simp [hseg_one_pi]
      · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
        have h1n : (1 : ℝ) ≤ (n : ℝ) * π := by
          have : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn1; nlinarith [Real.two_le_pi]
        have hnn1 : (n : ℝ) * π ≤ ((n + 1 : ℕ) : ℝ) * π := by push_cast; nlinarith [Real.pi_pos]
        rw [← intervalIntegral.integral_add_adjacent_intervals (hint_seg 1 _ le_rfl h1n)
          (hint_seg _ _ h1n hnn1), ih hn1, hseg_k n hn1, Finset.sum_Ico_succ_top hn1, add_assoc]
  have hodd : Tendsto (fun m : ℕ ↦ ∫ y in (1 : ℝ)..(((2 * m + 1 : ℕ) : ℝ) * π),
      sinSign y / y) atTop (𝓝 (Real.log 2)) := by
    have hlog_W : Tendsto (fun m : ℕ ↦ Real.log π - Real.log
        (∏ i ∈ Finset.range m, ((2 : ℝ) * i + 2) / (2 * i + 1) * ((2 * i + 2) / (2 * i + 3))))
        atTop (𝓝 (Real.log 2)) := by
      have hW := (Real.continuousAt_log (by positivity : π / 2 ≠ 0)).tendsto.comp
        Real.tendsto_prod_pi_div_two
      rw [show Real.log 2 = Real.log π - Real.log (π / 2) by
        rw [Real.log_div Real.pi_ne_zero two_ne_zero]; ring]
      exact tendsto_const_nhds.sub hW
    refine hlog_W.congr fun m ↦ ?_
    rw [hsum_N (2 * m + 1) (by omega)]
    suffices ∑ k ∈ Finset.Ico 1 (2 * m + 1), (-1 : ℝ) ^ k * Real.log (((k + 1 : ℕ) : ℝ) / k) =
        -Real.log (∏ i ∈ Finset.range m,
          ((2 : ℝ) * i + 2) / (2 * i + 1) * ((2 * i + 2) / (2 * i + 3))) by linarith
    induction m with
    | zero => simp
    | succ j ih =>
      have hIco : Finset.Ico 1 (2 * (j + 1) + 1) =
          insert (2 * j + 2) (insert (2 * j + 1) (Finset.Ico 1 (2 * j + 1))) := by
        ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      have hnot1 : 2 * j + 2 ∉ insert (2 * j + 1) (Finset.Ico 1 (2 * j + 1)) := by
        simp only [Finset.mem_insert, Finset.mem_Ico]; omega
      have hprod_nz : (∏ i ∈ Finset.range j,
          ((2 : ℝ) * i + 2) / (2 * i + 1) * ((2 * i + 2) / (2 * i + 3))) ≠ 0 :=
        (Finset.prod_pos fun i _ ↦ by positivity).ne'
      rw [hIco, Finset.sum_insert hnot1, Finset.sum_insert (by simp), ih,
        Finset.prod_range_succ, Real.log_mul hprod_nz (by positivity),
        Odd.neg_one_pow ⟨j, rfl⟩, Even.neg_one_pow ⟨j + 1, by ring⟩]
      have hlog_fac : Real.log (((2 : ℝ) * j + 2) / (2 * j + 1) * ((2 * j + 2) / (2 * j + 3))) =
          Real.log (((2 * j + 1 + 1 : ℕ) : ℝ) / (2 * j + 1 : ℕ)) -
            Real.log (((2 * j + 2 + 1 : ℕ) : ℝ) / (2 * j + 2 : ℕ)) := by
        rw [← Real.log_div (by positivity) (by positivity)]
        congr 1; push_cast; field_simp; ring
      rw [hlog_fac]; ring
  rw [Metric.tendsto_atTop] at hodd ⊢
  intro ε hε
  obtain ⟨M₁, hM₁⟩ := hodd (ε / 2) (half_pos hε)
  obtain ⟨M₂, hM₂⟩ := exists_nat_gt (4 / ε)
  set M := max (max M₁ M₂) 1
  refine ⟨((2 * M + 1 : ℕ) : ℝ) * π, fun Y hY ↦ ?_⟩
  set m : ℕ := ⌊(Y / π - 1) / 2⌋₊
  have hY_div : (2 * (M : ℝ) + 1) ≤ Y / π := by
    rw [le_div_iff₀ Real.pi_pos]; push_cast at hY; exact hY
  have hm_ge_M : M ≤ m := Nat.le_floor (by linarith)
  have hm1 : 1 ≤ m := (le_max_right _ _).trans hm_ge_M
  have hYm_lo : ((2 * m + 1 : ℕ) : ℝ) * π ≤ Y := by
    have hfl : (m : ℝ) ≤ (Y / π - 1) / 2 := Nat.floor_le (by linarith)
    rw [← le_div_iff₀ Real.pi_pos]; push_cast; linarith
  have hYm_hi : Y ≤ ((2 * m + 3 : ℕ) : ℝ) * π := by
    have hfl : (Y / π - 1) / 2 < (m : ℝ) + 1 := Nat.lt_floor_add_one _
    have hlt := (div_lt_iff₀ Real.pi_pos).mp (by linarith : Y / π < 2 * (m : ℝ) + 3)
    push_cast; linarith
  have h1_lo : (1 : ℝ) ≤ ((2 * m + 1 : ℕ) : ℝ) * π := by
    have : (3 : ℝ) ≤ (2 * m + 1 : ℕ) := by exact_mod_cast (by omega : 3 ≤ 2 * m + 1)
    nlinarith [Real.two_le_pi]
  have hsplit : (∫ y in (1 : ℝ)..Y, sinSign y / y) -
      (∫ y in (1 : ℝ)..(((2 * m + 1 : ℕ) : ℝ) * π), sinSign y / y) =
      ∫ y in (((2 * m + 1 : ℕ) : ℝ) * π)..Y, sinSign y / y := by
    linarith [intervalIntegral.integral_add_adjacent_intervals
      (hint_seg 1 _ le_rfl h1_lo) (hint_seg _ Y h1_lo hYm_lo)]
  have hrem_le : |∫ y in (((2 * m + 1 : ℕ) : ℝ) * π)..Y, sinSign y / y| < ε / 2 := by
    calc |∫ y in (((2 * m + 1 : ℕ) : ℝ) * π)..Y, sinSign y / y|
        ≤ ∫ y in (((2 * m + 1 : ℕ) : ℝ) * π)..Y, |sinSign y / y| :=
          intervalIntegral.abs_integral_le_integral_abs hYm_lo
      _ ≤ ∫ _ in (((2 * m + 1 : ℕ) : ℝ) * π)..Y, (((2 * m + 1 : ℕ) : ℝ) * π)⁻¹ :=
          intervalIntegral.integral_mono_on hYm_lo (hint_seg _ Y h1_lo hYm_lo).abs
            intervalIntegrable_const fun y hy ↦ by
              rw [abs_div, abs_sinSign, abs_of_pos ((zero_lt_one.trans_le h1_lo).trans_le hy.1),
                one_div]
              exact inv_anti₀ (zero_lt_one.trans_le h1_lo) hy.1
      _ = (Y - ((2 * m + 1 : ℕ) : ℝ) * π) * (((2 * m + 1 : ℕ) : ℝ) * π)⁻¹ := by
          rw [intervalIntegral.integral_const, smul_eq_mul]
      _ ≤ (2 * π) * (((2 * m + 1 : ℕ) : ℝ) * π)⁻¹ := by gcongr; push_cast at hYm_hi ⊢; linarith
      _ = 2 / ((2 * m + 1 : ℕ) : ℝ) := by
          field_simp [Real.pi_ne_zero, (by positivity : ((2 * m + 1 : ℕ) : ℝ) ≠ 0)]
      _ < ε / 2 := by
          have hm_gt : 4 / ε < (m : ℝ) := hM₂.trans_le
            (Nat.cast_le.mpr (((le_max_right M₁ M₂).trans (le_max_left _ 1)).trans hm_ge_M))
          have h2m : 4 / ε < ((2 * m + 1 : ℕ) : ℝ) := by push_cast; linarith
          rw [div_lt_iff₀ hε] at h2m
          rw [div_lt_div_iff₀ (by positivity) zero_lt_two]; linarith
  have hd1 := hM₁ m (((le_max_left M₁ M₂).trans (le_max_left _ 1)).trans hm_ge_M)
  rw [Real.dist_eq] at hd1 ⊢
  rw [← hsplit] at hrem_le
  exact abs_lt.mpr ⟨by linarith [(abs_lt.mp hrem_le).1, (abs_lt.mp hd1).1],
    by linarith [(abs_lt.mp hrem_le).2, (abs_lt.mp hd1).2]⟩

end RiemannZeta
