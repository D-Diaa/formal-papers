module

public import PaperLib.Analysis.SpecialFunctions.ComplexIncompleteGamma
public import PaperLib.Analysis.SpecialFunctions.GammaRatio

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Finite-Interval Log-Power Mellin Integrals and Geometric-Weighted Series

This module develops finite-interval log-power Mellin integrals
$$\int_0^b t^{\mu - 1} (-\log(a t))^k\, dt
  = a^{-\mu} \mu^{-(k+1)} \Gamma(k + 1, -\mu \log(a b))$$
across all sharp parameter regimes, together with their geometric-weighted series
representations for integrals of the form
$$\int_0^b \frac{t^{m - 1} (-\log(a t))^k}{1 + c t^p}\, dt$$
and concrete positive, divergence, and non-integrability boundary witnesses.

## Main declarations

* `Complex.integrableOn_cpow_mul_neg_log_cpow_Ioc_of_lt`,
  `Complex.integral_Ioc_cpow_mul_neg_log_cpow_of_mul_lt_one`: log-power Mellin integrability
  and identity on `(0, b]` when `0 < a`, `0 < b`, `a * b < 1`, `0 < μ.re`, and arbitrary
  `k : ℂ`.
* `Complex.integral_Ioc_cpow_mul_neg_log_cpow_of_mul_eq_one`,
  `Complex.integral_Ioc_cpow_mul_neg_log_cpow_of_mul_eq_one_gamma`: boundary case `a * b = 1`
  for `0 < μ.re` and `-1 < k.re`.
* `Complex.integrableOn_cpow_mul_neg_log_cpow_Ioc_of_re_pos`,
  `Complex.integrableOn_cpow_mul_neg_log_cpow_Ioc_of_pos`,
  `Complex.integral_Ioc_cpow_mul_neg_log_cpow_of_pos`: all-range `a, b > 0` (including
  `a * b > 1`) for real `0 < μ` and `-1 < k.re`.
* `Complex.integrableOn_cpow_mul_neg_log_pow_Ioc`,
  `Complex.integral_Ioc_cpow_mul_neg_log_pow`: natural-number power `k : ℕ` for arbitrary
  complex `a ≠ 0`, `0 < b`, and `0 < μ.re`.
* `Complex.hasSum_integral_Ioc_cpow_mul_neg_log_cpow_div_one_add_of_mul_lt_one`,
  `Complex.integral_Ioc_cpow_mul_neg_log_cpow_div_one_add_of_mul_lt_one`,
  `Complex.hasSum_integral_Ioc_cpow_mul_neg_log_cpow_div_one_add_of_mul_eq_one`,
  `Complex.integral_Ioc_cpow_mul_neg_log_cpow_div_one_add_of_mul_eq_one`,
  `Complex.hasSum_integral_Ioc_cpow_mul_neg_log_cpow_div_one_add_of_pos`,
  `Complex.integral_Ioc_cpow_mul_neg_log_cpow_div_one_add_of_pos`,
  `Complex.hasSum_integral_Ioc_cpow_mul_neg_log_pow_div_one_add`,
  `Complex.integral_Ioc_cpow_mul_neg_log_pow_div_one_add` (together with their `b = 1` and
  `Gamma` specializations): geometric-weighted log-power Mellin series identities.
* Concrete witnesses: `Complex.hasSum_neg_half_pow_div_add_one_witness`,
  `Complex.integral_Ioc_inv_one_add_half_mul_eq`,
  `Complex.not_summable_neg_two_I_pow_div_add_one`,
  `Complex.integral_Ioc_inv_one_add_two_I_mul_ne_tsum`,
  `Complex.not_integrableOn_neg_log_cpow_neg_one_Ioc`.
-/

public section

namespace Complex

open Filter MeasureTheory Set
open scoped Topology Interval

/-! ### Elementary Complex Power and Logarithm Identities -/

section Helpers

private lemma mul_cpow_ofReal_pos {z : ℂ} (hz : z ≠ 0) {r : ℝ} (hr : 0 < r) (k : ℂ) :
    (z * (r : ℂ)) ^ k = z ^ k * (r : ℂ) ^ k := by
  have hrC : (r : ℂ) ≠ 0 := ofReal_ne_zero.mpr hr.ne'
  rw [cpow_def_of_ne_zero (mul_ne_zero hz hrC), cpow_def_of_ne_zero hz,
    cpow_def_of_ne_zero hrC]
  have harg : (r : ℂ).arg = 0 := arg_ofReal_of_nonneg hr.le
  have hlog : Complex.log (z * (r : ℂ)) = Complex.log z + Complex.log (r : ℂ) :=
    Complex.log_mul hz hrC ⟨by rw [harg, add_zero]; exact neg_pi_lt_arg z,
      by rw [harg, add_zero]; exact arg_le_pi z⟩
  rw [hlog, add_mul, Complex.exp_add]

private lemma cpow_ofReal_exp_ofReal_mul {r : ℝ} (z : ℂ) :
    ((Real.exp r : ℝ) : ℂ) ^ z = Complex.exp (z * (r : ℂ)) := by
  have hpos : 0 < Real.exp r := Real.exp_pos r
  rw [cpow_def_of_ne_zero (ofReal_ne_zero.mpr hpos.ne'), ← ofReal_log hpos.le, Real.log_exp,
    mul_comm]

private lemma ofReal_inv_cpow {r : ℝ} (hr : 0 < r) (z : ℂ) :
    ((r⁻¹ : ℝ) : ℂ) ^ z = (r : ℂ) ^ (-z) := by
  have harg : (r : ℂ).arg ≠ Real.pi := by
    rw [arg_ofReal_of_nonneg hr.le]
    exact Real.pi_pos.ne
  rw [ofReal_inv, Complex.inv_cpow _ _ harg, Complex.cpow_neg]

private lemma ofReal_neg_cpow {r : ℝ} (hr : 0 < r) (k : ℂ) :
    ((-r : ℝ) : ℂ) ^ k = (r : ℂ) ^ k * Complex.exp (Real.pi * I * k) := by
  have hrC : (r : ℂ) ≠ 0 := ofReal_ne_zero.mpr hr.ne'
  have hnegC : ((-r : ℝ) : ℂ) ≠ 0 := by simpa using neg_ne_zero.mpr hrC
  rw [cpow_def_of_ne_zero hnegC, cpow_def_of_ne_zero hrC]
  have hlog_neg : Complex.log ((-r : ℝ) : ℂ) = (Real.log r : ℂ) + Real.pi * I := by
    rw [Complex.log, Complex.norm_real, Real.norm_of_nonpos (by linarith), neg_neg,
      Complex.arg_ofReal_of_neg (by linarith)]
  have hlog_pos : Complex.log (r : ℂ) = (Real.log r : ℂ) := (ofReal_log hr.le).symm
  rw [hlog_neg, hlog_pos, add_mul, Complex.exp_add]

private lemma neg_log_ofReal_mul_split {a : ℂ} (ha : a ≠ 0) {b t : ℝ} (hb : 0 < b)
    (ht : 0 < t) :
    -Complex.log (a * (t : ℂ)) =
      -Complex.log (a * (b : ℂ)) + (Real.log (b / t) : ℂ) := by
  have hbC : (b : ℂ) ≠ 0 := ofReal_ne_zero.mpr hb.ne'
  have hab : a * (b : ℂ) ≠ 0 := mul_ne_zero ha hbC
  have htb : 0 < t / b := div_pos ht hb
  have hfac : a * (t : ℂ) = ((t / b : ℝ) : ℂ) * (a * (b : ℂ)) := by
    push_cast
    field_simp [hbC]
  rw [hfac, Complex.log_ofReal_mul htb hab, Real.log_div ht.ne' hb.ne',
    Real.log_div hb.ne' ht.ne']
  push_cast
  ring

private lemma cpow_ne_zero_of_ne_zero {z : ℂ} (hz : z ≠ 0) (w : ℂ) : z ^ w ≠ 0 := by
  rw [cpow_def_of_ne_zero hz]
  exact Complex.exp_ne_zero _

end Helpers

/-! ### Single-Term Finite Log-Power Mellin Integrals -/

section SingleTermMellin

private lemma lt_one_subst_image {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a * b < 1) :
    (fun s : ℝ ↦ b * Real.exp (Real.log (a * b) * (s - 1))) '' Ioi 1 = Ioo 0 b := by
  have hab_pos : 0 < a * b := mul_pos ha hb
  have hL_neg : Real.log (a * b) < 0 := Real.log_neg hab_pos hab
  ext t
  simp only [mem_image, mem_Ioi, mem_Ioo]
  constructor
  · rintro ⟨s, hs, rfl⟩
    refine ⟨mul_pos hb (Real.exp_pos _), ?_⟩
    have hmul : Real.log (a * b) * (s - 1) < 0 := mul_neg_of_neg_of_pos hL_neg (sub_pos.mpr hs)
    simpa [mul_one] using mul_lt_mul_of_pos_left (Real.exp_lt_one_iff.mpr hmul) hb
  · rintro ⟨ht0, htb⟩
    refine ⟨1 + Real.log (t / b) / Real.log (a * b), ?_, ?_⟩
    · have hlog_neg : Real.log (t / b) < 0 :=
        Real.log_neg (div_pos ht0 hb) ((div_lt_one hb).mpr htb)
      linarith [div_pos_of_neg_of_neg hlog_neg hL_neg]
    · rw [add_sub_cancel_left, mul_div_cancel₀ _ hL_neg.ne, Real.exp_log (div_pos ht0 hb),
        mul_div_cancel₀ _ hb.ne']

private lemma lt_one_subst_hasDerivWithinAt {a b : ℝ} :
    ∀ s ∈ Ioi (1 : ℝ),
      HasDerivWithinAt (fun s : ℝ ↦ b * Real.exp (Real.log (a * b) * (s - 1)))
        (b * (Real.exp (Real.log (a * b) * (s - 1)) * Real.log (a * b))) (Ioi 1) s := by
  intro s _
  have hd : HasDerivAt (fun x : ℝ ↦ Real.log (a * b) * (x - 1)) (Real.log (a * b)) s := by
    simpa using ((hasDerivAt_id s).sub_const 1).const_mul (Real.log (a * b))
  exact (hd.exp.const_mul b).hasDerivWithinAt

private lemma lt_one_subst_injOn {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a * b < 1) :
    InjOn (fun s : ℝ ↦ b * Real.exp (Real.log (a * b) * (s - 1))) (Ioi 1) := by
  have hL_ne : Real.log (a * b) ≠ 0 := (Real.log_neg (mul_pos ha hb) hab).ne
  intro s₁ _ s₂ _ h
  have h1 := Real.exp_injective (mul_left_cancel₀ hb.ne' h)
  have h2 := mul_left_cancel₀ hL_ne h1
  linarith

private lemma lt_one_subst_integrand_eq {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a * b < 1)
    (μ k : ℂ) {s : ℝ} (hs : 1 < s) :
    let L : ℝ := -Real.log (a * b)
    let t : ℝ := b * Real.exp (Real.log (a * b) * (s - 1))
    |b * (Real.exp (Real.log (a * b) * (s - 1)) * Real.log (a * b))| •
        ((t : ℂ) ^ (μ - 1) * (-Complex.log ((a * t : ℝ) : ℂ)) ^ k) =
      ((a : ℂ) ^ (-μ) * (L : ℂ) ^ (k + 1)) *
        ((s : ℂ) ^ ((k + 1) - 1) *
          Complex.exp (-(-μ * (Real.log (a * b) : ℂ)) * (s : ℂ))) := by
  intro L t
  have hab_pos : 0 < a * b := mul_pos ha hb
  have hL_pos : 0 < L := neg_pos.mpr (Real.log_neg hab_pos hab)
  have ht_pos : 0 < t := mul_pos hb (Real.exp_pos _)
  have hs_pos : 0 < s := zero_lt_one.trans hs
  have htC : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr ht_pos.ne'
  have hderiv_abs :
      |b * (Real.exp (Real.log (a * b) * (s - 1)) * Real.log (a * b))| = L * t := by
    have heq : b * (Real.exp (Real.log (a * b) * (s - 1)) * Real.log (a * b)) = -(L * t) := by
      dsimp only [L, t]; ring
    rw [heq, abs_neg, abs_of_pos (mul_pos hL_pos ht_pos)]
  have h_at : a * t = Real.exp (-L * s) := by
    dsimp only [L, t]
    calc a * (b * Real.exp (Real.log (a * b) * (s - 1)))
        = (a * b) * Real.exp (Real.log (a * b) * (s - 1)) := by ring
      _ = Real.exp (Real.log (a * b)) * Real.exp (Real.log (a * b) * (s - 1)) := by
          rw [Real.exp_log hab_pos]
      _ = Real.exp (Real.log (a * b) + Real.log (a * b) * (s - 1)) := (Real.exp_add _ _).symm
      _ = Real.exp (-(-Real.log (a * b)) * s) := by congr 1; ring
  have h_log_at : -Complex.log ((a * t : ℝ) : ℂ) = ((L * s : ℝ) : ℂ) := by
    have hat_pos : 0 < a * t := mul_pos ha ht_pos
    rw [← ofReal_log hat_pos.le, h_at, Real.log_exp]
    push_cast
    ring
  have ht_eq : t = a⁻¹ * Real.exp (-L * s) := by
    rw [← h_at, inv_mul_cancel_left₀ ha.ne']
  have ht_cpow : (t : ℂ) ^ (μ - 1) * (t : ℂ) =
      (a : ℂ) ^ (-μ) * Complex.exp (-(-μ * (Real.log (a * b) : ℂ)) * (s : ℂ)) := by
    have hpow1 : (t : ℂ) ^ (μ - 1) * (t : ℂ) = (t : ℂ) ^ μ := by
      conv_rhs =>
        rw [show μ = (μ - 1) + 1 by ring, Complex.cpow_add (μ - 1) 1 htC, Complex.cpow_one]
    have hpow2 : (t : ℂ) ^ μ =
        (a : ℂ) ^ (-μ) * Complex.exp (-(-μ * (Real.log (a * b) : ℂ)) * (s : ℂ)) := by
      rw [ht_eq, ofReal_mul, mul_cpow_ofReal_pos (ofReal_ne_zero.mpr (inv_pos.mpr ha).ne')
        (Real.exp_pos _), ofReal_inv_cpow ha, cpow_ofReal_exp_ofReal_mul]
      congr 2
      dsimp only [L]
      push_cast
      ring
    rw [hpow1, hpow2]
  have hlog_cpow : ((L * s : ℝ) : ℂ) ^ k = (L : ℂ) ^ k * (s : ℂ) ^ k := by
    rw [ofReal_mul, Complex.mul_cpow_ofReal_nonneg hL_pos.le hs_pos.le]
  have hL_pow : (L : ℂ) * (L : ℂ) ^ k = (L : ℂ) ^ (k + 1) := by
    conv_rhs =>
      rw [show k + 1 = 1 + k by ring,
        Complex.cpow_add 1 k (ofReal_ne_zero.mpr hL_pos.ne'), Complex.cpow_one]
  rw [hderiv_abs, Complex.real_smul, ofReal_mul, h_log_at, hlog_cpow]
  calc ((L : ℂ) * (t : ℂ)) * ((t : ℂ) ^ (μ - 1) * ((L : ℂ) ^ k * (s : ℂ) ^ k))
      = ((L : ℂ) * (L : ℂ) ^ k) * ((t : ℂ) ^ (μ - 1) * (t : ℂ)) * (s : ℂ) ^ k := by ring
    _ = (L : ℂ) ^ (k + 1) *
          ((a : ℂ) ^ (-μ) * Complex.exp (-(-μ * (Real.log (a * b) : ℂ)) * (s : ℂ))) *
          (s : ℂ) ^ ((k + 1) - 1) := by
        rw [hL_pow, ht_cpow, add_sub_cancel_right]
    _ = ((a : ℂ) ^ (-μ) * (L : ℂ) ^ (k + 1)) *
          ((s : ℂ) ^ ((k + 1) - 1) *
            Complex.exp (-(-μ * (Real.log (a * b) : ℂ)) * (s : ℂ))) := by ring

/-- Integrability of `(t : ℂ) ^ (μ - 1) * (-Complex.log ((a * t : ℝ) : ℂ)) ^ k` on `Ioc 0 b`
when `0 < a`, `0 < b`, `a * b < 1`, and `0 < μ.re`, for arbitrary `k : ℂ`. -/
theorem integrableOn_cpow_mul_neg_log_cpow_Ioc_of_lt {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hab : a * b < 1) {μ : ℂ} (hμ : 0 < μ.re) (k : ℂ) :
    IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (μ - 1) * (-Complex.log ((a * t : ℝ) : ℂ)) ^ k)
      (Ioc 0 b) := by
  have hL_pos : 0 < -Real.log (a * b) := neg_pos.mpr (Real.log_neg (mul_pos ha hb) hab)
  have hz : 0 < (-μ * (Real.log (a * b) : ℂ)).re := by
    rw [neg_mul, neg_re, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero, ← mul_neg]
    exact mul_pos hμ hL_pos
  rw [integrableOn_Ioc_iff_integrableOn_Ioo, ← lt_one_subst_image ha hb hab,
    integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
      lt_one_subst_hasDerivWithinAt (lt_one_subst_injOn ha hb hab)]
  have hint : IntegrableOn (fun s : ℝ ↦
      ((a : ℂ) ^ (-μ) * ((-Real.log (a * b) : ℝ) : ℂ) ^ (k + 1)) *
        ((s : ℂ) ^ ((k + 1) - 1) *
          Complex.exp (-(-μ * (Real.log (a * b) : ℂ)) * (s : ℂ)))) (Ioi 1) :=
    (integrableOn_cpow_mul_exp_neg_mul_Ioi (k + 1) hz).const_mul _
  exact hint.congr_fun (fun s hs ↦ (lt_one_subst_integrand_eq ha hb hab μ k hs).symm)
    measurableSet_Ioi

/-- Exact evaluation of the finite log-power Mellin integral on `Ioc 0 b` when `0 < a`, `0 < b`,
`a * b < 1`, and `0 < μ.re`, valid for arbitrary `k : ℂ`:
$$\int_0^b t^{\mu - 1} (-\log(at))^k\, dt
  = a^{-\mu} \mu^{-(k+1)} \Gamma(k + 1, -\mu \log(ab)).$$ -/
theorem integral_Ioc_cpow_mul_neg_log_cpow_of_mul_lt_one {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hab : a * b < 1) {μ : ℂ} (hμ : 0 < μ.re) (k : ℂ) :
    ∫ t in Ioc (0 : ℝ) b, (t : ℂ) ^ (μ - 1) * (-Complex.log ((a * t : ℝ) : ℂ)) ^ k =
      (a : ℂ) ^ (-μ) * μ ^ (-(k + 1)) *
        Complex.incompleteGamma (k + 1) (-μ * (Real.log (a * b) : ℂ)) := by
  let L : ℝ := -Real.log (a * b)
  let z : ℂ := -μ * (Real.log (a * b) : ℂ)
  have hL_pos : 0 < L := neg_pos.mpr (Real.log_neg (mul_pos ha hb) hab)
  have hz : 0 < z.re := by
    dsimp only [z]
    rw [neg_mul, neg_re, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero, ← mul_neg]
    exact mul_pos hμ hL_pos
  have hμ0 : μ ≠ 0 := ne_zero_of_re_pos hμ
  have hL_C : (L : ℂ) ≠ 0 := ofReal_ne_zero.mpr hL_pos.ne'
  have hz_eq : z = μ * (L : ℂ) := by dsimp only [z, L]; push_cast; ring
  have hz_cpow : z ^ (k + 1) = μ ^ (k + 1) * (L : ℂ) ^ (k + 1) := by
    rw [hz_eq, mul_cpow_ofReal_pos hμ0 hL_pos]
  have hz_ne : z ^ (k + 1) ≠ 0 := cpow_ne_zero_of_ne_zero (ne_zero_of_re_pos hz) _
  have hμ_ne : μ ^ (k + 1) ≠ 0 := cpow_ne_zero_of_ne_zero hμ0 _
  have hinc := Complex.incompleteGamma_eq_cpow_mul_integral (k + 1) hz
  rw [MeasureTheory.integral_Ioc_eq_integral_Ioo, ← lt_one_subst_image ha hb hab,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
      lt_one_subst_hasDerivWithinAt (lt_one_subst_injOn ha hb hab)]
  have hcongr :
      ∫ s in Ioi (1 : ℝ),
        |b * (Real.exp (Real.log (a * b) * (s - 1)) * Real.log (a * b))| •
          (((b * Real.exp (Real.log (a * b) * (s - 1)) : ℝ) : ℂ) ^ (μ - 1) *
            (-Complex.log
              ((a * (b * Real.exp (Real.log (a * b) * (s - 1))) : ℝ) : ℂ)) ^ k) =
      ((a : ℂ) ^ (-μ) * (L : ℂ) ^ (k + 1)) *
        ∫ s in Ioi (1 : ℝ), (s : ℂ) ^ ((k + 1) - 1) * Complex.exp (-z * (s : ℂ)) := by
    rw [← MeasureTheory.integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun s hs ↦
      lt_one_subst_integrand_eq ha hb hab μ k hs
  have hint_eq :
      ∫ s in Ioi (1 : ℝ), (s : ℂ) ^ ((k + 1) - 1) * Complex.exp (-z * (s : ℂ)) =
        Complex.incompleteGamma (k + 1) z / z ^ (k + 1) := by
    rw [hinc, mul_div_cancel_left₀ _ hz_ne]
  rw [hcongr, hint_eq, hz_cpow, Complex.cpow_neg μ (k + 1)]
  dsimp only [z]
  field_simp [hμ_ne, cpow_ne_zero_of_ne_zero hL_C (k + 1)]

private lemma mul_scale_image {b : ℝ} (hb : 0 < b) :
    (fun u : ℝ ↦ b * u) '' Ioc 0 1 = Ioc 0 b := by
  ext t
  simp only [mem_image, mem_Ioc]
  constructor
  · rintro ⟨u, ⟨hu0, hu1⟩, rfl⟩
    exact ⟨mul_pos hb hu0, mul_le_of_le_one_right hb.le hu1⟩
  · rintro ⟨ht0, htb⟩
    exact ⟨t / b, ⟨div_pos ht0 hb, (div_le_one hb).mpr htb⟩, mul_div_cancel₀ t hb.ne'⟩

private lemma mul_scale_hasDerivWithinAt (b : ℝ) :
    ∀ u ∈ Ioc (0 : ℝ) 1, HasDerivWithinAt (fun u : ℝ ↦ b * u) b (Ioc 0 1) u := fun u _ ↦ by
  simpa using ((hasDerivAt_id u).const_mul b).hasDerivWithinAt

private lemma mul_scale_injOn {b : ℝ} (hb : 0 < b) : InjOn (fun u : ℝ ↦ b * u) (Ioc 0 1) :=
  fun _ _ _ _ h ↦ mul_left_cancel₀ hb.ne' h

private lemma eq_one_subst_integrand_eq {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a * b = 1)
    (μ k : ℂ) {u : ℝ} (hu : u ∈ Ioc (0 : ℝ) 1) :
    |b| • (((b * u : ℝ) : ℂ) ^ (μ - 1) * (-Complex.log ((a * (b * u) : ℝ) : ℂ)) ^ k) =
      (a : ℂ) ^ (-μ) * ((u : ℂ) ^ (μ - 1) * ((-Real.log u : ℝ) : ℂ) ^ ((k + 1) - 1)) := by
  have hu0 : 0 < u := hu.1
  have hbC : (b : ℂ) ≠ 0 := ofReal_ne_zero.mpr hb.ne'
  have hb_inv : b = a⁻¹ := eq_inv_of_mul_eq_one_right hab
  have hpow1 : (b : ℂ) * (b : ℂ) ^ (μ - 1) = (a : ℂ) ^ (-μ) := by
    nth_rw 1 [← Complex.cpow_one (b : ℂ)]
    rw [← Complex.cpow_add 1 (μ - 1) hbC, show (1 : ℂ) + (μ - 1) = μ by ring,
      hb_inv, ofReal_inv_cpow ha]
  have hat : a * (b * u) = u := by rw [← mul_assoc, hab, one_mul]
  have hlog : -Complex.log ((a * (b * u) : ℝ) : ℂ) = ((-Real.log u : ℝ) : ℂ) := by
    rw [hat, ← ofReal_log hu0.le, ofReal_neg]
  rw [abs_of_pos hb, Complex.real_smul, ofReal_mul,
    Complex.mul_cpow_ofReal_nonneg hb.le hu0.le, hlog, add_sub_cancel_right]
  calc (b : ℂ) * ((b : ℂ) ^ (μ - 1) * (u : ℂ) ^ (μ - 1) * ((-Real.log u : ℝ) : ℂ) ^ k)
      = ((b : ℂ) * (b : ℂ) ^ (μ - 1)) * ((u : ℂ) ^ (μ - 1) * ((-Real.log u : ℝ) : ℂ) ^ k) := by
        ring
    _ = (a : ℂ) ^ (-μ) * ((u : ℂ) ^ (μ - 1) * ((-Real.log u : ℝ) : ℂ) ^ k) := by rw [hpow1]

private lemma integrableOn_cpow_mul_neg_log_cpow_Ioc_of_eq {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hab : a * b = 1) {μ k : ℂ} (hμ : 0 < μ.re) (hk : -1 < k.re) :
    IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (μ - 1) * (-Complex.log ((a * t : ℝ) : ℂ)) ^ k)
      (Ioc 0 b) := by
  have hk1 : 0 < (k + 1).re := by rw [add_re, one_re]; linarith
  rw [← mul_scale_image hb, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioc
    (mul_scale_hasDerivWithinAt b) (mul_scale_injOn hb)]
  have hint : IntegrableOn (fun u : ℝ ↦
      (a : ℂ) ^ (-μ) * ((u : ℂ) ^ (μ - 1) * ((-Real.log u : ℝ) : ℂ) ^ ((k + 1) - 1)))
      (Ioc 0 1) :=
    (Complex.integrableOn_cpow_mul_neg_log_cpow_Ioc hμ hk1).const_mul _
  exact hint.congr_fun (fun u hu ↦ (eq_one_subst_integrand_eq ha hb hab μ k hu).symm)
    measurableSet_Ioc

/-- Exact evaluation of the finite log-power Mellin integral in the boundary case `a * b = 1`,
in terms of `Complex.Gamma (k + 1)`, for `0 < μ.re` and `-1 < k.re`. -/
theorem integral_Ioc_cpow_mul_neg_log_cpow_of_mul_eq_one_gamma {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hab : a * b = 1) {μ k : ℂ} (hμ : 0 < μ.re) (hk : -1 < k.re) :
    ∫ t in Ioc (0 : ℝ) b, (t : ℂ) ^ (μ - 1) * (-Complex.log ((a * t : ℝ) : ℂ)) ^ k =
      (a : ℂ) ^ (-μ) * μ ^ (-(k + 1)) * Complex.Gamma (k + 1) := by
  have hk1 : 0 < (k + 1).re := by rw [add_re, one_re]; linarith
  rw [← mul_scale_image hb, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioc
    (mul_scale_hasDerivWithinAt b) (mul_scale_injOn hb)]
  have hcongr :
      ∫ u in Ioc (0 : ℝ) 1,
        |b| • (((b * u : ℝ) : ℂ) ^ (μ - 1) * (-Complex.log ((a * (b * u) : ℝ) : ℂ)) ^ k) =
      (a : ℂ) ^ (-μ) *
        ∫ u in Ioc (0 : ℝ) 1, (u : ℂ) ^ (μ - 1) * ((-Real.log u : ℝ) : ℂ) ^ ((k + 1) - 1) := by
    rw [← MeasureTheory.integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioc fun u hu ↦
      eq_one_subst_integrand_eq ha hb hab μ k hu
  rw [hcongr, Complex.integral_Ioc_cpow_mul_neg_log_cpow hμ hk1]
  ring

/-- Exact evaluation of the finite log-power Mellin integral in the boundary case `a * b = 1`,
in the unified `Complex.incompleteGamma` form, for `0 < μ.re` and `-1 < k.re`. -/
theorem integral_Ioc_cpow_mul_neg_log_cpow_of_mul_eq_one {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hab : a * b = 1) {μ k : ℂ} (hμ : 0 < μ.re) (hk : -1 < k.re) :
    ∫ t in Ioc (0 : ℝ) b, (t : ℂ) ^ (μ - 1) * (-Complex.log ((a * t : ℝ) : ℂ)) ^ k =
      (a : ℂ) ^ (-μ) * μ ^ (-(k + 1)) *
        Complex.incompleteGamma (k + 1) (-μ * (Real.log (a * b) : ℂ)) := by
  have hk1 : 0 < (k + 1).re := by rw [add_re, one_re]; linarith
  simp only [hab, Real.log_one, ofReal_zero, mul_zero]
  rw [Complex.incompleteGamma_zero_right_of_re_pos hk1]
  exact integral_Ioc_cpow_mul_neg_log_cpow_of_mul_eq_one_gamma ha hb hab hμ hk

private lemma gt_one_subst_image {a b : ℝ} (ha : 0 < a) (hab : 1 < a * b) :
    (fun s : ℝ ↦ a⁻¹ * Real.exp (Real.log (a * b) * s)) '' Ioo 0 1 = Ioo (1 / a) b := by
  have hy_pos : 0 < Real.log (a * b) := Real.log_pos hab
  ext t
  simp only [mem_image, mem_Ioo]
  constructor
  · rintro ⟨s, ⟨hs0, hs1⟩, rfl⟩
    have h1 : 1 < Real.exp (Real.log (a * b) * s) :=
      Real.one_lt_exp_iff.mpr (mul_pos hy_pos hs0)
    have h2 : Real.exp (Real.log (a * b) * s) < a * b := by
      conv_rhs => rw [← Real.exp_log (one_pos.trans hab)]
      exact Real.exp_lt_exp.mpr (by nlinarith)
    refine ⟨?_, ?_⟩
    · rw [one_div]; exact lt_mul_of_one_lt_right (inv_pos.mpr ha) h1
    · calc a⁻¹ * Real.exp (Real.log (a * b) * s) < a⁻¹ * (a * b) :=
          mul_lt_mul_of_pos_left h2 (inv_pos.mpr ha)
        _ = b := inv_mul_cancel_left₀ ha.ne' b
  · rintro ⟨ht_lo, ht_hi⟩
    have hat_gt : 1 < a * t := by
      rw [one_div] at ht_lo
      exact mul_comm a t ▸ (inv_lt_iff_one_lt_mul₀ ha).mp ht_lo
    refine ⟨Real.log (a * t) / Real.log (a * b), ⟨?_, ?_⟩, ?_⟩
    · exact div_pos (Real.log_pos hat_gt) hy_pos
    · rw [div_lt_one hy_pos]
      exact Real.log_lt_log (one_pos.trans hat_gt) (mul_lt_mul_of_pos_left ht_hi ha)
    · rw [mul_div_cancel₀ _ hy_pos.ne', Real.exp_log (one_pos.trans hat_gt),
        inv_mul_cancel_left₀ ha.ne']

private lemma gt_one_subst_hasDerivWithinAt {a b : ℝ} :
    ∀ s ∈ Ioo (0 : ℝ) 1,
      HasDerivWithinAt (fun s : ℝ ↦ a⁻¹ * Real.exp (Real.log (a * b) * s))
        (a⁻¹ * (Real.exp (Real.log (a * b) * s) * Real.log (a * b))) (Ioo 0 1) s :=
  fun s _ ↦ by
    have hd : HasDerivAt (fun x : ℝ ↦ Real.log (a * b) * x) (Real.log (a * b)) s := by
      simpa using (hasDerivAt_id s).const_mul (Real.log (a * b))
    exact (hd.exp.const_mul a⁻¹).hasDerivWithinAt

private lemma gt_one_subst_injOn {a b : ℝ} (ha : 0 < a) (hab : 1 < a * b) :
    InjOn (fun s : ℝ ↦ a⁻¹ * Real.exp (Real.log (a * b) * s)) (Ioo 0 1) := by
  have hy_ne : Real.log (a * b) ≠ 0 := (Real.log_pos hab).ne'
  intro s₁ _ s₂ _ h
  exact mul_left_cancel₀ hy_ne
    (Real.exp_injective (mul_left_cancel₀ (inv_pos.mpr ha).ne' h))

private lemma gt_one_subst_integrand_eq {a b : ℝ} (ha : 0 < a) (hab : 1 < a * b) (μ k : ℂ)
    {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    let y : ℝ := Real.log (a * b)
    let t : ℝ := a⁻¹ * Real.exp (y * s)
    |a⁻¹ * (Real.exp (y * s) * y)| •
        ((t : ℂ) ^ (μ - 1) * (-Complex.log ((a * t : ℝ) : ℂ)) ^ k) =
      ((a : ℂ) ^ (-μ) * (y : ℂ) ^ (k + 1) * Complex.exp (Real.pi * I * k)) *
        ((s : ℂ) ^ k * Complex.exp (μ * (y : ℂ) * (s : ℂ))) := by
  intro y t
  have hy_pos : 0 < y := Real.log_pos hab
  have hs0 : 0 < s := (mem_Ioo.mp hs).1
  have ht_pos : 0 < t := mul_pos (inv_pos.mpr ha) (Real.exp_pos _)
  have htC : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr ht_pos.ne'
  have hyC : (y : ℂ) ≠ 0 := ofReal_ne_zero.mpr hy_pos.ne'
  have hderiv_abs : |a⁻¹ * (Real.exp (y * s) * y)| = y * t := by
    have hpos : 0 < y * t := mul_pos hy_pos ht_pos
    rw [show a⁻¹ * (Real.exp (y * s) * y) = y * t by dsimp only [t]; ring, abs_of_pos hpos]
  have h_at : a * t = Real.exp (y * s) := by
    dsimp only [t]; rw [← mul_assoc, mul_inv_cancel₀ ha.ne', one_mul]
  have h_log_at : -Complex.log ((a * t : ℝ) : ℂ) = ((-(y * s) : ℝ) : ℂ) := by
    have hat_pos : 0 < a * t := mul_pos ha ht_pos
    rw [← ofReal_log hat_pos.le, h_at, Real.log_exp, ofReal_neg]
  have h_log_cpow : ((-(y * s) : ℝ) : ℂ) ^ k =
      (y : ℂ) ^ k * (s : ℂ) ^ k * Complex.exp (Real.pi * I * k) := by
    rw [ofReal_neg_cpow (mul_pos hy_pos hs0) k, ofReal_mul,
      Complex.mul_cpow_ofReal_nonneg hy_pos.le hs0.le]
  have ht_cpow : (t : ℂ) ^ (μ - 1) * (t : ℂ) =
      (a : ℂ) ^ (-μ) * Complex.exp (μ * (y : ℂ) * (s : ℂ)) := by
    have hpow1 : (t : ℂ) ^ (μ - 1) * (t : ℂ) = (t : ℂ) ^ μ := by
      conv_rhs =>
        rw [show μ = (μ - 1) + 1 by ring, Complex.cpow_add (μ - 1) 1 htC, Complex.cpow_one]
    have hpow2 : (t : ℂ) ^ μ = (a : ℂ) ^ (-μ) * Complex.exp (μ * (y : ℂ) * (s : ℂ)) := by
      dsimp only [t]
      rw [ofReal_mul, mul_cpow_ofReal_pos (ofReal_ne_zero.mpr (inv_pos.mpr ha).ne')
        (Real.exp_pos _), ofReal_inv_cpow ha, cpow_ofReal_exp_ofReal_mul]
      congr 2
      push_cast; ring
    rw [hpow1, hpow2]
  have hy_pow : (y : ℂ) * (y : ℂ) ^ k = (y : ℂ) ^ (k + 1) := by
    conv_rhs => rw [show k + 1 = 1 + k by ring, Complex.cpow_add 1 k hyC, Complex.cpow_one]
  rw [hderiv_abs, Complex.real_smul, ofReal_mul, h_log_at, h_log_cpow]
  calc ((y : ℂ) * (t : ℂ)) *
        ((t : ℂ) ^ (μ - 1) * ((y : ℂ) ^ k * (s : ℂ) ^ k * Complex.exp (Real.pi * I * k)))
      = ((y : ℂ) * (y : ℂ) ^ k) * ((t : ℂ) ^ (μ - 1) * (t : ℂ)) *
          Complex.exp (Real.pi * I * k) * (s : ℂ) ^ k := by ring
    _ = ((a : ℂ) ^ (-μ) * (y : ℂ) ^ (k + 1) * Complex.exp (Real.pi * I * k)) *
          ((s : ℂ) ^ k * Complex.exp (μ * (y : ℂ) * (s : ℂ))) := by
        rw [hy_pow, ht_cpow]; ring

private lemma integrableOn_cpow_mul_exp_Ioo (y : ℝ) (μ k : ℂ) (hk : -1 < k.re) :
    IntegrableOn (fun s : ℝ ↦ (s : ℂ) ^ k * Complex.exp (μ * (y : ℂ) * (s : ℂ)))
      (Ioo 0 1) := by
  have hmeas : AEStronglyMeasurable
      (fun s : ℝ ↦ (s : ℂ) ^ k * Complex.exp (μ * (y : ℂ) * (s : ℂ)))
      (volume.restrict (Ioo 0 1)) := by
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioo
    refine ContinuousOn.mul (continuousOn_of_forall_continuousAt fun s (hs : s ∈ Ioo (0 : ℝ) 1) ↦
      (continuousAt_cpow_const (ofReal_mem_slitPlane.mpr hs.1)).comp
        continuous_ofReal.continuousAt) ?_
    exact (continuous_exp.comp (continuous_const.mul continuous_ofReal)).continuousOn
  have hrpow : IntegrableOn (fun s : ℝ ↦ Real.exp (max (μ.re * y) 0) * s ^ k.re) (Ioo 0 1) := by
    rw [← integrableOn_Ioc_iff_integrableOn_Ioo]
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      (intervalIntegral.intervalIntegrable_rpow' hk)).const_mul _
  refine hrpow.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hs.1, Complex.norm_exp, mul_re, mul_re,
    ofReal_re, ofReal_im, mul_zero, sub_zero, ofReal_re, ofReal_im, mul_zero, sub_zero,
    mul_comm (Real.exp _)]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Real.rpow_nonneg hs.1.le _)
  calc μ.re * y * s ≤ max (μ.re * y) 0 * s := mul_le_mul_of_nonneg_right (le_max_left _ _) hs.1.le
    _ ≤ max (μ.re * y) 0 * 1 := mul_le_mul_of_nonneg_left hs.2.le (le_max_right _ _)
    _ = max (μ.re * y) 0 := mul_one _

private lemma integrableOn_cpow_mul_neg_log_cpow_Ioc_of_gt {a b : ℝ} (ha : 0 < a)
    (hab : 1 < a * b) {μ k : ℂ} (hμ : 0 < μ.re) (hk : -1 < k.re) :
    IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (μ - 1) * (-Complex.log ((a * t : ℝ) : ℂ)) ^ k)
      (Ioc 0 b) := by
  have ha_inv_pos : 0 < 1 / a := one_div_pos.mpr ha
  have ha_inv_lt_b : 1 / a < b := (div_lt_iff₀ ha).mpr (by linarith)
  have hleft : IntegrableOn
      (fun t : ℝ ↦ (t : ℂ) ^ (μ - 1) * (-Complex.log ((a * t : ℝ) : ℂ)) ^ k)
      (Ioc 0 (1 / a)) :=
    integrableOn_cpow_mul_neg_log_cpow_Ioc_of_eq ha ha_inv_pos (mul_one_div_cancel ha.ne') hμ hk
  have hright : IntegrableOn
      (fun t : ℝ ↦ (t : ℂ) ^ (μ - 1) * (-Complex.log ((a * t : ℝ) : ℂ)) ^ k)
      (Ioc (1 / a) b) := by
    rw [integrableOn_Ioc_iff_integrableOn_Ioo, ← gt_one_subst_image ha hab,
      integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo
        gt_one_subst_hasDerivWithinAt (gt_one_subst_injOn ha hab)]
    have hint : IntegrableOn (fun s : ℝ ↦
        ((a : ℂ) ^ (-μ) * (Real.log (a * b) : ℂ) ^ (k + 1) * Complex.exp (Real.pi * I * k)) *
          ((s : ℂ) ^ k * Complex.exp (μ * (Real.log (a * b) : ℂ) * (s : ℂ)))) (Ioo 0 1) :=
      (integrableOn_cpow_mul_exp_Ioo (Real.log (a * b)) μ k hk).const_mul _
    exact hint.congr_fun (fun s hs ↦ (gt_one_subst_integrand_eq ha hab μ k hs).symm)
      measurableSet_Ioo
  rw [← Set.Ioc_union_Ioc_eq_Ioc ha_inv_pos.le ha_inv_lt_b.le]
  exact hleft.union hright

/-- General integrability of `(t : ℂ) ^ (μ - 1) * (-Complex.log ((a * t : ℝ) : ℂ)) ^ k` on
`Ioc 0 b` for all `0 < a`, `0 < b`, `0 < μ.re`, and `-1 < k.re` (covering `a * b < 1`,
`a * b = 1`, and `a * b > 1`). -/
theorem integrableOn_cpow_mul_neg_log_cpow_Ioc_of_re_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {μ k : ℂ} (hμ : 0 < μ.re) (hk : -1 < k.re) :
    IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (μ - 1) * (-Complex.log ((a * t : ℝ) : ℂ)) ^ k)
      (Ioc 0 b) := by
  rcases lt_trichotomy (a * b) 1 with hab | hab | hab
  · exact integrableOn_cpow_mul_neg_log_cpow_Ioc_of_lt ha hb hab hμ k
  · exact integrableOn_cpow_mul_neg_log_cpow_Ioc_of_eq ha hb hab hμ hk
  · exact integrableOn_cpow_mul_neg_log_cpow_Ioc_of_gt ha hab hμ hk

/-- Real-parameter integrability of
`(t : ℂ) ^ ((μ : ℂ) - 1) * (-Complex.log ((a * t : ℝ) : ℂ)) ^ k` on `Ioc 0 b` for `0 < a`,
`0 < b`, `0 < μ`, and `-1 < k.re`. -/
theorem integrableOn_cpow_mul_neg_log_cpow_Ioc_of_pos {a b μ : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hμ : 0 < μ) {k : ℂ} (hk : -1 < k.re) :
    IntegrableOn
      (fun t : ℝ ↦ (t : ℂ) ^ ((μ : ℂ) - 1) * (-Complex.log ((a * t : ℝ) : ℂ)) ^ k)
      (Ioc 0 b) :=
  integrableOn_cpow_mul_neg_log_cpow_Ioc_of_re_pos ha hb (by simpa using hμ) hk

/-- Exact evaluation of the finite log-power Mellin integral on `Ioc 0 b` for all `0 < a`,
`0 < b`, real `0 < μ`, and `-1 < k.re` (including `a * b > 1`, where `a * t = 1` lies in the
interior of `(0, b)`):
$$\int_0^b t^{\mu - 1} (-\log(at))^k\, dt
  = a^{-\mu} \mu^{-(k+1)} \Gamma(k + 1, -\mu \log(ab)).$$ -/
theorem integral_Ioc_cpow_mul_neg_log_cpow_of_pos {a b μ : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hμ : 0 < μ) {k : ℂ} (hk : -1 < k.re) :
    ∫ t in Ioc (0 : ℝ) b, (t : ℂ) ^ ((μ : ℂ) - 1) * (-Complex.log ((a * t : ℝ) : ℂ)) ^ k =
      (a : ℂ) ^ (-(μ : ℂ)) * (μ : ℂ) ^ (-(k + 1)) *
        Complex.incompleteGamma (k + 1) (-(μ : ℂ) * (Real.log (a * b) : ℂ)) := by
  have hμ_re : 0 < (μ : ℂ).re := by simpa using hμ
  rcases lt_trichotomy (a * b) 1 with hab | hab | hab
  · exact integral_Ioc_cpow_mul_neg_log_cpow_of_mul_lt_one ha hb hab hμ_re k
  · exact integral_Ioc_cpow_mul_neg_log_cpow_of_mul_eq_one ha hb hab hμ_re hk
  · have ha_inv_pos : 0 < 1 / a := one_div_pos.mpr ha
    have ha_inv_lt_b : 1 / a < b := (div_lt_iff₀ ha).mpr (by linarith)
    have hleft_int : IntegrableOn
        (fun t : ℝ ↦ (t : ℂ) ^ ((μ : ℂ) - 1) * (-Complex.log ((a * t : ℝ) : ℂ)) ^ k)
        (Ioc 0 (1 / a)) :=
      integrableOn_cpow_mul_neg_log_cpow_Ioc_of_eq ha ha_inv_pos (mul_one_div_cancel ha.ne')
        hμ_re hk
    have hfull_int := integrableOn_cpow_mul_neg_log_cpow_Ioc_of_pos ha hb hμ hk
    have hright_int : IntegrableOn
        (fun t : ℝ ↦ (t : ℂ) ^ ((μ : ℂ) - 1) * (-Complex.log ((a * t : ℝ) : ℂ)) ^ k)
        (Ioc (1 / a) b) :=
      hfull_int.mono_set (Set.Ioc_subset_Ioc ha_inv_pos.le le_rfl)
    have hsplit :
        ∫ t in Ioc (0 : ℝ) b,
          (t : ℂ) ^ ((μ : ℂ) - 1) * (-Complex.log ((a * t : ℝ) : ℂ)) ^ k =
        (∫ t in Ioc (0 : ℝ) (1 / a),
          (t : ℂ) ^ ((μ : ℂ) - 1) * (-Complex.log ((a * t : ℝ) : ℂ)) ^ k) +
        (∫ t in Ioc (1 / a) b,
          (t : ℂ) ^ ((μ : ℂ) - 1) * (-Complex.log ((a * t : ℝ) : ℂ)) ^ k) := by
      rw [← Set.Ioc_union_Ioc_eq_Ioc ha_inv_pos.le ha_inv_lt_b.le]
      exact MeasureTheory.setIntegral_union
        (Set.disjoint_left.mpr fun t ht1 ht2 ↦ not_le_of_gt ht2.1 ht1.2)
        measurableSet_Ioc hleft_int hright_int
    have hleft_val := integral_Ioc_cpow_mul_neg_log_cpow_of_mul_eq_one_gamma ha ha_inv_pos
      (mul_one_div_cancel ha.ne') hμ_re hk
    let y : ℝ := Real.log (a * b)
    have hy_pos : 0 < y := Real.log_pos hab
    have hμy_pos : 0 < μ * y := mul_pos hμ hy_pos
    have hk1_re : 0 < (k + 1).re := by rw [add_re, one_re]; linarith
    have hk1_ne : ∀ n : ℕ, k + 1 ≠ -(n : ℂ) := fun n hn ↦ by
      have hre := congr_arg Complex.re hn
      rw [neg_re, natCast_re] at hre
      linarith [Nat.cast_nonneg (α := ℝ) n]
    have hright_val :
        ∫ t in Ioc (1 / a) b,
          (t : ℂ) ^ ((μ : ℂ) - 1) * (-Complex.log ((a * t : ℝ) : ℂ)) ^ k =
        ((a : ℂ) ^ (-(μ : ℂ)) * (y : ℂ) ^ (k + 1) * Complex.exp (Real.pi * I * k)) *
          (Complex.Gamma (k + 1) *
            Complex.tricomiIncompleteGamma (k + 1) ((-(μ * y) : ℝ) : ℂ)) := by
      rw [MeasureTheory.integral_Ioc_eq_integral_Ioo, ← gt_one_subst_image ha hab,
        integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
          gt_one_subst_hasDerivWithinAt (gt_one_subst_injOn ha hab)]
      have hcongr :
          ∫ s in Ioo (0 : ℝ) 1,
            |a⁻¹ * (Real.exp (y * s) * y)| •
              (((a⁻¹ * Real.exp (y * s) : ℝ) : ℂ) ^ ((μ : ℂ) - 1) *
                (-Complex.log ((a * (a⁻¹ * Real.exp (y * s)) : ℝ) : ℂ)) ^ k) =
          ((a : ℂ) ^ (-(μ : ℂ)) * (y : ℂ) ^ (k + 1) * Complex.exp (Real.pi * I * k)) *
            ∫ s in Ioo (0 : ℝ) 1, (s : ℂ) ^ k * Complex.exp ((μ : ℂ) * (y : ℂ) * (s : ℂ)) := by
        rw [← MeasureTheory.integral_const_mul]
        exact setIntegral_congr_fun measurableSet_Ioo fun s hs ↦
          gt_one_subst_integrand_eq ha hab (μ : ℂ) k hs
      have htric := Complex.tricomiIncompleteGamma_eq_integral hk1_re ((-(μ * y) : ℝ) : ℂ)
      have hΓ_ne : Complex.Gamma (k + 1) ≠ 0 := Complex.Gamma_ne_zero hk1_ne
      have hint_tric :
          ∫ s in Ioo (0 : ℝ) 1, (s : ℂ) ^ k * Complex.exp ((μ : ℂ) * (y : ℂ) * (s : ℂ)) =
            Complex.Gamma (k + 1) *
              Complex.tricomiIncompleteGamma (k + 1) ((-(μ * y) : ℝ) : ℂ) := by
        rw [htric, mul_inv_cancel_left₀ hΓ_ne,
          intervalIntegral.integral_of_le zero_le_one, MeasureTheory.integral_Ioc_eq_integral_Ioo]
        refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
        rw [add_sub_cancel_right]
        congr 2
        push_cast
        ring
      rw [hcongr, hint_tric]
    have hμyC_ne : ((-(μ * y) : ℝ) : ℂ) ≠ 0 := by
      simpa using ofReal_ne_zero.mpr (neg_ne_zero.mpr hμy_pos.ne')
    have harg_eq : -(μ : ℂ) * (Real.log (a * b) : ℂ) = ((-(μ * y) : ℝ) : ℂ) := by
      dsimp only [y]; push_cast; ring
    have hcpow_neg :
        ((-(μ * y) : ℝ) : ℂ) ^ (k + 1) =
          -((μ : ℂ) ^ (k + 1) * (y : ℂ) ^ (k + 1) * Complex.exp (Real.pi * I * k)) := by
      rw [ofReal_neg_cpow hμy_pos (k + 1), ofReal_mul,
        Complex.mul_cpow_ofReal_nonneg hμ.le hy_pos.le,
        show Real.pi * I * (k + 1) = Real.pi * I * k + Real.pi * I by ring, Complex.exp_add,
        Complex.exp_pi_mul_I]
      ring
    have hinc := Complex.incompleteGamma_of_ne_neg_nat hμyC_ne hk1_ne
    have hμ_ne : (μ : ℂ) ^ (k + 1) ≠ 0 :=
      cpow_ne_zero_of_ne_zero (ofReal_ne_zero.mpr hμ.ne') _
    rw [hsplit, hleft_val, hright_val, harg_eq, hinc, mul_sub, mul_one, hcpow_neg,
      Complex.cpow_neg (μ : ℂ) (k + 1)]
    field_simp [hμ_ne]
    ring

private lemma nat_pow_base_integrand_eq (μ : ℂ) {b : ℝ} (hb : 0 < b) (j : ℕ) {u : ℝ}
    (hu : u ∈ Ioc (0 : ℝ) 1) :
    |b| • (((b * u : ℝ) : ℂ) ^ (μ - 1) * (Real.log (b / (b * u)) : ℂ) ^ j) =
      (b : ℂ) ^ μ * ((u : ℂ) ^ (μ - 1) * ((-Real.log u : ℝ) : ℂ) ^ (((j : ℂ) + 1) - 1)) := by
  have hu0 : 0 < u := hu.1
  have hbC : (b : ℂ) ≠ 0 := ofReal_ne_zero.mpr hb.ne'
  have hpow1 : (b : ℂ) * (b : ℂ) ^ (μ - 1) = (b : ℂ) ^ μ := by
    nth_rw 1 [← Complex.cpow_one (b : ℂ)]
    rw [← Complex.cpow_add 1 (μ - 1) hbC, show (1 : ℂ) + (μ - 1) = μ by ring]
  have hlog : Real.log (b / (b * u)) = -Real.log u := by
    rw [div_mul_cancel_left₀ hb.ne', Real.log_inv]
  have hcpow_nat :
      ((-Real.log u : ℝ) : ℂ) ^ (((j : ℂ) + 1) - 1) = ((-Real.log u : ℝ) : ℂ) ^ j := by
    rw [add_sub_cancel_right, Complex.cpow_natCast]
  rw [abs_of_pos hb, Complex.real_smul, ofReal_mul, Complex.mul_cpow_ofReal_nonneg hb.le hu0.le,
    hlog, hcpow_nat]
  calc (b : ℂ) * ((b : ℂ) ^ (μ - 1) * (u : ℂ) ^ (μ - 1) * ((-Real.log u : ℝ) : ℂ) ^ j)
      = ((b : ℂ) * (b : ℂ) ^ (μ - 1)) * (u : ℂ) ^ (μ - 1) * ((-Real.log u : ℝ) : ℂ) ^ j := by
        ring
    _ = (b : ℂ) ^ μ * ((u : ℂ) ^ (μ - 1) * ((-Real.log u : ℝ) : ℂ) ^ j) := by
        rw [hpow1]; ring

private lemma nat_pow_base_integrable {μ : ℂ} (hμ : 0 < μ.re) {b : ℝ} (hb : 0 < b) (j : ℕ) :
    IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (μ - 1) * (Real.log (b / t) : ℂ) ^ j) (Ioc 0 b) := by
  have hj1 : 0 < ((j : ℂ) + 1).re := by
    rw [add_re, natCast_re, one_re]; linarith [Nat.cast_nonneg (α := ℝ) j]
  rw [← mul_scale_image hb, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioc
    (mul_scale_hasDerivWithinAt b) (mul_scale_injOn hb)]
  have hint : IntegrableOn (fun u : ℝ ↦
      (b : ℂ) ^ μ * ((u : ℂ) ^ (μ - 1) * ((-Real.log u : ℝ) : ℂ) ^ (((j : ℂ) + 1) - 1)))
      (Ioc 0 1) :=
    (Complex.integrableOn_cpow_mul_neg_log_cpow_Ioc hμ hj1).const_mul _
  exact hint.congr_fun (fun u hu ↦ (nat_pow_base_integrand_eq μ hb j hu).symm) measurableSet_Ioc

private lemma nat_pow_base_integral {μ : ℂ} (hμ : 0 < μ.re) {b : ℝ} (hb : 0 < b) (j : ℕ) :
    ∫ t in Ioc (0 : ℝ) b, (t : ℂ) ^ (μ - 1) * (Real.log (b / t) : ℂ) ^ j =
      (b : ℂ) ^ μ * (j.factorial : ℂ) * μ ^ (-((j : ℂ) + 1)) := by
  have hj1 : 0 < ((j : ℂ) + 1).re := by
    rw [add_re, natCast_re, one_re]; linarith [Nat.cast_nonneg (α := ℝ) j]
  rw [← mul_scale_image hb, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioc
    (mul_scale_hasDerivWithinAt b) (mul_scale_injOn hb)]
  have hcongr :
      ∫ u in Ioc (0 : ℝ) 1,
        |b| • (((b * u : ℝ) : ℂ) ^ (μ - 1) * (Real.log (b / (b * u)) : ℂ) ^ j) =
      (b : ℂ) ^ μ *
        ∫ u in Ioc (0 : ℝ) 1,
          (u : ℂ) ^ (μ - 1) * ((-Real.log u : ℝ) : ℂ) ^ (((j : ℂ) + 1) - 1) := by
    rw [← MeasureTheory.integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ nat_pow_base_integrand_eq μ hb j hu
  rw [hcongr, Complex.integral_Ioc_cpow_mul_neg_log_cpow hμ hj1, Complex.Gamma_nat_eq_factorial j]
  ring

/-- Integrability of `(t : ℂ) ^ (μ - 1) * (-Complex.log (a * (t : ℂ))) ^ k` on `Ioc 0 b` for
arbitrary nonzero complex `a : ℂ`, `0 < b`, `0 < μ.re`, and `k : ℕ`. -/
theorem integrableOn_cpow_mul_neg_log_pow_Ioc {a : ℂ} (ha : a ≠ 0) {b : ℝ} (hb : 0 < b)
    {μ : ℂ} (hμ : 0 < μ.re) (k : ℕ) :
    IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (μ - 1) * (-Complex.log (a * (t : ℂ))) ^ k)
      (Ioc 0 b) := by
  let w : ℂ := Complex.log (a * (b : ℂ))
  have hsum_int : IntegrableOn
      (fun t : ℝ ↦ ∑ j ∈ Finset.range (k + 1),
        ((k.choose j : ℂ) * (-w) ^ (k - j)) *
          ((t : ℂ) ^ (μ - 1) * (Real.log (b / t) : ℂ) ^ j))
      (Ioc 0 b) :=
    MeasureTheory.integrable_finsetSum _ fun j _ ↦ (nat_pow_base_integrable hμ hb j).const_mul _
  refine hsum_int.congr_fun (fun t ht ↦ ?_) measurableSet_Ioc
  rw [neg_log_ofReal_mul_split ha hb ht.1, add_comm (-w), add_pow, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  dsimp only [w]
  ring

/-- Exact evaluation of the finite natural-power log-power Mellin integral on `Ioc 0 b` for
arbitrary nonzero complex `a : ℂ`, `0 < b`, `0 < μ.re`, and `k : ℕ`:
$$\int_0^b t^{\mu - 1} (-\log(a t))^k\, dt
  = a^{-\mu} \mu^{-(k+1)} \Gamma(k + 1, -\mu \log(a b)).$$ -/
theorem integral_Ioc_cpow_mul_neg_log_pow {a : ℂ} (ha : a ≠ 0) {b : ℝ} (hb : 0 < b)
    {μ : ℂ} (hμ : 0 < μ.re) (k : ℕ) :
    ∫ t in Ioc (0 : ℝ) b, (t : ℂ) ^ (μ - 1) * (-Complex.log (a * (t : ℂ))) ^ k =
      a ^ (-μ) * μ ^ (-((k : ℂ) + 1)) *
        Complex.incompleteGamma ((k : ℂ) + 1) (-μ * Complex.log (a * (b : ℂ))) := by
  let w : ℂ := Complex.log (a * (b : ℂ))
  have hcongr :
      ∫ t in Ioc (0 : ℝ) b, (t : ℂ) ^ (μ - 1) * (-Complex.log (a * (t : ℂ))) ^ k =
      ∫ t in Ioc (0 : ℝ) b, ∑ j ∈ Finset.range (k + 1),
        ((k.choose j : ℂ) * (-w) ^ (k - j)) *
          ((t : ℂ) ^ (μ - 1) * (Real.log (b / t) : ℂ) ^ j) := by
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
    rw [neg_log_ofReal_mul_split ha hb ht.1, add_comm (-w), add_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [w]
    ring
  rw [hcongr, MeasureTheory.integral_finsetSum _ fun j _ ↦
    (nat_pow_base_integrable hμ hb j).const_mul _]
  have hμ0 : μ ≠ 0 := ne_zero_of_re_pos hμ
  have hterm : ∀ j ∈ Finset.range (k + 1),
      (∫ t in Ioc (0 : ℝ) b,
        ((k.choose j : ℂ) * (-w) ^ (k - j)) *
          ((t : ℂ) ^ (μ - 1) * (Real.log (b / t) : ℂ) ^ j)) =
      (b : ℂ) ^ μ * μ ^ (-((k : ℂ) + 1)) * (k.factorial : ℂ) *
        ((-μ * w) ^ (k - j) / ((k - j).factorial : ℂ)) := by
    intro j hj
    have hj_le : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [MeasureTheory.integral_const_mul, nat_pow_base_integral hμ hb j]
    have hchoose : (k.choose j : ℂ) * (j.factorial : ℂ) =
        (k.factorial : ℂ) / ((k - j).factorial : ℂ) := by
      have hnat : k.choose j * j.factorial * (k - j).factorial = k.factorial :=
        Nat.choose_mul_factorial_mul_factorial hj_le
      have hfac_ne : ((k - j).factorial : ℂ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k - j))
      rw [eq_div_iff hfac_ne]
      exact_mod_cast hnat
    have hcpow_split : μ ^ (-((j : ℂ) + 1)) = μ ^ (-((k : ℂ) + 1)) * μ ^ (k - j) := by
      have hexp : -((j : ℂ) + 1) = -((k : ℂ) + 1) + ((k - j : ℕ) : ℂ) := by
        rw [Nat.cast_sub hj_le]; ring
      rw [hexp, Complex.cpow_add _ _ hμ0, Complex.cpow_natCast]
    have hpow_mul : (-w) ^ (k - j) * μ ^ (k - j) = (-μ * w) ^ (k - j) := by
      rw [← mul_pow]; congr 1; ring
    calc ((k.choose j : ℂ) * (-w) ^ (k - j)) *
          ((b : ℂ) ^ μ * (j.factorial : ℂ) * μ ^ (-((j : ℂ) + 1)))
        = (b : ℂ) ^ μ * ((k.choose j : ℂ) * (j.factorial : ℂ)) *
            ((-w) ^ (k - j) * μ ^ (-((j : ℂ) + 1))) := by ring
      _ = (b : ℂ) ^ μ * ((k.factorial : ℂ) / ((k - j).factorial : ℂ)) *
            (μ ^ (-((k : ℂ) + 1)) * ((-w) ^ (k - j) * μ ^ (k - j))) := by
          rw [hchoose, hcpow_split]; ring
      _ = (b : ℂ) ^ μ * μ ^ (-((k : ℂ) + 1)) * (k.factorial : ℂ) *
            ((-μ * w) ^ (k - j) / ((k - j).factorial : ℂ)) := by
          rw [hpow_mul]; ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  have hreflect :
      ∑ j ∈ Finset.range (k + 1), (-μ * w) ^ (k - j) / ((k - j).factorial : ℂ) =
        ∑ m ∈ Finset.range (k + 1), (-μ * w) ^ m / (m.factorial : ℂ) := by
    simpa [Nat.add_sub_cancel] using
      Finset.sum_range_reflect (fun m ↦ (-μ * w) ^ m / (m.factorial : ℂ)) (k + 1)
  have hinc := Complex.incompleteGamma_nat_add_one k (-μ * w)
  have hsum_eq : (k.factorial : ℂ) *
      ∑ m ∈ Finset.range (k + 1), (-μ * w) ^ m / (m.factorial : ℂ) =
      Complex.exp (-μ * w) * Complex.incompleteGamma ((k : ℂ) + 1) (-μ * w) := by
    rw [hinc, show Complex.exp (-μ * w) * ((k.factorial : ℂ) * Complex.exp (-(-μ * w)) *
          ∑ m ∈ Finset.range (k + 1), (-μ * w) ^ m / (m.factorial : ℂ)) =
        (Complex.exp (-μ * w) * Complex.exp (-(-μ * w))) *
          ((k.factorial : ℂ) * ∑ m ∈ Finset.range (k + 1), (-μ * w) ^ m / (m.factorial : ℂ))
        by ring, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]
  have hpref : (b : ℂ) ^ μ * Complex.exp (-μ * w) = a ^ (-μ) := by
    have harg : (b : ℂ).arg = 0 := arg_ofReal_of_nonneg hb.le
    have hlog : w = Complex.log a + Complex.log (b : ℂ) :=
      Complex.log_mul ha (ofReal_ne_zero.mpr hb.ne')
        ⟨by rw [harg, add_zero]; exact neg_pi_lt_arg a,
          by rw [harg, add_zero]; exact arg_le_pi a⟩
    rw [hlog, cpow_def_of_ne_zero ha, cpow_def_of_ne_zero (ofReal_ne_zero.mpr hb.ne'),
      ← Complex.exp_add]
    congr 1
    ring
  rw [mul_assoc ((b : ℂ) ^ μ * μ ^ (-((k : ℂ) + 1))), hreflect, hsum_eq]
  calc (b : ℂ) ^ μ * μ ^ (-((k : ℂ) + 1)) *
        (Complex.exp (-μ * w) * Complex.incompleteGamma ((k : ℂ) + 1) (-μ * w))
      = ((b : ℂ) ^ μ * Complex.exp (-μ * w)) * μ ^ (-((k : ℂ) + 1)) *
          Complex.incompleteGamma ((k : ℂ) + 1) (-μ * w) := by ring
    _ = a ^ (-μ) * μ ^ (-((k : ℂ) + 1)) * Complex.incompleteGamma ((k : ℂ) + 1) (-μ * w) := by
        rw [hpref]

end SingleTermMellin

/-! ### Geometric-Weighted Log-Power Mellin Series Representations -/

section GeometricWeightedSeries

private lemma hasSum_integral_Ioc_geom_div_one_add_of_integrableOn {b : ℝ} (hb : 0 < b)
    {p m : ℂ} (hp : 0 ≤ p.re) {c : ℂ} (hc : ‖c‖ * b ^ p.re < 1) {g : ℝ → ℂ}
    (hg : IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (m - 1) * g t) (Ioc 0 b)) :
    HasSum
      (fun j : ℕ ↦
        (-c) ^ j * ∫ t in Ioc (0 : ℝ) b, (t : ℂ) ^ ((p * (j : ℂ) + m) - 1) * g t)
      (∫ t in Ioc (0 : ℝ) b, (t : ℂ) ^ (m - 1) * g t / (1 + c * (t : ℂ) ^ p)) := by
  let f : ℝ → ℂ := fun t ↦ (t : ℂ) ^ (m - 1) * g t
  let F : ℕ → ℝ → ℂ := fun j t ↦ (-c) ^ j * ((t : ℂ) ^ ((p * (j : ℂ) + m) - 1) * g t)
  let r : ℝ := ‖c‖ * b ^ p.re
  have hr_nonneg : 0 ≤ r := mul_nonneg (norm_nonneg c) (Real.rpow_nonneg hb.le _)
  let bound : ℕ → ℝ → ℝ := fun j t ↦ r ^ j * ‖f t‖
  have hF_eq : ∀ j : ℕ, ∀ t ∈ Ioc (0 : ℝ) b,
      F j t = ((-c) ^ j * ((t : ℂ) ^ p) ^ j) * f t := by
    intro j t ht
    have ht0 : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr ht.1.ne'
    have hpow : (t : ℂ) ^ ((p * (j : ℂ) + m) - 1) =
        ((t : ℂ) ^ p) ^ j * (t : ℂ) ^ (m - 1) := by
      rw [show (p * (j : ℂ) + m) - 1 = (j : ℂ) * p + (m - 1) by ring,
        Complex.cpow_add _ _ ht0, Complex.cpow_nat_mul]
    dsimp only [F, f]
    rw [hpow]
    ring
  have hF_meas : ∀ j : ℕ, AEStronglyMeasurable (F j) (volume.restrict (Ioc 0 b)) := by
    intro j
    have hcont : ContinuousOn (fun t : ℝ ↦ (-c) ^ j * ((t : ℂ) ^ p) ^ j) (Ioc 0 b) := by
      refine continuousOn_const.mul ((continuousOn_of_forall_continuousAt fun t ht ↦ ?_).pow j)
      exact (continuousAt_cpow_const (ofReal_mem_slitPlane.mpr ht.1)).comp
        continuous_ofReal.continuousAt
    have hprod : AEStronglyMeasurable
        (fun t : ℝ ↦ ((-c) ^ j * ((t : ℂ) ^ p) ^ j) * f t) (volume.restrict (Ioc 0 b)) :=
      (hcont.aestronglyMeasurable measurableSet_Ioc).mul hg.aestronglyMeasurable
    refine hprod.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact (hF_eq j t ht).symm
  have hbound : ∀ j : ℕ, ∀ᵐ t ∂(volume.restrict (Ioc 0 b)), ‖F j t‖ ≤ bound j t := by
    intro j
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [hF_eq j t ht, norm_mul, norm_mul, norm_pow, norm_neg, norm_pow,
      Complex.norm_cpow_eq_rpow_re_of_pos ht.1]
    dsimp only [bound, r]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg (f t))
    rw [← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg (norm_nonneg c) (Real.rpow_nonneg ht.1.le _))
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ht.1.le ht.2 hp) (norm_nonneg c)) j
  have hbound_sum : ∀ᵐ t ∂(volume.restrict (Ioc 0 b)), Summable (fun j ↦ bound j t) := by
    refine Eventually.of_forall fun t ↦ ?_
    exact (summable_geometric_of_lt_one hr_nonneg hc).mul_right ‖f t‖
  have hbound_int :
      Integrable (fun t : ℝ ↦ ∑' j : ℕ, bound j t) (volume.restrict (Ioc 0 b)) := by
    have htsum : (fun t : ℝ ↦ ∑' j : ℕ, bound j t) = fun t : ℝ ↦ (1 - r)⁻¹ * ‖f t‖ := by
      ext t
      dsimp only [bound]
      rw [tsum_mul_right, tsum_geometric_of_lt_one hr_nonneg hc]
    rw [htsum]
    exact hg.norm.const_mul (1 - r)⁻¹
  have hlim : ∀ᵐ t ∂(volume.restrict (Ioc 0 b)),
      HasSum (fun j ↦ F j t) (f t / (1 + c * (t : ℂ) ^ p)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have hnorm : ‖-c * (t : ℂ) ^ p‖ < 1 := by
      rw [norm_mul, norm_neg, Complex.norm_cpow_eq_rpow_re_of_pos ht.1]
      calc ‖c‖ * t ^ p.re ≤ ‖c‖ * b ^ p.re :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ht.1.le ht.2 hp) (norm_nonneg c)
        _ < 1 := hc
    have hgeom := (hasSum_geometric_of_norm_lt_one hnorm).mul_right (f t)
    have heq_lim : (1 - (-c * (t : ℂ) ^ p))⁻¹ * f t = f t / (1 + c * (t : ℂ) ^ p) := by
      rw [neg_mul, sub_neg_eq_add, div_eq_mul_inv, mul_comm]
    rw [heq_lim] at hgeom
    refine hgeom.congr_fun fun j ↦ ?_
    rw [hF_eq j t ht, mul_pow]
  have hmain := MeasureTheory.hasSum_integral_of_dominated_convergence bound hF_meas hbound
    hbound_sum hbound_int hlim
  refine hmain.congr_fun fun j ↦ ?_
  dsimp only [F]
  exact (MeasureTheory.integral_const_mul _ _).symm

private lemma summand_mul_coeff_eq {a c : ℂ} {μ k : ℂ} (j : ℕ) (z : ℂ) :
    (-c) ^ j * (a ^ (-μ) * μ ^ (-(k + 1)) * Complex.incompleteGamma (k + 1) z) =
      (-c) ^ j * Complex.incompleteGamma (1 + k) z / (a ^ μ * μ ^ (k + 1)) := by
  rw [Complex.cpow_neg a μ, Complex.cpow_neg μ (k + 1), add_comm 1 k]
  ring

private lemma add_mul_natCast_re_pos {p m : ℂ} (hp : 0 < p.re) (hm : 0 < m.re) (j : ℕ) :
    0 < (p * (j : ℂ) + m).re := by
  rw [add_re, mul_re, natCast_re, natCast_im, mul_zero, sub_zero]
  linarith [mul_nonneg hp.le (Nat.cast_nonneg (α := ℝ) j)]

private lemma hasSum_integral_Ioc_neg_log_div_one_add_of_eval {a : ℂ} {b : ℝ} (hb : 0 < b)
    {p m c k : ℂ} (hp : 0 ≤ p.re) (hc : ‖c‖ * b ^ p.re < 1) {g : ℝ → ℂ}
    (hg : IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (m - 1) * g t) (Ioc 0 b))
    (heval : ∀ j : ℕ,
      ∫ t in Ioc (0 : ℝ) b, (t : ℂ) ^ ((p * (j : ℂ) + m) - 1) * g t =
      a ^ (-(p * (j : ℂ) + m)) * (p * (j : ℂ) + m) ^ (-(k + 1)) *
        Complex.incompleteGamma (k + 1) (-((p * (j : ℂ) + m) * Complex.log (a * (b : ℂ))))) :
    HasSum
      (fun j : ℕ ↦
        (-c) ^ j * Complex.incompleteGamma (1 + k)
            (-((p * (j : ℂ) + m) * Complex.log (a * (b : ℂ)))) /
          (a ^ (p * (j : ℂ) + m) * (p * (j : ℂ) + m) ^ (k + 1)))
      (∫ t in Ioc (0 : ℝ) b, (t : ℂ) ^ (m - 1) * g t / (1 + c * (t : ℂ) ^ p)) := by
  refine (hasSum_integral_Ioc_geom_div_one_add_of_integrableOn hb hp hc hg).congr_fun
    fun j ↦ ?_
  rw [heval j, summand_mul_coeff_eq]

private lemma hasSum_integral_Ioc_cpow_mul_neg_log_cpow_div_one_add_of_single {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) {p m : ℂ} (hp : 0 ≤ p.re) {c : ℂ} (hc : ‖c‖ * b ^ p.re < 1)
    {k : ℂ}
    (hg : IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (m - 1) * (-Complex.log ((a * t : ℝ) : ℂ)) ^ k)
      (Ioc 0 b))
    (heval : ∀ j : ℕ,
      ∫ t in Ioc (0 : ℝ) b,
        (t : ℂ) ^ ((p * (j : ℂ) + m) - 1) * (-Complex.log ((a * t : ℝ) : ℂ)) ^ k =
      (a : ℂ) ^ (-(p * (j : ℂ) + m)) * (p * (j : ℂ) + m) ^ (-(k + 1)) *
        Complex.incompleteGamma (k + 1) (-(p * (j : ℂ) + m) * (Real.log (a * b) : ℂ))) :
    HasSum
      (fun j : ℕ ↦
        (-c) ^ j * Complex.incompleteGamma (1 + k)
            (-((p * (j : ℂ) + m) * Complex.log ((a : ℂ) * (b : ℂ)))) /
          ((a : ℂ) ^ (p * (j : ℂ) + m) * (p * (j : ℂ) + m) ^ (k + 1)))
      (∫ t in Ioc (0 : ℝ) b,
        (t : ℂ) ^ (m - 1) * (-Complex.log ((a : ℂ) * (t : ℂ))) ^ k /
          (1 + c * (t : ℂ) ^ p)) := by
  have hg' : IntegrableOn
      (fun t : ℝ ↦ (t : ℂ) ^ (m - 1) * (-Complex.log ((a : ℂ) * (t : ℂ))) ^ k) (Ioc 0 b) :=
    hg.congr_fun (fun t _ ↦ by dsimp only; rw [ofReal_mul]) measurableSet_Ioc
  refine hasSum_integral_Ioc_neg_log_div_one_add_of_eval hb hp hc hg' fun j ↦ ?_
  have hcongr :
      ∫ t in Ioc (0 : ℝ) b,
        (t : ℂ) ^ ((p * (j : ℂ) + m) - 1) * (-Complex.log ((a : ℂ) * (t : ℂ))) ^ k =
      ∫ t in Ioc (0 : ℝ) b,
        (t : ℂ) ^ ((p * (j : ℂ) + m) - 1) * (-Complex.log ((a * t : ℝ) : ℂ)) ^ k :=
    setIntegral_congr_fun measurableSet_Ioc fun t _ ↦ by rw [ofReal_mul]
  rw [hcongr, heval j, ← ofReal_mul, ofReal_log (mul_pos ha hb).le, ofReal_mul, neg_mul]

/-- Geometric-weighted series representation when `0 < a`, `0 < b`, `a * b < 1`, `0 < p.re`,
`0 < m.re`, and `‖c‖ * b ^ p.re < 1`, valid for arbitrary `k : ℂ`. -/
theorem hasSum_integral_Ioc_cpow_mul_neg_log_cpow_div_one_add_of_mul_lt_one {a b : ℝ} (ha : 0 < a)
    (hb : 0 < b) (hab : a * b < 1) {p m : ℂ} (hp : 0 < p.re) (hm : 0 < m.re) {c : ℂ}
    (hc : ‖c‖ * b ^ p.re < 1) (k : ℂ) :
    HasSum
      (fun j : ℕ ↦
        (-c) ^ j * Complex.incompleteGamma (1 + k)
            (-((p * (j : ℂ) + m) * Complex.log ((a : ℂ) * (b : ℂ)))) /
          ((a : ℂ) ^ (p * (j : ℂ) + m) * (p * (j : ℂ) + m) ^ (k + 1)))
      (∫ t in Ioc (0 : ℝ) b,
        (t : ℂ) ^ (m - 1) * (-Complex.log ((a : ℂ) * (t : ℂ))) ^ k /
          (1 + c * (t : ℂ) ^ p)) :=
  hasSum_integral_Ioc_cpow_mul_neg_log_cpow_div_one_add_of_single ha hb hp.le hc
    (integrableOn_cpow_mul_neg_log_cpow_Ioc_of_lt ha hb hab hm k) fun j ↦
      integral_Ioc_cpow_mul_neg_log_cpow_of_mul_lt_one ha hb hab
        (add_mul_natCast_re_pos hp hm j) k

/-- Series identity (`= ∑'`) for
`hasSum_integral_Ioc_cpow_mul_neg_log_cpow_div_one_add_of_mul_lt_one`. -/
theorem integral_Ioc_cpow_mul_neg_log_cpow_div_one_add_of_mul_lt_one {a b : ℝ} (ha : 0 < a)
    (hb : 0 < b) (hab : a * b < 1) {p m : ℂ} (hp : 0 < p.re) (hm : 0 < m.re) {c : ℂ}
    (hc : ‖c‖ * b ^ p.re < 1) (k : ℂ) :
    ∫ t in Ioc (0 : ℝ) b,
        (t : ℂ) ^ (m - 1) * (-Complex.log ((a : ℂ) * (t : ℂ))) ^ k /
          (1 + c * (t : ℂ) ^ p) =
      ∑' j : ℕ,
        (-c) ^ j * Complex.incompleteGamma (1 + k)
            (-((p * (j : ℂ) + m) * Complex.log ((a : ℂ) * (b : ℂ)))) /
          ((a : ℂ) ^ (p * (j : ℂ) + m) * (p * (j : ℂ) + m) ^ (k + 1)) :=
  (hasSum_integral_Ioc_cpow_mul_neg_log_cpow_div_one_add_of_mul_lt_one ha hb hab hp hm hc
    k).tsum_eq.symm

/-- Unit-interval (`b = 1`) specialization when `0 < a < 1` and `‖c‖ < 1`. -/
theorem hasSum_integral_Ioc_cpow_mul_neg_log_cpow_div_one_add_one_of_lt_one {a : ℝ} (ha : 0 < a)
    (ha1 : a < 1) {p m : ℂ} (hp : 0 < p.re) (hm : 0 < m.re) {c : ℂ} (hc : ‖c‖ < 1) (k : ℂ) :
    HasSum
      (fun j : ℕ ↦
        (-c) ^ j * Complex.incompleteGamma (1 + k)
            (-((p * (j : ℂ) + m) * Complex.log (a : ℂ))) /
          ((a : ℂ) ^ (p * (j : ℂ) + m) * (p * (j : ℂ) + m) ^ (k + 1)))
      (∫ t in Ioc (0 : ℝ) 1,
        (t : ℂ) ^ (m - 1) * (-Complex.log ((a : ℂ) * (t : ℂ))) ^ k /
          (1 + c * (t : ℂ) ^ p)) := by
  have h := hasSum_integral_Ioc_cpow_mul_neg_log_cpow_div_one_add_of_mul_lt_one ha zero_lt_one
    (by simpa using ha1) hp hm (by simpa [Real.one_rpow] using hc) k
  simpa only [ofReal_one, mul_one] using h

/-- Unit-interval (`b = 1`) `tsum` specialization when `0 < a < 1` and `‖c‖ < 1`. -/
theorem integral_Ioc_cpow_mul_neg_log_cpow_div_one_add_one_of_lt_one {a : ℝ} (ha : 0 < a)
    (ha1 : a < 1) {p m : ℂ} (hp : 0 < p.re) (hm : 0 < m.re) {c : ℂ} (hc : ‖c‖ < 1) (k : ℂ) :
    ∫ t in Ioc (0 : ℝ) 1,
        (t : ℂ) ^ (m - 1) * (-Complex.log ((a : ℂ) * (t : ℂ))) ^ k /
          (1 + c * (t : ℂ) ^ p) =
      ∑' j : ℕ,
        (-c) ^ j * Complex.incompleteGamma (1 + k)
            (-((p * (j : ℂ) + m) * Complex.log (a : ℂ))) /
          ((a : ℂ) ^ (p * (j : ℂ) + m) * (p * (j : ℂ) + m) ^ (k + 1)) :=
  (hasSum_integral_Ioc_cpow_mul_neg_log_cpow_div_one_add_one_of_lt_one ha ha1 hp hm hc
    k).tsum_eq.symm

/-- Geometric-weighted series representation in the boundary case `a * b = 1`, for `0 < a`,
`0 < b`, `0 < p.re`, `0 < m.re`, `‖c‖ * b ^ p.re < 1`, and `-1 < k.re`. -/
theorem hasSum_integral_Ioc_cpow_mul_neg_log_cpow_div_one_add_of_mul_eq_one {a b : ℝ} (ha : 0 < a)
    (hb : 0 < b) (hab : a * b = 1) {p m : ℂ} (hp : 0 < p.re) (hm : 0 < m.re) {c : ℂ}
    (hc : ‖c‖ * b ^ p.re < 1) {k : ℂ} (hk : -1 < k.re) :
    HasSum
      (fun j : ℕ ↦
        (-c) ^ j * Complex.incompleteGamma (1 + k)
            (-((p * (j : ℂ) + m) * Complex.log ((a : ℂ) * (b : ℂ)))) /
          ((a : ℂ) ^ (p * (j : ℂ) + m) * (p * (j : ℂ) + m) ^ (k + 1)))
      (∫ t in Ioc (0 : ℝ) b,
        (t : ℂ) ^ (m - 1) * (-Complex.log ((a : ℂ) * (t : ℂ))) ^ k /
          (1 + c * (t : ℂ) ^ p)) :=
  hasSum_integral_Ioc_cpow_mul_neg_log_cpow_div_one_add_of_single ha hb hp.le hc
    (integrableOn_cpow_mul_neg_log_cpow_Ioc_of_eq ha hb hab hm hk) fun j ↦
      integral_Ioc_cpow_mul_neg_log_cpow_of_mul_eq_one ha hb hab
        (add_mul_natCast_re_pos hp hm j) hk

/-- Series identity (`= ∑'`) for
`hasSum_integral_Ioc_cpow_mul_neg_log_cpow_div_one_add_of_mul_eq_one`. -/
theorem integral_Ioc_cpow_mul_neg_log_cpow_div_one_add_of_mul_eq_one {a b : ℝ} (ha : 0 < a)
    (hb : 0 < b) (hab : a * b = 1) {p m : ℂ} (hp : 0 < p.re) (hm : 0 < m.re) {c : ℂ}
    (hc : ‖c‖ * b ^ p.re < 1) {k : ℂ} (hk : -1 < k.re) :
    ∫ t in Ioc (0 : ℝ) b,
        (t : ℂ) ^ (m - 1) * (-Complex.log ((a : ℂ) * (t : ℂ))) ^ k /
          (1 + c * (t : ℂ) ^ p) =
      ∑' j : ℕ,
        (-c) ^ j * Complex.incompleteGamma (1 + k)
            (-((p * (j : ℂ) + m) * Complex.log ((a : ℂ) * (b : ℂ)))) /
          ((a : ℂ) ^ (p * (j : ℂ) + m) * (p * (j : ℂ) + m) ^ (k + 1)) :=
  (hasSum_integral_Ioc_cpow_mul_neg_log_cpow_div_one_add_of_mul_eq_one ha hb hab hp hm hc
    hk).tsum_eq.symm

/-- Unit-interval (`a = 1, b = 1`) specialization in `incompleteGamma` form, for `0 < p.re`,
`0 < m.re`, `‖c‖ < 1`, and `-1 < k.re`. -/
theorem hasSum_integral_Ioc_cpow_mul_neg_log_cpow_div_one_add_one {p m : ℂ} (hp : 0 < p.re)
    (hm : 0 < m.re) {c : ℂ} (hc : ‖c‖ < 1) {k : ℂ} (hk : -1 < k.re) :
    HasSum
      (fun j : ℕ ↦
        (-c) ^ j * Complex.incompleteGamma (1 + k) 0 / (p * (j : ℂ) + m) ^ (k + 1))
      (∫ t in Ioc (0 : ℝ) 1,
        (t : ℂ) ^ (m - 1) * (-Complex.log (t : ℂ)) ^ k / (1 + c * (t : ℂ) ^ p)) := by
  have h := hasSum_integral_Ioc_cpow_mul_neg_log_cpow_div_one_add_of_mul_eq_one zero_lt_one
    zero_lt_one (mul_one 1) hp hm (by simpa [Real.one_rpow] using hc) hk
  simpa using h

/-- Unit-interval (`a = 1, b = 1`) `tsum` specialization in `incompleteGamma` form. -/
theorem integral_Ioc_cpow_mul_neg_log_cpow_div_one_add_one {p m : ℂ} (hp : 0 < p.re)
    (hm : 0 < m.re) {c : ℂ} (hc : ‖c‖ < 1) {k : ℂ} (hk : -1 < k.re) :
    ∫ t in Ioc (0 : ℝ) 1,
        (t : ℂ) ^ (m - 1) * (-Complex.log (t : ℂ)) ^ k / (1 + c * (t : ℂ) ^ p) =
      ∑' j : ℕ,
        (-c) ^ j * Complex.incompleteGamma (1 + k) 0 / (p * (j : ℂ) + m) ^ (k + 1) :=
  (hasSum_integral_Ioc_cpow_mul_neg_log_cpow_div_one_add_one hp hm hc hk).tsum_eq.symm

/-- Unit-interval (`a = 1, b = 1`) specialization in `Complex.Gamma (1 + k)` form, for
`0 < p.re`, `0 < m.re`, `‖c‖ < 1`, and `-1 < k.re`. -/
theorem hasSum_integral_Ioc_cpow_mul_neg_log_cpow_div_one_add_one_gamma {p m : ℂ} (hp : 0 < p.re)
    (hm : 0 < m.re) {c : ℂ} (hc : ‖c‖ < 1) {k : ℂ} (hk : -1 < k.re) :
    HasSum
      (fun j : ℕ ↦ (-c) ^ j * Complex.Gamma (1 + k) / (p * (j : ℂ) + m) ^ (k + 1))
      (∫ t in Ioc (0 : ℝ) 1,
        (t : ℂ) ^ (m - 1) * (-Complex.log (t : ℂ)) ^ k / (1 + c * (t : ℂ) ^ p)) := by
  have hk1 : 0 < (1 + k).re := by rw [add_re, one_re]; linarith
  have h := hasSum_integral_Ioc_cpow_mul_neg_log_cpow_div_one_add_one hp hm hc hk
  simpa only [Complex.incompleteGamma_zero_right_of_re_pos hk1] using h

/-- Unit-interval (`a = 1, b = 1`) `tsum` specialization in `Complex.Gamma (1 + k)` form. -/
theorem integral_Ioc_cpow_mul_neg_log_cpow_div_one_add_one_gamma {p m : ℂ} (hp : 0 < p.re)
    (hm : 0 < m.re) {c : ℂ} (hc : ‖c‖ < 1) {k : ℂ} (hk : -1 < k.re) :
    ∫ t in Ioc (0 : ℝ) 1,
        (t : ℂ) ^ (m - 1) * (-Complex.log (t : ℂ)) ^ k / (1 + c * (t : ℂ) ^ p) =
      ∑' j : ℕ, (-c) ^ j * Complex.Gamma (1 + k) / (p * (j : ℂ) + m) ^ (k + 1) :=
  (hasSum_integral_Ioc_cpow_mul_neg_log_cpow_div_one_add_one_gamma hp hm hc hk).tsum_eq.symm

/-- Geometric-weighted series representation for all `0 < a`, `0 < b`, real positive `0 < p`,
`0 < m`, `‖c‖ * b ^ p < 1`, and `-1 < k.re` (including `a * b > 1`). -/
theorem hasSum_integral_Ioc_cpow_mul_neg_log_cpow_div_one_add_of_pos {a b p m : ℝ} (ha : 0 < a)
    (hb : 0 < b) (hp : 0 < p) (hm : 0 < m) {c : ℂ} (hc : ‖c‖ * b ^ p < 1) {k : ℂ}
    (hk : -1 < k.re) :
    HasSum
      (fun j : ℕ ↦
        (-c) ^ j * Complex.incompleteGamma (1 + k)
            (-(((p : ℂ) * (j : ℂ) + (m : ℂ)) * Complex.log ((a : ℂ) * (b : ℂ)))) /
          ((a : ℂ) ^ ((p : ℂ) * (j : ℂ) + (m : ℂ)) *
            ((p : ℂ) * (j : ℂ) + (m : ℂ)) ^ (k + 1)))
      (∫ t in Ioc (0 : ℝ) b,
        (t : ℂ) ^ ((m : ℂ) - 1) * (-Complex.log ((a : ℂ) * (t : ℂ))) ^ k /
          (1 + c * (t : ℂ) ^ (p : ℂ))) := by
  refine hasSum_integral_Ioc_cpow_mul_neg_log_cpow_div_one_add_of_single ha hb
    (by simpa using hp.le) (by simpa using hc)
    (integrableOn_cpow_mul_neg_log_cpow_Ioc_of_pos ha hb hm hk) fun j ↦ ?_
  have hμ_pos : 0 < p * (j : ℝ) + m := by
    linarith [mul_nonneg hp.le (Nat.cast_nonneg (α := ℝ) j)]
  have hμ_cast : ((p * (j : ℝ) + m : ℝ) : ℂ) = (p : ℂ) * (j : ℂ) + (m : ℂ) := by
    push_cast; rfl
  simpa only [hμ_cast] using integral_Ioc_cpow_mul_neg_log_cpow_of_pos ha hb hμ_pos hk

/-- Series identity (`= ∑'`) for
`hasSum_integral_Ioc_cpow_mul_neg_log_cpow_div_one_add_of_pos`. -/
theorem integral_Ioc_cpow_mul_neg_log_cpow_div_one_add_of_pos {a b p m : ℝ} (ha : 0 < a)
    (hb : 0 < b) (hp : 0 < p) (hm : 0 < m) {c : ℂ} (hc : ‖c‖ * b ^ p < 1) {k : ℂ}
    (hk : -1 < k.re) :
    ∫ t in Ioc (0 : ℝ) b,
        (t : ℂ) ^ ((m : ℂ) - 1) * (-Complex.log ((a : ℂ) * (t : ℂ))) ^ k /
          (1 + c * (t : ℂ) ^ (p : ℂ)) =
      ∑' j : ℕ,
        (-c) ^ j * Complex.incompleteGamma (1 + k)
            (-(((p : ℂ) * (j : ℂ) + (m : ℂ)) * Complex.log ((a : ℂ) * (b : ℂ)))) /
          ((a : ℂ) ^ ((p : ℂ) * (j : ℂ) + (m : ℂ)) *
            ((p : ℂ) * (j : ℂ) + (m : ℂ)) ^ (k + 1)) :=
  (hasSum_integral_Ioc_cpow_mul_neg_log_cpow_div_one_add_of_pos ha hb hp hm hc hk).tsum_eq.symm

/-- Unit-interval (`b = 1`) specialization of
`hasSum_integral_Ioc_cpow_mul_neg_log_cpow_div_one_add_of_pos` for `0 < a`, `0 < p`, `0 < m`,
`‖c‖ < 1`, and `-1 < k.re`. -/
theorem hasSum_integral_Ioc_cpow_mul_neg_log_cpow_div_one_add_one_of_pos {a p m : ℝ} (ha : 0 < a)
    (hp : 0 < p) (hm : 0 < m) {c : ℂ} (hc : ‖c‖ < 1) {k : ℂ} (hk : -1 < k.re) :
    HasSum
      (fun j : ℕ ↦
        (-c) ^ j * Complex.incompleteGamma (1 + k)
            (-(((p : ℂ) * (j : ℂ) + (m : ℂ)) * Complex.log (a : ℂ))) /
          ((a : ℂ) ^ ((p : ℂ) * (j : ℂ) + (m : ℂ)) *
            ((p : ℂ) * (j : ℂ) + (m : ℂ)) ^ (k + 1)))
      (∫ t in Ioc (0 : ℝ) 1,
        (t : ℂ) ^ ((m : ℂ) - 1) * (-Complex.log ((a : ℂ) * (t : ℂ))) ^ k /
          (1 + c * (t : ℂ) ^ (p : ℂ))) := by
  have h := hasSum_integral_Ioc_cpow_mul_neg_log_cpow_div_one_add_of_pos ha zero_lt_one hp hm
    (by simpa [Real.one_rpow] using hc) hk
  simpa only [ofReal_one, mul_one] using h

/-- Unit-interval (`b = 1`) `tsum` specialization of
`integral_Ioc_cpow_mul_neg_log_cpow_div_one_add_of_pos`. -/
theorem integral_Ioc_cpow_mul_neg_log_cpow_div_one_add_one_of_pos {a p m : ℝ} (ha : 0 < a)
    (hp : 0 < p) (hm : 0 < m) {c : ℂ} (hc : ‖c‖ < 1) {k : ℂ} (hk : -1 < k.re) :
    ∫ t in Ioc (0 : ℝ) 1,
        (t : ℂ) ^ ((m : ℂ) - 1) * (-Complex.log ((a : ℂ) * (t : ℂ))) ^ k /
          (1 + c * (t : ℂ) ^ (p : ℂ)) =
      ∑' j : ℕ,
        (-c) ^ j * Complex.incompleteGamma (1 + k)
            (-(((p : ℂ) * (j : ℂ) + (m : ℂ)) * Complex.log (a : ℂ))) /
          ((a : ℂ) ^ ((p : ℂ) * (j : ℂ) + (m : ℂ)) *
            ((p : ℂ) * (j : ℂ) + (m : ℂ)) ^ (k + 1)) :=
  (hasSum_integral_Ioc_cpow_mul_neg_log_cpow_div_one_add_one_of_pos ha hp hm hc hk).tsum_eq.symm

/-- Geometric-weighted series representation for natural-number powers `k : ℕ`, arbitrary nonzero
complex `a : ℂ`, `0 < b`, `0 < p.re`, `0 < m.re`, and `‖c‖ * b ^ p.re < 1`. -/
theorem hasSum_integral_Ioc_cpow_mul_neg_log_pow_div_one_add {a : ℂ} (ha : a ≠ 0) {b : ℝ}
    (hb : 0 < b) {p m : ℂ} (hp : 0 < p.re) (hm : 0 < m.re) {c : ℂ} (hc : ‖c‖ * b ^ p.re < 1)
    (k : ℕ) :
    HasSum
      (fun j : ℕ ↦
        (-c) ^ j * Complex.incompleteGamma (1 + (k : ℂ))
            (-((p * (j : ℂ) + m) * Complex.log (a * (b : ℂ)))) /
          (a ^ (p * (j : ℂ) + m) * (p * (j : ℂ) + m) ^ ((k : ℂ) + 1)))
      (∫ t in Ioc (0 : ℝ) b,
        (t : ℂ) ^ (m - 1) * (-Complex.log (a * (t : ℂ))) ^ k / (1 + c * (t : ℂ) ^ p)) :=
  hasSum_integral_Ioc_neg_log_div_one_add_of_eval hb hp.le hc
    (integrableOn_cpow_mul_neg_log_pow_Ioc ha hb hm k) fun j ↦ by
      rw [integral_Ioc_cpow_mul_neg_log_pow ha hb (add_mul_natCast_re_pos hp hm j) k, neg_mul]

/-- Series identity (`= ∑'`) for `hasSum_integral_Ioc_cpow_mul_neg_log_pow_div_one_add`. -/
theorem integral_Ioc_cpow_mul_neg_log_pow_div_one_add {a : ℂ} (ha : a ≠ 0) {b : ℝ} (hb : 0 < b)
    {p m : ℂ} (hp : 0 < p.re) (hm : 0 < m.re) {c : ℂ} (hc : ‖c‖ * b ^ p.re < 1) (k : ℕ) :
    ∫ t in Ioc (0 : ℝ) b,
        (t : ℂ) ^ (m - 1) * (-Complex.log (a * (t : ℂ))) ^ k / (1 + c * (t : ℂ) ^ p) =
      ∑' j : ℕ,
        (-c) ^ j * Complex.incompleteGamma (1 + (k : ℂ))
            (-((p * (j : ℂ) + m) * Complex.log (a * (b : ℂ)))) /
          (a ^ (p * (j : ℂ) + m) * (p * (j : ℂ) + m) ^ ((k : ℂ) + 1)) :=
  (hasSum_integral_Ioc_cpow_mul_neg_log_pow_div_one_add ha hb hp hm hc k).tsum_eq.symm

/-- Unit-interval (`b = 1`) specialization of
`hasSum_integral_Ioc_cpow_mul_neg_log_pow_div_one_add` for `a ≠ 0`, `0 < p.re`, `0 < m.re`,
`‖c‖ < 1`, and `k : ℕ`. -/
theorem hasSum_integral_Ioc_cpow_mul_neg_log_pow_div_one_add_one {a : ℂ} (ha : a ≠ 0) {p m : ℂ}
    (hp : 0 < p.re) (hm : 0 < m.re) {c : ℂ} (hc : ‖c‖ < 1) (k : ℕ) :
    HasSum
      (fun j : ℕ ↦
        (-c) ^ j * Complex.incompleteGamma (1 + (k : ℂ)) (-((p * (j : ℂ) + m) * Complex.log a)) /
          (a ^ (p * (j : ℂ) + m) * (p * (j : ℂ) + m) ^ ((k : ℂ) + 1)))
      (∫ t in Ioc (0 : ℝ) 1,
        (t : ℂ) ^ (m - 1) * (-Complex.log (a * (t : ℂ))) ^ k / (1 + c * (t : ℂ) ^ p)) := by
  have h := hasSum_integral_Ioc_cpow_mul_neg_log_pow_div_one_add ha zero_lt_one hp hm
    (by simpa [Real.one_rpow] using hc) k
  simpa only [ofReal_one, mul_one] using h

/-- Unit-interval (`b = 1`) `tsum` specialization of
`integral_Ioc_cpow_mul_neg_log_pow_div_one_add`. -/
theorem integral_Ioc_cpow_mul_neg_log_pow_div_one_add_one {a : ℂ} (ha : a ≠ 0) {p m : ℂ}
    (hp : 0 < p.re) (hm : 0 < m.re) {c : ℂ} (hc : ‖c‖ < 1) (k : ℕ) :
    ∫ t in Ioc (0 : ℝ) 1,
        (t : ℂ) ^ (m - 1) * (-Complex.log (a * (t : ℂ))) ^ k / (1 + c * (t : ℂ) ^ p) =
      ∑' j : ℕ,
        (-c) ^ j * Complex.incompleteGamma (1 + (k : ℂ)) (-((p * (j : ℂ) + m) * Complex.log a)) /
          (a ^ (p * (j : ℂ) + m) * (p * (j : ℂ) + m) ^ ((k : ℂ) + 1)) :=
  (hasSum_integral_Ioc_cpow_mul_neg_log_pow_div_one_add_one ha hp hm hc k).tsum_eq.symm

end GeometricWeightedSeries

/-! ### Concrete Positive, Divergence, and Non-Integrability Witnesses -/

section Witnesses

/-- Exact real and complex integral witness at `a = 1, b = 1, m = 1, p = 1, k = 0, c = 1 / 2`:
`∫ t in Ioc 0 1, (1 + (1 / 2 : ℂ) * (t : ℂ))⁻¹ = (2 * Real.log (3 / 2) : ℝ)`. -/
theorem integral_Ioc_inv_one_add_half_mul_eq :
    ∫ t in Ioc (0 : ℝ) 1, (1 + (1 / 2 : ℂ) * (t : ℂ))⁻¹ =
      ((2 * Real.log (3 / 2) : ℝ) : ℂ) := by
  have hreal : ∫ t in Ioc (0 : ℝ) 1, (1 + (1 / 2 : ℝ) * t)⁻¹ = 2 * Real.log (3 / 2) := by
    rw [← intervalIntegral.integral_of_le zero_le_one]
    have hcont : ContinuousOn (fun t : ℝ ↦ (1 + (1 / 2 : ℝ) * t)⁻¹) (uIcc 0 1) := by
      refine continuousOn_inv₀.comp (continuousOn_const.add
        (continuousOn_const.mul continuousOn_id)) fun t ht ↦ ?_
      rw [uIcc_of_le zero_le_one] at ht
      exact ne_of_gt (by linarith [ht.1])
    have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun x : ℝ ↦ 2 * Real.log (1 + x / 2)) (1 + (1 / 2 : ℝ) * t)⁻¹ t := by
      intro t ht
      rw [uIcc_of_le zero_le_one] at ht
      have hpos : 0 < 1 + t / 2 := by linarith [ht.1]
      have hlin : HasDerivAt (fun x : ℝ ↦ 1 + x / 2) (1 / 2) t := by
        simpa using (hasDerivAt_id t).div_const 2 |>.const_add 1
      refine ((hlin.log hpos.ne').const_mul 2).congr_deriv ?_
      field_simp [hpos.ne']
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
    norm_num [Real.log_one]
  have hint_real : IntegrableOn (fun t : ℝ ↦ (1 + (1 / 2 : ℝ) * t)⁻¹) (Ioc 0 1) := by
    refine (continuousOn_inv₀.comp (continuousOn_const.add
      (continuousOn_const.mul continuousOn_id)) fun t ht ↦ ?_).integrableOn_Icc.mono_set
      Set.Ioc_subset_Icc_self
    change 1 + (1 / 2 : ℝ) * t ≠ 0
    linarith [ht.1]
  have hcomm := Complex.ofRealCLM.integral_comp_comm hint_real
  simp only [Complex.ofRealCLM_apply] at hcomm
  rw [← hreal, ← hcomm]
  refine setIntegral_congr_fun measurableSet_Ioc fun t _ ↦ ?_
  push_cast; rfl

/-- Positive series witness at `a = 1, b = 1, m = 1, p = 1, k = 0, c = 1 / 2`:
`∑' j : ℕ, (-(1 / 2 : ℂ)) ^ j / ((j : ℂ) + 1) = 2 * Real.log (3 / 2)`. -/
theorem hasSum_neg_half_pow_div_add_one_witness :
    HasSum (fun j : ℕ ↦ (-(1 / 2 : ℂ)) ^ j / ((j : ℂ) + 1))
      ((2 * Real.log (3 / 2) : ℝ) : ℂ) := by
  have hnorm : ‖(1 / 2 : ℂ)‖ < 1 := by norm_num
  have h := hasSum_integral_Ioc_cpow_mul_neg_log_cpow_div_one_add_one_gamma
    (p := (1 : ℂ)) (m := (1 : ℂ)) (c := (1 / 2 : ℂ)) (k := (0 : ℂ))
    one_pos one_pos hnorm (by norm_num)
  have hint_eq :
      ∫ t in Ioc (0 : ℝ) 1,
          (t : ℂ) ^ ((1 : ℂ) - 1) * (-Complex.log (t : ℂ)) ^ (0 : ℂ) /
            (1 + (1 / 2 : ℂ) * (t : ℂ) ^ (1 : ℂ)) =
        ((2 * Real.log (3 / 2) : ℝ) : ℂ) := by
    rw [← integral_Ioc_inv_one_add_half_mul_eq]
    refine setIntegral_congr_fun measurableSet_Ioc fun t _ ↦ ?_
    rw [sub_self, Complex.cpow_zero, Complex.cpow_zero, Complex.cpow_one, mul_one, one_div]
  rw [hint_eq] at h
  refine h.congr_fun fun j ↦ ?_
  rw [add_zero, Complex.Gamma_one, mul_one, zero_add, Complex.cpow_one, one_mul]

/-- Divergence witness (`‖c‖ ≥ 1` with `|c.re| < 1`): at `c = 2 * Complex.I`, `|(2 * I).re| < 1`,
yet the geometric-weighted Mellin series diverges. -/
theorem not_summable_neg_two_I_pow_div_add_one :
    |(2 * Complex.I).re| < 1 ∧
      ¬ Summable (fun j : ℕ ↦ (-(2 * Complex.I)) ^ j / ((j : ℂ) + 1)) := by
  refine ⟨by simp, fun hs ↦ ?_⟩
  have htend : Tendsto (fun j : ℕ ↦ ‖(-(2 * Complex.I)) ^ j / ((j : ℂ) + 1)‖) atTop (𝓝 0) := by
    simpa only [norm_zero] using hs.tendsto_atTop_zero.norm
  have hle : ∀ j : ℕ, j + 1 ≤ 2 ^ j := by
    intro j
    induction j with
    | zero => norm_num
    | succ n ih => rw [pow_succ']; omega
  have hge_one : ∀ j : ℕ, 1 ≤ ‖(-(2 * Complex.I)) ^ j / ((j : ℂ) + 1)‖ := by
    intro j
    have hj_pos : (0 : ℝ) < (j : ℝ) + 1 := by positivity
    rw [norm_div, norm_pow, norm_neg, show ‖2 * Complex.I‖ = 2 by norm_num,
      show ((j : ℂ) + 1) = (((j : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_of_nonneg hj_pos.le, one_le_div hj_pos]
    exact_mod_cast hle j
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htend 1 zero_lt_one
  have hlt := hN N le_rfl
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hlt
  linarith [hge_one N]

/-- Failure of the Mellin series identity when `‖c‖ ≥ 1` despite `|c.re| < 1`:
`∫ t in Ioc 0 1, (1 + 2 * I * t)⁻¹ ≠ ∑' j : ℕ, (-(2 * I)) ^ j / (j + 1)`. -/
theorem integral_Ioc_inv_one_add_two_I_mul_ne_tsum :
    ∫ t in Ioc (0 : ℝ) 1, (1 + 2 * Complex.I * (t : ℂ))⁻¹ ≠
      ∑' j : ℕ, (-(2 * Complex.I)) ^ j / ((j : ℂ) + 1) := by
  rw [tsum_eq_zero_of_not_summable not_summable_neg_two_I_pow_div_add_one.2]
  let g : ℝ → ℂ := fun t ↦ (1 + 2 * Complex.I * (t : ℂ))⁻¹
  have hg_cont : Continuous g :=
    continuous_iff_continuousAt.mpr fun t ↦
      (Continuous.continuousAt (by fun_prop)).inv₀ fun h ↦ by
        have hre := congr_arg Complex.re h; simp at hre
  have hg_int : IntegrableOn g (Ioc 0 1) :=
    hg_cont.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hre_comm := Complex.reCLM.integral_comp_comm hg_int
  change (∫ t in Ioc (0 : ℝ) 1, (g t).re) = (∫ t in Ioc (0 : ℝ) 1, g t).re at hre_comm
  have hre_ge : (1 / 5 : ℝ) ≤ (∫ t in Ioc (0 : ℝ) 1, g t).re := by
    rw [← hre_comm]
    have hconst_int : IntegrableOn (fun _ : ℝ ↦ (1 / 5 : ℝ)) (Ioc 0 1) :=
      continuousOn_const.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    have hconst_val : ∫ _ in Ioc (0 : ℝ) 1, (1 / 5 : ℝ) = 1 / 5 := by simp
    rw [← hconst_val]
    refine MeasureTheory.setIntegral_mono_on hconst_int hg_int.re measurableSet_Ioc fun t ht ↦ ?_
    dsimp only [g]
    have hden_pos : (0 : ℝ) < 1 + 4 * t ^ 2 := by positivity
    have hre_eq : ((1 + 2 * Complex.I * (t : ℂ))⁻¹).re = (1 + 4 * t ^ 2)⁻¹ := by
      rw [Complex.inv_re, Complex.normSq_apply,
        show (1 + 2 * Complex.I * (t : ℂ)).re = 1 by simp,
        show (1 + 2 * Complex.I * (t : ℂ)).im = 2 * t by simp]
      ring
    rw [hre_eq, one_div, inv_le_inv₀ (by norm_num) hden_pos]
    nlinarith [ht.1, ht.2]
  intro h0
  rw [h0, zero_re] at hre_ge
  linarith

/-- Non-integrability boundary witness at `a = 1, k = -1, m = 1`: the exponent condition
`-1 < k.re` is sharp at the boundary `a * b = 1`. -/
theorem not_integrableOn_neg_log_cpow_neg_one_Ioc :
    ¬ IntegrableOn (fun t : ℝ ↦ (-Complex.log (t : ℂ)) ^ (-1 : ℂ)) (Ioc 0 1) := by
  intro hint
  have hsub : IntegrableOn (fun t : ℝ ↦ 2 * ‖(-Complex.log (t : ℂ)) ^ (-1 : ℂ)‖)
      (Ioo (1 / 2) 1) :=
    (hint.mono_set (Set.Ioo_subset_Ioc_self.trans
      (Set.Ioc_subset_Ioc (by norm_num) le_rfl))).norm.const_mul 2
  have hmeas :
      AEStronglyMeasurable (fun t : ℝ ↦ (1 - t)⁻¹) (volume.restrict (Ioo (1 / 2) 1)) := by
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioo
    refine continuousOn_inv₀.comp (continuousOn_const.sub continuousOn_id) fun t ht ↦ ?_
    exact ne_of_gt (by linarith [ht.2])
  have hinv_int : IntegrableOn (fun t : ℝ ↦ (1 - t)⁻¹) (Ioo (1 / 2) 1) := by
    refine hsub.mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have ht0 : 0 < t := by linarith [ht.1]
    have ht1 : 0 < 1 - t := sub_pos.mpr ht.2
    have hlog_pos : 0 < -Real.log t := neg_pos.mpr (Real.log_neg ht0 ht.2)
    have hlog_le : -Real.log t ≤ 2 * (1 - t) := by
      have h1 : Real.log t⁻¹ ≤ t⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.mpr ht0)
      have h2 : t⁻¹ - 1 = (1 - t) / t := by field_simp [ht0.ne']
      rw [Real.log_inv, h2] at h1
      exact h1.trans ((div_le_div_of_nonneg_left ht1.le (by norm_num) ht.1.le).trans_eq (by ring))
    have heq : (-Complex.log (t : ℂ)) ^ (-1 : ℂ) = ((-Real.log t : ℝ) : ℂ)⁻¹ := by
      rw [← ofReal_log ht0.le, ofReal_neg, Complex.cpow_neg_one]
    rw [Real.norm_of_nonneg (inv_nonneg.mpr ht1.le), heq, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg hlog_pos.le]
    exact ((inv_le_inv₀ ht1 (half_pos hlog_pos)).mpr (by linarith)).trans_eq (by ring)
  rw [← integrableOn_Ioc_iff_integrableOn_Ioo,
    ← intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1)] at hinv_int
  have h0 : IntervalIntegrable (fun u : ℝ ↦ u⁻¹) volume 0 (1 / 2) := by
    have h0' := (hinv_int.comp_sub_left 1).symm
    rw [show (1 - 1 : ℝ) = 0 by norm_num, show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num] at h0'
    simpa only [sub_sub_cancel] using h0'
  rw [intervalIntegrable_inv_iff, uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at h0
  rcases h0 with h | h
  · norm_num at h
  · exact h ⟨le_rfl, by norm_num⟩

end Witnesses

end Complex
