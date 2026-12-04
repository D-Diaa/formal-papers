module

public import Mathlib.Analysis.Fourier.Inversion
public import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
public import Mathlib.NumberTheory.LSeries.RiemannZeta

import Mathlib.Analysis.PSeriesComplex
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Goldston–Yıldırım Smooth Cutoff, Fourier–Laplace Representation, and Zeta Asymptotics

This module establishes the analytic ingredients for the Goldston–Yıldırım / Tao–Ziegler
pseudorandom prime majorant:

1. The compactly supported piecewise-polynomial cutoff `gyCutoff m t = max (1 - t) 0 ^ m` and its
   explicit Fourier–Laplace weight
   `gyWeight m ξ = (m ! : ℂ) * cexp (1 + 2π i ξ) / (1 + 2π i ξ) ^ (m + 1)`.
2. Exact Fourier–Laplace inversion `gyCutoff_eq_integral`, rapid decay and tail integral bounds
   for `gyWeight`, and the exact Goldston–Yıldırım normalization integral
   `gyDoubleIntegral_eq : ... = m ^ 2 / (2 * m - 1)`.
3. Uniform local asymptotics for `riemannZeta (1 + z)` and the ratio
   `riemannZeta (1 + z₁ + z₂) / (riemannZeta (1 + z₁) * riemannZeta (1 + z₂))` near `z = 0`,
   together with an explicit upper bound on `‖riemannZeta (1 + s)‖` for `s.re > 0`.
-/

@[expose] public section

namespace Dynamics

open Filter MeasureTheory Set Real Complex
open scoped BigOperators Topology FourierTransform InnerProductSpace

/-! ### Section 1: Cutoff Function and Fourier–Laplace Weight -/

/-- Piecewise-polynomial Goldston–Yıldırım cutoff `χ_m(t) = max (1 - t) 0 ^ m`. -/
noncomputable def gyCutoff (m : ℕ) (t : ℝ) : ℝ :=
  (max (1 - t) 0) ^ m

lemma gyCutoff_def (m : ℕ) (t : ℝ) : gyCutoff m t = (max (1 - t) 0) ^ m := rfl

lemma gyCutoff_zero (m : ℕ) : gyCutoff m 0 = 1 := by
  simp [gyCutoff]

lemma gyCutoff_eq_zero_of_ge_one {m : ℕ} (hm : 1 ≤ m) {t : ℝ} (ht : 1 ≤ t) :
    gyCutoff m t = 0 := by
  unfold gyCutoff
  have hmax : max (1 - t) 0 = 0 := max_eq_right (by linarith)
  rw [hmax, zero_pow (by omega)]

lemma gyCutoff_nonneg (m : ℕ) (t : ℝ) : 0 ≤ gyCutoff m t :=
  pow_nonneg (le_max_right _ _) m

lemma gyCutoff_le_one (m : ℕ) {t : ℝ} (ht : 0 ≤ t) : gyCutoff m t ≤ 1 := by
  unfold gyCutoff
  exact pow_le_one₀ (le_max_right _ _) (max_le (by linarith) zero_le_one)

/-- Complex frequency shift `s(ξ) = 1 + 2π i ξ`. -/
noncomputable def gyFreq (ξ : ℝ) : ℂ :=
  (1 : ℂ) + (2 * Real.pi * ξ : ℝ) * Complex.I

lemma gyFreq_def (ξ : ℝ) : gyFreq ξ = (1 : ℂ) + (2 * Real.pi * ξ : ℝ) * Complex.I := rfl

@[simp]
lemma gyFreq_zero : gyFreq 0 = 1 := by
  simp [gyFreq]

@[fun_prop]
lemma continuous_gyFreq : Continuous gyFreq := by
  unfold gyFreq; fun_prop

lemma gyFreq_re (ξ : ℝ) : (gyFreq ξ).re = 1 := by
  simp [gyFreq]

lemma gyFreq_im (ξ : ℝ) : (gyFreq ξ).im = 2 * Real.pi * ξ := by
  simp [gyFreq]

lemma gyFreq_ne_zero (ξ : ℝ) : gyFreq ξ ≠ 0 := by
  intro h
  have hre := congrArg Complex.re h
  simp [gyFreq] at hre

lemma norm_gyFreq_sq (ξ : ℝ) : ‖gyFreq ξ‖ ^ 2 = 1 + (2 * Real.pi * ξ) ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply, gyFreq_re, gyFreq_im]
  ring

lemma one_le_norm_gyFreq (ξ : ℝ) : 1 ≤ ‖gyFreq ξ‖ := by
  have h1 : (1 : ℝ) ≤ ‖gyFreq ξ‖ ^ 2 := by
    rw [norm_gyFreq_sq]
    nlinarith [sq_nonneg (2 * Real.pi * ξ)]
  nlinarith [norm_nonneg (gyFreq ξ)]

lemma two_pi_mul_abs_le_norm_gyFreq (ξ : ℝ) : 2 * Real.pi * |ξ| ≤ ‖gyFreq ξ‖ := by
  have hsq : (2 * Real.pi * |ξ|) ^ 2 ≤ ‖gyFreq ξ‖ ^ 2 := by
    rw [norm_gyFreq_sq]
    have : (2 * Real.pi * |ξ|) ^ 2 = (2 * Real.pi * ξ) ^ 2 := by
      simp only [mul_pow, sq_abs]
    linarith
  have hnonneg : 0 ≤ 2 * Real.pi * |ξ| := by positivity
  nlinarith [norm_nonneg (gyFreq ξ)]

/-- Explicit Fourier–Laplace weight `φ_m(ξ) = m! * exp(1 + 2π i ξ) / (1 + 2π i ξ) ^ (m + 1)`. -/
noncomputable def gyWeight (m : ℕ) (ξ : ℝ) : ℂ :=
  (Nat.factorial m : ℂ) * Complex.exp (gyFreq ξ) / (gyFreq ξ) ^ (m + 1)

lemma gyWeight_def (m : ℕ) (ξ : ℝ) :
    gyWeight m ξ = (Nat.factorial m : ℂ) * Complex.exp (gyFreq ξ) / (gyFreq ξ) ^ (m + 1) := rfl

lemma gyWeight_mul_gyFreq {m : ℕ} (hm : 1 ≤ m) (ξ : ℝ) :
    gyFreq ξ * gyWeight m ξ = (m : ℂ) * gyWeight (m - 1) ξ := by
  cases m with
  | zero => omega
  | succ n =>
    simp only [gyWeight, Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul, pow_succ]
    have hne : gyFreq ξ ≠ 0 := gyFreq_ne_zero ξ
    field_simp [hne]

lemma norm_gyWeight (m : ℕ) (ξ : ℝ) :
    ‖gyWeight m ξ‖ = (Nat.factorial m : ℝ) * Real.exp 1 / ‖gyFreq ξ‖ ^ (m + 1) := by
  rw [gyWeight, norm_div, norm_mul, Complex.norm_natCast, Complex.norm_exp, gyFreq_re, norm_pow]

/-- Normalization constant `c_m = m ^ 2 / (2 * m - 1)` for `gyCutoff m`. -/
noncomputable def gyNormConst (m : ℕ) : ℝ :=
  (m : ℝ) ^ 2 / (2 * (m : ℝ) - 1)

lemma gyNormConst_def (m : ℕ) : gyNormConst m = (m : ℝ) ^ 2 / (2 * (m : ℝ) - 1) := rfl

lemma gyNormConst_pos {m : ℕ} (hm : 1 ≤ m) : 0 < gyNormConst m := by
  unfold gyNormConst
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm
  have hden : (0 : ℝ) < 2 * (m : ℝ) - 1 := by linarith
  positivity

/-! ### Section 2: Laplace Integral of `u^m * exp(-u)` and Fourier Inversion -/

/-- Auxiliary test function `f_m(u) = u^m * exp(-u)` for `u ≥ 0` and `0` for `u < 0`. -/
noncomputable def gyTestFn (m : ℕ) (u : ℝ) : ℂ :=
  if 0 ≤ u then (u : ℂ) ^ m * Complex.exp (-(u : ℂ)) else 0

lemma continuous_gyTestFn {m : ℕ} (hm : 1 ≤ m) : Continuous (gyTestFn m) := by
  unfold gyTestFn
  refine Continuous.if_le (by fun_prop) continuous_const continuous_const continuous_id ?_
  intro u hu
  have hu0 : u = 0 := hu.symm
  subst hu0
  simp [zero_pow (by omega : m ≠ 0)]

/-- Exact Laplace integral `∫ u in Ioi 0, u^m * exp(-s * u) = m! / s^(m+1)` for `0 < s.re`. -/
theorem integral_Ioi_pow_mul_exp_neg (m : ℕ) {s : ℂ} (hs : 0 < s.re) :
    ∫ u in Ioi (0 : ℝ), (u : ℂ) ^ m * Complex.exp (-s * (u : ℂ)) =
      (Nat.factorial m : ℂ) / s ^ (m + 1) := by
  have hs_ne : s ≠ 0 := by
    intro h; rw [h] at hs; simp at hs
  induction m with
  | zero =>
    simp only [pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one, zero_add, pow_one]
    have hderiv : ∀ u ∈ Ici (0 : ℝ),
        HasDerivAt (fun x : ℝ ↦ -Complex.exp (-s * (x : ℂ)) / s)
          (Complex.exp (-s * (u : ℂ))) u := by
      intro u _
      have h1 : HasDerivAt (fun x : ℝ ↦ -s * (x : ℂ)) (-s) u := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := u)).const_mul (-s)
      have h2 : HasDerivAt (fun x : ℝ ↦ Complex.exp (-s * (x : ℂ)))
          (Complex.exp (-s * (u : ℂ)) * (-s)) u := h1.cexp
      have h3 : HasDerivAt (fun x : ℝ ↦ -Complex.exp (-s * (x : ℂ)) / s)
          (-(Complex.exp (-s * (u : ℂ)) * (-s)) / s) u := (h2.neg).div_const s
      convert h3 using 1
      field_simp [hs_ne]
    have htend : Tendsto (fun x : ℝ ↦ -Complex.exp (-s * (x : ℂ)) / s) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hnorm : ∀ x : ℝ, ‖-Complex.exp (-s * (x : ℂ)) / s‖ =
          Real.exp (-s.re * x) / ‖s‖ := by
        intro x
        rw [norm_div, norm_neg, Complex.norm_exp]
        simp [Complex.mul_re]
      simp_rw [hnorm]
      have hexp : Tendsto (fun x : ℝ ↦ Real.exp (-s.re * x)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp
          (Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hs) tendsto_id)
      simpa using hexp.div_const ‖s‖
    have hint : IntegrableOn (fun x : ℝ ↦ Complex.exp (-s * (x : ℂ))) (Ioi 0) := by
      refine (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hs) 0).mono'
        (by fun_prop) ?_
      filter_upwards with x
      rw [Complex.norm_exp]
      simp [Complex.mul_re]
    have hval := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htend
    simpa [div_eq_mul_inv] using hval
  | succ k ih =>
    have hpow_int : ∀ n : ℕ,
        IntegrableOn (fun x : ℝ ↦ (x : ℂ) ^ n * Complex.exp (-s * (x : ℂ))) (Ioi 0) := by
      intro n
      have hc : 0 < s.re / 2 := half_pos hs
      have hlim : Tendsto (fun x : ℝ ↦ x ^ n * Real.exp (-(s.re / 2) * x)) atTop (𝓝 0) := by
        have h1 := tendsto_pow_mul_exp_neg_atTop_nhds_zero n
        have h2 : Tendsto (fun x : ℝ ↦ (s.re / 2) * x) atTop atTop :=
          Tendsto.const_mul_atTop hc tendsto_id
        have h3 := (h1.comp h2).div_const ((s.re / 2) ^ n)
        have h3' : Tendsto (fun x : ℝ ↦ ((s.re / 2 * x) ^ n * Real.exp (-(s.re / 2 * x))) /
            (s.re / 2) ^ n) atTop (𝓝 0) := by simpa using h3
        refine h3'.congr fun x ↦ ?_
        have hne : (s.re / 2) ^ n ≠ 0 := pow_ne_zero n hc.ne'
        rw [mul_pow, show -(s.re / 2 * x) = -(s.re / 2) * x by ring]
        field_simp [hne]
      obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp hlim 1 zero_lt_one
      have hcont : ContinuousOn (fun x : ℝ ↦ x ^ n * Real.exp (-(s.re / 2) * x))
          (Icc 0 (max M 0)) := by fun_prop
      obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
      refine ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hc) 0).const_mul (max (max B 1) 0)).mono'
        (by fun_prop) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have hx0 : 0 < x := hx
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx0,
        Complex.norm_exp]
      have hre : (-s * (x : ℂ)).re = -s.re * x := by simp [Complex.mul_re]
      have hsplit : Real.exp (-s.re * x) =
          Real.exp (-(s.re / 2) * x) * Real.exp (-(s.re / 2) * x) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hre, hsplit, ← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
      have hnn : 0 ≤ x ^ n * Real.exp (-(s.re / 2) * x) := by positivity
      by_cases hxM : x ≤ max M 0
      · have hb := hB x ⟨hx0.le, hxM⟩
        rw [Real.norm_eq_abs, abs_of_nonneg hnn] at hb
        exact hb.trans ((le_max_left B 1).trans (le_max_left _ 0))
      · have hge : M ≤ x := le_trans (le_max_left M 0) (le_of_not_ge hxM)
        have hb := hM x hge
        rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at hb
        exact hb.le.trans ((le_max_right B 1).trans (le_max_left _ 0))
    have hint_k := hpow_int k
    have hint_succ := hpow_int (k + 1)
    let F : ℝ → ℂ := fun x ↦ -((x : ℂ) ^ (k + 1) * Complex.exp (-s * (x : ℂ))) / s
    have hderiv : ∀ u ∈ Ici (0 : ℝ),
        HasDerivAt F
          ((u : ℂ) ^ (k + 1) * Complex.exp (-s * (u : ℂ)) -
            ((k + 1 : ℂ) / s) * ((u : ℂ) ^ k * Complex.exp (-s * (u : ℂ)))) u := by
      intro u _
      have hu : HasDerivAt (fun x : ℝ ↦ (x : ℂ)) 1 u := Complex.ofRealCLM.hasDerivAt
      have hpow : HasDerivAt (fun x : ℝ ↦ (x : ℂ) ^ (k + 1))
          (((k + 1 : ℕ) : ℂ) * (u : ℂ) ^ k * 1) u := hu.pow (k + 1)
      have hexp : HasDerivAt (fun x : ℝ ↦ Complex.exp (-s * (x : ℂ)))
          (Complex.exp (-s * (u : ℂ)) * (-s)) u := by
        have h1 : HasDerivAt (fun x : ℝ ↦ -s * (x : ℂ)) (-s) u := by
          simpa using hu.const_mul (-s)
        exact h1.cexp
      have hprod := hpow.mul hexp
      have hF := (hprod.neg).div_const s
      convert hF using 1
      push_cast
      field_simp [hs_ne]
      ring
    have htend : Tendsto F atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hnorm : ∀ x : ℝ, 0 ≤ x →
          ‖F x‖ = (x ^ (k + 1) * Real.exp (-s.re * x)) / ‖s‖ := by
        intro x hx
        simp only [F, norm_div, norm_neg, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg hx, Complex.norm_exp]
        simp [Complex.mul_re]
      have hlim : Tendsto (fun x : ℝ ↦ (x ^ (k + 1) * Real.exp (-s.re * x)) / ‖s‖)
          atTop (𝓝 0) := by
        have h1 := tendsto_pow_mul_exp_neg_atTop_nhds_zero (k + 1)
        have h2 : Tendsto (fun x : ℝ ↦ s.re * x) atTop atTop :=
          Tendsto.const_mul_atTop hs tendsto_id
        have h3 : Tendsto (fun x : ℝ ↦ ((s.re * x) ^ (k + 1) * Real.exp (-(s.re * x))) /
            s.re ^ (k + 1) / ‖s‖) atTop (𝓝 0) := by
          simpa using ((h1.comp h2).div_const (s.re ^ (k + 1))).div_const ‖s‖
        refine h3.congr fun x ↦ ?_
        have hne : s.re ^ (k + 1) ≠ 0 := pow_ne_zero (k + 1) hs.ne'
        rw [mul_pow, show -(s.re * x) = -s.re * x by ring]
        field_simp [hne]
      exact hlim.congr' ((eventually_ge_atTop (0 : ℝ)).mono fun x hx ↦ (hnorm x hx).symm)
    have hint_diff : IntegrableOn
        (fun x : ℝ ↦ (x : ℂ) ^ (k + 1) * Complex.exp (-s * (x : ℂ)) -
          ((k + 1 : ℂ) / s) * ((x : ℂ) ^ k * Complex.exp (-s * (x : ℂ)))) (Ioi 0) :=
      hint_succ.sub (hint_k.const_mul _)
    have hval := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint_diff htend
    have hF0 : F 0 = 0 := by simp [F]
    rw [hF0, sub_zero, integral_sub hint_succ (hint_k.const_mul _), integral_const_mul, ih] at hval
    have hsolve : ∫ u in Ioi (0 : ℝ), (u : ℂ) ^ (k + 1) * Complex.exp (-s * (u : ℂ)) =
        ((k + 1 : ℂ) / s) * ((Nat.factorial k : ℂ) / s ^ (k + 1)) := sub_eq_zero.mp hval
    rw [hsolve, Nat.factorial_succ, Nat.cast_mul, pow_succ]
    push_cast
    field_simp [hs_ne]
    ring

lemma integrable_gyTestFn (m : ℕ) : Integrable (gyTestFn m) := by
  have hc : (0 : ℝ) < 1 / 2 := by norm_num
  have hlim : Tendsto (fun x : ℝ ↦ x ^ m * Real.exp (-(1 / 2 : ℝ) * x)) atTop (𝓝 0) := by
    have h1 := tendsto_pow_mul_exp_neg_atTop_nhds_zero m
    have h2 : Tendsto (fun x : ℝ ↦ (1 / 2 : ℝ) * x) atTop atTop :=
      Tendsto.const_mul_atTop hc tendsto_id
    have h3 : Tendsto (fun x : ℝ ↦ (((1 / 2 : ℝ) * x) ^ m * Real.exp (-((1 / 2 : ℝ) * x))) /
        (1 / 2 : ℝ) ^ m) atTop (𝓝 0) := by
      simpa using (h1.comp h2).div_const ((1 / 2 : ℝ) ^ m)
    refine h3.congr fun x ↦ ?_
    have hne : ((1 / 2 : ℝ) ^ m) ≠ 0 := pow_ne_zero m hc.ne'
    rw [mul_pow, show -((1 / 2 : ℝ) * x) = -(1 / 2 : ℝ) * x by ring]
    field_simp [hne]
  obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp hlim 1 zero_lt_one
  have hcont : ContinuousOn (fun x : ℝ ↦ x ^ m * Real.exp (-(1 / 2 : ℝ) * x))
      (Icc 0 (max M 0)) := by fun_prop
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  let C : ℝ := max (max B 1) 0
  have hIci : IntegrableOn (gyTestFn m) (Ici 0) := by
    rw [integrableOn_congr_set_ae Ioi_ae_eq_Ici.symm]
    refine ((integrableOn_exp_mul_Ioi (by norm_num : -(1 / 2 : ℝ) < 0) 0).const_mul C).mono'
      ?_ ?_
    · refine AEStronglyMeasurable.congr (f := fun u : ℝ ↦ (u : ℂ) ^ m * Complex.exp (-(u : ℂ)))
        (by fun_prop) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have hu0 : 0 < u := hu
      simp [gyTestFn, hu0.le]
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have hu0 : 0 < u := hu
      simp only [gyTestFn, hu0.le, ↓reduceIte, norm_mul, norm_pow, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos hu0, Complex.norm_exp, Complex.neg_re, Complex.ofReal_re]
      have hsplit : Real.exp (-u) = Real.exp (-(1 / 2 : ℝ) * u) * Real.exp (-(1 / 2 : ℝ) * u) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hsplit, ← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
      have hnn : 0 ≤ u ^ m * Real.exp (-(1 / 2 : ℝ) * u) := by positivity
      by_cases huM : u ≤ max M 0
      · have hb := hB u ⟨hu0.le, huM⟩
        rw [Real.norm_eq_abs, abs_of_nonneg hnn] at hb
        exact hb.trans ((le_max_left B 1).trans (le_max_left _ 0))
      · have hge : M ≤ u := le_trans (le_max_left M 0) (le_of_not_ge huM)
        have hb := hM u hge
        rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at hb
        exact hb.le.trans ((le_max_right B 1).trans (le_max_left _ 0))
  have hIio : IntegrableOn (gyTestFn m) (Iio 0) := by
    refine (integrableOn_zero (μ := volume) (s := Iio (0 : ℝ))).congr_fun ?_ measurableSet_Iio
    intro u hu
    simp [gyTestFn, not_le.mpr (Set.mem_Iio.mp hu)]
  rw [← integrableOn_univ, ← Set.Iio_union_Ici (a := (0 : ℝ))]
  exact hIio.union hIci

lemma fourier_gyTestFn (m : ℕ) (ξ : ℝ) :
    𝓕 (gyTestFn m) ξ = (Nat.factorial m : ℂ) / (gyFreq ξ) ^ (m + 1) := by
  rw [Real.fourier_eq']
  have hzero : ∫ u in Iio (0 : ℝ),
      Complex.exp ((↑(-2 * Real.pi * ⟪u, ξ⟫_ℝ) * Complex.I)) • gyTestFn m u = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun u hu ↦ ?_
    simp [gyTestFn, not_le.mpr (Set.mem_Iio.mp hu)]
  have hsplit :
      ∫ u : ℝ, Complex.exp ((↑(-2 * Real.pi * ⟪u, ξ⟫_ℝ) * Complex.I)) • gyTestFn m u =
      (∫ u in Iio (0 : ℝ),
          Complex.exp ((↑(-2 * Real.pi * ⟪u, ξ⟫_ℝ) * Complex.I)) • gyTestFn m u) +
      (∫ u in Ici (0 : ℝ),
          Complex.exp ((↑(-2 * Real.pi * ⟪u, ξ⟫_ℝ) * Complex.I)) • gyTestFn m u) := by
    have hint : Integrable (fun u : ℝ ↦
        Complex.exp ((↑(-2 * Real.pi * ⟪u, ξ⟫_ℝ) * Complex.I)) • gyTestFn m u) := by
      refine (integrable_gyTestFn m).norm.mono' ?_ ?_
      · exact Continuous.aestronglyMeasurable (by fun_prop) |>.mul
          (integrable_gyTestFn m).aestronglyMeasurable
      · filter_upwards with u
        rw [smul_eq_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    rw [← setIntegral_union (Set.Iio_disjoint_Ici le_rfl) measurableSet_Ici
      hint.integrableOn hint.integrableOn, Set.Iio_union_Ici, setIntegral_univ]
  rw [hsplit, hzero, zero_add, MeasureTheory.integral_Ici_eq_integral_Ioi]
  have hcongr : EqOn
      (fun u : ℝ ↦ Complex.exp ((↑(-2 * Real.pi * ⟪u, ξ⟫_ℝ) * Complex.I)) • gyTestFn m u)
      (fun u : ℝ ↦ (u : ℂ) ^ m * Complex.exp (-gyFreq ξ * (u : ℂ))) (Ioi 0) := by
    intro u hu
    have hu0 : 0 ≤ u := (Set.mem_Ioi.mp hu).le
    have hinner : ⟪u, ξ⟫_ℝ = ξ * u := RCLike.inner_apply u ξ
    simp only [gyTestFn, hu0, ↓reduceIte, smul_eq_mul, hinner]
    rw [mul_left_comm, ← Complex.exp_add]
    congr 2
    simp only [gyFreq]
    push_cast
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr]
  exact integral_Ioi_pow_mul_exp_neg m (by rw [gyFreq_re]; norm_num)

lemma integrable_inv_norm_gyFreq_pow {k : ℕ} (hk : 2 ≤ k) :
    Integrable (fun ξ : ℝ ↦ (‖gyFreq ξ‖ ^ k)⁻¹) := by
  have hbase : Integrable (fun ξ : ℝ ↦ (1 + (2 * Real.pi * ξ) ^ 2)⁻¹) := by
    have h1 : Integrable (fun x : ℝ ↦ (1 + x ^ 2)⁻¹) := integrable_inv_one_add_sq
    have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    simpa [mul_comm] using h1.comp_mul_left' hpi
  refine hbase.mono' (by fun_prop) ?_
  filter_upwards with ξ
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hge : 1 + (2 * Real.pi * ξ) ^ 2 ≤ ‖gyFreq ξ‖ ^ k := by
    rw [← norm_gyFreq_sq]
    exact pow_le_pow_right₀ (one_le_norm_gyFreq ξ) hk
  exact inv_anti₀ (by positivity) hge

lemma integrable_gyWeight {m : ℕ} (hm : 1 ≤ m) : Integrable (gyWeight m) := by
  refine ((integrable_inv_norm_gyFreq_pow (k := m + 1) (by omega)).const_mul
    ((Nat.factorial m : ℝ) * Real.exp 1)).mono' ?_ ?_
  · refine Continuous.aestronglyMeasurable ?_
    unfold gyWeight
    exact Continuous.div (by fun_prop) (by fun_prop) (fun ξ ↦ pow_ne_zero _ (gyFreq_ne_zero ξ))
  · filter_upwards with ξ
    rw [norm_gyWeight, div_eq_mul_inv]

/-- Exact Fourier–Laplace inversion formula for `gyCutoff m` (`m ≥ 1`), valid for all `t : ℝ`. -/
theorem gyCutoff_eq_integral {m : ℕ} (hm : 1 ≤ m) (t : ℝ) :
    (gyCutoff m t : ℂ) = ∫ ξ : ℝ, gyWeight m ξ * Complex.exp (-gyFreq ξ * (t : ℂ)) := by
  have h'f : Integrable (𝓕 (gyTestFn m)) := by
    have heq : 𝓕 (gyTestFn m) = fun ξ ↦ (Nat.factorial m : ℂ) / (gyFreq ξ) ^ (m + 1) :=
      funext (fourier_gyTestFn m)
    rw [heq]
    refine ((integrable_inv_norm_gyFreq_pow (k := m + 1) (by omega)).const_mul
      (Nat.factorial m : ℝ)).mono' ?_ ?_
    · exact Continuous.aestronglyMeasurable
        (Continuous.div continuous_const (by fun_prop) (fun ξ ↦ pow_ne_zero _ (gyFreq_ne_zero ξ)))
    · filter_upwards with ξ
      rw [norm_div, Complex.norm_natCast, norm_pow, div_eq_mul_inv]
  have hinv := congrFun
    ((continuous_gyTestFn hm).fourierInv_fourier_eq (integrable_gyTestFn m) h'f) (1 - t)
  rw [Real.fourierInv_eq'] at hinv
  have hlhs : (gyCutoff m t : ℂ) = Complex.exp ((1 - t : ℝ) : ℂ) * gyTestFn m (1 - t) := by
    unfold gyCutoff gyTestFn
    by_cases ht : 0 ≤ 1 - t
    · rw [ite_eq_left ht, max_eq_left ht]
      push_cast
      rw [mul_left_comm, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]
    · rw [ite_eq_right ht, mul_zero, max_eq_right (le_of_not_ge ht), zero_pow (by omega),
        Complex.ofReal_zero]
  rw [hlhs, ← hinv, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
  dsimp only
  have hinner : ⟪ξ, 1 - t⟫_ℝ = (1 - t) * ξ := RCLike.inner_apply ξ (1 - t)
  rw [fourier_gyTestFn m ξ, smul_eq_mul, gyWeight, hinner]
  have hexp :
      Complex.exp ((1 - t : ℝ) : ℂ) *
        (Complex.exp ((↑(2 * Real.pi * ((1 - t) * ξ)) * Complex.I)) *
          ((Nat.factorial m : ℂ) / (gyFreq ξ) ^ (m + 1))) =
      ((Nat.factorial m : ℂ) * Complex.exp (gyFreq ξ) / (gyFreq ξ) ^ (m + 1)) *
        Complex.exp (-gyFreq ξ * (t : ℂ)) := by
    have hmul :
        Complex.exp ((1 - t : ℝ) : ℂ) *
          Complex.exp ((↑(2 * Real.pi * ((1 - t) * ξ)) * Complex.I)) =
        Complex.exp (gyFreq ξ) * Complex.exp (-gyFreq ξ * (t : ℂ)) := by
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 1
      simp only [gyFreq]
      push_cast
      ring
    calc
      Complex.exp ((1 - t : ℝ) : ℂ) *
          (Complex.exp ((↑(2 * Real.pi * ((1 - t) * ξ)) * Complex.I)) *
            ((Nat.factorial m : ℂ) / (gyFreq ξ) ^ (m + 1)))
        = (Complex.exp ((1 - t : ℝ) : ℂ) *
            Complex.exp ((↑(2 * Real.pi * ((1 - t) * ξ)) * Complex.I))) *
            ((Nat.factorial m : ℂ) / (gyFreq ξ) ^ (m + 1)) := by ring
      _ = (Complex.exp (gyFreq ξ) * Complex.exp (-gyFreq ξ * (t : ℂ))) *
            ((Nat.factorial m : ℂ) / (gyFreq ξ) ^ (m + 1)) := by rw [hmul]
      _ = ((Nat.factorial m : ℂ) * Complex.exp (gyFreq ξ) / (gyFreq ξ) ^ (m + 1)) *
            Complex.exp (-gyFreq ξ * (t : ℂ)) := by ring
  exact hexp

/-- Tail integral bound: for `m ≥ 2` and `M > 0`,
`∫_{|ξ| > M} ‖gyWeight m ξ‖ ≤ 2 * m! * e / ((2π)^(m+1) * m * M^m)`. -/
theorem setIntegral_norm_gyWeight_tail_le {m : ℕ} (hm : 2 ≤ m) {M : ℝ} (hM : 0 < M) :
    ∫ ξ in {ξ : ℝ | M < |ξ|}, ‖gyWeight m ξ‖ ≤
      (2 * (Nat.factorial m : ℝ) * Real.exp 1) / ((2 * Real.pi) ^ (m + 1) * (m : ℝ) * M ^ m) := by
  have hpi : 0 < 2 * Real.pi := by positivity
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hset : {ξ : ℝ | M < |ξ|} = Ioi M ∪ Iio (-M) := by
    ext ξ
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_Ioi, Set.mem_Iio, lt_abs]
    constructor
    · rintro (h | h)
      · exact Or.inl h
      · exact Or.inr (by linarith)
    · rintro (h | h)
      · exact Or.inl h
      · exact Or.inr (by linarith)
  have hdisj : Disjoint (Ioi M) (Iio (-M)) := by
    rw [Set.disjoint_iff]
    intro ξ ⟨h1, h2⟩
    simp only [Set.mem_Ioi, Set.mem_Iio] at h1 h2
    linarith
  rw [hset, setIntegral_union hdisj measurableSet_Iio
    (integrable_gyWeight (by omega)).norm.integrableOn
    (integrable_gyWeight (by omega)).norm.integrableOn]
  have hpos_bound : ∀ ξ : ℝ, M < ξ →
      ‖gyWeight m ξ‖ ≤ ((Nat.factorial m : ℝ) * Real.exp 1 / (2 * Real.pi) ^ (m + 1)) *
        ξ ^ (-((m + 1 : ℕ) : ℝ)) := by
    intro ξ hξ
    have hξ0 : 0 < ξ := hM.trans hξ
    rw [norm_gyWeight, Real.rpow_neg hξ0.le, Real.rpow_natCast]
    have hrhs :
        ((Nat.factorial m : ℝ) * Real.exp 1 / (2 * Real.pi) ^ (m + 1)) * (ξ ^ (m + 1))⁻¹ =
          ((Nat.factorial m : ℝ) * Real.exp 1) / (2 * Real.pi * ξ) ^ (m + 1) := by
      rw [mul_pow (2 * Real.pi) ξ]
      field_simp [hpi.ne', hξ0.ne']
    rw [hrhs]
    refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
    have hle : 2 * Real.pi * ξ ≤ ‖gyFreq ξ‖ := by
      simpa [abs_of_pos hξ0] using two_pi_mul_abs_le_norm_gyFreq ξ
    exact pow_le_pow_left₀ (by positivity) hle (m + 1)
  have hIoi_pow : ∫ ξ in Ioi M, ξ ^ (-((m + 1 : ℕ) : ℝ)) = (M ^ m)⁻¹ / (m : ℝ) := by
    have hlt : -((m + 1 : ℕ) : ℝ) < -1 := by
      have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      push_cast; linarith
    rw [integral_Ioi_rpow_of_lt hlt hM]
    have hadd : -((m + 1 : ℕ) : ℝ) + 1 = -(m : ℝ) := by push_cast; ring
    rw [hadd, Real.rpow_neg hM.le, Real.rpow_natCast]
    ring
  have hIoi : ∫ ξ in Ioi M, ‖gyWeight m ξ‖ ≤
      ((Nat.factorial m : ℝ) * Real.exp 1) / ((2 * Real.pi) ^ (m + 1) * (m : ℝ) * M ^ m) := by
    have hint_pow : IntegrableOn (fun ξ : ℝ ↦ ξ ^ (-((m + 1 : ℕ) : ℝ))) (Ioi M) := by
      have hlt : -((m + 1 : ℕ) : ℝ) < -1 := by
        have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
        push_cast; linarith
      exact integrableOn_Ioi_rpow_of_lt hlt hM
    calc
      ∫ ξ in Ioi M, ‖gyWeight m ξ‖
        ≤ ∫ ξ in Ioi M, ((Nat.factorial m : ℝ) * Real.exp 1 / (2 * Real.pi) ^ (m + 1)) *
            ξ ^ (-((m + 1 : ℕ) : ℝ)) :=
          setIntegral_mono_on (integrable_gyWeight (by omega)).norm.integrableOn
            (hint_pow.const_mul _) measurableSet_Ioi hpos_bound
      _ = ((Nat.factorial m : ℝ) * Real.exp 1 / (2 * Real.pi) ^ (m + 1)) *
            ((M ^ m)⁻¹ / (m : ℝ)) := by rw [integral_const_mul, hIoi_pow]
      _ = ((Nat.factorial m : ℝ) * Real.exp 1) /
            ((2 * Real.pi) ^ (m + 1) * (m : ℝ) * M ^ m) := by
          field_simp [hpi.ne', hm_pos.ne', hM.ne']
  have hIio_eq : ∫ ξ in Iio (-M), ‖gyWeight m ξ‖ = ∫ ξ in Ioi M, ‖gyWeight m ξ‖ := by
    have heven : ∀ ξ : ℝ, ‖gyWeight m (-ξ)‖ = ‖gyWeight m ξ‖ := by
      intro ξ
      rw [norm_gyWeight, norm_gyWeight]
      congr 2
      have hsq : ‖gyFreq (-ξ)‖ ^ 2 = ‖gyFreq ξ‖ ^ 2 := by
        rw [norm_gyFreq_sq, norm_gyFreq_sq]; ring
      nlinarith [norm_nonneg (gyFreq (-ξ)), norm_nonneg (gyFreq ξ)]
    have hcomp := integral_comp_neg_Ioi M (fun ξ ↦ ‖gyWeight m ξ‖)
    rw [← MeasureTheory.integral_Iic_eq_integral_Iio, ← hcomp]
    refine setIntegral_congr_fun measurableSet_Ioi fun ξ _ ↦ heven ξ
  rw [hIio_eq]
  have h2 : 2 * (((Nat.factorial m : ℝ) * Real.exp 1) /
      ((2 * Real.pi) ^ (m + 1) * (m : ℝ) * M ^ m)) =
      (2 * (Nat.factorial m : ℝ) * Real.exp 1) /
        ((2 * Real.pi) ^ (m + 1) * (m : ℝ) * M ^ m) := by ring
  linarith

/-- Exact double integral evaluation for the Goldston–Yıldırım normalization constant:
`∬ φ_m(ξ₁) φ_m(ξ₂) * (s(ξ₁) s(ξ₂) / (s(ξ₁) + s(ξ₂))) dξ₁ dξ₂ = m^2 / (2m - 1)`. -/
theorem gyDoubleIntegral_eq {m : ℕ} (hm : 2 ≤ m) :
    ∫ ξ₁ : ℝ, ∫ ξ₂ : ℝ,
        gyWeight m ξ₁ * gyWeight m ξ₂ *
          ((gyFreq ξ₁ * gyFreq ξ₂) / (gyFreq ξ₁ + gyFreq ξ₂)) =
      (gyNormConst m : ℂ) := by
  -- Use `1 / (s₁ + s₂) = ∫_{t > 0} exp(-(s₁ + s₂) * t) dt` and Fubini.
  have hsum_inv : ∀ ξ₁ ξ₂ : ℝ,
      ((gyFreq ξ₁ + gyFreq ξ₂) : ℂ)⁻¹ =
        ∫ t in Ioi (0 : ℝ), Complex.exp (-(gyFreq ξ₁ + gyFreq ξ₂) * (t : ℂ)) := by
    intro ξ₁ ξ₂
    have hre : 0 < (gyFreq ξ₁ + gyFreq ξ₂).re := by
      simp [gyFreq_re]
    simpa [pow_zero, one_mul, Nat.factorial_zero, pow_one] using
      (integral_Ioi_pow_mul_exp_neg 0 hre).symm
  have hgw1 : Integrable (fun ξ : ℝ ↦ gyFreq ξ * gyWeight m ξ) := by
    have heq : (fun ξ : ℝ ↦ gyFreq ξ * gyWeight m ξ) =
        fun ξ ↦ (m : ℂ) * gyWeight (m - 1) ξ := funext (gyWeight_mul_gyFreq (by omega))
    rw [heq]
    exact (integrable_gyWeight (by omega)).const_mul (m : ℂ)
  have hslice : ∀ t : ℝ,
      ∫ ξ : ℝ, (gyFreq ξ * gyWeight m ξ) * Complex.exp (-gyFreq ξ * (t : ℂ)) =
        (m : ℂ) * (gyCutoff (m - 1) t : ℂ) := by
    intro t
    have heq : (fun ξ : ℝ ↦ (gyFreq ξ * gyWeight m ξ) * Complex.exp (-gyFreq ξ * (t : ℂ))) =
        fun ξ ↦ (m : ℂ) * (gyWeight (m - 1) ξ * Complex.exp (-gyFreq ξ * (t : ℂ))) := by
      ext ξ; rw [gyWeight_mul_gyFreq (by omega), mul_assoc]
    rw [heq, integral_const_mul, ← gyCutoff_eq_integral (by omega) t]
  -- Express the triple integral over `ℝ × ℝ × Ioi 0` and apply Fubini.
  let F : ℝ × ℝ → ℝ → ℂ := fun p t ↦
    (gyFreq p.1 * gyWeight m p.1 * Complex.exp (-gyFreq p.1 * (t : ℂ))) *
    (gyFreq p.2 * gyWeight m p.2 * Complex.exp (-gyFreq p.2 * (t : ℂ)))
  have hint_prod : Integrable (Function.uncurry F)
      ((volume.prod volume).prod (volume.restrict (Ioi (0 : ℝ)))) := by
    have h1 : Integrable (fun p : ℝ × ℝ ↦ ‖gyFreq p.1 * gyWeight m p.1‖ *
        ‖gyFreq p.2 * gyWeight m p.2‖) (volume.prod volume) :=
      hgw1.norm.mul_prod hgw1.norm
    have h2 : Integrable (fun t : ℝ ↦ Real.exp (-2 * t)) (volume.restrict (Ioi (0 : ℝ))) :=
      integrableOn_exp_mul_Ioi (by norm_num : (-2 : ℝ) < 0) 0
    refine (h1.mul_prod h2).mono' ?_ ?_
    · refine Continuous.aestronglyMeasurable ?_
      unfold Function.uncurry F gyWeight gyFreq
      refine Continuous.mul ?_ ?_ <;>
        exact Continuous.mul
          (Continuous.mul (by fun_prop)
            (Continuous.div (by fun_prop) (by fun_prop)
              (fun x ↦ pow_ne_zero _ (gyFreq_ne_zero _))))
          (by fun_prop)
    · filter_upwards with ⟨⟨ξ₁, ξ₂⟩, t⟩
      simp only [Function.uncurry, F, norm_mul, Complex.norm_exp]
      have hre1 : (-gyFreq ξ₁ * (t : ℂ)).re = -t := by simp [gyFreq_re, Complex.mul_re]
      have hre2 : (-gyFreq ξ₂ * (t : ℂ)).re = -t := by simp [gyFreq_re, Complex.mul_re]
      rw [hre1, hre2]
      have hexp : Real.exp (-t) * Real.exp (-t) = Real.exp (-2 * t) := by
        rw [← Real.exp_add]; congr 1; ring
      have heq : ‖gyFreq ξ₁‖ * ‖gyWeight m ξ₁‖ * Real.exp (-t) *
          (‖gyFreq ξ₂‖ * ‖gyWeight m ξ₂‖ * Real.exp (-t)) =
          ‖gyFreq ξ₁‖ * ‖gyWeight m ξ₁‖ * (‖gyFreq ξ₂‖ * ‖gyWeight m ξ₂‖) *
            Real.exp (-2 * t) := by
        rw [← hexp]; ring
      exact heq.le
  have hfub1 := MeasureTheory.integral_prod_symm (Function.uncurry F) hint_prod
  have hlhs_eq :
      ∫ ξ₁ : ℝ, ∫ ξ₂ : ℝ,
        gyWeight m ξ₁ * gyWeight m ξ₂ *
          ((gyFreq ξ₁ * gyFreq ξ₂) / (gyFreq ξ₁ + gyFreq ξ₂)) =
      ∫ p : ℝ × ℝ, ∫ t in Ioi (0 : ℝ), F p t := by
    have hinner : ∀ p : ℝ × ℝ,
        ∫ t in Ioi (0 : ℝ), F p t =
          gyWeight m p.1 * gyWeight m p.2 *
            ((gyFreq p.1 * gyFreq p.2) / (gyFreq p.1 + gyFreq p.2)) := by
      intro ⟨ξ₁, ξ₂⟩
      have heq : (fun t : ℝ ↦ F (ξ₁, ξ₂) t) =
          fun t : ℝ ↦ (gyWeight m ξ₁ * gyWeight m ξ₂ * (gyFreq ξ₁ * gyFreq ξ₂)) *
            Complex.exp (-(gyFreq ξ₁ + gyFreq ξ₂) * (t : ℂ)) := by
        ext t
        simp only [F]
        have hexp : Complex.exp (-gyFreq ξ₁ * (t : ℂ)) * Complex.exp (-gyFreq ξ₂ * (t : ℂ)) =
            Complex.exp (-(gyFreq ξ₁ + gyFreq ξ₂) * (t : ℂ)) := by
          rw [← Complex.exp_add]; congr 1; ring
        calc
          gyFreq ξ₁ * gyWeight m ξ₁ * Complex.exp (-gyFreq ξ₁ * (t : ℂ)) *
              (gyFreq ξ₂ * gyWeight m ξ₂ * Complex.exp (-gyFreq ξ₂ * (t : ℂ)))
            = (gyWeight m ξ₁ * gyWeight m ξ₂ * (gyFreq ξ₁ * gyFreq ξ₂)) *
                (Complex.exp (-gyFreq ξ₁ * (t : ℂ)) * Complex.exp (-gyFreq ξ₂ * (t : ℂ))) := by
                ring
          _ = _ := by rw [hexp]
      rw [heq, integral_const_mul, ← hsum_inv ξ₁ ξ₂, div_eq_mul_inv]
      ring
    simp_rw [hinner]
    have hint_xy : Integrable (fun p : ℝ × ℝ ↦
        gyWeight m p.1 * gyWeight m p.2 *
          ((gyFreq p.1 * gyFreq p.2) / (gyFreq p.1 + gyFreq p.2))) (volume.prod volume) := by
      have hdom : Integrable (fun p : ℝ × ℝ ↦
          ‖gyFreq p.1 * gyWeight m p.1‖ * ‖gyFreq p.2 * gyWeight m p.2‖) (volume.prod volume) :=
        hgw1.norm.mul_prod hgw1.norm
      refine hdom.mono' ?_ ?_
      · refine Continuous.aestronglyMeasurable ?_
        unfold gyWeight gyFreq
        refine Continuous.mul (Continuous.mul ?_ ?_) (Continuous.div (by fun_prop) (by fun_prop) ?_)
        · exact Continuous.div (by fun_prop) (by fun_prop)
            (fun p ↦ pow_ne_zero _ (gyFreq_ne_zero _))
        · exact Continuous.div (by fun_prop) (by fun_prop)
            (fun p ↦ pow_ne_zero _ (gyFreq_ne_zero _))
        · intro p h
          have hre := congrArg Complex.re h
          simp at hre
      · filter_upwards with ⟨ξ₁, ξ₂⟩
        have hre : (2 : ℝ) ≤ ‖gyFreq ξ₁ + gyFreq ξ₂‖ := by
          have := Complex.re_le_norm (gyFreq ξ₁ + gyFreq ξ₂)
          simp only [Complex.add_re, gyFreq_re] at this
          linarith
        have hrew : gyWeight m ξ₁ * gyWeight m ξ₂ *
              ((gyFreq ξ₁ * gyFreq ξ₂) / (gyFreq ξ₁ + gyFreq ξ₂)) =
            (gyFreq ξ₁ * gyWeight m ξ₁) * (gyFreq ξ₂ * gyWeight m ξ₂) /
              (gyFreq ξ₁ + gyFreq ξ₂) := by ring
        rw [hrew, norm_div, norm_mul]
        exact div_le_self (by positivity) (by linarith)
    exact (MeasureTheory.integral_prod _ hint_xy).symm
  rw [hlhs_eq]
  change (∫ p : ℝ × ℝ, ∫ t in Ioi (0 : ℝ), Function.uncurry F (p, t)
    ∂volume ∂(volume.prod volume)) = _
  rw [← MeasureTheory.integral_prod _ hint_prod, hfub1]
  have hrhs_t : ∀ t : ℝ,
      ∫ p : ℝ × ℝ, F p t ∂(volume.prod volume) = ((m : ℂ) * (gyCutoff (m - 1) t : ℂ)) ^ 2 := by
    intro t
    have hprod_eq := MeasureTheory.integral_prod_mul (μ := (volume : Measure ℝ))
      (ν := (volume : Measure ℝ))
      (f := fun ξ₁ : ℝ ↦ gyFreq ξ₁ * gyWeight m ξ₁ * Complex.exp (-gyFreq ξ₁ * (t : ℂ)))
      (g := fun ξ₂ : ℝ ↦ gyFreq ξ₂ * gyWeight m ξ₂ * Complex.exp (-gyFreq ξ₂ * (t : ℂ)))
    rw [show (fun p : ℝ × ℝ ↦ F p t) = fun p ↦
        (gyFreq p.1 * gyWeight m p.1 * Complex.exp (-gyFreq p.1 * (t : ℂ))) *
        (gyFreq p.2 * gyWeight m p.2 * Complex.exp (-gyFreq p.2 * (t : ℂ))) from rfl,
      hprod_eq, hslice t, sq]
  simp_rw [Function.uncurry_apply_pair, hrhs_t]
  -- Evaluate `∫ t in Ioi 0, (m * max (1 - t) 0 ^ (m - 1))^2 = m^2 / (2m - 1)`.
  have hreal_int :
      ∫ t in Ioi (0 : ℝ), ((m : ℂ) * (gyCutoff (m - 1) t : ℂ)) ^ 2 =
        (((∫ t in Ioi (0 : ℝ), ((m : ℝ) * gyCutoff (m - 1) t) ^ 2) : ℝ) : ℂ) := by
    have heq : (fun t : ℝ ↦ ((m : ℂ) * (gyCutoff (m - 1) t : ℂ)) ^ 2) =
        fun t : ℝ ↦ (((((m : ℝ) * gyCutoff (m - 1) t) ^ 2) : ℝ) : ℂ) := by
      ext t; push_cast; rfl
    rw [heq]
    exact integral_ofReal
  rw [hreal_int]
  congr 1
  have hsplit : Ioi (0 : ℝ) = Ioc 0 1 ∪ Ioi 1 := (Set.Ioc_union_Ioi_eq_Ioi zero_le_one).symm
  have hdisj : Disjoint (Ioc (0 : ℝ) 1) (Ioi 1) := Set.Ioc_disjoint_Ioi_same
  have hint_Ioc : IntegrableOn (fun t : ℝ ↦ ((m : ℝ) * gyCutoff (m - 1) t) ^ 2) (Ioc 0 1) := by
    refine Continuous.integrableOn_Ioc ?_
    unfold gyCutoff; fun_prop
  have hzero_Ioi : EqOn (fun t : ℝ ↦ ((m : ℝ) * gyCutoff (m - 1) t) ^ 2)
      (fun _ ↦ (0 : ℝ)) (Ioi 1) := by
    intro t ht
    simp [gyCutoff_eq_zero_of_ge_one (by omega : 1 ≤ m - 1) (Set.mem_Ioi.mp ht).le]
  have hint_Ioi : IntegrableOn (fun t : ℝ ↦ ((m : ℝ) * gyCutoff (m - 1) t) ^ 2) (Ioi 1) :=
    (integrableOn_zero (μ := volume) (s := Ioi (1 : ℝ))).congr_fun hzero_Ioi.symm measurableSet_Ioi
  rw [hsplit, setIntegral_union hdisj measurableSet_Ioi hint_Ioc hint_Ioi,
    setIntegral_congr_fun measurableSet_Ioi hzero_Ioi, integral_zero, add_zero]
  have hcongr_Ioc : EqOn (fun t : ℝ ↦ ((m : ℝ) * gyCutoff (m - 1) t) ^ 2)
      (fun t : ℝ ↦ (m : ℝ) ^ 2 * (1 - t) ^ (2 * (m - 1))) (Ioc 0 1) := by
    intro t ht
    dsimp only
    unfold gyCutoff
    rw [max_eq_left (by linarith [ht.2]), mul_pow, ← pow_mul, mul_comm (m - 1) 2]
  rw [setIntegral_congr_fun measurableSet_Ioc hcongr_Ioc, integral_const_mul,
    ← intervalIntegral.integral_of_le zero_le_one]
  have hsub : ∫ t in (0 : ℝ)..1, (1 - t) ^ (2 * (m - 1)) =
      ∫ u in (0 : ℝ)..1, u ^ (2 * (m - 1)) := by
    simpa using intervalIntegral.integral_comp_sub_left
      (fun u : ℝ ↦ u ^ (2 * (m - 1))) (1 : ℝ) (a := 0) (b := 1)
  rw [hsub, integral_pow, one_pow, zero_pow (by omega), sub_zero]
  have hdeg : ((2 * (m - 1) : ℕ) : ℝ) + 1 = 2 * (m : ℝ) - 1 := by
    have : 2 * (m - 1) + 2 = 2 * m := by omega
    have hcast : ((2 * (m - 1) : ℕ) : ℝ) + 2 = 2 * (m : ℝ) := by exact_mod_cast this
    linarith
  rw [hdeg, mul_one_div]
  rfl

/-! ### Section 3: Elementary Riemann Zeta Bounds Near `s = 1` -/

/-- For `0 < s.re`, the Riemann zeta series satisfies the elementary Euler–Maclaurin bound
`‖riemannZeta (1 + s) - 1 / s‖ ≤ ‖1 + s‖ * 2` (in fact `≤ ‖1 + s‖ * ∑_{n ≥ 1} 1 / (n (n + 1))`). -/
theorem norm_riemannZeta_one_add_sub_inv_le {s : ℂ} (hs : 0 < s.re) :
    ‖riemannZeta (1 + s) - s⁻¹‖ ≤ ‖1 + s‖ := by
  have hs_ne : s ≠ 0 := by intro h; rw [h] at hs; simp at hs
  have h1re : 1 < (1 + s).re := by simp [hs]
  rw [zeta_eq_tsum_one_div_nat_cpow h1re]
  -- Compare `∑_{n ≥ 1} n^(-(1+s))` with `s⁻¹ = ∫_1^∞ x^(-(1+s)) dx`.
  let g : ℕ → ℂ := fun n ↦
    if n = 0 then 0 else
      1 / (n : ℂ) ^ (1 + s) - ∫ x in (n : ℝ)..((n + 1 : ℕ) : ℝ), (x : ℂ) ^ (-(1 + s))
  have hterm_bound : ∀ n : ℕ, 1 ≤ n →
      ‖1 / (n : ℂ) ^ (1 + s) - ∫ x in (n : ℝ)..((n + 1 : ℕ) : ℝ), (x : ℂ) ^ (-(1 + s))‖ ≤
        ‖1 + s‖ * ((n : ℝ)⁻¹ - ((n + 1 : ℕ) : ℝ)⁻¹) := by
    intro n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hle : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ n
    have hconst : (1 / (n : ℂ) ^ (1 + s)) =
        ∫ _x in (n : ℝ)..((n + 1 : ℕ) : ℝ), (1 / (n : ℂ) ^ (1 + s)) := by
      rw [intervalIntegral.integral_const, Complex.real_smul]
      have hdiff : ((n + 1 : ℕ) : ℝ) - (n : ℝ) = 1 := by push_cast; ring
      rw [hdiff, Complex.ofReal_one, one_mul]
    have hcont : ContinuousOn (fun x : ℝ ↦ (x : ℂ) ^ (-(1 + s)))
        (uIcc (n : ℝ) ((n + 1 : ℕ) : ℝ)) := by
      refine ContinuousOn.cpow_const continuous_ofReal.continuousOn fun x hx ↦ ?_
      rw [Set.uIcc_of_le hle] at hx
      exact Or.inl (by simp; linarith [hx.1])
    rw [hconst, ← intervalIntegral.integral_sub intervalIntegrable_const (hcont.intervalIntegrable)]
    have hpt : ∀ x ∈ Icc (n : ℝ) ((n + 1 : ℕ) : ℝ),
        ‖1 / (n : ℂ) ^ (1 + s) - (x : ℂ) ^ (-(1 + s))‖ ≤
          ‖1 + s‖ * ((n : ℝ)⁻¹ - ((n + 1 : ℕ) : ℝ)⁻¹) := by
      intro x hx
      have hderiv : ∀ u ∈ uIcc (n : ℝ) x,
          HasDerivAt (fun y : ℝ ↦ (y : ℂ) ^ (-(1 + s)))
            (-(1 + s) * (u : ℂ) ^ (-(1 + s) - 1)) u := by
        intro u hu
        rw [Set.uIcc_of_le hx.1] at hu
        have hu_pos : 0 < u := lt_of_lt_of_le hn_pos hu.1
        have hcpow : HasDerivAt (fun z : ℂ ↦ z ^ (-(1 + s)))
            (-(1 + s) * (u : ℂ) ^ (-(1 + s) - 1)) (u : ℂ) := by
          simpa using (hasDerivAt_id (u : ℂ)).cpow_const (c := -(1 + s))
            (Or.inl (by simpa using hu_pos))
        exact hcpow.comp_ofReal
      have hcont_d : ContinuousOn (fun u : ℝ ↦ -(1 + s) * (u : ℂ) ^ (-(1 + s) - 1))
          (uIcc (n : ℝ) x) := by
        refine continuousOn_const.mul (ContinuousOn.cpow_const continuous_ofReal.continuousOn
          fun u hu ↦ ?_)
        rw [Set.uIcc_of_le hx.1] at hu
        exact Or.inl (by simp; linarith [hu.1])
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont_d.intervalIntegrable
      have h1div : (1 : ℂ) / (n : ℂ) ^ (1 + s) = ((n : ℝ) : ℂ) ^ (-(1 + s)) := by
        rw [one_div, Complex.cpow_neg, Complex.ofReal_natCast]
      rw [h1div, ← neg_sub, norm_neg, ← hftc]
      have hle_int :
          ‖∫ u in (n : ℝ)..x, -(1 + s) * (u : ℂ) ^ (-(1 + s) - 1)‖ ≤
          ∫ u in (n : ℝ)..x, ‖1 + s‖ * u ^ (-2 : ℝ) := by
        refine intervalIntegral.norm_integral_le_integral_norm hx.1 |>.trans ?_
        refine intervalIntegral.integral_mono_on hx.1
          hcont_d.intervalIntegrable.norm ?_ fun u hu ↦ ?_
        · refine (ContinuousOn.rpow_const continuousOn_id fun u hu ↦ ?_).const_mul _
            |>.intervalIntegrable
          rw [Set.uIcc_of_le hx.1] at hu
          exact Or.inl (lt_of_lt_of_le hn_pos hu.1).ne'
        · have hu_pos : 0 < u := lt_of_lt_of_le hn_pos hu.1
          rw [norm_mul, norm_neg, Complex.norm_cpow_eq_rpow_re_of_pos hu_pos]
          refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
          have hre_le : (-(1 + s) - 1).re ≤ (-2 : ℝ) := by simp; linarith
          have hu1 : 1 ≤ u := le_trans (by exact_mod_cast hn) hu.1
          exact Real.rpow_le_rpow_of_exponent_le hu1 hre_le
      have hmono_x :
          ∫ u in (n : ℝ)..x, ‖1 + s‖ * u ^ (-2 : ℝ) ≤
          ∫ u in (n : ℝ)..((n + 1 : ℕ) : ℝ), ‖1 + s‖ * u ^ (-2 : ℝ) := by
        have hint_full : IntervalIntegrable (fun u : ℝ ↦ ‖1 + s‖ * u ^ (-2 : ℝ)) volume
            (n : ℝ) ((n + 1 : ℕ) : ℝ) := by
          refine ((ContinuousOn.rpow_const continuousOn_id fun u hu ↦ ?_).const_mul _)
            |>.intervalIntegrable
          rw [Set.uIcc_of_le hle] at hu
          exact Or.inl (lt_of_lt_of_le hn_pos hu.1).ne'
        rw [← intervalIntegral.integral_add_adjacent_intervals
          (hint_full.mono_set (Set.uIcc_subset_uIcc_left (Set.mem_uIcc_of_le hx.1 hx.2)))
          (hint_full.mono_set (Set.uIcc_subset_uIcc_right (Set.mem_uIcc_of_le hx.1 hx.2)))]
        have hnonneg : 0 ≤ ∫ u in x..((n + 1 : ℕ) : ℝ), ‖1 + s‖ * u ^ (-2 : ℝ) :=
          intervalIntegral.integral_nonneg hx.2 fun u hu ↦
            mul_nonneg (norm_nonneg _)
              (Real.rpow_nonneg (le_trans (le_trans hn_pos.le hx.1) hu.1) _)
        linarith
      have heval : ∫ u in (n : ℝ)..((n + 1 : ℕ) : ℝ), ‖1 + s‖ * u ^ (-2 : ℝ) =
          ‖1 + s‖ * ((n : ℝ)⁻¹ - ((n + 1 : ℕ) : ℝ)⁻¹) := by
        rw [intervalIntegral.integral_const_mul,
          integral_rpow (Or.inr ⟨by norm_num, fun h0 ↦ by
            rw [Set.uIcc_of_le hle] at h0; linarith [h0.1]⟩)]
        have hneg1 : (-2 : ℝ) + 1 = -1 := by norm_num
        rw [hneg1, Real.rpow_neg_one, Real.rpow_neg_one]
        ring
      exact (hle_int.trans hmono_x).trans_eq heval
    have hint_diff : IntervalIntegrable
        (fun x : ℝ ↦ 1 / (n : ℂ) ^ (1 + s) - (x : ℂ) ^ (-(1 + s))) volume
        (n : ℝ) ((n + 1 : ℕ) : ℝ) :=
      intervalIntegrable_const.sub hcont.intervalIntegrable
    calc
      ‖∫ x in (n : ℝ)..((n + 1 : ℕ) : ℝ),
          (1 / (n : ℂ) ^ (1 + s) - (x : ℂ) ^ (-(1 + s)))‖
        ≤ ∫ x in (n : ℝ)..((n + 1 : ℕ) : ℝ),
            ‖1 / (n : ℂ) ^ (1 + s) - (x : ℂ) ^ (-(1 + s))‖ :=
          intervalIntegral.norm_integral_le_integral_norm hle
      _ ≤ ∫ _x in (n : ℝ)..((n + 1 : ℕ) : ℝ),
            ‖1 + s‖ * ((n : ℝ)⁻¹ - ((n + 1 : ℕ) : ℝ)⁻¹) :=
          intervalIntegral.integral_mono_on hle hint_diff.norm intervalIntegrable_const hpt
      _ = ‖1 + s‖ * ((n : ℝ)⁻¹ - ((n + 1 : ℕ) : ℝ)⁻¹) := by
          rw [intervalIntegral.integral_const, smul_eq_mul]
          have hdiff : ((n + 1 : ℕ) : ℝ) - (n : ℝ) = 1 := by push_cast; ring
          rw [hdiff, one_mul]
  -- Evaluate the telescoping partial sums of the integrals and compare with `s⁻¹`.
  have htel_int : ∀ N : ℕ, 1 ≤ N →
      (∑ n ∈ Finset.Ico 1 (N + 1),
          ∫ x in (n : ℝ)..((n + 1 : ℕ) : ℝ), (x : ℂ) ^ (-(1 + s))) =
        s⁻¹ - ((N + 1 : ℕ) : ℂ) ^ (-s) / s := by
    intro N hN
    have hstep : ∀ n : ℕ, 1 ≤ n →
        ∫ x in (n : ℝ)..((n + 1 : ℕ) : ℝ), (x : ℂ) ^ (-(1 + s)) =
          ((n : ℂ) ^ (-s) - ((n + 1 : ℕ) : ℂ) ^ (-s)) / s := by
      intro n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      have hle : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ n
      have hderiv : ∀ u ∈ uIcc (n : ℝ) ((n + 1 : ℕ) : ℝ),
          HasDerivAt (fun y : ℝ ↦ -(y : ℂ) ^ (-s) / s) ((u : ℂ) ^ (-(1 + s))) u := by
        intro u hu
        rw [Set.uIcc_of_le hle] at hu
        have hu_pos : 0 < u := lt_of_lt_of_le hn_pos hu.1
        have hcpow : HasDerivAt (fun z : ℂ ↦ z ^ (-s))
            (-s * (u : ℂ) ^ (-s - 1)) (u : ℂ) := by
          simpa using (hasDerivAt_id (u : ℂ)).cpow_const (c := -s)
            (Or.inl (by simpa using hu_pos))
        have h1 := ((hcpow.comp_ofReal).neg).div_const s
        convert h1 using 1
        have hexp : -s - 1 = -(1 + s) := by ring
        rw [hexp]
        field_simp [hs_ne]
      have hcont : ContinuousOn (fun x : ℝ ↦ (x : ℂ) ^ (-(1 + s)))
          (uIcc (n : ℝ) ((n + 1 : ℕ) : ℝ)) := by
        refine ContinuousOn.cpow_const continuous_ofReal.continuousOn fun x hx ↦ ?_
        rw [Set.uIcc_of_le hle] at hx
        exact Or.inl (by simp; linarith [hx.1])
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
      push_cast
      ring
    have hsum :
        (∑ n ∈ Finset.Ico 1 (N + 1),
          ∫ x in (n : ℝ)..((n + 1 : ℕ) : ℝ), (x : ℂ) ^ (-(1 + s))) =
        -(∑ n ∈ Finset.Ico 1 (N + 1),
          ((((n + 1 : ℕ) : ℂ) ^ (-s) / s) - ((n : ℂ) ^ (-s) / s))) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      rw [hstep n (Finset.mem_Ico.mp hn).1]
      ring
    rw [hsum, Finset.sum_Ico_sub (f := fun n : ℕ ↦ (n : ℂ) ^ (-s) / s) (by omega)]
    simp [one_div]
  have hsum_zeta : HasSum (fun n : ℕ ↦ 1 / (n : ℂ) ^ (1 + s)) (∑' n : ℕ, 1 / (n : ℂ) ^ (1 + s)) :=
    (Complex.summable_one_div_nat_cpow.mpr h1re).hasSum
  have htend_zeta : Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.Ico 1 (N + 1), 1 / (n : ℂ) ^ (1 + s))
      atTop (𝓝 (∑' n : ℕ, 1 / (n : ℂ) ^ (1 + s))) := by
    have h1 := hsum_zeta.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
    refine h1.congr fun N ↦ ?_
    dsimp only [Function.comp_apply]
    rw [← Finset.sum_range_add_sum_Ico _ (Nat.le_add_left 1 N)]
    have h0 : ∑ n ∈ Finset.range 1, 1 / (n : ℂ) ^ (1 + s) = 0 := by
      simp [Complex.zero_cpow (by intro h; have := congrArg Complex.re h; simp at this; linarith)]
    rw [h0, zero_add]
  have htend_tail : Tendsto (fun N : ℕ ↦ ((N + 1 : ℕ) : ℂ) ^ (-s) / s) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hnorm : ∀ N : ℕ, ‖((N + 1 : ℕ) : ℂ) ^ (-s) / s‖ =
        ((N + 1 : ℕ) : ℝ) ^ (-s.re) / ‖s‖ := by
      intro N
      rw [norm_div, ← Complex.ofReal_natCast,
        Complex.norm_cpow_eq_rpow_re_of_pos (by positivity)]
      simp
    simp_rw [hnorm]
    have hpow : Tendsto (fun N : ℕ ↦ ((N + 1 : ℕ) : ℝ) ^ (-s.re)) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop hs).comp
        (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
    simpa using hpow.div_const ‖s‖
  have htend_diff : Tendsto (fun N : ℕ ↦
      ‖∑ n ∈ Finset.Ico 1 (N + 1),
        (1 / (n : ℂ) ^ (1 + s) -
          ∫ x in (n : ℝ)..((n + 1 : ℕ) : ℝ), (x : ℂ) ^ (-(1 + s)))‖)
      atTop (𝓝 ‖(∑' n : ℕ, 1 / (n : ℂ) ^ (1 + s)) - s⁻¹‖) := by
    have hsub : Tendsto (fun N : ℕ ↦
        (∑ n ∈ Finset.Ico 1 (N + 1), 1 / (n : ℂ) ^ (1 + s)) -
          (s⁻¹ - ((N + 1 : ℕ) : ℂ) ^ (-s) / s))
        atTop (𝓝 ((∑' n : ℕ, 1 / (n : ℂ) ^ (1 + s)) - s⁻¹)) := by
      simpa using htend_zeta.sub (tendsto_const_nhds.sub htend_tail)
    refine hsub.norm.congr' ((eventually_ge_atTop 1).mono fun N hN ↦ ?_)
    dsimp only
    rw [Finset.sum_sub_distrib, htel_int N hN]
  have hle_N : ∀ᶠ N : ℕ in atTop,
      ‖∑ n ∈ Finset.Ico 1 (N + 1),
        (1 / (n : ℂ) ^ (1 + s) -
          ∫ x in (n : ℝ)..((n + 1 : ℕ) : ℝ), (x : ℂ) ^ (-(1 + s)))‖ ≤ ‖1 + s‖ := by
    filter_upwards [eventually_ge_atTop 1] with N hN
    calc
      ‖∑ n ∈ Finset.Ico 1 (N + 1),
          (1 / (n : ℂ) ^ (1 + s) -
            ∫ x in (n : ℝ)..((n + 1 : ℕ) : ℝ), (x : ℂ) ^ (-(1 + s)))‖
        ≤ ∑ n ∈ Finset.Ico 1 (N + 1),
            ‖1 / (n : ℂ) ^ (1 + s) -
              ∫ x in (n : ℝ)..((n + 1 : ℕ) : ℝ), (x : ℂ) ^ (-(1 + s))‖ :=
          norm_sum_le _ _
      _ ≤ ∑ n ∈ Finset.Ico 1 (N + 1),
            ‖1 + s‖ * ((n : ℝ)⁻¹ - ((n + 1 : ℕ) : ℝ)⁻¹) :=
          Finset.sum_le_sum fun n hn ↦ hterm_bound n (Finset.mem_Ico.mp hn).1
      _ = ‖1 + s‖ * ∑ n ∈ Finset.Ico 1 (N + 1), ((n : ℝ)⁻¹ - ((n + 1 : ℕ) : ℝ)⁻¹) := by
          rw [← Finset.mul_sum]
      _ = ‖1 + s‖ * (1 - ((N + 1 : ℕ) : ℝ)⁻¹) := by
          have htel : ∑ n ∈ Finset.Ico 1 (N + 1), ((n : ℝ)⁻¹ - ((n + 1 : ℕ) : ℝ)⁻¹) =
              -(∑ n ∈ Finset.Ico 1 (N + 1), (((n + 1 : ℕ) : ℝ)⁻¹ - (n : ℝ)⁻¹)) := by
            rw [← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun n _ ↦ by ring
          rw [htel, Finset.sum_Ico_sub (f := fun n : ℕ ↦ (n : ℝ)⁻¹) (by omega)]
          simp
      _ ≤ ‖1 + s‖ := by
          have hpos : (0 : ℝ) ≤ ((N + 1 : ℕ) : ℝ)⁻¹ := by positivity
          nlinarith [norm_nonneg (1 + s)]
  exact le_of_tendsto htend_diff hle_N

/-- Quantitative small-argument bound: if `0 < s.re` and `‖s‖ ≤ 1 / 4`, then
`‖s * riemannZeta (1 + s) - 1‖ ≤ 2 * ‖s‖` and `1 / 2 ≤ ‖s * riemannZeta (1 + s)‖`. -/
theorem norm_mul_riemannZeta_one_add_sub_one_le {s : ℂ} (hs : 0 < s.re) (hnorm : ‖s‖ ≤ 1 / 4) :
    ‖s * riemannZeta (1 + s) - 1‖ ≤ 2 * ‖s‖ := by
  have hs_ne : s ≠ 0 := by intro h; rw [h] at hs; simp at hs
  have h1 := norm_riemannZeta_one_add_sub_inv_le hs
  have hrew : s * riemannZeta (1 + s) - 1 = s * (riemannZeta (1 + s) - s⁻¹) := by
    rw [mul_sub, mul_inv_cancel₀ hs_ne]
  rw [hrew, norm_mul]
  have h1s : ‖1 + s‖ ≤ 2 := by
    calc ‖1 + s‖ ≤ ‖(1 : ℂ)‖ + ‖s‖ := norm_add_le _ _
      _ ≤ 1 + 1 / 4 := by rw [norm_one]; linarith
      _ ≤ 2 := by norm_num
  nlinarith [norm_nonneg s]

/-- Quantitative ratio bound: if `0 < z₁.re`, `0 < z₂.re`, and `‖z₁‖, ‖z₂‖ ≤ 1 / 8`, then
`‖riemannZeta (1 + z₁ + z₂) / (riemannZeta (1 + z₁) * riemannZeta (1 + z₂)) -
  (z₁ * z₂ / (z₁ + z₂))‖ ≤ 24 * (‖z₁‖ + ‖z₂‖) * ‖z₁ * z₂ / (z₁ + z₂)‖`. -/
theorem norm_riemannZeta_ratio_sub_le {z₁ z₂ : ℂ} (h1 : 0 < z₁.re) (h2 : 0 < z₂.re)
    (hn1 : ‖z₁‖ ≤ 1 / 8) (hn2 : ‖z₂‖ ≤ 1 / 8) :
    ‖riemannZeta (1 + z₁ + z₂) / (riemannZeta (1 + z₁) * riemannZeta (1 + z₂)) -
        z₁ * z₂ / (z₁ + z₂)‖ ≤
      24 * (‖z₁‖ + ‖z₂‖) * ‖z₁ * z₂ / (z₁ + z₂)‖ := by
  have hz1_ne : z₁ ≠ 0 := by intro h; rw [h] at h1; simp at h1
  have hz2_ne : z₂ ≠ 0 := by intro h; rw [h] at h2; simp at h2
  have h12_re : 0 < (z₁ + z₂).re := by simp only [Complex.add_re]; linarith
  have hz12_ne : z₁ + z₂ ≠ 0 := by intro h; rw [h] at h12_re; simp at h12_re
  have hn12 : ‖z₁ + z₂‖ ≤ 1 / 4 := by
    calc ‖z₁ + z₂‖ ≤ ‖z₁‖ + ‖z₂‖ := norm_add_le _ _
      _ ≤ 1 / 8 + 1 / 8 := add_le_add hn1 hn2
      _ = 1 / 4 := by norm_num
  set u₁ := z₁ * riemannZeta (1 + z₁)
  set u₂ := z₂ * riemannZeta (1 + z₂)
  set u₁₂ := (z₁ + z₂) * riemannZeta (1 + (z₁ + z₂))
  have hu1 : ‖u₁ - 1‖ ≤ 2 * ‖z₁‖ := norm_mul_riemannZeta_one_add_sub_one_le h1 (by linarith)
  have hu2 : ‖u₂ - 1‖ ≤ 2 * ‖z₂‖ := norm_mul_riemannZeta_one_add_sub_one_le h2 (by linarith)
  have hu12 : ‖u₁₂ - 1‖ ≤ 2 * ‖z₁ + z₂‖ := norm_mul_riemannZeta_one_add_sub_one_le h12_re hn12
  have hu1_ge : 1 / 2 ≤ ‖u₁‖ := by
    have htri := norm_sub_norm_le (1 : ℂ) u₁
    rw [norm_one, norm_sub_rev] at htri
    linarith
  have hu2_ge : 1 / 2 ≤ ‖u₂‖ := by
    have htri := norm_sub_norm_le (1 : ℂ) u₂
    rw [norm_one, norm_sub_rev] at htri
    linarith
  have hu1_le : ‖u₁‖ ≤ 2 := by
    have htri := norm_sub_norm_le u₁ (1 : ℂ)
    rw [norm_one] at htri
    linarith
  have hu1_ne : u₁ ≠ 0 := norm_pos_iff.mp (by linarith)
  have hu2_ne : u₂ ≠ 0 := norm_pos_iff.mp (by linarith)
  have hzeta1_ne : riemannZeta (1 + z₁) ≠ 0 := fun h ↦ hu1_ne (by simp [u₁, h])
  have hzeta2_ne : riemannZeta (1 + z₂) ≠ 0 := fun h ↦ hu2_ne (by simp [u₂, h])
  have hrew :
      riemannZeta (1 + z₁ + z₂) / (riemannZeta (1 + z₁) * riemannZeta (1 + z₂)) -
        z₁ * z₂ / (z₁ + z₂) =
      (u₁₂ / (u₁ * u₂) - 1) * (z₁ * z₂ / (z₁ + z₂)) := by
    have hadd : 1 + z₁ + z₂ = 1 + (z₁ + z₂) := by ring
    rw [hadd]
    simp only [u₁, u₂, u₁₂]
    field_simp [hz1_ne, hz2_ne, hz12_ne, hzeta1_ne, hzeta2_ne]
  rw [hrew, norm_mul]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  have hdiff : u₁₂ / (u₁ * u₂) - 1 =
      ((u₁₂ - 1) - (u₁ - 1) - u₁ * (u₂ - 1)) / (u₁ * u₂) := by
    field_simp [hu1_ne, hu2_ne]
    ring
  rw [hdiff, norm_div, norm_mul]
  have hnum : ‖(u₁₂ - 1) - (u₁ - 1) - u₁ * (u₂ - 1)‖ ≤ 6 * (‖z₁‖ + ‖z₂‖) := by
    calc
      ‖(u₁₂ - 1) - (u₁ - 1) - u₁ * (u₂ - 1)‖
        ≤ ‖(u₁₂ - 1) - (u₁ - 1)‖ + ‖u₁ * (u₂ - 1)‖ := norm_sub_le _ _
      _ ≤ ‖u₁₂ - 1‖ + ‖u₁ - 1‖ + ‖u₁‖ * ‖u₂ - 1‖ := by
          rw [norm_mul]; linarith [norm_sub_le (u₁₂ - 1) (u₁ - 1)]
      _ ≤ 2 * (‖z₁‖ + ‖z₂‖) + 2 * ‖z₁‖ + 2 * (2 * ‖z₂‖) := by
          have hadd_n : ‖z₁ + z₂‖ ≤ ‖z₁‖ + ‖z₂‖ := norm_add_le _ _
          nlinarith [norm_nonneg (u₂ - 1), norm_nonneg z₁, norm_nonneg z₂]
      _ ≤ 6 * (‖z₁‖ + ‖z₂‖) := by linarith [norm_nonneg z₁, norm_nonneg z₂]
  have hden : (1 / 4 : ℝ) ≤ ‖u₁‖ * ‖u₂‖ := by nlinarith
  calc
    ‖(u₁₂ - 1) - (u₁ - 1) - u₁ * (u₂ - 1)‖ / (‖u₁‖ * ‖u₂‖)
      ≤ (6 * (‖z₁‖ + ‖z₂‖)) / (1 / 4) :=
        div_le_div₀ (by positivity) hnum (by norm_num) hden
    _ = 24 * (‖z₁‖ + ‖z₂‖) := by ring

end Dynamics
