module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni

import Mathlib.NumberTheory.Harmonic.GammaDeriv

/-!
# Principal-Value Logarithmic Integral on `[0, 1)`

This module develops the logarithmic integral `Real.logIntegralPV u = ∫ t in (0 : ℝ)..u, (log t)⁻¹`
on the sub-unit interval `[0, 1)`, complementing `TauCeti.Real.logIntegral` (which uses lower
endpoint `2` to avoid the non-integrable singularity at `t = 1`). On `(0, 1)` the logarithm is
strictly negative and bounded away from `0` on `(0, u]` for every `u < 1`, so the integral from `0`
to `u` converges absolutely without a principal-value cutoff.

## Main declarations

- `Real.logIntegralPV`: the sub-unit logarithmic integral `∫ t in (0 : ℝ)..u, (Real.log t)⁻¹`,
  together with `Real.logIntegralPV_def`, `Real.logIntegralPV_zero`,
  `Real.logIntegralPV_neg_of_mem_Ioo`, `Real.logIntegralPV_nonpos_of_mem_Ico`, and
  `Real.intervalIntegrable_inv_log_zero_left`.
- `Real.integrableOn_rpow_sub_div_Ici`, `Real.integral_rpow_sub_div_Ici`,
  `Real.integrableOn_rpow_half_sub_div_Ici`, `Real.integral_rpow_half_sub_div_Ici`: horizontal
  ray change-of-variables identities
  `∫ y in Set.Ici σ₀, x ^ (c - y) / (c - y) = Real.logIntegralPV (x ^ (c - σ₀))` for `1 < x` and
  `c < σ₀`, specialized at `c = 1 / 2`.
- `Real.integrableOn_exp_neg_div_Ioi`, `Real.logIntegralPV_exp_neg`,
  `Real.logIntegralPV_eq_neg_integral_exp_neg_div`: exponential integral representation
  `Real.logIntegralPV (Real.exp (-a)) = -∫ s in Set.Ioi a, Real.exp (-s) / s` for `0 < a`.
- `Real.summable_pow_div_factorial_mul`,
  `Real.logIntegralPV_eq_eulerMascheroniConstant_add_log_add_tsum`,
  `Real.abs_logIntegralPV_sub_eulerMascheroniConstant_sub_log_le`: the Hardy–Finch power series
  expansion `Real.logIntegralPV u = γ + log |log u| + ∑' n, (log u)^(n+1) / ((n+1)! * (n+1))`
  on `(0, 1)` and explicit tail bound `|log u| * exp |log u|`.
- `Real.isBigO_logIntegralPV_sub_nhdsLT_one`, `Real.tendsto_logIntegralPV_sub_nhdsLT_one`,
  `Real.isBigO_logIntegralPV_rpow_neg_inv_sub`, `Real.tendsto_logIntegralPV_rpow_neg_inv_sub`:
  asymptotic expansion as `u → 1⁻` and along `u = x ^ (-(1 / x))` as `x → ∞`.
-/

@[expose] public section

open Asymptotics Filter MeasureTheory Set
open scoped Topology

namespace Real

/-! ### Definition and basic integrability on `[0, 1)` -/

/-- The logarithmic integral from `0` to `u`, defined as `∫ t in (0 : ℝ)..u, (Real.log t)⁻¹`.

For `0 ≤ u < 1`, the integrand `(Real.log t)⁻¹` is bounded and strictly negative on `(0, u]`, so
the integral converges absolutely without crossing the singularity at `t = 1`. -/
noncomputable def logIntegralPV (u : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..u, (Real.log t)⁻¹

/-- Defining equation of `Real.logIntegralPV`. -/
theorem logIntegralPV_def (u : ℝ) :
    logIntegralPV u = ∫ t in (0 : ℝ)..u, (Real.log t)⁻¹ :=
  rfl

@[simp]
theorem logIntegralPV_zero : logIntegralPV 0 = 0 := by
  rw [logIntegralPV_def, intervalIntegral.integral_same]

/-- On `(0, u]` with `0 ≤ u < 1`, the reciprocal logarithm `(Real.log t)⁻¹` is bounded in norm by
`(-Real.log u)⁻¹`, hence interval integrable on `[0, u]`. -/
theorem intervalIntegrable_inv_log_zero_left {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    IntervalIntegrable (fun t : ℝ ↦ (Real.log t)⁻¹) volume 0 u := by
  rcases hu0.eq_or_lt with rfl | hpos
  · exact IntervalIntegrable.refl
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hpos.le]
  have hlogu_neg : Real.log u < 0 := Real.log_neg hpos hu1
  have hneg_pos : 0 < -Real.log u := neg_pos.mpr hlogu_neg
  refine IntegrableOn.of_bound measure_Ioc_lt_top
    (Real.measurable_log.inv.aestronglyMeasurable) (-Real.log u)⁻¹ ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  have ht_pos : 0 < t := ht.1
  have ht_le : t ≤ u := ht.2
  have hlogt_le : Real.log t ≤ Real.log u := Real.log_le_log ht_pos ht_le
  have hlogt_neg : Real.log t < 0 := lt_of_le_of_lt hlogt_le hlogu_neg
  rw [Real.norm_eq_abs, abs_inv, abs_of_neg hlogt_neg]
  exact inv_anti₀ hneg_pos (neg_le_neg hlogt_le)

/-- For `u ∈ (0, 1)`, the logarithmic integral `Real.logIntegralPV u` is strictly negative. -/
theorem logIntegralPV_neg_of_mem_Ioo {u : ℝ} (hu : u ∈ Ioo 0 1) :
    logIntegralPV u < 0 := by
  rw [logIntegralPV_def, intervalIntegral.integral_of_le hu.1.le]
  have hint : IntegrableOn (fun t : ℝ ↦ (Real.log t)⁻¹) (Ioc 0 u) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hu.1.le).mp
      (intervalIntegrable_inv_log_zero_left hu.1.le hu.2)
  have hpos : 0 < ∫ t in Ioc 0 u, -(Real.log t)⁻¹ := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae]
    · have hsub : Ioc 0 u ⊆ Function.support (fun t : ℝ ↦ -(Real.log t)⁻¹) := by
        intro t ht
        rw [Function.mem_support]
        exact (neg_pos.mpr (inv_lt_zero.mpr (Real.log_neg ht.1 (ht.2.trans_lt hu.2)))).ne'
      rw [inter_eq_right.mpr hsub, Real.volume_Ioc]
      exact ENNReal.ofReal_pos.mpr (by linarith [hu.1])
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      exact le_of_lt (neg_pos.mpr (inv_lt_zero.mpr (Real.log_neg ht.1 (ht.2.trans_lt hu.2))))
    · exact hint.neg
  rw [integral_neg] at hpos
  linarith

/-- For `u ∈ [0, 1)`, the logarithmic integral `Real.logIntegralPV u` is nonpositive. -/
theorem logIntegralPV_nonpos_of_mem_Ico {u : ℝ} (hu : u ∈ Ico 0 1) :
    logIntegralPV u ≤ 0 := by
  rcases hu.1.eq_or_lt with rfl | hpos
  · simp
  · exact (logIntegralPV_neg_of_mem_Ioo ⟨hpos, hu.2⟩).le

/-! ### Horizontal ray substitution and exponential integral representation -/

private lemma image_rpow_sub_Ioi {x c σ₀ : ℝ} (hx : 1 < x) :
    (fun y : ℝ ↦ x ^ (c - y)) '' Ioi σ₀ = Ioo 0 (x ^ (c - σ₀)) := by
  have hx0 : 0 < x := zero_lt_one.trans hx
  have hlogx : 0 < Real.log x := Real.log_pos hx
  ext t
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine ⟨Real.rpow_pos_of_pos hx0 _, ?_⟩
    exact Real.rpow_lt_rpow_of_exponent_lt hx (sub_lt_sub_left hy c)
  · rintro ⟨ht0, ht1⟩
    refine ⟨c - Real.log t / Real.log x, ?_, ?_⟩
    · rw [mem_Ioi]
      have hlogt : Real.log t < (c - σ₀) * Real.log x := by
        have := Real.log_lt_log ht0 ht1
        rwa [Real.log_rpow hx0] at this
      have hdiv : Real.log t / Real.log x < c - σ₀ := (div_lt_iff₀ hlogx).mpr hlogt
      linarith
    · dsimp only
      rw [sub_sub_cancel, Real.rpow_def_of_pos hx0, mul_div_cancel₀ _ hlogx.ne', Real.exp_log ht0]

private lemma hasDerivAt_rpow_sub {x c y : ℝ} (hx : 0 < x) :
    HasDerivAt (fun z : ℝ ↦ x ^ (c - z)) (-(Real.log x * x ^ (c - y))) y := by
  have h1 : HasDerivAt (fun z : ℝ ↦ c - z) (-1) y := by
    simpa using (hasDerivAt_id y).const_sub c
  have h2 := h1.const_rpow hx
  refine h2.congr_deriv ?_
  ring

private lemma injOn_rpow_sub {x c : ℝ} (hx : 1 < x) (s : Set ℝ) :
    InjOn (fun y : ℝ ↦ x ^ (c - y)) s := by
  have hx0 : 0 < x := zero_lt_one.trans hx
  have hlogx : Real.log x ≠ 0 := (Real.log_pos hx).ne'
  intro y₁ _ y₂ _ h
  have hlog := congrArg Real.log h
  rw [Real.log_rpow hx0, Real.log_rpow hx0] at hlog
  have hsub : c - y₁ = c - y₂ := mul_right_cancel₀ hlogx hlog
  linarith

private lemma abs_deriv_smul_inv_log_rpow_sub {x c y : ℝ} (hx : 1 < x) (hcy : c < y) :
    |-(Real.log x * x ^ (c - y))| • (Real.log (x ^ (c - y)))⁻¹ = x ^ (c - y) / (c - y) := by
  have hx0 : 0 < x := zero_lt_one.trans hx
  have hlogx : 0 < Real.log x := Real.log_pos hx
  have hrpow_pos : 0 < x ^ (c - y) := Real.rpow_pos_of_pos hx0 _
  have hsub_ne : c - y ≠ 0 := (sub_neg.mpr hcy).ne
  have hlogx_ne : Real.log x ≠ 0 := hlogx.ne'
  rw [abs_neg, abs_of_pos (mul_pos hlogx hrpow_pos), smul_eq_mul, Real.log_rpow hx0]
  field_simp

/-- For `1 < x` and `c < σ₀`, the integrand `y ↦ x ^ (c - y) / (c - y)` is integrable on
`Set.Ici σ₀`. -/
theorem integrableOn_rpow_sub_div_Ici {x c σ₀ : ℝ} (hx : 1 < x) (hσ : c < σ₀) :
    IntegrableOn (fun y : ℝ ↦ x ^ (c - y) / (c - y)) (Ici σ₀) := by
  rw [integrableOn_Ici_iff_integrableOn_Ioi]
  have hx0 : 0 < x := zero_lt_one.trans hx
  have hu0 : 0 < x ^ (c - σ₀) := Real.rpow_pos_of_pos hx0 _
  have hu1 : x ^ (c - σ₀) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hx (sub_neg.mpr hσ)
  have hint_Ioo : IntegrableOn (fun t : ℝ ↦ (Real.log t)⁻¹) (Ioo 0 (x ^ (c - σ₀))) := by
    rw [← integrableOn_Ioc_iff_integrableOn_Ioo]
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hu0.le).mp
      (intervalIntegrable_inv_log_zero_left hu0.le hu1)
  rw [← image_rpow_sub_Ioi (c := c) (σ₀ := σ₀) hx] at hint_Ioo
  have hiff := integrableOn_image_iff_integrableOn_abs_deriv_smul
    (s := Ioi σ₀) (f := fun y : ℝ ↦ x ^ (c - y))
    (f' := fun y : ℝ ↦ -(Real.log x * x ^ (c - y)))
    (g := fun t : ℝ ↦ (Real.log t)⁻¹)
    measurableSet_Ioi
    (fun y _ ↦ (hasDerivAt_rpow_sub hx0).hasDerivWithinAt)
    (injOn_rpow_sub hx _)
  have hint := hiff.mp hint_Ioo
  exact hint.congr_fun (fun y hy ↦ abs_deriv_smul_inv_log_rpow_sub hx (hσ.trans hy))
    measurableSet_Ioi

/-- Horizontal ray substitution with general center `c`: for `1 < x` and `c < σ₀`,
`∫ y in Set.Ici σ₀, x ^ (c - y) / (c - y) = Real.logIntegralPV (x ^ (c - σ₀))`. -/
theorem integral_rpow_sub_div_Ici {x c σ₀ : ℝ} (hx : 1 < x) (hσ : c < σ₀) :
    ∫ y in Ici σ₀, x ^ (c - y) / (c - y) = logIntegralPV (x ^ (c - σ₀)) := by
  have hx0 : 0 < x := zero_lt_one.trans hx
  have hu0 : 0 < x ^ (c - σ₀) := Real.rpow_pos_of_pos hx0 _
  rw [integral_Ici_eq_integral_Ioi, logIntegralPV_def, intervalIntegral.integral_of_le hu0.le,
    integral_Ioc_eq_integral_Ioo, ← image_rpow_sub_Ioi (c := c) (σ₀ := σ₀) hx]
  have hchg := integral_image_eq_integral_abs_deriv_smul
    (s := Ioi σ₀) (f := fun y : ℝ ↦ x ^ (c - y))
    (f' := fun y : ℝ ↦ -(Real.log x * x ^ (c - y)))
    measurableSet_Ioi
    (fun y _ ↦ (hasDerivAt_rpow_sub hx0).hasDerivWithinAt)
    (injOn_rpow_sub hx _)
    (fun t : ℝ ↦ (Real.log t)⁻¹)
  rw [hchg]
  refine setIntegral_congr_fun measurableSet_Ioi fun y hy ↦ ?_
  exact (abs_deriv_smul_inv_log_rpow_sub hx (hσ.trans hy)).symm

/-- For `1 < x` and `1 / 2 < σ₀`, the integrand `y ↦ x ^ (1 / 2 - y) / (1 / 2 - y)` is
integrable on `Set.Ici σ₀`. -/
theorem integrableOn_rpow_half_sub_div_Ici {x σ₀ : ℝ} (hx : 1 < x) (hσ : 1 / 2 < σ₀) :
    IntegrableOn (fun y : ℝ ↦ x ^ (1 / 2 - y) / (1 / 2 - y)) (Ici σ₀) :=
  integrableOn_rpow_sub_div_Ici hx hσ

/-- Horizontal ray substitution centered at `1 / 2`: for `1 < x` and `1 / 2 < σ₀`,
`∫ y in Set.Ici σ₀, x ^ (1 / 2 - y) / (1 / 2 - y) = Real.logIntegralPV (x ^ (1 / 2 - σ₀))`. -/
theorem integral_rpow_half_sub_div_Ici {x σ₀ : ℝ} (hx : 1 < x) (hσ : 1 / 2 < σ₀) :
    ∫ y in Ici σ₀, x ^ (1 / 2 - y) / (1 / 2 - y) = logIntegralPV (x ^ (1 / 2 - σ₀)) :=
  integral_rpow_sub_div_Ici hx hσ

/-- For every `a > 0`, the exponential integral integrand `s ↦ Real.exp (-s) / s` is integrable on
`Set.Ioi a`. -/
theorem integrableOn_exp_neg_div_Ioi {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun s : ℝ ↦ Real.exp (-s) / s) (Ioi a) := by
  have he : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr one_pos
  have hint := ((integrableOn_Ici_iff_integrableOn_Ioi).mp
    (integrableOn_rpow_sub_div_Ici (c := 0) he ha)).neg
  refine hint.congr_fun (fun s _ ↦ ?_) measurableSet_Ioi
  simp [Real.exp_one_rpow, div_neg]

/-- Exponential integral representation: for `a > 0`,
`Real.logIntegralPV (Real.exp (-a)) = -∫ s in Set.Ioi a, Real.exp (-s) / s`. -/
theorem logIntegralPV_exp_neg {a : ℝ} (ha : 0 < a) :
    logIntegralPV (Real.exp (-a)) = -∫ s in Ioi a, Real.exp (-s) / s := by
  have he : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr one_pos
  have h := integral_rpow_sub_div_Ici (c := 0) he ha
  rw [integral_Ici_eq_integral_Ioi] at h
  have hrhs : (Real.exp 1) ^ ((0 : ℝ) - a) = Real.exp (-a) := by
    rw [zero_sub, Real.exp_one_rpow]
  rw [hrhs] at h
  rw [← h, ← integral_neg]
  refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
  simp [Real.exp_one_rpow, div_neg]

/-- For `u ∈ (0, 1)`, `Real.logIntegralPV u = -∫ s in Set.Ioi (-Real.log u), Real.exp (-s) / s`. -/
theorem logIntegralPV_eq_neg_integral_exp_neg_div {u : ℝ} (hu : u ∈ Ioo 0 1) :
    logIntegralPV u = -∫ s in Ioi (-Real.log u), Real.exp (-s) / s := by
  have ha : 0 < -Real.log u := neg_pos.mpr (Real.log_neg hu.1 hu.2)
  have hexp : Real.exp (-(-Real.log u)) = u := by
    rw [neg_neg, Real.exp_log hu.1]
  simpa only [hexp] using logIntegralPV_exp_neg ha

/-! ### Power series expansion on `(0, 1)` -/

private lemma norm_pow_div_factorial_mul_le (z : ℝ) (n : ℕ) :
    ‖z ^ (n + 1) / (((n + 1).factorial : ℝ) * (n + 1))‖ ≤
      |z| * (|z| ^ n / (n.factorial : ℝ)) := by
  rw [Real.norm_eq_abs, abs_div, abs_pow, abs_of_pos (by positivity : (0 : ℝ) <
    ((n + 1).factorial : ℝ) * (n + 1)), pow_succ', mul_div_assoc]
  gcongr
  have h1 : (n.factorial : ℝ) ≤ ((n + 1).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_le (Nat.le_succ n)
  have h2 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith
  nlinarith [Nat.cast_nonneg (α := ℝ) n.factorial]

/-- For every real `z`, the series `∑' n, z ^ (n + 1) / ((n + 1)! * (n + 1))` converges. -/
theorem summable_pow_div_factorial_mul (z : ℝ) :
    Summable fun n : ℕ ↦ z ^ (n + 1) / (((n + 1).factorial : ℝ) * (n + 1)) :=
  ((Real.summable_pow_div_factorial |z|).mul_left |z|).of_norm_bounded
    (norm_pow_div_factorial_mul_le z)

private lemma integrableOn_log_mul_exp_neg_Ioi :
    IntegrableOn (fun s : ℝ ↦ Real.log s * Real.exp (-s)) (Ioi 0) := by
  refine Integrable.mono'
    (g := fun s : ℝ ↦ (2 * s ^ (-(1 / 2 : ℝ)) + s) * Real.exp (-s)) ?_ ?_ ?_
  · simp only [add_mul, mul_assoc]
    refine (Integrable.const_mul ?_ _).add ?_
    · simpa [IntegrableOn] using integrableOn_rpow_mul_exp_neg_mul_rpow
        (by norm_num : -1 < -(1 / 2 : ℝ)) one_pos one_pos
    · simpa [IntegrableOn] using integrableOn_rpow_mul_exp_neg_mul_rpow
        (by norm_num : -1 < (1 : ℝ)) one_pos one_pos
  · exact (Real.measurable_log.mul (Real.measurable_exp.comp measurable_neg)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    gcongr
    rw [abs_le]
    constructor
    · have h1 := Real.neg_rpow_div_le_log hs.le one_half_pos
      have h2 : -s ^ (-(1 / 2 : ℝ)) / (1 / 2) = -(2 * s ^ (-(1 / 2 : ℝ))) := by ring
      rw [h2] at h1
      linarith
    · linarith [Real.log_le_self hs.le, Real.rpow_nonneg hs.le (-(1 / 2 : ℝ))]

private lemma integrableOn_exp_neg_sub_one_div_Ioc (a : ℝ) :
    IntegrableOn (fun s : ℝ ↦ (Real.exp (-s) - 1) / s) (Ioc 0 a) := by
  refine IntegrableOn.of_bound measure_Ioc_lt_top
    (((Real.measurable_exp.comp measurable_neg).sub measurable_const).div
      measurable_id).aestronglyMeasurable 1 ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  have hs0 : 0 < s := hs.1
  have hle1 : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hs0.le)
  have hge : 1 - s ≤ Real.exp (-s) := by linarith [Real.add_one_le_exp (-s)]
  rw [Real.norm_eq_abs, abs_div, abs_of_pos hs0, abs_of_nonpos (sub_nonpos.mpr hle1),
    div_le_one hs0]
  linarith

private lemma tendsto_log_mul_exp_neg_sub_one_nhdsGT_zero :
    Tendsto (fun s : ℝ ↦ Real.log s * (Real.exp (-s) - 1)) (𝓝[>] 0) (𝓝 0) := by
  have h1 : Tendsto (fun s : ℝ ↦ Real.log s * s) (𝓝[>] 0) (𝓝 0) := by
    simpa [Real.rpow_one] using _root_.tendsto_log_mul_rpow_nhdsGT_zero one_pos
  have hderiv : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-1) 0 := by
    simpa using (hasDerivAt_neg (0 : ℝ)).exp
  have h2 : Tendsto (fun s : ℝ ↦ (Real.exp (-s) - 1) / s) (𝓝[>] 0) (𝓝 (-1)) := by
    have hs := hasDerivAt_iff_tendsto_slope_zero.mp hderiv
    have hsub : Ioi (0 : ℝ) ⊆ ({0} : Set ℝ)ᶜ := fun s (hs : 0 < s) ↦
      Set.mem_compl_singleton_iff.mpr hs.ne'
    refine (hs.mono_left (nhdsWithin_mono 0 hsub)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s _
    simp [smul_eq_mul, div_eq_inv_mul]
  refine ((h1.mul h2).congr' ?_).trans (by simp)
  filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
  field_simp

private lemma tendsto_log_mul_exp_neg_atTop :
    Tendsto (fun s : ℝ ↦ Real.log s * Real.exp (-s)) atTop (𝓝 0) := by
  refine squeeze_zero' (g := fun s : ℝ ↦ s * Real.exp (-s)) ?_ ?_ ?_
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with s hs
    exact mul_nonneg (Real.log_nonneg hs) (Real.exp_pos _).le
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with s hs
    exact mul_le_mul_of_nonneg_right (Real.log_le_self (by linarith)) (Real.exp_pos _).le
  · simpa [pow_one] using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1

private lemma integral_exp_neg_div_Ioi_eq {a : ℝ} (ha : 0 < a) :
    -∫ s in Ioi a, Real.exp (-s) / s =
      Real.eulerMascheroniConstant + Real.log a + ∫ s in Ioc 0 a, (Real.exp (-s) - 1) / s := by
  have hint_log : IntegrableOn (fun s : ℝ ↦ Real.log s * Real.exp (-s)) (Ioi 0) :=
    integrableOn_log_mul_exp_neg_Ioi
  have hint_log_Ioc : IntegrableOn (fun s : ℝ ↦ Real.log s * Real.exp (-s)) (Ioc 0 a) :=
    hint_log.mono_set Ioc_subset_Ioi_self
  have hint_log_Ioi : IntegrableOn (fun s : ℝ ↦ Real.log s * Real.exp (-s)) (Ioi a) :=
    hint_log.mono_set (Ioi_subset_Ioi ha.le)
  have hint_sub : IntegrableOn (fun s : ℝ ↦ (Real.exp (-s) - 1) / s) (Ioc 0 a) :=
    integrableOn_exp_neg_sub_one_div_Ioc a
  have hint_exp : IntegrableOn (fun s : ℝ ↦ Real.exp (-s) / s) (Ioi a) :=
    integrableOn_exp_neg_div_Ioi ha
  have h1 : (∫ s in Ioc 0 a, (Real.exp (-s) - 1) / s) -
      ∫ s in Ioc 0 a, Real.log s * Real.exp (-s) = Real.log a * (Real.exp (-a) - 1) := by
    have hderiv : ∀ s ∈ Ioo 0 a,
        HasDerivAt (fun t : ℝ ↦ Real.log t * (Real.exp (-t) - 1))
          ((Real.exp (-s) - 1) / s - Real.log s * Real.exp (-s)) s := by
      intro s hs
      have hd1 : HasDerivAt Real.log s⁻¹ s := Real.hasDerivAt_log hs.1.ne'
      have hd2 : HasDerivAt (fun t : ℝ ↦ Real.exp (-t) - 1) (-Real.exp (-s)) s := by
        simpa using ((hasDerivAt_neg s).exp).sub_const 1
      refine (hd1.mul hd2).congr_deriv ?_
      ring
    have hint_diff : IntervalIntegrable
        (fun s : ℝ ↦ (Real.exp (-s) - 1) / s - Real.log s * Real.exp (-s)) volume 0 a :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le ha.le).mpr (hint_sub.sub hint_log_Ioc)
    have hcont_at : ContinuousAt (fun s : ℝ ↦ Real.log s * (Real.exp (-s) - 1)) a :=
      (Real.continuousAt_log ha.ne').mul
        (((Real.continuous_exp.comp continuous_neg).sub continuous_const).continuousAt)
    have hcont_a : Tendsto (fun s : ℝ ↦ Real.log s * (Real.exp (-s) - 1))
        (𝓝[<] a) (𝓝 (Real.log a * (Real.exp (-a) - 1))) :=
      hcont_at.tendsto.mono_left nhdsWithin_le_nhds
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto ha hderiv hint_diff
      tendsto_log_mul_exp_neg_sub_one_nhdsGT_zero hcont_a
    rw [intervalIntegral.integral_of_le ha.le, integral_sub hint_sub hint_log_Ioc, sub_zero] at hftc
    exact hftc
  have h2 : (∫ s in Ioi a, Real.exp (-s) / s) -
      ∫ s in Ioi a, Real.log s * Real.exp (-s) = -(Real.log a * Real.exp (-a)) := by
    have hderiv : ∀ s ∈ Ici a,
        HasDerivAt (fun t : ℝ ↦ Real.log t * Real.exp (-t))
          (Real.exp (-s) / s - Real.log s * Real.exp (-s)) s := by
      intro s hs
      have hs0 : 0 < s := ha.trans_le hs
      have hd1 : HasDerivAt Real.log s⁻¹ s := Real.hasDerivAt_log hs0.ne'
      have hd2 : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (-Real.exp (-s)) s := by
        simpa using (hasDerivAt_neg s).exp
      refine (hd1.mul hd2).congr_deriv ?_
      ring
    have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv (hint_exp.sub hint_log_Ioi)
      tendsto_log_mul_exp_neg_atTop
    rw [integral_sub hint_exp hint_log_Ioi, zero_sub] at hftc
    exact hftc
  have hunion : Ioc 0 a ∪ Ioi a = Ioi 0 := Ioc_union_Ioi_eq_Ioi ha.le
  have hdisj : Disjoint (Ioc 0 a) (Ioi a) := Ioc_disjoint_Ioi_same
  have hsplit : ∫ s in Ioi 0, Real.log s * Real.exp (-s) =
      (∫ s in Ioc 0 a, Real.log s * Real.exp (-s)) +
        ∫ s in Ioi a, Real.log s * Real.exp (-s) := by
    rw [← hunion, setIntegral_union hdisj measurableSet_Ioi hint_log_Ioc hint_log_Ioi]
  have hγ : Real.eulerMascheroniConstant = -∫ s in Ioi 0, Real.log s * Real.exp (-s) :=
    Real.eulerMascheroniConstant_eq_neg_integral_log
  linarith

private lemma exp_neg_sub_one_div_eq_tsum {s : ℝ} (hs : s ≠ 0) :
    (Real.exp (-s) - 1) / s =
      ∑' n : ℕ, (-1 : ℝ) ^ (n + 1) * s ^ n / ((n + 1).factorial : ℝ) := by
  have hexp : Real.exp (-s) = ∑' k : ℕ, (-s) ^ k / (k.factorial : ℝ) := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  have hsum : Summable fun k : ℕ ↦ (-s) ^ k / (k.factorial : ℝ) :=
    Real.summable_pow_div_factorial (-s)
  rw [hsum.tsum_eq_zero_add] at hexp
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one] at hexp
  have hsub : Real.exp (-s) - 1 = ∑' n : ℕ, (-s) ^ (n + 1) / ((n + 1).factorial : ℝ) := by
    linarith
  rw [hsub, ← tsum_div_const]
  refine tsum_congr fun n ↦ ?_
  rw [neg_eq_neg_one_mul, mul_pow, pow_succ]
  field_simp
  ring

private lemma integral_exp_neg_sub_one_div_Ioc {a : ℝ} (ha : 0 < a) :
    ∫ s in Ioc 0 a, (Real.exp (-s) - 1) / s =
      ∑' n : ℕ, (-a) ^ (n + 1) / (((n + 1).factorial : ℝ) * (n + 1)) := by
  let F : ℕ → ℝ → ℝ := fun n s ↦ (-1 : ℝ) ^ (n + 1) * s ^ n / ((n + 1).factorial : ℝ)
  have hF_int : ∀ n : ℕ, Integrable (F n) (volume.restrict (Ioc 0 a)) := fun n ↦ by
    have hcont : Continuous (F n) := by
      dsimp only [F]
      fun_prop
    exact hcont.integrableOn_Ioc
  have hF_norm : ∀ n : ℕ, ∫ s in Ioc 0 a, ‖F n s‖ =
      a ^ (n + 1) / (((n + 1).factorial : ℝ) * (n + 1)) := fun n ↦ by
    have heq : ∫ s in Ioc 0 a, ‖F n s‖ =
        ∫ s in Ioc 0 a, s ^ n / ((n + 1).factorial : ℝ) := by
      refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
      dsimp only [F]
      rw [Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_pos (pow_pos hs.1 n), abs_of_pos (Nat.cast_pos.mpr (Nat.factorial_pos _))]
    rw [heq, ← intervalIntegral.integral_of_le ha.le, intervalIntegral.integral_div,
      integral_pow, zero_pow (Nat.succ_ne_zero n), sub_zero, div_div, mul_comm]
  have hF_sum : Summable fun n : ℕ ↦ ∫ s in Ioc 0 a, ‖F n s‖ := by
    simp_rw [hF_norm]
    exact summable_pow_div_factorial_mul a
  have htsum := integral_tsum_of_summable_integral_norm hF_int hF_sum
  have hcongr : ∫ s in Ioc 0 a, (Real.exp (-s) - 1) / s = ∫ s in Ioc 0 a, ∑' n : ℕ, F n s := by
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
    exact exp_neg_sub_one_div_eq_tsum hs.1.ne'
  rw [hcongr, ← htsum]
  refine tsum_congr fun n ↦ ?_
  dsimp only [F]
  rw [← intervalIntegral.integral_of_le ha.le, intervalIntegral.integral_div,
    intervalIntegral.integral_const_mul, integral_pow, zero_pow (Nat.succ_ne_zero n), sub_zero]
  rw [neg_eq_neg_one_mul, mul_pow]
  field_simp
  ring

/-- **Hardy–Finch power series expansion of `Real.logIntegralPV` on `(0, 1)`**:
for every `u ∈ (0, 1)`,
`Real.logIntegralPV u = Real.eulerMascheroniConstant + Real.log |Real.log u| +`
`∑' n, (Real.log u) ^ (n + 1) / ((n + 1)! * (n + 1))`. -/
theorem logIntegralPV_eq_eulerMascheroniConstant_add_log_add_tsum {u : ℝ} (hu : u ∈ Ioo 0 1) :
    logIntegralPV u =
      Real.eulerMascheroniConstant + Real.log |Real.log u| +
        ∑' n : ℕ, (Real.log u) ^ (n + 1) / (((n + 1).factorial : ℝ) * (n + 1)) := by
  have hlogu_neg : Real.log u < 0 := Real.log_neg hu.1 hu.2
  set a : ℝ := -Real.log u
  have ha : 0 < a := neg_pos.mpr hlogu_neg
  have habs : |Real.log u| = a := abs_of_neg hlogu_neg
  have hneg : -a = Real.log u := neg_neg (Real.log u)
  rw [logIntegralPV_eq_neg_integral_exp_neg_div hu, integral_exp_neg_div_Ioi_eq ha,
    integral_exp_neg_sub_one_div_Ioc ha, habs, hneg]

/-- Explicit tail bound for the Hardy–Finch power series on `(0, 1)`:
`|Real.logIntegralPV u - (Real.eulerMascheroniConstant + Real.log |Real.log u|)| ≤`
`|Real.log u| * Real.exp |Real.log u|`. -/
theorem abs_logIntegralPV_sub_eulerMascheroniConstant_sub_log_le {u : ℝ} (hu : u ∈ Ioo 0 1) :
    |logIntegralPV u - (Real.eulerMascheroniConstant + Real.log |Real.log u|)| ≤
      |Real.log u| * Real.exp |Real.log u| := by
  rw [logIntegralPV_eq_eulerMascheroniConstant_add_log_add_tsum hu, add_sub_cancel_left]
  set z : ℝ := Real.log u
  have hdom_sum : Summable fun n : ℕ ↦ |z| * (|z| ^ n / (n.factorial : ℝ)) :=
    (Real.summable_pow_div_factorial |z|).mul_left |z|
  have hsum : Summable fun n : ℕ ↦ ‖z ^ (n + 1) / (((n + 1).factorial : ℝ) * (n + 1))‖ :=
    hdom_sum.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (norm_pow_div_factorial_mul_le z)
  have hle : ‖∑' n : ℕ, z ^ (n + 1) / (((n + 1).factorial : ℝ) * (n + 1))‖ ≤
      ∑' n : ℕ, ‖z ^ (n + 1) / (((n + 1).factorial : ℝ) * (n + 1))‖ :=
    norm_tsum_le_tsum_norm hsum
  rw [Real.norm_eq_abs] at hle
  refine hle.trans ?_
  calc ∑' n : ℕ, ‖z ^ (n + 1) / (((n + 1).factorial : ℝ) * (n + 1))‖
      ≤ ∑' n : ℕ, |z| * (|z| ^ n / (n.factorial : ℝ)) :=
        hsum.tsum_le_tsum (norm_pow_div_factorial_mul_le z) hdom_sum
    _ = |z| * ∑' n : ℕ, |z| ^ n / (n.factorial : ℝ) := tsum_mul_left
    _ = |z| * Real.exp |z| := by rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]

/-! ### Asymptotics as `u → 1⁻` and at `u = x ^ (-(1 / x))` -/

/-- As `u → 1⁻`, `Real.logIntegralPV u - (γ + log |log u|) = O(log u)`. -/
theorem isBigO_logIntegralPV_sub_nhdsLT_one :
    (fun u : ℝ ↦ logIntegralPV u - (Real.eulerMascheroniConstant + Real.log |Real.log u|))
      =O[𝓝[<] 1] fun u : ℝ ↦ Real.log u := by
  refine IsBigO.of_bound 2 ?_
  have hmem : Ioo (Real.exp (-1 / 2)) 1 ∈ 𝓝[<] (1 : ℝ) :=
    Ioo_mem_nhdsLT (Real.exp_lt_one_iff.mpr (by norm_num))
  filter_upwards [hmem] with u hu
  have hu0 : 0 < u := (Real.exp_pos _).trans hu.1
  have hlogu_neg : Real.log u < 0 := Real.log_neg hu0 hu.2
  have hlog_gt : -1 / 2 < Real.log u := by
    have := Real.log_lt_log (Real.exp_pos _) hu.1
    rwa [Real.log_exp] at this
  have habs_le : |Real.log u| ≤ 1 / 2 := by
    rw [abs_of_neg hlogu_neg]
    linarith
  have hexp_le : Real.exp |Real.log u| ≤ 2 := by
    calc Real.exp |Real.log u|
        ≤ Real.exp (1 / 2) := Real.exp_le_exp.mpr habs_le
      _ ≤ 2 := by
        have hsq : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by
          rw [← Real.exp_nat_mul]
          norm_num
        have he1 : Real.exp 1 < 4 := by linarith [Real.exp_one_lt_d9]
        nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  rw [Real.norm_eq_abs, Real.norm_eq_abs]
  calc |logIntegralPV u - (Real.eulerMascheroniConstant + Real.log |Real.log u|)|
      ≤ |Real.log u| * Real.exp |Real.log u| :=
        abs_logIntegralPV_sub_eulerMascheroniConstant_sub_log_le ⟨hu0, hu.2⟩
    _ ≤ |Real.log u| * 2 := by gcongr
    _ = 2 * |Real.log u| := mul_comm _ _

/-- As `u → 1⁻`, `Real.logIntegralPV u - (γ + log |log u|) → 0`. -/
theorem tendsto_logIntegralPV_sub_nhdsLT_one :
    Tendsto
      (fun u : ℝ ↦ logIntegralPV u - (Real.eulerMascheroniConstant + Real.log |Real.log u|))
      (𝓝[<] 1) (𝓝 0) := by
  have hlog : Tendsto Real.log (𝓝[<] (1 : ℝ)) (𝓝 0) := by
    simpa [Real.log_one] using (Real.continuousAt_log one_ne_zero).tendsto.mono_left
      nhdsWithin_le_nhds
  exact isBigO_logIntegralPV_sub_nhdsLT_one.trans_tendsto hlog

/-- Along `u = x ^ (-(1 / x))` (corresponding to `s = 1 / 2 + 1 / x`),
`Real.logIntegralPV (x ^ (-(1 / x))) - (γ + log (log x / x)) = O(log x / x)` as `x → ∞`. -/
theorem isBigO_logIntegralPV_rpow_neg_inv_sub :
    (fun x : ℝ ↦ logIntegralPV (x ^ (-(1 / x))) -
        (Real.eulerMascheroniConstant + Real.log (Real.log x / x)))
      =O[atTop] fun x : ℝ ↦ Real.log x / x := by
  have hlog_div : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have hu_tendsto : Tendsto (fun x : ℝ ↦ x ^ (-(1 / x))) atTop (𝓝[<] 1) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hneg : Tendsto (fun x : ℝ ↦ -(Real.log x / x)) atTop (𝓝 0) := by
        simpa using hlog_div.neg
      have hexp : Tendsto (fun x : ℝ ↦ Real.exp (-(Real.log x / x))) atTop (𝓝 1) := by
        simpa [Real.exp_zero, Function.comp_def] using (Real.continuous_exp.tendsto 0).comp hneg
      refine hexp.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      rw [Real.rpow_def_of_pos hx]
      congr 1
      ring
    · filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
      have hx0 : 0 < x := zero_lt_one.trans hx
      exact Real.rpow_lt_one_of_one_lt_of_neg hx (neg_lt_zero.mpr (one_div_pos.mpr hx0))
  have hcomp := (isBigO_logIntegralPV_sub_nhdsLT_one.comp_tendsto hu_tendsto).neg_right
  refine hcomp.congr' ?_ ?_
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    have hx0 : 0 < x := zero_lt_one.trans hx
    have hlogx : 0 < Real.log x := Real.log_pos hx
    have hlu : Real.log (x ^ (-(1 / x))) = -(Real.log x / x) := by
      rw [Real.log_rpow hx0]
      ring
    simp only [Function.comp_apply, hlu, abs_neg, abs_of_pos (div_pos hlogx hx0)]
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    have hx0 : 0 < x := zero_lt_one.trans hx
    have hlu : Real.log (x ^ (-(1 / x))) = -(Real.log x / x) := by
      rw [Real.log_rpow hx0]
      ring
    simp only [Function.comp_apply, hlu, neg_neg]

/-- Along `u = x ^ (-(1 / x))` (corresponding to `s = 1 / 2 + 1 / x`),
`Real.logIntegralPV (x ^ (-(1 / x))) - (γ + log (log x / x)) → 0` as `x → ∞`. -/
theorem tendsto_logIntegralPV_rpow_neg_inv_sub :
    Tendsto
      (fun x : ℝ ↦ logIntegralPV (x ^ (-(1 / x))) -
        (Real.eulerMascheroniConstant + Real.log (Real.log x / x)))
      atTop (𝓝 0) :=
  isBigO_logIntegralPV_rpow_neg_inv_sub.trans_tendsto
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero

end Real
