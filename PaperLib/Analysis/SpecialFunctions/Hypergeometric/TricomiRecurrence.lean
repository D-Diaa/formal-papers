module

public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.ConfluentAsymptotics
public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Kummer

import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Tricomi Confluent Hypergeometric Contiguous Recurrences and First-Parameter Analyticity

This module establishes the contiguous parameter recurrences and first-parameter holomorphicity
for Tricomi's confluent hypergeometric function `Complex.kummerU` on the open right half-planes
`0 < a.re`, `0 < z.re`:

1. **Contiguous recurrences on the right half-plane** (`0 < a.re`, `0 < z.re`):
   - `Complex.kummerU_add_one_second`: `U(a, b + 1, z) = U(a, b, z) + a * U(a + 1, b + 1, z)`.
   - `Complex.kummerU_sub_one_second`: `U(a, b - 1, z) = U(a, b, z) - a * U(a + 1, b, z)`.
   - `Complex.mul_kummerU_add_one_second`:
     `z * U(a, b + 1, z) = (z + a) * U(a, b, z) + a * (b - a - 1) * U(a + 1, b, z)`.
2. **Holomorphicity in the first parameter**: for `0 < z.re` and `b : ℂ`, `a ↦ kummerU a b z`
   is holomorphic (`AnalyticOnNhd ℂ` and `DifferentiableOn ℂ`) on `{a : ℂ | 0 < a.re}`.

## Main declarations

* `Complex.kummerU_add_one_second`, `Complex.kummerU_sub_one_second`,
  `Complex.mul_kummerU_add_one_second`.
* `Complex.differentiableOn_kummerU_left`, `Complex.analyticOnNhd_kummerU_left`,
  `Complex.differentiableAt_kummerU_left`, `Complex.continuousAt_kummerU_left`,
  `Complex.continuousOn_kummerU_left`.
-/

public section

noncomputable section

open Filter Set MeasureTheory
open scoped Nat Topology Real ContDiff

namespace Complex

/-! ### Part 1: Contiguous Recurrences for `Complex.kummerU` -/

private lemma norm_exp_neg_mul_real (z : ℂ) (t : ℝ) :
    ‖exp (-z * (t : ℂ))‖ = Real.exp (-(z.re * t)) := by
  rw [Complex.norm_exp]; simp

private lemma norm_one_add_ofReal_cpow {t : ℝ} (ht : 0 < t) (c : ℂ) :
    ‖(1 + (t : ℂ)) ^ c‖ = (1 + t) ^ c.re := by
  rw [show (1 : ℂ) + (t : ℂ) = ((1 + t : ℝ) : ℂ) by push_cast; rfl,
    Complex.norm_cpow_eq_rpow_re_of_pos (by linarith)]

private lemma continuousOn_tricomi_kernel (w p q : ℂ) :
    ContinuousOn (fun t : ℝ ↦ exp (-w * t) * (t : ℂ) ^ p * (1 + (t : ℂ)) ^ q) (Ioi 0) :=
  (((continuous_exp.comp (continuous_const.mul continuous_ofReal)).continuousOn).mul
    (continuous_ofReal.continuousOn.cpow_const fun _ (ht : 0 < _) ↦
      Or.inl (by simpa using ht))).mul
    ((continuousOn_const.add continuous_ofReal.continuousOn).cpow_const fun _ (ht : 0 < _) ↦
      Or.inl (by simp; linarith))

private lemma one_add_rpow_le_const_mul_exp {r : ℝ} (hr : 0 < r) (c : ℝ) :
    ∃ C > 0, ∀ t : ℝ, 0 < t → (1 + t) ^ c ≤ C * Real.exp (r * t) := by
  rcases le_or_gt c 0 with hc | hc
  · refine ⟨1, zero_lt_one, fun t _ ↦ ?_⟩
    linarith [Real.rpow_le_one_of_one_le_of_nonpos (by linarith : (1 : ℝ) ≤ 1 + t) hc,
      Real.one_le_exp (by positivity : (0 : ℝ) ≤ r * t)]
  · let n : ℕ := Nat.ceil c
    refine ⟨(2 : ℝ) ^ n * (1 + (n ! : ℝ) * r⁻¹ ^ n), by positivity, fun t ht ↦ ?_⟩
    have h1t : (1 + t) ^ c ≤ (1 + t) ^ n :=
      (Real.rpow_natCast (1 + t) n) ▸
        Real.rpow_le_rpow_of_exponent_le (by linarith) (Nat.le_ceil c)
    have hpow_le : (1 + t) ^ n ≤ (2 : ℝ) ^ n * (1 + t ^ n) := by
      rcases le_or_gt t 1 with ht1 | ht1
      · calc (1 + t) ^ n ≤ 2 ^ n := pow_le_pow_left₀ (by linarith) (by linarith) n
          _ ≤ 2 ^ n * (1 + t ^ n) := by
            nlinarith [pow_pos (zero_lt_two : (0 : ℝ) < 2) n, pow_nonneg ht.le n]
      · calc (1 + t) ^ n ≤ (2 * t) ^ n := pow_le_pow_left₀ (by linarith) (by linarith) n
          _ = 2 ^ n * t ^ n := mul_pow 2 t n
          _ ≤ 2 ^ n * (1 + t ^ n) := by gcongr; linarith
    have hexp_ge : 1 ≤ Real.exp (r * t) := Real.one_le_exp (by positivity)
    have htn : t ^ n ≤ (n ! : ℝ) * r⁻¹ ^ n * Real.exp (r * t) := by
      have h := Real.pow_div_factorial_le_exp (r * t) (by positivity) n
      rw [mul_pow, div_le_iff₀ (by positivity)] at h
      have hrn : 0 < r ^ n := pow_pos hr n
      calc t ^ n = (r ^ n * t ^ n) * r⁻¹ ^ n := by rw [inv_pow]; field_simp [hrn.ne']
        _ ≤ (Real.exp (r * t) * (n ! : ℝ)) * r⁻¹ ^ n := by gcongr
        _ = (n ! : ℝ) * r⁻¹ ^ n * Real.exp (r * t) := by ring
    calc (1 + t) ^ c ≤ (2 : ℝ) ^ n * (1 + t ^ n) := h1t.trans hpow_le
      _ ≤ (2 : ℝ) ^ n * (Real.exp (r * t) + (n ! : ℝ) * r⁻¹ ^ n * Real.exp (r * t)) := by gcongr
      _ = (2 : ℝ) ^ n * (1 + (n ! : ℝ) * r⁻¹ ^ n) * Real.exp (r * t) := by ring

private lemma integrableOn_tricomi_integrand {a b z : ℂ} (ha : 0 < a.re) (hz : 0 < z.re) :
    IntegrableOn (fun t : ℝ ↦ exp (-z * t) * (t : ℂ) ^ (a - 1) * (1 + (t : ℂ)) ^ (b - a - 1))
      (Ioi 0) := by
  obtain ⟨C, _, hbound⟩ := one_add_rpow_le_const_mul_exp (half_pos hz) (b - a - 1).re
  refine ((TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi ha (half_pos hz)).const_mul C).mono'
    ((continuousOn_tricomi_kernel z (a - 1) (b - a - 1)).aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
  rw [norm_mul, norm_mul, norm_exp_neg_mul_real,
    Complex.norm_cpow_eq_rpow_re_of_pos ht, norm_one_add_ofReal_cpow ht]
  simp only [sub_re, one_re]
  calc Real.exp (-(z.re * t)) * t ^ (a.re - 1) * (1 + t) ^ (b.re - a.re - 1)
      ≤ Real.exp (-(z.re * t)) * t ^ (a.re - 1) * (C * Real.exp (z.re / 2 * t)) := by
        gcongr; simpa [sub_re, one_re] using hbound t ht
    _ = C * (t ^ (a.re - 1) * Real.exp (-(z.re / 2 * t))) := by
        have hexp :
            Real.exp (-(z.re * t)) * Real.exp (z.re / 2 * t) = Real.exp (-(z.re / 2 * t)) := by
          rw [← Real.exp_add]; congr 1; ring
        linear_combination (C * t ^ (a.re - 1)) * hexp

/-- **Upper-parameter contiguous recurrence for Tricomi's `U`**: for `0 < a.re` and `0 < z.re`,
`kummerU a (b + 1) z = kummerU a b z + a * kummerU (a + 1) (b + 1) z`. -/
theorem kummerU_add_one_second {a : ℂ} (ha : 0 < a.re) (b : ℂ) {z : ℂ} (hz : 0 < z.re) :
    kummerU a (b + 1) z = kummerU a b z + a * kummerU (a + 1) (b + 1) z := by
  have ha0 : a ≠ 0 := fun h ↦ by simp [h] at ha
  have ha1 : 0 < (a + 1).re := by simp; linarith
  have hΓ : Gamma a ≠ 0 := Gamma_ne_zero_of_re_pos ha
  have hI0 := integrableOn_tricomi_integrand (a := a) (b := b) ha hz
  have hI1 : IntegrableOn
      (fun t : ℝ ↦ exp (-z * t) * (t : ℂ) ^ a * (1 + (t : ℂ)) ^ (b - a - 1)) (Ioi 0) := by
    simpa [add_sub_cancel_right] using
      integrableOn_tricomi_integrand (a := a + 1) (b := b + 1) ha1 hz
  have hsplit : ∫ t in Ioi (0 : ℝ),
        exp (-z * t) * (t : ℂ) ^ (a - 1) * (1 + (t : ℂ)) ^ (b + 1 - a - 1) =
      (∫ t in Ioi (0 : ℝ), exp (-z * t) * (t : ℂ) ^ (a - 1) * (1 + (t : ℂ)) ^ (b - a - 1)) +
        ∫ t in Ioi (0 : ℝ), exp (-z * t) * (t : ℂ) ^ a * (1 + (t : ℂ)) ^ (b - a - 1) := by
    rw [← integral_add hI0 hI1]
    refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
    have htp : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr ht.ne'
    have h1tp : (1 : ℂ) + (t : ℂ) ≠ 0 := fun h ↦ by
      have hre := congrArg Complex.re h; simp at hre; linarith
    have h1t_pow : (1 + (t : ℂ)) ^ (b + 1 - a - 1) =
        (1 + (t : ℂ)) * (1 + (t : ℂ)) ^ (b - a - 1) := by
      nth_rw 2 [← cpow_one (1 + (t : ℂ))]; rw [← cpow_add _ _ h1tp]; congr 1; ring
    have hta : (t : ℂ) ^ a = (t : ℂ) * (t : ℂ) ^ (a - 1) := by
      nth_rw 2 [← cpow_one (t : ℂ)]; rw [← cpow_add _ _ htp]; congr 1; ring
    rw [h1t_pow, hta]; ring
  rw [kummerU_def, kummerU_def, kummerU_def, hsplit,
    show b + 1 - (a + 1) - 1 = b - a - 1 by ring, add_sub_cancel_right,
    Gamma_add_one a ha0]
  field_simp [ha0, hΓ]

/-- **Downward second-parameter contiguous recurrence for Tricomi's `U`**: for `0 < a.re` and
`0 < z.re`, `kummerU a (b - 1) z = kummerU a b z - a * kummerU (a + 1) b z`. -/
theorem kummerU_sub_one_second {a : ℂ} (ha : 0 < a.re) (b : ℂ) {z : ℂ} (hz : 0 < z.re) :
    kummerU a (b - 1) z = kummerU a b z - a * kummerU (a + 1) b z := by
  have h := kummerU_add_one_second ha (b - 1) hz
  rw [sub_add_cancel] at h
  linear_combination -h

private lemma integral_tricomi_shift_ibp {a : ℂ} (ha : 0 < a.re) (b : ℂ) {z : ℂ} (hz : 0 < z.re) :
    (-z) * (∫ t in Ioi (0 : ℝ),
        exp (-z * t) * (t : ℂ) ^ a * (1 + (t : ℂ)) ^ (b - a - 1)) +
      a * (∫ t in Ioi (0 : ℝ),
        exp (-z * t) * (t : ℂ) ^ (a - 1) * (1 + (t : ℂ)) ^ (b - a - 1)) +
      (b - a - 1) * (∫ t in Ioi (0 : ℝ),
        exp (-z * t) * (t : ℂ) ^ a * (1 + (t : ℂ)) ^ (b - a - 2)) = 0 := by
  have ha1 : 0 < (a + 1).re := by simp; linarith
  let g : ℝ → ℂ := fun t ↦
    if t ≤ 0 then 0 else exp (-z * t) * (t : ℂ) ^ a * (1 + (t : ℂ)) ^ (b - a - 1)
  let g' : ℝ → ℂ := fun t ↦
    (-z * (t : ℂ) ^ a * (1 + (t : ℂ)) ^ (b - a - 1) +
      a * (t : ℂ) ^ (a - 1) * (1 + (t : ℂ)) ^ (b - a - 1) +
      (b - a - 1) * (t : ℂ) ^ a * (1 + (t : ℂ)) ^ (b - a - 2)) * exp (-z * t)
  have hg_cont : ContinuousWithinAt g (Ici 0) 0 := by
    rw [ContinuousWithinAt, show g 0 = 0 by simp [g], Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    have hlim : Tendsto
        (fun t : ℝ ↦ Real.exp (-(z.re * t)) * t ^ a.re * (1 + t) ^ (b - a - 1).re)
        (𝓝[>] 0) (𝓝 0) := by
      have h1 : Tendsto (fun t : ℝ ↦ Real.exp (-(z.re * t))) (𝓝[>] 0) (𝓝 1) := by
        simpa using ((by fun_prop : Continuous fun t : ℝ ↦ Real.exp (-(z.re * t))).tendsto
          (0 : ℝ)).mono_left nhdsWithin_le_nhds
      have h2 : Tendsto (fun t : ℝ ↦ t ^ a.re) (𝓝[>] 0) (𝓝 0) := by
        simpa [Real.zero_rpow ha.ne'] using
          (Real.continuousAt_rpow_const 0 a.re (Or.inr ha.le)).tendsto.mono_left nhdsWithin_le_nhds
      have h3 : Tendsto (fun t : ℝ ↦ (1 + t) ^ (b - a - 1).re) (𝓝[>] 0) (𝓝 1) := by
        simpa using (((continuous_const.add continuous_id).continuousAt.rpow continuousAt_const
          (Or.inl (by norm_num : (1 : ℝ) + 0 ≠ 0)))).tendsto.mono_left nhdsWithin_le_nhds
      simpa using (h1.mul h2).mul h3
    obtain ⟨δ, hδ, hδ_bd⟩ := Metric.tendsto_nhdsWithin_nhds.mp hlim ε hε
    refine ⟨δ, hδ, fun t (ht : 0 ≤ t) hdist ↦ ?_⟩
    rcases eq_or_lt_of_le ht with rfl | ht0
    · simpa [g] using hε
    · have hnorm : ‖g t‖ = Real.exp (-(z.re * t)) * t ^ a.re * (1 + t) ^ (b - a - 1).re := by
        simp only [g, not_le.mpr ht0, ↓reduceIte, norm_mul, norm_exp_neg_mul_real,
          Complex.norm_cpow_eq_rpow_re_of_pos ht0, norm_one_add_ofReal_cpow ht0]
      rw [dist_zero_right, hnorm]
      have hlt := hδ_bd ht0 hdist
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg
        (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg ht0.le _))
        (Real.rpow_nonneg (by linarith) _))] at hlt
  have hg_deriv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt g (g' t) t := fun t (ht : 0 < t) ↦ by
    have hev : g =ᶠ[𝓝 t] fun s : ℝ ↦
        exp (-z * (s : ℂ)) * (s : ℂ) ^ a * (1 + (s : ℂ)) ^ (b - a - 1) := by
      filter_upwards [isOpen_Ioi.mem_nhds ht] with s (hs : 0 < s)
      simp only [g, not_le.mpr hs, ↓reduceIte]
    refine HasDerivAt.congr_of_eventuallyEq ?_ hev
    have hd_exp : HasDerivAt (fun s : ℝ ↦ exp (-z * (s : ℂ))) (-z * exp (-z * t)) t :=
      ((by simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (-z) :
        HasDerivAt (fun s : ℝ ↦ -z * (s : ℂ)) (-z) t).cexp).congr_deriv (by ring)
    have hd_ta : HasDerivAt (fun s : ℝ ↦ (s : ℂ) ^ a) (a * (t : ℂ) ^ (a - 1)) t := by
      simpa [Function.comp_def] using ((hasDerivAt_id (t : ℂ)).cpow_const (c := a)
        (Or.inl (by simpa using ht))).comp_ofReal
    have hd_1t : HasDerivAt (fun s : ℝ ↦ (1 + (s : ℂ)) ^ (b - a - 1))
        ((b - a - 1) * (1 + (t : ℂ)) ^ (b - a - 2)) t := by
      have h := (((hasDerivAt_id (t : ℂ)).const_add 1).cpow_const
        (c := b - a - 1) (Or.inl (by simp; linarith))).comp_ofReal
      simpa [Function.comp_def, show b - a - 1 - 1 = b - a - 2 by ring] using h
    exact ((hd_exp.mul hd_ta).mul hd_1t).congr_deriv (by dsimp [g']; ring)
  have hg_top : Tendsto g atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    obtain ⟨C, _, hbound⟩ := one_add_rpow_le_const_mul_exp (half_pos hz) (b - a - 1).re
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      (by simpa using (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero a.re (z.re / 2)
        (half_pos hz)).const_mul C)
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t (ht : 0 < t)
    simp only [g, not_le.mpr ht, ↓reduceIte, norm_mul, norm_exp_neg_mul_real,
      Complex.norm_cpow_eq_rpow_re_of_pos ht, norm_one_add_ofReal_cpow ht]
    calc Real.exp (-(z.re * t)) * t ^ a.re * (1 + t) ^ (b - a - 1).re
        ≤ Real.exp (-(z.re * t)) * t ^ a.re * (C * Real.exp (z.re / 2 * t)) := by
          gcongr; exact hbound t ht
      _ = C * (t ^ a.re * Real.exp (-(z.re / 2 * t))) := by
          have hexp :
              Real.exp (-(z.re * t)) * Real.exp (z.re / 2 * t) = Real.exp (-(z.re / 2 * t)) := by
            rw [← Real.exp_add]; congr 1; ring
          linear_combination (C * t ^ a.re) * hexp
  have hI0 := integrableOn_tricomi_integrand (a := a) (b := b) ha hz
  have hI1 : IntegrableOn
      (fun t : ℝ ↦ exp (-z * t) * (t : ℂ) ^ a * (1 + (t : ℂ)) ^ (b - a - 1)) (Ioi 0) := by
    simpa [add_sub_cancel_right] using
      integrableOn_tricomi_integrand (a := a + 1) (b := b + 1) ha1 hz
  have hI2 : IntegrableOn
      (fun t : ℝ ↦ exp (-z * t) * (t : ℂ) ^ a * (1 + (t : ℂ)) ^ (b - a - 2)) (Ioi 0) := by
    simpa [add_sub_cancel_right, show b - (a + 1) - 1 = b - a - 2 by ring] using
      integrableOn_tricomi_integrand (a := a + 1) (b := b) ha1 hz
  have hg'_eq : ∀ t ∈ Ioi (0 : ℝ), g' t =
      (-z) * (exp (-z * t) * (t : ℂ) ^ a * (1 + (t : ℂ)) ^ (b - a - 1)) +
      a * (exp (-z * t) * (t : ℂ) ^ (a - 1) * (1 + (t : ℂ)) ^ (b - a - 1)) +
      (b - a - 1) * (exp (-z * t) * (t : ℂ) ^ a * (1 + (t : ℂ)) ^ (b - a - 2)) := fun _ _ ↦ by
    dsimp [g']; ring
  have hcomb_int : IntegrableOn (fun t : ℝ ↦
      (-z) * (exp (-z * t) * (t : ℂ) ^ a * (1 + (t : ℂ)) ^ (b - a - 1)) +
      a * (exp (-z * t) * (t : ℂ) ^ (a - 1) * (1 + (t : ℂ)) ^ (b - a - 1)) +
      (b - a - 1) * (exp (-z * t) * (t : ℂ) ^ a * (1 + (t : ℂ)) ^ (b - a - 2))) (Ioi 0) :=
    ((hI1.const_mul (-z)).add (hI0.const_mul a)).add (hI2.const_mul (b - a - 1))
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto hg_cont hg_deriv
    (hcomb_int.congr_fun (fun t ht ↦ (hg'_eq t ht).symm) measurableSet_Ioi) hg_top
  simp only [g, le_refl, ↓reduceIte, sub_zero] at hftc
  have h1 := integral_add ((hI1.const_mul (-z)).add (hI0.const_mul a)) (hI2.const_mul (b - a - 1))
  have h2 := integral_add (hI1.const_mul (-z)) (hI0.const_mul a)
  have h3 := setIntegral_congr_fun (μ := volume) measurableSet_Ioi hg'_eq
  simp only [Pi.add_apply, integral_const_mul] at h1 h2
  rw [← h2, ← h1, ← h3, hftc]

/-- **Three-term contiguous recurrence for Tricomi's `U`**: for `0 < a.re` and `0 < z.re`,
`z * kummerU a (b + 1) z = (z + a) * kummerU a b z + a * (b - a - 1) * kummerU (a + 1) b z`. -/
theorem mul_kummerU_add_one_second {a : ℂ} (ha : 0 < a.re) (b : ℂ) {z : ℂ} (hz : 0 < z.re) :
    z * kummerU a (b + 1) z =
      (z + a) * kummerU a b z + a * (b - a - 1) * kummerU (a + 1) b z := by
  have ha0 : a ≠ 0 := fun h ↦ by simp [h] at ha
  have hΓ : Gamma a ≠ 0 := Gamma_ne_zero_of_re_pos ha
  have hibp := integral_tricomi_shift_ibp ha b hz
  have hrel : z * kummerU (a + 1) (b + 1) z =
      kummerU a b z + (b - a - 1) * kummerU (a + 1) b z := by
    rw [kummerU_def, kummerU_def, kummerU_def,
      show b + 1 - (a + 1) - 1 = b - a - 1 by ring,
      show b - (a + 1) - 1 = b - a - 2 by ring, add_sub_cancel_right, Gamma_add_one a ha0]
    let J1 := ∫ t in Ioi (0 : ℝ), exp (-z * t) * (t : ℂ) ^ a * (1 + (t : ℂ)) ^ (b - a - 1)
    let J0 := ∫ t in Ioi (0 : ℝ), exp (-z * t) * (t : ℂ) ^ (a - 1) * (1 + (t : ℂ)) ^ (b - a - 1)
    let J2 := ∫ t in Ioi (0 : ℝ), exp (-z * t) * (t : ℂ) ^ a * (1 + (t : ℂ)) ^ (b - a - 2)
    have hdiff : z * ((a * Gamma a)⁻¹ * J1) -
        ((Gamma a)⁻¹ * J0 + (b - a - 1) * ((a * Gamma a)⁻¹ * J2)) =
        -(a * Gamma a)⁻¹ * ((-z) * J1 + a * J0 + (b - a - 1) * J2) := by
      field_simp [ha0, hΓ]; ring
    change z * ((a * Gamma a)⁻¹ * J1) =
      (Gamma a)⁻¹ * J0 + (b - a - 1) * ((a * Gamma a)⁻¹ * J2)
    rw [← sub_eq_zero, hdiff, hibp, mul_zero]
  rw [kummerU_add_one_second ha b hz, mul_add, ← mul_assoc, mul_comm z a, mul_assoc, hrel]
  ring

/-! ### Part 2: Holomorphicity of `Complex.kummerU` in the First Parameter -/

private lemma abs_real_log_le_rpow_add_neg {t δ : ℝ} (ht : 0 < t) (hδ : 0 < δ) :
    |Real.log t| ≤ δ⁻¹ * (t ^ (-δ) + t ^ δ) := by
  rcases le_or_gt 1 t with ht1 | ht1
  · rw [abs_of_nonneg (Real.log_nonneg ht1)]
    have h1 := Real.log_le_rpow_div ht.le hδ
    rw [div_eq_inv_mul] at h1
    nlinarith [inv_nonneg.mpr hδ.le, Real.rpow_nonneg ht.le (-δ)]
  · rw [abs_of_nonpos (Real.log_nonpos ht.le ht1.le), ← Real.log_inv]
    have h1 := Real.log_le_rpow_div (inv_nonneg.mpr ht.le) hδ
    rw [div_eq_inv_mul, Real.inv_rpow ht.le, ← Real.rpow_neg ht.le] at h1
    nlinarith [inv_nonneg.mpr hδ.le, Real.rpow_nonneg ht.le δ]

private lemma integrableOn_tricomi_log_bound {α_min α_max β_max r : ℝ}
    (hα : 0 < α_min) (hα_le : α_min ≤ α_max) (hr : 0 < r) :
    IntegrableOn (fun t : ℝ ↦
      ((α_min / 2)⁻¹ * (t ^ (-(α_min / 2)) + t ^ (α_min / 2)) + t) *
        (t ^ (α_min - 1) + t ^ (α_max - 1)) * (1 + t) ^ β_max * Real.exp (-(r * t))) (Ioi 0) := by
  obtain ⟨K, _, hK⟩ := one_add_rpow_le_const_mul_exp (half_pos hr) β_max
  let δ : ℝ := α_min / 2
  have hδ : 0 < δ := half_pos hα
  have hi : ∀ p : ℝ, 0 < p →
      IntegrableOn (fun t : ℝ ↦ t ^ (p - 1) * Real.exp (-(r / 2 * t))) (Ioi 0) :=
    fun p hp ↦ TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi hp (half_pos hr)
  have hpow_cont : ∀ q : ℝ, ContinuousOn (fun t : ℝ ↦ t ^ q) (Ioi 0) :=
    fun q ↦ continuousOn_id.rpow_const fun _ (ht : _ ∈ Ioi 0) ↦ Or.inl ht.out.ne'
  have hsum := (((((hi (α_min - δ) (by dsimp [δ]; linarith)).add
      (hi (α_max - δ) (by dsimp [δ]; linarith))).add
    ((hi (α_min + δ) (by dsimp [δ]; linarith)).add
      (hi (α_max + δ) (by dsimp [δ]; linarith)))).const_mul (K * δ⁻¹)).add
    (((hi (α_min + 1) (by linarith)).add (hi (α_max + 1) (by linarith))).const_mul K))
  have hexp_cont : ContinuousOn (fun t : ℝ ↦ Real.exp (-(r * t))) (Ioi 0) := by fun_prop
  have hcont : ContinuousOn (fun t : ℝ ↦
      ((α_min / 2)⁻¹ * (t ^ (-(α_min / 2)) + t ^ (α_min / 2)) + t) *
        (t ^ (α_min - 1) + t ^ (α_max - 1)) * (1 + t) ^ β_max * Real.exp (-(r * t))) (Ioi 0) :=
    ((((continuousOn_const.mul ((hpow_cont (-δ)).add (hpow_cont δ))).add
      continuousOn_id).mul ((hpow_cont (α_min - 1)).add (hpow_cont (α_max - 1)))).mul
      ((continuousOn_const.add continuousOn_id).rpow_const fun (t : ℝ) (ht : t ∈ Ioi 0) ↦
        Or.inl (by change (1 : ℝ) + t ≠ 0; linarith [ht.out]))).mul hexp_cont
  refine hsum.mono' (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
  rw [Real.norm_of_nonneg (by positivity)]
  have hp_sub : ∀ p q : ℝ, t ^ (-p) * t ^ (q - 1) = t ^ (q - p - 1) := fun p q ↦ by
    rw [← Real.rpow_add ht]; congr 1; ring
  have hp_add : ∀ p q : ℝ, t ^ p * t ^ (q - 1) = t ^ (q + p - 1) := fun p q ↦ by
    rw [← Real.rpow_add ht]; congr 1; ring
  have hp1 : t * t ^ (α_min - 1) = t ^ (α_min + 1 - 1) := by
    nth_rw 1 [← Real.rpow_one t]; rw [hp_add]
  have hp2 : t * t ^ (α_max - 1) = t ^ (α_max + 1 - 1) := by
    nth_rw 1 [← Real.rpow_one t]; rw [hp_add]
  have hK' := hK t ht
  calc (δ⁻¹ * (t ^ (-δ) + t ^ δ) + t) * (t ^ (α_min - 1) + t ^ (α_max - 1)) *
        (1 + t) ^ β_max * Real.exp (-(r * t))
      ≤ (δ⁻¹ * (t ^ (-δ) + t ^ δ) + t) * (t ^ (α_min - 1) + t ^ (α_max - 1)) *
          (K * Real.exp (r / 2 * t)) * Real.exp (-(r * t)) := by gcongr
    _ = K * ((δ⁻¹ * (t ^ (-δ) + t ^ δ) + t) * (t ^ (α_min - 1) + t ^ (α_max - 1))) *
          Real.exp (-(r / 2 * t)) := by
          have hexp : Real.exp (r / 2 * t) * Real.exp (-(r * t)) = Real.exp (-(r / 2 * t)) := by
            rw [← Real.exp_add]; congr 1; ring
          linear_combination
            (K * ((δ⁻¹ * (t ^ (-δ) + t ^ δ) + t) * (t ^ (α_min - 1) + t ^ (α_max - 1)))) * hexp
    _ = _ := by
          dsimp only [Pi.add_apply]
          rw [← hp_sub δ α_min, ← hp_sub δ α_max, ← hp_add δ α_min, ← hp_add δ α_max, ← hp1, ← hp2]
          ring

/-- **First-parameter complex differentiability of `Complex.kummerU`**: for `0 < z.re` and
`b : ℂ`, `a ↦ Complex.kummerU a b z` is `ℂ`-differentiable on the open right half-plane
`{a : ℂ | 0 < a.re}`. -/
theorem differentiableOn_kummerU_left (b : ℂ) {z : ℂ} (hz : 0 < z.re) :
    DifferentiableOn ℂ (fun a : ℂ ↦ kummerU a b z) {a : ℂ | 0 < a.re} := by
  intro a₀ (ha₀ : 0 < a₀.re)
  let r : ℝ := min (a₀.re / 2) (1 / 2)
  have hr : 0 < r := lt_min (half_pos ha₀) (by norm_num)
  let α_min : ℝ := a₀.re - r
  let α_max : ℝ := a₀.re + r
  have hα_min : 0 < α_min := by dsimp [α_min, r]; linarith [min_le_left (a₀.re / 2) (1 / 2 : ℝ)]
  let β_max : ℝ := max 0 (b.re - α_min - 1)
  have hball_re : ∀ a ∈ Metric.ball a₀ r, α_min ≤ a.re ∧ a.re ≤ α_max := fun a ha ↦ by
    have hdist : ‖a - a₀‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using ha
    have h1 := abs_le.mp (by simpa [sub_re] using abs_re_le_norm (a - a₀))
    dsimp [α_min, α_max]; constructor <;> linarith [h1.1, h1.2]
  let F : ℂ → ℝ → ℂ := fun a t ↦
    exp (-z * t) * (t : ℂ) ^ (a - 1) * (1 + (t : ℂ)) ^ (b - a - 1)
  let F' : ℂ → ℝ → ℂ := fun a t ↦
    ((Real.log t : ℂ) - (Real.log (1 + t) : ℂ)) * F a t
  let B : ℝ → ℝ := fun t ↦
    ((α_min / 2)⁻¹ * (t ^ (-(α_min / 2)) + t ^ (α_min / 2)) + t) *
      (t ^ (α_min - 1) + t ^ (α_max - 1)) * (1 + t) ^ β_max * Real.exp (-(z.re * t))
  have hF_meas : ∀ a, AEStronglyMeasurable (F a) (volume.restrict (Ioi 0)) := fun a ↦
    (continuousOn_tricomi_kernel z (a - 1) (b - a - 1)).aestronglyMeasurable measurableSet_Ioi
  have hF'_meas : AEStronglyMeasurable (F' a₀) (volume.restrict (Ioi 0)) := by
    have hlog_cont :
        ContinuousOn (fun t : ℝ ↦ (Real.log t : ℂ) - (Real.log (1 + t) : ℂ)) (Ioi 0) :=
      ((Complex.continuous_ofReal.comp_continuousOn
        (Real.continuousOn_log.mono fun _ (ht : _ ∈ Ioi 0) ↦ ht.out.ne')).sub
        (Complex.continuous_ofReal.comp_continuousOn
          ((Real.continuousOn_log.comp (continuous_const.add continuous_id).continuousOn
            fun t (ht : 0 < t) ↦ by change (1 : ℝ) + t ≠ 0; linarith))))
    exact (hlog_cont.mul (continuousOn_tricomi_kernel z (a₀ - 1) (b - a₀ - 1))).aestronglyMeasurable
      measurableSet_Ioi
  have hder := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioi 0))
    (F := F) (F' := F') (bound := B) (Metric.ball_mem_nhds a₀ hr)
    (Eventually.of_forall hF_meas) (integrableOn_tricomi_integrand ha₀ hz) hF'_meas ?_
    (integrableOn_tricomi_log_bound hα_min (by dsimp [α_min, α_max]; linarith) hz) ?_
  · have hΓ_diff : DifferentiableAt ℂ (fun a : ℂ ↦ (Gamma a)⁻¹) a₀ :=
      Complex.differentiable_one_div_Gamma a₀
    have hk_eq : (fun a : ℂ ↦ kummerU a b z) = fun a ↦ (Gamma a)⁻¹ * ∫ t in Ioi (0 : ℝ), F a t :=
      funext fun a ↦ kummerU_def a b z
    rw [hk_eq]
    exact (hΓ_diff.mul hder.2.differentiableAt).differentiableWithinAt
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t) a ha
    have ⟨hlo, hhi⟩ := hball_re a ha
    have h1t : 0 < 1 + t := by linarith
    have hlog_bd : ‖(Real.log t : ℂ) - (Real.log (1 + t) : ℂ)‖ ≤
        (α_min / 2)⁻¹ * (t ^ (-(α_min / 2)) + t ^ (α_min / 2)) + t := by
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      have hlog1 : |Real.log t| ≤ (α_min / 2)⁻¹ * (t ^ (-(α_min / 2)) + t ^ (α_min / 2)) :=
        abs_real_log_le_rpow_add_neg ht (half_pos hα_min)
      have hlog2 : |Real.log (1 + t)| ≤ t := by
        rw [abs_of_nonneg (Real.log_nonneg (by linarith))]
        linarith [Real.log_le_sub_one_of_pos h1t]
      linarith [abs_sub (Real.log t) (Real.log (1 + t))]
    have hta_bd : t ^ (a.re - 1) ≤ t ^ (α_min - 1) + t ^ (α_max - 1) := by
      rcases le_or_gt t 1 with ht1 | ht1
      · linarith [Real.rpow_le_rpow_of_exponent_ge ht ht1 (by linarith : α_min - 1 ≤ a.re - 1),
          Real.rpow_nonneg ht.le (α_max - 1)]
      · linarith [Real.rpow_le_rpow_of_exponent_le ht1.le (by linarith : a.re - 1 ≤ α_max - 1),
          Real.rpow_nonneg ht.le (α_min - 1)]
    have h1ta_bd : (1 + t) ^ (b.re - a.re - 1) ≤ (1 + t) ^ β_max :=
      Real.rpow_le_rpow_of_exponent_le (by linarith)
        ((by linarith : b.re - a.re - 1 ≤ b.re - α_min - 1).trans (le_max_right _ _))
    dsimp only [F', F, B]
    rw [norm_mul, norm_mul, norm_mul, norm_exp_neg_mul_real,
      Complex.norm_cpow_eq_rpow_re_of_pos ht, norm_one_add_ofReal_cpow ht,
      sub_re, sub_re, one_re]
    calc ‖(Real.log t : ℂ) - (Real.log (1 + t) : ℂ)‖ *
          (Real.exp (-(z.re * t)) * t ^ (a.re - 1) * (1 + t) ^ (b.re - a.re - 1))
        ≤ ((α_min / 2)⁻¹ * (t ^ (-(α_min / 2)) + t ^ (α_min / 2)) + t) *
          (Real.exp (-(z.re * t)) * (t ^ (α_min - 1) + t ^ (α_max - 1)) * (1 + t) ^ β_max) := by
          gcongr
      _ = ((α_min / 2)⁻¹ * (t ^ (-(α_min / 2)) + t ^ (α_min / 2)) + t) *
          (t ^ (α_min - 1) + t ^ (α_max - 1)) * (1 + t) ^ β_max * Real.exp (-(z.re * t)) := by ring
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t) a _
    have h1t : 0 < 1 + t := by linarith
    have ht0 : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr ht.ne'
    have h1t0 : (1 : ℂ) + (t : ℂ) ≠ 0 := by
      rw [show (1 : ℂ) + (t : ℂ) = ((1 + t : ℝ) : ℂ) by push_cast; rfl]
      exact ofReal_ne_zero.mpr h1t.ne'
    have hlog1 : log (t : ℂ) = (Real.log t : ℂ) := by rw [ofReal_log ht.le]
    have hlog2 : log (1 + (t : ℂ)) = (Real.log (1 + t) : ℂ) := by
      rw [show (1 : ℂ) + (t : ℂ) = ((1 + t : ℝ) : ℂ) by push_cast; rfl, ofReal_log h1t.le]
    have hd1 : HasDerivAt (fun w : ℂ ↦ (t : ℂ) ^ (w - 1))
        ((t : ℂ) ^ (a - 1) * (Real.log t : ℂ)) a := by
      have h := (hasStrictDerivAt_const_cpow (Or.inl ht0) (y := a - 1)).hasDerivAt.comp a
        ((hasDerivAt_id a).sub_const 1)
      simpa only [Function.comp_def, id_eq, mul_one, hlog1] using h
    have hd2 : HasDerivAt (fun w : ℂ ↦ (1 + (t : ℂ)) ^ (b - w - 1))
        (-((1 + (t : ℂ)) ^ (b - a - 1) * (Real.log (1 + t) : ℂ))) a := by
      have hsub : HasDerivAt (fun w : ℂ ↦ b - w - 1) (-1) a := by
        simpa using ((hasDerivAt_const a b).sub (hasDerivAt_id a)).sub_const 1
      have h := (hasStrictDerivAt_const_cpow (Or.inl h1t0) (y := b - a - 1)).hasDerivAt.comp a hsub
      simpa only [Function.comp_def, hlog2, mul_neg, mul_one] using h
    have hF_eq : (fun w : ℂ ↦ F w t) =
        fun w ↦ exp (-z * t) * ((t : ℂ) ^ (w - 1) * (1 + (t : ℂ)) ^ (b - w - 1)) :=
      funext fun w ↦ by dsimp [F]; ring
    rw [hF_eq]
    exact (((hd1.mul hd2).const_mul (exp (-z * t))).congr_deriv (by dsimp [F']; ring))

/-- **First-parameter analyticity of `Complex.kummerU`**: for `0 < z.re` and `b : ℂ`,
`a ↦ Complex.kummerU a b z` is analytic on `{a : ℂ | 0 < a.re}`. -/
theorem analyticOnNhd_kummerU_left (b : ℂ) {z : ℂ} (hz : 0 < z.re) :
    AnalyticOnNhd ℂ (fun a : ℂ ↦ kummerU a b z) {a : ℂ | 0 < a.re} :=
  (analyticOnNhd_iff_differentiableOn (isOpen_lt continuous_const Complex.continuous_re)).mpr
    (differentiableOn_kummerU_left b hz)

/-- Pointwise differentiability of `a ↦ Complex.kummerU a b z` at `a` with `0 < a.re`
(`0 < z.re`). -/
theorem differentiableAt_kummerU_left {a : ℂ} (ha : 0 < a.re) (b : ℂ) {z : ℂ} (hz : 0 < z.re) :
    DifferentiableAt ℂ (fun w : ℂ ↦ kummerU w b z) a :=
  (differentiableOn_kummerU_left b hz).differentiableAt
    ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds ha)

/-- Pointwise continuity of `a ↦ Complex.kummerU a b z` at `a` with `0 < a.re` (`0 < z.re`). -/
theorem continuousAt_kummerU_left {a : ℂ} (ha : 0 < a.re) (b : ℂ) {z : ℂ} (hz : 0 < z.re) :
    ContinuousAt (fun w : ℂ ↦ kummerU w b z) a :=
  (differentiableAt_kummerU_left ha b hz).continuousAt

/-- Continuity of `a ↦ Complex.kummerU a b z` on `{a : ℂ | 0 < a.re}` (`0 < z.re`). -/
theorem continuousOn_kummerU_left (b : ℂ) {z : ℂ} (hz : 0 < z.re) :
    ContinuousOn (fun a : ℂ ↦ kummerU a b z) {a : ℂ | 0 < a.re} :=
  (differentiableOn_kummerU_left b hz).continuousOn

end Complex

end
