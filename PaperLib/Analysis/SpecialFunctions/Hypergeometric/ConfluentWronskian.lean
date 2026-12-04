module

public import PaperLib.Analysis.ODE.Wronskian
public import PaperLib.Analysis.OrthogonalPolynomials.GenLaguerre
public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.ConfluentAsymptotics
public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Kummer

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.KummerSpecial
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Analytic Continuation, Contiguous Relations, and the Kummer–Tricomi Wronskian

This module extends the confluent hypergeometric theory of `Complex.kummerM` and
`Complex.kummerU` on the right half-plane `{z : ℂ | 0 < z.re}` by constructing the analytic
step-down continuation `Complex.kummerUExt` to all complex first parameters `a : ℂ`, proving the
Kummer–Tricomi Wronskian identity, and establishing global linear independence of `kummerM` and
`kummerUExt`:

1. **Laplace-integral contiguous and step-down identities for `Complex.kummerU`**:
   for `0 < a.re` and `0 < z.re`, `U(a, b + 1, z) - U(a, b, z) = a * U(a + 1, b + 1, z)`, and for
   `1 < a.re`, `U(a - 1, b, z) = (z + a - b) * U(a, b, z) + a * z * U(a + 1, b + 1, z)`.
2. **Analytic step-down continuation `Complex.kummerUExt`**: coincides with `Complex.kummerU` on
   `0 < a.re`, satisfies the contiguous relation, the step-down recurrence,
   `U'(a, b, z) = -a * U(a + 1, b + 1, z)`, Kummer's confluent differential equation for all
   `a, b : ℂ` and `0 < z.re`, exact evaluations `U(0, b, z) = 1` and `U(a, a + 1, z) = z ^ (-a)`,
   and the generalized Laguerre and terminating `kummerM` polynomial identifications at `a = -n`.
3. **Kummer–Tricomi Wronskian and linear independence**: power-series step-down and contiguous
   identities for `Complex.kummerM`, the exact Wronskian identity
   `W(U(a, b), M(a, b))(z) = Γ(b) / Γ(a) * exp z * z ^ (-b)` for all real `a, b` with
   `b + n ≠ 0` (`n : ℕ`) on `{z : ℂ | 0 < z.re}`, vanishing at `a = -n`, global `ℂ`-linear
   independence when `a, b ∉ -ℕ`, and sharpness witnesses.

## Main declarations

* `Complex.kummerU_contiguous`, `Complex.kummerU_sub_one`.
* `Complex.kummerUExt`, `Complex.kummerUExt_def`, `Complex.kummerUExt_eq_kummerU`,
  `Complex.kummerUExt_sub_one`, `Complex.kummerUExt_contiguous`, `Complex.hasDerivAt_kummerUExt`,
  `Complex.deriv_kummerUExt`, `Complex.kummerUExt_sub_one_deriv`, `Complex.kummerUExt_ode`,
  `Complex.kummerUExt_ofReal_im`, `Complex.kummerUExt_zero_left`,
  `Complex.kummerUExt_add_one_middle`, `Complex.kummerUExt_neg_natCast_eq_genLaguerre`,
  `Complex.kummerUExt_neg_natCast_eq_mul_kummerM`, `Complex.kummerUExt_neg_natCast_eq_kummerM`.
* `Complex.regularizedHGFun_singleton_sub_one`, `Complex.kummerM_sub_one_eq`,
  `Complex.regularizedHGFun_singleton_contiguous`, `Complex.kummerM_contiguous_middle`,
  `Complex.kummerWronskian_eq`, `Complex.kummerWronskian_one_eq`,
  `Complex.kummerWronskian_neg_natCast_eq_zero`, `Complex.linearIndependent_kummerM_kummerUExt`,
  `Complex.kummerUExt_zero_one_one`, `Complex.kummerWronskian_one_one_one`,
  `Complex.kummerWronskian_neg_one_one_one_and_not_linearIndependent`.
-/

public section

noncomputable section

open Filter Set MeasureTheory
open scoped Nat Topology

namespace Complex

/-! ### Part 1: Laplace-Integral Contiguous and Step-Down Identities for `Complex.kummerU` -/

section KummerUIntegrals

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
    ((continuousOn_tricomi_kernel z (a - 1) (b - a - 1)).aestronglyMeasurable
      measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
  rw [norm_mul, norm_mul, norm_exp_neg_mul_real,
    Complex.norm_cpow_eq_rpow_re_of_pos ht, norm_one_add_ofReal_cpow ht]
  simp only [sub_re, one_re]
  calc Real.exp (-(z.re * t)) * t ^ (a.re - 1) * (1 + t) ^ (b.re - a.re - 1)
      ≤ Real.exp (-(z.re * t)) * t ^ (a.re - 1) * (C * Real.exp (z.re / 2 * t)) := by
        gcongr; simpa [sub_re, one_re] using hbound t ht
    _ = C * (t ^ (a.re - 1) * (Real.exp (-(z.re * t)) * Real.exp (z.re / 2 * t))) := by ring
    _ = C * (t ^ (a.re - 1) * Real.exp (-(z.re / 2 * t))) := by
        rw [← Real.exp_add]; congr 3; ring

/-- **Contiguous relation** for Tricomi's `U` in the second parameter: for `0 < a.re` and
`0 < z.re`, `U(a, b + 1, z) - U(a, b, z) = a * U(a + 1, b + 1, z)`. -/
theorem kummerU_contiguous {a : ℂ} (ha : 0 < a.re) (b : ℂ) {z : ℂ} (hz : 0 < z.re) :
    kummerU a (b + 1) z - kummerU a b z = a * kummerU (a + 1) (b + 1) z := by
  have ha0 : a ≠ 0 := fun h ↦ by simp [h] at ha
  have hΓ : Gamma a ≠ 0 := Gamma_ne_zero_of_re_pos ha
  have hI1 := integrableOn_tricomi_integrand ha hz (b := b + 1)
  have hI0 := integrableOn_tricomi_integrand ha hz (b := b)
  rw [kummerU_def, kummerU_def, kummerU_def, Gamma_add_one a ha0, ← mul_sub,
    ← integral_sub hI1 hI0]
  have hcongr :
      (∫ t in Ioi (0 : ℝ),
        (exp (-z * t) * (t : ℂ) ^ (a - 1) * (1 + (t : ℂ)) ^ (b + 1 - a - 1) -
          exp (-z * t) * (t : ℂ) ^ (a - 1) * (1 + (t : ℂ)) ^ (b - a - 1))) =
      ∫ t in Ioi (0 : ℝ),
        exp (-z * t) * (t : ℂ) ^ (a + 1 - 1) * (1 + (t : ℂ)) ^ (b + 1 - (a + 1) - 1) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
    have htp : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr ht.ne'
    have h1tp : (1 : ℂ) + (t : ℂ) ≠ 0 := fun h ↦ by
      have hre := congrArg Complex.re h; simp at hre; linarith
    have h1pow : (1 + (t : ℂ)) ^ (b + 1 - a - 1) =
        (1 + (t : ℂ)) * (1 + (t : ℂ)) ^ (b - a - 1) := by
      nth_rw 2 [← cpow_one (1 + (t : ℂ))]
      rw [← cpow_add _ _ h1tp]; congr 1; ring
    have htpow : (t : ℂ) ^ (a + 1 - 1) = (t : ℂ) * (t : ℂ) ^ (a - 1) := by
      nth_rw 2 [← cpow_one (t : ℂ)]
      rw [← cpow_add _ _ htp]; congr 1; ring
    rw [h1pow, show b + 1 - (a + 1) - 1 = b - a - 1 by ring, htpow]
    ring
  rw [hcongr]
  field_simp [ha0, hΓ]

/-- **Laplace-integral step-down recurrence** for Tricomi's `U` in the first parameter: for
`1 < a.re` and `0 < z.re`,
`U(a - 1, b, z) = (z + a - b) * U(a, b, z) + a * z * U(a + 1, b + 1, z)`. -/
theorem kummerU_sub_one {a : ℂ} (ha : 1 < a.re) (b : ℂ) {z : ℂ} (hz : 0 < z.re) :
    kummerU (a - 1) b z =
      (z + a - b) * kummerU a b z + a * z * kummerU (a + 1) (b + 1) z := by
  have ha0 : a ≠ 0 := fun h ↦ by simp [h] at ha; norm_num at ha
  have ham1_re : 0 < (a - 1).re := by simp; linarith
  have ham1 : a - 1 ≠ 0 := fun h ↦ by simp [h] at ham1_re
  have ha_re : 0 < a.re := lt_trans zero_lt_one ha
  have ha1_re : 0 < (a + 1).re := by simp; linarith
  have hΓm1 : Gamma (a - 1) ≠ 0 := Gamma_ne_zero_of_re_pos ham1_re
  let I₀ := ∫ t in Ioi (0 : ℝ),
    exp (-z * t) * (t : ℂ) ^ (a - 1 - 1) * (1 + (t : ℂ)) ^ (b - (a - 1) - 1)
  let I₁ := ∫ t in Ioi (0 : ℝ),
    exp (-z * t) * (t : ℂ) ^ (a - 1) * (1 + (t : ℂ)) ^ (b - a - 1)
  let I₂ := ∫ t in Ioi (0 : ℝ),
    exp (-z * t) * (t : ℂ) ^ (a + 1 - 1) * (1 + (t : ℂ)) ^ (b + 1 - (a + 1) - 1)
  let g : ℝ → ℂ := fun t ↦
    if t ≤ 0 then 0 else exp (-z * t) * (t : ℂ) ^ (a - 1) * (1 + (t : ℂ)) ^ (b - a)
  let g' : ℝ → ℂ := fun t ↦
    (-z) * (exp (-z * t) * (t : ℂ) ^ (a + 1 - 1) * (1 + (t : ℂ)) ^ (b + 1 - (a + 1) - 1)) +
      (b - a - z) * (exp (-z * t) * (t : ℂ) ^ (a - 1) * (1 + (t : ℂ)) ^ (b - a - 1)) +
      (a - 1) * (exp (-z * t) * (t : ℂ) ^ (a - 1 - 1) * (1 + (t : ℂ)) ^ (b - (a - 1) - 1))
  have hg_cont : ContinuousWithinAt g (Ici 0) 0 := by
    rw [ContinuousWithinAt, show g 0 = 0 by simp [g], Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    have hlim : Tendsto
        (fun t : ℝ ↦ Real.exp (-(z.re * t)) * t ^ (a.re - 1) * (1 + t) ^ (b - a).re)
        (𝓝[>] 0) (𝓝 0) := by
      have h1 : Tendsto (fun t : ℝ ↦ Real.exp (-(z.re * t))) (𝓝[>] 0) (𝓝 1) := by
        simpa using ((by fun_prop : Continuous fun t : ℝ ↦ Real.exp (-(z.re * t))).tendsto
          (0 : ℝ)).mono_left nhdsWithin_le_nhds
      have h2 : Tendsto (fun t : ℝ ↦ t ^ (a.re - 1)) (𝓝[>] 0) (𝓝 0) := by
        have hpos : 0 < a.re - 1 := sub_pos.mpr ha
        simpa [Real.zero_rpow hpos.ne'] using
          (Real.continuousAt_rpow_const 0 (a.re - 1) (Or.inr hpos.le)).tendsto.mono_left
            nhdsWithin_le_nhds
      have h3 : Tendsto (fun t : ℝ ↦ (1 + t) ^ (b - a).re) (𝓝[>] 0) (𝓝 1) := by
        simpa using (((continuous_const.add continuous_id).continuousAt.rpow continuousAt_const
          (Or.inl (by norm_num : (1 : ℝ) + 0 ≠ 0)))).tendsto.mono_left nhdsWithin_le_nhds
      simpa using (h1.mul h2).mul h3
    obtain ⟨δ, hδ, hδ_bd⟩ := Metric.tendsto_nhdsWithin_nhds.mp hlim ε hε
    refine ⟨δ, hδ, fun t (ht : 0 ≤ t) hdist ↦ ?_⟩
    rcases eq_or_lt_of_le ht with rfl | ht0
    · simpa [g] using hε
    · have hnorm :
          ‖g t‖ = Real.exp (-(z.re * t)) * t ^ (a.re - 1) * (1 + t) ^ (b - a).re := by
        simp only [g, not_le.mpr ht0, ↓reduceIte, norm_mul, norm_exp_neg_mul_real,
          Complex.norm_cpow_eq_rpow_re_of_pos ht0, norm_one_add_ofReal_cpow ht0, sub_re, one_re]
      rw [dist_zero_right, hnorm]
      have hlt := hδ_bd ht0 hdist
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg
        (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg ht0.le _))
        (Real.rpow_nonneg (by linarith) _))] at hlt
  have hg_deriv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt g (g' t) t := fun t (ht : 0 < t) ↦ by
    have hev : g =ᶠ[𝓝 t] fun s : ℝ ↦
        exp (-z * (s : ℂ)) * (s : ℂ) ^ (a - 1) * (1 + (s : ℂ)) ^ (b - a) := by
      filter_upwards [isOpen_Ioi.mem_nhds ht] with s (hs : 0 < s)
      simp only [g, not_le.mpr hs, ↓reduceIte]
    refine HasDerivAt.congr_of_eventuallyEq ?_ hev
    have hd_exp : HasDerivAt (fun s : ℝ ↦ exp (-z * (s : ℂ))) (-z * exp (-z * t)) t :=
      ((by simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (-z) :
        HasDerivAt (fun s : ℝ ↦ -z * (s : ℂ)) (-z) t).cexp).congr_deriv (by ring)
    have hd_ta : HasDerivAt (fun s : ℝ ↦ (s : ℂ) ^ (a - 1))
        ((a - 1) * (t : ℂ) ^ (a - 1 - 1)) t := by
      simpa [Function.comp_def] using ((hasDerivAt_id (t : ℂ)).cpow_const (c := a - 1)
        (Or.inl (by simpa using ht))).comp_ofReal
    have hd_1t : HasDerivAt (fun s : ℝ ↦ (1 + (s : ℂ)) ^ (b - a))
        ((b - a) * (1 + (t : ℂ)) ^ (b - a - 1)) t := by
      simpa [Function.comp_def] using (((hasDerivAt_id (t : ℂ)).const_add 1).cpow_const
        (c := b - a) (Or.inl (by simp; linarith))).comp_ofReal
    refine ((hd_exp.fun_mul hd_ta).fun_mul hd_1t).congr_deriv ?_
    have htp : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr ht.ne'
    have h1tp : (1 : ℂ) + (t : ℂ) ≠ 0 := fun h ↦ by
      have hre := congrArg Complex.re h; simp at hre; linarith
    have h1t_pow : (1 + (t : ℂ)) ^ (b - a) = (1 + (t : ℂ)) * (1 + (t : ℂ)) ^ (b - a - 1) := by
      nth_rw 2 [← cpow_one (1 + (t : ℂ))]
      rw [← cpow_add _ _ h1tp]; congr 1; ring
    have hta1 : (t : ℂ) ^ (a + 1 - 1) = (t : ℂ) * (t : ℂ) ^ (a - 1) := by
      nth_rw 2 [← cpow_one (t : ℂ)]
      rw [← cpow_add _ _ htp]; congr 1; ring
    dsimp only [g']
    rw [show b + 1 - (a + 1) - 1 = b - a - 1 by ring,
      show b - (a - 1) - 1 = b - a by ring, h1t_pow, hta1]
    ring
  have hg_top : Tendsto g atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    obtain ⟨C, _, hbound⟩ := one_add_rpow_le_const_mul_exp (half_pos hz) (b - a).re
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      (by simpa using (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (a.re - 1) (z.re / 2)
        (half_pos hz)).const_mul C)
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t (ht : 0 < t)
    simp only [g, not_le.mpr ht, ↓reduceIte, norm_mul, norm_exp_neg_mul_real,
      Complex.norm_cpow_eq_rpow_re_of_pos ht, norm_one_add_ofReal_cpow ht, sub_re, one_re]
    calc Real.exp (-(z.re * t)) * t ^ (a.re - 1) * (1 + t) ^ (b - a).re
        ≤ Real.exp (-(z.re * t)) * t ^ (a.re - 1) * (C * Real.exp (z.re / 2 * t)) := by
          gcongr; exact hbound t ht
      _ = C * (t ^ (a.re - 1) * (Real.exp (-(z.re * t)) * Real.exp (z.re / 2 * t))) := by ring
      _ = C * (t ^ (a.re - 1) * Real.exp (-(z.re / 2 * t))) := by
          rw [← Real.exp_add]; congr 3; ring
  have hI₀ := integrableOn_tricomi_integrand ham1_re hz (b := b)
  have hI₁ := integrableOn_tricomi_integrand ha_re hz (b := b)
  have hI₂ := integrableOn_tricomi_integrand ha1_re hz (b := b + 1)
  have hg'_int : IntegrableOn g' (Ioi 0) :=
    ((hI₂.const_mul (-z)).add (hI₁.const_mul (b - a - z))).add (hI₀.const_mul (a - 1))
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto hg_cont hg_deriv hg'_int hg_top
  simp only [g, le_refl, ↓reduceIte, sub_zero] at hftc
  have hsum : ∫ t in Ioi (0 : ℝ), g' t = (-z) * I₂ + (b - a - z) * I₁ + (a - 1) * I₀ := by
    have h1 := integral_add ((hI₂.const_mul (-z)).add (hI₁.const_mul (b - a - z)))
      (hI₀.const_mul (a - 1))
    have h2 := integral_add (hI₂.const_mul (-z)) (hI₁.const_mul (b - a - z))
    simp only [Pi.add_apply, integral_const_mul] at h1 h2
    rw [h1, h2]
  have hrel : (-z) * I₂ + (b - a - z) * I₁ + (a - 1) * I₀ = 0 := by rw [← hsum, hftc]
  rw [kummerU_def, kummerU_def, kummerU_def]
  have hGa : Gamma a = (a - 1) * Gamma (a - 1) := by
    simpa [sub_add_cancel] using Gamma_add_one (a - 1) ham1
  have hGa1 : Gamma (a + 1) = a * ((a - 1) * Gamma (a - 1)) := by
    rw [Gamma_add_one a ha0, hGa]
  change (Gamma (a - 1))⁻¹ * I₀ =
    (z + a - b) * ((Gamma a)⁻¹ * I₁) + a * z * ((Gamma (a + 1))⁻¹ * I₂)
  rw [hGa, hGa1]
  have hgoal : (Gamma (a - 1))⁻¹ * I₀ -
      ((z + a - b) * (((a - 1) * Gamma (a - 1))⁻¹ * I₁) +
        a * z * ((a * ((a - 1) * Gamma (a - 1)))⁻¹ * I₂)) =
      ((a - 1) * Gamma (a - 1))⁻¹ * ((-z) * I₂ + (b - a - z) * I₁ + (a - 1) * I₀) := by
    field_simp [ha0, ham1, hΓm1]; ring
  rw [← sub_eq_zero, hgoal, hrel, mul_zero]

end KummerUIntegrals

/-! ### Part 2: Analytic Step-Down Continuation `Complex.kummerUExt` -/

section KummerUExt

/-- Analytic step-down continuation of Tricomi's confluent hypergeometric function `U(a, b, z)`
to all first parameters `a : ℂ` on the right half-plane `{z : ℂ | 0 < z.re}`, defined by
well-founded step-down recursion using `U(a, b, z) = (z + a + 1 - b) * U(a + 1, b, z) +
(a + 1) * z * U(a + 2, b + 1, z)` whenever `a.re ≤ 0`. -/
def kummerUExt (a b z : ℂ) : ℂ :=
  if 0 < a.re then kummerU a b z
  else (z + (a + 1) - b) * kummerUExt (a + 1) b z +
    (a + 1) * z * kummerUExt (a + 2) (b + 1) z
termination_by Nat.floor (max 0 (1 - a.re))
decreasing_by
  · have h1 : (0 : ℝ) ≤ -a.re := by linarith
    have hlt : Nat.floor (max 0 (1 - (a + 1).re)) + 1 = Nat.floor (max 0 (1 - a.re)) := by
      rw [add_re, one_re, max_eq_right (by linarith), max_eq_right (by linarith),
        show (1 : ℝ) - (a.re + 1) = -a.re by ring, ← Nat.floor_add_one h1]
      congr 1; ring
    omega
  · have h1 : (0 : ℝ) ≤ -a.re := by linarith
    have hle2 : max 0 (1 - (a + 2).re) ≤ -a.re := by
      rw [add_re, show (2 : ℂ).re = 2 from rfl]
      exact max_le h1 (by linarith)
    have hm := Nat.floor_mono hle2
    have hlt : Nat.floor (-a.re) + 1 = Nat.floor (max 0 (1 - a.re)) := by
      rw [max_eq_right (by linarith), ← Nat.floor_add_one h1]
      congr 1; ring
    omega

/-- Defining step-down recurrence equation for `Complex.kummerUExt`. -/
theorem kummerUExt_def (a b z : ℂ) :
    kummerUExt a b z =
      if 0 < a.re then kummerU a b z
      else (z + (a + 1) - b) * kummerUExt (a + 1) b z +
        (a + 1) * z * kummerUExt (a + 2) (b + 1) z := by
  rw [kummerUExt]

/-- On `0 < a.re`, `Complex.kummerUExt a b z` agrees with the Laplace-integral definition
`Complex.kummerU a b z`. -/
theorem kummerUExt_eq_kummerU {a : ℂ} (ha : 0 < a.re) (b z : ℂ) :
    kummerUExt a b z = kummerU a b z := by
  rw [kummerUExt_def]
  exact ite_eq_left_iff.mpr fun h ↦ absurd ha h

/-- **Step-down recurrence** for `Complex.kummerUExt`: for all `a, b : ℂ` and `0 < z.re`,
`kummerUExt (a - 1) b z =`
`(z + a - b) * kummerUExt a b z + a * z * kummerUExt (a + 1) (b + 1) z`. -/
theorem kummerUExt_sub_one (a b : ℂ) {z : ℂ} (hz : 0 < z.re) :
    kummerUExt (a - 1) b z =
      (z + a - b) * kummerUExt a b z + a * z * kummerUExt (a + 1) (b + 1) z := by
  by_cases ha : 0 < (a - 1).re
  · have ha0 : 0 < a.re := by simp at ha; linarith
    have ha1 : 0 < (a + 1).re := by simp; linarith
    rw [kummerUExt_eq_kummerU ha b z, kummerUExt_eq_kummerU ha0 b z,
      kummerUExt_eq_kummerU ha1 (b + 1) z]
    exact kummerU_sub_one (by simpa using ha) b hz
  · rw [kummerUExt_def (a - 1) b z]
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h ha), show a - 1 + 1 = a by ring,
      show a - 1 + 2 = a + 1 by ring]

private lemma kummerUExt_contiguous_aux :
    ∀ n : ℕ, ∀ a b : ℂ, 0 < a.re + n → ∀ {z : ℂ}, 0 < z.re →
      kummerUExt a (b + 1) z - kummerUExt a b z = a * kummerUExt (a + 1) (b + 1) z
  | 0, a, b, ha, z, hz => by
    have ha0 : 0 < a.re := by simpa using ha
    have ha1 : 0 < (a + 1).re := by simp; linarith
    rw [kummerUExt_eq_kummerU ha0 (b + 1) z, kummerUExt_eq_kummerU ha0 b z,
      kummerUExt_eq_kummerU ha1 (b + 1) z]
    exact kummerU_contiguous ha0 b hz
  | n + 1, a, b, ha, z, hz => by
    have ha1 : 0 < (a + 1).re + n := by simp; push_cast at ha; linarith
    have ha2 : 0 < (a + 2).re + n := by simp; push_cast at ha; linarith
    have ih1 := kummerUExt_contiguous_aux n (a + 1) b ha1 hz
    have ih2 := kummerUExt_contiguous_aux n (a + 2) (b + 1) ha2 hz
    have hs0 := kummerUExt_sub_one (a + 1) b hz
    have hs1 := kummerUExt_sub_one (a + 1) (b + 1) hz
    have hs2 := kummerUExt_sub_one (a + 2) (b + 1) hz
    rw [show a + 1 + 1 = a + 2 by ring] at ih1
    rw [show a + 2 + 1 = a + 3 by ring] at ih2
    rw [show a + 1 - 1 = a by ring, show a + 1 + 1 = a + 2 by ring] at hs0 hs1
    rw [show a + 2 - 1 = a + 1 by ring, show a + 2 + 1 = a + 3 by ring] at hs2
    linear_combination hs1 - hs0 + (z + a + 1 - b) * ih1 + (a + 1) * z * ih2 - (a + 1) * hs2

/-- **Contiguous relation** for `Complex.kummerUExt`: for all `a, b : ℂ` and `0 < z.re`,
`kummerUExt a (b + 1) z - kummerUExt a b z = a * kummerUExt (a + 1) (b + 1) z`. -/
theorem kummerUExt_contiguous (a b : ℂ) {z : ℂ} (hz : 0 < z.re) :
    kummerUExt a (b + 1) z - kummerUExt a b z = a * kummerUExt (a + 1) (b + 1) z := by
  obtain ⟨n, hn⟩ := exists_nat_gt (-a.re)
  exact kummerUExt_contiguous_aux n a b (by linarith) hz

private lemma hasDerivAt_kummerUExt_aux :
    ∀ n : ℕ, ∀ a b : ℂ, 0 < a.re + n → ∀ {z : ℂ}, 0 < z.re →
      HasDerivAt (kummerUExt a b) (-a * kummerUExt (a + 1) (b + 1) z) z
  | 0, a, b, ha, z, hz => by
    have ha0 : 0 < a.re := by simpa using ha
    have ha1 : 0 < (a + 1).re := by simp; linarith
    have hfun : kummerUExt a b = kummerU a b := funext fun w ↦ kummerUExt_eq_kummerU ha0 b w
    rw [hfun, kummerUExt_eq_kummerU ha1 (b + 1) z]
    exact hasDerivAt_kummerU ha0 b hz
  | n + 1, a, b, ha, z, hz => by
    have ha1 : 0 < (a + 1).re + n := by simp; push_cast at ha; linarith
    have ha2 : 0 < (a + 2).re + n := by simp; push_cast at ha; linarith
    have hd1 := hasDerivAt_kummerUExt_aux n (a + 1) b ha1 hz
    have hd2 := hasDerivAt_kummerUExt_aux n (a + 2) (b + 1) ha2 hz
    have hlin1 : HasDerivAt (fun w : ℂ ↦ w + (a + 1) - b) 1 z := by
      simpa using ((hasDerivAt_id z).add_const (a + 1)).sub_const b
    have hlin2 : HasDerivAt (fun w : ℂ ↦ (a + 1) * w) (a + 1) z := by
      simpa using (hasDerivAt_id z).const_mul (a + 1)
    have hev : kummerUExt a b =ᶠ[𝓝 z] fun w ↦
        (w + (a + 1) - b) * kummerUExt (a + 1) b w +
          (a + 1) * w * kummerUExt (a + 2) (b + 1) w := by
      filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hz] with w hw
      have h := kummerUExt_sub_one (a + 1) b hw
      rwa [show a + 1 - 1 = a by ring, show a + 1 + 1 = a + 2 by ring] at h
    refine (((hlin1.fun_mul hd1).fun_add (hlin2.fun_mul hd2)).congr_of_eventuallyEq
      hev).congr_deriv ?_
    have hc := kummerUExt_contiguous (a + 1) b hz
    have hs := kummerUExt_sub_one (a + 2) (b + 1) hz
    simp only [show a + 1 + 1 = a + 2 by ring, show a + 2 - 1 = a + 1 by ring,
      show a + 2 + 1 = a + 3 by ring, show b + 1 + 1 = b + 2 by ring] at hd1 hd2 hc hs ⊢
    linear_combination -hc + (a + 1) * hs

/-- Complex derivative of `Complex.kummerUExt a b` on `{z : ℂ | 0 < z.re}` for all
`a, b : ℂ`: `HasDerivAt (kummerUExt a b) (-a * kummerUExt (a + 1) (b + 1) z) z`. -/
theorem hasDerivAt_kummerUExt (a b : ℂ) {z : ℂ} (hz : 0 < z.re) :
    HasDerivAt (kummerUExt a b) (-a * kummerUExt (a + 1) (b + 1) z) z := by
  obtain ⟨n, hn⟩ := exists_nat_gt (-a.re)
  exact hasDerivAt_kummerUExt_aux n a b (by linarith) hz

/-- Derivative formula
`deriv (Complex.kummerUExt a b) z = -a * Complex.kummerUExt (a + 1) (b + 1) z`
for all `a, b : ℂ` and `0 < z.re`. -/
theorem deriv_kummerUExt (a b : ℂ) {z : ℂ} (hz : 0 < z.re) :
    deriv (kummerUExt a b) z = -a * kummerUExt (a + 1) (b + 1) z :=
  (hasDerivAt_kummerUExt a b hz).deriv

/-- Derivative form of the step-down recurrence for `Complex.kummerUExt`: for all `a, b : ℂ` and
`0 < z.re`,
`kummerUExt (a - 1) b z = (z + a - b) * kummerUExt a b z - z * deriv (kummerUExt a b) z`. -/
theorem kummerUExt_sub_one_deriv (a b : ℂ) {z : ℂ} (hz : 0 < z.re) :
    kummerUExt (a - 1) b z =
      (z + a - b) * kummerUExt a b z - z * deriv (kummerUExt a b) z := by
  rw [kummerUExt_sub_one a b hz, deriv_kummerUExt a b hz]
  ring

private lemma kummerUExt_deriv_sub_one (a b : ℂ) {z : ℂ} (hz : 0 < z.re) :
    deriv (kummerUExt (a - 1) b) z =
      -(a - 1) * (kummerUExt a b z - deriv (kummerUExt a b) z) := by
  have hc := kummerUExt_contiguous a b hz
  rw [deriv_kummerUExt (a - 1) b hz, deriv_kummerUExt a b hz, show a - 1 + 1 = a by ring]
  linear_combination -(a - 1) * hc

private lemma kummerUExt_ode_aux :
    ∀ n : ℕ, ∀ a b : ℂ, 0 < a.re + n → ∀ {z : ℂ}, 0 < z.re →
      z * deriv (deriv (kummerUExt a b)) z + (b - z) * deriv (kummerUExt a b) z -
        a * kummerUExt a b z = 0
  | 0, a, b, ha, z, hz => by
    have ha0 : 0 < a.re := by simpa using ha
    have hev0 : kummerUExt a b =ᶠ[𝓝 z] kummerU a b :=
      Eventually.of_forall fun w ↦ kummerUExt_eq_kummerU ha0 b w
    have hev1 : deriv (kummerUExt a b) =ᶠ[𝓝 z] deriv (kummerU a b) := by
      filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hz] with w hw
      rw [deriv_kummerUExt a b hw, deriv_kummerU ha0 b hw,
        kummerUExt_eq_kummerU (by simp; linarith) (b + 1) w]
    rw [hev1.deriv_eq, hev0.deriv_eq, hev0.eq_of_nhds]
    exact kummerU_ode ha0 b hz
  | n + 1, a, b, ha, z, hz => by
    have ha1 : 0 < (a + 1).re + n := by simp; push_cast at ha; linarith
    have ih := kummerUExt_ode_aux n (a + 1) b ha1 hz
    have hstep0 := kummerUExt_sub_one_deriv (a + 1) b hz
    have hstep1 := kummerUExt_deriv_sub_one (a + 1) b hz
    have hev1 : deriv (kummerUExt a b) =ᶠ[𝓝 z]
        fun w ↦ -a * (kummerUExt (a + 1) b w - deriv (kummerUExt (a + 1) b) w) := by
      filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hz] with w hw
      have h := kummerUExt_deriv_sub_one (a + 1) b hw
      rwa [show a + 1 - 1 = a by ring] at h
    have hdiff1 : DifferentiableAt ℂ (kummerUExt (a + 1) b) z :=
      (hasDerivAt_kummerUExt (a + 1) b hz).differentiableAt
    have hdiff2 : DifferentiableAt ℂ (deriv (kummerUExt (a + 1) b)) z := by
      have hevd : deriv (kummerUExt (a + 1) b) =ᶠ[𝓝 z]
          fun w ↦ -(a + 1) * kummerUExt (a + 2) (b + 1) w := by
        filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hz] with w hw
        rw [deriv_kummerUExt (a + 1) b hw, show a + 1 + 1 = a + 2 by ring]
      have hd := (hasDerivAt_kummerUExt (a + 2) (b + 1) hz).const_mul (-(a + 1))
      exact (hd.congr_of_eventuallyEq hevd).differentiableAt
    have hd2 : deriv (deriv (kummerUExt a b)) z =
        -a * (deriv (kummerUExt (a + 1) b) z - deriv (deriv (kummerUExt (a + 1) b)) z) := by
      rw [hev1.deriv_eq, ((hdiff1.hasDerivAt.fun_sub hdiff2.hasDerivAt).const_mul (-a)).deriv]
    rw [show a + 1 - 1 = a by ring] at hstep0 hstep1
    rw [hd2, hstep1, hstep0]
    linear_combination a * ih

/-- **Kummer's confluent differential equation** for `Complex.kummerUExt`: for all `a, b : ℂ` and
`0 < z.re`, `z * U''(z) + (b - z) * U'(z) - a * U(z) = 0`. -/
theorem kummerUExt_ode (a b : ℂ) {z : ℂ} (hz : 0 < z.re) :
    z * deriv (deriv (kummerUExt a b)) z + (b - z) * deriv (kummerUExt a b) z -
      a * kummerUExt a b z = 0 := by
  obtain ⟨n, hn⟩ := exists_nat_gt (-a.re)
  exact kummerUExt_ode_aux n a b (by linarith) hz

private lemma kummerUExt_ofReal_im_aux :
    ∀ n : ℕ, ∀ a b x : ℝ, Nat.floor (max 0 (1 - a)) = n →
      (kummerUExt (a : ℂ) (b : ℂ) (x : ℂ)).im = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro a b x hn
    rw [kummerUExt_def]
    split_ifs with ha
    · exact kummerU_ofReal_im a b x
    · have hare : a ≤ 0 := by simpa using ha
      have h1 : (0 : ℝ) ≤ -a := by linarith
      have hn_eq : Nat.floor (-a) + 1 = n := by
        rw [← hn, max_eq_right (by linarith), ← Nat.floor_add_one h1]
        congr 1; ring
      have ha1 : Nat.floor (max 0 (1 - (a + 1))) < n := by
        rw [max_eq_right (by linarith), show (1 : ℝ) - (a + 1) = -a by ring]; omega
      have ha2 : Nat.floor (max 0 (1 - (a + 2))) < n := by
        have hm := Nat.floor_mono (max_le h1 (by linarith : 1 - (a + 2) ≤ -a))
        omega
      have ih1 := ih _ ha1 (a + 1) b x rfl
      have ih2 := ih _ ha2 (a + 2) (b + 1) x rfl
      rw [show (a : ℂ) + 1 = ((a + 1 : ℝ) : ℂ) by push_cast; rfl,
        show (a : ℂ) + 2 = ((a + 2 : ℝ) : ℂ) by push_cast; rfl,
        show (b : ℂ) + 1 = ((b + 1 : ℝ) : ℂ) by push_cast; rfl,
        show (x : ℂ) + ((a + 1 : ℝ) : ℂ) - (b : ℂ) = ((x + (a + 1) - b : ℝ) : ℂ) by
          push_cast; ring,
        show ((a + 1 : ℝ) : ℂ) * (x : ℂ) = (((a + 1) * x : ℝ) : ℂ) by push_cast; rfl]
      simp only [add_im, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero, ih1, ih2, mul_zero]

/-- For real `a`, `b`, and `x`, `Complex.kummerUExt a b x` is real. -/
theorem kummerUExt_ofReal_im (a b x : ℝ) : (kummerUExt (a : ℂ) (b : ℂ) (x : ℂ)).im = 0 :=
  kummerUExt_ofReal_im_aux _ a b x rfl

/-- Zero first-parameter evaluation `Complex.kummerUExt 0 b z = 1` for all `b : ℂ` and
`0 < z.re`. -/
theorem kummerUExt_zero_left (b : ℂ) {z : ℂ} (hz : 0 < z.re) : kummerUExt 0 b z = 1 := by
  have hstep := kummerUExt_sub_one 1 b hz
  rw [sub_self, show (1 : ℂ) + 1 = 2 by ring] at hstep
  have h1re : 0 < (1 : ℂ).re := by simp
  have h2re : 0 < (2 : ℂ).re := by simp
  rw [kummerUExt_eq_kummerU h1re b z, kummerUExt_eq_kummerU h2re (b + 1) z,
    kummerU_def, kummerU_def] at hstep
  have hG2 : Gamma (2 : ℂ) = 1 := by
    rw [show (2 : ℂ) = 1 + 1 by norm_num, Gamma_add_one 1 one_ne_zero, Gamma_one, mul_one]
  simp only [Gamma_one, hG2, inv_one, one_mul, sub_self, cpow_zero, mul_one,
    show (2 : ℂ) - 1 = 1 by ring, cpow_one, show b + 1 - 2 - 1 = b - 2 by ring,
    show b - 1 - 1 = b - 2 by ring] at hstep
  let h : ℝ → ℂ := fun t ↦ -exp (-z * t) * (1 + (t : ℂ)) ^ (b - 1)
  let h' : ℝ → ℂ := fun t ↦
    (z + 1 - b) * (exp (-z * t) * (1 + (t : ℂ)) ^ (b - 2)) +
      z * (exp (-z * t) * (t : ℂ) * (1 + (t : ℂ)) ^ (b - 2))
  have hh_deriv : ∀ t ∈ Ici (0 : ℝ), HasDerivAt h (h' t) t := fun t (ht : 0 ≤ t) ↦ by
    have hd_exp : HasDerivAt (fun s : ℝ ↦ -exp (-z * (s : ℂ))) (z * exp (-z * t)) t := by
      have hd1 : HasDerivAt (fun s : ℝ ↦ -z * (s : ℂ)) (-z) t := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (-z)
      exact (hd1.cexp).neg.congr_deriv (by ring)
    have h1t_slit : (1 : ℂ) + (t : ℂ) ∈ slitPlane := by
      rw [Complex.mem_slitPlane_iff]
      left; simp only [add_re, one_re, ofReal_re]; linarith
    have hd_1t : HasDerivAt (fun s : ℝ ↦ (1 + (s : ℂ)) ^ (b - 1))
        ((b - 1) * (1 + (t : ℂ)) ^ (b - 2)) t := by
      have hd := ((hasDerivAt_id (t : ℂ)).const_add 1).cpow_const (c := b - 1) h1t_slit
      rw [show b - 1 - 1 = b - 2 by ring] at hd
      simpa [Function.comp_def] using hd.comp_ofReal
    refine (hd_exp.fun_mul hd_1t).congr_deriv ?_
    have h1tp : (1 : ℂ) + (t : ℂ) ≠ 0 := fun h0 ↦ by
      have hre := congrArg Complex.re h0; simp at hre; linarith
    have h1t_pow : (1 + (t : ℂ)) ^ (b - 1) = (1 + (t : ℂ)) * (1 + (t : ℂ)) ^ (b - 2) := by
      nth_rw 2 [← cpow_one (1 + (t : ℂ))]
      rw [← cpow_add _ _ h1tp]; congr 1; ring
    dsimp only [h']
    rw [h1t_pow]
    ring
  have hh_top : Tendsto h atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    obtain ⟨C, _, hbound⟩ := one_add_rpow_le_const_mul_exp (half_pos hz) (b - 1).re
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      (by simpa using (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 0 (z.re / 2)
        (half_pos hz)).const_mul C)
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t (ht : 0 < t)
    simp only [h, norm_mul, norm_neg, norm_exp_neg_mul_real, norm_one_add_ofReal_cpow ht]
    calc Real.exp (-(z.re * t)) * (1 + t) ^ (b - 1).re
        ≤ Real.exp (-(z.re * t)) * (C * Real.exp (z.re / 2 * t)) := by
          gcongr; exact hbound t ht
      _ = C * Real.exp (-(z.re / 2 * t)) := by
          rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
  have hI1 : IntegrableOn (fun t : ℝ ↦ exp (-z * t) * (1 + (t : ℂ)) ^ (b - 2)) (Ioi 0) := by
    simpa [show (1 : ℂ) - 1 = 0 by ring, show b - 1 - 1 = b - 2 by ring] using
      integrableOn_tricomi_integrand h1re hz (b := b)
  have hI2 : IntegrableOn
      (fun t : ℝ ↦ exp (-z * t) * (t : ℂ) * (1 + (t : ℂ)) ^ (b - 2)) (Ioi 0) := by
    simpa [show (2 : ℂ) - 1 = 1 by ring, show b + 1 - 2 - 1 = b - 2 by ring] using
      integrableOn_tricomi_integrand h2re hz (b := b + 1)
  have hh'_int : IntegrableOn h' (Ioi 0) :=
    (hI1.const_mul (z + 1 - b)).add (hI2.const_mul z)
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hh_deriv hh'_int hh_top
  have hh0 : h 0 = -1 := by simp [h]
  rw [hh0, zero_sub, neg_neg] at hftc
  have hsplit : ∫ t in Ioi (0 : ℝ), h' t =
      (z + 1 - b) * (∫ t in Ioi (0 : ℝ), exp (-z * t) * (1 + (t : ℂ)) ^ (b - 2)) +
        z * (∫ t in Ioi (0 : ℝ), exp (-z * t) * (t : ℂ) * (1 + (t : ℂ)) ^ (b - 2)) := by
    have ha := integral_add (hI1.const_mul (z + 1 - b)) (hI2.const_mul z)
    simp only [integral_const_mul] at ha
    exact ha
  rw [hstep, ← hsplit, hftc]

private lemma kummerUExt_add_one_middle_aux :
    ∀ n : ℕ, ∀ a : ℂ, 0 < a.re + n → ∀ {z : ℂ}, 0 < z.re →
      kummerUExt a (a + 1) z = z ^ (-a)
  | 0, a, ha, z, hz => by
    have ha0 : 0 < a.re := by simpa using ha
    rw [kummerUExt_eq_kummerU ha0 (a + 1) z]
    exact kummerU_add_one_middle ha0 hz
  | n + 1, a, ha, z, hz => by
    have ha1 : 0 < (a + 1).re + n := by simp; push_cast at ha; linarith
    have ih := kummerUExt_add_one_middle_aux n (a + 1) ha1 hz
    rw [show a + 1 + 1 = a + 2 by ring] at ih
    have hstep := kummerUExt_sub_one (a + 1) (a + 1) hz
    have hcontig := kummerUExt_contiguous (a + 1) (a + 1) hz
    rw [show a + 1 - 1 = a by ring, show a + 1 + 1 = a + 2 by ring,
      show z + (a + 1) - (a + 1) = z by ring] at hstep
    rw [show a + 1 + 1 = a + 2 by ring] at hcontig
    have hmul : kummerUExt a (a + 1) z = z * kummerUExt (a + 1) (a + 2) z := by
      linear_combination hstep - z * hcontig
    have hz0 : z ≠ 0 := fun h ↦ by simp [h] at hz
    rw [hmul, ih]
    nth_rw 1 [← cpow_one z]
    rw [← cpow_add _ _ hz0]
    congr 1; ring

/-- Exact closed-form evaluation for all `a : ℂ` and `0 < z.re`:
`Complex.kummerUExt a (a + 1) z = z ^ (-a)`. -/
theorem kummerUExt_add_one_middle (a : ℂ) {z : ℂ} (hz : 0 < z.re) :
    kummerUExt a (a + 1) z = z ^ (-a) := by
  obtain ⟨n, hn⟩ := exists_nat_gt (-a.re)
  exact kummerUExt_add_one_middle_aux n a (by linarith) hz

private lemma genLaguerre_add_one_sub {K : Type*} [Field K] [CharZero K] (α : K) (n : ℕ) :
    Polynomial.genLaguerre K (α + 1) (n + 1) - Polynomial.genLaguerre K α (n + 1) =
      Polynomial.genLaguerre K (α + 1) n := by
  ext k
  rw [Polynomial.coeff_sub, Polynomial.coeff_genLaguerre, Polynomial.coeff_genLaguerre,
    Polynomial.coeff_genLaguerre]
  split_ifs with hk1 hk
  · have hsub : n + 1 - k = (n - k) + 1 := by omega
    have hα : α + 1 + ((n + 1 : ℕ) : K) = α + ((n + 1 : ℕ) : K) + 1 := by push_cast; ring
    have hα' : α + ((n + 1 : ℕ) : K) = α + 1 + (n : K) := by push_cast; ring
    have hchoose : Ring.choose (α + ((n + 1 : ℕ) : K) + 1) (n - k + 1) =
        Ring.choose (α + ((n + 1 : ℕ) : K)) (n - k) +
          Ring.choose (α + ((n + 1 : ℕ) : K)) (n - k + 1) := by
      simpa using Ring.choose_succ_succ (α + ((n + 1 : ℕ) : K)) (n - k)
    rw [hsub, hα, hchoose, hα']
    ring
  · have hkn : k = n + 1 := by omega
    subst hkn
    simp
  · omega
  · simp

private lemma genLaguerre_succ_recurrence {K : Type*} [Field K] [CharZero K] (α : K) (n : ℕ) :
    Polynomial.C ((n : K) + 2) * Polynomial.genLaguerre K α (n + 2) =
      (Polynomial.C (α + n + 2) - Polynomial.X) * Polynomial.genLaguerre K α (n + 1) -
        Polynomial.X * Polynomial.genLaguerre K (α + 1) n := by
  have h1 := Polynomial.X_mul_derivative_genLaguerre_add_mul K α (n + 1)
  have h2 := Polynomial.derivative_genLaguerre_succ K α n
  have h3 := Polynomial.genLaguerre_ode K α (n + 1)
  have h4 := genLaguerre_add_one_sub α n
  have h4' : Polynomial.genLaguerre K (α + 1) (n + 1) =
      Polynomial.genLaguerre K α (n + 1) - (Polynomial.genLaguerre K α (n + 1)).derivative := by
    rw [h2]; linear_combination h4
  rw [h4', map_sub] at h1
  have hC : Polynomial.C (((n + 1 : ℕ) : K) + 1) = Polynomial.C ((n : K) + 2) := by
    congr 1; push_cast; ring
  have hCa : Polynomial.C (α + (n : K) + 2) =
      Polynomial.C (α + 1) + Polynomial.C ((n + 1 : ℕ) : K) := by
    rw [← map_add]; congr 1; push_cast; ring
  rw [hC, show (n + 1 + 1 : ℕ) = n + 2 from rfl] at h1
  rw [h2] at h1 h3
  rw [hCa]
  linear_combination -h1 - h3

/-- Generalized Laguerre identification for `Complex.kummerUExt` at nonpositive integer first
parameters: for every `n : ℕ`, `α : ℂ`, and `0 < z.re`,
`kummerUExt (-(n : ℂ)) (α + 1) z = (-1 : ℂ) ^ n * (n ! : ℂ) * (genLaguerre ℂ α n).eval z`. -/
theorem kummerUExt_neg_natCast_eq_genLaguerre (n : ℕ) (α : ℂ) {z : ℂ} (hz : 0 < z.re) :
    kummerUExt (-(n : ℂ)) (α + 1) z =
      (-1 : ℂ) ^ n * (n ! : ℂ) * (Polynomial.genLaguerre ℂ α n).eval z := by
  induction n using Nat.strong_induction_on generalizing α with
  | ind n ih =>
    cases n with
    | zero => simp [kummerUExt_zero_left (α + 1) hz]
    | succ m =>
      cases m with
      | zero =>
        have hstep := kummerUExt_sub_one 0 (α + 1) hz
        rw [zero_sub, kummerUExt_zero_left (α + 1) hz] at hstep
        simp [hstep, Polynomial.genLaguerre_one]
      | succ k =>
        have hstep := kummerUExt_sub_one (-((k + 1 : ℕ) : ℂ)) (α + 1) hz
        have heq1 : -((k + 1 : ℕ) : ℂ) - 1 = -((k + 2 : ℕ) : ℂ) := by push_cast; ring
        have heq2 : -((k + 1 : ℕ) : ℂ) + 1 = -((k : ℕ) : ℂ) := by push_cast; ring
        rw [heq1, heq2, show α + 1 + 1 = (α + 1) + 1 by ring] at hstep
        rw [ih (k + 1) (by omega) α, ih k (by omega) (α + 1)] at hstep
        have hrec := congrArg (Polynomial.eval z) (genLaguerre_succ_recurrence α k)
        simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C,
          Polynomial.eval_X] at hrec
        rw [hstep]
        have hfac1 : (((k + 2)! : ℕ) : ℂ) = ((k : ℂ) + 2) * (((k + 1)! : ℕ) : ℂ) := by
          rw [Nat.factorial_succ (k + 1)]; push_cast; ring
        have hfac0 : (((k + 1)! : ℕ) : ℂ) = ((k : ℂ) + 1) * ((k ! : ℕ) : ℂ) := by
          rw [Nat.factorial_succ k]; push_cast; ring
        rw [hfac1]
        have hpow2 : (-1 : ℂ) ^ (k + 2) = (-1 : ℂ) * (-1 : ℂ) ^ (k + 1) := by rw [pow_succ]; ring
        have hpow1 : (-1 : ℂ) ^ (k + 1) = (-1 : ℂ) * (-1 : ℂ) ^ k := by rw [pow_succ]; ring
        have hlhs : (-1 : ℂ) ^ (k + 2) * (((k : ℂ) + 2) * (((k + 1)! : ℕ) : ℂ)) *
            (Polynomial.genLaguerre ℂ α (k + 2)).eval z =
            (-1 : ℂ) ^ (k + 2) * (((k + 1)! : ℕ) : ℂ) *
              (((k : ℂ) + 2) * (Polynomial.genLaguerre ℂ α (k + 2)).eval z) := by ring
        rw [hlhs, hrec, hfac0, hpow2, hpow1]
        push_cast; ring

/-- Terminating Kummer-series identification for `Complex.kummerUExt` at `-n`: when
`b + k ≠ 0` for all `k < n`, `kummerUExt (-n) b z = (-1) ^ n * (b)_n * kummerM (-n) b z`. -/
theorem kummerUExt_neg_natCast_eq_mul_kummerM (n : ℕ) {b : ℂ} (hb : ∀ k < n, b + k ≠ 0)
    {z : ℂ} (hz : 0 < z.re) :
    kummerUExt (-(n : ℂ)) b z =
      (-1 : ℂ) ^ n * (ascPochhammer ℂ n).eval b * kummerM (-(n : ℂ)) b z := by
  have hlag := kummerUExt_neg_natCast_eq_genLaguerre n (b - 1) hz
  rw [sub_add_cancel] at hlag
  have hkm := Polynomial.genLaguerre_eval_eq_mul_kummerM n (α := b - 1)
    (fun k hk ↦ by simpa [sub_add_cancel] using hb k hk) z
  rw [sub_add_cancel] at hkm
  have hn_ne : (n ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  rw [hlag, hkm]
  field_simp [hn_ne]

/-- Specialization `b = 1` of the terminating identification:
`kummerUExt (-n) 1 z = (-1) ^ n * n! * kummerM (-n) 1 z` for `0 < z.re`. -/
theorem kummerUExt_neg_natCast_eq_kummerM (n : ℕ) {z : ℂ} (hz : 0 < z.re) :
    kummerUExt (-(n : ℂ)) 1 z = (-1 : ℂ) ^ n * (n ! : ℂ) * kummerM (-(n : ℂ)) 1 z := by
  have hb : ∀ k < n, (1 : ℂ) + k ≠ 0 := fun k _ h ↦ by
    have hre := congrArg Complex.re h
    simp only [add_re, one_re, natCast_re, zero_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) k]
  simpa using kummerUExt_neg_natCast_eq_mul_kummerM n hb hz

end KummerUExt

/-! ### Part 3: Kummer–Tricomi Wronskian and Linear Independence -/

section KummerWronskian

private lemma eval_ascPochhammer_succ_left (n : ℕ) (a : ℂ) :
    (ascPochhammer ℂ (n + 1)).eval a = a * (ascPochhammer ℂ n).eval (a + 1) := by
  have h1 : (Polynomial.X + 1 : Polynomial ℂ) =
      (Polynomial.X + 1 : Polynomial ℕ).map (algebraMap ℕ ℂ) := by simp
  rw [ascPochhammer_succ_left, Polynomial.eval_mul, Polynomial.eval_X, h1,
    ascPochhammer_eval_comp]
  simp

private lemma regularizedHGFunCoeff_singleton (a b : ℂ) (n : ℕ) :
    regularizedHGFunCoeff {a} {b} n = (ascPochhammer ℂ n).eval a / (n ! * Gamma (b + n)) := by
  simp [regularizedHGFunCoeff]

private lemma hasSum_mul_pow_shift_one (g : ℕ → ℂ) (z S : ℂ)
    (hg : HasSum (fun m : ℕ ↦ g m * z ^ m) S) :
    HasSum (fun n : ℕ ↦ if n = 0 then 0 else g (n - 1) * z ^ n) (z * S) := by
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.range_one, Finset.sum_singleton, ↓reduceIte, sub_zero, Nat.add_one_ne_zero,
    Nat.add_sub_cancel]
  exact (hg.mul_left z).congr_fun fun m ↦ by rw [pow_succ]; ring

/-- Step-down differential identity for regularized confluent hypergeometric functions:
`(z + a - b) * ₁F̃₁(a; b; z) - z * (₁F̃₁(a; b; ·))'(z) = (a - b) * ₁F̃₁(a - 1; b; z)`. -/
theorem regularizedHGFun_singleton_sub_one (a b z : ℂ) :
    (z + a - b) * regularizedHGFun {a} {b} z - z * deriv (regularizedHGFun {a} {b}) z =
      (a - b) * regularizedHGFun {a - 1} {b} z := by
  let c := regularizedHGFunCoeff {a} {b}
  have hf0 : HasSum (fun n : ℕ ↦ c n * z ^ n) (regularizedHGFun {a} {b} z) :=
    hasSum_regularizedHGFun (by simp) z
  have hf1 : HasSum (fun n : ℕ ↦ ((n : ℂ) + 1) * c (n + 1) * z ^ n)
      (deriv (regularizedHGFun {a} {b}) z) :=
    hasSum_deriv_regularizedHGFun (by simp) z
  have hzf0 : HasSum (fun n : ℕ ↦ (if n = 0 then 0 else c (n - 1)) * z ^ n)
      (z * regularizedHGFun {a} {b} z) := by
    refine (hasSum_mul_pow_shift_one c z _ hf0).congr_fun fun n ↦ ?_
    split_ifs <;> ring
  have hzf1 : HasSum (fun n : ℕ ↦ (n : ℂ) * c n * z ^ n)
      (z * deriv (regularizedHGFun {a} {b}) z) := by
    refine (hasSum_mul_pow_shift_one _ z _ hf1).congr_fun fun n ↦ ?_
    cases n with
    | zero => simp
    | succ m => simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]; push_cast; ring
  have hrhs := (hasSum_regularizedHGFun (a := {a - 1}) (b := {b}) (by simp) z).mul_left (a - b)
  have hcomb := (hzf0.add (hf0.mul_left (a - b))).sub hzf1
  have heq := hcomb.unique (hrhs.congr_fun fun n ↦ ?_)
  · linear_combination heq
  · cases n with
    | zero => simp [c, regularizedHGFunCoeff_singleton]
    | succ m =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      have hinv := one_div_Gamma_eq_self_mul_one_div_Gamma_add_one (b + m)
      have hm1 : ((m : ℂ) + 1) ≠ 0 := by norm_cast
      have hGm : (Gamma (b + m))⁻¹ = (b + m) * (Gamma (b + (m + 1 : ℕ)))⁻¹ := by
        simpa [Nat.cast_succ, add_assoc] using hinv
      dsimp only [c]
      rw [regularizedHGFunCoeff_singleton, regularizedHGFunCoeff_singleton,
        regularizedHGFunCoeff_singleton, ascPochhammer_succ_eval,
        eval_ascPochhammer_succ_left m (a - 1), sub_add_cancel, Nat.factorial_succ]
      simp only [div_eq_mul_inv, mul_inv]
      rw [hGm]; push_cast; field_simp [hm1]; ring

/-- Step-down differential identity for `Complex.kummerM`: whenever `b + n ≠ 0` for all `n : ℕ`,
`(z + a - b) * M(a, b, z) - z * M'(a, b, z) = (a - b) * M(a - 1, b, z)`. -/
theorem kummerM_sub_one_eq (a : ℂ) {b : ℂ} (hb : ∀ n : ℕ, b + n ≠ 0) (z : ℂ) :
    (z + a - b) * kummerM a b z - z * deriv (kummerM a b) z = (a - b) * kummerM (a - 1) b z := by
  have hd : deriv (kummerM a b) z = Gamma b * deriv (regularizedHGFun {a} {b}) z := by
    rw [funext (kummerM_eq_Gamma_mul_regularizedHGFun a hb), deriv_const_mul _
      (analyticOnNhd_regularizedHGFun_singleton a b z (Set.mem_univ z)).differentiableAt]
  rw [kummerM_eq_Gamma_mul_regularizedHGFun a hb z,
    kummerM_eq_Gamma_mul_regularizedHGFun (a - 1) hb z, hd]
  linear_combination Gamma b * regularizedHGFun_singleton_sub_one a b z

/-- Middle-parameter contiguous differential identity for regularized confluent hypergeometric
functions: `₁F̃₁(a; b; z) - (₁F̃₁(a; b; ·))'(z) = (b - a) * ₁F̃₁(a; b + 1; z)`. -/
theorem regularizedHGFun_singleton_contiguous (a b z : ℂ) :
    regularizedHGFun {a} {b} z - deriv (regularizedHGFun {a} {b}) z =
      (b - a) * regularizedHGFun {a} {b + 1} z := by
  let c := regularizedHGFunCoeff {a} {b}
  have hf0 : HasSum (fun n : ℕ ↦ c n * z ^ n) (regularizedHGFun {a} {b} z) :=
    hasSum_regularizedHGFun (by simp) z
  have hf1 : HasSum (fun n : ℕ ↦ ((n : ℂ) + 1) * c (n + 1) * z ^ n)
      (deriv (regularizedHGFun {a} {b}) z) :=
    hasSum_deriv_regularizedHGFun (by simp) z
  have hrhs := (hasSum_regularizedHGFun (a := {a}) (b := {b + 1}) (by simp) z).mul_left (b - a)
  refine (hf0.sub hf1).unique (hrhs.congr_fun fun n ↦ ?_)
  dsimp only [c]
  have hinv := one_div_Gamma_eq_self_mul_one_div_Gamma_add_one (b + n)
  have hGn : (Gamma (b + n))⁻¹ = (b + n) * (Gamma (b + 1 + n))⁻¹ := by
    simpa [add_assoc, add_comm (1 : ℂ)] using hinv
  have hn1 : ((n : ℂ) + 1) ≠ 0 := by norm_cast
  rw [regularizedHGFunCoeff_singleton, regularizedHGFunCoeff_singleton,
    regularizedHGFunCoeff_singleton, ascPochhammer_succ_eval, Nat.factorial_succ]
  simp only [div_eq_mul_inv, mul_inv]
  rw [show b + ((n + 1 : ℕ) : ℂ) = b + 1 + n by push_cast; ring, hGn]
  push_cast; field_simp [hn1]; ring

/-- Middle-parameter contiguous differential identity for `Complex.kummerM`: whenever
`b + n ≠ 0` for all `n : ℕ`, `b * (M(a, b, z) - M'(a, b, z)) = (b - a) * M(a, b + 1, z)`. -/
theorem kummerM_contiguous_middle (a : ℂ) {b : ℂ} (hb : ∀ n : ℕ, b + n ≠ 0) (z : ℂ) :
    b * (kummerM a b z - deriv (kummerM a b) z) = (b - a) * kummerM a (b + 1) z := by
  have hb0 : b ≠ 0 := by simpa using hb 0
  have hb1 : ∀ n : ℕ, b + 1 + n ≠ 0 := fun n ↦ by
    simpa [add_assoc, Nat.cast_succ, add_comm (1 : ℂ)] using hb (n + 1)
  have hd : deriv (kummerM a b) z = Gamma b * deriv (regularizedHGFun {a} {b}) z := by
    rw [funext (kummerM_eq_Gamma_mul_regularizedHGFun a hb), deriv_const_mul _
      (analyticOnNhd_regularizedHGFun_singleton a b z (Set.mem_univ z)).differentiableAt]
  rw [kummerM_eq_Gamma_mul_regularizedHGFun a hb z,
    kummerM_eq_Gamma_mul_regularizedHGFun a hb1 z, hd, Gamma_add_one b hb0]
  linear_combination b * Gamma b * regularizedHGFun_singleton_contiguous a b z

private lemma kummerM_deriv_sub_one (a : ℂ) {b : ℂ} (hb : ∀ n : ℕ, b + n ≠ 0) (z : ℂ) :
    (a - b) * deriv (kummerM (a - 1) b) z =
      -(a - 1) * (kummerM a b z - deriv (kummerM a b) z) := by
  have hfun : (fun w ↦ (a - b) * kummerM (a - 1) b w) =
      fun w ↦ (w + a - b) * kummerM a b w - w * deriv (kummerM a b) w :=
    funext fun w ↦ (kummerM_sub_one_eq a hb w).symm
  have hMdiff : DifferentiableAt ℂ (kummerM a b) z :=
    (analyticOnNhd_kummerM a hb z (Set.mem_univ z)).differentiableAt
  have hM'diff : DifferentiableAt ℂ (deriv (kummerM a b)) z :=
    ((analyticOnNhd_kummerM a hb).deriv z (Set.mem_univ z)).differentiableAt
  have hMm1diff : DifferentiableAt ℂ (kummerM (a - 1) b) z :=
    (analyticOnNhd_kummerM (a - 1) hb z (Set.mem_univ z)).differentiableAt
  have h1 : HasDerivAt (fun w ↦ (a - b) * kummerM (a - 1) b w)
      ((a - b) * deriv (kummerM (a - 1) b) z) z :=
    hMm1diff.hasDerivAt.const_mul (a - b)
  have h2 : HasDerivAt (fun w ↦ (w + a - b) * kummerM a b w - w * deriv (kummerM a b) w)
      (1 * kummerM a b z + (z + a - b) * deriv (kummerM a b) z -
        (1 * deriv (kummerM a b) z + z * deriv (deriv (kummerM a b)) z)) z :=
    (((hasDerivAt_id z).add_const a |>.sub_const b).fun_mul hMdiff.hasDerivAt).fun_sub
      ((hasDerivAt_id z).fun_mul hM'diff.hasDerivAt)
  rw [← hfun] at h2
  have heq := h1.unique h2
  have hode := kummerM_ode a hb z
  linear_combination heq - hode

private lemma kummerM_deriv_contiguous_middle (a : ℂ) {b : ℂ} (hb : ∀ n : ℕ, b + n ≠ 0) (z : ℂ) :
    (b - a) * deriv (kummerM a (b + 1)) z =
      b * (deriv (kummerM a b) z - deriv (deriv (kummerM a b)) z) := by
  have hb1 : ∀ n : ℕ, b + 1 + n ≠ 0 := fun n ↦ by
    simpa [add_assoc, Nat.cast_succ, add_comm (1 : ℂ)] using hb (n + 1)
  have hfun : (fun w ↦ (b - a) * kummerM a (b + 1) w) =
      fun w ↦ b * (kummerM a b w - deriv (kummerM a b) w) :=
    funext fun w ↦ (kummerM_contiguous_middle a hb w).symm
  have hMdiff : DifferentiableAt ℂ (kummerM a b) z :=
    (analyticOnNhd_kummerM a hb z (Set.mem_univ z)).differentiableAt
  have hM'diff : DifferentiableAt ℂ (deriv (kummerM a b)) z :=
    ((analyticOnNhd_kummerM a hb).deriv z (Set.mem_univ z)).differentiableAt
  have hMb1diff : DifferentiableAt ℂ (kummerM a (b + 1)) z :=
    (analyticOnNhd_kummerM a hb1 z (Set.mem_univ z)).differentiableAt
  have h1 : HasDerivAt (fun w ↦ (b - a) * kummerM a (b + 1) w)
      ((b - a) * deriv (kummerM a (b + 1)) z) z :=
    hMb1diff.hasDerivAt.const_mul (b - a)
  have h2 : HasDerivAt (fun w ↦ b * (kummerM a b w - deriv (kummerM a b) w))
      (b * (deriv (kummerM a b) z - deriv (deriv (kummerM a b)) z)) z :=
    (hMdiff.hasDerivAt.fun_sub hM'diff.hasDerivAt).const_mul b
  rw [← hfun] at h2
  exact h1.unique h2

private def kummerW (a b z : ℂ) : ℂ :=
  TauCeti.scalarWronskian (kummerUExt a b) (deriv (kummerUExt a b))
    (kummerM a b) (deriv (kummerM a b)) z

private lemma kummerW_eq_sub (a b : ℂ) :
    kummerW a b = fun s ↦ kummerUExt a b s * deriv (kummerM a b) s -
      deriv (kummerUExt a b) s * kummerM a b s :=
  funext fun s ↦ TauCeti.scalarWronskian_apply _ _ _ _ s

private lemma kummerW_eq_const_mul (a : ℂ) {b : ℂ} (hb : ∀ n : ℕ, b + n ≠ 0)
    {z : ℂ} (hz : 0 < z.re) :
    z ^ b * exp (-z) * kummerW a b z = exp (-1) * kummerW a b 1 := by
  let U : Set ℂ := {w : ℂ | 0 < w.re}
  let F : ℂ → ℂ := fun w ↦ w ^ b * exp (-w) * kummerW a b w
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hU_conn : IsPreconnected U := (convex_halfSpace_re_gt 0).isPreconnected
  have hasDerivW : ∀ {w : ℂ}, 0 < w.re →
      HasDerivAt (kummerW a b)
        (kummerUExt a b w * deriv (deriv (kummerM a b)) w -
          deriv (deriv (kummerUExt a b)) w * kummerM a b w) w := by
    intro w hw
    have hU0 := hasDerivAt_kummerUExt a b hw |>.differentiableAt.hasDerivAt
    have hU1 : HasDerivAt (deriv (kummerUExt a b)) (deriv (deriv (kummerUExt a b)) w) w := by
      have hev : deriv (kummerUExt a b) =ᶠ[𝓝 w] fun s ↦ -a * kummerUExt (a + 1) (b + 1) s := by
        filter_upwards [hU_open.mem_nhds hw] with s hs; exact deriv_kummerUExt a b hs
      exact (((hasDerivAt_kummerUExt (a + 1) (b + 1) hw).const_mul (-a)).congr_of_eventuallyEq
        hev).differentiableAt.hasDerivAt
    have hM0 := (analyticOnNhd_kummerM a hb w (Set.mem_univ w)).differentiableAt.hasDerivAt
    have hM1 := ((analyticOnNhd_kummerM a hb).deriv w
      (Set.mem_univ w)).differentiableAt.hasDerivAt
    rw [kummerW_eq_sub]
    exact ((hU0.fun_mul hM1).fun_sub (hU1.fun_mul hM0)).congr_deriv (by ring)
  have hF_diff : DifferentiableOn ℂ F U := fun w (hw : 0 < w.re) ↦ by
    have hw_slit : w ∈ slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inl hw)
    have hpow := ((hasDerivAt_id w).cpow_const (c := b) hw_slit).differentiableAt
    have hexp := ((hasDerivAt_id w).neg.cexp).differentiableAt
    exact ((hpow.fun_mul hexp).fun_mul (hasDerivW hw).differentiableAt).differentiableWithinAt
  have hF_deriv : U.EqOn (deriv F) 0 := fun w (hw : 0 < w.re) ↦ by
    have hw0 : w ≠ 0 := fun h ↦ by simp [h] at hw
    have hw_slit : w ∈ slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inl hw)
    have hpow : HasDerivAt (fun s : ℂ ↦ s ^ b) (b * w ^ (b - 1)) w := by
      simpa using (hasDerivAt_id w).cpow_const (c := b) hw_slit
    have hexp : HasDerivAt (fun s : ℂ ↦ exp (-s)) (-exp (-w)) w := by
      simpa using (hasDerivAt_id w).neg.cexp
    have hF := (hpow.fun_mul hexp).fun_mul (hasDerivW hw)
    rw [Pi.zero_apply, hF.deriv]
    have hpow_rel : w ^ b = w * w ^ (b - 1) := by
      nth_rw 2 [← cpow_one w]; rw [← cpow_add _ _ hw0]; congr 1; ring
    have hodeU := kummerUExt_ode a b hw
    have hodeM := kummerM_ode a hb w
    rw [kummerW_eq_sub, hpow_rel]
    linear_combination w ^ (b - 1) * exp (-w) *
      (kummerUExt a b w * hodeM - kummerM a b w * hodeU)
  have hconst : F z = F 1 :=
    hU_open.is_const_of_deriv_eq_zero hU_conn hF_diff hF_deriv hz (by simp [U])
  simpa [F] using hconst

private lemma kummerW_step_a (a : ℂ) {b : ℂ} (hb : ∀ n : ℕ, b + n ≠ 0) {z : ℂ} (hz : 0 < z.re) :
    (a - b) * kummerW (a - 1) b z = (a - 1) * (a - b) * kummerW a b z := by
  simp only [kummerW_eq_sub]
  have hU0 := kummerUExt_sub_one_deriv a b hz
  have hU1 := kummerUExt_deriv_sub_one a b hz
  have hM0 := kummerM_sub_one_eq a hb z
  have hM1 := kummerM_deriv_sub_one a hb z
  linear_combination kummerUExt (a - 1) b z * hM1 + deriv (kummerUExt (a - 1) b) z * hM0 +
    (-(a - 1) * (kummerM a b z - deriv (kummerM a b) z)) * hU0 -
    ((z + a - b) * kummerM a b z - z * deriv (kummerM a b) z) * hU1

private lemma kummerW_step_b (a : ℂ) {b : ℂ} (hb : ∀ n : ℕ, b + n ≠ 0) {z : ℂ} (hz : 0 < z.re) :
    (b - a) * kummerW a (b + 1) z = (b / z) * (b - a) * kummerW a b z := by
  have hz0 : z ≠ 0 := fun h ↦ by simp [h] at hz
  simp only [kummerW_eq_sub]
  have hU0 : kummerUExt a (b + 1) z = kummerUExt a b z - deriv (kummerUExt a b) z := by
    have h := kummerUExt_contiguous a b hz; rw [deriv_kummerUExt a b hz]; linear_combination h
  have hU1 : deriv (kummerUExt a (b + 1)) z =
      deriv (kummerUExt a b) z - deriv (deriv (kummerUExt a b)) z := by
    have hev : kummerUExt a (b + 1) =ᶠ[𝓝 z]
        fun w ↦ kummerUExt a b w - deriv (kummerUExt a b) w := by
      filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hz] with w hw
      have h := kummerUExt_contiguous a b hw; rw [deriv_kummerUExt a b hw]; linear_combination h
    have hdiff0 : DifferentiableAt ℂ (kummerUExt a b) z :=
      (hasDerivAt_kummerUExt a b hz).differentiableAt
    have hdiff1 : DifferentiableAt ℂ (deriv (kummerUExt a b)) z := by
      have hev1 : deriv (kummerUExt a b) =ᶠ[𝓝 z] fun s ↦ -a * kummerUExt (a + 1) (b + 1) s := by
        filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hz] with s hs
        exact deriv_kummerUExt a b hs
      exact (((hasDerivAt_kummerUExt (a + 1) (b + 1) hz).const_mul (-a)).congr_of_eventuallyEq
        hev1).differentiableAt
    rw [hev.deriv_eq, (hdiff0.hasDerivAt.fun_sub hdiff1.hasDerivAt).deriv]
  have hM0 := kummerM_contiguous_middle a hb z
  have hM1 := kummerM_deriv_contiguous_middle a hb z
  have hodeU := kummerUExt_ode a b hz
  have hodeM := kummerM_ode a hb z
  have hmul : z * ((b - a) * (kummerUExt a (b + 1) z * deriv (kummerM a (b + 1)) z -
      deriv (kummerUExt a (b + 1)) z * kummerM a (b + 1) z)) =
      b * (b - a) * (kummerUExt a b z * deriv (kummerM a b) z -
        deriv (kummerUExt a b) z * kummerM a b z) := by
    linear_combination z * kummerUExt a (b + 1) z * hM1 +
      z * deriv (kummerUExt a (b + 1)) z * hM0 +
      z * b * (deriv (kummerM a b) z - deriv (deriv (kummerM a b)) z) * hU0 -
      z * b * (kummerM a b z - deriv (kummerM a b) z) * hU1 -
      b * ((kummerUExt a b z - deriv (kummerUExt a b) z) * hodeM -
        (kummerM a b z - deriv (kummerM a b) z) * hodeU)
  rw [← mul_right_inj' hz0]
  calc z * ((b - a) * (kummerUExt a (b + 1) z * deriv (kummerM a (b + 1)) z -
        deriv (kummerUExt a (b + 1)) z * kummerM a (b + 1) z))
      = b * (b - a) * (kummerUExt a b z * deriv (kummerM a b) z -
          deriv (kummerUExt a b) z * kummerM a b z) := hmul
    _ = z * (b / z * (b - a) * (kummerUExt a b z * deriv (kummerM a b) z -
          deriv (kummerUExt a b) z * kummerM a b z)) := by field_simp [hz0]

private lemma kummerW_self {b : ℂ} (hb : ∀ n : ℕ, b + n ≠ 0) {z : ℂ} (hz : 0 < z.re) :
    kummerW b b z = exp z * z ^ (-b) := by
  simp only [kummerW_eq_sub]
  have hM : kummerM b b = exp := funext (kummerM_self hb)
  have hM' : deriv (kummerM b b) z = exp z := by rw [hM]; exact (Complex.hasDerivAt_exp z).deriv
  rw [hM', hM]
  have hU : kummerUExt b b z - deriv (kummerUExt b b) z = kummerUExt b (b + 1) z := by
    rw [deriv_kummerUExt b b hz]; linear_combination -(kummerUExt_contiguous b b hz)
  calc kummerUExt b b z * exp z - deriv (kummerUExt b b) z * exp z
      = (kummerUExt b b z - deriv (kummerUExt b b) z) * exp z := by ring
    _ = kummerUExt b (b + 1) z * exp z := by rw [hU]
    _ = z ^ (-b) * exp z := by rw [kummerUExt_add_one_middle b hz]
    _ = exp z * z ^ (-b) := mul_comm _ _

private lemma tendsto_cpow_mul_exp_neg_mul_kummerM_atTop {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    Tendsto (fun x : ℝ ↦ (x : ℂ) ^ ((b : ℂ) - a) * exp (-(x : ℂ)) *
        kummerM (a : ℂ) (b : ℂ) (x : ℂ))
      atTop (𝓝 (Gamma (b : ℂ) / Gamma (a : ℂ))) := by
  have hM := (tendsto_kummerM_ofReal_div_asymptotic ha hab).const_mul
    (Gamma (b : ℂ) / Gamma (a : ℂ))
  rw [mul_one] at hM
  refine hM.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  have hxC : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx.ne'
  have hG_eq : (((Real.Gamma b / Real.Gamma a : ℝ) : ℂ)) = Gamma (b : ℂ) / Gamma (a : ℂ) := by
    rw [ofReal_div, Gamma_ofReal, Gamma_ofReal]
  have hGa : Gamma (a : ℂ) ≠ 0 := Gamma_ne_zero_of_re_pos (by simpa using ha)
  have hGb : Gamma (b : ℂ) ≠ 0 :=
    Gamma_ne_zero_of_re_pos (by simpa using lt_of_lt_of_le ha hab)
  have hexp_eq : ((Real.exp x : ℝ) : ℂ) = exp (x : ℂ) := ofReal_exp x
  have hpow_eq : (((x ^ (a - b) : ℝ) : ℂ)) = (x : ℂ) ^ ((a : ℂ) - b) := by
    rw [ofReal_cpow hx.le]; push_cast; rfl
  have hexp_inv : (exp (x : ℂ))⁻¹ = exp (-(x : ℂ)) := (exp_neg _).symm
  have hpow_inv : ((x : ℂ) ^ ((a : ℂ) - b))⁻¹ = (x : ℂ) ^ ((b : ℂ) - a) := by
    rw [← cpow_neg]; congr 1; ring
  have hden : (((Real.Gamma b / Real.Gamma a) * Real.exp x * x ^ (a - b) : ℝ) : ℂ) =
      (Gamma (b : ℂ) / Gamma (a : ℂ)) * exp (x : ℂ) * (x : ℂ) ^ ((a : ℂ) - b) := by
    push_cast [hG_eq, hexp_eq, hpow_eq]; rfl
  rw [hden]
  have hexp_ne : exp (x : ℂ) ≠ 0 := exp_ne_zero _
  have hpow_ne : (x : ℂ) ^ ((a : ℂ) - b) ≠ 0 := cpow_ne_zero_iff.mpr (Or.inl hxC)
  calc (Gamma (b : ℂ) / Gamma (a : ℂ)) *
        (kummerM (a : ℂ) (b : ℂ) (x : ℂ) /
          ((Gamma (b : ℂ) / Gamma (a : ℂ)) * exp (x : ℂ) * (x : ℂ) ^ ((a : ℂ) - b)))
      = ((x : ℂ) ^ ((a : ℂ) - b))⁻¹ * (exp (x : ℂ))⁻¹ * kummerM (a : ℂ) (b : ℂ) (x : ℂ) := by
        field_simp [hGa, hGb, hexp_ne, hpow_ne]
    _ = (x : ℂ) ^ ((b : ℂ) - a) * exp (-(x : ℂ)) * kummerM (a : ℂ) (b : ℂ) (x : ℂ) := by
        rw [hpow_inv, hexp_inv]

private lemma kummerW_const_of_pos_le {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    exp (-1) * kummerW (a : ℂ) (b : ℂ) 1 = Gamma (b : ℂ) / Gamma (a : ℂ) := by
  have hb_pos : 0 < b := lt_of_lt_of_le ha hab
  have hb : ∀ n : ℕ, (b : ℂ) + n ≠ 0 := fun n h ↦ by
    have hre := congrArg Complex.re h
    simp only [add_re, ofReal_re, natCast_re, zero_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have haC : 0 < (a : ℂ).re := by simpa using ha
  have ha1C : 0 < ((a + 1 : ℝ) : ℂ).re := by simp; linarith
  have hU0 : Tendsto (fun x : ℝ ↦ (x : ℂ) ^ (a : ℂ) * kummerUExt (a : ℂ) (b : ℂ) (x : ℂ))
      atTop (𝓝 1) := by
    refine (tendsto_cpow_mul_kummerU_ofReal_atTop haC (b : ℂ)).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x _
    rw [kummerUExt_eq_kummerU haC (b : ℂ) (x : ℂ)]
  have hU1 : Tendsto (fun x : ℝ ↦
      (x : ℂ) ^ ((a : ℂ) + 1) * kummerUExt ((a : ℂ) + 1) ((b : ℂ) + 1) (x : ℂ))
      atTop (𝓝 1) := by
    refine (tendsto_cpow_mul_kummerU_ofReal_atTop ha1C ((b : ℂ) + 1)).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x _
    have ha1' : 0 < ((a : ℂ) + 1).re := by simpa using ha1C
    rw [kummerUExt_eq_kummerU ha1' ((b : ℂ) + 1) (x : ℂ),
      show ((a + 1 : ℝ) : ℂ) = (a : ℂ) + 1 by push_cast; rfl]
  have hM0 := tendsto_cpow_mul_exp_neg_mul_kummerM_atTop ha hab
  have hM1 := tendsto_cpow_mul_exp_neg_mul_kummerM_atTop (a := a + 1) (b := b + 1)
    (by linarith) (by linarith)
  have hGa_ne : Gamma (a : ℂ) ≠ 0 := Gamma_ne_zero_of_re_pos haC
  have hGb_ne : Gamma (b : ℂ) ≠ 0 := Gamma_ne_zero_of_re_pos (by simpa using hb_pos)
  have hterm1 : Tendsto (fun x : ℝ ↦
      (x : ℂ) ^ (b : ℂ) * exp (-(x : ℂ)) *
        (kummerUExt (a : ℂ) (b : ℂ) (x : ℂ) * deriv (kummerM (a : ℂ) (b : ℂ)) (x : ℂ)))
      atTop (𝓝 (Gamma (b : ℂ) / Gamma (a : ℂ))) := by
    have hprod := (hU0.mul hM1).const_mul ((a : ℂ) / (b : ℂ))
    have hlim : (a : ℂ) / (b : ℂ) * (1 * (Gamma ((b + 1 : ℝ) : ℂ) / Gamma ((a + 1 : ℝ) : ℂ))) =
        Gamma (b : ℂ) / Gamma (a : ℂ) := by
      push_cast [Gamma_add_one (a : ℂ) (ofReal_ne_zero.mpr ha.ne'),
        Gamma_add_one (b : ℂ) (ofReal_ne_zero.mpr hb_pos.ne')]
      field_simp [ofReal_ne_zero.mpr ha.ne', ofReal_ne_zero.mpr hb_pos.ne', hGa_ne, hGb_ne]
    rw [hlim] at hprod
    refine hprod.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    have hxC : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx.ne'
    have hpow : (x : ℂ) ^ (a : ℂ) * (x : ℂ) ^ (((b + 1 : ℝ) : ℂ) - ((a + 1 : ℝ) : ℂ)) =
        (x : ℂ) ^ (b : ℂ) := by
      rw [← cpow_add _ _ hxC]; congr 1; push_cast; ring
    rw [deriv_kummerM (a : ℂ) hb (x : ℂ),
      show ((a + 1 : ℝ) : ℂ) = (a : ℂ) + 1 by push_cast; rfl,
      show ((b + 1 : ℝ) : ℂ) = (b : ℂ) + 1 by push_cast; rfl]
    calc (a : ℂ) / (b : ℂ) * ((x : ℂ) ^ (a : ℂ) * kummerUExt (a : ℂ) (b : ℂ) (x : ℂ) *
          ((x : ℂ) ^ ((b : ℂ) + 1 - ((a : ℂ) + 1)) * exp (-(x : ℂ)) *
            kummerM ((a : ℂ) + 1) ((b : ℂ) + 1) (x : ℂ)))
        = (x : ℂ) ^ (a : ℂ) * (x : ℂ) ^ (((b + 1 : ℝ) : ℂ) - ((a + 1 : ℝ) : ℂ)) *
            exp (-(x : ℂ)) *
            (kummerUExt (a : ℂ) (b : ℂ) (x : ℂ) *
              ((a : ℂ) / (b : ℂ) * kummerM ((a : ℂ) + 1) ((b : ℂ) + 1) (x : ℂ))) := by
          push_cast; ring
      _ = _ := by rw [hpow]
  have hinv_x : Tendsto (fun x : ℝ ↦ ((x : ℂ)⁻¹)) atTop (𝓝 0) := by
    have h0 : Tendsto (fun x : ℝ ↦ ((x⁻¹ : ℝ) : ℂ)) atTop (𝓝 0) := by
      rw [← ofReal_zero]; exact (continuous_ofReal.tendsto 0).comp tendsto_inv_atTop_zero
    simpa [ofReal_inv] using h0
  have hterm2 : Tendsto (fun x : ℝ ↦
      (x : ℂ) ^ (b : ℂ) * exp (-(x : ℂ)) *
        (deriv (kummerUExt (a : ℂ) (b : ℂ)) (x : ℂ) * kummerM (a : ℂ) (b : ℂ) (x : ℂ)))
      atTop (𝓝 0) := by
    have hprod := (((hU1.mul hM0).mul hinv_x).const_mul (-(a : ℂ)))
    simp only [mul_zero] at hprod
    refine hprod.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    have hxC : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx.ne'
    have hpow : (x : ℂ) ^ ((a : ℂ) + 1) * (x : ℂ) ^ ((b : ℂ) - (a : ℂ)) * (x : ℂ)⁻¹ =
        (x : ℂ) ^ (b : ℂ) := by
      rw [← cpow_neg_one (x : ℂ), ← cpow_add _ _ hxC, ← cpow_add _ _ hxC]
      congr 1; ring
    rw [deriv_kummerUExt (a : ℂ) (b : ℂ) (by simpa using hx)]
    calc -(a : ℂ) * ((x : ℂ) ^ ((a : ℂ) + 1) *
            kummerUExt ((a : ℂ) + 1) ((b : ℂ) + 1) (x : ℂ) *
            ((x : ℂ) ^ ((b : ℂ) - a) * exp (-(x : ℂ)) * kummerM (a : ℂ) (b : ℂ) (x : ℂ)) *
            (x : ℂ)⁻¹)
        = (x : ℂ) ^ ((a : ℂ) + 1) * (x : ℂ) ^ ((b : ℂ) - (a : ℂ)) * (x : ℂ)⁻¹ *
            exp (-(x : ℂ)) *
            (-(a : ℂ) * kummerUExt ((a : ℂ) + 1) ((b : ℂ) + 1) (x : ℂ) *
              kummerM (a : ℂ) (b : ℂ) (x : ℂ)) := by ring
      _ = _ := by rw [hpow]
  have htot : Tendsto (fun x : ℝ ↦
      (x : ℂ) ^ (b : ℂ) * exp (-(x : ℂ)) * kummerW (a : ℂ) (b : ℂ) (x : ℂ))
      atTop (𝓝 (Gamma (b : ℂ) / Gamma (a : ℂ))) := by
    have hsub := hterm1.sub hterm2
    rw [sub_zero] at hsub
    refine hsub.congr fun x ↦ ?_
    simp only [kummerW_eq_sub]; ring
  have hconst_ev : (fun x : ℝ ↦
      (x : ℂ) ^ (b : ℂ) * exp (-(x : ℂ)) * kummerW (a : ℂ) (b : ℂ) (x : ℂ)) =ᶠ[atTop]
      fun _ ↦ exp (-1) * kummerW (a : ℂ) (b : ℂ) 1 := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    exact kummerW_eq_const_mul (a : ℂ) hb (by simpa using hx)
  exact tendsto_nhds_unique tendsto_const_nhds (htot.congr' hconst_ev)

private lemma kummerW_const_sub_one {a b : ℂ} (hb : ∀ n : ℕ, b + n ≠ 0) (hab : a ≠ b)
    (h : exp (-1) * kummerW a b 1 = Gamma b / Gamma a) :
    exp (-1) * kummerW (a - 1) b 1 = Gamma b / Gamma (a - 1) := by
  have hstep := kummerW_step_a a hb (z := 1) (by simp)
  have hne : a - b ≠ 0 := sub_ne_zero.mpr hab
  have hW : kummerW (a - 1) b 1 = (a - 1) * kummerW a b 1 := by
    exact mul_left_cancel₀ hne (by linear_combination hstep)
  have hC : exp (-1) * kummerW (a - 1) b 1 = (a - 1) * (Gamma b / Gamma a) := by
    rw [hW]; linear_combination (a - 1) * h
  rw [hC]
  by_cases hneg : ∃ r : ℕ, a - 1 = -(r : ℂ)
  · obtain ⟨r, hr⟩ := hneg
    rcases r with _ | r
    · simp only [Nat.cast_zero, neg_zero] at hr
      rw [hr, Gamma_zero, div_zero, zero_mul]
    · have ha_eq : a = -(r : ℂ) := by
        have : a = (a - 1) + 1 := by ring
        rw [this, hr]; push_cast; ring
      rw [hr, ha_eq, Gamma_neg_nat_eq_zero, Gamma_neg_nat_eq_zero, div_zero, mul_zero]
  · push Not at hneg
    have hm1_ne : a - 1 ≠ 0 := by simpa using hneg 0
    have hGm1 : Gamma (a - 1) ≠ 0 := Gamma_ne_zero hneg
    have hGa : Gamma a = (a - 1) * Gamma (a - 1) := by
      simpa [sub_add_cancel] using Gamma_add_one (a - 1) hm1_ne
    rw [hGa]; field_simp [hm1_ne, hGm1]

private lemma kummerW_const_add_one_of_ne {a b : ℂ} (hb : ∀ n : ℕ, b + n ≠ 0)
    (ha0 : a ≠ 0) (hab : a + 1 ≠ b)
    (h : exp (-1) * kummerW a b 1 = Gamma b / Gamma a) :
    exp (-1) * kummerW (a + 1) b 1 = Gamma b / Gamma (a + 1) := by
  have hstep := kummerW_step_a (a + 1) hb (z := 1) (by simp)
  rw [show a + 1 - 1 = a by ring] at hstep
  have hne : a + 1 - b ≠ 0 := sub_ne_zero.mpr hab
  have hW : a * kummerW (a + 1) b 1 = kummerW a b 1 := by
    exact mul_left_cancel₀ hne (by linear_combination -hstep)
  have hmul : a * (exp (-1) * kummerW (a + 1) b 1) = a * (Gamma b / Gamma (a + 1)) := by
    rw [← mul_assoc, mul_comm a (exp (-1)), mul_assoc, hW, h, Gamma_add_one a ha0]
    field_simp [ha0]
  exact mul_left_cancel₀ ha0 hmul

private lemma kummerW_const_sub_middle {a b : ℂ} (hb : ∀ n : ℕ, b + n ≠ 0) (hba : b ≠ a)
    (h : exp (-1) * kummerW a (b + 1) 1 = Gamma (b + 1) / Gamma a) :
    exp (-1) * kummerW a b 1 = Gamma b / Gamma a := by
  have hb0 : b ≠ 0 := by simpa using hb 0
  have hstep := kummerW_step_b a hb (z := 1) (by simp)
  rw [div_one] at hstep
  have hne : b - a ≠ 0 := sub_ne_zero.mpr hba
  have hW : b * kummerW a b 1 = kummerW a (b + 1) 1 := by
    exact mul_left_cancel₀ hne (by linear_combination -hstep)
  have hmul : b * (exp (-1) * kummerW a b 1) = b * (Gamma b / Gamma a) := by
    rw [← mul_assoc, mul_comm b (exp (-1)), mul_assoc, hW, h, Gamma_add_one b hb0]; ring
  exact mul_left_cancel₀ hb0 hmul

private lemma kummerW_const_of_add_nat_lt {b : ℝ} (hb : ∀ n : ℕ, (b : ℂ) + n ≠ 0) :
    ∀ m : ℕ, ∀ a : ℝ, 0 < a + m → a + m < b →
      exp (-1) * kummerW (a : ℂ) (b : ℂ) 1 = Gamma (b : ℂ) / Gamma (a : ℂ)
  | 0, a, ha, hab => by
    simp only [Nat.cast_zero, add_zero] at ha hab
    exact kummerW_const_of_pos_le ha hab.le
  | m + 1, a, ha, hab => by
    have ha1 : 0 < (a + 1) + m := by push_cast at ha ⊢; linarith
    have hab1 : (a + 1) + m < b := by push_cast at hab ⊢; linarith
    have ih := kummerW_const_of_add_nat_lt hb m (a + 1) ha1 hab1
    have hne : ((a + 1 : ℝ) : ℂ) ≠ (b : ℂ) := fun h ↦ by
      have hre := congrArg Complex.re h
      simp only [ofReal_re] at hre
      linarith [Nat.cast_nonneg (α := ℝ) m]
    have hres := kummerW_const_sub_one hb hne ih
    simpa [ofReal_add, ofReal_one] using hres

private lemma kummerW_const_of_not_shift (a : ℝ) :
    ∀ k : ℕ, ∀ b : ℝ, (∀ n : ℕ, b + n ≠ 0) → (∀ j : ℕ, a ≠ b + j) → a < b + k →
      exp (-1) * kummerW (a : ℂ) (b : ℂ) 1 = Gamma (b : ℂ) / Gamma (a : ℂ)
  | 0, b, hb, _, hab => by
    simp only [Nat.cast_zero, add_zero] at hab
    have hbC : ∀ n : ℕ, (b : ℂ) + n ≠ 0 := fun n h ↦ by
      have hre := congrArg Complex.re h
      simp only [add_re, ofReal_re, natCast_re, zero_re] at hre
      exact hb n (by exact_mod_cast hre)
    obtain ⟨m, hm⟩ := exists_nat_gt (-a)
    by_cases ham : a + m < b
    · exact kummerW_const_of_add_nat_lt hbC m a (by linarith) ham
    · obtain ⟨r, hr⟩ := exists_nat_gt (a + m - b)
      have : ∀ t : ℕ, ∀ x : ℝ, (∀ n : ℕ, x + n ≠ 0) → (∀ j : ℕ, a ≠ x + j) →
          a + m < x + t →
            exp (-1) * kummerW (a : ℂ) (x : ℂ) 1 = Gamma (x : ℂ) / Gamma (a : ℂ) := by
        intro t
        induction t with
        | zero =>
          intro x hx _ hax
          have hxC : ∀ n : ℕ, (x : ℂ) + n ≠ 0 := fun n h ↦ by
            have hre := congrArg Complex.re h
            simp only [add_re, ofReal_re, natCast_re, zero_re] at hre
            exact hx n (by exact_mod_cast hre)
          exact kummerW_const_of_add_nat_lt hxC m a (by linarith) (by simpa using hax)
        | succ t iht =>
          intro x hx hax_shift hax
          have hxC : ∀ n : ℕ, (x : ℂ) + n ≠ 0 := fun n h ↦ by
            have hre := congrArg Complex.re h
            simp only [add_re, ofReal_re, natCast_re, zero_re] at hre
            exact hx n (by exact_mod_cast hre)
          have hx1 : ∀ n : ℕ, (x + 1) + n ≠ 0 := fun n h ↦ by
            simpa [add_assoc] using hx (n + 1) (by push_cast; linarith)
          have hax1 : ∀ j : ℕ, a ≠ (x + 1) + j := fun j h ↦
            hax_shift (j + 1) (by push_cast; linarith)
          have hlt1 : a + m < (x + 1) + t := by push_cast at hax ⊢; linarith
          have ih_val := iht (x + 1) hx1 hax1 hlt1
          have hne : (x : ℂ) ≠ (a : ℂ) := fun h ↦ by
            have hre := congrArg Complex.re h
            simp only [ofReal_re] at hre
            exact hax_shift 0 (by simpa using hre.symm)
          exact kummerW_const_sub_middle hxC hne (by simpa [ofReal_add, ofReal_one] using ih_val)
      exact this r b hb (fun j ↦ ‹∀ j : ℕ, a ≠ b + j› j) (by linarith)
  | k + 1, b, hb, hshift, hab => by
    have hbC : ∀ n : ℕ, (b : ℂ) + n ≠ 0 := fun n h ↦ by
      have hre := congrArg Complex.re h
      simp only [add_re, ofReal_re, natCast_re, zero_re] at hre
      exact hb n (by exact_mod_cast hre)
    have hb1 : ∀ n : ℕ, (b + 1) + n ≠ 0 := fun n h ↦ by
      simpa [add_assoc] using hb (n + 1) (by push_cast; linarith)
    have hshift1 : ∀ j : ℕ, a ≠ (b + 1) + j := fun j h ↦
      hshift (j + 1) (by push_cast; linarith)
    have hab1 : a < (b + 1) + k := by push_cast at hab ⊢; linarith
    have ih := kummerW_const_of_not_shift a k (b + 1) hb1 hshift1 hab1
    have hne : (b : ℂ) ≠ (a : ℂ) := fun h ↦ by
      have hre := congrArg Complex.re h
      simp only [ofReal_re] at hre
      exact hshift 0 (by simpa using hre.symm)
    exact kummerW_const_sub_middle hbC hne (by simpa [ofReal_add, ofReal_one] using ih)

private lemma kummerW_const_real (a b : ℝ) (hb : ∀ n : ℕ, b + n ≠ 0) :
    exp (-1) * kummerW (a : ℂ) (b : ℂ) 1 = Gamma (b : ℂ) / Gamma (a : ℂ) := by
  have hbC : ∀ n : ℕ, (b : ℂ) + n ≠ 0 := fun n h ↦ by
    have hre := congrArg Complex.re h
    simp only [add_re, ofReal_re, natCast_re, zero_re] at hre
    exact hb n (by exact_mod_cast hre)
  by_cases hshift : ∃ k : ℕ, a = b + k
  · obtain ⟨k, rfl⟩ := hshift
    induction k with
    | zero =>
      simp only [Nat.cast_zero, add_zero]
      have hself := kummerW_self hbC (z := 1) (by simp)
      rw [hself, cpow_neg, one_cpow, inv_one, mul_one, ← exp_add, neg_add_cancel, exp_zero,
        div_self (Gamma_ne_zero fun m hm ↦ hbC m (by linear_combination hm))]
    | succ k ih =>
      have hk0 : (b : ℂ) + k ≠ 0 := hbC k
      have hne : (b : ℂ) + k + 1 ≠ (b : ℂ) := fun h ↦ by
        have hre := congrArg Complex.re h
        simp only [add_re, ofReal_re, natCast_re, one_re] at hre
        linarith [Nat.cast_nonneg (α := ℝ) k]
      have hres := kummerW_const_add_one_of_ne (a := (b : ℂ) + k) (b := (b : ℂ)) hbC hk0 hne
        (by simpa [ofReal_add, ofReal_natCast] using ih)
      simpa [ofReal_add, ofReal_natCast, Nat.cast_succ, add_assoc] using hres
  · push Not at hshift
    obtain ⟨k, hk⟩ := exists_nat_gt (a - b)
    exact kummerW_const_of_not_shift a k b hb hshift (by linarith)

/-- **Kummer–Tricomi Wronskian identity**: for all real `a, b` with `b + n ≠ 0` (`n : ℕ`) and all
`z : ℂ` with `0 < z.re`,
`W(kummerUExt a b, kummerM a b)(z) = Γ(b) / Γ(a) * exp z * z ^ (-b)`. -/
theorem kummerWronskian_eq {a b : ℝ} (hb : ∀ n : ℕ, b + n ≠ 0) {z : ℂ} (hz : 0 < z.re) :
    TauCeti.scalarWronskian (kummerUExt (a : ℂ) (b : ℂ)) (deriv (kummerUExt (a : ℂ) (b : ℂ)))
        (kummerM (a : ℂ) (b : ℂ)) (deriv (kummerM (a : ℂ) (b : ℂ))) z =
      Gamma (b : ℂ) / Gamma (a : ℂ) * exp z * z ^ (-(b : ℂ)) := by
  have hbC : ∀ n : ℕ, (b : ℂ) + n ≠ 0 := fun n h ↦ by
    have hre := congrArg Complex.re h
    simp only [add_re, ofReal_re, natCast_re, zero_re] at hre
    exact hb n (by exact_mod_cast hre)
  have hz0 : z ≠ 0 := fun h ↦ by simp [h] at hz
  have hrel := kummerW_eq_const_mul (a : ℂ) hbC hz
  rw [kummerW_const_real a b hb] at hrel
  have hexp_ne : exp (-z) ≠ 0 := exp_ne_zero _
  have hpow_ne : z ^ (b : ℂ) ≠ 0 := cpow_ne_zero_iff.mpr (Or.inl hz0)
  have hinv_exp : (exp (-z))⁻¹ = exp z := by rw [← exp_neg, neg_neg]
  have hinv_pow : (z ^ (b : ℂ))⁻¹ = z ^ (-(b : ℂ)) := (cpow_neg z (b : ℂ)).symm
  change kummerW (a : ℂ) (b : ℂ) z = Gamma (b : ℂ) / Gamma (a : ℂ) * exp z * z ^ (-(b : ℂ))
  calc kummerW (a : ℂ) (b : ℂ) z
      = (z ^ (b : ℂ) * exp (-z) * kummerW (a : ℂ) (b : ℂ) z) *
          (exp (-z))⁻¹ * (z ^ (b : ℂ))⁻¹ := by
          field_simp [hexp_ne, hpow_ne]
    _ = Gamma (b : ℂ) / Gamma (a : ℂ) * exp z * z ^ (-(b : ℂ)) := by
          rw [hrel, hinv_exp, hinv_pow]

/-- Specialization `b = 1` of the Kummer–Tricomi Wronskian identity:
`W(kummerUExt a 1, kummerM a 1)(z) = (Γ(a))⁻¹ * exp z * z⁻¹` for all `a : ℝ` and `0 < z.re`. -/
theorem kummerWronskian_one_eq (a : ℝ) {z : ℂ} (hz : 0 < z.re) :
    TauCeti.scalarWronskian (kummerUExt (a : ℂ) 1) (deriv (kummerUExt (a : ℂ) 1))
        (kummerM (a : ℂ) 1) (deriv (kummerM (a : ℂ) 1)) z =
      (Gamma (a : ℂ))⁻¹ * exp z * z⁻¹ := by
  have hb : ∀ n : ℕ, (1 : ℝ) + n ≠ 0 := fun n ↦ by linarith [Nat.cast_nonneg (α := ℝ) n]
  simpa [Gamma_one, one_div, cpow_neg_one] using kummerWronskian_eq (a := a) hb hz

/-- Vanishing of the Kummer–Tricomi Wronskian at nonpositive integers `a = -n`:
`W(kummerUExt (-n) b, kummerM (-n) b)(z) = 0` for all `b : ℝ` with `b + k ≠ 0` and `0 < z.re`. -/
theorem kummerWronskian_neg_natCast_eq_zero (n : ℕ) {b : ℝ} (hb : ∀ k : ℕ, b + k ≠ 0)
    {z : ℂ} (hz : 0 < z.re) :
    TauCeti.scalarWronskian (kummerUExt (-(n : ℂ)) (b : ℂ))
        (deriv (kummerUExt (-(n : ℂ)) (b : ℂ)))
        (kummerM (-(n : ℂ)) (b : ℂ)) (deriv (kummerM (-(n : ℂ)) (b : ℂ))) z = 0 := by
  have h := kummerWronskian_eq (a := -(n : ℝ)) hb hz
  simpa [Gamma_neg_nat_eq_zero] using h

/-- Global `ℂ`-linear independence of Kummer's `M` and the step-down continuation `kummerUExt`
on `{w : ℂ | 0 < w.re}` for all real `a, b` satisfying `a + n ≠ 0` and `b + n ≠ 0` (`n : ℕ`). -/
theorem linearIndependent_kummerM_kummerUExt {a b : ℝ}
    (ha : ∀ n : ℕ, a + n ≠ 0) (hb : ∀ n : ℕ, b + n ≠ 0) :
    LinearIndependent ℂ
      (![fun z : {w : ℂ // 0 < w.re} ↦ kummerM (a : ℂ) (b : ℂ) z.1,
         fun z : {w : ℂ // 0 < w.re} ↦ kummerUExt (a : ℂ) (b : ℂ) z.1] :
        Fin 2 → {w : ℂ // 0 < w.re} → ℂ) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have hval : c 0 * kummerM (a : ℂ) (b : ℂ) 1 + c 1 * kummerUExt (a : ℂ) (b : ℂ) 1 = 0 := by
    have h1 := congrFun hc ⟨1, by simp⟩
    simpa [Fin.sum_univ_two] using h1
  have hfn : (fun w : ℂ ↦ c 0 * kummerM (a : ℂ) (b : ℂ) w +
      c 1 * kummerUExt (a : ℂ) (b : ℂ) w) =ᶠ[𝓝 (1 : ℂ)] 0 := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (by simp : (0 : ℝ) < (1 : ℂ).re)] with w hw
    have hw' := congrFun hc ⟨w, hw⟩
    simpa [Fin.sum_univ_two] using hw'
  have hbC : ∀ n : ℕ, (b : ℂ) + n ≠ 0 := fun n h ↦ by
    have hre := congrArg Complex.re h
    simp only [add_re, ofReal_re, natCast_re, zero_re] at hre
    exact hb n (by exact_mod_cast hre)
  have hd_M : DifferentiableAt ℂ (kummerM (a : ℂ) (b : ℂ)) 1 :=
    (analyticOnNhd_kummerM (a : ℂ) hbC 1 (Set.mem_univ 1)).differentiableAt
  have hd_U : DifferentiableAt ℂ (kummerUExt (a : ℂ) (b : ℂ)) 1 :=
    (hasDerivAt_kummerUExt (a : ℂ) (b : ℂ) (by simp)).differentiableAt
  have hder : c 0 * deriv (kummerM (a : ℂ) (b : ℂ)) 1 +
      c 1 * deriv (kummerUExt (a : ℂ) (b : ℂ)) 1 = 0 := by
    have hd := (hd_M.hasDerivAt.const_mul (c 0)).fun_add (hd_U.hasDerivAt.const_mul (c 1))
    rw [← hd.deriv, hfn.deriv_eq, deriv_zero, Pi.zero_apply]
  have hW_ne : TauCeti.scalarWronskian (kummerUExt (a : ℂ) (b : ℂ))
      (deriv (kummerUExt (a : ℂ) (b : ℂ)))
      (kummerM (a : ℂ) (b : ℂ)) (deriv (kummerM (a : ℂ) (b : ℂ))) 1 ≠ 0 := by
    rw [kummerWronskian_eq hb (by simp), one_cpow, mul_one]
    have hGa : Gamma (a : ℂ) ≠ 0 := by
      rw [Gamma_ofReal]
      exact ofReal_ne_zero.mpr (Real.Gamma_ne_zero fun m hm ↦ ha m (by linarith))
    have hGb : Gamma (b : ℂ) ≠ 0 := by
      rw [Gamma_ofReal]
      exact ofReal_ne_zero.mpr (Real.Gamma_ne_zero fun m hm ↦ hb m (by linarith))
    exact mul_ne_zero (div_ne_zero hGb hGa) (exp_ne_zero _)
  have hc0W : c 0 * TauCeti.scalarWronskian (kummerUExt (a : ℂ) (b : ℂ))
      (deriv (kummerUExt (a : ℂ) (b : ℂ)))
      (kummerM (a : ℂ) (b : ℂ)) (deriv (kummerM (a : ℂ) (b : ℂ))) 1 = 0 := by
    simp only [TauCeti.scalarWronskian_apply]
    linear_combination kummerUExt (a : ℂ) (b : ℂ) 1 * hder -
      deriv (kummerUExt (a : ℂ) (b : ℂ)) 1 * hval
  have hc1W : c 1 * TauCeti.scalarWronskian (kummerUExt (a : ℂ) (b : ℂ))
      (deriv (kummerUExt (a : ℂ) (b : ℂ)))
      (kummerM (a : ℂ) (b : ℂ)) (deriv (kummerM (a : ℂ) (b : ℂ))) 1 = 0 := by
    simp only [TauCeti.scalarWronskian_apply]
    linear_combination deriv (kummerM (a : ℂ) (b : ℂ)) 1 * hval -
      kummerM (a : ℂ) (b : ℂ) 1 * hder
  fin_cases i
  · exact (mul_eq_zero.mp hc0W).resolve_right hW_ne
  · exact (mul_eq_zero.mp hc1W).resolve_right hW_ne

/-! ### Non-Vacuity and Boundary-Sharpness Witnesses -/

/-- Base-case evaluation witness: `Complex.kummerUExt 0 1 1 = 1`. -/
theorem kummerUExt_zero_one_one : kummerUExt 0 1 1 = 1 :=
  kummerUExt_zero_left 1 (by simp)

/-- Nontrivial Wronskian evaluation witness at `a = 1`, `b = 1`, `z = 1`:
`W(kummerUExt 1 1, kummerM 1 1)(1) = exp 1`. -/
theorem kummerWronskian_one_one_one :
    TauCeti.scalarWronskian (kummerUExt 1 1) (deriv (kummerUExt 1 1))
        (kummerM 1 1) (deriv (kummerM 1 1)) 1 = exp 1 := by
  have h := kummerWronskian_one_eq 1 (z := 1) (by simp)
  simpa using h

/-- Boundary-sharpness witness at `a = -1`, `b = 1`: the Wronskian vanishes at `z = 1` and
`kummerM (-1) 1` and `kummerUExt (-1) 1` are `ℂ`-linearly dependent on `{w : ℂ | 0 < w.re}`. -/
theorem kummerWronskian_neg_one_one_one_and_not_linearIndependent :
    TauCeti.scalarWronskian (kummerUExt (-1) 1) (deriv (kummerUExt (-1) 1))
        (kummerM (-1) 1) (deriv (kummerM (-1) 1)) 1 = 0 ∧
      ¬ LinearIndependent ℂ
        (![fun z : {w : ℂ // 0 < w.re} ↦ kummerM (-1) 1 z.1,
           fun z : {w : ℂ // 0 < w.re} ↦ kummerUExt (-1) 1 z.1] :
          Fin 2 → {w : ℂ // 0 < w.re} → ℂ) := by
  refine ⟨?_, ?_⟩
  · have h := kummerWronskian_neg_natCast_eq_zero 1 (b := 1)
      (fun k ↦ by linarith [Nat.cast_nonneg (α := ℝ) k]) (z := 1) (by simp)
    simpa using h
  · intro hli
    rw [linearIndependent_fin2] at hli
    apply hli.2 (-1)
    ext z
    have hU := kummerUExt_neg_natCast_eq_kummerM 1 z.2
    simp only [Nat.cast_one, pow_one, Nat.factorial_one] at hU
    simp [hU]

end KummerWronskian

end Complex

end
