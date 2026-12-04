module

public import PaperLib.Analysis.SpecialFunctions.AiryAsymptotics

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Logarithmic Derivative of the Airy Function `Ai`

Asymptotic bounds, positivity/negativity on `[-a'_1, ∞)`, Riccati differential equation, and
global growth and derivative decay bounds for the logarithmic derivative `Ai'(x) / Ai(x)` of
`Real.airyAi`.

## Main declarations

- `Real.besselK_two_thirds_sub_one_third_le`: integration-by-parts bound
  `K_{2/3}(z) - K_{1/3}(z) ≤ (1 / (3 * z)) * K_{1/3}(z)` for `0 < z`.
- `Real.sqrt_le_neg_deriv_airyAi_div_airyAi`, `Real.neg_deriv_airyAi_div_airyAi_le_add_inv`:
  two-sided asymptotic bracket `√x ≤ -Ai'(x) / Ai(x) ≤ √x + 1 / (2 * x)` for `0 < x`.
- `Real.airyAi_pos_of_ge_neg_derivAiryAiNegZero_one`,
  `Real.deriv_airyAi_neg_of_gt_neg_derivAiryAiNegZero_one`: strict positivity of `Ai(x)` for
  `x ≥ -a'_1` and strict negativity of `Ai'(x)` for `x > -a'_1`.
- `Real.airyLogDeriv`, `Real.airyLogDeriv_def`, `Real.airyLogDeriv_neg_derivAiryAiNegZero_one`,
  `Real.airyLogDeriv_neg_of_gt_neg_derivAiryAiNegZero_one`, `Real.airyLogDeriv_zero`:
  logarithmic derivative `Ai'(x) / Ai(x)`, zero at `-a'_1`, negativity on `(-a'_1, ∞)`, and exact
  Gamma-function evaluation at `0`.
- `Real.hasDerivAt_airyLogDeriv`, `Real.deriv_airyLogDeriv`: Riccati differential equation
  `(Ai' / Ai)'(x) = x - (Ai'(x) / Ai(x))^2` away from zeros of `Ai`.
- `Real.exists_abs_airyLogDeriv_le_one_add_sqrt`,
  `Real.exists_abs_deriv_airyLogDeriv_le_div_one_add_sqrt`,
  `Real.tendsto_airyLogDeriv_div_sqrt_atTop`, `Real.tendsto_airyLogDeriv_atTop`,
  `Real.tendsto_deriv_airyLogDeriv_atTop`: uniform `O(1 + √|x|)` growth, `O((1 + √|x|)⁻¹)`
  derivative decay, and `+∞` asymptotic limits on `[-a'_1, ∞)`.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology Real ContDiff

namespace Real

/-! ### Macdonald `K_{2/3} - K_{1/3}` bound and positive-argument bracket -/

private lemma sinh_nonneg_of_nonneg {u : ℝ} (hu : 0 ≤ u) : 0 ≤ Real.sinh u := by
  rw [Real.sinh_eq]
  linarith [Real.exp_le_exp.mpr (by linarith : -u ≤ u)]

private lemma one_le_cosh_real (u : ℝ) : 1 ≤ Real.cosh u := by
  have h1 : 1 ≤ Real.cosh u ^ 2 := by
    nlinarith [Real.cosh_sq_sub_sinh_sq u, sq_nonneg (Real.sinh u)]
  nlinarith [Real.cosh_pos u]

private lemma sinh_le_sinh_of_le {u v : ℝ} (huv : u ≤ v) : Real.sinh u ≤ Real.sinh v := by
  rw [Real.sinh_eq, Real.sinh_eq]
  linarith [Real.exp_le_exp.mpr huv, Real.exp_le_exp.mpr (by linarith : -v ≤ -u)]

private lemma cosh_two_thirds_sub_cosh_one_third_le {t : ℝ} (ht : 0 ≤ t) :
    Real.cosh (2 / 3 * t) - Real.cosh (1 / 3 * t) ≤ Real.sinh t * Real.sinh (t / 3) := by
  have hid : Real.cosh (2 / 3 * t) - Real.cosh (1 / 3 * t) =
      2 * Real.sinh (t / 2) * Real.sinh (t / 6) := by
    rw [Real.cosh_eq, Real.cosh_eq, Real.sinh_eq, Real.sinh_eq]
    have h1 : Real.exp (t / 2) * Real.exp (t / 6) = Real.exp (2 / 3 * t) := by
      rw [← Real.exp_add]; congr 1; ring
    have h2 : Real.exp (t / 2) * Real.exp (-(t / 6)) = Real.exp (1 / 3 * t) := by
      rw [← Real.exp_add]; congr 1; ring
    have h3 : Real.exp (-(t / 2)) * Real.exp (t / 6) = Real.exp (-(1 / 3 * t)) := by
      rw [← Real.exp_add]; congr 1; ring
    have h4 : Real.exp (-(t / 2)) * Real.exp (-(t / 6)) = Real.exp (-(2 / 3 * t)) := by
      rw [← Real.exp_add]; congr 1; ring
    calc (Real.exp (2 / 3 * t) + Real.exp (-(2 / 3 * t))) / 2 -
          (Real.exp (1 / 3 * t) + Real.exp (-(1 / 3 * t))) / 2
        = (Real.exp (t / 2) * Real.exp (t / 6) - Real.exp (t / 2) * Real.exp (-(t / 6)) -
            Real.exp (-(t / 2)) * Real.exp (t / 6) +
              Real.exp (-(t / 2)) * Real.exp (-(t / 6))) / 2 := by
          rw [h1, h2, h3, h4]; ring
      _ = 2 * ((Real.exp (t / 2) - Real.exp (-(t / 2))) / 2) *
            ((Real.exp (t / 6) - Real.exp (-(t / 6))) / 2) := by ring
  have hsinh_double : Real.sinh t = 2 * Real.sinh (t / 2) * Real.cosh (t / 2) := by
    rw [Real.sinh_eq, Real.sinh_eq, Real.cosh_eq]
    have ha : Real.exp (t / 2) * Real.exp (t / 2) = Real.exp t := by
      rw [← Real.exp_add]; congr 1; ring
    have hb : Real.exp (t / 2) * Real.exp (-(t / 2)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hc : Real.exp (-(t / 2)) * Real.exp (t / 2) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have hd : Real.exp (-(t / 2)) * Real.exp (-(t / 2)) = Real.exp (-t) := by
      rw [← Real.exp_add]; congr 1; ring
    calc (Real.exp t - Real.exp (-t)) / 2
        = (Real.exp (t / 2) * Real.exp (t / 2) + Real.exp (t / 2) * Real.exp (-(t / 2)) -
            Real.exp (-(t / 2)) * Real.exp (t / 2) -
              Real.exp (-(t / 2)) * Real.exp (-(t / 2))) / 2 := by
          rw [ha, hb, hc, hd]; ring
      _ = 2 * ((Real.exp (t / 2) - Real.exp (-(t / 2))) / 2) *
            ((Real.exp (t / 2) + Real.exp (-(t / 2))) / 2) := by ring
  have hhalf_nn : 0 ≤ Real.sinh (t / 2) := sinh_nonneg_of_nonneg (by linarith)
  have hhalf_le : Real.sinh (t / 2) ≤ (1 / 2) * Real.sinh t := by
    have hc : 1 ≤ Real.cosh (t / 2) := one_le_cosh_real (t / 2)
    nlinarith
  have hsixth_nn : 0 ≤ Real.sinh (t / 6) := sinh_nonneg_of_nonneg (by linarith)
  have hsixth_le : Real.sinh (t / 6) ≤ Real.sinh (t / 3) :=
    sinh_le_sinh_of_le (by linarith)
  rw [hid]
  have hprod : 2 * Real.sinh (t / 2) * Real.sinh (t / 6) ≤
      2 * ((1 / 2) * Real.sinh t) * Real.sinh (t / 3) := by
    have h2a : 2 * Real.sinh (t / 2) ≤ 2 * ((1 / 2) * Real.sinh t) := by linarith
    exact mul_le_mul h2a hsixth_le hsixth_nn (by linarith)
  linarith

private lemma integrableOn_exp_neg_mul_cosh_mul_sinh_mul_sinh {z : ℝ} (hz : 0 < z) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-z * Real.cosh t) * (Real.sinh t * Real.sinh (t / 3)))
      (Ioi 0) := by
  refine ((integrableOn_exp_neg_mul_cosh_mul_cosh (4 / 3) hz).const_mul 2).mono'
    (by fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
  have hst_nn : 0 ≤ Real.sinh t := sinh_nonneg_of_nonneg ht.le
  have hst3_nn : 0 ≤ Real.sinh (t / 3) := sinh_nonneg_of_nonneg (by linarith)
  have hst_le : Real.sinh t ≤ Real.exp t := by
    rw [Real.sinh_eq]; linarith [Real.exp_pos t, Real.exp_pos (-t)]
  have hst3_le : Real.sinh (t / 3) ≤ Real.exp (t / 3) := by
    rw [Real.sinh_eq]; linarith [Real.exp_pos (t / 3), Real.exp_pos (-(t / 3))]
  have hexp_le : Real.exp t * Real.exp (t / 3) ≤ 2 * Real.cosh (4 / 3 * t) := by
    rw [← Real.exp_add, Real.cosh_eq, show t + t / 3 = 4 / 3 * t by ring]
    linarith [Real.exp_pos (-(4 / 3 * t))]
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (mul_nonneg hst_nn hst3_nn))]
  calc Real.exp (-z * Real.cosh t) * (Real.sinh t * Real.sinh (t / 3))
      ≤ Real.exp (-z * Real.cosh t) * (Real.exp t * Real.exp (t / 3)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hst_le hst3_le hst3_nn (Real.exp_pos _).le)
          (Real.exp_pos _).le
    _ ≤ Real.exp (-z * Real.cosh t) * (2 * Real.cosh (4 / 3 * t)) :=
        mul_le_mul_of_nonneg_left hexp_le (Real.exp_pos _).le
    _ = 2 * (Real.exp (-z * Real.cosh t) * Real.cosh (4 / 3 * t)) := by ring

private lemma integral_exp_neg_mul_cosh_mul_sinh_mul_sinh {z : ℝ} (hz : 0 < z) :
    ∫ t in Ioi (0 : ℝ), Real.exp (-z * Real.cosh t) * (Real.sinh t * Real.sinh (t / 3)) =
      (1 / (3 * z)) * besselK (1 / 3) z := by
  let F : ℝ → ℝ := fun t ↦ -(1 / z) * (Real.exp (-z * Real.cosh t) * Real.sinh (t / 3))
  let g : ℝ → ℝ := fun t ↦
    Real.exp (-z * Real.cosh t) * (Real.sinh t * Real.sinh (t / 3)) -
      (1 / (3 * z)) * (Real.exp (-z * Real.cosh t) * Real.cosh (1 / 3 * t))
  have hF_deriv : ∀ t : ℝ, HasDerivAt F (g t) t := fun t ↦ by
    have hcosh : HasDerivAt Real.cosh (Real.sinh t) t := by
      have hd := ((hasDerivAt_id t).exp.add (hasDerivAt_id t).neg.exp).div_const 2
      refine (hd.congr_of_eventuallyEq
        (Eventually.of_forall fun s ↦ Real.cosh_eq s)).congr_deriv ?_
      rw [Real.sinh_eq]; simp; ring
    have hsinh : HasDerivAt (fun s : ℝ ↦ Real.sinh (s / 3)) (Real.cosh (t / 3) * (1 / 3)) t := by
      have hs : HasDerivAt (fun s : ℝ ↦ s / 3) (1 / 3) t := by
        simpa using (hasDerivAt_id t).div_const 3
      have hd := (hs.exp.sub hs.neg.exp).div_const 2
      refine (hd.congr_of_eventuallyEq
        (Eventually.of_forall fun s ↦ Real.sinh_eq (s / 3))).congr_deriv ?_
      rw [Real.cosh_eq]; simp; ring
    have h1 : HasDerivAt (fun s : ℝ ↦ -z * Real.cosh s) (-z * Real.sinh t) t :=
      hcosh.const_mul (-z)
    have h2 : HasDerivAt (fun s : ℝ ↦ Real.exp (-z * Real.cosh s))
        (Real.exp (-z * Real.cosh t) * (-z * Real.sinh t)) t :=
      h1.exp
    refine ((h2.mul hsinh).const_mul (-(1 / z))).congr_deriv ?_
    dsimp only [g]
    rw [show t / 3 = 1 / 3 * t by ring]
    field_simp [hz.ne']
    ring
  have hF_lim : Tendsto F atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_
      (by simpa [one_div] using tendsto_exp_neg_atTop_nhds_zero.const_mul (1 / z))
    filter_upwards [eventually_ge_atTop (max 0 (16 / z))] with t ht
    have ht0 : 0 ≤ t := (le_max_left _ _).trans ht
    have htz : 16 / z ≤ t := (le_max_right _ _).trans ht
    have hexp_sq : t ^ 2 / 4 ≤ Real.exp t := by
      have hhalf : t / 2 ≤ Real.exp (t / 2) := by linarith [Real.add_one_le_exp (t / 2)]
      have hmul : (t / 2) * (t / 2) ≤ Real.exp (t / 2) * Real.exp (t / 2) :=
        mul_le_mul hhalf hhalf (by positivity) (Real.exp_pos _).le
      rw [← Real.exp_add, add_halves] at hmul
      linarith
    have hcosh_lb : t ^ 2 / 8 ≤ Real.cosh t := by
      rw [Real.cosh_eq]; linarith [Real.exp_pos (-t)]
    have hzcosh : t / 3 + t ≤ z * Real.cosh t := by
      have h1 : z * (t ^ 2 / 8) ≤ z * Real.cosh t :=
        mul_le_mul_of_nonneg_left hcosh_lb hz.le
      have h2 : 2 * t ≤ z * (t ^ 2 / 8) := by
        have hzt : 16 ≤ z * t := by rw [div_le_iff₀ hz] at htz; linarith
        nlinarith
      linarith
    have habs_sinh : |Real.sinh (t / 3)| ≤ Real.exp (t / 3) := by
      rw [abs_of_nonneg (sinh_nonneg_of_nonneg (by linarith)), Real.sinh_eq]
      linarith [Real.exp_pos (t / 3), Real.exp_pos (-(t / 3))]
    dsimp only [F]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_neg, abs_of_pos (by positivity : 0 < 1 / z),
      abs_of_pos (Real.exp_pos _)]
    calc (1 / z) * (Real.exp (-z * Real.cosh t) * |Real.sinh (t / 3)|)
        ≤ (1 / z) * (Real.exp (-z * Real.cosh t) * Real.exp (t / 3)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left habs_sinh (Real.exp_pos _).le) (by positivity)
      _ = (1 / z) * Real.exp (-z * Real.cosh t + t / 3) := by
          rw [← Real.exp_add]
      _ ≤ (1 / z) * Real.exp (-t) := by
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
          linarith
      _ = z⁻¹ * Real.exp (-t) := by rw [one_div]
  have hg_int : IntegrableOn g (Ioi 0) :=
    (integrableOn_exp_neg_mul_cosh_mul_sinh_mul_sinh hz).sub
      ((integrableOn_exp_neg_mul_cosh_mul_cosh (1 / 3) hz).const_mul (1 / (3 * z)))
  have hftc := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto'
    (fun t _ ↦ hF_deriv t) hg_int hF_lim
  have hF0 : F 0 = 0 := by simp [F]
  rw [hF0, sub_zero] at hftc
  have hsub := MeasureTheory.integral_sub
    (integrableOn_exp_neg_mul_cosh_mul_sinh_mul_sinh hz)
    ((integrableOn_exp_neg_mul_cosh_mul_cosh (1 / 3) hz).const_mul (1 / (3 * z)))
  rw [MeasureTheory.integral_const_mul, ← besselK_def] at hsub
  have heq : (∫ t in Ioi (0 : ℝ), g t) =
      (∫ t in Ioi (0 : ℝ), Real.exp (-z * Real.cosh t) * (Real.sinh t * Real.sinh (t / 3))) -
        1 / (3 * z) * besselK (1 / 3) z := hsub
  linarith

/-- Integration-by-parts bound on the modified Bessel difference `K_{2/3}(z) - K_{1/3}(z)`:
for every `0 < z`, `K_{2/3}(z) - K_{1/3}(z) ≤ (1 / (3 * z)) * K_{1/3}(z)`. -/
theorem besselK_two_thirds_sub_one_third_le {z : ℝ} (hz : 0 < z) :
    besselK (2 / 3) z - besselK (1 / 3) z ≤ (1 / (3 * z)) * besselK (1 / 3) z := by
  conv_lhs => rw [besselK_def, besselK_def]
  rw [← MeasureTheory.integral_sub
    (integrableOn_exp_neg_mul_cosh_mul_cosh (2 / 3) hz)
    (integrableOn_exp_neg_mul_cosh_mul_cosh (1 / 3) hz),
    ← integral_exp_neg_mul_cosh_mul_sinh_mul_sinh hz]
  refine MeasureTheory.setIntegral_mono_on
    ((integrableOn_exp_neg_mul_cosh_mul_cosh (2 / 3) hz).sub
      (integrableOn_exp_neg_mul_cosh_mul_cosh (1 / 3) hz))
    (integrableOn_exp_neg_mul_cosh_mul_sinh_mul_sinh hz) measurableSet_Ioi
    fun t (ht : 0 < t) ↦ ?_
  rw [← mul_sub]
  exact mul_le_mul_of_nonneg_left (cosh_two_thirds_sub_cosh_one_third_le ht.le)
    (Real.exp_pos _).le

private lemma neg_deriv_airyAi_div_airyAi_eq_besselK {x : ℝ} (hx : 0 < x) :
    -(deriv airyAi x) / airyAi x =
      Real.sqrt x * (besselK (2 / 3) (2 / 3 * x ^ (3 / 2 : ℝ)) /
        besselK (1 / 3) (2 / 3 * x ^ (3 / 2 : ℝ))) := by
  rw [deriv_airyAi_eq_besselK hx, airyAi_eq_besselK hx, Real.sqrt_div hx.le]
  generalize hz_eq : 2 / 3 * x ^ (3 / 2 : ℝ) = z
  have hz : 0 < z := by rw [← hz_eq]; positivity
  have hK1_ne : besselK (1 / 3) z ≠ 0 := (besselK_pos (1 / 3) hz).ne'
  have hsqx_ne : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hx).ne'
  have hsq3_ne : Real.sqrt 3 ≠ 0 := by positivity
  field_simp [hK1_ne, hsqx_ne, hsq3_ne, Real.pi_ne_zero]
  rw [Real.sq_sqrt hx.le]
  ring

/-- **Lower asymptotic bound on `-Ai'(x) / Ai(x)`** for `0 < x`:
`√x ≤ -Ai'(x) / Ai(x)`. -/
theorem sqrt_le_neg_deriv_airyAi_div_airyAi {x : ℝ} (hx : 0 < x) :
    Real.sqrt x ≤ -(deriv airyAi x) / airyAi x := by
  set z : ℝ := 2 / 3 * x ^ (3 / 2 : ℝ)
  have hz : 0 < z := by positivity
  rw [neg_deriv_airyAi_div_airyAi_eq_besselK hx]
  have hmono : besselK (1 / 3) z ≤ besselK (2 / 3) z :=
    besselK_mono_left hz (by norm_num) (by norm_num)
  have hratio : 1 ≤ besselK (2 / 3) z / besselK (1 / 3) z :=
    (one_le_div (besselK_pos (1 / 3) hz)).mpr hmono
  calc Real.sqrt x = Real.sqrt x * 1 := (mul_one _).symm
    _ ≤ Real.sqrt x * (besselK (2 / 3) z / besselK (1 / 3) z) :=
        mul_le_mul_of_nonneg_left hratio (Real.sqrt_nonneg x)

/-- **Upper asymptotic bound on `-Ai'(x) / Ai(x)`** for `0 < x`:
`-Ai'(x) / Ai(x) ≤ √x + 1 / (2 * x)`. -/
theorem neg_deriv_airyAi_div_airyAi_le_add_inv {x : ℝ} (hx : 0 < x) :
    -(deriv airyAi x) / airyAi x ≤ Real.sqrt x + 1 / (2 * x) := by
  set z : ℝ := 2 / 3 * x ^ (3 / 2 : ℝ)
  have hz : 0 < z := by positivity
  rw [neg_deriv_airyAi_div_airyAi_eq_besselK hx]
  have hK1_pos : 0 < besselK (1 / 3) z := besselK_pos (1 / 3) hz
  have hsub := besselK_two_thirds_sub_one_third_le hz
  have hratio : besselK (2 / 3) z / besselK (1 / 3) z ≤ 1 + 1 / (3 * z) := by
    rw [div_le_iff₀ hK1_pos]
    linarith
  have hstep : Real.sqrt x * (besselK (2 / 3) z / besselK (1 / 3) z) ≤
      Real.sqrt x + Real.sqrt x / (3 * z) := by
    calc Real.sqrt x * (besselK (2 / 3) z / besselK (1 / 3) z)
        ≤ Real.sqrt x * (1 + 1 / (3 * z)) :=
          mul_le_mul_of_nonneg_left hratio (Real.sqrt_nonneg x)
      _ = Real.sqrt x + Real.sqrt x / (3 * z) := by ring
  have hterm : Real.sqrt x / (3 * z) = 1 / (2 * x) := by
    have hx32 : x ^ (3 / 2 : ℝ) = x * Real.sqrt x := by
      rw [Real.sqrt_eq_rpow, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hx,
        Real.rpow_one]
    have hsqx_ne : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hx).ne'
    dsimp only [z]
    rw [hx32]
    field_simp [hx.ne', hsqx_ne]
  linarith

/-! ### Positivity of `Ai` and negativity of `Ai'` above `-derivAiryAiNegZero 1` -/

private lemma differentiable_deriv_airyAi : Differentiable ℝ (deriv airyAi) := by
  simpa only [iteratedDeriv_one] using contDiff_airyAi.differentiable_iteratedDeriv 1 (by simp)

private lemma continuous_deriv_airyAi : Continuous (deriv airyAi) :=
  differentiable_deriv_airyAi.continuous

/-- Strict positivity `0 < Real.airyAi x` for every `x ≥ -Real.derivAiryAiNegZero 1`. -/
theorem airyAi_pos_of_ge_neg_derivAiryAiNegZero_one {x : ℝ}
    (hx : -derivAiryAiNegZero 1 ≤ x) : 0 < airyAi x := by
  rcases le_or_gt 0 x with hx0 | hx0
  · exact airyAi_pos_of_nonneg hx0
  · by_contra! hle
    obtain ⟨c, hc, hc0⟩ := intermediate_value_Icc hx0.le continuous_airyAi.continuousOn
      ⟨hle, (airyAi_pos_of_nonneg le_rfl).le⟩
    have hc_neg : c < 0 := lt_of_le_of_ne hc.2 fun heq ↦
      (airyAi_pos_of_nonneg le_rfl).ne' (heq ▸ hc0)
    have hneg_zero : airyAi (-(-c)) = 0 := by simpa using hc0
    obtain ⟨m, hm, hmc⟩ := (airyAi_neg_eq_zero_iff (-c)).mp hneg_zero
    have ha1_le : airyAiNegZero 1 ≤ -c := hmc ▸ strictMono_airyAiNegZero.monotone hm
    have ha'_lt : derivAiryAiNegZero 1 < airyAiNegZero 1 :=
      derivAiryAiNegZero_lt_airyAiNegZero le_rfl
    linarith [hc.1]

/-- Strict negativity `deriv Real.airyAi x < 0` for every `x > -Real.derivAiryAiNegZero 1`. -/
theorem deriv_airyAi_neg_of_gt_neg_derivAiryAiNegZero_one {x : ℝ}
    (hx : -derivAiryAiNegZero 1 < x) : deriv airyAi x < 0 := by
  rcases le_or_gt 0 x with hx0 | hx0
  · exact deriv_airyAi_neg_of_nonneg hx0
  · by_contra! hge
    obtain ⟨c, hc, hc0⟩ := intermediate_value_Icc' hx0.le continuous_deriv_airyAi.continuousOn
      ⟨(deriv_airyAi_neg_of_nonneg le_rfl).le, hge⟩
    have hc_neg : c < 0 := lt_of_le_of_ne hc.2 fun heq ↦
      (deriv_airyAi_neg_of_nonneg le_rfl).ne (heq ▸ hc0)
    have hneg_zero : deriv airyAi (-(-c)) = 0 := by simpa using hc0
    obtain ⟨m, hm, hmc⟩ := (deriv_airyAi_neg_eq_zero_iff (-c)).mp hneg_zero
    have ha'1_le : derivAiryAiNegZero 1 ≤ -c := hmc ▸ strictMono_derivAiryAiNegZero.monotone hm
    linarith [hc.1]

/-! ### Logarithmic derivative `Ai'(x) / Ai(x)`, Riccati ODE, and global bounds -/

/-- Logarithmic derivative `Ai'(x) / Ai(x)` of `Real.airyAi`. -/
def airyLogDeriv (x : ℝ) : ℝ :=
  deriv airyAi x / airyAi x

/-- Unfolds `Real.airyLogDeriv x` to `deriv Real.airyAi x / Real.airyAi x`. -/
theorem airyLogDeriv_def (x : ℝ) : airyLogDeriv x = deriv airyAi x / airyAi x := by
  rfl

/-- At the first negative critical point `-Real.derivAiryAiNegZero 1`, `Real.airyLogDeriv`
vanishes. -/
@[simp, grind =]
theorem airyLogDeriv_neg_derivAiryAiNegZero_one :
    airyLogDeriv (-derivAiryAiNegZero 1) = 0 := by
  rw [airyLogDeriv_def, deriv_airyAi_neg_derivAiryAiNegZero le_rfl, zero_div]

/-- Strict negativity `Real.airyLogDeriv x < 0` for every `x > -Real.derivAiryAiNegZero 1`. -/
theorem airyLogDeriv_neg_of_gt_neg_derivAiryAiNegZero_one {x : ℝ}
    (hx : -derivAiryAiNegZero 1 < x) : airyLogDeriv x < 0 := by
  rw [airyLogDeriv_def]
  exact div_neg_of_neg_of_pos (deriv_airyAi_neg_of_gt_neg_derivAiryAiNegZero_one hx)
    (airyAi_pos_of_ge_neg_derivAiryAiNegZero_one hx.le)

/-- Exact evaluation of `Real.airyLogDeriv 0` in terms of `Real.Gamma`:
`Ai'(0) / Ai(0) = -3^(1/3) * Γ(2/3) / Γ(1/3)`. -/
theorem airyLogDeriv_zero :
    airyLogDeriv 0 = -(3 : ℝ) ^ (1 / 3 : ℝ) * Real.Gamma (2 / 3) / Real.Gamma (1 / 3) := by
  rw [airyLogDeriv_def, deriv_airyAi_zero, airyAi_zero]
  have hG1 : Real.Gamma (1 / 3) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  have hG2 : Real.Gamma (2 / 3) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  have h3pow : (3 : ℝ) ^ (-(1 / 3 : ℝ)) * (3 : ℝ) ^ (2 / 3 : ℝ) = (3 : ℝ) ^ (1 / 3 : ℝ) := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 3)]; norm_num
  have h3inv : (3 : ℝ) ^ (-2 / 3 : ℝ) = ((3 : ℝ) ^ (2 / 3 : ℝ))⁻¹ := by
    rw [show (-2 / 3 : ℝ) = -(2 / 3) by norm_num, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3)]
  have h3ne : (3 : ℝ) ^ (2 / 3 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
  rw [h3inv]
  field_simp [hG1, hG2, h3ne]
  rw [h3pow]

/-- **Riccati differential equation for `Real.airyLogDeriv`**: wherever `Real.airyAi x ≠ 0`,
`Real.airyLogDeriv` is differentiable with derivative `x - (Real.airyLogDeriv x)^2`. -/
theorem hasDerivAt_airyLogDeriv {x : ℝ} (hx : airyAi x ≠ 0) :
    HasDerivAt airyLogDeriv (x - airyLogDeriv x ^ 2) x := by
  have h1 : HasDerivAt (deriv airyAi) (x * airyAi x) x := by
    simpa only [deriv_deriv_airyAi] using (differentiable_deriv_airyAi x).hasDerivAt
  have h2 : HasDerivAt airyAi (deriv airyAi x) x := (differentiable_airyAi x).hasDerivAt
  refine (h1.div h2 hx).congr_deriv ?_
  rw [airyLogDeriv_def]
  field_simp [hx]

/-- **Pointwise Riccati derivative identity**: wherever `Real.airyAi x ≠ 0`,
`deriv Real.airyLogDeriv x = x - (Real.airyLogDeriv x)^2`. -/
theorem deriv_airyLogDeriv {x : ℝ} (hx : airyAi x ≠ 0) :
    deriv airyLogDeriv x = x - airyLogDeriv x ^ 2 :=
  (hasDerivAt_airyLogDeriv hx).deriv

/-- **Uniform `O(1 + √|x|)` growth bound for `Real.airyLogDeriv` on `[-a'_1, ∞)`**:
there exists `K > 0` such that `|Ai'(x) / Ai(x)| ≤ K * (1 + √|x|)` for all `x ≥ -a'_1`. -/
theorem exists_abs_airyLogDeriv_le_one_add_sqrt :
    ∃ K > 0, ∀ x : ℝ, -derivAiryAiNegZero 1 ≤ x → |airyLogDeriv x| ≤ K * (1 + Real.sqrt |x|) := by
  have hcont : ContinuousOn airyLogDeriv (Set.Icc (-derivAiryAiNegZero 1) 1) :=
    continuous_deriv_airyAi.continuousOn.div continuous_airyAi.continuousOn
      fun t (ht : t ∈ Set.Icc _ _) ↦ (airyAi_pos_of_ge_neg_derivAiryAiNegZero_one ht.1).ne'
  obtain ⟨C₀, hC₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  set K : ℝ := max C₀ (3 / 2)
  refine ⟨K, lt_of_lt_of_le (by norm_num : (0 : ℝ) < 3 / 2) (le_max_right _ _), fun x hx ↦ ?_⟩
  rcases le_or_gt x 1 with hx1 | hx1
  · have h1 : 1 ≤ 1 + Real.sqrt |x| := by linarith [Real.sqrt_nonneg |x|]
    calc |airyLogDeriv x| ≤ C₀ := by simpa [Real.norm_eq_abs] using hC₀ x ⟨hx, hx1⟩
      _ ≤ K * 1 := by linarith [le_max_left C₀ (3 / 2)]
      _ ≤ K * (1 + Real.sqrt |x|) :=
          mul_le_mul_of_nonneg_left h1 (lt_of_lt_of_le (by norm_num) (le_max_right C₀ (3 / 2))).le
  · have hx0 : 0 < x := zero_lt_one.trans hx1
    have hneg : airyLogDeriv x < 0 :=
      airyLogDeriv_neg_of_gt_neg_derivAiryAiNegZero_one
        (lt_of_lt_of_le (neg_lt_zero.mpr (derivAiryAiNegZero_pos le_rfl)) hx0.le)
    have habs : |airyLogDeriv x| = -(deriv airyAi x) / airyAi x := by
      rw [abs_of_neg hneg, airyLogDeriv_def, neg_div]
    have hinv : 1 / (2 * x) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    have hK_ge : 1 ≤ K := le_trans (by norm_num) (le_max_right C₀ (3 / 2))
    rw [habs, abs_of_pos hx0]
    calc -(deriv airyAi x) / airyAi x
        ≤ Real.sqrt x + 1 / (2 * x) := neg_deriv_airyAi_div_airyAi_le_add_inv hx0
      _ ≤ 1 * (1 + Real.sqrt x) := by linarith
      _ ≤ K * (1 + Real.sqrt x) :=
          mul_le_mul_of_nonneg_right hK_ge (by positivity)

/-- **Uniform `O((1 + √|x|)⁻¹)` derivative decay bound for `Real.airyLogDeriv` on `[-a'_1, ∞)`**:
there exists `K > 0` such that `|(Ai' / Ai)'(x)| ≤ K / (1 + √|x|)` for all `x ≥ -a'_1`. -/
theorem exists_abs_deriv_airyLogDeriv_le_div_one_add_sqrt :
    ∃ K > 0, ∀ x : ℝ, -derivAiryAiNegZero 1 ≤ x →
      |deriv airyLogDeriv x| ≤ K / (1 + Real.sqrt |x|) := by
  have hcont : ContinuousOn (fun t : ℝ ↦ t - airyLogDeriv t ^ 2)
      (Set.Icc (-derivAiryAiNegZero 1) 1) :=
    continuous_id.continuousOn.sub
      ((continuous_deriv_airyAi.continuousOn.div continuous_airyAi.continuousOn
        fun t (ht : t ∈ Set.Icc _ _) ↦
          (airyAi_pos_of_ge_neg_derivAiryAiNegZero_one ht.1).ne').pow 2)
  obtain ⟨C₀, hC₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  set M : ℝ := 1 + Real.sqrt (max (derivAiryAiNegZero 1) 1)
  have hM_pos : 0 < M := by positivity
  set K : ℝ := max (max C₀ 0 * M) 4
  refine ⟨K, lt_of_lt_of_le (by norm_num : (0 : ℝ) < 4) (le_max_right _ _), fun x hx ↦ ?_⟩
  rcases le_or_gt x 1 with hx1 | hx1
  · have hAi_ne : airyAi x ≠ 0 := (airyAi_pos_of_ge_neg_derivAiryAiNegZero_one hx).ne'
    have hC0_bd : |x - airyLogDeriv x ^ 2| ≤ C₀ := by
      simpa [Real.norm_eq_abs] using hC₀ x ⟨hx, hx1⟩
    have hbd0 : |deriv airyLogDeriv x| ≤ max C₀ 0 := by
      rw [deriv_airyLogDeriv hAi_ne]
      exact hC0_bd.trans (le_max_left _ _)
    have habs_le : |x| ≤ max (derivAiryAiNegZero 1) 1 := by
      rw [abs_le]
      exact ⟨by linarith [le_max_left (derivAiryAiNegZero 1) 1],
        hx1.trans (le_max_right _ _)⟩
    have hden_le : 1 + Real.sqrt |x| ≤ M := by
      dsimp only [M]
      linarith [Real.sqrt_le_sqrt habs_le]
    have hden_pos : 0 < 1 + Real.sqrt |x| := by positivity
    calc |deriv airyLogDeriv x|
        ≤ max C₀ 0 := hbd0
      _ = (max C₀ 0 * M) / M := by field_simp [hM_pos.ne']
      _ ≤ (max C₀ 0 * M) / (1 + Real.sqrt |x|) :=
          div_le_div_of_nonneg_left (by positivity) hden_pos hden_le
      _ ≤ K / (1 + Real.sqrt |x|) :=
          div_le_div_of_nonneg_right (le_max_left _ _) hden_pos.le
  · have hx0 : 0 < x := zero_lt_one.trans hx1
    have hAi_ne : airyAi x ≠ 0 := (airyAi_pos_of_nonneg hx0.le).ne'
    have hsq1 : 1 ≤ Real.sqrt x := by
      simpa using Real.sqrt_le_sqrt hx1.le
    have hsq_pos : 0 < Real.sqrt x := zero_lt_one.trans_le hsq1
    have hneg_lt : airyLogDeriv x < 0 :=
      airyLogDeriv_neg_of_gt_neg_derivAiryAiNegZero_one
        (lt_of_lt_of_le (neg_lt_zero.mpr (derivAiryAiNegZero_pos le_rfl)) hx0.le)
    have hlb : Real.sqrt x ≤ -airyLogDeriv x := by
      rw [airyLogDeriv_def, ← neg_div]
      exact sqrt_le_neg_deriv_airyAi_div_airyAi hx0
    have hub : -airyLogDeriv x ≤ Real.sqrt x + 1 / (2 * x) := by
      rw [airyLogDeriv_def, ← neg_div]
      exact neg_deriv_airyAi_div_airyAi_le_add_inv hx0
    have hsq_lb : x ≤ airyLogDeriv x ^ 2 := by
      have h1 : Real.sqrt x ^ 2 ≤ (-airyLogDeriv x) ^ 2 := by nlinarith
      rw [Real.sq_sqrt hx0.le, neg_sq] at h1
      exact h1
    have hsq_ub : airyLogDeriv x ^ 2 ≤ x + 2 / Real.sqrt x := by
      have h1 : (-airyLogDeriv x) ^ 2 ≤ (Real.sqrt x + 1 / (2 * x)) ^ 2 := by nlinarith
      rw [neg_sq] at h1
      have hcross : 2 * Real.sqrt x * (1 / (2 * x)) = 1 / Real.sqrt x := by
        have hsqx_sq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx0.le
        field_simp [hx0.ne', hsq_pos.ne']
        linarith
      have htail : (1 / (2 * x)) ^ 2 ≤ 1 / Real.sqrt x := by
        have hsq_le_x : Real.sqrt x ≤ x := by nlinarith [Real.mul_self_sqrt hx0.le]
        have h1 : 1 ≤ 4 * x ^ 2 / Real.sqrt x := by
          rw [le_div_iff₀ hsq_pos]
          nlinarith
        rw [div_pow, one_pow, div_le_div_iff₀ (by positivity) hsq_pos]
        rw [le_div_iff₀ hsq_pos] at h1
        linarith
      have hexp : (Real.sqrt x + 1 / (2 * x)) ^ 2 =
          Real.sqrt x ^ 2 + 2 * Real.sqrt x * (1 / (2 * x)) + (1 / (2 * x)) ^ 2 := by ring
      rw [hexp, Real.sq_sqrt hx0.le, hcross] at h1
      linarith [show 1 / Real.sqrt x + 1 / Real.sqrt x = 2 / Real.sqrt x by ring]
    have habs_deriv : |deriv airyLogDeriv x| ≤ 2 / Real.sqrt x := by
      rw [deriv_airyLogDeriv hAi_ne, abs_of_nonpos (by linarith)]
      linarith
    have hden_pos : 0 < 1 + Real.sqrt |x| := by positivity
    rw [abs_of_pos hx0] at hden_pos ⊢
    calc |deriv airyLogDeriv x|
        ≤ 2 / Real.sqrt x := habs_deriv
      _ ≤ 4 / (1 + Real.sqrt x) := by
          rw [div_le_div_iff₀ hsq_pos hden_pos]
          linarith
      _ ≤ K / (1 + Real.sqrt x) :=
          div_le_div_of_nonneg_right (le_max_right _ _) hden_pos.le

/-- **Sharp `+∞` asymptotic ratio for `Real.airyLogDeriv`**:
`Ai'(x) / (√x * Ai(x)) → -1` as `x → +∞`. -/
theorem tendsto_airyLogDeriv_div_sqrt_atTop :
    Filter.Tendsto (fun x : ℝ ↦ airyLogDeriv x / Real.sqrt x) Filter.atTop (nhds (-1)) := by
  have hzero : Filter.Tendsto (fun x : ℝ ↦ airyLogDeriv x / Real.sqrt x + 1)
      Filter.atTop (nhds 0) := by
    refine squeeze_zero_norm' ?_
      (by simpa [one_div] using tendsto_inv_atTop_zero.const_mul (1 / 2 : ℝ))
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx1
    have hx0 : 0 < x := zero_lt_one.trans hx1
    have hsq1 : 1 ≤ Real.sqrt x := by simpa using Real.sqrt_le_sqrt hx1.le
    have hsq_pos : 0 < Real.sqrt x := zero_lt_one.trans_le hsq1
    have hlb : Real.sqrt x ≤ -airyLogDeriv x := by
      rw [airyLogDeriv_def, ← neg_div]
      exact sqrt_le_neg_deriv_airyAi_div_airyAi hx0
    have hub : -airyLogDeriv x ≤ Real.sqrt x + 1 / (2 * x) := by
      rw [airyLogDeriv_def, ← neg_div]
      exact neg_deriv_airyAi_div_airyAi_le_add_inv hx0
    have hnonpos : airyLogDeriv x / Real.sqrt x + 1 ≤ 0 := by
      rw [div_add_one hsq_pos.ne', div_nonpos_iff]
      exact Or.inr ⟨by linarith, hsq_pos.le⟩
    have hge : -(1 / (2 * x)) ≤ airyLogDeriv x / Real.sqrt x + 1 := by
      have hdiv : (-airyLogDeriv x) / Real.sqrt x ≤ 1 + (1 / (2 * x)) / Real.sqrt x := by
        rw [div_le_iff₀ hsq_pos]
        calc -airyLogDeriv x ≤ Real.sqrt x + 1 / (2 * x) := hub
          _ = (1 + (1 / (2 * x)) / Real.sqrt x) * Real.sqrt x := by
              field_simp [hsq_pos.ne']
      have htail : (1 / (2 * x)) / Real.sqrt x ≤ 1 / (2 * x) :=
        div_le_self (by positivity) hsq1
      have hneg_div : (-airyLogDeriv x) / Real.sqrt x = -(airyLogDeriv x / Real.sqrt x) :=
        neg_div _ _
      linarith
    rw [Real.norm_eq_abs, abs_of_nonpos hnonpos]
    linarith [show (2 : ℝ)⁻¹ * x⁻¹ = 1 / (2 * x) by ring]
  simpa using hzero.sub_const 1

/-- `Real.airyLogDeriv x → -∞` as `x → +∞`. -/
theorem tendsto_airyLogDeriv_atTop :
    Filter.Tendsto airyLogDeriv Filter.atTop Filter.atBot := by
  refine tendsto_atBot.mpr fun B ↦ ?_
  filter_upwards [eventually_gt_atTop (max 0 (-B) ^ 2)] with x hx
  have hx0 : 0 < x := lt_of_le_of_lt (sq_nonneg _) hx
  have hlb : Real.sqrt x ≤ -airyLogDeriv x := by
    rw [airyLogDeriv_def, ← neg_div]
    exact sqrt_le_neg_deriv_airyAi_div_airyAi hx0
  have hsq_gt : max 0 (-B) < Real.sqrt x := by
    rw [← Real.sqrt_sq (le_max_left 0 (-B))]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) hx
  have hB : -B ≤ max 0 (-B) := le_max_right 0 (-B)
  linarith

/-- `deriv Real.airyLogDeriv x → 0` as `x → +∞`. -/
theorem tendsto_deriv_airyLogDeriv_atTop :
    Filter.Tendsto (deriv airyLogDeriv) Filter.atTop (nhds 0) := by
  obtain ⟨K, _, hbd⟩ := exists_abs_deriv_airyLogDeriv_le_div_one_add_sqrt
  have hlim : Filter.Tendsto (fun x : ℝ ↦ K / (1 + Real.sqrt |x|)) Filter.atTop (nhds 0) := by
    refine tendsto_const_nhds.div_atTop ?_
    refine Filter.tendsto_atTop_add_const_left Filter.atTop 1 ?_
    exact Real.tendsto_sqrt_atTop.comp tendsto_abs_atTop_atTop
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [eventually_ge_atTop (-derivAiryAiNegZero 1)] with x hx
  simpa [Real.norm_eq_abs] using hbd x hx

end Real
