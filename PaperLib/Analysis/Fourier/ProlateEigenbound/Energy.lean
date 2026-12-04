module

public import PaperLib.Analysis.Fourier.ProlateEigenbound.Window

import PaperLib.Analysis.SpecialFunctions.HankelLargeArg
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Spectral Tail and Spatial $L^2$ Energy Bounds for the $I_{-1/4}$ Radial Window

Quantitative spectral and spatial $L^2$ energy estimates for `Real.besselIWindow`:

1. **Uniform $O(c^{-1})$ spectral $L^2$ tail bound**: combining Poisson's Gamma bound on
   $(1, \sqrt{1 + c^{-2}}]$ and Hankel's $O(x^{-1/2})$ decay on $(\sqrt{1 + c^{-2}}, \infty)$,
   both spectral tails over $(c, \infty)$ and $(-\infty, -c)$ are $\le C / c$ for $c \ge 1$.
2. **Spatial $L^2$ energy lower bound**: Gamma log-convexity gives
   $\Gamma(j + 3/4) \le j^{-1/4} j!$, tail dominance gives
   $(x/2)^{1/4} I_{-1/4}(x) \ge \frac{2}{3}(x/8)^{1/4} I_0(x)$ ($x \ge 8$), and the circle integral
   gives $\int_{\mathbb{R}} \psi_c(t)^2\,dt \ge C c^{-3/2} e^{2c}$ ($c \ge 16$).

## Main declarations

* `MeasureTheory.norm_sq_bochnerFourier_besselIWindow_mul_eq`,
  `MeasureTheory.integrableOn_rpow_neg_three_fourths_Ioi_one`,
  `MeasureTheory.exists_integral_norm_sq_bochnerFourier_besselIWindow_tail_le`.
* `Real.Gamma_add_three_fourths_le`, `Real.rpow_quarter_mul_besselI_neg_quarter_ge`,
  `Real.besselIWindow_ge_mul_besselI_zero`, `Real.besselI_zero_ge_exp_div_sqrt`,
  `Real.exists_integral_besselIWindow_sq_ge`.
-/

public section

noncomputable section

open Filter Set MeasureTheory
open scoped Nat Topology Real FourierTransform InnerProductSpace

namespace MeasureTheory

/-! ### Section 3: Uniform $O(c^{-1})$ spectral $L^2$ tail bound -/

private lemma continuous_besselJ_of_pos {ν : ℝ} (hν : 0 < ν) : Continuous (Real.besselJ ν) := by
  rw [show Real.besselJ ν = fun x : ℝ ↦ (x / 2) ^ ν *
      (Complex.regularizedHGFun 0 {((ν + 1 : ℝ) : ℂ)} (-((x / 2) ^ 2) : ℝ)).re from
    funext (Real.besselJ_eq_rpow_mul ν)]
  exact ((continuous_id.div_const 2).rpow_const fun _ ↦ Or.inr hν.le).mul
    (Complex.continuous_regularizedHGFun_zero_singleton_ofReal_re.comp
      (f := fun x : ℝ ↦ (ν + 1, -((x / 2) ^ 2))) (by fun_prop))

/-- Rescaling identity on `(1, ∞)`: for `0 < c` and `1 < v`,
`‖bochnerFourier (besselIWindow c) (c * v)‖^2 * c` equals
`(v^2 - 1)^(-1/4) * |J_{1/4}(c √(v^2 - 1))|^2`. -/
theorem norm_sq_bochnerFourier_besselIWindow_mul_eq {c v : ℝ} (hc : 0 < c) (hv : 1 < v) :
    ‖bochnerFourier (fun t : ℝ ↦ (Real.besselIWindow c t : ℂ)) (c * v)‖ ^ 2 * c =
      (v ^ 2 - 1) ^ (-(1 / 4 : ℝ)) *
        |Real.besselJ (1 / 4) (c * Real.sqrt (v ^ 2 - 1))| ^ 2 := by
  have hcw : c < |c * v| := by
    rw [abs_of_pos (mul_pos hc (zero_lt_one.trans hv))]; exact lt_mul_of_one_lt_right hc hv
  have hdiff : 0 < v ^ 2 - 1 := by nlinarith
  have hsqrt_eq : Real.sqrt ((c * v) ^ 2 - c ^ 2) = c * Real.sqrt (v ^ 2 - 1) := by
    rw [show (c * v) ^ 2 - c ^ 2 = c ^ 2 * (v ^ 2 - 1) by ring,
      Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc.le]
  have hpow : (c * Real.sqrt (v ^ 2 - 1)) ^ (-(1 / 4 : ℝ)) =
      c ^ (-(1 / 4 : ℝ)) * (v ^ 2 - 1) ^ (-(1 / 8 : ℝ)) := by
    rw [Real.mul_rpow hc.le (Real.sqrt_nonneg _), Real.sqrt_eq_rpow, ← Real.rpow_mul hdiff.le,
      show (1 / 2 : ℝ) * -(1 / 4) = -(1 / 8) by norm_num]
  have hc_pow : (c ^ (-(1 / 4 : ℝ)) * c ^ (-(1 / 4 : ℝ))) ^ 2 * c = 1 := by
    rw [← Real.rpow_add hc, ← Real.rpow_natCast _ 2, ← Real.rpow_mul hc.le]
    nth_rw 2 [← Real.rpow_one c]; rw [← Real.rpow_add hc]; norm_num
  have hv_pow : ((v ^ 2 - 1) ^ (-(1 / 8 : ℝ))) ^ 2 = (v ^ 2 - 1) ^ (-(1 / 4 : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hdiff.le]; congr 1; norm_num
  rw [bochnerFourier_besselIWindow_eq hc hcw, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    hsqrt_eq, hpow]
  calc _ = ((c ^ (-(1 / 4 : ℝ)) * c ^ (-(1 / 4 : ℝ))) ^ 2 * c) *
        ((v ^ 2 - 1) ^ (-(1 / 8 : ℝ))) ^ 2 *
        |Real.besselJ (1 / 4) (c * Real.sqrt (v ^ 2 - 1))| ^ 2 := by rw [sq_abs]; ring
    _ = _ := by rw [hc_pow, one_mul, hv_pow]

/-- Integrability of `(v ^ 2 - 1) ^ (-3 / 4)` on `(1, ∞)`. -/
theorem integrableOn_rpow_neg_three_fourths_Ioi_one :
    IntegrableOn (fun v : ℝ ↦ (v ^ 2 - 1) ^ (-(3 / 4 : ℝ))) (Set.Ioi 1) := by
  have himg : (fun v : ℝ ↦ v ^ 2 - 1) '' Ioo (1 : ℝ) 2 = Ioo (0 : ℝ) 3 := by
    ext u; simp only [mem_image, mem_Ioo]
    refine ⟨fun ⟨v, ⟨hv1, hv2⟩, huv⟩ ↦ huv ▸ ⟨by nlinarith, by nlinarith⟩,
      fun ⟨hu0, hu3⟩ ↦ ⟨Real.sqrt (u + 1), ⟨?_, ?_⟩, by rw [Real.sq_sqrt (by linarith)]; ring⟩⟩
    · nth_rw 1 [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by linarith)
    · rw [show (2 : ℝ) = Real.sqrt (2 ^ 2) by rw [Real.sqrt_sq zero_le_two]]
      exact Real.sqrt_lt_sqrt (by linarith) (by linarith)
  have hu_int : IntegrableOn (fun u : ℝ ↦ u ^ (-(3 / 4 : ℝ))) (Ioo 0 3) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).mp
      (intervalIntegral.intervalIntegrable_rpow' (by norm_num))
  have hv_int : IntegrableOn (fun v : ℝ ↦ (2 * v) * (v ^ 2 - 1) ^ (-(3 / 4 : ℝ))) (Ioo 1 2) := by
    have hderiv : ∀ v ∈ Ioo (1 : ℝ) 2,
        HasDerivWithinAt (fun t : ℝ ↦ t ^ 2 - 1) (2 * v) (Ioo 1 2) v := fun v _ ↦
      (((hasDerivAt_pow 2 v).sub_const 1).congr_deriv (by simp [mul_comm])).hasDerivWithinAt
    have h := (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo hderiv
      (fun u hu v hv huv ↦ by nlinarith [hu.1, hv.1])
      (fun u : ℝ ↦ u ^ (-(3 / 4 : ℝ)))).mp (himg ▸ hu_int)
    exact h.congr_fun (fun v hv ↦ by
      dsimp only; rw [smul_eq_mul, abs_of_pos (by linarith [hv.1])]) measurableSet_Ioo
  have hnear : IntegrableOn (fun v : ℝ ↦ (v ^ 2 - 1) ^ (-(3 / 4 : ℝ))) (Ioc 1 2) := by
    refine IntegrableOn.congr_set_ae ?_ Ioo_ae_eq_Ioc.symm
    refine (hv_int.const_mul (1 / 2 : ℝ)).mono'
      ((by fun_prop : Measurable fun v : ℝ ↦ (v ^ 2 - 1) ^ (-(3 / 4 : ℝ))).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
    have h1 : 0 ≤ (v ^ 2 - 1) ^ (-(3 / 4 : ℝ)) := Real.rpow_nonneg (by nlinarith [hv.1]) _
    rw [Real.norm_of_nonneg h1, show (1 / 2 : ℝ) * (2 * v * (v ^ 2 - 1) ^ (-(3 / 4 : ℝ))) =
      v * (v ^ 2 - 1) ^ (-(3 / 4 : ℝ)) by ring]
    exact le_mul_of_one_le_left h1 hv.1.le
  have hfar : IntegrableOn (fun v : ℝ ↦ (v ^ 2 - 1) ^ (-(3 / 4 : ℝ))) (Ioi 2) := by
    refine (((integrableOn_Ioi_rpow_iff (s := -(3 / 2 : ℝ)) (by norm_num)).mpr
      (by norm_num)).const_mul ((2 : ℝ) ^ (3 / 4 : ℝ))).mono'
      ((by fun_prop : Measurable fun v : ℝ ↦ (v ^ 2 - 1) ^ (-(3 / 4 : ℝ))).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v (hv : 2 < v)
    have h1 : 0 < v ^ 2 - 1 := by nlinarith
    have hv2_pos : 0 < v ^ 2 / 2 := by positivity
    have hpow2 : (v ^ 2 / 2) ^ (-(3 / 4 : ℝ)) = (2 : ℝ) ^ (3 / 4 : ℝ) * v ^ (-(3 / 2 : ℝ)) := by
      rw [Real.div_rpow (sq_nonneg v) zero_le_two, div_eq_mul_inv,
        ← Real.rpow_neg zero_le_two (-(3 / 4 : ℝ)), neg_neg, ← Real.rpow_natCast v 2,
        ← Real.rpow_mul (by linarith), mul_comm (v ^ _)]; congr 2; push_cast; norm_num
    rw [Real.norm_of_nonneg (Real.rpow_nonneg h1.le _), ← hpow2,
      Real.rpow_neg h1.le, Real.rpow_neg hv2_pos.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos hv2_pos _)
      (Real.rpow_le_rpow hv2_pos.le (by nlinarith) (by norm_num))
  rw [← Ioc_union_Ioi_eq_Ioi (by norm_num : (1 : ℝ) ≤ 2)]
  exact hnear.union hfar

private lemma integrableOn_and_integral_norm_sq_tail_Ioi_le {C_H : ℝ}
    (hCH : ∀ x : ℝ, 1 ≤ x → |Real.besselJ (1 / 4) x| ≤ C_H * x ^ (-(1 / 2 : ℝ)))
    {c : ℝ} (hc : 1 ≤ c) :
    IntegrableOn
        (fun w : ℝ ↦ ‖bochnerFourier (fun t : ℝ ↦ (Real.besselIWindow c t : ℂ)) w‖ ^ 2)
        (Ioi c) ∧
      (∫ w in Ioi c,
          ‖bochnerFourier (fun t : ℝ ↦ (Real.besselIWindow c t : ℂ)) w‖ ^ 2) ≤
        ((2 * Real.sqrt 2 * (Real.Gamma (5 / 4)) ^ 2)⁻¹ +
          C_H ^ 2 * ∫ v in Ioi (1 : ℝ), (v ^ 2 - 1) ^ (-(3 / 4 : ℝ))) / c := by
  have hc_pos : 0 < c := zero_lt_one.trans_le hc
  set v0 := Real.sqrt (1 + (c ^ 2)⁻¹)
  have hv0_sq : v0 ^ 2 = 1 + (c ^ 2)⁻¹ := Real.sq_sqrt (by positivity)
  have hv0_gt_one : 1 < v0 := by
    have hlt : (1 : ℝ) ^ 2 < v0 ^ 2 := by rw [hv0_sq]; linarith [inv_pos.mpr (pow_pos hc_pos 2)]
    nlinarith [Real.sqrt_nonneg (1 + (c ^ 2)⁻¹)]
  let L : ℝ → ℝ := fun v ↦
    (v ^ 2 - 1) ^ (-(1 / 4 : ℝ)) * |Real.besselJ (1 / 4) (c * Real.sqrt (v ^ 2 - 1))| ^ 2
  have hL_cont : ContinuousOn L (Ioi 1) := ContinuousOn.mul
    (fun v (hv : 1 < v) ↦ (((continuousAt_pow v 2).sub continuousAt_const).rpow_const
      (by change v ^ 2 - 1 ≠ 0 ∨ _; left; nlinarith)).continuousWithinAt)
    ((continuous_abs.comp ((continuous_besselJ_of_pos (by norm_num)).comp
      (continuous_const.mul (Real.continuous_sqrt.comp
        ((continuous_pow 2).sub continuous_const))))).pow 2).continuousOn
  have hgam_pos : 0 < Real.Gamma (5 / 4 : ℝ) := Real.Gamma_pos_of_pos (by norm_num)
  have hnear_le : ∀ v ∈ Ioc 1 v0,
      L v ≤ c ^ (1 / 2 : ℝ) / (Real.sqrt 2 * (Real.Gamma (5 / 4)) ^ 2) := fun v hv ↦ by
    have hdiff : 0 < v ^ 2 - 1 := by nlinarith [hv.1]
    have hrad : 0 < Real.sqrt (v ^ 2 - 1) := Real.sqrt_pos.mpr hdiff
    have hgam := Real.abs_besselJ_le_div_Gamma (ν := 1 / 4) (by norm_num) (mul_pos hc_pos hrad)
    rw [show (1 / 4 : ℝ) + 1 = 5 / 4 by norm_num] at hgam
    have hpow_sq : ((c * Real.sqrt (v ^ 2 - 1) / 2) ^ (1 / 4 : ℝ)) ^ 2 =
        c ^ (1 / 2 : ℝ) * (v ^ 2 - 1) ^ (1 / 4 : ℝ) / Real.sqrt 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
        show (1 / 4 : ℝ) * (2 : ℕ) = 1 / 2 by push_cast; norm_num,
        Real.div_rpow (by positivity) zero_le_two, Real.mul_rpow hc_pos.le hrad.le,
        Real.sqrt_eq_rpow, ← Real.rpow_mul hdiff.le, ← Real.sqrt_eq_rpow 2]
      congr 2; ring_nf
    have hsq_gam : |Real.besselJ (1 / 4) (c * Real.sqrt (v ^ 2 - 1))| ^ 2 ≤
        c ^ (1 / 2 : ℝ) * (v ^ 2 - 1) ^ (1 / 4 : ℝ) /
          (Real.sqrt 2 * (Real.Gamma (5 / 4)) ^ 2) := by
      calc _ ≤ ((c * Real.sqrt (v ^ 2 - 1) / 2) ^ (1 / 4 : ℝ) / Real.Gamma (5 / 4)) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) hgam 2
        _ = (c ^ (1 / 2 : ℝ) * (v ^ 2 - 1) ^ (1 / 4 : ℝ) / Real.sqrt 2) /
              (Real.Gamma (5 / 4)) ^ 2 := by rw [div_pow, hpow_sq]
        _ = _ := by ring
    have hcancel : (v ^ 2 - 1) ^ (-(1 / 4 : ℝ)) * (v ^ 2 - 1) ^ (1 / 4 : ℝ) = 1 := by
      rw [← Real.rpow_add hdiff, neg_add_cancel, Real.rpow_zero]
    dsimp only [L]
    calc _ ≤ (v ^ 2 - 1) ^ (-(1 / 4 : ℝ)) * (c ^ (1 / 2 : ℝ) * (v ^ 2 - 1) ^ (1 / 4 : ℝ) /
            (Real.sqrt 2 * (Real.Gamma (5 / 4)) ^ 2)) :=
          mul_le_mul_of_nonneg_left hsq_gam (Real.rpow_nonneg hdiff.le _)
      _ = _ := by linear_combination (c ^ (1 / 2 : ℝ) /
          (Real.sqrt 2 * (Real.Gamma (5 / 4)) ^ 2)) * hcancel
  have hconst_int : IntegrableOn
      (fun _ : ℝ ↦ c ^ (1 / 2 : ℝ) / (Real.sqrt 2 * (Real.Gamma (5 / 4)) ^ 2)) (Ioc 1 v0) :=
    integrableOn_const (hs := measure_Ioc_lt_top.ne)
  have hnear_int : IntegrableOn L (Ioc 1 v0) := by
    refine hconst_int.mono'
      (hL_cont.mono Ioc_subset_Ioi_self |>.aestronglyMeasurable measurableSet_Ioc) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (by nlinarith [hv.1]) _) (sq_nonneg _))]
    exact hnear_le v hv
  have hnear_val : ∫ v in Ioc 1 v0, L v ≤
      (2 * Real.sqrt 2 * (Real.Gamma (5 / 4)) ^ 2)⁻¹ / c := by
    have hv0_sub : v0 - 1 ≤ 1 / (2 * c ^ 2) := by
      have hsq : v0 ^ 2 ≤ (1 + 1 / (2 * c ^ 2)) ^ 2 := by
        rw [hv0_sq]
        have : 0 ≤ (1 / (2 * c ^ 2)) ^ 2 := sq_nonneg _
        linarith [show (1 + 1 / (2 * c ^ 2)) ^ 2 =
          1 + (c ^ 2)⁻¹ + (1 / (2 * c ^ 2)) ^ 2 by field_simp [hc_pos.ne']; ring]
      linarith [(Real.sqrt_sq (by positivity : 0 ≤ v0)).symm.trans_le
        ((Real.sqrt_le_sqrt hsq).trans_eq
          (Real.sqrt_sq (by positivity : 0 ≤ 1 + 1 / (2 * c ^ 2))))]
    have hc_pow_le : c ^ (1 / 2 : ℝ) / c ^ 2 ≤ c⁻¹ := by
      rw [show c ^ (1 / 2 : ℝ) / c ^ 2 = c ^ (-(3 / 2 : ℝ)) by
          rw [← Real.rpow_natCast c 2, ← Real.rpow_sub hc_pos]; congr 1; push_cast; norm_num,
        ← Real.rpow_neg_one c]
      exact Real.rpow_le_rpow_of_exponent_le hc (by norm_num)
    calc ∫ v in Ioc 1 v0, L v
        ≤ ∫ _ in Ioc 1 v0, c ^ (1 / 2 : ℝ) / (Real.sqrt 2 * (Real.Gamma (5 / 4)) ^ 2) :=
          setIntegral_mono_on hnear_int hconst_int measurableSet_Ioc hnear_le
      _ = (v0 - 1) * (c ^ (1 / 2 : ℝ) / (Real.sqrt 2 * (Real.Gamma (5 / 4)) ^ 2)) := by
          rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hv0_gt_one.le]
      _ ≤ (1 / (2 * c ^ 2)) * (c ^ (1 / 2 : ℝ) / (Real.sqrt 2 * (Real.Gamma (5 / 4)) ^ 2)) := by
          gcongr
      _ = (2 * Real.sqrt 2 * (Real.Gamma (5 / 4)) ^ 2)⁻¹ * (c ^ (1 / 2 : ℝ) / c ^ 2) := by ring
      _ ≤ _ := by rw [div_eq_mul_inv _ c]; gcongr
  have hw_int := integrableOn_rpow_neg_three_fourths_Ioi_one
  have hfar_le : ∀ v ∈ Ioi v0, L v ≤ C_H ^ 2 * c⁻¹ * (v ^ 2 - 1) ^ (-(3 / 4 : ℝ)) :=
    fun v (hv : v0 < v) ↦ by
      have hv1 : 1 < v := hv0_gt_one.trans hv
      have hdiff : 0 < v ^ 2 - 1 := by nlinarith
      have hrad : 0 < Real.sqrt (v ^ 2 - 1) := Real.sqrt_pos.mpr hdiff
      have hx_ge_one : 1 ≤ c * Real.sqrt (v ^ 2 - 1) := by
        have hsq : c⁻¹ ^ 2 < v ^ 2 - 1 := by
          have : v0 ^ 2 < v ^ 2 := by nlinarith [hv0_gt_one]
          rw [inv_pow]; linarith [hv0_sq]
        have hlt := (Real.sqrt_sq (inv_nonneg.mpr hc_pos.le)).symm.trans_lt
          (Real.sqrt_lt_sqrt (by positivity) hsq)
        exact (mul_inv_cancel₀ hc_pos.ne').symm.le.trans
          (mul_le_mul_of_nonneg_left hlt.le hc_pos.le)
      have hpow_sq : (C_H * (c * Real.sqrt (v ^ 2 - 1)) ^ (-(1 / 2 : ℝ))) ^ 2 =
          C_H ^ 2 * c⁻¹ * (v ^ 2 - 1) ^ (-(1 / 2 : ℝ)) := by
        have hx_sq : ((c * Real.sqrt (v ^ 2 - 1)) ^ (-(1 / 2 : ℝ))) ^ 2 =
            c⁻¹ * (v ^ 2 - 1) ^ (-(1 / 2 : ℝ)) := by
          rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity),
            show -(1 / 2 : ℝ) * (2 : ℕ) = -1 by push_cast; norm_num, Real.rpow_neg_one, mul_inv,
            Real.sqrt_eq_rpow, ← Real.rpow_neg_one ((v ^ 2 - 1) ^ (1 / 2 : ℝ)),
            ← Real.rpow_mul hdiff.le]; congr 2; ring_nf
        rw [mul_pow, hx_sq]; ring
      have hsq_bd : |Real.besselJ (1 / 4) (c * Real.sqrt (v ^ 2 - 1))| ^ 2 ≤
          C_H ^ 2 * c⁻¹ * (v ^ 2 - 1) ^ (-(1 / 2 : ℝ)) :=
        (pow_le_pow_left₀ (abs_nonneg _) (hCH _ hx_ge_one) 2).trans_eq hpow_sq
      have hadd : (v ^ 2 - 1) ^ (-(1 / 4 : ℝ)) * (v ^ 2 - 1) ^ (-(1 / 2 : ℝ)) =
          (v ^ 2 - 1) ^ (-(3 / 4 : ℝ)) := by rw [← Real.rpow_add hdiff]; congr 1; norm_num
      dsimp only [L]
      calc _ ≤ (v ^ 2 - 1) ^ (-(1 / 4 : ℝ)) * (C_H ^ 2 * c⁻¹ * (v ^ 2 - 1) ^ (-(1 / 2 : ℝ))) :=
            mul_le_mul_of_nonneg_left hsq_bd (Real.rpow_nonneg hdiff.le _)
        _ = _ := by linear_combination C_H ^ 2 * c⁻¹ * hadd
  have hw_far_int := hw_int.mono_set (Ioi_subset_Ioi hv0_gt_one.le)
  have hfar_int : IntegrableOn L (Ioi v0) := by
    refine (hw_far_int.const_mul (C_H ^ 2 * c⁻¹)).mono'
      (hL_cont.mono (Ioi_subset_Ioi hv0_gt_one.le) |>.aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    rw [Real.norm_of_nonneg (mul_nonneg
      (Real.rpow_nonneg (by nlinarith [hv0_gt_one.trans hv]) _) (sq_nonneg _))]
    exact hfar_le v hv
  have hfar_val : ∫ v in Ioi v0, L v ≤
      (C_H ^ 2 * ∫ v in Ioi (1 : ℝ), (v ^ 2 - 1) ^ (-(3 / 4 : ℝ))) / c := by
    have hset : ∫ v in Ioi v0, (v ^ 2 - 1) ^ (-(3 / 4 : ℝ)) ≤
        ∫ v in Ioi (1 : ℝ), (v ^ 2 - 1) ^ (-(3 / 4 : ℝ)) :=
      setIntegral_mono_set hw_int (ae_restrict_of_forall_mem measurableSet_Ioi fun v hv ↦
        Real.rpow_nonneg (by nlinarith [mem_Ioi.mp hv]) _)
        (.of_forall (Ioi_subset_Ioi hv0_gt_one.le))
    calc ∫ v in Ioi v0, L v
        ≤ ∫ v in Ioi v0, C_H ^ 2 * c⁻¹ * (v ^ 2 - 1) ^ (-(3 / 4 : ℝ)) :=
          setIntegral_mono_on hfar_int (hw_far_int.const_mul _) measurableSet_Ioi hfar_le
      _ = C_H ^ 2 * c⁻¹ * ∫ v in Ioi v0, (v ^ 2 - 1) ^ (-(3 / 4 : ℝ)) := integral_const_mul _ _
      _ ≤ C_H ^ 2 * c⁻¹ * ∫ v in Ioi (1 : ℝ), (v ^ 2 - 1) ^ (-(3 / 4 : ℝ)) := by gcongr
      _ = _ := by rw [div_eq_mul_inv]; ring
  have hunion : Ioc 1 v0 ∪ Ioi v0 = Ioi 1 := Ioc_union_Ioi_eq_Ioi hv0_gt_one.le
  have hL_int : IntegrableOn L (Ioi 1) := hunion ▸ hnear_int.union hfar_int
  have hL_le : ∫ v in Ioi 1, L v ≤
      ((2 * Real.sqrt 2 * (Real.Gamma (5 / 4)) ^ 2)⁻¹ +
        C_H ^ 2 * ∫ v in Ioi (1 : ℝ), (v ^ 2 - 1) ^ (-(3 / 4 : ℝ))) / c := by
    conv_lhs => rw [← hunion]
    rw [setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hnear_int hfar_int]
    linarith [add_div ((2 * Real.sqrt 2 * (Real.Gamma (5 / 4)) ^ 2)⁻¹)
      (C_H ^ 2 * ∫ v in Ioi (1 : ℝ), (v ^ 2 - 1) ^ (-(3 / 4 : ℝ))) c]
  have himg : (fun v : ℝ ↦ c * v) '' Ioi (1 : ℝ) = Ioi c := by
    ext w; simp only [mem_image, mem_Ioi]
    refine ⟨fun ⟨v, hv, hw⟩ ↦ hw ▸ (lt_mul_iff_one_lt_right hc_pos).mpr hv,
      fun hw ↦ ⟨c⁻¹ * w, ?_, mul_inv_cancel_left₀ hc_pos.ne' w⟩⟩
    rwa [inv_mul_eq_div, one_lt_div hc_pos]
  have hderiv : ∀ v ∈ Ioi (1 : ℝ), HasDerivWithinAt (fun t : ℝ ↦ c * t) c (Ioi 1) v := fun v _ ↦
    (((hasDerivAt_id' v).const_mul c).congr_deriv (mul_one c)).hasDerivWithinAt
  have hinj : InjOn (fun v : ℝ ↦ c * v) (Ioi 1) := fun _ _ _ _ h ↦ mul_left_cancel₀ hc_pos.ne' h
  refine ⟨?_, ?_⟩
  · rw [← himg, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi hderiv hinj]
    exact hL_int.congr_fun (fun v hv ↦ by
      rw [abs_of_pos hc_pos, smul_eq_mul, mul_comm c,
        norm_sq_bochnerFourier_besselIWindow_mul_eq hc_pos hv]) measurableSet_Ioi
  · have heq : ∫ w in Ioi c,
          ‖bochnerFourier (fun t : ℝ ↦ (Real.besselIWindow c t : ℂ)) w‖ ^ 2 =
        ∫ v in Ioi 1, L v := by
      rw [← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hinj]
      exact setIntegral_congr_fun measurableSet_Ioi fun v hv ↦ by
        rw [abs_of_pos hc_pos, smul_eq_mul, mul_comm c,
          norm_sq_bochnerFourier_besselIWindow_mul_eq hc_pos hv]
    exact heq ▸ hL_le

/-- **Uniform $O(c^{-1})$ spectral $L^2$ tail bound for `Real.besselIWindow`**: there exists a
universal constant `C > 0` such that for all `1 ≤ c`, the $L^2$ energy of
`bochnerFourier (fun t ↦ (Real.besselIWindow c t : ℂ))` on both `(c, ∞)` and `(-∞, -c)` is
integrable and bounded above by `C / c`. -/
theorem exists_integral_norm_sq_bochnerFourier_besselIWindow_tail_le :
    ∃ C > 0, ∀ {c : ℝ}, 1 ≤ c →
      IntegrableOn
          (fun w : ℝ ↦ ‖bochnerFourier (fun t : ℝ ↦ (Real.besselIWindow c t : ℂ)) w‖ ^ 2)
          (Set.Ioi c) ∧
        IntegrableOn
          (fun w : ℝ ↦ ‖bochnerFourier (fun t : ℝ ↦ (Real.besselIWindow c t : ℂ)) w‖ ^ 2)
          (Set.Iio (-c)) ∧
        (∫ w in Set.Ioi c,
            ‖bochnerFourier (fun t : ℝ ↦ (Real.besselIWindow c t : ℂ)) w‖ ^ 2) ≤ C / c ∧
        (∫ w in Set.Iio (-c),
            ‖bochnerFourier (fun t : ℝ ↦ (Real.besselIWindow c t : ℂ)) w‖ ^ 2) ≤ C / c := by
  obtain ⟨C_H, _, hCH⟩ :=
    Real.exists_abs_besselJ_le_rpow_neg_half_of_hankel (ν := 1 / 4) (by norm_num)
  have hgam_pos : 0 < Real.Gamma (5 / 4 : ℝ) := Real.Gamma_pos_of_pos (by norm_num)
  have hint_nn : 0 ≤ ∫ v in Ioi (1 : ℝ), (v ^ 2 - 1) ^ (-(3 / 4 : ℝ)) :=
    setIntegral_nonneg measurableSet_Ioi fun v (hv : 1 < v) ↦ Real.rpow_nonneg (by nlinarith) _
  set C := (2 * Real.sqrt 2 * (Real.Gamma (5 / 4)) ^ 2)⁻¹ +
    C_H ^ 2 * ∫ v in Ioi (1 : ℝ), (v ^ 2 - 1) ^ (-(3 / 4 : ℝ))
  refine ⟨C, by positivity, fun {c} hc ↦ ?_⟩
  obtain ⟨hIoi, hIoi_le⟩ := integrableOn_and_integral_norm_sq_tail_Ioi_le hCH hc
  have himg : Neg.neg '' Ioi c = Iio (-c) := by ext w; simp
  have hIio : IntegrableOn
      (fun w : ℝ ↦ ‖bochnerFourier (fun t : ℝ ↦ (Real.besselIWindow c t : ℂ)) w‖ ^ 2)
      (Iio (-c)) := by
    rw [← himg, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
      (fun w _ ↦ (hasDerivAt_neg w).hasDerivWithinAt) neg_injective.injOn]
    exact hIoi.congr_fun (fun w _ ↦ by
      rw [abs_neg, abs_one, one_smul, bochnerFourier_besselIWindow_neg]) measurableSet_Ioi
  have hIio_eq : ∫ w in Iio (-c),
        ‖bochnerFourier (fun t : ℝ ↦ (Real.besselIWindow c t : ℂ)) w‖ ^ 2 =
      ∫ w in Ioi c, ‖bochnerFourier (fun t : ℝ ↦ (Real.besselIWindow c t : ℂ)) w‖ ^ 2 := by
    rw [← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
      (fun w _ ↦ (hasDerivAt_neg w).hasDerivWithinAt) neg_injective.injOn]
    exact setIntegral_congr_fun measurableSet_Ioi fun w _ ↦ by
      rw [abs_neg, abs_one, one_smul, bochnerFourier_besselIWindow_neg]
  exact ⟨hIoi, hIio, hIoi_le, hIio_eq ▸ hIoi_le⟩

end MeasureTheory


namespace Real

/-! ### Section 4: Spatial $L^2$ energy lower bound for `Real.besselIWindow` -/

/-- Gamma log-convexity upper bound: `Γ(j + 3/4) ≤ j^(-1/4) * j!` for every `j ≥ 1`. -/
theorem Gamma_add_three_fourths_le {j : ℕ} (hj : 1 ≤ j) :
    Real.Gamma ((j : ℝ) + 3 / 4) ≤ (j : ℝ) ^ (-(1 / 4 : ℝ)) * (j ! : ℝ) := by
  have hj_pos : (0 : ℝ) < j := Nat.cast_pos.mpr hj
  have hj1_pos : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  have hconv := Real.convexOn_log_Gamma.2 (Set.mem_Ioi.mpr hj1_pos) (Set.mem_Ioi.mpr hj_pos)
    (by norm_num : (0 : ℝ) ≤ 3 / 4) (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num)
  simp only [Function.comp_apply, smul_eq_mul] at hconv
  have hgam_j1 : Real.Gamma ((j : ℝ) + 1) = (j ! : ℝ) := Real.Gamma_nat_eq_factorial j
  have hgam_j : Real.Gamma (j : ℝ) = (j ! : ℝ) / (j : ℝ) := by
    have hrec := Real.Gamma_add_one hj_pos.ne'
    rw [hgam_j1] at hrec; field_simp [hj_pos.ne']; linarith
  have hfac_pos : (0 : ℝ) < (j ! : ℝ) := by positivity
  have hexp := Real.exp_le_exp.mpr hconv
  rw [show (3 / 4 : ℝ) * ((j : ℝ) + 1) + 1 / 4 * (j : ℝ) = (j : ℝ) + 3 / 4 by ring,
    Real.exp_log (Real.Gamma_pos_of_pos (by positivity)), Real.exp_add,
    mul_comm (3 / 4 : ℝ), mul_comm (1 / 4 : ℝ), Real.exp_mul, Real.exp_mul,
    Real.exp_log (Real.Gamma_pos_of_pos hj1_pos), Real.exp_log (Real.Gamma_pos_of_pos hj_pos),
    hgam_j1, hgam_j, Real.div_rpow hfac_pos.le hj_pos.le, ← mul_div_assoc, ← Real.rpow_add hfac_pos,
    show (3 / 4 : ℝ) + 1 / 4 = 1 by norm_num, Real.rpow_one,
    div_eq_mul_inv _ ((j : ℝ) ^ (1 / 4 : ℝ)), ← Real.rpow_neg hj_pos.le, mul_comm] at hexp
  exact hexp

/-- Series tail comparison for `x ≥ 8`:
`(2 / 3) * (x / 8)^(1/4) * I_0(x) ≤ (x / 2)^(1/4) * I_{-1/4}(x)`. -/
theorem rpow_quarter_mul_besselI_neg_quarter_ge {x : ℝ} (hx : 8 ≤ x) :
    (2 / 3 : ℝ) * (x / 8) ^ (1 / 4 : ℝ) * Real.besselI 0 x ≤
      (x / 2) ^ (1 / 4 : ℝ) * Real.besselI (-1 / 4) x := by
  have hx_pos : 0 < x := by linarith
  have hx2_pos : 0 < x / 2 := half_pos hx_pos
  have hx8_pos : 0 < x / 8 := by positivity
  let m : ℕ := Nat.floor (x / 4)
  have hm_ge_x8 : x / 8 ≤ (m : ℝ) := by have := Nat.lt_floor_add_one (x / 4); linarith
  have hm_le_x4 : (m : ℝ) ≤ x / 4 := Nat.floor_le (by positivity)
  let a : ℕ → ℝ := fun j ↦ (x / 2) ^ (2 * j) / ((j ! : ℝ) ^ 2)
  have ha_hasSum : HasSum a (Real.besselI 0 x) := by
    simpa only [a, Nat.cast_zero, add_zero, sq] using Real.hasSum_besselI_natCast 0 x
  have ha_step (j : ℕ) (hj : j < m) : a j ≤ (1 / 4 : ℝ) * a (j + 1) := by
    have hj1 : ((j : ℝ) + 1) ≤ x / 4 := by
      have : ((j + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hj
      push_cast at this; linarith
    have hsq : ((j : ℝ) + 1) ^ 2 ≤ (x / 2) ^ 2 / 4 := by nlinarith
    dsimp only [a]
    calc _ = (1 / 4 : ℝ) * (((x / 2) ^ (2 * j) / (j ! : ℝ) ^ 2) * 4) := by ring
      _ ≤ (1 / 4 : ℝ) * (((x / 2) ^ (2 * j) / (j ! : ℝ) ^ 2) *
            ((x / 2) ^ 2 / ((j : ℝ) + 1) ^ 2)) := by
          gcongr; rw [le_div_iff₀ (by positivity)]; linarith
      _ = _ := by
          rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, mul_pow,
            show 2 * (j + 1) = 2 * j + 2 by omega, pow_add]
          field_simp [(by positivity : (j ! : ℝ) ≠ 0), (by positivity : (j : ℝ) + 1 ≠ 0)]
  have ha_geom_aux : ∀ d j : ℕ, j + d ≤ m → a j ≤ (1 / 4 : ℝ) ^ d * a (j + d) := by
    intro d; induction d with
    | zero => intro j _; simp
    | succ d ih =>
      intro j hjd
      calc a j ≤ (1 / 4 : ℝ) * a (j + 1) := ha_step j (by omega)
        _ ≤ (1 / 4 : ℝ) * ((1 / 4 : ℝ) ^ d * a (j + 1 + d)) :=
            mul_le_mul_of_nonneg_left (ih (j + 1) (by omega)) (by positivity)
        _ = (1 / 4 : ℝ) ^ (d + 1) * a (j + (d + 1)) := by
            rw [pow_succ', show j + 1 + d = j + (d + 1) by omega]; ring
  have ha_geom (j : ℕ) (hj : j ≤ m) : a j ≤ (1 / 4 : ℝ) ^ (m - j) * a m := by
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hj; rw [hd, Nat.add_sub_cancel_left]
    simpa [← hd] using ha_geom_aux d j (by omega)
  have hhead_le : ∑ j ∈ Finset.range m, a j ≤ (1 / 3 : ℝ) * Real.besselI 0 x := by
    have hgeom_sum : ∑ j ∈ Finset.range m, (1 / 4 : ℝ) ^ (m - j) ≤ 1 / 3 := by
      have hrev : ∑ j ∈ Finset.range m, (1 / 4 : ℝ) ^ (m - j) =
          ∑ k ∈ Finset.range m, (1 / 4 : ℝ) ^ (k + 1) :=
        Finset.sum_bij (fun j _ ↦ m - 1 - j)
          (fun j hj ↦ Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega))
          (fun j₁ hj₁ j₂ hj₂ h ↦ by
            have := Finset.mem_range.mp hj₁; have := Finset.mem_range.mp hj₂; omega)
          (fun k hk ↦ ⟨m - 1 - k, Finset.mem_range.mpr (by have := Finset.mem_range.mp hk; omega),
            by have := Finset.mem_range.mp hk; omega⟩)
          (fun j hj ↦ by have := Finset.mem_range.mp hj; congr 1; omega)
      rw [hrev]; simp_rw [pow_succ]; rw [← Finset.sum_mul, geom_sum_eq (by norm_num) m]
      have hgeo : ((1 / 4 : ℝ) ^ m - 1) / (1 / 4 - 1) * (1 / 4) =
          (1 - (1 / 4 : ℝ) ^ m) / 3 := by ring
      have : (0 : ℝ) ≤ (1 / 4 : ℝ) ^ m := by positivity
      linarith
    have ham_le := le_hasSum ha_hasSum m fun j _ ↦ by dsimp [a]; positivity
    calc _ ≤ ∑ j ∈ Finset.range m, (1 / 4 : ℝ) ^ (m - j) * a m :=
          Finset.sum_le_sum fun j hj ↦ ha_geom j (Finset.mem_range.mp hj).le
      _ = (∑ j ∈ Finset.range m, (1 / 4 : ℝ) ^ (m - j)) * a m := by rw [Finset.sum_mul]
      _ ≤ (1 / 3 : ℝ) * Real.besselI 0 x := by
          have : 0 ≤ a m := by dsimp [a]; positivity
          nlinarith
  have htail_ge : (2 / 3 : ℝ) * Real.besselI 0 x ≤ ∑' k : ℕ, a (k + m) := by
    have hsplit := ha_hasSum.summable.sum_add_tsum_nat_add m
    rw [ha_hasSum.tsum_eq] at hsplit; linarith
  let b : ℕ → ℝ := fun j ↦ (x / 2) ^ (2 * j) / ((j ! : ℝ) * Real.Gamma ((j : ℝ) + 3 / 4))
  have hb_hasSum : HasSum b ((x / 2) ^ (1 / 4 : ℝ) * Real.besselI (-1 / 4) x) := by
    refine ((Real.hasSum_besselI (-1 / 4) x).mul_left ((x / 2) ^ (1 / 4 : ℝ))).congr_fun fun j ↦ ?_
    have hpow : (x / 2) ^ (1 / 4 : ℝ) * (x / 2) ^ (2 * (j : ℝ) + (-1 / 4 : ℝ)) =
        (x / 2) ^ (2 * j) := by
      rw [← Real.rpow_add hx2_pos, show (1 / 4 : ℝ) + (2 * (j : ℝ) + (-1 / 4 : ℝ)) =
        ((2 * j : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
    dsimp only [b]; rw [show (j : ℝ) + (-1 / 4 : ℝ) + 1 = (j : ℝ) + 3 / 4 by ring, ← hpow]; ring
  have hterm_ge (k : ℕ) : (x / 8) ^ (1 / 4 : ℝ) * a (k + m) ≤ b (k + m) := by
    have hm2 : 2 ≤ m := Nat.le_floor (by norm_num; linarith); have hkm : 1 ≤ k + m := by omega
    have hpow_le : ((k + m : ℕ) : ℝ) ^ (-(1 / 4 : ℝ)) ≤ (x / 8) ^ (-(1 / 4 : ℝ)) := by
      rw [Real.rpow_neg (Nat.cast_pos.mpr hkm).le, Real.rpow_neg hx8_pos.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hx8_pos _) (Real.rpow_le_rpow hx8_pos.le
        (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) k]) (by norm_num))
    have hden_le : ((k + m)! : ℝ) * Real.Gamma (((k + m : ℕ) : ℝ) + 3 / 4) ≤
        (x / 8) ^ (-(1 / 4 : ℝ)) * ((k + m)! : ℝ) ^ 2 := by
      have hg := (Gamma_add_three_fourths_le hkm).trans
        (mul_le_mul_of_nonneg_right hpow_le (by positivity))
      calc _ ≤ ((k + m)! : ℝ) * ((x / 8) ^ (-(1 / 4 : ℝ)) * ((k + m)! : ℝ)) :=
            mul_le_mul_of_nonneg_left hg (by positivity)
        _ = _ := by ring
    have hgam_pos : 0 < Real.Gamma (((k + m : ℕ) : ℝ) + 3 / 4) :=
      Real.Gamma_pos_of_pos (by positivity)
    have hinv_ge : (x / 8) ^ (1 / 4 : ℝ) / ((k + m)! : ℝ) ^ 2 ≤
        (((k + m)! : ℝ) * Real.Gamma (((k + m : ℕ) : ℝ) + 3 / 4))⁻¹ := by
      have h1 := inv_anti₀ (by positivity : 0 < ((k + m)! : ℝ) *
        Real.Gamma (((k + m : ℕ) : ℝ) + 3 / 4)) hden_le
      rw [mul_inv, ← Real.rpow_neg hx8_pos.le, neg_neg] at h1; simpa [div_eq_mul_inv] using h1
    dsimp only [a, b]
    calc _ = (x / 2) ^ (2 * (k + m)) * ((x / 8) ^ (1 / 4 : ℝ) / ((k + m)! : ℝ) ^ 2) := by ring
      _ ≤ (x / 2) ^ (2 * (k + m)) *
            (((k + m)! : ℝ) * Real.Gamma (((k + m : ℕ) : ℝ) + 3 / 4))⁻¹ := by gcongr
      _ = _ := by rw [← div_eq_mul_inv]
  have hsum_tail_ge : (x / 8) ^ (1 / 4 : ℝ) * (∑' k : ℕ, a (k + m)) ≤ ∑' k : ℕ, b (k + m) := by
    rw [← tsum_mul_left]
    exact (((summable_nat_add_iff m).mpr ha_hasSum.summable).mul_left _).tsum_le_tsum
      hterm_ge ((summable_nat_add_iff m).mpr hb_hasSum.summable)
  have htsum_b_ge : ∑' k : ℕ, b (k + m) ≤ (x / 2) ^ (1 / 4 : ℝ) * Real.besselI (-1 / 4) x := by
    have hsplit := hb_hasSum.summable.sum_add_tsum_nat_add m; rw [hb_hasSum.tsum_eq] at hsplit
    have hpref : 0 ≤ ∑ j ∈ Finset.range m, b j := Finset.sum_nonneg fun j _ ↦ by
      have := Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) j] : (0 : ℝ) < j + 3 / 4)
      dsimp [b]; positivity
    linarith
  calc _ = (x / 8) ^ (1 / 4 : ℝ) * ((2 / 3 : ℝ) * Real.besselI 0 x) := by ring
    _ ≤ (x / 8) ^ (1 / 4 : ℝ) * ∑' k : ℕ, a (k + m) := by gcongr
    _ ≤ ∑' k : ℕ, b (k + m) := hsum_tail_ge
    _ ≤ _ := htsum_b_ge

/-- Pointwise `I_0` lower bound on `Real.besselIWindow c t` for `16 ≤ c` and `|t| ≤ 1/2`. -/
theorem besselIWindow_ge_mul_besselI_zero {c t : ℝ} (hc : 16 ≤ c) (ht : |t| ≤ 1 / 2) :
    Real.sqrt 2 / 3 * Real.besselI 0 (c * Real.sqrt (1 - t ^ 2)) ≤ Real.besselIWindow c t := by
  have hc_pos : 0 < c := by linarith
  have ht_lt : |t| < 1 := lt_of_le_of_lt ht (by norm_num)
  have h1t_ge : 3 / 4 ≤ 1 - t ^ 2 := by nlinarith [abs_le.mp ht]
  have h1t_le : 1 - t ^ 2 ≤ 1 := by nlinarith [sq_nonneg t]
  have h1t_pos : 0 < 1 - t ^ 2 := by linarith
  have hsqrt_ge : 1 / 2 ≤ Real.sqrt (1 - t ^ 2) := Real.le_sqrt_of_sq_le (by norm_num; linarith)
  set x := c * Real.sqrt (1 - t ^ 2)
  have hx_ge : 8 ≤ x := by nlinarith
  have hx_pos : 0 < x := by linarith
  have hx_eq : (x / 2) ^ (-(1 / 4 : ℝ)) * (x / 8) ^ (1 / 4 : ℝ) = (Real.sqrt 2)⁻¹ := by
    rw [show (x / 8 : ℝ) = (x / 2) * (4 : ℝ)⁻¹ by ring,
      Real.mul_rpow (half_pos hx_pos).le (by positivity),
      ← mul_assoc, ← Real.rpow_add (half_pos hx_pos), neg_add_cancel, Real.rpow_zero, one_mul,
      Real.inv_rpow (by positivity), show (4 : ℝ) ^ (1 / 4 : ℝ) = Real.sqrt 2 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← Real.rpow_natCast 2 2, ← Real.rpow_mul zero_le_two,
          Real.sqrt_eq_rpow]; congr 1; push_cast; norm_num]
  have h1t_ge_one : 1 ≤ (1 - t ^ 2) ^ (-(1 / 8 : ℝ)) := by
    rw [Real.rpow_neg h1t_pos.le]
    exact (one_le_inv₀ (Real.rpow_pos_of_pos h1t_pos _)).mpr
      (Real.rpow_le_one h1t_pos.le h1t_le (by norm_num))
  have hconst : Real.sqrt 2 / 3 = (2 / 3 : ℝ) * (Real.sqrt 2)⁻¹ := by
    have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
    field_simp [(Real.sqrt_pos.mpr zero_lt_two).ne']; linarith
  have hge_fac : Real.sqrt 2 / 3 ≤
      (1 - t ^ 2) ^ (-(1 / 8 : ℝ)) * (x / 2) ^ (-(1 / 4 : ℝ)) *
        ((2 / 3 : ℝ) * (x / 8) ^ (1 / 4 : ℝ)) := by
    rw [show (1 - t ^ 2) ^ (-(1 / 8 : ℝ)) * (x / 2) ^ (-(1 / 4 : ℝ)) *
          ((2 / 3 : ℝ) * (x / 8) ^ (1 / 4 : ℝ)) =
        (1 - t ^ 2) ^ (-(1 / 8 : ℝ)) * ((2 / 3 : ℝ) * ((x / 2) ^ (-(1 / 4 : ℝ)) *
          (x / 8) ^ (1 / 4 : ℝ))) by ring, hx_eq, ← hconst]
    exact le_mul_of_one_le_left (by positivity) h1t_ge_one
  have hwin : Real.besselIWindow c t = (1 - t ^ 2) ^ (-(1 / 8 : ℝ)) * (x / 2) ^ (-(1 / 4 : ℝ)) *
      ((x / 2) ^ (1 / 4 : ℝ) * Real.besselI (-1 / 4) x) := by
    rw [besselIWindow_eq_rpow_mul_besselI hc_pos ht_lt, mul_assoc, ← mul_assoc ((x / 2) ^ _),
      ← Real.rpow_add (half_pos hx_pos), neg_add_cancel, Real.rpow_zero, one_mul]
  rw [hwin]
  calc _ ≤ ((1 - t ^ 2) ^ (-(1 / 8 : ℝ)) * (x / 2) ^ (-(1 / 4 : ℝ)) *
          ((2 / 3 : ℝ) * (x / 8) ^ (1 / 4 : ℝ))) * Real.besselI 0 x :=
        mul_le_mul_of_nonneg_right hge_fac (Real.besselI_zero_left_pos x).le
    _ = (1 - t ^ 2) ^ (-(1 / 8 : ℝ)) * (x / 2) ^ (-(1 / 4 : ℝ)) *
          ((2 / 3 : ℝ) * (x / 8) ^ (1 / 4 : ℝ) * Real.besselI 0 x) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (rpow_quarter_mul_besselI_neg_quarter_ge hx_ge)
        (mul_nonneg (Real.rpow_nonneg h1t_pos.le _) (Real.rpow_nonneg (half_pos hx_pos).le _))

/-- Circle-integral lower bound for `I_0(x)` when `1 ≤ x`:
`exp (-1/2) / π * x^(-1/2) * exp x ≤ Real.besselI 0 x`. -/
theorem besselI_zero_ge_exp_div_sqrt {x : ℝ} (hx : 1 ≤ x) :
    Real.exp (-(1 / 2 : ℝ)) / Real.pi * x ^ (-(1 / 2 : ℝ)) * Real.exp x ≤ Real.besselI 0 x := by
  have hx_pos : 0 < x := zero_lt_one.trans_le hx
  set δ := 1 / Real.sqrt x; have hδ_pos : 0 < δ := by positivity
  have hδ_le_one : δ ≤ 1 := div_le_one_of_le₀ (by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hx)
    (Real.sqrt_nonneg x)
  have hδ_le_pi : δ ≤ Real.pi := hδ_le_one.trans (by linarith [Real.two_le_pi])
  have hcirc := Real.integral_exp_mul_cos_mul_cos x 0
  simp only [Nat.cast_zero, zero_mul, Real.cos_zero, mul_one] at hcirc
  have hcont : Continuous (fun θ : ℝ ↦ Real.exp (x * Real.cos θ)) := by fun_prop
  have hsub_le : ∫ θ in (-δ)..δ, Real.exp (x * Real.cos θ) ≤
      ∫ θ in (-Real.pi)..Real.pi, Real.exp (x * Real.cos θ) := by
    have hint : IntervalIntegrable (fun θ : ℝ ↦ Real.exp (x * Real.cos θ)) volume
        (-Real.pi) Real.pi := hcont.intervalIntegrable (-Real.pi) Real.pi
    have h1 : IntervalIntegrable (fun θ : ℝ ↦ Real.exp (x * Real.cos θ)) volume (-Real.pi) (-δ) :=
      hint.mono_set (uIcc_subset_uIcc left_mem_uIcc
        (mem_uIcc.mpr (Or.inl ⟨by linarith, by linarith⟩)))
    have h2 : IntervalIntegrable (fun θ : ℝ ↦ Real.exp (x * Real.cos θ)) volume (-δ) δ :=
      hcont.intervalIntegrable (-δ) δ
    have h3 : IntervalIntegrable (fun θ : ℝ ↦ Real.exp (x * Real.cos θ)) volume δ Real.pi :=
      hint.mono_set (uIcc_subset_uIcc
        (mem_uIcc.mpr (Or.inl ⟨by linarith, by linarith⟩)) right_mem_uIcc)
    have h1_nn : 0 ≤ ∫ θ in (-Real.pi)..(-δ), Real.exp (x * Real.cos θ) :=
      intervalIntegral.integral_nonneg (by linarith) fun θ _ ↦ (Real.exp_pos _).le
    have h3_nn : 0 ≤ ∫ θ in δ..Real.pi, Real.exp (x * Real.cos θ) :=
      intervalIntegral.integral_nonneg hδ_le_pi fun θ _ ↦ (Real.exp_pos _).le
    have htot1 := intervalIntegral.integral_add_adjacent_intervals h1 h2
    have htot2 := intervalIntegral.integral_add_adjacent_intervals (h1.trans h2) h3
    linarith
  have hpt_ge : ∫ θ in (-δ)..δ, Real.exp (x - 1 / 2) ≤
      ∫ θ in (-δ)..δ, Real.exp (x * Real.cos θ) := by
    refine intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
      (hcont.intervalIntegrable (-δ) δ) fun θ hθ ↦ ?_
    have hθ_sq : θ ^ 2 ≤ 1 / x := by
      have hsq : θ ^ 2 ≤ δ ^ 2 := by nlinarith [abs_le.mp (abs_le.mpr hθ)]
      rwa [show δ ^ 2 = 1 / x by dsimp [δ]; rw [div_pow, one_pow, Real.sq_sqrt hx_pos.le]] at hsq
    have hθ2 : θ ^ 2 / 2 ≤ 1 / (2 * x) := by rw [show 1 / (2 * x) = (1 / x) / 2 by ring]; linarith
    have hcos : 1 - 1 / (2 * x) ≤ Real.cos θ := by
      linarith [Real.one_sub_sq_div_two_le_cos (x := θ)]
    have h1 : x * (1 - 1 / (2 * x)) = x - 1 / 2 := by field_simp [hx_pos.ne']
    exact Real.exp_le_exp.mpr (by linarith [mul_le_mul_of_nonneg_left hcos hx_pos.le])
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_neg_eq_add, ← two_mul] at hpt_ge
  have hsqrt_pow : x ^ (-(1 / 2 : ℝ)) = (Real.sqrt x)⁻¹ := by
    rw [Real.rpow_neg hx_pos.le, Real.sqrt_eq_rpow]
  calc _ = (2 * δ * Real.exp (x - 1 / 2)) / (2 * Real.pi) := by
        dsimp [δ]; rw [hsqrt_pow, show Real.exp (x - 1 / 2) = Real.exp (-(1 / 2 : ℝ)) * Real.exp x
          by rw [← Real.exp_add]; congr 1; ring]
        field_simp [Real.pi_ne_zero, (Real.sqrt_pos.mpr hx_pos).ne']
    _ ≤ (∫ θ in (-Real.pi)..Real.pi, Real.exp (x * Real.cos θ)) / (2 * Real.pi) :=
        div_le_div_of_nonneg_right (hpt_ge.trans hsub_le) (by positivity)
    _ = Real.besselI 0 x := by rw [hcirc]; field_simp [Real.pi_ne_zero]

/-- **Spatial $L^2$ energy lower bound for `Real.besselIWindow`**: there exists a universal
constant `C > 0` such that for all `16 ≤ c`,
`C * c ^ (-(3 / 2 : ℝ)) * Real.exp (2 * c) ≤ ∫ t : ℝ, (Real.besselIWindow c t) ^ 2`. -/
theorem exists_integral_besselIWindow_sq_ge :
    ∃ C > 0, ∀ {c : ℝ}, 16 ≤ c →
      C * c ^ (-(3 / 2 : ℝ)) * Real.exp (2 * c) ≤ ∫ t : ℝ, (Real.besselIWindow c t) ^ 2 := by
  let c0 : ℝ := Real.sqrt 2 / 3 * (Real.exp (-(3 / 2 : ℝ)) / Real.pi)
  refine ⟨2 * c0 ^ 2, by positivity, fun {c} hc ↦ ?_⟩
  have hc_pos : 0 < c := by linarith
  have hsqrt_c_ge : 4 ≤ Real.sqrt c := by
    rw [show (4 : ℝ) = Real.sqrt (4 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by norm_num; linarith)
  set a := 1 / Real.sqrt c; have ha_pos : 0 < a := by positivity
  have ha_le : a ≤ 1 / 2 := by
    dsimp [a]; rw [div_le_div_iff₀ (Real.sqrt_pos.mpr hc_pos) zero_lt_two]; linarith
  have hsq_int : Integrable (fun t : ℝ ↦ (Real.besselIWindow c t) ^ 2) volume := by
    simpa [Real.norm_eq_abs, sq_abs] using
      (memLp_two_iff_integrable_sq_norm (memLp_two_besselIWindow c).aestronglyMeasurable).mp
        (memLp_two_besselIWindow c)
  have hsq_ge : ∀ t ∈ Icc (-a) a, c0 ^ 2 * c⁻¹ * Real.exp (2 * c) ≤ (Real.besselIWindow c t) ^ 2 :=
    fun t ht ↦ by
    have habs : |t| ≤ a := abs_le.mpr ht; have hhalf : |t| ≤ 1 / 2 := habs.trans ha_le
    have h1t_ge : 3 / 4 ≤ 1 - t ^ 2 := by nlinarith [abs_le.mp hhalf]
    have h1t_le : 1 - t ^ 2 ≤ 1 := by nlinarith [sq_nonneg t]
    have hsqrt_ge : 1 / 2 ≤ Real.sqrt (1 - t ^ 2) := Real.le_sqrt_of_sq_le (by norm_num; linarith)
    set x := c * Real.sqrt (1 - t ^ 2); have hx_ge1 : 1 ≤ x := by nlinarith
    have hx_le_c : x ≤ c :=
      mul_le_of_le_one_right hc_pos.le ((Real.sqrt_le_sqrt h1t_le).trans_eq Real.sqrt_one)
    have hx_pow_ge : c ^ (-(1 / 2 : ℝ)) ≤ x ^ (-(1 / 2 : ℝ)) := by
      rw [Real.rpow_neg hc_pos.le, Real.rpow_neg (by linarith)]
      exact inv_anti₀ (Real.rpow_pos_of_pos (by linarith) _)
        (Real.rpow_le_rpow (by linarith) hx_le_c (by norm_num))
    have hsqrt_1t : 1 - t ^ 2 ≤ Real.sqrt (1 - t ^ 2) :=
      (Real.sqrt_sq (by linarith)).symm.trans_le (Real.sqrt_le_sqrt (by nlinarith))
    have hct2 : c * t ^ 2 ≤ 1 := by
      have ha2 : a ^ 2 = 1 / c := by dsimp [a]; rw [div_pow, one_pow, Real.sq_sqrt hc_pos.le]
      have ht2 : t ^ 2 ≤ 1 / c := ha2 ▸ (by nlinarith [abs_le.mp habs])
      nlinarith [mul_le_mul_of_nonneg_left ht2 hc_pos.le,
        show c * (1 / c) = 1 by field_simp [hc_pos.ne']]
    have hexp_ge : Real.exp (-1) * Real.exp c ≤ Real.exp x := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left hsqrt_1t hc_pos.le])
    have hconst_prod :
        Real.sqrt 2 / 3 * (Real.exp (-(1 / 2 : ℝ)) / Real.pi) * Real.exp (-1) = c0 := by
      dsimp [c0]; rw [show Real.exp (-(3 / 2 : ℝ)) = Real.exp (-(1 / 2 : ℝ)) * Real.exp (-1) by
        rw [← Real.exp_add]; congr 1; norm_num]; ring
    have hpt : c0 * c ^ (-(1 / 2 : ℝ)) * Real.exp c ≤ Real.besselIWindow c t := by
      calc _ = Real.sqrt 2 / 3 * (Real.exp (-(1 / 2 : ℝ)) / Real.pi * c ^ (-(1 / 2 : ℝ)) *
              (Real.exp (-1) * Real.exp c)) := by rw [← hconst_prod]; ring
        _ ≤ Real.sqrt 2 / 3 *
              (Real.exp (-(1 / 2 : ℝ)) / Real.pi * x ^ (-(1 / 2 : ℝ)) * Real.exp x) := by gcongr
        _ ≤ Real.sqrt 2 / 3 * Real.besselI 0 x := by
            gcongr; exact besselI_zero_ge_exp_div_sqrt hx_ge1
        _ ≤ Real.besselIWindow c t := besselIWindow_ge_mul_besselI_zero hc hhalf
    have hc_sq : (c ^ (-(1 / 2 : ℝ))) ^ 2 = c⁻¹ := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hc_pos.le,
        show -(1 / 2 : ℝ) * (2 : ℕ) = -1 by push_cast; norm_num, Real.rpow_neg_one]
    have hexp_sq : (Real.exp c) ^ 2 = Real.exp (2 * c) := by
      rw [← Real.exp_nat_mul]; push_cast; ring
    have hpow : (c0 * c ^ (-(1 / 2 : ℝ)) * Real.exp c) ^ 2 = c0 ^ 2 * c⁻¹ * Real.exp (2 * c) := by
      rw [mul_pow, mul_pow, hc_sq, hexp_sq]
    exact hpow ▸ pow_le_pow_left₀ (by positivity) hpt 2
  have hconst_eval : ∫ _ in Icc (-a) a, c0 ^ 2 * c⁻¹ * Real.exp (2 * c) =
      (2 * c0 ^ 2) * c ^ (-(3 / 2 : ℝ)) * Real.exp (2 * c) := by
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (by linarith)]
    have hpow : a * c⁻¹ = c ^ (-(3 / 2 : ℝ)) := by
      dsimp [a]; rw [one_div, Real.sqrt_eq_rpow, ← Real.rpow_neg hc_pos.le, ← Real.rpow_neg_one c,
        ← Real.rpow_add hc_pos]; congr 1; norm_num
    linear_combination (c0 ^ 2 * Real.exp (2 * c) * 2) * hpow
  have h1 := setIntegral_mono_on (integrableOn_const (hs := measure_Icc_lt_top.ne))
    hsq_int.integrableOn measurableSet_Icc hsq_ge
  have h2 := setIntegral_le_integral (s := Icc (-a) a) hsq_int (.of_forall fun _ ↦ sq_nonneg _)
  linarith

end Real


end
