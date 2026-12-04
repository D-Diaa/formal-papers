module

public import PaperLib.Analysis.SpecialFunctions.MittagLeffler

import PaperLib.Analysis.SpecialFunctions.MittagLefflerBounds
import PaperLib.Analysis.SpecialFunctions.MittagLefflerDecay
import PaperLib.Analysis.SpecialFunctions.MittagLefflerSectorial
import PaperLib.Probability.Distributions.MittagLeffler
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Optimal Rational Bounds and Quadratic Sectorial Decay for Mittag-Leffler Functions

Establishes optimal two-sided linear-rational bounds for the real Mittag-Leffler functions
$E_{\alpha, \beta}(-z)$ ($\alpha < \beta$) and $E_\alpha(-z)$ on $[0, \infty)$ whose short-
and long-time constants match the exact origin Taylor slopes and inverse-power asymptotic
prefactors, together with the Pollard branch-cut integral representation, weighted Gamma-Laplace
moment identity, and optimal inverse-square upper bound for $\Gamma(\alpha) E_{\alpha, \alpha}(-z)$,
as well as uniform $O((1 + \|z\|)^{-2})$ sectorial decay of $E_{\alpha, \alpha}(z)$ for
$0 < \alpha < 2$. All results are proved under standard Lean axioms.

## Main declarations

* `Real.div_one_add_le_mittagLeffler_neg`, `Real.mittagLeffler_neg_le_div_one_add`: optimal
  two-sided linear-rational bounds for $\Gamma(\beta) E_{\alpha, \beta}(-z)$ when
  $0 < \alpha \le 1$, $\alpha < \beta$, and $z \ge 0$.
* `Real.div_one_add_le_mittagLefflerOne_neg`, `Real.mittagLefflerOne_neg_le_div_one_add`:
  one-parameter specializations for $E_\alpha(-z)$ on $[0, \infty)$.
* `Real.mittagLeffler_self_neg_eq_branchCutIntegral`: Pollard branch-cut integral representation
  of $\Gamma(\alpha) E_{\alpha, \alpha}(-z)$ for $0 < \alpha < 1$ and $z > 0$.
* `Real.integral_rpow_exp_neg_mittagLeffler_self`: weighted Gamma-Laplace moment identity
  $\Gamma(1 + \alpha)^{-1} \int_0^\infty t^\alpha \mathrm{e}^{-t}
  \Gamma(\alpha) E_{\alpha, \alpha}(-z t^\alpha)\,\mathrm{d}t = (1 + z)^{-2}$.
* `Real.mittagLeffler_self_neg_le_inv_sq`: optimal inverse-square rational upper bound for
  $\Gamma(\alpha) E_{\alpha, \alpha}(-z)$ on $[0, \infty)$ for $0 < \alpha \le 1$.
* `Complex.exists_norm_mittagLeffler_self_le_div_one_add_sq`,
  `Real.exists_abs_mittagLeffler_self_neg_le_div_one_add_sq_of_lt_two`: uniform
  $O((1 + \|z\|)^{-2})$ sectorial decay of $E_{\alpha, \alpha}(z)$ and real negative-axis
  corollary for $0 < \alpha < 2$.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Real Topology

namespace Real

/-! ### Section 1: Chebyshev Beta-Convolution Inequalities (`β > α` and `β = 1`) -/

private lemma integrableOn_betaWeight_mul_cont {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1)) :
    IntegrableOn (fun s : ℝ ↦ (1 - s) ^ (b - 1) * s ^ (a - 1) * f s) (Ioo 0 1) := by
  have hbase : IntegrableOn (fun s : ℝ ↦ s ^ (a - 1) * (1 - s) ^ (b - 1)) (Ioo 0 1) :=
    TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff.mpr ⟨ha, hb⟩
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  have hmeas : AEStronglyMeasurable
      (fun s : ℝ ↦ (1 - s) ^ (b - 1) * s ^ (a - 1) * f s) (volume.restrict (Ioo 0 1)) :=
    (((ContinuousOn.rpow_const (continuousOn_const.sub continuousOn_id)
        fun _ hs ↦ Or.inl (sub_ne_zero.mpr (mem_Ioo.mp hs).2.ne')).mul
      (ContinuousOn.rpow_const continuousOn_id fun _ hs ↦ Or.inl (mem_Ioo.mp hs).1.ne')).mul
      (hf.mono Ioo_subset_Icc_self)).aestronglyMeasurable measurableSet_Ioo
  refine (hbase.const_mul (max M 0)).mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  rw [norm_mul, norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hs.2.le) _),
    Real.norm_of_nonneg (Real.rpow_nonneg hs.1.le _)]
  calc (1 - s) ^ (b - 1) * s ^ (a - 1) * ‖f s‖
      ≤ (1 - s) ^ (b - 1) * s ^ (a - 1) * max M 0 :=
        mul_le_mul_of_nonneg_left ((hM s (Ioo_subset_Icc_self hs)).trans (le_max_left M 0))
          (mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hs.2.le) _) (Real.rpow_nonneg hs.1.le _))
    _ = max M 0 * (s ^ (a - 1) * (1 - s) ^ (b - 1)) := by ring

private lemma chebyshev_antitoneOn_Ioo {w f g : ℝ → ℝ}
    (hw : ∀ s ∈ Ioo (0 : ℝ) 1, 0 ≤ w s)
    (hf : AntitoneOn f (Ioo 0 1)) (hg : AntitoneOn g (Ioo 0 1))
    (hw_int : IntegrableOn w (Ioo 0 1))
    (hwf : IntegrableOn (fun s ↦ w s * f s) (Ioo 0 1))
    (hwg : IntegrableOn (fun s ↦ w s * g s) (Ioo 0 1))
    (hwfg : IntegrableOn (fun s ↦ w s * (f s * g s)) (Ioo 0 1)) :
    (∫ s in Ioo (0 : ℝ) 1, w s * f s) * (∫ s in Ioo (0 : ℝ) 1, w s * g s) ≤
      (∫ s in Ioo (0 : ℝ) 1, w s) * (∫ s in Ioo (0 : ℝ) 1, w s * (f s * g s)) := by
  let μ : Measure ℝ := volume.restrict (Ioo 0 1)
  have hinner_nn : ∀ s ∈ Ioo (0 : ℝ) 1,
      0 ≤ ∫ t, w s * w t * ((f s - f t) * (g s - g t)) ∂μ := fun s hs ↦ by
    refine integral_nonneg_of_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have hfg : 0 ≤ (f s - f t) * (g s - g t) := by
      rcases le_total s t with hle | hle
      · exact mul_nonneg (sub_nonneg.mpr (hf hs ht hle)) (sub_nonneg.mpr (hg hs ht hle))
      · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hf ht hs hle))
          (sub_nonpos.mpr (hg ht hs hle))
    exact mul_nonneg (mul_nonneg (hw s hs) (hw t ht)) hfg
  have hinner_eq : ∀ s : ℝ, ∫ t, w s * w t * ((f s - f t) * (g s - g t)) ∂μ =
      (w s * (f s * g s)) * (∫ t, w t ∂μ) + w s * (∫ t, w t * (f t * g t) ∂μ) -
        (w s * f s) * (∫ t, w t * g t ∂μ) - (w s * g s) * (∫ t, w t * f t ∂μ) := fun s ↦ by
    have h1 : Integrable (fun t ↦ (w s * (f s * g s)) * w t) μ := hw_int.const_mul _
    have h2 : Integrable (fun t ↦ w s * (w t * (f t * g t))) μ := hwfg.const_mul _
    have h3 : Integrable (fun t ↦ (w s * f s) * (w t * g t)) μ := hwg.const_mul _
    have h4 : Integrable (fun t ↦ (w s * g s) * (w t * f t)) μ := hwf.const_mul _
    have h1234 := integral_sub ((h1.add h2).sub h3) h4
    have h123 := integral_sub (h1.add h2) h3
    have h12 := integral_add h1 h2
    simp only [Pi.add_apply, Pi.sub_apply] at h12 h123 h1234
    have hexp : (fun t ↦ w s * w t * ((f s - f t) * (g s - g t))) =
        fun t ↦ (w s * (f s * g s)) * w t + w s * (w t * (f t * g t)) -
          (w s * f s) * (w t * g t) - (w s * g s) * (w t * f t) := funext fun _ ↦ by ring
    rw [hexp, h1234, h123, h12, integral_const_mul, integral_const_mul, integral_const_mul,
      integral_const_mul]
  have houter_nn : 0 ≤ ∫ s, (∫ t, w s * w t * ((f s - f t) * (g s - g t)) ∂μ) ∂μ := by
    refine integral_nonneg_of_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    exact hinner_nn s hs
  simp_rw [hinner_eq] at houter_nn
  have ho1 : Integrable (fun s ↦ (w s * (f s * g s)) * (∫ t, w t ∂μ)) μ := hwfg.mul_const _
  have ho2 : Integrable (fun s ↦ w s * (∫ t, w t * (f t * g t) ∂μ)) μ := hw_int.mul_const _
  have ho3 : Integrable (fun s ↦ (w s * f s) * (∫ t, w t * g t ∂μ)) μ := hwf.mul_const _
  have ho4 : Integrable (fun s ↦ (w s * g s) * (∫ t, w t * f t ∂μ)) μ := hwg.mul_const _
  have ho1234 := integral_sub ((ho1.add ho2).sub ho3) ho4
  have ho123 := integral_sub (ho1.add ho2) ho3
  have ho12 := integral_add ho1 ho2
  simp only [Pi.add_apply, Pi.sub_apply] at ho12 ho123 ho1234
  rw [ho1234, ho123, ho12, integral_mul_const, integral_mul_const, integral_mul_const,
    integral_mul_const] at houter_nn
  linarith

/-- Optimal rational lower bound for $\Gamma(\beta) E_{\alpha, \beta}(-z)$ when
$0 < \alpha \le 1$, $\alpha < \beta$, and $z \ge 0$:
$$\frac{1}{1 + \frac{\Gamma(\beta - \alpha)}{\Gamma(\beta)} z}
  \le \Gamma(\beta) E_{\alpha, \beta}(-z).$$ -/
theorem div_one_add_le_mittagLeffler_neg {α β z : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hαβ : α < β) (hz : 0 ≤ z) :
    (1 + Real.Gamma (β - α) / Real.Gamma β * z)⁻¹ ≤
      Real.Gamma β * Real.mittagLeffler α β (-z) := by
  have hβ0 : 0 < β := lt_trans hα0 hαβ
  have hGβ : 0 < Real.Gamma β := Real.Gamma_pos_of_pos hβ0
  have hGβα : 0 < Real.Gamma (β - α) := Real.Gamma_pos_of_pos (sub_pos.mpr hαβ)
  rcases hz.eq_or_lt with rfl | hz0
  · simp [hGβ.ne']
  · have hI1_eq : ∫ s in Ioo (0 : ℝ) 1,
        (1 - s) ^ (β - α - 1) * s ^ (α - 1) * mittagLeffler α α (-z * s ^ α) =
        Real.Gamma (β - α) * mittagLeffler α β (-z) := by
      have hb := mittagLeffler_eq_integral_beta hα0 hαβ (-z)
      rw [intervalIntegral.integral_of_le zero_le_one, ← setIntegral_congr_set Ioo_ae_eq_Ioc] at hb
      linarith [congrArg (Real.Gamma (β - α) * ·) hb,
        mul_inv_cancel_left₀ hGβα.ne'
          (∫ s in Ioo (0 : ℝ) 1, (1 - s) ^ (β - α - 1) * s ^ (α - 1) *
            mittagLeffler α α (-z * s ^ α))]
    have hI2_eq : ∫ s in Ioo (0 : ℝ) 1,
        (1 - s) ^ (β - 1) * s ^ (α - 1) * mittagLeffler α α (-z * s ^ α) =
        Real.Gamma β * mittagLeffler α (α + β) (-z) := by
      have hb := mittagLeffler_eq_integral_beta hα0 (by linarith : α < α + β) (-z)
      rw [add_sub_cancel_left, intervalIntegral.integral_of_le zero_le_one,
        ← setIntegral_congr_set Ioo_ae_eq_Ioc] at hb
      linarith [congrArg (Real.Gamma β * ·) hb,
        mul_inv_cancel_left₀ hGβ.ne'
          (∫ s in Ioo (0 : ℝ) 1, (1 - s) ^ (β - 1) * s ^ (α - 1) *
            mittagLeffler α α (-z * s ^ α))]
    have hcontE : ContinuousOn (fun s : ℝ ↦ mittagLeffler α α (-z * s ^ α)) (Icc 0 1) :=
      (contDiff_mittagLeffler hα0 α).continuous.comp_continuousOn
        (continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id fun _ _ ↦ Or.inr hα0.le))
    have hle_I : (∫ s in Ioo (0 : ℝ) 1,
          (1 - s) ^ (β - 1) * s ^ (α - 1) * mittagLeffler α α (-z * s ^ α)) ≤
        ∫ s in Ioo (0 : ℝ) 1,
          (1 - s) ^ (β - α - 1) * s ^ (α - 1) * mittagLeffler α α (-z * s ^ α) := by
      refine setIntegral_mono_on (integrableOn_betaWeight_mul_cont hα0 hβ0 hcontE)
        (integrableOn_betaWeight_mul_cont hα0 (sub_pos.mpr hαβ) hcontE)
        measurableSet_Ioo fun s hs ↦ ?_
      have hpow : (1 - s) ^ (β - 1) ≤ (1 - s) ^ (β - α - 1) :=
        Real.rpow_le_rpow_of_exponent_ge (sub_pos.mpr hs.2) (by linarith [hs.1]) (by linarith)
      have hEnn : 0 ≤ s ^ (α - 1) * mittagLeffler α α (-z * s ^ α) :=
        mul_nonneg (Real.rpow_nonneg hs.1.le _)
          (by rw [neg_mul]; exact (mittagLeffler_neg_pos hα0 hα1 le_rfl
            (mul_nonneg hz0.le (Real.rpow_nonneg hs.1.le _))).le)
      nlinarith
    rw [hI1_eq, hI2_eq] at hle_I
    have hrel : 1 - Real.Gamma β * mittagLeffler α β (-z) =
        z * (Real.Gamma β * mittagLeffler α (α + β) (-z)) := by
      have hm := congrArg (Real.Gamma β * ·) (mul_mittagLeffler_add_left hα0 β (-z))
      have h1 : Real.Gamma β * (Real.Gamma β)⁻¹ = 1 := mul_inv_cancel₀ hGβ.ne'
      linear_combination hm - h1
    rw [inv_le_iff_one_le_mul₀ (by positivity)]
    have hstep : 1 - Real.Gamma β * mittagLeffler α β (-z) ≤
        z * (Real.Gamma (β - α) * mittagLeffler α β (-z)) := by
      rw [hrel]; exact mul_le_mul_of_nonneg_left hle_I hz0.le
    have hrew : Real.Gamma (β - α) / Real.Gamma β * z *
        (Real.Gamma β * mittagLeffler α β (-z)) =
        z * (Real.Gamma (β - α) * mittagLeffler α β (-z)) := by field_simp [hGβ.ne']
    linarith

/-- Optimal rational upper bound for $\Gamma(\beta) E_{\alpha, \beta}(-z)$ when
$0 < \alpha \le 1$, $\alpha < \beta$, and $z \ge 0$:
$$\Gamma(\beta) E_{\alpha, \beta}(-z)
  \le \frac{1}{1 + \frac{\Gamma(\beta)}{\Gamma(\beta + \alpha)} z}.$$ -/
theorem mittagLeffler_neg_le_div_one_add {α β z : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hαβ : α < β) (hz : 0 ≤ z) :
    Real.Gamma β * Real.mittagLeffler α β (-z) ≤
      (1 + Real.Gamma β / Real.Gamma (β + α) * z)⁻¹ := by
  have hβ0 : 0 < β := lt_trans hα0 hαβ
  have hGα : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα0
  have hGβ : 0 < Real.Gamma β := Real.Gamma_pos_of_pos hβ0
  have hGβα : 0 < Real.Gamma (β - α) := Real.Gamma_pos_of_pos (sub_pos.mpr hαβ)
  have hGβa : 0 < Real.Gamma (β + α) := Real.Gamma_pos_of_pos (by positivity)
  rcases hz.eq_or_lt with rfl | hz0
  · simp [hGβ.ne']
  · let w : ℝ → ℝ := fun s ↦ (1 - s) ^ (β - α - 1) * s ^ (α - 1)
    let f : ℝ → ℝ := fun s ↦ (1 - s) ^ α
    let g : ℝ → ℝ := fun s ↦ mittagLeffler α α (-z * s ^ α)
    have hcont_g : ContinuousOn g (Icc 0 1) :=
      (contDiff_mittagLeffler hα0 α).continuous.comp_continuousOn
        (continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id fun _ _ ↦ Or.inr hα0.le))
    have hcont_f : ContinuousOn f (Icc 0 1) :=
      ContinuousOn.rpow_const (continuousOn_const.sub continuousOn_id) fun _ _ ↦ Or.inr hα0.le
    have hw_int : IntegrableOn w (Ioo 0 1) :=
      (integrableOn_betaWeight_mul_cont hα0 (sub_pos.mpr hαβ)
        (continuousOn_const (c := (1 : ℝ)))).congr_fun
        (fun s _ ↦ by dsimp only [w]; ring) measurableSet_Ioo
    have hcheb := chebyshev_antitoneOn_Ioo
      (fun s hs ↦ mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hs.2.le) _)
        (Real.rpow_nonneg hs.1.le _))
      (fun x _ y hy hxy ↦ Real.rpow_le_rpow (sub_nonneg.mpr hy.2.le) (by linarith) hα0.le)
      (fun x hx y hy hxy ↦ by
        dsimp only [g]; rw [neg_mul, neg_mul]
        exact antitoneOn_mittagLeffler_neg hα0 hα1 le_rfl
          (mul_nonneg hz0.le (Real.rpow_nonneg hx.1.le _))
          (mul_nonneg hz0.le (Real.rpow_nonneg hy.1.le _))
          (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hx.1.le hxy hα0.le) hz0.le))
      hw_int
      (integrableOn_betaWeight_mul_cont hα0 (sub_pos.mpr hαβ) hcont_f)
      (integrableOn_betaWeight_mul_cont hα0 (sub_pos.mpr hαβ) hcont_g)
      (integrableOn_betaWeight_mul_cont hα0 (sub_pos.mpr hαβ) (hcont_f.mul hcont_g))
    have hint_w : ∫ s in Ioo (0 : ℝ) 1, w s =
        Real.Gamma α * Real.Gamma (β - α) / Real.Gamma β := by
      have heq : ∫ s in Ioo (0 : ℝ) 1, w s =
          ∫ s in (0 : ℝ)..1, s ^ (α - 1) * (1 - s) ^ ((β - α) - 1) := by
        rw [intervalIntegral.integral_of_le zero_le_one, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
        exact setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ by dsimp only [w]; ring
      rw [heq, TauCeti.integral_rpow_mul_one_sub_rpow hα0 (sub_pos.mpr hαβ),
        ProbabilityTheory.beta, show α + (β - α) = β by ring]
    have hint_wf : ∫ s in Ioo (0 : ℝ) 1, w s * f s =
        Real.Gamma α * Real.Gamma β / Real.Gamma (β + α) := by
      have heq : ∫ s in Ioo (0 : ℝ) 1, w s * f s =
          ∫ s in (0 : ℝ)..1, s ^ (α - 1) * (1 - s) ^ (β - 1) := by
        rw [intervalIntegral.integral_of_le zero_le_one, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
        refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
        dsimp only [w, f]
        have hp : (1 - s) ^ (β - α - 1) * (1 - s) ^ α = (1 - s) ^ (β - 1) := by
          rw [← Real.rpow_add (sub_pos.mpr hs.2)]; congr 1; ring
        linear_combination s ^ (α - 1) * hp
      rw [heq, TauCeti.integral_rpow_mul_one_sub_rpow hα0 hβ0, ProbabilityTheory.beta,
        add_comm α β]
    have hint_wg : ∫ s in Ioo (0 : ℝ) 1, w s * g s =
        Real.Gamma (β - α) * mittagLeffler α β (-z) := by
      have hb := mittagLeffler_eq_integral_beta hα0 hαβ (-z)
      rw [intervalIntegral.integral_of_le zero_le_one, ← setIntegral_congr_set Ioo_ae_eq_Ioc] at hb
      linarith [congrArg (Real.Gamma (β - α) * ·) hb,
        mul_inv_cancel_left₀ hGβα.ne' (∫ s in Ioo (0 : ℝ) 1, w s * g s)]
    have hint_wfg : ∫ s in Ioo (0 : ℝ) 1, w s * (f s * g s) =
        Real.Gamma β * mittagLeffler α (α + β) (-z) := by
      have hb := mittagLeffler_eq_integral_beta hα0 (by linarith : α < α + β) (-z)
      rw [add_sub_cancel_left, intervalIntegral.integral_of_le zero_le_one,
        ← setIntegral_congr_set Ioo_ae_eq_Ioc] at hb
      have heq : (∫ s in Ioo (0 : ℝ) 1, w s * (f s * g s)) =
          ∫ s in Ioo (0 : ℝ) 1, (1 - s) ^ (β - 1) * s ^ (α - 1) * g s := by
        refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
        dsimp only [w, f]
        have hp : (1 - s) ^ (β - α - 1) * (1 - s) ^ α = (1 - s) ^ (β - 1) := by
          rw [← Real.rpow_add (sub_pos.mpr hs.2)]; congr 1; ring
        linear_combination s ^ (α - 1) * g s * hp
      rw [heq]
      linarith [congrArg (Real.Gamma β * ·) hb,
        mul_inv_cancel_left₀ hGβ.ne'
          (∫ s in Ioo (0 : ℝ) 1, (1 - s) ^ (β - 1) * s ^ (α - 1) * g s)]
    rw [hint_w, hint_wf, hint_wg, hint_wfg] at hcheb
    have hrel : 1 - Real.Gamma β * mittagLeffler α β (-z) =
        z * (Real.Gamma β * mittagLeffler α (α + β) (-z)) := by
      have hm := congrArg (Real.Gamma β * ·) (mul_mittagLeffler_add_left hα0 β (-z))
      have h1 : Real.Gamma β * (Real.Gamma β)⁻¹ = 1 := mul_inv_cancel₀ hGβ.ne'
      linear_combination hm - h1
    have hden_pos : 0 < 1 + Real.Gamma β / Real.Gamma (β + α) * z := by positivity
    have hmul_cheb := mul_le_mul_of_nonneg_left hcheb (by positivity :
      0 ≤ z * Real.Gamma β / (Real.Gamma α * Real.Gamma (β - α)))
    have hL : z * Real.Gamma β / (Real.Gamma α * Real.Gamma (β - α)) *
        (Real.Gamma α * Real.Gamma β / Real.Gamma (β + α) *
          (Real.Gamma (β - α) * mittagLeffler α β (-z))) =
        Real.Gamma β / Real.Gamma (β + α) * z *
          (Real.Gamma β * mittagLeffler α β (-z)) := by
      field_simp [hGα.ne', hGβα.ne', hGβa.ne']
    have hR : z * Real.Gamma β / (Real.Gamma α * Real.Gamma (β - α)) *
        (Real.Gamma α * Real.Gamma (β - α) / Real.Gamma β *
          (Real.Gamma β * mittagLeffler α (α + β) (-z))) =
        z * (Real.Gamma β * mittagLeffler α (α + β) (-z)) := by
      field_simp [hGα.ne', hGβα.ne', hGβ.ne']
    rw [hL, hR, ← hrel] at hmul_cheb
    have hprod : Real.Gamma β * mittagLeffler α β (-z) *
        (1 + Real.Gamma β / Real.Gamma (β + α) * z) ≤ 1 := by linarith
    have hdiv := (le_div_iff₀ hden_pos).mpr hprod
    rwa [one_div] at hdiv

/-- Optimal rational lower bound for the one-parameter Mittag-Leffler function $E_\alpha(-z)$
when $0 < \alpha < 1$ and $z \ge 0$:
$$\frac{1}{1 + \Gamma(1 - \alpha) z} \le E_\alpha(-z).$$ -/
theorem div_one_add_le_mittagLefflerOne_neg {α z : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hz : 0 ≤ z) :
    (1 + Real.Gamma (1 - α) * z)⁻¹ ≤ Real.mittagLefflerOne α (-z) := by
  simpa [mittagLefflerOne_def, Real.Gamma_one] using
    div_one_add_le_mittagLeffler_neg hα0 hα1.le hα1 hz

/-- Optimal rational upper bound for the one-parameter Mittag-Leffler function $E_\alpha(-z)$
when $0 < \alpha \le 1$ and $z \ge 0$:
$$E_\alpha(-z) \le \frac{1}{1 + \Gamma(1 + \alpha)^{-1} z}.$$ -/
theorem mittagLefflerOne_neg_le_div_one_add {α z : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hz : 0 ≤ z) :
    Real.mittagLefflerOne α (-z) ≤ (1 + (Real.Gamma (1 + α))⁻¹ * z)⁻¹ := by
  rcases hα1.eq_or_lt with rfl | hlt
  · rw [mittagLefflerOne_one, show (1 : ℝ) + 1 = 2 by norm_num, Real.Gamma_two, inv_one, one_mul,
      Real.exp_neg]
    exact inv_anti₀ (by linarith) (by linarith [Real.add_one_le_exp z])
  · simpa [mittagLefflerOne_def, Real.Gamma_one, one_div] using
      mittagLeffler_neg_le_div_one_add hα0 hα1 hlt hz

/-! ### Section 2: Pollard Branch-Cut Integral Representation for `Γ(α) E_{α,α}(-z)` -/

private lemma one_add_cos_pi_mul_pos' {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    0 < 1 + Real.cos (π * α) := by
  have hlt : Real.cos π < Real.cos (π * α) :=
    Real.strictAntiOn_cos ⟨by positivity, by nlinarith [Real.pi_pos]⟩
      ⟨Real.pi_pos.le, le_rfl⟩ (by nlinarith [Real.pi_pos])
  rw [Real.cos_pi] at hlt; linarith

private lemma branchCutDenom_ge_rpow' {α u b : ℝ} (hu : 0 < u) :
    (1 + Real.cos (π * α)) / 2 * (u ^ α + b) ^ 2 ≤
      u ^ (2 * α) + 2 * u ^ α * b * Real.cos (π * α) + b ^ 2 := by
  have h2 : u ^ (2 * α) = (u ^ α) ^ 2 := by
    rw [← Real.rpow_natCast (u ^ α), ← Real.rpow_mul hu.le]; congr 1; ring
  have hsq : 0 ≤ (1 - Real.cos (π * α)) / 2 * (u ^ α - b) ^ 2 :=
    mul_nonneg (div_nonneg (sub_nonneg.mpr (Real.cos_le_one _)) zero_le_two) (sq_nonneg _)
  have hid : (u ^ α) ^ 2 + 2 * u ^ α * b * Real.cos (π * α) + b ^ 2 =
      (1 + Real.cos (π * α)) / 2 * (u ^ α + b) ^ 2 +
        (1 - Real.cos (π * α)) / 2 * (u ^ α - b) ^ 2 := by ring
  rw [h2]; linarith

private lemma branchCutDenom_pos' {α u b : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hu : 0 < u)
    (hb : 0 < b) :
    0 < u ^ (2 * α) + 2 * u ^ α * b * Real.cos (π * α) + b ^ 2 := by
  have hc := one_add_cos_pi_mul_pos' hα0 hα1
  have hlow := branchCutDenom_ge_rpow' (α := α) (b := b) hu
  have hpos : 0 < (1 + Real.cos (π * α)) / 2 * (u ^ α + b) ^ 2 := by
    have := Real.rpow_pos_of_pos hu α; positivity
  linarith

private lemma aesm_branchCut_rpow {α p : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {z : ℝ} (hz : 0 < z)
    {g : ℝ → ℝ} (hg : ContinuousOn g (Ioi 0)) :
    AEStronglyMeasurable (fun u : ℝ ↦ u ^ p * Real.exp (-u) *
      (g u / (u ^ (2 * α) + 2 * u ^ α * z * Real.cos (π * α) + z ^ 2)))
      (volume.restrict (Ioi 0)) :=
  (((ContinuousOn.rpow_const continuousOn_id fun _ hu ↦ Or.inl (mem_Ioi.mp hu).ne').mul
      (Real.continuous_exp.comp continuous_neg).continuousOn).mul
    (hg.div
      ((((ContinuousOn.rpow_const continuousOn_id fun _ hu ↦ Or.inl (mem_Ioi.mp hu).ne').add
        (((continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id
          fun _ hu ↦ Or.inl (mem_Ioi.mp hu).ne')).mul continuousOn_const).mul
          continuousOn_const)).add continuousOn_const))
      fun _ hu ↦ (branchCutDenom_pos' hα0 hα1 (mem_Ioi.mp hu) hz).ne')).aestronglyMeasurable
    measurableSet_Ioi

private lemma integrableOn_selfBranchCut {α z : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hz : 0 < z) :
    IntegrableOn (fun u : ℝ ↦ u ^ α * Real.exp (-u) /
      (u ^ (2 * α) + 2 * u ^ α * z * Real.cos (π * α) + z ^ 2)) (Ioi 0) := by
  have hc := one_add_cos_pi_mul_pos' hα0 hα1
  have hmeas : AEStronglyMeasurable (fun u : ℝ ↦ u ^ α * Real.exp (-u) /
      (u ^ (2 * α) + 2 * u ^ α * z * Real.cos (π * α) + z ^ 2)) (volume.restrict (Ioi 0)) :=
    (aesm_branchCut_rpow (p := α) (g := fun _ ↦ (1 : ℝ)) hα0 hα1 hz continuousOn_const).congr
      (ae_restrict_of_forall_mem measurableSet_Ioi fun _ _ ↦ by dsimp only; ring)
  refine ((Real.GammaIntegral_convergent (s := α + 1) (by positivity)).const_mul
    (2 / ((1 + Real.cos (π * α)) * z ^ 2))).mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  have hu0 : 0 < u := mem_Ioi.mp hu
  have hden_ge : (1 + Real.cos (π * α)) / 2 * z ^ 2 ≤
      u ^ (2 * α) + 2 * u ^ α * z * Real.cos (π * α) + z ^ 2 := by
    have hd := branchCutDenom_ge_rpow' (α := α) (b := z) hu0
    have : z ^ 2 ≤ (u ^ α + z) ^ 2 := by have := Real.rpow_nonneg hu0.le α; nlinarith
    nlinarith
  have hnum_nn : 0 ≤ u ^ α * Real.exp (-u) :=
    mul_nonneg (Real.rpow_nonneg hu0.le _) (Real.exp_pos _).le
  rw [Real.norm_of_nonneg (div_nonneg hnum_nn (branchCutDenom_pos' hα0 hα1 hu0 hz).le)]
  calc u ^ α * Real.exp (-u) / (u ^ (2 * α) + 2 * u ^ α * z * Real.cos (π * α) + z ^ 2)
      ≤ u ^ α * Real.exp (-u) / ((1 + Real.cos (π * α)) / 2 * z ^ 2) :=
        div_le_div_of_nonneg_left hnum_nn (by positivity) hden_ge
    _ = 2 / ((1 + Real.cos (π * α)) * z ^ 2) * (Real.exp (-u) * u ^ (α + 1 - 1)) := by
        rw [add_sub_cancel_right]; field_simp [hc.ne', hz.ne']

private lemma integrableOn_branchCutDeriv {α z : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hz : 0 < z) :
    IntegrableOn (fun u : ℝ ↦ u ^ (α - 1) * Real.exp (-u) *
      ((u ^ (2 * α) - z ^ 2) /
        (u ^ (2 * α) + 2 * u ^ α * z * Real.cos (π * α) + z ^ 2) ^ 2)) (Ioi 0) := by
  have hc := one_add_cos_pi_mul_pos' hα0 hα1
  have hmeas : AEStronglyMeasurable (fun u : ℝ ↦ u ^ (α - 1) * Real.exp (-u) *
      ((u ^ (2 * α) - z ^ 2) /
        (u ^ (2 * α) + 2 * u ^ α * z * Real.cos (π * α) + z ^ 2) ^ 2))
      (volume.restrict (Ioi 0)) :=
    (((ContinuousOn.rpow_const continuousOn_id fun _ hu ↦ Or.inl (mem_Ioi.mp hu).ne').mul
        (Real.continuous_exp.comp continuous_neg).continuousOn).mul
      (((ContinuousOn.rpow_const continuousOn_id fun _ hu ↦ Or.inl (mem_Ioi.mp hu).ne').sub
          continuousOn_const).div
        (((((ContinuousOn.rpow_const continuousOn_id fun _ hu ↦ Or.inl (mem_Ioi.mp hu).ne').add
          (((continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id
            fun _ hu ↦ Or.inl (mem_Ioi.mp hu).ne')).mul continuousOn_const).mul
            continuousOn_const)).add continuousOn_const)).pow 2)
        fun _ hu ↦ pow_ne_zero 2
          (branchCutDenom_pos' hα0 hα1 (mem_Ioi.mp hu) hz).ne')).aestronglyMeasurable
      measurableSet_Ioi
  refine ((Real.GammaIntegral_convergent hα0).const_mul
    (4 / ((1 + Real.cos (π * α)) ^ 2 * z ^ 2))).mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  have hu0 : 0 < u := mem_Ioi.mp hu
  have h2 : u ^ (2 * α) = (u ^ α) ^ 2 := by
    rw [← Real.rpow_natCast (u ^ α), ← Real.rpow_mul hu0.le]; congr 1; ring
  have hd := branchCutDenom_ge_rpow' (α := α) (b := z) hu0
  have huα_nn : 0 ≤ u ^ α := Real.rpow_nonneg hu0.le _
  have hnum_le : |u ^ (2 * α) - z ^ 2| ≤ (u ^ α + z) ^ 2 := by
    rw [h2]; cases abs_cases ((u ^ α) ^ 2 - z ^ 2) <;> nlinarith
  have hden_pos := branchCutDenom_pos' hα0 hα1 hu0 hz
  have hden_sq_ge : ((1 + Real.cos (π * α)) / 2) ^ 2 * ((u ^ α + z) ^ 2 * z ^ 2) ≤
      (u ^ (2 * α) + 2 * u ^ α * z * Real.cos (π * α) + z ^ 2) ^ 2 := by
    have hsq1 : z ^ 2 ≤ (u ^ α + z) ^ 2 := by nlinarith
    have h1 : ((1 + Real.cos (π * α)) / 2 * (u ^ α + z) ^ 2) ^ 2 ≤
        (u ^ (2 * α) + 2 * u ^ α * z * Real.cos (π * α) + z ^ 2) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hd 2
    have h2' : ((1 + Real.cos (π * α)) / 2) ^ 2 * ((u ^ α + z) ^ 2 * z ^ 2) ≤
        ((1 + Real.cos (π * α)) / 2 * (u ^ α + z) ^ 2) ^ 2 := by
      have : ((1 + Real.cos (π * α)) / 2 * (u ^ α + z) ^ 2) ^ 2 =
          ((1 + Real.cos (π * α)) / 2) ^ 2 * ((u ^ α + z) ^ 2 * (u ^ α + z) ^ 2) := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsq1 (by positivity))
        (by positivity)
    exact h2'.trans h1
  rw [norm_mul, norm_mul, norm_div, Real.norm_of_nonneg (Real.rpow_nonneg hu0.le _),
    Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_eq_abs,
    Real.norm_of_nonneg (sq_nonneg _)]
  calc u ^ (α - 1) * Real.exp (-u) *
          (|u ^ (2 * α) - z ^ 2| /
            (u ^ (2 * α) + 2 * u ^ α * z * Real.cos (π * α) + z ^ 2) ^ 2)
      ≤ u ^ (α - 1) * Real.exp (-u) *
          ((u ^ α + z) ^ 2 /
            (((1 + Real.cos (π * α)) / 2) ^ 2 * ((u ^ α + z) ^ 2 * z ^ 2))) :=
        mul_le_mul_of_nonneg_left (div_le_div₀ (by positivity) hnum_le (by positivity) hden_sq_ge)
          (mul_nonneg (Real.rpow_nonneg hu0.le _) (Real.exp_pos _).le)
    _ = 4 / ((1 + Real.cos (π * α)) ^ 2 * z ^ 2) * (Real.exp (-u) * u ^ (α - 1)) := by
        have hsum_ne : (u ^ α + z) ^ 2 ≠ 0 := by positivity
        have h2sq : (2 : ℝ) ^ 2 = 4 := by norm_num
        field_simp [hc.ne', hz.ne', hsum_ne]; linarith

/-- **Pollard branch-cut integral representation of $\Gamma(\alpha) E_{\alpha, \alpha}(-z)$**:
for $0 < \alpha < 1$ and $z > 0$,
$$\Gamma(\alpha) E_{\alpha, \alpha}(-z)
  = \frac{1}{\Gamma(1 - \alpha)} \int_0^\infty
    \frac{u^\alpha \mathrm{e}^{-u}}{u^{2\alpha} + 2 u^\alpha z \cos(\pi\alpha) + z^2}\,
    \mathrm{d}u.$$ -/
theorem mittagLeffler_self_neg_eq_branchCutIntegral {α z : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hz : 0 < z) :
    Real.Gamma α * Real.mittagLeffler α α (-z) =
      (Real.Gamma (1 - α))⁻¹ *
        ∫ u in Set.Ioi (0 : ℝ),
          u ^ α * Real.exp (-u) /
            (u ^ (2 * α) + 2 * u ^ α * z * Real.cos (Real.pi * α) + z ^ 2) := by
  have hc := one_add_cos_pi_mul_pos' hα0 hα1
  have hderiv_lhs : HasDerivAt (fun w : ℝ ↦ mittagLefflerOne α (-w))
      (-α⁻¹ * mittagLeffler α α (-z)) z := by
    have h := (hasDerivAt_mittagLefflerOne_mul_rpow hα0 (-1) (t := z ^ α⁻¹)
      (Real.rpow_pos_of_pos hz _)).comp z (Real.hasDerivAt_rpow_const (p := α⁻¹) (Or.inl hz.ne'))
    have hfun : (fun w : ℝ ↦ mittagLefflerOne α (-w)) =ᶠ[𝓝 z]
        (fun t : ℝ ↦ mittagLefflerOne α (-1 * t ^ α)) ∘ (fun x : ℝ ↦ x ^ α⁻¹) := by
      filter_upwards [Ioi_mem_nhds hz] with w hw
      change mittagLefflerOne α (-w) = mittagLefflerOne α (-1 * (w ^ α⁻¹) ^ α)
      rw [← Real.rpow_mul (mem_Ioi.mp hw).le, inv_mul_cancel₀ hα0.ne', Real.rpow_one, neg_one_mul]
    refine (h.congr_of_eventuallyEq hfun).congr_deriv ?_
    have hz1 : (z ^ α⁻¹) ^ α = z := by
      rw [← Real.rpow_mul hz.le, inv_mul_cancel₀ hα0.ne', Real.rpow_one]
    have hz2 : (z ^ α⁻¹) ^ (α - 1) * (α⁻¹ * z ^ (α⁻¹ - 1)) = α⁻¹ := by
      rw [← Real.rpow_mul hz.le]
      calc z ^ (α⁻¹ * (α - 1)) * (α⁻¹ * z ^ (α⁻¹ - 1))
          = α⁻¹ * (z ^ (α⁻¹ * (α - 1)) * z ^ (α⁻¹ - 1)) := by ring
        _ = α⁻¹ * z ^ (α⁻¹ * (α - 1) + (α⁻¹ - 1)) := by rw [← Real.rpow_add hz]
        _ = α⁻¹ := by
            have hexp : α⁻¹ * (α - 1) + (α⁻¹ - 1) = 0 := by field_simp [hα0.ne']; ring
            rw [hexp, Real.rpow_zero, mul_one]
    rw [hz1, neg_one_mul, neg_one_mul]
    calc -(z ^ α⁻¹) ^ (α - 1) * mittagLeffler α α (-z) * (α⁻¹ * z ^ (α⁻¹ - 1))
        = -((z ^ α⁻¹) ^ (α - 1) * (α⁻¹ * z ^ (α⁻¹ - 1))) * mittagLeffler α α (-z) := by ring
      _ = -α⁻¹ * mittagLeffler α α (-z) := by rw [hz2]
  let K : ℝ → ℝ → ℝ := fun w u ↦
    w * u ^ (α - 1) * Real.exp (-u) /
      (u ^ (2 * α) + 2 * u ^ α * w * Real.cos (π * α) + w ^ 2)
  let K' : ℝ → ℝ := fun u ↦
    u ^ (α - 1) * Real.exp (-u) *
      ((u ^ (2 * α) - z ^ 2) /
        (u ^ (2 * α) + 2 * u ^ α * z * Real.cos (π * α) + z ^ 2) ^ 2)
  have hderiv_int : HasDerivAt (fun w : ℝ ↦ ∫ u in Ioi (0 : ℝ), K w u)
      (∫ u in Ioi (0 : ℝ), K' u) z := by
    let δ : ℝ := z / 2
    have hδ : 0 < δ := half_pos hz
    let bound : ℝ → ℝ := fun u ↦
      4 / ((1 + Real.cos (π * α)) ^ 2 * δ ^ 2) * (Real.exp (-u) * u ^ (α - 1))
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := K) (F' := fun w u ↦ u ^ (α - 1) * Real.exp (-u) *
        ((u ^ (2 * α) - w ^ 2) /
          (u ^ (2 * α) + 2 * u ^ α * w * Real.cos (π * α) + w ^ 2) ^ 2))
      (bound := bound) (Metric.ball_mem_nhds z hδ)
      (by
        filter_upwards [Metric.ball_mem_nhds z hδ] with w hw
        have hw_pos : 0 < w := by
          rw [Metric.mem_ball, Real.dist_eq] at hw
          have h1 := (abs_lt.mp hw).1; dsimp only [δ] at h1; linarith
        exact (aesm_branchCut_rpow (p := α - 1) (g := fun _ ↦ w) hα0 hα1 hw_pos
          continuousOn_const).congr
          (ae_restrict_of_forall_mem measurableSet_Ioi fun _ _ ↦ by dsimp only [K]; ring))
      ?_
      (integrableOn_branchCutDeriv hα0 hα1 hz).1
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu w hw
        have hu0 : 0 < u := mem_Ioi.mp hu
        have hw_ge : δ ≤ w := by
          rw [Metric.mem_ball, Real.dist_eq] at hw
          have h1 := (abs_lt.mp hw).1; dsimp only [δ] at h1 ⊢; linarith
        have hw_pos : 0 < w := lt_of_lt_of_le hδ hw_ge
        have h2 : u ^ (2 * α) = (u ^ α) ^ 2 := by
          rw [← Real.rpow_natCast (u ^ α), ← Real.rpow_mul hu0.le]; congr 1; ring
        have hd := branchCutDenom_ge_rpow' (α := α) (b := w) hu0
        have huα_nn : 0 ≤ u ^ α := Real.rpow_nonneg hu0.le _
        have hnum_le : |u ^ (2 * α) - w ^ 2| ≤ (u ^ α + w) ^ 2 := by
          rw [h2]; cases abs_cases ((u ^ α) ^ 2 - w ^ 2) <;> nlinarith
        have hden_pos := branchCutDenom_pos' hα0 hα1 hu0 hw_pos
        have hden_sq_ge : ((1 + Real.cos (π * α)) / 2) ^ 2 * ((u ^ α + w) ^ 2 * δ ^ 2) ≤
            (u ^ (2 * α) + 2 * u ^ α * w * Real.cos (π * α) + w ^ 2) ^ 2 := by
          have hsq1 : δ ^ 2 ≤ (u ^ α + w) ^ 2 := by nlinarith
          have h1 : ((1 + Real.cos (π * α)) / 2 * (u ^ α + w) ^ 2) ^ 2 ≤
              (u ^ (2 * α) + 2 * u ^ α * w * Real.cos (π * α) + w ^ 2) ^ 2 :=
            pow_le_pow_left₀ (by positivity) hd 2
          have h2' : ((1 + Real.cos (π * α)) / 2) ^ 2 * ((u ^ α + w) ^ 2 * δ ^ 2) ≤
              ((1 + Real.cos (π * α)) / 2 * (u ^ α + w) ^ 2) ^ 2 := by
            have : ((1 + Real.cos (π * α)) / 2 * (u ^ α + w) ^ 2) ^ 2 =
                ((1 + Real.cos (π * α)) / 2) ^ 2 * ((u ^ α + w) ^ 2 * (u ^ α + w) ^ 2) := by ring
            rw [this]
            exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsq1 (by positivity))
              (by positivity)
          exact h2'.trans h1
        rw [norm_mul, norm_mul, norm_div, Real.norm_of_nonneg (Real.rpow_nonneg hu0.le _),
          Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_eq_abs,
          Real.norm_of_nonneg (sq_nonneg _)]
        calc u ^ (α - 1) * Real.exp (-u) *
                (|u ^ (2 * α) - w ^ 2| /
                  (u ^ (2 * α) + 2 * u ^ α * w * Real.cos (π * α) + w ^ 2) ^ 2)
            ≤ u ^ (α - 1) * Real.exp (-u) *
                ((u ^ α + w) ^ 2 /
                  (((1 + Real.cos (π * α)) / 2) ^ 2 * ((u ^ α + w) ^ 2 * δ ^ 2))) :=
              mul_le_mul_of_nonneg_left
                (div_le_div₀ (by positivity) hnum_le (by positivity) hden_sq_ge)
                (mul_nonneg (Real.rpow_nonneg hu0.le _) (Real.exp_pos _).le)
          _ = bound u := by
              dsimp only [bound]
              have hsum_ne : (u ^ α + w) ^ 2 ≠ 0 := by positivity
              have h2sq : (2 : ℝ) ^ 2 = 4 := by norm_num
              field_simp [hc.ne', hδ.ne', hsum_ne]; linarith)
      ((Real.GammaIntegral_convergent hα0).const_mul _)
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu w hw
        have hu0 : 0 < u := mem_Ioi.mp hu
        have hw_pos : 0 < w := by
          rw [Metric.mem_ball, Real.dist_eq] at hw
          have h1 := (abs_lt.mp hw).1; dsimp only [δ] at h1; linarith
        have hden_ne := (branchCutDenom_pos' hα0 hα1 hu0 hw_pos).ne'
        have hd_num : HasDerivAt (fun x : ℝ ↦ x * u ^ (α - 1) * Real.exp (-u))
            (u ^ (α - 1) * Real.exp (-u)) w := by
          simpa using ((hasDerivAt_id w).mul_const (u ^ (α - 1))).mul_const (Real.exp (-u))
        have hd_den : HasDerivAt
            (fun x : ℝ ↦ u ^ (2 * α) + 2 * u ^ α * x * Real.cos (π * α) + x ^ 2)
            (2 * u ^ α * Real.cos (π * α) + 2 * w) w := by
          have h1 : HasDerivAt (fun x : ℝ ↦ 2 * u ^ α * x * Real.cos (π * α))
              (2 * u ^ α * Real.cos (π * α)) w := by
            simpa [mul_assoc, mul_comm, mul_left_comm] using
              ((hasDerivAt_id w).const_mul (2 * u ^ α)).mul_const (Real.cos (π * α))
          have h2 : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * w) w := by
            simpa using hasDerivAt_pow 2 w
          refine ((h1.const_add (u ^ (2 * α))).add h2).congr_deriv ?_
          ring
        refine (hd_num.div hd_den hden_ne).congr_deriv ?_
        field_simp [hden_ne]; ring)).2
    · have hmeas : AEStronglyMeasurable (K z) (volume.restrict (Ioi 0)) :=
        (aesm_branchCut_rpow (p := α - 1) (g := fun _ ↦ z) hα0 hα1 hz continuousOn_const).congr
          (ae_restrict_of_forall_mem measurableSet_Ioi fun _ _ ↦ by dsimp only [K]; ring)
      refine ((Real.GammaIntegral_convergent hα0).const_mul
        (2 / ((1 + Real.cos (π * α)) * z))).mono' hmeas ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have hu0 : 0 < u := mem_Ioi.mp hu
      have hden_ge : (1 + Real.cos (π * α)) / 2 * z ^ 2 ≤
          u ^ (2 * α) + 2 * u ^ α * z * Real.cos (π * α) + z ^ 2 := by
        have hd := branchCutDenom_ge_rpow' (α := α) (b := z) hu0
        have : z ^ 2 ≤ (u ^ α + z) ^ 2 := by have := Real.rpow_nonneg hu0.le α; nlinarith
        nlinarith
      have hnum_nn : 0 ≤ z * u ^ (α - 1) * Real.exp (-u) :=
        mul_nonneg (mul_nonneg hz.le (Real.rpow_nonneg hu0.le _)) (Real.exp_pos _).le
      dsimp only [K]
      rw [Real.norm_of_nonneg (div_nonneg hnum_nn (branchCutDenom_pos' hα0 hα1 hu0 hz).le)]
      calc z * u ^ (α - 1) * Real.exp (-u) /
              (u ^ (2 * α) + 2 * u ^ α * z * Real.cos (π * α) + z ^ 2)
          ≤ z * u ^ (α - 1) * Real.exp (-u) / ((1 + Real.cos (π * α)) / 2 * z ^ 2) :=
            div_le_div_of_nonneg_left hnum_nn (by positivity) hden_ge
        _ = 2 / ((1 + Real.cos (π * α)) * z) * (Real.exp (-u) * u ^ (α - 1)) := by
            field_simp [hc.ne', hz.ne']
  have hfun_eq : (fun w : ℝ ↦ mittagLefflerOne α (-w)) =ᶠ[𝓝 z]
      fun w : ℝ ↦ (Real.sin (π * α) / π) * ∫ u in Ioi (0 : ℝ), K w u := by
    filter_upwards [Ioi_mem_nhds hz] with w hw
    exact mittagLefflerOne_neg_eq_branchCutIntegral hα0 hα1 (mem_Ioi.mp hw)
  have hd_eq : -α⁻¹ * mittagLeffler α α (-z) =
      (Real.sin (π * α) / π) * ∫ u in Ioi (0 : ℝ), K' u :=
    hderiv_lhs.unique ((hderiv_int.const_mul (Real.sin (π * α) / π)).congr_of_eventuallyEq
      hfun_eq)
  let Φ : ℝ → ℝ := fun u ↦
    u ^ α * Real.exp (-u) / (u ^ (2 * α) + 2 * u ^ α * z * Real.cos (π * α) + z ^ 2)
  let Φ' : ℝ → ℝ := fun u ↦ -α * K' u - Φ u
  have hΦ_cont : ContinuousWithinAt Φ (Ici 0) 0 := by
    have hc1 : ContinuousWithinAt (fun u : ℝ ↦ u ^ α) (Ici 0) 0 :=
      (ContinuousOn.rpow_const continuousOn_id fun _ _ ↦ Or.inr hα0.le).continuousWithinAt
        self_mem_Ici
    have hc2 : ContinuousWithinAt (fun u : ℝ ↦ u ^ (2 * α)) (Ici 0) 0 :=
      (ContinuousOn.rpow_const continuousOn_id fun _ _ ↦
        Or.inr (by positivity)).continuousWithinAt self_mem_Ici
    refine ((hc1.mul (Real.continuous_exp.comp continuous_neg).continuousWithinAt).div
      (((hc2.add (((continuousWithinAt_const.mul hc1).mul continuousWithinAt_const).mul
        continuousWithinAt_const)).add continuousWithinAt_const)) ?_)
    rw [Real.zero_rpow (by positivity : 2 * α ≠ 0), Real.zero_rpow hα0.ne']
    have : 0 < z ^ 2 := sq_pos_of_pos hz
    linarith
  have hΦ_zero : Φ 0 = 0 := by
    dsimp only [Φ]; rw [Real.zero_rpow hα0.ne', zero_mul, zero_div]
  have hΦ_tendsto : Tendsto Φ atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_
      (by
        simpa using (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).const_mul
          (2 / ((1 + Real.cos (π * α)) * z ^ 2)))
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with u hu
    have hu0 : 0 < u := lt_of_lt_of_le zero_lt_one hu
    have hden_ge : (1 + Real.cos (π * α)) / 2 * z ^ 2 ≤
        u ^ (2 * α) + 2 * u ^ α * z * Real.cos (π * α) + z ^ 2 := by
      have hd := branchCutDenom_ge_rpow' (α := α) (b := z) hu0
      have : z ^ 2 ≤ (u ^ α + z) ^ 2 := by have := Real.rpow_nonneg hu0.le α; nlinarith
      nlinarith
    have huα_le : u ^ α ≤ u ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hu hα1.le
    rw [Real.rpow_one] at huα_le
    dsimp only [Φ]
    rw [Real.norm_of_nonneg (div_nonneg (mul_nonneg (Real.rpow_nonneg hu0.le _)
      (Real.exp_pos _).le) (branchCutDenom_pos' hα0 hα1 hu0 hz).le)]
    calc u ^ α * Real.exp (-u) / (u ^ (2 * α) + 2 * u ^ α * z * Real.cos (π * α) + z ^ 2)
        ≤ (u * Real.exp (-u)) / ((1 + Real.cos (π * α)) / 2 * z ^ 2) :=
          div_le_div₀ (by positivity)
            (mul_le_mul_of_nonneg_right huα_le (Real.exp_pos _).le) (by positivity) hden_ge
      _ = 2 / ((1 + Real.cos (π * α)) * z ^ 2) * (u * Real.exp (-u)) := by
          field_simp [hc.ne', hz.ne']
  have hΦ_deriv : ∀ u ∈ Ioi (0 : ℝ), HasDerivAt Φ (Φ' u) u := fun u hu ↦ by
    have hu0 : 0 < u := mem_Ioi.mp hu
    have hden_ne := (branchCutDenom_pos' hα0 hα1 hu0 hz).ne'
    have hd_uα : HasDerivAt (fun x : ℝ ↦ x ^ α) (α * u ^ (α - 1)) u :=
      Real.hasDerivAt_rpow_const (Or.inl hu0.ne')
    have hd_u2α : HasDerivAt (fun x : ℝ ↦ x ^ (2 * α)) (2 * α * u ^ (2 * α - 1)) u :=
      Real.hasDerivAt_rpow_const (Or.inl hu0.ne')
    have hd_exp : HasDerivAt (fun x : ℝ ↦ Real.exp (-x)) (-Real.exp (-u)) u := by
      simpa using (hasDerivAt_neg u).exp
    have hd_num : HasDerivAt (fun x : ℝ ↦ x ^ α * Real.exp (-x))
        (α * u ^ (α - 1) * Real.exp (-u) + u ^ α * (-Real.exp (-u))) u := hd_uα.mul hd_exp
    have hd_den : HasDerivAt
        (fun x : ℝ ↦ x ^ (2 * α) + 2 * x ^ α * z * Real.cos (π * α) + z ^ 2)
        (2 * α * u ^ (2 * α - 1) + 2 * (α * u ^ (α - 1)) * z * Real.cos (π * α)) u := by
      have hmid : HasDerivAt (fun x : ℝ ↦ 2 * x ^ α * z * Real.cos (π * α))
          (2 * (α * u ^ (α - 1)) * z * Real.cos (π * α)) u := by
        simpa [mul_assoc] using ((hd_uα.const_mul 2).mul_const z).mul_const (Real.cos (π * α))
      exact (hd_u2α.add hmid).add_const (z ^ 2)
    refine (hd_num.div hd_den hden_ne).congr_deriv ?_
    have hp1 : u ^ (2 * α - 1) * u ^ α = u ^ (α - 1) * u ^ (2 * α) := by
      rw [← Real.rpow_add hu0, ← Real.rpow_add hu0]; congr 1; ring
    dsimp only [Φ', K', Φ]
    set D : ℝ := u ^ (2 * α) + 2 * u ^ α * z * Real.cos (π * α) + z ^ 2
    have hD_ne : D ≠ 0 := hden_ne
    have hcross : (α * u ^ (α - 1) * Real.exp (-u) + u ^ α * -Real.exp (-u)) * D -
        u ^ α * Real.exp (-u) *
          (2 * α * u ^ (2 * α - 1) + 2 * (α * u ^ (α - 1)) * z * Real.cos (π * α)) =
        -α * (u ^ (α - 1) * Real.exp (-u) * (u ^ (2 * α) - z ^ 2)) -
          u ^ α * Real.exp (-u) * D := by
      dsimp only [D]; linear_combination -2 * α * Real.exp (-u) * hp1
    calc ((α * u ^ (α - 1) * Real.exp (-u) + u ^ α * -Real.exp (-u)) * D -
            u ^ α * Real.exp (-u) *
              (2 * α * u ^ (2 * α - 1) + 2 * (α * u ^ (α - 1)) * z * Real.cos (π * α))) / D ^ 2
        = (-α * (u ^ (α - 1) * Real.exp (-u) * (u ^ (2 * α) - z ^ 2)) -
            u ^ α * Real.exp (-u) * D) / D ^ 2 := by rw [hcross]
      _ = -α * (u ^ (α - 1) * Real.exp (-u) * ((u ^ (2 * α) - z ^ 2) / D ^ 2)) -
            u ^ α * Real.exp (-u) / D := by field_simp [hD_ne]
  have hΦ'_int : IntegrableOn Φ' (Ioi 0) :=
    ((integrableOn_branchCutDeriv hα0 hα1 hz).const_mul (-α)).sub
      (integrableOn_selfBranchCut hα0 hα1 hz)
  have hibp := integral_Ioi_of_hasDerivAt_of_tendsto hΦ_cont hΦ_deriv hΦ'_int hΦ_tendsto
  rw [hΦ_zero, sub_zero] at hibp
  have hsplit : ∫ u in Ioi (0 : ℝ), Φ' u =
      -α * (∫ u in Ioi (0 : ℝ), K' u) - ∫ u in Ioi (0 : ℝ), Φ u := by
    have hsub := integral_sub ((integrableOn_branchCutDeriv hα0 hα1 hz).const_mul (-α))
      (integrableOn_selfBranchCut hα0 hα1 hz)
    change ∫ u in Ioi (0 : ℝ), (-α * K' u - Φ u) =
      (∫ u in Ioi (0 : ℝ), -α * K' u) - ∫ u in Ioi (0 : ℝ), Φ u at hsub
    rw [hsub, integral_const_mul]
  rw [hsplit] at hibp
  have hint_eq : -α * ∫ u in Ioi (0 : ℝ), K' u = ∫ u in Ioi (0 : ℝ), Φ u := by linarith
  have hm := congrArg (-α * ·) hd_eq
  have hlhs_m : -α * (-α⁻¹ * mittagLeffler α α (-z)) = mittagLeffler α α (-z) := by
    field_simp [hα0.ne']
  have hrhs_m : -α * ((Real.sin (π * α) / π) * ∫ u in Ioi (0 : ℝ), K' u) =
      (Real.sin (π * α) / π) * ∫ u in Ioi (0 : ℝ), Φ u := by rw [← hint_eq]; ring
  rw [hlhs_m, hrhs_m] at hm
  have hrefl : Real.Gamma α * (Real.sin (π * α) / π) = (Real.Gamma (1 - α))⁻¹ := by
    have hG1α : 0 < Real.Gamma (1 - α) := Real.Gamma_pos_of_pos (sub_pos.mpr hα1)
    have hsin : 0 < Real.sin (π * α) :=
      Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])
    have h := Real.Gamma_mul_Gamma_one_sub α
    have h1 : Real.Gamma α * Real.Gamma (1 - α) * Real.sin (π * α) = π :=
      (eq_div_iff hsin.ne').mp h
    field_simp [hG1α.ne', Real.pi_ne_zero]
    linear_combination h1
  calc Real.Gamma α * mittagLeffler α α (-z)
      = (Real.Gamma α * (Real.sin (π * α) / π)) * ∫ u in Ioi (0 : ℝ), Φ u := by rw [hm]; ring
    _ = (Real.Gamma (1 - α))⁻¹ * ∫ u in Ioi (0 : ℝ), Φ u := by rw [hrefl]

/-! ### Section 3: Gamma Probability Measure Helper & Optimal Upper Bound (`0 < α ≤ 1`) -/

private noncomputable def gammaProbMeasure (s : ℝ) : Measure ℝ :=
  (volume.restrict (Ioi (0 : ℝ))).withDensity fun t : ℝ ↦
    (Real.toNNReal ((Real.Gamma s)⁻¹ * (t ^ (s - 1) * Real.exp (-t))) : ℝ≥0∞)

private lemma isProbabilityMeasure_gammaProbMeasure {s : ℝ} (hs : 0 < s) :
    IsProbabilityMeasure (gammaProbMeasure s) := by
  have hGs : 0 < Real.Gamma s := Real.Gamma_pos_of_pos hs
  let ν : Measure ℝ := volume.restrict (Ioi 0)
  let ρ : ℝ → ℝ≥0 := fun t ↦ Real.toNNReal ((Real.Gamma s)⁻¹ * (t ^ (s - 1) * Real.exp (-t)))
  have hcoe : ∀ t > 0, (ρ t : ℝ) = (Real.Gamma s)⁻¹ * (t ^ (s - 1) * Real.exp (-t)) := fun t ht ↦
    Real.coe_toNNReal _ (mul_nonneg (inv_nonneg.mpr hGs.le)
      (mul_nonneg (Real.rpow_nonneg ht.le _) (Real.exp_pos _).le))
  have hint : Integrable (fun t : ℝ ↦ (ρ t : ℝ)) ν := by
    refine ((Real.GammaIntegral_convergent hs).const_mul (Real.Gamma s)⁻¹).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [hcoe t ht]; ring
  constructor
  have hcast : (fun t ↦ (ρ t : ℝ≥0∞)) = fun t ↦ ENNReal.ofReal (ρ t : ℝ) :=
    funext fun _ ↦ ENNReal.ofReal_coe_nnreal.symm
  change (ν.withDensity fun t ↦ (ρ t : ℝ≥0∞)) univ = 1
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, hcast,
    ← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ NNReal.coe_nonneg _)]
  have hval : ∫ t, (ρ t : ℝ) ∂ν = 1 := by
    have heq : ∫ t, (ρ t : ℝ) ∂ν =
        (Real.Gamma s)⁻¹ * ∫ t in Ioi (0 : ℝ), Real.exp (-t) * t ^ (s - 1) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
      rw [hcoe t ht]; ring
    rw [heq, ← Real.Gamma_eq_integral hs, inv_mul_cancel₀ hGs.ne']
  rw [hval, ENNReal.ofReal_one]

private lemma integrable_gammaProbMeasure_iff {s : ℝ} (hs : 0 < s) {f : ℝ → ℝ} :
    Integrable f (gammaProbMeasure s) ↔
      IntegrableOn (fun t : ℝ ↦ (Real.Gamma s)⁻¹ * (t ^ (s - 1) * Real.exp (-t)) * f t)
        (Ioi 0) := by
  have hGs : 0 < Real.Gamma s := Real.Gamma_pos_of_pos hs
  let ρ : ℝ → ℝ≥0 := fun t ↦ Real.toNNReal ((Real.Gamma s)⁻¹ * (t ^ (s - 1) * Real.exp (-t)))
  have hmeas : Measurable ρ :=
    ((measurable_const.mul ((measurable_id.pow_const (s - 1)).mul
      (Real.measurable_exp.comp measurable_id.neg))).real_toNNReal)
  change Integrable f ((volume.restrict (Ioi 0)).withDensity fun t ↦ (ρ t : ℝ≥0∞)) ↔ _
  rw [integrable_withDensity_iff_integrable_coe_smul hmeas]
  refine integrable_congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  change (ρ t : ℝ) * f t = _
  rw [Real.coe_toNNReal _ (mul_nonneg (inv_nonneg.mpr hGs.le)
    (mul_nonneg (Real.rpow_nonneg (mem_Ioi.mp ht).le _) (Real.exp_pos _).le))]

private lemma integral_gammaProbMeasure {s : ℝ} (hs : 0 < s) (f : ℝ → ℝ) :
    ∫ t, f t ∂gammaProbMeasure s =
      (Real.Gamma s)⁻¹ * ∫ t in Ioi (0 : ℝ), t ^ (s - 1) * Real.exp (-t) * f t := by
  have hGs : 0 < Real.Gamma s := Real.Gamma_pos_of_pos hs
  let ρ : ℝ → ℝ≥0 := fun t ↦ Real.toNNReal ((Real.Gamma s)⁻¹ * (t ^ (s - 1) * Real.exp (-t)))
  have hmeas : Measurable ρ :=
    ((measurable_const.mul ((measurable_id.pow_const (s - 1)).mul
      (Real.measurable_exp.comp measurable_id.neg))).real_toNNReal)
  change ∫ t, f t ∂((volume.restrict (Ioi 0)).withDensity fun t ↦ (ρ t : ℝ≥0∞)) = _
  rw [integral_withDensity_eq_integral_smul hmeas, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
  change (ρ t : ℝ) * f t = _
  rw [Real.coe_toNNReal _ (mul_nonneg (inv_nonneg.mpr hGs.le)
    (mul_nonneg (Real.rpow_nonneg (mem_Ioi.mp ht).le _) (Real.exp_pos _).le))]
  ring

private lemma ae_gammaProbMeasure_Ioi {s : ℝ} :
    ∀ᵐ t ∂gammaProbMeasure s, t ∈ Ioi (0 : ℝ) := by
  let ρ : ℝ → ℝ≥0 := fun t ↦ Real.toNNReal ((Real.Gamma s)⁻¹ * (t ^ (s - 1) * Real.exp (-t)))
  have hmeas : Measurable ρ :=
    ((measurable_const.mul ((measurable_id.pow_const (s - 1)).mul
      (Real.measurable_exp.comp measurable_id.neg))).real_toNNReal)
  change ∀ᵐ t ∂((volume.restrict (Ioi 0)).withDensity fun t ↦ (ρ t : ℝ≥0∞)), t ∈ Ioi 0
  rw [ae_withDensity_iff hmeas.coe_nnreal_ennreal]
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht _
  exact ht

private lemma integrable_rpow_gammaProbMeasure {s p : ℝ} (hs : 0 < s) (hsp : 0 < s + p) :
    Integrable (fun t : ℝ ↦ t ^ p) (gammaProbMeasure s) := by
  rw [integrable_gammaProbMeasure_iff hs]
  refine ((Real.GammaIntegral_convergent hsp).const_mul (Real.Gamma s)⁻¹).congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have hp : t ^ (s - 1) * t ^ p = t ^ (s + p - 1) := by
    rw [← Real.rpow_add ht]; congr 1; ring
  calc (Real.Gamma s)⁻¹ * (Real.exp (-t) * t ^ (s + p - 1))
      = (Real.Gamma s)⁻¹ * Real.exp (-t) * (t ^ (s - 1) * t ^ p) := by rw [← hp]; ring
    _ = (Real.Gamma s)⁻¹ * (t ^ (s - 1) * Real.exp (-t)) * t ^ p := by ring

private lemma integral_rpow_gammaProbMeasure {s p : ℝ} (hs : 0 < s) (hsp : 0 < s + p) :
    ∫ t, t ^ p ∂gammaProbMeasure s = Real.Gamma (s + p) / Real.Gamma s := by
  rw [integral_gammaProbMeasure hs]
  have heq : ∫ t in Ioi (0 : ℝ), t ^ (s - 1) * Real.exp (-t) * t ^ p =
      ∫ t in Ioi (0 : ℝ), Real.exp (-t) * t ^ (s + p - 1) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    have hp : t ^ (s - 1) * t ^ p = t ^ (s + p - 1) := by
      rw [← Real.rpow_add ht]; congr 1; ring
    calc t ^ (s - 1) * Real.exp (-t) * t ^ p = Real.exp (-t) * (t ^ (s - 1) * t ^ p) := by ring
      _ = Real.exp (-t) * t ^ (s + p - 1) := by rw [hp]
  rw [heq, ← Real.Gamma_eq_integral hsp, inv_mul_eq_div]

private lemma convexOn_Ici_of_convexOn_Ioi {f : ℝ → ℝ} (hIoi : ConvexOn ℝ (Ioi 0) f)
    (hcont : ContinuousOn f (Ici 0)) : ConvexOn ℝ (Ici 0) f := by
  refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hx0 : 0 ≤ x := mem_Ici.mp hx
  have hy0 : 0 ≤ y := mem_Ici.mp hy
  have h1 : Tendsto (fun ε : ℝ ↦ f (a * (x + ε) + b * (y + ε))) (𝓝[>] 0)
      (𝓝 (f (a * x + b * y))) := by
    have hm : a * x + b * y ∈ Ici (0 : ℝ) := add_nonneg (mul_nonneg ha hx0) (mul_nonneg hb hy0)
    have ha' : Tendsto (fun ε : ℝ ↦ a * (x + ε) + b * (y + ε)) (𝓝[>] 0)
        (𝓝[Ici 0] (a * x + b * y)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have hlin : Continuous (fun ε : ℝ ↦ a * (x + ε) + b * (y + ε)) := by fun_prop
        have h0 : a * (x + 0) + b * (y + 0) = a * x + b * y := by ring
        rw [← h0]; exact hlin.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with ε hε
        have hε0 : 0 < ε := mem_Ioi.mp hε
        exact add_nonneg (mul_nonneg ha (by linarith)) (mul_nonneg hb (by linarith))
    exact (hcont (a * x + b * y) hm).tendsto.comp ha'
  have h2 : Tendsto (fun ε : ℝ ↦ a * f (x + ε) + b * f (y + ε)) (𝓝[>] 0)
      (𝓝 (a * f x + b * f y)) := by
    have hxt : Tendsto (fun ε : ℝ ↦ x + ε) (𝓝[>] 0) (𝓝[Ici 0] x) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have hc : Continuous (fun ε : ℝ ↦ x + ε) := continuous_const.add continuous_id
        simpa only [add_zero] using
          (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with ε hε
        exact mem_Ici.mpr (add_nonneg hx0 (mem_Ioi.mp hε).le)
    have hyt : Tendsto (fun ε : ℝ ↦ y + ε) (𝓝[>] 0) (𝓝[Ici 0] y) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have hc : Continuous (fun ε : ℝ ↦ y + ε) := continuous_const.add continuous_id
        simpa only [add_zero] using
          (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with ε hε
        exact mem_Ici.mpr (add_nonneg hy0 (mem_Ioi.mp hε).le)
    exact (((hcont x hx).tendsto.comp hxt).const_mul a).add
      (((hcont y hy).tendsto.comp hyt).const_mul b)
  refine le_of_tendsto_of_tendsto h1 h2 ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hε0 : 0 < ε := mem_Ioi.mp hε
  exact hIoi.2 (mem_Ioi.mpr (by linarith)) (mem_Ioi.mpr (by linarith)) ha hb hab

private lemma integrableOn_exp_neg_mul_stableSubDensity {α w : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hw : 0 < w) :
    IntegrableOn (fun u : ℝ ↦ Real.exp (-w * u) *
      ProbabilityTheory.stableSubDensity (2 * α) u 1) (Ioi 0) := by
  by_contra hnot
  have heq := mittagLeffler_self_neg_eq_integral_stableSubDensity hα0 hα1 hw
  rw [integral_undef hnot] at heq
  linarith [mittagLeffler_neg_pos hα0 hα1.le le_rfl hw.le]

private lemma convexOn_mittagLeffler_self_neg {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ConvexOn ℝ (Ici 0) (fun x : ℝ ↦ Real.Gamma α * mittagLeffler α α (-x)) := by
  have hGα : 0 ≤ Real.Gamma α := (Real.Gamma_pos_of_pos hα0).le
  have hcont : Continuous (fun t : ℝ ↦ Real.Gamma α * mittagLeffler α α (-t)) :=
    continuous_const.mul ((contDiff_mittagLeffler hα0 α).continuous.comp continuous_neg)
  refine convexOn_Ici_of_convexOn_Ioi ⟨convex_Ioi 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
    hcont.continuousOn
  have hx0 : 0 < x := mem_Ioi.mp hx
  have hy0 : 0 < y := mem_Ioi.mp hy
  have hxy0 : 0 < a * x + b * y := by
    rcases ha.eq_or_lt with rfl | ha0
    · simp only [zero_mul, zero_add] at hab ⊢; rw [hab, one_mul]; exact hy0
    · exact add_pos_of_pos_of_nonneg (mul_pos ha0 hx0) (mul_nonneg hb hy0.le)
  have hint : ∀ w > 0, IntegrableOn (fun u : ℝ ↦ Real.exp (-w * u) *
      ProbabilityTheory.stableSubDensity (2 * α) u 1) (Ioi 0) := fun w hw ↦
    integrableOn_exp_neg_mul_stableSubDensity hα0 hα1 hw
  dsimp only [smul_eq_mul]
  rw [mittagLeffler_self_neg_eq_integral_stableSubDensity hα0 hα1 hxy0,
    mittagLeffler_self_neg_eq_integral_stableSubDensity hα0 hα1 hx0,
    mittagLeffler_self_neg_eq_integral_stableSubDensity hα0 hα1 hy0]
  refine (mul_le_mul_of_nonneg_left (setIntegral_mono_on (hint _ hxy0)
    (((hint _ hx0).const_mul a).add ((hint _ hy0).const_mul b)) measurableSet_Ioi fun u _ ↦ ?_)
    hGα).trans_eq ?_
  · simp only [Pi.add_apply]
    have hexp := convexOn_exp.2 (mem_univ (-x * u)) (mem_univ (-y * u)) ha hb hab
    simp only [smul_eq_mul, show a * (-x * u) + b * (-y * u) = -(a * x + b * y) * u by ring]
      at hexp
    calc Real.exp (-(a * x + b * y) * u) * ProbabilityTheory.stableSubDensity (2 * α) u 1
        ≤ (a * Real.exp (-x * u) + b * Real.exp (-y * u)) *
            ProbabilityTheory.stableSubDensity (2 * α) u 1 :=
          mul_le_mul_of_nonneg_right hexp (ProbabilityTheory.stableSubDensity_nonneg _ _ _)
      _ = a * (Real.exp (-x * u) * ProbabilityTheory.stableSubDensity (2 * α) u 1) +
          b * (Real.exp (-y * u) * ProbabilityTheory.stableSubDensity (2 * α) u 1) := by ring
  · have hadd := integral_add ((hint _ hx0).const_mul a) ((hint _ hy0).const_mul b)
    simp only [Pi.add_apply]
    rw [hadd, integral_const_mul, integral_const_mul]; ring

private lemma integrableOn_rpow_exp_neg_mittagLeffler_self {α β z : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β) (hz : 0 ≤ z) :
    IntegrableOn (fun t : ℝ ↦ t ^ (β - 1) * Real.exp (-t) *
      (Real.Gamma α * mittagLeffler α α (-z * t ^ α))) (Ioi 0) := by
  have hmeas : AEStronglyMeasurable (fun t : ℝ ↦ t ^ (β - 1) * Real.exp (-t) *
      (Real.Gamma α * mittagLeffler α α (-z * t ^ α))) (volume.restrict (Ioi 0)) := by
    have hc1 : ContinuousOn (fun t : ℝ ↦ t ^ (β - 1) * Real.exp (-t)) (Ioi 0) :=
      (ContinuousOn.rpow_const continuousOn_id fun _ ht ↦ Or.inl (mem_Ioi.mp ht).ne').mul
        (Real.continuous_exp.comp continuous_neg).continuousOn
    have hc2 : ContinuousOn (fun t : ℝ ↦ Real.Gamma α * mittagLeffler α α (-z * t ^ α)) (Ioi 0) :=
      continuousOn_const.mul ((contDiff_mittagLeffler hα0 α).continuous.comp_continuousOn
        (continuousOn_const.mul
          (ContinuousOn.rpow_const continuousOn_id fun _ ht ↦ Or.inl (mem_Ioi.mp ht).ne')))
    exact (hc1.mul hc2).aestronglyMeasurable measurableSet_Ioi
  refine (Real.GammaIntegral_convergent hβ).mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht0 : 0 < t := mem_Ioi.mp ht
  have hGα : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα0
  have hzt : 0 ≤ z * t ^ α := mul_nonneg hz (Real.rpow_nonneg ht0.le _)
  have hpos : 0 < Real.Gamma α * mittagLeffler α α (-z * t ^ α) := by
    rw [neg_mul]; exact mul_pos hGα (mittagLeffler_neg_pos hα0 hα1.le le_rfl hzt)
  have hle1 : Real.Gamma α * mittagLeffler α α (-z * t ^ α) ≤ 1 := by
    rw [neg_mul]
    calc Real.Gamma α * mittagLeffler α α (-(z * t ^ α))
        ≤ Real.Gamma α * (Real.Gamma α)⁻¹ :=
          mul_le_mul_of_nonneg_left (mittagLeffler_neg_le_inv_Gamma hα0 hα1.le le_rfl hzt) hGα.le
      _ = 1 := mul_inv_cancel₀ hGα.ne'
  rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg ht0.le _)
    (Real.exp_pos _).le) hpos.le)]
  calc t ^ (β - 1) * Real.exp (-t) * (Real.Gamma α * mittagLeffler α α (-z * t ^ α))
      ≤ t ^ (β - 1) * Real.exp (-t) * 1 :=
        mul_le_mul_of_nonneg_left hle1
          (mul_nonneg (Real.rpow_nonneg ht0.le _) (Real.exp_pos _).le)
    _ = Real.exp (-t) * t ^ (β - 1) := by ring

/-- **Weighted Gamma-Laplace moment identity for $\Gamma(\alpha) E_{\alpha, \alpha}$**:
for $0 < \alpha < 1$ and $z > 0$,
$$\frac{1}{\Gamma(1 + \alpha)} \int_0^\infty t^\alpha \mathrm{e}^{-t}\,
  \Gamma(\alpha) E_{\alpha, \alpha}(-z t^\alpha)\,\mathrm{d}t
  = \frac{1}{(1 + z)^2}.$$ -/
theorem integral_rpow_exp_neg_mittagLeffler_self {α z : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hz : 0 < z) :
    (Real.Gamma (1 + α))⁻¹ *
      ∫ t in Set.Ioi (0 : ℝ), t ^ α * Real.exp (-t) *
        (Real.Gamma α * Real.mittagLeffler α α (-z * t ^ α)) =
      ((1 + z) ^ 2)⁻¹ := by
  have hGα : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα0
  let F : ℝ → ℝ → ℝ := fun s t ↦
    Real.exp (-s * t) * ProbabilityTheory.mittagLefflerPDFReal α z t
  let F' : ℝ → ℝ := fun t ↦
    -t * Real.exp (-t) * ProbabilityTheory.mittagLefflerPDFReal α z t
  let bound : ℝ → ℝ := fun t ↦ z * (Real.Gamma α)⁻¹ * (Real.exp (-(1 / 2) * t) * t ^ α)
  have hbound_int : IntegrableOn bound (Ioi 0) := by
    have hgam := Real.GammaIntegral_convergent (s := α + 1) (by positivity)
    have hsc := (integrableOn_Ioi_comp_mul_left_iff
      (fun u : ℝ ↦ Real.exp (-u) * u ^ ((α + 1) - 1)) 0 (by norm_num : (0 : ℝ) < 1 / 2)).mpr
      (by simpa [mul_zero] using hgam)
    refine ((hsc.const_mul ((1 / 2 : ℝ) ^ (-α))).const_mul (z * (Real.Gamma α)⁻¹)).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := mem_Ioi.mp ht
    dsimp only [bound]
    rw [add_sub_cancel_right, Real.mul_rpow (by norm_num) ht0.le, neg_mul]
    have hc : (1 / 2 : ℝ) ^ (-α) * (1 / 2 : ℝ) ^ α = 1 := by
      rw [← Real.rpow_add (by norm_num), neg_add_cancel, Real.rpow_zero]
    linear_combination z * (Real.Gamma α)⁻¹ * Real.exp (-(1 / 2 * t)) * t ^ α * hc
  have hderiv_int : HasDerivAt (fun s : ℝ ↦ ∫ t in Ioi (0 : ℝ), F s t)
      (∫ t in Ioi (0 : ℝ), F' t) 1 := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := F) (F' := fun s t ↦ -t * Real.exp (-s * t) *
        ProbabilityTheory.mittagLefflerPDFReal α z t)
      (bound := bound) (Metric.ball_mem_nhds 1 (by norm_num : (0 : ℝ) < 1 / 2))
      (Eventually.of_forall fun s ↦ ((Real.continuous_exp.comp
        (continuous_const.mul continuous_id)).measurable.mul
        (ProbabilityTheory.measurable_mittagLefflerPDFReal hα0 z)).aestronglyMeasurable)
      (ProbabilityTheory.integrableOn_exp_neg_mul_mittagLefflerPDFReal ⟨hα0, hα1.le⟩ hz zero_le_one)
      (((continuous_id.neg.mul (Real.continuous_exp.comp
        (continuous_const.mul continuous_id))).measurable.mul
        (ProbabilityTheory.measurable_mittagLefflerPDFReal hα0 z)).aestronglyMeasurable)
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht s hs
        have ht0 : 0 < t := mem_Ioi.mp ht
        have hs_ge : 1 / 2 ≤ s := by
          rw [Metric.mem_ball, Real.dist_eq] at hs; linarith [(abs_lt.mp hs).1]
        have hpdf_nn : 0 ≤ ProbabilityTheory.mittagLefflerPDFReal α z t :=
          ProbabilityTheory.mittagLefflerPDFReal_nonneg ⟨hα0, hα1.le⟩ hz t
        have hpdf_le : ProbabilityTheory.mittagLefflerPDFReal α z t ≤
            z * t ^ (α - 1) * (Real.Gamma α)⁻¹ := by
          rw [ProbabilityTheory.mittagLefflerPDFReal_of_pos α z ht0, neg_mul]
          exact mul_le_mul_of_nonneg_left
            (mittagLeffler_neg_le_inv_Gamma hα0 hα1.le le_rfl
              (mul_nonneg hz.le (Real.rpow_nonneg ht0.le _)))
            (mul_nonneg hz.le (Real.rpow_nonneg ht0.le _))
        have hpow : t * t ^ (α - 1) = t ^ α := by
          rw [← Real.rpow_one_add' ht0.le (by linarith : 1 + (α - 1) ≠ 0)]; congr 1; ring
        rw [norm_mul, norm_mul, norm_neg, Real.norm_of_nonneg ht0.le,
          Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_of_nonneg hpdf_nn]
        calc t * Real.exp (-s * t) * ProbabilityTheory.mittagLefflerPDFReal α z t
            ≤ t * Real.exp (-(1 / 2) * t) * (z * t ^ (α - 1) * (Real.Gamma α)⁻¹) :=
              mul_le_mul (mul_le_mul_of_nonneg_left
                (Real.exp_le_exp.mpr (by nlinarith)) ht0.le) hpdf_le hpdf_nn (by positivity)
          _ = z * (Real.Gamma α)⁻¹ * Real.exp (-(1 / 2) * t) * (t * t ^ (α - 1)) := by ring
          _ = bound t := by dsimp only [bound]; rw [hpow]; ring)
      hbound_int
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _ s _
        have hd : HasDerivAt (fun x : ℝ ↦ Real.exp (-x * t)) (-t * Real.exp (-s * t)) s := by
          refine ((hasDerivAt_id s).neg.mul_const t).exp.congr_deriv ?_
          simp only [Pi.neg_apply, id_eq]; ring
        exact hd.mul_const (ProbabilityTheory.mittagLefflerPDFReal α z t))).2.congr_deriv
      (setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by dsimp only [F']; rw [neg_one_mul])
  have hderiv_rhs : HasDerivAt (fun s : ℝ ↦ z / (z + s ^ α)) (-z * α / (z + 1) ^ 2) 1 := by
    have hd1 : HasDerivAt (fun s : ℝ ↦ z + s ^ α) α 1 := by
      simpa using (Real.hasDerivAt_rpow_const (p := α) (Or.inl one_ne_zero)).const_add z
    refine ((hasDerivAt_const (1 : ℝ) z).div hd1 (by rw [Real.one_rpow]; positivity)).congr_deriv ?_
    rw [Real.one_rpow]; ring
  have hfun_eq : (fun s : ℝ ↦ ∫ t in Ioi (0 : ℝ), F s t) =ᶠ[𝓝 1]
      fun s : ℝ ↦ z / (z + s ^ α) := by
    filter_upwards [Ioi_mem_nhds zero_lt_one] with s hs
    exact ProbabilityTheory.integral_exp_neg_mul_mittagLefflerPDFReal ⟨hα0, hα1.le⟩ hz
      (mem_Ioi.mp hs).le
  have hd_eq : (∫ t in Ioi (0 : ℝ), F' t) = -z * α / (z + 1) ^ 2 :=
    hderiv_int.unique (hderiv_rhs.congr_of_eventuallyEq hfun_eq)
  set J : ℝ := ∫ t in Ioi (0 : ℝ), t ^ α * Real.exp (-t) *
    (Real.Gamma α * mittagLeffler α α (-z * t ^ α))
  have hF'_eq : (∫ t in Ioi (0 : ℝ), F' t) = -(z * (Real.Gamma α)⁻¹) * J := by
    dsimp only [J]; rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    have ht0 : 0 < t := mem_Ioi.mp ht
    have hpow : t * t ^ (α - 1) = t ^ α := by
      rw [← Real.rpow_one_add' ht0.le (by linarith : 1 + (α - 1) ≠ 0)]; congr 1; ring
    dsimp only [F']
    rw [ProbabilityTheory.mittagLefflerPDFReal_of_pos α z ht0]
    have hcancel : (Real.Gamma α)⁻¹ * Real.Gamma α = 1 := inv_mul_cancel₀ hGα.ne'
    calc -t * Real.exp (-t) * (z * t ^ (α - 1) * mittagLeffler α α (-z * t ^ α))
        = -(z * ((Real.Gamma α)⁻¹ * Real.Gamma α)) * (t * t ^ (α - 1)) * Real.exp (-t) *
            mittagLeffler α α (-z * t ^ α) := by rw [hcancel, mul_one]; ring
      _ = -(z * (Real.Gamma α)⁻¹) *
            (t ^ α * Real.exp (-t) * (Real.Gamma α * mittagLeffler α α (-z * t ^ α))) := by
          rw [hpow]; ring
  rw [hF'_eq] at hd_eq
  have hG1α_eq : Real.Gamma (1 + α) = α * Real.Gamma α := by
    rw [add_comm, Real.Gamma_add_one hα0.ne']
  have hd_eq' : -(z * (Real.Gamma α)⁻¹) * J * (1 + z) ^ 2 = -z * α := by
    rw [show (1 + z) ^ 2 = (z + 1) ^ 2 by ring]
    exact ((div_eq_iff (by positivity : (z + 1) ^ 2 ≠ 0)).mp hd_eq.symm).symm
  have hJ : J = α * Real.Gamma α / (1 + z) ^ 2 := by
    rw [eq_div_iff (by positivity : (1 + z) ^ 2 ≠ 0)]
    have hm := congrArg (-(Real.Gamma α / z) * ·) hd_eq'
    have hl : -(Real.Gamma α / z) * (-(z * (Real.Gamma α)⁻¹) * J * (1 + z) ^ 2) =
        J * (1 + z) ^ 2 := by field_simp [hz.ne', hGα.ne']
    have hr : -(Real.Gamma α / z) * (-z * α) = α * Real.Gamma α := by field_simp [hz.ne']
    linarith
  change (Real.Gamma (1 + α))⁻¹ * J = ((1 + z) ^ 2)⁻¹
  rw [hJ, hG1α_eq]
  field_simp [hα0.ne', hGα.ne', (by positivity : (1 + z) ^ 2 ≠ 0)]

/-- **Optimal inverse-square upper bound for $\Gamma(\alpha) E_{\alpha, \alpha}(-z)$**:
for $0 < \alpha \le 1$ and $z \ge 0$,
$$\Gamma(\alpha) E_{\alpha, \alpha}(-z)
  \le \frac{1}{\left(1 + \frac{\Gamma(1 + \alpha)}{\Gamma(1 + 2\alpha)} z\right)^2}.$$ -/
theorem mittagLeffler_self_neg_le_inv_sq {α z : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hz : 0 ≤ z) :
    Real.Gamma α * Real.mittagLeffler α α (-z) ≤
      ((1 + Real.Gamma (1 + α) / Real.Gamma (1 + 2 * α) * z) ^ 2)⁻¹ := by
  have hGα : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα0
  have hG1α : 0 < Real.Gamma (1 + α) := Real.Gamma_pos_of_pos (by positivity)
  have hG12α : 0 < Real.Gamma (1 + 2 * α) := Real.Gamma_pos_of_pos (by positivity)
  rcases hz.eq_or_lt with rfl | hz0
  · simp [hGα.ne']
  · rcases hα1.eq_or_lt with rfl | hαlt
    · rw [Real.Gamma_one, one_mul, mittagLeffler_one_one, show (1 : ℝ) + 1 = 2 by norm_num,
        show (1 : ℝ) + 2 * 1 = 3 by norm_num, Real.Gamma_two,
        show Real.Gamma 3 = 2 by
          rw [show (3 : ℝ) = 2 + 1 by norm_num, Real.Gamma_add_one two_ne_zero, Real.Gamma_two,
            mul_one],
        Real.exp_neg]
      refine inv_anti₀ (by positivity) ?_
      have he : Real.exp z = (Real.exp (z / 2)) ^ 2 := by rw [sq, ← Real.exp_add, add_halves]
      rw [he]
      exact pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (z / 2)]) 2
    · set c₀ : ℝ := Real.Gamma (1 + α) / Real.Gamma (1 + 2 * α)
      have hc₀ : 0 < c₀ := div_pos hG1α hG12α
      set w : ℝ := c₀ * z
      have hw0 : 0 < w := mul_pos hc₀ hz0
      let μ : Measure ℝ := gammaProbMeasure (1 + α)
      have : IsProbabilityMeasure μ := isProbabilityMeasure_gammaProbMeasure (by positivity)
      let g : ℝ → ℝ := fun x ↦ Real.Gamma α * mittagLeffler α α (-x)
      let f : ℝ → ℝ := fun t ↦ w * t ^ α
      have hf_mem : ∀ᵐ t ∂μ, f t ∈ Ici (0 : ℝ) := by
        filter_upwards [ae_gammaProbMeasure_Ioi] with t ht
        exact mul_nonneg hw0.le (Real.rpow_nonneg (mem_Ioi.mp ht).le _)
      have hf_int : Integrable f μ :=
        (integrable_rpow_gammaProbMeasure (by positivity) (by positivity)).const_mul w
      have hgf_int : Integrable (g ∘ f) μ := by
        rw [integrable_gammaProbMeasure_iff (by positivity)]
        refine ((integrableOn_rpow_exp_neg_mittagLeffler_self hα0 hαlt
          (β := 1 + α) (by positivity) hw0.le).const_mul (Real.Gamma (1 + α))⁻¹).congr ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
        rw [add_sub_cancel_left]; dsimp only [Function.comp_apply, g, f]; rw [neg_mul]; ring
      have hjensen := (convexOn_mittagLeffler_self_neg hα0 hαlt).map_integral_le
        (continuous_const.mul ((contDiff_mittagLeffler hα0 α).continuous.comp
          continuous_neg)).continuousOn
        isClosed_Ici hf_mem hf_int hgf_int
      have hint_f : ∫ t, f t ∂μ = z := by
        rw [integral_const_mul, integral_rpow_gammaProbMeasure (by positivity) (by positivity),
          show 1 + α + α = 1 + 2 * α by ring]
        dsimp only [w, c₀]; field_simp [hG1α.ne', hG12α.ne']
      have hint_gf : ∫ t, g (f t) ∂μ = ((1 + w) ^ 2)⁻¹ := by
        rw [integral_gammaProbMeasure (by positivity)]
        have heq : (∫ t in Ioi (0 : ℝ), t ^ (1 + α - 1) * Real.exp (-t) * g (f t)) =
            ∫ t in Ioi (0 : ℝ), t ^ α * Real.exp (-t) *
              (Real.Gamma α * mittagLeffler α α (-w * t ^ α)) := by
          refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
          rw [add_sub_cancel_left]; dsimp only [g, f]; rw [neg_mul]
        rw [heq, integral_rpow_exp_neg_mittagLeffler_self hα0 hαlt hw0]
      rw [hint_f, hint_gf] at hjensen
      exact hjensen

end Real

namespace Complex

/-! ### Section 4: Complex Sector `O((1 + ‖z‖)^{-2})` Decay for `E_{α,α}(z)` (`0 < α < 2`) -/

private lemma sq_mul_mittagLeffler_self_of_ne_one {α : ℝ} (hα0 : 0 < α) (z : ℂ) :
    z ^ 2 * mittagLeffler (α : ℂ) (α : ℂ) z =
      mittagLeffler (α : ℂ) (-(α : ℂ)) z - (Complex.Gamma (-(α : ℂ)))⁻¹ := by
  have hre : 0 < (α : ℂ).re := by simpa using hα0
  have h1 := mul_mittagLeffler_add_left hre (-(α : ℂ)) z
  rw [add_neg_cancel] at h1
  have h2 := mul_mittagLeffler_add_left hre 0 z
  rw [add_zero, Complex.Gamma_zero, inv_zero, sub_zero] at h2
  linear_combination z * h2 + h1

/-- **Uniform quadratic sectorial decay of $E_{\alpha, \alpha}(z)$**:
for $0 < \alpha < 2$ and any angle $r$ satisfying $\pi \alpha / 2 < r < \min(\pi, \pi \alpha)$,
there exists $C > 0$ such that
$$\|E_{\alpha, \alpha}(z)\| \le \frac{C}{(1 + \|z\|)^2}$$
for all $z \in \mathbb{C}$ with $r \le |\arg z|$. -/
theorem exists_norm_mittagLeffler_self_le_div_one_add_sq {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2)
    {r : ℝ} (hr₁ : Real.pi * α / 2 < r) (hr₂ : r < min Real.pi (Real.pi * α)) :
    ∃ C > 0, ∀ z : ℂ, r ≤ |Complex.arg z| →
      ‖Complex.mittagLeffler (α : ℂ) (α : ℂ) z‖ ≤ C / (1 + ‖z‖) ^ 2 := by
  by_cases hα1 : α = 1
  · subst hα1
    have hcos_neg : Real.cos r < 0 :=
      Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith) (by linarith [min_le_left π (π * 1)])
    set κ : ℝ := -Real.cos r
    have hκ : 0 < κ := neg_pos.mpr hcos_neg
    set C : ℝ := max 4 (4 * (2 / κ ^ 2))
    refine ⟨C, lt_of_lt_of_le (by norm_num) (le_max_left _ _), fun z hz ↦ ?_⟩
    rw [Complex.ofReal_one, mittagLeffler_one_one, Complex.norm_exp]
    by_cases hz0 : z = 0
    · subst hz0; simp only [Complex.zero_re, Real.exp_zero, norm_zero, add_zero, one_pow, div_one]
      linarith [le_max_left 4 (4 * (2 / κ ^ 2))]
    · have hcos_le : Real.cos z.arg ≤ Real.cos r := by
        rw [← Real.cos_abs z.arg]
        exact Real.cos_le_cos_of_nonneg_of_le_pi
          (by linarith [Real.pi_pos]) (Complex.abs_arg_le_pi z) hz
      have hre_le : z.re ≤ -κ * ‖z‖ := by
        rw [← Complex.norm_mul_cos_arg z]; dsimp only [κ]; nlinarith [norm_nonneg z]
      have hexp_le : Real.exp z.re ≤ (1 + (κ * ‖z‖) ^ 2 / 2)⁻¹ := by
        have h1 : Real.exp z.re ≤ Real.exp (-(κ * ‖z‖)) := Real.exp_le_exp.mpr (by linarith)
        rw [Real.exp_neg] at h1
        refine h1.trans (inv_anti₀ (by positivity) ?_)
        have hquad := Real.sum_le_exp_of_nonneg (mul_nonneg hκ.le (norm_nonneg z)) 3
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero,
          Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
          Nat.factorial_two, Nat.cast_ofNat] at hquad
        linarith [mul_nonneg hκ.le (norm_nonneg z)]
      rcases le_or_gt ‖z‖ 1 with hle1 | hgt1
      · have hle_one : Real.exp z.re ≤ 1 :=
          Real.exp_le_one_iff.mpr (by nlinarith [norm_nonneg z, hκ.le])
        have hsq : (1 + ‖z‖) ^ 2 ≤ 4 := by nlinarith [norm_nonneg z]
        calc Real.exp z.re ≤ 1 := hle_one
          _ ≤ 4 / (1 + ‖z‖) ^ 2 := (le_div_iff₀ (by positivity)).mpr (by linarith)
          _ ≤ C / (1 + ‖z‖) ^ 2 := div_le_div_of_nonneg_right (le_max_left _ _) (by positivity)
      · have hsq : (1 + ‖z‖) ^ 2 ≤ 4 * ‖z‖ ^ 2 := by nlinarith
        calc Real.exp z.re
            ≤ (1 + (κ * ‖z‖) ^ 2 / 2)⁻¹ := hexp_le
          _ ≤ ((κ * ‖z‖) ^ 2 / 2)⁻¹ := inv_anti₀ (by positivity) (by linarith)
          _ = (4 * (2 / κ ^ 2)) / (4 * ‖z‖ ^ 2) := by
              field_simp [hκ.ne', (by linarith : ‖z‖ ≠ 0)]
          _ ≤ (4 * (2 / κ ^ 2)) / (1 + ‖z‖) ^ 2 :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) hsq
          _ ≤ C / (1 + ‖z‖) ^ 2 := div_le_div_of_nonneg_right (le_max_right _ _) (by positivity)
  · obtain ⟨C₁, hC₁, hbd₁⟩ :=
      exists_norm_mittagLeffler_le_div_one_add_norm hα0 (α : ℂ) hr₁ hr₂
    obtain ⟨C₂, hC₂, hbd₂⟩ :=
      exists_norm_mittagLeffler_le_div_one_add_norm hα0 (-(α : ℂ)) hr₁ hr₂
    set K : ℝ := C₂ + ‖(Complex.Gamma (-(α : ℂ)))⁻¹‖
    set C : ℝ := max (2 * C₁) (4 * K)
    refine ⟨C, lt_of_lt_of_le (by positivity) (le_max_left _ _), fun z hz ↦ ?_⟩
    rcases le_or_gt ‖z‖ 1 with hle1 | hgt1
    · calc ‖mittagLeffler (α : ℂ) (α : ℂ) z‖
          ≤ C₁ / (1 + ‖z‖) := hbd₁ z hz
        _ ≤ (2 * C₁) / (1 + ‖z‖) ^ 2 := by
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            have h1 : (1 + ‖z‖) ^ 2 ≤ 2 * (1 + ‖z‖) := by nlinarith [norm_nonneg z]
            nlinarith [norm_nonneg z]
        _ ≤ C / (1 + ‖z‖) ^ 2 := div_le_div_of_nonneg_right (le_max_left _ _) (by positivity)
    · have hid := sq_mul_mittagLeffler_self_of_ne_one hα0 z
      have hnorm_id : ‖z‖ ^ 2 * ‖mittagLeffler (α : ℂ) (α : ℂ) z‖ ≤ K := by
        have hbd2' : ‖mittagLeffler (α : ℂ) (-(α : ℂ)) z‖ + ‖(Complex.Gamma (-(α : ℂ)))⁻¹‖ ≤
            C₂ / (1 + ‖z‖) + ‖(Complex.Gamma (-(α : ℂ)))⁻¹‖ :=
          add_le_add_left (hbd₂ z hz) _
        have hdiv : C₂ / (1 + ‖z‖) ≤ C₂ := div_le_self hC₂.le (by linarith [norm_nonneg z])
        calc ‖z‖ ^ 2 * ‖mittagLeffler (α : ℂ) (α : ℂ) z‖
            = ‖z ^ 2 * mittagLeffler (α : ℂ) (α : ℂ) z‖ := by rw [norm_mul, norm_pow]
          _ = ‖mittagLeffler (α : ℂ) (-(α : ℂ)) z - (Complex.Gamma (-(α : ℂ)))⁻¹‖ := by rw [hid]
          _ ≤ ‖mittagLeffler (α : ℂ) (-(α : ℂ)) z‖ + ‖(Complex.Gamma (-(α : ℂ)))⁻¹‖ :=
              norm_sub_le _ _
          _ ≤ C₂ / (1 + ‖z‖) + ‖(Complex.Gamma (-(α : ℂ)))⁻¹‖ := hbd2'
          _ ≤ K := by dsimp only [K]; linarith
      have hsq : (1 + ‖z‖) ^ 2 ≤ 4 * ‖z‖ ^ 2 := by nlinarith
      have hz_ne : ‖z‖ ^ 2 ≠ 0 := by positivity
      calc ‖mittagLeffler (α : ℂ) (α : ℂ) z‖
          ≤ K / ‖z‖ ^ 2 := (le_div_iff₀' (by positivity)).mpr hnorm_id
        _ = (4 * K) / (4 * ‖z‖ ^ 2) := by field_simp [hz_ne]
        _ ≤ (4 * K) / (1 + ‖z‖) ^ 2 :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hsq
        _ ≤ C / (1 + ‖z‖) ^ 2 := div_le_div_of_nonneg_right (le_max_right _ _) (by positivity)

end Complex

namespace Real

/-- Uniform negative-axis quadratic decay of $E_{\alpha, \alpha}(-\xi)$ across the full sectorial
range $0 < \alpha < 2$: there exists $C > 0$ such that
$$|E_{\alpha, \alpha}(-\xi)| \le \frac{C}{(1 + \xi)^2}$$
for all $\xi \ge 0$. -/
theorem exists_abs_mittagLeffler_self_neg_le_div_one_add_sq_of_lt_two {α : ℝ}
    (hα0 : 0 < α) (hα2 : α < 2) :
    ∃ C > 0, ∀ ξ : ℝ, 0 ≤ ξ → |Real.mittagLeffler α α (-ξ)| ≤ C / (1 + ξ) ^ 2 := by
  let r : ℝ := (π * α / 2 + min π (π * α)) / 2
  have hlt : π * α / 2 < min π (π * α) :=
    lt_min (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
  have hr₁ : π * α / 2 < r := by dsimp only [r]; linarith
  have hr₂ : r < min π (π * α) := by dsimp only [r]; linarith
  obtain ⟨C₀, hC₀, hbd⟩ :=
    Complex.exists_norm_mittagLeffler_self_le_div_one_add_sq hα0 hα2 hr₁ hr₂
  refine ⟨max C₀ (|(Real.Gamma α)⁻¹| + 1), lt_of_lt_of_le hC₀ (le_max_left _ _), fun ξ hξ ↦ ?_⟩
  rcases hξ.eq_or_lt with rfl | hpos
  · simp only [neg_zero, mittagLeffler_zero, add_zero, one_pow, div_one]
    exact le_trans (by linarith) (le_max_right C₀ (|(Real.Gamma α)⁻¹| + 1))
  · have harg : |(((-ξ : ℝ) : ℂ)).arg| = π := by
      rw [Complex.arg_ofReal_of_neg (neg_lt_zero.mpr hpos), abs_of_pos Real.pi_pos]
    have hge : r ≤ |(((-ξ : ℝ) : ℂ)).arg| := by
      rw [harg]; exact (lt_of_lt_of_le hr₂ (min_le_left _ _)).le
    have hnorm := hbd ((-ξ : ℝ) : ℂ) hge
    have hml : ‖Complex.mittagLeffler (α : ℂ) (α : ℂ) ((-ξ : ℝ) : ℂ)‖ =
        |mittagLeffler α α (-ξ)| := by
      rw [← Complex.ofReal_mittagLeffler, Complex.norm_real, Real.norm_eq_abs]
    have hξn : ‖((-ξ : ℝ) : ℂ)‖ = ξ := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos hpos]
    rw [hml, hξn] at hnorm
    exact hnorm.trans (div_le_div_of_nonneg_right (le_max_left _ _) (by positivity))

end Real
