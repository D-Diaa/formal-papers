module

public import PaperLib.Analysis.SpecialFunctions.BetaConvolution.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.MeasureTheory.Integral.Pi

/-!
# Moving-Average Power Kernels: `L²` Theory, Contraction, and Covariance

This module establishes the square-integrability, $(r+1)$-fold contraction formula, sharpness, and
exact $L^2(\mathbb{R}^q)$ inner product of the multivariate moving-average power kernel
`Real.movingAvgPowerKernel`:

1. **Power-singular 2D integrability**: boundedness and integrability of
   $|u_1 - u_2|^\gamma \prod_{\ell=1}^k (u_1 - y_{1,\ell})_+^a (u_2 - y_{2,\ell})_+^a$ on
   bounded rectangles for injective $y_1, y_2$, $-1 < a < -1/2$, and $-1 < (r + 1 + k)(2a + 1)$.
2. **$L^2(\mathbb{R}^q)$ membership and exponent sharpness**: `Real.movingAvgPowerKernel q a t`
   lies in $L^2(\mathbb{R}^q)$ whenever $-1 < a < -1/2$ and $-1 < q(2a + 1)$, and fails to lie in
   $L^2(\mathbb{R}^2)$ at the boundary $q = 2, a = -3/4$.
3. **Contraction and exact $L^2$ inner product**: Tonelli reduction of the $(r+1)$-fold inner
   product over $\mathbb{R}^{r+1}$ to the Beta factor $B(-1 - 2a, a + 1)^{r+1}$ times the
   2D power-kernel integral, and exact evaluation of
   $\langle K_{q,a}(t_1, \cdot), K_{q,a}(t_2, \cdot) \rangle_{L^2(\mathbb{R}^q)}$
   for all $t_1, t_2 \in \mathbb{R}$.

## Main declarations

* `Real.movingAvgPowerKernel_memLp`, `Real.integrable_movingAvgPowerKernel_sq`:
  $L^2(\mathbb{R}^q)$ membership for $-1 < a < -1/2$ and $-1 < q(2a + 1)$.
* `Real.not_memLp_movingAvgPowerKernel_two`: sharpness witness at $q = 2, a = -3/4, t = 1$.
* `Real.integrable_movingAvgPowerKernel_mul_append`,
  `Real.integral_movingAvgPowerKernel_mul_append`,
  `Real.ae_integral_movingAvgPowerKernel_mul_append`: $(r+1)$-fold kernel contraction formula.
* `Real.integral_abs_sub_rpow_eq`, `Real.integral_movingAvgPowerKernel_mul`,
  `Real.integral_movingAvgPowerKernel_sq_one_pos`: exact 2D power-kernel evaluation, $L^2$ inner
  product formula, and positivity witness.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal Interval

namespace Real

/-! ### 2D integrability of power-singular kernels -/

private lemma integrableOn_abs_rpow_sub_Icc {γ A B : ℝ} (hγ : -1 < γ) (hAB : A ≤ B) (c : ℝ) :
    IntegrableOn (fun x : ℝ ↦ |x - c| ^ γ) (Icc A B) := by
  have hpos : ∀ t : ℝ, IntervalIntegrable (fun w : ℝ ↦ |w| ^ γ) volume 0 t := fun t ↦ by
    rcases le_total 0 t with ht | ht
    · exact (intervalIntegral.intervalIntegrable_rpow' hγ).congr_uIoo fun w hw ↦ by
        rw [uIoo_of_le ht] at hw; rw [abs_of_pos hw.1]
    · rw [IntervalIntegrable.iff_comp_neg, neg_zero]
      exact (intervalIntegral.intervalIntegrable_rpow' hγ).congr_uIoo fun w hw ↦ by
        rw [uIoo_of_le (by linarith)] at hw; rw [abs_neg, abs_of_pos hw.1]
  have hII : IntervalIntegrable (fun x : ℝ ↦ |x - c| ^ γ) volume A B := by
    simpa [sub_add_cancel] using ((hpos (A - c)).symm.trans (hpos (B - c))).comp_sub_right c
  rw [IntegrableOn, ← Measure.restrict_congr_set Ioc_ae_eq_Icc]
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hAB).1 hII

private lemma lintegral_abs_sub_rpow_Icc_le {γ A B : ℝ} (hγ : -1 < γ) (hAB : A ≤ B)
    {u₁ : ℝ} (hu₁ : u₁ ∈ Icc A B) :
    ∫⁻ u₂ in Icc A B, ENNReal.ofReal (|u₁ - u₂| ^ γ) ≤
      ENNReal.ofReal (2 * ((B - A) ^ (γ + 1) / (γ + 1))) := by
  set L : ℝ := B - A
  have hL : 0 ≤ L := sub_nonneg.mpr hAB
  have hγ1 : 0 < γ + 1 := by linarith
  have hsub : Icc A B ⊆ Icc (u₁ - L) (u₁ + L) := fun u₂ hu₂ ↦
    ⟨by linarith [hu₁.2, hu₂.1], by linarith [hu₁.1, hu₂.2]⟩
  have hshift : ∫⁻ u₂ in Icc (u₁ - L) (u₁ + L), ENNReal.ofReal (|u₁ - u₂| ^ γ) =
      ∫⁻ w in Icc (-L) L, ENNReal.ofReal (|w| ^ γ) := by
    have hpre : (fun u₂ : ℝ ↦ u₂ - u₁) ⁻¹' Icc (-L) L = Icc (u₁ - L) (u₁ + L) := by
      ext u₂; simp only [mem_preimage, mem_Icc]
      constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
    rw [← hpre]
    calc ∫⁻ u₂ in (fun u₂ : ℝ ↦ u₂ - u₁) ⁻¹' Icc (-L) L, ENNReal.ofReal (|u₁ - u₂| ^ γ)
        = ∫⁻ u₂ in (fun u₂ : ℝ ↦ u₂ - u₁) ⁻¹' Icc (-L) L, ENNReal.ofReal (|u₂ - u₁| ^ γ) := by
          refine setLIntegral_congr_fun
            (measurableSet_Icc.preimage (measurable_id.sub_const u₁)) fun u₂ _ ↦ by
              rw [abs_sub_comm]
      _ = ∫⁻ w in Icc (-L) L, ENNReal.ofReal (|w| ^ γ) := by
          rw [← (measurePreserving_sub_right volume u₁).setLIntegral_comp_preimage_emb
            (MeasurableEquiv.subRight u₁).measurableEmbedding
            (fun w ↦ ENNReal.ofReal (|w| ^ γ)) (Icc (-L) L)]
  have hIoc : IntegrableOn (fun w : ℝ ↦ |w| ^ γ) (Ioc (-L) L) := by
    have h0 : IntegrableOn (fun w : ℝ ↦ |w - 0| ^ γ) (Icc (-L) L) :=
      integrableOn_abs_rpow_sub_Icc hγ (by linarith) 0
    rw [IntegrableOn, ← Measure.restrict_congr_set Ioc_ae_eq_Icc] at h0
    simpa [IntegrableOn, sub_zero] using h0
  have hval : ∫ w in (-L)..L, |w| ^ γ = 2 * (L ^ (γ + 1) / (γ + 1)) := by
    have hII : IntervalIntegrable (fun w : ℝ ↦ |w| ^ γ) volume (-L) L :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).2 hIoc
    have h0L : ∫ w in (0 : ℝ)..L, |w| ^ γ = L ^ (γ + 1) / (γ + 1) := by
      calc ∫ w in (0 : ℝ)..L, |w| ^ γ
          = ∫ w in (0 : ℝ)..L, w ^ γ := intervalIntegral.integral_congr_ae
              (Eventually.of_forall fun w hw ↦ by rw [uIoc_of_le hL] at hw; rw [abs_of_pos hw.1])
        _ = (L ^ (γ + 1) - (0 : ℝ) ^ (γ + 1)) / (γ + 1) := integral_rpow (Or.inl hγ)
        _ = L ^ (γ + 1) / (γ + 1) := by rw [zero_rpow hγ1.ne', sub_zero]
    have hL0 : ∫ w in (-L)..0, |w| ^ γ = L ^ (γ + 1) / (γ + 1) := by
      have hcomp := intervalIntegral.integral_comp_neg (a := 0) (b := L) (fun w : ℝ ↦ |w| ^ γ)
      simp only [neg_zero, abs_neg] at hcomp; rw [← hcomp, h0L]
    have hmem0 : (0 : ℝ) ∈ [[-L, L]] := Set.mem_uIcc.2 (Or.inl ⟨by linarith, hL⟩)
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hII.mono_set (uIcc_subset_uIcc left_mem_uIcc hmem0))
      (hII.mono_set (uIcc_subset_uIcc hmem0 right_mem_uIcc)), hL0, h0L, two_mul]
  refine (lintegral_mono' (Measure.restrict_mono hsub le_rfl) le_rfl).trans ?_
  rw [hshift, setLIntegral_congr Ioc_ae_eq_Icc.symm,
    ← ofReal_integral_eq_lintegral_ofReal hIoc
      (Eventually.of_forall fun _ ↦ rpow_nonneg (abs_nonneg _) _),
    ← intervalIntegral.integral_of_le (by linarith), hval]

private lemma integrableOn_abs_sub_rpow_mul_abs_sub_left {γ a A B : ℝ} (hγ : -1 < γ)
    (ha : -1 < a) (hAB : A ≤ B) (c : ℝ) :
    IntegrableOn (fun p : ℝ × ℝ ↦ |p.1 - p.2| ^ γ * |p.1 - c| ^ a) (Icc A B ×ˢ Icc A B) := by
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
  have hmeas : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ |p.1 - p.2| ^ γ * |p.1 - c| ^ a)
      ((volume.restrict (Icc A B)).prod (volume.restrict (Icc A B))) :=
    (((continuous_abs.measurable.comp (measurable_fst.sub measurable_snd)).pow_const γ).mul
      ((continuous_abs.measurable.comp
        (measurable_fst.sub measurable_const)).pow_const a)).aestronglyMeasurable
  rw [integrable_prod_iff hmeas]
  set M : ℝ := 2 * ((B - A) ^ (γ + 1) / (γ + 1))
  have hMnn : 0 ≤ M := by
    have hBA : 0 ≤ B - A := sub_nonneg.mpr hAB
    have hγ1 : 0 < γ + 1 := by linarith
    dsimp [M]; positivity
  have hslice_le : ∀ u₁ ∈ Icc A B,
      ∫⁻ u₂ in Icc A B, ENNReal.ofReal ‖|u₁ - u₂| ^ γ * |u₁ - c| ^ a‖ ≤
        ENNReal.ofReal (M * |u₁ - c| ^ a) := fun u₁ hu₁ ↦ by
    have hconst_nn : 0 ≤ |u₁ - c| ^ a := rpow_nonneg (abs_nonneg _) _
    have hle := lintegral_abs_sub_rpow_Icc_le hγ hAB hu₁
    calc ∫⁻ u₂ in Icc A B, ENNReal.ofReal ‖|u₁ - u₂| ^ γ * |u₁ - c| ^ a‖
        = ∫⁻ u₂ in Icc A B, ENNReal.ofReal (|u₁ - u₂| ^ γ) * ENNReal.ofReal (|u₁ - c| ^ a) := by
          refine setLIntegral_congr_fun measurableSet_Icc fun u₂ _ ↦ ?_
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (rpow_nonneg (abs_nonneg _) _) hconst_nn),
            ENNReal.ofReal_mul (rpow_nonneg (abs_nonneg _) _)]
      _ = (∫⁻ u₂ in Icc A B, ENNReal.ofReal (|u₁ - u₂| ^ γ)) * ENNReal.ofReal (|u₁ - c| ^ a) :=
          lintegral_mul_const _ (ENNReal.measurable_ofReal.comp
            ((continuous_abs.measurable.comp (measurable_const.sub measurable_id)).pow_const γ))
      _ ≤ ENNReal.ofReal M * ENNReal.ofReal (|u₁ - c| ^ a) :=
          mul_le_mul_of_nonneg_right hle (by positivity)
      _ = ENNReal.ofReal (M * |u₁ - c| ^ a) := (ENNReal.ofReal_mul hMnn).symm
  have hslice : ∀ u₁ ∈ Icc A B,
      IntegrableOn (fun u₂ : ℝ ↦ |u₁ - u₂| ^ γ * |u₁ - c| ^ a) (Icc A B) := fun u₁ hu₁ ↦ by
    refine ⟨(((continuous_abs.measurable.comp
      (measurable_const.sub measurable_id)).pow_const γ).mul_const _).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    refine lt_of_le_of_lt ?_ ((hslice_le u₁ hu₁).trans_lt ENNReal.ofReal_lt_top)
    exact setLIntegral_mono_ae' measurableSet_Icc (Eventually.of_forall fun u₂ _ ↦ by
      rw [Real.eNorm_eq_ofReal_abs, Real.norm_eq_abs])
  refine ⟨ae_restrict_mem measurableSet_Icc |>.mono fun u₁ hu₁ ↦ hslice u₁ hu₁, ?_⟩
  refine ((integrableOn_abs_rpow_sub_Icc ha hAB c).const_mul M).mono'
    (hmeas.norm.integral_prod_right') ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with u₁ hu₁
  have hnn : 0 ≤ ∫ u₂ in Icc A B, ‖|u₁ - u₂| ^ γ * |u₁ - c| ^ a‖ :=
    setIntegral_nonneg measurableSet_Icc fun _ _ ↦ norm_nonneg _
  rw [Real.norm_eq_abs, abs_of_nonneg hnn]
  have hof : ENNReal.ofReal (∫ u₂ in Icc A B, ‖|u₁ - u₂| ^ γ * |u₁ - c| ^ a‖) ≤
      ENNReal.ofReal (M * |u₁ - c| ^ a) := by
    rw [ofReal_integral_eq_lintegral_ofReal (hslice u₁ hu₁).norm
      (Eventually.of_forall fun _ ↦ norm_nonneg _)]
    exact hslice_le u₁ hu₁
  exact (ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg hMnn (rpow_nonneg (abs_nonneg _) _))).1 hof

private lemma integrableOn_abs_sub_rpow_mul_abs_sub_right {γ a A B : ℝ} (hγ : -1 < γ)
    (ha : -1 < a) (hAB : A ≤ B) (c : ℝ) :
    IntegrableOn (fun p : ℝ × ℝ ↦ |p.1 - p.2| ^ γ * |p.2 - c| ^ a) (Icc A B ×ˢ Icc A B) := by
  have hleft := integrableOn_abs_sub_rpow_mul_abs_sub_left hγ ha hAB c
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hleft ⊢
  refine (Measure.measurePreserving_swap.integrable_comp_of_integrable hleft).congr
    (Eventually.of_forall fun p ↦ ?_)
  dsimp only [Function.comp_def, Prod.swap]
  rw [abs_sub_comm p.2 p.1]

private lemma integrableOn_abs_sub_rpow_mul_abs_sub_mul_abs_sub_of_eq {γ a R : ℝ} (ha : -1 < a)
    (ha0 : a < 0) (hγ : -1 < γ) (hγ0 : γ < 0) (h2 : -1 < γ + 2 * a + 1) :
    IntegrableOn (fun p : ℝ × ℝ ↦ |p.1 - p.2| ^ γ * |p.1| ^ a * |p.2| ^ a)
      (Ioo (-R) R ×ˢ Ioo (-R) R) := by
  let f : ℝ × ℝ → ℝ := fun p ↦ |p.1 - p.2| ^ γ * |p.1| ^ a * |p.2| ^ a
  have hf_meas : Measurable f :=
    (((continuous_abs.measurable.comp (measurable_fst.sub measurable_snd)).pow_const γ).mul
      ((continuous_abs.measurable.comp measurable_fst).pow_const a)).mul
      ((continuous_abs.measurable.comp measurable_snd).pow_const a)
  have hS_opp : IntegrableOn f ((Ioo (-R) R ×ˢ Ioo (-R) R) ∩ {p | p.1 * p.2 ≤ 0}) := by
    have h1d : IntegrableOn (fun x : ℝ ↦ |x| ^ (a + γ / 2)) (Ioo (-R) R) := by
      rcases le_or_gt R 0 with hR0 | hR0
      · rw [Ioo_eq_empty (by linarith)]; exact integrableOn_empty
      · exact ((integrableOn_abs_rpow_sub_Icc (γ := a + γ / 2)
          (by linarith) (by linarith : -R ≤ R) 0).mono_set Ioo_subset_Icc_self).congr_fun
            (fun x _ ↦ by dsimp only; rw [sub_zero]) measurableSet_Ioo
    have hprod : IntegrableOn (fun p : ℝ × ℝ ↦ |p.1| ^ (a + γ / 2) * |p.2| ^ (a + γ / 2))
        (Ioo (-R) R ×ˢ Ioo (-R) R) := by
      rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
      exact h1d.mul_prod h1d
    refine (hprod.mono_set inter_subset_left).mono' hf_meas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem ((measurableSet_Ioo.prod measurableSet_Ioo).inter
      (measurableSet_le (measurable_fst.mul measurable_snd) measurable_const))] with p hp
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    rcases eq_or_ne p.1 0 with h0 | hp1
    · simp [f, h0, zero_rpow ha0.ne, zero_rpow (by linarith : a + γ / 2 ≠ 0)]
    rcases eq_or_ne p.2 0 with h0 | hp2
    · simp [f, h0, zero_rpow ha0.ne, zero_rpow (by linarith : a + γ / 2 ≠ 0)]
    have h1pos : 0 < |p.1| := abs_pos.mpr hp1
    have h2pos : 0 < |p.2| := abs_pos.mpr hp2
    have hmul_le : p.1 * p.2 ≤ 0 := hp.2
    have hsum : |p.1 - p.2| = |p.1| + |p.2| := by
      rcases lt_or_gt_of_ne hp1 with h1 | h1 <;> rcases lt_or_gt_of_ne hp2 with h2' | h2'
      · exfalso; linarith [mul_pos_of_neg_of_neg h1 h2', hmul_le]
      · rw [abs_of_neg (sub_neg.mpr (lt_trans h1 h2')), abs_of_neg h1, abs_of_pos h2']; ring
      · rw [abs_of_pos (sub_pos.mpr (lt_trans h2' h1)), abs_of_pos h1, abs_of_neg h2']; ring
      · exfalso; linarith [mul_pos h1 h2', hmul_le]
    have hsqrt_le : √(|p.1| * |p.2|) ≤ |p.1 - p.2| := by
      rw [hsum, sqrt_le_iff]
      exact ⟨by positivity, by nlinarith [sq_nonneg (|p.1| - |p.2|)]⟩
    have hγ_le :=
      rpow_le_rpow_of_nonpos (sqrt_pos.mpr (mul_pos h1pos h2pos)) hsqrt_le hγ0.le
    rw [sqrt_eq_rpow, ← rpow_mul (mul_nonneg h1pos.le h2pos.le), mul_rpow h1pos.le h2pos.le,
      one_div] at hγ_le
    rw [show (2⁻¹ * γ) = γ / 2 by ring] at hγ_le
    calc f p = |p.1 - p.2| ^ γ * (|p.1| ^ a * |p.2| ^ a) := by dsimp [f]; ring
      _ ≤ (|p.1| ^ (γ / 2) * |p.2| ^ (γ / 2)) * (|p.1| ^ a * |p.2| ^ a) :=
          mul_le_mul_of_nonneg_right hγ_le (by positivity)
      _ = (|p.1| ^ a * |p.1| ^ (γ / 2)) * (|p.2| ^ a * |p.2| ^ (γ / 2)) := by ring
      _ = |p.1| ^ (a + γ / 2) * |p.2| ^ (a + γ / 2) := by
          rw [← rpow_add h1pos, ← rpow_add h2pos]
  have hS_pos_lt : IntegrableOn f ((Ioo 0 R ×ˢ Ioo 0 R) ∩ {p | p.2 < p.1}) := by
    refine ⟨hf_meas.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    let C := ProbabilityTheory.beta (a + 1) (γ + 1)
    have hCnn : 0 ≤ C := (ProbabilityTheory.beta_pos (by linarith) (by linarith)).le
    have h1d_x : IntegrableOn (fun x : ℝ ↦ C * x ^ (γ + 2 * a + 1)) (Ioo 0 R) := by
      rcases le_or_gt R 0 with hR0 | hR0
      · rw [Ioo_eq_empty_of_le hR0]; exact integrableOn_empty
      · exact ((intervalIntegrable_iff_integrableOn_Ioo_of_le hR0.le).1
          (intervalIntegral.intervalIntegrable_rpow' h2)).const_mul C
    have hS_meas : MeasurableSet ((Ioo 0 R ×ˢ Ioo 0 R) ∩ {p : ℝ × ℝ | p.2 < p.1}) :=
      (measurableSet_Ioo.prod measurableSet_Ioo).inter
        (measurableSet_lt measurable_snd measurable_fst)
    have hle_prod : ∫⁻ p in (Ioo 0 R ×ˢ Ioo 0 R) ∩ {p | p.2 < p.1}, ‖f p‖ₑ ≤
        ∫⁻ x in Ioo 0 R, ∫⁻ y in Ioo 0 x, ENNReal.ofReal ((x - y) ^ γ * x ^ a * y ^ a) := by
      rw [← lintegral_indicator hS_meas, Measure.volume_eq_prod,
        lintegral_prod _ (Measurable.indicator hf_meas.eNorm hS_meas).aemeasurable,
        ← lintegral_indicator measurableSet_Ioo]
      refine le_of_eq (lintegral_congr fun x ↦ ?_)
      by_cases hx : x ∈ Ioo 0 R
      · rw [indicator_of_mem hx, ← lintegral_indicator measurableSet_Ioo]
        refine lintegral_congr fun y ↦ ?_
        by_cases hy : y ∈ Ioo 0 x
        · have hmem : (x, y) ∈ (Ioo 0 R ×ˢ Ioo 0 R) ∩ {p : ℝ × ℝ | p.2 < p.1} :=
            ⟨⟨hx, ⟨hy.1, hy.2.trans hx.2⟩⟩, hy.2⟩
          rw [indicator_of_mem hmem, indicator_of_mem hy,
            Real.eNorm_eq_ofReal_abs, abs_of_nonneg (by positivity)]
          dsimp [f]; rw [abs_of_pos (sub_pos.mpr hy.2), abs_of_pos hx.1, abs_of_pos hy.1]
        · have hnot : (x, y) ∉ (Ioo 0 R ×ˢ Ioo 0 R) ∩ {p : ℝ × ℝ | p.2 < p.1} :=
            fun hmem ↦ hy ⟨hmem.1.2.1, hmem.2⟩
          rw [indicator_of_notMem hy, indicator_of_notMem hnot]
      · rw [indicator_of_notMem hx]
        refine (lintegral_congr fun y ↦ ?_).trans lintegral_zero
        have hnot : (x, y) ∉ (Ioo 0 R ×ˢ Ioo 0 R) ∩ {p : ℝ × ℝ | p.2 < p.1} :=
          fun hmem ↦ hx hmem.1.1
        exact indicator_of_notMem hnot _
    have hlin : ∫⁻ p in (Ioo 0 R ×ˢ Ioo 0 R) ∩ {p | p.2 < p.1}, ‖f p‖ₑ ≤
        ∫⁻ x in Ioo 0 R, ENNReal.ofReal (C * x ^ (γ + 2 * a + 1)) := by
      refine hle_prod.trans (setLIntegral_mono_ae' measurableSet_Ioo
        (Eventually.of_forall fun x hx ↦ ?_))
      have hx0 : 0 < x := hx.1
      have hbeta : IntervalIntegrable (fun θ : ℝ ↦ θ ^ a * (1 - θ) ^ γ) volume 0 1 := by
        simpa only [add_sub_cancel_right] using
          TauCeti.intervalIntegrable_rpow_mul_one_sub_rpow (a := a + 1) (b := γ + 1)
            (by linarith) (by linarith) (u := 0) (v := 1) (by simp) (by simp)
      have hbeta_val : ∫ θ in (0 : ℝ)..1, θ ^ a * (1 - θ) ^ γ = C := by
        simpa only [add_sub_cancel_right] using
          TauCeti.integral_rpow_mul_one_sub_rpow (a := a + 1) (b := γ + 1)
            (by linarith) (by linarith)
      have hscaled_int :
          IntervalIntegrable (fun y : ℝ ↦ (y / x) ^ a * (1 - y / x) ^ γ) volume 0 x := by
        simpa [div_eq_mul_inv, hx0.ne'] using hbeta.comp_mul_right (c := x⁻¹)
      have hrewrite : ∀ y ∈ Ioo 0 x,
          (x - y) ^ γ * x ^ a * y ^ a = x ^ (γ + 2 * a) * ((y / x) ^ a * (1 - y / x) ^ γ) := by
        intro y hy
        have hone : 1 - y / x = (x - y) / x := by field_simp [hx0.ne']
        rw [hone, div_rpow hy.1.le hx0.le, div_rpow (sub_pos.mpr hy.2).le hx0.le]
        have hpow_x : x ^ (γ + 2 * a) * ((x ^ a)⁻¹ * (x ^ γ)⁻¹) = x ^ a := by
          rw [← rpow_neg hx0.le, ← rpow_neg hx0.le, ← rpow_add hx0, ← rpow_add hx0]
          congr 1; ring
        calc (x - y) ^ γ * x ^ a * y ^ a
            = (x ^ (γ + 2 * a) * ((x ^ a)⁻¹ * (x ^ γ)⁻¹)) * ((x - y) ^ γ * y ^ a) := by
              rw [hpow_x]; ring
          _ = x ^ (γ + 2 * a) * (y ^ a / x ^ a * ((x - y) ^ γ / x ^ γ)) := by
              rw [div_eq_mul_inv, div_eq_mul_inv]; ring
      have hy_int : IntervalIntegrable (fun y : ℝ ↦ (x - y) ^ γ * x ^ a * y ^ a) volume 0 x :=
        (hscaled_int.const_mul (x ^ (γ + 2 * a))).congr_uIoo fun y hy ↦
          (hrewrite y (by simpa [uIoo_of_le hx0.le] using hy)).symm
      have hy_val :
          ∫ y in (0 : ℝ)..x, (x - y) ^ γ * x ^ a * y ^ a = C * x ^ (γ + 2 * a + 1) := by
        have h1 : ∫ y in (0 : ℝ)..x, (x - y) ^ γ * x ^ a * y ^ a =
            x ^ (γ + 2 * a) * ∫ y in (0 : ℝ)..x, (y / x) ^ a * (1 - y / x) ^ γ := by
          rw [← intervalIntegral.integral_const_mul]
          refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun y hy ↦ ?_)
          rw [uIoc_of_le hx0.le] at hy
          rcases eq_or_lt_of_le hy.2 with rfl | hyx
          · simp [sub_self, div_self hx0.ne', zero_rpow hγ0.ne]
          · exact hrewrite y ⟨hy.1, hyx⟩
        have hcomp := intervalIntegral.integral_comp_mul_right
          (fun θ : ℝ ↦ θ ^ a * (1 - θ) ^ γ) (inv_ne_zero hx0.ne') (a := 0) (b := x)
        simp only [zero_div, div_self hx0.ne', ← div_eq_mul_inv, smul_eq_mul, inv_inv] at hcomp
        rw [h1, hcomp, hbeta_val, ← mul_assoc, ← rpow_add_one hx0.ne']
        ring_nf
      have hy_Ioo : IntegrableOn (fun y : ℝ ↦ (x - y) ^ γ * x ^ a * y ^ a) (Ioo 0 x) :=
        (intervalIntegrable_iff_integrableOn_Ioo_of_le hx0.le).1 hy_int
      have hy_nn : ∀ᵐ y ∂(volume.restrict (Ioo 0 x)),
          0 ≤ (x - y) ^ γ * x ^ a * y ^ a :=
        (ae_restrict_mem measurableSet_Ioo).mono fun y hy ↦
          mul_nonneg (mul_nonneg (rpow_nonneg (sub_pos.mpr hy.2).le _) (rpow_nonneg hx0.le _))
            (rpow_nonneg hy.1.le _)
      rw [← ofReal_integral_eq_lintegral_ofReal hy_Ioo hy_nn,
        setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hx0.le, hy_val]
    refine lt_of_le_of_lt hlin ?_
    have hx_nn : ∀ᵐ x ∂(volume.restrict (Ioo 0 R)), 0 ≤ C * x ^ (γ + 2 * a + 1) :=
      (ae_restrict_mem measurableSet_Ioo).mono fun x hx ↦
        mul_nonneg hCnn (rpow_nonneg hx.1.le _)
    rw [← ofReal_integral_eq_lintegral_ofReal h1d_x hx_nn]
    exact ENNReal.ofReal_lt_top
  have hS_pos : IntegrableOn f (Ioo 0 R ×ˢ Ioo 0 R) := by
    have hS_pos_gt : IntegrableOn f ((Ioo 0 R ×ˢ Ioo 0 R) ∩ {p | p.1 < p.2}) := by
      have hsub_eq : (fun p : ℝ × ℝ ↦ Prod.swap p) ⁻¹'
          ((Ioo 0 R ×ˢ Ioo 0 R) ∩ {p | p.2 < p.1}) =
          ((Ioo 0 R ×ˢ Ioo 0 R) ∩ {p | p.1 < p.2}) := by ext p; simp [and_comm, and_left_comm]
      rw [IntegrableOn, Measure.volume_eq_prod] at hS_pos_lt ⊢
      have hcomp := (Measure.measurePreserving_swap.integrableOn_comp_preimage
        MeasurableEquiv.prodComm.measurableEmbedding).2 hS_pos_lt
      rw [hsub_eq] at hcomp
      refine hcomp.congr_fun (fun p _ ↦ ?_) ((measurableSet_Ioo.prod measurableSet_Ioo).inter
        (measurableSet_lt measurable_fst measurable_snd))
      dsimp only [Function.comp_def, Prod.swap, f]
      rw [abs_sub_comm p.2 p.1]; ring
    have hS_diag : IntegrableOn f ((Ioo 0 R ×ˢ Ioo 0 R) ∩ {p | p.1 = p.2}) := by
      refine (integrableOn_zero.mono_set (subset_univ _)).congr_fun (fun p hp ↦ ?_)
        ((measurableSet_Ioo.prod measurableSet_Ioo).inter
          (isClosed_eq continuous_fst continuous_snd).measurableSet)
      dsimp only [f]; rw [hp.2, sub_self, abs_zero, zero_rpow hγ0.ne, zero_mul, zero_mul]
    have hunion : Ioo 0 R ×ˢ Ioo 0 R ⊆
        ((Ioo 0 R ×ˢ Ioo 0 R) ∩ {p | p.2 < p.1}) ∪ ((Ioo 0 R ×ˢ Ioo 0 R) ∩ {p | p.1 < p.2}) ∪
        ((Ioo 0 R ×ˢ Ioo 0 R) ∩ {p | p.1 = p.2}) := fun p hp ↦ by
      rcases lt_trichotomy p.2 p.1 with h1 | h1 | h1
      · exact Or.inl (Or.inl ⟨hp, h1⟩)
      · exact Or.inr ⟨hp, h1.symm⟩
      · exact Or.inl (Or.inr ⟨hp, h1⟩)
    exact ((hS_pos_lt.union hS_pos_gt).union hS_diag).mono_set hunion
  have hS_neg : IntegrableOn f (Ioo (-R) 0 ×ˢ Ioo (-R) 0) := by
    have hmp := (Measure.measurePreserving_neg (volume : Measure ℝ)).prod
      (Measure.measurePreserving_neg (volume : Measure ℝ))
    have hpre : Prod.map (Neg.neg : ℝ → ℝ) Neg.neg ⁻¹' (Ioo 0 R ×ˢ Ioo 0 R) =
        Ioo (-R) 0 ×ˢ Ioo (-R) 0 := by
      ext ⟨a, b⟩; simp only [mem_preimage, Prod.map_apply, mem_prod, mem_Ioo]
      constructor <;> rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ <;>
        exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    rw [IntegrableOn, Measure.volume_eq_prod] at hS_pos ⊢
    have hcomp := (hmp.integrableOn_comp_preimage
      ((MeasurableEquiv.neg ℝ).prodCongr (MeasurableEquiv.neg ℝ)).measurableEmbedding).2 hS_pos
    rw [hpre] at hcomp
    refine hcomp.congr_fun (fun ⟨a, b⟩ _ ↦ ?_) (measurableSet_Ioo.prod measurableSet_Ioo)
    dsimp only [Function.comp_def, Prod.map_apply, f]
    rw [show -a - -b = -(a - b) by ring, abs_neg, abs_neg, abs_neg]
  have hcover : Ioo (-R) R ×ˢ Ioo (-R) R ⊆
      ((Ioo (-R) R ×ˢ Ioo (-R) R) ∩ {p | p.1 * p.2 ≤ 0}) ∪
      (Ioo 0 R ×ˢ Ioo 0 R) ∪ (Ioo (-R) 0 ×ˢ Ioo (-R) 0) := fun p hp ↦ by
    by_cases hmul : p.1 * p.2 ≤ 0
    · exact Or.inl (Or.inl ⟨hp, hmul⟩)
    · have hmul_pos : 0 < p.1 * p.2 := lt_of_not_ge hmul
      rcases lt_trichotomy p.1 0 with h1 | h1 | h1
      · exact Or.inr ⟨⟨hp.1.1, h1⟩, ⟨hp.2.1, by nlinarith⟩⟩
      · exfalso; simp [h1] at hmul_pos
      · exact Or.inl (Or.inr ⟨⟨h1, hp.1.2⟩, ⟨by nlinarith, hp.2.2⟩⟩)
  exact ((hS_opp.union hS_pos).union hS_neg).mono_set hcover

private lemma integrableOn_abs_sub_rpow_mul_abs_sub_mul_abs_sub {γ a A B : ℝ} (ha : -1 < a)
    (ha0 : a < 0) (hγ : -1 < γ) (hγ0 : γ < 0) (h2 : -1 < γ + 2 * a + 1) (hAB : A ≤ B)
    (c₁ c₂ : ℝ) :
    IntegrableOn (fun p : ℝ × ℝ ↦ |p.1 - p.2| ^ γ * |p.1 - c₁| ^ a * |p.2 - c₂| ^ a)
      (Icc A B ×ˢ Icc A B) := by
  by_cases hc : c₁ = c₂
  · subst hc
    set R : ℝ := max |A - c₁| |B - c₁| + 1
    have hpre : Icc A B ×ˢ Icc A B ⊆
        (fun p : ℝ × ℝ ↦ (p.1 - c₁, p.2 - c₁)) ⁻¹' (Ioo (-R) R ×ˢ Ioo (-R) R) := fun p hp ↦ by
      have hbd : ∀ x ∈ Icc A B, |x - c₁| < R := fun x hx ↦ by
        have h' : |x - c₁| ≤ max |A - c₁| |B - c₁| := by
          rw [abs_le]; constructor
          · linarith [neg_le_abs (A - c₁), le_max_left |A - c₁| |B - c₁|, hx.1]
          · linarith [le_abs_self (B - c₁), le_max_right |A - c₁| |B - c₁|, hx.2]
        linarith
      exact ⟨abs_lt.1 (hbd p.1 hp.1), abs_lt.1 (hbd p.2 hp.2)⟩
    have hmp := (measurePreserving_sub_right (volume : Measure ℝ) c₁).prod
      (measurePreserving_sub_right (volume : Measure ℝ) c₁)
    have hbase : IntegrableOn (fun p : ℝ × ℝ ↦ |p.1 - p.2| ^ γ * |p.1| ^ a * |p.2| ^ a)
        (Ioo (-R) R ×ˢ Ioo (-R) R) (volume.prod volume) := by
      rw [IntegrableOn, ← Measure.volume_eq_prod]
      exact integrableOn_abs_sub_rpow_mul_abs_sub_mul_abs_sub_of_eq ha ha0 hγ hγ0 h2 (R := R)
    rw [IntegrableOn, Measure.volume_eq_prod]
    have hcomp := (hmp.integrableOn_comp_preimage
      ((MeasurableEquiv.subRight c₁).prodCongr
        (MeasurableEquiv.subRight c₁)).measurableEmbedding).2 hbase
    refine (hcomp.mono_set hpre).congr_fun (fun p _ ↦ ?_) (measurableSet_Icc.prod measurableSet_Icc)
    dsimp only [Function.comp_def, Prod.map]
    rw [show (p.1 - c₁) - (p.2 - c₁) = p.1 - p.2 by ring]
  · set d : ℝ := |c₁ - c₂| / 3
    have hd : 0 < d := div_pos (abs_pos.mpr (sub_ne_zero.mpr hc)) (by norm_num)
    have h1 : IntegrableOn (fun p : ℝ × ℝ ↦ d ^ γ * (|p.1 - c₁| ^ a * |p.2 - c₂| ^ a))
        (Icc A B ×ˢ Icc A B) := by
      rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
      exact ((integrableOn_abs_rpow_sub_Icc ha hAB c₁).mul_prod
        (integrableOn_abs_rpow_sub_Icc ha hAB c₂)).const_mul (d ^ γ)
    have h2' := (integrableOn_abs_sub_rpow_mul_abs_sub_right hγ ha hAB c₂).const_mul (d ^ a)
    have h3 := (integrableOn_abs_sub_rpow_mul_abs_sub_left hγ ha hAB c₁).const_mul (d ^ a)
    refine ((h1.add h2').add h3).mono' ?_ (Eventually.of_forall fun p ↦ ?_)
    · exact (((continuous_abs.measurable.comp (measurable_fst.sub measurable_snd)).pow_const γ).mul
        ((continuous_abs.measurable.comp (measurable_fst.sub measurable_const)).pow_const a) |>.mul
        ((continuous_abs.measurable.comp
          (measurable_snd.sub measurable_const)).pow_const a)).aestronglyMeasurable
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have htri : 3 * d ≤ |p.1 - p.2| + |p.1 - c₁| + |p.2 - c₂| := by
      have h' : |c₁ - c₂| ≤ |p.1 - c₁| + |p.1 - p.2| + |p.2 - c₂| :=
        calc |c₁ - c₂| = |-(p.1 - c₁) + (p.1 - p.2) + (p.2 - c₂)| := by ring_nf
          _ ≤ |-(p.1 - c₁) + (p.1 - p.2)| + |p.2 - c₂| := abs_add_le _ _
          _ ≤ |p.1 - c₁| + |p.1 - p.2| + |p.2 - c₂| := by
              gcongr; exact (abs_add_le _ _).trans (by rw [abs_neg])
      linarith [show 3 * d = |c₁ - c₂| by dsimp [d]; ring]
    have ht1_nn : 0 ≤ d ^ γ * (|p.1 - c₁| ^ a * |p.2 - c₂| ^ a) := by positivity
    have ht2_nn : 0 ≤ d ^ a * (|p.1 - p.2| ^ γ * |p.2 - c₂| ^ a) := by positivity
    have ht3_nn : 0 ≤ d ^ a * (|p.1 - p.2| ^ γ * |p.1 - c₁| ^ a) := by positivity
    change |p.1 - p.2| ^ γ * |p.1 - c₁| ^ a * |p.2 - c₂| ^ a ≤
      (d ^ γ * (|p.1 - c₁| ^ a * |p.2 - c₂| ^ a) +
        d ^ a * (|p.1 - p.2| ^ γ * |p.2 - c₂| ^ a)) +
      d ^ a * (|p.1 - p.2| ^ γ * |p.1 - c₁| ^ a)
    rcases le_or_gt d |p.1 - p.2| with hd1 | hd1
    · have hle := mul_le_mul_of_nonneg_right (rpow_le_rpow_of_nonpos hd hd1 hγ0.le)
        (by positivity : 0 ≤ |p.1 - c₁| ^ a * |p.2 - c₂| ^ a)
      linarith [show |p.1 - p.2| ^ γ * |p.1 - c₁| ^ a * |p.2 - c₂| ^ a =
        |p.1 - p.2| ^ γ * (|p.1 - c₁| ^ a * |p.2 - c₂| ^ a) by ring]
    rcases le_or_gt d |p.1 - c₁| with hd2 | hd2
    · have hle := mul_le_mul_of_nonneg_right (rpow_le_rpow_of_nonpos hd hd2 ha0.le)
        (by positivity : 0 ≤ |p.1 - p.2| ^ γ * |p.2 - c₂| ^ a)
      linarith [show |p.1 - p.2| ^ γ * |p.1 - c₁| ^ a * |p.2 - c₂| ^ a =
        |p.1 - c₁| ^ a * (|p.1 - p.2| ^ γ * |p.2 - c₂| ^ a) by ring]
    · have hle := mul_le_mul_of_nonneg_right
        (rpow_le_rpow_of_nonpos hd (by linarith : d ≤ |p.2 - c₂|) ha0.le)
        (by positivity : 0 ≤ |p.1 - p.2| ^ γ * |p.1 - c₁| ^ a)
      linarith [show |p.1 - p.2| ^ γ * |p.1 - c₁| ^ a * |p.2 - c₂| ^ a =
        |p.2 - c₂| ^ a * (|p.1 - p.2| ^ γ * |p.1 - c₁| ^ a) by ring]

private lemma prod_rpowPosPart_le_const_add_sum {k : ℕ} {a : ℝ} (ha0 : a < 0) {y : Fin k → ℝ}
    (hy : Function.Injective y) :
    ∃ C₀ C₁ : ℝ, 0 ≤ C₀ ∧ 0 ≤ C₁ ∧
      ∀ u : ℝ, (∏ l : Fin k, rpowPosPart (u - y l) a) ≤ C₀ + C₁ * ∑ l : Fin k, |u - y l| ^ a := by
  let S : Finset (Fin k × Fin k) := Finset.univ.filter fun p ↦ p.1 ≠ p.2
  let δ : ℝ := if h : S.Nonempty then (S.inf' h fun p ↦ |y p.1 - y p.2|) / 2 else 1
  have hδ : 0 < δ := by
    dsimp [δ]; split_ifs with h
    · exact half_pos ((Finset.lt_inf'_iff h).2 fun p hp ↦
        abs_pos.mpr (sub_ne_zero.mpr (hy.ne (Finset.mem_filter.1 hp).2)))
    · exact zero_lt_one
  have hδ_le : ∀ l₁ l₂ : Fin k, l₁ ≠ l₂ → 2 * δ ≤ |y l₁ - y l₂| := fun l₁ l₂ hne ↦ by
    have hmem : (l₁, l₂) ∈ S := Finset.mem_filter.2 ⟨Finset.mem_univ _, hne⟩
    have hS : S.Nonempty := ⟨(l₁, l₂), hmem⟩
    dsimp [δ]; rw [dite_eq_left_of_eq_true (eq_true hS)]
    linarith [Finset.inf'_le (fun p : Fin k × Fin k ↦ |y p.1 - y p.2|) hmem]
  refine ⟨(δ ^ a) ^ k, (δ ^ a) ^ (k - 1), by positivity, by positivity, fun u ↦ ?_⟩
  by_cases hnear : ∃ l₁ : Fin k, |u - y l₁| < δ
  · obtain ⟨l₁, hl₁⟩ := hnear
    have hrest : ∏ l ∈ Finset.univ.erase l₁, rpowPosPart (u - y l) a ≤ (δ ^ a) ^ (k - 1) := by
      have hcard : (Finset.univ.erase l₁).card = k - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ l₁), Finset.card_fin]
      rw [← hcard, ← Finset.prod_const]
      refine Finset.prod_le_prod₀ (fun _ _ ↦ rpowPosPart_nonneg _ _) fun l hl ↦ ?_
      have h2δ := hδ_le l l₁ (Finset.ne_of_mem_erase hl)
      have htri : |y l - y l₁| ≤ |u - y l| + |u - y l₁| :=
        calc |y l - y l₁| = |(u - y l₁) - (u - y l)| := by ring_nf
          _ ≤ |u - y l₁| + |u - y l| := abs_sub _ _
          _ = |u - y l| + |u - y l₁| := add_comm _ _
      exact (rpowPosPart_le_abs_rpow _ _).trans
        (rpow_le_rpow_of_nonpos hδ (by linarith) ha0.le)
    have hmul : ∏ l : Fin k, rpowPosPart (u - y l) a ≤ (δ ^ a) ^ (k - 1) * |u - y l₁| ^ a := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ l₁),
        mul_comm ((δ ^ a) ^ (k - 1))]
      exact mul_le_mul (rpowPosPart_le_abs_rpow _ _) hrest
        (Finset.prod_nonneg fun _ _ ↦ rpowPosPart_nonneg _ _) (rpow_nonneg (abs_nonneg _) _)
    have hsum : |u - y l₁| ^ a ≤ ∑ l : Fin k, |u - y l| ^ a :=
      Finset.single_le_sum (fun (l : Fin k) _ ↦ rpow_nonneg (abs_nonneg (u - y l)) a)
        (Finset.mem_univ l₁)
    linarith [mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ (δ ^ a) ^ (k - 1)),
      show (0 : ℝ) ≤ (δ ^ a) ^ k by positivity]
  · push Not at hnear
    have hprod : ∏ l : Fin k, rpowPosPart (u - y l) a ≤ (δ ^ a) ^ k := by
      calc ∏ l : Fin k, rpowPosPart (u - y l) a
          ≤ ∏ _l : Fin k, δ ^ a :=
            Finset.prod_le_prod₀ (fun _ _ ↦ rpowPosPart_nonneg _ _) fun l _ ↦
              (rpowPosPart_le_abs_rpow _ _).trans
                (rpow_le_rpow_of_nonpos hδ (hnear l) ha0.le)
        _ = (δ ^ a) ^ k := by simp
    have hsum_nn : 0 ≤ (δ ^ a) ^ (k - 1) * ∑ l : Fin k, |u - y l| ^ a :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ rpow_nonneg (abs_nonneg _) _)
    linarith

private lemma integrableOn_abs_sub_rpow_mul_rpowPosPart_prod {r k : ℕ} {a : ℝ} (ha : -1 < a)
    (ha2 : a < -1 / 2) (hqa : -1 < ((r + 1 + k : ℕ) : ℝ) * (2 * a + 1)) {y₁ y₂ : Fin k → ℝ}
    (hy₁ : Function.Injective y₁) (hy₂ : Function.Injective y₂) (t₁ t₂ : ℝ) :
    IntegrableOn
      (fun p : ℝ × ℝ ↦
        |p.1 - p.2| ^ ((2 * a + 1) * (r + 1 : ℕ)) *
          (∏ l : Fin k, rpowPosPart (p.1 - y₁ l) a) *
          (∏ l : Fin k, rpowPosPart (p.2 - y₂ l) a))
      (uIoc 0 t₁ ×ˢ uIoc 0 t₂) := by
  set γ : ℝ := (2 * a + 1) * (r + 1 : ℕ)
  have h2a1 : 2 * a + 1 < 0 := by linarith
  have ha0 : a < 0 := by linarith
  have hγ0 : γ < 0 := mul_neg_of_neg_of_pos h2a1 (by positivity)
  have hγ : -1 < γ := by
    have hle : ((r + 1 + k : ℕ) : ℝ) ≥ (r + 1 : ℕ) := by exact_mod_cast Nat.le_add_right _ _
    linarith [mul_le_mul_of_nonpos_right hle h2a1.le, show γ = (r + 1 : ℕ) * (2 * a + 1) by
      dsimp [γ]; ring]
  set A : ℝ := min (min 0 t₁) t₂
  set B : ℝ := max (max 0 t₁) t₂
  have hAB : A ≤ B :=
    (min_le_left _ _).trans ((min_le_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _)))
  have hsub_prod : uIoc 0 t₁ ×ˢ uIoc 0 t₂ ⊆ Icc A B ×ˢ Icc A B := Set.prod_mono
    (Ioc_subset_Icc_self.trans (Icc_subset_Icc (min_le_left _ _) (le_max_left _ _)))
    (Ioc_subset_Icc_self.trans (Icc_subset_Icc
      (min_le_min (min_le_left _ _) le_rfl) (max_le_max (le_max_left _ _) le_rfl)))
  refine IntegrableOn.mono_set ?_ hsub_prod
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have h0 := integrableOn_abs_sub_rpow_mul_abs_sub_left (a := (0 : ℝ)) hγ (by norm_num) hAB 0
    refine h0.congr_fun (fun p _ ↦ ?_) (measurableSet_Icc.prod measurableSet_Icc)
    simp [rpow_zero]
  · have h2 : -1 < γ + 2 * a + 1 := by
      have hle : ((r + 1 + k : ℕ) : ℝ) ≥ ((r + 2 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : r + 2 ≤ r + 1 + k)
      have hmul := mul_le_mul_of_nonpos_right hle h2a1.le
      have hcast : ((r + 2 : ℕ) : ℝ) * (2 * a + 1) = γ + 2 * a + 1 := by
        dsimp [γ]; push_cast; ring
      linarith
    obtain ⟨C₀, C₁, hC₀, hC₁, hbd₁⟩ := prod_rpowPosPart_le_const_add_sum ha0 hy₁
    obtain ⟨D₀, D₁, hD₀, hD₁, hbd₂⟩ := prod_rpowPosPart_le_const_add_sum ha0 hy₂
    have h00 : IntegrableOn (fun p : ℝ × ℝ ↦ (C₀ * D₀) * |p.1 - p.2| ^ γ)
        (Icc A B ×ˢ Icc A B) := by
      have h00_base : IntegrableOn
          (fun p : ℝ × ℝ ↦ (C₀ * D₀) * (|p.1 - p.2| ^ γ * |p.1 - 0| ^ (0 : ℝ)))
          (Icc A B ×ˢ Icc A B) :=
        (integrableOn_abs_sub_rpow_mul_abs_sub_left (a := (0 : ℝ)) hγ (by norm_num) hAB 0).const_mul
          (C₀ * D₀)
      exact h00_base.congr_fun (fun p _ ↦ by dsimp only; simp [rpow_zero])
        (measurableSet_Icc.prod measurableSet_Icc)
    have h10 : IntegrableOn
        (fun p : ℝ × ℝ ↦ (C₁ * D₀) * ∑ l₁ : Fin k, |p.1 - p.2| ^ γ * |p.1 - y₁ l₁| ^ a)
        (Icc A B ×ˢ Icc A B) := by
      have h : Integrable (fun p : ℝ × ℝ ↦
          (C₁ * D₀) * ∑ l₁ : Fin k, |p.1 - p.2| ^ γ * |p.1 - y₁ l₁| ^ a)
          (volume.restrict (Icc A B ×ˢ Icc A B)) := by
        simpa only [Finset.mul_sum] using
          (integrable_finsetSum Finset.univ fun l₁ _ ↦
            integrableOn_abs_sub_rpow_mul_abs_sub_left hγ ha hAB (y₁ l₁)).const_mul (C₁ * D₀)
      exact h
    have h01 : IntegrableOn
        (fun p : ℝ × ℝ ↦ (C₀ * D₁) * ∑ l₂ : Fin k, |p.1 - p.2| ^ γ * |p.2 - y₂ l₂| ^ a)
        (Icc A B ×ˢ Icc A B) := by
      have h : Integrable (fun p : ℝ × ℝ ↦
          (C₀ * D₁) * ∑ l₂ : Fin k, |p.1 - p.2| ^ γ * |p.2 - y₂ l₂| ^ a)
          (volume.restrict (Icc A B ×ˢ Icc A B)) := by
        simpa only [Finset.mul_sum] using
          (integrable_finsetSum Finset.univ fun l₂ _ ↦
            integrableOn_abs_sub_rpow_mul_abs_sub_right hγ ha hAB (y₂ l₂)).const_mul (C₀ * D₁)
      exact h
    have h11 : IntegrableOn (fun p : ℝ × ℝ ↦
        (C₁ * D₁) * ∑ l₁ : Fin k, ∑ l₂ : Fin k,
          |p.1 - p.2| ^ γ * |p.1 - y₁ l₁| ^ a * |p.2 - y₂ l₂| ^ a)
        (Icc A B ×ˢ Icc A B) := by
      have h : Integrable (fun p : ℝ × ℝ ↦
          (C₁ * D₁) * ∑ l₁ : Fin k, ∑ l₂ : Fin k,
            |p.1 - p.2| ^ γ * |p.1 - y₁ l₁| ^ a * |p.2 - y₂ l₂| ^ a)
          (volume.restrict (Icc A B ×ˢ Icc A B)) := by
        simpa only [Finset.mul_sum] using
          (integrable_finsetSum Finset.univ fun l₁ _ ↦
            integrable_finsetSum Finset.univ fun l₂ _ ↦
              integrableOn_abs_sub_rpow_mul_abs_sub_mul_abs_sub ha ha0 hγ hγ0 h2 hAB
                (y₁ l₁) (y₂ l₂)).const_mul (C₁ * D₁)
      exact h
    have hmeas : AEStronglyMeasurable (fun p : ℝ × ℝ ↦
        |p.1 - p.2| ^ γ * (∏ l : Fin k, rpowPosPart (p.1 - y₁ l) a) *
          (∏ l : Fin k, rpowPosPart (p.2 - y₂ l) a))
        (volume.restrict (Icc A B ×ˢ Icc A B)) :=
      (((continuous_abs.measurable.comp (measurable_fst.sub measurable_snd)).pow_const γ).mul
        (Finset.measurable_prod Finset.univ fun l _ ↦
          (measurable_rpowPosPart a).comp (measurable_fst.sub measurable_const)) |>.mul
        (Finset.measurable_prod Finset.univ fun l _ ↦
          (measurable_rpowPosPart a).comp
            (measurable_snd.sub measurable_const))).aestronglyMeasurable
    refine (((h00.add h10).add h01).add h11).mono' hmeas (Eventually.of_forall fun p ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg (rpow_nonneg (abs_nonneg _) _)
      (Finset.prod_nonneg fun _ _ ↦ rpowPosPart_nonneg _ _))
      (Finset.prod_nonneg fun _ _ ↦ rpowPosPart_nonneg _ _))]
    have hs1 := hbd₁ p.1
    have hs2 := hbd₂ p.2
    have hprod_bound : (∏ l : Fin k, rpowPosPart (p.1 - y₁ l) a) *
        (∏ l : Fin k, rpowPosPart (p.2 - y₂ l) a) ≤
        (C₀ + C₁ * ∑ l₁ : Fin k, |p.1 - y₁ l₁| ^ a) *
          (D₀ + D₁ * ∑ l₂ : Fin k, |p.2 - y₂ l₂| ^ a) :=
      mul_le_mul hs1 hs2 (Finset.prod_nonneg fun _ _ ↦ rpowPosPart_nonneg _ _)
        (add_nonneg hC₀ (mul_nonneg hC₁ (Finset.sum_nonneg fun _ _ ↦ rpow_nonneg (abs_nonneg _) _)))
    have hmul_bound :=
      mul_le_mul_of_nonneg_left hprod_bound (rpow_nonneg (abs_nonneg (p.1 - p.2)) γ)
    have hdbl : (∑ l₁ : Fin k, |p.1 - y₁ l₁| ^ a) * (∑ l₂ : Fin k, |p.2 - y₂ l₂| ^ a) =
        ∑ l₁ : Fin k, ∑ l₂ : Fin k, |p.1 - y₁ l₁| ^ a * |p.2 - y₂ l₂| ^ a := by
      simp only [Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_comm
    have hexpand : |p.1 - p.2| ^ γ * ((C₀ + C₁ * ∑ l₁ : Fin k, |p.1 - y₁ l₁| ^ a) *
          (D₀ + D₁ * ∑ l₂ : Fin k, |p.2 - y₂ l₂| ^ a)) =
        (C₀ * D₀) * |p.1 - p.2| ^ γ +
        (C₁ * D₀) * ∑ l₁ : Fin k, |p.1 - p.2| ^ γ * |p.1 - y₁ l₁| ^ a +
        (C₀ * D₁) * ∑ l₂ : Fin k, |p.1 - p.2| ^ γ * |p.2 - y₂ l₂| ^ a +
        (C₁ * D₁) * ∑ l₁ : Fin k, ∑ l₂ : Fin k,
          |p.1 - p.2| ^ γ * |p.1 - y₁ l₁| ^ a * |p.2 - y₂ l₂| ^ a := by
      calc |p.1 - p.2| ^ γ * ((C₀ + C₁ * ∑ l₁ : Fin k, |p.1 - y₁ l₁| ^ a) *
              (D₀ + D₁ * ∑ l₂ : Fin k, |p.2 - y₂ l₂| ^ a))
          = (C₀ * D₀) * |p.1 - p.2| ^ γ +
              (C₁ * D₀) * (|p.1 - p.2| ^ γ * ∑ l₁ : Fin k, |p.1 - y₁ l₁| ^ a) +
              (C₀ * D₁) * (|p.1 - p.2| ^ γ * ∑ l₂ : Fin k, |p.2 - y₂ l₂| ^ a) +
              (C₁ * D₁) * (|p.1 - p.2| ^ γ *
                ((∑ l₁ : Fin k, |p.1 - y₁ l₁| ^ a) * (∑ l₂ : Fin k, |p.2 - y₂ l₂| ^ a))) := by
              ring
        _ = (C₀ * D₀) * |p.1 - p.2| ^ γ +
              (C₁ * D₀) * ∑ l₁ : Fin k, |p.1 - p.2| ^ γ * |p.1 - y₁ l₁| ^ a +
              (C₀ * D₁) * ∑ l₂ : Fin k, |p.1 - p.2| ^ γ * |p.2 - y₂ l₂| ^ a +
              (C₁ * D₁) * ∑ l₁ : Fin k, ∑ l₂ : Fin k,
                |p.1 - p.2| ^ γ * |p.1 - y₁ l₁| ^ a * |p.2 - y₂ l₂| ^ a := by
              rw [hdbl]
              simp only [Finset.mul_sum, mul_assoc]
    change |p.1 - p.2| ^ γ * (∏ l, rpowPosPart (p.1 - y₁ l) a) *
        (∏ l, rpowPosPart (p.2 - y₂ l) a) ≤
      (((C₀ * D₀) * |p.1 - p.2| ^ γ +
        (C₁ * D₀) * ∑ l₁ : Fin k, |p.1 - p.2| ^ γ * |p.1 - y₁ l₁| ^ a) +
        (C₀ * D₁) * ∑ l₂ : Fin k, |p.1 - p.2| ^ γ * |p.2 - y₂ l₂| ^ a) +
        (C₁ * D₁) * ∑ l₁ : Fin k, ∑ l₂ : Fin k,
          |p.1 - p.2| ^ γ * |p.1 - y₁ l₁| ^ a * |p.2 - y₂ l₂| ^ a
    linarith [show |p.1 - p.2| ^ γ * (∏ l, rpowPosPart (p.1 - y₁ l) a) *
        (∏ l, rpowPosPart (p.2 - y₂ l) a) =
      |p.1 - p.2| ^ γ * ((∏ l, rpowPosPart (p.1 - y₁ l) a) *
        (∏ l, rpowPosPart (p.2 - y₂ l) a)) by ring]

/-! ### Tonelli identity, `L²` membership, and kernel contraction -/

private lemma ae_injective_append {r k : ℕ} {y : Fin k → ℝ} (hy : Function.Injective y) :
    ∀ᵐ x : Fin (r + 1) → ℝ, Function.Injective (Fin.append x y) := by
  rw [ae_iff]
  have hsub : {x : Fin (r + 1) → ℝ | ¬ Function.Injective (Fin.append x y)} ⊆
      {x : Fin (r + 1) → ℝ | ¬ Function.Injective x} ∪
      ⋃ (i : Fin (r + 1)) (l : Fin k), {x : Fin (r + 1) → ℝ | x i = y l} := by
    intro x hx
    simp only [Set.mem_ofPred_eq, Function.Injective, not_forall] at hx
    obtain ⟨j₁, j₂, hjeq, hjne⟩ := hx
    cases j₁ using Fin.addCases with
    | left i₁ =>
      cases j₂ using Fin.addCases with
      | left i₂ =>
        simp only [Fin.append_left] at hjeq
        exact Or.inl fun hinj ↦ hjne (congrArg (Fin.castAdd k) (hinj hjeq))
      | right l₂ =>
        simp only [Fin.append_left, Fin.append_right] at hjeq
        exact Or.inr (mem_iUnion.2 ⟨i₁, mem_iUnion.2 ⟨l₂, hjeq⟩⟩)
    | right l₁ =>
      cases j₂ using Fin.addCases with
      | left i₂ =>
        simp only [Fin.append_left, Fin.append_right] at hjeq
        exact Or.inr (mem_iUnion.2 ⟨i₂, mem_iUnion.2 ⟨l₁, hjeq.symm⟩⟩)
      | right l₂ =>
        simp only [Fin.append_right] at hjeq
        exact False.elim (hjne (congrArg (Fin.natAdd (r + 1)) (hy hjeq)))
  refine measure_mono_null hsub (measure_union_null (volume_not_injective_eq_zero (r + 1)) ?_)
  refine measure_iUnion_null fun i ↦ measure_iUnion_null fun l ↦ ?_
  let A : AffineSubspace ℝ (Fin (r + 1) → ℝ) :=
    { carrier := {x : Fin (r + 1) → ℝ | x i = y l}
      smul_vsub_vadd_mem' := fun c {p₁ p₂ p₃} hp₁ hp₂ hp₃ ↦ by
        simp only [Set.mem_ofPred_eq, vsub_eq_sub, vadd_eq_add, Pi.add_apply, Pi.smul_apply,
          smul_eq_mul, Pi.sub_apply] at hp₁ hp₂ hp₃ ⊢
        rw [hp₁, hp₂, hp₃]; ring }
  refine Measure.addHaar_affineSubspace volume A fun htop ↦ ?_
  have hmem : (Function.update (0 : Fin (r + 1) → ℝ) i (y l + 1)) ∈ A := htop ▸ trivial
  have heq : Function.update (0 : Fin (r + 1) → ℝ) i (y l + 1) i = y l := hmem
  simp at heq

private lemma ofReal_abs_movingAvgPowerKernel_le (q : ℕ) (a t : ℝ) (ξ : Fin q → ℝ) :
    ENNReal.ofReal |movingAvgPowerKernel q a t ξ| ≤
      ∫⁻ s in uIoc (0 : ℝ) t, ENNReal.ofReal (∏ j : Fin q, rpowPosPart (s - ξ j) a) := by
  let f : ℝ → ℝ := fun s ↦ ∏ j : Fin q, rpowPosPart (s - ξ j) a
  have hf_nn : ∀ s, 0 ≤ f s := fun s ↦ Finset.prod_nonneg fun _ _ ↦ rpowPosPart_nonneg _ _
  by_cases hint : IntervalIntegrable f volume 0 t
  · rcases le_total 0 t with ht | ht
    · have h_eq : |movingAvgPowerKernel q a t ξ| = ∫ s in Ioc (0 : ℝ) t, f s := by
        rw [movingAvgPowerKernel_def, intervalIntegral.integral_of_le ht,
          abs_of_nonneg (setIntegral_nonneg measurableSet_Ioc fun s _ ↦ hf_nn s)]
      rw [uIoc_of_le ht, h_eq,
        ofReal_integral_eq_lintegral_ofReal hint.1 (Eventually.of_forall hf_nn)]
    · have h_eq : |movingAvgPowerKernel q a t ξ| = ∫ s in Ioc t (0 : ℝ), f s := by
        rw [movingAvgPowerKernel_def, intervalIntegral.integral_of_ge ht, abs_neg,
          abs_of_nonneg (setIntegral_nonneg measurableSet_Ioc fun s _ ↦ hf_nn s)]
      rw [uIoc_of_ge ht, h_eq,
        ofReal_integral_eq_lintegral_ofReal hint.2 (Eventually.of_forall hf_nn)]
  · rw [movingAvgPowerKernel_def, intervalIntegral.integral_undef hint, abs_zero,
      ENNReal.ofReal_zero]
    exact bot_le

private lemma ofReal_abs_movingAvgPowerKernel_eq {q : ℕ} {a : ℝ} (ha : -1 < a) (t : ℝ)
    {ξ : Fin q → ℝ} (hξ : Function.Injective ξ) :
    ENNReal.ofReal |movingAvgPowerKernel q a t ξ| =
      ∫⁻ s in uIoc (0 : ℝ) t, ENNReal.ofReal (∏ j : Fin q, rpowPosPart (s - ξ j) a) := by
  let f : ℝ → ℝ := fun s ↦ ∏ j : Fin q, rpowPosPart (s - ξ j) a
  have hf_nn : ∀ s, 0 ≤ f s := fun s ↦ Finset.prod_nonneg fun _ _ ↦ rpowPosPart_nonneg _ _
  have hint := intervalIntegrable_prod_rpowPosPart_sub ha hξ 0 t
  rcases le_total 0 t with ht | ht
  · have h_eq : |movingAvgPowerKernel q a t ξ| = ∫ s in Ioc (0 : ℝ) t, f s := by
      rw [movingAvgPowerKernel_def, intervalIntegral.integral_of_le ht,
        abs_of_nonneg (setIntegral_nonneg measurableSet_Ioc fun s _ ↦ hf_nn s)]
    rw [uIoc_of_le ht, h_eq,
      ofReal_integral_eq_lintegral_ofReal hint.1 (Eventually.of_forall hf_nn)]
  · have h_eq : |movingAvgPowerKernel q a t ξ| = ∫ s in Ioc t (0 : ℝ), f s := by
      rw [movingAvgPowerKernel_def, intervalIntegral.integral_of_ge ht, abs_neg,
        abs_of_nonneg (setIntegral_nonneg measurableSet_Ioc fun s _ ↦ hf_nn s)]
    rw [uIoc_of_ge ht, h_eq,
      ofReal_integral_eq_lintegral_ofReal hint.2 (Eventually.of_forall hf_nn)]

private lemma lintegral_movingAvgPowerKernel_prod_rhs {r k : ℕ} {a : ℝ} (ha : -1 < a)
    (ha2 : a < -1 / 2) (t₁ t₂ : ℝ) (y₁ y₂ : Fin k → ℝ) :
    ∫⁻ x : Fin (r + 1) → ℝ,
      (∫⁻ u₁ in uIoc (0 : ℝ) t₁,
        ENNReal.ofReal (∏ j : Fin (r + 1 + k), rpowPosPart (u₁ - Fin.append x y₁ j) a)) *
      (∫⁻ u₂ in uIoc (0 : ℝ) t₂,
        ENNReal.ofReal (∏ j : Fin (r + 1 + k), rpowPosPart (u₂ - Fin.append x y₂ j) a)) =
    ENNReal.ofReal ((ProbabilityTheory.beta (-1 - 2 * a) (a + 1)) ^ (r + 1)) *
      ∫⁻ p : ℝ × ℝ in uIoc (0 : ℝ) t₁ ×ˢ uIoc (0 : ℝ) t₂,
        ENNReal.ofReal (|p.1 - p.2| ^ ((2 * a + 1) * (r + 1 : ℕ)) *
          (∏ l : Fin k, rpowPosPart (p.1 - y₁ l) a) *
          (∏ l : Fin k, rpowPosPart (p.2 - y₂ l) a)) := by
  let P : (Fin k → ℝ) → ℝ → ℝ := fun y u ↦ ∏ l : Fin k, rpowPosPart (u - y l) a
  let Q : (Fin (r + 1) → ℝ) → ℝ → ℝ := fun x u ↦ ∏ i : Fin (r + 1), rpowPosPart (u - x i) a
  have hsplit : ∀ (x : Fin (r + 1) → ℝ) (y : Fin k → ℝ) (u : ℝ),
      (∏ j : Fin (r + 1 + k), rpowPosPart (u - Fin.append x y j) a) = Q x u * P y u := by
    intro x y u
    rw [Fin.prod_univ_add]
    simp [Q, P]
  have hstep1 : ∀ x : Fin (r + 1) → ℝ,
      (∫⁻ u₁ in uIoc 0 t₁, ENNReal.ofReal (∏ j, rpowPosPart (u₁ - Fin.append x y₁ j) a)) *
      (∫⁻ u₂ in uIoc 0 t₂, ENNReal.ofReal (∏ j, rpowPosPart (u₂ - Fin.append x y₂ j) a)) =
      ∫⁻ p : ℝ × ℝ in uIoc 0 t₁ ×ˢ uIoc 0 t₂,
        ENNReal.ofReal (Q x p.1 * P y₁ p.1) * ENNReal.ofReal (Q x p.2 * P y₂ p.2) := fun x ↦ by
    have hm1 : AEMeasurable (fun u₁ : ℝ ↦ ENNReal.ofReal (Q x u₁ * P y₁ u₁))
        (volume.restrict (uIoc 0 t₁)) :=
      (ENNReal.measurable_ofReal.comp ((Finset.measurable_prod Finset.univ fun i _ ↦
        (measurable_rpowPosPart a).comp (measurable_id.sub measurable_const)).mul
        (Finset.measurable_prod Finset.univ fun l _ ↦
          (measurable_rpowPosPart a).comp (measurable_id.sub measurable_const)))).aemeasurable
    have hm2 : AEMeasurable (fun u₂ : ℝ ↦ ENNReal.ofReal (Q x u₂ * P y₂ u₂))
        (volume.restrict (uIoc 0 t₂)) :=
      (ENNReal.measurable_ofReal.comp ((Finset.measurable_prod Finset.univ fun i _ ↦
        (measurable_rpowPosPart a).comp (measurable_id.sub measurable_const)).mul
        (Finset.measurable_prod Finset.univ fun l _ ↦
          (measurable_rpowPosPart a).comp (measurable_id.sub measurable_const)))).aemeasurable
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
    simp_rw [hsplit]
    exact (lintegral_prod_mul hm1 hm2).symm
  simp_rw [hstep1]
  have hF_meas : Measurable (fun q : (Fin (r + 1) → ℝ) × (ℝ × ℝ) ↦
      ENNReal.ofReal (Q q.1 q.2.1 * P y₁ q.2.1) * ENNReal.ofReal (Q q.1 q.2.2 * P y₂ q.2.2)) :=
    (ENNReal.measurable_ofReal.comp
      ((Finset.measurable_prod Finset.univ fun i _ ↦ (measurable_rpowPosPart a).comp
        ((measurable_fst.comp measurable_snd).sub
          ((measurable_pi_apply i).comp measurable_fst))).mul
        (Finset.measurable_prod Finset.univ fun l _ ↦ (measurable_rpowPosPart a).comp
          ((measurable_fst.comp measurable_snd).sub measurable_const)))).mul
    (ENNReal.measurable_ofReal.comp
      ((Finset.measurable_prod Finset.univ fun i _ ↦ (measurable_rpowPosPart a).comp
        ((measurable_snd.comp measurable_snd).sub
          ((measurable_pi_apply i).comp measurable_fst))).mul
        (Finset.measurable_prod Finset.univ fun l _ ↦ (measurable_rpowPosPart a).comp
          ((measurable_snd.comp measurable_snd).sub measurable_const))))
  rw [lintegral_lintegral_swap hF_meas.aemeasurable]
  have hne_ae : ∀ᵐ p : ℝ × ℝ ∂(volume.restrict (uIoc 0 t₁ ×ˢ uIoc 0 t₂)), p.1 ≠ p.2 := by
    rw [ae_iff]
    simp only [ne_eq, not_not]
    rw [Measure.restrict_apply (isClosed_eq continuous_fst continuous_snd).measurableSet]
    have hdiag : (volume : Measure (ℝ × ℝ)) {p : ℝ × ℝ | p.1 = p.2} = 0 := by
      rw [Measure.volume_eq_prod,
        Measure.prod_apply (isClosed_eq continuous_fst continuous_snd).measurableSet]
      refine (lintegral_congr fun u₁ ↦ ?_).trans lintegral_zero
      have hpre : Prod.mk u₁ ⁻¹' {p : ℝ × ℝ | p.1 = p.2} = {u₁} := by ext; simp [eq_comm]
      rw [hpre, volume_singleton]
    exact measure_mono_null inter_subset_left hdiag
  have hrhs_pull :
      ∫⁻ p : ℝ × ℝ in uIoc (0 : ℝ) t₁ ×ˢ uIoc (0 : ℝ) t₂,
        ENNReal.ofReal ((ProbabilityTheory.beta (-1 - 2 * a) (a + 1)) ^ (r + 1)) *
          ENNReal.ofReal (|p.1 - p.2| ^ ((2 * a + 1) * (r + 1 : ℕ)) *
            (∏ l : Fin k, rpowPosPart (p.1 - y₁ l) a) *
            (∏ l : Fin k, rpowPosPart (p.2 - y₂ l) a)) =
      ENNReal.ofReal ((ProbabilityTheory.beta (-1 - 2 * a) (a + 1)) ^ (r + 1)) *
        ∫⁻ p : ℝ × ℝ in uIoc (0 : ℝ) t₁ ×ˢ uIoc (0 : ℝ) t₂,
          ENNReal.ofReal (|p.1 - p.2| ^ ((2 * a + 1) * (r + 1 : ℕ)) *
            (∏ l : Fin k, rpowPosPart (p.1 - y₁ l) a) *
            (∏ l : Fin k, rpowPosPart (p.2 - y₂ l) a)) :=
    lintegral_const_mul _ (ENNReal.measurable_ofReal.comp
      (((continuous_abs.measurable.comp (measurable_fst.sub measurable_snd)).pow_const
        ((2 * a + 1) * (r + 1 : ℕ))).mul
        (Finset.measurable_prod Finset.univ fun l _ ↦ (measurable_rpowPosPart a).comp
          (measurable_fst.sub measurable_const)) |>.mul
        (Finset.measurable_prod Finset.univ fun l _ ↦ (measurable_rpowPosPart a).comp
          (measurable_snd.sub measurable_const))))
  rw [← hrhs_pull]
  refine lintegral_congr_ae ?_
  filter_upwards [hne_ae] with p hp_ne
  have hP_nn : 0 ≤ P y₁ p.1 * P y₂ p.2 := mul_nonneg
    (Finset.prod_nonneg fun _ _ ↦ rpowPosPart_nonneg _ _)
    (Finset.prod_nonneg fun _ _ ↦ rpowPosPart_nonneg _ _)
  have hQ_eq : ∀ x : Fin (r + 1) → ℝ,
      ENNReal.ofReal (Q x p.1 * P y₁ p.1) * ENNReal.ofReal (Q x p.2 * P y₂ p.2) =
      ENNReal.ofReal (P y₁ p.1 * P y₂ p.2) *
        ∏ i : Fin (r + 1),
          ENNReal.ofReal (rpowPosPart (p.1 - x i) a * rpowPosPart (p.2 - x i) a) := by
    intro x
    have hQ1 : 0 ≤ Q x p.1 := Finset.prod_nonneg fun _ _ ↦ rpowPosPart_nonneg _ _
    rw [← ENNReal.ofReal_mul (mul_nonneg hQ1 (Finset.prod_nonneg fun _ _ ↦ rpowPosPart_nonneg _ _)),
      show (Q x p.1 * P y₁ p.1) * (Q x p.2 * P y₂ p.2) =
        (P y₁ p.1 * P y₂ p.2) * (Q x p.1 * Q x p.2) by ring,
      ENNReal.ofReal_mul hP_nn]
    congr 1
    simp only [Q, ← Finset.prod_mul_distrib]
    rw [ENNReal.ofReal_prod_of_nonneg fun i _ ↦
      mul_nonneg (rpowPosPart_nonneg _ _) (rpowPosPart_nonneg _ _)]
  have hpull : ∫⁻ x : Fin (r + 1) → ℝ,
      ENNReal.ofReal (P y₁ p.1 * P y₂ p.2) *
        ∏ i : Fin (r + 1),
          ENNReal.ofReal (rpowPosPart (p.1 - x i) a * rpowPosPart (p.2 - x i) a) =
      ENNReal.ofReal (P y₁ p.1 * P y₂ p.2) *
        ∫⁻ x : Fin (r + 1) → ℝ,
          ∏ i : Fin (r + 1),
            ENNReal.ofReal (rpowPosPart (p.1 - x i) a * rpowPosPart (p.2 - x i) a) :=
    lintegral_const_mul _ (Finset.measurable_prod Finset.univ fun i _ ↦
      ENNReal.measurable_ofReal.comp (((measurable_rpowPosPart a).comp
        (measurable_const.sub (measurable_pi_apply i))).mul
        ((measurable_rpowPosPart a).comp (measurable_const.sub (measurable_pi_apply i)))))
  rw [lintegral_congr hQ_eq, hpull]
  have hpi : ∫⁻ x : Fin (r + 1) → ℝ,
      ∏ i : Fin (r + 1),
        ENNReal.ofReal (rpowPosPart (p.1 - x i) a * rpowPosPart (p.2 - x i) a) =
      ∏ _i : Fin (r + 1),
        ∫⁻ z : ℝ, ENNReal.ofReal (rpowPosPart (p.1 - z) a * rpowPosPart (p.2 - z) a) := by
    rw [volume_pi]
    exact TauCeti.lintegral_fintype_prod_eq_prod _ fun i ↦
      ENNReal.measurable_ofReal.comp
        (((measurable_rpowPosPart a).comp (measurable_const.sub measurable_id)).mul
          ((measurable_rpowPosPart a).comp (measurable_const.sub measurable_id)))
  have h1d : ∫⁻ z : ℝ, ENNReal.ofReal (rpowPosPart (p.1 - z) a * rpowPosPart (p.2 - z) a) =
      ENNReal.ofReal (ProbabilityTheory.beta (-1 - 2 * a) (a + 1) *
        |p.1 - p.2| ^ (2 * a + 1)) := by
    rw [← ofReal_integral_eq_lintegral_ofReal (integrable_rpowPosPart_sub_mul_sub ha ha2 hp_ne)
      (Eventually.of_forall fun _ ↦ mul_nonneg (rpowPosPart_nonneg _ _) (rpowPosPart_nonneg _ _)),
      integral_rpowPosPart_sub_mul_sub ha ha2 hp_ne]
  have hBnn : 0 ≤ ProbabilityTheory.beta (-1 - 2 * a) (a + 1) :=
    (ProbabilityTheory.beta_pos (by linarith) (by linarith)).le
  rw [hpi, h1d, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← ENNReal.ofReal_pow (mul_nonneg hBnn (rpow_nonneg (abs_nonneg _) _)), mul_pow,
    ← rpow_natCast (|p.1 - p.2| ^ (2 * a + 1)), ← rpow_mul (abs_nonneg _),
    ← ENNReal.ofReal_mul hP_nn, ← ENNReal.ofReal_mul (pow_nonneg hBnn _)]
  congr 1; ring

/-- For `-1 < a < -1/2`, `-1 < q * (2 * a + 1)`, and any `t : ℝ`, the moving-average power
kernel `Real.movingAvgPowerKernel q a t` belongs to `L²(Fin q → ℝ)`. -/
theorem movingAvgPowerKernel_memLp {q : ℕ} {a : ℝ} (ha : -1 < a) (ha2 : a < -1 / 2)
    (hqa : -1 < (q : ℝ) * (2 * a + 1)) (t : ℝ) :
    MemLp (movingAvgPowerKernel q a t) 2 volume := by
  rw [memLp_two_iff_integrable_sq
    (stronglyMeasurable_movingAvgPowerKernel q a t).aestronglyMeasurable]
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · refine Integrable.congr (integrable_const (t ^ 2)) (Eventually.of_forall fun ξ ↦ ?_)
    simp
  · obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero hq.ne'
    subst hr
    refine ⟨((measurable_movingAvgPowerKernel (r + 1) a t).pow_const 2).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    have hnorm : ∀ ξ : Fin (r + 1) → ℝ, ‖movingAvgPowerKernel (r + 1) a t ξ ^ 2‖ₑ =
        ENNReal.ofReal |movingAvgPowerKernel (r + 1) a t ξ| *
          ENNReal.ofReal |movingAvgPowerKernel (r + 1) a t ξ| := fun ξ ↦ by
      rw [Real.eNorm_eq_ofReal_abs, abs_sq, ← sq_abs, sq, ENNReal.ofReal_mul (abs_nonneg _)]
    simp_rw [hnorm]
    have hle1 : ∫⁻ ξ : Fin (r + 1) → ℝ,
        ENNReal.ofReal |movingAvgPowerKernel (r + 1) a t ξ| *
          ENNReal.ofReal |movingAvgPowerKernel (r + 1) a t ξ| ≤
        ∫⁻ x : Fin (r + 1) → ℝ,
          (∫⁻ u₁ in uIoc 0 t,
            ENNReal.ofReal (∏ j : Fin (r + 1 + 0), rpowPosPart (u₁ - Fin.append x Fin.elim0 j) a)) *
          (∫⁻ u₂ in uIoc 0 t, ENNReal.ofReal
            (∏ j : Fin (r + 1 + 0), rpowPosPart (u₂ - Fin.append x Fin.elim0 j) a)) := by
      refine lintegral_mono fun x ↦ ?_
      have hker : movingAvgPowerKernel (r + 1 + 0) a t (Fin.append x Fin.elim0) =
          movingAvgPowerKernel (r + 1) a t x := by
        simp only [movingAvgPowerKernel_def, Fin.append_elim0]
        refine intervalIntegral.integral_congr fun s _ ↦ ?_
        exact Fintype.prod_equiv (finCongr (Nat.add_zero (r + 1))) _ _ fun _ ↦ rfl
      rw [← hker]
      exact mul_le_mul' (ofReal_abs_movingAvgPowerKernel_le _ a t _)
        (ofReal_abs_movingAvgPowerKernel_le _ a t _)
    rw [lintegral_movingAvgPowerKernel_prod_rhs ha ha2 t t Fin.elim0 Fin.elim0] at hle1
    have h2d := integrableOn_abs_sub_rpow_mul_rpowPosPart_prod (r := r) (k := 0) ha ha2
      (by simpa using hqa) (Function.injective_of_subsingleton Fin.elim0)
      (Function.injective_of_subsingleton Fin.elim0) t t
    have hfin : ∫⁻ p : ℝ × ℝ in uIoc 0 t ×ˢ uIoc 0 t,
        ENNReal.ofReal (|p.1 - p.2| ^ ((2 * a + 1) * (r + 1 : ℕ)) *
          (∏ l : Fin 0, rpowPosPart (p.1 - Fin.elim0 l) a) *
          (∏ l : Fin 0, rpowPosPart (p.2 - Fin.elim0 l) a)) < ⊤ := by
      rw [← ofReal_integral_eq_lintegral_ofReal h2d (Eventually.of_forall fun _ ↦
        mul_nonneg (mul_nonneg (rpow_nonneg (abs_nonneg _) _) (by simp)) (by simp))]
      exact ENNReal.ofReal_lt_top
    exact lt_of_le_of_lt hle1 (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin)

/-- For `-1 < a < -1/2`, `-1 < q * (2 * a + 1)`, and `t : ℝ`, the squared moving-average power
kernel `(movingAvgPowerKernel q a t ·) ^ 2` is integrable on `Fin q → ℝ`. -/
theorem integrable_movingAvgPowerKernel_sq {q : ℕ} {a : ℝ} (ha : -1 < a) (ha2 : a < -1 / 2)
    (hqa : -1 < (q : ℝ) * (2 * a + 1)) (t : ℝ) :
    Integrable (fun ξ : Fin q → ℝ ↦ (movingAvgPowerKernel q a t ξ) ^ 2) :=
  (movingAvgPowerKernel_memLp ha ha2 hqa t).integrable_sq

/-- Sharpness of `-1 < q * (2 * a + 1)` for `L²(ℝ^q)` membership: at `q = 2`, `a = -3 / 4`
(where `q * (2 * a + 1) = -1`), `Real.movingAvgPowerKernel 2 (-3 / 4) 1` is not in `L²(ℝ²)`. -/
theorem not_memLp_movingAvgPowerKernel_two :
    ¬ MemLp (movingAvgPowerKernel 2 (-3 / 4) 1) 2 volume := by
  intro hmem
  have hint := hmem.integrable_sq
  have hfin : ∫⁻ ξ : Fin 2 → ℝ,
      ENNReal.ofReal |movingAvgPowerKernel 2 (-3 / 4) 1 ξ| *
        ENNReal.ofReal |movingAvgPowerKernel 2 (-3 / 4) 1 ξ| < ⊤ := by
    have h := hint.hasFiniteIntegral
    rw [hasFiniteIntegral_iff_eNorm] at h
    have heq_norm : (fun ξ : Fin 2 → ℝ ↦
        ENNReal.ofReal |movingAvgPowerKernel 2 (-3 / 4) 1 ξ| *
          ENNReal.ofReal |movingAvgPowerKernel 2 (-3 / 4) 1 ξ|) =
        fun ξ : Fin 2 → ℝ ↦ ‖movingAvgPowerKernel 2 (-3 / 4) 1 ξ ^ 2‖ₑ := by
      ext ξ
      rw [Real.eNorm_eq_ofReal_abs, abs_sq, ← sq_abs, sq, ENNReal.ofReal_mul (abs_nonneg _)]
    rw [heq_norm]
    exact h
  have heq : ∫⁻ ξ : Fin 2 → ℝ,
      ENNReal.ofReal |movingAvgPowerKernel 2 (-3 / 4) 1 ξ| *
        ENNReal.ofReal |movingAvgPowerKernel 2 (-3 / 4) 1 ξ| =
      ENNReal.ofReal ((ProbabilityTheory.beta (-1 - 2 * (-3 / 4 : ℝ)) (-3 / 4 + 1)) ^ 2) *
        ∫⁻ p : ℝ × ℝ in Ioc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1,
          ENNReal.ofReal (|p.1 - p.2| ^ (-1 : ℝ)) := by
    have hae : ∀ᵐ x : Fin (1 + 1) → ℝ,
        ENNReal.ofReal |movingAvgPowerKernel 2 (-3 / 4) 1 x| *
          ENNReal.ofReal |movingAvgPowerKernel 2 (-3 / 4) 1 x| =
        (∫⁻ u₁ in uIoc (0 : ℝ) 1,
          ENNReal.ofReal (∏ j : Fin (1 + 1 + 0),
            rpowPosPart (u₁ - Fin.append x Fin.elim0 j) (-3 / 4))) *
        (∫⁻ u₂ in uIoc (0 : ℝ) 1,
          ENNReal.ofReal (∏ j : Fin (1 + 1 + 0),
            rpowPosPart (u₂ - Fin.append x Fin.elim0 j) (-3 / 4))) := by
      filter_upwards [ae_injective_append (r := 1) (k := 0) (y := Fin.elim0)
        (Function.injective_of_subsingleton Fin.elim0)] with x hx
      have happ := ofReal_abs_movingAvgPowerKernel_eq (a := (-3 / 4 : ℝ)) (by norm_num) 1 hx
      have hker : movingAvgPowerKernel (1 + 1 + 0) (-3 / 4) 1 (Fin.append x Fin.elim0) =
          movingAvgPowerKernel 2 (-3 / 4) 1 x := by
        simp only [movingAvgPowerKernel_def, Fin.append_elim0]
        exact intervalIntegral.integral_congr fun _ _ ↦
          Fintype.prod_equiv (finCongr (Nat.add_zero 2)) _ _ fun _ ↦ rfl
      rw [← hker, happ]
    rw [lintegral_congr_ae hae,
      lintegral_movingAvgPowerKernel_prod_rhs (r := 1) (k := 0) (by norm_num) (by norm_num)
        1 1 Fin.elim0 Fin.elim0]
    simp only [Nat.cast_add, Nat.cast_one, uIoc_of_le zero_le_one]
    norm_num
  have hinf : ∫⁻ p : ℝ × ℝ in Ioc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1,
      ENNReal.ofReal (|p.1 - p.2| ^ (-1 : ℝ)) = ⊤ := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
    rw [lintegral_prod (fun p : ℝ × ℝ ↦ ENNReal.ofReal (|p.1 - p.2| ^ (-1 : ℝ)))
      (ENNReal.measurable_ofReal.comp ((continuous_abs.measurable.comp
        (measurable_fst.sub measurable_snd)).pow_const (-1 : ℝ))).aemeasurable]
    have hinner : ∀ u₁ ∈ Ioc (0 : ℝ) 1,
        ∫⁻ u₂ in Ioc (0 : ℝ) 1, ENNReal.ofReal (|u₁ - u₂| ^ (-1 : ℝ)) = ⊤ := by
      intro u₁ hu₁
      by_contra hlt
      have hlt' : ∫⁻ u₂ in Ioc (0 : ℝ) 1, ENNReal.ofReal (|u₁ - u₂| ^ (-1 : ℝ)) < ⊤ :=
        lt_top_iff_ne_top.2 hlt
      have hInt : IntegrableOn (fun u₂ : ℝ ↦ |u₁ - u₂| ^ (-1 : ℝ)) (Ioc 0 1) := by
        refine ⟨((continuous_abs.measurable.comp (measurable_const.sub measurable_id)).pow_const
          (-1)).aestronglyMeasurable, ?_⟩
        rw [hasFiniteIntegral_iff_eNorm]
        refine lt_of_le_of_lt ?_ hlt'
        exact setLIntegral_mono_ae' measurableSet_Ioc (Eventually.of_forall fun u₂ _ ↦ by
          rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (rpow_nonneg (abs_nonneg _) _)])
      have hIoo : IntegrableOn (fun y : ℝ ↦ y ^ (-1 : ℝ)) (Ioo 0 u₁) := by
        have h1 : IntegrableOn (fun u₂ : ℝ ↦ (u₁ - u₂) ^ (-1 : ℝ)) (Ioo 0 u₁) :=
          (hInt.mono_set (Ioo_subset_Ioc_self.trans (Ioc_subset_Ioc_right hu₁.2))).congr_fun
            (fun u₂ hu₂ ↦ by dsimp only; rw [abs_of_pos (sub_pos.mpr hu₂.2)]) measurableSet_Ioo
        have h2 : IntervalIntegrable (fun u₂ : ℝ ↦ (u₁ - u₂) ^ (-1 : ℝ)) volume 0 u₁ :=
          (intervalIntegrable_iff_integrableOn_Ioo_of_le hu₁.1.le).2 h1
        have h3 : IntervalIntegrable (fun y : ℝ ↦ y ^ (-1 : ℝ)) volume 0 u₁ := by
          simpa using (h2.comp_sub_left u₁).symm
        exact (intervalIntegrable_iff_integrableOn_Ioo_of_le hu₁.1.le).1 h3
      have hlt_exp := (intervalIntegral.integrableOn_Ioo_rpow_iff hu₁.1).1 hIoo
      linarith
    have hfull : ∫⁻ u₁ in Ioc (0 : ℝ) 1,
        ∫⁻ u₂ in Ioc (0 : ℝ) 1, ENNReal.ofReal (|u₁ - u₂| ^ (-1 : ℝ)) =
        ∫⁻ _u₁ in Ioc (0 : ℝ) 1, (⊤ : ℝ≥0∞) :=
      setLIntegral_congr_fun measurableSet_Ioc fun u₁ hu₁ ↦ hinner u₁ hu₁
    rw [hfull, lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioc,
      sub_zero, ENNReal.ofReal_one, ENNReal.top_mul one_ne_zero]
  have hBpos : 0 < (ProbabilityTheory.beta (-1 - 2 * (-3 / 4 : ℝ)) (-3 / 4 + 1)) ^ 2 :=
    pow_pos (ProbabilityTheory.beta_pos (by norm_num) (by norm_num)) 2
  rw [heq, hinf, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hBpos).ne'] at hfin
  exact lt_irrefl ⊤ hfin

/-- Integrability of the `(r + 1)`-fold product contraction integrand on `Fin (r + 1) → ℝ`. -/
theorem integrable_movingAvgPowerKernel_mul_append {r k : ℕ} {a : ℝ} (ha : -1 < a)
    (ha2 : a < -1 / 2) (hqa : -1 < ((r + 1 + k : ℕ) : ℝ) * (2 * a + 1)) (t₁ t₂ : ℝ)
    {y₁ y₂ : Fin k → ℝ} (hy₁ : Function.Injective y₁) (hy₂ : Function.Injective y₂) :
    Integrable (fun x : Fin (r + 1) → ℝ ↦
      movingAvgPowerKernel (r + 1 + k) a t₁ (Fin.append x y₁) *
        movingAvgPowerKernel (r + 1 + k) a t₂ (Fin.append x y₂)) := by
  have hmeas : StronglyMeasurable (fun x : Fin (r + 1) → ℝ ↦
      movingAvgPowerKernel (r + 1 + k) a t₁ (Fin.append x y₁) *
        movingAvgPowerKernel (r + 1 + k) a t₂ (Fin.append x y₂)) := by
    have happ : ∀ y : Fin k → ℝ, Continuous (fun x : Fin (r + 1) → ℝ ↦ Fin.append x y) := by
      intro y
      refine continuous_pi (Fin.addCases (fun i ↦ ?_) (fun l ↦ ?_))
      · simpa [Fin.append_left] using continuous_apply i
      · simpa [Fin.append_right] using continuous_const
    exact ((measurable_movingAvgPowerKernel (r + 1 + k) a t₁).comp (happ y₁).measurable |>.mul
      ((measurable_movingAvgPowerKernel (r + 1 + k) a t₂).comp
        (happ y₂).measurable)).stronglyMeasurable
  refine ⟨hmeas.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  have hle : ∫⁻ x : Fin (r + 1) → ℝ,
      ‖movingAvgPowerKernel (r + 1 + k) a t₁ (Fin.append x y₁) *
        movingAvgPowerKernel (r + 1 + k) a t₂ (Fin.append x y₂)‖ₑ ≤
      ∫⁻ x : Fin (r + 1) → ℝ,
        (∫⁻ u₁ in uIoc 0 t₁, ENNReal.ofReal (∏ j, rpowPosPart (u₁ - Fin.append x y₁ j) a)) *
        (∫⁻ u₂ in uIoc 0 t₂, ENNReal.ofReal (∏ j, rpowPosPart (u₂ - Fin.append x y₂ j) a)) := by
    refine lintegral_mono fun x ↦ ?_
    rw [Real.eNorm_eq_ofReal_abs, abs_mul, ENNReal.ofReal_mul (abs_nonneg _)]
    exact mul_le_mul' (ofReal_abs_movingAvgPowerKernel_le _ a t₁ _)
      (ofReal_abs_movingAvgPowerKernel_le _ a t₂ _)
  rw [lintegral_movingAvgPowerKernel_prod_rhs ha ha2 t₁ t₂ y₁ y₂] at hle
  have h2d := integrableOn_abs_sub_rpow_mul_rpowPosPart_prod ha ha2 hqa hy₁ hy₂ t₁ t₂
  have hfin : ∫⁻ p : ℝ × ℝ in uIoc 0 t₁ ×ˢ uIoc 0 t₂,
      ENNReal.ofReal (|p.1 - p.2| ^ ((2 * a + 1) * (r + 1 : ℕ)) *
        (∏ l : Fin k, rpowPosPart (p.1 - y₁ l) a) *
        (∏ l : Fin k, rpowPosPart (p.2 - y₂ l) a)) < ⊤ := by
    rw [← ofReal_integral_eq_lintegral_ofReal h2d (Eventually.of_forall fun _ ↦
      mul_nonneg (mul_nonneg (rpow_nonneg (abs_nonneg _) _)
        (Finset.prod_nonneg fun _ _ ↦ rpowPosPart_nonneg _ _))
        (Finset.prod_nonneg fun _ _ ↦ rpowPosPart_nonneg _ _))]
    exact ENNReal.ofReal_lt_top
  exact lt_of_le_of_lt hle (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin)

/-- **Symmetric kernel contraction formula `(L_{t₁} ⊗_{r+1} L_{t₂})(y₁, y₂)`**: for
`-1 < a < -1/2`, `-1 < (r + 1 + k)(2a + 1)`, injective `y₁, y₂ : Fin k → ℝ`, and `t₁, t₂ : ℝ`,
`∫ x, K(t₁, append x y₁) * K(t₂, append x y₂)` equals `Β(-1 - 2a, a + 1)^(r+1)` times
`∫₀^{t₁} ∫₀^{t₂} |u₁ - u₂|^{(2a+1)(r+1)} ∏ (u₁ - y₁)_+^a (u₂ - y₂)_+^a`. -/
theorem integral_movingAvgPowerKernel_mul_append {r k : ℕ} {a : ℝ} (ha : -1 < a)
    (ha2 : a < -1 / 2) (hqa : -1 < ((r + 1 + k : ℕ) : ℝ) * (2 * a + 1)) (t₁ t₂ : ℝ)
    {y₁ y₂ : Fin k → ℝ} (hy₁ : Function.Injective y₁) (hy₂ : Function.Injective y₂) :
    ∫ x : Fin (r + 1) → ℝ,
      movingAvgPowerKernel (r + 1 + k) a t₁ (Fin.append x y₁) *
        movingAvgPowerKernel (r + 1 + k) a t₂ (Fin.append x y₂) =
      (ProbabilityTheory.beta (-1 - 2 * a) (a + 1)) ^ (r + 1) *
        ∫ u₁ in (0 : ℝ)..t₁, ∫ u₂ in (0 : ℝ)..t₂,
          |u₁ - u₂| ^ ((2 * a + 1) * (r + 1 : ℕ)) *
            (∏ l : Fin k, rpowPosPart (u₁ - y₁ l) a) *
            (∏ l : Fin k, rpowPosPart (u₂ - y₂ l) a) := by
  by_cases ht1 : t₁ = 0
  · subst ht1; simp [movingAvgPowerKernel_zero]
  by_cases ht2 : t₂ = 0
  · subst ht2; simp [movingAvgPowerKernel_zero]
  let F2d : ℝ × ℝ → ℝ := fun p ↦
    |p.1 - p.2| ^ ((2 * a + 1) * (r + 1 : ℕ)) *
      (∏ l : Fin k, rpowPosPart (p.1 - y₁ l) a) * (∏ l : Fin k, rpowPosPart (p.2 - y₂ l) a)
  have h2d := integrableOn_abs_sub_rpow_mul_rpowPosPart_prod ha ha2 hqa hy₁ hy₂ t₁ t₂
  have h2d_nn : ∀ p, 0 ≤ F2d p := fun p ↦ mul_nonneg
    (mul_nonneg (rpow_nonneg (abs_nonneg _) _)
      (Finset.prod_nonneg fun _ _ ↦ rpowPosPart_nonneg _ _))
    (Finset.prod_nonneg fun _ _ ↦ rpowPosPart_nonneg _ _)
  have hBnn : 0 ≤ ProbabilityTheory.beta (-1 - 2 * a) (a + 1) :=
    (ProbabilityTheory.beta_pos (by linarith) (by linarith)).le
  have hInt_lhs := integrable_movingAvgPowerKernel_mul_append ha ha2 hqa t₁ t₂ hy₁ hy₂
  have hlhs_abs : ∫ x : Fin (r + 1) → ℝ,
      |movingAvgPowerKernel (r + 1 + k) a t₁ (Fin.append x y₁) *
        movingAvgPowerKernel (r + 1 + k) a t₂ (Fin.append x y₂)| =
      (ProbabilityTheory.beta (-1 - 2 * a) (a + 1)) ^ (r + 1) *
        ∫ p : ℝ × ℝ in uIoc 0 t₁ ×ˢ uIoc 0 t₂, F2d p := by
    have hof_lhs : ENNReal.ofReal (∫ x : Fin (r + 1) → ℝ,
        |movingAvgPowerKernel (r + 1 + k) a t₁ (Fin.append x y₁) *
          movingAvgPowerKernel (r + 1 + k) a t₂ (Fin.append x y₂)|) =
        ENNReal.ofReal ((ProbabilityTheory.beta (-1 - 2 * a) (a + 1)) ^ (r + 1) *
          ∫ p : ℝ × ℝ in uIoc 0 t₁ ×ˢ uIoc 0 t₂, F2d p) := by
      rw [ofReal_integral_eq_lintegral_ofReal hInt_lhs.abs
        (Eventually.of_forall fun _ ↦ abs_nonneg _)]
      have hae : ∀ᵐ x : Fin (r + 1) → ℝ,
          ENNReal.ofReal |movingAvgPowerKernel (r + 1 + k) a t₁ (Fin.append x y₁) *
            movingAvgPowerKernel (r + 1 + k) a t₂ (Fin.append x y₂)| =
          (∫⁻ u₁ in uIoc 0 t₁, ENNReal.ofReal (∏ j, rpowPosPart (u₁ - Fin.append x y₁ j) a)) *
          (∫⁻ u₂ in uIoc 0 t₂, ENNReal.ofReal (∏ j, rpowPosPart (u₂ - Fin.append x y₂ j) a)) := by
        filter_upwards [ae_injective_append (r := r) hy₁, ae_injective_append (r := r) hy₂] with
          x hx1 hx2
        rw [abs_mul, ENNReal.ofReal_mul (abs_nonneg _),
          ofReal_abs_movingAvgPowerKernel_eq ha t₁ hx1,
          ofReal_abs_movingAvgPowerKernel_eq ha t₂ hx2]
      rw [lintegral_congr_ae hae, lintegral_movingAvgPowerKernel_prod_rhs ha ha2 t₁ t₂ y₁ y₂,
        ← ofReal_integral_eq_lintegral_ofReal h2d (Eventually.of_forall h2d_nn),
        ← ENNReal.ofReal_mul (pow_nonneg hBnn _)]
    exact (ENNReal.ofReal_eq_ofReal_iff
      (integral_nonneg fun _ ↦ abs_nonneg _)
      (mul_nonneg (pow_nonneg hBnn _)
        (setIntegral_nonneg (measurableSet_uIoc.prod measurableSet_uIoc) fun p _ ↦ h2d_nn p))).1
      hof_lhs
  have hrhs_set : ∫ p : ℝ × ℝ in uIoc 0 t₁ ×ˢ uIoc 0 t₂, F2d p =
      ∫ u₁ in uIoc (0 : ℝ) t₁, ∫ u₂ in uIoc (0 : ℝ) t₂, F2d (u₁, u₂) :=
    setIntegral_prod F2d h2d
  let sgn₁ : ℝ := if 0 ≤ t₁ then 1 else -1
  let sgn₂ : ℝ := if 0 ≤ t₂ then 1 else -1
  have hlhs_sgn : ∀ x : Fin (r + 1) → ℝ,
      movingAvgPowerKernel (r + 1 + k) a t₁ (Fin.append x y₁) *
        movingAvgPowerKernel (r + 1 + k) a t₂ (Fin.append x y₂) =
      (sgn₁ * sgn₂) * |movingAvgPowerKernel (r + 1 + k) a t₁ (Fin.append x y₁) *
        movingAvgPowerKernel (r + 1 + k) a t₂ (Fin.append x y₂)| := fun x ↦ by
    have hs : ∀ (t : ℝ) (ξ : Fin (r + 1 + k) → ℝ),
        movingAvgPowerKernel (r + 1 + k) a t ξ =
          (if 0 ≤ t then 1 else -1) * |movingAvgPowerKernel (r + 1 + k) a t ξ| := fun t ξ ↦ by
      by_cases ht : 0 ≤ t
      · simp [ht, abs_of_nonneg (movingAvgPowerKernel_nonneg_of_nonneg _ _ ht _)]
      · have hle : t ≤ 0 := (not_le.1 ht).le
        have hneg : movingAvgPowerKernel (r + 1 + k) a t ξ ≤ 0 := by
          rw [movingAvgPowerKernel_def, intervalIntegral.integral_of_ge hle]
          exact neg_nonpos.2 (setIntegral_nonneg measurableSet_Ioc fun _ _ ↦
            Finset.prod_nonneg fun _ _ ↦ rpowPosPart_nonneg _ _)
        simp [ht, abs_of_nonpos hneg]
    have h1_abs : ∀ t : ℝ, |(if 0 ≤ t then (1 : ℝ) else -1)| = 1 := fun t ↦ by
      split_ifs <;> norm_num
    dsimp [sgn₁, sgn₂]
    rw [hs t₁ _, hs t₂ _, abs_mul, abs_mul, abs_mul, h1_abs t₁, h1_abs t₂, one_mul, one_mul,
      abs_abs, abs_abs]
    ring
  have hrhs_sgn : ∫ u₁ in (0 : ℝ)..t₁, ∫ u₂ in (0 : ℝ)..t₂, F2d (u₁, u₂) =
      (sgn₁ * sgn₂) * ∫ u₁ in uIoc (0 : ℝ) t₁, ∫ u₂ in uIoc (0 : ℝ) t₂, F2d (u₁, u₂) := by
    have h1 : ∀ u₁ : ℝ, ∫ u₂ in (0 : ℝ)..t₂, F2d (u₁, u₂) =
        sgn₂ * ∫ u₂ in uIoc (0 : ℝ) t₂, F2d (u₁, u₂) := fun u₁ ↦ by
      dsimp [sgn₂]; split_ifs with ht
      · rw [one_mul, uIoc_of_le ht, intervalIntegral.integral_of_le ht]
      · have hle : t₂ ≤ 0 := (not_le.1 ht).le
        rw [uIoc_of_ge hle, intervalIntegral.integral_of_ge hle]; ring
    simp_rw [h1, intervalIntegral.integral_const_mul]
    have h2 : ∫ u₁ in (0 : ℝ)..t₁, ∫ u₂ in uIoc (0 : ℝ) t₂, F2d (u₁, u₂) =
        sgn₁ * ∫ u₁ in uIoc (0 : ℝ) t₁, ∫ u₂ in uIoc (0 : ℝ) t₂, F2d (u₁, u₂) := by
      dsimp [sgn₁]; split_ifs with ht
      · rw [one_mul, uIoc_of_le ht, intervalIntegral.integral_of_le ht]
      · have hle : t₁ ≤ 0 := (not_le.1 ht).le
        rw [uIoc_of_ge hle, intervalIntegral.integral_of_ge hle]; ring
    rw [h2]; ring
  have hfun_eq : (fun x : Fin (r + 1) → ℝ ↦
      movingAvgPowerKernel (r + 1 + k) a t₁ (Fin.append x y₁) *
        movingAvgPowerKernel (r + 1 + k) a t₂ (Fin.append x y₂)) =
      fun x : Fin (r + 1) → ℝ ↦
        (sgn₁ * sgn₂) * |movingAvgPowerKernel (r + 1 + k) a t₁ (Fin.append x y₁) *
          movingAvgPowerKernel (r + 1 + k) a t₂ (Fin.append x y₂)| :=
    funext hlhs_sgn
  calc ∫ x : Fin (r + 1) → ℝ,
        movingAvgPowerKernel (r + 1 + k) a t₁ (Fin.append x y₁) *
          movingAvgPowerKernel (r + 1 + k) a t₂ (Fin.append x y₂)
      = (sgn₁ * sgn₂) * ∫ x : Fin (r + 1) → ℝ,
          |movingAvgPowerKernel (r + 1 + k) a t₁ (Fin.append x y₁) *
            movingAvgPowerKernel (r + 1 + k) a t₂ (Fin.append x y₂)| := by
          rw [hfun_eq, integral_const_mul]
    _ = (sgn₁ * sgn₂) * ((ProbabilityTheory.beta (-1 - 2 * a) (a + 1)) ^ (r + 1) *
          ∫ u₁ in uIoc (0 : ℝ) t₁, ∫ u₂ in uIoc (0 : ℝ) t₂, F2d (u₁, u₂)) := by
          rw [hlhs_abs, hrhs_set]
    _ = (ProbabilityTheory.beta (-1 - 2 * a) (a + 1)) ^ (r + 1) *
          ∫ u₁ in (0 : ℝ)..t₁, ∫ u₂ in (0 : ℝ)..t₂, F2d (u₁, u₂) := by
          rw [hrhs_sgn]; ring

/-- Almost-everywhere version of `Real.integral_movingAvgPowerKernel_mul_append` on
`(Fin k → ℝ) × (Fin k → ℝ)`. -/
theorem ae_integral_movingAvgPowerKernel_mul_append {r k : ℕ} {a : ℝ} (ha : -1 < a)
    (ha2 : a < -1 / 2) (hqa : -1 < ((r + 1 + k : ℕ) : ℝ) * (2 * a + 1)) (t₁ t₂ : ℝ) :
    ∀ᵐ p : (Fin k → ℝ) × (Fin k → ℝ),
      ∫ x : Fin (r + 1) → ℝ,
        movingAvgPowerKernel (r + 1 + k) a t₁ (Fin.append x p.1) *
          movingAvgPowerKernel (r + 1 + k) a t₂ (Fin.append x p.2) =
        (ProbabilityTheory.beta (-1 - 2 * a) (a + 1)) ^ (r + 1) *
          ∫ u₁ in (0 : ℝ)..t₁, ∫ u₂ in (0 : ℝ)..t₂,
            |u₁ - u₂| ^ ((2 * a + 1) * (r + 1 : ℕ)) *
              (∏ l : Fin k, rpowPosPart (u₁ - p.1 l) a) *
              (∏ l : Fin k, rpowPosPart (u₂ - p.2 l) a) := by
  have hy₁ : ∀ᵐ p : (Fin k → ℝ) × (Fin k → ℝ), Function.Injective p.1 := by
    rw [Measure.volume_eq_prod]
    exact QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst
      (ae_iff.2 (by simpa using volume_not_injective_eq_zero k))
  have hy₂ : ∀ᵐ p : (Fin k → ℝ) × (Fin k → ℝ), Function.Injective p.2 := by
    rw [Measure.volume_eq_prod]
    exact QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd
      (ae_iff.2 (by simpa using volume_not_injective_eq_zero k))
  filter_upwards [hy₁, hy₂] with p h1 h2
  exact integral_movingAvgPowerKernel_mul_append ha ha2 hqa t₁ t₂ h1 h2

/-- Exact 2D power-kernel evaluation: for `-1 < γ` and all `t₁, t₂ : ℝ`,
`∫ u₁ in 0..t₁, ∫ u₂ in 0..t₂, |u₁ - u₂| ^ γ` equals
`(|t₁| ^ (γ + 2) + |t₂| ^ (γ + 2) - |t₁ - t₂| ^ (γ + 2)) / ((γ + 1) * (γ + 2))`. -/
theorem integral_abs_sub_rpow_eq {γ : ℝ} (hγ : -1 < γ) (t₁ t₂ : ℝ) :
    ∫ u₁ in (0 : ℝ)..t₁, ∫ u₂ in (0 : ℝ)..t₂, |u₁ - u₂| ^ γ =
      (|t₁| ^ (γ + 2) + |t₂| ^ (γ + 2) - |t₁ - t₂| ^ (γ + 2)) / ((γ + 1) * (γ + 2)) := by
  let F₀ : ℝ → ℝ := fun w ↦
    if 0 ≤ w then w ^ (γ + 1) / (γ + 1) else -((-w) ^ (γ + 1) / (γ + 1))
  let H₀ : ℝ → ℝ := fun w ↦ |w| ^ (γ + 2) / ((γ + 1) * (γ + 2))
  have hγ1 : 0 < γ + 1 := by linarith
  have hγ2 : 0 < γ + 2 := by linarith
  have h0_val : ∀ u : ℝ, ∫ w in (0 : ℝ)..u, |w| ^ γ = F₀ u := fun u ↦ by
    rcases le_or_gt 0 u with hu | hu
    · simp only [F₀, hu, ↓reduceIte]
      calc ∫ w in (0 : ℝ)..u, |w| ^ γ
          = ∫ w in (0 : ℝ)..u, w ^ γ := intervalIntegral.integral_congr_ae
              (Eventually.of_forall fun w hw ↦ by rw [uIoc_of_le hu] at hw; rw [abs_of_pos hw.1])
        _ = (u ^ (γ + 1) - (0 : ℝ) ^ (γ + 1)) / (γ + 1) := integral_rpow (Or.inl hγ)
        _ = u ^ (γ + 1) / (γ + 1) := by rw [zero_rpow hγ1.ne', sub_zero]
    · simp only [F₀, hu.not_ge, ↓reduceIte]
      have hcomp := intervalIntegral.integral_comp_neg (a := 0) (b := -u) (fun w : ℝ ↦ |w| ^ γ)
      simp only [neg_zero, neg_neg, abs_neg] at hcomp
      rw [intervalIntegral.integral_symm, ← hcomp]
      congr 1
      calc ∫ w in (0 : ℝ)..(-u), |w| ^ γ
          = ∫ w in (0 : ℝ)..(-u), w ^ γ := intervalIntegral.integral_congr_ae
              (Eventually.of_forall fun w hw ↦ by
                rw [uIoc_of_le (by linarith)] at hw; rw [abs_of_pos hw.1])
        _ = ((-u) ^ (γ + 1) - (0 : ℝ) ^ (γ + 1)) / (γ + 1) := integral_rpow (Or.inl hγ)
        _ = (-u) ^ (γ + 1) / (γ + 1) := by rw [zero_rpow hγ1.ne', sub_zero]
  have hpos_int : ∀ a b : ℝ, IntervalIntegrable (fun w : ℝ ↦ |w| ^ γ) volume a b := fun a b ↦ by
    have h0 : ∀ c : ℝ, IntervalIntegrable (fun w : ℝ ↦ |w| ^ γ) volume 0 c := fun c ↦ by
      rcases le_total 0 c with hc | hc
      · exact (intervalIntegral.intervalIntegrable_rpow' hγ).congr_uIoo fun w hw ↦ by
          rw [uIoo_of_le hc] at hw; rw [abs_of_pos hw.1]
      · rw [IntervalIntegrable.iff_comp_neg, neg_zero]
        exact (intervalIntegral.intervalIntegrable_rpow' hγ).congr_uIoo fun w hw ↦ by
          rw [uIoo_of_le (by linarith)] at hw; rw [abs_neg, abs_of_pos hw.1]
    exact (h0 a).symm.trans (h0 b)
  have hinner : ∀ u₁ : ℝ, ∫ u₂ in (0 : ℝ)..t₂, |u₁ - u₂| ^ γ = F₀ u₁ - F₀ (u₁ - t₂) := fun u₁ ↦ by
    have hcomp := intervalIntegral.integral_comp_sub_left
      (fun w : ℝ ↦ |w| ^ γ) u₁ (a := 0) (b := t₂)
    rw [sub_zero] at hcomp
    rw [hcomp,
      ← intervalIntegral.integral_interval_sub_left (hpos_int 0 u₁) (hpos_int 0 (u₁ - t₂)),
      h0_val u₁, h0_val (u₁ - t₂)]
  have hH_deriv : ∀ w : ℝ, HasDerivAt H₀ (F₀ w) w := fun w ↦ by
    rcases lt_trichotomy w 0 with hw | rfl | hw
    · have hev : H₀ =ᶠ[𝓝 w] fun x ↦ (-x) ^ (γ + 2) / ((γ + 1) * (γ + 2)) := by
        filter_upwards [eventually_lt_nhds hw] with x hx
        simp [H₀, abs_of_neg hx]
      refine (((hasDerivAt_neg w).rpow_const (Or.inl (neg_ne_zero.mpr hw.ne))).div_const _
        |>.congr_of_eventuallyEq hev).congr_deriv ?_
      simp only [F₀, hw.not_ge, ↓reduceIte, show γ + 2 - 1 = γ + 1 by ring]
      field_simp
    · rw [show F₀ 0 = 0 by simp [F₀, zero_rpow hγ1.ne'], hasDerivAt_iff_tendsto_slope]
      have h1 : Tendsto (fun x : ℝ ↦ |x| ^ (γ + 1) / ((γ + 1) * (γ + 2))) (𝓝[≠] 0) (𝓝 0) := by
        have hc : ContinuousAt (fun x : ℝ ↦ |x| ^ (γ + 1) / ((γ + 1) * (γ + 2))) 0 :=
          ((continuous_abs.rpow_const fun _ ↦ Or.inr hγ1.le).div_const _).continuousAt
        simpa [zero_rpow hγ1.ne'] using hc.tendsto.mono_left nhdsWithin_le_nhds
      have hlim : Tendsto (fun x : ℝ ↦ |x| ^ (γ + 1) / ((γ + 1) * (γ + 2)) * (|x| / x))
          (𝓝[≠] 0) (𝓝 0) := by
        refine tendsto_zero_iff_norm_tendsto_zero.2
          (squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ h1)
        filter_upwards [self_mem_nhdsWithin] with x (hx : x ≠ 0)
        have hnorm : ‖|x| ^ (γ + 1) / ((γ + 1) * (γ + 2)) * (|x| / x)‖ =
            |x| ^ (γ + 1) / ((γ + 1) * (γ + 2)) := by
          rw [Real.norm_eq_abs, abs_mul, abs_div (|x|) x, abs_abs,
            div_self (abs_pos.mpr hx).ne', mul_one,
            abs_of_nonneg (div_nonneg (rpow_nonneg (abs_nonneg _) _) (mul_pos hγ1 hγ2).le)]
        exact hnorm.le
      refine hlim.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x (hx : x ≠ 0)
      have hx0 : |x| ≠ 0 := (abs_pos.mpr hx).ne'
      simp only [slope_def_field, sub_zero, H₀, abs_zero, zero_rpow hγ2.ne', zero_div]
      have hxpow : |x| ^ (γ + 2) = |x| ^ (γ + 1) * |x| := by
        rw [show γ + 2 = (γ + 1) + 1 by ring, rpow_add_one hx0]
      rw [hxpow]
      simp only [div_eq_mul_inv]
      ring
    · have hev : H₀ =ᶠ[𝓝 w] fun x ↦ x ^ (γ + 2) / ((γ + 1) * (γ + 2)) := by
        filter_upwards [eventually_gt_nhds hw] with x hx
        simp [H₀, abs_of_pos hx]
      refine ((hasDerivAt_id w).rpow_const (Or.inl hw.ne') |>.div_const _).congr_of_eventuallyEq
        hev |>.congr_deriv ?_
      simp [F₀, hw.le, show γ + 2 - 1 = γ + 1 by ring]; field_simp
  have hF_cont : Continuous F₀ := by
    have hcont : Continuous
        (fun w : ℝ ↦ if w ≤ 0 then -((-w) ^ (γ + 1) / (γ + 1)) else w ^ (γ + 1) / (γ + 1)) :=
      Continuous.if (fun w hw ↦ by
        rw [show {x : ℝ | x ≤ 0} = Iic 0 from rfl, frontier_Iic, mem_singleton_iff] at hw
        simp [hw, zero_rpow hγ1.ne'])
        (((continuous_neg.rpow_const fun _ ↦ Or.inr hγ1.le).div_const _).neg)
        ((continuous_id.rpow_const fun _ ↦ Or.inr hγ1.le).div_const _)
    refine hcont.congr fun w ↦ ?_
    rcases lt_trichotomy w 0 with hw | rfl | hw
    · simp [F₀, hw.le, hw.not_ge]
    · simp [F₀, zero_rpow hγ1.ne']
    · simp [F₀, hw.le, not_le.2 hw]
  have hIntF1 : IntervalIntegrable F₀ volume 0 t₁ := hF_cont.intervalIntegrable 0 t₁
  have hIntF2 : IntervalIntegrable (fun u₁ ↦ F₀ (u₁ - t₂)) volume 0 t₁ :=
    (hF_cont.comp (continuous_id.sub continuous_const)).intervalIntegrable 0 t₁
  have hIntF2' : IntervalIntegrable (fun x ↦ F₀ (x - t₂) * 1) volume 0 t₁ := by
    simpa only [mul_one] using hIntF2
  simp_rw [hinner]
  have hsub2 := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ ↦ (hH_deriv (x - t₂)).comp x ((hasDerivAt_id x).sub_const t₂)) hIntF2'
  simp only [mul_one, Function.comp_def, id_eq] at hsub2
  rw [intervalIntegral.integral_sub hIntF1 hIntF2,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hH_deriv x) hIntF1, hsub2]
  have hH0 : H₀ 0 = 0 := by simp [H₀, zero_rpow hγ2.ne']
  have hHneg : H₀ (-t₂) = H₀ t₂ := by simp [H₀, abs_neg]
  rw [zero_sub, hH0, hHneg, sub_zero]
  dsimp [H₀]
  ring

/-- **Exact `L²(ℝ^q)` inner product of `Real.movingAvgPowerKernel`**:
for `-1 < a < -1/2`, `-1 < q * (2 * a + 1)`, and `t₁, t₂ : ℝ`,
`∫ ξ, K(t₁, ξ) * K(t₂, ξ) = Β(-1 - 2a, a + 1)^q *`
`(|t₁|^(γ+2) + |t₂|^(γ+2) - |t₁ - t₂|^(γ+2)) / ((γ+1)(γ+2))` where `γ = q * (2 * a + 1)`. -/
theorem integral_movingAvgPowerKernel_mul {q : ℕ} {a : ℝ} (ha : -1 < a) (ha2 : a < -1 / 2)
    (hqa : -1 < (q : ℝ) * (2 * a + 1)) (t₁ t₂ : ℝ) :
    ∫ ξ : Fin q → ℝ, movingAvgPowerKernel q a t₁ ξ * movingAvgPowerKernel q a t₂ ξ =
      (ProbabilityTheory.beta (-1 - 2 * a) (a + 1)) ^ q *
        ((|t₁| ^ ((q : ℝ) * (2 * a + 1) + 2) + |t₂| ^ ((q : ℝ) * (2 * a + 1) + 2) -
          |t₁ - t₂| ^ ((q : ℝ) * (2 * a + 1) + 2)) /
          (((q : ℝ) * (2 * a + 1) + 1) * ((q : ℝ) * (2 * a + 1) + 2))) := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · simp only [Nat.cast_zero, zero_mul, zero_add, pow_zero, one_mul]
    have hdirac : ∫ ξ : Fin 0 → ℝ, movingAvgPowerKernel 0 a t₁ ξ * movingAvgPowerKernel 0 a t₂ ξ =
        t₁ * t₂ := by
      rw [Measure.volume_pi_eq_dirac, integral_dirac]
      simp
    rw [hdirac]
    have hsq : |t₁| ^ (2 : ℝ) + |t₂| ^ (2 : ℝ) - |t₁ - t₂| ^ (2 : ℝ) =
        t₁ ^ 2 + t₂ ^ 2 - (t₁ - t₂) ^ 2 := by
      simp [sq_abs]
    rw [hsq]; ring
  · obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero hq.ne'
    subst hr
    have hcon := integral_movingAvgPowerKernel_mul_append (r := r) (k := 0) ha ha2
      (by simpa using hqa) t₁ t₂ (y₁ := Fin.elim0) (y₂ := Fin.elim0)
      (Function.injective_of_subsingleton Fin.elim0)
      (Function.injective_of_subsingleton Fin.elim0)
    have hlhs : ∫ ξ : Fin (r + 1) → ℝ,
        movingAvgPowerKernel (r + 1) a t₁ ξ * movingAvgPowerKernel (r + 1) a t₂ ξ =
        ∫ x : Fin (r + 1) → ℝ,
          movingAvgPowerKernel (r + 1 + 0) a t₁ (Fin.append x Fin.elim0) *
            movingAvgPowerKernel (r + 1 + 0) a t₂ (Fin.append x Fin.elim0) := by
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      have heq : ∀ t, movingAvgPowerKernel (r + 1 + 0) a t (Fin.append x Fin.elim0) =
          movingAvgPowerKernel (r + 1) a t x := fun t ↦ by
        simp only [movingAvgPowerKernel_def, Fin.append_elim0]
        exact intervalIntegral.integral_congr fun _ _ ↦
          Fintype.prod_equiv (finCongr (Nat.add_zero (r + 1))) _ _ fun _ ↦ rfl
      dsimp only
      rw [heq t₁, heq t₂]
    rw [hlhs, hcon]
    simp only [Fin.prod_univ_zero, mul_one, mul_comm (2 * a + 1) ((r + 1 : ℕ) : ℝ)]
    rw [integral_abs_sub_rpow_eq (by simpa using hqa)]

/-- Intended-domain non-vacuity witness: for `-1 < a < -1/2` and `-1 < q * (2 * a + 1)`,
the squared `L²` norm of `Real.movingAvgPowerKernel q a 1` is strictly positive. -/
theorem integral_movingAvgPowerKernel_sq_one_pos {q : ℕ} {a : ℝ} (ha : -1 < a)
    (ha2 : a < -1 / 2) (hqa : -1 < (q : ℝ) * (2 * a + 1)) :
    0 < ∫ ξ : Fin q → ℝ, (movingAvgPowerKernel q a 1 ξ) ^ 2 := by
  have h := integral_movingAvgPowerKernel_mul ha ha2 hqa 1 1
  simp only [sq] at h ⊢
  rw [h]
  have hB : 0 < ProbabilityTheory.beta (-1 - 2 * a) (a + 1) :=
    ProbabilityTheory.beta_pos (by linarith) (by linarith)
  have h1 : 0 < (q : ℝ) * (2 * a + 1) + 1 := by linarith
  have h2 : 0 < (q : ℝ) * (2 * a + 1) + 2 := by linarith
  have h0 : |(1 : ℝ) - 1| ^ ((q : ℝ) * (2 * a + 1) + 2) = 0 := by
    simp [zero_rpow h2.ne']
  rw [h0]
  norm_num
  positivity

section Witnesses

/-- Base-case witness: the Hermite order-`1` fBm kernel (`q = 1, a = -3/4`) lies in `L²(ℝ¹)`. -/
theorem memLp_movingAvgPowerKernel_one_neg_three_fourths (t : ℝ) :
    MemLp (movingAvgPowerKernel 1 (-3 / 4) t) 2 volume :=
  movingAvgPowerKernel_memLp (by norm_num) (by norm_num) (by norm_num) t

/-- Order-`2` Rosenblatt kernel (`q = 2, a = -5/8`) lies in `L²(ℝ²)` with positive squared norm. -/
theorem integral_movingAvgPowerKernel_sq_two_pos :
    0 < ∫ ξ : Fin 2 → ℝ, (movingAvgPowerKernel 2 (-5 / 8) 1 ξ) ^ 2 :=
  integral_movingAvgPowerKernel_sq_one_pos (q := 2) (by norm_num) (by norm_num) (by norm_num)

end Witnesses

end Real

end

end
