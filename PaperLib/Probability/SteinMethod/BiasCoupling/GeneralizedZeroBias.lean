module

public import PaperLib.Probability.SteinMethod.ZeroBias.Wasserstein

import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Pushforward
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Generalized Zero-Bias and Non-Zero-Bias Transformations

Döbler's generalized zero-bias (`μ^{gz}`) and non-zero-bias (`μ^{nz}`) transformations extend
Goldstein and Reinert's zero-bias calculus to square-integrable Borel probability measures on `ℝ`
without assuming zero mean.

## Main declarations

* **Generalized zero-bias**: `ProbabilityTheory.IsGenZeroBiasMeasure`,
  `ProbabilityTheory.HasGenZeroBiasLaw`, `ProbabilityTheory.genZeroBiasDensity`,
  `ProbabilityTheory.genZeroBiasMeasure`,
  `ProbabilityTheory.isProbabilityMeasure_genZeroBiasMeasure`,
  `ProbabilityTheory.integral_mul_sub_apply_zero_eq_integral_deriv_genZeroBiasMeasure`,
  `ProbabilityTheory.isGenZeroBiasMeasure_iff_eq_genZeroBiasMeasure`,
  `ProbabilityTheory.genZeroBiasMeasure_eq_zeroBiasMeasure`,
  `ProbabilityTheory.ae_nonneg_genZeroBiasMeasure`,
  `ProbabilityTheory.genZeroBiasMeasure_map_const_mul`,
  `ProbabilityTheory.integral_abs_pow_genZeroBiasMeasure`,
  `ProbabilityTheory.integral_pow_genZeroBiasMeasure`,
  `ProbabilityTheory.integral_abs_genZeroBiasMeasure`,
  `ProbabilityTheory.genZeroBiasMeasure_bernoulli`,
  `ProbabilityTheory.integral_abs_one_sub_genZeroBiasMeasure_bernoulli`.
* **Non-zero-bias & `W₁` bound**: `ProbabilityTheory.IsNonZeroBiasMeasure`,
  `ProbabilityTheory.HasNonZeroBiasLaw`, `ProbabilityTheory.nonZeroBiasDensity`,
  `ProbabilityTheory.nonZeroBiasMeasure`,
  `ProbabilityTheory.nonZeroBiasMeasure_eq_map_zeroBiasMeasure`,
  `ProbabilityTheory.isProbabilityMeasure_nonZeroBiasMeasure`,
  `ProbabilityTheory.isNonZeroBiasMeasure_iff_eq_nonZeroBiasMeasure`,
  `ProbabilityTheory.integral_sub_mul_eq_variance_mul_integral_deriv_nonZeroBiasMeasure`,
  `ProbabilityTheory.nonZeroBiasMeasure_eq_zeroBiasMeasure`,
  `ProbabilityTheory.ae_nonneg_nonZeroBiasMeasure`,
  `ProbabilityTheory.nonZeroBiasMeasure_map_const_mul`,
  `ProbabilityTheory.nonZeroBiasMeasure_map_add_const`,
  `ProbabilityTheory.integral_abs_nonZeroBiasMeasure`,
  `ProbabilityTheory.nonZeroBiasMeasure_gaussianReal`,
  `ProbabilityTheory.nonZeroBiasMeasure_eq_self_iff_eq_gaussianReal`,
  `ProbabilityTheory.wassersteinEDist_one_gaussianReal_le_two_mul_nonZeroBiasMeasure`.
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ContDiff ENNReal MeasureTheory NNReal Topology

namespace ProbabilityTheory

/-! ### Shared Kernels and Integration Helpers -/
section Helpers

private lemma eq_of_forall_contDiff_deriv_integral_eq {ν₁ ν₂ : Measure ℝ}
    [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂]
    (heq : ∀ f : ℝ → ℝ, ContDiff ℝ 1 f → (∃ B, ∀ x, |deriv f x| ≤ B) →
      ∫ y, deriv f y ∂ν₁ = ∫ y, deriv f y ∂ν₂) : ν₁ = ν₂ := by
  have hcont_bdd : ∀ g : ℝ → ℝ, Continuous g → (∃ B, ∀ y, |g y| ≤ B) →
      ∫ y, g y ∂ν₁ = ∫ y, g y ∂ν₂ := by
    rintro g hg ⟨B, hB⟩; let f : ℝ → ℝ := fun x ↦ ∫ y in (0 : ℝ)..x, g y
    have hfd : ∀ x, HasDerivAt f (g x) x := fun x ↦
      intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable 0 x)
        (hg.stronglyMeasurableAtFilter _ _) hg.continuousAt
    have hder : deriv f = g := funext fun x ↦ (hfd x).deriv
    have hfc1 : ContDiff ℝ 1 f :=
      contDiff_one_iff_deriv.mpr ⟨fun x ↦ (hfd x).differentiableAt, hder ▸ hg⟩
    simpa only [hder] using heq f hfc1 ⟨B, fun x ↦ by rw [hder]; exact hB x⟩
  refine Measure.ext_of_charFun (funext fun t ↦ ?_); rw [charFun_apply_real, charFun_apply_real]
  have hexp_eq : ∀ ρ : Measure ℝ, [IsProbabilityMeasure ρ] →
      (∫ y, Complex.exp ((t : ℂ) * (y : ℂ) * Complex.I) ∂ρ) =
        ((∫ y, cos (t * y) ∂ρ : ℝ) : ℂ) + ((∫ y, sin (t * y) ∂ρ : ℝ) : ℂ) * Complex.I := by
    intro ρ _
    have hc : Integrable (fun y : ℝ ↦ ((cos (t * y) : ℝ) : ℂ)) ρ :=
      (Integrable.of_bound (by fun_prop : Continuous fun y ↦ cos (t * y)).aestronglyMeasurable 1
        (ae_of_all _ fun y ↦ by simpa [Real.norm_eq_abs] using abs_cos_le_one (t * y))).ofReal
    have hs : Integrable (fun y : ℝ ↦ ((sin (t * y) : ℝ) : ℂ)) ρ :=
      (Integrable.of_bound (by fun_prop : Continuous fun y ↦ sin (t * y)).aestronglyMeasurable 1
        (ae_of_all _ fun y ↦ by simpa [Real.norm_eq_abs] using abs_sin_le_one (t * y))).ofReal
    rw [show (fun y : ℝ ↦ Complex.exp ((t : ℂ) * (y : ℂ) * Complex.I)) =
        fun y : ℝ ↦ ((cos (t * y) : ℝ) : ℂ) + ((sin (t * y) : ℝ) : ℂ) * Complex.I from
        funext fun y ↦ by
          rw [show (t : ℂ) * (y : ℂ) * Complex.I = (((t * y : ℝ) : ℂ) * Complex.I) by
            push_cast; ring, Complex.exp_mul_I]; simp [Complex.ofReal_cos, Complex.ofReal_sin],
      integral_add hc (hs.mul_const Complex.I), integral_mul_const,
      integral_complex_ofReal, integral_complex_ofReal]
  rw [hexp_eq ν₁, hexp_eq ν₂,
    hcont_bdd (fun y ↦ cos (t * y)) (by fun_prop) ⟨1, fun y ↦ abs_cos_le_one (t * y)⟩,
    hcont_bdd (fun y ↦ sin (t * y)) (by fun_prop) ⟨1, fun y ↦ abs_sin_le_one (t * y)⟩]

private lemma memLp_two_id_of_integrable_abs_pow_add_two {μ : Measure ℝ} [IsFiniteMeasure μ]
    {m : ℕ} (hm_int : Integrable (fun x : ℝ ↦ |x| ^ (m + 2)) μ) : MemLp id 2 μ := by
  refine (memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).mpr ?_
  refine ((integrable_const 1).add hm_int).mono' (by fun_prop) (ae_of_all _ fun x ↦ ?_)
  simp only [id_eq, Real.norm_eq_abs, Pi.add_apply]
  have hnn : 0 ≤ |x| ^ (m + 2) := pow_nonneg (abs_nonneg x) _
  rw [abs_of_nonneg (sq_nonneg |x|)]
  rcases le_or_gt |x| 1 with hx | hx
  · linarith [show |x| ^ 2 ≤ 1 by nlinarith [abs_nonneg x]]
  · linarith [pow_le_pow_right₀ hx.le (by omega : 2 ≤ m + 2)]

private lemma isProbabilityMeasure_map_linear {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {f : ℝ → ℝ} (hf : Measurable f) : IsProbabilityMeasure (μ.map f) :=
  ⟨by rw [Measure.map_apply hf MeasurableSet.univ]; simp⟩

private lemma lipschitzWith_of_contDiff_deriv_le {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) {B : ℝ}
    (hB : ∀ x, |deriv f x| ≤ B) : LipschitzWith ⟨max 0 B, le_max_left 0 B⟩ f := by
  let L : ℝ≥0 := ⟨max 0 B, le_max_left 0 B⟩
  exact lipschitzWith_of_nnNorm_deriv_le (C := L) hf.differentiable_one fun w ↦ by
    rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs]; exact (hB w).trans (le_max_right 0 B)

private lemma integrable_mul_sub_apply_zero_of_lipschitzWith {μ : Measure ℝ}
    (h2 : MemLp id 2 μ) {K : ℝ≥0} {g : ℝ → ℝ} (hg : LipschitzWith K g) :
    Integrable (fun x ↦ x * (g x - g 0)) μ := by
  refine (h2.integrable_sq.const_mul (K : ℝ)).mono'
    (continuous_id.mul (hg.continuous.sub continuous_const)).aestronglyMeasurable
    (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul]
  have hd := hg.dist_le_mul x 0; rw [Real.dist_eq, Real.dist_eq, sub_zero] at hd
  calc |x| * |g x - g 0| ≤ |x| * ((K : ℝ) * |x|) := mul_le_mul_of_nonneg_left hd (abs_nonneg x)
    _ = (K : ℝ) * x ^ 2 := by rw [← sq_abs]; ring

private lemma memLp_two_map_sub {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h2 : MemLp id 2 μ) (m : ℝ) : MemLp id 2 (μ.map (fun x ↦ x - m)) := by
  rw [memLp_map_measure_iff aestronglyMeasurable_id (by fun_prop)]; exact h2.sub (memLp_const m)

private lemma integral_id_map_sub {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h2 : MemLp id 2 μ) : ∫ z, z ∂(μ.map (fun x ↦ x - ∫ u, u ∂μ)) = 0 := by
  rw [integral_map (by fun_prop) (by fun_prop)]
  have hid : Integrable (fun x : ℝ ↦ x) μ := h2.integrable one_le_two
  rw [integral_sub hid (integrable_const _), integral_const]; simp

private lemma integral_sq_map_sub (μ : Measure ℝ) :
    ∫ z, z ^ 2 ∂(μ.map (fun x ↦ x - ∫ u, u ∂μ)) = variance id μ := by
  rw [integral_map (by fun_prop) (by fun_prop), variance_eq_integral aemeasurable_id]; simp

private lemma setIntegral_Ioi_map_sub {μ : Measure ℝ} (m y : ℝ) :
    ∫ z in Ioi (y - m), z ∂(μ.map (fun x ↦ x - m)) = ∫ x in Ioi y, (x - m) ∂μ := by
  have hm : AEStronglyMeasurable ((Ioi (y - m)).indicator (fun z : ℝ ↦ z))
      (μ.map (fun x ↦ x - m)) :=
    (measurable_id.indicator measurableSet_Ioi).aestronglyMeasurable
  rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi,
    integral_map (by fun_prop) hm]
  exact integral_congr_ae (ae_of_all _ fun x ↦ by simp [Set.indicator_apply, mem_Ioi])

private lemma ae_nonneg_withDensity_of_zero_Iio {d : ℝ → ℝ} (h0 : ∀ y ∈ Iio (0 : ℝ), d y = 0) :
    ∀ᵐ y ∂(volume.withDensity fun y ↦ ENNReal.ofReal (d y)), 0 ≤ y := by
  rw [ae_iff]; simp only [not_le]
  change (volume.withDensity fun y ↦ ENNReal.ofReal (d y)) (Iio 0) = 0
  rw [withDensity_apply _ measurableSet_Iio,
    setLIntegral_congr_fun measurableSet_Iio (fun y hy ↦ by rw [h0 y hy, ENNReal.ofReal_zero])]
  simp

private def tailKernel (w g₁ g₂ : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  if 0 ≤ p.2 then if p.2 < p.1 then w p.1 * g₁ p.2 else 0
  else if p.1 ≤ p.2 then w p.1 * g₂ p.2 else 0

private lemma measurable_tailKernel {w g₁ g₂ : ℝ → ℝ} (hw : Measurable w)
    (hg₁ : Measurable g₁) (hg₂ : Measurable g₂) : Measurable (tailKernel w g₁ g₂) :=
  Measurable.ite (measurableSet_Ici.preimage measurable_snd)
    (Measurable.ite (measurableSet_lt measurable_snd measurable_fst)
      ((hw.comp measurable_fst).mul (hg₁.comp measurable_snd)) measurable_const)
    (Measurable.ite (measurableSet_le measurable_fst measurable_snd)
      ((hw.comp measurable_fst).mul (hg₂.comp measurable_snd)) measurable_const)

private lemma tailKernel_snd_eq_indicator (w g₁ g₂ : ℝ → ℝ) (x : ℝ) :
    (0 ≤ x → (fun y ↦ tailKernel w g₁ g₂ (x, y)) = (Ico 0 x).indicator (fun y ↦ w x * g₁ y)) ∧
      (x < 0 → (fun y ↦ tailKernel w g₁ g₂ (x, y)) =
        (Ico x 0).indicator (fun y ↦ w x * g₂ y)) := by
  refine ⟨fun _ ↦ ?_, fun _ ↦ ?_⟩ <;> (ext y; simp only [tailKernel])
  · split_ifs with hy0 hyx
    · rw [Set.indicator_of_mem (⟨hy0, hyx⟩ : y ∈ Ico 0 x)]
    · rw [Set.indicator_of_notMem (fun h : y ∈ Ico 0 x ↦ hyx h.2)]
    · linarith
    · rw [Set.indicator_of_notMem (fun h : y ∈ Ico 0 x ↦ hy0 h.1)]
  · split_ifs with hy0 _ hxy
    · linarith
    · rw [Set.indicator_of_notMem (fun h : y ∈ Ico x 0 ↦ hy0.not_gt h.2)]
    · rw [Set.indicator_of_mem (⟨hxy, not_le.mp hy0⟩ : y ∈ Ico x 0)]
    · rw [Set.indicator_of_notMem (fun h : y ∈ Ico x 0 ↦ hxy h.1)]

private lemma integrable_tailKernel_snd {w g₁ g₂ : ℝ → ℝ}
    (hg₁ : Continuous g₁) (hg₂ : Continuous g₂) (x : ℝ) :
    Integrable (fun y ↦ tailKernel w g₁ g₂ (x, y)) volume := by
  rcases le_or_gt 0 x with hx | hx
  · rw [(tailKernel_snd_eq_indicator w g₁ g₂ x).1 hx, integrable_indicator_iff measurableSet_Ico]
    exact (continuous_const.mul hg₁).integrableOn_Icc.mono_set Ico_subset_Icc_self
  · rw [(tailKernel_snd_eq_indicator w g₁ g₂ x).2 hx, integrable_indicator_iff measurableSet_Ico]
    exact (continuous_const.mul hg₂).integrableOn_Icc.mono_set Ico_subset_Icc_self

private lemma integrable_tailKernel_of_bounded {μ : Measure ℝ} {w g : ℝ → ℝ}
    (hw : Measurable w) (hg : Measurable g) {B : ℝ} (hB : ∀ y, |g y| ≤ B)
    (hint : Integrable (fun x ↦ |w x| * |x|) μ) :
    Integrable (tailKernel w g (fun y ↦ -g y)) (μ.prod volume) := by
  let K := tailKernel w g (fun y ↦ -g y)
  let K₁ := tailKernel (fun x ↦ |w x|) (fun _ ↦ (1 : ℝ)) (fun _ ↦ 1)
  have hm := measurable_tailKernel hw hg hg.neg
  have hle : ∀ x y, ‖K (x, y)‖ ≤ max 0 B * K₁ (x, y) := fun x y ↦ by
    dsimp only [K, K₁, tailKernel]; split_ifs
    · rw [Real.norm_eq_abs, abs_mul, mul_one, mul_comm (max 0 B)]
      exact mul_le_mul_of_nonneg_left ((hB y).trans (le_max_right 0 B)) (abs_nonneg _)
    · simp
    · rw [Real.norm_eq_abs, abs_mul, abs_neg, mul_one, mul_comm (max 0 B)]
      exact mul_le_mul_of_nonneg_left ((hB y).trans (le_max_right 0 B)) (abs_nonneg _)
    · simp
  have hint_K₁ : ∀ x, Integrable (fun y ↦ K₁ (x, y)) volume :=
    integrable_tailKernel_snd continuous_const continuous_const
  refine (integrable_prod_iff hm.aestronglyMeasurable).mpr ⟨ae_of_all _ fun x ↦ ?_, ?_⟩
  · exact ((hint_K₁ x).const_mul (max 0 B)).mono'
      (hm.comp measurable_prodMk_left).aestronglyMeasurable (ae_of_all _ fun y ↦ hle x y)
  · have haesm : AEStronglyMeasurable (fun x ↦ ∫ y, ‖K (x, y)‖ ∂volume) μ :=
      (measurable_tailKernel (continuous_abs.measurable.comp hw)
        (continuous_abs.measurable.comp hg) (continuous_abs.measurable.comp hg)).stronglyMeasurable
        |>.integral_prod_right'.aestronglyMeasurable.congr (ae_of_all _ fun x ↦
          integral_congr_ae (ae_of_all _ fun y ↦ by
            dsimp only [K, tailKernel]; split_ifs <;> simp [Real.norm_eq_abs]))
    refine (hint.const_mul (max 0 B)).mono' haesm (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    have hK₁_val : ∫ y, K₁ (x, y) ∂volume = |w x| * |x| := by
      rcases le_or_gt 0 x with hx | hx
      · rw [(tailKernel_snd_eq_indicator _ _ _ x).1 hx, integral_indicator measurableSet_Ico,
          integral_const_mul, MeasureTheory.integral_Ico_eq_integral_Ioc,
          ← intervalIntegral.integral_of_le hx]; simp [abs_of_nonneg hx]
      · rw [(tailKernel_snd_eq_indicator _ _ _ x).2 hx, integral_indicator measurableSet_Ico,
          integral_const_mul, MeasureTheory.integral_Ico_eq_integral_Ioc,
          ← intervalIntegral.integral_of_le hx.le]; simp [abs_of_neg hx]
    calc ∫ y, ‖K (x, y)‖ ∂volume
        ≤ ∫ y, max 0 B * K₁ (x, y) ∂volume :=
          integral_mono (((hint_K₁ x).const_mul (max 0 B)).mono'
            (hm.comp measurable_prodMk_left).norm.aestronglyMeasurable
            (ae_of_all _ fun y ↦ by simpa using hle x y))
            ((hint_K₁ x).const_mul (max 0 B)) (hle x)
      _ = max 0 B * (|w x| * |x|) := by rw [integral_const_mul, hK₁_val]

private lemma integral_tailKernel_fst {μ : Measure ℝ} {w g₁ g₂ : ℝ → ℝ} (y : ℝ) :
    ∫ x, tailKernel w g₁ g₂ (x, y) ∂μ =
      if 0 ≤ y then (∫ x in Ioi y, w x ∂μ) * g₁ y else (∫ x in Iic y, w x ∂μ) * g₂ y := by
  by_cases hy0 : 0 ≤ y
  · have heq : (fun x ↦ tailKernel w g₁ g₂ (x, y)) = (Ioi y).indicator (fun x ↦ w x * g₁ y) := by
      ext x; simp only [tailKernel, hy0, ↓reduceIte]; split_ifs with hyx
      · rw [Set.indicator_of_mem hyx]
      · rw [Set.indicator_of_notMem hyx]
    rw [heq, integral_indicator measurableSet_Ioi, integral_mul_const]; simp [hy0]
  · have heq : (fun x ↦ tailKernel w g₁ g₂ (x, y)) = (Iic y).indicator (fun x ↦ w x * g₂ y) := by
      ext x; simp only [tailKernel, hy0, ↓reduceIte]; split_ifs with hxy
      · rw [Set.indicator_of_mem hxy]
      · rw [Set.indicator_of_notMem hxy]
    rw [heq, integral_indicator measurableSet_Iic, integral_mul_const]; simp [hy0]

private lemma integral_tailKernel_id_snd_pow (m : ℕ) (x : ℝ) :
    ∫ y, tailKernel id (fun y ↦ y ^ m) (fun y ↦ -(y ^ m)) (x, y) ∂volume =
      x ^ (m + 2) / (m + 1 : ℝ) := by
  have hm1 : (m + 1 : ℝ) ≠ 0 := by positivity
  have hd : ∀ y : ℝ, HasDerivAt (fun t : ℝ ↦ t ^ (m + 1) / (m + 1 : ℝ)) (y ^ m) y := fun y ↦
    ((hasDerivAt_pow (m + 1) y).div_const (m + 1 : ℝ)).congr_deriv (by push_cast; field_simp [hm1])
  rcases le_or_gt 0 x with hx | hx
  · rw [(tailKernel_snd_eq_indicator _ _ _ x).1 hx, integral_indicator measurableSet_Ico,
      integral_const_mul, MeasureTheory.integral_Ico_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hx,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ ↦ hd y)
        ((by fun_prop : Continuous fun y : ℝ ↦ y ^ m).intervalIntegrable _ _)]
    simp [zero_pow (Nat.succ_ne_zero m)]; ring
  · rw [(tailKernel_snd_eq_indicator _ _ _ x).2 hx, integral_indicator measurableSet_Ico,
      integral_const_mul, MeasureTheory.integral_Ico_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hx.le, intervalIntegral.integral_neg,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ ↦ hd y)
        ((by fun_prop : Continuous fun y : ℝ ↦ y ^ m).intervalIntegrable _ _)]
    simp [zero_pow (Nat.succ_ne_zero m)]; ring

private lemma integral_tailKernel_id_snd_abs_pow (m : ℕ) (x : ℝ) :
    ∫ y, tailKernel id (fun y ↦ |y| ^ m) (fun y ↦ -(|y| ^ m)) (x, y) ∂volume =
      |x| ^ (m + 2) / (m + 1 : ℝ) := by
  rcases le_or_gt 0 x with hx | hx
  · have heq : (fun y ↦ tailKernel id (fun y ↦ |y| ^ m) (fun y ↦ -(|y| ^ m)) (x, y)) =
        fun y ↦ tailKernel id (fun y ↦ y ^ m) (fun y ↦ -(y ^ m)) (x, y) := funext fun y ↦ by
      simp only [tailKernel]; split_ifs with hy0
      · rw [abs_of_nonneg hy0]
      · rfl
      · linarith
      · rfl
    rw [heq, integral_tailKernel_id_snd_pow, abs_of_nonneg hx]
  · have heq : (fun y ↦ tailKernel id (fun y ↦ |y| ^ m) (fun y ↦ -(|y| ^ m)) (x, y)) =
        fun y ↦ (-1 : ℝ) ^ m * tailKernel id (fun y ↦ y ^ m) (fun y ↦ -(y ^ m)) (x, y) :=
      funext fun y ↦ by
        simp only [tailKernel]; split_ifs with hy0
        · linarith
        · simp
        · rw [abs_of_neg (not_le.mp hy0), show -y = (-1 : ℝ) * y by ring, mul_pow]; ring
        · simp
    simp_rw [heq]; rw [integral_const_mul, integral_tailKernel_id_snd_pow, abs_of_neg hx,
      show -x = (-1 : ℝ) * x by ring, mul_pow,
      show (-1 : ℝ) ^ (m + 2) = (-1 : ℝ) ^ m by rw [pow_add]; norm_num]; ring

end Helpers

/-! ### Generalized Zero-Bias Transformation (Döbler 2017) -/
section GenZeroBiasDefs

/-- A Borel probability measure `ν` on `ℝ` is a generalized zero-bias distribution of a Borel
probability measure `μ` on `ℝ` if `μ` is square-integrable with positive second moment
`0 < ∫ x, x ^ 2 ∂μ` and `∫ x, x * (f x - f 0) ∂μ = (∫ x, x ^ 2 ∂μ) * ∫ y, deriv f y ∂ν`
for every `f ∈ C¹(ℝ)` with bounded derivative. -/
def IsGenZeroBiasMeasure (μ ν : Measure ℝ) : Prop :=
  IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧ MemLp id 2 μ ∧
    0 < ∫ x, x ^ 2 ∂μ ∧ ∀ f : ℝ → ℝ, ContDiff ℝ 1 f → (∃ B, ∀ x, |deriv f x| ≤ B) →
      ∫ x, x * (f x - f 0) ∂μ = (∫ x, x ^ 2 ∂μ) * ∫ y, deriv f y ∂ν

/-- Definitional equation for `IsGenZeroBiasMeasure`. -/
lemma isGenZeroBiasMeasure_def (μ ν : Measure ℝ) :
    IsGenZeroBiasMeasure μ ν = (IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧ MemLp id 2 μ ∧
      0 < ∫ x, x ^ 2 ∂μ ∧ ∀ f : ℝ → ℝ, ContDiff ℝ 1 f → (∃ B, ∀ x, |deriv f x| ≤ B) →
        ∫ x, x * (f x - f 0) ∂μ = (∫ x, x ^ 2 ∂μ) * ∫ y, deriv f y ∂ν) := rfl

/-- Unfolding characterization of `IsGenZeroBiasMeasure μ ν`. -/
@[simp, grind =] theorem isGenZeroBiasMeasure_iff {μ ν : Measure ℝ} :
    IsGenZeroBiasMeasure μ ν ↔ IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧ MemLp id 2 μ ∧
      0 < ∫ x, x ^ 2 ∂μ ∧ ∀ f : ℝ → ℝ, ContDiff ℝ 1 f → (∃ B, ∀ x, |deriv f x| ≤ B) →
        ∫ x, x * (f x - f 0) ∂μ = (∫ x, x ^ 2 ∂μ) * ∫ y, deriv f y ∂ν := Iff.rfl

/-- Random-variable generalized zero-bias relation: `W'` under `P'` has the generalized zero-bias
law of `W` under `P`. -/
def HasGenZeroBiasLaw {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (W : Ω → ℝ) (P : Measure Ω) (W' : Ω' → ℝ) (P' : Measure Ω') : Prop :=
  AEMeasurable W P ∧ AEMeasurable W' P' ∧ IsGenZeroBiasMeasure (P.map W) (P'.map W')

/-- Definitional equation for `HasGenZeroBiasLaw`. -/
lemma hasGenZeroBiasLaw_def {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (W : Ω → ℝ) (P : Measure Ω) (W' : Ω' → ℝ) (P' : Measure Ω') :
    HasGenZeroBiasLaw W P W' P' =
      (AEMeasurable W P ∧ AEMeasurable W' P' ∧ IsGenZeroBiasMeasure (P.map W) (P'.map W')) := rfl

/-- Unfolding characterization of `HasGenZeroBiasLaw W P W' P'`. -/
@[simp, grind =] theorem hasGenZeroBiasLaw_iff {Ω Ω' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] {W : Ω → ℝ} {P : Measure Ω} {W' : Ω' → ℝ} {P' : Measure Ω'} :
    HasGenZeroBiasLaw W P W' P' ↔
      AEMeasurable W P ∧ AEMeasurable W' P' ∧ IsGenZeroBiasMeasure (P.map W) (P'.map W') := Iff.rfl

/-- Canonical generalized zero-bias Lebesgue density `p_μ^{gz}(y)`, equal to
`(∫ x in Ioi y, x ∂μ) / (∫ x, x ^ 2 ∂μ)` for `0 ≤ y` and
`-(∫ x in Iic y, x ∂μ) / (∫ x, x ^ 2 ∂μ)` for `y < 0`, guarded by `0` outside the
square-integrable positive-second-moment probability domain. -/
def genZeroBiasDensity (μ : Measure ℝ) (y : ℝ) : ℝ := by
  classical
  exact if IsProbabilityMeasure μ ∧ MemLp id 2 μ ∧ 0 < ∫ x, x ^ 2 ∂μ then
    (if 0 ≤ y then ∫ x in Ioi y, x ∂μ else -∫ x in Iic y, x ∂μ) / (∫ x, x ^ 2 ∂μ)
  else 0

/-- Definitional equation for `genZeroBiasDensity`. -/
lemma genZeroBiasDensity_def (μ : Measure ℝ) (y : ℝ) :
    genZeroBiasDensity μ y = by
      classical
      exact if IsProbabilityMeasure μ ∧ MemLp id 2 μ ∧ 0 < ∫ x, x ^ 2 ∂μ then
        (if 0 ≤ y then ∫ x in Ioi y, x ∂μ else -∫ x in Iic y, x ∂μ) / (∫ x, x ^ 2 ∂μ)
      else 0 := rfl

/-- Upper-tail formula for `genZeroBiasDensity μ y` when `0 ≤ y`. -/
theorem genZeroBiasDensity_eq_div_setIntegral_Ioi {μ : Measure ℝ} [hprob : IsProbabilityMeasure μ]
    (h2 : MemLp id 2 μ) (hv : 0 < ∫ x, x ^ 2 ∂μ) {y : ℝ} (hy : 0 ≤ y) :
    genZeroBiasDensity μ y = (∫ x in Ioi y, x ∂μ) / (∫ x, x ^ 2 ∂μ) := by
  have hcond : IsProbabilityMeasure μ ∧ MemLp id 2 μ ∧ 0 < ∫ x, x ^ 2 ∂μ := ⟨hprob, h2, hv⟩
  rw [genZeroBiasDensity_def]; simp [hcond, hy]

/-- Lower-tail formula for `genZeroBiasDensity μ y` when `y < 0`. -/
theorem genZeroBiasDensity_eq_neg_div_setIntegral_Iic {μ : Measure ℝ}
    [hprob : IsProbabilityMeasure μ] (h2 : MemLp id 2 μ) (hv : 0 < ∫ x, x ^ 2 ∂μ)
    {y : ℝ} (hy : y < 0) :
    genZeroBiasDensity μ y = -(∫ x in Iic y, x ∂μ) / (∫ x, x ^ 2 ∂μ) := by
  have hcond : IsProbabilityMeasure μ ∧ MemLp id 2 μ ∧ 0 < ∫ x, x ^ 2 ∂μ := ⟨hprob, h2, hv⟩
  rw [genZeroBiasDensity_def]; simp [hcond, not_le.mpr hy]

/-- Outside the square-integrable positive-second-moment probability domain, `genZeroBiasDensity μ`
vanishes identically. -/
theorem genZeroBiasDensity_eq_zero_of_not {μ : Measure ℝ}
    (h : ¬ (IsProbabilityMeasure μ ∧ MemLp id 2 μ ∧ 0 < ∫ x, x ^ 2 ∂μ)) (y : ℝ) :
    genZeroBiasDensity μ y = 0 := by rw [genZeroBiasDensity_def]; simp [h]

/-- Canonical generalized zero-bias measure `μ^{gz}` on `ℝ` with Lebesgue density
`genZeroBiasDensity μ`. -/
def genZeroBiasMeasure (μ : Measure ℝ) : Measure ℝ :=
  volume.withDensity (fun y ↦ ENNReal.ofReal (genZeroBiasDensity μ y))

/-- Definitional equation for `genZeroBiasMeasure`. -/
lemma genZeroBiasMeasure_def (μ : Measure ℝ) :
    genZeroBiasMeasure μ = volume.withDensity (fun y ↦ ENNReal.ofReal (genZeroBiasDensity μ y)) :=
  rfl

/-- Outside the square-integrable positive-second-moment probability domain,
`genZeroBiasMeasure μ = 0`. -/
theorem genZeroBiasMeasure_eq_zero_of_not {μ : Measure ℝ}
    (h : ¬ (IsProbabilityMeasure μ ∧ MemLp id 2 μ ∧ 0 < ∫ x, x ^ 2 ∂μ)) :
    genZeroBiasMeasure μ = 0 := by
  simp [genZeroBiasMeasure_def, genZeroBiasDensity_eq_zero_of_not h]

/-- The generalized zero-bias density of the zero measure vanishes identically. -/
@[simp] theorem genZeroBiasDensity_zero : genZeroBiasDensity 0 = 0 := by
  ext y; exact genZeroBiasDensity_eq_zero_of_not (fun h ↦ by simp at h) y

/-- The generalized zero-bias measure of the zero measure is zero. -/
@[simp] theorem genZeroBiasMeasure_zero : genZeroBiasMeasure 0 = 0 := by
  simp [genZeroBiasMeasure_def]

/-- The generalized zero-bias measure of `Measure.dirac 0` is zero. -/
@[simp] theorem genZeroBiasMeasure_dirac_zero : genZeroBiasMeasure (Measure.dirac 0) = 0 := by
  refine genZeroBiasMeasure_eq_zero_of_not ?_; rintro ⟨_, _, hv⟩; simp at hv
end GenZeroBiasDefs

section GenZeroBiasProperties
/-- The canonical generalized zero-bias density is everywhere nonnegative on `ℝ`. -/
theorem genZeroBiasDensity_nonneg (μ : Measure ℝ) (y : ℝ) : 0 ≤ genZeroBiasDensity μ y := by
  classical
  by_cases h : IsProbabilityMeasure μ ∧ MemLp id 2 μ ∧ 0 < ∫ x, x ^ 2 ∂μ
  · obtain ⟨hprob, h2, hv⟩ := h; rcases le_or_gt 0 y with hy | hy
    · rw [genZeroBiasDensity_eq_div_setIntegral_Ioi h2 hv hy]
      exact div_nonneg (setIntegral_nonneg measurableSet_Ioi fun x (hx : y < x) ↦ hy.trans hx.le)
        hv.le
    · rw [genZeroBiasDensity_eq_neg_div_setIntegral_Iic h2 hv hy]
      exact div_nonneg (neg_nonneg.mpr
        (setIntegral_nonpos measurableSet_Iic fun x (hx : x ≤ y) ↦ hx.trans hy.le)) hv.le
  · rw [genZeroBiasDensity_eq_zero_of_not h]

/-- `genZeroBiasDensity μ` is Borel-measurable for every measure `μ` on `ℝ`. -/
@[fun_prop] theorem measurable_genZeroBiasDensity (μ : Measure ℝ) :
    Measurable (genZeroBiasDensity μ) := by
  classical
  by_cases h : IsProbabilityMeasure μ ∧ MemLp id 2 μ ∧ 0 < ∫ x, x ^ 2 ∂μ
  · obtain ⟨hprob, h2, hv⟩ := h
    have hi1 : Measurable fun p : ℝ × ℝ ↦ if p.1 < p.2 then p.2 else 0 :=
      Measurable.ite (measurableSet_lt measurable_fst measurable_snd) measurable_snd
        measurable_const
    have hi2 : Measurable fun p : ℝ × ℝ ↦ if p.2 ≤ p.1 then p.2 else 0 :=
      Measurable.ite (measurableSet_le measurable_snd measurable_fst) measurable_snd
        measurable_const
    have hm1 : Measurable fun y : ℝ ↦ (∫ x, (if y < x then x else 0) ∂μ) / (∫ x, x ^ 2 ∂μ) :=
      hi1.stronglyMeasurable.integral_prod_right'.measurable.div_const _
    have hm2 : Measurable fun y : ℝ ↦ -(∫ x, (if x ≤ y then x else 0) ∂μ) / (∫ x, x ^ 2 ∂μ) :=
      hi2.stronglyMeasurable.integral_prod_right'.measurable.neg.div_const _
    have heq : genZeroBiasDensity μ = fun y ↦ if 0 ≤ y then
        (∫ x, (if y < x then x else 0) ∂μ) / (∫ x, x ^ 2 ∂μ)
        else -(∫ x, (if x ≤ y then x else 0) ∂μ) / (∫ x, x ^ 2 ∂μ) := by
      ext y; by_cases hy : 0 ≤ y
      · simp only [hy, ↓reduceIte, genZeroBiasDensity_eq_div_setIntegral_Ioi h2 hv hy]
        congr 1; rw [← integral_indicator measurableSet_Ioi]
        exact integral_congr_ae (ae_of_all _ fun x ↦ by simp [Set.indicator_apply])
      · simp only [hy, ↓reduceIte,
          genZeroBiasDensity_eq_neg_div_setIntegral_Iic h2 hv (not_le.mp hy)]
        congr 2; rw [← integral_indicator measurableSet_Iic]
        exact integral_congr_ae (ae_of_all _ fun x ↦ by simp [Set.indicator_apply])
    rw [heq]; exact Measurable.ite measurableSet_Ici hm1 hm2
  · rw [funext (genZeroBiasDensity_eq_zero_of_not h)]; exact measurable_const

private lemma integral_withDensity_genZeroBiasDensity (μ : Measure ℝ) (g : ℝ → ℝ) :
    ∫ y, g y ∂genZeroBiasMeasure μ = ∫ y, genZeroBiasDensity μ y * g y ∂volume := by
  have hm : Measurable (fun y ↦ ENNReal.ofReal (genZeroBiasDensity μ y)) :=
    ENNReal.measurable_ofReal.comp (measurable_genZeroBiasDensity μ)
  rw [genZeroBiasMeasure_def,
    integral_withDensity_eq_integral_toReal_smul hm (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  exact integral_congr_ae (ae_of_all _ fun y ↦ by
    dsimp only; rw [ENNReal.toReal_ofReal (genZeroBiasDensity_nonneg μ y), smul_eq_mul])

private lemma integrable_withDensity_genZeroBiasDensity_iff (μ : Measure ℝ) {g : ℝ → ℝ} :
    Integrable g (genZeroBiasMeasure μ) ↔
      Integrable (fun y ↦ genZeroBiasDensity μ y * g y) volume := by
  have hm : Measurable (fun y ↦ ENNReal.ofReal (genZeroBiasDensity μ y)) :=
    ENNReal.measurable_ofReal.comp (measurable_genZeroBiasDensity μ)
  rw [genZeroBiasMeasure_def,
    integrable_withDensity_iff_integrable_smul' hm (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  exact integrable_congr (ae_of_all _ fun y ↦ by
    simp only [ENNReal.toReal_ofReal (genZeroBiasDensity_nonneg μ y), smul_eq_mul])

private lemma gzb_fubini_eq {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h2 : MemLp id 2 μ) (hv : 0 < ∫ x, x ^ 2 ∂μ) {g : ℝ → ℝ}
    (hprod : Integrable (tailKernel id g (fun y ↦ -g y)) (μ.prod volume)) :
    (∫ x, x ^ 2 ∂μ) * ∫ y, g y ∂genZeroBiasMeasure μ =
      ∫ x, ∫ y, tailKernel id g (fun y ↦ -g y) (x, y) ∂volume ∂μ := by
  have hfub := (integral_prod_symm _ hprod).symm.trans (integral_prod _ hprod)
  have hlhs : (∫ y, ∫ x, tailKernel id g (fun y ↦ -g y) (x, y) ∂μ ∂volume) =
      (∫ x, x ^ 2 ∂μ) * ∫ y, g y ∂genZeroBiasMeasure μ := by
    simp_rw [integral_tailKernel_fst]
    rw [integral_withDensity_genZeroBiasDensity, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_); dsimp only
    by_cases hy0 : 0 ≤ y
    · simp only [hy0, ↓reduceIte, id_eq, genZeroBiasDensity_eq_div_setIntegral_Ioi h2 hv hy0]
      field_simp [hv.ne']
    · simp only [hy0, ↓reduceIte, id_eq,
        genZeroBiasDensity_eq_neg_div_setIntegral_Iic h2 hv (not_le.mp hy0)]
      field_simp [hv.ne']
  rwa [hlhs] at hfub

private lemma integrable_gzbKernel_abs_pow {μ : Measure ℝ} {m : ℕ}
    (hm_int : Integrable (fun x : ℝ ↦ |x| ^ (m + 2)) μ) :
    Integrable (tailKernel id (fun y ↦ |y| ^ m) (fun y ↦ -(|y| ^ m))) (μ.prod volume) := by
  refine (integrable_prod_iff
    (measurable_tailKernel measurable_id (by fun_prop) (by fun_prop)).aestronglyMeasurable).mpr
    ⟨ae_of_all _ (integrable_tailKernel_snd (by fun_prop) (by fun_prop)), ?_⟩
  refine (hm_int.div_const (m + 1 : ℝ)).congr (ae_of_all _ fun x ↦ ?_); dsimp only
  have heq : (fun y ↦ ‖tailKernel id (fun y ↦ |y| ^ m) (fun y ↦ -(|y| ^ m)) (x, y)‖) =
      fun y ↦ tailKernel id (fun y ↦ |y| ^ m) (fun y ↦ -(|y| ^ m)) (x, y) := funext fun y ↦ by
    simp only [tailKernel, id_eq]; split_ifs with hy0 hyx hxy
    · exact Real.norm_of_nonneg (mul_nonneg (hy0.trans hyx.le) (by positivity))
    · simp
    · rw [mul_neg, Real.norm_of_nonneg (neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg
        (hxy.trans (not_le.mp hy0).le) (by positivity)))]
    · simp
  rw [heq, integral_tailKernel_id_snd_abs_pow]

/-- If `∫ x, |x| ^ (m + 2) ∂μ < ∞` (`m : ℕ`), then `y ↦ |y| ^ m` is integrable under
`genZeroBiasMeasure μ`. -/
theorem integrable_abs_pow_genZeroBiasMeasure {μ : Measure ℝ} {m : ℕ}
    (hm_int : Integrable (fun x : ℝ ↦ |x| ^ (m + 2)) μ) :
    Integrable (fun y : ℝ ↦ |y| ^ m) (genZeroBiasMeasure μ) := by
  classical
  by_cases h : IsProbabilityMeasure μ ∧ MemLp id 2 μ ∧ 0 < ∫ x, x ^ 2 ∂μ
  · obtain ⟨hprob, h2, hv⟩ := h; rw [integrable_withDensity_genZeroBiasDensity_iff]
    have hint_y := (integrable_gzbKernel_abs_pow hm_int).integral_prod_right
    have heq : (fun y ↦ genZeroBiasDensity μ y * |y| ^ m) =
        fun y ↦ (∫ x, tailKernel id (fun z ↦ |z| ^ m) (fun z ↦ -(|z| ^ m)) (x, y) ∂μ) /
          (∫ x, x ^ 2 ∂μ) := by
      ext y; rw [integral_tailKernel_fst]; by_cases hy0 : 0 ≤ y
      · simp only [hy0, ↓reduceIte, id_eq, genZeroBiasDensity_eq_div_setIntegral_Ioi h2 hv hy0,
          div_mul_eq_mul_div]
      · simp only [hy0, ↓reduceIte, id_eq,
          genZeroBiasDensity_eq_neg_div_setIntegral_Iic h2 hv (not_le.mp hy0), mul_neg, neg_div]
        ring
    rw [heq]; exact hint_y.div_const _
  · rw [genZeroBiasMeasure_eq_zero_of_not h]; exact integrable_zero_measure

/-- `genZeroBiasDensity μ` is Lebesgue-integrable on `ℝ` for every measure `μ`. -/
theorem integrable_genZeroBiasDensity (μ : Measure ℝ) :
    Integrable (genZeroBiasDensity μ) volume := by
  classical
  by_cases h : IsProbabilityMeasure μ ∧ MemLp id 2 μ ∧ 0 < ∫ x, x ^ 2 ∂μ
  · obtain ⟨_, h2, _⟩ := h
    simpa [integrable_withDensity_genZeroBiasDensity_iff] using
      integrable_abs_pow_genZeroBiasMeasure (m := 0) (by simpa [sq_abs] using h2.integrable_sq)
  · rw [funext (genZeroBiasDensity_eq_zero_of_not h)]; exact integrable_zero _ _ _

/-- **Absolute Moment Formula for `genZeroBiasMeasure`**:
`∫ y, |y| ^ m ∂genZeroBiasMeasure μ = (∫ x, |x| ^ (m + 2) ∂μ) / ((m + 1) * ∫ x, x ^ 2 ∂μ)`. -/
theorem integral_abs_pow_genZeroBiasMeasure {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hv : 0 < ∫ x, x ^ 2 ∂μ) {m : ℕ} (hm_int : Integrable (fun x : ℝ ↦ |x| ^ (m + 2)) μ) :
    ∫ y, |y| ^ m ∂genZeroBiasMeasure μ =
      (∫ x, |x| ^ (m + 2) ∂μ) / ((m + 1 : ℝ) * ∫ x, x ^ 2 ∂μ) := by
  have h2 := memLp_two_id_of_integrable_abs_pow_add_two hm_int
  have hfub := gzb_fubini_eq h2 hv (integrable_gzbKernel_abs_pow hm_int)
  simp_rw [integral_tailKernel_id_snd_abs_pow, integral_div] at hfub
  have hm1 : (m + 1 : ℝ) ≠ 0 := by positivity
  rw [eq_div_iff (mul_ne_zero hm1 hv.ne')]
  have hmul := congrArg (· * (m + 1 : ℝ)) hfub; rw [div_mul_cancel₀ _ hm1] at hmul; linarith

/-- **Raw Moment Formula for `genZeroBiasMeasure`**:
`∫ y, y ^ m ∂genZeroBiasMeasure μ = (∫ x, x ^ (m + 2) ∂μ) / ((m + 1) * ∫ x, x ^ 2 ∂μ)`. -/
theorem integral_pow_genZeroBiasMeasure {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hv : 0 < ∫ x, x ^ 2 ∂μ) {m : ℕ} (hm_int : Integrable (fun x : ℝ ↦ |x| ^ (m + 2)) μ) :
    ∫ y, y ^ m ∂genZeroBiasMeasure μ =
      (∫ x, x ^ (m + 2) ∂μ) / ((m + 1 : ℝ) * ∫ x, x ^ 2 ∂μ) := by
  have h2 := memLp_two_id_of_integrable_abs_pow_add_two hm_int
  have hprod : Integrable (tailKernel id (fun y ↦ y ^ m) (fun y ↦ -(y ^ m))) (μ.prod volume) := by
    refine (integrable_prod_iff
      (measurable_tailKernel measurable_id (by fun_prop) (by fun_prop)).aestronglyMeasurable).mpr
      ⟨ae_of_all _ (integrable_tailKernel_snd (by fun_prop) (by fun_prop)), ?_⟩
    refine (hm_int.div_const (m + 1 : ℝ)).congr (ae_of_all _ fun x ↦ ?_); dsimp only
    have heq : (fun y ↦ ‖tailKernel id (fun y ↦ y ^ m) (fun y ↦ -(y ^ m)) (x, y)‖) =
        fun y ↦ tailKernel id (fun y ↦ |y| ^ m) (fun y ↦ -(|y| ^ m)) (x, y) := funext fun y ↦ by
      simp only [tailKernel, id_eq]; split_ifs with hy0 hyx hxy
      · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hy0.trans hyx.le), abs_pow, abs_of_nonneg hy0]
      · simp
      · have hx0 : x ≤ 0 := hxy.trans (not_le.mp hy0).le
        rw [mul_neg, Real.norm_eq_abs, abs_neg, abs_mul, abs_of_nonpos hx0, abs_pow]; ring
      · simp
    rw [heq, integral_tailKernel_id_snd_abs_pow]
  have hfub := gzb_fubini_eq h2 hv hprod
  simp_rw [integral_tailKernel_id_snd_pow, integral_div] at hfub
  have hm1 : (m + 1 : ℝ) ≠ 0 := by positivity
  rw [eq_div_iff (mul_ne_zero hm1 hv.ne')]
  have hmul := congrArg (· * (m + 1 : ℝ)) hfub; rw [div_mul_cancel₀ _ hm1] at hmul; linarith

/-- For a square-integrable Borel probability measure `μ` with `0 < ∫ x, x ^ 2 ∂μ`,
`∫ y, genZeroBiasDensity μ y ∂volume = 1`. -/
theorem integral_genZeroBiasDensity {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h2 : MemLp id 2 μ) (hv : 0 < ∫ x, x ^ 2 ∂μ) :
    ∫ y, genZeroBiasDensity μ y ∂volume = 1 := by
  have h0 := integral_pow_genZeroBiasMeasure hv (m := 0) (by simpa [sq_abs] using h2.integrable_sq)
  rw [integral_withDensity_genZeroBiasDensity] at h0; simpa [div_self hv.ne'] using h0

/-- For a square-integrable Borel probability measure `μ` with `0 < ∫ x, x ^ 2 ∂μ`,
`genZeroBiasMeasure μ` is a Borel probability measure on `ℝ`. -/
theorem isProbabilityMeasure_genZeroBiasMeasure {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h2 : MemLp id 2 μ) (hv : 0 < ∫ x, x ^ 2 ∂μ) :
    IsProbabilityMeasure (genZeroBiasMeasure μ) := by
  refine ⟨?_⟩
  rw [genZeroBiasMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_genZeroBiasDensity μ)
      (ae_of_all _ (genZeroBiasDensity_nonneg μ)),
    integral_genZeroBiasDensity h2 hv, ENNReal.ofReal_one]

/-- Integrability of `|y|` under `genZeroBiasMeasure μ` whenever `∫ x, |x| ^ 3 ∂μ < ∞`. -/
theorem integrable_abs_genZeroBiasMeasure {μ : Measure ℝ}
    (h3 : Integrable (fun x : ℝ ↦ |x| ^ 3) μ) :
    Integrable (fun y : ℝ ↦ |y|) (genZeroBiasMeasure μ) := by
  simpa using integrable_abs_pow_genZeroBiasMeasure (m := 1) h3

/-- **First Absolute Moment of `genZeroBiasMeasure`**:
`∫ y, |y| ∂genZeroBiasMeasure μ = (∫ x, |x| ^ 3 ∂μ) / (2 * ∫ x, x ^ 2 ∂μ)`. -/
theorem integral_abs_genZeroBiasMeasure {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hv : 0 < ∫ x, x ^ 2 ∂μ) (h3 : Integrable (fun x : ℝ ↦ |x| ^ 3) μ) :
    ∫ y, |y| ∂genZeroBiasMeasure μ = (∫ x, |x| ^ 3 ∂μ) / (2 * ∫ x, x ^ 2 ∂μ) := by
  simpa [show (1 : ℝ) + 1 = 2 by norm_num] using integral_abs_pow_genZeroBiasMeasure hv (m := 1) h3

/-- **Lipschitz Generalized Zero-Bias Identity**: for any `K`-Lipschitz function `g : ℝ → ℝ` and
any square-integrable probability measure `μ` with `0 < ∫ x, x ^ 2 ∂μ`,
`∫ x, x * (g x - g 0) ∂μ = (∫ x, x ^ 2 ∂μ) * ∫ y, deriv g y ∂genZeroBiasMeasure μ`. -/
theorem integral_mul_sub_apply_zero_eq_integral_deriv_genZeroBiasMeasure {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (h2 : MemLp id 2 μ) (hv : 0 < ∫ x, x ^ 2 ∂μ)
    {K : ℝ≥0} {g : ℝ → ℝ} (hg : LipschitzWith K g) :
    ∫ x, x * (g x - g 0) ∂μ = (∫ x, x ^ 2 ∂μ) * ∫ y, deriv g y ∂genZeroBiasMeasure μ := by
  have hB : ∀ y, |deriv g y| ≤ K := fun y ↦ by
    simpa [Real.norm_eq_abs] using norm_deriv_le_of_lipschitz (𝕜 := ℝ) hg (x₀ := y)
  have hprod : Integrable (tailKernel id (deriv g) (fun y ↦ -deriv g y)) (μ.prod volume) :=
    integrable_tailKernel_of_bounded measurable_id (measurable_deriv g) hB
      (by simpa [sq] using h2.integrable_sq)
  have hfub := (gzb_fubini_eq h2 hv hprod).symm
  have hcongr : (fun x ↦ ∫ y, tailKernel id (deriv g) (fun y ↦ -deriv g y) (x, y) ∂volume) =
      fun x ↦ x * (g x - g 0) := by
    ext x
    have hac : AbsolutelyContinuousOnInterval g 0 x :=
      (hg.lipschitzOnWith (s := uIcc 0 x)).absolutelyContinuousOnInterval
    rcases le_or_gt 0 x with hx | hx
    · rw [(tailKernel_snd_eq_indicator _ _ _ x).1 hx, integral_indicator measurableSet_Ico,
        integral_const_mul, MeasureTheory.integral_Ico_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le hx, hac.integral_deriv_eq_sub, id_eq]
    · rw [(tailKernel_snd_eq_indicator _ _ _ x).2 hx, integral_indicator measurableSet_Ico,
        integral_const_mul, MeasureTheory.integral_Ico_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le hx.le, intervalIntegral.integral_neg,
        hac.symm.integral_deriv_eq_sub, id_eq]
      ring
  rwa [hcongr] at hfub

/-- **Existence of the Generalized Zero-Bias Distribution**. -/
theorem isGenZeroBiasMeasure_genZeroBiasMeasure {μ : Measure ℝ} [hprob : IsProbabilityMeasure μ]
    (h2 : MemLp id 2 μ) (hv : 0 < ∫ x, x ^ 2 ∂μ) :
    IsGenZeroBiasMeasure μ (genZeroBiasMeasure μ) := by
  refine ⟨hprob, isProbabilityMeasure_genZeroBiasMeasure h2 hv, h2, hv, ?_⟩
  rintro f hf ⟨B, hB⟩
  exact integral_mul_sub_apply_zero_eq_integral_deriv_genZeroBiasMeasure h2 hv
    (lipschitzWith_of_contDiff_deriv_le hf hB)

/-- Two generalized zero-bias distributions of the same measure `μ` coincide. -/
theorem IsGenZeroBiasMeasure.eq_genZeroBiasMeasure {μ ν : Measure ℝ}
    (h : IsGenZeroBiasMeasure μ ν) : ν = genZeroBiasMeasure μ := by
  obtain ⟨_, hprob_ν, h2, hv, hid⟩ := h
  have hgz := isGenZeroBiasMeasure_genZeroBiasMeasure h2 hv
  have hprob_gz : IsProbabilityMeasure (genZeroBiasMeasure μ) := hgz.2.1
  exact eq_of_forall_contDiff_deriv_integral_eq fun f hf hB ↦
    mul_left_cancel₀ hv.ne' ((hid f hf hB).symm.trans (hgz.2.2.2.2 f hf hB))

/-- **Uniqueness of the Generalized Zero-Bias Distribution**. -/
theorem isGenZeroBiasMeasure_iff_eq_genZeroBiasMeasure {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    (h2 : MemLp id 2 μ) (hv : 0 < ∫ x, x ^ 2 ∂μ) :
    IsGenZeroBiasMeasure μ ν ↔ ν = genZeroBiasMeasure μ :=
  ⟨IsGenZeroBiasMeasure.eq_genZeroBiasMeasure,
    fun h ↦ h ▸ isGenZeroBiasMeasure_genZeroBiasMeasure h2 hv⟩

/-- When `μ` is centered (`∫ x, x ∂μ = 0`), `genZeroBiasMeasure μ = zeroBiasMeasure μ`. -/
theorem genZeroBiasMeasure_eq_zeroBiasMeasure {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h2 : MemLp id 2 μ) (hm : ∫ x, x ∂μ = 0) (hv : 0 < ∫ x, x ^ 2 ∂μ) :
    genZeroBiasMeasure μ = zeroBiasMeasure μ := by
  have hgz := isGenZeroBiasMeasure_genZeroBiasMeasure h2 hv
  have hprob_gz : IsProbabilityMeasure (genZeroBiasMeasure μ) := hgz.2.1
  refine IsZeroBiasMeasure.eq_zeroBiasMeasure (isZeroBiasMeasure_iff.mpr ⟨inferInstance, hprob_gz,
    h2, hm, hv, fun f hf ⟨B, hB⟩ ↦ ?_⟩)
  have hid := hgz.2.2.2.2 f hf ⟨B, hB⟩
  have hint_x : Integrable (fun x : ℝ ↦ x) μ := h2.integrable one_le_two
  have hint_xf : Integrable (fun x : ℝ ↦ x * f x) μ :=
    ((integrable_mul_sub_apply_zero_of_lipschitzWith h2
      (lipschitzWith_of_contDiff_deriv_le hf hB)).add
      (hint_x.mul_const (f 0))).congr (ae_of_all _ fun x ↦ by dsimp only [Pi.add_apply]; ring)
  have hsub : (fun x ↦ x * (f x - f 0)) = fun x ↦ x * f x - f 0 * x := funext fun _ ↦ by ring
  rw [hsub, integral_sub hint_xf (hint_x.const_mul (f 0)), integral_const_mul, hm, mul_zero,
    sub_zero] at hid
  exact hid

/-- **Support / Nonnegativity Preservation**: if `0 ≤ x` `μ`-a.e., then `0 ≤ y`
`genZeroBiasMeasure μ`-a.e. -/
theorem ae_nonneg_genZeroBiasMeasure {μ : Measure ℝ} (hnn : ∀ᵐ x ∂μ, 0 ≤ x) :
    ∀ᵐ y ∂genZeroBiasMeasure μ, 0 ≤ y := by
  classical
  by_cases h : IsProbabilityMeasure μ ∧ MemLp id 2 μ ∧ 0 < ∫ x, x ^ 2 ∂μ
  · obtain ⟨hprob, h2, hv⟩ := h
    have hnull_μ : μ (Iio 0) = 0 := by
      have h1 := ae_iff.mp hnn; simpa [not_le, Set.Iio_def] using h1
    refine ae_nonneg_withDensity_of_zero_Iio fun y (hy : y < 0) ↦ ?_
    rw [genZeroBiasDensity_eq_neg_div_setIntegral_Iic h2 hv hy]
    simp [Measure.restrict_eq_zero.mpr (measure_mono_null (Iic_subset_Iio.mpr hy) hnull_μ)]
  · rw [genZeroBiasMeasure_eq_zero_of_not h]; simp

/-- **Scale Equivariance of `IsGenZeroBiasMeasure`**. -/
theorem IsGenZeroBiasMeasure.map_const_mul {μ ν : Measure ℝ} (h : IsGenZeroBiasMeasure μ ν)
    {c : ℝ} (hc : c ≠ 0) :
    IsGenZeroBiasMeasure (μ.map (fun x ↦ c * x)) (ν.map (fun y ↦ c * y)) := by
  obtain ⟨hprob_μ, hprob_ν, h2, hv, hid⟩ := h
  have hmeas : Measurable (fun x : ℝ ↦ c * x) := by fun_prop
  have hprob_μc := isProbabilityMeasure_map_linear (μ := μ) hmeas
  have hprob_νc := isProbabilityMeasure_map_linear (μ := ν) hmeas
  have h2c : MemLp id 2 (μ.map (fun x ↦ c * x)) := by
    rw [memLp_map_measure_iff aestronglyMeasurable_id hmeas.aemeasurable]; exact h2.const_mul c
  have hvc_eq : ∫ x, x ^ 2 ∂μ.map (fun x ↦ c * x) = c ^ 2 * ∫ x, x ^ 2 ∂μ := by
    rw [integral_map hmeas.aemeasurable (by fun_prop)]; simp_rw [mul_pow, integral_const_mul]
  refine ⟨hprob_μc, hprob_νc, h2c, hvc_eq ▸ mul_pos (sq_pos_of_ne_zero hc) hv, ?_⟩
  rintro f hf ⟨B, hB⟩; let g : ℝ → ℝ := fun x ↦ c⁻¹ * f (c * x)
  have hgd : ∀ x, HasDerivAt g (deriv f (c * x)) x := fun x ↦
    (((hf.differentiable_one (c * x)).hasDerivAt.comp x
      (((hasDerivAt_id x).const_mul c).congr_deriv (mul_one c))).const_mul c⁻¹).congr_deriv
      (by field_simp [hc])
  have hgder : deriv g = fun x ↦ deriv f (c * x) := funext fun x ↦ (hgd x).deriv
  have hgc1 : ContDiff ℝ 1 g := contDiff_one_iff_deriv.mpr
    ⟨fun x ↦ (hgd x).differentiableAt, hgder ▸ (hf.continuous_deriv le_rfl).comp (by fun_prop)⟩
  have hstep := hid g hgc1 ⟨B, fun x ↦ by rw [hgder]; exact hB (c * x)⟩
  have hmul_f : AEStronglyMeasurable (fun x : ℝ ↦ x * (f x - f 0)) (μ.map (fun x ↦ c * x)) :=
    (continuous_id.mul (hf.continuous.sub continuous_const)).aestronglyMeasurable
  rw [hvc_eq, integral_map hmeas.aemeasurable hmul_f,
    integral_map hmeas.aemeasurable (hf.continuous_deriv le_rfl).aestronglyMeasurable]
  have heq : (fun x ↦ c * x * (f (c * x) - f 0)) = fun x ↦ c ^ 2 * (x * (g x - g 0)) := by
    ext x; dsimp only [g]; rw [mul_zero]; field_simp [hc]
  rw [heq, integral_const_mul, hstep, hgder]; ring

/-- **Scale Equivariance of `genZeroBiasMeasure`**. -/
theorem genZeroBiasMeasure_map_const_mul (μ : Measure ℝ) {c : ℝ} (hc : c ≠ 0) :
    genZeroBiasMeasure (μ.map (fun x ↦ c * x)) = (genZeroBiasMeasure μ).map (fun y ↦ c * y) := by
  classical
  have hmeas : Measurable (fun x : ℝ ↦ c * x) := by fun_prop
  by_cases h : IsProbabilityMeasure μ ∧ MemLp id 2 μ ∧ 0 < ∫ x, x ^ 2 ∂μ
  · obtain ⟨_, h2, hv⟩ := h
    exact ((isGenZeroBiasMeasure_genZeroBiasMeasure h2 hv).map_const_mul
      hc).eq_genZeroBiasMeasure.symm
  · rw [genZeroBiasMeasure_eq_zero_of_not h, Measure.map_zero]
    refine genZeroBiasMeasure_eq_zero_of_not fun ⟨_, h2_c, hv_c⟩ ↦ h ?_
    have hinv_map : (μ.map (fun x ↦ c * x)).map (fun y ↦ c⁻¹ * y) = μ := by
      rw [Measure.map_map (by fun_prop) hmeas,
        show (fun y ↦ c⁻¹ * y) ∘ (fun x ↦ c * x) = id from funext fun x ↦ by
          simp [Function.comp_apply, inv_mul_cancel_left₀ hc], Measure.map_id]
    have hgz_inv :=
      (isGenZeroBiasMeasure_genZeroBiasMeasure h2_c hv_c).map_const_mul (inv_ne_zero hc)
    rw [hinv_map] at hgz_inv; exact ⟨hgz_inv.1, hgz_inv.2.2.1, hgz_inv.2.2.2.1⟩

private lemma bernoulli_moments {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    let μ : Measure ℝ :=
      ENNReal.ofReal (1 - p) • Measure.dirac (0 : ℝ) + ENNReal.ofReal p • Measure.dirac (1 : ℝ)
    IsProbabilityMeasure μ ∧ MemLp id 2 μ ∧ ∫ x, x ∂μ = p ∧ ∫ x, x ^ 2 ∂μ = p := by
  intro μ
  have hprob : IsProbabilityMeasure μ := ⟨by
    dsimp only [μ]; simp only [add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add (sub_nonneg.mpr hp1) hp0.le, sub_add_cancel, ENNReal.ofReal_one]⟩
  have h2 : MemLp id 2 μ := (memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).mpr
    (((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top).add_measure
      ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top))
  refine ⟨hprob, h2, ?_, ?_⟩ <;>
  · dsimp only [μ]
    rw [integral_add_measure ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)
        ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top),
      integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
      ENNReal.toReal_ofReal hp0.le]
    simp

/-- **Generalized Zero-Bias Law of a Bernoulli Distribution**: for `0 < p ≤ 1`,
`genZeroBiasMeasure ((1 - p) • δ₀ + p • δ₁) = volume.restrict (Ioo 0 1)`. -/
theorem genZeroBiasMeasure_bernoulli {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    genZeroBiasMeasure (ENNReal.ofReal (1 - p) • Measure.dirac (0 : ℝ) +
      ENNReal.ofReal p • Measure.dirac (1 : ℝ)) = volume.restrict (Ioo (0 : ℝ) 1) := by
  let μ : Measure ℝ :=
    ENNReal.ofReal (1 - p) • Measure.dirac (0 : ℝ) + ENNReal.ofReal p • Measure.dirac (1 : ℝ)
  obtain ⟨hprob, h2, _, hsq⟩ := bernoulli_moments hp0 hp1
  have hv : 0 < ∫ x, x ^ 2 ∂μ := hsq ▸ hp0
  have hdens : ∀ y : ℝ, genZeroBiasDensity μ y = (Ico (0 : ℝ) 1).indicator (fun _ ↦ 1) y := by
    intro y; by_cases hy0 : 0 ≤ y
    · rw [genZeroBiasDensity_eq_div_setIntegral_Ioi h2 hv hy0, hsq, ← integral_indicator
        measurableSet_Ioi,
        integral_add_measure ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)
          ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top),
        integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
        ENNReal.toReal_ofReal hp0.le]
      simp only [smul_eq_mul, Set.indicator_apply, mem_Ioi, mem_Ico, hy0, true_and]
      by_cases hy1 : y < 1 <;> simp [hy1, div_self hp0.ne']
    · rw [genZeroBiasDensity_eq_neg_div_setIntegral_Iic h2 hv (not_le.mp hy0), hsq,
        ← integral_indicator measurableSet_Iic,
        integral_add_measure ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)
          ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top),
        integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
      simp [mem_Iic, show ¬ ((1 : ℝ) ≤ y) by linarith, hy0]
  change genZeroBiasMeasure μ = volume.restrict (Ioo (0 : ℝ) 1); rw [genZeroBiasMeasure_def]
  have hofReal : (fun y : ℝ ↦ ENNReal.ofReal (genZeroBiasDensity μ y)) =
      (Ico (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
    ext y; rw [hdens y]; by_cases hy : y ∈ Ico (0 : ℝ) 1 <;> simp [hy]
  rw [hofReal, withDensity_indicator measurableSet_Ico,
    show (fun _ : ℝ ↦ (1 : ℝ≥0∞)) = 1 from rfl, withDensity_one,
    Measure.restrict_congr_set Ioo_ae_eq_Ico.symm]

/-- Under the generalized zero-bias law of `Ber(p)` (`0 < p ≤ 1`),
`∫ y, |1 - y| ∂μ^{gz} = 1 / 2`. -/
theorem integral_abs_one_sub_genZeroBiasMeasure_bernoulli {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    ∫ y, |1 - y| ∂genZeroBiasMeasure (ENNReal.ofReal (1 - p) • Measure.dirac (0 : ℝ) +
      ENNReal.ofReal p • Measure.dirac (1 : ℝ)) = 1 / 2 := by
  rw [genZeroBiasMeasure_bernoulli hp0 hp1, Measure.restrict_congr_set Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one]
  have hcongr : Set.EqOn (fun y : ℝ ↦ |1 - y|) (fun y ↦ 1 - y) (uIcc 0 1) := fun y hy ↦ by
    rw [uIcc_of_le zero_le_one] at hy; exact abs_of_nonneg (sub_nonneg.mpr hy.2)
  rw [intervalIntegral.integral_congr hcongr]
  have hd : ∀ y : ℝ, HasDerivAt (fun t : ℝ ↦ t - t ^ 2 / 2) (1 - y) y := fun y ↦
    ((hasDerivAt_id y).sub (((hasDerivAt_pow 2 y).div_const 2))).congr_deriv (by ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ ↦ hd y)
    ((continuous_const.sub continuous_id).intervalIntegrable 0 1)]
  norm_num

private lemma bernoulli_half_ne_genZeroBiasMeasure :
    let μ : Measure ℝ := ENNReal.ofReal (1 - (1 / 2 : ℝ)) • Measure.dirac (0 : ℝ) +
      ENNReal.ofReal (1 / 2 : ℝ) • Measure.dirac (1 : ℝ)
    μ ≠ genZeroBiasMeasure μ := by
  intro μ heq
  have hsing := congrArg (fun ρ : Measure ℝ ↦ ρ {1})
    (heq.trans (genZeroBiasMeasure_bernoulli (p := (1 / 2 : ℝ)) (by norm_num) (by norm_num)))
  have hrhs : (volume.restrict (Ioo (0 : ℝ) 1)) {1} = 0 := by
    simp [Measure.restrict_apply (measurableSet_singleton (1 : ℝ))]
  have hlhs : μ {1} = ENNReal.ofReal (1 / 2) := by
    dsimp only [μ]
    simp [Measure.dirac_apply' _ (measurableSet_singleton (1 : ℝ)), show (0 : ℝ) ≠ 1 by norm_num]
  rw [hlhs, hrhs] at hsing; simp at hsing

/-- Positive non-vacuity witness for `IsGenZeroBiasMeasure`. -/
theorem exists_isGenZeroBiasMeasure : ∃ μ ν : Measure ℝ, IsGenZeroBiasMeasure μ ν := by
  obtain ⟨_, h2, _, hsq⟩ := bernoulli_moments (p := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
  exact ⟨_, _, isGenZeroBiasMeasure_genZeroBiasMeasure h2 (by rw [hsq]; norm_num)⟩

/-- Negative non-vacuity witness for `IsGenZeroBiasMeasure` on probability measures. -/
theorem exists_not_isGenZeroBiasMeasure :
    ∃ μ ν : Measure ℝ, IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
      ¬ IsGenZeroBiasMeasure μ ν := by
  obtain ⟨hprob, _, _, _⟩ := bernoulli_moments (p := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
  exact ⟨_, _, hprob, hprob, fun hgz ↦
    bernoulli_half_ne_genZeroBiasMeasure hgz.eq_genZeroBiasMeasure⟩

/-- Positive non-vacuity witness for `HasGenZeroBiasLaw` on a `[Nontrivial]` probability space. -/
theorem exists_hasGenZeroBiasLaw :
    ∃ (Ω : Type) (_ : Nontrivial Ω) (m₀ : MeasurableSpace Ω) (P : @Measure Ω m₀)
      (_ : IsProbabilityMeasure P) (W W' : Ω → ℝ),
      @HasGenZeroBiasLaw Ω Ω m₀ m₀ W P W' P := by
  have h2 : MemLp id 2 (gaussianReal 0 1) := memLp_id_gaussianReal' 2 ENNReal.ofNat_ne_top
  have hv : 0 < ∫ x, x ^ 2 ∂gaussianReal 0 1 := by
    rw [TauCeti.Probability.integral_sq_gaussianReal]; norm_num
  have hgz := isGenZeroBiasMeasure_genZeroBiasMeasure h2 hv
  rw [genZeroBiasMeasure_eq_zeroBiasMeasure h2 (by simp) hv,
    zeroBiasMeasure_gaussianReal one_ne_zero] at hgz
  exact ⟨ℝ, inferInstance, inferInstance, gaussianReal 0 1, inferInstance, id, id,
    aemeasurable_id, aemeasurable_id, by simpa only [Measure.map_id] using hgz⟩

/-- Negative non-tautology witness for `HasGenZeroBiasLaw` on a `[Nontrivial]` probability space. -/
theorem exists_not_hasGenZeroBiasLaw :
    ∃ (Ω : Type) (_ : Nontrivial Ω) (m₀ : MeasurableSpace Ω) (P : @Measure Ω m₀)
      (_ : IsProbabilityMeasure P) (W W' : Ω → ℝ),
      ¬ @HasGenZeroBiasLaw Ω Ω m₀ m₀ W P W' P := by
  obtain ⟨hprob, _, _, _⟩ := bernoulli_moments (p := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
  refine ⟨ℝ, inferInstance, inferInstance, _, hprob, id, id, fun h ↦ ?_⟩
  have hgz := h.2.2; rw [Measure.map_id] at hgz
  exact bernoulli_half_ne_genZeroBiasMeasure hgz.eq_genZeroBiasMeasure

end GenZeroBiasProperties

/-! ### Non-Zero-Bias Transformation (Döbler 2017) and Non-Centered `W₁` Normal Bound -/
section NonZeroBiasDefs

/-- A Borel probability measure `ν` on `ℝ` is a non-zero-bias distribution of a Borel probability
measure `μ` on `ℝ` if `μ` is square-integrable with positive variance `0 < variance id μ` and
`∫ x, (x - ∫ u, u ∂μ) * f x ∂μ = variance id μ * ∫ y, deriv f y ∂ν` for every `f ∈ C¹(ℝ)` with
bounded derivative. -/
def IsNonZeroBiasMeasure (μ ν : Measure ℝ) : Prop :=
  IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧ MemLp id 2 μ ∧
    0 < variance id μ ∧ ∀ f : ℝ → ℝ, ContDiff ℝ 1 f → (∃ B, ∀ x, |deriv f x| ≤ B) →
      ∫ x, (x - ∫ u, u ∂μ) * f x ∂μ = variance id μ * ∫ y, deriv f y ∂ν

/-- Definitional equation for `IsNonZeroBiasMeasure`. -/
lemma isNonZeroBiasMeasure_def (μ ν : Measure ℝ) :
    IsNonZeroBiasMeasure μ ν = (IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧ MemLp id 2 μ ∧
      0 < variance id μ ∧ ∀ f : ℝ → ℝ, ContDiff ℝ 1 f → (∃ B, ∀ x, |deriv f x| ≤ B) →
        ∫ x, (x - ∫ u, u ∂μ) * f x ∂μ = variance id μ * ∫ y, deriv f y ∂ν) := rfl

/-- Unfolding characterization of `IsNonZeroBiasMeasure μ ν`. -/
@[simp, grind =] theorem isNonZeroBiasMeasure_iff {μ ν : Measure ℝ} :
    IsNonZeroBiasMeasure μ ν ↔ IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧ MemLp id 2 μ ∧
      0 < variance id μ ∧ ∀ f : ℝ → ℝ, ContDiff ℝ 1 f → (∃ B, ∀ x, |deriv f x| ≤ B) →
        ∫ x, (x - ∫ u, u ∂μ) * f x ∂μ = variance id μ * ∫ y, deriv f y ∂ν := Iff.rfl

/-- Random-variable non-zero-bias relation: `W'` under `P'` has the non-zero-bias law of `W`
under `P`. -/
def HasNonZeroBiasLaw {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (W : Ω → ℝ) (P : Measure Ω) (W' : Ω' → ℝ) (P' : Measure Ω') : Prop :=
  AEMeasurable W P ∧ AEMeasurable W' P' ∧ IsNonZeroBiasMeasure (P.map W) (P'.map W')

/-- Definitional equation for `HasNonZeroBiasLaw`. -/
lemma hasNonZeroBiasLaw_def {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (W : Ω → ℝ) (P : Measure Ω) (W' : Ω' → ℝ) (P' : Measure Ω') :
    HasNonZeroBiasLaw W P W' P' =
      (AEMeasurable W P ∧ AEMeasurable W' P' ∧ IsNonZeroBiasMeasure (P.map W) (P'.map W')) := rfl

/-- Unfolding characterization of `HasNonZeroBiasLaw W P W' P'`. -/
@[simp, grind =] theorem hasNonZeroBiasLaw_iff {Ω Ω' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] {W : Ω → ℝ} {P : Measure Ω} {W' : Ω' → ℝ} {P' : Measure Ω'} :
    HasNonZeroBiasLaw W P W' P' ↔
      AEMeasurable W P ∧ AEMeasurable W' P' ∧ IsNonZeroBiasMeasure (P.map W) (P'.map W') := Iff.rfl

/-- Canonical non-zero-bias Lebesgue density
`p_μ^{nz}(y) = (∫ x in Ioi y, (x - ∫ u, u ∂μ) ∂μ) / variance id μ`, guarded by `0` outside the
positive-variance square-integrable probability domain. -/
def nonZeroBiasDensity (μ : Measure ℝ) (y : ℝ) : ℝ := by
  classical
  exact if IsProbabilityMeasure μ ∧ MemLp id 2 μ ∧ 0 < variance id μ then
    (∫ x in Ioi y, (x - ∫ u, u ∂μ) ∂μ) / variance id μ
  else 0

/-- Definitional equation for `nonZeroBiasDensity`. -/
lemma nonZeroBiasDensity_def (μ : Measure ℝ) (y : ℝ) :
    nonZeroBiasDensity μ y = by
      classical
      exact if IsProbabilityMeasure μ ∧ MemLp id 2 μ ∧ 0 < variance id μ then
        (∫ x in Ioi y, (x - ∫ u, u ∂μ) ∂μ) / variance id μ
      else 0 := rfl

/-- Upper-tail formula for `nonZeroBiasDensity μ y`. -/
theorem nonZeroBiasDensity_eq_div_setIntegral_Ioi {μ : Measure ℝ} [hprob : IsProbabilityMeasure μ]
    (h2 : MemLp id 2 μ) (hv : 0 < variance id μ) (y : ℝ) :
    nonZeroBiasDensity μ y = (∫ x in Ioi y, (x - ∫ u, u ∂μ) ∂μ) / variance id μ := by
  have hcond : IsProbabilityMeasure μ ∧ MemLp id 2 μ ∧ 0 < variance id μ := ⟨hprob, h2, hv⟩
  rw [nonZeroBiasDensity_def]; simp [hcond]

/-- Lower-tail formula for `nonZeroBiasDensity μ y`. -/
theorem nonZeroBiasDensity_eq_neg_div_setIntegral_Iic {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (h2 : MemLp id 2 μ) (hv : 0 < variance id μ) (y : ℝ) :
    nonZeroBiasDensity μ y = -(∫ x in Iic y, (x - ∫ u, u ∂μ) ∂μ) / variance id μ := by
  have hid : Integrable (fun x : ℝ ↦ x) μ := h2.integrable one_le_two
  have h1 : Integrable (fun x : ℝ ↦ x - ∫ u, u ∂μ) μ := hid.sub (integrable_const _)
  have htot : ∫ x, (x - ∫ u, u ∂μ) ∂μ = 0 := by
    rw [integral_sub hid (integrable_const _), integral_const]; simp
  have hsum := integral_add_compl (s := Ioi y) measurableSet_Ioi h1
  rw [compl_Ioi, htot] at hsum
  rw [nonZeroBiasDensity_eq_div_setIntegral_Ioi h2 hv,
    show ∫ x in Ioi y, (x - ∫ u, u ∂μ) ∂μ = -∫ x in Iic y, (x - ∫ u, u ∂μ) ∂μ by linarith]

/-- Outside the positive-variance square-integrable probability domain, `nonZeroBiasDensity μ`
vanishes identically. -/
theorem nonZeroBiasDensity_eq_zero_of_not {μ : Measure ℝ}
    (h : ¬ (IsProbabilityMeasure μ ∧ MemLp id 2 μ ∧ 0 < variance id μ)) (y : ℝ) :
    nonZeroBiasDensity μ y = 0 := by rw [nonZeroBiasDensity_def]; simp [h]

/-- Canonical non-zero-bias measure `μ^{nz}` on `ℝ` with Lebesgue density
`nonZeroBiasDensity μ`. -/
def nonZeroBiasMeasure (μ : Measure ℝ) : Measure ℝ :=
  volume.withDensity (fun y ↦ ENNReal.ofReal (nonZeroBiasDensity μ y))

/-- Definitional equation for `nonZeroBiasMeasure`. -/
lemma nonZeroBiasMeasure_def (μ : Measure ℝ) :
    nonZeroBiasMeasure μ = volume.withDensity (fun y ↦ ENNReal.ofReal (nonZeroBiasDensity μ y)) :=
  rfl

/-- Outside the positive-variance square-integrable probability domain,
`nonZeroBiasMeasure μ = 0`. -/
theorem nonZeroBiasMeasure_eq_zero_of_not {μ : Measure ℝ}
    (h : ¬ (IsProbabilityMeasure μ ∧ MemLp id 2 μ ∧ 0 < variance id μ)) :
    nonZeroBiasMeasure μ = 0 := by
  simp [nonZeroBiasMeasure_def, nonZeroBiasDensity_eq_zero_of_not h]

/-- The non-zero-bias density of the zero measure vanishes identically. -/
@[simp] theorem nonZeroBiasDensity_zero : nonZeroBiasDensity 0 = 0 := by
  ext y; exact nonZeroBiasDensity_eq_zero_of_not (fun h ↦ by simp at h) y

/-- The non-zero-bias measure of the zero measure is zero. -/
@[simp] theorem nonZeroBiasMeasure_zero : nonZeroBiasMeasure 0 = 0 := by
  simp [nonZeroBiasMeasure_def]

/-- The non-zero-bias measure of any Dirac point mass vanishes (zero variance). -/
@[simp] theorem nonZeroBiasMeasure_dirac (a : ℝ) : nonZeroBiasMeasure (Measure.dirac a) = 0 := by
  refine nonZeroBiasMeasure_eq_zero_of_not ?_; rintro ⟨_, _, hv⟩; simp at hv
end NonZeroBiasDefs

section NonZeroBiasProperties
/-- Shift identity for the canonical non-zero-bias density. -/
theorem nonZeroBiasDensity_eq_zeroBiasDensity_map_sub {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h2 : MemLp id 2 μ) (hv : 0 < variance id μ) (y : ℝ) :
    nonZeroBiasDensity μ y =
      zeroBiasDensity (μ.map (fun x ↦ x - ∫ u, u ∂μ)) (y - ∫ u, u ∂μ) := by
  set m : ℝ := ∫ u, u ∂μ
  have hprob_c := isProbabilityMeasure_map_linear (μ := μ) (f := fun x ↦ x - m) (by fun_prop)
  have hsq_c := integral_sq_map_sub μ
  rw [nonZeroBiasDensity_eq_div_setIntegral_Ioi h2 hv,
    zeroBiasDensity_eq_div_setIntegral_Ioi (memLp_two_map_sub h2 m) (integral_id_map_sub h2)
      (hsq_c ▸ hv), hsq_c, setIntegral_Ioi_map_sub]

/-- The canonical non-zero-bias density is everywhere nonnegative on `ℝ`. -/
theorem nonZeroBiasDensity_nonneg (μ : Measure ℝ) (y : ℝ) : 0 ≤ nonZeroBiasDensity μ y := by
  classical
  by_cases h : IsProbabilityMeasure μ ∧ MemLp id 2 μ ∧ 0 < variance id μ
  · obtain ⟨_, h2, hv⟩ := h
    rw [nonZeroBiasDensity_eq_zeroBiasDensity_map_sub h2 hv]; exact zeroBiasDensity_nonneg _ _
  · rw [nonZeroBiasDensity_eq_zero_of_not h]

/-- `nonZeroBiasDensity μ` is Borel-measurable for every measure `μ` on `ℝ`. -/
@[fun_prop] theorem measurable_nonZeroBiasDensity (μ : Measure ℝ) :
    Measurable (nonZeroBiasDensity μ) := by
  classical
  by_cases h : IsProbabilityMeasure μ ∧ MemLp id 2 μ ∧ 0 < variance id μ
  · obtain ⟨_, h2, hv⟩ := h; rw [funext (nonZeroBiasDensity_eq_zeroBiasDensity_map_sub h2 hv)]
    exact (measurable_zeroBiasDensity _).comp (measurable_id.sub measurable_const)
  · rw [funext (nonZeroBiasDensity_eq_zero_of_not h)]; exact measurable_const

/-- **Shift Formula for `nonZeroBiasMeasure`**:
`nonZeroBiasMeasure μ = (zeroBiasMeasure (μ.map (· - ∫ u, u ∂μ))).map (· + ∫ u, u ∂μ)`. -/
theorem nonZeroBiasMeasure_eq_map_zeroBiasMeasure {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h2 : MemLp id 2 μ) (hv : 0 < variance id μ) :
    nonZeroBiasMeasure μ =
      (zeroBiasMeasure (μ.map (fun x ↦ x - ∫ u, u ∂μ))).map (fun y ↦ y + ∫ u, u ∂μ) := by
  set m : ℝ := ∫ u, u ∂μ
  have hm_nzb : Measurable (fun y ↦ ENNReal.ofReal (nonZeroBiasDensity μ y)) :=
    ENNReal.measurable_ofReal.comp (measurable_nonZeroBiasDensity μ)
  refine Measure.ext fun s hs ↦ ?_
  rw [Measure.map_apply (by fun_prop) hs, zeroBiasMeasure_def,
    withDensity_apply _ (hs.preimage (by fun_prop)),
    ← lintegral_indicator (hs.preimage (by fun_prop)),
    nonZeroBiasMeasure_def, withDensity_apply _ hs, ← lintegral_indicator hs]
  nth_rw 1 [← (measurePreserving_add_right volume m).map_eq]
  rw [lintegral_map (hm_nzb.indicator hs) (by fun_prop)]
  refine lintegral_congr_ae (ae_of_all _ fun z ↦ ?_)
  by_cases hz : z + m ∈ s
  · have hmem : z ∈ (fun y : ℝ ↦ y + m) ⁻¹' s := hz
    simp only [Set.indicator_of_mem hz, Set.indicator_of_mem hmem,
      nonZeroBiasDensity_eq_zeroBiasDensity_map_sub h2 hv (z + m)]
    dsimp only [m]; rw [add_sub_cancel_right]
  · have hnmem : z ∉ (fun y : ℝ ↦ y + m) ⁻¹' s := hz
    simp [Set.indicator_of_notMem hz, Set.indicator_of_notMem hnmem]

private lemma integral_withDensity_nonZeroBiasDensity (μ : Measure ℝ) (g : ℝ → ℝ) :
    ∫ y, g y ∂nonZeroBiasMeasure μ = ∫ y, nonZeroBiasDensity μ y * g y ∂volume := by
  have hm : Measurable (fun y ↦ ENNReal.ofReal (nonZeroBiasDensity μ y)) :=
    ENNReal.measurable_ofReal.comp (measurable_nonZeroBiasDensity μ)
  rw [nonZeroBiasMeasure_def,
    integral_withDensity_eq_integral_toReal_smul hm (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  exact integral_congr_ae (ae_of_all _ fun y ↦ by
    dsimp only; rw [ENNReal.toReal_ofReal (nonZeroBiasDensity_nonneg μ y), smul_eq_mul])

/-- For a square-integrable Borel probability measure `μ` with `0 < variance id μ`,
`nonZeroBiasMeasure μ` is a Borel probability measure on `ℝ`. -/
theorem isProbabilityMeasure_nonZeroBiasMeasure {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h2 : MemLp id 2 μ) (hv : 0 < variance id μ) :
    IsProbabilityMeasure (nonZeroBiasMeasure μ) := by
  rw [nonZeroBiasMeasure_eq_map_zeroBiasMeasure h2 hv]
  have hprob_c :=
    isProbabilityMeasure_map_linear (μ := μ) (f := fun x ↦ x - ∫ u, u ∂μ) (by fun_prop)
  have _ := isProbabilityMeasure_zeroBiasMeasure (memLp_two_map_sub h2 _)
    (integral_id_map_sub h2) ((integral_sq_map_sub μ).symm ▸ hv)
  exact isProbabilityMeasure_map_linear (by fun_prop)

/-- `nonZeroBiasDensity μ` is Lebesgue-integrable on `ℝ` for every measure `μ`. -/
theorem integrable_nonZeroBiasDensity (μ : Measure ℝ) :
    Integrable (nonZeroBiasDensity μ) volume := by
  classical
  by_cases h : IsProbabilityMeasure μ ∧ MemLp id 2 μ ∧ 0 < variance id μ
  · obtain ⟨_, h2, hv⟩ := h; rw [funext (nonZeroBiasDensity_eq_zeroBiasDensity_map_sub h2 hv)]
    exact (integrable_zeroBiasDensity _).comp_sub_right (∫ u, u ∂μ)
  · rw [funext (nonZeroBiasDensity_eq_zero_of_not h)]; exact integrable_zero _ _ _

/-- For a square-integrable Borel probability measure `μ` with `0 < variance id μ`,
`∫ y, nonZeroBiasDensity μ y ∂volume = 1`. -/
theorem integral_nonZeroBiasDensity {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h2 : MemLp id 2 μ) (hv : 0 < variance id μ) :
    ∫ y, nonZeroBiasDensity μ y ∂volume = 1 := by
  have _ := isProbabilityMeasure_nonZeroBiasMeasure h2 hv
  have h1 : ∫ y, (1 : ℝ) ∂nonZeroBiasMeasure μ = 1 := by simp
  rwa [integral_withDensity_nonZeroBiasDensity,
    show (fun y ↦ nonZeroBiasDensity μ y * 1) = nonZeroBiasDensity μ from funext fun _ ↦ mul_one _]
    at h1

/-- **Lipschitz Non-Zero-Bias Identity**. -/
theorem integral_sub_mul_eq_variance_mul_integral_deriv_nonZeroBiasMeasure {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (h2 : MemLp id 2 μ) (hv : 0 < variance id μ)
    {K : ℝ≥0} {g : ℝ → ℝ} (hg : LipschitzWith K g) :
    ∫ x, (x - ∫ u, u ∂μ) * g x ∂μ =
      variance id μ * ∫ y, deriv g y ∂nonZeroBiasMeasure μ := by
  set m : ℝ := ∫ u, u ∂μ; let μc : Measure ℝ := μ.map (fun x ↦ x - m)
  let gs : ℝ → ℝ := fun z ↦ g (z + m)
  have hgs_lip : LipschitzWith K gs := LipschitzWith.of_dist_le_mul fun x y ↦ by
    simpa [gs, Real.dist_eq] using hg.dist_le_mul (x + m) (y + m)
  have hprob_c : IsProbabilityMeasure μc := isProbabilityMeasure_map_linear (by fun_prop)
  have h2_c : MemLp id 2 μc := memLp_two_map_sub h2 m
  have hm_c : ∫ z, z ∂μc = 0 := integral_id_map_sub h2
  have hsq_c : ∫ z, z ^ 2 ∂μc = variance id μ := integral_sq_map_sub μ
  have hgz := integral_mul_sub_apply_zero_eq_integral_deriv_genZeroBiasMeasure
    h2_c (hsq_c.symm ▸ hv) hgs_lip
  rw [genZeroBiasMeasure_eq_zeroBiasMeasure h2_c hm_c (hsq_c.symm ▸ hv), hsq_c,
    show deriv gs = fun z ↦ deriv g (z + m) from funext fun z ↦ deriv_comp_add_const g m z] at hgz
  have hlhs : ∫ z, z * (gs z - gs 0) ∂μc = ∫ x, (x - m) * g x ∂μ := by
    have hint_z : Integrable (fun z : ℝ ↦ z) μc := h2_c.integrable one_le_two
    have hint_zgs : Integrable (fun z : ℝ ↦ z * gs z) μc :=
      ((integrable_mul_sub_apply_zero_of_lipschitzWith h2_c hgs_lip).add
        (hint_z.mul_const (gs 0))).congr (ae_of_all _ fun z ↦ by dsimp only [Pi.add_apply]; ring)
    have hsub : (fun z ↦ z * (gs z - gs 0)) = fun z ↦ z * gs z - gs 0 * z := funext fun _ ↦ by ring
    rw [hsub, integral_sub hint_zgs (hint_z.const_mul (gs 0)), integral_const_mul, hm_c, mul_zero,
      sub_zero]
    have haesm : AEStronglyMeasurable (fun z : ℝ ↦ z * gs z) (μ.map (fun x ↦ x - m)) :=
      (continuous_id.mul hgs_lip.continuous).aestronglyMeasurable
    dsimp only [μc]
    rw [integral_map (by fun_prop) haesm]
    exact integral_congr_ae (ae_of_all _ fun x ↦ by simp [gs, sub_add_cancel])
  have hrhs : ∫ z, deriv g (z + m) ∂zeroBiasMeasure μc = ∫ y, deriv g y ∂nonZeroBiasMeasure μ := by
    rw [nonZeroBiasMeasure_eq_map_zeroBiasMeasure h2 hv,
      integral_map (by fun_prop) (measurable_deriv g).aestronglyMeasurable]
  rwa [hlhs, hrhs] at hgz

/-- **Existence of the Non-Zero-Bias Distribution**. -/
theorem isNonZeroBiasMeasure_nonZeroBiasMeasure {μ : Measure ℝ} [hprob : IsProbabilityMeasure μ]
    (h2 : MemLp id 2 μ) (hv : 0 < variance id μ) :
    IsNonZeroBiasMeasure μ (nonZeroBiasMeasure μ) := by
  refine ⟨hprob, isProbabilityMeasure_nonZeroBiasMeasure h2 hv, h2, hv, ?_⟩
  rintro f hf ⟨B, hB⟩
  exact integral_sub_mul_eq_variance_mul_integral_deriv_nonZeroBiasMeasure h2 hv
    (lipschitzWith_of_contDiff_deriv_le hf hB)

/-- Two non-zero-bias distributions of the same measure `μ` coincide. -/
theorem IsNonZeroBiasMeasure.eq_nonZeroBiasMeasure {μ ν : Measure ℝ}
    (h : IsNonZeroBiasMeasure μ ν) : ν = nonZeroBiasMeasure μ := by
  obtain ⟨_, hprob_ν, h2, hv, hid⟩ := h
  have hnz := isNonZeroBiasMeasure_nonZeroBiasMeasure h2 hv
  have hprob_nz : IsProbabilityMeasure (nonZeroBiasMeasure μ) := hnz.2.1
  exact eq_of_forall_contDiff_deriv_integral_eq fun f hf hB ↦
    mul_left_cancel₀ hv.ne' ((hid f hf hB).symm.trans (hnz.2.2.2.2 f hf hB))

/-- **Uniqueness of the Non-Zero-Bias Distribution**. -/
theorem isNonZeroBiasMeasure_iff_eq_nonZeroBiasMeasure {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    (h2 : MemLp id 2 μ) (hv : 0 < variance id μ) :
    IsNonZeroBiasMeasure μ ν ↔ ν = nonZeroBiasMeasure μ :=
  ⟨IsNonZeroBiasMeasure.eq_nonZeroBiasMeasure,
    fun h ↦ h ▸ isNonZeroBiasMeasure_nonZeroBiasMeasure h2 hv⟩

/-- At zero mean (`∫ x, x ∂μ = 0`), `nonZeroBiasMeasure μ = zeroBiasMeasure μ`. -/
theorem nonZeroBiasMeasure_eq_zeroBiasMeasure {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h2 : MemLp id 2 μ) (hm : ∫ x, x ∂μ = 0) (hv : 0 < variance id μ) :
    nonZeroBiasMeasure μ = zeroBiasMeasure μ := by
  rw [nonZeroBiasMeasure_eq_map_zeroBiasMeasure h2 hv, hm]; simp

/-- **Support / Nonnegativity Preservation for Non-Zero-Biasing**. -/
theorem ae_nonneg_nonZeroBiasMeasure {μ : Measure ℝ} (hnn : ∀ᵐ x ∂μ, 0 ≤ x) :
    ∀ᵐ y ∂nonZeroBiasMeasure μ, 0 ≤ y := by
  classical
  by_cases h : IsProbabilityMeasure μ ∧ MemLp id 2 μ ∧ 0 < variance id μ
  · obtain ⟨hprob, h2, hv⟩ := h
    have hnull_μ : μ (Iio 0) = 0 := by
      have h1 := ae_iff.mp hnn; simpa [not_le, Set.Iio_def] using h1
    refine ae_nonneg_withDensity_of_zero_Iio fun y (hy : y < 0) ↦ ?_
    rw [nonZeroBiasDensity_eq_neg_div_setIntegral_Iic h2 hv y]
    simp [Measure.restrict_eq_zero.mpr (measure_mono_null (Iic_subset_Iio.mpr hy) hnull_μ)]
  · rw [nonZeroBiasMeasure_eq_zero_of_not h]; simp

/-- **Scale Equivariance of `nonZeroBiasMeasure`**. -/
theorem nonZeroBiasMeasure_map_const_mul (μ : Measure ℝ) {c : ℝ} (hc : c ≠ 0) :
    nonZeroBiasMeasure (μ.map (fun x ↦ c * x)) = (nonZeroBiasMeasure μ).map (fun y ↦ c * y) := by
  classical
  have hmeas : Measurable (fun x : ℝ ↦ c * x) := by fun_prop
  by_cases h : IsProbabilityMeasure μ ∧ MemLp id 2 μ ∧ 0 < variance id μ
  · obtain ⟨hprob, h2, hv⟩ := h
    have hprob_c := isProbabilityMeasure_map_linear (μ := μ) hmeas
    have h2_c : MemLp id 2 (μ.map (fun x ↦ c * x)) := by
      rw [memLp_map_measure_iff aestronglyMeasurable_id hmeas.aemeasurable]; exact h2.const_mul c
    have hv_c : variance id (μ.map (fun x ↦ c * x)) = c ^ 2 * variance id μ := by
      rw [variance_id_map hmeas.aemeasurable]; exact variance_const_mul c id μ
    have hm_c : ∫ x, x ∂(μ.map (fun x ↦ c * x)) = c * ∫ u, u ∂μ := by
      rw [integral_map hmeas.aemeasurable (by fun_prop), integral_const_mul]
    have hsub : (μ.map (fun x ↦ c * x)).map (fun x ↦ x - c * ∫ u, u ∂μ) =
        (μ.map (fun x ↦ x - ∫ u, u ∂μ)).map (fun z ↦ c * z) := by
      rw [Measure.map_map (by fun_prop) hmeas, Measure.map_map hmeas (by fun_prop)]
      congr 1; funext x; simp [Function.comp_apply]; ring
    have hv_c_pos : 0 < variance id (μ.map (fun x ↦ c * x)) :=
      hv_c.symm ▸ mul_pos (sq_pos_of_ne_zero hc) hv
    rw [nonZeroBiasMeasure_eq_map_zeroBiasMeasure h2_c hv_c_pos,
      hm_c, hsub, zeroBiasMeasure_map_const_mul _ hc,
      nonZeroBiasMeasure_eq_map_zeroBiasMeasure h2 hv,
      Measure.map_map (by fun_prop) hmeas, Measure.map_map hmeas (by fun_prop)]
    congr 1; funext y; simp [Function.comp_apply]; ring
  · rw [nonZeroBiasMeasure_eq_zero_of_not h, Measure.map_zero]
    refine nonZeroBiasMeasure_eq_zero_of_not fun ⟨hprob_c, h2_c, hv_c⟩ ↦ h ?_
    have hinv_map : (μ.map (fun x ↦ c * x)).map (fun y ↦ c⁻¹ * y) = μ := by
      rw [Measure.map_map (by fun_prop) hmeas,
        show (fun y ↦ c⁻¹ * y) ∘ (fun x ↦ c * x) = id from funext fun x ↦ by
          simp [Function.comp_apply, inv_mul_cancel_left₀ hc], Measure.map_id]
    have hprob_μ : IsProbabilityMeasure μ := by
      rw [← hinv_map]; exact isProbabilityMeasure_map_linear (by fun_prop)
    have h2_μ : MemLp id 2 μ := by
      rw [← hinv_map, memLp_map_measure_iff aestronglyMeasurable_id (by fun_prop)]
      exact h2_c.const_mul c⁻¹
    have hv_μ : variance id μ = c⁻¹ ^ 2 * variance id (μ.map (fun x ↦ c * x)) := by
      nth_rw 1 [← hinv_map]; rw [variance_id_map (by fun_prop)]
      exact variance_const_mul c⁻¹ id _
    exact ⟨hprob_μ, h2_μ, hv_μ.symm ▸ mul_pos (sq_pos_of_ne_zero (inv_ne_zero hc)) hv_c⟩

/-- **Translation Equivariance of `nonZeroBiasMeasure`**. -/
theorem nonZeroBiasMeasure_map_add_const (μ : Measure ℝ) (a : ℝ) :
    nonZeroBiasMeasure (μ.map (fun x ↦ x + a)) = (nonZeroBiasMeasure μ).map (fun y ↦ y + a) := by
  classical
  have hmeas : Measurable (fun x : ℝ ↦ x + a) := by fun_prop
  by_cases h : IsProbabilityMeasure μ ∧ MemLp id 2 μ ∧ 0 < variance id μ
  · obtain ⟨hprob, h2, hv⟩ := h
    have hprob_a := isProbabilityMeasure_map_linear (μ := μ) hmeas
    have h2_a : MemLp id 2 (μ.map (fun x ↦ x + a)) := by
      rw [memLp_map_measure_iff aestronglyMeasurable_id hmeas.aemeasurable]
      exact h2.add (memLp_const a)
    have hv_a : variance id (μ.map (fun x ↦ x + a)) = variance id μ := by
      rw [variance_id_map hmeas.aemeasurable]; exact variance_add_const aestronglyMeasurable_id a
    have hm_a : ∫ x, x ∂(μ.map (fun x ↦ x + a)) = (∫ u, u ∂μ) + a := by
      have hid : Integrable (fun x : ℝ ↦ x) μ := h2.integrable one_le_two
      rw [integral_map hmeas.aemeasurable (by fun_prop),
        integral_add hid (integrable_const a), integral_const]; simp
    have hmap_sub : (μ.map (fun x ↦ x + a)).map (fun x ↦ x - ((∫ u, u ∂μ) + a)) =
        μ.map (fun x ↦ x - ∫ u, u ∂μ) := by
      rw [Measure.map_map (by fun_prop) hmeas]; congr 1; funext x; simp [Function.comp_apply]
    rw [nonZeroBiasMeasure_eq_map_zeroBiasMeasure h2_a (hv_a.symm ▸ hv), hm_a, hmap_sub,
      nonZeroBiasMeasure_eq_map_zeroBiasMeasure h2 hv, Measure.map_map (by fun_prop) (by fun_prop)]
    congr 1; funext y; simp [Function.comp_apply]; ring
  · rw [nonZeroBiasMeasure_eq_zero_of_not h, Measure.map_zero]
    refine nonZeroBiasMeasure_eq_zero_of_not fun ⟨hprob_a, h2_a, hv_a⟩ ↦ h ?_
    have hinv_map : (μ.map (fun x ↦ x + a)).map (fun y ↦ y - a) = μ := by
      rw [Measure.map_map (by fun_prop) hmeas,
        show (fun y ↦ y - a) ∘ (fun x ↦ x + a) = id from funext fun x ↦ by
          simp [Function.comp_apply], Measure.map_id]
    have hprob_μ : IsProbabilityMeasure μ := by
      rw [← hinv_map]; exact isProbabilityMeasure_map_linear (by fun_prop)
    have h2_μ : MemLp id 2 μ := by
      rw [← hinv_map, memLp_map_measure_iff aestronglyMeasurable_id (by fun_prop)]
      exact h2_a.sub (memLp_const a)
    have hv_μ : variance id μ = variance id (μ.map (fun x ↦ x + a)) := by
      nth_rw 1 [← hinv_map]; rw [variance_id_map (by fun_prop)]
      exact variance_sub_const aestronglyMeasurable_id a
    exact ⟨hprob_μ, h2_μ, hv_μ ▸ hv_a⟩

/-- Integrability of `|y|` under `nonZeroBiasMeasure μ` whenever `∫ x, |x| ^ 3 ∂μ < ∞`. -/
theorem integrable_abs_nonZeroBiasMeasure {μ : Measure ℝ}
    (h3 : Integrable (fun x : ℝ ↦ |x| ^ 3) μ) :
    Integrable (fun y : ℝ ↦ |y|) (nonZeroBiasMeasure μ) := by
  classical
  by_cases h : IsProbabilityMeasure μ ∧ MemLp id 2 μ ∧ 0 < variance id μ
  · obtain ⟨hprob, h2, hv⟩ := h; set m : ℝ := ∫ u, u ∂μ
    rw [nonZeroBiasMeasure_eq_map_zeroBiasMeasure h2 hv,
      integrable_map_measure (by fun_prop) (by fun_prop)]
    have h3_c : Integrable (fun z : ℝ ↦ |z| ^ 3) (μ.map (fun x ↦ x - m)) := by
      rw [integrable_map_measure (by fun_prop) (by fun_prop)]
      refine ((h3.const_mul 4).add (integrable_const (4 * |m| ^ 3))).mono' (by fun_prop)
        (ae_of_all _ fun x ↦ ?_)
      simp only [Function.comp_apply, Real.norm_eq_abs, abs_pow, abs_abs, Pi.add_apply]
      have hle : (|x| + |m|) ^ 3 ≤ 4 * |x| ^ 3 + 4 * |m| ^ 3 := by
        nlinarith [sq_nonneg (|x| - |m|), abs_nonneg x, abs_nonneg m]
      exact (pow_le_pow_left₀ (abs_nonneg _) (abs_sub x m) 3).trans hle
    have habs_zb : Integrable (fun z : ℝ ↦ |z|) (zeroBiasMeasure (μ.map (fun x ↦ x - m))) := by
      simpa using integrable_abs_pow_zeroBiasMeasure (m := 1) h3_c
    have hprob_c := isProbabilityMeasure_map_linear (μ := μ) (f := fun x ↦ x - m) (by fun_prop)
    have _ := isProbabilityMeasure_zeroBiasMeasure (memLp_two_map_sub h2 m)
      (integral_id_map_sub h2) ((integral_sq_map_sub μ).symm ▸ hv)
    refine (habs_zb.add (integrable_const |m|)).mono' (by fun_prop) (ae_of_all _ fun z ↦ ?_)
    simpa [Function.comp_apply, Real.norm_eq_abs] using abs_add_le z m
  · rw [nonZeroBiasMeasure_eq_zero_of_not h]; exact integrable_zero_measure

/-- **First Absolute Moment of `nonZeroBiasMeasure`**:
`∫ y, |y| ∂nonZeroBiasMeasure μ = ((∫ x, |x| ^ 3 ∂μ) - (∫ x, x ∂μ) * ∫ x, x * |x| ∂μ) /
(2 * variance id μ)`. -/
theorem integral_abs_nonZeroBiasMeasure {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hv : 0 < variance id μ) (h3 : Integrable (fun x : ℝ ↦ |x| ^ 3) μ) :
    ∫ y, |y| ∂nonZeroBiasMeasure μ =
      ((∫ x, |x| ^ 3 ∂μ) - (∫ x, x ∂μ) * ∫ x, x * |x| ∂μ) / (2 * variance id μ) := by
  have h2 := memLp_two_id_of_integrable_abs_pow_add_two (m := 1) h3
  set m : ℝ := ∫ u, u ∂μ; let w : ℝ → ℝ := fun x ↦ x - m
  let K := tailKernel w id id
  have hd : ∀ y : ℝ, HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) y y := fun y ↦
    ((hasDerivAt_pow 2 y).div_const 2).congr_deriv (by ring)
  have hsnd_abs : ∀ x : ℝ, ∫ y, ‖K (x, y)‖ ∂volume = x ^ 2 / 2 * |x - m| := fun x ↦ by
    have hcongr : (fun y ↦ ‖K (x, y)‖) =
        fun y ↦ tailKernel (fun z ↦ |w z|) id (fun y ↦ -y) (x, y) := funext fun y ↦ by
      simp only [K, tailKernel, id_eq]; split_ifs with hy0 hyx hxy
      · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hy0]
      · simp
      · rw [Real.norm_eq_abs, abs_mul, abs_of_neg (not_le.mp hy0)]
      · simp
    rw [integral_congr_ae (ae_of_all _ (congrFun hcongr))]
    rcases le_or_gt 0 x with hx | hx
    · rw [(tailKernel_snd_eq_indicator _ _ _ x).1 hx, integral_indicator measurableSet_Ico,
        integral_const_mul, MeasureTheory.integral_Ico_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le hx]
      simp_rw [id_eq]
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ ↦ hd y)
          (continuous_id.intervalIntegrable 0 x)]
      simp only [w]; norm_num; ring
    · rw [(tailKernel_snd_eq_indicator _ _ _ x).2 hx, integral_indicator measurableSet_Ico,
        integral_const_mul, MeasureTheory.integral_Ico_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le hx.le, intervalIntegral.integral_neg,
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ ↦ hd y)
          (continuous_id.intervalIntegrable x 0)]
      simp only [w]; norm_num; ring
  have hprod : Integrable K (μ.prod volume) := by
    refine (integrable_prod_iff
      (measurable_tailKernel (by fun_prop) measurable_id measurable_id).aestronglyMeasurable).mpr
      ⟨ae_of_all _ (integrable_tailKernel_snd continuous_id continuous_id), ?_⟩
    have hdom : Integrable (fun x : ℝ ↦ (|x| ^ 3 + |m| * x ^ 2) / 2) μ :=
      (h3.add (h2.integrable_sq.const_mul |m|)).div_const 2
    have haesm : AEStronglyMeasurable (fun x ↦ ∫ y, ‖K (x, y)‖ ∂volume) μ :=
      (measurable_tailKernel (by fun_prop) measurable_id measurable_id).norm.stronglyMeasurable
        |>.integral_prod_right'.aestronglyMeasurable
    refine hdom.mono' haesm (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _), hsnd_abs]
    calc x ^ 2 / 2 * |x - m| ≤ x ^ 2 / 2 * (|x| + |m|) :=
          mul_le_mul_of_nonneg_left (abs_sub x m) (by positivity)
      _ = (|x| ^ 3 + |m| * x ^ 2) / 2 := by rw [← sq_abs x]; ring
  have hfub := (integral_prod_symm _ hprod).symm.trans (integral_prod _ hprod)
  have hlhs : (∫ y, ∫ x, K (x, y) ∂μ ∂volume) =
      variance id μ * ∫ y, |y| ∂nonZeroBiasMeasure μ := by
    simp_rw [K, integral_tailKernel_fst]
    rw [integral_withDensity_nonZeroBiasDensity, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_); dsimp only
    by_cases hy0 : 0 ≤ y
    · simp only [hy0, ↓reduceIte, id_eq, nonZeroBiasDensity_eq_div_setIntegral_Ioi h2 hv y,
        abs_of_nonneg hy0]
      dsimp only [w, m]; field_simp [hv.ne']
    · simp only [hy0, ↓reduceIte, id_eq, nonZeroBiasDensity_eq_neg_div_setIntegral_Iic h2 hv y,
        abs_of_neg (not_le.mp hy0)]
      dsimp only [w, m]; field_simp [hv.ne']
  have hsnd_val : ∀ x : ℝ, ∫ y, K (x, y) ∂volume = (|x| ^ 3 - m * (x * |x|)) / 2 := fun x ↦ by
    rcases le_or_gt 0 x with hx | hx
    · rw [(tailKernel_snd_eq_indicator _ _ _ x).1 hx, integral_indicator measurableSet_Ico,
        integral_const_mul, MeasureTheory.integral_Ico_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le hx]
      simp_rw [id_eq]
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ ↦ hd y)
          (continuous_id.intervalIntegrable 0 x), abs_of_nonneg hx]
      dsimp only [w]; norm_num; ring
    · rw [(tailKernel_snd_eq_indicator _ _ _ x).2 hx, integral_indicator measurableSet_Ico,
        integral_const_mul, MeasureTheory.integral_Ico_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le hx.le]
      simp_rw [id_eq]
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ ↦ hd y)
          (continuous_id.intervalIntegrable x 0), abs_of_neg hx]
      dsimp only [w]; norm_num; ring
  have hxm_int : Integrable (fun x : ℝ ↦ x * |x|) μ :=
    h2.integrable_sq.mono' (continuous_id.mul continuous_abs).aestronglyMeasurable
      (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs, abs_mul, abs_abs, ← sq, sq_abs]; exact le_rfl)
  have hrhs : (∫ x, ∫ y, K (x, y) ∂volume ∂μ) =
      ((∫ x, |x| ^ 3 ∂μ) - m * ∫ x, x * |x| ∂μ) / 2 := by
    simp_rw [hsnd_val, integral_div, integral_sub h3 (hxm_int.const_mul m), integral_const_mul]
  rw [hlhs, hrhs] at hfub; rw [eq_div_iff (mul_ne_zero two_ne_zero hv.ne')]; linarith

/-- For `v ≠ 0`, `nonZeroBiasMeasure (gaussianReal m v) = gaussianReal m v`. -/
theorem nonZeroBiasMeasure_gaussianReal (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    nonZeroBiasMeasure (gaussianReal m v) = gaussianReal m v := by
  have hv_pos : 0 < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have h2 : MemLp id 2 (gaussianReal m v) := memLp_id_gaussianReal' 2 ENNReal.ofNat_ne_top
  rw [nonZeroBiasMeasure_eq_map_zeroBiasMeasure h2 (by rw [variance_id_gaussianReal]; exact hv_pos)]
  simp [gaussianReal_map_sub_const, zeroBiasMeasure_gaussianReal hv, gaussianReal_map_add_const]

/-- Every nondegenerate real Gaussian law `gaussianReal m v` (`v ≠ 0`) is its own non-zero-bias
distribution. -/
theorem isNonZeroBiasMeasure_gaussianReal_self {m : ℝ} {v : ℝ≥0} (hv : v ≠ 0) :
    IsNonZeroBiasMeasure (gaussianReal m v) (gaussianReal m v) := by
  have hv_pos : 0 < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have h2 : MemLp id 2 (gaussianReal m v) := memLp_id_gaussianReal' 2 ENNReal.ofNat_ne_top
  have hvar : 0 < variance id (gaussianReal m v) := by rw [variance_id_gaussianReal]; exact hv_pos
  have h := isNonZeroBiasMeasure_nonZeroBiasMeasure h2 hvar
  rwa [nonZeroBiasMeasure_gaussianReal m hv] at h

/-- At zero variance, `nonZeroBiasMeasure (gaussianReal m 0) = 0`. -/
theorem nonZeroBiasMeasure_gaussianReal_zero (m : ℝ) :
    nonZeroBiasMeasure (gaussianReal m 0) = 0 := by
  rw [gaussianReal_zero_var, nonZeroBiasMeasure_dirac]

/-- **Gaussian Fixed-Point Characterization of `nonZeroBiasMeasure`**. -/
theorem nonZeroBiasMeasure_eq_self_iff_eq_gaussianReal {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h2 : MemLp id 2 μ) {m : ℝ} (hm : ∫ x, x ∂μ = m) {v : ℝ≥0} (hv : v ≠ 0)
    (hvar : variance id μ = (v : ℝ)) :
    nonZeroBiasMeasure μ = μ ↔ μ = gaussianReal m v := by
  have hv_pos : 0 < variance id μ := hvar ▸ NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  let μc : Measure ℝ := μ.map (fun x ↦ x - m)
  have hprob_c := isProbabilityMeasure_map_linear (μ := μ) (f := fun x ↦ x - m) (by fun_prop)
  have h2_c : MemLp id 2 μc := memLp_two_map_sub h2 m
  have hm_c : ∫ z, z ∂μc = 0 := by simpa only [μc, hm] using integral_id_map_sub h2
  have hvar_c : ∫ z, z ^ 2 ∂μc = (v : ℝ) := by
    dsimp only [μc]; rw [← hvar, ← hm]; exact integral_sq_map_sub μ
  have hrec : μc.map (fun y ↦ y + m) = μ := by
    dsimp only [μc]; rw [Measure.map_map (by fun_prop) (by fun_prop),
      show (fun y ↦ y + m) ∘ (fun x ↦ x - m) = id from funext fun x ↦ by
        simp [Function.comp_apply], Measure.map_id]
  have hrec_nz : nonZeroBiasMeasure μ = (zeroBiasMeasure μc).map (fun y ↦ y + m) := by
    rw [nonZeroBiasMeasure_eq_map_zeroBiasMeasure h2 hv_pos, hm]
  have hinj_add : Function.Injective (fun ρ : Measure ℝ ↦ ρ.map (fun y ↦ y + m)) := fun ρ₁ ρ₂ h ↦ by
    have h' := congrArg (fun ρ : Measure ℝ ↦ ρ.map (fun x ↦ x - m)) h
    dsimp only at h'
    rw [Measure.map_map (by fun_prop) (by fun_prop), Measure.map_map (by fun_prop) (by fun_prop)]
      at h'
    simpa [Function.comp_def] using h'
  calc nonZeroBiasMeasure μ = μ
      ↔ (zeroBiasMeasure μc).map (fun y ↦ y + m) = μc.map (fun y ↦ y + m) := by rw [hrec_nz, hrec]
    _ ↔ zeroBiasMeasure μc = μc := hinj_add.eq_iff
    _ ↔ μc = gaussianReal 0 v := zeroBiasMeasure_eq_self_iff_eq_gaussianReal h2_c hm_c hv hvar_c
    _ ↔ μ = gaussianReal m v := by
        rw [← hinj_add.eq_iff, hrec, gaussianReal_map_add_const, zero_add]

/-- **Non-Centered Goldstein–Reinert `W₁` Normal Approximation Bound**:
`W₁(μ, gaussianReal (∫ x, x ∂μ) v) ≤ 2 * W₁(μ, nonZeroBiasMeasure μ)`. -/
theorem wassersteinEDist_one_gaussianReal_le_two_mul_nonZeroBiasMeasure {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (h2 : MemLp id 2 μ) {v : ℝ≥0} (hv : v ≠ 0)
    (hvar : variance id μ = (v : ℝ)) :
    TauCeti.wassersteinEDist 1 μ (gaussianReal (∫ x, x ∂μ) v) ≤
      2 * TauCeti.wassersteinEDist 1 μ (nonZeroBiasMeasure μ) := by
  set m : ℝ := ∫ x, x ∂μ
  have hv_pos : 0 < variance id μ := hvar ▸ NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  let e : ℝ ≃ᵐ ℝ := MeasurableEquiv.addRight (-m)
  have he_coe : (e : ℝ → ℝ) = fun x ↦ x - m := funext fun x ↦ (sub_eq_add_neg x m).symm
  have he_isom : Isometry (e : ℝ → ℝ) := fun x y ↦ by simp [e, edist_dist, Real.dist_eq]
  let μc : Measure ℝ := μ.map e
  have hμc_eq : μc = μ.map (fun x ↦ x - m) := by dsimp only [μc]; rw [he_coe]
  have hprob_c := isProbabilityMeasure_map_linear (μ := μ) e.measurable
  have h2_c : MemLp id 2 μc := hμc_eq ▸ memLp_two_map_sub h2 m
  have hm_c : ∫ z, z ∂μc = 0 := hμc_eq ▸ integral_id_map_sub h2
  have hsq_c : ∫ z, z ^ 2 ∂μc = (v : ℝ) := by rw [← hvar, hμc_eq]; exact integral_sq_map_sub μ
  have hgauss_map : (gaussianReal m v).map e = gaussianReal 0 v := by
    rw [he_coe]; simpa [sub_self] using gaussianReal_map_sub_const (μ := m) (v := v) m
  have hnz_map : (nonZeroBiasMeasure μ).map e = zeroBiasMeasure μc := by
    rw [nonZeroBiasMeasure_eq_map_zeroBiasMeasure h2 hv_pos,
      Measure.map_map e.measurable (by fun_prop), hμc_eq]
    simp only [he_coe]
    rw [show (fun x ↦ x - m) ∘ (fun y ↦ y + m) = id from funext fun y ↦ by
      simp [Function.comp_apply], Measure.map_id]
  have hw1 := TauCeti.wassersteinEDist_map_eq (p := 1) e.measurableEmbedding he_isom
  rw [← hw1 μ (gaussianReal m v), ← hw1 μ (nonZeroBiasMeasure μ), hgauss_map, hnz_map]
  exact wassersteinEDist_one_gaussianReal_le_two_mul_zeroBiasMeasure h2_c hm_c hv hsq_c

private lemma bernoulli_half_ne_nonZeroBiasMeasure :
    let μ : Measure ℝ := ENNReal.ofReal (1 - (1 / 2 : ℝ)) • Measure.dirac (0 : ℝ) +
      ENNReal.ofReal (1 / 2 : ℝ) • Measure.dirac (1 : ℝ)
    μ ≠ nonZeroBiasMeasure μ := by
  intro μ heq
  have hsing := congrArg (fun ρ : Measure ℝ ↦ ρ {1}) heq
  have hrhs : nonZeroBiasMeasure μ {1} = 0 := by
    rw [nonZeroBiasMeasure_def, withDensity_apply _ (measurableSet_singleton (1 : ℝ))]; simp
  have hlhs : μ {1} = ENNReal.ofReal (1 / 2) := by
    dsimp only [μ]
    simp [Measure.dirac_apply' _ (measurableSet_singleton (1 : ℝ)), show (0 : ℝ) ≠ 1 by norm_num]
  rw [hlhs, hrhs] at hsing; simp at hsing

/-- Positive non-vacuity witness for `IsNonZeroBiasMeasure`. -/
theorem exists_isNonZeroBiasMeasure : ∃ μ ν : Measure ℝ, IsNonZeroBiasMeasure μ ν :=
  ⟨gaussianReal 1 1, gaussianReal 1 1, isNonZeroBiasMeasure_gaussianReal_self one_ne_zero⟩

/-- Negative non-vacuity witness for `IsNonZeroBiasMeasure` on probability measures. -/
theorem exists_not_isNonZeroBiasMeasure :
    ∃ μ ν : Measure ℝ, IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
      ¬ IsNonZeroBiasMeasure μ ν := by
  obtain ⟨hprob, _, _, _⟩ := bernoulli_moments (p := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
  exact ⟨_, _, hprob, hprob, fun hnz ↦
    bernoulli_half_ne_nonZeroBiasMeasure hnz.eq_nonZeroBiasMeasure⟩

/-- Positive non-vacuity witness for `HasNonZeroBiasLaw` on a `[Nontrivial]` probability space. -/
theorem exists_hasNonZeroBiasLaw :
    ∃ (Ω : Type) (_ : Nontrivial Ω) (m₀ : MeasurableSpace Ω) (P : @Measure Ω m₀)
      (_ : IsProbabilityMeasure P) (W W' : Ω → ℝ),
      @HasNonZeroBiasLaw Ω Ω m₀ m₀ W P W' P :=
  ⟨ℝ, inferInstance, inferInstance, gaussianReal 1 1, inferInstance, id, id,
    aemeasurable_id, aemeasurable_id, by
      simpa only [Measure.map_id] using isNonZeroBiasMeasure_gaussianReal_self one_ne_zero⟩

/-- Negative non-tautology witness for `HasNonZeroBiasLaw` on a `[Nontrivial]` probability space. -/
theorem exists_not_hasNonZeroBiasLaw :
    ∃ (Ω : Type) (_ : Nontrivial Ω) (m₀ : MeasurableSpace Ω) (P : @Measure Ω m₀)
      (_ : IsProbabilityMeasure P) (W W' : Ω → ℝ),
      ¬ @HasNonZeroBiasLaw Ω Ω m₀ m₀ W P W' P := by
  obtain ⟨hprob, _, _, _⟩ := bernoulli_moments (p := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
  refine ⟨ℝ, inferInstance, inferInstance, _, hprob, id, id, fun h ↦ ?_⟩
  have hnz := h.2.2; rw [Measure.map_id] at hnz
  exact bernoulli_half_ne_nonZeroBiasMeasure hnz.eq_nonZeroBiasMeasure

end NonZeroBiasProperties

end ProbabilityTheory
