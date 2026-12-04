module

public import PaperLib.Probability.CentralLimitTheorem.MartingaleBerryEsseen.Reduction
public import PaperLib.Probability.Martingale.BurkholderDavisGundy

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Probability.BorelCantelli
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Rademacher.Basic

/-!
# Logarithm-Free Gaussian Spatial De-Smoothing and Fractional Rademacher Padding

This module develops the first two building blocks for logarithm-free Gaussian heat smoothing of
martingales carrying fractional $(2 + 2\delta)$-moments ($\delta > 0$):

1. **Linear Gaussian spatial de-smoothing**
   (`ProbabilityTheory.kolmogorovSmirnovDist_le_of_gaussian_smooth_linear`): rewriting the smoothed
   cumulative distribution via Fubini convolution against $\mathcal{N}(0, 1)$ bounds the tail error
   by $(1 - \Phi(2)) D_{\mathrm{KS}}(\mu, \mathcal{N}(0, 1))$ rather than $1 - \Phi(L)$, yielding
   $D_{\mathrm{KS}}(\mu, \mathcal{N}(0, 1)) \le 2 B + 6\delta$ without any logarithmic factor.
2. **Adaptive-step fractional Rademacher padding**
   (`ProbabilityTheory.rademacher_pad_fractional_spec`): padding a sub-unit predictable-QV
   martingale difference sequence with independent Rademacher steps at an adaptive step size chosen
   from the strict $(2 + 2\delta)$-moment slack preserves membership in
   `ProbabilityTheory.haeuslerCleanSet` while controlling both the conditional variance and the
   conditional $(2 + 2\delta)$-th moment of the Rademacher tail via Burkholder–Davis–Gundy.

## Main declarations

* `ProbabilityTheory.kolmogorovSmirnovDist_le_of_gaussian_smooth_linear`: logarithm-free linear
  Gaussian spatial de-smoothing inequality.
* `ProbabilityTheory.haeuslerCleanSet`, `ProbabilityTheory.haeuslerCleanSup`,
  `ProbabilityTheory.haeuslerCleanConst`: clean fractional-moment unit-QV martingale discrepancy
  set, its extremal supremum, and explicit constant $C_{\mathrm{clean}}(\delta, B) > 0$.
* `ProbabilityTheory.kolmogorovSmirnovDist_le_haeuslerCleanSup`: universe-polymorphic domination by
  `ProbabilityTheory.haeuslerCleanSup`.
* `ProbabilityTheory.rademacher_pad_fractional_spec`: adaptive-step Rademacher padding preserving
  strict $(2 + 2\delta)$-moment slack.
* `ProbabilityTheory.exists_nontrivial_desmoothing_bool`: fair-coin non-vacuity witness for
  `ProbabilityTheory.kolmogorovSmirnovDist_le_of_gaussian_smooth_linear`.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal MeasureTheory NNReal ProbabilityTheory Topology

namespace ProbabilityTheory

/-! ### Section 1: Logarithm-free linear Gaussian spatial de-smoothing -/

section LinearDesmoothing

private lemma abs_cdf_gaussianReal_zero_one_sub_le_local (a b : ℝ) :
    |cdf (gaussianReal 0 1) a - cdf (gaussianReal 0 1) b| ≤ |a - b| := by
  have hpdf_le (x : ℝ) : gaussianPDFReal 0 1 x ≤ 1 := by
    rw [gaussianPDFReal_def]; simp only [NNReal.coe_one, mul_one, sub_zero]
    have hpi : 1 ≤ Real.sqrt (2 * Real.pi) := by
      rw [Real.le_sqrt zero_le_one (by positivity), one_pow]; linarith [Real.two_le_pi]
    have hexp : Real.exp (-x ^ 2 / 2) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by linarith [sq_nonneg x])
    exact (mul_le_mul (inv_le_one_of_one_le₀ hpi) hexp (Real.exp_pos _).le (by positivity)).trans_eq
      (one_mul 1)
  have hm := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun x ↦ cdf (gaussianReal 0 1) x) (f' := gaussianPDFReal 0 1)
    (fun x _ ↦ (TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero x).hasDerivWithinAt)
    (fun x _ ↦ by rw [Real.norm_of_nonneg (gaussianPDFReal_nonneg 0 1 x)]; exact hpdf_le x)
    convex_univ (Set.mem_univ b) (Set.mem_univ a)
  simpa [Real.norm_eq_abs] using hm

private lemma integral_cdf_gaussian_fubini (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {δ : ℝ} (hδ : 0 < δ) (y : ℝ) :
    ∫ x, cdf (gaussianReal 0 1) ((y - x) / δ) ∂μ =
      ∫ z, cdf μ (y - δ * z) ∂gaussianReal 0 1 := by
  let γ : Measure ℝ := gaussianReal 0 1
  let E : Set (ℝ × ℝ) := {p | p.1 + δ * p.2 ≤ y}
  have hE_meas : MeasurableSet E :=
    isClosed_le (continuous_fst.add (continuous_const.mul continuous_snd)) continuous_const
      |>.measurableSet
  have hind_int : Integrable (E.indicator (fun _ : ℝ × ℝ ↦ (1 : ℝ))) (μ.prod γ) :=
    (integrable_const (1 : ℝ)).indicator hE_meas
  have h1 : ∫ p, E.indicator (fun _ ↦ (1 : ℝ)) p ∂(μ.prod γ) =
      ∫ x, cdf γ ((y - x) / δ) ∂μ := by
    rw [integral_prod _ hind_int]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only
    have hsec : (fun z : ℝ ↦ E.indicator (fun _ ↦ (1 : ℝ)) (x, z)) =
        (Set.Iic ((y - x) / δ)).indicator (fun _ ↦ (1 : ℝ)) := by
      ext z
      have hiff : x + δ * z ≤ y ↔ z ≤ (y - x) / δ := by
        rw [le_div_iff₀ hδ]; constructor <;> intro h <;> linarith
      by_cases hz : z ≤ (y - x) / δ
      · have hE : (x, z) ∈ E := hiff.mpr hz
        simp [hE, hz]
      · have hE : (x, z) ∉ E := fun h ↦ hz (hiff.mp h)
        simp [hE, hz]
    rw [hsec, integral_indicator_const _ measurableSet_Iic, smul_eq_mul, mul_one, cdf_eq_real]
  have h2 : ∫ p, E.indicator (fun _ ↦ (1 : ℝ)) p ∂(μ.prod γ) =
      ∫ z, cdf μ (y - δ * z) ∂γ := by
    rw [integral_prod_symm _ hind_int]
    refine integral_congr_ae (.of_forall fun z ↦ ?_)
    dsimp only
    have hsec : (fun x : ℝ ↦ E.indicator (fun _ ↦ (1 : ℝ)) (x, z)) =
        (Set.Iic (y - δ * z)).indicator (fun _ ↦ (1 : ℝ)) := by
      ext x
      have hiff : x + δ * z ≤ y ↔ x ≤ y - δ * z := by constructor <;> intro h <;> linarith
      by_cases hx : x ≤ y - δ * z
      · have hE : (x, z) ∈ E := hiff.mpr hx
        simp [hE, hx]
      · have hE : (x, z) ∉ E := fun h ↦ hx (hiff.mp h)
        simp [hE, hx]
    rw [hsec, integral_indicator_const _ measurableSet_Iic, smul_eq_mul, mul_one, cdf_eq_real]
  exact h1.symm.trans h2

private lemma integral_cdf_gaussianReal_conv {δ : ℝ} (hδ : 0 < δ) (y : ℝ) :
    ∫ z, cdf (gaussianReal 0 1) (y - δ * z) ∂gaussianReal 0 1 =
      cdf (gaussianReal 0 1) (y / Real.sqrt (1 + δ ^ 2)) := by
  rw [← integral_cdf_gaussian_fubini (gaussianReal 0 1) hδ y]
  let γ : Measure ℝ := gaussianReal 0 1
  let vδ : ℝ≥0 := NNReal.mk (δ ^ 2) (sq_nonneg δ)
  let E : Set (ℝ × ℝ) := {p | p.1 + δ * p.2 ≤ y}
  have hE_meas : MeasurableSet E :=
    isClosed_le (continuous_fst.add (continuous_const.mul continuous_snd)) continuous_const
      |>.measurableSet
  have hind_int : Integrable (E.indicator (fun _ : ℝ × ℝ ↦ (1 : ℝ))) (γ.prod γ) :=
    (integrable_const (1 : ℝ)).indicator hE_meas
  have hlhs : ∫ x, cdf γ ((y - x) / δ) ∂γ = (γ.prod γ).real E := by
    rw [show (γ.prod γ).real E = ∫ p, E.indicator (fun _ ↦ (1 : ℝ)) p ∂(γ.prod γ) by
      rw [integral_indicator_const _ hE_meas, smul_eq_mul, mul_one]]
    rw [integral_prod _ hind_int]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only
    have hsec : (fun z : ℝ ↦ E.indicator (fun _ ↦ (1 : ℝ)) (x, z)) =
        (Set.Iic ((y - x) / δ)).indicator (fun _ ↦ (1 : ℝ)) := by
      ext z
      have hiff : x + δ * z ≤ y ↔ z ≤ (y - x) / δ := by
        rw [le_div_iff₀ hδ]; constructor <;> intro h <;> linarith
      by_cases hz : z ≤ (y - x) / δ
      · simp [show (x, z) ∈ E from hiff.mpr hz, hz]
      · simp [show (x, z) ∉ E from fun h ↦ hz (hiff.mp h), hz]
    rw [hsec, integral_indicator_const _ measurableSet_Iic, smul_eq_mul, mul_one, cdf_eq_real]
  rw [hlhs]
  have hmap_δ : γ.map (fun z : ℝ ↦ δ * z) = gaussianReal 0 vδ := by
    have h := gaussianReal_map_const_mul (μ := 0) (v := 1) δ
    simpa [γ, vδ, mul_zero, mul_one] using h
  have hmap_sum : (γ.prod γ).map (fun p : ℝ × ℝ ↦ p.1 + δ * p.2) =
      gaussianReal 0 (1 + vδ) := by
    have hcomp : (fun p : ℝ × ℝ ↦ p.1 + δ * p.2) =
        (fun q : ℝ × ℝ ↦ q.1 + q.2) ∘ Prod.map id (fun z : ℝ ↦ δ * z) := rfl
    rw [hcomp, ← Measure.map_map measurable_add (measurable_id.prodMap (measurable_const_mul δ)),
      ← Measure.map_prod_map γ γ measurable_id (measurable_const_mul δ), Measure.map_id, hmap_δ]
    change γ ∗ gaussianReal 0 vδ = gaussianReal 0 (1 + vδ)
    simpa [γ] using (gaussianReal_conv_gaussianReal (m₁ := 0) (m₂ := 0) (v₁ := 1) (v₂ := vδ))
  have hpre : E = (fun p : ℝ × ℝ ↦ p.1 + δ * p.2) ⁻¹' Set.Iic y := rfl
  have hv_ne : (1 + vδ : ℝ≥0) ≠ 0 := by
    intro h0
    have : (0 : ℝ) < ((1 + vδ : ℝ≥0) : ℝ) := by push_cast; positivity
    simp [h0] at this
  have hsum_m : Measurable (fun p : ℝ × ℝ ↦ p.1 + δ * p.2) :=
    measurable_fst.add (measurable_const.mul measurable_snd)
  rw [hpre, ← map_measureReal_apply hsum_m measurableSet_Iic, hmap_sum, ← cdf_eq_real,
    TauCeti.Probability.cdf_gaussianReal_eq_cdf_zero_one 0 hv_ne y]
  simp [vδ]

/-- **Logarithm-free linear Gaussian spatial de-smoothing inequality**: if a probability measure
`μ` on `ℝ` satisfies `|∫ x, Φ((y - x) / δ) ∂μ - Φ(y / √(1 + δ^2))| ≤ B` for all `y : ℝ` (`0 < δ`),
then `kolmogorovSmirnovDist μ (gaussianReal 0 1) ≤ 2 * B + 6 * δ`. -/
theorem kolmogorovSmirnovDist_le_of_gaussian_smooth_linear {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {δ B : ℝ} (hδ : 0 < δ)
    (hsmooth : ∀ y : ℝ, |∫ x, cdf (gaussianReal 0 1) ((y - x) / δ) ∂μ -
      cdf (gaussianReal 0 1) (y / Real.sqrt (1 + δ ^ 2))| ≤ B) :
    kolmogorovSmirnovDist μ (gaussianReal 0 1) ≤ 2 * B + 6 * δ := by
  let γ : Measure ℝ := gaussianReal 0 1
  set η : ℝ := kolmogorovSmirnovDist μ γ
  have hη_nn : 0 ≤ η := kolmogorovSmirnovDist_nonneg μ γ
  have hB_nn : 0 ≤ B := (abs_nonneg _).trans (hsmooth 0)
  have htail2 : 1 - cdf γ 2 ≤ 1 / 5 := by
    have hm := measure_ge_le_exp_mul_mgf (μ := γ) (X := id) 2 zero_le_two
      (integrable_exp_mul_gaussianReal 2)
    have hmgf : mgf id γ 2 = Real.exp 2 := by rw [mgf_id_gaussianReal]; norm_num
    have hsub : (Set.Ioi (2 : ℝ) : Set ℝ) ⊆ {x : ℝ | 2 ≤ id x} := fun _ hx ↦ le_of_lt hx
    have hioi : 1 - cdf γ 2 = γ.real (Set.Ioi 2) := by
      have h := TauCeti.Probability.measureReal_Ioi_gaussianReal_eq_cdf 0 one_ne_zero 2
      simp only [zero_sub, NNReal.coe_one, Real.sqrt_one, div_one] at h
      rw [TauCeti.Probability.cdf_gaussianReal_zero_one_neg] at h
      exact h.symm
    have hexp5 : (5 : ℝ) ≤ Real.exp 2 := by
      have hs := Real.sum_le_exp_of_nonneg (zero_le_two : (0 : ℝ) ≤ 2) 3
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        Nat.factorial, pow_zero, pow_one, Nat.cast_one, div_one] at hs
      norm_num at hs; linarith
    have hexp_neg2 : Real.exp (-2) ≤ 1 / 5 := by
      rw [Real.exp_neg, one_div]; exact inv_anti₀ (by positivity) hexp5
    calc 1 - cdf γ 2 = γ.real (Set.Ioi 2) := hioi
      _ ≤ γ.real {x : ℝ | 2 ≤ id x} := measureReal_mono hsub
      _ ≤ Real.exp (-2 * 2) * mgf id γ 2 := hm
      _ = Real.exp (-2) := by rw [hmgf, ← Real.exp_add]; norm_num
      _ ≤ 1 / 5 := hexp_neg2
  have hcdf2_ge : 4 / 5 ≤ cdf γ 2 := by linarith
  have hcdf2_pos : 0 < cdf γ 2 := by linarith
  have habs_int_le : ∫ z, |z| ∂γ ≤ 1 := by
    rw [TauCeti.Probability.integral_abs_gaussianReal 1, NNReal.coe_one, mul_one]
    exact Real.sqrt_le_one.mpr ((div_le_one (by positivity)).mpr Real.two_le_pi)
  have hconv_id (y : ℝ) :
      ∫ z, (cdf μ (y - δ * z) - cdf γ (y - δ * z)) ∂γ =
        (∫ x, cdf γ ((y - x) / δ) ∂μ) - cdf γ (y / Real.sqrt (1 + δ ^ 2)) := by
    have hm1 : Integrable (fun z : ℝ ↦ cdf μ (y - δ * z)) γ :=
      Integrable.of_bound
        ((cdf μ).mono.measurable.comp
          (measurable_const.sub (measurable_const_mul δ))).aestronglyMeasurable
        1 (.of_forall fun z ↦ by rw [Real.norm_of_nonneg (cdf_nonneg _ _)]; exact cdf_le_one _ _)
    have hm2 : Integrable (fun z : ℝ ↦ cdf γ (y - δ * z)) γ :=
      Integrable.of_bound
        ((cdf γ).mono.measurable.comp
          (measurable_const.sub (measurable_const_mul δ))).aestronglyMeasurable
        1 (.of_forall fun z ↦ by rw [Real.norm_of_nonneg (cdf_nonneg _ _)]; exact cdf_le_one _ _)
    rw [integral_sub hm1 hm2, integral_cdf_gaussian_fubini μ hδ y,
      integral_cdf_gaussianReal_conv hδ y]
  let g : ℝ → ℝ := fun t ↦ cdf μ t - cdf γ t
  have hg_int (y : ℝ) : Integrable (fun z : ℝ ↦ g (y - δ * z)) γ := by
    have hm : Measurable (fun z : ℝ ↦ g (y - δ * z)) :=
      ((cdf μ).mono.measurable.sub (cdf γ).mono.measurable).comp
        (measurable_const.sub (measurable_const_mul δ))
    refine Integrable.of_bound hm.aestronglyMeasurable 1 (.of_forall fun z ↦ ?_)
    rw [Real.norm_eq_abs, abs_sub_le_iff]
    exact ⟨by linarith [cdf_le_one μ (y - δ * z), cdf_nonneg γ (y - δ * z)],
      by linarith [cdf_le_one γ (y - δ * z), cdf_nonneg μ (y - δ * z)]⟩
  have hlin_int : Integrable (fun z : ℝ ↦ δ * (2 + |z|)) γ :=
    ((integrable_const (2 : ℝ)).add
      (TauCeti.Probability.integrable_abs_gaussianReal 0 1)).const_mul δ
  have hlin_val : ∫ z, δ * (2 + |z|) ∂γ ≤ 3 * δ := by
    rw [integral_const_mul, integral_add (integrable_const _)
      (TauCeti.Probability.integrable_abs_gaussianReal 0 1),
      integral_const, probReal_univ, smul_eq_mul, one_mul]
    nlinarith
  have hpt_x (x : ℝ) : |g x| ≤ (B + (1 - cdf γ 2) * η + 3 * δ) / cdf γ 2 := by
    have hup : cdf γ 2 * g x ≤ B + (1 - cdf γ 2) * η + 3 * δ := by
      let low_up : ℝ → ℝ := fun z ↦
        (Set.Iic (2 : ℝ)).indicator (fun _ ↦ g x) z -
          (Set.Ioi (2 : ℝ)).indicator (fun _ ↦ η) z - δ * (2 + |z|)
      have hi_ic : Integrable ((Set.Iic (2 : ℝ)).indicator (fun _ : ℝ ↦ g x)) γ :=
        (integrable_const (g x)).indicator measurableSet_Iic
      have hi_oi : Integrable ((Set.Ioi (2 : ℝ)).indicator (fun _ : ℝ ↦ η)) γ :=
        (integrable_const η).indicator measurableSet_Ioi
      have hlow_int : Integrable low_up γ := (hi_ic.sub hi_oi).sub hlin_int
      have hpt (z : ℝ) : low_up z ≤ g (x + 2 * δ - δ * z) := by
        dsimp only [low_up]
        by_cases hz : z ≤ 2
        · simp only [Set.indicator_of_mem (Set.mem_Iic.mpr hz),
            Set.indicator_of_notMem (show z ∉ Set.Ioi (2 : ℝ) from not_lt.mpr hz), sub_zero]
          have hm_cdf : cdf μ x ≤ cdf μ (x + 2 * δ - δ * z) := (cdf μ).mono (by nlinarith)
          have hlip := (abs_sub_le_iff.mp
            (abs_cdf_gaussianReal_zero_one_sub_le_local (x + 2 * δ - δ * z) x)).1
          have harg : |x + 2 * δ - δ * z - x| ≤ δ * (2 + |z|) := by
            rw [show x + 2 * δ - δ * z - x = δ * (2 - z) by ring, abs_mul, abs_of_pos hδ]
            refine mul_le_mul_of_nonneg_left ?_ hδ.le
            calc |2 - z| ≤ |(2 : ℝ)| + |z| := abs_sub 2 z
              _ = 2 + |z| := by norm_num
          dsimp only [g]; linarith
        · push Not at hz
          simp only [Set.indicator_of_notMem (show z ∉ Set.Iic (2 : ℝ) from not_le.mpr hz),
            Set.indicator_of_mem (Set.mem_Ioi.mpr hz), zero_sub]
          have hks := (abs_le.mp
            (abs_cdf_sub_le_kolmogorovSmirnovDist μ γ (x + 2 * δ - δ * z))).1
          have hnn : 0 ≤ δ * (2 + |z|) := by positivity
          dsimp only [g]; linarith
      have hm_int := integral_mono hlow_int (hg_int (x + 2 * δ)) hpt
      have hsm_up : ∫ z, g (x + 2 * δ - δ * z) ∂γ ≤ B :=
        (hconv_id (x + 2 * δ)).trans_le (abs_le.mp (hsmooth (x + 2 * δ))).2
      have hi1 := integral_sub (hi_ic.sub hi_oi) hlin_int
      have hi2 := integral_sub hi_ic hi_oi
      simp only [Pi.sub_apply] at hi1 hi2
      have hioi2 : γ.real (Set.Ioi 2) = 1 - cdf γ 2 := by
        have h := TauCeti.Probability.measureReal_Ioi_gaussianReal_eq_cdf 0 one_ne_zero 2
        simp only [zero_sub, NNReal.coe_one, Real.sqrt_one, div_one] at h
        rw [TauCeti.Probability.cdf_gaussianReal_zero_one_neg] at h
        exact h
      dsimp only [low_up] at hm_int
      rw [hi1, hi2, integral_indicator_const _ measurableSet_Iic,
        integral_indicator_const _ measurableSet_Ioi, smul_eq_mul, smul_eq_mul,
        ← cdf_eq_real, hioi2] at hm_int
      linarith
    have hdn : cdf γ 2 * (-g x) ≤ B + (1 - cdf γ 2) * η + 3 * δ := by
      let low_dn : ℝ → ℝ := fun z ↦
        (Set.Ioi (-2 : ℝ)).indicator (fun _ ↦ -g x) z -
          (Set.Iic (-2 : ℝ)).indicator (fun _ ↦ η) z - δ * (2 + |z|)
      have hi_oi2 : Integrable ((Set.Ioi (-2 : ℝ)).indicator (fun _ : ℝ ↦ -g x)) γ :=
        (integrable_const (-g x)).indicator measurableSet_Ioi
      have hi_ic2 : Integrable ((Set.Iic (-2 : ℝ)).indicator (fun _ : ℝ ↦ η)) γ :=
        (integrable_const η).indicator measurableSet_Iic
      have hlow_int : Integrable low_dn γ := (hi_oi2.sub hi_ic2).sub hlin_int
      have hpt (z : ℝ) : low_dn z ≤ -g (x - 2 * δ - δ * z) := by
        dsimp only [low_dn]
        by_cases hz : -2 < z
        · simp only [Set.indicator_of_mem (Set.mem_Ioi.mpr hz),
            Set.indicator_of_notMem (show z ∉ Set.Iic (-2 : ℝ) from not_le.mpr hz), sub_zero]
          have hm_cdf : cdf μ (x - 2 * δ - δ * z) ≤ cdf μ x := (cdf μ).mono (by nlinarith)
          have hlip := (abs_sub_le_iff.mp
            (abs_cdf_gaussianReal_zero_one_sub_le_local x (x - 2 * δ - δ * z))).1
          have harg : |x - (x - 2 * δ - δ * z)| ≤ δ * (2 + |z|) := by
            rw [show x - (x - 2 * δ - δ * z) = δ * (2 + z) by ring, abs_mul, abs_of_pos hδ]
            refine mul_le_mul_of_nonneg_left ?_ hδ.le
            calc |2 + z| ≤ |(2 : ℝ)| + |z| := abs_add_le 2 z
              _ = 2 + |z| := by norm_num
          dsimp only [g]; linarith
        · have hz_le : z ≤ -2 := not_lt.mp hz
          simp only [Set.indicator_of_notMem (show z ∉ Set.Ioi (-2 : ℝ) from hz),
            Set.indicator_of_mem (Set.mem_Iic.mpr hz_le), zero_sub]
          have hks := (abs_le.mp
            (abs_cdf_sub_le_kolmogorovSmirnovDist μ γ (x - 2 * δ - δ * z))).2
          have hnn : 0 ≤ δ * (2 + |z|) := by positivity
          dsimp only [g]; linarith
      have hm_int := integral_mono hlow_int ((hg_int (x - 2 * δ)).neg) hpt
      have hsm_dn : ∫ z, -g (x - 2 * δ - δ * z) ∂γ ≤ B := by
        rw [integral_neg, hconv_id (x - 2 * δ)]
        linarith [(abs_le.mp (hsmooth (x - 2 * δ))).1]
      have hi1 := integral_sub (hi_oi2.sub hi_ic2) hlin_int
      have hi2 := integral_sub hi_oi2 hi_ic2
      simp only [Pi.sub_apply] at hi1 hi2
      have hioi_neg2 : γ.real (Set.Ioi (-2)) = cdf γ 2 := by
        have h := TauCeti.Probability.measureReal_Ioi_gaussianReal_eq_cdf 0 one_ne_zero (-2)
        simp only [zero_sub, neg_neg, NNReal.coe_one, Real.sqrt_one, div_one] at h
        exact h
      have hiic_neg2 : γ.real (Set.Iic (-2)) = 1 - cdf γ 2 := by
        rw [← cdf_eq_real, TauCeti.Probability.cdf_gaussianReal_zero_one_neg]
      dsimp only [low_dn, Pi.neg_apply] at hm_int
      rw [hi1, hi2, integral_indicator_const _ measurableSet_Ioi,
        integral_indicator_const _ measurableSet_Iic, smul_eq_mul, smul_eq_mul,
        hioi_neg2, hiic_neg2] at hm_int
      linarith
    rw [abs_le, ← neg_div, le_div_iff₀' hcdf2_pos, div_le_iff₀' hcdf2_pos]
    exact ⟨by linarith, hup⟩
  have hη_le : η ≤ (B + (1 - cdf γ 2) * η + 3 * δ) / cdf γ 2 :=
    kolmogorovSmirnovDist_le_iff.mpr hpt_x
  rw [le_div_iff₀' hcdf2_pos] at hη_le
  nlinarith

end LinearDesmoothing

/-! ### Section 2: Clean fractional-moment supremum and adaptive Rademacher padding -/

section CleanFractionalSupAndPadding

/-- The set of Kolmogorov–Smirnov distances to `gaussianReal 0 1` achieved by clean
`(2 * τ)`-bounded
unit-predictable-QV martingale difference sequences on `Ω : Type` satisfying the strict fractional
moment budget `∑ j < m, ∫ |d_j|^(2 + 2 * δ) ∂ν < B * τ ^ (3 + 2 * δ)`. -/
def haeuslerCleanSet (δ B τ : ℝ) : Set ℝ :=
  { r : ℝ | ∃ (m : ℕ) (Ω : Type) (mΩ : MeasurableSpace Ω) (ν : Measure Ω)
      (_ : IsProbabilityMeasure ν) (ℱ : Filtration ℕ mΩ) (d v : ℕ → Ω → ℝ),
      @IsCleanUnitQVMartingale Ω mΩ m (2 * τ) ν ℱ d v ∧
      (∑ j ∈ Finset.range m, ∫ ω, |d j ω| ^ (2 + 2 * δ) ∂ν) < B * τ ^ (3 + 2 * δ) ∧
      r = kolmogorovSmirnovDist (ν.map (fun ω ↦ ∑ j ∈ Finset.range m, d j ω)) (gaussianReal 0 1) }

/-- Extremal Kolmogorov–Smirnov discrepancy over `ProbabilityTheory.haeuslerCleanSet` (with `0`
inserted so the supremum is nonnegative and well-defined for all parameters). -/
def haeuslerCleanSup (δ B τ : ℝ) : ℝ := sSup (insert 0 (haeuslerCleanSet δ B τ))

private lemma bddAbove_insert_haeuslerCleanSet (δ B τ : ℝ) :
    BddAbove (insert (0 : ℝ) (haeuslerCleanSet δ B τ)) := ⟨1, fun r hr ↦ by
  rcases Set.mem_insert_iff.mp hr with rfl | ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩
  · exact zero_le_one
  · exact kolmogorovSmirnovDist_le_one _ _⟩

/-- `ProbabilityTheory.haeuslerCleanSup` is nonnegative for all `δ, B, τ : ℝ`. -/
@[simp]
theorem haeuslerCleanSup_nonneg (δ B τ : ℝ) : 0 ≤ haeuslerCleanSup δ B τ :=
  le_csSup (bddAbove_insert_haeuslerCleanSet δ B τ) (Set.mem_insert 0 _)

/-- `ProbabilityTheory.haeuslerCleanSup` is bounded above by `1` for all `δ, B, τ : ℝ`. -/
theorem haeuslerCleanSup_le_one (δ B τ : ℝ) : haeuslerCleanSup δ B τ ≤ 1 :=
  csSup_le ⟨0, Set.mem_insert 0 _⟩ fun r hr ↦ by
    rcases Set.mem_insert_iff.mp hr with rfl | ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩
    · exact zero_le_one
    · exact kolmogorovSmirnovDist_le_one _ _

/-- Universal upper-bound characterization of `ProbabilityTheory.haeuslerCleanSup` over
`Ω : Type`. -/
theorem haeuslerCleanSup_le_of_forall {δ B τ C : ℝ} (hC : 0 ≤ C)
    (h : ∀ (m : ℕ) (Ω : Type) (mΩ : MeasurableSpace Ω) (ν : Measure Ω)
      [IsProbabilityMeasure ν] (ℱ : Filtration ℕ mΩ) (d v : ℕ → Ω → ℝ),
      @IsCleanUnitQVMartingale Ω mΩ m (2 * τ) ν ℱ d v →
      (∑ j ∈ Finset.range m, ∫ ω, |d j ω| ^ (2 + 2 * δ) ∂ν) < B * τ ^ (3 + 2 * δ) →
      kolmogorovSmirnovDist (ν.map (fun ω ↦ ∑ j ∈ Finset.range m, d j ω)) (gaussianReal 0 1) ≤ C) :
    haeuslerCleanSup δ B τ ≤ C :=
  csSup_le ⟨0, Set.mem_insert 0 _⟩ fun r hr ↦ by
    rcases Set.mem_insert_iff.mp hr with rfl | ⟨m, Ω, mΩ, ν, hprob, ℱ, d, v, hclean, hmom, rfl⟩
    · exact hC
    · exact @h m Ω mΩ ν hprob ℱ d v hclean hmom

/-- Explicit strictly positive universal constant $C_{\mathrm{clean}}(\delta, B)$ bounding
`haeuslerCleanSup δ B τ` by `haeuslerCleanConst δ B * τ` for all `0 < δ`, `0 < B`, and `0 < τ`. -/
def haeuslerCleanConst (δ B : ℝ) : ℝ :=
  if δ ≤ 0 then 1
  else (16 * 10 ^ 12 : ℝ) / ((2 : ℝ) ^ (1 / (2 * max δ (1 / 2))) - 1) +
    2240 * max B 0 + 10 ^ 14

/-- Unfolding equation for `ProbabilityTheory.haeuslerCleanConst`. -/
theorem haeuslerCleanConst_def (δ B : ℝ) :
    haeuslerCleanConst δ B =
      if δ ≤ 0 then 1
      else (16 * 10 ^ 12 : ℝ) / ((2 : ℝ) ^ (1 / (2 * max δ (1 / 2))) - 1) +
        2240 * max B 0 + 10 ^ 14 := by rfl

/-- `ProbabilityTheory.haeuslerCleanConst` is strictly positive for all `δ, B : ℝ`. -/
theorem haeuslerCleanConst_pos (δ B : ℝ) : 0 < haeuslerCleanConst δ B := by
  dsimp only [haeuslerCleanConst]
  split_ifs with hle
  · exact zero_lt_one
  · have hexp_pos : 0 < 1 / (2 * max δ (1 / 2)) := by positivity
    have hgt1 : 1 < (2 : ℝ) ^ (1 / (2 * max δ (1 / 2))) :=
      Real.one_lt_rpow one_lt_two hexp_pos
    have hsub_pos : 0 < (2 : ℝ) ^ (1 / (2 * max δ (1 / 2))) - 1 := sub_pos.mpr hgt1
    positivity

/-- Universe-polymorphic domination by `ProbabilityTheory.haeuslerCleanSup`: any clean
`(2 * τ)`-bounded unit-QV martingale difference sequence on an arbitrary probability space
`Ω₁ : Type*` (`0 < δ`) with strict fractional moment budget `< B * τ ^ (3 + 2 * δ)` has
Kolmogorov–Smirnov distance to `gaussianReal 0 1` at most `haeuslerCleanSup δ B τ`. -/
theorem kolmogorovSmirnovDist_le_haeuslerCleanSup {Ω₁ : Type*} {mΩ₁ : MeasurableSpace Ω₁}
    {μ₁ : Measure Ω₁} [IsProbabilityMeasure μ₁] {ℱ₁ : Filtration ℕ mΩ₁}
    {d₁ v₁ : ℕ → Ω₁ → ℝ} {m : ℕ} {δ B τ : ℝ} (hδ : 0 < δ)
    (hclean : IsCleanUnitQVMartingale m (2 * τ) μ₁ ℱ₁ d₁ v₁)
    (hmom : (∑ j ∈ Finset.range m, ∫ ω, |d₁ j ω| ^ (2 + 2 * δ) ∂μ₁) < B * τ ^ (3 + 2 * δ)) :
    kolmogorovSmirnovDist (μ₁.map (fun ω ↦ ∑ j ∈ Finset.range m, d₁ j ω)) (gaussianReal 0 1) ≤
      haeuslerCleanSup δ B τ := by
  rcases (isCleanUnitQVMartingale_iff m (2 * τ) μ₁ ℱ₁ d₁ v₁).mp hclean with
    ⟨hd_sm, hd_bdd, hd_cond, hv_sm, hv_bdd, hv_cond, hv_sum⟩
  let Φ : Ω₁ → ℕ → ℝ × ℝ := fun ω k ↦
    (if k < m then d₁ k ω else 0, if k < m then v₁ k ω else 0)
  have hΦ_meas : Measurable Φ := Measurable.of_eval fun k ↦ by
    by_cases hk : k < m
    · simp only [Φ, ite_eq_left hk]
      exact ((hd_sm k hk).mono (ℱ₁.le (k + 1))).measurable.prodMk
        ((hv_sm k hk).mono (ℱ₁.le k)).measurable
    · simp only [Φ, ite_eq_right hk]; exact measurable_const
  let S : Set (ℕ → ℝ × ℝ) :=
    { x | (∀ j < m, |(x j).1| ≤ 2 * τ ∧ 0 ≤ (x j).2 ∧ (x j).2 ≤ (2 * τ) ^ 2) ∧
      ∑ j ∈ Finset.range m, (x j).2 = 1 }
  have hΦ_mem (ω : Ω₁) : Φ ω ∈ S := ⟨fun j hj ↦ by
    simp only [Φ, ite_eq_left hj]; exact ⟨hd_bdd j hj ω, (hv_bdd j hj ω).1, (hv_bdd j hj ω).2⟩,
    by simp only [Φ]; exact (Finset.sum_congr rfl fun j hj ↦
      ite_eq_left (Finset.mem_range.mp hj)).trans (hv_sum ω)⟩
  let Φ_sub : Ω₁ → ↥S := fun ω ↦ ⟨Φ ω, hΦ_mem ω⟩
  have hΦs_meas : Measurable Φ_sub := hΦ_meas.subtype_mk
  let ν : Measure ↥S := μ₁.map Φ_sub
  have hν_prob : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff hΦs_meas.aemeasurable).mpr inferInstance
  let dS : ℕ → ↥S → ℝ := fun k x ↦ (x.1 k).1
  let vS : ℕ → ↥S → ℝ := fun k x ↦ (x.1 k).2
  have hdS_meas (k : ℕ) : Measurable (dS k) :=
    measurable_fst.comp ((measurable_pi_apply k).comp measurable_subtype_coe)
  have hvS_meas (k : ℕ) : Measurable (vS k) :=
    measurable_snd.comp ((measurable_pi_apply k).comp measurable_subtype_coe)
  let 𝒢 : Filtration ℕ (inferInstance : MeasurableSpace ↥S) :=
    { seq := fun j ↦ (⨆ k < j, MeasurableSpace.comap (dS k) inferInstance) ⊔
        (⨆ k ≤ j, MeasurableSpace.comap (vS k) inferInstance)
      mono' := fun i j hij ↦ sup_le_sup
        (iSup₂_le fun k hk ↦ le_iSup₂_of_le k (hk.trans_le hij) le_rfl)
        (iSup₂_le fun k hk ↦ le_iSup₂_of_le k (hk.trans hij) le_rfl)
      le' := fun j ↦ sup_le (iSup₂_le fun k _ ↦ (hdS_meas k).comap_le)
        (iSup₂_le fun k _ ↦ (hvS_meas k).comap_le) }
  have hcomap_le (j : ℕ) : (𝒢 j).comap Φ_sub ≤ ℱ₁ j := by
    change ((⨆ k < j, MeasurableSpace.comap (dS k) inferInstance) ⊔
      (⨆ k ≤ j, MeasurableSpace.comap (vS k) inferInstance)).comap Φ_sub ≤ ℱ₁ j
    rw [MeasurableSpace.comap_sup]
    refine sup_le ?_ ?_ <;> rw [MeasurableSpace.comap_iSup] <;> refine iSup_le fun k ↦ ?_ <;>
      rw [MeasurableSpace.comap_iSup] <;> refine iSup_le fun hk ↦ ?_ <;>
      rw [MeasurableSpace.comap_comp] <;> by_cases hkm : k < m
    · rw [show dS k ∘ Φ_sub = d₁ k by ext ω; simp [dS, Φ_sub, Φ, hkm]]
      exact ((hd_sm k hkm).mono (ℱ₁.mono (Nat.succ_le_of_lt hk))).measurable.comap_le
    · rw [show dS k ∘ Φ_sub = fun _ ↦ (0 : ℝ) by ext ω; simp [dS, Φ_sub, Φ, hkm]]
      exact (@measurable_const ℝ Ω₁ _ (ℱ₁ j) 0).comap_le
    · rw [show vS k ∘ Φ_sub = v₁ k by ext ω; simp [vS, Φ_sub, Φ, hkm]]
      exact ((hv_sm k hkm).mono (ℱ₁.mono hk)).measurable.comap_le
    · rw [show vS k ∘ Φ_sub = fun _ ↦ (0 : ℝ) by ext ω; simp [vS, Φ_sub, Φ, hkm]]
      exact (@measurable_const ℝ Ω₁ _ (ℱ₁ j) 0).comap_le
  have hdS_sm (j : ℕ) : StronglyMeasurable[𝒢 (j + 1)] (dS j) :=
    (@comap_measurable _ _ _ (dS j)).stronglyMeasurable.mono
      (le_sup_of_le_left (le_iSup₂_of_le j (Nat.lt_succ_self j) le_rfl))
  have hvS_sm (j : ℕ) : StronglyMeasurable[𝒢 j] (vS j) :=
    (@comap_measurable _ _ _ (vS j)).stronglyMeasurable.mono
      (le_sup_of_le_right (le_iSup₂_of_le j le_rfl le_rfl))
  have hpush_ce {f g : ↥S → ℝ} {f₁ g₁ : Ω₁ → ℝ} (j : ℕ) (hf_m : Measurable f)
      (hf_int : Integrable f ν) (hg_sm : StronglyMeasurable[𝒢 j] g) (hg_int : Integrable g ν)
      (hf_comp : f ∘ Φ_sub = f₁) (hg_comp : g ∘ Φ_sub = g₁) (hf1_int : Integrable f₁ μ₁)
      (hce : μ₁[f₁ | ℱ₁ j] =ᵐ[μ₁] g₁) : ν[f | 𝒢 j] =ᵐ[ν] g := by
    refine (ae_eq_condExp_of_forall_setIntegral_eq (𝒢.le j) hf_int (fun _ _ _ ↦ hg_int.integrableOn)
      (fun A hA _ ↦ ?_) hg_sm.aestronglyMeasurable).symm
    have hA_pre : MeasurableSet[ℱ₁ j] (Φ_sub ⁻¹' A) := hcomap_le j _ ⟨A, hA, rfl⟩
    rw [setIntegral_map (𝒢.le j A hA) (hg_sm.mono (𝒢.le j)).aestronglyMeasurable
      hΦs_meas.aemeasurable, setIntegral_map (𝒢.le j A hA) hf_m.aestronglyMeasurable
      hΦs_meas.aemeasurable, show (fun ω ↦ g (Φ_sub ω)) = g₁ from congrArg id hg_comp,
      show (fun ω ↦ f (Φ_sub ω)) = f₁ from congrArg id hf_comp,
      ← setIntegral_condExp (ℱ₁.le j) hf1_int hA_pre]
    exact setIntegral_congr_ae (ℱ₁.le j _ hA_pre) (hce.symm.mono fun _ h _ ↦ h)
  have hcleanS : IsCleanUnitQVMartingale m (2 * τ) ν 𝒢 dS vS :=
    (isCleanUnitQVMartingale_iff m (2 * τ) ν 𝒢 dS vS).mpr
      ⟨fun j _ ↦ hdS_sm j, fun j hj x ↦ (x.2.1 j hj).1, fun j hj ↦
        hpush_ce j (hdS_meas j)
          (Integrable.of_bound (hdS_meas j).aestronglyMeasurable (2 * τ)
            (.of_forall fun x ↦ (Real.norm_eq_abs _).trans_le (x.2.1 j hj).1))
          stronglyMeasurable_const (integrable_const 0)
          (by ext ω; simp [dS, Φ_sub, Φ, hj]) rfl
          (Integrable.of_bound ((hd_sm j hj).mono (ℱ₁.le (j + 1))).aestronglyMeasurable (2 * τ)
            (.of_forall fun ω ↦ (Real.norm_eq_abs _).trans_le (hd_bdd j hj ω)))
          (hd_cond j hj),
       fun j _ ↦ hvS_sm j, fun j hj x ↦ (x.2.1 j hj).2, fun j hj ↦
        hpush_ce j ((hdS_meas j).pow_const 2)
          (Integrable.of_bound ((hdS_meas j).pow_const 2).aestronglyMeasurable ((2 * τ) ^ 2)
            (.of_forall fun x ↦ by
              rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
              exact pow_le_pow_left₀ (abs_nonneg _) (x.2.1 j hj).1 2))
          (hvS_sm j)
          (Integrable.of_bound (hvS_meas j).aestronglyMeasurable ((2 * τ) ^ 2)
            (.of_forall fun x ↦ by
              rw [Real.norm_of_nonneg (x.2.1 j hj).2.1]; exact (x.2.1 j hj).2.2))
          (by ext ω; simp [dS, Φ_sub, Φ, hj]) (by ext ω; simp [vS, Φ_sub, Φ, hj])
          (Integrable.of_bound (((hd_sm j hj).mono (ℱ₁.le (j + 1))).pow 2).aestronglyMeasurable
            ((2 * τ) ^ 2) (.of_forall fun ω ↦ by
              dsimp only [Pi.pow_apply]
              rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
              exact pow_le_pow_left₀ (abs_nonneg _) (hd_bdd j hj ω) 2))
          (hv_cond j hj),
       fun x ↦ x.2.2⟩
  have hmomS : (∑ j ∈ Finset.range m, ∫ x, |dS j x| ^ (2 + 2 * δ) ∂ν) < B * τ ^ (3 + 2 * δ) := by
    have heq (j : ℕ) (hj : j < m) :
        ∫ x, |dS j x| ^ (2 + 2 * δ) ∂ν = ∫ ω, |d₁ j ω| ^ (2 + 2 * δ) ∂μ₁ := by
      have hm_rpow : Measurable (fun x : ↥S ↦ |dS j x| ^ (2 + 2 * δ)) :=
        ((Real.continuous_rpow_const (by positivity)).comp continuous_abs).measurable.comp
          (hdS_meas j)
      rw [integral_map hΦs_meas.aemeasurable hm_rpow.aestronglyMeasurable]
      exact integral_congr_ae (.of_forall fun ω ↦ by simp [dS, Φ_sub, Φ, hj])
    rwa [Finset.sum_congr rfl fun j hj ↦ heq j (Finset.mem_range.mp hj)]
  have hmap_eq : ν.map (fun x : ↥S ↦ ∑ j ∈ Finset.range m, dS j x) =
      μ₁.map (fun ω ↦ ∑ j ∈ Finset.range m, d₁ j ω) := by
    rw [Measure.map_map (Finset.measurable_sum _ fun j _ ↦ hdS_meas j) hΦs_meas]
    congr 1; ext ω; exact Finset.sum_congr rfl fun j hj ↦ by
      simp [dS, Φ_sub, Φ, Finset.mem_range.mp hj]
  rw [← hmap_eq]
  exact le_csSup (bddAbove_insert_haeuslerCleanSet δ B τ)
    (Set.mem_insert_of_mem _ ⟨m, ↥S, inferInstance, ν, hν_prob, 𝒢, dS, vS, hcleanS, hmomS, rfl⟩)

private abbrev fhsRadLaw : Measure (ℕ → ℝ) :=
  Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.rademacherMeasure

private def fhsRadSign (x : ℝ) : ℝ := if 0 ≤ x then 1 else -1

private lemma measurable_fhsRadSign : Measurable fhsRadSign :=
  measurable_const.piecewise measurableSet_Ici measurable_const

private def fhsRadCoord (r : ℕ) (z : ℕ → ℝ) : ℝ := fhsRadSign (z r)

private lemma abs_fhsRadCoord (r : ℕ) (z : ℕ → ℝ) : |fhsRadCoord r z| = 1 := by
  dsimp [fhsRadCoord, fhsRadSign]; split_ifs <;> norm_num

private lemma sq_fhsRadCoord (r : ℕ) (z : ℕ → ℝ) : fhsRadCoord r z ^ 2 = 1 := by
  rw [← sq_abs, abs_fhsRadCoord, one_pow]

private lemma stronglyMeasurable_fhsRadCoord (r : ℕ) : StronglyMeasurable (fhsRadCoord r) :=
  (measurable_fhsRadSign.comp (measurable_pi_apply r)).stronglyMeasurable

private def fhsRadFiltration : Filtration ℕ (inferInstance : MeasurableSpace (ℕ → ℝ)) where
  seq j := match j with
    | 0 => ⊥
    | j + 1 => Filtration.natural fhsRadCoord stronglyMeasurable_fhsRadCoord j
  mono' i j hij := by
    cases i with
    | zero => exact bot_le
    | succ i => cases j with
      | zero => omega
      | succ j =>
        exact (Filtration.natural fhsRadCoord stronglyMeasurable_fhsRadCoord).mono (by omega)
  le' j := by cases j with
    | zero => exact bot_le
    | succ j => exact (Filtration.natural fhsRadCoord stronglyMeasurable_fhsRadCoord).le j

private lemma stronglyMeasurable_fhsRadCoord_succ (r : ℕ) :
    StronglyMeasurable[fhsRadFiltration (r + 1)] (fhsRadCoord r) :=
  (@comap_measurable _ _ _ (fhsRadCoord r)).stronglyMeasurable.mono
    (le_iSup₂ (f := fun i (_ : i ≤ r) ↦ MeasurableSpace.comap (fhsRadCoord i) inferInstance) r
      le_rfl)

private lemma condExp_fhsRadCoord_ae_eq_zero (r : ℕ) :
    fhsRadLaw[fhsRadCoord r | fhsRadFiltration r] =ᵐ[fhsRadLaw] 0 := by
  have hind : iIndepFun fhsRadCoord fhsRadLaw :=
    iIndepFun_infinitePi (P := fun _ : ℕ ↦ TauCeti.Probability.rademacherMeasure)
      (X := fun _ ↦ fhsRadSign) fun _ ↦ measurable_fhsRadSign
  have hmean (k : ℕ) : ∫ z, fhsRadCoord k z ∂fhsRadLaw = 0 := by
    have hmp := measurePreserving_eval_infinitePi
      (fun _ : ℕ ↦ TauCeti.Probability.rademacherMeasure) k
    have hm := integral_map (μ := fhsRadLaw) (φ := fun z : ℕ → ℝ ↦ z k)
      (measurable_pi_apply k).aemeasurable measurable_fhsRadSign.aestronglyMeasurable
    have hrad_eq : Measure.map (fun z : ℕ → ℝ ↦ z k) fhsRadLaw =
        TauCeti.Probability.rademacherMeasure := hmp.map_eq
    rw [hrad_eq] at hm
    exact hm.symm.trans (by
      rw [TauCeti.Probability.integral_rademacherMeasure]; norm_num [fhsRadSign])
  cases r with
  | zero =>
    change fhsRadLaw[fhsRadCoord 0 | ⊥] =ᵐ[fhsRadLaw] 0
    rw [condExp_bot, hmean 0]
    exact EventuallyEq.rfl
  | succ r =>
    change fhsRadLaw[fhsRadCoord (r + 1) |
      Filtration.natural fhsRadCoord stronglyMeasurable_fhsRadCoord r] =ᵐ[fhsRadLaw] 0
    exact (hind.condExp_natural_ae_eq_of_lt stronglyMeasurable_fhsRadCoord
      (Nat.lt_succ_self r)).trans (by simp only [hmean (r + 1)]; exact EventuallyEq.rfl)

private lemma condExp_fst_prod_local {Ω α : Type*} {m mΩ : MeasurableSpace Ω}
    [mα : MeasurableSpace α] {μ : Measure Ω} {ν : Measure α} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hm : m ≤ mΩ) {f : Ω → ℝ} (hf : Integrable f μ) :
    (μ.prod ν)[fun p ↦ f p.1 | m.prod (⊥ : MeasurableSpace α)] =ᵐ[μ.prod ν]
      fun p ↦ (μ[f | m]) p.1 := by
  have hm_eq : m.prod (⊥ : MeasurableSpace α) = m.comap Prod.fst := by
    change m.comap Prod.fst ⊔ (⊥ : MeasurableSpace α).comap Prod.snd = m.comap Prod.fst; simp
  rw [hm_eq]
  have hm' : m.comap Prod.fst ≤ mΩ.prod mα := (measurable_fst.mono le_rfl hm).comap_le
  have hf_prod := (measurePreserving_fst (μ := μ) (ν := ν)).integrable_comp_of_integrable hf
  have hg_prod := (measurePreserving_fst (μ := μ) (ν := ν)).integrable_comp_of_integrable
    (integrable_condExp (μ := μ) (m := m) (f := f))
  refine (ae_eq_condExp_of_forall_setIntegral_eq hm' hf_prod (fun _ _ _ ↦ hg_prod.integrableOn)
    (fun s hs _ ↦ ?_) (stronglyMeasurable_condExp.comp_measurable
      (@comap_measurable _ _ m Prod.fst)).aestronglyMeasurable).symm
  rcases hs with ⟨A, hA, rfl⟩
  rw [show (Prod.fst ⁻¹' A : Set (Ω × α)) = A ×ˢ (Set.univ : Set α) by ext p; simp]
  change ∫ p in A ×ˢ (Set.univ : Set α), (μ[f | m]) p.1 ∂(μ.prod ν) =
    ∫ p in A ×ˢ (Set.univ : Set α), f p.1 ∂(μ.prod ν)
  rw [show (fun p : Ω × α ↦ (μ[f | m]) p.1) = fun p ↦ (μ[f | m]) p.1 * (1 : ℝ) by simp,
    show (fun p : Ω × α ↦ f p.1) = fun p ↦ f p.1 * (1 : ℝ) by simp,
    setIntegral_prod_mul (μ[f | m]) (fun _ ↦ (1 : ℝ)) A Set.univ,
    setIntegral_prod_mul f (fun _ ↦ (1 : ℝ)) A Set.univ, setIntegral_condExp hm hf hA]

private lemma condExp_snd_prod_zero_local {Ω α : Type*} {m₁ mΩ : MeasurableSpace Ω}
    {m₂ mα : MeasurableSpace α} {μ : Measure Ω} {ν : Measure α} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hm₁ : m₁ ≤ mΩ) (hm₂ : m₂ ≤ mα) {g : α → ℝ} (hg : Integrable g ν)
    (hg0 : ν[g | m₂] =ᵐ[ν] 0) :
    (μ.prod ν)[fun p ↦ g p.2 | m₁.prod m₂] =ᵐ[μ.prod ν] 0 := by
  have hm' : m₁.prod m₂ ≤ mΩ.prod mα := MeasurableSpace.prod_mono hm₁ hm₂
  have hg_prod := (measurePreserving_snd (μ := μ) (ν := ν)).integrable_comp_of_integrable hg
  refine (ae_eq_condExp_of_forall_setIntegral_eq hm' hg_prod
    (fun _ _ _ ↦ integrable_const 0) (fun s hs _ ↦ ?_)
    stronglyMeasurable_const.aestronglyMeasurable).symm
  have hs_amb : MeasurableSet s := hm' s hs
  simp only [integral_zero]
  rw [← integral_indicator hs_amb, integral_prod _ (hg_prod.indicator hs_amb)]
  symm; refine integral_eq_zero_of_ae (.of_forall fun ω ↦ ?_)
  have hs_sec : MeasurableSet[m₂] (Prod.mk ω ⁻¹' s) := by
    let _ : MeasurableSpace Ω := m₁; let _ : MeasurableSpace α := m₂
    exact (measurable_const.prodMk measurable_id) hs
  dsimp only [Pi.zero_apply]
  rw [show (fun z : α ↦ s.indicator (g ∘ Prod.snd) (ω, z)) =
      (Prod.mk ω ⁻¹' s).indicator g by ext z; by_cases h : (ω, z) ∈ s <;> simp [h],
    integral_indicator (hm₂ _ hs_sec), ← setIntegral_condExp hm₂ hg hs_sec,
    setIntegral_congr_ae (hm₂ _ hs_sec) (hg0.mono fun _ hz _ ↦ hz)]
  simp

private lemma integral_fhsRadCoord_sum_moments (a : ℕ → ℝ) (N : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∫ z, (∑ r ∈ Finset.range N, a r * fhsRadCoord r z) ^ 2 ∂fhsRadLaw =
      ∑ r ∈ Finset.range N, a r ^ 2 ∧
    ∫ z, |∑ r ∈ Finset.range N, a r * fhsRadCoord r z| ^ (2 + 2 * δ) ∂fhsRadLaw ≤
      discreteBdgConst (2 + 2 * δ) * (∑ r ∈ Finset.range N, a r ^ 2) ^ (1 + δ) := by
  let M : ℕ → (ℕ → ℝ) → ℝ := fun k z ↦
    ∑ r ∈ Finset.range k, if r < N then a r * fhsRadCoord r z else 0
  have hM_sm (k : ℕ) : StronglyMeasurable[fhsRadFiltration k] (M k) :=
    Finset.stronglyMeasurable_fun_sum _ fun r hr ↦ by
      by_cases hrN : r < N
      · simpa [hrN] using ((stronglyMeasurable_fhsRadCoord_succ r).const_mul (a r)).mono
          (fhsRadFiltration.mono (Nat.succ_le_of_lt (Finset.mem_range.mp hr)))
      · simpa [hrN] using
          (stronglyMeasurable_const : StronglyMeasurable[fhsRadFiltration k] fun _ ↦ (0 : ℝ))
  let B_sum : ℝ := ∑ r ∈ Finset.range N, |a r|
  have hM_bdd (k : ℕ) (z : ℕ → ℝ) : |M k z| ≤ B_sum := by
    dsimp only [M]
    calc |∑ r ∈ Finset.range k, if r < N then a r * fhsRadCoord r z else 0|
        ≤ ∑ r ∈ Finset.range k, |if r < N then a r * fhsRadCoord r z else 0| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ r ∈ Finset.range N, |a r| := by
          have hsub : ∀ r ∈ Finset.range k,
              |if r < N then a r * fhsRadCoord r z else 0| =
                if r ∈ Finset.range N then |a r| else 0 := fun r _ ↦ by
            by_cases hrN : r < N
            · simp [hrN, abs_mul, abs_fhsRadCoord]
            · simp [hrN]
          rw [Finset.sum_congr rfl hsub, ← Finset.sum_filter]
          exact Finset.sum_le_sum_of_subset_of_nonneg
            (fun r hr ↦ (Finset.mem_filter.mp hr).2) fun _ _ _ ↦ abs_nonneg _
  have hM_int (k : ℕ) : Integrable (M k) fhsRadLaw :=
    Integrable.of_bound ((hM_sm k).mono (fhsRadFiltration.le k)).aestronglyMeasurable B_sum
      (.of_forall fun z ↦ (Real.norm_eq_abs _).trans_le (hM_bdd k z))
  have hM_mart : Martingale M fhsRadFiltration fhsRadLaw :=
    martingale_of_condExp_sub_eq_zero_nat hM_sm hM_int fun k ↦ by
      rw [show M (k + 1) - M k = fun z ↦ if k < N then a k * fhsRadCoord k z else 0 by
        ext z; simp [M, Finset.sum_range_succ]]
      by_cases hk : k < N
      · rw [show (fun z ↦ if k < N then a k * fhsRadCoord k z else 0) =
            a k • fhsRadCoord k by ext z; simp [hk]]
        exact (condExp_smul (μ := fhsRadLaw) (a k) (fhsRadCoord k)
          (fhsRadFiltration k)).trans
          ((condExp_fhsRadCoord_ae_eq_zero k).mono fun z hz ↦ by
            have hz' : fhsRadLaw[fhsRadCoord k | fhsRadFiltration k] z = 0 := hz
            simp [hz'])
      · rw [show (fun z ↦ if k < N then a k * fhsRadCoord k z else 0) = 0 by ext z; simp [hk]]
        exact condExp_zero.eventuallyEq
  have hMN_eq (z : ℕ → ℝ) : M N z = ∑ r ∈ Finset.range N, a r * fhsRadCoord r z :=
    Finset.sum_congr rfl fun r hr ↦ by simp [Finset.mem_range.mp hr]
  have hqv_eq (z : ℕ → ℝ) : quadraticVariation M N z = ∑ r ∈ Finset.range N, a r ^ 2 := by
    simp only [quadraticVariation_def]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hrN := Finset.mem_range.mp hr
    rw [show M (r + 1) z - M r z = a r * fhsRadCoord r z by
      simp [M, Finset.sum_range_succ, hrN],
      Real.norm_eq_abs, sq_abs, mul_pow, sq_fhsRadCoord, mul_one]
  constructor
  · clear M hM_sm B_sum hM_bdd hM_int hM_mart hMN_eq hqv_eq
    induction N with
    | zero => simp
    | succ N ih =>
      let T : (ℕ → ℝ) → ℝ := fun z ↦ ∑ r ∈ Finset.range N, a r * fhsRadCoord r z
      have hT_sm : StronglyMeasurable[fhsRadFiltration N] T :=
        Finset.stronglyMeasurable_fun_sum _ fun r hr ↦
          ((stronglyMeasurable_fhsRadCoord_succ r).const_mul (a r)).mono
            (fhsRadFiltration.mono (Nat.succ_le_of_lt (Finset.mem_range.mp hr)))
      let B₀ : ℝ := ∑ r ∈ Finset.range N, |a r|
      have hT_bdd (z : ℕ → ℝ) : ‖T z‖ ≤ B₀ := by
        rw [Real.norm_eq_abs]
        exact (Finset.abs_sum_le_sum_abs _ _).trans_eq
          (Finset.sum_congr rfl fun _ _ ↦ by rw [abs_mul, abs_fhsRadCoord, mul_one])
      have hY_int : Integrable (fhsRadCoord N) fhsRadLaw :=
        Integrable.of_bound (stronglyMeasurable_fhsRadCoord N).aestronglyMeasurable 1
          (.of_forall fun z ↦ by rw [Real.norm_eq_abs, abs_fhsRadCoord])
      have hTY_int : Integrable (fun z ↦ T z * fhsRadCoord N z) fhsRadLaw :=
        Integrable.bdd_mul hY_int (hT_sm.mono (fhsRadFiltration.le N)).aestronglyMeasurable
          (.of_forall hT_bdd)
      have horth : ∫ z, T z * fhsRadCoord N z ∂fhsRadLaw = 0 := by
        have hce : fhsRadLaw[fun z ↦ T z * fhsRadCoord N z | fhsRadFiltration N] =ᵐ[fhsRadLaw]
            0 := (condExp_stronglyMeasurable_bilin_of_bound (.mul ℝ ℝ) (fhsRadFiltration.le N)
          hT_sm hY_int B₀ (.of_forall hT_bdd)).trans
          ((condExp_fhsRadCoord_ae_eq_zero N).mono fun z hz ↦ by
            have hz' : fhsRadLaw[fhsRadCoord N | fhsRadFiltration N] z = 0 := hz
            simp [hz'])
        rw [← integral_condExp (fhsRadFiltration.le N), integral_congr_ae hce]; simp
      have hT2_int : Integrable (fun z ↦ T z ^ 2) fhsRadLaw :=
        Integrable.of_bound ((hT_sm.mono (fhsRadFiltration.le N)).pow 2).aestronglyMeasurable
          (B₀ ^ 2) (.of_forall fun z ↦ by
            rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (by simpa [Real.norm_eq_abs] using hT_bdd z) 2)
      have hexp2 : (fun z ↦ (∑ r ∈ Finset.range (N + 1), a r * fhsRadCoord r z) ^ 2) =
          fun z ↦ T z ^ 2 + 2 * a N * (T z * fhsRadCoord N z) + a N ^ 2 := by
        ext z; rw [Finset.sum_range_succ]
        linear_combination (a N) ^ 2 * sq_fhsRadCoord N z
      have h12 := integral_add (hT2_int.add (hTY_int.const_mul (2 * a N)))
        (integrable_const (a N ^ 2))
      have h1 := integral_add hT2_int (hTY_int.const_mul (2 * a N))
      simp only [Pi.add_apply] at h12 h1
      rw [hexp2, h12, h1, integral_const_mul, horth, mul_zero, add_zero, integral_const,
        probReal_univ, smul_eq_mul, one_mul, ih, Finset.sum_range_succ]
  · have hqv_int :
        Integrable (fun z ↦ quadraticVariation M N z ^ ((2 + 2 * δ) / 2)) fhsRadLaw := by
      simp_rw [hqv_eq]; exact integrable_const _
    have hbdg := hM_mart.integral_abs_rpow_le_quadraticVariation
      (.of_forall fun _ ↦ by simp [M]) (by linarith : 1 ≤ 2 + 2 * δ) N hqv_int
    simp_rw [hMN_eq, hqv_eq, show (2 + 2 * δ) / 2 = 1 + δ by ring] at hbdg
    rwa [integral_const, probReal_univ, smul_eq_mul, one_mul] at hbdg

/-- **Adaptive-step Rademacher padding preserving strict fractional-moment slack**: given a
`(2 * τ)`-bounded martingale difference sequence `(d, v)` on `Finset.range m` with sub-unit
predictable quadratic variation `∑ j < m, v j ω ≤ 1` and strict `(2 + 2 * δ)`-moment budget
`< B * τ ^ (3 + 2 * δ)` (`0 < δ`, `0 < τ`), there exist a probability measure `ρ` on `ℕ → ℝ` and a
bounded Rademacher tail `W` on `Ω₀ × (ℕ → ℝ)` (under `μ.prod ρ`) whose sum with `∑ j < m, d j` has
Kolmogorov–Smirnov distance at most `haeuslerCleanSup δ B τ` to `gaussianReal 0 1`, exact
conditional variance `1 - ∑ j < m, v j ω`, and conditional `(2 + 2 * δ)`-th moment bounded by
`discreteBdgConst (2 + 2 * δ) * (1 - ∑ j < m, v j ω) ^ (1 + δ)`. -/
theorem rademacher_pad_fractional_spec {Ω₀ : Type*} {mΩ₀ : MeasurableSpace Ω₀}
    {μ : Measure Ω₀} [IsProbabilityMeasure μ] {ℱ₀ : Filtration ℕ mΩ₀}
    {d v : ℕ → Ω₀ → ℝ} {m : ℕ} {δ B τ : ℝ} (hδ : 0 < δ) (hτ : 0 < τ)
    (hd_sm : ∀ j < m, StronglyMeasurable[ℱ₀ (j + 1)] (d j))
    (hd_bdd : ∀ j < m, ∀ ω, |d j ω| ≤ 2 * τ) (hd_cond : ∀ j < m, μ[d j | ℱ₀ j] =ᵐ[μ] 0)
    (hv_sm : ∀ j < m, StronglyMeasurable[ℱ₀ j] (v j))
    (hv_bdd : ∀ j < m, ∀ ω, 0 ≤ v j ω ∧ v j ω ≤ (2 * τ) ^ 2)
    (hv_cond : ∀ j < m, μ[fun ω ↦ d j ω ^ 2 | ℱ₀ j] =ᵐ[μ] v j)
    (hv_sum_le : ∀ ω, ∑ j ∈ Finset.range m, v j ω ≤ 1)
    (hmom : (∑ j ∈ Finset.range m, ∫ ω, |d j ω| ^ (2 + 2 * δ) ∂μ) < B * τ ^ (3 + 2 * δ)) :
    ∃ (ρ : Measure (ℕ → ℝ)) (_ : IsProbabilityMeasure ρ)
      (W : Ω₀ × (ℕ → ℝ) → ℝ) (C_W : ℝ),
      0 ≤ C_W ∧ StronglyMeasurable W ∧ (∀ p, |W p| ≤ C_W) ∧
      kolmogorovSmirnovDist
        ((μ.prod ρ).map (fun p ↦ (∑ j ∈ Finset.range m, d j p.1) + W p))
        (gaussianReal 0 1) ≤ haeuslerCleanSup δ B τ ∧
      (∀ ω, ∫ z, W (ω, z) ^ 2 ∂ρ = 1 - ∑ j ∈ Finset.range m, v j ω) ∧
      (∀ ω, ∫ z, |W (ω, z)| ^ (2 + 2 * δ) ∂ρ ≤
        discreteBdgConst (2 + 2 * δ) * (1 - ∑ j ∈ Finset.range m, v j ω) ^ (1 + δ)) := by
  set η_sl : ℝ := B * τ ^ (3 + 2 * δ) - ∑ j ∈ Finset.range m, ∫ ω, |d j ω| ^ (2 + 2 * δ) ∂μ
  have hη_pos : 0 < η_sl := sub_pos.mpr hmom
  set ε_p : ℝ := min (2 * τ) ((η_sl / 2) ^ (1 / (2 * δ)))
  have hεp_pos : 0 < ε_p := lt_min (by positivity) (Real.rpow_pos_of_pos (by positivity) _)
  have hεp_le_2τ : ε_p ≤ 2 * τ := min_le_left _ _
  have hεp_2δ : ε_p ^ (2 * δ) ≤ η_sl / 2 := by
    have hle : ε_p ≤ (η_sl / 2) ^ (1 / (2 * δ)) := min_le_right _ _
    have hr := Real.rpow_le_rpow hεp_pos.le hle (by positivity : 0 ≤ 2 * δ)
    rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel (by positivity : 2 * δ ≠ 0),
      Real.rpow_one] at hr
  let N : ℕ := Nat.floor (ε_p ^ 2)⁻¹ + 1
  have hN_gt : 1 < (N : ℝ) * ε_p ^ 2 := by
    have hlt : (ε_p ^ 2)⁻¹ < (N : ℝ) := by dsimp [N]; push_cast; exact Nat.lt_floor_add_one _
    rwa [inv_lt_iff_one_lt_mul₀ (sq_pos_of_pos hεp_pos)] at hlt
  let R₀ : Ω₀ → ℝ := fun ω ↦ 1 - ∑ j ∈ Finset.range m, v j ω
  have hR₀_sm : StronglyMeasurable[ℱ₀ m] R₀ := by
    let _ : MeasurableSpace Ω₀ := ℱ₀ m
    exact stronglyMeasurable_const.sub (Finset.stronglyMeasurable_fun_sum _ fun j hj ↦
      (hv_sm j (Finset.mem_range.mp hj)).mono (ℱ₀.mono (Finset.mem_range.mp hj).le))
  have hR₀_nn (ω : Ω₀) : 0 ≤ R₀ ω := sub_nonneg.mpr (hv_sum_le ω)
  have hR₀_le_one (ω : Ω₀) : R₀ ω ≤ 1 :=
    sub_le_self 1 (Finset.sum_nonneg fun j hj ↦ (hv_bdd j (Finset.mem_range.mp hj) ω).1)
  let u : ℕ → Ω₀ → ℝ := fun r ω ↦
    min (R₀ ω) (((r + 1 : ℕ) : ℝ) * ε_p ^ 2) - min (R₀ ω) ((r : ℝ) * ε_p ^ 2)
  have hu_sm (r : ℕ) : StronglyMeasurable[ℱ₀ m] (u r) := by
    let _ : MeasurableSpace Ω₀ := ℱ₀ m
    exact (hR₀_sm.inf stronglyMeasurable_const).sub (hR₀_sm.inf stronglyMeasurable_const)
  have hu_bdd (r : ℕ) (ω : Ω₀) : 0 ≤ u r ω ∧ u r ω ≤ ε_p ^ 2 := by
    dsimp only [u]; push_cast
    refine ⟨sub_nonneg.mpr (min_le_min_left _ (by linarith [sq_nonneg ε_p])), ?_⟩
    rcases le_total (R₀ ω) ((r : ℝ) * ε_p ^ 2) with h1 | h1
    · rw [min_eq_left h1, min_eq_left (h1.trans (by linarith [sq_nonneg ε_p])), sub_self]
      positivity
    · rw [min_eq_right h1]; linarith [min_le_right (R₀ ω) (((r : ℝ) + 1) * ε_p ^ 2)]
  have hu_sum (ω : Ω₀) : ∑ r ∈ Finset.range N, u r ω = R₀ ω := by
    dsimp only [u]
    rw [Finset.sum_range_sub (fun r ↦ min (R₀ ω) ((r : ℝ) * ε_p ^ 2)) N, Nat.cast_zero, zero_mul,
      min_eq_right (hR₀_nn ω), min_eq_left ((hR₀_le_one ω).trans hN_gt.le), sub_zero]
  let ℱ' : Filtration ℕ (inferInstance : MeasurableSpace (Ω₀ × (ℕ → ℝ))) :=
    { seq := fun k ↦ if k ≤ m then (ℱ₀ k).prod ⊥ else (ℱ₀ m).prod (fhsRadFiltration (k - m))
      mono' := fun i j hij ↦ by
        dsimp only; split_ifs with hi hj hj
        · exact MeasurableSpace.prod_mono (ℱ₀.mono hij) le_rfl
        · exact MeasurableSpace.prod_mono (ℱ₀.mono hi) bot_le
        · omega
        · exact MeasurableSpace.prod_mono le_rfl (fhsRadFiltration.mono (by omega))
      le' := fun k ↦ by
        split_ifs with hk
        · exact MeasurableSpace.prod_mono (ℱ₀.le k) bot_le
        · exact MeasurableSpace.prod_mono (ℱ₀.le m) (fhsRadFiltration.le _) }
  have hℱ'_le (k : ℕ) (hk : k ≤ m) : ℱ' k = (ℱ₀ k).prod ⊥ := ite_eq_left hk
  have hℱ'_ge (k : ℕ) (hk : m ≤ k) : ℱ' k = (ℱ₀ m).prod (fhsRadFiltration (k - m)) := by
    rcases hk.eq_or_lt with rfl | hlt
    · change (if m ≤ m then _ else _) = _; simp [fhsRadFiltration]
    · exact ite_eq_right (not_le.mpr hlt)
  let d' : ℕ → Ω₀ × (ℕ → ℝ) → ℝ := fun k p ↦
    if k < m then d k p.1
    else if k < m + N then Real.sqrt (u (k - m) p.1) * fhsRadCoord (k - m) p.2
    else 0
  let v' : ℕ → Ω₀ × (ℕ → ℝ) → ℝ := fun k p ↦
    if k < m then v k p.1 else if k < m + N then u (k - m) p.1 else 0
  let W : Ω₀ × (ℕ → ℝ) → ℝ :=
    fun p ↦ ∑ r ∈ Finset.range N, Real.sqrt (u r p.1) * fhsRadCoord r p.2
  have hW_sm : StronglyMeasurable W := Finset.stronglyMeasurable_fun_sum _ fun r _ ↦
    ((Real.continuous_sqrt.comp_stronglyMeasurable ((hu_sm r).mono (ℱ₀.le m))).comp_measurable
      measurable_fst).mul ((stronglyMeasurable_fhsRadCoord r).comp_measurable measurable_snd)
  have hW_bdd (p : Ω₀ × (ℕ → ℝ)) : |W p| ≤ (N : ℝ) * ε_p :=
    (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (g := fun _ ↦ ε_p) fun r _ ↦ by
      rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), abs_fhsRadCoord, mul_one]
      exact Real.sqrt_le_iff.mpr ⟨hεp_pos.le, (hu_bdd r p.1).2⟩).trans_eq (by simp))
  have hv'_sm (k : ℕ) (hk : k < m + N) : StronglyMeasurable[ℱ' k] (v' k) := by
    by_cases hkm : k < m
    · rw [hℱ'_le k hkm.le, show v' k = fun p ↦ v k p.1 by ext p; simp [v', hkm]]
      exact (hv_sm k hkm).comp_measurable (@measurable_fst Ω₀ (ℕ → ℝ) (ℱ₀ k) ⊥)
    · rw [hℱ'_ge k (le_of_not_gt hkm),
        show v' k = fun p ↦ u (k - m) p.1 by ext p; simp [v', hkm, hk]]
      exact (hu_sm (k - m)).comp_measurable
        (@measurable_fst Ω₀ (ℕ → ℝ) (ℱ₀ m) (fhsRadFiltration (k - m)))
  have hclean' : IsCleanUnitQVMartingale (m + N) (2 * τ) (μ.prod fhsRadLaw) ℱ' d' v' := by
    refine (isCleanUnitQVMartingale_iff (m + N) (2 * τ) (μ.prod fhsRadLaw) ℱ' d' v').mpr
      ⟨?_, ?_, ?_, hv'_sm, ?_, ?_, ?_⟩
    · intro k hk; by_cases hkm : k < m
      · rw [hℱ'_le (k + 1) (Nat.succ_le_of_lt hkm),
          show d' k = fun p ↦ d k p.1 by ext p; simp [d', hkm]]
        exact (hd_sm k hkm).comp_measurable (@measurable_fst Ω₀ (ℕ → ℝ) (ℱ₀ (k + 1)) ⊥)
      · rw [hℱ'_ge (k + 1) (by omega), show k + 1 - m = (k - m) + 1 by omega,
          show d' k = fun p ↦ Real.sqrt (u (k - m) p.1) * fhsRadCoord (k - m) p.2 by
            ext p; simp [d', hkm, hk]]
        exact ((Real.continuous_sqrt.comp_stronglyMeasurable (hu_sm (k - m))).comp_measurable
          (@measurable_fst Ω₀ (ℕ → ℝ) (ℱ₀ m) (fhsRadFiltration ((k - m) + 1)))).mul
          ((stronglyMeasurable_fhsRadCoord_succ (k - m)).comp_measurable
            (@measurable_snd Ω₀ (ℕ → ℝ) (ℱ₀ m) (fhsRadFiltration ((k - m) + 1))))
    · intro k hk p; by_cases hkm : k < m
      · simp only [d', ite_eq_left hkm]; exact hd_bdd k hkm p.1
      · simp only [d', ite_eq_right hkm, ite_eq_left hk, abs_mul,
          abs_of_nonneg (Real.sqrt_nonneg _), abs_fhsRadCoord, mul_one]
        exact (Real.sqrt_le_iff.mpr ⟨hεp_pos.le, (hu_bdd (k - m) p.1).2⟩).trans hεp_le_2τ
    · intro k hk; by_cases hkm : k < m
      · rw [hℱ'_le k hkm.le, show d' k = fun p ↦ d k p.1 by ext p; simp [d', hkm]]
        exact (condExp_fst_prod_local (ℱ₀.le k)
          (Integrable.of_bound ((hd_sm k hkm).mono (ℱ₀.le (k + 1))).aestronglyMeasurable (2 * τ)
            (.of_forall fun ω ↦ (Real.norm_eq_abs _).trans_le (hd_bdd k hkm ω)))).trans
          ((measurePreserving_fst (μ := μ) (ν := fhsRadLaw)).quasiMeasurePreserving.ae_eq_comp
            (hd_cond k hkm))
      · rw [hℱ'_ge k (le_of_not_gt hkm), show d' k = fun p ↦
          Real.sqrt (u (k - m) p.1) * (fhsRadCoord (k - m) ∘ Prod.snd) p by
            ext p; simp [d', hkm, hk]]
        have hF_sm : StronglyMeasurable[(ℱ₀ m).prod (fhsRadFiltration (k - m))]
            (fun p : Ω₀ × (ℕ → ℝ) ↦ Real.sqrt (u (k - m) p.1)) :=
          (Real.continuous_sqrt.comp_stronglyMeasurable (hu_sm (k - m))).comp_measurable
            (@measurable_fst Ω₀ (ℕ → ℝ) (ℱ₀ m) (fhsRadFiltration (k - m)))
        have hY_int : Integrable (fhsRadCoord (k - m)) fhsRadLaw :=
          Integrable.of_bound (stronglyMeasurable_fhsRadCoord (k - m)).aestronglyMeasurable 1
            (.of_forall fun z ↦ by rw [Real.norm_eq_abs, abs_fhsRadCoord])
        have hY_prod := (measurePreserving_snd (μ := μ)
          (ν := fhsRadLaw)).integrable_comp_of_integrable hY_int
        have h0 := condExp_snd_prod_zero_local (μ := μ) (ℱ₀.le m)
          (fhsRadFiltration.le (k - m)) hY_int (condExp_fhsRadCoord_ae_eq_zero (k - m))
        exact (condExp_stronglyMeasurable_bilin_of_bound (.mul ℝ ℝ)
          (MeasurableSpace.prod_mono (ℱ₀.le m) (fhsRadFiltration.le (k - m))) hF_sm hY_prod ε_p
          (.of_forall fun p ↦ by
            rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
            exact Real.sqrt_le_iff.mpr ⟨hεp_pos.le, (hu_bdd (k - m) p.1).2⟩)).trans
          (h0.mono fun p hp ↦ by
            have hp' : (μ.prod fhsRadLaw)[fhsRadCoord (k - m) ∘ Prod.snd |
              (ℱ₀ m).prod (fhsRadFiltration (k - m))] p = 0 := hp
            simp [hp'])
    · intro k hk p; by_cases hkm : k < m
      · simp only [v', ite_eq_left hkm]; exact hv_bdd k hkm p.1
      · simp only [v', ite_eq_right hkm, ite_eq_left hk]
        exact ⟨(hu_bdd (k - m) p.1).1,
          (hu_bdd (k - m) p.1).2.trans (pow_le_pow_left₀ hεp_pos.le hεp_le_2τ 2)⟩
    · intro k hk; by_cases hkm : k < m
      · rw [hℱ'_le k hkm.le, show (fun p ↦ d' k p ^ 2) = fun p ↦ d k p.1 ^ 2 by
          ext p; simp [d', hkm], show v' k = fun p ↦ v k p.1 by ext p; simp [v', hkm]]
        exact (condExp_fst_prod_local (ℱ₀.le k)
          (Integrable.of_bound (((hd_sm k hkm).mono (ℱ₀.le (k + 1))).pow 2).aestronglyMeasurable
            ((2 * τ) ^ 2) (.of_forall fun ω ↦ by
              dsimp only [Pi.pow_apply]
              rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
              exact pow_le_pow_left₀ (abs_nonneg _) (hd_bdd k hkm ω) 2))).trans
          ((measurePreserving_fst (μ := μ) (ν := fhsRadLaw)).quasiMeasurePreserving.ae_eq_comp
            (hv_cond k hkm))
      · have hsq_eq : (fun p : Ω₀ × (ℕ → ℝ) ↦ d' k p ^ 2) = v' k := by
          ext p; simp only [d', v', ite_eq_right hkm, ite_eq_left hk, mul_pow, sq_fhsRadCoord,
            mul_one, Real.sq_sqrt (hu_bdd (k - m) p.1).1]
        have hv'_int : Integrable (v' k) (μ.prod fhsRadLaw) :=
          Integrable.of_bound ((hv'_sm k hk).mono (ℱ'.le k)).aestronglyMeasurable (ε_p ^ 2)
            (.of_forall fun p ↦ by
              simp only [v', ite_eq_right hkm, ite_eq_left hk, Real.norm_of_nonneg (hu_bdd _ p.1).1]
              exact (hu_bdd _ p.1).2)
        rw [hsq_eq, condExp_of_stronglyMeasurable (ℱ'.le k) (hv'_sm k hk) hv'_int]
    · intro p; rw [Finset.sum_range_add]
      rw [Finset.sum_congr rfl fun j hj ↦ show v' j p = v j p.1 by
          simp [v', Finset.mem_range.mp hj],
        Finset.sum_congr rfl fun r hr ↦ show v' (m + r) p = u r p.1 by
          have := Finset.mem_range.mp hr; simp [v', show ¬m + r < m by omega, by omega],
        hu_sum p.1]; dsimp [R₀]; ring
  have hmom' :
      (∑ k ∈ Finset.range (m + N), ∫ p, |d' k p| ^ (2 + 2 * δ) ∂(μ.prod fhsRadLaw)) <
        B * τ ^ (3 + 2 * δ) := by
    rw [Finset.sum_range_add]
    have hpre_eq : (∑ j ∈ Finset.range m, ∫ p, |d' j p| ^ (2 + 2 * δ) ∂(μ.prod fhsRadLaw)) =
        ∑ j ∈ Finset.range m, ∫ ω, |d j ω| ^ (2 + 2 * δ) ∂μ := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hlt := Finset.mem_range.mp hj
      have hfn : (fun p : Ω₀ × (ℕ → ℝ) ↦ |d' j p| ^ (2 + 2 * δ)) =
          fun p ↦ |d j p.1| ^ (2 + 2 * δ) * (1 : ℝ) := by
        ext p; simp [d', hlt]
      rw [hfn]
      simpa [Measure.restrict_univ] using setIntegral_prod_mul
        (fun ω ↦ |d j ω| ^ (2 + 2 * δ)) (fun _ : ℕ → ℝ ↦ (1 : ℝ))
        (μ := μ) (ν := fhsRadLaw) Set.univ Set.univ
    have hpad_le : (∑ r ∈ Finset.range N,
        ∫ p, |d' (m + r) p| ^ (2 + 2 * δ) ∂(μ.prod fhsRadLaw)) ≤ η_sl / 2 := by
      have hr_int (r : ℕ) : Integrable (fun ω ↦ Real.sqrt (u r ω) ^ (2 + 2 * δ)) μ := by
        have hsm : StronglyMeasurable (fun ω ↦ Real.sqrt (u r ω) ^ (2 + 2 * δ)) :=
          (Real.continuous_rpow_const (by positivity)).comp_stronglyMeasurable
            (Real.continuous_sqrt.comp_stronglyMeasurable ((hu_sm r).mono (ℱ₀.le m)))
        exact Integrable.of_bound hsm.aestronglyMeasurable (ε_p ^ (2 + 2 * δ))
          (.of_forall fun ω ↦ by
            rw [Real.norm_of_nonneg (by positivity)]
            exact Real.rpow_le_rpow (Real.sqrt_nonneg _)
              (Real.sqrt_le_iff.mpr ⟨hεp_pos.le, (hu_bdd r ω).2⟩) (by positivity))
      have hr_eq (r : ℕ) (hr : r ∈ Finset.range N) :
          ∫ p, |d' (m + r) p| ^ (2 + 2 * δ) ∂(μ.prod fhsRadLaw) =
            ∫ ω, Real.sqrt (u r ω) ^ (2 + 2 * δ) ∂μ := by
        have hlt := Finset.mem_range.mp hr
        have hfn : (fun p : Ω₀ × (ℕ → ℝ) ↦ |d' (m + r) p| ^ (2 + 2 * δ)) =
            fun p ↦ Real.sqrt (u r p.1) ^ (2 + 2 * δ) * (1 : ℝ) := by
          ext p
          simp [d', show ¬m + r < m by omega, show m + r < m + N by omega, abs_mul,
            abs_of_nonneg (Real.sqrt_nonneg _), abs_fhsRadCoord]
        rw [hfn]
        simpa [Measure.restrict_univ] using setIntegral_prod_mul
          (fun ω ↦ Real.sqrt (u r ω) ^ (2 + 2 * δ)) (fun _ : ℕ → ℝ ↦ (1 : ℝ))
          (μ := μ) (ν := fhsRadLaw) Set.univ Set.univ
      rw [Finset.sum_congr rfl hr_eq, ← integral_finsetSum _ fun r _ ↦ hr_int r]
      refine (integral_mono (integrable_finsetSum _ fun r _ ↦ hr_int r)
        (integrable_const (η_sl / 2)) fun ω ↦ ?_).trans_eq
        (by rw [integral_const, probReal_univ, smul_eq_mul, one_mul])
      have hpt_r (r : ℕ) : Real.sqrt (u r ω) ^ (2 + 2 * δ) ≤ u r ω * (η_sl / 2) := by
        have hsq_le : Real.sqrt (u r ω) ≤ ε_p :=
          Real.sqrt_le_iff.mpr ⟨hεp_pos.le, (hu_bdd r ω).2⟩
        calc Real.sqrt (u r ω) ^ (2 + 2 * δ)
            = Real.sqrt (u r ω) ^ (2 : ℝ) * Real.sqrt (u r ω) ^ (2 * δ) :=
              Real.rpow_add' (Real.sqrt_nonneg _) (by positivity)
          _ = u r ω * Real.sqrt (u r ω) ^ (2 * δ) := by
              rw [Real.rpow_two, Real.sq_sqrt (hu_bdd r ω).1]
          _ ≤ u r ω * ε_p ^ (2 * δ) :=
              mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow (Real.sqrt_nonneg _) hsq_le (by positivity))
                (hu_bdd r ω).1
          _ ≤ u r ω * (η_sl / 2) :=
              mul_le_mul_of_nonneg_left hεp_2δ (hu_bdd r ω).1
      calc ∑ r ∈ Finset.range N, Real.sqrt (u r ω) ^ (2 + 2 * δ)
          ≤ ∑ r ∈ Finset.range N, u r ω * (η_sl / 2) := Finset.sum_le_sum fun r _ ↦ hpt_r r
        _ = R₀ ω * (η_sl / 2) := by rw [← Finset.sum_mul, hu_sum ω]
        _ ≤ 1 * (η_sl / 2) := mul_le_mul_of_nonneg_right (hR₀_le_one ω) (by positivity)
        _ = η_sl / 2 := one_mul _
    rw [hpre_eq]
    linarith [hη_pos]
  have hsum_d' : (fun p ↦ ∑ k ∈ Finset.range (m + N), d' k p) =
      fun p ↦ (∑ j ∈ Finset.range m, d j p.1) + W p := by
    ext p; rw [Finset.sum_range_add]; congr 1
    · exact Finset.sum_congr rfl fun j hj ↦ by simp [d', Finset.mem_range.mp hj]
    · exact Finset.sum_congr rfl fun r hr ↦ by
        have := Finset.mem_range.mp hr; simp [d', show ¬m + r < m by omega, by omega]
  refine ⟨fhsRadLaw, inferInstance, W, (N : ℝ) * ε_p, by positivity, hW_sm, hW_bdd,
    hsum_d' ▸ kolmogorovSmirnovDist_le_haeuslerCleanSup hδ hclean' hmom', fun ω ↦ ?_,
    fun ω ↦ ?_⟩ <;>
    have hmoms := integral_fhsRadCoord_sum_moments (fun r ↦ Real.sqrt (u r ω)) N hδ <;>
    have hsq : ∑ r ∈ Finset.range N, Real.sqrt (u r ω) ^ 2 = R₀ ω :=
      (Finset.sum_congr rfl fun r _ ↦ Real.sq_sqrt (hu_bdd r ω).1).trans (hu_sum ω)
  · exact hmoms.1.trans hsq
  · exact hmoms.2.trans_eq (by rw [hsq])

end CleanFractionalSupAndPadding

/-! ### Non-vacuity witness for linear Gaussian spatial de-smoothing -/

section Witness

/-- Non-vacuity witness for `ProbabilityTheory.kolmogorovSmirnovDist_le_of_gaussian_smooth_linear`:
the symmetric Rademacher pushforward on `Bool` has strictly positive Kolmogorov–Smirnov distance to
`gaussianReal 0 1` and satisfies the linear Gaussian de-smoothing bound at `δ = 1` and `B = 1`. -/
theorem exists_nontrivial_desmoothing_bool :
    ∃ (μ : Measure ℝ), IsProbabilityMeasure μ ∧
      0 < kolmogorovSmirnovDist μ (gaussianReal 0 1) ∧
      kolmogorovSmirnovDist μ (gaussianReal 0 1) ≤ 2 * 1 + 6 * 1 := by
  let μ : Measure ℝ :=
    (1 / 2 : ℝ≥0∞) • Measure.dirac 1 + (1 / 2 : ℝ≥0∞) • Measure.dirac (-1 : ℝ)
  have hprob : IsProbabilityMeasure μ := ⟨by simp [μ, ← two_mul, ENNReal.mul_inv_cancel]⟩
  have hpos : 0 < kolmogorovSmirnovDist μ (gaussianReal 0 1) := by
    have hcdf0 : cdf μ (1 / 2) = 1 / 2 := by
      rw [cdf_eq_real, measureReal_def]
      norm_num [μ, Measure.dirac_apply' _ measurableSet_Iic, Set.mem_Iic]
    have hg : 1 / 2 < cdf (gaussianReal 0 1) (1 / 2) := by
      rw [← TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero]
      exact TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero (by norm_num)
    have hle := abs_cdf_sub_le_kolmogorovSmirnovDist μ (gaussianReal 0 1) (1 / 2)
    rw [hcdf0] at hle
    have : 0 < |1 / 2 - cdf (gaussianReal 0 1) (1 / 2)| := abs_pos.mpr (by linarith)
    linarith
  have hsm (y : ℝ) : |∫ x, cdf (gaussianReal 0 1) ((y - x) / 1) ∂μ -
      cdf (gaussianReal 0 1) (y / Real.sqrt (1 + 1 ^ 2))| ≤ 1 := by
    have hm : Measurable (fun x : ℝ ↦ cdf (gaussianReal 0 1) ((y - x) / 1)) :=
      (cdf (gaussianReal 0 1)).mono.measurable.comp
        ((measurable_const.sub measurable_id).div_const 1)
    have hint : Integrable (fun x : ℝ ↦ cdf (gaussianReal 0 1) ((y - x) / 1)) μ :=
      Integrable.of_bound hm.aestronglyMeasurable 1 (.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (cdf_nonneg _ _)]; exact cdf_le_one _ _)
    have hlo : 0 ≤ ∫ x, cdf (gaussianReal 0 1) ((y - x) / 1) ∂μ :=
      integral_nonneg fun _ ↦ cdf_nonneg _ _
    have hhi : ∫ x, cdf (gaussianReal 0 1) ((y - x) / 1) ∂μ ≤ 1 :=
      (integral_mono hint (integrable_const (1 : ℝ)) fun _ ↦ cdf_le_one _ _).trans_eq
        (by rw [integral_const, probReal_univ, smul_eq_mul, one_mul])
    rw [abs_sub_le_iff]
    exact ⟨by linarith [cdf_nonneg (gaussianReal 0 1) (y / Real.sqrt (1 + 1 ^ 2))],
      by linarith [cdf_le_one (gaussianReal 0 1) (y / Real.sqrt (1 + 1 ^ 2))]⟩
  exact ⟨μ, hprob, hpos, kolmogorovSmirnovDist_le_of_gaussian_smooth_linear one_pos hsm⟩

end Witness

end ProbabilityTheory

end
