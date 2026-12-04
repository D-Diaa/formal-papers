module

public import PaperLib.Probability.SpinGlassConformalKPZ.ParisiContinuity

import PaperLib.Probability.SpinGlassConformalKPZ.NestedParisi
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Probability.CDF
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.PolynomialMemLp

/-!
# Hessian Lower Bound, Cameron–Martin Bounds, and CDF Separation

Establishes the analytic ingredients for strict convexity of `parisiFunctional β h`:
1. Convex-combination affinity of `parisiCDF` and reduction to `parisiInit`.
2. Right-continuous CDF separation `[t₀, t₁] ⊆ (0, 1)` for distinct `ParisiMeasure`s.
3. Exact Cameron–Martin identity, zero-error one-step lower bound, and `O(v^2)` upper bound.
4. Uniform strictly positive lower bound on `f_k''(x)` along `parisiDyadicBackward`.
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal Real

namespace ProbabilityTheory

section ConvexReductionAndSeparation

lemma parisiCDF_convexComb {ζ₀ ζ₁ : ParisiMeasure} {a b : ℝ≥0∞} (hab : a + b = 1) (t : ℝ) :
    parisiCDF (ProbabilityMeasure.convexComb hab ζ₀ ζ₁) t =
      (1 - b.toReal) * parisiCDF ζ₀ t + b.toReal * parisiCDF ζ₁ t := by
  have haTop : a ≠ ∞ := (ENNReal.add_ne_top.mp (hab ▸ ENNReal.one_ne_top)).1
  have hbTop : b ≠ ∞ := (ENNReal.add_ne_top.mp (hab ▸ ENNReal.one_ne_top)).2
  have haEq : a.toReal = 1 - b.toReal := by
    have hsum : a.toReal + b.toReal = 1 := by
      rw [← ENNReal.toReal_add haTop hbTop, hab, ENNReal.toReal_one]
    linarith
  let S : Set (Set.Icc (0 : ℝ) 1) := {u : Set.Icc (0 : ℝ) 1 | (u : ℝ) ≤ t}
  simp only [parisiCDF_def, ProbabilityMeasure.toMeasure_convexComb, Measure.real,
    add_apply, smul_apply, smul_eq_mul]
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top haTop (measure_ne_top _ _))
      (ENNReal.mul_ne_top hbTop (measure_ne_top _ _)),
    ENNReal.toReal_mul, ENNReal.toReal_mul, haEq]

lemma parisiFunctional_convex_gap_eq_parisiInit_gap {β : ℕ → ℝ}
    (hβ : IsAdmissiblePSpinWeights β) (h : ℝ) {ζ₀ ζ₁ : ParisiMeasure}
    {a b : ℝ≥0∞} (hab : a + b = 1) :
    let θ := b.toReal
    let ζθ := ProbabilityMeasure.convexComb hab ζ₀ ζ₁
    (1 - θ) * parisiFunctional β h ζ₀ + θ * parisiFunctional β h ζ₁ - parisiFunctional β h ζθ =
      (1 - θ) * parisiInit β ζ₀ h + θ * parisiInit β ζ₁ h - parisiInit β ζθ h := by
  intro θ ζθ
  have hint_t (ζ : ParisiMeasure) : IntegrableOn
      (fun t : ℝ ↦ t * pSpinCovSecondDeriv β t * parisiCDF ζ t) (Set.Icc 0 1) volume := by
    have hm : Measurable (parisiCDF ζ) := Monotone.measurable fun _ _ h ↦ parisiCDF_mono ζ h
    have hcont : ContinuousOn (fun t ↦ t * pSpinCovSecondDeriv β t) (Set.Icc 0 1) :=
      continuousOn_id.mul ((continuousOn_pSpinCovSecondDeriv hβ).mono
        (Set.Icc_subset_Icc (by norm_num) le_rfl))
    refine (integrableOn_const (C := pSpinCovSecondDeriv β 1)
      (hs := measure_Icc_lt_top.ne)).mono'
      ((hcont.aestronglyMeasurable measurableSet_Icc).mul hm.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg ht.1,
      abs_of_nonneg (pSpinCovSecondDeriv_nonneg ht.1), abs_of_nonneg (parisiCDF_nonneg ζ t)]
    have hle1 : pSpinCovSecondDeriv β t ≤ pSpinCovSecondDeriv β 1 := by
      rw [pSpinCovSecondDeriv_def, pSpinCovSecondDeriv_def]
      refine (hβ.summable_covSecondDeriv (abs_le.mpr ⟨by linarith [ht.1], ht.2⟩)).tsum_le_tsum
        (fun k ↦ mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.1 ht.2 k) (by positivity))
        (hβ.summable_covSecondDeriv (by norm_num))
    calc t * pSpinCovSecondDeriv β t * parisiCDF ζ t
        ≤ 1 * pSpinCovSecondDeriv β 1 * 1 :=
          mul_le_mul (mul_le_mul ht.2 hle1 (pSpinCovSecondDeriv_nonneg ht.1) zero_le_one)
            (parisiCDF_le_one ζ t) (parisiCDF_nonneg ζ t)
            (mul_nonneg zero_le_one (pSpinCovSecondDeriv_nonneg (β := β) zero_le_one))
      _ = pSpinCovSecondDeriv β 1 := by ring
  have hlin : (1 - θ) * (∫ t in Set.Icc (0 : ℝ) 1,
        t * pSpinCovSecondDeriv β t * parisiCDF ζ₀ t) +
      θ * (∫ t in Set.Icc (0 : ℝ) 1, t * pSpinCovSecondDeriv β t * parisiCDF ζ₁ t) =
      ∫ t in Set.Icc (0 : ℝ) 1, t * pSpinCovSecondDeriv β t * parisiCDF ζθ t := by
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add ((hint_t ζ₀).const_mul (1 - θ)) ((hint_t ζ₁).const_mul θ)]
    congr 1; ext t; rw [parisiCDF_convexComb]; ring
  rw [parisiFunctional_def, parisiFunctional_def, parisiFunctional_def]
  linarith

lemma pSpinCovSecondDeriv_pos_of_pos {β : ℕ → ℝ} (hβ : IsAdmissiblePSpinWeights β)
    (hpos : 0 < pSpinCovSeries β 1) {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    0 < pSpinCovSecondDeriv β t := by
  have hne : ∃ k : ℕ, β (k + 2) ≠ 0 := by
    by_contra hall; push Not at hall
    have h0 : pSpinCovSeries β 1 = 0 := by
      rw [pSpinCovSeries_one]; simp [hall]
    linarith
  obtain ⟨k₀, hk₀⟩ := hne
  have hs := hβ.summable_covSecondDeriv (s := t) (abs_le.mpr ⟨by linarith, ht1⟩)
  have hsq : 0 < (β (k₀ + 2)) ^ 2 := sq_pos_of_ne_zero hk₀
  have hterm : 0 < ((k₀ + 2 : ℕ) : ℝ) * ((k₀ + 1 : ℕ) : ℝ) * (β (k₀ + 2)) ^ 2 * t ^ k₀ := by
    positivity
  exact hterm.trans_le (hs.le_tsum k₀ fun k _ ↦ by positivity)

private lemma cdf_map_val_eq_parisiCDF (ζ : ParisiMeasure) (t : ℝ) :
    cdf ((ζ : Measure (Set.Icc (0 : ℝ) 1)).map Subtype.val) t = parisiCDF ζ t := by
  have hprob : IsProbabilityMeasure ((ζ : Measure (Set.Icc (0 : ℝ) 1)).map Subtype.val) :=
    (Measure.isProbabilityMeasure_map_iff measurable_subtype_coe.aemeasurable).mpr inferInstance
  rw [cdf_eq_real, map_measureReal_apply measurable_subtype_coe measurableSet_Iic, parisiCDF_def]
  rfl

lemma exists_cdf_separation_of_ne {β : ℕ → ℝ} (hβ : IsAdmissiblePSpinWeights β)
    (hpos : 0 < pSpinCovSeries β 1) {ζ₀ ζ₁ : ParisiMeasure} (hne : ζ₀ ≠ ζ₁) :
    ∃ t₀ t₁ d₀ s : ℝ,
      0 < t₀ ∧ t₀ < t₁ ∧ t₁ < 1 ∧ 0 < d₀ ∧ (s = 1 ∨ s = -1) ∧
      0 < pSpinCovSecondDeriv β (t₀ / 2) ∧
      ∀ t ∈ Set.Icc t₀ t₁, d₀ ≤ s * (parisiCDF ζ₁ t - parisiCDF ζ₀ t) := by
  let μ₀ := (ζ₀ : Measure (Set.Icc (0 : ℝ) 1)).map Subtype.val
  let μ₁ := (ζ₁ : Measure (Set.Icc (0 : ℝ) 1)).map Subtype.val
  have hp₀ : IsProbabilityMeasure μ₀ :=
    (Measure.isProbabilityMeasure_map_iff measurable_subtype_coe.aemeasurable).mpr inferInstance
  have hp₁ : IsProbabilityMeasure μ₁ :=
    (Measure.isProbabilityMeasure_map_iff measurable_subtype_coe.aemeasurable).mpr inferInstance
  have hdiff_Ioo : ∃ t₀ ∈ Set.Ioo (0 : ℝ) 1, parisiCDF ζ₀ t₀ ≠ parisiCDF ζ₁ t₀ := by
    by_contra hall; push Not at hall
    have hall_t : ∀ t : ℝ, parisiCDF ζ₀ t = parisiCDF ζ₁ t := fun t ↦ by
      rcases lt_trichotomy t 0 with ht0 | rfl | ht0
      · rw [parisiCDF_of_lt_zero ζ₀ ht0, parisiCDF_of_lt_zero ζ₁ ht0]
      · have hseq (ζ : ParisiMeasure) : Tendsto (fun n : ℕ ↦ parisiCDF ζ (1 / ((n : ℝ) + 2)))
            atTop (𝓝 (parisiCDF ζ 0)) := by
          have hrc := (cdf ((ζ : Measure (Set.Icc (0 : ℝ) 1)).map Subtype.val)).right_continuous 0
          have ht : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝[≥] (0 : ℝ)) :=
            tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
              (tendsto_const_nhds.div_atTop
                (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
              (Eventually.of_forall fun n ↦ Set.mem_Ici.mpr (by positivity))
          simpa only [Function.comp_def, cdf_map_val_eq_parisiCDF] using hrc.tendsto.comp ht
        have heq_seq : (fun n : ℕ ↦ parisiCDF ζ₀ (1 / ((n : ℝ) + 2))) =
            fun n : ℕ ↦ parisiCDF ζ₁ (1 / ((n : ℝ) + 2)) := by
          ext n
          refine hall _ ⟨by positivity, ?_⟩
          rw [div_lt_one (by positivity)]; linarith
        exact tendsto_nhds_unique (hseq ζ₀) (heq_seq ▸ hseq ζ₁)
      · by_cases ht1 : t < 1
        · exact hall t ⟨ht0, ht1⟩
        · have hge : 1 ≤ t := not_lt.mp ht1
          have h1 (ζ : ParisiMeasure) : parisiCDF ζ t = 1 :=
            le_antisymm (parisiCDF_le_one ζ t) ((parisiCDF_one ζ) ▸ parisiCDF_mono ζ hge)
          rw [h1 ζ₀, h1 ζ₁]
    have hμ : μ₀ = μ₁ := by
      refine Measure.ext_of_Iic μ₀ μ₁ fun t ↦ ?_
      rw [← ofReal_cdf μ₀ t, ← ofReal_cdf μ₁ t, cdf_map_val_eq_parisiCDF,
        cdf_map_val_eq_parisiCDF, hall_t t]
    have hmeas : (ζ₀ : Measure (Set.Icc (0 : ℝ) 1)) = (ζ₁ : Measure (Set.Icc (0 : ℝ) 1)) :=
      (MeasurableEmbedding.subtype_coe measurableSet_Icc).map_injective hμ
    exact hne (Subtype.ext hmeas)
  obtain ⟨t₀, ht₀, hne_t₀⟩ := hdiff_Ioo
  have hcase : ∀ (ν₀ ν₁ : ParisiMeasure) (hlt : parisiCDF ν₀ t₀ < parisiCDF ν₁ t₀),
      ∃ t₁ d₀ : ℝ, t₀ < t₁ ∧ t₁ < 1 ∧ 0 < d₀ ∧
        ∀ t ∈ Set.Icc t₀ t₁, d₀ ≤ parisiCDF ν₁ t - parisiCDF ν₀ t := fun ν₀ ν₁ hlt ↦ by
    set d₀ := (parisiCDF ν₁ t₀ - parisiCDF ν₀ t₀) / 2
    have hd₀ : 0 < d₀ := by dsimp only [d₀]; linarith
    have hrc := (cdf ((ν₀ : Measure (Set.Icc (0 : ℝ) 1)).map Subtype.val)).right_continuous t₀
    rw [show (cdf ((ν₀ : Measure (Set.Icc (0 : ℝ) 1)).map Subtype.val) : ℝ → ℝ) = parisiCDF ν₀
      from funext (cdf_map_val_eq_parisiCDF ν₀)] at hrc
    have hev : {t | parisiCDF ν₀ t < parisiCDF ν₀ t₀ + d₀} ∈ 𝓝[≥] t₀ :=
      hrc.eventually (gt_mem_nhds (by linarith))
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.mp hev
    let t₁ := min ((t₀ + 1) / 2) (t₀ + δ / 2)
    have ht₀1 : t₀ < t₁ := lt_min (by linarith [ht₀.2]) (by linarith)
    have ht₁1 : t₁ < 1 := (min_le_left _ _).trans_lt (by linarith [ht₀.2])
    refine ⟨t₁, d₀, ht₀1, ht₁1, hd₀, fun t ht ↦ ?_⟩
    have hmem : t ∈ Metric.ball t₀ δ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
      linarith [ht.2, min_le_right ((t₀ + 1) / 2) (t₀ + δ / 2)]
    have hν₀ : parisiCDF ν₀ t < parisiCDF ν₀ t₀ + d₀ := hball ⟨hmem, ht.1⟩
    have hν₁ := parisiCDF_mono ν₁ ht.1
    dsimp only [d₀] at hν₀ ⊢; linarith
  have hcov : 0 < pSpinCovSecondDeriv β (t₀ / 2) :=
    pSpinCovSecondDeriv_pos_of_pos hβ hpos (by linarith [ht₀.1]) (by linarith [ht₀.2])
  rcases lt_or_gt_of_ne hne_t₀ with hlt | hgt
  · obtain ⟨t₁, d₀, ht₀1, ht₁1, hd₀, hgap⟩ := hcase ζ₀ ζ₁ hlt
    exact ⟨t₀, t₁, d₀, 1, ht₀.1, ht₀1, ht₁1, hd₀, Or.inl rfl, hcov, fun t ht ↦ by
      simpa only [one_mul] using hgap t ht⟩
  · obtain ⟨t₁, d₀, ht₀1, ht₁1, hd₀, hgap⟩ := hcase ζ₁ ζ₀ hgt
    exact ⟨t₀, t₁, d₀, -1, ht₀.1, ht₀1, ht₁1, hd₀, Or.inr rfl, hcov, fun t ht ↦ by
      simpa only [neg_one_mul, neg_sub] using hgap t ht⟩

end ConvexReductionAndSeparation

section CameronMartinStepBounds

private lemma lipschitz_of_abs_deriv_le' {f : ℝ → ℝ} (hf : Differentiable ℝ f)
    (hb : ∀ x : ℝ, |deriv f x| ≤ 1) (x y : ℝ) : |f x - f y| ≤ |x - y| := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := f) (C := 1) (x := y) (y := x)
    (fun z _ ↦ (hf z).hasDerivAt.hasDerivWithinAt)
    (fun z _ ↦ by simpa [Real.norm_eq_abs] using hb z) convex_univ trivial trivial
  simpa [Real.norm_eq_abs, one_mul] using h

lemma integral_gaussianReal_shift_exp {g : ℝ → ℝ} (m : ℝ)
    (_hg : Integrable (fun z : ℝ ↦ Real.exp (g z)) (gaussianReal 0 1)) :
    ∫ z : ℝ, Real.exp (g z) ∂gaussianReal 0 1 =
      Real.exp (-m ^ 2 / 2) *
        ∫ z : ℝ, Real.exp (g (z + m) - m * z) ∂gaussianReal 0 1 := by
  have h1 : ∫ z : ℝ, Real.exp (g z) ∂gaussianReal 0 1 =
      ∫ z : ℝ, gaussianPDFReal 0 1 z * Real.exp (g z) := by
    rw [integral_gaussianReal_eq_integral_smul one_ne_zero]; rfl
  have h2 : ∫ z : ℝ, gaussianPDFReal 0 1 z * Real.exp (g z) =
      ∫ z : ℝ, gaussianPDFReal 0 1 (z + m) * Real.exp (g (z + m)) :=
    (integral_add_right_eq_self (fun z ↦ gaussianPDFReal 0 1 z * Real.exp (g z)) m).symm
  have hpt (z : ℝ) : gaussianPDFReal 0 1 (z + m) * Real.exp (g (z + m)) =
      Real.exp (-m ^ 2 / 2) *
        (gaussianPDFReal 0 1 z * Real.exp (g (z + m) - m * z)) := by
    simp only [gaussianPDFReal, sub_zero, NNReal.coe_one, mul_one]
    calc (Real.sqrt (2 * π))⁻¹ * Real.exp (-(z + m) ^ 2 / 2) * Real.exp (g (z + m))
        = (Real.sqrt (2 * π))⁻¹ * Real.exp (-(z + m) ^ 2 / 2 + g (z + m)) := by
          rw [mul_assoc, Real.exp_add]
      _ = (Real.sqrt (2 * π))⁻¹ * Real.exp (-m ^ 2 / 2 + (-z ^ 2 / 2 + (g (z + m) - m * z))) := by
          congr 2; ring
      _ = Real.exp (-m ^ 2 / 2) * ((Real.sqrt (2 * π))⁻¹ * Real.exp (-z ^ 2 / 2) *
            Real.exp (g (z + m) - m * z)) := by
          rw [Real.exp_add, Real.exp_add]; ring
  have h3 : ∫ z : ℝ, gaussianPDFReal 0 1 z * Real.exp (g (z + m) - m * z) =
      ∫ z : ℝ, Real.exp (g (z + m) - m * z) ∂gaussianReal 0 1 := by
    rw [integral_gaussianReal_eq_integral_smul one_ne_zero]; rfl
  rw [h1, h2]
  simp_rw [hpt, integral_const_mul, h3]

lemma integrable_exp_shift_stepOp {α v u x : ℝ} {f : ℝ → ℝ}
    (hf : ∀ a b, |f a - f b| ≤ |a - b|) :
    Integrable (fun z : ℝ ↦ Real.exp (α * (f (x + α * v * u + z * Real.sqrt v) - f x -
      (α * v * u + z * Real.sqrt v) * u))) (gaussianReal 0 1) := by
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun t ↦
    Metric.continuousAt_iff.mpr fun ε hε ↦ ⟨ε, hε, fun s hs ↦
      (hf s t).trans_lt (by simpa [Real.dist_eq] using hs)⟩
  set C : ℝ := |α| * ((1 + |u|) * |α * v * u|)
  set K : ℝ := |α| * (1 + |u|) * Real.sqrt v
  refine ((integrable_exp_abs_mul_gaussianReal K).const_mul (Real.exp C)).mono'
    (Real.continuous_exp.comp (continuous_const.mul (((hc.comp (by fun_prop)).sub
      continuous_const).sub ((by fun_prop : Continuous fun z : ℝ ↦ α * v * u + z * Real.sqrt v).mul
        continuous_const)))).aestronglyMeasurable
    (ae_of_all _ fun z ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have hlip : |f (x + α * v * u + z * Real.sqrt v) - f x| ≤ |α * v * u + z * Real.sqrt v| := by
    simpa [add_sub_cancel_left, add_assoc] using hf (x + (α * v * u + z * Real.sqrt v)) x
  have hdx : |α * v * u + z * Real.sqrt v| ≤ |α * v * u| + Real.sqrt v * |z| := by
    refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg v), mul_comm |z|]
  have harg : |f (x + α * v * u + z * Real.sqrt v) - f x - (α * v * u + z * Real.sqrt v) * u| ≤
      (1 + |u|) * (|α * v * u| + Real.sqrt v * |z|) := by
    calc |f (x + α * v * u + z * Real.sqrt v) - f x - (α * v * u + z * Real.sqrt v) * u|
        ≤ |f (x + α * v * u + z * Real.sqrt v) - f x| + |(α * v * u + z * Real.sqrt v) * u| :=
          abs_sub _ _
      _ = |f (x + α * v * u + z * Real.sqrt v) - f x| + |α * v * u + z * Real.sqrt v| * |u| := by
          rw [abs_mul]
      _ ≤ |α * v * u + z * Real.sqrt v| + |α * v * u + z * Real.sqrt v| * |u| := by gcongr
      _ = |α * v * u + z * Real.sqrt v| * (1 + |u|) := by ring
      _ ≤ (|α * v * u| + Real.sqrt v * |z|) * (1 + |u|) :=
          mul_le_mul_of_nonneg_right hdx (by positivity)
      _ = (1 + |u|) * (|α * v * u| + Real.sqrt v * |z|) := by ring
  calc α * (f (x + α * v * u + z * Real.sqrt v) - f x - (α * v * u + z * Real.sqrt v) * u)
      ≤ |α| * |f (x + α * v * u + z * Real.sqrt v) - f x - (α * v * u + z * Real.sqrt v) * u| := by
        rw [← abs_mul]; exact le_abs_self _
    _ ≤ |α| * ((1 + |u|) * (|α * v * u| + Real.sqrt v * |z|)) :=
        mul_le_mul_of_nonneg_left harg (abs_nonneg α)
    _ = C + K * |z| := by dsimp only [C, K]; ring

lemma integrable_shift_stepOp {α v u x : ℝ} {f : ℝ → ℝ}
    (hf : ∀ a b, |f a - f b| ≤ |a - b|) :
    Integrable (fun z : ℝ ↦ f (x + α * v * u + z * Real.sqrt v) - f x -
      (α * v * u + z * Real.sqrt v) * u) (gaussianReal 0 1) := by
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun t ↦
    Metric.continuousAt_iff.mpr fun ε hε ↦ ⟨ε, hε, fun s hs ↦
      (hf s t).trans_lt (by simpa [Real.dist_eq] using hs)⟩
  refine ((integrable_const ((1 + |u|) * |α * v * u|)).add
    ((TauCeti.Probability.integrable_abs_gaussianReal 0 1).const_mul
      ((1 + |u|) * Real.sqrt v))).mono'
    (((hc.comp (by fun_prop)).sub continuous_const).sub
      ((by fun_prop : Continuous fun z : ℝ ↦ α * v * u + z * Real.sqrt v).mul
        continuous_const)).aestronglyMeasurable
    (ae_of_all _ fun z ↦ ?_)
  rw [Real.norm_eq_abs]
  have hlip : |f (x + α * v * u + z * Real.sqrt v) - f x| ≤ |α * v * u + z * Real.sqrt v| := by
    simpa [add_sub_cancel_left, add_assoc] using hf (x + (α * v * u + z * Real.sqrt v)) x
  have hdx : |α * v * u + z * Real.sqrt v| ≤ |α * v * u| + Real.sqrt v * |z| := by
    refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg v), mul_comm |z|]
  calc |f (x + α * v * u + z * Real.sqrt v) - f x - (α * v * u + z * Real.sqrt v) * u|
      ≤ |f (x + α * v * u + z * Real.sqrt v) - f x| + |α * v * u + z * Real.sqrt v| * |u| := by
        simpa [abs_mul] using abs_sub (f (x + α * v * u + z * Real.sqrt v) - f x)
          ((α * v * u + z * Real.sqrt v) * u)
    _ ≤ |α * v * u + z * Real.sqrt v| * (1 + |u|) := by nlinarith [abs_nonneg u]
    _ ≤ (|α * v * u| + Real.sqrt v * |z|) * (1 + |u|) :=
        mul_le_mul_of_nonneg_right hdx (by positivity)
    _ = (1 + |u|) * |α * v * u| + (1 + |u|) * Real.sqrt v * |z| := by ring

lemma parisiStepOp_cameronMartin_eq {α v u x : ℝ} (hα : 0 < α) (hv : 0 ≤ v) {f : ℝ → ℝ}
    (hf : ∀ a b, |f a - f b| ≤ |a - b|) :
    let ψ : ℝ → ℝ := fun z ↦ f (x + α * v * u + z * Real.sqrt v) - f x -
      (α * v * u + z * Real.sqrt v) * u
    parisiStepOp α v f x -
        ((∫ z : ℝ, f (x + α * v * u + z * Real.sqrt v) ∂gaussianReal 0 1) -
          (1 / 2 : ℝ) * α * v * u ^ 2) =
      α⁻¹ * Real.log (∫ z : ℝ, Real.exp (α * ψ z) ∂gaussianReal 0 1) -
        ∫ z : ℝ, ψ z ∂gaussianReal 0 1 := by
  intro ψ
  let m : ℝ := α * Real.sqrt v * u
  have hm2 : -m ^ 2 / 2 = -(1 / 2 : ℝ) * α ^ 2 * v * u ^ 2 := by
    dsimp only [m]; rw [mul_pow, mul_pow, Real.sq_sqrt hv]; ring
  have hshift := integral_gaussianReal_shift_exp (g := fun z ↦ α * f (x + z * Real.sqrt v)) m
    (integrable_exp_stepOp_fn hf α v x)
  have harg (z : ℝ) : α * f (x + (z + m) * Real.sqrt v) - m * z =
      α * (f x + α * v * u ^ 2) + α * ψ z := by
    have hmul : (z + m) * Real.sqrt v = α * v * u + z * Real.sqrt v := by
      dsimp only [m]
      calc (z + α * Real.sqrt v * u) * Real.sqrt v
          = α * (Real.sqrt v * Real.sqrt v) * u + z * Real.sqrt v := by ring
        _ = α * v * u + z * Real.sqrt v := by rw [Real.mul_self_sqrt hv]
    have hmz : m * z = α * (z * Real.sqrt v * u) := by dsimp only [m]; ring
    dsimp only [ψ]
    rw [hmul, hmz, ← add_assoc]
    ring
  have hexp_eq (z : ℝ) : Real.exp (α * f (x + (z + m) * Real.sqrt v) - m * z) =
      Real.exp (α * (f x + α * v * u ^ 2)) * Real.exp (α * ψ z) := by
    rw [harg z, Real.exp_add]
  simp_rw [hexp_eq, integral_const_mul, hm2] at hshift
  have hintψ_pos : 0 < ∫ z : ℝ, Real.exp (α * ψ z) ∂gaussianReal 0 1 :=
    integral_exp_pos_of_integrable (integrable_exp_shift_stepOp hf)
  have hstep : parisiStepOp α v f x =
      f x + (1 / 2 : ℝ) * α * v * u ^ 2 +
        α⁻¹ * Real.log (∫ z : ℝ, Real.exp (α * ψ z) ∂gaussianReal 0 1) := by
    simp only [parisiStepOp_def, hα, ↓reduceIte, parisiLogMoment_def]
    rw [hshift, ← mul_assoc, ← Real.exp_add, Real.log_mul (Real.exp_ne_zero _) hintψ_pos.ne',
      Real.log_exp, mul_add]
    have hinv : α⁻¹ * (-(1 / 2 : ℝ) * α ^ 2 * v * u ^ 2 + α * (f x + α * v * u ^ 2)) =
        f x + (1 / 2 : ℝ) * α * v * u ^ 2 := by
      field_simp [hα.ne']; ring
    rw [hinv]
  have hint_id : ∫ z : ℝ, z ∂gaussianReal 0 1 = 0 := by simp
  have hint_lin : ∫ z : ℝ, f (x + α * v * u + z * Real.sqrt v) ∂gaussianReal 0 1 =
      f x + α * v * u ^ 2 + ∫ z : ℝ, ψ z ∂gaussianReal 0 1 := by
    have hz_int : Integrable (fun z : ℝ ↦ z) (gaussianReal 0 1) :=
      (TauCeti.Probability.integrable_abs_gaussianReal 0 1).mono'
        continuous_id.aestronglyMeasurable (ae_of_all _ fun z ↦ by simp)
    have hre : (fun z : ℝ ↦ f x + (α * v * u + z * Real.sqrt v) * u) =
        fun z ↦ (f x + α * v * u ^ 2) + (Real.sqrt v * u) * z := by
      ext z; ring
    have hint_lin2 : Integrable (fun z : ℝ ↦ f x + (α * v * u + z * Real.sqrt v) * u)
        (gaussianReal 0 1) := by
      rw [hre]; exact (integrable_const _).add (hz_int.const_mul _)
    have hsplit : (fun z : ℝ ↦ f (x + α * v * u + z * Real.sqrt v)) =
        fun z ↦ (f x + (α * v * u + z * Real.sqrt v) * u) + ψ z := by
      ext z; dsimp only [ψ]; ring
    have hlin_int : ∫ z : ℝ, (f x + (α * v * u + z * Real.sqrt v) * u) ∂gaussianReal 0 1 =
        f x + α * v * u ^ 2 := by
      rw [hre, integral_add (integrable_const _) (hz_int.const_mul _),
        integral_const, probReal_univ, one_smul, integral_const_mul, hint_id, mul_zero, add_zero]
    rw [hsplit, integral_add hint_lin2 (integrable_shift_stepOp hf), hlin_int]
  rw [hstep, hint_lin]; ring

lemma parisiStepOp_cameronMartin_lb {α v : ℝ} (hα : 0 ≤ α) (hv : 0 ≤ v) {f : ℝ → ℝ}
    (hf : ∀ a b, |f a - f b| ≤ |a - b|) (u x : ℝ) :
    (∫ z : ℝ, f (x + α * v * u + z * Real.sqrt v) ∂gaussianReal 0 1) -
        (1 / 2 : ℝ) * α * v * u ^ 2 ≤ parisiStepOp α v f x := by
  by_cases hpos : 0 < α
  · have heq := parisiStepOp_cameronMartin_eq (u := u) (x := x) hpos hv hf
    set ψ : ℝ → ℝ := fun z ↦ f (x + α * v * u + z * Real.sqrt v) - f x -
      (α * v * u + z * Real.sqrt v) * u
    have hj := convexOn_exp.map_integral_le (μ := gaussianReal 0 1)
      (f := fun z ↦ α * ψ z)
      Real.continuous_exp.continuousOn isClosed_univ (ae_of_all _ fun _ ↦ Set.mem_univ _)
      ((integrable_shift_stepOp (α := α) (v := v) (u := u) (x := x) hf).const_mul α)
      (integrable_exp_shift_stepOp hf)
    simp only [integral_const_mul] at hj
    have hint_pos : 0 < ∫ z : ℝ, Real.exp (α * ψ z) ∂gaussianReal 0 1 :=
      integral_exp_pos_of_integrable (integrable_exp_shift_stepOp hf)
    have hlog := Real.log_le_log (Real.exp_pos _) hj
    rw [Real.log_exp] at hlog
    have hdiv : ∫ z : ℝ, ψ z ∂gaussianReal 0 1 ≤
        α⁻¹ * Real.log (∫ z : ℝ, Real.exp (α * ψ z) ∂gaussianReal 0 1) := by
      have hm := mul_le_mul_of_nonneg_left hlog (inv_nonneg.mpr hα)
      rwa [← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul] at hm
    linarith [heq, hdiv]
  · have hα0 : α = 0 := le_antisymm (not_lt.mp hpos) hα
    subst hα0; simp [parisiStepOp_zero_left]

private lemma exp_sub_one_sub_le_half_sq_mul_exp {y : ℝ} (hy : 0 ≤ y) :
    Real.exp y - 1 - y ≤ (y ^ 2 / 2) * Real.exp y := by
  have h1 : ∀ t ∈ Set.Icc 0 y, Real.exp t - 1 ≤ t * Real.exp y := fun t ht ↦ by
    have hcont : ContinuousOn Real.exp (Set.uIcc 0 t) := Real.continuous_exp.continuousOn
    have hder : ∀ s ∈ Set.uIcc 0 t, HasDerivAt Real.exp (Real.exp s) s :=
      fun s _ ↦ Real.hasDerivAt_exp s
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hder hcont.intervalIntegrable
    rw [Real.exp_zero] at hftc
    have hmono := intervalIntegral.integral_mono_on (μ := volume) ht.1 hcont.intervalIntegrable
      (intervalIntegrable_const (μ := volume)) (fun s hs ↦ Real.exp_le_exp.mpr (hs.2.trans ht.2))
    rw [hftc, intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hmono
    exact hmono
  have hcont : ContinuousOn (fun t ↦ Real.exp t - 1) (Set.uIcc 0 y) :=
    (Real.continuous_exp.sub continuous_const).continuousOn
  have hder : ∀ t ∈ Set.uIcc 0 y, HasDerivAt (fun s ↦ Real.exp s - s) (Real.exp t - 1) t :=
    fun t _ ↦ (Real.hasDerivAt_exp t).sub (hasDerivAt_id t)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hder hcont.intervalIntegrable
  rw [Real.exp_zero, sub_zero] at hftc
  have hmono := intervalIntegral.integral_mono_on (μ := volume) hy hcont.intervalIntegrable
    ((by fun_prop : Continuous fun t : ℝ ↦ t * Real.exp y).continuousOn.intervalIntegrable
      (μ := volume))
    (fun t ht ↦ h1 t ht)
  have hint_r : ∫ t in 0..y, t * Real.exp y = (y ^ 2 / 2) * Real.exp y := by
    rw [intervalIntegral.integral_mul_const, integral_id, zero_pow two_ne_zero, sub_zero]
  rw [hftc, hint_r] at hmono
  linarith

private lemma integrable_one_add_sq_sq_exp_quarter_sq :
    Integrable (fun z : ℝ ↦ (1 + z ^ 2) ^ 2 * Real.exp (z ^ 2 / 4)) (gaussianReal 0 1) := by
  have hp4 : Integrable (fun z : ℝ ↦ z ^ 4) (gaussianReal 0 2) :=
    TauCeti.integrable_pow_gaussianReal 0 2 4
  have hp2 : Integrable (fun z : ℝ ↦ z ^ 2) (gaussianReal 0 2) :=
    TauCeti.integrable_pow_gaussianReal 0 2 2
  have hpoly2 : Integrable (fun z : ℝ ↦ (1 + z ^ 2) ^ 2) (gaussianReal 0 2) := by
    have heq : (fun z : ℝ ↦ (1 + z ^ 2) ^ 2) = fun z ↦ 1 + 2 * z ^ 2 + z ^ 4 := by
      ext z; ring
    rw [heq]
    exact ((integrable_const (1 : ℝ)).add (hp2.const_mul 2)).add hp4
  have hpdf2 := (TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul
    (μ := 0) (v := (2 : ℝ≥0)) (by norm_num)).1 hpoly2
  have hrel : (fun z : ℝ ↦ gaussianPDFReal 0 1 z • ((1 + z ^ 2) ^ 2 * Real.exp (z ^ 2 / 4))) =
      fun z : ℝ ↦ Real.sqrt 2 • (gaussianPDFReal 0 2 z • (1 + z ^ 2) ^ 2) := by
    ext z
    simp only [smul_eq_mul, gaussianPDFReal, sub_zero, NNReal.coe_one, NNReal.coe_ofNat, mul_one]
    have hsqrt : Real.sqrt (2 * π * 2) = Real.sqrt 2 * Real.sqrt (2 * π) := by
      rw [show 2 * π * 2 = 2 * (2 * π) by ring, Real.sqrt_mul (by positivity)]
    have hexp_mul : Real.exp (-(z ^ 2) / 2) * Real.exp (z ^ 2 / 4) =
        Real.exp (-(z ^ 2) / (2 * 2)) := by
      rw [← Real.exp_add]; congr 1; ring
    have h2 : Real.sqrt 2 * (Real.sqrt 2)⁻¹ = 1 :=
      mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr two_pos)
    rw [hsqrt, mul_inv]
    calc (Real.sqrt (2 * π))⁻¹ * Real.exp (-(z ^ 2) / 2) *
          ((1 + z ^ 2) ^ 2 * Real.exp (z ^ 2 / 4))
        = (Real.sqrt (2 * π))⁻¹ * (Real.exp (-(z ^ 2) / 2) * Real.exp (z ^ 2 / 4)) *
            (1 + z ^ 2) ^ 2 := by ring
      _ = (Real.sqrt 2 * (Real.sqrt 2)⁻¹) * ((Real.sqrt (2 * π))⁻¹ *
            Real.exp (-(z ^ 2) / (2 * 2)) * (1 + z ^ 2) ^ 2) := by
          rw [hexp_mul, h2, one_mul]
      _ = Real.sqrt 2 * ((Real.sqrt 2)⁻¹ * (Real.sqrt (2 * π))⁻¹ *
            Real.exp (-(z ^ 2) / (2 * 2)) * (1 + z ^ 2) ^ 2) := by ring
  rw [TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul one_ne_zero,
    hrel]
  exact hpdf2.smul (Real.sqrt 2)

/-- Constant controlling the second-order Taylor remainder in the Cameron–Martin upper bound. -/
noncomputable def parisiCMUpperConst : ℝ :=
  (1 / 2 : ℝ) * Real.exp (1 / 16) *
    ∫ z : ℝ, (1 + z ^ 2) ^ 2 * Real.exp (z ^ 2 / 4) ∂gaussianReal 0 1

lemma parisiCMUpperConst_def :
    parisiCMUpperConst = (1 / 2 : ℝ) * Real.exp (1 / 16) *
      ∫ z : ℝ, (1 + z ^ 2) ^ 2 * Real.exp (z ^ 2 / 4) ∂gaussianReal 0 1 := rfl

lemma parisiStepOp_cameronMartin_ub {α v : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hv0 : 0 ≤ v) (hv14 : v ≤ 1 / 4) {f : ℝ → ℝ} (hf : ParisiStepReg 0 f) (x : ℝ) :
    let u := deriv f x
    parisiStepOp α v f x -
        ((∫ z : ℝ, f (x + α * v * u + z * Real.sqrt v) ∂gaussianReal 0 1) -
          (1 / 2 : ℝ) * α * v * u ^ 2) ≤
      parisiCMUpperConst * v ^ 2 := by
  intro u
  have hCnn : 0 ≤ parisiCMUpperConst :=
    mul_nonneg (by positivity) (integral_nonneg fun z ↦ by positivity)
  by_cases hpos : 0 < α
  · rw [parisiStepOp_cameronMartin_eq (u := u) (x := x) hpos hv0 hf.lip]
    set ψ : ℝ → ℝ := fun z ↦ f (x + α * v * u + z * Real.sqrt v) - f x -
      (α * v * u + z * Real.sqrt v) * u
    have hψ_bounds (z : ℝ) :
        0 ≤ ψ z ∧ ψ z ≤ (α * v * u + z * Real.sqrt v) ^ 2 / 2 := by
      set Δ := α * v * u + z * Real.sqrt v
      let φ : ℝ → ℝ := fun t ↦ f (x + t * Δ) - f x - t * Δ * u
      have hφ_der (t : ℝ) : HasDerivAt φ (Δ * (deriv f (x + t * Δ) - u)) t := by
        have hd1 : HasDerivAt (fun s ↦ f (x + s * Δ)) (deriv f (x + t * Δ) * Δ) t := by
          have hl : HasDerivAt (fun s ↦ x + s * Δ) Δ t := by
            simpa using ((hasDerivAt_id t).mul_const Δ).const_add x
          exact (hf.differentiable (x + t * Δ)).hasDerivAt.comp t hl
        have hd2 : HasDerivAt (fun s ↦ s * Δ * u) (Δ * u) t := by
          simpa using ((hasDerivAt_id t).mul_const Δ).mul_const u
        convert (hd1.sub_const (f x)).sub hd2 using 1; ring
      have hmono_df : Monotone (deriv f) := monotone_of_deriv_nonneg hf.differentiable_deriv
        fun y ↦ (hf.deriv2_pos y).le
      have hlip_df : ∀ a b, |deriv f a - deriv f b| ≤ |a - b| :=
        lipschitz_of_abs_deriv_le' hf.differentiable_deriv fun y ↦
          abs_le.mpr ⟨by linarith [hf.deriv2_pos y], hf.deriv2_le_one le_rfl y⟩
      have hpt (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
          0 ≤ Δ * (deriv f (x + t * Δ) - u) ∧ Δ * (deriv f (x + t * Δ) - u) ≤ t * Δ ^ 2 := by
        have h1 : 0 ≤ Δ * (deriv f (x + t * Δ) - u) := by
          rcases le_total 0 Δ with hΔ | hΔ
          · exact mul_nonneg hΔ (sub_nonneg.mpr (hmono_df (by nlinarith [ht.1])))
          · exact mul_nonneg_of_nonpos_of_nonpos hΔ
              (sub_nonpos.mpr (hmono_df (by nlinarith [ht.1])))
        have h2 : Δ * (deriv f (x + t * Δ) - u) ≤ t * Δ ^ 2 := by
          have habs := hlip_df (x + t * Δ) x
          rw [add_sub_cancel_left, abs_mul, abs_of_nonneg ht.1] at habs
          calc Δ * (deriv f (x + t * Δ) - u)
              ≤ |Δ| * |deriv f (x + t * Δ) - u| := by
                rw [← abs_mul]; exact le_abs_self _
            _ ≤ |Δ| * (t * |Δ|) := mul_le_mul_of_nonneg_left habs (abs_nonneg Δ)
            _ = t * Δ ^ 2 := by rw [← sq_abs]; ring
        exact ⟨h1, h2⟩
      have hcont : ContinuousOn (fun t ↦ Δ * (deriv f (x + t * Δ) - u)) (Set.uIcc 0 1) :=
        (continuous_const.mul ((hf.differentiable_deriv.continuous.comp
          (by fun_prop)).sub continuous_const)).continuousOn
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t _ ↦ hφ_der t) hcont.intervalIntegrable
      have hφ10 : φ 1 - φ 0 = ψ z := by simp [φ, ψ, Δ, add_assoc]
      rw [hφ10] at hftc
      have hlo : 0 ≤ ∫ t in (0 : ℝ)..1, Δ * (deriv f (x + t * Δ) - u) := by
        have h := intervalIntegral.integral_mono_on (μ := volume) zero_le_one
          (intervalIntegrable_const (μ := volume))
          hcont.intervalIntegrable (fun t ht ↦ (hpt t ht).1)
        simpa using h
      have hhi : ∫ t in (0 : ℝ)..1, Δ * (deriv f (x + t * Δ) - u) ≤ Δ ^ 2 / 2 := by
        have h := intervalIntegral.integral_mono_on (μ := volume) zero_le_one
          hcont.intervalIntegrable
          ((by fun_prop : Continuous fun t : ℝ ↦ t * Δ ^ 2).continuousOn.intervalIntegrable
            (μ := volume))
          (fun t ht ↦ (hpt t ht).2)
        rw [intervalIntegral.integral_mul_const, integral_id, one_pow, zero_pow two_ne_zero,
          sub_zero] at h
        linarith
      exact ⟨hftc ▸ hlo, hftc ▸ hhi⟩
    have hψ_ub (z : ℝ) : ψ z ≤ v ^ 2 + v * z ^ 2 ∧ ψ z ≤ v * (1 + z ^ 2) := by
      have hu : |α * u| ≤ 1 := by
        rw [abs_mul, abs_of_nonneg hα0]
        calc α * |u| ≤ 1 * 1 := mul_le_mul hα1 (hf.abs_deriv_le x) (abs_nonneg u) zero_le_one
          _ = 1 := one_mul 1
      have hsq : (α * v * u + z * Real.sqrt v) ^ 2 ≤ 2 * (v ^ 2 + v * z ^ 2) := by
        have h1 : (α * v * u + z * Real.sqrt v) ^ 2 ≤
            2 * ((α * v * u) ^ 2 + (z * Real.sqrt v) ^ 2) := by
          nlinarith [sq_nonneg (α * v * u - z * Real.sqrt v)]
        have h2 : (α * v * u) ^ 2 ≤ v ^ 2 := by
          rw [show α * v * u = (α * u) * v by ring, mul_pow]
          exact mul_le_of_le_one_left (sq_nonneg v) ((sq_le_one_iff_abs_le_one _).mpr hu)
        have h3 : (z * Real.sqrt v) ^ 2 = v * z ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hv0]; ring
        linarith
      have hle1 : ψ z ≤ v ^ 2 + v * z ^ 2 := (hψ_bounds z).2.trans (by linarith)
      have hv_le1 : v ≤ 1 := by linarith
      have hle2 : ψ z ≤ v * (1 + z ^ 2) := hle1.trans (by nlinarith)
      exact ⟨hle1, hle2⟩
    have hIpos : 0 < ∫ z : ℝ, Real.exp (α * ψ z) ∂gaussianReal 0 1 :=
      integral_exp_pos_of_integrable (integrable_exp_shift_stepOp hf.lip)
    have hlog : Real.log (∫ z : ℝ, Real.exp (α * ψ z) ∂gaussianReal 0 1) ≤
        (∫ z : ℝ, Real.exp (α * ψ z) ∂gaussianReal 0 1) - 1 :=
      Real.log_le_sub_one_of_pos hIpos
    have hexp_pt (z : ℝ) : Real.exp (α * ψ z) - 1 - α * ψ z ≤
        (1 / 2 : ℝ) * α ^ 2 * v ^ 2 * Real.exp (1 / 16) *
          ((1 + z ^ 2) ^ 2 * Real.exp (z ^ 2 / 4)) := by
      have hαψ : 0 ≤ α * ψ z := mul_nonneg hα0 (hψ_bounds z).1
      have h1 := exp_sub_one_sub_le_half_sq_mul_exp hαψ
      have hsq : ψ z ^ 2 ≤ v ^ 2 * (1 + z ^ 2) ^ 2 := by
        have h := pow_le_pow_left₀ (hψ_bounds z).1 (hψ_ub z).2 2
        rwa [mul_pow] at h
      have hexp_bd : α * ψ z ≤ 1 / 16 + z ^ 2 / 4 := by
        have hle : α * ψ z ≤ v ^ 2 + v * z ^ 2 :=
          (mul_le_of_le_one_left (hψ_bounds z).1 hα1).trans (hψ_ub z).1
        nlinarith [sq_nonneg z]
      calc Real.exp (α * ψ z) - 1 - α * ψ z
          ≤ ((α * ψ z) ^ 2 / 2) * Real.exp (α * ψ z) := h1
        _ ≤ (α ^ 2 * (v ^ 2 * (1 + z ^ 2) ^ 2) / 2) *
              Real.exp (1 / 16 + z ^ 2 / 4) := by
            rw [mul_pow]
            exact mul_le_mul (div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left hsq (sq_nonneg α)) two_pos.le)
              (Real.exp_le_exp.mpr hexp_bd) (Real.exp_pos _).le (by positivity)
        _ = (1 / 2 : ℝ) * α ^ 2 * v ^ 2 * Real.exp (1 / 16) *
              ((1 + z ^ 2) ^ 2 * Real.exp (z ^ 2 / 4)) := by
            rw [Real.exp_add]; ring
    have hint_expψ : Integrable (fun z : ℝ ↦ Real.exp (α * ψ z)) (gaussianReal 0 1) :=
      integrable_exp_shift_stepOp hf.lip
    have hint_ψ : Integrable (fun z : ℝ ↦ α * ψ z) (gaussianReal 0 1) :=
      (integrable_shift_stepOp hf.lip).const_mul α
    have hint_sub1 : Integrable (fun z : ℝ ↦ Real.exp (α * ψ z) - 1) (gaussianReal 0 1) :=
      hint_expψ.sub (integrable_const 1)
    have hint_diff : Integrable (fun z : ℝ ↦ Real.exp (α * ψ z) - 1 - α * ψ z)
        (gaussianReal 0 1) := hint_sub1.sub hint_ψ
    have hmono := integral_mono hint_diff
      (integrable_one_add_sq_sq_exp_quarter_sq.const_mul _) hexp_pt
    rw [integral_sub hint_sub1 hint_ψ, integral_sub hint_expψ (integrable_const 1),
      integral_const, probReal_univ, one_smul, integral_const_mul, integral_const_mul] at hmono
    have hdiv : α⁻¹ * ((∫ z : ℝ, Real.exp (α * ψ z) ∂gaussianReal 0 1) - 1) -
          ∫ z : ℝ, ψ z ∂gaussianReal 0 1 ≤
        (1 / 2 : ℝ) * α * v ^ 2 * Real.exp (1 / 16) *
          ∫ z : ℝ, (1 + z ^ 2) ^ 2 * Real.exp (z ^ 2 / 4) ∂gaussianReal 0 1 := by
      have hm := mul_le_mul_of_nonneg_left hmono (inv_nonneg.mpr hα0)
      have hl : α⁻¹ * ((∫ z : ℝ, Real.exp (α * ψ z) ∂gaussianReal 0 1) - 1 -
          α * ∫ z : ℝ, ψ z ∂gaussianReal 0 1) =
          α⁻¹ * ((∫ z : ℝ, Real.exp (α * ψ z) ∂gaussianReal 0 1) - 1) -
            ∫ z : ℝ, ψ z ∂gaussianReal 0 1 := by
        rw [mul_sub, ← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]
      have hr : α⁻¹ * ((1 / 2 : ℝ) * α ^ 2 * v ^ 2 * Real.exp (1 / 16) *
          ∫ z : ℝ, (1 + z ^ 2) ^ 2 * Real.exp (z ^ 2 / 4) ∂gaussianReal 0 1) =
          (1 / 2 : ℝ) * α * v ^ 2 * Real.exp (1 / 16) *
            ∫ z : ℝ, (1 + z ^ 2) ^ 2 * Real.exp (z ^ 2 / 4) ∂gaussianReal 0 1 := by
        field_simp [hpos.ne']
      rwa [hl, hr] at hm
    have hα_bd : (1 / 2 : ℝ) * α * v ^ 2 * Real.exp (1 / 16) *
          ∫ z : ℝ, (1 + z ^ 2) ^ 2 * Real.exp (z ^ 2 / 4) ∂gaussianReal 0 1 ≤
        parisiCMUpperConst * v ^ 2 := by
      have hi_nn : 0 ≤ ∫ z : ℝ, (1 + z ^ 2) ^ 2 * Real.exp (z ^ 2 / 4) ∂gaussianReal 0 1 :=
        integral_nonneg fun z ↦ by positivity
      dsimp only [parisiCMUpperConst]
      calc (1 / 2 : ℝ) * α * v ^ 2 * Real.exp (1 / 16) *
            ∫ z : ℝ, (1 + z ^ 2) ^ 2 * Real.exp (z ^ 2 / 4) ∂gaussianReal 0 1
          ≤ (1 / 2 : ℝ) * 1 * v ^ 2 * Real.exp (1 / 16) *
              ∫ z : ℝ, (1 + z ^ 2) ^ 2 * Real.exp (z ^ 2 / 4) ∂gaussianReal 0 1 := by gcongr
        _ = ((1 / 2 : ℝ) * Real.exp (1 / 16) *
              ∫ z : ℝ, (1 + z ^ 2) ^ 2 * Real.exp (z ^ 2 / 4) ∂gaussianReal 0 1) * v ^ 2 := by
            ring
    have hlog_div : α⁻¹ * Real.log (∫ z : ℝ, Real.exp (α * ψ z) ∂gaussianReal 0 1) ≤
        α⁻¹ * ((∫ z : ℝ, Real.exp (α * ψ z) ∂gaussianReal 0 1) - 1) :=
      mul_le_mul_of_nonneg_left hlog (inv_nonneg.mpr hα0)
    linarith
  · have hα0' : α = 0 := le_antisymm (not_lt.mp hpos) hα0
    subst hα0'
    simp only [parisiStepOp_zero_left, zero_mul, mul_zero, add_zero, sub_zero, sub_self]
    exact mul_nonneg hCnn (sq_nonneg v)

end CameronMartinStepBounds

section HessianLowerBound

private noncomputable def gibbsWeight (α v : ℝ) (f : ℝ → ℝ) (x z : ℝ) : ℝ :=
  Real.exp (α * f (x + z * Real.sqrt v))

private lemma gibbsWeight_pos (α v : ℝ) (f : ℝ → ℝ) (x z : ℝ) :
    0 < gibbsWeight α v f x z :=
  Real.exp_pos _

private lemma integrable_mul_gibbsWeight {α v : ℝ} (_hv : 0 ≤ v) {f : ℝ → ℝ}
    (hf : ∀ a b, |f a - f b| ≤ |a - b|) (x : ℝ) :
    Integrable (fun z : ℝ ↦ z * gibbsWeight α v f x z) (gaussianReal 0 1) ∧
    Integrable (fun z : ℝ ↦ z ^ 2 * gibbsWeight α v f x z) (gaussianReal 0 1) := by
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun t ↦
    Metric.continuousAt_iff.mpr fun ε hε ↦ ⟨ε, hε, fun s hs ↦
      (hf s t).trans_lt (by simpa [Real.dist_eq] using hs)⟩
  have hbd (z : ℝ) : gibbsWeight α v f x z ≤
      Real.exp (|α| * |f x|) * Real.exp ((|α| * Real.sqrt v) * |z|) := by
    rw [gibbsWeight, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hlip := hf (x + z * Real.sqrt v) x
    rw [add_sub_cancel_left, abs_mul, abs_of_nonneg (Real.sqrt_nonneg v), mul_comm |z|] at hlip
    have hfx : |f (x + z * Real.sqrt v)| ≤ |f x| + Real.sqrt v * |z| := by
      calc |f (x + z * Real.sqrt v)|
          ≤ |f (x + z * Real.sqrt v) - f x| + |f x| := by
            simpa [sub_add_cancel] using abs_add_le (f (x + z * Real.sqrt v) - f x) (f x)
        _ ≤ |f x| + Real.sqrt v * |z| := by linarith
    calc α * f (x + z * Real.sqrt v)
        ≤ |α| * |f (x + z * Real.sqrt v)| := by rw [← abs_mul]; exact le_abs_self _
      _ ≤ |α| * (|f x| + Real.sqrt v * |z|) := mul_le_mul_of_nonneg_left hfx (abs_nonneg α)
      _ = |α| * |f x| + (|α| * Real.sqrt v) * |z| := by ring
  have h1 : Integrable (fun z : ℝ ↦ z * gibbsWeight α v f x z) (gaussianReal 0 1) := by
    refine ((integrable_abs_mul_exp_abs_gaussianReal (|α| * Real.sqrt v)).const_mul
      (Real.exp (|α| * |f x|))).mono'
      (continuous_id.mul (Real.continuous_exp.comp
        (continuous_const.mul (hc.comp (by fun_prop))))).aestronglyMeasurable
      (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (gibbsWeight_pos α v f x z)]
    calc |z| * gibbsWeight α v f x z
        ≤ |z| * (Real.exp (|α| * |f x|) * Real.exp ((|α| * Real.sqrt v) * |z|)) :=
          mul_le_mul_of_nonneg_left (hbd z) (abs_nonneg z)
      _ = Real.exp (|α| * |f x|) * (|z| * Real.exp ((|α| * Real.sqrt v) * |z|)) := by ring
  have h2 : Integrable (fun z : ℝ ↦ z ^ 2 * gibbsWeight α v f x z) (gaussianReal 0 1) := by
    have hpow2 : Integrable (fun z : ℝ ↦ |z| ^ 2 * Real.exp ((|α| * Real.sqrt v) * |z|))
        (gaussianReal 0 1) := by
      have hexp : Integrable (fun z : ℝ ↦ Real.exp ((|α| * Real.sqrt v + 1) * |z|))
          (gaussianReal 0 1) := integrable_exp_abs_mul_gaussianReal _
      refine (hexp.const_mul 2).mono'
        (((continuous_abs.pow 2).mul (Real.continuous_exp.comp
          (continuous_const.mul continuous_abs)))).aestronglyMeasurable
        (ae_of_all _ fun z ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have hsq : |z| ^ 2 ≤ 2 * Real.exp |z| := by
        have hsum := Real.sum_le_exp_of_nonneg (abs_nonneg z) 3
        have hpoly : 1 + |z| + |z| ^ 2 / 2 =
            ∑ k ∈ Finset.range 3, |z| ^ k / (k.factorial : ℝ) := by
          simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
            pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one,
            Nat.factorial_succ, Nat.cast_mul]
          ring
        linarith [abs_nonneg z, hsum, hpoly]
      calc |z| ^ 2 * Real.exp ((|α| * Real.sqrt v) * |z|)
          ≤ (2 * Real.exp |z|) * Real.exp ((|α| * Real.sqrt v) * |z|) :=
            mul_le_mul_of_nonneg_right hsq (Real.exp_pos _).le
        _ = 2 * Real.exp ((|α| * Real.sqrt v + 1) * |z|) := by
            rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    refine (hpow2.const_mul (Real.exp (|α| * |f x|))).mono'
      ((continuous_id.pow 2).mul (Real.continuous_exp.comp
        (continuous_const.mul (hc.comp (by fun_prop))))).aestronglyMeasurable
      (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg z),
      abs_of_pos (gibbsWeight_pos α v f x z)]
    calc z ^ 2 * gibbsWeight α v f x z
        = |z| ^ 2 * gibbsWeight α v f x z := by rw [sq_abs]
      _ ≤ |z| ^ 2 * (Real.exp (|α| * |f x|) * Real.exp ((|α| * Real.sqrt v) * |z|)) :=
          mul_le_mul_of_nonneg_left (hbd z) (sq_nonneg _)
      _ = Real.exp (|α| * |f x|) * (|z| ^ 2 * Real.exp ((|α| * Real.sqrt v) * |z|)) := by ring
  exact ⟨h1, h2⟩

private lemma gibbs_sq_le_lyapunov {α v : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hv : 0 ≤ v)
    {f : ℝ → ℝ} (hf : ParisiStepReg 0 f) (x : ℝ) :
    ∫ z : ℝ, (x + z * Real.sqrt v) ^ 2 * gibbsWeight α v f x z ∂gaussianReal 0 1 ≤
      ((1 + v) * x ^ 2 + (3 + v) * v) *
        ∫ z : ℝ, gibbsWeight α v f x z ∂gaussianReal 0 1 := by
  let w : ℝ → ℝ := gibbsWeight α v f x
  let Z : ℝ := ∫ z : ℝ, w z ∂gaussianReal 0 1
  have hZ_nn : 0 ≤ Z := integral_nonneg fun z ↦ (gibbsWeight_pos α v f x z).le
  have hhint := integrable_mul_gibbsWeight (α := α) hv hf.lip x
  have hint_w : Integrable w (gaussianReal 0 1) := integrable_exp_stepOp_fn hf.lip α v x
  have hw_diff : Differentiable ℝ w := fun z ↦ by
    have hd : HasDerivAt (fun y ↦ f (x + y * Real.sqrt v))
        (Real.sqrt v * deriv f (x + z * Real.sqrt v)) z := by
      have hl : HasDerivAt (fun y ↦ x + y * Real.sqrt v) (Real.sqrt v) z := by
        simpa using ((hasDerivAt_id z).mul_const (Real.sqrt v)).const_add x
      exact ((hf.differentiable (x + z * Real.sqrt v)).hasDerivAt.comp z hl).congr_deriv (by ring)
    exact (hd.const_mul α).exp.differentiableAt
  have hw_deriv (z : ℝ) : deriv w z = α * Real.sqrt v * deriv f (x + z * Real.sqrt v) * w z := by
    have hd : HasDerivAt (fun y ↦ f (x + y * Real.sqrt v))
        (Real.sqrt v * deriv f (x + z * Real.sqrt v)) z := by
      have hl : HasDerivAt (fun y ↦ x + y * Real.sqrt v) (Real.sqrt v) z := by
        simpa using ((hasDerivAt_id z).mul_const (Real.sqrt v)).const_add x
      exact ((hf.differentiable (x + z * Real.sqrt v)).hasDerivAt.comp z hl).congr_deriv (by ring)
    have hd' : HasDerivAt w (α * Real.sqrt v * deriv f (x + z * Real.sqrt v) * w z) z := by
      dsimp only [w, gibbsWeight]
      exact (hd.const_mul α).exp.congr_deriv (by ring)
    exact hd'.deriv
  have hint_dw : Integrable (deriv w) (gaussianReal 0 1) := by
    rw [show deriv w = fun z ↦ α * Real.sqrt v * deriv f (x + z * Real.sqrt v) * w z from
      funext hw_deriv]
    refine (hint_w.const_mul (α * Real.sqrt v)).mono'
      ((continuous_const.mul (hf.differentiable_deriv.continuous.comp (by fun_prop))).mul
        (Real.continuous_exp.comp (continuous_const.mul
          (hf.differentiable.continuous.comp (by fun_prop))))).aestronglyMeasurable
      (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_nonneg hα0,
      abs_of_nonneg (Real.sqrt_nonneg v), abs_of_pos (gibbsWeight_pos α v f x z)]
    calc α * Real.sqrt v * |deriv f (x + z * Real.sqrt v)| * w z
        ≤ α * Real.sqrt v * 1 * w z :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hf.abs_deriv_le _) (by positivity))
            (gibbsWeight_pos α v f x z).le
      _ = α * Real.sqrt v * w z := by ring
  have hibp1 := TauCeti.Probability.integral_mul_eq_integral_deriv_gaussianReal w hw_diff
    hhint.1 hint_dw
  have hmean_abs : |∫ z : ℝ, z * w z ∂gaussianReal 0 1| ≤ Real.sqrt v * Z := by
    rw [hibp1]
    refine abs_integral_le_integral_abs.trans ?_
    refine (integral_mono hint_dw.abs (hint_w.const_mul (Real.sqrt v)) fun z ↦ ?_).trans_eq
      (integral_const_mul _ _)
    rw [hw_deriv, abs_mul, abs_mul, abs_mul, abs_of_nonneg hα0,
      abs_of_nonneg (Real.sqrt_nonneg v), abs_of_pos (gibbsWeight_pos α v f x z)]
    calc α * Real.sqrt v * |deriv f (x + z * Real.sqrt v)| * w z
        ≤ 1 * Real.sqrt v * 1 * w z :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul (mul_le_mul_of_nonneg_right hα1 (Real.sqrt_nonneg v))
              (hf.abs_deriv_le _) (abs_nonneg _) (by positivity))
            (gibbsWeight_pos α v f x z).le
      _ = Real.sqrt v * w z := by ring
  let φ₂ : ℝ → ℝ := fun z ↦ z * w z
  have hφ₂_diff : Differentiable ℝ φ₂ := differentiable_id.mul hw_diff
  have hφ₂_deriv (z : ℝ) : deriv φ₂ z = w z + z * deriv w z := by
    have hd : HasDerivAt φ₂ (1 * w z + z * deriv w z) z :=
      (hasDerivAt_id z).mul (hw_diff z).hasDerivAt
    simpa [one_mul] using hd.deriv
  have hint_dφ₂ : Integrable (deriv φ₂) (gaussianReal 0 1) := by
    rw [show deriv φ₂ = fun z ↦ w z + z * deriv w z from funext hφ₂_deriv]
    have hint_zdw : Integrable (fun z ↦ z * deriv w z) (gaussianReal 0 1) := by
      rw [show deriv w = fun z ↦ α * Real.sqrt v * deriv f (x + z * Real.sqrt v) * w z from
        funext hw_deriv]
      refine (hhint.1.abs.const_mul (α * Real.sqrt v)).mono'
        (continuous_id.mul ((continuous_const.mul
          (hf.differentiable_deriv.continuous.comp (by fun_prop))).mul
          (Real.continuous_exp.comp (continuous_const.mul
            (hf.differentiable.continuous.comp (by fun_prop)))))).aestronglyMeasurable
        (ae_of_all _ fun z ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg hα0,
        abs_of_nonneg (Real.sqrt_nonneg v), abs_of_pos (gibbsWeight_pos α v f x z)]
      calc |z| * (α * Real.sqrt v * |deriv f (x + z * Real.sqrt v)| * w z)
          ≤ |z| * (α * Real.sqrt v * 1 * w z) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (hf.abs_deriv_le _) (by positivity))
                (gibbsWeight_pos α v f x z).le)
              (abs_nonneg z)
        _ = α * Real.sqrt v * |(z * w z)| := by
            rw [abs_mul, abs_of_pos (gibbsWeight_pos α v f x z)]; ring
    exact hint_w.add hint_zdw
  have hibp2 := TauCeti.Probability.integral_mul_eq_integral_deriv_gaussianReal φ₂ hφ₂_diff
    (hhint.2.congr (ae_of_all _ fun z ↦ by dsimp only [φ₂]; ring)) hint_dφ₂
  have hsq_bd : ∫ z : ℝ, z ^ 2 * w z ∂gaussianReal 0 1 ≤ (2 + v) * Z := by
    have heq2 : (fun z : ℝ ↦ z * φ₂ z) = fun z ↦ z ^ 2 * w z := by ext z; dsimp [φ₂]; ring
    have hrhs : ∫ z : ℝ, deriv φ₂ z ∂gaussianReal 0 1 ≤
        (1 + v / 2) * Z + (1 / 2 : ℝ) * ∫ z : ℝ, z ^ 2 * w z ∂gaussianReal 0 1 := by
      have hint_r : Integrable (fun z : ℝ ↦ (1 + v / 2) * w z + (1 / 2 : ℝ) * (z ^ 2 * w z))
          (gaussianReal 0 1) :=
        (hint_w.const_mul _).add (hhint.2.const_mul _)
      refine (integral_mono hint_dφ₂ hint_r fun z ↦ ?_).trans_eq ?_
      · rw [hφ₂_deriv, hw_deriv]
        have hz_bd : z * (α * Real.sqrt v * deriv f (x + z * Real.sqrt v) * w z) ≤
            (Real.sqrt v * |z|) * w z := by
          have h1 : z * (α * deriv f (x + z * Real.sqrt v)) ≤ |z| := by
            calc z * (α * deriv f (x + z * Real.sqrt v))
                ≤ |z * (α * deriv f (x + z * Real.sqrt v))| := le_abs_self _
              _ = |z| * (α * |deriv f (x + z * Real.sqrt v)|) := by
                  rw [abs_mul, abs_mul, abs_of_nonneg hα0]
              _ ≤ |z| * (1 * 1) :=
                  mul_le_mul_of_nonneg_left
                    (mul_le_mul hα1 (hf.abs_deriv_le _) (abs_nonneg _) zero_le_one)
                    (abs_nonneg z)
              _ = |z| := by ring
          calc z * (α * Real.sqrt v * deriv f (x + z * Real.sqrt v) * w z)
              = Real.sqrt v * (z * (α * deriv f (x + z * Real.sqrt v))) * w z := by ring
            _ ≤ Real.sqrt v * |z| * w z := by gcongr; exact (gibbsWeight_pos α v f x z).le
        have ham : Real.sqrt v * |z| ≤ v / 2 + z ^ 2 / 2 := by
          nlinarith [sq_nonneg (Real.sqrt v - |z|), Real.sq_sqrt hv, sq_abs z]
        have h3 : (Real.sqrt v * |z|) * w z ≤ (v / 2 + z ^ 2 / 2) * w z :=
          mul_le_mul_of_nonneg_right ham (gibbsWeight_pos α v f x z).le
        linarith
      · rw [integral_add (hint_w.const_mul _) (hhint.2.const_mul _),
          integral_const_mul, integral_const_mul]
    rw [heq2] at hibp2
    linarith
  have heq_expand : (fun z : ℝ ↦ (x + z * Real.sqrt v) ^ 2 * w z) =
      fun z ↦ x ^ 2 * w z + (2 * x * Real.sqrt v) * (z * w z) + v * (z ^ 2 * w z) := by
    ext z
    calc (x + z * Real.sqrt v) ^ 2 * w z
        = (x ^ 2 + 2 * x * Real.sqrt v * z + z ^ 2 * (Real.sqrt v) ^ 2) * w z := by ring
      _ = x ^ 2 * w z + (2 * x * Real.sqrt v) * (z * w z) + v * (z ^ 2 * w z) := by
          rw [Real.sq_sqrt hv]; ring
  have hsum_w : Integrable (fun z : ℝ ↦ x ^ 2 * w z + (2 * x * Real.sqrt v) * (z * w z))
      (gaussianReal 0 1) :=
    (hint_w.const_mul _).add (hhint.1.const_mul _)
  rw [heq_expand, integral_add hsum_w (hhint.2.const_mul _),
    integral_add (hint_w.const_mul _) (hhint.1.const_mul _),
    integral_const_mul, integral_const_mul, integral_const_mul]
  have hmid : (2 * x * Real.sqrt v) * ∫ z : ℝ, z * w z ∂gaussianReal 0 1 ≤
      (2 * |x| * v) * Z := by
    have h1 : (2 * x * Real.sqrt v) * ∫ z : ℝ, z * w z ∂gaussianReal 0 1 ≤
        |2 * x * Real.sqrt v| * |∫ z : ℝ, z * w z ∂gaussianReal 0 1| := by
      rw [← abs_mul]; exact le_abs_self _
    have h2 : |2 * x * Real.sqrt v| = 2 * |x| * Real.sqrt v := by
      rw [abs_mul, abs_mul, abs_of_pos two_pos, abs_of_nonneg (Real.sqrt_nonneg v)]
    rw [h2] at h1
    calc (2 * x * Real.sqrt v) * ∫ z : ℝ, z * w z ∂gaussianReal 0 1
        ≤ 2 * |x| * Real.sqrt v * (Real.sqrt v * Z) :=
          h1.trans (mul_le_mul_of_nonneg_left hmean_abs (by positivity))
      _ = 2 * |x| * (Real.sqrt v * Real.sqrt v) * Z := by ring
      _ = (2 * |x| * v) * Z := by rw [Real.mul_self_sqrt hv]
  have hxv : 2 * |x| * v ≤ v * x ^ 2 + v := by
    have h1 : 2 * |x| ≤ x ^ 2 + 1 := by nlinarith [sq_nonneg (|x| - 1), sq_abs x]
    nlinarith
  nlinarith

private lemma parisiStepOp_deriv2_ge_gibbs {α v : ℝ} (hα0 : 0 ≤ α) {f : ℝ → ℝ}
    (hf : ParisiStepReg 0 f) (x : ℝ) :
    (∫ z : ℝ, deriv (deriv f) (x + z * Real.sqrt v) * gibbsWeight α v f x z ∂gaussianReal 0 1) /
        (∫ z : ℝ, gibbsWeight α v f x z ∂gaussianReal 0 1) ≤
      deriv (deriv (parisiStepOp α v f)) x := by
  obtain ⟨_, _, _, hc2_pos, hc2_zero⟩ := parisiStepOp_c2 hα0 v hf
  by_cases hpos : 0 < α
  · have hZ_pos : 0 < ∫ z : ℝ, gibbsWeight α v f x z ∂gaussianReal 0 1 :=
      integral_exp_pos_of_integrable (integrable_exp_stepOp_fn hf.lip α v x)
    let Z : ℝ := ∫ z : ℝ, gibbsWeight α v f x z ∂gaussianReal 0 1
    let N1 : ℝ := ∫ z : ℝ, deriv f (x + z * Real.sqrt v) *
      gibbsWeight α v f x z ∂gaussianReal 0 1
    have hder_eq : deriv (parisiStepOp α v f) x = N1 / Z := by
      let Zf : ℝ → ℝ := fun y ↦ ∫ z : ℝ, gibbsWeight α v f y z ∂gaussianReal 0 1
      have hfd1 := hf.differentiable
      have hfd2 := hf.differentiable_deriv
      have hbound_exp (z y : ℝ) (hy : y ∈ Metric.ball x 1) :
          gibbsWeight α v f y z ≤
            Real.exp (α * (|f x| + 1)) * Real.exp (α * Real.sqrt v * |z|) := by
        rw [gibbsWeight, ← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
        have hx' : |y - x| < 1 := by simpa [Real.dist_eq] using hy
        have hfx : f (y + z * Real.sqrt v) ≤ |f x| + 1 + Real.sqrt v * |z| := by
          have h1 := hf.lip (y + z * Real.sqrt v) x
          rw [show (y + z * Real.sqrt v) - x = (y - x) + z * Real.sqrt v by ring] at h1
          have h2 : |(y - x) + z * Real.sqrt v| ≤ 1 + Real.sqrt v * |z| := by
            refine (abs_add_le _ _).trans (add_le_add hx'.le ?_)
            rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg v), mul_comm |z|]
          linarith [le_abs_self (f x), (abs_le.mp (h1.trans h2)).2]
        calc α * f (y + z * Real.sqrt v)
            ≤ α * (|f x| + 1 + Real.sqrt v * |z|) := mul_le_mul_of_nonneg_left hfx hα0
          _ = α * (|f x| + 1) + α * Real.sqrt v * |z| := by ring
      have hZ_der : HasDerivAt Zf (α * N1) x := by
        have hm := hasDerivAt_integral_of_dominated_loc_of_deriv_le
          (s := Metric.ball x 1)
          (F := fun y z ↦ gibbsWeight α v f y z)
          (F' := fun y z ↦ α * deriv f (y + z * Real.sqrt v) * gibbsWeight α v f y z)
          (bound := fun z ↦ α * Real.exp (α * (|f x| + 1)) * Real.exp (α * Real.sqrt v * |z|))
          (Metric.ball_mem_nhds x zero_lt_one)
          (Eventually.of_forall fun y ↦ (Real.continuous_exp.comp
            (continuous_const.mul (hfd1.continuous.comp (by fun_prop)))).aestronglyMeasurable)
          (integrable_exp_stepOp_fn hf.lip α v x)
          ((continuous_const.mul (hfd2.continuous.comp (by fun_prop))).mul
            (Real.continuous_exp.comp
              (continuous_const.mul (hfd1.continuous.comp (by fun_prop))))).aestronglyMeasurable
          (ae_of_all _ fun z y hy ↦ by
            rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hα0,
              abs_of_pos (gibbsWeight_pos α v f y z)]
            calc α * |deriv f (y + z * Real.sqrt v)| * gibbsWeight α v f y z
                ≤ α * 1 * (Real.exp (α * (|f x| + 1)) * Real.exp (α * Real.sqrt v * |z|)) :=
                  mul_le_mul (mul_le_mul_of_nonneg_left (hf.abs_deriv_le _) hα0)
                    (hbound_exp z y hy) (gibbsWeight_pos α v f y z).le (by positivity)
              _ = _ := by ring)
          ((integrable_exp_abs_mul_gaussianReal _).const_mul _)
          (ae_of_all _ fun z y _ ↦ by
            have hd1 : HasDerivAt (fun u ↦ f (u + z * Real.sqrt v))
                (deriv f (y + z * Real.sqrt v)) y := by
              have hd := (hfd1 (y + z * Real.sqrt v)).hasDerivAt.comp y
                ((hasDerivAt_id y).add_const (z * Real.sqrt v))
              simpa [Function.comp_def, mul_one] using hd
            dsimp only [gibbsWeight]
            exact (hd1.const_mul α).exp.congr_deriv (by ring))
        simpa only [N1, mul_assoc, integral_const_mul] using hm.2
      have hst_eq : parisiStepOp α v f = fun y ↦ α⁻¹ * Real.log (Zf y) := by
        ext y; simp [parisiStepOp_def, hpos, parisiLogMoment_def, Zf, gibbsWeight]
      rw [hst_eq]
      have hlog := ((hZ_der.log hZ_pos.ne').const_mul α⁻¹).deriv
      dsimp only [Zf, Z] at hlog ⊢
      rw [hlog]
      field_simp [hpos.ne', hZ_pos.ne']
    have hint_w : Integrable (gibbsWeight α v f x) (gaussianReal 0 1) :=
      integrable_exp_stepOp_fn hf.lip α v x
    have hint_f1 : Integrable (fun z : ℝ ↦ deriv f (x + z * Real.sqrt v) *
        gibbsWeight α v f x z) (gaussianReal 0 1) := by
      refine hint_w.mono' ((hf.differentiable_deriv.continuous.comp (by fun_prop)).mul
        (Real.continuous_exp.comp (continuous_const.mul
          (hf.differentiable.continuous.comp (by fun_prop))))).aestronglyMeasurable
        (ae_of_all _ fun z ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (gibbsWeight_pos α v f x z)]
      exact mul_le_of_le_one_left (gibbsWeight_pos α v f x z).le (hf.abs_deriv_le _)
    have hint_f1sq : Integrable (fun z : ℝ ↦ (deriv f (x + z * Real.sqrt v)) ^ 2 *
        gibbsWeight α v f x z) (gaussianReal 0 1) := by
      refine hint_w.mono' (((hf.differentiable_deriv.continuous.comp (by fun_prop)).pow 2).mul
        (Real.continuous_exp.comp (continuous_const.mul
          (hf.differentiable.continuous.comp (by fun_prop))))).aestronglyMeasurable
        (ae_of_all _ fun z ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _),
        abs_of_pos (gibbsWeight_pos α v f x z)]
      exact mul_le_of_le_one_left (gibbsWeight_pos α v f x z).le
        ((sq_le_one_iff_abs_le_one _).mpr (hf.abs_deriv_le _))
    have hint_f2 : Integrable (fun z : ℝ ↦ deriv (deriv f) (x + z * Real.sqrt v) *
        gibbsWeight α v f x z) (gaussianReal 0 1) := by
      refine hint_w.mono' ((hf.continuous_deriv2.comp (by fun_prop)).mul
        (Real.continuous_exp.comp (continuous_const.mul
          (hf.differentiable.continuous.comp (by fun_prop))))).aestronglyMeasurable
        (ae_of_all _ fun z ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (gibbsWeight_pos α v f x z)]
      exact mul_le_of_le_one_left (gibbsWeight_pos α v f x z).le
        (abs_le.mpr ⟨by linarith [hf.deriv2_pos (x + z * Real.sqrt v)],
          hf.deriv2_le_one le_rfl (x + z * Real.sqrt v)⟩)
    have hvar : 0 ≤ (∫ z : ℝ, (deriv f (x + z * Real.sqrt v) - N1 / Z) ^ 2 *
        gibbsWeight α v f x z ∂gaussianReal 0 1) :=
      integral_nonneg fun z ↦ mul_nonneg (sq_nonneg _) (gibbsWeight_pos α v f x z).le
    have hexp_var : (∫ z : ℝ, (deriv f (x + z * Real.sqrt v) - N1 / Z) ^ 2 *
          gibbsWeight α v f x z ∂gaussianReal 0 1) =
        (∫ z : ℝ, (deriv f (x + z * Real.sqrt v)) ^ 2 *
            gibbsWeight α v f x z ∂gaussianReal 0 1) - N1 ^ 2 / Z := by
      have hsq : (fun z : ℝ ↦ (deriv f (x + z * Real.sqrt v) - N1 / Z) ^ 2 *
            gibbsWeight α v f x z) =
          fun z ↦ (deriv f (x + z * Real.sqrt v)) ^ 2 * gibbsWeight α v f x z -
            2 * (N1 / Z) * (deriv f (x + z * Real.sqrt v) * gibbsWeight α v f x z) +
            (N1 / Z) ^ 2 * gibbsWeight α v f x z := by ext z; ring
      have hint_sub : Integrable (fun z : ℝ ↦ (deriv f (x + z * Real.sqrt v)) ^ 2 *
          gibbsWeight α v f x z - 2 * (N1 / Z) * (deriv f (x + z * Real.sqrt v) *
          gibbsWeight α v f x z)) (gaussianReal 0 1) :=
        hint_f1sq.sub (hint_f1.const_mul _)
      rw [hsq, integral_add hint_sub (hint_w.const_mul _),
        integral_sub hint_f1sq (hint_f1.const_mul _), integral_const_mul, integral_const_mul]
      set S := ∫ z : ℝ, (deriv f (x + z * Real.sqrt v)) ^ 2 *
        gibbsWeight α v f x z ∂gaussianReal 0 1
      change S - 2 * (N1 / Z) * N1 + (N1 / Z) ^ 2 * Z = S - N1 ^ 2 / Z
      field_simp [hZ_pos.ne']; ring
    have hge_var : (N1 / Z) ^ 2 ≤
        (∫ z : ℝ, (deriv f (x + z * Real.sqrt v)) ^ 2 *
          gibbsWeight α v f x z ∂gaussianReal 0 1) / Z := by
      rw [le_div_iff₀ hZ_pos]
      have h1 : N1 ^ 2 / Z ≤ ∫ z : ℝ, (deriv f (x + z * Real.sqrt v)) ^ 2 *
          gibbsWeight α v f x z ∂gaussianReal 0 1 := by linarith [hvar, hexp_var]
      calc (N1 / Z) ^ 2 * Z = N1 ^ 2 / Z := by field_simp [hZ_pos.ne']
        _ ≤ _ := h1
    have hsplit_num :
        (∫ z : ℝ, (deriv (deriv f) (x + z * Real.sqrt v) +
            α * (deriv f (x + z * Real.sqrt v)) ^ 2) *
          gibbsWeight α v f x z ∂gaussianReal 0 1) =
        (∫ z : ℝ, deriv (deriv f) (x + z * Real.sqrt v) *
            gibbsWeight α v f x z ∂gaussianReal 0 1) +
          α * ∫ z : ℝ, (deriv f (x + z * Real.sqrt v)) ^ 2 *
            gibbsWeight α v f x z ∂gaussianReal 0 1 := by
      have hadd : (fun z : ℝ ↦ (deriv (deriv f) (x + z * Real.sqrt v) +
            α * (deriv f (x + z * Real.sqrt v)) ^ 2) * gibbsWeight α v f x z) =
          fun z ↦ deriv (deriv f) (x + z * Real.sqrt v) * gibbsWeight α v f x z +
            α * ((deriv f (x + z * Real.sqrt v)) ^ 2 * gibbsWeight α v f x z) := by
        ext z; ring
      rw [hadd, integral_add hint_f2 (hint_f1sq.const_mul α), integral_const_mul]
    have hpde := hc2_pos x hpos
    rw [hder_eq] at hpde
    have hpde' : deriv (deriv (parisiStepOp α v f)) x + α * (N1 / Z) ^ 2 =
        ((∫ z : ℝ, deriv (deriv f) (x + z * Real.sqrt v) *
            gibbsWeight α v f x z ∂gaussianReal 0 1) +
          α * ∫ z : ℝ, (deriv f (x + z * Real.sqrt v)) ^ 2 *
            gibbsWeight α v f x z ∂gaussianReal 0 1) / Z := by
      rw [← hsplit_num]; exact hpde
    rw [add_div, mul_div_assoc] at hpde'
    nlinarith [hα0, hge_var]
  · have hα0' : α = 0 := le_antisymm (not_lt.mp hpos) hα0
    rw [hc2_zero x hα0']
    simp [gibbsWeight, hα0']

/-- Uniform positive lower bound on the second derivative of the dyadic Parisi PDE solution. -/
noncomputable def parisiHessianLower (β : ℕ → ℝ) (x : ℝ) : ℝ :=
  1 / (2 * (Real.cosh (Real.sqrt (2 * Real.exp (pSpinCovDeriv β 1) *
    (x ^ 2 + (3 + pSpinCovDeriv β 1) * pSpinCovDeriv β 1 + 1)))) ^ 2)

lemma parisiHessianLower_pos (β : ℕ → ℝ) (x : ℝ) : 0 < parisiHessianLower β x := by
  dsimp only [parisiHessianLower]
  positivity

lemma parisiHessianLower_antitoneOn_abs (β : ℕ → ℝ) {x R : ℝ} (hx : |x| ≤ R) :
    parisiHessianLower β R ≤ parisiHessianLower β x := by
  dsimp only [parisiHessianLower]
  have hsq : x ^ 2 ≤ R ^ 2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg x) hx 2
  have harg : Real.sqrt (2 * Real.exp (pSpinCovDeriv β 1) *
        (x ^ 2 + (3 + pSpinCovDeriv β 1) * pSpinCovDeriv β 1 + 1)) ≤
      Real.sqrt (2 * Real.exp (pSpinCovDeriv β 1) *
        (R ^ 2 + (3 + pSpinCovDeriv β 1) * pSpinCovDeriv β 1 + 1)) := by
    gcongr
  have hcosh : Real.cosh (Real.sqrt (2 * Real.exp (pSpinCovDeriv β 1) *
        (x ^ 2 + (3 + pSpinCovDeriv β 1) * pSpinCovDeriv β 1 + 1))) ≤
      Real.cosh (Real.sqrt (2 * Real.exp (pSpinCovDeriv β 1) *
        (R ^ 2 + (3 + pSpinCovDeriv β 1) * pSpinCovDeriv β 1 + 1))) :=
    Real.cosh_le_cosh.mpr (by rw [abs_of_nonneg (Real.sqrt_nonneg _),
      abs_of_nonneg (Real.sqrt_nonneg _)]; exact harg)
  gcongr

private lemma inv_cosh_sq_ge_quadratic (K y : ℝ) (hK : 0 < K) :
    (1 / (Real.cosh K) ^ 2) * (1 - y ^ 2 / K ^ 2) ≤ 1 / (Real.cosh y) ^ 2 := by
  by_cases hy : |y| ≤ K
  · have hcosh : Real.cosh y ≤ Real.cosh K := by
      rw [← Real.cosh_abs y]
      exact Real.cosh_le_cosh.mpr (by simpa [abs_abs, abs_of_pos hK] using hy)
    have hinv : 1 / (Real.cosh K) ^ 2 ≤ 1 / (Real.cosh y) ^ 2 := by
      gcongr
    have hfac : (1 / (Real.cosh K) ^ 2) * (1 - y ^ 2 / K ^ 2) ≤ 1 / (Real.cosh K) ^ 2 :=
      mul_le_of_le_one_right (by positivity) (by nlinarith [div_nonneg (sq_nonneg y) (sq_nonneg K)])
    exact hfac.trans hinv
  · have hle0 : 1 - y ^ 2 / K ^ 2 ≤ 0 := by
      have hKlt : K < |y| := not_le.mp hy
      have hsq : K ^ 2 < y ^ 2 := by
        simpa [sq_abs] using pow_lt_pow_left₀ hKlt hK.le two_ne_zero
      rw [sub_nonpos, le_div_iff₀ (sq_pos_of_ne_zero hK.ne')]
      linarith
    exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) hle0).trans (by positivity)

lemma parisiStepReg_dyadicBackward (ζ : ParisiMeasure) (β : ℕ → ℝ) (n m : ℕ) :
    ParisiStepReg 0 (parisiDyadicBackward β ζ n m) := by
  have hinv : ∀ k : ℕ,
      ParisiStepReg (parisiCDF ζ (((2 ^ n - k : ℕ) : ℝ) / (2 : ℝ) ^ n))
        (parisiDyadicBackward β ζ n k) := by
    intro k
    induction k with
    | zero =>
      have h1 : (((2 ^ n - 0 : ℕ) : ℝ) / (2 : ℝ) ^ n) = 1 := by simp
      rw [h1, parisiDyadicBackward_zero]
      exact parisiStepReg_parisiTerminal (parisiCDF_le_one ζ 1)
    | succ k ih =>
      by_cases hk : k < 2 ^ n
      · simp only [parisiDyadicBackward_succ, hk, ↓reduceIte]
        let r : ℕ := 2 ^ n - 1 - k
        let qR : ℝ := (r : ℝ) / (2 : ℝ) ^ n
        let qNext : ℝ := ((r + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n
        have hr_eq : 2 ^ n - (k + 1) = r := by omega
        have hq_le : qR ≤ ((2 ^ n - k : ℕ) : ℝ) / (2 : ℝ) ^ n := by
          dsimp only [qR]; gcongr; exact_mod_cast (by omega : r ≤ 2 ^ n - k)
        have hreg_prev : ParisiStepReg (parisiCDF ζ qR) (parisiDyadicBackward β ζ n k) :=
          ih.mono_alpha (parisiCDF_mono ζ hq_le)
        have hstep := parisiStepReg_parisiStepOp (parisiCDF_nonneg ζ qR)
          (pSpinCovDeriv β qNext - pSpinCovDeriv β qR) hreg_prev
        rw [hr_eq]; exact hstep
      · have h0a : 2 ^ n - (k + 1) = 0 := by omega
        have h0b : 2 ^ n - k = 0 := by omega
        simp only [parisiDyadicBackward_succ, hk, ↓reduceIte]
        rw [h0b] at ih
        rw [h0a]
        exact ih
  exact (hinv m).mono_alpha (parisiCDF_nonneg ζ _)

lemma parisiDyadicBackward_deriv2_lb {β : ℕ → ℝ} (hβ : IsAdmissiblePSpinWeights β)
    (ζ : ParisiMeasure) (n m : ℕ) (hm : m ≤ 2 ^ n) (x : ℝ) :
    parisiHessianLower β x ≤ deriv (deriv (parisiDyadicBackward β ζ n m)) x := by
  let V : ℕ → ℝ → ℝ := fun j y ↦
    let rem := pSpinCovDeriv β 1 - pSpinCovDeriv β (((2 ^ n - j : ℕ) : ℝ) / (2 : ℝ) ^ n)
    Real.exp rem * (y ^ 2 + (3 + pSpinCovDeriv β 1) * rem)
  let B : ℝ := Real.exp (pSpinCovDeriv β 1) *
    (x ^ 2 + (3 + pSpinCovDeriv β 1) * pSpinCovDeriv β 1 + 1)
  have hB_pos : 0 < B := by
    have h1 : 0 ≤ pSpinCovDeriv β 1 := pSpinCovDeriv_one_nonneg β
    have h2 : 0 < x ^ 2 + (3 + pSpinCovDeriv β 1) * pSpinCovDeriv β 1 + 1 := by positivity
    positivity
  let K : ℝ := Real.sqrt (2 * B)
  have hK_pos : 0 < K := Real.sqrt_pos.mpr (by positivity)
  have hK_sq : K ^ 2 = 2 * B := Real.sq_sqrt (by positivity)
  have hstep : ∀ j ≤ 2 ^ n, ∀ y : ℝ,
      (1 / (Real.cosh K) ^ 2) * (1 - V j y / K ^ 2) ≤
        deriv (deriv (parisiDyadicBackward β ζ n j)) y := by
    intro j hj
    induction j with
    | zero =>
      intro y
      have hV0 : V 0 y = y ^ 2 := by simp [V]
      have hd2 : deriv (deriv parisiTerminal) y = 1 / (Real.cosh y) ^ 2 := by
        have hd1 : deriv parisiTerminal = Real.tanh :=
          funext fun z ↦ (hasDerivAt_parisiTerminal z).deriv
        rw [hd1]
        have hd : HasDerivAt Real.tanh (1 / (Real.cosh y) ^ 2) y := by
          rw [show Real.tanh = fun z ↦ Real.sinh z / Real.cosh z from
            funext Real.tanh_eq_sinh_div_cosh]
          have hch : Real.cosh y * Real.cosh y - Real.sinh y * Real.sinh y = 1 := by
            linarith [Real.cosh_sq_sub_sinh_sq y]
          convert (Real.hasDerivAt_sinh y).div (Real.hasDerivAt_cosh y)
            (Real.cosh_pos y).ne' using 1
          rw [hch]
        exact hd.deriv
      rw [hV0, parisiDyadicBackward_zero, hd2]
      exact inv_cosh_sq_ge_quadratic K y hK_pos
    | succ j ih =>
      intro y
      have hlt : j < 2 ^ n := Nat.lt_of_succ_le hj
      have hih := ih (Nat.le_of_lt hlt)
      simp only [parisiDyadicBackward_succ, hlt, ↓reduceIte]
      set r : ℕ := 2 ^ n - 1 - j
      set qR : ℝ := (r : ℝ) / (2 : ℝ) ^ n
      set qNext : ℝ := ((r + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n
      have hqR_nn : 0 ≤ qR := by positivity
      have hqR_next : qR ≤ qNext := by dsimp only [qR, qNext]; gcongr; exact_mod_cast Nat.le_succ r
      have hqNext_le : qNext ≤ 1 := by
        dsimp only [qNext]; rw [div_le_one (by positivity)]
        exact_mod_cast (by omega : r + 1 ≤ 2 ^ n)
      have hv_nn : 0 ≤ pSpinCovDeriv β qNext - pSpinCovDeriv β qR :=
        sub_nonneg.mpr (monotoneOn_pSpinCovDeriv hβ ⟨hqR_nn, hqR_next.trans hqNext_le⟩
          ⟨hqR_nn.trans hqR_next, hqNext_le⟩ hqR_next)
      set α := parisiCDF ζ qR
      set v := pSpinCovDeriv β qNext - pSpinCovDeriv β qR
      set g := parisiDyadicBackward β ζ n j
      have hreg : ParisiStepReg 0 g := parisiStepReg_dyadicBackward ζ β n j
      have hg2_bd : ∀ z, |deriv (deriv g) z| ≤ 1 := fun z ↦
        abs_le.mpr ⟨by linarith [hreg.deriv2_pos z], hreg.deriv2_le_one le_rfl z⟩
      have hZ_pos : 0 < ∫ z : ℝ, gibbsWeight α v g y z ∂gaussianReal 0 1 :=
        integral_exp_pos_of_integrable (integrable_exp_stepOp_fn hreg.lip α v y)
      have hint_w : Integrable (gibbsWeight α v g y) (gaussianReal 0 1) :=
        integrable_exp_stepOp_fn hreg.lip α v y
      have hint_g2 : Integrable (fun z : ℝ ↦ deriv (deriv g) (y + z * Real.sqrt v) *
          gibbsWeight α v g y z) (gaussianReal 0 1) := by
        refine hint_w.mono' ((hreg.continuous_deriv2.comp (by fun_prop)).mul
          (Real.continuous_exp.comp (continuous_const.mul
            (hreg.differentiable.continuous.comp (by fun_prop))))).aestronglyMeasurable
          (ae_of_all _ fun z ↦ ?_)
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (gibbsWeight_pos α v g y z)]
        exact mul_le_of_le_one_left (gibbsWeight_pos α v g y z).le (hg2_bd _)
      have hint_w_sq := (integrable_mul_gibbsWeight (α := α) hv_nn hreg.lip y).2
      have hint_y2 : Integrable (fun z : ℝ ↦ (y + z * Real.sqrt v) ^ 2 *
          gibbsWeight α v g y z) (gaussianReal 0 1) := by
        have heq : (fun z : ℝ ↦ (y + z * Real.sqrt v) ^ 2 * gibbsWeight α v g y z) =
            fun z ↦ y ^ 2 * gibbsWeight α v g y z +
              (2 * y * Real.sqrt v) * (z * gibbsWeight α v g y z) +
              v * (z ^ 2 * gibbsWeight α v g y z) := by
          ext z; rw [add_sq, mul_pow, Real.sq_sqrt hv_nn]; ring
        rw [heq]
        exact ((hint_w.const_mul _).add
          ((integrable_mul_gibbsWeight (α := α) hv_nn hreg.lip y).1.const_mul _)).add
          (hint_w_sq.const_mul _)
      have hr1 : ((2 ^ n - j : ℕ) : ℝ) / (2 : ℝ) ^ n = qNext := by
        dsimp only [qNext]; congr 1; norm_cast; omega
      have hr2 : ((2 ^ n - (j + 1) : ℕ) : ℝ) / (2 : ℝ) ^ n = qR := by
        dsimp only [qR]; congr 1; norm_cast; omega
      set rem_next := pSpinCovDeriv β 1 - pSpinCovDeriv β qNext
      set rem_r := pSpinCovDeriv β 1 - pSpinCovDeriv β qR
      have hrem_next_nn : 0 ≤ rem_next := sub_nonneg.mpr
        (monotoneOn_pSpinCovDeriv hβ ⟨hqR_nn.trans hqR_next, hqNext_le⟩
          ⟨zero_le_one, le_rfl⟩ hqNext_le)
      have hrem_eq : rem_r = v + rem_next := by dsimp only [rem_r, v, rem_next]; ring
      have hv_le1 : v ≤ pSpinCovDeriv β 1 := by
        have h0 : 0 ≤ pSpinCovDeriv β qR := pSpinCovDeriv_nonneg hqR_nn
        have h1 : pSpinCovDeriv β qNext ≤ pSpinCovDeriv β 1 :=
          monotoneOn_pSpinCovDeriv hβ ⟨hqR_nn.trans hqR_next, hqNext_le⟩ ⟨zero_le_one, le_rfl⟩
            hqNext_le
        linarith
      have hV_eq (w : ℝ) : V j w = Real.exp rem_next * (w ^ 2 + (3 + pSpinCovDeriv β 1) *
          rem_next) := by
        dsimp only [V]; rw [hr1]
      have hV1_eq : V (j + 1) y = Real.exp rem_r * (y ^ 2 + (3 + pSpinCovDeriv β 1) *
          rem_r) := by
        dsimp only [V]; rw [hr2]
      have hint_V : Integrable (fun z : ℝ ↦ V j (y + z * Real.sqrt v) *
          gibbsWeight α v g y z) (gaussianReal 0 1) := by
        simp_rw [hV_eq]
        have heq : (fun z : ℝ ↦ Real.exp rem_next *
              ((y + z * Real.sqrt v) ^ 2 + (3 + pSpinCovDeriv β 1) * rem_next) *
              gibbsWeight α v g y z) =
            fun z ↦ Real.exp rem_next * ((y + z * Real.sqrt v) ^ 2 * gibbsWeight α v g y z) +
              (Real.exp rem_next * ((3 + pSpinCovDeriv β 1) * rem_next)) *
                gibbsWeight α v g y z := by ext z; ring
        rw [heq]
        exact (hint_y2.const_mul _).add (hint_w.const_mul _)
      have hV_step : ∫ z : ℝ, V j (y + z * Real.sqrt v) * gibbsWeight α v g y z ∂gaussianReal 0 1 ≤
          V (j + 1) y * ∫ z : ℝ, gibbsWeight α v g y z ∂gaussianReal 0 1 := by
        have hsplit : (∫ z : ℝ, V j (y + z * Real.sqrt v) *
              gibbsWeight α v g y z ∂gaussianReal 0 1) =
            Real.exp rem_next * (∫ z : ℝ, (y + z * Real.sqrt v) ^ 2 *
                gibbsWeight α v g y z ∂gaussianReal 0 1) +
              Real.exp rem_next * ((3 + pSpinCovDeriv β 1) * rem_next) *
                ∫ z : ℝ, gibbsWeight α v g y z ∂gaussianReal 0 1 := by
          have heq : (fun z : ℝ ↦ V j (y + z * Real.sqrt v) * gibbsWeight α v g y z) =
              fun z ↦ Real.exp rem_next * ((y + z * Real.sqrt v) ^ 2 * gibbsWeight α v g y z) +
                (Real.exp rem_next * ((3 + pSpinCovDeriv β 1) * rem_next)) *
                  gibbsWeight α v g y z := by ext z; rw [hV_eq]; ring
          rw [heq, integral_add (hint_y2.const_mul _) (hint_w.const_mul _),
            integral_const_mul, integral_const_mul]
        have hlyap := gibbs_sq_le_lyapunov (parisiCDF_nonneg ζ qR) (parisiCDF_le_one ζ qR)
          hv_nn hreg y
        have hZ_nn := (hZ_pos).le
        set Z := ∫ z : ℝ, gibbsWeight α v g y z ∂gaussianReal 0 1
        have h1 : Real.exp rem_next * (((1 + v) * y ^ 2 + (3 + v) * v) * Z) +
            Real.exp rem_next * ((3 + pSpinCovDeriv β 1) * rem_next) * Z ≤
            Real.exp rem_r * (y ^ 2 + (3 + pSpinCovDeriv β 1) * rem_r) * Z := by
          have h3v : (3 + v) * v ≤ (3 + pSpinCovDeriv β 1) * v := by gcongr
          have hsum_v : (1 + v) * y ^ 2 + (3 + v) * v + (3 + pSpinCovDeriv β 1) * rem_next ≤
              (1 + v) * (y ^ 2 + (3 + pSpinCovDeriv β 1) * rem_r) := by
            have hrem_nn : 0 ≤ (3 + pSpinCovDeriv β 1) * rem_r :=
              mul_nonneg (by linarith [pSpinCovDeriv_one_nonneg β]) (by linarith)
            nlinarith [hrem_eq]
          have hexp_v : 1 + v ≤ Real.exp v := by linarith [Real.add_one_le_exp v]
          have hfac : Real.exp rem_next * (1 + v) ≤ Real.exp rem_r := by
            calc Real.exp rem_next * (1 + v) ≤ Real.exp rem_next * Real.exp v := by gcongr
              _ = Real.exp rem_r := by rw [← Real.exp_add, add_comm, hrem_eq]
          have hnn_sum : 0 ≤ y ^ 2 + (3 + pSpinCovDeriv β 1) * rem_r :=
            add_nonneg (sq_nonneg y)
              (mul_nonneg (by linarith [pSpinCovDeriv_one_nonneg β]) (by linarith))
          calc Real.exp rem_next * (((1 + v) * y ^ 2 + (3 + v) * v) * Z) +
                Real.exp rem_next * ((3 + pSpinCovDeriv β 1) * rem_next) * Z
              = Real.exp rem_next * (((1 + v) * y ^ 2 + (3 + v) * v +
                  (3 + pSpinCovDeriv β 1) * rem_next) * Z) := by ring
            _ ≤ Real.exp rem_next * (((1 + v) * (y ^ 2 + (3 + pSpinCovDeriv β 1) * rem_r)) * Z) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsum_v hZ_nn)
                  (Real.exp_pos _).le
            _ = (Real.exp rem_next * (1 + v)) * (y ^ 2 + (3 + pSpinCovDeriv β 1) * rem_r) * Z := by
                ring
            _ ≤ Real.exp rem_r * (y ^ 2 + (3 + pSpinCovDeriv β 1) * rem_r) * Z :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hfac hnn_sum) hZ_nn
        rw [hsplit, hV1_eq]
        nlinarith [Real.exp_pos rem_next, hlyap, h1]
      have hint_rhs : Integrable (fun z : ℝ ↦ ((1 / (Real.cosh K) ^ 2) *
            (1 - V j (y + z * Real.sqrt v) / K ^ 2)) *
          gibbsWeight α v g y z) (gaussianReal 0 1) := by
        have heq : (fun z : ℝ ↦ ((1 / (Real.cosh K) ^ 2) *
              (1 - V j (y + z * Real.sqrt v) / K ^ 2)) * gibbsWeight α v g y z) =
            fun z ↦ (1 / (Real.cosh K) ^ 2) * gibbsWeight α v g y z -
              ((1 / (Real.cosh K) ^ 2) / K ^ 2) *
                (V j (y + z * Real.sqrt v) * gibbsWeight α v g y z) := by ext z; ring
        rw [heq]
        exact (hint_w.const_mul _).sub (hint_V.const_mul _)
      have hmono := integral_mono hint_rhs hint_g2 fun z ↦
        mul_le_mul_of_nonneg_right (hih (y + z * Real.sqrt v)) (gibbsWeight_pos α v g y z).le
      have hrhs_eq : (∫ z : ℝ, ((1 / (Real.cosh K) ^ 2) *
            (1 - V j (y + z * Real.sqrt v) / K ^ 2)) *
          gibbsWeight α v g y z ∂gaussianReal 0 1) =
          (1 / (Real.cosh K) ^ 2) * (∫ z : ℝ, gibbsWeight α v g y z ∂gaussianReal 0 1) -
            ((1 / (Real.cosh K) ^ 2) / K ^ 2) *
              ∫ z : ℝ, V j (y + z * Real.sqrt v) * gibbsWeight α v g y z ∂gaussianReal 0 1 := by
        have heq : (fun z : ℝ ↦ ((1 / (Real.cosh K) ^ 2) *
              (1 - V j (y + z * Real.sqrt v) / K ^ 2)) * gibbsWeight α v g y z) =
            fun z ↦ (1 / (Real.cosh K) ^ 2) * gibbsWeight α v g y z -
              ((1 / (Real.cosh K) ^ 2) / K ^ 2) *
                (V j (y + z * Real.sqrt v) * gibbsWeight α v g y z) := by ext z; ring
        rw [heq, integral_sub (hint_w.const_mul _) (hint_V.const_mul _),
          integral_const_mul, integral_const_mul]
      rw [hrhs_eq] at hmono
      have hdiv := div_le_div_of_nonneg_right hmono hZ_pos.le
      have hstep_div : ((1 / (Real.cosh K) ^ 2) * (1 - V (j + 1) y / K ^ 2)) ≤
          ((1 / (Real.cosh K) ^ 2) * (∫ z : ℝ, gibbsWeight α v g y z ∂gaussianReal 0 1) -
            ((1 / (Real.cosh K) ^ 2) / K ^ 2) *
              ∫ z : ℝ, V j (y + z * Real.sqrt v) * gibbsWeight α v g y z ∂gaussianReal 0 1) /
            ∫ z : ℝ, gibbsWeight α v g y z ∂gaussianReal 0 1 := by
        rw [le_div_iff₀ hZ_pos]
        have hc_nn : 0 ≤ (1 / (Real.cosh K) ^ 2) / K ^ 2 := by positivity
        have hmul := mul_le_mul_of_nonneg_left hV_step hc_nn
        have hex : (1 / (Real.cosh K) ^ 2) * (1 - V (j + 1) y / K ^ 2) *
              ∫ z : ℝ, gibbsWeight α v g y z ∂gaussianReal 0 1 =
            (1 / (Real.cosh K) ^ 2) * (∫ z : ℝ, gibbsWeight α v g y z ∂gaussianReal 0 1) -
              ((1 / (Real.cosh K) ^ 2) / K ^ 2) *
                (V (j + 1) y * ∫ z : ℝ, gibbsWeight α v g y z ∂gaussianReal 0 1) := by
          field_simp [hK_pos.ne']
        linarith
      exact (hstep_div.trans hdiv).trans
        (parisiStepOp_deriv2_ge_gibbs (parisiCDF_nonneg ζ qR) hreg y)
  have hVm_le_B : V m x ≤ B := by
    have hq_nn : 0 ≤ (((2 ^ n - m : ℕ) : ℝ) / (2 : ℝ) ^ n) := by positivity
    have hq_le : (((2 ^ n - m : ℕ) : ℝ) / (2 : ℝ) ^ n) ≤ 1 := by
      rw [div_le_one (by positivity)]; exact_mod_cast Nat.sub_le (2 ^ n) m
    have hcov_nn : 0 ≤ pSpinCovDeriv β (((2 ^ n - m : ℕ) : ℝ) / (2 : ℝ) ^ n) :=
      pSpinCovDeriv_nonneg hq_nn
    have hcov_le1 : pSpinCovDeriv β (((2 ^ n - m : ℕ) : ℝ) / (2 : ℝ) ^ n) ≤ pSpinCovDeriv β 1 :=
      monotoneOn_pSpinCovDeriv hβ ⟨hq_nn, hq_le⟩ ⟨zero_le_one, le_rfl⟩ hq_le
    set rem := pSpinCovDeriv β 1 - pSpinCovDeriv β (((2 ^ n - m : ℕ) : ℝ) / (2 : ℝ) ^ n)
    have hrem_le : rem ≤ pSpinCovDeriv β 1 := by linarith
    have hexp_le : Real.exp rem ≤ Real.exp (pSpinCovDeriv β 1) := Real.exp_le_exp.mpr hrem_le
    have hsum_le : x ^ 2 + (3 + pSpinCovDeriv β 1) * rem ≤
        x ^ 2 + (3 + pSpinCovDeriv β 1) * pSpinCovDeriv β 1 + 1 := by
      nlinarith [pSpinCovDeriv_one_nonneg β]
    exact mul_le_mul hexp_le hsum_le (add_nonneg (sq_nonneg x)
      (mul_nonneg (by linarith [pSpinCovDeriv_one_nonneg β]) (by linarith)))
      (Real.exp_pos _).le
  have hhalf : 1 / 2 ≤ 1 - V m x / K ^ 2 := by
    have hle : V m x / K ^ 2 ≤ 1 / 2 := by
      rw [hK_sq, div_le_iff₀ (by positivity)]; linarith
    linarith
  have hfin := hstep m hm x
  have hlb : parisiHessianLower β x = (1 / (Real.cosh K) ^ 2) * (1 / 2) := by
    dsimp only [parisiHessianLower, K, B]; rw [mul_assoc 2]; ring
  rw [hlb]
  exact (mul_le_mul_of_nonneg_left hhalf (by positivity)).trans hfin

end HessianLowerBound

end ProbabilityTheory
