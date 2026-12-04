module

public import PaperLib.Statistics.TwoSampleTest.HeteroscedasticT
public import PaperLib.Statistics.LinearModel.StudentTCritical
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.SpecialFunctions.Erf.Basic
import TauCeti.Probability.Distributions.Beta.Basic
import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.Distributions.Gamma.Beta
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.StudentT.Basic
import TauCeti.Probability.Distributions.StudentT.Quantile
import TauCeti.Probability.Quantile

/-!
# Hsu's Stochastic Domination and Student-t Degrees-of-Freedom Monotonicity

This module proves P. L. Hsu's uniform-in-threshold two-sided stochastic domination theorem for the
Behrens--Fisher chi-squared scale mixture (`ProbabilityTheory.behrensFisherMixMeasure`) and Welch's
heteroscedastic two-sample $t$-statistic (`ProbabilityTheory.welchTStatistic`), together with strict
degrees-of-freedom monotonicity of Student-$t$ symmetric tails and critical quantiles and boundary
sharpness of Hsu's bound, all strictly under standard Lean axioms.

## Main declarations

- `ProbabilityTheory.behrensFisherMixMeasure_real_lt_abs_le`,
  `ProbabilityTheory.behrensFisherMixMeasure_real_lt_abs_lt`: mixture convex-combination upper
  bound for two-sided tail probabilities of `behrensFisherMixMeasure ν₁ ν₂ ξ`, strict for
  `ξ ∈ (0, 1)` and `c > 0`.
- `ProbabilityTheory.studentTMeasure_real_lt_abs_anti`,
  `ProbabilityTheory.studentTMeasure_real_lt_abs_strictAnti`: weak and strict anti-monotonicity of
  `ν ↦ (studentTMeasure ν).real {x | c < |x|}` on `(0, ∞)` via the Beta--Gamma scaling identity
  and strict Jensen's inequality applied to `w ↦ Real.erfc (c * √w / √2)`.
- `ProbabilityTheory.studentTCritical_anti_df`,
  `ProbabilityTheory.studentTCritical_strictAnti_df`: weak and strict anti-monotonicity of the
  two-sided critical quantile `ν ↦ studentTCritical α ν` in the degrees of freedom `ν > 0`.
- `ProbabilityTheory.hsu_behrensFisherMixMeasure_le`,
  `ProbabilityTheory.hsu_behrensFisherMixMeasure_lt`: Hsu's uniform-in-`c` stochastic domination
  `(behrensFisherMixMeasure ν₁ ν₂ ξ).real {x | c < |x|} ≤`
  `(studentTMeasure (min ν₁ ν₂)).real {x | c < |x|}`, strict for `ξ ∈ (0, 1)` and `0 < c`.
- `ProbabilityTheory.sSup_behrensFisherMixMeasure_lt_abs_eq`: boundary sharpness showing the
  supremum over `ξ ∈ (0, 1)` equals the `studentTMeasure (min ν₁ ν₂)` tail probability.
- `ProbabilityTheory.behrensFisherMixMeasure_real_lt_abs_studentTCritical_le`,
  `ProbabilityTheory.behrensFisherMixMeasure_real_lt_abs_studentTCritical_lt`,
  `ProbabilityTheory.behrensFisherMixMeasure_real_abs_le_studentTCritical`,
  `ProbabilityTheory.behrensFisherMixMeasure_real_abs_le_studentTCritical_lt`,
  `ProbabilityTheory.hsu_welchTStatistic_tail_le`,
  `ProbabilityTheory.hsu_welchTStatistic_coverage_ge`: uniform coverage and finite-sample Welch
  $t$-statistic domination under `heteroscedasticTwoSampleGaussianMeasure`.
-/

public section

noncomputable section

open Filter MeasureTheory Real Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### Gaussian two-sided tail kernel and strict convexity -/

section TailKernel

private def tailKernel (c w : ℝ) : ℝ :=
  TauCeti.Real.erfc (c * √w / √2)

private lemma tailKernel_pos (c w : ℝ) : 0 < tailKernel c w :=
  TauCeti.Real.erfc_pos _

private lemma tailKernel_nonneg (c w : ℝ) : 0 ≤ tailKernel c w :=
  (tailKernel_pos c w).le

private lemma tailKernel_lt_two (c w : ℝ) : tailKernel c w < 2 :=
  TauCeti.Real.erfc_lt_two _

private lemma continuous_tailKernel (c : ℝ) : Continuous (tailKernel c) :=
  TauCeti.Real.continuous_erfc.comp ((continuous_const.mul continuous_sqrt).div_const _)

private lemma measurable_tailKernel (c : ℝ) : Measurable (tailKernel c) :=
  (continuous_tailKernel c).measurable

private lemma hasDerivAt_tailKernel (c : ℝ) {w : ℝ} (hw : 0 < w) :
    HasDerivAt (tailKernel c)
      (-(c / √(2 * Real.pi)) * ((√w)⁻¹ * Real.exp (-c ^ 2 * w / 2))) w := by
  have hpow : HasDerivAt (fun t : ℝ ↦ t ^ (1 / 2 : ℝ)) ((1 / 2 : ℝ) * w ^ (1 / 2 - 1 : ℝ)) w :=
    (Real.hasStrictDerivAt_rpow_const_of_ne hw.ne' (1 / 2)).hasDerivAt
  have hsqrt : HasDerivAt Real.sqrt ((2 * √w)⁻¹) w := by
    have hpow_eq : HasDerivAt Real.sqrt ((1 / 2 : ℝ) * w ^ (1 / 2 - 1 : ℝ)) w := by
      rwa [show (fun t : ℝ ↦ t ^ (1 / 2 : ℝ)) = Real.sqrt from
        funext fun t ↦ (Real.sqrt_eq_rpow t).symm] at hpow
    refine hpow_eq.congr_deriv ?_
    have hinv : w ^ (1 / 2 - 1 : ℝ) = (√w)⁻¹ := by
      rw [show (1 / 2 - 1 : ℝ) = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg hw.le,
        ← Real.sqrt_eq_rpow]
    rw [hinv]; ring
  have hinner : HasDerivAt (fun t : ℝ ↦ c * √t / √2) (c * (2 * √w)⁻¹ / √2) w :=
    (hsqrt.const_mul c).div_const (√2)
  have herfc := (TauCeti.Real.hasDerivAt_erfc (c * √w / √2)).comp w hinner
  refine herfc.congr_deriv ?_
  have hsq : -((c * √w / √2) ^ 2) = -c ^ 2 * w / 2 := by
    rw [div_pow, mul_pow, Real.sq_sqrt hw.le, Real.sq_sqrt zero_le_two]; ring
  have hpi : √(2 * Real.pi) = √2 * √Real.pi := Real.sqrt_mul zero_le_two Real.pi
  have hs2 : (√2 : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr zero_lt_two
  have hspi : (√Real.pi : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
  have hsw : (√w : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr hw
  rw [hsq, hpi]
  field_simp [hs2, hspi, hsw]

private lemma strictConvexOn_tailKernel {c : ℝ} (hc : 0 < c) :
    StrictConvexOn ℝ (Set.Ici (0 : ℝ)) (tailKernel c) := by
  refine StrictMonoOn.strictConvexOn_of_deriv (convex_Ici (0 : ℝ))
    (continuous_tailKernel c).continuousOn ?_
  rw [interior_Ici]
  intro w₁ hw₁ w₂ hw₂ h12
  have hw₁' : 0 < w₁ := hw₁
  have hw₂' : 0 < w₂ := hw₂
  rw [(hasDerivAt_tailKernel c hw₁').deriv, (hasDerivAt_tailKernel c hw₂').deriv]
  have hconst_pos : 0 < c / √(2 * Real.pi) :=
    div_pos hc (Real.sqrt_pos.mpr (mul_pos zero_lt_two Real.pi_pos))
  have hsw : √w₁ < √w₂ := Real.sqrt_lt_sqrt hw₁'.le h12
  have hinv_lt : (√w₂)⁻¹ < (√w₁)⁻¹ := inv_strictAnti₀ (Real.sqrt_pos.mpr hw₁') hsw
  have hexp_lt : Real.exp (-c ^ 2 * w₂ / 2) < Real.exp (-c ^ 2 * w₁ / 2) := by
    refine Real.exp_lt_exp.mpr ?_
    have hc2 : 0 < c ^ 2 := sq_pos_of_pos hc
    nlinarith
  have hprod_lt :
      (√w₂)⁻¹ * Real.exp (-c ^ 2 * w₂ / 2) < (√w₁)⁻¹ * Real.exp (-c ^ 2 * w₁ / 2) :=
    mul_lt_mul'' hinv_lt hexp_lt (inv_nonneg.mpr (Real.sqrt_nonneg w₂))
      (Real.exp_pos _).le
  have hmul :
      (c / √(2 * Real.pi)) * ((√w₂)⁻¹ * Real.exp (-c ^ 2 * w₂ / 2)) <
        (c / √(2 * Real.pi)) * ((√w₁)⁻¹ * Real.exp (-c ^ 2 * w₁ / 2)) :=
    mul_lt_mul_of_pos_left hprod_lt hconst_pos
  linarith

private lemma convexOn_tailKernel {c : ℝ} (hc : 0 ≤ c) :
    ConvexOn ℝ (Set.Ici (0 : ℝ)) (tailKernel c) := by
  rcases eq_or_lt_of_le hc with rfl | hpos
  · have hconst : tailKernel 0 = fun _ ↦ (1 : ℝ) := by
      funext w; simp [tailKernel, TauCeti.Real.erfc_zero]
    rw [hconst]
    exact convexOn_const (1 : ℝ) (convex_Ici (0 : ℝ))
  · exact (strictConvexOn_tailKernel hpos).convexOn

private lemma gaussianReal_zero_one_real_lt_abs {a : ℝ} (ha : 0 ≤ a) :
    (gaussianReal 0 1).real {z : ℝ | a < |z|} = TauCeti.Real.erfc (a / √2) := by
  have hsplit : {z : ℝ | a < |z|} = Set.Iio (-a) ∪ Set.Ioi a := by
    ext z; simp only [mem_ofPred_eq, lt_abs, mem_union, mem_Iio, mem_Ioi]; constructor
    · rintro (h | h)
      · exact Or.inr h
      · exact Or.inl (by linarith)
    · rintro (h | h)
      · exact Or.inr (by linarith)
      · exact Or.inl h
  have hdisj : Disjoint (Set.Iio (-a)) (Set.Ioi a) :=
    Set.disjoint_left.mpr fun z hz1 hz2 ↦ by linarith [mem_Iio.mp hz1, mem_Ioi.mp hz2]
  have hneg : (gaussianReal 0 1).real (Set.Iio (-a)) = (gaussianReal 0 1).real (Set.Ioi a) := by
    have hmap := congrArg (fun μ : Measure ℝ ↦ μ.real (Set.Ioi a))
      (gaussianReal_map_neg (μ := (0 : ℝ)) (v := (1 : ℝ≥0)))
    rw [neg_zero, map_measureReal_apply (by fun_prop) measurableSet_Ioi] at hmap
    have hpre : (fun x : ℝ ↦ -x) ⁻¹' Set.Ioi a = Set.Iio (-a) := by
      ext z; simp
    rwa [hpre] at hmap
  have hIoi : (gaussianReal 0 1).real (Set.Ioi a) = TauCeti.Real.erfc (a / √2) / 2 := by
    simpa [sub_zero, NNReal.coe_one, mul_one] using
      TauCeti.Probability.measureReal_Ioi_gaussianReal (m := 0) (v := (1 : ℝ≥0)) one_ne_zero a
  rw [hsplit, measureReal_union hdisj measurableSet_Ioi, hneg, hIoi]
  ring

private lemma gaussianReal_zero_one_lt_abs_div_sqrt {c w : ℝ} (hc : 0 ≤ c) (hw : 0 < w) :
    gaussianReal 0 1 {z : ℝ | c < |z / √w|} = ENNReal.ofReal (tailKernel c w) := by
  have hsw : 0 < √w := Real.sqrt_pos.mpr hw
  have hset : {z : ℝ | c < |z / √w|} = {z : ℝ | c * √w < |z|} := by
    ext z
    simp only [mem_ofPred_eq, abs_div, abs_of_pos hsw, lt_div_iff₀ hsw]
  have hr := gaussianReal_zero_one_real_lt_abs (mul_nonneg hc hsw.le)
  dsimp only [tailKernel]
  rw [hset, ← hr, Measure.real_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]

private lemma integrable_tailKernel_comp {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] (c : ℝ) {g : α → ℝ} (hg : Measurable g) :
    Integrable (fun x ↦ tailKernel c (g x)) μ :=
  Integrable.of_bound ((measurable_tailKernel c).comp hg).aestronglyMeasurable 2
    (ae_of_all _ fun _ ↦ by
      rw [Real.norm_of_nonneg (tailKernel_nonneg _ _)]
      exact (tailKernel_lt_two _ _).le)

private lemma behrensFisherMixMeasure_real_lt_abs_eq_integral
    {ν₁ ν₂ ξ c : ℝ} (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂) (hξ : ξ ∈ Set.Icc (0 : ℝ) 1) (hc : 0 ≤ c) :
    (behrensFisherMixMeasure ν₁ ν₂ ξ).real {x : ℝ | c < |x|} =
      ∫ q : ℝ × ℝ, tailKernel c (behrensFisherMixDenom ν₁ ν₂ ξ q)
        ∂((chiSquaredMeasure ν₁).prod (chiSquaredMeasure ν₂)) := by
  have _ := isProbabilityMeasure_chiSquaredMeasure hν₁.le
  have _ := isProbabilityMeasure_chiSquaredMeasure hν₂.le
  let ρ := (chiSquaredMeasure ν₁).prod (chiSquaredMeasure ν₂)
  let s : Set ℝ := {x : ℝ | c < |x|}
  have hs : MeasurableSet s := measurableSet_Ioi.preimage continuous_abs.measurable
  have hf_meas : Measurable (fun p : ℝ × ℝ × ℝ ↦ p.1 / √(behrensFisherMixDenom ν₁ ν₂ ξ p.2)) := by
    fun_prop
  rw [Measure.real_def, behrensFisherMixMeasure_def, Measure.map_apply hf_meas hs,
    Measure.prod_apply_symm (hs.preimage hf_meas)]
  have hae_chi : ∀ᵐ q ∂ρ, 0 < q.1 ∧ 0 < q.2 :=
    (Measure.quasiMeasurePreserving_fst.ae (ae_pos_chiSquaredMeasure hν₁)).and
      (Measure.quasiMeasurePreserving_snd.ae (ae_pos_chiSquaredMeasure hν₂))
  have hslice : (fun q : ℝ × ℝ ↦
      gaussianReal 0 1 ((fun z : ℝ ↦ (z, q)) ⁻¹'
        ((fun p : ℝ × ℝ × ℝ ↦ p.1 / √(behrensFisherMixDenom ν₁ ν₂ ξ p.2)) ⁻¹' s))) =ᵐ[ρ]
      fun q : ℝ × ℝ ↦ ENNReal.ofReal (tailKernel c (behrensFisherMixDenom ν₁ ν₂ ξ q)) := by
    filter_upwards [hae_chi] with q ⟨hq₁, hq₂⟩
    have hd : 0 < behrensFisherMixDenom ν₁ ν₂ ξ q :=
      behrensFisherMixDenom_pos hν₁ hν₂ hξ hq₁ hq₂
    exact gaussianReal_zero_one_lt_abs_div_sqrt hc hd
  rw [lintegral_congr_ae hslice]
  have hint := integrable_tailKernel_comp ρ c (measurable_behrensFisherMixDenom ν₁ ν₂ ξ)
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun q ↦ tailKernel_nonneg _ _),
    ENNReal.toReal_ofReal (integral_nonneg fun q ↦ tailKernel_nonneg _ _)]

private lemma studentTMeasure_real_lt_abs_eq_integral
    {ν c : ℝ} (hν : 0 < ν) (hc : 0 ≤ c) :
    (studentTMeasure ν).real {x : ℝ | c < |x|} =
      ∫ q : ℝ, tailKernel c (q / ν) ∂(chiSquaredMeasure ν) := by
  have _ := isProbabilityMeasure_chiSquaredMeasure hν.le
  let s : Set ℝ := {x : ℝ | c < |x|}
  have hs : MeasurableSet s := measurableSet_Ioi.preimage continuous_abs.measurable
  have hf_meas : Measurable (fun p : ℝ × ℝ ↦ p.1 / √(p.2 / ν)) := by fun_prop
  rw [← map_div_sqrt_chiSquaredMeasure hν, Measure.real_def, Measure.map_apply hf_meas hs,
    Measure.prod_apply_symm (hs.preimage hf_meas)]
  have hslice : (fun q : ℝ ↦
      gaussianReal 0 1 ((fun z : ℝ ↦ (z, q)) ⁻¹'
        ((fun p : ℝ × ℝ ↦ p.1 / √(p.2 / ν)) ⁻¹' s))) =ᵐ[chiSquaredMeasure ν]
      fun q : ℝ ↦ ENNReal.ofReal (tailKernel c (q / ν)) := by
    filter_upwards [ae_pos_chiSquaredMeasure hν] with q hq
    exact gaussianReal_zero_one_lt_abs_div_sqrt hc (div_pos hq hν)
  rw [lintegral_congr_ae hslice]
  have hint := integrable_tailKernel_comp (chiSquaredMeasure ν) c (by fun_prop : Measurable (· / ν))
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun q ↦ tailKernel_nonneg _ _),
    ENNReal.toReal_ofReal (integral_nonneg fun q ↦ tailKernel_nonneg _ _)]

end TailKernel

/-! ### Convex combination bound for Behrens--Fisher mixtures -/

section MixtureConvexity

/-- Mixture convex-combination upper bound for the symmetric two-sided tail of the Behrens--Fisher
scale mixture: for `0 < ν₁`, `0 < ν₂`, `ξ ∈ [0, 1]`, and `0 ≤ c`,
`(behrensFisherMixMeasure ν₁ ν₂ ξ).real {x | c < |x|}` is bounded above by
`ξ * (studentTMeasure ν₁).real {x | c < |x|} + (1 - ξ) * (studentTMeasure ν₂).real {x | c < |x|}`.
-/
theorem behrensFisherMixMeasure_real_lt_abs_le {ν₁ ν₂ ξ c : ℝ}
    (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂) (hξ : ξ ∈ Set.Icc (0 : ℝ) 1) (hc : 0 ≤ c) :
    (behrensFisherMixMeasure ν₁ ν₂ ξ).real {x : ℝ | c < |x|} ≤
      ξ * (studentTMeasure ν₁).real {x : ℝ | c < |x|} +
        (1 - ξ) * (studentTMeasure ν₂).real {x : ℝ | c < |x|} := by
  have _ := isProbabilityMeasure_chiSquaredMeasure hν₁.le
  have _ := isProbabilityMeasure_chiSquaredMeasure hν₂.le
  let ρ := (chiSquaredMeasure ν₁).prod (chiSquaredMeasure ν₂)
  rw [behrensFisherMixMeasure_real_lt_abs_eq_integral hν₁ hν₂ hξ hc,
    studentTMeasure_real_lt_abs_eq_integral hν₁ hc,
    studentTMeasure_real_lt_abs_eq_integral hν₂ hc]
  have hint_mix := integrable_tailKernel_comp ρ c (measurable_behrensFisherMixDenom ν₁ ν₂ ξ)
  have hint1 := integrable_tailKernel_comp (chiSquaredMeasure ν₁) c
    (by fun_prop : Measurable (· / ν₁))
  have hint2 := integrable_tailKernel_comp (chiSquaredMeasure ν₂) c
    (by fun_prop : Measurable (· / ν₂))
  have hint1p : Integrable (fun q : ℝ × ℝ ↦ ξ * tailKernel c (q.1 / ν₁)) ρ :=
    (hint1.comp_fst (chiSquaredMeasure ν₂)).const_mul ξ
  have hint2p : Integrable (fun q : ℝ × ℝ ↦ (1 - ξ) * tailKernel c (q.2 / ν₂)) ρ :=
    (hint2.comp_snd (chiSquaredMeasure ν₁)).const_mul (1 - ξ)
  have hconv := convexOn_tailKernel hc
  have hae_chi : ∀ᵐ q ∂ρ, 0 < q.1 ∧ 0 < q.2 :=
    (Measure.quasiMeasurePreserving_fst.ae (ae_pos_chiSquaredMeasure hν₁)).and
      (Measure.quasiMeasurePreserving_snd.ae (ae_pos_chiSquaredMeasure hν₂))
  have hmono : ∀ᵐ q ∂ρ,
      tailKernel c (behrensFisherMixDenom ν₁ ν₂ ξ q) ≤
        ξ * tailKernel c (q.1 / ν₁) + (1 - ξ) * tailKernel c (q.2 / ν₂) := by
    filter_upwards [hae_chi] with q ⟨hq₁, hq₂⟩
    simpa only [behrensFisherMixDenom_apply, smul_eq_mul] using
      hconv.2 (show q.1 / ν₁ ∈ Set.Ici (0 : ℝ) from (div_pos hq₁ hν₁).le)
        (show q.2 / ν₂ ∈ Set.Ici (0 : ℝ) from (div_pos hq₂ hν₂).le)
        hξ.1 (sub_nonneg.mpr hξ.2) (by ring)
  have hle : ∫ q : ℝ × ℝ, tailKernel c (behrensFisherMixDenom ν₁ ν₂ ξ q) ∂ρ ≤
      ∫ q : ℝ × ℝ, (ξ * tailKernel c (q.1 / ν₁) + (1 - ξ) * tailKernel c (q.2 / ν₂)) ∂ρ :=
    integral_mono_ae hint_mix (hint1p.add hint2p) hmono
  have hfst : ∫ q : ℝ × ℝ, ξ * tailKernel c (q.1 / ν₁) ∂ρ =
      ξ * ∫ q₁ : ℝ, tailKernel c (q₁ / ν₁) ∂(chiSquaredMeasure ν₁) := by
    rw [integral_const_mul, integral_prod _ (hint1.comp_fst (chiSquaredMeasure ν₂))]
    simp [integral_const]
  have hsnd : ∫ q : ℝ × ℝ, (1 - ξ) * tailKernel c (q.2 / ν₂) ∂ρ =
      (1 - ξ) * ∫ q₂ : ℝ, tailKernel c (q₂ / ν₂) ∂(chiSquaredMeasure ν₂) := by
    rw [integral_const_mul, integral_prod _ (hint2.comp_snd (chiSquaredMeasure ν₁))]
    simp
  rw [integral_add hint1p hint2p, hfst, hsnd] at hle
  exact hle

/-- Strict mixture convex-combination upper bound for `behrensFisherMixMeasure`: whenever `0 < ν₁`,
`0 < ν₂`, `ξ ∈ (0, 1)`, and `0 < c`, the tail probability is strictly smaller than the convex
combination of the endpoint Student-$t$ tail probabilities. -/
theorem behrensFisherMixMeasure_real_lt_abs_lt {ν₁ ν₂ ξ c : ℝ}
    (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂) (hξ : ξ ∈ Set.Ioo (0 : ℝ) 1) (hc : 0 < c) :
    (behrensFisherMixMeasure ν₁ ν₂ ξ).real {x : ℝ | c < |x|} <
      ξ * (studentTMeasure ν₁).real {x : ℝ | c < |x|} +
        (1 - ξ) * (studentTMeasure ν₂).real {x : ℝ | c < |x|} := by
  have _ := isProbabilityMeasure_chiSquaredMeasure hν₁.le
  have _ := isProbabilityMeasure_chiSquaredMeasure hν₂.le
  let ρ := (chiSquaredMeasure ν₁).prod (chiSquaredMeasure ν₂)
  rw [behrensFisherMixMeasure_real_lt_abs_eq_integral hν₁ hν₂ (Ioo_subset_Icc_self hξ) hc.le,
    studentTMeasure_real_lt_abs_eq_integral hν₁ hc.le,
    studentTMeasure_real_lt_abs_eq_integral hν₂ hc.le]
  have hint_mix := integrable_tailKernel_comp ρ c (measurable_behrensFisherMixDenom ν₁ ν₂ ξ)
  have hint1 := integrable_tailKernel_comp (chiSquaredMeasure ν₁) c
    (by fun_prop : Measurable (· / ν₁))
  have hint2 := integrable_tailKernel_comp (chiSquaredMeasure ν₂) c
    (by fun_prop : Measurable (· / ν₂))
  have hint1p : Integrable (fun q : ℝ × ℝ ↦ ξ * tailKernel c (q.1 / ν₁)) ρ :=
    (hint1.comp_fst (chiSquaredMeasure ν₂)).const_mul ξ
  have hint2p : Integrable (fun q : ℝ × ℝ ↦ (1 - ξ) * tailKernel c (q.2 / ν₂)) ρ :=
    (hint2.comp_snd (chiSquaredMeasure ν₁)).const_mul (1 - ξ)
  have hae_chi : ∀ᵐ q ∂ρ, 0 < q.1 ∧ 0 < q.2 :=
    (Measure.quasiMeasurePreserving_fst.ae (ae_pos_chiSquaredMeasure hν₁)).and
      (Measure.quasiMeasurePreserving_snd.ae (ae_pos_chiSquaredMeasure hν₂))
  have hae_ne : ∀ᵐ q ∂ρ, q.1 / ν₁ ≠ q.2 / ν₂ := by
    have hdiag_meas : MeasurableSet {q : ℝ × ℝ | q.1 / ν₁ = q.2 / ν₂} :=
      measurableSet_eq_fun (measurable_fst.div_const ν₁) (measurable_snd.div_const ν₂)
    have hzero : ρ {q : ℝ × ℝ | q.1 / ν₁ = q.2 / ν₂} = 0 := by
      rw [Measure.prod_apply hdiag_meas]
      refine lintegral_eq_zero_of_ae_eq_zero (ae_of_all _ fun q₁ ↦ ?_)
      have hslice : Prod.mk q₁ ⁻¹' {q : ℝ × ℝ | q.1 / ν₁ = q.2 / ν₂} = {q₁ / ν₁ * ν₂} := by
        ext q₂; simp only [mem_preimage, mem_ofPred_eq, mem_singleton_iff]
        constructor
        · intro h; field_simp [hν₁.ne', hν₂.ne'] at h ⊢; linarith
        · intro h; rw [h]; field_simp [hν₂.ne']
      dsimp only [Pi.zero_apply]
      rw [hslice, chiSquaredMeasure_singleton hν₂]
    exact ae_iff.mpr (by simpa only [not_not] using hzero)
  have hstrict := strictConvexOn_tailKernel hc
  have hlt_ae : ∀ᵐ q ∂ρ,
      tailKernel c (behrensFisherMixDenom ν₁ ν₂ ξ q) <
        ξ * tailKernel c (q.1 / ν₁) + (1 - ξ) * tailKernel c (q.2 / ν₂) := by
    filter_upwards [hae_chi, hae_ne] with q ⟨hq₁, hq₂⟩ hne
    simpa only [behrensFisherMixDenom_apply, smul_eq_mul] using
      hstrict.2 (show q.1 / ν₁ ∈ Set.Ici (0 : ℝ) from (div_pos hq₁ hν₁).le)
        (show q.2 / ν₂ ∈ Set.Ici (0 : ℝ) from (div_pos hq₂ hν₂).le)
        hne hξ.1 (sub_pos.mpr hξ.2) (by ring)
  let diff : ℝ × ℝ → ℝ := fun q ↦
    ξ * tailKernel c (q.1 / ν₁) + (1 - ξ) * tailKernel c (q.2 / ν₂) -
      tailKernel c (behrensFisherMixDenom ν₁ ν₂ ξ q)
  have hdiff_nn : 0 ≤ᵐ[ρ] diff := by
    filter_upwards [hlt_ae] with q hq
    exact (sub_pos.mpr hq).le
  have hdiff_supp : 0 < ρ (Function.support diff) := by
    have huniv : Function.support diff =ᵐ[ρ] Set.univ := by
      rw [MeasureTheory.ae_eq_univ]
      refine measure_mono_null (fun q hq ↦ ?_) (ae_iff.mp hlt_ae)
      intro hlt
      exact hq (ne_of_gt (sub_pos.mpr hlt))
    rw [measure_congr huniv, measure_univ]
    exact zero_lt_one
  have hpos_int :
      0 < ∫ q : ℝ × ℝ, (ξ * tailKernel c (q.1 / ν₁) + (1 - ξ) * tailKernel c (q.2 / ν₂) -
        tailKernel c (behrensFisherMixDenom ν₁ ν₂ ξ q)) ∂ρ :=
    (integral_pos_iff_support_of_nonneg_ae hdiff_nn ((hint1p.add hint2p).sub hint_mix)).mpr
      hdiff_supp
  have hfst : ∫ q : ℝ × ℝ, ξ * tailKernel c (q.1 / ν₁) ∂ρ =
      ξ * ∫ q₁ : ℝ, tailKernel c (q₁ / ν₁) ∂(chiSquaredMeasure ν₁) := by
    rw [integral_const_mul, integral_prod _ (hint1.comp_fst (chiSquaredMeasure ν₂))]
    simp [integral_const]
  have hsnd : ∫ q : ℝ × ℝ, (1 - ξ) * tailKernel c (q.2 / ν₂) ∂ρ =
      (1 - ξ) * ∫ q₂ : ℝ, tailKernel c (q₂ / ν₂) ∂(chiSquaredMeasure ν₂) := by
    rw [integral_const_mul, integral_prod _ (hint2.comp_snd (chiSquaredMeasure ν₁))]
    simp
  have h1_int := integral_sub (hint1p.add hint2p) hint_mix
  have h2_int := integral_add hint1p hint2p
  dsimp only [Pi.sub_apply, Pi.add_apply] at h1_int h2_int
  linarith

end MixtureConvexity

/-! ### Student-t symmetric-tail and critical-value monotonicity in degrees of freedom -/

section StudentTMonotonicity

private lemma map_mul_betaMeasure_chiSquaredMeasure {ν₁ ν₂ : ℝ}
    (hν₁ : 0 < ν₁) (hlt : ν₁ < ν₂) :
    ((betaMeasure (ν₁ / 2) ((ν₂ - ν₁) / 2)).prod (chiSquaredMeasure ν₂)).map
        (fun p : ℝ × ℝ ↦ p.1 * p.2) =
      chiSquaredMeasure ν₁ := by
  have ha : 0 < ν₁ / 2 := half_pos hν₁
  have hb : 0 < (ν₂ - ν₁) / 2 := half_pos (sub_pos.mpr hlt)
  have hr : (0 : ℝ) < 1 / 2 := one_half_pos
  have hν₂ : 0 < ν₂ := hν₁.trans hlt
  have hbg := TauCeti.Probability.map_div_add_prod_gammaMeasure ha hb hr
  have hab : ν₁ / 2 + (ν₂ - ν₁) / 2 = ν₂ / 2 := by ring
  have hsub_pos : 0 < ν₂ - ν₁ := sub_pos.mpr hlt
  rw [hab, ← chiSquaredMeasure_eq_gammaMeasure hν₁,
    ← chiSquaredMeasure_eq_gammaMeasure hsub_pos,
    ← chiSquaredMeasure_eq_gammaMeasure hν₂] at hbg
  have _ := isProbabilityMeasure_chiSquaredMeasure hν₁.le
  have _ := isProbabilityMeasure_chiSquaredMeasure hsub_pos.le
  have _ := isProbabilityMeasure_chiSquaredMeasure hν₂.le
  have _ := isProbabilityMeasureBeta ha hb
  rw [← hbg, Measure.map_map (by fun_prop) (by fun_prop)]
  have hae : (fun z : ℝ × ℝ ↦ z.1 / (z.1 + z.2) * (z.1 + z.2)) =ᵐ[
      (chiSquaredMeasure ν₁).prod (chiSquaredMeasure (ν₂ - ν₁))]
      Prod.fst := by
    have hmem : ∀ᵐ z ∂((chiSquaredMeasure ν₁).prod (chiSquaredMeasure (ν₂ - ν₁))),
        0 < z.1 ∧ 0 < z.2 :=
      (Measure.quasiMeasurePreserving_fst.ae (ae_pos_chiSquaredMeasure hν₁)).and
        (Measure.quasiMeasurePreserving_snd.ae (ae_pos_chiSquaredMeasure hsub_pos))
    filter_upwards [hmem] with z ⟨hz₁, hz₂⟩
    have hsum : z.1 + z.2 ≠ 0 := (add_pos hz₁ hz₂).ne'
    field_simp [hsum]
  have hcomp :
      ((fun p : ℝ × ℝ ↦ p.1 * p.2) ∘ fun z : ℝ × ℝ ↦ (z.1 / (z.1 + z.2), z.1 + z.2)) =ᵐ[
        (chiSquaredMeasure ν₁).prod (chiSquaredMeasure (ν₂ - ν₁))]
        Prod.fst := hae
  rw [Measure.map_congr hcomp, Measure.map_fst_prod, measure_univ, one_smul]

private lemma not_ae_eq_const_beta_mul {ν₁ ν₂ s : ℝ} (hν₁ : 0 < ν₁) (hlt : ν₁ < ν₂)
    (hs : 0 < s) :
    ¬ ((fun u : ℝ ↦ u * s / ν₁) =ᵐ[betaMeasure (ν₁ / 2) ((ν₂ - ν₁) / 2)]
      Function.const ℝ (∫ u, u * s / ν₁ ∂betaMeasure (ν₁ / 2) ((ν₂ - ν₁) / 2))) := by
  have ha : 0 < ν₁ / 2 := half_pos hν₁
  have hb : 0 < (ν₂ - ν₁) / 2 := half_pos (sub_pos.mpr hlt)
  have _ := isProbabilityMeasureBeta ha hb
  intro hae
  set μ := betaMeasure (ν₁ / 2) ((ν₂ - ν₁) / 2)
  set m : ℝ := ∫ u, u ∂μ
  have havg : ∫ u, u * s / ν₁ ∂μ = m * s / ν₁ := by
    rw [show (fun u : ℝ ↦ u * s / ν₁) = (fun u ↦ (s / ν₁) * u) by funext u; ring,
      integral_const_mul]
    dsimp only [m]; ring
  have hid_eq : (fun u : ℝ ↦ u) =ᵐ[μ] Function.const ℝ m := by
    filter_upwards [hae] with u hu
    dsimp only [Function.const_apply] at hu ⊢
    rw [havg] at hu
    have h1 : u * s = m * s := by
      have hu' : u * s / ν₁ * ν₁ = m * s / ν₁ * ν₁ := congrArg (· * ν₁) hu
      rwa [div_mul_cancel₀ _ hν₁.ne', div_mul_cancel₀ _ hν₁.ne'] at hu'
    exact mul_right_cancel₀ hs.ne' h1
  have hvar0 : variance id μ = 0 := by
    rw [variance_eq_integral measurable_id.aemeasurable]
    have hzero : (fun u : ℝ ↦ (id u - μ[id]) ^ 2) =ᵐ[μ] fun _ ↦ (0 : ℝ) := by
      filter_upwards [hid_eq] with u hu
      dsimp only [id_eq, Function.const_apply] at hu ⊢
      change (u - m) ^ 2 = 0
      rw [hu, sub_self, sq, mul_zero]
    rw [integral_congr_ae hzero, integral_zero]
  have hvar_pos : 0 < variance id μ := by
    rw [variance_id_betaMeasure ha hb]
    positivity
  linarith

/-- Strict anti-monotonicity of Student-$t$ symmetric tail probability in degrees of freedom
`ν > 0`: for `0 < c` and `0 < ν₁ < ν₂`,
`(studentTMeasure ν₂).real {x | c < |x|} < (studentTMeasure ν₁).real {x | c < |x|}`. -/
theorem studentTMeasure_real_lt_abs_strictAnti {c : ℝ} (hc : 0 < c) :
    StrictAntiOn (fun ν : ℝ ↦ (studentTMeasure ν).real {x : ℝ | c < |x|}) (Set.Ioi 0) := by
  intro ν₁ hν₁ ν₂ hν₂ hlt
  have hν₁' : 0 < ν₁ := hν₁
  have hν₂' : 0 < ν₂ := hν₂
  have ha : 0 < ν₁ / 2 := half_pos hν₁'
  have hb : 0 < (ν₂ - ν₁) / 2 := half_pos (sub_pos.mpr hlt)
  let μ := betaMeasure (ν₁ / 2) ((ν₂ - ν₁) / 2)
  let χ₂ := chiSquaredMeasure ν₂
  have _ := isProbabilityMeasureBeta ha hb
  have _ := isProbabilityMeasure_chiSquaredMeasure hν₂'.le
  dsimp only
  rw [studentTMeasure_real_lt_abs_eq_integral hν₁' hc.le,
    studentTMeasure_real_lt_abs_eq_integral hν₂' hc.le,
    ← map_mul_betaMeasure_chiSquaredMeasure hν₁' hlt]
  have hint_prod := integrable_tailKernel_comp (μ.prod χ₂) c
    (by fun_prop : Measurable (fun p : ℝ × ℝ ↦ p.1 * p.2 / ν₁))
  have hmap_int :
      ∫ q₁ : ℝ, tailKernel c (q₁ / ν₁) ∂((μ.prod χ₂).map fun p : ℝ × ℝ ↦ p.1 * p.2) =
        ∫ s : ℝ, (∫ u : ℝ, tailKernel c (u * s / ν₁) ∂μ) ∂χ₂ := by
    have hg_aesm : AEStronglyMeasurable (fun q₁ : ℝ ↦ tailKernel c (q₁ / ν₁))
        ((μ.prod χ₂).map fun p : ℝ × ℝ ↦ p.1 * p.2) :=
      ((measurable_tailKernel c).comp (measurable_id'.div_const ν₁)).aestronglyMeasurable
    rw [integral_map (by fun_prop) hg_aesm, integral_prod_symm _ hint_prod]
  rw [hmap_int]
  have hint_outer1 : Integrable (fun s : ℝ ↦ ∫ u : ℝ, tailKernel c (u * s / ν₁) ∂μ) χ₂ :=
    hint_prod.integral_prod_right
  have hint_outer2 := integrable_tailKernel_comp χ₂ c (by fun_prop : Measurable (· / ν₂))
  have hstrict_conv := strictConvexOn_tailKernel hc
  have hcont_conv : ContinuousOn (tailKernel c) (Set.Ici 0) :=
    (continuous_tailKernel c).continuousOn
  have hlt_ae : ∀ᵐ s ∂χ₂, tailKernel c (s / ν₂) < ∫ u : ℝ, tailKernel c (u * s / ν₁) ∂μ := by
    filter_upwards [ae_pos_chiSquaredMeasure hν₂'] with s hs
    have hf_mem : ∀ᵐ u ∂μ, u * s / ν₁ ∈ Set.Ici (0 : ℝ) := by
      filter_upwards [ae_mem_Ioo_betaMeasure (ν₁ / 2) ((ν₂ - ν₁) / 2)] with u hu
      exact div_nonneg (mul_nonneg hu.1.le hs.le) hν₁'.le
    have hf_int : Integrable (fun u : ℝ ↦ u * s / ν₁) μ := by
      have h1 : Integrable (fun u : ℝ ↦ u) μ := by
        simpa only [pow_one] using integrable_pow_betaMeasure ha hb 1
      simpa only [div_eq_mul_inv, mul_assoc] using h1.mul_const (s * ν₁⁻¹)
    have hgf_int : Integrable (tailKernel c ∘ fun u : ℝ ↦ u * s / ν₁) μ :=
      integrable_tailKernel_comp μ c (by fun_prop : Measurable (fun u ↦ u * s / ν₁))
    have hj := hstrict_conv.ae_eq_const_or_map_average_lt hcont_conv isClosed_Ici hf_mem hf_int
      hgf_int
    have hnot : ¬ (fun u : ℝ ↦ u * s / ν₁) =ᵐ[μ] Function.const ℝ (⨍ u, u * s / ν₁ ∂μ) := by
      rw [average_eq_integral]
      exact not_ae_eq_const_beta_mul hν₁' hlt hs
    have hlt_avg : tailKernel c (⨍ u, u * s / ν₁ ∂μ) < ⨍ u, tailKernel c (u * s / ν₁) ∂μ :=
      hj.resolve_left hnot
    rw [average_eq_integral, average_eq_integral] at hlt_avg
    have hint_eq : ∫ u, u * s / ν₁ ∂μ = s / ν₂ := by
      rw [show (fun u : ℝ ↦ u * s / ν₁) = (fun u ↦ (s / ν₁) * u) by funext u; ring,
        integral_const_mul, integral_id_betaMeasure ha hb]
      field_simp [hν₁'.ne', hν₂'.ne']; ring
    rwa [hint_eq] at hlt_avg
  let diff : ℝ → ℝ := fun s ↦ (∫ u : ℝ, tailKernel c (u * s / ν₁) ∂μ) - tailKernel c (s / ν₂)
  have hdiff_nn : 0 ≤ᵐ[χ₂] diff := by
    filter_upwards [hlt_ae] with s hs; exact (sub_pos.mpr hs).le
  have hdiff_supp : 0 < χ₂ (Function.support diff) := by
    have huniv : Function.support diff =ᵐ[χ₂] Set.univ := by
      rw [MeasureTheory.ae_eq_univ]
      refine measure_mono_null (fun s hs ↦ ?_) (ae_iff.mp hlt_ae)
      intro hlt_s; exact hs (ne_of_gt (sub_pos.mpr hlt_s))
    rw [measure_congr huniv, measure_univ]; exact zero_lt_one
  have hpos :=
    (integral_pos_iff_support_of_nonneg_ae hdiff_nn (hint_outer1.sub hint_outer2)).mpr hdiff_supp
  rw [integral_sub hint_outer1 hint_outer2] at hpos
  linarith

/-- Weak anti-monotonicity of Student-$t$ symmetric tail probability in degrees of freedom
`ν > 0`: for `0 ≤ c` and `0 < ν₁ ≤ ν₂`,
`(studentTMeasure ν₂).real {x | c < |x|} ≤ (studentTMeasure ν₁).real {x | c < |x|}`. -/
theorem studentTMeasure_real_lt_abs_anti {c : ℝ} (hc : 0 ≤ c) :
    AntitoneOn (fun ν : ℝ ↦ (studentTMeasure ν).real {x : ℝ | c < |x|}) (Set.Ioi 0) := by
  intro ν₁ hν₁ ν₂ hν₂ hle
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · have hν₁' : 0 < ν₁ := hν₁
    have hν₂' : 0 < ν₂ := hν₂
    have _ := isProbabilityMeasure_chiSquaredMeasure hν₁'.le
    have _ := isProbabilityMeasure_chiSquaredMeasure hν₂'.le
    dsimp only
    rw [studentTMeasure_real_lt_abs_eq_integral hν₁' le_rfl,
      studentTMeasure_real_lt_abs_eq_integral hν₂' le_rfl]
    simp [tailKernel, TauCeti.Real.erfc_zero]
  · exact (studentTMeasure_real_lt_abs_strictAnti hc_pos).antitoneOn hν₁ hν₂ hle

private lemma studentTMeasure_real_lt_abs_eq_two_mul_one_sub_cdf {ν c : ℝ} (hν : 0 < ν)
    (hc : 0 ≤ c) :
    (studentTMeasure ν).real {x : ℝ | c < |x|} = 2 * (1 - cdf (studentTMeasure ν) c) := by
  let _ := isProbabilityMeasure_studentTMeasure hν
  have hsplit : {x : ℝ | c < |x|} = Set.Iio (-c) ∪ Set.Ioi c := by
    ext x; simp only [mem_ofPred_eq, lt_abs, mem_union, mem_Iio, mem_Ioi]; constructor
    · rintro (h | h)
      · exact Or.inr h
      · exact Or.inl (by linarith)
    · rintro (h | h)
      · exact Or.inr (by linarith)
      · exact Or.inl h
  have hdisj : Disjoint (Set.Iio (-c)) (Set.Ioi c) :=
    Set.disjoint_left.mpr fun z hz1 hz2 ↦ by linarith [mem_Iio.mp hz1, mem_Ioi.mp hz2]
  have hneg : (studentTMeasure ν).real (Set.Iio (-c)) = (studentTMeasure ν).real (Set.Ioi c) := by
    have hmap := congrArg (fun μ : Measure ℝ ↦ μ.real (Set.Ioi c)) (studentTMeasure_map_neg ν)
    rw [map_measureReal_apply (by fun_prop) measurableSet_Ioi] at hmap
    have hpre : (fun x : ℝ ↦ -x) ⁻¹' Set.Ioi c = Set.Iio (-c) := by ext z; simp
    rwa [hpre] at hmap
  have hIoi : (studentTMeasure ν).real (Set.Ioi c) = 1 - cdf (studentTMeasure ν) c := by
    rw [← compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic, cdf_eq_real]
  rw [hsplit, measureReal_union hdisj measurableSet_Ioi, hneg, hIoi]
  ring

/-- Strict anti-monotonicity of the two-sided Student-$t$ critical quantile `studentTCritical α ν`
with respect to degrees of freedom `ν > 0` for any `α ∈ (0, 1)`. -/
theorem studentTCritical_strictAnti_df {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    StrictAntiOn (fun ν : ℝ ↦ studentTCritical α ν) (Set.Ioi 0) := by
  intro ν₁ hν₁ ν₂ hν₂ hlt
  have hν₁' : 0 < ν₁ := hν₁
  have hν₂' : 0 < ν₂ := hν₂
  set c := studentTCritical α ν₂
  have hc_pos : 0 < c := studentTCritical_pos hν₂' hα
  have htail := studentTMeasure_real_lt_abs_strictAnti hc_pos hν₁ hν₂ hlt
  dsimp only at htail
  rw [studentTMeasure_real_lt_abs_eq_two_mul_one_sub_cdf hν₁' hc_pos.le,
    studentTMeasure_real_lt_abs_eq_two_mul_one_sub_cdf hν₂' hc_pos.le] at htail
  have hcdf_lt : cdf (studentTMeasure ν₁) c < cdf (studentTMeasure ν₂) c := by linarith
  have hcdf_eq : cdf (studentTMeasure ν₂) c = 1 - α / 2 :=
    Measure.cdf_quantile (studentTMeasure ν₂) (continuous_cdf_studentTMeasure hν₂')
      (by linarith [hα.2]) (by linarith [hα.1])
  rw [hcdf_eq] at hcdf_lt
  exact (Measure.lt_quantile_iff (studentTMeasure ν₁) (by linarith [hα.2])
    (by linarith [hα.1])).mpr hcdf_lt

/-- Weak anti-monotonicity of `studentTCritical α ν` with respect to degrees of freedom `ν > 0`
for any `α ∈ (0, 1]`. -/
theorem studentTCritical_anti_df {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) 1) :
    AntitoneOn (fun ν : ℝ ↦ studentTCritical α ν) (Set.Ioi 0) := by
  rcases eq_or_lt_of_le hα.2 with rfl | hlt
  · intro ν₁ _ ν₂ _ _
    dsimp only
    rw [studentTCritical_one, studentTCritical_one]
  · exact (studentTCritical_strictAnti_df ⟨hα.1, hlt⟩).antitoneOn

end StudentTMonotonicity

/-! ### Hsu's uniform-in-threshold domination, boundary sharpness, and Welch finite-sample bound -/

section HsuDomination

/-- **Hsu's uniform-in-threshold stochastic domination theorem**: for any positive degrees of
freedom `ν₁, ν₂ > 0`, weight `ξ ∈ [0, 1]`, and threshold `c ≥ 0`, the symmetric two-sided tail of
`behrensFisherMixMeasure ν₁ ν₂ ξ` is dominated by that of `studentTMeasure (min ν₁ ν₂)`. -/
theorem hsu_behrensFisherMixMeasure_le {ν₁ ν₂ ξ c : ℝ}
    (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂) (hξ : ξ ∈ Set.Icc (0 : ℝ) 1) (hc : 0 ≤ c) :
    (behrensFisherMixMeasure ν₁ ν₂ ξ).real {x : ℝ | c < |x|} ≤
      (studentTMeasure (min ν₁ ν₂)).real {x : ℝ | c < |x|} := by
  have hm_pos : 0 < min ν₁ ν₂ := lt_min hν₁ hν₂
  have hmono := studentTMeasure_real_lt_abs_anti hc
  have h1 : (studentTMeasure ν₁).real {x : ℝ | c < |x|} ≤
      (studentTMeasure (min ν₁ ν₂)).real {x : ℝ | c < |x|} :=
    hmono hm_pos hν₁ (min_le_left _ _)
  have h2 : (studentTMeasure ν₂).real {x : ℝ | c < |x|} ≤
      (studentTMeasure (min ν₁ ν₂)).real {x : ℝ | c < |x|} :=
    hmono hm_pos hν₂ (min_le_right _ _)
  have hconv := behrensFisherMixMeasure_real_lt_abs_le hν₁ hν₂ hξ hc
  have h1m : 0 ≤ 1 - ξ := sub_nonneg.mpr hξ.2
  calc
    (behrensFisherMixMeasure ν₁ ν₂ ξ).real {x : ℝ | c < |x|}
        ≤ ξ * (studentTMeasure ν₁).real {x : ℝ | c < |x|} +
            (1 - ξ) * (studentTMeasure ν₂).real {x : ℝ | c < |x|} := hconv
    _ ≤ ξ * (studentTMeasure (min ν₁ ν₂)).real {x : ℝ | c < |x|} +
          (1 - ξ) * (studentTMeasure (min ν₁ ν₂)).real {x : ℝ | c < |x|} := by
        gcongr
        exact hξ.1
    _ = (studentTMeasure (min ν₁ ν₂)).real {x : ℝ | c < |x|} := by ring

/-- **Strict Hsu domination** in the interior: for `0 < ν₁`, `0 < ν₂`, `ξ ∈ (0, 1)`, and `0 < c`,
`(behrensFisherMixMeasure ν₁ ν₂ ξ).real {x | c < |x|} <`
`(studentTMeasure (min ν₁ ν₂)).real {x | c < |x|}`. -/
theorem hsu_behrensFisherMixMeasure_lt {ν₁ ν₂ ξ c : ℝ}
    (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂) (hξ : ξ ∈ Set.Ioo (0 : ℝ) 1) (hc : 0 < c) :
    (behrensFisherMixMeasure ν₁ ν₂ ξ).real {x : ℝ | c < |x|} <
      (studentTMeasure (min ν₁ ν₂)).real {x : ℝ | c < |x|} := by
  have hm_pos : 0 < min ν₁ ν₂ := lt_min hν₁ hν₂
  have hmono := studentTMeasure_real_lt_abs_anti hc.le
  have h1 : (studentTMeasure ν₁).real {x : ℝ | c < |x|} ≤
      (studentTMeasure (min ν₁ ν₂)).real {x : ℝ | c < |x|} :=
    hmono hm_pos hν₁ (min_le_left _ _)
  have h2 : (studentTMeasure ν₂).real {x : ℝ | c < |x|} ≤
      (studentTMeasure (min ν₁ ν₂)).real {x : ℝ | c < |x|} :=
    hmono hm_pos hν₂ (min_le_right _ _)
  have hlt := behrensFisherMixMeasure_real_lt_abs_lt hν₁ hν₂ hξ hc
  have h1m : 0 ≤ 1 - ξ := sub_nonneg.mpr hξ.2.le
  have hle :
      ξ * (studentTMeasure ν₁).real {x : ℝ | c < |x|} +
          (1 - ξ) * (studentTMeasure ν₂).real {x : ℝ | c < |x|} ≤
        (studentTMeasure (min ν₁ ν₂)).real {x : ℝ | c < |x|} := by
    calc
      ξ * (studentTMeasure ν₁).real {x : ℝ | c < |x|} +
          (1 - ξ) * (studentTMeasure ν₂).real {x : ℝ | c < |x|}
          ≤ ξ * (studentTMeasure (min ν₁ ν₂)).real {x : ℝ | c < |x|} +
              (1 - ξ) * (studentTMeasure (min ν₁ ν₂)).real {x : ℝ | c < |x|} := by
              gcongr
              exact hξ.1.le
      _ = (studentTMeasure (min ν₁ ν₂)).real {x : ℝ | c < |x|} := by ring
  exact hlt.trans_le hle

/-- **Boundary sharpness of Hsu's domination**: for any `0 < ν₁`, `0 < ν₂`, and `0 ≤ c`, the
supremum of `(behrensFisherMixMeasure ν₁ ν₂ ξ).real {x | c < |x|}` over `ξ ∈ (0, 1)` equals
`(studentTMeasure (min ν₁ ν₂)).real {x | c < |x|}`. -/
theorem sSup_behrensFisherMixMeasure_lt_abs_eq {ν₁ ν₂ c : ℝ}
    (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂) (hc : 0 ≤ c) :
    sSup ((fun ξ : ℝ ↦ (behrensFisherMixMeasure ν₁ ν₂ ξ).real {x : ℝ | c < |x|}) ''
        Set.Ioo (0 : ℝ) 1) =
      (studentTMeasure (min ν₁ ν₂)).real {x : ℝ | c < |x|} := by
  have hs : MeasurableSet {x : ℝ | c < |x|} := measurableSet_Ioi.preimage continuous_abs.measurable
  have hne : ((fun ξ : ℝ ↦ (behrensFisherMixMeasure ν₁ ν₂ ξ).real {x : ℝ | c < |x|}) ''
      Set.Ioo (0 : ℝ) 1).Nonempty :=
    ⟨_, 1 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩
  have hbdd : BddAbove ((fun ξ : ℝ ↦ (behrensFisherMixMeasure ν₁ ν₂ ξ).real {x : ℝ | c < |x|}) ''
      Set.Ioo (0 : ℝ) 1) := by
    refine ⟨(studentTMeasure (min ν₁ ν₂)).real {x : ℝ | c < |x|}, ?_⟩
    rintro _ ⟨ξ, hξ, rfl⟩
    exact hsu_behrensFisherMixMeasure_le hν₁ hν₂ (Ioo_subset_Icc_self hξ) hc
  refine le_antisymm ?_ ?_
  · refine csSup_le hne ?_
    rintro _ ⟨ξ, hξ, rfl⟩
    exact hsu_behrensFisherMixMeasure_le hν₁ hν₂ (Ioo_subset_Icc_self hξ) hc
  · rcases le_total ν₁ ν₂ with hle | hle
    · rw [min_eq_left hle]
      have hne_lim : (𝓝[Set.Ioo (0 : ℝ) 1] 1).NeBot := by
        rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo zero_ne_one]
        exact right_mem_Icc.mpr zero_le_one
      have ht := (tendsto_measureReal_behrensFisherMixMeasure_one hν₁ hν₂ hs).mono_left
        (nhdsWithin_mono 1 Ioo_subset_Icc_self)
      refine le_of_tendsto ht ?_
      filter_upwards [self_mem_nhdsWithin] with ξ hξ
      exact le_csSup hbdd ⟨ξ, hξ, rfl⟩
    · rw [min_eq_right hle]
      have hne_lim : (𝓝[Set.Ioo (0 : ℝ) 1] 0).NeBot := by
        rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo zero_ne_one]
        exact left_mem_Icc.mpr zero_le_one
      have ht := (tendsto_measureReal_behrensFisherMixMeasure_zero hν₁ hν₂ hs).mono_left
        (nhdsWithin_mono 0 Ioo_subset_Icc_self)
      refine le_of_tendsto ht ?_
      filter_upwards [self_mem_nhdsWithin] with ξ hξ
      exact le_csSup hbdd ⟨ξ, hξ, rfl⟩

/-- Uniform tail control at the Hsu--Scheffé critical threshold: for `0 < ν₁`, `0 < ν₂`,
`ξ ∈ [0, 1]`, and `α ∈ (0, 1)`,
`(behrensFisherMixMeasure ν₁ ν₂ ξ).real {x | studentTCritical α (min ν₁ ν₂) < |x|} ≤ α`. -/
theorem behrensFisherMixMeasure_real_lt_abs_studentTCritical_le {ν₁ ν₂ ξ α : ℝ}
    (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂) (hξ : ξ ∈ Set.Icc (0 : ℝ) 1) (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    (behrensFisherMixMeasure ν₁ ν₂ ξ).real {x : ℝ | studentTCritical α (min ν₁ ν₂) < |x|} ≤ α := by
  have hm_pos : 0 < min ν₁ ν₂ := lt_min hν₁ hν₂
  have hc_pos : 0 < studentTCritical α (min ν₁ ν₂) := studentTCritical_pos hm_pos hα
  exact (hsu_behrensFisherMixMeasure_le hν₁ hν₂ hξ hc_pos.le).trans_eq
    (measureReal_studentTCritical_lt_abs hm_pos hα)

/-- Strict interior tail control at the Hsu--Scheffé critical threshold: for `0 < ν₁`, `0 < ν₂`,
`ξ ∈ (0, 1)`, and `α ∈ (0, 1)`,
`(behrensFisherMixMeasure ν₁ ν₂ ξ).real {x | studentTCritical α (min ν₁ ν₂) < |x|} < α`. -/
theorem behrensFisherMixMeasure_real_lt_abs_studentTCritical_lt {ν₁ ν₂ ξ α : ℝ}
    (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂) (hξ : ξ ∈ Set.Ioo (0 : ℝ) 1) (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    (behrensFisherMixMeasure ν₁ ν₂ ξ).real {x : ℝ | studentTCritical α (min ν₁ ν₂) < |x|} < α := by
  have hm_pos : 0 < min ν₁ ν₂ := lt_min hν₁ hν₂
  have hc_pos : 0 < studentTCritical α (min ν₁ ν₂) := studentTCritical_pos hm_pos hα
  exact (hsu_behrensFisherMixMeasure_lt hν₁ hν₂ hξ hc_pos).trans_eq
    (measureReal_studentTCritical_lt_abs hm_pos hα)

/-- Uniform central coverage at the Hsu--Scheffé critical threshold: for `0 < ν₁`, `0 < ν₂`,
`ξ ∈ [0, 1]`, and `α ∈ (0, 1)`,
`1 - α ≤ (behrensFisherMixMeasure ν₁ ν₂ ξ).real {x | |x| ≤ studentTCritical α (min ν₁ ν₂)}`. -/
theorem behrensFisherMixMeasure_real_abs_le_studentTCritical {ν₁ ν₂ ξ α : ℝ}
    (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂) (hξ : ξ ∈ Set.Icc (0 : ℝ) 1) (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    1 - α ≤
      (behrensFisherMixMeasure ν₁ ν₂ ξ).real {x : ℝ | |x| ≤ studentTCritical α (min ν₁ ν₂)} := by
  have _ := isProbabilityMeasure_behrensFisherMixMeasure hν₁.le hν₂.le ξ
  have hmeas : MeasurableSet {x : ℝ | |x| ≤ studentTCritical α (min ν₁ ν₂)} :=
    measurableSet_Iic.preimage continuous_abs.measurable
  have hcompl : {x : ℝ | studentTCritical α (min ν₁ ν₂) < |x|} =
      {x : ℝ | |x| ≤ studentTCritical α (min ν₁ ν₂)}ᶜ := by
    ext x; simp
  have htail := behrensFisherMixMeasure_real_lt_abs_studentTCritical_le hν₁ hν₂ hξ hα
  rw [hcompl, probReal_compl_eq_one_sub hmeas] at htail
  linarith

/-- Strict interior central coverage at the Hsu--Scheffé critical threshold: for `0 < ν₁`,
`0 < ν₂`, `ξ ∈ (0, 1)`, and `α ∈ (0, 1)`,
`1 - α < (behrensFisherMixMeasure ν₁ ν₂ ξ).real {x | |x| ≤ studentTCritical α (min ν₁ ν₂)}`. -/
theorem behrensFisherMixMeasure_real_abs_le_studentTCritical_lt {ν₁ ν₂ ξ α : ℝ}
    (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂) (hξ : ξ ∈ Set.Ioo (0 : ℝ) 1) (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    1 - α <
      (behrensFisherMixMeasure ν₁ ν₂ ξ).real {x : ℝ | |x| ≤ studentTCritical α (min ν₁ ν₂)} := by
  have _ := isProbabilityMeasure_behrensFisherMixMeasure hν₁.le hν₂.le ξ
  have hmeas : MeasurableSet {x : ℝ | |x| ≤ studentTCritical α (min ν₁ ν₂)} :=
    measurableSet_Iic.preimage continuous_abs.measurable
  have hcompl : {x : ℝ | studentTCritical α (min ν₁ ν₂) < |x|} =
      {x : ℝ | |x| ≤ studentTCritical α (min ν₁ ν₂)}ᶜ := by
    ext x; simp
  have htail := behrensFisherMixMeasure_real_lt_abs_studentTCritical_lt hν₁ hν₂ hξ hα
  rw [hcompl, probReal_compl_eq_one_sub hmeas] at htail
  linarith

/-- Finite-sample Hsu tail domination for Welch's heteroscedastic two-sample $t$-statistic under
`heteroscedasticTwoSampleGaussianMeasure`: whenever `2 ≤ |ι₁|`, `2 ≤ |ι₂|`, `0 < σ₁`, `0 < σ₂`,
and `0 ≤ c`, the two-sided tail probability is bounded above by the `studentTMeasure m` tail
probability, where `m = min (|ι₁| - 1) (|ι₂| - 1)`. -/
theorem hsu_welchTStatistic_tail_le {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (h₁ : 2 ≤ Fintype.card ι₁) (h₂ : 2 ≤ Fintype.card ι₂)
    (μ₁ μ₂ : ℝ) {σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) {c : ℝ} (hc : 0 ≤ c) :
    (heteroscedasticTwoSampleGaussianMeasure ι₁ ι₂ μ₁ μ₂
        ⟨σ₁ ^ 2, sq_nonneg σ₁⟩ ⟨σ₂ ^ 2, sq_nonneg σ₂⟩).real
        {p : (ι₁ → ℝ) × (ι₂ → ℝ) | c < |welchTStatistic (μ₁ - μ₂) p.1 p.2|} ≤
      (studentTMeasure (min ((Fintype.card ι₁ : ℝ) - 1) ((Fintype.card ι₂ : ℝ) - 1))).real
        {x : ℝ | c < |x|} := by
  have hlaw := hasLaw_welchTStatistic_heteroscedasticTwoSampleGaussianMeasure
    h₁ h₂ μ₁ μ₂ hσ₁ hσ₂
  have hν₁ : (0 : ℝ) < (Fintype.card ι₁ : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (Fintype.card ι₁ : ℝ) := by exact_mod_cast h₁
    linarith
  have hν₂ : (0 : ℝ) < (Fintype.card ι₂ : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (Fintype.card ι₂ : ℝ) := by exact_mod_cast h₂
    linarith
  have hξ := varianceRatioWeight_mem_Ioo (by omega : 0 < Fintype.card ι₁)
    (by omega : 0 < Fintype.card ι₂) hσ₁ hσ₂
  have hs : MeasurableSet {x : ℝ | c < |x|} := measurableSet_Ioi.preimage continuous_abs.measurable
  have hpre : {p : (ι₁ → ℝ) × (ι₂ → ℝ) | c < |welchTStatistic (μ₁ - μ₂) p.1 p.2|} =
      (fun p : (ι₁ → ℝ) × (ι₂ → ℝ) ↦ welchTStatistic (μ₁ - μ₂) p.1 p.2) ⁻¹' {x : ℝ | c < |x|} :=
    rfl
  rw [hpre, ← map_measureReal_apply_of_aemeasurable hlaw.aemeasurable hs, hlaw.map_eq]
  exact hsu_behrensFisherMixMeasure_le hν₁ hν₂ (Ioo_subset_Icc_self hξ) hc

/-- Finite-sample strict Hsu coverage guarantee for Welch's heteroscedastic two-sample $t$-statistic
at the Hsu--Scheffé critical value: under `heteroscedasticTwoSampleGaussianMeasure` with `2 ≤ |ι₁|`,
`2 ≤ |ι₂|`, `0 < σ₁`, `0 < σ₂`, and `α ∈ (0, 1)`, the coverage probability strictly exceeds `1 - α`.
-/
theorem hsu_welchTStatistic_coverage_ge {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (h₁ : 2 ≤ Fintype.card ι₁) (h₂ : 2 ≤ Fintype.card ι₂)
    (μ₁ μ₂ : ℝ) {σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    1 - α <
      (heteroscedasticTwoSampleGaussianMeasure ι₁ ι₂ μ₁ μ₂
          ⟨σ₁ ^ 2, sq_nonneg σ₁⟩ ⟨σ₂ ^ 2, sq_nonneg σ₂⟩).real
        {p : (ι₁ → ℝ) × (ι₂ → ℝ) |
          |welchTStatistic (μ₁ - μ₂) p.1 p.2| ≤
            studentTCritical α
              (min ((Fintype.card ι₁ : ℝ) - 1) ((Fintype.card ι₂ : ℝ) - 1))} := by
  have hlaw := hasLaw_welchTStatistic_heteroscedasticTwoSampleGaussianMeasure
    h₁ h₂ μ₁ μ₂ hσ₁ hσ₂
  have hν₁ : (0 : ℝ) < (Fintype.card ι₁ : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (Fintype.card ι₁ : ℝ) := by exact_mod_cast h₁
    linarith
  have hν₂ : (0 : ℝ) < (Fintype.card ι₂ : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (Fintype.card ι₂ : ℝ) := by exact_mod_cast h₂
    linarith
  have hξ := varianceRatioWeight_mem_Ioo (by omega : 0 < Fintype.card ι₁)
    (by omega : 0 < Fintype.card ι₂) hσ₁ hσ₂
  let m : ℝ := min ((Fintype.card ι₁ : ℝ) - 1) ((Fintype.card ι₂ : ℝ) - 1)
  have hs : MeasurableSet {x : ℝ | |x| ≤ studentTCritical α m} :=
    measurableSet_Iic.preimage continuous_abs.measurable
  have hpre : {p : (ι₁ → ℝ) × (ι₂ → ℝ) |
        |welchTStatistic (μ₁ - μ₂) p.1 p.2| ≤ studentTCritical α m} =
      (fun p : (ι₁ → ℝ) × (ι₂ → ℝ) ↦ welchTStatistic (μ₁ - μ₂) p.1 p.2) ⁻¹'
        {x : ℝ | |x| ≤ studentTCritical α m} := rfl
  rw [hpre, ← map_measureReal_apply_of_aemeasurable hlaw.aemeasurable hs, hlaw.map_eq]
  exact behrensFisherMixMeasure_real_abs_le_studentTCritical_lt hν₁ hν₂ hξ hα

end HsuDomination

end ProbabilityTheory

end
