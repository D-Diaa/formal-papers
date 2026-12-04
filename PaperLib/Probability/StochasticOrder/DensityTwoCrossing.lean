module

public import PaperLib.Analysis.Convex.LogConcave
public import PaperLib.Probability.ConvexOrder.Basic
public import PaperLib.Probability.ConvexOrder.CallOption
public import Mathlib.MeasureTheory.Integral.IntegrableOn

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Continuous
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Continuous One-Dimensional Two-Crossing and Log-Concave Ratio Criteria for Convex Order

This module develops continuous one-dimensional two-crossing and ratio criteria for convex
stochastic orders on Borel probability measures given by Lebesgue densities `f, g : ℝ → ℝ`,
complementing `PaperLib.Probability.ConvexOrder.DiscreteTwoCrossing`:

1. **Density-measure convex-order bridge**: probability measure, first-moment integrability, and
   stop-loss call-price formula `callPriceMeasure μ t = ∫ x in Set.Ioi t, (x - t) * f x` for
   `μ = volume.withDensity (ENNReal.ofReal ∘ f)`.
2. **General `(+, -, +)` two-crossing criterion**: for integrable `f, g : ℝ → ℝ` with equal total
   integrals, integrable first moments, equal means, and `a ≤ b` such that `f ≤ g` on `(-∞, a)`,
   `g ≤ f` on `(a, b)`, and `f ≤ g` on `(b, ∞)`, we have
   `0 ≤ ∫ x in Set.Ioi t, (x - t) * (g x - f x)` for all `t : ℝ`, yielding
   `IsCallConvexOrder`, `ConvexOrder`, and `IsConvexOrderLe` for nonnegative probability densities.
3. **Symmetric half-line `(+, -, +)` two-crossing criterion**: for even nonnegative probability
   densities `f, g` with equal half-line first moments
   `∫ x in Set.Ioi 0, x * f x = ∫ x in Set.Ioi 0, x * g x` and `(+, -, +)` sign pattern on
   `(0, a)`, `(a, b)`, `(b, ∞)` with `0 ≤ a ≤ b`, we deduce stop-loss dominance on `[0, ∞)` by
   half-line affine minorants and extend to `(-∞, 0)` by reflection symmetry, concluding
   `IsCallConvexOrder`, `ConvexOrder`, and `IsConvexOrderLe`.
4. **Ratio two-crossing extraction lemmas**: extracting `(+, -, +)` crossing points on `(0, ∞)`
   from (a) a monotone truncated likelihood ratio `f / g` on `[0, b)` with `f = 0` on `[b, ∞)`,
   (b) a positive derivative of `log (f / g)` on `(0, b)`, (c) a unimodal interior-maximum ratio
   increasing on `[0, c]` and decreasing on `[c, b]`, and (d) a logarithmically concave
   likelihood ratio (`Convex.LogConcaveOn`) on `[0, b)` or `[0, ∞)`.
5. **Non-vacuity and strictness witnesses**: concrete symmetric two-crossing step-density,
   continuous monotone-ratio, and unimodal-ratio witnesses establishing strictness and
   non-reversibility.

## Main declarations

* `ProbabilityTheory.isProbabilityMeasure_volume_withDensity_ofReal`,
  `ProbabilityTheory.integrable_id_withDensity_ofReal`,
  `ProbabilityTheory.integral_id_withDensity_ofReal`,
  `ProbabilityTheory.callPriceMeasure_withDensity_ofReal`: Lebesgue-density bridge for probability
  measures, first moments, and stop-loss transforms.
* `ProbabilityTheory.setIntegral_Ioi_sub_mul_sub_nonneg_of_two_crossing`,
  `ProbabilityTheory.callPriceMeasure_withDensity_le_of_two_crossing`,
  `ProbabilityTheory.isCallConvexOrder_withDensity_of_two_crossing`,
  `ProbabilityTheory.convexOrder_withDensity_of_two_crossing`,
  `ProbabilityTheory.isConvexOrderLe_withDensity_of_two_crossing`: general `(+, -, +)` two-crossing
  convex-order criteria.
* `ProbabilityTheory.setIntegral_Ioi_sub_mul_sub_nonneg_of_even_two_crossing`,
  `ProbabilityTheory.callPriceMeasure_withDensity_le_of_even_two_crossing`,
  `ProbabilityTheory.isCallConvexOrder_withDensity_of_even_two_crossing`,
  `ProbabilityTheory.convexOrder_withDensity_of_even_two_crossing`,
  `ProbabilityTheory.isConvexOrderLe_withDensity_of_even_two_crossing`: symmetric half-line
  `(+, -, +)` two-crossing convex-order criteria.
* `ProbabilityTheory.exists_two_crossing_of_monotoneOn_ratio`,
  `ProbabilityTheory.exists_two_crossing_of_monotoneOn_ratio_of_integral_eq`,
  `ProbabilityTheory.exists_two_crossing_of_deriv_log_ratio_pos`,
  `ProbabilityTheory.exists_two_crossing_of_unimodal_ratio`,
  `ProbabilityTheory.exists_two_crossing_of_logConcaveOn_ratio_trunc`,
  `ProbabilityTheory.exists_two_crossing_of_logConcaveOn_ratio`,
  `ProbabilityTheory.convexOrder_withDensity_of_even_monotoneOn_ratio`,
  `ProbabilityTheory.convexOrder_withDensity_of_even_logConcaveOn_ratio`: ratio two-crossing
  extraction and convex-order corollaries.
* `ProbabilityTheory.exists_ne_convexOrder_withDensity_even_step`,
  `ProbabilityTheory.exists_ne_convexOrder_withDensity_monotone_ratio`,
  `ProbabilityTheory.exists_two_crossing_unimodal_ratio_witness`: concrete non-vacuity and
  non-reversibility witnesses.
-/

public section

noncomputable section

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### 1. Lebesgue-density bridge for probability measures and stop-loss transforms -/

section DensityBridge

private lemma integrable_of_integral_eq_one {f : ℝ → ℝ} (hf1 : ∫ x, f x = 1) :
    Integrable f := by
  by_contra h
  rw [integral_undef h] at hf1
  exact zero_ne_one hf1

private lemma aemeasurable_ennreal_ofReal_of_integrable {f : ℝ → ℝ} (hf : Integrable f) :
    AEMeasurable (ENNReal.ofReal ∘ f) volume :=
  ENNReal.continuous_ofReal.measurable.comp_aemeasurable hf.aestronglyMeasurable.aemeasurable

private lemma integrable_mul_of_integrable_abs {f : ℝ → ℝ} (hf : Integrable f)
    (hxf : Integrable (fun x ↦ |x| * f x)) : Integrable (fun x ↦ x * f x) := by
  refine hxf.norm.mono' (continuous_id.aestronglyMeasurable.mul hf.aestronglyMeasurable)
    (ae_of_all volume fun x ↦ ?_)
  simp [Real.norm_eq_abs]

private lemma integrable_callPayoff_mul_of_integrable {f : ℝ → ℝ} (hf : Integrable f)
    (hxf : Integrable (fun x ↦ |x| * f x)) (t : ℝ) :
    Integrable (fun x ↦ callPayoff t x * f x) := by
  refine (hf.norm.const_mul |t|).add hxf.norm |>.mono'
    ((lipschitzWith_one_callPayoff_right t).continuous.aestronglyMeasurable.mul
      hf.aestronglyMeasurable)
    (ae_of_all volume fun x ↦ ?_)
  have hcp : |callPayoff t x| ≤ |t| + |x| := by
    rw [callPayoff_apply, abs_of_nonneg (le_max_right _ _)]
    exact max_le (by linarith [le_abs_self x, neg_abs_le t]) (by positivity)
  rw [Real.norm_eq_abs, abs_mul]
  calc |callPayoff t x| * |f x| ≤ (|t| + |x|) * |f x| :=
        mul_le_mul_of_nonneg_right hcp (abs_nonneg _)
    _ = |t| * ‖f x‖ + ‖|x| * f x‖ := by
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_abs]; ring

private lemma setIntegral_pos_of_posOn_Ioo {h : ℝ → ℝ} {S : Set ℝ} (hS : MeasurableSet S)
    {c d : ℝ} (hcd : c < d) (hsub : Set.Ioo c d ⊆ S)
    (hnn : ∀ x ∈ S, 0 ≤ h x) (hpos : ∀ x ∈ Set.Ioo c d, 0 < h x)
    (hint : IntegrableOn h S) : 0 < ∫ x in S, h x := by
  rw [setIntegral_pos_iff_support_of_nonneg_ae (ae_restrict_of_forall_mem hS hnn) hint]
  calc 0 < volume (Set.Ioo c d) := by rw [Real.volume_Ioo]; simp [hcd]
    _ ≤ volume (Function.support h ∩ S) :=
      measure_mono fun x hx ↦ ⟨ne_of_gt (hpos x hx), hsub hx⟩

/-- If `f : ℝ → ℝ` is nonnegative everywhere and satisfies `∫ x, f x = 1`, then
`volume.withDensity (ENNReal.ofReal ∘ f)` is a Borel probability measure on `ℝ`. -/
theorem isProbabilityMeasure_volume_withDensity_ofReal {f : ℝ → ℝ} (hf_nonneg : ∀ x, 0 ≤ f x)
    (hf1 : ∫ x, f x = 1) : IsProbabilityMeasure (volume.withDensity (ENNReal.ofReal ∘ f)) := by
  have hf_int : Integrable f := integrable_of_integral_eq_one hf1
  refine ⟨?_⟩
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hlin := ofReal_integral_eq_lintegral_ofReal hf_int (ae_of_all volume hf_nonneg)
  rw [hf1, ENNReal.ofReal_one] at hlin
  exact hlin.symm

/-- If `f : ℝ → ℝ` is nonnegative, integrable, and satisfies `Integrable (fun x ↦ |x| * f x)`,
then the identity map `id : ℝ → ℝ` is integrable with respect to
`volume.withDensity (ENNReal.ofReal ∘ f)`. -/
theorem integrable_id_withDensity_ofReal {f : ℝ → ℝ} (hf_nonneg : ∀ x, 0 ≤ f x)
    (hf_int : Integrable f) (hxf : Integrable (fun x ↦ |x| * f x)) :
    Integrable id (volume.withDensity (ENNReal.ofReal ∘ f)) := by
  rw [integrable_withDensity_iff_integrable_smul₀'
    (aemeasurable_ennreal_ofReal_of_integrable hf_int)
    (ae_of_all volume fun x ↦ ENNReal.ofReal_lt_top)]
  have heq : (fun x : ℝ ↦ ((ENNReal.ofReal ∘ f) x).toReal • id x) = fun x ↦ x * f x := by
    ext x
    simp [ENNReal.toReal_ofReal (hf_nonneg x), smul_eq_mul, mul_comm]
  rw [heq]
  exact integrable_mul_of_integrable_abs hf_int hxf

/-- First moment identity for `volume.withDensity (ENNReal.ofReal ∘ f)`: when `0 ≤ f` and
`Integrable f`, `∫ x, x ∂(volume.withDensity (ENNReal.ofReal ∘ f)) = ∫ x, x * f x`. -/
theorem integral_id_withDensity_ofReal {f : ℝ → ℝ} (hf_nonneg : ∀ x, 0 ≤ f x)
    (hf_int : Integrable f) :
    ∫ x, x ∂(volume.withDensity (ENNReal.ofReal ∘ f)) = ∫ x, x * f x := by
  rw [integral_withDensity_eq_integral_toReal_smul₀
    (aemeasurable_ennreal_ofReal_of_integrable hf_int)
    (ae_of_all volume fun x ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all volume fun x ↦ ?_)
  simp [ENNReal.toReal_ofReal (hf_nonneg x), smul_eq_mul, mul_comm]

/-- Stop-loss call-price representation for `volume.withDensity (ENNReal.ofReal ∘ f)`:
`callPriceMeasure (volume.withDensity (ENNReal.ofReal ∘ f)) t` equals
`∫ x in Set.Ioi t, (x - t) * f x`. -/
theorem callPriceMeasure_withDensity_ofReal {f : ℝ → ℝ} (hf_nonneg : ∀ x, 0 ≤ f x)
    (hf_int : Integrable f) (t : ℝ) :
    callPriceMeasure (volume.withDensity (ENNReal.ofReal ∘ f)) t =
      ∫ x in Set.Ioi t, (x - t) * f x := by
  rw [callPriceMeasure_apply, integral_withDensity_eq_integral_toReal_smul₀
    (aemeasurable_ennreal_ofReal_of_integrable hf_int)
    (ae_of_all volume fun x ↦ ENNReal.ofReal_lt_top)]
  have h1 : (fun x : ℝ ↦ ((ENNReal.ofReal ∘ f) x).toReal • callPayoff t x) =
      fun x ↦ callPayoff t x * f x := by
    ext x
    simp [ENNReal.toReal_ofReal (hf_nonneg x), smul_eq_mul, mul_comm]
  have h2 : (fun x : ℝ ↦ callPayoff t x * f x) =
      (Set.Ioi t).indicator (fun x ↦ (x - t) * f x) := by
    ext x
    by_cases hx : t < x
    · rw [Set.indicator_of_mem hx, callPayoff_of_ge hx.le]
    · rw [Set.indicator_of_notMem hx, callPayoff_of_le (not_lt.mp hx), zero_mul]
  rw [h1, h2, integral_indicator measurableSet_Ioi]

private lemma integral_callPayoff_mul_eq_setIntegral_Ioi (h : ℝ → ℝ) (t : ℝ) :
    ∫ x, callPayoff t x * h x = ∫ x in Set.Ioi t, (x - t) * h x := by
  have heq : (fun x : ℝ ↦ callPayoff t x * h x) =
      (Set.Ioi t).indicator (fun x ↦ (x - t) * h x) := by
    ext x
    by_cases hx : t < x
    · rw [Set.indicator_of_mem hx, callPayoff_of_ge hx.le]
    · rw [Set.indicator_of_notMem hx, callPayoff_of_le (not_lt.mp hx), zero_mul]
  rw [heq, integral_indicator measurableSet_Ioi]

end DensityBridge

/-! ### 2. General `(+, -, +)` two-crossing convex-order criterion -/

section GeneralTwoCrossing

private lemma affine_minorant_two_crossing_nonneg {f g : ℝ → ℝ} {a b t : ℝ} (hab : a ≤ b)
    (hleft : ∀ x < a, f x ≤ g x)
    (hmid : ∀ x ∈ Set.Ioo a b, g x ≤ f x)
    (hright : ∀ x > b, f x ≤ g x) :
    ∃ c₀ c₁ : ℝ, ∀ x : ℝ, 0 ≤ (callPayoff t x - (c₀ + c₁ * x)) * (g x - f x) := by
  by_cases htb : b ≤ t
  · refine ⟨0, 0, fun x ↦ ?_⟩
    rcases le_or_gt x t with hxt | htx
    · rw [callPayoff_of_le hxt]; simp
    · simp only [zero_add, zero_mul, sub_zero]
      exact mul_nonneg (callPayoff_nonneg t x) (sub_nonneg.mpr (hright x (htb.trans_lt htx)))
  · push Not at htb
    by_cases hta : t ≤ a
    · refine ⟨-t, 1, fun x ↦ ?_⟩
      rcases lt_or_ge x t with hxt | htx
      · rw [callPayoff_of_le hxt.le]
        exact mul_nonneg (by linarith) (sub_nonneg.mpr (hleft x (hxt.trans_le hta)))
      · rw [callPayoff_of_ge htx, show x - t - (-t + 1 * x) = 0 by ring, zero_mul]
    · push Not at hta
      have hba : 0 < b - a := by linarith
      let lam : ℝ := (b - t) / (b - a)
      have hlam : 0 < lam := div_pos (by linarith) hba
      have h1mlam : 0 < 1 - lam := by
        rw [show 1 - lam = (t - a) / (b - a) by dsimp only [lam]; field_simp; ring]
        exact div_pos (by linarith) hba
      refine ⟨-(lam * a), lam, fun x ↦ ?_⟩
      have hsec : x - t - (-(lam * a) + lam * x) = (1 - lam) * (x - b) := by
        dsimp only [lam]; field_simp; ring
      rcases lt_trichotomy x a with hxa | rfl | hax
      · rw [callPayoff_of_le (hxa.le.trans hta.le),
          show 0 - (-(lam * a) + lam * x) = lam * (a - x) by ring]
        exact mul_nonneg (mul_nonneg hlam.le (sub_nonneg.mpr hxa.le))
          (sub_nonneg.mpr (hleft x hxa))
      · rw [callPayoff_of_le hta.le,
          show 0 - (-(lam * x) + lam * x) = 0 by ring, zero_mul]
      · rcases lt_trichotomy x b with hxb | rfl | hbx
        · have hnp : callPayoff t x - (-(lam * a) + lam * x) ≤ 0 := by
            rcases le_or_gt x t with hxt | htx
            · rw [callPayoff_of_le hxt,
                show 0 - (-(lam * a) + lam * x) = -(lam * (x - a)) by ring]
              exact neg_nonpos.mpr (mul_nonneg hlam.le (sub_nonneg.mpr hax.le))
            · rw [callPayoff_of_ge htx.le, hsec]
              exact mul_nonpos_of_nonneg_of_nonpos h1mlam.le (sub_nonpos.mpr hxb.le)
          exact mul_nonneg_of_nonpos_of_nonpos hnp (sub_nonpos.mpr (hmid x ⟨hax, hxb⟩))
        · rw [callPayoff_of_ge htb.le, hsec, sub_self, mul_zero, zero_mul]
        · rw [callPayoff_of_ge (htb.le.trans hbx.le), hsec]
          exact mul_nonneg (mul_nonneg h1mlam.le (sub_nonneg.mpr hbx.le))
            (sub_nonneg.mpr (hright x hbx))

/-- **General continuous `(+, -, +)` stop-loss nonnegativity**: if integrable functions
`f, g : ℝ → ℝ` have equal total integrals, integrable first absolute moments, equal means, and
satisfy the `(+, -, +)` sign pattern across `a ≤ b`, then
`0 ≤ ∫ x in Set.Ioi t, (x - t) * (g x - f x)` for every `t : ℝ`. -/
theorem setIntegral_Ioi_sub_mul_sub_nonneg_of_two_crossing {f g : ℝ → ℝ}
    (hf_int : Integrable f) (hg_int : Integrable g) (hmass : ∫ x, f x = ∫ x, g x)
    (hxf : Integrable (fun x ↦ |x| * f x)) (hxg : Integrable (fun x ↦ |x| * g x))
    (hmean : ∫ x, x * f x = ∫ x, x * g x)
    {a b : ℝ} (hab : a ≤ b)
    (hleft : ∀ x < a, f x ≤ g x)
    (hmid : ∀ x ∈ Set.Ioo a b, g x ≤ f x)
    (hright : ∀ x > b, f x ≤ g x) (t : ℝ) :
    0 ≤ ∫ x in Set.Ioi t, (x - t) * (g x - f x) := by
  obtain ⟨c₀, c₁, hnn⟩ := affine_minorant_two_crossing_nonneg hab hleft hmid hright (t := t)
  have hmf := integrable_mul_of_integrable_abs hf_int hxf
  have hmg := integrable_mul_of_integrable_abs hg_int hxg
  have hint_sub : Integrable (fun x ↦ callPayoff t x * (g x - f x)) :=
    ((integrable_callPayoff_mul_of_integrable hg_int hxg t).sub
      (integrable_callPayoff_mul_of_integrable hf_int hxf t)).congr
      (ae_of_all volume fun x ↦ by dsimp only [Pi.sub_apply]; ring)
  have haff_c₀ : Integrable (fun x ↦ c₀ * (g x - f x)) := (hg_int.sub hf_int).const_mul c₀
  have haff_c₁ : Integrable (fun x ↦ c₁ * (x * g x - x * f x)) :=
    (hmg.sub hmf).const_mul c₁
  have haff_eq : (fun x ↦ (c₀ + c₁ * x) * (g x - f x)) =
      fun x ↦ c₀ * (g x - f x) + c₁ * (x * g x - x * f x) := by ext x; ring
  have hint_aff : Integrable (fun x ↦ (c₀ + c₁ * x) * (g x - f x)) :=
    haff_eq ▸ haff_c₀.add haff_c₁
  have haff_zero : ∫ x, (c₀ + c₁ * x) * (g x - f x) = 0 := by
    rw [haff_eq, integral_add haff_c₀ haff_c₁, integral_const_mul,
      integral_sub hg_int hf_int, hmass, sub_self, mul_zero,
      integral_const_mul, integral_sub hmg hmf, hmean, sub_self, mul_zero, add_zero]
  have hnonneg : 0 ≤ ∫ x, (callPayoff t x - (c₀ + c₁ * x)) * (g x - f x) :=
    integral_nonneg hnn
  have hdiff : (fun x ↦ (callPayoff t x - (c₀ + c₁ * x)) * (g x - f x)) =
      fun x ↦ callPayoff t x * (g x - f x) - (c₀ + c₁ * x) * (g x - f x) := by ext x; ring
  rwa [hdiff, integral_sub hint_sub hint_aff, haff_zero, sub_zero,
    integral_callPayoff_mul_eq_setIntegral_Ioi] at hnonneg

private lemma callPriceMeasure_withDensity_le_of_nonneg_setIntegral {f g : ℝ → ℝ}
    (hf_nonneg : ∀ x, 0 ≤ f x) (hg_nonneg : ∀ x, 0 ≤ g x)
    (hf_int : Integrable f) (hg_int : Integrable g)
    (hxf : Integrable (fun x ↦ |x| * f x)) (hxg : Integrable (fun x ↦ |x| * g x))
    {t : ℝ} (hnn : 0 ≤ ∫ x in Set.Ioi t, (x - t) * (g x - f x)) :
    callPriceMeasure (volume.withDensity (ENNReal.ofReal ∘ f)) t ≤
      callPriceMeasure (volume.withDensity (ENNReal.ofReal ∘ g)) t := by
  rw [callPriceMeasure_withDensity_ofReal hf_nonneg hf_int,
    callPriceMeasure_withDensity_ofReal hg_nonneg hg_int]
  have hint_on {h : ℝ → ℝ} (hh : Integrable h) (hxh : Integrable (fun x ↦ |x| * h x)) :
      IntegrableOn (fun x ↦ (x - t) * h x) (Set.Ioi t) :=
    (integrable_callPayoff_mul_of_integrable hh hxh t).integrableOn.congr_fun
      (fun x hx ↦ by dsimp only; rw [callPayoff_of_ge (Set.mem_Ioi.mp hx).le]) measurableSet_Ioi
  have hsub : (fun x : ℝ ↦ (x - t) * (g x - f x)) =
      fun x ↦ (x - t) * g x - (x - t) * f x := by ext x; ring
  rw [hsub, integral_sub (hint_on hg_int hxg) (hint_on hf_int hxf)] at hnn
  linarith

/-- Under the hypotheses of `setIntegral_Ioi_sub_mul_sub_nonneg_of_two_crossing` for nonnegative
densities `f, g : ℝ → ℝ`, `callPriceMeasure μ t ≤ callPriceMeasure ν t` holds for every
`t : ℝ`, where `μ = volume.withDensity (ENNReal.ofReal ∘ f)` and
`ν = volume.withDensity (ENNReal.ofReal ∘ g)`. -/
theorem callPriceMeasure_withDensity_le_of_two_crossing {f g : ℝ → ℝ}
    (hf_nonneg : ∀ x, 0 ≤ f x) (hg_nonneg : ∀ x, 0 ≤ g x)
    (hf_int : Integrable f) (hg_int : Integrable g) (hmass : ∫ x, f x = ∫ x, g x)
    (hxf : Integrable (fun x ↦ |x| * f x)) (hxg : Integrable (fun x ↦ |x| * g x))
    (hmean : ∫ x, x * f x = ∫ x, x * g x)
    {a b : ℝ} (hab : a ≤ b)
    (hleft : ∀ x < a, f x ≤ g x)
    (hmid : ∀ x ∈ Set.Ioo a b, g x ≤ f x)
    (hright : ∀ x > b, f x ≤ g x) (t : ℝ) :
    callPriceMeasure (volume.withDensity (ENNReal.ofReal ∘ f)) t ≤
      callPriceMeasure (volume.withDensity (ENNReal.ofReal ∘ g)) t :=
  callPriceMeasure_withDensity_le_of_nonneg_setIntegral hf_nonneg hg_nonneg hf_int hg_int hxf hxg
    (setIntegral_Ioi_sub_mul_sub_nonneg_of_two_crossing hf_int hg_int hmass hxf hxg hmean hab
      hleft hmid hright t)

/-- **General continuous `(+, -, +)` two-crossing criterion for `IsCallConvexOrder`**:
nonnegative probability densities `f, g : ℝ → ℝ` with equal means and `(+, -, +)` sign pattern
for `g - f` across `a ≤ b` satisfy
`IsCallConvexOrder (volume.withDensity (ENNReal.ofReal ∘ f))
(volume.withDensity (ENNReal.ofReal ∘ g))`. -/
theorem isCallConvexOrder_withDensity_of_two_crossing {f g : ℝ → ℝ}
    (hf_nonneg : ∀ x, 0 ≤ f x) (hg_nonneg : ∀ x, 0 ≤ g x)
    (hf1 : ∫ x, f x = 1) (hg1 : ∫ x, g x = 1)
    (hxf : Integrable (fun x ↦ |x| * f x)) (hxg : Integrable (fun x ↦ |x| * g x))
    (hmean : ∫ x, x * f x = ∫ x, x * g x)
    {a b : ℝ} (hab : a ≤ b)
    (hleft : ∀ x < a, f x ≤ g x)
    (hmid : ∀ x ∈ Set.Ioo a b, g x ≤ f x)
    (hright : ∀ x > b, f x ≤ g x) :
    IsCallConvexOrder (volume.withDensity (ENNReal.ofReal ∘ f))
      (volume.withDensity (ENNReal.ofReal ∘ g)) := by
  have hf_int : Integrable f := integrable_of_integral_eq_one hf1
  have hg_int : Integrable g := integrable_of_integral_eq_one hg1
  have : IsProbabilityMeasure (volume.withDensity (ENNReal.ofReal ∘ f)) :=
    isProbabilityMeasure_volume_withDensity_ofReal hf_nonneg hf1
  have : IsProbabilityMeasure (volume.withDensity (ENNReal.ofReal ∘ g)) :=
    isProbabilityMeasure_volume_withDensity_ofReal hg_nonneg hg1
  rw [isCallConvexOrder_iff]
  refine ⟨integrable_id_withDensity_ofReal hf_nonneg hf_int hxf,
    integrable_id_withDensity_ofReal hg_nonneg hg_int hxg, ?_, fun t ↦ ?_⟩
  · rw [integral_id_withDensity_ofReal hf_nonneg hf_int,
      integral_id_withDensity_ofReal hg_nonneg hg_int, hmean]
  · exact callPriceMeasure_withDensity_le_of_two_crossing hf_nonneg hg_nonneg hf_int hg_int
      (hf1.trans hg1.symm) hxf hxg hmean hab hleft hmid hright t

/-- **General continuous `(+, -, +)` two-crossing criterion for `ConvexOrder`**:
under the hypotheses of `isCallConvexOrder_withDensity_of_two_crossing`,
`ConvexOrder (volume.withDensity (ENNReal.ofReal ∘ f))
(volume.withDensity (ENNReal.ofReal ∘ g))`. -/
theorem convexOrder_withDensity_of_two_crossing {f g : ℝ → ℝ}
    (hf_nonneg : ∀ x, 0 ≤ f x) (hg_nonneg : ∀ x, 0 ≤ g x)
    (hf1 : ∫ x, f x = 1) (hg1 : ∫ x, g x = 1)
    (hxf : Integrable (fun x ↦ |x| * f x)) (hxg : Integrable (fun x ↦ |x| * g x))
    (hmean : ∫ x, x * f x = ∫ x, x * g x)
    {a b : ℝ} (hab : a ≤ b)
    (hleft : ∀ x < a, f x ≤ g x)
    (hmid : ∀ x ∈ Set.Ioo a b, g x ≤ f x)
    (hright : ∀ x > b, f x ≤ g x) :
    ConvexOrder (volume.withDensity (ENNReal.ofReal ∘ f))
      (volume.withDensity (ENNReal.ofReal ∘ g)) := by
  have := isProbabilityMeasure_volume_withDensity_ofReal hf_nonneg hf1
  have := isProbabilityMeasure_volume_withDensity_ofReal hg_nonneg hg1
  exact (isCallConvexOrder_withDensity_of_two_crossing hf_nonneg hg_nonneg hf1 hg1 hxf hxg
    hmean hab hleft hmid hright).convexOrder

/-- **General continuous `(+, -, +)` two-crossing criterion for `IsConvexOrderLe`**:
under the hypotheses of `isCallConvexOrder_withDensity_of_two_crossing`,
`IsConvexOrderLe (volume.withDensity (ENNReal.ofReal ∘ f))
(volume.withDensity (ENNReal.ofReal ∘ g))`. -/
theorem isConvexOrderLe_withDensity_of_two_crossing {f g : ℝ → ℝ}
    (hf_nonneg : ∀ x, 0 ≤ f x) (hg_nonneg : ∀ x, 0 ≤ g x)
    (hf1 : ∫ x, f x = 1) (hg1 : ∫ x, g x = 1)
    (hxf : Integrable (fun x ↦ |x| * f x)) (hxg : Integrable (fun x ↦ |x| * g x))
    (hmean : ∫ x, x * f x = ∫ x, x * g x)
    {a b : ℝ} (hab : a ≤ b)
    (hleft : ∀ x < a, f x ≤ g x)
    (hmid : ∀ x ∈ Set.Ioo a b, g x ≤ f x)
    (hright : ∀ x > b, f x ≤ g x) :
    IsConvexOrderLe (volume.withDensity (ENNReal.ofReal ∘ f))
      (volume.withDensity (ENNReal.ofReal ∘ g)) := by
  have := isProbabilityMeasure_volume_withDensity_ofReal hf_nonneg hf1
  have := isProbabilityMeasure_volume_withDensity_ofReal hg_nonneg hg1
  exact (isCallConvexOrder_withDensity_of_two_crossing hf_nonneg hg_nonneg hf1 hg1 hxf hxg
    hmean hab hleft hmid hright).isConvexOrderLe

end GeneralTwoCrossing

/-! ### 3. Symmetric half-line `(+, -, +)` two-crossing criterion -/

section SymmetricTwoCrossing

private lemma setIntegral_Iio_zero_eq_Ioi_of_even {h : ℝ → ℝ} (heven : ∀ x, h (-x) = h x) :
    ∫ x in Set.Iio 0, h x = ∫ x in Set.Ioi 0, h x := by
  have hmp := Measure.measurePreserving_neg (volume : Measure ℝ)
  have hpre : Neg.neg ⁻¹' Set.Ioi (0 : ℝ) = Set.Iio 0 := by ext x; simp
  have hcomp :=
    hmp.setIntegral_preimage_emb (MeasurableEquiv.neg ℝ).measurableEmbedding h (Set.Ioi 0)
  change ∫ x in Neg.neg ⁻¹' Set.Ioi (0 : ℝ), h (-x) = ∫ x in Set.Ioi 0, h x at hcomp
  rw [hpre] at hcomp
  simpa only [heven] using hcomp

private lemma setIntegral_Ioi_zero_of_even {h : ℝ → ℝ} (hh : Integrable h)
    (heven : ∀ x, h (-x) = h x) :
    2 * ∫ x in Set.Ioi 0, h x = ∫ x, h x := by
  have h1 : ∫ x in Set.Iic (0 : ℝ), h x = ∫ x in Set.Iio 0, h x :=
    setIntegral_congr_set Iio_ae_eq_Iic.symm
  have hsplit := integral_add_compl (s := Set.Iic (0 : ℝ)) measurableSet_Iic hh
  rw [Set.compl_Iic, h1, setIntegral_Iio_zero_eq_Ioi_of_even heven] at hsplit
  linarith

private lemma integral_mul_eq_zero_of_even {h : ℝ → ℝ}
    (heven : ∀ x, h (-x) = h x) :
    ∫ x, x * h x = 0 := by
  have heq : ∫ x, (-x) * h (-x) = ∫ x, x * h x :=
    integral_neg_eq_self (fun x ↦ x * h x) volume
  have hneg : ∫ x, (-x) * h (-x) = - ∫ x, x * h x := by
    have : (fun x : ℝ ↦ (-x) * h (-x)) = fun x ↦ -(x * h x) := by
      ext x; rw [heven x]; ring
    rw [this, integral_neg]
  linarith

private lemma setIntegral_Ioi_affine_nonneg_of_even_two_crossing {f g : ℝ → ℝ}
    (hf_int : Integrable f) (hg_int : Integrable g)
    (hf_even : ∀ x, f (-x) = f x) (hg_even : ∀ x, g (-x) = g x)
    (hmass : ∫ x, f x = ∫ x, g x)
    (hxf : Integrable (fun x ↦ |x| * f x)) (hxg : Integrable (fun x ↦ |x| * g x))
    (hmean_half : ∫ x in Set.Ioi 0, x * f x = ∫ x in Set.Ioi 0, x * g x)
    {a b : ℝ} (ha0 : 0 ≤ a) (hab : a ≤ b)
    (hleft : ∀ x ∈ Set.Ioo 0 a, f x ≤ g x)
    (hmid : ∀ x ∈ Set.Ioo a b, g x ≤ f x)
    (hright : ∀ x > b, f x ≤ g x) {t : ℝ} (ht0 : 0 ≤ t) :
    0 ≤ ∫ x in Set.Ioi t, (x - t) * (g x - f x) := by
  have hcall_f := integrable_callPayoff_mul_of_integrable hf_int hxf t
  have hcall_g := integrable_callPayoff_mul_of_integrable hg_int hxg t
  have hmf := integrable_mul_of_integrable_abs hf_int hxf
  have hmg := integrable_mul_of_integrable_abs hg_int hxg
  have hhalf_mass : ∫ x in Set.Ioi 0, (g x - f x) = 0 := by
    rw [integral_sub hg_int.integrableOn hf_int.integrableOn]
    have hsf := setIntegral_Ioi_zero_of_even hf_int hf_even
    have hsg := setIntegral_Ioi_zero_of_even hg_int hg_even
    linarith
  have hIoi_eq : ∫ x in Set.Ioi t, (x - t) * (g x - f x) =
      ∫ x in Set.Ioi 0, callPayoff t x * (g x - f x) := by
    rw [← integral_callPayoff_mul_eq_setIntegral_Ioi]
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
      rw [callPayoff_of_le ((not_lt.mp hx).trans ht0), zero_mul]).symm
  let f' : ℝ → ℝ := fun x ↦ if 0 < x then f x else g x
  obtain ⟨c₀, c₁, hnn'⟩ := affine_minorant_two_crossing_nonneg (f := f') (g := g) hab
    (fun x hxa ↦ by
      dsimp only [f']; split_ifs with hx0
      · exact hleft x ⟨hx0, hxa⟩
      · exact le_rfl)
    (fun x hx ↦ by
      dsimp only [f']
      rw [ite_eq_left_iff.mpr fun h ↦ absurd (ha0.trans_lt hx.1) h]; exact hmid x hx)
    (fun x hx ↦ by
      dsimp only [f']
      rw [ite_eq_left_iff.mpr fun h ↦ absurd (ha0.trans_lt (hab.trans_lt hx)) h]
      exact hright x hx) (t := t)
  have hnn : ∀ x ∈ Set.Ioi (0 : ℝ), 0 ≤ (callPayoff t x - (c₀ + c₁ * x)) * (g x - f x) :=
    fun x hx ↦ by
      have hx' := hnn' x
      dsimp only [f'] at hx'
      rwa [ite_eq_left_iff.mpr fun h ↦ absurd (Set.mem_Ioi.mp hx) h] at hx'
  have hint_sub : IntegrableOn (fun x ↦ callPayoff t x * (g x - f x)) (Set.Ioi 0) :=
    ((hcall_g.sub hcall_f).congr (ae_of_all volume fun x ↦
      show callPayoff t x * g x - callPayoff t x * f x =
        callPayoff t x * (g x - f x) by ring)).integrableOn
  have haff1 : IntegrableOn (fun x ↦ c₀ * (g x - f x)) (Set.Ioi 0) :=
    ((hg_int.sub hf_int).const_mul c₀).integrableOn
  have haff2 : IntegrableOn (fun x ↦ c₁ * (x * g x - x * f x)) (Set.Ioi 0) :=
    ((hmg.sub hmf).const_mul c₁).integrableOn
  have heq : (fun x ↦ (c₀ + c₁ * x) * (g x - f x)) =
      fun x ↦ c₀ * (g x - f x) + c₁ * (x * g x - x * f x) := by ext x; ring
  have hint_aff : IntegrableOn (fun x ↦ (c₀ + c₁ * x) * (g x - f x)) (Set.Ioi 0) :=
    heq ▸ haff1.add haff2
  have haff_zero : ∫ x in Set.Ioi 0, (c₀ + c₁ * x) * (g x - f x) = 0 := by
    rw [heq, integral_add haff1 haff2, integral_const_mul, hhalf_mass, mul_zero,
      integral_const_mul, integral_sub hmg.integrableOn hmf.integrableOn, hmean_half,
      sub_self, mul_zero, add_zero]
  have hnonneg : 0 ≤ ∫ x in Set.Ioi 0, (callPayoff t x - (c₀ + c₁ * x)) * (g x - f x) :=
    setIntegral_nonneg measurableSet_Ioi hnn
  have hdiff : (fun x ↦ (callPayoff t x - (c₀ + c₁ * x)) * (g x - f x)) =
      fun x ↦ callPayoff t x * (g x - f x) - (c₀ + c₁ * x) * (g x - f x) := by ext x; ring
  rw [hdiff, integral_sub hint_sub hint_aff, haff_zero, sub_zero, ← hIoi_eq] at hnonneg
  exact hnonneg

/-- **Symmetric half-line `(+, -, +)` stop-loss nonnegativity**: if even integrable functions
`f, g : ℝ → ℝ` have equal total integrals, integrable first absolute moments, equal half-line
first moments `∫ x in Set.Ioi 0, x * f x = ∫ x in Set.Ioi 0, x * g x`, and satisfy the
`(+, -, +)` sign pattern on `(0, a)`, `(a, b)`, `(b, ∞)` with `0 ≤ a ≤ b`, then
`0 ≤ ∫ x in Set.Ioi t, (x - t) * (g x - f x)` for every `t : ℝ`. -/
theorem setIntegral_Ioi_sub_mul_sub_nonneg_of_even_two_crossing {f g : ℝ → ℝ}
    (hf_int : Integrable f) (hg_int : Integrable g)
    (hf_even : ∀ x, f (-x) = f x) (hg_even : ∀ x, g (-x) = g x)
    (hmass : ∫ x, f x = ∫ x, g x)
    (hxf : Integrable (fun x ↦ |x| * f x)) (hxg : Integrable (fun x ↦ |x| * g x))
    (hmean_half : ∫ x in Set.Ioi 0, x * f x = ∫ x in Set.Ioi 0, x * g x)
    {a b : ℝ} (ha0 : 0 ≤ a) (hab : a ≤ b)
    (hleft : ∀ x ∈ Set.Ioo 0 a, f x ≤ g x)
    (hmid : ∀ x ∈ Set.Ioo a b, g x ≤ f x)
    (hright : ∀ x > b, f x ≤ g x) (t : ℝ) :
    0 ≤ ∫ x in Set.Ioi t, (x - t) * (g x - f x) := by
  rcases le_or_gt 0 t with ht0 | ht0
  · exact setIntegral_Ioi_affine_nonneg_of_even_two_crossing hf_int hg_int hf_even hg_even
      hmass hxf hxg hmean_half ha0 hab hleft hmid hright ht0
  · have hpos := setIntegral_Ioi_affine_nonneg_of_even_two_crossing hf_int hg_int hf_even hg_even
      hmass hxf hxg hmean_half ha0 hab hleft hmid hright (by linarith : 0 ≤ -t)
    have hsymm : ∫ x in Set.Ioi t, (x - t) * (g x - f x) =
        ∫ x in Set.Ioi (-t), (x - (-t)) * (g x - f x) := by
      rw [← integral_callPayoff_mul_eq_setIntegral_Ioi,
        ← integral_callPayoff_mul_eq_setIntegral_Ioi]
      have hcall_f := integrable_callPayoff_mul_of_integrable hf_int hxf (-t)
      have hcall_g := integrable_callPayoff_mul_of_integrable hg_int hxg (-t)
      have hmf := integrable_mul_of_integrable_abs hf_int hxf
      have hmg := integrable_mul_of_integrable_abs hg_int hxg
      have hneg_eq : ∫ x, callPayoff (-t) (-x) * (g x - f x) =
          ∫ x, callPayoff (-t) x * (g x - f x) := by
        simpa only [hf_even, hg_even] using
          integral_neg_eq_self (fun x ↦ callPayoff (-t) x * (g x - f x)) volume
      have hid : ∀ x : ℝ, callPayoff t x = callPayoff (-t) (-x) + (x - t) := fun x ↦ by
        simp only [callPayoff_apply]
        rcases le_total (x - t) 0 with h | h
        · rw [max_eq_right h, max_eq_left (by linarith : 0 ≤ -x - (-t))]; ring
        · rw [max_eq_left h, max_eq_right (by linarith : -x - (-t) ≤ 0)]; ring
      have heq_fn : (fun x : ℝ ↦ callPayoff t x * (g x - f x)) =
          fun x ↦ callPayoff (-t) (-x) * (g x - f x) + (x * (g x - f x) - t * (g x - f x)) := by
        ext x; rw [hid x]; ring
      have hint1 : Integrable (fun x ↦ callPayoff (-t) (-x) * (g x - f x)) := by
        have heven_call : (fun x ↦ callPayoff (-t) (-x) * (g x - f x)) =
            (fun y ↦ callPayoff (-t) y * (g y - f y)) ∘ Neg.neg := by
          ext x; simp [hf_even x, hg_even x]
        rw [heven_call]
        refine ((Measure.measurePreserving_neg volume).integrable_comp_emb
          (MeasurableEquiv.neg ℝ).measurableEmbedding).mpr ?_
        exact (hcall_g.sub hcall_f).congr (ae_of_all volume fun x ↦
          show callPayoff (-t) x * g x - callPayoff (-t) x * f x =
            callPayoff (-t) x * (g x - f x) by ring)
      have hint21 : Integrable (fun x ↦ x * g x - x * f x) := hmg.sub hmf
      have hint22 : Integrable (fun x ↦ t * (g x - f x)) := (hg_int.sub hf_int).const_mul t
      have heq2 : (fun x : ℝ ↦ x * (g x - f x) - t * (g x - f x)) =
          fun x ↦ (x * g x - x * f x) - t * (g x - f x) := by ext x; ring
      have hint2 : Integrable (fun x : ℝ ↦ x * (g x - f x) - t * (g x - f x)) :=
        heq2 ▸ hint21.sub hint22
      have hmean_zero : ∫ x, (x * (g x - f x) - t * (g x - f x)) = 0 := by
        rw [heq2, integral_sub hint21 hint22,
          integral_sub (f := fun x ↦ x * g x) (g := fun x ↦ x * f x) hmg hmf,
          integral_mul_eq_zero_of_even hg_even, integral_mul_eq_zero_of_even hf_even, sub_self,
          integral_const_mul, integral_sub (f := g) (g := f) hg_int hf_int, hmass, sub_self,
          mul_zero, sub_zero]
      rw [heq_fn, integral_add hint1 hint2, hmean_zero, add_zero, hneg_eq]
    linarith

/-- Under the symmetric half-line `(+, -, +)` hypotheses for even nonnegative densities
`f, g : ℝ → ℝ`, `callPriceMeasure (volume.withDensity (ENNReal.ofReal ∘ f)) t ≤
callPriceMeasure (volume.withDensity (ENNReal.ofReal ∘ g)) t` for all `t : ℝ`. -/
theorem callPriceMeasure_withDensity_le_of_even_two_crossing {f g : ℝ → ℝ}
    (hf_nonneg : ∀ x, 0 ≤ f x) (hg_nonneg : ∀ x, 0 ≤ g x)
    (hf_int : Integrable f) (hg_int : Integrable g)
    (hf_even : ∀ x, f (-x) = f x) (hg_even : ∀ x, g (-x) = g x)
    (hmass : ∫ x, f x = ∫ x, g x)
    (hxf : Integrable (fun x ↦ |x| * f x)) (hxg : Integrable (fun x ↦ |x| * g x))
    (hmean_half : ∫ x in Set.Ioi 0, x * f x = ∫ x in Set.Ioi 0, x * g x)
    {a b : ℝ} (ha0 : 0 ≤ a) (hab : a ≤ b)
    (hleft : ∀ x ∈ Set.Ioo 0 a, f x ≤ g x)
    (hmid : ∀ x ∈ Set.Ioo a b, g x ≤ f x)
    (hright : ∀ x > b, f x ≤ g x) (t : ℝ) :
    callPriceMeasure (volume.withDensity (ENNReal.ofReal ∘ f)) t ≤
      callPriceMeasure (volume.withDensity (ENNReal.ofReal ∘ g)) t :=
  callPriceMeasure_withDensity_le_of_nonneg_setIntegral hf_nonneg hg_nonneg hf_int hg_int hxf hxg
    (setIntegral_Ioi_sub_mul_sub_nonneg_of_even_two_crossing hf_int hg_int hf_even hg_even
      hmass hxf hxg hmean_half ha0 hab hleft hmid hright t)

/-- **Symmetric half-line `(+, -, +)` two-crossing criterion for `IsCallConvexOrder`**:
even nonnegative probability densities `f, g : ℝ → ℝ` with equal half-line first moments and
`(+, -, +)` sign pattern on `(0, a)`, `(a, b)`, `(b, ∞)` (`0 ≤ a ≤ b`) satisfy
`IsCallConvexOrder (volume.withDensity (ENNReal.ofReal ∘ f))
(volume.withDensity (ENNReal.ofReal ∘ g))`. -/
theorem isCallConvexOrder_withDensity_of_even_two_crossing {f g : ℝ → ℝ}
    (hf_nonneg : ∀ x, 0 ≤ f x) (hg_nonneg : ∀ x, 0 ≤ g x)
    (hf1 : ∫ x, f x = 1) (hg1 : ∫ x, g x = 1)
    (hf_even : ∀ x, f (-x) = f x) (hg_even : ∀ x, g (-x) = g x)
    (hxf : Integrable (fun x ↦ |x| * f x)) (hxg : Integrable (fun x ↦ |x| * g x))
    (hmean_half : ∫ x in Set.Ioi 0, x * f x = ∫ x in Set.Ioi 0, x * g x)
    {a b : ℝ} (ha0 : 0 ≤ a) (hab : a ≤ b)
    (hleft : ∀ x ∈ Set.Ioo 0 a, f x ≤ g x)
    (hmid : ∀ x ∈ Set.Ioo a b, g x ≤ f x)
    (hright : ∀ x > b, f x ≤ g x) :
    IsCallConvexOrder (volume.withDensity (ENNReal.ofReal ∘ f))
      (volume.withDensity (ENNReal.ofReal ∘ g)) := by
  have hf_int : Integrable f := integrable_of_integral_eq_one hf1
  have hg_int : Integrable g := integrable_of_integral_eq_one hg1
  have := isProbabilityMeasure_volume_withDensity_ofReal hf_nonneg hf1
  have := isProbabilityMeasure_volume_withDensity_ofReal hg_nonneg hg1
  rw [isCallConvexOrder_iff]
  refine ⟨integrable_id_withDensity_ofReal hf_nonneg hf_int hxf,
    integrable_id_withDensity_ofReal hg_nonneg hg_int hxg, ?_, fun t ↦ ?_⟩
  · rw [integral_id_withDensity_ofReal hf_nonneg hf_int,
      integral_id_withDensity_ofReal hg_nonneg hg_int,
      integral_mul_eq_zero_of_even hf_even,
      integral_mul_eq_zero_of_even hg_even]
  · exact callPriceMeasure_withDensity_le_of_even_two_crossing hf_nonneg hg_nonneg hf_int hg_int
      hf_even hg_even (hf1.trans hg1.symm) hxf hxg hmean_half ha0 hab hleft hmid hright t

/-- **Symmetric half-line `(+, -, +)` two-crossing criterion for `ConvexOrder`**:
under the hypotheses of `isCallConvexOrder_withDensity_of_even_two_crossing`,
`ConvexOrder (volume.withDensity (ENNReal.ofReal ∘ f))
(volume.withDensity (ENNReal.ofReal ∘ g))`. -/
theorem convexOrder_withDensity_of_even_two_crossing {f g : ℝ → ℝ}
    (hf_nonneg : ∀ x, 0 ≤ f x) (hg_nonneg : ∀ x, 0 ≤ g x)
    (hf1 : ∫ x, f x = 1) (hg1 : ∫ x, g x = 1)
    (hf_even : ∀ x, f (-x) = f x) (hg_even : ∀ x, g (-x) = g x)
    (hxf : Integrable (fun x ↦ |x| * f x)) (hxg : Integrable (fun x ↦ |x| * g x))
    (hmean_half : ∫ x in Set.Ioi 0, x * f x = ∫ x in Set.Ioi 0, x * g x)
    {a b : ℝ} (ha0 : 0 ≤ a) (hab : a ≤ b)
    (hleft : ∀ x ∈ Set.Ioo 0 a, f x ≤ g x)
    (hmid : ∀ x ∈ Set.Ioo a b, g x ≤ f x)
    (hright : ∀ x > b, f x ≤ g x) :
    ConvexOrder (volume.withDensity (ENNReal.ofReal ∘ f))
      (volume.withDensity (ENNReal.ofReal ∘ g)) := by
  have := isProbabilityMeasure_volume_withDensity_ofReal hf_nonneg hf1
  have := isProbabilityMeasure_volume_withDensity_ofReal hg_nonneg hg1
  exact (isCallConvexOrder_withDensity_of_even_two_crossing hf_nonneg hg_nonneg hf1 hg1 hf_even
    hg_even hxf hxg hmean_half ha0 hab hleft hmid hright).convexOrder

/-- **Symmetric half-line `(+, -, +)` two-crossing criterion for `IsConvexOrderLe`**:
under the hypotheses of `isCallConvexOrder_withDensity_of_even_two_crossing`,
`IsConvexOrderLe (volume.withDensity (ENNReal.ofReal ∘ f))
(volume.withDensity (ENNReal.ofReal ∘ g))`. -/
theorem isConvexOrderLe_withDensity_of_even_two_crossing {f g : ℝ → ℝ}
    (hf_nonneg : ∀ x, 0 ≤ f x) (hg_nonneg : ∀ x, 0 ≤ g x)
    (hf1 : ∫ x, f x = 1) (hg1 : ∫ x, g x = 1)
    (hf_even : ∀ x, f (-x) = f x) (hg_even : ∀ x, g (-x) = g x)
    (hxf : Integrable (fun x ↦ |x| * f x)) (hxg : Integrable (fun x ↦ |x| * g x))
    (hmean_half : ∫ x in Set.Ioi 0, x * f x = ∫ x in Set.Ioi 0, x * g x)
    {a b : ℝ} (ha0 : 0 ≤ a) (hab : a ≤ b)
    (hleft : ∀ x ∈ Set.Ioo 0 a, f x ≤ g x)
    (hmid : ∀ x ∈ Set.Ioo a b, g x ≤ f x)
    (hright : ∀ x > b, f x ≤ g x) :
    IsConvexOrderLe (volume.withDensity (ENNReal.ofReal ∘ f))
      (volume.withDensity (ENNReal.ofReal ∘ g)) := by
  have := isProbabilityMeasure_volume_withDensity_ofReal hf_nonneg hf1
  have := isProbabilityMeasure_volume_withDensity_ofReal hg_nonneg hg1
  exact (isCallConvexOrder_withDensity_of_even_two_crossing hf_nonneg hg_nonneg hf1 hg1 hf_even
    hg_even hxf hxg hmean_half ha0 hab hleft hmid hright).isConvexOrderLe

end SymmetricTwoCrossing

/-! ### 4. Ratio two-crossing extraction lemmas and log-concave ratios -/

section RatioTwoCrossing

/-- **Monotone truncated ratio two-crossing extraction**: if `0 < b`, `f = 0` on `[b, ∞)`,
`g > 0` on `[0, ∞)`, `f 0 < g 0`, `f x₀ > g x₀` at some `x₀ ∈ (0, b)`, and `x ↦ f x / g x`
is continuous and monotone on `[0, b)`, then there exists `a ∈ (0, b)` such that `f ≤ g` on
`(0, a)`, `g ≤ f` on `(a, b)`, and `f ≤ g` on `(b, ∞)`. -/
theorem exists_two_crossing_of_monotoneOn_ratio {f g : ℝ → ℝ} {b : ℝ} (hb : 0 < b)
    (hf_zero : ∀ x, b ≤ x → f x = 0)
    (hg_pos : ∀ x ∈ Set.Ici (0 : ℝ), 0 < g x)
    (h0 : f 0 < g 0)
    (hx₀ : ∃ x₀ ∈ Set.Ioo 0 b, g x₀ < f x₀)
    (hcont : ContinuousOn (fun x ↦ f x / g x) (Set.Ico 0 b))
    (hmono : MonotoneOn (fun x ↦ f x / g x) (Set.Ico 0 b)) :
    ∃ a ∈ Set.Ioo 0 b,
      (∀ x ∈ Set.Ioo 0 a, f x ≤ g x) ∧
      (∀ x ∈ Set.Ioo a b, g x ≤ f x) ∧
      (∀ x > b, f x ≤ g x) := by
  obtain ⟨x₀, hx₀_mem, hx₀_gt⟩ := hx₀
  have hr0 : f 0 / g 0 < 1 := (div_lt_one (hg_pos 0 le_rfl)).mpr h0
  have hrx₀ : 1 < f x₀ / g x₀ := (one_lt_div (hg_pos x₀ hx₀_mem.1.le)).mpr hx₀_gt
  have hivt := intermediate_value_Icc hx₀_mem.1.le
    (hcont.mono (Set.Icc_subset_Ico_right hx₀_mem.2))
  obtain ⟨a, ha_icc, ha_eq⟩ := hivt ⟨hr0.le, hrx₀.le⟩
  have ha0 : 0 < a := lt_of_le_of_ne ha_icc.1 (fun h ↦ by rw [← h] at ha_eq; linarith)
  have hax₀ : a < x₀ := lt_of_le_of_ne ha_icc.2 (fun h ↦ by rw [h] at ha_eq; linarith)
  have hab : a < b := hax₀.trans hx₀_mem.2
  refine ⟨a, ⟨ha0, hab⟩, fun x hx ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · have hx_ico : x ∈ Set.Ico 0 b := ⟨hx.1.le, hx.2.trans hab⟩
    have ha_ico : a ∈ Set.Ico 0 b := ⟨ha0.le, hab⟩
    have hle : f x / g x ≤ 1 := ha_eq ▸ hmono hx_ico ha_ico hx.2.le
    exact (div_le_one (hg_pos x hx.1.le)).mp hle
  · have hx_ico : x ∈ Set.Ico 0 b := ⟨ha0.le.trans hx.1.le, hx.2⟩
    have ha_ico : a ∈ Set.Ico 0 b := ⟨ha0.le, hab⟩
    have hge : 1 ≤ f x / g x := ha_eq ▸ hmono ha_ico hx_ico hx.1.le
    exact (one_le_div (hg_pos x (ha0.le.trans hx.1.le))).mp hge
  · rw [hf_zero x hx.le]
    exact (hg_pos x (hb.le.trans hx.le)).le

/-- Equal-integral corollary of `exists_two_crossing_of_monotoneOn_ratio`: if `f` and `g` have
equal integrals on `Set.Ioi 0`, `f = 0` on `[b, ∞)`, `g > 0` on `[0, ∞)`, `f 0 < g 0`, and
`f / g` is continuous and monotone on `[0, b)`, then `f` and `g` automatically cross above `1`
inside `(0, b)`, yielding `a ∈ (0, b)` with the `(+, -, +)` sign pattern. -/
theorem exists_two_crossing_of_monotoneOn_ratio_of_integral_eq {f g : ℝ → ℝ} {b : ℝ}
    (hb : 0 < b) (hf_int : IntegrableOn f (Set.Ioi 0)) (hg_int : IntegrableOn g (Set.Ioi 0))
    (hint_eq : ∫ x in Set.Ioi 0, f x = ∫ x in Set.Ioi 0, g x)
    (hf_zero : ∀ x, b ≤ x → f x = 0)
    (hg_pos : ∀ x ∈ Set.Ici (0 : ℝ), 0 < g x)
    (h0 : f 0 < g 0)
    (hcont : ContinuousOn (fun x ↦ f x / g x) (Set.Ico 0 b))
    (hmono : MonotoneOn (fun x ↦ f x / g x) (Set.Ico 0 b)) :
    ∃ a ∈ Set.Ioo 0 b,
      (∀ x ∈ Set.Ioo 0 a, f x ≤ g x) ∧
      (∀ x ∈ Set.Ioo a b, g x ≤ f x) ∧
      (∀ x > b, f x ≤ g x) := by
  refine exists_two_crossing_of_monotoneOn_ratio hb hf_zero hg_pos h0 ?_ hcont hmono
  by_contra! hle
  have hle_all : ∀ x ∈ Set.Ioi (0 : ℝ), f x ≤ g x := fun x hx ↦ by
    by_cases hxb : x < b
    · exact hle x ⟨hx, hxb⟩
    · rw [hf_zero x (not_lt.mp hxb)]
      exact (hg_pos x hx.le).le
  have hlt0 : f 0 / g 0 < 1 := (div_lt_one (hg_pos 0 le_rfl)).mpr h0
  have hnhds : ∀ᶠ x in 𝓝[Set.Ico 0 b] 0, f x / g x < 1 :=
    (hcont 0 ⟨le_rfl, hb⟩).tendsto (Iio_mem_nhds hlt0)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hnhds
  obtain ⟨δ, hδ_pos, hδ⟩ := hnhds
  let d : ℝ := min b δ
  have hd_pos : 0 < d := lt_min hb hδ_pos
  have hstrict : ∀ x ∈ Set.Ioo 0 d, 0 < g x - f x := fun x hx ↦ by
    have hball : dist x 0 < δ := by
      rw [dist_zero_right, Real.norm_of_nonneg hx.1.le]
      exact hx.2.trans_le (min_le_right b δ)
    have hico : x ∈ Set.Ico 0 b := ⟨hx.1.le, hx.2.trans_le (min_le_left b δ)⟩
    exact sub_pos.mpr ((div_lt_one (hg_pos x hx.1.le)).mp (hδ hball hico))
  have hpos_int : 0 < ∫ x in Set.Ioo 0 d, (g x - f x) :=
    setIntegral_pos_of_posOn_Ioo measurableSet_Ioo hd_pos Subset.rfl
      (fun x hx ↦ (hstrict x hx).le) hstrict ((hg_int.sub hf_int).mono_set Set.Ioo_subset_Ioi_self)
  have hmono_int : ∫ x in Set.Ioo 0 d, (g x - f x) ≤ ∫ x in Set.Ioi 0, (g x - f x) :=
    setIntegral_mono_set (hg_int.sub hf_int)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx ↦ sub_nonneg.mpr (hle_all x hx))
      Set.Ioo_subset_Ioi_self.eventuallySubset
  have hzero : ∫ x in Set.Ioi 0, (g x - f x) = 0 := by
    rw [integral_sub hg_int hf_int, hint_eq, sub_self]
  linarith

/-- Positive log-derivative corollary: if `0 < f x` and `0 < g x` on `[0, b)`, `f / g` is
continuous on `[0, b)`, `log (f / g)` has positive derivative on `(0, b)`, `f = 0` on `[b, ∞)`,
`f 0 < g 0`, and `∃ x₀ ∈ (0, b), g x₀ < f x₀`, then `f` and `g` satisfy the `(+, -, +)` sign
pattern on `(0, a), (a, b), (b, ∞)` for some `a ∈ (0, b)`. -/
theorem exists_two_crossing_of_deriv_log_ratio_pos {f g : ℝ → ℝ} {b : ℝ} (hb : 0 < b)
    (hf_zero : ∀ x, b ≤ x → f x = 0)
    (hf_pos : ∀ x ∈ Set.Ico (0 : ℝ) b, 0 < f x)
    (hg_pos : ∀ x ∈ Set.Ici (0 : ℝ), 0 < g x)
    (h0 : f 0 < g 0)
    (hx₀ : ∃ x₀ ∈ Set.Ioo 0 b, g x₀ < f x₀)
    (hcont : ContinuousOn (fun x ↦ f x / g x) (Set.Ico 0 b))
    (hderiv : ∀ x ∈ Set.Ioo 0 b, 0 < deriv (fun y ↦ Real.log (f y / g y)) x) :
    ∃ a ∈ Set.Ioo 0 b,
      (∀ x ∈ Set.Ioo 0 a, f x ≤ g x) ∧
      (∀ x ∈ Set.Ioo a b, g x ≤ f x) ∧
      (∀ x > b, f x ≤ g x) := by
  have hlog_cont : ContinuousOn (fun x ↦ Real.log (f x / g x)) (Set.Ico 0 b) := fun x hx ↦
    (hcont x hx).log (div_pos (hf_pos x hx) (hg_pos x hx.1)).ne'
  have hlog_mono : StrictMonoOn (fun x ↦ Real.log (f x / g x)) (Set.Ico 0 b) := by
    refine strictMonoOn_of_deriv_pos (convex_Ico 0 b) hlog_cont (fun x hx ↦ ?_)
    rw [interior_Ico] at hx
    exact hderiv x hx
  have hmono : MonotoneOn (fun x ↦ f x / g x) (Set.Ico 0 b) := fun x hx y hy hxy ↦ by
    rcases eq_or_lt_of_le hxy with rfl | hlt
    · exact le_rfl
    · exact ((Real.log_lt_log_iff (div_pos (hf_pos x hx) (hg_pos x hx.1))
        (div_pos (hf_pos y hy) (hg_pos y hy.1))).mp (hlog_mono hx hy hlt)).le
  exact exists_two_crossing_of_monotoneOn_ratio hb hf_zero hg_pos h0 hx₀ hcont hmono

/-- **Unimodal interior-maximum truncated ratio two-crossing extraction**: if `0 < c < b`,
`f = 0` on `[b, ∞)`, `g > 0` on `[0, ∞)`, `f 0 < g 0`, `g c < f c`, and `f / g` is continuous
and monotone on `[0, c]` and continuous and antitone on `[c, b]`, then there exist
`0 < a₁ < c < a₂ < b` such that `f ≤ g` on `(0, a₁)`, `g ≤ f` on `(a₁, a₂)`, and `f ≤ g` on
`(a₂, ∞)`. -/
theorem exists_two_crossing_of_unimodal_ratio {f g : ℝ → ℝ} {c b : ℝ}
    (hc0 : 0 < c) (hcb : c < b)
    (hf_zero : ∀ x, b ≤ x → f x = 0)
    (hg_pos : ∀ x ∈ Set.Ici (0 : ℝ), 0 < g x)
    (h0 : f 0 < g 0) (hc : g c < f c)
    (hcont₁ : ContinuousOn (fun x ↦ f x / g x) (Set.Icc 0 c))
    (hmono : MonotoneOn (fun x ↦ f x / g x) (Set.Icc 0 c))
    (hcont₂ : ContinuousOn (fun x ↦ f x / g x) (Set.Icc c b))
    (hanti : AntitoneOn (fun x ↦ f x / g x) (Set.Icc c b)) :
    ∃ a₁ a₂ : ℝ, 0 < a₁ ∧ a₁ < c ∧ c < a₂ ∧ a₂ < b ∧
      (∀ x ∈ Set.Ioo 0 a₁, f x ≤ g x) ∧
      (∀ x ∈ Set.Ioo a₁ a₂, g x ≤ f x) ∧
      (∀ x > a₂, f x ≤ g x) := by
  have hr0 : f 0 / g 0 < 1 := (div_lt_one (hg_pos 0 le_rfl)).mpr h0
  have hrc : 1 < f c / g c := (one_lt_div (hg_pos c hc0.le)).mpr hc
  have hrb : f b / g b = 0 := by rw [hf_zero b le_rfl, zero_div]
  obtain ⟨a₁, ha₁_icc, ha₁_eq⟩ := intermediate_value_Icc hc0.le hcont₁ ⟨hr0.le, hrc.le⟩
  have ha₁_pos : 0 < a₁ := lt_of_le_of_ne ha₁_icc.1 (fun h ↦ by rw [← h] at ha₁_eq; linarith)
  have ha₁_lt : a₁ < c := lt_of_le_of_ne ha₁_icc.2 (fun h ↦ by rw [h] at ha₁_eq; linarith)
  obtain ⟨a₂, ha₂_icc, ha₂_neg⟩ :=
    intermediate_value_Icc hcb.le hcont₂.neg ⟨show -(f c / g c) ≤ -1 by linarith,
      show -1 ≤ -(f b / g b) by rw [hrb]; norm_num⟩
  have ha₂_eq : f a₂ / g a₂ = 1 := neg_inj.mp ha₂_neg
  have hc_lt : c < a₂ := lt_of_le_of_ne ha₂_icc.1 (fun h ↦ by rw [← h] at ha₂_eq; linarith)
  have ha₂_lt : a₂ < b := lt_of_le_of_ne ha₂_icc.2 (fun h ↦ by rw [h] at ha₂_eq; linarith)
  refine ⟨a₁, a₂, ha₁_pos, ha₁_lt, hc_lt, ha₂_lt, fun x hx ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · exact (div_le_one (hg_pos x hx.1.le)).mp
      (ha₁_eq ▸ hmono ⟨hx.1.le, hx.2.le.trans ha₁_lt.le⟩ ha₁_icc hx.2.le)
  · rcases le_or_gt x c with hxc | hcx
    · exact (one_le_div (hg_pos x (ha₁_pos.le.trans hx.1.le))).mp
        (ha₁_eq ▸ hmono ha₁_icc ⟨ha₁_pos.le.trans hx.1.le, hxc⟩ hx.1.le)
    · exact (one_le_div (hg_pos x (hc0.le.trans hcx.le))).mp
        (ha₂_eq ▸ hanti ⟨hcx.le, hx.2.le.trans ha₂_lt.le⟩ ha₂_icc hx.2.le)
  · rcases le_or_gt b x with hbx | hxb
    · rw [hf_zero x hbx]; exact (hg_pos x (hc0.le.trans (hcb.le.trans hbx))).le
    · exact (div_le_one (hg_pos x (hc0.le.trans (hc_lt.le.trans hx.le)))).mp
        (ha₂_eq ▸ hanti ha₂_icc ⟨hc_lt.le.trans hx.le, hxb.le⟩ hx.le)

private lemma convex_ratio_gt_one_set {f g : ℝ → ℝ} {S T : Set ℝ}
    (hTS : T ⊆ S) (hT : Convex ℝ T) (hg_pos : ∀ x ∈ T, 0 < g x)
    (hlog : Convex.LogConcaveOn S (fun x ↦ f x / g x)) :
    Convex ℝ {x ∈ T | g x < f x} := fun x hx y hy u v hu hv huv ↦ by
  have hxy_T : u * x + v * y ∈ T := hT hx.1 hy.1 hu hv huv
  have hr_x : 1 < f x / g x := (one_lt_div (hg_pos x hx.1)).mpr hx.2
  have hr_y : 1 < f y / g y := (one_lt_div (hg_pos y hy.1)).mpr hy.2
  have hmul : 1 < (f x / g x) ^ u * (f y / g y) ^ v := by
    rcases lt_or_eq_of_le hu with hu_pos | rfl
    · exact one_lt_mul_of_lt_of_le (Real.one_lt_rpow hr_x hu_pos) (Real.one_le_rpow hr_y.le hv)
    · rw [zero_add] at huv; rw [Real.rpow_zero, one_mul, huv, Real.rpow_one]; exact hr_y
  have hge := hlog.apply_ge (hTS hx.1) (hTS hy.1) hu hv huv
  simp only [smul_eq_mul] at hge
  exact ⟨hxy_T, (one_lt_div (hg_pos _ hxy_T)).mp (hmul.trans_le hge)⟩

/-- **Log-concave truncated ratio two-crossing extraction**: if `f = 0` on `[b, ∞)`,
`g > 0` on `(0, ∞)`, `x ↦ f x / g x` is logarithmically concave on `Set.Ico 0 b` (in the sense
of `Convex.LogConcaveOn`), and `g x₀ < f x₀` for some `x₀ ∈ (0, b)`, then there exist
`0 ≤ a₁ ≤ a₂ ≤ b` giving the `(+, -, +)` sign pattern on `(0, a₁)`, `(a₁, a₂)`, `(a₂, ∞)`. -/
theorem exists_two_crossing_of_logConcaveOn_ratio_trunc {f g : ℝ → ℝ} {b : ℝ}
    (hf_zero : ∀ x, b ≤ x → f x = 0)
    (hg_pos : ∀ x ∈ Set.Ioi (0 : ℝ), 0 < g x)
    (hx₀ : ∃ x₀ ∈ Set.Ioo 0 b, g x₀ < f x₀)
    (hlog : Convex.LogConcaveOn (Set.Ico 0 b) (fun x ↦ f x / g x)) :
    ∃ a₁ a₂ : ℝ, 0 ≤ a₁ ∧ a₁ ≤ a₂ ∧ a₂ ≤ b ∧
      (∀ x ∈ Set.Ioo 0 a₁, f x ≤ g x) ∧
      (∀ x ∈ Set.Ioo a₁ a₂, g x ≤ f x) ∧
      (∀ x > a₂, f x ≤ g x) := by
  let I : Set ℝ := {x ∈ Set.Ioo 0 b | g x < f x}
  obtain ⟨x₀, hx₀_mem, hx₀_gt⟩ := hx₀
  have hx₀I : x₀ ∈ I := ⟨hx₀_mem, hx₀_gt⟩
  have hI_ne : I.Nonempty := ⟨x₀, hx₀I⟩
  have hI_bdd_lo : BddBelow I := ⟨0, fun _ hx ↦ hx.1.1.le⟩
  have hI_bdd_hi : BddAbove I := ⟨b, fun _ hx ↦ hx.1.2.le⟩
  have hI_conv : Convex ℝ I := convex_ratio_gt_one_set
    Set.Ioo_subset_Ico_self (convex_Ioo 0 b) (fun x hx ↦ hg_pos x hx.1) hlog
  let a₁ : ℝ := sInf I
  let a₂ : ℝ := sSup I
  have ha₁0 : 0 ≤ a₁ := le_csInf hI_ne fun _ hx ↦ hx.1.1.le
  have ha₁₂ : a₁ ≤ a₂ := (csInf_le hI_bdd_lo hx₀I).trans (le_csSup hI_bdd_hi hx₀I)
  have ha₂b : a₂ ≤ b := csSup_le hI_ne fun _ hx ↦ hx.1.2.le
  refine ⟨a₁, a₂, ha₁0, ha₁₂, ha₂b, fun x hx ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · by_contra! hgt
    have hxI : x ∈ I := ⟨⟨hx.1, hx.2.trans_le (ha₁₂.trans ha₂b)⟩, hgt⟩
    exact absurd (csInf_le hI_bdd_lo hxI) (not_le.mpr hx.2)
  · obtain ⟨y₁, hy₁, hy₁_lt⟩ := exists_lt_of_csInf_lt hI_ne hx.1
    obtain ⟨y₂, hy₂, hy₂_gt⟩ := exists_lt_of_lt_csSup hI_ne hx.2
    exact (hI_conv.ordConnected.out hy₁ hy₂ ⟨hy₁_lt.le, hy₂_gt.le⟩).2.le
  · by_cases hxb : x < b
    · by_contra! hgt
      have hxI : x ∈ I := ⟨⟨ha₁0.trans_lt (ha₁₂.trans_lt hx), hxb⟩, hgt⟩
      exact absurd (le_csSup hI_bdd_hi hxI) (not_le.mpr hx)
    · rw [hf_zero x (not_lt.mp hxb)]
      exact (hg_pos x (ha₁0.trans_lt (ha₁₂.trans_lt hx))).le

/-- **Log-concave untruncated ratio two-crossing extraction**: if `f, g : ℝ → ℝ` satisfy
`∫ x in Set.Ioi 0, f x = ∫ x in Set.Ioi 0, g x` and `∫ x in Set.Ioi 0, x * f x =
∫ x in Set.Ioi 0, x * g x`, `g > 0` on `[0, ∞)`, `x ↦ f x / g x` is `Convex.LogConcaveOn` on
`Set.Ici 0`, and `g x₀ < f x₀` for some `x₀ > 0`, then `{x > 0 | g x < f x}` is bounded,
yielding `0 ≤ a₁ ≤ a₂` with the `(+, -, +)` sign pattern on `(0, a₁)`, `(a₁, a₂)`, `(a₂, ∞)`. -/
theorem exists_two_crossing_of_logConcaveOn_ratio {f g : ℝ → ℝ}
    (hf_int : IntegrableOn f (Set.Ioi 0)) (hg_int : IntegrableOn g (Set.Ioi 0))
    (hint_eq : ∫ x in Set.Ioi 0, f x = ∫ x in Set.Ioi 0, g x)
    (hxf : IntegrableOn (fun x ↦ x * f x) (Set.Ioi 0))
    (hxg : IntegrableOn (fun x ↦ x * g x) (Set.Ioi 0))
    (hmean_eq : ∫ x in Set.Ioi 0, x * f x = ∫ x in Set.Ioi 0, x * g x)
    (hg_pos : ∀ x ∈ Set.Ici (0 : ℝ), 0 < g x)
    (hx₀ : ∃ x₀ ∈ Set.Ioi (0 : ℝ), g x₀ < f x₀)
    (hlog : Convex.LogConcaveOn (Set.Ici 0) (fun x ↦ f x / g x)) :
    ∃ a₁ a₂ : ℝ, 0 ≤ a₁ ∧ a₁ ≤ a₂ ∧
      (∀ x ∈ Set.Ioo 0 a₁, f x ≤ g x) ∧
      (∀ x ∈ Set.Ioo a₁ a₂, g x ≤ f x) ∧
      (∀ x > a₂, f x ≤ g x) := by
  let I : Set ℝ := {x ∈ Set.Ioi 0 | g x < f x}
  obtain ⟨x₀, hx₀_pos, hx₀_gt⟩ := hx₀
  have hx₀I : x₀ ∈ I := ⟨hx₀_pos, hx₀_gt⟩
  have hI_ne : I.Nonempty := ⟨x₀, hx₀I⟩
  have hI_bdd_lo : BddBelow I := ⟨0, fun _ hx ↦ hx.1.le⟩
  have hI_conv : Convex ℝ I := convex_ratio_gt_one_set
    Set.Ioi_subset_Ici_self (convex_Ioi 0) (fun x hx ↦ hg_pos x hx.le) hlog
  have hI_bdd_hi : BddAbove I := by
    by_contra h_unbdd
    rw [not_bddAbove_iff] at h_unbdd
    have hge_x₀ : ∀ x ≥ x₀, x ∈ I := fun x hx ↦ by
      obtain ⟨y, hyI, hxy⟩ := h_unbdd x
      exact hI_conv.ordConnected.out hx₀I hyI ⟨hx, hxy.le⟩
    let a₁ : ℝ := sInf I
    have ha₁_nonneg : 0 ≤ a₁ := le_csInf hI_ne fun _ hx ↦ hx.1.le
    have hle_left : ∀ x ∈ Set.Ioo 0 a₁, f x ≤ g x := fun x hx ↦ by
      by_contra! hgt
      have hxI : x ∈ I := ⟨hx.1, hgt⟩
      exact absurd (csInf_le hI_bdd_lo hxI) (not_le.mpr hx.2)
    have hgt_right : ∀ x > a₁, g x < f x := fun x hx ↦ by
      obtain ⟨y₁, hy₁, hy₁_lt⟩ := exists_lt_of_csInf_lt hI_ne hx
      obtain ⟨y₂, hy₂, hy₂_gt⟩ := h_unbdd x
      exact (hI_conv.ordConnected.out hy₁ hy₂ ⟨hy₁_lt.le, hy₂_gt.le⟩).2
    have hnn_int : ∀ x ∈ Set.Ioi (0 : ℝ), 0 ≤ (a₁ - x) * (g x - f x) := fun x hx ↦ by
      rcases lt_trichotomy x a₁ with hlt | rfl | hgt
      · exact mul_nonneg (sub_nonneg.mpr hlt.le) (sub_nonneg.mpr (hle_left x ⟨hx, hlt⟩))
      · rw [sub_self, zero_mul]
      · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hgt.le)
          (sub_nonpos.mpr (hgt_right x hgt).le)
    have hint1 : IntegrableOn (fun x ↦ a₁ * (g x - f x)) (Set.Ioi 0) :=
      (hg_int.sub hf_int).const_mul a₁
    have hint2 : IntegrableOn (fun x ↦ x * g x - x * f x) (Set.Ioi 0) := hxg.sub hxf
    have heq : (fun x ↦ (a₁ - x) * (g x - f x)) =
        fun x ↦ a₁ * (g x - f x) - (x * g x - x * f x) := by ext x; ring
    have hint_diff : IntegrableOn (fun x ↦ (a₁ - x) * (g x - f x)) (Set.Ioi 0) :=
      heq ▸ hint1.sub hint2
    have hzero : ∫ x in Set.Ioi 0, (a₁ - x) * (g x - f x) = 0 := by
      rw [heq, integral_sub hint1 hint2, integral_const_mul, integral_sub hg_int hf_int,
        integral_sub hxg hxf, hint_eq, hmean_eq, sub_self, sub_self, mul_zero, sub_zero]
    have hae_zero : ∀ᵐ x ∂(volume.restrict (Set.Ioi 0)), (a₁ - x) * (g x - f x) = 0 :=
      (integral_eq_zero_iff_of_nonneg_ae
        (ae_restrict_of_forall_mem measurableSet_Ioi hnn_int) hint_diff).mp hzero
    let b₁ : ℝ := max a₁ x₀ + 1
    have hpos_on : ∀ x ∈ Set.Ioi b₁, 0 < (a₁ - x) * (g x - f x) := fun x hx ↦ by
      have hx_a₁ : a₁ < x := (le_max_left a₁ x₀ |>.trans_lt (by linarith)).trans hx
      have hx_x₀ : x₀ ≤ x := (le_max_right a₁ x₀ |>.trans (by linarith)).trans hx.le
      exact mul_pos_of_neg_of_neg (sub_neg.mpr hx_a₁) (sub_neg.mpr (hge_x₀ x hx_x₀).2)
    have hpos_int : 0 < ∫ x in Set.Ioo b₁ (b₁ + 1), (a₁ - x) * (g x - f x) :=
      setIntegral_pos_of_posOn_Ioo measurableSet_Ioo (by linarith) Subset.rfl
        (fun x hx ↦ (hpos_on x hx.1).le) (fun x hx ↦ hpos_on x hx.1)
        (hint_diff.mono_set (Set.Ioo_subset_Ioi_self.trans (Set.Ioi_subset_Ioi (by positivity))))
    have hzero_sub : ∫ x in Set.Ioo b₁ (b₁ + 1), (a₁ - x) * (g x - f x) = 0 :=
      integral_eq_zero_of_ae (ae_restrict_of_ae_restrict_of_subset
        (Set.Ioo_subset_Ioi_self.trans (Set.Ioi_subset_Ioi (by positivity))) hae_zero)
    linarith
  let a₁ : ℝ := sInf I
  let a₂ : ℝ := sSup I
  have ha₁0 : 0 ≤ a₁ := le_csInf hI_ne fun _ hx ↦ hx.1.le
  have ha₁₂ : a₁ ≤ a₂ := (csInf_le hI_bdd_lo hx₀I).trans (le_csSup hI_bdd_hi hx₀I)
  refine ⟨a₁, a₂, ha₁0, ha₁₂, fun x hx ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · by_contra! hgt
    have hxI : x ∈ I := ⟨hx.1, hgt⟩
    exact absurd (csInf_le hI_bdd_lo hxI) (not_le.mpr hx.2)
  · obtain ⟨y₁, hy₁, hy₁_lt⟩ := exists_lt_of_csInf_lt hI_ne hx.1
    obtain ⟨y₂, hy₂, hy₂_gt⟩ := exists_lt_of_lt_csSup hI_ne hx.2
    exact (hI_conv.ordConnected.out hy₁ hy₂ ⟨hy₁_lt.le, hy₂_gt.le⟩).2.le
  · by_contra! hgt
    have hxI : x ∈ I := ⟨ha₁0.trans_lt (ha₁₂.trans_lt hx), hgt⟩
    exact absurd (le_csSup hI_bdd_hi hxI) (not_le.mpr hx)

/-- Even monotone-ratio criterion for `ConvexOrder`: if even nonnegative probability densities
`f, g : ℝ → ℝ` satisfy `∫ x in Set.Ioi 0, x * f x = ∫ x in Set.Ioi 0, x * g x`, `f = 0` on
`[b, ∞)` (`b > 0`), `g > 0` on `[0, ∞)`, `f 0 < g 0`, and `f / g` is continuous and monotone on
`[0, b)`, then
`ConvexOrder (volume.withDensity (ENNReal.ofReal ∘ f))
(volume.withDensity (ENNReal.ofReal ∘ g))`. -/
theorem convexOrder_withDensity_of_even_monotoneOn_ratio {f g : ℝ → ℝ} {b : ℝ} (hb : 0 < b)
    (hf_nonneg : ∀ x, 0 ≤ f x) (hg_nonneg : ∀ x, 0 ≤ g x)
    (hf1 : ∫ x, f x = 1) (hg1 : ∫ x, g x = 1)
    (hf_even : ∀ x, f (-x) = f x) (hg_even : ∀ x, g (-x) = g x)
    (hxf : Integrable (fun x ↦ |x| * f x)) (hxg : Integrable (fun x ↦ |x| * g x))
    (hmean_half : ∫ x in Set.Ioi 0, x * f x = ∫ x in Set.Ioi 0, x * g x)
    (hf_zero : ∀ x, b ≤ x → f x = 0)
    (hg_pos : ∀ x ∈ Set.Ici (0 : ℝ), 0 < g x)
    (h0 : f 0 < g 0)
    (hcont : ContinuousOn (fun x ↦ f x / g x) (Set.Ico 0 b))
    (hmono : MonotoneOn (fun x ↦ f x / g x) (Set.Ico 0 b)) :
    ConvexOrder (volume.withDensity (ENNReal.ofReal ∘ f))
      (volume.withDensity (ENNReal.ofReal ∘ g)) := by
  have hf_int := integrable_of_integral_eq_one hf1
  have hg_int := integrable_of_integral_eq_one hg1
  have hhalf_eq : ∫ x in Set.Ioi 0, f x = ∫ x in Set.Ioi 0, g x := by
    have hsf := setIntegral_Ioi_zero_of_even hf_int hf_even
    have hsg := setIntegral_Ioi_zero_of_even hg_int hg_even
    linarith
  obtain ⟨a, ha_mem, hleft, hmid, hright⟩ :=
    exists_two_crossing_of_monotoneOn_ratio_of_integral_eq hb hf_int.integrableOn
      hg_int.integrableOn hhalf_eq hf_zero hg_pos h0 hcont hmono
  exact convexOrder_withDensity_of_even_two_crossing hf_nonneg hg_nonneg hf1 hg1 hf_even hg_even
    hxf hxg hmean_half ha_mem.1.le ha_mem.2.le hleft hmid hright

/-- Even log-concave-ratio criterion for `ConvexOrder`: if even nonnegative probability densities
`f, g : ℝ → ℝ` satisfy `∫ x in Set.Ioi 0, x * f x = ∫ x in Set.Ioi 0, x * g x`, `g > 0` on
`[0, ∞)`, `g x₀ < f x₀` at some `x₀ > 0`, and `x ↦ f x / g x` is `Convex.LogConcaveOn` on
`Set.Ici 0`, then
`ConvexOrder (volume.withDensity (ENNReal.ofReal ∘ f))
(volume.withDensity (ENNReal.ofReal ∘ g))`. -/
theorem convexOrder_withDensity_of_even_logConcaveOn_ratio {f g : ℝ → ℝ}
    (hf_nonneg : ∀ x, 0 ≤ f x) (hg_nonneg : ∀ x, 0 ≤ g x)
    (hf1 : ∫ x, f x = 1) (hg1 : ∫ x, g x = 1)
    (hf_even : ∀ x, f (-x) = f x) (hg_even : ∀ x, g (-x) = g x)
    (hxf : Integrable (fun x ↦ |x| * f x)) (hxg : Integrable (fun x ↦ |x| * g x))
    (hmean_half : ∫ x in Set.Ioi 0, x * f x = ∫ x in Set.Ioi 0, x * g x)
    (hg_pos : ∀ x ∈ Set.Ici (0 : ℝ), 0 < g x)
    (hx₀ : ∃ x₀ ∈ Set.Ioi (0 : ℝ), g x₀ < f x₀)
    (hlog : Convex.LogConcaveOn (Set.Ici 0) (fun x ↦ f x / g x)) :
    ConvexOrder (volume.withDensity (ENNReal.ofReal ∘ f))
      (volume.withDensity (ENNReal.ofReal ∘ g)) := by
  have hf_int := integrable_of_integral_eq_one hf1
  have hg_int := integrable_of_integral_eq_one hg1
  have hmf := (integrable_mul_of_integrable_abs hf_int hxf).integrableOn (s := Set.Ioi 0)
  have hmg := (integrable_mul_of_integrable_abs hg_int hxg).integrableOn (s := Set.Ioi 0)
  have hhalf_eq : ∫ x in Set.Ioi 0, f x = ∫ x in Set.Ioi 0, g x := by
    have hsf := setIntegral_Ioi_zero_of_even hf_int hf_even
    have hsg := setIntegral_Ioi_zero_of_even hg_int hg_even
    linarith
  obtain ⟨a₁, a₂, ha₁0, ha₁₂, hleft, hmid, hright⟩ :=
    exists_two_crossing_of_logConcaveOn_ratio hf_int.integrableOn hg_int.integrableOn hhalf_eq
      hmf hmg hmean_half hg_pos hx₀ hlog
  exact convexOrder_withDensity_of_even_two_crossing hf_nonneg hg_nonneg hf1 hg1 hf_even hg_even
    hxf hxg hmean_half ha₁0 ha₁₂ hleft hmid hright

end RatioTwoCrossing

/-! ### 5. Non-vacuity, strictness, and non-reversibility witnesses -/

section Witnesses

private def stepUniformDensity (x : ℝ) : ℝ :=
  if |x| < 1 then (1 / 2 : ℝ) else 0

private def stepSpreadDensity (x : ℝ) : ℝ :=
  if |x| < 1 / 2 then (3 / 4 : ℝ) else if |x| < 2 then (1 / 12 : ℝ) else 0

private lemma stepUniformDensity_nonneg (x : ℝ) : 0 ≤ stepUniformDensity x := by
  dsimp only [stepUniformDensity]; split_ifs <;> norm_num

private lemma stepSpreadDensity_nonneg (x : ℝ) : 0 ≤ stepSpreadDensity x := by
  dsimp only [stepSpreadDensity]; split_ifs <;> norm_num

private lemma stepUniformDensity_mul_eq_indicator (g : ℝ → ℝ) :
    (fun x : ℝ ↦ g x * stepUniformDensity x) =
      (Set.Ioo (-1 : ℝ) 1).indicator (fun x ↦ g x * (1 / 2 : ℝ)) := by
  ext x; dsimp only [stepUniformDensity]
  by_cases h : |x| < 1
  · rw [ite_eq_left_iff.mpr fun hn ↦ absurd h hn, Set.indicator_of_mem (abs_lt.mp h)]
  · rw [ite_eq_right_iff.mpr fun ht ↦ absurd ht h,
      Set.indicator_of_notMem fun hx ↦ h (abs_lt.mpr hx), mul_zero]

private lemma stepSpreadDensity_eq_indicator (g : ℝ → ℝ) :
    (fun x : ℝ ↦ g x * stepSpreadDensity x) =
      fun x ↦ (Set.Ioo (-(1 / 2 : ℝ)) (1 / 2)).indicator (fun x ↦ g x * (2 / 3 : ℝ)) x +
        (Set.Ioo (-2 : ℝ) 2).indicator (fun x ↦ g x * (1 / 12 : ℝ)) x := by
  ext x; dsimp only [stepSpreadDensity]
  by_cases h1 : |x| < 1 / 2
  · have h2 : |x| < 2 := by linarith
    rw [ite_eq_left_iff.mpr fun hn ↦ absurd h1 hn,
      Set.indicator_of_mem (abs_lt.mp h1), Set.indicator_of_mem (abs_lt.mp h2)]; ring
  · by_cases h2 : |x| < 2
    · rw [ite_eq_right_iff.mpr fun ht ↦ absurd ht h1,
        ite_eq_left_iff.mpr fun hn ↦ absurd h2 hn,
        Set.indicator_of_notMem fun h ↦ h1 (abs_lt.mpr h),
        Set.indicator_of_mem (abs_lt.mp h2), zero_add]
    · rw [ite_eq_right_iff.mpr fun ht ↦ absurd ht h1,
        ite_eq_right_iff.mpr fun ht ↦ absurd ht h2,
        Set.indicator_of_notMem fun h ↦ h1 (abs_lt.mpr h),
        Set.indicator_of_notMem fun h ↦ h2 (abs_lt.mpr h), mul_zero, add_zero]

private lemma integrable_Ioo_symm_const {r c : ℝ} (hr : 0 ≤ r) :
    Integrable ((Set.Ioo (-r) r).indicator fun _ : ℝ ↦ c) ∧
      ∫ x, (Set.Ioo (-r) r).indicator (fun _ : ℝ ↦ c) x = 2 * r * c := by
  have hi : Integrable ((Set.Ioo (-r) r).indicator fun _ : ℝ ↦ c) :=
    (integrable_indicator_iff measurableSet_Ioo).mpr
      (continuous_const.continuousOn.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self)
  refine ⟨hi, ?_⟩
  rw [integral_indicator measurableSet_Ioo, setIntegral_congr_set Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le (by linarith : -r ≤ r), intervalIntegral.integral_const]
  simp only [smul_eq_mul]; ring

private lemma setIntegral_Ioi_Ioo_symm_mul {r c : ℝ} (hr : 0 ≤ r) :
    Integrable ((Set.Ioo (-r) r).indicator fun x : ℝ ↦ x * c) ∧
      ∫ x in Set.Ioi (0 : ℝ), (Set.Ioo (-r) r).indicator (fun x : ℝ ↦ x * c) x =
        r ^ 2 * c / 2 := by
  have hi : Integrable ((Set.Ioo (-r) r).indicator fun x : ℝ ↦ x * c) :=
    (integrable_indicator_iff measurableSet_Ioo).mpr
      ((continuous_id.mul continuous_const).continuousOn.integrableOn_Icc.mono_set
        Set.Ioo_subset_Icc_self)
  refine ⟨hi, ?_⟩
  have hinter : Set.Ioi (0 : ℝ) ∩ Set.Ioo (-r) r = Set.Ioo 0 r := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Ioo]
    exact ⟨fun ⟨h0, _, hr'⟩ ↦ ⟨h0, hr'⟩, fun ⟨h0, hr'⟩ ↦ ⟨h0, by linarith, hr'⟩⟩
  have hftc : ∫ x in (0 : ℝ)..r, x = (1 / 2 : ℝ) * r ^ 2 - (1 / 2 : ℝ) * 0 ^ 2 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x : ℝ ↦ (1 / 2 : ℝ) * x ^ 2)
      (fun x _ ↦ ((hasDerivAt_pow 2 x).const_mul (1 / 2 : ℝ)).congr_deriv (by ring))
      (continuous_id.intervalIntegrable 0 r)
  rw [setIntegral_indicator measurableSet_Ioo, hinter, setIntegral_congr_set Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le hr, intervalIntegral.integral_mul_const, hftc]
  ring

private lemma stepUniformDensity_integrals :
    ∫ x, stepUniformDensity x = 1 ∧
      Integrable (fun x ↦ |x| * stepUniformDensity x) ∧
      ∫ x in Set.Ioi 0, x * stepUniformDensity x = 1 / 4 := by
  have h0 := (integrable_Ioo_symm_const (r := 1) (c := 1 / 2) zero_le_one).2
  have h1 := (setIntegral_Ioi_Ioo_symm_mul (r := 1) (c := 1 / 2) zero_le_one).2
  have hxf : Integrable (fun x ↦ |x| * stepUniformDensity x) := by
    rw [stepUniformDensity_mul_eq_indicator abs, integrable_indicator_iff measurableSet_Ioo]
    exact ((continuous_abs.mul continuous_const).continuousOn.integrableOn_Icc).mono_set
      Set.Ioo_subset_Icc_self
  refine ⟨?_, hxf, ?_⟩
  · have heq : stepUniformDensity =
        (Set.Ioo (-1 : ℝ) 1).indicator (fun _ ↦ (1 / 2 : ℝ)) := by
      simpa only [one_mul] using stepUniformDensity_mul_eq_indicator (fun _ ↦ 1)
    rw [heq, h0]; norm_num
  · rw [stepUniformDensity_mul_eq_indicator (fun x ↦ x), h1]; norm_num

private lemma not_convexOrder_withDensity_stepUniform {g : ℝ → ℝ}
    (hg_nonneg : ∀ x, 0 ≤ g x) (hg1 : ∫ x, g x = 1)
    (hxg : Integrable (fun x ↦ |x| * g x)) (hpos_on : ∀ x ∈ Set.Ioo (1 : ℝ) 2, 0 < g x) :
    ¬ ConvexOrder (volume.withDensity (ENNReal.ofReal ∘ g))
      (volume.withDensity (ENNReal.ofReal ∘ stepUniformDensity)) := by
  intro hrev
  have ⟨hf1, hxf, _⟩ := stepUniformDensity_integrals
  have hle := hrev.callPriceMeasure_le 1
  rw [callPriceMeasure_withDensity_ofReal stepUniformDensity_nonneg
      (integrable_of_integral_eq_one hf1) 1,
    callPriceMeasure_withDensity_ofReal hg_nonneg (integrable_of_integral_eq_one hg1) 1] at hle
  have hzero : ∫ x in Set.Ioi (1 : ℝ), (x - 1) * stepUniformDensity x = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by
      have hnot : ¬ |x| < 1 := fun h ↦ by linarith [(abs_lt.mp h).2, Set.mem_Ioi.mp hx]
      simp [stepUniformDensity, hnot]
  have hint_ioi : IntegrableOn (fun x ↦ (x - 1) * g x) (Set.Ioi 1) :=
    (integrable_callPayoff_mul_of_integrable (integrable_of_integral_eq_one hg1) hxg 1
      ).integrableOn.congr_fun (fun x hx ↦ by
        dsimp only; rw [callPayoff_apply, max_eq_left (sub_nonneg.mpr (Set.mem_Ioi.mp hx).le)])
      measurableSet_Ioi
  have hpos : 0 < ∫ x in Set.Ioi (1 : ℝ), (x - 1) * g x :=
    setIntegral_pos_of_posOn_Ioo measurableSet_Ioi (by norm_num) (fun _ hx ↦ hx.1)
      (fun x hx ↦ mul_nonneg (sub_nonneg.mpr hx.le) (hg_nonneg x))
      (fun x hx ↦ mul_pos (sub_pos.mpr hx.1) (hpos_on x hx)) hint_ioi
  linarith

/-- **Positive, strict, and non-reversible symmetric step-density witness**:
there exist distinct even probability densities `f, g : ℝ → ℝ` satisfying
`ConvexOrder μ ν` and `¬ ConvexOrder ν μ`, where `μ = volume.withDensity (ENNReal.ofReal ∘ f)`
and `ν = volume.withDensity (ENNReal.ofReal ∘ g)`. -/
theorem exists_ne_convexOrder_withDensity_even_step :
    ∃ f g : ℝ → ℝ, (∀ x, 0 ≤ f x) ∧ (∀ x, 0 ≤ g x) ∧
      volume.withDensity (ENNReal.ofReal ∘ f) ≠ volume.withDensity (ENNReal.ofReal ∘ g) ∧
      ConvexOrder (volume.withDensity (ENNReal.ofReal ∘ f))
        (volume.withDensity (ENNReal.ofReal ∘ g)) ∧
      ¬ ConvexOrder (volume.withDensity (ENNReal.ofReal ∘ g))
        (volume.withDensity (ENNReal.ofReal ∘ f)) := by
  have ⟨hf1, hxf, hf_half⟩ := stepUniformDensity_integrals
  have ⟨hi1, hv1⟩ := integrable_Ioo_symm_const (r := 1 / 2) (c := 2 / 3) (by norm_num)
  have ⟨hi2, hv2⟩ := integrable_Ioo_symm_const (r := 2) (c := 1 / 12) (by norm_num)
  have ⟨hj1, hmv1⟩ := setIntegral_Ioi_Ioo_symm_mul (r := 1 / 2) (c := 2 / 3) (by norm_num)
  have ⟨hj2, hmv2⟩ := setIntegral_Ioi_Ioo_symm_mul (r := 2) (c := 1 / 12) (by norm_num)
  have hg1 : ∫ x, stepSpreadDensity x = 1 := by
    have heq : stepSpreadDensity = fun x ↦
        (Set.Ioo (-(1 / 2 : ℝ)) (1 / 2)).indicator (fun _ : ℝ ↦ (2 / 3 : ℝ)) x +
          (Set.Ioo (-2 : ℝ) 2).indicator (fun _ : ℝ ↦ (1 / 12 : ℝ)) x := by
      simpa only [one_mul] using stepSpreadDensity_eq_indicator (fun _ ↦ 1)
    rw [heq, integral_add hi1 hi2, hv1, hv2]; norm_num
  have hxg : Integrable (fun x ↦ |x| * stepSpreadDensity x) := by
    rw [stepSpreadDensity_eq_indicator abs]
    exact ((integrable_indicator_iff measurableSet_Ioo).mpr
      ((continuous_abs.mul continuous_const).continuousOn.integrableOn_Icc.mono_set
        Set.Ioo_subset_Icc_self)).add
      ((integrable_indicator_iff measurableSet_Ioo).mpr
        ((continuous_abs.mul continuous_const).continuousOn.integrableOn_Icc.mono_set
          Set.Ioo_subset_Icc_self))
  have hmean_half : ∫ x in Set.Ioi 0, x * stepUniformDensity x =
      ∫ x in Set.Ioi 0, x * stepSpreadDensity x := by
    rw [hf_half, stepSpreadDensity_eq_indicator (fun x ↦ x),
      integral_add hj1.integrableOn hj2.integrableOn, hmv1, hmv2]
    norm_num
  have hcx : ConvexOrder (volume.withDensity (ENNReal.ofReal ∘ stepUniformDensity))
      (volume.withDensity (ENNReal.ofReal ∘ stepSpreadDensity)) := by
    refine convexOrder_withDensity_of_even_two_crossing stepUniformDensity_nonneg
      stepSpreadDensity_nonneg hf1 hg1 (fun x ↦ by simp [stepUniformDensity, abs_neg])
      (fun x ↦ by simp [stepSpreadDensity, abs_neg]) hxf hxg hmean_half
      (a := 1 / 2) (b := 1) (by norm_num) (by norm_num) (fun x hx ↦ ?_) (fun x hx ↦ ?_)
      (fun x hx ↦ ?_)
    · have h1 : |x| < 1 := abs_lt.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
      have h2 : |x| < 1 / 2 := abs_lt.mpr ⟨by linarith [hx.1], hx.2⟩
      simp only [stepUniformDensity, stepSpreadDensity,
        ite_eq_left_iff.mpr fun hn ↦ absurd h1 hn, ite_eq_left_iff.mpr fun hn ↦ absurd h2 hn]
      norm_num
    · have h1 : |x| < 1 := abs_lt.mpr ⟨by linarith [hx.1], hx.2⟩
      have h2 : ¬ |x| < 1 / 2 := fun h ↦ by linarith [(abs_lt.mp h).2, hx.1]
      have h3 : |x| < 2 := abs_lt.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
      simp only [stepUniformDensity, stepSpreadDensity,
        ite_eq_left_iff.mpr fun hn ↦ absurd h1 hn,
        ite_eq_right_iff.mpr fun ht ↦ absurd ht h2, ite_eq_left_iff.mpr fun hn ↦ absurd h3 hn]
      norm_num
    · have h1 : ¬ |x| < 1 := fun h ↦ by linarith [(abs_lt.mp h).2, hx]
      simp only [stepUniformDensity, ite_eq_right_iff.mpr fun ht ↦ absurd ht h1]
      exact stepSpreadDensity_nonneg x
  have hnot := not_convexOrder_withDensity_stepUniform stepSpreadDensity_nonneg hg1 hxg
    fun x hx ↦ by
      have h1 : ¬ |x| < 1 / 2 := fun h ↦ by linarith [(abs_lt.mp h).2, hx.1]
      have h2 : |x| < 2 := abs_lt.mpr ⟨by linarith [hx.1], hx.2⟩
      simp only [stepSpreadDensity, ite_eq_right_iff.mpr fun ht ↦ absurd ht h1,
        ite_eq_left_iff.mpr fun hn ↦ absurd h2 hn]
      norm_num
  exact ⟨stepUniformDensity, stepSpreadDensity, stepUniformDensity_nonneg,
    stepSpreadDensity_nonneg, fun heq ↦ hnot (heq ▸ hcx), hcx, hnot⟩

private lemma integrable_of_even_of_integrableOn_Ioi {h : ℝ → ℝ} (heven : ∀ x, h (-x) = h x)
    (hIoi : IntegrableOn h (Set.Ioi 0)) : Integrable h := by
  have h1 : Integrable ((Set.Ioi (0 : ℝ)).indicator h) :=
    (integrable_indicator_iff measurableSet_Ioi).mpr hIoi
  have h2 : Integrable ((Set.Iio (0 : ℝ)).indicator h) := by
    have heq : (Set.Iio (0 : ℝ)).indicator h = ((Set.Ioi (0 : ℝ)).indicator h) ∘ Neg.neg := by
      ext x; by_cases hx : x < 0
      · rw [Set.indicator_of_mem hx, Function.comp_apply,
          Set.indicator_of_mem (Set.mem_Ioi.mpr (neg_pos.mpr hx)), heven x]
      · rw [Set.indicator_of_notMem hx, Function.comp_apply,
          Set.indicator_of_notMem fun hneg ↦ hx (neg_pos.mp hneg)]
    rw [heq]
    exact ((Measure.measurePreserving_neg volume).integrable_comp_emb
      (MeasurableEquiv.neg ℝ).measurableEmbedding).mpr h1
  have hae : (fun x ↦ (Set.Iio (0 : ℝ)).indicator h x + (Set.Ioi (0 : ℝ)).indicator h x) =ᵐ[volume]
      h := by
    filter_upwards [ae_iff.mpr (by simp : volume {x : ℝ | ¬ x ≠ 0} = 0)] with x hx
    rcases lt_or_gt_of_ne hx with hlt | hgt
    · rw [Set.indicator_of_mem hlt, Set.indicator_of_notMem (not_lt.mpr hlt.le), add_zero]
    · rw [Set.indicator_of_notMem (not_lt.mpr hgt.le), Set.indicator_of_mem hgt, zero_add]
  exact (h2.add h1).congr hae

private def invQuarticDensity (x : ℝ) : ℝ := (3 / 2 : ℝ) / (1 + |x|) ^ 4

private lemma invQuarticDensity_pos (x : ℝ) : 0 < invQuarticDensity x := by
  dsimp only [invQuarticDensity]; have : 0 < 1 + |x| := by linarith [abs_nonneg x]
  positivity

private lemma integral_Ioi_inv_one_add_pow {k : ℕ} (hk : 2 ≤ k) :
    ∫ x in Set.Ioi (0 : ℝ), ((1 + x) ^ k)⁻¹ = 1 / ((k : ℝ) - 1) ∧
      IntegrableOn (fun x : ℝ ↦ ((1 + x) ^ k)⁻¹) (Set.Ioi 0) := by
  let m : ℕ := k - 1
  have hm_pos : 0 < m := Nat.sub_pos_of_lt hk
  have hm_real : (m : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
  let F : ℝ → ℝ := fun x ↦ -((1 / (m : ℝ)) * ((1 + x) ^ m)⁻¹)
  have hcont : ContinuousWithinAt F (Set.Ici 0) 0 :=
    ((((continuousAt_const.add continuousAt_id).pow m).inv₀
      (by norm_num)).const_mul _).neg.continuousWithinAt
  have hderiv : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivAt F (((1 + x) ^ k)⁻¹) x := fun x hx ↦ by
    have hpos : 0 < 1 + x := by linarith [Set.mem_Ioi.mp hx]
    have hlin : HasDerivAt (fun y : ℝ ↦ 1 + y) 1 x := by
      simpa using (hasDerivAt_id x).const_add 1
    have hpow : HasDerivAt (fun y : ℝ ↦ (1 + y) ^ m) (↑m * (1 + x) ^ (m - 1) * 1) x :=
      hlin.pow m
    refine ((hpow.inv (pow_ne_zero m hpos.ne')).const_mul (1 / (m : ℝ))).neg.congr_deriv ?_
    have hk_eq : k = m + 1 := by omega
    have hm1 : (1 + x) ^ (m - 1) * (1 + x) = (1 + x) ^ m := by
      rw [← pow_succ, Nat.sub_add_cancel hm_pos]
    have hne : (1 + x) ^ m ≠ 0 := pow_ne_zero m hpos.ne'
    have hne' : 1 + x ≠ 0 := hpos.ne'
    rw [hk_eq, pow_succ]
    field_simp
    calc
      (1 + x) ^ (m - 1) * ((1 + x) ^ m * (1 + x))
          = ((1 + x) ^ (m - 1) * (1 + x)) * (1 + x) ^ m := by ring
      _ = ((1 + x) ^ m) ^ 2 := by rw [hm1, sq]
  have htend0 : Tendsto (fun x : ℝ ↦ ((1 + x) ^ m)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp
      ((tendsto_pow_atTop hm_pos.ne').comp (Filter.tendsto_atTop_add_const_left atTop 1 tendsto_id))
  have htend : Tendsto F atTop (𝓝 0) := by
    simpa only [F, mul_zero, neg_zero] using (htend0.const_mul (1 / (m : ℝ))).neg
  have hint := integral_Ioi_of_hasDerivAt_of_nonneg hcont hderiv
    (fun x hx ↦ inv_nonneg.mpr (pow_nonneg (by linarith [Set.mem_Ioi.mp hx]) k)) htend
  have hval : ∫ x in Set.Ioi (0 : ℝ), ((1 + x) ^ k)⁻¹ = 1 / ((k : ℝ) - 1) := by
    have hF0 : F 0 = -(1 / (m : ℝ)) := by simp [F]
    rw [hint, hF0, hm_real]; ring
  refine ⟨hval, ?_⟩
  by_contra hnot
  rw [integral_undef hnot] at hval
  have hpos_rhs : (0 : ℝ) < 1 / ((k : ℝ) - 1) := by rw [← hm_real]; positivity
  linarith

/-- **Continuous monotone-ratio witness for `ConvexOrder`**:
there exist even nonnegative probability densities `f, g : ℝ → ℝ` with `f` compactly supported
and `f / g` monotone on `[0, 1)` such that `ConvexOrder μ ν` holds strictly and irreversibly. -/
theorem exists_ne_convexOrder_withDensity_monotone_ratio :
    ∃ f g : ℝ → ℝ, (∀ x, 0 ≤ f x) ∧ (∀ x, 0 ≤ g x) ∧
      volume.withDensity (ENNReal.ofReal ∘ f) ≠ volume.withDensity (ENNReal.ofReal ∘ g) ∧
      ConvexOrder (volume.withDensity (ENNReal.ofReal ∘ f))
        (volume.withDensity (ENNReal.ofReal ∘ g)) ∧
      ¬ ConvexOrder (volume.withDensity (ENNReal.ofReal ∘ g))
        (volume.withDensity (ENNReal.ofReal ∘ f)) := by
  have ⟨h4_val, h4_int⟩ := integral_Ioi_inv_one_add_pow (k := 4) (by norm_num)
  have ⟨h3_val, h3_int⟩ := integral_Ioi_inv_one_add_pow (k := 3) (by norm_num)
  have hg_nonneg : ∀ x, 0 ≤ invQuarticDensity x := fun x ↦ (invQuarticDensity_pos x).le
  have hg_even : ∀ x, invQuarticDensity (-x) = invQuarticDensity x := fun x ↦ by
    simp only [invQuarticDensity, abs_neg]
  have hg_eq : Set.EqOn invQuarticDensity (fun x : ℝ ↦ (3 / 2 : ℝ) * ((1 + x) ^ 4)⁻¹)
      (Set.Ioi 0) := fun x hx ↦ by
    dsimp only [invQuarticDensity]; rw [abs_of_pos (Set.mem_Ioi.mp hx), div_eq_mul_inv]
  have hg_int := integrable_of_even_of_integrableOn_Ioi hg_even
    (IntegrableOn.congr_fun (h4_int.const_mul (3 / 2 : ℝ))
      (fun x hx ↦ (hg_eq hx).symm) measurableSet_Ioi)
  have hg1 : ∫ x, invQuarticDensity x = 1 := by
    have hhalf : ∫ x in Set.Ioi (0 : ℝ), invQuarticDensity x = 1 / 2 := by
      rw [setIntegral_congr_fun measurableSet_Ioi hg_eq, integral_const_mul, h4_val]; norm_num
    have h := setIntegral_Ioi_zero_of_even hg_int hg_even
    linarith
  have hxg_eq : Set.EqOn (fun x ↦ |x| * invQuarticDensity x)
      (fun x : ℝ ↦ (3 / 2 : ℝ) * (((1 + x) ^ 3)⁻¹ - ((1 + x) ^ 4)⁻¹)) (Set.Ioi 0) :=
    fun x hx ↦ by
      have hpos : 0 < 1 + x := by linarith [Set.mem_Ioi.mp hx]
      dsimp only [invQuarticDensity]; rw [abs_of_pos (Set.mem_Ioi.mp hx)]
      field_simp; ring
  have hxg := integrable_of_even_of_integrableOn_Ioi
    (fun x ↦ by simp only [abs_neg, hg_even])
    (IntegrableOn.congr_fun ((h3_int.sub h4_int).const_mul (3 / 2 : ℝ))
      (fun x hx ↦ (hxg_eq hx).symm) measurableSet_Ioi)
  have hxg_mean : ∫ x in Set.Ioi (0 : ℝ), x * invQuarticDensity x = 1 / 4 := by
    have h1 : Set.EqOn (fun x ↦ x * invQuarticDensity x) (fun x ↦ |x| * invQuarticDensity x)
        (Set.Ioi 0) := fun x hx ↦ by dsimp only; rw [abs_of_pos (Set.mem_Ioi.mp hx)]
    rw [setIntegral_congr_fun measurableSet_Ioi (h1.trans hxg_eq), integral_const_mul,
      integral_sub h3_int h4_int, h3_val, h4_val]
    norm_num
  have ⟨hf1, hxf, hf_half⟩ := stepUniformDensity_integrals
  have hmean_half : ∫ x in Set.Ioi 0, x * stepUniformDensity x =
      ∫ x in Set.Ioi 0, x * invQuarticDensity x := by rw [hf_half, hxg_mean]
  have hratio_eq : Set.EqOn (fun x ↦ stepUniformDensity x / invQuarticDensity x)
      (fun x ↦ (1 / 3 : ℝ) * (1 + x) ^ 4) (Set.Ico 0 1) := fun x hx ↦ by
    have h1 : |x| < 1 := abs_lt.mpr ⟨by linarith [hx.1], hx.2⟩
    dsimp only [stepUniformDensity, invQuarticDensity]
    rw [ite_eq_left_iff.mpr fun hn ↦ absurd h1 hn, abs_of_nonneg hx.1]; field_simp
  have hcont : ContinuousOn (fun x ↦ stepUniformDensity x / invQuarticDensity x) (Set.Ico 0 1) :=
    (continuous_const.mul ((continuous_const.add continuous_id).pow 4)).continuousOn.congr hratio_eq
  have hmono : MonotoneOn (fun x ↦ stepUniformDensity x / invQuarticDensity x) (Set.Ico 0 1) :=
    fun x hx y hy hxy ↦ by
      rw [hratio_eq hx, hratio_eq hy]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith [hx.1]) (by linarith) 4)
        (by norm_num)
  have hcx : ConvexOrder (volume.withDensity (ENNReal.ofReal ∘ stepUniformDensity))
      (volume.withDensity (ENNReal.ofReal ∘ invQuarticDensity)) :=
    convexOrder_withDensity_of_even_monotoneOn_ratio (by norm_num) stepUniformDensity_nonneg
      hg_nonneg hf1 hg1 (fun x ↦ by simp [stepUniformDensity, abs_neg]) hg_even hxf hxg
      hmean_half (fun x hx ↦ by
        have hnot : ¬ |x| < 1 := fun h ↦ by linarith [(abs_lt.mp h).2]
        simp [stepUniformDensity, hnot])
      (fun x _ ↦ invQuarticDensity_pos x)
      (by simp [stepUniformDensity, invQuarticDensity]; norm_num) hcont hmono
  have hnot := not_convexOrder_withDensity_stepUniform hg_nonneg hg1 hxg
    fun x _ ↦ invQuarticDensity_pos x
  exact ⟨stepUniformDensity, invQuarticDensity, stepUniformDensity_nonneg, hg_nonneg,
    fun heq ↦ hnot (heq ▸ hcx), hcx, hnot⟩

private def quadBumpDensity (x : ℝ) : ℝ :=
  if |x| ≤ 1 then (3 / 4 : ℝ) * (1 - x ^ 2) else 0

private def invSqDensity (x : ℝ) : ℝ :=
  (5 / 6 : ℝ) / (1 + |x|) ^ 2

/-- **Unimodal interior-maximum ratio witness**: there exist even nonnegative functions
`f, g : ℝ → ℝ` with `f 0 < g 0`, `g (1 / 2) < f (1 / 2)`, `f = 0` on `[1, ∞)`, and crossings
`0 < a₁ < 1 / 2 < a₂ < 1` yielding the `(+, -, +)` sign pattern on `(0, a₁)`, `(a₁, a₂)`,
`(a₂, ∞)`. -/
theorem exists_two_crossing_unimodal_ratio_witness :
    ∃ f g : ℝ → ℝ, ∃ a₁ a₂ : ℝ,
      (∀ x, 0 ≤ f x) ∧ (∀ x, 0 ≤ g x) ∧
      (∀ x, f (-x) = f x) ∧ (∀ x, g (-x) = g x) ∧
      f 0 < g 0 ∧ g (1 / 2) < f (1 / 2) ∧
      0 < a₁ ∧ a₁ < 1 / 2 ∧ 1 / 2 < a₂ ∧ a₂ < 1 ∧
      (∀ x ∈ Set.Ioo 0 a₁, f x ≤ g x) ∧
      (∀ x ∈ Set.Ioo a₁ a₂, g x ≤ f x) ∧
      (∀ x > a₂, f x ≤ g x) := by
  let p : ℝ → ℝ := fun x ↦ (9 / 10 : ℝ) * (1 - x) * (1 + x) ^ 3
  have hratio_eq : Set.EqOn (fun x ↦ quadBumpDensity x / invSqDensity x) p (Set.Icc 0 1) := by
    intro x hx
    have habs : |x| ≤ 1 := abs_le.mpr ⟨by linarith [hx.1], hx.2⟩
    have hpos : 0 < 1 + x := by linarith [hx.1]
    dsimp only [quadBumpDensity, invSqDensity, p]
    rw [ite_eq_left_iff.mpr fun hn ↦ absurd habs hn, abs_of_nonneg hx.1]; field_simp; ring
  have hp_cont : Continuous p :=
    (continuous_const.mul (continuous_const.sub continuous_id)).mul
      ((continuous_const.add continuous_id).pow 3)
  have hp_deriv : ∀ x : ℝ, HasDerivAt p ((9 / 10 : ℝ) * (1 + x) ^ 2 * (2 - 4 * x)) x := fun x ↦ by
    have hd1 : HasDerivAt (fun y : ℝ ↦ (9 / 10 : ℝ) * (1 - y)) (-(9 / 10 : ℝ)) x := by
      simpa using (((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).const_mul (9 / 10 : ℝ))
    have hlin : HasDerivAt (fun y : ℝ ↦ 1 + y) 1 x := by
      simpa using (hasDerivAt_id x).const_add 1
    have hd2 : HasDerivAt (fun y : ℝ ↦ (1 + y) ^ 3) (3 * (1 + x) ^ 2) x :=
      ((hasDerivAt_pow 3 (1 + x)).comp x hlin).congr_deriv (by simp)
    exact (hd1.mul hd2).congr_deriv (by ring)
  have hmono : MonotoneOn (fun x ↦ quadBumpDensity x / invSqDensity x) (Set.Icc 0 (1 / 2)) :=
    (monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2)) hp_cont.continuousOn
      (fun z _ ↦ (hp_deriv z).differentiableAt.differentiableWithinAt) fun z hz ↦ by
        rw [interior_Icc] at hz; rw [(hp_deriv z).deriv]
        have h1 : 0 ≤ (1 + z) ^ 2 := sq_nonneg _
        have h2 : 0 ≤ 2 - 4 * z := by linarith [hz.2]
        positivity).congr
      (hratio_eq.symm.mono (Set.Icc_subset_Icc_right (by norm_num : (1 / 2 : ℝ) ≤ 1)))
  have hanti : AntitoneOn (fun x ↦ quadBumpDensity x / invSqDensity x) (Set.Icc (1 / 2) 1) :=
    (antitoneOn_of_deriv_nonpos (convex_Icc (1 / 2) 1) hp_cont.continuousOn
      (fun z _ ↦ (hp_deriv z).differentiableAt.differentiableWithinAt) fun z hz ↦ by
        rw [interior_Icc] at hz; rw [(hp_deriv z).deriv]
        exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith [hz.1])).congr
      (hratio_eq.symm.mono (Set.Icc_subset_Icc_left (by norm_num : (0 : ℝ) ≤ 1 / 2)))
  have hf0_lt : quadBumpDensity 0 < invSqDensity 0 := by
    simp [quadBumpDensity, invSqDensity]; norm_num
  have hfc_gt : invSqDensity (1 / 2) < quadBumpDensity (1 / 2) := by
    have h1 : |(1 / 2 : ℝ)| ≤ 1 := by norm_num
    simp only [quadBumpDensity, invSqDensity, ite_eq_left_iff.mpr fun hn ↦ absurd h1 hn]
    norm_num
  obtain ⟨a₁, a₂, ha₁0, ha₁c, hca₂, ha₂1, hleft, hmid, hright⟩ :=
    exists_two_crossing_of_unimodal_ratio (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
      (fun x hx ↦ by
        rcases eq_or_lt_of_le hx with rfl | hx_gt
        · simp [quadBumpDensity]
        · have hnot : ¬ |x| ≤ 1 := fun h ↦ by linarith [(abs_le.mp h).2]
          simp [quadBumpDensity, hnot])
      (fun x _ ↦ by
        dsimp only [invSqDensity]; have : 0 < 1 + |x| := by linarith [abs_nonneg x]
        positivity)
      hf0_lt hfc_gt
      (hp_cont.continuousOn.congr (hratio_eq.mono (Set.Icc_subset_Icc_right (by norm_num)))) hmono
      (hp_cont.continuousOn.congr (hratio_eq.mono (Set.Icc_subset_Icc_left (by norm_num)))) hanti
  exact ⟨quadBumpDensity, invSqDensity, a₁, a₂,
    fun x ↦ by
      dsimp only [quadBumpDensity]; split_ifs with h
      · have : x ^ 2 ≤ 1 := by nlinarith [abs_le.mp h]
        linarith
      · exact le_rfl,
    fun x ↦ by
      dsimp only [invSqDensity]; have : 0 < 1 + |x| := by linarith [abs_nonneg x]
      positivity,
    fun x ↦ by simp [quadBumpDensity, abs_neg],
    fun x ↦ by simp [invSqDensity, abs_neg],
    hf0_lt, hfc_gt, ha₁0, ha₁c, hca₂, ha₂1, hleft, hmid, hright⟩

end Witnesses

end ProbabilityTheory
