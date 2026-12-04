/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Statistics.Survival.HazardAging
public import PaperLib.Statistics.Survival.ReversedHazard

import Mathlib.Analysis.Convex.Deriv
import PaperLib.Statistics.Survival.LikelihoodRatio
import TauCeti.Probability.Distributions.Exponential.Hazard
import TauCeti.Probability.Distributions.Gompertz.Cdf
import TauCeti.Probability.Distributions.Pareto.Basic
import TauCeti.Probability.Distributions.Weibull.Hazard

/-!
# Monotone Aging Intensity Classes and the Aging Intensity Order

This module develops pointwise density and differentiability evaluation bridges for
`ProbabilityTheory.agingIntensity`, `ProbabilityTheory.IsIFRA`, `ProbabilityTheory.IsDFRA`, and
`ProbabilityTheory.revHazardRate`, the Nanda--Bhattacharjee--Alam (2007) monotone aging intensity
classes `ProbabilityTheory.IsIAI` and `ProbabilityTheory.IsDAI`, and the aging intensity preorder
`ProbabilityTheory.AiOrderLe` for real Borel measures on `ℝ`. All results are proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `ProbabilityTheory.IsIAI`, `ProbabilityTheory.IsDAI`: increasing and decreasing aging intensity
  classes on `Measure ℝ`, requiring monotonicity or antitonicity of `agingIntensity μ` on
  `{t : ℝ | 0 < t ∧ 0 < survivalFun μ t ∧ survivalFun μ t < 1}`.
- `ProbabilityTheory.AiOrderLe`: aging intensity preorder $\mu \le_{\mathrm{AI}} \nu$, defined by
  `agingIntensity ν t ≤ agingIntensity μ t` for all `t > 0`.

## Main results

- `ProbabilityTheory.agingIntensity_eq_mul_hazardRate_div_cumHazardFun`,
  `ProbabilityTheory.agingIntensity_eq_mul_div_cumHazardFun_of_eq_withDensity`,
  `ProbabilityTheory.agingIntensity_eq_of_eq_withDensity`: cumulative-hazard and Lebesgue-density
  evaluation formulas for `agingIntensity`.
- `ProbabilityTheory.isIFRA_iff_one_le_agingIntensity_of_differentiableOn`,
  `ProbabilityTheory.isDFRA_iff_agingIntensity_le_one_of_differentiableOn`: differentiability-based
  aging-intensity characterizations of `IsIFRA` and `IsDFRA` on `(0, ∞)` without requiring
  continuity or strict positivity of `hazardRate`.
- `ProbabilityTheory.survivalFun_weibullMeasure_pos`, `ProbabilityTheory.revHazardRate_expMeasure`,
  `ProbabilityTheory.revHazardRate_weibullMeasure`,
  `ProbabilityTheory.revHazardRateLe_expMeasure_iff`: Weibull survival positivity, exponential and
  Weibull reversed-hazard closed forms, and exponential `RevHazardRateLe` characterization.
- `ProbabilityTheory.isIAI_iff`, `ProbabilityTheory.isDAI_iff`,
  `ProbabilityTheory.agingIntensity_le_of_isIAI`, `ProbabilityTheory.agingIntensity_le_of_isDAI`,
  `ProbabilityTheory.isIAI_weibullMeasure`, `ProbabilityTheory.isDAI_weibullMeasure`,
  `ProbabilityTheory.isIAI_expMeasure`, `ProbabilityTheory.isDAI_expMeasure`,
  `ProbabilityTheory.agingIntensity_gompertzMeasure_one_one`,
  `ProbabilityTheory.agingIntensity_paretoMeasure_one_one`,
  `ProbabilityTheory.exists_isIAI_and_not_isDAI`, `ProbabilityTheory.exists_isDAI_and_not_isIAI`:
  API characterizations, Weibull/exponential membership, Gompertz/Pareto closed forms, and strict
  separation witnesses for `IsIAI` and `IsDAI`.
- `ProbabilityTheory.aiOrderLe_def`, `ProbabilityTheory.aiOrderLe_iff`,
  `ProbabilityTheory.aiOrderLe_refl`, `ProbabilityTheory.aiOrderLe_trans`,
  `ProbabilityTheory.aiOrderLe_of_agingFasterLe`, `ProbabilityTheory.aiOrderLe_expMeasure`,
  `ProbabilityTheory.aiOrderLe_weibullMeasure_iff`,
  `ProbabilityTheory.exists_not_aiOrderLe_of_antitone_hazardRate_div`: preorder laws,
  `AgingFasterLe → AiOrderLe` bridge, exponential/Weibull characterizations, and separation from
  decreasing hazard ratio.

## References

- A. K. Nanda, S. Bhattacharjee, and S. S. Alam, "Properties of aging intensity function",
  *Statistics & Probability Letters* **77** (2007), no. 4, 365–373,
  `doi:10.1016/j.spl.2006.08.002`.
- S. Bhattacharjee, S. K. Mohanty, and A. K. Nanda, "Some properties of aging intensity function",
  *Communications in Statistics - Theory and Methods* **42** (2013), no. 8, 1463–1476.
- D. Sengupta and J. V. Deshpande, "Some results on the relative ageing of two life
  distributions", *Journal of Applied Probability* **31** (1994), no. 4, 991–1003,
  `doi:10.1017/s0021900200099514`.
- M. Shaked and J. G. Shanthikumar, *Stochastic Orders*, Springer, 2007, Chapter 1,
  `doi:10.1007/978-0-387-34675-5`.
- A. W. Marshall and I. Olkin, *Life Distributions*, Springer, 2007,
  `doi:10.1007/978-0-387-68477-2`.

## Tags

survival analysis, aging intensity, monotone aging intensity, aging intensity order, IFRA, DFRA,
reversed hazard rate
-/

public section

open Filter Function MeasureTheory Set
open scoped ENNReal Topology

namespace ProbabilityTheory

/-! ### 1. Pointwise aging-intensity, `IsIFRA`/`IsDFRA`, and reversed-hazard evaluations -/

section EvaluationBridges

private lemma div_one_sub_exp_neg_eq {a u : ℝ} (hu : 0 < u) :
    a * Real.exp (-u) / (1 - Real.exp (-u)) = a / (Real.exp u - 1) := by
  have hexp_gt : 1 < Real.exp u := Real.one_lt_exp_iff.mpr hu
  have hexp_lt : Real.exp (-u) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hu)
  rw [div_eq_div_iff (sub_ne_zero.mpr hexp_lt.ne') (sub_ne_zero.mpr hexp_gt.ne')]
  calc a * Real.exp (-u) * (Real.exp u - 1)
      = a * (Real.exp (-u) * Real.exp u - Real.exp (-u)) := by ring
    _ = a * (1 - Real.exp (-u)) := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]

/-- Cumulative-hazard ratio formula `agingIntensity μ t = t * hazardRate μ t / cumHazardFun μ t`
whenever `0 < t`, `survivalFun μ 0 = 1`, `cdf μ` is AC on `[0, t]`, and `0 < survivalFun μ t`. -/
theorem agingIntensity_eq_mul_hazardRate_div_cumHazardFun {μ : Measure ℝ} {t : ℝ} (ht : 0 < t)
    (h0 : survivalFun μ 0 = 1) (hac : AbsolutelyContinuousOnInterval (cdf μ) 0 t)
    (hSt : 0 < survivalFun μ t) :
    agingIntensity μ t = t * hazardRate μ t / cumHazardFun μ t := by
  have hS_uIcc : ∀ u ∈ Set.uIcc 0 t, 0 < survivalFun μ u :=
    fun u hu ↦ hSt.trans_le (antitone_survivalFun μ ((Set.uIcc_of_le ht.le ▸ hu).2))
  rw [agingIntensity_def, arithMeanHazard_eq_cumHazardFun_div ht.ne' h0 hac hS_uIcc,
    div_div_eq_mul_div, mul_comm]

/-- Density-hazard ratio formula `agingIntensity μ t = (t * (f t / survivalFun μ t)) /
cumHazardFun μ t` for a probability measure with nonnegative density `f` and right-hand CDF
derivative `f t` at `t > 0`. -/
theorem agingIntensity_eq_mul_div_cumHazardFun_of_eq_withDensity {μ : Measure ℝ}
    [IsProbabilityMeasure μ] {f : ℝ → ℝ}
    (hμ : μ = volume.withDensity fun u ↦ ENNReal.ofReal (f u))
    (hfm : AEMeasurable f) (hnn : 0 ≤ᵐ[volume] f) (h0 : survivalFun μ 0 = 1) {t : ℝ} (ht : 0 < t)
    (hSt : 0 < survivalFun μ t) (hd : HasDerivWithinAt (cdf μ) (f t) (Set.Ici t) t) :
    agingIntensity μ t = (t * (f t / survivalFun μ t)) / cumHazardFun μ t := by
  rw [agingIntensity_eq_mul_hazardRate_div_cumHazardFun ht h0
      (TauCeti.Probability.absolutelyContinuousOnInterval_cdf_of_eq_withDensity hμ hfm hnn 0 t) hSt,
    hazardRate_eq_div_of_hasDerivWithinAt hd hSt]

/-- Log-survival density formula `agingIntensity μ t = (-t * f t) / (survivalFun μ t *
Real.log (survivalFun μ t))` for a probability measure with nonnegative density `f` and right-hand
CDF derivative `f t` at `t > 0`. -/
theorem agingIntensity_eq_of_eq_withDensity {μ : Measure ℝ} [IsProbabilityMeasure μ] {f : ℝ → ℝ}
    (hμ : μ = volume.withDensity fun u ↦ ENNReal.ofReal (f u))
    (hfm : AEMeasurable f) (hnn : 0 ≤ᵐ[volume] f) (h0 : survivalFun μ 0 = 1) {t : ℝ} (ht : 0 < t)
    (hSt : 0 < survivalFun μ t) (hd : HasDerivWithinAt (cdf μ) (f t) (Set.Ici t) t) :
    agingIntensity μ t = (-t * f t) / (survivalFun μ t * Real.log (survivalFun μ t)) := by
  rw [agingIntensity_eq_mul_div_cumHazardFun_of_eq_withDensity hμ hfm hnn h0 ht hSt hd,
    cumHazardFun_def, mul_div_assoc', div_div, mul_neg, div_neg, ← neg_div, neg_mul]

private theorem monotoneOn_and_antitoneOn_cumHazardFun_div_of_differentiableOn {μ : Measure ℝ}
    (h0 : survivalFun μ 0 = 1) (hac : ∀ t > 0, AbsolutelyContinuousOnInterval (cdf μ) 0 t)
    (hpos : ∀ t > 0, 0 < survivalFun μ t) (hlt1 : ∀ t > 0, survivalFun μ t < 1)
    (hdiff : DifferentiableOn ℝ (cdf μ) (Set.Ioi 0)) :
    (MonotoneOn (fun t ↦ cumHazardFun μ t / t) (Set.Ioi 0) ↔ ∀ t > 0, 1 ≤ agingIntensity μ t) ∧
      (AntitoneOn (fun t ↦ cumHazardFun μ t / t) (Set.Ioi 0) ↔
        ∀ t > 0, agingIntensity μ t ≤ 1) := by
  -- Step 1: Differentiate `t ↦ cumHazardFun μ t / t` on `(0, ∞)` using `HasDerivAt (cdf μ)`.
  have hd : ∀ t > 0, 0 < cumHazardFun μ t ∧ HasDerivAt (fun u ↦ cumHazardFun μ u / u)
      ((hazardRate μ t * t - cumHazardFun μ t) / t ^ 2) t := fun t ht ↦ by
    have hΛ_pos : 0 < cumHazardFun μ t := by
      rw [cumHazardFun_def]; exact neg_pos.mpr (Real.log_neg (hpos t ht) (hlt1 t ht))
    have hcdf_d : HasDerivAt (cdf μ) (deriv (cdf μ) t) t :=
      ((hdiff t ht).differentiableAt (Ioi_mem_nhds ht)).hasDerivAt
    have hΛ_d : HasDerivAt (cumHazardFun μ) (hazardRate μ t) t := by
      rw [hazardRate_eq_div_of_hasDerivAt hcdf_d (hpos t ht)]
      exact hasDerivAt_cumHazardFun hcdf_d (hpos t ht)
    exact ⟨hΛ_pos, by simpa using hΛ_d.fun_div (hasDerivAt_id' t) ht.ne'⟩
  have hcont_q : ContinuousOn (fun u ↦ cumHazardFun μ u / u) (Set.Ioi 0) :=
    fun t ht ↦ (hd t ht).2.differentiableAt.continuousAt.continuousWithinAt
  have hdiff_q : DifferentiableOn ℝ (fun u ↦ cumHazardFun μ u / u) (interior (Set.Ioi 0)) :=
    fun t ht ↦ by rw [interior_Ioi] at ht; exact (hd t ht).2.differentiableAt.differentiableWithinAt
  -- Step 2: Relate the sign of the derivative to `1 ≤ agingIntensity μ t` and `≤ 1`.
  have hs1 : ∀ t > 0, 1 ≤ agingIntensity μ t ↔
      0 ≤ (hazardRate μ t * t - cumHazardFun μ t) / t ^ 2 := fun t ht ↦ by
    rw [agingIntensity_eq_mul_hazardRate_div_cumHazardFun ht h0 (hac t ht) (hpos t ht),
      one_le_div (hd t ht).1, le_div_iff₀ (sq_pos_of_pos ht), zero_mul, sub_nonneg, mul_comm]
  have hs2 : ∀ t > 0, agingIntensity μ t ≤ 1 ↔
      (hazardRate μ t * t - cumHazardFun μ t) / t ^ 2 ≤ 0 := fun t ht ↦ by
    rw [agingIntensity_eq_mul_hazardRate_div_cumHazardFun ht h0 (hac t ht) (hpos t ht),
      div_le_one (hd t ht).1, div_le_iff₀ (sq_pos_of_pos ht), zero_mul, sub_nonpos, mul_comm]
  -- Step 3: Conclude by mean-value monotonicity/antitonicity on the convex open ray `(0, ∞)`.
  refine ⟨⟨fun hm t ht ↦ ?_, fun hg ↦ monotoneOn_of_deriv_nonneg (convex_Ioi 0) hcont_q hdiff_q
      fun t ht ↦ by rw [interior_Ioi] at ht; rw [(hd t ht).2.deriv, ← hs1 t ht]; exact hg t ht⟩,
    ⟨fun ha t ht ↦ ?_, fun hl ↦ antitoneOn_of_deriv_nonpos (convex_Ioi 0) hcont_q hdiff_q
      fun t ht ↦ by rw [interior_Ioi] at ht; rw [(hd t ht).2.deriv, ← hs2 t ht]; exact hl t ht⟩⟩
  · rw [hs1 t ht, ← (hd t ht).2.deriv, ← derivWithin_of_isOpen isOpen_Ioi ht]
    exact hm.derivWithin_nonneg
  · rw [hs2 t ht, ← (hd t ht).2.deriv, ← derivWithin_of_isOpen isOpen_Ioi ht]
    exact ha.derivWithin_nonpos

/-- Differentiability-based characterization `IsIFRA μ ↔ ∀ t > 0, 1 ≤ agingIntensity μ t` under AC
and differentiability of `cdf μ` on `(0, ∞)` with `0 < survivalFun μ t < 1`. -/
theorem isIFRA_iff_one_le_agingIntensity_of_differentiableOn {μ : Measure ℝ}
    (h0 : survivalFun μ 0 = 1) (hac : ∀ t > 0, AbsolutelyContinuousOnInterval (cdf μ) 0 t)
    (hpos : ∀ t > 0, 0 < survivalFun μ t) (hlt1 : ∀ t > 0, survivalFun μ t < 1)
    (hdiff : DifferentiableOn ℝ (cdf μ) (Set.Ioi 0)) :
    IsIFRA μ ↔ ∀ t > 0, 1 ≤ agingIntensity μ t := by
  have hdom : {t : ℝ | 0 < t ∧ 0 < survivalFun μ t} = Set.Ioi 0 :=
    Set.ext fun t ↦ ⟨fun h ↦ h.1, fun h ↦ ⟨h, hpos t h⟩⟩
  rw [isIFRA_iff_monotoneOn_cumHazardFun_div, hdom]
  exact (monotoneOn_and_antitoneOn_cumHazardFun_div_of_differentiableOn h0 hac hpos hlt1 hdiff).1

/-- Differentiability-based characterization `IsDFRA μ ↔ ∀ t > 0, agingIntensity μ t ≤ 1` under AC
and differentiability of `cdf μ` on `(0, ∞)` with `0 < survivalFun μ t < 1`. -/
theorem isDFRA_iff_agingIntensity_le_one_of_differentiableOn {μ : Measure ℝ}
    (h0 : survivalFun μ 0 = 1) (hac : ∀ t > 0, AbsolutelyContinuousOnInterval (cdf μ) 0 t)
    (hpos : ∀ t > 0, 0 < survivalFun μ t) (hlt1 : ∀ t > 0, survivalFun μ t < 1)
    (hdiff : DifferentiableOn ℝ (cdf μ) (Set.Ioi 0)) :
    IsDFRA μ ↔ ∀ t > 0, agingIntensity μ t ≤ 1 := by
  have hS_nn : ∀ t ≥ 0, 0 < survivalFun μ t := fun t ht ↦ by
    rcases ht.eq_or_lt with rfl | ht_pos
    · simp [h0]
    · exact hpos t ht_pos
  rw [isDFRA_iff_antitoneOn_cumHazardFun_div (by simp [h0]),
    (monotoneOn_and_antitoneOn_cumHazardFun_div_of_differentiableOn h0 hac hpos hlt1 hdiff).2]
  exact ⟨And.right, fun h ↦ ⟨hS_nn, h⟩⟩

/-- Every positive-parameter Weibull law has strictly positive survival everywhere on `ℝ`. -/
theorem survivalFun_weibullMeasure_pos {k s : ℝ} (hk : 0 < k) (hs : 0 < s) (t : ℝ) :
    0 < survivalFun (TauCeti.Probability.weibullMeasure k s) t :=
  survivalFun_pos_iff_cdf_lt_one.mpr (TauCeti.Probability.cdf_weibullMeasure_lt_one hk hs t)

/-- Reversed hazard rate `r / (Real.exp (r * t) - 1)` of `expMeasure r` on `(0, ∞)` (`0 < r`). -/
theorem revHazardRate_expMeasure {r t : ℝ} (hr : 0 < r) (ht : 0 < t) :
    revHazardRate (exponentialPDFReal r) (expMeasure r) t = r / (Real.exp (r * t) - 1) := by
  have hdiv := TauCeti.Probability.exponentialPDFReal_div_one_sub_cdf hr ht.le
  rw [← survivalFun_def, survivalFun_expMeasure_of_nonneg hr ht.le] at hdiv
  have hf : exponentialPDFReal r t = r * Real.exp (-(r * t)) := by
    have heq := (div_eq_iff (Real.exp_ne_zero _)).mp hdiv; rwa [neg_mul] at heq
  rw [revHazardRate_def, hf, cdf_expMeasure_eq hr t, ite_eq_left ht.le]
  exact div_one_sub_exp_neg_eq (mul_pos hr ht)

/-- Reversed hazard rate `(k / s) * (t / s) ^ (k - 1) / (Real.exp ((t / s) ^ k) - 1)` of
`weibullMeasure k s` on `(0, ∞)` (`0 < k`, `0 < s`). -/
theorem revHazardRate_weibullMeasure {k s t : ℝ} (hk : 0 < k) (hs : 0 < s) (ht : 0 < t) :
    revHazardRate (TauCeti.Probability.weibullPDFReal k s)
      (TauCeti.Probability.weibullMeasure k s) t =
      (k / s) * (t / s) ^ (k - 1) / (Real.exp ((t / s) ^ k) - 1) := by
  rw [revHazardRate_def, TauCeti.Probability.weibullPDFReal_of_pos hk hs ht,
    TauCeti.Probability.cdf_weibullMeasure_eq hk hs t, ite_eq_right ht.not_ge]
  exact div_one_sub_exp_neg_eq (Real.rpow_pos_of_pos (div_pos ht hs) k)

/-- Explicit characterization of `RevHazardRateLe` on positive-rate exponential laws:
`RevHazardRateLe (expMeasure r₁) (expMeasure r₂) ↔ r₂ ≤ r₁`. -/
theorem revHazardRateLe_expMeasure_iff {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    RevHazardRateLe (expMeasure r₁) (expMeasure r₂) ↔ r₂ ≤ r₁ := by
  let _ : IsProbabilityMeasure (expMeasure r₁) := isProbabilityMeasure_expMeasure hr₁
  let _ : IsProbabilityMeasure (expMeasure r₂) := isProbabilityMeasure_expMeasure hr₂
  refine ⟨fun h ↦ (stochOrderLe_expMeasure_iff hr₁ hr₂).mp (stochOrderLe_of_revHazardRateLe h),
    fun hr ↦ revHazardRateLe_of_isLikelihoodRatioDominated (ρ := volume)
      (f := exponentialPDFReal r₁) (g := exponentialPDFReal r₂) rfl rfl
      (measurable_exponentialPDFReal r₁).aemeasurable
      (measurable_exponentialPDFReal r₂).aemeasurable
      ((isLikelihoodRatioDominated_exponentialPDFReal_iff hr₁ hr₂).mpr hr)⟩

end EvaluationBridges

/-! ### 2. Monotone aging intensity classes `IsIAI` and `IsDAI` (Nanda--Bhattacharjee--Alam 2007) -/

section MonotoneAgingIntensity

/-- Increasing aging intensity (IAI) class: `agingIntensity μ` is monotone nondecreasing on
`{t : ℝ | 0 < t ∧ 0 < survivalFun μ t ∧ survivalFun μ t < 1}`. -/
class IsIAI (μ : Measure ℝ) : Prop where
  /-- Monotonicity of `agingIntensity μ` on `{t | 0 < t ∧ 0 < survivalFun μ t ∧
  survivalFun μ t < 1}`. -/
  monotoneOn_agingIntensity :
    MonotoneOn (agingIntensity μ) {t : ℝ | 0 < t ∧ 0 < survivalFun μ t ∧ survivalFun μ t < 1}

/-- Decreasing aging intensity (DAI) class: `agingIntensity μ` is antitone on
`{t : ℝ | 0 < t ∧ 0 < survivalFun μ t ∧ survivalFun μ t < 1}`. -/
class IsDAI (μ : Measure ℝ) : Prop where
  /-- Antitonicity of `agingIntensity μ` on `{t | 0 < t ∧ 0 < survivalFun μ t ∧
  survivalFun μ t < 1}`. -/
  antitoneOn_agingIntensity :
    AntitoneOn (agingIntensity μ) {t : ℝ | 0 < t ∧ 0 < survivalFun μ t ∧ survivalFun μ t < 1}

/-- Characterization of `IsIAI μ` on `{t | 0 < t ∧ 0 < survivalFun μ t ∧ survivalFun μ t < 1}`. -/
@[simp, grind =] theorem isIAI_iff {μ : Measure ℝ} :
    IsIAI μ ↔
      MonotoneOn (agingIntensity μ) {t : ℝ | 0 < t ∧ 0 < survivalFun μ t ∧ survivalFun μ t < 1} :=
  ⟨fun h ↦ h.monotoneOn_agingIntensity, fun h ↦ ⟨h⟩⟩

/-- Characterization of `IsDAI μ` on `{t | 0 < t ∧ 0 < survivalFun μ t ∧ survivalFun μ t < 1}`. -/
@[simp, grind =] theorem isDAI_iff {μ : Measure ℝ} :
    IsDAI μ ↔
      AntitoneOn (agingIntensity μ) {t : ℝ | 0 < t ∧ 0 < survivalFun μ t ∧ survivalFun μ t < 1} :=
  ⟨fun h ↦ h.antitoneOn_agingIntensity, fun h ↦ ⟨h⟩⟩

/-- Pointwise monotonicity of `agingIntensity μ` under `[IsIAI μ]`. -/
theorem agingIntensity_le_of_isIAI (μ : Measure ℝ) [IsIAI μ] {s t : ℝ} (hs : 0 < s) (hst : s ≤ t)
    (ht_pos : 0 < survivalFun μ t) (hs_lt1 : survivalFun μ s < 1) :
    agingIntensity μ s ≤ agingIntensity μ t :=
  IsIAI.monotoneOn_agingIntensity
    ⟨hs, ht_pos.trans_le (antitone_survivalFun μ hst), hs_lt1⟩
    ⟨hs.trans_le hst, ht_pos, (antitone_survivalFun μ hst).trans_lt hs_lt1⟩ hst

/-- Pointwise antitonicity of `agingIntensity μ` under `[IsDAI μ]`. -/
theorem agingIntensity_le_of_isDAI (μ : Measure ℝ) [IsDAI μ] {s t : ℝ} (hs : 0 < s) (hst : s ≤ t)
    (ht_pos : 0 < survivalFun μ t) (hs_lt1 : survivalFun μ s < 1) :
    agingIntensity μ t ≤ agingIntensity μ s :=
  IsDAI.antitoneOn_agingIntensity
    ⟨hs, ht_pos.trans_le (antitone_survivalFun μ hst), hs_lt1⟩
    ⟨hs.trans_le hst, ht_pos, (antitone_survivalFun μ hst).trans_lt hs_lt1⟩ hst

/-- Every positive-parameter Weibull law has constant aging intensity `k` and is `IsIAI`. -/
theorem isIAI_weibullMeasure {k s : ℝ} (hk : 0 < k) (hs : 0 < s) :
    IsIAI (TauCeti.Probability.weibullMeasure k s) :=
  isIAI_iff.mpr fun _ hu _ hv _ ↦ by
    rw [agingIntensity_weibullMeasure hk hs hu.1, agingIntensity_weibullMeasure hk hs hv.1]

/-- Every positive-parameter Weibull law has constant aging intensity `k` and is `IsDAI`. -/
theorem isDAI_weibullMeasure {k s : ℝ} (hk : 0 < k) (hs : 0 < s) :
    IsDAI (TauCeti.Probability.weibullMeasure k s) :=
  isDAI_iff.mpr fun _ hu _ hv _ ↦ by
    rw [agingIntensity_weibullMeasure hk hs hu.1, agingIntensity_weibullMeasure hk hs hv.1]

/-- Every positive-rate exponential law has constant aging intensity `1` and is `IsIAI`. -/
theorem isIAI_expMeasure {r : ℝ} (hr : 0 < r) : IsIAI (expMeasure r) :=
  isIAI_iff.mpr fun _ hu _ hv _ ↦ by
    rw [agingIntensity_expMeasure hr hu.1.le, agingIntensity_expMeasure hr hv.1.le]

/-- Every positive-rate exponential law has constant aging intensity `1` and is `IsDAI`. -/
theorem isDAI_expMeasure {r : ℝ} (hr : 0 < r) : IsDAI (expMeasure r) :=
  isDAI_iff.mpr fun _ hu _ hv _ ↦ by
    rw [agingIntensity_expMeasure hr hu.1.le, agingIntensity_expMeasure hr hv.1.le]

/-- Aging intensity `t * exp t / (exp t - 1)` of `gompertzMeasure 1 1` on `(0, ∞)`. -/
theorem agingIntensity_gompertzMeasure_one_one {t : ℝ} (ht : 0 < t) :
    agingIntensity (TauCeti.Probability.gompertzMeasure 1 1) t =
      t * Real.exp t / (Real.exp t - 1) := by
  have hint : ∫ u in (0 : ℝ)..t, hazardRate (TauCeti.Probability.gompertzMeasure 1 1) u =
      Real.exp t - 1 := by
    rw [intervalIntegral.integral_congr fun u hu ↦ by
      simpa using hazardRate_gompertzMeasure one_pos one_pos ((Set.uIcc_of_le ht.le ▸ hu).1)]
    simp [integral_exp]
  rw [agingIntensity_def, arithMeanHazard_of_ne_zero _ ht.ne', hint,
    show hazardRate (TauCeti.Probability.gompertzMeasure 1 1) t = Real.exp t by
      simpa using hazardRate_gompertzMeasure one_pos one_pos ht.le,
    div_div_eq_mul_div, mul_comm]

private theorem hazardRate_paretoMeasure_one_one_of_lt_one {u : ℝ} (hu : u < 1) :
    hazardRate (paretoMeasure 1 1) u = 0 := by
  have hev : cumHazardFun (paretoMeasure 1 1) =ᶠ[𝓝[≥] u] 0 := by
    filter_upwards [Ico_mem_nhdsGE hu] with v ⟨_, hv1⟩
    rw [cumHazardFun_def, survivalFun_def,
      TauCeti.Probability.cdf_paretoMeasure_eq one_pos one_pos, ite_eq_left hv1]; simp
  rw [hazardRate_def, hev.derivWithin_eq_of_mem (le_rfl : u ∈ Set.Ici u)]
  exact (hasDerivWithinAt_const u (Set.Ici u) (0 : ℝ)).derivWithin (uniqueDiffWithinAt_Ici u)

/-- Aging intensity `1 / Real.log t` of `paretoMeasure 1 1` on `(1, ∞)`. -/
theorem agingIntensity_paretoMeasure_one_one {t : ℝ} (ht : 1 < t) :
    agingIntensity (paretoMeasure 1 1) t = 1 / Real.log t := by
  have ht0 : 0 < t := zero_lt_one.trans ht
  have hae01 : ∀ᵐ u ∂volume, u ∈ Set.uIoc (0 : ℝ) 1 → hazardRate (paretoMeasure 1 1) u = 0 := by
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (1 : ℝ))] with u hu1 hu_mem
    rw [Set.uIoc_of_le zero_le_one] at hu_mem
    exact hazardRate_paretoMeasure_one_one_of_lt_one
      (lt_of_le_of_ne hu_mem.2 fun h ↦ hu1 (mem_singleton_iff.mpr h))
  have hint01 : IntervalIntegrable (hazardRate (paretoMeasure 1 1)) volume 0 1 :=
    intervalIntegrable_const.congr_ae
      ((ae_restrict_iff' measurableSet_uIoc).mpr (hae01.mono fun _ h hm ↦ (h hm).symm))
  have hval01 : ∫ u in (0 : ℝ)..1, hazardRate (paretoMeasure 1 1) u = 0 := by
    rw [intervalIntegral.integral_congr_ae hae01]; simp
  have heq1t : Set.EqOn (hazardRate (paretoMeasure 1 1)) (fun u : ℝ ↦ u⁻¹) (Set.uIcc 1 t) :=
    fun u hu ↦ by
      simpa [one_div] using hazardRate_paretoMeasure one_pos one_pos ((Set.uIcc_of_le ht.le ▸ hu).1)
  have hcont_inv : ContinuousOn (fun u : ℝ ↦ u⁻¹) (Set.uIcc 1 t) :=
    continuousOn_inv₀.mono fun u hu ↦
      (zero_lt_one.trans_le ((Set.uIcc_of_le ht.le ▸ hu).1)).ne'
  have hint1t : IntervalIntegrable (hazardRate (paretoMeasure 1 1)) volume 1 t :=
    (hcont_inv.intervalIntegrable).congr (heq1t.symm.mono Set.uIoc_subset_uIcc)
  have hval1t : ∫ u in (1 : ℝ)..t, hazardRate (paretoMeasure 1 1) u = Real.log t := by
    rw [intervalIntegral.integral_congr heq1t]
    simpa using integral_inv_of_pos zero_lt_one ht0
  have htot : ∫ u in (0 : ℝ)..t, hazardRate (paretoMeasure 1 1) u = Real.log t := by
    rw [← intervalIntegral.integral_add_adjacent_intervals hint01 hint1t, hval01, hval1t, zero_add]
  rw [agingIntensity_def, arithMeanHazard_of_ne_zero _ ht0.ne', htot,
    hazardRate_paretoMeasure one_pos one_pos ht.le]
  field_simp [ht0.ne', (Real.log_pos ht).ne']

/-- Strict separation witness: `gompertzMeasure 1 1` is a probability measure on `[0, ∞)` that is
`IsIAI` and strictly not `IsDAI`. -/
theorem exists_isIAI_and_not_isDAI :
    ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ μ (Set.Iio 0) = 0 ∧ IsIAI μ ∧ ¬ IsDAI μ := by
  let μ := TauCeti.Probability.gompertzMeasure 1 1
  let _ : IsProbabilityMeasure μ :=
    TauCeti.Probability.isProbabilityMeasure_gompertzMeasure one_pos one_pos
  -- Step 1: Verify support on `[0, ∞)` and differentiate `L(t) = t * exp t / (exp t - 1)`.
  have hIio : μ (Set.Iio 0) = 0 :=
    measure_mono_null Iio_subset_Iic_self (TauCeti.Probability.gompertzMeasure_Iic_zero 1 1)
  let g : ℝ → ℝ := fun t ↦ t * Real.exp t / (Real.exp t - 1)
  have hg_d : ∀ t ∈ Set.Ioi (0 : ℝ),
      HasDerivAt g (Real.exp t * (Real.exp t - 1 - t) / (Real.exp t - 1) ^ 2) t := fun t ht ↦ by
    have hden : Real.exp t - 1 ≠ 0 := (sub_pos.mpr (Real.one_lt_exp_iff.mpr ht)).ne'
    have hnum : HasDerivAt (fun u : ℝ ↦ u * Real.exp u) (1 * Real.exp t + t * Real.exp t) t :=
      (hasDerivAt_id t).mul (Real.hasDerivAt_exp t)
    have hsub : HasDerivAt (fun u : ℝ ↦ Real.exp u - 1) (Real.exp t) t :=
      (Real.hasDerivAt_exp t).sub_const 1
    refine (hnum.div hsub hden).congr_deriv ?_
    ring
  -- Step 2: Deduce `IsIAI μ` from `t + 1 ≤ exp t`.
  have hg_mono : MonotoneOn g (Set.Ioi 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioi 0)
      (fun t ht ↦ (hg_d t ht).differentiableAt.continuousAt.continuousWithinAt)
      (fun t ht ↦ by
        rw [interior_Ioi] at ht; exact (hg_d t ht).differentiableAt.differentiableWithinAt)
      fun t ht ↦ ?_
    rw [interior_Ioi] at ht; rw [(hg_d t ht).deriv]
    refine div_nonneg (mul_nonneg (Real.exp_nonneg t) ?_) (sq_nonneg _)
    linarith [Real.add_one_le_exp t]
  have hIAI : IsIAI μ := isIAI_iff.mpr fun s hs t ht hst ↦ by
    rw [agingIntensity_gompertzMeasure_one_one hs.1, agingIntensity_gompertzMeasure_one_one ht.1]
    exact hg_mono hs.1 ht.1 hst
  -- Step 3: Disprove `IsDAI μ` by comparing `L(1)` and `L(2)`.
  have hnot_DAI : ¬ IsDAI μ := fun h ↦ by
    let _ : IsDAI μ := h
    have hS2 : 0 < survivalFun μ 2 := by
      rw [survivalFun_def, TauCeti.Probability.one_sub_cdf_gompertzMeasure one_pos one_pos
        (by norm_num : (0 : ℝ) ≤ 2)]; positivity
    have hS1 : survivalFun μ 1 < 1 := by
      rw [survivalFun_def, TauCeti.Probability.one_sub_cdf_gompertzMeasure one_pos one_pos
        zero_le_one, Real.exp_lt_one_iff, one_mul]
      have : (1 : ℝ) < Real.exp 1 := Real.one_lt_exp_iff.mpr one_pos
      linarith
    have hle := agingIntensity_le_of_isDAI μ one_pos (by norm_num : (1 : ℝ) ≤ 2) hS2 hS1
    rw [agingIntensity_gompertzMeasure_one_one two_pos,
      agingIntensity_gompertzMeasure_one_one one_pos] at hle
    have he1 : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr one_pos
    have he2_eq : Real.exp (2 : ℝ) = Real.exp 1 ^ 2 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [he2_eq] at hle
    have hd1 : 0 < Real.exp 1 - 1 := by linarith
    have hd2 : 0 < Real.exp 1 ^ 2 - 1 := by nlinarith
    rw [div_le_div_iff₀ hd2 hd1] at hle
    have hpos : 0 < Real.exp 1 * (Real.exp 1 - 1) ^ 2 :=
      mul_pos (Real.exp_pos 1) (sq_pos_of_pos hd1)
    linarith [show 2 * Real.exp 1 ^ 2 * (Real.exp 1 - 1) -
      1 * Real.exp 1 * (Real.exp 1 ^ 2 - 1) = Real.exp 1 * (Real.exp 1 - 1) ^ 2 by ring]
  exact ⟨μ, inferInstance, hIio, hIAI, hnot_DAI⟩

/-- Strict separation witness: `paretoMeasure 1 1` is a probability measure on `[0, ∞)` that is
`IsDAI` and strictly not `IsIAI`. -/
theorem exists_isDAI_and_not_isIAI :
    ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ μ (Set.Iio 0) = 0 ∧ IsDAI μ ∧ ¬ IsIAI μ := by
  let μ := paretoMeasure 1 1
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_paretoMeasure one_pos one_pos
  have hIio : μ (Set.Iio 0) = 0 := by
    have h0 : μ (Set.Iic 0) = 0 := by
      rw [← ofReal_cdf μ 0, TauCeti.Probability.cdf_paretoMeasure_eq one_pos one_pos,
        ite_eq_left zero_lt_one, ENNReal.ofReal_zero]
    exact measure_mono_null Iio_subset_Iic_self h0
  have hgt1 : ∀ {u : ℝ}, survivalFun μ u < 1 → 1 < u := fun {u} hu ↦ by
    by_contra hle; push Not at hle
    rw [survivalFun_def, TauCeti.Probability.cdf_paretoMeasure_eq one_pos one_pos] at hu
    rcases hle.eq_or_lt with rfl | hlt
    · simp at hu
    · rw [ite_eq_left hlt] at hu; linarith
  have hDAI : IsDAI μ := isDAI_iff.mpr fun s hs t ht hst ↦ by
    have hs1 : 1 < s := hgt1 hs.2.2
    have ht1 : 1 < t := hgt1 ht.2.2
    rw [agingIntensity_paretoMeasure_one_one ht1, agingIntensity_paretoMeasure_one_one hs1]
    exact one_div_le_one_div_of_le (Real.log_pos hs1)
      (Real.log_le_log (zero_lt_one.trans hs1) hst)
  have hnot_IAI : ¬ IsIAI μ := fun h ↦ by
    let _ : IsIAI μ := h
    have hS4 : 0 < survivalFun μ 4 := by
      rw [survivalFun_def, TauCeti.Probability.cdf_paretoMeasure_eq one_pos one_pos,
        ite_eq_right (by norm_num : ¬ (4 : ℝ) < 1)]; norm_num
    have hS2 : survivalFun μ 2 < 1 := by
      rw [survivalFun_def, TauCeti.Probability.cdf_paretoMeasure_eq one_pos one_pos,
        ite_eq_right (by norm_num : ¬ (2 : ℝ) < 1)]; norm_num
    have hle := agingIntensity_le_of_isIAI μ two_pos (by norm_num : (2 : ℝ) ≤ 4) hS4 hS2
    rw [agingIntensity_paretoMeasure_one_one (by norm_num : (1 : ℝ) < 2),
      agingIntensity_paretoMeasure_one_one (by norm_num : (1 : ℝ) < 4)] at hle
    have hlt : 1 / Real.log 4 < 1 / Real.log 2 :=
      one_div_lt_one_div_of_lt (Real.log_pos one_lt_two) (Real.log_lt_log two_pos (by norm_num))
    linarith
  exact ⟨μ, inferInstance, hIio, hDAI, hnot_IAI⟩

end MonotoneAgingIntensity

/-! ### 3. Aging intensity order `AiOrderLe` (Nanda--Bhattacharjee--Alam 2007) -/

section AgingIntensityOrder

/-- Aging intensity preorder $\mu \le_{\mathrm{AI}} \nu$: $L_\nu(t) \le L_\mu(t)$ for all
$t > 0$. -/
def AiOrderLe (μ ν : Measure ℝ) : Prop :=
  ∀ t : ℝ, 0 < t → agingIntensity ν t ≤ agingIntensity μ t

/-- Definitional expansion of `AiOrderLe`. -/
theorem aiOrderLe_def {μ ν : Measure ℝ} :
    AiOrderLe μ ν ↔ ∀ t : ℝ, 0 < t → agingIntensity ν t ≤ agingIntensity μ t := Iff.rfl

/-- Characterization of `AiOrderLe μ ν` on `(0, ∞)`. -/
@[simp, grind =] theorem aiOrderLe_iff {μ ν : Measure ℝ} :
    AiOrderLe μ ν ↔ ∀ t : ℝ, 0 < t → agingIntensity ν t ≤ agingIntensity μ t := Iff.rfl

/-- `AiOrderLe` is reflexive on `Measure ℝ`. -/
theorem aiOrderLe_refl (μ : Measure ℝ) : AiOrderLe μ μ := fun _ _ ↦ le_rfl

/-- `AiOrderLe` is transitive on `Measure ℝ`. -/
theorem aiOrderLe_trans {μ ν ρ : Measure ℝ} (h₁ : AiOrderLe μ ν) (h₂ : AiOrderLe ν ρ) :
    AiOrderLe μ ρ := fun t ht ↦ (h₂ t ht).trans (h₁ t ht)

/-- **Aging-faster implies aging-intensity order (Nanda--Bhattacharjee--Alam 2007):** for measures
`μ, ν` with unit initial survival, AC CDFs on `[0, t]`, `0 < S < 1` on `(0, ∞)`, and
`0 < hazardRate ν` on `(0, ∞)`, `AgingFasterLe μ ν` implies `AiOrderLe μ ν`. -/
theorem aiOrderLe_of_agingFasterLe {μ ν : Measure ℝ}
    (hμ0 : survivalFun μ 0 = 1) (hν0 : survivalFun ν 0 = 1)
    (hac_μ : ∀ t > 0, AbsolutelyContinuousOnInterval (cdf μ) 0 t)
    (hac_ν : ∀ t > 0, AbsolutelyContinuousOnInterval (cdf ν) 0 t)
    (hSμ : ∀ t > 0, 0 < survivalFun μ t ∧ survivalFun μ t < 1)
    (hSν : ∀ t > 0, 0 < survivalFun ν t ∧ survivalFun ν t < 1)
    (hν_pos : ∀ t > 0, 0 < hazardRate ν t)
    (haf : AgingFasterLe μ ν) : AiOrderLe μ ν := fun t ht ↦ by
  -- Step 1: Integrate the cross-multiplied hazard-rate monotonicity inequality on `(0, t]`.
  have hSμ_uIcc : ∀ u ∈ Set.uIcc 0 t, 0 < survivalFun μ u :=
    fun u hu ↦ (hSμ t ht).1.trans_le (antitone_survivalFun μ ((Set.uIcc_of_le ht.le ▸ hu).2))
  have hSν_uIcc : ∀ u ∈ Set.uIcc 0 t, 0 < survivalFun ν u :=
    fun u hu ↦ (hSν t ht).1.trans_le (antitone_survivalFun ν ((Set.uIcc_of_le ht.le ▸ hu).2))
  have hi_μ : IntegrableOn (hazardRate μ) (Set.Ioc 0 t) :=
    (intervalIntegrable_hazardRate (hac_μ t ht) hSμ_uIcc).1
  have hi_ν : IntegrableOn (hazardRate ν) (Set.Ioc 0 t) :=
    (intervalIntegrable_hazardRate (hac_ν t ht) hSν_uIcc).1
  have hcross : ∫ u in Set.Ioc 0 t, hazardRate μ u * hazardRate ν t ≤
      ∫ u in Set.Ioc 0 t, hazardRate μ t * hazardRate ν u :=
    setIntegral_mono_on (hi_μ.mul_const _) (hi_ν.const_mul _) measurableSet_Ioc fun u hu ↦
      (div_le_div_iff₀ (hν_pos u hu.1) (hν_pos t ht)).mp (agingFasterLe_iff.mp haf hu.1 ht hu.2)
  -- Step 2: Evaluate the integrals via `cumHazardFun` and deduce `L_ν(t) ≤ L_μ(t)`.
  rw [integral_mul_const, integral_const_mul, ← intervalIntegral.integral_of_le ht.le,
    ← intervalIntegral.integral_of_le ht.le,
    ← cumHazardFun_eq_integral_hazardRate hμ0 (hac_μ t ht) hSμ_uIcc,
    ← cumHazardFun_eq_integral_hazardRate hν0 (hac_ν t ht) hSν_uIcc] at hcross
  have hΛμ_pos : 0 < cumHazardFun μ t := by
    rw [cumHazardFun_def]; exact neg_pos.mpr (Real.log_neg (hSμ t ht).1 (hSμ t ht).2)
  have hΛν_pos : 0 < cumHazardFun ν t := by
    rw [cumHazardFun_def]; exact neg_pos.mpr (Real.log_neg (hSν t ht).1 (hSν t ht).2)
  rw [agingIntensity_eq_mul_hazardRate_div_cumHazardFun ht hν0 (hac_ν t ht) (hSν t ht).1,
    agingIntensity_eq_mul_hazardRate_div_cumHazardFun ht hμ0 (hac_μ t ht) (hSμ t ht).1,
    div_le_div_iff₀ hΛν_pos hΛμ_pos]
  nlinarith

/-- Any two positive-rate exponential laws have unit aging intensity and satisfy `AiOrderLe`. -/
theorem aiOrderLe_expMeasure {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    AiOrderLe (expMeasure r₁) (expMeasure r₂) := fun _ ht ↦ by
  rw [agingIntensity_expMeasure hr₁ ht.le, agingIntensity_expMeasure hr₂ ht.le]

/-- Scale-free Weibull aging-intensity-order characterization `AiOrderLe ↔ k₂ ≤ k₁`. -/
theorem aiOrderLe_weibullMeasure_iff {k₁ s₁ k₂ s₂ : ℝ}
    (hk₁ : 0 < k₁) (hs₁ : 0 < s₁) (hk₂ : 0 < k₂) (hs₂ : 0 < s₂) :
    AiOrderLe (TauCeti.Probability.weibullMeasure k₁ s₁)
      (TauCeti.Probability.weibullMeasure k₂ s₂) ↔ k₂ ≤ k₁ := by
  rw [aiOrderLe_iff]
  exact ⟨fun h ↦ by simpa [agingIntensity_weibullMeasure hk₁ hs₁ one_pos,
      agingIntensity_weibullMeasure hk₂ hs₂ one_pos] using h 1 one_pos,
    fun hk _ ht ↦ by rwa [agingIntensity_weibullMeasure hk₁ hs₁ ht,
      agingIntensity_weibullMeasure hk₂ hs₂ ht]⟩

/-- Separation witness: `weibullMeasure 1 1` vs `weibullMeasure 2 1` has strictly antitone hazard
ratio `1 / (2 * t)` on `(0, ∞)`, violating both `AgingFasterLe` and `AiOrderLe`. -/
theorem exists_not_aiOrderLe_of_antitone_hazardRate_div :
    ∃ μ ν : Measure ℝ, IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
      μ (Set.Iio 0) = 0 ∧ ν (Set.Iio 0) = 0 ∧
      StrictAntiOn (fun t ↦ hazardRate μ t / hazardRate ν t) (Set.Ioi 0) ∧
      ¬ AgingFasterLe μ ν ∧ ¬ AiOrderLe μ ν := by
  let μ := TauCeti.Probability.weibullMeasure 1 1
  let ν := TauCeti.Probability.weibullMeasure 2 1
  refine ⟨μ, ν, TauCeti.Probability.isProbabilityMeasure_weibullMeasure one_pos one_pos,
    TauCeti.Probability.isProbabilityMeasure_weibullMeasure two_pos one_pos,
    measure_mono_null Iio_subset_Iic_self (TauCeti.Probability.weibullMeasure_Iic_zero 1 1),
    measure_mono_null Iio_subset_Iic_self (TauCeti.Probability.weibullMeasure_Iic_zero 2 1),
    ?_, mt (agingFasterLe_weibullMeasure_iff one_pos one_pos two_pos one_pos).mp (by norm_num),
    mt (aiOrderLe_weibullMeasure_iff one_pos one_pos two_pos one_pos).mp (by norm_num)⟩
  intro s hs t _ hst
  dsimp only [μ, ν]
  rw [hazardRate_weibullMeasure one_pos one_pos hs,
    hazardRate_weibullMeasure two_pos one_pos hs,
    hazardRate_weibullMeasure one_pos one_pos (hs.trans hst),
    hazardRate_weibullMeasure two_pos one_pos (hs.trans hst)]
  have hs_rpow : (s / 1) ^ ((2 : ℝ) - 1) = s := by norm_num
  have ht_rpow : (t / 1) ^ ((2 : ℝ) - 1) = t := by norm_num
  have h1s : (s / 1) ^ ((1 : ℝ) - 1) = 1 := by norm_num
  have h1t : (t / 1) ^ ((1 : ℝ) - 1) = 1 := by norm_num
  rw [hs_rpow, ht_rpow, h1s, h1t]
  have h2s : 0 < 2 * s := mul_pos two_pos hs
  have h2st : 2 * s < 2 * t := mul_lt_mul_of_pos_left hst two_pos
  simpa using one_div_lt_one_div_of_lt h2s h2st

end AgingIntensityOrder

end ProbabilityTheory
