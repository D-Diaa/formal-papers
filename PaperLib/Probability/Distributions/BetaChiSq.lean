/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.InformationTheory.KullbackLeibler.DivergenceBounds
public import PaperLib.Probability.Distributions.FourParamBeta

import PaperLib.InformationTheory.KullbackLeibler.ChiSqMoments
import PaperLib.InformationTheory.KullbackLeibler.ChiSqTensorization
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Distributions.Beta.Basic

/-!
# Pearson Chi-Squared Divergence for Beta Laws, Affine Rescaling, and Product Measures

This module establishes, unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), the exact closed-form Pearson $\chi^2$-divergence `InformationTheory.chiSqDiv`
between univariate and four-parameter Beta probability distributions, proves the sharp integrability
boundary at $2\eta_1 > \eta_2$ and $2\beta_1 > \beta_2$, establishes invariance of `chiSqDiv` under
measurable equivalences and nonzero-span affine rescalings, and proves multiplicative tensorization
corollaries for `1 + chiSqDiv` across finite product probability measures
`MeasureTheory.Measure.pi`.

## Main results

* `InformationTheory.chiSqDiv_ne_top_iff_integrable_sq_rnDeriv`,
  `InformationTheory.chiSqDiv_eq_ofReal_integral_sq_rnDeriv_sub_one`: $L^2(\nu)$ Radon–Nikodym
  characterization and second-moment representation of `chiSqDiv` for probability measures.
* `InformationTheory.chiSqDiv_map_measurableEquiv_of_sigmaFinite`: invariance of `chiSqDiv` under
  pushing forward $\sigma$-finite measures along any measurable equivalence.
* `InformationTheory.chiSqDiv_betaMeasure_ne_top_iff`,
  `InformationTheory.chiSqDiv_betaMeasure_eq`,
  `InformationTheory.toReal_chiSqDiv_betaMeasure_eq`: exact Euler Beta-function closed form for
  `chiSqDiv (betaMeasure η₁ β₁) (betaMeasure η₂ β₂)` in the convergent regime `η₂ < 2 * η₁` and
  `β₂ < 2 * β₁`, together with the sharp finiteness criterion.
* `InformationTheory.chiSqDiv_betaMeasure_eq_top_of_le_two_mul_left`,
  `InformationTheory.chiSqDiv_betaMeasure_eq_top_of_le_two_mul_right`: divergence to `⊤` on and
  beyond the singular boundary `2 * η₁ ≤ η₂` or `2 * β₁ ≤ β₂`.
* `InformationTheory.chiSqDiv_betaMeasure_two_eq`,
  `InformationTheory.toReal_chiSqDiv_betaMeasure_two_eq`: rational closed form when `β₁ = β₂ = 2`.
* `InformationTheory.chiSqDiv_fourParamBetaMeasure_eq_of_ne`,
  `InformationTheory.chiSqDiv_fourParamBetaMeasure_eq`,
  `InformationTheory.chiSqDiv_fourParamBetaMeasure_ne_top_iff`,
  `InformationTheory.chiSqDiv_fourParamBetaMeasure_eq_ofReal`: affine location–scale invariance for
  `ProbabilityTheory.fourParamBetaMeasure` on shared intervals `(a, b)`.
* `InformationTheory.chiSqDiv_pi_ne_top`,
  `InformationTheory.chiSqDiv_pi_eq_ofReal`,
  `InformationTheory.toReal_chiSqDiv_pi_const_add_one`: finite product tensorization corollaries of
  `chiSqDiv` on `MeasureTheory.Measure.pi`.
* `InformationTheory.chiSqDiv_betaMeasure_two_one_witness`,
  `InformationTheory.chiSqDiv_betaMeasure_two_one_one_witness`,
  `InformationTheory.chiSqDiv_betaMeasure_one_two_eq_top_witness`,
  `InformationTheory.chiSqDiv_betaMeasure_two_one_right_eq_top_witness`,
  `InformationTheory.chiSqDiv_pi_betaMeasure_fin2_witness`: explicit rational evaluations and
  boundary divergence witnesses.

## References

* A. B. Tsybakov, *Introduction to Nonparametric Estimation*, Springer, 2009, §2.4,
  `doi:10.1007/b13794`.
* N. L. Johnson, S. Kotz, and N. Balakrishnan, *Continuous Univariate Distributions*, Vol. 2,
  2nd ed., Wiley, 1995, Ch. 25, `ISBN 978-0-471-58494-0`.

## Tags

chi-squared divergence, Beta distribution, four-parameter Beta distribution, tensorization
-/

public section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal

namespace InformationTheory

/-! ### $L^2$ Radon–Nikodym characterization and measurable-equivalence invariance -/

section GeneralChiSq

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

private lemma integrable_sq_sub_one_of_integrable_sq_rnDeriv {μ ν : Measure α}
    [IsFiniteMeasure μ] [IsProbabilityMeasure ν]
    (hr2 : Integrable (fun x ↦ (μ.rnDeriv ν x).toReal ^ 2) ν) :
    Integrable (fun x ↦ ((μ.rnDeriv ν x).toReal - 1) ^ 2) ν := by
  have hr1 : Integrable (fun x ↦ (μ.rnDeriv ν x).toReal) ν := Measure.integrable_toReal_rnDeriv
  have hexp : (fun x ↦ ((μ.rnDeriv ν x).toReal - 1) ^ 2) =
      fun x ↦ (μ.rnDeriv ν x).toReal ^ 2 - 2 * (μ.rnDeriv ν x).toReal + 1 := by ext x; ring
  rw [hexp]
  exact (hr2.sub (hr1.const_mul 2)).add (integrable_const 1)

/-- For probability measures `μ` and `ν`, `chiSqDiv μ ν` is finite if and only if `μ ≪ ν` and the
squared Radon–Nikodym derivative `x ↦ (μ.rnDeriv ν x).toReal ^ 2` is `ν`-integrable. -/
theorem chiSqDiv_ne_top_iff_integrable_sq_rnDeriv {μ ν : Measure α}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    chiSqDiv μ ν ≠ ⊤ ↔ μ ≪ ν ∧ Integrable (fun x ↦ (μ.rnDeriv ν x).toReal ^ 2) ν := by
  refine ⟨fun hχ ↦ ⟨absolutelyContinuous_of_chiSqDiv_ne_top hχ,
    (memLp_two_rnDeriv_of_chiSqDiv_ne_top hχ).integrable_sq⟩, fun ⟨hμν, hr2⟩ ↦ ?_⟩
  have hsq := integrable_sq_sub_one_of_integrable_sq_rnDeriv hr2
  rw [chiSqDiv_of_ac hμν,
    ← ofReal_integral_eq_lintegral_ofReal hsq (ae_of_all _ fun _ ↦ sq_nonneg _)]
  exact ENNReal.ofReal_ne_top

/-- Second-moment representation of `chiSqDiv` for probability measures `μ` and `ν` satisfying
`μ ≪ ν` and `(μ.rnDeriv ν ·).toReal ∈ L²(ν)`. -/
theorem chiSqDiv_eq_ofReal_integral_sq_rnDeriv_sub_one {μ ν : Measure α}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hμν : μ ≪ ν)
    (hr2 : Integrable (fun x ↦ (μ.rnDeriv ν x).toReal ^ 2) ν) :
    chiSqDiv μ ν = ENNReal.ofReal (∫ x, (μ.rnDeriv ν x).toReal ^ 2 ∂ν - 1) := by
  have hχ : chiSqDiv μ ν ≠ ⊤ := chiSqDiv_ne_top_iff_integrable_sq_rnDeriv.mpr ⟨hμν, hr2⟩
  rw [integral_sq_rnDeriv_eq_toReal_chiSqDiv_add_one hχ, add_sub_cancel_right,
    ENNReal.ofReal_toReal hχ]

/-- **Invariance of Pearson $\chi^2$-divergence under measurable equivalences**: pushing two
$\sigma$-finite measures `μ` and `ν` forward along `e : α ≃ᵐ β` preserves `chiSqDiv`. -/
theorem chiSqDiv_map_measurableEquiv_of_sigmaFinite (μ ν : Measure α) [SigmaFinite μ]
    [SigmaFinite ν] (e : α ≃ᵐ β) :
    chiSqDiv (μ.map e) (ν.map e) = chiSqDiv μ ν := by
  have hac_iff : μ.map e ≪ ν.map e ↔ μ ≪ ν := ⟨fun h ↦ by
    simpa only [MeasurableEquiv.map_symm_map] using h.map e.symm.measurable,
    fun h ↦ h.map e.measurable⟩
  by_cases hμν : μ ≪ ν
  · have hmap_ac : μ.map e ≪ ν.map e := hac_iff.mpr hμν
    let g : β → ℝ≥0∞ := fun y ↦
      ENNReal.ofReal ((((μ.map e).rnDeriv (ν.map e) y).toReal - 1) ^ 2)
    rw [chiSqDiv_of_ac hmap_ac, chiSqDiv_of_ac hμν,
      show (∫⁻ y, ENNReal.ofReal ((((μ.map e).rnDeriv (ν.map e) y).toReal - 1) ^ 2) ∂ν.map e) =
        ∫⁻ y, g y ∂ν.map e from rfl,
      lintegral_map (by fun_prop : Measurable g) e.measurable]
    refine lintegral_congr_ae ?_
    filter_upwards [e.measurableEmbedding.rnDeriv_map μ ν] with x hx
    dsimp only [g]; rw [hx]
  · rw [chiSqDiv_of_not_ac (mt hac_iff.mp hμν), chiSqDiv_of_not_ac hμν]

end GeneralChiSq

/-! ### Part 1: Closed-form $\chi^2$-divergence and convergence boundary for Beta distributions -/

section BetaChiSq

private lemma absolutelyContinuous_betaMeasure (η₁ β₁ : ℝ) {η₂ β₂ : ℝ}
    (hη₂ : 0 < η₂) (hβ₂ : 0 < β₂) :
    betaMeasure η₁ β₁ ≪ betaMeasure η₂ β₂ := by
  let lam : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)
  have h₁ : betaMeasure η₁ β₁ ≪ lam := by
    rw [TauCeti.Probability.betaMeasure_eq_withDensity_restrict_Ioo]
    exact withDensity_absolutelyContinuous lam (betaPDF η₁ β₁)
  have h₂ : lam ≪ betaMeasure η₂ β₂ := by
    rw [TauCeti.Probability.betaMeasure_eq_withDensity_restrict_Ioo]
    refine withDensity_absolutelyContinuous'
      (measurable_betaPDFReal η₂ β₂).ennreal_ofReal.aemeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact ENNReal.ofReal_ne_zero_iff.mpr (betaPDFReal_pos hx.1 hx.2 hη₂ hβ₂)
  exact h₁.trans h₂

private lemma toReal_rnDeriv_betaMeasure_ae_eq {η₁ η₂ β₁ β₂ : ℝ}
    (hη₁ : 0 < η₁) (hη₂ : 0 < η₂) (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) :
    (fun x ↦ ((betaMeasure η₁ β₁).rnDeriv (betaMeasure η₂ β₂) x).toReal) =ᵐ[betaMeasure η₂ β₂]
      fun x ↦ (beta η₂ β₂ / beta η₁ β₁) * (x ^ (η₁ - η₂) * (1 - x) ^ (β₁ - β₂)) := by
  have : IsProbabilityMeasure (betaMeasure η₂ β₂) := isProbabilityMeasureBeta hη₂ hβ₂
  let lam : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)
  let g : ℝ → ℝ≥0∞ := fun x ↦ betaPDF η₁ β₁ x / betaPDF η₂ β₂ x
  have hf₁ : Measurable (betaPDF η₁ β₁) := (measurable_betaPDFReal η₁ β₁).ennreal_ofReal
  have hf₂ : Measurable (betaPDF η₂ β₂) := (measurable_betaPDFReal η₂ β₂).ennreal_ofReal
  have hg : Measurable g := hf₁.div hf₂
  have hwd : (betaMeasure η₂ β₂).withDensity g = betaMeasure η₁ β₁ := by
    rw [TauCeti.Probability.betaMeasure_eq_withDensity_restrict_Ioo η₂ β₂,
      TauCeti.Probability.betaMeasure_eq_withDensity_restrict_Ioo η₁ β₁,
      ← withDensity_mul lam hf₂ hg]
    refine withDensity_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact ENNReal.mul_div_cancel
      (ENNReal.ofReal_ne_zero_iff.mpr (betaPDFReal_pos hx.1 hx.2 hη₂ hβ₂)) ENNReal.ofReal_ne_top
  have hrn : (betaMeasure η₁ β₁).rnDeriv (betaMeasure η₂ β₂) =ᵐ[betaMeasure η₂ β₂] g := by
    rw [← hwd]; exact Measure.rnDeriv_withDensity (betaMeasure η₂ β₂) hg
  filter_upwards [hrn, TauCeti.Probability.ae_mem_Ioo_betaMeasure η₂ β₂] with x hx hxI
  have hp₁ : 0 ≤ betaPDFReal η₁ β₁ x := TauCeti.Probability.betaPDFReal_nonneg hη₁ hβ₁ x
  have hp₂ : 0 < betaPDFReal η₂ β₂ x := betaPDFReal_pos hxI.1 hxI.2 hη₂ hβ₂
  have h1x : 0 < 1 - x := sub_pos.mpr hxI.2
  rw [hx]; dsimp only [g, betaPDF]
  rw [ENNReal.toReal_div, ENNReal.toReal_ofReal hp₁, ENNReal.toReal_ofReal hp₂.le,
    betaPDFReal, betaPDFReal, ite_eq_left_iff.mpr fun h ↦ (h ⟨hxI.1, hxI.2⟩).elim,
    ite_eq_left_iff.mpr fun h ↦ (h ⟨hxI.1, hxI.2⟩).elim]
  have hxpow : x ^ (η₁ - 1) / x ^ (η₂ - 1) = x ^ (η₁ - η₂) := by
    rw [← Real.rpow_sub hxI.1]; congr 1; ring
  have h1xpow : (1 - x) ^ (β₁ - 1) / (1 - x) ^ (β₂ - 1) = (1 - x) ^ (β₁ - β₂) := by
    rw [← Real.rpow_sub h1x]; congr 1; ring
  calc 1 / beta η₁ β₁ * x ^ (η₁ - 1) * (1 - x) ^ (β₁ - 1) /
        (1 / beta η₂ β₂ * x ^ (η₂ - 1) * (1 - x) ^ (β₂ - 1))
      = (beta η₂ β₂ / beta η₁ β₁) *
          ((x ^ (η₁ - 1) / x ^ (η₂ - 1)) * ((1 - x) ^ (β₁ - 1) / (1 - x) ^ (β₂ - 1))) := by
        field_simp [(beta_pos hη₁ hβ₁).ne', (beta_pos hη₂ hβ₂).ne',
          (Real.rpow_pos_of_pos hxI.1 _).ne', (Real.rpow_pos_of_pos h1x _).ne']
    _ = (beta η₂ β₂ / beta η₁ β₁) * (x ^ (η₁ - η₂) * (1 - x) ^ (β₁ - β₂)) := by
        rw [hxpow, h1xpow]

private lemma sq_toReal_rnDeriv_betaMeasure_ae_eq {η₁ η₂ β₁ β₂ : ℝ}
    (hη₁ : 0 < η₁) (hη₂ : 0 < η₂) (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) :
    (fun x ↦ ((betaMeasure η₁ β₁).rnDeriv (betaMeasure η₂ β₂) x).toReal ^ 2) =ᵐ[betaMeasure η₂ β₂]
      fun x ↦ (beta η₂ β₂ / beta η₁ β₁) ^ 2 *
        (x ^ (2 * (η₁ - η₂)) * (1 - x) ^ (2 * (β₁ - β₂))) := by
  filter_upwards [toReal_rnDeriv_betaMeasure_ae_eq hη₁ hη₂ hβ₁ hβ₂,
    TauCeti.Probability.ae_mem_Ioo_betaMeasure η₂ β₂] with x hx hxI
  rw [hx, mul_pow, mul_pow, ← Real.rpow_natCast (x ^ (η₁ - η₂)),
    ← Real.rpow_natCast ((1 - x) ^ (β₁ - β₂)), ← Real.rpow_mul hxI.1.le,
    ← Real.rpow_mul (sub_pos.mpr hxI.2).le]
  simp only [Nat.cast_ofNat]
  congr 2 <;> ring

private lemma integrable_sq_rnDeriv_betaMeasure_iff {η₁ η₂ β₁ β₂ : ℝ}
    (hη₁ : 0 < η₁) (hη₂ : 0 < η₂) (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) :
    Integrable (fun x ↦ ((betaMeasure η₁ β₁).rnDeriv (betaMeasure η₂ β₂) x).toReal ^ 2)
        (betaMeasure η₂ β₂) ↔
      η₂ < 2 * η₁ ∧ β₂ < 2 * β₁ := by
  rw [integrable_congr (sq_toReal_rnDeriv_betaMeasure_ae_eq hη₁ hη₂ hβ₁ hβ₂)]
  have hc : IsUnit ((beta η₂ β₂ / beta η₁ β₁) ^ 2) :=
    isUnit_iff_ne_zero.mpr (pow_ne_zero 2 (div_ne_zero (beta_pos hη₂ hβ₂).ne'
      (beta_pos hη₁ hβ₁).ne'))
  rw [integrable_const_mul_iff hc,
    TauCeti.Probability.integrable_rpow_mul_one_sub_rpow_betaMeasure_iff hη₂ hβ₂]
  exact ⟨fun ⟨hη, hβ⟩ ↦ ⟨by linarith only [hη], by linarith only [hβ]⟩,
    fun ⟨hη, hβ⟩ ↦ ⟨by linarith only [hη], by linarith only [hβ]⟩⟩

private lemma integral_sq_rnDeriv_betaMeasure_eq {η₁ η₂ β₁ β₂ : ℝ}
    (hη₁ : 0 < η₁) (hη₂ : 0 < η₂) (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂)
    (hη : η₂ < 2 * η₁) (hβ : β₂ < 2 * β₁) :
    ∫ x, ((betaMeasure η₁ β₁).rnDeriv (betaMeasure η₂ β₂) x).toReal ^ 2 ∂betaMeasure η₂ β₂ =
      beta η₂ β₂ * beta (2 * η₁ - η₂) (2 * β₁ - β₂) / beta η₁ β₁ ^ 2 := by
  rw [integral_congr_ae (sq_toReal_rnDeriv_betaMeasure_ae_eq hη₁ hη₂ hβ₁ hβ₂), integral_const_mul,
    TauCeti.Probability.integral_rpow_mul_one_sub_rpow_betaMeasure hη₂ hβ₂
      (by linarith : 0 < η₂ + 2 * (η₁ - η₂)) (by linarith : 0 < β₂ + 2 * (β₁ - β₂)),
    show η₂ + 2 * (η₁ - η₂) = 2 * η₁ - η₂ by ring,
    show β₂ + 2 * (β₁ - β₂) = 2 * β₁ - β₂ by ring]
  field_simp [(beta_pos hη₁ hβ₁).ne', (beta_pos hη₂ hβ₂).ne']

/-- **Sharp finiteness criterion for Beta $\chi^2$-divergence**: for positive shape parameters,
`chiSqDiv (betaMeasure η₁ β₁) (betaMeasure η₂ β₂)` is finite if and only if `η₂ < 2 * η₁` and
`β₂ < 2 * β₁`. -/
theorem chiSqDiv_betaMeasure_ne_top_iff {η₁ η₂ β₁ β₂ : ℝ}
    (hη₁ : 0 < η₁) (hη₂ : 0 < η₂) (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) :
    chiSqDiv (betaMeasure η₁ β₁) (betaMeasure η₂ β₂) ≠ ⊤ ↔
      η₂ < 2 * η₁ ∧ β₂ < 2 * β₁ := by
  have : IsProbabilityMeasure (betaMeasure η₁ β₁) := isProbabilityMeasureBeta hη₁ hβ₁
  have : IsProbabilityMeasure (betaMeasure η₂ β₂) := isProbabilityMeasureBeta hη₂ hβ₂
  rw [chiSqDiv_ne_top_iff_integrable_sq_rnDeriv]
  exact ⟨fun h ↦ (integrable_sq_rnDeriv_betaMeasure_iff hη₁ hη₂ hβ₁ hβ₂).mp h.2,
    fun h ↦ ⟨absolutelyContinuous_betaMeasure η₁ β₁ hη₂ hβ₂,
      (integrable_sq_rnDeriv_betaMeasure_iff hη₁ hη₂ hβ₁ hβ₂).mpr h⟩⟩

/-- **Closed-form Pearson $\chi^2$-divergence between Beta distributions**: for positive shape
parameters satisfying `η₂ < 2 * η₁` and `β₂ < 2 * β₁`,
`chiSqDiv (betaMeasure η₁ β₁) (betaMeasure η₂ β₂)` equals
`ENNReal.ofReal (beta η₂ β₂ * beta (2 * η₁ - η₂) (2 * β₁ - β₂) / beta η₁ β₁ ^ 2 - 1)`. -/
theorem chiSqDiv_betaMeasure_eq {η₁ η₂ β₁ β₂ : ℝ}
    (hη₁ : 0 < η₁) (hη₂ : 0 < η₂) (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂)
    (hη : η₂ < 2 * η₁) (hβ : β₂ < 2 * β₁) :
    chiSqDiv (ProbabilityTheory.betaMeasure η₁ β₁) (ProbabilityTheory.betaMeasure η₂ β₂) =
      ENNReal.ofReal
        (ProbabilityTheory.beta η₂ β₂ *
            ProbabilityTheory.beta (2 * η₁ - η₂) (2 * β₁ - β₂) /
            ProbabilityTheory.beta η₁ β₁ ^ 2 - 1) := by
  have : IsProbabilityMeasure (betaMeasure η₁ β₁) := isProbabilityMeasureBeta hη₁ hβ₁
  have : IsProbabilityMeasure (betaMeasure η₂ β₂) := isProbabilityMeasureBeta hη₂ hβ₂
  rw [chiSqDiv_eq_ofReal_integral_sq_rnDeriv_sub_one
      (absolutelyContinuous_betaMeasure η₁ β₁ hη₂ hβ₂)
      ((integrable_sq_rnDeriv_betaMeasure_iff hη₁ hη₂ hβ₁ hβ₂).mpr ⟨hη, hβ⟩),
    integral_sq_rnDeriv_betaMeasure_eq hη₁ hη₂ hβ₁ hβ₂ hη hβ]

private lemma one_le_beta_mul_beta_div_sq {η₁ η₂ β₁ β₂ : ℝ}
    (hη₁ : 0 < η₁) (hη₂ : 0 < η₂) (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂)
    (hη : η₂ < 2 * η₁) (hβ : β₂ < 2 * β₁) :
    1 ≤ ProbabilityTheory.beta η₂ β₂ *
      ProbabilityTheory.beta (2 * η₁ - η₂) (2 * β₁ - β₂) /
      ProbabilityTheory.beta η₁ β₁ ^ 2 := by
  have : IsProbabilityMeasure (betaMeasure η₁ β₁) := isProbabilityMeasureBeta hη₁ hβ₁
  have : IsProbabilityMeasure (betaMeasure η₂ β₂) := isProbabilityMeasureBeta hη₂ hβ₂
  have hχ : chiSqDiv (betaMeasure η₁ β₁) (betaMeasure η₂ β₂) ≠ ⊤ :=
    (chiSqDiv_betaMeasure_ne_top_iff hη₁ hη₂ hβ₁ hβ₂).mpr ⟨hη, hβ⟩
  have hm := integral_sq_rnDeriv_eq_toReal_chiSqDiv_add_one hχ
  rw [integral_sq_rnDeriv_betaMeasure_eq hη₁ hη₂ hβ₁ hβ₂ hη hβ] at hm
  linarith [ENNReal.toReal_nonneg (a := chiSqDiv (betaMeasure η₁ β₁) (betaMeasure η₂ β₂))]

/-- Real-valued form of `chiSqDiv_betaMeasure_eq` in the convergent regime `η₂ < 2 * η₁` and
`β₂ < 2 * β₁`. -/
theorem toReal_chiSqDiv_betaMeasure_eq {η₁ η₂ β₁ β₂ : ℝ}
    (hη₁ : 0 < η₁) (hη₂ : 0 < η₂) (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂)
    (hη : η₂ < 2 * η₁) (hβ : β₂ < 2 * β₁) :
    (chiSqDiv (ProbabilityTheory.betaMeasure η₁ β₁)
        (ProbabilityTheory.betaMeasure η₂ β₂)).toReal =
      ProbabilityTheory.beta η₂ β₂ *
          ProbabilityTheory.beta (2 * η₁ - η₂) (2 * β₁ - β₂) /
          ProbabilityTheory.beta η₁ β₁ ^ 2 - 1 := by
  rw [chiSqDiv_betaMeasure_eq hη₁ hη₂ hβ₁ hβ₂ hη hβ,
    ENNReal.toReal_ofReal (sub_nonneg.mpr (one_le_beta_mul_beta_div_sq hη₁ hη₂ hβ₁ hβ₂ hη hβ))]

/-- **Left-endpoint divergence boundary**: if `2 * η₁ ≤ η₂`, the density ratio singularity at `0`
is non-square-integrable and `chiSqDiv (betaMeasure η₁ β₁) (betaMeasure η₂ β₂) = ⊤`. -/
theorem chiSqDiv_betaMeasure_eq_top_of_le_two_mul_left {η₁ η₂ β₁ β₂ : ℝ}
    (hη₁ : 0 < η₁) (hη₂ : 0 < η₂) (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂)
    (hη : 2 * η₁ ≤ η₂) :
    chiSqDiv (ProbabilityTheory.betaMeasure η₁ β₁) (ProbabilityTheory.betaMeasure η₂ β₂) = ⊤ := by
  by_contra hne
  linarith [((chiSqDiv_betaMeasure_ne_top_iff hη₁ hη₂ hβ₁ hβ₂).mp hne).1]

/-- **Right-endpoint divergence boundary**: if `2 * β₁ ≤ β₂`, the density ratio singularity at `1`
is non-square-integrable and `chiSqDiv (betaMeasure η₁ β₁) (betaMeasure η₂ β₂) = ⊤`. -/
theorem chiSqDiv_betaMeasure_eq_top_of_le_two_mul_right {η₁ η₂ β₁ β₂ : ℝ}
    (hη₁ : 0 < η₁) (hη₂ : 0 < η₂) (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂)
    (hβ : 2 * β₁ ≤ β₂) :
    chiSqDiv (ProbabilityTheory.betaMeasure η₁ β₁) (ProbabilityTheory.betaMeasure η₂ β₂) = ⊤ := by
  by_contra hne
  linarith [((chiSqDiv_betaMeasure_ne_top_iff hη₁ hη₂ hβ₁ hβ₂).mp hne).2]

private lemma beta_two_right_eq {a : ℝ} (ha : 0 < a) :
    ProbabilityTheory.beta a 2 = 1 / (a * (a + 1)) := by
  calc ProbabilityTheory.beta a 2
      = ProbabilityTheory.beta (1 + 1) a := by rw [beta_comm, show (2 : ℝ) = 1 + 1 by norm_num]
    _ = 1 / (1 + a) * ProbabilityTheory.beta 1 a :=
        beta_add_one_left one_ne_zero (by linarith)
    _ = 1 / (1 + a) * (1 / a) := by rw [beta_comm 1 a, beta_one_right ha]
    _ = 1 / (a * (a + 1)) := by rw [one_div_mul_one_div, add_comm 1 a, mul_comm]

private lemma beta_two_ratio_eq {η₁ η₂ : ℝ} (hη₁ : 0 < η₁) (hη₂ : 0 < η₂) (hη : η₂ < 2 * η₁) :
    ProbabilityTheory.beta η₂ 2 * ProbabilityTheory.beta (2 * η₁ - η₂) 2 /
        ProbabilityTheory.beta η₁ 2 ^ 2 =
      (η₁ / η₂) * ((η₁ + 1) / (η₂ + 1)) *
        (η₁ / (2 * η₁ - η₂)) * ((η₁ + 1) / (2 * η₁ - η₂ + 1)) := by
  have h2η : 0 < 2 * η₁ - η₂ := sub_pos.mpr hη
  rw [beta_two_right_eq hη₂, beta_two_right_eq h2η, beta_two_right_eq hη₁]
  field_simp [hη₁.ne', hη₂.ne', h2η.ne', (by linarith : η₁ + 1 ≠ 0),
    (by linarith : η₂ + 1 ≠ 0), (by linarith : 2 * η₁ - η₂ + 1 ≠ 0)]

/-- **Closed-form rational formula at `β₁ = β₂ = 2`**: for `0 < η₁`, `0 < η₂`, and `η₂ < 2 * η₁`,
`chiSqDiv (betaMeasure η₁ 2) (betaMeasure η₂ 2)` simplifies to a four-factor rational product minus
one via `ProbabilityTheory.beta_add_one_left` and `ProbabilityTheory.beta_one_right`. -/
theorem chiSqDiv_betaMeasure_two_eq {η₁ η₂ : ℝ}
    (hη₁ : 0 < η₁) (hη₂ : 0 < η₂) (hη : η₂ < 2 * η₁) :
    chiSqDiv (ProbabilityTheory.betaMeasure η₁ 2) (ProbabilityTheory.betaMeasure η₂ 2) =
      ENNReal.ofReal
        ((η₁ / η₂) * ((η₁ + 1) / (η₂ + 1)) *
          (η₁ / (2 * η₁ - η₂)) * ((η₁ + 1) / (2 * η₁ - η₂ + 1)) - 1) := by
  rw [chiSqDiv_betaMeasure_eq hη₁ hη₂ (by norm_num) (by norm_num) hη (by norm_num),
    show (2 : ℝ) * 2 - 2 = 2 by norm_num, beta_two_ratio_eq hη₁ hη₂ hη]

/-- Real-valued rational formula for `(chiSqDiv (betaMeasure η₁ 2) (betaMeasure η₂ 2)).toReal`
when `0 < η₁`, `0 < η₂`, and `η₂ < 2 * η₁`. -/
theorem toReal_chiSqDiv_betaMeasure_two_eq {η₁ η₂ : ℝ}
    (hη₁ : 0 < η₁) (hη₂ : 0 < η₂) (hη : η₂ < 2 * η₁) :
    (chiSqDiv (ProbabilityTheory.betaMeasure η₁ 2)
        (ProbabilityTheory.betaMeasure η₂ 2)).toReal =
      (η₁ / η₂) * ((η₁ + 1) / (η₂ + 1)) *
        (η₁ / (2 * η₁ - η₂)) * ((η₁ + 1) / (2 * η₁ - η₂ + 1)) - 1 := by
  rw [toReal_chiSqDiv_betaMeasure_eq hη₁ hη₂ (by norm_num) (by norm_num) hη (by norm_num),
    show (2 : ℝ) * 2 - 2 = 2 by norm_num, beta_two_ratio_eq hη₁ hη₂ hη]

end BetaChiSq

/-! ### Part 2: Affine rescaling invariance (`fourParamBetaMeasure`) -/

section FourParamBetaChiSq

/-- **Nonzero-span affine invariance for four-parameter Beta laws**: whenever `a ≠ b` and all four
shape parameters are positive, pushing `betaMeasure` forward under `x ↦ a + (b - a) * x` preserves
`chiSqDiv`. -/
theorem chiSqDiv_fourParamBetaMeasure_eq_of_ne {η₁ η₂ β₁ β₂ a b : ℝ}
    (hη₁ : 0 < η₁) (hη₂ : 0 < η₂) (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) (hab : a ≠ b) :
    chiSqDiv (ProbabilityTheory.fourParamBetaMeasure η₁ β₁ a b)
        (ProbabilityTheory.fourParamBetaMeasure η₂ β₂ a b) =
      chiSqDiv (ProbabilityTheory.betaMeasure η₁ β₁) (ProbabilityTheory.betaMeasure η₂ β₂) := by
  have : IsProbabilityMeasure (betaMeasure η₁ β₁) := isProbabilityMeasureBeta hη₁ hβ₁
  have : IsProbabilityMeasure (betaMeasure η₂ β₂) := isProbabilityMeasureBeta hη₂ hβ₂
  have hne : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  let e : ℝ ≃ᵐ ℝ :=
    ((Homeomorph.smulOfNeZero (b - a) hne).trans (Homeomorph.addLeft a)).toMeasurableEquiv
  have he : (e : ℝ → ℝ) = fun x ↦ a + (b - a) * x := by
    funext x
    change a + (b - a) • x = a + (b - a) * x
    rw [smul_eq_mul]
  rw [fourParamBetaMeasure_def, fourParamBetaMeasure_def, ← he]
  exact chiSqDiv_map_measurableEquiv_of_sigmaFinite (betaMeasure η₁ β₁) (betaMeasure η₂ β₂) e

/-- **Affine rescaling invariance for `fourParamBetaMeasure` on `(a, b)`**: for `a < b` and
positive shape parameters `η₁, η₂, β₁, β₂`, the Pearson $\chi^2$-divergence between
`fourParamBetaMeasure η₁ β₁ a b` and `fourParamBetaMeasure η₂ β₂ a b` is independent of `(a, b)`
and coincides with `chiSqDiv (betaMeasure η₁ β₁) (betaMeasure η₂ β₂)`. -/
theorem chiSqDiv_fourParamBetaMeasure_eq {η₁ η₂ β₁ β₂ a b : ℝ}
    (hη₁ : 0 < η₁) (hη₂ : 0 < η₂) (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) (hab : a < b) :
    chiSqDiv (ProbabilityTheory.fourParamBetaMeasure η₁ β₁ a b)
        (ProbabilityTheory.fourParamBetaMeasure η₂ β₂ a b) =
      chiSqDiv (ProbabilityTheory.betaMeasure η₁ β₁) (ProbabilityTheory.betaMeasure η₂ β₂) :=
  chiSqDiv_fourParamBetaMeasure_eq_of_ne hη₁ hη₂ hβ₁ hβ₂ hab.ne

/-- Sharp finiteness criterion for `chiSqDiv` between four-parameter Beta laws sharing a
non-degenerate interval `(a, b)`. -/
theorem chiSqDiv_fourParamBetaMeasure_ne_top_iff {η₁ η₂ β₁ β₂ a b : ℝ}
    (hη₁ : 0 < η₁) (hη₂ : 0 < η₂) (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) (hab : a < b) :
    chiSqDiv (ProbabilityTheory.fourParamBetaMeasure η₁ β₁ a b)
        (ProbabilityTheory.fourParamBetaMeasure η₂ β₂ a b) ≠ ⊤ ↔
      η₂ < 2 * η₁ ∧ β₂ < 2 * β₁ := by
  rw [chiSqDiv_fourParamBetaMeasure_eq hη₁ hη₂ hβ₁ hβ₂ hab]
  exact chiSqDiv_betaMeasure_ne_top_iff hη₁ hη₂ hβ₁ hβ₂

/-- Closed-form Euler Beta expression for `chiSqDiv` between four-parameter Beta laws on `(a, b)`
in the convergent regime `η₂ < 2 * η₁` and `β₂ < 2 * β₁`. -/
theorem chiSqDiv_fourParamBetaMeasure_eq_ofReal {η₁ η₂ β₁ β₂ a b : ℝ}
    (hη₁ : 0 < η₁) (hη₂ : 0 < η₂) (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂)
    (hab : a < b) (hη : η₂ < 2 * η₁) (hβ : β₂ < 2 * β₁) :
    chiSqDiv (ProbabilityTheory.fourParamBetaMeasure η₁ β₁ a b)
        (ProbabilityTheory.fourParamBetaMeasure η₂ β₂ a b) =
      ENNReal.ofReal
        (ProbabilityTheory.beta η₂ β₂ *
            ProbabilityTheory.beta (2 * η₁ - η₂) (2 * β₁ - β₂) /
            ProbabilityTheory.beta η₁ β₁ ^ 2 - 1) := by
  rw [chiSqDiv_fourParamBetaMeasure_eq hη₁ hη₂ hβ₁ hβ₂ hab]
  exact chiSqDiv_betaMeasure_eq hη₁ hη₂ hβ₁ hβ₂ hη hβ

end FourParamBetaChiSq

/-! ### Part 3: Finite product tensorization corollaries of `chiSqDiv` on `Measure.pi` -/

section ProductChiSq

variable {ι : Type*} [Fintype ι] {α : ι → Type*} [∀ i, MeasurableSpace (α i)]

/-- **Finiteness of `chiSqDiv` on finite product measures**: if every coordinate marginal pair
`(μ i, ν i)` of probability measures has finite `chiSqDiv`, then so does
`(Measure.pi μ, Measure.pi ν)`. -/
theorem chiSqDiv_pi_ne_top {μ ν : ∀ i, Measure (α i)}
    [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)]
    (hχ : ∀ i, chiSqDiv (μ i) (ν i) ≠ ⊤) :
    chiSqDiv (Measure.pi μ) (Measure.pi ν) ≠ ⊤ :=
  (chiSqDiv_pi_ne_top_iff μ ν).mpr hχ

/-- Closed-form `ENNReal.ofReal` formula for `chiSqDiv (Measure.pi μ) (Measure.pi ν)` when every
coordinate `chiSqDiv (μ i) (ν i)` is finite. -/
theorem chiSqDiv_pi_eq_ofReal {μ ν : ∀ i, Measure (α i)}
    [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)]
    (hχ : ∀ i, chiSqDiv (μ i) (ν i) ≠ ⊤) :
    chiSqDiv (Measure.pi μ) (Measure.pi ν) =
      ENNReal.ofReal ((∏ i : ι, ((chiSqDiv (μ i) (ν i)).toReal + 1)) - 1) := by
  rw [← ENNReal.ofReal_toReal (chiSqDiv_pi_ne_top hχ)]
  congr 1
  linarith [toReal_chiSqDiv_pi_add_one hχ]

/-- Real-valued power law for `|ι|` independent copies when `chiSqDiv P Q ≠ ⊤`. -/
theorem toReal_chiSqDiv_pi_const_add_one {γ : Type*} [MeasurableSpace γ]
    {P Q : Measure γ} [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hχ : chiSqDiv P Q ≠ ⊤) :
    (chiSqDiv (Measure.pi fun _ : ι ↦ P) (Measure.pi fun _ : ι ↦ Q)).toReal + 1 =
      ((chiSqDiv P Q).toReal + 1) ^ Fintype.card ι := by
  rw [toReal_chiSqDiv_pi_add_one (fun _ ↦ hχ), Finset.prod_const, Finset.card_univ]

end ProductChiSq

/-! ### Part 4: Concrete non-vacuity and boundary sharpness witnesses -/

section Witnesses

/-- **Explicit rational witness at `(η₁, β₁) = (2, 2)` and `(η₂, β₂) = (1, 2)`**:
`p_{2,2}(x) = 6 x (1 - x)` and `p_{1,2}(x) = 2 (1 - x)` on `(0, 1)`, so
`∫₀¹ p_{2,2}(x)² / p_{1,2}(x) dx - 1 = ∫₀¹ 18 x² (1 - x) dx - 1 = 3/2 - 1 = 1/2`. -/
theorem chiSqDiv_betaMeasure_two_one_witness :
    chiSqDiv (ProbabilityTheory.betaMeasure 2 2) (ProbabilityTheory.betaMeasure 1 2) =
      ENNReal.ofReal (1 / 2) := by
  rw [chiSqDiv_betaMeasure_two_eq (by norm_num) (by norm_num) (by norm_num)]
  norm_num

/-- **Explicit rational witness at `(η₁, β₁) = (2, 1)` and `(η₂, β₂) = (1, 1)`**:
comparing `Beta(2, 1)` with density `2 x` against the uniform law `Beta(1, 1)` yields
`∫₀¹ 4 x² dx - 1 = 4/3 - 1 = 1/3`. -/
theorem chiSqDiv_betaMeasure_two_one_one_witness :
    chiSqDiv (ProbabilityTheory.betaMeasure 2 1) (ProbabilityTheory.betaMeasure 1 1) =
      ENNReal.ofReal (1 / 3) := by
  rw [chiSqDiv_betaMeasure_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)]
  norm_num [beta_one_right]

/-- **Sharpness witness at the critical left-endpoint threshold `2 * η₁ = η₂`**:
for `(η₁, β₁) = (1, 2)` and `(η₂, β₂) = (2, 2)`, both measures have strictly positive shapes and
`betaMeasure 1 2 ≪ betaMeasure 2 2`, yet `2 * 1 ≤ 2` causes `p_{1,2}(x)² / p_{2,2}(x) =
(2/3)(1 - x)/x` to diverge at `0`, giving `chiSqDiv (betaMeasure 1 2) (betaMeasure 2 2) = ⊤`. -/
theorem chiSqDiv_betaMeasure_one_two_eq_top_witness :
    chiSqDiv (ProbabilityTheory.betaMeasure 1 2) (ProbabilityTheory.betaMeasure 2 2) = ⊤ :=
  chiSqDiv_betaMeasure_eq_top_of_le_two_mul_left
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- **Sharpness witness at the critical right-endpoint threshold `2 * β₁ = β₂`**:
`chiSqDiv (betaMeasure 2 1) (betaMeasure 2 2) = ⊤`. -/
theorem chiSqDiv_betaMeasure_two_one_right_eq_top_witness :
    chiSqDiv (ProbabilityTheory.betaMeasure 2 1) (ProbabilityTheory.betaMeasure 2 2) = ⊤ :=
  chiSqDiv_betaMeasure_eq_top_of_le_two_mul_right
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- **Two-coordinate product witness on `Fin 2 → ℝ`**: for two independent rescaled Beta
coordinates `fourParamBetaMeasure 2 2 (-1) 3`, the product `chiSqDiv` against
`fourParamBetaMeasure 1 2 (-1) 3` equals
`ENNReal.ofReal ((3 / 2) ^ 2 - 1) = ENNReal.ofReal (5 / 4)`. -/
theorem chiSqDiv_pi_betaMeasure_fin2_witness :
    chiSqDiv
        (Measure.pi fun _ : Fin 2 ↦ ProbabilityTheory.fourParamBetaMeasure 2 2 (-1) 3)
        (Measure.pi fun _ : Fin 2 ↦ ProbabilityTheory.fourParamBetaMeasure 1 2 (-1) 3) =
      ENNReal.ofReal (5 / 4) := by
  let P := ProbabilityTheory.fourParamBetaMeasure 2 2 (-1) 3
  let Q := ProbabilityTheory.fourParamBetaMeasure 1 2 (-1) 3
  have : IsProbabilityMeasure P :=
    ProbabilityTheory.isProbabilityMeasure_fourParamBetaMeasure (by norm_num) (by norm_num) (-1) 3
  have : IsProbabilityMeasure Q :=
    ProbabilityTheory.isProbabilityMeasure_fourParamBetaMeasure (by norm_num) (by norm_num) (-1) 3
  have hPQ : chiSqDiv P Q = ENNReal.ofReal (1 / 2) := by
    dsimp only [P, Q]
    rw [chiSqDiv_fourParamBetaMeasure_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num), chiSqDiv_betaMeasure_two_one_witness]
  have hfin : chiSqDiv P Q ≠ ⊤ := by rw [hPQ]; exact ENNReal.ofReal_ne_top
  rw [chiSqDiv_pi_eq_ofReal (fun _ : Fin 2 ↦ hfin)]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, hPQ]
  norm_num [ENNReal.toReal_ofReal]

end Witnesses

end InformationTheory
