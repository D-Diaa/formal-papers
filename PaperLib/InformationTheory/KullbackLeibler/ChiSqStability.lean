module

public import PaperLib.InformationTheory.KullbackLeibler.ConditionalMutualInformation
public import PaperLib.InformationTheory.KullbackLeibler.DivergenceBounds
public import Mathlib.Probability.UniformOn

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Probability.Kernel.Disintegration.Integral
import Mathlib.Probability.Kernel.Disintegration.Unique
import TauCeti.InformationTheory.KullbackLeibler.ChainRule
import TauCeti.InformationTheory.KullbackLeibler.Finite
import TauCeti.InformationTheory.KullbackLeibler.Variational
import TauCeti.MeasureTheory.Measure.AbsolutelyContinuous
import TauCeti.MeasureTheory.Measure.Decomposition.Lebesgue

/-!
# Reversed Chi-Squared Stability and Mutual-Information Expectation Tail Bounds

This module develops two families of non-asymptotic information-theoretic inequalities:

1. **Kullback–Leibler versus reversed $\chi^2$-divergence stability bounds**: closed-form finite
   sum representations of `InformationTheory.chiSqDiv`, pointwise scalar logarithmic-quadratic
   bounds for `-Real.log t + (t - 1)`, general and finite-space ratio-bounded upper bounds
   `klDiv μ ν ≤ ENNReal.ofReal (1 + Real.log (1 / τ)) * chiSqDiv ν μ`, and uniform-mixture
   smoothing bounds controlling `klDiv μ ((1 - τ) • ν + τ • uniformOn univ)` by
   `(1 + Real.log (|α| / τ)) * (chiSqDiv ν μ + τ) + τ`.
2. **Donsker–Varadhan and mutual-information expectation tail bounds**: layercake exponential moment
   bounds for sub-exponential tails (`∫ exp (c * f) ∂μ ≤ (1 - c)⁻¹` for `0 < c < 1`), joint and
   conditional-disintegration Donsker–Varadhan expectation bounds in terms of
   `InformationTheory.mutualInfoRV` and `InformationTheory.condMutualInfoRV`, and the
   sub-exponential selector expectation bound `∫ ω, sel (Y ω) (S ω) ∂P ≤ 2 * (I(S; Y) + log 2)`.

## Main declarations

* `InformationTheory.chiSqDiv_eq_ofReal_sum_singleton`,
  `InformationTheory.chiSqDiv_eq_ofReal_sum_filter_singleton`,
  `InformationTheory.toReal_chiSqDiv_eq_sum_singleton`,
  `InformationTheory.toReal_chiSqDiv_rev_eq_sum_singleton`,
  `InformationTheory.chiSqDiv_ne_top_of_ac`,
  `InformationTheory.chiSqDiv_ne_top_iff_ac`: finite-space closed-form representations and
  finiteness characterization for `chiSqDiv`.
* `InformationTheory.neg_log_add_sub_one_le_piecewise`,
  `InformationTheory.neg_log_add_sub_one_le_of_le`,
  `InformationTheory.neg_log_add_sub_add_le`,
  `InformationTheory.mul_sub_one_sq_sub_sub_one_sq_le`: elementary scalar logarithmic and quadratic
  estimates.
* `InformationTheory.klDiv_le_mul_chiSqDiv_of_ae_le_rnDeriv`,
  `InformationTheory.toReal_klDiv_le_mul_toReal_chiSqDiv_of_ae_le_rnDeriv`,
  `InformationTheory.klDiv_le_mul_chiSqDiv_of_smul_le`,
  `InformationTheory.toReal_klDiv_le_mul_toReal_chiSqDiv_of_smul_le`,
  `InformationTheory.klDiv_le_mul_chiSqDiv_of_forall_mul_le`,
  `InformationTheory.toReal_klDiv_le_mul_toReal_chiSqDiv_of_forall_mul_le`: ratio-bounded KL versus
  reversed `χ²`-divergence inequalities.
* `InformationTheory.isProbabilityMeasure_smul_add_smul_uniformOn`,
  `InformationTheory.klDiv_smul_add_smul_uniformOn_ne_top`,
  `InformationTheory.toReal_klDiv_smul_add_smul_uniformOn_le`,
  `InformationTheory.klDiv_smul_add_smul_uniformOn_le`: uniform-mixture smoothing KL stability
  bounds.
* `InformationTheory.integrable_exp_mul_of_tail_le`,
  `InformationTheory.integral_exp_mul_le_of_tail_le`,
  `InformationTheory.integrable_exp_half_mul_of_tail_le`,
  `InformationTheory.integral_exp_half_mul_le_two_of_tail_le`: layercake exponential MGF bounds
  under one-sided sub-exponential tails.
* `InformationTheory.ofReal_mul_integral_sub_log_integral_exp_le_mutualInfo`,
  `InformationTheory.ofReal_mul_integral_sub_sup_log_mgf_le_mutualInfoRV`,
  `InformationTheory.integral_le_inv_mul_mutualInfoRV_add_sup_log_mgf_of_measurable`,
  `InformationTheory.integral_le_inv_mul_mutualInfoRV_add_sup_log_mgf_of_countable`,
  `InformationTheory.integral_le_inv_mul_mutualInfoRV_add_sup_log_mgf`,
  `InformationTheory.integral_sel_le_inv_mul_mutualInfoRV_add_sup_log_mgf`,
  `InformationTheory.integral_sel_le_two_mul_mutualInfoRV_add_log_two`,
  `InformationTheory.integral_le_two_mul_mutualInfoRV_add_log_two`,
  `InformationTheory.mutualInfoRV_eq_lintegral_klDiv_condKernel`,
  `InformationTheory.integral_le_inv_mul_mutualInfoRV_add_integral_log_mgf`,
  `InformationTheory.integral_le_inv_mul_condMutualInfoRV_add_sup_log_mgf`,
  `InformationTheory.integral_le_two_mul_condMutualInfoRV_add_log_two`: Donsker–Varadhan mutual
  information and conditional mutual information expectation bounds.
* `InformationTheory.exists_bool_klDiv_le_mul_chiSqDiv_witness`,
  `InformationTheory.exists_bool_chiSqDiv_rev_lt_klDiv_witness`,
  `InformationTheory.exists_bool_uniformOn_smoothing_witness`,
  `InformationTheory.exists_bool_mutualInfoRV_expectation_sharp_witness`,
  `InformationTheory.exists_bool_mutualInfoRV_tail_witness`: concrete non-vacuity and sharpness
  witnesses on `Bool`.
-/

public section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

namespace InformationTheory

/-! ### Finite-space closed-form characterizations of `chiSqDiv` -/

section FiniteChiSq

variable {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
  {μ ν : Measure α} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

omit [MeasurableSingletonClass α] in
private lemma chiSqDiv_singleton_term_eq (hμν : μ ≪ ν) (x : α) :
    ENNReal.ofReal (((μ.rnDeriv ν x).toReal - 1) ^ 2) * ν {x} =
      ENNReal.ofReal ((μ.real {x} - ν.real {x}) ^ 2 / ν.real {x}) := by
  by_cases hx : ν {x} = 0
  · have hμr : μ.real {x} = 0 := by simp [Measure.real, hμν hx]
    have hνr : ν.real {x} = 0 := by simp [Measure.real, hx]
    simp [hx, hμr, hνr]
  · have hν_top : ν {x} ≠ ∞ := measure_ne_top ν _
    have hνr_pos : 0 < ν.real {x} := ENNReal.toReal_pos hx hν_top
    have hrn : (μ.rnDeriv ν x).toReal = μ.real {x} / ν.real {x} := by
      rw [Measure.rnDeriv_eq_measure_singleton_div hx hν_top, ENNReal.toReal_div]
      rfl
    have hν_ofReal : ν {x} = ENNReal.ofReal (ν.real {x}) :=
      (ENNReal.ofReal_toReal hν_top).symm
    rw [hrn, hν_ofReal, ← ENNReal.ofReal_mul (sq_nonneg _)]
    congr 1
    field_simp [hνr_pos.ne']

/-- Finite-sum closed form for Pearson `χ²`-divergence when `μ ≪ ν`:
`chiSqDiv μ ν = ENNReal.ofReal (∑ x : α, (μ.real {x} - ν.real {x}) ^ 2 / ν.real {x})`, using
Lean's `0 / 0 = 0` convention on null atoms (where `μ.real {x} = ν.real {x} = 0`). -/
theorem chiSqDiv_eq_ofReal_sum_singleton [Fintype α] (hμν : μ ≪ ν) :
    chiSqDiv μ ν =
      ENNReal.ofReal (∑ x : α, (μ.real {x} - ν.real {x}) ^ 2 / ν.real {x}) := by
  rw [chiSqDiv_of_ac hμν, lintegral_fintype]
  simp_rw [chiSqDiv_singleton_term_eq hμν]
  exact (ENNReal.ofReal_sum_of_nonneg fun _ _ ↦
    div_nonneg (sq_nonneg _) measureReal_nonneg).symm

/-- Filtered finite-sum closed form for Pearson `χ²`-divergence over atoms of nonzero `ν`-mass
when `μ ≪ ν`. -/
theorem chiSqDiv_eq_ofReal_sum_filter_singleton [Fintype α]
    [DecidablePred (fun x : α ↦ ν.real {x} ≠ 0)] (hμν : μ ≪ ν) :
    chiSqDiv μ ν = ENNReal.ofReal
      (∑ x ∈ Finset.univ.filter (fun x : α ↦ ν.real {x} ≠ 0),
        (μ.real {x} - ν.real {x}) ^ 2 / ν.real {x}) := by
  rw [chiSqDiv_eq_ofReal_sum_singleton hμν]
  congr 1
  symm
  refine Finset.sum_subset (Finset.filter_subset _ _) fun x _ hxf ↦ ?_
  have hνr : ν.real {x} = 0 := by simpa using hxf
  simp [hνr]

/-- Real-valued finite-sum formula for `(chiSqDiv μ ν).toReal` when `μ ≪ ν`. -/
theorem toReal_chiSqDiv_eq_sum_singleton [Fintype α] (hμν : μ ≪ ν) :
    (chiSqDiv μ ν).toReal = ∑ x : α, (μ.real {x} - ν.real {x}) ^ 2 / ν.real {x} := by
  rw [chiSqDiv_eq_ofReal_sum_singleton hμν,
    ENNReal.toReal_ofReal (Finset.sum_nonneg fun _ _ ↦ div_nonneg (sq_nonneg _) measureReal_nonneg)]

/-- Real-valued finite-sum formula for the reversed `χ²`-divergence `(chiSqDiv ν μ).toReal`
when `ν ≪ μ`. -/
theorem toReal_chiSqDiv_rev_eq_sum_singleton [Fintype α] (hνμ : ν ≪ μ) :
    (chiSqDiv ν μ).toReal = ∑ x : α, (μ.real {x} - ν.real {x}) ^ 2 / μ.real {x} := by
  rw [toReal_chiSqDiv_eq_sum_singleton hνμ]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [sub_sq, sub_sq (μ.real {x})]
  ring

/-- On a finite measurable space with measurable singletons, absolute continuity `μ ≪ ν` implies
`chiSqDiv μ ν ≠ ∞`. -/
theorem chiSqDiv_ne_top_of_ac [Finite α] (hμν : μ ≪ ν) : chiSqDiv μ ν ≠ ∞ := by
  have : Fintype α := Fintype.ofFinite α
  rw [chiSqDiv_eq_ofReal_sum_singleton hμν]
  exact ENNReal.ofReal_ne_top

/-- On a finite measurable space with measurable singletons, `chiSqDiv μ ν ≠ ∞` if and only if
`μ ≪ ν`. -/
theorem chiSqDiv_ne_top_iff_ac [Finite α] : chiSqDiv μ ν ≠ ∞ ↔ μ ≪ ν :=
  ⟨fun h ↦ by by_contra hnac; exact h (chiSqDiv_of_not_ac hnac), chiSqDiv_ne_top_of_ac⟩

end FiniteChiSq

/-! ### Elementary scalar logarithmic and quadratic inequalities -/

section ScalarBounds

private lemma neg_log_add_sub_one_le_half_sq {t : ℝ} (ht : 1 ≤ t) :
    -Real.log t + (t - 1) ≤ (1 / 2) * (t - 1) ^ 2 := by
  let h : ℝ → ℝ := fun x ↦ (1 / 2) * (x - 1) ^ 2 + Real.log x - (x - 1)
  have hderiv : ∀ x ∈ Set.Ici (1 : ℝ), HasDerivAt h ((x - 1) + x⁻¹ - 1) x := by
    intro x hx
    have hx_pos : (0 : ℝ) < x := lt_of_lt_of_le zero_lt_one hx
    have h1 : HasDerivAt (fun u ↦ (1 / 2 : ℝ) * (u - 1) ^ 2) (x - 1) x := by
      have hp : HasDerivAt (fun u : ℝ ↦ (u - 1) ^ 2) (2 * (x - 1) ^ 1 * 1) x :=
        ((hasDerivAt_id x).sub_const 1).pow 2
      exact (hp.const_mul (1 / 2 : ℝ)).congr_deriv (by ring)
    exact (h1.add (Real.hasDerivAt_log hx_pos.ne')).sub ((hasDerivAt_id x).sub_const 1)
  have hmono : MonotoneOn h (Set.Ici (1 : ℝ)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 1)
      (fun x hx ↦ (hderiv x hx).continuousAt.continuousWithinAt)
      (fun x hx ↦ (hderiv x (interior_subset hx)).differentiableAt.differentiableWithinAt)
      fun x hx ↦ ?_
    rw [interior_Ici] at hx
    have hx_pos : (0 : ℝ) < x := lt_trans zero_lt_one hx
    rw [(hderiv x hx.le).deriv]
    have hinv : x - 1 + x⁻¹ - 1 = (x - 1) ^ 2 / x := by
      field_simp [hx_pos.ne']
      ring
    rw [hinv]
    exact div_nonneg (sq_nonneg _) hx_pos.le
  have hle : h 1 ≤ h t := hmono Set.self_mem_Ici ht ht
  dsimp [h] at hle
  simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
    Real.log_one, add_zero] at hle
  linarith

/-- Piecewise quadratic upper bound on `-Real.log t + (t - 1)` for `t > 0`. -/
theorem neg_log_add_sub_one_le_piecewise {t : ℝ} (ht : 0 < t) :
    -Real.log t + (t - 1) ≤
      if 1 ≤ t then (1 / 2) * (t - 1) ^ 2 else (1 - Real.log t) * (t - 1) ^ 2 := by
  split_ifs with ht1
  · exact neg_log_add_sub_one_le_half_sq ht1
  · have hlt : t < 1 := lt_of_not_ge ht1
    have hlog := mul_le_mul_of_nonneg_left (Real.one_sub_inv_le_log_of_pos ht) ht.le
    rw [mul_sub, mul_one, mul_inv_cancel₀ ht.ne'] at hlog
    have hprod : 0 ≤ (2 - t) * ((1 - t) + t * Real.log t) :=
      mul_nonneg (by linarith) (by linarith)
    linarith [show (1 - Real.log t) * (t - 1) ^ 2 - (-Real.log t + (t - 1)) =
      (2 - t) * ((1 - t) + t * Real.log t) by ring]

/-- Uniform quadratic bound on `-Real.log t + (t - 1)` for `t ≥ τ` where `0 < τ ≤ 1`. -/
theorem neg_log_add_sub_one_le_of_le {τ t : ℝ} (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) (ht : τ ≤ t) :
    -Real.log t + (t - 1) ≤ (1 + Real.log (1 / τ)) * (t - 1) ^ 2 := by
  have ht_pos : 0 < t := lt_of_lt_of_le hτ0 ht
  have hlog_τ : 0 ≤ Real.log (1 / τ) := Real.log_nonneg ((one_le_div hτ0).mpr hτ1)
  have hpw := neg_log_add_sub_one_le_piecewise ht_pos
  split_ifs at hpw with ht1
  · refine hpw.trans (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))
  · refine hpw.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
    have hlog_le : -Real.log t ≤ Real.log (1 / τ) := by
      rw [one_div, Real.log_inv, neg_le_neg_iff]
      exact Real.log_le_log hτ0 ht
    linarith

/-- Perturbed scalar logarithmic-quadratic inequality: for `t ≥ 0` and `Δ > 0`,
`-Real.log (t + Δ) + (t + Δ - 1) ≤ (1 - Real.log (min 1 Δ)) * (t - 1) ^ 2 + Δ`. -/
theorem neg_log_add_sub_add_le {t Δ : ℝ} (ht : 0 ≤ t) (hΔ : 0 < Δ) :
    -Real.log (t + Δ) + (t + Δ - 1) ≤ (1 - Real.log (min 1 Δ)) * (t - 1) ^ 2 + Δ := by
  set m : ℝ := min 1 Δ
  have hm_pos : 0 < m := lt_min zero_lt_one hΔ
  have hm_le : m ≤ 1 := min_le_left 1 Δ
  have hlog_m : Real.log m ≤ 0 := Real.log_nonpos hm_pos.le hm_le
  by_cases ht1 : 1 ≤ t
  · have hlog_mono : Real.log t ≤ Real.log (t + Δ) :=
      Real.log_le_log (lt_of_lt_of_le zero_lt_one ht1) (by linarith)
    have hquad := neg_log_add_sub_one_le_half_sq ht1
    have hmul : (1 / 2 : ℝ) * (t - 1) ^ 2 ≤ (1 - Real.log m) * (t - 1) ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
    linarith
  · have ht_lt : t < 1 := lt_of_not_ge ht1
    by_cases hsum1 : 1 ≤ t + Δ
    · have hlog_nn : 0 ≤ Real.log (t + Δ) := Real.log_nonneg hsum1
      have hterm_nn : 0 ≤ (1 - Real.log m) * (t - 1) ^ 2 :=
        mul_nonneg (by linarith) (sq_nonneg _)
      linarith
    · have hsum_lt : t + Δ < 1 := lt_of_not_ge hsum1
      have hbd := neg_log_add_sub_one_le_of_le hm_pos hm_le (t := t + Δ)
        ((min_le_right 1 Δ).trans (le_add_of_nonneg_left ht))
      rw [one_div, Real.log_inv, ← sub_eq_add_neg] at hbd
      have hsq_le : (t + Δ - 1) ^ 2 ≤ (t - 1) ^ 2 := by
        have hsq' : (1 - (t + Δ)) ^ 2 ≤ (1 - t) ^ 2 :=
          pow_le_pow_left₀ (by linarith) (by linarith) 2
        linarith [show (t + Δ - 1) ^ 2 = (1 - (t + Δ)) ^ 2 by ring,
          show (t - 1) ^ 2 = (1 - t) ^ 2 by ring]
      have hmul : (1 - Real.log m) * (t + Δ - 1) ^ 2 ≤ (1 - Real.log m) * (t - 1) ^ 2 :=
        mul_le_mul_of_nonneg_left hsq_le (by linarith)
      linarith

/-- Attenuated quadratic comparison: for `0 ≤ c ≤ 1` and `t : ℝ`,
`(c * t - 1) ^ 2 - (t - 1) ^ 2 ≤ 1 - c`. -/
theorem mul_sub_one_sq_sub_sub_one_sq_le {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (t : ℝ) :
    (c * t - 1) ^ 2 - (t - 1) ^ 2 ≤ 1 - c := by
  have hprod : 0 ≤ (1 - c) * ((t - 1) ^ 2 + c * t ^ 2) :=
    mul_nonneg (sub_nonneg.mpr hc1) (add_nonneg (sq_nonneg _) (mul_nonneg hc0 (sq_nonneg _)))
  linarith [show (1 - c) * ((t - 1) ^ 2 + c * t ^ 2) =
    (1 - c) - ((c * t - 1) ^ 2 - (t - 1) ^ 2) by ring]

end ScalarBounds

/-! ### Ratio-bounded KL versus reversed chi-squared inequalities -/

section RatioBoundedKL

variable {α : Type*} [MeasurableSpace α]

/-- **General ratio-bounded KL versus reversed `χ²` inequality** (Radon–Nikodym form): for finite
measures `μ` and `ν` and `τ ∈ Set.Ioc 0 1`, if `τ ≤ (ν.rnDeriv μ x).toReal` `μ`-almost
everywhere, then `klDiv μ ν ≤ ENNReal.ofReal (1 + Real.log (1 / τ)) * chiSqDiv ν μ`. When
`¬ ν ≪ μ`, `chiSqDiv ν μ = ∞` and `1 + Real.log (1 / τ) > 0`, so the bound holds trivially. -/
theorem klDiv_le_mul_chiSqDiv_of_ae_le_rnDeriv {μ ν : Measure α}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {τ : ℝ} (hτ : τ ∈ Set.Ioc (0 : ℝ) 1)
    (h_ae : ∀ᵐ x ∂μ, τ ≤ (ν.rnDeriv μ x).toReal) :
    klDiv μ ν ≤ ENNReal.ofReal (1 + Real.log (1 / τ)) * chiSqDiv ν μ := by
  have hτ0 : 0 < τ := hτ.1
  have hτ1 : τ ≤ 1 := hτ.2
  have hlog_nn : 0 ≤ Real.log (1 / τ) := Real.log_nonneg ((one_le_div hτ0).mpr hτ1)
  have hC_pos : 0 < 1 + Real.log (1 / τ) := by linarith
  by_cases hνμ : ν ≪ μ
  swap
  · rw [chiSqDiv_of_not_ac hνμ, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hC_pos).ne']
    exact le_top
  have hμν : μ ≪ ν := by
    refine Measure.AbsolutelyContinuous.mk fun s hs hsν ↦ ?_
    have hle_lint : ∫⁻ x in s, ENNReal.ofReal τ ∂μ ≤ ∫⁻ x in s, ν.rnDeriv μ x ∂μ :=
      setLIntegral_mono_ae' hs (h_ae.mono fun x hx _ ↦
        (ENNReal.ofReal_le_ofReal hx).trans ENNReal.ofReal_toReal_le)
    rw [setLIntegral_const] at hle_lint
    have hle_ν : ENNReal.ofReal τ * μ s ≤ ν s :=
      hle_lint.trans (withDensity_apply _ hs ▸ Measure.withDensity_rnDeriv_le ν μ s)
    rw [hsν, nonpos_iff_eq_zero, mul_eq_zero] at hle_ν
    exact hle_ν.resolve_left (ENNReal.ofReal_pos.mpr hτ0).ne'
  rw [klDiv_eq_lintegral_klFun_of_ac hμν, chiSqDiv_of_ac hνμ,
    ← lintegral_const_mul _ (by fun_prop), ← lintegral_rnDeriv_mul hνμ (by fun_prop)]
  refine lintegral_mono_ae ?_
  filter_upwards [h_ae, Measure.inv_rnDeriv hμν, Measure.rnDeriv_lt_top ν μ,
    hμν.ae_le (Measure.rnDeriv_lt_top μ ν)] with x hx_τ hx_inv hx_νtop _
  set t : ℝ := (ν.rnDeriv μ x).toReal
  have ht_pos : 0 < t := lt_of_lt_of_le hτ0 hx_τ
  have hμ_eq : (μ.rnDeriv ν x).toReal = t⁻¹ := by
    dsimp [t]
    rw [← hx_inv, Pi.inv_apply, ENNReal.toReal_inv, inv_inv]
  have hν_eq : ν.rnDeriv μ x = ENNReal.ofReal t := (ENNReal.ofReal_toReal hx_νtop.ne).symm
  have h_id : t * klFun t⁻¹ = -Real.log t + (t - 1) := by
    rw [klFun_apply, Real.log_inv]
    field_simp [ht_pos.ne']
    ring
  rw [hν_eq, ← ENNReal.ofReal_mul ht_pos.le, hμ_eq, h_id, ← ENNReal.ofReal_mul hC_pos.le]
  exact ENNReal.ofReal_le_ofReal (neg_log_add_sub_one_le_of_le hτ0 hτ1 hx_τ)

/-- Real-valued ratio-bounded KL versus reversed `χ²` inequality (Radon–Nikodym form). -/
theorem toReal_klDiv_le_mul_toReal_chiSqDiv_of_ae_le_rnDeriv {μ ν : Measure α}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {τ : ℝ} (hτ : τ ∈ Set.Ioc (0 : ℝ) 1)
    (h_ae : ∀ᵐ x ∂μ, τ ≤ (ν.rnDeriv μ x).toReal) (hχ : chiSqDiv ν μ ≠ ∞) :
    (klDiv μ ν).toReal ≤ (1 + Real.log (1 / τ)) * (chiSqDiv ν μ).toReal := by
  have hle := klDiv_le_mul_chiSqDiv_of_ae_le_rnDeriv hτ h_ae
  have hfin : ENNReal.ofReal (1 + Real.log (1 / τ)) * chiSqDiv ν μ ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hχ
  have htoReal := ENNReal.toReal_mono hfin hle
  have hC_nn : 0 ≤ 1 + Real.log (1 / τ) := by
    linarith [Real.log_nonneg ((one_le_div hτ.1).mpr hτ.2)]
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC_nn] at htoReal

/-- **General ratio-bounded KL versus reversed `χ²` inequality** (measure-domination form): for
finite measures `μ` and `ν` and `τ ∈ Set.Ioc 0 1`, if `ENNReal.ofReal τ • μ ≤ ν`, then
`klDiv μ ν ≤ ENNReal.ofReal (1 + Real.log (1 / τ)) * chiSqDiv ν μ`. -/
theorem klDiv_le_mul_chiSqDiv_of_smul_le {μ ν : Measure α}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {τ : ℝ} (hτ : τ ∈ Set.Ioc (0 : ℝ) 1)
    (hle : ENNReal.ofReal τ • μ ≤ ν) :
    klDiv μ ν ≤ ENNReal.ofReal (1 + Real.log (1 / τ)) * chiSqDiv ν μ := by
  refine klDiv_le_mul_chiSqDiv_of_ae_le_rnDeriv hτ ?_
  obtain ⟨s, hs_meas, hs_sing, hs_μ⟩ := Measure.mutuallySingular_singularPart ν μ
  have h_ae_enn : ∀ᵐ x ∂μ, ENNReal.ofReal τ ≤ ν.rnDeriv μ x := by
    refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite measurable_const fun E hE _ ↦ ?_
    rw [setLIntegral_const]
    have hμE : μ (E ∩ s) = μ E := measure_inter_conull hs_μ
    have hsingE : ν.singularPart μ (E ∩ s) = 0 :=
      measure_mono_null Set.inter_subset_right hs_sing
    have hνE : ν (E ∩ s) = ∫⁻ x in E ∩ s, ν.rnDeriv μ x ∂μ := by
      conv_lhs => rw [Measure.haveLebesgueDecomposition_add ν μ]
      rw [add_apply, hsingE, zero_add, withDensity_apply _ (hE.inter hs_meas)]
    calc ENNReal.ofReal τ * μ E
        = (ENNReal.ofReal τ • μ) (E ∩ s) := by rw [smul_apply, smul_eq_mul, hμE]
      _ ≤ ν (E ∩ s) := hle (E ∩ s)
      _ = ∫⁻ x in E ∩ s, ν.rnDeriv μ x ∂μ := hνE
      _ ≤ ∫⁻ x in E, ν.rnDeriv μ x ∂μ := lintegral_mono_set Set.inter_subset_left
  filter_upwards [h_ae_enn, Measure.rnDeriv_lt_top ν μ] with x hx hxtop
  exact (ENNReal.ofReal_le_iff_le_toReal hxtop.ne).mp hx

/-- Real-valued ratio-bounded KL versus reversed `χ²` inequality (measure-domination form). -/
theorem toReal_klDiv_le_mul_toReal_chiSqDiv_of_smul_le {μ ν : Measure α}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {τ : ℝ} (hτ : τ ∈ Set.Ioc (0 : ℝ) 1)
    (hle : ENNReal.ofReal τ • μ ≤ ν) (hχ : chiSqDiv ν μ ≠ ∞) :
    (klDiv μ ν).toReal ≤ (1 + Real.log (1 / τ)) * (chiSqDiv ν μ).toReal := by
  have hfin : ENNReal.ofReal (1 + Real.log (1 / τ)) * chiSqDiv ν μ ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hχ
  have htoReal := ENNReal.toReal_mono hfin (klDiv_le_mul_chiSqDiv_of_smul_le hτ hle)
  have hC_nn : 0 ≤ 1 + Real.log (1 / τ) := by
    linarith [Real.log_nonneg ((one_le_div hτ.1).mpr hτ.2)]
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC_nn] at htoReal

section Finite

variable [Finite α] [MeasurableSingletonClass α]

private lemma smul_le_of_forall_mul_singleton_le {μ ν : Measure α}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {τ : ℝ} (hτ : 0 ≤ τ)
    (h : ∀ x : α, τ * μ.real {x} ≤ ν.real {x}) :
    ENNReal.ofReal τ • μ ≤ ν := by
  classical
  refine Measure.le_iff.mpr fun s _ ↦ ?_
  have hs_fin : s.Finite := Set.toFinite s
  rw [smul_apply, smul_eq_mul, ← hs_fin.coe_toFinset, ← sum_measure_singleton,
    ← sum_measure_singleton, Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ ↦ ?_
  rw [← ENNReal.ofReal_toReal (measure_ne_top μ {x}),
    ← ENNReal.ofReal_toReal (measure_ne_top ν {x}), ← ENNReal.ofReal_mul hτ]
  exact ENNReal.ofReal_le_ofReal (h x)

/-- **Finite-space ratio-bounded KL versus reversed `χ²` inequality**: if
`∀ x : α, τ * μ.real {x} ≤ ν.real {x}` for `τ ∈ Set.Ioc 0 1`, then
`klDiv μ ν ≤ ENNReal.ofReal (1 + Real.log (1 / τ)) * chiSqDiv ν μ` (unconditionally in
`ν ≪ μ`). -/
theorem klDiv_le_mul_chiSqDiv_of_forall_mul_le {μ ν : Measure α}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {τ : ℝ} (hτ : τ ∈ Set.Ioc (0 : ℝ) 1)
    (h : ∀ x : α, τ * μ.real {x} ≤ ν.real {x}) :
    klDiv μ ν ≤ ENNReal.ofReal (1 + Real.log (1 / τ)) * chiSqDiv ν μ :=
  klDiv_le_mul_chiSqDiv_of_smul_le hτ (smul_le_of_forall_mul_singleton_le hτ.1.le h)

/-- Real-valued finite-space ratio-bounded KL versus reversed `χ²` inequality under `ν ≪ μ`. -/
theorem toReal_klDiv_le_mul_toReal_chiSqDiv_of_forall_mul_le {μ ν : Measure α}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {τ : ℝ} (hτ : τ ∈ Set.Ioc (0 : ℝ) 1)
    (h : ∀ x : α, τ * μ.real {x} ≤ ν.real {x}) (hνμ : ν ≪ μ) :
    (klDiv μ ν).toReal ≤ (1 + Real.log (1 / τ)) * (chiSqDiv ν μ).toReal :=
  toReal_klDiv_le_mul_toReal_chiSqDiv_of_smul_le hτ
    (smul_le_of_forall_mul_singleton_le hτ.1.le h) (chiSqDiv_ne_top_of_ac hνμ)

end Finite

end RatioBoundedKL

/-! ### Uniform-mixture smoothing KL stability bounds -/

section UniformSmoothing

variable {α : Type*} [Nonempty α] [MeasurableSpace α]

/-- Mixing any probability measure `ν` on a nonempty finite space with `uniformOn Set.univ`
using weights `1 - τ` and `τ` (`τ ∈ Set.Ioc 0 1`) yields a probability measure. -/
theorem isProbabilityMeasure_smul_add_smul_uniformOn [Finite α] (ν : Measure α)
    [IsProbabilityMeasure ν] {τ : ℝ} (hτ : τ ∈ Set.Ioc (0 : ℝ) 1) :
    IsProbabilityMeasure
      (ENNReal.ofReal (1 - τ) • ν + ENNReal.ofReal τ • uniformOn (Set.univ : Set α)) := by
  refine ⟨?_⟩
  have h1τ : 0 ≤ 1 - τ := sub_nonneg.mpr hτ.2
  rw [add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, measure_univ, measure_univ,
    mul_one, mul_one, ← ENNReal.ofReal_add h1τ hτ.1.le, sub_add_cancel, ENNReal.ofReal_one]

omit [Nonempty α] in
private lemma uniformOn_univ_singleton [Fintype α] [MeasurableSingletonClass α] (x : α) :
    uniformOn (Set.univ : Set α) {x} = (Fintype.card α : ℝ≥0∞)⁻¹ := by
  rw [uniformOn_univ, Measure.count_singleton, one_div]

omit [Nonempty α] in
private lemma smul_add_smul_uniformOn_singleton_ne_zero [Finite α] [MeasurableSingletonClass α]
    (ν : Measure α) {τ : ℝ} (hτ0 : 0 < τ) (x : α) :
    (ENNReal.ofReal (1 - τ) • ν + ENNReal.ofReal τ • uniformOn (Set.univ : Set α)) {x} ≠ 0 := by
  have : Fintype α := Fintype.ofFinite α
  rw [add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, uniformOn_univ_singleton]
  have h1 : ENNReal.ofReal τ * (Fintype.card α : ℝ≥0∞)⁻¹ ≠ 0 :=
    mul_ne_zero (ENNReal.ofReal_pos.mpr hτ0).ne'
      (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _))
  exact ne_of_gt (lt_of_lt_of_le (pos_iff_ne_zero.mpr h1) le_add_self)

omit [Nonempty α] in
private lemma smul_add_smul_uniformOn_real_singleton [Fintype α] [MeasurableSingletonClass α]
    (ν : Measure α) [IsProbabilityMeasure ν] {τ : ℝ} (hτ : τ ∈ Set.Ioc (0 : ℝ) 1) (x : α) :
    (ENNReal.ofReal (1 - τ) • ν + ENNReal.ofReal τ • uniformOn (Set.univ : Set α)).real {x} =
      (1 - τ) * ν.real {x} + τ / (Fintype.card α : ℝ) := by
  have h1τ : 0 ≤ 1 - τ := sub_nonneg.mpr hτ.2
  rw [measureReal_def, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal h1τ,
    ENNReal.toReal_ofReal hτ.1.le, uniformOn_univ_singleton, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, div_eq_mul_inv]
  rfl

/-- Smoothing `ν` by `τ • uniformOn Set.univ` (`τ ∈ Set.Ioc 0 1`) makes `klDiv μ ν'` finite for
every probability measure `μ`. -/
theorem klDiv_smul_add_smul_uniformOn_ne_top [Finite α] [MeasurableSingletonClass α]
    (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {τ : ℝ} (hτ : τ ∈ Set.Ioc (0 : ℝ) 1) :
    klDiv μ (ENNReal.ofReal (1 - τ) • ν + ENNReal.ofReal τ • uniformOn (Set.univ : Set α)) ≠ ∞ := by
  have : Fintype α := Fintype.ofFinite α
  have : IsProbabilityMeasure
      (ENNReal.ofReal (1 - τ) • ν + ENNReal.ofReal τ • uniformOn (Set.univ : Set α)) :=
    isProbabilityMeasure_smul_add_smul_uniformOn ν hτ
  rw [TauCeti.klDiv_eq_ofReal_sum_log_singleton
    (smul_add_smul_uniformOn_singleton_ne_zero ν hτ.1)]
  exact ENNReal.ofReal_ne_top

/-- **Real-valued uniform-mixture smoothing KL bound**: for probability measures `μ, ν` on a
nonempty finite space with `ν ≪ μ` and `τ ∈ Set.Ioc 0 1`, letting
`ν' = ENNReal.ofReal (1 - τ) • ν + ENNReal.ofReal τ • uniformOn Set.univ`,
`(klDiv μ ν').toReal ≤ (1 + Real.log (|α| / τ)) * ((chiSqDiv ν μ).toReal + τ) + τ`. -/
theorem toReal_klDiv_smul_add_smul_uniformOn_le [Fintype α] [MeasurableSingletonClass α]
    (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {τ : ℝ} (hτ : τ ∈ Set.Ioc (0 : ℝ) 1) (hνμ : ν ≪ μ) :
    (klDiv μ (ENNReal.ofReal (1 - τ) • ν + ENNReal.ofReal τ • uniformOn (Set.univ : Set α))).toReal
      ≤ (1 + Real.log ((Fintype.card α : ℝ) / τ)) * ((chiSqDiv ν μ).toReal + τ) + τ := by
  set ν' : Measure α :=
    ENNReal.ofReal (1 - τ) • ν + ENNReal.ofReal τ • uniformOn (Set.univ : Set α)
  have : IsProbabilityMeasure ν' := isProbabilityMeasure_smul_add_smul_uniformOn ν hτ
  have hν'_pos : ∀ x : α, ν' {x} ≠ 0 := smul_add_smul_uniformOn_singleton_ne_zero ν hτ.1
  have hn_pos : (0 : ℝ) < Fintype.card α := Nat.cast_pos.mpr Fintype.card_pos
  have hn_ge : (1 : ℝ) ≤ Fintype.card α := by exact_mod_cast Fintype.card_pos
  have hτ0 : 0 < τ := hτ.1
  have hτ1 : τ ≤ 1 := hτ.2
  have hcard_div : 1 ≤ (Fintype.card α : ℝ) / τ := (one_le_div hτ0).mpr (hτ1.trans hn_ge)
  have hC_nn : 0 ≤ 1 + Real.log ((Fintype.card α : ℝ) / τ) := by
    linarith [Real.log_nonneg hcard_div]
  have hsum_eq : ∑ x : α, (μ.real {x} * Real.log (μ.real {x} / ν'.real {x}) +
      (ν'.real {x} - μ.real {x})) =
      ∑ x : α, μ.real {x} * Real.log (μ.real {x} / ν'.real {x}) := by
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, sum_measureReal_singleton,
      sum_measureReal_singleton, Finset.coe_univ, probReal_univ, probReal_univ, sub_self, add_zero]
  have hsum_nn : 0 ≤ ∑ x : α, (μ.real {x} * Real.log (μ.real {x} / ν'.real {x}) +
      (ν'.real {x} - μ.real {x})) := by
    refine Finset.sum_nonneg fun x _ ↦ ?_
    by_cases hμx : μ.real {x} = 0
    · simp [hμx, measureReal_nonneg]
    · have hp_pos : 0 < μ.real {x} := lt_of_le_of_ne measureReal_nonneg (Ne.symm hμx)
      have hq'_pos : 0 < ν'.real {x} := ENNReal.toReal_pos (hν'_pos x) (measure_ne_top ν' _)
      have hmul := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hq'_pos hp_pos))
        hp_pos.le
      rw [Real.log_div hq'_pos.ne' hp_pos.ne', mul_sub] at hmul
      rw [Real.log_div hp_pos.ne' hq'_pos.ne', mul_sub]
      have hdiv_eq : μ.real {x} * (ν'.real {x} / μ.real {x} - 1) = ν'.real {x} - μ.real {x} := by
        field_simp [hp_pos.ne']
      linarith
  have hkl_sum : (klDiv μ ν').toReal = ∑ x : α,
      (μ.real {x} * Real.log (μ.real {x} / ν'.real {x}) + (ν'.real {x} - μ.real {x})) := by
    rw [TauCeti.klDiv_eq_ofReal_sum_log_singleton hν'_pos, probReal_univ, probReal_univ,
      add_sub_cancel_right, hsum_eq, ENNReal.toReal_ofReal (by linarith)]
  have hterm : ∀ x : α,
      μ.real {x} * Real.log (μ.real {x} / ν'.real {x}) + (ν'.real {x} - μ.real {x}) ≤
        (1 + Real.log ((Fintype.card α : ℝ) / τ)) *
          ((μ.real {x} - ν.real {x}) ^ 2 / μ.real {x} + τ * μ.real {x}) +
          τ / (Fintype.card α : ℝ) := fun x ↦ by
    have hν'x : ν'.real {x} = (1 - τ) * ν.real {x} + τ / (Fintype.card α : ℝ) :=
      smul_add_smul_uniformOn_real_singleton ν hτ x
    by_cases hμx : μ.real {x} = 0
    · have hμ0 : μ {x} = 0 :=
        ((ENNReal.toReal_eq_zero_iff _).mp hμx).resolve_right (measure_ne_top μ _)
      have hνr0 : ν.real {x} = 0 := by simp [Measure.real, hνμ hμ0]
      simp [hμx, hν'x, hνr0]
    · set p : ℝ := μ.real {x}
      set q : ℝ := ν.real {x}
      have hp_pos : 0 < p := lt_of_le_of_ne measureReal_nonneg (Ne.symm hμx)
      have hp_le : p ≤ 1 := measureReal_le_one
      set t : ℝ := q / p
      set Δ : ℝ := τ / ((Fintype.card α : ℝ) * p)
      have ht_nn : 0 ≤ t := div_nonneg measureReal_nonneg hp_pos.le
      have hΔ_pos : 0 < Δ := by positivity
      have hν'_eq : ν'.real {x} = p * ((1 - τ) * t + Δ) := by
        rw [hν'x]; dsimp [t, Δ]; field_simp [hp_pos.ne', hn_pos.ne']
      have hlhs_eq : p * Real.log (p / ν'.real {x}) + (ν'.real {x} - p) =
          p * (-Real.log ((1 - τ) * t + Δ) + ((1 - τ) * t + Δ - 1)) := by
        rw [hν'_eq, div_mul_cancel_left₀ hp_pos.ne', Real.log_inv]; ring
      have hsc := neg_log_add_sub_add_le (mul_nonneg (sub_nonneg.mpr hτ1) ht_nn) hΔ_pos
      have hmin_ge : τ / (Fintype.card α : ℝ) ≤ min 1 Δ := by
        refine le_min ((div_le_one hn_pos).mpr (hτ1.trans hn_ge)) ?_
        dsimp [Δ]; rw [div_le_div_iff₀ hn_pos (mul_pos hn_pos hp_pos)]
        exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hn_pos.le hp_le) hτ0.le
      have hlog_bd : 1 - Real.log (min 1 Δ) ≤ 1 + Real.log ((Fintype.card α : ℝ) / τ) := by
        have h1 := Real.log_le_log (div_pos hτ0 hn_pos) hmin_ge
        have h_inv : Real.log ((Fintype.card α : ℝ) / τ) =
            -Real.log (τ / (Fintype.card α : ℝ)) := by rw [← Real.log_inv, inv_div]
        linarith
      have hquad := mul_sub_one_sq_sub_sub_one_sq_le (sub_nonneg.mpr hτ1) (by linarith) t
      have hmul_bd : (1 - Real.log (min 1 Δ)) * ((1 - τ) * t - 1) ^ 2 ≤
          (1 + Real.log ((Fintype.card α : ℝ) / τ)) * ((t - 1) ^ 2 + τ) :=
        mul_le_mul hlog_bd (by linarith) (sq_nonneg _) hC_nn
      have hscaled := mul_le_mul_of_nonneg_left (hsc.trans (add_le_add hmul_bd le_rfl)) hp_pos.le
      rw [← hlhs_eq] at hscaled
      refine hscaled.trans_eq ?_
      have hp_t : p * (t - 1) ^ 2 = (p - q) ^ 2 / p := by
        dsimp [t]; field_simp [hp_pos.ne']; ring
      have hp_Δ : p * Δ = τ / (Fintype.card α : ℝ) := by
        dsimp [Δ]; field_simp [hp_pos.ne', hn_pos.ne']
      calc p * ((1 + Real.log ((Fintype.card α : ℝ) / τ)) * ((t - 1) ^ 2 + τ) + Δ)
          = (1 + Real.log ((Fintype.card α : ℝ) / τ)) * (p * (t - 1) ^ 2 + τ * p) + p * Δ := by
            ring
        _ = (1 + Real.log ((Fintype.card α : ℝ) / τ)) * ((p - q) ^ 2 / p + τ * p) +
              τ / (Fintype.card α : ℝ) := by rw [hp_t, hp_Δ]
  rw [hkl_sum]
  calc ∑ x : α, (μ.real {x} * Real.log (μ.real {x} / ν'.real {x}) + (ν'.real {x} - μ.real {x}))
      ≤ ∑ x : α, ((1 + Real.log ((Fintype.card α : ℝ) / τ)) *
          ((μ.real {x} - ν.real {x}) ^ 2 / μ.real {x} + τ * μ.real {x}) +
          τ / (Fintype.card α : ℝ)) := Finset.sum_le_sum fun x _ ↦ hterm x
    _ = (1 + Real.log ((Fintype.card α : ℝ) / τ)) *
          ((∑ x : α, (μ.real {x} - ν.real {x}) ^ 2 / μ.real {x}) + τ * ∑ x : α, μ.real {x}) +
          (Fintype.card α : ℝ) * (τ / (Fintype.card α : ℝ)) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum,
          Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ = (1 + Real.log ((Fintype.card α : ℝ) / τ)) * ((chiSqDiv ν μ).toReal + τ) + τ := by
        rw [← toReal_chiSqDiv_rev_eq_sum_singleton hνμ, sum_measureReal_singleton, Finset.coe_univ,
          probReal_univ, mul_one, mul_div_cancel₀ _ hn_pos.ne']

/-- **Extended-nonnegative uniform-mixture smoothing KL bound**: holds unconditionally in `ν ≪ μ`
since `chiSqDiv ν μ = ∞` makes the right-hand side `∞`. -/
theorem klDiv_smul_add_smul_uniformOn_le [Fintype α] [MeasurableSingletonClass α]
    (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {τ : ℝ} (hτ : τ ∈ Set.Ioc (0 : ℝ) 1) :
    klDiv μ (ENNReal.ofReal (1 - τ) • ν + ENNReal.ofReal τ • uniformOn (Set.univ : Set α)) ≤
      ENNReal.ofReal (1 + Real.log ((Fintype.card α : ℝ) / τ)) *
        (chiSqDiv ν μ + ENNReal.ofReal τ) + ENNReal.ofReal τ := by
  have hn_ge : (1 : ℝ) ≤ Fintype.card α := by exact_mod_cast Fintype.card_pos
  have hC_pos : 0 < 1 + Real.log ((Fintype.card α : ℝ) / τ) := by
    linarith [Real.log_nonneg ((one_le_div hτ.1).mpr (by linarith [hτ.2]))]
  by_cases hνμ : ν ≪ μ
  swap
  · rw [chiSqDiv_of_not_ac hνμ, top_add, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hC_pos).ne',
      top_add]
    exact le_top
  have hfin := klDiv_smul_add_smul_uniformOn_ne_top μ ν hτ
  have hχ := chiSqDiv_ne_top_of_ac hνμ
  have hr := toReal_klDiv_smul_add_smul_uniformOn_le μ ν hτ hνμ
  rw [← ENNReal.ofReal_toReal hfin, ← ENNReal.ofReal_toReal hχ,
    ← ENNReal.ofReal_add ENNReal.toReal_nonneg hτ.1.le, ← ENNReal.ofReal_mul hC_pos.le,
    ← ENNReal.ofReal_add (mul_nonneg hC_pos.le (add_nonneg ENNReal.toReal_nonneg hτ.1.le))
      hτ.1.le]
  exact ENNReal.ofReal_le_ofReal hr

end UniformSmoothing

/-! ### Layercake sub-exponential MGF and Donsker–Varadhan mutual-information bounds -/

section LayercakeSubExp

variable {α : Type*} [MeasurableSpace α]

private lemma lintegral_exp_mul_le_of_tail_le {μ : Measure α} [IsProbabilityMeasure μ]
    {f : α → ℝ} (hf : AEMeasurable f μ) {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1)
    (htail : ∀ t : ℝ, 0 ≤ t → μ.real {x | t ≤ f x} ≤ Real.exp (-t)) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (c * f x)) ∂μ ≤ ENNReal.ofReal ((1 - c)⁻¹) := by
  have hexp_nn : 0 ≤ᵐ[μ] fun x ↦ Real.exp (c * f x) := ae_of_all _ fun _ ↦ (Real.exp_pos _).le
  have hexp_m : AEMeasurable (fun x ↦ Real.exp (c * f x)) μ :=
    Real.continuous_exp.measurable.comp_aemeasurable (hf.const_mul c)
  rw [lintegral_eq_lintegral_meas_le μ hexp_nn hexp_m]
  have hsplit : Set.Ioi (0 : ℝ) = Set.Ioc (0 : ℝ) 1 ∪ Set.Ioi (1 : ℝ) := by
    ext u
    simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
    exact ⟨fun hu ↦ (le_or_gt u 1).imp (fun hu1 ↦ ⟨hu, hu1⟩) id,
      Or.rec And.left (lt_trans zero_lt_one)⟩
  have hdisj : Disjoint (Set.Ioc (0 : ℝ) 1) (Set.Ioi (1 : ℝ)) :=
    Set.disjoint_left.mpr fun _ hx1 hx2 ↦ not_lt.mpr hx1.2 hx2
  rw [hsplit, lintegral_union measurableSet_Ioi hdisj]
  have hpart1 : ∫⁻ u in Set.Ioc (0 : ℝ) 1, μ {a | u ≤ Real.exp (c * f a)} ≤ 1 := by
    calc ∫⁻ u in Set.Ioc (0 : ℝ) 1, μ {a | u ≤ Real.exp (c * f a)}
        ≤ ∫⁻ _ in Set.Ioc (0 : ℝ) 1, (1 : ℝ≥0∞) :=
          setLIntegral_mono' measurableSet_Ioc fun _ _ ↦ prob_le_one
      _ = volume (Set.Ioc (0 : ℝ) 1) := by simp
      _ = 1 := by rw [Real.volume_Ioc, sub_zero, ENNReal.ofReal_one]
  have hpart2 : ∫⁻ u in Set.Ioi (1 : ℝ), μ {a | u ≤ Real.exp (c * f a)} ≤
      ENNReal.ofReal (c / (1 - c)) := by
    have hpt : ∀ u ∈ Set.Ioi (1 : ℝ),
        μ {a | u ≤ Real.exp (c * f a)} ≤ ENNReal.ofReal (u ^ (-(1 / c) : ℝ)) := by
      intro u hu
      have hu_pos : 0 < u := lt_trans zero_lt_one hu
      have hset : {a | u ≤ Real.exp (c * f a)} = {a | Real.log u / c ≤ f a} := by
        ext a
        simp only [Set.mem_ofPred_eq]
        rw [div_le_iff₀' hc0, Real.log_le_iff_le_exp hu_pos]
      rw [hset, ← ENNReal.ofReal_toReal (measure_ne_top μ _)]
      refine ENNReal.ofReal_le_ofReal
        ((htail _ (div_nonneg (Real.log_nonneg hu.le) hc0.le)).trans_eq ?_)
      rw [Real.rpow_def_of_pos hu_pos]
      congr 1
      field_simp [hc0.ne']
    have ha_lt : -(1 / c) < -1 := by rw [neg_lt_neg_iff, one_lt_div hc0]; exact hc1
    have hint_rpow : IntegrableOn (fun u : ℝ ↦ u ^ (-(1 / c) : ℝ)) (Set.Ioi 1) volume :=
      integrableOn_Ioi_rpow_of_lt ha_lt zero_lt_one
    have hrpow_nn : ∀ᵐ u ∂(volume : Measure ℝ).restrict (Set.Ioi (1 : ℝ)),
        0 ≤ u ^ (-(1 / c) : ℝ) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      exact Real.rpow_nonneg (lt_trans (zero_lt_one' ℝ) (Set.mem_Ioi.mp hu)).le _
    have h_eq : ∫⁻ u in Set.Ioi (1 : ℝ), ENNReal.ofReal (u ^ (-(1 / c) : ℝ)) =
        ENNReal.ofReal (c / (1 - c)) := by
      rw [← ofReal_integral_eq_lintegral_ofReal hint_rpow hrpow_nn,
        integral_Ioi_rpow_of_lt ha_lt zero_lt_one, Real.one_rpow]
      congr 1
      have hne : 1 - c ≠ 0 := sub_ne_zero.mpr hc1.ne'
      rw [show -(1 / c) + 1 = -(1 - c) / c by field_simp [hc0.ne']; ring]
      field_simp [hc0.ne', hne]
    calc ∫⁻ u in Set.Ioi (1 : ℝ), μ {a | u ≤ Real.exp (c * f a)}
        ≤ ∫⁻ u in Set.Ioi (1 : ℝ), ENNReal.ofReal (u ^ (-(1 / c) : ℝ)) :=
          setLIntegral_mono_ae' measurableSet_Ioi (ae_of_all _ hpt)
      _ = ENNReal.ofReal (c / (1 - c)) := h_eq
  calc (∫⁻ u in Set.Ioc (0 : ℝ) 1, μ {a | u ≤ Real.exp (c * f a)}) +
        (∫⁻ u in Set.Ioi (1 : ℝ), μ {a | u ≤ Real.exp (c * f a)})
      ≤ 1 + ENNReal.ofReal (c / (1 - c)) := add_le_add hpart1 hpart2
    _ = ENNReal.ofReal ((1 - c)⁻¹) := by
        rw [← ENNReal.ofReal_one,
          ← ENNReal.ofReal_add zero_le_one (div_nonneg hc0.le (sub_pos.mpr hc1).le)]
        congr 1
        have hne : 1 - c ≠ 0 := sub_ne_zero.mpr hc1.ne'
        field_simp [hne]
        ring

/-- **Layercake sub-exponential MGF integrability**: if a probability measure `μ` and an
`AEMeasurable` function `f : α → ℝ` satisfy `μ.real {x | t ≤ f x} ≤ Real.exp (-t)` for all
`t ≥ 0`, then `x ↦ Real.exp (c * f x)` is `μ`-integrable for every `0 < c < 1`. -/
theorem integrable_exp_mul_of_tail_le {μ : Measure α} [IsProbabilityMeasure μ]
    {f : α → ℝ} (hf : AEMeasurable f μ) {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1)
    (htail : ∀ t : ℝ, 0 ≤ t → μ.real {x | t ≤ f x} ≤ Real.exp (-t)) :
    Integrable (fun x ↦ Real.exp (c * f x)) μ := by
  refine (lintegral_ofReal_ne_top_iff_integrable
    (Real.continuous_exp.measurable.comp_aemeasurable (hf.const_mul c)).aestronglyMeasurable
    (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)).mp ?_
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (lintegral_exp_mul_le_of_tail_le hf hc0 hc1 htail)

/-- **Layercake sub-exponential MGF bound**: under `μ.real {x | t ≤ f x} ≤ Real.exp (-t)` for all
`t ≥ 0` and `0 < c < 1`, `∫ x, Real.exp (c * f x) ∂μ ≤ (1 - c)⁻¹`. -/
theorem integral_exp_mul_le_of_tail_le {μ : Measure α} [IsProbabilityMeasure μ]
    {f : α → ℝ} (hf : AEMeasurable f μ) {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1)
    (htail : ∀ t : ℝ, 0 ≤ t → μ.real {x | t ≤ f x} ≤ Real.exp (-t)) :
    ∫ x, Real.exp (c * f x) ∂μ ≤ (1 - c)⁻¹ := by
  have hint := integrable_exp_mul_of_tail_le hf hc0 hc1 htail
  have hle := lintegral_exp_mul_le_of_tail_le hf hc0 hc1 htail
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)] at hle
  exact (ENNReal.ofReal_le_ofReal_iff (inv_nonneg.mpr (sub_pos.mpr hc1).le)).mp hle

/-- Specialization of `integrable_exp_mul_of_tail_le` at `c = 2⁻¹`. -/
theorem integrable_exp_half_mul_of_tail_le {μ : Measure α} [IsProbabilityMeasure μ]
    {f : α → ℝ} (hf : AEMeasurable f μ)
    (htail : ∀ t : ℝ, 0 ≤ t → μ.real {x | t ≤ f x} ≤ Real.exp (-t)) :
    Integrable (fun x ↦ Real.exp (2⁻¹ * f x)) μ :=
  integrable_exp_mul_of_tail_le hf (by norm_num) (by norm_num) htail

/-- Specialization of `integral_exp_mul_le_of_tail_le` at `c = 2⁻¹`:
`∫ x, Real.exp (2⁻¹ * f x) ∂μ ≤ 2`. -/
theorem integral_exp_half_mul_le_two_of_tail_le {μ : Measure α} [IsProbabilityMeasure μ]
    {f : α → ℝ} (hf : AEMeasurable f μ)
    (htail : ∀ t : ℝ, 0 ≤ t → μ.real {x | t ≤ f x} ≤ Real.exp (-t)) :
    ∫ x, Real.exp (2⁻¹ * f x) ∂μ ≤ 2 := by
  simpa [show (1 - (2⁻¹ : ℝ))⁻¹ = 2 by norm_num] using
    integral_exp_mul_le_of_tail_le hf (c := (2⁻¹ : ℝ)) (by norm_num) (by norm_num) htail

end LayercakeSubExp

section MutualInfoDV

variable {Ω α β γ : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β]

/-- **Measure-level Donsker–Varadhan mutual information bound**: for any probability measure `Q` on
`α × β`, `lam : ℝ`, and `g : α × β → ℝ` integrable under `Q` with `exp (lam * g)` integrable under
`Q.fst.prod Q.snd`,
`ENNReal.ofReal (lam * ∫ p, g p ∂Q - log ∫ p, exp (lam * g p) ∂(Q.fst.prod Q.snd)) ≤ mutualInfo Q`.
-/
theorem ofReal_mul_integral_sub_log_integral_exp_le_mutualInfo (Q : Measure (α × β))
    [IsProbabilityMeasure Q] {g : α × β → ℝ} {lam : ℝ} (hg : Integrable g Q)
    (heg : Integrable (fun p ↦ Real.exp (lam * g p)) (Q.fst.prod Q.snd)) :
    ENNReal.ofReal (lam * ∫ p, g p ∂Q -
        Real.log (∫ p, Real.exp (lam * g p) ∂(Q.fst.prod Q.snd))) ≤
      mutualInfo Q := by
  rw [mutualInfo_def, ← integral_const_mul]
  exact TauCeti.ofReal_integral_sub_log_integral_exp_le_klDiv (hg.const_mul lam) heg

private lemma measurable_uncurry_of_countable [Countable β] [MeasurableSingletonClass β]
    {ψ : β → α → ℝ} (hψ : ∀ y, Measurable (ψ y)) :
    Measurable (Function.uncurry ψ) := by
  intro s hs
  have heq : Function.uncurry ψ ⁻¹' s = ⋃ y : β, ({y} : Set β) ×ˢ (ψ y ⁻¹' s) := by
    ext ⟨y, x⟩
    simp
  rw [heq]
  exact MeasurableSet.iUnion fun y ↦ (measurableSet_singleton y).prod (hψ y hs)

private lemma integrable_exp_prod_of_le_exp {μ₁ : Measure α} {μ₂ : Measure β}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    {ψ : β → α → ℝ} (hψ : Measurable (Function.uncurry ψ)) {lam B : ℝ}
    (he : ∀ y : β, Integrable (fun x ↦ Real.exp (lam * ψ y x)) μ₁)
    (hB : ∀ y : β, Real.log (∫ x, Real.exp (lam * ψ y x) ∂μ₁) ≤ B) :
    Integrable (fun p : α × β ↦ Real.exp (lam * ψ p.2 p.1)) (μ₁.prod μ₂) ∧
      Real.log (∫ p : α × β, Real.exp (lam * ψ p.2 p.1) ∂(μ₁.prod μ₂)) ≤ B := by
  have hF_meas : Measurable (fun p : α × β ↦ Real.exp (lam * ψ p.2 p.1)) :=
    (Real.continuous_exp.measurable.comp (measurable_const.mul hψ)).comp measurable_swap
  have h_le_exp : ∀ y : β, ∫ x, Real.exp (lam * ψ y x) ∂μ₁ ≤ Real.exp B := fun y ↦
    (Real.log_le_iff_le_exp (integral_exp_pos (he y))).mp (hB y)
  have h_norm_meas : StronglyMeasurable
      (fun y : β ↦ ∫ x, ‖Real.exp (lam * ψ y x)‖ ∂μ₁) :=
    hF_meas.norm.stronglyMeasurable.integral_prod_left'
  have h_outer_int : Integrable (fun y : β ↦ ∫ x, ‖Real.exp (lam * ψ y x)‖ ∂μ₁) μ₂ := by
    refine Integrable.of_bound h_norm_meas.aestronglyMeasurable
      (Real.exp B) (ae_of_all _ fun y ↦ ?_)
    have h_eq : ∫ x, ‖Real.exp (lam * ψ y x)‖ ∂μ₁ = ∫ x, Real.exp (lam * ψ y x) ∂μ₁ :=
      integral_congr_ae (ae_of_all _ fun x ↦ Real.norm_of_nonneg (Real.exp_pos _).le)
    rw [h_eq, Real.norm_of_nonneg (integral_nonneg fun _ ↦ (Real.exp_pos _).le)]
    exact h_le_exp y
  have hint_prod : Integrable (fun p : α × β ↦ Real.exp (lam * ψ p.2 p.1)) (μ₁.prod μ₂) :=
    (integrable_prod_iff' hF_meas.aestronglyMeasurable).mpr ⟨ae_of_all _ he, h_outer_int⟩
  refine ⟨hint_prod, ?_⟩
  rw [integral_prod_symm _ hint_prod]
  have hint_inner : Integrable (fun y : β ↦ ∫ x, Real.exp (lam * ψ y x) ∂μ₁) μ₂ :=
    h_outer_int.congr (ae_of_all _ fun y ↦
      integral_congr_ae (ae_of_all _ fun x ↦ Real.norm_of_nonneg (Real.exp_pos _).le))
  have h_int_le : ∫ y, (∫ x, Real.exp (lam * ψ y x) ∂μ₁) ∂μ₂ ≤ Real.exp B :=
    (integral_mono hint_inner (integrable_const _) h_le_exp).trans_eq (by simp [probReal_univ])
  have hint_pos : 0 < ∫ y, (∫ x, Real.exp (lam * ψ y x) ∂μ₁) ∂μ₂ := by
    rw [← integral_prod_symm _ hint_prod]
    exact integral_exp_pos hint_prod
  exact (Real.log_le_log hint_pos h_int_le).trans_eq (Real.log_exp B)

/-- **Extended-nonnegative Donsker–Varadhan mutual-information expectation bound** for jointly
measurable `ψ : β → α → ℝ`. Holds unconditionally in `mutualInfoRV S Y P ≠ ∞`. -/
theorem ofReal_mul_integral_sub_sup_log_mgf_le_mutualInfoRV {P : Measure Ω} [IsProbabilityMeasure P]
    {S : Ω → α} {Y : Ω → β} (hS : AEMeasurable S P) (hY : AEMeasurable Y P)
    {ψ : β → α → ℝ} (hψ : Measurable (Function.uncurry ψ)) {lam : ℝ}
    (hint : Integrable (fun ω ↦ ψ (Y ω) (S ω)) P)
    (he : ∀ y : β, Integrable (fun x ↦ Real.exp (lam * ψ y x)) (P.map S))
    (hbdd : BddAbove (Set.range fun y : β ↦
      Real.log (∫ x, Real.exp (lam * ψ y x) ∂(P.map S)))) :
    ENNReal.ofReal (lam * ∫ ω, ψ (Y ω) (S ω) ∂P -
        sSup (Set.range fun y : β ↦ Real.log (∫ x, Real.exp (lam * ψ y x) ∂(P.map S)))) ≤
      mutualInfoRV S Y P := by
  have hSY : AEMeasurable (fun ω ↦ (S ω, Y ω)) P := hS.prodMk hY
  obtain ⟨heg, hlog_le⟩ := integrable_exp_prod_of_le_exp (μ₁ := P.map S) (μ₂ := P.map Y)
    hψ he (fun y ↦ le_csSup hbdd ⟨y, rfl⟩)
  have hfst : (P.map fun ω ↦ (S ω, Y ω)).fst = P.map S := Measure.fst_map_prodMk₀ hS hY
  have hsnd : (P.map fun ω ↦ (S ω, Y ω)).snd = P.map Y := Measure.snd_map_prodMk₀ hS hY
  have hg_meas : Measurable (fun p : α × β ↦ ψ p.2 p.1) := hψ.comp measurable_swap
  have hg_int : Integrable (fun p : α × β ↦ ψ p.2 p.1) (P.map fun ω ↦ (S ω, Y ω)) :=
    (integrable_map_measure hg_meas.aestronglyMeasurable hSY).mpr hint
  have hdv := ofReal_mul_integral_sub_log_integral_exp_le_mutualInfo
    (P.map fun ω ↦ (S ω, Y ω)) (lam := lam) hg_int (hfst ▸ hsnd ▸ heg)
  rw [hfst, hsnd, integral_map hSY hg_meas.aestronglyMeasurable, ← mutualInfoRV_def] at hdv
  exact (ENNReal.ofReal_le_ofReal (sub_le_sub_left hlog_le _)).trans hdv

/-- **Donsker–Varadhan mutual-information expectation bound** for jointly measurable `ψ : β → α → ℝ`
when `mutualInfoRV S Y P ≠ ∞`. -/
theorem integral_le_inv_mul_mutualInfoRV_add_sup_log_mgf_of_measurable {P : Measure Ω}
    [IsProbabilityMeasure P] {S : Ω → α} {Y : Ω → β} (hS : AEMeasurable S P)
    (hY : AEMeasurable Y P) {ψ : β → α → ℝ} (hψ : Measurable (Function.uncurry ψ))
    {lam : ℝ} (hlam : 0 < lam) (hint : Integrable (fun ω ↦ ψ (Y ω) (S ω)) P)
    (he : ∀ y : β, Integrable (fun x ↦ Real.exp (lam * ψ y x)) (P.map S))
    (hbdd : BddAbove (Set.range fun y : β ↦
      Real.log (∫ x, Real.exp (lam * ψ y x) ∂(P.map S))))
    (hmi : mutualInfoRV S Y P ≠ ∞) :
    ∫ ω, ψ (Y ω) (S ω) ∂P ≤
      (1 / lam) * ((mutualInfoRV S Y P).toReal +
        sSup (Set.range fun y : β ↦ Real.log (∫ x, Real.exp (lam * ψ y x) ∂(P.map S)))) := by
  have hdv := (ENNReal.ofReal_le_iff_le_toReal hmi).mp
    (ofReal_mul_integral_sub_sup_log_mgf_le_mutualInfoRV hS hY hψ hint he hbdd)
  rw [one_div, inv_mul_eq_div, le_div_iff₀' hlam]
  linarith

/-- **Donsker–Varadhan mutual-information expectation bound** for a countable index type `β`. -/
theorem integral_le_inv_mul_mutualInfoRV_add_sup_log_mgf_of_countable [Countable β]
    [MeasurableSingletonClass β] {P : Measure Ω} [IsProbabilityMeasure P]
    {S : Ω → α} {Y : Ω → β} (hS : AEMeasurable S P) (hY : AEMeasurable Y P)
    {ψ : β → α → ℝ} (hψ : ∀ y : β, Measurable (ψ y)) {lam : ℝ} (hlam : 0 < lam)
    (hint : Integrable (fun ω ↦ ψ (Y ω) (S ω)) P)
    (he : ∀ y : β, Integrable (fun x ↦ Real.exp (lam * ψ y x)) (P.map S))
    (hbdd : BddAbove (Set.range fun y : β ↦
      Real.log (∫ x, Real.exp (lam * ψ y x) ∂(P.map S))))
    (hmi : mutualInfoRV S Y P ≠ ∞) :
    ∫ ω, ψ (Y ω) (S ω) ∂P ≤
      (1 / lam) * ((mutualInfoRV S Y P).toReal +
        sSup (Set.range fun y : β ↦ Real.log (∫ x, Real.exp (lam * ψ y x) ∂(P.map S)))) :=
  integral_le_inv_mul_mutualInfoRV_add_sup_log_mgf_of_measurable hS hY
    (measurable_uncurry_of_countable hψ) hlam hint he hbdd hmi

/-- **Donsker–Varadhan mutual-information expectation bound** for a finite index type `β`. -/
theorem integral_le_inv_mul_mutualInfoRV_add_sup_log_mgf [Finite β]
    [MeasurableSingletonClass β] {P : Measure Ω} [IsProbabilityMeasure P]
    {S : Ω → α} {Y : Ω → β} (hS : AEMeasurable S P) (hY : AEMeasurable Y P)
    {ψ : β → α → ℝ} (hψ : ∀ y : β, Measurable (ψ y)) {lam : ℝ} (hlam : 0 < lam)
    (hint : Integrable (fun ω ↦ ψ (Y ω) (S ω)) P)
    (he : ∀ y : β, Integrable (fun x ↦ Real.exp (lam * ψ y x)) (P.map S))
    (hmi : mutualInfoRV S Y P ≠ ∞) :
    ∫ ω, ψ (Y ω) (S ω) ∂P ≤
      (1 / lam) * ((mutualInfoRV S Y P).toReal +
        sSup (Set.range fun y : β ↦ Real.log (∫ x, Real.exp (lam * ψ y x) ∂(P.map S)))) :=
  integral_le_inv_mul_mutualInfoRV_add_sup_log_mgf_of_countable hS hY hψ hlam hint he
    (Set.finite_range _).bddAbove hmi

/-- **Finite-range selector Donsker–Varadhan mutual-information expectation bound**: if
`sel : γ → α → ℝ` has range contained in `Ψ : Finset (α → ℝ)` with measurable fibers
`sel ⁻¹' {f}`, then `∫ ω, sel (Y ω) (S ω) ∂P` is bounded by `(1 / lam)` times the sum of
`(mutualInfoRV S Y P).toReal` and the supremum log-MGF over `f ∈ Ψ`. -/
theorem integral_sel_le_inv_mul_mutualInfoRV_add_sup_log_mgf [MeasurableSpace γ]
    {P : Measure Ω} [IsProbabilityMeasure P] {S : Ω → α} {Y : Ω → γ}
    (hS : AEMeasurable S P) (hY : AEMeasurable Y P)
    (Ψ : Finset (α → ℝ)) {sel : γ → α → ℝ} (hsel_mem : ∀ y : γ, sel y ∈ Ψ)
    (hsel_meas : ∀ f ∈ Ψ, MeasurableSet (sel ⁻¹' {f})) (hf_meas : ∀ f ∈ Ψ, Measurable f)
    {lam : ℝ} (hlam : 0 < lam) (hint : Integrable (fun ω ↦ sel (Y ω) (S ω)) P)
    (he : ∀ f ∈ Ψ, Integrable (fun x ↦ Real.exp (lam * f x)) (P.map S))
    (hmi : mutualInfoRV S Y P ≠ ∞) :
    ∫ ω, sel (Y ω) (S ω) ∂P ≤
      (1 / lam) * ((mutualInfoRV S Y P).toReal +
        sSup ((fun f : α → ℝ ↦ Real.log (∫ x, Real.exp (lam * f x) ∂(P.map S))) ''
          (Ψ : Set (α → ℝ)))) := by
  classical
  let e := Fintype.equivFin ↥Ψ
  let idx : γ → Fin (Fintype.card ↥Ψ) := fun y ↦ e ⟨sel y, hsel_mem y⟩
  have hidx_meas : Measurable idx := by
    intro s _
    have hs_eq : idx ⁻¹' s = ⋃ i ∈ s, sel ⁻¹' {(e.symm i).1} := by
      ext y
      simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_singleton_iff, exists_prop]
      refine ⟨fun hy ↦ ⟨idx y, hy, by simp [idx]⟩, fun ⟨i, hi, hfeq⟩ ↦ ?_⟩
      have hsub : e.symm (idx y) = e.symm i := Subtype.ext (by simpa [idx] using hfeq)
      exact (e.symm.injective hsub).symm ▸ hi
    rw [hs_eq]
    exact MeasurableSet.biUnion (Set.toFinite s).countable fun i _ ↦
      hsel_meas (e.symm i).1 (e.symm i).2
  have hmi_idx : mutualInfoRV S (idx ∘ Y) P ≤ mutualInfoRV S Y P :=
    mutualInfoRV_comp_le hS hY measurable_id hidx_meas
  have hmi_idx_ne : mutualInfoRV S (idx ∘ Y) P ≠ ∞ := ne_top_of_le_ne_top hmi hmi_idx
  have hbound := integral_le_inv_mul_mutualInfoRV_add_sup_log_mgf
    (β := Fin (Fintype.card ↥Ψ)) hS (hidx_meas.comp_aemeasurable hY)
    (ψ := fun i x ↦ (e.symm i).1 x) (fun i ↦ hf_meas (e.symm i).1 (e.symm i).2)
    hlam (by simpa [idx] using hint) (fun i ↦ he (e.symm i).1 (e.symm i).2) hmi_idx_ne
  have hbound' : ∫ ω, sel (Y ω) (S ω) ∂P ≤
      (1 / lam) * ((mutualInfoRV S (idx ∘ Y) P).toReal +
        sSup (Set.range fun i : Fin (Fintype.card ↥Ψ) ↦
          Real.log (∫ x, Real.exp (lam * (e.symm i).1 x) ∂(P.map S)))) := by
    simpa [idx] using hbound
  have hset_eq : (Set.range fun i : Fin (Fintype.card ↥Ψ) ↦
        Real.log (∫ x, Real.exp (lam * (e.symm i).1 x) ∂(P.map S))) =
      ((fun f : α → ℝ ↦ Real.log (∫ x, Real.exp (lam * f x) ∂(P.map S))) ''
        (Ψ : Set (α → ℝ))) := by
    ext r
    simp only [Set.mem_range, Set.mem_image, Finset.mem_coe]
    refine ⟨fun ⟨i, hi⟩ ↦ ⟨(e.symm i).1, (e.symm i).2, hi⟩,
      fun ⟨f, hf, h⟩ ↦ ⟨e ⟨f, hf⟩, by simpa using h⟩⟩
  rw [hset_eq] at hbound'
  have hmi_toReal : (mutualInfoRV S (idx ∘ Y) P).toReal ≤ (mutualInfoRV S Y P).toReal :=
    ENNReal.toReal_mono hmi hmi_idx
  refine hbound'.trans ?_
  gcongr

/-- **Sub-exponential finite-range selector mutual-information expectation bound**: if every
`f ∈ Ψ` satisfies the one-sided exponential tail `(P.map S).real {x | t ≤ f x} ≤ Real.exp (-t)`
for all `t ≥ 0`, then `∫ ω, sel (Y ω) (S ω) ∂P ≤ 2 * ((mutualInfoRV S Y P).toReal + Real.log 2)`.
-/
theorem integral_sel_le_two_mul_mutualInfoRV_add_log_two [MeasurableSpace γ]
    {P : Measure Ω} [IsProbabilityMeasure P] {S : Ω → α} {Y : Ω → γ}
    (hS : AEMeasurable S P) (hY : AEMeasurable Y P)
    (Ψ : Finset (α → ℝ)) {sel : γ → α → ℝ} (hsel_mem : ∀ y : γ, sel y ∈ Ψ)
    (hsel_meas : ∀ f ∈ Ψ, MeasurableSet (sel ⁻¹' {f})) (hf_meas : ∀ f ∈ Ψ, Measurable f)
    (hint : Integrable (fun ω ↦ sel (Y ω) (S ω)) P)
    (htail : ∀ f ∈ Ψ, ∀ t : ℝ, 0 ≤ t → (P.map S).real {x | t ≤ f x} ≤ Real.exp (-t))
    (hmi : mutualInfoRV S Y P ≠ ∞) :
    ∫ ω, sel (Y ω) (S ω) ∂P ≤ 2 * ((mutualInfoRV S Y P).toReal + Real.log 2) := by
  have he : ∀ f ∈ Ψ, Integrable (fun x ↦ Real.exp ((2⁻¹ : ℝ) * f x)) (P.map S) :=
    fun f hf ↦ integrable_exp_half_mul_of_tail_le (hf_meas f hf).aemeasurable (htail f hf)
  have hmain := integral_sel_le_inv_mul_mutualInfoRV_add_sup_log_mgf
    hS hY Ψ hsel_mem hsel_meas hf_meas (lam := 2⁻¹) (by norm_num) hint he hmi
  have hsup : sSup ((fun f : α → ℝ ↦
      Real.log (∫ x, Real.exp ((2⁻¹ : ℝ) * f x) ∂(P.map S))) '' (Ψ : Set (α → ℝ))) ≤
      Real.log 2 := by
    have hne_Ω : Nonempty Ω := nonempty_of_isProbabilityMeasure P
    have hΨ_ne : (Ψ : Set (α → ℝ)).Nonempty := ⟨sel (Y (Classical.arbitrary Ω)), hsel_mem _⟩
    refine csSup_le (hΨ_ne.image _) ?_
    rintro _ ⟨f, hf, rfl⟩
    exact Real.log_le_log (integral_exp_pos (he f hf))
      (integral_exp_half_mul_le_two_of_tail_le (hf_meas f hf).aemeasurable (htail f hf))
  rw [one_div, inv_inv] at hmain
  refine hmain.trans ?_; gcongr

/-- **Sub-exponential mutual-information expectation bound** for jointly measurable `ψ : β → α → ℝ`:
if `∀ y, ∀ t ≥ 0, (P.map S).real {x | t ≤ ψ y x} ≤ Real.exp (-t)`, then
`∫ ω, ψ (Y ω) (S ω) ∂P ≤ 2 * ((mutualInfoRV S Y P).toReal + Real.log 2)`. -/
theorem integral_le_two_mul_mutualInfoRV_add_log_two {P : Measure Ω} [IsProbabilityMeasure P]
    {S : Ω → α} {Y : Ω → β} (hS : AEMeasurable S P) (hY : AEMeasurable Y P)
    {ψ : β → α → ℝ} (hψ : Measurable (Function.uncurry ψ))
    (hint : Integrable (fun ω ↦ ψ (Y ω) (S ω)) P)
    (htail : ∀ y : β, ∀ t : ℝ, 0 ≤ t → (P.map S).real {x | t ≤ ψ y x} ≤ Real.exp (-t))
    (hmi : mutualInfoRV S Y P ≠ ∞) :
    ∫ ω, ψ (Y ω) (S ω) ∂P ≤ 2 * ((mutualInfoRV S Y P).toReal + Real.log 2) := by
  have he : ∀ y : β, Integrable (fun x ↦ Real.exp ((2⁻¹ : ℝ) * ψ y x)) (P.map S) := fun y ↦
    integrable_exp_half_mul_of_tail_le (hψ.comp measurable_prodMk_left).aemeasurable (htail y)
  have hle : ∀ y : β, Real.log (∫ x, Real.exp ((2⁻¹ : ℝ) * ψ y x) ∂(P.map S)) ≤ Real.log 2 :=
    fun y ↦ Real.log_le_log (integral_exp_pos (he y))
      (integral_exp_half_mul_le_two_of_tail_le
        (hψ.comp measurable_prodMk_left).aemeasurable (htail y))
  have hne_Ω : Nonempty Ω := nonempty_of_isProbabilityMeasure P
  have hbdd : BddAbove (Set.range fun y : β ↦
      Real.log (∫ x, Real.exp ((2⁻¹ : ℝ) * ψ y x) ∂(P.map S))) :=
    ⟨Real.log 2, by rintro _ ⟨y, rfl⟩; exact hle y⟩
  have hmain := integral_le_inv_mul_mutualInfoRV_add_sup_log_mgf_of_measurable
    hS hY hψ (lam := 2⁻¹) (by norm_num) hint he hbdd hmi
  have hsup : sSup (Set.range fun y : β ↦
      Real.log (∫ x, Real.exp ((2⁻¹ : ℝ) * ψ y x) ∂(P.map S))) ≤ Real.log 2 :=
    csSup_le ⟨_, ⟨Y (Classical.arbitrary Ω), rfl⟩⟩ (by rintro _ ⟨y, rfl⟩; exact hle y)
  rw [one_div, inv_inv] at hmain
  refine hmain.trans ?_; gcongr

end MutualInfoDV

/-! ### Conditional disintegration and conditional mutual information bounds -/

section DisintegrationDV

variable {Ω α β γ : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β]
  [MeasurableSpace γ]

/-- **Disintegration representation of mutual information** on standard Borel spaces:
`mutualInfoRV S Y P = ∫⁻ y, klDiv ((P.map fun ω ↦ (Y ω, S ω)).condKernel y) (P.map S) ∂(P.map Y)`.
-/
theorem mutualInfoRV_eq_lintegral_klDiv_condKernel [StandardBorelSpace α] [Nonempty α]
    {P : Measure Ω} [IsProbabilityMeasure P] {S : Ω → α} {Y : Ω → β}
    (hS : AEMeasurable S P) (hY : AEMeasurable Y P) :
    mutualInfoRV S Y P =
      ∫⁻ y, klDiv ((P.map fun ω ↦ (Y ω, S ω)).condKernel y) (P.map S) ∂(P.map Y) := by
  let ρ := P.map fun ω ↦ (Y ω, S ω)
  have hm_ρ : AEMeasurable (fun ω ↦ (Y ω, S ω)) P := hY.prodMk hS
  have hswap : (P.map fun ω ↦ (S ω, Y ω)) = ρ.map Prod.swap := by
    rw [AEMeasurable.map_map_of_aemeasurable measurable_swap.aemeasurable hm_ρ]; rfl
  have hfst : ρ.fst = P.map Y := Measure.fst_map_prodMk₀ hY hS
  have hsnd : ρ.snd = P.map S := Measure.snd_map_prodMk₀ hY hS
  have hprod : ρ.fst.prod ρ.snd = ρ.fst ⊗ₘ Kernel.const β ρ.snd := Measure.compProd_const.symm
  rw [mutualInfoRV_def, hswap, mutualInfo_swap, mutualInfo_def, hprod]
  conv_lhs => arg 1; rw [← ρ.disintegrate ρ.condKernel]
  rw [TauCeti.klDiv_compProd_right, hfst, hsnd]; rfl

private lemma integral_le_toReal_lintegral_ofReal {μ : Measure β} {a : β → ℝ}
    (ha : Integrable a μ) (hfin : ∫⁻ y, ENNReal.ofReal (a y) ∂μ ≠ ∞) :
    ∫ y, a y ∂μ ≤ (∫⁻ y, ENNReal.ofReal (a y) ∂μ).toReal := by
  have h_eq : ∫⁻ y, ENNReal.ofReal (a y) ∂μ = ∫⁻ y, ENNReal.ofReal (max (a y) 0) ∂μ := by
    congr 1; ext y; by_cases hy : 0 ≤ a y <;> simp [hy, ENNReal.ofReal_eq_zero.mpr]
  have hmax_m : AEStronglyMeasurable (fun y ↦ max (a y) 0) μ :=
    ha.aestronglyMeasurable.sup aestronglyMeasurable_const
  have hpos_int : Integrable (fun y ↦ max (a y) 0) μ :=
    (lintegral_ofReal_ne_top_iff_integrable hmax_m (ae_of_all _ fun _ ↦ le_max_right _ _)).mp
      (h_eq ▸ hfin)
  rw [h_eq, ← ofReal_integral_eq_lintegral_ofReal hpos_int (ae_of_all _ fun _ ↦ le_max_right _ _),
    ENNReal.toReal_ofReal (integral_nonneg fun y ↦ le_max_right (a y) 0)]
  exact integral_mono ha hpos_int fun y ↦ le_max_left _ _

/-- **Conditional-disintegration Donsker–Varadhan mutual-information expectation bound** with
averaged log-MGF: on a standard Borel space `α`, when
`y ↦ Real.log (∫ x, Real.exp (lam * ψ y x) ∂(P.map S))` is `P.map Y`-integrable,
`∫ ω, ψ (Y ω) (S ω) ∂P` is at most `(1 / lam)` times `(mutualInfoRV S Y P).toReal` plus the
`P.map Y`-integral of `Real.log (∫ x, Real.exp (lam * ψ y x) ∂(P.map S))`. -/
theorem integral_le_inv_mul_mutualInfoRV_add_integral_log_mgf [StandardBorelSpace α] [Nonempty α]
    {P : Measure Ω} [IsProbabilityMeasure P] {S : Ω → α} {Y : Ω → β}
    (hS : AEMeasurable S P) (hY : AEMeasurable Y P)
    {ψ : β → α → ℝ} (hψ : Measurable (Function.uncurry ψ)) {lam : ℝ} (hlam : 0 < lam)
    (hint : Integrable (fun ω ↦ ψ (Y ω) (S ω)) P)
    (he : ∀ y : β, Integrable (fun x ↦ Real.exp (lam * ψ y x)) (P.map S))
    (hlog_int : Integrable
      (fun y : β ↦ Real.log (∫ x, Real.exp (lam * ψ y x) ∂(P.map S))) (P.map Y))
    (hmi : mutualInfoRV S Y P ≠ ∞) :
    ∫ ω, ψ (Y ω) (S ω) ∂P ≤
      (1 / lam) * ((mutualInfoRV S Y P).toReal +
        ∫ y, Real.log (∫ x, Real.exp (lam * ψ y x) ∂(P.map S)) ∂(P.map Y)) := by
  let ρ := P.map fun ω ↦ (Y ω, S ω)
  have hm_ρ : AEMeasurable (fun ω ↦ (Y ω, S ω)) P := hY.prodMk hS
  have hfst : ρ.fst = P.map Y := Measure.fst_map_prodMk₀ hY hS
  have hψ_int_ρ : Integrable (Function.uncurry ψ) ρ :=
    (integrable_map_measure hψ.aestronglyMeasurable hm_ρ).mpr hint
  have h_integral_eq : ∫ ω, ψ (Y ω) (S ω) ∂P =
      ∫ y, (∫ x, ψ y x ∂(ρ.condKernel y)) ∂(P.map Y) := by
    rw [← hfst]
    exact ((integral_map hm_ρ hψ.aestronglyMeasurable).symm).trans
      (Measure.integral_condKernel hψ_int_ρ).symm
  let a : β → ℝ := fun y ↦
    lam * (∫ x, ψ y x ∂(ρ.condKernel y)) - Real.log (∫ x, Real.exp (lam * ψ y x) ∂(P.map S))
  have ha_int : Integrable a (P.map Y) :=
    ((hfst ▸ hψ_int_ρ.integral_condKernel).const_mul lam).sub hlog_int
  have h_ae_le : ∀ᵐ y ∂(P.map Y), ENNReal.ofReal (a y) ≤ klDiv (ρ.condKernel y) (P.map S) := by
    filter_upwards [hfst ▸ hψ_int_ρ.condKernel_ae] with y hy
    dsimp [a]; rw [← integral_const_mul]
    exact TauCeti.ofReal_integral_sub_log_integral_exp_le_klDiv (hy.const_mul lam) (he y)
  have h_lint_le : ∫⁻ y, ENNReal.ofReal (a y) ∂(P.map Y) ≤ mutualInfoRV S Y P := by
    rw [mutualInfoRV_eq_lintegral_klDiv_condKernel hS hY]
    exact lintegral_mono_ae h_ae_le
  have ha_le : ∫ y, a y ∂(P.map Y) ≤ (mutualInfoRV S Y P).toReal :=
    (integral_le_toReal_lintegral_ofReal ha_int (ne_top_of_le_ne_top hmi h_lint_le)).trans
      (ENNReal.toReal_mono hmi h_lint_le)
  have ha_eval : ∫ y, a y ∂(P.map Y) =
      lam * ∫ ω, ψ (Y ω) (S ω) ∂P -
        ∫ y, Real.log (∫ x, Real.exp (lam * ψ y x) ∂(P.map S)) ∂(P.map Y) := by
    dsimp [a]
    rw [integral_sub ((hfst ▸ hψ_int_ρ.integral_condKernel).const_mul lam) hlog_int,
      integral_const_mul, h_integral_eq]
  rw [ha_eval] at ha_le
  rw [one_div, inv_mul_eq_div, le_div_iff₀' hlam]; linarith

private lemma condKernel_ZSY_fst_ae_eq [StandardBorelSpace α] [Nonempty α]
    [StandardBorelSpace β] [Nonempty β] {P : Measure Ω} [IsProbabilityMeasure P]
    {S : Ω → α} {Y : Ω → β} {Z : Ω → γ}
    (hS : AEMeasurable S P) (hY : AEMeasurable Y P) (hZ : AEMeasurable Z P) :
    ∀ᵐ z ∂(P.map Z),
      ((P.map fun ω ↦ (Z ω, (S ω, Y ω))).condKernel z).fst =
        (P.map fun ω ↦ (Z ω, S ω)).condKernel z := by
  let ρ := P.map fun ω ↦ (Z ω, (S ω, Y ω))
  have hm_ρ : AEMeasurable (fun ω ↦ (Z ω, (S ω, Y ω))) P := hZ.prodMk (hS.prodMk hY)
  have hZS : P.map (fun ω ↦ (Z ω, S ω)) = ρ.fst ⊗ₘ Kernel.fst ρ.condKernel := by
    have hproj : P.map (fun ω ↦ (Z ω, S ω)) = ρ.map (Prod.map id Prod.fst) := by
      rw [AEMeasurable.map_map_of_aemeasurable
        (measurable_id.prodMap measurable_fst).aemeasurable hm_ρ]; rfl
    rw [hproj]
    conv_lhs => rw [← ρ.disintegrate ρ.condKernel]
    ext s hs
    rw [Measure.map_apply (measurable_id.prodMap measurable_fst) hs, Measure.compProd_apply hs,
      Measure.compProd_apply ((measurable_id.prodMap measurable_fst) hs)]
    refine lintegral_congr fun z ↦ ?_
    rw [Kernel.fst_apply, Measure.map_apply measurable_fst (measurable_prodMk_left hs)]; rfl
  have hfst : (P.map fun ω ↦ (Z ω, S ω)).fst = P.map Z := Measure.fst_map_prodMk₀ hZ hS
  have hfst_ρ : ρ.fst = P.map Z := Measure.fst_map_prodMk₀ hZ (hS.prodMk hY)
  have hcomp : P.map (fun ω ↦ (Z ω, S ω)) =
      (P.map fun ω ↦ (Z ω, S ω)).fst ⊗ₘ Kernel.fst ρ.condKernel := by rwa [hfst, ← hfst_ρ]
  have hae := eq_condKernel_of_measure_eq_compProd (Kernel.fst ρ.condKernel) hcomp
  rw [hfst] at hae
  filter_upwards [hae] with z hz
  exact (hz.symm.trans (Kernel.fst_apply _ z)).symm

/-- **Conditional-mutual-information Donsker–Varadhan expectation bound**: for `S, Y, Z` on
standard Borel `α, β` and jointly measurable `ψ : β × γ → α → ℝ`, if for `(P.map Z)`-almost every
`z` and every `y : β`,
`Real.log (∫ x, Real.exp (lam * ψ (y, z) x) ∂((P.map (Z, S)).condKernel z)) ≤ B`,
then `∫ ω, ψ (Y ω, Z ω) (S ω) ∂P ≤ (1 / lam) * ((condMutualInfoRV S Y Z P).toReal + B)`. -/
theorem integral_le_inv_mul_condMutualInfoRV_add_sup_log_mgf
    [StandardBorelSpace α] [Nonempty α] [StandardBorelSpace β] [Nonempty β]
    {P : Measure Ω} [IsProbabilityMeasure P] {S : Ω → α} {Y : Ω → β} {Z : Ω → γ}
    (hS : AEMeasurable S P) (hY : AEMeasurable Y P) (hZ : AEMeasurable Z P)
    {ψ : β × γ → α → ℝ} (hψ : Measurable (Function.uncurry ψ)) {lam B : ℝ} (hlam : 0 < lam)
    (hint : Integrable (fun ω ↦ ψ (Y ω, Z ω) (S ω)) P)
    (he : ∀ᵐ z ∂(P.map Z), ∀ y : β, Integrable
      (fun x ↦ Real.exp (lam * ψ (y, z) x)) ((P.map fun ω ↦ (Z ω, S ω)).condKernel z))
    (hB : ∀ᵐ z ∂(P.map Z), ∀ y : β, Real.log
      (∫ x, Real.exp (lam * ψ (y, z) x) ∂((P.map fun ω ↦ (Z ω, S ω)).condKernel z)) ≤ B)
    (hcmi : condMutualInfoRV S Y Z P ≠ ∞) :
    ∫ ω, ψ (Y ω, Z ω) (S ω) ∂P ≤
      (1 / lam) * ((condMutualInfoRV S Y Z P).toReal + B) := by
  let ρ := P.map fun ω ↦ (Z ω, (S ω, Y ω))
  have hm_ρ : AEMeasurable (fun ω ↦ (Z ω, (S ω, Y ω))) P := hZ.prodMk (hS.prodMk hY)
  have hfst : ρ.fst = P.map Z := Measure.fst_map_prodMk₀ hZ (hS.prodMk hY)
  let G : γ × (α × β) → ℝ := fun q ↦ ψ (q.2.2, q.1) q.2.1
  have hG_meas : Measurable G :=
    hψ.comp ((measurable_snd.snd.prodMk measurable_fst).prodMk measurable_snd.fst)
  have hG_int_ρ : Integrable G ρ :=
    (integrable_map_measure hG_meas.aestronglyMeasurable hm_ρ).mpr hint
  have h_integral_eq : ∫ ω, ψ (Y ω, Z ω) (S ω) ∂P =
      ∫ z, (∫ p : α × β, ψ (p.2, z) p.1 ∂(ρ.condKernel z)) ∂(P.map Z) := by
    rw [← hfst]
    exact ((integral_map hm_ρ hG_meas.aestronglyMeasurable).symm).trans
      (Measure.integral_condKernel hG_int_ρ).symm
  let a : γ → ℝ := fun z ↦ lam * (∫ p : α × β, ψ (p.2, z) p.1 ∂(ρ.condKernel z)) - B
  have ha_int : Integrable a (P.map Z) :=
    ((hfst ▸ hG_int_ρ.integral_condKernel).const_mul lam).sub (integrable_const B)
  have h_ae_le : ∀ᵐ z ∂(P.map Z), ENNReal.ofReal (a z) ≤ mutualInfo (ρ.condKernel z) := by
    filter_upwards [hfst ▸ hG_int_ρ.condKernel_ae, he, hB, condKernel_ZSY_fst_ae_eq hS hY hZ]
      with z hz_int hze hzB hz_fst
    have hψz : Measurable (Function.uncurry fun y : β ↦ fun x : α ↦ ψ (y, z) x) :=
      hψ.comp ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)
    have hze' : ∀ y : β, Integrable (fun x ↦ Real.exp (lam * ψ (y, z) x)) (ρ.condKernel z).fst :=
      fun y ↦ by dsimp [ρ]; rw [hz_fst]; exact hze y
    have hzB' : ∀ y : β,
        Real.log (∫ x, Real.exp (lam * ψ (y, z) x) ∂(ρ.condKernel z).fst) ≤ B :=
      fun y ↦ by dsimp [ρ]; rw [hz_fst]; exact hzB y
    obtain ⟨heg, hlog_le⟩ := integrable_exp_prod_of_le_exp
      (μ₁ := (ρ.condKernel z).fst) (μ₂ := (ρ.condKernel z).snd) hψz hze' hzB'
    exact (ENNReal.ofReal_le_ofReal (sub_le_sub_left hlog_le _)).trans
      (ofReal_mul_integral_sub_log_integral_exp_le_mutualInfo (ρ.condKernel z) hz_int heg)
  have h_lint_le : ∫⁻ z, ENNReal.ofReal (a z) ∂(P.map Z) ≤ condMutualInfoRV S Y Z P := by
    rw [condMutualInfoRV_def]; dsimp only; rw [hfst]; exact lintegral_mono_ae h_ae_le
  have ha_le : ∫ z, a z ∂(P.map Z) ≤ (condMutualInfoRV S Y Z P).toReal :=
    (integral_le_toReal_lintegral_ofReal ha_int (ne_top_of_le_ne_top hcmi h_lint_le)).trans
      (ENNReal.toReal_mono hcmi h_lint_le)
  have ha_eval : ∫ z, a z ∂(P.map Z) = lam * ∫ ω, ψ (Y ω, Z ω) (S ω) ∂P - B := by
    dsimp [a]
    rw [integral_sub ((hfst ▸ hG_int_ρ.integral_condKernel).const_mul lam) (integrable_const B),
      integral_const_mul, integral_const, probReal_univ, smul_eq_mul, one_mul, h_integral_eq]
  rw [ha_eval] at ha_le
  rw [one_div, inv_mul_eq_div, le_div_iff₀' hlam]; linarith

/-- **Sub-exponential conditional-mutual-information expectation bound**: if conditionally on
`Z = z`, each `x ↦ ψ (y, z) x` satisfies
`(P_{S|Z=z}).real {x | t ≤ ψ (y, z) x} ≤ Real.exp (-t)` for all `t ≥ 0`, then
`∫ ω, ψ (Y ω, Z ω) (S ω) ∂P ≤ 2 * ((condMutualInfoRV S Y Z P).toReal + Real.log 2)`. -/
theorem integral_le_two_mul_condMutualInfoRV_add_log_two
    [StandardBorelSpace α] [Nonempty α] [StandardBorelSpace β] [Nonempty β]
    {P : Measure Ω} [IsProbabilityMeasure P] {S : Ω → α} {Y : Ω → β} {Z : Ω → γ}
    (hS : AEMeasurable S P) (hY : AEMeasurable Y P) (hZ : AEMeasurable Z P)
    {ψ : β × γ → α → ℝ} (hψ : Measurable (Function.uncurry ψ))
    (hint : Integrable (fun ω ↦ ψ (Y ω, Z ω) (S ω)) P)
    (htail : ∀ᵐ z ∂(P.map Z), ∀ y : β, ∀ t : ℝ, 0 ≤ t →
      ((P.map fun ω ↦ (Z ω, S ω)).condKernel z).real {x | t ≤ ψ (y, z) x} ≤ Real.exp (-t))
    (hcmi : condMutualInfoRV S Y Z P ≠ ∞) :
    ∫ ω, ψ (Y ω, Z ω) (S ω) ∂P ≤
      2 * ((condMutualInfoRV S Y Z P).toReal + Real.log 2) := by
  have he : ∀ᵐ z ∂(P.map Z), ∀ y : β, Integrable
      (fun x ↦ Real.exp ((2⁻¹ : ℝ) * ψ (y, z) x)) ((P.map fun ω ↦ (Z ω, S ω)).condKernel z) := by
    filter_upwards [htail] with z hz y
    exact integrable_exp_half_mul_of_tail_le (hψ.comp measurable_prodMk_left).aemeasurable (hz y)
  have hB : ∀ᵐ z ∂(P.map Z), ∀ y : β, Real.log
      (∫ x, Real.exp ((2⁻¹ : ℝ) * ψ (y, z) x) ∂((P.map fun ω ↦ (Z ω, S ω)).condKernel z)) ≤
      Real.log 2 := by
    filter_upwards [htail, he] with z hz hze y
    exact Real.log_le_log (integral_exp_pos (hze y))
      (integral_exp_half_mul_le_two_of_tail_le (hψ.comp measurable_prodMk_left).aemeasurable (hz y))
  simpa [one_div] using integral_le_inv_mul_condMutualInfoRV_add_sup_log_mgf
    hS hY hZ hψ (lam := 2⁻¹) (B := Real.log 2) (by norm_num) hint he hB hcmi

end DisintegrationDV

/-! ### Non-vacuity, necessity, and exact sharpness witnesses on `Bool` -/

section Witnesses

private lemma bernoulli_true_real (p : unitInterval) :
    (bernoulliMeasure true false p).real {true} = (p : ℝ) :=
  bernoulliMeasure_real_apply_of_mem_of_notMem p (measurableSet_singleton true) rfl (by simp)

private lemma bernoulli_false_real (p : unitInterval) :
    (bernoulliMeasure true false p).real {false} = 1 - (p : ℝ) :=
  bernoulliMeasure_real_apply_of_notMem_of_mem p (measurableSet_singleton false) (by simp) rfl

private lemma bernoulli_singleton_ne_zero {p : unitInterval} (hp0 : 0 < (p : ℝ))
    (hp1 : (p : ℝ) < 1) : ∀ x : Bool, bernoulliMeasure true false p {x} ≠ 0 := by
  rintro (_ | _) <;> intro h0
  · have hr : (bernoulliMeasure true false p).real {false} = 0 := by simp [Measure.real, h0]
    rw [bernoulli_false_real] at hr; linarith
  · have hr : (bernoulliMeasure true false p).real {true} = 0 := by simp [Measure.real, h0]
    rw [bernoulli_true_real] at hr; linarith

/-- Non-degenerate witness for the ratio-bounded `klDiv ≤ (1 + log(1/τ)) * chiSqDiv` inequality
on `Bool`: taking `μ = Ber(1/2)`, `ν = Ber(1/4)`, and `τ = 1/2` gives strictly positive finite
`klDiv μ ν` and `chiSqDiv ν μ` satisfying the ratio bound. -/
theorem exists_bool_klDiv_le_mul_chiSqDiv_witness :
    ∃ (μ ν : Measure Bool) (τ : ℝ),
      IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧ τ ∈ Set.Ioc (0 : ℝ) 1 ∧
      (∀ x : Bool, τ * μ.real {x} ≤ ν.real {x}) ∧
      0 < klDiv μ ν ∧ klDiv μ ν ≠ ∞ ∧ 0 < chiSqDiv ν μ ∧ chiSqDiv ν μ ≠ ∞ ∧
      (klDiv μ ν).toReal ≤ (1 + Real.log (1 / τ)) * (chiSqDiv ν μ).toReal := by
  let p : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  let q : unitInterval := ⟨1 / 4, by norm_num, by norm_num⟩
  let μ : Measure Bool := bernoulliMeasure true false p
  let ν : Measure Bool := bernoulliMeasure true false q
  have hμ_pos : ∀ x : Bool, μ {x} ≠ 0 :=
    bernoulli_singleton_ne_zero (by norm_num [p]) (by norm_num [p])
  have hν_pos : ∀ x : Bool, ν {x} ≠ 0 :=
    bernoulli_singleton_ne_zero (by norm_num [q]) (by norm_num [q])
  have hνμ : ν ≪ μ := TauCeti.absolutelyContinuous_of_forall_singleton_ne_zero hμ_pos
  have hτ : (1 / 2 : ℝ) ∈ Set.Ioc 0 1 := ⟨by norm_num, by norm_num⟩
  have hmul : ∀ x : Bool, (1 / 2 : ℝ) * μ.real {x} ≤ ν.real {x} := by
    rintro (_ | _) <;> simp [μ, ν, p, q] <;> norm_num
  have hne : μ ≠ ν := fun h ↦ by
    have hr := congrArg (fun m : Measure Bool ↦ m.real {true}) h
    simp [μ, ν, p, q] at hr
  refine ⟨μ, ν, 1 / 2, inferInstance, inferInstance, hτ, hmul,
    pos_iff_ne_zero.mpr (mt klDiv_eq_zero_iff.mp hne), ?_,
    pos_iff_ne_zero.mpr (mt chiSqDiv_eq_zero_iff.mp hne.symm),
    chiSqDiv_ne_top_of_ac hνμ, toReal_klDiv_le_mul_toReal_chiSqDiv_of_forall_mul_le hτ hmul hνμ⟩
  rw [TauCeti.klDiv_eq_ofReal_sum_log_singleton hν_pos]; exact ENNReal.ofReal_ne_top

/-- Separation witness showing that unscaled reversed `χ²`-divergence does not dominate `klDiv`:
for `μ = Ber(1/2)` and `ν = Ber(1/100)` on `Bool`, `chiSqDiv ν μ < 1 < klDiv μ ν`, proving the
necessity of the `log(1/τ)` factor. -/
theorem exists_bool_chiSqDiv_rev_lt_klDiv_witness :
    ∃ μ ν : Measure Bool, IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
      (chiSqDiv ν μ).toReal < (klDiv μ ν).toReal ∧ chiSqDiv ν μ < klDiv μ ν := by
  let p : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  let q : unitInterval := ⟨1 / 100, by norm_num, by norm_num⟩
  let μ : Measure Bool := bernoulliMeasure true false p
  let ν : Measure Bool := bernoulliMeasure true false q
  have hμ_pos : ∀ x : Bool, μ {x} ≠ 0 :=
    bernoulli_singleton_ne_zero (by norm_num [p]) (by norm_num [p])
  have hν_pos : ∀ x : Bool, ν {x} ≠ 0 :=
    bernoulli_singleton_ne_zero (by norm_num [q]) (by norm_num [q])
  have hνμ : ν ≪ μ := TauCeti.absolutelyContinuous_of_forall_singleton_ne_zero hμ_pos
  have hχ_val : (chiSqDiv ν μ).toReal = 9604 / 10000 := by
    rw [toReal_chiSqDiv_rev_eq_sum_singleton hνμ, Fintype.sum_bool]
    simp [μ, ν, p, q]; norm_num
  have hkl_arg :
      (1 / 2 : ℝ) * Real.log ((1 / 2 : ℝ) / (1 / 100 : ℝ)) +
        (1 - 1 / 2 : ℝ) * Real.log ((1 - 1 / 2 : ℝ) / (1 - 1 / 100 : ℝ)) =
        (1 / 2 : ℝ) * Real.log (2500 / 99) := by
    rw [show (1 / 2 : ℝ) / (1 / 100 : ℝ) = 50 by norm_num,
      show (1 - (1 / 2 : ℝ)) / (1 - (1 / 100 : ℝ)) = 50 / 99 by norm_num,
      show (1 - (1 / 2 : ℝ)) = 1 / 2 by norm_num, ← mul_add,
      ← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  have hkl_pos_real : 0 < (1 / 2 : ℝ) * Real.log (2500 / 99) :=
    mul_pos (by norm_num) (Real.log_pos (by norm_num))
  have hkl_val : (klDiv μ ν).toReal = (1 / 2 : ℝ) * Real.log (2500 / 99) := by
    rw [TauCeti.klDiv_eq_ofReal_sum_log_singleton hν_pos, probReal_univ, probReal_univ,
      add_sub_cancel_right, Fintype.sum_bool]
    dsimp only [μ, ν]
    simp_rw [bernoulli_true_real, bernoulli_false_real]
    rw [show (p : ℝ) = 1 / 2 from rfl, show (q : ℝ) = 1 / 100 from rfl, hkl_arg,
      ENNReal.toReal_ofReal hkl_pos_real.le]
  have hexp2 : Real.exp 2 < 2500 / 99 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    have he1 := Real.exp_one_lt_d9; nlinarith [Real.exp_pos 1]
  have hlog_gt : 2 < Real.log (2500 / 99) := (Real.lt_log_iff_exp_lt (by norm_num)).mpr hexp2
  have hreal_lt : (chiSqDiv ν μ).toReal < (klDiv μ ν).toReal := by linarith
  have hkl_ne : klDiv μ ν ≠ ∞ := by
    rw [TauCeti.klDiv_eq_ofReal_sum_log_singleton hν_pos]; exact ENNReal.ofReal_ne_top
  have hkl_ne0 : klDiv μ ν ≠ 0 := mt klDiv_eq_zero_iff.mp fun h ↦ by
    have hr := congrArg (fun m : Measure Bool ↦ m.real {true}) h
    simp [μ, ν, p, q] at hr
  have henn_lt : chiSqDiv ν μ < klDiv μ ν := by
    rw [← ENNReal.ofReal_toReal (chiSqDiv_ne_top_of_ac hνμ), ← ENNReal.ofReal_toReal hkl_ne]
    exact (ENNReal.ofReal_lt_ofReal_iff (ENNReal.toReal_pos hkl_ne0 hkl_ne)).mpr hreal_lt
  exact ⟨μ, ν, inferInstance, inferInstance, hreal_lt, henn_lt⟩

/-- Witness for uniform-mixture smoothing: for `μ = Ber(1/2)` and `ν = Measure.dirac false`,
`ν ≪ μ` (`chiSqDiv ν μ < ∞`) while `¬ μ ≪ ν` (`klDiv μ ν = ∞`), whereas the uniform-smoothed
measure `ν'` with `τ = 1/2` has finite `klDiv μ ν'` bounded by
`toReal_klDiv_smul_add_smul_uniformOn_le`. -/
theorem exists_bool_uniformOn_smoothing_witness :
    ∃ μ ν : Measure Bool, IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
      ν ≪ μ ∧ chiSqDiv ν μ ≠ ∞ ∧ klDiv μ ν = ∞ ∧
      let ν' := ENNReal.ofReal (1 - (1 / 2 : ℝ)) • ν +
        ENNReal.ofReal (1 / 2 : ℝ) • uniformOn (Set.univ : Set Bool)
      klDiv μ ν' ≠ ∞ ∧
      (klDiv μ ν').toReal ≤
        (1 + Real.log ((Fintype.card Bool : ℝ) / (1 / 2 : ℝ))) *
          ((chiSqDiv ν μ).toReal + 1 / 2) + 1 / 2 := by
  let μ : Measure Bool := uniformBoolMeasure
  let ν : Measure Bool := Measure.dirac false
  have hνμ : ν ≪ μ := TauCeti.absolutelyContinuous_of_forall_singleton_ne_zero fun x ↦ by
    rw [uniformBoolMeasure_singleton]; norm_num
  have hnot_ac : ¬ μ ≪ ν := fun h ↦ by
    have h0 : μ {true} = 0 := h (by simp [ν])
    rw [uniformBoolMeasure_singleton] at h0; norm_num at h0
  have hτ : (1 / 2 : ℝ) ∈ Set.Ioc 0 1 := ⟨by norm_num, by norm_num⟩
  exact ⟨μ, ν, inferInstance, inferInstance, hνμ, chiSqDiv_ne_top_of_ac hνμ,
    klDiv_of_not_ac hnot_ac, klDiv_smul_add_smul_uniformOn_ne_top μ ν hτ,
    toReal_klDiv_smul_add_smul_uniformOn_le μ ν hτ hνμ⟩

/-- Exact sharpness witness for the Donsker–Varadhan mutual-information expectation bound on
`Bool × Bool`: taking the symmetric noisy coupling with weights `3/8` on the diagonal and `1/8` off
the diagonal gives `0 < mutualInfoRV S Y P < ∞` and exact equality
`∫ ω, ψ (Y ω) (S ω) ∂P = (mutualInfoRV S Y P).toReal + 0`. -/
theorem exists_bool_mutualInfoRV_expectation_sharp_witness :
    ∃ (P : Measure (Bool × Bool)) (_ : IsProbabilityMeasure P)
      (ψ : Bool → Bool → ℝ),
      0 < mutualInfoRV Prod.fst Prod.snd P ∧ mutualInfoRV Prod.fst Prod.snd P ≠ ∞ ∧
      (∀ y : Bool, Real.log (∫ x, Real.exp (ψ y x) ∂(P.map Prod.fst)) = 0) ∧
      ∫ ω, ψ (Prod.snd ω) (Prod.fst ω) ∂P =
        1 * ((mutualInfoRV Prod.fst Prod.snd P).toReal +
          sSup (Set.range fun y : Bool ↦
            Real.log (∫ x, Real.exp (ψ y x) ∂(P.map Prod.fst)))) := by
  let P : Measure (Bool × Bool) :=
    ENNReal.ofReal (3 / 8) • Measure.dirac (false, false) +
      ENNReal.ofReal (3 / 8) • Measure.dirac (true, true) +
      ENNReal.ofReal (1 / 8) • Measure.dirac (false, true) +
      ENNReal.ofReal (1 / 8) • Measure.dirac (true, false)
  have hP_prob : IsProbabilityMeasure P := ⟨by
    simp only [P, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
      ← ENNReal.ofReal_add (by norm_num) (by norm_num),
      ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num⟩
  have hP_eval : ∀ x y : Bool, P.real {(x, y)} = if x = y then 3 / 8 else 1 / 8 := by
    rintro (_ | _) (_ | _) <;> simp [P, Measure.real] <;> norm_num
  have hP_enn : ∀ x y : Bool,
      P {(x, y)} = if x = y then ENNReal.ofReal (3 / 8) else ENNReal.ofReal (1 / 8) := by
    rintro (_ | _) (_ | _) <;> simp [P]
  have hhalf : ENNReal.ofReal (1 / 2) = (2 : ℝ≥0∞)⁻¹ := by
    rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, ENNReal.ofReal_inv_of_pos (by norm_num),
      ENNReal.ofReal_ofNat]
  have hP_marg : ∀ (f : Bool × Bool → Bool),
      (∀ b : Bool, (P.map f) {b} = (2 : ℝ≥0∞)⁻¹) → P.map f = uniformBoolMeasure := by
    intro f hval
    ext s _
    rw [← (Set.toFinite s).coe_toFinset, ← sum_measure_singleton, ← sum_measure_singleton]
    exact Finset.sum_congr rfl fun b _ ↦ (hval b).trans (uniformBoolMeasure_singleton b).symm
  have hP_fst : P.map Prod.fst = uniformBoolMeasure := hP_marg Prod.fst fun b ↦ by
    rw [Measure.map_apply measurable_fst (measurableSet_singleton b),
      show Prod.fst ⁻¹' ({b} : Set Bool) = {(b, false)} ∪ {(b, true)} by
        ext ⟨x, y⟩; cases y <;> simp [eq_comm],
      measure_union (by simp) (measurableSet_singleton _)]
    cases b <;> simp only [hP_enn, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false] <;>
      · rw [← ENNReal.ofReal_add (by norm_num) (by norm_num), ← hhalf]; congr 1; norm_num
  have hP_snd : P.map Prod.snd = uniformBoolMeasure := hP_marg Prod.snd fun b ↦ by
    rw [Measure.map_apply measurable_snd (measurableSet_singleton b),
      show Prod.snd ⁻¹' ({b} : Set Bool) = {(false, b)} ∪ {(true, b)} by
        ext ⟨x, y⟩; cases x <;> simp [eq_comm],
      measure_union (by simp) (measurableSet_singleton _)]
    cases b <;> simp only [hP_enn, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false] <;>
      · rw [← ENNReal.ofReal_add (by norm_num) (by norm_num), ← hhalf]; congr 1; norm_num
  have hprod_ne0 : ∀ q : Bool × Bool, (P.fst.prod P.snd) {q} ≠ 0 := fun ⟨x, y⟩ ↦ by
    rw [Measure.fst, Measure.snd, hP_fst, hP_snd, ← Set.singleton_prod_singleton,
      Measure.prod_prod, uniformBoolMeasure_singleton, uniformBoolMeasure_singleton]
    norm_num
  have hprod_real : ∀ x y : Bool, (P.fst.prod P.snd).real {(x, y)} = 1 / 4 := fun x y ↦ by
    rw [Measure.real, Measure.fst, Measure.snd, hP_fst, hP_snd, ← Set.singleton_prod_singleton,
      Measure.prod_prod, uniformBoolMeasure_singleton, uniformBoolMeasure_singleton]
    norm_num
  have hmi_eq : mutualInfoRV Prod.fst Prod.snd P =
      ENNReal.ofReal ((3 / 4 : ℝ) * Real.log (3 / 2) + (1 / 4 : ℝ) * Real.log (1 / 2)) := by
    rw [mutualInfoRV_def, mutualInfo_def, show P.map (fun ω : Bool × Bool ↦ (ω.1, ω.2)) = P by simp,
      TauCeti.klDiv_eq_ofReal_sum_log_singleton hprod_ne0, probReal_univ, probReal_univ,
      add_sub_cancel_right, Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool]
    simp only [hP_eval, hprod_real]; norm_num; ring_nf
  have hmi_pos_real : 0 < (3 / 4 : ℝ) * Real.log (3 / 2) + (1 / 4 : ℝ) * Real.log (1 / 2) := by
    have hval : (3 / 4 : ℝ) * Real.log (3 / 2) + (1 / 4 : ℝ) * Real.log (1 / 2) =
        (1 / 4 : ℝ) * Real.log (27 / 16) := by
      rw [show (3 / 4 : ℝ) * Real.log (3 / 2) = (1 / 4 : ℝ) * (3 * Real.log (3 / 2)) by ring,
        ← Real.log_rpow (by norm_num : (0 : ℝ) < 3 / 2) 3, ← mul_add,
        ← Real.log_mul (by norm_num) (by norm_num)]
      norm_num
    rw [hval]; exact mul_pos (by norm_num) (Real.log_pos (by norm_num))
  let ψ : Bool → Bool → ℝ := fun y x ↦ if x = y then Real.log (3 / 2) else Real.log (1 / 2)
  have hlog0 : ∀ y : Bool, Real.log (∫ x, Real.exp (ψ y x) ∂(P.map Prod.fst)) = 0 := fun y ↦ by
    rw [hP_fst, integral_fintype Integrable.of_finite, Fintype.sum_bool]
    simp only [smul_eq_mul, uniformBoolMeasure_singleton, Measure.real, ENNReal.toReal_inv,
      ENNReal.toReal_ofNat]
    cases y <;>
    · simp only [ψ, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte]
      rw [Real.exp_log (by norm_num : (0 : ℝ) < 3 / 2),
        Real.exp_log (by norm_num : (0 : ℝ) < 1 / 2)]
      norm_num
  have hint_val : ∫ ω, ψ ω.2 ω.1 ∂P =
      (3 / 4 : ℝ) * Real.log (3 / 2) + (1 / 4 : ℝ) * Real.log (1 / 2) := by
    rw [integral_fintype Integrable.of_finite, Fintype.sum_prod_type, Fintype.sum_bool,
      Fintype.sum_bool]
    simp only [smul_eq_mul, hP_eval, ψ]; norm_num; ring
  refine ⟨P, hP_prob, ψ, ?_, ?_, hlog0, ?_⟩
  · rw [hmi_eq, ENNReal.ofReal_pos]; exact hmi_pos_real
  · rw [hmi_eq]; exact ENNReal.ofReal_ne_top
  · rw [hmi_eq, ENNReal.toReal_ofReal hmi_pos_real.le, hint_val,
      show (Set.range fun y : Bool ↦ Real.log (∫ x, Real.exp (ψ y x) ∂(P.map Prod.fst))) = {0} by
        ext r; simp [hlog0],
      csSup_singleton, add_zero, one_mul]

/-- Non-vacuity witness on `Bool` for the sub-exponential selector expectation bound
`integral_sel_le_two_mul_mutualInfoRV_add_log_two`: taking `P = uniformBoolMeasure`,
`S = id`, `Y = id`, and `sel y x = if y = x then 1 / 2 else 0` gives `0 < mutualInfoRV S Y P < ∞`,
satisfies the sub-exponential tail hypothesis, and verifies the bound. -/
theorem exists_bool_mutualInfoRV_tail_witness :
    ∃ (P : Measure Bool) (_ : IsProbabilityMeasure P) (sel : Bool → Bool → ℝ),
      0 < mutualInfoRV id id P ∧ mutualInfoRV id id P ≠ ∞ ∧
      (∀ y : Bool, ∀ t : ℝ, 0 ≤ t → (P.map id).real {x | t ≤ sel y x} ≤ Real.exp (-t)) ∧
      ∫ ω, sel ω ω ∂P = 1 / 2 ∧
      ∫ ω, sel ω ω ∂P ≤ 2 * ((mutualInfoRV id id P).toReal + Real.log 2) := by
  let P : Measure Bool := uniformBoolMeasure
  let sel : Bool → Bool → ℝ := fun y x ↦ if y = x then 1 / 2 else 0
  have hmi_eq : mutualInfoRV id id P = ENNReal.ofReal (Real.log 2) := by
    rw [mutualInfoRV_def,
      show (P.map fun ω ↦ (id ω, id ω)) = diagonalBoolMeasure by rw [diagonalBoolMeasure_def]; rfl,
      mutualInfo_diagonalBoolMeasure]
  have hmi_pos : 0 < mutualInfoRV id id P := by
    rw [hmi_eq, ENNReal.ofReal_pos]; exact Real.log_pos one_lt_two
  have hmi_ne : mutualInfoRV id id P ≠ ∞ := by rw [hmi_eq]; exact ENNReal.ofReal_ne_top
  have htail : ∀ y : Bool, ∀ t : ℝ, 0 ≤ t →
      (P.map id).real {x | t ≤ sel y x} ≤ Real.exp (-t) := fun y t ht ↦ by
    rw [Measure.map_id]
    by_cases ht0 : t ≤ 0
    · rw [le_antisymm ht0 ht, neg_zero, Real.exp_zero]; exact measureReal_le_one
    · have ht_pos : 0 < t := lt_of_not_ge ht0
      by_cases hth : t ≤ 1 / 2
      · have hset : {x : Bool | t ≤ sel y x} = {y} := by
          ext x; rcases eq_or_ne y x with rfl | hxy
          · simp [sel]; linarith
          · simp [sel, hxy, hxy.symm, not_le.mpr ht_pos]
        rw [hset, show P.real {y} = 1 / 2 by simp [P, Measure.real, uniformBoolMeasure_singleton]]
        have hexp_half : Real.exp (1 / 2 : ℝ) < 2 := by
          nlinarith [Real.exp_pos (1 / 2 : ℝ),
            show Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 by rw [sq, ← Real.exp_add]; norm_num,
            Real.exp_one_lt_d9]
        have h12 : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2) := by
          rw [neg_div, Real.exp_neg, le_inv_comm₀ (by norm_num) (Real.exp_pos _)]
          linarith
        exact h12.trans (Real.exp_le_exp.mpr (by linarith))
      · have hset : {x : Bool | t ≤ sel y x} = ∅ := by
          ext x; rcases eq_or_ne y x with rfl | hxy
          · simp [sel]; linarith
          · simp [sel, hxy, not_le.mpr ht_pos]
        simp [hset, (Real.exp_pos (-t)).le]
  have hint_val : ∫ ω, sel ω ω ∂P = 1 / 2 := by
    simp [P, sel, integral_fintype Integrable.of_finite, uniformBoolMeasure_singleton, Measure.real]
  have hle := integral_le_two_mul_mutualInfoRV_add_log_two (P := P) (S := id) (Y := id)
    aemeasurable_id aemeasurable_id (ψ := sel) Measurable.of_discrete
    Integrable.of_finite htail hmi_ne
  exact ⟨P, inferInstance, sel, hmi_pos, hmi_ne, htail, hint_val, hle⟩

end Witnesses

end InformationTheory
