module

public import PaperLib.InformationTheory.Entropy.CumulativeEntropy.Basic
public import PaperLib.InformationTheory.Entropy.Extropy.OrderStatistics

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Prod
import PaperLib.InformationTheory.Entropy.CumulativeEntropy.OrderStatMoments
import TauCeti.MeasureTheory.Integral.LayerCake

/-!
# Order-Statistic Series Expansions of Cumulative Entropies

This module establishes the pointwise unit-interval series identities, first- and second-moment
tail/CDF difference formulas, and order-statistic expectation expansions for cumulative residual
entropy (CRE), cumulative entropy (CE), weighted cumulative residual entropy (WCRE), and weighted
cumulative entropy (WCE):

- Pointwise `[0, 1]` series expansions for `-(1 - u) * log (1 - u)` and `1 - u + u * log u`
  (`hasSum_sub_pow_div_mul_succ`, `hasSum_one_sub_pow_div_mul_succ`);
- First-moment CDF and survival-function difference formulas for extreme order statistics on `ℝ`
  (`integral_maxOrderStatMeasure_sub_integral`, `integral_sub_integral_minOrderStatMeasure`) and
  second-moment half-line formulas on `[0, ∞)` (`integral_Ioi_mul_survivalFun`,
  `integral_Ioi_mul_one_sub_cdf_pow`, `integral_Ioi_mul_cdf_sub_cdf_pow`,
  `integral_Ioi_mul_survivalFun_pow`);
- Extended-real and real order-statistic expansions of CRE, CE, `CRE + CE`, WCRE, and WCE,
  including finiteness of CE on `[0, ∞)` under finite first moment alone
  (`eCumulativeEntropy_ne_top_of_integrable_of_nonneg`) and finite-prefix monotonicity bounds
  (`sum_range_le_cumulativeResidualEntropy_add_mean`, `cumulativeEntropy_le_sub_sum_range`).

## Main declarations

- `PaperLib.InformationTheory.hasSum_sub_pow_div_mul_succ`,
  `PaperLib.InformationTheory.tsum_sub_pow_div_mul_succ`,
  `PaperLib.InformationTheory.hasSum_one_sub_pow_div_mul_succ`,
  `PaperLib.InformationTheory.tsum_one_sub_pow_div_mul_succ`: unit-interval series identities.
- `PaperLib.InformationTheory.integral_maxOrderStatMeasure_sub_integral`,
  `PaperLib.InformationTheory.integral_sub_integral_minOrderStatMeasure`:
  first-moment difference formulas.
- `PaperLib.InformationTheory.integral_Ioi_mul_one_sub_cdf_pow`,
  `PaperLib.InformationTheory.integral_Ioi_mul_cdf_sub_cdf_pow`,
  `PaperLib.InformationTheory.integral_Ioi_mul_survivalFun_pow`:
  half-line second-moment identities.
- `PaperLib.InformationTheory.hasSum_eCumulativeResidualEntropy_orderStat`,
  `PaperLib.InformationTheory.hasSum_cumulativeResidualEntropy_orderStat`,
  `PaperLib.InformationTheory.hasSum_cumulativeResidualEntropy_orderStat_add_mean`:
  CRE expansions.
- `PaperLib.InformationTheory.eCumulativeEntropy_ne_top_of_integrable_of_nonneg`,
  `PaperLib.InformationTheory.hasSum_cumulativeEntropy_orderStat_of_nonneg`,
  `PaperLib.InformationTheory.hasSum_cumulativeEntropy_orderStat`: CE expansions.
- `PaperLib.InformationTheory.hasSum_cumulativeResidualEntropy_add_cumulativeEntropy`:
  `CRE + CE` expansion.
- `PaperLib.InformationTheory.hasSum_weightedCumulativeResidualEntropy_orderStat`,
  `PaperLib.InformationTheory.hasSum_weightedCumulativeEntropy_orderStat`:
  WCRE and WCE expansions.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace PaperLib.InformationTheory

/-! ### Pointwise series identities on the unit interval -/

section PointwiseSeries

/-- Partial-fraction identity `1 / ((n + 1) * (n + 2)) = 1 / (n + 1) - 1 / (n + 2)`. -/
theorem one_div_mul_succ_eq_sub (n : ℕ) :
    1 / (((n : ℝ) + 1) * ((n : ℝ) + 2)) = 1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 2) := by
  have h1 : (n : ℝ) + 1 ≠ 0 := by positivity
  have h2 : (n : ℝ) + 2 ≠ 0 := by positivity
  field_simp [h1, h2]
  ring

/-- Telescoping identity `∑' n : ℕ, 1 / ((n + 1) * (n + 2)) = 1` in `HasSum` form. -/
theorem hasSum_one_div_mul_succ :
    HasSum (fun n : ℕ ↦ 1 / (((n : ℝ) + 1) * ((n : ℝ) + 2))) 1 := by
  have htele : HasSum (fun n : ℕ ↦ 1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 2)) 1 := by
    rw [hasSum_iff_tendsto_nat_of_nonneg (fun n ↦ sub_nonneg.mpr
      (one_div_le_one_div_of_le (by positivity) (by linarith)))]
    have hsum (N : ℕ) :
        ∑ i ∈ Finset.range N, (1 / ((i : ℝ) + 1) - 1 / ((i : ℝ) + 2)) =
          1 - 1 / ((N : ℝ) + 1) := by
      convert Finset.sum_range_sub' (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) N using 1
      · simp only [one_div]; refine Finset.sum_congr rfl fun k _ ↦ ?_; push_cast; ring
      · norm_num
    simp_rw [hsum]
    have ht : Tendsto (fun N : ℕ ↦ (1 : ℝ) - 1 / ((N : ℝ) + 1)) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub
        (tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    simpa using ht
  exact htele.congr_fun fun n ↦ one_div_mul_succ_eq_sub n

/-- Telescoping sum `∑' n : ℕ, 1 / ((n + 1) * (n + 2)) = 1`. -/
theorem tsum_one_div_mul_succ :
    ∑' n : ℕ, 1 / (((n : ℝ) + 1) * ((n : ℝ) + 2)) = 1 :=
  hasSum_one_div_mul_succ.tsum_eq

private lemma hasSum_ite_zero_nat {g : ℕ → ℝ} {S : ℝ}
    (hg : HasSum (fun n : ℕ ↦ g (n + 1)) S) :
    HasSum (fun n : ℕ ↦ if n = 0 then (0 : ℝ) else g n) S :=
  (hasSum_nat_add_iff' 1).mp (by simpa [Nat.succ_ne_zero] using hg)

/-- Pointwise series identity for `-(1 - u) * Real.log (1 - u)` on `[0, 1]`. -/
theorem hasSum_sub_pow_div_mul_succ {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    HasSum (fun n : ℕ ↦ (u - u ^ (n + 2)) / (((n : ℝ) + 1) * ((n : ℝ) + 2)))
      (-(1 - u) * Real.log (1 - u)) := by
  rcases eq_or_lt_of_le hu1 with rfl | hu_lt
  · simp
  · have hu_abs : |u| < 1 := abs_lt.mpr ⟨by linarith, hu_lt⟩
    have hlog := Real.hasSum_pow_div_log_of_abs_lt_one hu_abs
    have h1 : HasSum (fun n : ℕ ↦ u / (((n : ℝ) + 1) * ((n : ℝ) + 2))) u := by
      have h1' := hasSum_one_div_mul_succ.mul_left u
      rw [mul_one] at h1'
      exact h1'.congr_fun fun n ↦ by ring
    have h2 : HasSum (fun n : ℕ ↦ u * (u ^ (n + 1) / ((n : ℝ) + 1)))
        (u * (-Real.log (1 - u))) := hlog.mul_left u
    have h3 : HasSum (fun n : ℕ ↦ u ^ (n + 2) / ((n : ℝ) + 2)) (-Real.log (1 - u) - u) := by
      have hshift := (hasSum_nat_add_iff' 1 (f := fun n : ℕ ↦ u ^ (n + 1) / ((n : ℝ) + 1))).mpr
        (by simpa using hlog)
      simp only [Finset.sum_range_one, zero_add, pow_one, Nat.cast_zero, div_one] at hshift
      exact hshift.congr_fun fun n ↦ by push_cast; ring
    have hcomb := (h1.sub h2).add h3
    rw [show u - u * (-Real.log (1 - u)) + (-Real.log (1 - u) - u) =
        -(1 - u) * Real.log (1 - u) by ring] at hcomb
    refine hcomb.congr_fun fun n ↦ ?_
    have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
    have hn2 : (n : ℝ) + 2 ≠ 0 := by positivity
    rw [pow_succ' u (n + 1)]
    field_simp [hn1, hn2]
    ring

/-- Sum form of `hasSum_sub_pow_div_mul_succ`. -/
theorem tsum_sub_pow_div_mul_succ {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    ∑' n : ℕ, (u - u ^ (n + 2)) / (((n : ℝ) + 1) * ((n : ℝ) + 2)) =
      -(1 - u) * Real.log (1 - u) :=
  (hasSum_sub_pow_div_mul_succ hu0 hu1).tsum_eq

/-- 1-indexed variant of `hasSum_sub_pow_div_mul_succ` (guarded to `0` at `n = 0`). -/
theorem hasSum_sub_pow_div_mul_succ_nat {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    HasSum (fun n : ℕ ↦ if n = 0 then (0 : ℝ) else
        (u - u ^ (n + 1)) / ((n : ℝ) * ((n : ℝ) + 1)))
      (-(1 - u) * Real.log (1 - u)) :=
  hasSum_ite_zero_nat ((hasSum_sub_pow_div_mul_succ hu0 hu1).congr_fun fun n ↦ by push_cast; ring)

/-- Pointwise series identity for `1 - u + u * Real.log u` on `[0, 1]`. -/
theorem hasSum_one_sub_pow_div_mul_succ {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    HasSum (fun n : ℕ ↦ (1 - u) ^ (n + 2) / (((n : ℝ) + 1) * ((n : ℝ) + 2)))
      (1 - u + u * Real.log u) := by
  have h1 : HasSum (fun n : ℕ ↦ (1 - u) / (((n : ℝ) + 1) * ((n : ℝ) + 2))) (1 - u) := by
    have h1' := hasSum_one_div_mul_succ.mul_left (1 - u)
    rw [mul_one] at h1'
    exact h1'.congr_fun fun n ↦ by ring
  have h2 := hasSum_sub_pow_div_mul_succ (sub_nonneg.mpr hu1) (sub_le_self 1 hu0)
  simp only [sub_sub_cancel] at h2
  have hcomb := h1.sub h2
  rw [show (1 - u) - -u * Real.log u = 1 - u + u * Real.log u by ring] at hcomb
  exact hcomb.congr_fun fun n ↦ by ring

/-- Sum form of `hasSum_one_sub_pow_div_mul_succ`. -/
theorem tsum_one_sub_pow_div_mul_succ {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    ∑' n : ℕ, (1 - u) ^ (n + 2) / (((n : ℝ) + 1) * ((n : ℝ) + 2)) =
      1 - u + u * Real.log u :=
  (hasSum_one_sub_pow_div_mul_succ hu0 hu1).tsum_eq

/-- Additive rearrangement of `tsum_one_sub_pow_div_mul_succ` with `-u * Real.log u ≥ 0`. -/
theorem tsum_one_sub_pow_div_mul_succ_add_negMulLog {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    (∑' n : ℕ, (1 - u) ^ (n + 2) / (((n : ℝ) + 1) * ((n : ℝ) + 2))) + (-u * Real.log u) =
      1 - u := by
  rw [tsum_one_sub_pow_div_mul_succ hu0 hu1]
  ring

/-- 1-indexed variant of `hasSum_one_sub_pow_div_mul_succ` (guarded to `0` at `n = 0`). -/
theorem hasSum_one_sub_pow_div_mul_succ_nat {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    HasSum (fun n : ℕ ↦ if n = 0 then (0 : ℝ) else
        (1 - u) ^ (n + 1) / ((n : ℝ) * ((n : ℝ) + 1)))
      (1 - u + u * Real.log u) :=
  hasSum_ite_zero_nat
    ((hasSum_one_sub_pow_div_mul_succ hu0 hu1).congr_fun fun n ↦ by push_cast; ring)

private lemma tsum_ofReal_sub_pow_div_mul_succ {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    ∑' n : ℕ, ENNReal.ofReal ((1 / (((n : ℝ) + 1) * ((n : ℝ) + 2))) * (u - u ^ (n + 2))) =
      ENNReal.ofReal (-(1 - u) * Real.log (1 - u)) := by
  have hsum : HasSum (fun n : ℕ ↦
      (1 / (((n : ℝ) + 1) * ((n : ℝ) + 2))) * (u - u ^ (n + 2))) (-(1 - u) * Real.log (1 - u)) :=
    (hasSum_sub_pow_div_mul_succ hu0 hu1).congr_fun fun n ↦ by ring
  have hnn : ∀ n : ℕ, 0 ≤ (1 / (((n : ℝ) + 1) * ((n : ℝ) + 2))) * (u - u ^ (n + 2)) := fun n ↦
    mul_nonneg (by positivity) (sub_nonneg.mpr (by
      simpa using pow_le_pow_of_le_one hu0 hu1 (by omega : 1 ≤ n + 2)))
  rw [← hsum.tsum_eq, ENNReal.ofReal_tsum_of_nonneg hnn hsum.summable]

private lemma tsum_ofReal_one_sub_pow_div_mul_succ_add {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    (∑' n : ℕ, ENNReal.ofReal ((1 / (((n : ℝ) + 1) * ((n : ℝ) + 2))) * (1 - u) ^ (n + 2))) +
        ENNReal.ofReal (-u * Real.log u) =
      ENNReal.ofReal (1 - u) := by
  have hsum : HasSum (fun n : ℕ ↦
      (1 / (((n : ℝ) + 1) * ((n : ℝ) + 2))) * (1 - u) ^ (n + 2)) (1 - u + u * Real.log u) :=
    (hasSum_one_sub_pow_div_mul_succ hu0 hu1).congr_fun fun n ↦ by ring
  have hnn : ∀ n : ℕ, 0 ≤ (1 / (((n : ℝ) + 1) * ((n : ℝ) + 2))) * (1 - u) ^ (n + 2) := fun n ↦
    mul_nonneg (by positivity) (pow_nonneg (sub_nonneg.mpr hu1) _)
  have hsum_nn : 0 ≤ 1 - u + u * Real.log u := by
    rw [← hsum.tsum_eq]; exact tsum_nonneg hnn
  have hml_nn : 0 ≤ -u * Real.log u := by
    simpa only [Real.negMulLog_def] using Real.negMulLog_nonneg hu0 hu1
  rw [← ENNReal.ofReal_tsum_of_nonneg hnn hsum.summable, hsum.tsum_eq,
    ← ENNReal.ofReal_add hsum_nn hml_nn]
  ring_nf

end PointwiseSeries

/-! ### Expectation and second-moment tail/CDF difference formulas -/

section MomentDifferences

private lemma integrable_and_integral_eq_integral_survivalFun_sub {ν : Measure ℝ}
    [IsProbabilityMeasure ν] (hν : Integrable id ν) :
    Integrable (fun t : ℝ ↦ survivalFun ν t - if t < 0 then (1 : ℝ) else 0) volume ∧
      ∫ x, x ∂ν = ∫ t, (survivalFun ν t - if t < 0 then (1 : ℝ) else 0) := by
  let F : ℝ × ℝ → ℝ := fun p ↦
    (Set.Iio p.1).indicator (1 : ℝ → ℝ) p.2 - (Set.Iio (0 : ℝ)).indicator 1 p.2
  have hF_meas : Measurable F :=
    (measurable_const.indicator (measurableSet_lt measurable_snd measurable_fst)).sub
      (measurable_const.indicator (measurableSet_lt measurable_snd measurable_const))
  have hF_int : Integrable F (ν.prod volume) := by
    rw [integrable_prod_iff hF_meas.aestronglyMeasurable]
    refine ⟨ae_of_all _ fun x ↦ TauCeti.integrable_indicator_Iio_sub_indicator_Iio_zero x, ?_⟩
    have hnorm : (fun x : ℝ ↦ ∫ t : ℝ, ‖F (x, t)‖) = fun x ↦ |x| := funext fun x ↦ by
      simp_rw [Real.norm_eq_abs]; exact TauCeti.integral_abs_indicator_Iio_sub_indicator_Iio_zero x
    rw [hnorm]; exact hν.norm
  have hF_eval : ∀ t : ℝ,
      ∫ x, F (x, t) ∂ν = survivalFun ν t - if t < 0 then (1 : ℝ) else 0 := fun t ↦ by
    have hcongr : (fun x : ℝ ↦ F (x, t)) =
        fun x ↦ (Set.Ioi t).indicator (fun _ ↦ (1 : ℝ)) x - if t < 0 then (1 : ℝ) else 0 := by
      funext x; simp only [F, Set.indicator_apply, Set.mem_Iio, Set.mem_Ioi, Pi.one_apply]
    have h_ind : ∫ x, (Set.Ioi t).indicator (fun _ ↦ (1 : ℝ)) x ∂ν = survivalFun ν t := by
      simp [survivalFun_eq_measureReal_Ioi]
    rw [hcongr, integral_sub ((integrable_const (1 : ℝ)).indicator measurableSet_Ioi)
      (integrable_const _), h_ind, integral_const, probReal_univ, smul_eq_mul, one_mul]
  have hint_t : Integrable (fun t : ℝ ↦ ∫ x, F (x, t) ∂ν) volume := hF_int.integral_prod_right
  simp_rw [hF_eval] at hint_t
  refine ⟨hint_t, ?_⟩
  have hswap := integral_integral_swap (f := fun x t ↦ F (x, t)) hF_int
  have hlhs : ∫ x, (∫ t, F (x, t)) ∂ν = ∫ x, x ∂ν := integral_congr_ae
    (ae_of_all _ fun x ↦ TauCeti.integral_indicator_Iio_sub_indicator_Iio_zero x)
  rw [hlhs] at hswap
  exact hswap.trans (integral_congr_ae (ae_of_all _ hF_eval))

private lemma integrable_and_integral_sub_eq_integral_survivalFun_sub {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : Integrable id μ) (hν : Integrable id ν) :
    Integrable (fun t : ℝ ↦ survivalFun ν t - survivalFun μ t) volume ∧
      ∫ x, x ∂ν - ∫ x, x ∂μ = ∫ t, (survivalFun ν t - survivalFun μ t) := by
  obtain ⟨hμi, hμe⟩ := integrable_and_integral_eq_integral_survivalFun_sub hμ
  obtain ⟨hνi, hνe⟩ := integrable_and_integral_eq_integral_survivalFun_sub hν
  refine ⟨(hνi.sub hμi).congr (ae_of_all _ fun t ↦ by dsimp only [Pi.sub_apply]; ring), ?_⟩
  rw [hνe, hμe, ← integral_sub hνi hμi]
  exact integral_congr_ae (ae_of_all _ fun t ↦ by ring)

/-- First-moment CDF difference formula for the sample maximum on `ℝ`:
`∫ x, x ∂maxOrderStatMeasure n μ - ∫ x, x ∂μ = ∫ x, (cdf μ x - cdf μ x ^ n)`. -/
theorem integral_maxOrderStatMeasure_sub_integral {n : ℕ} (hn : 1 ≤ n) {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (hint : Integrable id μ) :
    Integrable (fun x : ℝ ↦ cdf μ x - cdf μ x ^ n) volume ∧
      ∫ x, x ∂maxOrderStatMeasure n μ - ∫ x, x ∂μ = ∫ x, (cdf μ x - cdf μ x ^ n) := by
  have _ := isProbabilityMeasure_maxOrderStatMeasure hn μ
  have h := integrable_and_integral_sub_eq_integral_survivalFun_sub hint
    (integrable_id_maxOrderStatMeasure n hint)
  have hcongr : (fun x : ℝ ↦ survivalFun (maxOrderStatMeasure n μ) x - survivalFun μ x) =
      fun x ↦ cdf μ x - cdf μ x ^ n := funext fun x ↦ by
    rw [survivalFun_def, survivalFun_def, cdf_maxOrderStatMeasure hn]; ring
  rwa [hcongr] at h

/-- First-moment survival-function difference formula for the sample minimum on `ℝ`:
`∫ x, x ∂μ - ∫ x, x ∂minOrderStatMeasure n μ = ∫ x, (survivalFun μ x - survivalFun μ x ^ n)`. -/
theorem integral_sub_integral_minOrderStatMeasure {n : ℕ} (hn : 1 ≤ n) {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (hint : Integrable id μ) :
    Integrable (fun x : ℝ ↦ survivalFun μ x - survivalFun μ x ^ n) volume ∧
      ∫ x, x ∂μ - ∫ x, x ∂minOrderStatMeasure n μ =
        ∫ x, (survivalFun μ x - survivalFun μ x ^ n) := by
  have _ := isProbabilityMeasure_minOrderStatMeasure hn μ
  have h := integrable_and_integral_sub_eq_integral_survivalFun_sub
    (integrable_id_minOrderStatMeasure n hint) hint
  have hcongr : (fun x : ℝ ↦ survivalFun μ x - survivalFun (minOrderStatMeasure n μ) x) =
      fun x ↦ survivalFun μ x - survivalFun μ x ^ n := funext fun x ↦ by
    rw [survivalFun_minOrderStatMeasure hn]
  rwa [hcongr] at h

private lemma maxOrderStatMeasure_Iio_zero {n : ℕ} (hn : 1 ≤ n) {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (h0 : μ (Set.Iio 0) = 0) :
    maxOrderStatMeasure n μ (Set.Iio 0) = 0 := by
  rw [maxOrderStatMeasure_Iio hn, h0, zero_pow (by omega)]

/-- On `(0, ∞)`, `x ↦ 1 - cdf μ x ^ n` is Lebesgue integrable whenever `Integrable id μ`. -/
theorem integrableOn_Ioi_one_sub_cdf_pow {n : ℕ} (hn : 1 ≤ n) {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (hint : Integrable id μ) :
    IntegrableOn (fun x : ℝ ↦ 1 - cdf μ x ^ n) (Set.Ioi 0) := by
  have _ := isProbabilityMeasure_maxOrderStatMeasure hn μ
  refine (integrableOn_survivalFun_Ioi_zero (integrable_id_maxOrderStatMeasure n hint)).congr_fun
    (fun x _ ↦ ?_) measurableSet_Ioi
  rw [survivalFun_def, cdf_maxOrderStatMeasure hn]

/-- Tail integral of `1 - cdf μ x ^ n` on `(0, ∞)` equals `∫ x, x ∂maxOrderStatMeasure n μ`. -/
theorem integral_Ioi_one_sub_cdf_pow {n : ℕ} (hn : 1 ≤ n) {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (h0 : μ (Set.Iio 0) = 0) (hint : Integrable id μ) :
    ∫ x in Set.Ioi 0, (1 - cdf μ x ^ n) = ∫ x, x ∂maxOrderStatMeasure n μ := by
  have _ := isProbabilityMeasure_maxOrderStatMeasure hn μ
  rw [← integral_survivalFun_Ioi_zero_eq_integral (maxOrderStatMeasure_Iio_zero hn h0)
    (integrable_id_maxOrderStatMeasure n hint)]
  refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
  rw [survivalFun_def, cdf_maxOrderStatMeasure hn]

/-- On `(0, ∞)`, `x ↦ survivalFun μ x ^ n` is Lebesgue integrable whenever `Integrable id μ`. -/
theorem integrableOn_Ioi_survivalFun_pow {n : ℕ} (hn : 1 ≤ n) {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (hint : Integrable id μ) :
    IntegrableOn (fun x : ℝ ↦ survivalFun μ x ^ n) (Set.Ioi 0) := by
  have _ := isProbabilityMeasure_minOrderStatMeasure hn μ
  exact (integrableOn_survivalFun_Ioi_zero (integrable_id_minOrderStatMeasure n hint)).congr_fun
    (fun x _ ↦ survivalFun_minOrderStatMeasure hn μ x) measurableSet_Ioi

/-- Tail integral of `survivalFun μ x ^ n` on `(0, ∞)` equals
`∫ x, x ∂minOrderStatMeasure n μ`. -/
theorem integral_Ioi_survivalFun_pow {n : ℕ} (hn : 1 ≤ n) {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (h0 : μ (Set.Iio 0) = 0) (hint : Integrable id μ) :
    ∫ x in Set.Ioi 0, survivalFun μ x ^ n = ∫ x, x ∂minOrderStatMeasure n μ := by
  have _ := isProbabilityMeasure_minOrderStatMeasure hn μ
  rw [← integral_survivalFun_Ioi_zero_eq_integral (minOrderStatMeasure_Iio_zero n h0)
    (integrable_id_minOrderStatMeasure n hint)]
  exact setIntegral_congr_fun measurableSet_Ioi fun x _ ↦
    (survivalFun_minOrderStatMeasure hn μ x).symm

private lemma lintegral_Ioi_mul_survivalFun_eq_half_sq {ν : Measure ℝ}
    [IsProbabilityMeasure ν] (h0 : ν (Set.Iio 0) = 0) :
    ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (t * survivalFun ν t) =
      ENNReal.ofReal (1 / 2) * ∫⁻ x, ENNReal.ofReal (x ^ 2) ∂ν := by
  have hnn : 0 ≤ᵐ[ν] (id : ℝ → ℝ) := show ∀ᵐ x ∂ν, 0 ≤ id x by
    rw [ae_iff]; convert h0 using 2; ext x; simp
  have h := lintegral_rpow_eq_lintegral_meas_lt_mul ν hnn aemeasurable_id two_pos
  dsimp only [id_eq] at h
  have hlhs : ∫⁻ x, ENNReal.ofReal (x ^ (2 : ℝ)) ∂ν = ∫⁻ x, ENNReal.ofReal (x ^ 2) ∂ν :=
    lintegral_congr fun x ↦ by rw [Real.rpow_two]
  have hrhs : ∫⁻ t in Set.Ioi (0 : ℝ), ν {x | t < x} * ENNReal.ofReal (t ^ ((2 : ℝ) - 1)) =
      ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (t * survivalFun ν t) := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun t (_ht : 0 < t) ↦ ?_
    have htpow : t ^ ((2 : ℝ) - 1) = t := by norm_num
    rw [htpow, show {x : ℝ | t < x} = Set.Ioi t from rfl,
      ← ENNReal.ofReal_toReal (measure_ne_top ν (Set.Ioi t)), ← measureReal_def,
      ← survivalFun_eq_measureReal_Ioi, ← ENNReal.ofReal_mul (survivalFun_nonneg ν t), mul_comm]
  rw [hlhs, hrhs] at h
  have hmul := congrArg (ENNReal.ofReal (1 / 2) * ·) h
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by norm_num),
    show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.ofReal_one, one_mul] at hmul
  exact hmul.symm

private lemma integrableOn_and_integral_Ioi_mul_survivalFun {ν : Measure ℝ}
    [IsProbabilityMeasure ν] (h0 : ν (Set.Iio 0) = 0)
    (hsq : Integrable (fun x : ℝ ↦ x ^ 2) ν) :
    IntegrableOn (fun x : ℝ ↦ x * survivalFun ν x) (Set.Ioi 0) ∧
      ∫ x in Set.Ioi 0, x * survivalFun ν x = (1 / 2 : ℝ) * ∫ x, x ^ 2 ∂ν := by
  have hm : Measurable (fun x : ℝ ↦ x * survivalFun ν x) :=
    measurable_id.mul (measurable_survivalFun ν)
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioi 0)] fun x : ℝ ↦ x * survivalFun ν x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact mul_nonneg hx.le (survivalFun_nonneg ν x)
  have htop_sq : ∫⁻ x, ENNReal.ofReal (x ^ 2) ∂ν ≠ ⊤ :=
    (lintegral_ofReal_ne_top_iff_integrable hsq.aestronglyMeasurable
      (ae_of_all _ fun x ↦ sq_nonneg x)).mpr hsq
  have htop : ∫⁻ x in Set.Ioi 0, ENNReal.ofReal (x * survivalFun ν x) ≠ ⊤ := by
    rw [lintegral_Ioi_mul_survivalFun_eq_half_sq h0]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top htop_sq
  refine ⟨(lintegral_ofReal_ne_top_iff_integrable hm.aestronglyMeasurable hnn).mp htop, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hnn hm.aestronglyMeasurable,
    lintegral_Ioi_mul_survivalFun_eq_half_sq h0, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by norm_num),
    ← integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun x ↦ sq_nonneg x)
      hsq.aestronglyMeasurable]

/-- On `[0, ∞)`, `x ↦ x * survivalFun μ x` is integrable on `(0, ∞)`. -/
theorem integrableOn_Ioi_mul_survivalFun {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h0 : μ (Set.Iio 0) = 0) (h2 : MemLp id 2 μ) :
    IntegrableOn (fun x : ℝ ↦ x * survivalFun μ x) (Set.Ioi 0) :=
  (integrableOn_and_integral_Ioi_mul_survivalFun h0 h2.integrable_sq).1

/-- Second-moment tail integral formula on `[0, ∞)`:
`∫ x in Ioi 0, x * survivalFun μ x = (1 / 2) * ∫ x, x ^ 2 ∂μ`. -/
theorem integral_Ioi_mul_survivalFun {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h0 : μ (Set.Iio 0) = 0) (h2 : MemLp id 2 μ) :
    ∫ x in Set.Ioi 0, x * survivalFun μ x = (1 / 2 : ℝ) * ∫ x, x ^ 2 ∂μ :=
  (integrableOn_and_integral_Ioi_mul_survivalFun h0 h2.integrable_sq).2

/-- On `[0, ∞)`, `x ↦ x * (1 - cdf μ x ^ n)` is integrable on `(0, ∞)`. -/
theorem integrableOn_Ioi_mul_one_sub_cdf_pow {n : ℕ} (hn : 1 ≤ n) {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (h0 : μ (Set.Iio 0) = 0) (h2 : MemLp id 2 μ) :
    IntegrableOn (fun x : ℝ ↦ x * (1 - cdf μ x ^ n)) (Set.Ioi 0) := by
  have _ := isProbabilityMeasure_maxOrderStatMeasure hn μ
  have h := (integrableOn_and_integral_Ioi_mul_survivalFun (maxOrderStatMeasure_Iio_zero hn h0)
    (integrable_sq_maxOrderStatMeasure n h2)).1
  exact h.congr_fun (fun x _ ↦ by dsimp only; rw [survivalFun_def, cdf_maxOrderStatMeasure hn])
    measurableSet_Ioi

/-- Half-line second-moment formula for `maxOrderStatMeasure n μ`:
`∫ x in Ioi 0, x * (1 - cdf μ x ^ n) = (1 / 2) * ∫ x, x ^ 2 ∂maxOrderStatMeasure n μ`. -/
theorem integral_Ioi_mul_one_sub_cdf_pow {n : ℕ} (hn : 1 ≤ n) {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (h0 : μ (Set.Iio 0) = 0) (h2 : MemLp id 2 μ) :
    ∫ x in Set.Ioi 0, x * (1 - cdf μ x ^ n) =
      (1 / 2 : ℝ) * ∫ x, x ^ 2 ∂maxOrderStatMeasure n μ := by
  have _ := isProbabilityMeasure_maxOrderStatMeasure hn μ
  have h := (integrableOn_and_integral_Ioi_mul_survivalFun (maxOrderStatMeasure_Iio_zero hn h0)
    (integrable_sq_maxOrderStatMeasure n h2)).2
  rw [← h]
  refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
  rw [survivalFun_def, cdf_maxOrderStatMeasure hn]

/-- On `[0, ∞)`, `x ↦ x * (cdf μ x - cdf μ x ^ n)` is integrable on `(0, ∞)`. -/
theorem integrableOn_Ioi_mul_cdf_sub_cdf_pow {n : ℕ} (hn : 1 ≤ n) {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (h0 : μ (Set.Iio 0) = 0) (h2 : MemLp id 2 μ) :
    IntegrableOn (fun x : ℝ ↦ x * (cdf μ x - cdf μ x ^ n)) (Set.Ioi 0) := by
  have h1 := integrableOn_Ioi_mul_one_sub_cdf_pow hn h0 h2
  have h2' := integrableOn_Ioi_mul_survivalFun h0 h2
  refine (h1.sub h2').congr_fun (fun x _ ↦ ?_) measurableSet_Ioi
  dsimp only [Pi.sub_apply]
  rw [survivalFun_def]
  ring

/-- Half-line second-moment difference formula for `maxOrderStatMeasure n μ`:
`∫ x in Ioi 0, x * (cdf μ x - cdf μ x ^ n) =
  (1 / 2) * (∫ x, x ^ 2 ∂maxOrderStatMeasure n μ - ∫ x, x ^ 2 ∂μ)`. -/
theorem integral_Ioi_mul_cdf_sub_cdf_pow {n : ℕ} (hn : 1 ≤ n) {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (h0 : μ (Set.Iio 0) = 0) (h2 : MemLp id 2 μ) :
    ∫ x in Set.Ioi 0, x * (cdf μ x - cdf μ x ^ n) =
      (1 / 2 : ℝ) * (∫ x, x ^ 2 ∂maxOrderStatMeasure n μ - ∫ x, x ^ 2 ∂μ) := by
  have h1 := integrableOn_Ioi_mul_one_sub_cdf_pow hn h0 h2
  have h2' := integrableOn_Ioi_mul_survivalFun h0 h2
  have heq : ∫ x in Set.Ioi 0, x * (cdf μ x - cdf μ x ^ n) =
      ∫ x in Set.Ioi 0, (x * (1 - cdf μ x ^ n) - x * survivalFun μ x) :=
    setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ by rw [survivalFun_def]; ring
  rw [heq, integral_sub h1 h2', integral_Ioi_mul_one_sub_cdf_pow hn h0 h2,
    integral_Ioi_mul_survivalFun h0 h2]
  ring

/-- On `[0, ∞)`, `x ↦ x * survivalFun μ x ^ n` is integrable on `(0, ∞)`. -/
theorem integrableOn_Ioi_mul_survivalFun_pow {n : ℕ} (hn : 1 ≤ n) {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (h0 : μ (Set.Iio 0) = 0) (h2 : MemLp id 2 μ) :
    IntegrableOn (fun x : ℝ ↦ x * survivalFun μ x ^ n) (Set.Ioi 0) := by
  have _ := isProbabilityMeasure_minOrderStatMeasure hn μ
  have h := (integrableOn_and_integral_Ioi_mul_survivalFun (minOrderStatMeasure_Iio_zero n h0)
    (integrable_sq_minOrderStatMeasure n h2)).1
  exact h.congr_fun (fun x _ ↦ by dsimp only; rw [survivalFun_minOrderStatMeasure hn])
    measurableSet_Ioi

/-- Half-line second-moment formula for `minOrderStatMeasure n μ`:
`∫ x in Ioi 0, x * survivalFun μ x ^ n = (1 / 2) * ∫ x, x ^ 2 ∂minOrderStatMeasure n μ`. -/
theorem integral_Ioi_mul_survivalFun_pow {n : ℕ} (hn : 1 ≤ n) {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (h0 : μ (Set.Iio 0) = 0) (h2 : MemLp id 2 μ) :
    ∫ x in Set.Ioi 0, x * survivalFun μ x ^ n =
      (1 / 2 : ℝ) * ∫ x, x ^ 2 ∂minOrderStatMeasure n μ := by
  have _ := isProbabilityMeasure_minOrderStatMeasure hn μ
  have h := (integrableOn_and_integral_Ioi_mul_survivalFun (minOrderStatMeasure_Iio_zero n h0)
    (integrable_sq_minOrderStatMeasure n h2)).2
  rw [← h]
  refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
  rw [survivalFun_minOrderStatMeasure hn]

end MomentDifferences

/-! ### Order-statistic expansions of CRE, CE, WCRE, and WCE -/

section OrderStatExpansions

private lemma hasSum_of_tsum_ofReal_eq {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) {S : ℝ} (hS : 0 ≤ S)
    (ht : ∑' n : ℕ, ENNReal.ofReal (a n) = ENNReal.ofReal S) : HasSum a S := by
  have hsum : Summable a := by
    refine summable_of_sum_le (c := S) ha fun s ↦ ?_
    have hle : ENNReal.ofReal (∑ n ∈ s, a n) ≤ ENNReal.ofReal S := by
      rw [ENNReal.ofReal_sum_of_nonneg fun n _ ↦ ha n, ← ht]
      exact sum_le_tsum s
    exact (ENNReal.ofReal_le_ofReal_iff hS).mp hle
  have htsum_eq : ∑' n : ℕ, a n = S := by
    have hof := ENNReal.ofReal_tsum_of_nonneg ha hsum
    rw [ht] at hof
    exact (ENNReal.ofReal_eq_ofReal_iff (tsum_nonneg ha) hS).mp hof
  rw [← htsum_eq]
  exact hsum.hasSum

private lemma cdf_sub_cdf_pow_nonneg (μ : Measure ℝ) (k : ℕ) (x : ℝ) :
    0 ≤ cdf μ x - cdf μ x ^ (k + 1) := by
  refine sub_nonneg.mpr ?_
  simpa using pow_le_pow_of_le_one (cdf_nonneg μ x) (cdf_le_one μ x) (by omega : 1 ≤ k + 1)

private lemma survivalFun_sub_survivalFun_pow_nonneg (μ : Measure ℝ) (k : ℕ) (x : ℝ) :
    0 ≤ survivalFun μ x - survivalFun μ x ^ (k + 1) := by
  refine sub_nonneg.mpr ?_
  simpa using pow_le_pow_of_le_one (survivalFun_nonneg μ x) (survivalFun_le_one μ x)
    (by omega : 1 ≤ k + 1)

private lemma eCumulativeResidualEntropy_eq_tsum_lintegral (μ : Measure ℝ) :
    eCumulativeResidualEntropy μ =
      ∑' n : ℕ, ENNReal.ofReal (((n : ℝ) + 1) * ((n : ℝ) + 2))⁻¹ *
        ∫⁻ x, ENNReal.ofReal (cdf μ x - cdf μ x ^ (n + 2)) := by
  rw [eCumulativeResidualEntropy_def]
  have hpt : (fun x : ℝ ↦ ENNReal.ofReal (-survivalFun μ x * Real.log (survivalFun μ x))) =
      fun x ↦ ∑' n : ℕ, ENNReal.ofReal (1 / (((n : ℝ) + 1) * ((n : ℝ) + 2))) *
        ENNReal.ofReal (cdf μ x - cdf μ x ^ (n + 2)) := funext fun x ↦ by
    rw [survivalFun_def, ← tsum_ofReal_sub_pow_div_mul_succ (cdf_nonneg μ x) (cdf_le_one μ x)]
    exact tsum_congr fun n ↦ by rw [← ENNReal.ofReal_mul (by positivity)]
  have hmeas : ∀ n : ℕ, AEMeasurable (fun x : ℝ ↦
      ENNReal.ofReal (1 / (((n : ℝ) + 1) * ((n : ℝ) + 2))) *
        ENNReal.ofReal (cdf μ x - cdf μ x ^ (n + 2))) volume := fun n ↦
    (measurable_const.mul (ENNReal.measurable_ofReal.comp
      ((monotone_cdf μ).measurable.sub ((monotone_cdf μ).measurable.pow_const _)))).aemeasurable
  rw [hpt, lintegral_tsum hmeas]
  refine tsum_congr fun n ↦ ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, one_div]

/-- Extended-real Tonelli expansion of `eCumulativeResidualEntropy` for every measure `μ` on `ℝ`. -/
theorem hasSum_eCumulativeResidualEntropy_orderStat (μ : Measure ℝ) :
    HasSum (fun n : ℕ ↦ ENNReal.ofReal (((n : ℝ) + 1) * ((n : ℝ) + 2))⁻¹ *
      ∫⁻ x, ENNReal.ofReal (cdf μ x - cdf μ x ^ (n + 2))) (eCumulativeResidualEntropy μ) := by
  rw [eCumulativeResidualEntropy_eq_tsum_lintegral]
  exact CompleteLattice.summable.hasSum

/-- Extended-real sum expansion of `eCumulativeResidualEntropy` for every measure `μ` on `ℝ`. -/
theorem eCumulativeResidualEntropy_eq_tsum_orderStat (μ : Measure ℝ) :
    eCumulativeResidualEntropy μ =
      ∑' n : ℕ, ENNReal.ofReal (((n : ℝ) + 1) * ((n : ℝ) + 2))⁻¹ *
        ∫⁻ x, ENNReal.ofReal (cdf μ x - cdf μ x ^ (n + 2)) :=
  (hasSum_eCumulativeResidualEntropy_orderStat μ).tsum_eq.symm

/-- General `ℝ`-line order-statistic expansion of `cumulativeResidualEntropy` for an integrable
probability law with finite CRE (`eCumulativeResidualEntropy μ ≠ ⊤`). -/
theorem hasSum_cumulativeResidualEntropy_orderStat {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint : Integrable id μ) (hfin : eCumulativeResidualEntropy μ ≠ ⊤) :
    HasSum (fun n : ℕ ↦ (1 / (((n : ℝ) + 1) * ((n : ℝ) + 2))) *
        (∫ x, x ∂maxOrderStatMeasure (n + 2) μ - ∫ x, x ∂μ))
      (cumulativeResidualEntropy μ) := by
  refine hasSum_of_tsum_ofReal_eq ?_ (cumulativeResidualEntropy_nonneg μ) ?_
  · intro n
    rw [(integral_maxOrderStatMeasure_sub_integral (by omega : 1 ≤ n + 2) hint).2]
    exact mul_nonneg (by positivity)
      (integral_nonneg fun x ↦ cdf_sub_cdf_pow_nonneg μ (n + 1) x)
  · rw [ofReal_cumulativeResidualEntropy hfin, eCumulativeResidualEntropy_eq_tsum_lintegral]
    refine tsum_congr fun n ↦ ?_
    obtain ⟨hi, heq⟩ := integral_maxOrderStatMeasure_sub_integral (by omega : 1 ≤ n + 2) hint
    rw [← one_div, heq, ← ofReal_integral_eq_lintegral_ofReal hi
      (ae_of_all _ fun x ↦ cdf_sub_cdf_pow_nonneg μ (n + 1) x),
      ← ENNReal.ofReal_mul (by positivity)]

/-- Sum form of `hasSum_cumulativeResidualEntropy_orderStat`. -/
theorem cumulativeResidualEntropy_eq_tsum_orderStat {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint : Integrable id μ) (hfin : eCumulativeResidualEntropy μ ≠ ⊤) :
    cumulativeResidualEntropy μ =
      ∑' n : ℕ, (1 / (((n : ℝ) + 1) * ((n : ℝ) + 2))) *
        (∫ x, x ∂maxOrderStatMeasure (n + 2) μ - ∫ x, x ∂μ) :=
  (hasSum_cumulativeResidualEntropy_orderStat hint hfin).tsum_eq.symm

/-- Order-statistic expansion of `cumulativeResidualEntropy` for laws with finite second moment. -/
theorem hasSum_cumulativeResidualEntropy_orderStat_of_memLp_two {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (h2 : MemLp id 2 μ) :
    HasSum (fun n : ℕ ↦ (1 / (((n : ℝ) + 1) * ((n : ℝ) + 2))) *
        (∫ x, x ∂maxOrderStatMeasure (n + 2) μ - ∫ x, x ∂μ))
      (cumulativeResidualEntropy μ) :=
  hasSum_cumulativeResidualEntropy_orderStat (h2.integrable one_le_two)
    (eCumulativeResidualEntropy_ne_top_of_memLp_two h2)

/-- Sum form of `hasSum_cumulativeResidualEntropy_orderStat_of_memLp_two`. -/
theorem cumulativeResidualEntropy_eq_tsum_orderStat_of_memLp_two {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (h2 : MemLp id 2 μ) :
    cumulativeResidualEntropy μ =
      ∑' n : ℕ, (1 / (((n : ℝ) + 1) * ((n : ℝ) + 2))) *
        (∫ x, x ∂maxOrderStatMeasure (n + 2) μ - ∫ x, x ∂μ) :=
  (hasSum_cumulativeResidualEntropy_orderStat_of_memLp_two h2).tsum_eq.symm

/-- 1-indexed variant of `hasSum_cumulativeResidualEntropy_orderStat`
(guarded to `0` at `n = 0`). -/
theorem hasSum_cumulativeResidualEntropy_orderStat_nat {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint : Integrable id μ) (hfin : eCumulativeResidualEntropy μ ≠ ⊤) :
    HasSum (fun n : ℕ ↦ if n = 0 then (0 : ℝ) else
        (1 / ((n : ℝ) * ((n : ℝ) + 1))) *
          (∫ x, x ∂maxOrderStatMeasure (n + 1) μ - ∫ x, x ∂μ))
      (cumulativeResidualEntropy μ) :=
  hasSum_ite_zero_nat
    ((hasSum_cumulativeResidualEntropy_orderStat hint hfin).congr_fun fun n ↦ by push_cast; ring)

/-- Separated order-statistic expansion of `CRE μ + E[X]` for integrable probability laws with
finite CRE. -/
theorem hasSum_cumulativeResidualEntropy_orderStat_add_mean {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (hint : Integrable id μ) (hfin : eCumulativeResidualEntropy μ ≠ ⊤) :
    HasSum (fun n : ℕ ↦ (1 / (((n : ℝ) + 1) * ((n : ℝ) + 2))) *
        ∫ x, x ∂maxOrderStatMeasure (n + 2) μ)
      (cumulativeResidualEntropy μ + ∫ x, x ∂μ) := by
  have hmean : HasSum (fun n : ℕ ↦ (1 / (((n : ℝ) + 1) * ((n : ℝ) + 2))) * ∫ x, x ∂μ)
      (∫ x, x ∂μ) := by
    simpa using hasSum_one_div_mul_succ.mul_right (∫ x, x ∂μ)
  exact ((hasSum_cumulativeResidualEntropy_orderStat hint hfin).add hmean).congr_fun
    fun n ↦ by ring

/-- Sum form of the separated CRE expansion:
`CRE μ = (∑' n, (1 / ((n + 1) * (n + 2))) * E[X_{n+2:n+2}]) - E[X]`. -/
theorem cumulativeResidualEntropy_eq_tsum_sub_mean {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (hint : Integrable id μ) (hfin : eCumulativeResidualEntropy μ ≠ ⊤) :
    cumulativeResidualEntropy μ =
      (∑' n : ℕ, (1 / (((n : ℝ) + 1) * ((n : ℝ) + 2))) *
        ∫ x, x ∂maxOrderStatMeasure (n + 2) μ) - ∫ x, x ∂μ := by
  linarith [(hasSum_cumulativeResidualEntropy_orderStat_add_mean hint hfin).tsum_eq]

/-- Telescoping form of `cumulativeResidualEntropy_eq_tsum_sub_mean`:
`CRE μ = (∑' n, (1 / (n + 1) - 1 / (n + 2)) * E[X_{n+2:n+2}]) - E[X]`. -/
theorem cumulativeResidualEntropy_eq_tsum_sub_inv {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (hint : Integrable id μ) (hfin : eCumulativeResidualEntropy μ ≠ ⊤) :
    cumulativeResidualEntropy μ =
      (∑' n : ℕ, (1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 2)) *
        ∫ x, x ∂maxOrderStatMeasure (n + 2) μ) - ∫ x, x ∂μ := by
  rw [cumulativeResidualEntropy_eq_tsum_sub_mean hint hfin]
  simp_rw [← one_div_mul_succ_eq_sub]

/-- 1-indexed separated CRE expansion (guarded to `0` at `n = 0`):
`HasSum (fun n ↦ if n = 0 then 0 else (1 / (n * (n + 1))) * E[X_{n+1:n+1}]) (CRE μ + E[X])`. -/
theorem hasSum_cumulativeResidualEntropy_orderStat_nat_add_mean {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (hint : Integrable id μ) (hfin : eCumulativeResidualEntropy μ ≠ ⊤) :
    HasSum (fun n : ℕ ↦ if n = 0 then (0 : ℝ) else
        (1 / ((n : ℝ) * ((n : ℝ) + 1))) * ∫ x, x ∂maxOrderStatMeasure (n + 1) μ)
      (cumulativeResidualEntropy μ + ∫ x, x ∂μ) :=
  hasSum_ite_zero_nat
    ((hasSum_cumulativeResidualEntropy_orderStat_add_mean hint hfin).congr_fun
      fun n ↦ by push_cast; ring)

/-- Half-line tail-integral form of `hasSum_cumulativeResidualEntropy_orderStat_add_mean` on
`[0, ∞)`. -/
theorem hasSum_cumulativeResidualEntropy_Ioi_of_nonneg {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h0 : μ (Set.Iio 0) = 0) (hint : Integrable id μ) (hfin : eCumulativeResidualEntropy μ ≠ ⊤) :
    HasSum (fun n : ℕ ↦ (1 / (((n : ℝ) + 1) * ((n : ℝ) + 2))) *
        ∫ x in Set.Ioi 0, (1 - cdf μ x ^ (n + 2)))
      (cumulativeResidualEntropy μ + ∫ x, x ∂μ) := by
  refine (hasSum_cumulativeResidualEntropy_orderStat_add_mean hint hfin).congr_fun fun n ↦ ?_
  rw [integral_Ioi_one_sub_cdf_pow (by omega : 1 ≤ n + 2) h0 hint]

/-- Finite-prefix lower bound on `CRE μ + E[X]` for `[0, ∞)`-supported laws. -/
theorem sum_range_le_cumulativeResidualEntropy_add_mean {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (h0 : μ (Set.Iio 0) = 0) (hint : Integrable id μ)
    (hfin : eCumulativeResidualEntropy μ ≠ ⊤) (m : ℕ) :
    ∑ n ∈ Finset.range m, (1 / (((n : ℝ) + 1) * ((n : ℝ) + 2))) *
        ∫ x, x ∂maxOrderStatMeasure (n + 2) μ ≤
      cumulativeResidualEntropy μ + ∫ x, x ∂μ := by
  refine sum_le_hasSum (Finset.range m) (fun n _ ↦ mul_nonneg (by positivity) ?_)
    (hasSum_cumulativeResidualEntropy_orderStat_add_mean hint hfin)
  rw [← integral_Ioi_one_sub_cdf_pow (by omega : 1 ≤ n + 2) h0 hint]
  exact setIntegral_nonneg measurableSet_Ioi fun x _ ↦
    sub_nonneg.mpr (pow_le_one₀ (cdf_nonneg μ x) (cdf_le_one μ x))

/-- Finite-prefix lower bound `∑_{n<m} E[X_{n+2:n+2}] / ((n+1)*(n+2)) - E[X] ≤ CRE μ`. -/
theorem sum_range_sub_mean_le_cumulativeResidualEntropy {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (h0 : μ (Set.Iio 0) = 0) (hint : Integrable id μ)
    (hfin : eCumulativeResidualEntropy μ ≠ ⊤) (m : ℕ) :
    ∑ n ∈ Finset.range m, (1 / (((n : ℝ) + 1) * ((n : ℝ) + 2))) *
        ∫ x, x ∂maxOrderStatMeasure (n + 2) μ - ∫ x, x ∂μ ≤
      cumulativeResidualEntropy μ :=
  sub_le_iff_le_add.mpr (sum_range_le_cumulativeResidualEntropy_add_mean h0 hint hfin m)

private lemma eCumulativeEntropy_eq_tsum_lintegral (μ : Measure ℝ) :
    eCumulativeEntropy μ =
      ∑' n : ℕ, ENNReal.ofReal (((n : ℝ) + 1) * ((n : ℝ) + 2))⁻¹ *
        ∫⁻ x, ENNReal.ofReal (survivalFun μ x - survivalFun μ x ^ (n + 2)) := by
  rw [eCumulativeEntropy_def]
  have hpt : (fun x : ℝ ↦ ENNReal.ofReal (-cdf μ x * Real.log (cdf μ x))) =
      fun x ↦ ∑' n : ℕ, ENNReal.ofReal (1 / (((n : ℝ) + 1) * ((n : ℝ) + 2))) *
        ENNReal.ofReal (survivalFun μ x - survivalFun μ x ^ (n + 2)) := funext fun x ↦ by
    have h1S : 1 - survivalFun μ x = cdf μ x := by rw [survivalFun_def]; ring
    have ht := tsum_ofReal_sub_pow_div_mul_succ (survivalFun_nonneg μ x) (survivalFun_le_one μ x)
    rw [h1S] at ht
    rw [← ht]
    exact tsum_congr fun n ↦ by rw [← ENNReal.ofReal_mul (by positivity)]
  have hmeas : ∀ n : ℕ, AEMeasurable (fun x : ℝ ↦
      ENNReal.ofReal (1 / (((n : ℝ) + 1) * ((n : ℝ) + 2))) *
        ENNReal.ofReal (survivalFun μ x - survivalFun μ x ^ (n + 2))) volume := fun n ↦
    (measurable_const.mul (ENNReal.measurable_ofReal.comp
      ((measurable_survivalFun μ).sub ((measurable_survivalFun μ).pow_const _)))).aemeasurable
  rw [hpt, lintegral_tsum hmeas]
  refine tsum_congr fun n ↦ ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, one_div]

/-- Extended-real Tonelli expansion of `eCumulativeEntropy` for every measure `μ` on `ℝ`. -/
theorem hasSum_eCumulativeEntropy_orderStat (μ : Measure ℝ) :
    HasSum (fun n : ℕ ↦ ENNReal.ofReal (((n : ℝ) + 1) * ((n : ℝ) + 2))⁻¹ *
      ∫⁻ x, ENNReal.ofReal (survivalFun μ x - survivalFun μ x ^ (n + 2)))
      (eCumulativeEntropy μ) := by
  rw [eCumulativeEntropy_eq_tsum_lintegral]
  exact CompleteLattice.summable.hasSum

/-- Extended-real sum expansion of `eCumulativeEntropy` for every measure `μ` on `ℝ`. -/
theorem eCumulativeEntropy_eq_tsum_orderStat (μ : Measure ℝ) :
    eCumulativeEntropy μ =
      ∑' n : ℕ, ENNReal.ofReal (((n : ℝ) + 1) * ((n : ℝ) + 2))⁻¹ *
        ∫⁻ x, ENNReal.ofReal (survivalFun μ x - survivalFun μ x ^ (n + 2)) :=
  (hasSum_eCumulativeEntropy_orderStat μ).tsum_eq.symm

private lemma tsum_setLIntegral_survivalFun_pow_add_eCE {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (h0 : μ (Set.Iio 0) = 0) :
    (∑' n : ℕ, ENNReal.ofReal (1 / (((n : ℝ) + 1) * ((n : ℝ) + 2))) *
        ∫⁻ x in Set.Ioi 0, ENNReal.ofReal (survivalFun μ x ^ (n + 2))) +
        eCumulativeEntropy μ =
      ∫⁻ x in Set.Ioi 0, ENNReal.ofReal (survivalFun μ x) := by
  rw [eCumulativeEntropy_eq_setLIntegral_Ioi h0]
  have hmeas_sum : ∀ n : ℕ, AEMeasurable (fun x : ℝ ↦
      ENNReal.ofReal (1 / (((n : ℝ) + 1) * ((n : ℝ) + 2))) *
        ENNReal.ofReal (survivalFun μ x ^ (n + 2))) (volume.restrict (Set.Ioi 0)) := fun n ↦
    (measurable_const.mul (ENNReal.measurable_ofReal.comp
      ((measurable_survivalFun μ).pow_const _))).aemeasurable
  have hmeas_ce : AEMeasurable (fun x : ℝ ↦ ENNReal.ofReal (-cdf μ x * Real.log (cdf μ x)))
      (volume.restrict (Set.Ioi 0)) :=
    (ENNReal.measurable_ofReal.comp
      (Real.continuous_negMulLog.measurable.comp (monotone_cdf μ).measurable)).aemeasurable
  have hpt : ∀ x : ℝ, (∑' n : ℕ, ENNReal.ofReal (1 / (((n : ℝ) + 1) * ((n : ℝ) + 2))) *
        ENNReal.ofReal (survivalFun μ x ^ (n + 2))) +
        ENNReal.ofReal (-cdf μ x * Real.log (cdf μ x)) =
      ENNReal.ofReal (survivalFun μ x) := fun x ↦ by
    have h := tsum_ofReal_one_sub_pow_div_mul_succ_add (cdf_nonneg μ x) (cdf_le_one μ x)
    simp only [← survivalFun_def] at h
    rw [← h]
    congr 1
    exact tsum_congr fun n ↦ by rw [← ENNReal.ofReal_mul (by positivity)]
  have hpull : ∀ n : ℕ, ENNReal.ofReal (1 / (((n : ℝ) + 1) * ((n : ℝ) + 2))) *
      ∫⁻ x in Set.Ioi 0, ENNReal.ofReal (survivalFun μ x ^ (n + 2)) =
      ∫⁻ x in Set.Ioi 0, ENNReal.ofReal (1 / (((n : ℝ) + 1) * ((n : ℝ) + 2))) *
        ENNReal.ofReal (survivalFun μ x ^ (n + 2)) := fun n ↦
    (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
  simp_rw [hpull]
  rw [← lintegral_tsum hmeas_sum, ← lintegral_add_right' _ hmeas_ce]
  exact setLIntegral_congr_fun measurableSet_Ioi fun x _ ↦ hpt x

/-- For a `[0, ∞)`-supported probability law `μ`, finite mean (`Integrable id μ`) implies finite
cumulative entropy (`eCumulativeEntropy μ ≠ ⊤`). -/
theorem eCumulativeEntropy_ne_top_of_integrable_of_nonneg {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (h0 : μ (Set.Iio 0) = 0) (hint : Integrable id μ) :
    eCumulativeEntropy μ ≠ ⊤ := by
  have hle : eCumulativeEntropy μ ≤ ∫⁻ x in Set.Ioi 0, ENNReal.ofReal (survivalFun μ x) := by
    rw [← tsum_setLIntegral_survivalFun_pow_add_eCE h0]
    exact le_add_self
  have hfin : ∫⁻ x in Set.Ioi 0, ENNReal.ofReal (survivalFun μ x) ≠ ⊤ :=
    (lintegral_ofReal_ne_top_iff_integrable (measurable_survivalFun μ).aestronglyMeasurable
      (ae_of_all _ fun x ↦ survivalFun_nonneg μ x)).mpr (integrableOn_survivalFun_Ioi_zero hint)
  exact ne_top_of_le_ne_top hfin hle

/-- On `[0, ∞)`, `cumulativeEntropy μ` is bounded above by the mean `∫ x, x ∂μ`. -/
theorem cumulativeEntropy_le_integral_of_nonneg {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h0 : μ (Set.Iio 0) = 0) (hint : Integrable id μ) :
    cumulativeEntropy μ ≤ ∫ x, x ∂μ := by
  have hle : eCumulativeEntropy μ ≤ ∫⁻ x in Set.Ioi 0, ENNReal.ofReal (survivalFun μ x) := by
    rw [← tsum_setLIntegral_survivalFun_pow_add_eCE h0]
    exact le_add_self
  have hfin : ∫⁻ x in Set.Ioi 0, ENNReal.ofReal (survivalFun μ x) ≠ ⊤ :=
    (lintegral_ofReal_ne_top_iff_integrable (measurable_survivalFun μ).aestronglyMeasurable
      (ae_of_all _ fun x ↦ survivalFun_nonneg μ x)).mpr (integrableOn_survivalFun_Ioi_zero hint)
  rw [cumulativeEntropy_eq_toReal_eCumulativeEntropy,
    ← integral_survivalFun_Ioi_zero_eq_integral h0 hint,
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun x ↦ survivalFun_nonneg μ x)
      (measurable_survivalFun μ).aestronglyMeasurable]
  exact ENNReal.toReal_mono hfin hle

/-- Order-statistic expansion of `∫ x, x ∂μ - cumulativeEntropy μ` for `[0, ∞)`-supported
integrable probability laws (requiring only `Integrable id μ`). -/
theorem hasSum_cumulativeEntropy_orderStat_of_nonneg {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h0 : μ (Set.Iio 0) = 0) (hint : Integrable id μ) :
    HasSum (fun n : ℕ ↦ (1 / (((n : ℝ) + 1) * ((n : ℝ) + 2))) *
        ∫ x, x ∂minOrderStatMeasure (n + 2) μ)
      (∫ x, x ∂μ - cumulativeEntropy μ) := by
  have hce_fin := eCumulativeEntropy_ne_top_of_integrable_of_nonneg h0 hint
  have hce_le := cumulativeEntropy_le_integral_of_nonneg h0 hint
  have htsum_eq : ∑' n : ℕ, ENNReal.ofReal ((1 / (((n : ℝ) + 1) * ((n : ℝ) + 2))) *
        ∫ x, x ∂minOrderStatMeasure (n + 2) μ) =
      ENNReal.ofReal (∫ x, x ∂μ - cumulativeEntropy μ) := by
    have hton := tsum_setLIntegral_survivalFun_pow_add_eCE h0
    have hrhs : ∫⁻ x in Set.Ioi 0, ENNReal.ofReal (survivalFun μ x) =
        ENNReal.ofReal (∫ x, x ∂μ) := by
      rw [← integral_survivalFun_Ioi_zero_eq_integral h0 hint,
        ← ofReal_integral_eq_lintegral_ofReal (integrableOn_survivalFun_Ioi_zero hint)
          (ae_of_all _ fun x ↦ survivalFun_nonneg μ x)]
    have hlhs : ∑' n : ℕ, ENNReal.ofReal (1 / (((n : ℝ) + 1) * ((n : ℝ) + 2))) *
          ∫⁻ x in Set.Ioi 0, ENNReal.ofReal (survivalFun μ x ^ (n + 2)) =
        ∑' n : ℕ, ENNReal.ofReal ((1 / (((n : ℝ) + 1) * ((n : ℝ) + 2))) *
          ∫ x, x ∂minOrderStatMeasure (n + 2) μ) := by
      refine tsum_congr fun n ↦ ?_
      rw [← integral_Ioi_survivalFun_pow (by omega : 1 ≤ n + 2) h0 hint,
        ← ofReal_integral_eq_lintegral_ofReal
          (integrableOn_Ioi_survivalFun_pow (by omega : 1 ≤ n + 2) hint)
          (ae_of_all _ fun x ↦ pow_nonneg (survivalFun_nonneg μ x) _),
        ← ENNReal.ofReal_mul (by positivity)]
    rw [hrhs, hlhs, ← ofReal_cumulativeEntropy hce_fin] at hton
    have hsub := congrArg (· - ENNReal.ofReal (cumulativeEntropy μ)) hton
    rw [ENNReal.add_sub_cancel_right ENNReal.ofReal_ne_top,
      ← ENNReal.ofReal_sub _ (cumulativeEntropy_nonneg μ)] at hsub
    exact hsub
  refine hasSum_of_tsum_ofReal_eq (fun n ↦ mul_nonneg (by positivity) ?_)
    (sub_nonneg.mpr hce_le) htsum_eq
  rw [← integral_Ioi_survivalFun_pow (by omega : 1 ≤ n + 2) h0 hint]
  exact setIntegral_nonneg measurableSet_Ioi fun x _ ↦ pow_nonneg (survivalFun_nonneg μ x) _

/-- Sum form of the `[0, ∞)` CE expansion:
`CE μ = E[X] - ∑' n, (1 / ((n + 1) * (n + 2))) * E[X_{1:n+2}]`. -/
theorem cumulativeEntropy_eq_sub_tsum_of_nonneg {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h0 : μ (Set.Iio 0) = 0) (hint : Integrable id μ) :
    cumulativeEntropy μ =
      ∫ x, x ∂μ - ∑' n : ℕ, (1 / (((n : ℝ) + 1) * ((n : ℝ) + 2))) *
        ∫ x, x ∂minOrderStatMeasure (n + 2) μ := by
  linarith [(hasSum_cumulativeEntropy_orderStat_of_nonneg h0 hint).tsum_eq]

/-- Telescoping form of the `[0, ∞)` CE expansion:
`CE μ = E[X] - ∑' n, (1 / (n + 1) - 1 / (n + 2)) * E[X_{1:n+2}]`. -/
theorem cumulativeEntropy_eq_sub_tsum_sub_inv_of_nonneg {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h0 : μ (Set.Iio 0) = 0) (hint : Integrable id μ) :
    cumulativeEntropy μ =
      ∫ x, x ∂μ - ∑' n : ℕ, (1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 2)) *
        ∫ x, x ∂minOrderStatMeasure (n + 2) μ := by
  rw [cumulativeEntropy_eq_sub_tsum_of_nonneg h0 hint]
  simp_rw [← one_div_mul_succ_eq_sub]

/-- 1-indexed `[0, ∞)` CE expansion (guarded to `0` at `n = 0`). -/
theorem hasSum_cumulativeEntropy_orderStat_nat_of_nonneg {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (h0 : μ (Set.Iio 0) = 0) (hint : Integrable id μ) :
    HasSum (fun n : ℕ ↦ if n = 0 then (0 : ℝ) else
        (1 / ((n : ℝ) * ((n : ℝ) + 1))) * ∫ x, x ∂minOrderStatMeasure (n + 1) μ)
      (∫ x, x ∂μ - cumulativeEntropy μ) :=
  hasSum_ite_zero_nat
    ((hasSum_cumulativeEntropy_orderStat_of_nonneg h0 hint).congr_fun fun n ↦ by push_cast; ring)

/-- Finite-prefix upper bound on `cumulativeEntropy μ` for `[0, ∞)`-supported laws. -/
theorem cumulativeEntropy_le_sub_sum_range {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h0 : μ (Set.Iio 0) = 0) (hint : Integrable id μ) (m : ℕ) :
    cumulativeEntropy μ ≤
      ∫ x, x ∂μ - ∑ n ∈ Finset.range m, (1 / (((n : ℝ) + 1) * ((n : ℝ) + 2))) *
        ∫ x, x ∂minOrderStatMeasure (n + 2) μ := by
  have hs := hasSum_cumulativeEntropy_orderStat_of_nonneg h0 hint
  have hle : ∑ n ∈ Finset.range m, (1 / (((n : ℝ) + 1) * ((n : ℝ) + 2))) *
      ∫ x, x ∂minOrderStatMeasure (n + 2) μ ≤ ∫ x, x ∂μ - cumulativeEntropy μ := by
    refine sum_le_hasSum (Finset.range m) (fun n _ ↦ mul_nonneg (by positivity) ?_) hs
    rw [← integral_Ioi_survivalFun_pow (by omega : 1 ≤ n + 2) h0 hint]
    exact setIntegral_nonneg measurableSet_Ioi fun x _ ↦ pow_nonneg (survivalFun_nonneg μ x) _
  linarith

/-- General `ℝ`-line order-statistic expansion of `cumulativeEntropy` for an integrable
probability law with finite CE (`eCumulativeEntropy μ ≠ ⊤`). -/
theorem hasSum_cumulativeEntropy_orderStat {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint : Integrable id μ) (hfin : eCumulativeEntropy μ ≠ ⊤) :
    HasSum (fun n : ℕ ↦ (1 / (((n : ℝ) + 1) * ((n : ℝ) + 2))) *
        (∫ x, x ∂μ - ∫ x, x ∂minOrderStatMeasure (n + 2) μ))
      (cumulativeEntropy μ) := by
  refine hasSum_of_tsum_ofReal_eq ?_ (cumulativeEntropy_nonneg μ) ?_
  · intro n
    rw [(integral_sub_integral_minOrderStatMeasure (by omega : 1 ≤ n + 2) hint).2]
    exact mul_nonneg (by positivity)
      (integral_nonneg fun x ↦ survivalFun_sub_survivalFun_pow_nonneg μ (n + 1) x)
  · rw [ofReal_cumulativeEntropy hfin, eCumulativeEntropy_eq_tsum_lintegral]
    refine tsum_congr fun n ↦ ?_
    obtain ⟨hi, heq⟩ := integral_sub_integral_minOrderStatMeasure (by omega : 1 ≤ n + 2) hint
    rw [← one_div, heq, ← ofReal_integral_eq_lintegral_ofReal hi
      (ae_of_all _ fun x ↦ survivalFun_sub_survivalFun_pow_nonneg μ (n + 1) x),
      ← ENNReal.ofReal_mul (by positivity)]

/-- Sum form of `hasSum_cumulativeEntropy_orderStat`. -/
theorem cumulativeEntropy_eq_tsum_orderStat {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint : Integrable id μ) (hfin : eCumulativeEntropy μ ≠ ⊤) :
    cumulativeEntropy μ =
      ∑' n : ℕ, (1 / (((n : ℝ) + 1) * ((n : ℝ) + 2))) *
        (∫ x, x ∂μ - ∫ x, x ∂minOrderStatMeasure (n + 2) μ) :=
  (hasSum_cumulativeEntropy_orderStat hint hfin).tsum_eq.symm

/-- Order-statistic expansion of `cumulativeEntropy` for laws with finite second moment. -/
theorem hasSum_cumulativeEntropy_orderStat_of_memLp_two {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (h2 : MemLp id 2 μ) :
    HasSum (fun n : ℕ ↦ (1 / (((n : ℝ) + 1) * ((n : ℝ) + 2))) *
        (∫ x, x ∂μ - ∫ x, x ∂minOrderStatMeasure (n + 2) μ))
      (cumulativeEntropy μ) :=
  hasSum_cumulativeEntropy_orderStat (h2.integrable one_le_two)
    (eCumulativeEntropy_ne_top_of_memLp_two h2)

/-- Sum form of `hasSum_cumulativeEntropy_orderStat_of_memLp_two`. -/
theorem cumulativeEntropy_eq_tsum_orderStat_of_memLp_two {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (h2 : MemLp id 2 μ) :
    cumulativeEntropy μ =
      ∑' n : ℕ, (1 / (((n : ℝ) + 1) * ((n : ℝ) + 2))) *
        (∫ x, x ∂μ - ∫ x, x ∂minOrderStatMeasure (n + 2) μ) :=
  (hasSum_cumulativeEntropy_orderStat_of_memLp_two h2).tsum_eq.symm

/-- 1-indexed variant of `hasSum_cumulativeEntropy_orderStat` (guarded to `0` at `n = 0`). -/
theorem hasSum_cumulativeEntropy_orderStat_nat {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint : Integrable id μ) (hfin : eCumulativeEntropy μ ≠ ⊤) :
    HasSum (fun n : ℕ ↦ if n = 0 then (0 : ℝ) else
        (1 / ((n : ℝ) * ((n : ℝ) + 1))) *
          (∫ x, x ∂μ - ∫ x, x ∂minOrderStatMeasure (n + 1) μ))
      (cumulativeEntropy μ) :=
  hasSum_ite_zero_nat
    ((hasSum_cumulativeEntropy_orderStat hint hfin).congr_fun fun n ↦ by push_cast; ring)

/-- Order-statistic range expansion of `cumulativeResidualEntropy μ + cumulativeEntropy μ` for
general integrable probability laws on `ℝ` with finite CRE and CE. -/
theorem hasSum_cumulativeResidualEntropy_add_cumulativeEntropy {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (hint : Integrable id μ)
    (hCRE : eCumulativeResidualEntropy μ ≠ ⊤) (hCE : eCumulativeEntropy μ ≠ ⊤) :
    HasSum (fun n : ℕ ↦ (1 / (((n : ℝ) + 1) * ((n : ℝ) + 2))) *
        (∫ x, x ∂maxOrderStatMeasure (n + 2) μ - ∫ x, x ∂minOrderStatMeasure (n + 2) μ))
      (cumulativeResidualEntropy μ + cumulativeEntropy μ) :=
  ((hasSum_cumulativeResidualEntropy_orderStat hint hCRE).add
    (hasSum_cumulativeEntropy_orderStat hint hCE)).congr_fun fun n ↦ by ring

/-- Sum form of `hasSum_cumulativeResidualEntropy_add_cumulativeEntropy`. -/
theorem cumulativeResidualEntropy_add_cumulativeEntropy_eq_tsum {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (hint : Integrable id μ)
    (hCRE : eCumulativeResidualEntropy μ ≠ ⊤) (hCE : eCumulativeEntropy μ ≠ ⊤) :
    cumulativeResidualEntropy μ + cumulativeEntropy μ =
      ∑' n : ℕ, (1 / (((n : ℝ) + 1) * ((n : ℝ) + 2))) *
        (∫ x, x ∂maxOrderStatMeasure (n + 2) μ - ∫ x, x ∂minOrderStatMeasure (n + 2) μ) :=
  (hasSum_cumulativeResidualEntropy_add_cumulativeEntropy hint hCRE hCE).tsum_eq.symm

/-- Order-statistic range expansion of `CRE μ + CE μ` under finite second moment
(`MemLp id 2 μ`). -/
theorem hasSum_cumulativeResidualEntropy_add_cumulativeEntropy_of_memLp_two {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (h2 : MemLp id 2 μ) :
    HasSum (fun n : ℕ ↦ (1 / (((n : ℝ) + 1) * ((n : ℝ) + 2))) *
        (∫ x, x ∂maxOrderStatMeasure (n + 2) μ - ∫ x, x ∂minOrderStatMeasure (n + 2) μ))
      (cumulativeResidualEntropy μ + cumulativeEntropy μ) :=
  hasSum_cumulativeResidualEntropy_add_cumulativeEntropy (h2.integrable one_le_two)
    (eCumulativeResidualEntropy_ne_top_of_memLp_two h2)
    (eCumulativeEntropy_ne_top_of_memLp_two h2)

/-- Sum form of `hasSum_cumulativeResidualEntropy_add_cumulativeEntropy_of_memLp_two`. -/
theorem cumulativeResidualEntropy_add_cumulativeEntropy_eq_tsum_of_memLp_two {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (h2 : MemLp id 2 μ) :
    cumulativeResidualEntropy μ + cumulativeEntropy μ =
      ∑' n : ℕ, (1 / (((n : ℝ) + 1) * ((n : ℝ) + 2))) *
        (∫ x, x ∂maxOrderStatMeasure (n + 2) μ - ∫ x, x ∂minOrderStatMeasure (n + 2) μ) :=
  (hasSum_cumulativeResidualEntropy_add_cumulativeEntropy_of_memLp_two h2).tsum_eq.symm

/-- 1-indexed range expansion of `CRE μ + CE μ` under finite second moment
(guarded to `0` at `n = 0`). -/
theorem hasSum_cumulativeResidualEntropy_add_cumulativeEntropy_nat_of_memLp_two {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (h2 : MemLp id 2 μ) :
    HasSum (fun n : ℕ ↦ if n = 0 then (0 : ℝ) else
        (1 / ((n : ℝ) * ((n : ℝ) + 1))) *
          (∫ x, x ∂maxOrderStatMeasure (n + 1) μ - ∫ x, x ∂minOrderStatMeasure (n + 1) μ))
      (cumulativeResidualEntropy μ + cumulativeEntropy μ) :=
  hasSum_ite_zero_nat
    ((hasSum_cumulativeResidualEntropy_add_cumulativeEntropy_of_memLp_two h2).congr_fun
      fun n ↦ by push_cast; ring)

private lemma eWeightedCumulativeResidualEntropy_eq_tsum_lintegral (μ : Measure ℝ) :
    eWeightedCumulativeResidualEntropy μ =
      ∑' n : ℕ, ENNReal.ofReal (1 / (((n : ℝ) + 1) * ((n : ℝ) + 2))) *
        ∫⁻ x in Set.Ioi 0, ENNReal.ofReal (x * (cdf μ x - cdf μ x ^ (n + 2))) := by
  rw [eWeightedCumulativeResidualEntropy_def]
  have hmeas : ∀ n : ℕ, AEMeasurable (fun x : ℝ ↦
      ENNReal.ofReal (1 / (((n : ℝ) + 1) * ((n : ℝ) + 2))) *
        ENNReal.ofReal (x * (cdf μ x - cdf μ x ^ (n + 2)))) (volume.restrict (Set.Ioi 0)) := fun n ↦
    (measurable_const.mul (ENNReal.measurable_ofReal.comp (measurable_id.mul
      ((monotone_cdf μ).measurable.sub ((monotone_cdf μ).measurable.pow_const _))))).aemeasurable
  have hcongr : ∫⁻ x in Set.Ioi 0,
      ENNReal.ofReal (x * (-survivalFun μ x * Real.log (survivalFun μ x))) =
      ∫⁻ x in Set.Ioi 0, ∑' n : ℕ,
        ENNReal.ofReal (1 / (((n : ℝ) + 1) * ((n : ℝ) + 2))) *
          ENNReal.ofReal (x * (cdf μ x - cdf μ x ^ (n + 2))) := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ ?_
    rw [ENNReal.ofReal_mul hx.le, survivalFun_def,
      ← tsum_ofReal_sub_pow_div_mul_succ (cdf_nonneg μ x) (cdf_le_one μ x),
      ← ENNReal.tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    rw [← ENNReal.ofReal_mul hx.le, ← ENNReal.ofReal_mul (by positivity)]
    congr 1; ring
  rw [hcongr, lintegral_tsum hmeas]
  exact tsum_congr fun n ↦ lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

/-- Order-statistic second-moment difference expansion of `weightedCumulativeResidualEntropy` for
`[0, ∞)`-supported laws with `MemLp id 2 μ` and `eWeightedCumulativeResidualEntropy μ ≠ ⊤`. -/
theorem hasSum_weightedCumulativeResidualEntropy_orderStat {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (h0 : μ (Set.Iio 0) = 0) (h2 : MemLp id 2 μ)
    (hfin : eWeightedCumulativeResidualEntropy μ ≠ ⊤) :
    HasSum (fun n : ℕ ↦ (1 / 2 : ℝ) * (1 / (((n : ℝ) + 1) * ((n : ℝ) + 2))) *
        (∫ x, x ^ 2 ∂maxOrderStatMeasure (n + 2) μ - ∫ x, x ^ 2 ∂μ))
      (weightedCumulativeResidualEntropy μ) := by
  refine hasSum_of_tsum_ofReal_eq ?_ (weightedCumulativeResidualEntropy_nonneg μ) ?_
  · intro n
    rw [show (1 / 2 : ℝ) * (1 / (((n : ℝ) + 1) * ((n : ℝ) + 2))) *
          (∫ x, x ^ 2 ∂maxOrderStatMeasure (n + 2) μ - ∫ x, x ^ 2 ∂μ) =
        (1 / (((n : ℝ) + 1) * ((n : ℝ) + 2))) *
          ((1 / 2 : ℝ) * (∫ x, x ^ 2 ∂maxOrderStatMeasure (n + 2) μ - ∫ x, x ^ 2 ∂μ)) by ring,
      ← integral_Ioi_mul_cdf_sub_cdf_pow (by omega : 1 ≤ n + 2) h0 h2]
    exact mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_Ioi fun x hx ↦
      mul_nonneg hx.le (cdf_sub_cdf_pow_nonneg μ (n + 1) x))
  · rw [ofReal_weightedCumulativeResidualEntropy hfin,
      eWeightedCumulativeResidualEntropy_eq_tsum_lintegral]
    refine tsum_congr fun n ↦ ?_
    have hi := integrableOn_Ioi_mul_cdf_sub_cdf_pow (by omega : 1 ≤ n + 2) h0 h2
    have heq := integral_Ioi_mul_cdf_sub_cdf_pow (by omega : 1 ≤ n + 2) h0 h2
    have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioi 0)] fun x : ℝ ↦ x * (cdf μ x - cdf μ x ^ (n + 2)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      exact mul_nonneg hx.le (cdf_sub_cdf_pow_nonneg μ (n + 1) x)
    rw [show (1 / 2 : ℝ) * (1 / (((n : ℝ) + 1) * ((n : ℝ) + 2))) *
          (∫ x, x ^ 2 ∂maxOrderStatMeasure (n + 2) μ - ∫ x, x ^ 2 ∂μ) =
        (1 / (((n : ℝ) + 1) * ((n : ℝ) + 2))) *
          ((1 / 2 : ℝ) * (∫ x, x ^ 2 ∂maxOrderStatMeasure (n + 2) μ - ∫ x, x ^ 2 ∂μ)) by ring,
      ← heq, ← ofReal_integral_eq_lintegral_ofReal hi hnn, ← ENNReal.ofReal_mul (by positivity)]

/-- Sum form of `hasSum_weightedCumulativeResidualEntropy_orderStat`. -/
theorem weightedCumulativeResidualEntropy_eq_tsum_orderStat {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (h0 : μ (Set.Iio 0) = 0) (h2 : MemLp id 2 μ)
    (hfin : eWeightedCumulativeResidualEntropy μ ≠ ⊤) :
    weightedCumulativeResidualEntropy μ =
      ∑' n : ℕ, (1 / 2 : ℝ) * (1 / (((n : ℝ) + 1) * ((n : ℝ) + 2))) *
        (∫ x, x ^ 2 ∂maxOrderStatMeasure (n + 2) μ - ∫ x, x ^ 2 ∂μ) :=
  (hasSum_weightedCumulativeResidualEntropy_orderStat h0 h2 hfin).tsum_eq.symm

/-- Order-statistic second-moment expansion of `WCRE μ + (1/2) * E[X^2]` on `[0, ∞)`. -/
theorem hasSum_weightedCumulativeResidualEntropy_orderStat_of_nonneg {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (h0 : μ (Set.Iio 0) = 0) (h2 : MemLp id 2 μ)
    (hfin : eWeightedCumulativeResidualEntropy μ ≠ ⊤) :
    HasSum (fun n : ℕ ↦ (1 / 2 : ℝ) * (1 / (((n : ℝ) + 1) * ((n : ℝ) + 2))) *
        ∫ x, x ^ 2 ∂maxOrderStatMeasure (n + 2) μ)
      (weightedCumulativeResidualEntropy μ + (1 / 2 : ℝ) * ∫ x, x ^ 2 ∂μ) := by
  have hmean : HasSum (fun n : ℕ ↦
      (1 / 2 : ℝ) * (1 / (((n : ℝ) + 1) * ((n : ℝ) + 2))) * ∫ x, x ^ 2 ∂μ)
      ((1 / 2 : ℝ) * ∫ x, x ^ 2 ∂μ) := by
    have h := (hasSum_one_div_mul_succ.mul_left (1 / 2 : ℝ)).mul_right (∫ x, x ^ 2 ∂μ)
    rw [mul_one] at h
    exact h.congr_fun fun n ↦ by ring
  exact ((hasSum_weightedCumulativeResidualEntropy_orderStat h0 h2 hfin).add hmean).congr_fun
    fun n ↦ by ring

private lemma tsum_half_mul_assoc (f : ℕ → ℝ) :
    ∑' n : ℕ, (1 / 2 : ℝ) * f n = (1 / 2 : ℝ) * ∑' n : ℕ, f n :=
  tsum_mul_left

/-- Sum form of the `[0, ∞)` WCRE expansion:
`WCRE μ = (1 / 2) * ∑' n, (1 / ((n + 1) * (n + 2))) * E[X_{n+2:n+2}^2] - (1 / 2) * E[X^2]`. -/
theorem weightedCumulativeResidualEntropy_eq_tsum_of_nonneg {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (h0 : μ (Set.Iio 0) = 0) (h2 : MemLp id 2 μ)
    (hfin : eWeightedCumulativeResidualEntropy μ ≠ ⊤) :
    weightedCumulativeResidualEntropy μ =
      (1 / 2 : ℝ) * (∑' n : ℕ, (1 / (((n : ℝ) + 1) * ((n : ℝ) + 2))) *
        ∫ x, x ^ 2 ∂maxOrderStatMeasure (n + 2) μ) - (1 / 2 : ℝ) * ∫ x, x ^ 2 ∂μ := by
  have htsum := (hasSum_weightedCumulativeResidualEntropy_orderStat_of_nonneg h0 h2 hfin).tsum_eq
  have hfactor : ∑' n : ℕ, (1 / 2 : ℝ) * (1 / (((n : ℝ) + 1) * ((n : ℝ) + 2))) *
      ∫ x, x ^ 2 ∂maxOrderStatMeasure (n + 2) μ =
      (1 / 2 : ℝ) * ∑' n : ℕ, (1 / (((n : ℝ) + 1) * ((n : ℝ) + 2))) *
        ∫ x, x ^ 2 ∂maxOrderStatMeasure (n + 2) μ := by
    simp_rw [mul_assoc (1 / 2 : ℝ)]
    exact tsum_half_mul_assoc _
  rw [hfactor] at htsum
  linarith

/-- 1-indexed `[0, ∞)` WCRE expansion (guarded to `0` at `n = 0`). -/
theorem hasSum_weightedCumulativeResidualEntropy_orderStat_nat_of_nonneg {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (h0 : μ (Set.Iio 0) = 0) (h2 : MemLp id 2 μ)
    (hfin : eWeightedCumulativeResidualEntropy μ ≠ ⊤) :
    HasSum (fun n : ℕ ↦ if n = 0 then (0 : ℝ) else
        (1 / 2 : ℝ) * (1 / ((n : ℝ) * ((n : ℝ) + 1))) *
          ∫ x, x ^ 2 ∂maxOrderStatMeasure (n + 1) μ)
      (weightedCumulativeResidualEntropy μ + (1 / 2 : ℝ) * ∫ x, x ^ 2 ∂μ) :=
  hasSum_ite_zero_nat
    ((hasSum_weightedCumulativeResidualEntropy_orderStat_of_nonneg h0 h2 hfin).congr_fun
      fun n ↦ by push_cast; ring)

private lemma tsum_setLIntegral_mul_survivalFun_pow_add_eWCE {μ : Measure ℝ} :
    (∑' n : ℕ, ENNReal.ofReal (1 / (((n : ℝ) + 1) * ((n : ℝ) + 2))) *
        ∫⁻ x in Set.Ioi 0, ENNReal.ofReal (x * survivalFun μ x ^ (n + 2))) +
        eWeightedCumulativeEntropy μ =
      ∫⁻ x in Set.Ioi 0, ENNReal.ofReal (x * survivalFun μ x) := by
  rw [eWeightedCumulativeEntropy_def]
  have hmeas_sum : ∀ n : ℕ, AEMeasurable (fun x : ℝ ↦
      ENNReal.ofReal (1 / (((n : ℝ) + 1) * ((n : ℝ) + 2))) *
        ENNReal.ofReal (x * survivalFun μ x ^ (n + 2))) (volume.restrict (Set.Ioi 0)) := fun n ↦
    (measurable_const.mul (ENNReal.measurable_ofReal.comp
      (measurable_id.mul ((measurable_survivalFun μ).pow_const _)))).aemeasurable
  have hmeas_wce : AEMeasurable (fun x : ℝ ↦
      ENNReal.ofReal (x * (-cdf μ x * Real.log (cdf μ x)))) (volume.restrict (Set.Ioi 0)) :=
    (ENNReal.measurable_ofReal.comp
      (measurable_id.mul
        (Real.continuous_negMulLog.measurable.comp (monotone_cdf μ).measurable))).aemeasurable
  have hpt : ∀ x ∈ Set.Ioi (0 : ℝ),
      (∑' n : ℕ, ENNReal.ofReal (1 / (((n : ℝ) + 1) * ((n : ℝ) + 2))) *
          ENNReal.ofReal (x * survivalFun μ x ^ (n + 2))) +
          ENNReal.ofReal (x * (-cdf μ x * Real.log (cdf μ x))) =
        ENNReal.ofReal (x * survivalFun μ x) := by
    intro x (hx : 0 < x)
    have h := tsum_ofReal_one_sub_pow_div_mul_succ_add (cdf_nonneg μ x) (cdf_le_one μ x)
    simp only [← survivalFun_def] at h
    have hmul := congrArg (ENNReal.ofReal x * ·) h
    rw [mul_add, ← ENNReal.tsum_mul_left, ← ENNReal.ofReal_mul hx.le,
      ← ENNReal.ofReal_mul hx.le] at hmul
    rw [← hmul]
    congr 1
    refine tsum_congr fun n ↦ ?_
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hx.le]
    congr 1; ring
  have hpull : ∀ n : ℕ, ENNReal.ofReal (1 / (((n : ℝ) + 1) * ((n : ℝ) + 2))) *
      ∫⁻ x in Set.Ioi 0, ENNReal.ofReal (x * survivalFun μ x ^ (n + 2)) =
      ∫⁻ x in Set.Ioi 0, ENNReal.ofReal (1 / (((n : ℝ) + 1) * ((n : ℝ) + 2))) *
        ENNReal.ofReal (x * survivalFun μ x ^ (n + 2)) := fun n ↦
    (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
  simp_rw [hpull]
  rw [← lintegral_tsum hmeas_sum, ← lintegral_add_right' _ hmeas_wce]
  exact setLIntegral_congr_fun measurableSet_Ioi hpt

/-- Order-statistic second-moment expansion of `(1 / 2) * E[X^2] - weightedCumulativeEntropy μ`
for `[0, ∞)`-supported laws with `MemLp id 2 μ` alone. -/
theorem hasSum_weightedCumulativeEntropy_orderStat {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (h0 : μ (Set.Iio 0) = 0) (h2 : MemLp id 2 μ) :
    HasSum (fun n : ℕ ↦ (1 / 2 : ℝ) * (1 / (((n : ℝ) + 1) * ((n : ℝ) + 2))) *
        ∫ x, x ^ 2 ∂minOrderStatMeasure (n + 2) μ)
      ((1 / 2 : ℝ) * ∫ x, x ^ 2 ∂μ - weightedCumulativeEntropy μ) := by
  have hwce_fin := eWeightedCumulativeEntropy_ne_top_of_memLp_two h2
  have hton := tsum_setLIntegral_mul_survivalFun_pow_add_eWCE (μ := μ)
  have hrhs : ∫⁻ x in Set.Ioi 0, ENNReal.ofReal (x * survivalFun μ x) =
      ENNReal.ofReal ((1 / 2 : ℝ) * ∫ x, x ^ 2 ∂μ) := by
    have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioi 0)] fun x : ℝ ↦ x * survivalFun μ x := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      exact mul_nonneg hx.le (survivalFun_nonneg μ x)
    rw [← integral_Ioi_mul_survivalFun h0 h2,
      ← ofReal_integral_eq_lintegral_ofReal (integrableOn_Ioi_mul_survivalFun h0 h2) hnn]
  have hlhs : ∑' n : ℕ, ENNReal.ofReal (1 / (((n : ℝ) + 1) * ((n : ℝ) + 2))) *
        ∫⁻ x in Set.Ioi 0, ENNReal.ofReal (x * survivalFun μ x ^ (n + 2)) =
      ∑' n : ℕ, ENNReal.ofReal ((1 / 2 : ℝ) * (1 / (((n : ℝ) + 1) * ((n : ℝ) + 2))) *
        ∫ x, x ^ 2 ∂minOrderStatMeasure (n + 2) μ) := by
    refine tsum_congr fun n ↦ ?_
    have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioi 0)] fun x : ℝ ↦ x * survivalFun μ x ^ (n + 2) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      exact mul_nonneg hx.le (pow_nonneg (survivalFun_nonneg μ x) _)
    rw [show (1 / 2 : ℝ) * (1 / (((n : ℝ) + 1) * ((n : ℝ) + 2))) *
          ∫ x, x ^ 2 ∂minOrderStatMeasure (n + 2) μ =
        (1 / (((n : ℝ) + 1) * ((n : ℝ) + 2))) *
          ((1 / 2 : ℝ) * ∫ x, x ^ 2 ∂minOrderStatMeasure (n + 2) μ) by ring,
      ← integral_Ioi_mul_survivalFun_pow (by omega : 1 ≤ n + 2) h0 h2,
      ← ofReal_integral_eq_lintegral_ofReal
        (integrableOn_Ioi_mul_survivalFun_pow (by omega : 1 ≤ n + 2) h0 h2) hnn,
      ← ENNReal.ofReal_mul (by positivity)]
  rw [hrhs, hlhs, ← ofReal_weightedCumulativeEntropy hwce_fin] at hton
  have hwce_le : weightedCumulativeEntropy μ ≤ (1 / 2 : ℝ) * ∫ x, x ^ 2 ∂μ := by
    have hle : ENNReal.ofReal (weightedCumulativeEntropy μ) ≤
        ENNReal.ofReal ((1 / 2 : ℝ) * ∫ x, x ^ 2 ∂μ) := hton ▸ le_add_self
    exact (ENNReal.ofReal_le_ofReal_iff
      (mul_nonneg (by norm_num) (integral_nonneg fun x ↦ sq_nonneg x))).mp hle
  have hsub := congrArg (· - ENNReal.ofReal (weightedCumulativeEntropy μ)) hton
  rw [ENNReal.add_sub_cancel_right ENNReal.ofReal_ne_top,
    ← ENNReal.ofReal_sub _ (weightedCumulativeEntropy_nonneg μ)] at hsub
  refine hasSum_of_tsum_ofReal_eq (fun n ↦ ?_) (sub_nonneg.mpr hwce_le) hsub
  rw [show (1 / 2 : ℝ) * (1 / (((n : ℝ) + 1) * ((n : ℝ) + 2))) *
        ∫ x, x ^ 2 ∂minOrderStatMeasure (n + 2) μ =
      (1 / (((n : ℝ) + 1) * ((n : ℝ) + 2))) *
        ((1 / 2 : ℝ) * ∫ x, x ^ 2 ∂minOrderStatMeasure (n + 2) μ) by ring,
    ← integral_Ioi_mul_survivalFun_pow (by omega : 1 ≤ n + 2) h0 h2]
  exact mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_Ioi fun x hx ↦
    mul_nonneg hx.le (pow_nonneg (survivalFun_nonneg μ x) _))

/-- Second-moment difference form of `hasSum_weightedCumulativeEntropy_orderStat`:
`HasSum (fun n ↦ (1 / 2) * (1 / ((n + 1) * (n + 2))) * (E[X^2] - E[X_{1:n+2}^2])) (WCE μ)`. -/
theorem hasSum_weightedCumulativeEntropy_orderStat_sub {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (h0 : μ (Set.Iio 0) = 0) (h2 : MemLp id 2 μ) :
    HasSum (fun n : ℕ ↦ (1 / 2 : ℝ) * (1 / (((n : ℝ) + 1) * ((n : ℝ) + 2))) *
        (∫ x, x ^ 2 ∂μ - ∫ x, x ^ 2 ∂minOrderStatMeasure (n + 2) μ))
      (weightedCumulativeEntropy μ) := by
  have hmean : HasSum (fun n : ℕ ↦
      (1 / 2 : ℝ) * (1 / (((n : ℝ) + 1) * ((n : ℝ) + 2))) * ∫ x, x ^ 2 ∂μ)
      ((1 / 2 : ℝ) * ∫ x, x ^ 2 ∂μ) := by
    have h := (hasSum_one_div_mul_succ.mul_left (1 / 2 : ℝ)).mul_right (∫ x, x ^ 2 ∂μ)
    rw [mul_one] at h
    exact h.congr_fun fun n ↦ by ring
  have hsub := hmean.sub (hasSum_weightedCumulativeEntropy_orderStat h0 h2)
  rw [sub_sub_cancel] at hsub
  exact hsub.congr_fun fun n ↦ by ring

/-- Sum form of the `[0, ∞)` WCE expansion:
`WCE μ = -(1 / 2) * (∑' n, (1 / ((n + 1) * (n + 2))) * E[X_{1:n+2}^2]) + (1 / 2) * E[X^2]`. -/
theorem weightedCumulativeEntropy_eq_sub_tsum_of_nonneg {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (h0 : μ (Set.Iio 0) = 0) (h2 : MemLp id 2 μ) :
    weightedCumulativeEntropy μ =
      -(1 / 2 : ℝ) * (∑' n : ℕ, (1 / (((n : ℝ) + 1) * ((n : ℝ) + 2))) *
        ∫ x, x ^ 2 ∂minOrderStatMeasure (n + 2) μ) + (1 / 2 : ℝ) * ∫ x, x ^ 2 ∂μ := by
  have htsum := (hasSum_weightedCumulativeEntropy_orderStat h0 h2).tsum_eq
  have hfactor : ∑' n : ℕ, (1 / 2 : ℝ) * (1 / (((n : ℝ) + 1) * ((n : ℝ) + 2))) *
      ∫ x, x ^ 2 ∂minOrderStatMeasure (n + 2) μ =
      (1 / 2 : ℝ) * ∑' n : ℕ, (1 / (((n : ℝ) + 1) * ((n : ℝ) + 2))) *
        ∫ x, x ^ 2 ∂minOrderStatMeasure (n + 2) μ := by
    simp_rw [mul_assoc (1 / 2 : ℝ)]
    exact tsum_half_mul_assoc _
  rw [hfactor] at htsum
  linarith

/-- 1-indexed `[0, ∞)` WCE expansion (guarded to `0` at `n = 0`). -/
theorem hasSum_weightedCumulativeEntropy_orderStat_nat {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (h0 : μ (Set.Iio 0) = 0) (h2 : MemLp id 2 μ) :
    HasSum (fun n : ℕ ↦ if n = 0 then (0 : ℝ) else
        (1 / 2 : ℝ) * (1 / ((n : ℝ) * ((n : ℝ) + 1))) *
          ∫ x, x ^ 2 ∂minOrderStatMeasure (n + 1) μ)
      ((1 / 2 : ℝ) * ∫ x, x ^ 2 ∂μ - weightedCumulativeEntropy μ) :=
  hasSum_ite_zero_nat
    ((hasSum_weightedCumulativeEntropy_orderStat h0 h2).congr_fun fun n ↦ by push_cast; ring)

end OrderStatExpansions

end PaperLib.InformationTheory
