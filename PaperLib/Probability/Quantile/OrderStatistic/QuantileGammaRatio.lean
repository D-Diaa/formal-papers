module

public import PaperLib.Statistics.Nonparametric.SequenceOrderStatistic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import TauCeti.Probability.Distributions.Gamma.Basic
public import TauCeti.Probability.Distributions.Uniform.Basic
public import TauCeti.Probability.Quantile

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Probability.Density
import TauCeti.Probability.Distributions.Dirichlet.Aggregation
import TauCeti.Probability.Distributions.Dirichlet.Factorization
import TauCeti.Probability.Distributions.Dirichlet.Spacing
import TauCeti.Probability.Distributions.OrderStatistic.Basic
import TauCeti.Probability.Distributions.OrderStatistic.Joint

/-!
# Pointwise Quantile Regularity and Three-Block Gamma-Ratio Order-Statistic Laws

This module establishes pointwise regularity for the lower quantile function
`MeasureTheory.Measure.quantile` together with exact finite-sample quantile and Gamma-ratio
representations for sample order statistics `PaperLib.ProbabilityTheory.seqOrderStatistic`:

1. **Pointwise quantile exactness, support positivity, continuity, and inverse derivative**:
   strict lower bounds on `μ.quantile p` when `μ (Set.Ioi a) = 1` (in particular positivity when
   `μ (Set.Ioi 0) = 1`), right-inversion `cdf μ (μ.quantile p) = p` and level uniqueness
   `μ.quantile u = μ.quantile p ↔ u = p` when `HasDerivAt (cdf μ) c (μ.quantile p)`, pointwise
   continuity `ContinuousAt μ.quantile p` and inverse derivative `HasDerivAt μ.quantile c⁻¹ p` when
   `0 < c` (proved via a two-sided Galois squeeze without assuming global differentiability), and
   differentiability of `cdf μ` at continuity points of a nonnegative Lebesgue density.
2. **Joint quantile pushforward and three-block Dirichlet–Gamma representation**:
   equality in law between the `n`-tuple of order statistics of an i.i.d. `μ`-sample and the
   coordinatewise `μ.quantile` image of standard uniform order statistics, together with the exact
   three-block Gamma-ratio representation of a pair of uniform order statistics
   `(U_{(k₁, n)}, U_{(k₂, n)})` for `1 ≤ k₁ < k₂ ≤ n`.

## Main declarations

* `PaperLib.MeasureTheory.Measure.lt_quantile_of_measure_Ioi_eq_one`,
  `PaperLib.MeasureTheory.Measure.quantile_pos_of_measure_Ioi_eq_one`: strict lower bounds and
  positivity for interior quantiles of laws concentrated on `(a, ∞)` or `(0, ∞)`.
* `PaperLib.MeasureTheory.Measure.cdf_quantile_eq_of_hasDerivAt`,
  `PaperLib.MeasureTheory.Measure.quantile_eq_iff_of_hasDerivAt`,
  `PaperLib.MeasureTheory.Measure.continuousAt_quantile_of_hasDerivAt`,
  `PaperLib.MeasureTheory.Measure.hasDerivAt_quantile_of_hasDerivAt`,
  `PaperLib.MeasureTheory.Measure.hasDerivAt_cdf_of_withDensity`: pointwise right-inversion, local
  injectivity, continuity, inverse derivative of `μ.quantile`, and Lebesgue-density CDF
  differentiation.
* `PaperLib.ProbabilityTheory.hasLaw_tuple_seqOrderStatistic_eq_map_quantile_uniform`,
  `PaperLib.ProbabilityTheory.hasLaw_pair_seqOrderStatistic_uniformMeasure_eq_gamma_ratio`: joint
  quantile representation of i.i.d. order-statistic tuples and three-block Gamma-ratio law of
  uniform order-statistic pairs.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal NNReal Topology

/-! ### 1. Pointwise Quantile Exactness, Continuity, and Inverse Derivative -/

section

open MeasureTheory.Measure

namespace PaperLib.MeasureTheory.Measure

/-- If a real probability law `μ` concentrates full mass on `Set.Ioi a`, then every interior
quantile `μ.quantile p` (`p ∈ Set.Ioo 0 1`) lies strictly above `a`. -/
theorem lt_quantile_of_measure_Ioi_eq_one (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {a p : ℝ} (hμ : μ (Set.Ioi a) = 1) (hp : p ∈ Set.Ioo 0 1) :
    a < μ.quantile p := by
  rw [lt_quantile_iff μ hp.1 hp.2, cdf_eq_real, ← compl_Ioi,
    probReal_compl_eq_one_sub measurableSet_Ioi, measureReal_def, hμ]
  norm_num
  exact hp.1

/-- If a real probability law `μ` concentrates full mass on `Set.Ioi 0`, then every interior
quantile `μ.quantile p` (`p ∈ Set.Ioo 0 1`) is strictly positive. -/
theorem quantile_pos_of_measure_Ioi_eq_one (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {p : ℝ} (hμ : μ (Set.Ioi 0) = 1) (hp : p ∈ Set.Ioo 0 1) :
    0 < μ.quantile p :=
  lt_quantile_of_measure_Ioi_eq_one μ hμ hp

/-- If `cdf μ` is differentiable at `μ.quantile p` for `p ∈ Set.Ioo 0 1`, then
`cdf μ (μ.quantile p) = p`. -/
theorem cdf_quantile_eq_of_hasDerivAt (μ : Measure ℝ) {p c : ℝ}
    (hp : p ∈ Set.Ioo 0 1) (hderiv : HasDerivAt (cdf μ) c (μ.quantile p)) :
    cdf μ (μ.quantile p) = p := by
  refine le_antisymm ?_ (le_cdf_quantile μ hp.2)
  refine le_of_tendsto
    (hderiv.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio (μ.quantile p)))) ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  exact ((lt_quantile_iff μ hp.1 hp.2).mp hy).le

/-- If `cdf μ` is differentiable at `μ.quantile p` (`p ∈ Set.Ioo 0 1`), then `μ.quantile` is
locally injective at `p` among levels `u ∈ Set.Ioo 0 1`. -/
theorem quantile_eq_iff_of_hasDerivAt (μ : Measure ℝ) {p u c : ℝ}
    (hp : p ∈ Set.Ioo 0 1) (hu : u ∈ Set.Ioo 0 1)
    (hderiv : HasDerivAt (cdf μ) c (μ.quantile p)) :
    μ.quantile u = μ.quantile p ↔ u = p := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  have hderiv_u : HasDerivAt (cdf μ) c (μ.quantile u) := h ▸ hderiv
  calc u = cdf μ (μ.quantile u) := (cdf_quantile_eq_of_hasDerivAt μ hu hderiv_u).symm
    _ = cdf μ (μ.quantile p) := congrArg (cdf μ) h
    _ = p := cdf_quantile_eq_of_hasDerivAt μ hp hderiv

/-- If `cdf μ` has a strictly positive derivative at `μ.quantile p` (`p ∈ Set.Ioo 0 1`), then
`μ.quantile` is continuous at `p`. -/
theorem continuousAt_quantile_of_hasDerivAt (μ : Measure ℝ) {p c : ℝ}
    (hp : p ∈ Set.Ioo 0 1) (hc : 0 < c)
    (hderiv : HasDerivAt (cdf μ) c (μ.quantile p)) :
    ContinuousAt μ.quantile p := by
  set q : ℝ := μ.quantile p
  have hq_cdf : cdf μ q = p := cdf_quantile_eq_of_hasDerivAt μ hp hderiv
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.tendsto_nhdsWithin_nhds.mp
    (hasDerivAt_iff_tendsto_slope.mp hderiv) (c / 2) (half_pos hc)
  let h : ℝ := min (δ / 2) (ε / 2)
  have hh_pos : 0 < h := lt_min (half_pos hδ_pos) (half_pos hε)
  have hh_lt_δ : h < δ := (min_le_left _ _).trans_lt (half_lt_self hδ_pos)
  have hh_lt_ε : h < ε := (min_le_right _ _).trans_lt (half_lt_self hε)
  have hslope_left : c / 2 < (cdf μ (q - h) - p) / (-h) := by
    have hs := hδ (x := q - h) (by simp [hh_pos.ne'])
      (by simpa [Real.dist_eq, abs_of_pos hh_pos] using hh_lt_δ)
    rw [Real.dist_eq, abs_lt] at hs
    have hval : slope (cdf μ) q (q - h) = (cdf μ (q - h) - p) / (-h) := by
      simp [slope, div_eq_inv_mul, hq_cdf]
    linarith [hs.1]
  have hslope_right : c / 2 < (cdf μ (q + h) - p) / h := by
    have hs := hδ (x := q + h) (by simp [hh_pos.ne'])
      (by simpa [Real.dist_eq, abs_of_pos hh_pos] using hh_lt_δ)
    rw [Real.dist_eq, abs_lt] at hs
    have hval : slope (cdf μ) q (q + h) = (cdf μ (q + h) - p) / h := by
      simp [slope, div_eq_inv_mul, hq_cdf]
    linarith [hs.1]
  have hleft_lt : cdf μ (q - h) < p := by
    have h1 := (lt_div_iff_of_neg (neg_lt_zero.mpr hh_pos)).mp hslope_left
    nlinarith
  have hright_gt : p < cdf μ (q + h) := by
    have h1 := (lt_div_iff₀ hh_pos).mp hslope_right
    nlinarith
  have hIoo_nhds : Set.Ioo (max 0 (cdf μ (q - h))) (min 1 (cdf μ (q + h))) ∈ 𝓝 p :=
    Ioo_mem_nhds (max_lt hp.1 hleft_lt) (lt_min hp.2 hright_gt)
  filter_upwards [hIoo_nhds] with u hu
  have hu0 : 0 < u := (le_max_left _ _).trans_lt hu.1
  have hu1 : u < 1 := hu.2.trans_le (min_le_left _ _)
  have hlo : q - h < μ.quantile u :=
    (lt_quantile_iff μ hu0 hu1).mpr ((le_max_right _ _).trans_lt hu.1)
  have hhi : μ.quantile u ≤ q + h :=
    (quantile_le_iff μ hu0 hu1).mpr (hu.2.le.trans (min_le_right _ _))
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

/-- **Pointwise inverse-derivative theorem for quantiles**: if `p ∈ Set.Ioo 0 1` and
`HasDerivAt (cdf μ) c (μ.quantile p)` with `0 < c`, then `HasDerivAt μ.quantile c⁻¹ p`. -/
theorem hasDerivAt_quantile_of_hasDerivAt (μ : Measure ℝ) {p c : ℝ}
    (hp : p ∈ Set.Ioo 0 1) (hc : 0 < c)
    (hderiv : HasDerivAt (cdf μ) c (μ.quantile p)) :
    HasDerivAt μ.quantile c⁻¹ p := by
  set q : ℝ := μ.quantile p
  have hq_cdf : cdf μ q = p := cdf_quantile_eq_of_hasDerivAt μ hp hderiv
  have hcont : ContinuousAt μ.quantile p := continuousAt_quantile_of_hasDerivAt μ hp hc hderiv
  let s : ℝ → ℝ := slope (cdf μ) q
  have hs_lim : Tendsto s (𝓝[≠] q) (𝓝 c) := hasDerivAt_iff_tendsto_slope.mp hderiv
  let x₁ : ℝ → ℝ := fun u ↦ μ.quantile u
  have hx₁_tendsto : Tendsto x₁ (𝓝[≠] p) (𝓝[≠] q) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hcont.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds hp.1 hp.2), self_mem_nhdsWithin] with u hu hne
    exact mt (quantile_eq_iff_of_hasDerivAt μ hp hu hderiv).mp hne
  have habs_tendsto : Tendsto (fun u ↦ |x₁ u - q|) (𝓝[≠] p) (𝓝 0) := by
    have h0 : Tendsto (fun u ↦ |μ.quantile u - q|) (𝓝 p) (𝓝 |q - q|) :=
      (hcont.tendsto.sub tendsto_const_nhds).abs
    simpa [x₁] using h0.mono_left nhdsWithin_le_nhds
  have hsmall : ∀ᶠ u in 𝓝[≠] p, |x₁ u - q| < 1 / 2 :=
    habs_tendsto.eventually (Iio_mem_nhds (by norm_num))
  let x₂ : ℝ → ℝ := fun u ↦ μ.quantile u - |μ.quantile u - q| ^ 2
  have hx₂_tendsto : Tendsto x₂ (𝓝[≠] p) (𝓝[≠] q) := by
    have hlim : Tendsto x₂ (𝓝[≠] p) (𝓝 q) := by
      have h0 : Tendsto (fun u ↦ μ.quantile u - |μ.quantile u - q| ^ 2) (𝓝 p)
          (𝓝 (q - |q - q| ^ 2)) :=
        hcont.tendsto.sub ((hcont.tendsto.sub tendsto_const_nhds).abs.pow 2)
      simpa [x₂] using h0.mono_left nhdsWithin_le_nhds
    refine tendsto_nhdsWithin_iff.mpr ⟨hlim, ?_⟩
    filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds hp.1 hp.2), self_mem_nhdsWithin,
      hsmall] with u hu hne hsm
    have hne_q : x₁ u ≠ q := mt (quantile_eq_iff_of_hasDerivAt μ hp hu hderiv).mp hne
    have habs_pos : 0 < |x₁ u - q| := abs_pos.mpr (sub_ne_zero.mpr hne_q)
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff, x₂]
    intro heq
    have hsq : x₁ u - q = |x₁ u - q| ^ 2 := by linarith
    have habs_eq : |x₁ u - q| = |x₁ u - q| ^ 2 := by
      calc |x₁ u - q| = |(|x₁ u - q| ^ 2)| := congrArg abs hsq
        _ = |x₁ u - q| ^ 2 := abs_of_nonneg (sq_nonneg _)
    nlinarith
  let xL : ℝ → ℝ := (Set.Iio p).piecewise x₂ x₁
  let xU : ℝ → ℝ := (Set.Iio p).piecewise x₁ x₂
  have hxL_tendsto : Tendsto xL (𝓝[≠] p) (𝓝[≠] q) :=
    (hx₂_tendsto.mono_left (nhdsWithin_mono _ Set.inter_subset_left)).piecewise_nhdsWithin
      (hx₁_tendsto.mono_left (nhdsWithin_mono _ Set.inter_subset_left))
  have hxU_tendsto : Tendsto xU (𝓝[≠] p) (𝓝[≠] q) :=
    (hx₁_tendsto.mono_left (nhdsWithin_mono _ Set.inter_subset_left)).piecewise_nhdsWithin
      (hx₂_tendsto.mono_left (nhdsWithin_mono _ Set.inter_subset_left))
  have hL_lim : Tendsto (fun u ↦ (s (xL u))⁻¹ / (1 + |x₁ u - q|)) (𝓝[≠] p) (𝓝 c⁻¹) := by
    have hden : Tendsto (fun u ↦ 1 + |x₁ u - q|) (𝓝[≠] p) (𝓝 1) := by
      have h0 : Tendsto (fun u ↦ 1 + |x₁ u - q|) (𝓝[≠] p) (𝓝 (1 + 0)) :=
        tendsto_const_nhds.add habs_tendsto
      simpa using h0
    have hdiv := ((hs_lim.comp hxL_tendsto).inv₀ hc.ne').div hden one_ne_zero
    rwa [div_one] at hdiv
  have hU_lim : Tendsto (fun u ↦ (s (xU u))⁻¹ / (1 - |x₁ u - q|)) (𝓝[≠] p) (𝓝 c⁻¹) := by
    have hden : Tendsto (fun u ↦ 1 - |x₁ u - q|) (𝓝[≠] p) (𝓝 1) := by
      have h0 : Tendsto (fun u ↦ 1 - |x₁ u - q|) (𝓝[≠] p) (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub habs_tendsto
      simpa using h0
    have hdiv := ((hs_lim.comp hxU_tendsto).inv₀ hc.ne').div hden one_ne_zero
    rwa [div_one] at hdiv
  have hs₁_pos : ∀ᶠ u in 𝓝[≠] p, 0 < s (x₁ u) :=
    (hs_lim.comp hx₁_tendsto).eventually (Ioi_mem_nhds hc)
  have hs₂_pos : ∀ᶠ u in 𝓝[≠] p, 0 < s (x₂ u) :=
    (hs_lim.comp hx₂_tendsto).eventually (Ioi_mem_nhds hc)
  have hbounds : ∀ᶠ u in 𝓝[≠] p,
      (s (xL u))⁻¹ / (1 + |x₁ u - q|) ≤ slope μ.quantile p u ∧
        slope μ.quantile p u ≤ (s (xU u))⁻¹ / (1 - |x₁ u - q|) := by
    filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds hp.1 hp.2), self_mem_nhdsWithin,
      hs₁_pos, hs₂_pos, hsmall] with u hu hne hs₁ hs₂ hsm
    have hne_q : x₁ u ≠ q := mt (quantile_eq_iff_of_hasDerivAt μ hp hu hderiv).mp hne
    have habs_pos : 0 < |x₁ u - q| := abs_pos.mpr (sub_ne_zero.mpr hne_q)
    have h1m_pos : 0 < 1 - |x₁ u - q| := by linarith
    have h1p_pos : 0 < 1 + |x₁ u - q| := by linarith
    have hcdf₁ : u ≤ cdf μ (x₁ u) := (quantile_le_iff μ hu.1 hu.2).mp le_rfl
    have hlt₂ : x₂ u < x₁ u := by dsimp [x₂]; nlinarith
    have hcdf₂ : cdf μ (x₂ u) < u := (lt_quantile_iff μ hu.1 hu.2).mp hlt₂
    have hsl₁ : cdf μ (x₁ u) - p = s (x₁ u) * (x₁ u - q) := by
      have h := slope_def_field (cdf μ) q (x₁ u)
      rw [hq_cdf] at h
      exact (div_eq_iff (sub_ne_zero.mpr hne_q)).mp h.symm
    have hne_q₂ : x₂ u ≠ q := by
      intro h0
      have hsq : x₁ u - q = |x₁ u - q| ^ 2 := by dsimp [x₂] at h0; linarith
      have habs_eq : |x₁ u - q| = |x₁ u - q| ^ 2 := by
        calc |x₁ u - q| = |(|x₁ u - q| ^ 2)| := congrArg abs hsq
          _ = |x₁ u - q| ^ 2 := abs_of_nonneg (sq_nonneg _)
      nlinarith
    have hsl₂ : cdf μ (x₂ u) - p = s (x₂ u) * (x₂ u - q) := by
      have h := slope_def_field (cdf μ) q (x₂ u)
      rw [hq_cdf] at h
      exact (div_eq_iff (sub_ne_zero.mpr hne_q₂)).mp h.symm
    have hsl_q : slope μ.quantile p u = (x₁ u - q) / (u - p) := by
      simp [slope, div_eq_inv_mul, x₁, q]
    rw [hsl_q]
    rcases lt_or_gt_of_ne hne with hup | hpu
    · have hup_neg : u - p < 0 := sub_neg.mpr hup
      have hx₁_lt : x₁ u < q := lt_of_le_of_ne (monotoneOn_quantile μ hu hp hup.le) hne_q
      have habs_eq : |x₁ u - q| = q - x₁ u := by
        rw [abs_of_neg (sub_neg.mpr hx₁_lt), neg_sub]
      have hx₂_eq : x₂ u - q = (x₁ u - q) * (1 + |x₁ u - q|) := by
        dsimp [x₂]; rw [sq_abs, habs_eq]; ring
      have hxL_eq : xL u = x₂ u := by simp [xL, hup]
      have hxU_eq : xU u = x₁ u := by simp [xU, hup]
      rw [hxL_eq, hxU_eq]
      refine ⟨?_, ?_⟩
      · rw [inv_eq_one_div, div_div, div_le_iff₀ (mul_pos hs₂ h1p_pos),
          div_mul_eq_mul_div, le_div_iff_of_neg hup_neg, one_mul,
          ← mul_assoc, mul_comm (x₁ u - q) (s (x₂ u))]
        rw [hx₂_eq, ← mul_assoc] at hsl₂
        linarith [hsl₂, hcdf₂]
      · rw [div_le_iff_of_neg hup_neg, div_mul_eq_mul_div, div_le_iff₀ h1m_pos,
          inv_mul_eq_div, div_le_iff₀ hs₁]
        have h3 : (x₁ u - q) * s (x₁ u) ≤ (x₁ u - q) * (1 - |x₁ u - q|) * s (x₁ u) := by
          have h4 : x₁ u - q ≤ (x₁ u - q) * (1 - |x₁ u - q|) := by nlinarith
          exact mul_le_mul_of_nonneg_right h4 hs₁.le
        rw [mul_comm] at hsl₁
        linarith [hsl₁, hcdf₁, h3]
    · have hpu_pos : 0 < u - p := sub_pos.mpr hpu
      have hq_lt : q < x₁ u := lt_of_le_of_ne (monotoneOn_quantile μ hp hu hpu.le) hne_q.symm
      have habs_eq : |x₁ u - q| = x₁ u - q := abs_of_pos (sub_pos.mpr hq_lt)
      have hx₂_eq : x₂ u - q = (x₁ u - q) * (1 - |x₁ u - q|) := by
        dsimp [x₂]; rw [sq_abs, habs_eq]; ring
      have hxL_eq : xL u = x₁ u := by simp [xL, not_lt.mpr hpu.le]
      have hxU_eq : xU u = x₂ u := by simp [xU, not_lt.mpr hpu.le]
      rw [hxL_eq, hxU_eq]
      refine ⟨?_, ?_⟩
      · rw [inv_eq_one_div, div_div, div_le_div_iff₀ (mul_pos hs₁ h1p_pos) hpu_pos,
          one_mul, mul_comm (s (x₁ u))]
        have h3 : (x₁ u - q) * s (x₁ u) ≤ (x₁ u - q) * (1 + |x₁ u - q|) * s (x₁ u) := by
          have h4 : x₁ u - q ≤ (x₁ u - q) * (1 + |x₁ u - q|) := by nlinarith
          exact mul_le_mul_of_nonneg_right h4 hs₁.le
        rw [mul_comm] at hsl₁
        linarith [hsl₁, hcdf₁, h3]
      · rw [div_le_div_iff₀ hpu_pos h1m_pos, inv_mul_eq_div, le_div_iff₀ hs₂]
        rw [hx₂_eq] at hsl₂; nlinarith [hs₂]
  rw [hasDerivAt_iff_tendsto_slope]
  exact Filter.Tendsto.squeeze' hL_lim hU_lim
    (hbounds.mono fun _ h ↦ h.1) (hbounds.mono fun _ h ↦ h.2)

/-- If `μ` is a probability measure on `ℝ` with measurable nonnegative Lebesgue density `f`
continuous at `q`, then `cdf μ` is differentiable at `q` with derivative `f q`. -/
theorem hasDerivAt_cdf_of_withDensity {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {f : ℝ → ℝ} (hμ : μ = volume.withDensity fun t ↦ ENNReal.ofReal (f t))
    (hf_meas : Measurable f) (hf_nonneg : ∀ t, 0 ≤ f t) {q : ℝ} (hf_cont : ContinuousAt f q) :
    HasDerivAt (cdf μ) (f q) q := by
  have hf_int : Integrable f volume :=
    TauCeti.Probability.integrable_of_eq_withDensity hμ hf_meas.aemeasurable
      (.of_forall hf_nonneg)
  have hcdf_eq (x : ℝ) : cdf μ x = cdf μ q + ∫ t in q..x, f t := by
    have hval (y : ℝ) : cdf μ y = ∫ t in Set.Iic y, f t := by
      rw [cdf_eq_real, hμ]
      exact TauCeti.Probability.measureReal_withDensity_ofReal (.of_forall hf_nonneg)
        measurableSet_Iic hf_meas.aemeasurable
    rw [hval x, hval q]
    rcases le_or_gt q x with hqx | hxq
    · rw [intervalIntegral.integral_of_le hqx, ← Set.Iic_union_Ioc_eq_Iic hqx,
        setIntegral_union (Set.Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
          hf_int.integrableOn hf_int.integrableOn]
    · rw [intervalIntegral.integral_of_ge hxq.le, ← Set.Iic_union_Ioc_eq_Iic hxq.le,
        setIntegral_union (Set.Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
          hf_int.integrableOn hf_int.integrableOn]
      ring
  have hftc : HasDerivAt (fun x ↦ cdf μ q + ∫ t in q..x, f t) (f q) q :=
    (intervalIntegral.integral_hasStrictDerivAt_right (hf_int.intervalIntegrable)
      hf_meas.stronglyMeasurable.stronglyMeasurableAtFilter hf_cont).hasDerivAt.const_add _
  exact hftc.congr_of_eventuallyEq (.of_forall hcdf_eq)

end PaperLib.MeasureTheory.Measure

end

/-! ### 2. Joint Quantile Pushforward and Three-Block Gamma-Ratio Representation -/

namespace PaperLib.ProbabilityTheory

private lemma ae_mem_Ioo_uniformMeasure_zero_one :
    ∀ᵐ u ∂uniformMeasure (0 : ℝ) 1, u ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [show uniformMeasure (0 : ℝ) 1 = volume.restrict (Set.Ioo (0 : ℝ) 1) by
    rw [uniformMeasure_eq_smul]; norm_num; exact MeasureTheory.restrict_Ioo_eq_restrict_Ioc.symm]
  exact ae_restrict_mem measurableSet_Ioo

private lemma map_quantile_uniformMeasure_zero_one (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    (uniformMeasure (0 : ℝ) 1).map μ.quantile = μ := by
  rw [show uniformMeasure (0 : ℝ) 1 = volume.restrict (Set.Ioo (0 : ℝ) 1) by
    rw [uniformMeasure_eq_smul]; norm_num; exact MeasureTheory.restrict_Ioo_eq_restrict_Ioc.symm]
  exact μ.map_quantile_volume_Ioo

/-- **Joint quantile representation of i.i.d. order statistics**: for any real probability law `μ`,
an i.i.d. `μ`-sequence `X`, and an i.i.d. `uniformMeasure 0 1` sequence `U`, the `n`-tuple of
order statistics `(X_{(1, n)}, ..., X_{(n, n)})` has the same law as the coordinatewise
`μ.quantile` image `(μ.quantile U_{(1, n)}, ..., μ.quantile U_{(n, n)})`. -/
theorem hasLaw_tuple_seqOrderStatistic_eq_map_quantile_uniform
    {Ω Ω' : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [MeasurableSpace Ω'] {P' : Measure Ω'}
    {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} (hX_indep : iIndepFun X P) (hX_law : ∀ k, HasLaw (X k) μ P)
    {U : ℕ → Ω' → ℝ} (hU_indep : iIndepFun U P')
    (hU_law : ∀ k, HasLaw (U k) (uniformMeasure 0 1) P') (n : ℕ) :
    HasLaw (fun ω (i : Fin n) ↦ seqOrderStatistic (fun k ↦ X k ω) n (i.1 + 1))
      (P'.map (fun ω' (i : Fin n) ↦
        μ.quantile (seqOrderStatistic (fun k ↦ U k ω') n (i.1 + 1)))) P := by
  have : IsProbabilityMeasure (uniformMeasure (0 : ℝ) 1) :=
    isProbabilityMeasure_uniformMeasure zero_lt_one
  let S : (Fin n → ℝ) → (Fin n → ℝ) := fun x i ↦ TauCeti.orderStatistic i x
  let Q : (Fin n → ℝ) → (Fin n → ℝ) := fun y i ↦ μ.quantile (y i)
  have hS_meas : Measurable S := measurable_pi_iff.mpr fun i ↦ TauCeti.measurable_orderStatistic i
  have hQ_meas : Measurable Q :=
    measurable_pi_iff.mpr fun i ↦ μ.measurable_quantile.comp (measurable_pi_apply i)
  have hX_pi : HasLaw (fun ω (i : Fin n) ↦ X i ω) (Measure.pi fun _ : Fin n ↦ μ) P :=
    (hX_indep.precomp Fin.val_injective).hasLaw_pi fun i : Fin n ↦ hX_law i
  have hU_pi : HasLaw (fun ω' (i : Fin n) ↦ U i ω')
      (Measure.pi fun _ : Fin n ↦ uniformMeasure 0 1) P' :=
    (hU_indep.precomp Fin.val_injective).hasLaw_pi fun i : Fin n ↦ hU_law i
  have hX_ord : (fun ω (i : Fin n) ↦ seqOrderStatistic (fun k ↦ X k ω) n (i.1 + 1)) =
      S ∘ fun ω (i : Fin n) ↦ X i ω := by
    ext ω i; exact seqOrderStatistic_of_mem (fun k ↦ X k ω) ⟨by omega, by omega⟩
  have hU_ord : (fun ω' (i : Fin n) ↦ μ.quantile (seqOrderStatistic (fun k ↦ U k ω') n (i.1 + 1))) =
      (Q ∘ S) ∘ fun ω' (i : Fin n) ↦ U i ω' := by
    ext ω' i; simp only [Function.comp_apply, Q, S]
    rw [seqOrderStatistic_of_mem (fun k ↦ U k ω') ⟨by omega, by omega⟩]
    congr 2
  have hmem : ∀ᵐ u ∂Measure.pi (fun _ : Fin n ↦ uniformMeasure 0 1),
      ∀ i : Fin n, u i ∈ Set.Ioo (0 : ℝ) 1 :=
    ae_all_iff.mpr fun i ↦ Measure.tendsto_eval_ae_ae.eventually ae_mem_Ioo_uniformMeasure_zero_one
  refine ⟨hX_ord ▸ hS_meas.comp_aemeasurable hX_pi.aemeasurable, ?_⟩
  rw [hX_ord, hU_ord,
    ← AEMeasurable.map_map_of_aemeasurable hS_meas.aemeasurable hX_pi.aemeasurable,
    ← AEMeasurable.map_map_of_aemeasurable (hQ_meas.comp hS_meas).aemeasurable hU_pi.aemeasurable,
    hX_pi.map_eq, hU_pi.map_eq]
  calc
    (Measure.pi fun _ : Fin n ↦ μ).map S
        = ((Measure.pi fun _ : Fin n ↦ uniformMeasure 0 1).map Q).map S := by
      rw [Measure.pi_map_pi fun _ ↦ μ.measurable_quantile.aemeasurable,
        map_quantile_uniformMeasure_zero_one]
    _ = (Measure.pi fun _ : Fin n ↦ uniformMeasure 0 1).map (S ∘ Q) :=
      Measure.map_map hS_meas hQ_meas
    _ = (Measure.pi fun _ : Fin n ↦ uniformMeasure 0 1).map (Q ∘ S) := by
      refine Measure.map_congr ?_
      filter_upwards [hmem] with u hu
      ext i; exact TauCeti.orderStatistic_comp_of_monotoneOn μ.quantile μ.monotoneOn_quantile hu i

/-- **Three-block Gamma-ratio representation of uniform order-statistic pairs**: for
`1 ≤ k₁ < k₂ ≤ n`, an i.i.d. `uniformMeasure 0 1` sequence `U`, and mutually independent
`G₁ ~ gammaMeasure k₁ 1`, `G₂ ~ gammaMeasure (k₂ - k₁) 1`, `G₃ ~ gammaMeasure (n + 1 - k₂) 1`,
the pair `(U_{(k₁, n)}, U_{(k₂, n)})` has the same law as
`(G₁ / (G₁ + G₂ + G₃), (G₁ + G₂) / (G₁ + G₂ + G₃))`. -/
theorem hasLaw_pair_seqOrderStatistic_uniformMeasure_eq_gamma_ratio
    {Ω Ω' : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [MeasurableSpace Ω'] {P' : Measure Ω'}
    {U : ℕ → Ω → ℝ} (hU_indep : iIndepFun U P)
    (hU_law : ∀ k, HasLaw (U k) (uniformMeasure 0 1) P)
    {G₁ G₂ G₃ : Ω' → ℝ} (hG_indep : iIndepFun (![G₁, G₂, G₃] : Fin 3 → Ω' → ℝ) P')
    {n k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hk₁₂ : k₁ < k₂) (hk₂ : k₂ ≤ n)
    (hG₁ : HasLaw G₁ (gammaMeasure (k₁ : ℝ) 1) P')
    (hG₂ : HasLaw G₂ (gammaMeasure ((k₂ - k₁ : ℕ) : ℝ) 1) P')
    (hG₃ : HasLaw G₃ (gammaMeasure ((n + 1 - k₂ : ℕ) : ℝ) 1) P') :
    HasLaw (fun ω ↦ (seqOrderStatistic (fun k ↦ U k ω) n k₁,
        seqOrderStatistic (fun k ↦ U k ω) n k₂))
      (P'.map (fun ω' ↦ (G₁ ω' / (G₁ ω' + G₂ ω' + G₃ ω'),
        (G₁ ω' + G₂ ω') / (G₁ ω' + G₂ ω' + G₃ ω')))) P := by
  have : IsProbabilityMeasure (uniformMeasure (0 : ℝ) 1) :=
    isProbabilityMeasure_uniformMeasure zero_lt_one
  let f : Fin (n + 1) → Fin 3 := fun j ↦
    if j.1 < k₁ then 0 else if j.1 < k₂ then 1 else 2
  have hf_surj : Function.Surjective f := by
    intro r; fin_cases r
    · exact ⟨⟨0, by omega⟩, by simp [f, show 0 < k₁ by omega]⟩
    · exact ⟨⟨k₁, by omega⟩, by simp [f, hk₁₂]⟩
    · exact ⟨⟨k₂, by omega⟩, by simp [f, show ¬ (k₂ < k₁) by omega]⟩
  let a : Fin 3 → ℝ := ![ (k₁ : ℝ), ((k₂ - k₁ : ℕ) : ℝ), ((n + 1 - k₂ : ℕ) : ℝ) ]
  have ha_pos : ∀ r : Fin 3, 0 < a r := by
    intro r; fin_cases r <;> dsimp [a]
    · positivity
    · have : 0 < k₂ - k₁ := by omega
      positivity
    · have : 0 < n + 1 - k₂ := by omega
      positivity
  have hcard_bij (r : Fin 3) (m lo : ℕ) (hhi : lo + m ≤ n + 1)
      (hiff : ∀ j : Fin (n + 1), f j = r ↔ lo ≤ j.1 ∧ j.1 < lo + m) :
      (Finset.univ.filter fun j : Fin (n + 1) ↦ f j = r).card = m := by
    let emb : Fin m ↪ Fin (n + 1) := ⟨fun i ↦ ⟨lo + i.1, by omega⟩,
      fun a b h ↦ Fin.ext (by have hval : lo + a.1 = lo + b.1 := congrArg Fin.val h; omega)⟩
    have hset : (Finset.univ.filter fun j : Fin (n + 1) ↦ f j = r) = Finset.univ.map emb := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, hiff]
      refine ⟨fun ⟨hlo, hlt⟩ ↦
          ⟨⟨j.1 - lo, by omega⟩, Fin.ext (show lo + (j.1 - lo) = j.1 by omega)⟩,
        fun ⟨i, hi⟩ ↦ by have hval : lo + i.1 = j.1 := congrArg Fin.val hi; omega⟩
    rw [hset, Finset.card_map, Finset.card_fin]
  have ha_fiber : ∀ r : Fin 3, (∑ j : Fin (n + 1) with f j = r, (1 : ℝ)) = a r := by
    intro r; simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
    rcases r with ⟨_ | _ | _ | r, hr⟩
    · exact congrArg Nat.cast <| hcard_bij 0 k₁ 0 (by omega) fun j ↦ by
        simp only [f]; split_ifs <;> simp <;> omega
    · exact congrArg Nat.cast <| hcard_bij 1 (k₂ - k₁) k₁ (by omega) fun j ↦ by
        simp only [f]; split_ifs <;> simp <;> omega
    · exact congrArg Nat.cast <| hcard_bij 2 (n + 1 - k₂) k₂ (by omega) fun j ↦ by
        simp only [f]; split_ifs <;> simp <;> omega
    · omega
  let dir3 : Measure (EuclideanSpace ℝ (Fin 3)) :=
    (dirichletMeasure fun _ : Fin (n + 1) ↦ 1).map
      (TauCeti.euclideanFiberSum f)
  have hdir3 : dir3 = dirichletMeasure a := by
    dsimp [dir3]
    rw [map_euclideanFiberSum_dirichletMeasure hf_surj fun _ ↦ zero_lt_one]
    congr 1; ext r; exact ha_fiber r
  let projPair : EuclideanSpace ℝ (Fin 3) → ℝ × ℝ := fun w ↦ (w 0, w 0 + w 1)
  have hproj_meas : Measurable projPair :=
    (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.measurable.prodMk
      ((EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.add
        (EuclideanSpace.proj (𝕜 := ℝ) 1).continuous).measurable
  have hG_laws : ∀ r : Fin 3,
      HasLaw ((![G₁, G₂, G₃] : Fin 3 → Ω' → ℝ) r) (gammaMeasure (a r) 1) P' := by
    intro r; fin_cases r <;> simpa [a] using ‹_›
  have hG_dir : HasLaw (fun ω' ↦ dirichletNormalize
      (fun r : Fin 3 ↦ (![G₁, G₂, G₃] : Fin 3 → Ω' → ℝ) r ω')) (dirichletMeasure a) P' :=
    hasLaw_dirichletNormalize_gammaMeasure_of_iIndepFun ha_pos zero_lt_one hG_indep hG_laws
  have hG_pair : P'.map (fun ω' ↦ (G₁ ω' / (G₁ ω' + G₂ ω' + G₃ ω'),
      (G₁ ω' + G₂ ω') / (G₁ ω' + G₂ ω' + G₃ ω'))) = dir3.map projPair := by
    have hcomp : (fun ω' ↦ (G₁ ω' / (G₁ ω' + G₂ ω' + G₃ ω'),
        (G₁ ω' + G₂ ω') / (G₁ ω' + G₂ ω' + G₃ ω'))) =
        projPair ∘ fun ω' ↦ dirichletNormalize
          (fun r : Fin 3 ↦ (![G₁, G₂, G₃] : Fin 3 → Ω' → ℝ) r ω') := by
      ext ω'
      · simp [projPair, dirichletNormalize_apply, Fin.sum_univ_three, add_assoc]
      · simp [projPair, dirichletNormalize_apply, Fin.sum_univ_three, add_assoc]
        ring
    rw [hdir3, hcomp, ← AEMeasurable.map_map_of_aemeasurable hproj_meas.aemeasurable
      hG_dir.aemeasurable, hG_dir.map_eq]
  have hU_pi : HasLaw (fun ω (i : Fin n) ↦ U i ω)
      (Measure.pi fun _ : Fin n ↦ uniformMeasure 0 1) P :=
    (hU_indep.precomp Fin.val_injective).hasLaw_pi fun i : Fin n ↦ hU_law i
  let spMap : (Fin n → ℝ) → EuclideanSpace ℝ (Fin (n + 1)) := fun x ↦
    (EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm
      (TauCeti.tupleSpacings 0 1 fun i ↦ TauCeti.orderStatistic i x)
  have hsp_ofLp (x : Fin n → ℝ) (j : Fin (n + 1)) :
      (spMap x).ofLp j = TauCeti.tupleSpacings (0 : ℝ) 1 (fun i ↦ TauCeti.orderStatistic i x) j :=
    rfl
  have hsp_meas : Measurable spMap :=
    (EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm.continuous.measurable.comp
      ((TauCeti.measurable_tupleSpacings 0 1).comp
        (measurable_pi_iff.mpr fun i ↦ TauCeti.measurable_orderStatistic i))
  have hU_pair_eq : (fun ω ↦ (seqOrderStatistic (fun k ↦ U k ω) n k₁,
      seqOrderStatistic (fun k ↦ U k ω) n k₂)) =
      (projPair ∘ (TauCeti.euclideanFiberSum f ∘ spMap)) ∘ fun ω (i : Fin n) ↦ U i ω := by
    refine funext fun ω ↦ Prod.ext ?_ ?_
    · simp only [Function.comp_apply, projPair, TauCeti.euclideanFiberSum_apply, hsp_ofLp,
        seqOrderStatistic_of_mem (fun k ↦ U k ω) ⟨hk₁, hk₁₂.le.trans hk₂⟩]
      have hIic₁ : (Finset.univ.filter fun j : Fin (n + 1) ↦ f j = 0) =
          Finset.Iic ⟨k₁ - 1, by omega⟩ := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iic,
          Fin.le_def, f]; split_ifs with h1 h2 <;> simp <;> omega
      rw [hIic₁, TauCeti.sum_Iic_tupleSpacings (0 : ℝ) 1 _ ⟨k₁ - 1, by omega⟩, sub_zero]
      exact (@Fin.snoc_castSucc n (fun _ ↦ ℝ) (1 : ℝ)
        (fun i ↦ TauCeti.orderStatistic i fun j : Fin n ↦ U j.1 ω)
        ⟨k₁ - 1, by omega⟩).symm
    · simp only [Function.comp_apply, projPair, TauCeti.euclideanFiberSum_apply, hsp_ofLp,
        seqOrderStatistic_of_mem (fun k ↦ U k ω) ⟨hk₁.trans hk₁₂.le, hk₂⟩]
      have hIic₂ : (Finset.univ.filter fun j : Fin (n + 1) ↦ f j = 0) ∪
          (Finset.univ.filter fun j : Fin (n + 1) ↦ f j = 1) =
          Finset.Iic ⟨k₂ - 1, by omega⟩ := by
        ext j; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_Iic, Fin.le_def, f]; split_ifs with h1 h2 <;> simp <;> omega
      have hdisj : Disjoint (Finset.univ.filter fun j : Fin (n + 1) ↦ f j = 0)
          (Finset.univ.filter fun j : Fin (n + 1) ↦ f j = 1) :=
        Finset.disjoint_filter.mpr fun _ _ h0 h1 ↦ by simp [h0] at h1
      rw [← Finset.sum_union hdisj, hIic₂,
        TauCeti.sum_Iic_tupleSpacings (0 : ℝ) 1 _ ⟨k₂ - 1, by omega⟩, sub_zero]
      exact (@Fin.snoc_castSucc n (fun _ ↦ ℝ) (1 : ℝ)
        (fun i ↦ TauCeti.orderStatistic i fun j : Fin n ↦ U j.1 ω)
        ⟨k₂ - 1, by omega⟩).symm
  refine ⟨hU_pair_eq ▸
    (hproj_meas.comp ((TauCeti.measurable_euclideanFiberSum f).comp hsp_meas)).comp_aemeasurable
      hU_pi.aemeasurable, ?_⟩
  rw [hU_pair_eq, ← AEMeasurable.map_map_of_aemeasurable
    (hproj_meas.comp ((TauCeti.measurable_euclideanFiberSum f).comp hsp_meas)).aemeasurable
    hU_pi.aemeasurable, hU_pi.map_eq, hG_pair]
  dsimp [dir3]
  rw [← Measure.map_map hproj_meas ((TauCeti.measurable_euclideanFiberSum f).comp hsp_meas),
    ← Measure.map_map (TauCeti.measurable_euclideanFiberSum f) hsp_meas,
    map_tupleSpacings_orderStatistics_pi_uniformMeasure n]

end PaperLib.ProbabilityTheory
