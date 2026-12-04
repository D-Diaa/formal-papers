/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.Distributions.MixedGamma.Basic

import Mathlib.Probability.CentralLimitTheorem
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Cdf
import TauCeti.Probability.Distributions.Gamma.Cdf
import TauCeti.Probability.Distributions.Gamma.Sum
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Tijms' Mixed Erlang Approximation Theorem

Discretized mixed Erlang approximation (`PaperLib.ProbabilityTheory.tijmsMeasure`) for Borel
probability measures supported on `(0, ∞)`, Chebyshev tail bounds for shape--scale Gamma laws,
pointwise convergence of cumulative distribution functions at continuity points, Helly--Bray weak
convergence in `MeasureTheory.ProbabilityMeasure ℝ` as `θ → 0⁺`, and sharpness counterexamples
(`Measure.dirac 1` via the central limit theorem and `Measure.dirac 0`).

## Main definitions

* `PaperLib.ProbabilityTheory.tijmsWeights`: discretized interval weights
  `μ.real (Ioc (k * θ) ((k + 1) * θ))` summing to `1` for any probability measure `μ` with
  `μ (Iic 0) = 0` and `0 < θ`.
* `PaperLib.ProbabilityTheory.tijmsMeasure`: the Tijms mixed Erlang approximation
  `mixedErlangMeasure (tijmsWeights μ θ) θ`.

## Main results

* `PaperLib.ProbabilityTheory.tijmsWeights_def`,
  `PaperLib.ProbabilityTheory.tijmsWeights_nonneg`,
  `PaperLib.ProbabilityTheory.tijmsWeights_eq_cdf_sub`,
  `PaperLib.ProbabilityTheory.hasSum_tijmsWeights`:
  nonnegativity, CDF-increment formula, and summability to `1` of the Tijms weights.
* `PaperLib.ProbabilityTheory.tijmsMeasure_def`,
  `PaperLib.ProbabilityTheory.isProbabilityMeasure_tijmsMeasure`,
  `PaperLib.ProbabilityTheory.tijmsMeasure_Iic_zero`,
  `PaperLib.ProbabilityTheory.cdf_tijmsMeasure`:
  probability-measure property, positive support, and closed-form Erlang mixture CDF.
* `PaperLib.ProbabilityTheory.chebyshev_gammaScaleMeasure`,
  `PaperLib.ProbabilityTheory.one_sub_regularizedGamma_le_of_mul_le`,
  `PaperLib.ProbabilityTheory.regularizedGamma_le_of_le_mul`: Chebyshev concentration, upper-tail,
  and lower-tail bounds for `gammaScaleMeasure α θ`.
* `PaperLib.ProbabilityTheory.tendsto_cdf_tijmsMeasure_of_continuousAt`,
  `PaperLib.ProbabilityTheory.tendsto_cdf_tijmsMeasure`: pointwise convergence of
  `cdf (tijmsMeasure μ θ)` to `cdf μ` as `θ → 0⁺` at every continuity point of `cdf μ`
  (and everywhere when `NullSingletonClass μ`).
* `PaperLib.ProbabilityTheory.tendsto_tijmsMeasure`,
  `PaperLib.ProbabilityTheory.tendsto_tijmsMeasure_seq`:
  weak convergence of `tijmsMeasure μ θ` to `μ` in `MeasureTheory.ProbabilityMeasure ℝ` as
  `θ → 0⁺`, both along `𝓝[>] 0` and along positive sequences `θ n → 0`.
* `PaperLib.ProbabilityTheory.tijmsWeights_dirac_one_inv_succ`,
  `PaperLib.ProbabilityTheory.tijmsMeasure_dirac_one_inv_succ`,
  `PaperLib.ProbabilityTheory.tendsto_cdf_tijmsMeasure_dirac_one_at_one`,
  `PaperLib.ProbabilityTheory.not_tendsto_cdf_tijmsMeasure_dirac_one_at_one`:
  jump-discontinuity sharpness counterexample `μ = Measure.dirac 1` converging via the CLT to
  `1 / 2 ≠ 1 = cdf (dirac 1) 1` along `θ m = 1 / (m + 1)`.
* `PaperLib.ProbabilityTheory.tijmsMeasure_dirac_zero`,
  `PaperLib.ProbabilityTheory.not_isProbabilityMeasure_tijmsMeasure_dirac_zero`,
  `PaperLib.ProbabilityTheory.measureReal_Iic_tijmsMeasure_dirac_zero`: boundary sharpness
  counterexample `μ = Measure.dirac 0` collapsing `tijmsMeasure` to `0`.

## References

* [H. C. Tijms, *A First Course in Stochastic Models*][tijms2003] (2003), John Wiley & Sons,
  doi:10.1002/047001363x.
* [S. Asmussen, *Applied Probability and Queues*][asmussen2003] (2003), Springer, New York,
  doi:10.1007/b97236.
* [S. C. K. Lee and X. S. Lin, *Modeling and Evaluating Insurance Losses Via Mixtures of Erlang
  Distributions*][leelin2010] (2010), North American Actuarial Journal 14, no. 1, 107--130,
  doi:10.1080/10920277.2010.10597580.

## Tags

mixed Erlang distribution, Tijms approximation, weak convergence, regularized gamma function
-/

public section

noncomputable section

open MeasureTheory Real Set Filter
open scoped ENNReal NNReal BigOperators Topology
open _root_.ProbabilityTheory

namespace PaperLib.ProbabilityTheory

/-! ### Section 1: Tijms Discretization Weights and Measure -/

section TijmsMeasure

/-- The discretized Tijms weight assigned to shape `k + 1` at scale `θ`, given by
`μ.real (Ioc (k * θ) ((k + 1) * θ))`. -/
@[expose]
def tijmsWeights (μ : Measure ℝ) (θ : ℝ) (k : ℕ) : ℝ :=
  μ.real (Ioc ((k : ℝ) * θ) (((k : ℝ) + 1) * θ))

/-- Definitional unfolding of `tijmsWeights`. -/
theorem tijmsWeights_def (μ : Measure ℝ) (θ : ℝ) (k : ℕ) :
    tijmsWeights μ θ k = μ.real (Ioc ((k : ℝ) * θ) (((k : ℝ) + 1) * θ)) := rfl

/-- Every Tijms weight is nonnegative. -/
theorem tijmsWeights_nonneg (μ : Measure ℝ) (θ : ℝ) (k : ℕ) : 0 ≤ tijmsWeights μ θ k :=
  measureReal_nonneg

/-- For a probability measure `μ` and `0 ≤ θ`, `tijmsWeights μ θ k` equals the CDF increment
`cdf μ ((k + 1) * θ) - cdf μ (k * θ)`. -/
theorem tijmsWeights_eq_cdf_sub {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {θ : ℝ} (hθ : 0 ≤ θ) (k : ℕ) :
    tijmsWeights μ θ k = cdf μ (((k : ℝ) + 1) * θ) - cdf μ ((k : ℝ) * θ) := by
  rw [tijmsWeights_def, Measure.measureReal_Ioc_eq_cdf_sub μ (by nlinarith)]

/-- For a probability measure `μ` supported on `(0, ∞)` and `0 < θ`, the Tijms weights
`tijmsWeights μ θ` sum to `1`. -/
theorem hasSum_tijmsWeights {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : μ (Iic 0) = 0)
    {θ : ℝ} (hθ : 0 < θ) : HasSum (tijmsWeights μ θ) 1 := by
  let s : ℕ → Set ℝ := fun k ↦ Ioc ((k : ℝ) * θ) (((k : ℝ) + 1) * θ)
  have hs_meas : ∀ k, MeasurableSet (s k) := fun _ ↦ measurableSet_Ioc
  -- Step 1: The discretization intervals `(k * θ, (k + 1) * θ]` are pairwise disjoint.
  have hs_disj : Pairwise fun i j ↦ Disjoint (s i) (s j) := by
    intro i j hij
    rw [Set.disjoint_left]
    intro x hi hj
    rcases lt_or_gt_of_ne hij with h | h
    · have hij' : ((i : ℝ) + 1) ≤ (j : ℝ) := by exact_mod_cast Nat.succ_le_of_lt h
      have hmul : ((i : ℝ) + 1) * θ ≤ (j : ℝ) * θ := mul_le_mul_of_nonneg_right hij' hθ.le
      linarith [hi.2, hj.1]
    · have hji' : ((j : ℝ) + 1) ≤ (i : ℝ) := by exact_mod_cast Nat.succ_le_of_lt h
      have hmul : ((j : ℝ) + 1) * θ ≤ (i : ℝ) * θ := mul_le_mul_of_nonneg_right hji' hθ.le
      linarith [hj.2, hi.1]
  -- Step 2: Their countable union covers `(0, ∞)`.
  have hs_union : (⋃ k : ℕ, s k) = Ioi (0 : ℝ) := by
    ext x
    simp only [mem_iUnion, mem_Ioc, mem_Ioi, s]
    constructor
    · rintro ⟨k, hkx, -⟩
      exact (mul_nonneg (Nat.cast_nonneg k) hθ.le).trans_lt hkx
    · intro hx
      have hpos : 0 < x / θ := div_pos hx hθ
      have hceil_pos : 0 < ⌈x / θ⌉₊ := Nat.ceil_pos.mpr hpos
      refine ⟨⌈x / θ⌉₊ - 1, ?_, ?_⟩
      · have hlt : ((⌈x / θ⌉₊ - 1 : ℕ) : ℝ) < x / θ :=
          Nat.lt_ceil.mp (Nat.sub_lt hceil_pos zero_lt_one)
        exact (lt_div_iff₀ hθ).mp hlt
      · have hle : x / θ ≤ (((⌈x / θ⌉₊ - 1 : ℕ) : ℝ) + 1) := by
          have hadd : (⌈x / θ⌉₊ - 1 : ℕ) + 1 = ⌈x / θ⌉₊ := Nat.sub_add_cancel hceil_pos
          calc
            x / θ ≤ (⌈x / θ⌉₊ : ℝ) := Nat.le_ceil _
            _ = (((⌈x / θ⌉₊ - 1 : ℕ) + 1 : ℕ) : ℝ) := by rw [hadd]
            _ = ((⌈x / θ⌉₊ - 1 : ℕ) : ℝ) + 1 := by push_cast; ring
        exact (div_le_iff₀ hθ).mp hle
  -- Step 3: Countable additivity on `(0, ∞)` yields `HasSum (tijmsWeights μ θ) 1`.
  have hmeas_union : ∑' k : ℕ, μ (s k) = 1 := by
    rw [← measure_iUnion hs_disj hs_meas, hs_union, ← compl_Iic,
      measure_compl measurableSet_Iic (measure_ne_top μ _), hμ, measure_univ, tsub_zero]
  have hne_top : (∑' k : ℕ, μ (s k)) ≠ ⊤ := by
    rw [hmeas_union]
    exact ENNReal.one_ne_top
  have hsum_one : ∑' k : ℕ, (μ (s k)).toReal = 1 := by
    rw [← ENNReal.tsum_toReal_eq fun k ↦ measure_ne_top μ (s k), hmeas_union, ENNReal.toReal_one]
  have hhas := ENNReal.hasSum_toReal hne_top
  rw [hsum_one] at hhas
  exact hhas

/-- The Tijms mixed Erlang approximation of a measure `μ` at scale `θ`. -/
@[expose]
def tijmsMeasure (μ : Measure ℝ) (θ : ℝ) : Measure ℝ :=
  mixedErlangMeasure (tijmsWeights μ θ) θ

/-- Definitional unfolding of `tijmsMeasure`. -/
theorem tijmsMeasure_def (μ : Measure ℝ) (θ : ℝ) :
    tijmsMeasure μ θ = mixedErlangMeasure (tijmsWeights μ θ) θ := rfl

/-- For a probability measure `μ` with `μ (Iic 0) = 0` and `0 < θ`, `tijmsMeasure μ θ` is a
probability measure. -/
theorem isProbabilityMeasure_tijmsMeasure {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : μ (Iic 0) = 0) {θ : ℝ} (hθ : 0 < θ) :
    IsProbabilityMeasure (tijmsMeasure μ θ) :=
  isProbabilityMeasure_mixedErlangMeasure (tijmsWeights_nonneg μ θ)
    (hasSum_tijmsWeights hμ hθ) hθ

/-- Every `tijmsMeasure μ θ` assigns zero mass to `(-∞, 0]`. -/
@[simp]
theorem tijmsMeasure_Iic_zero (μ : Measure ℝ) (θ : ℝ) :
    tijmsMeasure μ θ (Iic 0) = 0 :=
  mixedErlangMeasure_Iic_zero _ _

/-- Closed-form cumulative distribution function of `tijmsMeasure μ θ` as an Erlang mixture series
of regularized lower incomplete Gamma functions. -/
theorem cdf_tijmsMeasure {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : μ (Iic 0) = 0)
    {θ : ℝ} (hθ : 0 < θ) (x : ℝ) :
    cdf (tijmsMeasure μ θ) x =
      ∑' k : ℕ, tijmsWeights μ θ k * TauCeti.regularizedGamma ((k + 1 : ℕ) : ℝ) (x / θ) := by
  have hprob : IsProbabilityMeasure (tijmsMeasure μ θ) :=
    isProbabilityMeasure_tijmsMeasure hμ hθ
  rw [cdf_eq_real, measureReal_def, tijmsMeasure_def, mixedErlangMeasure_eq_sum,
    Measure.sum_apply _ measurableSet_Iic]
  have hfin : ∀ k : ℕ,
      (ENNReal.ofReal (tijmsWeights μ θ k) •
        gammaScaleMeasure ((k + 1 : ℕ) : ℝ) θ) (Iic x) ≠ ⊤ := by
    intro k
    have hkprob : IsProbabilityMeasure (gammaScaleMeasure ((k + 1 : ℕ) : ℝ) θ) :=
      isProbabilityMeasure_gammaScaleMeasure (by positivity) hθ
    rw [_root_.smul_apply, smul_eq_mul]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
  rw [ENNReal.tsum_toReal_eq hfin]
  refine tsum_congr fun k ↦ ?_
  have hkprob : IsProbabilityMeasure (gammaScaleMeasure ((k + 1 : ℕ) : ℝ) θ) :=
    isProbabilityMeasure_gammaScaleMeasure (by positivity) hθ
  rw [_root_.smul_apply, smul_eq_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (tijmsWeights_nonneg μ θ k), ← measureReal_def, ← cdf_eq_real,
    cdf_gammaScaleMeasure (by positivity) hθ x]

end TijmsMeasure

/-! ### Section 2: Chebyshev Tail Bounds and Tijms Convergence -/

section TijmsConvergence

/-- Chebyshev concentration inequality for `gammaScaleMeasure α θ`: for `0 < α`, `0 < θ`, and
`0 < c`, the probability that `c ≤ |y - α * θ|` is at most `α * θ ^ 2 / c ^ 2`. -/
theorem chebyshev_gammaScaleMeasure {α θ c : ℝ} (hα : 0 < α) (hθ : 0 < θ) (hc : 0 < c) :
    (gammaScaleMeasure α θ).real {y | c ≤ |y - α * θ|} ≤ α * θ ^ 2 / c ^ 2 := by
  have hprob : IsProbabilityMeasure (gammaScaleMeasure α θ) :=
    isProbabilityMeasure_gammaScaleMeasure hα hθ
  have hr : 0 < θ⁻¹ := inv_pos.mpr hθ
  have hmem : MemLp id 2 (gammaScaleMeasure α θ) := by
    rw [gammaScaleMeasure_def]
    exact TauCeti.Probability.memLp_id_gammaMeasure hα hr
  have hmean : ∫ x : ℝ, x ∂gammaScaleMeasure α θ = α * θ := by
    rw [gammaScaleMeasure_def, TauCeti.Probability.integral_id_gammaMeasure hα hr, div_inv_eq_mul]
  have hvar : variance id (gammaScaleMeasure α θ) = α * θ ^ 2 := by
    rw [gammaScaleMeasure_def, TauCeti.Probability.variance_id_gammaMeasure hα hr, inv_pow,
      div_inv_eq_mul]
  have hcheb := meas_ge_le_variance_div_sq hmem hc
  simp only [id_eq] at hcheb
  rw [hmean, hvar] at hcheb
  rw [measureReal_def]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hcheb).trans
    (ENNReal.toReal_ofReal (by positivity)).le

/-- Chebyshev upper-tail bound for `gammaScaleMeasure α θ`: when `α * θ ≤ x - δ / 2`, the survival
probability `1 - P(α, x / θ)` is at most `4 * x * θ / δ ^ 2`. -/
theorem one_sub_regularizedGamma_le_of_mul_le {α θ x δ : ℝ} (hα : 0 < α) (hθ : 0 < θ)
    (hδ : 0 < δ) (hle : α * θ ≤ x - δ / 2) :
    1 - TauCeti.regularizedGamma α (x / θ) ≤ 4 * x * θ / δ ^ 2 := by
  have hprob : IsProbabilityMeasure (gammaScaleMeasure α θ) :=
    isProbabilityMeasure_gammaScaleMeasure hα hθ
  have hcdf : 1 - TauCeti.regularizedGamma α (x / θ) = (gammaScaleMeasure α θ).real (Ioi x) := by
    rw [← cdf_gammaScaleMeasure hα hθ x, Measure.measureReal_Ioi_eq_one_sub_cdf]
  have hsub : Ioi x ⊆ {y : ℝ | δ / 2 ≤ |y - α * θ|} := by
    intro y hy
    rw [Set.mem_ofPred_eq]
    have hy' : x < y := hy
    exact le_trans (by linarith) (le_abs_self (y - α * θ))
  have hx : α * θ ≤ x := by linarith
  calc
    1 - TauCeti.regularizedGamma α (x / θ)
        = (gammaScaleMeasure α θ).real (Ioi x) := hcdf
    _ ≤ (gammaScaleMeasure α θ).real {y : ℝ | δ / 2 ≤ |y - α * θ|} := measureReal_mono hsub
    _ ≤ α * θ ^ 2 / (δ / 2) ^ 2 := chebyshev_gammaScaleMeasure hα hθ (half_pos hδ)
    _ = 4 * (α * θ) * θ / δ ^ 2 := by ring
    _ ≤ 4 * x * θ / δ ^ 2 := by gcongr

/-- Chebyshev lower-tail bound for `gammaScaleMeasure α θ`: when `0 < x` and `x + δ / 2 ≤ α * θ`,
the CDF `P(α, x / θ)` is at most `4 * (x + δ / 2) * θ / δ ^ 2`. -/
theorem regularizedGamma_le_of_le_mul {α θ x δ : ℝ} (hα : 0 < α) (hθ : 0 < θ)
    (hx : 0 < x) (hδ : 0 < δ) (hle : x + δ / 2 ≤ α * θ) :
    TauCeti.regularizedGamma α (x / θ) ≤ 4 * (x + δ / 2) * θ / δ ^ 2 := by
  have hprob : IsProbabilityMeasure (gammaScaleMeasure α θ) :=
    isProbabilityMeasure_gammaScaleMeasure hα hθ
  have hcdf : TauCeti.regularizedGamma α (x / θ) = (gammaScaleMeasure α θ).real (Iic x) := by
    rw [← cdf_gammaScaleMeasure hα hθ x, cdf_eq_real]
  have hc : 0 < α * θ - x := by linarith
  have hsub : Iic x ⊆ {y : ℝ | α * θ - x ≤ |y - α * θ|} := by
    intro y hy
    rw [Set.mem_ofPred_eq]
    have hy' : y ≤ x := hy
    exact le_trans (by linarith) (neg_le_abs (y - α * θ))
  have hfrac : α * θ / (α * θ - x) ^ 2 ≤ (x + δ / 2) / (δ / 2) ^ 2 := by
    have hd2 : 0 < δ / 2 := half_pos hδ
    have hdle : δ / 2 ≤ α * θ - x := by linarith
    have hsplit1 : α * θ / (α * θ - x) ^ 2 = x / (α * θ - x) ^ 2 + 1 / (α * θ - x) := by
      have hc0 : α * θ - x ≠ 0 := hc.ne'
      field_simp
      ring
    have hsplit2 : (x + δ / 2) / (δ / 2) ^ 2 = x / (δ / 2) ^ 2 + 1 / (δ / 2) := by
      field_simp [hd2.ne']
    rw [hsplit1, hsplit2]
    gcongr
  calc
    TauCeti.regularizedGamma α (x / θ)
        = (gammaScaleMeasure α θ).real (Iic x) := hcdf
    _ ≤ (gammaScaleMeasure α θ).real {y : ℝ | α * θ - x ≤ |y - α * θ|} := measureReal_mono hsub
    _ ≤ α * θ ^ 2 / (α * θ - x) ^ 2 := chebyshev_gammaScaleMeasure hα hθ hc
    _ = α * θ / (α * θ - x) ^ 2 * θ := by ring
    _ ≤ (x + δ / 2) / (δ / 2) ^ 2 * θ := by gcongr
    _ = 4 * (x + δ / 2) * θ / δ ^ 2 := by ring

private lemma cdf_eq_zero_of_Iic_zero {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : μ (Iic 0) = 0) {x : ℝ} (hx : x ≤ 0) : cdf μ x = 0 := by
  rw [cdf_eq_real, measureReal_def, measure_mono_null (Iic_subset_Iic.mpr hx) hμ,
    ENNReal.toReal_zero]

private lemma sum_range_tijmsWeights_eq_cdf {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : μ (Iic 0) = 0) {θ : ℝ} (hθ : 0 < θ) (N : ℕ) :
    ∑ k ∈ Finset.range N, tijmsWeights μ θ k = cdf μ ((N : ℝ) * θ) := by
  have hterm : ∀ k : ℕ,
      tijmsWeights μ θ k = cdf μ (((k + 1 : ℕ) : ℝ) * θ) - cdf μ ((k : ℝ) * θ) := by
    intro k
    simpa only [Nat.cast_add, Nat.cast_one] using tijmsWeights_eq_cdf_sub hθ.le k
  simp_rw [hterm]
  rw [Finset.sum_range_sub (fun k ↦ cdf μ ((k : ℝ) * θ)), Nat.cast_zero, zero_mul,
    cdf_eq_zero_of_Iic_zero hμ le_rfl, sub_zero]

private lemma tijms_lower_band_lt {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : μ (Iic 0) = 0) {x δ ε θ : ℝ} (hθ : 0 < θ) (hδ : 0 < δ)
    (hθerr : 4 * (x + δ / 2) * θ / δ ^ 2 < ε / 4)
    {K₁ : ℕ} (hK₁_le : (K₁ : ℝ) * θ ≤ x - δ / 2) :
    0 ≤ ∑ k ∈ Finset.range K₁, tijmsWeights μ θ k *
        (1 - TauCeti.regularizedGamma ((k + 1 : ℕ) : ℝ) (x / θ)) ∧
      ∑ k ∈ Finset.range K₁, tijmsWeights μ θ k *
        (1 - TauCeti.regularizedGamma ((k + 1 : ℕ) : ℝ) (x / θ)) < ε / 4 := by
  have hw_has := hasSum_tijmsWeights hμ hθ
  have hw_sum := hw_has.summable
  refine ⟨Finset.sum_nonneg fun k _ ↦ mul_nonneg (tijmsWeights_nonneg μ θ k)
      (sub_nonneg.mpr (TauCeti.regularizedGamma_le_one _ _)), ?_⟩
  have hterm : ∀ k ∈ Finset.range K₁,
      tijmsWeights μ θ k * (1 - TauCeti.regularizedGamma ((k + 1 : ℕ) : ℝ) (x / θ)) ≤
        tijmsWeights μ θ k * (4 * (x + δ / 2) * θ / δ ^ 2) := by
    intro k hk
    rw [Finset.mem_range] at hk
    have hk_le : ((k + 1 : ℕ) : ℝ) ≤ (K₁ : ℝ) := by exact_mod_cast hk
    have hmul : ((k + 1 : ℕ) : ℝ) * θ ≤ x - δ / 2 :=
      (mul_le_mul_of_nonneg_right hk_le hθ.le).trans hK₁_le
    have hcheb := one_sub_regularizedGamma_le_of_mul_le (by positivity) hθ hδ hmul
    have hcheb2 :
        1 - TauCeti.regularizedGamma ((k + 1 : ℕ) : ℝ) (x / θ) ≤ 4 * (x + δ / 2) * θ / δ ^ 2 :=
      hcheb.trans (by gcongr; linarith)
    exact mul_le_mul_of_nonneg_left hcheb2 (tijmsWeights_nonneg μ θ k)
  have hsum_le : ∑ k ∈ Finset.range K₁, tijmsWeights μ θ k ≤ 1 := by
    rw [← hw_has.tsum_eq]
    exact hw_sum.sum_le_tsum _ fun k _ ↦ tijmsWeights_nonneg μ θ k
  have hpos_x : 0 < x + δ / 2 := by
    have hK₁_nn : 0 ≤ (K₁ : ℝ) * θ := by positivity
    linarith
  calc
    ∑ k ∈ Finset.range K₁,
        tijmsWeights μ θ k * (1 - TauCeti.regularizedGamma ((k + 1 : ℕ) : ℝ) (x / θ))
        ≤ ∑ k ∈ Finset.range K₁, tijmsWeights μ θ k * (4 * (x + δ / 2) * θ / δ ^ 2) :=
        Finset.sum_le_sum hterm
    _ = (∑ k ∈ Finset.range K₁, tijmsWeights μ θ k) * (4 * (x + δ / 2) * θ / δ ^ 2) :=
        (Finset.sum_mul _ _ _).symm
    _ ≤ 1 * (4 * (x + δ / 2) * θ / δ ^ 2) :=
        mul_le_mul_of_nonneg_right hsum_le (by positivity)
    _ < ε / 4 := by linarith

private lemma tijms_middle_band_lt {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : μ (Iic 0) = 0) {x ε θ : ℝ} (hθ : 0 < θ) {K₁ M : ℕ} (hK₁M : K₁ ≤ M)
    (hK₁_cont : |cdf μ ((K₁ : ℝ) * θ) - cdf μ x| < ε / 8)
    (hM_cont : |cdf μ ((M : ℝ) * θ) - cdf μ x| < ε / 8) :
    0 ≤ ∑ k ∈ Finset.Ico K₁ M, tijmsWeights μ θ k *
        TauCeti.regularizedGamma ((k + 1 : ℕ) : ℝ) (x / θ) ∧
      ∑ k ∈ Finset.Ico K₁ M, tijmsWeights μ θ k *
        TauCeti.regularizedGamma ((k + 1 : ℕ) : ℝ) (x / θ) < ε / 4 := by
  refine ⟨Finset.sum_nonneg fun k _ ↦ mul_nonneg (tijmsWeights_nonneg μ θ k)
      (TauCeti.regularizedGamma_nonneg _ _), ?_⟩
  have hsum_ico :
      ∑ k ∈ Finset.Ico K₁ M, tijmsWeights μ θ k = cdf μ ((M : ℝ) * θ) - cdf μ ((K₁ : ℝ) * θ) := by
    have hadd := Finset.sum_range_add_sum_Ico (tijmsWeights μ θ) hK₁M
    rw [sum_range_tijmsWeights_eq_cdf hμ hθ M, sum_range_tijmsWeights_eq_cdf hμ hθ K₁] at hadd
    linarith
  have hdiff1 := abs_lt.mp hM_cont
  have hdiff2 := abs_lt.mp hK₁_cont
  calc
    ∑ k ∈ Finset.Ico K₁ M,
        tijmsWeights μ θ k * TauCeti.regularizedGamma ((k + 1 : ℕ) : ℝ) (x / θ)
        ≤ ∑ k ∈ Finset.Ico K₁ M, tijmsWeights μ θ k := Finset.sum_le_sum fun k _ ↦
            mul_le_of_le_one_right (tijmsWeights_nonneg μ θ k)
              (TauCeti.regularizedGamma_le_one _ _)
    _ = cdf μ ((M : ℝ) * θ) - cdf μ ((K₁ : ℝ) * θ) := hsum_ico
    _ < ε / 4 := by linarith

private lemma tijms_upper_band_lt {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : μ (Iic 0) = 0) {x δ ε θ : ℝ} (hx : 0 < x) (hθ : 0 < θ) (hδ : 0 < δ)
    (hθerr : 4 * (x + δ / 2) * θ / δ ^ 2 < ε / 4)
    {M : ℕ} (hM_ge : x + δ / 2 ≤ ((M + 1 : ℕ) : ℝ) * θ) :
    0 ≤ ∑' k : ℕ, tijmsWeights μ θ (k + M) *
        TauCeti.regularizedGamma ((k + M + 1 : ℕ) : ℝ) (x / θ) ∧
      ∑' k : ℕ, tijmsWeights μ θ (k + M) *
        TauCeti.regularizedGamma ((k + M + 1 : ℕ) : ℝ) (x / θ) < ε / 4 := by
  let w := tijmsWeights μ θ
  let p : ℕ → ℝ := fun k ↦ TauCeti.regularizedGamma ((k + 1 : ℕ) : ℝ) (x / θ)
  have hw_has := hasSum_tijmsWeights hμ hθ
  have hw_sum := hw_has.summable
  have hwp_sum : Summable (fun k ↦ w k * p k) :=
    Summable.of_nonneg_of_le
      (fun k ↦ mul_nonneg (tijmsWeights_nonneg μ θ k) (TauCeti.regularizedGamma_nonneg _ _))
      (fun k ↦ mul_le_of_le_one_right (tijmsWeights_nonneg μ θ k)
        (TauCeti.regularizedGamma_le_one _ _))
      hw_sum
  have htail_sum : Summable (fun k : ℕ ↦ w (k + M)) :=
    hw_sum.comp_injective (add_left_injective M)
  have htail_wp : Summable (fun k : ℕ ↦ w (k + M) * p (k + M)) :=
    hwp_sum.comp_injective (add_left_injective M)
  refine ⟨tsum_nonneg fun k ↦
      mul_nonneg (tijmsWeights_nonneg μ θ (k + M)) (TauCeti.regularizedGamma_nonneg _ _), ?_⟩
  have hterm : ∀ k : ℕ, w (k + M) * p (k + M) ≤ w (k + M) * (4 * (x + δ / 2) * θ / δ ^ 2) := by
    intro k
    have hk_ge : ((M + 1 : ℕ) : ℝ) ≤ ((k + M + 1 : ℕ) : ℝ) := by
      have hnat : M + 1 ≤ k + M + 1 := by omega
      exact_mod_cast hnat
    have hmul : x + δ / 2 ≤ ((k + M + 1 : ℕ) : ℝ) * θ :=
      hM_ge.trans (mul_le_mul_of_nonneg_right hk_ge hθ.le)
    have hcheb := regularizedGamma_le_of_le_mul (by positivity) hθ hx hδ hmul
    exact mul_le_mul_of_nonneg_left hcheb (tijmsWeights_nonneg μ θ (k + M))
  have hsum_le : ∑' k : ℕ, w (k + M) ≤ 1 := by
    have hsplit_w := hw_sum.sum_add_tsum_nat_add M
    rw [hw_has.tsum_eq] at hsplit_w
    have hnonneg_pref : 0 ≤ ∑ k ∈ Finset.range M, w k :=
      Finset.sum_nonneg fun k _ ↦ tijmsWeights_nonneg μ θ k
    linarith
  calc
    ∑' k : ℕ, w (k + M) * p (k + M)
        ≤ ∑' k : ℕ, w (k + M) * (4 * (x + δ / 2) * θ / δ ^ 2) :=
        htail_wp.tsum_le_tsum hterm (htail_sum.mul_right _)
    _ = (∑' k : ℕ, w (k + M)) * (4 * (x + δ / 2) * θ / δ ^ 2) := tsum_mul_right
    _ ≤ 1 * (4 * (x + δ / 2) * θ / δ ^ 2) := mul_le_mul_of_nonneg_right hsum_le (by positivity)
    _ < ε / 4 := by linarith

private lemma tijms_cdf_error_bound {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : μ (Iic 0) = 0) {x δ ε θ : ℝ} (hx : 0 < x) (hδ : 0 < δ) (hδx : δ ≤ x / 2)
    (hcont : ∀ y ∈ Icc (x - δ) (x + δ), |cdf μ y - cdf μ x| < ε / 8)
    (hθ : 0 < θ) (hθδ : θ < δ / 2) (hθerr : 4 * (x + δ / 2) * θ / δ ^ 2 < ε / 4) :
    |cdf (tijmsMeasure μ θ) x - cdf μ x| < ε := by
  let w := tijmsWeights μ θ
  let p : ℕ → ℝ := fun k ↦ TauCeti.regularizedGamma ((k + 1 : ℕ) : ℝ) (x / θ)
  have hw_sum : Summable w := (hasSum_tijmsWeights hμ hθ).summable
  have hwp_sum : Summable (fun k ↦ w k * p k) :=
    Summable.of_nonneg_of_le
      (fun k ↦ mul_nonneg (tijmsWeights_nonneg μ θ k) (TauCeti.regularizedGamma_nonneg _ _))
      (fun k ↦ mul_le_of_le_one_right (tijmsWeights_nonneg μ θ k)
        (TauCeti.regularizedGamma_le_one _ _))
      hw_sum
  -- Step 1: Locate cutoff indices `K₁ ≤ M` framing `[x - δ / 2, x + δ / 2]`.
  let K₁ : ℕ := ⌊(x - δ / 2) / θ⌋₊
  let K₂ : ℕ := ⌈(x + δ / 2) / θ⌉₊
  have hK₂_pos : 0 < K₂ := Nat.ceil_pos.mpr (div_pos (by linarith) hθ)
  let M : ℕ := K₂ - 1
  have hM_succ : M + 1 = K₂ := Nat.sub_add_cancel hK₂_pos
  have hK₁_le : (K₁ : ℝ) * θ ≤ x - δ / 2 :=
    (le_div_iff₀ hθ).mp (Nat.floor_le (div_nonneg (by linarith) hθ.le))
  have hM_ge : x + δ / 2 ≤ ((M + 1 : ℕ) : ℝ) * θ := by
    rw [hM_succ]
    exact (div_le_iff₀ hθ).mp (Nat.le_ceil _)
  have hK₁M : K₁ ≤ M := by
    have hK₂_ge : x + δ / 2 ≤ (K₂ : ℝ) * θ := (div_le_iff₀ hθ).mp (Nat.le_ceil _)
    have hlt : (K₁ : ℝ) * θ < (K₂ : ℝ) * θ := by linarith
    exact Nat.le_pred_of_lt (by exact_mod_cast lt_of_mul_lt_mul_right hlt hθ.le)
  have hK₁_mem : (K₁ : ℝ) * θ ∈ Icc (x - δ) (x + δ) := by
    have h1 : x - δ / 2 < ((K₁ : ℝ) + 1) * θ := (div_lt_iff₀ hθ).mp (Nat.lt_floor_add_one _)
    exact ⟨by linarith, by linarith⟩
  have hM_mem : (M : ℝ) * θ ∈ Icc (x - δ) (x + δ) := by
    have hhi : (M : ℝ) * θ < x + δ / 2 := (lt_div_iff₀ hθ).mp (Nat.lt_ceil.mp (by omega))
    have hcast : (((M + 1 : ℕ) : ℝ) * θ) = (M : ℝ) * θ + θ := by push_cast; ring
    exact ⟨by linarith, by linarith⟩
  -- Step 2: Bound the lower, middle, and upper bands by `ε / 4` each.
  have hpiece1 := tijms_lower_band_lt hμ hθ hδ hθerr hK₁_le
  have hpiece2 := tijms_middle_band_lt hμ hθ hK₁M
    (hcont ((K₁ : ℝ) * θ) hK₁_mem) (hcont ((M : ℝ) * θ) hM_mem)
  have hpiece3 := tijms_upper_band_lt hμ hx hθ hδ hθerr hM_ge
  have hpiece4 : |cdf μ ((K₁ : ℝ) * θ) - cdf μ x| < ε / 4 :=
    (hcont ((K₁ : ℝ) * θ) hK₁_mem).trans (by linarith)
  -- Step 3: Split `cdf (tijmsMeasure μ θ) x - cdf μ (K₁ * θ)` across the three bands.
  have hdiff_eq : cdf (tijmsMeasure μ θ) x - cdf μ ((K₁ : ℝ) * θ) =
      -(∑ k ∈ Finset.range K₁, w k * (1 - p k)) +
        (∑ k ∈ Finset.Ico K₁ M, w k * p k) +
        (∑' k : ℕ, w (k + M) * p (k + M)) := by
    rw [cdf_tijmsMeasure hμ hθ x, ← hwp_sum.sum_add_tsum_nat_add M,
      ← Finset.sum_range_add_sum_Ico _ hK₁M, ← sum_range_tijmsWeights_eq_cdf hμ hθ K₁]
    have hsub : ∑ k ∈ Finset.range K₁, w k * p k - ∑ k ∈ Finset.range K₁, w k =
        -(∑ k ∈ Finset.range K₁, w k * (1 - p k)) := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      ring
    linarith
  have htri : |cdf (tijmsMeasure μ θ) x - cdf μ ((K₁ : ℝ) * θ)| < 3 * (ε / 4) := by
    rw [hdiff_eq]
    have habs1 : |-(∑ k ∈ Finset.range K₁, w k * (1 - p k))| < ε / 4 := by
      rw [abs_neg, abs_of_nonneg hpiece1.1]; exact hpiece1.2
    have habs2 : |∑ k ∈ Finset.Ico K₁ M, w k * p k| < ε / 4 := by
      rw [abs_of_nonneg hpiece2.1]; exact hpiece2.2
    have habs3 : |∑' k : ℕ, w (k + M) * p (k + M)| < ε / 4 := by
      rw [abs_of_nonneg hpiece3.1]; exact hpiece3.2
    calc
      |-(∑ k ∈ Finset.range K₁, w k * (1 - p k)) + (∑ k ∈ Finset.Ico K₁ M, w k * p k) +
          (∑' k : ℕ, w (k + M) * p (k + M))|
          ≤ |-(∑ k ∈ Finset.range K₁, w k * (1 - p k)) + (∑ k ∈ Finset.Ico K₁ M, w k * p k)| +
            |∑' k : ℕ, w (k + M) * p (k + M)| := abs_add_le _ _
      _ ≤ |-(∑ k ∈ Finset.range K₁, w k * (1 - p k))| + |∑ k ∈ Finset.Ico K₁ M, w k * p k| +
            |∑' k : ℕ, w (k + M) * p (k + M)| := by gcongr; exact abs_add_le _ _
      _ < ε / 4 + ε / 4 + ε / 4 := by linarith
      _ = 3 * (ε / 4) := by ring
  -- Step 4: Combine with `|cdf μ (K₁ * θ) - cdf μ x| < ε / 4`.
  calc
    |cdf (tijmsMeasure μ θ) x - cdf μ x|
        = |(cdf (tijmsMeasure μ θ) x - cdf μ ((K₁ : ℝ) * θ)) +
            (cdf μ ((K₁ : ℝ) * θ) - cdf μ x)| := by ring_nf
    _ ≤ |cdf (tijmsMeasure μ θ) x - cdf μ ((K₁ : ℝ) * θ)| +
          |cdf μ ((K₁ : ℝ) * θ) - cdf μ x| := abs_add_le _ _
    _ < 3 * (ε / 4) + ε / 4 := by linarith
    _ = ε := by ring

/-- **Tijms pointwise CDF convergence**: at every continuity point `x` of `cdf μ`,
`cdf (tijmsMeasure μ θ) x → cdf μ x` as `θ → 0⁺`. -/
theorem tendsto_cdf_tijmsMeasure_of_continuousAt {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : μ (Iic 0) = 0) {x : ℝ} (hx : ContinuousAt (cdf μ) x) :
    Tendsto (fun θ ↦ cdf (tijmsMeasure μ θ) x) (𝓝[>] 0) (𝓝 (cdf μ x)) := by
  rcases le_or_gt x 0 with hx0 | hx0
  -- Case 1: For `x ≤ 0`, both CDFs vanish identically on `(0, ∞)`.
  · rw [cdf_eq_zero_of_Iic_zero hμ hx0]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with θ hθ
    have hprob : IsProbabilityMeasure (tijmsMeasure μ θ) :=
      isProbabilityMeasure_tijmsMeasure hμ hθ
    exact (cdf_eq_zero_of_Iic_zero (tijmsMeasure_Iic_zero μ θ) hx0).symm
  -- Case 2: For `x > 0`, pick a continuity window `δ ≤ x / 2` and apply `tijms_cdf_error_bound`.
  · rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    obtain ⟨η, hη, hcont⟩ := Metric.continuousAt_iff.mp hx (ε / 8) (by positivity)
    set δ : ℝ := min (x / 2) (η / 2)
    have hδ : 0 < δ := lt_min (half_pos hx0) (half_pos hη)
    have hδx : δ ≤ x / 2 := min_le_left _ _
    have hcont_Icc : ∀ y ∈ Icc (x - δ) (x + δ), |cdf μ y - cdf μ x| < ε / 8 := by
      intro y hy
      rw [← Real.dist_eq]
      refine hcont ?_
      rw [Real.dist_eq]
      have hδle : δ ≤ η / 2 := min_le_right _ _
      have habs : |y - x| ≤ δ := abs_sub_le_iff.mpr ⟨by linarith [hy.2], by linarith [hy.1]⟩
      linarith
    set θ₀ : ℝ := min (δ / 2) (ε * δ ^ 2 / (16 * (x + δ / 2)))
    have hθ₀ : 0 < θ₀ := lt_min (half_pos hδ) (by positivity)
    refine ⟨θ₀, hθ₀, fun {θ} hθ_mem hθ_dist ↦ ?_⟩
    have hθ : 0 < θ := hθ_mem
    have hθ_lt : θ < θ₀ := by simpa [Real.dist_eq, abs_of_pos hθ] using hθ_dist
    have hθδ : θ < δ / 2 := hθ_lt.trans_le (min_le_left _ _)
    have hθ_bound : θ < ε * δ ^ 2 / (16 * (x + δ / 2)) := hθ_lt.trans_le (min_le_right _ _)
    have hθerr : 4 * (x + δ / 2) * θ / δ ^ 2 < ε / 4 := by
      have hpos2 : 0 < δ ^ 2 := sq_pos_of_pos hδ
      rw [div_lt_iff₀ hpos2]
      have h1 : 16 * (x + δ / 2) * θ < ε * δ ^ 2 := by
        calc
          16 * (x + δ / 2) * θ = (16 * (x + δ / 2)) * θ := by ring
          _ < (16 * (x + δ / 2)) * (ε * δ ^ 2 / (16 * (x + δ / 2))) :=
              mul_lt_mul_of_pos_left hθ_bound (by positivity)
          _ = ε * δ ^ 2 := by field_simp
      linarith
    rw [Real.dist_eq]
    exact tijms_cdf_error_bound hμ hx0 hδ hδx hcont_Icc hθ hθδ hθerr

/-- For an atomless probability measure `μ` supported on `(0, ∞)`, `cdf (tijmsMeasure μ θ) x →
cdf μ x` as `θ → 0⁺` for every `x : ℝ`. -/
theorem tendsto_cdf_tijmsMeasure {μ : Measure ℝ} [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (hμ : μ (Iic 0) = 0) (x : ℝ) :
    Tendsto (fun θ ↦ cdf (tijmsMeasure μ θ) x) (𝓝[>] 0) (𝓝 (cdf μ x)) :=
  tendsto_cdf_tijmsMeasure_of_continuousAt hμ (Measure.continuous_cdf_of_noAtoms μ).continuousAt

/-- **Tijms weak convergence theorem**: for any probability measure `μ` supported on `(0, ∞)`,
`tijmsMeasure μ θ` converges weakly to `μ` in `ProbabilityMeasure ℝ` as `θ → 0⁺`. -/
theorem tendsto_tijmsMeasure {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : μ (Iic 0) = 0) :
    Tendsto (β := ProbabilityMeasure ℝ) (fun θ : ℝ ↦ if h : 0 < θ then
        (⟨tijmsMeasure μ θ, isProbabilityMeasure_tijmsMeasure hμ h⟩ : ProbabilityMeasure ℝ)
      else (⟨μ, inferInstance⟩ : ProbabilityMeasure ℝ))
      (𝓝[>] 0) (𝓝 (⟨μ, inferInstance⟩ : ProbabilityMeasure ℝ)) := by
  let f : ℝ → ProbabilityMeasure ℝ := fun θ ↦ if h : 0 < θ then
    ⟨tijmsMeasure μ θ, isProbabilityMeasure_tijmsMeasure hμ h⟩ else ⟨μ, inferInstance⟩
  let μp : ProbabilityMeasure ℝ := ⟨μ, inferInstance⟩
  change Tendsto f (𝓝[>] 0) (𝓝 μp)
  rw [ProbabilityMeasure.tendsto_iff_forall_continuousAt_tendsto_cdf]
  intro x hx
  have hev : (fun θ : ℝ ↦ cdf (f θ : Measure ℝ) x) =ᶠ[𝓝[>] 0]
      fun θ ↦ cdf (tijmsMeasure μ θ) x := by
    filter_upwards [self_mem_nhdsWithin] with θ hθ
    have hθ' : 0 < θ := hθ
    simp only [f, hθ', ↓reduceDIte]
    rfl
  exact (tendsto_cdf_tijmsMeasure_of_continuousAt hμ hx).congr' hev.symm

/-- Sequence form of **Tijms weak convergence**: for any positive sequence `θ n → 0`,
`tijmsMeasure μ (θ n)` converges weakly to `μ` in `ProbabilityMeasure ℝ`. -/
theorem tendsto_tijmsMeasure_seq {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : μ (Iic 0) = 0)
    {θ : ℕ → ℝ} (hθ_pos : ∀ n, 0 < θ n) (hθ_lim : Tendsto θ atTop (𝓝 0)) :
    Tendsto (β := ProbabilityMeasure ℝ) (fun n ↦
      (⟨tijmsMeasure μ (θ n), isProbabilityMeasure_tijmsMeasure hμ (hθ_pos n)⟩ :
        ProbabilityMeasure ℝ)) atTop (𝓝 (⟨μ, inferInstance⟩ : ProbabilityMeasure ℝ)) := by
  have ht : Tendsto θ atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hθ_lim
      (Eventually.of_forall hθ_pos)
  refine ((tendsto_tijmsMeasure hμ).comp ht).congr fun n ↦ ?_
  simp only [Function.comp_apply, hθ_pos n, ↓reduceDIte]
  rfl

end TijmsConvergence

/-! ### Section 3: Sharpness Counterexamples -/

section SharpnessCounterexamples

/-- Discretizing `Measure.dirac 1` at step size `1 / (m + 1)` puts unit weight at index `k = m`
and zero weight elsewhere. -/
theorem tijmsWeights_dirac_one_inv_succ (m k : ℕ) :
    tijmsWeights (Measure.dirac 1) (1 / ((m : ℝ) + 1)) k = if k = m then 1 else 0 := by
  rw [tijmsWeights_def, measureReal_def, Measure.dirac_apply' _ measurableSet_Ioc]
  have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hmem : (1 : ℝ) ∈ Ioc ((k : ℝ) * (1 / ((m : ℝ) + 1)))
      (((k : ℝ) + 1) * (1 / ((m : ℝ) + 1))) ↔ k = m := by
    simp only [mem_Ioc, mul_one_div]
    constructor
    · rintro ⟨hlt, hle⟩
      have h1 : (k : ℝ) < (m : ℝ) + 1 := by
        simpa using (div_lt_iff₀ hm_pos).mp hlt
      have h2 : (m : ℝ) + 1 ≤ (k : ℝ) + 1 := by
        simpa using (le_div_iff₀ hm_pos).mp hle
      have hk1 : k < m + 1 := by exact_mod_cast h1
      have hk2 : m ≤ k := by exact_mod_cast (by linarith : (m : ℝ) ≤ (k : ℝ))
      omega
    · rintro rfl
      refine ⟨(div_lt_one hm_pos).mpr (by linarith), (one_le_div hm_pos).mpr le_rfl⟩
  by_cases hkm : k = m
  · have hmem' : (1 : ℝ) ∈ Ioc ((k : ℝ) * (1 / ((m : ℝ) + 1)))
        (((k : ℝ) + 1) * (1 / ((m : ℝ) + 1))) := hmem.mpr hkm
    rw [Set.indicator_of_mem hmem', Pi.one_apply, ENNReal.toReal_one, ite_eq_left hkm]
  · have hmem' : (1 : ℝ) ∉ Ioc ((k : ℝ) * (1 / ((m : ℝ) + 1)))
        (((k : ℝ) + 1) * (1 / ((m : ℝ) + 1))) := fun h ↦ hkm (hmem.mp h)
    rw [Set.indicator_of_notMem hmem', ENNReal.toReal_zero, ite_eq_right hkm]

/-- The Tijms approximation of `Measure.dirac 1` at step `1 / (m + 1)` is the single Erlang law
`gammaScaleMeasure ((m + 1 : ℕ) : ℝ) (1 / ((m : ℝ) + 1))`. -/
theorem tijmsMeasure_dirac_one_inv_succ (m : ℕ) :
    tijmsMeasure (Measure.dirac 1) (1 / ((m : ℝ) + 1)) =
      gammaScaleMeasure ((m + 1 : ℕ) : ℝ) (1 / ((m : ℝ) + 1)) := by
  rw [tijmsMeasure_def, mixedErlangMeasure_eq_sum]
  ext s hs
  rw [Measure.sum_apply _ hs]
  refine (tsum_eq_single m fun k hk ↦ ?_).trans ?_
  · rw [_root_.smul_apply, tijmsWeights_dirac_one_inv_succ m k, ite_eq_right hk,
      ENNReal.ofReal_zero, smul_eq_mul, zero_mul]
  · rw [_root_.smul_apply, tijmsWeights_dirac_one_inv_succ m m, ite_eq_left rfl,
      ENNReal.ofReal_one, smul_eq_mul, one_mul]

/-- **Jump-discontinuity sharpness counterexample**: for `μ = Measure.dirac 1` (which satisfies
`μ (Iic 0) = 0`), along `θ m = 1 / (m + 1)` the Tijms CDF at the discontinuity `x = 1` converges
by the central limit theorem to `1 / 2`. -/
theorem tendsto_cdf_tijmsMeasure_dirac_one_at_one :
    Tendsto (fun m : ℕ ↦ cdf (tijmsMeasure (Measure.dirac 1) (1 / ((m : ℝ) + 1))) 1)
      atTop (𝓝 (1 / 2)) := by
  -- Step 1: Set up i.i.d. centered `Exp(1) - 1` variables on `Measure.infinitePi`.
  have hprob_exp : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  let P : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ ↦ expMeasure 1)
  have hP : IsProbabilityMeasure P := inferInstance
  let E : ℕ → (ℕ → ℝ) → ℝ := fun k ω ↦ ω k
  let X : ℕ → (ℕ → ℝ) → ℝ := fun k ω ↦ ω k - 1
  have hE_law : ∀ k, HasLaw (E k) (expMeasure 1) P := fun k ↦
    (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ expMeasure 1) k).hasLaw
  have hE_indep : iIndepFun E P :=
    iIndepFun_infinitePi (X := fun (_ : ℕ) (x : ℝ) ↦ x) (fun _ ↦ measurable_id)
  have hX_indep : iIndepFun X P :=
    iIndepFun_infinitePi (X := fun (_ : ℕ) (x : ℝ) ↦ x - 1) (fun _ ↦ measurable_id.sub_const 1)
  have hX_ident : ∀ i : ℕ, IdentDistrib (X i) (X 0) P P := by
    intro i
    have hi : HasLaw (X i) ((expMeasure 1).map (fun x ↦ x - 1)) P :=
      (hasLaw_map (measurable_id.sub_const (1 : ℝ)).aemeasurable).comp (hE_law i)
    have h0 : HasLaw (X 0) ((expMeasure 1).map (fun x ↦ x - 1)) P :=
      (hasLaw_map (measurable_id.sub_const (1 : ℝ)).aemeasurable).comp (hE_law 0)
    exact ⟨hi.aemeasurable, h0.aemeasurable, hi.map_eq.trans h0.map_eq.symm⟩
  have hmean : P[X 0] = 0 := by
    have he1 : P[E 0] = ∫ x : ℝ, x ∂expMeasure 1 := (hE_law 0).integral_eq
    have hintE : Integrable (E 0) P :=
      (hE_law 0).integrable
        ((TauCeti.Probability.memLp_id_expMeasure one_pos).integrable one_le_two)
    have hsub : X 0 = fun ω ↦ E 0 ω - 1 := rfl
    rw [hsub, integral_sub hintE (integrable_const (1 : ℝ)), he1,
      TauCeti.Probability.integral_id_expMeasure one_pos, inv_one, integral_const, probReal_univ,
      smul_eq_mul, one_mul, sub_self]
  have hvar : P[X 0 ^ 2] = 1 := by
    have hcomp : P[X 0 ^ 2] = ∫ x : ℝ, (x - 1) ^ 2 ∂expMeasure 1 := by
      have hf : (fun ω ↦ X 0 ω ^ 2) = (fun x : ℝ ↦ (x - 1) ^ 2) ∘ E 0 := rfl
      change P[(fun ω ↦ X 0 ω ^ 2)] = _
      rw [hf, (hE_law 0).integral_comp (by fun_prop)]
    have hvar_eq : Var[id; expMeasure 1] = ∫ x : ℝ, (x - 1) ^ 2 ∂expMeasure 1 := by
      rw [variance_eq_integral measurable_id.aemeasurable]
      simp only [id_eq]
      rw [TauCeti.Probability.integral_id_expMeasure one_pos, inv_one]
    rw [hcomp, ← hvar_eq, TauCeti.Probability.variance_id_expMeasure one_pos, one_pow, inv_one]
  -- Step 2: Apply the central limit theorem at `x = 0`, where `cdf (gaussianReal 0 1) 0 = 1 / 2`.
  have hY : HasLaw (id : ℝ → ℝ) (gaussianReal 0 1) (gaussianReal 0 1) := HasLaw.id
  have hclt := tendstoInDistribution_inv_sqrt_mul_sum hY hmean hvar hX_indep hX_ident
  have hnull : NullSingletonClass ((gaussianReal 0 1).map (id : ℝ → ℝ)) := by
    rw [Measure.map_id]
    exact _root_.ProbabilityTheory.nullSingletonClass_gaussianReal one_ne_zero
  have hcdf_clt : Tendsto
      (fun n : ℕ ↦ cdf (P.map (fun ω ↦ (√(n : ℝ))⁻¹ * ∑ k ∈ Finset.range n, X k ω)) 0)
      atTop (𝓝 (1 / 2)) := by
    have h0 := hclt.tendsto_cdf 0
    rw [Measure.map_id, TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero] at h0
    exact h0
  have hcdf_succ := hcdf_clt.comp (tendsto_add_atTop_nat 1)
  refine hcdf_succ.congr fun m ↦ ?_
  -- Step 3: Identify the normalized `Exp(1)` sum CDF at `0` with `gammaMeasure (m + 1) 1`.
  have hsum_law : HasLaw (fun ω ↦ ∑ k ∈ Finset.range (m + 1), E k ω)
      (gammaMeasure ((m + 1 : ℕ) : ℝ) 1) P := by
    have h1 : ∀ k ∈ Finset.range (m + 1), (0 : ℝ) < (1 : ℝ) := fun _ _ ↦ one_pos
    have h2 : ∀ k ∈ Finset.range (m + 1), HasLaw (E k) (gammaMeasure 1 1) P := by
      intro k _
      have heq : expMeasure 1 = gammaMeasure 1 1 := by
        rw [← inv_one, ← gammaScaleMeasure_one_eq_expMeasure 1, gammaScaleMeasure_def, inv_one]
      simpa only [heq] using hE_law k
    have hs := hE_indep.hasLaw_sum_gammaMeasure (s := Finset.range (m + 1)) (a := fun _ ↦ (1 : ℝ))
      one_pos (Finset.nonempty_range_iff.2 (Nat.succ_ne_zero m)) h1 h2
    have hsum_shape : ∑ _k ∈ Finset.range (m + 1), (1 : ℝ) = ((m + 1 : ℕ) : ℝ) := by
      simp
    rwa [hsum_shape] at hs
  have hgam_prob : IsProbabilityMeasure (gammaMeasure ((m + 1 : ℕ) : ℝ) 1) :=
    isProbabilityMeasure_gammaMeasure (Nat.cast_pos.mpr (Nat.succ_pos m)) one_pos
  have hcdf_lhs :
      cdf (P.map (fun ω ↦ (√((m + 1 : ℕ) : ℝ))⁻¹ * ∑ k ∈ Finset.range (m + 1), X k ω)) 0 =
        cdf (gammaMeasure ((m + 1 : ℕ) : ℝ) 1) ((m : ℝ) + 1) := by
    have hm_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos m)
    have hsqrt_pos : 0 < (√((m + 1 : ℕ) : ℝ))⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr hm_pos)
    have hae_meas : AEMeasurable
        (fun ω ↦ (√((m + 1 : ℕ) : ℝ))⁻¹ * ∑ k ∈ Finset.range (m + 1), X k ω) P := by
      fun_prop
    rw [Measure.cdf_map P _ hae_meas 0, cdf_eq_real]
    have hset : {ω | (√((m + 1 : ℕ) : ℝ))⁻¹ * ∑ k ∈ Finset.range (m + 1), X k ω ≤ 0} =
        {ω | ∑ k ∈ Finset.range (m + 1), E k ω ≤ (m : ℝ) + 1} := by
      ext ω
      simp only [Set.mem_ofPred_eq, X, E]
      have hmul_iff : (√((m + 1 : ℕ) : ℝ))⁻¹ * ∑ k ∈ Finset.range (m + 1), (ω k - 1) ≤ 0 ↔
          ∑ k ∈ Finset.range (m + 1), (ω k - 1) ≤ 0 :=
        ⟨fun h ↦ nonpos_of_mul_nonpos_right h hsqrt_pos,
          fun h ↦ mul_nonpos_of_nonneg_of_nonpos hsqrt_pos.le h⟩
      rw [hmul_iff]
      have hsum_sub : ∑ k ∈ Finset.range (m + 1), (ω k - 1) =
          (∑ k ∈ Finset.range (m + 1), ω k) - ((m : ℝ) + 1) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
          Nat.cast_add, Nat.cast_one]
      constructor <;> intro hle <;> linarith [hsum_sub]
    have hpre_eq : (fun ω ↦ (√((m + 1 : ℕ) : ℝ))⁻¹ * ∑ k ∈ Finset.range (m + 1), X k ω) ⁻¹' Iic 0 =
        {ω | ∑ k ∈ Finset.range (m + 1), E k ω ≤ (m : ℝ) + 1} := hset
    rw [hpre_eq, hsum_law.measureReal_eq (p := fun y : ℝ ↦ y ≤ (m : ℝ) + 1) measurableSet_Iic,
      Set.Iic_def]
  -- Step 4: Match `cdf (tijmsMeasure (Measure.dirac 1) (1 / (m + 1))) 1` via scaling.
  have hcdf_rhs :
      cdf (tijmsMeasure (Measure.dirac 1) (1 / ((m : ℝ) + 1))) 1 =
        cdf (gammaMeasure ((m + 1 : ℕ) : ℝ) 1) ((m : ℝ) + 1) := by
    have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    rw [tijmsMeasure_dirac_one_inv_succ m,
      cdf_gammaScaleMeasure (Nat.cast_pos.mpr (Nat.succ_pos m)) (one_div_pos.mpr hm_pos) 1,
      TauCeti.Probability.cdf_gammaMeasure_eq (Nat.cast_pos.mpr (Nat.succ_pos m)) one_pos,
      one_div, one_div, inv_inv, one_mul, Nat.cast_succ]
  exact hcdf_lhs.trans hcdf_rhs.symm

/-- `Measure.dirac 1` is supported on `(0, ∞)` (`(Measure.dirac 1) (Iic 0) = 0`), yet its Tijms
approximations at step `1 / (m + 1)` fail to converge pointwise in CDF at the jump `x = 1`. -/
theorem not_tendsto_cdf_tijmsMeasure_dirac_one_at_one :
    (Measure.dirac (1 : ℝ)) (Iic 0) = 0 ∧
      ¬ Tendsto (fun m : ℕ ↦ cdf (tijmsMeasure (Measure.dirac 1) (1 / ((m : ℝ) + 1))) 1)
        atTop (𝓝 (cdf (Measure.dirac 1) 1)) := by
  refine ⟨?_, ?_⟩
  · rw [Measure.dirac_apply' _ measurableSet_Iic, Set.indicator_of_notMem (not_le.mpr one_pos)]
  · intro hlim
    have hdirac : cdf (Measure.dirac (1 : ℝ)) 1 = 1 := by
      rw [cdf_eq_real, measureReal_def, Measure.dirac_apply' _ measurableSet_Iic,
        Set.indicator_of_mem (le_rfl : (1 : ℝ) ∈ Iic 1), Pi.one_apply, ENNReal.toReal_one]
    have heq : (1 / 2 : ℝ) = cdf (Measure.dirac (1 : ℝ)) 1 :=
      tendsto_nhds_unique tendsto_cdf_tijmsMeasure_dirac_one_at_one hlim
    rw [hdirac] at heq
    norm_num at heq

/-- **Boundary sharpness counterexample**: for `μ = Measure.dirac 0` (violating `μ (Iic 0) = 0`),
all Tijms weights vanish, so `tijmsMeasure (Measure.dirac 0) θ = 0`. -/
theorem tijmsMeasure_dirac_zero (θ : ℝ) : tijmsMeasure (Measure.dirac 0) θ = 0 := by
  have hw : ∀ k : ℕ, tijmsWeights (Measure.dirac 0) θ k = 0 := by
    intro k
    rw [tijmsWeights_def, measureReal_def, Measure.dirac_apply' _ measurableSet_Ioc]
    have hnot : (0 : ℝ) ∉ Ioc ((k : ℝ) * θ) (((k : ℝ) + 1) * θ) := by
      rintro ⟨h1, h2⟩
      have hθneg : θ < 0 := by
        by_contra hθnn
        have hmul : 0 ≤ (k : ℝ) * θ := mul_nonneg (Nat.cast_nonneg k) (not_lt.mp hθnn)
        linarith
      have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      linarith [mul_neg_of_pos_of_neg hk1 hθneg]
    simp [hnot]
  rw [tijmsMeasure_def, mixedErlangMeasure_eq_sum]
  ext s hs
  rw [Measure.sum_apply _ hs]
  simp [hw]

/-- `tijmsMeasure (Measure.dirac 0) θ` is not a probability measure, demonstrating sharpness of
`μ (Iic 0) = 0`. -/
theorem not_isProbabilityMeasure_tijmsMeasure_dirac_zero (θ : ℝ) :
    ¬ IsProbabilityMeasure (tijmsMeasure (Measure.dirac 0) θ) := by
  intro hprob
  have huniv : tijmsMeasure (Measure.dirac 0) θ univ = 1 := hprob.measure_univ
  rw [tijmsMeasure_dirac_zero] at huniv
  simp at huniv

/-- Every cumulative probability mass of `tijmsMeasure (Measure.dirac 0) θ` is `0`, whereas
`cdf (Measure.dirac 0) 0 = 1`. -/
theorem measureReal_Iic_tijmsMeasure_dirac_zero (θ x : ℝ) :
    (tijmsMeasure (Measure.dirac 0) θ).real (Iic x) = 0 ∧
      cdf (Measure.dirac (0 : ℝ)) 0 = 1 := by
  refine ⟨by simp [tijmsMeasure_dirac_zero], ?_⟩
  rw [cdf_eq_real, measureReal_def, Measure.dirac_apply' _ measurableSet_Iic,
    Set.indicator_of_mem (le_rfl : (0 : ℝ) ∈ Iic 0), Pi.one_apply, ENNReal.toReal_one]

end SharpnessCounterexamples

end PaperLib.ProbabilityTheory
