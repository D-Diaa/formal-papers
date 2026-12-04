/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Probability.Quantile

import PaperLib.Probability.GaussianTail.MillsRatio
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Gaussian.Quantile
import TauCeti.Probability.Distributions.Gaussian.Symmetry

/-!
# Q–Q Plot Functions, Tail Dominance, and Asymptotic Quantile Comparisons

This module develops theoretical Q–Q plot analysis, tail-to-quantile dominance transfers, and
asymptotic heavy-tail quantile comparisons on top of `ProbabilityTheory.cdf`,
`MeasureTheory.Measure.quantile`, `MeasureTheory.Measure.upperQuantile`,
`ProbabilityTheory.gaussianReal`, and `ProbabilityTheory.gaussianQ`. All results are proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Q–Q plot function and reciprocity (`PaperLib.ProbabilityTheory.qqFunction`)**: definition of
   the Q–Q function `x ↦ μ.quantile (cdf ν x)`, Galois characterizations (`qqFunction_le_iff`,
   `lt_qqFunction_iff`), self-comparison (`qqFunction_self`), inversion
   `qqFunction μ ν (qqFunction ν μ x) = x` under a continuous `cdf ν` and strictly increasing
   `cdf μ` (along with the two-sided inverse pair), quantile dominance equivalences
   `μ.quantile p < ν.quantile p ↔ qqFunction μ ν (ν.quantile p) < ν.quantile p`, reflection identity
   `qqFunction μ ν (-x) = -μ.upperQuantile (cdf ν x)` for continuous symmetric laws,
   antisymmetry `qqFunction μ ν (-x) = -qqFunction μ ν x` when `cdf μ` is also strictly
   increasing, and a symmetric bimodal plateau counterexample demonstrating why strict monotonicity
   of `cdf μ` cannot be omitted.
2. **Tail-CDF dominance to quantile dominance**: transfer of strict lower-tail CDF dominance
   (`cdf ν x < cdf μ x` for `x ≤ -M`) to eventual lower-quantile dominance
   `μ.quantile p < ν.quantile p` in `𝓝[>] 0`, and of strict upper-tail survival dominance
   (`1 - cdf ν x < 1 - cdf μ x` for `x ≥ M`) to eventual upper-quantile dominance
   `ν.quantile p < μ.quantile p` in `𝓝[<] 1`.
3. **Asymptotic heavy-tail comparisons**: eventual CDF and quantile dominance over any
   nondegenerate Gaussian law `gaussianReal m v` (`v ≠ 0`) for laws whose upper or lower tail
   admits a sub-exponential lower bound `c * (x + 1) ^ (-k) * exp (-λ * x)` (`c > 0`, `λ > 0`), as
   well as two-law quantile comparisons under separated exponential tail decay rates `λ₁ < λ₂`.
4. **Concrete benchmark witnesses**: explicit linear Q–Q scaling `2 * x` and reciprocity for
   `gaussianReal 0 4` against `gaussianReal 0 1`, heavy-tail quantile dominance of `expMeasure 1`
   over `gaussianReal 0 1`, and exponential-rate quantile dominance of `expMeasure 1` over
   `expMeasure 2`.

## Main definitions

* `PaperLib.ProbabilityTheory.qqFunction`: theoretical Q–Q plot function comparing a target real
  measure `μ` against a reference real measure `ν`.

## Main results

* `PaperLib.ProbabilityTheory.qqFunction_le_iff`,
  `PaperLib.ProbabilityTheory.lt_qqFunction_iff`,
  `PaperLib.ProbabilityTheory.qqFunction_self`,
  `PaperLib.ProbabilityTheory.qqFunction_comp_eq_id`,
  `PaperLib.ProbabilityTheory.qqFunction_comp_eq_id_pair`,
  `PaperLib.ProbabilityTheory.qqFunction_lt_iff_lt_swap`,
  `PaperLib.ProbabilityTheory.qqFunction_neg_eq_neg_upperQuantile_of_symmetric`,
  `PaperLib.ProbabilityTheory.qqFunction_neg_of_symmetric`,
  `PaperLib.ProbabilityTheory.exists_symmetric_continuous_qqFunction_neg_ne`: Galois bounds,
  self-comparison, reciprocity, quantile-swap equivalences, reflection formulas, and plateau
  counterexample.
* `PaperLib.ProbabilityTheory.eventually_quantile_lt_nhdsGT_zero_of_cdf_gt`,
  `PaperLib.ProbabilityTheory.eventually_lt_quantile_nhdsLT_one_of_one_sub_cdf_gt`: tail-CDF to
  tail-quantile dominance transfers near `0` and `1`.
* `PaperLib.ProbabilityTheory.eventually_cdf_gaussianReal_lt_of_exp_lower`,
  `PaperLib.ProbabilityTheory.eventually_gaussianReal_quantile_lt_nhdsLT_one_of_exp_lower`,
  `PaperLib.ProbabilityTheory.eventually_lt_cdf_gaussianReal_neg_of_exp_lower`,
  `PaperLib.ProbabilityTheory.eventually_quantile_lt_gaussianReal_nhdsGT_zero_of_exp_lower`,
  `PaperLib.ProbabilityTheory.eventually_lt_quantile_nhdsLT_one_of_exp_rates`,
  `PaperLib.ProbabilityTheory.eventually_quantile_lt_nhdsGT_zero_of_exp_rates`: asymptotic
  heavy-tail dominance against Gaussian and exponential-rate laws.
* `PaperLib.ProbabilityTheory.qqFunction_gaussianReal`,
  `PaperLib.ProbabilityTheory.qqFunction_gaussianReal_zero_four_zero_one`,
  `PaperLib.ProbabilityTheory.qqFunction_comp_gaussianReal_zero_four_zero_one`,
  `PaperLib.ProbabilityTheory.eventually_gaussianReal_quantile_lt_expMeasure_nhdsLT_one`,
  `PaperLib.ProbabilityTheory.eventually_expMeasure_two_quantile_lt_expMeasure_one_nhdsLT_one`:
  concrete benchmark witnesses.

## References

* P. Embrechts and M. Hofert, *A note on generalized inverses*, Math. Methods Oper. Res. (2013),
  doi:10.1007/s00186-013-0436-7.
* G. R. Shorack and J. A. Wellner, *Empirical Processes with Applications to Statistics*,
  Society for Industrial and Applied Mathematics, 2009, doi:10.1137/1.9780898719017.
* A. W. van der Vaart, *Asymptotic Statistics*, Cambridge University Press, 1998,
  doi:10.1017/cbo9780511802256.

## Tags

Q-Q plot, quantile function, tail dominance, heavy-tailed distribution, Gaussian tail,
exponential distribution
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology

namespace PaperLib

namespace ProbabilityTheory

/-! ### Q–Q plot function and reciprocity -/

/-- Theoretical Q–Q plot function `x ↦ μ.quantile (cdf ν x)` comparing a target real measure `μ`
against a reference real measure `ν`. -/
def qqFunction (μ ν : Measure ℝ) (x : ℝ) : ℝ :=
  μ.quantile (cdf ν x)

/-- Function-level unfolding of `PaperLib.ProbabilityTheory.qqFunction`. -/
theorem qqFunction_def (μ ν : Measure ℝ) :
    qqFunction μ ν = fun x ↦ μ.quantile (cdf ν x) :=
  (rfl)

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.qqFunction`. -/
theorem qqFunction_apply (μ ν : Measure ℝ) (x : ℝ) :
    qqFunction μ ν x = μ.quantile (cdf ν x) :=
  (rfl)

/-- Galois characterization of `PaperLib.ProbabilityTheory.qqFunction`: when `0 < cdf ν x < 1`,
`qqFunction μ ν x ≤ y` holds if and only if `cdf ν x ≤ cdf μ y`. -/
theorem qqFunction_le_iff (μ ν : Measure ℝ) {x y : ℝ}
    (hx0 : 0 < cdf ν x) (hx1 : cdf ν x < 1) :
    qqFunction μ ν x ≤ y ↔ cdf ν x ≤ cdf μ y := by
  rw [qqFunction_apply, Measure.quantile_le_iff μ hx0 hx1]

/-- Strict superlevel equivalence for `PaperLib.ProbabilityTheory.qqFunction`: when
`0 < cdf ν x < 1`, `y < qqFunction μ ν x` holds if and only if `cdf μ y < cdf ν x`. -/
theorem lt_qqFunction_iff (μ ν : Measure ℝ) {x y : ℝ}
    (hx0 : 0 < cdf ν x) (hx1 : cdf ν x < 1) :
    y < qqFunction μ ν x ↔ cdf μ y < cdf ν x := by
  rw [← not_le, qqFunction_le_iff μ ν hx0 hx1, not_le]

private lemma cdf_mem_Ioo_of_strictMono {μ : Measure ℝ} (hμs : StrictMono (cdf μ)) (x : ℝ) :
    cdf μ x ∈ Set.Ioo (0 : ℝ) 1 :=
  ⟨(cdf_nonneg μ (x - 1)).trans_lt (hμs (sub_one_lt x)),
    (hμs (lt_add_one x)).trans_le (cdf_le_one μ (x + 1))⟩

/-- Self-comparison identity: if `cdf μ` is strictly increasing, then `qqFunction μ μ x = x`
for every `x : ℝ`. -/
theorem qqFunction_self (μ : Measure ℝ) (hμs : StrictMono (cdf μ)) (x : ℝ) :
    qqFunction μ μ x = x := by
  rw [qqFunction_apply,
    Measure.quantile_cdf μ (hμs.strictMonoOn _) (cdf_mem_Ioo_of_strictMono hμs x)]

/-- Inversion of theoretical Q–Q plot functions: when `cdf ν` is continuous and `cdf μ` is
strictly increasing, `qqFunction μ ν (qqFunction ν μ x) = x` for every `x : ℝ`. -/
theorem qqFunction_comp_eq_id (μ ν : Measure ℝ)
    (hνc : Continuous (cdf ν)) (hμs : StrictMono (cdf μ)) :
    ∀ x : ℝ, qqFunction μ ν (qqFunction ν μ x) = x := by
  intro x
  have hx := cdf_mem_Ioo_of_strictMono hμs x
  rw [qqFunction_apply, qqFunction_apply, Measure.cdf_quantile ν hνc hx.1 hx.2,
    Measure.quantile_cdf μ (hμs.strictMonoOn _) hx]

/-- Two-sided reciprocity of theoretical Q–Q plot functions: for two Borel measures on `ℝ` with
continuous strictly increasing cumulative distribution functions, `qqFunction μ ν` and
`qqFunction ν μ` are mutual inverses on `ℝ`. -/
theorem qqFunction_comp_eq_id_pair (μ ν : Measure ℝ)
    (hμc : Continuous (cdf μ)) (hνc : Continuous (cdf ν))
    (hμs : StrictMono (cdf μ)) (hνs : StrictMono (cdf ν)) :
    (∀ x : ℝ, qqFunction μ ν (qqFunction ν μ x) = x) ∧
      (∀ x : ℝ, qqFunction ν μ (qqFunction μ ν x) = x) :=
  ⟨qqFunction_comp_eq_id μ ν hνc hμs, qqFunction_comp_eq_id ν μ hμc hνs⟩

/-- Q–Q plot diagonal comparison equivalence: for two Borel measures on `ℝ` with continuous
cumulative distribution functions, strict quantile dominance at level `p ∈ (0, 1)` is equivalent
to comparing `qqFunction μ ν (ν.quantile p)` against `ν.quantile p`, and likewise for
`μ.quantile p` against `qqFunction ν μ (μ.quantile p)`. -/
theorem qqFunction_lt_iff_lt_swap (μ ν : Measure ℝ)
    (hμc : Continuous (cdf μ)) (hνc : Continuous (cdf ν)) :
    ∀ p ∈ Set.Ioo (0 : ℝ) 1,
      (μ.quantile p < ν.quantile p ↔ qqFunction μ ν (ν.quantile p) < ν.quantile p) ∧
        (μ.quantile p < ν.quantile p ↔ μ.quantile p < qqFunction ν μ (μ.quantile p)) := by
  intro p hp
  rw [qqFunction_apply, qqFunction_apply, Measure.cdf_quantile ν hνc hp.1 hp.2,
    Measure.cdf_quantile μ hμc hp.1 hp.2]
  exact ⟨Iff.rfl, Iff.rfl⟩

private lemma cdf_neg_of_continuous_of_map_neg (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμc : Continuous (cdf μ)) (hμsym : μ.map Neg.neg = μ) (x : ℝ) :
    cdf μ (-x) = 1 - cdf μ x := by
  have hsing : μ {-(-x)} = 0 :=
    (Measure.continuousAt_cdf_iff μ (-(-x))).1 hμc.continuousAt
  have hneg := Measure.cdf_neg_of_measure_singleton_eq_zero hsing
  rw [Measure.neg_def, hμsym, neg_neg] at hneg
  exact hneg

/-- General reflection identity for `PaperLib.ProbabilityTheory.qqFunction` under
negation-invariant laws with continuous cumulative distribution functions: `qqFunction μ ν (-x)`
equals minus the upper quantile `-μ.upperQuantile (cdf ν x)` whenever `0 < cdf ν x < 1`. -/
theorem qqFunction_neg_eq_neg_upperQuantile_of_symmetric (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hμc : Continuous (cdf μ))
    (hνc : Continuous (cdf ν)) (hμsym : μ.map Neg.neg = μ) (hνsym : ν.map Neg.neg = ν)
    {x : ℝ} (hx0 : 0 < cdf ν x) (hx1 : cdf ν x < 1) :
    qqFunction μ ν (-x) = -μ.upperQuantile (cdf ν x) := by
  rw [qqFunction_apply, cdf_neg_of_continuous_of_map_neg ν hνc hνsym x]
  set p : ℝ := cdf ν x
  have hp0 : 0 < 1 - p := sub_pos.mpr hx1
  have hp1 : 1 - p < 1 := sub_lt_self 1 hx0
  refine eq_of_forall_ge_iff fun y ↦ ?_
  have hsing : μ {-y} = 0 := (Measure.continuousAt_cdf_iff μ (-y)).1 hμc.continuousAt
  have h1 : 1 - p ≤ cdf μ y ↔ μ.real (Iio (-y)) ≤ p := by
    have hμy : cdf μ y = 1 - cdf μ (-y) := by
      linarith [cdf_neg_of_continuous_of_map_neg μ hμc hμsym y]
    rw [hμy, cdf_eq_real, ← measureReal_congr (Iio_ae_eq_Iic' hsing)]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  rw [Measure.quantile_le_iff μ hp0 hp1, neg_le, h1, Measure.le_upperQuantile_iff μ hx0 hx1]

/-- Antisymmetry of `PaperLib.ProbabilityTheory.qqFunction` for symmetric laws: if `μ` and `ν` are
negation-invariant real probability measures with continuous cumulative distribution functions and
`cdf μ` is strictly increasing, then `qqFunction μ ν (-x) = -qqFunction μ ν x` whenever
`0 < cdf ν x < 1`. -/
theorem qqFunction_neg_of_symmetric (μ ν : Measure ℝ) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hμc : Continuous (cdf μ)) (hνc : Continuous (cdf ν))
    (hμs : StrictMono (cdf μ)) (hμsym : μ.map Neg.neg = μ) (hνsym : ν.map Neg.neg = ν)
    {x : ℝ} (hx0 : 0 < cdf ν x) (hx1 : cdf ν x < 1) :
    qqFunction μ ν (-x) = -qqFunction μ ν x := by
  rw [qqFunction_neg_eq_neg_upperQuantile_of_symmetric μ ν hμc hνc hμsym hνsym hx0 hx1,
    qqFunction_apply]
  congr 1
  exact Measure.upperQuantile_eq_of_cdf_eq μ (hμs.strictMonoOn _)
    (Measure.cdf_quantile μ hμc hx0 hx1) ⟨hx0, hx1⟩

private lemma continuous_cdf_gaussianReal (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    Continuous (cdf (gaussianReal m v)) :=
  (TauCeti.Probability.contDiff_cdf_gaussianReal (n := 0) m hv).continuous

private def bimodalUniformMeasure : Measure ℝ :=
  (1 / 2 : ENNReal) • volume.restrict (Set.Icc (-2) (-1)) +
    (1 / 2 : ENNReal) • volume.restrict (Set.Icc 1 2)

private lemma isProbabilityMeasure_bimodalUniform :
    IsProbabilityMeasure bimodalUniformMeasure := by
  have hs₁_vol : volume (Set.Icc (-2 : ℝ) (-1)) = 1 := by
    rw [Real.volume_Icc]
    norm_num
  have hs₂_vol : volume (Set.Icc (1 : ℝ) 2) = 1 := by
    rw [Real.volume_Icc]
    norm_num
  refine ⟨?_⟩
  simp only [bimodalUniformMeasure, add_apply, smul_apply, smul_eq_mul,
    Measure.restrict_apply_univ, hs₁_vol, hs₂_vol, mul_one]
  exact ENNReal.add_halves 1

private lemma continuous_cdf_bimodalUniform : Continuous (cdf bimodalUniformMeasure) := by
  have : IsProbabilityMeasure bimodalUniformMeasure := isProbabilityMeasure_bimodalUniform
  refine continuous_iff_continuousAt.2 fun y ↦
    (Measure.continuousAt_cdf_iff bimodalUniformMeasure y).2 ?_
  have hle1 : volume.restrict (Set.Icc (-2 : ℝ) (-1)) {y} ≤ volume {y} :=
    Measure.restrict_le_self _
  have hle2 : volume.restrict (Set.Icc (1 : ℝ) 2) {y} ≤ volume {y} :=
    Measure.restrict_le_self _
  simp only [Real.volume_singleton, nonpos_iff_eq_zero] at hle1 hle2
  simp [bimodalUniformMeasure, hle1, hle2]

private lemma map_neg_bimodalUniform :
    bimodalUniformMeasure.map Neg.neg = bimodalUniformMeasure := by
  let s₁ : Set ℝ := Set.Icc (-2) (-1)
  let s₂ : Set ℝ := Set.Icc 1 2
  have hs₁_neg : Neg.neg ⁻¹' s₁ = s₂ := by
    ext y
    simp only [s₁, s₂, Set.mem_preimage, Set.mem_Icc]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩,
      fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
  have hs₂_neg : Neg.neg ⁻¹' s₂ = s₁ := by
    ext y
    simp only [s₁, s₂, Set.mem_preimage, Set.mem_Icc]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩,
      fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
  ext t ht
  rw [Measure.map_apply measurable_neg ht]
  simp only [bimodalUniformMeasure, add_apply, smul_apply, smul_eq_mul,
    Measure.restrict_apply (measurable_neg ht), Measure.restrict_apply ht]
  have h1 : Neg.neg ⁻¹' t ∩ s₁ = Neg.neg ⁻¹' (t ∩ s₂) := by
    ext y
    simp only [Set.mem_inter_iff, Set.mem_preimage, ← hs₂_neg]
  have h2 : Neg.neg ⁻¹' t ∩ s₂ = Neg.neg ⁻¹' (t ∩ s₁) := by
    ext y
    simp only [Set.mem_inter_iff, Set.mem_preimage, ← hs₁_neg]
  rw [h1, h2, ← Measure.map_apply measurable_neg (ht.inter measurableSet_Icc),
    ← Measure.map_apply measurable_neg (ht.inter measurableSet_Icc),
    Measure.map_neg_eq_self, add_comm]

private lemma Iic_inter_Icc_one_two_eq_empty {y : ℝ} (hy : y ≤ -1) :
    Set.Iic y ∩ Set.Icc (1 : ℝ) 2 = ∅ := by
  ext z
  simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc, Set.mem_empty_iff_false,
    iff_false, not_and, not_le]
  intro hzy hz1
  linarith

private lemma quantile_half_bimodalUniform : bimodalUniformMeasure.quantile (1 / 2) = -1 := by
  have : IsProbabilityMeasure bimodalUniformMeasure := isProbabilityMeasure_bimodalUniform
  have hhalf_pos : (0 : ℝ) < 1 / 2 := by norm_num
  have hhalf_lt : (1 / 2 : ℝ) < 1 := by norm_num
  have hs₁_vol : volume (Set.Icc (-2 : ℝ) (-1)) = 1 := by
    rw [Real.volume_Icc]
    norm_num
  have hle_neg1 : bimodalUniformMeasure.quantile (1 / 2) ≤ -1 := by
    have hi1 : Set.Iic (-1) ∩ Set.Icc (-2 : ℝ) (-1) = Set.Icc (-2 : ℝ) (-1) := by
      ext y
      simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_Iic, and_iff_right_iff_imp]
      exact fun hy ↦ hy.2
    have hμ_neg1 : bimodalUniformMeasure (Set.Iic (-1)) = 1 / 2 := by
      simp only [bimodalUniformMeasure, add_apply, smul_apply, smul_eq_mul,
        Measure.restrict_apply measurableSet_Iic, hi1,
        Iic_inter_Icc_one_two_eq_empty le_rfl, hs₁_vol, measure_empty, mul_one, mul_zero,
        add_zero]
    rw [Measure.quantile_le_iff bimodalUniformMeasure hhalf_pos hhalf_lt, cdf_eq_real,
      measureReal_def, hμ_neg1]
    norm_num
  refine le_antisymm hle_neg1 ?_
  by_contra! hlt
  obtain ⟨y, hqy, hy1⟩ := exists_between hlt
  have hcdf : 1 / 2 ≤ cdf bimodalUniformMeasure y :=
    (Measure.quantile_le_iff bimodalUniformMeasure hhalf_pos hhalf_lt).1 hqy.le
  have hi1 : Set.Iic y ∩ Set.Icc (-2 : ℝ) (-1) ⊆ Set.Icc (-2) y := fun z hz ↦ ⟨hz.2.1, hz.1⟩
  have hv1 :
      (volume.restrict (Set.Icc (-2 : ℝ) (-1))) (Set.Iic y) ≤ ENNReal.ofReal (max (y + 2) 0) := by
    rw [Measure.restrict_apply measurableSet_Iic]
    exact (measure_mono hi1).trans <| (Real.volume_Icc (a := -2) (b := y)).le.trans
      (ENNReal.ofReal_le_ofReal (by linarith [le_max_left (y + 2) 0]))
  have hv2 : (volume.restrict (Set.Icc (1 : ℝ) 2)) (Set.Iic y) = 0 := by
    rw [Measure.restrict_apply measurableSet_Iic, Iic_inter_Icc_one_two_eq_empty hy1.le,
      measure_empty]
  have hμy : bimodalUniformMeasure (Set.Iic y) ≤ ENNReal.ofReal ((1 / 2) * max (y + 2) 0) := by
    rw [ENNReal.ofReal_mul (by norm_num)]
    simp only [bimodalUniformMeasure, add_apply, smul_apply, smul_eq_mul, hv2, mul_zero, add_zero]
    have hhalf : (1 / 2 : ENNReal) = ENNReal.ofReal (1 / 2) := by simp
    rw [hhalf]
    exact mul_le_mul_right hv1 _
  have hreal : cdf bimodalUniformMeasure y ≤ (1 / 2) * max (y + 2) 0 := by
    rw [cdf_eq_real, measureReal_def]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) hμy
  have hmax : max (y + 2) 0 < 1 := max_lt (by linarith) one_pos
  linarith

/-- Necessity of strict monotonicity in `PaperLib.ProbabilityTheory.qqFunction_neg_of_symmetric`:
for the symmetric bimodal uniform law on `[-2, -1] ∪ [1, 2]` (whose cumulative distribution
function is continuous with a flat median plateau on `[-1, 1]`) and `ν = gaussianReal 0 1`, all
continuity and negation-invariance hypotheses hold, yet
`qqFunction μ ν (-0) = -1 ≠ 1 = -qqFunction μ ν 0`. -/
theorem exists_symmetric_continuous_qqFunction_neg_ne :
    ∃ μ ν : Measure ℝ, IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
      Continuous (cdf μ) ∧ Continuous (cdf ν) ∧ μ.map Neg.neg = μ ∧ ν.map Neg.neg = ν ∧
      ∃ x : ℝ, (0 < cdf ν x ∧ cdf ν x < 1) ∧ qqFunction μ ν (-x) ≠ -qqFunction μ ν x := by
  let ν : Measure ℝ := gaussianReal 0 1
  have hνc : Continuous (cdf ν) := continuous_cdf_gaussianReal 0 one_ne_zero
  have hνsym : ν.map Neg.neg = ν :=
    IsGaussian.map_neg_eq_self ν (by simp [ν, integral_id_gaussianReal])
  refine ⟨bimodalUniformMeasure, ν, isProbabilityMeasure_bimodalUniform, inferInstance,
    continuous_cdf_bimodalUniform, hνc, map_neg_bimodalUniform, hνsym, 0, ?_, ?_⟩
  · rw [TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero]
    norm_num
  · rw [neg_zero, qqFunction_apply, TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero,
      quantile_half_bimodalUniform]
    norm_num

/-! ### Tail-CDF dominance to quantile dominance -/

private lemma quantile_lt_of_lt_cdf (μ : Measure ℝ) (hμc : Continuous (cdf μ))
    {p x : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hp : p < cdf μ x) :
    μ.quantile p < x := by
  refine lt_of_le_of_ne ((Measure.quantile_le_iff μ hp0 hp1).2 hp.le) fun heq ↦ ?_
  have hcdf := Measure.cdf_quantile μ hμc hp0 hp1
  rw [heq] at hcdf
  exact hp.ne' hcdf

/-- Lower-tail CDF dominance transfers to lower-quantile dominance near `0`: if `μ` and `ν` have
continuous cumulative distribution functions, `cdf ν` is everywhere positive, and
`cdf ν x < cdf μ x` for all `x ≤ -M`, then `μ.quantile p < ν.quantile p` eventually as `p → 0⁺`. -/
theorem eventually_quantile_lt_nhdsGT_zero_of_cdf_gt (μ ν : Measure ℝ)
    (hμc : Continuous (cdf μ)) (hνc : Continuous (cdf ν)) (hνpos : ∀ x, 0 < cdf ν x)
    (hdom : ∃ M : ℝ, ∀ x ≤ -M, cdf ν x < cdf μ x) :
    ∀ᶠ p in 𝓝[>] (0 : ℝ), μ.quantile p < ν.quantile p := by
  obtain ⟨M, hM⟩ := hdom
  have htend : Tendsto ν.quantile (𝓝[>] 0) atBot :=
    EReal.tendsto_coe_nhds_bot_iff.mp (Measure.tendsto_quantile_nhdsGT_zero_of_cdf_pos ν hνpos)
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one, htend (Iic_mem_atBot (-M))] with p hp hqM
  have hp_lt : p < cdf μ (ν.quantile p) :=
    (Measure.cdf_quantile ν hνc hp.1 hp.2).symm.trans_lt (hM (ν.quantile p) hqM)
  exact quantile_lt_of_lt_cdf μ hμc hp.1 hp.2 hp_lt

/-- Upper-tail survival dominance transfers to upper-quantile dominance near `1`: if `μ` and `ν`
have continuous cumulative distribution functions, `cdf ν` is everywhere less than `1`, and
`1 - cdf ν x < 1 - cdf μ x` for all `x ≥ M`, then `ν.quantile p < μ.quantile p` eventually as
`p → 1⁻`. -/
theorem eventually_lt_quantile_nhdsLT_one_of_one_sub_cdf_gt (μ ν : Measure ℝ)
    (hμc : Continuous (cdf μ)) (hνc : Continuous (cdf ν)) (hνlt : ∀ x, cdf ν x < 1)
    (hdom : ∃ M : ℝ, ∀ x ≥ M, 1 - cdf ν x < 1 - cdf μ x) :
    ∀ᶠ p in 𝓝[<] (1 : ℝ), ν.quantile p < μ.quantile p := by
  obtain ⟨M, hM⟩ := hdom
  have hμlt : ∀ x, cdf μ x < 1 := fun x ↦ by
    have hxM : cdf μ x ≤ cdf μ (max x M) := monotone_cdf μ (le_max_left x M)
    have hdomM := hM (max x M) (le_max_right x M)
    linarith [hνlt (max x M)]
  have htend : Tendsto μ.quantile (𝓝[<] 1) atTop :=
    EReal.tendsto_coe_nhds_top_iff.mp (Measure.tendsto_quantile_nhdsLT_one_of_cdf_lt_one μ hμlt)
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one, htend (Ici_mem_atTop M)] with p hp hMq
  have hcdfμ : cdf μ (μ.quantile p) = p := Measure.cdf_quantile μ hμc hp.1 hp.2
  have hdomq : 1 - cdf ν (μ.quantile p) < 1 - cdf μ (μ.quantile p) := hM (μ.quantile p) hMq
  exact quantile_lt_of_lt_cdf ν hνc hp.1 hp.2 (by linarith)

/-! ### Asymptotic heavy-tail comparison against Gaussian and exponential-rate laws -/

private lemma eventually_pow_mul_exp_neg_mul_lt {δ : ℝ} (hδ : 0 < δ) (A : ℝ) (n : ℕ) :
    ∀ᶠ x in atTop, A * (x + 1) ^ n * Real.exp (-δ * x) < 1 := by
  have hg : Tendsto (fun x : ℝ ↦ δ * (x + 1)) atTop atTop :=
    Filter.Tendsto.const_mul_atTop hδ (tendsto_atTop_add_const_right _ 1 tendsto_id)
  have hcomp := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n).comp hg
  have hbase : Tendsto (fun x : ℝ ↦ (x + 1) ^ n * Real.exp (-δ * x)) atTop (𝓝 0) := by
    have hsmul := hcomp.const_mul (δ ^ n * Real.exp (-δ))⁻¹
    rw [mul_zero] at hsmul
    refine hsmul.congr fun x ↦ ?_
    have hexp : Real.exp (-(δ * (x + 1))) = Real.exp (-δ) * Real.exp (-δ * x) := by
      rw [← Real.exp_add]
      ring_nf
    rw [Function.comp_apply, mul_pow, hexp]
    field_simp [hδ.ne', Real.exp_ne_zero δ]
  have hprod := hbase.const_mul A
  rw [mul_zero] at hprod
  refine (hprod.eventually (gt_mem_nhds zero_lt_one)).mono fun x hx ↦ ?_
  simpa [mul_assoc] using hx

private lemma eventually_mul_exp_lt_rpow_mul_exp {c₁ C₂ lam₁ lam₂ k₁ : ℝ}
    (hc₁ : 0 < c₁) (hC₂ : 0 < C₂) (hlam : lam₁ < lam₂) :
    ∀ᶠ x in atTop,
      C₂ * Real.exp (-lam₂ * x) < c₁ * (x + 1) ^ (-k₁) * Real.exp (-lam₁ * x) := by
  obtain ⟨n, hn⟩ := exists_nat_ge k₁
  have hδ : 0 < lam₂ - lam₁ := sub_pos.mpr hlam
  filter_upwards [eventually_ge_atTop (0 : ℝ),
    eventually_pow_mul_exp_neg_mul_lt hδ (C₂ / c₁) n] with x hx0 hlt
  have hx1_pos : 0 < x + 1 := by linarith
  have hx1_ge : 1 ≤ x + 1 := by linarith
  have hrpow_le : (x + 1) ^ k₁ ≤ (x + 1) ^ n := by
    rw [← Real.rpow_natCast (x + 1) n]
    exact Real.rpow_le_rpow_of_exponent_le hx1_ge hn
  have hcoef_le : C₂ / c₁ * (x + 1) ^ k₁ ≤ C₂ / c₁ * (x + 1) ^ n :=
    mul_le_mul_of_nonneg_left hrpow_le (div_pos hC₂ hc₁).le
  have hratio_lt : C₂ / c₁ * (x + 1) ^ k₁ * Real.exp (-(lam₂ - lam₁) * x) < 1 :=
    (mul_le_mul_of_nonneg_right hcoef_le (Real.exp_nonneg _)).trans_lt hlt
  set P : ℝ := c₁ * (x + 1) ^ (-k₁) * Real.exp (-lam₁ * x)
  have hP_pos : 0 < P :=
    mul_pos (mul_pos hc₁ (Real.rpow_pos_of_pos hx1_pos _)) (Real.exp_pos _)
  have hid : C₂ * Real.exp (-lam₂ * x) =
      (C₂ / c₁ * (x + 1) ^ k₁ * Real.exp (-(lam₂ - lam₁) * x)) * P := by
    have hrpow_cancel : (x + 1) ^ k₁ * (x + 1) ^ (-k₁) = 1 := by
      rw [← Real.rpow_add hx1_pos, add_neg_cancel, Real.rpow_zero]
    have hexp_mul : Real.exp (-(lam₂ - lam₁) * x) * Real.exp (-lam₁ * x) =
        Real.exp (-lam₂ * x) := by
      rw [← Real.exp_add]
      ring_nf
    calc C₂ * Real.exp (-lam₂ * x)
        = (C₂ / c₁ * c₁) * ((x + 1) ^ k₁ * (x + 1) ^ (-k₁)) *
            (Real.exp (-(lam₂ - lam₁) * x) * Real.exp (-lam₁ * x)) := by
          rw [div_mul_cancel₀ C₂ hc₁.ne', hrpow_cancel, mul_one, hexp_mul]
      _ = (C₂ / c₁ * (x + 1) ^ k₁ * Real.exp (-(lam₂ - lam₁) * x)) * P := by
          dsimp [P]
          ring
  rw [hid]
  exact mul_lt_of_lt_one_left hP_pos hratio_lt

private lemma eventually_half_exp_neg_sq_lt_rpow_mul_exp (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0)
    (c lam k : ℝ) (hc : 0 < c) (hlam : 0 < lam) :
    ∀ᶠ x in atTop,
      (1 / 2 : ℝ) * Real.exp (-((x - m) / √(v : ℝ)) ^ 2 / 2) <
        c * (x + 1) ^ (-k) * Real.exp (-lam * x) := by
  have hv_pos : (0 : ℝ) < v := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  let M₀ : ℝ := max (2 * m + 4 * (v : ℝ) * lam) 0
  have hexp_dom : ∀ᶠ x in atTop,
      (1 / 2 : ℝ) * Real.exp (-((x - m) / √(v : ℝ)) ^ 2 / 2) ≤
        (1 / 2 : ℝ) * Real.exp (-(2 * lam) * x) := by
    filter_upwards [eventually_ge_atTop M₀] with x hx
    have hx0 : 0 ≤ x := (le_max_right _ _).trans hx
    have hxm : 2 * m + 4 * (v : ℝ) * lam ≤ x := (le_max_left _ _).trans hx
    have hnum : 0 ≤ (x - m) ^ 2 - 4 * (v : ℝ) * lam * x := by
      have hid : (x - m) ^ 2 - 4 * (v : ℝ) * lam * x =
          x * (x - (2 * m + 4 * (v : ℝ) * lam)) + m ^ 2 := by ring
      rw [hid]
      nlinarith [sq_nonneg m]
    have harg : -((x - m) / √(v : ℝ)) ^ 2 / 2 ≤ -(2 * lam) * x := by
      rw [div_pow, Real.sq_sqrt hv_pos.le, neg_div, div_div, neg_le, le_div_iff₀ (by positivity)]
      linarith
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr harg) (by norm_num)
  filter_upwards [hexp_dom,
    eventually_mul_exp_lt_rpow_mul_exp (C₂ := 1 / 2) (lam₁ := lam) (lam₂ := 2 * lam) (k₁ := k)
      hc (by norm_num) (lt_two_mul_self hlam)] with x hx1 hx2
  exact hx1.trans_lt hx2

/-- Asymptotic upper-tail CDF dominance over a nondegenerate Gaussian law: if `μ` is a Borel
measure on `ℝ` whose upper tail satisfies `c * (x + 1) ^ (-k) * exp (-λ * x) ≤ 1 - cdf μ x`
for all `x ≥ M` with `c > 0` and `λ > 0`, then `cdf μ x < cdf (gaussianReal m v) x` eventually as
`x → +∞` for every `m : ℝ` and `v ≠ 0`. -/
theorem eventually_cdf_gaussianReal_lt_of_exp_lower (μ : Measure ℝ)
    (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) {c lam k M : ℝ}
    (hc : 0 < c) (hlam : 0 < lam)
    (hlower : ∀ x ≥ M, c * (x + 1) ^ (-k) * Real.exp (-lam * x) ≤ 1 - cdf μ x) :
    ∀ᶠ x in atTop, cdf μ x < cdf (gaussianReal m v) x := by
  filter_upwards [eventually_ge_atTop (max m M),
    eventually_half_exp_neg_sq_lt_rpow_mul_exp m hv c lam k hc hlam] with x hx hlt
  have hxm : m ≤ x := (le_max_left m M).trans hx
  have hxM : M ≤ x := (le_max_right m M).trans hx
  have hz_nonneg : 0 ≤ (x - m) / √(v : ℝ) :=
    div_nonneg (sub_nonneg.mpr hxm) (Real.sqrt_nonneg _)
  have hgauss : 1 - cdf (gaussianReal m v) x ≤
      (1 / 2 : ℝ) * Real.exp (-((x - m) / √(v : ℝ)) ^ 2 / 2) := by
    rw [TauCeti.Probability.cdf_gaussianReal_eq_cdf_zero_one m hv x, ← gaussianQ_eq_one_sub_cdf]
    exact gaussianQ_le_half_mul_exp_neg_sq_div_two hz_nonneg
  have hμx := hlower x hxM
  linarith

/-- Asymptotic upper-quantile dominance over a nondegenerate Gaussian law: if `μ` has a continuous
cumulative distribution function and `c * (x + 1) ^ (-k) * exp (-λ * x) ≤ 1 - cdf μ x` for all
`x ≥ M` (`c > 0`, `λ > 0`), then `(gaussianReal m v).quantile p < μ.quantile p` eventually as
`p → 1⁻`. -/
theorem eventually_gaussianReal_quantile_lt_nhdsLT_one_of_exp_lower (μ : Measure ℝ)
    (hμc : Continuous (cdf μ)) (m : ℝ) {v : ℝ≥0}
    (hv : v ≠ 0) {c lam k M : ℝ} (hc : 0 < c) (hlam : 0 < lam)
    (hlower : ∀ x ≥ M, c * (x + 1) ^ (-k) * Real.exp (-lam * x) ≤ 1 - cdf μ x) :
    ∀ᶠ p in 𝓝[<] (1 : ℝ), (gaussianReal m v).quantile p < μ.quantile p := by
  obtain ⟨M', hM'⟩ := eventually_atTop.mp
    (eventually_cdf_gaussianReal_lt_of_exp_lower μ m hv hc hlam hlower)
  have hglt : ∀ x, cdf (gaussianReal m v) x < 1 :=
    TauCeti.Probability.cdf_gaussianReal_lt_one m hv
  exact eventually_lt_quantile_nhdsLT_one_of_one_sub_cdf_gt μ (gaussianReal m v) hμc
    (continuous_cdf_gaussianReal m hv) hglt ⟨M', fun x hx ↦ sub_lt_sub_left (hM' x hx) 1⟩

/-- Asymptotic lower-tail CDF dominance over a nondegenerate Gaussian law: if `μ` is a Borel
measure on `ℝ` whose lower tail satisfies `c * (x + 1) ^ (-k) * exp (-λ * x) ≤ cdf μ (-x)` for
all `x ≥ M` (`c > 0`, `λ > 0`), then `cdf (gaussianReal m v) (-x) < cdf μ (-x)` eventually as
`x → +∞`. -/
theorem eventually_lt_cdf_gaussianReal_neg_of_exp_lower (μ : Measure ℝ)
    (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) {c lam k M : ℝ}
    (hc : 0 < c) (hlam : 0 < lam)
    (hlower : ∀ x ≥ M, c * (x + 1) ^ (-k) * Real.exp (-lam * x) ≤ cdf μ (-x)) :
    ∀ᶠ x in atTop, cdf (gaussianReal m v) (-x) < cdf μ (-x) := by
  filter_upwards [eventually_ge_atTop (max (-m) M),
    eventually_half_exp_neg_sq_lt_rpow_mul_exp (-m) hv c lam k hc hlam] with x hx hlt
  have hxm : -m ≤ x := (le_max_left (-m) M).trans hx
  have hxM : M ≤ x := (le_max_right (-m) M).trans hx
  have hz_nonneg : 0 ≤ (x - -m) / √(v : ℝ) :=
    div_nonneg (sub_nonneg.mpr hxm) (Real.sqrt_nonneg _)
  have hgauss : cdf (gaussianReal m v) (-x) ≤
      (1 / 2 : ℝ) * Real.exp (-((x - -m) / √(v : ℝ)) ^ 2 / 2) := by
    have harg : (-x - m) / √(v : ℝ) = -((x - -m) / √(v : ℝ)) := by ring
    rw [TauCeti.Probability.cdf_gaussianReal_eq_cdf_zero_one m hv (-x), harg,
      TauCeti.Probability.cdf_gaussianReal_zero_one_neg, ← gaussianQ_eq_one_sub_cdf]
    exact gaussianQ_le_half_mul_exp_neg_sq_div_two hz_nonneg
  exact hgauss.trans_lt (hlt.trans_le (hlower x hxM))

/-- Asymptotic lower-quantile dominance over a nondegenerate Gaussian law: if `μ` has a continuous
cumulative distribution function and `c * (x + 1) ^ (-k) * exp (-λ * x) ≤ cdf μ (-x)` for all
`x ≥ M` (`c > 0`, `λ > 0`), then `μ.quantile p < (gaussianReal m v).quantile p` eventually as
`p → 0⁺`. -/
theorem eventually_quantile_lt_gaussianReal_nhdsGT_zero_of_exp_lower (μ : Measure ℝ)
    (hμc : Continuous (cdf μ)) (m : ℝ) {v : ℝ≥0}
    (hv : v ≠ 0) {c lam k M : ℝ} (hc : 0 < c) (hlam : 0 < lam)
    (hlower : ∀ x ≥ M, c * (x + 1) ^ (-k) * Real.exp (-lam * x) ≤ cdf μ (-x)) :
    ∀ᶠ p in 𝓝[>] (0 : ℝ), μ.quantile p < (gaussianReal m v).quantile p := by
  obtain ⟨M', hM'⟩ := eventually_atTop.mp
    (eventually_lt_cdf_gaussianReal_neg_of_exp_lower μ m hv hc hlam hlower)
  have hgpos : ∀ x, 0 < cdf (gaussianReal m v) x :=
    TauCeti.Probability.cdf_gaussianReal_pos m hv
  refine eventually_quantile_lt_nhdsGT_zero_of_cdf_gt μ (gaussianReal m v) hμc
    (continuous_cdf_gaussianReal m hv) hgpos ⟨M', fun x hx ↦ ?_⟩
  simpa using hM' (-x) (by linarith)

/-- Upper-quantile dominance for separated exponential tail rates: if `μ₁` and `μ₂` have continuous
cumulative distribution functions with `cdf μ₂ < 1`, `λ₁ < λ₂`, and eventually at `+∞` we have
`c₁ * (x + 1) ^ (-k₁) * exp (-λ₁ * x) ≤ 1 - cdf μ₁ x` (`c₁ > 0`) and
`1 - cdf μ₂ x ≤ C₂ * exp (-λ₂ * x)` (`C₂ > 0`), then `μ₂.quantile p < μ₁.quantile p` eventually
as `p → 1⁻`. -/
theorem eventually_lt_quantile_nhdsLT_one_of_exp_rates (μ₁ μ₂ : Measure ℝ)
    (hμ₁c : Continuous (cdf μ₁)) (hμ₂c : Continuous (cdf μ₂))
    (hμ₂lt : ∀ x, cdf μ₂ x < 1) {c₁ C₂ lam₁ lam₂ k₁ : ℝ} (hc₁ : 0 < c₁)
    (hC₂ : 0 < C₂) (hlam : lam₁ < lam₂)
    (hlower : ∀ᶠ x in atTop,
      c₁ * (x + 1) ^ (-k₁) * Real.exp (-lam₁ * x) ≤ 1 - cdf μ₁ x)
    (hupper : ∀ᶠ x in atTop, 1 - cdf μ₂ x ≤ C₂ * Real.exp (-lam₂ * x)) :
    ∀ᶠ p in 𝓝[<] (1 : ℝ), μ₂.quantile p < μ₁.quantile p := by
  have hdom : ∀ᶠ x in atTop, 1 - cdf μ₂ x < 1 - cdf μ₁ x := by
    filter_upwards [hupper, eventually_mul_exp_lt_rpow_mul_exp hc₁ hC₂ hlam, hlower] with
      x hx2 hgap hx1
    exact (hx2.trans_lt hgap).trans_le hx1
  obtain ⟨M, hM⟩ := eventually_atTop.mp hdom
  exact eventually_lt_quantile_nhdsLT_one_of_one_sub_cdf_gt μ₁ μ₂ hμ₁c hμ₂c hμ₂lt ⟨M, hM⟩

/-- Lower-quantile dominance for separated exponential tail rates: if `μ₁` and `μ₂` have continuous
cumulative distribution functions with `0 < cdf μ₂`, `λ₁ < λ₂`, and eventually at `+∞` we have
`c₁ * (x + 1) ^ (-k₁) * exp (-λ₁ * x) ≤ cdf μ₁ (-x)` (`c₁ > 0`) and
`cdf μ₂ (-x) ≤ C₂ * exp (-λ₂ * x)` (`C₂ > 0`), then `μ₁.quantile p < μ₂.quantile p` eventually as
`p → 0⁺`. -/
theorem eventually_quantile_lt_nhdsGT_zero_of_exp_rates (μ₁ μ₂ : Measure ℝ)
    (hμ₁c : Continuous (cdf μ₁)) (hμ₂c : Continuous (cdf μ₂))
    (hμ₂pos : ∀ x, 0 < cdf μ₂ x) {c₁ C₂ lam₁ lam₂ k₁ : ℝ} (hc₁ : 0 < c₁)
    (hC₂ : 0 < C₂) (hlam : lam₁ < lam₂)
    (hlower : ∀ᶠ x in atTop,
      c₁ * (x + 1) ^ (-k₁) * Real.exp (-lam₁ * x) ≤ cdf μ₁ (-x))
    (hupper : ∀ᶠ x in atTop, cdf μ₂ (-x) ≤ C₂ * Real.exp (-lam₂ * x)) :
    ∀ᶠ p in 𝓝[>] (0 : ℝ), μ₁.quantile p < μ₂.quantile p := by
  have hdom : ∀ᶠ x in atTop, cdf μ₂ (-x) < cdf μ₁ (-x) := by
    filter_upwards [hupper, eventually_mul_exp_lt_rpow_mul_exp hc₁ hC₂ hlam, hlower] with
      x hx2 hgap hx1
    exact (hx2.trans_lt hgap).trans_le hx1
  obtain ⟨M, hM⟩ := eventually_atTop.mp hdom
  refine eventually_quantile_lt_nhdsGT_zero_of_cdf_gt μ₁ μ₂ hμ₁c hμ₂c hμ₂pos
    ⟨M, fun x hx ↦ ?_⟩
  simpa using hM (-x) (by linarith)

/-! ### Concrete benchmark witnesses -/

/-- Affine Q–Q plot identity between two Gaussian laws (`v₂ ≠ 0`):
`qqFunction (gaussianReal m₁ v₁) (gaussianReal m₂ v₂) x = m₁ + √v₁ * ((x - m₂) / √v₂)`. -/
theorem qqFunction_gaussianReal (m₁ m₂ : ℝ) (v₁ : ℝ≥0) {v₂ : ℝ≥0} (hv₂ : v₂ ≠ 0) (x : ℝ) :
    qqFunction (gaussianReal m₁ v₁) (gaussianReal m₂ v₂) x =
      m₁ + √(v₁ : ℝ) * ((x - m₂) / √(v₂ : ℝ)) := by
  let z : ℝ := (x - m₂) / √(v₂ : ℝ)
  have hz : cdf (gaussianReal 0 1) z ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero z,
      TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero z⟩
  have hmono : StrictMonoOn (cdf (gaussianReal 0 1))
      (cdf (gaussianReal 0 1) ⁻¹' Set.Ioo 0 1) :=
    (TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero).strictMonoOn _
  rw [qqFunction_apply, TauCeti.Probability.cdf_gaussianReal_eq_cdf_zero_one m₂ hv₂ x,
    TauCeti.Probability.quantile_gaussianReal_eq_add_mul m₁ v₁ hz,
    Measure.quantile_cdf _ hmono hz]

/-- Closed-form Q–Q plot function between `gaussianReal 0 4` (standard deviation `2`) and the
standard normal law `gaussianReal 0 1`, equal to `2 * x`. -/
theorem qqFunction_gaussianReal_zero_four_zero_one (x : ℝ) :
    qqFunction (gaussianReal 0 4) (gaussianReal 0 1) x = 2 * x := by
  have h4 : √((4 : ℝ≥0) : ℝ) = 2 := by
    rw [show ((4 : ℝ≥0) : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
  rw [qqFunction_gaussianReal 0 0 4 one_ne_zero x, h4]
  norm_num

/-- Reciprocity benchmark between `gaussianReal 0 4` and `gaussianReal 0 1` via
`PaperLib.ProbabilityTheory.qqFunction_comp_eq_id`. -/
theorem qqFunction_comp_gaussianReal_zero_four_zero_one (x : ℝ) :
    qqFunction (gaussianReal 0 4) (gaussianReal 0 1)
      (qqFunction (gaussianReal 0 1) (gaussianReal 0 4) x) = x := by
  have h4 : (4 : ℝ≥0) ≠ 0 := by norm_num
  exact qqFunction_comp_eq_id (gaussianReal 0 4) (gaussianReal 0 1)
    (continuous_cdf_gaussianReal 0 one_ne_zero)
    (TauCeti.Probability.strictMono_cdf_gaussianReal 0 h4) x

private lemma one_sub_cdf_expMeasure_of_nonneg {r x : ℝ} (hr : 0 < r) (hx : 0 ≤ x) :
    1 - cdf (expMeasure r) x = Real.exp (-r * x) := by
  have hprob : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  rw [← Measure.measureReal_Ioi_eq_one_sub_cdf,
    TauCeti.Probability.measureReal_Ioi_expMeasure hr x, ite_eq_left hx, neg_mul]

/-- Concrete heavy-tail benchmark: the unit exponential law `expMeasure 1` eventually has strictly
larger upper quantiles than the standard Gaussian law `gaussianReal 0 1` as `p → 1⁻`. -/
theorem eventually_gaussianReal_quantile_lt_expMeasure_nhdsLT_one :
    ∀ᶠ p in 𝓝[<] (1 : ℝ), (gaussianReal 0 1).quantile p < (expMeasure 1).quantile p := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have hcont : Continuous (cdf (expMeasure 1)) := Measure.continuous_cdf_of_noAtoms _
  refine eventually_gaussianReal_quantile_lt_nhdsLT_one_of_exp_lower (expMeasure 1) hcont
    0 one_ne_zero (c := 1) (lam := 1) (k := 0) (M := 0) one_pos one_pos fun x hx ↦ ?_
  rw [one_sub_cdf_expMeasure_of_nonneg one_pos hx]
  simp

/-- Concrete separated-rate benchmark: `expMeasure 1` eventually has strictly larger upper quantiles
than `expMeasure 2` as `p → 1⁻`. -/
theorem eventually_expMeasure_two_quantile_lt_expMeasure_one_nhdsLT_one :
    ∀ᶠ p in 𝓝[<] (1 : ℝ), (expMeasure 2).quantile p < (expMeasure 1).quantile p := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have : IsProbabilityMeasure (expMeasure 2) :=
    isProbabilityMeasure_expMeasure (by norm_num : (0 : ℝ) < 2)
  have hc1 : Continuous (cdf (expMeasure 1)) := Measure.continuous_cdf_of_noAtoms _
  have hc2 : Continuous (cdf (expMeasure 2)) := Measure.continuous_cdf_of_noAtoms _
  have hlt2 : ∀ x, cdf (expMeasure 2) x < 1 :=
    TauCeti.Probability.cdf_expMeasure_lt_one (by norm_num)
  refine eventually_lt_quantile_nhdsLT_one_of_exp_rates (expMeasure 1) (expMeasure 2) hc1 hc2 hlt2
    (c₁ := 1) (C₂ := 1) (lam₁ := 1) (lam₂ := 2) (k₁ := 0) one_pos one_pos
    (by norm_num) ?_ ?_
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    rw [one_sub_cdf_expMeasure_of_nonneg one_pos hx]
    simp
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    rw [one_sub_cdf_expMeasure_of_nonneg (by norm_num) hx]
    simp

end ProbabilityTheory

end PaperLib

end
