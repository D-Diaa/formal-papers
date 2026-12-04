/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Probability.Distributions.ChiSquared.Quantile
public import TauCeti.Probability.Distributions.Exponential.Basic
public import TauCeti.Probability.Distributions.NoncentralChiSquared.Convolution
public import TauCeti.Probability.Distributions.Uniform.Basic
public import TauCeti.Probability.Independence.ConvolutionPower

import TauCeti.Probability.Distributions.Exponential.Quantile
import TauCeti.Probability.Distributions.NoncentralChiSquared.Gaussian

/-!
# Exact Sampling Decompositions for Central and Noncentral Chi-Square Laws

Exact sampling decompositions and inverse transform representations for central
(`chiSquaredMeasure`) and noncentral (`noncentralChiSquaredMeasure`) chi-square laws, proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Direct quantile inversion (`0 ≤ δ`)**: pushing `uniformMeasure 0 1` forward along
   `(chiSquaredMeasure δ).quantile` (and `2 * TauCeti.inverseRegularizedGamma (δ / 2) (U ω)` for
   `0 < δ`).
2. **Exponential and even-degree chi-square transforms**: exponential law `u ↦ -Real.log u / r`
   (`map_neg_log_div_uniformMeasure`) and `-2 * ∑ j < n, Real.log (U j)` with law
   `chiSquaredMeasure (2 * n)`.
3. **Poisson-mixture decomposition (`0 ≤ δ`, `l : ℝ≥0`)**: realizing
   `noncentralChiSquaredMeasure δ l` via `-2 * ∑ j < N, Real.log (U j) + Z` for independent
   `N ~ poissonMeasure (l / 2)`, i.i.d. uniform draws `U`, and `Z ~ chiSquaredMeasure δ`, as well
   as the mixture convolution identity `noncentralChiSquaredMeasure_eq_bind_conv`.
4. **Large-noncentrality split (`λ = 2 * r + λ'`, `r : ℝ≥0`)**: measure-level and
   random-variable piecewise split plus iterated `Nat.floor ((l : ℝ) / (2 * r))`-step reduction
   to remainder `≤ 2 * r` (for `0 < r`).
5. **Domain sharpness and non-vacuity witnesses**: counterexamples for `δ < 0` and dependent
   uniforms, plus an explicit canonical product-space realization of the split decomposition.

## Main definitions

* `PaperLib.ProbabilityTheory.noncentralChiSquaredSplitStep`: one-step large-noncentrality split
  operator at rate `r : ℝ≥0` (step size `2 * r`).
* `PaperLib.ProbabilityTheory.noncentralChiSquaredIteratedStep`: recursive `n`-step split sampling
  measure reducing noncentrality by `2 * r` at each step.
* `PaperLib.ProbabilityTheory.noncentralChiSquaredIteratedLaw`: multi-step iterated sampling measure
  executing `Nat.floor ((l : ℝ) / (2 * (r : ℝ)))` split steps down to a remainder `≤ 2 * r`.

## Main results

* `PaperLib.ProbabilityTheory.map_quantile_chiSquaredMeasure`,
  `PaperLib.ProbabilityTheory.hasLaw_quantile_chiSquaredMeasure`,
  `PaperLib.ProbabilityTheory.hasLaw_two_mul_inverseRegularizedGamma`: direct quantile inversion for
  central chi-square laws.
* `PaperLib.ProbabilityTheory.map_neg_log_div_uniformMeasure`,
  `PaperLib.ProbabilityTheory.map_neg_two_mul_log_uniformMeasure`,
  `PaperLib.ProbabilityTheory.hasLaw_neg_two_mul_log_of_uniformMeasure`,
  `PaperLib.ProbabilityTheory.hasLaw_neg_two_mul_sum_log_of_uniformMeasure`,
  `PaperLib.ProbabilityTheory.map_neg_two_mul_sum_log_infinitePi_uniformMeasure`: logarithmic
  transforms of independent standard uniform variables to exponential and even-degree central
  chi-square laws.
* `PaperLib.ProbabilityTheory.convolutionPower_chiSquaredMeasure_two`,
  `PaperLib.ProbabilityTheory.noncentralChiSquaredMeasure_eq_bind_conv`,
  `PaperLib.ProbabilityTheory.map_neg_two_mul_sum_log_prod_poissonMeasure`,
  `PaperLib.ProbabilityTheory.map_neg_two_mul_sum_log_add_prod_poissonMeasure`,
  `PaperLib.ProbabilityTheory.hasLaw_neg_two_mul_sum_log_of_poissonMeasure`,
  `PaperLib.ProbabilityTheory.hasLaw_noncentralChiSquared_poissonMixture`: Poisson-mixture
  decomposition for noncentral chi-square laws.
* `PaperLib.ProbabilityTheory.noncentralChiSquaredMeasure_split_eq`,
  `PaperLib.ProbabilityTheory.noncentralChiSquaredSplitStep_eq`,
  `PaperLib.ProbabilityTheory.noncentralChiSquaredIteratedStep_eq`,
  `PaperLib.ProbabilityTheory.noncentralChiSquaredIteratedLaw_rem_le`,
  `PaperLib.ProbabilityTheory.noncentralChiSquaredIteratedLaw_eq`,
  `PaperLib.ProbabilityTheory.hasLaw_noncentralChiSquared_split`: measure-level, random-variable,
  and iterated large-noncentrality split theorems.
* `PaperLib.ProbabilityTheory.exists_neg_degree_quantile_map_ne_chiSquaredMeasure`,
  `PaperLib.ProbabilityTheory.exists_dependent_uniform_neg_two_mul_sum_log_ne`,
  `PaperLib.ProbabilityTheory.exists_noncentralChiSquared_split_realization`: domain sharpness and
  canonical product-space non-vacuity witnesses.

## References

* L. Devroye, *Non-Uniform Random Variate Generation*, Springer-Verlag, New York, 1986,
  Ch. II & Ch. IX, doi:10.1007/978-1-4613-8643-8, ISBN 978-1-4613-8645-2.
* N. L. Johnson, S. Kotz, and N. Balakrishnan, *Continuous Univariate Distributions*, Vol. 2,
  2nd ed., Wiley Series in Probability and Mathematical Statistics, John Wiley & Sons, Inc.,
  New York, 1995, Ch. 29, ISBN 0-471-58494-0.
* [O. Kallenberg, *Foundations of Modern Probability*][kallenberg2021] (2021), 3rd ed.,
  Probability Theory and Stochastic Modelling **99**, Springer Nature Switzerland, Ch. 3 & Ch. 5,
  doi:10.1007/978-3-030-61871-1, ISBN 978-3-030-61871-1.

## Tags

chi-square distribution, noncentral chi-square distribution, inverse transform sampling,
Poisson mixture, quantile
-/

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal NNReal MeasureTheory

namespace PaperLib.ProbabilityTheory

private lemma measurable_neg_two_mul_sum_log :
    Measurable (fun p : ℕ × (ℕ → ℝ) ↦ -2 * ∑ j ∈ Finset.range p.1, Real.log (p.2 j)) :=
  (measurable_from_prod_countable_right fun n ↦
    Finset.measurable_sum (Finset.range n) fun j _ ↦
      Real.measurable_log.comp (measurable_pi_apply j)).const_mul (-2)

/-! ### 1. Direct Quantile Inversion and Logarithmic Transforms -/

section DirectInversionAndLog

/-- The standard uniform law on `(0, 1]` equals Lebesgue measure restricted to `(0, 1)`. -/
private lemma uniformMeasure_zero_one_eq_restrict_Ioo :
    uniformMeasure 0 1 = volume.restrict (Ioo (0 : ℝ) 1) := by
  rw [uniformMeasure_eq_smul, Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  norm_num

/-- A standard uniform variable lies in the open unit interval `(0, 1)` almost surely. -/
private lemma ae_mem_Ioo_uniformMeasure_zero_one :
    ∀ᵐ u ∂(uniformMeasure 0 1), u ∈ Ioo (0 : ℝ) 1 := by
  rw [uniformMeasure_zero_one_eq_restrict_Ioo]
  exact ae_restrict_mem measurableSet_Ioo

/-- **Direct quantile inversion for central chi-square laws**: pushing `uniformMeasure 0 1`
forward along `(chiSquaredMeasure δ).quantile` yields `chiSquaredMeasure δ` for every `0 ≤ δ`,
including the Dirac boundary at `δ = 0`. -/
public theorem map_quantile_chiSquaredMeasure {δ : ℝ} (hδ : 0 ≤ δ) :
    (uniformMeasure 0 1).map (chiSquaredMeasure δ).quantile = chiSquaredMeasure δ := by
  let _ := isProbabilityMeasure_chiSquaredMeasure hδ
  rw [uniformMeasure_zero_one_eq_restrict_Ioo, Measure.map_quantile_volume_Ioo]

/-- Reflection `u ↦ 1 - u` preserves the standard uniform measure `uniformMeasure 0 1`. -/
private lemma map_one_sub_uniformMeasure :
    (uniformMeasure 0 1).map (fun u : ℝ ↦ 1 - u) = uniformMeasure 0 1 := by
  have hpre : (fun u : ℝ ↦ 1 - u) ⁻¹' Ioo (0 : ℝ) 1 = Ioo 0 1 := by
    ext u
    simp only [mem_preimage, mem_Ioo]
    constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
  have hfun : (fun u : ℝ ↦ 1 - u) = fun u : ℝ ↦ (-1 : ℝ) * u + 1 := by
    ext u
    ring
  have hmap : Measure.map (fun u : ℝ ↦ 1 - u) volume = volume := by
    rw [hfun, TauCeti.map_volume_mul_add (by norm_num : (-1 : ℝ) ≠ 0) 1]
    norm_num
  conv_lhs =>
    rw [uniformMeasure_zero_one_eq_restrict_Ioo, ← hpre,
      ← Measure.restrict_map (by fun_prop) measurableSet_Ioo, hmap]
  exact uniformMeasure_zero_one_eq_restrict_Ioo.symm

/-- Pushing `uniformMeasure 0 1` forward along `u ↦ -Real.log u / r` (`0 < r`) produces the
exponential law `expMeasure r`. -/
public theorem map_neg_log_div_uniformMeasure {r : ℝ} (hr : 0 < r) :
    (uniformMeasure 0 1).map (fun u ↦ -Real.log u / r) = expMeasure r := by
  let _ : IsProbabilityMeasure (expMeasure r) := by
    rw [expMeasure]
    exact isProbabilityMeasure_gammaMeasure one_pos hr
  have hmeas_log : Measurable (fun u : ℝ ↦ -Real.log u / r) :=
    Real.measurable_log.neg.div_const r
  have hae : (fun u : ℝ ↦ -Real.log (1 - u) / r) =ᵐ[uniformMeasure 0 1]
      (expMeasure r).quantile := by
    filter_upwards [ae_mem_Ioo_uniformMeasure_zero_one] with u hu
    exact (quantile_expMeasure hr hu).symm
  have hcomp : (fun u : ℝ ↦ -Real.log (1 - u) / r) =
      (fun u : ℝ ↦ -Real.log u / r) ∘ (fun u : ℝ ↦ 1 - u) := rfl
  calc
    (uniformMeasure 0 1).map (fun u ↦ -Real.log u / r)
        = ((uniformMeasure 0 1).map (fun u ↦ 1 - u)).map (fun u ↦ -Real.log u / r) := by
          rw [map_one_sub_uniformMeasure]
    _ = (uniformMeasure 0 1).map (fun u ↦ -Real.log (1 - u) / r) := by
          rw [Measure.map_map hmeas_log (by fun_prop), hcomp]
    _ = (uniformMeasure 0 1).map (expMeasure r).quantile :=
          Measure.map_congr hae
    _ = expMeasure r := by
          rw [uniformMeasure_zero_one_eq_restrict_Ioo, Measure.map_quantile_volume_Ioo]

/-- Pushing `uniformMeasure 0 1` forward along `u ↦ -2 * Real.log u` gives `chiSquaredMeasure 2`. -/
public theorem map_neg_two_mul_log_uniformMeasure :
    (uniformMeasure 0 1).map (fun u ↦ -2 * Real.log u) = chiSquaredMeasure 2 := by
  have hfun : (fun u : ℝ ↦ -2 * Real.log u) = fun u : ℝ ↦ -Real.log u / (1 / 2) := by
    ext u
    ring
  rw [hfun, map_neg_log_div_uniformMeasure (by norm_num), ← chiSquaredMeasure_two]

end DirectInversionAndLog

section DirectInversionAndLogRV

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- **Direct quantile inversion for central chi-square random variables**: if `U` has law
`uniformMeasure 0 1` and `0 ≤ δ`, then `(chiSquaredMeasure δ).quantile ∘ U` has law
`chiSquaredMeasure δ`. -/
public theorem hasLaw_quantile_chiSquaredMeasure {U : Ω → ℝ}
    (hU : HasLaw U (uniformMeasure 0 1) P) {δ : ℝ} (hδ : 0 ≤ δ) :
    HasLaw (fun ω ↦ (chiSquaredMeasure δ).quantile (U ω)) (chiSquaredMeasure δ) P :=
  (HasLaw.mk (Measure.measurable_quantile _).aemeasurable
    (map_quantile_chiSquaredMeasure hδ)).fun_comp hU

/-- For positive degrees of freedom `0 < δ`, `2 * TauCeti.inverseRegularizedGamma (δ / 2) (U ω)`
has law `chiSquaredMeasure δ` whenever `U` has law `uniformMeasure 0 1`. -/
public theorem hasLaw_two_mul_inverseRegularizedGamma {U : Ω → ℝ}
    (hU : HasLaw U (uniformMeasure 0 1) P) {δ : ℝ} (hδ : 0 < δ) :
    HasLaw (fun ω ↦ 2 * TauCeti.inverseRegularizedGamma (δ / 2) (U ω))
      (chiSquaredMeasure δ) P := by
  have hfun : (fun ω ↦ 2 * TauCeti.inverseRegularizedGamma (δ / 2) (U ω)) =
      fun ω ↦ (chiSquaredMeasure δ).quantile (U ω) := by
    ext ω
    rw [chiSquaredMeasure_eq_gammaMeasure hδ, quantile_gammaMeasure (half_pos hδ) one_half_pos]
    ring
  rw [hfun]
  exact hasLaw_quantile_chiSquaredMeasure hU hδ.le

/-- If `U` has law `uniformMeasure 0 1`, then `-2 * Real.log (U ω)` has law `chiSquaredMeasure 2`.
-/
public theorem hasLaw_neg_two_mul_log_of_uniformMeasure {U : Ω → ℝ}
    (hU : HasLaw U (uniformMeasure 0 1) P) :
    HasLaw (fun ω ↦ -2 * Real.log (U ω)) (chiSquaredMeasure 2) P :=
  (HasLaw.mk (Real.measurable_log.const_mul (-2)).aemeasurable
    map_neg_two_mul_log_uniformMeasure).fun_comp hU

/-- For `n : ℕ` and an i.i.d. sequence `U : ℕ → Ω → ℝ` with `uniformMeasure 0 1` marginals,
`-2 * ∑ j ∈ Finset.range n, Real.log (U j ω)` has law `chiSquaredMeasure (2 * n)`, including at
`n = 0`. -/
public theorem hasLaw_neg_two_mul_sum_log_of_uniformMeasure (n : ℕ) {U : ℕ → Ω → ℝ}
    (hindep : iIndepFun U P) (hU : ∀ j, HasLaw (U j) (uniformMeasure 0 1) P) :
    HasLaw (fun ω ↦ -2 * ∑ j ∈ Finset.range n, Real.log (U j ω))
      (chiSquaredMeasure (2 * n)) P := by
  let Y : Fin n → Ω → ℝ := fun j ω ↦ -2 * Real.log (U j ω)
  have hindepY : iIndepFun Y P :=
    (hindep.precomp Fin.val_injective).comp (fun (_ : Fin n) (u : ℝ) ↦ -2 * Real.log u)
      (fun _ ↦ Real.measurable_log.const_mul (-2))
  have hlawY : ∀ j : Fin n, HasLaw (Y j) (chiSquaredMeasure 2) P :=
    fun j ↦ hasLaw_neg_two_mul_log_of_uniformMeasure (hU j)
  have hsum := TauCeti.Probability.iIndepFun.hasLaw_sum_chiSquared hindepY hlawY
  have hfun : (fun ω ↦ ∑ j : Fin n, Y j ω) =
      fun ω ↦ -2 * ∑ j ∈ Finset.range n, Real.log (U j ω) := by
    ext ω
    dsimp only [Y]
    rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun j ↦ Real.log (U j ω)) n]
  have hdeg : (∑ _j : Fin n, (2 : ℝ)) = 2 * (n : ℝ) := by
    simp [mul_comm]
  rwa [hfun, hdeg] at hsum

end DirectInversionAndLogRV

/-! ### 2. Poisson-Mixture Decomposition for Noncentral Chi-Square Laws -/

section PoissonMixture

/-- Under the countable i.i.d. uniform product law, `-2 * ∑ j ∈ Finset.range n, Real.log (u j)`
has law `chiSquaredMeasure (2 * n)`. -/
public theorem map_neg_two_mul_sum_log_infinitePi_uniformMeasure (n : ℕ) :
    (Measure.infinitePi fun _ : ℕ ↦ uniformMeasure 0 1).map
        (fun u : ℕ → ℝ ↦ -2 * ∑ j ∈ Finset.range n, Real.log (u j)) =
      chiSquaredMeasure (2 * n) := by
  have hindep : iIndepFun (fun (j : ℕ) (u : ℕ → ℝ) ↦ u j)
      (Measure.infinitePi fun _ : ℕ ↦ uniformMeasure 0 1) :=
    iIndepFun_infinitePi (fun _ ↦ measurable_id)
  have hU : ∀ j : ℕ, HasLaw (fun u : ℕ → ℝ ↦ u j) (uniformMeasure 0 1)
      (Measure.infinitePi fun _ : ℕ ↦ uniformMeasure 0 1) :=
    fun j ↦ (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ uniformMeasure 0 1) j).hasLaw
  exact (hasLaw_neg_two_mul_sum_log_of_uniformMeasure n hindep hU).map_eq

/-- The `n`-th additive convolution power of `chiSquaredMeasure 2` is `chiSquaredMeasure (2 * n)`.
-/
@[simp]
public theorem convolutionPower_chiSquaredMeasure_two (n : ℕ) :
    (chiSquaredMeasure 2).convolutionPower n = chiSquaredMeasure (2 * n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Measure.convolutionPower_succ, ih,
      chiSquaredMeasure_conv_chiSquaredMeasure (by positivity) (by positivity)]
    congr 1
    push_cast
    ring

/-- For `0 ≤ δ` and `l : ℝ≥0`, `noncentralChiSquaredMeasure δ l` factors as the convolution
`noncentralChiSquaredMeasure 0 l ∗ chiSquaredMeasure δ`. -/
private lemma noncentralChiSquaredMeasure_eq_zero_conv {δ : ℝ} (hδ : 0 ≤ δ) (l : ℝ≥0) :
    noncentralChiSquaredMeasure δ l = noncentralChiSquaredMeasure 0 l ∗ chiSquaredMeasure δ := by
  simpa using (noncentralChiSquaredMeasure_conv_noncentralChiSquaredMeasure le_rfl hδ l 0).symm

/-- For `0 ≤ δ` and `l : ℝ≥0`, `noncentralChiSquaredMeasure δ l` is the `poissonMeasure (l / 2)`
mixture of `chiSquaredMeasure (2 * n) ∗ chiSquaredMeasure δ`. -/
public theorem noncentralChiSquaredMeasure_eq_bind_conv {δ : ℝ} (hδ : 0 ≤ δ) (l : ℝ≥0) :
    noncentralChiSquaredMeasure δ l =
      (poissonMeasure (l / 2)).bind (fun n : ℕ ↦
        chiSquaredMeasure (2 * n) ∗ chiSquaredMeasure δ) := by
  rw [noncentralChiSquaredMeasure_of_nonneg hδ]
  refine Measure.bind_congr_right (ae_of_all _ fun n ↦ ?_)
  dsimp only
  rw [chiSquaredMeasure_conv_chiSquaredMeasure (by positivity) hδ, add_comm]

/-- Canonical product-measure Poisson-mixture representation at degree zero: pushing
`(poissonMeasure (l / 2)).prod (Measure.infinitePi fun _ : ℕ ↦ uniformMeasure 0 1)` forward along
`(n, u) ↦ -2 * ∑ j ∈ Finset.range n, Real.log (u j)` yields `noncentralChiSquaredMeasure 0 l`. -/
public theorem map_neg_two_mul_sum_log_prod_poissonMeasure (l : ℝ≥0) :
    ((poissonMeasure (l / 2)).prod (Measure.infinitePi fun _ : ℕ ↦ uniformMeasure 0 1)).map
        (fun z : ℕ × (ℕ → ℝ) ↦ -2 * ∑ j ∈ Finset.range z.1, Real.log (z.2 j)) =
      noncentralChiSquaredMeasure 0 l := by
  let _ := isProbabilityMeasure_chiSquaredMeasure (by norm_num : (0 : ℝ) ≤ 2)
  have hmeas_seq : Measurable (fun (u : ℕ → ℝ) (j : ℕ) ↦ -2 * Real.log (u j)) :=
    Measurable.of_eval fun j ↦ (Real.measurable_log.const_mul (-2)).comp (measurable_pi_apply j)
  have hmap_inf :
      (Measure.infinitePi fun _ : ℕ ↦ uniformMeasure 0 1).map
          (fun (u : ℕ → ℝ) (j : ℕ) ↦ -2 * Real.log (u j)) =
        Measure.infinitePi fun _ : ℕ ↦ chiSquaredMeasure 2 := by
    rw [Measure.infinitePi_map_pi (f := fun _ (x : ℝ) ↦ -2 * Real.log x)
      (fun _ : ℕ ↦ uniformMeasure 0 1) (fun _ ↦ Real.measurable_log.const_mul (-2))]
    simp only [map_neg_two_mul_log_uniformMeasure]
  have hmeas_sum : Measurable (fun z : ℕ × (ℕ → ℝ) ↦ ∑ j ∈ Finset.range z.1, z.2 j) :=
    measurable_from_prod_countable_right fun n ↦
      Finset.measurable_sum (Finset.range n) fun j _ ↦ measurable_pi_apply j
  have hcomp :
      (fun z : ℕ × (ℕ → ℝ) ↦ -2 * ∑ j ∈ Finset.range z.1, Real.log (z.2 j)) =
        (fun z : ℕ × (ℕ → ℝ) ↦ ∑ j ∈ Finset.range z.1, z.2 j) ∘
          Prod.map id (fun (u : ℕ → ℝ) (j : ℕ) ↦ -2 * Real.log (u j)) := by
    ext ⟨n, u⟩
    simp [Finset.mul_sum]
  rw [hcomp, ← Measure.map_map hmeas_sum (measurable_id.prodMap hmeas_seq),
    ← Measure.map_prod_map _ _ measurable_id hmeas_seq, Measure.map_id, hmap_inf,
    Measure.map_sum_range_prod_infinitePi, noncentralChiSquaredMeasure_of_nonneg le_rfl]
  congr 1
  ext n
  simp

/-- Canonical product-measure Poisson-mixture representation for `noncentralChiSquaredMeasure δ l`
(`0 ≤ δ`, `l : ℝ≥0`): combining `N ~ poissonMeasure (l / 2)`, an i.i.d. sequence
`U ~ (uniformMeasure 0 1)^{⊗ ℕ}`, and `Z ~ chiSquaredMeasure δ` via
`-2 * ∑ j ∈ Finset.range N, Real.log (U j) + Z` yields `noncentralChiSquaredMeasure δ l`. -/
public theorem map_neg_two_mul_sum_log_add_prod_poissonMeasure {δ : ℝ} (hδ : 0 ≤ δ) (l : ℝ≥0) :
    (((poissonMeasure (l / 2)).prod (Measure.infinitePi fun _ : ℕ ↦ uniformMeasure 0 1)).prod
        (chiSquaredMeasure δ)).map
        (fun z : (ℕ × (ℕ → ℝ)) × ℝ ↦
          -2 * ∑ j ∈ Finset.range z.1.1, Real.log (z.1.2 j) + z.2) =
      noncentralChiSquaredMeasure δ l := by
  let _ := isProbabilityMeasure_chiSquaredMeasure hδ
  let _ := isProbabilityMeasure_noncentralChiSquaredMeasure le_rfl l
  have hcomp :
      (fun z : (ℕ × (ℕ → ℝ)) × ℝ ↦
          -2 * ∑ j ∈ Finset.range z.1.1, Real.log (z.1.2 j) + z.2) =
        (fun p : ℝ × ℝ ↦ p.1 + p.2) ∘
          Prod.map (fun p : ℕ × (ℕ → ℝ) ↦ -2 * ∑ j ∈ Finset.range p.1, Real.log (p.2 j)) id :=
    rfl
  rw [hcomp,
    ← Measure.map_map measurable_add (measurable_neg_two_mul_sum_log.prodMap measurable_id),
    ← Measure.map_prod_map _ _ measurable_neg_two_mul_sum_log measurable_id, Measure.map_id,
    ← Measure.conv, map_neg_two_mul_sum_log_prod_poissonMeasure,
    ← noncentralChiSquaredMeasure_eq_zero_conv hδ]

end PoissonMixture

section PoissonMixtureRV

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- Degree-zero Poisson-mixture sampling representation: for `l : ℝ≥0`, if
`N ~ poissonMeasure (l / 2)` and `U : ℕ → Ω → ℝ` is an i.i.d. sequence with
`uniformMeasure 0 1` marginals independent of `N`, then
`-2 * ∑ j ∈ Finset.range (N ω), Real.log (U j ω)` has law `noncentralChiSquaredMeasure 0 l`. -/
public theorem hasLaw_neg_two_mul_sum_log_of_poissonMeasure (l : ℝ≥0)
    {N : Ω → ℕ} {U : ℕ → Ω → ℝ}
    (hN : HasLaw N (poissonMeasure (l / 2)) P)
    (hindepU : iIndepFun U P)
    (hU : ∀ j, HasLaw (U j) (uniformMeasure 0 1) P)
    (hNU : IndepFun N (fun ω j ↦ U j ω) P) :
    HasLaw (fun ω ↦ -2 * ∑ j ∈ Finset.range (N ω), Real.log (U j ω))
      (noncentralChiSquaredMeasure 0 l) P := by
  let _ : IsProbabilityMeasure P := hindepU.isProbabilityMeasure
  have hseq : AEMeasurable (fun ω j ↦ U j ω) P :=
    aemeasurable_pi_iff.2 fun j ↦ (hU j).aemeasurable
  have hpair := hNU.hasLaw_prod hN (hindepU.hasLaw_infinitePi hU hseq)
  exact (HasLaw.mk measurable_neg_two_mul_sum_log.aemeasurable
    (map_neg_two_mul_sum_log_prod_poissonMeasure l)).fun_comp hpair

/-- **Poisson-mixture sampling decomposition for noncentral chi-square laws**: for `0 ≤ δ` and
`l : ℝ≥0`, given mutually independent `N ~ poissonMeasure (l / 2)`, an i.i.d. sequence
`U : ℕ → Ω → ℝ` with `uniformMeasure 0 1` marginals, and `Z ~ chiSquaredMeasure δ`, the variable
`-2 * ∑ j ∈ Finset.range (N ω), Real.log (U j ω) + Z ω` has exact law
`noncentralChiSquaredMeasure δ l`. -/
public theorem hasLaw_noncentralChiSquared_poissonMixture {δ : ℝ} (hδ : 0 ≤ δ) (l : ℝ≥0)
    {N : Ω → ℕ} {U : ℕ → Ω → ℝ} {Z : Ω → ℝ}
    (hN : HasLaw N (poissonMeasure (l / 2)) P)
    (hindepU : iIndepFun U P)
    (hU : ∀ j, HasLaw (U j) (uniformMeasure 0 1) P)
    (hZ : HasLaw Z (chiSquaredMeasure δ) P)
    (hNU : IndepFun N (fun ω j ↦ U j ω) P)
    (hNUZ : IndepFun (fun ω ↦ (N ω, fun j ↦ U j ω)) Z P) :
    HasLaw (fun ω ↦ -2 * ∑ j ∈ Finset.range (N ω), Real.log (U j ω) + Z ω)
      (noncentralChiSquaredMeasure δ l) P := by
  let _ : IsProbabilityMeasure P := hindepU.isProbabilityMeasure
  let _ := isProbabilityMeasure_chiSquaredMeasure hδ
  have hseq : AEMeasurable (fun ω j ↦ U j ω) P :=
    aemeasurable_pi_iff.2 fun j ↦ (hU j).aemeasurable
  have hpair1 := hNU.hasLaw_prod hN (hindepU.hasLaw_infinitePi hU hseq)
  have hpair2 := hNUZ.hasLaw_prod hpair1 hZ
  have hmeas : Measurable (fun z : (ℕ × (ℕ → ℝ)) × ℝ ↦
      -2 * ∑ j ∈ Finset.range z.1.1, Real.log (z.1.2 j) + z.2) :=
    (measurable_neg_two_mul_sum_log.comp measurable_fst).add measurable_snd
  exact (HasLaw.mk hmeas.aemeasurable
    (map_neg_two_mul_sum_log_add_prod_poissonMeasure hδ l)).fun_comp hpair2

end PoissonMixtureRV

/-! ### 3. Large-Noncentrality Split and Multi-Step Iterated Sampling Measure -/

section LargeNoncentralitySplit

private lemma bind_nat_conv_right {ρ : Measure ℕ} [IsProbabilityMeasure ρ]
    (K : ℕ → Measure ℝ) [∀ k, IsProbabilityMeasure (K k)]
    (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    (ρ.bind K) ∗ μ = ρ.bind (fun k ↦ K k ∗ μ) := by
  let _ : IsProbabilityMeasure (ρ.bind K) :=
    isProbabilityMeasure_bind Measurable.of_discrete.aemeasurable
      (ae_of_all _ fun _ ↦ inferInstance)
  ext s hs
  simp_rw [← lintegral_indicator_one hs]
  have hf : Measurable (s.indicator (1 : ℝ → ℝ≥0∞)) := measurable_const.indicator hs
  have hint :
      Measurable (fun x : ℝ ↦ ∫⁻ y : ℝ, (s.indicator (1 : ℝ → ℝ≥0∞)) (x + y) ∂μ) :=
    (hf.comp measurable_add).lintegral_prod_right'
  rw [Measure.lintegral_conv hf,
    Measure.lintegral_bind Measurable.of_discrete.aemeasurable (Measurable.aemeasurable hint),
    Measure.lintegral_bind Measurable.of_discrete.aemeasurable (Measurable.aemeasurable hf)]
  refine lintegral_congr fun k ↦ ?_
  exact (Measure.lintegral_conv hf).symm

/-- **Measure-level large-noncentrality split**: for `0 ≤ δ` and `r l l' : ℝ≥0` with
`2 * r + l' = l`, `noncentralChiSquaredMeasure δ l` equals the `poissonMeasure r` mixture of
`noncentralChiSquaredMeasure δ l'` at `k = 0` and
`chiSquaredMeasure (2 * (k - 1)) ∗ chiSquaredMeasure 1 ∗ noncentralChiSquaredMeasure 1 l' ∗
chiSquaredMeasure δ` for `k ≥ 1`. -/
public theorem noncentralChiSquaredMeasure_split_eq {δ : ℝ} (hδ : 0 ≤ δ) (r l l' : ℝ≥0)
    (hl : 2 * r + l' = l) :
    noncentralChiSquaredMeasure δ l =
      (poissonMeasure r).bind (fun k ↦
        if k = 0 then noncentralChiSquaredMeasure δ l'
        else chiSquaredMeasure (2 * (k - 1)) ∗ chiSquaredMeasure 1 ∗
          noncentralChiSquaredMeasure 1 l' ∗ chiSquaredMeasure δ) := by
  let _ := isProbabilityMeasure_noncentralChiSquaredMeasure hδ l'
  have hK : ∀ k : ℕ, IsProbabilityMeasure (chiSquaredMeasure (2 * (k : ℝ))) :=
    fun k ↦ isProbabilityMeasure_chiSquaredMeasure (by positivity)
  have hdiv : (2 * r) / 2 = r := mul_div_cancel_left₀ r two_ne_zero
  calc
    noncentralChiSquaredMeasure δ l
        = noncentralChiSquaredMeasure (0 + δ) (2 * r + l') := by rw [zero_add, hl]
    _ = noncentralChiSquaredMeasure 0 (2 * r) ∗ noncentralChiSquaredMeasure δ l' :=
          (noncentralChiSquaredMeasure_conv_noncentralChiSquaredMeasure le_rfl hδ (2 * r) l').symm
    _ = ((poissonMeasure r).bind (fun k : ℕ ↦ chiSquaredMeasure (2 * (k : ℝ)))) ∗
          noncentralChiSquaredMeasure δ l' := by
          rw [noncentralChiSquaredMeasure_of_nonneg le_rfl (2 * r), hdiv]
          simp only [zero_add]
    _ = (poissonMeasure r).bind (fun k : ℕ ↦
          chiSquaredMeasure (2 * (k : ℝ)) ∗ noncentralChiSquaredMeasure δ l') :=
          bind_nat_conv_right _ _
    _ = (poissonMeasure r).bind (fun k ↦
          if k = 0 then noncentralChiSquaredMeasure δ l'
          else chiSquaredMeasure (2 * (k - 1)) ∗ chiSquaredMeasure 1 ∗
            noncentralChiSquaredMeasure 1 l' ∗ chiSquaredMeasure δ) := by
          refine Measure.bind_congr_right (ae_of_all _ fun k ↦ ?_)
          dsimp only
          rcases eq_or_ne k 0 with rfl | hk
          · simp [Measure.dirac_zero_conv]
          · rw [ite_eq_right hk]
            have hk1 : (1 : ℝ) ≤ (k : ℝ) := by
              exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk
            have hk_ge : (0 : ℝ) ≤ 2 * (k - 1) := by linarith
            rw [← noncentralChiSquaredMeasure_zero_noncentrality (2 * (k : ℝ)),
              noncentralChiSquaredMeasure_conv_noncentralChiSquaredMeasure
                (by positivity) hδ 0 l', zero_add]
            conv_rhs =>
              rw [← noncentralChiSquaredMeasure_zero_noncentrality δ,
                noncentralChiSquaredMeasure_conv_noncentralChiSquaredMeasure
                  zero_le_one hδ l' 0, add_zero,
                ← noncentralChiSquaredMeasure_zero_noncentrality 1,
                noncentralChiSquaredMeasure_conv_noncentralChiSquaredMeasure
                  zero_le_one (by positivity) 0 l', zero_add,
                ← noncentralChiSquaredMeasure_zero_noncentrality (2 * (k - 1)),
                noncentralChiSquaredMeasure_conv_noncentralChiSquaredMeasure
                  hk_ge (by positivity) 0 l', zero_add]
            congr 1
            ring

/-- One-step large-noncentrality split operator at rate `r : ℝ≥0` (step size `2 * r`), mixing
`base` (the residual `l'` law at `k = 0`) with the explicit `k ≥ 1` convolution components. -/
@[expose] public def noncentralChiSquaredSplitStep (δ : ℝ) (r l' : ℝ≥0)
    (base : Measure ℝ) : Measure ℝ :=
  (poissonMeasure r).bind (fun k ↦
    if k = 0 then base
    else chiSquaredMeasure (2 * (k - 1)) ∗ chiSquaredMeasure 1 ∗
      noncentralChiSquaredMeasure 1 l' ∗ chiSquaredMeasure δ)

/-- Applying `noncentralChiSquaredSplitStep δ r l'` to `noncentralChiSquaredMeasure δ l'`
produces `noncentralChiSquaredMeasure δ (2 * r + l')`. -/
public theorem noncentralChiSquaredSplitStep_eq {δ : ℝ} (hδ : 0 ≤ δ) (r l' : ℝ≥0) :
    noncentralChiSquaredSplitStep δ r l' (noncentralChiSquaredMeasure δ l') =
      noncentralChiSquaredMeasure δ (2 * r + l') := by
  unfold noncentralChiSquaredSplitStep
  exact (noncentralChiSquaredMeasure_split_eq hδ r (2 * r + l') l' rfl).symm

/-- Recursive `n`-step split sampling measure starting from noncentrality `l` and reducing `l` by
`2 * r` at each step. -/
@[expose] public def noncentralChiSquaredIteratedStep (δ : ℝ) (r : ℝ≥0) : ℕ → ℝ≥0 → Measure ℝ
  | 0, l => noncentralChiSquaredMeasure δ l
  | n + 1, l =>
    noncentralChiSquaredSplitStep δ r (l - 2 * r)
      (noncentralChiSquaredIteratedStep δ r n (l - 2 * r))

/-- Base step of `noncentralChiSquaredIteratedStep`. -/
@[simp]
public theorem noncentralChiSquaredIteratedStep_zero (δ : ℝ) (r l : ℝ≥0) :
    noncentralChiSquaredIteratedStep δ r 0 l = noncentralChiSquaredMeasure δ l := rfl

/-- Recursive step of `noncentralChiSquaredIteratedStep`. -/
@[simp]
public theorem noncentralChiSquaredIteratedStep_succ (δ : ℝ) (r : ℝ≥0) (n : ℕ) (l : ℝ≥0) :
    noncentralChiSquaredIteratedStep δ r (n + 1) l =
      noncentralChiSquaredSplitStep δ r (l - 2 * r)
        (noncentralChiSquaredIteratedStep δ r n (l - 2 * r)) := rfl

/-- For every `n : ℕ` and `r l : ℝ≥0` with `2 * r * n ≤ l`, `n` split steps recover
`noncentralChiSquaredMeasure δ l`. -/
public theorem noncentralChiSquaredIteratedStep_eq {δ : ℝ} (hδ : 0 ≤ δ) (r : ℝ≥0) :
    ∀ (n : ℕ) (l : ℝ≥0), 2 * r * (n : ℝ≥0) ≤ l →
      noncentralChiSquaredIteratedStep δ r n l = noncentralChiSquaredMeasure δ l
  | 0, l, _ => rfl
  | n + 1, l, hn => by
    have h1n : (1 : ℝ≥0) ≤ ((n + 1 : ℕ) : ℝ≥0) := by exact_mod_cast Nat.succ_pos n
    have h2r : 2 * r ≤ l := by
      calc 2 * r = 2 * r * 1 := (mul_one _).symm
        _ ≤ 2 * r * ((n + 1 : ℕ) : ℝ≥0) := mul_le_mul_of_nonneg_left h1n (by positivity)
        _ ≤ l := hn
    have hn' : 2 * r * (n : ℝ≥0) ≤ l - 2 * r := by
      rw [le_tsub_iff_right h2r]
      simpa [Nat.cast_add, mul_add] using hn
    rw [noncentralChiSquaredIteratedStep_succ,
      noncentralChiSquaredIteratedStep_eq hδ r n (l - 2 * r) hn',
      noncentralChiSquaredSplitStep_eq hδ r (l - 2 * r), add_tsub_cancel_of_le h2r]

/-- Multi-step iterated sampling measure for `noncentralChiSquaredMeasure δ l` at rate `r : ℝ≥0`,
iterating `Nat.floor ((l : ℝ) / (2 * (r : ℝ)))` split steps down to a remainder `≤ 2 * r`. -/
@[expose] public def noncentralChiSquaredIteratedLaw (δ : ℝ) (r l : ℝ≥0) : Measure ℝ :=
  noncentralChiSquaredIteratedStep δ r (Nat.floor ((l : ℝ) / (2 * (r : ℝ)))) l

private lemma two_mul_r_mul_floor_div_le (r l : ℝ≥0) :
    2 * r * (Nat.floor ((l : ℝ) / (2 * (r : ℝ))) : ℝ≥0) ≤ l := by
  rcases eq_or_ne r 0 with rfl | hr
  · simp
  · have hr_pos : (0 : ℝ) < 2 * (r : ℝ) := by positivity
    rw [← NNReal.coe_le_coe]
    push_cast
    have hle : ((Nat.floor ((l : ℝ) / (2 * (r : ℝ))) : ℕ) : ℝ) ≤ (l : ℝ) / (2 * (r : ℝ)) :=
      Nat.floor_le (div_nonneg l.coe_nonneg hr_pos.le)
    calc (2 : ℝ) * (r : ℝ) * (Nat.floor ((l : ℝ) / (2 * (r : ℝ))) : ℕ)
        ≤ (2 : ℝ) * (r : ℝ) * ((l : ℝ) / (2 * (r : ℝ))) := by gcongr
      _ = (l : ℝ) := mul_div_cancel₀ _ hr_pos.ne'

/-- For `0 < r`, after `Nat.floor ((l : ℝ) / (2 * (r : ℝ)))` split steps of size `2 * r`, the
remaining noncentrality is at most `2 * r` (in fact strictly less than `2 * r`). -/
public theorem noncentralChiSquaredIteratedLaw_rem_le {r : ℝ≥0} (hr : 0 < r) (l : ℝ≥0) :
    l - 2 * r * (Nat.floor ((l : ℝ) / (2 * (r : ℝ))) : ℝ≥0) ≤ 2 * r := by
  have h2r := two_mul_r_mul_floor_div_le r l
  have hr_pos : (0 : ℝ) < 2 * (r : ℝ) := by positivity
  rw [← NNReal.coe_le_coe, NNReal.coe_sub h2r]
  push_cast
  have hlt : (l : ℝ) / (2 * (r : ℝ)) <
      ((Nat.floor ((l : ℝ) / (2 * (r : ℝ))) : ℕ) : ℝ) + 1 :=
    Nat.lt_floor_add_one ((l : ℝ) / (2 * (r : ℝ)))
  have hlt' : (l : ℝ) <
      2 * (r : ℝ) * (((Nat.floor ((l : ℝ) / (2 * (r : ℝ))) : ℕ) : ℝ) + 1) := by
    calc (l : ℝ) = 2 * (r : ℝ) * ((l : ℝ) / (2 * (r : ℝ))) := (mul_div_cancel₀ _ hr_pos.ne').symm
      _ < 2 * (r : ℝ) * (((Nat.floor ((l : ℝ) / (2 * (r : ℝ))) : ℕ) : ℝ) + 1) := by gcongr
  linarith

/-- **Multi-step iterated split sampling theorem**: for every `0 ≤ δ` and `r l : ℝ≥0`,
`noncentralChiSquaredIteratedLaw δ r l = noncentralChiSquaredMeasure δ l`. -/
public theorem noncentralChiSquaredIteratedLaw_eq {δ : ℝ} (hδ : 0 ≤ δ) (r l : ℝ≥0) :
    noncentralChiSquaredIteratedLaw δ r l = noncentralChiSquaredMeasure δ l :=
  noncentralChiSquaredIteratedStep_eq hδ r (Nat.floor ((l : ℝ) / (2 * (r : ℝ)))) l
    (two_mul_r_mul_floor_div_le r l)

end LargeNoncentralitySplit

section LargeNoncentralitySplitRV

private lemma indepFun_comp_measurePreserving {Ω Ω' α β : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace α] [MeasurableSpace β]
    {P : Measure Ω} {Q : Measure Ω'} {g : Ω → Ω'} {X : Ω' → α} {Y : Ω' → β}
    (hX : Measurable X) (hY : Measurable Y) (hi : IndepFun X Y Q)
    (hg : MeasurePreserving g P Q) :
    IndepFun (X ∘ g) (Y ∘ g) P := by
  rw [indepFun_iff_measure_inter_preimage_eq_mul] at hi ⊢
  intro s t hs ht
  rw [Set.preimage_comp, Set.preimage_comp, ← Set.preimage_inter,
    hg.measure_preimage ((hX hs).inter (hY ht)).nullMeasurableSet,
    hg.measure_preimage (hX hs).nullMeasurableSet,
    hg.measure_preimage (hY ht).nullMeasurableSet, hi s t hs ht]

private lemma iIndepFun_comp_measurePreserving {Ω Ω' ι : Type*} {β : ι → Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] [∀ i, MeasurableSpace (β i)]
    {P : Measure Ω} {Q : Measure Ω'} {g : Ω → Ω'} {f : ∀ i, Ω' → β i}
    (hf : ∀ i, Measurable (f i)) (hi : iIndepFun f Q) (hg : MeasurePreserving g P Q) :
    iIndepFun (fun i ω ↦ f i (g ω)) P := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul] at hi ⊢
  intro S sets hsets
  have hpre : (⋂ i ∈ S, (fun ω ↦ f i (g ω)) ⁻¹' sets i) =
      g ⁻¹' (⋂ i ∈ S, f i ⁻¹' sets i) := by
    ext ω
    simp
  have hmeas_inter : MeasurableSet (⋂ i ∈ S, f i ⁻¹' sets i) :=
    S.measurableSet_biInter fun i hiS ↦ (hf i) (hsets i hiS)
  rw [hpre, hg.measure_preimage hmeas_inter.nullMeasurableSet, hi S hsets]
  refine Finset.prod_congr rfl fun i hiS ↦ ?_
  rw [show ((fun ω ↦ f i (g ω)) ⁻¹' sets i) = g ⁻¹' (f i ⁻¹' sets i) from rfl,
    hg.measure_preimage ((hf i) (hsets i hiS)).nullMeasurableSet]

private def splitProdMap (l' : ℝ≥0) : (ℕ × (ℕ → ℝ)) × (Fin 4 → ℝ) → ℝ :=
  fun z ↦ if z.1.1 = 0 then z.2 3
    else -2 * ∑ j ∈ Finset.range (z.1.1 - 1), Real.log (z.1.2 j) +
      (z.2 0) ^ 2 + (z.2 1 + Real.sqrt (l' : ℝ)) ^ 2 + z.2 2

private lemma measurable_neg_two_mul_sum_log_sub :
    Measurable (fun p : ℕ × (ℕ → ℝ) ↦ -2 * ∑ j ∈ Finset.range (p.1 - 1), Real.log (p.2 j)) :=
  measurable_neg_two_mul_sum_log.comp
    (Measurable.prodMk (measurable_fst.sub_const 1) measurable_snd)

private lemma measurable_splitProdMap (l' : ℝ≥0) : Measurable (splitProdMap l') := by
  have hcond : MeasurableSet {z : (ℕ × (ℕ → ℝ)) × (Fin 4 → ℝ) | z.1.1 = 0} :=
    (measurable_fst.comp measurable_fst) (measurableSet_singleton 0)
  have h0 : Measurable (fun z : (ℕ × (ℕ → ℝ)) × (Fin 4 → ℝ) ↦ (z.2 0) ^ 2) := by fun_prop
  have h1 : Measurable (fun z : (ℕ × (ℕ → ℝ)) × (Fin 4 → ℝ) ↦
      (z.2 1 + Real.sqrt (l' : ℝ)) ^ 2) := by fun_prop
  have h2 : Measurable (fun z : (ℕ × (ℕ → ℝ)) × (Fin 4 → ℝ) ↦ z.2 2) := by fun_prop
  exact Measurable.ite hcond ((measurable_pi_apply 3).comp measurable_snd)
    ((((measurable_neg_two_mul_sum_log_sub.comp measurable_fst).add h0).add h1).add h2)

private def splitTailMeasure (δ : ℝ) (l' : ℝ≥0) : Fin 4 → Measure ℝ :=
  ![gaussianReal 0 1, gaussianReal 0 1,
    chiSquaredMeasure δ, noncentralChiSquaredMeasure δ l']

private lemma isProbabilityMeasure_splitTailMeasure {δ : ℝ} (hδ : 0 ≤ δ) (l' : ℝ≥0) (i : Fin 4) :
    IsProbabilityMeasure (splitTailMeasure δ l' i) := by
  let _ := isProbabilityMeasure_chiSquaredMeasure hδ
  let _ := isProbabilityMeasure_noncentralChiSquaredMeasure hδ l'
  fin_cases i <;> dsimp [splitTailMeasure] <;> infer_instance

private lemma hasLaw_splitTail {δ : ℝ} (hδ : 0 ≤ δ) (l' : ℝ≥0) :
    HasLaw (fun v : Fin 4 → ℝ ↦ v 0 ^ 2 + ((v 1 + Real.sqrt (l' : ℝ)) ^ 2 + v 2))
      (chiSquaredMeasure 1 ∗ noncentralChiSquaredMeasure 1 l' ∗ chiSquaredMeasure δ)
      (Measure.pi (splitTailMeasure δ l')) := by
  let _ := isProbabilityMeasure_chiSquaredMeasure hδ
  let _ := isProbabilityMeasure_chiSquaredMeasure (by norm_num : (0 : ℝ) ≤ 1)
  let _ := isProbabilityMeasure_noncentralChiSquaredMeasure (by norm_num : (0 : ℝ) ≤ 1) l'
  have hμV := isProbabilityMeasure_splitTailMeasure hδ l'
  let πV : Measure (Fin 4 → ℝ) := Measure.pi (splitTailMeasure δ l')
  let _ : IsProbabilityMeasure πV := Measure.pi.instIsProbabilityMeasure _
  -- Step 1: Marginal laws of `v 0 ^ 2` and `(v 1 + √l') ^ 2`
  have hind_v : iIndepFun (fun (i : Fin 4) (v : Fin 4 → ℝ) ↦ v i) πV :=
    iIndepFun_pi (fun _ ↦ aemeasurable_id)
  have hlaw_v : ∀ i : Fin 4, HasLaw (fun v : Fin 4 → ℝ ↦ v i) (splitTailMeasure δ l' i) πV :=
    fun i ↦ (measurePreserving_eval (splitTailMeasure δ l') i).hasLaw
  have hV1 : HasLaw (fun v : Fin 4 → ℝ ↦ v 0 ^ 2) (chiSquaredMeasure 1) πV :=
    (HasLaw.mk (by fun_prop) gaussianReal_map_sq).fun_comp (hlaw_v 0)
  have hV2 : HasLaw (fun v : Fin 4 → ℝ ↦ (v 1 + Real.sqrt (l' : ℝ)) ^ 2)
      (noncentralChiSquaredMeasure 1 l') πV := by
    have hsq : (gaussianReal (0 : ℝ) 1).map (fun x : ℝ ↦ (x + Real.sqrt (l' : ℝ)) ^ 2) =
        noncentralChiSquaredMeasure 1 l' := by
      have hcomp : (fun x : ℝ ↦ (x + Real.sqrt (l' : ℝ)) ^ 2) =
          (fun x : ℝ ↦ x ^ 2) ∘ (fun x : ℝ ↦ x + Real.sqrt (l' : ℝ)) := rfl
      rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop),
        gaussianReal_map_add_const, zero_add, gaussianReal_map_sq_noncentral]
      congr 1
      apply NNReal.coe_injective
      simp [Real.sq_sqrt l'.coe_nonneg]
    exact (HasLaw.mk (by fun_prop) hsq).fun_comp (hlaw_v 1)
  -- Step 2: Combine independent summands via convolution
  have hind_12 : IndepFun (fun v : Fin 4 → ℝ ↦ (v 1 + Real.sqrt (l' : ℝ)) ^ 2)
      (fun v : Fin 4 → ℝ ↦ v 2) πV :=
    (hind_v.indepFun (by decide : (1 : Fin 4) ≠ 2)).comp
      (φ := fun x : ℝ ↦ (x + Real.sqrt (l' : ℝ)) ^ 2) (ψ := id) (by fun_prop) measurable_id
  have h12 : HasLaw (fun v : Fin 4 → ℝ ↦ (v 1 + Real.sqrt (l' : ℝ)) ^ 2 + v 2)
      (noncentralChiSquaredMeasure 1 l' ∗ chiSquaredMeasure δ) πV :=
    hind_12.hasLaw_add hV2 (hlaw_v 2)
  have hind_0_12 : IndepFun (fun v : Fin 4 → ℝ ↦ v 0 ^ 2)
      (fun v : Fin 4 → ℝ ↦ (v 1 + Real.sqrt (l' : ℝ)) ^ 2 + v 2) πV := by
    have h12' : (fun v : Fin 4 → ℝ ↦ (v 1 + Real.sqrt (l' : ℝ)) ^ 2 + v 2) =
        (fun p : ℝ × ℝ ↦ (p.1 + Real.sqrt (l' : ℝ)) ^ 2 + p.2) ∘
          (fun v : Fin 4 → ℝ ↦ (v 1, v 2)) := rfl
    rw [h12']
    exact (hind_v.indepFun_prodMk (fun i ↦ measurable_pi_apply i) 1 2 0
      (by decide) (by decide)).symm.comp
      (φ := fun x : ℝ ↦ x ^ 2)
      (ψ := fun p : ℝ × ℝ ↦ (p.1 + Real.sqrt (l' : ℝ)) ^ 2 + p.2)
      (by fun_prop) (by fun_prop)
  exact hind_0_12.hasLaw_add hV1 h12

private lemma map_splitProdMap {δ : ℝ} (hδ : 0 ≤ δ) (r l' : ℝ≥0) :
    (((poissonMeasure r).prod (Measure.infinitePi fun _ : ℕ ↦ uniformMeasure 0 1)).prod
        (Measure.pi (splitTailMeasure δ l'))).map
        (splitProdMap l') =
      noncentralChiSquaredMeasure δ (2 * r + l') := by
  let _ := isProbabilityMeasure_chiSquaredMeasure hδ
  let _ := isProbabilityMeasure_noncentralChiSquaredMeasure hδ l'
  let _ := isProbabilityMeasure_chiSquaredMeasure (by norm_num : (0 : ℝ) ≤ 1)
  let _ := isProbabilityMeasure_noncentralChiSquaredMeasure (by norm_num : (0 : ℝ) ≤ 1) l'
  have hμV := isProbabilityMeasure_splitTailMeasure hδ l'
  let πU : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ uniformMeasure 0 1
  let πV : Measure (Fin 4 → ℝ) := Measure.pi (splitTailMeasure δ l')
  let _ : IsProbabilityMeasure πV := Measure.pi.instIsProbabilityMeasure _
  -- Step 1: Reassociate the product space and disintegrate over the Poisson coordinate `k`
  let F : ℕ × ((ℕ → ℝ) × (Fin 4 → ℝ)) → ℝ :=
    fun z ↦ if z.1 = 0 then z.2.2 3
      else -2 * ∑ j ∈ Finset.range (z.1 - 1), Real.log (z.2.1 j) +
        (z.2.2 0) ^ 2 + (z.2.2 1 + Real.sqrt (l' : ℝ)) ^ 2 + z.2.2 2
  have hF_meas : Measurable F :=
    (measurable_splitProdMap l').comp MeasurableEquiv.prodAssoc.symm.measurable
  have hassoc :
      (((poissonMeasure r).prod πU).prod πV).map (splitProdMap l') =
        ((poissonMeasure r).prod (πU.prod πV)).map F := by
    have hmp := measurePreserving_prodAssoc (poissonMeasure r) πU πV
    rw [← hmp.map_eq, Measure.map_map hF_meas hmp.measurable]
    rfl
  have hbind :
      ((poissonMeasure r).prod (πU.prod πV)).map F =
        (poissonMeasure r).bind (fun k ↦ (πU.prod πV).map (fun e ↦ F (k, e))) := by
    rw [Measure.prod_eq_of_sfinite,
      Measure.map_bind Measurable.map_prodMk_left.aemeasurable hF_meas.aemeasurable]
    congr 1
    funext k
    exact Measure.map_map hF_meas measurable_prodMk_left
  rw [hassoc, hbind, noncentralChiSquaredMeasure_split_eq hδ r (2 * r + l') l' rfl]
  -- Step 2: Match conditional pushforwards for `k = 0` and `k ≥ 1`
  refine Measure.bind_congr_right (ae_of_all _ fun k ↦ ?_)
  dsimp only
  rcases eq_or_ne k 0 with rfl | hk
  · have hzero : (fun e : (ℕ → ℝ) × (Fin 4 → ℝ) ↦ F (0, e)) =
        (fun v : Fin 4 → ℝ ↦ v 3) ∘ Prod.snd := rfl
    rw [ite_eq_left rfl, hzero, ← Measure.map_map (measurable_pi_apply 3) measurable_snd,
      Measure.map_snd_prod, measure_univ, one_smul]
    exact (measurePreserving_eval (splitTailMeasure δ l') (3 : Fin 4)).map_eq
  · rw [ite_eq_right hk]
    have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk
    have hk_ge : (0 : ℝ) ≤ 2 * ((k : ℝ) - 1) := by
      have hk_r : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
      linarith
    let _ := isProbabilityMeasure_chiSquaredMeasure hk_ge
    let Q : Measure ((ℕ → ℝ) × (Fin 4 → ℝ)) := πU.prod πV
    have hmX : Measurable (fun u : ℕ → ℝ ↦ -2 * ∑ j ∈ Finset.range (k - 1), Real.log (u j)) :=
      measurable_neg_two_mul_sum_log.comp (measurable_const.prodMk measurable_id)
    have hX0 : HasLaw (fun e : (ℕ → ℝ) × (Fin 4 → ℝ) ↦
        -2 * ∑ j ∈ Finset.range (k - 1), Real.log (e.1 j))
        (chiSquaredMeasure (2 * ((k : ℝ) - 1))) Q := by
      have hdeg : (2 : ℝ) * ((k - 1 : ℕ) : ℝ) = 2 * ((k : ℝ) - 1) := by
        simp only [Nat.cast_sub hk1, Nat.cast_one]
      have hmap : HasLaw (fun u : ℕ → ℝ ↦ -2 * ∑ j ∈ Finset.range (k - 1), Real.log (u j))
          (chiSquaredMeasure (2 * ((k : ℝ) - 1))) πU :=
        ⟨hmX.aemeasurable, hdeg ▸ map_neg_two_mul_sum_log_infinitePi_uniformMeasure (k - 1)⟩
      exact hmap.fun_comp measurePreserving_fst.hasLaw
    have h012_Q : HasLaw
        (fun e : (ℕ → ℝ) × (Fin 4 → ℝ) ↦
          e.2 0 ^ 2 + ((e.2 1 + Real.sqrt (l' : ℝ)) ^ 2 + e.2 2))
        (chiSquaredMeasure 1 ∗ noncentralChiSquaredMeasure 1 l' ∗ chiSquaredMeasure δ) Q :=
      (hasLaw_splitTail hδ l').fun_comp measurePreserving_snd.hasLaw
    have hind_all : IndepFun
        (fun e : (ℕ → ℝ) × (Fin 4 → ℝ) ↦ -2 * ∑ j ∈ Finset.range (k - 1), Real.log (e.1 j))
        (fun e : (ℕ → ℝ) × (Fin 4 → ℝ) ↦
          e.2 0 ^ 2 + ((e.2 1 + Real.sqrt (l' : ℝ)) ^ 2 + e.2 2)) Q :=
      (indepFun_prod measurable_id measurable_id).comp
        (φ := fun u : ℕ → ℝ ↦ -2 * ∑ j ∈ Finset.range (k - 1), Real.log (u j))
        (ψ := fun v : Fin 4 → ℝ ↦ v 0 ^ 2 + ((v 1 + Real.sqrt (l' : ℝ)) ^ 2 + v 2))
        hmX (by fun_prop)
    have hsum_all := hind_all.hasLaw_add hX0 h012_Q
    have hfun_F : (fun e : (ℕ → ℝ) × (Fin 4 → ℝ) ↦ F (k, e)) =
        (fun e : (ℕ → ℝ) × (Fin 4 → ℝ) ↦
          -2 * ∑ j ∈ Finset.range (k - 1), Real.log (e.1 j) +
            (e.2 0 ^ 2 + ((e.2 1 + Real.sqrt (l' : ℝ)) ^ 2 + e.2 2))) := by
      ext ⟨u, v⟩
      simp only [F, ite_eq_right hk]
      ring
    rw [hfun_F]
    exact hsum_all.map_eq

/-- **Random-variable large-noncentrality split (`2 * r + l' = l`)**: for `0 ≤ δ` and
`r l l' : ℝ≥0` with `2 * r + l' = l`, given mutually independent `Nbar ~ poissonMeasure r`, an
i.i.d. sequence `U : ℕ → Ω → ℝ` (`uniformMeasure 0 1`), standard Gaussians
`V₁ V₂ ~ gaussianReal 0 1`, `Z ~ chiSquaredMeasure δ`, and `W₀ ~ noncentralChiSquaredMeasure δ l'`,
the piecewise variable
`if Nbar ω = 0 then W₀ ω else -2 * ∑ j ∈ Finset.range (Nbar ω - 1), Real.log (U j ω) +
(V₁ ω) ^ 2 + (V₂ ω + Real.sqrt (l' : ℝ)) ^ 2 + Z ω` has exact law
`noncentralChiSquaredMeasure δ l`. -/
public theorem hasLaw_noncentralChiSquared_split {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {δ : ℝ} (hδ : 0 ≤ δ) {r l l' : ℝ≥0} (hl : 2 * r + l' = l)
    {Nbar : Ω → ℕ} {U : ℕ → Ω → ℝ} {V₁ V₂ Z W₀ : Ω → ℝ}
    (hNbar : HasLaw Nbar (poissonMeasure r) P)
    (hindepU : iIndepFun U P)
    (hU : ∀ j, HasLaw (U j) (uniformMeasure 0 1) P)
    (hV₁ : HasLaw V₁ (gaussianReal 0 1) P)
    (hV₂ : HasLaw V₂ (gaussianReal 0 1) P)
    (hZ : HasLaw Z (chiSquaredMeasure δ) P)
    (hW₀ : HasLaw W₀ (noncentralChiSquaredMeasure δ l') P)
    (hNbarU : IndepFun Nbar (fun ω j ↦ U j ω) P)
    (hindepRest : iIndepFun ![V₁, V₂, Z, W₀] P)
    (hIndep : IndepFun (fun ω ↦ (Nbar ω, fun j ↦ U j ω))
      (fun ω ↦ (V₁ ω, V₂ ω, Z ω, W₀ ω)) P) :
    HasLaw (fun ω ↦ if Nbar ω = 0 then W₀ ω
        else -2 * ∑ j ∈ Finset.range (Nbar ω - 1), Real.log (U j ω) +
          (V₁ ω) ^ 2 + (V₂ ω + Real.sqrt (l' : ℝ)) ^ 2 + Z ω)
      (noncentralChiSquaredMeasure δ l) P := by
  let _ : IsProbabilityMeasure P := hindepU.isProbabilityMeasure
  -- Step 1: Joint law of `(Nbar, U)` and the 4-coordinate vector `tailVec`
  have hseq : AEMeasurable (fun ω j ↦ U j ω) P :=
    aemeasurable_pi_iff.2 fun j ↦ (hU j).aemeasurable
  have hpair1 := hNbarU.hasLaw_prod hNbar (hindepU.hasLaw_infinitePi hU hseq)
  let tailVec : Ω → Fin 4 → ℝ := fun ω i ↦ ![V₁, V₂, Z, W₀] i ω
  have htail_law_i : ∀ i : Fin 4, HasLaw (fun ω ↦ tailVec ω i) (splitTailMeasure δ l' i) P :=
    fun i ↦ by
      fin_cases i
      exacts [hV₁, hV₂, hZ, hW₀]
  have htail_ae : ∀ i : Fin 4, AEMeasurable (fun ω ↦ tailVec ω i) P :=
    fun i ↦ (htail_law_i i).aemeasurable
  have htail_map : P.map tailVec = Measure.pi (splitTailMeasure δ l') := by
    rw [hindepRest.map_fun_eq_pi_map htail_ae]
    congr 1
    ext i : 1
    exact (htail_law_i i).map_eq
  have htail_law : HasLaw tailVec (Measure.pi (splitTailMeasure δ l')) P :=
    ⟨aemeasurable_pi_iff.2 htail_ae, htail_map⟩
  -- Step 2: Combine `(Nbar, U)` and `tailVec` and push forward along `splitProdMap l'`
  have hIndep_vec : IndepFun (fun ω ↦ (Nbar ω, fun j ↦ U j ω)) tailVec P := by
    have hvec_eq : tailVec =
        (fun q : ℝ × ℝ × ℝ × ℝ ↦ ![q.1, q.2.1, q.2.2.1, q.2.2.2]) ∘
          (fun ω ↦ (V₁ ω, V₂ ω, Z ω, W₀ ω)) := by
      ext ω i
      fin_cases i <;> rfl
    have hm_vec : Measurable (fun q : ℝ × ℝ × ℝ × ℝ ↦ ![q.1, q.2.1, q.2.2.1, q.2.2.2]) :=
      Measurable.of_eval fun i ↦ by fin_cases i <;> fun_prop
    rw [hvec_eq]
    exact hIndep.comp measurable_id hm_vec
  have hjoint := hIndep_vec.hasLaw_prod hpair1 htail_law
  have hmain : HasLaw (splitProdMap l') (noncentralChiSquaredMeasure δ (2 * r + l'))
      (((poissonMeasure r).prod (Measure.infinitePi fun _ : ℕ ↦ uniformMeasure 0 1)).prod
        (Measure.pi (splitTailMeasure δ l'))) :=
    ⟨(measurable_splitProdMap l').aemeasurable, map_splitProdMap hδ r l'⟩
  have hcomp_eq :
      (fun ω ↦ splitProdMap l' ((Nbar ω, fun j ↦ U j ω), tailVec ω)) =
        fun ω ↦ if Nbar ω = 0 then W₀ ω
          else -2 * ∑ j ∈ Finset.range (Nbar ω - 1), Real.log (U j ω) +
            (V₁ ω) ^ 2 + (V₂ ω + Real.sqrt (l' : ℝ)) ^ 2 + Z ω := by
    ext ω
    simp [splitProdMap, tailVec]
  have hres := hmain.fun_comp hjoint
  rw [hcomp_eq, hl] at hres
  exact hres

end LargeNoncentralitySplitRV

/-! ### 4. Domain Sharpness and Non-Vacuity Witnesses -/

section Witnesses

/-- **Domain sharpness for central chi-square quantile inversion**: at `δ = -1 < 0`,
`chiSquaredMeasure (-1) = 0`, whereas `(uniformMeasure 0 1).map (chiSquaredMeasure (-1)).quantile
= Measure.dirac 0 ≠ 0`. -/
public theorem exists_neg_degree_quantile_map_ne_chiSquaredMeasure :
    ∃ δ : ℝ, δ < 0 ∧
      (uniformMeasure 0 1).map (chiSquaredMeasure δ).quantile ≠ chiSquaredMeasure δ := by
  refine ⟨-1, by norm_num, ?_⟩
  have hq : (chiSquaredMeasure (-1)).quantile = fun _ ↦ 0 := by
    ext u
    rw [chiSquaredMeasure_of_neg (by norm_num), Measure.quantile_zero]
  rw [hq, Measure.map_const, measure_univ, one_smul, chiSquaredMeasure_of_neg (by norm_num)]
  intro h
  have h1 : (Measure.dirac (0 : ℝ)) univ = (0 : Measure ℝ) univ := congrArg (fun μ ↦ μ univ) h
  simp at h1

/-- **Independence sharpness for logarithmic chi-square sums**: if `U j = id` for all `j : ℕ`
on `(ℝ, uniformMeasure 0 1)`, each `U j` has law `uniformMeasure 0 1`, yet
`-2 * ∑ j ∈ Finset.range 2, Real.log (U j u) = -4 * Real.log u` has law `expMeasure (1 / 4)` with
variance `16 ≠ 8 = Var[id; chiSquaredMeasure 4]`. -/
public theorem exists_dependent_uniform_neg_two_mul_sum_log_ne :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (U : ℕ → Ω → ℝ),
      IsProbabilityMeasure P ∧ (∀ j, HasLaw (U j) (uniformMeasure 0 1) P) ∧
        P.map (fun ω ↦ -2 * ∑ j ∈ Finset.range 2, Real.log (U j ω)) ≠
          chiSquaredMeasure (2 * (2 : ℕ)) := by
  refine ⟨ℝ, inferInstance, uniformMeasure 0 1, fun _ ↦ id,
    isProbabilityMeasure_uniformMeasure_zero_one, fun _ ↦ HasLaw.id, ?_⟩
  have hfun : (fun ω : ℝ ↦ -2 * ∑ j ∈ Finset.range 2, Real.log ((fun _ : ℕ ↦ (id : ℝ → ℝ)) j ω)) =
      fun u : ℝ ↦ -Real.log u / (1 / 4) := by
    ext u
    simp only [id_eq, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    ring
  rw [hfun, map_neg_log_div_uniformMeasure (by norm_num)]
  intro heq
  have hvar := congrArg (fun μ : Measure ℝ ↦ Var[id; μ]) heq
  have hv1 : Var[id; expMeasure (1 / 4)] = 16 := by
    rw [variance_id_expMeasure (by norm_num)]
    norm_num
  have hv2 : Var[id; chiSquaredMeasure (2 * (2 : ℕ))] = 8 := by
    rw [variance_id_chiSquaredMeasure (by norm_num)]
    norm_num
  rw [hv1, hv2] at hvar
  norm_num at hvar

/-- **Non-vacuity witness for the large-noncentrality split**: at `δ = 2`, `r = 5`, `l = 15`,
`l' = 5` (`2 * 5 + 5 = 15`), the canonical product space realizes
`hasLaw_noncentralChiSquared_split` and
`noncentralChiSquaredIteratedLaw 2 5 15 = noncentralChiSquaredMeasure 2 15` with `1` split step
and remainder `5 ≤ 10`. -/
public theorem exists_noncentralChiSquared_split_realization :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (Nbar : Ω → ℕ) (U : ℕ → Ω → ℝ) (V₁ V₂ Z W₀ : Ω → ℝ),
      IsProbabilityMeasure P ∧
      HasLaw Nbar (poissonMeasure 5) P ∧
      iIndepFun U P ∧
      (∀ j, HasLaw (U j) (uniformMeasure 0 1) P) ∧
      HasLaw V₁ (gaussianReal 0 1) P ∧
      HasLaw V₂ (gaussianReal 0 1) P ∧
      HasLaw Z (chiSquaredMeasure 2) P ∧
      HasLaw W₀ (noncentralChiSquaredMeasure 2 5) P ∧
      IndepFun Nbar (fun ω j ↦ U j ω) P ∧
      iIndepFun ![V₁, V₂, Z, W₀] P ∧
      IndepFun (fun ω ↦ (Nbar ω, fun j ↦ U j ω)) (fun ω ↦ (V₁ ω, V₂ ω, Z ω, W₀ ω)) P ∧
      HasLaw (fun ω ↦ if Nbar ω = 0 then W₀ ω
          else -2 * ∑ j ∈ Finset.range (Nbar ω - 1), Real.log (U j ω) +
            (V₁ ω) ^ 2 + (V₂ ω + Real.sqrt (5 : ℝ)) ^ 2 + Z ω)
        (noncentralChiSquaredMeasure 2 15) P ∧
      noncentralChiSquaredIteratedLaw 2 5 15 = noncentralChiSquaredMeasure 2 15 := by
  have hμV := isProbabilityMeasure_splitTailMeasure (by norm_num : (0 : ℝ) ≤ 2) 5
  let πU : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ uniformMeasure 0 1
  let πV : Measure (Fin 4 → ℝ) := Measure.pi (splitTailMeasure 2 5)
  let _ : IsProbabilityMeasure πV := Measure.pi.instIsProbabilityMeasure _
  let Ω := (ℕ × (ℕ → ℝ)) × (Fin 4 → ℝ)
  let P : Measure Ω := ((poissonMeasure 5).prod πU).prod πV
  let Nbar : Ω → ℕ := fun ω ↦ ω.1.1
  let U : ℕ → Ω → ℝ := fun j ω ↦ ω.1.2 j
  let V : Fin 4 → Ω → ℝ := fun i ω ↦ ω.2 i
  -- Step 1: Marginal laws and mutual independence on the canonical product space
  have hNbar : HasLaw Nbar (poissonMeasure 5) P :=
    measurePreserving_fst.hasLaw.fun_comp measurePreserving_fst.hasLaw
  have hindepU : iIndepFun U P :=
    iIndepFun_comp_measurePreserving (fun j ↦ measurable_pi_apply j)
      (iIndepFun_infinitePi fun _ ↦ measurable_id)
      (measurePreserving_snd.comp measurePreserving_fst)
  have hU : ∀ j, HasLaw (U j) (uniformMeasure 0 1) P := fun j ↦
    (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ uniformMeasure 0 1) j).hasLaw.fun_comp
      (measurePreserving_snd.comp measurePreserving_fst).hasLaw
  have hV : ∀ i : Fin 4, HasLaw (V i) (splitTailMeasure 2 5 i) P := fun i ↦
    (measurePreserving_eval (splitTailMeasure 2 5) i).hasLaw.fun_comp measurePreserving_snd.hasLaw
  have hNbarU : IndepFun Nbar (fun ω j ↦ U j ω) P :=
    indepFun_comp_measurePreserving measurable_fst measurable_snd
      (indepFun_prod measurable_id measurable_id) measurePreserving_fst
  have hindepRest : iIndepFun ![V 0, V 1, V 2, V 3] P := by
    have hcomp : ![V 0, V 1, V 2, V 3] = fun i ω ↦ (fun v : Fin 4 → ℝ ↦ v i) (ω.2) := by
      ext i ω
      fin_cases i <;> rfl
    rw [hcomp]
    exact iIndepFun_comp_measurePreserving (fun i ↦ measurable_pi_apply i)
      (iIndepFun_pi fun _ ↦ aemeasurable_id) measurePreserving_snd
  have hIndep : IndepFun (fun ω ↦ (Nbar ω, fun j ↦ U j ω))
      (fun ω ↦ (V 0 ω, V 1 ω, V 2 ω, V 3 ω)) P :=
    (indepFun_prod measurable_id measurable_id).comp
      (φ := id) (ψ := fun v : Fin 4 → ℝ ↦ (v 0, v 1, v 2, v 3))
      measurable_id (by fun_prop)
  -- Step 2: Apply `hasLaw_noncentralChiSquared_split` at `δ = 2`, `r = 5`, `l = 15`, `l' = 5`
  have hsplit := hasLaw_noncentralChiSquared_split (by norm_num : (0 : ℝ) ≤ 2)
    (by norm_num : 2 * (5 : ℝ≥0) + 5 = 15) hNbar hindepU hU (hV 0) (hV 1) (hV 2) (hV 3)
    hNbarU hindepRest hIndep
  refine ⟨Ω, inferInstance, P, Nbar, U, V 0, V 1, V 2, V 3, inferInstance,
    hNbar, hindepU, hU, hV 0, hV 1, hV 2, hV 3, hNbarU, hindepRest, hIndep, ?_,
    noncentralChiSquaredIteratedLaw_eq (by norm_num) 5 15⟩
  simpa using hsplit

end Witnesses

end PaperLib.ProbabilityTheory

end
