/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Statistics.ExponentialFamily.AlphaMaximization
public import PaperLib.Statistics.ExponentialFamily.SingleParameter

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Basic.Real.ConjExponents
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Exponential-Family Slice Reductions and Full-Domain Log-Partition Convexity

This module develops one-dimensional identifications, directional slice reductions on arbitrary
real inner product spaces, and full-domain convexity via Hölder's inequality for canonical
exponential families (`PaperLib.Statistics.ExponentialFamily.AlphaMaximization` and
`PaperLib.Statistics.ExponentialFamily.SingleParameter`) under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **One-dimensional equivalence**: identifying `euclidExpIntegrand`, `euclidPartitionFn`,
   `euclidLogPartition`, `euclidNatDomain`, `euclidExpPDF`, `euclidExpMean`, `euclidExpCovOp`,
   and `IsNonDegenerateExpFamily` at `E = ℝ`, `S = id` with their single-parameter (`Fin 1`)
   counterparts.
2. **Directional-slice reductions**: defining `sliceStat` and `sliceBaseMeasure` on arbitrary real
   inner product spaces `E`, reducing partition functions, log-partition functions, natural
   parameter domains, directional means (without finite-dimensionality), and directional variances
   along rays `θ • u` to single-parameter exponential families.
3. **Full-domain convexity via Hölder's inequality**: proving `euclidPartitionFn_rpow_le`,
   `convex_euclidNatDomain_of_holder`, `euclidLogPartition_convexOn_domain` (without
   `[FiniteDimensional ℝ E]`), `spefPartitionFn_rpow_le`, and `spefLogPartition_convex_domain` on
   the full natural parameter domain (including boundary points), witnessed by
   `invSq_spefNaturalDomain_not_isOpen_and_convex`.

## Main definitions

* `PaperLib.Statistics.ExponentialFamily.sliceStat`: directional scalar sufficient statistic
  `y ↦ ⟪u, S y⟫`.
* `PaperLib.Statistics.ExponentialFamily.sliceBaseMeasure`: pushforward slice base measure
  `(ν.withDensity (fun y ↦ ENNReal.ofReal (h y))).map (sliceStat S u)` on `ℝ`.

## Main results

* `PaperLib.Statistics.ExponentialFamily.euclidExpIntegrand_oneDim_eq`,
  `PaperLib.Statistics.ExponentialFamily.euclidPartitionFn_oneDim_eq_spefPartitionFn`,
  `PaperLib.Statistics.ExponentialFamily.euclidLogPartition_oneDim_eq_spefLogPartition`,
  `PaperLib.Statistics.ExponentialFamily.mem_euclidNatDomain_oneDim_iff`,
  `PaperLib.Statistics.ExponentialFamily.euclidNatDomain_oneDim_eq_spefNaturalDomain`,
  `PaperLib.Statistics.ExponentialFamily.euclidExpPDF_oneDim_eq`,
  `PaperLib.Statistics.ExponentialFamily.euclidExpMean_oneDim_eq_spefMean`,
  `PaperLib.Statistics.ExponentialFamily.euclidExpCovOp_oneDim_apply`,
  `PaperLib.Statistics.ExponentialFamily.euclidExpCovOp_oneDim_eq_spefVar`,
  `PaperLib.Statistics.ExponentialFamily.isNonDegenerateExpFamily_oneDim_implies_isMinimalSPEF`.
* `PaperLib.Statistics.ExponentialFamily.sliceStat_def`,
  `PaperLib.Statistics.ExponentialFamily.sliceStat_apply`,
  `PaperLib.Statistics.ExponentialFamily.measurable_sliceStat`,
  `PaperLib.Statistics.ExponentialFamily.sliceBaseMeasure_def`,
  `PaperLib.Statistics.ExponentialFamily.euclidPartitionFn_smul_eq_spefPartitionFn`,
  `PaperLib.Statistics.ExponentialFamily.euclidLogPartition_smul_eq_spefLogPartition`,
  `PaperLib.Statistics.ExponentialFamily.mem_euclidNatDomain_smul_iff_mem_spefNaturalDomain`,
  `PaperLib.Statistics.ExponentialFamily.euclidPartitionFn_sliceCarrier_smul_eq_spefPartitionFn`,
  `PaperLib.Statistics.ExponentialFamily.euclidLogPartition_sliceCarrier_smul_eq_spefLogPartition`,
  `PaperLib.Statistics.ExponentialFamily.mem_euclidNatDomain_sliceCarrier_smul_iff`,
  `PaperLib.Statistics.ExponentialFamily.inner_euclidExpMean_smul_eq_spefMean`,
  `PaperLib.Statistics.ExponentialFamily.inner_euclidExpMean_smul_eq_spefMean_of_mem_interior`,
  `PaperLib.Statistics.ExponentialFamily.inner_euclidExpCovOp_smul_eq_spefVar`.
* `PaperLib.Statistics.ExponentialFamily.euclidPartitionFn_rpow_le`,
  `PaperLib.Statistics.ExponentialFamily.convex_euclidNatDomain_of_holder`,
  `PaperLib.Statistics.ExponentialFamily.euclidLogPartition_convexOn_domain`,
  `PaperLib.Statistics.ExponentialFamily.convex_euclidNatDomain_of_measurable`,
  `PaperLib.Statistics.ExponentialFamily.euclidLogPartition_convexOn_domain_of_measurable`,
  `PaperLib.Statistics.ExponentialFamily.spefPartitionFn_rpow_le`,
  `PaperLib.Statistics.ExponentialFamily.spefLogPartition_convex_domain`,
  `PaperLib.Statistics.ExponentialFamily.invSq_spefNaturalDomain_not_isOpen_and_convex`.

## References

* L. D. Brown, *Fundamentals of Statistical Exponential Families with Applications in Statistical
  Decision Theory*, IMS Lecture Notes—Monograph Series **9**, Institute of Mathematical Statistics,
  1986, doi:10.1214/lnms/1215466757.
* M. J. Wainwright and M. I. Jordan, *Graphical Models, Exponential Families, and Variational
  Inference*, Found. Trends Mach. Learn. **1** (2008), 1–305, doi:10.1561/2200000001.

## Tags

exponential family, log-partition function, Holder inequality, convexity, directional slice
-/

public section

open MeasureTheory Filter Metric Set ProbabilityTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal

namespace PaperLib.Statistics.ExponentialFamily

/-! ### 1. One-Dimensional Equivalence (`AlphaMaximization` ↔ `SingleParameter`) -/

section OneDimEquivalence

/-- Pointwise equality of the unnormalized 1D exponential-family integrand between the
coordinate-free Euclidean formulation and the `Fin 1` single-parameter formulation. -/
theorem euclidExpIntegrand_oneDim_eq (a : ℝ → ℝ) (θ x : ℝ) :
    euclidExpIntegrand a (id : ℝ → ℝ) θ x =
      expFamilyIntegrand a spefStat (fun _ ↦ θ) x := by
  rw [euclidExpIntegrand_apply, expFamilyIntegrand_apply]
  simp only [id_eq, RCLike.inner_apply, conj_trivial, Fin.sum_univ_one, spefStat_apply, mul_comm]

/-- Equality of 1D partition functions `euclidPartitionFn ν a id θ = spefPartitionFn ν a θ`. -/
theorem euclidPartitionFn_oneDim_eq_spefPartitionFn (ν : Measure ℝ) (a : ℝ → ℝ) (θ : ℝ) :
    euclidPartitionFn ν a (id : ℝ → ℝ) θ = spefPartitionFn ν a θ := by
  rw [euclidPartitionFn_apply, spefPartitionFn_apply, partitionFn_apply]
  exact integral_congr_ae (ae_of_all _ fun x ↦ euclidExpIntegrand_oneDim_eq a θ x)

/-- Equality of 1D log-partition functions
`euclidLogPartition ν a id θ = spefLogPartition ν a θ`. -/
theorem euclidLogPartition_oneDim_eq_spefLogPartition (ν : Measure ℝ) (a : ℝ → ℝ) (θ : ℝ) :
    euclidLogPartition ν a (id : ℝ → ℝ) θ = spefLogPartition ν a θ := by
  rw [euclidLogPartition_apply, spefLogPartition_apply, logPartition_apply, ← spefPartitionFn_apply,
    euclidPartitionFn_oneDim_eq_spefPartitionFn]

/-- Membership equivalence between 1D Euclidean and SPEF natural parameter domains. -/
theorem mem_euclidNatDomain_oneDim_iff (ν : Measure ℝ) (a : ℝ → ℝ) (θ : ℝ) :
    θ ∈ euclidNatDomain ν a (id : ℝ → ℝ) ↔ θ ∈ spefNaturalDomain ν a := by
  rw [mem_euclidNatDomain_iff, mem_spefNaturalDomain_iff, mem_naturalParamDomain_iff,
    ← spefPartitionFn_apply, euclidPartitionFn_oneDim_eq_spefPartitionFn]
  have hint : Integrable (euclidExpIntegrand a (id : ℝ → ℝ) θ) ν ↔
      Integrable (expFamilyIntegrand a spefStat (fun _ ↦ θ)) ν :=
    integrable_congr (ae_of_all _ fun x ↦ euclidExpIntegrand_oneDim_eq a θ x)
  rw [hint]

/-- Set equality between 1D Euclidean and SPEF natural parameter domains. -/
theorem euclidNatDomain_oneDim_eq_spefNaturalDomain (ν : Measure ℝ) (a : ℝ → ℝ) :
    euclidNatDomain ν a (id : ℝ → ℝ) = spefNaturalDomain ν a := by
  ext θ
  exact mem_euclidNatDomain_oneDim_iff ν a θ

/-- Pointwise equality of 1D normalized exponential-family densities. -/
theorem euclidExpPDF_oneDim_eq (ν : Measure ℝ) (a : ℝ → ℝ) (θ x : ℝ) :
    euclidExpPDF ν a (id : ℝ → ℝ) θ x = expFamilyPDFReal ν a spefStat (fun _ ↦ θ) x := by
  rw [euclidExpPDF_apply, expFamilyPDFReal_apply, euclidLogPartition_oneDim_eq_spefLogPartition,
    spefLogPartition_apply]
  simp only [id_eq, RCLike.inner_apply, conj_trivial, Fin.sum_univ_one, spefStat_apply, mul_comm]

/-- Equality of 1D mean parameters `euclidExpMean ν a id θ = spefMean ν a θ`. -/
theorem euclidExpMean_oneDim_eq_spefMean (ν : Measure ℝ) {a : ℝ → ℝ} (ha_meas : Measurable a)
    (ha_nn : ∀ x, 0 ≤ a x) (θ : ℝ) :
    euclidExpMean ν a (id : ℝ → ℝ) θ = spefMean ν a θ := by
  rw [euclidExpMean_apply, spefMean_apply, expFamilyMeanParam_apply,
    integral_expFamilyMeasure_eq ha_meas ha_nn measurable_spefStat]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  simp only [id_eq, smul_eq_mul, spefStat_apply, euclidExpPDF_oneDim_eq]

/-- Auxiliary 1D covariance identity for arbitrary tangent `u : ℝ`. -/
theorem euclidExpCovOp_oneDim_apply (ν : Measure ℝ) {a : ℝ → ℝ} (ha_meas : Measurable a)
    (ha_nn : ∀ x, 0 ≤ a x) (θ u : ℝ) :
    euclidExpCovOp ν a (id : ℝ → ℝ) θ u = spefVar ν a θ * u := by
  have hdim : Module.finrank ℝ ℝ = 1 := Module.finrank_self ℝ
  let i₀ : Fin (Module.finrank ℝ ℝ) := ⟨0, by rw [hdim]; exact zero_lt_one⟩
  have hi_uniq : ∀ i : Fin (Module.finrank ℝ ℝ), i = i₀ := fun i ↦
    Fin.ext (Nat.lt_one_iff.mp (by simpa only [hdim] using i.isLt))
  let b := stdOrthonormalBasis ℝ ℝ
  have hnorm : ‖b i₀‖ = 1 := b.orthonormal.1 i₀
  have hbsq : b i₀ * b i₀ = 1 := by
    have habs : |b i₀| = 1 := by simpa only [Real.norm_eq_abs] using hnorm
    calc b i₀ * b i₀ = |b i₀| ^ 2 := by rw [sq_abs, sq]
      _ = 1 := by rw [habs, one_pow]
  rw [euclidExpCovOp_apply]
  rw [Finset.sum_eq_single i₀ (fun i _ hi ↦ absurd (hi_uniq i) hi)
    (fun hm ↦ absurd (Finset.mem_univ i₀) hm)]
  rw [Finset.sum_eq_single i₀ (fun j _ hj ↦ absurd (hi_uniq j) hj)
    (fun hm ↦ absurd (Finset.mem_univ i₀) hm)]
  rw [spefVar_apply, expFamilyCovMatrix_apply,
    integral_expFamilyMeasure_eq ha_meas ha_nn measurable_spefStat]
  simp only [smul_eq_mul, ← spefMean_apply]
  have hint_eq :
      (∫ y, euclidExpPDF ν a (id : ℝ → ℝ) θ y *
        ⟪b i₀, (id : ℝ → ℝ) y - euclidExpMean ν a (id : ℝ → ℝ) θ⟫ *
        ⟪b i₀, (id : ℝ → ℝ) y - euclidExpMean ν a (id : ℝ → ℝ) θ⟫ ∂ν) =
      ∫ x, expFamilyPDFReal ν a spefStat (fun _ ↦ θ) x *
        ((spefStat x 0 - spefMean ν a θ) * (spefStat x 0 - spefMean ν a θ)) ∂ν := by
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    simp only [id_eq, RCLike.inner_apply, conj_trivial, spefStat_apply,
      euclidExpPDF_oneDim_eq, euclidExpMean_oneDim_eq_spefMean ν ha_meas ha_nn θ]
    calc expFamilyPDFReal ν a spefStat (fun _ ↦ θ) y *
          ((y - spefMean ν a θ) * b i₀) * ((y - spefMean ν a θ) * b i₀)
        = expFamilyPDFReal ν a spefStat (fun _ ↦ θ) y *
            ((y - spefMean ν a θ) * (y - spefMean ν a θ)) * (b i₀ * b i₀) := by ring
      _ = expFamilyPDFReal ν a spefStat (fun _ ↦ θ) y *
            ((y - spefMean ν a θ) * (y - spefMean ν a θ)) := by rw [hbsq, mul_one]
  rw [hint_eq]
  simp only [RCLike.inner_apply, conj_trivial]
  calc (∫ x, expFamilyPDFReal ν a spefStat (fun _ ↦ θ) x *
          ((spefStat x 0 - spefMean ν a θ) * (spefStat x 0 - spefMean ν a θ)) ∂ν) *
        (u * stdOrthonormalBasis ℝ ℝ i₀) * stdOrthonormalBasis ℝ ℝ i₀
      = (∫ x, expFamilyPDFReal ν a spefStat (fun _ ↦ θ) x *
          ((spefStat x 0 - spefMean ν a θ) * (spefStat x 0 - spefMean ν a θ)) ∂ν) *
          u * (b i₀ * b i₀) := by ring
    _ = (∫ x, expFamilyPDFReal ν a spefStat (fun _ ↦ θ) x *
          ((spefStat x 0 - spefMean ν a θ) * (spefStat x 0 - spefMean ν a θ)) ∂ν) * u := by
      rw [hbsq, mul_one]

/-- Equality of 1D covariance operator on unit vector `1` and SPEF variance `spefVar ν a θ`. -/
theorem euclidExpCovOp_oneDim_eq_spefVar (ν : Measure ℝ) {a : ℝ → ℝ} (ha_meas : Measurable a)
    (ha_nn : ∀ x, 0 ≤ a x) (θ : ℝ) :
    euclidExpCovOp ν a (id : ℝ → ℝ) θ 1 = spefVar ν a θ := by
  simpa only [mul_one] using euclidExpCovOp_oneDim_apply ν ha_meas ha_nn θ 1

/-- Non-degeneracy of a 1D Euclidean exponential family implies minimality of the corresponding
SPEF on any parameter subset `Θ : Set ℝ`. -/
theorem isNonDegenerateExpFamily_oneDim_implies_isMinimalSPEF {ν : Measure ℝ} {a : ℝ → ℝ}
    (hnd : IsNonDegenerateExpFamily ν a (id : ℝ → ℝ)) (Θ : Set ℝ) :
    IsMinimalSPEF ν a Θ := by
  rw [isNonDegenerateExpFamily_iff] at hnd
  obtain ⟨_, ha_meas, ha_pos, _, hnondeg⟩ := hnd
  rw [isMinimalSPEF_iff, isMinimalExpFamily_iff]
  intro η _ y ⟨c, hc⟩
  rw [expFamilyMeasure_def] at hc
  have hpdf_meas : Measurable fun x ↦ ENNReal.ofReal (expFamilyPDFReal ν a spefStat η x) :=
    (measurable_expFamilyPDFReal ν ha_meas measurable_spefStat η).ennreal_ofReal
  rw [ae_withDensity_iff hpdf_meas] at hc
  have hae : ∀ᵐ x ∂ν, ⟪y 0, (id : ℝ → ℝ) x⟫ = c := by
    filter_upwards [hc] with x hx
    have hpos : 0 < expFamilyPDFReal ν a spefStat η x := by
      rw [expFamilyPDFReal_apply]
      exact mul_pos (ha_pos x) (Real.exp_pos _)
    have hsum := hx (ENNReal.ofReal_pos.mpr hpos).ne'
    simp only [Fin.sum_univ_one, spefStat_apply] at hsum
    simpa only [id_eq, RCLike.inner_apply, conj_trivial, mul_comm] using hsum
  have hy0 : y 0 = 0 := hnondeg (y 0) c hae
  ext j
  rw [Fin.eq_zero j]
  exact hy0

end OneDimEquivalence

/-! ### 2. Directional-Slice Reductions (Arbitrary Inner Product Space `E`) -/

section DirectionalSlice

variable {Y E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Directional scalar sufficient statistic `y ↦ ⟪u, S y⟫` along `u : E`. -/
def sliceStat (S : Y → E) (u : E) (y : Y) : ℝ := ⟪u, S y⟫

/-- Definitional expansion of `sliceStat`. -/
theorem sliceStat_def (S : Y → E) (u : E) :
    sliceStat S u = fun y ↦ ⟪u, S y⟫ := by rfl

/-- Pointwise evaluation of `sliceStat`. -/
@[simp, grind =]
theorem sliceStat_apply (S : Y → E) (u : E) (y : Y) :
    sliceStat S u y = ⟪u, S y⟫ := by rfl

/-- Measurability of the directional scalar sufficient statistic `sliceStat S u`. -/
theorem measurable_sliceStat [MeasurableSpace Y] [MeasurableSpace E] [BorelSpace E]
    {S : Y → E} (hS : Measurable S) (u : E) : Measurable (sliceStat S u) :=
  (continuous_const.inner continuous_id).measurable.comp hS

/-- Pushforward slice base measure `(ν.withDensity (fun y ↦ ENNReal.ofReal (h y))).map
(sliceStat S u)` on `ℝ`. -/
noncomputable def sliceBaseMeasure [MeasurableSpace Y] (ν : Measure Y) (h : Y → ℝ)
    (S : Y → E) (u : E) : Measure ℝ :=
  (ν.withDensity (fun y ↦ ENNReal.ofReal (h y))).map (sliceStat S u)

/-- Definitional expansion of `sliceBaseMeasure`. -/
theorem sliceBaseMeasure_def [MeasurableSpace Y] (ν : Measure Y) (h : Y → ℝ) (S : Y → E) (u : E) :
    sliceBaseMeasure ν h S u =
      (ν.withDensity (fun y ↦ ENNReal.ofReal (h y))).map (sliceStat S u) := by rfl

private lemma euclidExpIntegrand_smul_eq (h : Y → ℝ) (S : Y → E) (u : E) (θ : ℝ) (y : Y) :
    euclidExpIntegrand h S (θ • u) y =
      h y * expFamilyIntegrand (fun _ ↦ 1) spefStat (fun _ ↦ θ) (sliceStat S u y) := by
  rw [euclidExpIntegrand_apply, expFamilyIntegrand_apply]
  simp only [Fin.sum_univ_one, spefStat_apply, sliceStat_apply, one_mul, real_inner_smul_left]

variable [MeasurableSpace Y]

/-- Directional-slice reduction of the partition function along ray `θ • u`. -/
theorem euclidPartitionFn_smul_eq_spefPartitionFn (ν : Measure Y) {h : Y → ℝ}
    (hh_meas : Measurable h) (hh_nn : ∀ y, 0 ≤ h y) {S : Y → E} {u : E}
    (hSu : Measurable (sliceStat S u)) (θ : ℝ) :
    euclidPartitionFn ν h S (θ • u) =
      spefPartitionFn (sliceBaseMeasure ν h S u) (fun _ ↦ 1) θ := by
  rw [euclidPartitionFn_apply, spefPartitionFn_apply, partitionFn_apply, sliceBaseMeasure_def]
  have hmeas_exp : StronglyMeasurable (expFamilyIntegrand (fun _ : ℝ ↦ (1 : ℝ)) spefStat
      (fun _ ↦ θ)) :=
    (measurable_expFamilyIntegrand measurable_const measurable_spefStat _).stronglyMeasurable
  rw [integral_map_of_stronglyMeasurable hSu hmeas_exp]
  have hdm : Measurable fun y ↦ ENNReal.ofReal (h y) := ENNReal.measurable_ofReal.comp hh_meas
  rw [integral_withDensity_eq_integral_toReal_smul hdm (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (hh_nn y), smul_eq_mul, euclidExpIntegrand_smul_eq]

/-- Directional-slice reduction of the log-partition function along ray `θ • u`. -/
theorem euclidLogPartition_smul_eq_spefLogPartition (ν : Measure Y) {h : Y → ℝ}
    (hh_meas : Measurable h) (hh_nn : ∀ y, 0 ≤ h y) {S : Y → E} {u : E}
    (hSu : Measurable (sliceStat S u)) (θ : ℝ) :
    euclidLogPartition ν h S (θ • u) =
      spefLogPartition (sliceBaseMeasure ν h S u) (fun _ ↦ 1) θ := by
  rw [euclidLogPartition_apply, spefLogPartition_apply, logPartition_apply, ← spefPartitionFn_apply,
    euclidPartitionFn_smul_eq_spefPartitionFn ν hh_meas hh_nn hSu θ]

/-- Directional-slice natural-parameter domain membership equivalence along ray `θ • u`. -/
theorem mem_euclidNatDomain_smul_iff_mem_spefNaturalDomain (ν : Measure Y) {h : Y → ℝ}
    (hh_meas : Measurable h) (hh_nn : ∀ y, 0 ≤ h y) {S : Y → E} {u : E}
    (hSu : Measurable (sliceStat S u)) (θ : ℝ) :
    θ • u ∈ euclidNatDomain ν h S ↔
      θ ∈ spefNaturalDomain (sliceBaseMeasure ν h S u) (fun _ ↦ 1) := by
  rw [mem_euclidNatDomain_iff, mem_spefNaturalDomain_iff, mem_naturalParamDomain_iff,
    ← spefPartitionFn_apply, ← euclidPartitionFn_smul_eq_spefPartitionFn ν hh_meas hh_nn hSu θ]
  have hmeas_exp : Measurable (expFamilyIntegrand (fun _ : ℝ ↦ (1 : ℝ)) spefStat
      (fun _ ↦ θ)) :=
    measurable_expFamilyIntegrand measurable_const measurable_spefStat _
  have hdm : Measurable fun y ↦ ENNReal.ofReal (h y) := ENNReal.measurable_ofReal.comp hh_meas
  rw [sliceBaseMeasure_def, integrable_map_measure hmeas_exp.aestronglyMeasurable hSu.aemeasurable,
    integrable_withDensity_iff hdm (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  have hint : Integrable (euclidExpIntegrand h S (θ • u)) ν ↔
      Integrable (fun y ↦
        ((expFamilyIntegrand (fun _ : ℝ ↦ (1 : ℝ)) spefStat (fun _ ↦ θ)) ∘ sliceStat S u) y *
          (ENNReal.ofReal (h y)).toReal) ν := by
    refine integrable_congr (ae_of_all _ fun y ↦ ?_)
    dsimp only [Function.comp_def]
    rw [ENNReal.toReal_ofReal (hh_nn y), mul_comm, euclidExpIntegrand_smul_eq]
  rw [hint]

/-- Factored-carrier directional-slice reduction of the partition function when the base carrier
factorizes through `sliceStat S u`. -/
theorem euclidPartitionFn_sliceCarrier_smul_eq_spefPartitionFn (ν : Measure Y) {a : ℝ → ℝ}
    (ha_meas : Measurable a) {S : Y → E} {u : E} (hSu : Measurable (sliceStat S u)) (θ : ℝ) :
    euclidPartitionFn ν (fun y ↦ a ⟪u, S y⟫) S (θ • u) =
      spefPartitionFn (ν.map (sliceStat S u)) a θ := by
  rw [euclidPartitionFn_apply, spefPartitionFn_apply, partitionFn_apply]
  have hmeas_exp : StronglyMeasurable (expFamilyIntegrand a spefStat (fun _ ↦ θ)) :=
    (measurable_expFamilyIntegrand ha_meas measurable_spefStat _).stronglyMeasurable
  rw [integral_map_of_stronglyMeasurable hSu hmeas_exp]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  dsimp only [Function.comp_def]
  rw [euclidExpIntegrand_apply, expFamilyIntegrand_apply]
  simp only [Fin.sum_univ_one, spefStat_apply, sliceStat_apply, real_inner_smul_left]

/-- Factored-carrier directional-slice reduction of the log-partition function when the base
carrier factorizes through `sliceStat S u`. -/
theorem euclidLogPartition_sliceCarrier_smul_eq_spefLogPartition (ν : Measure Y) {a : ℝ → ℝ}
    (ha_meas : Measurable a) {S : Y → E} {u : E} (hSu : Measurable (sliceStat S u)) (θ : ℝ) :
    euclidLogPartition ν (fun y ↦ a ⟪u, S y⟫) S (θ • u) =
      spefLogPartition (ν.map (sliceStat S u)) a θ := by
  rw [euclidLogPartition_apply, spefLogPartition_apply, logPartition_apply, ← spefPartitionFn_apply,
    euclidPartitionFn_sliceCarrier_smul_eq_spefPartitionFn ν ha_meas hSu θ]

/-- Factored-carrier directional-slice domain membership equivalence along ray `θ • u`. -/
theorem mem_euclidNatDomain_sliceCarrier_smul_iff (ν : Measure Y) {a : ℝ → ℝ}
    (ha_meas : Measurable a) {S : Y → E} {u : E} (hSu : Measurable (sliceStat S u)) (θ : ℝ) :
    θ • u ∈ euclidNatDomain ν (fun y ↦ a ⟪u, S y⟫) S ↔
      θ ∈ spefNaturalDomain (ν.map (sliceStat S u)) a := by
  rw [mem_euclidNatDomain_iff, mem_spefNaturalDomain_iff, mem_naturalParamDomain_iff,
    ← spefPartitionFn_apply,
    ← euclidPartitionFn_sliceCarrier_smul_eq_spefPartitionFn ν ha_meas hSu θ]
  have hmeas_exp : Measurable (expFamilyIntegrand a spefStat (fun _ ↦ θ)) :=
    measurable_expFamilyIntegrand ha_meas measurable_spefStat _
  rw [integrable_map_measure hmeas_exp.aestronglyMeasurable hSu.aemeasurable]
  have hint : Integrable (euclidExpIntegrand (fun y ↦ a ⟪u, S y⟫) S (θ • u)) ν ↔
      Integrable (expFamilyIntegrand a spefStat (fun _ ↦ θ) ∘ sliceStat S u) ν := by
    refine integrable_congr (ae_of_all _ fun y ↦ ?_)
    dsimp only [Function.comp_def]
    rw [euclidExpIntegrand_apply, expFamilyIntegrand_apply]
    simp only [Fin.sum_univ_one, spefStat_apply, sliceStat_apply, real_inner_smul_left]
  rw [hint]

private lemma euclidExpPDF_smul_eq (ν : Measure Y) {h : Y → ℝ} (hh_meas : Measurable h)
    (hh_nn : ∀ y, 0 ≤ h y) {S : Y → E} {u : E} (hSu : Measurable (sliceStat S u))
    (θ : ℝ) (y : Y) :
    euclidExpPDF ν h S (θ • u) y =
      h y * expFamilyPDFReal (sliceBaseMeasure ν h S u) (fun _ ↦ 1) spefStat (fun _ ↦ θ)
        (sliceStat S u y) := by
  rw [euclidExpPDF_apply, expFamilyPDFReal_apply,
    euclidLogPartition_smul_eq_spefLogPartition ν hh_meas hh_nn hSu θ, spefLogPartition_apply]
  simp only [Fin.sum_univ_one, spefStat_apply, sliceStat_apply, one_mul, real_inner_smul_left]

/-- Directional mean parameter along `u` reduces to `spefMean` of the slice base measure,
for any complete real inner product space `E` without finite-dimensionality assumptions. -/
theorem inner_euclidExpMean_smul_eq_spefMean [CompleteSpace E] (ν : Measure Y) {h : Y → ℝ}
    (hh_meas : Measurable h) (hh_nn : ∀ y, 0 ≤ h y) {S : Y → E} {u : E}
    (hSu : Measurable (sliceStat S u)) (θ : ℝ)
    (hint : Integrable (fun y ↦ euclidExpPDF ν h S (θ • u) y • S y) ν) :
    ⟪u, euclidExpMean ν h S (θ • u)⟫ = spefMean (sliceBaseMeasure ν h S u) (fun _ ↦ 1) θ := by
  rw [euclidExpMean_apply]
  have hcomm := (innerSL ℝ u).integral_comp_comm hint
  simp only [innerSL_apply_apply] at hcomm
  rw [← hcomm, spefMean_apply, expFamilyMeanParam_apply,
    integral_expFamilyMeasure_eq measurable_const (fun _ ↦ zero_le_one) measurable_spefStat]
  have hmeas_f : StronglyMeasurable (fun x : ℝ ↦
      expFamilyPDFReal (sliceBaseMeasure ν h S u) (fun _ ↦ 1) spefStat (fun _ ↦ θ) x *
        spefStat x 0) :=
    ((measurable_expFamilyPDFReal (sliceBaseMeasure ν h S u)
      (measurable_const (a := (1 : ℝ))) measurable_spefStat (fun _ ↦ θ)).mul
      ((measurable_pi_apply 0).comp measurable_spefStat)).stronglyMeasurable
  rw [sliceBaseMeasure_def] at hmeas_f ⊢
  rw [integral_map_of_stronglyMeasurable hSu hmeas_f]
  have hdm : Measurable fun y ↦ ENNReal.ofReal (h y) := ENNReal.measurable_ofReal.comp hh_meas
  rw [integral_withDensity_eq_integral_toReal_smul hdm (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (hh_nn y), smul_eq_mul, inner_smul_right,
    euclidExpPDF_smul_eq ν hh_meas hh_nn hSu θ y, sliceBaseMeasure_def, spefStat_apply,
    sliceStat_apply, mul_assoc]

/-- Finite-dimensional corollary of `inner_euclidExpMean_smul_eq_spefMean` on the interior of
`euclidNatDomain ν h S`. -/
theorem inner_euclidExpMean_smul_eq_spefMean_of_mem_interior [MeasurableSpace E] [BorelSpace E]
    [FiniteDimensional ℝ E] (ν : Measure Y) {h : Y → ℝ} (hh_meas : Measurable h)
    (hh_nn : ∀ y, 0 ≤ h y) {S : Y → E} (hS : Measurable S) {u : E} {θ : ℝ}
    (hζ : θ • u ∈ interior (euclidNatDomain ν h S)) :
    ⟪u, euclidExpMean ν h S (θ • u)⟫ = spefMean (sliceBaseMeasure ν h S u) (fun _ ↦ 1) θ :=
  inner_euclidExpMean_smul_eq_spefMean ν hh_meas hh_nn (measurable_sliceStat hS u) θ
    (integrable_euclidExpPDF_smul_stat hh_meas hh_nn hS hζ)

/-- Directional variance along `u` of `euclidExpCovOp` equals `spefVar` of the slice base
measure on the interior of `euclidNatDomain ν h S`. -/
theorem inner_euclidExpCovOp_smul_eq_spefVar [MeasurableSpace E] [BorelSpace E]
    [FiniteDimensional ℝ E] (ν : Measure Y) {h : Y → ℝ} (hh_meas : Measurable h)
    (hh_nn : ∀ y, 0 ≤ h y) {S : Y → E} (hS : Measurable S) {u : E} {θ : ℝ}
    (hζ : θ • u ∈ interior (euclidNatDomain ν h S)) :
    ⟪u, euclidExpCovOp ν h S (θ • u) u⟫ = spefVar (sliceBaseMeasure ν h S u) (fun _ ↦ 1) θ := by
  have hSu : Measurable (sliceStat S u) := measurable_sliceStat hS u
  have hmean := inner_euclidExpMean_smul_eq_spefMean_of_mem_interior ν hh_meas hh_nn hS hζ
  rw [inner_euclidExpCovOp_eq_integral hh_meas hh_nn hS hζ u u, spefVar_apply,
    expFamilyCovMatrix_apply,
    integral_expFamilyMeasure_eq measurable_const (fun _ ↦ zero_le_one) measurable_spefStat]
  simp_rw [← spefMean_apply]
  have hmeas_f : StronglyMeasurable (fun x : ℝ ↦
      expFamilyPDFReal (sliceBaseMeasure ν h S u) (fun _ ↦ 1) spefStat (fun _ ↦ θ) x *
        ((spefStat x 0 - spefMean (sliceBaseMeasure ν h S u) (fun _ ↦ 1) θ) *
          (spefStat x 0 - spefMean (sliceBaseMeasure ν h S u) (fun _ ↦ 1) θ))) := by
    have h1 := measurable_expFamilyPDFReal (sliceBaseMeasure ν h S u)
      (measurable_const (a := (1 : ℝ))) measurable_spefStat (fun _ ↦ θ)
    have h2 := ((measurable_pi_apply 0).comp measurable_spefStat).sub
      (measurable_const (a := spefMean (sliceBaseMeasure ν h S u) (fun _ ↦ 1) θ))
    exact (h1.mul (h2.mul h2)).stronglyMeasurable
  rw [sliceBaseMeasure_def] at hmeas_f ⊢
  rw [integral_map_of_stronglyMeasurable hSu hmeas_f]
  have hdm : Measurable fun y ↦ ENNReal.ofReal (h y) := ENNReal.measurable_ofReal.comp hh_meas
  rw [integral_withDensity_eq_integral_toReal_smul hdm (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (hh_nn y), smul_eq_mul,
    euclidExpPDF_smul_eq ν hh_meas hh_nn hSu θ y, sliceBaseMeasure_def, spefStat_apply,
    sliceStat_apply]
  have hd : ⟪S y - euclidExpMean ν h S (θ • u), u⟫ =
      ⟪u, S y⟫ - spefMean (sliceBaseMeasure ν h S u) (fun _ ↦ 1) θ := by
    rw [real_inner_comm, inner_sub_right, hmean]
  rw [hd, sliceBaseMeasure_def]
  ring

end DirectionalSlice

/-! ### 3. Full-Domain Convexity via Hölder's Inequality -/

section HolderConvexity

private lemma euclidExpIntegrand_nonneg' {Y E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {h : Y → ℝ} (hh_nn : ∀ y, 0 ≤ h y) (S : Y → E) (ζ : E) (y : Y) :
    0 ≤ euclidExpIntegrand h S ζ y := by
  rw [euclidExpIntegrand_apply]
  exact mul_nonneg (hh_nn y) (Real.exp_pos _).le

private lemma euclidPartitionFn_nonneg' {Y E : Type*} [MeasurableSpace Y] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (ν : Measure Y) {h : Y → ℝ} (hh_nn : ∀ y, 0 ≤ h y) (S : Y → E)
    (ζ : E) : 0 ≤ euclidPartitionFn ν h S ζ := by
  rw [euclidPartitionFn_apply]
  exact integral_nonneg fun y ↦ euclidExpIntegrand_nonneg' hh_nn S ζ y

private lemma euclidExpIntegrand_rpow_mul {Y E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {h : Y → ℝ} (hh_nn : ∀ y, 0 ≤ h y) (S : Y → E) (ζ₁ ζ₂ : E)
    {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (huv : u + v = 1) (y : Y) :
    (euclidExpIntegrand h S ζ₁ y) ^ u * (euclidExpIntegrand h S ζ₂ y) ^ v =
      euclidExpIntegrand h S (u • ζ₁ + v • ζ₂) y := by
  have h1 : 0 ≤ Real.exp ⟪ζ₁, S y⟫ := (Real.exp_pos _).le
  have h2 : 0 ≤ Real.exp ⟪ζ₂, S y⟫ := (Real.exp_pos _).le
  rw [euclidExpIntegrand_apply, euclidExpIntegrand_apply, euclidExpIntegrand_apply]
  rw [Real.mul_rpow (hh_nn y) h1, Real.mul_rpow (hh_nn y) h2]
  rw [← Real.exp_mul, ← Real.exp_mul]
  calc (h y ^ u * Real.exp (⟪ζ₁, S y⟫ * u)) * (h y ^ v * Real.exp (⟪ζ₂, S y⟫ * v))
      = (h y ^ u * h y ^ v) * (Real.exp (⟪ζ₁, S y⟫ * u) * Real.exp (⟪ζ₂, S y⟫ * v)) := by ring
    _ = h y ^ (u + v) * Real.exp (⟪ζ₁, S y⟫ * u + ⟪ζ₂, S y⟫ * v) := by
        rw [← Real.rpow_add_of_nonneg (hh_nn y) hu.le hv.le, ← Real.exp_add]
    _ = h y * Real.exp ⟪u • ζ₁ + v • ζ₂, S y⟫ := by
        rw [huv, Real.rpow_one, inner_add_left, real_inner_smul_left, real_inner_smul_left]
        congr 2; ring

private lemma holderConjugate_inv_of_pos {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (huv : u + v = 1) :
    Real.HolderConjugate u⁻¹ v⁻¹ := by
  rw [Real.holderConjugate_iff]
  refine ⟨?_, ?_⟩
  · exact one_lt_inv₀ hu |>.mpr (by linarith)
  · simp [inv_inv, huv]

private lemma integrable_and_euclidPartitionFn_rpow_le_aux {Y E : Type*} [MeasurableSpace Y]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (ν : Measure Y) {h : Y → ℝ} (hh_meas : Measurable h) (hh_nn : ∀ y, 0 ≤ h y)
    {S : Y → E} {ζ₁ ζ₂ : E}
    (hS₁ : Measurable (fun y ↦ ⟪ζ₁, S y⟫)) (hS₂ : Measurable (fun y ↦ ⟪ζ₂, S y⟫))
    (hζ₁ : Integrable (euclidExpIntegrand h S ζ₁) ν)
    (hζ₂ : Integrable (euclidExpIntegrand h S ζ₂) ν)
    {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (huv : u + v = 1) :
    Integrable (euclidExpIntegrand h S (u • ζ₁ + v • ζ₂)) ν ∧
      euclidPartitionFn ν h S (u • ζ₁ + v • ζ₂) ≤
        euclidPartitionFn ν h S ζ₁ ^ u * euclidPartitionFn ν h S ζ₂ ^ v := by
  have hm₁ : Measurable (euclidExpIntegrand h S ζ₁) := by
    rw [euclidExpIntegrand_def]
    exact hh_meas.mul (Real.continuous_exp.measurable.comp hS₁)
  have hm₂ : Measurable (euclidExpIntegrand h S ζ₂) := by
    rw [euclidExpIntegrand_def]
    exact hh_meas.mul (Real.continuous_exp.measurable.comp hS₂)
  have hm_combo : Measurable (euclidExpIntegrand h S (u • ζ₁ + v • ζ₂)) := by
    rw [euclidExpIntegrand_def]
    simp_rw [inner_add_left, real_inner_smul_left]
    exact hh_meas.mul (Real.continuous_exp.measurable.comp
      ((measurable_const.mul hS₁).add (measurable_const.mul hS₂)))
  let f : Y → ℝ≥0∞ := fun y ↦ ENNReal.ofReal (euclidExpIntegrand h S ζ₁ y ^ u)
  let g : Y → ℝ≥0∞ := fun y ↦ ENNReal.ofReal (euclidExpIntegrand h S ζ₂ y ^ v)
  have hf_meas : AEMeasurable f ν :=
    (ENNReal.measurable_ofReal.comp (hm₁.pow_const u)).aemeasurable
  have hg_meas : AEMeasurable g ν :=
    (ENNReal.measurable_ofReal.comp (hm₂.pow_const v)).aemeasurable
  have hholder := ENNReal.lintegral_mul_le_Lp_mul_Lq ν
    (holderConjugate_inv_of_pos hu hv huv) hf_meas hg_meas
  have hf_pow : (fun y ↦ f y ^ u⁻¹) = fun y ↦ ENNReal.ofReal (euclidExpIntegrand h S ζ₁ y) := by
    ext y
    have hnn : 0 ≤ euclidExpIntegrand h S ζ₁ y := euclidExpIntegrand_nonneg' hh_nn S ζ₁ y
    rw [show f y = ENNReal.ofReal (euclidExpIntegrand h S ζ₁ y ^ u) from rfl,
      ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hnn u) (inv_pos.mpr hu).le,
      ← Real.rpow_mul hnn, mul_inv_cancel₀ hu.ne', Real.rpow_one]
  have hg_pow : (fun y ↦ g y ^ v⁻¹) = fun y ↦ ENNReal.ofReal (euclidExpIntegrand h S ζ₂ y) := by
    ext y
    have hnn : 0 ≤ euclidExpIntegrand h S ζ₂ y := euclidExpIntegrand_nonneg' hh_nn S ζ₂ y
    rw [show g y = ENNReal.ofReal (euclidExpIntegrand h S ζ₂ y ^ v) from rfl,
      ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hnn v) (inv_pos.mpr hv).le,
      ← Real.rpow_mul hnn, mul_inv_cancel₀ hv.ne', Real.rpow_one]
  have hfg_eq : (f * g) = fun y ↦ ENNReal.ofReal (euclidExpIntegrand h S (u • ζ₁ + v • ζ₂) y) := by
    ext y
    have h1_nn : 0 ≤ euclidExpIntegrand h S ζ₁ y ^ u :=
      Real.rpow_nonneg (euclidExpIntegrand_nonneg' hh_nn S ζ₁ y) u
    rw [Pi.mul_apply, show f y = ENNReal.ofReal (euclidExpIntegrand h S ζ₁ y ^ u) from rfl,
      show g y = ENNReal.ofReal (euclidExpIntegrand h S ζ₂ y ^ v) from rfl,
      ← ENNReal.ofReal_mul h1_nn, euclidExpIntegrand_rpow_mul hh_nn S ζ₁ ζ₂ hu hv huv y]
  rw [hfg_eq, hf_pow, hg_pow, one_div, inv_inv, one_div, inv_inv] at hholder
  have hZ₁_enn : ∫⁻ y, ENNReal.ofReal (euclidExpIntegrand h S ζ₁ y) ∂ν =
      ENNReal.ofReal (euclidPartitionFn ν h S ζ₁) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hζ₁
      (ae_of_all _ fun y ↦ euclidExpIntegrand_nonneg' hh_nn S ζ₁ y), euclidPartitionFn_apply]
  have hZ₂_enn : ∫⁻ y, ENNReal.ofReal (euclidExpIntegrand h S ζ₂ y) ∂ν =
      ENNReal.ofReal (euclidPartitionFn ν h S ζ₂) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hζ₂
      (ae_of_all _ fun y ↦ euclidExpIntegrand_nonneg' hh_nn S ζ₂ y), euclidPartitionFn_apply]
  rw [hZ₁_enn, hZ₂_enn] at hholder
  have hZ₁_nn : 0 ≤ euclidPartitionFn ν h S ζ₁ := euclidPartitionFn_nonneg' ν hh_nn S ζ₁
  have hZ₂_nn : 0 ≤ euclidPartitionFn ν h S ζ₂ := euclidPartitionFn_nonneg' ν hh_nn S ζ₂
  rw [ENNReal.ofReal_rpow_of_nonneg hZ₁_nn hu.le, ENNReal.ofReal_rpow_of_nonneg hZ₂_nn hv.le,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg hZ₁_nn u)] at hholder
  have h_lt_top : ∫⁻ y, ENNReal.ofReal (euclidExpIntegrand h S (u • ζ₁ + v • ζ₂) y) ∂ν < ∞ :=
    lt_of_le_of_lt hholder ENNReal.ofReal_lt_top
  have hcombo_int : Integrable (euclidExpIntegrand h S (u • ζ₁ + v • ζ₂)) ν :=
    (lintegral_ofReal_ne_top_iff_integrable hm_combo.aestronglyMeasurable
      (ae_of_all _ fun y ↦ euclidExpIntegrand_nonneg' hh_nn S _ y)).mp h_lt_top.ne
  refine ⟨hcombo_int, ?_⟩
  have hZ_combo_enn : ∫⁻ y, ENNReal.ofReal (euclidExpIntegrand h S (u • ζ₁ + v • ζ₂) y) ∂ν =
      ENNReal.ofReal (euclidPartitionFn ν h S (u • ζ₁ + v • ζ₂)) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hcombo_int
      (ae_of_all _ fun y ↦ euclidExpIntegrand_nonneg' hh_nn S _ y), euclidPartitionFn_apply]
  rw [hZ_combo_enn] at hholder
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Real.rpow_nonneg hZ₁_nn u)
    (Real.rpow_nonneg hZ₂_nn v))).mp hholder

/-- Hölder inequality for the Euclidean exponential-family partition function without
finite-dimensionality assumptions. -/
theorem euclidPartitionFn_rpow_le {Y E : Type*} [MeasurableSpace Y]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (ν : Measure Y) {h : Y → ℝ} (hh_meas : Measurable h) (hh_nn : ∀ y, 0 ≤ h y)
    {S : Y → E} {ζ₁ ζ₂ : E}
    (hS₁ : Measurable (fun y ↦ ⟪ζ₁, S y⟫)) (hS₂ : Measurable (fun y ↦ ⟪ζ₂, S y⟫))
    (hζ₁ : Integrable (euclidExpIntegrand h S ζ₁) ν)
    (hζ₂ : Integrable (euclidExpIntegrand h S ζ₂) ν)
    {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u + v = 1) :
    euclidPartitionFn ν h S (u • ζ₁ + v • ζ₂) ≤
      euclidPartitionFn ν h S ζ₁ ^ u * euclidPartitionFn ν h S ζ₂ ^ v := by
  rcases eq_or_lt_of_le hu with rfl | hu_pos
  · have hv1 : v = 1 := by linarith
    subst hv1
    simp only [zero_smul, zero_add, one_smul, Real.rpow_zero, Real.rpow_one, one_mul, le_refl]
  · rcases eq_or_lt_of_le hv with rfl | hv_pos
    · have hu1 : u = 1 := by linarith
      subst hu1
      simp only [zero_smul, add_zero, one_smul, Real.rpow_one, Real.rpow_zero, mul_one, le_refl]
    · exact (integrable_and_euclidPartitionFn_rpow_le_aux ν hh_meas hh_nn hS₁ hS₂ hζ₁ hζ₂
        hu_pos hv_pos huv).2

/-- Convexity of the natural parameter domain `euclidNatDomain ν h S` proved via Hölder's
inequality without `[FiniteDimensional ℝ E]`. -/
theorem convex_euclidNatDomain_of_holder {Y E : Type*} [MeasurableSpace Y]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (ν : Measure Y) {h : Y → ℝ} (hh_meas : Measurable h) (hh_nn : ∀ y, 0 ≤ h y)
    {S : Y → E} (hS_inner : ∀ ζ : E, Measurable (fun y ↦ ⟪ζ, S y⟫)) :
    Convex ℝ (euclidNatDomain ν h S) := by
  intro ζ₁ hζ₁ ζ₂ hζ₂ u v hu hv huv
  rcases eq_or_lt_of_le hu with rfl | hu_pos
  · have hv1 : v = 1 := by linarith
    subst hv1
    simpa only [zero_smul, zero_add, one_smul] using hζ₂
  · rcases eq_or_lt_of_le hv with rfl | hv_pos
    · have hu1 : u = 1 := by linarith
      subst hu1
      simpa only [zero_smul, add_zero, one_smul] using hζ₁
    · rw [mem_euclidNatDomain_iff] at hζ₁ hζ₂
      obtain ⟨h_int, _⟩ := integrable_and_euclidPartitionFn_rpow_le_aux ν hh_meas hh_nn
        (hS_inner ζ₁) (hS_inner ζ₂) hζ₁.1 hζ₂.1 hu_pos hv_pos huv
      rw [mem_euclidNatDomain_iff]
      refine ⟨h_int, ?_⟩
      by_contra! hle
      have hZ_nn : 0 ≤ euclidPartitionFn ν h S (u • ζ₁ + v • ζ₂) :=
        euclidPartitionFn_nonneg' ν hh_nn S (u • ζ₁ + v • ζ₂)
      have hZ_eq0 : euclidPartitionFn ν h S (u • ζ₁ + v • ζ₂) = 0 := le_antisymm hle hZ_nn
      have hInt_eq0 : ∫ y, euclidExpIntegrand h S (u • ζ₁ + v • ζ₂) y ∂ν = 0 := by
        rwa [← euclidPartitionFn_apply]
      have hae0 : ∀ᵐ y ∂ν, euclidExpIntegrand h S (u • ζ₁ + v • ζ₂) y = 0 :=
        (integral_eq_zero_iff_of_nonneg_ae
          (ae_of_all _ fun y ↦ euclidExpIntegrand_nonneg' hh_nn S _ y) h_int).mp hInt_eq0
      have hae_h0 : ∀ᵐ y ∂ν, h y = 0 := hae0.mono fun y hy ↦ by
        rw [euclidExpIntegrand_apply, mul_eq_zero] at hy
        exact hy.resolve_right (Real.exp_pos _).ne'
      have hZ₁_eq0 : euclidPartitionFn ν h S ζ₁ = 0 := by
        rw [euclidPartitionFn_apply]
        exact integral_eq_zero_of_ae (hae_h0.mono fun y hy ↦
          show euclidExpIntegrand h S ζ₁ y = 0 from by
            rw [euclidExpIntegrand_apply, hy, zero_mul])
      exact hζ₁.2.ne' hZ₁_eq0

/-- Full-domain convexity of `euclidLogPartition ν h S` on the entire natural parameter domain
`euclidNatDomain ν h S` (not merely its interior), without `[FiniteDimensional ℝ E]`. -/
theorem euclidLogPartition_convexOn_domain {Y E : Type*} [MeasurableSpace Y]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (ν : Measure Y) {h : Y → ℝ} (hh_meas : Measurable h) (hh_nn : ∀ y, 0 ≤ h y)
    {S : Y → E} (hS_inner : ∀ ζ : E, Measurable (fun y ↦ ⟪ζ, S y⟫)) :
    ConvexOn ℝ (euclidNatDomain ν h S) (euclidLogPartition ν h S) := by
  have hconv := convex_euclidNatDomain_of_holder ν hh_meas hh_nn hS_inner
  refine ⟨hconv, fun ζ₁ hζ₁ ζ₂ hζ₂ u v hu hv huv ↦ ?_⟩
  have hcombo : u • ζ₁ + v • ζ₂ ∈ euclidNatDomain ν h S := hconv hζ₁ hζ₂ hu hv huv
  rw [mem_euclidNatDomain_iff] at hζ₁ hζ₂ hcombo
  have hrpow := euclidPartitionFn_rpow_le ν hh_meas hh_nn (hS_inner ζ₁) (hS_inner ζ₂)
    hζ₁.1 hζ₂.1 hu hv huv
  have hlog := Real.log_le_log hcombo.2 hrpow
  rw [Real.log_mul (Real.rpow_pos_of_pos hζ₁.2 u).ne' (Real.rpow_pos_of_pos hζ₂.2 v).ne',
    Real.log_rpow hζ₁.2, Real.log_rpow hζ₂.2] at hlog
  simpa only [euclidLogPartition_apply, smul_eq_mul] using hlog

/-- Convexity of `euclidNatDomain ν h S` assuming `[MeasurableSpace E]`, `[BorelSpace E]`, and
`Measurable S` (without `[FiniteDimensional ℝ E]`). -/
theorem convex_euclidNatDomain_of_measurable {Y E : Type*} [MeasurableSpace Y]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    (ν : Measure Y) {h : Y → ℝ} (hh_meas : Measurable h) (hh_nn : ∀ y, 0 ≤ h y)
    {S : Y → E} (hS : Measurable S) :
    Convex ℝ (euclidNatDomain ν h S) :=
  convex_euclidNatDomain_of_holder ν hh_meas hh_nn (fun ζ ↦ measurable_sliceStat hS ζ)

/-- Full-domain convexity of `euclidLogPartition ν h S` assuming `[MeasurableSpace E]`,
`[BorelSpace E]`, and `Measurable S` (without `[FiniteDimensional ℝ E]`). -/
theorem euclidLogPartition_convexOn_domain_of_measurable {Y E : Type*} [MeasurableSpace Y]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    (ν : Measure Y) {h : Y → ℝ} (hh_meas : Measurable h) (hh_nn : ∀ y, 0 ≤ h y)
    {S : Y → E} (hS : Measurable S) :
    ConvexOn ℝ (euclidNatDomain ν h S) (euclidLogPartition ν h S) :=
  euclidLogPartition_convexOn_domain ν hh_meas hh_nn (fun ζ ↦ measurable_sliceStat hS ζ)

/-- Hölder inequality for the single-parameter exponential-family partition function. -/
theorem spefPartitionFn_rpow_le (ν : Measure ℝ) {a : ℝ → ℝ} (ha_meas : Measurable a)
    (ha_nn : ∀ x, 0 ≤ a x) {θ₁ θ₂ : ℝ}
    (hθ₁ : Integrable (expFamilyIntegrand a spefStat (fun _ ↦ θ₁)) ν)
    (hθ₂ : Integrable (expFamilyIntegrand a spefStat (fun _ ↦ θ₂)) ν)
    {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u + v = 1) :
    spefPartitionFn ν a (u * θ₁ + v * θ₂) ≤
      spefPartitionFn ν a θ₁ ^ u * spefPartitionFn ν a θ₂ ^ v := by
  have h1 : Integrable (euclidExpIntegrand a (id : ℝ → ℝ) θ₁) ν :=
    hθ₁.congr (ae_of_all _ fun x ↦ (euclidExpIntegrand_oneDim_eq a θ₁ x).symm)
  have h2 : Integrable (euclidExpIntegrand a (id : ℝ → ℝ) θ₂) ν :=
    hθ₂.congr (ae_of_all _ fun x ↦ (euclidExpIntegrand_oneDim_eq a θ₂ x).symm)
  have hS₁ : Measurable (fun y : ℝ ↦ ⟪θ₁, (id : ℝ → ℝ) y⟫) := measurable_sliceStat measurable_id θ₁
  have hS₂ : Measurable (fun y : ℝ ↦ ⟪θ₂, (id : ℝ → ℝ) y⟫) := measurable_sliceStat measurable_id θ₂
  have hr := euclidPartitionFn_rpow_le ν ha_meas ha_nn hS₁ hS₂ h1 h2 hu hv huv
  simpa only [euclidPartitionFn_oneDim_eq_spefPartitionFn, smul_eq_mul] using hr

/-- Full-domain convexity of `spefLogPartition ν a` on the entire `spefNaturalDomain ν a`,
strengthening `SingleParameter.convexOn_spefLogPartition` by removing the openness restriction. -/
theorem spefLogPartition_convex_domain (ν : Measure ℝ) {a : ℝ → ℝ} (ha_meas : Measurable a)
    (ha_nn : ∀ x, 0 ≤ a x) :
    ConvexOn ℝ (spefNaturalDomain ν a) (spefLogPartition ν a) := by
  have hconv := euclidLogPartition_convexOn_domain_of_measurable ν ha_meas ha_nn measurable_id
  rw [euclidNatDomain_oneDim_eq_spefNaturalDomain] at hconv
  refine ⟨hconv.1, fun θ₁ hθ₁ θ₂ hθ₂ u v hu hv huv ↦ ?_⟩
  have hle := hconv.2 hθ₁ hθ₂ hu hv huv
  simpa only [euclidLogPartition_oneDim_eq_spefLogPartition, smul_eq_mul] using hle

end HolderConvexity

/-! ### 4. Sharpness Witness for Non-Open Natural Parameter Domains -/

section Witnesses

private lemma quad_quarter_le_exp_of_nonneg {t : ℝ} (ht : 0 ≤ t) : t ^ 2 / 4 ≤ Real.exp t := by
  have h1 : t / 2 + 1 ≤ Real.exp (t / 2) := Real.add_one_le_exp (t / 2)
  have hnn : 0 ≤ t / 2 + 1 := by linarith
  have hsq : (t / 2 + 1) ^ 2 ≤ (Real.exp (t / 2)) ^ 2 :=
    pow_le_pow_left₀ hnn h1 2
  rw [← Real.exp_nat_mul] at hsq
  rw [show (↑(2 : ℕ) : ℝ) * (t / 2) = t from by ring] at hsq
  nlinarith

private lemma integrable_inv_sq_mul_exp_Ici {θ : ℝ} (hθ : θ ≤ 0) :
    Integrable (expFamilyIntegrand (fun x ↦ (x ^ 2)⁻¹) spefStat (fun _ ↦ θ))
      (volume.restrict (Set.Ici (1 : ℝ))) := by
  have ha_meas : Measurable (fun x : ℝ ↦ (x ^ 2)⁻¹) :=
    (measurable_id.pow_const 2).inv
  have hmeas : Measurable (expFamilyIntegrand (fun x ↦ (x ^ 2)⁻¹) spefStat (fun _ ↦ θ)) :=
    measurable_expFamilyIntegrand ha_meas measurable_spefStat _
  have hdom : IntegrableOn (fun x : ℝ ↦ x ^ (-2 : ℝ)) (Set.Ici (1 : ℝ)) volume := by
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    exact integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one
  refine hdom.mono' hmeas.aestronglyMeasurable ?_
  rw [ae_restrict_iff' measurableSet_Ici]
  refine ae_of_all _ fun x hx ↦ ?_
  have hx1 : (1 : ℝ) ≤ x := hx
  have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx1
  have hpow : (x ^ 2)⁻¹ = x ^ (-2 : ℝ) := by
    rw [Real.rpow_neg hx_pos.le, show (x ^ (2 : ℝ)) = x ^ (2 : ℕ) from by norm_cast]
  have hexp_le : Real.exp (θ * x) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hθ hx_pos.le)
  have hnn : 0 ≤ expFamilyIntegrand (fun x ↦ (x ^ 2)⁻¹) spefStat (fun _ ↦ θ) x := by
    rw [expFamilyIntegrand_apply]
    exact mul_nonneg (inv_nonneg.mpr (sq_nonneg x)) (Real.exp_pos _).le
  rw [Real.norm_of_nonneg hnn, expFamilyIntegrand_apply, Fin.sum_univ_one, spefStat_apply, ← hpow]
  exact mul_le_of_le_one_right (inv_nonneg.mpr (sq_nonneg x)) hexp_le

private lemma spefNaturalDomain_inv_sq_Ici :
    spefNaturalDomain (volume.restrict (Set.Ici (1 : ℝ))) (fun x ↦ (x ^ 2)⁻¹) = Set.Iic 0 := by
  ext θ
  rw [mem_spefNaturalDomain_iff, mem_naturalParamDomain_iff, Set.mem_Iic]
  constructor
  · rintro ⟨hint, _⟩
    by_contra! hθ_pos
    have hconst_int : IntegrableOn (fun _ : ℝ ↦ θ ^ 2 / 4) (Set.Ici (1 : ℝ)) volume := by
      refine Integrable.mono' hint measurable_const.aestronglyMeasurable ?_
      rw [ae_restrict_iff' measurableSet_Ici]
      refine ae_of_all _ fun x hx ↦ ?_
      have hx1 : (1 : ℝ) ≤ x := hx
      have hx_ne : x ≠ 0 := (lt_of_lt_of_le zero_lt_one hx1).ne'
      have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx1
      rw [expFamilyIntegrand_apply, Fin.sum_univ_one, spefStat_apply,
        Real.norm_of_nonneg (by positivity)]
      have hq := quad_quarter_le_exp_of_nonneg (mul_nonneg hθ_pos.le hx_pos.le)
      calc θ ^ 2 / 4 = (x ^ 2)⁻¹ * ((θ * x) ^ 2 / 4) := by field_simp [hx_ne]
        _ ≤ (x ^ 2)⁻¹ * Real.exp (θ * x) :=
            mul_le_mul_of_nonneg_left hq (inv_nonneg.mpr (sq_nonneg x))
    rw [integrableOn_const_iff] at hconst_int
    rcases hconst_int with hc0 | hvol
    · simp only [eNorm_eq_zero] at hc0
      have hne : θ ^ 2 / 4 ≠ 0 := by positivity
      exact hne hc0
    · rw [Real.volume_Ici] at hvol
      exact lt_irrefl ∞ hvol
  · intro hθ_le
    have hint := integrable_inv_sq_mul_exp_Ici hθ_le
    refine ⟨hint, ?_⟩
    by_contra! hle
    have hZ_nn : 0 ≤ partitionFn (volume.restrict (Set.Ici (1 : ℝ)))
        (fun x ↦ (x ^ 2)⁻¹) spefStat (fun _ ↦ θ) :=
      partitionFn_nonneg _ (fun x ↦ inv_nonneg.mpr (sq_nonneg x)) _ _
    have hZ0 : partitionFn (volume.restrict (Set.Ici (1 : ℝ)))
        (fun x ↦ (x ^ 2)⁻¹) spefStat (fun _ ↦ θ) = 0 := le_antisymm hle hZ_nn
    have hae0 : ∀ᵐ x ∂(volume.restrict (Set.Ici (1 : ℝ))),
        expFamilyIntegrand (fun x ↦ (x ^ 2)⁻¹) spefStat (fun _ ↦ θ) x = 0 :=
      (integral_eq_zero_iff_of_nonneg_ae
        (ae_of_all _ fun x ↦ mul_nonneg (inv_nonneg.mpr (sq_nonneg x)) (Real.exp_pos _).le)
        hint).mp hZ0
    rw [ae_restrict_iff' measurableSet_Ici] at hae0
    have hae_not : ∀ᵐ x ∂volume, x ∉ Set.Ici (1 : ℝ) := hae0.mono fun x hx hx_mem ↦ by
      have hx1 : (1 : ℝ) ≤ x := hx_mem
      have hx_ne : x ≠ 0 := (lt_of_lt_of_le zero_lt_one hx1).ne'
      have hpos : 0 < expFamilyIntegrand (fun x ↦ (x ^ 2)⁻¹) spefStat (fun _ ↦ θ) x := by
        rw [expFamilyIntegrand_apply]
        exact mul_pos (inv_pos.mpr (sq_pos_of_ne_zero hx_ne)) (Real.exp_pos _)
      exact hpos.ne' (hx hx_mem)
    have hvol0 : volume (Set.Ici (1 : ℝ)) = 0 := by
      rw [show Set.Ici (1 : ℝ) = {x : ℝ | ¬ x ∉ Set.Ici (1 : ℝ)} from by ext; simp]
      exact ae_iff.mp hae_not
    rw [Real.volume_Ici] at hvol0
    exact ENNReal.top_ne_zero hvol0

/-- Sharpness witness for `spefLogPartition_convex_domain`: on `ν = volume.restrict (Set.Ici 1)`
with carrier `a x = (x ^ 2)⁻¹`, the natural domain equals `Set.Iic 0` (which is not open and
contains the boundary point `0`), and `spefLogPartition ν a` is convex on the entire domain
including `0`. -/
theorem invSq_spefNaturalDomain_not_isOpen_and_convex :
    let ν : Measure ℝ := volume.restrict (Set.Ici (1 : ℝ))
    let a : ℝ → ℝ := fun x ↦ (x ^ 2)⁻¹
    spefNaturalDomain ν a = Set.Iic 0 ∧
    ¬ IsOpen (spefNaturalDomain ν a) ∧
    ((0 : ℝ) ∈ spefNaturalDomain ν a ∧ (0 : ℝ) ∉ interior (spefNaturalDomain ν a)) ∧
    ConvexOn ℝ (spefNaturalDomain ν a) (spefLogPartition ν a) := by
  dsimp only
  have hdom := spefNaturalDomain_inv_sq_Ici
  have hnot_open : ¬ IsOpen (Set.Iic (0 : ℝ)) := by
    intro hopen
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hopen 0 (Set.mem_Iic.mpr le_rfl)
    have hr2 : r / 2 ∈ Metric.ball (0 : ℝ) r := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hr)]
      exact half_lt_self hr
    have hle : r / 2 ≤ 0 := hball hr2
    linarith
  have hnot_int : (0 : ℝ) ∉ interior (Set.Iic (0 : ℝ)) := by
    rw [interior_Iic]
    exact Set.notMem_Iio.mpr le_rfl
  have ha_meas : Measurable (fun x : ℝ ↦ (x ^ 2)⁻¹) := (measurable_id.pow_const 2).inv
  have ha_nn : ∀ x : ℝ, 0 ≤ (x ^ 2)⁻¹ := fun x ↦ inv_nonneg.mpr (sq_nonneg x)
  refine ⟨hdom, ?_, ⟨?_, ?_⟩, spefLogPartition_convex_domain _ ha_meas ha_nn⟩
  · simpa only [hdom] using hnot_open
  · rw [hdom]; exact Set.mem_Iic.mpr le_rfl
  · simpa only [hdom] using hnot_int

end Witnesses

end PaperLib.Statistics.ExponentialFamily
