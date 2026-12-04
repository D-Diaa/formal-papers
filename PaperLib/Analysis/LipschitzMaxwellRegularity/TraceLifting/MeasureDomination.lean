/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import PaperLib.Analysis.LipschitzMaxwellRegularity.DomainGeometry.BoundaryChart
public import PaperLib.Analysis.LipschitzMaxwellRegularity.DomainGeometry.GaussGreen
public import TauCeti.Analysis.Normed.Lp.GraphDomain
public import TauCeti.Analysis.Sobolev.LipschitzDomain.Basic
public import TauCeti.Geometry.Euclidean.Volume.Measure

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.SmoothApprox
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Regular
import PaperLib.Analysis.EllipticBoundarySystems.DomainRegularity
import PaperLib.Analysis.Sobolev.LipschitzGaussGreen.Divergence

/-!
# Boundary Measure Domination for Bounded Lipschitz Domains

This module relates raw Hausdorff surface measure `frontierSurfaceMeasure Ω` to normalized
Euclidean Hausdorff measure `μHE[d - 1]` with its canonical domain-independent scaling constant,
establishes a general smooth-pairing domination criterion for finite Borel measures on
finite-dimensional real inner product spaces, and proves that any Gauss--Green boundary measure on
a bounded Lipschitz domain is dominated by `μHE` restricted to the topological frontier—both
directly over `Set.IsLipschitzDomainWith` on `WithLp 2 (ℝ × E)` and for `GaussGreenBundle d` on
`EuclideanSpace ℝ (Fin d)`.

## Main declarations

* `PaperLib.MeasureTheory.hausdorffMeasure_eq_smul_euclideanHausdorffMeasure`: exact
  proportionality between `μH[k]` and `μHE[k]` with canonical scaling constant
  `(Measure.addHaarScalarFactor volume μH[k])⁻¹`.
* `PaperLib.MeasureTheory.frontierSurfaceMeasure_eq_smul_euclideanHausdorffMeasure`: exact
  proportionality between `frontierSurfaceMeasure Ω` and
  `(μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))).restrict (frontier Ω)`.
* `PaperLib.MeasureTheory.euclideanHausdorffMeasure_frontier_lt_top_of_isBoundedLipschitzDomain`:
  finiteness of `μHE[d - 1] (frontier Ω)` for bounded Lipschitz domains `Ω ⊆ ℝ^d`.
* `PaperLib.MeasureTheory.measure_le_smul_of_smooth_pairing_bound`: smooth vector-field pairing
  bounds imply measure domination `σ ≤ ENNReal.ofReal C • μS`.
* `PaperLib.MeasureTheory.fderivDivergence_eq_trace_fderiv`: identification of coordinate
  divergence `fderivDivergence` with the linear trace of `fderiv`.
* `PaperLib.MeasureTheory.boundaryMeasure_le_euclideanHausdorffMeasure_of_isLipschitzDomainWith`:
  boundary measure domination directly on bounded `Set.IsLipschitzDomainWith` domains in
  `WithLp 2 (ℝ × E)`.
* `PaperLib.MeasureTheory.boundaryMeasure_le_euclideanHausdorffMeasure`: boundary measure
  domination for `IsGaussGreenBoundaryDomain Ω D` on bounded Lipschitz domains `Ω ⊆ ℝ^d`.
-/

public section

noncomputable section

open Filter Metric MeasureTheory Set TopologicalSpace Topology
open scoped ContDiff ENNReal InnerProductSpace NNReal RealInnerProductSpace

namespace PaperLib.MeasureTheory

/-! ### Comparison of `frontierSurfaceMeasure` and `μHE` -/

/-- On any extended metric space `X` equipped with its Borel `σ`-algebra, raw `k`-dimensional
Hausdorff measure equals the canonical domain-independent scalar
`(Measure.addHaarScalarFactor volume μH[k])⁻¹` times `μHE[k]`. -/
theorem hausdorffMeasure_eq_smul_euclideanHausdorffMeasure
    {X : Type*} [EMetricSpace X] [MeasurableSpace X] [BorelSpace X] (k : ℕ) :
    (μH[k] : Measure X) =
      (((Measure.addHaarScalarFactor (volume : Measure (EuclideanSpace ℝ (Fin k)))
          (μH[k] : Measure (EuclideanSpace ℝ (Fin k))))⁻¹ : ℝ≥0) : ℝ≥0∞) •
        (μHE[k] : Measure X) := by
  let a : ℝ≥0 := Measure.addHaarScalarFactor (volume : Measure (EuclideanSpace ℝ (Fin k)))
    (μH[k] : Measure (EuclideanSpace ℝ (Fin k)))
  have ha : a ≠ 0 := Measure.addHaarScalarFactor_volume_hausdorffMeasure_ne_zero k
  ext s _
  rw [Measure.euclideanHausdorffMeasure_def, smul_apply, smul_apply, smul_eq_mul,
    ENNReal.smul_def, smul_eq_mul, ← mul_assoc, ← ENNReal.coe_mul, inv_mul_cancel₀ ha,
    ENNReal.coe_one, one_mul]

/-- Raw `(d - 1)`-dimensional Hausdorff surface measure `frontierSurfaceMeasure Ω` on `Ω ⊆ ℝ^d`
equals `(Measure.addHaarScalarFactor volume μH[d - 1])⁻¹` times
`(μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))).restrict (frontier Ω)`. -/
theorem frontierSurfaceMeasure_eq_smul_euclideanHausdorffMeasure {d : ℕ}
    (Ω : Set (EuclideanSpace ℝ (Fin d))) :
    frontierSurfaceMeasure Ω =
      (((Measure.addHaarScalarFactor (volume : Measure (EuclideanSpace ℝ (Fin (d - 1))))
          (μH[(d - 1 : ℕ)] : Measure (EuclideanSpace ℝ (Fin (d - 1)))))⁻¹ : ℝ≥0) : ℝ≥0∞) •
        ((μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))).restrict (frontier Ω)) := by
  rw [frontierSurfaceMeasure_def,
    hausdorffMeasure_eq_smul_euclideanHausdorffMeasure (X := EuclideanSpace ℝ (Fin d)) (d - 1),
    Measure.restrict_smul]

/-- The `(d - 1)`-dimensional Euclidean surface measure `μHE[d - 1] (frontier Ω)` of any bounded
Lipschitz domain `Ω ⊆ ℝ^d` is finite. -/
theorem euclideanHausdorffMeasure_frontier_lt_top_of_isBoundedLipschitzDomain {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsBoundedLipschitzDomain Ω) :
    (μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))) (frontier Ω) < ⊤ := by
  simpa [TauCeti.PDE.euclideanSurfaceMeasure_def,
    Measure.restrict_apply isClosed_frontier.measurableSet, inter_self] using
    TauCeti.PDE.euclideanSurfaceMeasure_frontier_lt_top_of_isBoundedLipschitzDomain hΩ

/-! ### Measure domination via density of smooth compactly supported vector fields -/

/-- If two finite Borel measures `σ` and `μS` on a finite-dimensional real inner product space `E`
are supported on a measurable set `S`, and `ν : E → E` is a measurable unit vector field on `S`
satisfying `|∫ x in S, ⟪G x, ν x⟫_ℝ ∂σ| ≤ C * ∫ x in S, ‖G x‖ ∂μS` for every smooth vector field
`G : E → E`, then `σ ≤ ENNReal.ofReal C • μS`. -/
theorem measure_le_smul_of_smooth_pairing_bound
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {S : Set E} (hS : MeasurableSet S)
    {σ μS : Measure E} [IsFiniteMeasure σ] [IsFiniteMeasure μS]
    (hσ_supp : σ Sᶜ = 0) (hμS_supp : μS Sᶜ = 0)
    {ν : E → E} (hν_meas : Measurable ν) (hν_unit : ∀ x ∈ S, ‖ν x‖ = 1)
    {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ G : E → E, ContDiff ℝ ∞ G →
      |∫ x in S, ⟪G x, ν x⟫_ℝ ∂σ| ≤ C * ∫ x in S, ‖G x‖ ∂μS) :
    σ ≤ ENNReal.ofReal C • μS := by
  have hσ_res : σ.restrict S = σ := Measure.restrict_eq_self_of_ae_mem (by
    rw [ae_iff]; exact hσ_supp)
  have hμS_res : μS.restrict S = μS := Measure.restrict_eq_self_of_ae_mem (by
    rw [ae_iff]; exact hμS_supp)
  have hcont_bound : ∀ F : E → E, Continuous F → HasCompactSupport F →
      |∫ x, ⟪F x, ν x⟫_ℝ ∂σ| ≤ C * ∫ x, ‖F x‖ ∂μS := by
    intro F hF hFc
    refine le_of_forall_pos_le_add fun ε hε => ?_
    let M : ℝ := (σ univ).toReal + C * (μS univ).toReal + 1
    have hMpos : 0 < M := by
      have h1 : 0 ≤ (σ univ).toReal := ENNReal.toReal_nonneg
      have h2 : 0 ≤ C * (μS univ).toReal := mul_nonneg hC ENNReal.toReal_nonneg
      linarith
    let δ : ℝ := ε / M
    have hδpos : 0 < δ := div_pos hε hMpos
    obtain ⟨G, hG_cd, hG_dist⟩ :=
      (hFc.uniformContinuous_of_continuous hF).exists_contDiff_dist_le hδpos
    have hF_bd : ∃ B, ∀ x, ‖F x‖ ≤ B := by
      obtain ⟨B, hB⟩ := hF.norm.bddAbove_range_of_hasCompactSupport hFc.norm
      exact ⟨max B 0, fun x => (hB ⟨x, rfl⟩).trans (le_max_left B 0)⟩
    obtain ⟨B, hB⟩ := hF_bd
    have hG_bd : ∀ x, ‖G x‖ ≤ B + δ := fun x => by
      have h1 : ‖G x - F x‖ ≤ δ := by simpa [dist_eq_norm] using (hG_dist x).le
      calc ‖G x‖ = ‖(G x - F x) + F x‖ := by abel_nf
        _ ≤ ‖G x - F x‖ + ‖F x‖ := norm_add_le _ _
        _ ≤ δ + B := add_le_add h1 (hB x)
        _ = B + δ := add_comm _ _
    have hint_Fσ : Integrable (fun x => ⟪F x, ν x⟫_ℝ) σ :=
      Integrable.of_bound
        (continuous_inner.measurable.comp (hF.measurable.prodMk hν_meas)).aestronglyMeasurable B
        (by
          filter_upwards [ae_iff.mpr hσ_supp] with x hx
          calc ‖⟪F x, ν x⟫_ℝ‖ ≤ ‖F x‖ * ‖ν x‖ := norm_inner_le_norm _ _
            _ = ‖F x‖ := by rw [hν_unit x hx, mul_one]
            _ ≤ B := hB x)
    have hint_Gσ : Integrable (fun x => ⟪G x, ν x⟫_ℝ) σ :=
      Integrable.of_bound
        (continuous_inner.measurable.comp
          (hG_cd.continuous.measurable.prodMk hν_meas)).aestronglyMeasurable
        (B + δ) (by
          filter_upwards [ae_iff.mpr hσ_supp] with x hx
          calc ‖⟪G x, ν x⟫_ℝ‖ ≤ ‖G x‖ * ‖ν x‖ := norm_inner_le_norm _ _
            _ = ‖G x‖ := by rw [hν_unit x hx, mul_one]
            _ ≤ B + δ := hG_bd x)
    have hint_Fμ : Integrable (fun x => ‖F x‖) μS :=
      Integrable.of_bound hF.norm.aestronglyMeasurable B
        (Eventually.of_forall fun x => by
          rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]; exact hB x)
    have hint_Gμ : Integrable (fun x => ‖G x‖) μS :=
      Integrable.of_bound hG_cd.continuous.norm.aestronglyMeasurable (B + δ)
        (Eventually.of_forall fun x => by
          rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]; exact hG_bd x)
    have hdiff_σ :
        |(∫ x, ⟪F x, ν x⟫_ℝ ∂σ) - (∫ x, ⟪G x, ν x⟫_ℝ ∂σ)| ≤
          δ * (σ univ).toReal := by
      rw [← integral_sub hint_Fσ hint_Gσ]
      calc |∫ x, (⟪F x, ν x⟫_ℝ - ⟪G x, ν x⟫_ℝ) ∂σ|
          ≤ ∫ x, |⟪F x, ν x⟫_ℝ - ⟪G x, ν x⟫_ℝ| ∂σ :=
            abs_integral_le_integral_abs
        _ ≤ ∫ _ : E, δ ∂σ := by
            refine integral_mono_ae (hint_Fσ.sub hint_Gσ).abs (integrable_const δ) ?_
            filter_upwards [ae_iff.mpr hσ_supp] with x hx
            rw [← inner_sub_left]
            calc |⟪F x - G x, ν x⟫_ℝ|
                = ‖⟪F x - G x, ν x⟫_ℝ‖ := (Real.norm_eq_abs _).symm
              _ ≤ ‖F x - G x‖ * ‖ν x‖ := norm_inner_le_norm _ _
              _ = ‖G x - F x‖ := by rw [hν_unit x hx, mul_one, norm_sub_rev]
              _ ≤ δ := by simpa [dist_eq_norm] using (hG_dist x).le
        _ = δ * (σ univ).toReal := by
            rw [integral_const, smul_eq_mul, mul_comm, Measure.real_def]
    have hdiff_μ :
        (∫ x, ‖G x‖ ∂μS) ≤ (∫ x, ‖F x‖ ∂μS) + δ * (μS univ).toReal := by
      have h1 : (∫ x, ‖G x‖ ∂μS) ≤ ∫ x, (‖F x‖ + δ) ∂μS := by
        refine integral_mono hint_Gμ (hint_Fμ.add (integrable_const δ)) fun x => ?_
        have hdist : ‖G x - F x‖ ≤ δ := by simpa [dist_eq_norm] using (hG_dist x).le
        calc ‖G x‖ = ‖F x + (G x - F x)‖ := by abel_nf
          _ ≤ ‖F x‖ + ‖G x - F x‖ := norm_add_le _ _
          _ ≤ ‖F x‖ + δ := by linarith
      calc (∫ x, ‖G x‖ ∂μS) ≤ ∫ x, (‖F x‖ + δ) ∂μS := h1
        _ = (∫ x, ‖F x‖ ∂μS) + ∫ _ : E, δ ∂μS :=
            integral_add hint_Fμ (integrable_const δ)
        _ = (∫ x, ‖F x‖ ∂μS) + δ * (μS univ).toReal := by
            rw [integral_const, smul_eq_mul, mul_comm, Measure.real_def]
    have hG_bd_full : |∫ x, ⟪G x, ν x⟫_ℝ ∂σ| ≤ C * ∫ x, ‖G x‖ ∂μS := by
      simpa only [hσ_res, hμS_res] using hbound G hG_cd
    have hε_eq : δ * (σ univ).toReal + C * (δ * (μS univ).toReal) ≤ ε := by
      have hle : (σ univ).toReal + C * (μS univ).toReal ≤ M := by
        dsimp only [M]; linarith
      calc δ * (σ univ).toReal + C * (δ * (μS univ).toReal)
          = δ * ((σ univ).toReal + C * (μS univ).toReal) := by ring
        _ ≤ δ * M := mul_le_mul_of_nonneg_left hle hδpos.le
        _ = ε := div_mul_cancel₀ ε hMpos.ne'
    have habs : |∫ x, ⟪F x, ν x⟫_ℝ ∂σ| ≤
        |∫ x, ⟪G x, ν x⟫_ℝ ∂σ| +
          |(∫ x, ⟪F x, ν x⟫_ℝ ∂σ) - (∫ x, ⟪G x, ν x⟫_ℝ ∂σ)| := by
      have h1 := abs_add_le (∫ x, ⟪G x, ν x⟫_ℝ ∂σ)
        ((∫ x, ⟪F x, ν x⟫_ℝ ∂σ) - (∫ x, ⟪G x, ν x⟫_ℝ ∂σ))
      simpa using h1
    nlinarith [habs, hG_bd_full, hdiff_σ, hdiff_μ, hε_eq, hC]
  refine Measure.le_iff.mpr fun A hA => ?_
  rw [smul_apply, smul_eq_mul]
  let f : E → E := (A ∩ S).indicator ν
  have hf_meas : Measurable f := hν_meas.indicator (hA.inter hS)
  have hf_le_one : ∀ x, ‖f x‖ ≤ 1 := fun x => by
    by_cases hx : x ∈ A ∩ S
    · rw [show f x = ν x from indicator_of_mem hx ν, hν_unit x hx.2]
    · rw [show f x = 0 from indicator_of_notMem hx ν, norm_zero]
      exact zero_le_one
  have hf_int : Integrable f (σ + μS) :=
    Integrable.of_bound hf_meas.aestronglyMeasurable 1 (Eventually.of_forall hf_le_one)
  have hreal_le : (σ A).toReal ≤ C * (μS A).toReal := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    let δ : ℝ := ε / (1 + C)
    have hδpos : 0 < δ := div_pos hε (by positivity)
    obtain ⟨F, hFc, hF_sub, hF_cont, _⟩ :=
      hf_int.exists_hasCompactSupport_integral_sub_le hδpos
    have hsub_σ : ∫ x, ‖f x - F x‖ ∂σ ≤ δ := by
      have h1 : Integrable (fun x => ‖f x - F x‖) (σ + μS) :=
        (hf_int.sub (hF_cont.integrable_of_hasCompactSupport hFc)).norm
      calc ∫ x, ‖f x - F x‖ ∂σ
          ≤ (∫ x, ‖f x - F x‖ ∂σ) + ∫ x, ‖f x - F x‖ ∂μS :=
            le_add_of_nonneg_right (integral_nonneg fun _ => norm_nonneg _)
        _ = ∫ x, ‖f x - F x‖ ∂(σ + μS) :=
            (integral_add_measure h1.left_of_add_measure h1.right_of_add_measure).symm
        _ ≤ δ := hF_sub
    have hsub_μ : ∫ x, ‖f x - F x‖ ∂μS ≤ δ := by
      have h1 : Integrable (fun x => ‖f x - F x‖) (σ + μS) :=
        (hf_int.sub (hF_cont.integrable_of_hasCompactSupport hFc)).norm
      calc ∫ x, ‖f x - F x‖ ∂μS
          ≤ (∫ x, ‖f x - F x‖ ∂σ) + ∫ x, ‖f x - F x‖ ∂μS :=
            le_add_of_nonneg_left (integral_nonneg fun _ => norm_nonneg _)
        _ = ∫ x, ‖f x - F x‖ ∂(σ + μS) :=
            (integral_add_measure h1.left_of_add_measure h1.right_of_add_measure).symm
        _ ≤ δ := hF_sub
    have hint_fσ : Integrable (fun x => ⟪f x, ν x⟫_ℝ) σ :=
      Integrable.of_bound
        (continuous_inner.measurable.comp (hf_meas.prodMk hν_meas)).aestronglyMeasurable 1
        (by
          filter_upwards [ae_iff.mpr hσ_supp] with x hx
          calc ‖⟪f x, ν x⟫_ℝ‖ ≤ ‖f x‖ * ‖ν x‖ := norm_inner_le_norm _ _
            _ ≤ 1 * 1 := mul_le_mul (hf_le_one x) (by rw [hν_unit x hx])
                (norm_nonneg _) zero_le_one
            _ = 1 := one_mul 1)
    have hint_Fσ : Integrable (fun x => ⟪F x, ν x⟫_ℝ) σ := by
      obtain ⟨B, hB⟩ := hF_cont.norm.bddAbove_range_of_hasCompactSupport hFc.norm
      refine Integrable.of_bound
        (continuous_inner.measurable.comp (hF_cont.measurable.prodMk hν_meas)).aestronglyMeasurable
        (max B 0) ?_
      filter_upwards [ae_iff.mpr hσ_supp] with x hx
      calc ‖⟪F x, ν x⟫_ℝ‖ ≤ ‖F x‖ * ‖ν x‖ := norm_inner_le_norm _ _
        _ = ‖F x‖ := by rw [hν_unit x hx, mul_one]
        _ ≤ max B 0 := (hB ⟨x, rfl⟩).trans (le_max_left B 0)
    have hσA_eq : (σ A).toReal = ∫ x, ⟪f x, ν x⟫_ℝ ∂σ := by
      have h1 : σ A = σ (A ∩ S) := by
        rw [← hσ_res, Measure.restrict_apply hA, Measure.restrict_apply (hA.inter hS)]
        simp
      have hae :
          (fun x => ⟪f x, ν x⟫_ℝ) =ᵐ[σ] (A ∩ S).indicator (fun _ => (1 : ℝ)) := by
        filter_upwards [ae_iff.mpr hσ_supp] with x hx
        by_cases hxA : x ∈ A ∩ S
        · rw [show f x = ν x from indicator_of_mem hxA ν, indicator_of_mem hxA,
            real_inner_self_eq_norm_sq, hν_unit x hxA.2, one_pow]
        · rw [show f x = 0 from indicator_of_notMem hxA ν, indicator_of_notMem hxA,
            inner_zero_left]
      rw [integral_congr_ae hae, integral_indicator_const _ (hA.inter hS), smul_eq_mul, mul_one,
        Measure.real_def, h1]
    have hμSA_eq : ∫ x, ‖f x‖ ∂μS = (μS A).toReal := by
      have h1 : μS A = μS (A ∩ S) := by
        rw [← hμS_res, Measure.restrict_apply hA, Measure.restrict_apply (hA.inter hS)]
        simp
      have hae : (fun x => ‖f x‖) =ᵐ[μS] (A ∩ S).indicator (fun _ => (1 : ℝ)) := by
        filter_upwards [ae_iff.mpr hμS_supp] with x hx
        by_cases hxA : x ∈ A ∩ S
        · rw [show f x = ν x from indicator_of_mem hxA ν, indicator_of_mem hxA, hν_unit x hxA.2]
        · rw [show f x = 0 from indicator_of_notMem hxA ν, indicator_of_notMem hxA, norm_zero]
      rw [integral_congr_ae hae, integral_indicator_const _ (hA.inter hS), smul_eq_mul, mul_one,
        Measure.real_def, h1]
    have hstep_σ :
        (∫ x, ⟪f x, ν x⟫_ℝ ∂σ) ≤ (∫ x, ⟪F x, ν x⟫_ℝ ∂σ) + δ := by
      have hdiff :
          (∫ x, ⟪f x, ν x⟫_ℝ ∂σ) - (∫ x, ⟪F x, ν x⟫_ℝ ∂σ) ≤ δ := by
        rw [← integral_sub hint_fσ hint_Fσ]
        calc (∫ x, (⟪f x, ν x⟫_ℝ - ⟪F x, ν x⟫_ℝ) ∂σ)
            ≤ ∫ x, ‖f x - F x‖ ∂σ := by
              refine integral_mono_ae (hint_fσ.sub hint_Fσ)
                ((hf_int.left_of_add_measure.sub
                  (hF_cont.integrable_of_hasCompactSupport hFc)).norm) ?_
              filter_upwards [ae_iff.mpr hσ_supp] with x hx
              rw [← inner_sub_left]
              calc ⟪f x - F x, ν x⟫_ℝ ≤ |⟪f x - F x, ν x⟫_ℝ| := le_abs_self _
                _ = ‖⟪f x - F x, ν x⟫_ℝ‖ := (Real.norm_eq_abs _).symm
                _ ≤ ‖f x - F x‖ * ‖ν x‖ := norm_inner_le_norm _ _
                _ = ‖f x - F x‖ := by rw [hν_unit x hx, mul_one]
          _ ≤ δ := hsub_σ
      linarith
    have hstep_μ : (∫ x, ‖F x‖ ∂μS) ≤ (μS A).toReal + δ := by
      rw [← hμSA_eq]
      have hsub_int : Integrable (fun x => ‖f x - F x‖) μS :=
        (hf_int.right_of_add_measure.sub (hF_cont.integrable_of_hasCompactSupport hFc)).norm
      have h1 : (∫ x, ‖F x‖ ∂μS) ≤ ∫ x, (‖f x‖ + ‖f x - F x‖) ∂μS := by
        refine integral_mono (hF_cont.integrable_of_hasCompactSupport hFc).norm
          (hf_int.right_of_add_measure.norm.add hsub_int) fun x => ?_
        calc ‖F x‖ = ‖f x - (f x - F x)‖ := by abel_nf
          _ ≤ ‖f x‖ + ‖f x - F x‖ := norm_sub_le _ _
      rw [integral_add hf_int.right_of_add_measure.norm hsub_int] at h1
      linarith
    have hF_bd := (le_abs_self _).trans (hcont_bound F hF_cont hFc)
    have hδ_eq : (1 + C) * δ = ε := by
      dsimp only [δ]
      exact mul_div_cancel₀ ε (by positivity)
    nlinarith [hσA_eq, hstep_σ, hF_bd, hstep_μ, hδ_eq, hC]
  have hne_σ : σ A ≠ ⊤ := measure_ne_top σ A
  have hne_μS : μS A ≠ ⊤ := measure_ne_top μS A
  calc σ A = ENNReal.ofReal (σ A).toReal := (ENNReal.ofReal_toReal hne_σ).symm
    _ ≤ ENNReal.ofReal (C * (μS A).toReal) := ENNReal.ofReal_le_ofReal hreal_le
    _ = ENNReal.ofReal C * ENNReal.ofReal (μS A).toReal := ENNReal.ofReal_mul hC
    _ = ENNReal.ofReal C * μS A := by rw [ENNReal.ofReal_toReal hne_μS]

/-! ### Boundary measure domination in general dimension -/

/-- On `EuclideanSpace ℝ (Fin d)`, coordinate divergence `fderivDivergence F x` equals the linear
trace of `fderiv ℝ F x` at every point of differentiability. -/
theorem fderivDivergence_eq_trace_fderiv {d : ℕ}
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} (hF : DifferentiableAt ℝ F x) :
    fderivDivergence F x =
      LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
        (fderiv ℝ F x : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) := by
  rw [LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun (Fin d) ℝ), fderivDivergence_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  let pj : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := EuclideanSpace.proj j
  have hcomp : HasFDerivAt (pj ∘ F) (pj.comp (fderiv ℝ F x)) x :=
    pj.hasFDerivAt.comp x hF.hasFDerivAt
  have h1 := DFunLike.congr_fun hcomp.fderiv (EuclideanSpace.single j 1)
  simp only [pj, Function.comp_def, ContinuousLinearMap.comp_apply, PiLp.proj_apply] at h1
  rw [h1]
  simp [EuclideanSpace.basisFun_apply, PiLp.inner_apply]

/-- **Boundary measure domination on `Set.IsLipschitzDomainWith`**: for any bounded Lipschitz
domain `Ω` in `WithLp 2 (ℝ × E)` (where `E` is a finite-dimensional real inner product space),
any finite Borel measure `σ` supported on `frontier Ω` satisfying a smooth Gauss--Green divergence
identity with a measurable unit vector field `ν` on `frontier Ω` is dominated by
`μHE[Module.finrank ℝ E].restrict (frontier Ω)`. -/
theorem boundaryMeasure_le_euclideanHausdorffMeasure_of_isLipschitzDomainWith
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {Ω : Set (WithLp 2 (ℝ × E))} {L : ℝ≥0}
    (hΩ : Ω.IsLipschitzDomainWith L) (hb : Bornology.IsBounded Ω)
    {σ : Measure (WithLp 2 (ℝ × E))} [IsFiniteMeasure σ]
    (hσ_supp : σ (frontier Ω)ᶜ = 0)
    {ν : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E)}
    (hν_meas : Measurable ν) (hν_unit : ∀ x ∈ frontier Ω, ‖ν x‖ = 1)
    (hdiv : ∀ G : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E), ContDiff ℝ ∞ G →
      ∫ x in Ω, LinearMap.trace ℝ (WithLp 2 (ℝ × E))
          (fderiv ℝ G x : WithLp 2 (ℝ × E) →ₗ[ℝ] WithLp 2 (ℝ × E)) =
        ∫ x in frontier Ω, ⟪G x, ν x⟫_ℝ ∂σ) :
    σ ≤ (μHE[Module.finrank ℝ E] : Measure (WithLp 2 (ℝ × E))).restrict (frontier Ω) := by
  have hdim : Module.finrank ℝ (WithLp 2 (ℝ × E)) - 1 = Module.finrank ℝ E := by
    rw [(WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).toLinearEquiv.finrank_eq,
      Module.finrank_prod, Module.finrank_self]
    omega
  have hfin_fr : (μHE[Module.finrank ℝ E] : Measure (WithLp 2 (ℝ × E))) (frontier Ω) < ⊤ := by
    rw [← hdim]
    exact hΩ.euclideanHausdorffMeasure_frontier_lt_top hb
  let μS : Measure (WithLp 2 (ℝ × E)) :=
    (μHE[Module.finrank ℝ E] : Measure (WithLp 2 (ℝ × E))).restrict (frontier Ω)
  have hfin_μS : IsFiniteMeasure μS := ⟨by rw [Measure.restrict_apply_univ]; exact hfin_fr⟩
  have hsupp_μS : μS (frontier Ω)ᶜ = 0 := by
    simp [μS, Measure.restrict_apply isClosed_frontier.measurableSet.compl]
  have hle : σ ≤ ENNReal.ofReal 1 • μS := by
    refine measure_le_smul_of_smooth_pairing_bound isClosed_frontier.measurableSet
      hσ_supp hsupp_μS hν_meas hν_unit zero_le_one fun G hG => ?_
    rw [← hdiv G hG, one_mul]
    have hdiv_le := hΩ.abs_integral_trace_fderiv_le_frontier hb (hG.of_le (by simp))
    rw [hdim] at hdiv_le
    simpa [μS, Measure.restrict_restrict isClosed_frontier.measurableSet] using hdiv_le
  simpa [ENNReal.ofReal_one, one_smul] using hle

/-- **Boundary measure domination**: for every dimension `d`, every bounded Lipschitz domain
`Ω ⊆ ℝ^d`, and every Gauss--Green boundary structure `D` on `Ω`, the Gauss--Green surface measure
`D.boundaryMeasure` is dominated by
`(μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))).restrict (frontier Ω)`. -/
theorem boundaryMeasure_le_euclideanHausdorffMeasure {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsBoundedLipschitzDomain Ω)
    {D : GaussGreenBundle d} (hGG : IsGaussGreenBoundaryDomain Ω D) :
    D.boundaryMeasure ≤
      (μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))).restrict (frontier Ω) := by
  rcases isGaussGreenBoundaryDomain_iff.mp hGG with
    ⟨_, _, _, hfin_D, hsupp_D, hmeas_ν, hunit_ν, hdiv⟩
  have hfin_fr : (μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))) (frontier Ω) < ⊤ :=
    euclideanHausdorffMeasure_frontier_lt_top_of_isBoundedLipschitzDomain hΩ
  let μS : Measure (EuclideanSpace ℝ (Fin d)) :=
    (μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))).restrict (frontier Ω)
  have hfin_μS : IsFiniteMeasure μS := ⟨by rw [Measure.restrict_apply_univ]; exact hfin_fr⟩
  have hsupp_μS : μS (frontier Ω)ᶜ = 0 := by
    simp [μS, Measure.restrict_apply isClosed_frontier.measurableSet.compl]
  have hle : D.boundaryMeasure ≤ ENNReal.ofReal 1 • μS := by
    refine measure_le_smul_of_smooth_pairing_bound isClosed_frontier.measurableSet
      hsupp_D hsupp_μS hmeas_ν hunit_ν zero_le_one fun G hG => ?_
    have hG1 : ContDiff ℝ 1 G := hG.of_le (by simp)
    have hgg := (hdiv G hG1).2.2
    rw [← hgg, one_mul]
    have hcongr : EqOn (fderivDivergence G)
        (fun x => LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
          (fderiv ℝ G x : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))) Ω :=
      fun x _ => fderivDivergence_eq_trace_fderiv (hG1.differentiable one_ne_zero x)
    rw [setIntegral_congr_fun hΩ.isOpen.measurableSet hcongr]
    simpa [μS, Measure.restrict_restrict isClosed_frontier.measurableSet] using
      hΩ.abs_integral_trace_fderiv_le_frontier hG1
  simpa [ENNReal.ofReal_one, one_smul] using hle

end PaperLib.MeasureTheory
