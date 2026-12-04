module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Analysis.InnerProductSpace.NormPow
import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# Spatial Signs, Geometric Quantiles, and First-Order Optimality Characterization

This module develops Chaudhuri's (1996) multivariate spatial (geometric) quantiles, spatial-sign
expectation, and the Chaudhuri (1996) / Girard–Stupfler (2017) / Konen–Paindaveine (2022)
first-order spatial-sign characterization on real inner-product spaces:

1. **Spatial sign (`MeasureTheory.spatialSign`)**: unit-vector normalization `‖x‖⁻¹ • x` with
   `spatialSign 0 = 0`, norm identities, reflection oddness, positive scale invariance, radial
   inner-product identity, continuity on `{0}ᶜ`, and Borel measurability.
2. **Non-collinear support (`MeasureTheory.Measure.NotSupportedOnLine`)**: condition that every
   affine line `{x₀ + t • v : t ∈ ℝ}` has strictly sub-unit measure, implying singleton
   atomlessness, ambient nontriviality, invariance under similarity transformations (positive
   scaling + linear isometry + translation), and automatic satisfaction by full-support
   probability laws in dimension `≥ 2`.
3. **Geometric quantile objective (`MeasureTheory.Measure.geometricQuantileObj`)**: the moment-free
   objective `q ↦ ∫ x, (‖x - q‖ - ‖x‖) ∂μ - ⟪v, q⟫_ℝ`, global `(1 + ‖v‖)`-Lipschitz continuity,
   global convexity, strict convexity under `NotSupportedOnLine`, and coercivity (`atTop` along
   `Bornology.cobounded E`) for `‖v‖ < 1`.
4. **Geometric quantile (`MeasureTheory.Measure.geometricQuantile`)**: existence and uniqueness of
   the global minimizer on finite-dimensional real inner-product spaces for `‖v‖ < 1` under
   `NotSupportedOnLine`, together with similarity and translation equivariance.
5. **Spatial-sign expectation and first-order optimality
   (`MeasureTheory.Measure.spatialSignExpectation`)**: Bochner integrability and continuity of
   `q ↦ ∫ x, spatialSign (x - q) ∂μ` for singleton-null laws, Fréchet differentiability of
   `geometricQuantileObj` with derivative `-innerSL ℝ (μ.spatialSignExpectation q + v)`, strict
   sub-unit norm bound `‖μ.spatialSignExpectation q‖ < 1`, the first-order equivalence
   `q = μ.geometricQuantile v ↔ μ.spatialSignExpectation q = -v`, and the central quantile region
   identity
   `{q | ‖μ.spatialSignExpectation q‖ ≤ α} = {μ.geometricQuantile (β • u) | 0 ≤ β ≤ α, ‖u‖ = 1}`.
6. **Standard Gaussian benchmarks**: non-collinear support, vanishing spatial-sign expectation at
   the origin, and unique spatial median `0` for `ProbabilityTheory.stdGaussian` on
   `EuclideanSpace ℝ ι` (`2 ≤ Fintype.card ι`) and `EuclideanSpace ℝ (Fin 2)`.

## Main declarations

* `MeasureTheory.spatialSign`, `MeasureTheory.spatialSign_def`, `MeasureTheory.spatialSign_zero`,
  `MeasureTheory.spatialSign_apply_of_ne_zero`, `MeasureTheory.norm_spatialSign_of_ne_zero`,
  `MeasureTheory.norm_spatialSign_le_one`, `MeasureTheory.spatialSign_neg`,
  `MeasureTheory.spatialSign_smul_of_pos`, `MeasureTheory.inner_spatialSign_self_of_ne_zero`,
  `MeasureTheory.continuousOn_spatialSign`, `MeasureTheory.measurable_spatialSign`.
* `MeasureTheory.Measure.NotSupportedOnLine`, `MeasureTheory.Measure.notSupportedOnLine_def`,
  `MeasureTheory.Measure.notSupportedOnLine_iff`,
  `MeasureTheory.Measure.NotSupportedOnLine.measure_singleton_lt_one`,
  `MeasureTheory.Measure.NotSupportedOnLine.nontrivial`,
  `MeasureTheory.Measure.NotSupportedOnLine.map_affine_isometry`,
  `MeasureTheory.Measure.NotSupportedOnLine.of_support_eq_univ`.
* `MeasureTheory.Measure.geometricQuantileObj`, `MeasureTheory.Measure.geometricQuantileObj_apply`,
  `MeasureTheory.Measure.geometricQuantileObj_zero`,
  `MeasureTheory.Measure.integrable_norm_sub_sub_norm`,
  `MeasureTheory.Measure.lipschitzWith_geometricQuantileObj`,
  `MeasureTheory.Measure.convexOn_geometricQuantileObj`,
  `MeasureTheory.Measure.strictConvexOn_geometricQuantileObj`,
  `MeasureTheory.Measure.tendsto_geometricQuantileObj_cobounded`.
* `MeasureTheory.Measure.geometricQuantile`, `MeasureTheory.Measure.isMinOn_geometricQuantile`,
  `MeasureTheory.Measure.geometricQuantileObj_geometricQuantile_le`,
  `MeasureTheory.Measure.eq_geometricQuantile_of_isMinOn`,
  `MeasureTheory.Measure.geometricQuantile_map_affine_isometry`,
  `MeasureTheory.Measure.geometricQuantile_map_add_right`.
* `MeasureTheory.Measure.spatialSignExpectation`,
  `MeasureTheory.Measure.spatialSignExpectation_apply`,
  `MeasureTheory.Measure.integrable_spatialSign_sub`,
  `MeasureTheory.Measure.continuous_spatialSignExpectation`,
  `MeasureTheory.Measure.hasFDerivAt_geometricQuantileObj`,
  `MeasureTheory.Measure.norm_spatialSignExpectation_lt_one`,
  `MeasureTheory.Measure.eq_geometricQuantile_iff_spatialSignExpectation_eq`,
  `MeasureTheory.Measure.spatialSignExpectation_geometricQuantile`,
  `MeasureTheory.Measure.setOf_norm_spatialSignExpectation_le_eq`.
* `MeasureTheory.Measure.notSupportedOnLine_stdGaussian`,
  `MeasureTheory.Measure.spatialSignExpectation_stdGaussian_zero`,
  `MeasureTheory.Measure.geometricQuantile_stdGaussian_zero`,
  `MeasureTheory.Measure.geometricQuantile_stdGaussian_fin_two_zero`,
  `MeasureTheory.Measure.eq_zero_of_isMinOn_geometricQuantileObj_stdGaussian_fin_two`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal InnerProductSpace Topology

namespace MeasureTheory

/-! ### 1. Spatial Sign -/

section SpatialSign

/-- The spatial sign `‖x‖⁻¹ • x` of a vector `x`, equal to `0` at `x = 0`. -/
@[expose] noncomputable def spatialSign {E : Type*} [NormedAddCommGroup E] [Module ℝ E]
    (x : E) : E :=
  @ite _ (x = 0) (Classical.propDecidable (x = 0)) 0 (‖x‖⁻¹ • x)

/-- Definitional unfolding of `spatialSign`. -/
theorem spatialSign_def {E : Type*} [NormedAddCommGroup E] [Module ℝ E] (x : E) :
    spatialSign x = @ite _ (x = 0) (Classical.propDecidable (x = 0)) 0 (‖x‖⁻¹ • x) := rfl

@[simp]
theorem spatialSign_zero {E : Type*} [NormedAddCommGroup E] [Module ℝ E] :
    spatialSign (0 : E) = 0 := by
  classical
  exact ite_eq_left_iff.mpr fun h ↦ absurd rfl h

/-- Evaluation of `spatialSign x` at a nonzero vector `x`. -/
theorem spatialSign_apply_of_ne_zero {E : Type*} [NormedAddCommGroup E] [Module ℝ E]
    {x : E} (hx : x ≠ 0) : spatialSign x = ‖x‖⁻¹ • x := by
  classical
  exact ite_eq_right_iff.mpr fun h ↦ absurd h hx

@[simp]
theorem norm_spatialSign_of_ne_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : E} (hx : x ≠ 0) : ‖spatialSign x‖ = 1 := by
  rw [spatialSign_apply_of_ne_zero hx, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]

/-- The spatial sign of any vector has norm at most `1`. -/
theorem norm_spatialSign_le_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (x : E) :
    ‖spatialSign x‖ ≤ 1 := by
  by_cases hx : x = 0
  · simp [hx]
  · rw [norm_spatialSign_of_ne_zero hx]

@[simp]
theorem spatialSign_neg {E : Type*} [NormedAddCommGroup E] [Module ℝ E] (x : E) :
    spatialSign (-x) = -spatialSign x := by
  by_cases hx : x = 0
  · simp [hx]
  · rw [spatialSign_apply_of_ne_zero (neg_ne_zero.mpr hx), spatialSign_apply_of_ne_zero hx,
      norm_neg, smul_neg]

@[simp]
theorem spatialSign_smul_of_pos {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {c : ℝ} (hc : 0 < c) (x : E) : spatialSign (c • x) = spatialSign x := by
  by_cases hx : x = 0
  · simp [hx]
  · rw [spatialSign_apply_of_ne_zero (smul_ne_zero hc.ne' hx), spatialSign_apply_of_ne_zero hx,
      norm_smul, Real.norm_of_nonneg hc.le, mul_inv_rev, smul_smul, mul_assoc,
      inv_mul_cancel₀ hc.ne', mul_one]

@[simp]
theorem inner_spatialSign_self_of_ne_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {x : E} (hx : x ≠ 0) : ⟪spatialSign x, x⟫_ℝ = ‖x‖ := by
  rw [spatialSign_apply_of_ne_zero hx, inner_smul_left, RCLike.conj_to_real,
    real_inner_self_eq_norm_sq, sq, ← mul_assoc, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx),
    one_mul]

/-- The spatial sign map is continuous away from the origin. -/
theorem continuousOn_spatialSign {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ContinuousOn (spatialSign : E → E) ({0}ᶜ : Set E) :=
  ((continuous_norm.continuousOn.inv₀ fun _ hx ↦ norm_ne_zero_iff.mpr hx).smul
    continuousOn_id).congr fun _ hx ↦ spatialSign_apply_of_ne_zero hx

/-- The spatial sign map is Borel measurable on any second-countable normed space. -/
theorem measurable_spatialSign {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] :
    Measurable (spatialSign : E → E) := by
  have heq : (spatialSign : E → E) = fun x ↦ ‖x‖⁻¹ • x := by
    ext x
    by_cases hx : x = 0
    · simp [hx]
    · exact spatialSign_apply_of_ne_zero hx
  rw [heq]
  exact continuous_norm.measurable.inv.smul measurable_id

end SpatialSign

namespace Measure

/-! ### 2. Measures Not Supported on Any Affine Line -/

section NotSupportedOnLine

/-- A measure `μ` is not supported on any affine line if every line `{x₀ + t • v : t ∈ ℝ}`
carries strictly less than unit mass. -/
@[expose] def NotSupportedOnLine {E : Type*} [MeasurableSpace E] [AddCommGroup E] [Module ℝ E]
    (μ : Measure E) : Prop :=
  ∀ x₀ v : E, μ {x | ∃ t : ℝ, x = x₀ + t • v} < 1

/-- Definitional unfolding of `NotSupportedOnLine`. -/
theorem notSupportedOnLine_def {E : Type*} [MeasurableSpace E] [AddCommGroup E] [Module ℝ E]
    (μ : Measure E) :
    μ.NotSupportedOnLine = (∀ x₀ v : E, μ {x | ∃ t : ℝ, x = x₀ + t • v} < 1) := rfl

/-- Characterization of `NotSupportedOnLine` by strict sub-unit mass on every affine line. -/
@[simp, grind =]
theorem notSupportedOnLine_iff {E : Type*} [MeasurableSpace E] [AddCommGroup E] [Module ℝ E]
    {μ : Measure E} :
    μ.NotSupportedOnLine ↔ ∀ x₀ v : E, μ {x | ∃ t : ℝ, x = x₀ + t • v} < 1 := Iff.rfl

/-- Every singleton has strictly less than unit mass under a measure not supported on a line. -/
theorem NotSupportedOnLine.measure_singleton_lt_one {E : Type*} [MeasurableSpace E]
    [AddCommGroup E] [Module ℝ E] {μ : Measure E} (hμ : μ.NotSupportedOnLine) (x₀ : E) :
    μ {x₀} < 1 := by
  have hsub : ({x₀} : Set E) ⊆ {x | ∃ t : ℝ, x = x₀ + t • (0 : E)} := fun x hx ↦
    ⟨0, by simp [mem_singleton_iff.mp hx]⟩
  exact lt_of_le_of_lt (measure_mono hsub) (hμ x₀ 0)

/-- Any probability measure not supported on a line forces the ambient space to be nontrivial. -/
theorem NotSupportedOnLine.nontrivial {E : Type*} [MeasurableSpace E]
    [AddCommGroup E] [Module ℝ E] {μ : Measure E} [IsProbabilityMeasure μ]
    (hμ : μ.NotSupportedOnLine) : Nontrivial E := by
  rw [← not_subsingleton_iff_nontrivial]
  intro hsub
  have huniv : ({(0 : E)} : Set E) = univ :=
    eq_univ_of_forall fun x ↦ mem_singleton_iff.mpr (Subsingleton.elim x 0)
  have h1 := hμ.measure_singleton_lt_one 0
  rw [huniv, measure_univ] at h1
  exact lt_irrefl 1 h1

private lemma isClosed_affineLine {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x₀ v : E) : IsClosed {x : E | ∃ t : ℝ, x = x₀ + t • v} := by
  have heq : {x : E | ∃ t : ℝ, x = x₀ + t • v} =
      (fun x : E ↦ x - x₀) ⁻¹' (Submodule.span ℝ ({v} : Set E) : Set E) := by
    ext x
    simp only [mem_ofPred_eq, mem_preimage, SetLike.mem_coe, Submodule.mem_span_singleton]
    exact ⟨fun ⟨t, ht⟩ ↦ ⟨t, by simp [ht]⟩, fun ⟨t, ht⟩ ↦ ⟨t, eq_add_of_sub_eq' ht.symm⟩⟩
  rw [heq]
  have hfin : FiniteDimensional ℝ (Submodule.span ℝ ({v} : Set E)) :=
    FiniteDimensional.span_of_finite ℝ (finite_singleton v)
  exact (Submodule.isClosed_of_finiteDimensional _).preimage (continuous_id.sub continuous_const)

/-- `NotSupportedOnLine` is preserved under pushforward by similarity transformations
`x ↦ c • L x + b` with `0 < c` and linear isometry `L`. -/
theorem NotSupportedOnLine.map_affine_isometry {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} (hμ : μ.NotSupportedOnLine) {c : ℝ} (hc : 0 < c)
    (L : E ≃ₗᵢ[ℝ] E) (b : E) :
    (μ.map (fun x ↦ c • L x + b)).NotSupportedOnLine := by
  intro y₀ w
  let T : E → E := fun x ↦ c • L x + b
  have hT_meas : Measurable T :=
    ((continuous_const.smul L.continuous).add continuous_const).measurable
  rw [Measure.map_apply hT_meas (isClosed_affineLine y₀ w).measurableSet]
  have hpre : T ⁻¹' {y : E | ∃ t : ℝ, y = y₀ + t • w} =
      {x : E | ∃ s : ℝ, x = L.symm (c⁻¹ • (y₀ - b)) + s • L.symm w} := by
    ext x
    simp only [T, mem_preimage, mem_ofPred_eq]
    constructor
    · rintro ⟨t, ht⟩
      refine ⟨c⁻¹ * t, ?_⟩
      have h2 : c • L x = (y₀ - b) + t • w := by
        calc
          c • L x = (c • L x + b) - b := (add_sub_cancel_right _ _).symm
          _ = (y₀ + t • w) - b := by rw [ht]
          _ = (y₀ - b) + t • w := add_sub_right_comm y₀ (t • w) b
      have h1 : L x = c⁻¹ • (y₀ - b) + (c⁻¹ * t) • w := by
        rw [← inv_smul_smul₀ hc.ne' (L x), h2, smul_add, smul_smul]
      rw [← L.symm_apply_apply x, h1, map_add, map_smul, map_smul]
    · rintro ⟨s, rfl⟩
      refine ⟨c * s, ?_⟩
      simp only [map_add, map_smul, L.apply_symm_apply, smul_add, smul_inv_smul₀ hc.ne', smul_smul]
      abel
  rw [hpre]
  exact hμ _ _

/-- Any full-support probability measure on `EuclideanSpace ℝ ι` with `2 ≤ Fintype.card ι` is
not supported on any affine line. -/
theorem NotSupportedOnLine.of_support_eq_univ {ι : Type*} [Fintype ι]
    (hcard : 2 ≤ Fintype.card ι) {μ : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure μ]
    (hsupp : μ.support = Set.univ) : μ.NotSupportedOnLine := by
  intro x₀ v
  let L : Set (EuclideanSpace ℝ ι) := {x | ∃ t : ℝ, x = x₀ + t • v}
  have hL_closed : IsClosed L := isClosed_affineLine x₀ v
  have hL_compl_ne : Lᶜ.Nonempty := by
    by_contra hempty
    rw [not_nonempty_iff_eq_empty, compl_empty_iff] at hempty
    have hspan_top : Submodule.span ℝ ({v} : Set (EuclideanSpace ℝ ι)) = ⊤ := by
      rw [eq_top_iff]
      intro z _
      obtain ⟨t, ht⟩ : x₀ + z ∈ L := by rw [hempty]; exact mem_univ _
      rw [Submodule.mem_span_singleton]
      exact ⟨t, add_left_cancel ht.symm⟩
    have hfin1 : Module.finrank ℝ (Submodule.span ℝ ({v} : Set (EuclideanSpace ℝ ι))) ≤ 1 :=
      (finrank_span_le_card ({v} : Set (EuclideanSpace ℝ ι))).trans (by simp)
    rw [hspan_top, finrank_top, finrank_euclideanSpace] at hfin1
    omega
  have hL_compl_pos : 0 < μ Lᶜ := by
    obtain ⟨y, hy⟩ := hL_compl_ne
    exact (μ.mem_support_iff_forall y).mp (hsupp ▸ mem_univ y) Lᶜ
      (hL_closed.isOpen_compl.mem_nhds hy)
  have huniv : μ L + μ Lᶜ = 1 := by
    rw [measure_add_measure_compl hL_closed.measurableSet, measure_univ]
  have hne : μ L ≠ ⊤ := measure_ne_top μ L
  have hne' : μ Lᶜ ≠ ⊤ := measure_ne_top μ Lᶜ
  have hreal : μ.real L + μ.real Lᶜ = 1 := by
    have := congrArg ENNReal.toReal huniv
    simpa [measureReal_def, ENNReal.toReal_add hne hne'] using this
  have hpos_real : 0 < μ.real Lᶜ := ENNReal.toReal_pos hL_compl_pos.ne' hne'
  have hlt_real : μ.real L < 1 := by linarith
  rwa [← ENNReal.ofReal_one, ← ENNReal.ofReal_toReal hne,
    ENNReal.ofReal_lt_ofReal_iff zero_lt_one]

end NotSupportedOnLine

/-! ### 3. Geometric Quantile Objective Function -/

section GeometricQuantileObj

/-- Chaudhuri's (1996) moment-free geometric quantile objective
`q ↦ ∫ x, (‖x - q‖ - ‖x‖) ∂μ - ⟪v, q⟫_ℝ`. -/
@[expose] noncomputable def geometricQuantileObj {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] (μ : Measure E) (v q : E) : ℝ :=
  ∫ x, (‖x - q‖ - ‖x‖) ∂μ - ⟪v, q⟫_ℝ

/-- Evaluation formula for `geometricQuantileObj`. -/
theorem geometricQuantileObj_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] (μ : Measure E) (v q : E) :
    μ.geometricQuantileObj v q = ∫ x, (‖x - q‖ - ‖x‖) ∂μ - ⟪v, q⟫_ℝ := rfl

@[simp]
theorem geometricQuantileObj_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] (μ : Measure E) (v : E) :
    μ.geometricQuantileObj v 0 = 0 := by
  simp [geometricQuantileObj_apply]

/-- For any finite Borel measure `μ`, `x ↦ ‖x - q‖ - ‖x‖` is `μ`-integrable without any
moment assumptions, being bounded by `‖q‖`. -/
theorem integrable_norm_sub_sub_norm {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [OpensMeasurableSpace E] (μ : Measure E) [IsFiniteMeasure μ] (q : E) :
    Integrable (fun x : E ↦ ‖x - q‖ - ‖x‖) μ := by
  refine (integrable_const ‖q‖).mono'
    ((continuous_id.sub continuous_const).norm.sub continuous_norm).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs]
  simpa [norm_neg] using abs_norm_sub_norm_le (x - q) x

/-- `μ.geometricQuantileObj v` is globally `(1 + ‖v‖)`-Lipschitz for any probability measure. -/
theorem lipschitzWith_geometricQuantileObj {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [OpensMeasurableSpace E]
    (μ : Measure E) [IsProbabilityMeasure μ] (v : E) :
    LipschitzWith ⟨1 + ‖v‖, by positivity⟩ (μ.geometricQuantileObj v) := by
  refine LipschitzWith.of_dist_le_mul fun q₁ q₂ ↦ ?_
  rw [Real.dist_eq, geometricQuantileObj_apply, geometricQuantileObj_apply]
  have hsub_int : ∫ x, (‖x - q₁‖ - ‖x‖) ∂μ - ∫ x, (‖x - q₂‖ - ‖x‖) ∂μ =
      ∫ x, (‖x - q₁‖ - ‖x - q₂‖) ∂μ := by
    rw [← integral_sub (μ.integrable_norm_sub_sub_norm q₁) (μ.integrable_norm_sub_sub_norm q₂)]
    exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by ring)
  have hdiff : (∫ x, (‖x - q₁‖ - ‖x‖) ∂μ - ⟪v, q₁⟫_ℝ) -
      (∫ x, (‖x - q₂‖ - ‖x‖) ∂μ - ⟪v, q₂⟫_ℝ) =
      ∫ x, (‖x - q₁‖ - ‖x - q₂‖) ∂μ - ⟪v, q₁ - q₂⟫_ℝ := by
    rw [inner_sub_right]
    linarith [hsub_int]
  rw [hdiff]
  have hint_le : |∫ x, (‖x - q₁‖ - ‖x - q₂‖) ∂μ| ≤ dist q₁ q₂ := by
    calc
      |∫ x, (‖x - q₁‖ - ‖x - q₂‖) ∂μ| = ‖∫ x, (‖x - q₁‖ - ‖x - q₂‖) ∂μ‖ :=
        (Real.norm_eq_abs _).symm
      _ ≤ ∫ x, ‖‖x - q₁‖ - ‖x - q₂‖‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ _x : E, dist q₁ q₂ ∂μ := by
        refine integral_mono
          (((μ.integrable_norm_sub_sub_norm q₁).sub (μ.integrable_norm_sub_sub_norm q₂)).congr
            (Filter.Eventually.of_forall fun _ ↦ by simp only [Pi.sub_apply]; ring)).norm
          (integrable_const (dist q₁ q₂)) fun x ↦ ?_
        rw [Real.norm_eq_abs, dist_eq_norm, ← norm_sub_rev q₂ q₁]
        simpa using abs_norm_sub_norm_le (x - q₁) (x - q₂)
      _ = dist q₁ q₂ := by simp
  have hinner_le : |⟪v, q₁ - q₂⟫_ℝ| ≤ ‖v‖ * dist q₁ q₂ := by
    rw [dist_eq_norm]
    exact abs_real_inner_le_norm v (q₁ - q₂)
  calc
    |∫ x, (‖x - q₁‖ - ‖x - q₂‖) ∂μ - ⟪v, q₁ - q₂⟫_ℝ| ≤
        |∫ x, (‖x - q₁‖ - ‖x - q₂‖) ∂μ| + |⟪v, q₁ - q₂⟫_ℝ| := abs_sub _ _
    _ ≤ dist q₁ q₂ + ‖v‖ * dist q₁ q₂ := add_le_add hint_le hinner_le
    _ = (1 + ‖v‖) * dist q₁ q₂ := by ring

private lemma sub_convex_comb {E : Type*} [AddCommGroup E] [Module ℝ E]
    (x q₁ q₂ : E) {a b : ℝ} (hab : a + b = 1) :
    x - (a • q₁ + b • q₂) = a • (x - q₁) + b • (x - q₂) := by
  calc
    x - (a • q₁ + b • q₂) = (a + b) • x - (a • q₁ + b • q₂) := by rw [hab, one_smul]
    _ = a • (x - q₁) + b • (x - q₂) := by rw [add_smul, smul_sub, smul_sub]; abel

/-- `μ.geometricQuantileObj v` is convex on `Set.univ` for every finite Borel measure `μ`. -/
theorem convexOn_geometricQuantileObj {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [OpensMeasurableSpace E]
    (μ : Measure E) [IsFiniteMeasure μ] (v : E) :
    ConvexOn ℝ Set.univ (μ.geometricQuantileObj v) := by
  refine ⟨convex_univ, fun q₁ _ q₂ _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul, geometricQuantileObj_apply]
  have hpoint : ∀ x : E, ‖x - (a • q₁ + b • q₂)‖ - ‖x‖ ≤
      a * (‖x - q₁‖ - ‖x‖) + b * (‖x - q₂‖ - ‖x‖) := fun x ↦ by
    have htri : ‖x - (a • q₁ + b • q₂)‖ ≤ a * ‖x - q₁‖ + b * ‖x - q₂‖ := by
      rw [sub_convex_comb x q₁ q₂ hab]
      calc
        ‖a • (x - q₁) + b • (x - q₂)‖ ≤ ‖a • (x - q₁)‖ + ‖b • (x - q₂)‖ := norm_add_le _ _
        _ = a * ‖x - q₁‖ + b * ‖x - q₂‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    have hx_id : (a + b) * ‖x‖ = ‖x‖ := by rw [hab, one_mul]
    linarith
  have hint := integral_mono (μ.integrable_norm_sub_sub_norm _)
    (((μ.integrable_norm_sub_sub_norm q₁).const_mul a).add
      ((μ.integrable_norm_sub_sub_norm q₂).const_mul b)) hpoint
  simp only [Pi.add_apply] at hint
  have hadd : ∫ x, (a * (‖x - q₁‖ - ‖x‖) + b * (‖x - q₂‖ - ‖x‖)) ∂μ =
      a * ∫ x, (‖x - q₁‖ - ‖x‖) ∂μ + b * ∫ x, (‖x - q₂‖ - ‖x‖) ∂μ := by
    rw [integral_add ((μ.integrable_norm_sub_sub_norm q₁).const_mul a)
      ((μ.integrable_norm_sub_sub_norm q₂).const_mul b),
      integral_const_mul, integral_const_mul]
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
  linarith

private lemma mem_line_of_norm_add_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {q₁ q₂ : E} (hq : q₁ ≠ q₂) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (x : E)
    (heq : ‖a • (x - q₁) + b • (x - q₂)‖ = ‖a • (x - q₁)‖ + ‖b • (x - q₂)‖) :
    ∃ t : ℝ, x = q₁ + t • (q₂ - q₁) := by
  by_cases hx1 : x = q₁
  · exact ⟨0, by simp [hx1]⟩
  by_cases hx2 : x = q₂
  · exact ⟨1, by simp [hx2]⟩
  let u : E := a • (x - q₁)
  let w : E := b • (x - q₂)
  have hu : u ≠ 0 := smul_ne_zero ha.ne' (sub_ne_zero.mpr hx1)
  have hw : w ≠ 0 := smul_ne_zero hb.ne' (sub_ne_zero.mpr hx2)
  have hu_norm : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hw_norm : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have hsq : ‖u + w‖ ^ 2 = (‖u‖ + ‖w‖) ^ 2 := by rw [heq]
  rw [norm_add_sq_real] at hsq
  have hinner : ⟪u, w⟫_ℝ = ‖u‖ * ‖w‖ := by linarith
  have hnorm1 : ‖‖u‖ • w‖ = ‖u‖ * ‖w‖ := by rw [norm_smul, Real.norm_of_nonneg hu_norm.le]
  have hnorm2 : ‖‖w‖ • u‖ = ‖w‖ * ‖u‖ := by rw [norm_smul, Real.norm_of_nonneg hw_norm.le]
  have hcol : ‖u‖ • w - ‖w‖ • u = 0 := by
    rw [← norm_eq_zero, ← sq_eq_zero_iff, norm_sub_sq_real, hnorm1, hnorm2, inner_smul_left,
      inner_smul_right, RCLike.conj_to_real, real_inner_comm, hinner]
    ring
  let r : ℝ := ‖w‖ / ‖u‖
  have hr : 0 < r := div_pos hw_norm hu_norm
  have hw_eq : w = r • u := by
    have h1 : ‖u‖ • w = ‖w‖ • u := sub_eq_zero.mp hcol
    calc
      w = ‖u‖⁻¹ • (‖u‖ • w) := (inv_smul_smul₀ hu_norm.ne' w).symm
      _ = ‖u‖⁻¹ • (‖w‖ • u) := by rw [h1]
      _ = r • u := by dsimp [r]; rw [div_eq_inv_mul, smul_smul]
  have hxw : b • (x - q₂) = (r * a) • (x - q₁) := by simpa [u, w, smul_smul] using hw_eq
  have hba : b - r * a ≠ 0 := by
    intro h0
    have hbeq : b = r * a := sub_eq_zero.mp h0
    rw [hbeq] at hxw
    have hra : r * a ≠ 0 := (mul_pos hr ha).ne'
    have hdiff : x - q₂ = x - q₁ := by
      rw [← inv_smul_smul₀ hra (x - q₂), hxw, inv_smul_smul₀ hra]
    exact hq (sub_right_inj.mp hdiff).symm
  refine ⟨b / (b - r * a), ?_⟩
  have hlin : (b - r * a) • (x - q₁) = b • (q₂ - q₁) := by
    rw [sub_smul, ← hxw, ← smul_sub]
    congr 1; abel
  have hsub_eq : x - q₁ = (b / (b - r * a)) • (q₂ - q₁) := by
    rw [← inv_smul_smul₀ hba (x - q₁), hlin, div_eq_inv_mul, smul_smul]
  calc
    x = (x - q₁) + q₁ := (sub_add_cancel x q₁).symm
    _ = q₁ + (b / (b - r * a)) • (q₂ - q₁) := by rw [hsub_eq, add_comm]

/-- Under `NotSupportedOnLine`, `μ.geometricQuantileObj v` is strictly convex on `Set.univ`. -/
theorem strictConvexOn_geometricQuantileObj {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {μ : Measure E} [IsProbabilityMeasure μ] (hμ : μ.NotSupportedOnLine) (v : E) :
    StrictConvexOn ℝ Set.univ (μ.geometricQuantileObj v) := by
  refine ⟨convex_univ, fun q₁ _ q₂ _ hq a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul, geometricQuantileObj_apply]
  let f : E → ℝ := fun x ↦
    (a • (‖x - q₁‖ - ‖x‖) + b • (‖x - q₂‖ - ‖x‖)) - (‖x - (a • q₁ + b • q₂)‖ - ‖x‖)
  have hf_nonneg : ∀ x : E, 0 ≤ f x := fun x ↦ by
    dsimp only [f]; simp only [smul_eq_mul]
    have htri : ‖x - (a • q₁ + b • q₂)‖ ≤ a * ‖x - q₁‖ + b * ‖x - q₂‖ := by
      rw [sub_convex_comb x q₁ q₂ hab]
      calc
        ‖a • (x - q₁) + b • (x - q₂)‖ ≤ ‖a • (x - q₁)‖ + ‖b • (x - q₂)‖ := norm_add_le _ _
        _ = a * ‖x - q₁‖ + b * ‖x - q₂‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha.le, Real.norm_of_nonneg hb.le]
    have hx_id : (a + b) * ‖x‖ = ‖x‖ := by rw [hab, one_mul]
    linarith
  have hf_int : Integrable f μ :=
    (((μ.integrable_norm_sub_sub_norm q₁).const_mul a).add
      ((μ.integrable_norm_sub_sub_norm q₂).const_mul b)).sub
      (μ.integrable_norm_sub_sub_norm (a • q₁ + b • q₂))
  have hzero_sub : (Function.support f)ᶜ ⊆ {x : E | ∃ t : ℝ, x = q₁ + t • (q₂ - q₁)} := by
    intro x hx
    rw [mem_compl_iff, Function.mem_support, not_not] at hx
    dsimp only [f] at hx; simp only [smul_eq_mul] at hx
    have hdecomp := sub_convex_comb x q₁ q₂ hab
    have hnorm_eq : ‖a • (x - q₁) + b • (x - q₂)‖ = ‖a • (x - q₁)‖ + ‖b • (x - q₂)‖ := by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg ha.le, Real.norm_of_nonneg hb.le, ← hdecomp]
      have hx_id : (a + b) * ‖x‖ = ‖x‖ := by rw [hab, one_mul]
      linarith
    exact mem_line_of_norm_add_eq hq ha hb x hnorm_eq
  have hsupp_pos : 0 < μ (Function.support f) := by
    have hcompl_lt : μ (Function.support f)ᶜ < 1 :=
      lt_of_le_of_lt (measure_mono hzero_sub) (hμ q₁ (q₂ - q₁))
    have hmeas : MeasurableSet (Function.support f) := by
      have hcont : Continuous f := by dsimp [f]; fun_prop
      exact (isOpen_ne_fun hcont continuous_const).measurableSet
    have huniv : μ (Function.support f) + μ (Function.support f)ᶜ = 1 := by
      rw [measure_add_measure_compl hmeas, measure_univ]
    by_contra h0
    rw [not_lt, nonpos_iff_eq_zero] at h0
    rw [h0, zero_add] at huniv
    exact lt_irrefl 1 (huniv ▸ hcompl_lt)
  have hint_pos : 0 < ∫ x, f x ∂μ :=
    (integral_pos_iff_support_of_nonneg_ae (Filter.Eventually.of_forall hf_nonneg) hf_int).mpr
      hsupp_pos
  have hint_eq : ∫ x, f x ∂μ =
      (a * ∫ x, (‖x - q₁‖ - ‖x‖) ∂μ + b * ∫ x, (‖x - q₂‖ - ‖x‖) ∂μ) -
      ∫ x, (‖x - (a • q₁ + b • q₂)‖ - ‖x‖) ∂μ := by
    have h1 := integral_sub (((μ.integrable_norm_sub_sub_norm q₁).const_mul a).add
        ((μ.integrable_norm_sub_sub_norm q₂).const_mul b))
      (μ.integrable_norm_sub_sub_norm (a • q₁ + b • q₂))
    have h2 := integral_add ((μ.integrable_norm_sub_sub_norm q₁).const_mul a)
      ((μ.integrable_norm_sub_sub_norm q₂).const_mul b)
    simp only [Pi.add_apply, integral_const_mul] at h1 h2
    dsimp only [f]
    simp only [smul_eq_mul]
    linarith
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
  linarith

/-- Coercivity of `μ.geometricQuantileObj v` along `Bornology.cobounded E` whenever `‖v‖ < 1`. -/
theorem tendsto_geometricQuantileObj_cobounded {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [OpensMeasurableSpace E]
    (μ : Measure E) [IsProbabilityMeasure μ] {v : E} (hv : ‖v‖ < 1) :
    Tendsto (μ.geometricQuantileObj v) (Bornology.cobounded E) atTop := by
  let ε : ℝ := (1 - ‖v‖) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  have hlim : Tendsto (fun n : ℕ ↦ μ.real (Metric.closedBall (0 : E) n)) atTop (𝓝 1) := by
    have hunion : (⋃ n : ℕ, Metric.closedBall (0 : E) (n : ℝ)) = univ := by
      ext x; simp only [mem_iUnion, Metric.mem_closedBall, dist_zero_right, mem_univ, iff_true]
      exact exists_nat_ge ‖x‖
    have hm : Monotone (fun n : ℕ ↦ Metric.closedBall (0 : E) (n : ℝ)) :=
      fun _ _ hmn ↦ Metric.closedBall_subset_closedBall (by exact_mod_cast hmn)
    have ht := tendsto_measure_iUnion_atTop (μ := μ) hm
    rw [hunion, measure_univ] at ht
    have ht_real : Tendsto (fun n : ℕ ↦ (μ (Metric.closedBall (0 : E) (n : ℝ))).toReal)
        atTop (𝓝 (1 : ℝ≥0∞).toReal) :=
      (ENNReal.continuousAt_toReal ENNReal.one_ne_top).tendsto.comp ht
    simpa [measureReal_def] using ht_real
  obtain ⟨N, hN⟩ := (hlim.eventually (Ioi_mem_nhds (by linarith : 1 - ε / 2 < 1))).exists
  let R : ℝ := N
  let B : Set E := Metric.closedBall (0 : E) R
  have hB_meas : MeasurableSet B := Metric.isClosed_closedBall.measurableSet
  have hB_ge : 1 - ε / 2 ≤ μ.real B := hN.le
  have hB_compl : μ.real B + μ.real Bᶜ = 1 := by
    have huniv : μ B + μ Bᶜ = 1 := by
      rw [measure_add_measure_compl hB_meas, measure_univ]
    have := congrArg ENNReal.toReal huniv
    simpa [measureReal_def, ENNReal.toReal_add (measure_ne_top μ B) (measure_ne_top μ Bᶜ)]
      using this
  have hlower : ∀ q : E, ε * ‖q‖ - 2 * R * μ.real B ≤ μ.geometricQuantileObj v q := by
    intro q
    rw [geometricQuantileObj_apply]
    have hsplit : ∫ x, (‖x - q‖ - ‖x‖) ∂μ =
        ∫ x in B, (‖x - q‖ - ‖x‖) ∂μ + ∫ x in Bᶜ, (‖x - q‖ - ‖x‖) ∂μ :=
      (integral_add_compl hB_meas (μ.integrable_norm_sub_sub_norm q)).symm
    have hB_int : μ.real B * (‖q‖ - 2 * R) ≤ ∫ x in B, (‖x - q‖ - ‖x‖) ∂μ := by
      calc
        μ.real B * (‖q‖ - 2 * R) = ∫ _x in B, (‖q‖ - 2 * R) ∂μ := by simp
        _ ≤ ∫ x in B, (‖x - q‖ - ‖x‖) ∂μ := by
          refine setIntegral_mono_on (integrableOn_const (hs := measure_ne_top μ B))
            (μ.integrable_norm_sub_sub_norm q).integrableOn hB_meas fun x hx ↦ ?_
          rw [Metric.mem_closedBall, dist_zero_right] at hx
          have htri : ‖q‖ ≤ ‖x - q‖ + ‖x‖ := by
            simpa [add_comm] using norm_sub_le x (x - q)
          linarith
    have hBc_int : μ.real Bᶜ * (-‖q‖) ≤ ∫ x in Bᶜ, (‖x - q‖ - ‖x‖) ∂μ := by
      calc
        μ.real Bᶜ * (-‖q‖) = ∫ _x in Bᶜ, (-‖q‖) ∂μ := by simp
        _ ≤ ∫ x in Bᶜ, (‖x - q‖ - ‖x‖) ∂μ := by
          refine setIntegral_mono_on (integrableOn_const (hs := measure_ne_top μ Bᶜ))
            (μ.integrable_norm_sub_sub_norm q).integrableOn hB_meas.compl fun x _ ↦ ?_
          have habs : |‖x - q‖ - ‖x‖| ≤ ‖q‖ := by
            simpa [norm_neg] using abs_norm_sub_norm_le (x - q) x
          linarith [(abs_le.mp habs).1]
    have hinner : ⟪v, q⟫_ℝ ≤ ‖v‖ * ‖q‖ := real_inner_le_norm v q
    have hcoeff : ε ≤ (2 * μ.real B - 1) - ‖v‖ := by dsimp [ε] at hB_ge ⊢; linarith
    have hcomb : ε * ‖q‖ ≤ ((2 * μ.real B - 1) - ‖v‖) * ‖q‖ :=
      mul_le_mul_of_nonneg_right hcoeff (norm_nonneg q)
    have hident : μ.real B * (‖q‖ - 2 * R) + μ.real Bᶜ * (-‖q‖) - ‖v‖ * ‖q‖ =
        ((2 * μ.real B - 1) - ‖v‖) * ‖q‖ - 2 * R * μ.real B := by
      linear_combination -‖q‖ * hB_compl
    linarith
  exact tendsto_atTop_mono hlower
    ((tendsto_norm_cobounded_atTop.const_mul_atTop hε).atTop_add tendsto_const_nhds)

end GeometricQuantileObj

/-! ### 4. Geometric Quantile Existence, Uniqueness, and Equivariance -/

section GeometricQuantile

/-- The `v`-th geometric quantile of `μ` (`v ∈ E`), defined as a global minimizer of
`μ.geometricQuantileObj v` when one exists and `0` otherwise. -/
noncomputable def geometricQuantile {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] (μ : Measure E) (v : E) : E := by
  classical
  exact if h : ∃ q : E, IsMinOn (μ.geometricQuantileObj v) univ q then Classical.choose h else 0

private lemma exists_isMinOn_geometricQuantileObj {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [OpensMeasurableSpace E]
    (μ : Measure E) [IsProbabilityMeasure μ] {v : E} (hv : ‖v‖ < 1) :
    ∃ q : E, IsMinOn (μ.geometricQuantileObj v) univ q := by
  have hcont : Continuous (μ.geometricQuantileObj v) :=
    (μ.lipschitzWith_geometricQuantileObj v).continuous
  have hev := (μ.tendsto_geometricQuantileObj_cobounded hv).eventually (Ici_mem_atTop (1 : ℝ))
  rw [Metric.cobounded_eq_cocompact, Filter.eventually_iff, Filter.mem_cocompact] at hev
  obtain ⟨K, hK_comp, hK_sub⟩ := hev
  let K' : Set E := insert 0 K
  obtain ⟨q₀, _, hq₀_min⟩ := (hK_comp.insert 0).exists_isMinOn ⟨0, mem_insert 0 K⟩
    hcont.continuousOn
  refine ⟨q₀, fun q _ ↦ ?_⟩
  by_cases hq : q ∈ K'
  · exact hq₀_min hq
  · have hq0_le_zero : μ.geometricQuantileObj v q₀ ≤ 0 := by
      simpa using hq₀_min (mem_insert 0 K)
    have h1_le : (1 : ℝ) ≤ μ.geometricQuantileObj v q :=
      hK_sub fun hqK ↦ hq (mem_insert_of_mem 0 hqK)
    exact hq0_le_zero.trans (zero_le_one.trans h1_le)

/-- For any probability measure on a finite-dimensional real inner-product space and any `‖v‖ < 1`,
`μ.geometricQuantile v` is a global minimizer of `μ.geometricQuantileObj v`. -/
theorem isMinOn_geometricQuantile {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [OpensMeasurableSpace E]
    (μ : Measure E) [IsProbabilityMeasure μ] {v : E} (hv : ‖v‖ < 1) :
    IsMinOn (μ.geometricQuantileObj v) univ (μ.geometricQuantile v) := by
  have hex := exists_isMinOn_geometricQuantileObj μ hv
  simp only [geometricQuantile, hex, ↓reduceDIte]
  exact Classical.choose_spec hex

/-- `μ.geometricQuantile v` attains the global minimum value of `μ.geometricQuantileObj v`. -/
theorem geometricQuantileObj_geometricQuantile_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [OpensMeasurableSpace E]
    (μ : Measure E) [IsProbabilityMeasure μ] {v : E} (hv : ‖v‖ < 1) (q : E) :
    μ.geometricQuantileObj v (μ.geometricQuantile v) ≤ μ.geometricQuantileObj v q :=
  (μ.isMinOn_geometricQuantile hv) (mem_univ q)

/-- Uniqueness of the geometric quantile: under `NotSupportedOnLine`, every global minimizer of
`μ.geometricQuantileObj v` (`‖v‖ < 1`) equals `μ.geometricQuantile v`. -/
theorem eq_geometricQuantile_of_isMinOn {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {μ : Measure E} [IsProbabilityMeasure μ] (hμ : μ.NotSupportedOnLine)
    {v q : E} (hv : ‖v‖ < 1) (hq : IsMinOn (μ.geometricQuantileObj v) univ q) :
    q = μ.geometricQuantile v := by
  by_contra hne
  have hstrict := (μ.strictConvexOn_geometricQuantileObj hμ v).2 (mem_univ q)
    (mem_univ (μ.geometricQuantile v)) hne (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have h1 : μ.geometricQuantileObj v (μ.geometricQuantile v) ≤
      μ.geometricQuantileObj v ((1 / 2 : ℝ) • q + (1 / 2 : ℝ) • μ.geometricQuantile v) :=
    (μ.isMinOn_geometricQuantile hv) (mem_univ _)
  have h2 : μ.geometricQuantileObj v q ≤ μ.geometricQuantileObj v (μ.geometricQuantile v) :=
    hq (mem_univ _)
  simp only [smul_eq_mul] at hstrict
  linarith

/-- Similarity equivariance of geometric quantiles under positive scaling `0 < c`, linear
isometry `L : E ≃ₗᵢ[ℝ] E`, and translation `b : E`. -/
theorem geometricQuantile_map_affine_isometry {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [IsProbabilityMeasure μ] (hμ : μ.NotSupportedOnLine)
    {c : ℝ} (hc : 0 < c) (L : E ≃ₗᵢ[ℝ] E) (b v : E) (hv : ‖v‖ < 1) :
    (μ.map (fun x ↦ c • L x + b)).geometricQuantile v =
      c • L (μ.geometricQuantile (L.symm v)) + b := by
  let T : E → E := fun x ↦ c • L x + b
  have hT_meas : Measurable T :=
    ((continuous_const.smul L.continuous).add continuous_const).measurable
  let μ' : Measure E := μ.map T
  have hμ'_prob : IsProbabilityMeasure μ' :=
    ⟨by rw [Measure.map_apply hT_meas MeasurableSet.univ, preimage_univ, measure_univ]⟩
  have hμ'_line : μ'.NotSupportedOnLine := hμ.map_affine_isometry hc L b
  have hLv : ‖L.symm v‖ < 1 := by simpa using hv
  let C₀ : ℝ := ∫ x, (c * ‖x‖ - ‖c • L x + b‖) ∂μ - ⟪v, b⟫_ℝ
  have hobj_eq : ∀ y : E,
      μ'.geometricQuantileObj v (c • L y + b) = c * μ.geometricQuantileObj (L.symm v) y + C₀ := by
    intro y
    rw [geometricQuantileObj_apply, geometricQuantileObj_apply]
    have hint_map : ∫ z, (‖z - (c • L y + b)‖ - ‖z‖) ∂μ' =
        ∫ x, (‖(c • L x + b) - (c • L y + b)‖ - ‖c • L x + b‖) ∂μ :=
      integral_map hT_meas.aemeasurable
        (μ'.integrable_norm_sub_sub_norm (c • L y + b)).aestronglyMeasurable
    have hint_shift : Integrable (fun x : E ↦ c * ‖x‖ - ‖c • L x + b‖) μ := by
      refine (integrable_const ‖b‖).mono'
        ((continuous_const.mul continuous_norm).sub
          ((continuous_const.smul L.continuous).add continuous_const).norm).aestronglyMeasurable
        (Filter.Eventually.of_forall fun x ↦ ?_)
      rw [Real.norm_eq_abs]
      have hnorm_cLx : ‖c • L x‖ = c * ‖x‖ := by
        rw [norm_smul, Real.norm_of_nonneg hc.le, L.norm_map]
      calc
        |c * ‖x‖ - ‖c • L x + b‖| = |‖c • L x‖ - ‖c • L x + b‖| := by rw [hnorm_cLx]
        _ ≤ ‖(c • L x) - (c • L x + b)‖ := abs_norm_sub_norm_le _ _
        _ = ‖b‖ := by simp [norm_neg]
    have hpoint : ∀ x : E,
        ‖(c • L x + b) - (c • L y + b)‖ - ‖c • L x + b‖ =
          c * (‖x - y‖ - ‖x‖) + (c * ‖x‖ - ‖c • L x + b‖) := by
      intro x
      have hsub : (c • L x + b) - (c • L y + b) = c • L (x - y) := by
        rw [map_sub, smul_sub]; abel
      rw [hsub, norm_smul, Real.norm_of_nonneg hc.le, L.norm_map]
      ring
    rw [hint_map]
    simp_rw [hpoint]
    rw [integral_add ((μ.integrable_norm_sub_sub_norm y).const_mul c) hint_shift,
      integral_const_mul, inner_add_right, real_inner_smul_right,
      ← L.inner_map_map (L.symm v) y, L.apply_symm_apply]
    dsimp [C₀]
    ring
  symm
  refine eq_geometricQuantile_of_isMinOn hμ'_line hv fun q _ ↦ ?_
  let y : E := c⁻¹ • L.symm (q - b)
  have hq_eq : q = c • L y + b := by
    dsimp [y]
    rw [map_smul, L.apply_symm_apply, smul_inv_smul₀ hc.ne', sub_add_cancel]
  change μ'.geometricQuantileObj v (c • L (μ.geometricQuantile (L.symm v)) + b) ≤
    μ'.geometricQuantileObj v q
  rw [hq_eq, hobj_eq, hobj_eq]
  have hmin_y := μ.geometricQuantileObj_geometricQuantile_le hLv y
  nlinarith

/-- Translation equivariance of geometric quantiles. -/
theorem geometricQuantile_map_add_right {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [IsProbabilityMeasure μ] (hμ : μ.NotSupportedOnLine)
    (b v : E) (hv : ‖v‖ < 1) :
    (μ.map (fun x ↦ x + b)).geometricQuantile v = μ.geometricQuantile v + b := by
  have h := μ.geometricQuantile_map_affine_isometry hμ zero_lt_one
    (LinearIsometryEquiv.refl ℝ E) b v hv
  simp only [one_smul, LinearIsometryEquiv.coe_refl, id_eq] at h
  have hrefl : (LinearIsometryEquiv.refl ℝ E).symm v = v := rfl
  rwa [hrefl] at h

end GeometricQuantile

/-! ### 5. Spatial-Sign Expectation and First-Order Optimality Characterization -/

section SpatialSignExpectation

/-- The spatial-sign expectation `q ↦ ∫ x, spatialSign (x - q) ∂μ` of a measure `μ`. -/
@[expose] noncomputable def spatialSignExpectation {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace E] (μ : Measure E) (q : E) : E :=
  ∫ x, spatialSign (x - q) ∂μ

/-- Evaluation formula for `spatialSignExpectation`. -/
theorem spatialSignExpectation_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] (μ : Measure E) (q : E) :
    μ.spatialSignExpectation q = ∫ x, spatialSign (x - q) ∂μ := rfl

/-- `x ↦ spatialSign (x - q)` is Bochner integrable for any finite Borel measure on a
second-countable normed space. -/
theorem integrable_spatialSign_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (μ : Measure E) [IsFiniteMeasure μ] (q : E) :
    Integrable (fun x : E ↦ spatialSign (x - q)) μ := by
  have hmeas : Measurable (fun x : E ↦ spatialSign (x - q)) :=
    measurable_spatialSign.comp (continuous_id.sub continuous_const).measurable
  exact (integrable_const (1 : ℝ)).mono' hmeas.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x ↦ norm_spatialSign_le_one (x - q))

/-- For any singleton-null finite Borel measure on a second-countable normed space,
`μ.spatialSignExpectation` is continuous everywhere. -/
theorem continuous_spatialSignExpectation {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (μ : Measure E) [IsFiniteMeasure μ] [NullSingletonClass μ] :
    Continuous (μ.spatialSignExpectation) := by
  refine continuous_iff_seqContinuous.mpr fun qn q hqn ↦ ?_
  simp only [spatialSignExpectation_apply]
  refine tendsto_integral_of_dominated_convergence (fun _ : E ↦ (1 : ℝ))
    (fun n ↦ (μ.integrable_spatialSign_sub (qn n)).aestronglyMeasurable)
    (integrable_const (1 : ℝ))
    (fun n ↦ Filter.Eventually.of_forall fun x ↦ norm_spatialSign_le_one (x - qn n)) ?_
  have hae : ∀ᵐ x ∂μ, x ≠ q := ae_iff.mpr (by simp)
  filter_upwards [hae] with x hxq
  have hcont_at : ContinuousAt (spatialSign : E → E) (x - q) :=
    continuousOn_spatialSign.continuousAt
      (isOpen_compl_singleton.mem_nhds (sub_ne_zero.mpr hxq))
  exact hcont_at.tendsto.comp (tendsto_const_nhds.sub hqn)

/-- Fréchet differentiability of `μ.geometricQuantileObj v` at every point `q` under a
singleton-null probability measure, with derivative
`-innerSL ℝ (μ.spatialSignExpectation q + v)`. -/
theorem hasFDerivAt_geometricQuantileObj {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] (μ : Measure E) [IsProbabilityMeasure μ]
    [NullSingletonClass μ] (v q : E) :
    HasFDerivAt (μ.geometricQuantileObj v)
      (-innerSL ℝ (μ.spatialSignExpectation q + v)) q := by
  let Φ : E → ℝ := fun y ↦ ∫ x, (‖x - y‖ - ‖x‖) ∂μ
  have hΦ : HasFDerivAt Φ (-innerSL ℝ (μ.spatialSignExpectation q)) q := by
    rw [hasFDerivAt_iff_tendsto]
    refine tendsto_nhds_iff_seq_tendsto.mpr fun yn hyn ↦ ?_
    let R : ℕ → E → ℝ := fun n x ↦
      ‖yn n - q‖⁻¹ * (‖x - yn n‖ - ‖x - q‖ + ⟪spatialSign (x - q), yn n - q⟫_ℝ)
    have hR_eq : ∀ n : ℕ, ‖yn n - q‖⁻¹ *
        ‖Φ (yn n) - Φ q - (-innerSL ℝ (μ.spatialSignExpectation q)) (yn n - q)‖ =
        |∫ x, R n x ∂μ| := by
      intro n
      have h1 : Φ (yn n) - Φ q = ∫ x, (‖x - yn n‖ - ‖x - q‖) ∂μ := by
        dsimp [Φ]
        rw [← integral_sub (μ.integrable_norm_sub_sub_norm (yn n))
          (μ.integrable_norm_sub_sub_norm q)]
        exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by ring)
      have h2 : (-innerSL ℝ (μ.spatialSignExpectation q)) (yn n - q) =
          -(∫ x, ⟪spatialSign (x - q), yn n - q⟫_ℝ ∂μ) := by
        rw [_root_.neg_apply, innerSL_apply_apply, spatialSignExpectation_apply]
        have hcomm := (innerSLFlip ℝ (yn n - q)).integral_comp_comm
          (μ.integrable_spatialSign_sub q)
        exact congrArg Neg.neg hcomm.symm
      have h3 : Φ (yn n) - Φ q - (-innerSL ℝ (μ.spatialSignExpectation q)) (yn n - q) =
          ∫ x, (‖x - yn n‖ - ‖x - q‖ + ⟪spatialSign (x - q), yn n - q⟫_ℝ) ∂μ := by
        have h_int1 : Integrable (fun x : E ↦ ‖x - yn n‖ - ‖x - q‖) μ :=
          ((μ.integrable_norm_sub_sub_norm (yn n)).sub (μ.integrable_norm_sub_sub_norm q)).congr
            (Filter.Eventually.of_forall fun _ ↦ by simp only [Pi.sub_apply]; ring)
        have h_int2 : Integrable (fun x : E ↦ ⟪spatialSign (x - q), yn n - q⟫_ℝ) μ :=
          (innerSLFlip ℝ (yn n - q)).integrable_comp (μ.integrable_spatialSign_sub q)
        rw [h1, h2, sub_neg_eq_add, ← integral_add h_int1 h_int2]
      rw [h3, integral_const_mul, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
    refine (tendsto_congr hR_eq).mpr ?_
    have htend_int : Tendsto (fun n ↦ ∫ x, R n x ∂μ) atTop (𝓝 0) := by
      rw [← integral_zero E ℝ]
      refine tendsto_integral_of_dominated_convergence (fun _ : E ↦ (2 : ℝ))
        (fun n ↦ ?_) (integrable_const (2 : ℝ)) (fun n ↦ ?_) ?_
      · exact (((((μ.integrable_norm_sub_sub_norm (yn n)).sub
            (μ.integrable_norm_sub_sub_norm q)).congr
            (Filter.Eventually.of_forall fun _ ↦ by simp only [Pi.sub_apply]; ring)).add
          ((innerSLFlip ℝ (yn n - q)).integrable_comp
            (μ.integrable_spatialSign_sub q))).const_mul _).aestronglyMeasurable
      · refine Filter.Eventually.of_forall fun x ↦ ?_
        dsimp [R]
        rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
        by_cases hyn_eq : yn n = q
        · simp [hyn_eq]
        · have hne_n : ‖yn n - q‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hyn_eq)
          have htri1 : |‖x - yn n‖ - ‖x - q‖| ≤ ‖yn n - q‖ := by
            simpa [norm_sub_rev] using abs_norm_sub_norm_le (x - yn n) (x - q)
          have htri2 : |⟪spatialSign (x - q), yn n - q⟫_ℝ| ≤ ‖yn n - q‖ :=
            (abs_real_inner_le_norm _ _).trans
              (mul_le_of_le_one_left (norm_nonneg _) (norm_spatialSign_le_one _))
          calc
            ‖yn n - q‖⁻¹ * |‖x - yn n‖ - ‖x - q‖ + ⟪spatialSign (x - q), yn n - q⟫_ℝ| ≤
                ‖yn n - q‖⁻¹ * (|‖x - yn n‖ - ‖x - q‖| +
                  |⟪spatialSign (x - q), yn n - q⟫_ℝ|) :=
              mul_le_mul_of_nonneg_left (abs_add_le _ _) (inv_nonneg.mpr (norm_nonneg _))
            _ ≤ ‖yn n - q‖⁻¹ * (‖yn n - q‖ + ‖yn n - q‖) :=
              mul_le_mul_of_nonneg_left (add_le_add htri1 htri2) (inv_nonneg.mpr (norm_nonneg _))
            _ = 2 := by rw [← two_mul, mul_left_comm, inv_mul_cancel₀ hne_n, mul_one]
      · have hae : ∀ᵐ x ∂μ, x ≠ q := ae_iff.mpr (by simp)
        filter_upwards [hae] with x hxq
        have hsub_ne : x - q ≠ 0 := sub_ne_zero.mpr hxq
        have hnorm_deriv : HasFDerivAt (fun y : E ↦ ‖x - y‖)
            (-innerSL ℝ (spatialSign (x - q))) q := by
          have h1 := (TauCeti.hasFDerivAt_norm_of_ne hsub_ne).comp q
            ((hasFDerivAt_const x q).sub (hasFDerivAt_id q))
          convert h1 using 1
          · ext y; rfl
          · refine ContinuousLinearMap.ext fun w ↦ ?_
            simp [spatialSign_apply_of_ne_zero hsub_ne]
        have hlim_x := (hasFDerivAt_iff_tendsto.mp hnorm_deriv).comp hyn
        have ht_x : Tendsto (fun n ↦ |R n x|) atTop (𝓝 0) := by
          refine hlim_x.congr fun n ↦ ?_
          dsimp [R, Function.comp_def]
          simp only [_root_.neg_apply, innerSL_apply_apply,
            abs_mul, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), sub_neg_eq_add]
        exact tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa [Real.norm_eq_abs] using ht_x)
    have habs := htend_int.abs
    rwa [abs_zero] at habs
  have hsum : HasFDerivAt (fun y : E ↦ Φ y + (-innerSL ℝ v) y)
      (-innerSL ℝ (μ.spatialSignExpectation q) + -innerSL ℝ v) q :=
    hΦ.add (-innerSL ℝ v).hasFDerivAt
  have hfun : (μ.geometricQuantileObj v) = fun y : E ↦ Φ y + (-innerSL ℝ v) y := by
    ext y
    simp [geometricQuantileObj_apply, Φ, sub_eq_add_neg]
  have hderiv : -innerSL ℝ (μ.spatialSignExpectation q + v) =
      -innerSL ℝ (μ.spatialSignExpectation q) + -innerSL ℝ v := by
    ext w
    simp only [_root_.neg_apply, innerSL_apply_apply, inner_add_left, add_apply]
    ring
  rw [hfun, hderiv]
  exact hsum

/-- Under a singleton-null probability measure not supported on any line, the spatial-sign
expectation has norm strictly less than `1` everywhere. -/
theorem norm_spatialSignExpectation_lt_one {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {μ : Measure E} [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (hμ : μ.NotSupportedOnLine) (q : E) :
    ‖μ.spatialSignExpectation q‖ < 1 := by
  have hle : ‖μ.spatialSignExpectation q‖ ≤ 1 := by
    rw [spatialSignExpectation_apply]
    calc
      ‖∫ x, spatialSign (x - q) ∂μ‖ ≤ ∫ x, ‖spatialSign (x - q)‖ ∂μ :=
        norm_integral_le_integral_norm _
      _ ≤ ∫ _x : E, (1 : ℝ) ∂μ :=
        integral_mono (μ.integrable_spatialSign_sub q).norm (integrable_const (1 : ℝ))
          fun x ↦ norm_spatialSign_le_one _
      _ = 1 := by simp
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  let u : E := μ.spatialSignExpectation q
  have hu_norm : ‖u‖ = 1 := heq
  let g : E → ℝ := fun x ↦ 1 - ⟪u, spatialSign (x - q)⟫_ℝ
  have hg_nonneg : ∀ x : E, 0 ≤ g x := fun x ↦ by
    dsimp [g]
    have hcs : ⟪u, spatialSign (x - q)⟫_ℝ ≤ 1 :=
      (real_inner_le_norm _ _).trans (by
        rw [hu_norm, one_mul]
        exact norm_spatialSign_le_one _)
    linarith
  have hg_int : Integrable g μ :=
    (integrable_const (1 : ℝ)).sub ((innerSL ℝ u).integrable_comp (μ.integrable_spatialSign_sub q))
  have hg_zero : ∫ x, g x ∂μ = 0 := by
    change ∫ x, (1 - (innerSL ℝ u) (spatialSign (x - q))) ∂μ = 0
    rw [integral_sub (integrable_const (1 : ℝ))
      ((innerSL ℝ u).integrable_comp (μ.integrable_spatialSign_sub q))]
    have hcomm := (innerSL ℝ u).integral_comp_comm (μ.integrable_spatialSign_sub q)
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul, innerSL_apply_apply] at hcomm ⊢
    rw [hcomm]
    change 1 - ⟪u, u⟫_ℝ = 0
    rw [real_inner_self_eq_norm_sq, hu_norm]
    norm_num
  have hae_eq : ∀ᵐ x ∂μ, ⟪u, spatialSign (x - q)⟫_ℝ = 1 := by
    have h0 := (integral_eq_zero_iff_of_nonneg_ae
      (Filter.Eventually.of_forall hg_nonneg) hg_int).mp hg_zero
    filter_upwards [h0] with x hx
    dsimp [g] at hx
    linarith
  have hae_ne : ∀ᵐ x ∂μ, x ≠ q := ae_iff.mpr (by simp)
  let L : Set E := {x | ∃ t : ℝ, x = q + t • u}
  have hae_line : ∀ᵐ x ∂μ, x ∈ L := by
    filter_upwards [hae_eq, hae_ne] with x hinner hxq
    let w : E := spatialSign (x - q)
    have hw_norm : ‖w‖ = 1 := norm_spatialSign_of_ne_zero (sub_ne_zero.mpr hxq)
    have hwu : w = u := by
      rw [← sub_eq_zero, ← norm_eq_zero, ← sq_eq_zero_iff, norm_sub_sq_real, hw_norm, hu_norm,
        real_inner_comm]
      linarith
    have hw_def : ‖x - q‖⁻¹ • (x - q) = u := by
      rw [← spatialSign_apply_of_ne_zero (sub_ne_zero.mpr hxq)]
      exact hwu
    have hxq_eq : x - q = ‖x - q‖ • u := by
      calc
        x - q = ‖x - q‖ • (‖x - q‖⁻¹ • (x - q)) :=
          (smul_inv_smul₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxq)) _).symm
        _ = ‖x - q‖ • u := by rw [hw_def]
    have hadd_q : (x - q) + q = (‖x - q‖ • u) + q := congrArg (· + q) hxq_eq
    refine ⟨‖x - q‖, ?_⟩
    exact (sub_add_cancel x q).symm.trans (hadd_q.trans (add_comm _ _))
  have hL_compl : μ Lᶜ = 0 := ae_iff.mp hae_line
  have huniv : μ L + μ Lᶜ = 1 := by
    rw [measure_add_measure_compl (isClosed_affineLine q u).measurableSet, measure_univ]
  rw [hL_compl, add_zero] at huniv
  have hμ_qu : μ L < 1 := hμ q u
  rw [huniv] at hμ_qu
  exact lt_irrefl 1 hμ_qu

private lemma isMinOn_of_convexOn_of_hasFDerivAt_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : E → ℝ} (hconv : ConvexOn ℝ univ f) {q : E}
    (hf : HasFDerivAt f (0 : E →L[ℝ] ℝ) q) : IsMinOn f univ q := by
  intro y _
  let g : ℝ → ℝ := fun t ↦ f (q + t • (y - q))
  have hg_deriv : HasDerivAt g 0 0 := by
    have hline : HasDerivAt (fun t : ℝ ↦ q + t • (y - q)) ((1 : ℝ) • (y - q)) 0 :=
      ((hasDerivAt_id (0 : ℝ)).smul_const (y - q)).const_add q
    rw [one_smul] at hline
    have hf' : HasFDerivAt f (0 : E →L[ℝ] ℝ) (q + (0 : ℝ) • (y - q)) := by simpa using hf
    have hcomp : HasDerivAt (fun t : ℝ ↦ f (q + t • (y - q))) ((0 : E →L[ℝ] ℝ) (y - q)) 0 :=
      hf'.comp_hasDerivAt 0 hline
    rw [zero_apply] at hcomp
    exact hcomp
  have htend : Tendsto (fun t : ℝ ↦ (f (q + t • (y - q)) - f q) / t) (𝓝[>] 0) (𝓝 0) := by
    have hslope := hg_deriv.tendsto_slope_zero.mono_left
      (nhdsWithin_mono 0 (s := Ioi 0) fun _ hx ↦ ne_of_gt hx)
    refine hslope.congr fun t ↦ ?_
    dsimp [g]
    simp [div_eq_inv_mul]
  have hslope_le : ∀ᶠ t : ℝ in 𝓝[>] 0, (f (q + t • (y - q)) - f q) / t ≤ f y - f q := by
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with t ht
    have hpt : q + t • (y - q) = (1 - t) • q + t • y := by
      rw [sub_smul, one_smul, smul_sub]; abel
    have ha : 0 ≤ 1 - t := sub_nonneg.mpr ht.2.le
    have hcx := hconv.2 (mem_univ q) (mem_univ y) ha ht.1.le (sub_add_cancel 1 t)
    simp only [smul_eq_mul] at hcx
    rw [hpt, div_le_iff₀ ht.1]
    linarith
  have hlim_le : 0 ≤ f y - f q := le_of_tendsto_of_tendsto htend tendsto_const_nhds hslope_le
  exact sub_nonneg.mp hlim_le

/-- **Chaudhuri (1996) / Girard–Stupfler (2017) first-order spatial-sign characterization**:
for a singleton-null probability measure not supported on any line and `‖v‖ < 1`, a point `q`
equals `μ.geometricQuantile v` if and only if `μ.spatialSignExpectation q = -v`. -/
theorem eq_geometricQuantile_iff_spatialSignExpectation_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [IsProbabilityMeasure μ] [NullSingletonClass μ] (hμ : μ.NotSupportedOnLine)
    {v q : E} (hv : ‖v‖ < 1) :
    q = μ.geometricQuantile v ↔ μ.spatialSignExpectation q = -v := by
  constructor
  · rintro rfl
    have hmin := μ.isMinOn_geometricQuantile hv
    have hf := μ.hasFDerivAt_geometricQuantileObj v (μ.geometricQuantile v)
    have hf0 := (hmin.isLocalMin univ_mem).hasFDerivAt_eq_zero hf
    have h0 : innerSL ℝ (μ.spatialSignExpectation (μ.geometricQuantile v) + v) = 0 :=
      neg_eq_zero.mp hf0
    have hinner := congrArg (fun L : E →L[ℝ] ℝ ↦
      L (μ.spatialSignExpectation (μ.geometricQuantile v) + v)) h0
    rw [innerSL_apply_apply, zero_apply, inner_self_eq_zero, add_eq_zero_iff_eq_neg] at hinner
    exact hinner
  · intro heq
    have hf := μ.hasFDerivAt_geometricQuantileObj v q
    rw [heq, neg_add_cancel, map_zero, neg_zero] at hf
    exact μ.eq_geometricQuantile_of_isMinOn hμ hv
      (isMinOn_of_convexOn_of_hasFDerivAt_zero (μ.convexOn_geometricQuantileObj v) hf)

/-- The spatial-sign expectation evaluated at `μ.geometricQuantile v` equals `-v`. -/
theorem spatialSignExpectation_geometricQuantile {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [IsProbabilityMeasure μ] [NullSingletonClass μ] (hμ : μ.NotSupportedOnLine)
    {v : E} (hv : ‖v‖ < 1) :
    μ.spatialSignExpectation (μ.geometricQuantile v) = -v :=
  (μ.eq_geometricQuantile_iff_spatialSignExpectation_eq hμ hv).mp rfl

/-- **Konen–Paindaveine (2022) central quantile region identity**: for every `0 ≤ α < 1`, the
sublevel set `{q | ‖μ.spatialSignExpectation q‖ ≤ α}` coincides with the union of geometric
quantiles `{μ.geometricQuantile (β • u) | β ∈ [0, α], u ∈ S^{E}}`. -/
theorem setOf_norm_spatialSignExpectation_le_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
    [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [IsProbabilityMeasure μ] [NullSingletonClass μ] (hμ : μ.NotSupportedOnLine)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    {q : E | ‖μ.spatialSignExpectation q‖ ≤ α} =
      {q : E | ∃ β ∈ Icc (0 : ℝ) α, ∃ u : Metric.sphere (0 : E) 1,
        q = μ.geometricQuantile (β • (u : E))} := by
  ext q
  simp only [mem_ofPred_eq, mem_Icc]
  constructor
  · intro hq
    let s : E := μ.spatialSignExpectation q
    have hs_le : ‖s‖ ≤ α := hq
    have hs_lt1 : ‖s‖ < 1 := lt_of_le_of_lt hs_le hα1
    by_cases hs0 : s = 0
    · obtain ⟨e, he⟩ := exists_ne (0 : E)
      let u : Metric.sphere (0 : E) 1 := ⟨‖e‖⁻¹ • e, by
        simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr he)]⟩
      refine ⟨0, ⟨le_rfl, hα0⟩, u, ?_⟩
      simp only [zero_smul]
      refine (μ.eq_geometricQuantile_iff_spatialSignExpectation_eq hμ (by simp)).mpr ?_
      change s = -0
      simp [hs0]
    · let u : Metric.sphere (0 : E) 1 := ⟨-spatialSign s, by
        simp [norm_spatialSign_of_ne_zero hs0]⟩
      refine ⟨‖s‖, ⟨norm_nonneg s, hs_le⟩, u, ?_⟩
      have hvec : ‖s‖ • (u : E) = -s := by
        dsimp [u]
        rw [smul_neg, spatialSign_apply_of_ne_zero hs0,
          smul_inv_smul₀ (norm_ne_zero_iff.mpr hs0)]
      rw [hvec]
      have hneg_lt : ‖-s‖ < 1 := by simpa using hs_lt1
      refine (μ.eq_geometricQuantile_iff_spatialSignExpectation_eq hμ hneg_lt).mpr ?_
      simp [s]
  · rintro ⟨β, ⟨hβ0, hβα⟩, u, rfl⟩
    have hv_norm : ‖β • (u : E)‖ = β := by
      rw [norm_smul, Real.norm_of_nonneg hβ0, mem_sphere_zero_iff_norm.mp u.2, mul_one]
    have hv_lt1 : ‖β • (u : E)‖ < 1 := by linarith
    rw [μ.spatialSignExpectation_geometricQuantile hμ hv_lt1, norm_neg, hv_norm]
    exact hβα

end SpatialSignExpectation

/-! ### 6. Standard Gaussian Benchmarks -/

section GaussianBenchmarks

private lemma nullSingletonClass_stdGaussian {ι : Type*} [Fintype ι] [Nonempty ι] :
    NullSingletonClass (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ ι)) := by
  rw [TauCeti.Probability.stdGaussian_eq_withDensity]
  refine ⟨fun x ↦ ?_⟩
  rw [withDensity_apply _ (measurableSet_singleton x)]
  exact setLIntegral_measure_zero _ _ (measure_singleton x)

/-- On `EuclideanSpace ℝ ι` with `2 ≤ Fintype.card ι`, the standard Gaussian measure is not
supported on any affine line. -/
theorem notSupportedOnLine_stdGaussian {ι : Type*} [Fintype ι] (hcard : 2 ≤ Fintype.card ι) :
    (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ ι)).NotSupportedOnLine :=
  NotSupportedOnLine.of_support_eq_univ hcard (TauCeti.Probability.support_stdGaussian _)

/-- By central symmetry, the spatial-sign expectation of `ProbabilityTheory.stdGaussian` vanishes
at the origin. -/
theorem spatialSignExpectation_stdGaussian_zero {ι : Type*} [Fintype ι] :
    (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ ι)).spatialSignExpectation 0 = 0 := by
  let γ := ProbabilityTheory.stdGaussian (EuclideanSpace ℝ ι)
  have hneg_map : γ.map Neg.neg = γ := by
    simpa using ProbabilityTheory.stdGaussian_map (LinearIsometryEquiv.neg ℝ)
  have hint_neg :
      Integrable (fun x : EuclideanSpace ℝ ι ↦ spatialSign (x - 0)) (γ.map Neg.neg) := by
    rw [hneg_map]
    exact γ.integrable_spatialSign_sub 0
  have hneg_eq : γ.spatialSignExpectation 0 = -(γ.spatialSignExpectation 0) := by
    rw [spatialSignExpectation_apply]
    calc
      ∫ x, spatialSign (x - 0) ∂γ = ∫ x, spatialSign (x - 0) ∂(γ.map Neg.neg) := by rw [hneg_map]
      _ = ∫ x, spatialSign (-x - 0) ∂γ :=
        integral_map measurable_neg.aemeasurable hint_neg.aestronglyMeasurable
      _ = ∫ x, (-spatialSign (x - 0)) ∂γ :=
        integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by simp)
      _ = -(∫ x, spatialSign (x - 0) ∂γ) := integral_neg _
  have h2 : (2 : ℝ) • γ.spatialSignExpectation 0 = 0 := by
    rw [two_smul]
    exact add_eq_zero_iff_eq_neg.mpr hneg_eq
  exact (smul_eq_zero.mp h2).resolve_left (by norm_num)

/-- On `EuclideanSpace ℝ ι` with `2 ≤ Fintype.card ι`, the origin `0` is the geometric median
(`v = 0`) of `ProbabilityTheory.stdGaussian`. -/
theorem geometricQuantile_stdGaussian_zero {ι : Type*} [Fintype ι] (hcard : 2 ≤ Fintype.card ι) :
    (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ ι)).geometricQuantile 0 = 0 := by
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  have : NullSingletonClass (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ ι)) :=
    nullSingletonClass_stdGaussian
  symm
  refine ((ProbabilityTheory.stdGaussian
    (EuclideanSpace ℝ ι)).eq_geometricQuantile_iff_spatialSignExpectation_eq
    (notSupportedOnLine_stdGaussian hcard) (by simp)).mpr ?_
  simp [spatialSignExpectation_stdGaussian_zero]

/-- On `EuclideanSpace ℝ (Fin 2)`, the origin `0` is the spatial median (`v = 0`) of
`ProbabilityTheory.stdGaussian`. -/
theorem geometricQuantile_stdGaussian_fin_two_zero :
    (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin 2))).geometricQuantile 0 = 0 := by
  have hcard : 2 ≤ Fintype.card (Fin 2) := by simp
  exact geometricQuantile_stdGaussian_zero hcard

/-- On `EuclideanSpace ℝ (Fin 2)`, `0` is the unique global minimizer of the spatial median
objective for `ProbabilityTheory.stdGaussian`. -/
theorem eq_zero_of_isMinOn_geometricQuantileObj_stdGaussian_fin_two
    {q : EuclideanSpace ℝ (Fin 2)}
    (hq : IsMinOn
      ((ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin 2))).geometricQuantileObj 0)
      Set.univ q) :
    q = 0 := by
  have hcard : 2 ≤ Fintype.card (Fin 2) := by simp
  rw [← geometricQuantile_stdGaussian_fin_two_zero]
  exact eq_geometricQuantile_of_isMinOn (notSupportedOnLine_stdGaussian hcard) (by simp) hq

end GaussianBenchmarks

end Measure

end MeasureTheory
