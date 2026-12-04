module

public import PaperLib.Statistics.ExponentialFamily.Basic
public import Mathlib.InformationTheory.KullbackLeibler.Basic

import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue
import Mathlib.Topology.Order.IntermediateValue

/-!
# Single-Parameter Exponential Families and Kullback–Leibler Geometry

Canonical single-parameter exponential families (SPEFs) on $\mathbb{R}$ with base measure $\nu$,
nonnegative measurable carrier density $a : \mathbb{R} \to \mathbb{R}$, and identity sufficient
statistic $T(x) = x$, built as the $q = 1$ specialization of
`PaperLib.Statistics.ExponentialFamily.Basic`.

All results are proved under standard Lean axioms.

## Main declarations

- Core 1D SPEF definitions and normalization: `ProbabilityTheory.spefStat`,
  `ProbabilityTheory.spefPartitionFn`, `ProbabilityTheory.spefLogPartition`,
  `ProbabilityTheory.spefNaturalDomain`, `ProbabilityTheory.convex_spefNaturalDomain`,
  `ProbabilityTheory.spefMeasure`, `ProbabilityTheory.spefMean`, `ProbabilityTheory.spefVar`,
  `ProbabilityTheory.IsMinimalSPEF`, `ProbabilityTheory.isProbabilityMeasure_spefMeasure`.
- Derivatives, convexity, strict monotonicity, and inverse mean map:
  `ProbabilityTheory.hasDerivAt_spefLogPartition`, `ProbabilityTheory.hasDerivAt_spefMean`,
  `ProbabilityTheory.continuousOn_spefMean`, `ProbabilityTheory.spefVar_nonneg`,
  `ProbabilityTheory.spefVar_pos`, `ProbabilityTheory.strictMonoOn_spefMean`,
  `ProbabilityTheory.convexOn_spefLogPartition`,
  `ProbabilityTheory.strictConvexOn_spefLogPartition`, `ProbabilityTheory.spefMeanDomain`,
  `ProbabilityTheory.convex_spefMeanDomain`, `ProbabilityTheory.isOpen_spefMeanDomain`,
  `ProbabilityTheory.spefThetaOfMean`, `ProbabilityTheory.spefThetaOfMean_mem`,
  `ProbabilityTheory.spefMean_spefThetaOfMean`, `ProbabilityTheory.spefThetaOfMean_spefMean`,
  `ProbabilityTheory.strictMonoOn_spefThetaOfMean`,
  `ProbabilityTheory.continuousAt_spefThetaOfMean`,
  `ProbabilityTheory.continuousOn_spefThetaOfMean`,
  `ProbabilityTheory.hasDerivAt_spefThetaOfMean`.
- Kullback–Leibler divergence in natural and mean parameterizations:
  `ProbabilityTheory.spefKLParam`, `ProbabilityTheory.spefKL`,
  `ProbabilityTheory.klDiv_spefMeasure_eq`, `ProbabilityTheory.spefKLParam_self`,
  `ProbabilityTheory.spefKL_self`, `ProbabilityTheory.spefKLParam_nonneg`,
  `ProbabilityTheory.spefKL_nonneg`, `ProbabilityTheory.spefKLParam_eq_zero_iff`,
  `ProbabilityTheory.spefKL_eq_zero_iff`, `ProbabilityTheory.spefKL_pos_iff`,
  `ProbabilityTheory.hasDerivAt_spefKL_left`, `ProbabilityTheory.hasDerivAt_spefKL_right`,
  `ProbabilityTheory.strictAntiOn_spefKL_right`, `ProbabilityTheory.strictMonoOn_spefKL_right`.
- Unit-variance Gaussian location witness:
  `ProbabilityTheory.spefNaturalDomain_gaussianLoc`,
  `ProbabilityTheory.spefLogPartition_gaussianLoc`,
  `ProbabilityTheory.spefMeasure_gaussianLoc`, `ProbabilityTheory.spefMean_gaussianLoc`,
  `ProbabilityTheory.spefVar_gaussianLoc`, `ProbabilityTheory.isMinimalSPEF_gaussianLoc`,
  `ProbabilityTheory.spefMeanDomain_gaussianLoc`,
  `ProbabilityTheory.spefThetaOfMean_gaussianLoc`, `ProbabilityTheory.spefKL_gaussianLoc`.
-/

public section

open MeasureTheory Filter Metric Set
open scoped Topology ENNReal NNReal

namespace ProbabilityTheory

/-! ### Core 1D SPEF definitions and normalization -/

section CoreDefinitions

/-- Identity sufficient statistic `x ↦ (fun _ : Fin 1 ↦ x)` for a canonical single-parameter
exponential family on `ℝ`. -/
def spefStat (x : ℝ) (_ : Fin 1) : ℝ := x

lemma spefStat_def : spefStat = fun (x : ℝ) (_ : Fin 1) ↦ x := by rfl

@[simp, grind =]
lemma spefStat_apply (x : ℝ) (j : Fin 1) : spefStat x j = x := by rfl

/-- Measurability of the canonical 1D sufficient statistic `spefStat`. -/
lemma measurable_spefStat : Measurable spefStat :=
  Measurable.of_eval fun _ ↦ measurable_id

/-- Partition function `Z(θ) = ∫ x, a(x) * exp (θ * x) ∂ν` of a 1D SPEF. -/
noncomputable def spefPartitionFn (ν : Measure ℝ) (a : ℝ → ℝ) (θ : ℝ) : ℝ :=
  partitionFn ν a spefStat (fun _ ↦ θ)

lemma spefPartitionFn_def (ν : Measure ℝ) (a : ℝ → ℝ) :
    spefPartitionFn ν a = fun θ ↦ partitionFn ν a spefStat (fun _ ↦ θ) := by rfl

@[simp, grind =]
lemma spefPartitionFn_apply (ν : Measure ℝ) (a : ℝ → ℝ) (θ : ℝ) :
    spefPartitionFn ν a θ = partitionFn ν a spefStat (fun _ ↦ θ) := by rfl

/-- Log-partition function `b(θ) = log (Z(θ))` of a 1D SPEF. -/
noncomputable def spefLogPartition (ν : Measure ℝ) (a : ℝ → ℝ) (θ : ℝ) : ℝ :=
  logPartition ν a spefStat (fun _ ↦ θ)

lemma spefLogPartition_def (ν : Measure ℝ) (a : ℝ → ℝ) :
    spefLogPartition ν a = fun θ ↦ logPartition ν a spefStat (fun _ ↦ θ) := by rfl

@[simp, grind =]
lemma spefLogPartition_apply (ν : Measure ℝ) (a : ℝ → ℝ) (θ : ℝ) :
    spefLogPartition ν a θ = logPartition ν a spefStat (fun _ ↦ θ) := by rfl

/-- Natural parameter domain `{θ : ℝ | (fun _ : Fin 1 ↦ θ) ∈ naturalParamDomain ν a spefStat}`
of a 1D SPEF. -/
def spefNaturalDomain (ν : Measure ℝ) (a : ℝ → ℝ) : Set ℝ :=
  {θ | (fun _ : Fin 1 ↦ θ) ∈ naturalParamDomain ν a spefStat}

lemma spefNaturalDomain_def (ν : Measure ℝ) (a : ℝ → ℝ) :
    spefNaturalDomain ν a = {θ | (fun _ : Fin 1 ↦ θ) ∈ naturalParamDomain ν a spefStat} := by rfl

@[simp, grind =]
lemma mem_spefNaturalDomain_iff (ν : Measure ℝ) (a : ℝ → ℝ) (θ : ℝ) :
    θ ∈ spefNaturalDomain ν a ↔ (fun _ : Fin 1 ↦ θ) ∈ naturalParamDomain ν a spefStat := by rfl

/-- Convexity of the natural parameter domain `spefNaturalDomain ν a`. -/
theorem convex_spefNaturalDomain (ν : Measure ℝ) {a : ℝ → ℝ} (ha_meas : Measurable a)
    (ha_nn : ∀ x, 0 ≤ a x) : Convex ℝ (spefNaturalDomain ν a) := by
  intro θ₁ hθ₁ θ₂ hθ₂ u v hu hv huv
  have h := convex_naturalParamDomain ν ha_meas ha_nn measurable_spefStat hθ₁ hθ₂ hu hv huv
  have hη : (u • (fun _ : Fin 1 ↦ θ₁) + v • (fun _ : Fin 1 ↦ θ₂)) = fun _ ↦ u * θ₁ + v * θ₂ := by
    ext; simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [hη] at h
  simpa only [mem_spefNaturalDomain_iff, smul_eq_mul] using h

/-- Canonical 1D SPEF probability measure `expFamilyMeasure ν a spefStat (fun _ ↦ θ)`. -/
noncomputable def spefMeasure (ν : Measure ℝ) (a : ℝ → ℝ) (θ : ℝ) : Measure ℝ :=
  expFamilyMeasure ν a spefStat (fun _ ↦ θ)

lemma spefMeasure_def (ν : Measure ℝ) (a : ℝ → ℝ) :
    spefMeasure ν a = fun θ ↦ expFamilyMeasure ν a spefStat (fun _ ↦ θ) := by rfl

@[simp, grind =]
lemma spefMeasure_apply (ν : Measure ℝ) (a : ℝ → ℝ) (θ : ℝ) :
    spefMeasure ν a θ = expFamilyMeasure ν a spefStat (fun _ ↦ θ) := by rfl

/-- Mean parameter `μ(θ) = ∫ x, x ∂spefMeasure ν a θ` of a 1D SPEF. -/
noncomputable def spefMean (ν : Measure ℝ) (a : ℝ → ℝ) (θ : ℝ) : ℝ :=
  expFamilyMeanParam ν a spefStat (fun _ ↦ θ) 0

lemma spefMean_def (ν : Measure ℝ) (a : ℝ → ℝ) :
    spefMean ν a = fun θ ↦ expFamilyMeanParam ν a spefStat (fun _ ↦ θ) 0 := by rfl

@[simp, grind =]
lemma spefMean_apply (ν : Measure ℝ) (a : ℝ → ℝ) (θ : ℝ) :
    spefMean ν a θ = expFamilyMeanParam ν a spefStat (fun _ ↦ θ) 0 := by rfl

/-- Variance function `V(θ) = expFamilyCovMatrix ν a spefStat (fun _ ↦ θ) 0 0` of a 1D SPEF. -/
noncomputable def spefVar (ν : Measure ℝ) (a : ℝ → ℝ) (θ : ℝ) : ℝ :=
  expFamilyCovMatrix ν a spefStat (fun _ ↦ θ) 0 0

lemma spefVar_def (ν : Measure ℝ) (a : ℝ → ℝ) :
    spefVar ν a = fun θ ↦ expFamilyCovMatrix ν a spefStat (fun _ ↦ θ) 0 0 := by rfl

@[simp, grind =]
lemma spefVar_apply (ν : Measure ℝ) (a : ℝ → ℝ) (θ : ℝ) :
    spefVar ν a θ = expFamilyCovMatrix ν a spefStat (fun _ ↦ θ) 0 0 := by rfl

/-- Minimality predicate for a 1D SPEF on `Θ`: the lifted `Fin 1` exponential family is minimal
on `{η : Fin 1 → ℝ | η 0 ∈ Θ}`. -/
def IsMinimalSPEF (ν : Measure ℝ) (a : ℝ → ℝ) (Θ : Set ℝ) : Prop :=
  IsMinimalExpFamily ν a spefStat {η : Fin 1 → ℝ | η 0 ∈ Θ}

lemma isMinimalSPEF_def (ν : Measure ℝ) (a : ℝ → ℝ) (Θ : Set ℝ) :
    IsMinimalSPEF ν a Θ = IsMinimalExpFamily ν a spefStat {η : Fin 1 → ℝ | η 0 ∈ Θ} := by rfl

@[simp, grind =]
lemma isMinimalSPEF_iff (ν : Measure ℝ) (a : ℝ → ℝ) (Θ : Set ℝ) :
    IsMinimalSPEF ν a Θ ↔ IsMinimalExpFamily ν a spefStat {η : Fin 1 → ℝ | η 0 ∈ Θ} := by rfl

/-- `spefMeasure ν a θ` is a probability measure for every `θ ∈ spefNaturalDomain ν a`. -/
theorem isProbabilityMeasure_spefMeasure {ν : Measure ℝ} {a : ℝ → ℝ} (ha_nn : ∀ x, 0 ≤ a x)
    {θ : ℝ} (hθ : θ ∈ spefNaturalDomain ν a) :
    IsProbabilityMeasure (spefMeasure ν a θ) := by
  exact isProbabilityMeasure_expFamilyMeasure ha_nn hθ

end CoreDefinitions

/-! ### Derivatives, convexity, strict monotonicity, and inverse mean map -/

section DerivativesAndInverse

private def liftParamSet (Θ : Set ℝ) : Set (Fin 1 → ℝ) :=
  {η | η 0 ∈ Θ}

private lemma isOpen_liftParamSet {Θ : Set ℝ} (hΘ : IsOpen Θ) : IsOpen (liftParamSet Θ) :=
  hΘ.preimage (continuous_apply 0)

private lemma convex_liftParamSet {Θ : Set ℝ} (hΘ : Convex ℝ Θ) : Convex ℝ (liftParamSet Θ) :=
  fun _ h₁ _ h₂ _ _ hu hv huv ↦ hΘ h₁ h₂ hu hv huv

private lemma fin1_eq_const (η : Fin 1 → ℝ) : η = fun _ ↦ η 0 :=
  funext fun j ↦ congrArg η (Fin.eq_zero j)

private lemma liftParamSet_subset {ν : Measure ℝ} {a : ℝ → ℝ} {Θ : Set ℝ}
    (hΘ_sub : Θ ⊆ spefNaturalDomain ν a) :
    liftParamSet Θ ⊆ naturalParamDomain ν a spefStat := by
  intro η hη
  rw [fin1_eq_const η]
  exact hΘ_sub hη

private lemma update_const_zero (θ t : ℝ) :
    Function.update (fun _ : Fin 1 ↦ θ) 0 t = fun _ ↦ t := by
  ext j
  rw [Fin.eq_zero j]
  simp

/-- Derivative of the log-partition function `spefLogPartition ν a` equals `spefMean ν a`. -/
theorem hasDerivAt_spefLogPartition {ν : Measure ℝ} {a : ℝ → ℝ} (ha_meas : Measurable a)
    (ha_nn : ∀ x, 0 ≤ a x) {Θ : Set ℝ} (hΘ_open : IsOpen Θ)
    (hΘ_sub : Θ ⊆ spefNaturalDomain ν a) {θ : ℝ} (hθ : θ ∈ Θ) :
    HasDerivAt (spefLogPartition ν a) (spefMean ν a θ) θ := by
  have h := partialDeriv_logPartition_eq_meanParam ha_meas ha_nn measurable_spefStat
    (isOpen_liftParamSet hΘ_open) (liftParamSet_subset hΘ_sub)
    (η := fun _ ↦ θ) hθ 0
  simpa only [spefLogPartition_def, spefMean_apply, update_const_zero] using h

/-- Derivative of the mean map `spefMean ν a` equals `spefVar ν a`. -/
theorem hasDerivAt_spefMean {ν : Measure ℝ} {a : ℝ → ℝ} (ha_meas : Measurable a)
    (ha_nn : ∀ x, 0 ≤ a x) {Θ : Set ℝ} (hΘ_open : IsOpen Θ)
    (hΘ_sub : Θ ⊆ spefNaturalDomain ν a) {θ : ℝ} (hθ : θ ∈ Θ) :
    HasDerivAt (spefMean ν a) (spefVar ν a θ) θ := by
  have h := partialDeriv_expFamilyMeanParam_eq_cov ha_meas ha_nn measurable_spefStat
    (isOpen_liftParamSet hΘ_open) (liftParamSet_subset hΘ_sub)
    (η := fun _ ↦ θ) hθ 0 0
  simpa only [spefMean_def, spefVar_apply, update_const_zero] using h

/-- Continuity of the mean map `spefMean ν a` on any open subset of `spefNaturalDomain ν a`. -/
theorem continuousOn_spefMean {ν : Measure ℝ} {a : ℝ → ℝ} (ha_meas : Measurable a)
    (ha_nn : ∀ x, 0 ≤ a x) {Θ : Set ℝ} (hΘ_open : IsOpen Θ)
    (hΘ_sub : Θ ⊆ spefNaturalDomain ν a) :
    ContinuousOn (spefMean ν a) Θ :=
  fun _ hθ ↦ (hasDerivAt_spefMean ha_meas ha_nn hΘ_open hΘ_sub hθ).continuousAt.continuousWithinAt

/-- Nonnegativity of `spefVar ν a θ` on any open subset of `spefNaturalDomain ν a`. -/
theorem spefVar_nonneg {ν : Measure ℝ} {a : ℝ → ℝ} (ha_meas : Measurable a)
    (ha_nn : ∀ x, 0 ≤ a x) {Θ : Set ℝ} (hΘ_open : IsOpen Θ)
    (hΘ_sub : Θ ⊆ spefNaturalDomain ν a) {θ : ℝ} (hθ : θ ∈ Θ) :
    0 ≤ spefVar ν a θ := by
  have h := dotProduct_mulVec_expFamilyCovMatrix_nonneg ha_meas ha_nn measurable_spefStat
    (isOpen_liftParamSet hΘ_open) (liftParamSet_subset hΘ_sub)
    (η := fun _ ↦ θ) hθ (fun _ ↦ 1)
  simpa only [Fin.sum_univ_one, Fin.isValue, one_mul, mul_one, spefVar_apply] using h

/-- Strict positivity of `spefVar ν a θ` on any open minimal parameter set `Θ`. -/
theorem spefVar_pos {ν : Measure ℝ} {a : ℝ → ℝ} (ha_meas : Measurable a)
    (ha_nn : ∀ x, 0 ≤ a x) {Θ : Set ℝ} (hΘ_open : IsOpen Θ)
    (hΘ_sub : Θ ⊆ spefNaturalDomain ν a) (hmin : IsMinimalSPEF ν a Θ)
    {θ : ℝ} (hθ : θ ∈ Θ) :
    0 < spefVar ν a θ := by
  have hy : (fun _ : Fin 1 ↦ (1 : ℝ)) ≠ 0 := by
    intro h0
    have := congrFun h0 0
    norm_num at this
  have h := posDef_expFamilyCovMatrix_of_minimal ha_meas ha_nn measurable_spefStat
    (isOpen_liftParamSet hΘ_open) (liftParamSet_subset hΘ_sub) hmin (η := fun _ ↦ θ) hθ hy
  simpa only [Fin.sum_univ_one, Fin.isValue, one_mul, mul_one, spefVar_apply] using h

/-- Strict monotonicity of the mean map `spefMean ν a` on any open minimal parameter set `Θ`. -/
theorem strictMonoOn_spefMean {ν : Measure ℝ} {a : ℝ → ℝ} (ha_meas : Measurable a)
    (ha_nn : ∀ x, 0 ≤ a x) {Θ : Set ℝ} (hΘ_open : IsOpen Θ)
    (hΘ_sub : Θ ⊆ spefNaturalDomain ν a) (hmin : IsMinimalSPEF ν a Θ) :
    StrictMonoOn (spefMean ν a) Θ := by
  intro θ₁ hθ₁ θ₂ hθ₂ hlt
  have hne : (fun _ : Fin 1 ↦ θ₁) ≠ (fun _ : Fin 1 ↦ θ₂) := fun h ↦
    hlt.ne (congrFun h 0)
  have hpos := inner_sub_expFamilyMeanParam_pos_of_minimal ha_meas ha_nn measurable_spefStat
    (isOpen_liftParamSet hΘ_open) (liftParamSet_subset hΘ_sub) hmin hθ₁ hθ₂ hne
  simp only [Fin.sum_univ_one, Fin.isValue, ← spefMean_apply] at hpos
  exact sub_pos.mp (pos_of_mul_pos_right hpos (sub_pos.mpr hlt).le)

/-- Convexity of `spefLogPartition ν a` on any open convex subset `Θ ⊆ spefNaturalDomain ν a`. -/
theorem convexOn_spefLogPartition {ν : Measure ℝ} {a : ℝ → ℝ} (ha_meas : Measurable a)
    (ha_nn : ∀ x, 0 ≤ a x) {Θ : Set ℝ} (hΘ_open : IsOpen Θ) (hΘ_conv : Convex ℝ Θ)
    (hΘ_sub : Θ ⊆ spefNaturalDomain ν a) :
    ConvexOn ℝ Θ (spefLogPartition ν a) := by
  have hconv := convexOn_logPartition ha_meas ha_nn measurable_spefStat
    (isOpen_liftParamSet hΘ_open) (convex_liftParamSet hΘ_conv) (liftParamSet_subset hΘ_sub)
  refine ⟨hΘ_conv, fun θ₁ hθ₁ θ₂ hθ₂ u v hu hv huv ↦ ?_⟩
  have h := hconv.2 (x := fun _ ↦ θ₁) hθ₁ (y := fun _ ↦ θ₂) hθ₂ hu hv huv
  have hη : (u • (fun _ : Fin 1 ↦ θ₁) + v • (fun _ : Fin 1 ↦ θ₂)) = fun _ ↦ u * θ₁ + v * θ₂ := by
    ext; simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [hη] at h
  simpa only [spefLogPartition_apply, smul_eq_mul] using h

/-- Strict convexity of `spefLogPartition ν a` on any open convex minimal parameter set `Θ`. -/
theorem strictConvexOn_spefLogPartition {ν : Measure ℝ} {a : ℝ → ℝ} (ha_meas : Measurable a)
    (ha_nn : ∀ x, 0 ≤ a x) {Θ : Set ℝ} (hΘ_open : IsOpen Θ) (hΘ_conv : Convex ℝ Θ)
    (hΘ_sub : Θ ⊆ spefNaturalDomain ν a) (hmin : IsMinimalSPEF ν a Θ) :
    StrictConvexOn ℝ Θ (spefLogPartition ν a) := by
  have hconv := strictConvexOn_logPartition ha_meas ha_nn measurable_spefStat
    (isOpen_liftParamSet hΘ_open) (convex_liftParamSet hΘ_conv) (liftParamSet_subset hΘ_sub) hmin
  refine ⟨hΘ_conv, fun θ₁ hθ₁ θ₂ hθ₂ hne u v hu hv huv ↦ ?_⟩
  have hne' : (fun _ : Fin 1 ↦ θ₁) ≠ (fun _ : Fin 1 ↦ θ₂) := fun h ↦ hne (congrFun h 0)
  have h := hconv.2 (x := fun _ ↦ θ₁) hθ₁ (y := fun _ ↦ θ₂) hθ₂ hne' hu hv huv
  have hη : (u • (fun _ : Fin 1 ↦ θ₁) + v • (fun _ : Fin 1 ↦ θ₂)) = fun _ ↦ u * θ₁ + v * θ₂ := by
    ext; simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [hη] at h
  simpa only [spefLogPartition_apply, smul_eq_mul] using h

/-- Mean parameter domain `spefMean ν a '' Θ` associated with a natural parameter set `Θ`. -/
noncomputable def spefMeanDomain (ν : Measure ℝ) (a : ℝ → ℝ) (Θ : Set ℝ) : Set ℝ :=
  spefMean ν a '' Θ

lemma spefMeanDomain_def (ν : Measure ℝ) (a : ℝ → ℝ) (Θ : Set ℝ) :
    spefMeanDomain ν a Θ = spefMean ν a '' Θ := by rfl

@[simp, grind =]
lemma mem_spefMeanDomain_iff (ν : Measure ℝ) (a : ℝ → ℝ) (Θ : Set ℝ) (μ : ℝ) :
    μ ∈ spefMeanDomain ν a Θ ↔ ∃ θ ∈ Θ, spefMean ν a θ = μ := by rfl

/-- Convexity of the mean parameter domain `spefMeanDomain ν a Θ` when `Θ` is open and convex. -/
theorem convex_spefMeanDomain {ν : Measure ℝ} {a : ℝ → ℝ} (ha_meas : Measurable a)
    (ha_nn : ∀ x, 0 ≤ a x) {Θ : Set ℝ} (hΘ_open : IsOpen Θ) (hΘ_conv : Convex ℝ Θ)
    (hΘ_sub : Θ ⊆ spefNaturalDomain ν a) :
    Convex ℝ (spefMeanDomain ν a Θ) := by
  exact (hΘ_conv.isPreconnected.image (spefMean ν a)
    (continuousOn_spefMean ha_meas ha_nn hΘ_open hΘ_sub)).convex

/-- Openness of the mean parameter domain `spefMeanDomain ν a Θ` for an open minimal set `Θ`. -/
theorem isOpen_spefMeanDomain {ν : Measure ℝ} {a : ℝ → ℝ} (ha_meas : Measurable a)
    (ha_nn : ∀ x, 0 ≤ a x) {Θ : Set ℝ} (hΘ_open : IsOpen Θ)
    (hΘ_sub : Θ ⊆ spefNaturalDomain ν a) (hmin : IsMinimalSPEF ν a Θ) :
    IsOpen (spefMeanDomain ν a Θ) := by
  rw [isOpen_iff_mem_nhds]
  rintro μ ⟨θ, hθ, rfl⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hΘ_open θ hθ
  set δ : ℝ := r / 2
  have hδ : 0 < δ := half_pos hr
  have hδ_lt_r : δ < r := half_lt_self hr
  have hIcc_sub : Icc (θ - δ) (θ + δ) ⊆ Θ := fun t ht ↦ hball <| by
    rw [mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [ht.1, ht.2]
  have hmono := strictMonoOn_spefMean ha_meas ha_nn hΘ_open hΘ_sub hmin
  have hcont : ContinuousOn (spefMean ν a) (Icc (θ - δ) (θ + δ)) :=
    (continuousOn_spefMean ha_meas ha_nn hΘ_open hΘ_sub).mono hIcc_sub
  have hlt_left : spefMean ν a (θ - δ) < spefMean ν a θ :=
    hmono (hIcc_sub ⟨le_rfl, by linarith⟩) hθ (by linarith)
  have hlt_right : spefMean ν a θ < spefMean ν a (θ + δ) :=
    hmono hθ (hIcc_sub ⟨by linarith, le_rfl⟩) (by linarith)
  refine Filter.mem_of_superset (Ioo_mem_nhds hlt_left hlt_right) ?_
  intro y hy
  have hy_mem : y ∈ spefMean ν a '' Icc (θ - δ) (θ + δ) :=
    intermediate_value_Icc (by linarith) hcont ⟨hy.1.le, hy.2.le⟩
  exact Set.image_mono hIcc_sub hy_mem

/-- Inverse mean map `μ ↦ θ(μ)` on `Θ`, defined via `Function.invFunOn (spefMean ν a) Θ`. -/
noncomputable def spefThetaOfMean (ν : Measure ℝ) (a : ℝ → ℝ) (Θ : Set ℝ) : ℝ → ℝ :=
  Function.invFunOn (spefMean ν a) Θ

lemma spefThetaOfMean_def (ν : Measure ℝ) (a : ℝ → ℝ) (Θ : Set ℝ) :
    spefThetaOfMean ν a Θ = Function.invFunOn (spefMean ν a) Θ := by rfl

@[simp, grind =]
lemma spefThetaOfMean_apply (ν : Measure ℝ) (a : ℝ → ℝ) (Θ : Set ℝ) (μ : ℝ) :
    spefThetaOfMean ν a Θ μ = Function.invFunOn (spefMean ν a) Θ μ := by rfl

/-- `spefThetaOfMean ν a Θ μ` lies in `Θ` whenever `μ ∈ spefMeanDomain ν a Θ`. -/
theorem spefThetaOfMean_mem {ν : Measure ℝ} {a : ℝ → ℝ} {Θ : Set ℝ} {μ : ℝ}
    (hμ : μ ∈ spefMeanDomain ν a Θ) :
    spefThetaOfMean ν a Θ μ ∈ Θ := by
  exact Function.invFunOn_mem hμ

/-- Right-inverse identity `spefMean ν a (spefThetaOfMean ν a Θ μ) = μ` on `spefMeanDomain`. -/
theorem spefMean_spefThetaOfMean {ν : Measure ℝ} {a : ℝ → ℝ} {Θ : Set ℝ} {μ : ℝ}
    (hμ : μ ∈ spefMeanDomain ν a Θ) :
    spefMean ν a (spefThetaOfMean ν a Θ μ) = μ := by
  exact Function.invFunOn_eq hμ

/-- Left-inverse identity `spefThetaOfMean ν a Θ (spefMean ν a θ) = θ` on an open minimal
parameter set `Θ`. -/
theorem spefThetaOfMean_spefMean {ν : Measure ℝ} {a : ℝ → ℝ} (ha_meas : Measurable a)
    (ha_nn : ∀ x, 0 ≤ a x) {Θ : Set ℝ} (hΘ_open : IsOpen Θ)
    (hΘ_sub : Θ ⊆ spefNaturalDomain ν a) (hmin : IsMinimalSPEF ν a Θ)
    {θ : ℝ} (hθ : θ ∈ Θ) :
    spefThetaOfMean ν a Θ (spefMean ν a θ) = θ := by
  exact (strictMonoOn_spefMean ha_meas ha_nn hΘ_open hΘ_sub hmin).injOn.leftInvOn_invFunOn hθ

/-- Strict monotonicity of the inverse mean map `spefThetaOfMean ν a Θ` on `spefMeanDomain`. -/
theorem strictMonoOn_spefThetaOfMean {ν : Measure ℝ} {a : ℝ → ℝ} (ha_meas : Measurable a)
    (ha_nn : ∀ x, 0 ≤ a x) {Θ : Set ℝ} (hΘ_open : IsOpen Θ)
    (hΘ_sub : Θ ⊆ spefNaturalDomain ν a) (hmin : IsMinimalSPEF ν a Θ) :
    StrictMonoOn (spefThetaOfMean ν a Θ) (spefMeanDomain ν a Θ) := by
  intro μ₁ hμ₁ μ₂ hμ₂ hlt
  have hmono := strictMonoOn_spefMean ha_meas ha_nn hΘ_open hΘ_sub hmin
  by_contra! hle
  have hge : μ₂ ≤ μ₁ := by
    rw [← spefMean_spefThetaOfMean hμ₁, ← spefMean_spefThetaOfMean hμ₂]
    exact hmono.monotoneOn (spefThetaOfMean_mem hμ₂) (spefThetaOfMean_mem hμ₁) hle
  linarith

/-- Continuity of `spefThetaOfMean ν a Θ` at every point of `spefMeanDomain ν a Θ`. -/
theorem continuousAt_spefThetaOfMean {ν : Measure ℝ} {a : ℝ → ℝ} (ha_meas : Measurable a)
    (ha_nn : ∀ x, 0 ≤ a x) {Θ : Set ℝ} (hΘ_open : IsOpen Θ)
    (hΘ_sub : Θ ⊆ spefNaturalDomain ν a) (hmin : IsMinimalSPEF ν a Θ)
    {μ : ℝ} (hμ : μ ∈ spefMeanDomain ν a Θ) :
    ContinuousAt (spefThetaOfMean ν a Θ) μ := by
  rw [Metric.continuousAt_iff]
  intro ε hε
  set θ := spefThetaOfMean ν a Θ μ
  have hθ : θ ∈ Θ := spefThetaOfMean_mem hμ
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hΘ_open θ hθ
  set δ : ℝ := min (r / 2) (ε / 2)
  have hδ : 0 < δ := lt_min (half_pos hr) (half_pos hε)
  have hδ_lt_r : δ < r := (min_le_left _ _).trans_lt (half_lt_self hr)
  have hδ_lt_ε : δ < ε := (min_le_right _ _).trans_lt (half_lt_self hε)
  have hIcc_sub : Icc (θ - δ) (θ + δ) ⊆ Θ := fun t ht ↦ hball <| by
    rw [mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [ht.1, ht.2]
  have hmono := strictMonoOn_spefMean ha_meas ha_nn hΘ_open hΘ_sub hmin
  have hcont : ContinuousOn (spefMean ν a) (Icc (θ - δ) (θ + δ)) :=
    (continuousOn_spefMean ha_meas ha_nn hΘ_open hΘ_sub).mono hIcc_sub
  have hμ_eq : spefMean ν a θ = μ := spefMean_spefThetaOfMean hμ
  have hlt_left : spefMean ν a (θ - δ) < μ := by
    rw [← hμ_eq]; exact hmono (hIcc_sub ⟨le_rfl, by linarith⟩) hθ (by linarith)
  have hlt_right : μ < spefMean ν a (θ + δ) := by
    rw [← hμ_eq]; exact hmono hθ (hIcc_sub ⟨by linarith, le_rfl⟩) (by linarith)
  refine ⟨min (μ - spefMean ν a (θ - δ)) (spefMean ν a (θ + δ) - μ),
    lt_min (sub_pos.mpr hlt_left) (sub_pos.mpr hlt_right), fun y hy ↦ ?_⟩
  rw [Real.dist_eq, abs_lt] at hy
  have hy_left : spefMean ν a (θ - δ) < y := by
    linarith [min_le_left (μ - spefMean ν a (θ - δ)) (spefMean ν a (θ + δ) - μ)]
  have hy_right : y < spefMean ν a (θ + δ) := by
    linarith [min_le_right (μ - spefMean ν a (θ - δ)) (spefMean ν a (θ + δ) - μ)]
  have hy_mem : y ∈ spefMeanDomain ν a Θ :=
    Set.image_mono hIcc_sub (intermediate_value_Icc (by linarith) hcont ⟨hy_left.le, hy_right.le⟩)
  have hθ_left : θ - δ < spefThetaOfMean ν a Θ y := by
    have hinv := strictMonoOn_spefThetaOfMean ha_meas ha_nn hΘ_open hΘ_sub hmin
    have h1 : spefMean ν a (θ - δ) ∈ spefMeanDomain ν a Θ :=
      ⟨θ - δ, hIcc_sub ⟨le_rfl, by linarith⟩, rfl⟩
    rw [← spefThetaOfMean_spefMean ha_meas ha_nn hΘ_open hΘ_sub hmin
      (hIcc_sub ⟨le_rfl, by linarith⟩)]
    exact hinv h1 hy_mem hy_left
  have hθ_right : spefThetaOfMean ν a Θ y < θ + δ := by
    have hinv := strictMonoOn_spefThetaOfMean ha_meas ha_nn hΘ_open hΘ_sub hmin
    have h2 : spefMean ν a (θ + δ) ∈ spefMeanDomain ν a Θ :=
      ⟨θ + δ, hIcc_sub ⟨by linarith, le_rfl⟩, rfl⟩
    rw [← spefThetaOfMean_spefMean ha_meas ha_nn hΘ_open hΘ_sub hmin
      (hIcc_sub ⟨by linarith, le_rfl⟩)]
    exact hinv hy_mem h2 hy_right
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- Continuity of `spefThetaOfMean ν a Θ` on `spefMeanDomain ν a Θ`. -/
theorem continuousOn_spefThetaOfMean {ν : Measure ℝ} {a : ℝ → ℝ} (ha_meas : Measurable a)
    (ha_nn : ∀ x, 0 ≤ a x) {Θ : Set ℝ} (hΘ_open : IsOpen Θ)
    (hΘ_sub : Θ ⊆ spefNaturalDomain ν a) (hmin : IsMinimalSPEF ν a Θ) :
    ContinuousOn (spefThetaOfMean ν a Θ) (spefMeanDomain ν a Θ) :=
  fun _ hμ ↦ (continuousAt_spefThetaOfMean ha_meas ha_nn hΘ_open hΘ_sub hmin hμ).continuousWithinAt

/-- Derivative of the inverse mean map `spefThetaOfMean ν a Θ` at `μ ∈ spefMeanDomain ν a Θ`:
`(θ') (μ) = (spefVar ν a (θ(μ)))⁻¹`. -/
theorem hasDerivAt_spefThetaOfMean {ν : Measure ℝ} {a : ℝ → ℝ} (ha_meas : Measurable a)
    (ha_nn : ∀ x, 0 ≤ a x) {Θ : Set ℝ} (hΘ_open : IsOpen Θ)
    (hΘ_sub : Θ ⊆ spefNaturalDomain ν a) (hmin : IsMinimalSPEF ν a Θ)
    {μ : ℝ} (hμ : μ ∈ spefMeanDomain ν a Θ) :
    HasDerivAt (spefThetaOfMean ν a Θ) (spefVar ν a (spefThetaOfMean ν a Θ μ))⁻¹ μ := by
  have hθ : spefThetaOfMean ν a Θ μ ∈ Θ := spefThetaOfMean_mem hμ
  have hg := continuousAt_spefThetaOfMean ha_meas ha_nn hΘ_open hΘ_sub hmin hμ
  have hf := hasDerivAt_spefMean ha_meas ha_nn hΘ_open hΘ_sub hθ
  have hf' := (spefVar_pos ha_meas ha_nn hΘ_open hΘ_sub hmin hθ).ne'
  have hfg : ∀ᶠ y in 𝓝 μ, spefMean ν a (spefThetaOfMean ν a Θ y) = y := by
    filter_upwards [(isOpen_spefMeanDomain ha_meas ha_nn hΘ_open hΘ_sub hmin).mem_nhds hμ]
      with y hy
    exact spefMean_spefThetaOfMean hy
  exact hf.of_local_left_inverse hg hf' hfg

end DerivativesAndInverse

/-! ### Kullback–Leibler divergence in natural and mean parameterizations -/

section KullbackLeibler

/-- Kullback–Leibler divergence in natural parameterization:
`D_KL(P_{θ₁} ‖ P_{θ₂}) = (θ₁ - θ₂) * spefMean ν a θ₁ - b(θ₁) + b(θ₂)`. -/
noncomputable def spefKLParam (ν : Measure ℝ) (a : ℝ → ℝ) (θ₁ θ₂ : ℝ) : ℝ :=
  (θ₁ - θ₂) * spefMean ν a θ₁ - spefLogPartition ν a θ₁ + spefLogPartition ν a θ₂

lemma spefKLParam_def (ν : Measure ℝ) (a : ℝ → ℝ) :
    spefKLParam ν a = fun θ₁ θ₂ ↦
      (θ₁ - θ₂) * spefMean ν a θ₁ - spefLogPartition ν a θ₁ + spefLogPartition ν a θ₂ := by rfl

@[simp, grind =]
lemma spefKLParam_apply (ν : Measure ℝ) (a : ℝ → ℝ) (θ₁ θ₂ : ℝ) :
    spefKLParam ν a θ₁ θ₂ =
      (θ₁ - θ₂) * spefMean ν a θ₁ - spefLogPartition ν a θ₁ + spefLogPartition ν a θ₂ := by rfl

/-- Kullback–Leibler divergence in mean parameterization:
`spefKL ν a Θ μ₁ μ₂ = spefKLParam ν a (θ(μ₁)) (θ(μ₂))`. -/
noncomputable def spefKL (ν : Measure ℝ) (a : ℝ → ℝ) (Θ : Set ℝ) (μ₁ μ₂ : ℝ) : ℝ :=
  spefKLParam ν a (spefThetaOfMean ν a Θ μ₁) (spefThetaOfMean ν a Θ μ₂)

lemma spefKL_def (ν : Measure ℝ) (a : ℝ → ℝ) (Θ : Set ℝ) :
    spefKL ν a Θ = fun μ₁ μ₂ ↦
      spefKLParam ν a (spefThetaOfMean ν a Θ μ₁) (spefThetaOfMean ν a Θ μ₂) := by rfl

@[simp, grind =]
lemma spefKL_apply (ν : Measure ℝ) (a : ℝ → ℝ) (Θ : Set ℝ) (μ₁ μ₂ : ℝ) :
    spefKL ν a Θ μ₁ μ₂ =
      spefKLParam ν a (spefThetaOfMean ν a Θ μ₁) (spefThetaOfMean ν a Θ μ₂) := by rfl

private lemma spefMeasure_eq_withDensity {ν : Measure ℝ} {a : ℝ → ℝ} (ha_meas : Measurable a)
    (ha_nn : ∀ x, 0 ≤ a x) (θ₁ θ₂ : ℝ) :
    spefMeasure ν a θ₁ = (spefMeasure ν a θ₂).withDensity (fun x ↦ ENNReal.ofReal
      (Real.exp ((θ₁ - θ₂) * x - spefLogPartition ν a θ₁ + spefLogPartition ν a θ₂))) := by
  have hm₂ : Measurable (fun x ↦ ENNReal.ofReal
      (expFamilyPDFReal ν a spefStat (fun _ ↦ θ₂) x)) :=
    ENNReal.measurable_ofReal.comp (measurable_expFamilyPDFReal ν ha_meas measurable_spefStat _)
  have hmg : Measurable (fun x ↦ ENNReal.ofReal
      (Real.exp ((θ₁ - θ₂) * x - spefLogPartition ν a θ₁ + spefLogPartition ν a θ₂))) :=
    ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp (by fun_prop))
  rw [spefMeasure_apply, spefMeasure_apply, expFamilyMeasure_def, expFamilyMeasure_def,
    ← withDensity_mul ν hm₂ hmg]
  congr 1
  ext x
  rw [Pi.mul_apply, ← ENNReal.ofReal_mul (expFamilyPDFReal_nonneg ν spefStat _ (ha_nn x))]
  congr 1
  simp only [expFamilyPDFReal_apply, Fin.sum_univ_one, spefStat_apply,
    spefLogPartition_apply, mul_assoc, ← Real.exp_add]
  congr 2
  ring

private lemma spefMeasure_ac_and_llr {ν : Measure ℝ} {a : ℝ → ℝ} (ha_meas : Measurable a)
    (ha_nn : ∀ x, 0 ≤ a x) {Θ : Set ℝ} (hΘ_open : IsOpen Θ)
    (hΘ_sub : Θ ⊆ spefNaturalDomain ν a) {θ₁ θ₂ : ℝ} (hθ₁ : θ₁ ∈ Θ) (hθ₂ : θ₂ ∈ Θ) :
    spefMeasure ν a θ₁ ≪ spefMeasure ν a θ₂ ∧
      Integrable (llr (spefMeasure ν a θ₁) (spefMeasure ν a θ₂)) (spefMeasure ν a θ₁) ∧
      ∫ x, llr (spefMeasure ν a θ₁) (spefMeasure ν a θ₂) x ∂spefMeasure ν a θ₁ =
        spefKLParam ν a θ₁ θ₂ := by
  set P₁ := spefMeasure ν a θ₁
  set P₂ := spefMeasure ν a θ₂
  let f : ℝ → ℝ := fun x ↦ (θ₁ - θ₂) * x - spefLogPartition ν a θ₁ + spefLogPartition ν a θ₂
  let g : ℝ → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (Real.exp (f x))
  have hprob₁ : IsProbabilityMeasure P₁ := isProbabilityMeasure_spefMeasure ha_nn (hΘ_sub hθ₁)
  have hprob₂ : IsProbabilityMeasure P₂ := isProbabilityMeasure_spefMeasure ha_nn (hΘ_sub hθ₂)
  have hP_eq : P₁ = P₂.withDensity g := spefMeasure_eq_withDensity ha_meas ha_nn θ₁ θ₂
  have h_ac : P₁ ≪ P₂ := by
    rw [hP_eq]
    exact withDensity_absolutelyContinuous P₂ g
  have hg_meas : Measurable g :=
    ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp (by fun_prop))
  have h_rn₂ : P₁.rnDeriv P₂ =ᵐ[P₂] g := by
    rw [hP_eq]
    exact Measure.rnDeriv_withDensity P₂ hg_meas
  have h_llr : llr P₁ P₂ =ᵐ[P₁] f := (h_ac.ae_eq h_rn₂).mono fun x hx ↦ by
    simp only [llr_def, hx, g, ENNReal.toReal_ofReal (Real.exp_pos _).le, Real.log_exp]
  have hint_x : Integrable (fun x : ℝ ↦ x) P₁ :=
    integrable_coord_expFamilyMeasure ha_meas ha_nn measurable_spefStat
      (isOpen_liftParamSet hΘ_open) (liftParamSet_subset hΘ_sub) (η := fun _ ↦ θ₁) hθ₁ 0
  have h1 : Integrable (fun x : ℝ ↦ (θ₁ - θ₂) * x) P₁ := hint_x.const_mul (θ₁ - θ₂)
  have h2 : Integrable (fun x : ℝ ↦ (θ₁ - θ₂) * x - spefLogPartition ν a θ₁) P₁ :=
    h1.sub (integrable_const _)
  have hf_int : Integrable f P₁ := h2.add (integrable_const _)
  have h_llr_int : Integrable (llr P₁ P₂) P₁ := hf_int.congr h_llr.symm
  refine ⟨h_ac, h_llr_int, ?_⟩
  rw [integral_congr_ae h_llr]
  dsimp only [f]
  rw [integral_add h2 (integrable_const _), integral_sub h1 (integrable_const _),
    integral_const_mul, integral_const, integral_const]
  simp only [measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]
  simp only [spefKLParam_apply, spefMean_apply, expFamilyMeanParam_apply, spefStat_apply,
    P₁, spefMeasure_apply]

/-- Exact equivalence between `InformationTheory.klDiv (spefMeasure ν a θ₁) (spefMeasure ν a θ₂)`
and `ENNReal.ofReal (spefKLParam ν a θ₁ θ₂)`. -/
theorem klDiv_spefMeasure_eq {ν : Measure ℝ} {a : ℝ → ℝ} (ha_meas : Measurable a)
    (ha_nn : ∀ x, 0 ≤ a x) {Θ : Set ℝ} (hΘ_open : IsOpen Θ)
    (hΘ_sub : Θ ⊆ spefNaturalDomain ν a) {θ₁ θ₂ : ℝ} (hθ₁ : θ₁ ∈ Θ) (hθ₂ : θ₂ ∈ Θ) :
    InformationTheory.klDiv (spefMeasure ν a θ₁) (spefMeasure ν a θ₂) =
      ENNReal.ofReal (spefKLParam ν a θ₁ θ₂) := by
  have hprob₁ := isProbabilityMeasure_spefMeasure ha_nn (hΘ_sub hθ₁)
  have hprob₂ := isProbabilityMeasure_spefMeasure ha_nn (hΘ_sub hθ₂)
  obtain ⟨h_ac, h_int, h_eq⟩ := spefMeasure_ac_and_llr ha_meas ha_nn hΘ_open hΘ_sub hθ₁ hθ₂
  rw [InformationTheory.klDiv_of_ac_of_integrable h_ac h_int, h_eq]
  simp only [measureReal_def, measure_univ, ENNReal.toReal_one, add_sub_cancel_right]

/-- `spefKLParam ν a θ θ = 0`. -/
lemma spefKLParam_self (ν : Measure ℝ) (a : ℝ → ℝ) (θ : ℝ) :
    spefKLParam ν a θ θ = 0 := by
  simp only [spefKLParam_apply, sub_self, zero_mul, zero_sub, neg_add_cancel]

/-- `spefKL ν a Θ μ μ = 0`. -/
lemma spefKL_self (ν : Measure ℝ) (a : ℝ → ℝ) (Θ : Set ℝ) (μ : ℝ) :
    spefKL ν a Θ μ μ = 0 := by
  exact spefKLParam_self ν a (spefThetaOfMean ν a Θ μ)

/-- Nonnegativity of `spefKLParam ν a θ₁ θ₂` on any open subset `Θ ⊆ spefNaturalDomain ν a`. -/
theorem spefKLParam_nonneg {ν : Measure ℝ} {a : ℝ → ℝ} (ha_meas : Measurable a)
    (ha_nn : ∀ x, 0 ≤ a x) {Θ : Set ℝ} (hΘ_open : IsOpen Θ)
    (hΘ_sub : Θ ⊆ spefNaturalDomain ν a) {θ₁ θ₂ : ℝ} (hθ₁ : θ₁ ∈ Θ) (hθ₂ : θ₂ ∈ Θ) :
    0 ≤ spefKLParam ν a θ₁ θ₂ := by
  have hprob₁ := isProbabilityMeasure_spefMeasure ha_nn (hΘ_sub hθ₁)
  have hprob₂ := isProbabilityMeasure_spefMeasure ha_nn (hΘ_sub hθ₂)
  obtain ⟨h_ac, h_int, h_eq⟩ := spefMeasure_ac_and_llr ha_meas ha_nn hΘ_open hΘ_sub hθ₁ hθ₂
  have hnn := InformationTheory.integral_llr_add_sub_measure_univ_nonneg h_ac h_int
  rw [h_eq] at hnn
  simpa only [measureReal_def, measure_univ, ENNReal.toReal_one, add_sub_cancel_right] using hnn

/-- Nonnegativity of `spefKL ν a Θ μ₁ μ₂` on `spefMeanDomain ν a Θ`. -/
theorem spefKL_nonneg {ν : Measure ℝ} {a : ℝ → ℝ} (ha_meas : Measurable a)
    (ha_nn : ∀ x, 0 ≤ a x) {Θ : Set ℝ} (hΘ_open : IsOpen Θ)
    (hΘ_sub : Θ ⊆ spefNaturalDomain ν a) {μ₁ μ₂ : ℝ}
    (hμ₁ : μ₁ ∈ spefMeanDomain ν a Θ) (hμ₂ : μ₂ ∈ spefMeanDomain ν a Θ) :
    0 ≤ spefKL ν a Θ μ₁ μ₂ := by
  exact spefKLParam_nonneg ha_meas ha_nn hΘ_open hΘ_sub (spefThetaOfMean_mem hμ₁)
    (spefThetaOfMean_mem hμ₂)

/-- Definiteness of `spefKLParam`: on an open minimal set `Θ`,
`spefKLParam ν a θ₁ θ₂ = 0 ↔ θ₁ = θ₂`. -/
theorem spefKLParam_eq_zero_iff {ν : Measure ℝ} {a : ℝ → ℝ} (ha_meas : Measurable a)
    (ha_nn : ∀ x, 0 ≤ a x) {Θ : Set ℝ} (hΘ_open : IsOpen Θ)
    (hΘ_sub : Θ ⊆ spefNaturalDomain ν a) (hmin : IsMinimalSPEF ν a Θ)
    {θ₁ θ₂ : ℝ} (hθ₁ : θ₁ ∈ Θ) (hθ₂ : θ₂ ∈ Θ) :
    spefKLParam ν a θ₁ θ₂ = 0 ↔ θ₁ = θ₂ := by
  constructor
  · intro h0
    have hprob₁ := isProbabilityMeasure_spefMeasure ha_nn (hΘ_sub hθ₁)
    have hprob₂ := isProbabilityMeasure_spefMeasure ha_nn (hΘ_sub hθ₂)
    have hkl0 : InformationTheory.klDiv (spefMeasure ν a θ₁) (spefMeasure ν a θ₂) = 0 := by
      rw [klDiv_spefMeasure_eq ha_meas ha_nn hΘ_open hΘ_sub hθ₁ hθ₂, h0, ENNReal.ofReal_zero]
    have hmeas_eq : spefMeasure ν a θ₁ = spefMeasure ν a θ₂ :=
      (InformationTheory.klDiv_eq_zero_iff).mp hkl0
    have hmean_eq : spefMean ν a θ₁ = spefMean ν a θ₂ := by
      simp only [spefMean_apply, expFamilyMeanParam_apply, ← spefMeasure_apply, hmeas_eq]
    exact (strictMonoOn_spefMean ha_meas ha_nn hΘ_open hΘ_sub hmin).injOn hθ₁ hθ₂ hmean_eq
  · rintro rfl
    exact spefKLParam_self ν a θ₁

/-- Definiteness of `spefKL`: on `spefMeanDomain ν a Θ`, `spefKL ν a Θ μ₁ μ₂ = 0 ↔ μ₁ = μ₂`. -/
theorem spefKL_eq_zero_iff {ν : Measure ℝ} {a : ℝ → ℝ} (ha_meas : Measurable a)
    (ha_nn : ∀ x, 0 ≤ a x) {Θ : Set ℝ} (hΘ_open : IsOpen Θ)
    (hΘ_sub : Θ ⊆ spefNaturalDomain ν a) (hmin : IsMinimalSPEF ν a Θ)
    {μ₁ μ₂ : ℝ} (hμ₁ : μ₁ ∈ spefMeanDomain ν a Θ) (hμ₂ : μ₂ ∈ spefMeanDomain ν a Θ) :
    spefKL ν a Θ μ₁ μ₂ = 0 ↔ μ₁ = μ₂ := by
  rw [spefKL_apply, spefKLParam_eq_zero_iff ha_meas ha_nn hΘ_open hΘ_sub hmin
    (spefThetaOfMean_mem hμ₁) (spefThetaOfMean_mem hμ₂)]
  constructor
  · intro h
    rw [← spefMean_spefThetaOfMean hμ₁, ← spefMean_spefThetaOfMean hμ₂, h]
  · rintro rfl
    rfl

/-- Strict positivity characterization of `spefKL` on `spefMeanDomain ν a Θ`:
`0 < spefKL ν a Θ μ₁ μ₂ ↔ μ₁ ≠ μ₂`. -/
theorem spefKL_pos_iff {ν : Measure ℝ} {a : ℝ → ℝ} (ha_meas : Measurable a)
    (ha_nn : ∀ x, 0 ≤ a x) {Θ : Set ℝ} (hΘ_open : IsOpen Θ)
    (hΘ_sub : Θ ⊆ spefNaturalDomain ν a) (hmin : IsMinimalSPEF ν a Θ)
    {μ₁ μ₂ : ℝ} (hμ₁ : μ₁ ∈ spefMeanDomain ν a Θ) (hμ₂ : μ₂ ∈ spefMeanDomain ν a Θ) :
    0 < spefKL ν a Θ μ₁ μ₂ ↔ μ₁ ≠ μ₂ := by
  have hnn := spefKL_nonneg ha_meas ha_nn hΘ_open hΘ_sub hμ₁ hμ₂
  rw [lt_iff_le_and_ne, and_iff_right hnn, ne_comm, ne_eq, ne_eq,
    spefKL_eq_zero_iff ha_meas ha_nn hΘ_open hΘ_sub hmin hμ₁ hμ₂]

/-- Left partial derivative of `spefKL ν a Θ`:
`∂/∂μ₁ spefKL(μ₁, μ₂) = spefThetaOfMean ν a Θ μ₁ - spefThetaOfMean ν a Θ μ₂`. -/
theorem hasDerivAt_spefKL_left {ν : Measure ℝ} {a : ℝ → ℝ} (ha_meas : Measurable a)
    (ha_nn : ∀ x, 0 ≤ a x) {Θ : Set ℝ} (hΘ_open : IsOpen Θ)
    (hΘ_sub : Θ ⊆ spefNaturalDomain ν a) (hmin : IsMinimalSPEF ν a Θ)
    {μ₁ : ℝ} (hμ₁ : μ₁ ∈ spefMeanDomain ν a Θ) (μ₂ : ℝ) :
    HasDerivAt (fun x ↦ spefKL ν a Θ x μ₂)
      (spefThetaOfMean ν a Θ μ₁ - spefThetaOfMean ν a Θ μ₂) μ₁ := by
  set θ₁ := spefThetaOfMean ν a Θ μ₁
  set θ₂ := spefThetaOfMean ν a Θ μ₂
  set v₁ := spefVar ν a θ₁
  have hθ₁ : θ₁ ∈ Θ := spefThetaOfMean_mem hμ₁
  have hθ_deriv := hasDerivAt_spefThetaOfMean ha_meas ha_nn hΘ_open hΘ_sub hmin hμ₁
  have hb_deriv := hasDerivAt_spefLogPartition ha_meas ha_nn hΘ_open hΘ_sub hθ₁
  have hb_comp : HasDerivAt (fun x ↦ spefLogPartition ν a (spefThetaOfMean ν a Θ x))
      (spefMean ν a θ₁ * v₁⁻¹) μ₁ :=
    HasDerivAt.comp (h₂ := spefLogPartition ν a) μ₁ hb_deriv hθ_deriv
  have hprod : HasDerivAt (fun x ↦ (spefThetaOfMean ν a Θ x - θ₂) * x)
      (v₁⁻¹ * μ₁ + (θ₁ - θ₂) * 1) μ₁ := (hθ_deriv.sub_const θ₂).mul (hasDerivAt_id μ₁)
  have hcomb := (hprod.sub hb_comp).add_const (spefLogPartition ν a θ₂)
  have h_ev : (fun x ↦ spefKL ν a Θ x μ₂) =ᶠ[𝓝 μ₁]
      fun x ↦ (spefThetaOfMean ν a Θ x - θ₂) * x -
        spefLogPartition ν a (spefThetaOfMean ν a Θ x) + spefLogPartition ν a θ₂ := by
    filter_upwards [(isOpen_spefMeanDomain ha_meas ha_nn hΘ_open hΘ_sub hmin).mem_nhds hμ₁]
      with x hx
    simp only [spefKL_apply, spefKLParam_apply, spefMean_spefThetaOfMean hx, θ₂]
  refine (hcomb.congr_of_eventuallyEq h_ev).congr_deriv ?_
  rw [spefMean_spefThetaOfMean hμ₁]
  ring

/-- Right partial derivative of `spefKL ν a Θ`:
`∂/∂μ₂ spefKL(μ₁, μ₂) = (μ₂ - μ₁) / spefVar ν a (spefThetaOfMean ν a Θ μ₂)`. -/
theorem hasDerivAt_spefKL_right {ν : Measure ℝ} {a : ℝ → ℝ} (ha_meas : Measurable a)
    (ha_nn : ∀ x, 0 ≤ a x) {Θ : Set ℝ} (hΘ_open : IsOpen Θ)
    (hΘ_sub : Θ ⊆ spefNaturalDomain ν a) (hmin : IsMinimalSPEF ν a Θ)
    {μ₁ μ₂ : ℝ} (hμ₁ : μ₁ ∈ spefMeanDomain ν a Θ) (hμ₂ : μ₂ ∈ spefMeanDomain ν a Θ) :
    HasDerivAt (fun y ↦ spefKL ν a Θ μ₁ y)
      ((μ₂ - μ₁) / spefVar ν a (spefThetaOfMean ν a Θ μ₂)) μ₂ := by
  set θ₁ := spefThetaOfMean ν a Θ μ₁
  set θ₂ := spefThetaOfMean ν a Θ μ₂
  set v₂ := spefVar ν a θ₂
  have hθ₂ : θ₂ ∈ Θ := spefThetaOfMean_mem hμ₂
  have hθ_deriv := hasDerivAt_spefThetaOfMean ha_meas ha_nn hΘ_open hΘ_sub hmin hμ₂
  have hb_deriv := hasDerivAt_spefLogPartition ha_meas ha_nn hΘ_open hΘ_sub hθ₂
  have hb_comp : HasDerivAt (fun y ↦ spefLogPartition ν a (spefThetaOfMean ν a Θ y))
      (spefMean ν a θ₂ * v₂⁻¹) μ₂ :=
    HasDerivAt.comp (h₂ := spefLogPartition ν a) μ₂ hb_deriv hθ_deriv
  have hlin : HasDerivAt (fun y ↦ (θ₁ - spefThetaOfMean ν a Θ y) * μ₁ - spefLogPartition ν a θ₁)
      ((-v₂⁻¹) * μ₁) μ₂ := ((hθ_deriv.const_sub θ₁).mul_const μ₁).sub_const _
  have hcomb := hlin.add hb_comp
  have h_eq : (fun y ↦ spefKL ν a Θ μ₁ y) =
      fun y ↦ ((θ₁ - spefThetaOfMean ν a Θ y) * μ₁ - spefLogPartition ν a θ₁) +
        spefLogPartition ν a (spefThetaOfMean ν a Θ y) := by
    ext y
    simp only [spefKL_apply, spefKLParam_apply, spefMean_spefThetaOfMean hμ₁, θ₁]
  rw [h_eq]
  refine hcomb.congr_deriv ?_
  rw [spefMean_spefThetaOfMean hμ₂, div_eq_mul_inv]
  ring

/-- `y ↦ spefKL ν a Θ μ₁ y` is strictly decreasing on `spefMeanDomain ν a Θ ∩ Set.Iic μ₁`. -/
theorem strictAntiOn_spefKL_right {ν : Measure ℝ} {a : ℝ → ℝ} (ha_meas : Measurable a)
    (ha_nn : ∀ x, 0 ≤ a x) {Θ : Set ℝ} (hΘ_open : IsOpen Θ)
    (hΘ_sub : Θ ⊆ spefNaturalDomain ν a) (hmin : IsMinimalSPEF ν a Θ)
    {μ₁ : ℝ} (hμ₁ : μ₁ ∈ spefMeanDomain ν a Θ) :
    StrictAntiOn (fun y ↦ spefKL ν a Θ μ₁ y) (spefMeanDomain ν a Θ ∩ Set.Iic μ₁) := by
  intro y₁ ⟨hy₁, _⟩ y₂ ⟨hy₂, hy₂_le⟩ hlt
  have hθ_lt : spefThetaOfMean ν a Θ y₁ < spefThetaOfMean ν a Θ y₂ :=
    strictMonoOn_spefThetaOfMean ha_meas ha_nn hΘ_open hΘ_sub hmin hy₁ hy₂ hlt
  have hkl_pos : 0 < spefKL ν a Θ y₂ y₁ :=
    (spefKL_pos_iff ha_meas ha_nn hΘ_open hΘ_sub hmin hy₂ hy₁).mpr hlt.ne'
  have hdiff : spefKL ν a Θ μ₁ y₁ - spefKL ν a Θ μ₁ y₂ =
      (spefThetaOfMean ν a Θ y₂ - spefThetaOfMean ν a Θ y₁) * (μ₁ - y₂) +
        spefKL ν a Θ y₂ y₁ := by
    simp only [spefKL_apply, spefKLParam_apply, spefMean_spefThetaOfMean hμ₁,
      spefMean_spefThetaOfMean hy₂]
    ring
  have hprod_nn : 0 ≤ (spefThetaOfMean ν a Θ y₂ - spefThetaOfMean ν a Θ y₁) * (μ₁ - y₂) :=
    mul_nonneg (sub_nonneg.mpr hθ_lt.le) (sub_nonneg.mpr hy₂_le)
  linarith

/-- `y ↦ spefKL ν a Θ μ₁ y` is strictly increasing on `spefMeanDomain ν a Θ ∩ Set.Ici μ₁`. -/
theorem strictMonoOn_spefKL_right {ν : Measure ℝ} {a : ℝ → ℝ} (ha_meas : Measurable a)
    (ha_nn : ∀ x, 0 ≤ a x) {Θ : Set ℝ} (hΘ_open : IsOpen Θ)
    (hΘ_sub : Θ ⊆ spefNaturalDomain ν a) (hmin : IsMinimalSPEF ν a Θ)
    {μ₁ : ℝ} (hμ₁ : μ₁ ∈ spefMeanDomain ν a Θ) :
    StrictMonoOn (fun y ↦ spefKL ν a Θ μ₁ y) (spefMeanDomain ν a Θ ∩ Set.Ici μ₁) := by
  intro y₁ ⟨hy₁, hy₁_ge⟩ y₂ ⟨hy₂, _⟩ hlt
  have hθ_lt : spefThetaOfMean ν a Θ y₁ < spefThetaOfMean ν a Θ y₂ :=
    strictMonoOn_spefThetaOfMean ha_meas ha_nn hΘ_open hΘ_sub hmin hy₁ hy₂ hlt
  have hkl_pos : 0 < spefKL ν a Θ y₁ y₂ :=
    (spefKL_pos_iff ha_meas ha_nn hΘ_open hΘ_sub hmin hy₁ hy₂).mpr hlt.ne
  have hdiff : spefKL ν a Θ μ₁ y₂ - spefKL ν a Θ μ₁ y₁ =
      (spefThetaOfMean ν a Θ y₂ - spefThetaOfMean ν a Θ y₁) * (y₁ - μ₁) +
        spefKL ν a Θ y₁ y₂ := by
    simp only [spefKL_apply, spefKLParam_apply, spefMean_spefThetaOfMean hμ₁,
      spefMean_spefThetaOfMean hy₁]
    ring
  have hprod_nn : 0 ≤ (spefThetaOfMean ν a Θ y₂ - spefThetaOfMean ν a Θ y₁) * (y₁ - μ₁) :=
    mul_nonneg (sub_nonneg.mpr hθ_lt.le) (sub_nonneg.mpr hy₁_ge)
  linarith

end KullbackLeibler

/-! ### Unit-variance Gaussian location SPEF witness -/

section GaussianWitness

private lemma spefStat_eq_gaussianLocStat : spefStat = gaussianLocStat := by
  ext x j
  rfl

/-- The natural parameter domain of the unit-variance Gaussian SPEF is all of `ℝ`. -/
theorem spefNaturalDomain_gaussianLoc :
    spefNaturalDomain volume gaussianLocCarrier = Set.univ := by
  ext θ
  rw [mem_spefNaturalDomain_iff, spefStat_eq_gaussianLocStat, naturalParamDomain_gaussianLoc]
  simp

/-- The log-partition function of the unit-variance Gaussian SPEF is `θ ^ 2 / 2`. -/
theorem spefLogPartition_gaussianLoc (θ : ℝ) :
    spefLogPartition volume gaussianLocCarrier θ = θ ^ 2 / 2 := by
  rw [spefLogPartition_apply, spefStat_eq_gaussianLocStat, logPartition_gaussianLoc]

/-- The induced probability measure of the unit-variance Gaussian SPEF at `θ` is
`gaussianReal θ 1`. -/
theorem spefMeasure_gaussianLoc (θ : ℝ) :
    spefMeasure volume gaussianLocCarrier θ = gaussianReal θ 1 := by
  rw [spefMeasure_apply, spefStat_eq_gaussianLocStat, expFamilyMeasure_gaussianLoc]

/-- The mean parameter of the unit-variance Gaussian SPEF at `θ` is `θ`. -/
theorem spefMean_gaussianLoc (θ : ℝ) :
    spefMean volume gaussianLocCarrier θ = θ := by
  rw [spefMean_apply, spefStat_eq_gaussianLocStat, expFamilyMeanParam_gaussianLoc]

/-- The variance function of the unit-variance Gaussian SPEF at `θ` is `1`. -/
theorem spefVar_gaussianLoc (θ : ℝ) :
    spefVar volume gaussianLocCarrier θ = 1 := by
  rw [spefVar_apply, spefStat_eq_gaussianLocStat, expFamilyCovMatrix_gaussianLoc]

/-- The unit-variance Gaussian SPEF is minimal on `Set.univ`. -/
theorem isMinimalSPEF_gaussianLoc :
    IsMinimalSPEF volume gaussianLocCarrier Set.univ := by
  rw [isMinimalSPEF_iff, spefStat_eq_gaussianLocStat]
  simpa only [Set.mem_univ, Set.ofPred_true] using isMinimalExpFamily_gaussianLoc

/-- The mean parameter domain of the unit-variance Gaussian SPEF on `Set.univ` is `Set.univ`. -/
theorem spefMeanDomain_gaussianLoc :
    spefMeanDomain volume gaussianLocCarrier Set.univ = Set.univ := by
  ext μ
  simp only [mem_spefMeanDomain_iff, Set.mem_univ, true_and, spefMean_gaussianLoc, exists_eq]

/-- The inverse mean map of the unit-variance Gaussian SPEF is the identity `μ ↦ μ`. -/
theorem spefThetaOfMean_gaussianLoc (μ : ℝ) :
    spefThetaOfMean volume gaussianLocCarrier Set.univ μ = μ := by
  have ha_meas : Measurable gaussianLocCarrier :=
    measurable_const.mul (Real.continuous_exp.measurable.comp (by fun_prop))
  have ha_nn : ∀ x, 0 ≤ gaussianLocCarrier x := fun x ↦ by
    rw [gaussianLocCarrier_apply]; positivity
  have hsub : Set.univ ⊆ spefNaturalDomain volume gaussianLocCarrier := by
    rw [spefNaturalDomain_gaussianLoc]
  simpa only [spefMean_gaussianLoc] using
    spefThetaOfMean_spefMean ha_meas ha_nn isOpen_univ hsub isMinimalSPEF_gaussianLoc
      (Set.mem_univ μ)

/-- The Kullback–Leibler divergence of the unit-variance Gaussian SPEF is `(μ₁ - μ₂) ^ 2 / 2`. -/
theorem spefKL_gaussianLoc (μ₁ μ₂ : ℝ) :
    spefKL volume gaussianLocCarrier Set.univ μ₁ μ₂ = (μ₁ - μ₂) ^ 2 / 2 := by
  simp only [spefKL_apply, spefKLParam_apply, spefThetaOfMean_gaussianLoc, spefMean_gaussianLoc,
    spefLogPartition_gaussianLoc]
  ring

end GaussianWitness

end ProbabilityTheory
