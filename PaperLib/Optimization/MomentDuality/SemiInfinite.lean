module

public import Mathlib.MeasureTheory.Measure.FiniteMeasure
public import Mathlib.Topology.ContinuousMap.Compact

import PaperLib.Optimization.Minimax.SionMinimax
import Mathlib.MeasureTheory.Measure.Prokhorov

/-!
# Compact-Domain Semi-Infinite Moment Conic Duality

This module develops compact-domain semi-infinite moment conic linear programming over finite
nonnegative Borel measures on a compact Hausdorff space `T` with finitely many continuous moment
functions `g : ι → C(T, ℝ)`:

1. **Primal feasible set and mass normalization**: `Optimization.semiInfiniteMomentPrimal` of finite
   nonnegative Borel measures `μ : FiniteMeasure T` satisfying `c i ≤ ∫ t, g i t ∂(μ : Measure T)`
   for all `i`, together with `Optimization.isProbabilityMeasure_of_mem_semiInfiniteMomentPrimal`
   showing that opposite unit-constant moment pairs force `μ.mass = 1` and
   `IsProbabilityMeasure (μ : Measure T)`.
2. **Semi-infinite dual feasible set, dual objective, and adjoint operator**:
   `Optimization.semiInfiniteMomentDual` of nonnegative multipliers `y : ι → ℝ` satisfying
   `0 ≤ f t - ∑ i, y i * g i t` uniformly on `T`, `Optimization.semiInfiniteMomentDualObj`, and
   `Optimization.semiInfiniteMomentAdjoint` with `Optimization.integral_semiInfiniteMomentAdjoint`.
3. **Weak duality, weak-star closedness, Prokhorov compactness, and primal attainment**:
   `Optimization.semiInfiniteMoment_weak_duality`,
   `Optimization.sSup_semiInfiniteMomentDualObj_le_sInf_integral`,
   `Optimization.isClosed_semiInfiniteMomentPrimal`, `Optimization.exists_strictNeg_of_neg_const`,
   `Optimization.exists_mass_le_of_strictNeg`, `Optimization.isCompact_semiInfiniteMomentPrimal`,
   `Optimization.exists_isLeast_integral_semiInfiniteMomentPrimal`, and
   `Optimization.semiInfiniteMomentDual_nonempty`.
4. **Strong semi-infinite conic duality without Slater interiority (Shapiro 2000, Corollary 3.1 /
   Barvinok 2002, §III.3.2)**: `Optimization.sSup_semiInfiniteMomentDualObj_eq_sInf_integral` and
   its corollary `Optimization.sSup_semiInfiniteMomentDualObj_eq_sInf_integral_of_neg_one`,
   proved by embedding bounded finite measures into `WeakDual ℝ C(T, ℝ)` and applying Sion's
   minimax theorem (`Optimization.iSup_iInf_eq_iInf_iSup_of_convexOn_concaveOn`).

## Main declarations

- `Optimization.semiInfiniteMomentPrimal`, `Optimization.semiInfiniteMomentPrimal_def`,
  `Optimization.mem_semiInfiniteMomentPrimal_iff`,
  `Optimization.isProbabilityMeasure_of_mem_semiInfiniteMomentPrimal`.
- `Optimization.semiInfiniteMomentDualObj`, `Optimization.semiInfiniteMomentDualObj_def`,
  `Optimization.semiInfiniteMomentDualObj_apply`, `Optimization.semiInfiniteMomentDual`,
  `Optimization.semiInfiniteMomentDual_def`, `Optimization.mem_semiInfiniteMomentDual_iff`,
  `Optimization.semiInfiniteMomentAdjoint`, `Optimization.semiInfiniteMomentAdjoint_def`,
  `Optimization.semiInfiniteMomentAdjoint_apply`, `Optimization.integral_semiInfiniteMomentAdjoint`.
- `Optimization.semiInfiniteMoment_weak_duality`,
  `Optimization.sSup_semiInfiniteMomentDualObj_le_sInf_integral`,
  `Optimization.isClosed_semiInfiniteMomentPrimal`, `Optimization.exists_strictNeg_of_neg_const`,
  `Optimization.exists_mass_le_of_strictNeg`, `Optimization.isCompact_semiInfiniteMomentPrimal`,
  `Optimization.exists_isLeast_integral_semiInfiniteMomentPrimal`,
  `Optimization.semiInfiniteMomentDual_nonempty`.
- `Optimization.sSup_semiInfiniteMomentDualObj_eq_sInf_integral`,
  `Optimization.sSup_semiInfiniteMomentDualObj_eq_sInf_integral_of_neg_one`.
-/

open MeasureTheory Set
open scoped ENNReal NNReal BigOperators

namespace Optimization

/-! ### 1. Primal Feasible Set and Normalization -/

section Primal

variable {T ι : Type*} [TopologicalSpace T] [MeasurableSpace T]

/-- The primal feasible set of finite nonnegative Borel measures `μ : FiniteMeasure T` satisfying
the moment lower bounds `c i ≤ ∫ t, g i t ∂(μ : Measure T)` for all `i : ι`. -/
@[expose] public def semiInfiniteMomentPrimal (g : ι → C(T, ℝ)) (c : ι → ℝ) :
    Set (FiniteMeasure T) :=
  {μ : FiniteMeasure T | ∀ i, c i ≤ ∫ t, g i t ∂(μ : Measure T)}

/-- Definitional set equality for `Optimization.semiInfiniteMomentPrimal`. -/
public lemma semiInfiniteMomentPrimal_def (g : ι → C(T, ℝ)) (c : ι → ℝ) :
    semiInfiniteMomentPrimal g c =
      {μ : FiniteMeasure T | ∀ i, c i ≤ ∫ t, g i t ∂(μ : Measure T)} := rfl

/-- Characterization of membership in `Optimization.semiInfiniteMomentPrimal`. -/
public lemma mem_semiInfiniteMomentPrimal_iff {g : ι → C(T, ℝ)} {c : ι → ℝ}
    {μ : FiniteMeasure T} :
    μ ∈ semiInfiniteMomentPrimal g c ↔ ∀ i, c i ≤ ∫ t, g i t ∂(μ : Measure T) := .rfl

/-- Opposite unit-constant moment inequalities force any primal-feasible finite measure to have
total mass `1` and hence be a probability measure. -/
public theorem isProbabilityMeasure_of_mem_semiInfiniteMomentPrimal
    {g : ι → C(T, ℝ)} {c : ι → ℝ} {μ : FiniteMeasure T}
    (hμ : μ ∈ semiInfiniteMomentPrimal g c) {i₁ i₂ : ι}
    (hg₁ : ∀ t, g i₁ t = 1) (hc₁ : c i₁ = 1)
    (hg₂ : ∀ t, g i₂ t = -1) (hc₂ : c i₂ = -1) :
    μ.mass = 1 ∧ IsProbabilityMeasure (μ : Measure T) := by
  have h1 : (1 : ℝ) ≤ (μ.mass : ℝ) := by
    have hge := hμ i₁
    simp_rw [hg₁] at hge
    rw [hc₁, integral_const, smul_eq_mul, mul_one, FiniteMeasure.measureReal_eq_coe_coeFn] at hge
    exact hge
  have h2 : (-1 : ℝ) ≤ -(μ.mass : ℝ) := by
    have hge := hμ i₂
    simp_rw [hg₂] at hge
    rw [hc₂, integral_const, smul_eq_mul, mul_neg, mul_one,
      FiniteMeasure.measureReal_eq_coe_coeFn] at hge
    exact hge
  have hmass_real : (μ.mass : ℝ) = 1 := le_antisymm (by linarith) h1
  have hmass : μ.mass = 1 := NNReal.coe_inj.mp hmass_real
  refine ⟨hmass, ⟨?_⟩⟩
  rw [← FiniteMeasure.ennreal_mass, hmass, ENNReal.coe_one]

end Primal

/-! ### 2. Semi-Infinite Dual Feasible Set, Dual Objective, and Adjoint Operator -/

section DualObj

variable {ι : Type*} [Fintype ι]

/-- The semi-infinite moment dual objective at multiplier `y : ι → ℝ`, namely `∑ i, c i * y i`. -/
@[expose] public noncomputable def semiInfiniteMomentDualObj (c : ι → ℝ) (y : ι → ℝ) : ℝ :=
  ∑ i, c i * y i

/-- Definitional formula for `Optimization.semiInfiniteMomentDualObj`. -/
public lemma semiInfiniteMomentDualObj_def (c : ι → ℝ) (y : ι → ℝ) :
    semiInfiniteMomentDualObj c y = ∑ i, c i * y i := rfl

/-- Evaluation formula for `Optimization.semiInfiniteMomentDualObj`. -/
@[simp, grind =]
public lemma semiInfiniteMomentDualObj_apply (c : ι → ℝ) (y : ι → ℝ) :
    semiInfiniteMomentDualObj c y = ∑ i, c i * y i := rfl

end DualObj

section Dual

variable {T ι : Type*} [TopologicalSpace T] [Fintype ι]

/-- The semi-infinite moment dual feasible set of nonnegative multipliers `y : ι → ℝ` satisfying
`0 ≤ f t - ∑ i, y i * g i t` pointwise for every `t : T`. -/
@[expose] public def semiInfiniteMomentDual (g : ι → C(T, ℝ)) (f : C(T, ℝ)) : Set (ι → ℝ) :=
  {y : ι → ℝ | (∀ i, 0 ≤ y i) ∧ ∀ t : T, 0 ≤ f t - ∑ i, y i * g i t}

/-- Definitional set equality for `Optimization.semiInfiniteMomentDual`. -/
public lemma semiInfiniteMomentDual_def (g : ι → C(T, ℝ)) (f : C(T, ℝ)) :
    semiInfiniteMomentDual g f =
      {y : ι → ℝ | (∀ i, 0 ≤ y i) ∧ ∀ t : T, 0 ≤ f t - ∑ i, y i * g i t} := rfl

/-- Characterization of membership in `Optimization.semiInfiniteMomentDual`. -/
public lemma mem_semiInfiniteMomentDual_iff {g : ι → C(T, ℝ)} {f : C(T, ℝ)} {y : ι → ℝ} :
    y ∈ semiInfiniteMomentDual g f ↔
      (∀ i, 0 ≤ y i) ∧ ∀ t : T, 0 ≤ f t - ∑ i, y i * g i t := .rfl

/-- The adjoint linear operator mapping `y : ι → ℝ` to the continuous function
`∑ i, y i • g i : C(T, ℝ)`. -/
@[expose] public noncomputable def semiInfiniteMomentAdjoint (g : ι → C(T, ℝ)) (y : ι → ℝ) :
    C(T, ℝ) :=
  ∑ i, y i • g i

/-- Definitional formula for `Optimization.semiInfiniteMomentAdjoint`. -/
public lemma semiInfiniteMomentAdjoint_def (g : ι → C(T, ℝ)) (y : ι → ℝ) :
    semiInfiniteMomentAdjoint g y = ∑ i, y i • g i := rfl

/-- Pointwise evaluation formula for `Optimization.semiInfiniteMomentAdjoint`. -/
@[simp, grind =]
public lemma semiInfiniteMomentAdjoint_apply (g : ι → C(T, ℝ)) (y : ι → ℝ) (t : T) :
    semiInfiniteMomentAdjoint g y t = ∑ i, y i * g i t := by
  simp [semiInfiniteMomentAdjoint]

private lemma continuousMap_integrable [CompactSpace T] [MeasurableSpace T] [BorelSpace T]
    (μ : FiniteMeasure T) (h : C(T, ℝ)) :
    Integrable (fun t ↦ h t) (μ : Measure T) :=
  (ContinuousMap.equivBoundedOfCompact T ℝ h).integrable (μ : Measure T)

/-- **Adjoint identity**: integrating `semiInfiniteMomentAdjoint g y` against a finite Borel
measure `μ` on a compact space yields `∑ i, y i * ∫ t, g i t ∂(μ : Measure T)`. -/
public theorem integral_semiInfiniteMomentAdjoint [CompactSpace T] [MeasurableSpace T]
    [BorelSpace T] (g : ι → C(T, ℝ)) (y : ι → ℝ) (μ : FiniteMeasure T) :
    ∫ t, semiInfiniteMomentAdjoint g y t ∂(μ : Measure T) =
      ∑ i, y i * ∫ t, g i t ∂(μ : Measure T) := by
  have hint : ∀ i, Integrable (fun t ↦ y i * g i t) (μ : Measure T) := fun i ↦
    (continuousMap_integrable μ (g i)).const_mul (y i)
  simp_rw [semiInfiniteMomentAdjoint_apply]
  rw [integral_finsetSum _ fun i _ ↦ hint i]
  simp_rw [integral_const_mul]

end Dual

/-! ### 3. Weak Duality, Closedness, Compactness, and Primal Attainment -/

section WeakCompactAttainment

section WeakAndClosed

variable {T ι : Type*} [TopologicalSpace T] [CompactSpace T] [MeasurableSpace T] [BorelSpace T]

/-- **Pointwise weak semi-infinite moment duality**: for any primal-feasible measure
`μ ∈ semiInfiniteMomentPrimal g c` and dual-feasible multiplier `y ∈ semiInfiniteMomentDual g f`,
`semiInfiniteMomentDualObj c y ≤ ∫ t, f t ∂(μ : Measure T)`. -/
public theorem semiInfiniteMoment_weak_duality [Fintype ι] {g : ι → C(T, ℝ)} {c : ι → ℝ}
    {f : C(T, ℝ)} {μ : FiniteMeasure T} {y : ι → ℝ}
    (hμ : μ ∈ semiInfiniteMomentPrimal g c) (hy : y ∈ semiInfiniteMomentDual g f) :
    semiInfiniteMomentDualObj c y ≤ ∫ t, f t ∂(μ : Measure T) := by
  obtain ⟨hy0, hslack⟩ := hy
  have hint_adj : Integrable (fun t ↦ semiInfiniteMomentAdjoint g y t) (μ : Measure T) :=
    continuousMap_integrable μ (semiInfiniteMomentAdjoint g y)
  have hint_f : Integrable (fun t ↦ f t) (μ : Measure T) := continuousMap_integrable μ f
  have hpt : ∀ t : T, semiInfiniteMomentAdjoint g y t ≤ f t := fun t ↦ by
    rw [semiInfiniteMomentAdjoint_apply]
    linarith [hslack t]
  have hint_mono :
      ∫ t, semiInfiniteMomentAdjoint g y t ∂(μ : Measure T) ≤ ∫ t, f t ∂(μ : Measure T) :=
    integral_mono hint_adj hint_f hpt
  rw [integral_semiInfiniteMomentAdjoint] at hint_mono
  have hsum : ∑ i, c i * y i ≤ ∑ i, y i * ∫ t, g i t ∂(μ : Measure T) := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [mul_comm (c i) (y i)]
    exact mul_le_mul_of_nonneg_left (hμ i) (hy0 i)
  rw [semiInfiniteMomentDualObj_apply]
  exact hsum.trans hint_mono

/-- **Sup–inf weak semi-infinite moment duality**: when both the primal and dual feasible sets are
nonempty, the dual supremum is at most the primal infimum. -/
public theorem sSup_semiInfiniteMomentDualObj_le_sInf_integral [Fintype ι] {g : ι → C(T, ℝ)}
    {c : ι → ℝ} {f : C(T, ℝ)} (hneP : (semiInfiniteMomentPrimal g c).Nonempty)
    (hneD : (semiInfiniteMomentDual g f).Nonempty) :
    sSup (semiInfiniteMomentDualObj c '' semiInfiniteMomentDual g f) ≤
      sInf ((fun μ : FiniteMeasure T ↦ ∫ t, f t ∂(μ : Measure T)) ''
        semiInfiniteMomentPrimal g c) := by
  refine csSup_le (hneD.image _) ?_
  rintro _ ⟨y, hy, rfl⟩
  refine le_csInf (hneP.image _) ?_
  rintro _ ⟨μ, hμ, rfl⟩
  exact semiInfiniteMoment_weak_duality hμ hy

/-- The primal feasible set `Optimization.semiInfiniteMomentPrimal g c` is closed in
`FiniteMeasure T` with respect to the topology of weak convergence. -/
public theorem isClosed_semiInfiniteMomentPrimal (g : ι → C(T, ℝ)) (c : ι → ℝ) :
    IsClosed (semiInfiniteMomentPrimal g c) := by
  have heq :
      semiInfiniteMomentPrimal g c =
        ⋂ i : ι, (fun μ : FiniteMeasure T ↦ ∫ t, g i t ∂(μ : Measure T)) ⁻¹' Set.Ici (c i) := by
    ext μ
    simp [mem_semiInfiniteMomentPrimal_iff]
  rw [heq]
  exact isClosed_iInter fun i ↦
    isClosed_Ici.preimage (FiniteMeasure.continuous_integral_continuousMap (g i))

end WeakAndClosed

section StrictNegHelpers

variable {T ι : Type*} [TopologicalSpace T] [Fintype ι]

/-- Whenever some constraint function `g i₀` is identically `-1`, the single-coordinate unit
weight `Pi.single i₀ 1` witnesses the strict negativity condition `hw`. -/
public theorem exists_strictNeg_of_neg_const {g : ι → C(T, ℝ)}
    (hneg : ∃ i₀ : ι, ∀ t : T, g i₀ t = -1) :
    ∃ w : ι → ℝ, (∀ i, 0 ≤ w i) ∧ ∀ t : T, ∑ i, w i * g i t < 0 := by
  classical
  obtain ⟨i₀, hi₀⟩ := hneg
  refine ⟨Pi.single i₀ 1, fun i ↦ ?_, fun t ↦ ?_⟩
  · by_cases hi : i = i₀ <;> simp [hi]
  · have hsum : ∑ i, (Pi.single i₀ (1 : ℝ) : ι → ℝ) i * g i t = g i₀ t := by
      simp [Pi.single_apply]
    rw [hsum, hi₀ t]
    norm_num

private lemma exists_neg_gap_of_strictNeg [CompactSpace T] [Nonempty T]
    {g : ι → C(T, ℝ)} (hw : ∃ w : ι → ℝ, (∀ i, 0 ≤ w i) ∧ ∀ t : T, ∑ i, w i * g i t < 0) :
    ∃ (w : ι → ℝ) (δ : ℝ), (∀ i, 0 ≤ w i) ∧ 0 < δ ∧ ∀ t : T, ∑ i, w i * g i t ≤ -δ := by
  obtain ⟨w, hw0, hwlt⟩ := hw
  obtain ⟨t₀, -, ht₀⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
    (semiInfiniteMomentAdjoint g w).continuous.continuousOn
  let δ : ℝ := -(∑ i, w i * g i t₀)
  have hδ : 0 < δ := neg_pos.mpr (hwlt t₀)
  refine ⟨w, δ, hw0, hδ, fun t ↦ ?_⟩
  have hle : semiInfiniteMomentAdjoint g w t ≤ semiInfiniteMomentAdjoint g w t₀ :=
    ht₀ (Set.mem_univ t)
  simp only [semiInfiniteMomentAdjoint_apply] at hle
  dsimp [δ]
  linarith

private lemma mass_le_of_strictNeg_gap [CompactSpace T] [MeasurableSpace T] [BorelSpace T]
    {g : ι → C(T, ℝ)} {c : ι → ℝ} {w : ι → ℝ} {δ : ℝ}
    (hw0 : ∀ i, 0 ≤ w i) (hδ : 0 < δ) (hbound : ∀ t : T, ∑ i, w i * g i t ≤ -δ)
    {μ : FiniteMeasure T} (hμ : μ ∈ semiInfiniteMomentPrimal g c) :
    μ.mass ≤ Real.toNNReal (-(∑ i, c i * w i) / δ) := by
  have hint_adj : Integrable (fun t ↦ semiInfiniteMomentAdjoint g w t) (μ : Measure T) :=
    continuousMap_integrable μ (semiInfiniteMomentAdjoint g w)
  have hle_int : ∫ t, semiInfiniteMomentAdjoint g w t ∂(μ : Measure T) ≤
      ∫ _, (-δ) ∂(μ : Measure T) := by
    refine integral_mono hint_adj (integrable_const (-δ)) fun t ↦ ?_
    rw [semiInfiniteMomentAdjoint_apply]
    exact hbound t
  rw [integral_semiInfiniteMomentAdjoint, integral_const, smul_eq_mul,
    FiniteMeasure.measureReal_eq_coe_coeFn, ← FiniteMeasure.mass] at hle_int
  have hsum_ge : ∑ i, c i * w i ≤ ∑ i, w i * ∫ t, g i t ∂(μ : Measure T) := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [mul_comm (c i) (w i)]
    exact mul_le_mul_of_nonneg_left (hμ i) (hw0 i)
  have hmul : (μ.mass : ℝ) * δ ≤ -(∑ i, c i * w i) := by linarith
  have hdiv : (μ.mass : ℝ) ≤ -(∑ i, c i * w i) / δ := (le_div_iff₀ hδ).mpr hmul
  exact NNReal.coe_le_coe.mp (hdiv.trans (Real.le_coe_toNNReal _))

/-- Under the strict negativity condition `hw`, every measure in
`Optimization.semiInfiniteMomentPrimal g c` satisfies a uniform total-mass upper bound. -/
public theorem exists_mass_le_of_strictNeg [CompactSpace T] [MeasurableSpace T] [BorelSpace T]
    {g : ι → C(T, ℝ)} {c : ι → ℝ}
    (hw : ∃ w : ι → ℝ, (∀ i, 0 ≤ w i) ∧ ∀ t : T, ∑ i, w i * g i t < 0) :
    ∃ C : ℝ≥0, ∀ μ ∈ semiInfiniteMomentPrimal g c, μ.mass ≤ C := by
  rcases isEmpty_or_nonempty T with hT | hT
  · refine ⟨0, fun μ _ ↦ ?_⟩
    have huniv : (μ : Measure T) Set.univ = 0 := by simp [Set.univ_eq_empty_iff.mpr hT]
    have hmass0 : μ.mass = 0 := by
      rw [← ENNReal.coe_inj, FiniteMeasure.ennreal_mass, huniv, ENNReal.coe_zero]
    simp [hmass0]
  · obtain ⟨w, δ, hw0, hδ, hbound⟩ := exists_neg_gap_of_strictNeg hw
    exact ⟨Real.toNNReal (-(∑ i, c i * w i) / δ),
      fun μ hμ ↦ mass_le_of_strictNeg_gap hw0 hδ hbound hμ⟩

/-- **Prokhorov compactness of the primal feasible set**: under the strict negativity condition
`hw`, `Optimization.semiInfiniteMomentPrimal g c` is compact in `FiniteMeasure T`. -/
public theorem isCompact_semiInfiniteMomentPrimal [T2Space T] [CompactSpace T] [MeasurableSpace T]
    [BorelSpace T] {g : ι → C(T, ℝ)} {c : ι → ℝ}
    (hw : ∃ w : ι → ℝ, (∀ i, 0 ≤ w i) ∧ ∀ t : T, ∑ i, w i * g i t < 0) :
    IsCompact (semiInfiniteMomentPrimal g c) := by
  obtain ⟨C, hC⟩ := exists_mass_le_of_strictNeg (c := c) hw
  exact IsCompact.of_isClosed_subset
    (isCompact_setOfPred_finiteMeasure_le_of_compactSpace T C)
    (isClosed_semiInfiniteMomentPrimal g c) hC

/-- **Primal attainment**: when `Optimization.semiInfiniteMomentPrimal g c` is nonempty and `hw`
holds, the primal infimum is attained by a measure `μ* ∈ semiInfiniteMomentPrimal g c`. -/
public theorem exists_isLeast_integral_semiInfiniteMomentPrimal [T2Space T] [CompactSpace T]
    [MeasurableSpace T] [BorelSpace T] {g : ι → C(T, ℝ)} {c : ι → ℝ} (f : C(T, ℝ))
    (hne : (semiInfiniteMomentPrimal g c).Nonempty)
    (hw : ∃ w : ι → ℝ, (∀ i, 0 ≤ w i) ∧ ∀ t : T, ∑ i, w i * g i t < 0) :
    ∃ μStar ∈ semiInfiniteMomentPrimal g c,
      IsLeast ((fun μ : FiniteMeasure T ↦ ∫ t, f t ∂(μ : Measure T)) ''
        semiInfiniteMomentPrimal g c) (∫ t, f t ∂(μStar : Measure T)) := by
  have hcomp : IsCompact (semiInfiniteMomentPrimal g c) := isCompact_semiInfiniteMomentPrimal hw
  obtain ⟨μStar, hμStar, hmin⟩ :=
    hcomp.exists_isMinOn hne (FiniteMeasure.continuous_integral_continuousMap f).continuousOn
  refine ⟨μStar, hμStar, ⟨μStar, hμStar, rfl⟩, ?_⟩
  rintro _ ⟨μ, hμ, rfl⟩
  exact hmin hμ

/-- **Dual feasibility**: under the strict negativity condition `hw`, the semi-infinite dual
feasible set `Optimization.semiInfiniteMomentDual g f` is nonempty for every continuous `f`. -/
public theorem semiInfiniteMomentDual_nonempty [CompactSpace T] {g : ι → C(T, ℝ)} (f : C(T, ℝ))
    (hw : ∃ w : ι → ℝ, (∀ i, 0 ≤ w i) ∧ ∀ t : T, ∑ i, w i * g i t < 0) :
    (semiInfiniteMomentDual g f).Nonempty := by
  rcases isEmpty_or_nonempty T with hT | hT
  · exact ⟨0, fun _ ↦ le_rfl, fun t ↦ IsEmpty.elim hT t⟩
  · obtain ⟨w, δ, hw0, hδ, hbound⟩ := exists_neg_gap_of_strictNeg hw
    obtain ⟨t₁, -, ht₁⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty f.continuous.continuousOn
    let r : ℝ := max 0 (-(f t₁) / δ)
    refine ⟨r • w, fun i ↦ mul_nonneg (le_max_left _ _) (hw0 i), fun t ↦ ?_⟩
    have hf : f t₁ ≤ f t := ht₁ (Set.mem_univ t)
    have hsum_eq : ∑ i, (r • w) i * g i t = r * ∑ i, w i * g i t := by
      simp_rw [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
    have hr_ge : -(f t₁) / δ ≤ r := le_max_right _ _
    have hr0 : 0 ≤ r := le_max_left _ _
    have hmul1 : r * (∑ i, w i * g i t) ≤ r * (-δ) := mul_le_mul_of_nonneg_left (hbound t) hr0
    have hmul2 : -(f t₁) ≤ r * δ := (div_le_iff₀ hδ).mp hr_ge
    rw [hsum_eq]
    linarith

end StrictNegHelpers

end WeakCompactAttainment

/-! ### 4. Strong Semi-Infinite Conic Duality (Zero Duality Gap) -/

section StrongDuality

private noncomputable def toWeakDualContinuous {T : Type*}
    [TopologicalSpace T] [CompactSpace T] [MeasurableSpace T] [BorelSpace T]
    (μ : FiniteMeasure T) : WeakDual ℝ C(T, ℝ) :=
  StrongDual.toWeakDual <| LinearMap.mkContinuous
    { toFun := fun h ↦ ∫ t, h t ∂(μ : Measure T)
      map_add' := fun h₁ h₂ ↦
        integral_add (continuousMap_integrable μ h₁) (continuousMap_integrable μ h₂)
      map_smul' := fun r h ↦ by
        simp only [ContinuousMap.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        exact integral_const_mul r _ }
    (μ.mass : ℝ)
    (fun h ↦ by
      simpa [FiniteMeasure.measureReal_eq_coe_coeFn, FiniteMeasure.mass] using
        BoundedContinuousFunction.norm_integral_le_mul_norm
          (μ : Measure T) (BoundedContinuousFunction.mkOfCompact h))

private lemma toWeakDualContinuous_apply {T : Type*}
    [TopologicalSpace T] [CompactSpace T] [MeasurableSpace T] [BorelSpace T]
    (μ : FiniteMeasure T) (h : C(T, ℝ)) :
    toWeakDualContinuous μ h = ∫ t, h t ∂(μ : Measure T) := rfl

private lemma continuous_toWeakDualContinuous {T : Type*}
    [TopologicalSpace T] [CompactSpace T] [MeasurableSpace T] [BorelSpace T] :
    Continuous (toWeakDualContinuous (T := T)) :=
  WeakDual.continuous_of_continuous_eval fun h ↦
    FiniteMeasure.continuous_integral_continuousMap h

private lemma weakDual_zero_apply {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] (h : E) :
    (0 : WeakDual ℝ E) h = 0 := by
  rw [← WeakDual.toStrongDual_apply, map_zero, zero_apply]

private lemma weakDual_add_apply {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] (Λ₁ Λ₂ : WeakDual ℝ E) (h : E) :
    (Λ₁ + Λ₂) h = Λ₁ h + Λ₂ h := by
  rw [← WeakDual.toStrongDual_apply, map_add, add_apply, WeakDual.toStrongDual_apply,
    WeakDual.toStrongDual_apply]

private lemma weakDual_smul_apply {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] (a : ℝ) (Λ : WeakDual ℝ E) (h : E) :
    (a • Λ) h = a * Λ h := by
  rw [← WeakDual.toStrongDual_apply, map_smul, smul_apply, smul_eq_mul,
    WeakDual.toStrongDual_apply]

private lemma toWeakDualContinuous_zero {T : Type*}
    [TopologicalSpace T] [CompactSpace T] [MeasurableSpace T] [BorelSpace T] :
    toWeakDualContinuous (0 : FiniteMeasure T) = 0 := by
  refine DFunLike.ext _ _ fun h ↦ ?_
  rw [toWeakDualContinuous_apply, weakDual_zero_apply]
  simp

private lemma toWeakDualContinuous_add {T : Type*}
    [TopologicalSpace T] [CompactSpace T] [MeasurableSpace T] [BorelSpace T]
    (μ₁ μ₂ : FiniteMeasure T) :
    toWeakDualContinuous (μ₁ + μ₂) = toWeakDualContinuous μ₁ + toWeakDualContinuous μ₂ := by
  refine DFunLike.ext _ _ fun h ↦ ?_
  rw [toWeakDualContinuous_apply, weakDual_add_apply, toWeakDualContinuous_apply,
    toWeakDualContinuous_apply, FiniteMeasure.toMeasure_add]
  exact integral_add_measure (continuousMap_integrable μ₁ h) (continuousMap_integrable μ₂ h)

private lemma toWeakDualContinuous_smul {T : Type*}
    [TopologicalSpace T] [CompactSpace T] [MeasurableSpace T] [BorelSpace T]
    (r : ℝ≥0) (μ : FiniteMeasure T) :
    toWeakDualContinuous (r • μ) = (r : ℝ) • toWeakDualContinuous μ := by
  refine DFunLike.ext _ _ fun h ↦ ?_
  rw [toWeakDualContinuous_apply, weakDual_smul_apply, toWeakDualContinuous_apply,
    FiniteMeasure.toMeasure_smul, integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul]

private lemma continuous_sum_univ {X ι M : Type*} [TopologicalSpace X] [Fintype ι]
    [AddCommMonoid M] [TopologicalSpace M] [ContinuousAdd M]
    {φ : ι → X → M} (hφ : ∀ i, Continuous (φ i)) :
    Continuous (fun x ↦ ∑ i, φ i x) := by
  classical
  have hmem : ∀ s : Finset ι, Continuous (fun x ↦ ∑ i ∈ s, φ i x) := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hφ a).add ih
  exact hmem Finset.univ

private lemma ereal_neg_iInf {α : Sort*} (f : α → EReal) :
    -(⨅ x, f x) = ⨆ x, -f x := by
  refine le_antisymm ?_ ?_
  · rw [EReal.neg_le, le_iInf_iff]
    exact fun x ↦ EReal.neg_le_of_neg_le (le_iSup (fun y ↦ -f y) x)
  · exact iSup_le fun x ↦ EReal.neg_le_neg_iff.mpr (iInf_le f x)

private lemma ereal_neg_iSup {α : Sort*} (f : α → EReal) :
    -(⨆ x, f x) = ⨅ x, -f x := by
  have h := ereal_neg_iInf (fun x ↦ -f x)
  simp only [neg_neg] at h
  rw [← h, neg_neg]

/-- **Strong semi-infinite conic moment duality (zero duality gap)**: over a compact Hausdorff
space `T` with finite index `ι`, if `Optimization.semiInfiniteMomentPrimal g c` is nonempty and
there exists `w ≥ 0` with `∑ i, w i * g i t < 0` for all `t : T`, then
`sSup (semiInfiniteMomentDualObj c '' semiInfiniteMomentDual g f)` equals
`sInf ((fun μ ↦ ∫ t, f t ∂(μ : Measure T)) '' semiInfiniteMomentPrimal g c)`. -/
theorem sSup_semiInfiniteMomentDualObj_eq_sInf_integral
    {T ι : Type*} [TopologicalSpace T] [T2Space T] [CompactSpace T] [MeasurableSpace T]
    [BorelSpace T] [Fintype ι] {g : ι → C(T, ℝ)} {c : ι → ℝ} (f : C(T, ℝ))
    (hne : (semiInfiniteMomentPrimal g c).Nonempty)
    (hw : ∃ w : ι → ℝ, (∀ i, 0 ≤ w i) ∧ ∀ t : T, ∑ i, w i * g i t < 0) :
    sSup (semiInfiniteMomentDualObj c '' semiInfiniteMomentDual g f) =
      sInf ((fun μ : FiniteMeasure T ↦ ∫ t, f t ∂(μ : Measure T)) ''
        semiInfiniteMomentPrimal g c) := by
  have hneD : (semiInfiniteMomentDual g f).Nonempty := semiInfiniteMomentDual_nonempty f hw
  have hweak :
      sSup (semiInfiniteMomentDualObj c '' semiInfiniteMomentDual g f) ≤
        sInf ((fun μ : FiniteMeasure T ↦ ∫ t, f t ∂(μ : Measure T)) ''
          semiInfiniteMomentPrimal g c) :=
    sSup_semiInfiniteMomentDualObj_le_sInf_integral hne hneD
  let pStar : ℝ :=
    sInf ((fun μ : FiniteMeasure T ↦ ∫ t, f t ∂(μ : Measure T)) '' semiInfiniteMomentPrimal g c)
  let dStar : ℝ := sSup (semiInfiniteMomentDualObj c '' semiInfiniteMomentDual g f)
  rcases isEmpty_or_nonempty T with hT | hT
  · obtain ⟨μ₀, hμ₀⟩ := hne
    have hzero : ∀ (μ : FiniteMeasure T) (h : C(T, ℝ)), ∫ t, h t ∂(μ : Measure T) = 0 := by
      intro μ h
      have hμ_empty : (μ : Measure T) = 0 := Measure.eq_zero_of_isEmpty (μ : Measure T)
      rw [hμ_empty, integral_zero_measure]
    have hc0 : ∀ i, c i ≤ 0 := fun i ↦ by
      have hle := hμ₀ i
      rwa [hzero μ₀ (g i)] at hle
    have hp0 : pStar = 0 := by
      have himg : ((fun μ : FiniteMeasure T ↦ ∫ t, f t ∂(μ : Measure T)) ''
          semiInfiniteMomentPrimal g c) = {0} := by
        ext r
        simp only [Set.mem_image, Set.mem_singleton_iff]
        exact ⟨fun ⟨μ, _, hr⟩ ↦ hr.symm.trans (hzero μ f),
          fun hr ↦ ⟨μ₀, hμ₀, (hzero μ₀ f).trans hr.symm⟩⟩
      dsimp [pStar]
      rw [himg, csInf_singleton]
    have h0D : (0 : ι → ℝ) ∈ semiInfiniteMomentDual g f :=
      ⟨fun _ ↦ le_rfl, fun t ↦ IsEmpty.elim hT t⟩
    have hbddD : BddAbove (semiInfiniteMomentDualObj c '' semiInfiniteMomentDual g f) := by
      refine ⟨0, ?_⟩
      rintro _ ⟨y, hy, rfl⟩
      rw [semiInfiniteMomentDualObj_apply]
      exact Finset.sum_nonpos fun i _ ↦ mul_nonpos_of_nonpos_of_nonneg (hc0 i) (hy.1 i)
    have hd_ge : 0 ≤ dStar := by
      simpa [semiInfiniteMomentDualObj_apply] using le_csSup hbddD ⟨0, h0D, rfl⟩
    change dStar ≤ pStar at hweak
    exact le_antisymm hweak (by linarith)
  · obtain ⟨w, δ, hw0, hδ, hbound⟩ := exists_neg_gap_of_strictNeg hw
    let C : ℝ≥0 := Real.toNNReal (-(∑ i, c i * w i) / δ)
    have hC_ge : -(∑ i, c i * w i) / δ ≤ (C : ℝ) := Real.le_coe_toNNReal _
    have hmass_P : ∀ μ ∈ semiInfiniteMomentPrimal g c, μ.mass ≤ C :=
      fun μ hμ ↦ mass_le_of_strictNeg_gap hw0 hδ hbound hμ
    obtain ⟨μStar, hμStar, hleast⟩ := exists_isLeast_integral_semiInfiniteMomentPrimal f hne hw
    have hpStar_eq : ∫ t, f t ∂(μStar : Measure T) = pStar :=
      (hleast.csInf_eq).symm
    have hbddD : BddAbove (semiInfiniteMomentDualObj c '' semiInfiniteMomentDual g f) := by
      refine ⟨pStar, ?_⟩
      rintro _ ⟨y, hy, rfl⟩
      exact hpStar_eq ▸ semiInfiniteMoment_weak_duality hμStar hy
    let MC : Set (FiniteMeasure T) := {μ : FiniteMeasure T | μ.mass ≤ C}
    let K : Set (WeakDual ℝ C(T, ℝ)) := toWeakDualContinuous '' MC
    have hK_ne : K.Nonempty := ⟨toWeakDualContinuous 0, 0, by simp [MC], rfl⟩
    have hK_comp : IsCompact K :=
      (isCompact_setOfPred_finiteMeasure_le_of_compactSpace T C).image
        continuous_toWeakDualContinuous
    have hK_conv : Convex ℝ K := by
      rintro _ ⟨μ₁, hμ₁, rfl⟩ _ ⟨μ₂, hμ₂, rfl⟩ a b ha hb hab
      let a' : ℝ≥0 := Real.toNNReal a
      let b' : ℝ≥0 := Real.toNNReal b
      have ha' : (a' : ℝ) = a := Real.coe_toNNReal a ha
      have hb' : (b' : ℝ) = b := Real.coe_toNNReal b hb
      have hab' : a' + b' = 1 := NNReal.coe_inj.mp (by rw [NNReal.coe_add, ha', hb', hab]; rfl)
      let μ : FiniteMeasure T := a' • μ₁ + b' • μ₂
      have hμ_mass : μ.mass ≤ C := by
        calc μ.mass = a' * μ₁.mass + b' * μ₂.mass := by
              simp only [μ, FiniteMeasure.mass, FunLike.coe_add, FunLike.coe_smul,
                Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          _ ≤ a' * C + b' * C := add_le_add (mul_le_mul_of_nonneg_left hμ₁ (zero_le : 0 ≤ a'))
              (mul_le_mul_of_nonneg_left hμ₂ (zero_le : 0 ≤ b'))
          _ = (a' + b') * C := by ring
          _ = C := by rw [hab', one_mul]
      refine ⟨μ, hμ_mass, ?_⟩
      rw [toWeakDualContinuous_add, toWeakDualContinuous_smul, toWeakDualContinuous_smul, ha', hb']
    let Ymult : Set (ι → ℝ) := {y : ι → ℝ | ∀ i, 0 ≤ y i}
    have hY_conv : Convex ℝ Ymult := by
      intro y₁ hy₁ y₂ hy₂ a b ha hb _ i
      exact add_nonneg (mul_nonneg ha (hy₁ i)) (mul_nonneg hb (hy₂ i))
    let L : WeakDual ℝ C(T, ℝ) → (ι → ℝ) → ℝ :=
      fun Λ y ↦ Λ f + ∑ i, y i * (c i - Λ (g i))
    let negL : (ι → ℝ) → WeakDual ℝ C(T, ℝ) → ℝ := fun y Λ ↦ -L Λ y
    have hcont_y : ∀ Λ ∈ K, ContinuousOn (fun y ↦ negL y Λ) Ymult := fun Λ _ ↦ by
      refine Continuous.continuousOn ?_
      exact (continuous_const.add (continuous_sum_univ fun i ↦
        (continuous_apply i).mul continuous_const)).neg
    have hconv_y : ∀ Λ ∈ K, ConvexOn ℝ Ymult (fun y ↦ negL y Λ) := by
      intro Λ _
      refine ⟨hY_conv, fun y₁ _ y₂ _ a b _ _ hab ↦ le_of_eq ?_⟩
      dsimp [negL, L]
      have hsum_aff :
          ∑ i, (a * y₁ i + b * y₂ i) * (c i - Λ (g i)) =
            a * (∑ i, y₁ i * (c i - Λ (g i))) + b * (∑ i, y₂ i * (c i - Λ (g i))) := by
        simp only [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
      rw [hsum_aff]
      have h1 : (a + b) * Λ f = Λ f := by rw [hab, one_mul]
      linarith
    have hcont_Λ : ∀ y ∈ Ymult, ContinuousOn (fun Λ ↦ negL y Λ) K := fun y _ ↦ by
      refine Continuous.continuousOn ?_
      exact ((WeakDual.eval_continuous f).add (continuous_sum_univ fun i ↦
        continuous_const.mul (continuous_const.sub (WeakDual.eval_continuous (g i))))).neg
    have hconc_Λ : ∀ y ∈ Ymult, ConcaveOn ℝ K (fun Λ ↦ negL y Λ) := by
      intro y _
      refine ⟨hK_conv, fun Λ₁ _ Λ₂ _ a b _ _ hab ↦ le_of_eq ?_⟩
      dsimp [negL, L]
      have hf_aff : (a • Λ₁ + b • Λ₂) f = a * Λ₁ f + b * Λ₂ f := by
        rw [weakDual_add_apply, weakDual_smul_apply, weakDual_smul_apply]
      have hsum_aff :
          ∑ i, y i * (c i - (a • Λ₁ + b • Λ₂) (g i)) =
            a * (∑ i, y i * (c i - Λ₁ (g i))) + b * (∑ i, y i * (c i - Λ₂ (g i))) := by
        simp_rw [weakDual_add_apply, weakDual_smul_apply]
        calc ∑ i, y i * (c i - (a * Λ₁ (g i) + b * Λ₂ (g i)))
            = ∑ i, (a * (y i * (c i - Λ₁ (g i))) + b * (y i * (c i - Λ₂ (g i)))) := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              nth_rw 1 [← one_mul (c i), ← hab]
              ring
          _ = a * (∑ i, y i * (c i - Λ₁ (g i))) + b * (∑ i, y i * (c i - Λ₂ (g i))) := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      rw [hf_aff, hsum_aff]
      linarith
    have hminimax_neg :=
      iSup_iInf_eq_iInf_iSup_of_convexOn_concaveOn hK_ne hK_conv hK_comp
        hcont_y hconv_y hcont_Λ hconc_Λ
    have hminimax :
        (⨅ Λ ∈ K, ⨆ y ∈ Ymult, (L Λ y : EReal)) =
          ⨆ y ∈ Ymult, ⨅ Λ ∈ K, (L Λ y : EReal) := by
      have hneg_eq := congrArg Neg.neg hminimax_neg
      simpa only [ereal_neg_iSup, ereal_neg_iInf, negL, neg_neg, EReal.coe_neg] using hneg_eq
    have hpStar_le_inf_sup : (pStar : EReal) ≤ ⨅ Λ ∈ K, ⨆ y ∈ Ymult, (L Λ y : EReal) := by
      refine le_iInf₂ fun Λ hΛ ↦ ?_
      rcases hΛ with ⟨μ, hμMC, rfl⟩
      by_cases hμP : μ ∈ semiInfiniteMomentPrimal g c
      · have hp_le : pStar ≤ ∫ t, f t ∂(μ : Measure T) :=
          hpStar_eq ▸ hleast.2 ⟨μ, hμP, rfl⟩
        refine le_iSup₂_of_le (0 : ι → ℝ) (fun _ ↦ le_rfl) ?_
        have hL0 : L (toWeakDualContinuous μ) 0 = ∫ t, f t ∂(μ : Measure T) := by
          simp [L, toWeakDualContinuous_apply]
        rw [hL0]
        exact EReal.coe_le_coe_iff.mpr hp_le
      · rw [mem_semiInfiniteMomentPrimal_iff] at hμP
        push Not at hμP
        obtain ⟨i₀, hi₀⟩ := hμP
        have hgap : 0 < c i₀ - toWeakDualContinuous μ (g i₀) := by
          rw [toWeakDualContinuous_apply]
          exact sub_pos.mpr hi₀
        classical
        let R : ℝ := max 0 ((pStar - toWeakDualContinuous μ f) /
          (c i₀ - toWeakDualContinuous μ (g i₀)))
        let yR : ι → ℝ := R • Pi.single i₀ 1
        have hyR : yR ∈ Ymult := fun i ↦ by
          dsimp [yR]
          exact mul_nonneg (le_max_left _ _) (by by_cases hi : i = i₀ <;> simp [hi])
        have hL_yR :
            L (toWeakDualContinuous μ) yR =
              toWeakDualContinuous μ f + R * (c i₀ - toWeakDualContinuous μ (g i₀)) := by
          dsimp [L, yR]
          congr 1
          rw [Finset.sum_eq_single i₀]
          · simp
          · intro j _ hj; simp [Pi.single_eq_of_ne hj]
          · intro h; exact absurd (Finset.mem_univ i₀) h
        have hp_le_R : pStar ≤ L (toWeakDualContinuous μ) yR := by
          rw [hL_yR]
          have hR_ge : (pStar - toWeakDualContinuous μ f) /
              (c i₀ - toWeakDualContinuous μ (g i₀)) ≤ R := le_max_right _ _
          have hmul := (div_le_iff₀ hgap).mp hR_ge
          linarith
        exact le_iSup₂_of_le yR hyR (EReal.coe_le_coe_iff.mpr hp_le_R)
    have hsup_inf_le_dStar :
        (⨆ y ∈ Ymult, ⨅ Λ ∈ K, (L Λ y : EReal)) ≤ (dStar : EReal) := by
      refine iSup₂_le fun y hy ↦ ?_
      let slack : C(T, ℝ) := f - semiInfiniteMomentAdjoint g y
      obtain ⟨t₁, -, ht₁⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty
        slack.continuous.continuousOn
      let my : ℝ := f t₁ - ∑ i, y i * g i t₁
      have hmy_le : ∀ t : T, my ≤ f t - ∑ i, y i * g i t := fun t ↦ by
        have hle := ht₁ (Set.mem_univ t)
        simpa [slack, my, semiInfiniteMomentAdjoint_apply] using hle
      by_cases hmy0 : 0 ≤ my
      · have hyD : y ∈ semiInfiniteMomentDual g f :=
          ⟨hy, fun t ↦ hmy0.trans (hmy_le t)⟩
        have h0K : (0 : WeakDual ℝ C(T, ℝ)) ∈ K :=
          ⟨0, by simp [MC], toWeakDualContinuous_zero⟩
        have hL0 : L 0 y = semiInfiniteMomentDualObj c y := by
          dsimp only [L]
          simp only [weakDual_zero_apply, sub_zero, zero_add, semiInfiniteMomentDualObj_apply]
          exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
        have hd_ge : semiInfiniteMomentDualObj c y ≤ dStar :=
          le_csSup hbddD ⟨y, hyD, rfl⟩
        exact iInf₂_le_of_le 0 h0K (by rw [hL0]; exact EReal.coe_le_coe_iff.mpr hd_ge)
      · push Not at hmy0
        let δ₁ : FiniteMeasure T := ⟨Measure.dirac t₁, inferInstance⟩
        let μ₁ : FiniteMeasure T := C • δ₁
        have hδ₁_mass : δ₁.mass = 1 := by
          rw [← ENNReal.coe_inj, FiniteMeasure.ennreal_mass]
          simp [δ₁]
        have hμ₁_mass : μ₁.mass = C := by
          rw [FiniteMeasure.mass, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
            ← FiniteMeasure.mass, hδ₁_mass, mul_one]
        have hμ₁K : toWeakDualContinuous μ₁ ∈ K := ⟨μ₁, hμ₁_mass.le, rfl⟩
        have hΛ₁_eval : ∀ h : C(T, ℝ), toWeakDualContinuous μ₁ h = (C : ℝ) * h t₁ := by
          intro h
          rw [toWeakDualContinuous_apply, FiniteMeasure.toMeasure_smul,
            integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul]
          congr 1
          change ∫ t, h t ∂Measure.dirac t₁ = h t₁
          exact integral_dirac' _ _ h.continuous.measurable.stronglyMeasurable
        have hL₁ : L (toWeakDualContinuous μ₁) y = (∑ i, c i * y i) + (C : ℝ) * my := by
          dsimp [L, my]
          rw [hΛ₁_eval f]
          simp_rw [hΛ₁_eval (g _)]
          calc (C : ℝ) * f t₁ + ∑ i, y i * (c i - (C : ℝ) * g i t₁)
              = (C : ℝ) * f t₁ + ((∑ i, y i * c i) - (C : ℝ) * ∑ i, y i * g i t₁) := by
                congr 1
                calc ∑ i, y i * (c i - (C : ℝ) * g i t₁)
                    = ∑ i, (y i * c i - (C : ℝ) * (y i * g i t₁)) := by
                      refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
                  _ = (∑ i, y i * c i) - (C : ℝ) * ∑ i, y i * g i t₁ := by
                      rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
            _ = (∑ i, c i * y i) + (C : ℝ) * (f t₁ - ∑ i, y i * g i t₁) := by
                have hcomm : ∑ i, y i * c i = ∑ i, c i * y i :=
                  Finset.sum_congr rfl fun i _ ↦ mul_comm (y i) (c i)
                linarith
        let α : ℝ := -my / δ
        have hα0 : 0 ≤ α := div_nonneg (neg_nonneg.mpr hmy0.le) hδ.le
        let y' : ι → ℝ := y + α • w
        have hy'D : y' ∈ semiInfiniteMomentDual g f := by
          refine ⟨fun i ↦ add_nonneg (hy i) (mul_nonneg hα0 (hw0 i)), fun t ↦ ?_⟩
          have hsum_y' : ∑ i, y' i * g i t = (∑ i, y i * g i t) + α * ∑ i, w i * g i t := by
            simp only [y', Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul,
              Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
          have hmul_w : α * ∑ i, w i * g i t ≤ α * (-δ) :=
            mul_le_mul_of_nonneg_left (hbound t) hα0
          have hcancel : α * (-δ) = my := by
            have hne_δ : δ ≠ 0 := hδ.ne'
            dsimp [α]; field_simp
          linarith [hmy_le t]
        have hCm_le : (C : ℝ) * my ≤ α * ∑ i, c i * w i := by
          have h1 : (C : ℝ) * my ≤ (-(∑ i, c i * w i) / δ) * my :=
            mul_le_mul_of_nonpos_right hC_ge hmy0.le
          have h2 : (-(∑ i, c i * w i) / δ) * my = α * ∑ i, c i * w i := by
            dsimp [α]; ring
          exact h1.trans_eq h2
        have hobj_y' :
            semiInfiniteMomentDualObj c y' = (∑ i, c i * y i) + α * ∑ i, c i * w i := by
          simp only [semiInfiniteMomentDualObj_apply, y', Pi.add_apply, Pi.smul_apply, smul_eq_mul,
            mul_add, Finset.sum_add_distrib]
          congr 1
          calc ∑ i, c i * (α * w i) = ∑ i, α * (c i * w i) := by
                refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
            _ = α * ∑ i, c i * w i := (Finset.mul_sum _ _ _).symm
        have hL₁_le_dStar : L (toWeakDualContinuous μ₁) y ≤ dStar := by
          have hd_ge : semiInfiniteMomentDualObj c y' ≤ dStar :=
            le_csSup hbddD ⟨y', hy'D, rfl⟩
          linarith
        exact iInf₂_le_of_le (toWeakDualContinuous μ₁) hμ₁K (EReal.coe_le_coe_iff.mpr hL₁_le_dStar)
    have hpStar_le_dStar : (pStar : EReal) ≤ (dStar : EReal) :=
      hpStar_le_inf_sup.trans (hminimax.trans_le hsup_inf_le_dStar)
    exact le_antisymm hweak (EReal.coe_le_coe_iff.mp hpStar_le_dStar)

/-- **Strong semi-infinite conic moment duality (mass-bounded specialization)**: whenever some
constraint function `g i₀` equals `-1` identically and `Optimization.semiInfiniteMomentPrimal g c`
is nonempty, strong duality holds without any Slater interiority condition. -/
theorem sSup_semiInfiniteMomentDualObj_eq_sInf_integral_of_neg_one
    {T ι : Type*} [TopologicalSpace T] [T2Space T] [CompactSpace T] [MeasurableSpace T]
    [BorelSpace T] [Fintype ι] {g : ι → C(T, ℝ)} {c : ι → ℝ} (f : C(T, ℝ))
    (hne : (semiInfiniteMomentPrimal g c).Nonempty) (hneg : ∃ i₀ : ι, ∀ t : T, g i₀ t = -1) :
    sSup (semiInfiniteMomentDualObj c '' semiInfiniteMomentDual g f) =
      sInf ((fun μ : FiniteMeasure T ↦ ∫ t, f t ∂(μ : Measure T)) ''
        semiInfiniteMomentPrimal g c) :=
  sSup_semiInfiniteMomentDualObj_eq_sInf_integral f hne (exists_strictNeg_of_neg_const hneg)

end StrongDuality

/-! ### 5. Non-Vacuity and Hypothesis-Sharpness Witnesses on `[0, 1]` -/

section Witnesses

/-- **Non-Slater strong duality witness on `[0, 1]`**: for `T = Set.Icc (0 : ℝ) 1`, `ι = Fin 3`,
`g 0 = 1` with `c 0 = 1`, `g 1 = -1` with `c 1 = -1`, `g 2 t = -(t : ℝ)` with `c 2 = 0`, and
`f t = (t : ℝ)`, the primal feasible set is the singleton `{δ₀}`, no finite measure on `[0, 1]`
satisfies `c 2 < ∫ t, g 2 t ∂μ` (so no Slater point exists), yet strong duality holds with common
optimal value `0`. -/
theorem semiInfiniteMoment_nonSlater_strong_duality_witness :
    let T := Set.Icc (0 : ℝ) 1
    let g : Fin 3 → C(T, ℝ) :=
      ![1, -1, ⟨fun t ↦ -(t : ℝ), continuous_subtype_val.neg⟩]
    let c : Fin 3 → ℝ := ![1, -1, 0]
    let f : C(T, ℝ) := ⟨fun t ↦ (t : ℝ), continuous_subtype_val⟩
    let t₀ : T := ⟨0, ⟨le_rfl, zero_le_one⟩⟩
    let δ₀ : FiniteMeasure T := ⟨Measure.dirac t₀, inferInstance⟩
    semiInfiniteMomentPrimal g c = {δ₀} ∧
      (¬ ∃ μ : FiniteMeasure T, c 2 < ∫ t, g 2 t ∂(μ : Measure T)) ∧
      sSup (semiInfiniteMomentDualObj c '' semiInfiniteMomentDual g f) = 0 ∧
      sInf ((fun μ : FiniteMeasure T ↦ ∫ t, f t ∂(μ : Measure T)) ''
        semiInfiniteMomentPrimal g c) = 0 := by
  intro T g c f t₀ δ₀
  have hδ₀_mem : δ₀ ∈ semiInfiniteMomentPrimal g c := by
    intro i
    fin_cases i
    · have hg0 : ∀ t : T, g 0 t = 1 := fun _ ↦ rfl
      simp only [Fin.zero_eta, Fin.isValue, c, Matrix.cons_val_zero, hg0]
      simp [δ₀]
    · have hg1 : ∀ t : T, g 1 t = -1 := fun _ ↦ rfl
      simp only [Fin.mk_one, Fin.isValue, c, Matrix.cons_val_one, Matrix.cons_val_zero, hg1]
      simp [δ₀]
    · have hg2 : ∀ t : T, g 2 t = -(t : ℝ) := fun _ ↦ rfl
      simp only [Fin.reduceFinMk, Fin.isValue, c, Matrix.cons_val, hg2]
      have hint2 : ∫ t : T, -(t : ℝ) ∂(δ₀ : Measure T) = -(t₀ : ℝ) := by
        change ∫ t : T, -(t : ℝ) ∂Measure.dirac t₀ = -(t₀ : ℝ)
        exact integral_dirac' _ _ continuous_subtype_val.neg.measurable.stronglyMeasurable
      rw [hint2]
      simp [t₀]
  have hprimal_eq : semiInfiniteMomentPrimal g c = {δ₀} := by
    ext μ
    refine ⟨fun hμ ↦ ?_, fun hμ ↦ by rwa [Set.mem_singleton_iff.mp hμ]⟩
    have ⟨_, hprob⟩ := isProbabilityMeasure_of_mem_semiInfiniteMomentPrimal hμ
      (i₁ := 0) (i₂ := 1) (fun _ ↦ rfl) rfl (fun _ ↦ rfl) rfl
    have h2 : 0 ≤ ∫ t : T, -(t : ℝ) ∂(μ : Measure T) := hμ 2
    rw [integral_neg] at h2
    have hnonneg_t : ∀ t : T, 0 ≤ (t : ℝ) := fun t ↦ t.2.1
    have hint_t : Integrable (fun t : T ↦ (t : ℝ)) (μ : Measure T) :=
      continuousMap_integrable μ f
    have hnonneg_int : 0 ≤ ∫ t : T, (t : ℝ) ∂(μ : Measure T) :=
      integral_nonneg hnonneg_t
    have hint_zero : ∫ t : T, (t : ℝ) ∂(μ : Measure T) = 0 := le_antisymm (by linarith) hnonneg_int
    have hae_zero : (fun t : T ↦ (t : ℝ)) =ᵐ[(μ : Measure T)] 0 :=
      (integral_eq_zero_iff_of_nonneg hnonneg_t hint_t).mp hint_zero
    have hnull : (μ : Measure T) {t₀}ᶜ = 0 := by
      rw [Filter.EventuallyEq, ae_iff] at hae_zero
      have hset : ({t₀}ᶜ : Set T) = {a : T | ¬ (a : ℝ) = 0} := by
        ext t
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq, Subtype.ext_iff,
          t₀]
      rwa [hset]
    apply FiniteMeasure.eq_of_forall_toMeasure_apply_eq
    intro s hs
    by_cases ht₀ : t₀ ∈ s
    · have hs_compl : (μ : Measure T) sᶜ = 0 :=
        measure_mono_null (Set.compl_subset_compl.mpr (Set.singleton_subset_iff.mpr ht₀)) hnull
      have hμs : (μ : Measure T) s = 1 := by
        have hadd := measure_add_measure_compl (μ := (μ : Measure T)) hs
        rw [hs_compl, add_zero, measure_univ] at hadd
        exact hadd
      rw [hμs]
      simp [δ₀, Measure.dirac_apply' _ hs, Set.indicator_of_mem ht₀]
    · have hs_sub : (μ : Measure T) s = 0 :=
        measure_mono_null (Set.subset_compl_singleton_iff.mpr ht₀) hnull
      rw [hs_sub]
      simp [δ₀, Measure.dirac_apply' _ hs, Set.indicator_of_notMem ht₀]
  have hno_slater : ¬ ∃ μ : FiniteMeasure T, c 2 < ∫ t, g 2 t ∂(μ : Measure T) := by
    rintro ⟨μ, hlt⟩
    have hle : ∫ t : T, g 2 t ∂(μ : Measure T) ≤ 0 :=
      integral_nonpos fun t ↦ neg_nonpos.mpr t.2.1
    change (0 : ℝ) < ∫ t : T, g 2 t ∂(μ : Measure T) at hlt
    linarith
  have hprimal_val :
      sInf ((fun μ : FiniteMeasure T ↦ ∫ t, f t ∂(μ : Measure T)) ''
        semiInfiniteMomentPrimal g c) = 0 := by
    rw [hprimal_eq, Set.image_singleton, csInf_singleton]
    have hintf : ∫ t : T, f t ∂(δ₀ : Measure T) = f t₀ := by
      change ∫ t : T, f t ∂Measure.dirac t₀ = f t₀
      exact integral_dirac' _ _ f.continuous.measurable.stronglyMeasurable
    rw [hintf]
    simp [f, t₀]
  have hstrong := sSup_semiInfiniteMomentDualObj_eq_sInf_integral_of_neg_one f
    ⟨δ₀, hδ₀_mem⟩ ⟨1, fun _ ↦ rfl⟩
  exact ⟨hprimal_eq, hno_slater, hstrong.trans hprimal_val, hprimal_val⟩

/-- **Necessity of the strict negativity condition on `[0, 1]`**: for `T = Set.Icc (0 : ℝ) 1`,
`ι = Fin 1`, `g 0 = 1`, `c 0 = 0`, and `f = -1`, the primal feasible set is nonempty
(containing `0`, and in fact unbounded below), yet the dual feasible set
`Optimization.semiInfiniteMomentDual g f` is empty. -/
theorem semiInfiniteMomentDual_empty_without_strictNeg_witness :
    let T := Set.Icc (0 : ℝ) 1
    let g : Fin 1 → C(T, ℝ) := fun _ ↦ 1
    let c : Fin 1 → ℝ := fun _ ↦ 0
    let f : C(T, ℝ) := -1
    (semiInfiniteMomentPrimal g c).Nonempty ∧
      semiInfiniteMomentDual g f = ∅ ∧
      ¬ BddBelow ((fun μ : FiniteMeasure T ↦ ∫ t, f t ∂(μ : Measure T)) ''
        semiInfiniteMomentPrimal g c) := by
  intro T g c f
  have h0P : (0 : FiniteMeasure T) ∈ semiInfiniteMomentPrimal g c := fun _ ↦ by
    simp [c]
  have hD_empty : semiInfiniteMomentDual g f = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    intro y hy
    let t₀ : T := ⟨0, ⟨le_rfl, zero_le_one⟩⟩
    have hy0 : 0 ≤ y 0 := hy.1 0
    have hslack := hy.2 t₀
    simp [f, g] at hslack
    linarith
  have hunbdd : ¬ BddBelow ((fun μ : FiniteMeasure T ↦ ∫ t, f t ∂(μ : Measure T)) ''
      semiInfiniteMomentPrimal g c) := by
    rintro ⟨B, hB⟩
    let t₀ : T := ⟨0, ⟨le_rfl, zero_le_one⟩⟩
    let R : ℝ≥0 := Real.toNNReal (max 0 (-B + 1))
    let δ₀ : FiniteMeasure T := ⟨Measure.dirac t₀, inferInstance⟩
    let μ : FiniteMeasure T := R • δ₀
    have hδ₀_mass : δ₀.mass = 1 := by
      rw [← ENNReal.coe_inj, FiniteMeasure.ennreal_mass]
      simp [δ₀]
    have hμ_mass : μ.mass = R := by
      rw [FiniteMeasure.mass, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
        ← FiniteMeasure.mass, hδ₀_mass, mul_one]
    have hμP : μ ∈ semiInfiniteMomentPrimal g c := fun _ ↦ by
      have hg0 : (fun t : T ↦ g 0 t) = fun _ ↦ 1 := rfl
      rw [hg0, integral_const, smul_eq_mul, mul_one,
        FiniteMeasure.measureReal_eq_coe_coeFn, ← FiniteMeasure.mass, hμ_mass]
      exact NNReal.coe_nonneg R
    have hle := hB ⟨μ, hμP, rfl⟩
    have hint : ∫ t : T, f t ∂(μ : Measure T) = -(R : ℝ) := by
      have hf1 : (fun t : T ↦ f t) = fun _ ↦ -1 := rfl
      rw [hf1, integral_const, smul_eq_mul, mul_neg, mul_one,
        FiniteMeasure.measureReal_eq_coe_coeFn, ← FiniteMeasure.mass, hμ_mass]
    have hR : -B + 1 ≤ (R : ℝ) := (le_max_right 0 _).trans (Real.le_coe_toNNReal _)
    linarith
  exact ⟨⟨0, h0P⟩, hD_empty, hunbdd⟩

end Witnesses

end Optimization
