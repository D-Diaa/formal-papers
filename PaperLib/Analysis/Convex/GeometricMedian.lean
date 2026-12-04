/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Statistics.Estimation.FrechetMean.Basic
public import PaperLib.Statistics.Estimation.FrechetMean.GeometricMedian
public import PaperLib.Statistics.Robust.MedianTrimmedMean
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.StrictConvexBetween
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import TauCeti.Analysis.Convex.Subdifferential

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Convex
import TauCeti.Analysis.InnerProductSpace.NormPow

/-!
# Geometric Median and Fermat–Weber Optimization

This module develops the convex analysis, differential optimality, subdifferential
characterizations, uniqueness geometry, and explicit planar and scalar witnesses for the
Fermat–Weber geometric median problem, unified with the canonical empirical Fréchet median and
one-dimensional `L¹` median APIs in `ProbabilityTheory` / `PaperLib.ProbabilityTheory`:

1. **Fermat–Weber objective and geometric median**: `Convex.fermatWeberObj` and
   `Convex.IsGeometricMedian` (defined directly as membership in
   `PaperLib.ProbabilityTheory.empiricalFrechetMedianSet`), exact scaling/equivalence bridges with
   `PaperLib.ProbabilityTheory.empiricalFrechetMedianFunction`,
   `PaperLib.ProbabilityTheory.empiricalGeometricMedian`, and
   `ProbabilityTheory.IsGeometricMedian1D`,
   convexity of the objective and of its solution set, Lipschitz continuity, coercivity along
   `Bornology.cobounded` and `Filter.cocompact`, and global existence in proper normed spaces.
2. **Smoothness and optimality off anchor points**: Fréchet differentiability and gradient formula
   `∇ f(b) = ∑ i, ‖b - y i‖⁻¹ • (b - y i)` away from `Set.range y`, the exact unit-vector
   stationarity characterization, and the Weiszfeld fixed-point equation with positive total
   inverse weight.
3. **Subdifferential optimality at anchor points and the `120°` theorem**: characterization of
   `TauCeti.subdifferential` and `IsGeometricMedian` at an anchor `y i₀` via the unit-ball norm
   bound on the resultant unit vector `∑ j ≠ i₀, ‖y i₀ - y j‖⁻¹ • (y i₀ - y j)`, yielding the
   sharp `120°` (`inner ≤ -1/2`) criterion for three distinct points.
4. **Segment-intersection uniqueness, non-collinear strict convexity, and 1D medians**: strict
   triangle equality characterization via `segment ℝ a c`, strict uniqueness for four points on
   two intersecting segments, strict convexity and uniqueness for non-collinear configurations in
   strictly convex spaces, and interval optimality off anchors for even-size strictly monotone
   scalar data.
5. **Non-vacuity and sharpness witnesses**: concrete active and negative witnesses on
   `EuclideanSpace ℝ (Fin 2)` (symmetric square, exact `120°` obtuse triangle, equilateral
   triangle) and on `ℝ`.

## Main declarations

* `Convex.fermatWeberObj`, `Convex.IsGeometricMedian`,
  `Convex.fermatWeberObj_eq_card_mul_empiricalFrechetMedianFunction`,
  `Convex.isGeometricMedian_iff_mem_empiricalFrechetMedianSet`,
  `Convex.isGeometricMedian_empiricalGeometricMedian`,
  `Convex.isGeometricMedian_iff_isGeometricMedian1D`, `Convex.convexOn_fermatWeberObj`,
  `Convex.lipschitzWith_fermatWeberObj`, `Convex.tendsto_fermatWeberObj_cocompact`,
  `Convex.exists_isGeometricMedian`.
* `Convex.hasFDerivAt_fermatWeberObj`, `Convex.hasGradientAt_fermatWeberObj`,
  `Convex.isGeometricMedian_iff_sum_unit_eq_zero_of_notMem_range`,
  `Convex.weiszfeld_fixed_point_of_isGeometricMedian`.
* `Convex.isGeometricMedian_anchor_iff`,
  `Convex.isGeometricMedian_finThree_anchor_iff_inner_le_neg_half`.
* `Convex.norm_sub_add_norm_sub_eq_iff`, `Convex.isStrictMin_of_two_segments`,
  `Convex.strictConvexOn_fermatWeberObj_of_not_collinear`,
  `Convex.existsUnique_isGeometricMedian_of_not_collinear`,
  `Convex.isGeometricMedian_of_mem_Ioo_even`.
* `Convex.isGeometricMedian_square_zero`, `Convex.isGeometricMedian_obtuseTriangle_zero`,
  `Convex.isGeometricMedian_equilateralTriangle_zero`.
-/

public section

open Bornology Filter Metric Set
open scoped Gradient NNReal RealInnerProductSpace Topology

namespace Convex

/-! ### Fermat–Weber objective, geometric median, and existence -/

section Objective

/-- The Fermat–Weber objective `b ↦ ∑ i, ‖y i - b‖` associated with a finite family of anchor
points `y : ι → E`. -/
@[expose] def fermatWeberObj {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    (y : ι → E) (b : E) : ℝ :=
  ∑ i, ‖y i - b‖

/-- Definitional formula for `Convex.fermatWeberObj`. -/
theorem fermatWeberObj_def {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    (y : ι → E) (b : E) : fermatWeberObj y b = ∑ i, ‖y i - b‖ := rfl

/-- Evaluation of `Convex.fermatWeberObj`. -/
@[simp, grind =]
theorem fermatWeberObj_apply {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    (y : ι → E) (b : E) : fermatWeberObj y b = ∑ i, ‖y i - b‖ := rfl

/-- The Fermat–Weber objective is everywhere nonnegative. -/
theorem fermatWeberObj_nonneg {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    (y : ι → E) (b : E) : 0 ≤ fermatWeberObj y b :=
  Finset.sum_nonneg fun _ _ ↦ norm_nonneg _

/-- Translation invariance of the Fermat–Weber objective. -/
theorem fermatWeberObj_add_const {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    (y : ι → E) (b v : E) :
    fermatWeberObj (fun i ↦ y i + v) (b + v) = fermatWeberObj y b := by
  simp only [fermatWeberObj_apply, add_sub_add_right_eq_sub]

/-- A point `b₀ : E` is a geometric median of `y : ι → E` if it belongs to
`PaperLib.ProbabilityTheory.empiricalFrechetMedianSet y`, i.e., globally minimizes the normalized
empirical Fréchet median objective (equivalently `fermatWeberObj y`). -/
@[expose] def IsGeometricMedian {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    (y : ι → E) (b₀ : E) : Prop :=
  b₀ ∈ PaperLib.ProbabilityTheory.empiricalFrechetMedianSet y

/-- Definitional equality for `Convex.IsGeometricMedian`. -/
theorem isGeometricMedian_def {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    (y : ι → E) (b₀ : E) :
    IsGeometricMedian y b₀ = (b₀ ∈ PaperLib.ProbabilityTheory.empiricalFrechetMedianSet y) := rfl

/-- Pointwise inequality characterization of `Convex.IsGeometricMedian`. -/
@[simp, grind =]
theorem isGeometricMedian_iff {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    (y : ι → E) (b₀ : E) :
    IsGeometricMedian y b₀ ↔ ∀ b : E, ∑ i, ‖y i - b₀‖ ≤ ∑ i, ‖y i - b‖ := by
  rcases isEmpty_or_nonempty ι with _ | _
  · simp [IsGeometricMedian]
  · rw [isGeometricMedian_def,
      PaperLib.ProbabilityTheory.mem_empiricalFrechetMedianSet_iff_sum_le]
    simp only [dist_eq_norm, norm_sub_rev]

/-- `IsMinOn` equivalence for `Convex.IsGeometricMedian`. -/
theorem isGeometricMedian_iff_isMinOn {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    (y : ι → E) (b₀ : E) :
    IsGeometricMedian y b₀ ↔ IsMinOn (fermatWeberObj y) Set.univ b₀ := by
  rw [isGeometricMedian_iff, isMinOn_univ_iff]
  simp only [fermatWeberObj_apply]

/-- A geometric median minimizes `fermatWeberObj y` at every point. -/
theorem IsGeometricMedian.le {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    {y : ι → E} {b₀ : E} (h : IsGeometricMedian y b₀) (b : E) :
    fermatWeberObj y b₀ ≤ fermatWeberObj y b :=
  (isGeometricMedian_iff_isMinOn y b₀).mp h (Set.mem_univ b)

/-- The unnormalized Fermat–Weber objective `fermatWeberObj y b` equals
`Fintype.card ι * PaperLib.ProbabilityTheory.empiricalFrechetMedianFunction y b`. -/
theorem fermatWeberObj_eq_card_mul_empiricalFrechetMedianFunction {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] (y : ι → E) (b : E) :
    fermatWeberObj y b =
      (Fintype.card ι : ℝ) * PaperLib.ProbabilityTheory.empiricalFrechetMedianFunction y b := by
  rcases isEmpty_or_nonempty ι with _ | _
  · simp [fermatWeberObj_apply]
  · have hne : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    rw [PaperLib.ProbabilityTheory.empiricalFrechetMedianFunction_def, ← mul_assoc,
      mul_inv_cancel₀ hne, one_mul, fermatWeberObj_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [dist_eq_norm, norm_sub_rev]

/-- The normalized empirical Fréchet median objective equals
`(Fintype.card ι : ℝ)⁻¹ * fermatWeberObj y b`. -/
theorem empiricalFrechetMedianFunction_eq_inv_card_mul_fermatWeberObj {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] (y : ι → E) (b : E) :
    PaperLib.ProbabilityTheory.empiricalFrechetMedianFunction y b =
      (Fintype.card ι : ℝ)⁻¹ * fermatWeberObj y b := by
  rw [PaperLib.ProbabilityTheory.empiricalFrechetMedianFunction_def, fermatWeberObj_apply]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [dist_eq_norm, norm_sub_rev]

/-- Membership equivalence linking `Convex.IsGeometricMedian` and
`PaperLib.ProbabilityTheory.empiricalFrechetMedianSet`. -/
theorem isGeometricMedian_iff_mem_empiricalFrechetMedianSet {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] (y : ι → E) (b₀ : E) :
    IsGeometricMedian y b₀ ↔ b₀ ∈ PaperLib.ProbabilityTheory.empiricalFrechetMedianSet y :=
  Iff.rfl

/-- Set identity
`{b | Convex.IsGeometricMedian y b} = PaperLib.ProbabilityTheory.empiricalFrechetMedianSet y`. -/
theorem setOf_isGeometricMedian_eq_empiricalFrechetMedianSet {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] (y : ι → E) :
    {b : E | IsGeometricMedian y b} = PaperLib.ProbabilityTheory.empiricalFrechetMedianSet y :=
  rfl

/-- The canonical empirical geometric median selector
`PaperLib.ProbabilityTheory.empiricalGeometricMedian y` satisfies `Convex.IsGeometricMedian y`. -/
theorem isGeometricMedian_empiricalGeometricMedian {ι E : Type*} [Fintype ι] [Nonempty ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (y : ι → E) :
    IsGeometricMedian y (PaperLib.ProbabilityTheory.empiricalGeometricMedian y) :=
  PaperLib.ProbabilityTheory.empiricalGeometricMedian_mem_empiricalFrechetMedianSet y

/-- On `ℝ`, `Convex.IsGeometricMedian` coincides with `ProbabilityTheory.IsGeometricMedian1D`. -/
theorem isGeometricMedian_iff_isGeometricMedian1D {N : ℕ} (r : Fin N → ℝ) (m : ℝ) :
    IsGeometricMedian r m ↔ ProbabilityTheory.IsGeometricMedian1D r m := by
  rw [isGeometricMedian_iff, ProbabilityTheory.isGeometricMedian1D_iff]
  simp only [Real.norm_eq_abs]

/-- Any point `m` lying between the two central order statistics of `r : Fin N → ℝ` satisfies
`Convex.IsGeometricMedian r m`. -/
theorem isGeometricMedian_of_mem_Icc_orderStatistic {N : ℕ} [NeZero N] {r : Fin N → ℝ} {m : ℝ}
    (hlo : TauCeti.orderStatistic ⟨(N - 1) / 2, by have := NeZero.pos N; omega⟩ r ≤ m)
    (hhi : m ≤ TauCeti.orderStatistic ⟨N / 2, by have := NeZero.pos N; omega⟩ r) :
    IsGeometricMedian r m :=
  (isGeometricMedian_iff_isGeometricMedian1D r m).mpr
    (ProbabilityTheory.isGeometricMedian1D_of_mem_Icc_orderStatistic hlo hhi)

/-- The Fermat–Weber objective is convex on `Set.univ` in any real normed space. -/
theorem convexOn_fermatWeberObj {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    [NormedSpace ℝ E] (y : ι → E) : ConvexOn ℝ Set.univ (fermatWeberObj y) := by
  refine ⟨convex_univ, fun b₁ _ b₂ _ s t hs ht hst ↦ ?_⟩
  simp only [fermatWeberObj_apply, smul_eq_mul, Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hcomb : y i - (s • b₁ + t • b₂) = s • (y i - b₁) + t • (y i - b₂) := by
    calc y i - (s • b₁ + t • b₂) = (s + t) • y i - (s • b₁ + t • b₂) := by rw [hst, one_smul]
      _ = s • (y i - b₁) + t • (y i - b₂) := by rw [add_smul, smul_sub, smul_sub]; abel
  calc ‖y i - (s • b₁ + t • b₂)‖ = ‖s • (y i - b₁) + t • (y i - b₂)‖ := by rw [hcomb]
    _ ≤ ‖s • (y i - b₁)‖ + ‖t • (y i - b₂)‖ := norm_add_le _ _
    _ = s * ‖y i - b₁‖ + t * ‖y i - b₂‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg hs, Real.norm_of_nonneg ht]

/-- The set of geometric medians of `y` is convex. -/
theorem convex_setOf_isGeometricMedian {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    [NormedSpace ℝ E] (y : ι → E) : Convex ℝ {b : E | IsGeometricMedian y b} := by
  intro b₁ hb₁ b₂ hb₂ s t hs ht hst
  simp only [Set.mem_ofPred_eq, isGeometricMedian_iff_isMinOn, isMinOn_univ_iff] at hb₁ hb₂ ⊢
  intro b
  have hconv := (convexOn_fermatWeberObj y).2 (Set.mem_univ b₁) (Set.mem_univ b₂) hs ht hst
  have h1 := mul_le_mul_of_nonneg_left (hb₁ b) hs
  have h2 := mul_le_mul_of_nonneg_left (hb₂ b) ht
  have hsum : s * fermatWeberObj y b + t * fermatWeberObj y b = fermatWeberObj y b := by
    rw [← add_mul, hst, one_mul]
  simp only [smul_eq_mul] at hconv; linarith

/-- The Fermat–Weber objective is `(Fintype.card ι)`-Lipschitz on `E`. -/
theorem lipschitzWith_fermatWeberObj {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    (y : ι → E) : LipschitzWith (Fintype.card ι) (fermatWeberObj y) := by
  rw [lipschitzWith_iff_dist_le_mul]; intro b₁ b₂
  simp only [fermatWeberObj_apply, Real.dist_eq, NNReal.coe_natCast]
  calc |∑ i, ‖y i - b₁‖ - ∑ i, ‖y i - b₂‖|
      = |∑ i, (‖y i - b₁‖ - ‖y i - b₂‖)| := by rw [Finset.sum_sub_distrib]
    _ ≤ ∑ i, |‖y i - b₁‖ - ‖y i - b₂‖| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : ι, dist b₁ b₂ := Finset.sum_le_sum fun i _ ↦ by
        calc |‖y i - b₁‖ - ‖y i - b₂‖| ≤ ‖(y i - b₁) - (y i - b₂)‖ := abs_norm_sub_norm_le _ _
          _ = ‖b₂ - b₁‖ := by rw [sub_sub_sub_cancel_left]
          _ = dist b₁ b₂ := by rw [dist_eq_norm, norm_sub_rev]
    _ = (Fintype.card ι : ℝ) * dist b₁ b₂ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- The Fermat–Weber objective is continuous. -/
theorem continuous_fermatWeberObj {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] (y : ι → E) :
    Continuous (fermatWeberObj y) :=
  (lipschitzWith_fermatWeberObj y).continuous

/-- The set of geometric medians of `y` is closed. -/
theorem isClosed_setOf_isGeometricMedian {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    (y : ι → E) : IsClosed {b : E | IsGeometricMedian y b} := by
  have hset : {b : E | IsGeometricMedian y b} =
      ⋂ c : E, {b : E | fermatWeberObj y b ≤ fermatWeberObj y c} := by
    ext b; simp [isGeometricMedian_iff]
  rw [hset]
  exact isClosed_iInter fun _ ↦ isClosed_le (continuous_fermatWeberObj y) continuous_const

/-- For any nonempty finite anchor family `y`, `fermatWeberObj y` tends to `+∞` along
`Bornology.cobounded E`. -/
theorem tendsto_fermatWeberObj_cobounded {ι E : Type*} [Fintype ι] [Nonempty ι]
    [NormedAddCommGroup E] (y : ι → E) :
    Filter.Tendsto (fermatWeberObj y) (Bornology.cobounded E) Filter.atTop := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hlower : ∀ b : E, ‖b‖ - ‖y i₀‖ ≤ fermatWeberObj y b := fun b ↦ by
    have htri : ‖b‖ - ‖y i₀‖ ≤ ‖y i₀ - b‖ := by
      have h := norm_sub_le (y i₀) (y i₀ - b); rw [sub_sub_cancel] at h; linarith
    have hterm : ‖y i₀ - b‖ ≤ fermatWeberObj y b := by
      rw [fermatWeberObj_apply]
      exact Finset.single_le_sum (fun i _ ↦ norm_nonneg (y i - b)) (Finset.mem_univ i₀)
    exact htri.trans hterm
  exact Filter.tendsto_atTop_mono hlower
    (Filter.tendsto_atTop_add_const_right _ (-‖y i₀‖) tendsto_norm_cobounded_atTop)

/-- For any nonempty finite anchor family `y` in a proper normed group (in particular, any
finite-dimensional real normed space), `fermatWeberObj y` tends to `+∞` along
`Filter.cocompact E`. -/
theorem tendsto_fermatWeberObj_cocompact {ι E : Type*} [Fintype ι] [Nonempty ι]
    [NormedAddCommGroup E] [ProperSpace E] (y : ι → E) :
    Filter.Tendsto (fermatWeberObj y) (Filter.cocompact E) Filter.atTop :=
  Metric.cobounded_eq_cocompact (α := E) ▸ tendsto_fermatWeberObj_cobounded y

/-- **Existence of a geometric median.** Every nonempty finite family of anchor points in a proper
normed group (in particular, any finite-dimensional real normed space) admits a geometric
median. -/
theorem exists_isGeometricMedian {ι E : Type*} [Fintype ι] [Nonempty ι]
    [NormedAddCommGroup E] [ProperSpace E] (y : ι → E) :
    ∃ b₀ : E, IsGeometricMedian y b₀ := by
  have : Nonempty E := ⟨0⟩
  obtain ⟨b₀, hb₀⟩ :=
    (continuous_fermatWeberObj y).exists_forall_le (tendsto_fermatWeberObj_cocompact y)
  exact ⟨b₀, (isGeometricMedian_iff_isMinOn y b₀).mpr (isMinOn_univ_iff.mpr hb₀)⟩

end Objective

/-! ### Smoothness, gradient optimality, and Weiszfeld equation off anchor points -/

section OffAnchors

/-- Away from the anchor set `Set.range y`, `fermatWeberObj y` is Fréchet differentiable with
derivative represented by `∑ i, ‖b - y i‖⁻¹ • (b - y i)`. -/
theorem hasFDerivAt_fermatWeberObj {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (y : ι → E) {b : E} (hb : b ∉ Set.range y) :
    HasFDerivAt (fermatWeberObj y) (innerSL ℝ (∑ i, ‖b - y i‖⁻¹ • (b - y i))) b := by
  have hsum_fn : fermatWeberObj y = fun z : E ↦ ∑ i ∈ Finset.univ, ‖z - y i‖ := by
    ext z
    simp [fermatWeberObj_apply, norm_sub_rev]
  have hterm : ∀ i ∈ (Finset.univ : Finset ι),
      HasFDerivAt (fun z : E ↦ ‖z - y i‖) (‖b - y i‖⁻¹ • innerSL ℝ (b - y i)) b := by
    intro i _
    have hne : b - y i ≠ 0 := sub_ne_zero.mpr fun h ↦ hb ⟨i, h.symm⟩
    have hn := (TauCeti.hasFDerivAt_norm_of_ne hne).comp b ((hasFDerivAt_id b).sub_const (y i))
    simpa only [Function.comp_def, id_eq, ContinuousLinearMap.comp_id] using hn
  have hderiv :
      HasFDerivAt (fermatWeberObj y) (∑ i : ι, ‖b - y i‖⁻¹ • innerSL ℝ (b - y i)) b := by
    rw [hsum_fn]
    exact HasFDerivAt.fun_sum hterm
  refine hderiv.congr_fderiv ?_
  ext v
  simp [sum_apply]

/-- Away from `Set.range y`, `fermatWeberObj y` is differentiable. -/
theorem differentiableAt_fermatWeberObj {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (y : ι → E) {b : E} (hb : b ∉ Set.range y) :
    DifferentiableAt ℝ (fermatWeberObj y) b :=
  (hasFDerivAt_fermatWeberObj y hb).differentiableAt

/-- Away from `Set.range y` in a real Hilbert space, `fermatWeberObj y` has gradient
`∑ i, ‖b - y i‖⁻¹ • (b - y i)`. -/
theorem hasGradientAt_fermatWeberObj {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (y : ι → E) {b : E} (hb : b ∉ Set.range y) :
    HasGradientAt (fermatWeberObj y) (∑ i, ‖b - y i‖⁻¹ • (b - y i)) b := by
  rw [hasGradientAt_iff_hasFDerivAt]
  convert hasFDerivAt_fermatWeberObj y hb using 1
  ext v
  simp

/-- Gradient formula for `fermatWeberObj y` away from `Set.range y`. -/
theorem gradient_fermatWeberObj_eq {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (y : ι → E) {b : E} (hb : b ∉ Set.range y) :
    gradient (fermatWeberObj y) b = ∑ i, ‖b - y i‖⁻¹ • (b - y i) :=
  (hasGradientAt_fermatWeberObj y hb).gradient

/-- Elementary Cauchy–Schwarz subgradient inequality for `‖·‖` at a nonzero vector `u`. -/
private lemma inner_inv_norm_smul_sub_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {u v : E} (hu : u ≠ 0) :
    inner ℝ (‖u‖⁻¹ • u) (v - u) ≤ ‖v‖ - ‖u‖ := by
  have hnorm : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr hu
  have hcs : inner ℝ u v ≤ ‖u‖ * ‖v‖ := (le_abs_self _).trans (abs_real_inner_le_norm u v)
  rw [inner_smul_left, RCLike.conj_to_real, inner_sub_right, real_inner_self_eq_norm_sq]
  have hmul : ‖u‖⁻¹ * (inner ℝ u v - ‖u‖ ^ 2) ≤ ‖u‖⁻¹ * (‖u‖ * ‖v‖ - ‖u‖ ^ 2) :=
    mul_le_mul_of_nonneg_left (sub_le_sub_right hcs _) (inv_nonneg.mpr (norm_nonneg u))
  have hid : ‖u‖⁻¹ * (‖u‖ * ‖v‖ - ‖u‖ ^ 2) = ‖v‖ - ‖u‖ := by
    field_simp
  exact hmul.trans_eq hid

/-- Away from `Set.range y`, the exact subdifferential of `fermatWeberObj y` at `b₀` is the
singleton `{∑ i, ‖b₀ - y i‖⁻¹ • (b₀ - y i)}`. -/
theorem mem_subdifferential_fermatWeberObj_of_notMem_range_iff {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {y : ι → E} {b₀ u : E}
    (hb₀ : b₀ ∉ Set.range y) :
    u ∈ TauCeti.subdifferential (innerₗ E) (fun b ↦ (fermatWeberObj y b : EReal)) b₀ ↔
      u = ∑ i, ‖b₀ - y i‖⁻¹ • (b₀ - y i) := by
  rw [TauCeti.mem_subdifferential_coe_iff]
  set g : E := ∑ i, ‖b₀ - y i‖⁻¹ • (b₀ - y i)
  have hdiff := hasFDerivAt_fermatWeberObj y hb₀
  constructor
  · intro hsub
    have hzero : ∀ v : E, inner ℝ (u - g) v = 0 := fun v ↦ by
      have hline : HasDerivAt (fun t : ℝ ↦ fermatWeberObj y (b₀ + t • v)) (inner ℝ g v) 0 := by
        have ht : HasDerivAt (fun t : ℝ ↦ b₀ + t • v) v 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add b₀
        have hc := hdiff.comp_hasDerivAt_of_eq (0 : ℝ) ht (by simp)
        have hsum_eq :
            (∑ x : ι, ‖b₀ - y x‖⁻¹ * (inner ℝ b₀ v - inner ℝ (y x) v)) = inner ℝ g v := by
          simp only [g, sum_inner, real_inner_smul_left, inner_sub_left]
        have hc' :
            HasDerivAt (fun t : ℝ ↦ fermatWeberObj y (b₀ + t • v))
              (∑ x : ι, ‖b₀ - y x‖⁻¹ * (inner ℝ b₀ v - inner ℝ (y x) v)) 0 := by
          simpa [Function.comp_def, innerSL_apply_apply] using hc
        exact hc'.congr_deriv hsum_eq
      have hmin : IsLocalMin (fun t : ℝ ↦ fermatWeberObj y (b₀ + t • v) - t * inner ℝ u v) 0 := by
        filter_upwards with t
        have ht := hsub (b₀ + t • v)
        simp only [innerₗ_apply_apply, add_sub_cancel_left, inner_smul_left,
          RCLike.conj_to_real] at ht
        rw [real_inner_comm] at ht
        simp only [zero_smul, add_zero, zero_mul, sub_zero]
        linarith
      have hderiv0 := IsLocalMin.hasDerivAt_eq_zero hmin
        (hline.sub (by simpa using (hasDerivAt_id (0 : ℝ)).mul_const (inner ℝ u v)))
      rw [inner_sub_left]
      linarith
    have hnorm0 := hzero (u - g)
    rw [real_inner_self_eq_norm_sq, sq_eq_zero_iff, norm_eq_zero] at hnorm0
    exact sub_eq_zero.mp hnorm0
  · rintro rfl b
    simp only [innerₗ_apply_apply, fermatWeberObj_apply]
    have hterm (i : ι) :
        inner ℝ (‖b₀ - y i‖⁻¹ • (b₀ - y i)) (b - b₀) ≤ ‖y i - b‖ - ‖y i - b₀‖ := by
      have hne : b₀ - y i ≠ 0 := sub_ne_zero.mpr fun h ↦ hb₀ ⟨i, h.symm⟩
      have hle := inner_inv_norm_smul_sub_le hne (v := b - y i)
      simpa [sub_sub_sub_cancel_right, norm_sub_rev] using hle
    have hsum :
        inner ℝ (∑ i, ‖b₀ - y i‖⁻¹ • (b₀ - y i)) (b - b₀) ≤
          ∑ i, (‖y i - b‖ - ‖y i - b₀‖) := by
      rw [sum_inner]
      exact Finset.sum_le_sum fun i _ ↦ hterm i
    rw [Finset.sum_sub_distrib] at hsum
    rw [real_inner_comm]
    linarith

/-- **First-order optimality off anchor points.** For `b₀ ∉ Set.range y`, `b₀` is a geometric
median of `y` if and only if the unit vectors from the anchors to `b₀` sum to `0`. -/
theorem isGeometricMedian_iff_sum_unit_eq_zero_of_notMem_range {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {y : ι → E} {b₀ : E}
    (hb₀ : b₀ ∉ Set.range y) :
    IsGeometricMedian y b₀ ↔ ∑ i, ‖b₀ - y i‖⁻¹ • (b₀ - y i) = 0 := by
  have hmed_iff :
      IsGeometricMedian y b₀ ↔
        (0 : E) ∈ TauCeti.subdifferential (innerₗ E) (fun b ↦ (fermatWeberObj y b : EReal)) b₀ := by
    rw [isGeometricMedian_iff, TauCeti.mem_subdifferential_coe_iff]
    simp [innerₗ_apply_apply]
  rw [hmed_iff, mem_subdifferential_fermatWeberObj_of_notMem_range_iff hb₀, eq_comm]

/-- For a nonempty finite anchor family `y` and `b₀ ∉ Set.range y`, the sum of inverse distances
`∑ i, ‖b₀ - y i‖⁻¹` is strictly positive. -/
theorem sum_inv_norm_sub_pos {ι E : Type*} [Fintype ι] [Nonempty ι] [NormedAddCommGroup E]
    {y : ι → E} {b₀ : E} (hb₀ : b₀ ∉ Set.range y) :
    0 < ∑ i, ‖b₀ - y i‖⁻¹ := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hne : b₀ - y i₀ ≠ 0 := sub_ne_zero.mpr fun h ↦ hb₀ ⟨i₀, h.symm⟩
  have hpos : 0 < ‖b₀ - y i₀‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr hne)
  exact lt_of_lt_of_le hpos
    (Finset.single_le_sum (f := fun i ↦ ‖b₀ - y i‖⁻¹)
      (fun i _ ↦ inv_nonneg.mpr (norm_nonneg _)) (Finset.mem_univ i₀))

/-- **Weiszfeld fixed-point equation.** If `[Nonempty ι]`, `b₀ ∉ Set.range y`, and `b₀` is a
geometric median of `y`, then the inverse-distance weight sum `∑ i, ‖b₀ - y i‖⁻¹` is strictly
positive and `b₀` equals the inverse-distance weighted average of `y`. -/
theorem weiszfeld_fixed_point_of_isGeometricMedian {ι E : Type*} [Fintype ι] [Nonempty ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {y : ι → E} {b₀ : E}
    (hb₀ : b₀ ∉ Set.range y) (hmed : IsGeometricMedian y b₀) :
    0 < ∑ i, ‖b₀ - y i‖⁻¹ ∧
      b₀ = (∑ i, ‖b₀ - y i‖⁻¹)⁻¹ • ∑ i, ‖b₀ - y i‖⁻¹ • y i := by
  have hpos := sum_inv_norm_sub_pos hb₀
  refine ⟨hpos, ?_⟩
  have hzero := (isGeometricMedian_iff_sum_unit_eq_zero_of_notMem_range hb₀).mp hmed
  have hsplit : (∑ i, ‖b₀ - y i‖⁻¹) • b₀ - ∑ i, ‖b₀ - y i‖⁻¹ • y i = 0 := by
    calc (∑ i, ‖b₀ - y i‖⁻¹) • b₀ - ∑ i, ‖b₀ - y i‖⁻¹ • y i
        = ∑ i, (‖b₀ - y i‖⁻¹ • b₀ - ‖b₀ - y i‖⁻¹ • y i) := by
          rw [Finset.sum_smul, Finset.sum_sub_distrib]
      _ = ∑ i, ‖b₀ - y i‖⁻¹ • (b₀ - y i) := Finset.sum_congr rfl fun i _ ↦ (smul_sub _ _ _).symm
      _ = 0 := hzero
  have heq : (∑ i, ‖b₀ - y i‖⁻¹) • b₀ = ∑ i, ‖b₀ - y i‖⁻¹ • y i := sub_eq_zero.mp hsplit
  calc b₀ = (∑ i, ‖b₀ - y i‖⁻¹)⁻¹ • ((∑ i, ‖b₀ - y i‖⁻¹) • b₀) := by
        rw [smul_smul, inv_mul_cancel₀ hpos.ne', one_smul]
    _ = (∑ i, ‖b₀ - y i‖⁻¹)⁻¹ • ∑ i, ‖b₀ - y i‖⁻¹ • y i := by rw [heq]

/-- Equality form of the Weiszfeld fixed-point equation. -/
theorem eq_weiszfeld_of_isGeometricMedian {ι E : Type*} [Fintype ι] [Nonempty ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {y : ι → E} {b₀ : E}
    (hb₀ : b₀ ∉ Set.range y) (hmed : IsGeometricMedian y b₀) :
    b₀ = (∑ i, ‖b₀ - y i‖⁻¹)⁻¹ • ∑ i, ‖b₀ - y i‖⁻¹ • y i :=
  (weiszfeld_fixed_point_of_isGeometricMedian hb₀ hmed).2

end OffAnchors

/-! ### Subdifferential optimality at an anchor point and the `120°` theorem -/

section AnchorOptimality

/-- A point `b₀` is a geometric median of `y` if and only if `0` belongs to the subdifferential
of `(fermatWeberObj y · : E → EReal)` at `b₀`. -/
theorem isGeometricMedian_iff_zero_mem_subdifferential {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (y : ι → E) (b₀ : E) :
    IsGeometricMedian y b₀ ↔
      (0 : E) ∈ TauCeti.subdifferential (innerₗ E) (fun b ↦ (fermatWeberObj y b : EReal)) b₀ := by
  rw [isGeometricMedian_iff, TauCeti.mem_subdifferential_coe_iff]
  simp [innerₗ_apply_apply]

/-- At an anchor point `y i₀` isolated from the remaining anchors (`∀ j ≠ i₀, y j ≠ y i₀`), the
subdifferential of `fermatWeberObj y` is the closed unit ball centered at
`∑ j ∈ Finset.univ.erase i₀, ‖y i₀ - y j‖⁻¹ • (y i₀ - y j)`. -/
theorem mem_subdifferential_fermatWeberObj_anchor_iff {ι E : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {y : ι → E} {i₀ : ι}
    (hy : ∀ j, j ≠ i₀ → y j ≠ y i₀) (u : E) :
    u ∈ TauCeti.subdifferential (innerₗ E) (fun b ↦ (fermatWeberObj y b : EReal)) (y i₀) ↔
      ‖u - ∑ j ∈ Finset.univ.erase i₀, ‖y i₀ - y j‖⁻¹ • (y i₀ - y j)‖ ≤ 1 := by
  rw [TauCeti.mem_subdifferential_coe_iff]
  set R : E := ∑ j ∈ Finset.univ.erase i₀, ‖y i₀ - y j‖⁻¹ • (y i₀ - y j)
  have hg_def (b : E) : (∑ j ∈ Finset.univ.erase i₀, ‖y j - b‖) =
      ∑ j ∈ Finset.univ.erase i₀, ‖b - y j‖ := Finset.sum_congr rfl fun j _ ↦ norm_sub_rev _ _
  have hg_fderiv :
      HasFDerivAt (fun b : E ↦ ∑ j ∈ Finset.univ.erase i₀, ‖b - y j‖) (innerSL ℝ R) (y i₀) := by
    have hterm : ∀ j ∈ Finset.univ.erase i₀,
        HasFDerivAt (fun z : E ↦ ‖z - y j‖) (‖y i₀ - y j‖⁻¹ • innerSL ℝ (y i₀ - y j))
          (y i₀) := fun j hj ↦ by
      have hne : y i₀ - y j ≠ 0 := sub_ne_zero.mpr (hy j (Finset.mem_erase.mp hj).1).symm
      have hn :=
        (TauCeti.hasFDerivAt_norm_of_ne hne).comp (y i₀) ((hasFDerivAt_id (y i₀)).sub_const (y j))
      simpa only [Function.comp_def, id_eq, ContinuousLinearMap.comp_id] using hn
    refine (HasFDerivAt.fun_sum hterm).congr_fderiv ?_
    ext v; simp [R, sum_apply]
  constructor
  · intro hsub
    have hlin : ∀ v : E, inner ℝ (u - R) v ≤ ‖v‖ := fun v ↦ by
      have hline : HasDerivAt (fun t : ℝ ↦ ∑ j ∈ Finset.univ.erase i₀, ‖y i₀ + t • v - y j‖)
          (inner ℝ R v) 0 := by
        have ht : HasDerivAt (fun t : ℝ ↦ y i₀ + t • v) v 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add (y i₀)
        simpa [Function.comp_def, innerSL_apply_apply] using
          hg_fderiv.comp_hasDerivAt_of_eq (0 : ℝ) ht (by simp)
      have hsec : ∀ t : ℝ, 0 < t →
          inner ℝ u v ≤ ‖v‖ + ((∑ j ∈ Finset.univ.erase i₀, ‖y i₀ + t • v - y j‖) -
            ∑ j ∈ Finset.univ.erase i₀, ‖y i₀ - y j‖) / t := fun t ht ↦ by
        have hb := hsub (y i₀ + t • v)
        simp only [fermatWeberObj_apply, innerₗ_apply_apply, add_sub_cancel_left] at hb
        rw [← Finset.add_sum_erase Finset.univ (fun j ↦ ‖y j - y i₀‖) (Finset.mem_univ i₀),
          ← Finset.add_sum_erase Finset.univ (fun j ↦ ‖y j - (y i₀ + t • v)‖)
            (Finset.mem_univ i₀), sub_self, norm_zero, zero_add, norm_sub_rev (y i₀),
          add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.le, inner_smul_left,
          RCLike.conj_to_real, real_inner_comm, hg_def (y i₀), hg_def (y i₀ + t • v)] at hb
        have hdiv := div_le_div_of_nonneg_right (by linarith :
          t * inner ℝ u v ≤ t * ‖v‖ + ((∑ j ∈ Finset.univ.erase i₀, ‖y i₀ + t • v - y j‖) -
            ∑ j ∈ Finset.univ.erase i₀, ‖y i₀ - y j‖)) ht.le
        rwa [mul_div_cancel_left₀ _ ht.ne', add_div, mul_div_cancel_left₀ _ ht.ne'] at hdiv
      have hslope' : Filter.Tendsto (fun t : ℝ ↦
          ((∑ j ∈ Finset.univ.erase i₀, ‖y i₀ + t • v - y j‖) -
            ∑ j ∈ Finset.univ.erase i₀, ‖y i₀ - y j‖) / t)
          (𝓝[>] (0 : ℝ)) (𝓝 (inner ℝ R v)) := by
        refine ((hasDerivAt_iff_tendsto_slope_zero.mp hline).mono_left
          (nhdsWithin_mono 0 fun _ ht ↦ ne_of_gt ht)).congr fun t ↦ ?_
        simp [zero_add, smul_eq_mul, div_eq_inv_mul]
      have hle : inner ℝ u v ≤ ‖v‖ + inner ℝ R v :=
        le_of_tendsto_of_tendsto tendsto_const_nhds (tendsto_const_nhds.add hslope')
          (Filter.eventually_of_mem self_mem_nhdsWithin fun t ht ↦ hsec t ht)
      rw [inner_sub_left]; linarith
    have hsq := hlin (u - R); rw [real_inner_self_eq_norm_sq] at hsq
    rcases eq_or_ne (u - R) 0 with h0 | hne
    · simp [h0]
    · have hpos : 0 < ‖u - R‖ := norm_pos_iff.mpr hne; nlinarith
  · intro huR b
    simp only [fermatWeberObj_apply, innerₗ_apply_apply]
    have hterm (j : ι) (hj : j ∈ Finset.univ.erase i₀) :
        inner ℝ (‖y i₀ - y j‖⁻¹ • (y i₀ - y j)) (b - y i₀) ≤ ‖y j - b‖ - ‖y j - y i₀‖ := by
      have hne : y i₀ - y j ≠ 0 := sub_ne_zero.mpr (hy j (Finset.mem_erase.mp hj).1).symm
      simpa [sub_sub_sub_cancel_right, norm_sub_rev] using
        inner_inv_norm_smul_sub_le hne (v := b - y j)
    have hsumR : inner ℝ R (b - y i₀) ≤
        ∑ j ∈ Finset.univ.erase i₀, ‖y j - b‖ - ∑ j ∈ Finset.univ.erase i₀, ‖y j - y i₀‖ := by
      rw [sum_inner]; exact (Finset.sum_le_sum hterm).trans_eq (Finset.sum_sub_distrib _ _)
    have hball : inner ℝ (u - R) (b - y i₀) ≤ ‖y i₀ - b‖ := by
      calc inner ℝ (u - R) (b - y i₀) ≤ ‖u - R‖ * ‖b - y i₀‖ :=
            (le_abs_self _).trans (abs_real_inner_le_norm _ _)
        _ ≤ 1 * ‖b - y i₀‖ := mul_le_mul_of_nonneg_right huR (norm_nonneg _)
        _ = ‖y i₀ - b‖ := by rw [one_mul, norm_sub_rev]
    have hsplit : inner ℝ u (b - y i₀) = inner ℝ (u - R) (b - y i₀) + inner ℝ R (b - y i₀) := by
      rw [inner_sub_left]; ring
    rw [← Finset.add_sum_erase Finset.univ (fun j ↦ ‖y j - y i₀‖) (Finset.mem_univ i₀),
      ← Finset.add_sum_erase Finset.univ (fun j ↦ ‖y j - b‖) (Finset.mem_univ i₀),
      sub_self, norm_zero, zero_add, real_inner_comm]
    linarith

/-- **Subdifferential optimality at an anchor point.** If `y j ≠ y i₀` for all `j ≠ i₀`, then
`y i₀` is a geometric median of `y` if and only if the resultant of unit vectors from the other
anchors has norm at most `1`. -/
theorem isGeometricMedian_anchor_iff {ι E : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {y : ι → E} {i₀ : ι}
    (hy : ∀ j, j ≠ i₀ → y j ≠ y i₀) :
    IsGeometricMedian y (y i₀) ↔
      ‖∑ j ∈ Finset.univ.erase i₀, ‖y i₀ - y j‖⁻¹ • (y i₀ - y j)‖ ≤ 1 := by
  rw [isGeometricMedian_iff_zero_mem_subdifferential,
    mem_subdifferential_fermatWeberObj_anchor_iff hy]
  simp

/-- **Three-point `120°` obtuse-angle criterion.** For `y : Fin 3 → E` with `y j ≠ y i₀` for
`j ≠ i₀` and `j₁, j₂` the other two indices, `y i₀` is a geometric median of `y` if and only if
the unit direction vectors from `y i₀` to `y j₁` and `y j₂` have inner product at most `-1 / 2`. -/
theorem isGeometricMedian_finThree_anchor_iff_inner_le_neg_half {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {y : Fin 3 → E} {i₀ j₁ j₂ : Fin 3}
    (hy : ∀ j, j ≠ i₀ → y j ≠ y i₀) (h₁ : j₁ ≠ i₀) (h₂ : j₂ ≠ i₀) (h₁₂ : j₁ ≠ j₂) :
    IsGeometricMedian y (y i₀) ↔
      inner ℝ (‖y j₁ - y i₀‖⁻¹ • (y j₁ - y i₀)) (‖y j₂ - y i₀‖⁻¹ • (y j₂ - y i₀)) ≤
        -(1 / 2 : ℝ) := by
  rw [isGeometricMedian_anchor_iff hy]
  have herase : Finset.univ.erase i₀ = ({j₁, j₂} : Finset (Fin 3)) := by
    ext j
    fin_cases i₀ <;> fin_cases j₁ <;> fin_cases j₂ <;> fin_cases j <;> simp_all
  rw [herase, Finset.sum_pair h₁₂]
  set u₁ : E := ‖y i₀ - y j₁‖⁻¹ • (y i₀ - y j₁)
  set u₂ : E := ‖y i₀ - y j₂‖⁻¹ • (y i₀ - y j₂)
  have hu₁ : ‖u₁‖ = 1 := by
    dsimp only [u₁]
    have hne : y i₀ - y j₁ ≠ 0 := sub_ne_zero.mpr (hy j₁ h₁).symm
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hne)]
  have hu₂ : ‖u₂‖ = 1 := by
    dsimp only [u₂]
    have hne : y i₀ - y j₂ ≠ 0 := sub_ne_zero.mpr (hy j₂ h₂).symm
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hne)]
  have hinner_eq :
      inner ℝ (‖y j₁ - y i₀‖⁻¹ • (y j₁ - y i₀)) (‖y j₂ - y i₀‖⁻¹ • (y j₂ - y i₀)) =
        inner ℝ u₁ u₂ := by
    have h1 : ‖y j₁ - y i₀‖⁻¹ • (y j₁ - y i₀) = -u₁ := by
      dsimp only [u₁]
      rw [norm_sub_rev, ← neg_sub (y i₀) (y j₁), smul_neg]
    have h2 : ‖y j₂ - y i₀‖⁻¹ • (y j₂ - y i₀) = -u₂ := by
      dsimp only [u₂]
      rw [norm_sub_rev, ← neg_sub (y i₀) (y j₂), smul_neg]
    rw [h1, h2, inner_neg_left, inner_neg_right, neg_neg]
  rw [hinner_eq]
  have hsq_iff : ‖u₁ + u₂‖ ≤ 1 ↔ ‖u₁ + u₂‖ ^ 2 ≤ (1 : ℝ) ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) zero_le_one).symm
  have hsq : ‖u₁ + u₂‖ ^ 2 = 2 + 2 * inner ℝ u₁ u₂ := by
    rw [norm_add_sq_real, hu₁, hu₂]
    ring
  rw [hsq_iff, hsq]
  constructor <;> intro h <;> linarith

end AnchorOptimality

/-! ### Segment-intersection uniqueness, non-collinear uniqueness, and 1D median -/

section UniquenessAndScalar

/-- Norm triangle inequality in difference form: `‖a - c‖ ≤ ‖a - b‖ + ‖b - c‖`. -/
theorem norm_sub_le_norm_sub_add_norm_sub {E : Type*} [NormedAddCommGroup E] (a b c : E) :
    ‖a - c‖ ≤ ‖a - b‖ + ‖b - c‖ := by
  simpa only [← dist_eq_norm] using dist_triangle a b c

/-- In a strictly convex real normed space (in particular, any real inner product space),
`‖a - b‖ + ‖b - c‖ = ‖a - c‖` if and only if `b ∈ segment ℝ a c`. -/
theorem norm_sub_add_norm_sub_eq_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [StrictConvexSpace ℝ E] (a b c : E) :
    ‖a - b‖ + ‖b - c‖ = ‖a - c‖ ↔ b ∈ segment ℝ a c := by
  rw [← dist_eq_norm, ← dist_eq_norm, ← dist_eq_norm,
    dist_add_dist_eq_iff (V := E), mem_segment_iff_wbtw]

/-- Strict triangle inequality in a strictly convex real normed space: `‖a - c‖ < ‖a - b‖ + ‖b - c‖`
if and only if `b ∉ segment ℝ a c`. -/
theorem norm_sub_lt_norm_sub_add_norm_sub_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [StrictConvexSpace ℝ E] (a b c : E) :
    ‖a - c‖ < ‖a - b‖ + ‖b - c‖ ↔ b ∉ segment ℝ a c := by
  rw [← dist_eq_norm, ← dist_eq_norm, ← dist_eq_norm,
    dist_lt_dist_add_dist_iff (V := E), mem_segment_iff_wbtw]

/-- **Four-point two-segment strict uniqueness (general disjoint pairs).** Given `y : Fin 4 → E` in
a strictly convex real normed space and two disjoint index pairs `{i₀, i₂}` and `{i₁, i₃}` whose
anchor segments intersect solely at `{b₀}`, `b₀` is the strict global minimizer of
`fermatWeberObj y`. -/
theorem isStrictMin_of_two_segments_of_disjoint {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [StrictConvexSpace ℝ E] {y : Fin 4 → E} {b₀ : E} {i₀ i₁ i₂ i₃ : Fin 4}
    (h02 : i₀ ≠ i₂) (h13 : i₁ ≠ i₃) (hdisj : Disjoint ({i₀, i₂} : Finset (Fin 4)) {i₁, i₃})
    (hinter : segment ℝ (y i₀) (y i₂) ∩ segment ℝ (y i₁) (y i₃) = {b₀}) :
    ∀ b : E, b ≠ b₀ → fermatWeberObj y b₀ < fermatWeberObj y b := by
  have hmem : b₀ ∈ segment ℝ (y i₀) (y i₂) ∩ segment ℝ (y i₁) (y i₃) := by
    rw [hinter]; exact Set.mem_singleton b₀
  have heq1 : ‖y i₀ - b₀‖ + ‖y i₂ - b₀‖ = ‖y i₀ - y i₂‖ := by
    rw [norm_sub_rev (y i₂) b₀]
    exact (norm_sub_add_norm_sub_eq_iff (y i₀) b₀ (y i₂)).mpr hmem.1
  have heq2 : ‖y i₁ - b₀‖ + ‖y i₃ - b₀‖ = ‖y i₁ - y i₃‖ := by
    rw [norm_sub_rev (y i₃) b₀]
    exact (norm_sub_add_norm_sub_eq_iff (y i₁) b₀ (y i₃)).mpr hmem.2
  have hunion : ({i₀, i₂} : Finset (Fin 4)) ∪ {i₁, i₃} = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_pair h02, Finset.card_pair h13,
      Fintype.card_fin]
  have hsplit (b : E) :
      fermatWeberObj y b = (‖y i₀ - b‖ + ‖y i₂ - b‖) + (‖y i₁ - b‖ + ‖y i₃ - b‖) := by
    rw [fermatWeberObj_apply, ← hunion, Finset.sum_union hdisj, Finset.sum_pair h02,
      Finset.sum_pair h13]
  intro b hb
  rw [hsplit b₀, hsplit b, heq1, heq2]
  have hle1 : ‖y i₀ - y i₂‖ ≤ ‖y i₀ - b‖ + ‖y i₂ - b‖ := by
    rw [norm_sub_rev (y i₂) b]; exact norm_sub_le_norm_sub_add_norm_sub (y i₀) b (y i₂)
  have hle2 : ‖y i₁ - y i₃‖ ≤ ‖y i₁ - b‖ + ‖y i₃ - b‖ := by
    rw [norm_sub_rev (y i₃) b]; exact norm_sub_le_norm_sub_add_norm_sub (y i₁) b (y i₃)
  have hnot : ¬ (b ∈ segment ℝ (y i₀) (y i₂) ∧ b ∈ segment ℝ (y i₁) (y i₃)) := fun hboth ↦ by
    have hmem' : b ∈ segment ℝ (y i₀) (y i₂) ∩ segment ℝ (y i₁) (y i₃) := hboth
    rw [hinter, Set.mem_singleton_iff] at hmem'; exact hb hmem'
  rcases not_and_or.mp hnot with hb1 | hb2
  · have hlt1 : ‖y i₀ - y i₂‖ < ‖y i₀ - b‖ + ‖y i₂ - b‖ := by
      rw [norm_sub_rev (y i₂) b]
      exact (norm_sub_lt_norm_sub_add_norm_sub_iff (y i₀) b (y i₂)).mpr hb1
    linarith
  · have hlt2 : ‖y i₁ - y i₃‖ < ‖y i₁ - b‖ + ‖y i₃ - b‖ := by
      rw [norm_sub_rev (y i₃) b]
      exact (norm_sub_lt_norm_sub_add_norm_sub_iff (y i₁) b (y i₃)).mpr hb2
    linarith

/-- **Four-point two-segment strict uniqueness.** If
`segment ℝ (y 0) (y 2) ∩ segment ℝ (y 1) (y 3) = {b₀}` for `y : Fin 4 → E` in a strictly convex
real normed space, then `b₀` is the strict global minimizer of `fermatWeberObj y`. -/
theorem isStrictMin_of_two_segments {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [StrictConvexSpace ℝ E] {y : Fin 4 → E} {b₀ : E}
    (hinter : segment ℝ (y 0) (y 2) ∩ segment ℝ (y 1) (y 3) = {b₀}) :
    ∀ b : E, b ≠ b₀ → fermatWeberObj y b₀ < fermatWeberObj y b :=
  isStrictMin_of_two_segments_of_disjoint (i₀ := 0) (i₁ := 1) (i₂ := 2) (i₃ := 3)
    (by decide) (by decide) (by decide) hinter

/-- Any strict global minimizer of `fermatWeberObj y` is the unique geometric median of `y`. -/
theorem unique_isGeometricMedian_of_isStrictMin {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    {y : ι → E} {b₀ : E} (hstrict : ∀ b : E, b ≠ b₀ → fermatWeberObj y b₀ < fermatWeberObj y b) :
    IsGeometricMedian y b₀ ∧ ∀ b : E, IsGeometricMedian y b → b = b₀ := by
  refine ⟨?_, fun b hb ↦ by_contra fun hne ↦ by linarith [hstrict b hne, hb.le b₀]⟩
  rw [isGeometricMedian_iff_isMinOn, isMinOn_univ_iff]; intro b
  rcases eq_or_ne b b₀ with rfl | hne
  · exact le_rfl
  · exact (hstrict b hne).le

/-- Under the two-segment singleton intersection condition, `b₀` is the unique geometric median
of `y : Fin 4 → E`. -/
theorem unique_isGeometricMedian_of_two_segments {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [StrictConvexSpace ℝ E] {y : Fin 4 → E} {b₀ : E}
    (hinter : segment ℝ (y 0) (y 2) ∩ segment ℝ (y 1) (y 3) = {b₀}) :
    IsGeometricMedian y b₀ ∧ ∀ b : E, IsGeometricMedian y b → b = b₀ :=
  unique_isGeometricMedian_of_isStrictMin (isStrictMin_of_two_segments hinter)

/-- **Strict convexity of the Fermat–Weber objective for non-collinear anchors.** In a strictly
convex real normed space, if `Set.range y` is not collinear, then `fermatWeberObj y` is strictly
convex on `Set.univ`. -/
theorem strictConvexOn_fermatWeberObj_of_not_collinear {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [StrictConvexSpace ℝ E] {y : ι → E}
    (hy : ¬ Collinear ℝ (Set.range y)) :
    StrictConvexOn ℝ Set.univ (fermatWeberObj y) := by
  refine ⟨convex_univ, fun b₁ _ b₂ _ hne s t hs ht hst ↦ ?_⟩
  simp only [fermatWeberObj_apply, smul_eq_mul, Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  have hcomb (i : ι) : y i - (s • b₁ + t • b₂) = s • (y i - b₁) + t • (y i - b₂) := by
    calc y i - (s • b₁ + t • b₂) = (s + t) • y i - (s • b₁ + t • b₂) := by rw [hst, one_smul]
      _ = s • (y i - b₁) + t • (y i - b₂) := by rw [add_smul, smul_sub, smul_sub]; abel
  have hle (i : ι) : ‖y i - (s • b₁ + t • b₂)‖ ≤ s * ‖y i - b₁‖ + t * ‖y i - b₂‖ := by
    calc ‖y i - (s • b₁ + t • b₂)‖ = ‖s • (y i - b₁) + t • (y i - b₂)‖ := by rw [hcomb]
      _ ≤ ‖s • (y i - b₁)‖ + ‖t • (y i - b₂)‖ := norm_add_le _ _
      _ = s * ‖y i - b₁‖ + t * ‖y i - b₂‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg hs.le, Real.norm_of_nonneg ht.le]
  have hex : ∃ i₀ : ι, ‖y i₀ - (s • b₁ + t • b₂)‖ < s * ‖y i₀ - b₁‖ + t * ‖y i₀ - b₂‖ := by
    by_contra hall; push Not at hall
    have hcol : Collinear ℝ (Set.range y) := by
      rw [collinear_iff_exists_forall_eq_smul_vadd]; refine ⟨b₁, b₂ - b₁, ?_⟩
      rintro _ ⟨i, rfl⟩
      have hi := le_antisymm (hle i) (hall i)
      have heq_norm :
          ‖s • (y i - b₁) + t • (y i - b₂)‖ = ‖s • (y i - b₁)‖ + ‖t • (y i - b₂)‖ := by
        calc ‖s • (y i - b₁) + t • (y i - b₂)‖ = ‖y i - (s • b₁ + t • b₂)‖ := by rw [hcomb]
          _ = s * ‖y i - b₁‖ + t * ‖y i - b₂‖ := hi
          _ = ‖s • (y i - b₁)‖ + ‖t • (y i - b₂)‖ := by
              rw [norm_smul, norm_smul, Real.norm_of_nonneg hs.le, Real.norm_of_nonneg ht.le]
      have hray : SameRay ℝ (y i - b₁) (y i - b₂) := by
        have h1 := (sameRay_iff_norm_add.mpr heq_norm).pos_smul_left (inv_pos.mpr hs)
        have h2 := h1.pos_smul_right (inv_pos.mpr ht)
        rwa [smul_smul, inv_mul_cancel₀ hs.ne', one_smul,
          smul_smul, inv_mul_cancel₀ ht.ne', one_smul] at h2
      rcases hray with h0 | h0 | ⟨r₁, r₂, _, hr₂, hr⟩
      · exact ⟨0, by simp [sub_eq_zero.mp h0]⟩
      · exact ⟨1, by simp [sub_eq_zero.mp h0]⟩
      · have hrne : r₁ - r₂ ≠ 0 := fun h0 ↦ by
          rw [sub_eq_zero.mp h0] at hr
          exact hne (sub_right_inj.mp (smul_right_injective E hr₂.ne' hr))
        refine ⟨-r₂ / (r₁ - r₂), ?_⟩
        have hlin : (r₁ - r₂) • (y i - b₁) = (-r₂) • (b₂ - b₁) := by
          calc (r₁ - r₂) • (y i - b₁) = r₂ • (y i - b₂) - r₂ • (y i - b₁) := by rw [sub_smul, hr]
            _ = r₂ • ((y i - b₂) - (y i - b₁)) := (smul_sub r₂ _ _).symm
            _ = (-r₂) • (b₂ - b₁) := by
                rw [show (y i - b₂) - (y i - b₁) = -(b₂ - b₁) by abel, smul_neg, neg_smul]
        have hyi : y i - b₁ = (-r₂ / (r₁ - r₂)) • (b₂ - b₁) := by
          calc y i - b₁ = (r₁ - r₂)⁻¹ • ((r₁ - r₂) • (y i - b₁)) := by
                rw [smul_smul, inv_mul_cancel₀ hrne, one_smul]
            _ = (r₁ - r₂)⁻¹ • ((-r₂) • (b₂ - b₁)) := by rw [hlin]
            _ = (-r₂ / (r₁ - r₂)) • (b₂ - b₁) := by rw [smul_smul, div_eq_inv_mul, mul_comm]
        rw [vadd_eq_add, ← hyi, sub_add_cancel]
    exact hy hcol
  obtain ⟨i₀, hi₀⟩ := hex
  exact Finset.sum_lt_sum (fun i _ ↦ hle i) ⟨i₀, Finset.mem_univ i₀, hi₀⟩

/-- Non-collinear anchor points in a strictly convex real normed space have at most one geometric
median. -/
theorem eq_of_isGeometricMedian_of_not_collinear {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [StrictConvexSpace ℝ E] {y : ι → E} (hy : ¬ Collinear ℝ (Set.range y))
    {b₁ b₂ : E} (h₁ : IsGeometricMedian y b₁) (h₂ : IsGeometricMedian y b₂) : b₁ = b₂ :=
  (strictConvexOn_fermatWeberObj_of_not_collinear hy).eq_of_isMinOn
    ((isGeometricMedian_iff_isMinOn y b₁).mp h₁) ((isGeometricMedian_iff_isMinOn y b₂).mp h₂)
    (Set.mem_univ b₁) (Set.mem_univ b₂)

/-- **Uniqueness of the geometric median for non-collinear anchors.** In a proper strictly convex
real normed space (in particular, any finite-dimensional real inner product space), every nonempty
non-collinear finite anchor family has a unique geometric median. -/
theorem existsUnique_isGeometricMedian_of_not_collinear {ι E : Type*} [Fintype ι] [Nonempty ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [StrictConvexSpace ℝ E] [ProperSpace E]
    {y : ι → E} (hy : ¬ Collinear ℝ (Set.range y)) :
    ∃! b₀ : E, IsGeometricMedian y b₀ := by
  obtain ⟨b₀, hb₀⟩ := exists_isGeometricMedian y
  exact ⟨b₀, hb₀, fun b hb ↦ eq_of_isGeometricMedian_of_not_collinear hy hb hb₀⟩

/-- Any point `t` strictly between the two middle values `v ⟨k - 1, _⟩` and `v ⟨k, _⟩` of a
strictly monotone `v : Fin (2 * k) → ℝ` (`k ≥ 1`) avoids `Set.range v`. -/
theorem notMem_range_of_mem_Ioo_mid {k : ℕ} (hk : 1 ≤ k) {v : Fin (2 * k) → ℝ}
    (hv : StrictMono v) {t : ℝ}
    (ht : t ∈ Set.Ioo (v ⟨k - 1, by omega⟩) (v ⟨k, by omega⟩)) :
    t ∉ Set.range v := by
  rintro ⟨i, rfl⟩
  rcases Nat.lt_or_ge i.1 k with hi | hi
  · have hvle : v i ≤ v ⟨k - 1, by omega⟩ := hv.monotone (Fin.mk_le_mk.mpr (by omega))
    linarith [ht.1]
  · have hvle : v ⟨k, by omega⟩ ≤ v i := hv.monotone (Fin.mk_le_mk.mpr hi)
    linarith [ht.2]

/-- **Scalar even-size median midpoint optimality.** For `k ≥ 1` and strictly monotone
`v : Fin (2 * k) → ℝ`, every `t ∈ Set.Ioo (v ⟨k - 1, _⟩) (v ⟨k, _⟩)` is a geometric median of `v`
and misses `Set.range v`. -/
theorem isGeometricMedian_of_mem_Ioo_even {k : ℕ} (hk : 1 ≤ k) {v : Fin (2 * k) → ℝ}
    (hv : StrictMono v) {t : ℝ}
    (ht : t ∈ Set.Ioo (v ⟨k - 1, by omega⟩) (v ⟨k, by omega⟩)) :
    IsGeometricMedian v t ∧ t ∉ Set.range v := by
  have hmiss := notMem_range_of_mem_Ioo_mid hk hv ht
  refine ⟨?_, hmiss⟩
  rw [isGeometricMedian_iff_sum_unit_eq_zero_of_notMem_range hmiss]
  have hcast :
      (∑ i : Fin (2 * k), ‖t - v i‖⁻¹ • (t - v i)) =
        ∑ i : Fin (k + k), ‖t - v (Fin.cast (by omega) i)‖⁻¹ •
          (t - v (Fin.cast (by omega) i)) :=
    Fintype.sum_equiv (finCongr (by omega : 2 * k = k + k)) _ _ fun _ ↦ rfl
  rw [hcast, Fin.sum_univ_add]
  have hleft : ∑ j : Fin k, ‖t - v (Fin.cast (by omega) (Fin.castAdd k j))‖⁻¹ •
      (t - v (Fin.cast (by omega) (Fin.castAdd k j))) = (k : ℝ) := by
    have hterm (j : Fin k) : ‖t - v (Fin.cast (by omega) (Fin.castAdd k j))‖⁻¹ •
        (t - v (Fin.cast (by omega) (Fin.castAdd k j))) = (1 : ℝ) := by
      have hpos : 0 < t - v (Fin.cast (by omega) (Fin.castAdd k j)) := sub_pos.mpr
        (lt_of_le_of_lt (hv.monotone (Fin.mk_le_mk.mpr (by simp; omega))) ht.1)
      simp only [smul_eq_mul, Real.norm_eq_abs, abs_of_pos hpos, inv_mul_cancel₀ hpos.ne']
    rw [Finset.sum_congr rfl fun j _ ↦ hterm j]; simp
  have hright : ∑ j : Fin k, ‖t - v (Fin.cast (by omega) (Fin.natAdd k j))‖⁻¹ •
      (t - v (Fin.cast (by omega) (Fin.natAdd k j))) = -(k : ℝ) := by
    have hterm (j : Fin k) : ‖t - v (Fin.cast (by omega) (Fin.natAdd k j))‖⁻¹ •
        (t - v (Fin.cast (by omega) (Fin.natAdd k j))) = (-1 : ℝ) := by
      have hneg : t - v (Fin.cast (by omega) (Fin.natAdd k j)) < 0 := sub_neg.mpr
        (lt_of_lt_of_le ht.2 (hv.monotone (Fin.mk_le_mk.mpr (by simp))))
      simp only [smul_eq_mul, Real.norm_eq_abs, abs_of_neg hneg]
      rw [← neg_inv, neg_mul, inv_mul_cancel₀ hneg.ne]
    rw [Finset.sum_congr rfl fun j _ ↦ hterm j]; simp
  rw [hleft, hright, add_neg_cancel]

/-- Explicit `|v i - x|` minimization form of `Convex.isGeometricMedian_of_mem_Ioo_even`. -/
theorem isMinOn_sum_abs_of_mem_Ioo_even {k : ℕ} (hk : 1 ≤ k) {v : Fin (2 * k) → ℝ}
    (hv : StrictMono v) {t : ℝ}
    (ht : t ∈ Set.Ioo (v ⟨k - 1, by omega⟩) (v ⟨k, by omega⟩)) :
    IsMinOn (fun x : ℝ ↦ ∑ i, |v i - x|) Set.univ t := by
  have hmed := (isGeometricMedian_of_mem_Ioo_even hk hv ht).1
  rw [isMinOn_univ_iff]; intro x
  simpa only [fermatWeberObj_apply, Real.norm_eq_abs] using hmed.le x

end UniquenessAndScalar

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

/-- **Symmetric square witness.** For the four vertices `(±1, ±1)` of the unit square in
`EuclideanSpace ℝ (Fin 2)`, `0` is the strict unique geometric median. -/
theorem isGeometricMedian_square_zero :
    let y : Fin 4 → EuclideanSpace ℝ (Fin 2) := ![!₂[1, 1], !₂[-1, 1], !₂[-1, -1], !₂[1, -1]]
    IsGeometricMedian y 0 ∧ ∀ b : EuclideanSpace ℝ (Fin 2), b ≠ 0 →
      fermatWeberObj y 0 < fermatWeberObj y b := by
  intro y
  have hinter :
      segment ℝ (y 0) (y 2) ∩ segment ℝ (y 1) (y 3) = {(0 : EuclideanSpace ℝ (Fin 2))} := by
    ext p; simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨⟨a, b, _ha, _hb, _hab, hp1⟩, ⟨c, d, _hc, _hd, _hcd, hp2⟩⟩
      have h10 : a + -b = p.ofLp 0 := by
        simpa [y] using congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z.ofLp 0) hp1
      have h11 : a + -b = p.ofLp 1 := by
        simpa [y] using congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z.ofLp 1) hp1
      have h20 : -c + d = p.ofLp 0 := by
        simpa [y] using congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z.ofLp 0) hp2
      have h21 : c + -d = p.ofLp 1 := by
        simpa [y] using congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z.ofLp 1) hp2
      ext i; fin_cases i
      · change p.ofLp 0 = 0; linarith
      · change p.ofLp 1 = 0; linarith
    · rintro rfl
      refine ⟨⟨(1 / 2 : ℝ), (1 / 2 : ℝ), by norm_num, by norm_num, by norm_num, ?_⟩,
        ⟨(1 / 2 : ℝ), (1 / 2 : ℝ), by norm_num, by norm_num, by norm_num, ?_⟩⟩
      · ext i; fin_cases i <;> simp [y]
      · ext i; fin_cases i <;> simp [y]
  have hstrict := isStrictMin_of_two_segments hinter
  exact ⟨(unique_isGeometricMedian_of_isStrictMin hstrict).1, hstrict⟩

/-- **Negative witness on the symmetric square.** None of the four vertices `(±1, ±1)` of the
unit square in `EuclideanSpace ℝ (Fin 2)` is a geometric median. -/
theorem not_isGeometricMedian_square_anchor (i : Fin 4) :
    let y : Fin 4 → EuclideanSpace ℝ (Fin 2) := ![!₂[1, 1], !₂[-1, 1], !₂[-1, -1], !₂[1, -1]]
    ¬ IsGeometricMedian y (y i) := by
  intro y hmed
  have hne : y i ≠ 0 := fun h0 ↦ by
    have h0' := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) h0
    fin_cases i <;> simp [y] at h0'
  linarith [isGeometricMedian_square_zero.2 (y i) hne, hmed.le 0]

/-- **Obtuse `120°` anchor median witness.** For the triangle `(0, 0)`, `(-1, √3)`, `(1, 0)` in
`EuclideanSpace ℝ (Fin 2)`, the angle at `(0, 0)` is `120°` (`inner = -1 / 2`), and `(0, 0)` is
a geometric median (witnessing sharpness of the `-1 / 2` threshold). -/
theorem isGeometricMedian_obtuseTriangle_zero :
    let y : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
      ![!₂[0, 0], !₂[-1, Real.sqrt 3], !₂[1, 0]]
    IsGeometricMedian y (y 0) ∧
      inner ℝ (‖y 1 - y 0‖⁻¹ • (y 1 - y 0)) (‖y 2 - y 0‖⁻¹ • (y 2 - y 0)) = -(1 / 2 : ℝ) := by
  intro y
  have hy0 : y 0 = 0 := by ext i; fin_cases i <;> simp [y]
  have hy_ne : ∀ j : Fin 3, j ≠ 0 → y j ≠ y 0 := fun j hj h0 ↦ by
    have h0' := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) h0
    fin_cases j
    · exact hj rfl
    · simp [y] at h0'
    · simp [y] at h0'
  have hn1 : ‖y 1 - y 0‖ = 2 := by
    rw [hy0, sub_zero, EuclideanSpace.norm_eq]
    have hsum : ∑ i : Fin 2, ‖y 1 i‖ ^ 2 = (4 : ℝ) := by
      rw [Fin.sum_univ_two]; simp [y, Real.norm_eq_abs, sq_abs]; norm_num
    rw [hsum, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hn2 : ‖y 2 - y 0‖ = 1 := by
    rw [hy0, sub_zero, EuclideanSpace.norm_eq]
    have hsum : ∑ i : Fin 2, ‖y 2 i‖ ^ 2 = (1 : ℝ) := by rw [Fin.sum_univ_two]; simp [y]
    rw [hsum]; norm_num
  have hinner :
      inner ℝ (‖y 1 - y 0‖⁻¹ • (y 1 - y 0)) (‖y 2 - y 0‖⁻¹ • (y 2 - y 0)) = -(1 / 2 : ℝ) := by
    rw [hn1, hn2, hy0, sub_zero, sub_zero, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [y, Matrix.cons_val_one, Matrix.cons_val_zero, star_trivial]
    norm_num [dotProduct, Fin.sum_univ_two]
  refine ⟨(isGeometricMedian_finThree_anchor_iff_inner_le_neg_half hy_ne
    (i₀ := 0) (j₁ := 1) (j₂ := 2) (by decide) (by decide) (by decide)).mpr (by rw [hinner]),
    hinner⟩

/-- **Negative witness on the obtuse `120°` triangle.** Neither of the acute-angle vertices `y 1`
or `y 2` of the `120°` triangle `(0, 0)`, `(-1, √3)`, `(1, 0)` is a geometric median. -/
theorem not_isGeometricMedian_obtuseTriangle_other :
    let y : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
      ![!₂[0, 0], !₂[-1, Real.sqrt 3], !₂[1, 0]]
    ¬ IsGeometricMedian y (y 1) ∧ ¬ IsGeometricMedian y (y 2) := by
  intro y
  have hy_ne1 : ∀ j : Fin 3, j ≠ 1 → y j ≠ y 1 := fun j hj h0 ↦ by
    have h0' := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z.ofLp 0) h0
    fin_cases j
    · simp [y] at h0'
    · exact hj rfl
    · simp [y] at h0'; norm_num at h0'
  have hy_ne2 : ∀ j : Fin 3, j ≠ 2 → y j ≠ y 2 := fun j hj h0 ↦ by
    have h0' := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z.ofLp 0) h0
    fin_cases j
    · simp [y] at h0'
    · simp [y] at h0'; norm_num at h0'
    · exact hj rfl
  have hdot1 : inner ℝ (y 0 - y 1) (y 2 - y 1) = 5 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [y, dotProduct, Fin.sum_univ_two]; norm_num
  have hdot2 : inner ℝ (y 0 - y 2) (y 1 - y 2) = 2 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [y, dotProduct, Fin.sum_univ_two]; norm_num
  constructor
  · rw [isGeometricMedian_finThree_anchor_iff_inner_le_neg_half hy_ne1
      (i₀ := 1) (j₁ := 0) (j₂ := 2) (by decide) (by decide) (by decide)]
    have hpos : 0 < inner ℝ (‖y 0 - y 1‖⁻¹ • (y 0 - y 1)) (‖y 2 - y 1‖⁻¹ • (y 2 - y 1)) := by
      rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real, hdot1]
      have hn01 : 0 < ‖y 0 - y 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hy_ne1 0 (by decide)))
      have hn21 : 0 < ‖y 2 - y 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hy_ne1 2 (by decide)))
      positivity
    linarith
  · rw [isGeometricMedian_finThree_anchor_iff_inner_le_neg_half hy_ne2
      (i₀ := 2) (j₁ := 0) (j₂ := 1) (by decide) (by decide) (by decide)]
    have hpos : 0 < inner ℝ (‖y 0 - y 2‖⁻¹ • (y 0 - y 2)) (‖y 1 - y 2‖⁻¹ • (y 1 - y 2)) := by
      rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real, hdot2]
      have hn02 : 0 < ‖y 0 - y 2‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hy_ne2 0 (by decide)))
      have hn12 : 0 < ‖y 1 - y 2‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hy_ne2 1 (by decide)))
      positivity
    linarith

/-- **Equilateral triangle off-anchor median witness.** For the equilateral triangle `(2, 0)`,
`(-1, √3)`, `(-1, -√3)` in `EuclideanSpace ℝ (Fin 2)`, `0` is the unique geometric median and lies
outside `Set.range y`. -/
theorem isGeometricMedian_equilateralTriangle_zero :
    let y : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
      ![!₂[2, 0], !₂[-1, Real.sqrt 3], !₂[-1, -Real.sqrt 3]]
    IsGeometricMedian y 0 ∧ (0 : EuclideanSpace ℝ (Fin 2)) ∉ Set.range y ∧
      ∀ b : EuclideanSpace ℝ (Fin 2), IsGeometricMedian y b → b = 0 := by
  intro y
  have hnorm (i : Fin 3) : ‖(0 : EuclideanSpace ℝ (Fin 2)) - y i‖ = 2 := by
    rw [zero_sub, norm_neg, EuclideanSpace.norm_eq]
    have hsum : ∑ j : Fin 2, ‖y i j‖ ^ 2 = (4 : ℝ) := by
      rw [Fin.sum_univ_two]; fin_cases i <;> simp [y, Real.norm_eq_abs, sq_abs] <;> norm_num
    rw [hsum, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hmiss : (0 : EuclideanSpace ℝ (Fin 2)) ∉ Set.range y := fun ⟨i, hi⟩ ↦ by
    have hn := hnorm i; rw [← hi, sub_self, norm_zero] at hn; norm_num at hn
  have hsum0 : ∑ i : Fin 3, ‖(0 : EuclideanSpace ℝ (Fin 2)) - y i‖⁻¹ • (0 - y i) = 0 := by
    simp_rw [hnorm, Fin.sum_univ_three]; ext j; fin_cases j <;> simp [y]; ring
  have hmed0 : IsGeometricMedian y 0 :=
    (isGeometricMedian_iff_sum_unit_eq_zero_of_notMem_range hmiss).mpr hsum0
  have hnotcol : ¬ Collinear ℝ (Set.range y) := by
    intro hcol; rw [collinear_iff_exists_forall_eq_smul_vadd] at hcol
    obtain ⟨p, v, hp⟩ := hcol
    obtain ⟨c₀, hc₀⟩ := hp (y 0) ⟨0, rfl⟩
    obtain ⟨c₁, hc₁⟩ := hp (y 1) ⟨1, rfl⟩
    obtain ⟨c₂, hc₂⟩ := hp (y 2) ⟨2, rfl⟩
    have hv1 : y 1 - y 0 = (c₁ - c₀) • v := by
      rw [hc₁, hc₀, vadd_eq_add, vadd_eq_add, add_sub_add_right_eq_sub, sub_smul]
    have hv2 : y 2 - y 0 = (c₂ - c₀) • v := by
      rw [hc₂, hc₀, vadd_eq_add, vadd_eq_add, add_sub_add_right_eq_sub, sub_smul]
    have h0_1 : (-1 : ℝ) - 2 = (c₁ - c₀) * v.ofLp 0 := by
      simpa [y] using congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z.ofLp 0) hv1
    have h0_2 : (-1 : ℝ) - 2 = (c₂ - c₀) * v.ofLp 0 := by
      simpa [y] using congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z.ofLp 0) hv2
    have h1_1 : Real.sqrt 3 = (c₁ - c₀) * v.ofLp 1 := by
      simpa [y] using congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z.ofLp 1) hv1
    have h1_2 : -Real.sqrt 3 = (c₂ - c₀) * v.ofLp 1 := by
      simpa [y] using congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z.ofLp 1) hv2
    have hv0_ne : v.ofLp 0 ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at h0_1; norm_num at h0_1
    have hceq : c₁ - c₀ = c₂ - c₀ := mul_right_cancel₀ hv0_ne (by linarith)
    have hsqrt : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    rw [← hceq] at h1_2; linarith
  exact ⟨hmed0, hmiss, fun b hb ↦ eq_of_isGeometricMedian_of_not_collinear hnotcol hb hmed0⟩

/-- **Negative witness on the equilateral triangle.** None of the three vertices of the equilateral
triangle is a geometric median. -/
theorem not_isGeometricMedian_equilateralTriangle_anchor (i : Fin 3) :
    let y : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
      ![!₂[2, 0], !₂[-1, Real.sqrt 3], !₂[-1, -Real.sqrt 3]]
    ¬ IsGeometricMedian y (y i) := fun hmed ↦
  isGeometricMedian_equilateralTriangle_zero.2.1
    ⟨i, isGeometricMedian_equilateralTriangle_zero.2.2 _ hmed⟩

/-- **Scalar non-uniqueness witness.** On `ℝ`, the two-point family `![0, 2]` admits distinct
off-anchor geometric medians `1 / 2` and `3 / 2`, while `3` is not a geometric median. -/
theorem exists_two_isGeometricMedian_scalar_even :
    let v : Fin 2 → ℝ := ![0, 2]
    IsGeometricMedian v (1 / 2 : ℝ) ∧ IsGeometricMedian v (3 / 2 : ℝ) ∧
      (1 / 2 : ℝ) ≠ (3 / 2 : ℝ) ∧ ¬ IsGeometricMedian v 3 := by
  intro v
  have hv : StrictMono v := fun a b hab ↦ by fin_cases a <;> fin_cases b <;> simp [v] at hab ⊢
  have hm1 := (isGeometricMedian_of_mem_Ioo_even (k := 1) le_rfl hv
    (t := (1 / 2 : ℝ)) (by simp [v]; norm_num)).1
  have hm2 := (isGeometricMedian_of_mem_Ioo_even (k := 1) le_rfl hv
    (t := (3 / 2 : ℝ)) (by simp [v]; norm_num)).1
  refine ⟨hm1, hm2, by norm_num, fun h3 ↦ ?_⟩
  have hle := h3.le (1 / 2)
  simp [fermatWeberObj_apply, Fin.sum_univ_two, v] at hle; norm_num at hle

end Witnesses

end Convex
