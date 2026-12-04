/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Statistics.Depth.HalfspaceDepth
public import TauCeti.Probability.Process.EmpiricalMeasure

import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Data.Fin.VecNotation
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousLinearMap
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Halfspace Symmetry, Compact Central Regions, Tukey Medians, and Donoho–Gasko Breakdown

Building directly on the canonical Tukey halfspace depth `MeasureTheory.Measure.halfspaceDepth` and
central regions `MeasureTheory.Measure.halfspaceCentralRegion` from
`PaperLib.Statistics.Depth.HalfspaceDepth`, this module develops:

1. **Halfspace and central symmetry (general Zuo–Serfling P2 without hyperplane atomlessness)**:
   `PaperLib.MeasureTheory.Measure.IsHalfspaceSymmetric` and
   `PaperLib.MeasureTheory.Measure.IsCentrallySymmetric`, showing that central symmetry implies
   halfspace symmetry and that every center of halfspace symmetry has depth at least `1 / 2` and
   globally maximizes `μ.halfspaceDepth` for any probability measure (including discrete and atomic
   laws).
2. **Boundedness and compactness of positive-level central regions**:
   `PaperLib.MeasureTheory.Measure.isBounded_halfspaceCentralRegion` and
   `PaperLib.MeasureTheory.Measure.isCompact_halfspaceCentralRegion`.
3. **Maximum halfspace depth, Tukey medians, and empirical Rado centerpoint counting**:
   `PaperLib.MeasureTheory.Measure.maxHalfspaceDepth`,
   `PaperLib.MeasureTheory.Measure.IsTukeyMedian`, exact empirical halfspace frequency
   `PaperLib.MeasureTheory.Measure.empiricalMeasureOfFintype_measureReal_halfspace`, and the
   finite-sample `n / (d + 1)` closed-halfspace counting theorem
   `PaperLib.MeasureTheory.Measure.radoCenterpoint_empirical_halfspaceCount_ge`.
4. **Donoho–Gasko (1992) population mixture and finite-sample addition-contamination breakdown
   lower bounds**: depth perturbation inequalities, compact-region containment for
   `ε < α* / (1 + α*)`, universal `1 / (d + 2)` and dimension-free halfspace-symmetric `1 / 3`
   breakdown lower bounds, convex-hull containment of positive-depth points, and finite-sample
   addition-contamination containment and uniform norm bounds.
5. **Explicit four-point planar square witness**: concrete non-degenerate positive and negative
   witnesses under standard Lean axioms (`squareVertices`, symmetry, depth `1 / 2` at the origin,
   exterior non-median `(2, 0)`, compact level-`1 / 2` central region, and single-outlier
   non-breakdown in the unit ball).

All results are proved under standard Lean axioms.

## Main definitions

* `PaperLib.MeasureTheory.Measure.IsHalfspaceSymmetric`: halfspace (angular) symmetry of a Borel
  measure about a center `m`.
* `PaperLib.MeasureTheory.Measure.IsCentrallySymmetric`: central (point-reflection) symmetry of a
  Borel measure about `m`.
* `PaperLib.MeasureTheory.Measure.maxHalfspaceDepth`: maximum Tukey halfspace depth attained by a
  measure `μ`.
* `PaperLib.MeasureTheory.Measure.IsTukeyMedian`: global maximizer of `μ.halfspaceDepth`.
* `PaperLib.MeasureTheory.Measure.squareVertices`: the four unit coordinate vertices `(±1, 0)` and
  `(0, ±1)` in `EuclideanSpace ℝ (Fin 2)`.

## Main results

* `PaperLib.MeasureTheory.Measure.IsCentrallySymmetric.isHalfspaceSymmetric`,
  `PaperLib.MeasureTheory.Measure.IsHalfspaceSymmetric.half_le_halfspaceDepth`,
  `PaperLib.MeasureTheory.Measure.IsHalfspaceSymmetric.isMaxOn_halfspaceDepth`,
  `PaperLib.MeasureTheory.Measure.IsCentrallySymmetric.half_le_halfspaceDepth`,
  `PaperLib.MeasureTheory.Measure.IsCentrallySymmetric.isMaxOn_halfspaceDepth`.
* `PaperLib.MeasureTheory.Measure.isBounded_halfspaceCentralRegion`,
  `PaperLib.MeasureTheory.Measure.isCompact_halfspaceCentralRegion`.
* `PaperLib.MeasureTheory.Measure.halfspaceDepth_le_maxHalfspaceDepth`,
  `PaperLib.MeasureTheory.Measure.maxHalfspaceDepth_le_one`,
  `PaperLib.MeasureTheory.Measure.IsTukeyMedian.halfspaceDepth_eq_maxHalfspaceDepth`,
  `PaperLib.MeasureTheory.Measure.empiricalMeasureOfFintype_measureReal_halfspace`,
  `PaperLib.MeasureTheory.Measure.radoCenterpoint_empirical_halfspaceCount_ge`.
* `PaperLib.MeasureTheory.Measure.isProbabilityMeasure_mixture`,
  `PaperLib.MeasureTheory.Measure.halfspaceDepth_mixture_ge`,
  `PaperLib.MeasureTheory.Measure.halfspaceDepth_mixture_le`,
  `PaperLib.MeasureTheory.Measure.donohoGasko_mixture_tukeyMedian_mem_compactRegion`,
  `PaperLib.MeasureTheory.Measure.donohoGasko_mixture_tukeyMedian_universal_breakdown`,
  `PaperLib.MeasureTheory.Measure.donohoGasko_mixture_tukeyMedian_symmetric_breakdown`,
  `PaperLib.MeasureTheory.Measure.mem_convexHull_of_halfspaceDepth_pos`,
  `PaperLib.MeasureTheory.Measure.donohoGasko_finiteSample_additionBreakdown_mem_convexHull`,
  `PaperLib.MeasureTheory.Measure.donohoGasko_finiteSample_universal_breakdown`,
  `PaperLib.MeasureTheory.Measure.donohoGasko_finiteSample_symmetric_breakdown`.
* `PaperLib.MeasureTheory.Measure.isCentrallySymmetric_empiricalMeasure_squareVertices`,
  `PaperLib.MeasureTheory.Measure.halfspaceDepth_empiricalMeasure_squareVertices_zero`,
  `PaperLib.MeasureTheory.Measure.isTukeyMedian_empiricalMeasure_squareVertices_zero`,
  `PaperLib.MeasureTheory.Measure.not_isTukeyMedian_empiricalMeasure_squareVertices_two`,
  `PaperLib.MeasureTheory.Measure.isCompact_halfspaceCentralRegion_squareVertices_half`,
  `PaperLib.MeasureTheory.Measure.donohoGasko_squareVertices_singleOutlier_norm_le_one`.

## References

* D. L. Donoho and M. Gasko, *Breakdown properties of location estimates based on halfspace depth
  and projected outlyingness*, Ann. Statist. 20 (1992), no. 4, 1803–1827,
  doi:10.1214/aos/1176348890.
* Y. Zuo and R. J. Serfling, *General notions of statistical depth function*, Ann. Statist. 28
  (2000), no. 2, 461–482, doi:10.1214/aos/1016218226.
* R. Rado, *A theorem on general measure*, J. London Math. Soc. s1-21 (1946), no. 4, 291–300,
  doi:10.1112/jlms/s1-21.4.291.
-/

open MeasureTheory Filter Topology
open scoped InnerProductSpace ENNReal NNReal

namespace PaperLib.MeasureTheory.Measure

public section

/-! ### Private Geometric and Measure-Theoretic Helpers -/

private theorem closedHalfspace_isClosed {ι : Type*} [Fintype ι]
    (u x : EuclideanSpace ℝ ι) :
    IsClosed {y : EuclideanSpace ℝ ι | 0 ≤ ⟪u, y - x⟫_ℝ} := by
  have hcont : Continuous fun y : EuclideanSpace ℝ ι ↦ ⟪u, y - x⟫_ℝ :=
    continuous_const.inner (continuous_id.sub continuous_const)
  exact isClosed_le continuous_const hcont

private theorem closedHalfspace_measurableSet {ι : Type*} [Fintype ι]
    (u x : EuclideanSpace ℝ ι) :
    MeasurableSet {y : EuclideanSpace ℝ ι | 0 ≤ ⟪u, y - x⟫_ℝ} :=
  (closedHalfspace_isClosed u x).measurableSet

private theorem nonzero_exists_of_nonempty {ι : Type*} [Finite ι] [Nonempty ι] :
    ∃ u : EuclideanSpace ℝ ι, u ≠ 0 := by
  classical
  have := Fintype.ofFinite ι
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  refine ⟨EuclideanSpace.single i₀ (1 : ℝ), ?_⟩
  intro h0
  have h1 : (EuclideanSpace.single i₀ (1 : ℝ)) i₀ = 1 := by simp
  rw [h0] at h1
  simp at h1

private theorem le_halfspaceDepth_iff {ι : Type*} [Fintype ι] [Nonempty ι]
    {μ : Measure (EuclideanSpace ℝ ι)} {x : EuclideanSpace ℝ ι} {τ : ℝ} :
    τ ≤ μ.halfspaceDepth x ↔
      ∀ u : EuclideanSpace ℝ ι, u ≠ 0 → τ ≤ μ.real {y | 0 ≤ ⟪u, y - x⟫_ℝ} := by
  constructor
  · intro hτ u hu
    exact hτ.trans (μ.halfspaceDepth_le_measureReal_halfspace x hu)
  · intro h
    rw [μ.halfspaceDepth_eq_sInf_sphere x]
    obtain ⟨u₀, hu₀⟩ := nonzero_exists_of_nonempty (ι := ι)
    have hnorm : 0 < ‖u₀‖ := norm_pos_iff.mpr hu₀
    let v₀ : Metric.sphere (0 : EuclideanSpace ℝ ι) 1 :=
      ⟨‖u₀‖⁻¹ • u₀, by simp [norm_smul, inv_mul_cancel₀ hnorm.ne']⟩
    refine le_csInf ⟨_, ⟨v₀, Set.mem_univ v₀, rfl⟩⟩ ?_
    rintro _ ⟨u, -, rfl⟩
    have hu : (u : EuclideanSpace ℝ ι) ≠ 0 := by
      intro h0
      have h1 : ‖(u : EuclideanSpace ℝ ι)‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
      rw [h0, norm_zero] at h1
      norm_num at h1
    exact h u hu

private theorem halfspaceDepth_le_one_of_isProbabilityMeasure {ι : Type*} [Fintype ι]
    (μ : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure μ]
    (x : EuclideanSpace ℝ ι) :
    μ.halfspaceDepth x ≤ 1 := by
  by_cases hne : Nonempty ι
  · exact μ.halfspaceDepth_le_one x
  · have : IsEmpty ι := not_nonempty_iff.mp hne
    have hno : ∀ u : EuclideanSpace ℝ ι, u = 0 := fun u ↦ Subsingleton.elim u 0
    have hempty : {H : Set (EuclideanSpace ℝ ι) | Measure.IsClosedHalfspace H ∧ x ∈ H} = ∅ := by
      ext H
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro hH
      rw [Measure.isClosedHalfspace_iff] at hH
      rcases hH with ⟨u, hu, -⟩
      exact absurd (hno u) hu
    rw [Measure.halfspaceDepth_def, hempty]
    simp

private theorem mixture_measureReal_apply {α : Type*} [MeasurableSpace α]
    (P Q : Measure α) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (s : Set α) :
    (ENNReal.ofReal (1 - ε) • P + ENNReal.ofReal ε • Q).real s =
      (1 - ε) * P.real s + ε * Q.real s := by
  have h1 : (ENNReal.ofReal (1 - ε) • P) s ≠ ⊤ := by
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top P s)
  have h2 : (ENNReal.ofReal ε • Q) s ≠ ⊤ := by
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top Q s)
  rw [measureReal_add_apply h1 h2]
  simp only [measureReal_def, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hε1), ENNReal.toReal_ofReal hε0]

/-! ### 1. Halfspace & Central Symmetry (General Zuo–Serfling P2) -/

/-- **Halfspace (angular) symmetry** of `μ` about `m` (Zuo–Serfling 2000): every closed halfspace
bounded by a hyperplane through `m` carries mass at least `1 / 2`. -/
def IsHalfspaceSymmetric {ι : Type*} [Fintype ι]
    (μ : Measure (EuclideanSpace ℝ ι)) (m : EuclideanSpace ℝ ι) : Prop :=
  ∀ u : EuclideanSpace ℝ ι, u ≠ 0 → (1 / 2 : ℝ) ≤ μ.real {y | 0 ≤ ⟪u, y - m⟫_ℝ}

/-- Equivalence characterization for `IsHalfspaceSymmetric`. -/
theorem isHalfspaceSymmetric_iff {ι : Type*} [Fintype ι]
    {μ : Measure (EuclideanSpace ℝ ι)} {m : EuclideanSpace ℝ ι} :
    IsHalfspaceSymmetric μ m ↔
      ∀ u : EuclideanSpace ℝ ι, u ≠ 0 → (1 / 2 : ℝ) ≤ μ.real {y | 0 ≤ ⟪u, y - m⟫_ℝ} :=
  Iff.rfl

/-- Every closed halfspace through a center of halfspace symmetry has measure at least `1 / 2`. -/
theorem IsHalfspaceSymmetric.half_le_measureReal_halfspace {ι : Type*} [Fintype ι]
    {μ : Measure (EuclideanSpace ℝ ι)} {m : EuclideanSpace ℝ ι}
    (hμ : IsHalfspaceSymmetric μ m) {u : EuclideanSpace ℝ ι} (hu : u ≠ 0) :
    (1 / 2 : ℝ) ≤ μ.real {y | 0 ≤ ⟪u, y - m⟫_ℝ} :=
  hμ u hu

/-- **Central (reflection) symmetry** of `μ` about `m`: `μ` is invariant under point reflection
`y ↦ 2 • m - y`. -/
def IsCentrallySymmetric {ι : Type*}
    (μ : Measure (EuclideanSpace ℝ ι)) (m : EuclideanSpace ℝ ι) : Prop :=
  μ.map (fun y ↦ (2 : ℝ) • m - y) = μ

/-- Equivalence characterization for `IsCentrallySymmetric`. -/
theorem isCentrallySymmetric_iff {ι : Type*}
    {μ : Measure (EuclideanSpace ℝ ι)} {m : EuclideanSpace ℝ ι} :
    IsCentrallySymmetric μ m ↔ μ.map (fun y ↦ (2 : ℝ) • m - y) = μ :=
  Iff.rfl

/-- A centrally symmetric measure is invariant under point reflection `y ↦ 2 • m - y`. -/
theorem IsCentrallySymmetric.map_reflect {ι : Type*}
    {μ : Measure (EuclideanSpace ℝ ι)} {m : EuclideanSpace ℝ ι}
    (hμ : IsCentrallySymmetric μ m) :
    μ.map (fun y ↦ (2 : ℝ) • m - y) = μ :=
  hμ

/-- Every centrally symmetric probability measure (including discrete and atomic measures) is
halfspace symmetric about its center of symmetry. -/
theorem IsCentrallySymmetric.isHalfspaceSymmetric {ι : Type*} [Fintype ι]
    {μ : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure μ]
    {m : EuclideanSpace ℝ ι} (hμ : IsCentrallySymmetric μ m) :
    IsHalfspaceSymmetric μ m := by
  rw [isHalfspaceSymmetric_iff]
  intro u _hu
  let f : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι := fun y ↦ (2 : ℝ) • m - y
  have hf_meas : Measurable f := (continuous_const.sub continuous_id).measurable
  let Hpos : Set (EuclideanSpace ℝ ι) := {y | 0 ≤ ⟪u, y - m⟫_ℝ}
  let Hneg : Set (EuclideanSpace ℝ ι) := {y | 0 ≤ ⟪-u, y - m⟫_ℝ}
  have hHpos_meas : MeasurableSet Hpos := closedHalfspace_measurableSet u m
  have hpre : f ⁻¹' Hpos = Hneg := by
    ext y
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Hpos, Hneg, f]
    have hsub : (2 : ℝ) • m - y - m = -(y - m) := by
      rw [two_smul]
      abel
    rw [hsub, inner_neg_right, inner_neg_left]
  have heq : μ.real Hpos = μ.real Hneg := by
    calc
      μ.real Hpos = (μ.map f).real Hpos := by rw [hμ.map_reflect]
      _ = μ.real (f ⁻¹' Hpos) := map_measureReal_apply hf_meas hHpos_meas
      _ = μ.real Hneg := by rw [hpre]
  have hcov : (Set.univ : Set (EuclideanSpace ℝ ι)) ⊆ Hpos ∪ Hneg := by
    intro y _
    rcases le_total 0 ⟪u, y - m⟫_ℝ with h | h
    · exact Or.inl h
    · exact Or.inr (by simpa [Hneg, inner_neg_left] using h)
  have h1 : (1 : ℝ) ≤ μ.real Hpos + μ.real Hneg := by
    calc
      (1 : ℝ) = μ.real Set.univ := probReal_univ.symm
      _ ≤ μ.real (Hpos ∪ Hneg) := measureReal_mono hcov
      _ ≤ μ.real Hpos + μ.real Hneg := measureReal_union_le Hpos Hneg
  linarith

/-- At a center of halfspace symmetry on a nonempty Euclidean space, halfspace depth is at least
`1 / 2`. -/
theorem IsHalfspaceSymmetric.half_le_halfspaceDepth {ι : Type*} [Fintype ι] [Nonempty ι]
    {μ : Measure (EuclideanSpace ℝ ι)} {m : EuclideanSpace ℝ ι}
    (hμ : IsHalfspaceSymmetric μ m) :
    (1 / 2 : ℝ) ≤ μ.halfspaceDepth m :=
  le_halfspaceDepth_iff.mpr (isHalfspaceSymmetric_iff.mp hμ)

/-- **(Zuo–Serfling P2) Maximality at a center of halfspace symmetry**: for every probability
measure `μ` (without any hyperplane atomlessness assumption), any center of halfspace symmetry `m`
maximizes `μ.halfspaceDepth` globally on `EuclideanSpace ℝ ι`. -/
theorem IsHalfspaceSymmetric.isMaxOn_halfspaceDepth {ι : Type*} [Fintype ι] [Nonempty ι]
    {μ : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure μ]
    {m : EuclideanSpace ℝ ι} (hμ : IsHalfspaceSymmetric μ m) :
    IsMaxOn μ.halfspaceDepth Set.univ m := by
  refine isMaxOn_iff.mpr fun x _ ↦ ?_
  by_cases hxm : x = m
  · rw [hxm]
  · let u : EuclideanSpace ℝ ι := x - m
    have hu : u ≠ 0 := sub_ne_zero.mpr hxm
    let A : Set (EuclideanSpace ℝ ι) := {y | 0 ≤ ⟪u, y - x⟫_ℝ}
    let B : Set (EuclideanSpace ℝ ι) := {y | 0 ≤ ⟪-u, y - m⟫_ℝ}
    have hdisj : Disjoint A B := by
      rw [Set.disjoint_left]
      intro y hyA hyB
      simp only [Set.mem_ofPred_eq, A, B, inner_neg_left, Left.nonneg_neg_iff] at hyA hyB
      have hdecomp : y - x = (y - m) - u := by
        dsimp only [u]
        abel
      rw [hdecomp, inner_sub_right] at hyA
      have huu : 0 < ⟪u, u⟫_ℝ := real_inner_self_pos.mpr hu
      linarith
    have hB_meas : MeasurableSet B := closedHalfspace_measurableSet (-u) m
    have hsum : μ.real A + μ.real B ≤ 1 := by
      calc
        μ.real A + μ.real B = μ.real (A ∪ B) :=
          (measureReal_union hdisj hB_meas).symm
        _ ≤ μ.real Set.univ := measureReal_mono (Set.subset_univ _)
        _ = 1 := probReal_univ
    have hB : (1 / 2 : ℝ) ≤ μ.real B :=
      hμ.half_le_measureReal_halfspace (neg_ne_zero.mpr hu)
    have hAx : μ.halfspaceDepth x ≤ μ.real A :=
      μ.halfspaceDepth_le_measureReal_halfspace x hu
    have hm : (1 / 2 : ℝ) ≤ μ.halfspaceDepth m := hμ.half_le_halfspaceDepth
    linarith

/-- At a center of central symmetry on a nonempty Euclidean space, halfspace depth is at least
`1 / 2`. -/
theorem IsCentrallySymmetric.half_le_halfspaceDepth {ι : Type*} [Fintype ι] [Nonempty ι]
    {μ : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure μ]
    {m : EuclideanSpace ℝ ι} (hμ : IsCentrallySymmetric μ m) :
    (1 / 2 : ℝ) ≤ μ.halfspaceDepth m :=
  hμ.isHalfspaceSymmetric.half_le_halfspaceDepth

/-- Every center of central symmetry maximizes `μ.halfspaceDepth` globally for any probability
measure `μ` (including discrete and atomic laws). -/
theorem IsCentrallySymmetric.isMaxOn_halfspaceDepth {ι : Type*} [Fintype ι] [Nonempty ι]
    {μ : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure μ]
    {m : EuclideanSpace ℝ ι} (hμ : IsCentrallySymmetric μ m) :
    IsMaxOn μ.halfspaceDepth Set.univ m :=
  hμ.isHalfspaceSymmetric.isMaxOn_halfspaceDepth

/-! ### 2. Boundedness & Compactness of Positive-Level Central Regions -/

/-- Every positive-level halfspace central region of a probability measure is bounded. -/
theorem isBounded_halfspaceCentralRegion {ι : Type*} [Fintype ι]
    (μ : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure μ]
    {τ : ℝ} (hτ : 0 < τ) :
    Bornology.IsBounded (μ.halfspaceCentralRegion τ) := by
  have hcob : Bornology.IsCobounded {x : EuclideanSpace ℝ ι | μ.halfspaceDepth x < τ} :=
    μ.tendsto_halfspaceDepth_cobounded.eventually (Iio_mem_nhds hτ)
  rw [← Bornology.isBounded_compl_iff] at hcob
  refine hcob.subset fun x hx hlt ↦
    not_lt_of_ge (Measure.mem_halfspaceCentralRegion_iff.mp hx) hlt

/-- Every positive-level halfspace central region of a probability measure is compact. -/
theorem isCompact_halfspaceCentralRegion {ι : Type*} [Fintype ι] [Nonempty ι]
    (μ : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure μ]
    {τ : ℝ} (hτ : 0 < τ) :
    IsCompact (μ.halfspaceCentralRegion τ) :=
  Metric.isCompact_of_isClosed_isBounded
    (μ.isClosed_halfspaceCentralRegion τ) (isBounded_halfspaceCentralRegion μ hτ)

/-! ### 3. Maximum Halfspace Depth, Tukey Medians & Empirical Rado Centerpoint -/

/-- The maximum Tukey halfspace depth attained by a measure `μ`. -/
noncomputable def maxHalfspaceDepth {ι : Type*} [Fintype ι]
    (μ : Measure (EuclideanSpace ℝ ι)) : ℝ :=
  sSup (Set.range μ.halfspaceDepth)

/-- Definitional equation for `maxHalfspaceDepth`. -/
theorem maxHalfspaceDepth_def {ι : Type*} [Fintype ι]
    (μ : Measure (EuclideanSpace ℝ ι)) :
    maxHalfspaceDepth μ = sSup (Set.range μ.halfspaceDepth) := by
  rfl

/-- Every point has halfspace depth at most `maxHalfspaceDepth μ`. -/
theorem halfspaceDepth_le_maxHalfspaceDepth {ι : Type*} [Fintype ι]
    (μ : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure μ]
    (x : EuclideanSpace ℝ ι) :
    μ.halfspaceDepth x ≤ maxHalfspaceDepth μ := by
  rw [maxHalfspaceDepth_def]
  have hbdd : BddAbove (Set.range μ.halfspaceDepth) :=
    ⟨1, by rintro _ ⟨y, rfl⟩; exact halfspaceDepth_le_one_of_isProbabilityMeasure μ y⟩
  exact le_csSup hbdd ⟨x, rfl⟩

/-- The maximum halfspace depth of a probability measure is at most `1`. -/
theorem maxHalfspaceDepth_le_one {ι : Type*} [Fintype ι]
    (μ : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure μ] :
    maxHalfspaceDepth μ ≤ 1 := by
  rw [maxHalfspaceDepth_def]
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨y, rfl⟩
  exact halfspaceDepth_le_one_of_isProbabilityMeasure μ y

/-- Predicate asserting that `θ` is a **Tukey halfspace median** (global maximizer of
`μ.halfspaceDepth`) of `μ`. -/
def IsTukeyMedian {ι : Type*} [Fintype ι]
    (μ : Measure (EuclideanSpace ℝ ι)) (θ : EuclideanSpace ℝ ι) : Prop :=
  IsMaxOn μ.halfspaceDepth Set.univ θ

/-- Equivalence between `IsTukeyMedian` and global maximality `IsMaxOn`. -/
theorem isTukeyMedian_iff_isMaxOn {ι : Type*} [Fintype ι]
    {μ : Measure (EuclideanSpace ℝ ι)} {θ : EuclideanSpace ℝ ι} :
    IsTukeyMedian μ θ ↔ IsMaxOn μ.halfspaceDepth Set.univ θ :=
  Iff.rfl

/-- Every Tukey median is a global maximizer of `μ.halfspaceDepth`. -/
theorem IsTukeyMedian.isMaxOn {ι : Type*} [Fintype ι]
    {μ : Measure (EuclideanSpace ℝ ι)} {θ : EuclideanSpace ℝ ι}
    (hθ : IsTukeyMedian μ θ) :
    IsMaxOn μ.halfspaceDepth Set.univ θ :=
  hθ

/-- Equivalence characterization for `IsTukeyMedian`. -/
theorem isTukeyMedian_iff {ι : Type*} [Fintype ι]
    {μ : Measure (EuclideanSpace ℝ ι)} {θ : EuclideanSpace ℝ ι} :
    IsTukeyMedian μ θ ↔ ∀ x : EuclideanSpace ℝ ι, μ.halfspaceDepth x ≤ μ.halfspaceDepth θ := by
  rw [isTukeyMedian_iff_isMaxOn]
  simp [isMaxOn_iff]

/-- Every point has halfspace depth at most that of any Tukey median. -/
theorem IsTukeyMedian.halfspaceDepth_le {ι : Type*} [Fintype ι]
    {μ : Measure (EuclideanSpace ℝ ι)} {θ : EuclideanSpace ℝ ι}
    (hθ : IsTukeyMedian μ θ) (x : EuclideanSpace ℝ ι) :
    μ.halfspaceDepth x ≤ μ.halfspaceDepth θ :=
  isTukeyMedian_iff.mp hθ x

/-- Every Tukey median achieves depth equal to `maxHalfspaceDepth μ`. -/
theorem IsTukeyMedian.halfspaceDepth_eq_maxHalfspaceDepth {ι : Type*} [Fintype ι]
    {μ : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure μ]
    {θ : EuclideanSpace ℝ ι} (hθ : IsTukeyMedian μ θ) :
    μ.halfspaceDepth θ = maxHalfspaceDepth μ := by
  apply le_antisymm
  · exact halfspaceDepth_le_maxHalfspaceDepth μ θ
  · rw [maxHalfspaceDepth_def]
    refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨x, rfl⟩
    exact hθ.halfspaceDepth_le x

private theorem inv_card_add_one_le_maxHalfspaceDepth {ι : Type*} [Fintype ι] [Nonempty ι]
    (μ : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure μ] :
    (1 : ℝ) / ((Fintype.card ι : ℝ) + 1) ≤ maxHalfspaceDepth μ := by
  obtain ⟨θ, hθ⟩ := μ.exists_halfspaceDepth_ge_inv_card_add_one
  exact hθ.trans (halfspaceDepth_le_maxHalfspaceDepth μ θ)

/-- Exact empirical halfspace frequency for a finite point cloud `X : κ → EuclideanSpace ℝ ι`. -/
theorem empiricalMeasureOfFintype_measureReal_halfspace {ι κ : Type*} [Fintype ι]
    [Fintype κ] [Nonempty κ] (X : κ → EuclideanSpace ℝ ι)
    (u x : EuclideanSpace ℝ ι) :
    (TauCeti.Probability.empiricalMeasureOfFintype X : Measure (EuclideanSpace ℝ ι)).real
        {y | 0 ≤ ⟪u, y - x⟫_ℝ} =
      ((Finset.univ.filter fun i : κ ↦ 0 ≤ ⟪u, X i - x⟫_ℝ).card : ℝ) /
        (Fintype.card κ : ℝ) := by
  let s : Set (EuclideanSpace ℝ ι) := {y | 0 ≤ ⟪u, y - x⟫_ℝ}
  have hs : MeasurableSet s := closedHalfspace_measurableSet u x
  rw [measureReal_def, TauCeti.Probability.empiricalMeasureOfFintype_apply hs]
  have hsum_eq :
      ∑ i : κ, s.indicator (1 : EuclideanSpace ℝ ι → ℝ≥0∞) (X i) =
        ((Finset.univ.filter fun i : κ ↦ 0 ≤ ⟪u, X i - x⟫_ℝ).card : ℝ≥0∞) := by
    classical
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : 0 ≤ ⟪u, X i - x⟫_ℝ
    · simp [s, hi]
    · simp [s, hi]
  rw [hsum_eq, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    ENNReal.toReal_natCast, div_eq_inv_mul]

/-- **Finite-sample empirical Rado centerpoint theorem**: for any nonempty finite point cloud
`X : Fin n → EuclideanSpace ℝ ι` (`0 < n`) in a nonempty Euclidean space, there exists a
centerpoint `θ` such that every closed halfspace through `θ` contains at least
`n / (Fintype.card ι + 1)` sample points. -/
theorem radoCenterpoint_empirical_halfspaceCount_ge {ι : Type*} [Fintype ι] [Nonempty ι]
    {n : ℕ} (hn : 0 < n) (X : Fin n → EuclideanSpace ℝ ι) :
    ∃ θ : EuclideanSpace ℝ ι, ∀ u : EuclideanSpace ℝ ι, u ≠ 0 →
      (n : ℝ) / ((Fintype.card ι : ℝ) + 1) ≤
        ((Finset.univ.filter fun i : Fin n ↦ 0 ≤ ⟪u, X i - θ⟫_ℝ).card : ℝ) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let P : Measure (EuclideanSpace ℝ ι) := TauCeti.Probability.empiricalMeasureOfFintype X
  obtain ⟨θ, hθ⟩ := P.exists_halfspaceDepth_ge_inv_card_add_one
  refine ⟨θ, fun u hu ↦ ?_⟩
  have hmass : (1 : ℝ) / ((Fintype.card ι : ℝ) + 1) ≤ P.real {y | 0 ≤ ⟪u, y - θ⟫_ℝ} :=
    hθ.trans (P.halfspaceDepth_le_measureReal_halfspace θ hu)
  rw [empiricalMeasureOfFintype_measureReal_halfspace, Fintype.card_fin] at hmass
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hmul := mul_le_mul_of_nonneg_left hmass hn_pos.le
  rw [mul_div_cancel₀ _ hn_pos.ne', mul_one_div] at hmul
  exact hmul

/-! ### 4. Donoho–Gasko (1992) Mixture & Finite-Sample Addition Breakdown Bounds -/

/-- Any convex mixture `ENNReal.ofReal (1 - ε) • P + ENNReal.ofReal ε • Q` (`0 ≤ ε ≤ 1`) of two
probability measures is a probability measure. -/
theorem isProbabilityMeasure_mixture {α : Type*} [MeasurableSpace α]
    (P Q : Measure α) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    IsProbabilityMeasure (ENNReal.ofReal (1 - ε) • P + ENNReal.ofReal ε • Q) := by
  refine ⟨?_⟩
  simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    measure_univ, mul_one]
  rw [← ENNReal.ofReal_add (sub_nonneg.mpr hε1) hε0]
  norm_num

/-- **Lower perturbation bound** for Tukey halfspace depth under `ε`-contamination:
`(1 - ε) * P.halfspaceDepth x ≤ ((1 - ε) P + ε Q).halfspaceDepth x`. -/
theorem halfspaceDepth_mixture_ge {ι : Type*} [Fintype ι] [Nonempty ι]
    (P Q : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (x : EuclideanSpace ℝ ι) :
    (1 - ε) * P.halfspaceDepth x ≤
      (ENNReal.ofReal (1 - ε) • P + ENNReal.ofReal ε • Q).halfspaceDepth x := by
  rw [le_halfspaceDepth_iff]
  intro u hu
  rw [mixture_measureReal_apply P Q hε0 hε1]
  have hP : P.halfspaceDepth x ≤ P.real {y | 0 ≤ ⟪u, y - x⟫_ℝ} :=
    P.halfspaceDepth_le_measureReal_halfspace x hu
  have h1 : (1 - ε) * P.halfspaceDepth x ≤ (1 - ε) * P.real {y | 0 ≤ ⟪u, y - x⟫_ℝ} :=
    mul_le_mul_of_nonneg_left hP (sub_nonneg.mpr hε1)
  have hQ : 0 ≤ ε * Q.real {y | 0 ≤ ⟪u, y - x⟫_ℝ} := mul_nonneg hε0 measureReal_nonneg
  linarith

/-- **Upper perturbation bound** for Tukey halfspace depth under `ε`-contamination:
`((1 - ε) P + ε Q).halfspaceDepth x ≤ (1 - ε) * P.halfspaceDepth x + ε`. -/
theorem halfspaceDepth_mixture_le {ι : Type*} [Fintype ι] [Nonempty ι]
    (P Q : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) (x : EuclideanSpace ℝ ι) :
    (ENNReal.ofReal (1 - ε) • P + ENNReal.ofReal ε • Q).halfspaceDepth x ≤
      (1 - ε) * P.halfspaceDepth x + ε := by
  have h1ε : 0 < 1 - ε := sub_pos.mpr hε1
  set Pε : Measure (EuclideanSpace ℝ ι) :=
    ENNReal.ofReal (1 - ε) • P + ENNReal.ofReal ε • Q
  suffices hdiv : (Pε.halfspaceDepth x - ε) / (1 - ε) ≤ P.halfspaceDepth x by
    have hmul := mul_le_mul_of_nonneg_left hdiv h1ε.le
    rw [mul_div_cancel₀ _ h1ε.ne'] at hmul
    linarith
  rw [le_halfspaceDepth_iff]
  intro u hu
  rw [div_le_iff₀ h1ε]
  have hle : Pε.halfspaceDepth x ≤ Pε.real {y | 0 ≤ ⟪u, y - x⟫_ℝ} :=
    Pε.halfspaceDepth_le_measureReal_halfspace x hu
  rw [mixture_measureReal_apply P Q hε0 hε1.le] at hle
  have hQ1 : Q.real {y | 0 ≤ ⟪u, y - x⟫_ℝ} ≤ 1 :=
    (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
  have hQε : ε * Q.real {y | 0 ≤ ⟪u, y - x⟫_ℝ} ≤ ε := by
    simpa using mul_le_mul_of_nonneg_left hQ1 hε0
  linarith

/-- **Donoho–Gasko (1992) Mixture Contamination Breakdown Lower Bound**:
let `α* = maxHalfspaceDepth P`. For any contamination fraction `0 ≤ ε < α* / (1 + α*)` (in
particular `ε < 1`) and any contaminating probability measure `Q`, every Tukey median `θ_ε` of the
mixture `P_ε = (1 - ε) P + ε Q` lies in the positive-level central region
`P.halfspaceCentralRegion (α* - ε / (1 - ε))`, which is compact and independent of `Q`. -/
theorem donohoGasko_mixture_tukeyMedian_mem_compactRegion {ι : Type*} [Fintype ι] [Nonempty ι]
    (P Q : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε_lt : ε < maxHalfspaceDepth P / (1 + maxHalfspaceDepth P))
    {θ_ε : EuclideanSpace ℝ ι}
    (hθ : IsTukeyMedian (ENNReal.ofReal (1 - ε) • P + ENNReal.ofReal ε • Q) θ_ε) :
    0 < maxHalfspaceDepth P - ε / (1 - ε) ∧
      θ_ε ∈ P.halfspaceCentralRegion (maxHalfspaceDepth P - ε / (1 - ε)) ∧
      IsCompact (P.halfspaceCentralRegion (maxHalfspaceDepth P - ε / (1 - ε))) := by
  set α := maxHalfspaceDepth P
  have hα_pos : 0 < α := by
    have hrado := inv_card_add_one_le_maxHalfspaceDepth P
    have hpos : (0 : ℝ) < 1 / ((Fintype.card ι : ℝ) + 1) := by positivity
    exact hpos.trans_le hrado
  have h1α_pos : 0 < 1 + α := by linarith
  have hε_mul : ε * (1 + α) < α := (lt_div_iff₀ h1α_pos).mp hε_lt
  have hε1 : ε < 1 := by
    have hdiv1 : α / (1 + α) < 1 := (div_lt_one h1α_pos).mpr (by linarith)
    exact hε_lt.trans hdiv1
  have h1ε_pos : 0 < 1 - ε := sub_pos.mpr hε1
  have hτ_pos : 0 < α - ε / (1 - ε) := by
    rw [sub_pos, div_lt_iff₀ h1ε_pos]
    nlinarith
  obtain ⟨θ₀, hθ₀⟩ := P.exists_isMaxOn_halfspaceDepth
  have hθ₀_med : IsTukeyMedian P θ₀ := hθ₀
  have hθ₀_eq : P.halfspaceDepth θ₀ = α := hθ₀_med.halfspaceDepth_eq_maxHalfspaceDepth
  set Pε : Measure (EuclideanSpace ℝ ι) :=
    ENNReal.ofReal (1 - ε) • P + ENNReal.ofReal ε • Q
  have hlow : (1 - ε) * α ≤ Pε.halfspaceDepth θ₀ := by
    rw [← hθ₀_eq]
    exact halfspaceDepth_mixture_ge P Q hε0 hε1.le θ₀
  have hmax : Pε.halfspaceDepth θ₀ ≤ Pε.halfspaceDepth θ_ε :=
    hθ.halfspaceDepth_le θ₀
  have hup : Pε.halfspaceDepth θ_ε ≤ (1 - ε) * P.halfspaceDepth θ_ε + ε :=
    halfspaceDepth_mixture_le P Q hε0 hε1 θ_ε
  have hdepth : α - ε / (1 - ε) ≤ P.halfspaceDepth θ_ε := by
    have hdiv : ((1 - ε) * α - ε) / (1 - ε) ≤ P.halfspaceDepth θ_ε :=
      (div_le_iff₀ h1ε_pos).mpr (by linarith)
    have hrew : ((1 - ε) * α - ε) / (1 - ε) = α - ε / (1 - ε) := by
      field_simp [h1ε_pos.ne']
    linarith
  exact ⟨hτ_pos, Measure.mem_halfspaceCentralRegion_iff.mpr hdepth,
    isCompact_halfspaceCentralRegion P hτ_pos⟩

/-- **Universal Donoho–Gasko `1 / (d + 2)` mixture breakdown lower bound**: for every probability
measure `P` on `EuclideanSpace ℝ ι`, whenever `0 ≤ ε < 1 / (Fintype.card ι + 2)` and `Q` is any
contaminating probability measure, every Tukey median of `(1 - ε) P + ε Q` remains inside the
compact region `P.halfspaceCentralRegion (1 / (Fintype.card ι + 1) - ε / (1 - ε))` (independent of
`Q`). -/
theorem donohoGasko_mixture_tukeyMedian_universal_breakdown {ι : Type*} [Fintype ι] [Nonempty ι]
    (P Q : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε_lt : ε < (1 : ℝ) / ((Fintype.card ι : ℝ) + 2))
    {θ_ε : EuclideanSpace ℝ ι}
    (hθ : IsTukeyMedian (ENNReal.ofReal (1 - ε) • P + ENNReal.ofReal ε • Q) θ_ε) :
    0 < (1 : ℝ) / ((Fintype.card ι : ℝ) + 1) - ε / (1 - ε) ∧
      θ_ε ∈ P.halfspaceCentralRegion ((1 : ℝ) / ((Fintype.card ι : ℝ) + 1) - ε / (1 - ε)) ∧
      IsCompact
        (P.halfspaceCentralRegion ((1 : ℝ) / ((Fintype.card ι : ℝ) + 1) - ε / (1 - ε))) := by
  set d : ℝ := (Fintype.card ι : ℝ)
  have hd : 0 ≤ d := Nat.cast_nonneg _
  have hrado : (1 : ℝ) / (d + 1) ≤ maxHalfspaceDepth P :=
    inv_card_add_one_le_maxHalfspaceDepth P
  have hfrac : (1 : ℝ) / (d + 2) ≤ maxHalfspaceDepth P / (1 + maxHalfspaceDepth P) := by
    have h1 : 0 < d + 2 := by linarith
    have h2 : 0 < 1 + maxHalfspaceDepth P := by
      have : (0 : ℝ) < 1 / (d + 1) := by positivity
      linarith
    rw [div_le_div_iff₀ h1 h2]
    have hmul : (1 : ℝ) ≤ (d + 1) * maxHalfspaceDepth P := by
      have hd1 : 0 < d + 1 := by linarith
      simpa [mul_comm] using (div_le_iff₀ hd1).mp hrado
    linarith
  have hmain := donohoGasko_mixture_tukeyMedian_mem_compactRegion P Q hε0 (hε_lt.trans_le hfrac) hθ
  have hε1 : ε < 1 := by
    have : (1 : ℝ) / (d + 2) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    exact hε_lt.trans this
  have h1ε : 0 < 1 - ε := sub_pos.mpr hε1
  have hτ_pos : 0 < (1 : ℝ) / (d + 1) - ε / (1 - ε) := by
    rw [sub_pos, div_lt_iff₀ h1ε]
    have hmul : ε * (d + 2) < 1 := (lt_div_iff₀ (by linarith : 0 < d + 2)).mp hε_lt
    have hd1 : 0 < d + 1 := by linarith
    have hrew : (1 : ℝ) / (d + 1) * (1 - ε) = (1 - ε) / (d + 1) := by ring
    rw [hrew, lt_div_iff₀ hd1]
    nlinarith
  have hsub : P.halfspaceCentralRegion (maxHalfspaceDepth P - ε / (1 - ε)) ⊆
      P.halfspaceCentralRegion ((1 : ℝ) / (d + 1) - ε / (1 - ε)) :=
    P.halfspaceCentralRegion_antitone (by linarith)
  exact ⟨hτ_pos, hsub hmain.2.1, isCompact_halfspaceCentralRegion P hτ_pos⟩

/-- **Donoho–Gasko dimension-free `1 / 3` breakdown lower bound for halfspace-symmetric laws**:
if `P` is halfspace symmetric about `m` (in particular if `P` is centrally symmetric), then for
every contamination fraction `0 ≤ ε < 1 / 3` and every contaminating probability measure `Q`,
every Tukey median of `(1 - ε) P + ε Q` remains inside the compact region
`P.halfspaceCentralRegion (1 / 2 - ε / (1 - ε))` (independent of `Q` and dimension). -/
theorem donohoGasko_mixture_tukeyMedian_symmetric_breakdown {ι : Type*} [Fintype ι] [Nonempty ι]
    (P Q : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {m : EuclideanSpace ℝ ι} (hP : IsHalfspaceSymmetric P m)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε_lt : ε < 1 / 3)
    {θ_ε : EuclideanSpace ℝ ι}
    (hθ : IsTukeyMedian (ENNReal.ofReal (1 - ε) • P + ENNReal.ofReal ε • Q) θ_ε) :
    0 < (1 / 2 : ℝ) - ε / (1 - ε) ∧
      θ_ε ∈ P.halfspaceCentralRegion ((1 / 2 : ℝ) - ε / (1 - ε)) ∧
      IsCompact (P.halfspaceCentralRegion ((1 / 2 : ℝ) - ε / (1 - ε))) := by
  have hhalf : (1 / 2 : ℝ) ≤ maxHalfspaceDepth P :=
    hP.half_le_halfspaceDepth.trans (halfspaceDepth_le_maxHalfspaceDepth P m)
  have hfrac : (1 / 3 : ℝ) ≤ maxHalfspaceDepth P / (1 + maxHalfspaceDepth P) := by
    have h2 : 0 < 1 + maxHalfspaceDepth P := by linarith
    rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 3) h2]
    linarith
  have hmain := donohoGasko_mixture_tukeyMedian_mem_compactRegion P Q hε0 (hε_lt.trans_le hfrac) hθ
  have h1ε : 0 < 1 - ε := by linarith
  have hτ_pos : 0 < (1 / 2 : ℝ) - ε / (1 - ε) := by
    rw [sub_pos, div_lt_iff₀ h1ε]
    linarith
  have hsub : P.halfspaceCentralRegion (maxHalfspaceDepth P - ε / (1 - ε)) ⊆
      P.halfspaceCentralRegion ((1 / 2 : ℝ) - ε / (1 - ε)) :=
    P.halfspaceCentralRegion_antitone (by linarith)
  exact ⟨hτ_pos, hsub hmain.2.1, isCompact_halfspaceCentralRegion P hτ_pos⟩

private theorem exists_strict_sep_vec_of_not_mem_convexHull {ι κ : Type*} [Fintype ι]
    [Finite κ] [Nonempty κ] (X : κ → EuclideanSpace ℝ ι)
    {θ : EuclideanSpace ℝ ι} (hnotmem : θ ∉ convexHull ℝ (Set.range X)) :
    ∃ u : EuclideanSpace ℝ ι, u ≠ 0 ∧ ∀ i : κ, ⟪u, X i - θ⟫_ℝ < 0 := by
  have hconv : Convex ℝ (convexHull ℝ (Set.range X)) := convex_convexHull ℝ (Set.range X)
  have hcomp : IsCompact (convexHull ℝ (Set.range X)) :=
    (Set.finite_range X).isCompact_convexHull (𝕜 := ℝ)
  have hclosed : IsClosed (convexHull ℝ (Set.range X)) := hcomp.isClosed
  obtain ⟨f, c, hfθ, hfc⟩ := geometric_hahn_banach_point_closed hconv hclosed hnotmem
  let v : EuclideanSpace ℝ ι := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι)).symm f
  have hv_apply : ∀ y : EuclideanSpace ℝ ι, ⟪v, y⟫_ℝ = f y := fun y ↦
    InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (x := y) (y := f)
  let u : EuclideanSpace ℝ ι := -v
  obtain ⟨i₀⟩ := ‹Nonempty κ›
  have hi₀_mem : X i₀ ∈ convexHull ℝ (Set.range X) :=
    subset_convexHull ℝ (Set.range X) ⟨i₀, rfl⟩
  have hu_ne : u ≠ 0 := by
    intro hu0
    have hv0 : v = 0 := neg_eq_zero.mp hu0
    have hf0 : f θ = 0 := by rw [← hv_apply θ, hv0, inner_zero_left]
    have hfi : f (X i₀) = 0 := by rw [← hv_apply (X i₀), hv0, inner_zero_left]
    have hlt : f θ < f (X i₀) := hfθ.trans (hfc (X i₀) hi₀_mem)
    linarith
  refine ⟨u, hu_ne, fun i ↦ ?_⟩
  have hi_mem : X i ∈ convexHull ℝ (Set.range X) :=
    subset_convexHull ℝ (Set.range X) ⟨i, rfl⟩
  have hlt : f θ < f (X i) := hfθ.trans (hfc (X i) hi_mem)
  have hinner : ⟪u, X i - θ⟫_ℝ = f θ - f (X i) := by
    dsimp only [u]
    rw [inner_neg_left, inner_sub_right, hv_apply (X i), hv_apply θ]
    ring
  linarith

/-- Any point with strictly positive Tukey halfspace depth with respect to a finite empirical
measure lies in the convex hull of the sample points (via geometric Hahn–Banach separation). -/
theorem mem_convexHull_of_halfspaceDepth_pos {ι κ : Type*} [Fintype ι]
    [Fintype κ] [Nonempty κ] (X : κ → EuclideanSpace ℝ ι)
    {θ : EuclideanSpace ℝ ι}
    (hpos : 0 <
      (TauCeti.Probability.empiricalMeasureOfFintype X :
        Measure (EuclideanSpace ℝ ι)).halfspaceDepth θ) :
    θ ∈ convexHull ℝ (Set.range X) := by
  by_contra hnotmem
  obtain ⟨u, hu_ne, hlt⟩ := exists_strict_sep_vec_of_not_mem_convexHull X hnotmem
  have hfilter_empty :
      (Finset.univ.filter fun i : κ ↦ 0 ≤ ⟪u, X i - θ⟫_ℝ) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro i _
    exact not_le.mpr (hlt i)
  have hzero :
      (TauCeti.Probability.empiricalMeasureOfFintype X : Measure (EuclideanSpace ℝ ι)).real
        {y | 0 ≤ ⟪u, y - θ⟫_ℝ} = 0 := by
    rw [empiricalMeasureOfFintype_measureReal_halfspace, hfilter_empty, Finset.card_empty,
      Nat.cast_zero, zero_div]
  have hle :
      (TauCeti.Probability.empiricalMeasureOfFintype X :
        Measure (EuclideanSpace ℝ ι)).halfspaceDepth θ ≤ 0 := by
    rw [← hzero]
    exact Measure.halfspaceDepth_le_measureReal_halfspace _ θ hu_ne
  linarith

private theorem empiricalMeasureOfFintype_sumElim_eq_mixture {ι : Type*}
    {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (X : Fin n → EuclideanSpace ℝ ι) (Y : Fin m → EuclideanSpace ℝ ι) :
    let : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    let : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
    let : Nonempty (Fin n ⊕ Fin m) := ⟨Sum.inl ⟨0, hn⟩⟩
    let ε : ℝ := (m : ℝ) / ((n : ℝ) + (m : ℝ))
    (TauCeti.Probability.empiricalMeasureOfFintype (Sum.elim X Y) :
        Measure (EuclideanSpace ℝ ι)) =
      ENNReal.ofReal (1 - ε) •
        (TauCeti.Probability.empiricalMeasureOfFintype X : Measure (EuclideanSpace ℝ ι)) +
      ENNReal.ofReal ε •
        (TauCeti.Probability.empiricalMeasureOfFintype Y : Measure (EuclideanSpace ℝ ι)) := by
  let : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  let : Nonempty (Fin n ⊕ Fin m) := ⟨Sum.inl ⟨0, hn⟩⟩
  dsimp only
  have hnm : (0 : ℝ) < (n : ℝ) + (m : ℝ) := by positivity
  have h1ε : 1 - (m : ℝ) / ((n : ℝ) + (m : ℝ)) = (n : ℝ) / ((n : ℝ) + (m : ℝ)) := by
    field_simp [hnm.ne']
    ring
  have hsum := congrArg (fun ν : FiniteMeasure (EuclideanSpace ℝ ι) ↦ ν.toMeasure)
    (TauCeti.Probability.empiricalFiniteMeasure_sumElim X Y)
  simp only [FiniteMeasure.toMeasure_add, FiniteMeasure.toMeasure_smul, ENNReal.smul_def,
    Fintype.card_fin] at hsum
  change (TauCeti.Probability.empiricalMeasureOfFintype (Sum.elim X Y)).toFiniteMeasure.toMeasure =
    _
  rw [TauCeti.Probability.toFiniteMeasure_empiricalMeasureOfFintype, hsum]
  have hcoe1 :
      (((n : ℝ≥0) / ((n : ℝ≥0) + (m : ℝ≥0)) : ℝ≥0) : ℝ≥0∞) =
        ENNReal.ofReal (1 - (m : ℝ) / ((n : ℝ) + (m : ℝ))) := by
    rw [h1ε, ← ENNReal.ofReal_coe_nnreal]
    congr 1
  have hcoe2 :
      (((m : ℝ≥0) / ((n : ℝ≥0) + (m : ℝ≥0)) : ℝ≥0) : ℝ≥0∞) =
        ENNReal.ofReal ((m : ℝ) / ((n : ℝ) + (m : ℝ))) := by
    rw [← ENNReal.ofReal_coe_nnreal]
    congr 1
  rw [hcoe1, hcoe2, ← TauCeti.Probability.toFiniteMeasure_empiricalMeasureOfFintype X,
    ← TauCeti.Probability.toFiniteMeasure_empiricalMeasureOfFintype Y]
  rfl

private theorem norm_le_sup'_of_mem_convexHull_range {ι : Type*} [Fintype ι]
    {n : ℕ} (hn : 0 < n) (X : Fin n → EuclideanSpace ℝ ι)
    {θ : EuclideanSpace ℝ ι} (hθ : θ ∈ convexHull ℝ (Set.range X)) :
    ‖θ‖ ≤ Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun i ↦ ‖X i‖) := by
  set R : ℝ := Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun i ↦ ‖X i‖)
  have hsub : Set.range X ⊆ Metric.closedBall (0 : EuclideanSpace ℝ ι) R := by
    rintro _ ⟨i, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    exact Finset.le_sup' (f := fun i ↦ ‖X i‖) (Finset.mem_univ i)
  have hmem : θ ∈ Metric.closedBall (0 : EuclideanSpace ℝ ι) R :=
    convexHull_min hsub (convex_closedBall (0 : EuclideanSpace ℝ ι) R) hθ
  simpa [Metric.mem_closedBall, dist_zero_right] using hmem

/-- **Donoho–Gasko (1992) Finite-Sample Addition-Contamination Breakdown Lower Bound**:
given `n ≥ 1` clean observations `X : Fin n → EuclideanSpace ℝ ι` and `m` arbitrary adversarial
outliers `Y : Fin m → EuclideanSpace ℝ ι`, let `P_clean` be the empirical measure of `X` and
`P_contam` be the empirical measure of the combined sample `Sum.elim X Y`. Whenever
`(m : ℝ) < (n : ℝ) * maxHalfspaceDepth P_clean`, every Tukey median `θ_contam` of `P_contam` lies
in `convexHull ℝ (Set.range X)` and satisfies the uniform norm bound
`‖θ_contam‖ ≤ Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun i ↦ ‖X i‖)` independent of `Y`. -/
theorem donohoGasko_finiteSample_additionBreakdown_mem_convexHull {ι : Type*} [Fintype ι]
    [Nonempty ι] {n m : ℕ} (hn : 0 < n)
    (X : Fin n → EuclideanSpace ℝ ι) (Y : Fin m → EuclideanSpace ℝ ι)
    (hmn :
      let : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
      (m : ℝ) < (n : ℝ) *
        maxHalfspaceDepth (TauCeti.Probability.empiricalMeasureOfFintype X :
          Measure (EuclideanSpace ℝ ι)))
    {θ_contam : EuclideanSpace ℝ ι}
    (hθ :
      let : Nonempty (Fin n ⊕ Fin m) := ⟨Sum.inl ⟨0, hn⟩⟩
      IsTukeyMedian (TauCeti.Probability.empiricalMeasureOfFintype (Sum.elim X Y) :
        Measure (EuclideanSpace ℝ ι)) θ_contam) :
    θ_contam ∈ convexHull ℝ (Set.range X) ∧
      ‖θ_contam‖ ≤ Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun i ↦ ‖X i‖) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have : Nonempty (Fin n ⊕ Fin m) := ⟨Sum.inl ⟨0, hn⟩⟩
  dsimp only at hmn hθ
  let Pclean : Measure (EuclideanSpace ℝ ι) := TauCeti.Probability.empiricalMeasureOfFintype X
  have hpos : 0 < Pclean.halfspaceDepth θ_contam := by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · have : IsEmpty (Fin 0) := inferInstance
      let e : Fin n ⊕ Fin 0 ≃ Fin n := Equiv.sumEmpty (Fin n) (Fin 0)
      have heq_fn : Sum.elim X Y = X ∘ e := by
        ext z
        rcases z with i | j
        · rfl
        · exact Fin.elim0 j
      have hPe :
          (TauCeti.Probability.empiricalMeasureOfFintype (Sum.elim X Y) :
            Measure (EuclideanSpace ℝ ι)) = Pclean := by
        rw [heq_fn, TauCeti.Probability.empiricalMeasureOfFintype_comp_equiv]
      rw [hPe] at hθ
      have hmax := hθ.halfspaceDepth_eq_maxHalfspaceDepth
      rw [hmax]
      have hrado := inv_card_add_one_le_maxHalfspaceDepth Pclean
      have h0 : (0 : ℝ) < 1 / ((Fintype.card ι : ℝ) + 1) := by positivity
      exact h0.trans_le hrado
    · have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
      let Qout : Measure (EuclideanSpace ℝ ι) := TauCeti.Probability.empiricalMeasureOfFintype Y
      set ε : ℝ := (m : ℝ) / ((n : ℝ) + (m : ℝ))
      have hmix := empiricalMeasureOfFintype_sumElim_eq_mixture hn hm X Y
      have hθ_mix : IsTukeyMedian (ENNReal.ofReal (1 - ε) • Pclean + ENNReal.ofReal ε • Qout)
          θ_contam := by
        simpa [Pclean, Qout, ε, hmix] using hθ
      have hε0 : 0 ≤ ε := by positivity
      have hα_pos : 0 < maxHalfspaceDepth Pclean := by
        have hrado := inv_card_add_one_le_maxHalfspaceDepth Pclean
        have h0 : (0 : ℝ) < 1 / ((Fintype.card ι : ℝ) + 1) := by positivity
        exact h0.trans_le hrado
      have hε_lt : ε < maxHalfspaceDepth Pclean / (1 + maxHalfspaceDepth Pclean) := by
        have hnm : (0 : ℝ) < (n : ℝ) + (m : ℝ) := by positivity
        have h1α : 0 < 1 + maxHalfspaceDepth Pclean := by linarith
        rw [div_lt_div_iff₀ hnm h1α]
        nlinarith
      have hdg := donohoGasko_mixture_tukeyMedian_mem_compactRegion Pclean Qout hε0 hε_lt hθ_mix
      exact hdg.1.trans_le (Measure.mem_halfspaceCentralRegion_iff.mp hdg.2.1)
  have hmem : θ_contam ∈ convexHull ℝ (Set.range X) :=
    mem_convexHull_of_halfspaceDepth_pos X hpos
  exact ⟨hmem, norm_le_sup'_of_mem_convexHull_range hn X hmem⟩

/-- **Universal finite-sample addition-contamination breakdown bound**: unconditionally for every
clean sample `X : Fin n → EuclideanSpace ℝ ι` (`0 < n`), whenever
`(m : ℝ) * ((Fintype.card ι : ℝ) + 1) < (n : ℝ)`, every Tukey median of the contaminated sample
`Sum.elim X Y` lies in `convexHull ℝ (Set.range X)` and is bounded in norm by `max_i ‖X i‖`. -/
theorem donohoGasko_finiteSample_universal_breakdown {ι : Type*} [Fintype ι] [Nonempty ι]
    {n m : ℕ} (hn : 0 < n)
    (X : Fin n → EuclideanSpace ℝ ι) (Y : Fin m → EuclideanSpace ℝ ι)
    (hmn : (m : ℝ) * ((Fintype.card ι : ℝ) + 1) < (n : ℝ))
    {θ_contam : EuclideanSpace ℝ ι}
    (hθ :
      let : Nonempty (Fin n ⊕ Fin m) := ⟨Sum.inl ⟨0, hn⟩⟩
      IsTukeyMedian (TauCeti.Probability.empiricalMeasureOfFintype (Sum.elim X Y) :
        Measure (EuclideanSpace ℝ ι)) θ_contam) :
    θ_contam ∈ convexHull ℝ (Set.range X) ∧
      ‖θ_contam‖ ≤ Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun i ↦ ‖X i‖) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  refine donohoGasko_finiteSample_additionBreakdown_mem_convexHull hn X Y ?_ hθ
  have hrado := inv_card_add_one_le_maxHalfspaceDepth
    (TauCeti.Probability.empiricalMeasureOfFintype X : Measure (EuclideanSpace ℝ ι))
  have hd1 : (0 : ℝ) < (Fintype.card ι : ℝ) + 1 := by positivity
  have hstep : (m : ℝ) < (n : ℝ) * ((1 : ℝ) / ((Fintype.card ι : ℝ) + 1)) := by
    rw [mul_one_div, lt_div_iff₀ hd1]
    exact hmn
  exact hstep.trans_le (mul_le_mul_of_nonneg_left hrado (Nat.cast_nonneg n))

/-- **Symmetric finite-sample addition-contamination breakdown bound**: if the clean empirical
measure of `X : Fin n → EuclideanSpace ℝ ι` (`0 < n`) is halfspace symmetric about some `m₀`, then
whenever `2 * m < n`, every Tukey median of `Sum.elim X Y` lies in `convexHull ℝ (Set.range X)`
and is bounded in norm by `max_i ‖X i‖`. -/
theorem donohoGasko_finiteSample_symmetric_breakdown {ι : Type*} [Fintype ι] [Nonempty ι]
    {n m : ℕ} (hn : 0 < n)
    (X : Fin n → EuclideanSpace ℝ ι) (Y : Fin m → EuclideanSpace ℝ ι)
    {m₀ : EuclideanSpace ℝ ι}
    (hsym :
      let : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
      IsHalfspaceSymmetric (TauCeti.Probability.empiricalMeasureOfFintype X :
        Measure (EuclideanSpace ℝ ι)) m₀)
    (hmn : 2 * m < n)
    {θ_contam : EuclideanSpace ℝ ι}
    (hθ :
      let : Nonempty (Fin n ⊕ Fin m) := ⟨Sum.inl ⟨0, hn⟩⟩
      IsTukeyMedian (TauCeti.Probability.empiricalMeasureOfFintype (Sum.elim X Y) :
        Measure (EuclideanSpace ℝ ι)) θ_contam) :
    θ_contam ∈ convexHull ℝ (Set.range X) ∧
      ‖θ_contam‖ ≤ Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun i ↦ ‖X i‖) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  refine donohoGasko_finiteSample_additionBreakdown_mem_convexHull hn X Y ?_ hθ
  have hhalf : (1 / 2 : ℝ) ≤
      maxHalfspaceDepth (TauCeti.Probability.empiricalMeasureOfFintype X :
        Measure (EuclideanSpace ℝ ι)) :=
    hsym.half_le_halfspaceDepth.trans (halfspaceDepth_le_maxHalfspaceDepth _ m₀)
  have hmn_real : (2 : ℝ) * (m : ℝ) < (n : ℝ) := by exact_mod_cast hmn
  have hstep : (m : ℝ) < (n : ℝ) * (1 / 2 : ℝ) := by linarith
  exact hstep.trans_le (mul_le_mul_of_nonneg_left hhalf (Nat.cast_nonneg n))

/-! ### 5. Explicit Four-Point Planar Square Witness -/

/-- The four unit coordinate vertices `(±1, 0)` and `(0, ±1)` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def squareVertices : Fin 4 → EuclideanSpace ℝ (Fin 2)
  | 0 => (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, 0]
  | 1 => (EuclideanSpace.equiv (Fin 2) ℝ).symm ![-1, 0]
  | 2 => (EuclideanSpace.equiv (Fin 2) ℝ).symm ![0, 1]
  | 3 => (EuclideanSpace.equiv (Fin 2) ℝ).symm ![0, -1]

/-- Evaluation of `squareVertices` at index `0`. -/
@[simp]
theorem squareVertices_zero :
    squareVertices 0 = (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, 0] := by
  rfl

/-- Evaluation of `squareVertices` at index `1`. -/
@[simp]
theorem squareVertices_one :
    squareVertices 1 = (EuclideanSpace.equiv (Fin 2) ℝ).symm ![-1, 0] := by
  rfl

/-- Evaluation of `squareVertices` at index `2`. -/
@[simp]
theorem squareVertices_two :
    squareVertices 2 = (EuclideanSpace.equiv (Fin 2) ℝ).symm ![0, 1] := by
  rfl

/-- Evaluation of `squareVertices` at index `3`. -/
@[simp]
theorem squareVertices_three :
    squareVertices 3 = (EuclideanSpace.equiv (Fin 2) ℝ).symm ![0, -1] := by
  rfl

private def squareFlipEquiv : Fin 4 ≃ Fin 4 where
  toFun
    | 0 => 1
    | 1 => 0
    | 2 => 3
    | 3 => 2
  invFun
    | 0 => 1
    | 1 => 0
    | 2 => 3
    | 3 => 2
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

private theorem neg_squareVertices (i : Fin 4) :
    -squareVertices i = squareVertices (squareFlipEquiv i) := by
  fin_cases i <;> ext j <;> fin_cases j <;> simp [squareFlipEquiv]

private theorem norm_squareVertices (i : Fin 4) : ‖squareVertices i‖ = 1 := by
  fin_cases i <;>
    simp [EuclideanSpace.norm_eq, Fin.sum_univ_two]

/-- The empirical measure on `squareVertices` is centrally symmetric about the origin. -/
theorem isCentrallySymmetric_empiricalMeasure_squareVertices :
    IsCentrallySymmetric (TauCeti.Probability.empiricalMeasureOfFintype squareVertices :
      Measure (EuclideanSpace ℝ (Fin 2))) 0 := by
  rw [isCentrallySymmetric_iff]
  have hfun : (fun y : EuclideanSpace ℝ (Fin 2) ↦ (2 : ℝ) • (0 : EuclideanSpace ℝ (Fin 2)) - y) =
      fun y ↦ -y := by
    ext y
    simp
  rw [hfun]
  have hmeas : Measurable (fun y : EuclideanSpace ℝ (Fin 2) ↦ -y) := continuous_neg.measurable
  have hmap := congrArg (fun ν : ProbabilityMeasure (EuclideanSpace ℝ (Fin 2)) ↦ ν.toMeasure)
    (TauCeti.Probability.map_empiricalMeasureOfFintype hmeas squareVertices)
  have hcomp : (fun y : EuclideanSpace ℝ (Fin 2) ↦ -y) ∘ squareVertices =
      squareVertices ∘ squareFlipEquiv := by
    funext i
    exact neg_squareVertices i
  rw [hcomp, TauCeti.Probability.empiricalMeasureOfFintype_comp_equiv] at hmap
  simpa [ProbabilityMeasure.toMeasure_map] using hmap

/-- The empirical measure on `squareVertices` is halfspace symmetric about the origin. -/
theorem isHalfspaceSymmetric_empiricalMeasure_squareVertices :
    IsHalfspaceSymmetric (TauCeti.Probability.empiricalMeasureOfFintype squareVertices :
      Measure (EuclideanSpace ℝ (Fin 2))) 0 :=
  isCentrallySymmetric_empiricalMeasure_squareVertices.isHalfspaceSymmetric

/-- The Tukey halfspace depth at the origin of the empirical measure on `squareVertices` equals
`1 / 2`. -/
theorem halfspaceDepth_empiricalMeasure_squareVertices_zero :
    (TauCeti.Probability.empiricalMeasureOfFintype squareVertices :
      Measure (EuclideanSpace ℝ (Fin 2))).halfspaceDepth 0 = 1 / 2 := by
  apply le_antisymm
  · let u : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, 1]
    have hu : u ≠ 0 := by
      intro h0
      have h1 : u 0 = 1 := by simp [u]
      rw [h0] at h1
      norm_num at h1
    have hle := Measure.halfspaceDepth_le_measureReal_halfspace
      (TauCeti.Probability.empiricalMeasureOfFintype squareVertices :
        Measure (EuclideanSpace ℝ (Fin 2))) 0 hu
    rw [empiricalMeasureOfFintype_measureReal_halfspace, Fintype.card_fin] at hle
    have hfilt :
        (Finset.univ.filter fun i : Fin 4 ↦ 0 ≤ ⟪u, squareVertices i - 0⟫_ℝ) = {0, 2} := by
      ext i
      fin_cases i <;>
        simp [u, EuclideanSpace.inner_eq_star_dotProduct, Fin.sum_univ_two, dotProduct]
    rw [hfilt] at hle
    norm_num at hle ⊢
    exact hle
  · exact isHalfspaceSymmetric_empiricalMeasure_squareVertices.half_le_halfspaceDepth

/-- Positive Tukey median witness: the origin is a Tukey median of the empirical measure on
`squareVertices`. -/
theorem isTukeyMedian_empiricalMeasure_squareVertices_zero :
    IsTukeyMedian (TauCeti.Probability.empiricalMeasureOfFintype squareVertices :
      Measure (EuclideanSpace ℝ (Fin 2))) 0 :=
  isHalfspaceSymmetric_empiricalMeasure_squareVertices.isMaxOn_halfspaceDepth

/-- Negative Tukey median witness: the exterior point `(2, 0)` has depth `0` and is not a Tukey
median of the empirical measure on `squareVertices`. -/
theorem not_isTukeyMedian_empiricalMeasure_squareVertices_two :
    ¬ IsTukeyMedian (TauCeti.Probability.empiricalMeasureOfFintype squareVertices :
        Measure (EuclideanSpace ℝ (Fin 2)))
      ((EuclideanSpace.equiv (Fin 2) ℝ).symm ![2, 0]) := by
  let p : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![2, 0]
  let u : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, 0]
  have hu : u ≠ 0 := by
    intro h0
    have h1 : u 0 = 1 := by simp [u]
    rw [h0] at h1
    norm_num at h1
  have hfilt :
      (Finset.univ.filter fun i : Fin 4 ↦ 0 ≤ ⟪u, squareVertices i - p⟫_ℝ) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro i _
    fin_cases i <;>
      simp [u, p, EuclideanSpace.inner_eq_star_dotProduct, Fin.sum_univ_two, dotProduct]
    norm_num
  have hp_le :
      (TauCeti.Probability.empiricalMeasureOfFintype squareVertices :
        Measure (EuclideanSpace ℝ (Fin 2))).halfspaceDepth p ≤ 0 := by
    have hle := Measure.halfspaceDepth_le_measureReal_halfspace
      (TauCeti.Probability.empiricalMeasureOfFintype squareVertices :
        Measure (EuclideanSpace ℝ (Fin 2))) p hu
    rw [empiricalMeasureOfFintype_measureReal_halfspace, hfilt] at hle
    simpa using hle
  intro hmed
  have h0_le :
      (TauCeti.Probability.empiricalMeasureOfFintype squareVertices :
        Measure (EuclideanSpace ℝ (Fin 2))).halfspaceDepth 0 ≤
      (TauCeti.Probability.empiricalMeasureOfFintype squareVertices :
        Measure (EuclideanSpace ℝ (Fin 2))).halfspaceDepth p :=
    hmed.halfspaceDepth_le 0
  rw [halfspaceDepth_empiricalMeasure_squareVertices_zero] at h0_le
  linarith

/-- Non-empty compact central region witness for `squareVertices` at level `1 / 2`. -/
theorem isCompact_halfspaceCentralRegion_squareVertices_half :
    (0 : EuclideanSpace ℝ (Fin 2)) ∈
        (TauCeti.Probability.empiricalMeasureOfFintype squareVertices :
          Measure (EuclideanSpace ℝ (Fin 2))).halfspaceCentralRegion (1 / 2) ∧
      IsCompact ((TauCeti.Probability.empiricalMeasureOfFintype squareVertices :
        Measure (EuclideanSpace ℝ (Fin 2))).halfspaceCentralRegion (1 / 2)) := by
  refine ⟨?_, isCompact_halfspaceCentralRegion _ (by norm_num)⟩
  rw [Measure.mem_halfspaceCentralRegion_iff, halfspaceDepth_empiricalMeasure_squareVertices_zero]

/-- Explicit Donoho–Gasko contamination non-breakdown witness: adding any single arbitrary
adversarial outlier `y : EuclideanSpace ℝ (Fin 2)` to `squareVertices` cannot pull any Tukey
median of the five-point contaminated sample outside `convexHull ℝ (Set.range squareVertices)` or
outside the closed unit ball `‖θ‖ ≤ 1`. -/
theorem donohoGasko_squareVertices_singleOutlier_norm_le_one
    (y : EuclideanSpace ℝ (Fin 2)) {θ : EuclideanSpace ℝ (Fin 2)}
    (hθ :
      IsTukeyMedian (TauCeti.Probability.empiricalMeasureOfFintype
        (Sum.elim squareVertices (fun _ : Fin 1 ↦ y)) :
        Measure (EuclideanSpace ℝ (Fin 2))) θ) :
    θ ∈ convexHull ℝ (Set.range squareVertices) ∧ ‖θ‖ ≤ 1 := by
  have hdg := donohoGasko_finiteSample_symmetric_breakdown (by norm_num : 0 < 4)
    squareVertices (fun _ : Fin 1 ↦ y)
    isHalfspaceSymmetric_empiricalMeasure_squareVertices (by norm_num : 2 * 1 < 4) hθ
  refine ⟨hdg.1, hdg.2.trans ?_⟩
  refine Finset.sup'_le _ _ fun i _ ↦ ?_
  rw [norm_squareVertices i]

end

end PaperLib.MeasureTheory.Measure
