module

public import PaperLib.GroupTheory.HyperbolicProjectionHierarchy.MetricTree
public import PaperLib.MeasureTheory.Geometric.DyadicContent
public import PaperLib.MeasureTheory.Geometric.OneLipschitzContent
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.Normed.Module.Seminorm.Basic

import PaperLib.Analysis.MetricGraph.RealTree
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Mapping Content, Hard Sard Pairs, Metric Tree Factorization, and Mapping Distance

This module provides foundational definitions and APIs under standard Lean axioms for:

1. **Closed unit cube, opposite faces, and closed dyadic subcubes** on
   `EuclideanSpace ℝ (Fin d)`: `PaperLib.MeasureTheory.closedUnitCube`,
   `PaperLib.MeasureTheory.unitCubeFaceLo`, `PaperLib.MeasureTheory.unitCubeFaceHi`,
   `PaperLib.MeasureTheory.UnitDyadicCube.side`, `PaperLib.MeasureTheory.UnitDyadicCube.closedSet`,
   `PaperLib.MeasureTheory.UnitDyadicCube.center`,
   `PaperLib.MeasureTheory.UnitDyadicCube.closedDilate`,
   `PaperLib.MeasureTheory.UnitDyadicCube.IsAlmostDisjoint`, and
   `PaperLib.MeasureTheory.UnitDyadicCube.exists_isAlmostDisjoint_subset_cover`.
2. **$(n, m)$-mapping content and arbitrary-cover mapping content**:
   `PaperLib.MeasureTheory.mappingContent` ($\mathcal{H}^{n,m}_\infty(f, E)$) and
   `PaperLib.MeasureTheory.arbMappingContent` ($\hat{\mathcal{H}}^{n,m}_\infty(f, E)$), with
   monotonicity, subadditivity, $1$-Lipschitz and isometric stability, $m = 0$ identification,
   vanishing on constants ($n \ge 1$), and comparison with $\mathcal{H}^{n,m}_\infty(f, E)$.
3. **Metric derivative deviation**: `PaperLib.MeasureTheory.metricDerivDev` ($\mathrm{md}_f(c Q)$)
   and `PaperLib.MeasureTheory.euclideanMetricDerivDev`.
4. **Hard Sard pairs and sets**: `PaperLib.MeasureTheory.splitLeft`,
   `PaperLib.MeasureTheory.splitRight`, `PaperLib.MeasureTheory.IsHardSardPairWith`,
   `PaperLib.MeasureTheory.IsHardSardSetWith`, `PaperLib.MeasureTheory.IsHardSardSet`, and
   `PaperLib.MeasureTheory.isHardSardPairWith_splitLeft`.
5. **Metric tree factorization and Gromov--Hausdorff $\ell^\infty$ mapping distance**:
   `PaperLib.Metric.FactorsThroughTreeWith`, `PaperLib.Metric.FactorsThroughTree`,
   `PaperLib.Metric.MappingDistLt`, and `PaperLib.Metric.TendstoMappingDist`.

## Main definitions

- `PaperLib.MeasureTheory.closedUnitCube`, `PaperLib.MeasureTheory.unitCubeFaceLo`,
  `PaperLib.MeasureTheory.unitCubeFaceHi`, `PaperLib.MeasureTheory.UnitDyadicCube.side`,
  `PaperLib.MeasureTheory.UnitDyadicCube.closedSet`,
  `PaperLib.MeasureTheory.UnitDyadicCube.center`,
  `PaperLib.MeasureTheory.UnitDyadicCube.closedDilate`,
  `PaperLib.MeasureTheory.UnitDyadicCube.IsAlmostDisjoint`.
- `PaperLib.MeasureTheory.mappingContent`, `PaperLib.MeasureTheory.arbMappingContent`,
  `PaperLib.MeasureTheory.metricDerivDev`, `PaperLib.MeasureTheory.euclideanMetricDerivDev`.
- `PaperLib.MeasureTheory.splitLeft`, `PaperLib.MeasureTheory.splitRight`,
  `PaperLib.MeasureTheory.IsHardSardPairWith`, `PaperLib.MeasureTheory.IsHardSardSetWith`,
  `PaperLib.MeasureTheory.IsHardSardSet`.
- `PaperLib.Metric.FactorsThroughTreeWith`, `PaperLib.Metric.FactorsThroughTree`,
  `PaperLib.Metric.MappingDistLt`, `PaperLib.Metric.TendstoMappingDist`.

## Main results

- `PaperLib.MeasureTheory.UnitDyadicCube.exists_isAlmostDisjoint_subset_cover`.
- `PaperLib.MeasureTheory.mappingContent_zero_right`,
  `PaperLib.MeasureTheory.mappingContent_comp_lipschitzWith_one`,
  `PaperLib.MeasureTheory.mappingContent_iUnion_le`,
  `PaperLib.MeasureTheory.mappingContent_union_le`,
  `PaperLib.MeasureTheory.arbMappingContent_le_mappingContent`,
  `PaperLib.MeasureTheory.mappingContent_const_eq_zero`.
- `PaperLib.MeasureTheory.exists_seminorm_of_metricDerivDev_lt`,
  `PaperLib.MeasureTheory.exists_seminorm_of_euclideanMetricDerivDev_lt`,
  `PaperLib.MeasureTheory.isHardSardPairWith_splitLeft`.
- `PaperLib.Metric.FactorsThroughTree.comp_lipschitzWith`,
  `PaperLib.Metric.mappingDistLt_iff_forall_lt_of_isCompact`,
  `PaperLib.Metric.mappingDistLt_iff_iSup_lt_of_isCompact`.

## References

- J. Azzam and R. Schul, *Hard Sard: quantitative implicit function and extension theorems for
  Lipschitz maps*, Geom. Funct. Anal. 22 (2012), https://doi.org/10.1007/s00039-012-0189-0.
- J. Azzam and R. Schul, *A quantitative metric differentiation theorem*, Proc. Amer. Math. Soc.
  (2014), https://doi.org/10.1090/s0002-9939-2014-11874-0.
- B. Esmayli and P. Hajłasz, *Lipschitz mappings, metric differentiability, and factorization
  through metric trees*, J. London Math. Soc. (2022), https://doi.org/10.1112/jlms.12644.
- G. C. David and R. Schul, *Quantitative decompositions of Lipschitz mappings into metric
  spaces*, Trans. Amer. Math. Soc. (2023), https://doi.org/10.1090/tran/8930.
-/

public section

open Filter Metric Set
open scoped ENNReal NNReal Topology lp

namespace PaperLib.MeasureTheory

open _root_.MeasureTheory

/-! ### Part 1: Closed Unit Cube, Opposite Faces, and Closed Dyadic Cubes -/

section ClosedUnitCube

/-- The closed unit cube `[0, 1]^d` in `EuclideanSpace ℝ (Fin d)`. -/
@[expose] def closedUnitCube (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i : Fin d, x i ∈ Icc (0 : ℝ) 1}

/-- Definitional unfolding of `PaperLib.MeasureTheory.closedUnitCube`. -/
theorem closedUnitCube_def (d : ℕ) :
    closedUnitCube d = {x : EuclideanSpace ℝ (Fin d) | ∀ i : Fin d, x i ∈ Icc (0 : ℝ) 1} := rfl

@[grind =]
theorem mem_closedUnitCube_iff {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ closedUnitCube d ↔ ∀ i : Fin d, x i ∈ Icc (0 : ℝ) 1 := Iff.rfl

/-- The origin belongs to `closedUnitCube d`. -/
theorem zero_mem_closedUnitCube (d : ℕ) : (0 : EuclideanSpace ℝ (Fin d)) ∈ closedUnitCube d :=
  fun _ ↦ ⟨le_rfl, zero_le_one⟩

/-- The closed unit cube `closedUnitCube d` is nonempty. -/
theorem closedUnitCube_nonempty (d : ℕ) : (closedUnitCube d).Nonempty :=
  ⟨0, zero_mem_closedUnitCube d⟩

/-- The closed unit cube `closedUnitCube d` is closed. -/
theorem isClosed_closedUnitCube (d : ℕ) : IsClosed (closedUnitCube d) := by
  have heq : closedUnitCube d =
      ⋂ i : Fin d, (fun x : EuclideanSpace ℝ (Fin d) ↦ x i) ⁻¹' Icc (0 : ℝ) 1 := by
    ext x
    simp only [mem_closedUnitCube_iff, mem_iInter, mem_preimage]
  rw [heq]
  exact isClosed_iInter fun i ↦ isClosed_Icc.preimage (EuclideanSpace.proj i).continuous

/-- The closed unit cube `closedUnitCube d` is compact. -/
theorem isCompact_closedUnitCube (d : ℕ) : IsCompact (closedUnitCube d) := by
  have hpi : IsCompact (Set.univ.pi fun _ : Fin d ↦ Icc (0 : ℝ) 1) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  have heq : closedUnitCube d =
      (EuclideanSpace.equiv (Fin d) ℝ).symm '' (Set.univ.pi fun _ : Fin d ↦ Icc (0 : ℝ) 1) := by
    ext x
    constructor
    · intro hx
      exact ⟨EuclideanSpace.equiv (Fin d) ℝ x, fun i _ ↦ hx i, by simp⟩
    · rintro ⟨y, hy, rfl⟩ i
      exact hy i (mem_univ i)
  rw [heq]
  exact hpi.image (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous

/-- The extended Euclidean diameter of `closedUnitCube d` is at most `√d`. -/
theorem ediam_closedUnitCube_le (d : ℕ) :
    ediam (closedUnitCube d) ≤ ENNReal.ofReal (Real.sqrt d) := by
  refine Metric.ediam_le_of_forall_dist_le fun x hx y hy ↦ ?_
  rw [EuclideanSpace.dist_eq]
  refine Real.sqrt_le_sqrt ?_
  calc ∑ i : Fin d, dist (x i) (y i) ^ 2
      ≤ ∑ _i : Fin d, (1 : ℝ) ^ 2 := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [Real.dist_eq]
        have hxi := hx i
        have hyi := hy i
        have habs : |x i - y i| ≤ 1 := abs_le.mpr ⟨by linarith [hxi.1, hyi.2],
          by linarith [hxi.2, hyi.1]⟩
        exact sq_le_sq' (by linarith [abs_nonneg (x i - y i)]) habs
    _ = d := by simp

/-- The lower `k`-th face `{x ∈ [0, 1]^d | x k = 0}` of the closed unit cube. -/
@[expose] def unitCubeFaceLo (d : ℕ) (k : Fin d) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x ∈ closedUnitCube d | x k = 0}

/-- Definitional unfolding of `PaperLib.MeasureTheory.unitCubeFaceLo`. -/
theorem unitCubeFaceLo_def (d : ℕ) (k : Fin d) :
    unitCubeFaceLo d k = {x ∈ closedUnitCube d | x k = 0} := rfl

@[simp, grind =]
theorem mem_unitCubeFaceLo_iff {d : ℕ} {k : Fin d} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ unitCubeFaceLo d k ↔ x ∈ closedUnitCube d ∧ x k = 0 := Iff.rfl

/-- The upper `k`-th face `{x ∈ [0, 1]^d | x k = 1}` of the closed unit cube. -/
@[expose] def unitCubeFaceHi (d : ℕ) (k : Fin d) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x ∈ closedUnitCube d | x k = 1}

/-- Definitional unfolding of `PaperLib.MeasureTheory.unitCubeFaceHi`. -/
theorem unitCubeFaceHi_def (d : ℕ) (k : Fin d) :
    unitCubeFaceHi d k = {x ∈ closedUnitCube d | x k = 1} := rfl

@[simp, grind =]
theorem mem_unitCubeFaceHi_iff {d : ℕ} {k : Fin d} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ unitCubeFaceHi d k ↔ x ∈ closedUnitCube d ∧ x k = 1 := Iff.rfl

/-- The lower `k`-th face is a subset of `closedUnitCube d`. -/
theorem unitCubeFaceLo_subset_closedUnitCube (d : ℕ) (k : Fin d) :
    unitCubeFaceLo d k ⊆ closedUnitCube d := fun _ hx ↦ hx.1

/-- The upper `k`-th face is a subset of `closedUnitCube d`. -/
theorem unitCubeFaceHi_subset_closedUnitCube (d : ℕ) (k : Fin d) :
    unitCubeFaceHi d k ⊆ closedUnitCube d := fun _ hx ↦ hx.1

end ClosedUnitCube

section ClosedDyadicCubes

/-- The side length `2^{-Q.level}` of a dyadic cube `Q`. -/
noncomputable def UnitDyadicCube.side {d : ℕ} (Q : UnitDyadicCube d) : ℝ :=
  (2 : ℝ) ^ (-(Q.level : ℤ))

/-- Definitional unfolding of `PaperLib.MeasureTheory.UnitDyadicCube.side`. -/
theorem UnitDyadicCube.side_def {d : ℕ} (Q : UnitDyadicCube d) :
    UnitDyadicCube.side Q = (2 : ℝ) ^ (-(Q.level : ℤ)) := by rfl

/-- The side length of every dyadic cube is strictly positive. -/
theorem UnitDyadicCube.side_pos {d : ℕ} (Q : UnitDyadicCube d) : 0 < UnitDyadicCube.side Q := by
  unfold UnitDyadicCube.side; positivity

/-- The side length of every dyadic cube is nonnegative. -/
theorem UnitDyadicCube.side_nonneg {d : ℕ} (Q : UnitDyadicCube d) : 0 ≤ UnitDyadicCube.side Q :=
  (UnitDyadicCube.side_pos Q).le

/-- Every dyadic cube has side length at most `1`. -/
theorem UnitDyadicCube.side_le_one {d : ℕ} (Q : UnitDyadicCube d) : UnitDyadicCube.side Q ≤ 1 := by
  rw [UnitDyadicCube.side_def]
  have h : (-(Q.level : ℤ)) ≤ 0 := by omega
  simpa using zpow_le_zpow_right₀ (a := (2 : ℝ)) (by norm_num) h

/-- The root dyadic cube has side length `1`. -/
@[simp, grind =]
theorem UnitDyadicCube.side_root (d : ℕ) : UnitDyadicCube.side (UnitDyadicCube.root d) = 1 := by
  have h : (UnitDyadicCube.root d).level = 0 := rfl
  rw [UnitDyadicCube.side_def, h]; simp

/-- The closed dyadic subcube `∏ i, [c_i · side(Q), (c_i + 1) · side(Q)]` in
`EuclideanSpace ℝ (Fin d)`. -/
@[expose] def UnitDyadicCube.closedSet {d : ℕ} (Q : UnitDyadicCube d) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i : Fin d, (Q.coord i : ℝ) * UnitDyadicCube.side Q ≤ x i ∧
    x i ≤ ((Q.coord i : ℕ) + 1 : ℝ) * UnitDyadicCube.side Q}

/-- Definitional unfolding of `PaperLib.MeasureTheory.UnitDyadicCube.closedSet`. -/
theorem UnitDyadicCube.closedSet_def {d : ℕ} (Q : UnitDyadicCube d) :
    UnitDyadicCube.closedSet Q = {x : EuclideanSpace ℝ (Fin d) | ∀ i : Fin d,
      (Q.coord i : ℝ) * UnitDyadicCube.side Q ≤ x i ∧
      x i ≤ ((Q.coord i : ℕ) + 1 : ℝ) * UnitDyadicCube.side Q} := rfl

@[grind =]
theorem UnitDyadicCube.mem_closedSet_iff {d : ℕ} {Q : UnitDyadicCube d}
    {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ UnitDyadicCube.closedSet Q ↔ ∀ i : Fin d,
      (Q.coord i : ℝ) * UnitDyadicCube.side Q ≤ x i ∧
      x i ≤ ((Q.coord i : ℕ) + 1 : ℝ) * UnitDyadicCube.side Q := Iff.rfl

/-- Every half-open dyadic cube is contained in its closed counterpart. -/
theorem UnitDyadicCube.toSet_subset_closedSet {d : ℕ} (Q : UnitDyadicCube d) :
    Q.toSet ⊆ UnitDyadicCube.closedSet Q :=
  fun _ hx i ↦ ⟨(hx i).1, (hx i).2.le⟩

/-- Every closed dyadic cube lies inside `closedUnitCube d`. -/
theorem UnitDyadicCube.closedSet_subset_closedUnitCube {d : ℕ} (Q : UnitDyadicCube d) :
    UnitDyadicCube.closedSet Q ⊆ closedUnitCube d := by
  intro x hx i
  have hQ := hx i
  have hpos := UnitDyadicCube.side_pos Q
  refine ⟨le_trans (mul_nonneg (Nat.cast_nonneg _) hpos.le) hQ.1, ?_⟩
  have hlt : ((Q.coord i : ℕ) + 1 : ℝ) ≤ (2 : ℝ) ^ Q.level := by exact_mod_cast (Q.coord i).isLt
  calc x i ≤ ((Q.coord i : ℕ) + 1 : ℝ) * UnitDyadicCube.side Q := hQ.2
    _ ≤ (2 : ℝ) ^ Q.level * UnitDyadicCube.side Q := mul_le_mul_of_nonneg_right hlt hpos.le
    _ = 1 := by
        rw [UnitDyadicCube.side_def, ← zpow_natCast, ← zpow_add₀ (by norm_num),
          add_neg_cancel, zpow_zero]

/-- The closed root cube is `closedUnitCube d`. -/
@[simp, grind =]
theorem UnitDyadicCube.closedSet_root (d : ℕ) :
    UnitDyadicCube.closedSet (UnitDyadicCube.root d) = closedUnitCube d := by
  ext x
  have hc : ∀ i : Fin d, ((UnitDyadicCube.root d).coord i : ℕ) = 0 := fun _ ↦ rfl
  simp only [UnitDyadicCube.mem_closedSet_iff, UnitDyadicCube.side_root, hc, Nat.cast_zero,
    zero_mul, zero_add, one_mul, mem_closedUnitCube_iff, mem_Icc]

/-- Every closed dyadic cube is compact. -/
theorem UnitDyadicCube.isCompact_closedSet {d : ℕ} (Q : UnitDyadicCube d) :
    IsCompact (UnitDyadicCube.closedSet Q) := by
  let B : Set (Fin d → ℝ) := Set.univ.pi fun i : Fin d ↦
    Icc ((Q.coord i : ℝ) * UnitDyadicCube.side Q)
      (((Q.coord i : ℕ) + 1 : ℝ) * UnitDyadicCube.side Q)
  have hpi : IsCompact B := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have heq : UnitDyadicCube.closedSet Q = (EuclideanSpace.equiv (Fin d) ℝ).symm '' B := by
    ext x
    constructor
    · intro hx; exact ⟨EuclideanSpace.equiv (Fin d) ℝ x, fun i _ ↦ hx i, by simp⟩
    · rintro ⟨y, hy, rfl⟩ i; exact hy i (mem_univ i)
  rw [heq]
  exact hpi.image (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous

/-- Every closed dyadic cube is closed. -/
theorem UnitDyadicCube.isClosed_closedSet {d : ℕ} (Q : UnitDyadicCube d) :
    IsClosed (UnitDyadicCube.closedSet Q) := (UnitDyadicCube.isCompact_closedSet Q).isClosed

/-- Every closed dyadic cube is nonempty. -/
theorem UnitDyadicCube.closedSet_nonempty {d : ℕ} (Q : UnitDyadicCube d) :
    (UnitDyadicCube.closedSet Q).Nonempty :=
  Q.toSet_nonempty.mono (UnitDyadicCube.toSet_subset_closedSet Q)

/-- The extended Euclidean diameter of `UnitDyadicCube.closedSet Q` is at most
`√d * UnitDyadicCube.side Q`. -/
theorem UnitDyadicCube.ediam_closedSet_le {d : ℕ} (Q : UnitDyadicCube d) :
    ediam (UnitDyadicCube.closedSet Q) ≤
      ENNReal.ofReal (Real.sqrt d * UnitDyadicCube.side Q) := by
  refine Metric.ediam_le_of_forall_dist_le fun x hx y hy ↦ ?_
  have hpos := UnitDyadicCube.side_pos Q
  rw [EuclideanSpace.dist_eq]
  have hsum : ∑ i : Fin d, dist (x i) (y i) ^ 2 ≤ (d : ℝ) * UnitDyadicCube.side Q ^ 2 := by
    calc ∑ i : Fin d, dist (x i) (y i) ^ 2
        ≤ ∑ _i : Fin d, UnitDyadicCube.side Q ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [Real.dist_eq]
          have hxi := hx i; have hyi := hy i
          have habs : |x i - y i| ≤ UnitDyadicCube.side Q := abs_le.mpr ⟨by linarith, by linarith⟩
          exact sq_le_sq' (by linarith [abs_nonneg (x i - y i)]) habs
      _ = (d : ℝ) * UnitDyadicCube.side Q ^ 2 := by simp
  calc Real.sqrt (∑ i : Fin d, dist (x i) (y i) ^ 2)
      ≤ Real.sqrt ((d : ℝ) * UnitDyadicCube.side Q ^ 2) := Real.sqrt_le_sqrt hsum
    _ = Real.sqrt d * UnitDyadicCube.side Q := by
        rw [Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq hpos.le]

/-- The Lebesgue measure of `UnitDyadicCube.closedSet Q` equals `(UnitDyadicCube.side Q) ^ d`. -/
theorem UnitDyadicCube.volume_closedSet {d : ℕ} (Q : UnitDyadicCube d) :
    volume (UnitDyadicCube.closedSet Q) = ENNReal.ofReal (UnitDyadicCube.side Q ^ d) := by
  let S : Set (Fin d → ℝ) := Set.univ.pi fun i : Fin d ↦
    Icc ((Q.coord i : ℝ) * UnitDyadicCube.side Q)
      (((Q.coord i : ℕ) + 1 : ℝ) * UnitDyadicCube.side Q)
  have hpre : UnitDyadicCube.closedSet Q = (@WithLp.ofLp 2 (Fin d → ℝ)) ⁻¹' S := by
    ext x
    simp only [S, UnitDyadicCube.closedSet, mem_ofPred_eq, mem_preimage, mem_univ_pi, mem_Icc]
  have hS : MeasurableSet S := MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
  rw [hpre, (PiLp.volume_preserving_ofLp (Fin d)).measure_preimage hS.nullMeasurableSet,
    volume_pi_pi]
  simp only [Real.volume_Icc]
  have hdiff : ∀ i : Fin d,
      (((Q.coord i : ℕ) + 1 : ℝ) * UnitDyadicCube.side Q) -
        ((Q.coord i : ℝ) * UnitDyadicCube.side Q) = UnitDyadicCube.side Q := fun i ↦ by ring
  simp_rw [hdiff]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ENNReal.ofReal_pow (UnitDyadicCube.side_nonneg Q)]

/-- The center of a dyadic cube `Q`. -/
noncomputable def UnitDyadicCube.center {d : ℕ} (Q : UnitDyadicCube d) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i ↦ ((Q.coord i : ℝ) + 1 / 2) * UnitDyadicCube.side Q

/-- Definitional unfolding of `PaperLib.MeasureTheory.UnitDyadicCube.center`. -/
theorem UnitDyadicCube.center_def {d : ℕ} (Q : UnitDyadicCube d) :
    UnitDyadicCube.center Q =
      WithLp.toLp 2 fun i ↦ ((Q.coord i : ℝ) + 1 / 2) * UnitDyadicCube.side Q := by rfl

@[simp, grind =]
theorem UnitDyadicCube.center_apply {d : ℕ} (Q : UnitDyadicCube d) (i : Fin d) :
    UnitDyadicCube.center Q i = ((Q.coord i : ℝ) + 1 / 2) * UnitDyadicCube.side Q := by rfl

/-- The center of `Q` belongs to `UnitDyadicCube.closedSet Q`. -/
theorem UnitDyadicCube.center_mem_closedSet {d : ℕ} (Q : UnitDyadicCube d) :
    UnitDyadicCube.center Q ∈ UnitDyadicCube.closedSet Q := fun i ↦ by
  have hpos := UnitDyadicCube.side_pos Q
  simp only [UnitDyadicCube.center_apply]
  exact ⟨by nlinarith, by nlinarith⟩

/-- The `c`-dilate of a dyadic cube `Q` about its center:
`{x | ∀ i, |x i - UnitDyadicCube.center Q i| ≤ (c / 2) * UnitDyadicCube.side Q}`. -/
@[expose] def UnitDyadicCube.closedDilate {d : ℕ} (c : ℝ) (Q : UnitDyadicCube d) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i : Fin d, |x i - UnitDyadicCube.center Q i| ≤ (c / 2) * UnitDyadicCube.side Q}

/-- Definitional unfolding of `PaperLib.MeasureTheory.UnitDyadicCube.closedDilate`. -/
theorem UnitDyadicCube.closedDilate_def {d : ℕ} (c : ℝ) (Q : UnitDyadicCube d) :
    UnitDyadicCube.closedDilate c Q = {x : EuclideanSpace ℝ (Fin d) |
      ∀ i : Fin d, |x i - UnitDyadicCube.center Q i| ≤ (c / 2) * UnitDyadicCube.side Q} := rfl

@[grind =]
theorem UnitDyadicCube.mem_closedDilate_iff {d : ℕ} {c : ℝ} {Q : UnitDyadicCube d}
    {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ UnitDyadicCube.closedDilate c Q ↔
      ∀ i : Fin d, |x i - UnitDyadicCube.center Q i| ≤ (c / 2) * UnitDyadicCube.side Q := Iff.rfl

/-- The `1`-dilate of a dyadic cube `Q` coincides with `UnitDyadicCube.closedSet Q`. -/
@[simp, grind =]
theorem UnitDyadicCube.closedDilate_one {d : ℕ} (Q : UnitDyadicCube d) :
    UnitDyadicCube.closedDilate 1 Q = UnitDyadicCube.closedSet Q := by
  ext x
  simp only [UnitDyadicCube.mem_closedDilate_iff, UnitDyadicCube.mem_closedSet_iff,
    UnitDyadicCube.center_apply, abs_le]
  refine forall_congr' fun i ↦ ?_
  constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- For `1 ≤ c`, `UnitDyadicCube.closedSet Q` is contained in `UnitDyadicCube.closedDilate c Q`. -/
theorem UnitDyadicCube.closedSet_subset_closedDilate {d : ℕ} {c : ℝ} (hc : 1 ≤ c)
    (Q : UnitDyadicCube d) : UnitDyadicCube.closedSet Q ⊆ UnitDyadicCube.closedDilate c Q := by
  rw [← UnitDyadicCube.closedDilate_one Q]
  intro x hx i
  exact (hx i).trans (mul_le_mul_of_nonneg_right (by linarith) (UnitDyadicCube.side_nonneg Q))

/-- The open cube `∏ i, (c_i · side(Q), (c_i + 1) · side(Q))` equals
`interior (UnitDyadicCube.closedSet Q)`. -/
theorem UnitDyadicCube.interior_closedSet {d : ℕ} (Q : UnitDyadicCube d) :
    interior (UnitDyadicCube.closedSet Q) =
      {x : EuclideanSpace ℝ (Fin d) | ∀ i : Fin d,
        (Q.coord i : ℝ) * UnitDyadicCube.side Q < x i ∧
          x i < ((Q.coord i : ℕ) + 1 : ℝ) * UnitDyadicCube.side Q} := by
  let U : Set (EuclideanSpace ℝ (Fin d)) :=
    {x | ∀ i : Fin d, (Q.coord i : ℝ) * UnitDyadicCube.side Q < x i ∧
      x i < ((Q.coord i : ℕ) + 1 : ℝ) * UnitDyadicCube.side Q}
  have hU_open : IsOpen U := by
    have heq : U = ⋂ i : Fin d, (fun x : EuclideanSpace ℝ (Fin d) ↦ x i) ⁻¹'
        Ioo ((Q.coord i : ℝ) * UnitDyadicCube.side Q)
          (((Q.coord i : ℕ) + 1 : ℝ) * UnitDyadicCube.side Q) := by
      ext x; simp [U, Ioo]
    rw [heq]
    exact isOpen_iInter_of_finite fun i ↦ isOpen_Ioo.preimage (EuclideanSpace.proj i).continuous
  refine Subset.antisymm ?_
    (interior_maximal (fun _ hx i ↦ ⟨(hx i).1.le, (hx i).2.le⟩) hU_open)
  intro x hx
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hx
  obtain ⟨ε, hε, hball⟩ := hx
  intro i
  let e : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i (ε / 2)
  have hnorm_e : ‖e‖ = ε / 2 := by
    rw [EuclideanSpace.norm_eq]
    have hsum : ∑ j : Fin d, ‖e j‖ ^ 2 = (ε / 2) ^ 2 := by
      rw [Finset.sum_eq_single i]
      · simp [e, abs_of_pos hε]
      · intro j _ hji; simp [e, hji]
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    rw [hsum, Real.sqrt_sq (half_pos hε).le]
  have hplus : x + e ∈ UnitDyadicCube.closedSet Q := hball <| by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, hnorm_e]; linarith
  have hminus : x - e ∈ UnitDyadicCube.closedSet Q := hball <| by
    rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, hnorm_e]; linarith
  have he_i : e i = ε / 2 := by simp [e]
  have h1 := (hminus i).1
  have h2 := (hplus i).2
  simp only [PiLp.sub_apply, PiLp.add_apply, he_i] at h1 h2
  exact ⟨by linarith, by linarith⟩

/-- The center of a dyadic cube `Q` lies in `interior (UnitDyadicCube.closedSet Q)`. -/
theorem UnitDyadicCube.center_mem_interior_closedSet {d : ℕ} (Q : UnitDyadicCube d) :
    UnitDyadicCube.center Q ∈ interior (UnitDyadicCube.closedSet Q) := by
  rw [UnitDyadicCube.interior_closedSet Q]
  intro i
  have hpos := UnitDyadicCube.side_pos Q
  simp only [UnitDyadicCube.center_apply]
  exact ⟨by nlinarith, by nlinarith⟩

/-- The interior of `UnitDyadicCube.closedSet Q` is contained in `Q.toSet`. -/
theorem UnitDyadicCube.interior_closedSet_subset_toSet {d : ℕ} (Q : UnitDyadicCube d) :
    interior (UnitDyadicCube.closedSet Q) ⊆ Q.toSet := by
  rw [UnitDyadicCube.interior_closedSet Q]
  exact fun _ hx i ↦ ⟨(hx i).1.le, (hx i).2⟩

/-- The closure of the half-open dyadic cube `Q.toSet` is `UnitDyadicCube.closedSet Q`. -/
theorem UnitDyadicCube.closure_toSet_eq_closedSet {d : ℕ} (Q : UnitDyadicCube d) :
    closure Q.toSet = UnitDyadicCube.closedSet Q := by
  refine Subset.antisymm
    (closure_minimal (UnitDyadicCube.toSet_subset_closedSet Q)
      (UnitDyadicCube.isClosed_closedSet Q)) ?_
  intro x hx
  rw [Metric.mem_closure_iff]
  intro ε hε
  let δ : ℝ := min (1 / 2) (ε / (2 * (dist x (UnitDyadicCube.center Q) + 1)))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (div_pos hε (by positivity))
  have hδ_lt1 : δ < 1 := (min_le_left _ _).trans_lt (by norm_num)
  let y : EuclideanSpace ℝ (Fin d) := (1 - δ) • x + δ • UnitDyadicCube.center Q
  refine ⟨y, ?_, ?_⟩
  · intro i
    have hxi := hx i
    have hci :=
      (UnitDyadicCube.interior_closedSet Q ▸ UnitDyadicCube.center_mem_interior_closedSet Q) i
    change (Q.coord i : ℝ) * UnitDyadicCube.side Q ≤
        (1 - δ) * x i + δ * UnitDyadicCube.center Q i ∧
      (1 - δ) * x i + δ * UnitDyadicCube.center Q i <
        ((Q.coord i : ℕ) + 1 : ℝ) * UnitDyadicCube.side Q
    exact ⟨by nlinarith [hxi.1, hci.1], by nlinarith [hxi.2, hci.2]⟩
  · have hsub : x - y = δ • (x - UnitDyadicCube.center Q) := by
      dsimp only [y]; module
    rw [dist_eq_norm, hsub, norm_smul, Real.norm_of_nonneg hδ_pos.le, ← dist_eq_norm]
    have hδ_le : δ ≤ ε / (2 * (dist x (UnitDyadicCube.center Q) + 1)) := min_le_right _ _
    have hden_pos : 0 < 2 * (dist x (UnitDyadicCube.center Q) + 1) := by positivity
    calc δ * dist x (UnitDyadicCube.center Q)
        ≤ (ε / (2 * (dist x (UnitDyadicCube.center Q) + 1))) *
            dist x (UnitDyadicCube.center Q) :=
          mul_le_mul_of_nonneg_right hδ_le dist_nonneg
      _ < (ε / (2 * (dist x (UnitDyadicCube.center Q) + 1))) *
            (2 * (dist x (UnitDyadicCube.center Q) + 1)) :=
          mul_lt_mul_of_pos_left
            (by linarith [dist_nonneg (x := x) (y := UnitDyadicCube.center Q)])
            (div_pos hε hden_pos)
      _ = ε := div_mul_cancel₀ ε hden_pos.ne'

/-- Every closed dyadic cube is contained in its ancestor's closed set. -/
theorem UnitDyadicCube.closedSet_subset_ancestor {d : ℕ} (Q : UnitDyadicCube d) {j : ℕ}
    (hj : j ≤ Q.level) :
    UnitDyadicCube.closedSet Q ⊆ UnitDyadicCube.closedSet (Q.ancestor j hj) := by
  rw [← UnitDyadicCube.closure_toSet_eq_closedSet Q,
    ← UnitDyadicCube.closure_toSet_eq_closedSet (Q.ancestor j hj)]
  exact closure_mono (Q.toSet_subset_ancestor hj)

/-- Closed dyadic nesting dichotomy: two dyadic cubes either have disjoint interiors, or one is an
ancestor of the other (with the finer closed cube contained in the coarser closed cube). -/
theorem UnitDyadicCube.closedSet_dichotomy {d : ℕ} (Q R : UnitDyadicCube d) :
    Disjoint (interior (UnitDyadicCube.closedSet Q)) (interior (UnitDyadicCube.closedSet R)) ∨
      UnitDyadicCube.closedSet Q ⊆ UnitDyadicCube.closedSet R ∨
      UnitDyadicCube.closedSet R ⊆ UnitDyadicCube.closedSet Q := by
  by_cases hne :
      (interior (UnitDyadicCube.closedSet Q) ∩ interior (UnitDyadicCube.closedSet R)).Nonempty
  · obtain ⟨x, hxQ, hxR⟩ := hne
    have hsub : ∀ {A B : UnitDyadicCube d}, A.level ≤ B.level →
        x ∈ interior (UnitDyadicCube.closedSet A) → x ∈ interior (UnitDyadicCube.closedSet B) →
        UnitDyadicCube.closedSet B ⊆ UnitDyadicCube.closedSet A := by
      intro A B hle hxA hxB
      have heq : A = B.ancestor A.level hle := UnitDyadicCube.eq_of_level_eq_of_inter_nonempty rfl
        ⟨x, UnitDyadicCube.interior_closedSet_subset_toSet A hxA,
          B.toSet_subset_ancestor hle (UnitDyadicCube.interior_closedSet_subset_toSet B hxB)⟩
      rw [heq]; exact UnitDyadicCube.closedSet_subset_ancestor B hle
    rcases le_total Q.level R.level with hle | hle
    · exact Or.inr (Or.inr (hsub hle hxQ hxR))
    · exact Or.inr (Or.inl (hsub hle hxR hxQ))
  · left
    exact Set.disjoint_iff_inter_eq_empty.mpr (Set.not_nonempty_iff_eq_empty.mp hne)

/-- A collection of dyadic cubes is *almost-disjoint* if distinct cubes have disjoint interiors. -/
@[expose] def UnitDyadicCube.IsAlmostDisjoint {d : ℕ} (𝒞 : Set (UnitDyadicCube d)) : Prop :=
  𝒞.Pairwise fun Q₁ Q₂ ↦
    Disjoint (interior (UnitDyadicCube.closedSet Q₁)) (interior (UnitDyadicCube.closedSet Q₂))

/-- Definitional unfolding of `PaperLib.MeasureTheory.UnitDyadicCube.IsAlmostDisjoint`. -/
theorem UnitDyadicCube.isAlmostDisjoint_def {d : ℕ} (𝒞 : Set (UnitDyadicCube d)) :
    UnitDyadicCube.IsAlmostDisjoint 𝒞 =
      𝒞.Pairwise (fun Q₁ Q₂ ↦
        Disjoint (interior (UnitDyadicCube.closedSet Q₁))
          (interior (UnitDyadicCube.closedSet Q₂))) := rfl

@[simp]
theorem UnitDyadicCube.isAlmostDisjoint_empty (d : ℕ) :
    UnitDyadicCube.IsAlmostDisjoint (∅ : Set (UnitDyadicCube d)) := Set.pairwise_empty _

@[simp]
theorem UnitDyadicCube.isAlmostDisjoint_singleton {d : ℕ} (Q : UnitDyadicCube d) :
    UnitDyadicCube.IsAlmostDisjoint ({Q} : Set (UnitDyadicCube d)) := Set.pairwise_singleton Q _

/-- Every subset of an almost-disjoint collection of dyadic cubes is almost-disjoint. -/
theorem UnitDyadicCube.IsAlmostDisjoint.mono {d : ℕ} {𝒞₁ 𝒞₂ : Set (UnitDyadicCube d)}
    (h : UnitDyadicCube.IsAlmostDisjoint 𝒞₂) (hsub : 𝒞₁ ⊆ 𝒞₂) :
    UnitDyadicCube.IsAlmostDisjoint 𝒞₁ := Set.Pairwise.mono hsub h

/-- Every family `𝒞` of dyadic cubes admits an almost-disjoint subfamily `ℳ ⊆ 𝒞` covering the
same union of closed cubes. -/
theorem UnitDyadicCube.exists_isAlmostDisjoint_subset_cover {d : ℕ}
    (𝒞 : Set (UnitDyadicCube d)) :
    ∃ ℳ : Set (UnitDyadicCube d), ℳ ⊆ 𝒞 ∧ UnitDyadicCube.IsAlmostDisjoint ℳ ∧
      (⋃ Q ∈ 𝒞, UnitDyadicCube.closedSet Q) ⊆ ⋃ Q ∈ ℳ, UnitDyadicCube.closedSet Q := by
  classical
  by_cases hd : d = 0
  · subst hd
    by_cases hne : 𝒞.Nonempty
    · obtain ⟨Q₀, hQ₀⟩ := hne
      refine ⟨{Q₀}, Set.singleton_subset_iff.mpr hQ₀,
        UnitDyadicCube.isAlmostDisjoint_singleton Q₀,
        fun _ _ ↦ mem_iUnion₂.mpr ⟨Q₀, mem_singleton Q₀, fun i ↦ i.elim0⟩⟩
    · rw [Set.not_nonempty_iff_eq_empty.mp hne]
      exact ⟨∅, Subset.rfl, UnitDyadicCube.isAlmostDisjoint_empty 0, Subset.rfl⟩
  have hlevel_le : ∀ {Q R : UnitDyadicCube d},
      UnitDyadicCube.closedSet Q ⊆ UnitDyadicCube.closedSet R → R.level ≤ Q.level := by
    intro Q R hsub
    have hvol : volume (UnitDyadicCube.closedSet Q) ≤ volume (UnitDyadicCube.closedSet R) :=
      measure_mono hsub
    rw [UnitDyadicCube.volume_closedSet Q, UnitDyadicCube.volume_closedSet R,
      ENNReal.ofReal_le_ofReal_iff (pow_nonneg (UnitDyadicCube.side_nonneg R) d)] at hvol
    have hside : UnitDyadicCube.side Q ≤ UnitDyadicCube.side R :=
      le_of_pow_le_pow_left₀ hd (UnitDyadicCube.side_nonneg R) hvol
    rw [UnitDyadicCube.side_def, UnitDyadicCube.side_def] at hside
    have hle_z : (-(Q.level : ℤ)) ≤ -(R.level : ℤ) :=
      (zpow_le_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp hside
    omega
  let ℳ : Set (UnitDyadicCube d) :=
    {Q ∈ 𝒞 | ∀ R ∈ 𝒞, UnitDyadicCube.closedSet Q ⊆ UnitDyadicCube.closedSet R → R = Q}
  refine ⟨ℳ, fun _ h ↦ h.1, ?_, ?_⟩
  · intro Q hQ R hR hQR
    rcases UnitDyadicCube.closedSet_dichotomy Q R with hdisj | hsub | hsub
    · exact hdisj
    · exact absurd (hQ.2 R hR.1 hsub).symm hQR
    · exact absurd (hR.2 Q hQ.1 hsub) hQR
  · intro x hx
    obtain ⟨Q₀, hQ₀, hxQ₀⟩ := mem_iUnion₂.mp hx
    let S : Set ℕ := {k : ℕ | ∃ R ∈ 𝒞, R.level = k ∧
      UnitDyadicCube.closedSet Q₀ ⊆ UnitDyadicCube.closedSet R}
    have hS : S.Nonempty := ⟨Q₀.level, Q₀, hQ₀, rfl, Subset.rfl⟩
    obtain ⟨M, hM𝒞, hMl, hQ₀M⟩ := Nat.find_spec hS
    have hM_max : M ∈ ℳ := by
      refine ⟨hM𝒞, fun R hR hMR ↦ ?_⟩
      have hRl_le : R.level ≤ M.level := hlevel_le hMR
      have hM_le_R : M.level ≤ R.level := by
        rw [hMl]
        exact Nat.find_min' hS ⟨R, hR, rfl, hQ₀M.trans hMR⟩
      have hl_eq : R.level = M.level := le_antisymm hRl_le hM_le_R
      have hinter : (R.toSet ∩ M.toSet).Nonempty := by
        refine ⟨UnitDyadicCube.center M, ?_,
          UnitDyadicCube.interior_closedSet_subset_toSet M
            (UnitDyadicCube.center_mem_interior_closedSet M)⟩
        have hM_int : UnitDyadicCube.center M ∈ interior (UnitDyadicCube.closedSet R) :=
          interior_mono hMR (UnitDyadicCube.center_mem_interior_closedSet M)
        exact UnitDyadicCube.interior_closedSet_subset_toSet R hM_int
      exact UnitDyadicCube.eq_of_level_eq_of_inter_nonempty hl_eq hinter
    exact mem_iUnion₂.mpr ⟨M, hM_max, hQ₀M hxQ₀⟩

end ClosedDyadicCubes

/-! ### Part 2: Mapping Content and Arbitrary-Cover Mapping Content -/

section MappingContent

/-- The `(n, m)`-mapping content $\mathcal{H}^{n,m}_\infty(f, E)$ of a map
`f : EuclideanSpace ℝ (Fin (n + m)) → Y` on `E`, defined as the infimum of
`∑' Q : 𝒞, hausdorffContent n (f '' UnitDyadicCube.closedSet Q) *
  (ENNReal.ofReal (UnitDyadicCube.side Q)) ^ m`
over all almost-disjoint dyadic covers `𝒞` of `E`. -/
noncomputable def mappingContent (n m : ℕ) {Y : Type*} [EMetricSpace Y]
    (f : EuclideanSpace ℝ (Fin (n + m)) → Y) (E : Set (EuclideanSpace ℝ (Fin (n + m)))) :
    ℝ≥0∞ :=
  ⨅ (𝒞 : Set (UnitDyadicCube (n + m))) (_ : UnitDyadicCube.IsAlmostDisjoint 𝒞)
    (_ : E ⊆ ⋃ Q ∈ 𝒞, UnitDyadicCube.closedSet Q),
    ∑' Q : 𝒞,
      hausdorffContent n (f '' UnitDyadicCube.closedSet Q.1) *
        (ENNReal.ofReal (UnitDyadicCube.side Q.1)) ^ m

/-- Definitional unfolding of `PaperLib.MeasureTheory.mappingContent`. -/
theorem mappingContent_def (n m : ℕ) {Y : Type*} [EMetricSpace Y]
    (f : EuclideanSpace ℝ (Fin (n + m)) → Y) (E : Set (EuclideanSpace ℝ (Fin (n + m)))) :
    mappingContent n m f E =
      ⨅ (𝒞 : Set (UnitDyadicCube (n + m))) (_ : UnitDyadicCube.IsAlmostDisjoint 𝒞)
        (_ : E ⊆ ⋃ Q ∈ 𝒞, UnitDyadicCube.closedSet Q),
        ∑' Q : 𝒞,
          hausdorffContent n (f '' UnitDyadicCube.closedSet Q.1) *
            (ENNReal.ofReal (UnitDyadicCube.side Q.1)) ^ m := by rfl

/-- The arbitrary-cover `(n, m)`-mapping content $\hat{\mathcal{H}}^{n,m}_\infty(f, E)$, defined
as the infimum of `∑' i, hausdorffContent n (f '' S i) * (ediam (S i)) ^ m` over all countable
covers `S : ℕ → Set (EuclideanSpace ℝ (Fin (n + m)))` of `E` by subsets of `[0, 1]^{n+m}`. -/
noncomputable def arbMappingContent (n m : ℕ) {Y : Type*} [EMetricSpace Y]
    (f : EuclideanSpace ℝ (Fin (n + m)) → Y) (E : Set (EuclideanSpace ℝ (Fin (n + m)))) :
    ℝ≥0∞ :=
  ⨅ (S : ℕ → Set (EuclideanSpace ℝ (Fin (n + m)))) (_ : ∀ i, S i ⊆ closedUnitCube (n + m))
    (_ : E ⊆ ⋃ i, S i),
    ∑' i, hausdorffContent n (f '' S i) * (ediam (S i)) ^ m

/-- Definitional unfolding of `PaperLib.MeasureTheory.arbMappingContent`. -/
theorem arbMappingContent_def (n m : ℕ) {Y : Type*} [EMetricSpace Y]
    (f : EuclideanSpace ℝ (Fin (n + m)) → Y) (E : Set (EuclideanSpace ℝ (Fin (n + m)))) :
    arbMappingContent n m f E =
      ⨅ (S : ℕ → Set (EuclideanSpace ℝ (Fin (n + m)))) (_ : ∀ i, S i ⊆ closedUnitCube (n + m))
        (_ : E ⊆ ⋃ i, S i),
        ∑' i, hausdorffContent n (f '' S i) * (ediam (S i)) ^ m := by rfl

/-- Countable subadditivity of `MeasureTheory.hausdorffContent`. -/
theorem hausdorffContent_iUnion_le {Y : Type*} [EMetricSpace Y] (d : ℝ) (S : ℕ → Set Y) :
    hausdorffContent d (⋃ i, S i) ≤ ∑' i, hausdorffContent d (S i) := by
  classical
  refine ENNReal.le_of_forall_pos_le_add fun ε hε htop ↦ ?_
  have hfin : ∀ i, hausdorffContent d (S i) ≠ ⊤ := fun i ↦
    ne_top_of_le_ne_top htop.ne (le_tsum (fun j ↦ hausdorffContent d (S j)) i)
  obtain ⟨η, hη_pos, hη_sum⟩ := ENNReal.exists_pos_sum_of_countable
    (ENNReal.coe_ne_zero.mpr hε.ne') ℕ
  have hpick : ∀ i, ∃ t : ℕ → Set Y, S i ⊆ ⋃ k, t k ∧
      (∑' k, ⨆ _ : (t k).Nonempty, ediam (t k) ^ d) ≤ hausdorffContent d (S i) + η i := by
    intro i
    have hlt : hausdorffContent d (S i) < hausdorffContent d (S i) + η i :=
      ENNReal.lt_add_right (hfin i) (ENNReal.coe_ne_zero.mpr (hη_pos i).ne')
    rw [hausdorffContent_def] at hlt
    simp only [iInf_lt_iff, exists_prop] at hlt
    obtain ⟨t, ht, hsum⟩ := hlt
    exact ⟨t, ht, hsum.le⟩
  choose t ht_cov ht_sum using hpick
  have hcov : (⋃ i, S i) ⊆ ⋃ p : ℕ × ℕ, t p.1 p.2 := by
    intro y hy
    obtain ⟨i, hi⟩ := mem_iUnion.mp hy
    obtain ⟨k, hk⟩ := mem_iUnion.mp (ht_cov i hi)
    exact mem_iUnion.mpr ⟨(i, k), hk⟩
  calc hausdorffContent d (⋃ i, S i)
      ≤ ∑' p : ℕ × ℕ, ⨆ _ : (t p.1 p.2).Nonempty, ediam (t p.1 p.2) ^ d :=
        hausdorffContent_le_tsum_of_countable d hcov
    _ = ∑' i, ∑' k, ⨆ _ : (t i k).Nonempty, ediam (t i k) ^ d :=
        tsum_prod' (f := fun p : ℕ × ℕ ↦ ⨆ _ : (t p.1 p.2).Nonempty, ediam (t p.1 p.2) ^ d)
    _ ≤ ∑' i, (hausdorffContent d (S i) + η i) := tsum_le_tsum ht_sum
    _ = (∑' i, hausdorffContent d (S i)) + ∑' i, (η i : ℝ≥0∞) := tsum_add
    _ ≤ (∑' i, hausdorffContent d (S i)) + ε := add_le_add_right hη_sum.le _

/-- The empty set has zero `(n, m)`-mapping content. -/
@[simp]
theorem mappingContent_empty (n m : ℕ) {Y : Type*} [EMetricSpace Y]
    (f : EuclideanSpace ℝ (Fin (n + m)) → Y) : mappingContent n m f ∅ = 0 := by
  refine nonpos_iff_eq_zero.mp ?_
  refine (iInf_le_of_le (∅ : Set (UnitDyadicCube (n + m))) <|
    iInf_le_of_le (UnitDyadicCube.isAlmostDisjoint_empty (n + m)) <|
      iInf_le_of_le (empty_subset _) le_rfl).trans ?_
  simp

/-- Monotonicity of `mappingContent` in the subset `E`. -/
theorem mappingContent_mono {n m : ℕ} {Y : Type*} [EMetricSpace Y]
    (f : EuclideanSpace ℝ (Fin (n + m)) → Y) {E F : Set (EuclideanSpace ℝ (Fin (n + m)))}
    (hEF : E ⊆ F) : mappingContent n m f E ≤ mappingContent n m f F :=
  le_iInf fun 𝒞 ↦ le_iInf fun hdisj ↦ le_iInf fun hcov ↦
    iInf_le_of_le 𝒞 <| iInf_le_of_le hdisj <| iInf_le_of_le (hEF.trans hcov) le_rfl

/-- Upper bound on `mappingContent` from any almost-disjoint dyadic cover. -/
theorem mappingContent_le_tsum {n m : ℕ} {Y : Type*} [EMetricSpace Y]
    (f : EuclideanSpace ℝ (Fin (n + m)) → Y) {E : Set (EuclideanSpace ℝ (Fin (n + m)))}
    {𝒞 : Set (UnitDyadicCube (n + m))} (hdisj : UnitDyadicCube.IsAlmostDisjoint 𝒞)
    (hcov : E ⊆ ⋃ Q ∈ 𝒞, UnitDyadicCube.closedSet Q) :
    mappingContent n m f E ≤
      ∑' Q : 𝒞,
        hausdorffContent n (f '' UnitDyadicCube.closedSet Q.1) *
          (ENNReal.ofReal (UnitDyadicCube.side Q.1)) ^ m :=
  iInf_le_of_le 𝒞 <| iInf_le_of_le hdisj <| iInf_le_of_le hcov le_rfl

/-- Upper bound on `mappingContent` from a single dyadic cube `Q` containing `E`. -/
theorem mappingContent_le_hausdorffContent_mul_side {n m : ℕ} {Y : Type*} [EMetricSpace Y]
    (f : EuclideanSpace ℝ (Fin (n + m)) → Y) {E : Set (EuclideanSpace ℝ (Fin (n + m)))}
    {Q : UnitDyadicCube (n + m)} (hEQ : E ⊆ UnitDyadicCube.closedSet Q) :
    mappingContent n m f E ≤
      hausdorffContent n (f '' UnitDyadicCube.closedSet Q) *
        (ENNReal.ofReal (UnitDyadicCube.side Q)) ^ m := by
  have hcov :
      E ⊆ ⋃ R ∈ ({Q} : Set (UnitDyadicCube (n + m))), UnitDyadicCube.closedSet R := by
    simpa using hEQ
  refine (mappingContent_le_tsum f (UnitDyadicCube.isAlmostDisjoint_singleton Q) hcov).trans_eq ?_
  rw [tsum_fintype]
  simp

/-- Enumerating a countable family of closed dyadic cubes into `ℕ → Set`. -/
private theorem exists_nat_enum_closedSet {d : ℕ} (𝒞 : Set (UnitDyadicCube d)) :
    ∃ (e : 𝒞 → ℕ) (S : ℕ → Set (EuclideanSpace ℝ (Fin d))),
      Function.Injective e ∧
      (∀ k, S k ⊆ closedUnitCube d) ∧
      (∀ Q : 𝒞, S (e Q) = UnitDyadicCube.closedSet Q.1) ∧
      (∀ k, k ∉ range e → S k = ∅) := by
  classical
  have : Countable 𝒞 := Subtype.countable
  obtain ⟨e, he⟩ := Countable.exists_injective_nat 𝒞
  let S : ℕ → Set (EuclideanSpace ℝ (Fin d)) := fun k ↦
    if h : ∃ Q : 𝒞, e Q = k then UnitDyadicCube.closedSet (Classical.choose h).1 else ∅
  refine ⟨e, S, he, ?_, ?_, ?_⟩
  · intro k
    dsimp only [S]
    split_ifs with h
    · exact UnitDyadicCube.closedSet_subset_closedUnitCube (Classical.choose h).1
    · exact empty_subset _
  · intro Q
    have hex : ∃ R : 𝒞, e R = e Q := ⟨Q, rfl⟩
    dsimp only [S]
    rw [dite_eq_left hex, he (Classical.choose_spec hex)]
  · intro k hk
    dsimp only [S]
    exact dite_eq_right hk

/-- When `m = 0`, `(n, 0)`-mapping content on `closedUnitCube (n + 0)` equals the `n`-dimensional
Hausdorff content of the image. -/
theorem mappingContent_zero_right (n : ℕ) {Y : Type*} [EMetricSpace Y]
    (f : EuclideanSpace ℝ (Fin (n + 0)) → Y) :
    mappingContent n 0 f (closedUnitCube (n + 0)) =
      hausdorffContent n (f '' closedUnitCube (n + 0)) := by
  classical
  refine le_antisymm ?_ ?_
  · have hQ : closedUnitCube (n + 0) ⊆ UnitDyadicCube.closedSet (UnitDyadicCube.root (n + 0)) :=
      (UnitDyadicCube.closedSet_root (n + 0)).symm.subset
    simpa [UnitDyadicCube.closedSet_root] using
      mappingContent_le_hausdorffContent_mul_side (n := n) (m := 0) f hQ
  · refine le_iInf fun 𝒞 ↦ le_iInf fun _ ↦ le_iInf fun hcov ↦ ?_
    simp only [pow_zero, mul_one]
    have himg : f '' closedUnitCube (n + 0) ⊆ ⋃ Q : 𝒞, f '' UnitDyadicCube.closedSet Q.1 := by
      rintro y ⟨x, hx, rfl⟩
      obtain ⟨Q, hQ, hxQ⟩ := mem_iUnion₂.mp (hcov hx)
      exact mem_iUnion.mpr ⟨⟨Q, hQ⟩, x, hxQ, rfl⟩
    obtain ⟨e, S, he, -, hSe, hSempty⟩ := exists_nat_enum_closedSet 𝒞
    have hScov : f '' closedUnitCube (n + 0) ⊆ ⋃ k, f '' S k := by
      intro y hy
      obtain ⟨Q, hyQ⟩ := mem_iUnion.mp (himg hy)
      exact mem_iUnion.mpr ⟨e Q, by rw [hSe Q]; exact hyQ⟩
    refine (hausdorffContent_mono n hScov).trans
      ((hausdorffContent_iUnion_le n (fun k ↦ f '' S k)).trans ?_)
    have hsupp : Function.support (fun k ↦ hausdorffContent n (f '' S k)) ⊆ range e := by
      intro k hk
      rw [Function.mem_support] at hk
      by_contra hnot
      exact hk <| by rw [hSempty k hnot, image_empty, hausdorffContent_empty]
    rw [← Function.Injective.tsum_eq he hsupp]
    exact le_of_eq (tsum_congr fun Q ↦ by rw [hSe Q])

/-- Post-composition by a `1`-Lipschitz map cannot increase `mappingContent`. -/
theorem mappingContent_comp_lipschitzWith_one {n m : ℕ} {Y Z : Type*}
    [EMetricSpace Y] [EMetricSpace Z] (f : EuclideanSpace ℝ (Fin (n + m)) → Y)
    {φ : Y → Z} (hφ : LipschitzWith 1 φ) (E : Set (EuclideanSpace ℝ (Fin (n + m)))) :
    mappingContent n m (φ ∘ f) E ≤ mappingContent n m f E := by
  refine le_iInf fun 𝒞 ↦ le_iInf fun hdisj ↦ le_iInf fun hcov ↦ ?_
  refine (mappingContent_le_tsum (φ ∘ f) hdisj hcov).trans (tsum_le_tsum fun Q ↦ ?_)
  gcongr
  rw [Set.image_comp]
  simpa using hausdorffContent_image_le
    (hφ.lipschitzOnWith (s := f '' UnitDyadicCube.closedSet Q.1)) (Nat.cast_nonneg n)

/-- Post-composition by an isometry preserves `mappingContent`. -/
theorem mappingContent_comp_isometry {n m : ℕ} {Y Z : Type*}
    [EMetricSpace Y] [EMetricSpace Z] (f : EuclideanSpace ℝ (Fin (n + m)) → Y)
    {φ : Y → Z} (hφ : Isometry φ) (E : Set (EuclideanSpace ℝ (Fin (n + m)))) :
    mappingContent n m (φ ∘ f) E = mappingContent n m f E := by
  refine le_antisymm (mappingContent_comp_lipschitzWith_one f hφ.lipschitzWith E) ?_
  refine le_iInf fun 𝒞 ↦ le_iInf fun hdisj ↦ le_iInf fun hcov ↦ ?_
  refine (mappingContent_le_tsum f hdisj hcov).trans (tsum_le_tsum fun Q ↦ ?_)
  gcongr
  rw [Set.image_comp]
  refine le_iInf₂ fun t ht ↦ ?_
  refine (iInf₂_le (fun k ↦ φ ⁻¹' t k) fun x hx ↦ ?_).trans ?_
  · obtain ⟨k, hk⟩ := mem_iUnion.mp (ht (mem_image_of_mem φ hx))
    exact mem_iUnion.mpr ⟨k, hk⟩
  · refine tsum_le_tsum fun k ↦ iSup_le fun ⟨x, hx⟩ ↦ ?_
    rw [iSup_pos ⟨φ x, hx⟩]
    refine ENNReal.rpow_le_rpow ?_ (Nat.cast_nonneg n)
    refine ediam_le fun a ha b hb ↦ ?_
    rw [← hφ.edist_eq a b]
    exact edist_le_ediam_of_mem ha hb

/-- Two maps agreeing on `closedUnitCube (n + m)` have the same `mappingContent` on every set. -/
theorem mappingContent_congr {n m : ℕ} {Y : Type*} [EMetricSpace Y]
    {f g : EuclideanSpace ℝ (Fin (n + m)) → Y} (hfg : EqOn f g (closedUnitCube (n + m)))
    (E : Set (EuclideanSpace ℝ (Fin (n + m)))) :
    mappingContent n m f E = mappingContent n m g E := by
  have himg : ∀ Q : UnitDyadicCube (n + m),
      f '' UnitDyadicCube.closedSet Q = g '' UnitDyadicCube.closedSet Q := fun Q ↦
    Set.image_congr fun x hx ↦ hfg (UnitDyadicCube.closedSet_subset_closedUnitCube Q hx)
  simp only [mappingContent_def, himg]

/-- Countable subadditivity of `mappingContent`. -/
theorem mappingContent_iUnion_le {n m : ℕ} {Y : Type*} [EMetricSpace Y]
    (f : EuclideanSpace ℝ (Fin (n + m)) → Y) (E : ℕ → Set (EuclideanSpace ℝ (Fin (n + m)))) :
    mappingContent n m f (⋃ i, E i) ≤ ∑' i, mappingContent n m f (E i) := by
  classical
  refine ENNReal.le_of_forall_pos_le_add fun ε hε htop ↦ ?_
  have hfin : ∀ i, mappingContent n m f (E i) ≠ ⊤ := fun i ↦
    ne_top_of_le_ne_top htop.ne (le_tsum (fun j ↦ mappingContent n m f (E j)) i)
  obtain ⟨η, hη_pos, hη_sum⟩ := ENNReal.exists_pos_sum_of_countable
    (ENNReal.coe_ne_zero.mpr hε.ne') ℕ
  let w : UnitDyadicCube (n + m) → ℝ≥0∞ := fun Q ↦
    hausdorffContent n (f '' UnitDyadicCube.closedSet Q) *
      (ENNReal.ofReal (UnitDyadicCube.side Q)) ^ m
  have hpick : ∀ i, ∃ 𝒞 : Set (UnitDyadicCube (n + m)),
      UnitDyadicCube.IsAlmostDisjoint 𝒞 ∧ E i ⊆ ⋃ Q ∈ 𝒞, UnitDyadicCube.closedSet Q ∧
      (∑' Q : 𝒞, w Q.1) ≤ mappingContent n m f (E i) + η i := by
    intro i
    have hlt : mappingContent n m f (E i) < mappingContent n m f (E i) + η i :=
      ENNReal.lt_add_right (hfin i) (ENNReal.coe_ne_zero.mpr (hη_pos i).ne')
    rw [mappingContent_def] at hlt
    simp only [iInf_lt_iff, exists_prop] at hlt
    obtain ⟨𝒞, hdisj, hcov, hsum⟩ := hlt
    exact ⟨𝒞, hdisj, hcov, hsum.le⟩
  choose 𝒞 _ h𝒞_cov h𝒞_sum using hpick
  obtain ⟨ℳ, hℳ_sub, hℳ_disj, hℳ_cov⟩ :=
    UnitDyadicCube.exists_isAlmostDisjoint_subset_cover (⋃ i, 𝒞 i)
  have hcov_all : (⋃ i, E i) ⊆ ⋃ Q ∈ ℳ, UnitDyadicCube.closedSet Q := by
    refine (iUnion_subset fun i ↦ (h𝒞_cov i).trans ?_).trans hℳ_cov
    exact biUnion_subset_biUnion_left (subset_iUnion 𝒞 i)
  have hℳ_le : (∑' Q : ℳ, w Q.1) ≤ ∑' i, ∑' Q : 𝒞 i, w Q.1 := by
    have hrewrite : ∀ S : Set (UnitDyadicCube (n + m)),
        (∑' Q : S, w Q.1) = ∑' Q : UnitDyadicCube (n + m), if Q ∈ S then w Q else 0 := fun S ↦ by
      rw [tsum_subtype (s := S) (f := w)]
      refine tsum_congr fun Q ↦ by by_cases h : Q ∈ S <;> simp [h]
    simp_rw [hrewrite]
    rw [tsum_comm]
    refine tsum_le_tsum fun Q ↦ ?_
    by_cases hQ : Q ∈ ℳ
    · obtain ⟨i, hi⟩ := mem_iUnion.mp (hℳ_sub hQ)
      simp only [hQ, ↓reduceIte]
      calc w Q = (if Q ∈ 𝒞 i then w Q else 0) := by simp [hi]
        _ ≤ ∑' j, if Q ∈ 𝒞 j then w Q else 0 :=
            le_tsum (fun j ↦ if Q ∈ 𝒞 j then w Q else 0) i
    · simp [hQ]
  calc mappingContent n m f (⋃ i, E i)
      ≤ ∑' Q : ℳ, w Q.1 := mappingContent_le_tsum f hℳ_disj hcov_all
    _ ≤ ∑' i, ∑' Q : 𝒞 i, w Q.1 := hℳ_le
    _ ≤ ∑' i, (mappingContent n m f (E i) + η i) := tsum_le_tsum h𝒞_sum
    _ = (∑' i, mappingContent n m f (E i)) + ∑' i, (η i : ℝ≥0∞) := tsum_add
    _ ≤ (∑' i, mappingContent n m f (E i)) + ε := add_le_add_right hη_sum.le _

/-- Finite subadditivity of `mappingContent`. -/
theorem mappingContent_union_le {n m : ℕ} {Y : Type*} [EMetricSpace Y]
    (f : EuclideanSpace ℝ (Fin (n + m)) → Y) (E F : Set (EuclideanSpace ℝ (Fin (n + m)))) :
    mappingContent n m f (E ∪ F) ≤ mappingContent n m f E + mappingContent n m f F := by
  let S : ℕ → Set (EuclideanSpace ℝ (Fin (n + m))) := fun i ↦
    match i with
    | 0 => E
    | 1 => F
    | _ + 2 => ∅
  have hunion : E ∪ F = ⋃ i, S i := by
    ext x
    simp only [mem_union, mem_iUnion]
    refine ⟨fun h ↦ h.elim (fun hx ↦ ⟨0, hx⟩) (fun hx ↦ ⟨1, hx⟩), ?_⟩
    rintro ⟨_ | _ | k, hx⟩
    · exact Or.inl hx
    · exact Or.inr hx
    · exact hx.elim
  rw [hunion]
  refine (mappingContent_iUnion_le f S).trans_eq ?_
  rw [tsum_eq_sum (s := {0, 1}) fun i hi ↦ ?_]
  · simp [S]
  · match i with
    | 0 => exact absurd (by simp) hi
    | 1 => exact absurd (by simp) hi
    | _ + 2 => exact mappingContent_empty n m f

/-- For `n ≥ 1`, any constant map has vanishing `(n, m)`-mapping content on any subset of
`closedUnitCube (n + m)`. -/
theorem mappingContent_const_eq_zero {n m : ℕ} (hn : 1 ≤ n) {Y : Type*} [EMetricSpace Y]
    (c : Y) {E : Set (EuclideanSpace ℝ (Fin (n + m)))} (hE : E ⊆ closedUnitCube (n + m)) :
    mappingContent n m (fun _ ↦ c) E = 0 := by
  refine nonpos_iff_eq_zero.mp ?_
  have hQ : E ⊆ UnitDyadicCube.closedSet (UnitDyadicCube.root (n + m)) := by
    rwa [UnitDyadicCube.closedSet_root]
  refine (mappingContent_le_hausdorffContent_mul_side (n := n) (m := m) (fun _ ↦ c) hQ).trans ?_
  have himg : (fun _ : EuclideanSpace ℝ (Fin (n + m)) ↦ c) ''
      UnitDyadicCube.closedSet (UnitDyadicCube.root (n + m)) = {c} := by
    ext y
    simp only [mem_image, mem_singleton_iff]
    exact ⟨fun ⟨_, _, hy⟩ ↦ hy.symm,
      fun hy ↦ ⟨0, by rw [UnitDyadicCube.closedSet_root]; exact zero_mem_closedUnitCube _, hy.symm⟩⟩
  rw [himg]
  have h0 : hausdorffContent (n : ℝ) ({c} : Set Y) = 0 := by
    refine nonpos_iff_eq_zero.mp ?_
    have hcov : ({c} : Set Y) ⊆ ⋃ i ∈ ({0} : Finset ℕ), ({c} : Set Y) := fun _ hy ↦ by simpa
    have hle := hausdorffContent_le_sum_finset (n : ℝ) (I := ({0} : Finset ℕ))
      (U := fun _ ↦ ({c} : Set Y)) hcov
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
    simpa [ENNReal.zero_rpow_of_pos hn_pos] using hle
  simp [h0]

/-- Upper bound on `arbMappingContent` from any countable cover by subsets of `closedUnitCube`. -/
theorem arbMappingContent_le_tsum {n m : ℕ} {Y : Type*} [EMetricSpace Y]
    (f : EuclideanSpace ℝ (Fin (n + m)) → Y) {E : Set (EuclideanSpace ℝ (Fin (n + m)))}
    {S : ℕ → Set (EuclideanSpace ℝ (Fin (n + m)))} (hsub : ∀ i, S i ⊆ closedUnitCube (n + m))
    (hcov : E ⊆ ⋃ i, S i) :
    arbMappingContent n m f E ≤ ∑' i, hausdorffContent n (f '' S i) * (ediam (S i)) ^ m := by
  rw [arbMappingContent_def]
  exact (iInf_le _ S).trans ((iInf_le _ hsub).trans (iInf_le _ hcov))

/-- The empty set has zero arbitrary-cover `(n, m)`-mapping content. -/
@[simp]
theorem arbMappingContent_empty (n m : ℕ) {Y : Type*} [EMetricSpace Y]
    (f : EuclideanSpace ℝ (Fin (n + m)) → Y) : arbMappingContent n m f ∅ = 0 := by
  refine nonpos_iff_eq_zero.mp ?_
  refine (arbMappingContent_le_tsum f (S := fun _ ↦ ∅) (fun _ ↦ empty_subset _)
    (empty_subset _)).trans ?_
  simp

/-- Monotonicity of `arbMappingContent` in the subset `E`. -/
theorem arbMappingContent_mono {n m : ℕ} {Y : Type*} [EMetricSpace Y]
    (f : EuclideanSpace ℝ (Fin (n + m)) → Y) {E F : Set (EuclideanSpace ℝ (Fin (n + m)))}
    (hEF : E ⊆ F) : arbMappingContent n m f E ≤ arbMappingContent n m f F :=
  le_iInf fun _ ↦ le_iInf fun hsub ↦ le_iInf fun hcov ↦
    arbMappingContent_le_tsum f hsub (hEF.trans hcov)

/-- Post-composition by a `1`-Lipschitz map cannot increase `arbMappingContent`. -/
theorem arbMappingContent_comp_lipschitzWith_one {n m : ℕ} {Y Z : Type*}
    [EMetricSpace Y] [EMetricSpace Z] (f : EuclideanSpace ℝ (Fin (n + m)) → Y)
    {φ : Y → Z} (hφ : LipschitzWith 1 φ) (E : Set (EuclideanSpace ℝ (Fin (n + m)))) :
    arbMappingContent n m (φ ∘ f) E ≤ arbMappingContent n m f E := by
  refine le_iInf fun S ↦ le_iInf fun hsub ↦ le_iInf fun hcov ↦ ?_
  refine (arbMappingContent_le_tsum (φ ∘ f) hsub hcov).trans (tsum_le_tsum fun i ↦ ?_)
  gcongr
  rw [Set.image_comp]
  simpa using hausdorffContent_image_le (hφ.lipschitzOnWith (s := f '' S i)) (Nat.cast_nonneg n)

/-- Two maps agreeing on `closedUnitCube (n + m)` have the same `arbMappingContent` on every set. -/
theorem arbMappingContent_congr {n m : ℕ} {Y : Type*} [EMetricSpace Y]
    {f g : EuclideanSpace ℝ (Fin (n + m)) → Y} (hfg : EqOn f g (closedUnitCube (n + m)))
    (E : Set (EuclideanSpace ℝ (Fin (n + m)))) :
    arbMappingContent n m f E = arbMappingContent n m g E := by
  refine le_antisymm ?_ ?_ <;> refine le_iInf fun S ↦ le_iInf fun hsub ↦ le_iInf fun hcov ↦ ?_
  · refine (arbMappingContent_le_tsum f hsub hcov).trans_eq ?_
    exact tsum_congr fun i ↦ by rw [Set.image_congr fun x hx ↦ hfg (hsub i hx)]
  · refine (arbMappingContent_le_tsum g hsub hcov).trans_eq ?_
    exact tsum_congr fun i ↦ by rw [Set.image_congr fun x hx ↦ (hfg (hsub i hx)).symm]

/-- Comparison between arbitrary-cover mapping content and dyadic mapping content:
$\hat{\mathcal{H}}^{n,m}_\infty(f, E) \le (\sqrt{n+m})^m \mathcal{H}^{n,m}_\infty(f, E)$. -/
theorem arbMappingContent_le_mappingContent (n m : ℕ) {Y : Type*} [EMetricSpace Y]
    (f : EuclideanSpace ℝ (Fin (n + m)) → Y) (E : Set (EuclideanSpace ℝ (Fin (n + m)))) :
    arbMappingContent n m f E ≤
      (ENNReal.ofReal (Real.sqrt (n + m))) ^ m * mappingContent n m f E := by
  classical
  rw [mappingContent_def]
  set c : ℝ≥0∞ := (ENNReal.ofReal (Real.sqrt (n + m))) ^ m
  have hc_top : c ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  rcases eq_or_ne c 0 with hc0 | hc_pos
  · have hm_pos : 0 < m := by
      by_contra h0
      have hm0 : m = 0 := by omega
      simp [c, hm0] at hc0
    have hsqrt_pos : 0 < Real.sqrt (n + m : ℝ) := Real.sqrt_pos.mpr (by positivity)
    have : c ≠ 0 := pow_ne_zero m (ENNReal.ofReal_pos.mpr hsqrt_pos).ne'
    exact absurd hc0 this
  · simp only [ENNReal.mul_iInf_of_ne hc_pos hc_top]
    refine le_iInf fun 𝒞 ↦ le_iInf fun _ ↦ le_iInf fun hcov ↦ ?_
    obtain ⟨e, S, he, hS_sub, hSe, hSempty⟩ := exists_nat_enum_closedSet 𝒞
    have hS_cov : E ⊆ ⋃ k, S k := by
      intro x hx
      obtain ⟨Q, hQ, hxQ⟩ := mem_iUnion₂.mp (hcov hx)
      exact mem_iUnion.mpr ⟨e ⟨Q, hQ⟩, by rw [hSe ⟨Q, hQ⟩]; exact hxQ⟩
    refine (arbMappingContent_le_tsum f hS_sub hS_cov).trans ?_
    rw [← ENNReal.tsum_mul_left]
    have hsupp : Function.support
        (fun k ↦ hausdorffContent n (f '' S k) * (ediam (S k)) ^ m) ⊆ range e := by
      intro k hk
      rw [Function.mem_support] at hk
      by_contra hnot
      exact hk (by rw [hSempty k hnot, image_empty]; simp)
    rw [← Function.Injective.tsum_eq he hsupp]
    refine tsum_le_tsum fun Q ↦ ?_
    rw [hSe Q]
    have hdiam : ediam (UnitDyadicCube.closedSet Q.1) ≤
        ENNReal.ofReal (Real.sqrt (n + m)) * ENNReal.ofReal (UnitDyadicCube.side Q.1) := by
      have hle := UnitDyadicCube.ediam_closedSet_le Q.1
      have hcast : ((n + m : ℕ) : ℝ) = (n : ℝ) + (m : ℝ) := by push_cast; rfl
      rwa [hcast, ENNReal.ofReal_mul (Real.sqrt_nonneg _)] at hle
    calc hausdorffContent n (f '' UnitDyadicCube.closedSet Q.1) *
            (ediam (UnitDyadicCube.closedSet Q.1)) ^ m
        ≤ hausdorffContent n (f '' UnitDyadicCube.closedSet Q.1) *
            (ENNReal.ofReal (Real.sqrt (n + m)) *
              ENNReal.ofReal (UnitDyadicCube.side Q.1)) ^ m := by gcongr
      _ = c * (hausdorffContent n (f '' UnitDyadicCube.closedSet Q.1) *
            (ENNReal.ofReal (UnitDyadicCube.side Q.1)) ^ m) := by
          rw [mul_pow]; dsimp only [c]; ac_rfl

end MappingContent

/-! ### Part 3: Metric Derivative Deviation -/

section MetricDerivDev

/-- The metric derivative deviation $\mathrm{md}_f(c Q)$ of `f : EuclideanSpace ℝ (Fin d) → Y`
on `UnitDyadicCube.closedDilate c Q ∩ closedUnitCube d`,
normalized by `c * UnitDyadicCube.side Q`. -/
noncomputable def metricDerivDev {d : ℕ} {Y : Type*} [PseudoMetricSpace Y]
    (f : EuclideanSpace ℝ (Fin d) → Y) (c : ℝ) (Q : UnitDyadicCube d) : ℝ≥0∞ :=
  (ENNReal.ofReal (c * UnitDyadicCube.side Q))⁻¹ *
    ⨅ N : Seminorm ℝ (EuclideanSpace ℝ (Fin d)),
      ⨆ x ∈ UnitDyadicCube.closedDilate c Q ∩ closedUnitCube d,
        ⨆ y ∈ UnitDyadicCube.closedDilate c Q ∩ closedUnitCube d,
          ENNReal.ofReal |dist (f x) (f y) - N (x - y)|

/-- Definitional unfolding of `PaperLib.MeasureTheory.metricDerivDev`. -/
theorem metricDerivDev_def {d : ℕ} {Y : Type*} [PseudoMetricSpace Y]
    (f : EuclideanSpace ℝ (Fin d) → Y) (c : ℝ) (Q : UnitDyadicCube d) :
    metricDerivDev f c Q =
      (ENNReal.ofReal (c * UnitDyadicCube.side Q))⁻¹ *
        ⨅ N : Seminorm ℝ (EuclideanSpace ℝ (Fin d)),
          ⨆ x ∈ UnitDyadicCube.closedDilate c Q ∩ closedUnitCube d,
            ⨆ y ∈ UnitDyadicCube.closedDilate c Q ∩ closedUnitCube d,
              ENNReal.ofReal |dist (f x) (f y) - N (x - y)| := by rfl

private theorem exists_seminorm_of_dev_lt {d : ℕ} {Y : Type*} [PseudoMetricSpace Y]
    {f : EuclideanSpace ℝ (Fin d) → Y} {c η : ℝ} (hc : 0 < c) {Q : UnitDyadicCube d}
    {S : Set (EuclideanSpace ℝ (Fin d))}
    (h : (ENNReal.ofReal (c * UnitDyadicCube.side Q))⁻¹ *
        ⨅ N : Seminorm ℝ (EuclideanSpace ℝ (Fin d)),
          ⨆ x ∈ S, ⨆ y ∈ S, ENNReal.ofReal |dist (f x) (f y) - N (x - y)| <
      ENNReal.ofReal η) :
    ∃ N : Seminorm ℝ (EuclideanSpace ℝ (Fin d)),
      ∀ x ∈ S, ∀ y ∈ S,
        |dist (f x) (f y) - N (x - y)| < η * (c * UnitDyadicCube.side Q) := by
  have hcQ_pos : 0 < c * UnitDyadicCube.side Q := mul_pos hc (UnitDyadicCube.side_pos Q)
  have hcQ_ne0 : ENNReal.ofReal (c * UnitDyadicCube.side Q) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr hcQ_pos).ne'
  have hcQ_top : ENNReal.ofReal (c * UnitDyadicCube.side Q) ≠ ⊤ := ENNReal.ofReal_ne_top
  have hη_pos : 0 < η := by
    by_contra hle
    push Not at hle
    rw [ENNReal.ofReal_of_nonpos hle] at h
    exact not_lt_zero h
  have hlt : (⨅ N : Seminorm ℝ (EuclideanSpace ℝ (Fin d)),
      ⨆ x ∈ S, ⨆ y ∈ S, ENNReal.ofReal |dist (f x) (f y) - N (x - y)|) <
      ENNReal.ofReal (η * (c * UnitDyadicCube.side Q)) := by
    rw [ENNReal.ofReal_mul hη_pos.le]
    have hmul := ENNReal.mul_lt_mul_left hcQ_ne0 hcQ_top h
    rwa [mul_comm _ (ENNReal.ofReal (c * UnitDyadicCube.side Q)), ← mul_assoc,
      ENNReal.mul_inv_cancel hcQ_ne0 hcQ_top, one_mul] at hmul
  rw [iInf_lt_iff] at hlt
  obtain ⟨N, hN⟩ := hlt
  refine ⟨N, fun x hx y hy ↦ ?_⟩
  have hxy : ENNReal.ofReal |dist (f x) (f y) - N (x - y)| <
      ENNReal.ofReal (η * (c * UnitDyadicCube.side Q)) := by
    have h1 : ENNReal.ofReal |dist (f x) (f y) - N (x - y)| ≤
        ⨆ y' ∈ S, ENNReal.ofReal |dist (f x) (f y') - N (x - y')| :=
      le_iSup₂_of_le y hy le_rfl
    have h2 : (⨆ y' ∈ S, ENNReal.ofReal |dist (f x) (f y') - N (x - y')|) ≤
        ⨆ x' ∈ S, ⨆ y' ∈ S, ENNReal.ofReal |dist (f x') (f y') - N (x' - y')| :=
      le_iSup₂_of_le x hx le_rfl
    exact (h1.trans h2).trans_lt hN
  exact (ENNReal.ofReal_lt_ofReal_iff (mul_pos hη_pos hcQ_pos)).mp hxy

/-- Extracting an approximating seminorm from `metricDerivDev f c Q < ENNReal.ofReal η` when
`0 < c`. -/
theorem exists_seminorm_of_metricDerivDev_lt {d : ℕ} {Y : Type*} [PseudoMetricSpace Y]
    {f : EuclideanSpace ℝ (Fin d) → Y} {c η : ℝ} (hc : 0 < c) {Q : UnitDyadicCube d}
    (h : metricDerivDev f c Q < ENNReal.ofReal η) :
    ∃ N : Seminorm ℝ (EuclideanSpace ℝ (Fin d)),
      ∀ x ∈ UnitDyadicCube.closedDilate c Q ∩ closedUnitCube d,
        ∀ y ∈ UnitDyadicCube.closedDilate c Q ∩ closedUnitCube d,
          |dist (f x) (f y) - N (x - y)| < η * (c * UnitDyadicCube.side Q) :=
  exists_seminorm_of_dev_lt hc h

/-- The unclipped Euclidean metric derivative deviation $\mathrm{md}_f(c Q)$ of
`f : EuclideanSpace ℝ (Fin d) → Y` over the full concentric dilate
`UnitDyadicCube.closedDilate c Q`, normalized by `c * UnitDyadicCube.side Q`. -/
noncomputable def euclideanMetricDerivDev {d : ℕ} {Y : Type*} [PseudoMetricSpace Y]
    (f : EuclideanSpace ℝ (Fin d) → Y) (c : ℝ) (Q : UnitDyadicCube d) : ℝ≥0∞ :=
  (ENNReal.ofReal (c * UnitDyadicCube.side Q))⁻¹ *
    ⨅ N : Seminorm ℝ (EuclideanSpace ℝ (Fin d)),
      ⨆ x ∈ UnitDyadicCube.closedDilate c Q,
        ⨆ y ∈ UnitDyadicCube.closedDilate c Q,
          ENNReal.ofReal |dist (f x) (f y) - N (x - y)|

/-- Definitional unfolding of `PaperLib.MeasureTheory.euclideanMetricDerivDev`. -/
theorem euclideanMetricDerivDev_def {d : ℕ} {Y : Type*} [PseudoMetricSpace Y]
    (f : EuclideanSpace ℝ (Fin d) → Y) (c : ℝ) (Q : UnitDyadicCube d) :
    euclideanMetricDerivDev f c Q =
      (ENNReal.ofReal (c * UnitDyadicCube.side Q))⁻¹ *
        ⨅ N : Seminorm ℝ (EuclideanSpace ℝ (Fin d)),
          ⨆ x ∈ UnitDyadicCube.closedDilate c Q,
            ⨆ y ∈ UnitDyadicCube.closedDilate c Q,
              ENNReal.ofReal |dist (f x) (f y) - N (x - y)| := by rfl

/-- The cube-clipped metric derivative deviation is bounded above by the unclipped Euclidean metric
derivative deviation. -/
theorem metricDerivDev_le_euclideanMetricDerivDev {d : ℕ} {Y : Type*} [PseudoMetricSpace Y]
    (f : EuclideanSpace ℝ (Fin d) → Y) (c : ℝ) (Q : UnitDyadicCube d) :
    metricDerivDev f c Q ≤ euclideanMetricDerivDev f c Q := by
  rw [metricDerivDev_def, euclideanMetricDerivDev_def]
  refine mul_le_mul_of_nonneg_left (le_iInf fun N ↦ iInf_le_of_le N ?_) zero_le
  exact iSup₂_le fun x hx ↦ iSup₂_le fun y hy ↦
    le_iSup₂_of_le x hx.1 (le_iSup₂_of_le y hy.1 le_rfl)

/-- Extracting an approximating seminorm on `UnitDyadicCube.closedDilate c Q` from
`euclideanMetricDerivDev f c Q < ENNReal.ofReal η` when `0 < c`. -/
theorem exists_seminorm_of_euclideanMetricDerivDev_lt {d : ℕ} {Y : Type*} [PseudoMetricSpace Y]
    {f : EuclideanSpace ℝ (Fin d) → Y} {c η : ℝ} (hc : 0 < c) {Q : UnitDyadicCube d}
    (h : euclideanMetricDerivDev f c Q < ENNReal.ofReal η) :
    ∃ N : Seminorm ℝ (EuclideanSpace ℝ (Fin d)),
      ∀ x ∈ UnitDyadicCube.closedDilate c Q, ∀ y ∈ UnitDyadicCube.closedDilate c Q,
        |dist (f x) (f y) - N (x - y)| < η * (c * UnitDyadicCube.side Q) :=
  exists_seminorm_of_dev_lt hc h

end MetricDerivDev

/-! ### Part 4: Hard Sard Pairs and Sets -/

section HardSard

/-- Left coordinate projection `EuclideanSpace ℝ (Fin (n + m)) → EuclideanSpace ℝ (Fin n)`. -/
@[expose] def splitLeft (n m : ℕ) (x : EuclideanSpace ℝ (Fin (n + m))) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i ↦ x (Fin.castAdd m i)

/-- Definitional unfolding of `PaperLib.MeasureTheory.splitLeft`. -/
theorem splitLeft_def (n m : ℕ) (x : EuclideanSpace ℝ (Fin (n + m))) :
    splitLeft n m x = WithLp.toLp 2 fun i ↦ x (Fin.castAdd m i) := rfl

@[simp, grind =]
theorem splitLeft_apply (n m : ℕ) (x : EuclideanSpace ℝ (Fin (n + m))) (i : Fin n) :
    splitLeft n m x i = x (Fin.castAdd m i) := rfl

/-- Right coordinate projection `EuclideanSpace ℝ (Fin (n + m)) → EuclideanSpace ℝ (Fin m)`. -/
@[expose] def splitRight (n m : ℕ) (x : EuclideanSpace ℝ (Fin (n + m))) :
    EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 fun j ↦ x (Fin.natAdd n j)

/-- Definitional unfolding of `PaperLib.MeasureTheory.splitRight`. -/
theorem splitRight_def (n m : ℕ) (x : EuclideanSpace ℝ (Fin (n + m))) :
    splitRight n m x = WithLp.toLp 2 fun j ↦ x (Fin.natAdd n j) := rfl

@[simp, grind =]
theorem splitRight_apply (n m : ℕ) (x : EuclideanSpace ℝ (Fin (n + m))) (j : Fin m) :
    splitRight n m x j = x (Fin.natAdd n j) := rfl

/-- Pythagorean identity for `splitLeft` and `splitRight`. -/
theorem dist_sq_eq_splitLeft_add_splitRight (n m : ℕ)
    (x y : EuclideanSpace ℝ (Fin (n + m))) :
    dist x y ^ 2 = dist (splitLeft n m x) (splitLeft n m y) ^ 2 +
      dist (splitRight n m x) (splitRight n m y) ^ 2 := by
  rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq, EuclideanSpace.dist_eq,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    Fin.sum_univ_add]
  rfl

/-- `splitLeft n m` is `1`-Lipschitz. -/
theorem lipschitzWith_splitLeft (n m : ℕ) : LipschitzWith 1 (splitLeft n m) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [NNReal.coe_one, one_mul]
  have hsq : dist (splitLeft n m x) (splitLeft n m y) ^ 2 ≤ dist x y ^ 2 := by
    rw [dist_sq_eq_splitLeft_add_splitRight]
    linarith [sq_nonneg (dist (splitRight n m x) (splitRight n m y))]
  exact le_of_sq_le_sq hsq dist_nonneg

/-- `splitRight n m` is `1`-Lipschitz. -/
theorem lipschitzWith_splitRight (n m : ℕ) : LipschitzWith 1 (splitRight n m) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [NNReal.coe_one, one_mul]
  have hsq : dist (splitRight n m x) (splitRight n m y) ^ 2 ≤ dist x y ^ 2 := by
    rw [dist_sq_eq_splitLeft_add_splitRight]
    linarith [sq_nonneg (dist (splitLeft n m x) (splitLeft n m y))]
  exact le_of_sq_le_sq hsq dist_nonneg

/-- `(E, g)` is a `C`-Hard Sard pair for `f : EuclideanSpace ℝ (Fin (n + m)) → Y` if
`E ⊆ [0, 1]^{n+m}`, `g` is a globally `C`-bi-Lipschitz homeomorphism of `ℝ^{n+m}`,
`f ∘ g⁻¹` has fibers aligned with the `splitLeft` coordinates on `g '' E`, and
`p ↦ (f (g.symm p), splitRight n m p)` is `C`-bi-Lipschitz on `g '' E`. -/
@[expose] def IsHardSardPairWith (n m : ℕ) {Y : Type*} [PseudoMetricSpace Y]
    (f : EuclideanSpace ℝ (Fin (n + m)) → Y) (C : ℝ≥0)
    (E : Set (EuclideanSpace ℝ (Fin (n + m))))
    (g : EuclideanSpace ℝ (Fin (n + m)) ≃ₜ EuclideanSpace ℝ (Fin (n + m))) : Prop :=
  E ⊆ closedUnitCube (n + m) ∧
    LipschitzWith C g ∧
    LipschitzWith C g.symm ∧
    (∀ p ∈ g '' E, ∀ q ∈ g '' E,
      f (g.symm p) = f (g.symm q) ↔ splitLeft n m p = splitLeft n m q) ∧
    LipschitzOnWith C (fun p ↦ (f (g.symm p), splitRight n m p)) (g '' E) ∧
    AntilipschitzWith C ((g '' E).domRestrict fun p ↦ (f (g.symm p), splitRight n m p))

/-- Definitional unfolding of `PaperLib.MeasureTheory.IsHardSardPairWith`. -/
theorem isHardSardPairWith_def (n m : ℕ) {Y : Type*} [PseudoMetricSpace Y]
    (f : EuclideanSpace ℝ (Fin (n + m)) → Y) (C : ℝ≥0)
    (E : Set (EuclideanSpace ℝ (Fin (n + m))))
    (g : EuclideanSpace ℝ (Fin (n + m)) ≃ₜ EuclideanSpace ℝ (Fin (n + m))) :
    IsHardSardPairWith n m f C E g =
      (E ⊆ closedUnitCube (n + m) ∧
        LipschitzWith C g ∧
        LipschitzWith C g.symm ∧
        (∀ p ∈ g '' E, ∀ q ∈ g '' E,
          f (g.symm p) = f (g.symm q) ↔ splitLeft n m p = splitLeft n m q) ∧
        LipschitzOnWith C (fun p ↦ (f (g.symm p), splitRight n m p)) (g '' E) ∧
        AntilipschitzWith C ((g '' E).domRestrict fun p ↦ (f (g.symm p), splitRight n m p))) :=
  rfl

/-- `E` is a `C`-Hard Sard set for `f` if there exists a homeomorphism `g` making `(E, g)` a
`C`-Hard Sard pair for `f`. -/
@[expose] def IsHardSardSetWith (n m : ℕ) {Y : Type*} [PseudoMetricSpace Y]
    (f : EuclideanSpace ℝ (Fin (n + m)) → Y) (C : ℝ≥0)
    (E : Set (EuclideanSpace ℝ (Fin (n + m)))) : Prop :=
  ∃ g, IsHardSardPairWith n m f C E g

/-- Definitional unfolding of `PaperLib.MeasureTheory.IsHardSardSetWith`. -/
theorem isHardSardSetWith_def (n m : ℕ) {Y : Type*} [PseudoMetricSpace Y]
    (f : EuclideanSpace ℝ (Fin (n + m)) → Y) (C : ℝ≥0)
    (E : Set (EuclideanSpace ℝ (Fin (n + m)))) :
    IsHardSardSetWith n m f C E = ∃ g, IsHardSardPairWith n m f C E g := rfl

/-- `E` is a Hard Sard set for `f` if it is a `C`-Hard Sard set for some `C : ℝ≥0`. -/
def IsHardSardSet (n m : ℕ) {Y : Type*} [PseudoMetricSpace Y]
    (f : EuclideanSpace ℝ (Fin (n + m)) → Y)
    (E : Set (EuclideanSpace ℝ (Fin (n + m)))) : Prop :=
  ∃ C : ℝ≥0, IsHardSardSetWith n m f C E

/-- Definitional unfolding of `PaperLib.MeasureTheory.IsHardSardSet`. -/
theorem isHardSardSet_def (n m : ℕ) {Y : Type*} [PseudoMetricSpace Y]
    (f : EuclideanSpace ℝ (Fin (n + m)) → Y)
    (E : Set (EuclideanSpace ℝ (Fin (n + m)))) :
    IsHardSardSet n m f E = ∃ C : ℝ≥0, IsHardSardSetWith n m f C E := by rfl

/-- Canonical benchmark witness: for the coordinate projection `splitLeft n m`, the full closed
unit cube `closedUnitCube (n + m)` paired with `Homeomorph.refl _` is a `2`-Hard Sard pair. -/
theorem isHardSardPairWith_splitLeft (n m : ℕ) :
    IsHardSardPairWith n m (splitLeft n m) 2 (closedUnitCube (n + m)) (Homeomorph.refl _) := by
  refine ⟨Subset.rfl, LipschitzWith.id.weaken (by norm_num),
    LipschitzWith.id.weaken (by norm_num), fun p _ q _ ↦ Iff.rfl, ?_, ?_⟩
  · have hlip : LipschitzWith (2 : ℝ≥0)
        (fun p : EuclideanSpace ℝ (Fin (n + m)) ↦ (splitLeft n m p, splitRight n m p)) := by
      refine LipschitzWith.of_dist_le_mul fun p q ↦ ?_
      rw [Prod.dist_eq]
      have h1 : dist (splitLeft n m p) (splitLeft n m q) ≤ dist p q := by
        simpa using (lipschitzWith_splitLeft n m).dist_le_mul p q
      have h2 : dist (splitRight n m p) (splitRight n m q) ≤ dist p q := by
        simpa using (lipschitzWith_splitRight n m).dist_le_mul p q
      have hmax : max (dist (splitLeft n m p) (splitLeft n m q))
          (dist (splitRight n m p) (splitRight n m q)) ≤ dist p q := max_le h1 h2
      calc max (dist (splitLeft n m p) (splitLeft n m q))
              (dist (splitRight n m p) (splitRight n m q))
          ≤ dist p q := hmax
        _ ≤ (2 : ℝ≥0) * dist p q := by
            norm_cast; linarith [dist_nonneg (x := p) (y := q)]
    exact hlip.lipschitzOnWith
  · refine AntilipschitzWith.of_le_mul_dist fun p q ↦ ?_
    change dist p.1 q.1 ≤ (2 : ℝ≥0) * dist (splitLeft n m p.1, splitRight n m p.1)
      (splitLeft n m q.1, splitRight n m q.1)
    rw [Prod.dist_eq]
    set M := max (dist (splitLeft n m p.1) (splitLeft n m q.1))
      (dist (splitRight n m p.1) (splitRight n m q.1))
    have hM_nonneg : 0 ≤ M := le_max_of_le_left dist_nonneg
    have hsq : dist p.1 q.1 ^ 2 ≤ ((2 : ℝ) * M) ^ 2 := by
      rw [dist_sq_eq_splitLeft_add_splitRight]
      have h1 : dist (splitLeft n m p.1) (splitLeft n m q.1) ^ 2 ≤ M ^ 2 :=
        sq_le_sq' (by linarith [dist_nonneg (x := splitLeft n m p.1) (y := splitLeft n m q.1)])
          (le_max_left _ _)
      have h2 : dist (splitRight n m p.1) (splitRight n m q.1) ^ 2 ≤ M ^ 2 :=
        sq_le_sq' (by linarith [dist_nonneg (x := splitRight n m p.1) (y := splitRight n m q.1)])
          (le_max_right _ _)
      nlinarith
    exact le_of_sq_le_sq hsq (by positivity)

/-- Canonical benchmark witness: `closedUnitCube (n + m)` is a Hard Sard set for `splitLeft n m`. -/
theorem isHardSardSet_splitLeft (n m : ℕ) :
    IsHardSardSet n m (splitLeft n m) (closedUnitCube (n + m)) :=
  ⟨2, Homeomorph.refl _, isHardSardPairWith_splitLeft n m⟩

end HardSard

end PaperLib.MeasureTheory

/-! ### Part 5: Metric Tree Factorization and Gromov--Hausdorff Mapping Distance -/

namespace PaperLib.Metric

open _root_.Metric

section TreeFactorization

universe u v

/-- A map `f : X → Y` factors through a metric tree by `L`-Lipschitz maps if there exist a metric
tree `T : Type (max u v)` and `L`-Lipschitz maps `g : X → T` and `h : T → Y` with `f = h ∘ g`. -/
@[expose] def FactorsThroughTreeWith {X : Type u} {Y : Type v}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] (L : ℝ≥0) (f : X → Y) : Prop :=
  ∃ (T : Type (max u v)) (_ : MetricSpace T) (_ : IsRealTree T)
    (g : X → T) (h : T → Y), LipschitzWith L g ∧ LipschitzWith L h ∧ f = h ∘ g

/-- Definitional unfolding of `PaperLib.Metric.FactorsThroughTreeWith`. -/
theorem factorsThroughTreeWith_def {X : Type u} {Y : Type v}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] (L : ℝ≥0) (f : X → Y) :
    FactorsThroughTreeWith L f =
      ∃ (T : Type (max u v)) (_ : MetricSpace T) (_ : IsRealTree T)
        (g : X → T) (h : T → Y), LipschitzWith L g ∧ LipschitzWith L h ∧ f = h ∘ g := rfl

/-- A map `f : X → Y` factors through a metric tree if there exist a metric tree
`T : Type (max u v)` and Lipschitz maps `g : X → T` and `h : T → Y` with `f = h ∘ g`. -/
@[expose] def FactorsThroughTree {X : Type u} {Y : Type v}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] (f : X → Y) : Prop :=
  ∃ (T : Type (max u v)) (_ : MetricSpace T) (_ : IsRealTree T)
    (g : X → T) (h : T → Y) (Lg Lh : ℝ≥0), LipschitzWith Lg g ∧ LipschitzWith Lh h ∧ f = h ∘ g

/-- Definitional unfolding of `PaperLib.Metric.FactorsThroughTree`. -/
theorem factorsThroughTree_def {X : Type u} {Y : Type v}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] (f : X → Y) :
    FactorsThroughTree f =
      ∃ (T : Type (max u v)) (_ : MetricSpace T) (_ : IsRealTree T)
        (g : X → T) (h : T → Y) (Lg Lh : ℝ≥0),
        LipschitzWith Lg g ∧ LipschitzWith Lh h ∧ f = h ∘ g := rfl

/-- Forgetting the uniform Lipschitz constant turns `FactorsThroughTreeWith` into
`FactorsThroughTree`. -/
theorem FactorsThroughTreeWith.factorsThroughTree {X : Type u} {Y : Type v}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] {L : ℝ≥0} {f : X → Y}
    (hf : FactorsThroughTreeWith L f) : FactorsThroughTree f := by
  obtain ⟨T, instT, htree, g, h, hg, hh, hcomp⟩ := hf
  exact ⟨T, instT, htree, g, h, L, L, hg, hh, hcomp⟩

/-- Post-composition by a `1`-Lipschitz map preserves `FactorsThroughTreeWith L` (when `Y` and `Z`
share the same universe). -/
theorem FactorsThroughTreeWith.comp_lipschitzWith_one {X : Type u} {Y Z : Type v}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] [PseudoMetricSpace Z] {L : ℝ≥0}
    {f : X → Y} (hf : FactorsThroughTreeWith L f) {φ : Y → Z} (hφ : LipschitzWith 1 φ) :
    FactorsThroughTreeWith L (φ ∘ f) := by
  obtain ⟨T, instT, htree, g, h, hg, hh, rfl⟩ := hf
  let _ := instT
  refine ⟨T, instT, htree, g, φ ∘ h, hg, ?_, rfl⟩
  simpa using hφ.comp hh

/-- Post-composition by any Lipschitz map preserves `FactorsThroughTree` (when `Y` and `Z` share
the same universe). -/
theorem FactorsThroughTree.comp_lipschitzWith {X : Type u} {Y Z : Type v}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] [PseudoMetricSpace Z] {K : ℝ≥0}
    {f : X → Y} (hf : FactorsThroughTree f) {φ : Y → Z} (hφ : LipschitzWith K φ) :
    FactorsThroughTree (φ ∘ f) := by
  obtain ⟨T, instT, htree, g, h, Lg, Lh, hg, hh, rfl⟩ := hf
  let _ := instT
  exact ⟨T, instT, htree, g, φ ∘ h, Lg, K * Lh, hg, hφ.comp hh, rfl⟩

/-- Every constant map factors through the one-point metric tree `PUnit` by `L`-Lipschitz maps. -/
theorem factorsThroughTreeWith_const {X : Type u} {Y : Type v}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] (L : ℝ≥0) (c : Y) :
    FactorsThroughTreeWith L (fun _ : X ↦ c) :=
  ⟨PUnit.{max u v + 1}, inferInstance, inferInstance, fun _ ↦ PUnit.unit, fun _ ↦ c,
    (LipschitzWith.const PUnit.unit).weaken zero_le,
    (LipschitzWith.const c).weaken zero_le, rfl⟩

end TreeFactorization

section MappingDistance

/-- Gromov--Hausdorff `ℓ^∞` mapping distance `< ε` on a subset `S ⊆ X`: there exist isometric
embeddings `ιY : Y → ℓ^∞(ℕ, ℝ)` and `ιZ : Z → ℓ^∞(ℕ, ℝ)` and a uniform margin `r < ε` such that
`dist (ιY (f x)) (ιZ (g x)) ≤ r` for all `x ∈ S`. -/
def MappingDistLt {X Y Z : Type*} [MetricSpace Y] [MetricSpace Z]
    (S : Set X) (f : X → Y) (g : X → Z) (ε : ℝ) : Prop :=
  ∃ (ιY : Y → ℓ^∞(ℕ, ℝ)) (ιZ : Z → ℓ^∞(ℕ, ℝ)),
    Isometry ιY ∧ Isometry ιZ ∧ ∃ r < ε, ∀ x ∈ S, dist (ιY (f x)) (ιZ (g x)) ≤ r

/-- Definitional unfolding of `PaperLib.Metric.MappingDistLt`. -/
theorem mappingDistLt_def {X Y Z : Type*} [MetricSpace Y] [MetricSpace Z]
    (S : Set X) (f : X → Y) (g : X → Z) (ε : ℝ) :
    MappingDistLt S f g ε =
      (∃ (ιY : Y → ℓ^∞(ℕ, ℝ)) (ιZ : Z → ℓ^∞(ℕ, ℝ)),
        Isometry ιY ∧ Isometry ιZ ∧ ∃ r < ε, ∀ x ∈ S, dist (ιY (f x)) (ιZ (g x)) ≤ r) := by rfl

/-- Symmetry of `PaperLib.Metric.MappingDistLt`. -/
theorem MappingDistLt.symm {X Y Z : Type*} [MetricSpace Y] [MetricSpace Z]
    {S : Set X} {f : X → Y} {g : X → Z} {ε : ℝ} (h : MappingDistLt S f g ε) :
    MappingDistLt S g f ε := by
  obtain ⟨ιY, ιZ, hY, hZ, r, hr, hdist⟩ := h
  exact ⟨ιZ, ιY, hZ, hY, r, hr, fun x hx ↦ by rw [dist_comm]; exact hdist x hx⟩

/-- Monotonicity of `PaperLib.Metric.MappingDistLt` in the threshold `ε` and antimonotonicity
in `S`. -/
theorem MappingDistLt.mono {X Y Z : Type*} [MetricSpace Y] [MetricSpace Z]
    {S₁ S₂ : Set X} {f : X → Y} {g : X → Z} {ε₁ ε₂ : ℝ} (h : MappingDistLt S₂ f g ε₁)
    (hS : S₁ ⊆ S₂) (hε : ε₁ ≤ ε₂) : MappingDistLt S₁ f g ε₂ := by
  obtain ⟨ιY, ιZ, hY, hZ, r, hr, hdist⟩ := h
  exact ⟨ιY, ιZ, hY, hZ, r, hr.trans_le hε, fun x hx ↦ hdist x (hS hx)⟩

/-- For maps already valued in `ℓ^∞(ℕ, ℝ)`, a uniform bound `≤ r < ε` implies `MappingDistLt`. -/
theorem MappingDistLt.of_dist_lt {X : Type*} {S : Set X}
    {f g : X → ℓ^∞(ℕ, ℝ)} {r ε : ℝ} (hr : r < ε) (hdist : ∀ x ∈ S, dist (f x) (g x) ≤ r) :
    MappingDistLt S f g ε :=
  ⟨id, id, isometry_id, isometry_id, r, hr, hdist⟩

/-- On a compact nonempty set `S` with `f, g` continuous on `S`, `MappingDistLt S f g ε` is
equivalent to the existence of isometric embeddings into `ℓ^∞(ℕ, ℝ)` with pointwise strict bound
`dist (ιY (f x)) (ιZ (g x)) < ε` for all `x ∈ S`. -/
theorem mappingDistLt_iff_forall_lt_of_isCompact {X Y Z : Type*}
    [TopologicalSpace X] [MetricSpace Y] [MetricSpace Z]
    {S : Set X} (hS : IsCompact S) (hne : S.Nonempty) {f : X → Y} {g : X → Z}
    (hf : ContinuousOn f S) (hg : ContinuousOn g S) {ε : ℝ} :
    MappingDistLt S f g ε ↔
      ∃ (ιY : Y → ℓ^∞(ℕ, ℝ)) (ιZ : Z → ℓ^∞(ℕ, ℝ)),
        Isometry ιY ∧ Isometry ιZ ∧ ∀ x ∈ S, dist (ιY (f x)) (ιZ (g x)) < ε := by
  constructor
  · rintro ⟨ιY, ιZ, hY, hZ, r, hr, hdist⟩
    exact ⟨ιY, ιZ, hY, hZ, fun x hx ↦ (hdist x hx).trans_lt hr⟩
  · rintro ⟨ιY, ιZ, hY, hZ, hlt⟩
    have hcont : ContinuousOn (fun x ↦ dist (ιY (f x)) (ιZ (g x))) S :=
      continuous_dist.comp_continuousOn
        ((hY.continuous.comp_continuousOn hf).prodMk (hZ.continuous.comp_continuousOn hg))
    obtain ⟨x₀, hx₀S, hmax⟩ := hS.exists_isMaxOn hne hcont
    exact ⟨ιY, ιZ, hY, hZ, dist (ιY (f x₀)) (ιZ (g x₀)), hlt x₀ hx₀S,
      fun x hx ↦ hmax hx⟩

/-- On a compact nonempty set `S` with `f, g` continuous on `S`, `MappingDistLt S f g ε` is
equivalent to the existence of isometric embeddings into `ℓ^∞(ℕ, ℝ)` whose supremum distance over
`S` is strictly less than `ε`. -/
theorem mappingDistLt_iff_iSup_lt_of_isCompact {X Y Z : Type*}
    [TopologicalSpace X] [MetricSpace Y] [MetricSpace Z]
    {S : Set X} (hS : IsCompact S) (hne : S.Nonempty) {f : X → Y} {g : X → Z}
    (hf : ContinuousOn f S) (hg : ContinuousOn g S) {ε : ℝ} :
    MappingDistLt S f g ε ↔
      ∃ (ιY : Y → ℓ^∞(ℕ, ℝ)) (ιZ : Z → ℓ^∞(ℕ, ℝ)),
        Isometry ιY ∧ Isometry ιZ ∧ (⨆ x : S, dist (ιY (f x.1)) (ιZ (g x.1))) < ε := by
  have : Nonempty S := hne.to_subtype
  constructor
  · rintro ⟨ιY, ιZ, hY, hZ, r, hr, hdist⟩
    refine ⟨ιY, ιZ, hY, hZ, ?_⟩
    exact (ciSup_le fun x : S ↦ hdist x.1 x.2).trans_lt hr
  · rintro ⟨ιY, ιZ, hY, hZ, hsup⟩
    have hcont : ContinuousOn (fun x ↦ dist (ιY (f x)) (ιZ (g x))) S :=
      continuous_dist.comp_continuousOn
        ((hY.continuous.comp_continuousOn hf).prodMk (hZ.continuous.comp_continuousOn hg))
    obtain ⟨x₀, _, hmax⟩ := hS.exists_isMaxOn hne hcont
    have hbdd : BddAbove (range fun x : S ↦ dist (ιY (f x.1)) (ιZ (g x.1))) :=
      ⟨dist (ιY (f x₀)) (ιZ (g x₀)), forall_mem_range.mpr fun x ↦ hmax x.2⟩
    refine ⟨ιY, ιZ, hY, hZ, ⨆ x : S, dist (ιY (f x.1)) (ιZ (g x.1)), hsup, fun x hx ↦ ?_⟩
    exact le_ciSup hbdd ⟨x, hx⟩

/-- Convergence of a sequence of maps `f i : X → Y i` to `g : X → Z` on `S ⊆ X` in the
Gromov--Hausdorff `ℓ^∞` mapping distance. -/
def TendstoMappingDist {X : Type*} {Y : ℕ → Type*} {Z : Type*}
    [∀ i, MetricSpace (Y i)] [MetricSpace Z]
    (S : Set X) (f : ∀ i, X → Y i) (g : X → Z) : Prop :=
  ∀ ε > 0, ∀ᶠ i in atTop, MappingDistLt S (f i) g ε

/-- Definitional unfolding of `PaperLib.Metric.TendstoMappingDist`. -/
theorem tendstoMappingDist_def {X : Type*} {Y : ℕ → Type*} {Z : Type*}
    [∀ i, MetricSpace (Y i)] [MetricSpace Z]
    (S : Set X) (f : ∀ i, X → Y i) (g : X → Z) :
    TendstoMappingDist S f g = ∀ ε > 0, ∀ᶠ i in atTop, MappingDistLt S (f i) g ε := by rfl

end MappingDistance

end PaperLib.Metric
