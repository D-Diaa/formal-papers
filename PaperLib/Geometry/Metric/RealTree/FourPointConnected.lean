/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Geometry.Metric.TreeMetric.Buneman
public import PaperLib.Geometry.Metric.RealTree.Projection

/-!
# Connected Zero-Hyperbolic Spaces, Tripod Branch Points, and Rooted Subtree Structure

This module establishes the connected four-point characterization of metric trees
(`Metric.IsRealTree`) and develops the structural calculus of rooted metric trees:

1. **Connected zero-hyperbolic characterization of $\mathbb{R}$-trees**:
   every preconnected subset of a metric space satisfying Gromov's four-point condition
   (`Metric.FourPointCondition`) admits unique intermediate points at every prescribed distance,
   making its subtype an $\mathbb{R}$-tree
   (`PaperLib.Metric.FourPointCondition.isRealTree_of_isPreconnected`).
   Consequently, a metric space is an $\mathbb{R}$-tree if and only if it is preconnected (or
   connected, when nonempty) and satisfies the four-point condition
   (`PaperLib.Metric.isRealTree_iff_preconnectedSpace_and_fourPointCondition`,
   `PaperLib.Metric.isRealTree_iff_connectedSpace_and_fourPointCondition`), and every connected
   component of a zero-hyperbolic metric space is an $\mathbb{R}$-tree
   (`PaperLib.Metric.FourPointCondition.isRealTree_connectedComponent`).
2. **Unique tripod branch points (`PaperLib.Metric.IsRealTree.branchPoint`)**:
   explicit realization of the unique point $\mathrm{br}(x, y, z)$ in
   $[x, y]_T \cap [y, z]_T \cap [x, z]_T$, its distance formulas in terms of `Metric.gromovProduct`,
   and the intersection identity $[x, y]_T \cap [x, z]_T = [x, \mathrm{br}(x, y, z)]_T$.
3. **Fringe subtrees, rooted spans, finite-type subtrees, valency, and length erasure**:
   the fringe subtree `PaperLib.Metric.fringeSubtree`, the rooted spanning subtree
   `PaperLib.Metric.rootedSpan` and its closure `PaperLib.Metric.closedRootedSpan`, finite-type
   subtrees `PaperLib.Metric.IsFiniteTypeSubtree` (and their compactness), cut valency
   `PaperLib.Metric.cutValency`, leaves `PaperLib.Metric.rootedLeaves`, branch points
   `PaperLib.Metric.rootedBranchPoints`, and $b$-length erasure `PaperLib.Metric.lengthErase`.

## Main definitions

- `PaperLib.Metric.IsRealTree.branchPoint`: unique tripod branch point $\mathrm{br}(x, y, z)$.
- `PaperLib.Metric.fringeSubtree`, `PaperLib.Metric.rootedSpan`,
  `PaperLib.Metric.closedRootedSpan`, `PaperLib.Metric.IsFiniteTypeSubtree`:
  fringe subtrees, rooted spanning subtrees, and finite-type subtrees.
- `PaperLib.Metric.cutValency`, `PaperLib.Metric.rootedLeaves`,
  `PaperLib.Metric.rootedBranchPoints`, `PaperLib.Metric.lengthErase`:
  cut valency, leaves, branch points, and $b$-length erasure.

## Main results

- `PaperLib.Metric.FourPointCondition.existsUnique_mem_metricSegment_dist_eq_of_isPreconnected`,
  `PaperLib.Metric.FourPointCondition.isRealTree_of_isPreconnected`,
  `PaperLib.Metric.isRealTree_iff_preconnectedSpace_and_fourPointCondition`,
  `PaperLib.Metric.isRealTree_iff_connectedSpace_and_fourPointCondition`,
  `PaperLib.Metric.FourPointCondition.isRealTree_connectedComponent`:
  connected zero-hyperbolic characterization of $\mathbb{R}$-trees and component decomposition.
- `PaperLib.Metric.IsRealTree.branchPoint_mem_metricSegment_left`,
  `PaperLib.Metric.IsRealTree.branchPoint_mem_metricSegment_mid`,
  `PaperLib.Metric.IsRealTree.branchPoint_mem_metricSegment_right`,
  `PaperLib.Metric.IsRealTree.eq_branchPoint_of_mem_inter`,
  `PaperLib.Metric.IsRealTree.metricSegment_inter_eq_branchPoint`,
  `PaperLib.Metric.IsRealTree.dist_left_branchPoint`:
  unique tripod branch points and segment intersection identities.
- `PaperLib.Metric.isClosed_fringeSubtree`, `PaperLib.Metric.isRealSubtree_fringeSubtree`,
  `PaperLib.Metric.fringeSubtree_anti_of_treeLE`,
  `PaperLib.Metric.disjoint_fringeSubtree_of_branchPoint_ne`,
  `PaperLib.Metric.isRealSubtree_rootedSpan`, `PaperLib.Metric.isRealSubtree_closedRootedSpan`,
  `PaperLib.Metric.isCompact_rootedSpan_of_isCompact`,
  `PaperLib.Metric.IsFiniteTypeSubtree.isRealSubtree`,
  `PaperLib.Metric.IsFiniteTypeSubtree.isCompact`, `PaperLib.Metric.IsFiniteTypeSubtree.isClosed`:
  rooted $\mathbb{R}$-tree structural operations and compactness properties.

## References

- A. W. M. Dress, *Trees, tight extensions of metric spaces, and the cohomological dimension of
  certain groups: A note on combinatorial properties of metric spaces*, Advances in Mathematics
  53 (1984), 321–402, DOI `10.1016/0001-8708(84)90029-x`.
- J. W. Morgan and P. B. Shalen, *Valuations, Trees, and Degenerations of Hyperbolic
  Structures, I*, Annals of Mathematics 120 (1984), 401–476, DOI `10.2307/1971082`.
- M. R. Bridson and A. Haefliger, *Metric Spaces of Non-Positive Curvature*,
  Grundlehren der mathematischen Wissenschaften 319, Springer, 1999,
  DOI `10.1007/978-3-662-12494-9`.
- I. Chiswell, *Introduction to $\Lambda$-Trees*, World Scientific, 2001,
  DOI `10.1142/4495`.
- M. Bestvina, *$\mathbb{R}$-Trees in Topology, Geometry, and Group Theory*,
  in *Handbook of Geometric Topology*, North-Holland, 2001,
  DOI `10.1016/b978-044482432-5/50003-2`.
- S. N. Evans, *Probability and Real Trees*, Lecture Notes in Mathematics 1920, Springer, 2008,
  DOI `10.1007/978-3-540-74798-7`.
-/

public section

namespace PaperLib

namespace Metric

open _root_.Metric

/-! ### 1. Connected Zero-Hyperbolic Characterization of $\mathbb{R}$-Trees -/

section ConnectedFourPoint

private lemma min_le_gromovProduct_of_fourPointCondition {S : Type*} [PseudoMetricSpace S]
    (hS : FourPointCondition S) (w x y z : S) :
    min (gromovProduct w x y) (gromovProduct w y z) ≤ gromovProduct w x z := by
  have h0 : IsGromovHyperbolicWith 0 S :=
    (fourPointCondition_iff_isGromovHyperbolicWith_zero S).mp hS
  simpa only [sub_zero] using h0.le_gromovProduct w x y z

private lemma continuous_gromovProduct_left {S : Type*} [PseudoMetricSpace S] (w y : S) :
    Continuous (fun z : S ↦ gromovProduct w z y) := by
  have h_eq : (fun z : S ↦ gromovProduct w z y) =
      fun z : S ↦ (dist w z + dist w y - dist z y) / 2 := by
    ext z
    exact gromovProduct_eq w z y
  rw [h_eq]
  exact (((continuous_const.dist continuous_id).add continuous_const).sub
    (continuous_id.dist continuous_const)).div_const 2

private lemma eq_of_mem_metricSegment_dist_eq_of_fourPointCondition {S : Type*} [MetricSpace S]
    (hS : FourPointCondition S) {x y z₁ z₂ : S}
    (hz₁ : z₁ ∈ metricSegment S x y) (hz₂ : z₂ ∈ metricSegment S x y)
    (hd : dist x z₁ = dist x z₂) : z₁ = z₂ := by
  have hgp₁ : gromovProduct x z₁ y = dist x z₁ := by
    have hseg := mem_metricSegment_iff.mp hz₁
    rw [gromovProduct_eq]
    linarith
  have hgp₂ : gromovProduct x y z₂ = dist x z₂ := by
    have hseg := mem_metricSegment_iff.mp hz₂
    rw [gromovProduct_eq]
    linarith [dist_comm y z₂]
  have hle : dist x z₁ ≤ gromovProduct x z₁ z₂ := by
    have hm := min_le_gromovProduct_of_fourPointCondition hS x z₁ y z₂
    rw [hgp₁, hgp₂, ← hd, min_self] at hm
    exact hm
  have hdist : dist z₁ z₂ ≤ 0 := by
    have hgp := gromovProduct_eq x z₁ z₂
    linarith [hd]
  exact dist_le_zero.mp hdist

/-- In any preconnected subset $C$ of a metric space $S$ satisfying the four-point condition,
every pair of points $x, y \in C$ and intermediate distance $t \in [0, \mathrm{dist}(x, y)]$
admits a unique point $z \in C \cap [x, y]_S$ with $\mathrm{dist}(x, z) = t$. -/
theorem FourPointCondition.existsUnique_mem_metricSegment_dist_eq_of_isPreconnected
    {S : Type*} [MetricSpace S] (hS : FourPointCondition S) {C : Set S} (hC : IsPreconnected C)
    {x y : S} (hx : x ∈ C) (hy : y ∈ C) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) (dist x y)) :
    ∃! z : S, z ∈ C ∧ z ∈ metricSegment S x y ∧ dist x z = t := by
  have hexists : ∃ z ∈ C, z ∈ metricSegment S x y ∧ dist x z = t := by
    by_cases ht0 : t = 0
    · refine ⟨x, hx, left_mem_metricSegment x y, ?_⟩
      simp [ht0]
    by_cases htxy : t = dist x y
    · exact ⟨y, hy, right_mem_metricSegment x y, htxy.symm⟩
    have ht_pos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
    have ht_lt : t < dist x y := lt_of_le_of_ne ht.2 htxy
    by_contra hno
    push Not at hno
    let V : Set S := {z : S | t < gromovProduct x z y}
    let U : Set S := {z : S | gromovProduct x z y < t} ∪
      {z : S | t < dist x z ∧ gromovProduct x z y ≤ t}
    have hV_open : IsOpen V := isOpen_lt continuous_const (continuous_gromovProduct_left x y)
    have hU_open : IsOpen U := by
      refine IsOpen.union (isOpen_lt (continuous_gromovProduct_left x y) continuous_const) ?_
      rw [Metric.isOpen_iff]
      intro z hz
      refine ⟨dist x z - t, sub_pos.mpr hz.1, fun w hw ↦ ?_⟩
      have hw_lt : dist w z < dist x z - t := hw
      have hw_dist : t < dist x w := by
        linarith [dist_triangle x w z, dist_comm w z]
      have hgp_wz : t < gromovProduct x w z := by
        rw [gromovProduct_eq]
        have htri : dist x z ≤ dist x w + dist w z := dist_triangle x w z
        linarith
      have hwy_le : gromovProduct x w y ≤ t := by
        by_contra hgt
        push Not at hgt
        have hzy : gromovProduct x y z = gromovProduct x z y := by
          simp only [gromovProduct_eq, dist_comm z y, add_comm (dist x y)]
        have hmin2 := min_le_gromovProduct_of_fourPointCondition hS x y w z
        have hyw : gromovProduct x y w = gromovProduct x w y := by
          simp only [gromovProduct_eq, dist_comm y w, add_comm (dist x y)]
        linarith [lt_min (hyw ▸ hgt) hgp_wz, hzy ▸ hmin2, hz.2]
      exact ⟨hw_dist, hwy_le⟩
    have hsub : C ⊆ U ∪ V := by
      intro z hzC
      rcases lt_or_ge t (gromovProduct x z y) with hgt | hle
      · exact Or.inr hgt
      · rcases lt_or_eq_of_le hle with hlt | heq
        · exact Or.inl (Or.inl hlt)
        · refine Or.inl (Or.inr ⟨?_, heq.le⟩)
          have hle_xz : t ≤ dist x z := heq ▸ gromovProduct_le_dist_left x z y
          rcases eq_or_lt_of_le hle_xz with hd_eq | hd_lt
          · exfalso
            have hseg : z ∈ metricSegment S x y := by
              rw [mem_metricSegment_iff]
              have hgp := gromovProduct_eq x z y
              linarith
            exact hno z hzC hseg hd_eq.symm
          · exact hd_lt
    have hxU : (C ∩ U).Nonempty := by
      refine ⟨x, hx, Or.inl ?_⟩
      change gromovProduct x x y < t
      have hxx : gromovProduct x x y = 0 := by
        rw [gromovProduct_eq]
        simp
      linarith
    have hyV : (C ∩ V).Nonempty := by
      refine ⟨y, hy, ?_⟩
      change t < gromovProduct x y y
      have hyy : gromovProduct x y y = dist x y := by
        rw [gromovProduct_eq]
        simp
      linarith
    obtain ⟨z, hzC, hzU, hzV⟩ := hC U V hU_open hV_open hsub hxU hyV
    have hgt : t < gromovProduct x z y := hzV
    rcases hzU with hlt | ⟨_, hle⟩
    · have hlt' : gromovProduct x z y < t := hlt
      linarith
    · linarith
  obtain ⟨z, hzC, hzseg, hzd⟩ := hexists
  refine ⟨z, ⟨hzC, hzseg, hzd⟩, fun w ⟨_, hwseg, hwd⟩ ↦ ?_⟩
  exact eq_of_mem_metricSegment_dist_eq_of_fourPointCondition hS hwseg hzseg (hwd.trans hzd.symm)

/-- Any preconnected subset of a zero-hyperbolic metric space is an $\mathbb{R}$-tree in the
induced metric. -/
theorem FourPointCondition.isRealTree_of_isPreconnected {S : Type*} [MetricSpace S]
    (hS : FourPointCondition S) {C : Set S} (hC : IsPreconnected C) :
    IsRealTree C := by
  have h4C : FourPointCondition C := isometry_subtype_coe.fourPointCondition hS
  refine { toIsGeodesicSpace := ⟨fun x y ↦ ?_⟩
           isGromovHyperbolicWith_zero :=
             (fourPointCondition_iff_isGromovHyperbolicWith_zero C).mp h4C }
  have hpoint : ∀ s : ℝ, ∃ z : C,
      (s ∈ Set.Icc (0 : ℝ) 1 →
        (z : S) ∈ metricSegment S x.1 y.1 ∧ dist x.1 z.1 = s * dist x.1 y.1) ∧
      (s = 0 → z = x) ∧ (s = 1 → z = y) := by
    intro s
    by_cases hs0 : s = 0
    · refine ⟨x, ?_, fun _ ↦ rfl, fun h1 ↦ by norm_num [hs0] at h1⟩
      intro _
      exact ⟨left_mem_metricSegment x.1 y.1, by simp [hs0]⟩
    by_cases hs1 : s = 1
    · refine ⟨y, ?_, fun h0 ↦ by norm_num [hs1] at h0, fun _ ↦ rfl⟩
      intro _
      exact ⟨right_mem_metricSegment x.1 y.1, by simp [hs1]⟩
    by_cases hs : s ∈ Set.Icc (0 : ℝ) 1
    · have ht : s * dist x.1 y.1 ∈ Set.Icc (0 : ℝ) (dist x.1 y.1) :=
        ⟨mul_nonneg hs.1 dist_nonneg, mul_le_of_le_one_left dist_nonneg hs.2⟩
      obtain ⟨z, ⟨hzC, hzseg, hzd⟩, _⟩ :=
        FourPointCondition.existsUnique_mem_metricSegment_dist_eq_of_isPreconnected
          hS hC x.2 y.2 ht
      exact ⟨⟨z, hzC⟩, fun _ ↦ ⟨hzseg, hzd⟩, fun h0 ↦ (hs0 h0).elim, fun h1 ↦ (hs1 h1).elim⟩
    · exact ⟨x, fun hmem ↦ (hs hmem).elim, fun _ ↦ rfl, fun h1 ↦ (hs1 h1).elim⟩
  choose γ hγ_seg hγ0 hγ1 using hpoint
  refine ⟨γ, TauCeti.isGeodesicSegment_of_dist_le (hγ0 0 rfl) (hγ1 1 rfl) ?_⟩
  intro s hs t ht hst
  obtain ⟨hs_seg, hs_d⟩ := hγ_seg s hs
  obtain ⟨ht_seg, ht_d⟩ := hγ_seg t ht
  have hgp_s : gromovProduct x.1 (γ s).1 y.1 = s * dist x.1 y.1 := by
    have h := mem_metricSegment_iff.mp hs_seg
    rw [gromovProduct_eq]
    linarith
  have hgp_t : gromovProduct x.1 y.1 (γ t).1 = t * dist x.1 y.1 := by
    have h := mem_metricSegment_iff.mp ht_seg
    rw [gromovProduct_eq]
    linarith [dist_comm y.1 (γ t).1]
  have hmin := min_le_gromovProduct_of_fourPointCondition hS x.1 (γ s).1 y.1 (γ t).1
  have hle_st : s * dist x.1 y.1 ≤ t * dist x.1 y.1 :=
    mul_le_mul_of_nonneg_right hst dist_nonneg
  have hgp_st : s * dist x.1 y.1 ≤ gromovProduct x.1 (γ s).1 (γ t).1 := by
    rw [hgp_s, hgp_t, min_eq_left hle_st] at hmin
    exact hmin
  change dist (γ s).1 (γ t).1 ≤ (t - s) * dist x.1 y.1
  have hgp_eq := gromovProduct_eq x.1 (γ s).1 (γ t).1
  linarith

/-- **Buneman–Evans Characterization of $\mathbb{R}$-Trees**: a metric space is an $\mathbb{R}$-tree
if and only if it is preconnected and satisfies Gromov's four-point condition. -/
theorem isRealTree_iff_preconnectedSpace_and_fourPointCondition (T : Type*) [MetricSpace T] :
    IsRealTree T ↔ PreconnectedSpace T ∧ FourPointCondition T := by
  constructor
  · intro hT
    refine ⟨⟨?_⟩, (fourPointCondition_iff_isGromovHyperbolicWith_zero T).mpr
      hT.isGromovHyperbolicWith_zero⟩
    rcases isEmpty_or_nonempty T with hE | hNE
    · exact fun _ _ _ _ _ ⟨x, _⟩ _ ↦ isEmptyElim x
    · have : PathConnectedSpace T := IsRealTree.pathConnectedSpace
      exact isPreconnected_univ
  · rintro ⟨hP, h4⟩
    have h_univ : IsRealTree (Set.univ : Set T) :=
      FourPointCondition.isRealTree_of_isPreconnected h4 isPreconnected_univ
    let e : (Set.univ : Set T) ≃ᵢ T :=
      { toEquiv := Equiv.Set.univ T
        isometry_toFun := fun _ _ ↦ rfl }
    exact IsRealTree.of_isometryEquiv e

/-- For any nonempty metric space, `Metric.IsRealTree` holds if and only if the space is connected
and satisfies Gromov's four-point condition. -/
theorem isRealTree_iff_connectedSpace_and_fourPointCondition (T : Type*) [MetricSpace T]
    [Nonempty T] :
    IsRealTree T ↔ ConnectedSpace T ∧ FourPointCondition T := by
  rw [isRealTree_iff_preconnectedSpace_and_fourPointCondition]
  exact ⟨fun ⟨hP, h4⟩ ↦ ⟨{ toPreconnectedSpace := hP, toNonempty := inferInstance }, h4⟩,
    fun ⟨hC, h4⟩ ↦ ⟨hC.1, h4⟩⟩

/-- Every connected component of a metric space satisfying the four-point condition is an
$\mathbb{R}$-tree. -/
theorem FourPointCondition.isRealTree_connectedComponent {S : Type*} [MetricSpace S]
    (hS : FourPointCondition S) (x : S) :
    IsRealTree (connectedComponent x) :=
  FourPointCondition.isRealTree_of_isPreconnected hS isPreconnected_connectedComponent

/-- The disconnected two-point space $\{0, 1\} \subseteq \mathbb{R}$ satisfies the four-point
condition without being an $\mathbb{R}$-tree, whereas each of its connected components is an
$\mathbb{R}$-tree. -/
theorem fourPointCondition_pair_real_and_isRealTree_components :
    FourPointCondition ({0, 1} : Set ℝ) ∧ ¬ IsRealTree ({0, 1} : Set ℝ) ∧
      ∀ x : ({0, 1} : Set ℝ), IsRealTree (connectedComponent x) := by
  have h4 : FourPointCondition ({0, 1} : Set ℝ) :=
    isometry_subtype_coe.fourPointCondition
      ((fourPointCondition_iff_isGromovHyperbolicWith_zero ℝ).mpr
        (IsRealTree.isGromovHyperbolicWith_zero (T := ℝ)))
  exact ⟨h4, not_isRealTree_pair_zero_one.2, FourPointCondition.isRealTree_connectedComponent h4⟩

end ConnectedFourPoint

/-! ### 2. Tripod Branch Points and Segment Intersections -/

section BranchPoint

variable {T : Type*} [MetricSpace T] [IsRealTree T]

/-- The unique *branch point* (or tripod center) $\mathrm{br}(x, y, z)$ of three points
$x, y, z$ in an $\mathbb{R}$-tree $T$, realized as the point on $[x, y]_T$ at distance
$(y \mid z)_x$ from $x$. -/
noncomputable def IsRealTree.branchPoint (x y z : T) : T :=
  IsRealTree.pointAtDist x y ⟨gromovProduct x y z, gromovProduct_nonneg x y z,
    gromovProduct_le_dist_left x y z⟩

/-- Definitional unfolding of `PaperLib.Metric.IsRealTree.branchPoint`. -/
theorem IsRealTree.branchPoint_def (x y z : T) :
    IsRealTree.branchPoint x y z =
      IsRealTree.pointAtDist x y ⟨gromovProduct x y z, gromovProduct_nonneg x y z,
        gromovProduct_le_dist_left x y z⟩ := by
  unfold IsRealTree.branchPoint
  rfl

/-- Distance from $x$ to `PaperLib.Metric.IsRealTree.branchPoint x y z` equals the Gromov product
$(y \mid z)_x$. -/
@[simp]
theorem IsRealTree.dist_left_branchPoint (x y z : T) :
    dist x (IsRealTree.branchPoint x y z) = gromovProduct x y z :=
  IsRealTree.dist_left_pointAtDist x y _

/-- `PaperLib.Metric.IsRealTree.branchPoint x y z` belongs to `[x, y]_T`. -/
theorem IsRealTree.branchPoint_mem_metricSegment_left (x y z : T) :
    IsRealTree.branchPoint x y z ∈ metricSegment T x y :=
  IsRealTree.pointAtDist_mem_metricSegment x y _

/-- `PaperLib.Metric.IsRealTree.branchPoint x y z` belongs to `[x, z]_T`. -/
theorem IsRealTree.branchPoint_mem_metricSegment_right (x y z : T) :
    IsRealTree.branchPoint x y z ∈ metricSegment T x z := by
  have hm_xy := IsRealTree.branchPoint_mem_metricSegment_left x y z
  have hxm := IsRealTree.dist_left_branchPoint x y z
  have hmy : dist (IsRealTree.branchPoint x y z) y = dist x y - gromovProduct x y z :=
    IsRealTree.dist_pointAtDist_right x y _
  rcases IsRealTree.metricSegment_subset_union x z y hm_xy with h | h
  · exact h
  · have hzm := mem_metricSegment_iff.mp h
    have hgp := gromovProduct_eq x y z
    have htri := dist_triangle x (IsRealTree.branchPoint x y z) z
    have hcy := dist_comm z y
    have hcb := dist_comm (IsRealTree.branchPoint x y z) z
    exact mem_metricSegment_iff.mpr (by linarith)

/-- `PaperLib.Metric.IsRealTree.branchPoint x y z` belongs to `[y, z]_T`. -/
theorem IsRealTree.branchPoint_mem_metricSegment_mid (x y z : T) :
    IsRealTree.branchPoint x y z ∈ metricSegment T y z := by
  have hm_xy := mem_metricSegment_iff.mp (IsRealTree.branchPoint_mem_metricSegment_left x y z)
  have hm_xz := mem_metricSegment_iff.mp (IsRealTree.branchPoint_mem_metricSegment_right x y z)
  have hxm := IsRealTree.dist_left_branchPoint x y z
  have hgp := gromovProduct_eq x y z
  have hcy := dist_comm y (IsRealTree.branchPoint x y z)
  exact mem_metricSegment_iff.mpr (by linarith)

/-- Uniqueness of the tripod center: any point lying simultaneously on `[x, y]_T`, `[y, z]_T`,
and `[x, z]_T` equals `PaperLib.Metric.IsRealTree.branchPoint x y z`. -/
theorem IsRealTree.eq_branchPoint_of_mem_inter {x y z m : T}
    (hxy : m ∈ metricSegment T x y) (hyz : m ∈ metricSegment T y z)
    (hxz : m ∈ metricSegment T x z) :
    m = IsRealTree.branchPoint x y z := by
  have h1 := mem_metricSegment_iff.mp hxy
  have h2 := mem_metricSegment_iff.mp hyz
  have h3 := mem_metricSegment_iff.mp hxz
  have hgp := gromovProduct_eq x y z
  have hdm : dist x m = gromovProduct x y z := by linarith [dist_comm y m]
  exact IsRealTree.eq_of_mem_metricSegment_of_dist_eq hxy
    (IsRealTree.branchPoint_mem_metricSegment_left x y z)
    (hdm.trans (IsRealTree.dist_left_branchPoint x y z).symm)

/-- Segment intersection law on $\mathbb{R}$-trees:
`[x, y]_T ∩ [x, z]_T = [x, branchPoint x y z]_T`. -/
theorem IsRealTree.metricSegment_inter_eq_branchPoint (x y z : T) :
    metricSegment T x y ∩ metricSegment T x z =
      metricSegment T x (IsRealTree.branchPoint x y z) := by
  ext w
  simp only [Set.mem_inter_iff, ← IsRealTree.treeLE_iff]
  constructor
  · rintro ⟨hwy, hwz⟩
    have hb_y : IsRealTree.treeLE x (IsRealTree.branchPoint x y z) y :=
      IsRealTree.branchPoint_mem_metricSegment_left x y z
    rcases IsRealTree.treeLE_total_of_treeLE hwy hb_y with hwb | hbw
    · exact hwb
    · have hdist_le : dist x w ≤ gromovProduct x y z := by
        have h1 := mem_metricSegment_iff.mp hwy
        have h2 := mem_metricSegment_iff.mp hwz
        have htri := dist_triangle y w z
        rw [gromovProduct_eq]
        linarith [dist_comm w y]
      have hdist_ge : gromovProduct x y z ≤ dist x w := by
        simpa only [IsRealTree.dist_left_branchPoint] using IsRealTree.dist_le_of_treeLE hbw
      have heq : w = IsRealTree.branchPoint x y z :=
        IsRealTree.eq_of_mem_metricSegment_of_dist_eq hwy hb_y
          ((le_antisymm hdist_le hdist_ge).trans (IsRealTree.dist_left_branchPoint x y z).symm)
      rw [heq]
      exact IsRealTree.treeLE_refl x _
  · intro hwb
    exact ⟨IsRealTree.treeLE_trans hwb (IsRealTree.branchPoint_mem_metricSegment_left x y z),
      IsRealTree.treeLE_trans hwb (IsRealTree.branchPoint_mem_metricSegment_right x y z)⟩

end BranchPoint

/-! ### 3. Fringe Subtrees, Rooted Spans, Finite-Type Subtrees, Leaves, and Length Erasure -/

section RootedTreeStructure

section PseudoMetricDefs

variable {T : Type*} [PseudoMetricSpace T]

/-- The *fringe subtree* $\theta_\sigma T = \{\sigma' \in T : \sigma \in [\rho, \sigma']_T\}$
stemming from $\sigma$ in a metric space $T$ rooted at $\rho$. -/
def fringeSubtree (ρ σ : T) : Set T :=
  {σ' : T | σ ∈ metricSegment T ρ σ'}

/-- Definitional unfolding of `PaperLib.Metric.fringeSubtree`. -/
theorem fringeSubtree_def (ρ σ : T) :
    fringeSubtree ρ σ = {σ' : T | σ ∈ metricSegment T ρ σ'} := by
  unfold fringeSubtree
  rfl

/-- Membership characterization for `PaperLib.Metric.fringeSubtree`. -/
@[simp, grind =]
theorem mem_fringeSubtree_iff {ρ σ σ' : T} :
    σ' ∈ fringeSubtree ρ σ ↔ σ ∈ metricSegment T ρ σ' := by
  unfold fringeSubtree
  rfl

/-- The fringe subtree at the root $\rho$ is the entire space `Set.univ`. -/
@[simp]
theorem fringeSubtree_self_root (ρ : T) : fringeSubtree ρ ρ = Set.univ := by
  ext σ'
  simp

/-- Every point $\sigma$ belongs to its own fringe subtree `PaperLib.Metric.fringeSubtree ρ σ`. -/
theorem self_mem_fringeSubtree (ρ σ : T) : σ ∈ fringeSubtree ρ σ := by
  rw [mem_fringeSubtree_iff]
  exact right_mem_metricSegment ρ σ

/-- Every fringe subtree `PaperLib.Metric.fringeSubtree ρ σ` is closed. -/
theorem isClosed_fringeSubtree (ρ σ : T) : IsClosed (fringeSubtree ρ σ) := by
  rw [fringeSubtree_def]
  exact isClosed_eq (continuous_const.add (continuous_const.dist continuous_id))
    (continuous_const.dist continuous_id)

/-- The *rooted spanning subtree* $\mathrm{Span}_\rho(A) = \{\rho\} \cup \bigcup_{\sigma \in A}
[\rho, \sigma]_T$, the smallest subset containing $\rho$ and $[\rho, \sigma]_T$ for all
$\sigma \in A$. -/
def rootedSpan (ρ : T) (A : Set T) : Set T :=
  {ρ} ∪ ⋃ σ ∈ A, metricSegment T ρ σ

/-- Definitional unfolding of `PaperLib.Metric.rootedSpan`. -/
theorem rootedSpan_def (ρ : T) (A : Set T) :
    rootedSpan ρ A = {ρ} ∪ ⋃ σ ∈ A, metricSegment T ρ σ := by
  unfold rootedSpan
  rfl

/-- The root $\rho$ always belongs to `PaperLib.Metric.rootedSpan ρ A`. -/
@[simp]
theorem root_mem_rootedSpan (ρ : T) (A : Set T) : ρ ∈ rootedSpan ρ A := by
  rw [rootedSpan_def]
  exact Or.inl rfl

/-- `A` is contained in `PaperLib.Metric.rootedSpan ρ A`. -/
theorem subset_rootedSpan (ρ : T) (A : Set T) : A ⊆ rootedSpan ρ A := by
  rw [rootedSpan_def]
  exact fun σ hσ ↦ Or.inr (Set.mem_biUnion hσ (right_mem_metricSegment ρ σ))

/-- When $A$ is nonempty, `PaperLib.Metric.rootedSpan ρ A` equals
$\bigcup_{\sigma \in A} [\rho, \sigma]_T$. -/
theorem rootedSpan_eq_biUnion_of_nonempty (ρ : T) {A : Set T} (hA : A.Nonempty) :
    rootedSpan ρ A = ⋃ σ ∈ A, metricSegment T ρ σ := by
  ext x
  simp only [rootedSpan_def, Set.mem_union, Set.mem_singleton_iff, Set.mem_iUnion, exists_prop]
  refine ⟨?_, Or.inr⟩
  rintro (heq | h)
  · rw [heq]
    obtain ⟨σ, hσ⟩ := hA
    exact ⟨σ, hσ, left_mem_metricSegment ρ σ⟩
  · exact h

/-- The closed rooted spanning subtree $\overline{\mathrm{Span}}_\rho(A) =
\mathrm{closure}(\mathrm{Span}_\rho(A))$. -/
def closedRootedSpan (ρ : T) (A : Set T) : Set T :=
  closure (rootedSpan ρ A)

/-- Definitional unfolding of `PaperLib.Metric.closedRootedSpan`. -/
theorem closedRootedSpan_def (ρ : T) (A : Set T) :
    closedRootedSpan ρ A = closure (rootedSpan ρ A) := by
  unfold closedRootedSpan
  rfl

/-- A subset $t \subseteq T$ is a *finite-type subtree* rooted at $\rho$ if there exists a finite
set $A$ such that $t = \mathrm{Span}_\rho(A)$. -/
def IsFiniteTypeSubtree (ρ : T) (t : Set T) : Prop :=
  ∃ A : Finset T, t = rootedSpan ρ (A : Set T)

/-- Definitional characterization of `PaperLib.Metric.IsFiniteTypeSubtree`. -/
@[grind =]
theorem isFiniteTypeSubtree_iff {ρ : T} {t : Set T} :
    IsFiniteTypeSubtree ρ t ↔ ∃ A : Finset T, t = rootedSpan ρ (A : Set T) := by
  unfold IsFiniteTypeSubtree
  rfl

/-- The *cut valency* $\mathrm{n}(\sigma, T) \in \mathbb{N}_\infty$ of a point $\sigma \in T$,
defined as the extended cardinality of the set of connected components of $T \setminus \{\sigma\}$.
-/
noncomputable def cutValency (σ : T) : ℕ∞ :=
  (Set.univ : Set (ConnectedComponents ({σ}ᶜ : Set T))).encard

/-- Characterization of `PaperLib.Metric.cutValency` as the extended cardinality of connected
components of $T \setminus \{\sigma\}$. -/
theorem cutValency_eq (σ : T) :
    cutValency σ = (Set.univ : Set (ConnectedComponents ({σ}ᶜ : Set T))).encard := by
  unfold cutValency
  rfl

/-- The set of *leaves* $\mathrm{Lf}_\rho(T) = \{\sigma \in T \setminus \{\rho\} :
\mathrm{n}(\sigma, T) = 1\}$ of a rooted space $(T, \rho)$. -/
def rootedLeaves (ρ : T) : Set T :=
  {σ : T | σ ≠ ρ ∧ cutValency σ = 1}

/-- Membership characterization for `PaperLib.Metric.rootedLeaves`. -/
@[grind =]
theorem mem_rootedLeaves_iff {ρ σ : T} :
    σ ∈ rootedLeaves ρ ↔ σ ≠ ρ ∧ cutValency σ = 1 := by
  unfold rootedLeaves
  rfl

/-- The set of *branch points* $\mathrm{Br}_\rho(T) = \{\sigma \in T \setminus \{\rho\} :
3 \le \mathrm{n}(\sigma, T)\}$ of a rooted space $(T, \rho)$. -/
def rootedBranchPoints (ρ : T) : Set T :=
  {σ : T | σ ≠ ρ ∧ 3 ≤ cutValency σ}

/-- Membership characterization for `PaperLib.Metric.rootedBranchPoints`. -/
@[grind =]
theorem mem_rootedBranchPoints_iff {ρ σ : T} :
    σ ∈ rootedBranchPoints ρ ↔ σ ≠ ρ ∧ 3 ≤ cutValency σ := by
  unfold rootedBranchPoints
  rfl

/-- The *$b$-length-erased subtree* $R_b(T) = \{\rho\} \cup \{\sigma \in T : \sup_{\sigma' \in
\theta_\sigma T} \mathrm{edist}(\sigma, \sigma') \ge \mathrm{ENNReal.ofReal}(b)\}$. -/
def lengthErase (ρ : T) (b : ℝ) : Set T :=
  {ρ} ∪ {σ : T | ENNReal.ofReal b ≤ ⨆ σ' ∈ fringeSubtree ρ σ, edist σ σ'}

/-- Membership characterization for `PaperLib.Metric.lengthErase`. -/
@[grind =]
theorem mem_lengthErase_iff {ρ : T} {b : ℝ} {σ : T} :
    σ ∈ lengthErase ρ b ↔
      σ = ρ ∨ ENNReal.ofReal b ≤ ⨆ σ' ∈ fringeSubtree ρ σ, edist σ σ' := by
  unfold lengthErase
  rfl

end PseudoMetricDefs

section RealTreeProperties

variable {T : Type*} [MetricSpace T] [IsRealTree T]

/-- Every fringe subtree `PaperLib.Metric.fringeSubtree ρ σ` of an $\mathbb{R}$-tree is an
$\mathbb{R}$-subtree (`PaperLib.Metric.IsRealSubtree`). -/
theorem isRealSubtree_fringeSubtree (ρ σ : T) : IsRealSubtree T (fringeSubtree ρ σ) := by
  refine ⟨⟨σ, self_mem_fringeSubtree ρ σ⟩, fun x hx y hy z hz ↦ ?_⟩
  rw [mem_fringeSubtree_iff] at hx hy ⊢
  let b := IsRealTree.branchPoint ρ x y
  have hσ_le_b : IsRealTree.treeLE ρ σ b := by
    rw [IsRealTree.treeLE_iff, ← IsRealTree.metricSegment_inter_eq_branchPoint]
    exact ⟨hx, hy⟩
  have hbz_of_branch : ∀ u : T, IsRealTree.treeLE ρ b u → z ∈ metricSegment T b u →
      IsRealTree.treeLE ρ b z := by
    intro u hbu hzb
    have hbu_comm : b ∈ metricSegment T u ρ := by
      rw [metricSegment_comm]
      exact hbu
    have hzb_comm : z ∈ metricSegment T u b := by
      rw [metricSegment_comm]
      exact hzb
    have hzu : IsRealTree.treeLE ρ z u := by
      rw [IsRealTree.treeLE_iff, metricSegment_comm]
      exact (IsRealTree.treeLE_iff_metricSegment_subset.mp hbu_comm) hzb_comm
    rcases IsRealTree.treeLE_total_of_treeLE hbu hzu with hbz | hzb'
    · exact hbz
    · have hle1 : dist ρ z ≤ dist ρ b := IsRealTree.dist_le_of_treeLE hzb'
      have hd_bu := mem_metricSegment_iff.mp hbu
      have hd_zu := mem_metricSegment_iff.mp hzu
      have hd_zb := mem_metricSegment_iff.mp hzb
      have hbz_eq : z = b := by
        have hdbz : dist b z = 0 := by
          linarith [dist_nonneg (x := b) (y := z)]
        exact (dist_eq_zero.mp hdbz).symm
      rw [hbz_eq]
      exact IsRealTree.treeLE_refl ρ b
  rcases IsRealTree.metricSegment_subset_union x b y hz with hxb | hby
  · have hbx : z ∈ metricSegment T b x := by rwa [metricSegment_comm]
    exact IsRealTree.treeLE_trans hσ_le_b
      (hbz_of_branch x (IsRealTree.branchPoint_mem_metricSegment_left ρ x y) hbx)
  · exact IsRealTree.treeLE_trans hσ_le_b
      (hbz_of_branch y (IsRealTree.branchPoint_mem_metricSegment_right ρ x y) hby)

/-- Antitonicity of fringe subtrees along the rooted tree order: if $\sigma \le_\rho \sigma'$,
then $\theta_{\sigma'} T \subseteq \theta_\sigma T$. -/
theorem fringeSubtree_anti_of_treeLE {ρ σ σ' : T} (h : IsRealTree.treeLE ρ σ σ') :
    fringeSubtree ρ σ' ⊆ fringeSubtree ρ σ := by
  intro γ hγ
  rw [mem_fringeSubtree_iff] at hγ ⊢
  exact IsRealTree.treeLE_trans h hγ

/-- Incomparable points have disjoint fringe subtrees: if $\mathrm{br}(\rho, \sigma, \sigma') \notin
\{\sigma, \sigma'\}$, then $\theta_\sigma T \cap \theta_{\sigma'} T = \emptyset$. -/
theorem disjoint_fringeSubtree_of_branchPoint_ne {ρ σ σ' : T}
    (h1 : IsRealTree.branchPoint ρ σ σ' ≠ σ) (h2 : IsRealTree.branchPoint ρ σ σ' ≠ σ') :
    Disjoint (fringeSubtree ρ σ) (fringeSubtree ρ σ') := by
  rw [Set.disjoint_iff]
  rintro γ ⟨hγ1, hγ2⟩
  rw [mem_fringeSubtree_iff] at hγ1 hγ2
  rcases IsRealTree.treeLE_total_of_treeLE hγ1 hγ2 with hle | hle
  · apply h1
    have hmem : σ ∈ metricSegment T ρ σ ∩ metricSegment T ρ σ' :=
      ⟨right_mem_metricSegment ρ σ, hle⟩
    rw [IsRealTree.metricSegment_inter_eq_branchPoint] at hmem
    exact IsRealTree.treeLE_antisymm
      (IsRealTree.branchPoint_mem_metricSegment_left ρ σ σ') hmem
  · apply h2
    have hmem : σ' ∈ metricSegment T ρ σ ∩ metricSegment T ρ σ' :=
      ⟨hle, right_mem_metricSegment ρ σ'⟩
    rw [IsRealTree.metricSegment_inter_eq_branchPoint] at hmem
    exact IsRealTree.treeLE_antisymm
      (IsRealTree.branchPoint_mem_metricSegment_right ρ σ σ') hmem

/-- Every rooted spanning subtree `PaperLib.Metric.rootedSpan ρ A` in an $\mathbb{R}$-tree is an
$\mathbb{R}$-subtree. -/
theorem isRealSubtree_rootedSpan (ρ : T) (A : Set T) : IsRealSubtree T (rootedSpan ρ A) := by
  rcases A.eq_empty_or_nonempty with rfl | hA
  · simpa [rootedSpan_def] using isRealSubtree_singleton ρ
  · rw [rootedSpan_eq_biUnion_of_nonempty ρ hA]
    have : Nonempty A := hA.to_subtype
    have h_iUnion : (⋃ σ ∈ A, metricSegment T ρ σ) = ⋃ s : A, metricSegment T ρ s.1 := by
      ext z
      simp
    rw [h_iUnion]
    exact IsRealSubtree.iUnion_of_mem (x₀ := ρ)
      (fun s ↦ isRealSubtree_metricSegment ρ s.1)
      (fun s ↦ left_mem_metricSegment ρ s.1)

/-- Every closed rooted spanning subtree `PaperLib.Metric.closedRootedSpan ρ A` in an
$\mathbb{R}$-tree is an $\mathbb{R}$-subtree. -/
theorem isRealSubtree_closedRootedSpan (ρ : T) (A : Set T) :
    IsRealSubtree T (closedRootedSpan ρ A) := by
  rw [closedRootedSpan_def]
  exact (isRealSubtree_rootedSpan ρ A).closure

/-- If $A \subseteq T$ is compact in an $\mathbb{R}$-tree $T$, then
`PaperLib.Metric.rootedSpan ρ A` is compact. -/
theorem isCompact_rootedSpan_of_isCompact (ρ : T) {A : Set T} (hA : IsCompact A) :
    IsCompact (rootedSpan ρ A) := by
  rcases A.eq_empty_or_nonempty with rfl | hne
  · simp [rootedSpan_def]
  · rw [rootedSpan_eq_biUnion_of_nonempty ρ hne]
    have h_eq : (⋃ σ ∈ A, metricSegment T ρ σ) =
        (fun p : Set.Icc (0 : ℝ) 1 × T ↦ realTreeContract ρ p.1.1 p.2) ''
          (Set.univ ×ˢ A) := by
      ext z
      simp only [Set.mem_iUnion, exists_prop, Set.mem_image, Set.mem_prod, Set.mem_univ, true_and]
      constructor
      · rintro ⟨σ, hσ, hz⟩
        by_cases hρσ : dist ρ σ = 0
        · have hσ_eq : σ = ρ := (dist_eq_zero.mp hρσ).symm
          have hz_eq : z = ρ := by
            rw [hσ_eq] at hz
            simpa [metricSegment_self] using hz
          refine ⟨(⟨0, le_rfl, zero_le_one⟩, ρ), hσ_eq ▸ hσ, ?_⟩
          rw [hz_eq, realTreeContract_def]
          symm
          apply dist_eq_zero.mp
          exact (IsRealTree.dist_left_pointAtDist _ _ _).trans (by simp)
        · have hd_pos : 0 < dist ρ σ := lt_of_le_of_ne dist_nonneg (Ne.symm hρσ)
          have ht0 : 0 ≤ dist ρ z / dist ρ σ := div_nonneg dist_nonneg hd_pos.le
          have ht1 : dist ρ z / dist ρ σ ≤ 1 := by
            rw [div_le_one hd_pos]
            have hseg := mem_metricSegment_iff.mp hz
            linarith [dist_nonneg (x := z) (y := σ)]
          refine ⟨(⟨dist ρ z / dist ρ σ, ht0, ht1⟩, σ), hσ, ?_⟩
          rw [realTreeContract_def]
          have hmax : max 0 (min 1 (dist ρ z / dist ρ σ)) * dist ρ σ = dist ρ z := by
            rw [min_eq_right ht1, max_eq_right ht0, div_mul_cancel₀ _ hρσ]
          exact (IsRealTree.eq_pointAtDist_of_mem_metricSegment hz hmax.symm).symm
      · rintro ⟨⟨⟨t, ht0, ht1⟩, σ⟩, hσ, rfl⟩
        refine ⟨σ, hσ, ?_⟩
        rw [realTreeContract_def]
        exact IsRealTree.pointAtDist_mem_metricSegment ρ σ _
    rw [h_eq]
    exact (isCompact_univ.prod hA).image
      (continuous_realTreeContract_Icc ρ)

/-- Every finite-type subtree of an $\mathbb{R}$-tree is an $\mathbb{R}$-subtree. -/
theorem IsFiniteTypeSubtree.isRealSubtree {ρ : T} {t : Set T} (ht : IsFiniteTypeSubtree ρ t) :
    IsRealSubtree T t := by
  obtain ⟨A, rfl⟩ := ht
  exact isRealSubtree_rootedSpan ρ (A : Set T)

/-- Every finite-type subtree of an $\mathbb{R}$-tree is compact. -/
theorem IsFiniteTypeSubtree.isCompact {ρ : T} {t : Set T} (ht : IsFiniteTypeSubtree ρ t) :
    IsCompact t := by
  obtain ⟨A, rfl⟩ := ht
  exact isCompact_rootedSpan_of_isCompact ρ A.finite_toSet.isCompact

/-- Every finite-type subtree of an $\mathbb{R}$-tree is closed. -/
theorem IsFiniteTypeSubtree.isClosed {ρ : T} {t : Set T} (ht : IsFiniteTypeSubtree ρ t) :
    IsClosed t :=
  ht.isCompact.isClosed

end RealTreeProperties

end RootedTreeStructure

section IntervalLeafExample

/-- On the unit interval $[0, 1]$ rooted at $0$, the endpoint $1$ is a leaf in
`PaperLib.Metric.rootedLeaves`. -/
theorem mem_rootedLeaves_one_Icc_zero_one :
    let z0 : Set.Icc (0 : ℝ) 1 := ⟨0, le_rfl, zero_le_one⟩
    let z1 : Set.Icc (0 : ℝ) 1 := ⟨1, zero_le_one, le_rfl⟩
    z1 ∈ rootedLeaves z0 := by
  intro z0 z1
  have hz01 : z0 ≠ z1 := by
    intro h
    have hval : (0 : ℝ) = 1 := congrArg Subtype.val h
    norm_num at hval
  rw [mem_rootedLeaves_iff]
  refine ⟨hz01.symm, ?_⟩
  unfold cutValency
  have hpre : IsPreconnected ({z1}ᶜ : Set (Set.Icc (0 : ℝ) 1)) := by
    let f : ℝ → Set.Icc (0 : ℝ) 1 := fun x ↦ ⟨max 0 (min 1 x), le_max_left _ _,
      max_le zero_le_one (min_le_left _ _)⟩
    have hf_cont : Continuous f :=
      Continuous.subtype_mk (continuous_const.max (continuous_const.min continuous_id)) _
    have h_img : ({z1}ᶜ : Set (Set.Icc (0 : ℝ) 1)) = f '' Set.Ico 0 1 := by
      ext ⟨x, hx0, hx1⟩
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff, Subtype.ext_iff, Set.mem_image,
        Set.mem_Ico]
      constructor
      · intro hne
        refine ⟨x, ⟨hx0, lt_of_le_of_ne hx1 hne⟩, ?_⟩
        simp [f, min_eq_right hx1, max_eq_right hx0]
      · rintro ⟨y, ⟨hy0, hy1⟩, hyeq⟩
        dsimp only [f] at hyeq
        dsimp only [z1]
        rw [← hyeq, min_eq_right hy1.le, max_eq_right hy0]
        exact hy1.ne
    rw [h_img]
    exact (convex_Ico (0 : ℝ) 1).isPreconnected.image f hf_cont.continuousOn
  have : PreconnectedSpace ({z1}ᶜ : Set (Set.Icc (0 : ℝ) 1)) :=
    Subtype.preconnectedSpace hpre
  let c0 : ConnectedComponents ({z1}ᶜ : Set (Set.Icc (0 : ℝ) 1)) :=
    ConnectedComponents.mk ⟨z0, hz01⟩
  have h_univ :
      (Set.univ : Set (ConnectedComponents ({z1}ᶜ : Set (Set.Icc (0 : ℝ) 1)))) = {c0} := by
    ext c
    simp only [Set.mem_univ, Set.mem_singleton_iff, true_iff]
    obtain ⟨w, rfl⟩ := ConnectedComponents.surjective_coe c
    exact ConnectedComponents.coe_eq_coe.mpr
      (by simp [PreconnectedSpace.connectedComponent_eq_univ])
  rw [h_univ, Set.encard_singleton]

end IntervalLeafExample

end Metric

end PaperLib
