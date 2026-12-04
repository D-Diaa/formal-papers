module

public import PaperLib.Analysis.MetricGraph.RealTree
public import PaperLib.Topology.MetricSpace.LipschitzSeminorm

/-!
# Real Subtrees, Metric Projections, Unique-Arc Characterization, and Rooted Tree Order

This module extends `PaperLib.Analysis.MetricGraph.RealTree` with the core structural and
geometric theory of metric trees (`Metric.IsRealTree`):

1. **$\mathbb{R}$-subtrees (`PaperLib.Metric.IsRealSubtree`)**:
   geodesically convex nonempty subsets of a metric space, equivalence with `Metric.IsRealTree`
   on the subtype inside an ambient metric tree, permanence under nonempty intersections,
   pointed unions (`iUnion`, `sUnion`, binary `union`), and topological closures, together with
   closedness, compactness, separability, and subtree structure of metric segments.
2. **Tripod centers and nearest-point metric projections
   (`PaperLib.Metric.IsRealTree.metricProj`)**:
   existence of the unique tripod center of any triple of points in a metric tree; existence and
   uniqueness of the nearest-point projection $P_S(t) \in S$ achieving
   $\mathrm{dist}(t, P_S(t)) = \mathrm{infDist}(t, S)$ onto every closed $\mathbb{R}$-subtree $S$
   of a complete metric tree $T$; the geodesic bridge property $P_S(t) \in [t, u]_T$ for every
   $u \in S$; $1$-Lipschitz retraction (`LipschitzWith 1`, `Metric.IsLipschitz`, and optimal
   Lipschitz seminorm bound $\le 1$); and commutativity
   $P_A \circ P_B = P_B \circ P_A = P_{A \cap B}$ whenever $(A \cap B).\mathrm{Nonempty}$.
3. **Unique-isometric-arc characterization
   (`PaperLib.Metric.isRealTree_iff_unique_isometric_arc`)**:
   equivalence between `Metric.IsRealTree T` (geodesic + Gromov $0$-hyperbolic) and the
   classical arc-uniqueness definition of $\mathbb{R}$-trees (existence of an isometric embedding
   $[0, \mathrm{dist}(x, y)] \to T$ joining $x$ to $y$, together with uniqueness of the image
   of every continuous injection $[0, 1] \to T$ from $x$ to $y$).
4. **Rooted tree partial order (`PaperLib.Metric.IsRealTree.treeLE`)**:
   the geodesic ancestor relation $p \le_{x_0} q \iff p \in [x_0, q]_T \iff
   [x_0, p]_T \subseteq [x_0, q]_T$, its partial-order laws, distance monotonicity, and linear
   ordering of every rooted segment $[x_0, q]_T$.
5. **Concrete evaluations**:
   completeness of `Metric.StarTree` and explicit evaluations of
   `PaperLib.Metric.IsRealTree.metricProj` on $\mathbb{R}$ and on branching star trees
   `Metric.StarTree`.

## Main definitions

- `PaperLib.Metric.IsRealSubtree`: nonempty geodesically convex subset of a metric space.
- `PaperLib.Metric.IsRealTree.metricProj`: nearest-point metric projection onto a closed
  $\mathbb{R}$-subtree of a complete metric tree.
- `PaperLib.Metric.IsRealTree.treeLE`: rooted geodesic partial order $p \le_{x_0} q$.

## Main results

- `PaperLib.Metric.IsRealSubtree.isRealTree`, `PaperLib.Metric.isRealSubtree_iff_isRealTree`,
  `PaperLib.Metric.IsRealSubtree.inter`, `PaperLib.Metric.IsRealSubtree.iUnion_of_mem`,
  `PaperLib.Metric.IsRealSubtree.sUnion_of_mem`, `PaperLib.Metric.IsRealSubtree.union_of_mem`,
  `PaperLib.Metric.IsRealSubtree.closure`, `PaperLib.Metric.isRealSubtree_singleton`,
  `PaperLib.Metric.isRealSubtree_metricSegment`, `PaperLib.Metric.isClosed_metricSegment`,
  `PaperLib.Metric.isCompact_metricSegment`, `PaperLib.Metric.isSeparable_metricSegment`:
  $\mathbb{R}$-subtrees and topological properties of metric segments.
- `PaperLib.Metric.IsRealTree.exists_tripodCenter`,
  `PaperLib.Metric.IsRealTree.existsUnique_dist_eq_infDist`,
  `PaperLib.Metric.IsRealTree.metricProj_mem`,
  `PaperLib.Metric.IsRealTree.dist_metricProj_eq_infDist`,
  `PaperLib.Metric.IsRealTree.metricProj_eq_of_dist_eq_infDist`,
  `PaperLib.Metric.IsRealTree.metricProj_eq_of_mem`,
  `PaperLib.Metric.IsRealTree.metricProj_idem`,
  `PaperLib.Metric.IsRealTree.range_metricProj`,
  `PaperLib.Metric.IsRealTree.metricProj_mem_metricSegment`,
  `PaperLib.Metric.IsRealTree.metricProj_eq_of_mem_of_mem_metricSegment`,
  `PaperLib.Metric.IsRealTree.dist_metricProj_le`,
  `PaperLib.Metric.IsRealTree.lipschitzWith_metricProj`,
  `PaperLib.Metric.IsRealTree.isLipschitz_metricProj`,
  `PaperLib.Metric.IsRealTree.lipschitzSeminorm_metricProj_le_one`,
  `PaperLib.Metric.IsRealTree.metricProj_comp_metricProj`,
  `PaperLib.Metric.IsRealTree.metricProj_comm`,
  `PaperLib.Metric.IsRealTree.metricProj_mem_inter`:
  tripod centers and nearest-point metric projections onto closed $\mathbb{R}$-subtrees.
- `PaperLib.Metric.isRealTree_iff_unique_isometric_arc`:
  unique-isometric-arc characterization of $\mathbb{R}$-trees.
- `PaperLib.Metric.IsRealTree.treeLE_iff_metricSegment_subset`,
  `PaperLib.Metric.IsRealTree.treeLE_refl`, `PaperLib.Metric.IsRealTree.treeLE_trans`,
  `PaperLib.Metric.IsRealTree.treeLE_antisymm`, `PaperLib.Metric.IsRealTree.treeLE_zero_left`,
  `PaperLib.Metric.IsRealTree.dist_le_of_treeLE`,
  `PaperLib.Metric.IsRealTree.treeLE_total_of_treeLE`:
  rooted geodesic partial order on a metric tree.
- `PaperLib.Metric.instCompleteSpaceStarTree`, `PaperLib.Metric.metricProj_Icc_zero_one_two`,
  `PaperLib.Metric.metricProj_starTree_spoke_eq_center`:
  completeness of `Metric.StarTree` and explicit metric-projection evaluations.

## References

- M. R. Bridson and A. Haefliger, *Metric Spaces of Non-Positive Curvature*,
  Grundlehren der mathematischen Wissenschaften 319, Springer, 1999,
  DOI `10.1007/978-3-662-12494-9`.
- I. Chiswell, *Introduction to $\Lambda$-Trees*, World Scientific, 2001,
  DOI `10.1142/4495`.
- M. Bestvina, *$\mathbb{R}$-Trees in Topology, Geometry, and Group Theory*,
  in *Handbook of Geometric Topology*, North-Holland, 2001,
  DOI `10.1016/b978-044482432-5/50003-2`.
- J. W. Morgan and P. B. Shalen, *Valuations, Trees, and Degenerations of Hyperbolic
  Structures, I*, Annals of Mathematics 120 (1984), 401–476,
  DOI `10.2307/1971082`.
-/

public section

namespace PaperLib

namespace Metric

open _root_.Metric

/-! ### 1. Real Subtrees and Metric Segments -/

/-- A subset $S$ of a metric space $T$ is an *$\mathbb{R}$-subtree* if $S$ is nonempty and
geodesically convex: for all $x, y \in S$, the metric segment $[x, y]_T$ is contained in $S$. -/
@[expose] def IsRealSubtree (T : Type*) [MetricSpace T] (S : Set T) : Prop :=
  S.Nonempty ∧ ∀ x ∈ S, ∀ y ∈ S, metricSegment T x y ⊆ S

/-- Definitional unfolding of `PaperLib.Metric.IsRealSubtree`. -/
theorem isRealSubtree_def (T : Type*) [MetricSpace T] (S : Set T) :
    IsRealSubtree T S = (S.Nonempty ∧ ∀ x ∈ S, ∀ y ∈ S, metricSegment T x y ⊆ S) := rfl

/-- Characterization of `PaperLib.Metric.IsRealSubtree` via nonemptiness and geodesic convexity. -/
@[grind =]
theorem isRealSubtree_iff {T : Type*} [MetricSpace T] {S : Set T} :
    IsRealSubtree T S ↔ S.Nonempty ∧ ∀ x ∈ S, ∀ y ∈ S, metricSegment T x y ⊆ S := Iff.rfl

section RealSubtreeMetric

variable {T : Type*} [MetricSpace T]

/-- The nonempty intersection of two $\mathbb{R}$-subtrees is an $\mathbb{R}$-subtree. -/
theorem IsRealSubtree.inter {A B : Set T} (hA : IsRealSubtree T A) (hB : IsRealSubtree T B)
    (hne : (A ∩ B).Nonempty) : IsRealSubtree T (A ∩ B) :=
  ⟨hne, fun x hx y hy ↦ Set.subset_inter (hA.2 x hx.1 y hy.1) (hB.2 x hx.2 y hy.2)⟩

/-- Every singleton $\{x\}$ in a metric space (in particular a metric tree) is an
$\mathbb{R}$-subtree. -/
theorem isRealSubtree_singleton (x : T) : IsRealSubtree T {x} := by
  refine ⟨Set.singleton_nonempty x, fun a ha b hb ↦ ?_⟩
  rw [Set.mem_singleton_iff.mp ha, Set.mem_singleton_iff.mp hb, metricSegment_self]

end RealSubtreeMetric

section RealSubtree

variable {T : Type*} [MetricSpace T] [IsRealTree T]

/-- Every $\mathbb{R}$-subtree $S$ of a metric tree $T$ is itself a metric tree with the induced
subspace metric. -/
theorem IsRealSubtree.isRealTree {S : Set T} (hS : IsRealSubtree T S) : IsRealTree S where
  exists_isGeodesicSegment x y := by
    obtain ⟨γ, hγ⟩ := TauCeti.IsGeodesicSpace.exists_isGeodesicSegment x.1 y.1
    let γ' : ℝ → S := fun t ↦
      ⟨γ (max 0 (min 1 t)),
        hS.2 x.1 x.2 y.1 y.2 (hγ.apply_mem_metricSegment
          ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩)⟩
    refine ⟨γ', Subtype.ext ?_, Subtype.ext ?_, fun s hs t ht ↦ ?_⟩
    · simp only [γ', min_eq_right zero_le_one, max_self, hγ.source]
    · simp only [γ', min_self, max_eq_right zero_le_one, hγ.target]
    · change dist (γ (max 0 (min 1 s))) (γ (max 0 (min 1 t))) = |s - t| * dist x.1 y.1
      rw [min_eq_right hs.2, max_eq_right hs.1, min_eq_right ht.2, max_eq_right ht.1,
        hγ.dist_eq s hs t ht]
  isGromovHyperbolicWith_zero :=
    (IsRealTree.isGromovHyperbolicWith_zero (T := T)).subtype (fun x ↦ x ∈ S)

/-- A nonempty subset $S$ of a metric tree $T$ is an $\mathbb{R}$-subtree if and only if $S$ is a
metric tree with the induced subspace metric. -/
theorem isRealSubtree_iff_isRealTree {S : Set T} (hne : S.Nonempty) :
    IsRealSubtree T S ↔ IsRealTree S := by
  refine ⟨fun hS ↦ hS.isRealTree, fun hS ↦ ⟨hne, fun x hx y hy z hz ↦ ?_⟩⟩
  obtain ⟨γ, hγ⟩ := TauCeti.IsGeodesicSpace.exists_isGeodesicSegment
    (X := S) ⟨x, hx⟩ ⟨y, hy⟩
  have hγT : TauCeti.IsGeodesicSegment (fun t ↦ (γ t : T)) x y :=
    { source := congrArg Subtype.val hγ.source
      target := congrArg Subtype.val hγ.target
      dist_eq := fun s hs t ht ↦ hγ.dist_eq s hs t ht }
  have hz_mem : z ∈ (fun t ↦ (γ t : T)) '' Set.Icc (0 : ℝ) 1 := by
    rw [IsRealTree.image_Icc_eq_metricSegment hγT]
    exact hz
  rcases hz_mem with ⟨t, -, rfl⟩
  exact (γ t).2

/-- Any indexed union of $\mathbb{R}$-subtrees sharing a common point $x_0$ is an
$\mathbb{R}$-subtree. -/
theorem IsRealSubtree.iUnion_of_mem {ι : Type*} [Nonempty ι] {S : ι → Set T} {x₀ : T}
    (hS : ∀ i, IsRealSubtree T (S i)) (hx₀ : ∀ i, x₀ ∈ S i) :
    IsRealSubtree T (⋃ i, S i) := by
  obtain ⟨i₀⟩ := (inferInstance : Nonempty ι)
  refine ⟨⟨x₀, Set.mem_iUnion.mpr ⟨i₀, hx₀ i₀⟩⟩, fun x hx y hy z hz ↦ ?_⟩
  rcases Set.mem_iUnion.mp hx with ⟨i, hxi⟩
  rcases Set.mem_iUnion.mp hy with ⟨j, hyj⟩
  rcases IsRealTree.metricSegment_subset_union x x₀ y hz with hzx | hzy
  · exact Set.mem_iUnion.mpr ⟨i, (hS i).2 x hxi x₀ (hx₀ i) hzx⟩
  · exact Set.mem_iUnion.mpr ⟨j, (hS j).2 x₀ (hx₀ j) y hyj hzy⟩

/-- Any union of a nonempty family of $\mathbb{R}$-subtrees sharing a common point $x_0$ is an
$\mathbb{R}$-subtree. -/
theorem IsRealSubtree.sUnion_of_mem {ℱ : Set (Set T)} {x₀ : T} (hℱ : ℱ.Nonempty)
    (hsub : ∀ S ∈ ℱ, IsRealSubtree T S ∧ x₀ ∈ S) : IsRealSubtree T (⋃₀ ℱ) := by
  rcases hℱ with ⟨S₀, hS₀⟩
  refine ⟨⟨x₀, Set.mem_sUnion.mpr ⟨S₀, hS₀, (hsub S₀ hS₀).2⟩⟩, fun x hx y hy z hz ↦ ?_⟩
  rcases Set.mem_sUnion.mp hx with ⟨A, hA, hxA⟩
  rcases Set.mem_sUnion.mp hy with ⟨B, hB, hyB⟩
  rcases IsRealTree.metricSegment_subset_union x x₀ y hz with hzx | hzy
  · exact Set.mem_sUnion.mpr ⟨A, hA, (hsub A hA).1.2 x hxA x₀ (hsub A hA).2 hzx⟩
  · exact Set.mem_sUnion.mpr ⟨B, hB, (hsub B hB).1.2 x₀ (hsub B hB).2 y hyB hzy⟩

/-- The union of two $\mathbb{R}$-subtrees sharing a common point $x_0$ is an
$\mathbb{R}$-subtree. -/
theorem IsRealSubtree.union_of_mem {A B : Set T} {x₀ : T} (hA : IsRealSubtree T A)
    (hB : IsRealSubtree T B) (hxA : x₀ ∈ A) (hxB : x₀ ∈ B) : IsRealSubtree T (A ∪ B) := by
  refine ⟨⟨x₀, Or.inl hxA⟩, fun x hx y hy z hz ↦ ?_⟩
  rcases IsRealTree.metricSegment_subset_union x x₀ y hz with hzx | hzy
  · rcases hx with hx | hx
    · exact Or.inl (hA.2 x hx x₀ hxA hzx)
    · exact Or.inr (hB.2 x hx x₀ hxB hzx)
  · rcases hy with hy | hy
    · exact Or.inl (hA.2 x₀ hxA y hy hzy)
    · exact Or.inr (hB.2 x₀ hxB y hy hzy)

/-- The topological closure of an $\mathbb{R}$-subtree in a metric tree is an
$\mathbb{R}$-subtree. -/
theorem IsRealSubtree.closure {S : Set T} (hS : IsRealSubtree T S) :
    IsRealSubtree T (closure S) := by
  refine ⟨hS.1.closure, fun x hx y hy z hz ↦ ?_⟩
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨x', hx'S, hxx'⟩ := Metric.mem_closure_iff.mp hx (ε / 2) (half_pos hε)
  obtain ⟨y', hy'S, hyy'⟩ := Metric.mem_closure_iff.mp hy (ε / 2) (half_pos hε)
  have hz_union := IsRealTree.metricSegment_subset_union x x' y hz
  rcases hz_union with hzx' | hzx'y
  · refine ⟨x', hx'S, ?_⟩
    have h1 := mem_metricSegment_iff.mp hzx'
    have h2 : 0 ≤ dist x z := dist_nonneg
    linarith [dist_comm z x']
  · rcases IsRealTree.metricSegment_subset_union x' y' y hzx'y with hzx'y' | hzy'y
    · exact ⟨z, hS.2 x' hx'S y' hy'S hzx'y', by simpa using hε⟩
    · refine ⟨y', hy'S, ?_⟩
      have h1 := mem_metricSegment_iff.mp hzy'y
      have h2 : 0 ≤ dist z y := dist_nonneg
      linarith [dist_comm z y', dist_comm y' y]

/-- Every metric segment $[x, y]_T$ in a metric tree is an $\mathbb{R}$-subtree. -/
theorem isRealSubtree_metricSegment (x y : T) : IsRealSubtree T (metricSegment T x y) := by
  refine ⟨⟨x, left_mem_metricSegment x y⟩, fun u hu v hv z hz ↦ ?_⟩
  have h1 := mem_metricSegment_iff.mp hu
  have h2 := mem_metricSegment_iff.mp hv
  have h3 := mem_metricSegment_iff.mp hz
  have huv := IsRealTree.dist_eq_abs_sub_of_mem_metricSegment hu hv
  have htri_xz := dist_triangle x u z
  have htri_zy := dist_triangle z v y
  have htri_xy := dist_triangle x z y
  rcases le_total (dist x u) (dist x v) with hle | hle
  · rw [abs_of_nonpos (sub_nonpos.mpr hle)] at huv
    exact mem_metricSegment_iff.mpr (by linarith)
  · rw [abs_of_nonneg (sub_nonneg.mpr hle)] at huv
    have htri_xv := dist_triangle x v z
    have htri_zu := dist_triangle z u y
    exact mem_metricSegment_iff.mpr (by linarith [dist_comm u z, dist_comm v z])

/-- Every metric segment $[x, y]_T$ in a metric tree is compact. -/
theorem isCompact_metricSegment (x y : T) : IsCompact (metricSegment T x y) := by
  have hrange :
      Set.range (fun s : Set.Icc (0 : ℝ) (dist x y) ↦
        (IsRealTree.metricSegmentIsometryEquiv x y s : T)) = metricSegment T x y := by
    ext z
    constructor
    · rintro ⟨s, rfl⟩
      exact (IsRealTree.metricSegmentIsometryEquiv x y s).2
    · intro hz
      refine ⟨(IsRealTree.metricSegmentIsometryEquiv x y).symm ⟨z, hz⟩, ?_⟩
      exact congrArg Subtype.val
        ((IsRealTree.metricSegmentIsometryEquiv x y).apply_symm_apply ⟨z, hz⟩)
  rw [← hrange]
  have : CompactSpace (Set.Icc (0 : ℝ) (dist x y)) := isCompact_iff_compactSpace.mp isCompact_Icc
  exact isCompact_range
    (continuous_subtype_val.comp (IsRealTree.metricSegmentIsometryEquiv x y).continuous)

/-- Every metric segment $[x, y]_T$ in a metric tree is closed. -/
theorem isClosed_metricSegment (x y : T) : IsClosed (metricSegment T x y) :=
  (isCompact_metricSegment x y).isClosed

/-- Every metric segment $[x, y]_T$ in a metric tree is separable. -/
theorem isSeparable_metricSegment (x y : T) :
    TopologicalSpace.IsSeparable (metricSegment T x y) :=
  (isCompact_metricSegment x y).isSeparable

end RealSubtree

/-! ### 2. Tripod Centers and Nearest-Point Metric Projections -/

section TripodAndProjection

variable {T : Type*} [MetricSpace T] [IsRealTree T]

/-- Every triple of points $x, y, z$ in a metric tree admits a tripod center $m$ lying
simultaneously on $[x, y]_T$, $[y, z]_T$, and $[x, z]_T$. -/
theorem IsRealTree.exists_tripodCenter (x y z : T) :
    ∃ m : T, m ∈ metricSegment T x y ∧ m ∈ metricSegment T y z ∧ m ∈ metricSegment T x z := by
  have hs0 : 0 ≤ gromovProduct x y z := gromovProduct_nonneg x y z
  have hs1 : gromovProduct x y z ≤ dist x y := by
    rw [gromovProduct_eq]
    linarith [dist_triangle x y z]
  let m := IsRealTree.pointAtDist x y ⟨gromovProduct x y z, hs0, hs1⟩
  have hm_xy : m ∈ metricSegment T x y := IsRealTree.pointAtDist_mem_metricSegment x y _
  have hxm : dist x m = gromovProduct x y z := IsRealTree.dist_left_pointAtDist x y _
  have hmy : dist m y = dist x y - gromovProduct x y z := IsRealTree.dist_pointAtDist_right x y _
  have hm_xz : m ∈ metricSegment T x z := by
    rcases IsRealTree.metricSegment_subset_union x z y hm_xy with h | h
    · exact h
    · have hzm := mem_metricSegment_iff.mp h
      have hgp := gromovProduct_eq x y z
      have htri := dist_triangle x m z
      have hmy' : dist m y = (dist x y + dist y z - dist x z) / 2 := by linarith
      have hzm_eq : dist z m = (dist x z + dist y z - dist x y) / 2 := by
        linarith [dist_comm z y]
      exact mem_metricSegment_iff.mpr (by linarith [dist_comm m z])
  have hm_yz : m ∈ metricSegment T y z := by
    have hxmz := mem_metricSegment_iff.mp hm_xz
    have hgp := gromovProduct_eq x y z
    exact mem_metricSegment_iff.mpr (by linarith [dist_comm y m])
  exact ⟨m, hm_xy, hm_yz, hm_xz⟩

private lemma exists_mem_of_dist_add_dist_le_infDist [CompleteSpace T] {S : Set T}
    (hS : IsRealSubtree T S) (hclosed : IsClosed S) (t : T) :
    ∃ s ∈ S, dist t s = Metric.infDist t S := by
  have hne := hS.1
  have hseq : ∀ n : ℕ, ∃ u ∈ S, dist t u < Metric.infDist t S + 1 / ((n : ℝ) + 1) := fun n ↦
    (Metric.infDist_lt_iff hne).mp (lt_add_of_pos_right _ (by positivity))
  choose u huS hu_lt using hseq
  have hinf_le : ∀ v ∈ S, Metric.infDist t S ≤ dist t v :=
    fun _ hv ↦ Metric.infDist_le_dist_of_mem hv
  have hcauchy : CauchySeq u := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (2 / ε)
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    obtain ⟨w, hwu, hwm, hwn⟩ := IsRealTree.exists_tripodCenter t (u m) (u n)
    have hwS : w ∈ S := hS.2 (u m) (huS m) (u n) (huS n) hwm
    have htw : Metric.infDist t S ≤ dist t w := hinf_le w hwS
    have h1 := mem_metricSegment_iff.mp hwu
    have h2 := mem_metricSegment_iff.mp hwm
    have h3 := mem_metricSegment_iff.mp hwn
    have hdm : 1 / ((m : ℝ) + 1) < ε / 2 := by
      have hm_gt : 2 / ε < (m : ℝ) + 1 :=
        lt_of_lt_of_le hN (by exact_mod_cast Nat.le_succ_of_le hm)
      rw [div_lt_iff₀ (by positivity)]
      have hmul := (div_lt_iff₀ hε).mp hm_gt
      linarith
    have hdn : 1 / ((n : ℝ) + 1) < ε / 2 := by
      have hn_gt : 2 / ε < (n : ℝ) + 1 :=
        lt_of_lt_of_le hN (by exact_mod_cast Nat.le_succ_of_le hn)
      rw [div_lt_iff₀ (by positivity)]
      have hmul := (div_lt_iff₀ hε).mp hn_gt
      linarith
    have hm_lt := hu_lt m
    have hn_lt := hu_lt n
    linarith [dist_comm (u m) w]
  obtain ⟨s, hs_lim⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hsS : s ∈ S := hclosed.mem_of_tendsto hs_lim (Filter.Eventually.of_forall huS)
  refine ⟨s, hsS, le_antisymm ?_ (hinf_le s hsS)⟩
  have hdist_lim : Filter.Tendsto (fun n ↦ dist t (u n)) Filter.atTop (nhds (dist t s)) :=
    (continuous_const.dist continuous_id).continuousAt.tendsto.comp hs_lim
  have hrhs_lim :
      Filter.Tendsto (fun n : ℕ ↦ Metric.infDist t S + 1 / ((n : ℝ) + 1)) Filter.atTop
        (nhds (Metric.infDist t S + 0)) :=
    tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
  rw [add_zero] at hrhs_lim
  exact le_of_tendsto_of_tendsto hdist_lim hrhs_lim
    (Filter.Eventually.of_forall fun n ↦ (hu_lt n).le)

/-- In a complete metric tree $T$, every closed $\mathbb{R}$-subtree $S$ admits a unique
nearest point $s \in S$ achieving $\mathrm{dist}(t, s) = \mathrm{infDist}(t, S)$ for each
$t \in T$. -/
theorem IsRealTree.existsUnique_dist_eq_infDist [CompleteSpace T] {S : Set T}
    (hS : IsRealSubtree T S) (hclosed : IsClosed S) (t : T) :
    ∃! s, s ∈ S ∧ dist t s = Metric.infDist t S := by
  obtain ⟨s, hsS, hs_eq⟩ := exists_mem_of_dist_add_dist_le_infDist hS hclosed t
  refine ⟨s, ⟨hsS, hs_eq⟩, fun s' ⟨hs'S, hs'_eq⟩ ↦ ?_⟩
  obtain ⟨m, hmt, hms, hms'⟩ := IsRealTree.exists_tripodCenter t s s'
  have hmS : m ∈ S := hS.2 s hsS s' hs'S hms
  have htm : Metric.infDist t S ≤ dist t m := Metric.infDist_le_dist_of_mem hmS
  have h1 := mem_metricSegment_iff.mp hmt
  have h2 := mem_metricSegment_iff.mp hms
  have h3 := mem_metricSegment_iff.mp hms'
  have hd1 : 0 ≤ dist m s := dist_nonneg
  have hd2 : 0 ≤ dist m s' := dist_nonneg
  have hdist0 : dist s' s = 0 := by
    rw [dist_comm s' s]
    linarith [dist_comm s m]
  exact dist_eq_zero.mp hdist0

/-- The nearest-point metric projection $P_S(t) \in S$ of $t \in T$ onto a closed
$\mathbb{R}$-subtree $S$ of a complete metric tree $T$. -/
noncomputable def IsRealTree.metricProj [CompleteSpace T] (S : Set T) (hS : IsRealSubtree T S)
    (hclosed : IsClosed S) (t : T) : T :=
  (IsRealTree.existsUnique_dist_eq_infDist hS hclosed t).choose

/-- Definitional unfolding of `PaperLib.Metric.IsRealTree.metricProj`. -/
theorem IsRealTree.metricProj_def [CompleteSpace T] (S : Set T) (hS : IsRealSubtree T S)
    (hclosed : IsClosed S) (t : T) :
    IsRealTree.metricProj S hS hclosed t =
      (IsRealTree.existsUnique_dist_eq_infDist hS hclosed t).choose := by
  unfold IsRealTree.metricProj
  rfl

section MetricProjAPI

variable [CompleteSpace T]

/-- `PaperLib.Metric.IsRealTree.metricProj S hS hclosed t` belongs to $S$. -/
theorem IsRealTree.metricProj_mem {S : Set T} (hS : IsRealSubtree T S) (hclosed : IsClosed S)
    (t : T) : IsRealTree.metricProj S hS hclosed t ∈ S :=
  (IsRealTree.existsUnique_dist_eq_infDist hS hclosed t).choose_spec.1.1

/-- `PaperLib.Metric.IsRealTree.metricProj S hS hclosed t` achieves the infimum distance to $S$. -/
@[simp, grind =]
theorem IsRealTree.dist_metricProj_eq_infDist {S : Set T} (hS : IsRealSubtree T S)
    (hclosed : IsClosed S) (t : T) :
    dist t (IsRealTree.metricProj S hS hclosed t) = Metric.infDist t S :=
  (IsRealTree.existsUnique_dist_eq_infDist hS hclosed t).choose_spec.1.2

/-- Uniqueness characterization of `PaperLib.Metric.IsRealTree.metricProj`: any $s \in S$ achieving
$\mathrm{dist}(t, s) = \mathrm{infDist}(t, S)$ equals $P_S(t)$. -/
theorem IsRealTree.metricProj_eq_of_dist_eq_infDist {S : Set T} (hS : IsRealSubtree T S)
    (hclosed : IsClosed S) {t s : T} (hs : s ∈ S) (hd : dist t s = Metric.infDist t S) :
    IsRealTree.metricProj S hS hclosed t = s :=
  ((IsRealTree.existsUnique_dist_eq_infDist hS hclosed t).unique
    ⟨IsRealTree.metricProj_mem hS hclosed t, IsRealTree.dist_metricProj_eq_infDist hS hclosed t⟩
    ⟨hs, hd⟩)

/-- Every point $t \in S$ is fixed by `PaperLib.Metric.IsRealTree.metricProj S hS hclosed`. -/
@[simp, grind =]
theorem IsRealTree.metricProj_eq_of_mem {S : Set T} (hS : IsRealSubtree T S)
    (hclosed : IsClosed S) {t : T} (ht : t ∈ S) :
    IsRealTree.metricProj S hS hclosed t = t :=
  IsRealTree.metricProj_eq_of_dist_eq_infDist hS hclosed ht
    (by rw [dist_self, Metric.infDist_zero_of_mem ht])

/-- `PaperLib.Metric.IsRealTree.metricProj S hS hclosed` is idempotent. -/
@[simp, grind =]
theorem IsRealTree.metricProj_idem {S : Set T} (hS : IsRealSubtree T S) (hclosed : IsClosed S)
    (t : T) :
    IsRealTree.metricProj S hS hclosed (IsRealTree.metricProj S hS hclosed t) =
      IsRealTree.metricProj S hS hclosed t :=
  IsRealTree.metricProj_eq_of_mem hS hclosed (IsRealTree.metricProj_mem hS hclosed t)

/-- The range of `PaperLib.Metric.IsRealTree.metricProj S hS hclosed` is $S$. -/
@[simp]
theorem IsRealTree.range_metricProj {S : Set T} (hS : IsRealSubtree T S) (hclosed : IsClosed S) :
    Set.range (IsRealTree.metricProj S hS hclosed) = S := by
  ext s
  refine ⟨?_, fun hs ↦ ⟨s, IsRealTree.metricProj_eq_of_mem hS hclosed hs⟩⟩
  rintro ⟨t, rfl⟩
  exact IsRealTree.metricProj_mem hS hclosed t

/-- **Geodesic bridge property**: for every closed $\mathbb{R}$-subtree $S$, every $t \in T$, and
every $u \in S$, the metric projection $P_S(t)$ lies on the metric segment $[t, u]_T$. -/
theorem IsRealTree.metricProj_mem_metricSegment {S : Set T} (hS : IsRealSubtree T S)
    (hclosed : IsClosed S) (t : T) {u : T} (hu : u ∈ S) :
    IsRealTree.metricProj S hS hclosed t ∈ metricSegment T t u := by
  let p := IsRealTree.metricProj S hS hclosed t
  have hpS : p ∈ S := IsRealTree.metricProj_mem hS hclosed t
  have hdp : dist t p = Metric.infDist t S := IsRealTree.dist_metricProj_eq_infDist hS hclosed t
  obtain ⟨m, hmtp, hmpu, hmtu⟩ := IsRealTree.exists_tripodCenter t p u
  have hmS : m ∈ S := hS.2 p hpS u hu hmpu
  have htm : Metric.infDist t S ≤ dist t m := Metric.infDist_le_dist_of_mem hmS
  have h1 := mem_metricSegment_iff.mp hmtp
  have hdmp : 0 ≤ dist m p := dist_nonneg
  have hmp_eq : m = p := dist_eq_zero.mp (by linarith)
  change p ∈ metricSegment T t u
  exact hmp_eq ▸ hmtu

/-- Geodesic characterization of `PaperLib.Metric.IsRealTree.metricProj`: if $s \in S$ lies on
$[t, u]_T$ for every $u \in S$, then $s = P_S(t)$. -/
theorem IsRealTree.metricProj_eq_of_mem_of_mem_metricSegment {S : Set T} (hS : IsRealSubtree T S)
    (hclosed : IsClosed S) {t s : T} (hs : s ∈ S)
    (hseg : ∀ u ∈ S, s ∈ metricSegment T t u) :
    IsRealTree.metricProj S hS hclosed t = s := by
  refine IsRealTree.metricProj_eq_of_dist_eq_infDist hS hclosed hs ?_
  refine le_antisymm ?_ (Metric.infDist_le_dist_of_mem hs)
  rw [Metric.le_infDist hS.1]
  intro u hu
  have h := mem_metricSegment_iff.mp (hseg u hu)
  have hd : 0 ≤ dist s u := dist_nonneg
  linarith

/-- Non-expansiveness of the nearest-point metric projection onto a closed $\mathbb{R}$-subtree. -/
theorem IsRealTree.dist_metricProj_le {S : Set T} (hS : IsRealSubtree T S) (hclosed : IsClosed S)
    (x y : T) :
    dist (IsRealTree.metricProj S hS hclosed x) (IsRealTree.metricProj S hS hclosed y) ≤
      dist x y := by
  set px := IsRealTree.metricProj S hS hclosed x
  set py := IsRealTree.metricProj S hS hclosed y
  have hpxS : px ∈ S := IsRealTree.metricProj_mem hS hclosed x
  have hpyS : py ∈ S := IsRealTree.metricProj_mem hS hclosed y
  have hx_py := mem_metricSegment_iff.mp
    (IsRealTree.metricProj_mem_metricSegment hS hclosed x hpyS)
  have hy_px := mem_metricSegment_iff.mp
    (IsRealTree.metricProj_mem_metricSegment hS hclosed y hpxS)
  have hd1 : 0 ≤ dist x px := dist_nonneg
  have hd2 : 0 ≤ dist y py := dist_nonneg
  have hd3 : 0 ≤ dist x y := dist_nonneg
  rcases le_max_iff.mp (IsRealTree.four_point_ineq x py y px) with h1 | h2
  · linarith [dist_comm py px]
  · linarith [dist_comm py px, dist_comm py y]

/-- `PaperLib.Metric.IsRealTree.metricProj S hS hclosed` is $1$-Lipschitz (`LipschitzWith 1`). -/
theorem IsRealTree.lipschitzWith_metricProj {S : Set T} (hS : IsRealSubtree T S)
    (hclosed : IsClosed S) : LipschitzWith 1 (IsRealTree.metricProj S hS hclosed) :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    simpa using IsRealTree.dist_metricProj_le hS hclosed x y

/-- `PaperLib.Metric.IsRealTree.metricProj S hS hclosed` is globally Lipschitz
(`Metric.IsLipschitz`). -/
theorem IsRealTree.isLipschitz_metricProj {S : Set T} (hS : IsRealSubtree T S)
    (hclosed : IsClosed S) : IsLipschitz (IsRealTree.metricProj S hS hclosed) :=
  (IsRealTree.lipschitzWith_metricProj hS hclosed).isLipschitz

/-- The optimal Lipschitz seminorm of `PaperLib.Metric.IsRealTree.metricProj S hS hclosed` is at
most $1$. -/
theorem IsRealTree.lipschitzSeminorm_metricProj_le_one {S : Set T} (hS : IsRealSubtree T S)
    (hclosed : IsClosed S) : lipschitzSeminorm (IsRealTree.metricProj S hS hclosed) ≤ 1 := by
  simpa using lipschitzSeminorm_le_coe (IsRealTree.lipschitzWith_metricProj hS hclosed)

/-- If $A$ and $B$ are closed $\mathbb{R}$-subtrees with nonempty intersection, then
$P_A(P_B(t)) \in A \cap B$ for every $t \in T$. -/
theorem IsRealTree.metricProj_mem_inter {A B : Set T} (hA : IsRealSubtree T A)
    (hAc : IsClosed A) (hB : IsRealSubtree T B) (hBc : IsClosed B)
    (hne : (A ∩ B).Nonempty) (t : T) :
    IsRealTree.metricProj A hA hAc (IsRealTree.metricProj B hB hBc t) ∈ A ∩ B := by
  rcases hne with ⟨u, huA, huB⟩
  refine ⟨IsRealTree.metricProj_mem hA hAc _, ?_⟩
  have hseg :
      IsRealTree.metricProj A hA hAc (IsRealTree.metricProj B hB hBc t) ∈
        metricSegment T (IsRealTree.metricProj B hB hBc t) u :=
    IsRealTree.metricProj_mem_metricSegment hA hAc _ huA
  exact hB.2 _ (IsRealTree.metricProj_mem hB hBc t) u huB hseg

/-- Composition law for intersecting closed $\mathbb{R}$-subtrees: if $(A \cap B)$ is nonempty,
then $P_A(P_B(t)) = P_{A \cap B}(t)$ for every $t \in T$. -/
theorem IsRealTree.metricProj_comp_metricProj {A B : Set T} (hA : IsRealSubtree T A)
    (hAc : IsClosed A) (hB : IsRealSubtree T B) (hBc : IsClosed B)
    (hne : (A ∩ B).Nonempty) (t : T) :
    IsRealTree.metricProj A hA hAc (IsRealTree.metricProj B hB hBc t) =
      IsRealTree.metricProj (A ∩ B) (hA.inter hB hne) (hAc.inter hBc) t := by
  symm
  refine IsRealTree.metricProj_eq_of_mem_of_mem_metricSegment (hA.inter hB hne) (hAc.inter hBc)
    (IsRealTree.metricProj_mem_inter hA hAc hB hBc hne t) fun u hu ↦ ?_
  set pb := IsRealTree.metricProj B hB hBc t
  set q := IsRealTree.metricProj A hA hAc pb
  have h1 : pb ∈ metricSegment T t u :=
    IsRealTree.metricProj_mem_metricSegment hB hBc t hu.2
  have h2 : q ∈ metricSegment T pb u :=
    IsRealTree.metricProj_mem_metricSegment hA hAc pb hu.1
  have hqB : q ∈ B := (IsRealTree.metricProj_mem_inter hA hAc hB hBc hne t).2
  have h3 : pb ∈ metricSegment T t q :=
    IsRealTree.metricProj_mem_metricSegment hB hBc t hqB
  have h1e := mem_metricSegment_iff.mp h1
  have h2e := mem_metricSegment_iff.mp h2
  have h3e := mem_metricSegment_iff.mp h3
  exact mem_metricSegment_iff.mpr (by linarith)

/-- Commutativity of metric projections onto intersecting closed $\mathbb{R}$-subtrees:
$P_A(P_B(t)) = P_B(P_A(t))$ whenever $(A \cap B).\mathrm{Nonempty}$. -/
theorem IsRealTree.metricProj_comm {A B : Set T} (hA : IsRealSubtree T A) (hAc : IsClosed A)
    (hB : IsRealSubtree T B) (hBc : IsClosed B) (hne : (A ∩ B).Nonempty) (t : T) :
    IsRealTree.metricProj A hA hAc (IsRealTree.metricProj B hB hBc t) =
      IsRealTree.metricProj B hB hBc (IsRealTree.metricProj A hA hAc t) := by
  have hne' : (B ∩ A).Nonempty := by rwa [Set.inter_comm]
  rw [IsRealTree.metricProj_comp_metricProj hA hAc hB hBc hne t,
    IsRealTree.metricProj_comp_metricProj hB hBc hA hAc hne' t]
  refine IsRealTree.metricProj_eq_of_dist_eq_infDist (hA.inter hB hne) (hAc.inter hBc)
    (by
      have hmem := IsRealTree.metricProj_mem (hB.inter hA hne') (hBc.inter hAc) t
      exact ⟨hmem.2, hmem.1⟩) ?_
  rw [IsRealTree.dist_metricProj_eq_infDist, Set.inter_comm]

end MetricProjAPI

end TripodAndProjection

/-! ### 3. Unique-Isometric-Arc Characterization of Real Trees -/

section UniqueIsometricArc

private lemma exists_mem_Icc_eq_of_mem_metricSegment {T : Type*} [MetricSpace T] [IsRealTree T]
    {α : Set.Icc (0 : ℝ) 1 → T} (hcont : Continuous α)
    {a b : Set.Icc (0 : ℝ) 1} (hab : a ≤ b) {z : T}
    (hz : z ∈ metricSegment T (α a) (α b)) :
    ∃ c : Set.Icc (0 : ℝ) 1, a ≤ c ∧ c ≤ b ∧ α c = z := by
  by_contra hno
  push Not at hno
  let Iab : Set (Set.Icc (0 : ℝ) 1) := Set.Icc a b
  have hIab_conn : IsPreconnected Iab := isPreconnected_Icc
  let U : Set (Set.Icc (0 : ℝ) 1) := α ⁻¹' {u : T | z ∈ metricSegment T (α a) u ∧ u ≠ z}
  let V : Set (Set.Icc (0 : ℝ) 1) := α ⁻¹' {u : T | z ∉ metricSegment T (α a) u}
  have hU_open : IsOpen U := by
    have hU0 : IsOpen {u : T | z ∈ metricSegment T (α a) u ∧ u ≠ z} := by
      rw [Metric.isOpen_iff]
      rintro u ⟨hzu, huz⟩
      refine ⟨dist u z, dist_pos.mpr huz, fun u' hu' ↦ ?_⟩
      have huu' : dist u' u < dist u z := Metric.mem_ball.mp hu'
      have hu'z : u' ≠ z := fun heq ↦ by subst heq; rw [dist_comm] at huu'; exact lt_irrefl _ huu'
      refine ⟨?_, hu'z⟩
      rcases IsRealTree.metricSegment_subset_union (α a) u' u hzu with h | h
      · exact h
      · have hseg := mem_metricSegment_iff.mp h
        have hd1 : 0 ≤ dist u' z := dist_nonneg
        rw [dist_comm z u] at hseg
        linarith
    exact hU0.preimage hcont
  have hV_open : IsOpen V := by
    have hcl : IsClosed {u : T | z ∈ metricSegment T (α a) u} :=
      isClosed_eq (continuous_const.add (continuous_const.dist continuous_id))
        (continuous_const.dist continuous_id)
    exact hcl.isOpen_compl.preimage hcont
  have hcov : Iab ⊆ U ∪ V := fun c hc ↦ by
    by_cases hzc : z ∈ metricSegment T (α a) (α c)
    · exact Or.inl ⟨hzc, hno c hc.1 hc.2⟩
    · exact Or.inr hzc
  have hbU : (Iab ∩ U).Nonempty := ⟨b, ⟨hab, le_rfl⟩, hz, hno b hab le_rfl⟩
  have haV : (Iab ∩ V).Nonempty := by
    refine ⟨a, ⟨le_rfl, hab⟩, ?_⟩
    change z ∉ metricSegment T (α a) (α a)
    rw [metricSegment_self, Set.mem_singleton_iff]
    exact (hno a le_rfl hab).symm
  obtain ⟨c, -, hcU, hcV⟩ := hIab_conn U V hU_open hV_open hcov hbU haV
  exact hcV hcU.1

private lemma continuous_inj_range_eq_metricSegment {T : Type*} [MetricSpace T] [IsRealTree T]
    {x y : T} {α : Set.Icc (0 : ℝ) 1 → T} (hcont : Continuous α) (hinj : Function.Injective α)
    (h0 : α ⟨0, le_rfl, zero_le_one⟩ = x) (h1 : α ⟨1, zero_le_one, le_rfl⟩ = y) :
    Set.range α = metricSegment T x y := by
  have hsubset : metricSegment T x y ⊆ Set.range α := by
    intro z hz
    have h01 : (⟨0, le_rfl, zero_le_one⟩ : Set.Icc (0 : ℝ) 1) ≤ ⟨1, zero_le_one, le_rfl⟩ :=
      zero_le_one
    have hz' : z ∈ metricSegment T (α ⟨0, le_rfl, zero_le_one⟩) (α ⟨1, zero_le_one, le_rfl⟩) := by
      rwa [h0, h1]
    obtain ⟨c, -, -, hcz⟩ := exists_mem_Icc_eq_of_mem_metricSegment hcont h01 hz'
    exact ⟨c, hcz⟩
  refine Set.Subset.antisymm ?_ hsubset
  rintro w ⟨t, rfl⟩
  by_contra hw_not
  let q : T := (IsRealTree.exists_tripodCenter x y (α t)).choose
  have hq := (IsRealTree.exists_tripodCenter x y (α t)).choose_spec
  have hq_xy : q ∈ metricSegment T x y := hq.1
  have hq_yt : q ∈ metricSegment T y (α t) := hq.2.1
  have hq_xt : q ∈ metricSegment T x (α t) := hq.2.2
  have hq_ne_t : q ≠ α t := fun heq ↦ hw_not (heq ▸ hq_xy)
  obtain ⟨s, hs⟩ := hsubset hq_xy
  have hst : s ≠ t := fun h ↦ hq_ne_t (hs.symm.trans (congrArg α h))
  rcases lt_or_gt_of_ne hst with hlt | hgt
  · have ht_le_1 : t ≤ ⟨1, zero_le_one, le_rfl⟩ := t.2.2
    have hqt1 : q ∈ metricSegment T (α t) (α ⟨1, zero_le_one, le_rfl⟩) := by
      rw [h1, metricSegment_comm]
      exact hq_yt
    obtain ⟨c, htc, -, hcq⟩ := exists_mem_Icc_eq_of_mem_metricSegment hcont ht_le_1 hqt1
    have hcs : c = s := hinj (hcq.trans hs.symm)
    exact not_lt_of_ge (hcs ▸ htc) hlt
  · have h0_le_t : ⟨0, le_rfl, zero_le_one⟩ ≤ t := t.2.1
    have hq0t : q ∈ metricSegment T (α ⟨0, le_rfl, zero_le_one⟩) (α t) := by
      rw [h0]
      exact hq_xt
    obtain ⟨c, -, hct, hcq⟩ := exists_mem_Icc_eq_of_mem_metricSegment hcont h0_le_t hq0t
    have hcs : c = s := hinj (hcq.trans hs.symm)
    exact not_lt_of_ge (hcs ▸ hct) hgt

private lemma dist_eq_of_isometry_Icc {T : Type*} [MetricSpace T] {x y : T}
    {γ : Set.Icc (0 : ℝ) (dist x y) → T} (hγ : Isometry γ)
    (h0 : γ ⟨0, le_rfl, dist_nonneg⟩ = x) (h1 : γ ⟨dist x y, dist_nonneg, le_rfl⟩ = y)
    (s : Set.Icc (0 : ℝ) (dist x y)) :
    dist x (γ s) = s.1 ∧ dist (γ s) y = dist x y - s.1 := by
  have hx : dist x (γ s) = s.1 := by
    calc dist x (γ s) = dist (γ ⟨0, le_rfl, dist_nonneg⟩) (γ s) := by rw [h0]
      _ = dist (0 : ℝ) s.1 := hγ.dist_eq _ _
      _ = s.1 := by rw [Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg s.2.1]
  have hy : dist (γ s) y = dist x y - s.1 := by
    calc dist (γ s) y = dist (γ s) (γ ⟨dist x y, dist_nonneg, le_rfl⟩) := by rw [h1]
      _ = dist s.1 (dist x y) := hγ.dist_eq _ _
      _ = dist x y - s.1 := by
          rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr s.2.2)]
  exact ⟨hx, hy⟩

private lemma isGeodesicSpace_of_exists_isometry_Icc {T : Type*} [MetricSpace T]
    (hgeo : ∀ x y : T, ∃ γ : Set.Icc (0 : ℝ) (dist x y) → T,
      Isometry γ ∧ γ ⟨0, le_rfl, dist_nonneg⟩ = x ∧ γ ⟨dist x y, dist_nonneg, le_rfl⟩ = y) :
    TauCeti.IsGeodesicSpace T where
  exists_isGeodesicSegment x y := by
    obtain ⟨γ, hγ, h0, h1⟩ := hgeo x y
    let σ : ℝ → T := fun t ↦
      γ ⟨max 0 (min 1 t) * dist x y,
        mul_nonneg (le_max_left _ _) dist_nonneg,
        mul_le_of_le_one_left dist_nonneg (max_le zero_le_one (min_le_left _ _))⟩
    refine ⟨σ, ?_, ?_, fun s hs t ht ↦ ?_⟩
    · simp only [σ, min_eq_right zero_le_one, max_self, zero_mul]
      exact h0
    · simp only [σ, min_self, max_eq_right zero_le_one, one_mul]
      exact h1
    · change dist (γ _) (γ _) = |s - t| * dist x y
      rw [hγ.dist_eq]
      change dist (max 0 (min 1 s) * dist x y) (max 0 (min 1 t) * dist x y) = |s - t| * dist x y
      rw [min_eq_right hs.2, max_eq_right hs.1, min_eq_right ht.2, max_eq_right ht.1,
        Real.dist_eq, ← sub_mul, abs_mul, abs_of_nonneg dist_nonneg]

private lemma range_eq_metricSegment_of_unique_arc {T : Type*} [MetricSpace T]
    {x y : T} {γ : Set.Icc (0 : ℝ) (dist x y) → T} (hγ : Isometry γ)
    (h0 : γ ⟨0, le_rfl, dist_nonneg⟩ = x) (h1 : γ ⟨dist x y, dist_nonneg, le_rfl⟩ = y)
    (huniq : ∀ (α : Set.Icc (0 : ℝ) 1 → T), Continuous α → Function.Injective α →
      α ⟨0, le_rfl, zero_le_one⟩ = x → α ⟨1, zero_le_one, le_rfl⟩ = y →
      Set.range α = metricSegment T x y) :
    Set.range γ = metricSegment T x y := by
  by_cases hxy : x = y
  · subst hxy
    ext z
    simp only [Set.mem_range, metricSegment_self, Set.mem_singleton_iff]
    refine ⟨?_, fun hz ↦ ⟨⟨0, le_rfl, dist_nonneg⟩, h0.trans hz.symm⟩⟩
    rintro ⟨s, rfl⟩
    have hs0 : s = ⟨0, le_rfl, dist_nonneg⟩ := Subtype.ext (by
      have h1' : 0 ≤ s.1 := s.2.1
      have h2' : s.1 ≤ 0 := s.2.2.trans_eq (dist_self x)
      exact le_antisymm h2' h1')
    rw [hs0, h0]
  · have hdpos : 0 < dist x y := dist_pos.mpr hxy
    let α : Set.Icc (0 : ℝ) 1 → T := fun t ↦
      γ ⟨t.1 * dist x y, mul_nonneg t.2.1 hdpos.le, mul_le_of_le_one_left hdpos.le t.2.2⟩
    have hα_cont : Continuous α :=
      hγ.continuous.comp (Continuous.subtype_mk (continuous_subtype_val.mul continuous_const) _)
    have hα_inj : Function.Injective α := fun s t hst ↦ by
      have h1' := hγ.injective hst
      have h2' : s.1 * dist x y = t.1 * dist x y := congrArg Subtype.val h1'
      exact Subtype.ext (mul_right_cancel₀ hdpos.ne' h2')
    have hα0 : α ⟨0, le_rfl, zero_le_one⟩ = x := by
      simpa only [α, zero_mul] using h0
    have hα1 : α ⟨1, zero_le_one, le_rfl⟩ = y := by
      simpa only [α, one_mul] using h1
    have hrange_eq : Set.range α = Set.range γ := by
      ext z
      constructor
      · rintro ⟨t, rfl⟩; exact ⟨_, rfl⟩
      · rintro ⟨s, rfl⟩
        refine ⟨⟨s.1 / dist x y, div_nonneg s.2.1 hdpos.le, (div_le_one hdpos).mpr s.2.2⟩, ?_⟩
        dsimp only [α]
        congr 1
        exact Subtype.ext (div_mul_cancel₀ s.1 hdpos.ne')
    rw [← hrange_eq]
    exact huniq α hα_cont hα_inj hα0 hα1

private lemma metricSegment_subset_union_of_unique_arc {T : Type*} [MetricSpace T]
    (hgeo : ∀ x y : T, ∃ γ : Set.Icc (0 : ℝ) (dist x y) → T,
      Isometry γ ∧ γ ⟨0, le_rfl, dist_nonneg⟩ = x ∧ γ ⟨dist x y, dist_nonneg, le_rfl⟩ = y)
    (huniq : ∀ x y : T, ∀ (α : Set.Icc (0 : ℝ) 1 → T), Continuous α → Function.Injective α →
      α ⟨0, le_rfl, zero_le_one⟩ = x → α ⟨1, zero_le_one, le_rfl⟩ = y →
      Set.range α = metricSegment T x y)
    (x y z : T) :
    metricSegment T x z ⊆ metricSegment T x y ∪ metricSegment T y z := by
  by_cases hxz : x = z
  · subst hxz
    rw [metricSegment_self, Set.singleton_subset_iff]
    exact Or.inl (left_mem_metricSegment x y)
  by_cases hxy : x = y
  · subst hxy
    exact Set.subset_union_right
  by_cases hyz : y = z
  · subst hyz
    exact Set.subset_union_left
  obtain ⟨γ₁, hγ₁, hγ₁0, hγ₁1⟩ := hgeo x y
  obtain ⟨γ₂, hγ₂, hγ₂0, hγ₂1⟩ := hgeo y z
  have hR₁ : Set.range γ₁ = metricSegment T x y :=
    range_eq_metricSegment_of_unique_arc hγ₁ hγ₁0 hγ₁1 (huniq x y)
  have hR₂ : Set.range γ₂ = metricSegment T y z :=
    range_eq_metricSegment_of_unique_arc hγ₂ hγ₂0 hγ₂1 (huniq y z)
  have hR₂_closed : IsClosed (Set.range γ₂) := by
    have : CompactSpace (Set.Icc (0 : ℝ) (dist y z)) :=
      isCompact_iff_compactSpace.mp isCompact_Icc
    exact (isCompact_range hγ₂.continuous).isClosed
  let K : Set ℝ := {s : ℝ | ∃ hs : s ∈ Set.Icc (0 : ℝ) (dist x y), γ₁ ⟨s, hs⟩ ∈ Set.range γ₂}
  have hK_ne : K.Nonempty :=
    ⟨dist x y, ⟨dist_nonneg, le_rfl⟩, ⟨⟨0, le_rfl, dist_nonneg⟩, hγ₂0.trans hγ₁1.symm⟩⟩
  have hK_bdd : BddBelow K := ⟨0, fun s ⟨hs, _⟩ ↦ hs.1⟩
  have hK_closed : IsClosed K := by
    have hK_eq : K = Subtype.val '' (γ₁ ⁻¹' Set.range γ₂) := by
      ext s
      constructor
      · rintro ⟨hs, hmem⟩
        exact ⟨⟨s, hs⟩, hmem, rfl⟩
      · rintro ⟨⟨s, hs⟩, hmem, rfl⟩
        exact ⟨hs, hmem⟩
    rw [hK_eq]
    have : CompactSpace (Set.Icc (0 : ℝ) (dist x y)) :=
      isCompact_iff_compactSpace.mp isCompact_Icc
    exact ((hR₂_closed.preimage hγ₁.continuous).isCompact.image continuous_subtype_val).isClosed
  let s₀ : ℝ := sInf K
  have hs₀_mem : s₀ ∈ K := hK_closed.csInf_mem hK_ne hK_bdd
  rcases hs₀_mem with ⟨hs₀_Icc, ⟨t₀, ht₀_eq⟩⟩
  let d₁ : ℝ := s₀
  let d₂ : ℝ := dist y z - t₀.1
  have hd₁ : 0 ≤ d₁ := hs₀_Icc.1
  have hd₂ : 0 ≤ d₂ := sub_nonneg.mpr t₀.2.2
  have hsum_pos : 0 < d₁ + d₂ := by
    by_contra hle
    have h0 : d₁ + d₂ = 0 := le_antisymm (not_lt.mp hle) (add_nonneg hd₁ hd₂)
    have hd₁0 : s₀ = 0 := by linarith
    have ht₀1 : t₀.1 = dist y z := by linarith
    have hx_eq_m : x = γ₁ ⟨s₀, hs₀_Icc⟩ := by
      have : (⟨s₀, hs₀_Icc⟩ : Set.Icc (0 : ℝ) (dist x y)) = ⟨0, le_rfl, dist_nonneg⟩ :=
        Subtype.ext hd₁0
      rw [this, hγ₁0]
    have hz_eq_m : z = γ₂ t₀ := by
      have : t₀ = ⟨dist y z, dist_nonneg, le_rfl⟩ := Subtype.ext ht₀1
      rw [this, hγ₂1]
    exact hxz (hx_eq_m.trans (ht₀_eq.symm.trans hz_eq_m.symm))
  let L : ℝ := d₁ + d₂
  let β₁ : Set.Icc (0 : ℝ) L → Set.Icc (0 : ℝ) (dist x y) := fun u ↦
    ⟨min u.1 d₁, le_min u.2.1 hd₁, (min_le_right _ _).trans hs₀_Icc.2⟩
  let β₂ : Set.Icc (0 : ℝ) L → Set.Icc (0 : ℝ) (dist y z) := fun u ↦
    ⟨t₀.1 + (max u.1 d₁ - d₁), by linarith [t₀.2.1, le_max_right u.1 d₁],
      by have hmax : max u.1 d₁ ≤ L := max_le u.2.2 (by linarith); linarith⟩
  let β : Set.Icc (0 : ℝ) L → T := fun u ↦ if u.1 ≤ d₁ then γ₁ (β₁ u) else γ₂ (β₂ u)
  have hβ_cont : Continuous β := by
    refine continuous_if_le continuous_subtype_val continuous_const
      (hγ₁.continuous.comp (Continuous.subtype_mk
        (continuous_subtype_val.min continuous_const) _)).continuousOn
      (hγ₂.continuous.comp (Continuous.subtype_mk
        (continuous_const.add ((continuous_subtype_val.max continuous_const).sub continuous_const))
        _)).continuousOn fun u hu ↦ ?_
    have h1' : β₁ u = ⟨s₀, hs₀_Icc⟩ := Subtype.ext (by simp [β₁, hu, d₁])
    have h2' : β₂ u = t₀ := Subtype.ext (by simp [β₂, hu])
    rw [h1', h2', ht₀_eq]
  have hβ_inj : Function.Injective β := by
    intro u v huv
    by_cases hu : u.1 ≤ d₁ <;> by_cases hv : v.1 ≤ d₁
    · simp only [β, hu, hv, ↓reduceIte] at huv
      have hval : (β₁ u).1 = (β₁ v).1 := congrArg Subtype.val (hγ₁.injective huv)
      simp only [β₁, min_eq_left hu, min_eq_left hv] at hval
      exact Subtype.ext hval
    · simp only [β, hu, hv, ↓reduceIte] at huv
      have hu_val : (β₁ u).1 = u.1 := min_eq_left hu
      have huK : u.1 ∈ K :=
        ⟨⟨u.2.1, hu.trans hs₀_Icc.2⟩, ⟨β₂ v, by
          have : γ₁ ⟨u.1, u.2.1, hu.trans hs₀_Icc.2⟩ = γ₁ (β₁ u) :=
            congrArg γ₁ (Subtype.ext hu_val.symm)
          exact huv.symm.trans this.symm⟩⟩
      have hu_eq : u.1 = s₀ := le_antisymm hu (csInf_le hK_bdd huK)
      have h1' : γ₁ (β₁ u) = γ₂ t₀ := by
        have hbu : β₁ u = ⟨s₀, hs₀_Icc⟩ := Subtype.ext (hu_val.trans hu_eq)
        rw [hbu, ← ht₀_eq]
      have ht_eq := congrArg Subtype.val (hγ₂.injective (h1'.symm.trans huv))
      have hv_max : max v.1 d₁ = v.1 := max_eq_left (le_of_not_ge hv)
      have hv_eq : v.1 = d₁ := by dsimp only [β₂] at ht_eq; rw [hv_max] at ht_eq; linarith
      exact False.elim (hv hv_eq.le)
    · simp only [β, hu, hv, ↓reduceIte] at huv
      have hv_val : (β₁ v).1 = v.1 := min_eq_left hv
      have hvK : v.1 ∈ K :=
        ⟨⟨v.2.1, hv.trans hs₀_Icc.2⟩, ⟨β₂ u, by
          have : γ₁ ⟨v.1, v.2.1, hv.trans hs₀_Icc.2⟩ = γ₁ (β₁ v) :=
            congrArg γ₁ (Subtype.ext hv_val.symm)
          exact huv.trans this.symm⟩⟩
      have hv_eq : v.1 = s₀ := le_antisymm hv (csInf_le hK_bdd hvK)
      have h1' : γ₁ (β₁ v) = γ₂ t₀ := by
        have hbv : β₁ v = ⟨s₀, hs₀_Icc⟩ := Subtype.ext (hv_val.trans hv_eq)
        rw [hbv, ← ht₀_eq]
      have ht_eq := congrArg Subtype.val (hγ₂.injective (h1'.symm.trans huv.symm))
      have hu_max : max u.1 d₁ = u.1 := max_eq_left (le_of_not_ge hu)
      have hu_eq : u.1 = d₁ := by dsimp only [β₂] at ht_eq; rw [hu_max] at ht_eq; linarith
      exact False.elim (hu hu_eq.le)
    · simp only [β, hu, hv, ↓reduceIte] at huv
      have ht_eq := congrArg Subtype.val (hγ₂.injective huv)
      have hu_max : max u.1 d₁ = u.1 := max_eq_left (le_of_not_ge hu)
      have hv_max : max v.1 d₁ = v.1 := max_eq_left (le_of_not_ge hv)
      dsimp only [β₂] at ht_eq
      rw [hu_max, hv_max] at ht_eq
      exact Subtype.ext (by linarith)
  let α : Set.Icc (0 : ℝ) 1 → T := fun r ↦
    β ⟨r.1 * L, mul_nonneg r.2.1 hsum_pos.le, mul_le_of_le_one_left hsum_pos.le r.2.2⟩
  have hα_cont : Continuous α :=
    hβ_cont.comp (Continuous.subtype_mk (continuous_subtype_val.mul continuous_const) _)
  have hα_inj : Function.Injective α := fun r₁ r₂ h ↦ by
    have := congrArg Subtype.val (hβ_inj h)
    exact Subtype.ext (mul_right_cancel₀ hsum_pos.ne' this)
  have hα0 : α ⟨0, le_rfl, zero_le_one⟩ = x := by
    dsimp only [α, β]
    have h0le : (0 : ℝ) * L ≤ d₁ := by simp [hd₁]
    simp only [h0le, ↓reduceIte]
    have : β₁ ⟨(0 : ℝ) * L, mul_nonneg le_rfl hsum_pos.le,
        mul_le_of_le_one_left hsum_pos.le zero_le_one⟩ = ⟨0, le_rfl, dist_nonneg⟩ :=
      Subtype.ext (by simp [β₁, hd₁])
    rw [this, hγ₁0]
  have hα1 : α ⟨1, zero_le_one, le_rfl⟩ = z := by
    dsimp only [α, β]
    by_cases h1le : (1 : ℝ) * L ≤ d₁
    · simp only [h1le, ↓reduceIte]
      have hd₂0 : d₂ = 0 := by linarith
      have ht₀1 : t₀ = ⟨dist y z, dist_nonneg, le_rfl⟩ := Subtype.ext (by linarith)
      have h1s : β₁ ⟨(1 : ℝ) * L, mul_nonneg zero_le_one hsum_pos.le,
          mul_le_of_le_one_left hsum_pos.le le_rfl⟩ = ⟨s₀, hs₀_Icc⟩ :=
        Subtype.ext (by simp [β₁, d₁, L, hd₂0])
      rw [h1s, ← ht₀_eq, ht₀1, hγ₂1]
    · simp only [h1le, ↓reduceIte]
      have h1max : max ((1 : ℝ) * L) d₁ = L := by
        rw [one_mul]; exact max_eq_left (by linarith)
      have : β₂ ⟨(1 : ℝ) * L, mul_nonneg zero_le_one hsum_pos.le,
          mul_le_of_le_one_left hsum_pos.le le_rfl⟩ = ⟨dist y z, dist_nonneg, le_rfl⟩ :=
        Subtype.ext (by dsimp only [β₂]; rw [h1max]; dsimp only [L, d₂]; ring)
      rw [this, hγ₂1]
  have hα_range : Set.range α = metricSegment T x z := huniq x z α hα_cont hα_inj hα0 hα1
  rw [← hα_range]
  rintro _ ⟨r, rfl⟩
  dsimp only [α, β]
  by_cases hr : r.1 * L ≤ d₁
  · simp only [hr, ↓reduceIte]
    exact Or.inl (hR₁ ▸ Set.mem_range_self _)
  · simp only [hr, ↓reduceIte]
    exact Or.inr (hR₂ ▸ Set.mem_range_self _)

private lemma four_point_ineq_of_zero_thin {T : Type*} [MetricSpace T]
    (hgeo : ∀ x y : T, ∃ γ : Set.Icc (0 : ℝ) (dist x y) → T,
      Isometry γ ∧ γ ⟨0, le_rfl, dist_nonneg⟩ = x ∧ γ ⟨dist x y, dist_nonneg, le_rfl⟩ = y)
    (hthin : ∀ x y z : T, metricSegment T x z ⊆ metricSegment T x y ∪ metricSegment T y z)
    (x y z w : T) :
    dist x y + dist z w ≤ max (dist x z + dist y w) (dist x w + dist y z) := by
  -- Use a tripod point m ∈ [x, y] ∩ [x, z] ∩ [y, z] obtained by maximizing distance along [x, y]
  -- in [x, z], then apply 0-thinness to w.
  have hex_tripod : ∀ a b c : T,
      ∃ m : T, m ∈ metricSegment T a b ∧ m ∈ metricSegment T b c ∧ m ∈ metricSegment T a c := by
    intro a b c
    obtain ⟨γ, hγ, h0, h1⟩ := hgeo a b
    have hs0 : 0 ≤ gromovProduct a b c := gromovProduct_nonneg a b c
    have hs1 : gromovProduct a b c ≤ dist a b := by
      rw [gromovProduct_eq]; linarith [dist_triangle a b c]
    let m := γ ⟨gromovProduct a b c, hs0, hs1⟩
    obtain ⟨ham, hmb⟩ := dist_eq_of_isometry_Icc hγ h0 h1 ⟨gromovProduct a b c, hs0, hs1⟩
    have hm_ab : m ∈ metricSegment T a b := mem_metricSegment_iff.mpr (by linarith)
    have hm_ac : m ∈ metricSegment T a c := by
      rcases hthin a c b hm_ab with h | h
      · exact h
      · have hcm := mem_metricSegment_iff.mp h
        have hgp := gromovProduct_eq a b c
        have htri := dist_triangle a m c
        exact mem_metricSegment_iff.mpr (by linarith [dist_comm c b, dist_comm c m])
    have hm_bc : m ∈ metricSegment T b c := by
      have h1' := mem_metricSegment_iff.mp hm_ac
      have hgp := gromovProduct_eq a b c
      exact mem_metricSegment_iff.mpr (by linarith [dist_comm b m])
    exact ⟨m, hm_ab, hm_bc, hm_ac⟩
  obtain ⟨m, hm_xy, hm_yz, hm_xz⟩ := hex_tripod x y z
  have hxy := mem_metricSegment_iff.mp hm_xy
  have hyz := mem_metricSegment_iff.mp hm_yz
  have hxz := mem_metricSegment_iff.mp hm_xz
  rcases hthin x w y hm_xy with hm_xw | hm_wy
  · have hxw := mem_metricSegment_iff.mp hm_xw
    have htri := dist_triangle z m w
    have h1 : dist x y + dist z w ≤ dist x w + dist y z := by
      linarith [dist_comm y m, dist_comm z m]
    exact h1.trans (le_max_right _ _)
  · have hwy := mem_metricSegment_iff.mp hm_wy
    rcases hthin x w z hm_xz with hm_xw | hm_wz
    · have hxw := mem_metricSegment_iff.mp hm_xw
      have htri := dist_triangle z m w
      have h1 : dist x y + dist z w ≤ dist x w + dist y z := by
        linarith [dist_comm y m, dist_comm z m]
      exact h1.trans (le_max_right _ _)
    · have hwz := mem_metricSegment_iff.mp hm_wz
      have h1 : dist x y + dist z w ≤ dist x z + dist y w := by
        linarith [dist_comm y w, dist_comm w y, dist_comm z w, dist_comm w z, dist_comm z m]
      exact h1.trans (le_max_left _ _)

/-- **Unique-isometric-arc characterization of $\mathbb{R}$-trees**: a metric space $T$ is a
metric tree (`Metric.IsRealTree T`) if and only if every pair of points $x, y \in T$ is joined
by an isometric embedding $\gamma : [0, \mathrm{dist}(x, y)] \to T$ and every continuous
injection $\alpha : [0, 1] \to T$ joining $x$ to $y$ has image equal to
`Metric.metricSegment T x y`. -/
theorem isRealTree_iff_unique_isometric_arc (T : Type*) [MetricSpace T] :
    IsRealTree T ↔
      ∀ x y : T,
        (∃ γ : Set.Icc (0 : ℝ) (dist x y) → T,
          Isometry γ ∧ γ ⟨0, le_rfl, dist_nonneg⟩ = x ∧
            γ ⟨dist x y, dist_nonneg, le_rfl⟩ = y) ∧
        ∀ (α : Set.Icc (0 : ℝ) 1 → T), Continuous α → Function.Injective α →
          α ⟨0, le_rfl, zero_le_one⟩ = x → α ⟨1, zero_le_one, le_rfl⟩ = y →
          Set.range α = metricSegment T x y := by
  constructor
  · intro hT x y
    refine ⟨?_, fun α hcont hinj h0 h1 ↦
      continuous_inj_range_eq_metricSegment hcont hinj h0 h1⟩
    let γ : Set.Icc (0 : ℝ) (dist x y) → T := fun s ↦
      (IsRealTree.metricSegmentIsometryEquiv x y s : T)
    refine ⟨γ, isometry_subtype_coe.comp (IsRealTree.metricSegmentIsometryEquiv x y).isometry,
      ?_, ?_⟩
    · apply (dist_eq_zero.mp ?_).symm
      change dist x (IsRealTree.pointAtDist x y ⟨0, le_rfl, dist_nonneg⟩) = 0
      rw [IsRealTree.dist_left_pointAtDist]
    · apply dist_eq_zero.mp
      change dist (IsRealTree.pointAtDist x y ⟨dist x y, dist_nonneg, le_rfl⟩) y = 0
      rw [IsRealTree.dist_pointAtDist_right, sub_self]
  · intro h
    have hgeo : ∀ x y : T, ∃ γ : Set.Icc (0 : ℝ) (dist x y) → T,
        Isometry γ ∧ γ ⟨0, le_rfl, dist_nonneg⟩ = x ∧ γ ⟨dist x y, dist_nonneg, le_rfl⟩ = y :=
      fun x y ↦ (h x y).1
    have huniq : ∀ x y : T, ∀ (α : Set.Icc (0 : ℝ) 1 → T), Continuous α → Function.Injective α →
        α ⟨0, le_rfl, zero_le_one⟩ = x → α ⟨1, zero_le_one, le_rfl⟩ = y →
        Set.range α = metricSegment T x y :=
      fun x y ↦ (h x y).2
    refine { toIsGeodesicSpace := isGeodesicSpace_of_exists_isometry_Icc hgeo
             isGromovHyperbolicWith_zero := ?_ }
    rw [isGromovHyperbolicWith_iff_four_point]
    refine ⟨le_rfl, fun x y z w ↦ ?_⟩
    simpa only [mul_zero, add_zero] using
      four_point_ineq_of_zero_thin hgeo
        (metricSegment_subset_union_of_unique_arc hgeo huniq) x y z w

end UniqueIsometricArc

/-! ### 4. Rooted Tree Partial Order -/

section RootedTreeOrder

section RootedTreeOrderBasic

variable {T : Type*} [MetricSpace T]

/-- The rooted geodesic partial order on a metric space $T$ (and in particular on a metric tree)
with root $x_0$: $p \le_{x_0} q$ if and only if $p$ lies on the metric segment $[x_0, q]_T$. -/
@[expose] def IsRealTree.treeLE (x₀ p q : T) : Prop :=
  p ∈ metricSegment T x₀ q

/-- Definitional unfolding of `PaperLib.Metric.IsRealTree.treeLE`. -/
theorem IsRealTree.treeLE_def (x₀ p q : T) :
    IsRealTree.treeLE x₀ p q = (p ∈ metricSegment T x₀ q) := rfl

/-- Characterization of `PaperLib.Metric.IsRealTree.treeLE x₀ p q` as membership in
$[x_0, q]_T$. -/
@[simp, grind =]
theorem IsRealTree.treeLE_iff {x₀ p q : T} :
    IsRealTree.treeLE x₀ p q ↔ p ∈ metricSegment T x₀ q := Iff.rfl

/-- Reflexivity of the rooted tree order: $p \le_{x_0} p$. -/
theorem IsRealTree.treeLE_refl (x₀ p : T) : IsRealTree.treeLE x₀ p p :=
  right_mem_metricSegment x₀ p

/-- Antisymmetry of the rooted tree order: $p \le_{x_0} q$ and $q \le_{x_0} p$ imply $p = q$. -/
theorem IsRealTree.treeLE_antisymm {x₀ p q : T} (hpq : IsRealTree.treeLE x₀ p q)
    (hqp : IsRealTree.treeLE x₀ q p) : p = q := by
  have h1 := mem_metricSegment_iff.mp hpq
  have h2 := mem_metricSegment_iff.mp hqp
  have hd : 0 ≤ dist p q := dist_nonneg
  exact dist_eq_zero.mp (by linarith [dist_comm p q])

/-- The root $x_0$ is the least element for `PaperLib.Metric.IsRealTree.treeLE x₀`. -/
theorem IsRealTree.treeLE_zero_left (x₀ p : T) : IsRealTree.treeLE x₀ x₀ p :=
  left_mem_metricSegment x₀ p

/-- Distance monotonicity along the rooted tree order: $p \le_{x_0} q$ implies
$\mathrm{dist}(x_0, p) \le \mathrm{dist}(x_0, q)$. -/
theorem IsRealTree.dist_le_of_treeLE {x₀ p q : T} (hpq : IsRealTree.treeLE x₀ p q) :
    dist x₀ p ≤ dist x₀ q := by
  have h := mem_metricSegment_iff.mp hpq
  have hd : 0 ≤ dist p q := dist_nonneg
  linarith

end RootedTreeOrderBasic

section RootedTreeOrderRealTree

variable {T : Type*} [MetricSpace T] [IsRealTree T]

/-- Equivalent segment-inclusion characterization of the rooted tree order in a metric tree:
$p \le_{x_0} q \iff [x_0, p]_T \subseteq [x_0, q]_T$. -/
theorem IsRealTree.treeLE_iff_metricSegment_subset {x₀ p q : T} :
    IsRealTree.treeLE x₀ p q ↔ metricSegment T x₀ p ⊆ metricSegment T x₀ q := by
  refine ⟨fun hpq ↦ ?_, fun hsub ↦ hsub (right_mem_metricSegment x₀ p)⟩
  exact (isRealSubtree_metricSegment x₀ q).2 x₀ (left_mem_metricSegment x₀ q) p hpq

/-- Transitivity of the rooted tree order in a metric tree: $p \le_{x_0} q$ and $q \le_{x_0} r$
imply $p \le_{x_0} r$. -/
theorem IsRealTree.treeLE_trans {x₀ p q r : T} (hpq : IsRealTree.treeLE x₀ p q)
    (hqr : IsRealTree.treeLE x₀ q r) : IsRealTree.treeLE x₀ p r :=
  (IsRealTree.treeLE_iff_metricSegment_subset.mp hqr) hpq

/-- Totality of the rooted tree order on every rooted segment $[x_0, r]_T$: any two ancestors of
$r$ are comparable, ordered by their distance from $x_0$. -/
theorem IsRealTree.treeLE_total_of_treeLE {x₀ p q r : T} (hpr : IsRealTree.treeLE x₀ p r)
    (hqr : IsRealTree.treeLE x₀ q r) :
    IsRealTree.treeLE x₀ p q ∨ IsRealTree.treeLE x₀ q p := by
  have hp := mem_metricSegment_iff.mp hpr
  have hq := mem_metricSegment_iff.mp hqr
  have hpq := IsRealTree.dist_eq_abs_sub_of_mem_metricSegment hpr hqr
  rcases le_total (dist x₀ p) (dist x₀ q) with hle | hle
  · left
    rw [abs_of_nonpos (sub_nonpos.mpr hle)] at hpq
    exact mem_metricSegment_iff.mpr (by linarith)
  · right
    rw [abs_of_nonneg (sub_nonneg.mpr hle)] at hpq
    exact mem_metricSegment_iff.mpr (by linarith [dist_comm p q])

end RootedTreeOrderRealTree

end RootedTreeOrder

/-! ### 5. Completeness of `Metric.StarTree` and Concrete Witnesses -/

section ConcreteWitnesses

/-- Every metric star tree `Metric.StarTree ι` is a complete metric space. -/
instance instCompleteSpaceStarTree {ι : Type*} : CompleteSpace (StarTree ι) := by
  refine _root_.Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hdist_c : CauchySeq (fun n ↦ dist (StarTree.center : StarTree ι) (u n)) :=
    (LipschitzWith.dist_right (StarTree.center : StarTree ι)).uniformContinuous.comp_cauchySeq hu
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hdist_c
  have hL_nonneg : 0 ≤ L :=
    ge_of_tendsto hL (Filter.Eventually.of_forall fun _ ↦ dist_nonneg)
  have hL_le_one : L ≤ 1 := by
    refine le_of_tendsto hL (Filter.Eventually.of_forall fun n ↦ ?_)
    rcases StarTree.eq_center_or_spoke (u n) with h | ⟨i, r, h⟩
    · rw [h, dist_self]; exact zero_le_one
    · rw [h, StarTree.dist_center_spoke]; exact r.2.2
  by_cases hL0 : L = 0
  · refine ⟨StarTree.center, ?_⟩
    rw [tendsto_iff_dist_tendsto_zero]
    simpa only [dist_comm, hL0] using hL
  · have hL_pos : 0 < L := lt_of_le_of_ne hL_nonneg (Ne.symm hL0)
    rw [_root_.Metric.tendsto_atTop] at hL
    obtain ⟨N₁, hN₁⟩ := hL (L / 2) (half_pos hL_pos)
    rw [_root_.Metric.cauchySeq_iff] at hu
    obtain ⟨N₂, hN₂⟩ := hu (L / 2) (half_pos hL_pos)
    let N := max N₁ N₂
    have hN_dist : L / 2 < dist (StarTree.center : StarTree ι) (u N) := by
      have h := hN₁ N (le_max_left _ _)
      rw [Real.dist_eq] at h
      linarith [(abs_lt.mp h).1]
    rcases StarTree.eq_center_or_spoke (u N) with hNc | ⟨i₀, r₀, hNs⟩
    · exfalso; rw [hNc, dist_self] at hN_dist; linarith
    refine ⟨StarTree.spoke i₀ ⟨L, hL_pos, hL_le_one⟩, ?_⟩
    rw [_root_.Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨M, hM⟩ := hL ε hε
    refine ⟨max M N, fun n hn ↦ ?_⟩
    have hnN₁ : N₁ ≤ n := (le_max_left N₁ N₂).trans ((le_max_right M N).trans hn)
    have hnN₂ : N₂ ≤ n := (le_max_right N₁ N₂).trans ((le_max_right M N).trans hn)
    have hn_dist : L / 2 < dist (StarTree.center : StarTree ι) (u n) := by
      have h := hN₁ n hnN₁
      rw [Real.dist_eq] at h
      linarith [(abs_lt.mp h).1]
    rcases StarTree.eq_center_or_spoke (u n) with hnc | ⟨j, r, hns⟩
    · exfalso; rw [hnc, dist_self] at hn_dist; linarith
    have hji₀ : j = i₀ := by
      by_contra hne
      have hclose := hN₂ n hnN₂ N (le_max_right _ _)
      rw [hns, hNs, StarTree.dist_spoke_spoke_ne hne] at hclose
      rw [hns, StarTree.dist_center_spoke] at hn_dist
      rw [hNs, StarTree.dist_center_spoke] at hN_dist
      linarith
    subst hji₀
    rw [hns, StarTree.dist_spoke_spoke_same]
    have hM' := hM n ((le_max_left M N).trans hn)
    rw [hns, StarTree.dist_center_spoke, Real.dist_eq] at hM'
    exact hM'

/-- Witness on $\mathbb{R}$: the closed unit interval `[0, 1]` is an $\mathbb{R}$-subtree of
$\mathbb{R}$, and its nearest-point projection sends `2` to `1`. -/
theorem metricProj_Icc_zero_one_two :
    IsRealTree.metricProj (Set.Icc (0 : ℝ) 1)
      ((isRealSubtree_iff_isRealTree (S := Set.Icc (0 : ℝ) 1)
        (Set.nonempty_Icc.mpr zero_le_one)).mpr (instIsRealTreeIcc 0 1))
      isClosed_Icc (2 : ℝ) = 1 := by
  refine IsRealTree.metricProj_eq_of_mem_of_mem_metricSegment _ isClosed_Icc
    ⟨zero_le_one, le_rfl⟩ fun u hu ↦ ?_
  rw [mem_metricSegment_iff, Real.dist_eq, Real.dist_eq, Real.dist_eq,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2 - 1),
    abs_of_nonneg (by linarith [hu.2] : (0 : ℝ) ≤ 1 - u),
    abs_of_nonneg (by linarith [hu.2] : (0 : ℝ) ≤ 2 - u)]
  ring

/-- Witness on `Metric.StarTree (Fin 2)`: projecting the tip of spoke `1` onto the closed
$\mathbb{R}$-subtree formed by spoke `0` (including the center) yields `Metric.StarTree.center`. -/
theorem metricProj_starTree_spoke_eq_center :
    let S : Set (StarTree (Fin 2)) :=
      metricSegment (StarTree (Fin 2)) StarTree.center
        (StarTree.spoke 0 ⟨1, zero_lt_one, le_rfl⟩)
    IsRealTree.metricProj S (isRealSubtree_metricSegment _ _) (isClosed_metricSegment _ _)
      (StarTree.spoke 1 ⟨1, zero_lt_one, le_rfl⟩) = StarTree.center := by
  intro S
  refine IsRealTree.metricProj_eq_of_mem_of_mem_metricSegment
    (isRealSubtree_metricSegment _ _) (isClosed_metricSegment _ _)
    (left_mem_metricSegment _ _) fun u hu ↦ ?_
  rcases StarTree.eq_center_or_spoke u with rfl | ⟨i, r, rfl⟩
  · exact right_mem_metricSegment _ _
  · by_cases hi : i = 0
    · subst hi
      rw [mem_metricSegment_iff, StarTree.dist_spoke_center, StarTree.dist_center_spoke,
        StarTree.dist_spoke_spoke_ne (by decide : (1 : Fin 2) ≠ 0)]
    · exfalso
      have h := mem_metricSegment_iff.mp hu
      rw [StarTree.dist_center_spoke, StarTree.dist_center_spoke,
        StarTree.dist_spoke_spoke_ne hi] at h
      linarith [r.2.1]

end ConcreteWitnesses

end Metric

end PaperLib
