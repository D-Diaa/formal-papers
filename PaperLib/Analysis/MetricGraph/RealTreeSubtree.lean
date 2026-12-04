module

public import PaperLib.Analysis.MetricGraph.TreeConvexity
public import PaperLib.Geometry.Metric.RealTree.FourPointConnected
public import PaperLib.Geometry.Metric.RealTree.Projection
public import Mathlib.Topology.Connected.LocallyPathConnected

/-!
# Geodesic Balls, Local Path-Connectedness, and Gate Retractions on Real Trees

Building on the canonical real-tree convexity and nearest-point API in
`PaperLib.Analysis.MetricGraph.TreeConvexity` (`Metric.IsRealTree.closestPoint`,
`Metric.IsRealTree.isPreconnected_iff_isGeodesicallyConvex`),
`PaperLib.Geometry.Metric.RealTree.FourPointConnected` (`PaperLib.Metric.IsRealTree.branchPoint`,
`PaperLib.Metric.FourPointCondition.isRealTree_of_isPreconnected`), and
`PaperLib.Geometry.Metric.RealTree.Projection` (`PaperLib.Metric.IsRealSubtree`), this module
develops:

1. **Metric-segment splitting, geodesic convexity of metric balls, and local path-connectedness**:
   subsegment transitivity (`Metric.mem_metricSegment_of_mem_left`,
   `Metric.mem_metricSegment_of_mem_right`), segment splitting at interior points
   (`Metric.metricSegment_inter_eq_singleton_of_mem`,
   `Metric.IsRealTree.metricSegment_eq_union_of_mem`), path-connectedness of metric segments and
   positive-radius open balls, geodesic convexity of open and closed metric balls
   (`Metric.IsRealTree.metricSegment_subset_ball`,
   `Metric.IsRealTree.metricSegment_subset_closedBall`), and `LocallyPathConnectedSpace` for every
   real tree (`Metric.IsRealTree.locallyPathConnectedSpace`).
2. **Subtype-valued gate retraction and bridge/tower/complement API**:
   for every nonempty compact preconnected subset $K \subseteq T$ of an arbitrary (not necessarily
   complete) real tree $T$, `Metric.realTreeGate hK_ne hK_comp hK_conn : T → K` packages
   `Metric.IsRealTree.closestPoint` into a subtype-valued retraction onto `↥K`, characterized by
   the gate condition $\pi_K(x) \in [x, y]_T$ for all $y \in K$. We prove the bridge distance
   identity $\mathrm{dist}(u, v) = \mathrm{dist}(u, \pi_K(u)) +
   \mathrm{dist}(\pi_K(u), \pi_K(v)) + \mathrm{dist}(\pi_K(v), v)$ whenever
   $[u, v]_T \cap K \neq \emptyset$ (with $[u, v]_T \cap K = [\pi_K(u), \pi_K(v)]_T$),
   $1$-Lipschitzness and continuity without completeness assumptions, tower coherence
   $\pi_{K_1}(\pi_{K_2}(x)) = \pi_{K_1}(x)$ for $K_1 \subseteq K_2$, constancy on preconnected
   subsets of $K^c$, and connectedness of point fibers.
3. **Branching positive witness and planar sharpness counterexample**:
   explicit gate retraction of `Metric.StarTree Bool` onto a closed spoke collapsing the opposite
   spoke to `Metric.StarTree.center`, paired with a compact connected segment in
   $\mathbb{R} \times \mathbb{R}$ (`¬ Metric.IsRealTree (ℝ × ℝ)`) admitting neither a unique
   nearest point nor a gate point.

All results are proved under standard Lean axioms.

## Main declarations

- `Metric.mem_metricSegment_of_mem_left`, `Metric.mem_metricSegment_of_mem_right`,
  `Metric.metricSegment_inter_eq_singleton_of_mem`,
  `Metric.IsRealTree.isPathConnected_metricSegment`,
  `Metric.IsRealTree.metricSegment_eq_union_of_mem`, `Metric.IsRealTree.metricSegment_subset_ball`,
  `Metric.IsRealTree.metricSegment_subset_closedBall`, `Metric.IsRealTree.isPathConnected_ball`,
  `Metric.IsRealTree.locallyPathConnectedSpace`:
  segment splitting, ball convexity, and local path-connectedness.
- `Metric.IsRealTree.forall_mem_metricSegment_iff_forall_dist_le`,
  `Metric.realTreeGate`, `Metric.realTreeGate_coe_of_mem`,
  `Metric.realTreeGate_mem_metricSegment`, `Metric.dist_eq_dist_add_dist_realTreeGate`,
  `Metric.lipschitzWith_realTreeGate`, `Metric.continuous_realTreeGate`,
  `Metric.realTreeGate_realTreeGate_of_subset`,
  `Metric.dist_eq_of_nonempty_metricSegment_inter`,
  `Metric.realTreeGate_eq_of_disjoint_metricSegment`,
  `Metric.realTreeGate_eq_of_isPreconnected_subset_compl`,
  `Metric.isConnected_preimage_realTreeGate`: subtype-valued gate retraction on top of
  `Metric.IsRealTree.closestPoint`, bridge identities, $1$-Lipschitzness, tower compatibility,
  complement constancy, and fiber connectedness.
- `Metric.starTreeFalseSpoke`, `Metric.isRealTree_starTreeFalseSpoke`,
  `Metric.realTreeGate_starTreeFalseSpoke_true`, `Metric.not_exists_gate_prod_real`:
  positive branching-tree witness and planar non-tree sharpness witness.
-/

public section

namespace Metric

/-! ### 1. Metric-Segment Splitting, Geodesic Balls, and Local Path-Connectedness -/

section MetricSegmentSplitting

variable {X : Type*} [MetricSpace X]

/-- Transitivity of metric-segment membership: if $z \in [x, y]_X$ and $w \in [x, z]_X$, then
$w \in [x, y]_X$ and $z \in [w, y]_X$. -/
theorem mem_metricSegment_of_mem_left {x y z w : X}
    (hz : z ∈ metricSegment X x y) (hw : w ∈ metricSegment X x z) :
    w ∈ metricSegment X x y ∧ z ∈ metricSegment X w y := by
  have hz_eq := mem_metricSegment_iff.mp hz
  have hw_eq := mem_metricSegment_iff.mp hw
  have htri1 := dist_triangle x w y
  have htri2 := dist_triangle w z y
  exact ⟨mem_metricSegment_iff.mpr (by linarith), mem_metricSegment_iff.mpr (by linarith)⟩

/-- Transitivity of metric-segment membership on the right: if $z \in [x, y]_X$ and
$w \in [z, y]_X$, then $w \in [x, y]_X$ and $z \in [x, w]_X$. -/
theorem mem_metricSegment_of_mem_right {x y z w : X}
    (hz : z ∈ metricSegment X x y) (hw : w ∈ metricSegment X z y) :
    w ∈ metricSegment X x y ∧ z ∈ metricSegment X x w := by
  rw [metricSegment_comm x y] at hz ⊢
  rw [metricSegment_comm z y] at hw
  rw [metricSegment_comm x w]
  exact mem_metricSegment_of_mem_left hz hw

/-- If $z \in [x, y]_X$, the segments $[x, z]_X$ and $[z, y]_X$ intersect solely at $\{z\}$. -/
theorem metricSegment_inter_eq_singleton_of_mem {x y z : X}
    (hz : z ∈ metricSegment X x y) :
    metricSegment X x z ∩ metricSegment X z y = {z} := by
  refine Set.Subset.antisymm (fun w ⟨hw1, hw2⟩ ↦ ?_)
    (Set.singleton_subset_iff.mpr ⟨right_mem_metricSegment x z, left_mem_metricSegment z y⟩)
  have hz_eq := mem_metricSegment_iff.mp hz
  have hw1_eq := mem_metricSegment_iff.mp hw1
  have hw2_eq := mem_metricSegment_iff.mp hw2
  have htri := dist_triangle x w y
  have hd0 : dist w z = 0 := by linarith [dist_comm w z, (dist_nonneg : 0 ≤ dist w z)]
  exact Set.mem_singleton_iff.mpr (dist_eq_zero.mp hd0)

end MetricSegmentSplitting

section RealTreeBalls

variable {T : Type*} [MetricSpace T] [IsRealTree T]

/-- Every metric segment $[x, y]_T$ in a metric tree $T$ is path-connected. -/
theorem IsRealTree.isPathConnected_metricSegment (x y : T) :
    IsPathConnected (metricSegment T x y) := by
  obtain ⟨γ, hγ⟩ := TauCeti.IsGeodesicSpace.exists_isGeodesicSegment x y
  rw [← IsRealTree.image_Icc_eq_metricSegment hγ]
  exact ((convex_Icc (0 : ℝ) 1).isPathConnected ⟨0, le_rfl, zero_le_one⟩).image' hγ.continuousOn

/-- If $z \in [x, y]_T$ in a metric tree $T$, then $[x, y]_T = [x, z]_T \cup [z, y]_T$. -/
theorem IsRealTree.metricSegment_eq_union_of_mem {x y z : T}
    (hz : z ∈ metricSegment T x y) :
    metricSegment T x y = metricSegment T x z ∪ metricSegment T z y :=
  Set.Subset.antisymm (IsRealTree.metricSegment_subset_union x z y) fun _ hw ↦
    hw.elim (fun h ↦ (mem_metricSegment_of_mem_left hz h).1)
      (fun h ↦ (mem_metricSegment_of_mem_right hz h).1)

/-- Every open metric ball `Metric.ball x₀ r` in a metric tree $T$ is geodesically convex:
if $x, y \in B(x_0, r)$, then $[x, y]_T \subseteq B(x_0, r)$. -/
theorem IsRealTree.metricSegment_subset_ball {x₀ x y : T} {r : ℝ}
    (hx : x ∈ ball x₀ r) (hy : y ∈ ball x₀ r) :
    metricSegment T x y ⊆ ball x₀ r := by
  intro z hz
  rcases IsRealTree.metricSegment_subset_union x x₀ y hz with h1 | h2
  · have h1_eq := mem_metricSegment_iff.mp h1
    rw [mem_ball] at hx ⊢
    linarith [dist_comm x x₀, dist_comm z x₀, (dist_nonneg : 0 ≤ dist x z)]
  · have h2_eq := mem_metricSegment_iff.mp h2
    rw [mem_ball] at hy ⊢
    linarith [dist_comm y x₀, dist_comm z x₀, (dist_nonneg : 0 ≤ dist z y)]

/-- Every closed metric ball `Metric.closedBall x₀ r` in a metric tree $T$ is geodesically convex:
if $x, y \in \overline{B}(x_0, r)$, then $[x, y]_T \subseteq \overline{B}(x_0, r)$. -/
theorem IsRealTree.metricSegment_subset_closedBall {x₀ x y : T} {r : ℝ}
    (hx : x ∈ closedBall x₀ r) (hy : y ∈ closedBall x₀ r) :
    metricSegment T x y ⊆ closedBall x₀ r := by
  intro z hz
  rcases IsRealTree.metricSegment_subset_union x x₀ y hz with h1 | h2
  · have h1_eq := mem_metricSegment_iff.mp h1
    rw [mem_closedBall] at hx ⊢
    linarith [dist_comm x x₀, dist_comm z x₀, (dist_nonneg : 0 ≤ dist x z)]
  · have h2_eq := mem_metricSegment_iff.mp h2
    rw [mem_closedBall] at hy ⊢
    linarith [dist_comm y x₀, dist_comm z x₀, (dist_nonneg : 0 ≤ dist z y)]

/-- Every open metric ball $B(x_0, r)$ of positive radius $r > 0$ in a metric tree $T$ is
path-connected. -/
theorem IsRealTree.isPathConnected_ball (x₀ : T) {r : ℝ} (hr : 0 < r) :
    IsPathConnected (ball x₀ r) := by
  refine ⟨x₀, mem_ball_self hr, fun {y} hy ↦ ?_⟩
  exact ((IsRealTree.isPathConnected_metricSegment x₀ y).joinedIn x₀
    (left_mem_metricSegment x₀ y) y (right_mem_metricSegment x₀ y)).mono
    (IsRealTree.metricSegment_subset_ball (mem_ball_self hr) hy)

/-- Every metric tree $T$ is locally path-connected (`LocallyPathConnectedSpace T`). -/
theorem IsRealTree.locallyPathConnectedSpace : LocallyPathConnectedSpace T :=
  LocallyPathConnectedSpace.of_bases (fun _ ↦ Metric.nhds_basis_ball)
    fun x _ hr ↦ IsRealTree.isPathConnected_ball x hr

end RealTreeBalls

/-! ### 2. Nearest-Point Gate Retractions onto Compact Connected Subtrees -/

section GateRetraction

variable {T : Type*} [MetricSpace T] [IsRealTree T]

/-- Equivalence between the gate condition ($\forall y \in K,\, p \in [x, y]_T$) and distance
minimization ($\forall y \in K,\, \mathrm{dist}(x, p) \le \mathrm{dist}(x, y)$) for $p \in K$. -/
theorem IsRealTree.forall_mem_metricSegment_iff_forall_dist_le {K : Set T}
    (hK_conn : IsPreconnected K) {x p : T} (hpK : p ∈ K) :
    (∀ y ∈ K, p ∈ metricSegment T x y) ↔ ∀ y ∈ K, dist x p ≤ dist x y :=
  ⟨fun hg y hy ↦ by
    linarith [mem_metricSegment_iff.mp (hg y hy), (dist_nonneg : 0 ≤ dist p y)],
   fun hmin ↦ IsRealTree.mem_metricSegment_of_isMinOn hK_conn hpK hmin⟩

/-- The *nearest-point gate retraction* $\pi_K \colon T \to K$ onto a nonempty compact preconnected
subset $K \subseteq T$ of a metric tree $T$, packaging `Metric.IsRealTree.closestPoint` as a
subtype-valued map into `↥K`. -/
noncomputable def realTreeGate {K : Set T}
    (hK_ne : K.Nonempty) (hK_comp : IsCompact K) (hK_conn : IsPreconnected K) (x : T) : K :=
  ⟨IsRealTree.closestPoint hK_comp ⟨hK_ne, hK_conn⟩ x,
    IsRealTree.closestPoint_mem hK_comp ⟨hK_ne, hK_conn⟩ x⟩

/-- Definitional unfolding of `Metric.realTreeGate` in terms of `Metric.IsRealTree.closestPoint`. -/
theorem realTreeGate_def {K : Set T}
    (hK_ne : K.Nonempty) (hK_comp : IsCompact K) (hK_conn : IsPreconnected K) (x : T) :
    (realTreeGate hK_ne hK_comp hK_conn x : T) =
      IsRealTree.closestPoint hK_comp ⟨hK_ne, hK_conn⟩ x := by
  rfl

/-- Gate property: for every $y \in K$, `realTreeGate` lies on $[x, y]_T$. -/
theorem realTreeGate_mem_metricSegment {K : Set T}
    (hK_ne : K.Nonempty) (hK_comp : IsCompact K) (hK_conn : IsPreconnected K)
    (x : T) {y : T} (hy : y ∈ K) :
    (realTreeGate hK_ne hK_comp hK_conn x : T) ∈ metricSegment T x y :=
  IsRealTree.closestPoint_mem_metricSegment hK_comp ⟨hK_ne, hK_conn⟩ x hy

/-- Additive gate distance identity: for every $y \in K$,
$\mathrm{dist}(x, y) = \mathrm{dist}(x, \pi_K(x)) + \mathrm{dist}(\pi_K(x), y)$. -/
theorem dist_eq_dist_add_dist_realTreeGate {K : Set T}
    (hK_ne : K.Nonempty) (hK_comp : IsCompact K) (hK_conn : IsPreconnected K)
    (x : T) {y : T} (hy : y ∈ K) :
    dist x y =
      dist x (realTreeGate hK_ne hK_comp hK_conn x : T) +
        dist (realTreeGate hK_ne hK_comp hK_conn x : T) y :=
  (mem_metricSegment_iff.mp (realTreeGate_mem_metricSegment hK_ne hK_comp hK_conn x hy)).symm

/-- Nearest-point inequality: for every $y \in K$,
$\mathrm{dist}(x, \pi_K(x)) \le \mathrm{dist}(x, y)$. -/
theorem dist_realTreeGate_le {K : Set T}
    (hK_ne : K.Nonempty) (hK_comp : IsCompact K) (hK_conn : IsPreconnected K)
    (x : T) {y : T} (hy : y ∈ K) :
    dist x (realTreeGate hK_ne hK_comp hK_conn x : T) ≤ dist x y :=
  IsRealTree.dist_closestPoint_le hK_comp ⟨hK_ne, hK_conn⟩ x hy

/-- Uniqueness characterization of `Metric.realTreeGate`: $p = \pi_K(x)$ for $p \in K$ if and only
if $(p : T) \in [x, y]_T$ for every $y \in K$. -/
theorem eq_realTreeGate_iff {K : Set T}
    (hK_ne : K.Nonempty) (hK_comp : IsCompact K) (hK_conn : IsPreconnected K)
    {x : T} {p : K} :
    p = realTreeGate hK_ne hK_comp hK_conn x ↔ ∀ y ∈ K, (p : T) ∈ metricSegment T x y := by
  refine ⟨fun h y hy ↦ h ▸ realTreeGate_mem_metricSegment hK_ne hK_comp hK_conn x hy, fun hg ↦ ?_⟩
  apply Subtype.ext
  exact IsRealTree.eq_closestPoint_of_dist_le hK_comp ⟨hK_ne, hK_conn⟩ p.2
    ((IsRealTree.forall_mem_metricSegment_iff_forall_dist_le hK_conn p.2).mp hg)

/-- `Metric.realTreeGate` fixes every point $x \in K$. -/
@[simp, grind =]
theorem realTreeGate_coe_of_mem {K : Set T}
    (hK_ne : K.Nonempty) (hK_comp : IsCompact K) (hK_conn : IsPreconnected K)
    {x : T} (hx : x ∈ K) :
    (realTreeGate hK_ne hK_comp hK_conn x : T) = x :=
  IsRealTree.closestPoint_eq_self hK_comp ⟨hK_ne, hK_conn⟩ hx

/-- Subtype-valued retraction identity for `Metric.realTreeGate` at $x \in K$. -/
theorem realTreeGate_eq_of_mem {K : Set T}
    (hK_ne : K.Nonempty) (hK_comp : IsCompact K) (hK_conn : IsPreconnected K)
    {x : T} (hx : x ∈ K) :
    realTreeGate hK_ne hK_comp hK_conn x = ⟨x, hx⟩ :=
  Subtype.ext (realTreeGate_coe_of_mem hK_ne hK_comp hK_conn hx)

/-- Evaluating `Metric.realTreeGate` at $(y : T)$ for $y : K$ recovers $y$. -/
theorem realTreeGate_coe {K : Set T}
    (hK_ne : K.Nonempty) (hK_comp : IsCompact K) (hK_conn : IsPreconnected K) (y : K) :
    realTreeGate hK_ne hK_comp hK_conn (y : T) = y :=
  realTreeGate_eq_of_mem hK_ne hK_comp hK_conn y.2

/-- A point $x \in T$ lies in $K$ if and only if $\mathrm{dist}(x, \pi_K(x)) = 0$. -/
theorem dist_realTreeGate_eq_zero_iff {K : Set T}
    (hK_ne : K.Nonempty) (hK_comp : IsCompact K) (hK_conn : IsPreconnected K) {x : T} :
    dist x (realTreeGate hK_ne hK_comp hK_conn x : T) = 0 ↔ x ∈ K := by
  refine ⟨fun h ↦ ?_, fun hx ↦ by rw [realTreeGate_coe_of_mem hK_ne hK_comp hK_conn hx, dist_self]⟩
  rw [dist_eq_zero.mp h]
  exact (realTreeGate hK_ne hK_comp hK_conn x).2

/-- For $x \notin K$, the distance $\mathrm{dist}(x, \pi_K(x))$ is strictly positive. -/
theorem dist_realTreeGate_pos_of_notMem {K : Set T}
    (hK_ne : K.Nonempty) (hK_comp : IsCompact K) (hK_conn : IsPreconnected K)
    {x : T} (hx : x ∉ K) :
    0 < dist x (realTreeGate hK_ne hK_comp hK_conn x : T) :=
  lt_of_le_of_ne dist_nonneg fun h ↦
    hx ((dist_realTreeGate_eq_zero_iff hK_ne hK_comp hK_conn).mp h.symm)

/-- The entry segment $[x, \pi_K(x)]_T$ meets $K$ solely at $\{\pi_K(x)\}$. -/
theorem metricSegment_realTreeGate_inter_eq_singleton {K : Set T}
    (hK_ne : K.Nonempty) (hK_comp : IsCompact K) (hK_conn : IsPreconnected K) (x : T) :
    metricSegment T x (realTreeGate hK_ne hK_comp hK_conn x : T) ∩ K =
      {(realTreeGate hK_ne hK_comp hK_conn x : T)} := by
  let p := (realTreeGate hK_ne hK_comp hK_conn x : T)
  refine Set.Subset.antisymm (fun z ⟨hz_seg, hzK⟩ ↦ ?_)
    (Set.singleton_subset_iff.mpr ⟨right_mem_metricSegment x p,
      (realTreeGate hK_ne hK_comp hK_conn x).2⟩)
  have h1 := mem_metricSegment_iff.mp hz_seg
  have h2 := dist_eq_dist_add_dist_realTreeGate hK_ne hK_comp hK_conn x hzK
  exact Set.mem_singleton_iff.mpr
    (dist_eq_zero.mp (by linarith [dist_comm z p, (dist_nonneg : 0 ≤ dist z p)]))

/-- **Bridge identity for distinct gates**: if $\pi_K(u) \ne \pi_K(v)$, then
$\mathrm{dist}(u, v) = \mathrm{dist}(u, \pi_K(u)) + \mathrm{dist}(\pi_K(u), \pi_K(v)) +
\mathrm{dist}(\pi_K(v), v)$, and both $\pi_K(u)$ and $\pi_K(v)$ lie on $[u, v]_T$. -/
theorem dist_eq_and_mem_metricSegment_of_realTreeGate_ne {K : Set T}
    (hK_ne : K.Nonempty) (hK_comp : IsCompact K) (hK_conn : IsPreconnected K)
    {u v : T} (hne : realTreeGate hK_ne hK_comp hK_conn u ≠ realTreeGate hK_ne hK_comp hK_conn v) :
    dist u v =
        dist u (realTreeGate hK_ne hK_comp hK_conn u : T) +
          dist (realTreeGate hK_ne hK_comp hK_conn u : T)
            (realTreeGate hK_ne hK_comp hK_conn v : T) +
          dist (realTreeGate hK_ne hK_comp hK_conn v : T) v ∧
      (realTreeGate hK_ne hK_comp hK_conn u : T) ∈ metricSegment T u v ∧
      (realTreeGate hK_ne hK_comp hK_conn v : T) ∈ metricSegment T u v := by
  let pu := (realTreeGate hK_ne hK_comp hK_conn u : T)
  let pv := (realTreeGate hK_ne hK_comp hK_conn v : T)
  have hp_ne : pu ≠ pv := fun h ↦ hne (Subtype.ext h)
  have hp_pos : 0 < dist pu pv := dist_pos.mpr hp_ne
  have huv_pu := dist_eq_dist_add_dist_realTreeGate hK_ne hK_comp hK_conn u
    (realTreeGate hK_ne hK_comp hK_conn v).2
  have hvu_pv := dist_eq_dist_add_dist_realTreeGate hK_ne hK_comp hK_conn v
    (realTreeGate hK_ne hK_comp hK_conn u).2
  have htri : dist u v ≤ dist u pu + dist pu pv + dist pv v :=
    (dist_triangle u pu v).trans (by linarith [dist_triangle pu pv v])
  rcases le_max_iff.mp (IsRealTree.four_point_ineq u pv v pu) with h1 | h2
  · have heq : dist u v = dist u pu + dist pu pv + dist pv v := by
      linarith [dist_comm pv pu, dist_comm v pv]
    have hpu_v : dist pu v = dist pu pv + dist pv v := by
      linarith [dist_triangle pu pv v, dist_triangle u pu v]
    have hu_pv : dist u pv = dist u pu + dist pu pv := huv_pu
    exact ⟨heq, mem_metricSegment_iff.mpr (by linarith), mem_metricSegment_iff.mpr (by linarith)⟩
  · exfalso
    linarith [dist_comm pv pu, dist_comm pv v]

/-- If $[u, v]_T \cap K$ is nonempty, then $\mathrm{dist}(u, v) = \mathrm{dist}(u, \pi_K(u)) +
\mathrm{dist}(\pi_K(u), \pi_K(v)) + \mathrm{dist}(\pi_K(v), v)$, and
$[u, v]_T \cap K = [\pi_K(u), \pi_K(v)]_T$. -/
theorem dist_eq_of_nonempty_metricSegment_inter {K : Set T}
    (hK_ne : K.Nonempty) (hK_comp : IsCompact K) (hK_conn : IsPreconnected K)
    {u v : T} (hinter : (metricSegment T u v ∩ K).Nonempty) :
    dist u v =
        dist u (realTreeGate hK_ne hK_comp hK_conn u : T) +
          dist (realTreeGate hK_ne hK_comp hK_conn u : T)
            (realTreeGate hK_ne hK_comp hK_conn v : T) +
          dist (realTreeGate hK_ne hK_comp hK_conn v : T) v ∧
      metricSegment T u v ∩ K =
        metricSegment T (realTreeGate hK_ne hK_comp hK_conn u : T)
          (realTreeGate hK_ne hK_comp hK_conn v : T) := by
  let pu := (realTreeGate hK_ne hK_comp hK_conn u : T)
  let pv := (realTreeGate hK_ne hK_comp hK_conn v : T)
  obtain ⟨z, hz_uv, hzK⟩ := hinter
  have hz_eq := mem_metricSegment_iff.mp hz_uv
  have hzu := dist_eq_dist_add_dist_realTreeGate hK_ne hK_comp hK_conn u hzK
  have hzv := dist_eq_dist_add_dist_realTreeGate hK_ne hK_comp hK_conn v hzK
  have htri_p : dist pu pv ≤ dist pu z + dist z pv := dist_triangle pu z pv
  have htri_uv : dist u v ≤ dist u pu + dist pu pv + dist pv v :=
    (dist_triangle u pu v).trans (by linarith [dist_triangle pu pv v])
  have heq : dist u v = dist u pu + dist pu pv + dist pv v := by
    linarith [dist_comm z v, dist_comm pv z, dist_comm v pv]
  have hconv := IsRealTree.isGeodesicallyConvex_iff_subset_metricSegment.mp
    (IsRealTree.isPreconnected_iff_isGeodesicallyConvex.mp hK_conn)
  refine ⟨heq, Set.Subset.antisymm (fun w ⟨hw_uv, hwK⟩ ↦ ?_) (fun w hw ↦ ?_)⟩
  · have hw_eq := mem_metricSegment_iff.mp hw_uv
    have hwu := dist_eq_dist_add_dist_realTreeGate hK_ne hK_comp hK_conn u hwK
    have hwv := dist_eq_dist_add_dist_realTreeGate hK_ne hK_comp hK_conn v hwK
    exact mem_metricSegment_iff.mpr
      (by linarith [dist_comm w v, dist_comm pv w, dist_comm v pv])
  · have hwK : w ∈ K := hconv _ (realTreeGate hK_ne hK_comp hK_conn u).2 _
      (realTreeGate hK_ne hK_comp hK_conn v).2 hw
    have hw_eq : dist pu w + dist w pv = dist pu pv := mem_metricSegment_iff.mp hw
    refine ⟨mem_metricSegment_iff.mpr ?_, hwK⟩
    linarith [dist_triangle u w v, dist_triangle u pu w, dist_triangle w pv v]

/-- If $[u, v]_T$ is disjoint from $K$ (`¬ (metricSegment T u v ∩ K).Nonempty`), then
$\pi_K(u) = \pi_K(v)$. -/
theorem realTreeGate_eq_of_disjoint_metricSegment {K : Set T}
    (hK_ne : K.Nonempty) (hK_comp : IsCompact K) (hK_conn : IsPreconnected K)
    {u v : T} (hdisj : ¬ (metricSegment T u v ∩ K).Nonempty) :
    realTreeGate hK_ne hK_comp hK_conn u = realTreeGate hK_ne hK_comp hK_conn v := by
  by_contra hne
  obtain ⟨-, hpu, -⟩ := dist_eq_and_mem_metricSegment_of_realTreeGate_ne hK_ne hK_comp hK_conn hne
  exact hdisj ⟨(realTreeGate hK_ne hK_comp hK_conn u : T), hpu,
    (realTreeGate hK_ne hK_comp hK_conn u).2⟩

/-- `Metric.realTreeGate` is non-expansive:
$\mathrm{dist}(\pi_K(x), \pi_K(y)) \le \mathrm{dist}(x, y)$ for all $x, y \in T$. -/
theorem dist_realTreeGate_realTreeGate_le {K : Set T}
    (hK_ne : K.Nonempty) (hK_comp : IsCompact K) (hK_conn : IsPreconnected K) (x y : T) :
    dist (realTreeGate hK_ne hK_comp hK_conn x : T)
      (realTreeGate hK_ne hK_comp hK_conn y : T) ≤ dist x y := by
  by_cases h : realTreeGate hK_ne hK_comp hK_conn x = realTreeGate hK_ne hK_comp hK_conn y
  · rw [h, dist_self]
    exact dist_nonneg
  · obtain ⟨heq, -, -⟩ := dist_eq_and_mem_metricSegment_of_realTreeGate_ne hK_ne hK_comp hK_conn h
    linarith [(dist_nonneg : 0 ≤ dist x (realTreeGate hK_ne hK_comp hK_conn x : T)),
      (dist_nonneg : 0 ≤ dist (realTreeGate hK_ne hK_comp hK_conn y : T) y)]

/-- `Metric.realTreeGate` is $1$-Lipschitz as a map $T \to T$. -/
theorem lipschitzWith_coe_realTreeGate {K : Set T}
    (hK_ne : K.Nonempty) (hK_comp : IsCompact K) (hK_conn : IsPreconnected K) :
    LipschitzWith 1 (fun x ↦ (realTreeGate hK_ne hK_comp hK_conn x : T)) :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    simpa using dist_realTreeGate_realTreeGate_le hK_ne hK_comp hK_conn x y

/-- `Metric.realTreeGate` is $1$-Lipschitz as a map `T → ↥K`. -/
theorem lipschitzWith_realTreeGate {K : Set T}
    (hK_ne : K.Nonempty) (hK_comp : IsCompact K) (hK_conn : IsPreconnected K) :
    LipschitzWith 1 (realTreeGate hK_ne hK_comp hK_conn) :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    simpa [Subtype.dist_eq] using dist_realTreeGate_realTreeGate_le hK_ne hK_comp hK_conn x y

/-- Continuity of `Metric.realTreeGate` into `↥K`. -/
theorem continuous_realTreeGate {K : Set T}
    (hK_ne : K.Nonempty) (hK_comp : IsCompact K) (hK_conn : IsPreconnected K) :
    Continuous (realTreeGate hK_ne hK_comp hK_conn) :=
  (lipschitzWith_realTreeGate hK_ne hK_comp hK_conn).continuous

/-- Continuity of `Metric.realTreeGate` composed with the coercion `↥K → T`. -/
theorem continuous_coe_realTreeGate {K : Set T}
    (hK_ne : K.Nonempty) (hK_comp : IsCompact K) (hK_conn : IsPreconnected K) :
    Continuous (fun x ↦ (realTreeGate hK_ne hK_comp hK_conn x : T)) :=
  (lipschitzWith_coe_realTreeGate hK_ne hK_comp hK_conn).continuous

/-- **Tower coherence of gate retractions**: if $K_1 \subseteq K_2$ are nonempty compact
preconnected subsets of $T$, then $\pi_{K_1}(\pi_{K_2}(x)) = \pi_{K_1}(x)$ for all $x \in T$. -/
theorem realTreeGate_realTreeGate_of_subset {K₁ K₂ : Set T}
    (hK₁_ne : K₁.Nonempty) (hK₁_comp : IsCompact K₁) (hK₁_conn : IsPreconnected K₁)
    (hK₂_ne : K₂.Nonempty) (hK₂_comp : IsCompact K₂) (hK₂_conn : IsPreconnected K₂)
    (hsub : K₁ ⊆ K₂) (x : T) :
    realTreeGate hK₁_ne hK₁_comp hK₁_conn (realTreeGate hK₂_ne hK₂_comp hK₂_conn x : T) =
      realTreeGate hK₁_ne hK₁_comp hK₁_conn x := by
  refine (eq_realTreeGate_iff hK₁_ne hK₁_comp hK₁_conn).mpr fun y hy₁ ↦ ?_
  let p₂ := (realTreeGate hK₂_ne hK₂_comp hK₂_conn x : T)
  let p₁ := (realTreeGate hK₁_ne hK₁_comp hK₁_conn p₂ : T)
  have hxy := dist_eq_dist_add_dist_realTreeGate hK₂_ne hK₂_comp hK₂_conn x (hsub hy₁)
  have hxp₁ := dist_eq_dist_add_dist_realTreeGate hK₂_ne hK₂_comp hK₂_conn x
    (hsub (realTreeGate hK₁_ne hK₁_comp hK₁_conn p₂).2)
  have hp₂y := dist_eq_dist_add_dist_realTreeGate hK₁_ne hK₁_comp hK₁_conn p₂ hy₁
  exact mem_metricSegment_iff.mpr (by linarith)

/-- Local constancy of `Metric.realTreeGate` on open balls missing $K$: if
$\mathrm{dist}(w', w) < \mathrm{dist}(w, \pi_K(w))$, then $\pi_K(w') = \pi_K(w)$. -/
theorem realTreeGate_eq_of_dist_lt {K : Set T}
    (hK_ne : K.Nonempty) (hK_comp : IsCompact K) (hK_conn : IsPreconnected K)
    {w w' : T} (hlt : dist w' w < dist w (realTreeGate hK_ne hK_comp hK_conn w : T)) :
    realTreeGate hK_ne hK_comp hK_conn w' = realTreeGate hK_ne hK_comp hK_conn w := by
  apply realTreeGate_eq_of_disjoint_metricSegment hK_ne hK_comp hK_conn
  rintro ⟨z, hz_seg, hzK⟩
  have h1 := mem_metricSegment_iff.mp hz_seg
  have h2 := dist_realTreeGate_le hK_ne hK_comp hK_conn w hzK
  linarith [dist_comm w z, (dist_nonneg : 0 ≤ dist w' z)]

/-- **Complement constancy of `Metric.realTreeGate`**: on every preconnected subset
$C \subseteq K^c$, `Metric.realTreeGate` is constant. -/
theorem realTreeGate_eq_of_isPreconnected_subset_compl {K C : Set T}
    (hK_ne : K.Nonempty) (hK_comp : IsCompact K) (hK_conn : IsPreconnected K)
    (hC : IsPreconnected C) (hCK : C ⊆ Kᶜ) {x y : T} (hx : x ∈ C) (hy : y ∈ C) :
    realTreeGate hK_ne hK_comp hK_conn x = realTreeGate hK_ne hK_comp hK_conn y := by
  let p := realTreeGate hK_ne hK_comp hK_conn x
  let U : Set T := {w | w ∉ K ∧ realTreeGate hK_ne hK_comp hK_conn w = p}
  let V : Set T := {w | w ∉ K ∧ realTreeGate hK_ne hK_comp hK_conn w ≠ p}
  have hball : ∀ w : T, w ∉ K → ∀ w' ∈ ball w (dist w (realTreeGate hK_ne hK_comp hK_conn w : T)),
      w' ∉ K ∧ realTreeGate hK_ne hK_comp hK_conn w' = realTreeGate hK_ne hK_comp hK_conn w := by
    intro w hwK w' hw'
    have hlt : dist w' w < dist w (realTreeGate hK_ne hK_comp hK_conn w : T) := mem_ball.mp hw'
    refine ⟨fun hw'K ↦ ?_, realTreeGate_eq_of_dist_lt hK_ne hK_comp hK_conn hlt⟩
    have hle := dist_realTreeGate_le hK_ne hK_comp hK_conn w hw'K
    linarith [dist_comm w w']
  have hU_open : IsOpen U := by
    rw [Metric.isOpen_iff]
    rintro w ⟨hwK, hwp⟩
    refine ⟨dist w (realTreeGate hK_ne hK_comp hK_conn w : T),
      dist_realTreeGate_pos_of_notMem hK_ne hK_comp hK_conn hwK, fun w' hw' ↦ ?_⟩
    obtain ⟨hw'K, heq⟩ := hball w hwK w' hw'
    exact ⟨hw'K, heq.trans hwp⟩
  have hV_open : IsOpen V := by
    rw [Metric.isOpen_iff]
    rintro w ⟨hwK, hwp⟩
    refine ⟨dist w (realTreeGate hK_ne hK_comp hK_conn w : T),
      dist_realTreeGate_pos_of_notMem hK_ne hK_comp hK_conn hwK, fun w' hw' ↦ ?_⟩
    obtain ⟨hw'K, heq⟩ := hball w hwK w' hw'
    exact ⟨hw'K, fun h ↦ hwp (heq.symm.trans h)⟩
  have hcov : C ⊆ U ∪ V := fun w hw ↦ by
    by_cases h : realTreeGate hK_ne hK_comp hK_conn w = p
    · exact Or.inl ⟨hCK hw, h⟩
    · exact Or.inr ⟨hCK hw, h⟩
  by_contra hne
  obtain ⟨w, -, hwU, hwV⟩ :=
    hC U V hU_open hV_open hcov ⟨x, hx, hCK hx, rfl⟩ ⟨y, hy, hCK hy, Ne.symm hne⟩
  exact hwV.2 hwU.2

/-- Every point fiber of `Metric.realTreeGate` is connected (and nonempty). -/
theorem isConnected_preimage_realTreeGate {K : Set T}
    (hK_ne : K.Nonempty) (hK_comp : IsCompact K) (hK_conn : IsPreconnected K) (q : K) :
    IsConnected (realTreeGate hK_ne hK_comp hK_conn ⁻¹' {q}) := by
  refine ⟨⟨(q : T), by simp [realTreeGate_coe]⟩, ?_⟩
  refine isPreconnected_of_forall (q : T) fun x hx ↦ ⟨metricSegment T (q : T) x, ?_,
    left_mem_metricSegment (q : T) x, right_mem_metricSegment (q : T) x,
    (IsRealTree.isConnected_metricSegment (q : T) x).isPreconnected⟩
  intro z hz
  have hxq : realTreeGate hK_ne hK_comp hK_conn x = q := hx
  rw [Set.mem_preimage, Set.mem_singleton_iff, eq_comm, eq_realTreeGate_iff]
  intro y hy
  have hxy := dist_eq_dist_add_dist_realTreeGate hK_ne hK_comp hK_conn x hy
  rw [hxq] at hxy
  have hz_eq := mem_metricSegment_iff.mp (metricSegment_comm (q : T) x ▸ hz)
  have htri := dist_triangle z (q : T) y
  have htri2 := dist_triangle x z y
  exact mem_metricSegment_iff.mpr (by linarith)

/-- `Metric.realTreeGate` is surjective onto `↥K`. -/
theorem surjective_realTreeGate {K : Set T}
    (hK_ne : K.Nonempty) (hK_comp : IsCompact K) (hK_conn : IsPreconnected K) :
    Function.Surjective (realTreeGate hK_ne hK_comp hK_conn) :=
  fun y ↦ ⟨(y : T), realTreeGate_coe hK_ne hK_comp hK_conn y⟩

end GateRetraction

/-! ### 3. Branching-Tree Witness and Planar Non-Tree Sharpness -/

section Witnesses

private noncomputable def falseSpokeParam (t : Set.Icc (0 : ℝ) 1) : StarTree Bool :=
  if h : 0 < t.1 then StarTree.spoke false ⟨t.1, h, t.2.2⟩ else StarTree.center

private lemma isometry_falseSpokeParam : Isometry falseSpokeParam := by
  refine Isometry.of_dist_eq fun s t ↦ ?_
  dsimp only [falseSpokeParam]
  by_cases hs : 0 < s.1 <;> by_cases ht : 0 < t.1
  · simp only [hs, ht, ↓reduceDIte, StarTree.dist_spoke_spoke_same]
    rfl
  · have ht0 : t.1 = 0 := le_antisymm (not_lt.mp ht) t.2.1
    simp only [hs, ht, ↓reduceDIte, StarTree.dist_spoke_center]
    change s.1 = |s.1 - t.1|
    rw [ht0, sub_zero, abs_of_pos hs]
  · have hs0 : s.1 = 0 := le_antisymm (not_lt.mp hs) s.2.1
    simp only [hs, ht, ↓reduceDIte, StarTree.dist_center_spoke]
    change t.1 = |s.1 - t.1|
    rw [hs0, zero_sub, abs_neg, abs_of_pos ht]
  · have hs0 : s.1 = 0 := le_antisymm (not_lt.mp hs) s.2.1
    have ht0 : t.1 = 0 := le_antisymm (not_lt.mp ht) t.2.1
    simp only [hs, ht, ↓reduceDIte, dist_self]
    change (0 : ℝ) = |s.1 - t.1|
    rw [hs0, ht0, sub_self, abs_zero]

/-- The closed `false`-spoke of the branching metric tree `Metric.StarTree Bool`, consisting of
`StarTree.center` together with `StarTree.spoke false r` for all $r \in (0, 1]$. -/
def starTreeFalseSpoke : Set (StarTree Bool) :=
  {x | x = StarTree.center ∨ ∃ r : Set.Ioc (0 : ℝ) 1, x = StarTree.spoke false r}

private lemma starTreeFalseSpoke_eq_range :
    starTreeFalseSpoke = Set.range falseSpokeParam := by
  ext x
  refine ⟨fun hx ↦ ?_, ?_⟩
  · rcases hx with rfl | ⟨r, rfl⟩
    · exact ⟨⟨0, le_rfl, zero_le_one⟩, by simp [falseSpokeParam]⟩
    · refine ⟨⟨r.1, r.2.1.le, r.2.2⟩, ?_⟩
      simp [falseSpokeParam, r.2.1]
  · rintro ⟨t, rfl⟩
    dsimp only [falseSpokeParam]
    split_ifs with h
    · exact Or.inr ⟨⟨t.1, h, t.2.2⟩, rfl⟩
    · exact Or.inl rfl

/-- `Metric.starTreeFalseSpoke` is nonempty, compact, and preconnected in `StarTree Bool`. -/
theorem isCompact_and_isPreconnected_starTreeFalseSpoke :
    starTreeFalseSpoke.Nonempty ∧ IsCompact starTreeFalseSpoke ∧
      IsPreconnected starTreeFalseSpoke := by
  rw [starTreeFalseSpoke_eq_range]
  exact ⟨⟨falseSpokeParam ⟨0, le_rfl, zero_le_one⟩, Set.mem_range_self _⟩,
    isCompact_range isometry_falseSpokeParam.continuous,
    isPreconnected_range isometry_falseSpokeParam.continuous⟩

/-- Positive subtree witness: `Metric.starTreeFalseSpoke` is nontrivial and inherits
`Metric.IsRealTree` from the branching tree `Metric.StarTree Bool`. -/
theorem isRealTree_starTreeFalseSpoke :
    Nontrivial ↥starTreeFalseSpoke ∧ IsRealTree ↥starTreeFalseSpoke :=
  ⟨⟨⟨StarTree.center, Or.inl rfl⟩,
      ⟨StarTree.spoke false ⟨1, zero_lt_one, le_rfl⟩, Or.inr ⟨⟨1, zero_lt_one, le_rfl⟩, rfl⟩⟩,
      fun h ↦ StarTree.center_ne_spoke _ _ (congrArg Subtype.val h)⟩,
    PaperLib.Metric.FourPointCondition.isRealTree_of_isPreconnected
      ((PaperLib.Metric.isRealTree_iff_preconnectedSpace_and_fourPointCondition
        (StarTree Bool)).mp inferInstance).2
      isCompact_and_isPreconnected_starTreeFalseSpoke.2.2⟩

/-- Positive gate witness on a branching tree: every point `StarTree.spoke true r` on the opposite
spoke of `Metric.StarTree Bool` retracts under `Metric.realTreeGate` onto `StarTree.center`. -/
theorem realTreeGate_starTreeFalseSpoke_true (r : Set.Ioc (0 : ℝ) 1) :
    (realTreeGate isCompact_and_isPreconnected_starTreeFalseSpoke.1
      isCompact_and_isPreconnected_starTreeFalseSpoke.2.1
      isCompact_and_isPreconnected_starTreeFalseSpoke.2.2 (StarTree.spoke true r) :
      StarTree Bool) = StarTree.center := by
  have hc_mem : StarTree.center ∈ starTreeFalseSpoke := Or.inl rfl
  have hgate : (⟨StarTree.center, hc_mem⟩ : ↥starTreeFalseSpoke) =
      realTreeGate isCompact_and_isPreconnected_starTreeFalseSpoke.1
        isCompact_and_isPreconnected_starTreeFalseSpoke.2.1
        isCompact_and_isPreconnected_starTreeFalseSpoke.2.2 (StarTree.spoke true r) := by
    refine (eq_realTreeGate_iff _ _ _).mpr fun y hy ↦ ?_
    rcases hy with rfl | ⟨s, rfl⟩
    · exact right_mem_metricSegment _ _
    · rw [mem_metricSegment_iff, StarTree.dist_spoke_center, StarTree.dist_center_spoke,
        StarTree.dist_spoke_spoke_ne (by decide)]
  exact congrArg Subtype.val hgate.symm

/-- Negative sharpness witness: in the $\ell^\infty$ plane $\mathbb{R} \times \mathbb{R}$ (which is
not an $\mathbb{R}$-tree), the nonempty compact connected segment $\{0\} \times [-1, 1]$ admits
neither a gate point nor a unique distance minimizer for $(1, 0)$. -/
theorem not_exists_gate_prod_real :
    let K : Set (ℝ × ℝ) := {(0 : ℝ)} ×ˢ Set.Icc (-1 : ℝ) 1
    K.Nonempty ∧ IsCompact K ∧ IsPreconnected K ∧
      (¬ ∃ p ∈ K, ∀ y ∈ K, p ∈ metricSegment (ℝ × ℝ) (1, 0) y) ∧
      ¬ ∃! p : ℝ × ℝ, p ∈ K ∧ ∀ y ∈ K, dist ((1 : ℝ), (0 : ℝ)) p ≤ dist ((1 : ℝ), (0 : ℝ)) y := by
  intro K
  have hne : K.Nonempty := ⟨(0, 0), rfl, by norm_num, by norm_num⟩
  have hcomp : IsCompact K := isCompact_singleton.prod isCompact_Icc
  have hconn : IsPreconnected K := isPreconnected_singleton.prod isPreconnected_Icc
  have hdist : ∀ t ∈ Set.Icc (-1 : ℝ) 1, dist ((1 : ℝ), (0 : ℝ)) (0, t) = 1 := fun t ht ↦ by
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, zero_sub, abs_neg, abs_one]
    exact max_eq_left (abs_le.mpr ⟨ht.1, ht.2⟩)
  refine ⟨hne, hcomp, hconn, ?_, ?_⟩
  · rintro ⟨⟨a, t⟩, ⟨rfl : a = 0, ht⟩, hg⟩
    have h1 := mem_metricSegment_iff.mp (hg (0, -1) ⟨rfl, le_rfl, by norm_num⟩)
    have h2 := mem_metricSegment_iff.mp (hg (0, 1) ⟨rfl, by norm_num, le_rfl⟩)
    rw [hdist t ht, hdist (-1) ⟨le_rfl, by norm_num⟩] at h1
    rw [hdist t ht, hdist 1 ⟨by norm_num, le_rfl⟩] at h2
    have hd1 : dist ((0 : ℝ), t) (0, -1) = 0 := by linarith
    have hd2 : dist ((0 : ℝ), t) (0, 1) = 0 := by linarith
    have heq1 : ((0 : ℝ), t) = (0, -1) := dist_eq_zero.mp hd1
    have heq2 : ((0 : ℝ), t) = (0, 1) := dist_eq_zero.mp hd2
    have hneg : (-1 : ℝ) = 1 := (Prod.mk.inj (heq1.symm.trans heq2)).2
    norm_num at hneg
  · rintro ⟨p, -, huniq⟩
    have hp1 : ((0 : ℝ), (-1 : ℝ)) = p := huniq (0, -1) ⟨⟨rfl, le_rfl, by norm_num⟩,
      by rintro ⟨a, t⟩ ⟨rfl : a = 0, ht⟩; rw [hdist (-1) ⟨le_rfl, by norm_num⟩, hdist t ht]⟩
    have hp2 : ((0 : ℝ), (1 : ℝ)) = p := huniq (0, 1) ⟨⟨rfl, by norm_num, le_rfl⟩,
      by rintro ⟨a, t⟩ ⟨rfl : a = 0, ht⟩; rw [hdist 1 ⟨by norm_num, le_rfl⟩, hdist t ht]⟩
    have hneg : (-1 : ℝ) = 1 := (Prod.mk.inj (hp1.trans hp2.symm)).2
    norm_num at hneg

end Witnesses

end Metric
