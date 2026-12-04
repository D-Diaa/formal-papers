module

public import PaperLib.Optimization.DynamicProgramming.StateClustering.Defs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# State-Space Clustering Error Propagation and Value-Function Convergence

Convergence analysis and quantitative error bounds for $\ell_\infty$ state-space clustering in
continuous-time piecewise-autonomous dynamic programming (`PaperLib.StateClusteringDP`):

1. **Cluster bounding-box diameter and centroid approximation**:
   `PaperLib.StateClusteringDP.ClusterInvariant`, diameter bound
   `PaperLib.StateClusteringDP.clusterStateList_diameter_le`
   ($\|\overline{N} - \underline{N}\|_\infty \le \varepsilon$), centroid approximation guarantee
   `PaperLib.StateClusteringDP.exists_cluster_dist_centroid_le`
   ($\|x - \mu_c\|_\infty \le \varepsilon$), and nearest-centroid projection
   `PaperLib.StateClusteringDP.nearestCentroid`.
2. **Grönwall / Lipschitz flow stability and reachable-set error propagation**:
   time-horizon flow stability `PaperLib.StateClusteringDP.flowOfLipschitz_dist_le`,
   running-cost integral perturbation bound
   `PaperLib.StateClusteringDP.runningCost_integral_sub_le`, reachable-set error propagation for
   both cluster-then-propagate
   (`PaperLib.StateClusteringDP.clusteredReachableStates_approx_error`) and
   propagate-then-cluster (`PaperLib.StateClusteringDP.forwardClusteredStates_approx_error`,
   matching the exact exponential-sum error recursion).
3. **Clustered Bellman value iteration and $\mathcal{O}(\varepsilon)$ suboptimality bounds**:
   `PaperLib.StateClusteringDP.clusteredBellmanValue`,
   `PaperLib.StateClusteringDP.clusteredBellmanPolicy`,
   `PaperLib.StateClusteringDP.clusteredBellmanRollout`, global value error bound
   `PaperLib.StateClusteringDP.clusteredBellmanValue_suboptimality_bound`, rollout policy
   suboptimality bound `PaperLib.StateClusteringDP.clusteredBellmanRollout_suboptimality_bound`,
   exactness at $\varepsilon = 0$, and $\varepsilon \to 0^+$ convergence
   (`PaperLib.StateClusteringDP.tendsto_clusteredBellmanValue_zero`,
   `PaperLib.StateClusteringDP.tendsto_pricingPlanObjective_clusteredBellmanRollout`).

## Main declarations

- `PaperLib.StateClusteringDP.ClusterInvariant`,
  `PaperLib.StateClusteringDP.clusterStateList_diameter_le`,
  `PaperLib.StateClusteringDP.exists_cluster_dist_centroid_le`,
  `PaperLib.StateClusteringDP.nearestCluster`,
  `PaperLib.StateClusteringDP.nearestCentroid`,
  `PaperLib.StateClusteringDP.dist_nearestCentroid_le`.
- `PaperLib.StateClusteringDP.flowOfLipschitz_dist_le`,
  `PaperLib.StateClusteringDP.runningCost_integral_sub_le`,
  `PaperLib.StateClusteringDP.clusteredStateErrorBound`,
  `PaperLib.StateClusteringDP.clusteredReachableStates_approx_error`,
  `PaperLib.StateClusteringDP.forwardClusteredStates`,
  `PaperLib.StateClusteringDP.forwardStateErrorBound`,
  `PaperLib.StateClusteringDP.forwardClusteredStates_approx_error`.
- `PaperLib.StateClusteringDP.clusteredBellmanValue`,
  `PaperLib.StateClusteringDP.clusteredBellmanPolicy`,
  `PaperLib.StateClusteringDP.clusteredBellmanRollout`,
  `PaperLib.StateClusteringDP.clusteredBellmanValue_suboptimality_bound`,
  `PaperLib.StateClusteringDP.clusteredBellmanRollout_suboptimality_bound`,
  `PaperLib.StateClusteringDP.tendsto_clusteredBellmanValue_zero`,
  `PaperLib.StateClusteringDP.tendsto_pricingPlanObjective_clusteredBellmanRollout`.

## References

- M. Bardi and I. Capuzzo-Dolcetta, *Optimal Control and Viscosity Solutions of Hamilton–Jacobi–
  Bellman Equations*, Birkhäuser, 1997, `doi:10.1007/978-0-8176-4755-1`.
- I. Capuzzo-Dolcetta, "On a discrete approximation of the Hamilton–Jacobi equation of dynamic
  programming", *Appl. Math. Optim.* **10** (1983), 367–377, `doi:10.1007/BF01448394`.
- R. Bellman and S. Dreyfus, "Functional approximations and dynamic programming", *Math. Comp.*
  **13** (1959), 247–251, `doi:10.1090/S0025-5718-1959-0107376-8`.
-/

public section

open Filter MeasureTheory Set Topology
open scoped NNReal

namespace PaperLib.StateClusteringDP

private lemma dite_true_eq {P : Prop} [Decidable P] {α : Type*} (h : P)
    (f : P → α) (g : ¬ P → α) : dite P f g = f h :=
  dite_eq_left h

/-! ### 1. Online $\ell_\infty$ Cluster Diameter and Centroid Error Bounds -/

/-- Geometric bounding-box invariant for an online $\ell_\infty$ cluster with tolerance
$\varepsilon$: each coordinate interval $[c.\mathrm{minState}_i, c.\mathrm{maxState}_i]$ is
nonempty of width at most $\varepsilon$, and the coordinate sum $c.\mathrm{sumState}_i$ lies in
$[c.\mathrm{count} \cdot c.\mathrm{minState}_i,\, c.\mathrm{count} \cdot c.\mathrm{maxState}_i]$. -/
def ClusterInvariant {r : ℕ} (ε : ℝ) (c : StateCluster r) : Prop :=
  ∀ i : Fin r,
    c.minState i ≤ c.maxState i ∧
    c.maxState i - c.minState i ≤ ε ∧
    (c.count : ℝ) * c.minState i ≤ c.sumState i ∧
    c.sumState i ≤ (c.count : ℝ) * c.maxState i

/-- Characterization of `ClusterInvariant`. -/
theorem clusterInvariant_iff {r : ℕ} (ε : ℝ) (c : StateCluster r) :
    ClusterInvariant ε c ↔
      ∀ i : Fin r,
        c.minState i ≤ c.maxState i ∧
        c.maxState i - c.minState i ≤ ε ∧
        (c.count : ℝ) * c.minState i ≤ c.sumState i ∧
        c.sumState i ≤ (c.count : ℝ) * c.maxState i :=
  Iff.rfl

/-- A singleton cluster satisfies `ClusterInvariant ε` for every $0 \le \varepsilon$. -/
theorem clusterInvariant_singleton {r : ℕ} {ε : ℝ} (hε : 0 ≤ ε)
    (x : StateVec r) (cost : ℝ) :
    ClusterInvariant ε (singletonStateCluster x cost) := by
  intro i
  simp only [singletonStateCluster_minState, singletonStateCluster_maxState,
    singletonStateCluster_count, singletonStateCluster_sumState, Nat.cast_one, one_mul, sub_self]
  exact ⟨le_rfl, hε, le_rfl, le_rfl⟩

/-- Updating a cluster satisfying `ClusterInvariant ε` with a point of margin at most $\varepsilon$
preserves `ClusterInvariant ε`. -/
theorem clusterInvariant_update {r : ℕ} {ε : ℝ} {c : StateCluster r}
    (hc : ClusterInvariant ε c) {x : StateVec r} {cost : ℝ}
    (hm : clusterMargin x c ≤ ε) :
    ClusterInvariant ε (updateStateCluster c x cost) := by
  intro i
  obtain ⟨hmin_max, hwidth, hsum_lo, hsum_hi⟩ := hc i
  have hdist_min : |x i - c.minState i| ≤ ε :=
    (stateVec_coord_abs_le_norm (x - c.minState) i).trans ((le_max_left _ _).trans hm)
  have hdist_max : |x i - c.maxState i| ≤ ε :=
    (stateVec_coord_abs_le_norm (x - c.maxState) i).trans ((le_max_right _ _).trans hm)
  obtain ⟨_, hhi_min⟩ := abs_le.mp hdist_min
  obtain ⟨hlo_max, _⟩ := abs_le.mp hdist_max
  simp only [updateStateCluster_minState_apply, updateStateCluster_maxState_apply,
    updateStateCluster_count, updateStateCluster_sumState_apply, Nat.cast_add, Nat.cast_one]
  refine ⟨(min_le_left _ _).trans (hmin_max.trans (le_max_left _ _)), ?_, ?_, ?_⟩
  · have h1a : c.maxState i ≤ c.minState i + ε := by linarith
    have h1b : c.maxState i ≤ x i + ε := by linarith
    have h2a : x i ≤ c.minState i + ε := by linarith
    have h2b : x i ≤ x i + ε :=
      le_add_of_nonneg_right (by linarith [abs_nonneg (x i - c.minState i)])
    have hmax := max_le (le_min h1a h1b) (le_min h2a h2b)
    rw [← min_add] at hmax
    linarith
  · have hcnt : (0 : ℝ) ≤ c.count := Nat.cast_nonneg c.count
    have h1 : (c.count : ℝ) * min (c.minState i) (x i) ≤ (c.count : ℝ) * c.minState i :=
      mul_le_mul_of_nonneg_left (min_le_left _ _) hcnt
    have h2 : min (c.minState i) (x i) ≤ x i := min_le_right _ _
    linarith
  · have hcnt : (0 : ℝ) ≤ c.count := Nat.cast_nonneg c.count
    have h1 : (c.count : ℝ) * c.maxState i ≤ (c.count : ℝ) * max (c.maxState i) (x i) :=
      mul_le_mul_of_nonneg_left (le_max_left _ _) hcnt
    have h2 : x i ≤ max (c.maxState i) (x i) := le_max_right _ _
    linarith

private lemma clusterInvariant_of_mem_assignStateCluster {r : ℕ} {ε : ℝ} (hε : 0 ≤ ε)
    {clusters : List (StateCluster r)} (hcs : ∀ c ∈ clusters, ClusterInvariant ε c)
    (x : StateVec r) (cost : ℝ) {y : StateCluster r}
    (hy : y ∈ assignStateCluster ε clusters x cost) :
    ClusterInvariant ε y := by
  rcases mem_assignStateCluster_cases ε clusters x cost hy with
    hmem | ⟨c, hc, hm, rfl⟩ | rfl
  · exact hcs y hmem
  · exact clusterInvariant_update (hcs c hc) hm
  · exact clusterInvariant_singleton hε x cost

private lemma foldl_clusterInvariant {r : ℕ} {ε : ℝ} (hε : 0 ≤ ε) :
    ∀ (pts : List (StateVec r × ℝ)) (clusters : List (StateCluster r)),
      (∀ c ∈ clusters, ClusterInvariant ε c) →
      ∀ c ∈ pts.foldl (fun cs p ↦ assignStateCluster ε cs p.1 p.2) clusters,
        ClusterInvariant ε c
  | [], _, hcs, _, hc => hcs _ hc
  | p :: ps, clusters, hcs, c, hc =>
    foldl_clusterInvariant hε ps (assignStateCluster ε clusters p.1 p.2)
      (fun _ hy ↦ clusterInvariant_of_mem_assignStateCluster hε hcs p.1 p.2 hy) c hc

/-- Every cluster produced by `clusterStateList ε pts` satisfies `ClusterInvariant ε`. -/
theorem clusterInvariant_of_mem_clusterStateList {r : ℕ} {ε : ℝ} (hε : 0 ≤ ε)
    (pts : List (StateVec r × ℝ)) {c : StateCluster r} (hc : c ∈ clusterStateList ε pts) :
    ClusterInvariant ε c :=
  foldl_clusterInvariant hε pts [] (fun _ h ↦ False.elim (List.not_mem_nil h)) c hc

/-- **Cluster diameter bound**: for $0 \le \varepsilon$, every cluster $c$ produced by
`clusterStateList ε pts` has $\ell_\infty$ bounding-box diameter $\|c.\mathrm{maxState} -
c.\mathrm{minState}\|_\infty \le \varepsilon$. -/
theorem clusterStateList_diameter_le {r : ℕ} {ε : ℝ} (hε : 0 ≤ ε)
    (pts : List (StateVec r × ℝ)) {c : StateCluster r} (hc : c ∈ clusterStateList ε pts) :
    ‖c.maxState - c.minState‖ ≤ ε := by
  rw [stateVec_norm_le_iff hε]
  intro i
  obtain ⟨hmin_max, hwidth, _, _⟩ := clusterInvariant_of_mem_clusterStateList hε pts hc i
  change |c.maxState i - c.minState i| ≤ ε
  rwa [abs_of_nonneg (sub_nonneg.mpr hmin_max)]

/-- The centroid of a cluster satisfying `ClusterInvariant ε` lies coordinatewise within
$[c.\mathrm{minState}, c.\mathrm{maxState}]$. -/
theorem centroid_mem_box_of_clusterInvariant {r : ℕ} {ε : ℝ} {c : StateCluster r}
    (hc : ClusterInvariant ε c) (i : Fin r) :
    c.minState i ≤ c.centroid i ∧ c.centroid i ≤ c.maxState i := by
  obtain ⟨_, _, hlo, hhi⟩ := hc i
  have hpos : (0 : ℝ) < c.count := Nat.cast_pos.mpr c.count_pos
  rw [StateCluster.centroid_apply, inv_mul_eq_div]
  exact ⟨(le_div_iff₀' hpos).mpr hlo, (div_le_iff₀' hpos).mpr hhi⟩

/-- Any state lying inside the bounding box $[c.\mathrm{minState}, c.\mathrm{maxState}]$ of a
cluster satisfying `ClusterInvariant ε` has $\ell_\infty$ distance at most $\varepsilon$ to
`c.centroid`. -/
theorem norm_sub_centroid_le_of_mem_box {r : ℕ} {ε : ℝ} (hε : 0 ≤ ε)
    {c : StateCluster r} (hc : ClusterInvariant ε c) {x : StateVec r}
    (hx : ∀ i : Fin r, c.minState i ≤ x i ∧ x i ≤ c.maxState i) :
    ‖x - c.centroid‖ ≤ ε := by
  rw [stateVec_norm_le_iff hε]
  intro i
  obtain ⟨_, hwidth, _, _⟩ := hc i
  obtain ⟨hxmin, hxmax⟩ := hx i
  obtain ⟨hcmin, hcmax⟩ := centroid_mem_box_of_clusterInvariant hc i
  change |x i - c.centroid i| ≤ ε
  rw [abs_le]
  exact ⟨by linarith, by linarith⟩

private lemma foldl_box_invariant {r : ℕ} (ε : ℝ) :
    ∀ (pts : List (StateVec r × ℝ)) (clusters : List (StateCluster r)),
      (∀ p ∈ pts, ∃ c ∈ pts.foldl (fun cs q ↦ assignStateCluster ε cs q.1 q.2) clusters,
        ∀ i : Fin r, c.minState i ≤ p.1 i ∧ p.1 i ≤ c.maxState i) ∧
      (∀ c₀ ∈ clusters,
        ∃ c ∈ pts.foldl (fun cs q ↦ assignStateCluster ε cs q.1 q.2) clusters,
          ∀ i : Fin r, c.minState i ≤ c₀.minState i ∧ c₀.maxState i ≤ c.maxState i)
  | [], clusters =>
    ⟨fun _ h ↦ False.elim (List.not_mem_nil h),
     fun c₀ hc₀ ↦ ⟨c₀, hc₀, fun _ ↦ ⟨le_rfl, le_rfl⟩⟩⟩
  | q :: qs, clusters => by
    let clusters' := assignStateCluster ε clusters q.1 q.2
    obtain ⟨ih_pts, ih_cs⟩ := foldl_box_invariant ε qs clusters'
    have h_cs : ∀ c₀ ∈ clusters,
        ∃ c ∈ qs.foldl (fun cs r ↦ assignStateCluster ε cs r.1 r.2) clusters',
          ∀ i : Fin r, c.minState i ≤ c₀.minState i ∧ c₀.maxState i ≤ c.maxState i := by
      intro c₀ hc₀
      rcases exists_mem_assignStateCluster_of_mem ε clusters q.1 q.2 hc₀ with hkeep | hupd
      · exact ih_cs c₀ hkeep
      · obtain ⟨c, hc_mem, hc_box⟩ := ih_cs (updateStateCluster c₀ q.1 q.2) hupd
        refine ⟨c, hc_mem, fun i ↦ ?_⟩
        obtain ⟨hmin, hmax⟩ := hc_box i
        simp only [updateStateCluster_minState_apply, updateStateCluster_maxState_apply]
          at hmin hmax
        exact ⟨hmin.trans (min_le_left _ _), (le_max_left _ _).trans hmax⟩
    refine ⟨fun p hp ↦ ?_, h_cs⟩
    rcases List.mem_cons.mp hp with rfl | hp_qs
    · rcases exists_new_cluster_mem_assignStateCluster ε clusters p.1 p.2 with
        hsing | ⟨c₀, _, hupd⟩
      · obtain ⟨c, hc_mem, hc_box⟩ := ih_cs (singletonStateCluster p.1 p.2) hsing
        exact ⟨c, hc_mem, fun i ↦ hc_box i⟩
      · obtain ⟨c, hc_mem, hc_box⟩ := ih_cs (updateStateCluster c₀ p.1 p.2) hupd
        refine ⟨c, hc_mem, fun i ↦ ?_⟩
        obtain ⟨hmin, hmax⟩ := hc_box i
        simp only [updateStateCluster_minState_apply, updateStateCluster_maxState_apply]
          at hmin hmax
        exact ⟨hmin.trans (min_le_right _ _), (le_max_right _ _).trans hmax⟩
    · exact ih_pts p hp_qs

/-- Every input sample in `pts` lies inside the bounding box of at least one cluster produced by
`clusterStateList ε pts`. -/
theorem exists_cluster_box_of_mem_clusterStateList {r : ℕ} (ε : ℝ)
    (pts : List (StateVec r × ℝ)) {x : StateVec r} {cost : ℝ} (hp : (x, cost) ∈ pts) :
    ∃ c ∈ clusterStateList ε pts,
      ∀ i : Fin r, c.minState i ≤ x i ∧ x i ≤ c.maxState i :=
  (foldl_box_invariant ε pts []).1 (x, cost) hp

/-- **Centroid approximation guarantee**: for $0 \le \varepsilon$ and every sample
$(x, \mathrm{cost}) \in \mathrm{pts}$, there exists a cluster
$c \in \mathrm{clusterStateList}\,\varepsilon\,\mathrm{pts}$ whose centroid satisfies
$\|x - c.\mathrm{centroid}\|_\infty \le \varepsilon$. -/
theorem exists_cluster_dist_centroid_le {r : ℕ} {ε : ℝ} (hε : 0 ≤ ε)
    (pts : List (StateVec r × ℝ)) {x : StateVec r} {cost : ℝ} (hp : (x, cost) ∈ pts) :
    ∃ c ∈ clusterStateList ε pts, ‖x - c.centroid‖ ≤ ε := by
  obtain ⟨c, hc_mem, hc_box⟩ := exists_cluster_box_of_mem_clusterStateList ε pts hp
  exact ⟨c, hc_mem, norm_sub_centroid_le_of_mem_box hε
    (clusterInvariant_of_mem_clusterStateList hε pts hc_mem) hc_box⟩

/-- Minimum $\ell_\infty$ distance from state $x$ to cluster centroids in `c :: cs`. -/
noncomputable def minCentroidDist {r : ℕ} (x : StateVec r) :
    StateCluster r → List (StateCluster r) → ℝ
  | c, [] => ‖x - c.centroid‖
  | c, c' :: cs => min ‖x - c.centroid‖ (minCentroidDist x c' cs)

/-- Existence of a cluster in `c :: cs` attaining `minCentroidDist x c cs`. -/
theorem exists_mem_eq_minCentroidDist {r : ℕ} (x : StateVec r) (c : StateCluster r)
    (cs : List (StateCluster r)) :
    ∃ y ∈ c :: cs, ‖x - y.centroid‖ = minCentroidDist x c cs := by
  induction cs generalizing c with
  | nil => exact ⟨c, List.mem_singleton_self c, rfl⟩
  | cons c' cs ih =>
    rw [minCentroidDist]
    obtain ⟨y, hy_mem, hy_eq⟩ := ih c'
    rcases le_total ‖x - c.centroid‖ (minCentroidDist x c' cs) with hle | hle
    · exact ⟨c, List.mem_cons_self, (min_eq_left hle).symm⟩
    · exact ⟨y, List.mem_cons_of_mem c hy_mem, hy_eq.trans (min_eq_right hle).symm⟩

private lemma minCentroidDist_le_of_mem {r : ℕ} (x : StateVec r) (c : StateCluster r)
    (cs : List (StateCluster r)) {y : StateCluster r} (hy : y ∈ c :: cs) :
    minCentroidDist x c cs ≤ ‖x - y.centroid‖ := by
  induction cs generalizing c with
  | nil => rw [List.mem_singleton.mp hy, minCentroidDist]
  | cons c' cs ih =>
    rw [minCentroidDist]
    rcases List.mem_cons.mp hy with rfl | hy'
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (ih c' hy')

/-- Selects a cluster in `c :: cs` minimizing $\ell_\infty$ centroid distance to $x$. -/
noncomputable def nearestCluster {r : ℕ} (x : StateVec r)
    (c : StateCluster r) (cs : List (StateCluster r)) : StateCluster r :=
  Classical.choose (exists_mem_eq_minCentroidDist x c cs)

/-- `nearestCluster x c cs` belongs to `c :: cs`. -/
theorem nearestCluster_mem {r : ℕ} (x : StateVec r)
    (c : StateCluster r) (cs : List (StateCluster r)) :
    nearestCluster x c cs ∈ c :: cs :=
  (Classical.choose_spec (exists_mem_eq_minCentroidDist x c cs)).1

/-- `nearestCluster x c cs` attains the minimum centroid distance over `c :: cs`. -/
theorem dist_nearestCluster_centroid_le {r : ℕ} (x : StateVec r)
    (c : StateCluster r) (cs : List (StateCluster r)) {y : StateCluster r} (hy : y ∈ c :: cs) :
    ‖x - (nearestCluster x c cs).centroid‖ ≤ ‖x - y.centroid‖ := by
  dsimp only [nearestCluster]
  rw [(Classical.choose_spec (exists_mem_eq_minCentroidDist x c cs)).2]
  exact minCentroidDist_le_of_mem x c cs hy

/-- Representative centroid of the nearest cluster in `clusters` to state $x$ (defaulting to $x$
when `clusters` is empty). -/
@[expose] noncomputable def nearestCentroid {r : ℕ} (clusters : List (StateCluster r))
    (x : StateVec r) : StateVec r :=
  match clusters with
  | [] => x
  | c :: cs => (nearestCluster x c cs).centroid

/-- Nearest centroid of an empty cluster list is $x$. -/
@[simp, grind =]
theorem nearestCentroid_nil {r : ℕ} (x : StateVec r) :
    nearestCentroid ([] : List (StateCluster r)) x = x := rfl

/-- Nearest centroid of a nonempty cluster list `c :: cs` is `(nearestCluster x c cs).centroid`. -/
@[simp, grind =]
theorem nearestCentroid_cons {r : ℕ} (c : StateCluster r) (cs : List (StateCluster r))
    (x : StateVec r) :
    nearestCentroid (c :: cs) x = (nearestCluster x c cs).centroid := rfl

/-- When `clusters = c :: cs`, `nearestCentroid clusters x` is the centroid of a member of
`clusters`. -/
theorem exists_mem_eq_nearestCentroid {r : ℕ} {clusters : List (StateCluster r)}
    (hne : clusters ≠ []) (x : StateVec r) :
    ∃ c ∈ clusters, c.centroid = nearestCentroid clusters x := by
  cases clusters with
  | nil => exact (hne rfl).elim
  | cons c cs => exact ⟨nearestCluster x c cs, nearestCluster_mem x c cs, rfl⟩

/-- If some cluster in `clusters` has centroid within $\delta$ of $x$, then
`nearestCentroid clusters x` is also within $\delta$ of $x$. -/
theorem dist_nearestCentroid_le {r : ℕ} {clusters : List (StateCluster r)} {x : StateVec r}
    {δ : ℝ} (h : ∃ c ∈ clusters, ‖x - c.centroid‖ ≤ δ) :
    ‖x - nearestCentroid clusters x‖ ≤ δ := by
  rcases h with ⟨c, hc_mem, hc_le⟩
  cases clusters with
  | nil => cases hc_mem
  | cons c₀ cs => exact (dist_nearestCluster_centroid_le x c₀ cs hc_mem).trans hc_le

/-- For any state $M$ in a list `states`, clustering `states` with tolerance $\varepsilon \ge 0$
yields `‖M - nearestCentroid clusters M‖ ≤ ε`. -/
theorem dist_nearestCentroid_clusterStateList_le {r : ℕ} {ε : ℝ} (hε : 0 ≤ ε)
    (states : List (StateVec r)) {M : StateVec r} (hM : M ∈ states) :
    ‖M - nearestCentroid
      (clusterStateList ε (states.map fun z ↦ (z, (0 : ℝ)))) M‖ ≤ ε :=
  dist_nearestCentroid_le
    (exists_cluster_dist_centroid_le hε (states.map fun z ↦ (z, (0 : ℝ)))
      (List.mem_map.mpr ⟨M, hM, rfl⟩))

/-! ### 2. Grönwall Flow Stability and Reachable-Set Error Propagation -/

/-- **Grönwall / Lipschitz flow stability**: for a $K$-Lipschitz vector field $v$ and elapsed
time $0 \le t$, $\| \varphi_t(x) - \varphi_t(y) \| \le e^{K t} \|x - y\|$. -/
theorem flowOfLipschitz_dist_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {v : E → E} {K : ℝ≥0} (hv : LipschitzWith K v)
    {t : ℝ} (ht : 0 ≤ t) (x y : E) :
    ‖TauCeti.flowOfLipschitz v hv t x - TauCeti.flowOfLipschitz v hv t y‖ ≤
      Real.exp ((K : ℝ) * t) * ‖x - y‖ := by
  have hlip := (TauCeti.lipschitzWith_flowOfLipschitz hv t).dist_le_mul x y
  rw [dist_eq_norm, dist_eq_norm] at hlip
  refine hlip.trans_eq ?_
  simp [Real.coe_toNNReal _ (Real.exp_pos _).le, abs_of_nonneg ht]

/-- **Running-cost integral perturbation bound**: if $v$ is $K$-Lipschitz, $c$ is continuous and
uniformly $L_c$-Lipschitz in state, and $a \le b$, then the epoch running-cost integrals from
initial states $x$ and $y$ differ by at most $L_c (b - a) e^{K (b - a)} \|x - y\|$. -/
theorem runningCost_integral_sub_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {v : E → E} {K L_c : ℝ≥0} (hv : LipschitzWith K v)
    {c : ℝ → E → ℝ} (hc : Continuous (Function.uncurry c))
    (hc_lip : ∀ t : ℝ, LipschitzWith L_c (c t))
    {a b : ℝ} (hab : a ≤ b) (x y : E) :
    |(∫ t in a..b, c t (TauCeti.flowOfLipschitz v hv (t - a) x)) -
      (∫ t in a..b, c t (TauCeti.flowOfLipschitz v hv (t - a) y))| ≤
      (L_c : ℝ) * (b - a) * Real.exp ((K : ℝ) * (b - a)) * ‖x - y‖ := by
  let f₁ : ℝ → ℝ := fun t ↦ c t (TauCeti.flowOfLipschitz v hv (t - a) x)
  let f₂ : ℝ → ℝ := fun t ↦ c t (TauCeti.flowOfLipschitz v hv (t - a) y)
  have hf₁_cont : Continuous f₁ :=
    hc.comp ((continuous_id : Continuous (fun t : ℝ ↦ t)).prodMk
      ((TauCeti.flowOfLipschitz v hv).continuous (continuous_id.sub continuous_const)
        continuous_const))
  have hf₂_cont : Continuous f₂ :=
    hc.comp ((continuous_id : Continuous (fun t : ℝ ↦ t)).prodMk
      ((TauCeti.flowOfLipschitz v hv).continuous (continuous_id.sub continuous_const)
        continuous_const))
  change |(∫ t in a..b, f₁ t) - (∫ t in a..b, f₂ t)| ≤ _
  rw [← intervalIntegral.integral_sub (hf₁_cont.intervalIntegrable a b)
    (hf₂_cont.intervalIntegrable a b), ← Real.norm_eq_abs]
  have hbound : ∀ t ∈ Set.uIoc a b,
      ‖f₁ t - f₂ t‖ ≤ (L_c : ℝ) * Real.exp ((K : ℝ) * (b - a)) * ‖x - y‖ := by
    intro t ht
    rw [Set.uIoc_of_le hab] at ht
    have hta_nonneg : 0 ≤ t - a := sub_nonneg.mpr ht.1.le
    have hta_le : t - a ≤ b - a := sub_le_sub_right ht.2 a
    have hflow : ‖TauCeti.flowOfLipschitz v hv (t - a) x -
        TauCeti.flowOfLipschitz v hv (t - a) y‖ ≤
        Real.exp ((K : ℝ) * (b - a)) * ‖x - y‖ :=
      (flowOfLipschitz_dist_le hv hta_nonneg x y).trans
        (mul_le_mul_of_nonneg_right
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hta_le K.coe_nonneg))
          (norm_nonneg _))
    have hc_dist : ‖f₁ t - f₂ t‖ ≤ (L_c : ℝ) *
        ‖TauCeti.flowOfLipschitz v hv (t - a) x - TauCeti.flowOfLipschitz v hv (t - a) y‖ := by
      simpa [f₁, f₂, dist_eq_norm] using (hc_lip t).dist_le_mul
        (TauCeti.flowOfLipschitz v hv (t - a) x) (TauCeti.flowOfLipschitz v hv (t - a) y)
    refine hc_dist.trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hflow L_c.coe_nonneg
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const hbound
  rw [abs_of_nonneg (sub_nonneg.mpr hab)] at hint
  exact hint.trans_eq (by ring)

/-- Propagated $\ell_\infty$ reachable-set error bound $\delta_k$ for `clusteredReachableStates`
(cluster-then-propagate), defined by $\delta_0 = 0$ and
$\delta_{s+1} = e^{L_s (\tau_{s+1} - \tau_s)} (\delta_s + \varepsilon)$. -/
@[expose] noncomputable def clusteredStateErrorBound {S : ℕ} (L : Fin S → ℝ≥0)
    (tau : Fin (S + 1) → ℝ) (ε : ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 =>
    if hk : k < S then
      let s : Fin S := ⟨k, hk⟩
      Real.exp ((L s : ℝ) * (tau s.succ - tau s.castSucc)) *
        (clusteredStateErrorBound L tau ε k + ε)
    else
      clusteredStateErrorBound L tau ε k

/-- At epoch $0$, `clusteredStateErrorBound` is $0$. -/
@[simp, grind =]
theorem clusteredStateErrorBound_zero {S : ℕ} (L : Fin S → ℝ≥0)
    (tau : Fin (S + 1) → ℝ) (ε : ℝ) :
    clusteredStateErrorBound L tau ε 0 = 0 := rfl

/-- One-step recurrence for `clusteredStateErrorBound`. -/
@[simp, grind =]
theorem clusteredStateErrorBound_succ {S : ℕ} (L : Fin S → ℝ≥0)
    (tau : Fin (S + 1) → ℝ) (ε : ℝ) (s : Fin S) :
    clusteredStateErrorBound L tau ε (s.val + 1) =
      Real.exp ((L s : ℝ) * (tau s.succ - tau s.castSucc)) *
        (clusteredStateErrorBound L tau ε s.val + ε) :=
  dite_eq_left s.isLt

/-- Nonnegativity of `clusteredStateErrorBound` for $0 \le \varepsilon$. -/
theorem clusteredStateErrorBound_nonneg {S : ℕ} (L : Fin S → ℝ≥0)
    (tau : Fin (S + 1) → ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    ∀ k : ℕ, 0 ≤ clusteredStateErrorBound L tau ε k
  | 0 => le_rfl
  | k + 1 => by
    rw [clusteredStateErrorBound]
    split_ifs
    · exact mul_nonneg (Real.exp_pos _).le
        (add_nonneg (clusteredStateErrorBound_nonneg L tau hε k) hε)
    · exact clusteredStateErrorBound_nonneg L tau hε k

/-- Exact linearity of `clusteredStateErrorBound` in $\varepsilon$. -/
theorem clusteredStateErrorBound_eq_mul {S : ℕ} (L : Fin S → ℝ≥0)
    (tau : Fin (S + 1) → ℝ) (ε : ℝ) :
    ∀ k : ℕ, clusteredStateErrorBound L tau ε k = ε * clusteredStateErrorBound L tau 1 k
  | 0 => by simp
  | k + 1 => by
    rw [clusteredStateErrorBound, clusteredStateErrorBound]
    split_ifs
    · rw [clusteredStateErrorBound_eq_mul L tau ε k]
      ring
    · exact clusteredStateErrorBound_eq_mul L tau ε k

/-- At $\varepsilon = 0$, `clusteredStateErrorBound` vanishes identically. -/
@[simp, grind =]
theorem clusteredStateErrorBound_zero_eps {S : ℕ} (L : Fin S → ℝ≥0)
    (tau : Fin (S + 1) → ℝ) (k : ℕ) :
    clusteredStateErrorBound L tau 0 k = 0 := by
  rw [clusteredStateErrorBound_eq_mul, zero_mul]

/-- **Reachable-set covering theorem for `clusteredReachableStates`**: for $0 \le \varepsilon$,
every exact reachable state $M^* \in \mathcal{N}_s^*$ lies within $\ell_\infty$ distance
`clusteredStateErrorBound L P.grid.tau ε s.val` of at least one state $M \in \mathcal{N}_s$. -/
theorem clusteredReachableStates_approx_error {r d S : ℕ} (P : PricingProgram r d S)
    {L : Fin S → ℝ≥0}
    (hf : ∀ s : Fin S, ∀ a ∈ P.actionSet s, LipschitzWith (L s) (P.field s a))
    {ε : ℝ} (hε : 0 ≤ ε) (M₀ : StateVec r) :
    ∀ s : Fin (S + 1), ∀ M_exact ∈ exactReachableStates P hf M₀ s,
      ∃ M_clust ∈ clusteredReachableStates P hf ε M₀ s,
        ‖M_exact - M_clust‖ ≤ clusteredStateErrorBound L P.grid.tau ε s.val := by
  intro s
  obtain ⟨k, hk, rfl⟩ : ∃ k : ℕ, ∃ hk : k ≤ S, s = ⟨k, Nat.lt_succ_of_le hk⟩ :=
    ⟨s.val, Nat.le_of_lt_succ s.isLt, Fin.ext rfl⟩
  induction k with
  | zero =>
    intro M_exact hM
    change M_exact ∈ exactReachableStates P hf M₀ 0 at hM
    rw [exactReachableStates_zero, Set.mem_singleton_iff] at hM
    rw [hM]
    refine ⟨M₀, ?_, by simp⟩
    change M₀ ∈ clusteredReachableStates P hf ε M₀ 0
    rw [clusteredReachableStates_zero]
    exact List.mem_singleton_self M₀
  | succ m ih =>
    intro M'_exact hM'
    let j : Fin S := ⟨m, hk⟩
    change M'_exact ∈ exactReachableStates P hf M₀ j.succ at hM'
    rw [mem_exactReachableStates_succ] at hM'
    rcases hM' with ⟨M_exact, hM_exact, a, rfl⟩
    obtain ⟨M_clust, hM_clust, hdist⟩ := ih (Nat.le_of_succ_le hk) M_exact hM_exact
    obtain ⟨c, hc_mem, hc_dist⟩ := exists_cluster_dist_centroid_le hε
      ((clusteredReachableStates P hf ε M₀ j.castSucc).map fun M ↦ (M, (0 : ℝ)))
      (List.mem_map.mpr ⟨M_clust, hM_clust, rfl⟩)
    refine ⟨TauCeti.flowOfLipschitz (P.field j a.1) (hf j a.1 a.2)
        (P.grid.tau j.succ - P.grid.tau j.castSucc) c.centroid, ?_, ?_⟩
    · change _ ∈ clusteredReachableStates P hf ε M₀ j.succ
      rw [mem_clusteredReachableStates_succ]
      exact ⟨c, hc_mem, a, rfl⟩
    · have htri : ‖M_exact - c.centroid‖ ≤
          clusteredStateErrorBound L P.grid.tau ε m + ε := by
        rw [← sub_add_sub_cancel M_exact M_clust c.centroid]
        exact (norm_add_le _ _).trans (add_le_add hdist hc_dist)
      have hflow := flowOfLipschitz_dist_le (hf j a.1 a.2) (P.grid.step_nonneg j)
        M_exact c.centroid
      change _ ≤ clusteredStateErrorBound L P.grid.tau ε (j.val + 1)
      rw [clusteredStateErrorBound_succ]
      exact hflow.trans (mul_le_mul_of_nonneg_left htri (Real.exp_pos _).le)

/-- Recursive helper defining the forward propagate-then-cluster reachable state lists
$\mathcal{N}_k^{\mathrm{fwd}}$. -/
@[expose] noncomputable def forwardClusteredStatesAux {r d S : ℕ} (P : PricingProgram r d S)
    {L : Fin S → ℝ≥0}
    (hf : ∀ s : Fin S, ∀ a ∈ P.actionSet s, LipschitzWith (L s) (P.field s a))
    (ε : ℝ) (M₀ : StateVec r) : ℕ → List (StateVec r)
  | 0 => [M₀]
  | k + 1 =>
    if hk : k < S then
      let s : Fin S := ⟨k, hk⟩
      let prop := (forwardClusteredStatesAux P hf ε M₀ k).flatMap fun M ↦
        (P.actionSet s).attach.toList.map
          (flowStepAction (P.actionSet s) (P.field s) (hf s)
            (P.grid.tau s.succ - P.grid.tau s.castSucc) M)
      (clusterStateList ε (prop.map fun M ↦ (M, (0 : ℝ)))).map StateCluster.centroid
    else
      forwardClusteredStatesAux P hf ε M₀ k

/-- Forward propagate-then-cluster reachable state list $\mathcal{N}_s^{\mathrm{fwd}}$ at epoch
$s : \mathrm{Fin}\,(S + 1)$. -/
@[expose] noncomputable def forwardClusteredStates {r d S : ℕ} (P : PricingProgram r d S)
    {L : Fin S → ℝ≥0}
    (hf : ∀ s : Fin S, ∀ a ∈ P.actionSet s, LipschitzWith (L s) (P.field s a))
    (ε : ℝ) (M₀ : StateVec r) (s : Fin (S + 1)) : List (StateVec r) :=
  forwardClusteredStatesAux P hf ε M₀ s.val

/-- At epoch $0$, `forwardClusteredStates` is `[M₀]`. -/
@[simp, grind =]
theorem forwardClusteredStates_zero {r d S : ℕ} (P : PricingProgram r d S)
    {L : Fin S → ℝ≥0}
    (hf : ∀ s : Fin S, ∀ a ∈ P.actionSet s, LipschitzWith (L s) (P.field s a))
    (ε : ℝ) (M₀ : StateVec r) :
    forwardClusteredStates P hf ε M₀ 0 = [M₀] := rfl

/-- Propagated $\ell_\infty$ reachable-set error bound for `forwardClusteredStates`, defined by
$E_0 = 0$ and $E_{s+1} = e^{L_s (\tau_{s+1} - \tau_s)} E_s + \varepsilon$. -/
@[expose] noncomputable def forwardStateErrorBound {S : ℕ} (L : Fin S → ℝ≥0)
    (tau : Fin (S + 1) → ℝ) (ε : ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 =>
    if hk : k < S then
      let s : Fin S := ⟨k, hk⟩
      Real.exp ((L s : ℝ) * (tau s.succ - tau s.castSucc)) *
        forwardStateErrorBound L tau ε k + ε
    else
      forwardStateErrorBound L tau ε k

/-- At epoch $0$, `forwardStateErrorBound` is $0$. -/
@[simp, grind =]
theorem forwardStateErrorBound_zero {S : ℕ} (L : Fin S → ℝ≥0)
    (tau : Fin (S + 1) → ℝ) (ε : ℝ) :
    forwardStateErrorBound L tau ε 0 = 0 := rfl

/-- One-step recurrence for `forwardStateErrorBound`. -/
@[simp, grind =]
theorem forwardStateErrorBound_succ {S : ℕ} (L : Fin S → ℝ≥0)
    (tau : Fin (S + 1) → ℝ) (ε : ℝ) (s : Fin S) :
    forwardStateErrorBound L tau ε (s.val + 1) =
      Real.exp ((L s : ℝ) * (tau s.succ - tau s.castSucc)) *
        forwardStateErrorBound L tau ε s.val + ε :=
  dite_eq_left s.isLt

/-- Closed-form exponential-sum representation of `forwardStateErrorBound` for $0 \le k \le S$. -/
theorem forwardStateErrorBound_eq_sum {S : ℕ} (L : Fin S → ℝ≥0)
    (tau : Fin (S + 1) → ℝ) (ε : ℝ) :
    ∀ k : ℕ, k ≤ S →
      forwardStateErrorBound L tau ε k =
        ε * ∑ j ∈ Finset.Ico 1 (k + 1), Real.exp (∑ ν ∈ Finset.Ico j k,
          if hν : ν < S then
            let s : Fin S := ⟨ν, hν⟩
            (L s : ℝ) * (tau s.succ - tau s.castSucc)
          else 0)
  | 0, _ => by simp
  | m + 1, hm => by
    let s : Fin S := ⟨m, hm⟩
    have hm_le : m ≤ S := Nat.le_of_succ_le hm
    have ih := forwardStateErrorBound_eq_sum L tau ε m hm_le
    change forwardStateErrorBound L tau ε (s.val + 1) = _
    rw [forwardStateErrorBound_succ, ih,
      Finset.sum_Ico_succ_top (Nat.succ_le_succ (Nat.zero_le m)),
      Finset.Ico_self (m + 1), Finset.sum_empty, Real.exp_zero]
    have hsplit : (∑ j ∈ Finset.Ico 1 (m + 1), Real.exp (∑ ν ∈ Finset.Ico j (m + 1),
        if hν : ν < S then
          let u : Fin S := ⟨ν, hν⟩
          (L u : ℝ) * (tau u.succ - tau u.castSucc)
        else 0)) =
        Real.exp ((L s : ℝ) * (tau s.succ - tau s.castSucc)) *
          ∑ j ∈ Finset.Ico 1 (m + 1), Real.exp (∑ ν ∈ Finset.Ico j m,
            if hν : ν < S then
              let u : Fin S := ⟨ν, hν⟩
              (L u : ℝ) * (tau u.succ - tau u.castSucc)
            else 0) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hj).2
      have hm_lt : m < S := hm
      rw [Finset.sum_Ico_succ_top hjm, dite_eq_left hm_lt, add_comm, Real.exp_add]
    rw [hsplit]
    ring

/-- **Reachable-set covering theorem for `forwardClusteredStates`**: for $0 \le \varepsilon$,
every exact reachable state $M^* \in \mathcal{N}_s^*$ lies within $\ell_\infty$ distance
`forwardStateErrorBound L P.grid.tau ε s.val` of at least one state
$M \in \mathcal{N}_s^{\mathrm{fwd}}$. -/
theorem forwardClusteredStates_approx_error {r d S : ℕ} (P : PricingProgram r d S)
    {L : Fin S → ℝ≥0}
    (hf : ∀ s : Fin S, ∀ a ∈ P.actionSet s, LipschitzWith (L s) (P.field s a))
    {ε : ℝ} (hε : 0 ≤ ε) (M₀ : StateVec r) :
    ∀ s : Fin (S + 1), ∀ M_exact ∈ exactReachableStates P hf M₀ s,
      ∃ M_clust ∈ forwardClusteredStates P hf ε M₀ s,
        ‖M_exact - M_clust‖ ≤ forwardStateErrorBound L P.grid.tau ε s.val := by
  intro s
  obtain ⟨k, hk, rfl⟩ : ∃ k : ℕ, ∃ hk : k ≤ S, s = ⟨k, Nat.lt_succ_of_le hk⟩ :=
    ⟨s.val, Nat.le_of_lt_succ s.isLt, Fin.ext rfl⟩
  induction k with
  | zero =>
    intro M_exact hM
    change M_exact ∈ exactReachableStates P hf M₀ 0 at hM
    rw [exactReachableStates_zero, Set.mem_singleton_iff] at hM
    rw [hM]
    refine ⟨M₀, ?_, by simp⟩
    change M₀ ∈ forwardClusteredStates P hf ε M₀ 0
    rw [forwardClusteredStates_zero]
    exact List.mem_singleton_self M₀
  | succ m ih =>
    intro M'_exact hM'
    let j : Fin S := ⟨m, hk⟩
    change M'_exact ∈ exactReachableStates P hf M₀ j.succ at hM'
    rw [mem_exactReachableStates_succ] at hM'
    rcases hM' with ⟨M_exact, hM_exact, a, rfl⟩
    obtain ⟨M_clust, hM_clust, hdist⟩ := ih (Nat.le_of_succ_le hk) M_exact hM_exact
    let prop := (forwardClusteredStatesAux P hf ε M₀ m).flatMap fun M ↦
      (P.actionSet j).attach.toList.map
        (flowStepAction (P.actionSet j) (P.field j) (hf j)
          (P.grid.tau j.succ - P.grid.tau j.castSucc) M)
    let M_prop := TauCeti.flowOfLipschitz (P.field j a.1) (hf j a.1 a.2)
      (P.grid.tau j.succ - P.grid.tau j.castSucc) M_clust
    have hM_prop : M_prop ∈ prop := by
      simp only [prop, List.mem_flatMap, List.mem_map, Finset.mem_toList, Finset.mem_attach,
        true_and]
      refine ⟨M_clust, hM_clust, a, ?_⟩
      rfl
    obtain ⟨c, hc_mem, hc_dist⟩ := exists_cluster_dist_centroid_le hε
      (prop.map fun M ↦ (M, (0 : ℝ))) (List.mem_map.mpr ⟨M_prop, hM_prop, rfl⟩)
    refine ⟨c.centroid, ?_, ?_⟩
    · change c.centroid ∈ forwardClusteredStatesAux P hf ε M₀ (j.val + 1)
      rw [forwardClusteredStatesAux, dite_eq_left j.isLt]
      exact List.mem_map.mpr ⟨c, hc_mem, rfl⟩
    · have hflow : ‖TauCeti.flowOfLipschitz (P.field j a.1) (hf j a.1 a.2)
          (P.grid.tau j.succ - P.grid.tau j.castSucc) M_exact - M_prop‖ ≤
          Real.exp ((L j : ℝ) * (P.grid.tau j.succ - P.grid.tau j.castSucc)) *
            forwardStateErrorBound L P.grid.tau ε m :=
        (flowOfLipschitz_dist_le (hf j a.1 a.2) (P.grid.step_nonneg j)
          M_exact M_clust).trans (mul_le_mul_of_nonneg_left hdist (Real.exp_pos _).le)
      change _ ≤ forwardStateErrorBound L P.grid.tau ε (j.val + 1)
      rw [forwardStateErrorBound_succ, ← sub_add_sub_cancel _ M_prop c.centroid]
      exact (norm_add_le _ _).trans (add_le_add hflow hc_dist)

/-! ### 3. Clustered Bellman Value Iteration and $\mathcal{O}(\varepsilon)$ Suboptimality -/

/-- Backward induction helper for `clusteredBellmanValue`, projecting states onto the nearest
cluster centroid of `clusteredReachableStates` at each epoch. -/
@[expose] noncomputable def clusteredBellmanValueAux {r d S : ℕ} (P : PricingProgram r d S)
    {L : Fin S → ℝ≥0}
    (hf : ∀ s : Fin S, ∀ a ∈ P.actionSet s, LipschitzWith (L s) (P.field s a))
    (hne : ∀ s : Fin S, (P.actionSet s).Nonempty) (ε : ℝ) (M₀ : StateVec r) :
    ∀ k : ℕ, k ≤ S → StateVec r → ℝ
  | 0, _, M_curr => P.terminalCost M_curr + P.dualShift
  | k + 1, hk, M_curr =>
    let s : Fin S := ⟨S - (k + 1), Nat.sub_lt_of_pos_le (Nat.succ_pos k) hk⟩
    let clusters := clusterStateList ε
      ((clusteredReachableStates P hf ε M₀ s.castSucc).map fun M ↦ (M, (0 : ℝ)))
    let M_hat := nearestCentroid clusters M_curr
    (P.actionSet s).attach.inf' (Finset.attach_nonempty_iff.mpr (hne s))
      (bellmanStepValue P hf s
        (clusteredBellmanValueAux P hf hne ε M₀ k (Nat.le_of_succ_le hk)) M_hat)

/-- Clustered backward-induction Bellman value function $\widehat{V}_s(M)$ for tolerance
$\varepsilon$. -/
@[expose] noncomputable def clusteredBellmanValue {r d S : ℕ} (P : PricingProgram r d S)
    {L : Fin S → ℝ≥0}
    (hf : ∀ s : Fin S, ∀ a ∈ P.actionSet s, LipschitzWith (L s) (P.field s a))
    (hne : ∀ s : Fin S, (P.actionSet s).Nonempty) (ε : ℝ) (M₀ : StateVec r)
    (s : Fin (S + 1)) (M_curr : StateVec r) : ℝ :=
  clusteredBellmanValueAux P hf hne ε M₀ (S - s.val) (Nat.sub_le S s.val) M_curr

/-- Terminal condition of `clusteredBellmanValue` at epoch $S$. -/
@[simp, grind =]
theorem clusteredBellmanValue_last {r d S : ℕ} (P : PricingProgram r d S)
    {L : Fin S → ℝ≥0}
    (hf : ∀ s : Fin S, ∀ a ∈ P.actionSet s, LipschitzWith (L s) (P.field s a))
    (hne : ∀ s : Fin S, (P.actionSet s).Nonempty) (ε : ℝ) (M₀ M_curr : StateVec r) :
    clusteredBellmanValue P hf hne ε M₀ ⟨S, Nat.lt_succ_self S⟩ M_curr =
      P.terminalCost M_curr + P.dualShift := by
  simp [clusteredBellmanValue, clusteredBellmanValueAux]

/-- Backward dynamic programming equation for `clusteredBellmanValue` at epoch $s$. -/
theorem clusteredBellmanValue_castSucc {r d S : ℕ} (P : PricingProgram r d S)
    {L : Fin S → ℝ≥0}
    (hf : ∀ s : Fin S, ∀ a ∈ P.actionSet s, LipschitzWith (L s) (P.field s a))
    (hne : ∀ s : Fin S, (P.actionSet s).Nonempty) (ε : ℝ) (M₀ : StateVec r)
    (s : Fin S) (M_curr : StateVec r) :
    clusteredBellmanValue P hf hne ε M₀ s.castSucc M_curr =
      (P.actionSet s).attach.inf' (Finset.attach_nonempty_iff.mpr (hne s))
        (bellmanStepValue P hf s (clusteredBellmanValue P hf hne ε M₀ s.succ)
          (nearestCentroid
            (clusterStateList ε
              ((clusteredReachableStates P hf ε M₀ s.castSucc).map fun M ↦ (M, (0 : ℝ))))
            M_curr)) := by
  have hk_le : (S - s.succ.val) + 1 ≤ S := by change (S - (s.val + 1)) + 1 ≤ S; omega
  have hs_eq : (⟨S - ((S - s.succ.val) + 1),
      Nat.sub_lt_of_pos_le (Nat.succ_pos _) hk_le⟩ : Fin S) = s := by
    ext; change S - ((S - (s.val + 1)) + 1) = s.val; omega
  have haux_eq : clusteredBellmanValueAux P hf hne ε M₀ (S - s.castSucc.val)
      (Nat.sub_le S s.castSucc.val) =
      clusteredBellmanValueAux P hf hne ε M₀ ((S - s.succ.val) + 1) hk_le := by
    congr 1; change S - s.val = (S - (s.val + 1)) + 1; omega
  rw [clusteredBellmanValue, haux_eq]
  change (P.actionSet _).attach.inf' (Finset.attach_nonempty_iff.mpr (hne _))
      (bellmanStepValue P hf _ (clusteredBellmanValueAux P hf hne ε M₀ (S - s.succ.val) _)
        (nearestCentroid (clusterStateList ε
          ((clusteredReachableStates P hf ε M₀ (Fin.castSucc _)).map fun M ↦ (M, (0 : ℝ))))
          M_curr)) = _
  rw [hs_eq]
  rfl

/-- State-perturbation Lipschitz slope $\alpha_k$ in backward value-error propagation. -/
noncomputable def valueErrorStateSlope {S : ℕ} (L : Fin S → ℝ≥0)
    (tau : Fin (S + 1) → ℝ) (L_run L_term : ℝ≥0) : ℕ → ℝ
  | 0 => (L_term : ℝ)
  | k + 1 =>
    if hk : k < S then
      let s : Fin S := ⟨S - (k + 1), Nat.sub_lt_of_pos_le (Nat.succ_pos k) hk⟩
      ((L_run : ℝ) * (tau s.succ - tau s.castSucc) +
        valueErrorStateSlope L tau L_run L_term k) *
        Real.exp ((L s : ℝ) * (tau s.succ - tau s.castSucc))
    else
      valueErrorStateSlope L tau L_run L_term k

/-- Nonnegativity of `valueErrorStateSlope`. -/
theorem valueErrorStateSlope_nonneg {S : ℕ} (L : Fin S → ℝ≥0)
    {tau : Fin (S + 1) → ℝ} (htau : Monotone tau) (L_run L_term : ℝ≥0) :
    ∀ k : ℕ, 0 ≤ valueErrorStateSlope L tau L_run L_term k
  | 0 => L_term.coe_nonneg
  | k + 1 => by
    rw [valueErrorStateSlope]
    split_ifs with hk
    · let s : Fin S := ⟨S - (k + 1), Nat.sub_lt_of_pos_le (Nat.succ_pos k) hk⟩
      have hdt : 0 ≤ tau s.succ - tau s.castSucc := sub_nonneg.mpr (htau (Fin.castSucc_le_succ s))
      exact mul_nonneg (add_nonneg (mul_nonneg L_run.coe_nonneg hdt)
        (valueErrorStateSlope_nonneg L htau L_run L_term k)) (Real.exp_pos _).le
    · exact valueErrorStateSlope_nonneg L htau L_run L_term k

/-- Accumulated $\varepsilon$-error coefficient $\beta_k$ in backward value-error propagation. -/
noncomputable def valueErrorEpsCoeff {S : ℕ} (L : Fin S → ℝ≥0)
    (tau : Fin (S + 1) → ℝ) (L_run L_term : ℝ≥0) : ℕ → ℝ
  | 0 => 0
  | k + 1 =>
    if k < S then
      valueErrorStateSlope L tau L_run L_term (k + 1) +
        valueErrorEpsCoeff L tau L_run L_term k
    else
      valueErrorEpsCoeff L tau L_run L_term k

/-- Nonnegativity of `valueErrorEpsCoeff`. -/
theorem valueErrorEpsCoeff_nonneg {S : ℕ} (L : Fin S → ℝ≥0)
    {tau : Fin (S + 1) → ℝ} (htau : Monotone tau) (L_run L_term : ℝ≥0) :
    ∀ k : ℕ, 0 ≤ valueErrorEpsCoeff L tau L_run L_term k
  | 0 => le_rfl
  | k + 1 => by
    rw [valueErrorEpsCoeff]
    split_ifs
    · exact add_nonneg (valueErrorStateSlope_nonneg L htau L_run L_term (k + 1))
        (valueErrorEpsCoeff_nonneg L htau L_run L_term k)
    · exact valueErrorEpsCoeff_nonneg L htau L_run L_term k

private lemma abs_inf'_sub_inf'_le {α : Type*} (s : Finset α) (hs : s.Nonempty)
    (f g : α → ℝ) {B : ℝ} (hB : ∀ a ∈ s, |f a - g a| ≤ B) :
    |s.inf' hs f - s.inf' hs g| ≤ B := by
  have h1 : s.inf' hs f ≤ s.inf' hs g + B := by
    rw [← sub_le_iff_le_add]
    refine Finset.le_inf' hs _ fun a ha ↦ ?_
    linarith [(abs_le.mp (hB a ha)).2, Finset.inf'_le f ha]
  have h2 : s.inf' hs g ≤ s.inf' hs f + B := by
    rw [← sub_le_iff_le_add]
    refine Finset.le_inf' hs _ fun a ha ↦ ?_
    linarith [(abs_le.mp (hB a ha)).1, Finset.inf'_le g ha]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma abs_bellmanValueAux_sub_clusteredBellmanValueAux_le {r d S : ℕ}
    (P : PricingProgram r d S) {L : Fin S → ℝ≥0}
    (hf : ∀ s : Fin S, ∀ a ∈ P.actionSet s, LipschitzWith (L s) (P.field s a))
    (hne : ∀ s : Fin S, (P.actionSet s).Nonempty)
    (hrc : Continuous (Function.uncurry P.runningCost))
    {L_run L_term : ℝ≥0}
    (hrc_lip : ∀ t : ℝ, LipschitzWith L_run (P.runningCost t))
    (hterm_lip : LipschitzWith L_term P.terminalCost)
    {ε : ℝ} (hε : 0 ≤ ε) (M₀ : StateVec r) :
    ∀ k : ℕ, ∀ hk : k ≤ S, ∀ M_exact M_clust : StateVec r,
      M_clust ∈ clusteredReachableStates P hf ε M₀ ⟨S - k, Nat.lt_succ_of_le (Nat.sub_le S k)⟩ →
      |bellmanValueAux P hf hne k hk M_exact -
        clusteredBellmanValueAux P hf hne ε M₀ k hk M_clust| ≤
        valueErrorStateSlope L P.grid.tau L_run L_term k * ‖M_exact - M_clust‖ +
        valueErrorEpsCoeff L P.grid.tau L_run L_term k * ε := by
  intro k
  induction k with
  | zero =>
    intro _ M_exact M_clust _
    change |(P.terminalCost M_exact + P.dualShift) -
        (P.terminalCost M_clust + P.dualShift)| ≤
      valueErrorStateSlope L P.grid.tau L_run L_term 0 * ‖M_exact - M_clust‖ +
        valueErrorEpsCoeff L P.grid.tau L_run L_term 0 * ε
    simp only [valueErrorStateSlope, valueErrorEpsCoeff, zero_mul, add_zero,
      add_sub_add_right_eq_sub]
    simpa [dist_eq_norm] using hterm_lip.dist_le_mul M_exact M_clust
  | succ m ih =>
    intro hk M_exact M_clust hM_clust
    let s : Fin S := ⟨S - (m + 1), Nat.sub_lt_of_pos_le (Nat.succ_pos m) hk⟩
    have hm : m ≤ S := Nat.le_of_succ_le hk
    have hsub_eq : S - m = (S - (m + 1)) + 1 := by omega
    have hs_cast : (⟨S - (m + 1), Nat.lt_succ_of_le (Nat.sub_le S (m + 1))⟩ : Fin (S + 1)) =
        s.castSucc := rfl
    have hs_succ : (⟨S - m, Nat.lt_succ_of_le (Nat.sub_le S m)⟩ : Fin (S + 1)) = s.succ := by
      ext; exact hsub_eq
    rw [hs_cast] at hM_clust
    let clusters := clusterStateList ε
      ((clusteredReachableStates P hf ε M₀ s.castSucc).map fun M ↦ (M, (0 : ℝ)))
    let M_hat := nearestCentroid clusters M_clust
    obtain ⟨c_near, hc_near, hc_near_dist⟩ := exists_cluster_dist_centroid_le hε
      ((clusteredReachableStates P hf ε M₀ s.castSucc).map fun M ↦ (M, (0 : ℝ)))
      (List.mem_map.mpr ⟨M_clust, hM_clust, rfl⟩)
    have hclusters_ne : clusters ≠ [] := fun heq ↦ by
      dsimp [clusters] at heq; rw [heq] at hc_near; cases hc_near
    obtain ⟨c_rep, hc_rep_mem, hc_rep_eq⟩ := exists_mem_eq_nearestCentroid hclusters_ne M_clust
    have hM_hat_dist : ‖M_clust - M_hat‖ ≤ ε :=
      dist_nearestCentroid_le ⟨c_near, hc_near, hc_near_dist⟩
    have htri : ‖M_exact - M_hat‖ ≤ ‖M_exact - M_clust‖ + ε := by
      rw [← sub_add_sub_cancel M_exact M_clust M_hat]
      exact (norm_add_le _ _).trans (add_le_add le_rfl hM_hat_dist)
    change |(P.actionSet s).attach.inf' (Finset.attach_nonempty_iff.mpr (hne s))
        (bellmanStepValue P hf s (bellmanValueAux P hf hne m hm) M_exact) -
      (P.actionSet s).attach.inf' (Finset.attach_nonempty_iff.mpr (hne s))
        (bellmanStepValue P hf s (clusteredBellmanValueAux P hf hne ε M₀ m hm) M_hat)| ≤ _
    refine abs_inf'_sub_inf'_le _ (Finset.attach_nonempty_iff.mpr (hne s)) _ _ fun a _ ↦ ?_
    let M_next_exact := TauCeti.flowOfLipschitz (P.field s a.1) (hf s a.1 a.2)
      (P.grid.tau s.succ - P.grid.tau s.castSucc) M_exact
    let M_next_clust := TauCeti.flowOfLipschitz (P.field s a.1) (hf s a.1 a.2)
      (P.grid.tau s.succ - P.grid.tau s.castSucc) M_hat
    have hM_next_clust : M_next_clust ∈ clusteredReachableStates P hf ε M₀
        ⟨S - m, Nat.lt_succ_of_le (Nat.sub_le S m)⟩ := by
      rw [hs_succ, mem_clusteredReachableStates_succ]
      exact ⟨c_rep, hc_rep_mem, a, by rw [hc_rep_eq]⟩
    have hflow_next : ‖M_next_exact - M_next_clust‖ ≤
        Real.exp ((L s : ℝ) * (P.grid.tau s.succ - P.grid.tau s.castSucc)) *
          ‖M_exact - M_hat‖ :=
      flowOfLipschitz_dist_le (hf s a.1 a.2) (P.grid.step_nonneg s) M_exact M_hat
    have hint_diff := runningCost_integral_sub_le (hf s a.1 a.2) hrc hrc_lip
      (P.grid.tau_le_tau (Fin.castSucc_le_succ s)) M_exact M_hat
    have hval_diff := ih hm M_next_exact M_next_clust hM_next_clust
    have hslope_m := valueErrorStateSlope_nonneg L P.grid.mono L_run L_term m
    have hk_lt : m < S := hk
    have hslope_succ : valueErrorStateSlope L P.grid.tau L_run L_term (m + 1) =
        ((L_run : ℝ) * (P.grid.tau s.succ - P.grid.tau s.castSucc) +
          valueErrorStateSlope L P.grid.tau L_run L_term m) *
          Real.exp ((L s : ℝ) * (P.grid.tau s.succ - P.grid.tau s.castSucc)) := by
      rw [valueErrorStateSlope, dite_eq_left hk_lt]
    have heps_succ : valueErrorEpsCoeff L P.grid.tau L_run L_term (m + 1) =
        valueErrorStateSlope L P.grid.tau L_run L_term (m + 1) +
          valueErrorEpsCoeff L P.grid.tau L_run L_term m := by
      rw [valueErrorEpsCoeff]
      split_ifs
      rfl
    let I₁ := ∫ t in P.grid.tau s.castSucc..P.grid.tau s.succ,
      P.runningCost t (TauCeti.flowOfLipschitz (P.field s a.1) (hf s a.1 a.2)
        (t - P.grid.tau s.castSucc) M_exact)
    let I₂ := ∫ t in P.grid.tau s.castSucc..P.grid.tau s.succ,
      P.runningCost t (TauCeti.flowOfLipschitz (P.field s a.1) (hf s a.1 a.2)
        (t - P.grid.tau s.castSucc) M_hat)
    have hstep_sub : bellmanStepValue P hf s (bellmanValueAux P hf hne m hm) M_exact a -
        bellmanStepValue P hf s (clusteredBellmanValueAux P hf hne ε M₀ m hm) M_hat a =
        (I₁ - I₂) + (bellmanValueAux P hf hne m hm M_next_exact -
          clusteredBellmanValueAux P hf hne ε M₀ m hm M_next_clust) := by
      simp only [bellmanStepValue_apply, I₁, I₂]; ring
    rw [hstep_sub]
    calc |(I₁ - I₂) + (bellmanValueAux P hf hne m hm M_next_exact -
            clusteredBellmanValueAux P hf hne ε M₀ m hm M_next_clust)|
        ≤ |I₁ - I₂| + |bellmanValueAux P hf hne m hm M_next_exact -
            clusteredBellmanValueAux P hf hne ε M₀ m hm M_next_clust| := abs_add_le _ _
      _ ≤ (L_run : ℝ) * (P.grid.tau s.succ - P.grid.tau s.castSucc) *
            Real.exp ((L s : ℝ) * (P.grid.tau s.succ - P.grid.tau s.castSucc)) *
            ‖M_exact - M_hat‖ +
          (valueErrorStateSlope L P.grid.tau L_run L_term m *
            (Real.exp ((L s : ℝ) * (P.grid.tau s.succ - P.grid.tau s.castSucc)) *
              ‖M_exact - M_hat‖) +
            valueErrorEpsCoeff L P.grid.tau L_run L_term m * ε) :=
          add_le_add hint_diff (hval_diff.trans (add_le_add
            (mul_le_mul_of_nonneg_left hflow_next hslope_m) le_rfl))
      _ = valueErrorStateSlope L P.grid.tau L_run L_term (m + 1) * ‖M_exact - M_hat‖ +
            valueErrorEpsCoeff L P.grid.tau L_run L_term m * ε := by
          rw [hslope_succ]; ring
      _ ≤ valueErrorStateSlope L P.grid.tau L_run L_term (m + 1) * (‖M_exact - M_clust‖ + ε) +
            valueErrorEpsCoeff L P.grid.tau L_run L_term m * ε :=
          add_le_add (mul_le_mul_of_nonneg_left htri
            (valueErrorStateSlope_nonneg L P.grid.mono L_run L_term (m + 1))) le_rfl
      _ = valueErrorStateSlope L P.grid.tau L_run L_term (m + 1) * ‖M_exact - M_clust‖ +
            valueErrorEpsCoeff L P.grid.tau L_run L_term (m + 1) * ε := by
          rw [heps_succ]; ring

/-- **Value-function suboptimality bound**: for $0 \le \varepsilon$, the clustered Bellman value
at epoch $0$ approximates the exact optimal Bellman value within $\mathcal{O}(\varepsilon)$:
$|V_0(M_0) - \widehat{V}_0(M_0)| \le \beta_S \varepsilon$. -/
theorem clusteredBellmanValue_suboptimality_bound {r d S : ℕ}
    (P : PricingProgram r d S) {L : Fin S → ℝ≥0}
    (hf : ∀ s : Fin S, ∀ a ∈ P.actionSet s, LipschitzWith (L s) (P.field s a))
    (hne : ∀ s : Fin S, (P.actionSet s).Nonempty)
    (hrc : Continuous (Function.uncurry P.runningCost))
    {L_run L_term : ℝ≥0}
    (hrc_lip : ∀ t : ℝ, LipschitzWith L_run (P.runningCost t))
    (hterm_lip : LipschitzWith L_term P.terminalCost)
    {ε : ℝ} (hε : 0 ≤ ε) (M₀ : StateVec r) :
    |bellmanValue P hf hne 0 M₀ - clusteredBellmanValue P hf hne ε M₀ 0 M₀| ≤
      valueErrorEpsCoeff L P.grid.tau L_run L_term S * ε := by
  have hM0 : M₀ ∈ clusteredReachableStates P hf ε M₀
      ⟨S - S, Nat.lt_succ_of_le (Nat.sub_le S S)⟩ := by
    simp only [Nat.sub_self]
    change M₀ ∈ clusteredReachableStates P hf ε M₀ 0
    rw [clusteredReachableStates_zero]
    exact List.mem_singleton_self M₀
  have hbound := abs_bellmanValueAux_sub_clusteredBellmanValueAux_le P hf hne hrc hrc_lip
    hterm_lip hε M₀ S le_rfl M₀ M₀ hM0
  simp only [sub_self, norm_zero, mul_zero, zero_add] at hbound
  exact hbound

/-- At $\varepsilon = 0$, `clusteredBellmanValue` recovers the exact optimal Bellman value
`bellmanValue P hf hne 0 M₀`. -/
theorem clusteredBellmanValue_zero_eps {r d S : ℕ}
    (P : PricingProgram r d S) {L : Fin S → ℝ≥0}
    (hf : ∀ s : Fin S, ∀ a ∈ P.actionSet s, LipschitzWith (L s) (P.field s a))
    (hne : ∀ s : Fin S, (P.actionSet s).Nonempty)
    (hrc : Continuous (Function.uncurry P.runningCost))
    {L_run L_term : ℝ≥0}
    (hrc_lip : ∀ t : ℝ, LipschitzWith L_run (P.runningCost t))
    (hterm_lip : LipschitzWith L_term P.terminalCost)
    (M₀ : StateVec r) :
    clusteredBellmanValue P hf hne 0 M₀ 0 M₀ = bellmanValue P hf hne 0 M₀ := by
  have hb := clusteredBellmanValue_suboptimality_bound P hf hne hrc hrc_lip hterm_lip le_rfl M₀
  rw [mul_zero, abs_nonpos_iff, sub_eq_zero] at hb
  exact hb.symm

private lemma tendsto_zero_of_nonneg_bound {f : ℝ → ℝ} {L_val B : ℝ} (hB : 0 ≤ B)
    (h : ∀ ε : ℝ, 0 ≤ ε → |f ε - L_val| ≤ B * ε) :
    Tendsto f (𝓝[≥] 0) (𝓝 L_val) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro δ hδ
  refine ⟨δ / (B + 1), div_pos hδ (by linarith), fun {ε} hε_mem hε_dist ↦ ?_⟩
  have hε : 0 ≤ ε := hε_mem
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hε] at hε_dist
  rw [Real.dist_eq]
  calc |f ε - L_val| ≤ B * ε := h ε hε
    _ ≤ (B + 1) * ε := mul_le_mul_of_nonneg_right (by linarith) hε
    _ < (B + 1) * (δ / (B + 1)) := mul_lt_mul_of_pos_left hε_dist (by linarith)
    _ = δ := mul_div_cancel₀ δ (by linarith)

/-- **Convergence of clustered Bellman value as $\varepsilon \to 0^+$**:
`clusteredBellmanValue P hf hne ε M₀ 0 M₀` converges to `bellmanValue P hf hne 0 M₀` as
$\varepsilon \to 0$ from above. -/
theorem tendsto_clusteredBellmanValue_zero {r d S : ℕ}
    (P : PricingProgram r d S) {L : Fin S → ℝ≥0}
    (hf : ∀ s : Fin S, ∀ a ∈ P.actionSet s, LipschitzWith (L s) (P.field s a))
    (hne : ∀ s : Fin S, (P.actionSet s).Nonempty)
    (hrc : Continuous (Function.uncurry P.runningCost))
    {L_run L_term : ℝ≥0}
    (hrc_lip : ∀ t : ℝ, LipschitzWith L_run (P.runningCost t))
    (hterm_lip : LipschitzWith L_term P.terminalCost)
    (M₀ : StateVec r) :
    Tendsto (fun ε : ℝ ↦ clusteredBellmanValue P hf hne ε M₀ 0 M₀)
      (𝓝[≥] 0) (𝓝 (bellmanValue P hf hne 0 M₀)) :=
  tendsto_zero_of_nonneg_bound (valueErrorEpsCoeff_nonneg L P.grid.mono L_run L_term S)
    fun ε hε ↦ by
      rw [abs_sub_comm]
      exact clusteredBellmanValue_suboptimality_bound P hf hne hrc hrc_lip hterm_lip hε M₀

/-- Existence of an action attaining `clusteredBellmanValue` at epoch $s$ and state
$M_{\mathrm{curr}}$. -/
theorem exists_clusteredBellmanPolicy_spec {r d S : ℕ}
    (P : PricingProgram r d S) {L : Fin S → ℝ≥0}
    (hf : ∀ s : Fin S, ∀ a ∈ P.actionSet s, LipschitzWith (L s) (P.field s a))
    (hne : ∀ s : Fin S, (P.actionSet s).Nonempty) (ε : ℝ) (M₀ : StateVec r)
    (s : Fin S) (M_curr : StateVec r) :
    ∃ a : {a // a ∈ P.actionSet s},
      bellmanStepValue P hf s (clusteredBellmanValue P hf hne ε M₀ s.succ)
        (nearestCentroid
          (clusterStateList ε
            ((clusteredReachableStates P hf ε M₀ s.castSucc).map fun M ↦ (M, (0 : ℝ))))
          M_curr) a =
      clusteredBellmanValue P hf hne ε M₀ s.castSucc M_curr := by
  obtain ⟨a, _, ha⟩ := Finset.exists_mem_eq_inf' (Finset.attach_nonempty_iff.mpr (hne s))
    (bellmanStepValue P hf s (clusteredBellmanValue P hf hne ε M₀ s.succ)
      (nearestCentroid
        (clusterStateList ε
          ((clusteredReachableStates P hf ε M₀ s.castSucc).map fun M ↦ (M, (0 : ℝ))))
        M_curr))
  exact ⟨a, (clusteredBellmanValue_castSucc P hf hne ε M₀ s M_curr ▸ ha).symm⟩

/-- Greedy feedback policy induced by `clusteredBellmanValue` at epoch $s$ and state
$M_{\mathrm{curr}}$. -/
noncomputable def clusteredBellmanPolicy {r d S : ℕ}
    (P : PricingProgram r d S) {L : Fin S → ℝ≥0}
    (hf : ∀ s : Fin S, ∀ a ∈ P.actionSet s, LipschitzWith (L s) (P.field s a))
    (hne : ∀ s : Fin S, (P.actionSet s).Nonempty) (ε : ℝ) (M₀ : StateVec r)
    (s : Fin S) (M_curr : StateVec r) : {a // a ∈ P.actionSet s} :=
  Classical.choose (exists_clusteredBellmanPolicy_spec P hf hne ε M₀ s M_curr)

/-- Evaluating `bellmanStepValue` at `clusteredBellmanPolicy` attains `clusteredBellmanValue`. -/
@[grind =]
theorem bellmanStepValue_clusteredBellmanPolicy {r d S : ℕ}
    (P : PricingProgram r d S) {L : Fin S → ℝ≥0}
    (hf : ∀ s : Fin S, ∀ a ∈ P.actionSet s, LipschitzWith (L s) (P.field s a))
    (hne : ∀ s : Fin S, (P.actionSet s).Nonempty) (ε : ℝ) (M₀ : StateVec r)
    (s : Fin S) (M_curr : StateVec r) :
    bellmanStepValue P hf s (clusteredBellmanValue P hf hne ε M₀ s.succ)
        (nearestCentroid
          (clusterStateList ε
            ((clusteredReachableStates P hf ε M₀ s.castSucc).map fun M ↦ (M, (0 : ℝ))))
          M_curr)
        (clusteredBellmanPolicy P hf hne ε M₀ s M_curr) =
      clusteredBellmanValue P hf hne ε M₀ s.castSucc M_curr :=
  Classical.choose_spec (exists_clusteredBellmanPolicy_spec P hf hne ε M₀ s M_curr)

/-- Joint forward rollout tracking `(M_true, M_clust)` under `clusteredBellmanPolicy`. -/
noncomputable def clusteredRolloutPairAux {r d S : ℕ}
    (P : PricingProgram r d S) {L : Fin S → ℝ≥0}
    (hf : ∀ s : Fin S, ∀ a ∈ P.actionSet s, LipschitzWith (L s) (P.field s a))
    (hne : ∀ s : Fin S, (P.actionSet s).Nonempty) (ε : ℝ) (M₀ : StateVec r) :
    ℕ → StateVec r × StateVec r
  | 0 => (M₀, M₀)
  | k + 1 =>
    if hk : k < S then
      let s : Fin S := ⟨k, hk⟩
      let pair := clusteredRolloutPairAux P hf hne ε M₀ k
      let clusters := clusterStateList ε
        ((clusteredReachableStates P hf ε M₀ s.castSucc).map fun M ↦ (M, (0 : ℝ)))
      let M_hat := nearestCentroid clusters pair.2
      let a := clusteredBellmanPolicy P hf hne ε M₀ s M_hat
      let dt := P.grid.tau s.succ - P.grid.tau s.castSucc
      (TauCeti.flowOfLipschitz (P.field s a.1) (hf s a.1 a.2) dt pair.1,
       TauCeti.flowOfLipschitz (P.field s a.1) (hf s a.1 a.2) dt M_hat)
    else
      clusteredRolloutPairAux P hf hne ε M₀ k

/-- Discrete action sequence produced by rolling out `clusteredBellmanPolicy` from $M_0$. -/
noncomputable def clusteredBellmanRollout {r d S : ℕ}
    (P : PricingProgram r d S) {L : Fin S → ℝ≥0}
    (hf : ∀ s : Fin S, ∀ a ∈ P.actionSet s, LipschitzWith (L s) (P.field s a))
    (hne : ∀ s : Fin S, (P.actionSet s).Nonempty) (ε : ℝ) (M₀ : StateVec r)
    (s : Fin S) : {a // a ∈ P.actionSet s} :=
  let M_clust := (clusteredRolloutPairAux P hf hne ε M₀ s.val).2
  let clusters := clusterStateList ε
    ((clusteredReachableStates P hf ε M₀ s.castSucc).map fun M ↦ (M, (0 : ℝ)))
  clusteredBellmanPolicy P hf hne ε M₀ s (nearestCentroid clusters M_clust)

private lemma clusteredRolloutPairAux_snd_mem_and_dist {r d S : ℕ}
    (P : PricingProgram r d S) {L : Fin S → ℝ≥0}
    (hf : ∀ s : Fin S, ∀ a ∈ P.actionSet s, LipschitzWith (L s) (P.field s a))
    (hne : ∀ s : Fin S, (P.actionSet s).Nonempty)
    {ε : ℝ} (hε : 0 ≤ ε) (M₀ : StateVec r) :
    ∀ k : ℕ, ∀ hk : k ≤ S,
      (clusteredRolloutPairAux P hf hne ε M₀ k).2 ∈
        clusteredReachableStates P hf ε M₀ ⟨k, Nat.lt_succ_of_le hk⟩ ∧
      ‖(clusteredRolloutPairAux P hf hne ε M₀ k).1 -
        (clusteredRolloutPairAux P hf hne ε M₀ k).2‖ ≤
        clusteredStateErrorBound L P.grid.tau ε k
  | 0, _ => by
    refine ⟨?_, by rw [clusteredRolloutPairAux]; simp⟩
    change M₀ ∈ clusteredReachableStates P hf ε M₀ 0
    rw [clusteredReachableStates_zero]
    exact List.mem_singleton_self M₀
  | m + 1, hm => by
    let s : Fin S := ⟨m, hm⟩
    have hm_le : m ≤ S := Nat.le_of_succ_le hm
    obtain ⟨ih_mem, ih_dist⟩ :=
      clusteredRolloutPairAux_snd_mem_and_dist P hf hne hε M₀ m hm_le
    change (clusteredRolloutPairAux P hf hne ε M₀ m).2 ∈
      clusteredReachableStates P hf ε M₀ s.castSucc at ih_mem
    let clusters := clusterStateList ε
      ((clusteredReachableStates P hf ε M₀ s.castSucc).map fun M ↦ (M, (0 : ℝ)))
    let pair := clusteredRolloutPairAux P hf hne ε M₀ m
    let M_hat := nearestCentroid clusters pair.2
    let a := clusteredBellmanPolicy P hf hne ε M₀ s M_hat
    obtain ⟨c_near, hc_near, hc_near_dist⟩ := exists_cluster_dist_centroid_le hε
      ((clusteredReachableStates P hf ε M₀ s.castSucc).map fun M ↦ (M, (0 : ℝ)))
      (List.mem_map.mpr ⟨pair.2, ih_mem, rfl⟩)
    have hclusters_ne : clusters ≠ [] := fun heq ↦ by
      dsimp [clusters] at heq; rw [heq] at hc_near; cases hc_near
    obtain ⟨c_rep, hc_rep_mem, hc_rep_eq⟩ := exists_mem_eq_nearestCentroid hclusters_ne pair.2
    have hhat_dist : ‖pair.2 - M_hat‖ ≤ ε :=
      dist_nearestCentroid_le ⟨c_near, hc_near, hc_near_dist⟩
    have htri : ‖pair.1 - M_hat‖ ≤ clusteredStateErrorBound L P.grid.tau ε m + ε := by
      rw [← sub_add_sub_cancel pair.1 pair.2 M_hat]
      exact (norm_add_le _ _).trans (add_le_add ih_dist hhat_dist)
    have hm_lt : m < S := hm
    have hstep : clusteredRolloutPairAux P hf hne ε M₀ (m + 1) =
        (TauCeti.flowOfLipschitz (P.field s a.1) (hf s a.1 a.2)
          (P.grid.tau s.succ - P.grid.tau s.castSucc) pair.1,
         TauCeti.flowOfLipschitz (P.field s a.1) (hf s a.1 a.2)
          (P.grid.tau s.succ - P.grid.tau s.castSucc) M_hat) := by
      rw [clusteredRolloutPairAux, dite_true_eq hm_lt]
    change (clusteredRolloutPairAux P hf hne ε M₀ (m + 1)).2 ∈
        clusteredReachableStates P hf ε M₀ s.succ ∧
      ‖(clusteredRolloutPairAux P hf hne ε M₀ (m + 1)).1 -
        (clusteredRolloutPairAux P hf hne ε M₀ (m + 1)).2‖ ≤
        clusteredStateErrorBound L P.grid.tau ε (s.val + 1)
    rw [hstep]
    refine ⟨?_, ?_⟩
    · rw [mem_clusteredReachableStates_succ]
      exact ⟨c_rep, hc_rep_mem, a, by rw [hc_rep_eq]⟩
    · rw [clusteredStateErrorBound_succ]
      exact (flowOfLipschitz_dist_le (hf s a.1 a.2) (P.grid.step_nonneg s) pair.1 M_hat).trans
        (mul_le_mul_of_nonneg_left htri (Real.exp_pos _).le)

/-- Explicit $\mathcal{O}(\varepsilon)$ rollout policy suboptimality constant
$C_{\mathrm{pol}}(P, L, L_{\mathrm{run}}, L_{\mathrm{term}})$. -/
noncomputable def policySuboptimalityConst {r d S : ℕ} (P : PricingProgram r d S)
    (L : Fin S → ℝ≥0) (L_run L_term : ℝ≥0) : ℝ :=
  valueErrorEpsCoeff L P.grid.tau L_run L_term S +
    (L_term : ℝ) * clusteredStateErrorBound L P.grid.tau 1 S +
    ∑ s : Fin S, (L_run : ℝ) * (P.grid.tau s.succ - P.grid.tau s.castSucc) *
      Real.exp ((L s : ℝ) * (P.grid.tau s.succ - P.grid.tau s.castSucc)) *
      (clusteredStateErrorBound L P.grid.tau 1 s.val + 1)

/-- Nonnegativity of `policySuboptimalityConst`. -/
theorem policySuboptimalityConst_nonneg {r d S : ℕ} (P : PricingProgram r d S)
    (L : Fin S → ℝ≥0) (L_run L_term : ℝ≥0) :
    0 ≤ policySuboptimalityConst P L L_run L_term := by
  refine add_nonneg (add_nonneg (valueErrorEpsCoeff_nonneg L P.grid.mono L_run L_term S)
    (mul_nonneg L_term.coe_nonneg (clusteredStateErrorBound_nonneg L P.grid.tau zero_le_one S))) ?_
  refine Finset.sum_nonneg fun s _ ↦ ?_
  exact mul_nonneg (mul_nonneg (mul_nonneg L_run.coe_nonneg (P.grid.step_nonneg s))
    (Real.exp_pos _).le)
    (add_nonneg (clusteredStateErrorBound_nonneg L P.grid.tau zero_le_one s.val) zero_le_one)

private noncomputable def rolloutTailObj {r d S : ℕ} (P : PricingProgram r d S)
    {L : Fin S → ℝ≥0}
    (hf : ∀ s : Fin S, ∀ a ∈ P.actionSet s, LipschitzWith (L s) (P.field s a))
    (M_curr : StateVec r) (x : ∀ s : Fin S, {a // a ∈ P.actionSet s}) :
    ∀ k : ℕ, k ≤ S → ℝ
  | 0, _ => P.terminalCost M_curr + P.dualShift
  | k + 1, hk =>
    let s : Fin S := ⟨S - (k + 1), Nat.sub_lt_of_pos_le (Nat.succ_pos k) hk⟩
    bellmanStepValue P hf s
      (fun M_next ↦ rolloutTailObj P hf M_next x k (Nat.le_of_succ_le hk)) M_curr (x s)

private lemma rolloutTailObj_eq_pricingPlanObjective {r d S : ℕ} (P : PricingProgram r d S)
    {L : Fin S → ℝ≥0}
    (hf : ∀ s : Fin S, ∀ a ∈ P.actionSet s, LipschitzWith (L s) (P.field s a))
    (hrc : Continuous (Function.uncurry P.runningCost))
    (M₀ : StateVec r) (x : ∀ s : Fin S, {a // a ∈ P.actionSet s}) :
    rolloutTailObj P hf M₀ x S le_rfl = pricingPlanObjective P hf M₀ x := by
  let x' : Fin S → Fin d → ℝ := fun s ↦ (x s).1
  let hfx : ∀ s : Fin S, LipschitzWith (L s) (P.field s (x' s)) :=
    fun s ↦ hf s (x s).1 (x s).2
  let M : ℝ → StateVec r := epochFlowTrajectory P.field hfx P.grid.tau M₀
  have hM_cont : ContinuousOn M (Set.Icc (P.grid.tau 0) (P.grid.tau ⟨S, Nat.lt_succ_self S⟩)) :=
    continuousOn_epochFlowTrajectory P.field hfx P.grid.mono M₀
  have hint_sub : ∀ {a b : ℝ}, P.grid.tau 0 ≤ a → a ≤ b →
      b ≤ P.grid.tau ⟨S, Nat.lt_succ_self S⟩ →
      IntervalIntegrable (fun t ↦ P.runningCost t (M t)) volume a b := fun ha hab hb ↦
    (hrc.comp_continuousOn
      (continuousOn_id.prodMk (hM_cont.mono (Set.Icc_subset_Icc ha hb)))).intervalIntegrable_of_Icc
      hab
  have hrec : ∀ k : ℕ, ∀ hk : k ≤ S,
      rolloutTailObj P hf (M (P.grid.tau ⟨S - k, Nat.lt_succ_of_le (Nat.sub_le S k)⟩)) x k hk =
        (∫ t in P.grid.tau ⟨S - k, Nat.lt_succ_of_le (Nat.sub_le S k)⟩..
            P.grid.tau ⟨S, Nat.lt_succ_self S⟩, P.runningCost t (M t)) +
          P.terminalCost (M (P.grid.tau ⟨S, Nat.lt_succ_self S⟩)) +
          (∑ j ∈ Finset.Ico (S - k) S,
            if hj : j < S then P.actionCost ⟨j, hj⟩ (x ⟨j, hj⟩).1 +
              P.dualWeight ⟨j, hj⟩ (x ⟨j, hj⟩).1 else 0) + P.dualShift := by
    intro k
    induction k with
    | zero =>
      intro _
      simp only [Nat.sub_zero, rolloutTailObj, intervalIntegral.integral_same, Finset.Ico_self,
        Finset.sum_empty, zero_add, add_zero]
    | succ m ih =>
      intro hk
      let s : Fin S := ⟨S - (m + 1), Nat.sub_lt_of_pos_le (Nat.succ_pos m) hk⟩
      have hm : m ≤ S := Nat.le_of_succ_le hk
      have hsub_eq : S - m = (S - (m + 1)) + 1 := by omega
      have hs_cast : (⟨S - (m + 1), Nat.lt_succ_of_le (Nat.sub_le S (m + 1))⟩ : Fin (S + 1)) =
          s.castSucc := rfl
      have hs_succ : (⟨S - m, Nat.lt_succ_of_le (Nat.sub_le S m)⟩ : Fin (S + 1)) = s.succ := by
        ext; exact hsub_eq
      have hM_succ := epochFlowTrajectory_semigroup P.field hfx P.grid.mono M₀ s
      have hint_congr : (∫ t in P.grid.tau s.castSucc..P.grid.tau s.succ,
          P.runningCost t (TauCeti.flowOfLipschitz (P.field s (x' s)) (hfx s)
            (t - P.grid.tau s.castSucc) (M (P.grid.tau s.castSucc)))) =
          ∫ t in P.grid.tau s.castSucc..P.grid.tau s.succ, P.runningCost t (M t) := by
        refine intervalIntegral.integral_congr fun t ht ↦ ?_
        rw [Set.uIcc_of_le (P.grid.tau_le_tau (Fin.castSucc_le_succ s))] at ht
        have hMt := epochFlowTrajectory_eq_flow_of_mem_Icc P.field hfx P.grid.mono M₀ s ht
        rw [← epochFlowTrajectory_at_grid P.field hfx P.grid.mono M₀ s.castSucc] at hMt
        dsimp only [M]; rw [← hMt]
      have hs_le_S : s.succ ≤ ⟨S, Nat.lt_succ_self S⟩ :=
        Fin.mk_le_mk.mpr (Nat.le_of_lt_succ s.succ.isLt)
      have hIcc_step := intervalIntegral.integral_add_adjacent_intervals
        (hint_sub (P.grid.tau_le_tau (Fin.zero_le s.castSucc))
          (P.grid.tau_le_tau (Fin.castSucc_le_succ s)) (P.grid.tau_le_tau hs_le_S))
        (hint_sub (P.grid.tau_le_tau (Fin.zero_le s.succ))
          (P.grid.tau_le_tau hs_le_S) le_rfl)
      have hsum_split : (∑ j ∈ Finset.Ico (S - (m + 1)) S,
          if hj : j < S then P.actionCost ⟨j, hj⟩ (x ⟨j, hj⟩).1 +
            P.dualWeight ⟨j, hj⟩ (x ⟨j, hj⟩).1 else 0) =
          (P.actionCost s (x s).1 + P.dualWeight s (x s).1) +
          (∑ j ∈ Finset.Ico (S - m) S,
            if hj : j < S then P.actionCost ⟨j, hj⟩ (x ⟨j, hj⟩).1 +
              P.dualWeight ⟨j, hj⟩ (x ⟨j, hj⟩).1 else 0) := by
        have hlt_S : S - (m + 1) < S := Nat.sub_lt_of_pos_le (Nat.succ_pos m) hk
        rw [Finset.sum_eq_sum_Ico_succ_bot hlt_S, ← hsub_eq, dite_true_eq hlt_S]
      change bellmanStepValue P hf s
        (fun M_next ↦ rolloutTailObj P hf M_next x m hm) (M (P.grid.tau s.castSucc)) (x s) = _
      rw [bellmanStepValue_apply]
      rw [← hM_succ, hint_congr, ← hs_succ, ih hm, hs_succ, hs_cast, hsum_split]
      linarith [hIcc_step]
  have hS := hrec S le_rfl
  simp only [Nat.sub_self] at hS
  have hM0 : M (P.grid.tau ⟨0, Nat.lt_succ_of_le (Nat.zero_le S)⟩) = M₀ :=
    epochFlowTrajectory_zero P.field hfx P.grid.mono M₀
  have hsum_fin : (∑ j ∈ Finset.Ico 0 S,
      if hj : j < S then P.actionCost ⟨j, hj⟩ (x ⟨j, hj⟩).1 +
        P.dualWeight ⟨j, hj⟩ (x ⟨j, hj⟩).1 else 0) =
      ∑ s : Fin S, (P.actionCost s (x s).1 + P.dualWeight s (x s).1) := by
    rw [Nat.Ico_zero_eq_range, Finset.sum_range]
    exact Finset.sum_congr rfl fun s _ ↦ dite_true_eq s.isLt _ _
  rw [hM0, hsum_fin] at hS
  rw [hS, pricingPlanObjective_def]
  dsimp only [M, x']
  rw [← epochFlowTrajectory_at_grid P.field _ P.grid.mono M₀ ⟨S, Nat.lt_succ_self S⟩]
  rfl

private lemma nearestCentroid_idem {r : ℕ} (clusters : List (StateCluster r))
    (x : StateVec r) :
    nearestCentroid clusters (nearestCentroid clusters x) = nearestCentroid clusters x := by
  cases clusters with
  | nil => rfl
  | cons c cs =>
    change (nearestCluster (nearestCluster x c cs).centroid c cs).centroid =
      (nearestCluster x c cs).centroid
    have hle := dist_nearestCluster_centroid_le (nearestCluster x c cs).centroid c cs
      (nearestCluster_mem x c cs)
    rw [sub_self, norm_zero] at hle
    exact (sub_eq_zero.mp (norm_le_zero_iff.mp hle)).symm

private lemma rolloutTailObj_sub_clusteredBellmanValue_le {r d S : ℕ}
    (P : PricingProgram r d S) {L : Fin S → ℝ≥0}
    (hf : ∀ s : Fin S, ∀ a ∈ P.actionSet s, LipschitzWith (L s) (P.field s a))
    (hne : ∀ s : Fin S, (P.actionSet s).Nonempty)
    (hrc : Continuous (Function.uncurry P.runningCost))
    {L_run L_term : ℝ≥0}
    (hrc_lip : ∀ t : ℝ, LipschitzWith L_run (P.runningCost t))
    (hterm_lip : LipschitzWith L_term P.terminalCost)
    {ε : ℝ} (hε : 0 ≤ ε) (M₀ : StateVec r) :
    ∀ k : ℕ, ∀ hk : k ≤ S,
      let pair := clusteredRolloutPairAux P hf hne ε M₀ (S - k)
      rolloutTailObj P hf pair.1 (clusteredBellmanRollout P hf hne ε M₀) k hk -
        clusteredBellmanValueAux P hf hne ε M₀ k hk pair.2 ≤
        (L_term : ℝ) * clusteredStateErrorBound L P.grid.tau ε S +
          ∑ j ∈ Finset.Ico (S - k) S,
            if hj : j < S then
              let s : Fin S := ⟨j, hj⟩
              (L_run : ℝ) * (P.grid.tau s.succ - P.grid.tau s.castSucc) *
                Real.exp ((L s : ℝ) * (P.grid.tau s.succ - P.grid.tau s.castSucc)) *
                (clusteredStateErrorBound L P.grid.tau ε s.val + ε)
            else 0 := by
  intro k
  induction k with
  | zero =>
    intro _
    simp only [Nat.sub_zero, rolloutTailObj, clusteredBellmanValueAux, Finset.Ico_self,
      Finset.sum_empty, add_zero, add_sub_add_right_eq_sub]
    have hdist := (clusteredRolloutPairAux_snd_mem_and_dist P hf hne hε M₀ S le_rfl).2
    have hterm : P.terminalCost (clusteredRolloutPairAux P hf hne ε M₀ S).1 -
        P.terminalCost (clusteredRolloutPairAux P hf hne ε M₀ S).2 ≤
        (L_term : ℝ) * ‖(clusteredRolloutPairAux P hf hne ε M₀ S).1 -
          (clusteredRolloutPairAux P hf hne ε M₀ S).2‖ :=
      (le_abs_self _).trans (by simpa [dist_eq_norm] using hterm_lip.dist_le_mul _ _)
    exact hterm.trans (mul_le_mul_of_nonneg_left hdist L_term.coe_nonneg)
  | succ m ih =>
    intro hk
    let s : Fin S := ⟨S - (m + 1), Nat.sub_lt_of_pos_le (Nat.succ_pos m) hk⟩
    have hm : m ≤ S := Nat.le_of_succ_le hk
    have hsub_eq : S - m = (S - (m + 1)) + 1 := by omega
    obtain ⟨hmem_s, hdist_s⟩ :=
      clusteredRolloutPairAux_snd_mem_and_dist P hf hne hε M₀ s.val (Nat.le_of_lt s.isLt)
    let pair := clusteredRolloutPairAux P hf hne ε M₀ (S - (m + 1))
    let clusters := clusterStateList ε
      ((clusteredReachableStates P hf ε M₀ s.castSucc).map fun M ↦ (M, (0 : ℝ)))
    let M_hat := nearestCentroid clusters pair.2
    let a := clusteredBellmanPolicy P hf hne ε M₀ s M_hat
    have ha_eq : clusteredBellmanRollout P hf hne ε M₀ s = a := rfl
    have hpair_next : clusteredRolloutPairAux P hf hne ε M₀ (S - m) =
        (TauCeti.flowOfLipschitz (P.field s a.1) (hf s a.1 a.2)
          (P.grid.tau s.succ - P.grid.tau s.castSucc) pair.1,
         TauCeti.flowOfLipschitz (P.field s a.1) (hf s a.1 a.2)
          (P.grid.tau s.succ - P.grid.tau s.castSucc) M_hat) := by
      rw [hsub_eq, clusteredRolloutPairAux, dite_true_eq s.isLt]
    obtain ⟨c_near, hc_near, hc_near_dist⟩ := exists_cluster_dist_centroid_le hε
      ((clusteredReachableStates P hf ε M₀ s.castSucc).map fun M ↦ (M, (0 : ℝ)))
      (List.mem_map.mpr ⟨pair.2, hmem_s, rfl⟩)
    have hhat_dist : ‖pair.2 - M_hat‖ ≤ ε :=
      dist_nearestCentroid_le ⟨c_near, hc_near, hc_near_dist⟩
    have htri : ‖pair.1 - M_hat‖ ≤ clusteredStateErrorBound L P.grid.tau ε s.val + ε := by
      rw [← sub_add_sub_cancel pair.1 pair.2 M_hat]
      exact (norm_add_le _ _).trans (add_le_add hdist_s hhat_dist)
    have hint_diff : (∫ t in P.grid.tau s.castSucc..P.grid.tau s.succ,
        P.runningCost t (TauCeti.flowOfLipschitz (P.field s a.1) (hf s a.1 a.2)
          (t - P.grid.tau s.castSucc) pair.1)) -
        (∫ t in P.grid.tau s.castSucc..P.grid.tau s.succ,
        P.runningCost t (TauCeti.flowOfLipschitz (P.field s a.1) (hf s a.1 a.2)
          (t - P.grid.tau s.castSucc) M_hat)) ≤
        (L_run : ℝ) * (P.grid.tau s.succ - P.grid.tau s.castSucc) *
          Real.exp ((L s : ℝ) * (P.grid.tau s.succ - P.grid.tau s.castSucc)) *
          (clusteredStateErrorBound L P.grid.tau ε s.val + ε) := by
      have h1 := (le_abs_self _).trans (runningCost_integral_sub_le (hf s a.1 a.2) hrc hrc_lip
        (P.grid.tau_le_tau (Fin.castSucc_le_succ s)) pair.1 M_hat)
      exact h1.trans (mul_le_mul_of_nonneg_left htri
        (mul_nonneg (mul_nonneg L_run.coe_nonneg (P.grid.step_nonneg s)) (Real.exp_pos _).le))
    have hbell_s_succ : ∀ z, clusteredBellmanValueAux P hf hne ε M₀ m hm z =
        clusteredBellmanValue P hf hne ε M₀ s.succ z := by
      intro z; simp only [clusteredBellmanValue]; congr 1
      change m = S - ((S - (m + 1)) + 1); omega
    have hbell_s_curr : clusteredBellmanValueAux P hf hne ε M₀ (m + 1) hk pair.2 =
        clusteredBellmanValue P hf hne ε M₀ s.castSucc pair.2 := by
      simp only [clusteredBellmanValue]; congr 1
      change m + 1 = S - (S - (m + 1)); omega
    have hval_idem : clusteredBellmanValue P hf hne ε M₀ s.castSucc pair.2 =
        clusteredBellmanValue P hf hne ε M₀ s.castSucc M_hat := by
      rw [clusteredBellmanValue_castSucc, clusteredBellmanValue_castSucc]
      change (P.actionSet s).attach.inf' _
          (bellmanStepValue P hf s (clusteredBellmanValue P hf hne ε M₀ s.succ)
            (nearestCentroid clusters pair.2)) =
        (P.actionSet s).attach.inf' _
          (bellmanStepValue P hf s (clusteredBellmanValue P hf hne ε M₀ s.succ)
            (nearestCentroid clusters (nearestCentroid clusters pair.2)))
      rw [nearestCentroid_idem]
    have hclust_step : clusteredBellmanValueAux P hf hne ε M₀ (m + 1) hk pair.2 =
        bellmanStepValue P hf s (clusteredBellmanValueAux P hf hne ε M₀ m hm) M_hat a := by
      rw [hbell_s_curr, hval_idem, ← bellmanStepValue_clusteredBellmanPolicy P hf hne ε M₀ s M_hat]
      dsimp only [clusters, M_hat]
      simp only [bellmanStepValue_apply, nearestCentroid_idem, hbell_s_succ]
      rfl
    have hsum_split : (∑ j ∈ Finset.Ico (S - (m + 1)) S,
        if hj : j < S then
          let u : Fin S := ⟨j, hj⟩
          (L_run : ℝ) * (P.grid.tau u.succ - P.grid.tau u.castSucc) *
            Real.exp ((L u : ℝ) * (P.grid.tau u.succ - P.grid.tau u.castSucc)) *
            (clusteredStateErrorBound L P.grid.tau ε u.val + ε)
        else 0) =
        (L_run : ℝ) * (P.grid.tau s.succ - P.grid.tau s.castSucc) *
          Real.exp ((L s : ℝ) * (P.grid.tau s.succ - P.grid.tau s.castSucc)) *
          (clusteredStateErrorBound L P.grid.tau ε s.val + ε) +
        (∑ j ∈ Finset.Ico (S - m) S,
          if hj : j < S then
            let u : Fin S := ⟨j, hj⟩
            (L_run : ℝ) * (P.grid.tau u.succ - P.grid.tau u.castSucc) *
              Real.exp ((L u : ℝ) * (P.grid.tau u.succ - P.grid.tau u.castSucc)) *
              (clusteredStateErrorBound L P.grid.tau ε u.val + ε)
          else 0) := by
      have hlt_S : S - (m + 1) < S := Nat.sub_lt_of_pos_le (Nat.succ_pos m) hk
      rw [Finset.sum_eq_sum_Ico_succ_bot hlt_S, ← hsub_eq, dite_true_eq hlt_S]
    change bellmanStepValue P hf s
        (fun M_next ↦ rolloutTailObj P hf M_next (clusteredBellmanRollout P hf hne ε M₀) m hm)
        pair.1 (clusteredBellmanRollout P hf hne ε M₀ s) -
      clusteredBellmanValueAux P hf hne ε M₀ (m + 1) hk pair.2 ≤ _
    rw [ha_eq, hclust_step, bellmanStepValue_apply, bellmanStepValue_apply]
    have hih := ih hm
    rw [hpair_next] at hih
    dsimp only at hih
    rw [hsum_split]
    linarith [hint_diff, hih]

/-- **Rollout policy suboptimality bound**: for $0 \le \varepsilon$, rolling out
`clusteredBellmanPolicy` yields a true pricing plan objective within $\mathcal{O}(\varepsilon)$
of the exact global optimum `bellmanValue P hf hne 0 M₀`. -/
theorem clusteredBellmanRollout_suboptimality_bound {r d S : ℕ}
    (P : PricingProgram r d S) {L : Fin S → ℝ≥0}
    (hf : ∀ s : Fin S, ∀ a ∈ P.actionSet s, LipschitzWith (L s) (P.field s a))
    (hne : ∀ s : Fin S, (P.actionSet s).Nonempty)
    (hrc : Continuous (Function.uncurry P.runningCost))
    {L_run L_term : ℝ≥0}
    (hrc_lip : ∀ t : ℝ, LipschitzWith L_run (P.runningCost t))
    (hterm_lip : LipschitzWith L_term P.terminalCost)
    {ε : ℝ} (hε : 0 ≤ ε) (M₀ : StateVec r) :
    bellmanValue P hf hne 0 M₀ ≤
      pricingPlanObjective P hf M₀ (clusteredBellmanRollout P hf hne ε M₀) ∧
    pricingPlanObjective P hf M₀ (clusteredBellmanRollout P hf hne ε M₀) -
      bellmanValue P hf hne 0 M₀ ≤
      policySuboptimalityConst P L L_run L_term * ε := by
  refine ⟨bellmanValue_zero_le P hf hne hrc M₀ _, ?_⟩
  rw [← rolloutTailObj_eq_pricingPlanObjective P hf hrc M₀]
  have h1 := rolloutTailObj_sub_clusteredBellmanValue_le P hf hne hrc hrc_lip hterm_lip hε M₀
    S le_rfl
  simp only [Nat.sub_self, clusteredRolloutPairAux] at h1
  have h2 := clusteredBellmanValue_suboptimality_bound P hf hne hrc hrc_lip hterm_lip hε M₀
  rw [abs_sub_comm] at h2
  have h2' := (le_abs_self _).trans h2
  have hsum_eps : (∑ j ∈ Finset.Ico 0 S,
      if hj : j < S then
        let s : Fin S := ⟨j, hj⟩
        (L_run : ℝ) * (P.grid.tau s.succ - P.grid.tau s.castSucc) *
          Real.exp ((L s : ℝ) * (P.grid.tau s.succ - P.grid.tau s.castSucc)) *
          (clusteredStateErrorBound L P.grid.tau ε s.val + ε)
      else 0) =
      (∑ s : Fin S, (L_run : ℝ) * (P.grid.tau s.succ - P.grid.tau s.castSucc) *
        Real.exp ((L s : ℝ) * (P.grid.tau s.succ - P.grid.tau s.castSucc)) *
        (clusteredStateErrorBound L P.grid.tau 1 s.val + 1)) * ε := by
    rw [Nat.Ico_zero_eq_range, Finset.sum_range, Finset.sum_mul]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [dite_true_eq s.isLt]
    dsimp only
    rw [clusteredStateErrorBound_eq_mul L P.grid.tau ε s.val]; ring
  change rolloutTailObj P hf M₀ (clusteredBellmanRollout P hf hne ε M₀) S le_rfl -
    clusteredBellmanValue P hf hne ε M₀ 0 M₀ ≤ _ at h1
  rw [hsum_eps, clusteredStateErrorBound_eq_mul L P.grid.tau ε S] at h1
  rw [policySuboptimalityConst]
  linarith [h1, h2']

/-- **Convergence of clustered rollout objective as $\varepsilon \to 0^+$**: the true objective of
`clusteredBellmanRollout` converges to `bellmanValue P hf hne 0 M₀` as $\varepsilon \to 0$ from
above. -/
theorem tendsto_pricingPlanObjective_clusteredBellmanRollout {r d S : ℕ}
    (P : PricingProgram r d S) {L : Fin S → ℝ≥0}
    (hf : ∀ s : Fin S, ∀ a ∈ P.actionSet s, LipschitzWith (L s) (P.field s a))
    (hne : ∀ s : Fin S, (P.actionSet s).Nonempty)
    (hrc : Continuous (Function.uncurry P.runningCost))
    {L_run L_term : ℝ≥0}
    (hrc_lip : ∀ t : ℝ, LipschitzWith L_run (P.runningCost t))
    (hterm_lip : LipschitzWith L_term P.terminalCost) (M₀ : StateVec r) :
    Tendsto (fun ε : ℝ ↦ pricingPlanObjective P hf M₀ (clusteredBellmanRollout P hf hne ε M₀))
      (𝓝[≥] 0) (𝓝 (bellmanValue P hf hne 0 M₀)) :=
  tendsto_zero_of_nonneg_bound (policySuboptimalityConst_nonneg P L L_run L_term) fun ε hε ↦ by
    obtain ⟨hle, hsub⟩ := clusteredBellmanRollout_suboptimality_bound P hf hne hrc hrc_lip
      hterm_lip hε M₀
    rwa [abs_of_nonneg (sub_nonneg.mpr hle)]

end PaperLib.StateClusteringDP
