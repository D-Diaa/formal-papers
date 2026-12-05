module

public import PaperLib.Optimization.StochasticProgramming.ScenarioGrouping
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.Positivity

/-!
# Chronological Interval Partitions, Sliding-Window Clustering, and TSA Bounds

Reusable optimization infrastructure over `ℝ` for Time-Series Aggregation (TSA) in multi-period
and stochastic operational planning models:

1. **Chronological interval partitions (`PaperLib.Optimization.IsChronoCluster`,
   `PaperLib.Optimization.IsChronoPartition`)**: contiguous interval clusters in `Fin K` and
   strictly chronologically ordered partitions `Fin R → Finset (Fin K)`, bridging directly to
   `Optimization.IsScenarioPartition` from
   `PaperLib.Optimization.StochasticProgramming.ScenarioGrouping`. Includes `clusterMin` and
   `clusterMax` endpoint characterizations, `Finset.Icc` equality, cluster cardinality identities,
   sum decompositions, strict monotonicity of cluster bounds, adjacent boundary identity
   `(clusterMax h ⟨r, _⟩).val + 1 = (clusterMin h ⟨r + 1, hr⟩).val`, canonical singleton and
   trivial chronological partitions, and bridge to `Optimization.consecBlock`.
2. **Cluster centroids, radius bounds, and sliding-window clustering
   (`PaperLib.Optimization.clusterCentroid`, `PaperLib.Optimization.SatisfiesClusterRadius`,
   `PaperLib.Optimization.IsSlidingWindowPartition`)**: centroids in `EuclideanSpace ℝ (Fin d)`
   bridged to `TauCeti.finiteMean`, `Finset.centerMass`, `convexHull`, and
   `Optimization.incrementalCentroid`; radius monotonicity and diameter bounds; greedy
   sliding-window partitioning; and unconditional existence
   (`PaperLib.Optimization.exists_isSlidingWindowPartition`) for any `a` and `ζ ≥ 0`.
3. **Basic cluster aggregation inequalities**:
   - **Cluster-extrema linear bounds** (`PaperLib.Optimization.sum_mul_le_sup'_mul_sum`,
     `PaperLib.Optimization.neg_sup'_mul_sum_le_sum_neg_mul`,
     `PaperLib.Optimization.inf'_mul_sum_le_sum_mul`) under nonnegativity `0 ≤ e k`, paired with
     counterexamples for negative `e k` and for replacing cluster maxima with cluster means.
   - **Single-cluster arithmetic-progression ramping bounds**
     (`PaperLib.Optimization.clusterMean_le_clusterMin_add_ramp`,
     `PaperLib.Optimization.clusterMean_le_clusterMax_add_ramp`) bounding the cluster mean in terms
     of cluster endpoints and half-width ramp slack `Rramp * (|S| - 1) / 2`.

## Main declarations

- **Chronological clusters & partitions**: `IsChronoCluster`, `IsChronoCluster.eq_Icc`,
  `IsChronoCluster.mem_iff_le`, `IsChronoCluster.card_eq`, `isChronoCluster_Icc`,
  `isChronoCluster_singleton`, `isChronoCluster_univ`, `IsChronoPartition`,
  `IsChronoPartition.isScenarioPartition`, `clusterMin`, `clusterMax`,
  `IsChronoPartition.cluster_eq_Icc`, `IsChronoPartition.mem_iff_Icc`,
  `IsChronoPartition.card_cluster_eq`, `IsChronoPartition.sum_card_eq`,
  `IsChronoPartition.card_le_len`, `IsChronoPartition.sum_cluster_sum_eq`,
  `IsChronoPartition.clusterMin_strictMono`, `IsChronoPartition.clusterMax_strictMono`,
  `IsChronoPartition.clusterMin_zero`, `IsChronoPartition.clusterMax_last`,
  `IsChronoPartition.clusterMax_succ_eq_clusterMin`, `chronoSingletonPartition`,
  `chronoTrivialPartition`, `isChronoPartition_consecBlock`.
- **Centroids, radius & sliding-window partitions**: `clusterCentroid`,
  `clusterCentroid_eq_centerMass`, `clusterCentroid_eq_finiteMean`,
  `clusterCentroid_mem_convexHull`, `incrementalCentroid_clusterCentroid`,
  `SatisfiesClusterRadius`, `satisfiesClusterRadius_of_pairwise_dist`,
  `dist_le_two_mul_of_satisfiesClusterRadius`, `satisfiesClusterRadius_pair_iff`,
  `IsSlidingWindowPartition`, `IsSlidingWindowPartition.greedy_next`,
  `IsSlidingWindowPartition.greedy_succ_val`, `exists_isSlidingWindowPartition`.
- **Cluster aggregation inequalities & sharpness**: `sum_mul_le_sup'_mul_sum`,
  `neg_sup'_mul_sum_le_sum_neg_mul`, `inf'_mul_sum_le_sum_mul`,
  `exists_neg_sup'_mul_sum_gt_sum_neg_mul_of_neg`, `exists_neg_mean_mul_sum_gt_sum_neg_mul`,
  `clusterMean`, `clusterMean_mul_card`, `clusterMean_le_clusterMin_add_ramp`,
  `clusterMean_le_clusterMax_add_ramp`.
-/

public section

namespace PaperLib.Optimization

/-! ### 1. Chronological interval partitions -/

section ChronoPartitions
section ClusterPredicate

variable {K : ℕ}

/-- A finite subset `s : Finset (Fin K)` is a chronological cluster if it is nonempty and closed
under taking intervals in `Fin K`. -/
def IsChronoCluster (s : Finset (Fin K)) : Prop :=
  s.Nonempty ∧ ∀ a ∈ s, ∀ b ∈ s, ∀ k : Fin K, a ≤ k → k ≤ b → k ∈ s

lemma isChronoCluster_def (s : Finset (Fin K)) :
    IsChronoCluster s =
      (s.Nonempty ∧ ∀ a ∈ s, ∀ b ∈ s, ∀ k : Fin K, a ≤ k → k ≤ b → k ∈ s) := by rfl

@[grind =] lemma isChronoCluster_iff {s : Finset (Fin K)} :
    IsChronoCluster s ↔
      s.Nonempty ∧ ∀ a ∈ s, ∀ b ∈ s, ∀ k : Fin K, a ≤ k → k ≤ b → k ∈ s := Iff.rfl

/-- Every chronological cluster is nonempty. -/
theorem IsChronoCluster.nonempty {s : Finset (Fin K)} (hs : IsChronoCluster s) : s.Nonempty := hs.1

/-- A chronological cluster contains every index between any two of its members. -/
theorem IsChronoCluster.mem_of_between {s : Finset (Fin K)} (hs : IsChronoCluster s)
    {a b k : Fin K} (ha : a ∈ s) (hb : b ∈ s) (hak : a ≤ k) (hkb : k ≤ b) : k ∈ s :=
  hs.2 a ha b hb k hak hkb

/-- Every chronological cluster `s` equals the closed interval `Finset.Icc (min' s) (max' s)`. -/
theorem IsChronoCluster.eq_Icc {s : Finset (Fin K)} (hs : IsChronoCluster s) :
    s = Finset.Icc (s.min' hs.nonempty) (s.max' hs.nonempty) := by
  ext k; rw [Finset.mem_Icc]
  exact ⟨fun hk ↦ ⟨Finset.min'_le s k hk, Finset.le_max' s k hk⟩,
    fun ⟨hmin, hmax⟩ ↦ hs.mem_of_between (Finset.min'_mem s hs.nonempty)
      (Finset.max'_mem s hs.nonempty) hmin hmax⟩

/-- Membership characterization of a chronological cluster via its endpoints. -/
theorem IsChronoCluster.mem_iff_le {s : Finset (Fin K)} (hs : IsChronoCluster s) {k : Fin K} :
    k ∈ s ↔ s.min' hs.nonempty ≤ k ∧ k ≤ s.max' hs.nonempty := by
  conv_lhs => rw [hs.eq_Icc]
  exact Finset.mem_Icc

/-- Cardinality of a chronological cluster in terms of its endpoints. -/
theorem IsChronoCluster.card_eq {s : Finset (Fin K)} (hs : IsChronoCluster s) :
    s.card = (s.max' hs.nonempty).val - (s.min' hs.nonempty).val + 1 := by
  conv_lhs => rw [hs.eq_Icc]
  rw [Fin.card_Icc]
  have hle : (s.min' hs.nonempty).val ≤ (s.max' hs.nonempty).val :=
    Finset.min'_le s _ (Finset.max'_mem s hs.nonempty)
  omega

/-- Every nonempty interval `Finset.Icc a b` in `Fin K` (`a ≤ b`) is a chronological cluster. -/
theorem isChronoCluster_Icc {a b : Fin K} (hab : a ≤ b) : IsChronoCluster (Finset.Icc a b) :=
  ⟨⟨a, Finset.left_mem_Icc.mpr hab⟩, fun _ ha _ hb _ hak hkb ↦
    Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp ha).1.trans hak, hkb.trans (Finset.mem_Icc.mp hb).2⟩⟩

/-- Every singleton `{k}` in `Fin K` is a chronological cluster. -/
theorem isChronoCluster_singleton (k : Fin K) : IsChronoCluster ({k} : Finset (Fin K)) :=
  ⟨Finset.singleton_nonempty k, fun a ha b hb _ ham hmb ↦ by
    rw [Finset.mem_singleton] at ha hb ⊢; subst ha hb; exact le_antisymm hmb ham⟩

/-- When `0 < K`, `Finset.univ : Finset (Fin K)` is a chronological cluster. -/
theorem isChronoCluster_univ (hK : 0 < K) : IsChronoCluster (Finset.univ : Finset (Fin K)) :=
  ⟨⟨⟨0, hK⟩, Finset.mem_univ _⟩, fun _ _ _ _ k _ _ ↦ Finset.mem_univ k⟩
end ClusterPredicate
section PartitionPredicate
variable {K R : ℕ}

/-- A family `cluster : Fin R → Finset (Fin K)` is a chronological interval partition if its
clusters are nonempty, pairwise disjoint, cover `Fin K`, each cluster is a chronological interval,
and later cluster indices strictly follow earlier ones in `Fin K`. -/
def IsChronoPartition (cluster : Fin R → Finset (Fin K)) : Prop :=
  (∀ r : Fin R, (cluster r).Nonempty) ∧
    Pairwise (fun r₁ r₂ ↦ Disjoint (cluster r₁) (cluster r₂)) ∧
    (∀ k : Fin K, ∃ r : Fin R, k ∈ cluster r) ∧
    (∀ r : Fin R, IsChronoCluster (cluster r)) ∧
    (∀ r₁ r₂ : Fin R, r₁ < r₂ → ∀ k₁ ∈ cluster r₁, ∀ k₂ ∈ cluster r₂, k₁ < k₂)

lemma isChronoPartition_def (cluster : Fin R → Finset (Fin K)) :
    IsChronoPartition cluster =
      ((∀ r : Fin R, (cluster r).Nonempty) ∧
        Pairwise (fun r₁ r₂ ↦ Disjoint (cluster r₁) (cluster r₂)) ∧
        (∀ k : Fin K, ∃ r : Fin R, k ∈ cluster r) ∧
        (∀ r : Fin R, IsChronoCluster (cluster r)) ∧
        (∀ r₁ r₂ : Fin R, r₁ < r₂ → ∀ k₁ ∈ cluster r₁, ∀ k₂ ∈ cluster r₂, k₁ < k₂)) := by rfl

@[grind =] lemma isChronoPartition_iff {cluster : Fin R → Finset (Fin K)} :
    IsChronoPartition cluster ↔
      (∀ r : Fin R, (cluster r).Nonempty) ∧
        Pairwise (fun r₁ r₂ ↦ Disjoint (cluster r₁) (cluster r₂)) ∧
        (∀ k : Fin K, ∃ r : Fin R, k ∈ cluster r) ∧
        (∀ r : Fin R, IsChronoCluster (cluster r)) ∧
        (∀ r₁ r₂ : Fin R, r₁ < r₂ → ∀ k₁ ∈ cluster r₁, ∀ k₂ ∈ cluster r₂, k₁ < k₂) := Iff.rfl

private lemma isChronoPartition_of_bounds {cluster : Fin R → Finset (Fin K)}
    (hNe : ∀ r : Fin R, (cluster r).Nonempty)
    (hCov : ∀ k : Fin K, ∃ r : Fin R, k ∈ cluster r)
    (hClu : ∀ r : Fin R, IsChronoCluster (cluster r))
    (hOrd : ∀ r₁ r₂ : Fin R, r₁ < r₂ → ∀ k₁ ∈ cluster r₁, ∀ k₂ ∈ cluster r₂, k₁ < k₂) :
    IsChronoPartition cluster := by
  refine ⟨hNe, fun r₁ r₂ hne ↦ Finset.disjoint_left.mpr fun k hk₁ hk₂ ↦ ?_, hCov, hClu, hOrd⟩
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact (hOrd r₁ r₂ hlt k hk₁ k hk₂).false
  · exact (hOrd r₂ r₁ hlt k hk₂ k hk₁).false

private lemma isChronoPartition_of_Icc {cluster : Fin R → Finset (Fin K)}
    {lo hi : Fin R → Fin K} (hEq : ∀ r, cluster r = Finset.Icc (lo r) (hi r))
    (hle : ∀ r, lo r ≤ hi r) (hCov : ∀ k : Fin K, ∃ r : Fin R, lo r ≤ k ∧ k ≤ hi r)
    (hOrd : ∀ r₁ r₂ : Fin R, r₁ < r₂ → hi r₁ < lo r₂) :
    IsChronoPartition cluster := by
  refine isChronoPartition_of_bounds
    (fun r ↦ hEq r ▸ (isChronoCluster_Icc (hle r)).nonempty)
    (fun k ↦ let ⟨r, hr⟩ := hCov k; ⟨r, hEq r ▸ Finset.mem_Icc.mpr hr⟩)
    (fun r ↦ hEq r ▸ isChronoCluster_Icc (hle r))
    (fun r₁ r₂ hr k₁ hk₁ k₂ hk₂ ↦ ?_)
  rw [hEq] at hk₁ hk₂; rw [Finset.mem_Icc] at hk₁ hk₂
  exact lt_of_le_of_lt hk₁.2 (lt_of_lt_of_le (hOrd r₁ r₂ hr) hk₂.1)

/-- Every cluster in a chronological partition is nonempty. -/
theorem IsChronoPartition.nonempty {cluster : Fin R → Finset (Fin K)}
    (h : IsChronoPartition cluster) (r : Fin R) : (cluster r).Nonempty := h.1 r

/-- Distinct cluster indices in a chronological partition have disjoint clusters. -/
theorem IsChronoPartition.disjoint {cluster : Fin R → Finset (Fin K)}
    (h : IsChronoPartition cluster) {r₁ r₂ : Fin R} (hne : r₁ ≠ r₂) :
    Disjoint (cluster r₁) (cluster r₂) := h.2.1 hne

/-- Every time index `k : Fin K` lies in some cluster of a chronological partition. -/
theorem IsChronoPartition.exists_mem {cluster : Fin R → Finset (Fin K)}
    (h : IsChronoPartition cluster) (k : Fin K) : ∃ r : Fin R, k ∈ cluster r := h.2.2.1 k

/-- Every cluster in a chronological partition is a chronological cluster. -/
theorem IsChronoPartition.isChronoCluster {cluster : Fin R → Finset (Fin K)}
    (h : IsChronoPartition cluster) (r : Fin R) : IsChronoCluster (cluster r) := h.2.2.2.1 r

/-- Time indices in strictly ordered clusters are strictly ordered in `Fin K`. -/
theorem IsChronoPartition.lt_of_lt {cluster : Fin R → Finset (Fin K)}
    (h : IsChronoPartition cluster) {r₁ r₂ : Fin R} (hr : r₁ < r₂)
    {k₁ k₂ : Fin K} (hk₁ : k₁ ∈ cluster r₁) (hk₂ : k₂ ∈ cluster r₂) : k₁ < k₂ :=
  h.2.2.2.2 r₁ r₂ hr k₁ hk₁ k₂ hk₂

/-- Any chronological partition induces an `Optimization.IsScenarioPartition`. -/
theorem IsChronoPartition.isScenarioPartition {cluster : Fin R → Finset (Fin K)}
    (h : IsChronoPartition cluster) : _root_.Optimization.IsScenarioPartition cluster :=
  ⟨h.1, h.2.1, h.2.2.1⟩

/-- The earliest time index in cluster `r` of a chronological partition. -/
def clusterMin {cluster : Fin R → Finset (Fin K)} (h : IsChronoPartition cluster) (r : Fin R) :
    Fin K := (cluster r).min' (h.nonempty r)

lemma clusterMin_def {cluster : Fin R → Finset (Fin K)} (h : IsChronoPartition cluster)
    (r : Fin R) : clusterMin h r = (cluster r).min' (h.nonempty r) := by rfl

@[simp, grind =] lemma clusterMin_apply {cluster : Fin R → Finset (Fin K)}
    (h : IsChronoPartition cluster) (r : Fin R) :
    clusterMin h r = (cluster r).min' (h.nonempty r) := by rfl

/-- The earliest index `clusterMin h r` belongs to `cluster r`. -/
theorem clusterMin_mem {cluster : Fin R → Finset (Fin K)} (h : IsChronoPartition cluster)
    (r : Fin R) : clusterMin h r ∈ cluster r := Finset.min'_mem (cluster r) (h.nonempty r)

/-- Every index in `cluster r` is at least `clusterMin h r`. -/
theorem clusterMin_le {cluster : Fin R → Finset (Fin K)} (h : IsChronoPartition cluster)
    {r : Fin R} {k : Fin K} (hk : k ∈ cluster r) : clusterMin h r ≤ k := Finset.min'_le _ k hk

/-- Any lower bound on `cluster r` is at most `clusterMin h r`. -/
theorem le_clusterMin {cluster : Fin R → Finset (Fin K)} (h : IsChronoPartition cluster)
    {r : Fin R} {k : Fin K} (hk : ∀ x ∈ cluster r, k ≤ x) : k ≤ clusterMin h r :=
  Finset.le_min' _ _ k hk

/-- The latest time index in cluster `r` of a chronological partition. -/
def clusterMax {cluster : Fin R → Finset (Fin K)} (h : IsChronoPartition cluster) (r : Fin R) :
    Fin K := (cluster r).max' (h.nonempty r)

lemma clusterMax_def {cluster : Fin R → Finset (Fin K)} (h : IsChronoPartition cluster)
    (r : Fin R) : clusterMax h r = (cluster r).max' (h.nonempty r) := by rfl

@[simp, grind =] lemma clusterMax_apply {cluster : Fin R → Finset (Fin K)}
    (h : IsChronoPartition cluster) (r : Fin R) :
    clusterMax h r = (cluster r).max' (h.nonempty r) := by rfl

/-- The latest index `clusterMax h r` belongs to `cluster r`. -/
theorem clusterMax_mem {cluster : Fin R → Finset (Fin K)} (h : IsChronoPartition cluster)
    (r : Fin R) : clusterMax h r ∈ cluster r := Finset.max'_mem (cluster r) (h.nonempty r)

/-- Every index in `cluster r` is at most `clusterMax h r`. -/
theorem le_clusterMax {cluster : Fin R → Finset (Fin K)} (h : IsChronoPartition cluster)
    {r : Fin R} {k : Fin K} (hk : k ∈ cluster r) : k ≤ clusterMax h r := Finset.le_max' _ k hk

/-- Any upper bound on `cluster r` is at least `clusterMax h r`. -/
theorem clusterMax_le {cluster : Fin R → Finset (Fin K)} (h : IsChronoPartition cluster)
    {r : Fin R} {k : Fin K} (hk : ∀ x ∈ cluster r, x ≤ k) : clusterMax h r ≤ k :=
  Finset.max'_le _ _ k hk

/-- Within every cluster, `clusterMin h r ≤ clusterMax h r`. -/
theorem IsChronoPartition.clusterMin_le_clusterMax {cluster : Fin R → Finset (Fin K)}
    (h : IsChronoPartition cluster) (r : Fin R) : clusterMin h r ≤ clusterMax h r :=
  clusterMin_le h (clusterMax_mem h r)

/-- Every cluster `cluster r` equals `Finset.Icc (clusterMin h r) (clusterMax h r)`. -/
theorem IsChronoPartition.cluster_eq_Icc {cluster : Fin R → Finset (Fin K)}
    (h : IsChronoPartition cluster) (r : Fin R) :
    cluster r = Finset.Icc (clusterMin h r) (clusterMax h r) := (h.isChronoCluster r).eq_Icc

/-- Membership in `cluster r` is equivalent to `clusterMin h r ≤ k ∧ k ≤ clusterMax h r`. -/
theorem IsChronoPartition.mem_iff_Icc {cluster : Fin R → Finset (Fin K)}
    (h : IsChronoPartition cluster) {r : Fin R} {k : Fin K} :
    k ∈ cluster r ↔ clusterMin h r ≤ k ∧ k ≤ clusterMax h r := (h.isChronoCluster r).mem_iff_le

/-- Every cluster in a chronological partition has positive cardinality. -/
theorem IsChronoPartition.card_cluster_pos {cluster : Fin R → Finset (Fin K)}
    (h : IsChronoPartition cluster) (r : Fin R) : 0 < (cluster r).card := (h.nonempty r).card_pos

/-- Exact cardinality of `cluster r` in terms of `clusterMin` and `clusterMax`. -/
theorem IsChronoPartition.card_cluster_eq {cluster : Fin R → Finset (Fin K)}
    (h : IsChronoPartition cluster) (r : Fin R) :
    (cluster r).card = (clusterMax h r).val - (clusterMin h r).val + 1 :=
  (h.isChronoCluster r).card_eq

/-- Cluster cardinalities sum to `K`. -/
theorem IsChronoPartition.sum_card_eq {cluster : Fin R → Finset (Fin K)}
    (h : IsChronoPartition cluster) : ∑ r : Fin R, (cluster r).card = K := by
  simpa using h.isScenarioPartition.sum_card_eq

/-- A chronological partition of `Fin K` into `R` clusters satisfies `R ≤ K`. -/
theorem IsChronoPartition.card_le_len {cluster : Fin R → Finset (Fin K)}
    (h : IsChronoPartition cluster) : R ≤ K := by simpa using h.isScenarioPartition.card_le

/-- Nested cluster summation equals the total sum over `Fin K`. -/
theorem IsChronoPartition.sum_cluster_sum_eq {M : Type*} [AddCommMonoid M]
    {cluster : Fin R → Finset (Fin K)} (h : IsChronoPartition cluster) (f : Fin K → M) :
    ∑ r : Fin R, ∑ k ∈ cluster r, f k = ∑ k : Fin K, f k :=
  h.isScenarioPartition.sum_eq_sum f

/-- If `r₁ < r₂`, then `clusterMax h r₁ < clusterMin h r₂`. -/
theorem IsChronoPartition.clusterMax_lt_clusterMin {cluster : Fin R → Finset (Fin K)}
    (h : IsChronoPartition cluster) {r₁ r₂ : Fin R} (hr : r₁ < r₂) :
    clusterMax h r₁ < clusterMin h r₂ :=
  h.lt_of_lt hr (clusterMax_mem h r₁) (clusterMin_mem h r₂)

/-- `clusterMin h` is strictly monotone in the cluster index. -/
theorem IsChronoPartition.clusterMin_strictMono {cluster : Fin R → Finset (Fin K)}
    (h : IsChronoPartition cluster) : StrictMono (clusterMin h) := fun _ _ hr ↦
  lt_of_le_of_lt (h.clusterMin_le_clusterMax _) (h.clusterMax_lt_clusterMin hr)

/-- `clusterMax h` is strictly monotone in the cluster index. -/
theorem IsChronoPartition.clusterMax_strictMono {cluster : Fin R → Finset (Fin K)}
    (h : IsChronoPartition cluster) : StrictMono (clusterMax h) := fun _ _ hr ↦
  lt_of_lt_of_le (h.clusterMax_lt_clusterMin hr) (h.clusterMin_le_clusterMax _)

/-- For positive `R`, the first cluster starts at index `0` (`val = 0`). -/
theorem IsChronoPartition.clusterMin_zero_val {cluster : Fin R → Finset (Fin K)}
    (h : IsChronoPartition cluster) (hR : 0 < R) :
    (clusterMin h ⟨0, hR⟩).val = 0 := by
  have hK : 0 < K := (clusterMin h ⟨0, hR⟩).pos
  obtain ⟨r, hr⟩ := h.exists_mem ⟨0, hK⟩
  rcases eq_or_lt_of_le (Nat.zero_le r.val) with h0 | hpos
  · rw [show r = ⟨0, hR⟩ from Fin.ext h0.symm] at hr
    exact Nat.eq_zero_of_le_zero (clusterMin_le h hr)
  · exact absurd (h.lt_of_lt (Fin.mk_lt_mk.mpr hpos) (clusterMin_mem h ⟨0, hR⟩) hr)
      (by simp [Fin.lt_def])

/-- For positive `R` and `K`, `clusterMin h ⟨0, hR⟩ = ⟨0, hK⟩`. -/
theorem IsChronoPartition.clusterMin_zero {cluster : Fin R → Finset (Fin K)}
    (h : IsChronoPartition cluster) (hR : 0 < R) (hK : 0 < K) :
    clusterMin h ⟨0, hR⟩ = ⟨0, hK⟩ := Fin.ext (h.clusterMin_zero_val hR)

/-- For positive `R` and `K`, the final cluster ends at `K - 1` (`val = K - 1`). -/
theorem IsChronoPartition.clusterMax_last_val {cluster : Fin R → Finset (Fin K)}
    (h : IsChronoPartition cluster) (hR : 0 < R) (hK : 0 < K) :
    (clusterMax h ⟨R - 1, Nat.sub_lt hR Nat.one_pos⟩).val = K - 1 := by
  let lastR : Fin R := ⟨R - 1, Nat.sub_lt hR Nat.one_pos⟩
  let lastK : Fin K := ⟨K - 1, Nat.sub_lt hK Nat.one_pos⟩
  obtain ⟨r, hr⟩ := h.exists_mem lastK
  change (clusterMax h lastR).val = K - 1
  rcases eq_or_lt_of_le (show r.val ≤ R - 1 by omega) with hEq | hlt
  · rw [show r = lastR from Fin.ext hEq] at hr
    have hle : lastK.val ≤ (clusterMax h lastR).val := le_clusterMax h hr
    have hltK : (clusterMax h lastR).val < K := (clusterMax h lastR).isLt
    change K - 1 ≤ (clusterMax h lastR).val at hle
    omega
  · have hltK : lastK.val < (clusterMax h lastR).val :=
      h.lt_of_lt (Fin.mk_lt_mk.mpr hlt) hr (clusterMax_mem h lastR)
    have hltK' : (clusterMax h lastR).val < K := (clusterMax h lastR).isLt
    change K - 1 < (clusterMax h lastR).val at hltK
    omega

/-- For positive `R` and `K`, `clusterMax h ⟨R - 1, _⟩ = ⟨K - 1, _⟩`. -/
theorem IsChronoPartition.clusterMax_last {cluster : Fin R → Finset (Fin K)}
    (h : IsChronoPartition cluster) (hR : 0 < R) (hK : 0 < K) :
    clusterMax h ⟨R - 1, Nat.sub_lt hR Nat.one_pos⟩ = ⟨K - 1, Nat.sub_lt hK Nat.one_pos⟩ :=
  Fin.ext (h.clusterMax_last_val hR hK)

/-- Adjacent clusters meet contiguously:
`(clusterMax h ⟨r, _⟩).val + 1 = (clusterMin h ⟨r + 1, hr⟩).val`. -/
theorem IsChronoPartition.clusterMax_succ_eq_clusterMin {cluster : Fin R → Finset (Fin K)}
    (h : IsChronoPartition cluster) {r : ℕ} (hr : r + 1 < R) :
    (clusterMax h ⟨r, Nat.lt_of_succ_lt hr⟩).val + 1 = (clusterMin h ⟨r + 1, hr⟩).val := by
  let r₀ : Fin R := ⟨r, Nat.lt_of_succ_lt hr⟩
  let r₁ : Fin R := ⟨r + 1, hr⟩
  have hlt : (clusterMax h r₀).val < (clusterMin h r₁).val :=
    h.clusterMax_lt_clusterMin (Fin.mk_lt_mk.mpr (Nat.lt_succ_self r))
  have hm1_lt_K : (clusterMax h r₀).val + 1 < K := lt_of_le_of_lt hlt (clusterMin h r₁).isLt
  let kNext : Fin K := ⟨(clusterMax h r₀).val + 1, hm1_lt_K⟩
  obtain ⟨r', hr'⟩ := h.exists_mem kNext
  have hr'_gt : r₀ < r' := by
    by_contra hle
    rcases eq_or_lt_of_le (not_lt.mp hle) with rfl | hlt'
    · have hk_le : kNext.val ≤ (clusterMax h r₀).val := le_clusterMax h hr'
      change (clusterMax h r₀).val + 1 ≤ (clusterMax h r₀).val at hk_le
      omega
    · have hk_lt : kNext.val < (clusterMax h r₀).val :=
        h.lt_of_lt hlt' hr' (clusterMax_mem h r₀)
      change (clusterMax h r₀).val + 1 < (clusterMax h r₀).val at hk_lt
      omega
  have hr₁_le : r₁ ≤ r' := Fin.mk_le_mk.mpr (show r + 1 ≤ r'.val from hr'_gt)
  have hr'_eq : r' = r₁ := by
    by_contra hne
    have hmin_lt : (clusterMin h r₁).val < kNext.val :=
      h.lt_of_lt (lt_of_le_of_ne hr₁_le (Ne.symm hne)) (clusterMin_mem h r₁) hr'
    change (clusterMin h r₁).val < (clusterMax h r₀).val + 1 at hmin_lt
    omega
  rw [hr'_eq] at hr'
  have hmin_le : (clusterMin h r₁).val ≤ kNext.val := clusterMin_le h hr'
  change (clusterMin h r₁).val ≤ (clusterMax h r₀).val + 1 at hmin_le
  change (clusterMax h r₀).val + 1 = (clusterMin h r₁).val
  omega

end PartitionPredicate

section CanonicalChronoPartitions

/-- The finest chronological partition `k ↦ {k}` on `Fin K`. -/
def chronoSingletonPartition (K : ℕ) : Fin K → Finset (Fin K) := fun k ↦ {k}

lemma chronoSingletonPartition_def (K : ℕ) :
    chronoSingletonPartition K = fun k ↦ {k} := by rfl

@[simp, grind =] lemma chronoSingletonPartition_apply (K : ℕ) (k : Fin K) :
    chronoSingletonPartition K k = {k} := by rfl

/-- `chronoSingletonPartition K` equals `Optimization.singletonPartition (Fin K)`. -/
theorem chronoSingletonPartition_eq_singletonPartition (K : ℕ) :
    chronoSingletonPartition K = _root_.Optimization.singletonPartition (Fin K) := by rfl

/-- `chronoSingletonPartition K` is a chronological interval partition of `Fin K`. -/
theorem isChronoPartition_chronoSingletonPartition (K : ℕ) :
    IsChronoPartition (chronoSingletonPartition K) := by
  refine isChronoPartition_of_bounds (fun k ↦ Finset.singleton_nonempty k)
    (fun k ↦ ⟨k, by simp⟩) (fun k ↦ isChronoCluster_singleton k)
    (fun r₁ r₂ hr k₁ hk₁ k₂ hk₂ ↦ ?_)
  simp only [chronoSingletonPartition_apply, Finset.mem_singleton] at hk₁ hk₂
  exact hk₁ ▸ hk₂ ▸ hr

/-- The coarsest (single-cluster) chronological partition `Fin 1 → Finset (Fin K)`. -/
def chronoTrivialPartition (K : ℕ) : Fin 1 → Finset (Fin K) := fun _ ↦ Finset.univ

lemma chronoTrivialPartition_def (K : ℕ) :
    chronoTrivialPartition K = fun _ ↦ Finset.univ := by rfl

@[simp, grind =] lemma chronoTrivialPartition_apply (K : ℕ) (r : Fin 1) :
    chronoTrivialPartition K r = Finset.univ := by rfl

/-- `chronoTrivialPartition K` equals `Optimization.trivialPartition (Fin K)`. -/
theorem chronoTrivialPartition_eq_trivialPartition (K : ℕ) :
    chronoTrivialPartition K = _root_.Optimization.trivialPartition (Fin K) := by rfl

/-- On any positive horizon `0 < K`, `chronoTrivialPartition K` is a chronological partition. -/
theorem isChronoPartition_chronoTrivialPartition {K : ℕ} (hK : 0 < K) :
    IsChronoPartition (chronoTrivialPartition K) :=
  isChronoPartition_of_bounds (fun _ ↦ ⟨⟨0, hK⟩, Finset.mem_univ _⟩)
    (fun k ↦ ⟨0, Finset.mem_univ k⟩) (fun _ ↦ isChronoCluster_univ hK)
    (fun r₁ r₂ hr ↦ absurd (Subsingleton.elim r₁ r₂) hr.ne)

/-- Consecutive integer-division blocks `Optimization.consecBlock K α` form a chronological
interval partition whenever `0 < α`. -/
theorem isChronoPartition_consecBlock (K : ℕ) {α : ℕ} (hα : 0 < α) :
    IsChronoPartition (_root_.Optimization.consecBlock K α) := by
  have hS := _root_.Optimization.isScenarioPartition_consecBlock K hα
  refine isChronoPartition_of_bounds hS.1 hS.2.2 (fun r ↦ ⟨hS.1 r, fun a ha b hb k hak hkb ↦ ?_⟩)
    (fun r₁ r₂ hr k₁ hk₁ k₂ hk₂ ↦ ?_)
  · rw [_root_.Optimization.mem_consecBlock_iff] at ha hb ⊢
    have h1 := Nat.div_le_div_right hak (c := α)
    have h2 := Nat.div_le_div_right hkb (c := α)
    omega
  · rw [_root_.Optimization.mem_consecBlock_iff] at hk₁ hk₂
    by_contra hle
    have hdiv := Nat.div_le_div_right (not_lt.mp hle) (c := α)
    have : r₂.val ≤ r₁.val := hk₂ ▸ hk₁ ▸ hdiv
    exact absurd hr (not_lt.mpr this)

end CanonicalChronoPartitions

end ChronoPartitions

/-! ### 2. Cluster centroids, radius bounds, and sliding-window clustering -/

section SlidingWindowClustering

section CentroidAndRadius

variable {K d : ℕ}

/-- Centroid `(|S|⁻¹) • ∑ k ∈ S, a k` of a finite cluster `S : Finset (Fin K)` in
`EuclideanSpace ℝ (Fin d)`. Evaluates to `0` when `S = ∅`. -/
noncomputable def clusterCentroid (a : Fin K → EuclideanSpace ℝ (Fin d))
    (S : Finset (Fin K)) : EuclideanSpace ℝ (Fin d) :=
  ((S.card : ℝ)⁻¹) • ∑ k ∈ S, a k

lemma clusterCentroid_def (a : Fin K → EuclideanSpace ℝ (Fin d)) (S : Finset (Fin K)) :
    clusterCentroid a S = ((S.card : ℝ)⁻¹) • ∑ k ∈ S, a k := by rfl

@[simp, grind =] lemma clusterCentroid_apply (a : Fin K → EuclideanSpace ℝ (Fin d))
    (S : Finset (Fin K)) : clusterCentroid a S = ((S.card : ℝ)⁻¹) • ∑ k ∈ S, a k := by rfl

/-- The centroid of the empty cluster is `0`. -/
theorem clusterCentroid_empty (a : Fin K → EuclideanSpace ℝ (Fin d)) :
    clusterCentroid a ∅ = 0 := by simp [clusterCentroid_apply]

/-- The centroid of a singleton `{k}` equals `a k`. -/
theorem clusterCentroid_singleton (a : Fin K → EuclideanSpace ℝ (Fin d)) (k : Fin K) :
    clusterCentroid a {k} = a k := by simp [clusterCentroid_apply]

/-- Scaling `clusterCentroid a S` by `(S.card : ℝ)` recovers `∑ k ∈ S, a k`. -/
theorem card_smul_clusterCentroid (a : Fin K → EuclideanSpace ℝ (Fin d)) (S : Finset (Fin K)) :
    (S.card : ℝ) • clusterCentroid a S = ∑ k ∈ S, a k := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp
  · have hpos : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hS.card_pos.ne'
    rw [clusterCentroid_apply, smul_smul, mul_inv_cancel₀ hpos, one_smul]

/-- `clusterCentroid a S` coincides with `Finset.centerMass` with unit weights. -/
theorem clusterCentroid_eq_centerMass (a : Fin K → EuclideanSpace ℝ (Fin d))
    (S : Finset (Fin K)) :
    clusterCentroid a S = S.centerMass (fun _ ↦ (1 : ℝ)) a := by
  simp [clusterCentroid_apply, Finset.centerMass]

/-- `clusterCentroid a S` equals `TauCeti.finiteMean ℝ (fun k : S ↦ a k.1)`. -/
theorem clusterCentroid_eq_finiteMean (a : Fin K → EuclideanSpace ℝ (Fin d))
    (S : Finset (Fin K)) :
    clusterCentroid a S = TauCeti.finiteMean ℝ (fun k : S ↦ a k.1) := by
  rw [clusterCentroid_apply, TauCeti.finiteMean_eq_inv_smul_sum, Fintype.card_coe]
  congr 1; exact (Finset.sum_attach S a).symm

/-- For nonempty `S`, `clusterCentroid a S` lies in `convexHull ℝ (a '' S)`. -/
theorem clusterCentroid_mem_convexHull (a : Fin K → EuclideanSpace ℝ (Fin d))
    {S : Finset (Fin K)} (hS : S.Nonempty) :
    clusterCentroid a S ∈ convexHull ℝ (a '' (S : Set (Fin K))) := by
  rw [clusterCentroid_eq_centerMass]
  exact Finset.centerMass_mem_convexHull S (fun _ _ ↦ zero_le_one)
    (by simp [hS.card_pos]) (fun k hk ↦ Set.mem_image_of_mem a hk)

/-- Appending `k ∉ S` updates `clusterCentroid` via `Optimization.incrementalCentroid`. -/
theorem incrementalCentroid_clusterCentroid (a : Fin K → EuclideanSpace ℝ (Fin d))
    {S : Finset (Fin K)} {k : Fin K} (hk : k ∉ S) :
    _root_.Optimization.incrementalCentroid S.card (clusterCentroid a S) (a k) =
      clusterCentroid a (insert k S) := by
  rw [_root_.Optimization.incrementalCentroid_apply, card_smul_clusterCentroid,
    clusterCentroid_apply, Finset.card_insert_of_notMem hk, Finset.sum_insert hk, Nat.cast_add,
    Nat.cast_one, add_comm, add_comm (a k)]

/-- A cluster `S` satisfies radius bound `ζ` if every member lies within Euclidean distance `ζ`
from `clusterCentroid a S`. -/
def SatisfiesClusterRadius (a : Fin K → EuclideanSpace ℝ (Fin d)) (ζ : ℝ)
    (S : Finset (Fin K)) : Prop :=
  ∀ k ∈ S, ‖a k - clusterCentroid a S‖ ≤ ζ

lemma satisfiesClusterRadius_def (a : Fin K → EuclideanSpace ℝ (Fin d)) (ζ : ℝ)
    (S : Finset (Fin K)) :
    SatisfiesClusterRadius a ζ S = (∀ k ∈ S, ‖a k - clusterCentroid a S‖ ≤ ζ) := by rfl

@[grind =] lemma satisfiesClusterRadius_iff {a : Fin K → EuclideanSpace ℝ (Fin d)}
    {ζ : ℝ} {S : Finset (Fin K)} :
    SatisfiesClusterRadius a ζ S ↔ ∀ k ∈ S, ‖a k - clusterCentroid a S‖ ≤ ζ := Iff.rfl

/-- `SatisfiesClusterRadius` is monotone in the radius threshold `ζ`. -/
theorem SatisfiesClusterRadius.mono {a : Fin K → EuclideanSpace ℝ (Fin d)}
    {ζ₁ ζ₂ : ℝ} {S : Finset (Fin K)} (h : SatisfiesClusterRadius a ζ₁ S) (hζ : ζ₁ ≤ ζ₂) :
    SatisfiesClusterRadius a ζ₂ S := fun k hk ↦ (h k hk).trans hζ

/-- Any singleton cluster satisfies `SatisfiesClusterRadius` for every `ζ ≥ 0`. -/
theorem satisfiesClusterRadius_singleton (a : Fin K → EuclideanSpace ℝ (Fin d))
    {ζ : ℝ} (hζ : 0 ≤ ζ) (k : Fin K) : SatisfiesClusterRadius a ζ {k} := by
  intro j hj; rw [Finset.mem_singleton] at hj; subst hj; simpa using hζ

/-- Every cluster of `chronoSingletonPartition K` satisfies radius `ζ ≥ 0`. -/
theorem satisfiesClusterRadius_chronoSingletonPartition (a : Fin K → EuclideanSpace ℝ (Fin d))
    {ζ : ℝ} (hζ : 0 ≤ ζ) (k : Fin K) :
    SatisfiesClusterRadius a ζ (chronoSingletonPartition K k) :=
  satisfiesClusterRadius_singleton a hζ k

/-- If every pair of points in nonempty `S` has distance at most `ζ`, then `S` satisfies cluster
radius `ζ`. -/
theorem satisfiesClusterRadius_of_pairwise_dist (a : Fin K → EuclideanSpace ℝ (Fin d))
    {ζ : ℝ} {S : Finset (Fin K)} (hS : S.Nonempty)
    (hdiam : ∀ i ∈ S, ∀ j ∈ S, ‖a i - a j‖ ≤ ζ) :
    SatisfiesClusterRadius a ζ S := by
  intro k hk
  have hcard_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS.card_pos
  have hdiff : a k - clusterCentroid a S = ((S.card : ℝ)⁻¹) • ∑ j ∈ S, (a k - a j) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, smul_sub, ← Nat.cast_smul_eq_nsmul ℝ,
      smul_smul, inv_mul_cancel₀ hcard_pos.ne', one_smul, clusterCentroid_apply]
  rw [hdiff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hcard_pos.le)]
  calc
    (S.card : ℝ)⁻¹ * ‖∑ j ∈ S, (a k - a j)‖
      ≤ (S.card : ℝ)⁻¹ * ∑ j ∈ S, ‖a k - a j‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le S _) (inv_nonneg.mpr hcard_pos.le)
    _ ≤ (S.card : ℝ)⁻¹ * ∑ _j ∈ S, ζ :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j hj ↦ hdiam k hk j hj)
          (inv_nonneg.mpr hcard_pos.le)
    _ = ζ := by rw [Finset.sum_const, nsmul_eq_mul, inv_mul_cancel_left₀ hcard_pos.ne']

/-- Any two points in a cluster satisfying radius `ζ` have distance at most `2 * ζ`. -/
theorem dist_le_two_mul_of_satisfiesClusterRadius {a : Fin K → EuclideanSpace ℝ (Fin d)}
    {ζ : ℝ} {S : Finset (Fin K)} (h : SatisfiesClusterRadius a ζ S)
    {i j : Fin K} (hi : i ∈ S) (hj : j ∈ S) : ‖a i - a j‖ ≤ 2 * ζ := by
  calc
    ‖a i - a j‖ = ‖(a i - clusterCentroid a S) - (a j - clusterCentroid a S)‖ := by
      rw [sub_sub_sub_cancel_right]
    _ ≤ ‖a i - clusterCentroid a S‖ + ‖a j - clusterCentroid a S‖ := norm_sub_le _ _
    _ ≤ ζ + ζ := add_le_add (h i hi) (h j hj)
    _ = 2 * ζ := by ring

/-- Exact radius criterion for a pair `{i, j}` (`i ≠ j`): `SatisfiesClusterRadius a ζ {i, j}`
holds iff `‖a i - a j‖ ≤ 2 * ζ`. -/
theorem satisfiesClusterRadius_pair_iff (a : Fin K → EuclideanSpace ℝ (Fin d))
    {ζ : ℝ} {i j : Fin K} (hij : i ≠ j) :
    SatisfiesClusterRadius a ζ {i, j} ↔ ‖a i - a j‖ ≤ 2 * ζ := by
  have hcent : clusterCentroid a {i, j} = (1 / 2 : ℝ) • (a i + a j) := by
    rw [clusterCentroid_apply, Finset.card_pair hij, Finset.sum_pair hij]; norm_num
  have hni : ‖a i - clusterCentroid a {i, j}‖ = (1 / 2 : ℝ) * ‖a i - a j‖ := by
    rw [show a i - clusterCentroid a {i, j} = (1 / 2 : ℝ) • (a i - a j) by
      rw [hcent]; match_scalars <;> ring, norm_smul, Real.norm_of_nonneg (by norm_num)]
  have hnj : ‖a j - clusterCentroid a {i, j}‖ = (1 / 2 : ℝ) * ‖a i - a j‖ := by
    rw [show a j - clusterCentroid a {i, j} = (1 / 2 : ℝ) • (a j - a i) by
      rw [hcent]; match_scalars <;> ring, norm_smul, Real.norm_of_nonneg (by norm_num),
      norm_sub_rev]
  refine ⟨fun h ↦ by have := h i (Finset.mem_insert_self i _); rw [hni] at this; linarith,
    fun h k hk ↦ ?_⟩
  rcases Finset.mem_insert.mp hk with rfl | hk'
  · rw [hni]; linarith
  · rw [Finset.mem_singleton.mp hk', hnj]; linarith

end CentroidAndRadius

section SlidingWindowPredicates

variable {K R d : ℕ}

/-- A chronological partition `cluster : Fin R → Finset (Fin K)` is a greedy sliding-window
clustering for time series `a` and radius `ζ` if every cluster has radius `≤ ζ` and extending any
non-terminal cluster by the first index of the next cluster violates the radius bound `ζ`. -/
def IsSlidingWindowPartition (a : Fin K → EuclideanSpace ℝ (Fin d)) (ζ : ℝ)
    (cluster : Fin R → Finset (Fin K)) : Prop :=
  IsChronoPartition cluster ∧
    (∀ r : Fin R, SatisfiesClusterRadius a ζ (cluster r)) ∧
    ∀ (r : ℕ) (hr : r + 1 < R) (hNe : (cluster ⟨r + 1, hr⟩).Nonempty),
      ¬ SatisfiesClusterRadius a ζ
        (insert ((cluster ⟨r + 1, hr⟩).min' hNe) (cluster ⟨r, Nat.lt_of_succ_lt hr⟩))

lemma isSlidingWindowPartition_def (a : Fin K → EuclideanSpace ℝ (Fin d)) (ζ : ℝ)
    (cluster : Fin R → Finset (Fin K)) :
    IsSlidingWindowPartition a ζ cluster =
      (IsChronoPartition cluster ∧
        (∀ r : Fin R, SatisfiesClusterRadius a ζ (cluster r)) ∧
        ∀ (r : ℕ) (hr : r + 1 < R) (hNe : (cluster ⟨r + 1, hr⟩).Nonempty),
          ¬ SatisfiesClusterRadius a ζ
            (insert ((cluster ⟨r + 1, hr⟩).min' hNe) (cluster ⟨r, Nat.lt_of_succ_lt hr⟩))) := by
  rfl

@[grind =] lemma isSlidingWindowPartition_iff {a : Fin K → EuclideanSpace ℝ (Fin d)}
    {ζ : ℝ} {cluster : Fin R → Finset (Fin K)} :
    IsSlidingWindowPartition a ζ cluster ↔
      IsChronoPartition cluster ∧
        (∀ r : Fin R, SatisfiesClusterRadius a ζ (cluster r)) ∧
        ∀ (r : ℕ) (hr : r + 1 < R) (hNe : (cluster ⟨r + 1, hr⟩).Nonempty),
          ¬ SatisfiesClusterRadius a ζ
            (insert ((cluster ⟨r + 1, hr⟩).min' hNe) (cluster ⟨r, Nat.lt_of_succ_lt hr⟩)) := Iff.rfl

/-- Extract the underlying `IsChronoPartition` from `IsSlidingWindowPartition`. -/
theorem IsSlidingWindowPartition.isChronoPartition {a : Fin K → EuclideanSpace ℝ (Fin d)}
    {ζ : ℝ} {cluster : Fin R → Finset (Fin K)} (h : IsSlidingWindowPartition a ζ cluster) :
    IsChronoPartition cluster := h.1

/-- Every cluster in a sliding-window partition satisfies radius `ζ`. -/
theorem IsSlidingWindowPartition.radius {a : Fin K → EuclideanSpace ℝ (Fin d)}
    {ζ : ℝ} {cluster : Fin R → Finset (Fin K)} (h : IsSlidingWindowPartition a ζ cluster)
    (r : Fin R) : SatisfiesClusterRadius a ζ (cluster r) := h.2.1 r

/-- Adding `clusterMin` of cluster `r + 1` to cluster `r` violates radius `ζ`. -/
theorem IsSlidingWindowPartition.greedy_next {a : Fin K → EuclideanSpace ℝ (Fin d)}
    {ζ : ℝ} {cluster : Fin R → Finset (Fin K)} (h : IsSlidingWindowPartition a ζ cluster)
    (r : ℕ) (hr : r + 1 < R) :
    ¬ SatisfiesClusterRadius a ζ
      (insert (clusterMin h.isChronoPartition ⟨r + 1, hr⟩)
        (cluster ⟨r, Nat.lt_of_succ_lt hr⟩)) :=
  h.2.2 r hr (h.isChronoPartition.nonempty ⟨r + 1, hr⟩)

/-- Equivalent greedy termination statement in terms of `(clusterMax h r).val + 1`. -/
theorem IsSlidingWindowPartition.greedy_succ_val {a : Fin K → EuclideanSpace ℝ (Fin d)}
    {ζ : ℝ} {cluster : Fin R → Finset (Fin K)} (h : IsSlidingWindowPartition a ζ cluster)
    (r : ℕ) (hr : r + 1 < R) :
    ∃ hm : (clusterMax h.isChronoPartition ⟨r, Nat.lt_of_succ_lt hr⟩).val + 1 < K,
      ¬ SatisfiesClusterRadius a ζ
        (insert ⟨(clusterMax h.isChronoPartition ⟨r, Nat.lt_of_succ_lt hr⟩).val + 1, hm⟩
          (cluster ⟨r, Nat.lt_of_succ_lt hr⟩)) := by
  have hP := h.isChronoPartition
  have heq := hP.clusterMax_succ_eq_clusterMin hr
  have hm : (clusterMax hP ⟨r, Nat.lt_of_succ_lt hr⟩).val + 1 < K :=
    heq ▸ (clusterMin hP ⟨r + 1, hr⟩).isLt
  refine ⟨hm, ?_⟩
  have hfin : (⟨(clusterMax hP ⟨r, Nat.lt_of_succ_lt hr⟩).val + 1, hm⟩ : Fin K) =
      clusterMin hP ⟨r + 1, hr⟩ := Fin.ext heq
  rw [hfin]; exact h.greedy_next r hr

end SlidingWindowPredicates

section GreedyExistenceAndWitnesses

private noncomputable def greedyValidEnds {K d : ℕ} (a : Fin K → EuclideanSpace ℝ (Fin d))
    (ζ : ℝ) (start : ℕ) (hStart : start < K) : Finset ℕ :=
  @Finset.filter ℕ
    (fun j ↦ ∃ hj : j < K, SatisfiesClusterRadius a ζ (Finset.Icc ⟨start, hStart⟩ ⟨j, hj⟩))
    (Classical.decPred _) (Finset.Ico start K)

private lemma start_mem_greedyValidEnds {K d : ℕ} (a : Fin K → EuclideanSpace ℝ (Fin d))
    {ζ : ℝ} (hζ : 0 ≤ ζ) (start : ℕ) (hStart : start < K) :
    start ∈ greedyValidEnds a ζ start hStart := by
  refine (@Finset.mem_filter ℕ _ (Classical.decPred _) _ _).mpr
    ⟨Finset.left_mem_Ico.mpr hStart, hStart, fun k hk ↦ ?_⟩
  rw [Finset.mem_Icc] at hk
  rw [le_antisymm hk.2 hk.1]
  simpa using satisfiesClusterRadius_singleton a hζ ⟨start, hStart⟩ ⟨start, hStart⟩ (by simp)

private noncomputable def greedyIntervalEnd {K d : ℕ} (a : Fin K → EuclideanSpace ℝ (Fin d))
    {ζ : ℝ} (hζ : 0 ≤ ζ) (start : ℕ) (hStart : start < K) : ℕ :=
  (greedyValidEnds a ζ start hStart).max' ⟨start, start_mem_greedyValidEnds a hζ start hStart⟩

private lemma greedyIntervalEnd_ge {K d : ℕ} (a : Fin K → EuclideanSpace ℝ (Fin d))
    {ζ : ℝ} (hζ : 0 ≤ ζ) (start : ℕ) (hStart : start < K) :
    start ≤ greedyIntervalEnd a hζ start hStart :=
  Finset.le_max' _ start (start_mem_greedyValidEnds a hζ start hStart)

private lemma greedyIntervalEnd_spec {K d : ℕ} (a : Fin K → EuclideanSpace ℝ (Fin d))
    {ζ : ℝ} (hζ : 0 ≤ ζ) (start : ℕ) (hStart : start < K) :
    ∃ hEnd : greedyIntervalEnd a hζ start hStart < K,
      SatisfiesClusterRadius a ζ
        (Finset.Icc ⟨start, hStart⟩ ⟨greedyIntervalEnd a hζ start hStart, hEnd⟩) := by
  have hmem := Finset.max'_mem (greedyValidEnds a ζ start hStart)
    ⟨start, start_mem_greedyValidEnds a hζ start hStart⟩
  change greedyIntervalEnd a hζ start hStart ∈ greedyValidEnds a ζ start hStart at hmem
  exact ((@Finset.mem_filter ℕ _ (Classical.decPred _) _ _).mp hmem).2

private lemma greedyIntervalEnd_maximal {K d : ℕ} (a : Fin K → EuclideanSpace ℝ (Fin d))
    {ζ : ℝ} (hζ : 0 ≤ ζ) (start : ℕ) (hStart : start < K)
    (hNext : greedyIntervalEnd a hζ start hStart + 1 < K) :
    ¬ SatisfiesClusterRadius a ζ
      (Finset.Icc ⟨start, hStart⟩ ⟨greedyIntervalEnd a hζ start hStart + 1, hNext⟩) := by
  intro hSat
  have hge := greedyIntervalEnd_ge a hζ start hStart
  have hmem : greedyIntervalEnd a hζ start hStart + 1 ∈ greedyValidEnds a ζ start hStart :=
    (@Finset.mem_filter ℕ _ (Classical.decPred _) _ _).mpr
      ⟨Finset.mem_Ico.mpr ⟨by omega, hNext⟩, hNext, hSat⟩
  have hle := Finset.le_max' _ _ hmem
  change greedyIntervalEnd a hζ start hStart + 1 ≤ greedyIntervalEnd a hζ start hStart at hle
  omega

private noncomputable def greedyBounds {K d : ℕ} (a : Fin K → EuclideanSpace ℝ (Fin d))
    {ζ : ℝ} (hζ : 0 ≤ ζ) (start : ℕ) : List (ℕ × ℕ) :=
  if hStart : start < K then
    let hi := greedyIntervalEnd a hζ start hStart
    (start, hi) :: greedyBounds a hζ (hi + 1)
  else []
termination_by K - start
decreasing_by have := greedyIntervalEnd_ge a hζ start hStart; omega

private def IsGreedyChain {K d : ℕ} (a : Fin K → EuclideanSpace ℝ (Fin d)) (ζ : ℝ)
    (start : ℕ) : List (ℕ × ℕ) → Prop
  | [] => K ≤ start
  | (lo, hi) :: rest =>
    lo = start ∧ lo ≤ hi ∧ hi < K ∧
      (∀ (hlo : lo < K) (hhi : hi < K),
        SatisfiesClusterRadius a ζ (Finset.Icc ⟨lo, hlo⟩ ⟨hi, hhi⟩)) ∧
      (∀ (hlo : lo < K) (hnext : hi + 1 < K),
        ¬ SatisfiesClusterRadius a ζ (Finset.Icc ⟨lo, hlo⟩ ⟨hi + 1, hnext⟩)) ∧
      IsGreedyChain a ζ (hi + 1) rest

private lemma isGreedyChain_greedyBounds {K d : ℕ} (a : Fin K → EuclideanSpace ℝ (Fin d))
    {ζ : ℝ} (hζ : 0 ≤ ζ) (start : ℕ) :
    IsGreedyChain a ζ start (greedyBounds a hζ start) := by
  rw [greedyBounds]
  split_ifs with hStart
  · set hi := greedyIntervalEnd a hζ start hStart
    obtain ⟨hhi, hRad⟩ := greedyIntervalEnd_spec a hζ start hStart
    exact ⟨rfl, greedyIntervalEnd_ge a hζ start hStart, hhi, fun _ _ ↦ hRad,
      fun _ hnext ↦ greedyIntervalEnd_maximal a hζ start hStart hnext,
      isGreedyChain_greedyBounds a hζ (hi + 1)⟩
  · exact not_lt.mp hStart
termination_by K - start
decreasing_by have := greedyIntervalEnd_ge a hζ start hStart; omega

private lemma isGreedyChain_bounds_lt {K d : ℕ} {a : Fin K → EuclideanSpace ℝ (Fin d)} {ζ : ℝ}
    {start : ℕ} {L : List (ℕ × ℕ)} (hL : IsGreedyChain a ζ start L)
    {i : ℕ} (hi : i < L.length) : L[i].1 ≤ L[i].2 ∧ L[i].2 < K := by
  induction L generalizing start i with
  | nil => simp at hi
  | cons p rest ih =>
    rcases hL with ⟨rfl, hle, hlt, _, _, hrest⟩
    cases i with | zero => exact ⟨hle, hlt⟩ | succ i' => exact ih hrest (Nat.lt_of_succ_lt_succ hi)

private lemma isGreedyChain_adjacent {K d : ℕ} {a : Fin K → EuclideanSpace ℝ (Fin d)} {ζ : ℝ}
    {start : ℕ} {L : List (ℕ × ℕ)} (hL : IsGreedyChain a ζ start L)
    {i : ℕ} (hi : i + 1 < L.length) : L[i].2 + 1 = L[i + 1].1 := by
  induction L generalizing start i with
  | nil => simp at hi
  | cons p rest ih =>
    rcases hL with ⟨rfl, _, _, _, _, hrest⟩
    cases i with
    | zero =>
      cases rest with
      | nil => simp at hi
      | cons q _ => rcases hrest with ⟨hq, _⟩; exact hq.symm
    | succ i' => exact ih hrest (Nat.lt_of_succ_lt_succ hi)

private lemma isGreedyChain_covers {K d : ℕ} {a : Fin K → EuclideanSpace ℝ (Fin d)} {ζ : ℝ}
    {start : ℕ} {L : List (ℕ × ℕ)} (hL : IsGreedyChain a ζ start L)
    (k : ℕ) (hk1 : start ≤ k) (hk2 : k < K) :
    ∃ (i : ℕ) (hi : i < L.length), L[i].1 ≤ k ∧ k ≤ L[i].2 := by
  induction L generalizing start with
  | nil => exact absurd hk2 (not_lt.mpr (hL.trans hk1))
  | cons p rest ih =>
    rcases p with ⟨lo, hi'⟩
    rcases hL with ⟨rfl, _, _, _, _, hrest⟩
    by_cases hle : k ≤ hi'
    · exact ⟨0, Nat.zero_lt_succ _, hk1, hle⟩
    · obtain ⟨i, hi, h1, h2⟩ := ih hrest (by omega)
      exact ⟨i + 1, Nat.succ_lt_succ hi, h1, h2⟩

private lemma isGreedyChain_radius_maximal {K d : ℕ} {a : Fin K → EuclideanSpace ℝ (Fin d)}
    {ζ : ℝ} {start : ℕ} {L : List (ℕ × ℕ)} (hL : IsGreedyChain a ζ start L)
    {i : ℕ} (hi : i < L.length) (h1 : L[i].1 < K) (h2 : L[i].2 < K) :
    SatisfiesClusterRadius a ζ (Finset.Icc ⟨L[i].1, h1⟩ ⟨L[i].2, h2⟩) ∧
      ∀ (hnext : L[i].2 + 1 < K),
        ¬ SatisfiesClusterRadius a ζ (Finset.Icc ⟨L[i].1, h1⟩ ⟨L[i].2 + 1, hnext⟩) := by
  induction L generalizing start i with
  | nil => simp at hi
  | cons p rest ih =>
    rcases hL with ⟨rfl, _, _, hRad, hMax, hrest⟩
    cases i with
    | zero => exact ⟨hRad h1 h2, fun hnext ↦ hMax h1 hnext⟩
    | succ i' => exact ih hrest (Nat.lt_of_succ_lt_succ hi) h1 h2

/-- **Unconditional existence of a greedy sliding-window partition**: for every horizon `K`,
dimension `d`, feature time series `a : Fin K → EuclideanSpace ℝ (Fin d)`, and nonnegative radius
`ζ ≥ 0`, there exists a number of clusters `R` and a partition `cluster : Fin R → Finset (Fin K)`
satisfying `IsSlidingWindowPartition a ζ cluster`. -/
theorem exists_isSlidingWindowPartition {K d : ℕ} (a : Fin K → EuclideanSpace ℝ (Fin d))
    {ζ : ℝ} (hζ : 0 ≤ ζ) :
    ∃ (R : ℕ) (cluster : Fin R → Finset (Fin K)), IsSlidingWindowPartition a ζ cluster := by
  let L := greedyBounds a hζ 0
  have hL : IsGreedyChain a ζ 0 L := isGreedyChain_greedyBounds a hζ 0
  let cluster : Fin L.length → Finset (Fin K) := fun r ↦
    have hb := isGreedyChain_bounds_lt hL r.isLt
    Finset.Icc ⟨L[r.val].1, lt_of_le_of_lt hb.1 hb.2⟩ ⟨L[r.val].2, hb.2⟩
  have hMonoNat : ∀ {i j : ℕ} (_ : i < j) (hj : j < L.length),
      L[i].2 < L[j].1 := by
    intro i j hij hj
    induction j with
    | zero => omega
    | succ j ih =>
      have hadj := isGreedyChain_adjacent hL hj
      rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hij) with rfl | hlt
      · omega
      · have hj' : j < L.length := Nat.lt_of_succ_lt hj
        have hb := isGreedyChain_bounds_lt hL hj'
        have hprev := ih hlt hj'
        omega
  have hChrono : IsChronoPartition cluster :=
    isChronoPartition_of_Icc
      (lo := fun r ↦ ⟨L[r.val].1, lt_of_le_of_lt (isGreedyChain_bounds_lt hL r.isLt).1
        (isGreedyChain_bounds_lt hL r.isLt).2⟩)
      (hi := fun r ↦ ⟨L[r.val].2, (isGreedyChain_bounds_lt hL r.isLt).2⟩)
      (fun _ ↦ rfl)
      (fun r ↦ Fin.mk_le_mk.mpr (isGreedyChain_bounds_lt hL r.isLt).1)
      (fun k ↦ let ⟨i, hi, h1, h2⟩ := isGreedyChain_covers hL k.val (Nat.zero_le _) k.isLt
        ⟨⟨i, hi⟩, Fin.mk_le_mk.mpr h1, Fin.mk_le_mk.mpr h2⟩)
      (fun _ _ hr ↦ Fin.mk_lt_mk.mpr (hMonoNat hr _))
  refine ⟨L.length, cluster, hChrono, fun r ↦ ?_, fun r hr hNe ↦ ?_⟩
  · have hb := isGreedyChain_bounds_lt hL r.isLt
    exact (isGreedyChain_radius_maximal hL r.isLt (lt_of_le_of_lt hb.1 hb.2) hb.2).1
  · have hb0 := isGreedyChain_bounds_lt hL (Nat.lt_of_succ_lt hr)
    have hb1 := isGreedyChain_bounds_lt hL hr
    have hadj := isGreedyChain_adjacent hL hr
    have hmin_eq : (cluster ⟨r + 1, hr⟩).min' hNe =
        ⟨L[r + 1].1, lt_of_le_of_lt hb1.1 hb1.2⟩ :=
      le_antisymm (Finset.min'_le _ _ (Finset.left_mem_Icc.mpr (Fin.mk_le_mk.mpr hb1.1)))
        (Finset.le_min' _ _ _ fun x hx ↦ (Finset.mem_Icc.mp hx).1)
    have hnext : L[r].2 + 1 < K := hadj ▸ lt_of_le_of_lt hb1.1 hb1.2
    have hIcc_eq : insert ((cluster ⟨r + 1, hr⟩).min' hNe) (cluster ⟨r, Nat.lt_of_succ_lt hr⟩) =
        Finset.Icc ⟨L[r].1, lt_of_le_of_lt hb0.1 hb0.2⟩ ⟨L[r].2 + 1, hnext⟩ := by
      rw [hmin_eq]; ext x
      simp only [Finset.mem_insert, Finset.mem_Icc, Fin.ext_iff, Fin.le_def, cluster]
      have h1 : L[r + 1].1 = L[r].2 + 1 := hadj.symm
      have h2 : L[r].1 ≤ L[r].2 := hb0.1
      omega
    rw [hIcc_eq]
    exact (isGreedyChain_radius_maximal hL (Nat.lt_of_succ_lt hr)
      (lt_of_le_of_lt hb0.1 hb0.2) hb0.2).2 hnext

end GreedyExistenceAndWitnesses

end SlidingWindowClustering

/-! ### 3. Cluster aggregation inequalities -/

section AggregationInequalities

section PriceBounds

variable {ι : Type*}

/-- **Cluster-max sum bound**: when weights/energies `e k` are nonnegative on `S`,
`∑ k ∈ S, π k * e k ≤ S.sup' hS π * ∑ k ∈ S, e k`. -/
theorem sum_mul_le_sup'_mul_sum {S : Finset ι} (hS : S.Nonempty) {π e : ι → ℝ}
    (he : ∀ k ∈ S, 0 ≤ e k) : ∑ k ∈ S, π k * e k ≤ S.sup' hS π * ∑ k ∈ S, e k := by
  calc
    ∑ k ∈ S, π k * e k ≤ ∑ k ∈ S, S.sup' hS π * e k :=
      Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_right (Finset.le_sup' π hk) (he k hk)
    _ = S.sup' hS π * ∑ k ∈ S, e k := (Finset.mul_sum S e _).symm

/-- **Cluster-max revenue lower bound**: when `0 ≤ e k` on `S`,
`-(S.sup' hS π) * ∑ k ∈ S, e k ≤ ∑ k ∈ S, -(π k * e k)`. -/
theorem neg_sup'_mul_sum_le_sum_neg_mul {S : Finset ι} (hS : S.Nonempty) {π e : ι → ℝ}
    (he : ∀ k ∈ S, 0 ≤ e k) : -(S.sup' hS π) * ∑ k ∈ S, e k ≤ ∑ k ∈ S, -(π k * e k) := by
  have h := neg_le_neg (sum_mul_le_sup'_mul_sum (π := π) hS he)
  simpa [Finset.sum_neg_distrib, neg_mul] using h

/-- **Cluster-min sum lower bound**: when `0 ≤ e k` on `S`,
`S.inf' hS π * ∑ k ∈ S, e k ≤ ∑ k ∈ S, π k * e k`. -/
theorem inf'_mul_sum_le_sum_mul {S : Finset ι} (hS : S.Nonempty) {π e : ι → ℝ}
    (he : ∀ k ∈ S, 0 ≤ e k) : S.inf' hS π * ∑ k ∈ S, e k ≤ ∑ k ∈ S, π k * e k := by
  calc
    S.inf' hS π * ∑ k ∈ S, e k = ∑ k ∈ S, S.inf' hS π * e k := Finset.mul_sum S e _
    _ ≤ ∑ k ∈ S, π k * e k :=
      Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_right (Finset.inf'_le π hk) (he k hk)

/-- Counterexample showing `neg_sup'_mul_sum_le_sum_neg_mul` fails when `e k < 0` is allowed. -/
theorem exists_neg_sup'_mul_sum_gt_sum_neg_mul_of_neg :
    let S : Finset (Fin 2) := Finset.univ
    let π : Fin 2 → ℝ := ![1, 2]
    let e : Fin 2 → ℝ := ![-1, 0]
    ∑ k ∈ S, -(π k * e k) < -(S.sup' Finset.univ_nonempty π) * ∑ k ∈ S, e k := by
  intro S π e
  have hsup : S.sup' Finset.univ_nonempty π = 2 := by
    refine le_antisymm (Finset.sup'_le _ _ fun k _ ↦ by fin_cases k <;> norm_num [π]) ?_
    exact Finset.le_sup' π (Finset.mem_univ (1 : Fin 2))
  simp only [S, Fin.sum_univ_two, hsup]; norm_num [π, e]

/-- Counterexample showing naive mean-price TSA fails the revenue lower-bound property even when
`0 ≤ e k` everywhere. -/
theorem exists_neg_mean_mul_sum_gt_sum_neg_mul :
    let S : Finset (Fin 2) := Finset.univ
    let π : Fin 2 → ℝ := ![0, 2]
    let e : Fin 2 → ℝ := ![0, 1]
    (∀ k ∈ S, 0 ≤ e k) ∧
      ∑ k ∈ S, -(π k * e k) < -(((S.card : ℝ)⁻¹) * ∑ k ∈ S, π k) * ∑ k ∈ S, e k := by
  intro S π e
  refine ⟨fun k _ ↦ by fin_cases k <;> norm_num [e], ?_⟩
  simp only [S, Finset.card_univ, Fintype.card_fin, Fin.sum_univ_two]; norm_num [π, e]

end PriceBounds

section RampingBounds

/-- Cluster arithmetic mean `((cluster r).card : ℝ)⁻¹ * ∑ k ∈ cluster r, p k` of a scalar profile
`p : Fin K → ℝ`. -/
noncomputable def clusterMean {K R : ℕ} (cluster : Fin R → Finset (Fin K)) (p : Fin K → ℝ)
    (r : Fin R) : ℝ := ((cluster r).card : ℝ)⁻¹ * ∑ k ∈ cluster r, p k

lemma clusterMean_def {K R : ℕ} (cluster : Fin R → Finset (Fin K)) (p : Fin K → ℝ) (r : Fin R) :
    clusterMean cluster p r = ((cluster r).card : ℝ)⁻¹ * ∑ k ∈ cluster r, p k := by rfl

@[simp, grind =] lemma clusterMean_apply {K R : ℕ} (cluster : Fin R → Finset (Fin K))
    (p : Fin K → ℝ) (r : Fin R) :
    clusterMean cluster p r = ((cluster r).card : ℝ)⁻¹ * ∑ k ∈ cluster r, p k := by rfl

/-- When `cluster r` is nonempty, `clusterMean cluster p r * (cluster r).card` equals
`∑ k ∈ cluster r, p k`. -/
theorem clusterMean_mul_card {K R : ℕ} {cluster : Fin R → Finset (Fin K)}
    (hNe : ∀ r, (cluster r).Nonempty) (p : Fin K → ℝ) (r : Fin R) :
    clusterMean cluster p r * ((cluster r).card : ℝ) = ∑ k ∈ cluster r, p k := by
  have hpos : ((cluster r).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hNe r).card_pos.ne'
  rw [clusterMean_apply, mul_comm, ← mul_assoc, mul_inv_cancel₀ hpos, one_mul]

private lemma fwd_ramp_telescope {K : ℕ} {p : Fin K → ℝ} {Rramp : ℝ}
    (hRamp : ∀ (k : ℕ) (hk : k + 1 < K), p ⟨k + 1, hk⟩ - p ⟨k, Nat.lt_of_succ_lt hk⟩ ≤ Rramp)
    (m j : ℕ) (hmj : m + j < K) : p ⟨m + j, hmj⟩ ≤ p ⟨m, by omega⟩ + (j : ℝ) * Rramp := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hstep := hRamp (m + j) hmj
    have hprev := ih (Nat.lt_of_succ_lt hmj)
    have h1 : (⟨m + j + 1, hmj⟩ : Fin K) = ⟨m + (j + 1), hmj⟩ := rfl
    have h0 : (⟨m + j, Nat.lt_of_succ_lt hmj⟩ : Fin K) = ⟨m + j, by omega⟩ := rfl
    rw [h1, h0] at hstep; push_cast; linarith

private lemma bwd_ramp_telescope {K : ℕ} {p : Fin K → ℝ} {Rramp : ℝ}
    (hRamp : ∀ (k : ℕ) (hk : k + 1 < K), p ⟨k, Nat.lt_of_succ_lt hk⟩ - p ⟨k + 1, hk⟩ ≤ Rramp)
    (M : ℕ) (hM : M < K) (j : ℕ) (hj : j ≤ M) :
    p ⟨M - j, by omega⟩ ≤ p ⟨M, hM⟩ + (j : ℝ) * Rramp := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hlt : M - (j + 1) + 1 < K := by omega
    have hstep := hRamp (M - (j + 1)) hlt
    have h1 : (⟨M - (j + 1) + 1, hlt⟩ : Fin K) = ⟨M - j, by omega⟩ := by ext; simp; omega
    have h0 : (⟨M - (j + 1), Nat.lt_of_succ_lt hlt⟩ : Fin K) = ⟨M - (j + 1), by omega⟩ := rfl
    rw [h1, h0] at hstep
    have hprev := ih (by omega); push_cast; linarith

private lemma sum_range_cast_eq (n : ℕ) :
    (∑ j ∈ Finset.range n, (j : ℝ)) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
  have hreal := congrArg (Nat.cast : ℕ → ℝ) (Finset.sum_range_id_mul_two n)
  push_cast at hreal
  cases n with
  | zero => simp
  | succ m =>
    rw [Nat.cast_sub (Nat.succ_pos m), Nat.cast_one] at hreal; push_cast at hreal ⊢; linarith

private lemma sum_Icc_eq_sum_range_fwd {K : ℕ} (a b : Fin K) (hab : a ≤ b) (p : Fin K → ℝ) :
    ∑ k ∈ Finset.Icc a b, p k =
      ∑ j ∈ Finset.range (b.val - a.val + 1),
        p ⟨a.val + min j (b.val - a.val), by have := hab; have := b.isLt; omega⟩ := by
  let f : ℕ → Fin K := fun j ↦
    ⟨a.val + min j (b.val - a.val), by have := hab; have := b.isLt; omega⟩
  have hbij : Finset.Icc a b = (Finset.range (b.val - a.val + 1)).image f := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range, Fin.le_def]
    exact ⟨fun ⟨hak, hkb⟩ ↦ ⟨k.val - a.val, by omega, Fin.ext (by simp [f]; omega)⟩,
      by rintro ⟨j, hj, rfl⟩; simp [f]; omega⟩
  rw [hbij, Finset.sum_image]
  intro j₁ hj₁ j₂ hj₂ heq
  rw [Finset.mem_coe, Finset.mem_range] at hj₁ hj₂; simp only [f, Fin.ext_iff] at heq; omega

private lemma sum_Icc_eq_sum_range_bwd {K : ℕ} (a b : Fin K) (hab : a ≤ b) (p : Fin K → ℝ) :
    ∑ k ∈ Finset.Icc a b, p k =
      ∑ j ∈ Finset.range (b.val - a.val + 1),
        p ⟨b.val - j, lt_of_le_of_lt (Nat.sub_le _ _) b.isLt⟩ := by
  let f : ℕ → Fin K := fun j ↦ ⟨b.val - j, lt_of_le_of_lt (Nat.sub_le _ _) b.isLt⟩
  have hbij : Finset.Icc a b = (Finset.range (b.val - a.val + 1)).image f := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range, Fin.le_def]
    exact ⟨fun ⟨hak, hkb⟩ ↦ ⟨b.val - k.val, by omega, Fin.ext (by simp [f]; omega)⟩,
      by rintro ⟨j, hj, rfl⟩; simp [f]; omega⟩
  rw [hbij, Finset.sum_image]
  intro j₁ hj₁ j₂ hj₂ heq
  rw [Finset.mem_coe, Finset.mem_range] at hj₁ hj₂
  simp only [f, Fin.ext_iff] at heq; have : a.val ≤ b.val := hab; omega

/-- **Single-cluster forward-ramp mean bound**: on a chronological cluster `s`, if
`p (k + 1) - p k ≤ Rramp`, then `(|s|⁻¹) * ∑ k ∈ s, p k ≤ p (min' s) + Rramp * (|s| - 1) / 2`. -/
theorem clusterMean_le_clusterMin_add_ramp {K : ℕ} {s : Finset (Fin K)} (hs : IsChronoCluster s)
    {p : Fin K → ℝ} {Rramp : ℝ}
    (hRamp : ∀ (k : ℕ) (hk : k + 1 < K), p ⟨k + 1, hk⟩ - p ⟨k, Nat.lt_of_succ_lt hk⟩ ≤ Rramp) :
    ((s.card : ℝ)⁻¹) * ∑ k ∈ s, p k ≤
      p (s.min' hs.nonempty) + Rramp * ((s.card : ℝ) - 1) / 2 := by
  let a := s.min' hs.nonempty; let b := s.max' hs.nonempty
  have hab : a ≤ b := Finset.min'_le s b (Finset.max'_mem s hs.nonempty)
  have hcard : s.card = b.val - a.val + 1 := hs.card_eq
  have hpos : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr hs.nonempty.card_pos
  have hsum : ∑ k ∈ s, p k ≤
      (s.card : ℝ) * p a + Rramp * ((s.card : ℝ) * ((s.card : ℝ) - 1) / 2) := by
    conv_lhs => rw [hs.eq_Icc, sum_Icc_eq_sum_range_fwd a b hab p, ← hcard]
    calc
      ∑ j ∈ Finset.range s.card,
          p ⟨a.val + min j (b.val - a.val), by have := hab; have := b.isLt; omega⟩
        ≤ ∑ j ∈ Finset.range s.card, (p a + (j : ℝ) * Rramp) := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          rw [Finset.mem_range, hcard] at hj
          have hmin : min j (b.val - a.val) = j := min_eq_left (by omega)
          have hlt : a.val + min j (b.val - a.val) < K := by have := b.isLt; omega
          have hstep := fwd_ramp_telescope hRamp a.val j (by omega)
          rwa [show (⟨a.val + min j (b.val - a.val), hlt⟩ : Fin K) = ⟨a.val + j, by omega⟩ from
            Fin.ext (by simp [hmin])]
      _ = (s.card : ℝ) * p a + Rramp * ((s.card : ℝ) * ((s.card : ℝ) - 1) / 2) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
            ← Finset.sum_mul, sum_range_cast_eq]; ring
  calc
    ((s.card : ℝ)⁻¹) * ∑ k ∈ s, p k
      ≤ ((s.card : ℝ)⁻¹) *
          ((s.card : ℝ) * p a + Rramp * ((s.card : ℝ) * ((s.card : ℝ) - 1) / 2)) :=
        mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hpos.le)
    _ = p a + Rramp * ((s.card : ℝ) - 1) / 2 := by field_simp [hpos.ne']

/-- **Single-cluster backward-ramp mean bound**: on a chronological cluster `s`, if
`p k - p (k + 1) ≤ Rramp`, then `(|s|⁻¹) * ∑ k ∈ s, p k ≤ p (max' s) + Rramp * (|s| - 1) / 2`. -/
theorem clusterMean_le_clusterMax_add_ramp {K : ℕ} {s : Finset (Fin K)} (hs : IsChronoCluster s)
    {p : Fin K → ℝ} {Rramp : ℝ}
    (hRamp : ∀ (k : ℕ) (hk : k + 1 < K), p ⟨k, Nat.lt_of_succ_lt hk⟩ - p ⟨k + 1, hk⟩ ≤ Rramp) :
    ((s.card : ℝ)⁻¹) * ∑ k ∈ s, p k ≤
      p (s.max' hs.nonempty) + Rramp * ((s.card : ℝ) - 1) / 2 := by
  let a := s.min' hs.nonempty; let b := s.max' hs.nonempty
  have hab : a ≤ b := Finset.min'_le s b (Finset.max'_mem s hs.nonempty)
  have hcard : s.card = b.val - a.val + 1 := hs.card_eq
  have hpos : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr hs.nonempty.card_pos
  have hsum : ∑ k ∈ s, p k ≤
      (s.card : ℝ) * p b + Rramp * ((s.card : ℝ) * ((s.card : ℝ) - 1) / 2) := by
    conv_lhs => rw [hs.eq_Icc, sum_Icc_eq_sum_range_bwd a b hab p, ← hcard]
    calc
      ∑ j ∈ Finset.range s.card, p ⟨b.val - j, lt_of_le_of_lt (Nat.sub_le _ _) b.isLt⟩
        ≤ ∑ j ∈ Finset.range s.card, (p b + (j : ℝ) * Rramp) := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          rw [Finset.mem_range, hcard] at hj
          exact bwd_ramp_telescope hRamp b.val b.isLt j (by have : a.val ≤ b.val := hab; omega)
      _ = (s.card : ℝ) * p b + Rramp * ((s.card : ℝ) * ((s.card : ℝ) - 1) / 2) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
            ← Finset.sum_mul, sum_range_cast_eq]; ring
  calc
    ((s.card : ℝ)⁻¹) * ∑ k ∈ s, p k
      ≤ ((s.card : ℝ)⁻¹) *
          ((s.card : ℝ) * p b + Rramp * ((s.card : ℝ) * ((s.card : ℝ) - 1) / 2)) :=
        mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hpos.le)
    _ = p b + Rramp * ((s.card : ℝ) - 1) / 2 := by field_simp [hpos.ne']

end RampingBounds

end AggregationInequalities

end PaperLib.Optimization
