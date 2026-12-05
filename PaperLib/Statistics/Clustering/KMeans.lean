module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import TauCeti.LinearAlgebra.AffineSpace.Centroid

/-!
# $K$-Means Clustering, Pythagorean Centroid Optimality, and Classification Accuracy

Finite-sample cluster partitions, within-cluster sum of squares (`clusterWCSS` and
`partitionWCSS`) over arbitrary real inner product spaces, the Pythagorean centroid identity and
unique centroid optimality built on Mathlib's `Finset.centroid` and TauCeti's
`Finset.centroid_vsub_eq_smul_sum_vsub`, Voronoi reassignment optimality, Lloyd one-step monotone
WCSS descent, and finite-sample classification accuracy and error-rate decompositions.

## Main declarations

- `Finset.sum_vsub_centroid`, `Finset.sum_sub_centroid`: zero-sum displacement identity around
  `Finset.centroid` on nonempty finite sets.
- `ProbabilityTheory.IsClusterPartition`: finite cluster partition predicate (`C.biUnion K = S`
  and `(C : Set α).PairwiseDisjoint K`).
- `ProbabilityTheory.clusterWCSS`, `ProbabilityTheory.clusterWCSS_eq_centroid_add`,
  `ProbabilityTheory.clusterWCSS_centroid_le`, `ProbabilityTheory.clusterWCSS_eq_centroid_iff`:
  cluster WCSS, Pythagorean centroid identity, and unique centroid optimality.
- `ProbabilityTheory.partitionWCSS`, `ProbabilityTheory.voronoiCluster`,
  `ProbabilityTheory.partitionWCSS_voronoiCluster_le`,
  `ProbabilityTheory.partitionWCSS_centroid_le`, `ProbabilityTheory.partitionWCSS_lloydStep_le`:
  partition objective, Voronoi clusters, and Lloyd one-step WCSS descent.
- `ProbabilityTheory.classificationAccuracy`, `ProbabilityTheory.classificationErrorRate`,
  `ProbabilityTheory.classificationAccuracy_add_classificationErrorRate`,
  `ProbabilityTheory.classificationAccuracy_eq_one_iff`,
  `ProbabilityTheory.classificationAccuracy_eq_sum_of_isClusterPartition`,
  `ProbabilityTheory.classificationErrorRate_eq_sum_of_isClusterPartition`: empirical
  classification accuracy, error rate, and cluster-partition decompositions.
-/

@[expose] public section

open scoped RealInnerProductSpace

namespace Finset

variable (k : Type*) {V P ι : Type*} [DivisionRing k] [CharZero k] [AddCommGroup V]
  [Module k V] [AddTorsor V P] {s : Finset ι}

/-- For a nonempty finite family of points in an affine space over a division ring of
characteristic zero, the displacements from the points to their centroid sum to zero. -/
theorem sum_vsub_centroid (hs : s.Nonempty) (p : ι → P) :
    ∑ i ∈ s, (p i -ᵥ s.centroid k p) = 0 := by
  have h0 := s.centroid_vsub_eq_smul_sum_vsub k (p := p) hs (s.centroid k p)
  rw [vsub_self, eq_comm, smul_eq_zero] at h0
  rcases h0 with hcard | hsum
  · exact absurd (inv_eq_zero.mp hcard) (Nat.cast_ne_zero.mpr hs.card_ne_zero)
  · exact hsum

/-- For a nonempty finite family of vectors in a module over a characteristic-zero division ring,
the deviations from the centroid sum to zero. -/
theorem sum_sub_centroid {E : Type*} [AddCommGroup E] [Module k E] (hs : s.Nonempty) (x : ι → E) :
    ∑ i ∈ s, (x i - s.centroid k x) = 0 := by
  simpa only [vsub_eq_sub] using s.sum_vsub_centroid k hs x
end Finset

namespace ProbabilityTheory

section ClusterPartition
variable {κ α : Type*} [DecidableEq κ]

/-- Predicate asserting that `K : α → Finset κ` partitions the finite set `S` across the cluster
labels `C`, i.e., `C.biUnion K = S` and `(C : Set α).PairwiseDisjoint K`. -/
def IsClusterPartition (S : Finset κ) (C : Finset α) (K : α → Finset κ) : Prop :=
  C.biUnion K = S ∧ (C : Set α).PairwiseDisjoint K

/-- Unfolding lemma for `ProbabilityTheory.IsClusterPartition`. -/
lemma isClusterPartition_def (S : Finset κ) (C : Finset α) (K : α → Finset κ) :
    IsClusterPartition S C K = (C.biUnion K = S ∧ (C : Set α).PairwiseDisjoint K) := rfl

/-- Characterization of `ProbabilityTheory.IsClusterPartition`. -/
@[simp, grind =]
lemma isClusterPartition_iff (S : Finset κ) (C : Finset α) (K : α → Finset κ) :
    IsClusterPartition S C K ↔ C.biUnion K = S ∧ (C : Set α).PairwiseDisjoint K := Iff.rfl

/-- Union identity of a cluster partition. -/
lemma IsClusterPartition.biUnion_eq {S : Finset κ} {C : Finset α} {K : α → Finset κ}
    (h : IsClusterPartition S C K) : C.biUnion K = S := h.1

/-- Pairwise disjointness of a cluster partition. -/
lemma IsClusterPartition.pairwiseDisjoint {S : Finset κ} {C : Finset α} {K : α → Finset κ}
    (h : IsClusterPartition S C K) : (C : Set α).PairwiseDisjoint K := h.2

/-- Every cluster `K c` (`c ∈ C`) of a cluster partition of `S` is a subset of `S`. -/
lemma IsClusterPartition.subset {S : Finset κ} {C : Finset α} {K : α → Finset κ}
    (h : IsClusterPartition S C K) {c : α} (hc : c ∈ C) : K c ⊆ S := by
  rw [← h.biUnion_eq]; exact Finset.subset_biUnion_of_mem K hc

/-- Distinct cluster labels in `C` index disjoint clusters. -/
lemma IsClusterPartition.disjoint {S : Finset κ} {C : Finset α} {K : α → Finset κ}
    (h : IsClusterPartition S C K) {c₁ c₂ : α} (hc₁ : c₁ ∈ C) (hc₂ : c₂ ∈ C) (hne : c₁ ≠ c₂) :
    Disjoint (K c₁) (K c₂) := h.pairwiseDisjoint hc₁ hc₂ hne

/-- Cardinalities of clusters in a partition sum to `S.card`. -/
theorem IsClusterPartition.card_sum {S : Finset κ} {C : Finset α} {K : α → Finset κ}
    (h : IsClusterPartition S C K) : ∑ c ∈ C, (K c).card = S.card := by
  rw [← Finset.card_biUnion h.pairwiseDisjoint, h.biUnion_eq]

/-- Summing any `AddCommMonoid`-valued function over `S` decomposes over a cluster partition. -/
theorem IsClusterPartition.sum_biUnion {S : Finset κ} {C : Finset α} {K : α → Finset κ}
    (h : IsClusterPartition S C K) {M : Type*} [AddCommMonoid M] (f : κ → M) :
    ∑ k ∈ S, f k = ∑ c ∈ C, ∑ k ∈ K c, f k := by
  rw [← h.biUnion_eq]; exact Finset.sum_biUnion h.pairwiseDisjoint

/-- Every element of `S` belongs to at least one cluster of any cluster partition of `S`. -/
theorem IsClusterPartition.exists_mem_of_mem {S : Finset κ} {C : Finset α} {K : α → Finset κ}
    (h : IsClusterPartition S C K) {k : κ} (hk : k ∈ S) : ∃ c ∈ C, k ∈ K c := by
  rw [← h.biUnion_eq, Finset.mem_biUnion] at hk; exact hk

/-- Every element of `S` belongs to a unique cluster in `C`. -/
theorem IsClusterPartition.existsUnique_mem_of_mem {S : Finset κ} {C : Finset α}
    {K : α → Finset κ} (h : IsClusterPartition S C K) {k : κ} (hk : k ∈ S) :
    ∃! c, c ∈ C ∧ k ∈ K c := by
  obtain ⟨c, hc, hkc⟩ := h.exists_mem_of_mem hk
  refine ⟨c, ⟨hc, hkc⟩, ?_⟩
  rintro c' ⟨hc', hkc'⟩; by_contra hne
  exact Finset.disjoint_left.mp (h.disjoint hc' hc hne) hkc' hkc

/-- The constant empty-cluster family partitions `∅` across any cluster index set `C`. -/
lemma isClusterPartition_empty (C : Finset α) :
    IsClusterPartition (∅ : Finset κ) C (fun _ ↦ ∅) := by
  rw [isClusterPartition_iff]
  exact ⟨by ext k; simp, fun _ _ _ _ _ ↦ by dsimp only [Function.onFun]; exact disjoint_bot_left⟩
end ClusterPartition

section ClusterWCSS
variable {κ E : Type*} [NormedAddCommGroup E]

/-- Within-cluster sum of squared distances $\sum_{k \in s} \|x_k - \mu\|^2$ around center
$\mu \in E$. -/
noncomputable def clusterWCSS (s : Finset κ) (x : κ → E) (μ : E) : ℝ :=
  ∑ k ∈ s, ‖x k - μ‖ ^ 2

/-- Unfolding lemma for `ProbabilityTheory.clusterWCSS`. -/
lemma clusterWCSS_def (s : Finset κ) (x : κ → E) :
    clusterWCSS s x = fun μ ↦ ∑ k ∈ s, ‖x k - μ‖ ^ 2 := rfl

/-- Pointwise evaluation of `ProbabilityTheory.clusterWCSS`. -/
@[simp, grind =]
lemma clusterWCSS_apply (s : Finset κ) (x : κ → E) (μ : E) :
    clusterWCSS s x μ = ∑ k ∈ s, ‖x k - μ‖ ^ 2 := rfl

/-- On an empty cluster, `ProbabilityTheory.clusterWCSS` vanishes. -/
lemma clusterWCSS_empty (x : κ → E) (μ : E) : clusterWCSS (∅ : Finset κ) x μ = 0 := by simp

/-- Nonnegativity of `ProbabilityTheory.clusterWCSS`. -/
lemma clusterWCSS_nonneg (s : Finset κ) (x : κ → E) (μ : E) : 0 ≤ clusterWCSS s x μ :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- `ProbabilityTheory.clusterWCSS s x μ = 0` holds if and only if every point in `s` equals
`μ`. -/
theorem clusterWCSS_eq_zero_iff (s : Finset κ) (x : κ → E) (μ : E) :
    clusterWCSS s x μ = 0 ↔ ∀ k ∈ s, x k = μ := by
  rw [clusterWCSS_apply, Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]
  refine ⟨fun h k hk ↦ ?_, fun h k hk ↦ by rw [h k hk, sub_self, norm_zero, zero_pow two_ne_zero]⟩
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (h k hk)))
end ClusterWCSS

section CentroidOptimality
variable {κ E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Pythagorean centroid identity**: for any nonempty finite cluster `s`, the WCSS around `μ`
splits orthogonally into the minimal WCSS around `s.centroid ℝ x` plus `#s * ‖s.centroid ℝ x - μ‖²`.
-/
theorem clusterWCSS_eq_centroid_add {s : Finset κ} (hs : s.Nonempty) (x : κ → E) (μ : E) :
    clusterWCSS s x μ =
      clusterWCSS s x (s.centroid ℝ x) + (s.card : ℝ) * ‖s.centroid ℝ x - μ‖ ^ 2 := by
  let c : E := s.centroid ℝ x
  have hexp : ∀ k ∈ s, ‖x k - μ‖ ^ 2 =
      ‖x k - c‖ ^ 2 + 2 * ⟪x k - c, c - μ⟫ + ‖c - μ‖ ^ 2 := fun k _ ↦ by
    rw [show x k - μ = (x k - c) + (c - μ) by abel]
    exact norm_add_sq_real (x k - c) (c - μ)
  have hcross : ∑ k ∈ s, ⟪x k - c, c - μ⟫ = 0 := by
    rw [← sum_inner, s.sum_sub_centroid ℝ hs x, inner_zero_left]
  simp only [clusterWCSS_apply]
  rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    hcross, mul_zero, add_zero, Finset.sum_const, nsmul_eq_mul]

/-- **Centroid optimality**: for every finite cluster `s` (including `s = ∅`), `s.centroid ℝ x`
minimizes `clusterWCSS s x μ` over all `μ : E`. -/
theorem clusterWCSS_centroid_le (s : Finset κ) (x : κ → E) (μ : E) :
    clusterWCSS s x (s.centroid ℝ x) ≤ clusterWCSS s x μ := by
  by_cases hs : s.Nonempty
  · rw [clusterWCSS_eq_centroid_add hs x μ]
    have hnn : 0 ≤ (s.card : ℝ) * ‖s.centroid ℝ x - μ‖ ^ 2 := by positivity
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty.mp hs, clusterWCSS_empty, clusterWCSS_empty]

/-- **Unique centroid optimality**: on any nonempty cluster `s`, `μ` achieves the centroid WCSS
if and only if `μ = s.centroid ℝ x`. -/
theorem clusterWCSS_eq_centroid_iff {s : Finset κ} (hs : s.Nonempty) (x : κ → E) (μ : E) :
    clusterWCSS s x μ = clusterWCSS s x (s.centroid ℝ x) ↔ μ = s.centroid ℝ x := by
  rw [clusterWCSS_eq_centroid_add hs x μ, add_eq_left, mul_eq_zero]
  have hcard : (s.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs.card_ne_zero
  constructor
  · rintro (h0 | hnorm)
    · exact absurd h0 hcard
    · exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm))).symm
  · intro hμ; right; rw [hμ, sub_self, norm_zero, zero_pow two_ne_zero]
end CentroidOptimality

section PartitionWCSSAndLloyd
variable {κ α E : Type*} [NormedAddCommGroup E]

/-- Total partition within-cluster sum of squares $\sum_{c \in C} \mathrm{WCSS}(K(c), x, \mu_c)$.
-/
noncomputable def partitionWCSS (C : Finset α) (K : α → Finset κ) (x : κ → E) (μ : α → E) : ℝ :=
  ∑ c ∈ C, clusterWCSS (K c) x (μ c)

/-- Unfolding lemma for `ProbabilityTheory.partitionWCSS`. -/
lemma partitionWCSS_def (C : Finset α) (K : α → Finset κ) (x : κ → E) :
    partitionWCSS C K x = fun μ ↦ ∑ c ∈ C, clusterWCSS (K c) x (μ c) := rfl

/-- Pointwise evaluation of `ProbabilityTheory.partitionWCSS`. -/
@[simp, grind =]
lemma partitionWCSS_apply (C : Finset α) (K : α → Finset κ) (x : κ → E) (μ : α → E) :
    partitionWCSS C K x μ = ∑ c ∈ C, clusterWCSS (K c) x (μ c) := rfl

/-- Nonnegativity of `ProbabilityTheory.partitionWCSS`. -/
lemma partitionWCSS_nonneg (C : Finset α) (K : α → Finset κ) (x : κ → E) (μ : α → E) :
    0 ≤ partitionWCSS C K x μ := Finset.sum_nonneg fun c _ ↦ clusterWCSS_nonneg (K c) x (μ c)

/-- On an empty cluster-label set, `ProbabilityTheory.partitionWCSS` vanishes. -/
lemma partitionWCSS_empty_clusters (K : α → Finset κ) (x : κ → E) (μ : α → E) :
    partitionWCSS (∅ : Finset α) K x μ = 0 := by simp

/-- Assignment cluster $\{k \in S : \mathrm{assign}(k) = c\}$ induced by a label assignment. -/
def voronoiCluster (S : Finset κ) (assign : κ → α) [DecidableEq α] (c : α) : Finset κ :=
  S.filter fun k ↦ assign k = c

/-- Unfolding lemma for `ProbabilityTheory.voronoiCluster`. -/
lemma voronoiCluster_def (S : Finset κ) (assign : κ → α) [DecidableEq α] :
    voronoiCluster S assign = fun c ↦ S.filter fun k ↦ assign k = c := rfl

/-- Pointwise evaluation of `ProbabilityTheory.voronoiCluster`. -/
@[simp, grind =]
lemma voronoiCluster_apply (S : Finset κ) (assign : κ → α) [DecidableEq α] (c : α) :
    voronoiCluster S assign c = S.filter fun k ↦ assign k = c := rfl

/-- Membership characterization for `ProbabilityTheory.voronoiCluster`. -/
lemma mem_voronoiCluster_iff (S : Finset κ) (assign : κ → α) [DecidableEq α] (c : α) (k : κ) :
    k ∈ voronoiCluster S assign c ↔ k ∈ S ∧ assign k = c := by simp [voronoiCluster_apply]

/-- Any assignment map sending `S` into `C` produces a valid `IsClusterPartition` via
`voronoiCluster`. -/
theorem isClusterPartition_voronoiCluster [DecidableEq κ] [DecidableEq α] {S : Finset κ}
    {C : Finset α} {assign : κ → α} (hassign : ∀ k ∈ S, assign k ∈ C) :
    IsClusterPartition S C (voronoiCluster S assign) := by
  refine ⟨Finset.ext fun k ↦ ?_, fun c₁ _ c₂ _ hne ↦ ?_⟩
  · simp only [Finset.mem_biUnion, mem_voronoiCluster_iff]
    exact ⟨fun ⟨_, _, hk, _⟩ ↦ hk, fun hk ↦ ⟨assign k, hassign k hk, hk, rfl⟩⟩
  · dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro k hk₁ hk₂
    rw [mem_voronoiCluster_iff] at hk₁ hk₂
    exact hne (hk₁.2.symm.trans hk₂.2)

/-- **Voronoi reassignment optimality**: assigning every point in `S` to a nearest representative in
`C` reduces (or preserves) `partitionWCSS` relative to any cluster partition `K` of `S`. -/
theorem partitionWCSS_voronoiCluster_le [DecidableEq κ] [DecidableEq α] {S : Finset κ}
    {C : Finset α} {K : α → Finset κ} (hK : IsClusterPartition S C K) {assign : κ → α}
    (hassign : ∀ k ∈ S, assign k ∈ C) (x : κ → E) (μ : α → E)
    (hvor : ∀ k ∈ S, ∀ c ∈ C, ‖x k - μ (assign k)‖ ≤ ‖x k - μ c‖) :
    partitionWCSS C (voronoiCluster S assign) x μ ≤ partitionWCSS C K x μ := by
  have hV := isClusterPartition_voronoiCluster hassign
  have hlhs : partitionWCSS C (voronoiCluster S assign) x μ = ∑ k ∈ S, ‖x k - μ (assign k)‖ ^ 2 :=
    calc partitionWCSS C (voronoiCluster S assign) x μ
        = ∑ c ∈ C, ∑ k ∈ voronoiCluster S assign c, ‖x k - μ c‖ ^ 2 := by
          simp [partitionWCSS_apply, clusterWCSS_apply]
      _ = ∑ c ∈ C, ∑ k ∈ voronoiCluster S assign c, ‖x k - μ (assign k)‖ ^ 2 := by
          refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun k hk ↦ ?_
          rw [(mem_voronoiCluster_iff S assign c k).mp hk |>.2]
      _ = ∑ k ∈ S, ‖x k - μ (assign k)‖ ^ 2 := (hV.sum_biUnion _).symm
  rw [hlhs, hK.sum_biUnion (fun k ↦ ‖x k - μ (assign k)‖ ^ 2), partitionWCSS_apply]
  refine Finset.sum_le_sum fun c hc ↦ ?_
  rw [clusterWCSS_apply]
  refine Finset.sum_le_sum fun k hk ↦ ?_
  exact sq_le_sq' (by linarith [norm_nonneg (x k - μ (assign k)), norm_nonneg (x k - μ c)])
    (hvor k (hK.subset hc hk) c hc)

end PartitionWCSSAndLloyd

section LloydDescent
variable {κ α E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Centroid update optimality**: replacing each representative `μ c` with the empirical centroid
`(K' c).centroid ℝ x` minimizes `partitionWCSS` for any fixed cluster family `K'`. -/
theorem partitionWCSS_centroid_le
    (C : Finset α) (K' : α → Finset κ) (x : κ → E) (μ : α → E) :
    partitionWCSS C K' x (fun c ↦ (K' c).centroid ℝ x) ≤ partitionWCSS C K' x μ := by
  simp only [partitionWCSS_apply]
  exact Finset.sum_le_sum fun c _ ↦ clusterWCSS_centroid_le (K' c) x (μ c)

/-- **Lloyd one-step WCSS descent theorem**: alternating Voronoi assignment followed by empirical
centroid updates monotonically decreases (never increases) `partitionWCSS`. -/
theorem partitionWCSS_lloydStep_le
    [DecidableEq κ] [DecidableEq α] {S : Finset κ} {C : Finset α} {K : α → Finset κ}
    (hK : IsClusterPartition S C K) {assign : κ → α} (hassign : ∀ k ∈ S, assign k ∈ C)
    (x : κ → E) (μ : α → E) (hvor : ∀ k ∈ S, ∀ c ∈ C, ‖x k - μ (assign k)‖ ≤ ‖x k - μ c‖) :
    partitionWCSS C (voronoiCluster S assign) x
      (fun c ↦ (voronoiCluster S assign c).centroid ℝ x) ≤ partitionWCSS C K x μ :=
  (partitionWCSS_centroid_le C (voronoiCluster S assign) x μ).trans
    (partitionWCSS_voronoiCluster_le hK hassign x μ hvor)
end LloydDescent

section ClassificationAccuracy
variable {κ α β : Type*}

/-- Empirical classification accuracy $|\{k \in S : \mathrm{pred}(k) = \mathrm{truth}(k)\}| / |S|$,
returning $0$ when $S = \emptyset$ by totalized division. -/
noncomputable def classificationAccuracy (S : Finset κ) (pred truth : κ → β)
    [DecidableEq β] : ℝ :=
  ((S.filter fun k ↦ pred k = truth k).card : ℝ) / (S.card : ℝ)

/-- Unfolding lemma for `ProbabilityTheory.classificationAccuracy`. -/
lemma classificationAccuracy_def (S : Finset κ) (pred truth : κ → β) [DecidableEq β] :
    classificationAccuracy S pred truth =
      ((S.filter fun k ↦ pred k = truth k).card : ℝ) / (S.card : ℝ) := rfl

/-- Pointwise evaluation of `ProbabilityTheory.classificationAccuracy`. -/
@[simp, grind =]
lemma classificationAccuracy_apply (S : Finset κ) (pred truth : κ → β) [DecidableEq β] :
    classificationAccuracy S pred truth =
      ((S.filter fun k ↦ pred k = truth k).card : ℝ) / (S.card : ℝ) := rfl

/-- Empirical classification error rate $|\{k \in S : \mathrm{pred}(k) \ne \mathrm{truth}(k)\}| /
|S|$, returning $0$ when $S = \emptyset$ by totalized division. -/
noncomputable def classificationErrorRate (S : Finset κ) (pred truth : κ → β)
    [DecidableEq β] : ℝ :=
  ((S.filter fun k ↦ pred k ≠ truth k).card : ℝ) / (S.card : ℝ)

/-- Unfolding lemma for `ProbabilityTheory.classificationErrorRate`. -/
lemma classificationErrorRate_def (S : Finset κ) (pred truth : κ → β) [DecidableEq β] :
    classificationErrorRate S pred truth =
      ((S.filter fun k ↦ pred k ≠ truth k).card : ℝ) / (S.card : ℝ) := rfl

/-- Pointwise evaluation of `ProbabilityTheory.classificationErrorRate`. -/
@[simp, grind =]
lemma classificationErrorRate_apply (S : Finset κ) (pred truth : κ → β) [DecidableEq β] :
    classificationErrorRate S pred truth =
      ((S.filter fun k ↦ pred k ≠ truth k).card : ℝ) / (S.card : ℝ) := rfl

private lemma card_filter_div_le_one (S : Finset κ) (P : κ → Prop) [DecidablePred P] :
    ((S.filter P).card : ℝ) / (S.card : ℝ) ≤ 1 := by
  by_cases hS : S.card = 0
  · simp [hS]
  · rw [div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hS))]
    exact Nat.cast_le.mpr (Finset.card_filter_le _ _)

/-- On an empty sample set, `ProbabilityTheory.classificationAccuracy` vanishes. -/
lemma classificationAccuracy_empty (pred truth : κ → β) [DecidableEq β] :
    classificationAccuracy (∅ : Finset κ) pred truth = 0 := by simp

/-- On an empty sample set, `ProbabilityTheory.classificationErrorRate` vanishes. -/
lemma classificationErrorRate_empty (pred truth : κ → β) [DecidableEq β] :
    classificationErrorRate (∅ : Finset κ) pred truth = 0 := by simp

/-- Nonnegativity of `ProbabilityTheory.classificationAccuracy`. -/
lemma classificationAccuracy_nonneg (S : Finset κ) (pred truth : κ → β) [DecidableEq β] :
    0 ≤ classificationAccuracy S pred truth := by rw [classificationAccuracy_apply]; positivity

/-- Upper bound `classificationAccuracy S pred truth ≤ 1`. -/
lemma classificationAccuracy_le_one (S : Finset κ) (pred truth : κ → β) [DecidableEq β] :
    classificationAccuracy S pred truth ≤ 1 := card_filter_div_le_one S _

/-- Nonnegativity of `ProbabilityTheory.classificationErrorRate`. -/
lemma classificationErrorRate_nonneg (S : Finset κ) (pred truth : κ → β) [DecidableEq β] :
    0 ≤ classificationErrorRate S pred truth := by rw [classificationErrorRate_apply]; positivity

/-- Upper bound `classificationErrorRate S pred truth ≤ 1`. -/
lemma classificationErrorRate_le_one (S : Finset κ) (pred truth : κ → β) [DecidableEq β] :
    classificationErrorRate S pred truth ≤ 1 := card_filter_div_le_one S _

/-- On any nonempty finite sample `S`, classification accuracy and error rate sum to $1$. -/
theorem classificationAccuracy_add_classificationErrorRate {S : Finset κ} (hS : S.Nonempty)
    (pred truth : κ → β) [DecidableEq β] :
    classificationAccuracy S pred truth + classificationErrorRate S pred truth = 1 := by
  have hcard : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hS.card_ne_zero
  simp only [classificationAccuracy_apply, classificationErrorRate_apply, ← add_div]
  have hsum : (S.filter fun k ↦ pred k = truth k).card +
      (S.filter fun k ↦ pred k ≠ truth k).card = S.card := by
    simpa only [ne_eq] using Finset.card_filter_add_card_filter_not (fun k ↦ pred k = truth k)
  rw [← Nat.cast_add, hsum, div_self hcard]

/-- On any nonempty sample `S`, classification accuracy is $1$ iff `pred` and `truth` agree on
all of `S`. -/
theorem classificationAccuracy_eq_one_iff {S : Finset κ} (hS : S.Nonempty) (pred truth : κ → β)
    [DecidableEq β] :
    classificationAccuracy S pred truth = 1 ↔ ∀ k ∈ S, pred k = truth k := by
  have hcard : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hS.card_ne_zero
  rw [classificationAccuracy_apply, div_eq_one_iff_eq hcard, Nat.cast_inj,
    Finset.card_filter_eq_iff]

/-- On any nonempty sample `S`, classification error rate is $0$ iff `pred` and `truth` agree on
all of `S`. -/
theorem classificationErrorRate_eq_zero_iff {S : Finset κ} (hS : S.Nonempty) (pred truth : κ → β)
    [DecidableEq β] :
    classificationErrorRate S pred truth = 0 ↔ ∀ k ∈ S, pred k = truth k := by
  have hsum := classificationAccuracy_add_classificationErrorRate hS pred truth
  rw [← classificationAccuracy_eq_one_iff hS pred truth]; constructor <;> intro h <;> linarith

private lemma card_filter_eq_sum_of_isClusterPartition [DecidableEq κ] {S : Finset κ}
    {C : Finset α} {K : α → Finset κ} (hK : IsClusterPartition S C K) (P : κ → Prop)
    [DecidablePred P] :
    (S.filter P).card = ∑ c ∈ C, ((K c).filter P).card := by
  rw [← hK.biUnion_eq, Finset.filter_biUnion]
  exact Finset.card_biUnion fun c₁ hc₁ c₂ hc₂ hne ↦
    (hK.disjoint hc₁ hc₂ hne).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)

private lemma sum_weighted_card_filter_div [DecidableEq κ] {S : Finset κ} {C : Finset α}
    {K : α → Finset κ} (hK : IsClusterPartition S C K) (P : κ → Prop) [DecidablePred P] :
    ((S.filter P).card : ℝ) / (S.card : ℝ) =
      ∑ c ∈ C, ((K c).card : ℝ) / (S.card : ℝ) *
        (((K c).filter P).card : ℝ) / ((K c).card : ℝ) := by
  rw [card_filter_eq_sum_of_isClusterPartition hK P, Nat.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  by_cases hkc : (K c).card = 0
  · have hfilt : ((K c).filter P).card = 0 :=
      Nat.eq_zero_of_le_zero ((Finset.card_filter_le _ _).trans_eq hkc)
    simp [hkc, hfilt]
  · have hkcR : ((K c).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hkc
    field_simp [hkcR]

/-- Over any cluster partition `IsClusterPartition S C K`, empirical classification accuracy
decomposes as the cluster-size weighted sum of per-cluster accuracies. -/
theorem classificationAccuracy_eq_sum_of_isClusterPartition [DecidableEq κ] {S : Finset κ}
    {C : Finset α} {K : α → Finset κ} (hK : IsClusterPartition S C K) (pred truth : κ → β)
    [DecidableEq β] :
    classificationAccuracy S pred truth =
      ∑ c ∈ C, ((K c).card : ℝ) / (S.card : ℝ) * classificationAccuracy (K c) pred truth := by
  simp only [classificationAccuracy_apply]
  simpa only [mul_div_assoc] using sum_weighted_card_filter_div hK (fun k ↦ pred k = truth k)

/-- Over any cluster partition `IsClusterPartition S C K`, empirical classification error rate
decomposes as the cluster-size weighted sum of per-cluster error rates. -/
theorem classificationErrorRate_eq_sum_of_isClusterPartition [DecidableEq κ] {S : Finset κ}
    {C : Finset α} {K : α → Finset κ} (hK : IsClusterPartition S C K) (pred truth : κ → β)
    [DecidableEq β] :
    classificationErrorRate S pred truth =
      ∑ c ∈ C, ((K c).card : ℝ) / (S.card : ℝ) * classificationErrorRate (K c) pred truth := by
  simp only [classificationErrorRate_apply]
  simpa only [mul_div_assoc] using sum_weighted_card_filter_div hK (fun k ↦ pred k ≠ truth k)
end ClassificationAccuracy

section Witnesses
/-- Non-vacuity witness exhibiting a nontrivial cluster partition on `Fin 2`. -/
theorem exists_nontrivial_isClusterPartition :
    ∃ (S C : Finset (Fin 2)) (K : Fin 2 → Finset (Fin 2)),
      S.Nonempty ∧ C.Nonempty ∧ IsClusterPartition S C K :=
  ⟨Finset.univ, Finset.univ, fun c ↦ {c}, Finset.univ_nonempty, Finset.univ_nonempty,
    ⟨by ext k; simp, fun _ _ _ _ hne ↦ Finset.disjoint_singleton.mpr hne⟩⟩

/-- Negative witness on `Fin 2` exhibiting overlapping clusters failing `IsClusterPartition`. -/
theorem exists_nontrivial_not_isClusterPartition :
    ∃ (S C : Finset (Fin 2)) (K : Fin 2 → Finset (Fin 2)),
      S.Nonempty ∧ C.Nonempty ∧ ¬ IsClusterPartition S C K := by
  refine ⟨Finset.univ, Finset.univ, fun _ ↦ Finset.univ, Finset.univ_nonempty,
    Finset.univ_nonempty, fun h ↦ ?_⟩
  have hdisj := h.disjoint (Finset.mem_univ 0) (Finset.mem_univ 1) (by decide)
  exact Finset.disjoint_left.mp hdisj (Finset.mem_univ 0) (Finset.mem_univ 0)

/-- Non-vacuity witness on `Fin 2 → ℝ` showing the empirical centroid strictly beats a non-optimal
center in `clusterWCSS`. -/
theorem exists_nontrivial_clusterWCSS_strict_centroid :
    ∃ (S : Finset (Fin 2)) (x : Fin 2 → ℝ) (μ : ℝ),
      S.Nonempty ∧ clusterWCSS S x (S.centroid ℝ x) < clusterWCSS S x μ := by
  refine ⟨Finset.univ, ![0, 2], 0, Finset.univ_nonempty, ?_⟩
  have hc : (Finset.univ : Finset (Fin 2)).centroid ℝ ![(0 : ℝ), 2] = 1 := by
    rw [Finset.centroid_pair_fin]
    simp [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [hc, clusterWCSS_apply, clusterWCSS_apply, Fin.sum_univ_two, Fin.sum_univ_two]
  norm_num

/-- Sharpness witness on `ℝ`: on the empty cluster `∅`, uniqueness of the WCSS minimizer fails. -/
theorem exists_clusterWCSS_empty_nonunique :
    ∃ (x : Fin 2 → ℝ) (μ : ℝ),
      μ ≠ (∅ : Finset (Fin 2)).centroid ℝ x ∧
        clusterWCSS (∅ : Finset (Fin 2)) x μ =
          clusterWCSS (∅ : Finset (Fin 2)) x ((∅ : Finset (Fin 2)).centroid ℝ x) :=
  ⟨![0, 2], (∅ : Finset (Fin 2)).centroid ℝ ![0, 2] + 1, by linarith, by simp⟩

/-- Witness on `Fin 2` exhibiting imperfect classification accuracy `1 / 2` and error rate `1 / 2`.
-/
theorem exists_nontrivial_classificationAccuracy_partial :
    ∃ (S : Finset (Fin 2)) (pred truth : Fin 2 → Bool),
      S.Nonempty ∧ classificationAccuracy S pred truth = 1 / 2 ∧
        classificationErrorRate S pred truth = 1 / 2 := by
  refine ⟨Finset.univ, ![true, false], ![true, true], Finset.univ_nonempty, ?_, ?_⟩
  · have hfilt : (Finset.univ.filter fun k : Fin 2 ↦ ![true, false] k = ![true, true] k) = {0} :=
      by ext i; fin_cases i <;> simp
    rw [classificationAccuracy_apply, hfilt]; norm_num
  · have hfilt : (Finset.univ.filter fun k : Fin 2 ↦ ![true, false] k ≠ ![true, true] k) = {1} :=
      by ext i; fin_cases i <;> simp
    rw [classificationErrorRate_apply, hfilt]; norm_num

/-- Positive witness on `Fin 2` exhibiting exact classification accuracy `1` and error rate `0`. -/
theorem exists_nontrivial_classificationAccuracy_eq_one :
    ∃ (S : Finset (Fin 2)) (pred truth : Fin 2 → Bool),
      S.Nonempty ∧ classificationAccuracy S pred truth = 1 ∧
        classificationErrorRate S pred truth = 0 :=
  ⟨Finset.univ, ![true, false], ![true, false], Finset.univ_nonempty,
    (classificationAccuracy_eq_one_iff Finset.univ_nonempty _ _).mpr fun _ _ ↦ rfl,
    (classificationErrorRate_eq_zero_iff Finset.univ_nonempty _ _).mpr fun _ _ ↦ rfl⟩
end Witnesses

end ProbabilityTheory
