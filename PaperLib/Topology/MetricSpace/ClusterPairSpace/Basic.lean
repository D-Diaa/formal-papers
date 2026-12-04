module

public import PaperLib.Topology.MetricSpace.QuasiMetric.Plasticity
public import Mathlib.Data.Set.Card
public import Mathlib.Topology.MetricSpace.Closeds

import PaperLib.Topology.Hyperspace.HausdorffContinuity
import PaperLib.Topology.MetricSpace.Plastic.Basic
import Mathlib.Basic.Denumerable
import Mathlib.Tactic.FinCases

/-!
# Hyperspace Pushforwards, Hausdorff Closed Balls, and the Cluster-Pair Counterexample

This module develops hyperspace functoriality, closed-ball cardinality bounds, and Hausdorff-ball
characterizations for metric plasticity, together with Vitturi's counterexample showing that
plasticity of a metric space $X$ does not in general imply plasticity of its hyperspace
$\mathcal{K}(X)$ of nonempty compact subsets:

- **Hyperspace pushforwards and Hausdorff closed balls**: nonexpansive maps induce nonexpansive
  pushforwards on `TopologicalSpace.NonemptyCompacts`, isometric equivalences $X \simeq_i Y$
  induce isometric equivalences $\mathcal{K}(X) \simeq_i \mathcal{K}(Y)$
  (`PaperLib.TopologicalSpace.NonemptyCompacts.mapIsometryEquiv`), bijective isometries push
  forward to bijective isometries, and Hausdorff closed balls $\mathrm{dist}(A, U) \le r$
  ($r \ge 0$) are characterized by $U \subseteq \bigcup_{a \in A} \overline{B}(a, r)$ together
  with $U \cap \overline{B}(a, r) \ne \emptyset$ for all $a \in A$.
- **Closed-ball inclusion and cardinality bounds**: under a nonexpansive self-map, images of closed
  balls are contained in closed balls around image points, and under a nonexpansive injection,
  closed-ball cardinalities do not decrease.
- **Plasticity of hyperspaces of totally bounded spaces**: if $X$ is totally bounded (in
  particular, compact or finite), then `TopologicalSpace.NonemptyCompacts X` is plastic.
- **The cluster-pair metric space and Vitturi's counterexample**: the countable uniformly discrete
  cluster-pair metric space `PaperLib.Metric.ClusterPairSpace` ($X_2 = \mathbb{N} \times \{0, 1\}$
  with within-cluster distance $1$ and cross-cluster distance $2$) satisfies
  `Metric.IsPlastic PaperLib.Metric.ClusterPairSpace`, whereas
  `¬ Metric.IsPlastic (NonemptyCompacts PaperLib.Metric.ClusterPairSpace)` via a bijective
  nonexpansive shift on one- and two-cluster subsets that collapses a distance-$2$ pair to
  distance $1$.

All results are proved unconditionally under standard Lean axioms.

## Main definitions

- `PaperLib.TopologicalSpace.NonemptyCompacts.mapIsometryEquiv`: isometric equivalence
  $\mathcal{K}(X) \simeq_i \mathcal{K}(Y)$ induced by $X \simeq_i Y$.
- `PaperLib.Metric.ClusterPairSpace`, `PaperLib.Metric.ClusterPairSpace.equivProd`,
  `PaperLib.Metric.ClusterPairSpace.cluster`, `PaperLib.Metric.ClusterPairSpace.clusterProj`,
  `PaperLib.Metric.ClusterPairSpace.clusterProjSet`: the cluster-pair metric space $X_2$, its
  two-point clusters $C_n$, and cluster projections.

## Main results

- `PaperLib.TopologicalSpace.NonemptyCompacts.dist_map_le_of_nonexpansive`,
  `PaperLib.TopologicalSpace.NonemptyCompacts.bijective_map_of_isometry`: functoriality of
  `TopologicalSpace.NonemptyCompacts.map` under nonexpansive maps and bijective isometries.
- `PaperLib.TopologicalSpace.NonemptyCompacts.dist_le_iff_closedBall`,
  `PaperLib.TopologicalSpace.NonemptyCompacts.mem_closedBall_iff`: closed-ball characterization of
  Hausdorff distance bounds on `TopologicalSpace.NonemptyCompacts`.
- `PaperLib.Metric.image_closedBall_subset_of_nonexpansive`,
  `PaperLib.Metric.encard_closedBall_le_of_nonexpansive_injective`,
  `PaperLib.Metric.finite_closedBall_of_nonexpansive_injective`,
  `PaperLib.Metric.ncard_closedBall_le_of_nonexpansive_injective`,
  `PaperLib.Metric.image_closedBall_eq_of_nonexpansive_injective`: closed-ball inclusion and
  cardinality bounds under nonexpansive maps and injections.
- `PaperLib.Metric.isPlastic_nonemptyCompacts_of_totallyBounded`,
  `PaperLib.Metric.isPlastic_nonemptyCompacts_of_compactSpace`,
  `PaperLib.Metric.isPlastic_nonemptyCompacts_of_finite`: plasticity of hyperspaces of totally
  bounded, compact, and finite metric spaces.
- `PaperLib.Metric.ClusterPairSpace.nonexpansive_iff_maps_clusters_into`,
  `PaperLib.Metric.ClusterPairSpace.isometry_iff_maps_clusters_onto`: cluster characterizations of
  nonexpansive bijections and bijective isometries on `PaperLib.Metric.ClusterPairSpace`.
- `PaperLib.Metric.ClusterPairSpace.isPlastic`: plasticity of `PaperLib.Metric.ClusterPairSpace`.
- `PaperLib.Metric.ClusterPairSpace.dist_nonemptyCompacts_eq_one`,
  `PaperLib.Metric.ClusterPairSpace.dist_nonemptyCompacts_eq_two`,
  `PaperLib.Metric.ClusterPairSpace.dist_nonemptyCompacts`,
  `PaperLib.Metric.ClusterPairSpace.not_isPlastic_nonemptyCompacts`: explicit three-valued
  Hausdorff distance on `NonemptyCompacts PaperLib.Metric.ClusterPairSpace` and non-plasticity of
  the hyperspace.

## References

- H. Freudenthal and W. Hurewicz, *Dehnungen, Verkürzungen, Isometrien*, Fundamenta Mathematicae
  26 (1936), 120–122.
- C. S. Hida, *Plasticity in graph metric spaces and their hyperspaces*, arXiv:2609.39593 (2026)
  (recording Vitturi's cluster-pair hyperspace counterexample).
-/

public section

open Function Metric Set TopologicalSpace

namespace PaperLib

/-! ### Hyperspace Pushforwards and Closed-Ball Characterization -/

namespace TopologicalSpace.NonemptyCompacts

/-- Every nonexpansive map $g : X \to Y$ between metric spaces induces a nonexpansive pushforward
`NonemptyCompacts X → NonemptyCompacts Y`. -/
theorem dist_map_le_of_nonexpansive {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    {g : X → Y} (hne : ∀ x y, dist (g x) (g y) ≤ dist x y)
    (hg : Continuous g := (LipschitzWith.mk_one hne).continuous)
    (A B : NonemptyCompacts X) :
    dist (A.map g hg) (B.map g hg) ≤ dist A B := by
  rw [TopologicalSpace.NonemptyCompacts.dist_le_iff_exists dist_nonneg]
  refine ⟨fun x hx ↦ ?_, fun y hy ↦ ?_⟩
  · obtain ⟨a, ha, rfl⟩ := hx
    obtain ⟨b, hb, hdist⟩ := TopologicalSpace.NonemptyCompacts.exists_mem_dist_le A B ha
    exact ⟨g b, Set.mem_image_of_mem g hb, (hne a b).trans hdist⟩
  · obtain ⟨b, hb, rfl⟩ := hy
    obtain ⟨a, ha, hdist⟩ := TopologicalSpace.NonemptyCompacts.exists_mem_dist_le B A hb
    exact ⟨g a, Set.mem_image_of_mem g ha,
      (hne a b).trans (by simpa [dist_comm] using hdist)⟩

/-- Isometric equivalence on `NonemptyCompacts` induced by an isometric equivalence $X \simeq_i Y$.
-/
@[expose]
noncomputable def mapIsometryEquiv {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (e : X ≃ᵢ Y) : NonemptyCompacts X ≃ᵢ NonemptyCompacts Y where
  toFun A := A.map e e.continuous
  invFun B := B.map e.symm e.symm.continuous
  left_inv A := by ext x; simp
  right_inv B := by ext y; simp
  isometry_toFun := fun _ _ ↦ Metric.hausdorffEDist_image e.isometry

theorem mapIsometryEquiv_def {X Y : Type*} [MetricSpace X] [MetricSpace Y] (e : X ≃ᵢ Y) :
    (mapIsometryEquiv e : NonemptyCompacts X → NonemptyCompacts Y) =
      NonemptyCompacts.map e e.continuous := rfl

@[simp]
theorem mapIsometryEquiv_apply {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (e : X ≃ᵢ Y) (A : NonemptyCompacts X) :
    mapIsometryEquiv e A = A.map e e.continuous := rfl

@[simp]
theorem coe_mapIsometryEquiv {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (e : X ≃ᵢ Y) (A : NonemptyCompacts X) :
    (mapIsometryEquiv e A : Set Y) = e '' (A : Set X) := rfl

@[simp]
theorem mapIsometryEquiv_symm {X Y : Type*} [MetricSpace X] [MetricSpace Y] (e : X ≃ᵢ Y) :
    (mapIsometryEquiv e).symm = mapIsometryEquiv e.symm := rfl

/-- If $g : X \to Y$ is a bijective isometry between metric spaces, then the induced pushforward on
`NonemptyCompacts` is a bijective isometry. -/
theorem bijective_map_of_isometry {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    {g : X → Y} (hiso : Isometry g) (hbij : Function.Bijective g)
    (hg : Continuous g := hiso.continuous) :
    Function.Bijective (NonemptyCompacts.map g hg) ∧ Isometry (NonemptyCompacts.map g hg) := by
  let e : X ≃ᵢ Y := ⟨Equiv.ofBijective g hbij, hiso⟩
  have heq : NonemptyCompacts.map g hg = ⇑(mapIsometryEquiv e) := by
    ext A y
    change y ∈ g '' (A : Set X) ↔ y ∈ (Equiv.ofBijective g hbij) '' (A : Set X)
    simp
  rw [heq]
  exact ⟨(mapIsometryEquiv e).bijective, (mapIsometryEquiv e).isometry⟩

/-- Characterization of Hausdorff distance bounds on `NonemptyCompacts X`: for $r \ge 0$,
$\mathrm{dist}(A, U) \le r$ holds if and only if $U \subseteq \bigcup_{a \in A} \overline{B}(a, r)$
and $U \cap \overline{B}(a, r) \ne \emptyset$ for every $a \in A$. -/
theorem dist_le_iff_closedBall {X : Type*} [MetricSpace X]
    {A U : NonemptyCompacts X} {r : ℝ} (hr : 0 ≤ r) :
    dist A U ≤ r ↔
      (U : Set X) ⊆ (⋃ a ∈ (A : Set X), Metric.closedBall a r) ∧
        ∀ a ∈ (A : Set X), ((U : Set X) ∩ Metric.closedBall a r).Nonempty := by
  rw [TopologicalSpace.NonemptyCompacts.dist_le_iff_exists hr]
  refine ⟨fun ⟨hAU, hUA⟩ ↦ ⟨fun u hu ↦ ?_, fun a ha ↦ ?_⟩,
    fun ⟨hU, hA⟩ ↦ ⟨fun a ha ↦ ?_, fun u hu ↦ ?_⟩⟩
  · obtain ⟨a, ha, hua⟩ := hUA u hu
    exact Set.mem_biUnion ha (Metric.mem_closedBall.mpr (by rwa [dist_comm]))
  · obtain ⟨u, hu, hau⟩ := hAU a ha
    exact ⟨u, hu, Metric.mem_closedBall.mpr (by rwa [dist_comm])⟩
  · obtain ⟨u, hu, hua⟩ := hA a ha
    exact ⟨u, hu, by simpa [Metric.mem_closedBall, dist_comm] using hua⟩
  · obtain ⟨a, ha, hua⟩ := Set.mem_iUnion₂.mp (hU hu)
    exact ⟨a, ha, by simpa [Metric.mem_closedBall, dist_comm] using hua⟩

/-- Closed-ball membership in `NonemptyCompacts X`: for $r \ge 0$, $U \in \overline{B}(A, r)$ if
and only if $U \subseteq \bigcup_{a \in A} \overline{B}(a, r)$ and
$U \cap \overline{B}(a, r) \ne \emptyset$ for every $a \in A$. -/
theorem mem_closedBall_iff {X : Type*} [MetricSpace X]
    {A U : NonemptyCompacts X} {r : ℝ} (hr : 0 ≤ r) :
    U ∈ Metric.closedBall A r ↔
      (U : Set X) ⊆ (⋃ a ∈ (A : Set X), Metric.closedBall a r) ∧
        ∀ a ∈ (A : Set X), ((U : Set X) ∩ Metric.closedBall a r).Nonempty := by
  rw [Metric.mem_closedBall, dist_comm, dist_le_iff_closedBall hr]

end TopologicalSpace.NonemptyCompacts

/-! ### Closed Balls Under Nonexpansive Injections and Totally Bounded Hyperspaces -/

namespace Metric

/-- A nonexpansive self-map sends every closed ball $\overline{B}(x, r)$ into
$\overline{B}(f(x), r)$. -/
theorem image_closedBall_subset_of_nonexpansive {X : Type*} [PseudoMetricSpace X]
    {f : X → X} (hne : ∀ x y, dist (f x) (f y) ≤ dist x y) (x : X) (r : ℝ) :
    f '' Metric.closedBall x r ⊆ Metric.closedBall (f x) r := by
  rintro _ ⟨y, hy, rfl⟩
  rw [Metric.mem_closedBall] at hy ⊢
  exact (hne y x).trans hy

/-- Under a nonexpansive injection $f : X \to X$, the extended cardinality of every closed ball
does not decrease: $|\overline{B}(x, r)| \le |\overline{B}(f(x), r)|$. -/
theorem encard_closedBall_le_of_nonexpansive_injective {X : Type*} [PseudoMetricSpace X]
    {f : X → X} (hne : ∀ x y, dist (f x) (f y) ≤ dist x y) (hinj : Function.Injective f)
    (x : X) (r : ℝ) :
    (Metric.closedBall x r).encard ≤ (Metric.closedBall (f x) r).encard := by
  rw [← hinj.encard_image]
  exact Set.encard_le_encard (image_closedBall_subset_of_nonexpansive hne x r)

/-- If $f : X \to X$ is a nonexpansive injection and $\overline{B}(f(x), r)$ is finite, then
$\overline{B}(x, r)$ is also finite. -/
theorem finite_closedBall_of_nonexpansive_injective {X : Type*} [PseudoMetricSpace X]
    {f : X → X} (hne : ∀ x y, dist (f x) (f y) ≤ dist x y) (hinj : Function.Injective f)
    {x : X} {r : ℝ} (hfin : (Metric.closedBall (f x) r).Finite) :
    (Metric.closedBall x r).Finite :=
  (hfin.subset (image_closedBall_subset_of_nonexpansive hne x r)).of_finite_image hinj.injOn

/-- Under a nonexpansive injection $f : X \to X$, if $\overline{B}(f(x), r)$ is finite, then the
natural cardinality satisfies $|\overline{B}(x, r)| \le |\overline{B}(f(x), r)|$. -/
theorem ncard_closedBall_le_of_nonexpansive_injective {X : Type*} [PseudoMetricSpace X]
    {f : X → X} (hne : ∀ x y, dist (f x) (f y) ≤ dist x y) (hinj : Function.Injective f)
    {x : X} {r : ℝ} (hfin : (Metric.closedBall (f x) r).Finite) :
    (Metric.closedBall x r).ncard ≤ (Metric.closedBall (f x) r).ncard := by
  rw [← Set.ncard_image_of_injective _ hinj]
  exact Set.ncard_le_ncard (image_closedBall_subset_of_nonexpansive hne x r) hfin

/-- If $f : X \to X$ is a nonexpansive injection, $\overline{B}(f(x), r)$ is finite, and
$|\overline{B}(f(x), r)| \le |\overline{B}(x, r)|$, then $f$ maps $\overline{B}(x, r)$ onto
$\overline{B}(f(x), r)$. -/
theorem image_closedBall_eq_of_nonexpansive_injective {X : Type*} [PseudoMetricSpace X]
    {f : X → X} (hne : ∀ x y, dist (f x) (f y) ≤ dist x y) (hinj : Function.Injective f)
    {x : X} {r : ℝ} (hfin : (Metric.closedBall (f x) r).Finite)
    (hcard : (Metric.closedBall (f x) r).ncard ≤ (Metric.closedBall x r).ncard) :
    f '' Metric.closedBall x r = Metric.closedBall (f x) r :=
  Set.eq_of_subset_of_ncard_le (image_closedBall_subset_of_nonexpansive hne x r)
    (by rwa [Set.ncard_image_of_injective _ hinj]) hfin

/-- If $X$ is a totally bounded metric space, then its hyperspace `NonemptyCompacts X` equipped with
the Hausdorff metric is plastic. -/
theorem isPlastic_nonemptyCompacts_of_totallyBounded {X : Type*} [MetricSpace X]
    (htb : TotallyBounded (Set.univ : Set X)) : PaperLib.Metric.IsPlastic (NonemptyCompacts X) :=
  PaperLib.Metric.IsPlastic.of_totallyBounded
    (by simpa using NonemptyCompacts.totallyBounded_subsets_of_totallyBounded htb)

/-- If $X$ is a compact metric space, then its hyperspace `NonemptyCompacts X` is plastic. -/
theorem isPlastic_nonemptyCompacts_of_compactSpace {X : Type*} [MetricSpace X] [CompactSpace X] :
    PaperLib.Metric.IsPlastic (NonemptyCompacts X) :=
  isPlastic_nonemptyCompacts_of_totallyBounded isCompact_univ.totallyBounded

/-- If $X$ is a finite metric space, then its hyperspace `NonemptyCompacts X` is plastic. -/
theorem isPlastic_nonemptyCompacts_of_finite {X : Type*} [MetricSpace X] [Finite X] :
    PaperLib.Metric.IsPlastic (NonemptyCompacts X) :=
  isPlastic_nonemptyCompacts_of_totallyBounded Set.finite_univ.totallyBounded

/-! ### The Cluster-Pair Metric Space and Vitturi's Hyperspace Counterexample -/

/-- The countable uniformly discrete space $X_2 = \mathbb{N} \times \{0, 1\}$ whose points form
two-point clusters at distance $1$, with distinct clusters at distance $2$. -/
@[ext]
structure ClusterPairSpace where
  /-- Natural-number index of the cluster containing the point. -/
  fst : ℕ
  /-- Binary coordinate within the two-point cluster. -/
  snd : Fin 2
  deriving DecidableEq

instance instInhabitedClusterPairSpace : Inhabited ClusterPairSpace := ⟨⟨0, 0⟩⟩

instance instInfiniteClusterPairSpace : Infinite ClusterPairSpace :=
  Infinite.of_injective (fun n : ℕ ↦ (⟨n, 0⟩ : ClusterPairSpace))
    (fun _ _ h ↦ congrArg ClusterPairSpace.fst h)

instance instMetricSpaceClusterPairSpace : MetricSpace ClusterPairSpace where
  dist x y := if x = y then 0 else if x.fst = y.fst then 1 else 2
  edist x y := ENNReal.ofReal (if x = y then 0 else if x.fst = y.fst then 1 else 2)
  dist_self x := by simp
  dist_comm x y := by
    by_cases hxy : x = y
    · subst hxy; rfl
    · simp only [hxy, Ne.symm hxy, ↓reduceIte, eq_comm (a := x.fst)]
  dist_triangle x y z := by
    by_cases hxy : x = y
    · subst hxy; simp
    · by_cases hyz : y = z
      · subst hyz; simp
      · by_cases hxz : x = z
        · subst hxz; simp [hxy]; split_ifs <;> norm_num
        · simp only [hxy, hyz, hxz, ↓reduceIte]
          split_ifs <;> norm_num
  edist_dist _ _ := rfl
  eq_of_dist_eq_zero {x y} h := by
    split_ifs at h with hxy <;> norm_num at h
    exact hxy

namespace ClusterPairSpace

/-- Canonical equivalence between `ClusterPairSpace` and $\mathbb{N} \times \mathrm{Fin}\,2$. -/
@[expose]
def equivProd : ClusterPairSpace ≃ ℕ × Fin 2 :=
  ⟨fun x ↦ (x.fst, x.snd), fun p ↦ ⟨p.1, p.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

@[simp]
theorem equivProd_apply (x : ClusterPairSpace) : equivProd x = (x.fst, x.snd) := rfl

@[simp]
theorem equivProd_symm_apply (p : ℕ × Fin 2) : equivProd.symm p = ⟨p.1, p.2⟩ := rfl

theorem dist_def (x y : ClusterPairSpace) :
    dist x y = if x = y then 0 else if x.fst = y.fst then 1 else 2 := rfl

protected theorem dist_self (x : ClusterPairSpace) : dist x x = 0 :=
  _root_.dist_self x

@[simp]
theorem dist_eq_one_iff {x y : ClusterPairSpace} :
    dist x y = 1 ↔ x ≠ y ∧ x.fst = y.fst := by
  rw [dist_def]
  split_ifs with hxy hfst <;> [simp [hxy]; simp [hxy, hfst]; simp [hxy, hfst]]

@[simp]
theorem dist_eq_two_iff {x y : ClusterPairSpace} :
    dist x y = 2 ↔ x.fst ≠ y.fst := by
  rw [dist_def]
  split_ifs with hxy hfst
  · subst hxy; simp
  · simp [hfst]
  · simp [hfst]

theorem one_le_dist_of_ne {x y : ClusterPairSpace} (h : x ≠ y) : 1 ≤ dist x y := by
  rw [dist_def]
  split_ifs with hxy <;> [exact False.elim (h hxy); norm_num; norm_num]

theorem dist_le_two (x y : ClusterPairSpace) : dist x y ≤ 2 := by
  rw [dist_def]; split_ifs <;> norm_num

theorem dist_le_one_iff {x y : ClusterPairSpace} : dist x y ≤ 1 ↔ x.fst = y.fst := by
  rw [dist_def]
  split_ifs with hxy hfst
  · subst hxy; simp
  · simp [hfst]
  · simp [hfst]

end ClusterPairSpace

instance instCountableClusterPairSpace : Countable ClusterPairSpace :=
  Function.Injective.countable ClusterPairSpace.equivProd.injective

instance instDiscreteTopologyClusterPairSpace : DiscreteTopology ClusterPairSpace := by
  refine discreteTopology_iff_isOpen_singleton.mpr fun x ↦ ?_
  have hball : Metric.ball x 1 = {x} := by
    ext y
    simp only [Metric.mem_ball, Set.mem_singleton_iff]
    refine ⟨fun hlt ↦ ?_, fun h ↦ by simp [h]⟩
    by_contra hne
    linarith [ClusterPairSpace.one_le_dist_of_ne hne]
  rw [← hball]
  exact Metric.isOpen_ball

namespace ClusterPairSpace

/-- The $n$-th cluster $C_n = \{n\} \times \{0, 1\}$ of `ClusterPairSpace`. -/
@[expose]
def cluster (n : ℕ) : Set ClusterPairSpace := {x | x.fst = n}

theorem cluster_def (n : ℕ) : cluster n = {x | x.fst = n} := rfl

@[simp, grind =]
theorem mem_cluster_iff {x : ClusterPairSpace} {n : ℕ} : x ∈ cluster n ↔ x.fst = n := Iff.rfl

theorem cluster_eq_pair (n : ℕ) : cluster n = {(⟨n, 0⟩ : ClusterPairSpace), ⟨n, 1⟩} := by
  ext ⟨m, i⟩; fin_cases i <;> simp [ClusterPairSpace.ext_iff]

@[simp]
theorem closedBall_one_eq_cluster (x : ClusterPairSpace) :
    Metric.closedBall x 1 = cluster x.fst := by
  ext y; simp [Metric.mem_closedBall, dist_le_one_iff]

@[simp]
theorem finite_cluster (n : ℕ) : (cluster n).Finite := by
  rw [cluster_eq_pair]; exact (Set.finite_singleton _).insert _

@[simp]
theorem ncard_cluster (n : ℕ) : (cluster n).ncard = 2 := by
  rw [cluster_eq_pair, Set.ncard_pair]; simp [ClusterPairSpace.ext_iff]

/-- The cluster-index projection $\pi : X_2 \to \mathbb{N}$ sending $(n, i)$ to $n$. -/
@[expose]
def clusterProj (x : ClusterPairSpace) : ℕ := x.fst

theorem clusterProj_def (x : ClusterPairSpace) : clusterProj x = x.fst := rfl

@[simp, grind =]
theorem clusterProj_apply (x : ClusterPairSpace) : clusterProj x = x.fst := rfl

/-- The set $\pi[A] = \{n \in \mathbb{N} \mid A \cap C_n \ne \emptyset\}$ of cluster indices met by
a nonempty compact subset $A \in \mathcal{K}(X_2)$. -/
@[expose]
def clusterProjSet (A : NonemptyCompacts ClusterPairSpace) : Set ℕ :=
  {n : ℕ | ((A : Set ClusterPairSpace) ∩ cluster n).Nonempty}

theorem clusterProjSet_def (A : NonemptyCompacts ClusterPairSpace) :
    clusterProjSet A = {n : ℕ | ((A : Set ClusterPairSpace) ∩ cluster n).Nonempty} := rfl

@[simp, grind =]
theorem mem_clusterProjSet_iff {A : NonemptyCompacts ClusterPairSpace} {n : ℕ} :
    n ∈ clusterProjSet A ↔ ((A : Set ClusterPairSpace) ∩ cluster n).Nonempty := Iff.rfl

theorem clusterProjSet_eq_image (A : NonemptyCompacts ClusterPairSpace) :
    clusterProjSet A = clusterProj '' (A : Set ClusterPairSpace) := by
  ext n; simp [Set.Nonempty]

theorem finite_clusterProjSet (A : NonemptyCompacts ClusterPairSpace) :
    (clusterProjSet A).Finite := by
  rw [clusterProjSet_eq_image]; exact A.isCompact.finite_of_discrete.image clusterProj

theorem nonempty_clusterProjSet (A : NonemptyCompacts ClusterPairSpace) :
    (clusterProjSet A).Nonempty := by
  rw [clusterProjSet_eq_image]; exact A.nonempty.image clusterProj

/-- A bijection $f : X_2 \to X_2$ is nonexpansive if and only if it maps each cluster into some
cluster. -/
theorem nonexpansive_iff_maps_clusters_into {f : ClusterPairSpace → ClusterPairSpace}
    (hf : Function.Bijective f) :
    (∀ x y, dist (f x) (f y) ≤ dist x y) ↔ ∀ n : ℕ, ∃ m : ℕ, f '' cluster n ⊆ cluster m := by
  constructor
  · intro hne n
    refine ⟨(f ⟨n, 0⟩).fst, ?_⟩
    rw [cluster_eq_pair]
    rintro _ ⟨x, hmem, rfl⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    rcases hmem with rfl | rfl
    · rfl
    · have hne01 : (⟨n, 1⟩ : ClusterPairSpace) ≠ ⟨n, 0⟩ := by simp [ClusterPairSpace.ext_iff]
      have hd1 : dist (f ⟨n, 1⟩) (f ⟨n, 0⟩) = 1 :=
        le_antisymm
          ((hne ⟨n, 1⟩ ⟨n, 0⟩).trans_eq (dist_eq_one_iff.mpr ⟨hne01, rfl⟩))
          (one_le_dist_of_ne (hf.injective.ne hne01))
      exact (dist_eq_one_iff.mp hd1).2
  · intro hcl x y
    by_cases hxy : x = y
    · subst hxy; simp
    · by_cases hfst : x.fst = y.fst
      · obtain ⟨m, hm⟩ := hcl x.fst
        have hfx : (f x).fst = m := hm ⟨x, rfl, rfl⟩
        have hfy : (f y).fst = m := hm ⟨y, hfst.symm, rfl⟩
        rw [dist_eq_one_iff.mpr ⟨hxy, hfst⟩, dist_le_one_iff, hfx, hfy]
      · rw [dist_eq_two_iff.mpr hfst]
        exact dist_le_two (f x) (f y)

/-- A bijection $f : X_2 \to X_2$ is an isometry if and only if it maps each cluster onto some
cluster. -/
theorem isometry_iff_maps_clusters_onto {f : ClusterPairSpace → ClusterPairSpace}
    (hf : Function.Bijective f) :
    Isometry f ↔ ∀ n : ℕ, ∃ m : ℕ, f '' cluster n = cluster m := by
  rw [isometry_iff_dist_eq]
  constructor
  · intro hiso n
    obtain ⟨m, hm⟩ := (nonexpansive_iff_maps_clusters_into hf).mp (fun x y ↦ (hiso x y).le) n
    refine ⟨m, Set.eq_of_subset_of_ncard_le hm ?_ (finite_cluster m)⟩
    rw [Set.ncard_image_of_injective _ hf.injective, ncard_cluster, ncard_cluster]
  · intro honto x y
    by_cases hxy : x = y
    · subst hxy; simp
    · have hfxy : f x ≠ f y := hf.injective.ne hxy
      obtain ⟨mx, hmx⟩ := honto x.fst
      obtain ⟨my, hmy⟩ := honto y.fst
      have hfx : (f x).fst = mx := by
        have : f x ∈ f '' cluster x.fst := ⟨x, rfl, rfl⟩
        rwa [hmx, mem_cluster_iff] at this
      have hfy : (f y).fst = my := by
        have : f y ∈ f '' cluster y.fst := ⟨y, rfl, rfl⟩
        rwa [hmy, mem_cluster_iff] at this
      by_cases hfst : x.fst = y.fst
      · have hfy' : (f y).fst = mx := by
          have : f y ∈ f '' cluster x.fst := ⟨y, hfst.symm, rfl⟩
          rwa [hmx, mem_cluster_iff] at this
        rw [dist_eq_one_iff.mpr ⟨hxy, hfst⟩,
          dist_eq_one_iff.mpr ⟨hfxy, hfx.trans hfy'.symm⟩]
      · have hmne : mx ≠ my := fun hmeq ↦ by
          have : f x ∈ f '' cluster y.fst := by rw [hmy, ← hmeq, ← hmx]; exact ⟨x, rfl, rfl⟩
          rcases this with ⟨z, hz, hfz⟩
          exact hfst (by simpa [hf.injective hfz.symm] using hz)
        rw [dist_eq_two_iff.mpr hfst,
          dist_eq_two_iff.mpr (by rw [hfx, hfy]; exact hmne)]

/-- The cluster-pair metric space $X_2$ is plastic. -/
theorem isPlastic : PaperLib.Metric.IsPlastic ClusterPairSpace := by
  rw [Metric.isPlastic_iff_isometry]
  intro f hf hne
  rw [isometry_iff_maps_clusters_onto hf]
  intro n
  obtain ⟨m, hm⟩ := (nonexpansive_iff_maps_clusters_into hf).mp hne n
  refine ⟨m, Set.eq_of_subset_of_ncard_le hm ?_ (finite_cluster m)⟩
  rw [Set.ncard_image_of_injective _ hf.injective, ncard_cluster, ncard_cluster]

private lemma dist_nonemptyCompacts_le_two
    (A B : NonemptyCompacts ClusterPairSpace) : dist A B ≤ 2 := by
  rw [PaperLib.TopologicalSpace.NonemptyCompacts.dist_le_iff_closedBall
    (by norm_num : (0 : ℝ) ≤ 2)]
  have hball2 (a : ClusterPairSpace) : Metric.closedBall a 2 = Set.univ := by
    ext u; simp [Metric.mem_closedBall, dist_le_two]
  obtain ⟨a₀, ha₀⟩ := A.nonempty
  exact ⟨fun _ _ ↦ Set.mem_biUnion ha₀ (by simp [hball2]),
    fun _ _ ↦ by simpa [hball2] using B.nonempty⟩

private lemma dist_nonemptyCompacts_le_one_iff
    (A B : NonemptyCompacts ClusterPairSpace) :
    dist A B ≤ 1 ↔ clusterProjSet A = clusterProjSet B := by
  rw [PaperLib.TopologicalSpace.NonemptyCompacts.dist_le_iff_closedBall
    (by norm_num : (0 : ℝ) ≤ 1)]
  constructor
  · rintro ⟨hBA, hAB⟩
    refine Set.Subset.antisymm (fun n hn ↦ ?_) (fun n hn ↦ ?_)
    · rw [mem_clusterProjSet_iff] at hn ⊢
      rcases hn with ⟨a, haA, han⟩
      rw [mem_cluster_iff] at han; subst han
      simpa only [closedBall_one_eq_cluster] using hAB a haA
    · rw [mem_clusterProjSet_iff] at hn ⊢
      rcases hn with ⟨b, hbB, hbn⟩
      rw [mem_cluster_iff] at hbn; subst hbn
      obtain ⟨a, haA, hba⟩ := Set.mem_iUnion₂.mp (hBA hbB)
      rw [closedBall_one_eq_cluster, mem_cluster_iff] at hba
      exact ⟨a, haA, hba.symm⟩
  · intro hEq
    refine ⟨fun b hbB ↦ ?_, fun a haA ↦ ?_⟩
    · have hb_proj : b.fst ∈ clusterProjSet A := by
        rw [hEq, mem_clusterProjSet_iff]; exact ⟨b, hbB, rfl⟩
      rcases hb_proj with ⟨a, haA, hab⟩
      rw [mem_cluster_iff] at hab
      exact Set.mem_biUnion haA (by rw [closedBall_one_eq_cluster, mem_cluster_iff, hab])
    · have ha_proj : a.fst ∈ clusterProjSet B := by
        rw [← hEq, mem_clusterProjSet_iff]; exact ⟨a, haA, rfl⟩
      rwa [closedBall_one_eq_cluster, ← mem_clusterProjSet_iff]

private lemma one_le_dist_of_not_subset
    {A B : NonemptyCompacts ClusterPairSpace} (hnot : ¬ (A : Set ClusterPairSpace) ⊆ B) :
    1 ≤ dist A B := by
  obtain ⟨a, haA, haB⟩ := Set.not_subset.mp hnot
  have h1 : 1 ≤ infDist a (B : Set ClusterPairSpace) :=
    (le_infDist B.nonempty).mpr fun b hbB ↦
      one_le_dist_of_ne fun hab ↦ haB (hab ▸ hbB)
  exact h1.trans (infDist_le_hausdorffDist_of_mem haA (edist_ne_top A B))

private lemma two_le_dist_of_not_subset_proj
    {A B : NonemptyCompacts ClusterPairSpace} (hnot : ¬ clusterProjSet A ⊆ clusterProjSet B) :
    2 ≤ dist A B := by
  obtain ⟨n, ⟨a, haA, han⟩, hnB⟩ := Set.not_subset.mp hnot
  rw [mem_cluster_iff] at han; subst han
  have h2 : 2 ≤ infDist a (B : Set ClusterPairSpace) :=
    (le_infDist B.nonempty).mpr fun b hbB ↦ by
      rw [dist_eq_two_iff.mpr fun h ↦ hnB ⟨b, hbB, h.symm⟩]
  exact h2.trans (infDist_le_hausdorffDist_of_mem haA (edist_ne_top A B))

/-- In $\mathcal{K}(X_2)$, two distinct nonempty compact subsets with the same cluster projection
set lie at Hausdorff distance $1$. -/
theorem dist_nonemptyCompacts_eq_one
    {A B : NonemptyCompacts ClusterPairSpace} (hAB : A ≠ B)
    (hproj : clusterProjSet A = clusterProjSet B) : dist A B = 1 := by
  refine le_antisymm ((dist_nonemptyCompacts_le_one_iff A B).mpr hproj) ?_
  have hnot_both : ¬ ((A : Set ClusterPairSpace) ⊆ B ∧ (B : Set ClusterPairSpace) ⊆ A) :=
    fun ⟨h1, h2⟩ ↦ hAB (NonemptyCompacts.ext (Set.Subset.antisymm h1 h2))
  rcases not_and_or.mp hnot_both with h1 | h2
  · exact one_le_dist_of_not_subset h1
  · rw [dist_comm]; exact one_le_dist_of_not_subset h2

/-- In $\mathcal{K}(X_2)$, two nonempty compact subsets with distinct cluster projection sets lie at
Hausdorff distance $2$. -/
theorem dist_nonemptyCompacts_eq_two
    {A B : NonemptyCompacts ClusterPairSpace} (hproj : clusterProjSet A ≠ clusterProjSet B) :
    dist A B = 2 := by
  refine le_antisymm (dist_nonemptyCompacts_le_two A B) ?_
  have hnot_both : ¬ (clusterProjSet A ⊆ clusterProjSet B ∧ clusterProjSet B ⊆ clusterProjSet A) :=
    fun ⟨h1, h2⟩ ↦ hproj (Set.Subset.antisymm h1 h2)
  rcases not_and_or.mp hnot_both with h1 | h2
  · exact two_le_dist_of_not_subset_proj h1
  · rw [dist_comm]; exact two_le_dist_of_not_subset_proj h2

/-- Explicit three-case formula for the Hausdorff distance on `NonemptyCompacts ClusterPairSpace`:
two nonempty compact subsets $A, B \in \mathcal{K}(X_2)$ satisfy $\mathrm{dist}(A, B) = 0$ if
$A = B$, $\mathrm{dist}(A, B) = 1$ if $A \ne B$ and $\pi[A] = \pi[B]$, and
$\mathrm{dist}(A, B) = 2$ if $\pi[A] \ne \pi[B]$. -/
theorem dist_nonemptyCompacts
    (A B : NonemptyCompacts ClusterPairSpace) [Decidable (A = B)]
    [Decidable (clusterProjSet A = clusterProjSet B)] :
    dist A B = if A = B then 0 else if clusterProjSet A = clusterProjSet B then 1 else 2 := by
  split_ifs with hAB hproj
  · subst hAB; simp
  · exact dist_nonemptyCompacts_eq_one hAB hproj
  · exact dist_nonemptyCompacts_eq_two hproj

private lemma pair_set_eq_of_lt {a₁ b₁ a₂ b₂ : ℕ} (h₁ : a₁ < b₁) (h₂ : a₂ < b₂)
    (h : ({a₁, b₁} : Set ℕ) = {a₂, b₂}) : a₁ = a₂ ∧ b₁ = b₂ := by
  have ha1 : a₁ = a₂ ∨ a₁ = b₂ := by simpa using (Set.ext_iff.mp h a₁).mp (Or.inl rfl)
  have hb1 : b₁ = a₂ ∨ b₁ = b₂ := by simpa using (Set.ext_iff.mp h b₁).mp (Or.inr rfl)
  have ha2 : a₂ = a₁ ∨ a₂ = b₁ := by simpa using (Set.ext_iff.mp h a₂).mpr (Or.inl rfl)
  have hb2 : b₂ = a₁ ∨ b₂ = b₁ := by simpa using (Set.ext_iff.mp h b₂).mpr (Or.inr rfl)
  omega

private lemma pair_set_ne_singleton_of_lt {a b n : ℕ} (hab : a < b) :
    ({a, b} : Set ℕ) ≠ {n} := by
  intro h
  have ha : a = n := by simpa using (Set.ext_iff.mp h a).mp (Or.inl rfl)
  have hb : b = n := by simpa using (Set.ext_iff.mp h b).mp (Or.inr rfl)
  exact hab.ne (ha.trans hb.symm)

private lemma mem_sup_nonemptyCompacts {X : Type*} [TopologicalSpace X]
    {A B : NonemptyCompacts X} {x : X} :
    x ∈ A ⊔ B ↔ x ∈ A ∨ x ∈ B := Iff.rfl

private def singleClusterElem (n : ℕ) : Fin 3 → NonemptyCompacts ClusterPairSpace
  | 0 => {⟨n, 0⟩}
  | 1 => {⟨n, 1⟩}
  | 2 => {⟨n, 0⟩} ⊔ {⟨n, 1⟩}

private lemma mem_singleClusterElem_fst {n : ℕ} {u : Fin 3} {x : ClusterPairSpace}
    (hx : x ∈ singleClusterElem n u) : x.fst = n := by
  fin_cases u <;> simp only [singleClusterElem, mem_sup_nonemptyCompacts,
    NonemptyCompacts.mem_singleton] at hx
  · exact congrArg (·.fst) hx
  · exact congrArg (·.fst) hx
  · rcases hx with rfl | rfl <;> rfl

private lemma clusterProjSet_singleClusterElem (n : ℕ) (u : Fin 3) :
    clusterProjSet (singleClusterElem n u) = {n} := by
  ext m; rw [mem_clusterProjSet_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨x, hx, hxm⟩ ↦ hxm.symm.trans (mem_singleClusterElem_fst hx), ?_⟩
  rintro rfl; fin_cases u
  · exact ⟨⟨m, 0⟩, by simp [singleClusterElem], rfl⟩
  · exact ⟨⟨m, 1⟩, by simp [singleClusterElem], rfl⟩
  · exact ⟨⟨m, 0⟩, Or.inl (by simp), rfl⟩

private lemma singleClusterElem_injective (n : ℕ) : Function.Injective (singleClusterElem n) := by
  intro u v h
  have h0 : (⟨n, 0⟩ : ClusterPairSpace) ∈ singleClusterElem n u ↔
      (⟨n, 0⟩ : ClusterPairSpace) ∈ singleClusterElem n v := by rw [h]
  have h1 : (⟨n, 1⟩ : ClusterPairSpace) ∈ singleClusterElem n u ↔
      (⟨n, 1⟩ : ClusterPairSpace) ∈ singleClusterElem n v := by rw [h]
  fin_cases u <;> fin_cases v <;>
    simp [singleClusterElem, mem_sup_nonemptyCompacts, ClusterPairSpace.ext_iff] at h0 h1 ⊢

private def pairClusterElem (p : {p : ℕ × ℕ // p.1 < p.2}) (uv : Fin 3 × Fin 3) :
    NonemptyCompacts ClusterPairSpace :=
  singleClusterElem p.1.1 uv.1 ⊔ singleClusterElem p.1.2 uv.2

private lemma clusterProjSet_pairClusterElem (p : {p : ℕ × ℕ // p.1 < p.2}) (uv : Fin 3 × Fin 3) :
    clusterProjSet (pairClusterElem p uv) = {p.1.1, p.1.2} := by
  rw [pairClusterElem, clusterProjSet_eq_image, NonemptyCompacts.coe_sup, Set.image_union,
    ← clusterProjSet_eq_image, ← clusterProjSet_eq_image,
    clusterProjSet_singleClusterElem, clusterProjSet_singleClusterElem, Set.singleton_union]

private lemma singleClusterElem_eq_of_sup_eq_left {a b : ℕ} (hab : a ≠ b) {u₁ u₂ v₁ v₂ : Fin 3}
    (h : singleClusterElem a u₁ ⊔ singleClusterElem b v₁ =
      singleClusterElem a u₂ ⊔ singleClusterElem b v₂) : u₁ = u₂ := by
  apply singleClusterElem_injective a
  apply NonemptyCompacts.ext; ext ⟨m, i⟩; simp only [SetLike.mem_coe]
  by_cases hm : m = a
  · subst hm
    have hnot1 : (⟨m, i⟩ : ClusterPairSpace) ∉ singleClusterElem b v₁ :=
      fun hx ↦ hab (mem_singleClusterElem_fst hx)
    have hnot2 : (⟨m, i⟩ : ClusterPairSpace) ∉ singleClusterElem b v₂ :=
      fun hx ↦ hab (mem_singleClusterElem_fst hx)
    have hmem : (⟨m, i⟩ : ClusterPairSpace) ∈ singleClusterElem m u₁ ⊔ singleClusterElem b v₁ ↔
        (⟨m, i⟩ : ClusterPairSpace) ∈ singleClusterElem m u₂ ⊔ singleClusterElem b v₂ := by rw [h]
    rw [mem_sup_nonemptyCompacts, mem_sup_nonemptyCompacts] at hmem; tauto
  · exact ⟨fun hx ↦ False.elim (hm (mem_singleClusterElem_fst hx)),
      fun hx ↦ False.elim (hm (mem_singleClusterElem_fst hx))⟩

private lemma pairClusterElem_injective :
    Function.Injective (Function.uncurry pairClusterElem) := by
  rintro ⟨p, ⟨u₁, v₁⟩⟩ ⟨q, ⟨u₂, v₂⟩⟩ h; dsimp only [Function.uncurry] at h
  have hproj : ({p.1.1, p.1.2} : Set ℕ) = {q.1.1, q.1.2} := by
    simpa only [clusterProjSet_pairClusterElem] using congrArg clusterProjSet h
  have hpq_fst := pair_set_eq_of_lt p.2 q.2 hproj
  have hpq : p = q := Subtype.ext (Prod.ext hpq_fst.1 hpq_fst.2); subst hpq
  have hu : u₁ = u₂ := singleClusterElem_eq_of_sup_eq_left p.2.ne h
  have hswap : singleClusterElem p.1.2 v₁ ⊔ singleClusterElem p.1.1 u₁ =
      singleClusterElem p.1.2 v₂ ⊔ singleClusterElem p.1.1 u₂ := by
    simpa only [pairClusterElem, sup_comm] using h
  have hv : v₁ = v₂ := singleClusterElem_eq_of_sup_eq_left p.2.ne' hswap
  subst hu hv; rfl

private noncomputable def clusterProjFinset (A : NonemptyCompacts ClusterPairSpace) : Finset ℕ :=
  (finite_clusterProjSet A).toFinset

@[simp]
private lemma coe_clusterProjFinset (A : NonemptyCompacts ClusterPairSpace) :
    (clusterProjFinset A : Set ℕ) = clusterProjSet A := Set.Finite.coe_toFinset _

private lemma clusterProjFinset_eq_iff {A B : NonemptyCompacts ClusterPairSpace} :
    clusterProjFinset A = clusterProjFinset B ↔ clusterProjSet A = clusterProjSet B := by
  rw [← Finset.coe_inj, coe_clusterProjFinset, coe_clusterProjFinset]

private lemma card_clusterProjFinset_pos (A : NonemptyCompacts ClusterPairSpace) :
    0 < (clusterProjFinset A).card := by
  rw [Finset.card_pos, ← Finset.coe_nonempty, coe_clusterProjFinset]
  exact nonempty_clusterProjSet A

private lemma slice_nonempty_equiv {A : NonemptyCompacts ClusterPairSpace} {n : ℕ}
    (hn : n ∈ clusterProjSet A) :
    ∃ u : Fin 3, ∀ i : Fin 2,
      (⟨n, i⟩ : ClusterPairSpace) ∈ A ↔ (⟨n, i⟩ : ClusterPairSpace) ∈ singleClusterElem n u := by
  by_cases h0 : (⟨n, 0⟩ : ClusterPairSpace) ∈ A
  · by_cases h1 : (⟨n, 1⟩ : ClusterPairSpace) ∈ A
    · refine ⟨2, fun i ↦ ?_⟩
      fin_cases i <;> simp [singleClusterElem, mem_sup_nonemptyCompacts, h0, h1]
    · refine ⟨0, fun i ↦ ?_⟩
      fin_cases i <;> simp [singleClusterElem, ClusterPairSpace.ext_iff, h0, h1]
  · by_cases h1 : (⟨n, 1⟩ : ClusterPairSpace) ∈ A
    · refine ⟨1, fun i ↦ ?_⟩
      fin_cases i <;> simp [singleClusterElem, ClusterPairSpace.ext_iff, h0, h1]
    · exfalso; rcases hn with ⟨⟨m, i⟩, hxA, hmn⟩; rw [mem_cluster_iff] at hmn; subst hmn
      fin_cases i <;> [exact h0 hxA; exact h1 hxA]

private noncomputable def smallClusterDecode :
    (ℕ × Fin 3) ⊕ ({p : ℕ × ℕ // p.1 < p.2} × (Fin 3 × Fin 3)) →
      {A : NonemptyCompacts ClusterPairSpace // (clusterProjFinset A).card ≤ 2}
  | Sum.inl (n, u) =>
      ⟨singleClusterElem n u, by
        have h : clusterProjFinset (singleClusterElem n u) = {n} := by
          rw [← Finset.coe_inj, coe_clusterProjFinset, clusterProjSet_singleClusterElem,
            Finset.coe_singleton]
        rw [h, Finset.card_singleton]; omega⟩
  | Sum.inr (p, uv) =>
      ⟨pairClusterElem p uv, by
        have h : clusterProjFinset (pairClusterElem p uv) = {p.1.1, p.1.2} := by
          rw [← Finset.coe_inj, coe_clusterProjFinset, clusterProjSet_pairClusterElem]; simp
        rw [h, Finset.card_pair p.2.ne]⟩

private lemma bijective_smallClusterDecode : Function.Bijective smallClusterDecode := by
  constructor
  · intro x y h
    have hval : (smallClusterDecode x).1 = (smallClusterDecode y).1 := congrArg Subtype.val h
    rcases x with ⟨n, u⟩ | ⟨p, uv⟩ <;> rcases y with ⟨m, v⟩ | ⟨q, wz⟩
    · dsimp only [smallClusterDecode] at hval; have hp := congrArg clusterProjSet hval
      rw [clusterProjSet_singleClusterElem, clusterProjSet_singleClusterElem,
        Set.singleton_eq_singleton_iff] at hp
      subst hp; rw [singleClusterElem_injective n hval]
    · dsimp only [smallClusterDecode] at hval; have hp := congrArg clusterProjSet hval
      rw [clusterProjSet_singleClusterElem, clusterProjSet_pairClusterElem] at hp
      exact False.elim (pair_set_ne_singleton_of_lt q.2 hp.symm)
    · dsimp only [smallClusterDecode] at hval; have hp := congrArg clusterProjSet hval
      rw [clusterProjSet_pairClusterElem, clusterProjSet_singleClusterElem] at hp
      exact False.elim (pair_set_ne_singleton_of_lt p.2 hp)
    · dsimp only [smallClusterDecode] at hval
      exact congrArg Sum.inr (pairClusterElem_injective hval)
  · rintro ⟨A, hcard⟩
    have hpos := card_clusterProjFinset_pos A
    have h12 : (clusterProjFinset A).card = 1 ∨ (clusterProjFinset A).card = 2 := by omega
    rcases h12 with h1 | h2
    · obtain ⟨n, hn⟩ := Finset.card_eq_one.mp h1
      have hproj : clusterProjSet A = {n} := by
        rw [← coe_clusterProjFinset, hn, Finset.coe_singleton]
      obtain ⟨u, hu⟩ := slice_nonempty_equiv (hproj.symm ▸ Set.mem_singleton n)
      refine ⟨Sum.inl (n, u), Subtype.ext (NonemptyCompacts.ext ?_)⟩
      ext ⟨m, i⟩; simp only [smallClusterDecode, SetLike.mem_coe]
      by_cases hm : m = n
      · subst hm; exact (hu i).symm
      · refine ⟨fun hx ↦ False.elim (hm (mem_singleClusterElem_fst hx)), fun hx ↦ ?_⟩
        have hm_mem : m ∈ clusterProjSet A := ⟨⟨m, i⟩, hx, rfl⟩
        rw [hproj, Set.mem_singleton_iff] at hm_mem; exact False.elim (hm hm_mem)
    · obtain ⟨x, y, hxy, hF⟩ := Finset.card_eq_two.mp h2
      let a := min x y; let b := max x y
      have hab : a < b := by
        dsimp only [a, b]; rcases lt_or_gt_of_ne hxy with hlt | hgt
        · simpa [min_eq_left hlt.le, max_eq_right hlt.le] using hlt
        · simpa [min_eq_right hgt.le, max_eq_left hgt.le] using hgt
      have hproj : clusterProjSet A = {a, b} := by
        rw [← coe_clusterProjFinset, hF]; ext z; dsimp only [a, b]
        rcases le_total x y with hle | hle
        · simp [min_eq_left hle, max_eq_right hle]
        · simp [min_eq_right hle, max_eq_left hle, or_comm]
      obtain ⟨u, hu⟩ := slice_nonempty_equiv (by rw [hproj]; exact Or.inl rfl)
      obtain ⟨v, hv⟩ := slice_nonempty_equiv (by rw [hproj]; exact Or.inr rfl)
      refine ⟨Sum.inr (⟨(a, b), hab⟩, (u, v)), Subtype.ext (NonemptyCompacts.ext ?_)⟩
      ext ⟨m, i⟩
      simp only [smallClusterDecode, pairClusterElem, NonemptyCompacts.coe_sup, Set.mem_union,
        SetLike.mem_coe]
      by_cases hma : m = a
      · subst m
        have hnotb : (⟨a, i⟩ : ClusterPairSpace) ∉ singleClusterElem b v :=
          fun hx ↦ hab.ne (mem_singleClusterElem_fst hx)
        rw [← hu i]; exact ⟨fun h ↦ h.elim id fun hb ↦ False.elim (hnotb hb), Or.inl⟩
      · by_cases hmb : m = b
        · subst m
          have hnota : (⟨b, i⟩ : ClusterPairSpace) ∉ singleClusterElem a u :=
            fun hx ↦ hab.ne' (mem_singleClusterElem_fst hx)
          rw [← hv i]; exact ⟨fun h ↦ h.elim (fun ha ↦ False.elim (hnota ha)) id, Or.inr⟩
        · refine ⟨fun h ↦ h.elim (fun hx ↦ False.elim (hma (mem_singleClusterElem_fst hx)))
            (fun hx ↦ False.elim (hmb (mem_singleClusterElem_fst hx))), fun hx ↦ ?_⟩
          have hm_mem : m ∈ clusterProjSet A := ⟨⟨m, i⟩, hx, rfl⟩
          rw [hproj] at hm_mem
          exact hm_mem.elim (fun h ↦ False.elim (hma h)) (fun h ↦ False.elim (hmb h))

private def modelShift :
    ((ℕ × Fin 3) ⊕ (ℕ × (Fin 3 × Fin 3))) ≃ ((ℕ × Fin 3) ⊕ (ℕ × (Fin 3 × Fin 3))) where
  toFun
    | Sum.inl (n, u) => if h : n < 3 then Sum.inr (0, (⟨n, h⟩, u)) else Sum.inl (n - 3, u)
    | Sum.inr (j, uv) => Sum.inr (j + 1, uv)
  invFun
    | Sum.inl (k, u) => Sum.inl (k + 3, u)
    | Sum.inr (0, (v, u)) => Sum.inl (v.1, u)
    | Sum.inr (j + 1, uv) => Sum.inr (j, uv)
  left_inv := by
    rintro (⟨n, u⟩ | ⟨j, uv⟩)
    · dsimp only; split_ifs with h; · rfl
      exact congrArg (fun m ↦ Sum.inl (m, u)) (by omega)
    · rfl
  right_inv := by
    rintro (⟨k, u⟩ | ⟨_ | j, ⟨v, u⟩⟩)
    · dsimp only; simp [show ¬ (k + 3 < 3) by omega]
    · dsimp only; simp [v.2]
    · rfl

/-- The hyperspace $\mathcal{K}(X_2)$ of nonempty compact subsets of `ClusterPairSpace` is not
plastic. -/
theorem not_isPlastic_nonemptyCompacts :
    ¬ PaperLib.Metric.IsPlastic (NonemptyCompacts ClusterPairSpace) := by
  classical
  intro hPlastic
  have _ : Infinite {p : ℕ × ℕ // p.1 < p.2} :=
    Infinite.of_injective
      (fun n : ℕ ↦ (⟨(0, n + 1), Nat.zero_lt_succ n⟩ : {p : ℕ × ℕ // p.1 < p.2}))
      fun a b h ↦ by
        have := congrArg (fun q : {p : ℕ × ℕ // p.1 < p.2} ↦ q.1.2) h; dsimp only at this; omega
  let ePair : ℕ ≃ {p : ℕ × ℕ // p.1 < p.2} :=
    Classical.choice (nonempty_equiv_of_countable (α := ℕ) (β := {p : ℕ × ℕ // p.1 < p.2}))
  let eSmall : ((ℕ × Fin 3) ⊕ (ℕ × (Fin 3 × Fin 3))) ≃
      {A : NonemptyCompacts ClusterPairSpace // (clusterProjFinset A).card ≤ 2} :=
    (Equiv.sumCongr (Equiv.refl _) (Equiv.prodCongr ePair (Equiv.refl _))).trans
      (Equiv.ofBijective smallClusterDecode bijective_smallClusterDecode)
  let permSmall : Equiv.Perm
      {A : NonemptyCompacts ClusterPairSpace // (clusterProjFinset A).card ≤ 2} :=
    eSmall.symm.trans (modelShift.trans eSmall)
  let F : Equiv.Perm (NonemptyCompacts ClusterPairSpace) := Equiv.Perm.ofSubtype permSmall
  have hF_small (A : NonemptyCompacts ClusterPairSpace) (h : (clusterProjFinset A).card ≤ 2) :
      F A = (permSmall ⟨A, h⟩).1 := Equiv.Perm.ofSubtype_apply_of_mem permSmall h
  have hF_large (A : NonemptyCompacts ClusterPairSpace) (h : ¬ (clusterProjFinset A).card ≤ 2) :
      F A = A := Equiv.Perm.ofSubtype_apply_of_not_mem permSmall h
  have hSmall_inl (n : ℕ) (u : Fin 3) : clusterProjSet (eSmall (Sum.inl (n, u))).1 = {n} :=
    clusterProjSet_singleClusterElem n u
  have hSmall_inr (j : ℕ) (uv : Fin 3 × Fin 3) :
      clusterProjSet (eSmall (Sum.inr (j, uv))).1 = {(ePair j).1.1, (ePair j).1.2} :=
    clusterProjSet_pairClusterElem (ePair j) uv
  have hF_preserves_cluster (A B : NonemptyCompacts ClusterPairSpace)
      (hproj : clusterProjSet A = clusterProjSet B) :
      clusterProjSet (F A) = clusterProjSet (F B) := by
    have hcard_eq : (clusterProjFinset A).card = (clusterProjFinset B).card := by
      rw [clusterProjFinset_eq_iff.mpr hproj]
    by_cases hle : (clusterProjFinset A).card ≤ 2
    · have hleB : (clusterProjFinset B).card ≤ 2 := hcard_eq ▸ hle
      rw [hF_small A hle, hF_small B hleB]
      set zA := eSmall.symm ⟨A, hle⟩; set zB := eSmall.symm ⟨B, hleB⟩
      have hpAB : clusterProjSet (eSmall zA).1 = clusterProjSet (eSmall zB).1 := by
        rw [congrArg Subtype.val (eSmall.apply_symm_apply ⟨A, hle⟩),
          congrArg Subtype.val (eSmall.apply_symm_apply ⟨B, hleB⟩), hproj]
      change clusterProjSet (eSmall (modelShift zA)).1 = clusterProjSet (eSmall (modelShift zB)).1
      rcases zA with ⟨n, u⟩ | ⟨j, uv⟩ <;> rcases zB with ⟨m, v⟩ | ⟨k, wz⟩
      · rw [hSmall_inl, hSmall_inl, Set.singleton_eq_singleton_iff] at hpAB
        subst hpAB; dsimp only [modelShift, Equiv.coe_fn_mk]
        split_ifs with hn <;> [rw [hSmall_inr, hSmall_inr]; rw [hSmall_inl, hSmall_inl]]
      · rw [hSmall_inl, hSmall_inr] at hpAB
        exact False.elim (pair_set_ne_singleton_of_lt (ePair k).2 hpAB.symm)
      · rw [hSmall_inr, hSmall_inl] at hpAB
        exact False.elim (pair_set_ne_singleton_of_lt (ePair j).2 hpAB)
      · rw [hSmall_inr, hSmall_inr] at hpAB
        have hp_fst := pair_set_eq_of_lt (ePair j).2 (ePair k).2 hpAB
        have hjk : j = k := ePair.injective (Subtype.ext (Prod.ext hp_fst.1 hp_fst.2))
        subst hjk; dsimp only [modelShift, Equiv.coe_fn_mk]; rw [hSmall_inr, hSmall_inr]
    · rw [hF_large A hle, hF_large B (hcard_eq ▸ hle), hproj]
  have hF_nonexp (A B : NonemptyCompacts ClusterPairSpace) : dist (F A) (F B) ≤ dist A B := by
    by_cases hAB : A = B
    · subst hAB; simp
    · by_cases hproj : clusterProjSet A = clusterProjSet B
      · rw [dist_nonemptyCompacts_eq_one (F.injective.ne hAB) (hF_preserves_cluster A B hproj),
          dist_nonemptyCompacts_eq_one hAB hproj]
      · rw [dist_nonemptyCompacts_eq_two hproj]
        exact dist_nonemptyCompacts_le_two (F A) (F B)
  let A₀ : NonemptyCompacts ClusterPairSpace := (eSmall (Sum.inl (0, 0))).1
  let B₀ : NonemptyCompacts ClusterPairSpace := (eSmall (Sum.inl (1, 0))).1
  have hFA₀ : F A₀ = (eSmall (Sum.inr (0, (0, 0)))).1 := by
    rw [hF_small A₀ (eSmall (Sum.inl (0, 0))).2]
    change (eSmall (modelShift (eSmall.symm (eSmall (Sum.inl (0, 0)))))).1 = _
    rw [eSmall.symm_apply_apply]; rfl
  have hFB₀ : F B₀ = (eSmall (Sum.inr (0, (1, 0)))).1 := by
    rw [hF_small B₀ (eSmall (Sum.inl (1, 0))).2]
    change (eSmall (modelShift (eSmall.symm (eSmall (Sum.inl (1, 0)))))).1 = _
    rw [eSmall.symm_apply_apply]; rfl
  have hA₀_ne_B₀ : A₀ ≠ B₀ := fun hEq ↦ by
    have hinj := eSmall.injective (Subtype.ext hEq); simp at hinj
  have hdist_AB : dist A₀ B₀ = 2 := by
    apply dist_nonemptyCompacts_eq_two
    rw [hSmall_inl 0 0, hSmall_inl 1 0]; simp
  have hdist_FAB : dist (F A₀) (F B₀) = 1 := by
    apply dist_nonemptyCompacts_eq_one (F.injective.ne hA₀_ne_B₀)
    rw [hFA₀, hFB₀, hSmall_inr, hSmall_inr]
  linarith [hPlastic F F.bijective hF_nonexp A₀ B₀]

end ClusterPairSpace

end Metric

end PaperLib
