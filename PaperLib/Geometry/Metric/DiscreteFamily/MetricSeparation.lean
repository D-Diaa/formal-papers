module

public import PaperLib.Topology.Compactness.Pseudocompact
public import PaperLib.Topology.ContinuousMap.ContinuousSelection
public import PaperLib.Topology.InfiniteDimensionalManifolds.DiscreteCells
public import PaperLib.Topology.Metrizable.Bing
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Topology.Baire.CompleteMetrizable
public import Mathlib.Topology.Compactness.Paracompact
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Topology.GDelta.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Topology.Metrizable.Basic
public import Mathlib.Topology.PartitionOfUnity
public import TauCeti.Topology.MetricSpace.Kuratowski

import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.EMetricSpace.Paracompact
import Mathlib.Topology.MetricSpace.Polish
import Mathlib.Topology.Metrizable.Uniformity

/-!
# Discrete Set Families, Uniform Metric Separation, Partition Extensions, and Metric Embeddings

This module develops general topological and metric-geometric tools for discrete indexed families
of subsets, uniform metric separation, locally finite partitions of unity extending indicator
functions on discrete closed families, Hausdorff distances between closed balls in normed spaces,
closed-subset extensions in Michael's continuous selection theorem, unbasepointed Kuratowski
embeddings of bounded metric spaces into real Banach spaces, and Baire category for $G_\delta$
subsets of completely metrizable spaces. All results are proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `TopologicalSpace.isDiscreteFamily_subsingleton`, `TopologicalSpace.isDiscreteFamily_empty`,
  `TopologicalSpace.IsDiscreteFamily.isDiscreteCollection_range`,
  `TopologicalSpace.IsDiscreteFamily.isClosed_biUnion`: basic closure and subunion properties of
  discrete indexed families, bridging `TopologicalSpace.IsDiscreteFamily` to
  `TopologicalSpace.IsDiscreteCollection`.
- `Metric.IsUniformlySeparatedFamily`, `Metric.isDiscreteFamily_iff_exists_pos_ball`,
  `Metric.IsUniformlySeparatedFamily.isDiscreteFamily`, `Metric.IsUniformlySeparatedFamily.mono`,
  `Metric.IsUniformlySeparatedFamily.closure`: ball characterization of discrete families in
  pseudometric spaces and uniform metric separation.
- `TopologicalSpace.paracompactSpace_of_metrizableSpace`,
  `TopologicalSpace.normalSpace_of_metrizableSpace`, `TopologicalSpace.IsLocallyFinitePOU`,
  `TopologicalSpace.IsSubordinatePOU`, `TopologicalSpace.exists_locallyFinitePOU_subordinate`,
  `TopologicalSpace.exists_partitionOfUnity_eq_one_on_discrete`,
  `TopologicalSpace.exists_locallyFinitePOU_eq_one_on_discrete`: Stone's theorem, locally finite
  partitions of unity, weighted convex-combination norm bounds, and partitions of unity equal to
  $1$ on each member of a discrete closed family.
- `Metric.hausdorffDist_closedBall_eq_norm_sub`, `SetValued.ClosedConvexSet`,
  `SetValued.closedBallSetMap`, `SetValued.isLowerSemicontinuous_closedBall`,
  `SetValued.isLowerSemicontinuous_closedBallSetMap`, `SetValued.michael_selection_extension`,
  `SetValued.michael_continuous_selection`,
  `SetValued.michael_continuous_selection_of_metrizableSpace`: Hausdorff distance identity for
  closed balls in normed spaces, nonempty closed convex set carrier, and Michael's continuous
  selection extension theorem from closed subsets.
- `Metric.kuratowskiBoundedEmbedding`, `Metric.isometry_kuratowskiBoundedEmbedding`,
  `Metric.norm_kuratowskiBoundedEmbedding_le_of_forall_dist_le`, `Metric.exists_banach_isometry`,
  `TopologicalSpace.isGδ_baireSpace`: unbasepointed Kuratowski isometric embedding of bounded
  metric spaces, universe-preserving isometric embedding of arbitrary metric spaces into real
  Banach spaces, and Baire property for $G_\delta$ subsets of completely metrizable spaces.
- `Metric.exists_isUniformlySeparatedFamily_real`,
  `Metric.exists_isDiscreteFamily_not_isUniformlySeparatedFamily_real`,
  `SetValued.exists_michael_selection_extension_real`: non-degenerate positive and sharpness
  witnesses on $\mathbb{R}$.
-/

public section

open Filter Set TopologicalSpace
open scoped BoundedContinuousFunction Function Topology

universe u

/-! ### 1. Discrete Indexed Families and Uniform Metric Separation -/

namespace TopologicalSpace

/-- Every family of subsets indexed by a subsingleton type is discrete. -/
lemma isDiscreteFamily_subsingleton {X I : Type*} [TopologicalSpace X] [Subsingleton I]
    (S : I → Set X) : IsDiscreteFamily S :=
  fun _ ↦ ⟨Set.univ, isOpen_univ, Set.mem_univ _, Set.subsingleton_of_subsingleton⟩

/-- The constant empty family of subsets is discrete over any index type. -/
lemma isDiscreteFamily_empty {X I : Type*} [TopologicalSpace X] :
    IsDiscreteFamily (fun _ : I ↦ (∅ : Set X)) :=
  fun _ ↦ ⟨Set.univ, isOpen_univ, Set.mem_univ _, by simp⟩

namespace IsDiscreteFamily

/-- The range of any discrete indexed family is a discrete collection of subsets. -/
theorem isDiscreteCollection_range {X I : Type*} [TopologicalSpace X] {S : I → Set X}
    (hS : IsDiscreteFamily S) : IsDiscreteCollection (Set.range S) := fun x ↦ by
  obtain ⟨U, hU, hsub⟩ := isDiscreteFamily_iff_nhds.mp hS x
  refine ⟨U, hU, ?_⟩
  rintro _ ⟨⟨i₁, rfl⟩, hi₁⟩ _ ⟨⟨i₂, rfl⟩, hi₂⟩
  rw [hsub hi₁ hi₂]

/-- Any subunion of a discrete indexed family of closed subsets of a topological space is closed. -/
theorem isClosed_biUnion {X I : Type*} [TopologicalSpace X] {S : I → Set X}
    (hS : IsDiscreteFamily S) (hclosed : ∀ i, IsClosed (S i)) (P : Set I) :
    IsClosed (⋃ i ∈ P, S i) := by
  rw [Set.biUnion_eq_iUnion]
  exact (hS.comp_injective Subtype.val_injective).isClosed_iUnion fun i ↦ hclosed i.1

end IsDiscreteFamily

end TopologicalSpace

namespace Metric

/-- An indexed family $\{S_i\}_{i \in I}$ of subsets of a pseudometric space $X$ is *uniformly
separated* if there exists $\delta > 0$ such that $\mathrm{dist}(x, y) \ge \delta$ whenever
$i \neq j$, $x \in S_i$, and $y \in S_j$. -/
def IsUniformlySeparatedFamily {X I : Type*} [PseudoMetricSpace X] (S : I → Set X) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ i j : I, i ≠ j → ∀ x ∈ S i, ∀ y ∈ S j, δ ≤ dist x y

/-- Definitional unfolding of `Metric.IsUniformlySeparatedFamily`. -/
lemma isUniformlySeparatedFamily_def {X I : Type*} [PseudoMetricSpace X] (S : I → Set X) :
    IsUniformlySeparatedFamily S =
      (∃ δ : ℝ, 0 < δ ∧ ∀ i j : I, i ≠ j → ∀ x ∈ S i, ∀ y ∈ S j, δ ≤ dist x y) := by rfl

/-- Unfolding characterization of `Metric.IsUniformlySeparatedFamily`. -/
@[grind =]
lemma isUniformlySeparatedFamily_iff {X I : Type*} [PseudoMetricSpace X] {S : I → Set X} :
    IsUniformlySeparatedFamily S ↔
      ∃ δ : ℝ, 0 < δ ∧ ∀ i j : I, i ≠ j → ∀ x ∈ S i, ∀ y ∈ S j, δ ≤ dist x y := Iff.rfl

/-- Ball-neighborhood characterization of discrete indexed families in a pseudometric space. -/
theorem isDiscreteFamily_iff_exists_pos_ball {X I : Type*} [PseudoMetricSpace X] {S : I → Set X} :
    TopologicalSpace.IsDiscreteFamily S ↔
      ∀ x : X, ∃ r : ℝ, 0 < r ∧ {i : I | (Metric.ball x r ∩ S i).Nonempty}.Subsingleton := by
  rw [TopologicalSpace.isDiscreteFamily_iff_nhds]
  refine ⟨fun h x ↦ ?_, fun h x ↦ ?_⟩
  · obtain ⟨U, hU, hsub⟩ := h x
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hU
    exact ⟨r, hr, hsub.anti fun i hi ↦ hi.mono (Set.inter_subset_inter_left (S i) hball)⟩
  · obtain ⟨r, hr, hsub⟩ := h x
    exact ⟨Metric.ball x r, Metric.ball_mem_nhds x hr, hsub⟩

namespace IsUniformlySeparatedFamily

/-- Shrinking each member preserves uniform metric separation. -/
theorem mono {X I : Type*} [PseudoMetricSpace X] {S T : I → Set X}
    (hS : IsUniformlySeparatedFamily S) (hTS : ∀ i, T i ⊆ S i) :
    IsUniformlySeparatedFamily T := by
  obtain ⟨δ, hδ, hsep⟩ := hS
  exact ⟨δ, hδ, fun i j hij x hx y hy ↦ hsep i j hij x (hTS i hx) y (hTS j hy)⟩

/-- Every uniformly separated family of subsets in a pseudometric space is discrete. -/
theorem isDiscreteFamily {X I : Type*} [PseudoMetricSpace X] {S : I → Set X}
    (hS : IsUniformlySeparatedFamily S) : TopologicalSpace.IsDiscreteFamily S := by
  rw [isDiscreteFamily_iff_exists_pos_ball]
  obtain ⟨δ, hδ, hsep⟩ := hS
  refine fun x ↦ ⟨δ / 2, half_pos hδ, fun i₁ ⟨y₁, hy₁B, hy₁S⟩ i₂ ⟨y₂, hy₂B, hy₂S⟩ ↦ ?_⟩
  by_contra hij
  have h1 : dist y₁ x < δ / 2 := Metric.mem_ball.mp hy₁B
  have h2 : dist y₂ x < δ / 2 := Metric.mem_ball.mp hy₂B
  have hdist : δ ≤ dist y₁ y₂ := hsep i₁ i₂ hij y₁ hy₁S y₂ hy₂S
  have htri : dist y₁ y₂ ≤ dist y₁ x + dist x y₂ := dist_triangle y₁ x y₂
  rw [dist_comm x y₂] at htri
  linarith

/-- Taking closures termwise preserves uniform metric separation. -/
theorem closure {X I : Type*} [PseudoMetricSpace X] {S : I → Set X}
    (hS : IsUniformlySeparatedFamily S) :
    IsUniformlySeparatedFamily (fun i ↦ _root_.closure (S i)) := by
  obtain ⟨δ, hδ, hsep⟩ := hS
  refine ⟨δ, hδ, fun i j hij x hx y hy ↦ ?_⟩
  by_contra hlt
  push Not at hlt
  set ε : ℝ := (δ - dist x y) / 2 with hε_def
  have hε : 0 < ε := half_pos (sub_pos.mpr hlt)
  obtain ⟨u, huS, huB⟩ := Metric.mem_closure_iff.mp hx ε hε
  obtain ⟨v, hvS, hvB⟩ := Metric.mem_closure_iff.mp hy ε hε
  have huv : δ ≤ dist u v := hsep i j hij u huS v hvS
  have htri : dist u v ≤ dist u x + dist x y + dist y v := dist_triangle4 u x y v
  rw [dist_comm u x] at htri
  linarith [hε_def]

end IsUniformlySeparatedFamily

end Metric

/-! ### 2. Stone's Theorem and Locally Finite Partitions of Unity -/

namespace TopologicalSpace

/-- Every metrizable topological space is paracompact (Stone's theorem). -/
theorem paracompactSpace_of_metrizableSpace (X : Type*) [TopologicalSpace X]
    [MetrizableSpace X] : ParacompactSpace X := by
  let _ := TopologicalSpace.metrizableSpaceMetric X; infer_instance

/-- Every metrizable topological space is normal. -/
theorem normalSpace_of_metrizableSpace (X : Type*) [TopologicalSpace X]
    [MetrizableSpace X] : NormalSpace X := by
  have _ := paracompactSpace_of_metrizableSpace X; infer_instance

/-- A family $\{u_j\}_{j \in J}$ of continuous maps $X \to \mathbb{R}$ is a *locally finite
partition of unity* on $X$ if each $u_j$ takes values in $[0, 1]$, the open positive-locus family
$\{\{x \in X \mid 0 < u_j(x)\}\}_{j \in J}$ is locally finite, and $\sum_{j \in J} u_j(x) = 1$ for
every $x \in X$. -/
def IsLocallyFinitePOU {X J : Type*} [TopologicalSpace X] (u : J → C(X, ℝ)) : Prop :=
  (∀ j x, u j x ∈ Set.Icc (0 : ℝ) 1) ∧
    LocallyFinite (fun j ↦ {x : X | 0 < u j x}) ∧
    ∀ x : X, HasSum (fun j ↦ u j x) 1

/-- Definitional unfolding of `TopologicalSpace.IsLocallyFinitePOU`. -/
lemma isLocallyFinitePOU_def {X J : Type*} [TopologicalSpace X] (u : J → C(X, ℝ)) :
    IsLocallyFinitePOU u =
      ((∀ j x, u j x ∈ Set.Icc (0 : ℝ) 1) ∧
        LocallyFinite (fun j ↦ {x : X | 0 < u j x}) ∧
        ∀ x : X, HasSum (fun j ↦ u j x) 1) := by rfl

/-- Unfolding characterization of `TopologicalSpace.IsLocallyFinitePOU`. -/
@[simp, grind =]
lemma isLocallyFinitePOU_iff {X J : Type*} [TopologicalSpace X] {u : J → C(X, ℝ)} :
    IsLocallyFinitePOU u ↔
      (∀ j x, u j x ∈ Set.Icc (0 : ℝ) 1) ∧
        LocallyFinite (fun j ↦ {x : X | 0 < u j x}) ∧
        ∀ x : X, HasSum (fun j ↦ u j x) 1 := Iff.rfl

/-- A family $\{u_j\}_{j \in J}$ of continuous maps $X \to \mathbb{R}$ is *subordinate* to an
indexed cover $\{U_i\}_{i \in I}$ if each positive locus $\{x \in X \mid 0 < u_j(x)\}$ is contained
in $U_i$ for some $i \in I$. -/
def IsSubordinatePOU {X I J : Type*} [TopologicalSpace X] (u : J → C(X, ℝ))
    (U : I → Set X) : Prop :=
  ∀ j : J, ∃ i : I, {x : X | 0 < u j x} ⊆ U i

/-- Definitional unfolding of `TopologicalSpace.IsSubordinatePOU`. -/
lemma isSubordinatePOU_def {X I J : Type*} [TopologicalSpace X] (u : J → C(X, ℝ))
    (U : I → Set X) :
    IsSubordinatePOU u U = (∀ j : J, ∃ i : I, {x : X | 0 < u j x} ⊆ U i) := by rfl

/-- Unfolding characterization of `TopologicalSpace.IsSubordinatePOU`. -/
@[simp, grind =]
lemma isSubordinatePOU_iff {X I J : Type*} [TopologicalSpace X] {u : J → C(X, ℝ)}
    {U : I → Set X} :
    IsSubordinatePOU u U ↔ ∀ j : J, ∃ i : I, {x : X | 0 < u j x} ⊆ U i := Iff.rfl

namespace IsLocallyFinitePOU

/-- Bridge from Mathlib's `PartitionOfUnity` on `Set.univ` to `IsLocallyFinitePOU`. -/
theorem of_partitionOfUnity {X I : Type*} [TopologicalSpace X]
    (f : PartitionOfUnity I X Set.univ) : IsLocallyFinitePOU (fun i ↦ f i) := by
  refine ⟨fun i x ↦ ⟨f.nonneg i x, f.le_one i x⟩,
    f.locallyFinite.subset fun i x hx ↦ ne_of_gt hx, fun x ↦ ?_⟩
  rw [← f.sum_finsupport (Set.mem_univ x)]
  exact hasSum_sum_of_ne_finset_zero fun i hi ↦ by
    rwa [f.mem_finsupport, Function.mem_support, not_not] at hi

/-- Every member of a locally finite partition of unity is nonnegative. -/
theorem nonneg {X J : Type*} [TopologicalSpace X] {u : J → C(X, ℝ)}
    (hu : IsLocallyFinitePOU u) (j : J) (x : X) : 0 ≤ u j x := (hu.1 j x).1

/-- Every member of a locally finite partition of unity is bounded above by $1$. -/
theorem le_one {X J : Type*} [TopologicalSpace X] {u : J → C(X, ℝ)}
    (hu : IsLocallyFinitePOU u) (j : J) (x : X) : u j x ≤ 1 := (hu.1 j x).2

/-- The positive-locus family of a locally finite partition of unity is locally finite. -/
theorem locallyFinite {X J : Type*} [TopologicalSpace X] {u : J → C(X, ℝ)}
    (hu : IsLocallyFinitePOU u) : LocallyFinite (fun j ↦ {x : X | 0 < u j x}) := hu.2.1

/-- Pointwise `HasSum` identity for a locally finite partition of unity. -/
theorem hasSum {X J : Type*} [TopologicalSpace X] {u : J → C(X, ℝ)}
    (hu : IsLocallyFinitePOU u) (x : X) : HasSum (fun j ↦ u j x) 1 := hu.2.2 x

/-- The function supports of a locally finite partition of unity form a locally finite family. -/
theorem locallyFinite_support {X J : Type*} [TopologicalSpace X] {u : J → C(X, ℝ)}
    (hu : IsLocallyFinitePOU u) : LocallyFinite (fun j ↦ Function.support (u j)) :=
  hu.locallyFinite.subset fun j x hx ↦ lt_of_le_of_ne (hu.nonneg j x) (Ne.symm hx)

/-- At every point $x \in X$, only finitely many members of a locally finite partition of unity
are nonzero. -/
theorem finite_support_apply {X J : Type*} [TopologicalSpace X] {u : J → C(X, ℝ)}
    (hu : IsLocallyFinitePOU u) (x : X) : (Function.support fun j ↦ u j x).Finite :=
  hu.locallyFinite_support.point_finite x

/-- At every point $x \in X$, the finitely supported sum $\sum^{\mathrm{fin}}_j u_j(x)$ equals $1$.
-/
theorem finsum_eq_one {X J : Type*} [TopologicalSpace X] {u : J → C(X, ℝ)}
    (hu : IsLocallyFinitePOU u) (x : X) : ∑ᶠ j, u j x = 1 := by
  have hfin := hu.finite_support_apply x
  rw [finsum_eq_sum (fun j ↦ u j x) hfin]
  have hsum : HasSum (fun j ↦ u j x) (∑ j ∈ hfin.toFinset, u j x) :=
    hasSum_sum_of_ne_finset_zero fun j hj ↦ by
      rwa [Set.Finite.mem_toFinset, Function.mem_support, not_not] at hj
  exact hsum.unique (hu.hasSum x)

/-- If $u_i(x) = 1$ for some index $i$, then $u_j(x) = 0$ for every index $j \neq i$. -/
theorem apply_eq_zero_of_apply_eq_one {X J : Type*} [TopologicalSpace X] {u : J → C(X, ℝ)}
    (hu : IsLocallyFinitePOU u) {i j : J} (hij : j ≠ i) {x : X} (hx : u i x = 1) :
    u j x = 0 := by
  classical
  have hfin := hu.finite_support_apply x
  let s : Finset J := insert i (insert j hfin.toFinset)
  have hsub : (Function.support fun k ↦ u k x) ⊆ (s : Set J) := fun k hk ↦
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hfin.mem_toFinset.mpr hk))
  have hsum : ∑ k ∈ s, u k x = 1 := by
    rw [← finsum_eq_sum_of_support_subset _ hsub, hu.finsum_eq_one x]
  have hi_mem : i ∈ s := Finset.mem_insert_self i _
  have hj_mem : j ∈ s.erase i :=
    Finset.mem_erase.mpr ⟨hij, Finset.mem_insert_of_mem (Finset.mem_insert_self j _)⟩
  have h1 := Finset.sum_erase_add s (fun k ↦ u k x) hi_mem
  have h2 := Finset.sum_erase_add (s.erase i) (fun k ↦ u k x) hj_mem
  have hrest : 0 ≤ ∑ k ∈ (s.erase i).erase j, u k x :=
    Finset.sum_nonneg fun k _ ↦ hu.nonneg k x
  have hj_nonneg : 0 ≤ u j x := hu.nonneg j x
  linarith

/-- Weighting a family of continuous maps $F_j : C(X, V)$ into a real seminormed space by a
locally finite partition of unity yields a continuous map $x \mapsto \sum_j u_j(x) F_j(x)$. -/
theorem continuous_finsum_smul {X J V : Type*} [TopologicalSpace X]
    [SeminormedAddCommGroup V] [NormedSpace ℝ V] {u : J → C(X, ℝ)}
    (hu : IsLocallyFinitePOU u) (F : J → C(X, V)) :
    Continuous (fun x ↦ ∑ᶠ j, u j x • F j x) :=
  continuous_finsum (fun j ↦ (u j).continuous.smul (F j).continuous)
    (hu.locallyFinite_support.subset fun j _ hx ↦ Function.support_smul_subset_left (u j) (F j) hx)

/-- If $u_i(x) = 1$, then the partition-of-unity combination $\sum_j u_j(x) F_j(x)$ evaluates to
$F_i(x)$. -/
theorem finsum_smul_eq_of_apply_eq_one {X J V : Type*} [TopologicalSpace X] [TopologicalSpace V]
    [AddCommMonoid V] [Module ℝ V] {u : J → C(X, ℝ)} (hu : IsLocallyFinitePOU u)
    (F : J → C(X, V)) {i : J} {x : X} (hx : u i x = 1) :
    ∑ᶠ j, u j x • F j x = F i x := by
  rw [finsum_eq_single (fun j ↦ u j x • F j x) i]
  · rw [hx, one_smul]
  · intro j hij; rw [hu.apply_eq_zero_of_apply_eq_one hij hx, zero_smul]

/-- Convex-combination norm bound: if $\|F_j(x) - y\| \le r$ for all $j \in J$, then
$\|(\sum_j u_j(x) F_j(x)) - y\| \le r$. -/
theorem norm_finsum_smul_sub_le {X J V : Type*} [TopologicalSpace X]
    [SeminormedAddCommGroup V] [NormedSpace ℝ V] {u : J → C(X, ℝ)}
    (hu : IsLocallyFinitePOU u) {F : J → C(X, V)} {x : X} {y : V} {r : ℝ}
    (hF : ∀ j, ‖F j x - y‖ ≤ r) :
    ‖(∑ᶠ j, u j x • F j x) - y‖ ≤ r := by
  have hfin := hu.finite_support_apply x
  let s : Finset J := hfin.toFinset
  have hsub_u : (Function.support fun j ↦ u j x) ⊆ (s : Set J) := fun _ hj ↦
    hfin.mem_toFinset.mpr hj
  have hsub_smul : (Function.support fun j ↦ u j x • F j x) ⊆ (s : Set J) := fun _ hj ↦
    hsub_u (left_ne_zero_of_smul hj)
  have hsum_one : ∑ j ∈ s, u j x = 1 := by
    rw [← finsum_eq_sum_of_support_subset _ hsub_u, hu.finsum_eq_one x]
  have hdiff : (∑ᶠ j, u j x • F j x) - y = ∑ j ∈ s, u j x • (F j x - y) := by
    rw [finsum_eq_sum_of_support_subset _ hsub_smul]
    conv_lhs => rw [← one_smul ℝ y, ← hsum_one, Finset.sum_smul]
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ (smul_sub (u j x) (F j x) y).symm
  rw [hdiff]
  calc
    ‖∑ j ∈ s, u j x • (F j x - y)‖ ≤ ∑ j ∈ s, ‖u j x • (F j x - y)‖ := norm_sum_le _ _
    _ = ∑ j ∈ s, u j x * ‖F j x - y‖ := Finset.sum_congr rfl fun j _ ↦ by
      rw [norm_smul, Real.norm_of_nonneg (hu.nonneg j x)]
    _ ≤ ∑ j ∈ s, u j x * r :=
      Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hF j) (hu.nonneg j x)
    _ = (∑ j ∈ s, u j x) * r := (Finset.sum_mul _ _ _).symm
    _ = r := by rw [hsum_one, one_mul]

end IsLocallyFinitePOU

/-- Every open cover $\{U_i\}_{i \in I}$ of a normal paracompact space $X$ admits a locally
finite partition of unity subordinate to $\{U_i\}_{i \in I}$. -/
theorem exists_locallyFinitePOU_subordinate {X I : Type*} [TopologicalSpace X]
    [NormalSpace X] [ParacompactSpace X] {U : I → Set X} (hUo : ∀ i, IsOpen (U i))
    (hUcov : (⋃ i, U i) = Set.univ) :
    ∃ u : I → C(X, ℝ), IsLocallyFinitePOU u ∧ IsSubordinatePOU u U := by
  obtain ⟨f, hf⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ U hUo hUcov.symm.subset
  exact ⟨fun i ↦ f i, IsLocallyFinitePOU.of_partitionOfUnity f,
    fun i ↦ ⟨i, fun _ hx ↦ hf i (subset_tsupport (f i) (ne_of_gt hx))⟩⟩

/-- Given a discrete family $\{A_i\}_{i \in I}$ of closed subsets of a normal paracompact space
$X$ over a nonempty index type $I$, there exists a `PartitionOfUnity` $f$ on $X$ satisfying
$f_i(x) = 1$ for every $i \in I$ and every $x \in A_i$. -/
theorem exists_partitionOfUnity_eq_one_on_discrete {X I : Type*} [TopologicalSpace X]
    [NormalSpace X] [ParacompactSpace X] [Nonempty I] {A : I → Set X}
    (hAd : IsDiscreteFamily A) (hAc : ∀ i, IsClosed (A i)) :
    ∃ f : PartitionOfUnity I X Set.univ, ∀ i : I, ∀ x ∈ A i, f i x = 1 := by
  let W : I → Set X := fun i ↦ (⋃ j ∈ ({i}ᶜ : Set I), A j)ᶜ
  have hWo : ∀ i, IsOpen (W i) := fun i ↦ (hAd.isClosed_biUnion hAc ({i}ᶜ)).isOpen_compl
  have hWcov : (Set.univ : Set X) ⊆ ⋃ i, W i := by
    intro x _
    by_cases hx : ∃ i, x ∈ A i
    · obtain ⟨i, hxi⟩ := hx
      refine Set.mem_iUnion.mpr ⟨i, ?_⟩
      simp only [W, Set.mem_compl_iff, Set.mem_iUnion, exists_prop, not_exists, not_and]
      exact fun j hj hxj ↦ Set.disjoint_left.mp (hAd.pairwise_disjoint (Ne.symm hj)) hxi hxj
    · push Not at hx
      obtain ⟨i₀⟩ := ‹Nonempty I›
      refine Set.mem_iUnion.mpr ⟨i₀, ?_⟩
      simp only [W, Set.mem_compl_iff, Set.mem_iUnion, exists_prop, not_exists, not_and]
      exact fun j _ ↦ hx j
  obtain ⟨f, hf⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ W hWo hWcov
  have hu : IsLocallyFinitePOU (fun i ↦ f i) := IsLocallyFinitePOU.of_partitionOfUnity f
  refine ⟨f, fun i x hxi ↦ ?_⟩
  have hzero : ∀ j : I, j ≠ i → f j x = 0 := fun j hj ↦ by
    by_contra hne
    have hpos : 0 < f j x := lt_of_le_of_ne (f.nonneg j x) (Ne.symm hne)
    have hxW : x ∈ W j := hf j (subset_tsupport (f j) (ne_of_gt hpos))
    simp only [W, Set.mem_compl_iff, Set.mem_iUnion, exists_prop, not_exists, not_and] at hxW
    exact hxW i hj.symm hxi
  have hsum := hu.finsum_eq_one x
  rwa [finsum_eq_single (fun j ↦ f j x) i hzero] at hsum

/-- Given a discrete family $\{A_i\}_{i \in I}$ of closed subsets of a normal paracompact space
$X$ over a nonempty index type $I$, there exists a locally finite partition of unity
$\{u_i\}_{i \in I}$ on $X$ with $u_i(x) = 1$ for every $i \in I$ and every $x \in A_i$. -/
theorem exists_locallyFinitePOU_eq_one_on_discrete {X I : Type*} [TopologicalSpace X]
    [NormalSpace X] [ParacompactSpace X] [Nonempty I] {A : I → Set X}
    (hAd : IsDiscreteFamily A) (hAc : ∀ i, IsClosed (A i)) :
    ∃ u : I → C(X, ℝ), IsLocallyFinitePOU u ∧ ∀ i : I, ∀ x ∈ A i, u i x = 1 := by
  obtain ⟨f, hf⟩ := exists_partitionOfUnity_eq_one_on_discrete hAd hAc
  exact ⟨fun i ↦ f i, IsLocallyFinitePOU.of_partitionOfUnity f, hf⟩

end TopologicalSpace

/-! ### 3. Closed Ball Hausdorff Distance, Closed Convex Sets, and Michael Selection Extension -/

namespace Metric

/-- In any real normed vector space $V$, the Hausdorff distance between two closed balls of the
same positive radius $r > 0$ equals the norm of the difference of their centers:
$\mathcal{H}(\overline{B}(x, r), \overline{B}(y, r)) = \|x - y\|$. -/
theorem hausdorffDist_closedBall_eq_norm_sub {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (x y : V) {r : ℝ} (hr : 0 < r) :
    Metric.hausdorffDist (Metric.closedBall x r) (Metric.closedBall y r) = ‖x - y‖ := by
  have hne_x : (Metric.closedBall x r).Nonempty := Metric.nonempty_closedBall.mpr hr.le
  have hne_y : (Metric.closedBall y r).Nonempty := Metric.nonempty_closedBall.mpr hr.le
  have hfin : Metric.hausdorffEDist (Metric.closedBall x r) (Metric.closedBall y r) ≠ ⊤ :=
    Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded hne_x hne_y
      Metric.isBounded_closedBall Metric.isBounded_closedBall
  refine le_antisymm ?_ ?_
  · refine Metric.hausdorffDist_le_of_mem_dist (norm_nonneg (x - y)) ?_ ?_
    · intro u hu
      refine ⟨u + (y - x), ?_, ?_⟩
      · rw [Metric.mem_closedBall, dist_eq_norm, (by abel : u + (y - x) - y = u - x),
          ← dist_eq_norm]
        exact Metric.mem_closedBall.mp hu
      · rw [dist_eq_norm, sub_add_cancel_left, norm_neg, norm_sub_rev]
    · intro v hv
      refine ⟨v + (x - y), ?_, ?_⟩
      · rw [Metric.mem_closedBall, dist_eq_norm, (by abel : v + (x - y) - x = v - y),
          ← dist_eq_norm]
        exact Metric.mem_closedBall.mp hv
      · rw [dist_eq_norm, sub_add_cancel_left, norm_neg]
  · by_cases hxy : x = y
    · rw [hxy, sub_self, norm_zero]
      exact Metric.hausdorffDist_nonneg
    · have hd : 0 < ‖x - y‖ := norm_sub_pos_iff.mpr hxy
      let z : V := x + (r / ‖x - y‖) • (x - y)
      have hz_mem : z ∈ Metric.closedBall x r := by
        rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg (div_nonneg hr.le hd.le), div_mul_cancel₀ r hd.ne']
      have hz_dist : ‖z - y‖ = ‖x - y‖ + r := by
        have hzy : z - y = (1 + r / ‖x - y‖) • (x - y) := by
          simp only [z, add_smul, one_smul]
          abel
        rw [hzy, norm_smul, Real.norm_of_nonneg (by positivity), add_mul, one_mul,
          div_mul_cancel₀ r hd.ne']
      have hinf : ‖x - y‖ ≤ Metric.infDist z (Metric.closedBall y r) := by
        rw [Metric.le_infDist hne_y]
        intro w hw
        have hwy : ‖w - y‖ ≤ r := by rwa [← dist_eq_norm, ← Metric.mem_closedBall]
        have htri : ‖z - y‖ ≤ ‖z - w‖ + ‖w - y‖ := norm_sub_le_norm_sub_add_norm_sub z w y
        rw [dist_eq_norm]
        linarith
      exact hinf.trans (Metric.infDist_le_hausdorffDist_of_mem hz_mem hfin)

end Metric

namespace SetValued

/-- The type of nonempty closed convex subsets of a real topological module $V$. -/
@[ext]
structure ClosedConvexSet (V : Type*) [TopologicalSpace V] [AddCommMonoid V] [Module ℝ V] where
  /-- Underlying subset of $V$. -/
  carrier : Set V
  /-- Nonemptiness of the subset. -/
  nonempty' : carrier.Nonempty
  /-- Closedness of the subset in $V$. -/
  isClosed' : IsClosed carrier
  /-- Convexity of the subset over $\mathbb{R}$. -/
  convex' : Convex ℝ carrier

namespace ClosedConvexSet

variable {V : Type*} [TopologicalSpace V] [AddCommMonoid V] [Module ℝ V]

instance instSetLike : SetLike (ClosedConvexSet V) V where
  coe := ClosedConvexSet.carrier
  coe_injective C₁ C₂ h := by cases C₁; cases C₂; congr

/-- Coercion of an explicitly constructed `ClosedConvexSet` to `Set V`. -/
@[simp]
lemma coe_mk (s : Set V) (hne : s.Nonempty) (hcl : IsClosed s) (hconv : Convex ℝ s) :
    ((⟨s, hne, hcl, hconv⟩ : ClosedConvexSet V) : Set V) = s := by rfl

/-- Membership characterization for an explicitly constructed `ClosedConvexSet`. -/
@[simp]
lemma mem_mk {s : Set V} {hne : s.Nonempty} {hcl : IsClosed s} {hconv : Convex ℝ s} {x : V} :
    x ∈ (⟨s, hne, hcl, hconv⟩ : ClosedConvexSet V) ↔ x ∈ s := Iff.rfl

/-- Every `ClosedConvexSet` is nonempty. -/
protected lemma nonempty (C : ClosedConvexSet V) : (C : Set V).Nonempty := C.nonempty'

/-- Every `ClosedConvexSet` is closed in $V$. -/
protected lemma isClosed (C : ClosedConvexSet V) : IsClosed (C : Set V) := C.isClosed'

/-- Every `ClosedConvexSet` is convex over $\mathbb{R}$. -/
protected lemma convex (C : ClosedConvexSet V) : Convex ℝ (C : Set V) := C.convex'

/-- The singleton `{v}` as a `ClosedConvexSet` in a $T_1$ real topological module. -/
def singleton [T1Space V] (v : V) : ClosedConvexSet V where
  carrier := {v}
  nonempty' := Set.singleton_nonempty v
  isClosed' := isClosed_singleton
  convex' := convex_singleton v

/-- Coercion of `ClosedConvexSet.singleton` to `Set V`. -/
@[simp]
lemma coe_singleton [T1Space V] (v : V) : (singleton v : Set V) = {v} := by rfl

/-- Membership in `ClosedConvexSet.singleton`. -/
@[simp]
lemma mem_singleton [T1Space V] {v w : V} : w ∈ singleton v ↔ w = v := Set.mem_singleton_iff

end ClosedConvexSet

/-- Precomposing a lower semicontinuous set-valued map with a continuous map preserves lower
semicontinuity. -/
theorem IsLowerSemicontinuous.comp_continuous {X Y Z : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [TopologicalSpace Z] {Θ : Y → Set Z}
    (hΘ : PaperLib.SetValued.IsLowerSemicontinuous Θ)
    {g : X → Y} (hg : Continuous g) : PaperLib.SetValued.IsLowerSemicontinuous (Θ ∘ g) :=
  fun O hO ↦ (hΘ O hO).preimage hg

/-- The set-valued map $x \mapsto \overline{B}(H(x), r)$ into `ClosedConvexSet V` associated to a
map $H : X \to V$ and a nonnegative radius $r \ge 0$. -/
def closedBallSetMap {X V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (H : X → V)
    {r : ℝ} (hr : 0 ≤ r) (x : X) : ClosedConvexSet V where
  carrier := Metric.closedBall (H x) r
  nonempty' := Metric.nonempty_closedBall.mpr hr
  isClosed' := Metric.isClosed_closedBall
  convex' := convex_closedBall (H x) r

/-- Coercion of `closedBallSetMap H hr x` to `Set V`. -/
@[simp]
lemma coe_closedBallSetMap {X V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (H : X → V)
    {r : ℝ} (hr : 0 ≤ r) (x : X) :
    (closedBallSetMap H hr x : Set V) = Metric.closedBall (H x) r := by rfl

/-- Membership in `closedBallSetMap H hr x`. -/
@[simp]
lemma mem_closedBallSetMap {X V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {H : X → V}
    {r : ℝ} {hr : 0 ≤ r} {x : X} {v : V} :
    v ∈ closedBallSetMap H hr x ↔ v ∈ Metric.closedBall (H x) r := Iff.rfl

/-- For any continuous map $H : X \to V$ into a real normed space and any positive radius $r > 0$,
the closed-ball set-valued map $x \mapsto \overline{B}(H(x), r)$ is lower semicontinuous. -/
theorem isLowerSemicontinuous_closedBall {X V : Type*} [TopologicalSpace X]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {H : X → V} (hH : Continuous H) {r : ℝ}
    (hr : 0 < r) :
    PaperLib.SetValued.IsLowerSemicontinuous (fun x ↦ Metric.closedBall (H x) r) := by
  intro O hO
  rw [isOpen_iff_mem_nhds]
  rintro a ⟨u, huB, huO⟩
  obtain ⟨l, hl, hball⟩ := Metric.isOpen_iff.mp hO u huO
  have hnhds : {x : X | dist (H x) (H a) < l} ∈ 𝓝 a :=
    hH.continuousAt (Metric.ball_mem_nhds (H a) hl)
  refine mem_of_superset hnhds fun x hx ↦ ?_
  have hdist :
      Metric.hausdorffDist (Metric.closedBall (H x) r) (Metric.closedBall (H a) r) < l := by
    rw [Metric.hausdorffDist_closedBall_eq_norm_sub (H x) (H a) hr, ← dist_eq_norm]
    exact hx
  have hfin : Metric.hausdorffEDist (Metric.closedBall (H x) r) (Metric.closedBall (H a) r) ≠ ⊤ :=
    Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded (Metric.nonempty_closedBall.mpr hr.le)
      (Metric.nonempty_closedBall.mpr hr.le) Metric.isBounded_closedBall Metric.isBounded_closedBall
  obtain ⟨v, hvB, hvu⟩ := Metric.exists_dist_lt_of_hausdorffDist_lt' huB hdist hfin
  exact ⟨v, hvB, hball hvu⟩

/-- Bundled `ClosedConvexSet` formulation of `isLowerSemicontinuous_closedBall`. -/
theorem isLowerSemicontinuous_closedBallSetMap {X V : Type*} [TopologicalSpace X]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {H : X → V} (hH : Continuous H) {r : ℝ}
    (hr : 0 < r) :
    PaperLib.SetValued.IsLowerSemicontinuous (fun x ↦ (closedBallSetMap H hr.le x : Set V)) :=
  isLowerSemicontinuous_closedBall hH hr

/-- **Michael's continuous selection extension theorem** on a closed subset: let $X$ be a normal
paracompact space, $A \subseteq X$ a closed subset, $V$ a real Banach space, and
$\Theta : X \to \mathcal{P}(V)$ a lower semicontinuous map with nonempty closed convex values.
Every continuous selection $f : A \to V$ satisfying $f(x) \in \Theta(x)$ on $A$ extends to a
continuous map $F \in C(X, V)$ satisfying $F|_A = f$ and $F(x) \in \Theta(x)$ for all $x \in X$. -/
theorem michael_selection_extension {X V : Type*} [TopologicalSpace X] [NormalSpace X]
    [ParacompactSpace X] [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] {A : Set X}
    (hA : IsClosed A) {Θ : X → Set V} (hΘ : PaperLib.SetValued.IsLowerSemicontinuous Θ)
    (hvals : ∀ x, (Θ x).Nonempty ∧ IsClosed (Θ x) ∧ Convex ℝ (Θ x))
    {f : A → V} (hf : Continuous f) (hfΘ : ∀ x : A, f x ∈ Θ x.1) :
    ∃ F : C(X, V), (∀ x : A, F x.1 = f x) ∧ ∀ x : X, F x ∈ Θ x := by
  classical
  let ψ : X → Set V := fun x ↦ if hx : x ∈ A then {f ⟨x, hx⟩} else Θ x
  have hψ_sub : ∀ x : X, ψ x ⊆ Θ x := fun x ↦ by
    simp only [ψ]; split_ifs with hx
    · exact Set.singleton_subset_iff.mpr (hfΘ ⟨x, hx⟩)
    · exact Subset.rfl
  have hψ_vals : ∀ x : X, (ψ x).Nonempty ∧ IsClosed (ψ x) ∧ Convex ℝ (ψ x) := fun x ↦ by
    simp only [ψ]; split_ifs with hx
    · exact ⟨Set.singleton_nonempty _, isClosed_singleton, convex_singleton _⟩
    · exact hvals x
  have hψ_lsc : PaperLib.SetValued.IsLowerSemicontinuous ψ := by
    intro O hO; rw [isOpen_iff_mem_nhds]; intro a haO
    by_cases ha : a ∈ A
    · have hfO : f ⟨a, ha⟩ ∈ O := by
        obtain ⟨v, hvψ, hvO⟩ := haO
        simp only [ψ, ha, ↓reduceDIte, Set.mem_singleton_iff] at hvψ
        rwa [← hvψ]
      obtain ⟨W, hWo, hW_eq⟩ := isOpen_induced_iff.mp (hO.preimage hf)
      have haW : a ∈ W := by
        have : (⟨a, ha⟩ : A) ∈ f ⁻¹' O := hfO
        rwa [← hW_eq] at this
      have haΘ : a ∈ {x : X | (Θ x ∩ O).Nonempty} := ⟨f ⟨a, ha⟩, hfΘ ⟨a, ha⟩, hfO⟩
      have hnhds : W ∩ {x : X | (Θ x ∩ O).Nonempty} ∈ 𝓝 a :=
        (hWo.inter (hΘ O hO)).mem_nhds ⟨haW, haΘ⟩
      refine mem_of_superset hnhds fun x ⟨hxW, hxΘ⟩ ↦ ?_
      simp only [Set.mem_ofPred_eq, ψ]; split_ifs with hx
      · have hfxO : f ⟨x, hx⟩ ∈ O := by
          have : (⟨x, hx⟩ : A) ∈ Subtype.val ⁻¹' W := hxW
          rwa [hW_eq] at this
        exact ⟨f ⟨x, hx⟩, Set.mem_singleton _, hfxO⟩
      · exact hxΘ
    · have haΘ : (Θ a ∩ O).Nonempty := by
        simpa only [Set.mem_ofPred_eq, ψ, ha, ↓reduceDIte] using haO
      have hnhds : Aᶜ ∩ {x : X | (Θ x ∩ O).Nonempty} ∈ 𝓝 a :=
        (hA.isOpen_compl.inter (hΘ O hO)).mem_nhds ⟨ha, haΘ⟩
      refine mem_of_superset hnhds fun x ⟨hxA, hxΘ⟩ ↦ ?_
      have hxnot : x ∉ A := hxA
      simpa only [Set.mem_ofPred_eq, ψ, hxnot, ↓reduceDIte] using hxΘ
  obtain ⟨F, hFψ⟩ := PaperLib.SetValued.michael_selection hψ_lsc hψ_vals
  refine ⟨F, fun x ↦ ?_, fun x ↦ hψ_sub x (hFψ x)⟩
  have hmem : F x.1 ∈ ψ x.1 := hFψ x.1
  simpa only [ψ, x.2, ↓reduceDIte, Set.mem_singleton_iff] using hmem

/-- Bundled `ClosedConvexSet` formulation of Michael's continuous selection extension theorem. -/
theorem michael_continuous_selection {X V : Type*} [TopologicalSpace X] [NormalSpace X]
    [ParacompactSpace X] [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] {A : Set X}
    (hA : IsClosed A) {φ : X → ClosedConvexSet V}
    (hφ : PaperLib.SetValued.IsLowerSemicontinuous (fun x ↦ (φ x : Set V)))
    {f : A → V} (hf : Continuous f) (hfφ : ∀ x : A, f x ∈ φ x.1) :
    ∃ F : C(X, V), (∀ x : A, F x.1 = f x) ∧ ∀ x : X, F x ∈ φ x :=
  michael_selection_extension hA hφ (fun x ↦ ⟨(φ x).nonempty, (φ x).isClosed, (φ x).convex⟩) hf hfφ

/-- Specialization of Michael's continuous selection extension theorem to metrizable domains. -/
theorem michael_continuous_selection_of_metrizableSpace {X V : Type*} [TopologicalSpace X]
    [MetrizableSpace X] [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] {A : Set X}
    (hA : IsClosed A) {φ : X → ClosedConvexSet V}
    (hφ : PaperLib.SetValued.IsLowerSemicontinuous (fun x ↦ (φ x : Set V)))
    {f : A → V} (hf : Continuous f) (hfφ : ∀ x : A, f x ∈ φ x.1) :
    ∃ F : C(X, V), (∀ x : A, F x.1 = f x) ∧ ∀ x : X, F x ∈ φ x := by
  have _ := TopologicalSpace.paracompactSpace_of_metrizableSpace X
  have _ := TopologicalSpace.normalSpace_of_metrizableSpace X
  exact michael_continuous_selection hA hφ hf hfφ

end SetValued

/-! ### 4. Bounded Kuratowski Embeddings, Banach Isometries, and Baire Category -/

namespace Metric

/-- On a bounded metric space $X$, the unbasepointed Kuratowski embedding
$X \to (X \to_b \mathbb{R})$ sending $x \in X$ to the bounded continuous distance function
$p \mapsto \mathrm{dist}(x, p)$. -/
noncomputable def kuratowskiBoundedEmbedding {X : Type*} [MetricSpace X] [BoundedSpace X] (x : X) :
    X →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun p : X ↦ dist x p, continuous_const.dist continuous_id⟩
    (Metric.diam (Set.univ : Set X))
    (fun p q ↦ by
      rw [ContinuousMap.coe_mk, Real.dist_eq, dist_comm x p, dist_comm x q]
      exact (abs_dist_sub_le p q x).trans
        (Metric.dist_le_diam_of_mem BoundedSpace.bounded_univ (Set.mem_univ p) (Set.mem_univ q)))

/-- Pointwise evaluation of `Metric.kuratowskiBoundedEmbedding`. -/
@[simp]
lemma kuratowskiBoundedEmbedding_apply {X : Type*} [MetricSpace X] [BoundedSpace X] (x p : X) :
    kuratowskiBoundedEmbedding x p = dist x p := by rfl

/-- Uniform upper bound on the supremum norm of `kuratowskiBoundedEmbedding x` when all pairwise
distances in $X$ are bounded by $C \ge 0$. -/
theorem norm_kuratowskiBoundedEmbedding_le_of_forall_dist_le {X : Type*} [MetricSpace X]
    [BoundedSpace X] {x : X} {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ y z : X, dist y z ≤ C) :
    ‖kuratowskiBoundedEmbedding x‖ ≤ C := by
  rw [BoundedContinuousFunction.norm_le hC0]; intro p
  rw [kuratowskiBoundedEmbedding_apply, Real.norm_of_nonneg dist_nonneg]; exact hC x p

/-- On any bounded metric space $X$, the unbasepointed Kuratowski map
$x \mapsto \mathrm{dist}(x, \cdot)$ is an isometric embedding into $X \to_b \mathbb{R}$. -/
theorem isometry_kuratowskiBoundedEmbedding {X : Type*} [MetricSpace X] [BoundedSpace X] :
    Isometry (kuratowskiBoundedEmbedding (X := X)) := by
  refine Isometry.of_dist_eq fun x y ↦ le_antisymm ?_ ?_
  · refine (BoundedContinuousFunction.dist_le dist_nonneg).mpr fun p ↦ ?_
    rw [kuratowskiBoundedEmbedding_apply, kuratowskiBoundedEmbedding_apply, Real.dist_eq]
    exact abs_dist_sub_le x y p
  · have hle := BoundedContinuousFunction.dist_coe_le_dist (f := kuratowskiBoundedEmbedding x)
      (g := kuratowskiBoundedEmbedding y) y
    simpa [kuratowskiBoundedEmbedding_apply, Real.dist_eq, abs_of_nonneg dist_nonneg] using hle

/-- Every metric space $Z$ admits an isometric embedding into a real Banach space $V$ in the same
type universe. -/
theorem exists_banach_isometry (Z : Type u) [MetricSpace Z] :
    ∃ (V : Type u) (_ : NormedAddCommGroup V) (_ : NormedSpace ℝ V) (_ : CompleteSpace V)
      (H : Z → V), Isometry H := by
  refine ⟨Z →ᵇ ℝ, inferInstance, inferInstance, inferInstance, ?_⟩
  by_cases hZ : Nonempty Z
  · obtain ⟨o⟩ := hZ
    exact ⟨TauCeti.kuratowskiEmbedding o, TauCeti.isometry_kuratowskiEmbedding o⟩
  · have : IsEmpty Z := not_nonempty_iff.mp hZ
    exact ⟨isEmptyElim, Isometry.of_dist_eq fun z ↦ isEmptyElim z⟩

end Metric

namespace TopologicalSpace

/-- Every $G_\delta$ subset of a completely metrizable topological space is a Baire space. -/
theorem isGδ_baireSpace {X : Type*} [TopologicalSpace X]
    [TopologicalSpace.IsCompletelyMetrizableSpace X] {s : Set X} (hs : IsGδ s) : BaireSpace s := by
  have _ := hs.isCompletelyMetrizableSpace; infer_instance

end TopologicalSpace

/-! ### 5. Non-Degenerate Positive and Sharpness Witnesses -/

namespace Metric

/-- Positive witness: on $\mathbb{R}$, the closed intervals $\{[3n, 3n + 1]\}_{n \in \mathbb{N}}$
form a uniformly separated (hence discrete) family of nonempty closed subsets admitting a locally
finite partition of unity equal to $1$ on each interval. -/
theorem exists_isUniformlySeparatedFamily_real :
    ∃ S : ℕ → Set ℝ, (∀ n, (S n).Nonempty ∧ IsClosed (S n)) ∧
      IsUniformlySeparatedFamily S ∧ TopologicalSpace.IsDiscreteFamily S ∧
      ∃ u : ℕ → C(ℝ, ℝ), TopologicalSpace.IsLocallyFinitePOU u ∧
        ∀ n : ℕ, ∀ x ∈ S n, u n x = 1 := by
  let S : ℕ → Set ℝ := fun n ↦ Set.Icc (3 * (n : ℝ)) (3 * (n : ℝ) + 1)
  have hne_cl : ∀ n, (S n).Nonempty ∧ IsClosed (S n) := fun n ↦
    ⟨⟨3 * (n : ℝ), by simp [S]⟩, isClosed_Icc⟩
  have hsep : IsUniformlySeparatedFamily S := by
    refine ⟨2, by norm_num, fun i j hij x hx y hy ↦ ?_⟩
    rw [Real.dist_eq]
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have hij' : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
      have : 2 ≤ y - x := by linarith [hx.2, hy.1]
      rw [abs_sub_comm, abs_of_nonneg (by linarith)]
      exact this
    · have hji' : (j : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
      have : 2 ≤ x - y := by linarith [hy.2, hx.1]
      rw [abs_of_nonneg (by linarith)]
      exact this
  have hdisc : TopologicalSpace.IsDiscreteFamily S := hsep.isDiscreteFamily
  obtain ⟨u, hu, hu_one⟩ :=
    TopologicalSpace.exists_locallyFinitePOU_eq_one_on_discrete hdisc (fun n ↦ (hne_cl n).2)
  exact ⟨S, hne_cl, hsep, hdisc, u, hu, hu_one⟩

/-- Sharpness witness: on $\mathbb{R}$, a discrete family of nonempty closed singletons need not be
uniformly separated. -/
theorem exists_isDiscreteFamily_not_isUniformlySeparatedFamily_real :
    ∃ S : ℕ → Set ℝ, (∀ n, (S n).Nonempty ∧ IsClosed (S n)) ∧
      TopologicalSpace.IsDiscreteFamily S ∧ ¬ IsUniformlySeparatedFamily S := by
  let f : ℕ → ℝ := fun n ↦
    if n % 2 = 0 then ((n / 2 : ℕ) : ℝ) else ((n / 2 : ℕ) : ℝ) + 1 / ((n / 2 : ℕ) + 2 : ℝ)
  have hf_even : ∀ k : ℕ, f (2 * k) = (k : ℝ) := fun k ↦ by
    simp [f, Nat.mul_div_right k (by decide : 0 < 2)]
  have hf_odd : ∀ k : ℕ, f (2 * k + 1) = (k : ℝ) + 1 / ((k : ℝ) + 2) := fun k ↦ by
    have hdiv : (2 * k + 1) / 2 = k := by omega
    simp [f, hdiv]
  have hf_bounds : ∀ n : ℕ, ((n / 2 : ℕ) : ℝ) ≤ f n ∧ f n < ((n / 2 : ℕ) : ℝ) + 1 := fun n ↦ by
    simp only [f]
    split_ifs
    · exact ⟨le_rfl, by linarith⟩
    · have hpos : (0 : ℝ) < 1 / ((n / 2 : ℕ) + 2 : ℝ) := by positivity
      have hlt : 1 / ((n / 2 : ℕ) + 2 : ℝ) < 1 := by
        rw [div_lt_one (by positivity : (0 : ℝ) < (n / 2 : ℕ) + 2)]
        have : (0 : ℝ) ≤ (n / 2 : ℕ) := Nat.cast_nonneg _
        linarith
      exact ⟨by linarith, by linarith⟩
  have hf_inj : Function.Injective f := by
    intro m n hmn
    have hm := hf_bounds m
    have hn := hf_bounds n
    have hdiv_eq : m / 2 = n / 2 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle : ((m / 2 : ℕ) : ℝ) + 1 ≤ ((n / 2 : ℕ) : ℝ) := by
          exact_mod_cast Nat.succ_le_of_lt hlt
        linarith
      · have hle : ((n / 2 : ℕ) : ℝ) + 1 ≤ ((m / 2 : ℕ) : ℝ) := by
          exact_mod_cast Nat.succ_le_of_lt hgt
        linarith
    have hmod_eq : m % 2 = n % 2 := by
      have hm2 : m % 2 = 0 ∨ m % 2 = 1 := by omega
      have hn2 : n % 2 = 0 ∨ n % 2 = 1 := by omega
      rcases hm2 with hm0 | hm1 <;> rcases hn2 with hn0 | hn1
      · omega
      · exfalso
        have hpos : (0 : ℝ) < 1 / ((n / 2 : ℕ) + 2 : ℝ) := by positivity
        simp only [f, hm0, ↓reduceIte, hn1, Nat.one_ne_zero, hdiv_eq] at hmn
        linarith
      · exfalso
        have hpos : (0 : ℝ) < 1 / ((n / 2 : ℕ) + 2 : ℝ) := by positivity
        simp only [f, hm1, Nat.one_ne_zero, ↓reduceIte, hn0, hdiv_eq] at hmn
        linarith
      · omega
    omega
  let S : ℕ → Set ℝ := fun n ↦ {f n}
  have hdisj : Pairwise (Disjoint on S) := fun m n hmn ↦
    Set.disjoint_singleton.mpr fun h ↦ hmn (hf_inj h)
  have hlf : LocallyFinite S := fun x ↦ by
    refine ⟨Metric.ball x 1, Metric.ball_mem_nhds x one_pos, ?_⟩
    refine (Set.finite_lt_nat (2 * (Nat.ceil (max x 0) + 3))).subset fun n hn ↦ ?_
    obtain ⟨y, hyS, hyB⟩ := hn
    rw [Set.mem_singleton_iff] at hyS
    subst hyS
    have hdist : |f n - x| < 1 := by simpa [Metric.mem_ball, Real.dist_eq] using hyB
    have hfn_le : f n < x + 1 := (abs_sub_lt_iff.mp hdist).1 |> fun h ↦ by linarith
    have hle_ceil : x ≤ (Nat.ceil (max x 0) : ℝ) := (le_max_left x 0).trans (Nat.le_ceil _)
    have hdiv_lt : ((n / 2 : ℕ) : ℝ) < ((Nat.ceil (max x 0) + 2 : ℕ) : ℝ) := by
      push_cast; linarith [(hf_bounds n).1]
    have hdiv_nat : n / 2 < Nat.ceil (max x 0) + 2 := by exact_mod_cast hdiv_lt
    change n < 2 * (Nat.ceil (max x 0) + 3)
    omega
  have hdisc : TopologicalSpace.IsDiscreteFamily S :=
    TopologicalSpace.isDiscreteFamily_of_locallyFinite_pairwise_disjoint_isClosed hlf hdisj
      (fun _ ↦ isClosed_singleton)
  have hnot_sep : ¬ IsUniformlySeparatedFamily S := by
    rintro ⟨δ, hδ, hsep⟩
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hδ
    have hle := hsep (2 * k) (2 * k + 1) (by omega) (f (2 * k)) rfl (f (2 * k + 1)) rfl
    rw [hf_even, hf_odd, Real.dist_eq] at hle
    have hsub : (k : ℝ) - ((k : ℝ) + 1 / ((k : ℝ) + 2)) = -(1 / ((k : ℝ) + 2)) := by ring
    rw [hsub, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 1 / ((k : ℝ) + 2))] at hle
    have hstep : 1 / ((k : ℝ) + 2) < 1 / ((k : ℝ) + 1) :=
      one_div_lt_one_div_of_lt (by positivity) (by linarith)
    linarith
  exact ⟨S, fun n ↦ ⟨Set.singleton_nonempty _, isClosed_singleton⟩, hdisc, hnot_sep⟩

end Metric

namespace SetValued

/-- Positive witness for `SetValued.michael_selection_extension`: extending a nonconstant map on
the closed subset $\{0, 1\} \subseteq \mathbb{R}$ inside the lower semicontinuous closed-ball map
$x \mapsto \overline{B}(x, 1)$. -/
theorem exists_michael_selection_extension_real :
    ∃ F : C(ℝ, ℝ), F 0 = 1 / 2 ∧ F 1 = 3 / 2 ∧ ∀ x : ℝ, F x ∈ Metric.closedBall x 1 := by
  let A : Set ℝ := {0, 1}
  have hA : IsClosed A := isClosed_singleton.union isClosed_singleton
  let f : A → ℝ := fun x ↦ x.1 + 1 / 2
  have hf : Continuous f := continuous_subtype_val.add continuous_const
  have hφ : PaperLib.SetValued.IsLowerSemicontinuous (fun x : ℝ ↦ Metric.closedBall x 1) :=
    isLowerSemicontinuous_closedBall continuous_id one_pos
  have hfφ : ∀ x : A, f x ∈ Metric.closedBall x.1 1 := fun x ↦ by
    rw [Metric.mem_closedBall, Real.dist_eq]
    norm_num [f]
  obtain ⟨F, hFA, hFball⟩ := michael_selection_extension hA hφ
    (fun x ↦ ⟨Metric.nonempty_closedBall.mpr zero_le_one, Metric.isClosed_closedBall,
      convex_closedBall x 1⟩) hf hfφ
  refine ⟨F, ?_, ?_, hFball⟩
  · have h0 := hFA ⟨0, Or.inl rfl⟩
    rw [h0]
    norm_num [f]
  · have h1 := hFA ⟨1, Or.inr rfl⟩
    rw [h1]
    norm_num [f]

end SetValued
