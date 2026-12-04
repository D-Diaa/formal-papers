module

public import PaperLib.Analysis.MetricGraph.RealTree
public import PaperLib.Topology.Connected.TopologicalTree
import Mathlib.Analysis.Normed.Lp.PiLp

/-!
# Compact Metric Trees, Geodesic Arcs, and Tripod Medians

This module develops the intrinsic metric geometry of finite, nontrivial compact metric trees:
compact connected metric spaces `(T, d)` that are topological trees
(`TopologicalSpace.IsTopologicalTree T`) and geodesic metric spaces
(`TauCeti.IsGeodesicSpace T`). Because `IsTopologicalTree` requires a finite acyclic graph
decomposition, `IsCompactMetricTree` models finite metric trees (with finitely many leaves and
branch points), rather than general compact real trees that may have infinitely many leaves.

## Main declarations

* `Metric.IsCompactMetricTree`, `Metric.isCompactMetricTree_def`,
  `Metric.isCompactMetricTree_iff`: predicate characterizing compact metric trees, with
  projections to `TopologicalSpace.IsTopologicalTree`, `TauCeti.IsGeodesicSpace`, `CompactSpace`,
  `ConnectedSpace`, `T2Space`, `Nontrivial`, finiteness of `endPoints` and `branchPoints`, and
  `2 ≤ Nat.card (TopologicalSpace.endPoints T)`.
* `Metric.mem_metricSegment_trans_left`, `Metric.mem_metricSegment_trans_right`,
  `Metric.metricSegment_inter_of_mem`: general transitivity and subdivision-intersection lemmas
  for `Metric.metricSegment`.
* `Metric.IsCompactMetricTree.isArcBetween_metricSegment`,
  `Metric.IsCompactMetricTree.isClosed_metricSegment`,
  `Metric.IsCompactMetricTree.metricSegment_union_of_mem`,
  `Metric.IsCompactMetricTree.isRealTree`: identification of `Metric.metricSegment` with unique
  topological arcs and proof that every compact metric tree is a `Metric.IsRealTree`.
* `Metric.IsCompactMetricTree.treeMedian_unique`, `Metric.treeMedian`,
  `Metric.IsCompactMetricTree.treeMedian_spec`,
  `Metric.IsCompactMetricTree.treeMedian_eq_of_mem_metricSegment`,
  `Metric.IsCompactMetricTree.treeMedian_symm_right`,
  `Metric.IsCompactMetricTree.treeMedian_eq_left_iff`,
  `Metric.IsCompactMetricTree.treeMedian_eq_right_iff`,
  `Metric.IsCompactMetricTree.treeMedian_mem_branchPoints`: unique tripod median point
  `treeMedian T r s t` where geodesics from `r` to `s` and `t` meet `[s, t]`.
* `Metric.IsCompactMetricTree.exists_endPoint_mem_metricSegment_left`,
  `Metric.IsCompactMetricTree.exists_endPoint_mem_metricSegment_right`,
  `Metric.IsCompactMetricTree.exists_endPoint_treeMedian_eq_of_mem_branchPoints`,
  `Metric.IsCompactMetricTree.mem_branchPoints_of_endPoint_treeMedian_interior`: leaf-extension
  theorems showing every direction extends to an intrinsic leaf (`endPoints T`) and branch points
  are precisely the interior meeting points of paths from leaves.
* `Metric.isCompactMetricTree_Icc`, `Metric.endPoints_Icc_eq`,
  `Metric.branchPoints_Icc_empty`: compact metric tree structure, endpoints, and branch points
  for compact real intervals.
-/

public section

namespace Metric

open Set Function TopologicalSpace TauCeti

section CompactMetricTreeDefs

/-- A metric space `(T, d)` is a *compact metric tree* if it is a topological tree (a compact
connected Hausdorff space admitting a finite graph decomposition without cycles) and a geodesic
metric space. In particular, `IsCompactMetricTree` models finite, nontrivial compact metric
trees (with finitely many leaves and branch points), rather than general compact real trees
that may have infinitely many leaves. -/
@[expose]
def IsCompactMetricTree (T : Type*) [MetricSpace T] : Prop :=
  TopologicalSpace.IsTopologicalTree T ∧ TauCeti.IsGeodesicSpace T

lemma isCompactMetricTree_def (T : Type*) [MetricSpace T] :
    IsCompactMetricTree T =
      (TopologicalSpace.IsTopologicalTree T ∧ TauCeti.IsGeodesicSpace T) := rfl

lemma isCompactMetricTree_iff (T : Type*) [MetricSpace T] :
    IsCompactMetricTree T ↔
      TopologicalSpace.IsTopologicalTree T ∧ TauCeti.IsGeodesicSpace T := Iff.rfl

end CompactMetricTreeDefs

section BasicProperties

variable {T : Type*} [MetricSpace T]

lemma IsCompactMetricTree.isTopologicalTree (hT : IsCompactMetricTree T) :
    TopologicalSpace.IsTopologicalTree T := hT.1

lemma IsCompactMetricTree.isGeodesicSpace (hT : IsCompactMetricTree T) :
    TauCeti.IsGeodesicSpace T := hT.2

lemma IsCompactMetricTree.compactSpace (hT : IsCompactMetricTree T) : CompactSpace T :=
  hT.isTopologicalTree.compactSpace

lemma IsCompactMetricTree.connectedSpace (hT : IsCompactMetricTree T) : ConnectedSpace T :=
  hT.isTopologicalTree.connectedSpace

lemma IsCompactMetricTree.t2Space (hT : IsCompactMetricTree T) : T2Space T :=
  hT.isTopologicalTree.t2Space

lemma IsCompactMetricTree.nontrivial (hT : IsCompactMetricTree T) : Nontrivial T :=
  hT.isTopologicalTree.nontrivial

lemma IsCompactMetricTree.endPoints_finite (hT : IsCompactMetricTree T) :
    (TopologicalSpace.endPoints T).Finite :=
  hT.isTopologicalTree.endPoints_finite

lemma IsCompactMetricTree.two_le_card_endPoints (hT : IsCompactMetricTree T) :
    2 ≤ Nat.card (TopologicalSpace.endPoints T) :=
  hT.isTopologicalTree.two_le_card_endPoints

lemma IsCompactMetricTree.branchPoints_finite (hT : IsCompactMetricTree T) :
    (TopologicalSpace.branchPoints T).Finite :=
  hT.isTopologicalTree.branchPoints_finite

/-- Left transitivity along `Metric.metricSegment`: if `x ∈ metricSegment X s t` and
`y ∈ metricSegment X s x`, then `y ∈ metricSegment X s t`. -/
lemma mem_metricSegment_trans_left {X : Type*} [PseudoMetricSpace X] {s t x y : X}
    (hx : x ∈ metricSegment X s t) (hy : y ∈ metricSegment X s x) :
    y ∈ metricSegment X s t := by
  rw [mem_metricSegment_iff] at hx hy ⊢
  have htri : dist y t ≤ dist y x + dist x t := dist_triangle y x t
  have htri2 : dist s t ≤ dist s y + dist y t := dist_triangle s y t
  linarith

/-- Right transitivity along `Metric.metricSegment`: if `x ∈ metricSegment X s t` and
`y ∈ metricSegment X x t`, then `y ∈ metricSegment X s t`. -/
lemma mem_metricSegment_trans_right {X : Type*} [PseudoMetricSpace X] {s t x y : X}
    (hx : x ∈ metricSegment X s t) (hy : y ∈ metricSegment X x t) :
    y ∈ metricSegment X s t := by
  rw [metricSegment_comm] at hx hy ⊢
  exact mem_metricSegment_trans_left hx hy

/-- In a metric space, `metricSegment X s x ∩ metricSegment X x t = {x}` whenever
`x ∈ metricSegment X s t`. -/
theorem metricSegment_inter_of_mem {X : Type*} [MetricSpace X] {s t x : X}
    (hx : x ∈ metricSegment X s t) :
    metricSegment X s x ∩ metricSegment X x t = {x} := by
  refine Subset.antisymm ?_ (singleton_subset_iff.mpr
    ⟨right_mem_metricSegment s x, left_mem_metricSegment x t⟩)
  intro w hw
  rw [mem_inter_iff, mem_metricSegment_iff, mem_metricSegment_iff] at hw
  rw [mem_metricSegment_iff] at hx
  have htri : dist s t ≤ dist s w + dist w t := dist_triangle s w t
  have hwx : dist w x = 0 := by
    have : 0 ≤ dist w x := dist_nonneg
    rw [dist_comm x w] at hw
    linarith
  exact mem_singleton_iff.mpr (dist_eq_zero.mp hwx)

end BasicProperties

section GeodesicArcIdentification

variable {T : Type*} [MetricSpace T]

private lemma isArcBetween_image_of_isGeodesicSegment
    {γ : ℝ → T} {s t : T} (hγ : TauCeti.IsGeodesicSegment γ s t) (hst : s ≠ t) :
    TopologicalSpace.IsArcBetween (γ '' Icc 0 1) s t := by
  let f : unitInterval → T := fun u ↦ γ u
  have hf_cont : Continuous f := hγ.continuousOn.domRestrict
  have hd : 0 < dist s t := dist_pos.mpr hst
  have hf_inj : Injective f := by
    intro u v huv
    change γ u = γ v at huv
    have hdist : dist (γ u) (γ v) = |(u : ℝ) - (v : ℝ)| * dist s t := hγ.dist_eq u u.2 v v.2
    rw [huv, dist_self] at hdist
    have habs : |(u : ℝ) - (v : ℝ)| = 0 := (mul_eq_zero.mp hdist.symm).resolve_right hd.ne'
    exact Subtype.ext (sub_eq_zero.mp (abs_eq_zero.mp habs))
  have hf_emb : Topology.IsEmbedding f := (hf_cont.isClosedEmbedding hf_inj).isEmbedding
  have hf_rng : range f = γ '' Icc 0 1 := by
    ext x; simp only [f, mem_range, mem_image, Subtype.exists]
    exact ⟨fun ⟨u, hu, hux⟩ ↦ ⟨u, hu, hux⟩, fun ⟨u, hu, hux⟩ ↦ ⟨u, hu, hux⟩⟩
  exact isArcBetween_iff.mpr ⟨f, hf_emb, hf_rng, hγ.source, hγ.target⟩

private lemma IsCompactMetricTree.image_isGeodesicSegment_eq_metricSegment_priv
    (hT : IsCompactMetricTree T) {γ : ℝ → T} {s t : T} (hγ : TauCeti.IsGeodesicSegment γ s t) :
    γ '' Icc 0 1 = metricSegment T s t := by
  by_cases hst : s = t
  · subst hst
    ext x
    simp only [mem_image, metricSegment_self, mem_singleton_iff]
    constructor
    · rintro ⟨u, hu, rfl⟩
      have h0 := hγ.dist_source_apply hu
      rw [dist_self, mul_zero, dist_eq_zero] at h0
      exact h0.symm
    · rintro rfl; exact ⟨0, left_mem_Icc.mpr zero_le_one, hγ.source⟩
  · have harc_γ : TopologicalSpace.IsArcBetween (γ '' Icc 0 1) s t :=
      isArcBetween_image_of_isGeodesicSegment hγ hst
    refine Subset.antisymm hγ.image_Icc_subset_metricSegment fun x hx ↦ ?_
    by_cases hxs : x = s
    · exact hxs ▸ ⟨0, left_mem_Icc.mpr zero_le_one, hγ.source⟩
    · by_cases hxt : x = t
      · exact hxt ▸ ⟨1, right_mem_Icc.mpr zero_le_one, hγ.target⟩
      · obtain ⟨γ₁, hγ₁⟩ := hT.isGeodesicSpace.exists_isGeodesicSegment s x
        obtain ⟨γ₂, hγ₂⟩ := hT.isGeodesicSpace.exists_isGeodesicSegment x t
        have harc₁ : TopologicalSpace.IsArcBetween (γ₁ '' Icc 0 1) s x :=
          isArcBetween_image_of_isGeodesicSegment hγ₁ (Ne.symm hxs)
        have harc₂ : TopologicalSpace.IsArcBetween (γ₂ '' Icc 0 1) x t :=
          isArcBetween_image_of_isGeodesicSegment hγ₂ hxt
        have hinter : (γ₁ '' Icc 0 1) ∩ (γ₂ '' Icc 0 1) = {x} := by
          refine Subset.antisymm ?_ (singleton_subset_iff.mpr
            ⟨⟨1, right_mem_Icc.mpr zero_le_one, hγ₁.target⟩,
             ⟨0, left_mem_Icc.mpr zero_le_one, hγ₂.source⟩⟩)
          rintro z ⟨⟨u, hu, rfl⟩, ⟨v, hv, hvz⟩⟩
          have hz1 : dist s (γ₁ u) + dist (γ₁ u) x = dist s x := by
            rw [hγ₁.dist_source_apply hu, hγ₁.dist_apply_target hu]; ring
          have hz2 : dist x (γ₁ u) + dist (γ₁ u) t = dist x t := by
            rw [← hvz, hγ₂.dist_source_apply hv, hγ₂.dist_apply_target hv]; ring
          rw [mem_metricSegment_iff] at hx
          have hzx : dist (γ₁ u) x = 0 := by
            have htri : dist s t ≤ dist s (γ₁ u) + dist (γ₁ u) t := dist_triangle s (γ₁ u) t
            have : 0 ≤ dist (γ₁ u) x := dist_nonneg
            rw [dist_comm x (γ₁ u)] at hz2
            linarith
          exact mem_singleton_iff.mpr (dist_eq_zero.mp hzx)
        have hunion : TopologicalSpace.IsArcBetween ((γ₁ '' Icc 0 1) ∪ (γ₂ '' Icc 0 1)) s t :=
          harc₁.union harc₂ hinter
        have heq : (γ₁ '' Icc 0 1) ∪ (γ₂ '' Icc 0 1) = γ '' Icc 0 1 :=
          hT.isTopologicalTree.eq_of_isArcBetween hunion harc_γ
        rw [← heq]
        exact Or.inl ⟨1, right_mem_Icc.mpr zero_le_one, hγ₁.target⟩

/-- In a compact metric tree, for any `s ≠ t`, `metricSegment T s t` is the unique topological
arc between `s` and `t`. -/
theorem IsCompactMetricTree.isArcBetween_metricSegment
    (hT : IsCompactMetricTree T) {s t : T} (hst : s ≠ t) :
    TopologicalSpace.IsArcBetween (metricSegment T s t) s t := by
  obtain ⟨γ, hγ⟩ := hT.isGeodesicSpace.exists_isGeodesicSegment s t
  rw [← hT.image_isGeodesicSegment_eq_metricSegment_priv hγ]
  exact isArcBetween_image_of_isGeodesicSegment hγ hst

/-- For every `s, t` in a compact metric tree, `metricSegment T s t` is closed. -/
theorem IsCompactMetricTree.isClosed_metricSegment (hT : IsCompactMetricTree T) (s t : T) :
    IsClosed (metricSegment T s t) := by
  by_cases hst : s = t
  · subst hst; rw [metricSegment_self]; exact isClosed_singleton
  · exact (hT.isArcBetween_metricSegment hst).isContinuum.isClosed

/-- In a compact metric tree, if `x ∈ metricSegment T s t`, then `metricSegment T s t` splits
into `metricSegment T s x ∪ metricSegment T x t`. -/
theorem IsCompactMetricTree.metricSegment_union_of_mem
    (hT : IsCompactMetricTree T) {s t x : T} (hx : x ∈ metricSegment T s t) :
    metricSegment T s x ∪ metricSegment T x t = metricSegment T s t := by
  refine Subset.antisymm (union_subset
    (fun _ hy ↦ mem_metricSegment_trans_left hx hy)
    (fun _ hy ↦ mem_metricSegment_trans_right hx hy)) fun z hz ↦ ?_
  by_cases hst : s = t
  · subst hst
    rw [metricSegment_self, mem_singleton_iff] at hz
    exact Or.inl (hz ▸ left_mem_metricSegment s x)
  · by_cases hxs : x = s
    · subst hxs; exact Or.inr hz
    · by_cases hxt : x = t
      · subst hxt; exact Or.inl hz
      · have harc_sx : IsArcBetween (metricSegment T s x) s x :=
          hT.isArcBetween_metricSegment (Ne.symm hxs)
        have harc_xt : IsArcBetween (metricSegment T x t) x t :=
          hT.isArcBetween_metricSegment hxt
        have hunion : IsArcBetween (metricSegment T s x ∪ metricSegment T x t) s t :=
          harc_sx.union harc_xt (metricSegment_inter_of_mem hx)
        rw [← hT.isTopologicalTree.eq_of_isArcBetween hunion
          (hT.isArcBetween_metricSegment hst)] at hz
        exact hz

end GeodesicArcIdentification

section TripodMedian

variable {T : Type*} [MetricSpace T]

private lemma IsCompactMetricTree.exists_tripod_median
    (hT : IsCompactMetricTree T) (r s t : T) :
    ∃ m : T, m ∈ metricSegment T s t ∧
      dist r s = dist r m + dist m s ∧ dist r t = dist r m + dist m t := by
  by_cases hrP : r ∈ metricSegment T s t
  · refine ⟨r, hrP, by simp, by simp⟩
  · have hrs : r ≠ s := fun h ↦ hrP (h ▸ left_mem_metricSegment s t)
    have hrt : r ≠ t := fun h ↦ hrP (h ▸ right_mem_metricSegment s t)
    have harc_rs : IsArcBetween (metricSegment T r s) r s := hT.isArcBetween_metricSegment hrs
    obtain ⟨m, ⟨hm_rs, hm_st⟩, B, hB_sub, hB_arc, hB_inter⟩ :=
      harc_rs.exists_subarc_inter_eq_singleton (hT.isClosed_metricSegment s t) hrP
        (left_mem_metricSegment s t)
    refine ⟨m, hm_st, (mem_metricSegment_iff.mp hm_rs).symm, ?_⟩
    by_cases hmt : m = t
    · subst hmt; simp
    · have harc_mt : IsArcBetween (metricSegment T m t) m t := hT.isArcBetween_metricSegment hmt
      have hB_mt : B ∩ metricSegment T m t = {m} := by
        refine Subset.antisymm ?_ (singleton_subset_iff.mpr
          ⟨hB_arc.snd_mem, left_mem_metricSegment m t⟩)
        intro x hx
        have hxP : x ∈ metricSegment T s t := mem_metricSegment_trans_right hm_st hx.2
        have : x ∈ B ∩ metricSegment T s t := ⟨hx.1, hxP⟩
        rwa [hB_inter] at this
      have hunion : IsArcBetween (B ∪ metricSegment T m t) r t := hB_arc.union harc_mt hB_mt
      have heq : B ∪ metricSegment T m t = metricSegment T r t :=
        hT.isTopologicalTree.eq_of_isArcBetween hunion (hT.isArcBetween_metricSegment hrt)
      have hm_rt : m ∈ metricSegment T r t := heq ▸ Or.inl hB_arc.snd_mem
      exact (mem_metricSegment_iff.mp hm_rt).symm

/-- Every compact metric tree (`Metric.IsCompactMetricTree`) is a real tree
(`Metric.IsRealTree`). -/
theorem IsCompactMetricTree.isRealTree (hT : IsCompactMetricTree T) : IsRealTree T where
  exists_isGeodesicSegment := hT.isGeodesicSpace.exists_isGeodesicSegment
  isGromovHyperbolicWith_zero := by
    rw [isGromovHyperbolicWith_iff_four_point]
    refine ⟨le_rfl, fun x y z w ↦ ?_⟩
    rw [mul_zero, add_zero]
    obtain ⟨m₁, hm₁_xy, hm₁_zx, hm₁_zy⟩ := hT.exists_tripod_median z x y
    obtain ⟨m₂, hm₂_xy, hm₂_wx, hm₂_wy⟩ := hT.exists_tripod_median w x y
    have hm₁_mem : m₁ ∈ metricSegment T x y := hm₁_xy
    have hm₁_xy_eq := mem_metricSegment_iff.mp hm₁_xy
    have hm₂_xy_eq := mem_metricSegment_iff.mp hm₂_xy
    have htri_zw : dist z w ≤ dist z m₁ + dist m₁ m₂ + dist m₂ w := by
      linarith [dist_triangle z m₁ w, dist_triangle m₁ m₂ w]
    rw [← hT.metricSegment_union_of_mem hm₂_xy] at hm₁_mem
    rcases hm₁_mem with hm₁_xm₂ | hm₁_m₂y
    · have hm₁_xm₂_eq := mem_metricSegment_iff.mp hm₁_xm₂
      refine le_max_of_le_right ?_
      have hxw : dist x w = dist w m₂ + dist x m₂ := by
        rw [dist_comm x w, dist_comm x m₂]; exact hm₂_wx
      have hyz : dist y z = dist z y := dist_comm y z
      have hm₂w : dist m₂ w = dist w m₂ := dist_comm m₂ w
      linarith
    · have hm₁_m₂y_eq := mem_metricSegment_iff.mp hm₁_m₂y
      refine le_max_of_le_left ?_
      have hxz : dist x z = dist z x := dist_comm x z
      have hyw : dist y w = dist w y := dist_comm y w
      have hm₁x : dist x m₁ = dist m₁ x := dist_comm x m₁
      have hm₁₂ : dist m₁ m₂ = dist m₂ m₁ := dist_comm m₁ m₂
      have hm₂w : dist m₂ w = dist w m₂ := dist_comm m₂ w
      linarith

/-- Uniqueness of the tripod median in a compact metric tree. -/
theorem IsCompactMetricTree.treeMedian_unique
    (hT : IsCompactMetricTree T) {r s t m₁ m₂ : T}
    (hm₁_st : m₁ ∈ metricSegment T s t) (hm₁_rs : dist r s = dist r m₁ + dist m₁ s)
    (hm₁_rt : dist r t = dist r m₁ + dist m₁ t)
    (hm₂_st : m₂ ∈ metricSegment T s t) (hm₂_rs : dist r s = dist r m₂ + dist m₂ s)
    (hm₂_rt : dist r t = dist r m₂ + dist m₂ t) : m₁ = m₂ := by
  have hm₁_st' := mem_metricSegment_iff.mp hm₁_st
  have hm₂_st' := mem_metricSegment_iff.mp hm₂_st
  have h1 : 2 * dist r m₁ + dist s t = dist r s + dist r t := by
    rw [dist_comm s m₁] at hm₁_st'
    linarith
  have h2 : 2 * dist r m₂ + dist s t = dist r s + dist r t := by
    rw [dist_comm s m₂] at hm₂_st'
    linarith
  have hrm : dist r m₁ = dist r m₂ := by linarith
  have hms : dist m₁ s = dist m₂ s := by linarith
  rw [dist_comm m₁ s, dist_comm m₂ s] at hms
  exact hT.isRealTree.eq_of_mem_metricSegment_of_dist_eq hm₁_st hm₂_st hms

variable (T) in
/-- The unique *tripod median* `treeMedian T r s t` in a compact metric tree `T`, where the
geodesics from `r` to `s` and `t` first meet `[s, t]`. -/
noncomputable def treeMedian (r s t : T) : T :=
  by
    classical
    exact if hT : IsCompactMetricTree T then
      Classical.choose (hT.exists_tripod_median r s t)
    else s

/-- Defining tripod-median identities for `treeMedian T r s t` in a compact metric tree. -/
theorem IsCompactMetricTree.treeMedian_spec (hT : IsCompactMetricTree T) (r s t : T) :
    treeMedian T r s t ∈ metricSegment T s t ∧
      dist r s = dist r (treeMedian T r s t) + dist (treeMedian T r s t) s ∧
      dist r t = dist r (treeMedian T r s t) + dist (treeMedian T r s t) t := by
  classical
  have hdef : treeMedian T r s t = Classical.choose (hT.exists_tripod_median r s t) := by
    unfold treeMedian
    split_ifs
    rfl
  rw [hdef]
  exact Classical.choose_spec (hT.exists_tripod_median r s t)

/-- Characterization / uniqueness of `treeMedian T r s t`. -/
theorem IsCompactMetricTree.treeMedian_eq_of_mem_metricSegment
    (hT : IsCompactMetricTree T) {r s t m : T}
    (hm_st : m ∈ metricSegment T s t) (hm_rs : dist r s = dist r m + dist m s)
    (hm_rt : dist r t = dist r m + dist m t) :
    treeMedian T r s t = m := by
  obtain ⟨h1, h2, h3⟩ := hT.treeMedian_spec r s t
  exact hT.treeMedian_unique h1 h2 h3 hm_st hm_rs hm_rt

theorem IsCompactMetricTree.treeMedian_symm_right
    (hT : IsCompactMetricTree T) (r s t : T) :
    treeMedian T r t s = treeMedian T r s t := by
  obtain ⟨h1, h2, h3⟩ := hT.treeMedian_spec r s t
  exact hT.treeMedian_eq_of_mem_metricSegment (metricSegment_comm s t ▸ h1) h3 h2

theorem IsCompactMetricTree.treeMedian_eq_left_iff
    (hT : IsCompactMetricTree T) (r s t : T) :
    treeMedian T r s t = s ↔ s ∈ metricSegment T r t := by
  constructor
  · intro h
    obtain ⟨_, _, h3⟩ := hT.treeMedian_spec r s t
    rw [h] at h3
    exact h3.symm
  · intro hs
    exact hT.treeMedian_eq_of_mem_metricSegment (left_mem_metricSegment s t) (by simp)
      (mem_metricSegment_iff.mp hs).symm

theorem IsCompactMetricTree.treeMedian_eq_right_iff
    (hT : IsCompactMetricTree T) (r s t : T) :
    treeMedian T r s t = t ↔ t ∈ metricSegment T r s := by
  rw [← hT.treeMedian_symm_right, hT.treeMedian_eq_left_iff]

private lemma inter_frontier_nonempty_of_isOpen {X : Type*} [TopologicalSpace X]
    {A U : Set X} (hA : IsPreconnected A) (hUo : IsOpen U)
    {x y : X} (hxA : x ∈ A) (hxU : x ∈ U) (hyA : y ∈ A) (hyU : y ∉ U) :
    (A ∩ frontier U).Nonempty := by
  by_contra h_empty
  rw [Set.not_nonempty_iff_eq_empty] at h_empty
  have hsub : A ⊆ U ∪ (closure U)ᶜ := by
    intro z hzA
    by_cases hzU : z ∈ U
    · exact Or.inl hzU
    · right
      intro hz_cl
      have hz_fr : z ∈ frontier U := ⟨hz_cl, by rwa [hUo.interior_eq]⟩
      exact Set.eq_empty_iff_forall_notMem.mp h_empty z ⟨hzA, hz_fr⟩
  obtain ⟨w, -, hwU, hw_not_cl⟩ := hA U (closure U)ᶜ hUo isClosed_closure.isOpen_compl hsub
    ⟨x, hxA, hxU⟩ ⟨y, hyA, fun hy_cl ↦
      Set.eq_empty_iff_forall_notMem.mp h_empty y ⟨hyA, hy_cl, by rwa [hUo.interior_eq]⟩⟩
  exact hw_not_cl (subset_closure hwU)

/-- If `m = treeMedian T r s t` is distinct from `r`, `s`, and `t`, then `m` is an intrinsic
branch point (`m ∈ TopologicalSpace.branchPoints T`). -/
theorem IsCompactMetricTree.treeMedian_mem_branchPoints
    (hT : IsCompactMetricTree T) {r s t : T}
    (hmr : treeMedian T r s t ≠ r) (hms : treeMedian T r s t ≠ s)
    (hmt : treeMedian T r s t ≠ t) :
    treeMedian T r s t ∈ TopologicalSpace.branchPoints T := by
  set m := treeMedian T r s t
  obtain ⟨hm_st, hm_rs, hm_rt⟩ := hT.treeMedian_spec r s t
  have hm_rs' : m ∈ metricSegment T r s := hm_rs.symm
  have hm_rt' : m ∈ metricSegment T r t := hm_rt.symm
  have harc_mr : IsArcBetween (metricSegment T m r) m r := hT.isArcBetween_metricSegment hmr
  have harc_ms : IsArcBetween (metricSegment T m s) m s := hT.isArcBetween_metricSegment hms
  have harc_mt : IsArcBetween (metricSegment T m t) m t := hT.isArcBetween_metricSegment hmt
  have h_rs_inter : metricSegment T m r ∩ metricSegment T m s = {m} := by
    rw [metricSegment_comm m r]; exact metricSegment_inter_of_mem hm_rs'
  have h_rt_inter : metricSegment T m r ∩ metricSegment T m t = {m} := by
    rw [metricSegment_comm m r]; exact metricSegment_inter_of_mem hm_rt'
  have h_st_inter : metricSegment T m s ∩ metricSegment T m t = {m} := by
    rw [metricSegment_comm m s]; exact metricSegment_inter_of_mem hm_st
  rw [TopologicalSpace.mem_branchPoints_iff]
  intro hnot
  have hW_open : IsOpen (({r, s, t} : Set T)ᶜ) :=
    (isClosed_singleton.union (isClosed_singleton.union isClosed_singleton)).isOpen_compl
  have hmW : m ∈ ({r, s, t} : Set T)ᶜ := by simp [hmr, hms, hmt]
  obtain ⟨U, hUo, hmU, hUW, hfront⟩ := hnot (({r, s, t} : Set T)ᶜ) (hW_open.mem_nhds hmW)
  have hrU : r ∉ U := fun hr ↦ hUW hr (Or.inl rfl)
  have hsU : s ∉ U := fun hs ↦ hUW hs (Or.inr (Or.inl rfl))
  have htU : t ∉ U := fun ht ↦ hUW ht (Or.inr (Or.inr rfl))
  obtain ⟨xr, hxr_arc, hxr_front⟩ :=
    inter_frontier_nonempty_of_isOpen harc_mr.isContinuum.isPreconnected hUo
      (left_mem_metricSegment m r) hmU (right_mem_metricSegment m r) hrU
  obtain ⟨xs, hxs_arc, hxs_front⟩ :=
    inter_frontier_nonempty_of_isOpen harc_ms.isContinuum.isPreconnected hUo
      (left_mem_metricSegment m s) hmU (right_mem_metricSegment m s) hsU
  obtain ⟨xt, hxt_arc, hxt_front⟩ :=
    inter_frontier_nonempty_of_isOpen harc_mt.isContinuum.isPreconnected hUo
      (left_mem_metricSegment m t) hmU (right_mem_metricSegment m t) htU
  have hxr_ne_m : xr ≠ m := fun h ↦ hxr_front.2 (by rwa [h, hUo.interior_eq])
  have hxs_ne_m : xs ≠ m := fun h ↦ hxs_front.2 (by rwa [h, hUo.interior_eq])
  have hxt_ne_m : xt ≠ m := fun h ↦ hxt_front.2 (by rwa [h, hUo.interior_eq])
  have hrs_ne : xr ≠ xs := fun h ↦ hxr_ne_m (mem_singleton_iff.mp
    (h_rs_inter ▸ ⟨hxr_arc, h ▸ hxs_arc⟩))
  have hrt_ne : xr ≠ xt := fun h ↦ hxr_ne_m (mem_singleton_iff.mp
    (h_rt_inter ▸ ⟨hxr_arc, h ▸ hxt_arc⟩))
  have hst_ne : xs ≠ xt := fun h ↦ hxs_ne_m (mem_singleton_iff.mp
    (h_st_inter ▸ ⟨hxs_arc, h ▸ hxt_arc⟩))
  have hsub3 : ({xr, xs, xt} : Set T) ⊆ frontier U := by
    rintro z (rfl | rfl | rfl)
    · exact hxr_front
    · exact hxs_front
    · exact hxt_front
  have h3_card : ({xr, xs, xt} : Set T).encard = 3 := by
    rw [encard_insert_of_notMem, encard_pair hst_ne]
    · norm_num
    · simp [hrs_ne, hrt_ne]
  have hle := (encard_le_encard hsub3).trans hfront
  rw [h3_card] at hle
  norm_num at hle

end TripodMedian

section LeafExtensions

variable {T : Type*} [MetricSpace T]

/-- Every direction away from `s` opposite `t` (`s ≠ t`) extends to a leaf `a ∈ endPoints T`
such that `s ∈ metricSegment T a t` (and hence `treeMedian T a s t = s`). -/
theorem IsCompactMetricTree.exists_endPoint_mem_metricSegment_left
    (hT : IsCompactMetricTree T) {s t : T} (hst : s ≠ t) :
    ∃ a ∈ TopologicalSpace.endPoints T, s ∈ metricSegment T a t := by
  by_cases hs_end : s ∈ TopologicalSpace.endPoints T
  · exact ⟨s, hs_end, left_mem_metricSegment s t⟩
  · have hnot_conn : ¬ IsConnected ({s}ᶜ : Set T) :=
      fun hc ↦ hs_end ((hT.isTopologicalTree.mem_endPoints_iff_isConnected_compl s).mpr hc)
    have ht_compl : t ∈ ({s}ᶜ : Set T) := hst.symm
    have hex_y : ∃ y ∈ ({s}ᶜ : Set T), y ∉ connectedComponentIn ({s}ᶜ) t := by
      by_contra hall; push Not at hall
      have heq : ({s}ᶜ : Set T) = connectedComponentIn ({s}ᶜ) t :=
        Subset.antisymm hall (connectedComponentIn_subset _ _)
      exact hnot_conn (heq ▸ isConnected_connectedComponentIn_iff.mpr ht_compl)
    obtain ⟨y, hy_compl, hy_not_comp⟩ := hex_y
    have hs_cont : IsContinuum ({s} : Set T) :=
      isContinuum_iff.mpr ⟨singleton_nonempty s, isCompact_singleton, isConnected_singleton⟩
    obtain ⟨a, ha_comp, ha_end⟩ :=
      hT.isTopologicalTree.nonempty_inter_endPoints_connectedComponentIn_compl hs_cont hy_compl
    have hat : a ≠ t := fun h ↦ hy_not_comp (by
      have hy_a : y ∈ connectedComponentIn ({s}ᶜ) a :=
        (connectedComponentIn_eq ha_comp).symm ▸ mem_connectedComponentIn hy_compl
      rwa [h] at hy_a)
    refine ⟨a, ha_end, ?_⟩
    by_contra hs_not_at
    have harc_at : IsArcBetween (metricSegment T a t) a t := hT.isArcBetween_metricSegment hat
    have hsub_compl : metricSegment T a t ⊆ ({s}ᶜ : Set T) :=
      fun _ hz hzs ↦ hs_not_at ((mem_singleton_iff.mp hzs) ▸ hz)
    have hsub_comp : metricSegment T a t ⊆ connectedComponentIn ({s}ᶜ) a :=
      harc_at.isContinuum.isPreconnected.subset_connectedComponentIn
        (left_mem_metricSegment a t) hsub_compl
    have ht_in_y : t ∈ connectedComponentIn ({s}ᶜ) y :=
      connectedComponentIn_eq ha_comp ▸ hsub_comp (right_mem_metricSegment a t)
    exact hy_not_comp ((connectedComponentIn_eq ht_in_y).symm ▸ mem_connectedComponentIn hy_compl)

/-- Symmetric leaf extension: for `s ≠ t`, there exists a leaf `b ∈ endPoints T` such that
`t ∈ metricSegment T s b` (and hence `treeMedian T b s t = t`). -/
theorem IsCompactMetricTree.exists_endPoint_mem_metricSegment_right
    (hT : IsCompactMetricTree T) {s t : T} (hst : s ≠ t) :
    ∃ b ∈ TopologicalSpace.endPoints T, t ∈ metricSegment T s b := by
  obtain ⟨b, hb_end, ht⟩ := hT.exists_endPoint_mem_metricSegment_left hst.symm
  exact ⟨b, hb_end, metricSegment_comm b s ▸ ht⟩

/-- Conversely, if `ξ ∈ endPoints T` and `m = treeMedian T ξ s t` lies strictly between `s` and
`t`, then `m ∈ TopologicalSpace.branchPoints T`. -/
theorem IsCompactMetricTree.mem_branchPoints_of_endPoint_treeMedian_interior
    (hT : IsCompactMetricTree T) {ξ s t : T} (hξ : ξ ∈ TopologicalSpace.endPoints T)
    (hms : treeMedian T ξ s t ≠ s) (hmt : treeMedian T ξ s t ≠ t) :
    treeMedian T ξ s t ∈ TopologicalSpace.branchPoints T := by
  refine hT.treeMedian_mem_branchPoints ?_ hms hmt
  rintro hmξ
  obtain ⟨hm_st, _, _⟩ := hT.treeMedian_spec ξ s t
  rw [hmξ] at hm_st hms hmt
  have hst : s ≠ t := fun h ↦ hms (by
    subst h; rw [metricSegment_self, mem_singleton_iff] at hm_st; exact hm_st)
  have harc_st : IsArcBetween (metricSegment T s t) s t := hT.isArcBetween_metricSegment hst
  obtain ⟨A₁, A₂, h₁, h₂, _, hinter⟩ := harc_st.exists_split hm_st hms hmt
  exact notMem_endPoints_of_inter_eq_singleton h₁.isContinuum.isPreconnected
    h₂.isContinuum.isPreconnected hinter ⟨s, h₁.fst_mem, hms.symm⟩ ⟨t, h₂.snd_mem, hmt.symm⟩ hξ

/-- If a branch point `b ∈ TopologicalSpace.branchPoints T` lies strictly between `s` and `t`,
then there exists a leaf `ξ ∈ TopologicalSpace.endPoints T` such that `treeMedian T ξ s t = b`. -/
theorem IsCompactMetricTree.exists_endPoint_treeMedian_eq_of_mem_branchPoints
    (hT : IsCompactMetricTree T) {s t b : T}
    (hb_branch : b ∈ TopologicalSpace.branchPoints T)
    (hb_arc : b ∈ metricSegment T s t) (hbs : b ≠ s) (hbt : b ≠ t) :
    ∃ ξ ∈ TopologicalSpace.endPoints T, treeMedian T ξ s t = b := by
  have : LocallyConnectedSpace T := hT.isTopologicalTree.locallyConnectedSpace
  obtain ⟨n, e, he⟩ := (isTopologicalGraph_iff.mp hT.isTopologicalTree.isTopologicalGraph).2.2.2
  obtain ⟨hcov, he_arc, he_inter⟩ := isGraphDecomposition_iff.mp he
  have h_not_int : ∀ i : Fin n, b ∉ arcOpenInterior (e i) := by
    intro i hb_int
    obtain ⟨hbi_mem, hbi_not_end⟩ := mem_arcOpenInterior_iff.mp hb_int
    obtain ⟨_, _, _, harc_uv, hend⟩ := (he_arc i).exists_isArcBetween
    obtain ⟨f, hf, hrng, h0, h1⟩ := isArcBetween_iff.mp harc_uv
    obtain ⟨u, rfl⟩ := hrng ▸ hbi_mem
    have hu0 : 0 < (u : ℝ) := lt_of_le_of_ne (unitInterval.nonneg u) fun h_eq ↦ hbi_not_end <| by
      have hu_z : u = 0 := Subtype.ext h_eq.symm
      rw [hend, hu_z, h0]; exact Or.inl rfl
    have hu1 : (u : ℝ) < 1 := lt_of_le_of_ne (unitInterval.le_one u) fun h_eq ↦ hbi_not_end <| by
      have hu_o : u = 1 := Subtype.ext h_eq
      rw [hend, hu_o, h1]; exact Or.inr rfl
    refine (TopologicalSpace.mem_branchPoints_iff.mp hb_branch) fun V hV ↦ ?_
    have hO : IsOpen (arcOpenInterior (e i)) := he.isOpen_arcOpenInterior i
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp
      (hf.continuous.continuousAt (Filter.inter_mem hV (hO.mem_nhds hb_int)))
    let δ : ℝ := min (ε / 2) (min ((u : ℝ) / 2) ((1 - (u : ℝ)) / 2))
    have hδ : 0 < δ := lt_min (half_pos hε) (lt_min (half_pos hu0) (by linarith))
    have hδ_u : δ ≤ (u : ℝ) / 2 := (min_le_right _ _).trans (min_le_left _ _)
    have hδ_1 : δ ≤ (1 - (u : ℝ)) / 2 := (min_le_right _ _).trans (min_le_right _ _)
    let a : unitInterval := ⟨(u : ℝ) - δ, by linarith, by linarith [unitInterval.le_one u]⟩
    let c : unitInterval := ⟨(u : ℝ) + δ, by linarith [unitInterval.nonneg u], by linarith⟩
    have hau : a < u := Subtype.coe_lt_coe.mp (by dsimp [a]; linarith)
    have huc : u < c := Subtype.coe_lt_coe.mp (by dsimp [c]; linarith)
    have hIcc_sub : Icc a c ⊆ f ⁻¹' (V ∩ arcOpenInterior (e i)) := fun w hw ↦ hball <| by
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_lt]
      have hw1 : (u : ℝ) - δ ≤ (w : ℝ) := Subtype.coe_le_coe.mpr hw.1
      have hw2 : (w : ℝ) ≤ (u : ℝ) + δ := Subtype.coe_le_coe.mpr hw.2
      have hδ_le : δ ≤ ε / 2 := min_le_left _ _
      exact ⟨by linarith, by linarith⟩
    let U : Set T := f '' Ioo a c
    have hUc_eq : Uᶜ = (arcOpenInterior (e i))ᶜ ∪ f '' (Ioo a c)ᶜ := by
      ext z; refine ⟨fun hzU ↦ ?_, ?_⟩
      · by_cases hzO : z ∈ arcOpenInterior (e i)
        · obtain ⟨w, rfl⟩ := hrng ▸ (mem_arcOpenInterior_iff.mp hzO).1
          exact Or.inr ⟨w, fun hw ↦ hzU ⟨w, hw, rfl⟩, rfl⟩
        · exact Or.inl hzO
      · rintro (hzO | ⟨w, hw, rfl⟩) ⟨v, hv, hv_eq⟩
        · exact hzO (hv_eq ▸ (hIcc_sub ⟨hv.1.le, hv.2.le⟩).2)
        · exact hw (hf.injective hv_eq ▸ hv)
    have hUo : IsOpen U := by
      rw [← isClosed_compl_iff, hUc_eq]
      exact hO.isClosed_compl.union
        (isOpen_Ioo.isClosed_compl.isCompact.image hf.continuous).isClosed
    have hfr_sub : frontier U ⊆ {f a, f c} := by
      have hcl_sub : closure U ⊆ f '' Icc a c :=
        closure_minimal (image_mono Ioo_subset_Icc_self)
          (isCompact_Icc.image hf.continuous).isClosed
      rw [frontier, hUo.interior_eq]
      rintro z ⟨hz_cl, hz_notU⟩
      obtain ⟨w, hw_Icc, rfl⟩ := hcl_sub hz_cl
      rcases eq_or_lt_of_le hw_Icc.1 with rfl | haw
      · exact Or.inl rfl
      · rcases eq_or_lt_of_le hw_Icc.2 with rfl | hwc
        · exact Or.inr rfl
        · exact absurd ⟨w, ⟨haw, hwc⟩, rfl⟩ hz_notU
    exact ⟨U, hUo, ⟨u, ⟨hau, huc⟩, rfl⟩, fun _ ⟨w, hw, hfw⟩ ↦ hfw ▸ (hIcc_sub ⟨hw.1.le, hw.2.le⟩).1,
      (encard_le_encard hfr_sub).trans ((encard_insert_le _ _).trans (by norm_num))⟩
  have h_arc_enters_edge : ∀ {p : T} (hpb : p ≠ b),
      ∃ i : Fin n, b ∈ subEndPoints (e i) ∧
        ∃ q ∈ metricSegment T p b, q ≠ b ∧ metricSegment T q b ⊆ e i := by
    intro p hpb
    have harc_pb : IsArcBetween (metricSegment T p b) p b := hT.isArcBetween_metricSegment hpb
    obtain ⟨f, hf, hrng, hf0, hf1⟩ := isArcBetween_iff.mp harc_pb
    have hV_closed : IsClosed (graphVertexSet e \ {b}) := he.graphVertexSet_finite.sdiff.isClosed
    have hb_not_V : b ∉ graphVertexSet e \ {b} := fun h ↦ h.2 rfl
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp
      (hf.continuous.continuousAt (hf1 ▸ hV_closed.isOpen_compl.mem_nhds hb_not_V))
    have hmin_pos : 0 < min (δ / 2) (1 / 2) := lt_min (half_pos hδ) (by norm_num)
    have hmin_le : min (δ / 2) (1 / 2) ≤ 1 / 2 := min_le_right _ _
    let u₀ : unitInterval := ⟨1 - min (δ / 2) (1 / 2), by linarith, by linarith⟩
    have hu₀_lt1 : u₀ < 1 := Subtype.coe_lt_coe.mp (by dsimp [u₀]; linarith)
    have hfu₀_not_V : f u₀ ∉ graphVertexSet e := by
      intro hmem
      have hne_b : f u₀ ≠ b := fun heq ↦ hu₀_lt1.ne (hf.injective (heq.trans hf1.symm))
      refine hball ?_ ⟨hmem, by rwa [hf1, mem_singleton_iff]⟩
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, Set.Icc.coe_one, abs_sub_comm,
        abs_of_nonneg (sub_nonneg.mpr u₀.2.2)]
      dsimp [u₀]
      linarith [min_le_left (δ / 2) (1 / 2)]
    have hfu₀_compl : f u₀ ∈ (graphVertexSet e)ᶜ := hfu₀_not_V
    rw [he.compl_graphVertexSet_eq_iUnion, mem_iUnion] at hfu₀_compl
    obtain ⟨i, hi_int⟩ := hfu₀_compl
    have hsub_u₀ : f '' Icc u₀ 1 ⊆ e i := by
      by_contra hnot_sub
      rw [not_subset] at hnot_sub
      obtain ⟨_, ⟨w, hw, rfl⟩, hw_not_ei⟩ := hnot_sub
      have hw_ne_u₀ : w ≠ u₀ := fun h ↦ hw_not_ei (h ▸ (mem_arcOpenInterior_iff.mp hi_int).1)
      have hu₀_lt_w : u₀ < w := lt_of_le_of_ne hw.1 hw_ne_u₀.symm
      obtain ⟨r, hr_arc, hr_front⟩ :=
        inter_frontier_nonempty_of_isOpen
          (IsArcBetween.subarc hf hu₀_lt_w).isContinuum.isPreconnected
          (he.isOpen_arcOpenInterior i)
          ⟨u₀, ⟨le_rfl, hu₀_lt_w.le⟩, rfl⟩ hi_int
          ⟨w, ⟨hu₀_lt_w.le, le_rfl⟩, rfl⟩
          fun hr_int ↦ hw_not_ei (mem_arcOpenInterior_iff.mp hr_int).1
      have hr_ei : r ∈ e i :=
        (he_arc i).isContinuum.isClosed.closure_subset
          (closure_mono (fun _ h ↦ (mem_arcOpenInterior_iff.mp h).1) hr_front.1)
      have hr_end : r ∈ subEndPoints (e i) := by
        by_contra hnot_end
        exact hr_front.2 (by
          rw [(he.isOpen_arcOpenInterior i).interior_eq]
          exact mem_arcOpenInterior_iff.mpr ⟨hr_ei, hnot_end⟩)
      obtain ⟨t_r, ht_r, htr_eq⟩ := hr_arc
      have htr_ne1 : t_r ≠ 1 := fun h1 ↦ by
        rw [h1] at ht_r htr_eq
        have hw1 : w = 1 := le_antisymm w.2.2 ht_r.2
        exact hw_not_ei (hw1 ▸ htr_eq ▸ hr_ei)
      refine hball ?_ ⟨show f t_r ∈ graphVertexSet e from htr_eq ▸ mem_iUnion.mpr ⟨i, hr_end⟩, ?_⟩
      · rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, Set.Icc.coe_one, abs_sub_comm,
          abs_of_nonneg (sub_nonneg.mpr t_r.2.2)]
        have hle1 : (u₀ : ℝ) ≤ (t_r : ℝ) := Subtype.coe_le_coe.mpr ht_r.1
        dsimp [u₀] at hle1
        linarith [min_le_left (δ / 2) (1 / 2)]
      · rw [hf1, mem_singleton_iff]
        exact fun hrb ↦ htr_ne1 (hf.injective (hrb.trans hf1.symm))
    have hbi : b ∈ e i := hf1 ▸ hsub_u₀ ⟨1, ⟨u₀.2.2, le_rfl⟩, rfl⟩
    have hb_end : b ∈ subEndPoints (e i) := by
      by_contra hnot_end; exact h_not_int i ⟨hbi, hnot_end⟩
    have hsub_arc_eq : f '' Icc u₀ 1 = metricSegment T (f u₀) b := by
      have harc_sub : IsArcBetween (f '' Icc u₀ 1) (f u₀) b := hf1 ▸ IsArcBetween.subarc hf hu₀_lt1
      have hne_u₀b : f u₀ ≠ b := fun h ↦ hu₀_lt1.ne (hf.injective (h.trans hf1.symm))
      exact hT.isTopologicalTree.eq_of_isArcBetween harc_sub
        (hT.isArcBetween_metricSegment hne_u₀b)
    have hfu₀_mem : f u₀ ∈ metricSegment T p b := by
      rw [← hT.isTopologicalTree.eq_of_isArcBetween harc_pb
        (isArcBetween_iff.mpr ⟨f, hf, hrng, hf0, hf1⟩)]
      exact hrng ▸ mem_range_self u₀
    refine ⟨i, hb_end, f u₀, hfu₀_mem,
      fun h ↦ hu₀_lt1.ne (hf.injective (h.trans hf1.symm)), hsub_arc_eq ▸ hsub_u₀⟩
  obtain ⟨i₁, hbi₁_end, q₁, hq₁_arc, hq₁_ne, hq₁_sub⟩ := h_arc_enters_edge hbs.symm
  obtain ⟨i₂, hbi₂_end, q₂, hq₂_arc_tb, hq₂_ne, hq₂_sub_tb⟩ := h_arc_enters_edge hbt.symm
  have hq₂_arc : q₂ ∈ metricSegment T b t := metricSegment_comm t b ▸ hq₂_arc_tb
  have hq₂_sub : metricSegment T b q₂ ⊆ e i₂ := metricSegment_comm q₂ b ▸ hq₂_sub_tb
  have h_not_sub : ∀ {i j : Fin n}, i ≠ j → ¬ (e i ⊆ e j) := by
    intro i j hij hsub
    obtain ⟨φ⟩ := (he_arc i).nonempty_homeomorph_Ioo
    let m := φ.symm ⟨1 / 2, by norm_num, by norm_num⟩
    have hm_int := mem_arcOpenInterior_iff.mp m.2
    exact hm_int.2 (he_inter i j hij ⟨hm_int.1, hsub hm_int.1⟩).1
  have hex_third : ∃ i₃ : Fin n, b ∈ subEndPoints (e i₃) ∧
      ∀ z ∈ e i₃, z ≠ b → z ∉ metricSegment T s t := by
    by_contra h_no_third; push Not at h_no_third
    have h_all_sub : ∀ i : Fin n, b ∈ e i → i = i₁ ∨ i = i₂ := by
      intro i hbi
      have hbi_end : b ∈ subEndPoints (e i) := by
        by_contra hnot_end; exact h_not_int i ⟨hbi, hnot_end⟩
      obtain ⟨z, hzi, hzb, hz_st⟩ := h_no_third i hbi_end
      have hbz_sub : metricSegment T b z ⊆ e i :=
        hT.isTopologicalTree.subset_of_isArcBetween_of_isPreconnected
          (he_arc i).isContinuum.isPreconnected (subEndPoints_subset hbi_end) hzi
          (hT.isArcBetween_metricSegment hzb.symm)
      rw [← hT.metricSegment_union_of_mem hb_arc] at hz_st
      rcases hz_st with hz_sb | hz_bt
      · left
        have hsub_or : z ∈ metricSegment T s q₁ ∨ z ∈ metricSegment T q₁ b := by
          have := hT.metricSegment_union_of_mem hq₁_arc
          rw [← this] at hz_sb
          exact hz_sb
        have hex_w : ∃ w ∈ metricSegment T s b ∩ metricSegment T b z,
            w ≠ b ∧ w ∈ metricSegment T q₁ b := by
          rcases hsub_or with hz_sq₁ | hz_q₁b
          · have hq₁_bz : q₁ ∈ metricSegment T b z := by
              rw [mem_metricSegment_iff]
              have h1 := mem_metricSegment_iff.mp hq₁_arc
              have h2 := mem_metricSegment_iff.mp hz_sq₁
              have h3 := mem_metricSegment_iff.mp hz_sb
              rw [dist_comm b q₁, dist_comm q₁ z, dist_comm b z]
              linarith
            exact ⟨q₁, ⟨hq₁_arc, hq₁_bz⟩, hq₁_ne, left_mem_metricSegment q₁ b⟩
          · exact ⟨z, ⟨hz_sb, right_mem_metricSegment b z⟩, hzb, hz_q₁b⟩
        obtain ⟨w, hw_inter, hwb, hw_q₁b⟩ := hex_w
        have hb_both : b ∈ e i ∩ e i₁ := ⟨subEndPoints_subset hbi_end, subEndPoints_subset hbi₁_end⟩
        have hw_both : w ∈ e i ∩ e i₁ := ⟨hbz_sub hw_inter.2, hq₁_sub hw_q₁b⟩
        by_contra hne_i
        have hb_end' : b ∈ subEndPoints (e i) := (he_inter i i₁ hne_i hb_both).1
        have hw_end' : w ∈ subEndPoints (e i) := (he_inter i i₁ hne_i hw_both).1
        obtain ⟨u, v, huv, harc_i, hend_i⟩ := (he_arc i).exists_isArcBetween
        rw [hend_i, mem_insert_iff, mem_singleton_iff] at hb_end' hw_end'
        have hei_eq : e i = metricSegment T b w := by
          rcases hb_end' with rfl | rfl <;> rcases hw_end' with rfl | rfl
          · exact (hwb rfl).elim
          · exact hT.isTopologicalTree.eq_of_isArcBetween harc_i
              (hT.isArcBetween_metricSegment hwb.symm)
          · exact hT.isTopologicalTree.eq_of_isArcBetween harc_i.symm
              (hT.isArcBetween_metricSegment hwb.symm)
          · exact (hwb rfl).elim
        refine h_not_sub hne_i (hei_eq ▸ fun y hy ↦ hq₁_sub ?_)
        exact metricSegment_comm b q₁ ▸
          mem_metricSegment_trans_left (metricSegment_comm q₁ b ▸ hw_q₁b) hy
      · right
        have hsub_or : z ∈ metricSegment T b q₂ ∨ z ∈ metricSegment T q₂ t := by
          have := hT.metricSegment_union_of_mem hq₂_arc
          rw [← this] at hz_bt
          exact hz_bt
        have hex_w : ∃ w ∈ metricSegment T b t ∩ metricSegment T b z,
            w ≠ b ∧ w ∈ metricSegment T b q₂ := by
          rcases hsub_or with hz_bq₂ | hz_q₂t
          · exact ⟨z, ⟨hz_bt, right_mem_metricSegment b z⟩, hzb, hz_bq₂⟩
          · have hq₂_bz : q₂ ∈ metricSegment T b z := by
              rw [mem_metricSegment_iff]
              have h1 := mem_metricSegment_iff.mp hq₂_arc
              have h2 := mem_metricSegment_iff.mp hz_q₂t
              have h3 := mem_metricSegment_iff.mp hz_bt
              linarith
            exact ⟨q₂, ⟨hq₂_arc, hq₂_bz⟩, hq₂_ne, right_mem_metricSegment b q₂⟩
        obtain ⟨w, hw_inter, hwb, hw_bq₂⟩ := hex_w
        have hb_both : b ∈ e i ∩ e i₂ := ⟨subEndPoints_subset hbi_end, subEndPoints_subset hbi₂_end⟩
        have hw_both : w ∈ e i ∩ e i₂ := ⟨hbz_sub hw_inter.2, hq₂_sub hw_bq₂⟩
        by_contra hne_i
        have hb_end' : b ∈ subEndPoints (e i) := (he_inter i i₂ hne_i hb_both).1
        have hw_end' : w ∈ subEndPoints (e i) := (he_inter i i₂ hne_i hw_both).1
        obtain ⟨u, v, huv, harc_i, hend_i⟩ := (he_arc i).exists_isArcBetween
        rw [hend_i, mem_insert_iff, mem_singleton_iff] at hb_end' hw_end'
        have hei_eq : e i = metricSegment T b w := by
          rcases hb_end' with rfl | rfl <;> rcases hw_end' with rfl | rfl
          · exact (hwb rfl).elim
          · exact hT.isTopologicalTree.eq_of_isArcBetween harc_i
              (hT.isArcBetween_metricSegment hwb.symm)
          · exact hT.isTopologicalTree.eq_of_isArcBetween harc_i.symm
              (hT.isArcBetween_metricSegment hwb.symm)
          · exact (hwb rfl).elim
        refine h_not_sub hne_i (hei_eq ▸ fun y hy ↦ hq₂_sub ?_)
        exact mem_metricSegment_trans_left hw_bq₂ hy
    have hi₁₂ : i₁ ≠ i₂ := by
      rintro rfl
      have hq_both : metricSegment T q₁ b ∩ metricSegment T b q₂ = {b} := by
        refine Subset.antisymm ?_ (singleton_subset_iff.mpr
          ⟨right_mem_metricSegment q₁ b, left_mem_metricSegment b q₂⟩)
        intro w hw
        have hw1 : w ∈ metricSegment T s b := mem_metricSegment_trans_right hq₁_arc hw.1
        have hw2 : w ∈ metricSegment T b t := mem_metricSegment_trans_left hq₂_arc hw.2
        exact metricSegment_inter_of_mem hb_arc ▸ ⟨hw1, hw2⟩
      obtain ⟨h_eq⟩ := he_arc i₁
      have hq₁_ei₁ : q₁ ∈ e i₁ := hq₁_sub (left_mem_metricSegment q₁ b)
      have hq₂_ei₁ : q₂ ∈ e i₁ := hq₂_sub (right_mem_metricSegment b q₂)
      have hb_ei₁ : b ∈ e i₁ := subEndPoints_subset hbi₁_end
      let a₁ : unitInterval := h_eq ⟨q₁, hq₁_ei₁⟩
      let a₂ : unitInterval := h_eq ⟨q₂, hq₂_ei₁⟩
      let ab : unitInterval := h_eq ⟨b, hb_ei₁⟩
      have ha₁_ne : a₁ ≠ ab := fun h ↦ hq₁_ne (congrArg Subtype.val (h_eq.injective h))
      have ha₂_ne : a₂ ≠ ab := fun h ↦ hq₂_ne (congrArg Subtype.val (h_eq.injective h))
      have hab_end : (ab : ℝ) = 0 ∨ (ab : ℝ) = 1 := by
        obtain ⟨c, hc_end, hcb⟩ := mem_subEndPoints_iff.mp hbi₁_end
        have hc_eq : c = ⟨b, hb_ei₁⟩ := Subtype.ext hcb
        have hb_u : h_eq ⟨b, hb_ei₁⟩ ∈ endPoints unitInterval :=
          hc_eq ▸ h_eq.mem_endPoints_of_mem hc_end
        rw [endPoints_unitInterval, mem_insert_iff, mem_singleton_iff] at hb_u
        rcases hb_u with h0 | h1
        · exact Or.inl (congrArg Subtype.val h0)
        · exact Or.inr (congrArg Subtype.val h1)
      have hemb : Topology.IsEmbedding (fun t : unitInterval ↦ (h_eq.symm t).1) :=
        Topology.IsEmbedding.subtypeVal.comp h_eq.symm.isEmbedding
      rcases hab_end with h0 | h1
      · have ha₁_pos : (0 : ℝ) < (a₁ : ℝ) :=
          lt_of_le_of_ne a₁.2.1 (fun h ↦ ha₁_ne (Subtype.ext (h.symm.trans h0.symm)))
        have ha₂_pos : (0 : ℝ) < (a₂ : ℝ) :=
          lt_of_le_of_ne a₂.2.1 (fun h ↦ ha₂_ne (Subtype.ext (h.symm.trans h0.symm)))
        let m_u : unitInterval :=
          ⟨min (a₁ : ℝ) (a₂ : ℝ), le_min a₁.2.1 a₂.2.1, (min_le_left _ _).trans a₁.2.2⟩
        have hm_pos : (0 : ℝ) < (m_u : ℝ) := lt_min ha₁_pos ha₂_pos
        let z : T := (h_eq.symm m_u).1
        have hzb : z ≠ b := fun h ↦ hm_pos.ne' (by
          have hval : (h_eq.symm m_u).1 = (h_eq.symm ab).1 :=
            h.trans (congrArg Subtype.val (h_eq.symm_apply_apply ⟨b, hb_ei₁⟩)).symm
          have : m_u = ab := h_eq.symm.injective (Subtype.ext hval)
          exact (congrArg Subtype.val this).trans h0)
        have h_img_sub : ∀ (a : unitInterval) (ha : (0 : ℝ) < (a : ℝ)) (w : T) (hw : w ∈ e i₁)
            (hwa : h_eq ⟨w, hw⟩ = a) (hm_le : (m_u : ℝ) ≤ (a : ℝ)),
            z ∈ metricSegment T b w := by
          intro a ha w hw hwa hm_le
          have hwb : w ≠ b := fun h ↦ ha.ne' (by
            have : a = ab := hwa.symm.trans (congrArg h_eq (Subtype.ext h))
            exact (congrArg Subtype.val this).trans h0)
          have hab_eq0 : ab = 0 := Subtype.ext h0
          have harc_bw :
              IsArcBetween ((fun t : unitInterval ↦ (h_eq.symm t).1) '' Icc 0 a) b w := by
            have hsub := IsArcBetween.subarc hemb (show (0 : unitInterval) < a from ha)
            have h0_eq : (h_eq.symm 0).1 = b := by
              rw [← hab_eq0]; exact congrArg Subtype.val (h_eq.symm_apply_apply ⟨b, hb_ei₁⟩)
            have ha_eq : (h_eq.symm a).1 = w := by
              rw [← hwa]; exact congrArg Subtype.val (h_eq.symm_apply_apply ⟨w, hw⟩)
            rwa [h0_eq, ha_eq] at hsub
          rw [← hT.isTopologicalTree.eq_of_isArcBetween harc_bw
            (hT.isArcBetween_metricSegment hwb.symm)]
          exact ⟨m_u, ⟨unitInterval.nonneg', hm_le⟩, rfl⟩
        have hz_mem : z ∈ metricSegment T q₁ b ∩ metricSegment T b q₂ :=
          ⟨metricSegment_comm b q₁ ▸ h_img_sub a₁ ha₁_pos q₁ hq₁_ei₁ rfl (min_le_left _ _),
            h_img_sub a₂ ha₂_pos q₂ hq₂_ei₁ rfl (min_le_right _ _)⟩
        rw [hq_both, mem_singleton_iff] at hz_mem
        exact hzb hz_mem
      · have ha₁_lt : (a₁ : ℝ) < 1 :=
          lt_of_le_of_ne a₁.2.2 (fun h ↦ ha₁_ne (Subtype.ext (h.trans h1.symm)))
        have ha₂_lt : (a₂ : ℝ) < 1 :=
          lt_of_le_of_ne a₂.2.2 (fun h ↦ ha₂_ne (Subtype.ext (h.trans h1.symm)))
        let m_u : unitInterval :=
          ⟨max (a₁ : ℝ) (a₂ : ℝ), (le_max_left _ _).trans' a₁.2.1, max_le a₁.2.2 a₂.2.2⟩
        have hm_lt : (m_u : ℝ) < 1 := max_lt ha₁_lt ha₂_lt
        let z : T := (h_eq.symm m_u).1
        have hzb : z ≠ b := fun h ↦ hm_lt.ne (by
          have hval : (h_eq.symm m_u).1 = (h_eq.symm ab).1 :=
            h.trans (congrArg Subtype.val (h_eq.symm_apply_apply ⟨b, hb_ei₁⟩)).symm
          have : m_u = ab := h_eq.symm.injective (Subtype.ext hval)
          exact (congrArg Subtype.val this).trans h1)
        have h_img_sub : ∀ (a : unitInterval) (ha : (a : ℝ) < 1) (w : T) (hw : w ∈ e i₁)
            (hwa : h_eq ⟨w, hw⟩ = a) (hm_ge : (a : ℝ) ≤ (m_u : ℝ)),
            z ∈ metricSegment T b w := by
          intro a ha w hw hwa hm_ge
          have hwb : w ≠ b := fun h ↦ ha.ne (by
            have : a = ab := hwa.symm.trans (congrArg h_eq (Subtype.ext h))
            exact (congrArg Subtype.val this).trans h1)
          have hab_eq1 : ab = 1 := Subtype.ext h1
          have harc_wb :
              IsArcBetween ((fun t : unitInterval ↦ (h_eq.symm t).1) '' Icc a 1) w b := by
            have hsub := IsArcBetween.subarc hemb (show a < (1 : unitInterval) from ha)
            have h1_eq : (h_eq.symm 1).1 = b := by
              rw [← hab_eq1]; exact congrArg Subtype.val (h_eq.symm_apply_apply ⟨b, hb_ei₁⟩)
            have ha_eq : (h_eq.symm a).1 = w := by
              rw [← hwa]; exact congrArg Subtype.val (h_eq.symm_apply_apply ⟨w, hw⟩)
            rwa [ha_eq, h1_eq] at hsub
          rw [metricSegment_comm,
            ← hT.isTopologicalTree.eq_of_isArcBetween harc_wb (hT.isArcBetween_metricSegment hwb)]
          exact ⟨m_u, ⟨hm_ge, unitInterval.le_one'⟩, rfl⟩
        have hz_mem : z ∈ metricSegment T q₁ b ∩ metricSegment T b q₂ :=
          ⟨metricSegment_comm b q₁ ▸ h_img_sub a₁ ha₁_lt q₁ hq₁_ei₁ rfl (le_max_left _ _),
            h_img_sub a₂ ha₂_lt q₂ hq₂_ei₁ rfl (le_max_right _ _)⟩
        rw [hq_both, mem_singleton_iff] at hz_mem
        exact hzb hz_mem
    have he₁₂_inter : e i₁ ∩ e i₂ = {b} := by
      refine Subset.antisymm ?_ (singleton_subset_iff.mpr
        ⟨subEndPoints_subset hbi₁_end, subEndPoints_subset hbi₂_end⟩)
      intro x hx
      have hx_end := he_inter i₁ i₂ hi₁₂ hx
      by_contra hxb
      have hxb' : x ≠ b := hxb
      have h_eq1 : e i₁ = metricSegment T b x := by
        obtain ⟨u, v, _, harc_1, hend_1⟩ := (he_arc i₁).exists_isArcBetween
        have hx1 := hx_end.1
        rw [hend_1, mem_insert_iff, mem_singleton_iff] at hbi₁_end hx1
        rcases hbi₁_end with rfl | rfl <;> rcases hx1 with rfl | rfl
        · exact (hxb' rfl).elim
        · exact hT.isTopologicalTree.eq_of_isArcBetween harc_1
            (hT.isArcBetween_metricSegment hxb'.symm)
        · exact hT.isTopologicalTree.eq_of_isArcBetween harc_1.symm
            (hT.isArcBetween_metricSegment hxb'.symm)
        · exact (hxb' rfl).elim
      have h_eq2 : e i₂ = metricSegment T b x := by
        obtain ⟨u, v, _, harc_2, hend_2⟩ := (he_arc i₂).exists_isArcBetween
        have hx2 := hx_end.2
        rw [hend_2, mem_insert_iff, mem_singleton_iff] at hbi₂_end hx2
        rcases hbi₂_end with rfl | rfl <;> rcases hx2 with rfl | rfl
        · exact (hxb' rfl).elim
        · exact hT.isTopologicalTree.eq_of_isArcBetween harc_2
            (hT.isArcBetween_metricSegment hxb'.symm)
        · exact hT.isTopologicalTree.eq_of_isArcBetween harc_2.symm
            (hT.isArcBetween_metricSegment hxb'.symm)
        · exact (hxb' rfl).elim
      exact h_not_sub hi₁₂ (h_eq1.trans h_eq2.symm).subset
    obtain ⟨u₁, v₁, _, harc_1, hend_1⟩ := (he_arc i₁).exists_isArcBetween
    have hex_arc1 : ∃ p₁ : T, IsArcBetween (e i₁) p₁ b := by
      rw [hend_1] at hbi₁_end
      rcases hbi₁_end with rfl | h_eq
      · exact ⟨v₁, harc_1.symm⟩
      · exact ⟨u₁, (mem_singleton_iff.mp h_eq) ▸ harc_1⟩
    obtain ⟨p₁, harc_p₁b⟩ := hex_arc1
    obtain ⟨u₂, v₂, _, harc_2, hend_2⟩ := (he_arc i₂).exists_isArcBetween
    have hex_arc2 : ∃ p₂ : T, IsArcBetween (e i₂) b p₂ := by
      rw [hend_2] at hbi₂_end
      rcases hbi₂_end with rfl | h_eq
      · exact ⟨v₂, harc_2⟩
      · exact ⟨u₂, (mem_singleton_iff.mp h_eq) ▸ harc_2.symm⟩
    obtain ⟨p₂, harc_bp₂⟩ := hex_arc2
    have harc_12 : IsArcBetween (e i₁ ∪ e i₂) p₁ p₂ := harc_p₁b.union harc_bp₂ he₁₂_inter
    let F_rem : Set T := ⋃ j ∈ {j : Fin n | b ∉ e j}, e j
    have hF_closed : IsClosed F_rem :=
      (toFinite _).isClosed_biUnion fun j _ ↦ (he_arc j).isContinuum.isClosed
    have hb_not_F : b ∉ F_rem := by
      simp only [F_rem, mem_iUnion, mem_ofPred_eq, not_exists]; exact fun _ hnot hbj ↦ hnot hbj
    have hF_compl_sub : F_remᶜ ⊆ e i₁ ∪ e i₂ := by
      intro z hz
      obtain ⟨j, hzj⟩ := mem_iUnion.mp (hcov.symm ▸ mem_univ z)
      have hbj : b ∈ e j := by_contra fun hnot ↦ hz (mem_iUnion₂.mpr ⟨j, hnot, hzj⟩)
      rcases h_all_sub j hbj with rfl | rfl
      · exact Or.inl hzj
      · exact Or.inr hzj
    obtain ⟨f12, hf12, hrng12, hf12_0, hf12_1⟩ := isArcBetween_iff.mp harc_12
    have hb_in_12 : b ∈ e i₁ ∪ e i₂ := Or.inl (subEndPoints_subset hbi₁_end)
    obtain ⟨u, hfu_eq⟩ := hrng12 ▸ hb_in_12
    have hu0 : 0 < (u : ℝ) := lt_of_le_of_ne (unitInterval.nonneg u) fun h_eq ↦ harc_p₁b.ne <| by
      have hu_z : u = 0 := Subtype.ext h_eq.symm
      rw [← hfu_eq, hu_z, hf12_0]
    have hu1 : (u : ℝ) < 1 := lt_of_le_of_ne (unitInterval.le_one u) fun h_eq ↦ harc_bp₂.ne <| by
      have hu_o : u = 1 := Subtype.ext h_eq
      rw [← hfu_eq, hu_o, hf12_1]
    refine (TopologicalSpace.mem_branchPoints_iff.mp hb_branch) fun V hV ↦ ?_
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp
      (hf12.continuous.continuousAt (hfu_eq ▸
        Filter.inter_mem hV (hF_closed.isOpen_compl.mem_nhds hb_not_F)))
    let δ : ℝ := min (ε / 2) (min ((u : ℝ) / 2) ((1 - (u : ℝ)) / 2))
    have hδ : 0 < δ := lt_min (half_pos hε) (lt_min (half_pos hu0) (by linarith))
    have hδ_u : δ ≤ (u : ℝ) / 2 := (min_le_right _ _).trans (min_le_left _ _)
    have hδ_1 : δ ≤ (1 - (u : ℝ)) / 2 := (min_le_right _ _).trans (min_le_right _ _)
    let a : unitInterval := ⟨(u : ℝ) - δ, by linarith, by linarith [unitInterval.le_one u]⟩
    let c : unitInterval := ⟨(u : ℝ) + δ, by linarith [unitInterval.nonneg u], by linarith⟩
    have hau : a < u := Subtype.coe_lt_coe.mp (by dsimp [a]; linarith)
    have huc : u < c := Subtype.coe_lt_coe.mp (by dsimp [c]; linarith)
    have hIcc_sub : Icc a c ⊆ f12 ⁻¹' (V ∩ F_remᶜ) := fun w hw ↦ hball <| by
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_lt]
      have hw1 : (u : ℝ) - δ ≤ (w : ℝ) := Subtype.coe_le_coe.mpr hw.1
      have hw2 : (w : ℝ) ≤ (u : ℝ) + δ := Subtype.coe_le_coe.mpr hw.2
      have hδ_le : δ ≤ ε / 2 := min_le_left _ _
      exact ⟨by linarith, by linarith⟩
    let U : Set T := f12 '' Ioo a c
    have hUc_eq : Uᶜ = F_rem ∪ f12 '' (Ioo a c)ᶜ := by
      ext z; refine ⟨fun hzU ↦ ?_, ?_⟩
      · by_cases hzF : z ∈ F_rem
        · exact Or.inl hzF
        · obtain ⟨w, rfl⟩ := hrng12 ▸ hF_compl_sub hzF
          exact Or.inr ⟨w, fun hw ↦ hzU ⟨w, hw, rfl⟩, rfl⟩
      · rintro (hzF | ⟨w, hw, rfl⟩) ⟨v, hv, hv_eq⟩
        · exact (hIcc_sub ⟨hv.1.le, hv.2.le⟩).2 (hv_eq ▸ hzF)
        · exact hw (hf12.injective hv_eq ▸ hv)
    have hUo : IsOpen U := by
      rw [← isClosed_compl_iff, hUc_eq]
      exact hF_closed.union (isOpen_Ioo.isClosed_compl.isCompact.image hf12.continuous).isClosed
    have hfr_sub : frontier U ⊆ {f12 a, f12 c} := by
      have hcl_sub : closure U ⊆ f12 '' Icc a c :=
        closure_minimal (image_mono Ioo_subset_Icc_self)
          (isCompact_Icc.image hf12.continuous).isClosed
      rw [frontier, hUo.interior_eq]
      rintro z ⟨hz_cl, hz_notU⟩
      obtain ⟨w, hw_Icc, rfl⟩ := hcl_sub hz_cl
      rcases eq_or_lt_of_le hw_Icc.1 with rfl | haw
      · exact Or.inl rfl
      · rcases eq_or_lt_of_le hw_Icc.2 with rfl | hwc
        · exact Or.inr rfl
        · exact absurd ⟨w, ⟨haw, hwc⟩, rfl⟩ hz_notU
    exact ⟨U, hUo, ⟨u, ⟨hau, huc⟩, hfu_eq⟩,
      fun _ ⟨w, hw, hfw⟩ ↦ hfw ▸ (hIcc_sub ⟨hw.1.le, hw.2.le⟩).1,
      (encard_le_encard hfr_sub).trans ((encard_insert_le _ _).trans (by norm_num))⟩
  -- Extract a leaf `ξ ∈ endPoints T` beyond the third edge `e i₃` meeting `b`.
  obtain ⟨i₃, hbi₃_end, hi₃_disj⟩ := hex_third
  obtain ⟨u₃, v₃, _, harc_3, hend_3⟩ := (he_arc i₃).exists_isArcBetween
  have hex_arc3 : ∃ w₃ : T, IsArcBetween (e i₃) b w₃ := by
    rw [hend_3] at hbi₃_end
    rcases hbi₃_end with rfl | h_eq
    · exact ⟨v₃, harc_3⟩
    · exact ⟨u₃, (mem_singleton_iff.mp h_eq) ▸ harc_3.symm⟩
  obtain ⟨w₃, harc_bw₃⟩ := hex_arc3
  have hw₃_ne_b : w₃ ≠ b := harc_bw₃.ne.symm
  have he₃_inter_st : e i₃ ∩ metricSegment T s t = {b} := by
    refine Subset.antisymm ?_ (singleton_subset_iff.mpr ⟨subEndPoints_subset hbi₃_end, hb_arc⟩)
    intro z hz
    by_contra hzb
    exact hi₃_disj z hz.1 hzb hz.2
  have hw₃_not_comp_s : w₃ ∉ connectedComponentIn ({b}ᶜ) s := by
    intro hw₃_s
    have hbc_open : IsOpen ({b}ᶜ : Set T) := isClosed_singleton.isOpen_compl
    have hs_compl : s ∈ ({b}ᶜ : Set T) := hbs.symm
    obtain ⟨B, hB_sub, hB_arc⟩ :=
      hT.isTopologicalTree.isTopologicalGraph.exists_isArcBetween_of_isOpen_isConnected
        hbc_open.connectedComponentIn (isConnected_connectedComponentIn_iff.mpr hs_compl)
        hw₃_s (mem_connectedComponentIn hs_compl)
        (fun h ↦ hi₃_disj w₃ harc_bw₃.snd_mem hw₃_ne_b (h ▸ left_mem_metricSegment s t))
    have he₃_sb_inter : e i₃ ∩ metricSegment T b s = {b} := by
      refine Subset.antisymm ?_ (singleton_subset_iff.mpr
        ⟨subEndPoints_subset hbi₃_end, left_mem_metricSegment b s⟩)
      intro z hz
      exact he₃_inter_st ▸
        ⟨hz.1, mem_metricSegment_trans_left hb_arc (metricSegment_comm b s ▸ hz.2)⟩
    have hunion : IsArcBetween (e i₃ ∪ metricSegment T b s) w₃ s :=
      harc_bw₃.symm.union (hT.isArcBetween_metricSegment hbs) he₃_sb_inter
    have hB_eq : B = e i₃ ∪ metricSegment T b s :=
      hT.isTopologicalTree.eq_of_isArcBetween hB_arc hunion
    have hb_in_B : b ∈ B := hB_eq ▸ Or.inl harc_bw₃.fst_mem
    exact connectedComponentIn_subset ({b}ᶜ) s (hB_sub hb_in_B) rfl
  have hb_cont : IsContinuum ({b} : Set T) :=
    isContinuum_iff.mpr ⟨singleton_nonempty b, isCompact_singleton, isConnected_singleton⟩
  obtain ⟨ξ, hξ_comp, hξ_end⟩ :=
    hT.isTopologicalTree.nonempty_inter_endPoints_connectedComponentIn_compl hb_cont hw₃_ne_b
  have hξ_ne_s : ξ ≠ s := fun h ↦ hw₃_not_comp_s (by
    have hs_w₃ : s ∈ connectedComponentIn ({b}ᶜ) w₃ := h ▸ hξ_comp
    exact (connectedComponentIn_eq hs_w₃).symm ▸ mem_connectedComponentIn hw₃_ne_b)
  have hξ_ne_t : ξ ≠ t := by
    intro h
    have ht_comp : t ∈ connectedComponentIn ({b}ᶜ) w₃ := h ▸ hξ_comp
    have hbc_open : IsOpen ({b}ᶜ : Set T) := isClosed_singleton.isOpen_compl
    obtain ⟨B, hB_sub, hB_arc⟩ :=
      hT.isTopologicalTree.isTopologicalGraph.exists_isArcBetween_of_isOpen_isConnected
        hbc_open.connectedComponentIn (isConnected_connectedComponentIn_iff.mpr hw₃_ne_b)
        (mem_connectedComponentIn hw₃_ne_b) ht_comp
        (fun h' ↦ hi₃_disj w₃ harc_bw₃.snd_mem hw₃_ne_b (h' ▸ right_mem_metricSegment s t))
    have he₃_bt_inter : e i₃ ∩ metricSegment T b t = {b} := by
      refine Subset.antisymm ?_ (singleton_subset_iff.mpr
        ⟨subEndPoints_subset hbi₃_end, left_mem_metricSegment b t⟩)
      intro z hz
      exact he₃_inter_st ▸ ⟨hz.1, mem_metricSegment_trans_right hb_arc hz.2⟩
    have hunion : IsArcBetween (e i₃ ∪ metricSegment T b t) w₃ t :=
      harc_bw₃.symm.union (hT.isArcBetween_metricSegment hbt) he₃_bt_inter
    have hB_eq : B = e i₃ ∪ metricSegment T b t :=
      hT.isTopologicalTree.eq_of_isArcBetween hB_arc hunion
    exact connectedComponentIn_subset ({b}ᶜ) w₃ (hB_sub (hB_eq ▸ Or.inl harc_bw₃.fst_mem)) rfl
  have hb_mem_ξs : b ∈ metricSegment T ξ s := by
    by_contra hnot
    have hsub : metricSegment T ξ s ⊆ connectedComponentIn ({b}ᶜ) ξ :=
      (hT.isArcBetween_metricSegment hξ_ne_s).isContinuum.isPreconnected.subset_connectedComponentIn
        (left_mem_metricSegment ξ s) fun _ hz hzb ↦ hnot ((mem_singleton_iff.mp hzb) ▸ hz)
    have hs_w₃ : s ∈ connectedComponentIn ({b}ᶜ) w₃ :=
      connectedComponentIn_eq hξ_comp ▸ hsub (right_mem_metricSegment ξ s)
    exact hw₃_not_comp_s ((connectedComponentIn_eq hs_w₃).symm ▸ mem_connectedComponentIn hw₃_ne_b)
  have hb_mem_ξt : b ∈ metricSegment T ξ t := by
    by_contra hnot
    have hsub : metricSegment T ξ t ⊆ connectedComponentIn ({b}ᶜ) ξ :=
      (hT.isArcBetween_metricSegment hξ_ne_t).isContinuum.isPreconnected.subset_connectedComponentIn
        (left_mem_metricSegment ξ t) fun _ hz hzb ↦ hnot ((mem_singleton_iff.mp hzb) ▸ hz)
    have ht_comp : t ∈ connectedComponentIn ({b}ᶜ) w₃ :=
      connectedComponentIn_eq hξ_comp ▸ hsub (right_mem_metricSegment ξ t)
    have hbc_open : IsOpen ({b}ᶜ : Set T) := isClosed_singleton.isOpen_compl
    obtain ⟨B, hB_sub, hB_arc⟩ :=
      hT.isTopologicalTree.isTopologicalGraph.exists_isArcBetween_of_isOpen_isConnected
        hbc_open.connectedComponentIn (isConnected_connectedComponentIn_iff.mpr hw₃_ne_b)
        (mem_connectedComponentIn hw₃_ne_b) ht_comp
        (fun h' ↦ hi₃_disj w₃ harc_bw₃.snd_mem hw₃_ne_b (h' ▸ right_mem_metricSegment s t))
    have he₃_bt_inter : e i₃ ∩ metricSegment T b t = {b} := by
      refine Subset.antisymm ?_ (singleton_subset_iff.mpr
        ⟨subEndPoints_subset hbi₃_end, left_mem_metricSegment b t⟩)
      intro z hz
      exact he₃_inter_st ▸ ⟨hz.1, mem_metricSegment_trans_right hb_arc hz.2⟩
    have hunion : IsArcBetween (e i₃ ∪ metricSegment T b t) w₃ t :=
      harc_bw₃.symm.union (hT.isArcBetween_metricSegment hbt) he₃_bt_inter
    have hB_eq : B = e i₃ ∪ metricSegment T b t :=
      hT.isTopologicalTree.eq_of_isArcBetween hB_arc hunion
    exact connectedComponentIn_subset ({b}ᶜ) w₃ (hB_sub (hB_eq ▸ Or.inl harc_bw₃.fst_mem)) rfl
  refine ⟨ξ, hξ_end, hT.treeMedian_eq_of_mem_metricSegment hb_arc
    (mem_metricSegment_iff.mp hb_mem_ξs).symm (mem_metricSegment_iff.mp hb_mem_ξt).symm⟩

end LeafExtensions

section IntervalWitness

/-- Every nondegenerate compact real interval `[a, b]` (`a < b`) is a compact metric tree. -/
theorem isCompactMetricTree_Icc {a b : ℝ} (hab : a < b) : IsCompactMetricTree (Icc a b) := by
  refine ⟨TopologicalSpace.isTopologicalTree_Icc hab, ⟨fun x y ↦ ?_⟩⟩
  let u : ℝ → ℝ := fun t ↦ max 0 (min 1 t)
  have hu_mem : ∀ t : ℝ, u t ∈ Icc (0 : ℝ) 1 := fun t ↦
    ⟨le_max_left 0 _, max_le zero_le_one (min_le_left 1 t)⟩
  refine ⟨fun t ↦ ⟨(1 - u t) * (x : ℝ) + u t * (y : ℝ),
      by have h0 := (hu_mem t).1; have h1 : 0 ≤ 1 - u t := sub_nonneg.mpr (hu_mem t).2
         nlinarith [x.2.1, y.2.1],
      by have h0 := (hu_mem t).1; have h1 : 0 ≤ 1 - u t := sub_nonneg.mpr (hu_mem t).2
         nlinarith [x.2.2, y.2.2]⟩,
    Subtype.ext (by simp [u]), Subtype.ext (by simp [u]), fun s hs t ht ↦ ?_⟩
  have hus : u s = s := by dsimp [u]; rw [min_eq_right hs.2, max_eq_right hs.1]
  have hut : u t = t := by dsimp [u]; rw [min_eq_right ht.2, max_eq_right ht.1]
  simp only [Subtype.dist_eq, Real.dist_eq, hus, hut]
  have hdiff : ((1 - s) * (x : ℝ) + s * (y : ℝ)) - ((1 - t) * (x : ℝ) + t * (y : ℝ)) =
      (s - t) * ((y : ℝ) - (x : ℝ)) := by ring
  rw [hdiff, abs_mul, abs_sub_comm (y : ℝ) (x : ℝ)]

/-- The leaves of `[a, b]` (`a < b`) are its two endpoints `a` and `b`. -/
theorem endPoints_Icc_eq {a b : ℝ} (hab : a < b) :
    TopologicalSpace.endPoints (Icc a b) =
      {⟨a, left_mem_Icc.mpr hab.le⟩, ⟨b, right_mem_Icc.mpr hab.le⟩} :=
  TopologicalSpace.endPoints_Icc hab

/-- A compact real interval `[a, b]` (`a < b`) has no branch points. -/
theorem branchPoints_Icc_empty {a b : ℝ} (hab : a < b) :
    TopologicalSpace.branchPoints (Icc a b) = ∅ := by
  ext x
  simp only [mem_empty_iff_false, iff_false]
  intro hx_br
  have hT := isCompactMetricTree_Icc hab
  let pa : Icc a b := ⟨a, left_mem_Icc.mpr hab.le⟩
  let pb : Icc a b := ⟨b, right_mem_Icc.mpr hab.le⟩
  have hxa : x ≠ pa := fun h ↦ by
    subst h
    rw [TopologicalSpace.mem_branchPoints_iff] at hx_br
    apply hx_br
    intro V hV
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hV
    let δ : ℝ := min (ε / 2) ((b - a) / 2)
    have hδ : 0 < δ := lt_min (half_pos hε) (half_pos (sub_pos.mpr hab))
    have hδ_le : δ ≤ (b - a) / 2 := min_le_right _ _
    let U : Set (Icc a b) := {z | (z : ℝ) < a + δ}
    have hUo : IsOpen U := isOpen_lt continuous_subtype_val continuous_const
    have hfr : frontier U ⊆ {⟨a + δ, by linarith, by linarith⟩} := by
      intro z hz
      have hcl : closure U ⊆ {z : Icc a b | (z : ℝ) ≤ a + δ} :=
        closure_minimal (fun _ (h : _ < _) ↦ le_of_lt h)
          (isClosed_le continuous_subtype_val continuous_const)
      rw [frontier, hUo.interior_eq] at hz
      have hle := hcl hz.1
      have hnotlt : ¬ (z : ℝ) < a + δ := hz.2
      exact mem_singleton_iff.mpr (Subtype.ext (le_antisymm hle (not_lt.mp hnotlt)))
    refine ⟨U, hUo, by dsimp [U, pa]; linarith, fun z hz ↦ hball ?_,
      (encard_le_encard hfr).trans (by simp)⟩
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_lt]
    have h1 : a ≤ (z : ℝ) := z.2.1
    have h2 : (z : ℝ) < a + δ := hz
    have h3 : δ ≤ ε / 2 := min_le_left _ _
    exact ⟨by linarith, by linarith⟩
  have hxb : x ≠ pb := fun h ↦ by
    subst h
    rw [TopologicalSpace.mem_branchPoints_iff] at hx_br
    apply hx_br
    intro V hV
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hV
    let δ : ℝ := min (ε / 2) ((b - a) / 2)
    have hδ : 0 < δ := lt_min (half_pos hε) (half_pos (sub_pos.mpr hab))
    have hδ_le : δ ≤ (b - a) / 2 := min_le_right _ _
    let U : Set (Icc a b) := {z | b - δ < (z : ℝ)}
    have hUo : IsOpen U := isOpen_lt continuous_const continuous_subtype_val
    have hfr : frontier U ⊆ {⟨b - δ, by linarith, by linarith⟩} := by
      intro z hz
      have hcl : closure U ⊆ {z : Icc a b | b - δ ≤ (z : ℝ)} :=
        closure_minimal (fun _ (h : _ < _) ↦ le_of_lt h)
          (isClosed_le continuous_const continuous_subtype_val)
      rw [frontier, hUo.interior_eq] at hz
      have hge := hcl hz.1
      have hnotgt : ¬ b - δ < (z : ℝ) := hz.2
      exact mem_singleton_iff.mpr (Subtype.ext (le_antisymm (not_lt.mp hnotgt) hge))
    refine ⟨U, hUo, by dsimp [U, pb]; linarith, fun z hz ↦ hball ?_,
      (encard_le_encard hfr).trans (by simp)⟩
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_lt]
    have h1 : (z : ℝ) ≤ b := z.2.2
    have h2 : b - δ < (z : ℝ) := hz
    have h3 : δ ≤ ε / 2 := min_le_left _ _
    exact ⟨by linarith, by linarith⟩
  have hx_arc : x ∈ metricSegment (Icc a b) pa pb := by
    rw [mem_metricSegment_iff, Subtype.dist_eq, Subtype.dist_eq, Subtype.dist_eq,
      Real.dist_eq, Real.dist_eq, Real.dist_eq]
    dsimp [pa, pb]
    rw [abs_of_nonpos (sub_nonpos.mpr x.2.1), abs_of_nonpos (sub_nonpos.mpr x.2.2),
      abs_of_nonpos (sub_nonpos.mpr hab.le)]
    ring
  obtain ⟨ξ, hξ, hmed⟩ :=
    hT.exists_endPoint_treeMedian_eq_of_mem_branchPoints hx_br hx_arc hxa hxb
  rw [endPoints_Icc_eq hab, mem_insert_iff, mem_singleton_iff] at hξ
  rcases hξ with rfl | rfl
  · have h_eq : treeMedian (Icc a b) pa pa pb = pa :=
      (hT.treeMedian_eq_left_iff pa pa pb).mpr (left_mem_metricSegment pa pb)
    exact hxa (hmed.symm.trans h_eq)
  · have h_eq : treeMedian (Icc a b) pb pa pb = pb :=
      (hT.treeMedian_eq_right_iff pb pa pb).mpr (left_mem_metricSegment pb pa)
    exact hxb (hmed.symm.trans h_eq)

end IntervalWitness

end Metric

end
