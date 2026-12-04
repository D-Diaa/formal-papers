/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.Polytope.PullingTriangulation.Basic
public import PaperLib.Geometry.Convex.Polytope.FaceGraph
public import Mathlib.Analysis.Convex.SimplicialComplex.Basic

import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import TauCeti.Analysis.Convex.Exposed
import TauCeti.Analysis.Convex.Extreme
import TauCeti.Analysis.Convex.Intrinsic

/-!
# Geometric Polytope Triangulations and Pulling Triangulations

Geometric polytope triangulation theory, facet purity, and the non-circular geometric pulling
triangulation construction for convex polytopes in finite-dimensional real inner product spaces,
built on `Convex.IsPolytope`, `Convex.IsFace`, `Geometry.SimplicialComplex`,
`PaperLib.OrderedFacePoset`, and `PaperLib.Geometry.Convex.Polytope.FaceGraph`, under standard Lean
axioms.

## Main declarations

- **Polytope triangulations and purity**:
  `Convex.IsPolytopeTriangulation`, `Convex.isPolytopeTriangulation_def`,
  `Convex.isPolytopeTriangulation_iff`,
  `Convex.IsPolytopeTriangulation.facets_finite`,
  `Convex.IsPolytopeTriangulation.subset_extremePoints_of_mem_faces`,
  `Convex.IsPolytopeTriangulation.vertices_eq_extremePoints`,
  `Convex.IsPolytopeTriangulation.biUnion_facets_eq`,
  `Convex.IsPolytopeTriangulation.card_eq_affineDim_add_one_of_mem_facets`.
- **Geometric pulling triangulations**:
  `Convex.IsPolytope.keyLinearOrder`,
  `Convex.IsPolytope.orderedFacePoset`,
  `Convex.IsPolytope.pullingSimplicialComplex`,
  `Convex.IsPolytope.isPolytopeTriangulation_pullingSimplicialComplex`,
  `Convex.IsPolytope.exists_isPolytopeTriangulation`,
  `Convex.IsPolytope.exists_isPolytopeTriangulation_face_vertex_avoiding`.
- **Unit-segment witness in $\mathbb{R}$**: `Convex.unitInterval_pullingTriangulation_witness`.
-/

public section

open Set Filter Topology
open scoped Pointwise RealInnerProductSpace

namespace Convex

/-! ### 1. Geometric polytope triangulations and purity -/

section GeometricPulling

/-- A simplicial complex `K` in `E` is a **polytope triangulation** of `Q` if `K` has finitely
many faces, its underlying space equals `Q`, and every vertex of `K` is an extreme point of `Q`.
-/
@[expose] def IsPolytopeTriangulation {E : Type*} [AddCommGroup E] [Module ℝ E]
    (Q : Set E) (K : Geometry.SimplicialComplex ℝ E) : Prop :=
  K.faces.Finite ∧ K.space = Q ∧ K.vertices ⊆ Q.extremePoints ℝ

/-- Definitional unfolding of `Convex.IsPolytopeTriangulation`. -/
theorem isPolytopeTriangulation_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (Q : Set E) (K : Geometry.SimplicialComplex ℝ E) :
    IsPolytopeTriangulation Q K =
      (K.faces.Finite ∧ K.space = Q ∧ K.vertices ⊆ Q.extremePoints ℝ) := rfl

@[simp, grind =]
theorem isPolytopeTriangulation_iff {E : Type*} [AddCommGroup E] [Module ℝ E]
    {Q : Set E} {K : Geometry.SimplicialComplex ℝ E} :
    IsPolytopeTriangulation Q K ↔
      K.faces.Finite ∧ K.space = Q ∧ K.vertices ⊆ Q.extremePoints ℝ := Iff.rfl

section TriangulationAPI

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A polytope triangulation has finitely many facets. -/
theorem IsPolytopeTriangulation.facets_finite {Q : Set E} {K : Geometry.SimplicialComplex ℝ E}
    (hT : IsPolytopeTriangulation Q K) : K.facets.Finite :=
  hT.1.subset K.facets_subset

/-- Every vertex of every face of a polytope triangulation of `Q` is an extreme point of `Q`. -/
theorem IsPolytopeTriangulation.subset_extremePoints_of_mem_faces {Q : Set E}
    {K : Geometry.SimplicialComplex ℝ E} (hT : IsPolytopeTriangulation Q K)
    {s : Finset E} (hs : s ∈ K.faces) : (s : Set E) ⊆ Q.extremePoints ℝ :=
  fun _ hx ↦ hT.2.2 (K.down_closed hs (Finset.singleton_subset_iff.mpr hx)
    (Finset.singleton_nonempty _))

/-- For a convex polytope `Q`, the vertex set of any triangulation `K` of `Q` coincides with
`Q.extremePoints ℝ`. -/
theorem IsPolytopeTriangulation.vertices_eq_extremePoints {Q : Set E}
    {K : Geometry.SimplicialComplex ℝ E} (_hQ : IsPolytope Q) (hT : IsPolytopeTriangulation Q K) :
    K.vertices = Q.extremePoints ℝ := by
  refine Subset.antisymm hT.2.2 fun v hv ↦ ?_
  have hvK : v ∈ K.space := hT.2.1.symm ▸ hv.1
  obtain ⟨s, hs, hvs⟩ := K.mem_space_iff.mp hvK
  have hvs_mem : v ∈ s := by
    have hv_ext : v ∈ (convexHull ℝ (s : Set E)).extremePoints ℝ :=
      ⟨hvs, fun x hx y hy hseg ↦ hv.2 (hT.2.1 ▸ K.convexHull_subset_space hs hx)
        (hT.2.1 ▸ K.convexHull_subset_space hs hy) hseg⟩
    exact Finset.mem_coe.mp (extremePoints_convexHull_subset hv_ext)
  exact K.down_closed hs (Finset.singleton_subset_iff.mpr hvs_mem) (Finset.singleton_nonempty v)

/-- Any polytope triangulation `K` covers `Q` by the closed simplices of its facets. -/
theorem IsPolytopeTriangulation.biUnion_facets_eq {Q : Set E}
    {K : Geometry.SimplicialComplex ℝ E} (hT : IsPolytopeTriangulation Q K) :
    Q = ⋃ s ∈ K.facets, convexHull ℝ (s : Set E) := by
  classical
  refine Subset.antisymm (fun x hx ↦ ?_) (iUnion₂_subset fun s hs ↦
    hT.2.1 ▸ K.convexHull_subset_space (K.facets_subset hs))
  obtain ⟨s, hs, hxs⟩ := K.mem_space_iff.mp (hT.2.1.symm ▸ hx)
  let upper : Finset (Finset E) := hT.1.toFinset.filter (s ⊆ ·)
  have hupper_ne : upper.Nonempty :=
    ⟨s, Finset.mem_filter.mpr ⟨hT.1.mem_toFinset.mpr hs, Subset.rfl⟩⟩
  obtain ⟨t, ht_max⟩ := upper.exists_max_image Finset.card hupper_ne
  have ht_faces : t ∈ K.faces := hT.1.mem_toFinset.mp (Finset.mem_filter.mp ht_max.1).1
  have hst : s ⊆ t := (Finset.mem_filter.mp ht_max.1).2
  have ht_fac : t ∈ K.facets := K.mem_facets.mpr ⟨ht_faces, fun u hu htu ↦ by
    have hu_up : u ∈ upper := Finset.mem_filter.mpr ⟨hT.1.mem_toFinset.mpr hu, hst.trans htu⟩
    have hcard := ht_max.2 u hu_up
    exact Finset.eq_of_subset_of_card_le htu hcard⟩
  exact mem_iUnion₂.mpr ⟨t, ht_fac, convexHull_mono (Finset.coe_subset.mpr hst) hxs⟩

/-- **Purity of polytope triangulations**: every facet `s` of any polytope triangulation of a
nonempty convex polytope `Q` has cardinality `affineDim Q + 1` (so every maximal simplex is
full-dimensional in `affineSpan ℝ Q`). -/
theorem IsPolytopeTriangulation.card_eq_affineDim_add_one_of_mem_facets [FiniteDimensional ℝ E]
    {Q : Set E} (hQ : IsPolytope Q) (_hQne : Q.Nonempty) {K : Geometry.SimplicialComplex ℝ E}
    (hT : IsPolytopeTriangulation Q K) {s : Finset E} (hs : s ∈ K.facets) :
    s.card = affineDim Q + 1 := by
  classical
  have hcard_le : ∀ {t : Finset E}, t ∈ K.faces → t.card ≤ affineDim Q + 1 := fun {t} ht ↦ by
    have hle := (K.indep ht).card_le_finrank_succ; rw [Fintype.card_coe] at hle
    have hspan_le : vectorSpan ℝ (Set.range ((↑) : t → E)) ≤ vectorSpan ℝ Q :=
      vectorSpan_mono ℝ fun _ ⟨x, hx⟩ ↦
        hx ▸ (hT.subset_extremePoints_of_mem_faces ht x.2).1
    have hfin := Submodule.finrank_mono hspan_le; rw [affineDim_def]; omega
  let Ftop : Finset (Finset E) := hT.1.toFinset.filter fun t ↦ t.card = affineDim Q + 1
  let Flow : Finset (Finset E) := hT.1.toFinset.filter fun t ↦ t.card ≤ affineDim Q
  let Ctop : Set E := ⋃ t ∈ Ftop, convexHull ℝ (t : Set E)
  have hQ_eq_Ctop : Q = Ctop := by
    refine Subset.antisymm ?_ (iUnion₂_subset fun t ht ↦
      hT.2.1 ▸ K.convexHull_subset_space (hT.1.mem_toFinset.mp (Finset.mem_filter.mp ht).1))
    by_contra hnot; obtain ⟨y, hyQ, hyC⟩ := Set.not_subset.mp hnot
    have hU_open : IsOpen Ctopᶜ := (isClosed_biUnion_finset fun t _ ↦
      ((t.finite_toSet).isCompact_convexHull ℝ).isClosed).isOpen_compl
    have hy_cl : y ∈ closure (intrinsicInterior ℝ Q) :=
      (closure_intrinsicInterior_eq_of_isClosed hQ.convex hQ.isCompact.isClosed).symm ▸ hyQ
    obtain ⟨x₀, hx₀C, hx₀int⟩ := mem_closure_iff.mp hy_cl Ctopᶜ hU_open hyC
    obtain ⟨p, _, hp_coe⟩ := mem_intrinsicInterior.mp hx₀int
    have hx₀A : x₀ ∈ affineSpan ℝ Q := hp_coe ▸ p.2
    have hx₀_ev : ∀ᶠ z in 𝓝 x₀, z ∈ Ctopᶜ ∩ (affineSpan ℝ Q : Set E) → z ∈ Q :=
      (TauCeti.mem_intrinsicInterior_iff_eventually.mp hx₀int).2.mono
        fun _ hz ⟨_, hzA⟩ ↦ hz hzA
    have hmem_ev : ∀ᶠ z in 𝓝 x₀, z ∈ Ctopᶜ := hU_open.mem_nhds hx₀C
    obtain ⟨r, hr, hr_ball⟩ := Metric.mem_nhds_iff.mp (hmem_ev.and hx₀_ev)
    let B : Set E := Metric.ball x₀ r ∩ affineSpan ℝ Q
    have hB_ne : B.Nonempty := ⟨x₀, Metric.mem_ball_self hr, hx₀A⟩
    have hB_conv : Convex ℝ B := (convex_ball x₀ r).inter (affineSpan ℝ Q).convex
    have hB_sub_low : B ⊆ ⋃ t ∈ Flow, (affineSpan ℝ (t : Set E) : Set E) := fun z hzB ↦ by
      have hzpair : z ∈ Ctopᶜ ∧ (z ∈ Ctopᶜ ∩ (affineSpan ℝ Q : Set E) → z ∈ Q) := hr_ball hzB.1
      have hzQ : z ∈ Q := hzpair.2 ⟨hzpair.1, hzB.2⟩
      obtain ⟨t, ht, hzt⟩ := K.mem_space_iff.mp (hT.2.1.symm ▸ hzQ)
      have ht_le : t.card ≤ affineDim Q :=
        Nat.lt_succ_iff.mp (lt_of_le_of_ne (hcard_le ht) fun htop ↦ hzpair.1
          (mem_iUnion₂.mpr ⟨t, Finset.mem_filter.mpr ⟨hT.1.mem_toFinset.mpr ht, htop⟩, hzt⟩))
      exact mem_iUnion₂.mpr ⟨t, Finset.mem_filter.mpr ⟨hT.1.mem_toFinset.mpr ht, ht_le⟩,
        convexHull_subset_affineSpan (t : Set E) hzt⟩
    have hB_span : affineSpan ℝ B = affineSpan ℝ Q := by
      refine le_antisymm (affineSpan_le.mpr fun _ h ↦ h.2)
        (affineSpan_le.mpr fun y hyQ ↦ ?_)
      by_cases hyx : y = x₀
      · subst hyx; exact subset_affineSpan ℝ B ⟨Metric.mem_ball_self hr, hx₀A⟩
      have hpos : 0 < ‖y - x₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hyx)
      let t : ℝ := r / (2 * ‖y - x₀‖); have ht_pos : 0 < t := div_pos hr (by positivity)
      let z : E := x₀ + t • (y - x₀)
      have hz_ball : z ∈ Metric.ball x₀ r := by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg ht_pos.le]
        dsimp [t]; rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity : 0 < 2 * ‖y - x₀‖)]
        nlinarith
      have hz_A : z ∈ affineSpan ℝ Q := by
        dsimp [z]; rw [add_comm, ← vadd_eq_add]
        exact AffineSubspace.vadd_mem_of_mem_direction (direction_affineSpan ℝ Q ▸
          Submodule.smul_mem _ t (direction_affineSpan ℝ Q ▸
            AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ Q hyQ) hx₀A)) hx₀A
      rw [show y = AffineMap.lineMap x₀ z t⁻¹ by
        rw [AffineMap.lineMap_apply_module]; dsimp [z]
        rw [smul_add, smul_smul, inv_mul_cancel₀ ht_pos.ne', one_smul]; module]
      exact AffineMap.lineMap_mem t⁻¹ (subset_affineSpan ℝ B ⟨Metric.mem_ball_self hr, hx₀A⟩)
        (subset_affineSpan ℝ B ⟨hz_ball, hz_A⟩)
    have hS : ∀ A ∈ Flow.image (fun t : Finset E ↦ affineSpan ℝ (t : Set E)),
        ¬ affineSpan ℝ B ≤ A := fun A hA hle ↦ by
      obtain ⟨t, ht_low, rfl⟩ := Finset.mem_image.mp hA
      have ht_ne := K.nonempty_of_mem_faces (hT.1.mem_toFinset.mp (Finset.mem_filter.mp ht_low).1)
      have ht_card : t.card ≤ affineDim Q := (Finset.mem_filter.mp ht_low).2
      have hdim_t : affineDim (t : Set E) ≤ t.card - 1 := by
        rw [affineDim_def, show (t : Set E) = ↑(t.image id) by simp]
        exact finrank_vectorSpan_image_finset_le ℝ id t (Nat.sub_add_cancel ht_ne.card_pos).symm
      have hdir_le : vectorSpan ℝ B ≤ vectorSpan ℝ (t : Set E) := by
        rw [← direction_affineSpan, ← direction_affineSpan]; exact AffineSubspace.direction_le hle
      have hfin_le := Submodule.finrank_mono hdir_le
      have hB_dim : affineDim B = affineDim Q := by
        rw [affineDim_def, affineDim_def, ← direction_affineSpan, hB_span, direction_affineSpan]
      rw [← affineDim_def, ← affineDim_def, hB_dim] at hfin_le
      have hpos_t : 1 ≤ t.card := ht_ne.card_pos; omega
    exact not_subset_biUnion_proper_affineSubspace hB_ne hB_conv _ hS <|
      hB_sub_low.trans <| iUnion₂_subset fun t ht ↦ subset_iUnion₂_of_subset
        (affineSpan ℝ (t : Set E)) (Finset.mem_image_of_mem _ ht) Subset.rfl
  have hs_faces : s ∈ K.faces := K.facets_subset hs
  have hs_sub_C : convexHull ℝ (s : Set E) ⊆
      ⋃ t ∈ Ftop, (affineSpan ℝ ((s ∩ t : Finset E) : Set E) : Set E) := fun z hz ↦ by
    obtain ⟨t, ht_Ftop, hzt⟩ := mem_iUnion₂.mp
      (hQ_eq_Ctop ▸ (hT.2.1 ▸ K.convexHull_subset_space hs_faces) hz)
    have ht_faces : t ∈ K.faces := hT.1.mem_toFinset.mp (Finset.mem_filter.mp ht_Ftop).1
    have hst : z ∈ convexHull ℝ ((s ∩ t : Finset E) : Set E) := by
      rw [Finset.coe_inter, ← K.convexHull_inter_convexHull hs_faces ht_faces]; exact ⟨hz, hzt⟩
    exact mem_iUnion₂.mpr ⟨t, ht_Ftop, convexHull_subset_affineSpan _ hst⟩
  let S : Finset (AffineSubspace ℝ E) :=
    Ftop.image fun t ↦ affineSpan ℝ ((s ∩ t : Finset E) : Set E)
  have hs_ne_set : (convexHull ℝ (s : Set E)).Nonempty :=
    (Finset.coe_nonempty.mpr (K.nonempty_of_mem_faces hs_faces)).convexHull (𝕜 := ℝ)
  by_contra hcard_ne
  have hs_lt : s.card < affineDim Q + 1 := lt_of_le_of_ne (hcard_le hs_faces) hcard_ne
  have hS_not : ∀ A ∈ S, ¬ affineSpan ℝ (convexHull ℝ (s : Set E)) ≤ A := fun A hA hle ↦ by
    obtain ⟨t, ht_Ftop, rfl⟩ := Finset.mem_image.mp hA
    have ht_faces : t ∈ K.faces := hT.1.mem_toFinset.mp (Finset.mem_filter.mp ht_Ftop).1
    have ht_card : t.card = affineDim Q + 1 := (Finset.mem_filter.mp ht_Ftop).2
    have hdir_le : vectorSpan ℝ (s : Set E) ≤ vectorSpan ℝ ((s ∩ t : Finset E) : Set E) := by
      rw [← direction_affineSpan (k := ℝ) (s := (s : Set E)),
        ← direction_affineSpan (k := ℝ) (s := ((s ∩ t : Finset E) : Set E)),
        ← affineSpan_convexHull (𝕜 := ℝ)]
      exact AffineSubspace.direction_le hle
    have hdim_s : Module.finrank ℝ (vectorSpan ℝ (s : Set E)) = s.card - 1 := by
      have : Nonempty s := (K.nonempty_of_mem_faces hs_faces).coe_sort
      have hfin := (K.indep hs_faces).finrank_vectorSpan_add_one
      have hrange : Set.range ((↑) : s → E) = (s : Set E) := by ext x; simp
      rw [hrange, Fintype.card_coe] at hfin; omega
    have hst_eq_s : s ∩ t = s := by
      by_contra hne
      have hss : s ∩ t ⊂ s := Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_left, hne⟩
      rcases (s ∩ t).eq_empty_or_nonempty with hemp | hne_st
      · obtain ⟨x, hx⟩ := hs_ne_set
        have hxA : x ∈ affineSpan ℝ ((s ∩ t : Finset E) : Set E) := hle (subset_affineSpan ℝ _ hx)
        rw [hemp, Finset.coe_empty, AffineSubspace.span_empty] at hxA; exact hxA
      · have hle_st := finrank_vectorSpan_image_finset_le ℝ id (s ∩ t)
          (Nat.sub_add_cancel hne_st.card_pos).symm
        rw [Finset.coe_image, Set.image_id] at hle_st
        have hcard_st := Finset.card_lt_card hss; have hpos_st := hne_st.card_pos
        have hfin_mono := Submodule.finrank_mono hdir_le; omega
    have hcard_eq := congrArg Finset.card
      ((K.mem_facets.mp hs).2 t ht_faces (Finset.inter_eq_left.mp hst_eq_s))
    omega
  exact not_subset_biUnion_proper_affineSubspace hs_ne_set (convex_convexHull ℝ _) S hS_not <|
    hs_sub_C.trans <| iUnion₂_subset fun t ht ↦ subset_iUnion₂_of_subset
      (affineSpan ℝ ((s ∩ t : Finset E) : Set E)) (Finset.mem_image_of_mem _ ht) Subset.rfl

end TriangulationAPI

section PullingConstruction

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Linear order on `↥(Q.extremePoints ℝ)` pulled back along an injective `ℕ`-valued key `key`.
Used to construct ordered face posets and pulling triangulations without global instances. -/
@[expose, instance_reducible] noncomputable def IsPolytope.keyLinearOrder {Q : Set E}
    (_hQ : IsPolytope Q) {key : E → ℕ} (hkey : Set.InjOn key (Q.extremePoints ℝ)) :
    LinearOrder ↥(Q.extremePoints ℝ) :=
  let _ := Classical.decEq E
  LinearOrder.lift' (fun x : ↥(Q.extremePoints ℝ) ↦ key x.1) fun a b hab ↦
    Subtype.ext (hkey a.2 b.2 hab)

private noncomputable def faceVertexFinset {Q : Set E} (hQ : IsPolytope Q) (F : Set E) :
    Finset ↥(Q.extremePoints ℝ) := by
  classical
  exact (hQ.extremePoints_finite.toFinset.subtype (· ∈ Q.extremePoints ℝ)).filter (·.1 ∈ F)

omit [FiniteDimensional ℝ E] in
private lemma mem_faceVertexFinset {Q F : Set E} (hQ : IsPolytope Q)
    (x : ↥(Q.extremePoints ℝ)) :
    x ∈ faceVertexFinset hQ F ↔ x.1 ∈ F := by
  classical
  simp [faceVertexFinset, hQ.extremePoints_finite.mem_toFinset]

omit [FiniteDimensional ℝ E] in
private lemma coe_map_faceVertexFinset {Q F : Set E} (hQ : IsPolytope Q) :
    ((faceVertexFinset hQ F).map (Function.Embedding.subtype _) : Set E) =
      Q.extremePoints ℝ ∩ F := by
  ext y; simp only [Finset.coe_map, Function.Embedding.coe_subtype, Set.mem_image,
    Finset.mem_coe, mem_faceVertexFinset, Set.mem_inter_iff]
  exact ⟨fun ⟨x, hxF, hxy⟩ ↦ hxy ▸ ⟨x.2, hxF⟩, fun ⟨hyQ, hyF⟩ ↦ ⟨⟨y, hyQ⟩, hyF, rfl⟩⟩

omit [FiniteDimensional ℝ E] in
private lemma convexHull_faceVertexFinset {Q F : Set E} (hQ : IsPolytope Q) (hFQ : IsFace Q F) :
    convexHull ℝ ((faceVertexFinset hQ F).map (Function.Embedding.subtype _) : Set E) = F := by
  rw [coe_map_faceVertexFinset hQ]; exact (hFQ.eq_convexHull_extremePoints hQ).symm

omit [FiniteDimensional ℝ E] in
private lemma faceVertexFinset_subset_iff {Q F₁ F₂ : Set E} (hQ : IsPolytope Q)
    (hF₁ : IsFace Q F₁) (hF₂ : IsFace Q F₂) :
    faceVertexFinset hQ F₁ ⊆ faceVertexFinset hQ F₂ ↔ F₁ ⊆ F₂ := by
  refine ⟨fun hsub ↦ ?_, fun hF x hx ↦
    (mem_faceVertexFinset hQ x).mpr (hF ((mem_faceVertexFinset hQ x).mp hx))⟩
  have hmap : (faceVertexFinset hQ F₁).map (Function.Embedding.subtype _) ⊆
      (faceVertexFinset hQ F₂).map (Function.Embedding.subtype _) :=
    Finset.map_subset_map.mpr hsub
  have hcv := convexHull_mono (𝕜 := ℝ) (Finset.coe_subset.mpr hmap)
  rwa [convexHull_faceVertexFinset hQ hF₁, convexHull_faceVertexFinset hQ hF₂] at hcv

omit [FiniteDimensional ℝ E] in
private lemma faceVertexFinset_ssubset_iff {Q F₁ F₂ : Set E} (hQ : IsPolytope Q)
    (hF₁ : IsFace Q F₁) (hF₂ : IsFace Q F₂) :
    faceVertexFinset hQ F₁ ⊂ faceVertexFinset hQ F₂ ↔ F₁ ⊂ F₂ := by
  simp only [ssubset_iff_subset_ne, faceVertexFinset_subset_iff hQ hF₁ hF₂]
  refine ⟨fun ⟨hsub, hne⟩ ↦ ⟨hsub, fun h ↦ hne (by subst h; rfl)⟩, fun ⟨hsub, hne⟩ ↦ ⟨hsub, ?_⟩⟩
  intro heq; apply hne
  rw [← convexHull_faceVertexFinset hQ hF₁, ← convexHull_faceVertexFinset hQ hF₂, heq]

private noncomputable def orderedFacePosetCore {Q : Set E} (hQ : IsPolytope Q)
    (hQne : Q.Nonempty) [LinearOrder ↥(Q.extremePoints ℝ)] :
    PaperLib.OrderedFacePoset ↥(Q.extremePoints ℝ) :=
  have hface_ne : ∀ {F}, IsFace Q F → F.Nonempty → (faceVertexFinset hQ F).Nonempty := by
    intro F hF hFne; by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hcv := convexHull_faceVertexFinset hQ hF
    rw [hemp, Finset.map_empty, Finset.coe_empty, convexHull_empty] at hcv
    exact hFne.ne_empty hcv.symm
  have hmem_faces : ∀ R, R ∈ hQ.nonemptyFacesFinset.image (faceVertexFinset hQ) ↔
      ∃ F : Set E, IsFace Q F ∧ F.Nonempty ∧ faceVertexFinset hQ F = R := fun R ↦ by
    simp only [Finset.mem_image, IsPolytope.mem_nonemptyFacesFinset_iff]
    exact ⟨fun ⟨F, ⟨h1, h2⟩, h3⟩ ↦ ⟨F, h1, h2, h3⟩, fun ⟨F, h1, h2, h3⟩ ↦ ⟨F, ⟨h1, h2⟩, h3⟩⟩
  { faces := hQ.nonemptyFacesFinset.image (faceVertexFinset hQ)
    top := faceVertexFinset hQ Q
    top_mem := (hmem_faces _).mpr ⟨Q, isFace_self Q, hQne, rfl⟩
    subset_top := fun R hR x hx ↦ by
      obtain ⟨F, hFQ, -, rfl⟩ := (hmem_faces R).mp hR
      exact (mem_faceVertexFinset hQ x).mpr (hFQ.subset ((mem_faceVertexFinset hQ x).mp hx))
    nonempty_of_mem := fun R hR ↦ by
      obtain ⟨F, hFQ, hFne, rfl⟩ := (hmem_faces R).mp hR; exact hface_ne hFQ hFne
    hasMin_of_mem := fun R hR ↦ by
      have hRne : R.Nonempty := by
        obtain ⟨F, hFQ, hFne, rfl⟩ := (hmem_faces R).mp hR; exact hface_ne hFQ hFne
      obtain ⟨v, hv, hle⟩ := R.exists_min_image id hRne; exact ⟨v, hv, fun x hx ↦ hle x hx⟩
    inter_mem := fun R₁ hR₁ R₂ hR₂ hne ↦ by
      obtain ⟨F₁, hF₁, _, rfl⟩ := (hmem_faces R₁).mp hR₁
      obtain ⟨F₂, hF₂, _, rfl⟩ := (hmem_faces R₂).mp hR₂
      have hinter : faceVertexFinset hQ F₁ ∩ faceVertexFinset hQ F₂ =
          faceVertexFinset hQ (F₁ ∩ F₂) := by ext x; simp [mem_faceVertexFinset]
      rw [hinter] at hne ⊢; obtain ⟨x, hx⟩ := hne
      exact (hmem_faces _).mpr ⟨F₁ ∩ F₂, hF₁.inter hF₂,
        ⟨x.1, (mem_faceVertexFinset hQ x).mp hx⟩, rfl⟩
    coatomic := fun R hR R' hR' hss v hvR hvR' ↦ by
      obtain ⟨F, hFQ, _, rfl⟩ := (hmem_faces R).mp hR
      obtain ⟨F', hF'Q, hF'ne, rfl⟩ := (hmem_faces R').mp hR'
      obtain ⟨H, hHF, hF'H, hvH⟩ := (hQ.of_isFace hFQ).exists_isFacet_superset_notMem
        (hF'Q.mono hFQ.subset ((faceVertexFinset_ssubset_iff hQ hF'Q hFQ).mp hss).subset)
        hF'ne ((mem_faceVertexFinset hQ v).mp hvR)
        (fun h ↦ hvR' ((mem_faceVertexFinset hQ v).mpr h))
      have hHQ : IsFace Q H := hFQ.trans hQ hHF.1
      refine ⟨faceVertexFinset hQ H, (hmem_faces _).mpr ⟨H, hHQ, hHF.2.1, rfl⟩,
        (faceVertexFinset_ssubset_iff hQ hHQ hFQ).mpr
          (ssubset_iff_subset_ne.mpr ⟨hHF.1.subset, hHF.2.2.1⟩), ?_,
        (faceVertexFinset_subset_iff hQ hF'Q hHQ).mpr hF'H,
        fun h ↦ hvH ((mem_faceVertexFinset hQ v).mp h)⟩
      intro G hG hHG hGF; obtain ⟨K, hKQ, hKne, rfl⟩ := (hmem_faces G).mp hG
      have hHK := (faceVertexFinset_ssubset_iff hQ hHQ hKQ).mp hHG
      have hKF := (faceVertexFinset_subset_iff hQ hKQ hFQ).mp hGF
      have hdim_lt := affineDim_lt_of_isFace_ne (hKQ.convex hQ.convex)
        (hHQ.mono hKQ.subset hHK.subset) hHF.2.1 hHK.ne
      have hK_eq_F : K = F := by
        by_contra hne
        have hKF_lt := affineDim_lt_of_isFace_ne (hFQ.convex hQ.convex)
          (hKQ.mono hFQ.subset hKF) hKne hne
        have hHF_dim := hHF.2.2.2; omega
      subst hK_eq_F; rfl }

/-- Given a nonempty convex polytope `Q` and an injective key `key : E → ℕ` on `Q.extremePoints ℝ`,
construct its `PaperLib.OrderedFacePoset` whose faces are the vertex sets of nonempty faces
of `Q`. -/
noncomputable def IsPolytope.orderedFacePoset {Q : Set E} (hQ : IsPolytope Q) (hQne : Q.Nonempty)
    {key : E → ℕ} (hkey : Set.InjOn key (Q.extremePoints ℝ)) :
    @PaperLib.OrderedFacePoset ↥(Q.extremePoints ℝ) (hQ.keyLinearOrder hkey).toPartialOrder
      (hQ.keyLinearOrder hkey).toDecidableEq :=
  let _ := hQ.keyLinearOrder hkey
  orderedFacePosetCore hQ hQne

private lemma orderedFacePosetCore_face_aux {Q : Set E} (hQ : IsPolytope Q)
    (hQne : Q.Nonempty) [LinearOrder ↥(Q.extremePoints ℝ)] {R : Finset ↥(Q.extremePoints ℝ)}
    (hR : R ∈ (orderedFacePosetCore hQ hQne).faces) :
    ∃ F : Set E, IsFace Q F ∧ F.Nonempty ∧ faceVertexFinset hQ F = R := by
  change R ∈ hQ.nonemptyFacesFinset.image (faceVertexFinset hQ) at hR
  obtain ⟨F, hF, rfl⟩ := Finset.mem_image.mp hR
  exact ⟨F, (hQ.mem_nonemptyFacesFinset_iff.mp hF).1,
    (hQ.mem_nonemptyFacesFinset_iff.mp hF).2, rfl⟩

private lemma faceVertexFinset_mem_orderedFacePosetCore {Q : Set E} (hQ : IsPolytope Q)
    (hQne : Q.Nonempty) [LinearOrder ↥(Q.extremePoints ℝ)] {F : Set E} (hFQ : IsFace Q F)
    (hFne : F.Nonempty) :
    faceVertexFinset hQ F ∈ (orderedFacePosetCore hQ hQne).faces := by
  change faceVertexFinset hQ F ∈ hQ.nonemptyFacesFinset.image (faceVertexFinset hQ)
  exact Finset.mem_image.mpr ⟨F, hQ.mem_nonemptyFacesFinset_iff.mpr ⟨hFQ, hFne⟩, rfl⟩

private lemma orderedFacePosetCore_affineIndependent {Q : Set E} (hQ : IsPolytope Q)
    (hQne : Q.Nonempty) [instLO : LinearOrder ↥(Q.extremePoints ℝ)]
    {R σ : Finset ↥(Q.extremePoints ℝ)}
    (h : (orderedFacePosetCore hQ hQne).IsPullingSimplex R σ) :
    AffineIndependent ℝ ((↑) : (σ.map (Function.Embedding.subtype _) : Finset E) → E) := by
  let decV : DecidableEq ↥(Q.extremePoints ℝ) := instLO.toDecidableEq
  let P := orderedFacePosetCore hQ hQne
  have hindOn : ∀ n : ℕ, ∀ R σ : Finset ↥(Q.extremePoints ℝ), R.card = n →
      P.IsPullingSimplex R σ →
      AffineIndepOn ℝ id ((σ.map (Function.Embedding.subtype _) : Finset E) : Set E) := by
    intro n; induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro R σ hcard hσ; have hR : R ∈ P.faces := P.mem_faces_of_isPullingSimplex hσ
      rcases (P.isPullingSimplex_iff hR σ).mp hσ with rfl | rfl | ⟨F, hF, hvF, hFσ⟩
      · simp [affineIndepOn_empty]
      · simp
      · have hF_aff := ih F.card (hcard ▸ P.card_lt_of_mem_facets hF) F
          (σ.erase (P.minVertex hR)) rfl hFσ
        by_cases hvσ : P.minVertex hR ∈ σ
        · obtain ⟨FR, hFRQ, -, hFReq⟩ := orderedFacePosetCore_face_aux hQ hQne hR
          obtain ⟨FF, hFFQ, hFFne, hFFeq⟩ :=
            orderedFacePosetCore_face_aux hQ hQne (P.mem_faces_of_mem_facets hF)
          have hsub_FF : (((σ.erase (P.minVertex hR)).map (Function.Embedding.subtype _) :
              Finset E) : Set E) ⊆ FF := fun _ hx ↦ by
            obtain ⟨x, hx', rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hx)
            exact (mem_faceVertexFinset hQ x).mp (hFFeq ▸ P.subset_of_isPullingSimplex hFσ hx')
          have hins := hF_aff.insert fun hmem ↦
            hvF <| hFFeq ▸ (mem_faceVertexFinset hQ (P.minVertex hR)).mpr <|
              (hQ.of_isFace hFRQ).affineSpan_inter_eq_of_isFace (hFFQ.mono hFRQ.subset
                ((faceVertexFinset_subset_iff hQ hFFQ hFRQ).mp
                  (hFFeq.symm ▸ hFReq.symm ▸ P.subset_of_mem_facets hF))) hFFne ▸
              ⟨affineSpan_mono ℝ hsub_FF (by simpa using hmem),
                (mem_faceVertexFinset hQ (P.minVertex hR)).mp (hFReq ▸ P.minVertex_mem hR)⟩
          have hset : insert (P.minVertex hR).1
              (((σ.erase (P.minVertex hR)).map (Function.Embedding.subtype _) : Finset E) :
                Set E) = ((σ.map (Function.Embedding.subtype _) : Finset E) : Set E) := by
            ext y; simp only [Finset.coe_map, Function.Embedding.coe_subtype, Set.mem_insert_iff,
              Set.mem_image, Finset.mem_coe, Finset.mem_erase]
            refine ⟨fun h ↦ h.elim (fun h ↦ ⟨P.minVertex hR, hvσ, h.symm⟩)
              fun ⟨x, ⟨_, hxσ⟩, hxy⟩ ↦ ⟨x, hxσ, hxy⟩, fun ⟨x, hxσ, hxy⟩ ↦ ?_⟩
            by_cases hxv : x = P.minVertex hR
            · left; exact hxy.symm.trans (congrArg Subtype.val hxv)
            · right; exact ⟨x, ⟨hxv, hxσ⟩, hxy⟩
          have hins' : AffineIndepOn ℝ id
              (((σ.map (Function.Embedding.subtype _) : Finset E) : Set E)) := hset ▸ hins
          exact hins'
        · rwa [Finset.erase_eq_of_notMem hvσ] at hF_aff
  have hrng : Set.range ((↑) : (σ.map (Function.Embedding.subtype _) : Finset E) → E) =
      ((σ.map (Function.Embedding.subtype _) : Finset E) : Set E) := by ext x; simp
  exact (affineIndepOn_id_range_iff Subtype.coe_injective).mp
    (hrng ▸ hindOn R.card R σ rfl h)

private lemma inter_convexHull_orderedFacePosetCore {Q : Set E} (hQ : IsPolytope Q)
    (hQne : Q.Nonempty) [instLO : LinearOrder ↥(Q.extremePoints ℝ)]
    {R σ τ : Finset ↥(Q.extremePoints ℝ)}
    (hσ : (orderedFacePosetCore hQ hQne).IsPullingSimplex R σ)
    (hτ : (orderedFacePosetCore hQ hQne).IsPullingSimplex R τ) :
    convexHull ℝ ((σ.map (Function.Embedding.subtype _) : Finset E) : Set E) ∩
        convexHull ℝ ((τ.map (Function.Embedding.subtype _) : Finset E) : Set E) ⊆
      convexHull ℝ (((σ ∩ τ).map (Function.Embedding.subtype _) : Finset E) : Set E) := by
  let decV : DecidableEq ↥(Q.extremePoints ℝ) := instLO.toDecidableEq
  let P := orderedFacePosetCore hQ hQne
  have hgen : ∀ n : ℕ, ∀ R σ τ : Finset ↥(Q.extremePoints ℝ), R.card = n →
      P.IsPullingSimplex R σ → P.IsPullingSimplex R τ →
      convexHull ℝ ((σ.map (Function.Embedding.subtype _) : Finset E) : Set E) ∩
          convexHull ℝ ((τ.map (Function.Embedding.subtype _) : Finset E) : Set E) ⊆
        convexHull ℝ (((σ ∩ τ).map (Function.Embedding.subtype _) : Finset E) : Set E) := by
    intro n; induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro R σ τ hcard hσ hτ x ⟨hxσ, hxτ⟩
      have hR : R ∈ P.faces := P.mem_faces_of_isPullingSimplex hσ
      let v₀ := P.minVertex hR
      have hv₀_mem_Q : v₀.1 ∈ Q := v₀.2.1
      have hdecomp : ∀ {u : Finset ↥(Q.extremePoints ℝ)} {F : Set E},
          IsFace Q F → F.Nonempty → u.erase v₀ ⊆ faceVertexFinset hQ F →
          x ∈ convexHull ℝ ((u.map (Function.Embedding.subtype _) : Finset E) : Set E) →
          (∃ a ∈ Set.Icc (0 : ℝ) 1, ∃ y ∈ F, x = a • v₀.1 + (1 - a) • y ∧ (0 < a → v₀ ∈ u) ∧
            (a < 1 → y ∈ convexHull ℝ
              (((u.erase v₀).map (Function.Embedding.subtype _) : Finset E) : Set E))) := by
        let decE : DecidableEq E := Classical.decEq E
        intro u F hFQ hFne huF hxu
        obtain ⟨w, hw_nn, hw_sum, hw_eq⟩ := Finset.mem_convexHull'.mp hxu
        let a : ℝ := if v₀ ∈ u then w v₀.1 else 0
        let m' := (u.erase v₀).map (Function.Embedding.subtype _)
        have hmap_sub : m' ⊆ u.map (Function.Embedding.subtype _) :=
          Finset.map_subset_map.mpr (Finset.erase_subset _ _)
        have hmeq_of : v₀ ∈ u → u.map (Function.Embedding.subtype _) = insert v₀.1 m' :=
          fun hv_in ↦ by
            ext z; simp only [m', Finset.mem_map, Finset.mem_insert, Finset.mem_erase,
              Function.Embedding.coe_subtype]
            refine ⟨fun ⟨q, hq, hqz⟩ ↦ ?_,
              fun h ↦ h.elim (fun h ↦ ⟨v₀, hv_in, h.symm⟩) fun ⟨q, hq, hqz⟩ ↦ ⟨q, hq.2, hqz⟩⟩
            by_cases hqv : q = v₀
            · left; exact hqz.symm.trans (congrArg Subtype.val hqv)
            · right; exact ⟨q, ⟨hqv, hq⟩, hqz⟩
        have hv₀_not_m' : v₀.1 ∉ m' := by
          intro hmem; obtain ⟨q, hq, hqv⟩ := Finset.mem_map.mp hmem
          exact (Finset.mem_erase.mp hq).1 (Subtype.coe_injective hqv)
        have hsplit : x = a • v₀.1 + ∑ z ∈ m', w z • z := by
          rw [← hw_eq]; by_cases hv_in : v₀ ∈ u
          · rw [hmeq_of hv_in, Finset.sum_insert hv₀_not_m']; simp [a, hv_in]
          · simp [a, m', hv_in]
        have hsum_split : a + ∑ z ∈ m', w z = 1 := by
          rw [← hw_sum]; by_cases hv_in : v₀ ∈ u
          · rw [hmeq_of hv_in, Finset.sum_insert hv₀_not_m']; simp [a, hv_in]
          · simp [a, m', hv_in]
        have ha_nn : 0 ≤ a := by
          dsimp [a]; split_ifs with hv_in
          · exact hw_nn v₀.1 (Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨v₀, hv_in, rfl⟩))
          · exact le_rfl
        have ha_le : a ≤ 1 := by
          have := Finset.sum_nonneg fun z hz ↦ hw_nn z (Finset.mem_coe.mpr (hmap_sub hz)); linarith
        by_cases ha1 : a = 1
        · obtain ⟨y₀, hy₀⟩ := hFne
          have hw0 : ∀ z ∈ m', w z = 0 := (Finset.sum_eq_zero_iff_of_nonneg fun z hz ↦
            hw_nn _ (Finset.mem_coe.mpr (hmap_sub hz))).mp (by linarith)
          exact ⟨1, ⟨zero_le_one, le_rfl⟩, y₀, hy₀, by
            rw [hsplit, Finset.sum_eq_zero fun z hz ↦ by rw [hw0 z hz, zero_smul],
              ha1, one_smul, sub_self, zero_smul, add_zero],
            fun _ ↦ by by_contra hnot; simp [a, hnot] at ha1,
            fun hlt ↦ False.elim (lt_irrefl 1 hlt)⟩
        · have h1ma_pos : 0 < 1 - a := sub_pos.mpr (lt_of_le_of_ne ha_le ha1)
          let y : E := (1 - a)⁻¹ • ∑ z ∈ m', w z • z
          have hy_cv : y ∈ convexHull ℝ (m' : Set E) := by
            refine Finset.mem_convexHull'.mpr ⟨fun z ↦ (1 - a)⁻¹ * w z, fun z hz ↦
              mul_nonneg (inv_nonneg.mpr h1ma_pos.le)
                (hw_nn _ (Finset.mem_coe.mpr (hmap_sub (Finset.mem_coe.mp hz)))),
              by rw [← Finset.mul_sum, show ∑ z ∈ m', w z = 1 - a by linarith,
                inv_mul_cancel₀ h1ma_pos.ne'], by simp only [y, Finset.smul_sum, mul_smul]⟩
          exact ⟨a, ⟨ha_nn, ha_le⟩, y, convexHull_min (fun z hz ↦ by
            obtain ⟨q, hq, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hz)
            exact (mem_faceVertexFinset hQ q).mp (huF hq)) (hFQ.convex hQ.convex) hy_cv,
            by rw [hsplit]; simp [y, smul_smul, mul_inv_cancel₀ h1ma_pos.ne'],
            fun hpos ↦ by by_contra hnot; simp [a, hnot] at hpos, fun _ ↦ hy_cv⟩
      have hface_case : ∀ {F₁ F₂ : Set E} (hF₁Q : IsFace Q F₁) (hF₂Q : IsFace Q F₂),
          F₁.Nonempty → F₂.Nonempty → v₀.1 ∉ F₁ → v₀.1 ∉ F₂ →
          (faceVertexFinset hQ F₁).card < n →
          σ.erase v₀ ⊆ faceVertexFinset hQ F₁ → τ.erase v₀ ⊆ faceVertexFinset hQ F₂ →
          P.IsPullingSimplex (faceVertexFinset hQ F₁) (σ.erase v₀) →
          P.IsPullingSimplex (faceVertexFinset hQ F₂) (τ.erase v₀) →
          x ∈ convexHull ℝ (((σ ∩ τ).map (Function.Embedding.subtype _) : Finset E) : Set E) := by
        intro F₁ F₂ hF₁Q hF₂Q hF₁ne hF₂ne hvF₁ hvF₂ hlt_n hσF₁ hτF₂ hPσ hPτ
        obtain ⟨a₁, ha₁, y₁, hy₁F, hx₁, ha₁_mem, hy₁_cv⟩ := hdecomp hF₁Q hF₁ne hσF₁ hxσ
        obtain ⟨a₂, ha₂, y₂, hy₂F, hx₂, ha₂_mem, hy₂_cv⟩ := hdecomp hF₂Q hF₂ne hτF₂ hxτ
        have ha_eq : a₁ = a₂ := by
          have hasym : ∀ {b₁ b₂ : ℝ} {z₁ z₂ : E} {G₁ G₂ : Set E},
              IsFace Q G₁ → IsFace Q G₂ → v₀.1 ∉ G₁ →
              z₁ ∈ G₁ → z₂ ∈ G₂ → b₁ ∈ Set.Icc (0 : ℝ) 1 → b₂ ∈ Set.Icc (0 : ℝ) 1 →
              b₁ • v₀.1 + (1 - b₁) • z₁ = b₂ • v₀.1 + (1 - b₂) • z₂ → b₁ < b₂ → False := by
            intro b₁ b₂ z₁ z₂ G₁ G₂ hG₁Q hG₂Q hvG₁ hz₁ hz₂ hb₁ hb₂ hxeq hlt
            have h1mb₁ : 0 < 1 - b₁ := by linarith [hb₂.2]
            rcases eq_or_lt_of_le hb₂.2 with rfl | _
            · have heq : (1 - b₁) • (z₁ - v₀.1) = 0 := by
                calc (1 - b₁) • (z₁ - v₀.1) = (b₁ • v₀.1 + (1 - b₁) • z₁) - v₀.1 := by module
                  _ = 0 := by rw [hxeq]; module
              rcases smul_eq_zero.mp heq with h0 | h0
              · linarith
              · exact hvG₁ (sub_eq_zero.mp h0 ▸ hz₁)
            · let s : ℝ := (b₂ - b₁) / (1 - b₁)
              have hs_Ioo : s ∈ Set.Ioo (0 : ℝ) 1 :=
                ⟨div_pos (by linarith) h1mb₁, (div_lt_one h1mb₁).mpr (by linarith)⟩
              have hz₁_combo : (1 - s) • z₂ + s • v₀.1 = z₁ := by
                refine smul_right_injective E h1mb₁.ne' ?_
                have h1ms : 1 - s = (1 - b₂) / (1 - b₁) := by dsimp [s]; field_simp; ring
                dsimp only
                rw [smul_add, smul_smul, smul_smul, h1ms,
                  show (1 - b₁) * ((1 - b₂) / (1 - b₁)) = 1 - b₂ by field_simp,
                  show (1 - b₁) * s = b₂ - b₁ by dsimp [s]; field_simp]
                calc (1 - b₂) • z₂ + (b₂ - b₁) • v₀.1
                    = (b₂ • v₀.1 + (1 - b₂) • z₂) - b₁ • v₀.1 := by module
                  _ = (b₁ • v₀.1 + (1 - b₁) • z₁) - b₁ • v₀.1 := by rw [hxeq]
                  _ = (1 - b₁) • z₁ := by module
              exact hvG₁ (hG₁Q.mem_right_of_open_combo (hG₂Q.subset hz₂) hv₀_mem_Q hs_Ioo
                (hz₁_combo ▸ hz₁))
          by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hlt
          · exact hasym hF₁Q hF₂Q hvF₁ hy₁F hy₂F ha₁ ha₂ (hx₁.symm.trans hx₂) hlt
          · exact hasym hF₂Q hF₁Q hvF₂ hy₂F hy₁F ha₂ ha₁ (hx₂.symm.trans hx₁) hlt
        subst ha_eq
        by_cases ha1 : a₁ = 1
        · have hx_eq_v₀ : x = v₀.1 := by rw [hx₁, ha1, one_smul, sub_self, zero_smul, add_zero]
          exact subset_convexHull ℝ _ <| Finset.mem_coe.mpr <| Finset.mem_map.mpr
            ⟨v₀, Finset.mem_inter.mpr ⟨ha₁_mem (by linarith), ha₂_mem (by linarith)⟩, hx_eq_v₀.symm⟩
        · have ha_lt1 : a₁ < 1 := lt_of_le_of_ne ha₁.2 ha1
          have hy_eq : y₁ = y₂ := smul_right_injective E (sub_ne_zero.mpr ha_lt1.ne') <| by
            calc (1 - a₁) • y₁ = (a₁ • v₀.1 + (1 - a₁) • y₁) - a₁ • v₀.1 := by module
              _ = (a₁ • v₀.1 + (1 - a₁) • y₂) - a₁ • v₀.1 := by rw [hx₁.symm.trans hx₂]
              _ = (1 - a₁) • y₂ := by module
          have hy_in_F₁₂ : y₁ ∈ F₁ ∩ F₂ := ⟨hy₁F, hy_eq ▸ hy₂F⟩
          have hF₁₂Q : IsFace Q (F₁ ∩ F₂) := hF₁Q.inter hF₂Q
          have hF₁₂_card : (faceVertexFinset hQ (F₁ ∩ F₂)).card < n :=
            lt_of_le_of_lt (Finset.card_le_card fun z hz ↦
              (mem_faceVertexFinset hQ z).mpr ((mem_faceVertexFinset hQ z).mp hz).1) hlt_n
          let y_in_inter : y₁ ∈ convexHull ℝ
              ((((σ.erase v₀) ∩ (τ.erase v₀)).map (Function.Embedding.subtype _) : Finset E) :
                Set E) := by
            have hF₁_mem := faceVertexFinset_mem_orderedFacePosetCore hQ hQne hF₁Q hF₁ne
            have hF₂_mem := faceVertexFinset_mem_orderedFacePosetCore hQ hQne hF₂Q hF₂ne
            have hF₁₂_mem :=
              faceVertexFinset_mem_orderedFacePosetCore hQ hQne hF₁₂Q ⟨y₁, hy_in_F₁₂⟩
            have hy_ext : ∀ {u : Finset ↥(Q.extremePoints ℝ)},
                y₁ ∈ convexHull ℝ ((u.map (Function.Embedding.subtype _) : Finset E) : Set E) →
                y₁ ∈ convexHull ℝ (((u ∩ faceVertexFinset hQ (F₁ ∩ F₂)).map
                  (Function.Embedding.subtype _) : Finset E) : Set E) := fun {u} hyu ↦ by
              have hsubQ : convexHull ℝ
                  ((u.map (Function.Embedding.subtype _) : Finset E) : Set E) ⊆ Q :=
                convexHull_min (fun _ hw ↦ by
                  obtain ⟨q, _, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hw)
                  exact q.2.1) hQ.convex
              refine convexHull_mono (fun w hw ↦ ?_)
                (hF₁₂Q.isExtreme.convexHull_inter_subset hsubQ ⟨hyu, hy_in_F₁₂⟩)
              rw [Set.mem_inter_iff, Finset.mem_coe, Finset.mem_map] at hw
              obtain ⟨⟨q, hq, rfl⟩, hwF₁₂⟩ := hw
              exact Finset.mem_coe.mpr (Finset.mem_map.mpr
                ⟨q, Finset.mem_inter.mpr ⟨hq, (mem_faceVertexFinset hQ q).mpr hwF₁₂⟩, rfl⟩)
            have hPσ' := (P.isPullingSimplex_subface_iff hF₁_mem hF₁₂_mem
              ((faceVertexFinset_subset_iff hQ hF₁₂Q hF₁Q).mpr inter_subset_left) _).mpr
              ⟨P.isPullingSimplex_of_subset hPσ Finset.inter_subset_left, Finset.inter_subset_right⟩
            have hPτ' := (P.isPullingSimplex_subface_iff hF₂_mem hF₁₂_mem
              ((faceVertexFinset_subset_iff hQ hF₁₂Q hF₂Q).mpr inter_subset_right) _).mpr
              ⟨P.isPullingSimplex_of_subset hPτ Finset.inter_subset_left, Finset.inter_subset_right⟩
            have hih := ih _ hF₁₂_card (faceVertexFinset hQ (F₁ ∩ F₂)) _ _ rfl hPσ' hPτ'
              ⟨hy_ext (hy₁_cv ha_lt1), hy_ext (hy_eq ▸ hy₂_cv ha_lt1)⟩
            refine convexHull_mono (fun w hw ↦ ?_) hih
            obtain ⟨q, hq, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hw)
            simp only [Finset.mem_inter] at hq
            exact Finset.mem_coe.mpr (Finset.mem_map.mpr
              ⟨q, Finset.mem_inter.mpr ⟨hq.1.1, hq.2.1⟩, rfl⟩)
          have hsub_map : (((σ.erase v₀ ∩ τ.erase v₀).map (Function.Embedding.subtype _) :
              Finset E) : Set E) ⊆
              (((σ ∩ τ).map (Function.Embedding.subtype _) : Finset E) : Set E) := by
            intro w hw; obtain ⟨q, hq, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hw)
            simp only [Finset.mem_inter, Finset.mem_erase] at hq
            exact Finset.mem_coe.mpr (Finset.mem_map.mpr
              ⟨q, Finset.mem_inter.mpr ⟨hq.1.2, hq.2.2⟩, rfl⟩)
          have hy_final := convexHull_mono hsub_map y_in_inter
          by_cases ha0 : a₁ = 0
          · rwa [hx₁, ha0, zero_smul, sub_zero, one_smul, zero_add]
          · have hv_inter : v₀.1 ∈ (((σ ∩ τ).map (Function.Embedding.subtype _) : Finset E) :
                Set E) := Finset.mem_coe.mpr (Finset.mem_map.mpr
              ⟨v₀, Finset.mem_inter.mpr ⟨ha₁_mem (lt_of_le_of_ne ha₁.1 (Ne.symm ha0)),
                ha₂_mem (lt_of_le_of_ne ha₁.1 (Ne.symm ha0))⟩, rfl⟩)
            rw [hx₁]; exact (convex_convexHull ℝ _) (subset_convexHull ℝ _ hv_inter) hy_final
              ha₁.1 (sub_nonneg.mpr ha₁.2) (add_sub_cancel a₁ 1)
      rcases (P.isPullingSimplex_iff hR σ).mp hσ with rfl | hσ1 | ⟨F₁, hF₁, hvF₁, hF₁σ⟩
      · simp at hxσ
      · have hxv : x = v₀.1 := by simpa [hσ1] using hxσ
        have hvτ : v₀ ∈ τ := by
          rcases (P.isPullingSimplex_iff hR τ).mp hτ with rfl | rfl | ⟨F₂, hF₂, hvF₂, hF₂τ⟩
          · simp at hxτ
          · exact Finset.mem_singleton_self _
          · by_contra hv_not; rw [Finset.erase_eq_of_notMem hv_not] at hF₂τ
            obtain ⟨FF₂, hFF₂Q, -, hFF₂eq⟩ :=
              orderedFacePosetCore_face_aux hQ hQne (P.mem_faces_of_mem_facets hF₂)
            have hsubF₂ : ((τ.map (Function.Embedding.subtype _) : Finset E) : Set E) ⊆ FF₂ := by
              intro _ hq'; obtain ⟨q, hq, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hq')
              exact (mem_faceVertexFinset hQ q).mp (hFF₂eq ▸ P.subset_of_isPullingSimplex hF₂τ hq)
            exact hvF₂ (hFF₂eq ▸ (mem_faceVertexFinset hQ v₀).mpr
              (hxv ▸ convexHull_min hsubF₂ (hFF₂Q.convex hQ.convex) hxτ))
        exact subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_map.mpr
          ⟨v₀, Finset.mem_inter.mpr ⟨hσ1.symm ▸ Finset.mem_singleton_self _, hvτ⟩, hxv.symm⟩))
      · rcases (P.isPullingSimplex_iff hR τ).mp hτ with rfl | hτ1 | ⟨F₂, hF₂, hvF₂, hF₂τ⟩
        · simp at hxτ
        · have hxv : x = v₀.1 := by simpa [hτ1] using hxτ
          have hvσ : v₀ ∈ σ := by
            by_contra hv_not; rw [Finset.erase_eq_of_notMem hv_not] at hF₁σ
            obtain ⟨FF₁, hFF₁Q, -, hFF₁eq⟩ :=
              orderedFacePosetCore_face_aux hQ hQne (P.mem_faces_of_mem_facets hF₁)
            have hsubF₁ : ((σ.map (Function.Embedding.subtype _) : Finset E) : Set E) ⊆ FF₁ := by
              intro _ hq'; obtain ⟨q, hq, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hq')
              exact (mem_faceVertexFinset hQ q).mp (hFF₁eq ▸ P.subset_of_isPullingSimplex hF₁σ hq)
            exact hvF₁ (hFF₁eq ▸ (mem_faceVertexFinset hQ v₀).mpr
              (hxv ▸ convexHull_min hsubF₁ (hFF₁Q.convex hQ.convex) hxσ))
          exact subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_map.mpr
            ⟨v₀, Finset.mem_inter.mpr ⟨hvσ, hτ1.symm ▸ Finset.mem_singleton_self _⟩, hxv.symm⟩))
        · obtain ⟨FF₁, hFF₁Q, hFF₁ne, hFF₁eq⟩ :=
            orderedFacePosetCore_face_aux hQ hQne (P.mem_faces_of_mem_facets hF₁)
          obtain ⟨FF₂, hFF₂Q, hFF₂ne, hFF₂eq⟩ :=
            orderedFacePosetCore_face_aux hQ hQne (P.mem_faces_of_mem_facets hF₂)
          have hlt_n : (faceVertexFinset hQ FF₁).card < n := by
            rw [hFF₁eq, ← hcard]; exact P.card_lt_of_mem_facets hF₁
          exact hface_case hFF₁Q hFF₂Q hFF₁ne hFF₂ne
            (fun h ↦ hvF₁ (hFF₁eq ▸ (mem_faceVertexFinset hQ v₀).mpr h))
            (fun h ↦ hvF₂ (hFF₂eq ▸ (mem_faceVertexFinset hQ v₀).mpr h)) hlt_n
            (hFF₁eq ▸ P.subset_of_isPullingSimplex hF₁σ)
            (hFF₂eq ▸ P.subset_of_isPullingSimplex hF₂τ) (hFF₁eq ▸ hF₁σ) (hFF₂eq ▸ hF₂τ)
  exact hgen R.card R σ τ rfl hσ hτ

private lemma space_orderedFacePosetCore {Q : Set E} (hQ : IsPolytope Q) (hQne : Q.Nonempty)
    [instLO : LinearOrder ↥(Q.extremePoints ℝ)] {R : Finset ↥(Q.extremePoints ℝ)} {F : Set E}
    (hFQ : IsFace Q F) (hFne : F.Nonempty) (hFR : faceVertexFinset hQ F = R) :
    F ⊆ ⋃ (σ : Finset ↥(Q.extremePoints ℝ)),
      ⋃ (_ : (orderedFacePosetCore hQ hQne).IsPullingSimplex R σ),
      convexHull ℝ ((σ.map (Function.Embedding.subtype _) : Finset E) : Set E) := by
  let decE : DecidableEq E := Classical.decEq E
  let decV : DecidableEq ↥(Q.extremePoints ℝ) := instLO.toDecidableEq
  let P := orderedFacePosetCore hQ hQne
  have hgen : ∀ n : ℕ, ∀ F : Set E, ∀ R : Finset ↥(Q.extremePoints ℝ),
      R.card = n → IsFace Q F → F.Nonempty → faceVertexFinset hQ F = R →
      F ⊆ ⋃ (σ : Finset ↥(Q.extremePoints ℝ)), ⋃ (_ : P.IsPullingSimplex R σ),
        convexHull ℝ ((σ.map (Function.Embedding.subtype _) : Finset E) : Set E) := by
    intro n; induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro F R hcard hFQ hFne hFR x hxF
      subst hFR
      have hR : faceVertexFinset hQ F ∈ P.faces :=
        faceVertexFinset_mem_orderedFacePosetCore hQ hQne hFQ hFne
      let v₀ := P.minVertex hR
      have hv₀F : v₀.1 ∈ F := (mem_faceVertexFinset hQ v₀).mp (P.minVertex_mem hR)
      by_cases hxv₀ : x = v₀.1
      · refine mem_iUnion.mpr ⟨{v₀}, mem_iUnion.mpr ⟨P.isPullingSimplex_singleton_minVertex hR, ?_⟩⟩
        exact subset_convexHull ℝ _ (by simp [hxv₀])
      · let ray := fun t : ℝ ↦ v₀.1 + t • (x - v₀.1)
        let S : Set ℝ := {t : ℝ | 1 ≤ t ∧ ray t ∈ F}
        have hS_ne : S.Nonempty := ⟨1, le_rfl, by simpa [ray] using hxF⟩
        have hS_closed : IsClosed S := (isClosed_Ici (a := (1 : ℝ))).inter
          ((hQ.of_isFace hFQ).isCompact.isClosed.preimage
            (continuous_const.add (continuous_id.smul continuous_const)))
        have hS_bdd : BddAbove S := by
          obtain ⟨M, hM⟩ := (hQ.of_isFace hFQ).isCompact.isBounded.exists_norm_le
          have hx_pos : 0 < ‖x - v₀.1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxv₀)
          refine ⟨(M + ‖v₀.1‖) / ‖x - v₀.1‖, fun t ht ↦ (le_div_iff₀ hx_pos).mpr ?_⟩
          have h1 : ‖ray t‖ ≤ M := hM _ ht.2
          have h2 : t * ‖x - v₀.1‖ = ‖t • (x - v₀.1)‖ := by
            rw [norm_smul, Real.norm_of_nonneg (by linarith [ht.1])]
          have h3 : ‖t • (x - v₀.1)‖ = ‖ray t - v₀.1‖ := by simp [ray]
          linarith [norm_sub_le (ray t) v₀.1]
        let t₀ := sSup S
        have ht₀_mem : t₀ ∈ S := hS_closed.csSup_mem hS_ne hS_bdd
        let z := ray t₀
        have hz_mem_F : z ∈ F := ht₀_mem.2
        have h1t₀ : (1 : ℝ) ≤ t₀ := ht₀_mem.1
        have hv₀_not_MF : v₀.1 ∉ minimalFace F z := fun hv_in ↦ by
          obtain ⟨p, hp_int, hp_coe⟩ :=
            mem_intrinsicInterior.mp (mem_intrinsicInterior_minimalFace (hQ.of_isFace hFQ) hz_mem_F)
          have hz_aff : z ∈ affineSpan ℝ (minimalFace F z) := by
            have hp2 := p.2; rw [hp_coe] at hp2; exact hp2
          have hdir : z - v₀.1 ∈ (affineSpan ℝ (minimalFace F z)).direction := by
            rw [direction_affineSpan]
            exact vsub_mem_vectorSpan ℝ (mem_minimalFace F z) hv_in
          let φ : ℝ → affineSpan ℝ (minimalFace F z) := fun δ ↦ ⟨z + δ • (z - v₀.1), by
            rw [add_comm, ← vadd_eq_add]
            exact AffineSubspace.vadd_mem_of_mem_direction
              (Submodule.smul_mem _ δ hdir) hz_aff⟩
          have hφ_cont : Continuous φ :=
            (continuous_const.add (continuous_id.smul continuous_const)).subtype_mk _
          have hmem_nhds :
              interior ((↑) ⁻¹' minimalFace F z : Set (affineSpan ℝ (minimalFace F z))) ∈ 𝓝 p :=
            isOpen_interior.mem_nhds hp_int
          have htend : Tendsto φ (𝓝[>] (0 : ℝ)) (𝓝 p) :=
            (Subtype.ext (by simp [φ, hp_coe]) : φ 0 = p) ▸
              (hφ_cont.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
          obtain ⟨ε, hε_pos, hε_mem⟩ := (Filter.Eventually.and
            (self_mem_nhdsWithin (s := Ioi (0 : ℝ))) (htend.eventually hmem_nhds)).exists
          have hε_gt : (0 : ℝ) < ε := hε_pos
          have hε_sub : φ ε ∈ (↑) ⁻¹' minimalFace F z := interior_subset hε_mem
          have hz_F : z + ε • (z - v₀.1) ∈ F := minimalFace_subset_self hz_mem_F hε_sub
          have ht₀_le : t₀ * (1 + ε) ≤ t₀ := le_csSup hS_bdd
            ⟨by nlinarith, by
              simpa [ray, z, smul_add, smul_smul, add_assoc] using
                (show v₀.1 + (t₀ * (1 + ε)) • (x - v₀.1) = z + ε • (z - v₀.1) by
                  dsimp [z, ray]; module) ▸ hz_F⟩
          nlinarith
        obtain ⟨H, hHF, hzH, hv₀H⟩ := (hQ.of_isFace hFQ).exists_isFacet_superset_notMem
          (isFace_minimalFace (hQ.of_isFace hFQ) hz_mem_F) (minimalFace_nonempty F z)
          hv₀F hv₀_not_MF
        have hHQ : IsFace Q H := hFQ.trans hQ hHF.1
        have hH_mem : faceVertexFinset hQ H ∈ P.facets (faceVertexFinset hQ F) := by
          refine P.mem_facets.mpr ⟨faceVertexFinset_mem_orderedFacePosetCore hQ hQne hHQ hHF.2.1,
            (faceVertexFinset_ssubset_iff hQ hHQ hFQ).mpr
              (ssubset_iff_subset_ne.mpr ⟨hHF.1.subset, hHF.2.2.1⟩), fun G hG hHG hGF ↦ ?_⟩
          obtain ⟨K, hKQ, hKne, rfl⟩ := orderedFacePosetCore_face_aux hQ hQne hG
          have hHK := (faceVertexFinset_ssubset_iff hQ hHQ hKQ).mp hHG
          have hKF := (faceVertexFinset_subset_iff hQ hKQ hFQ).mp hGF
          have hdim_lt := affineDim_lt_of_isFace_ne (hKQ.convex hQ.convex)
            (hHQ.mono hKQ.subset hHK.subset) hHF.2.1 hHK.ne
          have hK_eq : K = F := by
            by_contra hne
            have hKF_lt := affineDim_lt_of_isFace_ne (hFQ.convex hQ.convex)
              (hKQ.mono hFQ.subset hKF) hKne hne
            have hHF_dim := hHF.2.2.2; omega
          subst hK_eq; rfl
        have hcard_H : (faceVertexFinset hQ H).card < n := by
          rw [← hcard]; exact P.card_lt_of_mem_facets hH_mem
        obtain ⟨σ', hσ'_mem⟩ :=
          mem_iUnion.mp (ih _ hcard_H H _ rfl hHQ hHF.2.1 rfl (hzH (mem_minimalFace F z)))
        obtain ⟨hσ'P, hz_cv⟩ := mem_iUnion.mp hσ'_mem
        have hv₀_not_H : v₀ ∉ faceVertexFinset hQ H :=
          fun h ↦ hv₀H ((mem_faceVertexFinset hQ v₀).mp h)
        have hσ_P : P.IsPullingSimplex (faceVertexFinset hQ F) (insert v₀ σ') := by
          refine (P.isPullingSimplex_iff hR (insert v₀ σ')).mpr
            (Or.inr (Or.inr ⟨faceVertexFinset hQ H, hH_mem, hv₀_not_H, ?_⟩))
          rw [Finset.erase_insert_eq_erase]
          exact P.isPullingSimplex_of_subset hσ'P (Finset.erase_subset _ _)
        refine mem_iUnion.mpr ⟨insert v₀ σ', mem_iUnion.mpr ⟨hσ_P, ?_⟩⟩
        have hv_mem : v₀.1 ∈ (((insert v₀ σ').map (Function.Embedding.subtype _) : Finset E) :
            Set E) := by simp
        have hσ'_sub : ((σ'.map (Function.Embedding.subtype _) : Finset E) : Set E) ⊆
            (((insert v₀ σ').map (Function.Embedding.subtype _) : Finset E) : Set E) :=
          Finset.coe_subset.mpr (Finset.map_subset_map.mpr (Finset.subset_insert _ _))
        have hx_combo : x = (1 - t₀⁻¹) • v₀.1 + t₀⁻¹ • z := by
          have ht₀_ne : t₀ ≠ 0 := by linarith
          dsimp [z, ray]; rw [smul_add, smul_smul, inv_mul_cancel₀ ht₀_ne, one_smul]; module
        rw [hx_combo]
        exact (convex_convexHull ℝ _) (subset_convexHull ℝ _ hv_mem)
          (convexHull_mono hσ'_sub hz_cv) (sub_nonneg.mpr (inv_le_one_of_one_le₀ h1t₀))
          (inv_nonneg.mpr (by linarith)) (sub_add_cancel 1 t₀⁻¹)
  exact hgen _ F R rfl hFQ hFne hFR

private noncomputable def pullingSimplicialComplexCore {Q : Set E} (hQ : IsPolytope Q)
    (hQne : Q.Nonempty) [instLO : LinearOrder ↥(Q.extremePoints ℝ)] :
    Geometry.SimplicialComplex ℝ E :=
  Geometry.SimplicialComplex.ofErase
    (Finset.map (Function.Embedding.subtype (· ∈ Q.extremePoints ℝ)) ''
      ((orderedFacePosetCore hQ hQne).pullingSimplices : Set (Finset ↥(Q.extremePoints ℝ))))
    (fun _ hs ↦ by
      let P := orderedFacePosetCore hQ hQne
      obtain ⟨_, hσ, rfl⟩ := hs
      exact orderedFacePosetCore_affineIndependent hQ hQne (P.mem_pullingSimplices.mp hσ))
    (fun s t hst hs ↦ by
      let P := orderedFacePosetCore hQ hQne
      let _ : DecidablePred (fun x : ↥(Q.extremePoints ℝ) ↦ x.1 ∈ t) := Classical.decPred _
      obtain ⟨σ, hσ, rfl⟩ := hs
      refine ⟨σ.filter (fun x ↦ x.1 ∈ t),
        P.mem_pullingSimplices.mpr
          (P.isPullingSimplex_of_subset (P.mem_pullingSimplices.mp hσ) (Finset.filter_subset _ _)),
        ?_⟩
      ext y; simp only [Finset.mem_map, Finset.mem_filter, Function.Embedding.coe_subtype]
      exact ⟨fun ⟨x, ⟨_, hxt⟩, hxy⟩ ↦ hxy ▸ hxt, fun hyt ↦ by
        obtain ⟨x, _, hxy⟩ := Finset.mem_map.mp (hst hyt)
        dsimp only [Function.Embedding.coe_subtype] at hxy
        exact ⟨x, ⟨‹_›, hxy.symm ▸ hyt⟩, hxy⟩⟩)
    (fun _ hs _ ht ↦ by
      let P := orderedFacePosetCore hQ hQne
      obtain ⟨σ, hσ, rfl⟩ := hs
      obtain ⟨τ, hτ, rfl⟩ := ht
      have hinter := inter_convexHull_orderedFacePosetCore hQ hQne
        (P.mem_pullingSimplices.mp hσ) (P.mem_pullingSimplices.mp hτ)
      have hmap : (((σ ∩ τ).map (Function.Embedding.subtype _) : Finset E) : Set E) =
          ((σ.map (Function.Embedding.subtype _) : Finset E) : Set E) ∩
          ((τ.map (Function.Embedding.subtype _) : Finset E) : Set E) := by
        ext y; simp
      rwa [← hmap])

private lemma faces_pullingSimplicialComplexCore {Q : Set E} (hQ : IsPolytope Q)
    (hQne : Q.Nonempty) [instLO : LinearOrder ↥(Q.extremePoints ℝ)] :
    (pullingSimplicialComplexCore hQ hQne).faces =
      (Finset.map (Function.Embedding.subtype (· ∈ Q.extremePoints ℝ)) ''
        ((orderedFacePosetCore hQ hQne).pullingSimplices : Set (Finset ↥(Q.extremePoints ℝ)))) \
        {∅} := rfl

/-- Geometric **pulling simplicial complex** associated to a nonempty polytope `Q` and an
injective `ℕ`-valued vertex key `key : E → ℕ`. -/
noncomputable def IsPolytope.pullingSimplicialComplex {Q : Set E} (hQ : IsPolytope Q)
    (hQne : Q.Nonempty) {key : E → ℕ} (hkey : Set.InjOn key (Q.extremePoints ℝ)) :
    Geometry.SimplicialComplex ℝ E :=
  let _ := hQ.keyLinearOrder hkey
  pullingSimplicialComplexCore hQ hQne

private lemma isPolytopeTriangulation_pullingSimplicialComplexCore {Q : Set E} (hQ : IsPolytope Q)
    (hQne : Q.Nonempty) [instLO : LinearOrder ↥(Q.extremePoints ℝ)] :
    IsPolytopeTriangulation Q (pullingSimplicialComplexCore hQ hQne) := by
  let P := orderedFacePosetCore hQ hQne
  let K := pullingSimplicialComplexCore hQ hQne
  let C : Set (Finset E) :=
    (Finset.map (Function.Embedding.subtype (· ∈ Q.extremePoints ℝ)) :
        Finset ↥(Q.extremePoints ℝ) → Finset E) ''
      (P.pullingSimplices : Set (Finset ↥(Q.extremePoints ℝ)))
  have hof : K.faces = C \ {∅} := faces_pullingSimplicialComplexCore hQ hQne
  have hfaces_sub : K.faces ⊆ C := hof ▸ Set.sdiff_subset
  refine ⟨(P.pullingSimplices.finite_toSet.image _).subset hfaces_sub, Subset.antisymm ?_ ?_,
      fun v hv ↦ ?_⟩
  · intro x hx
    obtain ⟨s, hs, hxs⟩ := K.mem_space_iff.mp hx
    obtain ⟨σ, _, rfl⟩ := hfaces_sub hs
    exact convexHull_min (fun _ hy ↦ by
      obtain ⟨q, _, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hy); exact q.2.1) hQ.convex hxs
  · intro x hx
    obtain ⟨σ, hσ⟩ := mem_iUnion.mp
      (space_orderedFacePosetCore hQ hQne (isFace_self Q) hQne rfl hx)
    obtain ⟨hσP, hxσ⟩ := mem_iUnion.mp hσ
    have hσne : σ.Nonempty := by
      by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
      simp [hemp] at hxσ
    have hmem_faces : σ.map (Function.Embedding.subtype _) ∈ K.faces := by
      rw [hof]; exact ⟨⟨σ, P.mem_pullingSimplices.mpr hσP, rfl⟩,
        (Finset.map_nonempty.mpr hσne).ne_empty⟩
    exact K.mem_space_iff.mpr ⟨_, hmem_faces, hxσ⟩
  · rw [Geometry.SimplicialComplex.mem_vertices] at hv
    obtain ⟨σ, _, hσeq⟩ := hfaces_sub hv
    have hmem : v ∈ σ.map (Function.Embedding.subtype _) := hσeq.symm ▸ Finset.mem_singleton_self v
    obtain ⟨q, _, rfl⟩ := Finset.mem_map.mp hmem
    exact q.2

/-- Every geometric pulling simplicial complex of a nonempty polytope `Q` is a polytope
triangulation of `Q`. -/
theorem IsPolytope.isPolytopeTriangulation_pullingSimplicialComplex {Q : Set E} (hQ : IsPolytope Q)
    (hQne : Q.Nonempty) {key : E → ℕ} (hkey : Set.InjOn key (Q.extremePoints ℝ)) :
    IsPolytopeTriangulation Q (hQ.pullingSimplicialComplex hQne hkey) :=
  let _ := hQ.keyLinearOrder hkey
  isPolytopeTriangulation_pullingSimplicialComplexCore hQ hQne

/-- Every nonempty convex polytope `Q` admits a polytope triangulation. -/
theorem IsPolytope.exists_isPolytopeTriangulation {Q : Set E} (hQ : IsPolytope Q)
    (hQne : Q.Nonempty) :
    ∃ K : Geometry.SimplicialComplex ℝ E, IsPolytopeTriangulation Q K := by
  let _ : DecidableEq E := Classical.decEq E
  let e := hQ.extremePoints_finite.toFinset.equivFin
  let key : E → ℕ := fun x ↦ if hx : x ∈ hQ.extremePoints_finite.toFinset then (e ⟨x, hx⟩).1 else 0
  have hkey : Set.InjOn key (Q.extremePoints ℝ) := fun x hx y hy hxy ↦ by
    have hx' := hQ.extremePoints_finite.mem_toFinset.mpr hx
    have hy' := hQ.extremePoints_finite.mem_toFinset.mpr hy
    simp only [key, hx', hy', ↓reduceDIte] at hxy
    exact congrArg Subtype.val (e.injective (Fin.ext hxy))
  exact ⟨hQ.pullingSimplicialComplex hQne hkey,
    hQ.isPolytopeTriangulation_pullingSimplicialComplex hQne hkey⟩

private lemma exists_isFacet_notMem_of_one_le_affineDim {C : Set E} (hC : IsPolytope C)
    {v : E} (hvC : v ∈ C) (hdim : 1 ≤ affineDim C) :
    ∃ F : Set E, IsFacet C F ∧ v ∉ F := by
  obtain ⟨u, hu, huv⟩ : ∃ u ∈ C.extremePoints ℝ, u ≠ v := by
    by_contra hall; push Not at hall
    have hsub : C ⊆ {v} := by
      calc C = convexHull ℝ (C.extremePoints ℝ) := hC.convexHull_extremePoints
        _ ⊆ convexHull ℝ {v} := convexHull_mono (fun x hx ↦ mem_singleton_iff.mpr (hall x hx))
        _ = {v} := convexHull_singleton v
    have hCeq : C = {v} := Subset.antisymm hsub (singleton_subset_iff.mpr hvC)
    rw [hCeq, affineDim_singleton] at hdim; omega
  have hu_face : IsFace C {u} :=
    (hC.isFace_iff_isExtreme (convex_singleton u)).mpr (isExtreme_singleton.mpr hu)
  obtain ⟨F, hFC, _, hvF⟩ := hC.exists_isFacet_superset_notMem
    hu_face (singleton_nonempty u) hvC fun h ↦ huv (mem_singleton_iff.mp h).symm
  exact ⟨F, hFC, hvF⟩

private lemma face_vertex_avoiding_pulling_core {Q C : Set E} (hQ : IsPolytope Q)
    (hC : IsFace Q C) (hCne : C.Nonempty) {v : E} (hvQ : v ∈ Q.extremePoints ℝ) (hvC : v ∈ C)
    [instLO : LinearOrder ↥(Q.extremePoints ℝ)]
    (hv₀_le : ∀ w : ↥(Q.extremePoints ℝ), (⟨v, hvQ⟩ : ↥(Q.extremePoints ℝ)) ≤ w) :
    ∃ K : Geometry.SimplicialComplex ℝ E, IsPolytopeTriangulation Q K ∧
      (∀ s ∈ K.facets, v ∈ s) ∧
      (∀ s ∈ K.faces,
        (1 ≤ affineDim C → ∃ F : Set E, IsFacet C F ∧ v ∉ F ∧ ((s : Set E) ∩ C) \ {v} ⊆ F) ∧
        affineSpan ℝ (((s : Set E) ∩ C) \ {v}) < affineSpan ℝ C) := by
  have hQne : Q.Nonempty := hCne.mono hC.subset
  let P := orderedFacePosetCore hQ hQne
  let K := pullingSimplicialComplexCore hQ hQne
  let hT := isPolytopeTriangulation_pullingSimplicialComplexCore hQ hQne
  let v₀ : ↥(Q.extremePoints ℝ) := ⟨v, hvQ⟩
  have hmin_top : P.minVertex P.top_mem = v₀ :=
    (P.eq_minVertex_of_le P.top_mem ((mem_faceVertexFinset hQ v₀).mpr hvQ.1)
      fun w _ ↦ hv₀_le w).symm
  refine ⟨K, hT, fun s hs ↦ ?_, fun s hs ↦ ?_⟩
  · have hof : K.faces =
        ((Finset.map (Function.Embedding.subtype (· ∈ Q.extremePoints ℝ)) :
            Finset ↥(Q.extremePoints ℝ) → Finset E) ''
          (P.pullingSimplices : Set (Finset ↥(Q.extremePoints ℝ)))) \ {∅} :=
      faces_pullingSimplicialComplexCore hQ hQne
    have hfaces_sub := hof ▸ Set.sdiff_subset
    obtain ⟨σ, hσ, rfl⟩ := hfaces_sub (K.facets_subset hs)
    have hσP : P.IsPullingSimplex P.top σ := P.mem_pullingSimplices.mp hσ
    have hinsP : P.IsPullingSimplex P.top (insert v₀ σ) :=
      hmin_top ▸ P.isPullingSimplex_insert_minVertex P.top_mem hσP
    have hins_faces : (insert v₀ σ).map (Function.Embedding.subtype _) ∈ K.faces := by
      rw [hof]; exact ⟨⟨insert v₀ σ, P.mem_pullingSimplices.mpr hinsP, rfl⟩,
        (Finset.map_nonempty.mpr (Finset.insert_nonempty _ _)).ne_empty⟩
    have hsub : σ.map (Function.Embedding.subtype _) ⊆
        (insert v₀ σ).map (Function.Embedding.subtype _) :=
      Finset.map_subset_map.mpr (Finset.subset_insert _ _)
    have heq := (K.mem_facets.mp hs).2 _ hins_faces hsub
    rw [heq]; exact Finset.mem_map.mpr ⟨v₀, Finset.mem_insert_self _ _, rfl⟩
  · have hof : K.faces =
        ((Finset.map (Function.Embedding.subtype (· ∈ Q.extremePoints ℝ)) :
            Finset ↥(Q.extremePoints ℝ) → Finset E) ''
          (P.pullingSimplices : Set (Finset ↥(Q.extremePoints ℝ)))) \ {∅} :=
      faces_pullingSimplicialComplexCore hQ hQne
    have hfaces_sub := hof ▸ Set.sdiff_subset
    obtain ⟨σ, hσ, rfl⟩ := hfaces_sub hs
    have hσP : P.IsPullingSimplex P.top σ := P.mem_pullingSimplices.mp hσ
    let RC := faceVertexFinset hQ C
    have hRC_mem : RC ∈ P.faces := faceVertexFinset_mem_orderedFacePosetCore hQ hQne hC hCne
    have hmin_RC : P.minVertex hRC_mem = v₀ :=
      (P.eq_minVertex_of_le hRC_mem ((mem_faceVertexFinset hQ v₀).mpr hvC)
        fun w _ ↦ hv₀_le w).symm
    have hσ_RC : P.IsPullingSimplex RC (σ ∩ RC) :=
      (P.isPullingSimplex_subface_iff P.top_mem hRC_mem (P.subset_top RC hRC_mem) (σ ∩ RC)).mpr
        ⟨P.isPullingSimplex_of_subset hσP Finset.inter_subset_left, Finset.inter_subset_right⟩
    have hsub_sC : (((σ ∩ RC).erase v₀).map (Function.Embedding.subtype _) : Set E) =
        (((σ.map (Function.Embedding.subtype _) : Finset E) : Set E) ∩ C) \ {v} := by
      ext y; simp only [Finset.coe_map, Function.Embedding.coe_subtype, Set.mem_image,
        Finset.mem_coe, Finset.mem_erase, Finset.mem_inter, Set.mem_sdiff, Set.mem_singleton_iff,
        mem_faceVertexFinset, RC]
      refine ⟨fun ⟨q, ⟨hqv, hqσ, hqC⟩, hqy⟩ ↦ ⟨⟨⟨q, hqσ, hqy⟩, hqy ▸ hqC⟩,
        fun heq ↦ hqv (Subtype.ext (hqy.trans heq))⟩, fun ⟨⟨⟨q, hqσ, hqy⟩, hyC⟩, hyv⟩ ↦
        ⟨q, ⟨fun hq ↦ hyv (hqy.symm.trans (congrArg Subtype.val hq)), hqσ, hqy.symm ▸ hyC⟩, hqy⟩⟩
    rw [← hsub_sC]
    have hempty_case : (σ ∩ RC).erase v₀ = ∅ →
        (1 ≤ affineDim C → ∃ F : Set E, IsFacet C F ∧ v ∉ F ∧
          ((((σ ∩ RC).erase v₀).map (Function.Embedding.subtype _) : Finset E) : Set E) ⊆ F) ∧
        affineSpan ℝ
            ((((σ ∩ RC).erase v₀).map (Function.Embedding.subtype _) : Finset E) : Set E) <
          affineSpan ℝ C := fun hemp' ↦ by
      rw [hemp', Finset.map_empty, Finset.coe_empty]
      refine ⟨fun h1 ↦ ?_, ?_⟩
      · obtain ⟨F, hFC, hvF⟩ := exists_isFacet_notMem_of_one_le_affineDim (hQ.of_isFace hC) hvC h1
        exact ⟨F, hFC, hvF, empty_subset F⟩
      · rw [AffineSubspace.span_empty]; exact bot_lt_iff_ne_bot.mpr <| by
          rintro hbot; obtain ⟨c, hc⟩ := hCne
          have hc' := subset_affineSpan ℝ C hc
          rw [hbot] at hc'; exact hc'
    rcases (P.isPullingSimplex_iff hRC_mem (σ ∩ RC)).mp hσ_RC with
      hemp | hsing | ⟨RF, hRF, hvRF, hRFσ⟩
    · exact hempty_case (by simp [hemp])
    · exact hempty_case (by simp [hsing, hmin_RC])
    · obtain ⟨FF, hFFQ, hFFne, hFFeq⟩ :=
        orderedFacePosetCore_face_aux hQ hQne (P.mem_faces_of_mem_facets hRF)
      have hv_not_FF : v ∉ FF := fun h ↦ hvRF (by
        rw [← hFFeq, hmin_RC]; exact (mem_faceVertexFinset hQ v₀).mpr h)
      have hFF_sub_C : FF ⊆ C := (faceVertexFinset_subset_iff hQ hFFQ hC).mp
        (hFFeq.symm ▸ P.subset_of_mem_facets hRF)
      have hFFC : IsFace C FF := hFFQ.mono hC.subset hFF_sub_C
      obtain ⟨F, hFC, hFFF, hvF⟩ :=
        (hQ.of_isFace hC).exists_isFacet_superset_notMem hFFC hFFne hvC hv_not_FF
      have hsub_F : (((σ ∩ RC).erase v₀).map (Function.Embedding.subtype _) : Set E) ⊆ F :=
        fun _ hy ↦ by
          obtain ⟨q, hq, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hy)
          have hq' := P.subset_of_isPullingSimplex hRFσ (hmin_RC ▸ hq)
          exact hFFF ((mem_faceVertexFinset hQ q).mp (hFFeq ▸ hq'))
      refine ⟨fun _ ↦ ⟨F, hFC, hvF, hsub_F⟩, lt_of_le_of_lt (affineSpan_mono ℝ hsub_F) ?_⟩
      exact lt_of_le_of_ne (affineSpan_mono ℝ hFC.1.subset) fun heq ↦ hvF <| by
        have h1 := (hQ.of_isFace hC).affineSpan_inter_eq_of_isFace hFC.1 hFC.2.1
        rw [heq] at h1; rw [← h1]; exact ⟨subset_affineSpan ℝ C hvC, hvC⟩

private lemma face_vertex_avoiding_pulling_key {Q C : Set E} (hQ : IsPolytope Q)
    (hC : IsFace Q C) (hCne : C.Nonempty) {v : E} (hvQ : v ∈ Q.extremePoints ℝ) (hvC : v ∈ C)
    {key : E → ℕ} (hkey : Set.InjOn key (Q.extremePoints ℝ))
    (hv_min : ∀ w ∈ Q.extremePoints ℝ, key v ≤ key w) :
    ∃ K : Geometry.SimplicialComplex ℝ E, IsPolytopeTriangulation Q K ∧
      (∀ s ∈ K.facets, v ∈ s) ∧
      (∀ s ∈ K.faces,
        (1 ≤ affineDim C → ∃ F : Set E, IsFacet C F ∧ v ∉ F ∧ ((s : Set E) ∩ C) \ {v} ⊆ F) ∧
        affineSpan ℝ (((s : Set E) ∩ C) \ {v}) < affineSpan ℝ C) :=
  let _ := hQ.keyLinearOrder hkey
  face_vertex_avoiding_pulling_core hQ hC hCne hvQ hvC fun w ↦ hv_min w.1 w.2

/-- **Face-vertex-avoiding pulling triangulation theorem**: for any nonempty face `C` of a convex
polytope `Q` and vertex `v ∈ Q.extremePoints ℝ ∩ C`, there exists a polytope triangulation `K`
of `Q` such that every facet of `K` contains `v`, and for every simplex `s ∈ K.faces`,
`(s ∩ C) \ {v}` is contained in a facet of `C` avoiding `v` (when `1 ≤ affineDim C`) and
unconditionally spans a strictly smaller affine subspace than `C`. -/
theorem IsPolytope.exists_isPolytopeTriangulation_face_vertex_avoiding {Q C : Set E}
    (hQ : IsPolytope Q) (hC : IsFace Q C) (hCne : C.Nonempty) {v : E}
    (hvQ : v ∈ Q.extremePoints ℝ) (hvC : v ∈ C) :
    ∃ K : Geometry.SimplicialComplex ℝ E, IsPolytopeTriangulation Q K ∧
      (∀ s ∈ K.facets, v ∈ s) ∧
      (∀ s ∈ K.faces,
        (1 ≤ affineDim C → ∃ F : Set E, IsFacet C F ∧ v ∉ F ∧ ((s : Set E) ∩ C) \ {v} ⊆ F) ∧
        affineSpan ℝ (((s : Set E) ∩ C) \ {v}) < affineSpan ℝ C) := by
  classical
  let e := (hQ.extremePoints_finite.toFinset.erase v).equivFin
  let key : E → ℕ := fun x ↦
    if hx : x ∈ hQ.extremePoints_finite.toFinset.erase v then (e ⟨x, hx⟩).1 + 1 else 0
  have hkey : Set.InjOn key (Q.extremePoints ℝ) := fun x hx y hy hxy ↦ by
    by_cases hxv : x = v <;> by_cases hyv : y = v
    · exact hxv.trans hyv.symm
    · have hy' : y ∈ hQ.extremePoints_finite.toFinset.erase v :=
        Finset.mem_erase.mpr ⟨hyv, hQ.extremePoints_finite.mem_toFinset.mpr hy⟩
      have hx' : x ∉ hQ.extremePoints_finite.toFinset.erase v := by simp [hxv]
      simp only [key, dite_eq_right hx', dite_eq_left hy'] at hxy
      exact absurd hxy (Nat.zero_ne_add_one _)
    · have hx' : x ∈ hQ.extremePoints_finite.toFinset.erase v :=
        Finset.mem_erase.mpr ⟨hxv, hQ.extremePoints_finite.mem_toFinset.mpr hx⟩
      have hy' : y ∉ hQ.extremePoints_finite.toFinset.erase v := by simp [hyv]
      simp only [key, dite_eq_left hx', dite_eq_right hy'] at hxy
      exact absurd hxy (Nat.add_one_ne_zero _)
    · have hx' : x ∈ hQ.extremePoints_finite.toFinset.erase v :=
        Finset.mem_erase.mpr ⟨hxv, hQ.extremePoints_finite.mem_toFinset.mpr hx⟩
      have hy' : y ∈ hQ.extremePoints_finite.toFinset.erase v :=
        Finset.mem_erase.mpr ⟨hyv, hQ.extremePoints_finite.mem_toFinset.mpr hy⟩
      simp only [key, hx', hy', ↓reduceDIte, Nat.add_right_cancel_iff] at hxy
      exact congrArg Subtype.val (e.injective (Fin.ext hxy))
  have hv_min : ∀ w ∈ Q.extremePoints ℝ, key v ≤ key w := fun w _ ↦ by
    have hv0 : key v = 0 := by simp [key]
    rw [hv0]; exact Nat.zero_le _
  exact face_vertex_avoiding_pulling_key hQ hC hCne hvQ hvC hkey hv_min

end PullingConstruction

section Witness

/-- Non-vacuity witness on `[0, 1] ⊆ ℝ`: the closed unit interval admits a face-vertex-avoiding
polytope triangulation whose facets contain `0` and have cardinality `2 = affineDim [0, 1] + 1`. -/
theorem unitInterval_pullingTriangulation_witness :
    ∃ K : Geometry.SimplicialComplex ℝ ℝ,
      IsPolytopeTriangulation (Set.Icc (0 : ℝ) 1) K ∧
      (∀ s ∈ K.facets, (0 : ℝ) ∈ s) ∧
      (∀ s ∈ K.facets, s.card = affineDim (Set.Icc (0 : ℝ) 1) + 1) := by
  have hQ : IsPolytope (Set.Icc (0 : ℝ) 1) := by
    refine ⟨{0, 1}, ?_⟩
    rw [Finset.coe_insert, Finset.coe_singleton, convexHull_pair,
      segment_eq_Icc (zero_le_one' ℝ)]
  have hQne : (Set.Icc (0 : ℝ) 1).Nonempty := ⟨0, le_rfl, zero_le_one⟩
  have hv0 : (0 : ℝ) ∈ (Set.Icc (0 : ℝ) 1).extremePoints ℝ := by
    refine ⟨⟨le_rfl, zero_le_one⟩, fun x hx y hy hmem ↦ ?_⟩
    obtain ⟨a, b, ha, hb, heq⟩ := mem_openSegment_iff_div.mp hmem
    have hsum : 0 < a + b := by linarith
    have hx0 : 0 ≤ x := hx.1
    have hy0 : 0 ≤ y := hy.1
    have hmul : a * x + b * y = 0 := by
      have := congrArg (· * (a + b)) heq
      dsimp only [smul_eq_mul] at this
      field_simp at this; linarith
    have hax : a * x = 0 := by nlinarith
    rcases mul_eq_zero.mp hax with h | h
    · linarith
    · exact h
  obtain ⟨K, hT, hfac, -⟩ := hQ.exists_isPolytopeTriangulation_face_vertex_avoiding
    (isFace_self (Set.Icc (0 : ℝ) 1)) hQne hv0 ⟨le_rfl, zero_le_one⟩
  exact ⟨K, hT, hfac, fun s hs ↦ hT.card_eq_affineDim_add_one_of_mem_facets hQ hQne hs⟩

end Witness

end GeometricPulling

end Convex
