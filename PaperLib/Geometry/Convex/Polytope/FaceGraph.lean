/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PolyhedralBanach.FacePoly
public import PaperLib.Geometry.Convex.Polytope.SimplicialDuality

import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import TauCeti.Analysis.Convex.Exposed
import TauCeti.Analysis.Convex.Extreme
import TauCeti.Analysis.Convex.Intrinsic

/-!
# Polytope Face Spans, 1-Skeleton, and Facet-Ridge Graph Connectivity

Geometric face-span uniqueness, 1-skeleton connectedness (Balinski objective-descent walk),
vertex-avoiding coatomicity, the ridge-in-two-facets theorem, and connectedness of the facet-ridge
graph for convex polytopes in finite-dimensional real normed and inner product spaces, built on
`Convex.IsPolytope`, `Convex.IsFace`, `Convex.IsKFace`, `Convex.IsFacet`, and
`InnerProductSpace.oneSidedPolar`, under standard Lean axioms.

## Main declarations

- **Face spans and subspace $k$-face uniqueness**:
  `Convex.IsPolytope.affineSpan_inter_eq_of_isFace`,
  `Convex.IsPolytope.coe_affineSpan_ne_of_isFace_ne`,
  `Convex.IsPolytope.subsingleton_kFaces_subset_of_affineDim_le`,
  `Convex.IsPolytope.subsingleton_kFaces_subset_of_affineDim_lt`,
  `Convex.IsPolytope.inter_eq_of_isFacet_of_isRidge`.
- **1-skeleton connectedness**:
  `Convex.VertexEdgeAdj`, `Convex.vertexEdgeAdj_def`, `Convex.vertexEdgeAdj_iff`,
  `Convex.VertexEdgeAdj.symm`, `Convex.IsPolytope.connected_vertexEdgeGraph`.
- **Ridge-in-two-facets and facet-ridge graph connectedness**:
  `Convex.FacetRidgeAdj`, `Convex.facetRidgeAdj_def`, `Convex.facetRidgeAdj_iff`,
  `Convex.FacetRidgeAdj.symm`, `Convex.IsPolytope.exists_isFacet_superset_notMem`,
  `Convex.IsPolytope.ncard_facets_superset_eq_two_of_isRidge`,
  `Convex.IsPolytope.exists_pair_facets_of_isRidge`,
  `Convex.IsPolytope.connected_facetRidgeGraph`.
-/

public section

open Set Filter Topology
open scoped Pointwise RealInnerProductSpace

namespace Convex

/-! ### 1. Face affine spans and subspace k-face uniqueness -/

section FaceAffineSpan

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- For any nonempty face `F` of a convex polytope `P`, intersecting `affineSpan ℝ F` with `P`
recovers `F`. -/
theorem IsPolytope.affineSpan_inter_eq_of_isFace {P F : Set E} (hP : IsPolytope P)
    (hF : IsFace P F) (hFne : F.Nonempty) :
    (affineSpan ℝ F : Set E) ∩ P = F := by
  refine Subset.antisymm (fun y ⟨hyA, hyP⟩ ↦ ?_)
    (fun x hx ↦ ⟨subset_affineSpan ℝ F hx, hF.subset hx⟩)
  obtain ⟨x₀, hx₀int⟩ := hFne.intrinsicInterior (hF.convex hP.convex)
  have hx₀F : x₀ ∈ F := intrinsicInterior_subset hx₀int
  obtain ⟨p, hp_int, hp_coe⟩ := mem_intrinsicInterior.mp hx₀int
  let φ : ℝ → affineSpan ℝ F := fun t ↦ ⟨x₀ + t • (x₀ - y), by
    rw [add_comm, ← vadd_eq_add]
    exact AffineSubspace.vadd_mem_of_mem_direction
      (Submodule.smul_mem _ t (hp_coe ▸ AffineSubspace.vsub_mem_direction p.2 hyA))
      (hp_coe ▸ p.2)⟩
  have hφ_cont : Continuous φ :=
    (continuous_const.add (continuous_id.smul continuous_const)).subtype_mk _
  have hφ0 : φ 0 = p := Subtype.ext (by simp [φ, hp_coe])
  have htend : Tendsto φ (𝓝[>] (0 : ℝ)) (𝓝 p) :=
    hφ0 ▸ (hφ_cont.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  obtain ⟨ε, hε_pos, hε_mem⟩ := (Filter.Eventually.and (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))
    (htend.eventually (mem_interior_iff_mem_nhds.mp hp_int))).exists
  have hε : (0 : ℝ) < ε := hε_pos
  have hzF : x₀ + ε • (x₀ - y) ∈ F := hε_mem
  have h1e : 0 < 1 + ε := by linarith
  exact hF.isExtreme.right_mem_of_mem_openSegment (hF.subset hzF) hyP hx₀F
    ⟨(1 + ε)⁻¹, ε * (1 + ε)⁻¹, inv_pos.mpr h1e, mul_pos hε (inv_pos.mpr h1e), by field_simp, by
      simp only [smul_add, smul_sub, smul_smul]
      rw [← add_sub_assoc, ← add_smul, show (1 + ε)⁻¹ + (1 + ε)⁻¹ * ε = 1 by field_simp,
        one_smul, mul_comm (1 + ε)⁻¹ ε, sub_add_cancel]⟩

/-- Distinct nonempty faces of a convex polytope have distinct affine spans as subsets of `E`. -/
theorem IsPolytope.coe_affineSpan_ne_of_isFace_ne {P F₁ F₂ : Set E} (hP : IsPolytope P)
    (hF₁ : IsFace P F₁) (hF₁ne : F₁.Nonempty) (hF₂ : IsFace P F₂) (hF₂ne : F₂.Nonempty)
    (hne : F₁ ≠ F₂) :
    (affineSpan ℝ F₁ : Set E) ≠ (affineSpan ℝ F₂ : Set E) := fun heq ↦
  hne <| by
    rw [← hP.affineSpan_inter_eq_of_isFace hF₁ hF₁ne,
      ← hP.affineSpan_inter_eq_of_isFace hF₂ hF₂ne, heq]

/-- An affine subspace `W` whose intersection with `P` has affine dimension at most `k` can
contain at most one `k`-face of `P`. -/
theorem IsPolytope.subsingleton_kFaces_subset_of_affineDim_le {P : Set E} (hP : IsPolytope P)
    {W : AffineSubspace ℝ E} {k : ℕ}
    (hdim : ((W : Set E) ∩ P).Nonempty → affineDim ((W : Set E) ∩ P) ≤ k) :
    {F : Set E | IsKFace P k F ∧ F ⊆ (W : Set E) ∩ P}.Subsingleton := by
  rintro F₁ ⟨hF₁, hsub₁⟩ F₂ ⟨hF₂, hsub₂⟩
  by_contra hne
  have hWP_ne : ((W : Set E) ∩ P).Nonempty := hF₁.2.1.mono hsub₁
  have hnot_sub : ¬ F₂ ⊆ (affineSpan ℝ F₁ : Set E) := fun hF₂A ↦ by
    have hF₂F₁ : F₂ ⊆ F₁ := fun y hy ↦ by
      rw [← hP.affineSpan_inter_eq_of_isFace hF₁.1 hF₁.2.1]
      exact ⟨hF₂A hy, hF₂.1.subset hy⟩
    have hlt := affineDim_lt_of_isFace_ne (hF₁.1.convex hP.convex)
      (hF₂.1.mono hF₁.1.subset hF₂F₁) hF₂.2.1 (Ne.symm hne)
    rw [hF₁.2.2, hF₂.2.2] at hlt
    exact Nat.lt_irrefl _ hlt
  obtain ⟨y, hyF₂, hy_notA⟩ := Set.not_subset.mp hnot_sub
  obtain ⟨x₀, hx₀F₁⟩ := hF₁.2.1
  have hvs_le : vectorSpan ℝ F₁ ≤ vectorSpan ℝ ((W : Set E) ∩ P) := vectorSpan_mono ℝ hsub₁
  have hvs_ne : vectorSpan ℝ F₁ ≠ vectorSpan ℝ ((W : Set E) ∩ P) := fun heq ↦ hy_notA <| by
    have hmem : y -ᵥ x₀ ∈ (affineSpan ℝ F₁).direction := by
      rw [direction_affineSpan, heq]
      exact vsub_mem_vectorSpan ℝ (hsub₂ hyF₂) (hsub₁ hx₀F₁)
    simpa [vsub_vadd] using
      AffineSubspace.vadd_mem_of_mem_direction hmem (subset_affineSpan ℝ F₁ hx₀F₁)
  have hfin_lt : affineDim F₁ < affineDim ((W : Set E) ∩ P) :=
    Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne hvs_le hvs_ne)
  have hk := hdim hWP_ne
  rw [hF₁.2.2] at hfin_lt
  omega

/-- An affine subspace `W` whose intersection with `P` has affine dimension strictly less than `l`
can contain at most one `(l - 1)`-face of `P`. -/
theorem IsPolytope.subsingleton_kFaces_subset_of_affineDim_lt {P : Set E} (hP : IsPolytope P)
    {W : AffineSubspace ℝ E} {l : ℕ}
    (hdim : ((W : Set E) ∩ P).Nonempty → affineDim ((W : Set E) ∩ P) < l) :
    {F : Set E | IsKFace P (l - 1) F ∧ F ⊆ (W : Set E) ∩ P}.Subsingleton := by
  cases l with
  | zero =>
    rintro F₁ ⟨hF₁, hsub₁⟩
    exact False.elim (Nat.not_lt_zero _ (hdim (hF₁.2.1.mono hsub₁)))
  | succ m =>
    exact hP.subsingleton_kFaces_subset_of_affineDim_le fun hne ↦ Nat.le_of_lt_succ (hdim hne)

/-- Any two distinct facets `F₁ ≠ F₂` of a convex polytope `P` containing a ridge `R`
(`IsKFace P (affineDim P - 2) R`) intersect in `R`. -/
theorem IsPolytope.inter_eq_of_isFacet_of_isRidge {P R F₁ F₂ : Set E} (hP : IsPolytope P)
    (hR : IsKFace P (affineDim P - 2) R) (hF₁ : IsFacet P F₁) (hF₂ : IsFacet P F₂)
    (hne : F₁ ≠ F₂) (hR₁ : R ⊆ F₁) (hR₂ : R ⊆ F₂) :
    F₁ ∩ F₂ = R := by
  have hsub : R ⊆ F₁ ∩ F₂ := subset_inter hR₁ hR₂
  have hinter_face : IsFace P (F₁ ∩ F₂) := hF₁.1.inter hF₂.1
  have hinter_ne : (F₁ ∩ F₂).Nonempty := hR.2.1.mono hsub
  have hinter_ne_F₁ : F₁ ∩ F₂ ≠ F₁ := fun heq ↦ by
    have hF₁F₂ : F₁ ⊆ F₂ := inter_eq_left.mp heq
    have hlt := affineDim_lt_of_isFace_ne (hF₂.1.convex hP.convex)
      (hF₁.1.mono hF₂.1.subset hF₁F₂) hF₁.2.1 hne
    have hd1 := hF₁.2.2.2; have hd2 := hF₂.2.2.2
    omega
  have hdim_inter_lt : affineDim (F₁ ∩ F₂) < affineDim F₁ :=
    affineDim_lt_of_isFace_ne (hF₁.1.convex hP.convex)
      (hinter_face.mono hF₁.1.subset inter_subset_left) hinter_ne hinter_ne_F₁
  by_contra hR_ne
  have hdim_R_lt : affineDim R < affineDim (F₁ ∩ F₂) :=
    affineDim_lt_of_isFace_ne (hinter_face.convex hP.convex)
      (hR.1.mono hinter_face.subset hsub) hR.2.1 (Ne.symm hR_ne)
  have hd1 := hF₁.2.2.2; have hdR := hR.2.2
  omega

end FaceAffineSpan

/-! ### 2. 1-skeleton connectedness, ridge-in-two-facets, and facet-ridge connectedness -/

section OneSkeleton

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Two distinct vertices of `P` are adjacent in the 1-skeleton of `P` if `segment ℝ u v` is an
edge (`1`-face) of `P`. -/
def VertexEdgeAdj (P : Set E) (u v : E) : Prop :=
  u ∈ P.extremePoints ℝ ∧ v ∈ P.extremePoints ℝ ∧ u ≠ v ∧ IsEdge P (segment ℝ u v)

/-- Definitional unfolding of `Convex.VertexEdgeAdj`. -/
theorem vertexEdgeAdj_def (P : Set E) (u v : E) :
    VertexEdgeAdj P u v =
      (u ∈ P.extremePoints ℝ ∧ v ∈ P.extremePoints ℝ ∧ u ≠ v ∧ IsEdge P (segment ℝ u v)) := by
  rfl

@[simp, grind =]
theorem vertexEdgeAdj_iff {P : Set E} {u v : E} :
    VertexEdgeAdj P u v ↔
      u ∈ P.extremePoints ℝ ∧ v ∈ P.extremePoints ℝ ∧ u ≠ v ∧ IsEdge P (segment ℝ u v) := by
  rfl

/-- Symmetry of 1-skeleton adjacency. -/
theorem VertexEdgeAdj.symm {P : Set E} {u v : E} (h : VertexEdgeAdj P u v) :
    VertexEdgeAdj P v u :=
  ⟨h.2.1, h.1, h.2.2.1.symm, segment_symm ℝ u v ▸ h.2.2.2⟩

private lemma affineDim_segment_of_ne {u v : E} (huv : u ≠ v) :
    affineDim (segment ℝ u v) = 1 := by
  have hconv : segment ℝ u v = convexHull ℝ ({u, v} : Set E) := by simp [convexHull_pair]
  rw [affineDim_def, hconv, ← direction_affineSpan, affineSpan_convexHull, direction_affineSpan]
  have hvs : vectorSpan ℝ ({u, v} : Set E) = Submodule.span ℝ {v - u} := by
    simpa [vsub_eq_sub] using vectorSpan_pair_rev ℝ u v
  rw [hvs, finrank_span_singleton (sub_ne_zero.mpr huv.symm)]

private lemma mem_segment_of_ray_mem_of_extremePoint {Q : Set E} {v u x : E}
    (hvQ : v ∈ Q) (hu : u ∈ Q.extremePoints ℝ) (huv : v ≠ u) (hxQ : x ∈ Q) {r : ℝ} (hr : 0 ≤ r)
    (hx : x = v + r • (u - v)) : x ∈ segment ℝ v u := by
  have hr_le : r ≤ 1 := by
    by_contra hgt; push Not at hgt
    have hr_pos : 0 < r := lt_trans zero_lt_one hgt
    exact huv (hu.2 hvQ hxQ ⟨1 - r⁻¹, r⁻¹, sub_pos.mpr (inv_lt_one_of_one_lt₀ hgt),
      inv_pos.mpr hr_pos, sub_add_cancel 1 r⁻¹, by
        rw [hx, smul_add, smul_smul, inv_mul_cancel₀ hr_pos.ne', one_smul]; module⟩)
  rw [segment_eq_image]
  exact ⟨r, ⟨hr, hr_le⟩, by rw [hx]; module⟩

variable [FiniteDimensional ℝ E]

private lemma exists_vertexEdgeAdj_lt_of_ne {Q : Set E} (hQ : IsPolytope Q)
    {v₀ v : E} (hv₀ : v₀ ∈ Q.extremePoints ℝ) (hv : v ∈ Q.extremePoints ℝ) (hne : v ≠ v₀)
    (ℓ : StrongDual ℝ E) (hℓ : ℓ v₀ < ℓ v) :
    ∃ u : E, VertexEdgeAdj Q v u ∧ ℓ u < ℓ v := by
  classical
  have hv_face : IsFace Q {v} :=
    (hQ.isFace_iff_isExtreme (convex_singleton v)).mpr (isExtreme_singleton.mpr hv)
  obtain ⟨φ, hφ_eq⟩ := hv_face (singleton_nonempty v)
  have hφ_lt : ∀ x ∈ Q, x ≠ v → φ x < φ v := fun x hxQ hxv ↦ by
    have hle : φ x ≤ φ v := by
      have hv_mem : v ∈ {y ∈ Q | ∀ z ∈ Q, φ z ≤ φ y} := hφ_eq ▸ mem_singleton v
      exact hv_mem.2 x hxQ
    refine lt_of_le_of_ne hle fun heq ↦ hxv ?_
    have hx_mem : x ∈ {y ∈ Q | ∀ z ∈ Q, φ z ≤ φ y} := ⟨hxQ, fun z hzQ ↦ by
      have hv_mem : v ∈ {y ∈ Q | ∀ z ∈ Q, φ z ≤ φ y} := hφ_eq ▸ mem_singleton v
      exact heq ▸ hv_mem.2 z hzQ⟩
    exact mem_singleton_iff.mp (hφ_eq.symm ▸ hx_mem)
  let V : Finset E := hQ.extremePoints_finite.toFinset
  have hVcoe : (V : Set E) = Q.extremePoints ℝ := hQ.extremePoints_finite.coe_toFinset
  let W : Finset E := V.erase v
  have hv₀W : v₀ ∈ W :=
    Finset.mem_erase.mpr ⟨hne.symm, hQ.extremePoints_finite.mem_toFinset.mpr hv₀⟩
  obtain ⟨w_max, hw_maxW, hw_max_ge⟩ := W.exists_max_image (fun w ↦ φ w) ⟨v₀, hv₀W⟩
  have hw_max_lt : φ w_max < φ v :=
    hφ_lt w_max (hQ.extremePoints_finite.mem_toFinset.mp (Finset.mem_of_mem_erase hw_maxW)).1
      (Finset.ne_of_mem_erase hw_maxW)
  let c : ℝ := (φ w_max + φ v) / 2
  have hc_lt : c < φ v := by dsimp [c]; linarith
  have hW_lt_c : ∀ u ∈ W, φ u < c := fun u huW ↦ by have := hw_max_ge u huW; dsimp [c]; linarith
  let t_fn : E → ℝ := fun u ↦ (φ v - c) / (φ v - φ u)
  let p_fn : E → E := fun u ↦ (1 - t_fn u) • v + t_fn u • u
  have ht_Ioo : ∀ u ∈ W, t_fn u ∈ Ioo (0 : ℝ) 1 := fun u huW ↦ by
    have := hW_lt_c u huW
    exact ⟨div_pos (by linarith) (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩
  let S : Set E := {x ∈ Q | φ x = c}
  have hp_mem_S : ∀ u ∈ W, p_fn u ∈ S := fun u huW ↦ by
    have ht := ht_Ioo u huW
    have huQ : u ∈ Q := (hQ.extremePoints_finite.mem_toFinset.mp (Finset.mem_of_mem_erase huW)).1
    refine ⟨hQ.convex hv.1 huQ (sub_nonneg.mpr ht.2.le) ht.1.le (sub_add_cancel 1 _), ?_⟩
    have hden : φ v - φ u ≠ 0 := by linarith [hW_lt_c u huW]
    simp only [p_fn, t_fn, map_add, map_smul, smul_eq_mul]; field_simp; ring
  let P_W : Finset E := W.image p_fn
  have hproj_mem : ∀ x ∈ Q, x ≠ v →
      v + ((φ v - c) / (φ v - φ x)) • (x - v) ∈ convexHull ℝ (P_W : Set E) := by
    intro x hxQ hxv
    obtain ⟨α, hα_nn, hα_sum, hα_eq⟩ := Finset.mem_convexHull'.mp
      (by rwa [hVcoe, ← hQ.convexHull_extremePoints] : x ∈ convexHull ℝ (V : Set E))
    have hdx_pos : 0 < φ v - φ x := sub_pos.mpr (hφ_lt x hxQ hxv)
    have hdx_sum : φ v - φ x = ∑ u ∈ W, α u * (φ v - φ u) := by
      have hφx : φ x = ∑ u ∈ V, α u * φ u := by rw [← hα_eq, map_sum]; simp [smul_eq_mul]
      have hφv : φ v = ∑ u ∈ V, α u * φ v := by rw [← Finset.sum_mul, hα_sum, one_mul]
      nth_rw 1 [hφv]; rw [hφx, ← Finset.sum_sub_distrib,
        Finset.sum_congr rfl fun u _ ↦ (mul_sub (α u) (φ v) (φ u)).symm]
      exact (Finset.sum_subset (Finset.erase_subset v V) fun u huV huW ↦ by
        rw [by_contra fun hne' ↦ huW (Finset.mem_erase.mpr ⟨hne', huV⟩)]; simp).symm
    let β : E → ℝ := fun u ↦ α u * (φ v - φ u) / (φ v - φ x)
    have hβ_nn : ∀ u ∈ W, 0 ≤ β u := fun u huW ↦ div_nonneg
      (mul_nonneg (hα_nn u (Finset.mem_of_mem_erase huW)) (sub_nonneg.mpr (hφ_lt u
        (hQ.extremePoints_finite.mem_toFinset.mp (Finset.mem_of_mem_erase huW)).1
        (Finset.ne_of_mem_erase huW)).le)) hdx_pos.le
    have hβ_sum : ∑ u ∈ W, β u = 1 := by
      simp only [β, ← Finset.sum_div]; rw [← hdx_sum, div_self hdx_pos.ne']
    have hcomb : ∑ u ∈ W, β u • p_fn u = v + ((φ v - c) / (φ v - φ x)) • (x - v) := by
      have hxv_sum : x - v = ∑ u ∈ W, α u • (u - v) := by
        have hv_sum : v = ∑ u ∈ V, α u • v := by rw [← Finset.sum_smul, hα_sum, one_smul]
        rw [← hα_eq]; nth_rw 1 [hv_sum]; rw [← Finset.sum_sub_distrib,
          Finset.sum_congr rfl fun u _ ↦ (smul_sub (α u) u v).symm]
        exact (Finset.sum_subset (Finset.erase_subset v V) fun u huV huW ↦ by
          rw [by_contra fun hne' ↦ huW (Finset.mem_erase.mpr ⟨hne', huV⟩)]; simp).symm
      have hp_term : ∀ u ∈ W, β u • p_fn u =
          β u • v + (((φ v - c) / (φ v - φ x)) * α u) • (u - v) := fun u huW ↦ by
        have hden : φ v - φ u ≠ 0 := by linarith [hW_lt_c u huW]
        have hmul : β u * t_fn u = ((φ v - c) / (φ v - φ x)) * α u := by
          dsimp [β, t_fn]; field_simp
        calc β u • ((1 - t_fn u) • v + t_fn u • u)
            = β u • v + (β u * t_fn u) • (u - v) := by module
          _ = β u • v + (((φ v - c) / (φ v - φ x)) * α u) • (u - v) := by rw [hmul]
      rw [Finset.sum_congr rfl hp_term, Finset.sum_add_distrib, ← Finset.sum_smul, hβ_sum,
        one_smul, hxv_sum, Finset.smul_sum]
      congr 1; exact Finset.sum_congr rfl fun u _ ↦ mul_smul _ (α u) (u - v)
    rw [← hcomb]
    exact (convex_convexHull ℝ (P_W : Set E)).sum_mem hβ_nn hβ_sum fun u huW ↦
      subset_convexHull ℝ (P_W : Set E) (Finset.mem_coe.mpr (Finset.mem_image_of_mem p_fn huW))
  have hS_eq : S = convexHull ℝ (P_W : Set E) := by
    refine Subset.antisymm (fun x ⟨hxQ, hφx⟩ ↦ ?_) (convexHull_min ?_ ?_)
    · have hm := hproj_mem x hxQ (fun h ↦ hc_lt.ne (h ▸ hφx).symm)
      rwa [hφx, div_self (sub_ne_zero.mpr hc_lt.ne'), one_smul, add_sub_cancel] at hm
    · rintro _ hx; obtain ⟨u, huW, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
      exact hp_mem_S u huW
    · exact fun x hx y hy a b ha hb hab ↦ ⟨hQ.convex hx.1 hy.1 ha hb hab, by
        simp only [map_add, map_smul, smul_eq_mul, hx.2, hy.2, ← add_mul, hab, one_mul]⟩
  have hS_poly : IsPolytope S := ⟨P_W, hS_eq.symm⟩
  have hℓ_pv₀ : ℓ (p_fn v₀) < ℓ v := by
    have ht0 := ht_Ioo v₀ hv₀W
    simp only [p_fn, map_add, map_smul, smul_eq_mul]; nlinarith [ht0.1, ht0.2]
  obtain ⟨q, hq_ext, hℓq⟩ : ∃ q ∈ S.extremePoints ℝ, ℓ q < ℓ v := by
    by_contra hall; push Not at hall
    have hsub : S ⊆ {z : E | ℓ v ≤ ℓ z} := hS_poly.convexHull_extremePoints ▸
      convexHull_min hall ((convex_Ici (ℓ v)).linear_preimage ℓ.toLinearMap)
    exact not_le_of_gt hℓ_pv₀ (hsub (hp_mem_S v₀ hv₀W))
  obtain ⟨u, huW, rfl⟩ := Finset.mem_image.mp
    (Finset.mem_coe.mp (extremePoints_convexHull_subset (hS_eq ▸ hq_ext)))
  have hu_ext : u ∈ Q.extremePoints ℝ :=
    hQ.extremePoints_finite.mem_toFinset.mp (Finset.mem_of_mem_erase huW)
  have huv : v ≠ u := (Finset.ne_of_mem_erase huW).symm
  have hℓu : ℓ u < ℓ v := by
    have ht := ht_Ioo u huW
    simp only [p_fn, map_add, map_smul, smul_eq_mul] at hℓq; nlinarith [ht.1, ht.2]
  refine ⟨u, ⟨hv, hu_ext, huv, ?_⟩, hℓu⟩
  refine ⟨(hQ.isFace_iff_isExtreme (convex_segment v u)).mpr
    ⟨hQ.convex.segment_subset hv.1 hu_ext.1,
      fun x hxQ y hyQ z hz ⟨a, b, ha, hb, hab, hmix⟩ ↦ ?_⟩,
    ⟨v, left_mem_segment ℝ v u⟩, affineDim_segment_of_ne huv⟩
  by_cases hzv : z = v
  · subst hzv; exact (hv.2 hxQ hyQ ⟨a, b, ha, hb, hab, hmix⟩) ▸ left_mem_segment ℝ z u
  obtain ⟨s, ⟨hs0, _⟩, hzs⟩ := segment_eq_image ℝ v u ▸ hz
  have hs_pos : 0 < s := lt_of_le_of_ne hs0 fun h0 ↦ hzv (by simp [← hzs, ← h0])
  have hzs' : z = v + s • (u - v) := by rw [← hzs]; module
  by_cases hxv : x = v
  · exact hxv ▸ left_mem_segment ℝ v u
  by_cases hyv : y = v
  · have hx_ray : x = v + (s / a) • (u - v) := by
      have ha_eq : a • (x - v) = s • (u - v) := by
        calc a • (x - v) = (a • x + b • y) - (a + b) • v := by rw [hyv]; module
          _ = s • (u - v) := by rw [hmix, hab, one_smul, hzs']; abel
      calc x = v + a⁻¹ • (a • (x - v)) := by rw [inv_smul_smul₀ ha.ne']; abel
        _ = v + (s / a) • (u - v) := by rw [ha_eq, smul_smul, div_eq_inv_mul]
    exact mem_segment_of_ray_mem_of_extremePoint hv.1 hu_ext huv hxQ
      (div_nonneg hs_pos.le ha.le) hx_ray
  have hdx : 0 < φ v - φ x := sub_pos.mpr (hφ_lt x hxQ hxv)
  have hdy : 0 < φ v - φ y := sub_pos.mpr (hφ_lt y hyQ hyv)
  have hvc : 0 < φ v - c := sub_pos.mpr hc_lt
  let xS : E := v + ((φ v - c) / (φ v - φ x)) • (x - v)
  let yS : E := v + ((φ v - c) / (φ v - φ y)) • (y - v)
  have hdz_eq : a * (φ v - φ x) + b * (φ v - φ y) = s * (φ v - φ u) := by
    have h1 : φ z = a * φ x + b * φ y := by rw [← hmix, map_add, map_smul, map_smul]; rfl
    have h2 : φ z = φ v + s * (φ u - φ v) := by rw [hzs', map_add, map_smul, map_sub]; rfl
    have h3 : (a + b) * φ v = φ v := by rw [hab, one_mul]
    linarith
  have hdz : 0 < s * (φ v - φ u) := by rw [← hdz_eq]; positivity
  let wa : ℝ := a * (φ v - φ x) / (s * (φ v - φ u))
  let wb : ℝ := b * (φ v - φ y) / (s * (φ v - φ u))
  have hw_sum : wa + wb = 1 := by dsimp [wa, wb]; rw [← add_div, hdz_eq, div_self hdz.ne']
  have hpu_comb : wa • xS + wb • yS = p_fn u := by
    have hx_sub : (φ v - φ x) • (xS - v) = (φ v - c) • (x - v) := by
      dsimp [xS]; rw [add_sub_cancel_left, smul_smul, mul_div_cancel₀ _ hdx.ne']
    have hy_sub : (φ v - φ y) • (yS - v) = (φ v - c) • (y - v) := by
      dsimp [yS]; rw [add_sub_cancel_left, smul_smul, mul_div_cancel₀ _ hdy.ne']
    have hcomb_sub : (s * (φ v - φ u)) • (wa • (xS - v) + wb • (yS - v)) =
        (φ v - c) • (s • (u - v)) := by
      have hwa_mul : (s * (φ v - φ u)) * wa = a * (φ v - φ x) := mul_div_cancel₀ _ hdz.ne'
      have hwb_mul : (s * (φ v - φ u)) * wb = b * (φ v - φ y) := mul_div_cancel₀ _ hdz.ne'
      calc (s * (φ v - φ u)) • (wa • (xS - v) + wb • (yS - v))
          = a • ((φ v - φ x) • (xS - v)) + b • ((φ v - φ y) • (yS - v)) := by
              rw [smul_add, smul_smul, smul_smul, hwa_mul, hwb_mul, mul_smul, mul_smul]
        _ = (φ v - c) • (a • (x - v) + b • (y - v)) := by
              rw [hx_sub, hy_sub, smul_add, smul_comm a, smul_comm b]
        _ = (φ v - c) • (s • (u - v)) := by
              congr 1; calc a • (x - v) + b • (y - v) = (a • x + b • y) - (a + b) • v := by module
                _ = s • (u - v) := by rw [hmix, hab, one_smul, hzs']; abel
    have hsub_eq : wa • (xS - v) + wb • (yS - v) = t_fn u • (u - v) := by
      have hdu : φ v - φ u ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hdz; exact hdz.false
      have h := congrArg ((s * (φ v - φ u))⁻¹ • ·) hcomb_sub
      simp only [inv_smul_smul₀ hdz.ne', smul_smul] at h
      rw [h]; congr 1; dsimp [t_fn]; field_simp
    calc wa • xS + wb • yS = (wa + wb) • v + (wa • (xS - v) + wb • (yS - v)) := by module
      _ = p_fn u := by rw [hw_sum, one_smul, hsub_eq]; dsimp [p_fn]; module
  have hxS_eq : xS = p_fn u := hq_ext.2 (hS_eq.symm ▸ hproj_mem x hxQ hxv)
    (hS_eq.symm ▸ hproj_mem y hyQ hyv) ⟨wa, wb, div_pos (mul_pos ha hdx) hdz,
      div_pos (mul_pos hb hdy) hdz, hw_sum, hpu_comb⟩
  have htu_pos : 0 < t_fn u := (ht_Ioo u huW).1
  have hx_ray : x = v + (((φ v - φ x) / (φ v - c)) * t_fn u) • (u - v) := by
    have h1 : ((φ v - c) / (φ v - φ x)) • (x - v) = t_fn u • (u - v) := by
      calc ((φ v - c) / (φ v - φ x)) • (x - v) = xS - v := by dsimp [xS]; abel
        _ = t_fn u • (u - v) := by rw [hxS_eq]; dsimp [p_fn]; module
    have h2 := congrArg (((φ v - φ x) / (φ v - c)) • ·) h1
    have hmul1 : ((φ v - φ x) / (φ v - c)) * ((φ v - c) / (φ v - φ x)) = 1 := by
      field_simp [hvc.ne', hdx.ne']
    rw [smul_smul, hmul1, one_smul, smul_smul] at h2; rw [← h2]; abel
  exact mem_segment_of_ray_mem_of_extremePoint hv.1 hu_ext huv hxQ (by positivity) hx_ray

/-- **1-skeleton connectedness (Balinski objective-descent walk)**: any two vertices of a convex
polytope `P` in a finite-dimensional real normed space are connected by a path of edges of `P`. -/
theorem IsPolytope.connected_vertexEdgeGraph {P : Set E} (hP : IsPolytope P)
    {u v : E} (hu : u ∈ P.extremePoints ℝ) (hv : v ∈ P.extremePoints ℝ) :
    Relation.ReflTransGen (VertexEdgeAdj P) u v := by
  have hv_f : IsFace P {v} :=
    (hP.isFace_iff_isExtreme (convex_singleton v)).mpr (isExtreme_singleton.mpr hv)
  obtain ⟨φ, hφ_eq⟩ := hv_f (singleton_nonempty v)
  let ℓ : StrongDual ℝ E := -φ
  have hℓ_gt : ∀ w ∈ P.extremePoints ℝ, w ≠ v → ℓ v < ℓ w := fun w hw hwv ↦ by
    have hv_mem : v ∈ {y ∈ P | ∀ z ∈ P, φ z ≤ φ y} := hφ_eq ▸ mem_singleton v
    have hne_φ : φ w ≠ φ v := fun heq ↦ hwv <| mem_singleton_iff.mp
      (hφ_eq.symm ▸ (⟨hw.1, fun z hz ↦ heq ▸ hv_mem.2 z hz⟩ : w ∈ {y ∈ P | ∀ z ∈ P, φ z ≤ φ y}))
    exact neg_lt_neg (lt_of_le_of_ne (hv_mem.2 w hw.1) hne_φ)
  suffices hwalk : ∀ n : ℕ, ∀ w ∈ P.extremePoints ℝ,
      {z ∈ P.extremePoints ℝ | ℓ z < ℓ w}.ncard = n →
      Relation.ReflTransGen (VertexEdgeAdj P) w v from hwalk _ u hu rfl
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro w hw hcard
    by_cases hwv : w = v
    · exact hwv ▸ Relation.ReflTransGen.refl
    obtain ⟨w', hadj, hℓw'⟩ := exists_vertexEdgeAdj_lt_of_ne hP hv hw hwv ℓ (hℓ_gt w hw hwv)
    have hssub : {z ∈ P.extremePoints ℝ | ℓ z < ℓ w'} ⊂ {z ∈ P.extremePoints ℝ | ℓ z < ℓ w} :=
      ⟨fun z ⟨hz, hlt⟩ ↦ ⟨hz, lt_trans hlt hℓw'⟩,
        fun hsub ↦ (lt_irrefl (ℓ w')) (hsub ⟨hadj.2.1, hℓw'⟩).2⟩
    exact Relation.ReflTransGen.head hadj (ih _ (hcard ▸ Set.ncard_lt_ncard hssub
      (hP.extremePoints_finite.subset fun _ h ↦ h.1)) w' hadj.2.1 rfl)

end OneSkeleton

section RidgeAndFacetGraph

/-- Two distinct facets `F₁, F₂` of `P` are adjacent in the **facet-ridge graph** of `P` if their
intersection `F₁ ∩ F₂` is a ridge (`(affineDim P - 2)`-face) of `P`. -/
def FacetRidgeAdj {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    (P F₁ F₂ : Set E) : Prop :=
  IsFacet P F₁ ∧ IsFacet P F₂ ∧ F₁ ≠ F₂ ∧ IsKFace P (affineDim P - 2) (F₁ ∩ F₂)

/-- Definitional unfolding of `Convex.FacetRidgeAdj`. -/
theorem facetRidgeAdj_def {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    (P F₁ F₂ : Set E) :
    FacetRidgeAdj P F₁ F₂ =
      (IsFacet P F₁ ∧ IsFacet P F₂ ∧ F₁ ≠ F₂ ∧ IsKFace P (affineDim P - 2) (F₁ ∩ F₂)) := by
  rfl

@[simp, grind =]
theorem facetRidgeAdj_iff {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    {P F₁ F₂ : Set E} :
    FacetRidgeAdj P F₁ F₂ ↔
      IsFacet P F₁ ∧ IsFacet P F₂ ∧ F₁ ≠ F₂ ∧ IsKFace P (affineDim P - 2) (F₁ ∩ F₂) := by
  rfl

/-- Symmetry of facet-ridge adjacency. -/
theorem FacetRidgeAdj.symm {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    {P F₁ F₂ : Set E} (h : FacetRidgeAdj P F₁ F₂) : FacetRidgeAdj P F₂ F₁ :=
  ⟨h.2.1, h.1, h.2.2.1.symm, inter_comm F₁ F₂ ▸ h.2.2.2⟩

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private lemma ncard_extremePoints_le_two_of_affineDim_le_one {P : Set E}
    (hP : IsPolytope P) (hdim : affineDim P ≤ 1) : (P.extremePoints ℝ).ncard ≤ 2 := by
  classical
  by_contra hgt; push Not at hgt; have hfin := hP.extremePoints_finite
  obtain ⟨s, hs_sub, hs_card⟩ := Finset.exists_subset_card_eq
    (show 3 ≤ hfin.toFinset.card by rwa [Set.ncard_eq_toFinset_card _ hfin] at hgt)
  obtain ⟨v₁, v₂, v₃, h12, h13, h23, hs_eq⟩ := Finset.card_eq_three.mp hs_card
  have hmem {x : E} (hx : x ∈ ({v₁, v₂, v₃} : Finset E)) : x ∈ P.extremePoints ℝ :=
    hfin.mem_toFinset.mp (hs_sub (hs_eq ▸ hx))
  have hv₁ := hmem (Finset.mem_insert_self v₁ {v₂, v₃})
  have hv₂ := hmem (Finset.mem_insert_of_mem (Finset.mem_insert_self v₂ {v₃}))
  have hv₃ :=
    hmem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self v₃)))
  have hsub1 : v₂ - v₁ ∈ vectorSpan ℝ P := vsub_mem_vectorSpan ℝ hv₂.1 hv₁.1
  have hne1 : v₂ - v₁ ≠ 0 := sub_ne_zero.mpr h12.symm
  have hspan : Submodule.span ℝ {v₂ - v₁} = vectorSpan ℝ P :=
    Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr (singleton_subset_iff.mpr hsub1))
      (by
        have hpos : 0 < affineDim P :=
          Module.finrank_pos_iff.mpr ⟨⟨⟨v₂ - v₁, hsub1⟩, 0, Subtype.coe_ne_coe.mp hne1⟩⟩
        rw [finrank_span_singleton hne1]; rw [affineDim_def] at hdim hpos; omega)
  obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp
    (hspan.symm ▸ vsub_mem_vectorSpan ℝ hv₃.1 hv₁.1)
  have hw_eq : v₃ = v₁ + t • (v₂ - v₁) := eq_add_of_sub_eq' ht.symm
  have ht0 : t ≠ 0 := fun h0 ↦ h13.symm (by rw [hw_eq, h0, zero_smul, add_zero])
  have ht1 : t ≠ 1 := fun h1 ↦ h23.symm (by rw [hw_eq, h1, one_smul, add_sub_cancel])
  rcases lt_or_gt_of_ne ht0 with ht_neg | ht_pos
  · have h1mt : 0 < 1 - t := by linarith
    exact h13 (hv₁.2 hv₃.1 hv₂.1 ⟨(1 - t)⁻¹, (-t) * (1 - t)⁻¹, inv_pos.mpr h1mt,
      mul_pos (neg_pos.mpr ht_neg) (inv_pos.mpr h1mt), by field_simp; ring, by
        rw [hw_eq]; calc (1 - t)⁻¹ • (v₁ + t • (v₂ - v₁)) + ((-t) * (1 - t)⁻¹) • v₂
            = ((1 - t)⁻¹ * (1 - t)) • v₁ + ((1 - t)⁻¹ * t + (-t) * (1 - t)⁻¹) • v₂ := by module
          _ = v₁ := by rw [inv_mul_cancel₀ h1mt.ne',
              show (1 - t)⁻¹ * t + (-t) * (1 - t)⁻¹ = 0 by ring]; simp⟩).symm
  · rcases lt_or_gt_of_ne ht1 with ht_lt1 | ht_gt1
    · exact h13 (hv₃.2 hv₁.1 hv₂.1
        ⟨1 - t, t, sub_pos.mpr ht_lt1, ht_pos, sub_add_cancel 1 t, by rw [hw_eq]; module⟩)
    · exact h12 (hv₂.2 hv₁.1 hv₃.1 ⟨1 - t⁻¹, t⁻¹, sub_pos.mpr (inv_lt_one_of_one_lt₀ ht_gt1),
        inv_pos.mpr ht_pos, sub_add_cancel 1 t⁻¹, by
          rw [hw_eq, smul_add, smul_smul, smul_sub, inv_mul_cancel₀ ht_pos.ne']; module⟩)

private lemma exists_origin_interior_model {P : Set E} (hP : IsPolytope P) (hPne : P.Nonempty) :
    ∃ (f : vectorSpan ℝ P → E) (g : E → vectorSpan ℝ P) (P₀ : Set (vectorSpan ℝ P)),
      IsPolytope P₀ ∧ (0 : vectorSpan ℝ P) ∈ interior P₀ ∧
      (∀ v, g (f v) = v) ∧ (∀ y ∈ P, f (g y) = y) ∧ f '' P₀ = P ∧ g '' P = P₀ ∧
      (∀ S ⊆ P, IsFace P S ↔ IsFace P₀ (g '' S)) ∧
      (∀ S₀ ⊆ P₀, IsFace P₀ S₀ ↔ IsFace P (f '' S₀)) ∧
      (∀ S₀ : Set (vectorSpan ℝ P), affineDim (f '' S₀) = affineDim S₀) := by
  classical
  let V : Submodule ℝ E := vectorSpan ℝ P
  obtain ⟨x₀, hx₀int⟩ := hPne.intrinsicInterior hP.convex
  have hx₀P : x₀ ∈ P := intrinsicInterior_subset hx₀int
  let f : V → E := fun v ↦ (v : E) + x₀
  let proj : E →L[ℝ] V :=
    V.starProjection.codRestrict V (V.starProjection_apply_mem)
  let g : E → V := fun y ↦ proj (y - x₀)
  have hproj_self : ∀ v : V, proj (v : E) = v := fun v ↦
    Subtype.ext (V.starProjection_eq_self_iff.mpr v.2)
  have hgf : ∀ v : V, g (f v) = v := fun v ↦ by
    dsimp [f, g]; rw [add_sub_cancel_right]; exact hproj_self v
  have hcoe_g : ∀ y ∈ P, (g y : E) = y - x₀ := fun y hyP ↦ by
    have hyv : y - x₀ ∈ V := vsub_mem_vectorSpan ℝ hyP hx₀P
    exact congrArg Subtype.val (hproj_self ⟨y - x₀, hyv⟩)
  have hfg : ∀ y ∈ P, f (g y) = y := fun y hyP ↦ by dsimp [f]; rw [hcoe_g y hyP, sub_add_cancel]
  let P₀ : Set V := g '' P
  have hfP₀ : f '' P₀ = P := Subset.antisymm
    (by rintro _ ⟨_, ⟨y, hyP, rfl⟩, rfl⟩; rw [hfg y hyP]; exact hyP)
    (fun y hyP ↦ ⟨g y, mem_image_of_mem g hyP, hfg y hyP⟩)
  have hP₀_poly : IsPolytope P₀ := by
    obtain ⟨S, hSP⟩ := hP
    let g_aff : E →ᵃ[ℝ] V := proj.toLinearMap.toAffineMap.comp
      (AffineEquiv.vaddConst ℝ (-x₀)).toAffineMap
    have hg_eq : (g_aff : E → V) = g := funext fun y ↦ by
      simp [g_aff, g, sub_eq_add_neg]
    exact ⟨S.image g_aff, by
      rw [Finset.coe_image, ← AffineMap.image_convexHull, hg_eq, hSP]⟩
  have h0_int : (0 : V) ∈ interior P₀ := by
    obtain ⟨p, hp_int, hp_coe⟩ := mem_intrinsicInterior.mp hx₀int
    let ψ : V → affineSpan ℝ P := fun v ↦ ⟨f v, by
      change (v : E) +ᵥ x₀ ∈ affineSpan ℝ P
      exact AffineSubspace.vadd_mem_of_mem_direction
        (direction_affineSpan ℝ P ▸ v.2) (hp_coe ▸ p.2)⟩
    have hψ_cont : Continuous ψ := (continuous_subtype_val.add continuous_const).subtype_mk _
    have hψ0 : ψ 0 = p := Subtype.ext (by simp [ψ, f, hp_coe])
    refine mem_interior.mpr ⟨ψ ⁻¹' interior ((↑) ⁻¹' P), fun v hv ↦ ?_,
      isOpen_interior.preimage hψ_cont, by simp [hψ0, hp_int]⟩
    have hvP : f v ∈ P := (interior_subset hv : ψ v ∈ (↑) ⁻¹' P)
    exact hgf v ▸ mem_image_of_mem g hvP
  have hface_g : ∀ S ⊆ P, IsFace P S ↔ IsFace P₀ (g '' S) := by
    intro S hSP
    have hfgS : f '' (g '' S) = S := Subset.antisymm
      (by rintro _ ⟨_, ⟨y, hyS, rfl⟩, rfl⟩; rw [hfg y (hSP hyS)]; exact hyS)
      (fun y hyS ↦ ⟨g y, mem_image_of_mem g hyS, hfg y (hSP hyS)⟩)
    refine ⟨fun hS hne ↦ ?_, fun hS₀ hne ↦ ?_⟩
    · obtain ⟨_, ⟨s₀, hs₀S, rfl⟩⟩ := hne
      obtain ⟨l, hl⟩ := hS ⟨s₀, hs₀S⟩
      refine ⟨l.comp V.subtypeL, ?_⟩
      ext v; simp only [mem_ofPred_eq, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply]
      refine ⟨?_, ?_⟩
      · rintro ⟨s, hsS, rfl⟩
        refine ⟨mem_image_of_mem g (hSP hsS), fun w ⟨z, hzP, hw⟩ ↦ ?_⟩
        rw [← hw, hcoe_g z hzP, hcoe_g s (hSP hsS), map_sub, map_sub]
        linarith [(hl ▸ hsS).2 z hzP]
      · rintro ⟨⟨y, hyP, hy⟩, hmax⟩
        refine ⟨y, ?_, hy⟩
        rw [hl]; refine ⟨hyP, fun z hzP ↦ ?_⟩
        have hm := hmax (g z) (mem_image_of_mem g hzP)
        rw [← hy, hcoe_g z hzP, hcoe_g y hyP, map_sub, map_sub] at hm; linarith
    · obtain ⟨l₀, hl₀⟩ := hS₀ (hne.image g)
      refine ⟨l₀.comp proj, ?_⟩
      ext y; simp only [mem_ofPred_eq, ContinuousLinearMap.comp_apply]
      have hlin : ∀ z : E, l₀ (g z) = l₀ (proj z) - l₀ (proj x₀) :=
        fun z ↦ by dsimp [g]; rw [map_sub, map_sub]
      refine ⟨fun hyS ↦ ⟨hSP hyS, fun z hzP ↦ ?_⟩, fun ⟨hyP, hmax⟩ ↦ ?_⟩
      · have hm := (hl₀ ▸ mem_image_of_mem g hyS).2 (g z) (mem_image_of_mem g hzP)
        linarith [hlin z, hlin y]
      · have hgy : g y ∈ g '' S := by
          rw [hl₀]; refine ⟨mem_image_of_mem g hyP, fun w ⟨z, hzP, hw⟩ ↦ ?_⟩
          rw [← hw]; linarith [hmax z hzP, hlin z, hlin y]
        rw [← hfgS]; exact hfg y hyP ▸ mem_image_of_mem f hgy
  have hface_f : ∀ S₀ ⊆ P₀, IsFace P₀ S₀ ↔ IsFace P (f '' S₀) := fun S₀ hS₀P₀ ↦ by
    have hfS₀ : f '' S₀ ⊆ P := hfP₀ ▸ image_mono hS₀P₀
    have hgfS₀ : g '' (f '' S₀) = S₀ := by
      ext v
      refine ⟨?_, fun hv ↦ ⟨f v, ⟨v, hv, rfl⟩, hgf v⟩⟩
      rintro ⟨y, ⟨w, hw, hfw⟩, hgv⟩
      have hvw : w = v := by rw [← hgv, ← hfw, hgf w]
      exact hvw ▸ hw
    rw [hface_g (f '' S₀) hfS₀, hgfS₀]
  have hdim_f : ∀ S₀ : Set V, affineDim (f '' S₀) = affineDim S₀ := fun S₀ ↦ by
    let f_aff : V →ᵃ[ℝ] E := (AffineEquiv.vaddConst ℝ x₀).toAffineMap.comp V.subtype.toAffineMap
    have hf_eq : (f_aff : V → E) = f := funext fun v ↦ by simp [f_aff, f, add_comm]
    rw [affineDim_def, affineDim_def, ← hf_eq,
      show vectorSpan ℝ (f_aff '' S₀) = (vectorSpan ℝ S₀).map V.subtype by
        simpa [f_aff] using (f_aff.map_vectorSpan (s := S₀)).symm,
      Submodule.finrank_map_subtype_eq V (vectorSpan ℝ S₀)]
  exact ⟨f, g, P₀, hP₀_poly, h0_int, hgf, hfg, hfP₀, rfl, hface_g, hface_f, hdim_f⟩

private lemma exists_isFacet_superset_notMem_zero_int [Nontrivial E] {P M : Set E}
    (hP : IsPolytope P) (h0 : (0 : E) ∈ interior P) (hM : IsFace P M) (_hMne : M.Nonempty)
    {v : E} (hvP : v ∈ P) (hvM : v ∉ M) :
    ∃ F : Set E, IsFacet P F ∧ M ⊆ F ∧ v ∉ F := by
  let Q := InnerProductSpace.oneSidedPolar P
  obtain ⟨hQ, h0Q, hQP⟩ := isPolytope_oneSidedPolar_of_zero_mem_interior hP h0
  let E' := dualFace Q M
  have hE' : IsFace Q E' := isFace_dualFace_of_isPolytope hP hM
  have hME' : dualFace P E' = M := dualFace_dualFace_of_zero_mem_interior hP h0 hM
  have hv_not : ¬ ∀ y ∈ E', ⟪v, y⟫ = 1 := fun hall ↦ hvM (hME' ▸ ⟨hvP, fun y hy ↦ by
    rw [real_inner_comm]; exact hall y hy⟩)
  push Not at hv_not; obtain ⟨y₀, hy₀E', hvy₀_ne⟩ := hv_not
  have hvy₀_lt : ⟪v, y₀⟫ < 1 :=
    lt_of_le_of_ne (InnerProductSpace.mem_oneSidedPolar.mp hy₀E'.1 v hvP) hvy₀_ne
  obtain ⟨w, hw_extE', hvw_ne⟩ : ∃ w ∈ E'.extremePoints ℝ, ⟪v, w⟫ ≠ 1 := by
    by_contra hall; push Not at hall
    have hsub : E' ⊆ {z : E | 1 ≤ ⟪v, z⟫} := (hQ.of_isFace hE').convexHull_extremePoints ▸
      convexHull_min (fun w hw ↦ (hall w hw).ge)
        ((convex_Ici 1).linear_preimage (innerSL ℝ v).toLinearMap)
    exact not_le_of_gt hvy₀_lt (hsub hy₀E')
  have hwQ : w ∈ Q.extremePoints ℝ := (hE'.extremePoints_eq ▸ hw_extE').1
  have hwE' : w ∈ E' := (hE'.extremePoints_eq ▸ hw_extE').2
  refine ⟨dualFace P {w}, hQP ▸ isFacet_dualFace_singleton_of_mem_extremePoints hQ h0Q hwQ,
    hME' ▸ dualFace_antitone P (singleton_subset_iff.mpr hwE'), fun hvF ↦ ?_⟩
  exact hvw_ne (by rw [real_inner_comm]; exact hvF.2 w (mem_singleton w))

/-- **Vertex-avoiding coatomicity of polytope faces**: every nonempty proper face `M` of a convex
polytope `P` omitting a point `v ∈ P` is contained in a facet `F` of `P` still omitting `v`. -/
theorem IsPolytope.exists_isFacet_superset_notMem {P M : Set E} (hP : IsPolytope P)
    (hM : IsFace P M) (hMne : M.Nonempty) {v : E} (hvP : v ∈ P) (hvM : v ∉ M) :
    ∃ F : Set E, IsFacet P F ∧ M ⊆ F ∧ v ∉ F := by
  obtain ⟨f, g, P₀, hP₀, h0, hgf, hfg, hfP₀, hgP, hface_g, hface_f, hdim_f⟩ :=
    exists_origin_interior_model hP (hMne.mono hM.subset)
  obtain ⟨m₀, hm₀M⟩ := hMne
  have hg_ne : g v ≠ g m₀ := fun heq ↦ hvM <| by
    have := congrArg f heq; rw [hfg v hvP, hfg m₀ (hM.subset hm₀M)] at this; exact this ▸ hm₀M
  have : Nontrivial (vectorSpan ℝ P) := ⟨⟨g v, g m₀, hg_ne⟩⟩
  have hgv_not : g v ∉ g '' M := fun ⟨m, hmM, hgm⟩ ↦ hvM <| by
    have := congrArg f hgm; rw [hfg m (hM.subset hmM), hfg v hvP] at this; exact this ▸ hmM
  have hgvP₀ : g v ∈ P₀ := hgP ▸ mem_image_of_mem g hvP
  have hdimP₀ : affineDim P₀ = affineDim P :=
    (hdim_f P₀).symm.trans (congrArg affineDim hfP₀)
  obtain ⟨F₀, hF₀, hMF₀, hgvF₀⟩ := exists_isFacet_superset_notMem_zero_int hP₀ h0
    ((hface_g M hM.subset).mp hM) ⟨g m₀, m₀, hm₀M, rfl⟩ hgvP₀ hgv_not
  refine ⟨f '' F₀, ⟨(hface_f F₀ hF₀.1.subset).mp hF₀.1, hF₀.2.1.image f, fun heq ↦ hF₀.2.2.1 ?_,
    by rw [hdim_f F₀, ← hdimP₀, hF₀.2.2.2]⟩, ?_, fun hvF ↦ ?_⟩
  · have := congrArg (Set.image g) heq
    simpa [Set.image_image, hgf, ← hfP₀] using this
  · intro x hxM; rw [← hfg x (hM.subset hxM)]; exact mem_image_of_mem f (hMF₀ ⟨x, hxM, rfl⟩)
  · obtain ⟨w, hwF₀, hfw⟩ := hvF
    have hgw : g v = w := by rw [← hfw, hgf w]
    exact hgvF₀ (hgw ▸ hwF₀)

private lemma ncard_facets_superset_eq_two_zero_int {P R : Set E}
    (hP : IsPolytope P) (h0 : (0 : E) ∈ interior P) (hdim : 2 ≤ affineDim P)
    (hR : IsKFace P (affineDim P - 2) R) :
    {F : Set E | IsFacet P F ∧ R ⊆ F}.ncard = 2 := by
  have : Nontrivial E := Module.finrank_pos_iff.mp
    (lt_of_lt_of_le (by omega : 0 < affineDim P) (Submodule.finrank_le (vectorSpan ℝ P)))
  let Q := InnerProductSpace.oneSidedPolar P
  obtain ⟨hQ, h0Q, hQP⟩ := isPolytope_oneSidedPolar_of_zero_mem_interior hP h0
  let E' := dualFace Q R
  have hE' : IsFace Q E' := isFace_dualFace_of_isPolytope hP hR.1
  have hRE' : dualFace P E' = R := dualFace_dualFace_of_zero_mem_interior hP h0 hR.1
  have hbij : {F : Set E | IsFacet P F ∧ R ⊆ F} =
      (fun w : E ↦ dualFace P {w}) '' (E'.extremePoints ℝ) := by
    ext F; simp only [mem_ofPred_eq, mem_image]
    refine ⟨fun ⟨hF, hRF⟩ ↦ ?_, fun ⟨w, hwE', hwF⟩ ↦ ?_⟩
    · obtain ⟨w, hwQ, hw_eq⟩ := exists_mem_extremePoints_dualFace_eq_singleton_of_isFacet hP h0 hF
      have hw_in : w ∈ E' := dualFace_antitone Q hRF (hw_eq ▸ mem_singleton w)
      have hinv := dualFace_dualFace_of_zero_mem_interior hP h0 hF.1
      exact ⟨w, hE'.extremePoints_eq ▸ ⟨hwQ, hw_in⟩, by rw [← hinv, hw_eq]⟩
    · subst hwF
      have hwQ : w ∈ Q.extremePoints ℝ := (hE'.extremePoints_eq ▸ hwE').1
      have hw_in : w ∈ E' := (hE'.extremePoints_eq ▸ hwE').2
      exact ⟨hQP ▸ isFacet_dualFace_singleton_of_mem_extremePoints hQ h0Q hwQ,
        hRE' ▸ dualFace_antitone P (singleton_subset_iff.mpr hw_in)⟩
  have hinj : Set.InjOn (fun w : E ↦ dualFace P {w}) (E'.extremePoints ℝ) := by
    intro w₁ hw₁ w₂ hw₂ heq
    have h1 := dualFace_dualFace_of_zero_mem_interior hQ h0Q
      ((hQ.isFace_iff_isExtreme (convex_singleton w₁)).mpr
        (isExtreme_singleton.mpr (hE'.extremePoints_eq ▸ hw₁).1))
    have h2 := dualFace_dualFace_of_zero_mem_interior hQ h0Q
      ((hQ.isFace_iff_isExtreme (convex_singleton w₂)).mpr
        (isExtreme_singleton.mpr (hE'.extremePoints_eq ▸ hw₂).1))
    rw [hQP] at h1 h2
    have heq' := congrArg (dualFace Q) heq; rw [h1, h2] at heq'
    exact singleton_eq_singleton_iff.mp heq'
  obtain ⟨F₁, hF₁, hRF₁⟩ := exists_isFacet_superset hP hR.1 hR.2.1
    (by rintro rfl; have := hR.2.2; omega)
  have hnot_F₁R : ¬ F₁ ⊆ R := fun hsub ↦ by
    have := affineDim_mono hsub; have := hF₁.2.2.2; have := hR.2.2; omega
  obtain ⟨v, hvF₁, hvR⟩ := Set.not_subset.mp hnot_F₁R
  obtain ⟨F₂, hF₂, hRF₂, hvF₂⟩ := hP.exists_isFacet_superset_notMem hR.1 hR.2.1
    (hF₁.1.subset hvF₁) hvR
  have h12 : F₁ ≠ F₂ := fun h ↦ hvF₂ (h ▸ hvF₁)
  have hge2 : 2 ≤ {F : Set E | IsFacet P F ∧ R ⊆ F}.ncard := by
    have hpair : ({F₁, F₂} : Set (Set E)) ⊆ {F : Set E | IsFacet P F ∧ R ⊆ F} := by
      rintro F (rfl | rfl); exacts [⟨hF₁, hRF₁⟩, ⟨hF₂, hRF₂⟩]
    have hfin : {F : Set E | IsFacet P F ∧ R ⊆ F}.Finite := hP.finite_facets.subset fun _ h ↦ h.1
    calc 2 = ({F₁, F₂} : Set (Set E)).ncard := (Set.ncard_pair h12).symm
      _ ≤ {F : Set E | IsFacet P F ∧ R ⊆ F}.ncard := Set.ncard_le_ncard hpair hfin
  have hdimE' : affineDim E' ≤ 1 := by
    by_contra hgt; push Not at hgt
    have hE'ne : (E'.extremePoints ℝ).Nonempty := by
      by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
      rw [hbij, hemp, image_empty, Set.ncard_empty] at hge2; omega
    obtain ⟨u₁, hu₁⟩ := hE'ne
    have hu₁_k : IsKFace E' 0 {u₁} :=
      ⟨((hQ.of_isFace hE').isFace_iff_isExtreme (convex_singleton u₁)).mpr
        (isExtreme_singleton.mpr hu₁), singleton_nonempty u₁, affineDim_singleton u₁⟩
    obtain ⟨G₁, hu₁G₁, hG₁⟩ := exists_isKFace_succ_of_isKFace (hQ.of_isFace hE') hu₁_k (by omega)
    have hG₁Q : IsFace Q G₁ := hE'.trans hQ hG₁.1
    let H₁ := dualFace P {u₁}; let H₂ := dualFace P G₁
    have hH₁_fac : IsFacet P H₁ := by
      have h :=
        isFacet_dualFace_singleton_of_mem_extremePoints hQ h0Q (hE'.extremePoints_eq ▸ hu₁).1
      rwa [hQP] at h
    have hH₂_face : IsFace P H₂ := by
      have h := isFace_dualFace_of_isPolytope hQ hG₁Q
      rwa [hQP] at h
    have hRH₂ : R ⊆ H₂ := hRE' ▸ dualFace_antitone P hG₁.1.subset
    have hH₂H₁ : H₂ ⊆ H₁ := dualFace_antitone P hu₁G₁
    have hRH₂_ne : R ≠ H₂ := fun heq ↦ by
      have h := congrArg (dualFace Q) heq
      have hd2 := dualFace_dualFace_of_zero_mem_interior hQ h0Q hG₁Q; rw [hQP] at hd2
      have hdR : dualFace Q R = E' := rfl
      rw [hdR, hd2] at h
      have := hG₁.2.2; rw [← h] at this; omega
    have hH₂H₁_ne : H₂ ≠ H₁ := fun heq ↦ by
      have h := congrArg (dualFace Q) heq
      have hd1 := dualFace_dualFace_of_zero_mem_interior hQ h0Q
        ((hQ.isFace_iff_isExtreme (convex_singleton u₁)).mpr
          (isExtreme_singleton.mpr (hE'.extremePoints_eq ▸ hu₁).1))
      have hd2 := dualFace_dualFace_of_zero_mem_interior hQ h0Q hG₁Q
      rw [hQP] at hd1 hd2; rw [hd2, hd1] at h
      have := hG₁.2.2; rw [h, affineDim_singleton] at this; omega
    have hlt1 := affineDim_lt_of_isFace_ne (hH₂_face.convex hP.convex)
      (hR.1.mono hH₂_face.subset hRH₂) hR.2.1 hRH₂_ne
    have hlt2 := affineDim_lt_of_isFace_ne (hH₁_fac.1.convex hP.convex)
      (hH₂_face.mono hH₁_fac.1.subset hH₂H₁) (hR.2.1.mono hRH₂) hH₂H₁_ne
    have := hH₁_fac.2.2.2; have := hR.2.2; omega
  have hle2 : {F : Set E | IsFacet P F ∧ R ⊆ F}.ncard ≤ 2 := by
    rw [hbij, hinj.ncard_image]
    exact ncard_extremePoints_le_two_of_affineDim_le_one (hQ.of_isFace hE') hdimE'
  omega

/-- **Ridge-in-two-facets theorem**: in any convex polytope `P` with `2 ≤ affineDim P`, every
ridge `R` (`IsKFace P (affineDim P - 2) R`) is contained in `2` facets of `P`. -/
theorem IsPolytope.ncard_facets_superset_eq_two_of_isRidge {P R : Set E} (hP : IsPolytope P)
    (hdim : 2 ≤ affineDim P) (hR : IsKFace P (affineDim P - 2) R) :
    {F : Set E | IsFacet P F ∧ R ⊆ F}.ncard = 2 := by
  obtain ⟨f, g, P₀, hP₀, h0, hgf, hfg, hfP₀, _, hface_g, hface_f, hdim_f⟩ :=
    exists_origin_interior_model hP (hR.2.1.mono hR.1.subset)
  have hdimP₀ : affineDim P₀ = affineDim P :=
    (hdim_f P₀).symm.trans (congrArg affineDim hfP₀)
  have hfgR : f '' (g '' R) = R := Subset.antisymm
    (by rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩; rw [hfg y (hR.1.subset hy)]; exact hy)
    (fun y hy ↦ ⟨g y, mem_image_of_mem g hy, hfg y (hR.1.subset hy)⟩)
  have hR₀ : IsKFace P₀ (affineDim P₀ - 2) (g '' R) :=
    ⟨(hface_g R hR.1.subset).mp hR.1, hR.2.1.image g,
      by rw [← hdim_f (g '' R), hfgR, hdimP₀, hR.2.2]⟩
  have hbij : {F : Set E | IsFacet P F ∧ R ⊆ F} =
      (Set.image f) '' {F₀ : Set (vectorSpan ℝ P) | IsFacet P₀ F₀ ∧ g '' R ⊆ F₀} := by
    ext F; simp only [mem_ofPred_eq, mem_image]
    refine ⟨fun ⟨hF, hRF⟩ ↦ ⟨g '' F, ⟨⟨(hface_g F hF.1.subset).mp hF.1, hF.2.1.image g,
        fun heq ↦ hF.2.2.1 ?_, ?_⟩, image_mono hRF⟩, ?_⟩,
      fun ⟨F₀, ⟨hF₀, hR₀F₀⟩, hF⟩ ↦ ?_⟩
    · calc F = f '' (g '' F) := Subset.antisymm
              (fun y hy ↦ ⟨g y, ⟨y, hy, rfl⟩, hfg y (hF.1.subset hy)⟩)
              (by rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩; rw [hfg y (hF.1.subset hy)]; exact hy)
        _ = P := by rw [heq, hfP₀]
    · have hfgF : f '' (g '' F) = F := Subset.antisymm
        (by rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩; rw [hfg y (hF.1.subset hy)]; exact hy)
        (fun y hy ↦ ⟨g y, ⟨y, hy, rfl⟩, hfg y (hF.1.subset hy)⟩)
      rw [← hdim_f (g '' F), hfgF, hdimP₀, hF.2.2.2]
    · exact Subset.antisymm
        (by rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩; rw [hfg y (hF.1.subset hy)]; exact hy)
        (fun y hy ↦ ⟨g y, ⟨y, hy, rfl⟩, hfg y (hF.1.subset hy)⟩)
    · subst hF
      refine ⟨⟨(hface_f F₀ hF₀.1.subset).mp hF₀.1, hF₀.2.1.image f, fun heq ↦ hF₀.2.2.1 ?_,
        by rw [hdim_f, ← hdimP₀, hF₀.2.2.2]⟩, by rw [← hfgR]; exact image_mono hR₀F₀⟩
      have := congrArg (Set.image g) heq; simpa [Set.image_image, hgf, ← hfP₀] using this
  have hinj_f : Function.Injective f := fun u v huv ↦ by simpa [hgf] using congrArg g huv
  rw [hbij, Set.ncard_image_of_injective _ (Set.image_injective.mpr hinj_f)]
  exact ncard_facets_superset_eq_two_zero_int hP₀ h0 (hdimP₀ ▸ hdim) hR₀

/-- Explicit pair form of `IsPolytope.ncard_facets_superset_eq_two_of_isRidge`: every ridge `R`
of a polytope `P` (`2 ≤ affineDim P`) is the intersection `F₁ ∩ F₂` of the two distinct facets
`F₁, F₂` containing `R`, and their affine spans are distinct. -/
theorem IsPolytope.exists_pair_facets_of_isRidge {P R : Set E} (hP : IsPolytope P)
    (hdim : 2 ≤ affineDim P) (hR : IsKFace P (affineDim P - 2) R) :
    ∃ F₁ F₂ : Set E, IsFacet P F₁ ∧ IsFacet P F₂ ∧ F₁ ≠ F₂ ∧
      {F : Set E | IsFacet P F ∧ R ⊆ F} = {F₁, F₂} ∧ F₁ ∩ F₂ = R ∧
      (affineSpan ℝ F₁ : Set E) ≠ (affineSpan ℝ F₂ : Set E) := by
  obtain ⟨F₁, F₂, h12, heq⟩ :=
    Set.ncard_eq_two.mp (hP.ncard_facets_superset_eq_two_of_isRidge hdim hR)
  have hmem₁ : F₁ ∈ {F : Set E | IsFacet P F ∧ R ⊆ F} := heq ▸ mem_insert F₁ {F₂}
  have hmem₂ : F₂ ∈ {F : Set E | IsFacet P F ∧ R ⊆ F} :=
    heq ▸ mem_insert_of_mem F₁ (mem_singleton F₂)
  exact ⟨F₁, F₂, hmem₁.1, hmem₂.1, h12, heq,
    hP.inter_eq_of_isFacet_of_isRidge hR hmem₁.1 hmem₂.1 h12 hmem₁.2 hmem₂.2,
    hP.coe_affineSpan_ne_of_isFace_ne hmem₁.1.1 hmem₁.1.2.1 hmem₂.1.1 hmem₂.1.2.1 h12⟩

private lemma connected_facetRidgeGraph_zero_int {P F₁ F₂ : Set E}
    (hP : IsPolytope P) (h0 : (0 : E) ∈ interior P) (hdim : 2 ≤ affineDim P)
    (hF₁ : IsFacet P F₁) (hF₂ : IsFacet P F₂) :
    Relation.ReflTransGen (FacetRidgeAdj P) F₁ F₂ := by
  have : Nontrivial E := Module.finrank_pos_iff.mp
    (lt_of_lt_of_le (by omega : 0 < affineDim P) (Submodule.finrank_le (vectorSpan ℝ P)))
  let Q := InnerProductSpace.oneSidedPolar P
  obtain ⟨hQ, h0Q, hQP⟩ := isPolytope_oneSidedPolar_of_zero_mem_interior hP h0
  obtain ⟨u₁, hu₁, hdu₁⟩ := exists_mem_extremePoints_dualFace_eq_singleton_of_isFacet hP h0 hF₁
  obtain ⟨u₂, hu₂, hdu₂⟩ := exists_mem_extremePoints_dualFace_eq_singleton_of_isFacet hP h0 hF₂
  have hF₁_eq : F₁ = dualFace P {u₁} := by
    have := dualFace_dualFace_of_zero_mem_interior hP h0 hF₁.1; rwa [hdu₁, eq_comm] at this
  have hF₂_eq : F₂ = dualFace P {u₂} := by
    have := dualFace_dualFace_of_zero_mem_interior hP h0 hF₂.1; rwa [hdu₂, eq_comm] at this
  have hstep : ∀ {a b : E}, VertexEdgeAdj Q a b →
      FacetRidgeAdj P (dualFace P {a}) (dualFace P {b}) := by
    intro a b ⟨ha, hb, hab, hedge⟩
    have hHa : IsFacet P (dualFace P {a}) :=
      hQP ▸ isFacet_dualFace_singleton_of_mem_extremePoints hQ h0Q ha
    have hHb : IsFacet P (dualFace P {b}) :=
      hQP ▸ isFacet_dualFace_singleton_of_mem_extremePoints hQ h0Q hb
    have hHab : dualFace P {a} ≠ dualFace P {b} := fun heq ↦ hab <| by
      have h1 := dualFace_dualFace_of_zero_mem_interior hQ h0Q
        ((hQ.isFace_iff_isExtreme (convex_singleton a)).mpr (isExtreme_singleton.mpr ha))
      have h2 := dualFace_dualFace_of_zero_mem_interior hQ h0Q
        ((hQ.isFace_iff_isExtreme (convex_singleton b)).mpr (isExtreme_singleton.mpr hb))
      rw [hQP] at h1 h2
      have h' := congrArg (dualFace Q) heq; rw [h1, h2] at h'
      exact singleton_eq_singleton_iff.mp h'
    have hinter_eq : dualFace P {a} ∩ dualFace P {b} = dualFace P (segment ℝ a b) := by
      ext x; simp only [mem_inter_iff, mem_dualFace_iff, mem_singleton_iff, forall_eq]
      refine ⟨fun ⟨⟨hxP, hxa⟩, _, hxb⟩ ↦ ⟨hxP, fun y hy ↦ ?_⟩,
        fun ⟨hxP, hseg⟩ ↦ ⟨⟨hxP, hseg a (left_mem_segment ℝ a b)⟩,
          hxP, hseg b (right_mem_segment ℝ a b)⟩⟩
      obtain ⟨t, ht, rfl⟩ := segment_eq_image ℝ a b ▸ hy
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, hxa, hxb]
      ring
    have hR_face : IsFace P (dualFace P (segment ℝ a b)) :=
      hQP ▸ isFace_dualFace_of_isPolytope hQ hedge.1
    have hR_ne : (dualFace P (segment ℝ a b)).Nonempty := by
      by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
      have hinv := dualFace_dualFace_of_zero_mem_interior hQ h0Q hedge.1
      rw [hQP] at hinv; change dualFace Q (dualFace P (segment ℝ a b)) = segment ℝ a b at hinv
      rw [hemp, dualFace_empty] at hinv
      have hdimQ : affineDim Q = Module.finrank ℝ E := by
        rw [affineDim_def, ← direction_affineSpan,
          eq_top_iff.mpr ((isOpen_interior.affineSpan_eq_top ⟨0, h0Q⟩).symm.le.trans
            (affineSpan_mono ℝ interior_subset)), AffineSubspace.direction_top, finrank_top]
      have hdimP_le : affineDim P ≤ Module.finrank ℝ E := Submodule.finrank_le _
      have hed := hedge.2.2; rw [← hinv, hdimQ] at hed; omega
    have hR_lt_Ha : dualFace P (segment ℝ a b) ≠ dualFace P {a} := fun heq ↦
      hHab (inter_eq_left.mp (hinter_eq.trans heq) |> fun hsub ↦ by
        have hlt := affineDim_lt_of_isFace_ne (hHb.1.convex hP.convex)
          (hHa.1.mono hHb.1.subset hsub) hHa.2.1 hHab
        have := hHa.2.2.2; have := hHb.2.2.2; omega)
    have hdim_le : affineDim (dualFace P (segment ℝ a b)) ≤ affineDim P - 2 := by
      have hlt := affineDim_lt_of_isFace_ne (hHa.1.convex hP.convex)
        (hR_face.mono hHa.1.subset (hinter_eq ▸ inter_subset_left)) hR_ne hR_lt_Ha
      have := hHa.2.2.2; omega
    have hdim_ge : affineDim P - 2 ≤ affineDim (dualFace P (segment ℝ a b)) := by
      by_contra hlt; push Not at hlt
      obtain ⟨M₁, hRM₁, hM₁⟩ := exists_isKFace_succ_of_isKFace hP ⟨hR_face, hR_ne, rfl⟩ (by omega)
      obtain ⟨M₂, hM₁M₂, hM₂⟩ := exists_isKFace_succ_of_isKFace hP hM₁ (by omega)
      have hM₂_ne_P : M₂ ≠ P := by rintro rfl; have := hM₂.2.2; omega
      let N₁ := dualFace Q M₁; let N₂ := dualFace Q M₂
      have hN₂_ne : N₂.Nonempty := by
        by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
        have hinv := dualFace_dualFace_of_zero_mem_interior hP h0 hM₂.1
        change dualFace P N₂ = M₂ at hinv
        rw [hemp, dualFace_empty] at hinv; exact hM₂_ne_P hinv.symm
      have hseg_eq : dualFace Q (dualFace P (segment ℝ a b)) = segment ℝ a b := by
        have h := dualFace_dualFace_of_zero_mem_interior hQ h0Q hedge.1; rwa [hQP] at h
      have hN₂N₁ : N₂ ⊆ N₁ := dualFace_antitone Q hM₁M₂
      have hN₁seg : N₁ ⊆ segment ℝ a b := hseg_eq ▸ dualFace_antitone Q hRM₁
      have hN₂N₁_ne : N₂ ≠ N₁ := fun heq ↦ by
        have h := congrArg (dualFace P) heq
        change dualFace P (dualFace Q M₂) = dualFace P (dualFace Q M₁) at h
        rw [dualFace_dualFace_of_zero_mem_interior hP h0 hM₂.1,
          dualFace_dualFace_of_zero_mem_interior hP h0 hM₁.1] at h
        have := hM₂.2.2; have := hM₁.2.2; rw [h] at *; omega
      have hN₁seg_ne : N₁ ≠ segment ℝ a b := fun heq ↦ by
        have h := congrArg (dualFace P) heq
        change dualFace P (dualFace Q M₁) = dualFace P (segment ℝ a b) at h
        rw [dualFace_dualFace_of_zero_mem_interior hP h0 hM₁.1] at h
        have hdim_sub : affineDim (dualFace P (segment ℝ a b)) < affineDim M₁ := by
          have := hM₁.2.2; omega
        rw [← h] at hdim_sub; exact Nat.lt_irrefl _ hdim_sub
      have hN₁_face : IsFace Q N₁ := isFace_dualFace_of_isPolytope hP hM₁.1
      have hN₂_face : IsFace Q N₂ := isFace_dualFace_of_isPolytope hP hM₂.1
      have hlt1 := affineDim_lt_of_isFace_ne (hN₁_face.convex hQ.convex)
        (hN₂_face.mono hN₁_face.subset hN₂N₁) hN₂_ne hN₂N₁_ne
      have hlt2 := affineDim_lt_of_isFace_ne (hedge.1.convex hQ.convex)
        (hN₁_face.mono hedge.1.subset hN₁seg) (hN₂_ne.mono hN₂N₁) hN₁seg_ne
      have := hedge.2.2; omega
    exact ⟨hHa, hHb, hHab, hinter_eq ▸ ⟨hR_face, hR_ne, le_antisymm hdim_le hdim_ge⟩⟩
  rw [hF₁_eq, hF₂_eq]
  exact Relation.ReflTransGen.lift (fun a ↦ dualFace P {a}) (fun _ _ ↦ hstep) u₁ u₂
    (hQ.connected_vertexEdgeGraph hu₁ hu₂)

/-- **Connectedness of the facet-ridge graph**: in any convex polytope `P` with `2 ≤ affineDim P`,
any two facets `F₁, F₂` of `P` are connected by a path of ridge-sharing facets. -/
theorem IsPolytope.connected_facetRidgeGraph {P F₁ F₂ : Set E} (hP : IsPolytope P)
    (hdim : 2 ≤ affineDim P) (hF₁ : IsFacet P F₁) (hF₂ : IsFacet P F₂) :
    Relation.ReflTransGen (FacetRidgeAdj P) F₁ F₂ := by
  obtain ⟨f, g, P₀, hP₀, h0, hgf, hfg, hfP₀, _, hface_g, hface_f, hdim_f⟩ :=
    exists_origin_interior_model hP (hF₁.2.1.mono hF₁.1.subset)
  have hdimP₀ : affineDim P₀ = affineDim P :=
    (hdim_f P₀).symm.trans (congrArg affineDim hfP₀)
  have hinj_f : Function.Injective f := fun u v huv ↦ by simpa [hgf] using congrArg g huv
  have hfgS : ∀ S ⊆ P, f '' (g '' S) = S := fun S hSP ↦ Subset.antisymm
    (by rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩; rw [hfg y (hSP hy)]; exact hy)
    (fun y hy ↦ ⟨g y, ⟨y, hy, rfl⟩, hfg y (hSP hy)⟩)
  have hfac_g : ∀ {S}, IsFacet P S → IsFacet P₀ (g '' S) := fun {S} hS ↦
    ⟨(hface_g S hS.1.subset).mp hS.1, hS.2.1.image g, fun heq ↦ hS.2.2.1 <| by
      rw [← hfgS S hS.1.subset, heq, hfP₀],
      by rw [← hdim_f (g '' S), hfgS S hS.1.subset, hdimP₀, hS.2.2.2]⟩
  have hfac_f : ∀ {S₀}, IsFacet P₀ S₀ → IsFacet P (f '' S₀) := fun {S₀} hS₀ ↦
    ⟨(hface_f S₀ hS₀.1.subset).mp hS₀.1, hS₀.2.1.image f, fun heq ↦ hS₀.2.2.1 <| by
      have := congrArg (Set.image g) heq; simpa [Set.image_image, hgf, ← hfP₀] using this,
      by rw [hdim_f, ← hdimP₀, hS₀.2.2.2]⟩
  have hstep_f : ∀ {A₀ B₀}, FacetRidgeAdj P₀ A₀ B₀ → FacetRidgeAdj P (f '' A₀) (f '' B₀) := by
    intro A₀ B₀ ⟨hA₀, hB₀, hne₀, hR₀⟩
    have hinter : f '' A₀ ∩ f '' B₀ = f '' (A₀ ∩ B₀) := (Set.image_inter hinj_f).symm
    refine ⟨hfac_f hA₀, hfac_f hB₀, fun h ↦ hne₀ (Set.image_injective.mpr hinj_f h), ?_⟩
    rw [hinter]
    exact ⟨(hface_f _ hR₀.1.subset).mp hR₀.1, hR₀.2.1.image f,
      by rw [hdim_f, ← hdimP₀, hR₀.2.2]⟩
  rw [← hfgS F₁ hF₁.1.subset, ← hfgS F₂ hF₂.1.subset]
  exact Relation.ReflTransGen.lift (Set.image f) (fun _ _ ↦ hstep_f) (g '' F₁) (g '' F₂)
    (connected_facetRidgeGraph_zero_int hP₀ h0 (hdimP₀ ▸ hdim) (hfac_g hF₁) (hfac_g hF₂))

end RidgeAndFacetGraph

end Convex
