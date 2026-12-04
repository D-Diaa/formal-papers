module

public import PaperLib.Analysis.LipschitzExtension.FacetConnectivity

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Affine.Convex
import TauCeti.Analysis.Convex.Extreme
import TauCeti.Analysis.Convex.SimplicialComplex.Arrangement
import TauCeti.Analysis.Convex.SimplicialComplex.Carrier
import TauCeti.Analysis.Convex.SimplicialComplex.CommonSubdivision
import TauCeti.Analysis.Convex.SimplicialComplex.Map
import TauCeti.Analysis.Convex.SimplicialComplex.Neighborhood
import TauCeti.Analysis.Convex.SimplicialComplex.Rectilinear
import TauCeti.Analysis.Convex.SimplicialComplex.Relative

/-!
# Triangulation Refinements, Cubical Subdivisions, and Cube Thickening

Hyperplane-arrangement triangulation refinements, global cubical locally finite triangulation
refinements, and origin-centered cube thickening in finite-dimensional real inner product spaces,
built on `PaperLib.Analysis.LipschitzExtension.Polytope` and
`PaperLib.Analysis.LipschitzExtension.FacetConnectivity`:

1. **Hyperplane-arrangement barycentric refinement**:
   `exists_finiteTriangulation_refining_boundedPolyhedra` and
   `exists_finiteTriangulation_refining_of_cover`.
2. **Global cubical locally finite triangulation refinement**:
   `exists_locallyFiniteTriangulation_refining_cubical`.
3. **Origin-centered cube thickening**:
   `cubeThickening_spec` for connected compact polyhedral sets, plus a unit-square
   triangulation example on `EuclideanSpace ℝ (Fin 2)`.

## Main declarations

- `EuclideanGeometry.exists_finiteTriangulation_refining_boundedPolyhedra`
- `EuclideanGeometry.exists_finiteTriangulation_refining_of_cover`
- `EuclideanGeometry.exists_locallyFiniteTriangulation_refining_cubical`
- `EuclideanGeometry.cubeThickening_spec`
- `EuclideanGeometry.isPolytope_and_exists_finiteTriangulation_unitSquare`
-/

public section

open Set Finset Filter Topology
open scoped Pointwise InnerProductSpace

namespace EuclideanGeometry

/-! ### Simplicial complex bridge -/

section ComplexBridge

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma isConvexPolyhedron_of_isBoundedPolyhedron {P : Set E}
    (hP : IsBoundedPolyhedron P) : TauCeti.IsConvexPolyhedron P := by
  obtain ⟨_, ℋ, rfl⟩ := hP
  let _ : Fintype ℋ := ℋ.fintypeCoeSort
  let g : ℋ → (E →ᴬ[ℝ] ℝ) := fun h ↦
    (innerSL ℝ h.1.1).toContinuousAffineMap - ContinuousAffineMap.const ℝ E h.1.2
  have hg (h : ℋ) (x : E) : g h x = ⟪h.1.1, x⟫_ℝ - h.1.2 := rfl
  convert TauCeti.isConvexPolyhedron_setOf_forall g using 1
  ext x
  simp only [mem_iInter, mem_ofPred_eq, hg, sub_nonpos, Subtype.forall]

private lemma extremePoints_convexHull_of_affineIndependent {s : Finset E}
    (hs : AffineIndependent ℝ ((↑) : s → E)) :
    (convexHull ℝ (s : Set E)).extremePoints ℝ = (s : Set E) := by
  refine Subset.antisymm extremePoints_convexHull_subset fun x hx ↦ ?_
  rw [← isExtreme_singleton]
  have him : ((↑) : s → E) '' ({⟨x, hx⟩} : Set s) = {x} := by simp
  have hr : Set.range ((↑) : s → E) = (s : Set E) := Subtype.range_coe
  simpa only [hr, him, convexHull_singleton] using hs.isExtreme_convexHull ({⟨x, hx⟩} : Set s)

private lemma eq_of_convexHull_eq_of_affineIndependent {s t : Finset E}
    (hs : AffineIndependent ℝ ((↑) : s → E)) (ht : AffineIndependent ℝ ((↑) : t → E))
    (heq : convexHull ℝ (s : Set E) = convexHull ℝ (t : Set E)) : s = t := by
  rw [← Finset.coe_inj, ← extremePoints_convexHull_of_affineIndependent hs,
    ← extremePoints_convexHull_of_affineIndependent ht, heq]

private lemma isSimplexFace_iff_subset_of_affineIndependent {s : Finset E}
    (hs : AffineIndependent ℝ ((↑) : s → E)) {F : Set E} :
    IsSimplexFace F (convexHull ℝ (s : Set E)) ↔ ∃ t ⊆ s, F = convexHull ℝ (t : Set E) := by
  refine ⟨fun ⟨s', hs', heq, t, hts', hF⟩ ↦ ?_, fun ⟨t, hts, hF⟩ ↦ ⟨s, hs, rfl, t, hts, hF⟩⟩
  have hss' : s' = s := eq_of_convexHull_eq_of_affineIndependent hs' hs heq.symm
  exact ⟨t, hss' ▸ hts', hF⟩

private def complexSimplices (K : Geometry.SimplicialComplex ℝ E) : Set (Set E) :=
  (fun s : Finset E ↦ convexHull ℝ (s : Set E)) '' K.faces

private lemma isTriangulation_complexSimplices (K : Geometry.SimplicialComplex ℝ E)
    (hlf : LocallyFinite fun s : K.faces ↦ convexHull ℝ (s : Set E)) :
    IsTriangulation (complexSimplices K) K.space := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨s, hs, rfl⟩
    exact ⟨s, K.nonempty_of_mem_faces hs, K.indep hs, rfl⟩
  · ext x
    simp only [complexSimplices, mem_iUnion, exists_prop, mem_image,
      Geometry.SimplicialComplex.mem_space_iff]
    exact ⟨fun ⟨_, ⟨s, hs, rfl⟩, hx⟩ ↦ ⟨s, hs, hx⟩, fun ⟨s, hs, hx⟩ ↦ ⟨_, ⟨s, hs, rfl⟩, hx⟩⟩
  · rintro _ ⟨s, hs, rfl⟩ F hFne hface
    obtain ⟨t, hts, rfl⟩ := (isSimplexFace_iff_subset_of_affineIndependent (K.indep hs)).mp hface
    have htne : t.Nonempty := by
      rwa [← Finset.coe_nonempty, ← convexHull_nonempty_iff (𝕜 := ℝ)]
    exact ⟨t, K.down_closed hs hts htne, rfl⟩
  · rintro _ ⟨s₁, hs₁, rfl⟩ _ ⟨s₂, hs₂, rfl⟩ _
    classical
    have hinter := K.convexHull_inter_convexHull hs₁ hs₂
    rw [← Finset.coe_inter] at hinter
    exact ⟨⟨s₁, K.indep hs₁, rfl, s₁ ∩ s₂, Finset.inter_subset_left, hinter⟩,
           ⟨s₂, K.indep hs₂, rfl, s₁ ∩ s₂, Finset.inter_subset_right, hinter⟩⟩
  · intro x
    obtain ⟨U, hU, hfin⟩ := hlf x
    refine ⟨U, hU, ?_⟩
    let φ : {Δ : complexSimplices K // ((Δ : Set E) ∩ U).Nonempty} →
        {s : K.faces // (convexHull ℝ (s.1 : Set E) ∩ U).Nonempty} := fun d ↦ by
      let s := d.1.2.choose
      have hs : s ∈ K.faces ∧ convexHull ℝ (s : Set E) = d.1.1 := d.1.2.choose_spec
      exact ⟨⟨s, hs.1⟩, hs.2.symm ▸ d.2⟩
    have hφ_inj : Function.Injective φ := by
      intro d₁ d₂ h
      have hs₁ := d₁.1.2.choose_spec
      have hs₂ := d₂.1.2.choose_spec
      have heq : d₁.1.2.choose = d₂.1.2.choose := congrArg (fun z ↦ z.1.1) h
      exact Subtype.ext (Subtype.ext (hs₁.2.symm.trans (heq ▸ hs₂.2)))
    have : Finite {s : K.faces // (convexHull ℝ (s.1 : Set E) ∩ U).Nonempty} := hfin.to_subtype
    exact Set.finite_coe_iff.mp (Finite.of_injective φ hφ_inj)

private lemma isFiniteTriangulation_complexSimplices (K : Geometry.SimplicialComplex ℝ E)
    (hfin : K.faces.Finite) :
    IsFiniteTriangulation (complexSimplices K) K.space := by
  let _ : Fintype K.faces := hfin.fintype
  exact ⟨hfin.image _, isTriangulation_complexSimplices K (locallyFinite_of_finite _)⟩

end ComplexBridge

/-! ### Finite triangulation refinement of bounded polyhedra and compact polyhedral sets -/

section RefinementTriangulations

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private lemma exists_enclosing_finite_complex {B : Set E} (hb : Bornology.IsBounded B) :
    ∃ K : Geometry.SimplicialComplex ℝ E, K.faces.Finite ∧ B ⊆ K.space := by
  classical
  obtain ⟨R, hR⟩ := Metric.isBounded_iff_subset_closedBall (c := (0 : E)).mp hb
  let r : ℝ := max R 0 + 1
  have hr_pos : 0 < r := by positivity
  have hB_sub : B ⊆ Metric.closedBall (0 : E) r :=
    hR.trans (Metric.closedBall_subset_closedBall (by linarith [le_max_left R 0]))
  obtain ⟨K₀, hK₀_fin, hK₀_nhds, -⟩ :=
    Geometry.SimplicialComplex.exists_finite_space_mem_nhds_subset
      (Filter.univ_mem : univ ∈ 𝓝 (0 : E))
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.mem_nhds_iff.mp hK₀_nhds
  let c : ℝ := 2 * r / δ
  have hc_pos : 0 < c := div_pos (by positivity) hδ_pos
  let φ : E →ᵃ[ℝ] E := c • AffineMap.id ℝ E
  have hφ_inj : InjOn φ K₀.space := fun x _ y _ hxy ↦
    smul_right_injective E hc_pos.ne' hxy
  have hφ_aff : ∀ s ∈ K₀.faces, ∃ g : E →ᵃ[ℝ] E, EqOn φ g (convexHull ℝ (s : Set E)) :=
    fun _ _ ↦ ⟨φ, fun _ _ ↦ rfl⟩
  refine ⟨K₀.map φ hφ_inj hφ_aff, K₀.finite_faces_map hK₀_fin, fun y hyB ↦ ?_⟩
  rw [Geometry.SimplicialComplex.space_map]
  refine ⟨c⁻¹ • y, hball ?_, ?_⟩
  · rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hc_pos.le)]
    have hy_norm : ‖y‖ ≤ r := by simpa [Metric.mem_closedBall, dist_zero_right] using hB_sub hyB
    have hinv : c⁻¹ = δ / (2 * r) := by dsimp [c]; rw [inv_div]
    rw [hinv, div_mul_eq_mul_div, div_lt_iff₀ (by positivity : 0 < 2 * r)]
    nlinarith
  · change c • (c⁻¹ • y) = y
    exact smul_inv_smul₀ hc_pos.ne' y

private lemma exists_finite_complex_subordinate_to_polyhedra (𝔓 𝔔 : Finset (Set E))
    (h𝔓 : ∀ P ∈ 𝔓, IsBoundedPolyhedron P) (h𝔔 : ∀ Q ∈ 𝔔, IsBoundedPolyhedron Q) :
    ∃ M : Geometry.SimplicialComplex ℝ E, M.faces.Finite ∧
      M.space = (⋃ P ∈ 𝔓, P) ∧
      (∀ s ∈ M.faces, ∃ P ∈ 𝔓, convexHull ℝ (s : Set E) ⊆ P) ∧
      (∀ P ∈ 𝔓,
        P = ⋃ (s ∈ M.faces) (_ : convexHull ℝ (s : Set E) ⊆ P), convexHull ℝ (s : Set E)) ∧
      (∀ s ∈ M.faces, ∀ Q ∈ 𝔔,
        (intrinsicInterior ℝ (convexHull ℝ (s : Set E)) ∩ Q).Nonempty →
          convexHull ℝ (s : Set E) ⊆ Q) := by
  classical
  have hb : Bornology.IsBounded (⋃ P ∈ 𝔓, P) :=
    (𝔓.finite_toSet.isCompact_biUnion fun P hP ↦ (h𝔓 P hP).isCompact).isBounded
  obtain ⟨K, hK_fin, hK_sub⟩ := exists_enclosing_finite_complex hb
  let U : Finset (Set E) := 𝔓 ∪ 𝔔
  let _ : Fintype U := U.fintypeCoeSort
  have hU_poly : ∀ R : U, TauCeti.IsConvexPolyhedron R.1 := fun R ↦ by
    rcases Finset.mem_union.mp R.2 with h | h
    · exact isConvexPolyhedron_of_isBoundedPolyhedron (h𝔓 R.1 h)
    · exact isConvexPolyhedron_of_isBoundedPolyhedron (h𝔔 R.1 h)
  obtain ⟨K', hK'K, hK'_fin, hK'_sub⟩ :=
    Geometry.SimplicialComplex.exists_isSubdivision_convexHull_subset_of_inter_nonempty
      hK_fin hU_poly
  let M : Geometry.SimplicialComplex ℝ E :=
    { faces := {s ∈ K'.faces | ∃ P ∈ 𝔓, convexHull ℝ (s : Set E) ⊆ P}
      isRelLowerSet_faces := fun s ⟨hs, P, hP, hsP⟩ ↦
        ⟨K'.nonempty_of_mem_faces hs, fun t hts htne ↦
          ⟨K'.down_closed hs hts htne, P, hP,
            (convexHull_mono (Finset.coe_subset.mpr hts)).trans hsP⟩⟩
      indep := fun hs ↦ K'.indep hs.1
      inter_subset_convexHull := fun hs ht ↦ K'.inter_subset_convexHull hs.1 ht.1 }
  have hM_fin : M.faces.Finite := hK'_fin.subset fun _ hs ↦ hs.1
  have hP_cov : ∀ P ∈ 𝔓,
      P = ⋃ (s ∈ M.faces) (_ : convexHull ℝ (s : Set E) ⊆ P), convexHull ℝ (s : Set E) := by
    intro P hP
    refine Subset.antisymm ?_ (iUnion₂_subset fun _ _ ↦ iUnion_subset fun hsub ↦ hsub)
    intro x hxP
    have hxK' : x ∈ K'.space := hK'K.space_eq ▸ hK_sub (mem_biUnion hP hxP)
    obtain ⟨s, ⟨hs, hxs⟩, -⟩ :=
      Geometry.SimplicialComplex.existsUnique_mem_intrinsicInterior hxK'
    have hsP : convexHull ℝ (s : Set E) ⊆ P :=
      hK'_sub s hs ⟨P, Finset.mem_union_left 𝔔 hP⟩ ⟨x, hxs, hxP⟩
    exact mem_iUnion₂.mpr ⟨s, ⟨hs, P, hP, hsP⟩, mem_iUnion.mpr ⟨hsP, intrinsicInterior_subset hxs⟩⟩
  refine ⟨M, hM_fin, ?_, fun s hs ↦ hs.2, hP_cov, fun s hs Q hQ hmeet ↦
    hK'_sub s hs.1 ⟨Q, Finset.mem_union_right 𝔓 hQ⟩ hmeet⟩
  ext x
  simp only [Geometry.SimplicialComplex.mem_space_iff, mem_iUnion, exists_prop]
  constructor
  · rintro ⟨s, ⟨_, P, hP, hsP⟩, hxs⟩
    exact ⟨P, hP, hsP hxs⟩
  · rintro ⟨P, hP, hxP⟩
    rw [hP_cov P hP] at hxP
    obtain ⟨s, hsM, h⟩ := mem_iUnion₂.mp hxP
    obtain ⟨_, hxs⟩ := mem_iUnion.mp h
    exact ⟨s, hsM, hxs⟩

/-- Given a finite family `𝔓` of bounded polyhedra in `E`, there exists a finite triangulation `𝔗`
of `⋃ P ∈ 𝔓, P` such that every simplex of `𝔗` lies in some `P ∈ 𝔓` and each `P ∈ 𝔓` equals the
union of the simplices of `𝔗` contained in `P`. -/
theorem exists_finiteTriangulation_refining_boundedPolyhedra (𝔓 : Finset (Set E))
    (h𝔓 : ∀ P ∈ 𝔓, IsBoundedPolyhedron P) :
    ∃ 𝔗 : Set (Set E), IsFiniteTriangulation 𝔗 (⋃ P ∈ 𝔓, P) ∧
      (∀ Δ ∈ 𝔗, ∃ P ∈ 𝔓, Δ ⊆ P) ∧
      (∀ P ∈ 𝔓, P = ⋃ (Δ ∈ 𝔗) (_ : Δ ⊆ P), Δ) := by
  obtain ⟨M, hM_fin, hM_space, hM_sub, hM_cov, -⟩ :=
    exists_finite_complex_subordinate_to_polyhedra 𝔓 ∅ h𝔓 (by simp)
  refine ⟨complexSimplices M, hM_space ▸ isFiniteTriangulation_complexSimplices M hM_fin, ?_, ?_⟩
  · rintro _ ⟨s, hs, rfl⟩
    exact hM_sub s hs
  · intro P hP
    refine Subset.antisymm ?_ (iUnion₂_subset fun _ _ ↦ iUnion_subset fun h ↦ h)
    intro x hxP
    rw [hM_cov P hP] at hxP
    obtain ⟨s, hs, h⟩ := mem_iUnion₂.mp hxP
    obtain ⟨hsP, hxs⟩ := mem_iUnion.mp h
    exact mem_iUnion₂.mpr ⟨convexHull ℝ (s : Set E), ⟨s, hs, rfl⟩, mem_iUnion.mpr ⟨hsP, hxs⟩⟩

/-- Given a compact polyhedral set `T` in `E` and a finite family `𝔔` of bounded polyhedra covering
`T` (`T ⊆ ⋃ Q ∈ 𝔔, Q`), there exists a finite triangulation `𝔗` of `T` such that every simplex
`Δ ∈ 𝔗` is contained in some `Q ∈ 𝔔`. -/
theorem exists_finiteTriangulation_refining_of_cover {T : Set E} (hT : IsCompactPolyhedral T)
    (𝔔 : Finset (Set E)) (h𝔔 : ∀ Q ∈ 𝔔, IsBoundedPolyhedron Q) (hcov : T ⊆ ⋃ Q ∈ 𝔔, Q) :
    ∃ 𝔗 : Set (Set E), IsFiniteTriangulation 𝔗 T ∧ ∀ Δ ∈ 𝔗, ∃ Q ∈ 𝔔, Δ ⊆ Q := by
  obtain ⟨𝔓, h𝔓, hT_eq⟩ := isCompactPolyhedral_iff_exists_boundedPolyhedra.mp hT
  obtain ⟨M, hM_fin, hM_space, -, -, hM_Q⟩ :=
    exists_finite_complex_subordinate_to_polyhedra 𝔓 𝔔 h𝔓 h𝔔
  have hM_T : M.space = T := hM_space.trans hT_eq.symm
  refine ⟨complexSimplices M, hM_T ▸ isFiniteTriangulation_complexSimplices M hM_fin, ?_⟩
  rintro _ ⟨s, hs, rfl⟩
  have hs_ne : (convexHull ℝ (s : Set E)).Nonempty :=
    (Finset.coe_nonempty.mpr (M.nonempty_of_mem_faces hs)).convexHull
  obtain ⟨x, hx_int⟩ := hs_ne.intrinsicInterior (convex_convexHull ℝ _)
  have hxT : x ∈ T := hM_T ▸ Geometry.SimplicialComplex.convexHull_subset_space hs
    (intrinsicInterior_subset hx_int)
  obtain ⟨Q, hQ, hxQ⟩ := mem_iUnion₂.mp (hcov hxT)
  exact ⟨Q, hQ, hM_Q s hs Q hQ ⟨x, hx_int, hxQ⟩⟩

end RefinementTriangulations

/-! ### Global cubical locally finite triangulation refinement -/

section CubicalRefinement

private lemma locallyFinite_map_affineEquiv {F G : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (K : Geometry.SimplicialComplex ℝ F) (e : F ≃ᵃ[ℝ] G)
    (he_symm_cont : Continuous e.symm)
    (hlf : LocallyFinite fun s : K.faces ↦ convexHull ℝ (s : Set F)) :
    LocallyFinite fun u : (K.map e e.injective.injOn
      (fun _ _ ↦ ⟨e.toAffineMap, fun _ _ ↦ rfl⟩)).faces ↦ convexHull ℝ (u : Set G) := by
  let M := K.map e e.injective.injOn (fun _ _ ↦ ⟨e.toAffineMap, fun _ _ ↦ rfl⟩)
  intro x
  obtain ⟨V, hV_nhds, hV_fin⟩ := hlf (e.symm x)
  refine ⟨e.symm ⁻¹' V, he_symm_cont.continuousAt.preimage_mem_nhds hV_nhds, ?_⟩
  let φ : {u : M.faces // (convexHull ℝ (u.1 : Set G) ∩ e.symm ⁻¹' V).Nonempty} →
      {s : K.faces // (convexHull ℝ (s.1 : Set F) ∩ V).Nonempty} := fun u ↦ by
    let s := (Geometry.SimplicialComplex.mem_map_faces.mp u.1.2).choose
    have hs := (Geometry.SimplicialComplex.mem_map_faces.mp u.1.2).choose_spec
    refine ⟨⟨s, hs.1⟩, ?_⟩
    obtain ⟨y, hy_hull, hyV⟩ := u.2
    refine ⟨e.symm y, ?_, hyV⟩
    have hy_im : y ∈ (e.toAffineMap : F →ᵃ[ℝ] G) '' convexHull ℝ (s : Set F) := by
      rw [AffineMap.image_convexHull]
      change y ∈ convexHull ℝ (e '' (s : Set F))
      rwa [hs.2]
    obtain ⟨z, hz, rfl⟩ := hy_im
    simpa using hz
  have hφ_inj : Function.Injective φ := by
    intro u₁ u₂ h
    have hs₁ := (Geometry.SimplicialComplex.mem_map_faces.mp u₁.1.2).choose_spec
    have hs₂ := (Geometry.SimplicialComplex.mem_map_faces.mp u₂.1.2).choose_spec
    have heq : (Geometry.SimplicialComplex.mem_map_faces.mp u₁.1.2).choose =
        (Geometry.SimplicialComplex.mem_map_faces.mp u₂.1.2).choose :=
      congrArg (fun z ↦ z.1.1) h
    apply Subtype.ext; apply Subtype.ext
    rw [← Finset.coe_inj, ← hs₁.2, ← hs₂.2, heq]
  have : Finite {s : K.faces // (convexHull ℝ (s.1 : Set F) ∩ V).Nonempty} := hV_fin.to_subtype
  exact Set.finite_coe_iff.mp (Finite.of_injective φ hφ_inj)

private lemma exists_cubical_complex_fin :
    ∀ m : ℕ, ∃ K : Geometry.SimplicialComplex ℝ (Fin m → ℝ),
      K.space = univ ∧
      (∀ s ∈ K.faces, ∃ k : Fin m → ℤ,
        (s : Set (Fin m → ℝ)) ⊆ {x | ∀ i, (k i : ℝ) ≤ x i ∧ x i ≤ (k i : ℝ) + 1}) ∧
      LocallyFinite fun s : K.faces ↦ convexHull ℝ (s : Set (Fin m → ℝ))
  | 0 => by
    let K : Geometry.SimplicialComplex ℝ (Fin 0 → ℝ) :=
      { faces := {{0}}
        isRelLowerSet_faces := fun s hs ↦ by
          rw [mem_singleton_iff] at hs; subst hs
          refine ⟨singleton_nonempty 0, fun t hts htne ↦ ?_⟩
          obtain ⟨x, hx⟩ := htne
          have hsub : t = {0} := Subset.antisymm hts
            (singleton_subset_iff.mpr (Subsingleton.elim 0 x ▸ hx))
          simp [hsub]
        indep := fun hs ↦ by
          rw [mem_singleton_iff] at hs; subst hs
          exact affineIndependent_of_subsingleton ℝ _
        inter_subset_convexHull := fun hs ht ↦ by
          rw [mem_singleton_iff] at hs ht; subst hs ht
          simp }
    have hspace : K.space = univ := by
      ext x
      simp only [Geometry.SimplicialComplex.mem_space_iff, K, mem_singleton_iff, exists_eq_left,
        coe_singleton, convexHull_singleton, mem_univ, iff_true]
      exact Subsingleton.elim x 0
    have hKfin : K.faces.Finite := finite_singleton {0}
    let _ : Fintype K.faces := hKfin.fintype
    exact ⟨K, hspace, fun _ _ ↦ ⟨Fin.elim0, fun _ _ i ↦ i.elim0⟩, locallyFinite_of_finite _⟩
  | m + 1 => by
    obtain ⟨K, hK_space, hK_cube, hK_lf⟩ := exists_cubical_complex_fin m
    obtain ⟨L, hL_space, -, hL_prism, hL_lf⟩ :=
      TauCeti.exists_simplicialComplex_space_eq_prod_univ hK_lf
    let e_lin : ((Fin m → ℝ) × ℝ) ≃ₗ[ℝ] (Fin (m + 1) → ℝ) :=
      { toFun := fun p ↦ @Fin.snoc m (fun _ ↦ ℝ) p.1 p.2
        invFun := fun f ↦ (Fin.init f, f (Fin.last m))
        left_inv := fun p ↦ Prod.ext (by simp) (by simp)
        right_inv := fun f ↦ Fin.snoc_init_self f
        map_add' := fun p q ↦ by
          ext i; refine i.lastCases ?_ fun j ↦ ?_ <;> simp
        map_smul' := fun r p ↦ by
          ext i; refine i.lastCases ?_ fun j ↦ ?_ <;> simp }
    let e : ((Fin m → ℝ) × ℝ) ≃ᵃ[ℝ] (Fin (m + 1) → ℝ) := e_lin.toAffineEquiv
    let M := L.map e e.injective.injOn (fun _ _ ↦ ⟨e.toAffineMap, fun _ _ ↦ rfl⟩)
    have he_cont : Continuous (e.symm : (Fin (m + 1) → ℝ) → (Fin m → ℝ) × ℝ) :=
      LinearMap.continuous_of_finiteDimensional e_lin.symm.toLinearMap
    refine ⟨M, ?_, ?_, locallyFinite_map_affineEquiv L e he_cont hL_lf⟩
    · rw [Geometry.SimplicialComplex.space_map, hL_space, hK_space, univ_prod_univ]
      exact Set.image_univ_of_surjective e.surjective
    · intro u hu
      obtain ⟨t, ht, htu⟩ := (Geometry.SimplicialComplex.mem_map_faces).mp hu
      obtain ⟨s, hs, n, hts⟩ := hL_prism t ht
      obtain ⟨k₀, hk₀⟩ := hK_cube s hs
      have hconv_box : Convex ℝ {x : Fin m → ℝ | ∀ i, (k₀ i : ℝ) ≤ x i ∧ x i ≤ (k₀ i : ℝ) + 1} := by
        have heq : {x : Fin m → ℝ | ∀ i, (k₀ i : ℝ) ≤ x i ∧ x i ≤ (k₀ i : ℝ) + 1} =
            Icc (fun i ↦ (k₀ i : ℝ)) (fun i ↦ (k₀ i : ℝ) + 1) := by
          ext x; simp [Pi.le_def, forall_and]
        rw [heq]
        exact convex_Icc _ _
      have hscube : convexHull ℝ (s : Set (Fin m → ℝ)) ⊆
          {x | ∀ i, (k₀ i : ℝ) ≤ x i ∧ x i ≤ (k₀ i : ℝ) + 1} :=
        convexHull_min hk₀ hconv_box
      refine ⟨@Fin.snoc m (fun _ ↦ ℤ) k₀ n, ?_⟩
      rw [← htu]
      rintro _ ⟨p, hp, rfl⟩ i
      obtain ⟨hp1, hp2⟩ := hts hp
      have hp1' := hscube hp1
      cases i using Fin.lastCases with
      | last =>
        change (@Fin.snoc m (fun _ ↦ ℤ) k₀ n (Fin.last m) : ℝ) ≤
          @Fin.snoc m (fun _ ↦ ℝ) p.1 p.2 (Fin.last m) ∧
          @Fin.snoc m (fun _ ↦ ℝ) p.1 p.2 (Fin.last m) ≤
          (@Fin.snoc m (fun _ ↦ ℤ) k₀ n (Fin.last m) : ℝ) + 1
        simpa using hp2
      | cast j =>
        change (@Fin.snoc m (fun _ ↦ ℤ) k₀ n j.castSucc : ℝ) ≤
          @Fin.snoc m (fun _ ↦ ℝ) p.1 p.2 j.castSucc ∧
          @Fin.snoc m (fun _ ↦ ℝ) p.1 p.2 j.castSucc ≤
          (@Fin.snoc m (fun _ ↦ ℤ) k₀ n j.castSucc : ℝ) + 1
        simpa using hp1' j

/-- Given an orthonormal basis `b : OrthonormalBasis (Fin m) ℝ E`, `N : ℕ`, and a finite family
`𝔓` of bounded polyhedra covering the closed coordinate box `{x | ∀ i, |⟪b i, x⟫_ℝ| ≤ (N : ℝ)}`,
there exists a locally finite triangulation `𝔗` of `Set.univ` such that every simplex `Δ ∈ 𝔗`
either lies in some `P ∈ 𝔓` or lies in a unit integer coordinate cube
`{x | ∀ i, (k i : ℝ) ≤ ⟪b i, x⟫_ℝ ∧ ⟪b i, x⟫_ℝ ≤ (k i : ℝ) + 1}` (`k : Fin m → ℤ`). -/
theorem exists_locallyFiniteTriangulation_refining_cubical
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {m : ℕ} (b : OrthonormalBasis (Fin m) ℝ E) (N : ℕ)
    (𝔓 : Finset (Set E)) (h𝔓 : ∀ P ∈ 𝔓, IsBoundedPolyhedron P)
    (hcov : {x : E | ∀ i, |⟪b i, x⟫_ℝ| ≤ (N : ℝ)} ⊆ ⋃ P ∈ 𝔓, P) :
    ∃ 𝔗 : Set (Set E), IsTriangulation 𝔗 Set.univ ∧
      ∀ Δ ∈ 𝔗, (∃ P ∈ 𝔓, Δ ⊆ P) ∨ ∃ k : Fin m → ℤ,
        Δ ⊆ {x : E | ∀ i, (k i : ℝ) ≤ ⟪b i, x⟫_ℝ ∧ ⟪b i, x⟫_ℝ ≤ (k i : ℝ) + 1} := by
  classical
  obtain ⟨K₀, hK₀_space, hK₀_cube, hK₀_lf⟩ := exists_cubical_complex_fin m
  let φ_lin : (Fin m → ℝ) ≃ₗ[ℝ] E := b.toBasis.equivFun.symm
  let φ : (Fin m → ℝ) ≃ᵃ[ℝ] E := φ_lin.toAffineEquiv
  have hφ_inner (x : E) (i : Fin m) : φ.symm x i = ⟪b i, x⟫_ℝ := by
    change b.toBasis.repr x i = ⟪b i, x⟫_ℝ
    rw [b.coe_toBasis_repr_apply, b.repr_apply_apply]
  have hφ_apply_inner (y : Fin m → ℝ) (i : Fin m) : ⟪b i, φ y⟫_ℝ = y i := by
    rw [← hφ_inner (φ y) i, φ.symm_apply_apply]
  let K : Geometry.SimplicialComplex ℝ E :=
    K₀.map φ φ.injective.injOn (fun _ _ ↦ ⟨φ.toAffineMap, fun _ _ ↦ rfl⟩)
  have hK_space : K.space = Set.univ := by
    rw [Geometry.SimplicialComplex.space_map, hK₀_space]
    exact Set.image_univ_of_surjective φ.surjective
  have hφ_symm_cont : Continuous (φ.symm : E → Fin m → ℝ) :=
    LinearMap.continuous_of_finiteDimensional φ_lin.symm.toLinearMap
  have hK_lf : LocallyFinite fun u : K.faces ↦ convexHull ℝ (u : Set E) :=
    locallyFinite_map_affineEquiv K₀ φ hφ_symm_cont hK₀_lf
  have hK_cube : ∀ u ∈ K.faces, ∃ k : Fin m → ℤ, convexHull ℝ (u : Set E) ⊆
      {x : E | ∀ i, (k i : ℝ) ≤ ⟪b i, x⟫_ℝ ∧ ⟪b i, x⟫_ℝ ≤ (k i : ℝ) + 1} := by
    intro u hu
    obtain ⟨s, hs, hsu⟩ := Geometry.SimplicialComplex.mem_map_faces.mp hu
    obtain ⟨k, hk⟩ := hK₀_cube s hs
    refine ⟨k, convexHull_min ?_ ?_⟩
    · rw [← hsu]
      rintro _ ⟨y, hy, rfl⟩ i
      rw [hφ_apply_inner]
      exact hk hy i
    · have heq : {x : E | ∀ i, (k i : ℝ) ≤ ⟪b i, x⟫_ℝ ∧ ⟪b i, x⟫_ℝ ≤ (k i : ℝ) + 1} =
          ⋂ i : Fin m, (innerSL ℝ (b i)) ⁻¹' Set.Icc (k i : ℝ) ((k i : ℝ) + 1) := by
        ext x; simp
      rw [heq]
      exact convex_iInter fun i ↦ (convex_Icc _ _).linear_preimage (innerSL ℝ (b i)).toLinearMap
  let B : Set E := {x : E | ∀ i, |⟪b i, x⟫_ℝ| ≤ (N : ℝ)}
  have hB_compact : IsCompact B := by
    have hB_im : B = φ '' (Set.pi Set.univ fun _ : Fin m ↦ Set.Icc (-(N : ℝ)) (N : ℝ)) := by
      ext x
      constructor
      · intro hx
        refine ⟨φ.symm x, fun i _ ↦ ?_, φ.apply_symm_apply x⟩
        rw [hφ_inner]
        exact abs_le.mp (hx i)
      · rintro ⟨y, hy, rfl⟩ i
        rw [hφ_apply_inner, abs_le]
        exact hy i trivial
    rw [hB_im]
    exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).image
      (LinearMap.continuous_of_finiteDimensional φ_lin.toLinearMap)
  let A : Geometry.SimplicialComplex ℝ E := K.restrict B
  have hAK : A ≤ K := Geometry.SimplicialComplex.restrict_le
  have hA_fin : A.faces.Finite := Geometry.SimplicialComplex.finite_faces_restrict hK_lf hB_compact
  have hA_space : A.space = B := by
    refine Subset.antisymm ?_ ?_
    · have hB_conv : Convex ℝ B := by
        have heq : B = ⋂ i : Fin m, (innerSL ℝ (b i)) ⁻¹' Set.Icc (-(N : ℝ)) (N : ℝ) := by
          ext x; simp [B, abs_le]
        rw [heq]
        exact convex_iInter fun i ↦ (convex_Icc _ _).linear_preimage (innerSL ℝ (b i)).toLinearMap
      exact (Geometry.SimplicialComplex.space_restrict_subset hB_conv).trans inter_subset_right
    · intro x hxB
      have hxK : x ∈ K.space := hK_space.symm ▸ Set.mem_univ x
      obtain ⟨u, ⟨hu, hxu⟩, -⟩ := Geometry.SimplicialComplex.existsUnique_mem_intrinsicInterior hxK
      obtain ⟨k, hku⟩ := hK_cube u hu
      have hxu_mem : x ∈ convexHull ℝ (u : Set E) := intrinsicInterior_subset hxu
      have hu_sub : (u : Set E) ⊆ B := by
        intro y hyu i
        have hy_hull : y ∈ convexHull ℝ (u : Set E) := subset_convexHull ℝ _ hyu
        have hyi_cube := hku hy_hull i
        have hxi_cube := hku hxu_mem i
        have hxi_B := abs_le.mp (hxB i)
        rw [abs_le]
        rcases lt_or_ge (k i) (-(N : ℤ)) with hlt | hge
        · have hle : (k i : ℝ) + 1 ≤ -(N : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hlt
          have hfx0 : (-(N : ℝ)) - ⟪b i, x⟫_ℝ = 0 := by linarith
          let g : E →ᵃ[ℝ] ℝ :=
            AffineMap.const ℝ E (-(N : ℝ)) - (innerSL ℝ (b i)).toLinearMap.toAffineMap
          have hg_nn : ∀ z ∈ convexHull ℝ (u : Set E), 0 ≤ g z := fun z hz ↦ by
            change 0 ≤ -(N : ℝ) - ⟪b i, z⟫_ℝ
            linarith [(hku hz i).2]
          have hgy0 : g y = 0 :=
            TauCeti.eq_zero_of_nonneg_of_mem_intrinsicInterior hg_nn hxu hfx0 hy_hull
          change -(N : ℝ) - ⟪b i, y⟫_ℝ = 0 at hgy0
          exact ⟨by linarith, by linarith⟩
        · have hge_r : -(N : ℝ) ≤ (k i : ℝ) := by exact_mod_cast hge
          rcases le_or_gt (k i + 1) (N : ℤ) with hle' | hgt
          · have hle_r : (k i : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast hle'
            exact ⟨by linarith, by linarith⟩
          · have hge_N : (N : ℝ) ≤ (k i : ℝ) := by
              have : (N : ℤ) ≤ k i := by omega
              exact_mod_cast this
            have hfx0 : ⟪b i, x⟫_ℝ - (N : ℝ) = 0 := by linarith
            let g : E →ᵃ[ℝ] ℝ :=
              (innerSL ℝ (b i)).toLinearMap.toAffineMap - AffineMap.const ℝ E (N : ℝ)
            have hg_nn : ∀ z ∈ convexHull ℝ (u : Set E), 0 ≤ g z := fun z hz ↦ by
              change 0 ≤ ⟪b i, z⟫_ℝ - (N : ℝ)
              linarith [(hku hz i).1]
            have hgy0 : g y = 0 :=
              TauCeti.eq_zero_of_nonneg_of_mem_intrinsicInterior hg_nn hxu hfx0 hy_hull
            change ⟪b i, y⟫_ℝ - (N : ℝ) = 0 at hgy0
            exact ⟨by linarith, by linarith⟩
      exact Geometry.SimplicialComplex.mem_space_iff.mpr
        ⟨u, Geometry.SimplicialComplex.mem_restrict_faces.mpr ⟨hu, hu_sub⟩, hxu_mem⟩
  let _ : Fintype 𝔓 := 𝔓.fintypeCoeSort
  have h𝔓_poly : ∀ P : 𝔓, TauCeti.IsConvexPolyhedron P.1 :=
    fun P ↦ isConvexPolyhedron_of_isBoundedPolyhedron (h𝔓 P.1 P.2)
  obtain ⟨L, hLA, hL_fin, hL_sub⟩ :=
    Geometry.SimplicialComplex.exists_isSubdivision_convexHull_subset_of_inter_nonempty
      hA_fin h𝔓_poly
  let _ : Fintype L.faces := hL_fin.fintype
  obtain ⟨M, hMK, hM_res, hM_lf⟩ :=
    hLA.exists_extension hAK hK_lf (locallyFinite_of_finite _)
  have hM_space : M.space = Set.univ := hMK.space_eq.trans hK_space
  refine ⟨complexSimplices M, hM_space ▸ isTriangulation_complexSimplices M hM_lf, ?_⟩
  rintro _ ⟨s, hs, rfl⟩
  by_cases hsB : (s : Set E) ⊆ B
  · left
    have hsL : s ∈ L.faces := by
      rw [← hM_res, hA_space]
      exact Geometry.SimplicialComplex.mem_restrict_faces.mpr ⟨hs, hsB⟩
    have hs_ne : (convexHull ℝ (s : Set E)).Nonempty :=
      (Finset.coe_nonempty.mpr (L.nonempty_of_mem_faces hsL)).convexHull
    obtain ⟨x, hx_int⟩ := hs_ne.intrinsicInterior (convex_convexHull ℝ _)
    have hxB : x ∈ B := by
      have : x ∈ L.space :=
        Geometry.SimplicialComplex.convexHull_subset_space hsL (intrinsicInterior_subset hx_int)
      rwa [hLA.space_eq, hA_space] at this
    obtain ⟨P, hP, hxP⟩ := mem_iUnion₂.mp (hcov hxB)
    exact ⟨P, hP, hL_sub s hsL ⟨P, hP⟩ ⟨x, hx_int, hxP⟩⟩
  · right
    obtain ⟨u, huK, hsu⟩ := hMK.exists_convexHull_subset hs
    obtain ⟨k, hku⟩ := hK_cube u huK
    exact ⟨k, hsu.trans hku⟩

end CubicalRefinement

/-! ### Cube thickening of connected compact polyhedral sets -/

section CubeThickening

/-- For `1 ≤ Module.finrank ℝ E`, a connected compact polyhedral set `H` in `E`, `U : Set E`, and
`η > 0` with `Metric.thickening η H ⊆ U`, there exists an origin-centered full-dimensional closed
cube `C` in `E` with `∀ x ∈ C, ‖x‖ < η` whose Minkowski sum `T := H + C` is compact polyhedral,
contains `H` in its interior, lies in `U`, has connected interior, and equals the closure of its
interior. -/
theorem cubeThickening_spec {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (hdim : 1 ≤ Module.finrank ℝ E) {U H : Set E}
    (hH_poly : IsCompactPolyhedral H) (hH_conn : IsConnected H) {η : ℝ}
    (hη : 0 < η) (hthick : Metric.thickening η H ⊆ U) :
    ∃ C : Set E, IsPolytope C ∧ (0 : E) ∈ interior C ∧ (∀ x ∈ C, -x ∈ C) ∧
      (∃ (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E) (r : ℝ),
        0 < r ∧ C = {x : E | ∀ i, |⟪b i, x⟫_ℝ| ≤ r}) ∧
      (∀ x ∈ C, ‖x‖ < η) ∧
      IsCompactPolyhedral (H + C) ∧ H ⊆ interior (H + C) ∧ H + C ⊆ U ∧
      IsConnected (interior (H + C)) ∧ H + C = closure (interior (H + C)) := by
  classical
  let m := Module.finrank ℝ E
  let b : OrthonormalBasis (Fin m) ℝ E := stdOrthonormalBasis ℝ E
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hdim)
  have hsqrt_pos : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm_pos
  let r : ℝ := η / (2 * Real.sqrt m)
  have hr_pos : 0 < r := div_pos hη (by positivity)
  let C : Set E := {x : E | ∀ i, |⟪b i, x⟫_ℝ| ≤ r}
  have hC_norm : ∀ x ∈ C, ‖x‖ < η := fun x hx ↦ by
    have hsq : ‖x‖ ^ 2 ≤ (η / 2) ^ 2 := by
      rw [← b.sum_sq_norm_inner_right x]
      calc ∑ i : Fin m, ‖⟪b i, x⟫_ℝ‖ ^ 2
          ≤ ∑ _i : Fin m, r ^ 2 := Finset.sum_le_sum fun i _ ↦ by
            rw [Real.norm_eq_abs]
            exact sq_le_sq.mpr (by rw [abs_abs, abs_of_pos hr_pos]; exact hx i)
        _ = (m : ℝ) * r ^ 2 := by simp [m]
        _ = (η / 2) ^ 2 := by
            dsimp [r]; rw [div_pow, mul_pow, Real.sq_sqrt hm_pos.le]; field_simp
    have hle : ‖x‖ ≤ η / 2 := (abs_le_of_sq_le_sq' hsq (by positivity)).2
    linarith
  have hC_bp : IsBoundedPolyhedron C := by
    refine ⟨Metric.isBounded_iff_subset_closedBall (c := (0 : E)).mpr ⟨η, fun x hx ↦ ?_⟩,
      (Finset.univ : Finset (Fin m)).image (fun i ↦ (b i, r)) ∪
        (Finset.univ : Finset (Fin m)).image (fun i ↦ (-b i, r)), ?_⟩
    · simpa [Metric.mem_closedBall, dist_zero_right] using (hC_norm x hx).le
    · ext x
      simp only [C, mem_ofPred_eq, abs_le, mem_iInter, Finset.mem_union, Finset.mem_image,
        Finset.mem_univ, true_and]
      constructor
      · rintro hx ⟨v, c⟩ (⟨i, hi⟩ | ⟨i, hi⟩)
        · cases hi; exact (hx i).2
        · cases hi; rw [inner_neg_left]; linarith [(hx i).1]
      · intro hx i
        refine ⟨?_, hx (b i, r) (Or.inl ⟨i, rfl⟩)⟩
        have hneg := hx (-b i, r) (Or.inr ⟨i, rfl⟩)
        rw [inner_neg_left] at hneg; linarith
  have hC_poly : IsPolytope C := hC_bp.isPolytope
  let C_open : Set E := {x : E | ∀ i, |⟪b i, x⟫_ℝ| < r}
  have hC_open : IsOpen C_open := by
    have heq : C_open = ⋂ i : Fin m, (fun x : E ↦ |⟪b i, x⟫_ℝ|) ⁻¹' Set.Iio r := by
      ext x; simp [C_open]
    rw [heq]
    exact isOpen_iInter_of_finite fun i ↦
      isOpen_Iio.preimage ((continuous_const.inner continuous_id).abs)
  have h0_mem : (0 : E) ∈ interior C :=
    mem_interior.mpr ⟨C_open, fun x hx i ↦ (hx i).le, hC_open, fun i ↦ by simp [hr_pos]⟩
  have hC_symm : ∀ x ∈ C, -x ∈ C := fun x hx i ↦ by rw [inner_neg_right, abs_neg]; exact hx i
  have hT_poly : IsCompactPolyhedral (H + C) := hH_poly.add hC_poly.isCompactPolyhedral
  have hTU : H + C ⊆ U := by
    rintro _ ⟨h, hh, c, hc, rfl⟩
    refine hthick (Metric.mem_thickening_iff.mpr ⟨h, hh, ?_⟩)
    simpa [dist_eq_norm] using hC_norm c hc
  let W : Set E := H + interior C
  have hW_open : IsOpen W := isOpen_interior.add_left
  have hH_sub_W : H ⊆ W := fun h hh ↦ ⟨h, hh, 0, h0_mem, add_zero h⟩
  have hW_sub_int : W ⊆ interior (H + C) :=
    interior_maximal (Set.add_subset_add_left interior_subset) hW_open
  have hintC_conn : IsConnected (interior C) :=
    ⟨⟨0, h0_mem⟩, hC_poly.convex.interior.isPreconnected⟩
  have hW_conn : IsConnected W := by
    refine ⟨hH_conn.1.mono hH_sub_W, ?_⟩
    have him : W = (fun p : E × E ↦ p.1 + p.2) '' (H ×ˢ interior C) := by
      ext x; simp [W, Set.mem_add]
    rw [him]
    exact (hH_conn.2.prod hintC_conn.2).image _ continuous_add.continuousOn
  have hC_cl : C = closure (interior C) :=
    hC_poly.isClosed.closure_eq.symm.trans
      (hC_poly.convex.closure_interior_eq_closure_of_nonempty_interior ⟨0, h0_mem⟩).symm
  have hT_sub_clW : H + C ⊆ closure W := by
    rintro _ ⟨h, hh, c, hc, rfl⟩
    rw [hC_cl] at hc
    have hcont : Continuous (fun z : E ↦ h + z) := continuous_const.add continuous_id
    have him : (fun z : E ↦ h + z) '' interior C ⊆ W := by
      rintro _ ⟨z, hz, rfl⟩; exact ⟨h, hh, z, hz, rfl⟩
    exact closure_mono him (mem_closure_image hcont.continuousAt hc)
  have hT_cl : H + C = closure (interior (H + C)) :=
    Subset.antisymm (hT_sub_clW.trans (closure_mono hW_sub_int))
      (closure_minimal interior_subset hT_poly.isClosed)
  have hint_conn : IsConnected (interior (H + C)) :=
    hW_conn.subset_closure hW_sub_int (interior_subset.trans hT_sub_clW)
  exact ⟨C, hC_poly, h0_mem, hC_symm, ⟨b, r, hr_pos, rfl⟩, hC_norm, hT_poly,
    hH_sub_W.trans hW_sub_int, hTU, hint_conn, hT_cl⟩

end CubeThickening

/-! ### Unit-square triangulation example on `EuclideanSpace ℝ (Fin 2)` -/

section Examples

/-- The unit square `{x : EuclideanSpace ℝ (Fin 2) | ∀ i, 0 ≤ x i ∧ x i ≤ 1}` is a convex polytope
and admits a finite simplicial triangulation. -/
theorem isPolytope_and_exists_finiteTriangulation_unitSquare :
    let Q : Set (EuclideanSpace ℝ (Fin 2)) := {x | ∀ i, 0 ≤ x i ∧ x i ≤ 1}
    IsPolytope Q ∧ ∃ 𝔗 : Set (Set (EuclideanSpace ℝ (Fin 2))), IsFiniteTriangulation 𝔗 Q := by
  classical
  intro Q
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  have hQ_bp : IsBoundedPolyhedron Q := by
    refine ⟨Metric.isBounded_iff_subset_closedBall (c := 0).mpr ⟨2, fun x hx ↦ ?_⟩,
      {(b 0, 1), (-b 0, 0), (b 1, 1), (-b 1, 0)}, ?_⟩
    · rw [Metric.mem_closedBall, dist_zero_right]
      have hsq : ‖x‖ ^ 2 ≤ 2 ^ 2 := by
        rw [← b.sum_sq_norm_inner_right x, Fin.sum_univ_two]
        have h0 : ⟪b 0, x⟫_ℝ = x 0 := by simp [b, EuclideanSpace.inner_single_left]
        have h1 : ⟪b 1, x⟫_ℝ = x 1 := by simp [b, EuclideanSpace.inner_single_left]
        rw [h0, h1, Real.norm_eq_abs, Real.norm_eq_abs]
        have hx0 := hx 0; have hx1 := hx 1
        nlinarith [sq_abs (x 0), sq_abs (x 1)]
      exact (abs_le_of_sq_le_sq' hsq (by positivity)).2
    · ext x
      have h0 : ⟪b 0, x⟫_ℝ = x 0 := by simp [b, EuclideanSpace.inner_single_left]
      have h1 : ⟪b 1, x⟫_ℝ = x 1 := by simp [b, EuclideanSpace.inner_single_left]
      simp only [Q, mem_ofPred_eq, Fin.forall_fin_two, mem_iInter, Finset.mem_insert,
        Finset.mem_singleton, forall_eq_or_imp, forall_eq, inner_neg_left, h0, h1]
      exact ⟨fun ⟨⟨hx00, hx01⟩, ⟨hx10, hx11⟩⟩ ↦ ⟨hx01, by linarith, hx11, by linarith⟩,
        fun ⟨h1', h2', h3', h4'⟩ ↦ ⟨⟨by linarith, h1'⟩, ⟨by linarith, h3'⟩⟩⟩
  refine ⟨hQ_bp.isPolytope, ?_⟩
  obtain ⟨𝔗, h𝔗, -, -⟩ := exists_finiteTriangulation_refining_boundedPolyhedra {Q}
    (fun P hP ↦ Finset.mem_singleton.mp hP ▸ hQ_bp)
  exact ⟨𝔗, by simpa using h𝔗⟩

end Examples

end EuclideanGeometry
