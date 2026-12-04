module

public import PaperLib.Analysis.PolyhedralBanach.Subdivision

import TauCeti.Analysis.Convex.Extreme
import TauCeti.Analysis.Convex.OpenSimplex
import TauCeti.Analysis.Convex.Polyhedron.Boundary
import TauCeti.Analysis.Normed.Affine.AddTorsor.Bases

/-!
# Simplicial Subdivisions and Pulling Triangulations of Convex Polytopes

This module develops simplicial subdivisions of convex polytopes (`Convex.IsSimplicialSubdivision`),
barycentric uniqueness and face-intersection structure on affinely independent vertex sets, the
induced polyhedral subdivision on all nonempty sub-simplices, and the canonical pulling
triangulation constructing coherent simplicial triangulations across the entire face lattice of
any nonempty convex polytope in a finite-dimensional real normed space:

- **Simplicial subdivisions (`Convex.IsSimplicialSubdivision`)**: a finite family `𝒯` of nonempty
  affinely independent subsets of `Q.extremePoints ℝ` whose convex hulls cover `Q` and meet along
  the convex hulls of their shared vertices, with `_def`, `@[simp, grind =] _iff`,
  `subset_of_mem`, `extremePoints_subset_biUnion`, and `isPolyhedralSubdivision` (closing under
  all nonempty subsets of simplices in `𝒯`).
- **Barycentric uniqueness and simplex face structure**: uniqueness of barycentric weights on
  affinely independent finite sets (`Convex.eq_of_affineIndependent_sum_eq_sum`,
  `Convex.existsUnique_weights_of_mem_affineSpan`, `Convex.existsUnique_weights_of_mem_convexHull`),
  intersection compatibility (`Convex.convexHull_inter_of_subset_affineIndependent`), affine
  dimension (`Convex.affineDim_convexHull_of_affineIndependent`), and characterization of simplex
  faces (`Convex.isFace_convexHull_iff_exists_subset`).
- **Pulling triangulation of nonempty polytopes**: given a fixed total order on
  `Q.extremePoints ℝ`, inductive coning from the minimum vertex `v₀` of each face over the pulling
  triangulations of facets avoiding `v₀` yields coherent simplicial subdivisions for all nonempty
  faces simultaneously (`Convex.exists_coherent_face_simplicialSubdivisions_of_isPolytope`)
  satisfying face embedding, face restriction, and cross-face coherence, and hence a
  top-dimensional simplicial triangulation of `Q`
  (`Convex.exists_simplicialSubdivision_of_isPolytope`).
- **Concrete witnesses on `Fin 2 → ℝ`**: explicit two-triangle simplicial subdivision of the unit
  square `[0, 1]²` and a negative non-simplicial intersecting-triangles witness.

## Main declarations

- `Convex.IsSimplicialSubdivision`, `Convex.isSimplicialSubdivision_def`,
  `Convex.isSimplicialSubdivision_iff`, `Convex.isSimplicialSubdivision_iff_finset_inter`,
  `Convex.IsSimplicialSubdivision.subset_of_mem`,
  `Convex.IsSimplicialSubdivision.extremePoints_subset_biUnion`,
  `Convex.simplicialCells`, `Convex.IsSimplicialSubdivision.isPolyhedralSubdivision`.
- `Convex.eq_of_affineIndependent_sum_eq_sum`,
  `Convex.existsUnique_weights_of_mem_affineSpan`,
  `Convex.existsUnique_weights_of_mem_convexHull`,
  `Convex.convexHull_inter_of_subset_affineIndependent`,
  `Convex.affineDim_convexHull_of_affineIndependent`,
  `Convex.isFace_convexHull_iff_exists_subset`.
- `Convex.exists_coherent_face_simplicialSubdivisions_of_isPolytope`,
  `Convex.exists_simplicialSubdivision_of_isPolytope`.
- `Convex.exists_isSimplicialSubdivision_fin_two`,
  `Convex.exists_not_isSimplicialSubdivision_fin_two`.
-/

@[expose] public section

open Set Filter Topology

namespace Convex

/-! ### 1. Simplicial subdivisions -/

section SimplicialSubdivision

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- A finite family `𝒯` of vertex `Finset`s is a **simplicial subdivision** of `Q` if every cell
`V ∈ 𝒯` is nonempty, affinely independent, and consists of extreme points of `Q`, the convex hulls
of `V ∈ 𝒯` cover `Q`, and any two cells meet along the convex hull of their shared vertices. -/
def IsSimplicialSubdivision (Q : Set E) (𝒯 : Finset (Finset E)) : Prop :=
  (∀ V ∈ 𝒯, V.Nonempty ∧ AffineIndependent ℝ (Subtype.val : V → E) ∧
      (V : Set E) ⊆ Q.extremePoints ℝ) ∧
    (⋃ V ∈ 𝒯, convexHull ℝ (V : Set E)) = Q ∧
    ∀ V₁ ∈ 𝒯, ∀ V₂ ∈ 𝒯,
      convexHull ℝ (V₁ : Set E) ∩ convexHull ℝ (V₂ : Set E) =
        convexHull ℝ ((V₁ : Set E) ∩ (V₂ : Set E))

/-- Definitional unfolding of `Convex.IsSimplicialSubdivision`. -/
theorem isSimplicialSubdivision_def (Q : Set E) (𝒯 : Finset (Finset E)) :
    IsSimplicialSubdivision Q 𝒯 =
      ((∀ V ∈ 𝒯, V.Nonempty ∧ AffineIndependent ℝ (Subtype.val : V → E) ∧
          (V : Set E) ⊆ Q.extremePoints ℝ) ∧
        (⋃ V ∈ 𝒯, convexHull ℝ (V : Set E)) = Q ∧
        ∀ V₁ ∈ 𝒯, ∀ V₂ ∈ 𝒯,
          convexHull ℝ (V₁ : Set E) ∩ convexHull ℝ (V₂ : Set E) =
            convexHull ℝ ((V₁ : Set E) ∩ (V₂ : Set E))) := rfl

/-- Characterization of `Convex.IsSimplicialSubdivision`. -/
@[simp, grind =]
theorem isSimplicialSubdivision_iff {Q : Set E} {𝒯 : Finset (Finset E)} :
    IsSimplicialSubdivision Q 𝒯 ↔
      (∀ V ∈ 𝒯, V.Nonempty ∧ AffineIndependent ℝ (Subtype.val : V → E) ∧
          (V : Set E) ⊆ Q.extremePoints ℝ) ∧
        (⋃ V ∈ 𝒯, convexHull ℝ (V : Set E)) = Q ∧
        ∀ V₁ ∈ 𝒯, ∀ V₂ ∈ 𝒯,
          convexHull ℝ (V₁ : Set E) ∩ convexHull ℝ (V₂ : Set E) =
            convexHull ℝ ((V₁ : Set E) ∩ (V₂ : Set E)) := Iff.rfl

/-- `Finset`-intersection formulation of `Convex.IsSimplicialSubdivision`. -/
theorem isSimplicialSubdivision_iff_finset_inter [DecidableEq E]
    {Q : Set E} {𝒯 : Finset (Finset E)} :
    IsSimplicialSubdivision Q 𝒯 ↔
      (∀ V ∈ 𝒯, V.Nonempty ∧ AffineIndependent ℝ (Subtype.val : V → E) ∧
          (V : Set E) ⊆ Q.extremePoints ℝ) ∧
        (⋃ V ∈ 𝒯, convexHull ℝ (V : Set E)) = Q ∧
        ∀ V₁ ∈ 𝒯, ∀ V₂ ∈ 𝒯,
          convexHull ℝ (V₁ : Set E) ∩ convexHull ℝ (V₂ : Set E) =
            convexHull ℝ ((V₁ ∩ V₂ : Finset E) : Set E) := by
  simp [isSimplicialSubdivision_iff, Finset.coe_inter]

/-- Every vertex cell of a simplicial subdivision is nonempty. -/
theorem IsSimplicialSubdivision.nonempty_of_mem {Q : Set E} {𝒯 : Finset (Finset E)}
    (h𝒯 : IsSimplicialSubdivision Q 𝒯) {V : Finset E} (hV : V ∈ 𝒯) : V.Nonempty :=
  (h𝒯.1 V hV).1

/-- Every vertex cell of a simplicial subdivision is affinely independent over `ℝ`. -/
theorem IsSimplicialSubdivision.affineIndependent_of_mem {Q : Set E} {𝒯 : Finset (Finset E)}
    (h𝒯 : IsSimplicialSubdivision Q 𝒯) {V : Finset E} (hV : V ∈ 𝒯) :
    AffineIndependent ℝ (Subtype.val : V → E) :=
  (h𝒯.1 V hV).2.1

/-- Every vertex cell of a simplicial subdivision of `Q` consists of extreme points of `Q`. -/
theorem IsSimplicialSubdivision.subset_extremePoints_of_mem {Q : Set E} {𝒯 : Finset (Finset E)}
    (h𝒯 : IsSimplicialSubdivision Q 𝒯) {V : Finset E} (hV : V ∈ 𝒯) :
    (V : Set E) ⊆ Q.extremePoints ℝ :=
  (h𝒯.1 V hV).2.2

/-- The convex hulls of the vertex cells of a simplicial subdivision of `Q` cover `Q`. -/
theorem IsSimplicialSubdivision.biUnion_eq {Q : Set E} {𝒯 : Finset (Finset E)}
    (h𝒯 : IsSimplicialSubdivision Q 𝒯) : (⋃ V ∈ 𝒯, convexHull ℝ (V : Set E)) = Q :=
  h𝒯.2.1

/-- Every simplex of a simplicial subdivision of `Q` is contained in `Q`. -/
theorem IsSimplicialSubdivision.subset_of_mem {Q : Set E} {𝒯 : Finset (Finset E)}
    (h𝒯 : IsSimplicialSubdivision Q 𝒯) {V : Finset E} (hV : V ∈ 𝒯) :
    convexHull ℝ (V : Set E) ⊆ Q := fun _ hx ↦
  h𝒯.2.1 ▸ mem_iUnion₂.mpr ⟨V, hV, hx⟩

/-- Two simplices of a simplicial subdivision intersect in the convex hull of their shared
vertices. -/
theorem IsSimplicialSubdivision.convexHull_inter {Q : Set E} {𝒯 : Finset (Finset E)}
    (h𝒯 : IsSimplicialSubdivision Q 𝒯) {V₁ V₂ : Finset E} (h₁ : V₁ ∈ 𝒯) (h₂ : V₂ ∈ 𝒯) :
    convexHull ℝ (V₁ : Set E) ∩ convexHull ℝ (V₂ : Set E) =
      convexHull ℝ ((V₁ : Set E) ∩ (V₂ : Set E)) :=
  h𝒯.2.2 V₁ h₁ V₂ h₂

/-- `Finset`-intersection form of `Convex.IsSimplicialSubdivision.convexHull_inter`. -/
theorem IsSimplicialSubdivision.convexHull_finset_inter [DecidableEq E]
    {Q : Set E} {𝒯 : Finset (Finset E)} (h𝒯 : IsSimplicialSubdivision Q 𝒯)
    {V₁ V₂ : Finset E} (h₁ : V₁ ∈ 𝒯) (h₂ : V₂ ∈ 𝒯) :
    convexHull ℝ (V₁ : Set E) ∩ convexHull ℝ (V₂ : Set E) =
      convexHull ℝ ((V₁ ∩ V₂ : Finset E) : Set E) := by
  simpa [Finset.coe_inter] using h𝒯.convexHull_inter h₁ h₂

/-- Every extreme point of `Q` is a vertex of some simplex in a simplicial subdivision of `Q`. -/
theorem IsSimplicialSubdivision.extremePoints_subset_biUnion {Q : Set E} {𝒯 : Finset (Finset E)}
    (h𝒯 : IsSimplicialSubdivision Q 𝒯) : Q.extremePoints ℝ ⊆ ⋃ V ∈ 𝒯, (V : Set E) := by
  intro v hv
  obtain ⟨V, hV, hvV⟩ := mem_iUnion₂.mp (h𝒯.biUnion_eq.symm ▸ hv.1)
  have hv_ext : v ∈ (convexHull ℝ (V : Set E)).extremePoints ℝ :=
    ⟨hvV, fun x hx y hy hseg ↦ hv.2 (h𝒯.subset_of_mem hV hx) (h𝒯.subset_of_mem hV hy) hseg⟩
  exact mem_iUnion₂.mpr ⟨V, hV, extremePoints_convexHull_subset hv_ext⟩

end SimplicialSubdivision

/-! ### 2. Barycentric uniqueness helpers and simplex face structure -/

section Barycentric

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- **Barycentric weight uniqueness**: on an affinely independent `Finset` `V`, two affine
combinations summing to the same total weight and same point have equal weights on `V`. -/
theorem eq_of_affineIndependent_sum_eq_sum {V : Finset E}
    (hV : AffineIndependent ℝ (Subtype.val : V → E)) {w₁ w₂ : E → ℝ}
    (hsum : ∑ v ∈ V, w₁ v = ∑ v ∈ V, w₂ v)
    (hcomb : ∑ v ∈ V, w₁ v • v = ∑ v ∈ V, w₂ v • v) :
    ∀ v ∈ V, w₁ v = w₂ v :=
  hV.eq_of_sum_eq_sum_subtype hsum hcomb

/-- Every point in `affineSpan ℝ (V : Set E)` for an affinely independent `Finset` `V` admits
unique barycentric coordinates on `V`. -/
theorem existsUnique_weights_of_mem_affineSpan {V : Finset E}
    (hV : AffineIndependent ℝ (Subtype.val : V → E)) {x : E}
    (hx : x ∈ affineSpan ℝ (V : Set E)) :
    ∃! w : V → ℝ, ∑ v : V, w v = 1 ∧ ∑ v : V, w v • (v : E) = x := by
  have hx' : x ∈ affineSpan ℝ (Set.range (Subtype.val : V → E)) := by simpa using hx
  obtain ⟨w, hw1, hwx⟩ := eq_affineCombination_of_mem_affineSpan_of_fintype hx'
  have hweq : ∑ v : V, w v • (v : E) = x := by
    rw [← Finset.affineCombination_eq_linear_combination _ _ _ hw1]; exact hwx.symm
  refine ⟨w, ⟨hw1, hweq⟩, fun w' ⟨hw'1, hw'x⟩ ↦ ?_⟩
  ext v
  exact hV.eq_of_sum_eq_sum (hw'1.trans hw1.symm) (hw'x.trans hweq.symm) v (Finset.mem_univ v)

/-- Every point in `convexHull ℝ (V : Set E)` for an affinely independent `Finset` `V` admits
unique nonnegative barycentric coordinates summing to `1`. -/
theorem existsUnique_weights_of_mem_convexHull {V : Finset E}
    (hV : AffineIndependent ℝ (Subtype.val : V → E)) {x : E}
    (hx : x ∈ convexHull ℝ (V : Set E)) :
    ∃! w : V → ℝ, (∀ v : V, 0 ≤ w v) ∧ ∑ v : V, w v = 1 ∧ ∑ v : V, w v • (v : E) = x := by
  obtain ⟨w, hw0, hw1, hwx⟩ := Finset.mem_convexHull'.mp hx
  let wv : V → ℝ := fun v ↦ w v.1
  have hwv1 : ∑ v : V, wv v = 1 := (Finset.sum_coe_sort V w).trans hw1
  have hwvx : ∑ v : V, wv v • (v : E) = x :=
    (Finset.sum_coe_sort V (fun v ↦ w v • v)).trans hwx
  refine ⟨wv, ⟨fun v ↦ hw0 v.1 v.2, hwv1, hwvx⟩, fun w' ⟨_, hw'1, hw'x⟩ ↦ ?_⟩
  ext v
  exact hV.eq_of_sum_eq_sum (hw'1.trans hwv1.symm) (hw'x.trans hwvx.symm) v (Finset.mem_univ v)

/-- In an affinely independent `Finset` `V`, a convex combination of `V` lies in `convexHull ℝ U`
(`U ⊆ V`) if and only if every vertex with positive weight lies in `U`. -/
theorem mem_convexHull_subset_iff_weights {V U : Finset E}
    (hV : AffineIndependent ℝ (Subtype.val : V → E)) (hUV : U ⊆ V) {w : E → ℝ}
    (hw0 : ∀ v ∈ V, 0 ≤ w v) (hw1 : ∑ v ∈ V, w v = 1) :
    ∑ v ∈ V, w v • v ∈ convexHull ℝ (U : Set E) ↔ ∀ v ∈ V, w v ≠ 0 → v ∈ U := by
  classical
  constructor
  · intro hx v hv hv0
    obtain ⟨u, _, hu1, hux⟩ := Finset.mem_convexHull'.mp hx
    let u' : E → ℝ := fun z ↦ if z ∈ U then u z else 0
    have hf : V.filter (· ∈ U) = U := by
      ext z; simp only [Finset.mem_filter]; exact ⟨And.right, fun hz ↦ ⟨hUV hz, hz⟩⟩
    have hu'1 : ∑ z ∈ V, u' z = 1 := by
      rw [← hu1, ← Finset.sum_filter_add_sum_filter_not V (· ∈ U)]
      have h0 : ∑ z ∈ V.filter (· ∉ U), u' z = 0 :=
        Finset.sum_eq_zero fun z hz ↦ by simp [u', (Finset.mem_filter.mp hz).2]
      rw [h0, add_zero, hf]
      exact Finset.sum_congr rfl fun z hz ↦ by simp [u', hz]
    have hu'x : ∑ z ∈ V, u' z • z = ∑ z ∈ V, w z • z := by
      rw [← hux, ← Finset.sum_filter_add_sum_filter_not V (· ∈ U)]
      have h0 : ∑ z ∈ V.filter (· ∉ U), u' z • z = 0 :=
        Finset.sum_eq_zero fun z hz ↦ by simp [u', (Finset.mem_filter.mp hz).2]
      rw [h0, add_zero, hf]
      exact Finset.sum_congr rfl fun z hz ↦ by simp [u', hz]
    have heq := eq_of_affineIndependent_sum_eq_sum hV (hw1.trans hu'1.symm) hu'x.symm v hv
    by_contra hvU
    exact hv0 (by simpa [u', hvU] using heq)
  · intro hsupp
    have hsumU : ∑ v ∈ U, w v = 1 := by
      rw [← hw1, ← Finset.sum_subset hUV fun v hv hvU ↦ not_ne_iff.mp fun h0 ↦ hvU (hsupp v hv h0)]
    have hcombU : ∑ v ∈ U, w v • v = ∑ v ∈ V, w v • v :=
      Finset.sum_subset hUV fun v hv hvU ↦ by
        rw [not_ne_iff.mp fun h0 ↦ hvU (hsupp v hv h0), zero_smul]
    rw [← hcombU]
    exact (convex_convexHull ℝ (U : Set E)).sum_mem (fun v hv ↦ hw0 v (hUV hv)) hsumU
      fun v hv ↦ subset_convexHull ℝ (U : Set E) hv

/-- For any two subsets `U₁, U₂ ⊆ V` of an affinely independent `Finset` `V`, the convex hulls of
`U₁` and `U₂` intersect in `convexHull ℝ ((U₁ : Set E) ∩ (U₂ : Set E))`. -/
theorem convexHull_inter_of_subset_affineIndependent {V U₁ U₂ : Finset E}
    (hV : AffineIndependent ℝ (Subtype.val : V → E)) (h₁ : U₁ ⊆ V) (h₂ : U₂ ⊆ V) :
    convexHull ℝ (U₁ : Set E) ∩ convexHull ℝ (U₂ : Set E) =
      convexHull ℝ ((U₁ : Set E) ∩ (U₂ : Set E)) := by
  classical
  refine Subset.antisymm ?_
    (subset_inter (convexHull_mono inter_subset_left) (convexHull_mono inter_subset_right))
  intro x ⟨hx₁, hx₂⟩
  have hxV : x ∈ convexHull ℝ (V : Set E) := convexHull_mono (Finset.coe_subset.mpr h₁) hx₁
  obtain ⟨w, hw0, hw1, rfl⟩ := Finset.mem_convexHull'.mp hxV
  have hs₁ := (mem_convexHull_subset_iff_weights hV h₁ hw0 hw1).mp hx₁
  have hs₂ := (mem_convexHull_subset_iff_weights hV h₂ hw0 hw1).mp hx₂
  have hmem : ∑ v ∈ V, w v • v ∈ convexHull ℝ ((U₁ ∩ U₂ : Finset E) : Set E) :=
    (mem_convexHull_subset_iff_weights hV (Finset.inter_subset_left.trans h₁) hw0 hw1).mpr
      fun v hv hv0 ↦ Finset.mem_inter.mpr ⟨hs₁ v hv hv0, hs₂ v hv hv0⟩
  simpa [Finset.coe_inter] using hmem

/-- A nonempty affinely independent `Finset` `V` spans a simplex of affine dimension
`V.card - 1`, i.e., `affineDim (convexHull ℝ (V : Set E)) + 1 = V.card`. -/
theorem affineDim_convexHull_of_affineIndependent {V : Finset E} (hVne : V.Nonempty)
    (hV : AffineIndependent ℝ (Subtype.val : V → E)) :
    affineDim (convexHull ℝ (V : Set E)) + 1 = V.card := by
  rw [affineDim_def, ← direction_affineSpan, affineSpan_convexHull, direction_affineSpan]
  have hrange : (V : Set E) = Set.range (Subtype.val : V → E) := by simp
  rw [hrange]
  have : Nonempty V := ⟨⟨hVne.choose, hVne.choose_spec⟩⟩
  simpa [Fintype.card_coe] using hV.finrank_vectorSpan_add_one

end Barycentric

section NormedSimplexFaces

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Complete characterization of exposed faces of the convex hull of an affinely independent
`Finset`: `F` is a face of `convexHull ℝ (V : Set E)` iff `F = convexHull ℝ (U : Set E)` for some
subset `U ⊆ V`. -/
theorem isFace_convexHull_iff_exists_subset {V : Finset E}
    (hV : AffineIndependent ℝ (Subtype.val : V → E)) {F : Set E} :
    IsFace (convexHull ℝ (V : Set E)) F ↔
      ∃ U : Finset E, U ⊆ V ∧ F = convexHull ℝ (U : Set E) := by
  classical
  constructor
  · intro hF
    refine ⟨V.filter (· ∈ F), Finset.filter_subset _ _, Subset.antisymm ?_ ?_⟩
    · rw [show ((V.filter (· ∈ F) : Finset E) : Set E) = (V : Set E) ∩ F from by ext; simp]
      exact fun _ hx ↦ hF.isExtreme.convexHull_inter_subset Subset.rfl ⟨hF.subset hx, hx⟩
    · exact convexHull_min (fun _ hx ↦ (Finset.mem_filter.mp hx).2)
        (hF.convex (convex_convexHull ℝ (V : Set E)))
  · rintro ⟨U, hUV, rfl⟩
    rcases U.eq_empty_or_nonempty with rfl | hUne
    · simpa using isFace_empty (convexHull ℝ (V : Set E))
    obtain ⟨f, hf_eval, hfi, hfj⟩ := hV.exists_continuousAffineMap_apply_affineCombination
    let l : StrongDual ℝ E := -(∑ i : {v : V // v.1 ∉ U}, (f i.1).contLinear)
    have hval (x : E) :
        l x = -(∑ i : {v : V // v.1 ∉ U}, (f i.1 x - f i.1 0)) := by
      simp only [l, neg_apply, FunLike.coe_sum, Finset.sum_apply]
      congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
      simpa [vsub_eq_sub] using (f i.1).contLinear_apply_vsub x 0
    have hle_V : ∀ v ∈ (V : Set E), 0 ≤ ∑ i : {v : V // v.1 ∉ U}, f i.1 v := fun v hv ↦
      Finset.sum_nonneg fun i _ ↦ by
        by_cases h : i.1 = ⟨v, hv⟩
        · rw [h, hfi]; exact zero_le_one
        · rw [hfj i.1 ⟨v, hv⟩ h]
    have hzero_U : ∀ u ∈ (U : Set E), ∑ i : {v : V // v.1 ∉ U}, f i.1 u = 0 := fun u hu ↦
      Finset.sum_eq_zero fun i _ ↦ hfj i.1 ⟨u, hUV hu⟩ fun h ↦ i.2 (h ▸ hu)
    intro _
    refine ⟨l, Subset.antisymm ?_ ?_⟩
    · intro x hxU
      refine ⟨convexHull_mono (Finset.coe_subset.mpr hUV) hxU, fun y hyV ↦ ?_⟩
      have hlin (s t : ℝ) (hst : s + t = 1) (a b : E) (i : {v : V // v.1 ∉ U}) :
          f i.1 (s • a + t • b) = s * f i.1 a + t * f i.1 b := by
        have h := (f i.1).contLinear_apply_vsub (s • a + t • b) 0
        have ha' := (f i.1).contLinear_apply_vsub a 0
        have hb' := (f i.1).contLinear_apply_vsub b 0
        simp only [vsub_eq_sub, sub_zero, map_add, map_smul, smul_eq_mul] at h ha' hb'
        linear_combination -h + s * ha' + t * hb' - f i.1 0 * hst
      have hfx : ∑ i : {v : V // v.1 ∉ U}, f i.1 x = 0 := by
        have hconv : Convex ℝ {z : E | ∑ i : {v : V // v.1 ∉ U}, f i.1 z = 0} := by
          intro a ha b hb s t _ _ hst
          simp only [mem_ofPred_eq] at ha hb ⊢
          simp_rw [hlin s t hst a b]
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ha, hb, mul_zero,
            mul_zero, add_zero]
        exact convexHull_min (fun z hz ↦ hzero_U z hz) hconv hxU
      have hfy : 0 ≤ ∑ i : {v : V // v.1 ∉ U}, f i.1 y := by
        have hconv : Convex ℝ {z : E | 0 ≤ ∑ i : {v : V // v.1 ∉ U}, f i.1 z} := by
          intro a ha b hb s t hs ht hst
          simp only [mem_ofPred_eq] at ha hb ⊢
          simp_rw [hlin s t hst a b]
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
          exact add_nonneg (mul_nonneg hs ha) (mul_nonneg ht hb)
        exact convexHull_min (fun z hz ↦ hle_V z hz) hconv hyV
      have h0sum : ∑ i : {v : V // v.1 ∉ U}, (f i.1 y - f i.1 0) ≥
          ∑ i : {v : V // v.1 ∉ U}, (f i.1 x - f i.1 0) := by
        simp only [Finset.sum_sub_distrib]; linarith
      rw [hval, hval]; linarith
    · rintro y ⟨hyV, hymax⟩
      obtain ⟨u₀, hu₀⟩ := hUne
      have hmax_u₀ := hymax u₀ (subset_convexHull ℝ (V : Set E) (hUV hu₀))
      rw [hval, hval] at hmax_u₀
      have hsum_u₀ : ∑ i : {v : V // v.1 ∉ U}, f i.1 u₀ = 0 := hzero_U u₀ hu₀
      have hsum_y_le : ∑ i : {v : V // v.1 ∉ U}, f i.1 y ≤ 0 := by
        simp only [Finset.sum_sub_distrib] at hmax_u₀; linarith
      obtain ⟨w, hw0, hw1, rfl⟩ := Finset.mem_convexHull'.mp hyV
      let w' : V → ℝ := fun v ↦ w v.1
      have hw'1 : ∑ v : V, w' v = 1 := by
        change ∑ v : V, w v.1 = 1; rw [Finset.sum_coe_sort V w]; exact hw1
      have hw'comb : Finset.univ.affineCombination ℝ (Subtype.val : V → E) w' =
          ∑ v ∈ V, w v • v := by
        rw [Finset.affineCombination_eq_linear_combination _ _ _ hw'1]
        change ∑ v : V, w v.1 • v.1 = _
        rw [Finset.sum_coe_sort V (fun v ↦ w v • v)]
      have hfi_y (i : {v : V // v.1 ∉ U}) : f i.1 (∑ v ∈ V, w v • v) = w i.1.1 := by
        rw [← hw'comb, hf_eval w' hw'1 i.1]
      have hsum_y_ge : 0 ≤ ∑ i : {v : V // v.1 ∉ U}, f i.1 (∑ v ∈ V, w v • v) :=
        Finset.sum_nonneg fun i _ ↦ by rw [hfi_y i]; exact hw0 i.1.1 i.1.2
      have hsum_y_eq : ∑ i : {v : V // v.1 ∉ U}, f i.1 (∑ v ∈ V, w v • v) = 0 :=
        le_antisymm hsum_y_le hsum_y_ge
      refine (mem_convexHull_subset_iff_weights hV hUV hw0 hw1).mpr fun v hv hv0 ↦ ?_
      by_contra hvU
      have hpos : 0 < w v := (hw0 v hv).lt_of_ne' hv0
      have hle_single :
          f ⟨v, hv⟩ (∑ z ∈ V, w z • z) ≤ ∑ i : {z : V // z.1 ∉ U}, f i.1 (∑ z ∈ V, w z • z) :=
        Finset.single_le_sum (f := fun i : {z : V // z.1 ∉ U} ↦ f i.1 (∑ z ∈ V, w z • z))
          (fun i _ ↦ by rw [hfi_y i]; exact hw0 i.1.1 i.1.2)
          (Finset.mem_univ (⟨⟨v, hv⟩, hvU⟩ : {z : V // z.1 ∉ U}))
      rw [hfi_y ⟨⟨v, hv⟩, hvU⟩, hsum_y_eq] at hle_single
      linarith

/-- Barycentric characterization of the intrinsic interior of the convex hull of an affinely
independent `Finset` `V`: a point lies in `intrinsicInterior ℝ (convexHull ℝ (V : Set E))` iff it
is an affine combination of `V` with strictly positive weights. -/
theorem mem_intrinsicInterior_convexHull_finset_iff {V : Finset E}
    (hV : AffineIndependent ℝ (Subtype.val : V → E)) {x : E} :
    x ∈ intrinsicInterior ℝ (convexHull ℝ (V : Set E)) ↔
      ∃ w : V → ℝ, (∀ v : V, 0 < w v) ∧ ∑ v : V, w v = 1 ∧ ∑ v : V, w v • (v : E) = x := by
  have hrange : (V : Set E) = Set.range (Subtype.val : V → E) := by simp
  rw [hrange, hV.mem_intrinsicInterior_convexHull_iff]
  refine exists_congr fun w ↦ and_congr_right fun _ ↦ and_congr_right fun hw1 ↦ ?_
  rw [Finset.affineCombination_eq_linear_combination _ _ _ hw1]

end NormedSimplexFaces

/-! ### 3. Polyhedral subdivision induced by a simplicial subdivision -/

section SimplicialCells

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The finite collection of convex hulls of all nonempty vertex subsets of simplices in `𝒯`. -/
noncomputable def simplicialCells (𝒯 : Finset (Finset E)) : Finset (Set E) :=
  ((𝒯.finite_toSet.biUnion fun V _ ↦
      V.powerset.finite_toSet.image fun U : Finset E ↦ convexHull ℝ (U : Set E)).subset
    (t := {C : Set E | ∃ V ∈ 𝒯, ∃ U : Finset E, U ⊆ V ∧ U.Nonempty ∧
      convexHull ℝ (U : Set E) = C})
    fun _ ⟨V, hV, U, hUV, _, hC⟩ ↦ Set.mem_iUnion₂.mpr
      ⟨V, hV, ⟨U, Finset.mem_powerset.mpr hUV, hC⟩⟩).toFinset

/-- Definitional unfolding of `Convex.simplicialCells`. -/
theorem simplicialCells_def (𝒯 : Finset (Finset E)) :
    simplicialCells 𝒯 =
      ((𝒯.finite_toSet.biUnion fun V _ ↦
          V.powerset.finite_toSet.image fun U : Finset E ↦ convexHull ℝ (U : Set E)).subset
        (t := {C : Set E | ∃ V ∈ 𝒯, ∃ U : Finset E, U ⊆ V ∧ U.Nonempty ∧
          convexHull ℝ (U : Set E) = C})
        fun _ ⟨V, hV, U, hUV, _, hC⟩ ↦ Set.mem_iUnion₂.mpr
          ⟨V, hV, ⟨U, Finset.mem_powerset.mpr hUV, hC⟩⟩).toFinset := rfl

/-- Membership characterization for `Convex.simplicialCells`. -/
@[simp, grind =]
theorem mem_simplicialCells_iff {𝒯 : Finset (Finset E)} {C : Set E} :
    C ∈ simplicialCells 𝒯 ↔
      ∃ V ∈ 𝒯, ∃ U : Finset E, U ⊆ V ∧ U.Nonempty ∧ convexHull ℝ (U : Set E) = C := by
  rw [simplicialCells_def, Set.Finite.mem_toFinset]; rfl

private lemma affineIndependent_of_subset {V U : Finset E}
    (hV : AffineIndependent ℝ (Subtype.val : V → E)) (hUV : U ⊆ V) :
    AffineIndependent ℝ (Subtype.val : U → E) := by
  let emb : U ↪ V := ⟨fun u ↦ ⟨u.1, hUV u.2⟩, fun _ _ h ↦
    Subtype.ext (congrArg (fun z : V ↦ (z : E)) h)⟩
  exact hV.comp_embedding emb

end SimplicialCells

section PolyhedralBridgeNormed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Closing a simplicial subdivision `𝒯` of `Q` under all nonempty vertex subsets of each `V ∈ 𝒯`
produces a polyhedral subdivision of `Q`. -/
theorem IsSimplicialSubdivision.isPolyhedralSubdivision {Q : Set E} {𝒯 : Finset (Finset E)}
    (h𝒯 : IsSimplicialSubdivision Q 𝒯) : IsPolyhedralSubdivision Q (simplicialCells 𝒯) := by
  classical
  refine ⟨fun C hC ↦ ?_, ?_, fun C hC F hF hFne ↦ ?_, fun C₁ h₁ C₂ h₂ ↦ ?_⟩
  · obtain ⟨_, _, U, _, hUne, rfl⟩ := mem_simplicialCells_iff.mp hC
    exact ⟨⟨U, rfl⟩, (Finset.coe_nonempty.mpr hUne).convexHull⟩
  · refine Subset.antisymm (iUnion₂_subset fun C hC ↦ ?_) fun x hxQ ↦ ?_
    · obtain ⟨V, hV, U, hUV, _, rfl⟩ := mem_simplicialCells_iff.mp hC
      exact (convexHull_mono (Finset.coe_subset.mpr hUV)).trans (h𝒯.subset_of_mem hV)
    · obtain ⟨V, hV, hxV⟩ := mem_iUnion₂.mp (h𝒯.biUnion_eq.symm ▸ hxQ)
      exact mem_iUnion₂.mpr ⟨convexHull ℝ (V : Set E),
        mem_simplicialCells_iff.mpr ⟨V, hV, V, Finset.Subset.rfl, h𝒯.nonempty_of_mem hV, rfl⟩,
        hxV⟩
  · obtain ⟨V, hV, U, hUV, _, rfl⟩ := mem_simplicialCells_iff.mp hC
    obtain ⟨U', hU'U, rfl⟩ :=
      (isFace_convexHull_iff_exists_subset
        (affineIndependent_of_subset (h𝒯.affineIndependent_of_mem hV) hUV)).mp hF
    have hU'ne : U'.Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.coe_empty, convexHull_empty] at hFne
      exact hFne.ne_empty rfl
    exact mem_simplicialCells_iff.mpr ⟨V, hV, U', hU'U.trans hUV, hU'ne, rfl⟩
  · obtain ⟨V₁, hV₁, U₁, hU₁V₁, _, rfl⟩ := mem_simplicialCells_iff.mp h₁
    obtain ⟨V₂, hV₂, U₂, hU₂V₂, _, rfl⟩ := mem_simplicialCells_iff.mp h₂
    have hU₁ind := affineIndependent_of_subset (h𝒯.affineIndependent_of_mem hV₁) hU₁V₁
    have hU₂ind := affineIndependent_of_subset (h𝒯.affineIndependent_of_mem hV₂) hU₂V₂
    have hinter_eq :
        convexHull ℝ (U₁ : Set E) ∩ convexHull ℝ (U₂ : Set E) =
          convexHull ℝ ((U₁ ∩ U₂ : Finset E) : Set E) := by
      refine Subset.antisymm ?_ (subset_inter
        (convexHull_mono (Finset.coe_subset.mpr Finset.inter_subset_left))
        (convexHull_mono (Finset.coe_subset.mpr Finset.inter_subset_right)))
      intro x ⟨hx₁, hx₂⟩
      have hxV : x ∈ convexHull ℝ ((V₁ ∩ V₂ : Finset E) : Set E) := by
        rw [Finset.coe_inter, ← h𝒯.convexHull_inter hV₁ hV₂]
        exact ⟨convexHull_mono (Finset.coe_subset.mpr hU₁V₁) hx₁,
          convexHull_mono (Finset.coe_subset.mpr hU₂V₂) hx₂⟩
      have hxU₁V₂ : x ∈ convexHull ℝ ((U₁ ∩ (V₁ ∩ V₂) : Finset E) : Set E) := by
        rw [Finset.coe_inter,
          ← convexHull_inter_of_subset_affineIndependent (h𝒯.affineIndependent_of_mem hV₁)
            hU₁V₁ Finset.inter_subset_left]
        exact ⟨hx₁, hxV⟩
      have hsub : U₁ ∩ (V₁ ∩ V₂) ⊆ V₂ := Finset.inter_subset_right.trans Finset.inter_subset_right
      have hx_all : x ∈ convexHull ℝ (((U₁ ∩ (V₁ ∩ V₂)) ∩ U₂ : Finset E) : Set E) := by
        rw [Finset.coe_inter,
          ← convexHull_inter_of_subset_affineIndependent (h𝒯.affineIndependent_of_mem hV₂)
            hsub hU₂V₂]
        exact ⟨hxU₁V₂, hx₂⟩
      refine convexHull_mono (Finset.coe_subset.mpr fun z hz ↦ ?_) hx_all
      exact Finset.mem_inter.mpr
        ⟨(Finset.mem_inter.mp (Finset.mem_inter.mp hz).1).1, (Finset.mem_inter.mp hz).2⟩
    rw [hinter_eq]
    exact ⟨((isFace_convexHull_iff_exists_subset hU₁ind).mpr
        ⟨U₁ ∩ U₂, Finset.inter_subset_left, rfl⟩),
      ((isFace_convexHull_iff_exists_subset hU₂ind).mpr
        ⟨U₁ ∩ U₂, Finset.inter_subset_right, rfl⟩)⟩

end PolyhedralBridgeNormed

/-! ### 4. Pulling triangulation of nonempty convex polytopes -/

section PullingTriangulation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma isFace_active_row_aux {M : Set E} (g : E →ᴬ[ℝ] ℝ) (hM : ∀ y ∈ M, g y ≤ 0) :
    IsFace M {y ∈ M | g y = 0} := by
  rintro ⟨x₀, hx₀M, hx₀eq⟩; refine ⟨g.contLinear, ?_⟩
  have hval (z : E) : g z = g.contLinear z + g 0 := by
    have := g.contLinear_apply_vsub z 0; simp only [vsub_eq_sub, sub_zero] at this; linarith
  ext y; exact and_congr_right fun hyM ↦
    ⟨fun hgy z hzM ↦ by have := hM z hzM; rw [hval z] at this; rw [hval y] at hgy; linarith,
     fun hmax ↦ by
       have := hM y hyM; have := hmax x₀ hx₀M
       rw [hval x₀] at hx₀eq; rw [hval y] at *; linarith⟩

private lemma mem_of_mem_affineSpan_face {F G : Set E} (hG : IsFace F G) (hGne : G.Nonempty)
    {x : E} (hxF : x ∈ F) (hxA : x ∈ affineSpan ℝ G) : x ∈ G := by
  obtain ⟨l, hl⟩ := hG hGne
  obtain ⟨g₀, hg₀⟩ := hGne
  have hg₀' : g₀ ∈ F ∧ ∀ z ∈ F, l z ≤ l g₀ := by rwa [hl] at hg₀
  have hconst : ∀ y ∈ G, l y = l g₀ := fun y hy ↦ by
    rw [hl] at hy; exact le_antisymm (hg₀'.2 y hy.1) (hy.2 g₀ hg₀'.1)
  have hxeq := AffineMap.eqOn_affineSpan (f := l.toLinearMap.toAffineMap)
    (g := AffineMap.const ℝ E (l g₀)) hconst hxA
  rw [hl]; refine ⟨hxF, fun z hz ↦ ?_⟩
  change l z ≤ l x
  change l x = l g₀ at hxeq
  rw [hxeq]; exact hg₀'.2 z hz

variable [FiniteDimensional ℝ E]

private lemma facet_of_irredundant_row_aux {n : ℕ} {g : Fin n → (E →ᴬ[ℝ] ℝ)} {P : Set E}
    {J : Finset (Fin n)} {j₀ : Fin n} (hj₀ : j₀ ∈ J)
    (hPJ : P = {x | x ∈ affineSpan ℝ P ∧ ∀ j ∈ J, g j x ≤ 0})
    (hp₀_int : ∃ p₀ ∈ P, ∀ j ∈ J, g j p₀ < 0)
    (hz_ex : ∃ z ∈ affineSpan ℝ P, (∀ j ∈ J.erase j₀, g j z ≤ 0) ∧ 0 < g j₀ z) :
    IsFacet P {x ∈ P | g j₀ x = 0} := by
  classical
  obtain ⟨p₀, hp₀P, hp₀_lt⟩ := hp₀_int; obtain ⟨z, hzA, hzerase, hgj₀z_pos⟩ := hz_ex
  have hdenom : 0 < g j₀ z - g j₀ p₀ := by linarith [hp₀_lt j₀ hj₀]
  let t : ℝ := (-g j₀ p₀) / (g j₀ z - g j₀ p₀); let y : E := AffineMap.lineMap p₀ z t
  have ht_pos : 0 < t := div_pos (by linarith [hp₀_lt j₀ hj₀]) hdenom
  have ht_lt1 : t < 1 := by dsimp [t]; rw [div_lt_one hdenom]; linarith
  have hyA : y ∈ affineSpan ℝ P := AffineMap.lineMap_mem t (subset_affineSpan ℝ P hp₀P) hzA
  have hgy (j : Fin n) : g j y = (1 - t) * g j p₀ + t * g j z := by
    change (g j).toAffineMap (AffineMap.lineMap p₀ z t) = _
    rw [AffineMap.apply_lineMap, AffineMap.lineMap_apply_module, smul_eq_mul, smul_eq_mul]; rfl
  have hgy₀ : g j₀ y = 0 := by rw [hgy j₀]; dsimp [t]; field_simp; ring
  have hgy_erase : ∀ j ∈ J.erase j₀, g j y < 0 := fun j hj ↦ by
    rw [hgy j]; linarith [mul_neg_of_pos_of_neg (sub_pos.mpr ht_lt1)
      (hp₀_lt j (Finset.mem_of_mem_erase hj)),
      mul_nonpos_of_nonneg_of_nonpos ht_pos.le (hzerase j hj)]
  have hyP : y ∈ P := by rw [hPJ]; exact ⟨hyA, fun j hj ↦ if h : j = j₀ then h ▸ hgy₀.le
    else (hgy_erase j (Finset.mem_erase.mpr ⟨h, hj⟩)).le⟩
  let L : vectorSpan ℝ P →ₗ[ℝ] ℝ := (g j₀).contLinear.toLinearMap.domRestrict (vectorSpan ℝ P)
  have hL_ne : L ≠ 0 := fun h0 ↦ by
    have hev := LinearMap.congr_fun h0 ⟨z - p₀,
      direction_affineSpan ℝ P ▸ AffineSubspace.vsub_mem_direction hzA (subset_affineSpan ℝ P hp₀P)⟩
    have hdiff : (g j₀).contLinear (z - p₀) = g j₀ z - g j₀ p₀ := (g j₀).contLinear_apply_vsub z p₀
    simp only [L, LinearMap.domRestrict_apply, ContinuousLinearMap.coe_coe,
      LinearMap.zero_apply] at hev; linarith
  have hspanH :
      vectorSpan ℝ {x ∈ P | g j₀ x = 0} = (LinearMap.ker L).map (vectorSpan ℝ P).subtype := by
    refine le_antisymm ?_ ?_
    · rw [vectorSpan_def, Submodule.span_le]; rintro _ ⟨a, haH, b, hbH, rfl⟩
      refine ⟨⟨a - b, vsub_mem_vectorSpan ℝ haH.1 hbH.1⟩, LinearMap.mem_ker.mpr ?_, rfl⟩
      change (g j₀).contLinear (a - b) = 0
      rw [← vsub_eq_sub, (g j₀).contLinear_apply_vsub a b, vsub_eq_sub, haH.2, hbH.2, sub_self]
    · rintro v ⟨⟨v', hv'P⟩, hv'ker, rfl⟩
      change (g j₀).contLinear v' = 0 at hv'ker
      have hev_lt : ∀ᶠ ε : ℝ in 𝓝 (0 : ℝ), ∀ j ∈ J.erase j₀, g j (y + ε • v') < 0 :=
        (Filter.eventually_all_finset (J.erase j₀)).mpr fun j hj ↦
          (((g j).continuous.comp (continuous_const.add
            (continuous_id.smul continuous_const))).continuousAt (x := (0 : ℝ))).eventually_lt
            continuousAt_const (by change g j (y + (0 : ℝ) • v') < 0; rw [zero_smul, add_zero]
                                   exact hgy_erase j hj)
      obtain ⟨ε, hε_pos, hε_lt⟩ := (Filter.Eventually.and (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))
        (hev_lt.filter_mono nhdsWithin_le_nhds)).exists
      have hye_A : y + ε • v' ∈ affineSpan ℝ P := by
        rw [add_comm, ← vadd_eq_add]; exact AffineSubspace.vadd_mem_of_mem_direction
          (Submodule.smul_mem _ ε (direction_affineSpan ℝ P ▸ hv'P)) hyA
      have hye_eq : g j₀ (y + ε • v') = 0 := by
        have := (g j₀).contLinear_apply_vsub (y + ε • v') y
        simp only [vsub_eq_sub, add_sub_cancel_left, map_smul, hv'ker, smul_zero, hgy₀,
          sub_zero] at this; exact this.symm
      have hye_H : y + ε • v' ∈ {x ∈ P | g j₀ x = 0} := ⟨by rw [hPJ]; exact ⟨hye_A, fun j hj ↦
        if h : j = j₀ then h ▸ hye_eq.le else (hε_lt j (Finset.mem_erase.mpr ⟨h, hj⟩)).le⟩, hye_eq⟩
      simpa [add_sub_cancel_left, inv_smul_smul₀ (mem_Ioi.mp hε_pos).ne'] using
        (vectorSpan ℝ {x ∈ P | g j₀ x = 0}).smul_mem ε⁻¹ (vsub_mem_vectorSpan ℝ hye_H ⟨hyP, hgy₀⟩)
  refine ⟨isFace_active_row_aux (g j₀) (fun y hy ↦ by rw [hPJ] at hy; exact hy.2 j₀ hj₀),
    ⟨y, hyP, hgy₀⟩, fun hHP ↦ (hp₀_lt j₀ hj₀).ne (hHP ▸ hp₀P).2, ?_⟩
  rw [affineDim_def, affineDim_def, hspanH,
    Submodule.finrank_map_subtype_eq (vectorSpan ℝ P) (LinearMap.ker L)]
  exact Module.Dual.finrank_ker_add_one_of_ne_zero hL_ne

private lemma exists_irredundant_presentation {P : Set E} (hP : IsPolytope P)
    (hPne : P.Nonempty) :
    ∃ (n : ℕ) (g : Fin n → (E →ᴬ[ℝ] ℝ)) (J : Finset (Fin n)),
      P = {x | x ∈ affineSpan ℝ P ∧ ∀ j ∈ J, g j x ≤ 0} ∧ (∀ x ∈ P, ∀ j ∈ J, g j x ≤ 0) ∧
      (∀ j ∈ J, IsFacet P {x ∈ P | g j x = 0}) ∧
      (∀ H : Set E, IsFace P H → H.Nonempty →
        H = {x ∈ P | ∀ j ∈ J, (∀ y ∈ H, g j y = 0) → g j x = 0}) := by
  classical
  obtain ⟨n, g, hPeq⟩ := TauCeti.isConvexPolyhedron_iff.mp
    (isCompactPolyhedron_iff_nonempty_and_isPolytope.mpr ⟨hPne, hP⟩).isConvexPolyhedron
  let I : Finset (Fin n) := Finset.univ.filter fun j ↦ ∃ p ∈ P, g j p < 0
  have hP_I : P = {x | x ∈ affineSpan ℝ P ∧ ∀ j ∈ I, g j x ≤ 0} := by
    ext x; simp only [mem_ofPred_eq]
    refine ⟨fun hxP ↦ ⟨subset_affineSpan ℝ P hxP, fun j _ ↦ by rw [hPeq] at hxP; exact hxP j⟩,
      fun ⟨hxA, hI⟩ ↦ ?_⟩
    rw [hPeq]; intro j
    exact if hj : j ∈ I then hI j hj else le_of_eq (AffineMap.eqOn_affineSpan
      (f := (g j).toAffineMap) (g := (0 : E →ᵃ[ℝ] ℝ)) (fun p hp ↦ le_antisymm
        (by rw [hPeq] at hp; exact hp j) (not_lt.mp fun hlt ↦
          hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, p, hp, hlt⟩))) hxA)
  let valid := I.powerset.filter fun J ↦ P = {x | x ∈ affineSpan ℝ P ∧ ∀ j ∈ J, g j x ≤ 0}
  obtain ⟨J, hJvalid, hJmin⟩ := Finset.exists_min_image valid Finset.card
    ⟨I, Finset.mem_filter.mpr ⟨Finset.mem_powerset_self I, hP_I⟩⟩
  have hJI : J ⊆ I := Finset.mem_powerset.mp (Finset.mem_filter.mp hJvalid).1
  have hPJ : P = {x | x ∈ affineSpan ℝ P ∧ ∀ j ∈ J, g j x ≤ 0} := (Finset.mem_filter.mp hJvalid).2
  obtain ⟨p₀, hp₀int⟩ := hPne.intrinsicInterior hP.convex
  have hp₀_lt : ∀ j ∈ J, g j p₀ < 0 := fun j hj ↦ ((TauCeti.mem_intrinsicInterior_iff_forall_lt
    g hPeq).mp hp₀int).2 j (Finset.mem_filter.mp (hJI hj)).2
  have hfacets : ∀ j ∈ J, IsFacet P {x ∈ P | g j x = 0} := fun j₀ hj₀ ↦ by
    have hz_ex : ∃ z ∈ affineSpan ℝ P, (∀ j ∈ J.erase j₀, g j z ≤ 0) ∧ 0 < g j₀ z := by
      by_contra hall; push Not at hall
      have hv : J.erase j₀ ∈ valid := Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr ((Finset.erase_subset j₀ J).trans hJI),
         Subset.antisymm (fun x hx ↦ by rw [hPJ] at hx; exact ⟨hx.1, fun j hj ↦
           hx.2 j (Finset.mem_of_mem_erase hj)⟩) fun x ⟨hxA, hxJ⟩ ↦ by
           rw [hPJ]; exact ⟨hxA, fun j hj ↦ if h : j = j₀ then h ▸ hall x hxA hxJ
             else hxJ j (Finset.mem_erase.mpr ⟨h, hj⟩)⟩⟩
      linarith [hJmin (J.erase j₀) hv, Finset.card_erase_lt_of_mem hj₀]
    exact facet_of_irredundant_row_aux hj₀ hPJ ⟨p₀, intrinsicInterior_subset hp₀int, hp₀_lt⟩ hz_ex
  obtain ⟨q₀, hq₀P⟩ := hPne
  let W : Submodule ℝ E := vectorSpan ℝ P; let m : ℕ := Module.finrank ℝ (E ⧸ W)
  let b : Module.Basis (Fin m) ℝ (E ⧸ W) := Module.finBasis ℝ (E ⧸ W)
  let affRow : Fin m → (E →ᴬ[ℝ] ℝ) := fun k ↦
    let φ := ((b.coord k).comp W.mkQ).toContinuousLinearMap
    φ.toContinuousAffineMap - ContinuousAffineMap.const ℝ E (φ q₀)
  have haffRow_zero (x : E) : x ∈ affineSpan ℝ P ↔ ∀ k : Fin m, affRow k x = 0 := by
    have hvsub : x ∈ affineSpan ℝ P ↔ x - q₀ ∈ W := by
      change x ∈ affineSpan ℝ P ↔ x - q₀ ∈ vectorSpan ℝ P
      rw [← direction_affineSpan (k := ℝ) (s := P), ← vsub_eq_sub]
      exact ⟨fun hx ↦ AffineSubspace.vsub_mem_direction hx (subset_affineSpan ℝ P hq₀P),
        fun hv ↦ by simpa [vsub_vadd] using
          AffineSubspace.vadd_mem_of_mem_direction hv (subset_affineSpan ℝ P hq₀P)⟩
    rw [hvsub, ← W.ker_mkQ, LinearMap.mem_ker]
    refine ⟨fun hmk k ↦ ?_, fun hzero ↦ b.ext_elem fun k ↦ ?_⟩
    · simp only [affRow, ContinuousAffineMap.coe_sub, ContinuousLinearMap.coe_toContinuousAffineMap,
        ContinuousAffineMap.coe_const, Function.const_apply, Pi.sub_apply, sub_eq_zero]
      change b.coord k (W.mkQ x) = b.coord k (W.mkQ q₀)
      have hsub : W.mkQ x = W.mkQ q₀ := sub_eq_zero.mp (by rw [← map_sub, hmk]); rw [hsub]
    · have hk := hzero k; simp only [affRow, ContinuousAffineMap.coe_sub,
        ContinuousLinearMap.coe_toContinuousAffineMap, ContinuousAffineMap.coe_const,
        Function.const_apply, Pi.sub_apply, sub_eq_zero] at hk
      change b.coord k (W.mkQ (x - q₀)) = b.coord k 0
      rw [map_zero, map_sub, map_sub]; exact sub_eq_zero.mpr hk
  let ι := J ⊕ Fin m ⊕ Fin m
  let G : ι → (E →ᴬ[ℝ] ℝ) := Sum.elim (fun j ↦ g j.1) (Sum.elim affRow (fun k ↦ -affRow k))
  have hPG : P = {x | ∀ r : ι, G r x ≤ 0} := by
    rw [hPJ]; ext x; simp only [mem_ofPred_eq]; constructor
    · rintro ⟨hxA, hxJ⟩ (j | k | k)
      exacts [hxJ j.1 j.2, ((haffRow_zero x).mp hxA k).le, by simp [G, (haffRow_zero x).mp hxA k]]
    · intro hr; refine ⟨(haffRow_zero x).mpr fun k ↦ le_antisymm (hr (Sum.inr (Sum.inl k)))
        (by simpa [G] using hr (Sum.inr (Sum.inr k))), fun j hj ↦ hr (Sum.inl ⟨j, hj⟩)⟩
  refine ⟨n, g, J, hPJ, fun x hx j _ ↦ by rw [hPJ] at hx; exact hx.2 j ‹_›, hfacets,
    fun H hH hHne ↦ ?_⟩
  nth_rw 1 [isFace_eq_inter_tight_defining G hPG hH hHne]
  ext x; simp only [mem_ofPred_eq]
  refine and_congr_right fun hxP ↦
    ⟨fun h j hj hall ↦ h (Sum.inl ⟨j, hj⟩) hall, fun h ↦ ?_⟩
  rintro (j | k | k) hall
  · exact h j.1 j.2 hall
  · exact (haffRow_zero x).mp (subset_affineSpan ℝ P hxP) k
  · simp [G, (haffRow_zero x).mp (subset_affineSpan ℝ P hxP) k]

private lemma exists_isFacet_superset_notMem {P H : Set E} (hP : IsPolytope P)
    (hH : IsFace P H) (hHne : H.Nonempty) {v₀ : E} (hv₀P : v₀ ∈ P) (hv₀H : v₀ ∉ H) :
    ∃ G : Set E, IsFacet P G ∧ H ⊆ G ∧ v₀ ∉ G := by
  obtain ⟨n, g, J, _, _, hfacets, htight⟩ := exists_irredundant_presentation hP ⟨v₀, hv₀P⟩
  by_contra hnone; push Not at hnone; apply hv₀H
  rw [htight H hH hHne]; refine ⟨hv₀P, fun j hj hall ↦ ?_⟩; by_contra hne0
  exact hne0 (hnone {x ∈ P | g j x = 0} (hfacets j hj) (fun y hy ↦ ⟨hH.subset hy, hall y hy⟩)).2

private lemma exists_ray_exit_facet {P : Set E} (hP : IsPolytope P) {v₀ x : E}
    (hv₀P : v₀ ∈ P) (hxP : x ∈ P) (hxne : x ≠ v₀) :
    ∃ G : Set E, IsFacet P G ∧ v₀ ∉ G ∧ ∃ y ∈ G, x ∈ segment ℝ v₀ y := by
  classical
  obtain ⟨n, g, J, hPJ, hleP, hfacets, -⟩ := exists_irredundant_presentation hP ⟨v₀, hv₀P⟩
  let r : ℝ → E := fun t ↦ AffineMap.lineMap v₀ x t
  have hrA (t : ℝ) : r t ∈ affineSpan ℝ P :=
    AffineMap.lineMap_mem t (subset_affineSpan ℝ P hv₀P) (subset_affineSpan ℝ P hxP)
  have hr_eval (j : Fin n) (t : ℝ) : g j (r t) = g j v₀ + t * (g j x - g j v₀) := by
    rw [show r t = AffineMap.lineMap v₀ x t from rfl, ContinuousAffineMap.apply_lineMap,
      AffineMap.lineMap_apply_ring']; ring
  obtain ⟨t_out, ht_gt1, ht_not⟩ : ∃ t > (1 : ℝ), r t ∉ P := by
    by_contra hall; push Not at hall
    obtain ⟨R, hR⟩ := Metric.isBounded_iff_subset_closedBall (c := (0 : E)).mp hP.isBounded
    have hpos : 0 < ‖x - v₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxne)
    let t : ℝ := max 2 ((max R 0 + ‖v₀‖ + 1) / ‖x - v₀‖)
    have ht1 : 1 < t := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
    have hbd : ‖r t‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR (hall t ht1)
    have hrt : r t = v₀ + t • (x - v₀) := by simp [r, AffineMap.lineMap_apply_module]; module
    have htri : ‖t • (x - v₀)‖ ≤ ‖r t‖ + ‖v₀‖ := by
      rw [hrt]; simpa [add_sub_cancel_left] using norm_sub_le (v₀ + t • (x - v₀)) v₀
    have htv : ‖t • (x - v₀)‖ = t * ‖x - v₀‖ := by
      rw [norm_smul, Real.norm_of_nonneg (by linarith)]
    have hle : max R 0 + ‖v₀‖ + 1 ≤ t * ‖x - v₀‖ := by
      rw [← div_le_iff₀ hpos]; exact le_max_right _ _
    linarith [le_max_left R 0]
  let Jplus : Finset (Fin n) := J.filter fun j ↦ g j v₀ < g j x
  have hJplus_ne : Jplus.Nonempty := by
    by_contra hE; rw [Finset.not_nonempty_iff_eq_empty] at hE
    apply ht_not; rw [hPJ]; refine ⟨hrA t_out, fun j hj ↦ ?_⟩
    have hnot : g j x ≤ g j v₀ := not_lt.mp fun hlt ↦ by
      have : j ∈ Jplus := Finset.mem_filter.mpr ⟨hj, hlt⟩; rw [hE] at this; simp at this
    rw [hr_eval j t_out]; nlinarith [hleP v₀ hv₀P j hj]
  let exitT : Fin n → ℝ := fun j ↦ (-g j v₀) / (g j x - g j v₀)
  obtain ⟨j₀, hj₀, hj₀_min⟩ := Finset.exists_min_image Jplus exitT hJplus_ne
  have hj₀J : j₀ ∈ J := (Finset.mem_filter.mp hj₀).1
  have hj₀_lt : g j₀ v₀ < g j₀ x := (Finset.mem_filter.mp hj₀).2
  have hv₀_neg : g j₀ v₀ < 0 := lt_of_lt_of_le hj₀_lt (hleP x hxP j₀ hj₀J)
  set T : ℝ := exitT j₀
  have hT_ge1 : 1 ≤ T := by
    dsimp [T, exitT]; rw [le_div_iff₀ (sub_pos.mpr hj₀_lt)]; linarith [hleP x hxP j₀ hj₀J]
  have hyP : r T ∈ P := by
    rw [hPJ]; refine ⟨hrA T, fun j hj ↦ ?_⟩; rw [hr_eval j T]
    by_cases hjp : j ∈ Jplus
    · have hmul : T * (g j x - g j v₀) ≤ -g j v₀ := by
        have := hj₀_min j hjp; dsimp [exitT] at this
        rwa [le_div_iff₀ (sub_pos.mpr (Finset.mem_filter.mp hjp).2)] at this
      linarith
    · have hle : g j x ≤ g j v₀ := not_lt.mp fun hlt ↦ hjp (Finset.mem_filter.mpr ⟨hj, hlt⟩)
      nlinarith [hleP v₀ hv₀P j hj]
  have hy₀ : g j₀ (r T) = 0 := by rw [hr_eval j₀ T]; dsimp [T, exitT]; field_simp; ring
  refine ⟨{z ∈ P | g j₀ z = 0}, hfacets j₀ hj₀J, fun hv₀G ↦ hv₀_neg.ne hv₀G.2,
    r T, ⟨hyP, hy₀⟩, 1 - T⁻¹, T⁻¹, sub_nonneg.mpr (inv_le_one_of_one_le₀ hT_ge1),
    (inv_pos.mpr (by linarith)).le, sub_add_cancel 1 T⁻¹, ?_⟩
  have hTne : T ≠ 0 := by linarith
  calc (1 - T⁻¹) • v₀ + T⁻¹ • r T = (1 - T⁻¹) • v₀ + T⁻¹ • (v₀ + T • (x - v₀)) := by
        simp [r, AffineMap.lineMap_apply_module]; module
    _ = v₀ + (T⁻¹ * T) • (x - v₀) := by module
    _ = x := by rw [inv_mul_cancel₀ hTne, one_smul]; abel

private noncomputable def vertexRank {Q : Set E} (hQ : IsPolytope Q) (x : E) : ℕ :=
  let _ := Classical.decPred (· ∈ hQ.extremePoints_finite.toFinset)
  if hx : x ∈ hQ.extremePoints_finite.toFinset then
    (hQ.extremePoints_finite.toFinset.equivFin ⟨x, hx⟩).1 else 0

omit [FiniteDimensional ℝ E] in
private lemma vertexRank_injOn {Q : Set E} (hQ : IsPolytope Q) :
    Set.InjOn (vertexRank hQ) (Q.extremePoints ℝ) := fun x hx y hy heq ↦ by
  classical
  let S := hQ.extremePoints_finite.toFinset
  have hxS : x ∈ S := hQ.extremePoints_finite.mem_toFinset.mpr hx
  have hyS : y ∈ S := hQ.extremePoints_finite.mem_toFinset.mpr hy
  have h1 : vertexRank hQ x = (S.equivFin ⟨x, hxS⟩).1 := by
    dsimp [vertexRank]; split_ifs with h <;> [rfl; exact (h hxS).elim]
  have h2 : vertexRank hQ y = (S.equivFin ⟨y, hyS⟩).1 := by
    dsimp [vertexRank]; split_ifs with h <;> [rfl; exact (h hyS).elim]
  rw [h1, h2] at heq; exact congrArg Subtype.val (S.equivFin.injective (Fin.ext heq))

private noncomputable def pullMinVertex {Q : Set E} (hQ : IsPolytope Q) (F : Set E) : E :=
  let _ := Classical.decPred (· ∈ F)
  let S := hQ.extremePoints_finite.toFinset.filter (· ∈ F)
  if hS : S.Nonempty then (Finset.exists_min_image S (vertexRank hQ) hS).choose else 0

omit [FiniteDimensional ℝ E] in
private lemma pullMinVertex_mem {Q F : Set E} (hQ : IsPolytope Q) (hF : IsFace Q F)
    (hFne : F.Nonempty) : pullMinVertex hQ F ∈ F.extremePoints ℝ := by
  classical
  let S := hQ.extremePoints_finite.toFinset.filter (· ∈ F)
  have hS_eq : (S : Set E) = F.extremePoints ℝ := by
    rw [hF.extremePoints_eq]; ext x; simp [S, hQ.extremePoints_finite.mem_toFinset]
  have hSne : S.Nonempty := by
    rw [← Finset.coe_nonempty, hS_eq]; by_contra h; rw [Set.not_nonempty_iff_eq_empty] at h
    have hFeq := (hQ.of_isFace hF).convexHull_extremePoints
    rw [h, convexHull_empty] at hFeq; exact hFne.ne_empty hFeq
  dsimp [pullMinVertex]; split_ifs with h
  · rw [← hS_eq]; exact (Finset.exists_min_image S (vertexRank hQ) h).choose_spec.1
  · exact (h hSne).elim

omit [FiniteDimensional ℝ E] in
private lemma pullMinVertex_rank_le {Q F : Set E} (hQ : IsPolytope Q) (hF : IsFace Q F)
    {v : E} (hv : v ∈ F.extremePoints ℝ) :
    vertexRank hQ (pullMinVertex hQ F) ≤ vertexRank hQ v := by
  classical
  let S := hQ.extremePoints_finite.toFinset.filter (· ∈ F)
  have hS_eq : (S : Set E) = F.extremePoints ℝ := by
    rw [hF.extremePoints_eq]; ext x; simp [S, hQ.extremePoints_finite.mem_toFinset]
  have hvS : v ∈ S := by rw [← Finset.mem_coe, hS_eq]; exact hv
  dsimp [pullMinVertex]; split_ifs with h
  · exact (Finset.exists_min_image S (vertexRank hQ) h).choose_spec.2 v hvS
  · exact (h ⟨v, hvS⟩).elim

omit [FiniteDimensional ℝ E] in
private lemma pullMinVertex_eq_of_subset_mem {Q K L : Set E} (hQ : IsPolytope Q)
    (hK : IsFace Q K) (hKne : K.Nonempty) (hL : IsFace Q L) (hLne : L.Nonempty)
    (hLK : L ⊆ K) (hmem : pullMinVertex hQ K ∈ L) :
    pullMinVertex hQ L = pullMinVertex hQ K := by
  have hvK := pullMinVertex_mem hQ hK hKne
  have hvL := pullMinVertex_mem hQ hL hLne
  have hvK_in_L : pullMinVertex hQ K ∈ L.extremePoints ℝ := by
    rw [hL.extremePoints_eq]; exact ⟨(hK.extremePoints_eq ▸ hvK).1, hmem⟩
  have hvL_in_K : pullMinVertex hQ L ∈ K.extremePoints ℝ := by
    rw [hK.extremePoints_eq]; exact ⟨(hL.extremePoints_eq ▸ hvL).1, hLK hvL.1⟩
  exact vertexRank_injOn hQ (hL.extremePoints_eq ▸ hvL).1 (hK.extremePoints_eq ▸ hvK).1
    (le_antisymm (pullMinVertex_rank_le hQ hL hvK_in_L) (pullMinVertex_rank_le hQ hK hvL_in_K))

private noncomputable def pullTriAux {Q : Set E} (hQ : IsPolytope Q) :
    ℕ → Set E → Finset (Finset E)
  | 0, F => { { pullMinVertex hQ F } }
  | d + 1, F =>
    let _ := Classical.decEq E
    let _ := Classical.decEq (Finset E)
    let _ := Classical.propDecidable
    let v₀ := pullMinVertex hQ F
    (hQ.nonemptyFacesFinset.filter fun G ↦ IsFacet F G ∧ v₀ ∉ G).biUnion fun G ↦
      (pullTriAux hQ d G).image (insert v₀)

omit [FiniteDimensional ℝ E] in
private lemma mem_pullTriAux_zero_iff {Q : Set E} (hQ : IsPolytope Q) (F : Set E)
    {V : Finset E} : V ∈ pullTriAux hQ 0 F ↔ V = {pullMinVertex hQ F} := by
  simp [pullTriAux]

private lemma mem_pullTriAux_succ_iff {Q : Set E} (hQ : IsPolytope Q) (d : ℕ)
    {F : Set E} (hF : IsFace Q F) [DecidableEq E] {V : Finset E} :
    V ∈ pullTriAux hQ (d + 1) F ↔
      ∃ G : Set E, IsFacet F G ∧ pullMinVertex hQ F ∉ G ∧
        ∃ U ∈ pullTriAux hQ d G, V = insert (pullMinVertex hQ F) U := by
  classical
  dsimp only [pullTriAux]
  simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_image,
    hQ.mem_nonemptyFacesFinset_iff]
  exact ⟨fun ⟨G, ⟨⟨_, _⟩, hGfac, hv₀G⟩, U, hUG, hV⟩ ↦
      ⟨G, hGfac, hv₀G, U, hUG, by ext z; simp [← hV]⟩,
    fun ⟨G, hGfac, hv₀G, U, hUG, hV⟩ ↦
      ⟨G, ⟨⟨hF.trans hQ hGfac.1, hGfac.2.1⟩, hGfac, hv₀G⟩, U, hUG, by ext z; simp [hV]⟩⟩

private lemma pullTriAux_basic {Q : Set E} (hQ : IsPolytope Q) :
    ∀ d : ℕ, ∀ F : Set E, IsFace Q F → F.Nonempty → affineDim F = d →
      (pullTriAux hQ d F).Nonempty ∧
      (∀ V ∈ pullTriAux hQ d F,
        V.Nonempty ∧ AffineIndependent ℝ (Subtype.val : V → E) ∧
        (V : Set E) ⊆ F.extremePoints ℝ ∧ V.card = d + 1) ∧
      (⋃ V ∈ pullTriAux hQ d F, convexHull ℝ (V : Set E)) = F := by
  classical
  intro d
  induction d with
  | zero =>
    intro F hF hFne hdim0
    have hv₀ := pullMinVertex_mem hQ hF hFne
    have hsub := affineDim_eq_zero_iff_subsingleton.mp hdim0
    have hFeq : F = {pullMinVertex hQ F} := Subset.antisymm
      (fun x hx ↦ mem_singleton_iff.mpr (hsub hx hv₀.1)) (singleton_subset_iff.mpr hv₀.1)
    refine ⟨⟨{pullMinVertex hQ F}, (mem_pullTriAux_zero_iff hQ F).mpr rfl⟩, fun V hV ↦ ?_, ?_⟩
    · rw [mem_pullTriAux_zero_iff] at hV; subst hV
      exact ⟨Finset.singleton_nonempty _, affineIndependent_of_subsingleton ℝ _,
        by simpa using hv₀, by simp⟩
    · conv_rhs => rw [hFeq]
      ext z
      simp only [mem_iUnion, mem_pullTriAux_zero_iff, exists_prop]
      exact ⟨fun ⟨V, hV, hzV⟩ ↦ by simpa [hV] using hzV,
        fun hz ↦ ⟨{pullMinVertex hQ F}, rfl, by simpa using hz⟩⟩
  | succ d ih =>
    intro F hF hFne hdim
    set v₀ := pullMinVertex hQ F
    have hv₀_ext : v₀ ∈ F.extremePoints ℝ := pullMinVertex_mem hQ hF hFne
    have hv₀F : v₀ ∈ F := hv₀_ext.1
    have hFpoly : IsPolytope F := hQ.of_isFace hF
    have hprops : ∀ V ∈ pullTriAux hQ (d + 1) F,
        V.Nonempty ∧ AffineIndependent ℝ (Subtype.val : V → E) ∧
        (V : Set E) ⊆ F.extremePoints ℝ ∧ V.card = (d + 1) + 1 := by
      intro V hV
      obtain ⟨G, hGfac, hv₀G, U, hUG, rfl⟩ := (mem_pullTriAux_succ_iff hQ d hF).mp hV
      have hGdim : affineDim G = d := by have := hGfac.2.2.2; omega
      obtain ⟨_, hUind, hUext, hUcard⟩ := (ih G (hF.trans hQ hGfac.1) hGfac.2.1 hGdim).2.1 U hUG
      have hUsubG : (U : Set E) ⊆ G := hUext.trans extremePoints_subset
      have hv₀_not_spanU : v₀ ∉ affineSpan ℝ (U : Set E) := fun hmem ↦ hv₀G
        (mem_of_mem_affineSpan_face hGfac.1 hGfac.2.1 hv₀F (affineSpan_mono ℝ hUsubG hmem))
      have hv₀_not_U : v₀ ∉ U := fun hmem ↦ hv₀G (hUsubG hmem)
      have h_ins_ind : AffineIndependent ℝ (Subtype.val : ↥(insert v₀ U) → E) := by
        have h1 : AffineIndepOn ℝ id ((insert v₀ U : Finset E) : Set E) := by
          rw [Finset.coe_insert]
          exact ((affineIndependent_subtype_iff ℝ).mp hUind).id_insert hv₀_not_spanU
        exact (affineIndependent_subtype_iff ℝ).mpr h1
      refine ⟨Finset.insert_nonempty _ _, h_ins_ind, fun x hx ↦ ?_, by
        rw [Finset.card_insert_of_notMem hv₀_not_U, hUcard]⟩
      rcases Finset.mem_insert.mp (Finset.mem_coe.mp hx) with rfl | hxU
      · exact hv₀_ext
      · exact (hGfac.1.extremePoints_eq ▸ hUext hxU).1
    have hcover : (⋃ V ∈ pullTriAux hQ (d + 1) F, convexHull ℝ (V : Set E)) = F := by
      refine Subset.antisymm (iUnion₂_subset fun V hV ↦
        convexHull_min ((hprops V hV).2.2.1.trans extremePoints_subset) (hF.convex hQ.convex))
        fun x hxF ↦ ?_
      have hexists_ray (z : E) (hzF : z ∈ F) (hzne : z ≠ v₀) :
          ∃ V ∈ pullTriAux hQ (d + 1) F, z ∈ convexHull ℝ (V : Set E) := by
        obtain ⟨G, hGfac, hv₀G, y, hyG, hzy⟩ := exists_ray_exit_facet hFpoly hv₀F hzF hzne
        have hGdim : affineDim G = d := by have := hGfac.2.2.2; omega
        obtain ⟨U, hUG, hyU⟩ := mem_iUnion₂.mp
          (((ih G (hF.trans hQ hGfac.1) hGfac.2.1 hGdim).2.2).symm ▸ hyG)
        refine ⟨insert v₀ U, (mem_pullTriAux_succ_iff hQ d hF).mpr ⟨G, hGfac, hv₀G, U, hUG, rfl⟩,
          ?_⟩
        rw [Finset.coe_insert]
        exact (convex_convexHull ℝ _).segment_subset (subset_convexHull ℝ _ (mem_insert _ _))
          (convexHull_mono (subset_insert _ _) hyU) hzy
      by_cases hxv : x = v₀
      · have hnot_sub : ¬ F.Subsingleton := by rw [← affineDim_eq_zero_iff_subsingleton]; omega
        obtain ⟨z, hzF, w, hwF, hzw⟩ := Set.not_subsingleton_iff.mp hnot_sub
        obtain ⟨z', hz'F, hz'ne⟩ : ∃ z' ∈ F, z' ≠ v₀ :=
          if hzx : z = v₀ then ⟨w, hwF, fun h ↦ hzw (hzx.trans h.symm)⟩ else ⟨z, hzF, hzx⟩
        obtain ⟨V, hV, -⟩ := hexists_ray z' hz'F hz'ne
        rw [hxv]; exact mem_iUnion₂.mpr ⟨V, hV, subset_convexHull ℝ (V : Set E) <| by
          obtain ⟨G, _, _, U, _, rfl⟩ := (mem_pullTriAux_succ_iff hQ d hF).mp hV
          exact Finset.mem_insert_self _ _⟩
      · obtain ⟨V, hV, hxV⟩ := hexists_ray x hxF hxv
        exact mem_iUnion₂.mpr ⟨V, hV, hxV⟩
    obtain ⟨V, hV, _⟩ := mem_iUnion₂.mp (hcover.symm ▸ hv₀F)
    exact ⟨⟨V, hV⟩, hprops, hcover⟩

private lemma pullTriAux_face_embed {Q : Set E} (hQ : IsPolytope Q) :
    ∀ d : ℕ, ∀ K L : Set E, IsFace Q K → IsFace K L → L.Nonempty → affineDim K = d →
      ∀ T ∈ pullTriAux hQ (affineDim L) L, ∃ U ∈ pullTriAux hQ d K, T ⊆ U := by
  classical
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro K L hK hKL hLne hKdim T hT
    by_cases hLK : L = K
    · subst hLK; rw [hKdim] at hT; exact ⟨T, hT, Finset.Subset.rfl⟩
    have hLdim_lt : affineDim L < d :=
      hKdim ▸ affineDim_lt_of_isFace_ne (hK.convex hQ.convex) hKL hLne hLK
    obtain ⟨m, hm⟩ : ∃ m : ℕ, d = m + 1 := ⟨d - 1, by omega⟩
    subst hm
    have hLfaceQ : IsFace Q L := hK.trans hQ hKL
    set v₀ := pullMinVertex hQ K
    have hv₀_ext : v₀ ∈ K.extremePoints ℝ := pullMinVertex_mem hQ hK ⟨_, hKL.subset hLne.some_mem⟩
    have hKpoly : IsPolytope K := hQ.of_isFace hK
    by_cases hv₀L : v₀ ∈ L
    · have hv₀_eq : pullMinVertex hQ L = v₀ := pullMinVertex_eq_of_subset_mem hQ hK
        ⟨_, hKL.subset hLne.some_mem⟩ hLfaceQ hLne hKL.subset hv₀L
      rcases Nat.eq_zero_or_pos (affineDim L) with hL0 | hLpos
      · rw [hL0, mem_pullTriAux_zero_iff] at hT; subst hT
        obtain ⟨U, hU⟩ := (pullTriAux_basic hQ (m + 1) K hK
          ⟨_, hKL.subset hLne.some_mem⟩ hKdim).1
        obtain ⟨G, _, _, U', _, rfl⟩ := (mem_pullTriAux_succ_iff hQ m hK).mp hU
        exact ⟨insert v₀ U', hU, Finset.singleton_subset_iff.mpr
          (hv₀_eq ▸ Finset.mem_insert_self v₀ U')⟩
      · obtain ⟨l, hl⟩ : ∃ l, affineDim L = l + 1 := ⟨affineDim L - 1, by omega⟩
        rw [hl] at hT
        obtain ⟨H, hHfac, hv₀H, T', hT', rfl⟩ := (mem_pullTriAux_succ_iff hQ l hLfaceQ).mp hT
        rw [hv₀_eq] at hv₀H ⊢
        have hHfaceK := hKL.trans hKpoly hHfac.1
        obtain ⟨G, hGfac, hHG, hv₀G⟩ :=
          exists_isFacet_superset_notMem hKpoly hHfaceK hHfac.2.1 hv₀_ext.1 hv₀H
        have hGdim : affineDim G = m := by have := hGfac.2.2.2; omega
        have hHdim : affineDim H = l := by have := hHfac.2.2.2; omega
        obtain ⟨U', hU'G, hTU'⟩ := ih m (Nat.lt_succ_self m) G H (hK.trans hQ hGfac.1)
          (hHfaceK.mono hGfac.1.subset hHG) hHfac.2.1 hGdim T' (hHdim.symm ▸ hT')
        exact ⟨insert v₀ U', (mem_pullTriAux_succ_iff hQ m hK).mpr ⟨G, hGfac, hv₀G, U', hU'G, rfl⟩,
          Finset.insert_subset_insert v₀ hTU'⟩
    · obtain ⟨G, hGfac, hLG, hv₀G⟩ := exists_isFacet_superset_notMem hKpoly hKL hLne hv₀_ext.1 hv₀L
      have hGdim : affineDim G = m := by have := hGfac.2.2.2; omega
      obtain ⟨U', hU'G, hTU'⟩ := ih m (Nat.lt_succ_self m) G L (hK.trans hQ hGfac.1)
        (hKL.mono hGfac.1.subset hLG) hLne hGdim T hT
      exact ⟨insert v₀ U', (mem_pullTriAux_succ_iff hQ m hK).mpr ⟨G, hGfac, hv₀G, U', hU'G, rfl⟩,
        hTU'.trans (Finset.subset_insert v₀ U')⟩

private lemma pullTriAux_face_restrict {Q : Set E} (hQ : IsPolytope Q) :
    ∀ d : ℕ, ∀ F H : Set E, IsFace Q F → IsFace F H → H.Nonempty → affineDim F = d →
      ∀ S ∈ pullTriAux hQ d F, ((S : Set E) ∩ H).Nonempty →
        ∃ U ∈ pullTriAux hQ (affineDim H) H, (S : Set E) ∩ H ⊆ (U : Set E) := by
  classical
  intro d
  induction d with
  | zero =>
    intro F H hF hFH hHne hFdim S hS hinter
    rw [mem_pullTriAux_zero_iff] at hS; subst hS
    have hsubF := affineDim_eq_zero_iff_subsingleton.mp hFdim
    have hHdim : affineDim H = 0 := by have := affineDim_mono hFH.subset; omega
    have hv₀_eq : pullMinVertex hQ H = pullMinVertex hQ F :=
      hsubF (hFH.subset (pullMinVertex_mem hQ (hF.trans hQ hFH) hHne).1)
        (pullMinVertex_mem hQ hF ⟨_, hFH.subset hHne.some_mem⟩).1
    refine ⟨{pullMinVertex hQ H}, ?_, ?_⟩
    · rw [hHdim, mem_pullTriAux_zero_iff]
    · rw [hv₀_eq]; exact inter_subset_left
  | succ d ih =>
    intro F H hF hFH hHne hFdim S hS hinter
    by_cases hHF : H = F
    · subst hHF; rw [hFdim]; exact ⟨S, hS, inter_subset_left⟩
    obtain ⟨G, hGfac, hv₀G, S', hS'G, rfl⟩ := (mem_pullTriAux_succ_iff hQ d hF).mp hS
    set v₀ := pullMinVertex hQ F
    have hGdim : affineDim G = d := by have := hGfac.2.2.2; omega
    have hGfaceQ : IsFace Q G := hF.trans hQ hGfac.1
    have hHfaceQ : IsFace Q H := hF.trans hQ hFH
    have hS'subG : (S' : Set E) ⊆ G :=
      (pullTriAux_basic hQ d G hGfaceQ hGfac.2.1 hGdim).2.1 S' hS'G
        |>.2.2.1.trans extremePoints_subset
    by_cases hv₀H : v₀ ∈ H
    · have hv₀_eq : pullMinVertex hQ H = v₀ := pullMinVertex_eq_of_subset_mem hQ hF
        ⟨_, hFH.subset hHne.some_mem⟩ hHfaceQ hHne hFH.subset hv₀H
      rcases Nat.eq_zero_or_pos (affineDim H) with hH0 | hHpos
      · refine ⟨{pullMinVertex hQ H}, by rw [hH0, mem_pullTriAux_zero_iff], fun x ⟨_, hxH⟩ ↦ ?_⟩
        rw [Finset.coe_singleton, mem_singleton_iff, hv₀_eq]
        exact affineDim_eq_zero_iff_subsingleton.mp hH0 hxH hv₀H
      · obtain ⟨m, hm⟩ : ∃ m, affineDim H = m + 1 := ⟨affineDim H - 1, by omega⟩
        have get_v₀ : ∀ U ∈ pullTriAux hQ (affineDim H) H, v₀ ∈ U := fun U hUH ↦ by
          rw [hm] at hUH
          obtain ⟨_, _, _, _, _, rfl⟩ := (mem_pullTriAux_succ_iff hQ m hHfaceQ).mp hUH
          rw [hv₀_eq]; exact Finset.mem_insert_self _ _
        by_cases hS'H : ((S' : Set E) ∩ H).Nonempty
        · have hGH_ne : (G ∩ H).Nonempty := let ⟨z, hzS', hzH⟩ := hS'H; ⟨z, hS'subG hzS', hzH⟩
          have hGH_F := hGfac.1.inter hFH
          obtain ⟨U', hU'GH, hS'sub⟩ := ih G (G ∩ H) hGfaceQ
            (hGH_F.mono hGfac.1.subset inter_subset_left) hGH_ne hGdim S' hS'G
            (let ⟨z, hzS', hzH⟩ := hS'H; ⟨z, hzS', hS'subG hzS', hzH⟩)
          obtain ⟨U, hUH, hU'U⟩ := pullTriAux_face_embed hQ (affineDim H) H (G ∩ H) hHfaceQ
            (hGH_F.mono hFH.subset inter_subset_right) hGH_ne rfl U' hU'GH
          refine ⟨U, hUH, fun x ⟨hxS, hxH⟩ ↦ ?_⟩
          rcases Finset.mem_insert.mp (Finset.mem_coe.mp hxS) with rfl | hxS'
          · exact get_v₀ U hUH
          · exact hU'U (hS'sub ⟨hxS', hS'subG hxS', hxH⟩)
        · obtain ⟨U, hUH⟩ := (pullTriAux_basic hQ (affineDim H) H hHfaceQ hHne rfl).1
          refine ⟨U, hUH, fun x ⟨hxS, hxH⟩ ↦ ?_⟩
          rcases Finset.mem_insert.mp (Finset.mem_coe.mp hxS) with rfl | hxS'
          · exact get_v₀ U hUH
          · exact False.elim (hS'H ⟨x, hxS', hxH⟩)
    · have hinter' : ((S' : Set E) ∩ (G ∩ H)).Nonempty := by
        obtain ⟨x, hxS, hxH⟩ := hinter
        rcases Finset.mem_insert.mp (Finset.mem_coe.mp hxS) with rfl | hxS'
        · exact False.elim (hv₀H hxH)
        · exact ⟨x, hxS', hS'subG hxS', hxH⟩
      have hGH_ne : (G ∩ H).Nonempty := let ⟨z, _, hz⟩ := hinter'; ⟨z, hz⟩
      have hGH_F := hGfac.1.inter hFH
      obtain ⟨U', hU'GH, hS'sub⟩ := ih G (G ∩ H) hGfaceQ
        (hGH_F.mono hGfac.1.subset inter_subset_left) hGH_ne hGdim S' hS'G hinter'
      obtain ⟨U, hUH, hU'U⟩ := pullTriAux_face_embed hQ (affineDim H) H (G ∩ H) hHfaceQ
        (hGH_F.mono hFH.subset inter_subset_right) hGH_ne rfl U' hU'GH
      refine ⟨U, hUH, fun x ⟨hxS, hxH⟩ ↦ ?_⟩
      rcases Finset.mem_insert.mp (Finset.mem_coe.mp hxS) with rfl | hxS'
      exacts [False.elim (hv₀H hxH), hU'U (hS'sub ⟨hxS', hS'subG hxS', hxH⟩)]

private lemma two_face_coherence_of_single {Q F₁ F₂ : Set E} (hQ : IsPolytope Q)
    (hF₁ : IsFace Q F₁) (hF₁ne : F₁.Nonempty) (hF₂ : IsFace Q F₂) (hF₂ne : F₂.Nonempty)
    (hsingle : ∀ H : Set E, IsFace Q H → H.Nonempty → H = F₁ ∩ F₂ →
      ∀ U₁ ∈ pullTriAux hQ (affineDim H) H, ∀ U₂ ∈ pullTriAux hQ (affineDim H) H,
        convexHull ℝ (U₁ : Set E) ∩ convexHull ℝ (U₂ : Set E) ⊆
          convexHull ℝ ((U₁ : Set E) ∩ (U₂ : Set E))) :
    ∀ V₁ ∈ pullTriAux hQ (affineDim F₁) F₁, ∀ V₂ ∈ pullTriAux hQ (affineDim F₂) F₂,
      convexHull ℝ (V₁ : Set E) ∩ convexHull ℝ (V₂ : Set E) =
        convexHull ℝ ((V₁ : Set E) ∩ (V₂ : Set E)) := by
  classical
  intro V₁ hV₁ V₂ hV₂
  refine Subset.antisymm ?_
    (subset_inter (convexHull_mono inter_subset_left) (convexHull_mono inter_subset_right))
  intro x ⟨hx₁, hx₂⟩
  have hV₁subF₁ : convexHull ℝ (V₁ : Set E) ⊆ F₁ := convexHull_min
    ((pullTriAux_basic hQ (affineDim F₁) F₁ hF₁ hF₁ne rfl).2.1 V₁ hV₁ |>.2.2.1.trans
      extremePoints_subset) (hF₁.convex hQ.convex)
  have hV₂subF₂ : convexHull ℝ (V₂ : Set E) ⊆ F₂ := convexHull_min
    ((pullTriAux_basic hQ (affineDim F₂) F₂ hF₂ hF₂ne rfl).2.1 V₂ hV₂ |>.2.2.1.trans
      extremePoints_subset) (hF₂.convex hQ.convex)
  set H := F₁ ∩ F₂; have hHne : H.Nonempty := ⟨x, hV₁subF₁ hx₁, hV₂subF₂ hx₂⟩
  have hHQ : IsFace Q H := hF₁.inter hF₂
  have hHF₁ : IsFace F₁ H := hHQ.mono hF₁.subset inter_subset_left
  have hHF₂ : IsFace F₂ H := hHQ.mono hF₂.subset inter_subset_right
  have hx₁H := hHF₁.isExtreme.convexHull_inter_subset hV₁subF₁ ⟨hx₁, hV₁subF₁ hx₁, hV₂subF₂ hx₂⟩
  have hx₂H := hHF₂.isExtreme.convexHull_inter_subset hV₂subF₂ ⟨hx₂, hV₁subF₁ hx₁, hV₂subF₂ hx₂⟩
  have hne₁ : ((V₁ : Set E) ∩ H).Nonempty := by_contra fun h ↦ by
    rw [Set.not_nonempty_iff_eq_empty.mp h, convexHull_empty] at hx₁H; exact hx₁H
  have hne₂ : ((V₂ : Set E) ∩ H).Nonempty := by_contra fun h ↦ by
    rw [Set.not_nonempty_iff_eq_empty.mp h, convexHull_empty] at hx₂H; exact hx₂H
  obtain ⟨U₁, hU₁, hV₁U₁⟩ :=
    pullTriAux_face_restrict hQ (affineDim F₁) F₁ H hF₁ hHF₁ hHne rfl V₁ hV₁ hne₁
  obtain ⟨U₂, hU₂, hV₂U₂⟩ :=
    pullTriAux_face_restrict hQ (affineDim F₂) F₂ H hF₂ hHF₂ hHne rfl V₂ hV₂ hne₂
  have hxU₁₂ := hsingle H hHQ hHne rfl U₁ hU₁ U₂ hU₂
    ⟨convexHull_mono hV₁U₁ hx₁H, convexHull_mono hV₂U₂ hx₂H⟩
  have hU₁ind := (pullTriAux_basic hQ (affineDim H) H hHQ hHne rfl).2.1 U₁ hU₁ |>.2.1
  have hU₂ind := (pullTriAux_basic hQ (affineDim H) H hHQ hHne rfl).2.1 U₂ hU₂ |>.2.1
  let A₁ := U₁.filter (· ∈ (V₁ : Set E) ∩ H); let B := U₁ ∩ U₂
  have hA₁ : (A₁ : Set E) = (V₁ : Set E) ∩ H := by
    ext z; simp only [A₁, Finset.coe_filter, mem_ofPred_eq, mem_inter_iff]
    exact ⟨And.right, fun hz ↦ ⟨hV₁U₁ hz, hz⟩⟩
  have hx_V₁U₂ : x ∈ convexHull ℝ ((V₁ : Set E) ∩ (U₂ : Set E)) := by
    have hxB : x ∈ convexHull ℝ ((A₁ : Set E) ∩ (B : Set E)) := by
      rw [← convexHull_inter_of_subset_affineIndependent hU₁ind (Finset.filter_subset _ _)
        Finset.inter_subset_left, hA₁, Finset.coe_inter]; exact ⟨hx₁H, hxU₁₂⟩
    exact convexHull_mono (by rw [hA₁, Finset.coe_inter]; exact fun _ ⟨a, b⟩ ↦ ⟨a.1, b.2⟩) hxB
  let A₂ := U₂.filter (· ∈ (V₂ : Set E) ∩ H); let C := U₂.filter (· ∈ V₁)
  have hA₂ : (A₂ : Set E) = (V₂ : Set E) ∩ H := by
    ext z; simp only [A₂, Finset.coe_filter, mem_ofPred_eq, mem_inter_iff]
    exact ⟨And.right, fun hz ↦ ⟨hV₂U₂ hz, hz⟩⟩
  have hC : (C : Set E) = (V₁ : Set E) ∩ (U₂ : Set E) := by
    ext z; simp only [C, Finset.coe_filter, mem_ofPred_eq, mem_inter_iff]; tauto
  have hx_C₂ : x ∈ convexHull ℝ ((C : Set E) ∩ (A₂ : Set E)) := by
    rw [← convexHull_inter_of_subset_affineIndependent hU₂ind (Finset.filter_subset _ _)
      (Finset.filter_subset _ _), hC, hA₂]; exact ⟨hx_V₁U₂, hx₂H⟩
  exact convexHull_mono (by rw [hC, hA₂]; exact fun _ ⟨a, b⟩ ↦ ⟨a.1, b.1⟩) hx_C₂

omit [FiniteDimensional ℝ E] in
private lemma mem_convexHull_insert_split {v₀ : E} {W : Finset E} {x : E}
    (hx : x ∈ convexHull ℝ (insert v₀ (W : Set E))) (hxne : x ≠ v₀) :
    ∃ t ∈ Ioc (0 : ℝ) 1, ∃ y ∈ convexHull ℝ (W : Set E), x = (1 - t) • v₀ + t • y := by
  classical
  by_cases hv₀W : v₀ ∈ W
  · exact ⟨1, ⟨zero_lt_one, le_rfl⟩, x, (insert_eq_of_mem hv₀W) ▸ hx, by simp⟩
  rw [← Finset.coe_insert, Finset.mem_convexHull'] at hx; obtain ⟨w, hw0, hw1, hwx⟩ := hx
  rw [Finset.sum_insert hv₀W] at hw1 hwx; set t : ℝ := ∑ v ∈ W, w v
  have ht_eq : t = 1 - w v₀ := by linarith
  have ht_pos : 0 < t := (Finset.sum_nonneg fun v hv ↦
    hw0 v (Finset.mem_insert_of_mem hv)).lt_of_ne' fun ht0 ↦ by
      have hw0' := (Finset.sum_eq_zero_iff_of_nonneg fun v hv ↦
        hw0 v (Finset.mem_insert_of_mem hv)).mp ht0
      have hsum0 : ∑ v ∈ W, w v • v = 0 :=
        Finset.sum_eq_zero fun v hv ↦ by rw [hw0' v hv, zero_smul]
      rw [hsum0, add_zero, show w v₀ = 1 by linarith, one_smul] at hwx; exact hxne hwx.symm
  have ht_le1 : t ≤ 1 := by have := hw0 v₀ (Finset.mem_insert_self _ _); linarith
  let y : E := t⁻¹ • ∑ v ∈ W, w v • v
  have hyW : y ∈ convexHull ℝ (W : Set E) := (Finset.mem_convexHull').mpr
    ⟨fun v ↦ t⁻¹ * w v, fun v hv ↦ mul_nonneg (inv_pos.mpr ht_pos).le
      (hw0 v (Finset.mem_insert_of_mem hv)), by rw [← Finset.mul_sum, inv_mul_cancel₀ ht_pos.ne'],
      by simp only [y, Finset.smul_sum, smul_smul]⟩
  refine ⟨t, ⟨ht_pos, ht_le1⟩, y, hyW, ?_⟩
  have hy' : t • y = ∑ v ∈ W, w v • v := by simp [y, smul_smul, mul_inv_cancel₀ ht_pos.ne']
  rw [← hwx, sub_smul, one_smul, hy', ht_eq]; module

private lemma pullTriAux_single_coherence {Q : Set E} (hQ : IsPolytope Q) :
    ∀ d : ℕ, ∀ H : Set E, IsFace Q H → H.Nonempty → affineDim H = d →
      ∀ U₁ ∈ pullTriAux hQ d H, ∀ U₂ ∈ pullTriAux hQ d H,
        convexHull ℝ (U₁ : Set E) ∩ convexHull ℝ (U₂ : Set E) ⊆
          convexHull ℝ ((U₁ : Set E) ∩ (U₂ : Set E)) := by
  classical
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro H hH hHne hHdim U₁ hU₁ U₂ hU₂ x ⟨hx₁, hx₂⟩
    rcases d with _ | d
    · rw [mem_pullTriAux_zero_iff] at hU₁ hU₂; subst hU₁ hU₂; simpa using hx₁
    · set v₀ := pullMinVertex hQ H
      obtain ⟨G₁, hG₁fac, hv₀G₁, W₁, hW₁, rfl⟩ := (mem_pullTriAux_succ_iff hQ d hH).mp hU₁
      obtain ⟨G₂, hG₂fac, hv₀G₂, W₂, hW₂, rfl⟩ := (mem_pullTriAux_succ_iff hQ d hH).mp hU₂
      by_cases hxv₀ : x = v₀
      · subst hxv₀; exact subset_convexHull ℝ _
          ⟨Finset.mem_insert_self _ _, Finset.mem_insert_self _ _⟩
      have hG₁dim : affineDim G₁ = d := by have := hG₁fac.2.2.2; omega
      have hG₂dim : affineDim G₂ = d := by have := hG₂fac.2.2.2; omega
      have hG₁Q : IsFace Q G₁ := hH.trans hQ hG₁fac.1
      have hG₂Q : IsFace Q G₂ := hH.trans hQ hG₂fac.1
      have hW₁sub : convexHull ℝ (W₁ : Set E) ⊆ G₁ := convexHull_min
        ((pullTriAux_basic hQ d G₁ hG₁Q hG₁fac.2.1 hG₁dim).2.1 W₁ hW₁ |>.2.2.1.trans
          extremePoints_subset) (hG₁Q.convex hQ.convex)
      have hW₂sub : convexHull ℝ (W₂ : Set E) ⊆ G₂ := convexHull_min
        ((pullTriAux_basic hQ d G₂ hG₂Q hG₂fac.2.1 hG₂dim).2.1 W₂ hW₂ |>.2.2.1.trans
          extremePoints_subset) (hG₂Q.convex hQ.convex)
      rw [Finset.coe_insert] at hx₁ hx₂
      obtain ⟨t₁, ht₁, y₁, hy₁, hxy₁⟩ := mem_convexHull_insert_split hx₁ hxv₀
      obtain ⟨t₂, ht₂, y₂, hy₂, hxy₂⟩ := mem_convexHull_insert_split hx₂ hxv₀
      have hv₀H : v₀ ∈ H := (pullMinVertex_mem hQ hH hHne).1
      have hy₁G₁ : y₁ ∈ G₁ := hW₁sub hy₁; have hy₂G₂ : y₂ ∈ G₂ := hW₂sub hy₂
      have hy_eq : t₁ = t₂ ∧ y₁ = y₂ := by
        have hcomb : (1 - t₁) • v₀ + t₁ • y₁ = (1 - t₂) • v₀ + t₂ • y₂ := hxy₁.symm.trans hxy₂
        have hstep {a b : ℝ} {Ga Gb : Set E} {xa xb : E} (ha : 0 < a) (hb : 0 < b)
            (hab : a < b) (hGa : IsFace H Ga) (hv₀Gb : v₀ ∉ Gb) (hGb : IsFace H Gb)
            (hxa : xa ∈ Ga) (hxb : xb ∈ Gb)
            (heq : (1 - a) • v₀ + a • xa = (1 - b) • v₀ + b • xb) : False := by
          have hxb_eq : xb = (1 - a / b) • v₀ + (a / b) • xa := by
            have hv : b • (xb - v₀) = a • (xa - v₀) := by
              calc b • (xb - v₀) = ((1 - b) • v₀ + b • xb) - v₀ := by module
                _ = ((1 - a) • v₀ + a • xa) - v₀ := by rw [← heq]
                _ = a • (xa - v₀) := by module
            have hv' := congrArg (b⁻¹ • ·) hv
            rw [smul_smul, inv_mul_cancel₀ hb.ne', one_smul, smul_smul, inv_mul_eq_div] at hv'
            calc xb = v₀ + (xb - v₀) := by abel
              _ = v₀ + (a / b) • (xa - v₀) := by rw [hv']
              _ = (1 - a / b) • v₀ + (a / b) • xa := by module
          exact hv₀Gb (hGb.mem_left_of_open_combo hv₀H (hGa.subset hxa)
            ⟨div_pos ha hb, (div_lt_one hb).mpr hab⟩ (hxb_eq ▸ hxb))
        rcases lt_trichotomy t₁ t₂ with hlt | heq | hgt
        · exact False.elim (hstep ht₁.1 ht₂.1 hlt hG₁fac.1 hv₀G₂ hG₂fac.1 hy₁G₁ hy₂G₂ hcomb)
        · refine ⟨heq, sub_eq_zero.mp ((smul_eq_zero.mp ?_).resolve_left ht₁.1.ne')⟩
          calc t₁ • (y₁ - y₂) = ((1 - t₁) • v₀ + t₁ • y₁) - ((1 - t₂) • v₀ + t₂ • y₂) := by
                rw [heq]; module
            _ = 0 := sub_eq_zero.mpr hcomb
        · exact False.elim (hstep ht₂.1 ht₁.1 hgt hG₂fac.1 hv₀G₁ hG₁fac.1 hy₂G₂ hy₁G₁ hcomb.symm)
      obtain ⟨_, rfl⟩ := hy_eq
      have hG₁₂ : convexHull ℝ (W₁ : Set E) ∩ convexHull ℝ (W₂ : Set E) =
          convexHull ℝ ((W₁ : Set E) ∩ (W₂ : Set E)) := by
        rw [← hG₁dim] at hW₁; rw [← hG₂dim] at hW₂
        exact two_face_coherence_of_single hQ hG₁Q hG₁fac.2.1 hG₂Q hG₂fac.2.1
          (fun L hLQ hLne hLeq ↦ ih (affineDim L) (by
            have hle := affineDim_mono (hLeq ▸ inter_subset_left); rw [hG₁dim] at hle; omega)
            L hLQ hLne rfl) W₁ hW₁ W₂ hW₂
      have hyW : y₁ ∈ convexHull ℝ ((W₁ : Set E) ∩ (W₂ : Set E)) := hG₁₂ ▸ ⟨hy₁, hy₂⟩
      have hsub_inter : insert v₀ ((W₁ : Set E) ∩ (W₂ : Set E)) ⊆
          ((insert v₀ W₁ : Finset E) : Set E) ∩ ((insert v₀ W₂ : Finset E) : Set E) := by
        rintro z (rfl | ⟨hz₁, hz₂⟩)
        exacts [⟨Finset.mem_insert_self _ _, Finset.mem_insert_self _ _⟩,
          ⟨Finset.mem_insert_of_mem hz₁, Finset.mem_insert_of_mem hz₂⟩]
      rw [hxy₁]
      exact convexHull_mono hsub_inter ((convex_convexHull ℝ _)
        (subset_convexHull ℝ _ (Set.mem_insert _ _)) (convexHull_mono (Set.subset_insert _ _) hyW)
        (sub_nonneg.mpr ht₁.2) ht₁.1.le (sub_add_cancel 1 t₁))

/-- **Coherent pulling triangulation of all nonempty faces**: every convex polytope `Q` in a
finite-dimensional real normed space admits a coherent assignment `F ↦ tri F` of simplicial
subdivisions to all nonempty faces `F` of `Q` satisfying:
(1) each `tri F` is a simplicial subdivision of `F` with every simplex having `affineDim F + 1`
    vertices;
(2) face embedding: for any nonempty face `L` of `K` (`IsFace Q K`) and `T ∈ tri L`, `T ⊆ U` for
    some `U ∈ tri K`;
(3) face restriction: for any cell `S ∈ tri F` and nonempty face `H` of `F` meeting `S`,
    `(S : Set E) ∩ H ⊆ (U : Set E)` for some `U ∈ tri H`;
(4) cross-face coherence: any two simplices `V₁ ∈ tri F₁` and `V₂ ∈ tri F₂` (from any two nonempty
    faces `F₁, F₂` of `Q`) satisfy
    `convexHull ℝ (V₁ : Set E) ∩ convexHull ℝ (V₂ : Set E) =
      convexHull ℝ ((V₁ : Set E) ∩ (V₂ : Set E))`. -/
theorem exists_coherent_face_simplicialSubdivisions_of_isPolytope
    {Q : Set E} (hQ : IsPolytope Q) :
    ∃ tri : Set E → Finset (Finset E),
      (∀ F, IsFace Q F → F.Nonempty →
        IsSimplicialSubdivision F (tri F) ∧
        (∀ V ∈ tri F, V.card = affineDim F + 1)) ∧
      (∀ K L, IsFace Q K → IsFace K L → L.Nonempty →
        ∀ T ∈ tri L, ∃ U ∈ tri K, T ⊆ U) ∧
      (∀ F H, IsFace Q F → IsFace F H → H.Nonempty →
        ∀ S ∈ tri F, ((S : Set E) ∩ H).Nonempty →
          ∃ U ∈ tri H, (S : Set E) ∩ H ⊆ (U : Set E)) ∧
      (∀ F₁ F₂, IsFace Q F₁ → F₁.Nonempty → IsFace Q F₂ → F₂.Nonempty →
        ∀ V₁ ∈ tri F₁, ∀ V₂ ∈ tri F₂,
          convexHull ℝ (V₁ : Set E) ∩ convexHull ℝ (V₂ : Set E) =
            convexHull ℝ ((V₁ : Set E) ∩ (V₂ : Set E))) := by
  let tri : Set E → Finset (Finset E) := fun F ↦ pullTriAux hQ (affineDim F) F
  have hcoher : ∀ F₁ F₂, IsFace Q F₁ → F₁.Nonempty → IsFace Q F₂ → F₂.Nonempty →
      ∀ V₁ ∈ tri F₁, ∀ V₂ ∈ tri F₂,
        convexHull ℝ (V₁ : Set E) ∩ convexHull ℝ (V₂ : Set E) =
          convexHull ℝ ((V₁ : Set E) ∩ (V₂ : Set E)) :=
    fun F₁ F₂ hF₁ hF₁ne hF₂ hF₂ne ↦
      two_face_coherence_of_single hQ hF₁ hF₁ne hF₂ hF₂ne
        fun H hHQ hHne _ ↦ pullTriAux_single_coherence hQ (affineDim H) H hHQ hHne rfl
  refine ⟨tri, fun F hF hFne ↦ ?_,
    fun K L hK hKL hLne T hT ↦ pullTriAux_face_embed hQ (affineDim K) K L hK hKL hLne rfl T hT,
    fun F H hF hFH hHne S hS hne ↦
      pullTriAux_face_restrict hQ (affineDim F) F H hF hFH hHne rfl S hS hne,
    hcoher⟩
  obtain ⟨_, hprops, hcov⟩ := pullTriAux_basic hQ (affineDim F) F hF hFne rfl
  refine ⟨⟨fun V hV ↦ let h := hprops V hV; ⟨h.1, h.2.1, h.2.2.1⟩, hcov,
    fun V₁ h₁ V₂ h₂ ↦ hcoher F F hF hFne hF hFne V₁ h₁ V₂ h₂⟩,
    fun V hV ↦ (hprops V hV).2.2.2⟩

/-- **Existence of simplicial subdivisions of polytopes**: every nonempty convex polytope `Q` in a
finite-dimensional real normed space admits a simplicial subdivision `𝒯` into simplices of full
dimension `affineDim Q` (each having `affineDim Q + 1` vertices). -/
theorem exists_simplicialSubdivision_of_isPolytope
    {Q : Set E} (hQ : IsPolytope Q) (hQne : Q.Nonempty) :
    ∃ 𝒯 : Finset (Finset E),
      IsSimplicialSubdivision Q 𝒯 ∧ ∀ V ∈ 𝒯, V.card = affineDim Q + 1 := by
  obtain ⟨tri, hsub, _⟩ := exists_coherent_face_simplicialSubdivisions_of_isPolytope hQ
  exact ⟨tri Q, hsub Q (isFace_self Q) hQne⟩

end PullingTriangulation

/-! ### 5. Non-vacuity positive and negative witnesses on `Fin 2 → ℝ` -/

section Witnesses

private abbrev R2 := Fin 2 → ℝ

private lemma extremePoints_unitSquare_contains :
    let v₀ : R2 := ![0, 0]; let v₁ : R2 := ![1, 0]
    let v₂ : R2 := ![0, 1]; let v₃ : R2 := ![1, 1]
    let Q : Set R2 := {x | 0 ≤ x 0 ∧ x 0 ≤ 1 ∧ 0 ≤ x 1 ∧ x 1 ≤ 1}
    v₀ ∈ Q.extremePoints ℝ ∧ v₁ ∈ Q.extremePoints ℝ ∧
      v₂ ∈ Q.extremePoints ℝ ∧ v₃ ∈ Q.extremePoints ℝ := by
  intro v₀ v₁ v₂ v₃ Q
  have hvQ : v₀ ∈ Q ∧ v₁ ∈ Q ∧ v₂ ∈ Q ∧ v₃ ∈ Q :=
    ⟨by simp [Q, v₀], by simp [Q, v₁], by simp [Q, v₂], by simp [Q, v₃]⟩
  refine ⟨⟨hvQ.1, fun x hx y hy ⟨a, b, ha, hb, hab, hmix⟩ ↦ ?_⟩,
    ⟨hvQ.2.1, fun x hx y hy ⟨a, b, ha, hb, hab, hmix⟩ ↦ ?_⟩,
    ⟨hvQ.2.2.1, fun x hx y hy ⟨a, b, ha, hb, hab, hmix⟩ ↦ ?_⟩,
    ⟨hvQ.2.2.2, fun x hx y hy ⟨a, b, ha, hb, hab, hmix⟩ ↦ ?_⟩⟩ <;>
  · have hx0 := congrFun hmix 0; have hx1 := congrFun hmix 1
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, v₀, v₁, v₂, v₃,
      Matrix.cons_val_zero, Matrix.cons_val_one] at hx0 hx1
    ext i; fin_cases i <;> simp [v₀, v₁, v₂, v₃] <;>
      nlinarith [hx.1, hx.2.1, hx.2.2.1, hx.2.2.2, hy.1, hy.2.1, hy.2.2.1, hy.2.2.2]

private lemma affineIndependent_triple_fin_two {p q r : R2}
    (hdet : (q 0 - p 0) * (r 1 - p 1) - (q 1 - p 1) * (r 0 - p 0) ≠ 0) :
    AffineIndependent ℝ (Subtype.val : ({p, q, r} : Finset R2) → R2) := by
  have h12 : p ≠ q := fun h ↦ hdet (by subst h; simp)
  have h13 : p ≠ r := fun h ↦ hdet (by subst h; simp)
  have h23 : q ≠ r := fun h ↦ hdet (by subst h; ring)
  rw [affineIndependent_iff_of_fintype]; intro w hw hsum i
  let S : Finset R2 := {p, q, r}
  let ip : S := ⟨p, by simp [S]⟩; let iq : S := ⟨q, by simp [S]⟩; let ir : S := ⟨r, by simp [S]⟩
  have huniv : (Finset.univ : Finset S) = {ip, iq, ir} := by
    ext ⟨z, hz⟩; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
      Subtype.ext_iff, ip, iq, ir, true_iff]; simpa [S] using hz
  have hpq : ip ≠ iq := fun h ↦ h12 (congrArg Subtype.val h)
  have hpr : ip ≠ ir := fun h ↦ h13 (congrArg Subtype.val h)
  have hqr : iq ≠ ir := fun h ↦ h23 (congrArg Subtype.val h)
  rw [Finset.univ.weightedVSub_eq_linear_combination hw, huniv,
    Finset.sum_insert (by simp [hpq, hpr]), Finset.sum_pair hqr] at hsum
  rw [huniv, Finset.sum_insert (by simp [hpq, hpr]), Finset.sum_pair hqr] at hw
  have h0 := congrFun hsum 0; have h1 := congrFun hsum 1
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, ip, iq, ir] at h0 h1
  have hq0 : w iq = 0 := (mul_eq_zero.mp (by linear_combination (r 1 - p 1) * h0 -
    (r 0 - p 0) * h1 - ((r 1 - p 1) * p 0 - (r 0 - p 0) * p 1) * hw)).resolve_right hdet
  have hr0 : w ir = 0 := (mul_eq_zero.mp (by linear_combination -(q 1 - p 1) * h0 +
    (q 0 - p 0) * h1 + ((q 1 - p 1) * p 0 - (q 0 - p 0) * p 1) * hw)).resolve_right hdet
  have hp0 : w ip = 0 := by linarith
  have hi : i ∈ ({ip, iq, ir} : Finset S) := huniv ▸ Finset.mem_univ i
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl <;> assumption

private lemma add_smul_mem_convexHull_triple (p q r : R2) (a b c : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (habc : a + b + c = 1) :
    a • p + b • q + c • r ∈ convexHull ℝ ({p, q, r} : Set R2) := by
  have h := (convex_convexHull ℝ ({p, q, r} : Set R2)).sum_mem (t := Finset.univ)
    (w := ![a, b, c]) (z := ![p, q, r]) (fun i _ ↦ by fin_cases i <;> assumption)
    (by simp [Fin.sum_univ_three, habc])
    (fun i _ ↦ subset_convexHull ℝ _ (by fin_cases i <;> simp))
  simpa [Fin.sum_univ_three, add_assoc] using h

/-- Positive witness on `Fin 2 → ℝ`: splitting `[0, 1]²` along the main diagonal `x₀ = x₁` into two
triangles `{(0,0), (1,0), (1,1)}` and `{(0,0), (0,1), (1,1)}` defines a simplicial subdivision. -/
theorem exists_isSimplicialSubdivision_fin_two :
    ∃ (Q : Set (Fin 2 → ℝ)) (𝒯 : Finset (Finset (Fin 2 → ℝ))),
      IsPolytope Q ∧ IsSimplicialSubdivision Q 𝒯 ∧ 𝒯.card = 2 := by
  let v₀ : R2 := ![0, 0]; let v₁ : R2 := ![1, 0]; let v₂ : R2 := ![0, 1]; let v₃ : R2 := ![1, 1]
  let Q : Set R2 := {x | 0 ≤ x 0 ∧ x 0 ≤ 1 ∧ 0 ≤ x 1 ∧ x 1 ≤ 1}
  let T₁ : Finset R2 := {v₀, v₁, v₃}; let T₂ : Finset R2 := {v₀, v₂, v₃}
  let 𝒯 : Finset (Finset R2) := {T₁, T₂}
  have hT₁₂ : T₁ ≠ T₂ := fun h ↦ by
    have hmem : v₁ ∈ T₂ := h ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    simp only [T₂, Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h0 | h0 | h0
    exacts [by have := congrFun h0 0; simp [v₀, v₁] at this,
      by have := congrFun h0 0; simp [v₁, v₂] at this,
      by have := congrFun h0 1; simp [v₁, v₃] at this]
  have hQconv : Convex ℝ Q := fun a ha b hb s t hs ht _ ↦ by
    simp only [Q, mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at ha hb ⊢
    exact ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
  have hT₁_coe : (T₁ : Set R2) = {v₀, v₁, v₃} := by simp [T₁]
  have hT₂_coe : (T₂ : Set R2) = {v₀, v₂, v₃} := by simp [T₂]
  have hT₁Q : convexHull ℝ (T₁ : Set R2) ⊆ Q := hT₁_coe ▸ convexHull_min
    (by rintro z (rfl | rfl | rfl) <;> simp [Q, v₀, v₁, v₃]) hQconv
  have hT₂Q : convexHull ℝ (T₂ : Set R2) ⊆ Q := hT₂_coe ▸ convexHull_min
    (by rintro z (rfl | rfl | rfl) <;> simp [Q, v₀, v₂, v₃]) hQconv
  have hcov : Q ⊆ convexHull ℝ (T₁ : Set R2) ∪ convexHull ℝ (T₂ : Set R2) := fun x hx ↦ by
    by_cases hle : x 1 ≤ x 0
    · left; rw [hT₁_coe, show x = (1 - x 0) • v₀ + (x 0 - x 1) • v₁ + x 1 • v₃ from by
        ext i; fin_cases i <;> simp [v₀, v₁, v₃]]
      exact add_smul_mem_convexHull_triple v₀ v₁ v₃ (1 - x 0) (x 0 - x 1) (x 1)
        (by linarith [hx.2.1]) (by linarith) hx.2.2.1 (by ring)
    · right; rw [hT₂_coe, show x = (1 - x 1) • v₀ + (x 1 - x 0) • v₂ + x 0 • v₃ from by
        ext i; fin_cases i <;> simp [v₀, v₂, v₃]]
      exact add_smul_mem_convexHull_triple v₀ v₂ v₃ (1 - x 1) (x 1 - x 0) (x 0)
        (by linarith [hx.2.2.2]) (by linarith) hx.1 (by ring)
  have hQpoly : IsPolytope Q := ⟨{v₀, v₁, v₂, v₃}, Subset.antisymm
    (convexHull_min (by rw [Finset.coe_insert, Finset.coe_insert, Finset.coe_insert,
      Finset.coe_singleton]; rintro z (rfl | rfl | rfl | rfl) <;> simp [Q, v₀, v₁, v₂, v₃]) hQconv)
    fun x hx ↦ (hcov hx).elim
      (fun h ↦ convexHull_mono (by rw [hT₁_coe]; rintro z (rfl | rfl | rfl) <;> simp) h)
      (fun h ↦ convexHull_mono (by rw [hT₂_coe]; rintro z (rfl | rfl | rfl) <;> simp) h)⟩
  have hinter : convexHull ℝ (T₁ : Set R2) ∩ convexHull ℝ (T₂ : Set R2) =
      convexHull ℝ ((T₁ : Set R2) ∩ (T₂ : Set R2)) := by
    refine Subset.antisymm ?_ (subset_inter
      (convexHull_mono inter_subset_left) (convexHull_mono inter_subset_right))
    intro x ⟨hx₁, hx₂⟩
    have hle₁ : x 1 ≤ x 0 := convexHull_min (t := {y : R2 | y 1 ≤ y 0})
      (fun z hz ↦ by rw [hT₁_coe] at hz; rcases hz with rfl | rfl | rfl <;> simp [v₀, v₁, v₃])
      (fun a ha b hb s t hs ht _ ↦ by
        simp only [mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at ha hb ⊢; nlinarith)
      hx₁
    have hle₂ : x 0 ≤ x 1 := convexHull_min (t := {y : R2 | y 0 ≤ y 1})
      (fun z hz ↦ by rw [hT₂_coe] at hz; rcases hz with rfl | rfl | rfl <;> simp [v₀, v₂, v₃])
      (fun a ha b hb s t hs ht _ ↦ by
        simp only [mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at ha hb ⊢; nlinarith)
      hx₂
    have hxQ := hT₁Q hx₁
    have hseg : x ∈ convexHull ℝ ({v₀, v₃} : Set R2) := by
      rw [convexHull_pair]
      refine ⟨1 - x 0, x 0, by linarith [hxQ.2.1], hxQ.1, by ring, ?_⟩
      ext i; fin_cases i <;> simp [v₀, v₃, le_antisymm hle₂ hle₁]
    exact convexHull_mono (by rintro z (rfl | rfl) <;> simp [T₁, T₂]) hseg
  have hext := extremePoints_unitSquare_contains
  refine ⟨Q, 𝒯, hQpoly, ⟨fun V hV ↦ ?_, ?_, fun V₁ h₁ V₂ h₂ ↦ ?_⟩, Finset.card_pair hT₁₂⟩
  · simp only [𝒯, Finset.mem_insert, Finset.mem_singleton] at hV
    rcases hV with rfl | rfl
    · refine ⟨Finset.insert_nonempty _ _, affineIndependent_triple_fin_two
        (by simp [v₀, v₁, v₃]), ?_⟩
      rw [hT₁_coe]; rintro z (rfl | rfl | rfl) <;> [exact hext.1; exact hext.2.1; exact hext.2.2.2]
    · refine ⟨Finset.insert_nonempty _ _, affineIndependent_triple_fin_two
        (by simp [v₀, v₂, v₃]), ?_⟩
      rw [hT₂_coe]; rintro z (rfl | rfl | rfl) <;>
        [exact hext.1; exact hext.2.2.1; exact hext.2.2.2]
  · simp only [𝒯, Finset.mem_insert, Finset.mem_singleton, iUnion_iUnion_eq_or_left,
      iUnion_iUnion_eq_left]
    exact Subset.antisymm (union_subset hT₁Q hT₂Q) hcov
  · simp only [𝒯, Finset.mem_insert, Finset.mem_singleton] at h₁ h₂
    rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl
    · simp
    · exact hinter
    · rw [inter_comm (convexHull ℝ (T₂ : Set R2)), inter_comm (T₂ : Set R2)]; exact hinter
    · simp

/-- Negative witness on `Fin 2 → ℝ`: two triangles `{(0,0), (2,0), (0,2)}` and
`{(1/2, 1/2), (2,2), (0,2)}` fail the simplicial intersection condition because their hulls meet
at `(1/2, 1/2)` outside `convexHull ℝ (T₁ ∩ T₂) = {(0,2)}`. -/
theorem exists_not_isSimplicialSubdivision_fin_two :
    ∃ (Q : Set (Fin 2 → ℝ)) (𝒯 : Finset (Finset (Fin 2 → ℝ))),
      (∀ V ∈ 𝒯, V.Nonempty ∧ AffineIndependent ℝ (Subtype.val : V → Fin 2 → ℝ) ∧ V.card = 3) ∧
      (⋃ V ∈ 𝒯, convexHull ℝ (V : Set (Fin 2 → ℝ))) = Q ∧
      ¬ IsSimplicialSubdivision Q 𝒯 := by
  let p₀ : R2 := ![0, 0]; let p₁ : R2 := ![2, 0]; let p₂ : R2 := ![0, 2]
  let q₀ : R2 := ![1 / 2, 1 / 2]; let q₁ : R2 := ![2, 2]
  let T₁ : Finset R2 := {p₀, p₁, p₂}; let T₂ : Finset R2 := {q₀, q₁, p₂}
  let 𝒯 : Finset (Finset R2) := {T₁, T₂}
  let Q : Set R2 := convexHull ℝ (T₁ : Set R2) ∪ convexHull ℝ (T₂ : Set R2)
  have hp₀₁ : p₀ ≠ p₁ := fun h ↦ by simpa [p₀, p₁] using congrFun h 0
  have hp₀₂ : p₀ ≠ p₂ := fun h ↦ by simpa [p₀, p₂] using congrFun h 1
  have hp₁₂ : p₁ ≠ p₂ := fun h ↦ by simpa [p₁, p₂] using congrFun h 0
  have hq₀₁ : q₀ ≠ q₁ := fun h ↦ by have := congrFun h 0; simp [q₀, q₁] at this; norm_num at this
  have hq₀₂ : q₀ ≠ p₂ := fun h ↦ by simpa [q₀, p₂] using congrFun h 0
  have hq₁₂ : q₁ ≠ p₂ := fun h ↦ by simpa [q₁, p₂] using congrFun h 0
  refine ⟨Q, 𝒯, fun V hV ↦ ?_, by simp [𝒯, Q], fun hsub ↦ ?_⟩
  · simp only [𝒯, Finset.mem_insert, Finset.mem_singleton] at hV; rcases hV with rfl | rfl
    · exact ⟨Finset.insert_nonempty _ _, affineIndependent_triple_fin_two (by simp [p₀, p₁, p₂]),
        by rw [Finset.card_insert_of_notMem (by simp [hp₀₁, hp₀₂]), Finset.card_pair hp₁₂]⟩
    · exact ⟨Finset.insert_nonempty _ _, affineIndependent_triple_fin_two (by
        simp [q₀, q₁, p₂]; norm_num),
        by rw [Finset.card_insert_of_notMem (by simp [hq₀₁, hq₀₂]), Finset.card_pair hq₁₂]⟩
  · have hinter := hsub.convexHull_inter (Finset.mem_insert_self T₁ {T₂})
      (Finset.mem_insert_of_mem (Finset.mem_singleton_self T₂))
    have hq₀_T₁ : q₀ ∈ convexHull ℝ (T₁ : Set R2) := by
      rw [show (T₁ : Set R2) = {p₀, p₁, p₂} by simp [T₁], show q₀ = (1 / 2 : ℝ) • p₀ +
        (1 / 4 : ℝ) • p₁ + (1 / 4 : ℝ) • p₂ from by
          ext i; fin_cases i <;> simp [p₀, p₁, p₂, q₀] <;> norm_num]
      exact add_smul_mem_convexHull_triple p₀ p₁ p₂ (1 / 2) (1 / 4) (1 / 4)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hT₁₂_sub : (T₁ : Set R2) ∩ (T₂ : Set R2) ⊆ {p₂} := by
      intro z ⟨hz₁, hz₂⟩; simp only [T₁, T₂, Finset.coe_insert, Finset.coe_singleton,
        mem_insert_iff, mem_singleton_iff] at hz₁ hz₂ ⊢
      rcases hz₁ with rfl | rfl | rfl <;> rcases hz₂ with h | h | h
      exacts [False.elim (by have := congrFun h 0; simp [p₀, q₀] at this),
        False.elim (by have := congrFun h 0; simp [p₀, q₁] at this), h,
        False.elim (by have := congrFun h 0; simp [p₁, q₀] at this; norm_num at this),
        False.elim (by have := congrFun h 1; simp [p₁, q₁] at this), h, rfl, rfl, rfl]
    have hmem : q₀ ∈ convexHull ℝ ({p₂} : Set R2) := convexHull_mono hT₁₂_sub
      (hinter ▸ ⟨hq₀_T₁, subset_convexHull ℝ _ (Finset.mem_insert_self _ _)⟩)
    rw [convexHull_singleton, mem_singleton_iff] at hmem
    have := congrFun hmem 0; simp [q₀, p₂] at this

end Witnesses
end Convex
