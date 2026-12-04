module

public import PaperLib.NumericalAnalysis.SimplicialSobolev.TrianglePolyhedron

import PaperLib.Analysis.ConvexPolyhedronSobolev.FacetStratification
import PaperLib.NumericalAnalysis.FiniteElement.PolynomialInverse
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import TauCeti.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Conforming Planar Triangulations, Edge Incidence Dichotomy, and Broken Polynomial Spaces

Develops the combinatorial, topological, and finite-element infrastructure for conforming planar
triangulations $\mathcal{T}_h$ of bounded regular-open domains $\Omega \subset \mathbb{R}^2$:

1. **Regular-open domains, mesh edges, incidence, vertices, mesh size, and shape regularity**:
   `IsRegularOpen`, `meshEdges`, `incidentTriangles`, `boundaryEdges`, `interiorEdges`,
   `relintSegment`, `meshVertices`, `meshSize`, and `IsShapeRegularMesh` with unit-square
   uniform triangulation witnesses.
2. **Edge incidence dichotomy, boundary existence, and dual-graph connectivity**: proof that every
   edge in a conforming triangulation of a bounded regular-open planar domain belongs to `1` or `2`
   triangles, characterization of boundary vs. interior edges by incidence count (`1` vs. `2`),
   opposite unit normals and interior inclusion of open interior edges, exact representation
   $\partial\Omega = \bigcup_{e \in \mathcal{E}_h^{\partial}} e$, nonemptiness of boundary edges via
   the discrete divergence identity, and connectivity of the dual adjacency graph on connected
   domains.
3. **Broken piecewise-polynomial spaces and elementwise integration**: the broken space
   $\mathbb{P}_k(\mathcal{T}_h) \subset L^2(\Omega)$ (`brokenPolySpace`), canonical elementwise
   polynomial extraction `brokenPolyAt`, finite-dimensionality and completeness, elementwise
   Lebesgue integration `setIntegral_openTriangle_sum_eq`, $L^2(\Omega)$ inner product
   decomposition `inner_brokenPolySpace_eq_sum`, and edge-sum decomposition
   `sum_triangleEdge_eq_boundary_add_interior`.

## Main declarations

* Mesh combinatorics & regularity: `IsRegularOpen`, `isRegularOpen_unitSquareOpen`, `meshEdges`,
  `incidentTriangles`, `boundaryEdges`, `interiorEdges`, `relintSegment`, `meshVertices`,
  `meshSize`, `triangleDiam_le_meshSize`, `meshSize_pos`, `meshSize_uniformTriMesh`,
  `IsShapeRegularMesh`, `isShapeRegularMesh_uniformTriMesh`.
* Edge incidence, boundary, & dual connectivity: `card_incidentTriangles_le_two`,
  `mem_boundaryEdges_iff_card_eq_one`, `mem_interiorEdges_iff_card_eq_two`,
  `exists_two_triangles_of_mem_interiorEdges`, `frontier_eq_biUnion_boundaryEdges`,
  `nonempty_boundaryEdges`, `MeshAdj`, `dual_graph_connected`.
* Broken polynomial spaces & integration: `brokenPolySpace`, `brokenPolyAt`, `brokenPolyAt_ae`,
  `brokenPolyAt_unique`, `brokenPolyAt_zero`, `brokenPolyAt_add`, `brokenPolyAt_smul`,
  `finiteDimensional_brokenPolySpace`, `instCompleteSpaceBrokenPolySpace`,
  `setIntegral_openTriangle_sum_eq`, `inner_brokenPolySpace_eq_sum`,
  `sum_triangleEdge_eq_boundary_add_interior`.
-/

public section

noncomputable section

namespace FiniteElement.SimplicialSobolev

open Bornology Filter MeasureTheory Metric Module Set TopologicalSpace
open FiniteElement.TaylorHood
open PaperLib.FiniteElement.TaylorHood
open scoped ENNReal InnerProductSpace RealInnerProductSpace Topology

/-! ### 1. Regular-Open Domains, Mesh Edges, Incidence, Vertices, and Shape Regularity -/

section MeshCombinatorics

/-- A subset `D ⊆ Vec2` is regular-open when `D = interior (closure D)`. -/
def IsRegularOpen (D : Set Vec2) : Prop := D = interior (closure D)

theorem isRegularOpen_def (D : Set Vec2) : IsRegularOpen D ↔ D = interior (closure D) := Iff.rfl

@[simp, grind =]
theorem isRegularOpen_iff (D : Set Vec2) : IsRegularOpen D ↔ D = interior (closure D) := Iff.rfl

theorem IsRegularOpen.isOpen {D : Set Vec2} (hD : IsRegularOpen D) : IsOpen D := by
  rw [hD]; exact isOpen_interior

/-- The open unit square `(0, 1)²` is regular-open in `Vec2`. -/
theorem isRegularOpen_unitSquareOpen : IsRegularOpen unitSquareOpen := by
  rw [isRegularOpen_iff, closure_unitSquareOpen]; refine Subset.antisymm (interior_maximal
    (by rw [← closure_unitSquareOpen]; exact subset_closure) isOpen_unitSquareOpen) fun x hx ↦ ?_
  obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
  have hmem : ∀ a b : ℝ, a ^ 2 + b ^ 2 < r ^ 2 → x + vec2 a b ∈ unitSquareClosed := fun a b h ↦
    interior_subset (hb (by
      simpa [Metric.mem_ball, dist_eq_norm, norm_vec2_sq] using
        (sq_lt_sq₀ (norm_nonneg _) hr.le).mp (by rwa [norm_vec2_sq])))
  have hp0 := (mem_unitSquareClosed_iff _).mp (hmem (r / 2) 0 (by nlinarith))
  have hm0 := (mem_unitSquareClosed_iff _).mp (hmem (-(r / 2)) 0 (by nlinarith))
  have hp1 := (mem_unitSquareClosed_iff _).mp (hmem 0 (r / 2) (by nlinarith))
  have hm1 := (mem_unitSquareClosed_iff _).mp (hmem 0 (-(r / 2)) (by nlinarith))
  simp only [PiLp.add_apply, vec2_zero, vec2_one, add_zero, mem_Icc] at hp0 hm0 hp1 hm1
  exact (mem_unitSquareOpen_iff x).mpr ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- Finite set of all closed edge segments `triangleEdge T i` (`T ∈ mesh`, `i : Fin 3`). -/
def meshEdges (mesh : Finset (Affine.Triangle ℝ Vec2)) : Finset (Set Vec2) := by
  classical exact mesh.biUnion fun T ↦ Finset.univ.image (triangleEdge T)

@[simp, grind =]
theorem mem_meshEdges_iff {mesh : Finset (Affine.Triangle ℝ Vec2)} {e : Set Vec2} :
    e ∈ meshEdges mesh ↔ ∃ T ∈ mesh, ∃ i : Fin 3, triangleEdge T i = e := by
  classical simp [meshEdges]

/-- Finite set of triangles in `mesh` having `e` as one of their three closed edges. -/
def incidentTriangles (mesh : Finset (Affine.Triangle ℝ Vec2)) (e : Set Vec2) :
    Finset (Affine.Triangle ℝ Vec2) := by
  classical exact mesh.filter fun T ↦ ∃ i : Fin 3, triangleEdge T i = e

@[simp, grind =]
theorem mem_incidentTriangles_iff {mesh : Finset (Affine.Triangle ℝ Vec2)} {e : Set Vec2}
    {T : Affine.Triangle ℝ Vec2} :
    T ∈ incidentTriangles mesh e ↔ T ∈ mesh ∧ ∃ i : Fin 3, triangleEdge T i = e := by
  classical simp [incidentTriangles]

theorem incidentTriangles_subset {mesh : Finset (Affine.Triangle ℝ Vec2)} {e : Set Vec2} :
    incidentTriangles mesh e ⊆ mesh := fun _ h ↦ (mem_incidentTriangles_iff.mp h).1

/-- Boundary edges of `mesh` relative to `D ⊆ Vec2`: mesh edges contained in `frontier D`. -/
def boundaryEdges (D : Set Vec2) (mesh : Finset (Affine.Triangle ℝ Vec2)) : Finset (Set Vec2) := by
  classical exact (meshEdges mesh).filter fun e ↦ e ⊆ frontier D

@[simp, grind =]
theorem mem_boundaryEdges_iff {D : Set Vec2} {mesh : Finset (Affine.Triangle ℝ Vec2)}
    {e : Set Vec2} : e ∈ boundaryEdges D mesh ↔ e ∈ meshEdges mesh ∧ e ⊆ frontier D := by
  classical simp [boundaryEdges]

theorem boundaryEdges_subset_meshEdges {D : Set Vec2} {mesh : Finset (Affine.Triangle ℝ Vec2)} :
    boundaryEdges D mesh ⊆ meshEdges mesh := fun _ h ↦ (mem_boundaryEdges_iff.mp h).1

/-- Interior edges of `mesh` relative to `D ⊆ Vec2`: mesh edges not contained in `frontier D`. -/
def interiorEdges (D : Set Vec2) (mesh : Finset (Affine.Triangle ℝ Vec2)) : Finset (Set Vec2) := by
  classical exact meshEdges mesh \ boundaryEdges D mesh

@[simp, grind =]
theorem mem_interiorEdges_iff {D : Set Vec2} {mesh : Finset (Affine.Triangle ℝ Vec2)}
    {e : Set Vec2} :
    e ∈ interiorEdges D mesh ↔ e ∈ meshEdges mesh ∧ ¬ e ⊆ frontier D := by
  classical
  simp only [interiorEdges, Finset.mem_sdiff, mem_boundaryEdges_iff]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun hs ↦ h2 ⟨h1, hs⟩⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, fun ⟨_, hs⟩ ↦ h2 hs⟩⟩

theorem interiorEdges_subset_meshEdges {D : Set Vec2} {mesh : Finset (Affine.Triangle ℝ Vec2)} :
    interiorEdges D mesh ⊆ meshEdges mesh := fun _ h ↦ (mem_interiorEdges_iff.mp h).1

/-- Relative open segment `openSegment ℝ a b = {(1 - t) • a + t • b | 0 < t < 1}` in `Vec2`. -/
def relintSegment (a b : Vec2) : Set Vec2 := openSegment ℝ a b

theorem relintSegment_def (a b : Vec2) : relintSegment a b = openSegment ℝ a b := by rfl

theorem mem_relintSegment_iff {a b x : Vec2} :
    x ∈ relintSegment a b ↔ ∃ t ∈ Ioo (0 : ℝ) 1, (1 - t) • a + t • b = x := by
  rw [relintSegment_def, openSegment_eq_image, Set.mem_image]

theorem relintSegment_symm (a b : Vec2) : relintSegment a b = relintSegment b a :=
  openSegment_symm ℝ a b

theorem relintSegment_subset_segment (a b : Vec2) : relintSegment a b ⊆ segment ℝ a b :=
  openSegment_subset_segment ℝ a b

theorem nonempty_relintSegment (a b : Vec2) : (relintSegment a b).Nonempty :=
  ⟨(1 - (1 / 2 : ℝ)) • a + (1 / 2 : ℝ) • b, mem_relintSegment_iff.mpr ⟨1 / 2, by norm_num, rfl⟩⟩

/-- Finite set of all triangle vertices `T.points i` (`T ∈ mesh`, `i : Fin 3`). -/
def meshVertices (mesh : Finset (Affine.Triangle ℝ Vec2)) : Finset Vec2 := by
  classical exact mesh.biUnion fun T ↦ Finset.univ.image T.points

@[simp, grind =]
theorem mem_meshVertices_iff {mesh : Finset (Affine.Triangle ℝ Vec2)} {v : Vec2} :
    v ∈ meshVertices mesh ↔ ∃ T ∈ mesh, ∃ i : Fin 3, T.points i = v := by
  classical simp [meshVertices]

/-- Mesh size `h = max_{T ∈ mesh} triangleDiam T` of a nonempty finite triangle mesh. -/
def meshSize (mesh : Finset (Affine.Triangle ℝ Vec2)) (hne : mesh.Nonempty) : ℝ :=
  mesh.sup' hne triangleDiam

theorem meshSize_def (mesh : Finset (Affine.Triangle ℝ Vec2)) (hne : mesh.Nonempty) :
    meshSize mesh hne = mesh.sup' hne triangleDiam := by rfl

theorem triangleDiam_le_meshSize {mesh : Finset (Affine.Triangle ℝ Vec2)} (hne : mesh.Nonempty)
    {T : Affine.Triangle ℝ Vec2} (hT : T ∈ mesh) : triangleDiam T ≤ meshSize mesh hne :=
  Finset.le_sup' triangleDiam hT

@[simp, grind =]
theorem meshSize_le_iff {mesh : Finset (Affine.Triangle ℝ Vec2)} (hne : mesh.Nonempty) {h : ℝ} :
    meshSize mesh hne ≤ h ↔ ∀ T ∈ mesh, triangleDiam T ≤ h :=
  Finset.sup'_le_iff hne triangleDiam

theorem meshSize_pos {mesh : Finset (Affine.Triangle ℝ Vec2)} (hne : mesh.Nonempty) :
    0 < meshSize mesh hne :=
  let ⟨T, hT⟩ := hne; (triangleDiam_pos T).trans_le (triangleDiam_le_meshSize ⟨T, hT⟩ hT)

/-- Exact mesh size `h_N = √2 / N` of the uniform `N × N` triangulation of `(0, 1)²`. -/
theorem meshSize_uniformTriMesh (N : ℕ) (hN : 0 < N) :
    meshSize (uniformTriMesh N hN) (uniformTriMesh_nonempty N hN) = Real.sqrt 2 / N := by
  refine le_antisymm ((meshSize_le_iff _).mpr fun T hT ↦ ?_) ?_
  · obtain ⟨i, j, rfl | rfl⟩ := (mem_uniformTriMesh_iff hN).mp hT
    · rw [triangleDiam_def, diam_lowerTri_closedInterior]
    · rw [triangleDiam_def, diam_upperTri_closedInterior]
  · simpa [triangleDiam_def, diam_lowerTri_closedInterior] using
      triangleDiam_le_meshSize (uniformTriMesh_nonempty N hN)
        (lowerTri_mem_uniformTriMesh hN ⟨0, hN⟩ ⟨0, hN⟩)

/-- A triangle mesh is `σ`-shape-regular when every triangle in `mesh` is `σ`-shape-regular. -/
def IsShapeRegularMesh (σ : ℝ) (mesh : Finset (Affine.Triangle ℝ Vec2)) : Prop :=
  ∀ T ∈ mesh, IsShapeRegularTriangle σ T

theorem isShapeRegularMesh_def (σ : ℝ) (mesh : Finset (Affine.Triangle ℝ Vec2)) :
    IsShapeRegularMesh σ mesh ↔ ∀ T ∈ mesh, IsShapeRegularTriangle σ T := Iff.rfl

@[simp, grind =]
theorem isShapeRegularMesh_iff (σ : ℝ) (mesh : Finset (Affine.Triangle ℝ Vec2)) :
    IsShapeRegularMesh σ mesh ↔ ∀ T ∈ mesh, IsShapeRegularTriangle σ T := Iff.rfl

/-- Every uniform `N × N` triangulation of `(0, 1)²` (`N ≥ 1`) is `5`-shape-regular. -/
theorem isShapeRegularMesh_uniformTriMesh (N : ℕ) (hN : 0 < N) :
    IsShapeRegularMesh 5 (uniformTriMesh N hN) :=
  fun _ hT ↦ isShapeRegularTriangle_uniformTriMesh N hN hT

end MeshCombinatorics

/-! ### 2. Edge Incidence Dichotomy, Boundary Existence, and Dual-Graph Connectivity -/

section IncidenceAndConnectivity

private lemma triangle_point_succ_ne_succ_two (T : Affine.Triangle ℝ Vec2) (i : Fin 3) :
    T.points (i + 1) ≠ T.points (i + 2) :=
  T.independent.injective.ne (by fin_cases i <;> decide)

private lemma segment_eq_segment_endpoints {a b c d : Vec2} (hab : a ≠ b)
    (heq : segment ℝ a b = segment ℝ c d) : (c = a ∧ d = b) ∨ (c = b ∧ d = a) := by
  have hpar : ∀ {p q x : Vec2}, x ∈ segment ℝ p q →
      ∃ t ∈ Icc (0 : ℝ) 1, (1 - t) • p + t • q = x := fun hx ↦ by rwa [segment_eq_image] at hx
  obtain ⟨tc, ⟨htc0, htc1⟩, htc⟩ := hpar (heq ▸ left_mem_segment ℝ c d)
  obtain ⟨td, ⟨htd0, htd1⟩, htd⟩ := hpar (heq ▸ right_mem_segment ℝ c d)
  obtain ⟨u, ⟨hu0, hu1⟩, hu⟩ := hpar (heq.symm ▸ left_mem_segment ℝ a b)
  obtain ⟨v, ⟨hv0, hv1⟩, hv⟩ := hpar (heq.symm ▸ right_mem_segment ℝ a b)
  have ha_s : (1 - u) * tc + u * td = 0 := (smul_eq_zero.mp (by
    have h1 : (1 - u) • c + u • d - a = ((1 - u) * tc + u * td) • (b - a) := by
      rw [← htc, ← htd]; module
    rw [hu, sub_self] at h1; exact h1.symm)).resolve_right (sub_ne_zero.mpr hab.symm)
  have hb_s : (1 - v) * (1 - tc) + v * (1 - td) = 0 := (smul_eq_zero.mp (by
    have h1 : (1 - v) • c + v • d - b = ((1 - v) * (1 - tc) + v * (1 - td)) • (a - b) := by
      rw [← htc, ← htd]; module
    rw [hv, sub_self] at h1; exact h1.symm)).resolve_right (sub_ne_zero.mpr hab)
  have ha_c : tc = 0 ∨ td = 0 := by
    have h2 : u * td = 0 := by nlinarith [mul_nonneg (sub_nonneg.mpr hu1) htc0, mul_nonneg hu0 htd0]
    rcases eq_or_ne u 0 with rfl | hu_ne
    · exact Or.inl (by linarith)
    · exact Or.inr ((mul_eq_zero.mp h2).resolve_left hu_ne)
  have hb_c : tc = 1 ∨ td = 1 := by
    have h2 : v * (1 - td) = 0 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hv1) (sub_nonneg.mpr htc1),
        mul_nonneg hv0 (sub_nonneg.mpr htd1)]
    rcases eq_or_ne v 0 with rfl | hv_ne
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith [(mul_eq_zero.mp h2).resolve_left hv_ne])
  rcases ha_c with htc' | htd' <;> rcases hb_c with htc'' | htd''
  · linarith
  · exact Or.inl ⟨by rw [← htc, htc']; module, by rw [← htd, htd'']; module⟩
  · exact Or.inr ⟨by rw [← htc, htc'']; module, by rw [← htd, htd']; module⟩
  · linarith

private lemma relintSegment_eq_of_endpoints {a b c d : Vec2}
    (hend : (c = a ∧ d = b) ∨ (c = b ∧ d = a)) : relintSegment a b = relintSegment c d := by
  rcases hend with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact relintSegment_symm d c

private lemma ortho_unit_eq_or_eq_neg {u ν₁ ν₂ : Vec2} (hu : u ≠ 0)
    (hν₁ : ‖ν₁‖ = 1) (hν₂ : ‖ν₂‖ = 1)
    (ho₁ : ⟪u, ν₁⟫_ℝ = 0) (ho₂ : ⟪u, ν₂⟫_ℝ = 0) : ν₂ = ν₁ ∨ ν₂ = -ν₁ := by
  rw [inner_eq_coord_sum] at ho₁ ho₂; have hdet : ν₁ 0 * ν₂ 1 - ν₂ 0 * ν₁ 1 = 0 := by
    have h0 : u 0 * (ν₁ 0 * ν₂ 1 - ν₂ 0 * ν₁ 1) = 0 := by
      have : u 0 * (ν₁ 0 * ν₂ 1 - ν₂ 0 * ν₁ 1) =
          (u 0 * ν₁ 0 + u 1 * ν₁ 1) * ν₂ 1 - (u 0 * ν₂ 0 + u 1 * ν₂ 1) * ν₁ 1 := by ring
      rw [this, ho₁, ho₂]; ring
    have h1 : u 1 * (ν₁ 0 * ν₂ 1 - ν₂ 0 * ν₁ 1) = 0 := by
      have : u 1 * (ν₁ 0 * ν₂ 1 - ν₂ 0 * ν₁ 1) =
          (u 0 * ν₂ 0 + u 1 * ν₂ 1) * ν₁ 0 - (u 0 * ν₁ 0 + u 1 * ν₁ 1) * ν₂ 0 := by ring
      rw [this, ho₁, ho₂]; ring
    by_cases hu0 : u 0 = 0
    · exact (mul_eq_zero.mp h1).resolve_left fun h ↦ hu (by ext i; fin_cases i <;> simp [hu0, h])
    · exact (mul_eq_zero.mp h0).resolve_left hu0
  have hn₁ : ν₁ 0 ^ 2 + ν₁ 1 ^ 2 = 1 := by simpa [hν₁] using (norm_sq_eq_coord_sum ν₁).symm
  have hn₂ : ν₂ 0 ^ 2 + ν₂ 1 ^ 2 = 1 := by simpa [hν₂] using (norm_sq_eq_coord_sum ν₂).symm
  set c : ℝ := ν₁ 0 * ν₂ 0 + ν₁ 1 * ν₂ 1
  have hc_sq : c ^ 2 = 1 := by
    have hid : c ^ 2 + (ν₁ 0 * ν₂ 1 - ν₂ 0 * ν₁ 1) ^ 2 =
        (ν₁ 0 ^ 2 + ν₁ 1 ^ 2) * (ν₂ 0 ^ 2 + ν₂ 1 ^ 2) := by dsimp only [c]; ring
    rw [hdet, hn₁, hn₂] at hid; linarith
  have hdiff : (ν₂ 0 - c * ν₁ 0) ^ 2 + (ν₂ 1 - c * ν₁ 1) ^ 2 = 0 := by
    have hid : (ν₂ 0 - c * ν₁ 0) ^ 2 + (ν₂ 1 - c * ν₁ 1) ^ 2 =
        (ν₂ 0 ^ 2 + ν₂ 1 ^ 2) + c ^ 2 * (ν₁ 0 ^ 2 + ν₁ 1 ^ 2) - 2 * c * c := by dsimp only [c]; ring
    rw [hn₁, hn₂, hc_sq] at hid; linarith
  have h0 : ν₂ 0 - c * ν₁ 0 = 0 := by nlinarith [sq_nonneg (ν₂ 1 - c * ν₁ 1)]
  have h1 : ν₂ 1 - c * ν₁ 1 = 0 := by nlinarith [sq_nonneg (ν₂ 0 - c * ν₁ 0)]
  rcases sq_eq_one_iff.mp hc_sq with hc | hc <;> [left; right] <;>
    (ext k; fin_cases k <;> simp [sub_eq_zero.mp h0, sub_eq_zero.mp h1, hc])

private lemma relintSegment_bary_weights (T : Affine.Triangle ℝ Vec2) (i : Fin 3) {x : Vec2}
    (hx : x ∈ relintSegment (T.points (i + 1)) (T.points (i + 2))) :
    ∃ w : Fin 3 → ℝ, (∑ j : Fin 3, w j = 1) ∧ Finset.univ.affineCombination ℝ T.points w = x ∧
      w i = 0 ∧ 0 < w (i + 1) ∧ 0 < w (i + 2) := by
  obtain ⟨t, ⟨ht0, ht1⟩, htx⟩ := mem_relintSegment_iff.mp hx
  let w : Fin 3 → ℝ := fun j ↦ if j = i then 0 else if j = i + 1 then 1 - t else t
  have hwi : w i = 0 := by simp [w]
  have hw1 : w (i + 1) = 1 - t := by simp [w, show i + 1 ≠ i by fin_cases i <;> decide]
  have hw2 : w (i + 2) = t := by
    simp [w, show i + 2 ≠ i by fin_cases i <;> decide, show i + 2 ≠ i + 1 by fin_cases i <;> decide]
  have hsum : ∑ j : Fin 3, w j = 1 := by
    rw [Fin.sum_univ_three]; fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceAdd] at hwi hw1 hw2 <;>
      rw [hwi, hw1, hw2] <;> ring
  refine ⟨w, hsum, ?_, hwi, by rw [hw1]; linarith, by rw [hw2]; exact ht0⟩
  rw [Finset.affineCombination_eq_weightedVSubOfPoint_vadd_of_sum_eq_one _ _ _ hsum 0,
    Finset.weightedVSubOfPoint_apply]
  simp only [vsub_eq_sub, sub_zero, vadd_eq_add, add_zero, Fin.sum_univ_three]; fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceAdd] at hwi hw1 hw2 htx <;>
    · rw [hwi, hw1, hw2, ← htx]; module

private lemma inner_triangleNormal_of_mem_relintSegment (T : Affine.Triangle ℝ Vec2) (i : Fin 3)
    {x : Vec2} (hx : x ∈ relintSegment (T.points (i + 1)) (T.points (i + 2))) :
    ⟪x, triangleNormal T i⟫_ℝ = triangleOffset T i ∧
    ∀ j : Fin 3, j ≠ i → ⟪x, triangleNormal T j⟫_ℝ < triangleOffset T j := by
  obtain ⟨w, hw, rfl, hwi, hw1, hw2⟩ := relintSegment_bary_weights T i hx
  refine ⟨by have h := triangleOffset_sub_inner_affineCombination T i hw; rw [hwi, mul_zero] at h
             linarith, fun j hji ↦ ?_⟩
  have h := triangleOffset_sub_inner_affineCombination T j hw
  have hd := div_pos (mul_pos two_pos (triangleArea_pos T)) (triangleEdgeLength_pos T j)
  have hwj : 0 < w j := by
    rcases show j = i + 1 ∨ j = i + 2 by revert hji; fin_cases i <;> fin_cases j <;> decide with
      rfl | rfl
    exacts [hw1, hw2]
  linarith [mul_pos hd hwj]

private lemma exists_ball_lt_other_normals (T : Affine.Triangle ℝ Vec2) (i : Fin 3) {x : Vec2}
    (hx : ∀ j : Fin 3, j ≠ i → ⟪x, triangleNormal T j⟫_ℝ < triangleOffset T j) :
    ∃ r > 0, ∀ y ∈ Metric.ball x r, ∀ j : Fin 3, j ≠ i →
      ⟪y, triangleNormal T j⟫_ℝ < triangleOffset T j := by
  obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.mp
    (isOpen_biInter_finset (s := Finset.univ.erase i) fun j _ ↦
      isOpen_lt (f := fun y : Vec2 ↦ ⟪y, triangleNormal T j⟫_ℝ)
        (g := fun _ : Vec2 ↦ triangleOffset T j)
        (continuous_id.inner continuous_const) continuous_const) x
    (mem_biInter fun j hj ↦ hx j (Finset.ne_of_mem_erase hj))
  exact ⟨r, hr, fun y hy j hji ↦
    mem_iInter₂.mp (hb hy) j (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)⟩

private lemma segment_sdiff_endpoints_eq_relintSegment {a b : Vec2} (hab : a ≠ b) :
    segment ℝ a b \ {a, b} = relintSegment a b := by
  ext x; simp only [Set.mem_sdiff, mem_insert_iff, mem_singleton_iff, not_or, mem_relintSegment_iff]
  rw [segment_eq_image, mem_image]; refine ⟨fun ⟨⟨t, ⟨ht0, ht1⟩, htx⟩, hxa, hxb⟩ ↦
      ⟨t, ⟨lt_of_le_of_ne ht0 (fun h ↦ hxa (by rw [← htx, ← h]; module)),
        lt_of_le_of_ne ht1 (fun h ↦ hxb (by rw [← htx, h]; module))⟩, htx⟩,
    fun ⟨t, ⟨ht0, ht1⟩, htx⟩ ↦ ⟨⟨t, ⟨ht0.le, ht1.le⟩, htx⟩, fun ha ↦ ?_, fun hb ↦ ?_⟩⟩
  · have h1 : t • (b - a) = 0 := by
      have : ((1 - t) • a + t • b) - a = t • (b - a) := by module
      rw [htx, ha, sub_self] at this; exact this.symm
    exact ht0.ne' ((smul_eq_zero.mp h1).resolve_right (sub_ne_zero.mpr hab.symm))
  · have h1 : (1 - t) • (a - b) = 0 := by
      have : ((1 - t) • a + t • b) - b = (1 - t) • (a - b) := by module
      rw [htx, hb, sub_self] at this; exact this.symm
    exact (sub_pos.mpr ht1).ne' ((smul_eq_zero.mp h1).resolve_right (sub_ne_zero.mpr hab))

private lemma exists_triangleEdge_of_points_ne (T : Affine.Triangle ℝ Vec2) {a b : Fin 3}
    (hab : a ≠ b) : ∃ j : Fin 3, segment ℝ (T.points a) (T.points b) = triangleEdge T j := by
  fin_cases a <;> fin_cases b <;> first
    | exact absurd rfl hab
    | exact ⟨2, by rw [triangleEdge_def]; rfl⟩
    | exact ⟨2, by rw [triangleEdge_def, segment_symm]; rfl⟩
    | exact ⟨1, by rw [triangleEdge_def, segment_symm]; rfl⟩
    | exact ⟨1, by rw [triangleEdge_def]; rfl⟩
    | exact ⟨0, by rw [triangleEdge_def]; rfl⟩
    | exact ⟨0, by rw [triangleEdge_def, segment_symm]; rfl⟩

/-- On a regular-open domain `Omega`, every open triangle `openTriangle T` (`T ∈ mesh`) of a
conforming triangulation lies inside `(Omega : Set Vec2)`. -/
theorem openTriangle_subset_of_isConformingTriangulation2D {Omega : Opens Vec2}
    {mesh : Finset (Affine.Triangle ℝ Vec2)}
    (hconf : IsConformingTriangulation2D (Omega : Set Vec2) mesh)
    (hreg : IsRegularOpen (Omega : Set Vec2))
    {T : Affine.Triangle ℝ Vec2} (hT : T ∈ mesh) : openTriangle T ⊆ (Omega : Set Vec2) := by
  have hsub_cl : openTriangle T ⊆ closure (Omega : Set Vec2) := by
    rw [← hconf.1]; exact (openTriangle_subset_closedInterior T).trans (subset_biUnion_of_mem hT)
  rw [hreg]; exact interior_maximal hsub_cl (isOpen_openTriangle T)

/-- Two distinct triangles in a conforming triangulation sharing an edge have opposite outward
unit normals along that edge. -/
theorem opposite_triangleNormal_of_shared_edge {Omega : Opens Vec2}
    {mesh : Finset (Affine.Triangle ℝ Vec2)}
    (hconf : IsConformingTriangulation2D (Omega : Set Vec2) mesh)
    {T₁ T₂ : Affine.Triangle ℝ Vec2} (hT₁ : T₁ ∈ mesh) (hT₂ : T₂ ∈ mesh) (hne : T₁ ≠ T₂)
    {i₁ i₂ : Fin 3} (he : triangleEdge T₁ i₁ = triangleEdge T₂ i₂) :
    triangleNormal T₂ i₂ = -triangleNormal T₁ i₁ := by
  have hab := triangle_point_succ_ne_succ_two T₁ i₁
  have hend := segment_eq_segment_endpoints hab (by simpa [triangleEdge_def] using he)
  have ho₂ : ⟪T₁.points (i₁ + 2) - T₁.points (i₁ + 1), triangleNormal T₂ i₂⟫_ℝ = 0 := by
    rcases hend with ⟨hp1, hp2⟩ | ⟨hp1, hp2⟩
    · rw [← hp1, ← hp2]; exact inner_sub_triangleNormal_eq_zero T₂ i₂
    · rw [← hp1, ← hp2, ← neg_sub, inner_neg_left, inner_sub_triangleNormal_eq_zero T₂ i₂, neg_zero]
  rcases ortho_unit_eq_or_eq_neg (sub_ne_zero.mpr hab.symm) (norm_triangleNormal T₁ i₁)
    (norm_triangleNormal T₂ i₂) (inner_sub_triangleNormal_eq_zero T₁ i₁) ho₂ with hsame | hopp
  · exfalso
    have hc_eq : triangleOffset T₂ i₂ = triangleOffset T₁ i₁ := by
      rw [triangleOffset_def, triangleOffset_def, hsame]; rcases hend with ⟨hp1, _⟩ | ⟨hp1, _⟩
      · rw [hp1]
      · rw [hp1]; exact inner_point_succ_two_triangleNormal T₁ i₁
    let m : Vec2 := (1 - (1 / 2 : ℝ)) • T₁.points (i₁ + 1) + (1 / 2 : ℝ) • T₁.points (i₁ + 2)
    have hm₁ : m ∈ relintSegment (T₁.points (i₁ + 1)) (T₁.points (i₁ + 2)) :=
      mem_relintSegment_iff.mpr ⟨1 / 2, by norm_num, rfl⟩
    obtain ⟨r₁, hr₁, hb₁⟩ := exists_ball_lt_other_normals T₁ i₁
      (inner_triangleNormal_of_mem_relintSegment T₁ i₁ hm₁).2
    obtain ⟨r₂, hr₂, hb₂⟩ := exists_ball_lt_other_normals T₂ i₂
      (inner_triangleNormal_of_mem_relintSegment T₂ i₂ (relintSegment_eq_of_endpoints hend ▸ hm₁)).2
    set ε : ℝ := min r₁ r₂ / 2; have hε : 0 < ε := by positivity
    let y : Vec2 := m - ε • triangleNormal T₁ i₁
    have hy_dist : dist y m < min r₁ r₂ := by
      rw [dist_eq_norm, show y - m = (-ε) • triangleNormal T₁ i₁ by simp [y], norm_smul,
        norm_triangleNormal T₁ i₁, mul_one, Real.norm_eq_abs, abs_neg, abs_of_pos hε]
      dsimp only [ε]; linarith [lt_min hr₁ hr₂]
    have hy_in : ∀ (T : Affine.Triangle ℝ Vec2) (i : Fin 3),
        triangleNormal T i = triangleNormal T₁ i₁ → triangleOffset T i = triangleOffset T₁ i₁ →
        (∀ j ≠ i, ⟪y, triangleNormal T j⟫_ℝ < triangleOffset T j) → y ∈ openTriangle T := by
      intro T i hn hc hoth; rw [openTriangle_eq_openPolyhedron, TauCeti.mem_openPolyhedron_iff]
      intro j; by_cases hji : j = i
      · rw [hji, hn, hc, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
          norm_triangleNormal T₁ i₁, one_pow, mul_one,
          (inner_triangleNormal_of_mem_relintSegment T₁ i₁ hm₁).1]; linarith
      · exact hoth j hji
    exact Set.disjoint_left.mp (hconf.2.1 T₁ hT₁ T₂ hT₂ hne)
      (hy_in T₁ i₁ rfl rfl (hb₁ y (Metric.ball_subset_ball (min_le_left _ _) hy_dist)))
      (hy_in T₂ i₂ hsame hc_eq (hb₂ y (Metric.ball_subset_ball (min_le_right _ _) hy_dist)))
  · exact hopp

/-- **Edge incidence upper bound**: every edge `e ∈ meshEdges mesh` of a conforming triangulation
belongs to at least `1` and at most `2` triangles in `mesh`. -/
theorem card_incidentTriangles_le_two {Omega : Opens Vec2}
    {mesh : Finset (Affine.Triangle ℝ Vec2)}
    (hconf : IsConformingTriangulation2D (Omega : Set Vec2) mesh)
    {e : Set Vec2} (he : e ∈ meshEdges mesh) :
    1 ≤ (incidentTriangles mesh e).card ∧ (incidentTriangles mesh e).card ≤ 2 := by
  classical
  refine ⟨?_, ?_⟩
  · obtain ⟨T, hT, i, hi⟩ := mem_meshEdges_iff.mp he
    exact Finset.card_pos.mpr ⟨T, mem_incidentTriangles_iff.mpr ⟨hT, i, hi⟩⟩
  · by_contra hgt; push Not at hgt
    obtain ⟨T₁, h₁, T₂, h₂, h₁₂⟩ :=
      Finset.one_lt_card.mp (by omega : 1 < (incidentTriangles mesh e).card)
    obtain ⟨T₄, h₄⟩ := Finset.card_pos.mp (by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨h₁₂.symm, h₂⟩),
        Finset.card_erase_of_mem h₁]; omega :
      0 < (((incidentTriangles mesh e).erase T₁).erase T₂).card)
    obtain ⟨hT₁, i₁, hi₁⟩ := mem_incidentTriangles_iff.mp h₁
    obtain ⟨hT₂, i₂, hi₂⟩ := mem_incidentTriangles_iff.mp h₂; obtain ⟨hT₄, i₄, hi₄⟩ :=
      mem_incidentTriangles_iff.mp (Finset.mem_erase.mp (Finset.mem_erase.mp h₄).2).2
    have hn₂ := opposite_triangleNormal_of_shared_edge hconf hT₁ hT₂ h₁₂ (hi₁.trans hi₂.symm)
    have hn₄ := opposite_triangleNormal_of_shared_edge hconf hT₁ hT₄
      (Finset.mem_erase.mp (Finset.mem_erase.mp h₄).2).1.symm (hi₁.trans hi₄.symm)
    have hn₂₄ := opposite_triangleNormal_of_shared_edge hconf hT₂ hT₄
      (Finset.mem_erase.mp h₄).1.symm (hi₂.trans hi₄.symm)
    have heq : -triangleNormal T₁ i₁ = triangleNormal T₁ i₁ := by rw [← hn₄, hn₂₄, hn₂, neg_neg]
    have hzero : triangleNormal T₁ i₁ = 0 := (smul_eq_zero.mp (by
      rw [two_smul]; nth_rw 1 [← heq]; exact neg_add_cancel (triangleNormal T₁ i₁) :
      (2 : ℝ) • triangleNormal T₁ i₁ = 0)).resolve_left two_ne_zero
    have hnorm := norm_triangleNormal T₁ i₁; rw [hzero, norm_zero] at hnorm; norm_num at hnorm

private lemma relintSegment_subset_interior_union_two_triangles
    {T₁ T₂ : Affine.Triangle ℝ Vec2} {i₁ i₂ : Fin 3}
    (he : triangleEdge T₁ i₁ = triangleEdge T₂ i₂)
    (hopp : triangleNormal T₂ i₂ = -triangleNormal T₁ i₁) :
    relintSegment (T₁.points (i₁ + 1)) (T₁.points (i₁ + 2)) ⊆
      interior (T₁.closedInterior ∪ T₂.closedInterior) := by
  have hend := segment_eq_segment_endpoints (triangle_point_succ_ne_succ_two T₁ i₁)
    (by simpa [triangleEdge_def] using he)
  have hc_opp : triangleOffset T₂ i₂ = -triangleOffset T₁ i₁ := by
    rw [triangleOffset_def, triangleOffset_def, hopp, inner_neg_right, neg_inj]
    rcases hend with ⟨hp1, _⟩ | ⟨hp1, _⟩
    · rw [hp1]
    · rw [hp1]; exact inner_point_succ_two_triangleNormal T₁ i₁
  intro x hx
  obtain ⟨r₁, hr₁, hb₁⟩ := exists_ball_lt_other_normals T₁ i₁
    (inner_triangleNormal_of_mem_relintSegment T₁ i₁ hx).2
  obtain ⟨r₂, hr₂, hb₂⟩ := exists_ball_lt_other_normals T₂ i₂
    (inner_triangleNormal_of_mem_relintSegment T₂ i₂ (relintSegment_eq_of_endpoints hend ▸ hx)).2
  rw [mem_interior]; refine ⟨Metric.ball x (min r₁ r₂), fun y hy ↦ ?_, Metric.isOpen_ball,
    Metric.mem_ball_self (lt_min hr₁ hr₂)⟩
  rcases le_or_gt ⟪y, triangleNormal T₁ i₁⟫_ℝ (triangleOffset T₁ i₁) with hle | hgt
  · left; rw [closedInterior_eq_closedPolyhedron, TauCeti.mem_closedPolyhedron_iff]; intro j
    by_cases hji : j = i₁
    · exact hji ▸ hle
    · exact (hb₁ y (Metric.ball_subset_ball (min_le_left _ _) hy) j hji).le
  · right; rw [closedInterior_eq_closedPolyhedron, TauCeti.mem_closedPolyhedron_iff]; intro j
    by_cases hji : j = i₂
    · rw [hji, hopp, hc_opp, inner_neg_right]; linarith
    · exact (hb₂ y (Metric.ball_subset_ball (min_le_right _ _) hy) j hji).le

private lemma relintSegment_subset_omega_of_two_triangles {Omega : Opens Vec2}
    {mesh : Finset (Affine.Triangle ℝ Vec2)}
    (hconf : IsConformingTriangulation2D (Omega : Set Vec2) mesh)
    (hreg : IsRegularOpen (Omega : Set Vec2))
    {T₁ T₂ : Affine.Triangle ℝ Vec2} (hT₁ : T₁ ∈ mesh) (hT₂ : T₂ ∈ mesh) (hne : T₁ ≠ T₂)
    {i₁ i₂ : Fin 3} (he : triangleEdge T₁ i₁ = triangleEdge T₂ i₂) :
    relintSegment (T₁.points (i₁ + 1)) (T₁.points (i₁ + 2)) ⊆ (Omega : Set Vec2) := by
  have hopp := opposite_triangleNormal_of_shared_edge hconf hT₁ hT₂ hne he
  have hsub : T₁.closedInterior ∪ T₂.closedInterior ⊆ closure (Omega : Set Vec2) := by
    rw [← hconf.1]; exact union_subset (subset_biUnion_of_mem hT₁) (subset_biUnion_of_mem hT₂)
  rw [hreg]
  exact (relintSegment_subset_interior_union_two_triangles he hopp).trans (interior_mono hsub)

private lemma triangleEdge_subset_closedInterior (T : Affine.Triangle ℝ Vec2) (i : Fin 3) :
    triangleEdge T i ⊆ T.closedInterior := by
  have hne : (TauCeti.openPolyhedron (triangleNormal T) (triangleOffset T)).Nonempty :=
    openTriangle_eq_openPolyhedron T ▸ nonempty_openTriangle T
  rw [← polyhedronFacet_triangle_eq_triangleEdge,
    TauCeti.polyhedronFacet_eq_closedPolyhedron_inter hne i, closedInterior_eq_closedPolyhedron]
  exact inter_subset_left

private lemma mem_triangleEdge_iff_inner_eq (T : Affine.Triangle ℝ Vec2) (i : Fin 3) {x : Vec2}
    (hx : x ∈ T.closedInterior) :
    x ∈ triangleEdge T i ↔ ⟪x, triangleNormal T i⟫_ℝ = triangleOffset T i := by
  have hne : (TauCeti.openPolyhedron (triangleNormal T) (triangleOffset T)).Nonempty :=
    openTriangle_eq_openPolyhedron T ▸ nonempty_openTriangle T
  rw [← polyhedronFacet_triangle_eq_triangleEdge,
    TauCeti.polyhedronFacet_eq_closedPolyhedron_inter hne i, mem_inter_iff,
    TauCeti.mem_polyhedronHyperplane_iff, ← closedInterior_eq_closedPolyhedron]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hx, h⟩⟩

private lemma exists_triangleEdge_of_closed_not_open {T : Affine.Triangle ℝ Vec2} {x : Vec2}
    (hx_cl : x ∈ T.closedInterior) (hx_op : x ∉ openTriangle T) :
    ∃ i : Fin 3, x ∈ triangleEdge T i := by
  have hpT' := TauCeti.mem_closedPolyhedron_iff.mp (closedInterior_eq_closedPolyhedron T ▸ hx_cl)
  rw [openTriangle_eq_openPolyhedron, TauCeti.mem_openPolyhedron_iff] at hx_op
  push Not at hx_op; obtain ⟨i, hi⟩ := hx_op
  exact ⟨i, (mem_triangleEdge_iff_inner_eq T i hx_cl).mpr (le_antisymm (hpT' i) hi)⟩

private lemma mem_relintSegment_of_mem_edge_not_vert {T : Affine.Triangle ℝ Vec2} {i : Fin 3}
    {x : Vec2} (hxe : x ∈ triangleEdge T i)
    (hv1 : x ≠ T.points (i + 1)) (hv2 : x ≠ T.points (i + 2)) :
    x ∈ relintSegment (T.points (i + 1)) (T.points (i + 2)) := by
  rw [← segment_sdiff_endpoints_eq_relintSegment (triangle_point_succ_ne_succ_two T i)]
  exact ⟨by rw [← triangleEdge_def]; exact hxe, by simp [hv1, hv2]⟩

private lemma subset_frontier_of_card_incidentTriangles_eq_one {Omega : Opens Vec2}
    {mesh : Finset (Affine.Triangle ℝ Vec2)}
    (hconf : IsConformingTriangulation2D (Omega : Set Vec2) mesh)
    {e : Set Vec2} (he : e ∈ meshEdges mesh) (hcard : (incidentTriangles mesh e).card = 1) :
    e ⊆ frontier (Omega : Set Vec2) := by
  obtain ⟨T₁, hT₁, i₁, hi₁⟩ := mem_meshEdges_iff.mp he
  have huniq : ∀ T ∈ mesh, ∀ i : Fin 3, triangleEdge T i = e → T = T₁ := fun T hT i hi ↦ by
    obtain ⟨S, hS⟩ := Finset.card_eq_one.mp hcard
    have hm₁ := mem_incidentTriangles_iff.mpr ⟨hT₁, i₁, hi₁⟩
    have hm := mem_incidentTriangles_iff.mpr ⟨hT, i, hi⟩
    rw [hS, Finset.mem_singleton] at hm₁ hm; exact hm.trans hm₁.symm
  have hrel_sub : relintSegment (T₁.points (i₁ + 1)) (T₁.points (i₁ + 2)) ⊆
      frontier (Omega : Set Vec2) := by
    intro x hx; refine ⟨?_, fun hx_om ↦ ?_⟩
    · rw [← hconf.1]; exact mem_biUnion hT₁
        (triangleEdge_subset_closedInterior T₁ i₁ (relintSegment_subset_segment _ _ hx))
    rw [Omega.isOpen.interior_eq] at hx_om
    obtain ⟨r, hr, hb_om⟩ := Metric.isOpen_iff.mp Omega.isOpen x hx_om
    let y : ℕ → Vec2 := fun k ↦ x + (r / (2 * ((k : ℝ) + 1))) • triangleNormal T₁ i₁
    have hy_mem : ∀ k : ℕ, ∃ T : mesh, y k ∈ T.1.closedInterior := fun k ↦ by
      have hy_cl : y k ∈ closure (Omega : Set Vec2) := subset_closure (hb_om (by
        rw [Metric.mem_ball, dist_eq_norm, show y k - x = (r / (2 * ((k : ℝ) + 1))) •
            triangleNormal T₁ i₁ by simp [y], norm_smul, norm_triangleNormal T₁ i₁, mul_one,
          Real.norm_eq_abs, abs_of_pos (by positivity)]
        exact div_lt_self hr (by have : (0 : ℝ) ≤ k := Nat.cast_nonneg k; linarith)))
      rw [← hconf.1, mem_iUnion₂] at hy_cl; obtain ⟨T, hT, hyT⟩ := hy_cl; exact ⟨⟨T, hT⟩, hyT⟩
    choose f hfy using hy_mem
    obtain ⟨T₂_sub, hinf⟩ := Finite.exists_infinite_fiber f; obtain ⟨k₀, hk₀⟩ := hinf.nonempty
    let T₂ : Affine.Triangle ℝ Vec2 := T₂_sub.1; have hT₂ : T₂ ∈ mesh := T₂_sub.2
    have hx_in_T₂ : x ∈ T₂.closedInterior := by
      have ht_lim : Tendsto (fun k : ℕ ↦ r / (2 * ((k : ℝ) + 1))) atTop (nhds 0) := by
        simpa [div_eq_mul_inv, mul_comm, mul_left_comm] using
          (tendsto_const_nhds (x := r / 2)).mul tendsto_one_div_add_atTop_nhds_zero_nat
      refine T₂.isCompact_closedInterior.isClosed.mem_of_frequently_of_tendsto ?_ (by
        simpa [y] using (tendsto_const_nhds (x := x)).add
          (ht_lim.smul (tendsto_const_nhds (x := triangleNormal T₁ i₁))))
      rw [Filter.frequently_atTop]; intro N
      obtain ⟨k, hk_mem, hk_gt⟩ := (Set.infinite_coe_iff.mp hinf).exists_gt N
      exact ⟨k, hk_gt.le, by have h := hfy k; rw [hk_mem] at h; exact h⟩
    have hT₁₂ : T₁ ≠ T₂ := fun heq ↦ by
      have hmem := hfy k₀; rw [hk₀] at hmem; change y k₀ ∈ T₂.closedInterior at hmem
      rw [← heq, closedInterior_eq_closedPolyhedron, TauCeti.mem_closedPolyhedron_iff] at hmem
      have hi := hmem i₁; dsimp only [y] at hi
      rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
        norm_triangleNormal T₁ i₁, one_pow, mul_one,
        (inner_triangleNormal_of_mem_relintSegment T₁ i₁ hx).1] at hi
      have hpos : 0 < r / (2 * ((k₀ : ℝ) + 1)) := by positivity
      linarith
    have hx_in_T₁ : x ∈ T₁.closedInterior :=
      triangleEdge_subset_closedInterior T₁ i₁ (relintSegment_subset_segment _ _ hx)
    have hnot_vertex : ∀ j : Fin 3, x ≠ T₁.points j := fun j hj ↦ by
      obtain ⟨w, hw, rfl, hwi, hw1, hw2⟩ := relintSegment_bary_weights T₁ i₁ hx
      have h := triangleOffset_sub_inner_affineCombination T₁ j hw
      rw [hj, triangleOffset_sub_inner_vertex] at h
      have hd := div_pos (mul_pos two_pos (triangleArea_pos T₁)) (triangleEdgeLength_pos T₁ j)
      have hwj : w j = 1 := (mul_eq_left₀ hd.ne').mp h.symm
      rw [Fin.sum_univ_three] at hw; fin_cases i₁ <;> fin_cases j <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceAdd] at hwi hw1 hw2 hwj <;>
        linarith
    rcases hconf.2.2 T₁ hT₁ T₂ hT₂ hT₁₂ with hemp | ⟨p, _, _, hsing⟩ |
        ⟨p₁, p₂, q₁, q₂, hp12, hq12, hpq1, hpq2, hseg⟩
    · rw [Set.ext_iff] at hemp; exact (hemp x).mp ⟨hx_in_T₁, hx_in_T₂⟩
    · exact hnot_vertex p (mem_singleton_iff.mp (hsing ▸ ⟨hx_in_T₁, hx_in_T₂⟩))
    · have hx_seg : x ∈ segment ℝ (T₁.points p₁) (T₁.points p₂) := hseg ▸ ⟨hx_in_T₁, hx_in_T₂⟩
      obtain ⟨i', hi'⟩ := exists_triangleEdge_of_points_ne T₁ hp12
      obtain ⟨i₂, hi₂⟩ := exists_triangleEdge_of_points_ne T₂ hq12; have hi'_eq : i' = i₁ := by
        by_contra hne'; rw [hi', mem_triangleEdge_iff_inner_eq T₁ i' hx_in_T₁] at hx_seg
        linarith [(inner_triangleNormal_of_mem_relintSegment T₁ i₁ hx).2 i' hne']
      exact hT₁₂ (huniq T₂ hT₂ i₂ (by rw [← hi₂, ← hpq1, ← hpq2, hi', hi'_eq, hi₁])).symm
  rw [← hi₁, triangleEdge_def]
  exact Subset.trans (by rw [relintSegment_def, closure_openSegment])
    (isClosed_frontier.closure_subset_iff.mpr hrel_sub)

/-- Boundary edges are characterized by having incidence count `1` in `mesh`. -/
theorem mem_boundaryEdges_iff_card_eq_one {Omega : Opens Vec2}
    {mesh : Finset (Affine.Triangle ℝ Vec2)}
    (hconf : IsConformingTriangulation2D (Omega : Set Vec2) mesh)
    (hreg : IsRegularOpen (Omega : Set Vec2))
    {e : Set Vec2} :
    e ∈ boundaryEdges (Omega : Set Vec2) mesh ↔
      e ∈ meshEdges mesh ∧ (incidentTriangles mesh e).card = 1 := by
  rw [mem_boundaryEdges_iff]; refine ⟨fun ⟨he, hsub⟩ ↦ ⟨he, ?_⟩, fun ⟨he, hcard⟩ ↦
    ⟨he, subset_frontier_of_card_incidentTriangles_eq_one hconf he hcard⟩⟩
  obtain ⟨_, hle2⟩ := card_incidentTriangles_le_two hconf he; by_contra hne1
  obtain ⟨T₁, h₁, T₂, h₂, h₁₂⟩ :=
    Finset.one_lt_card.mp (by omega : 1 < (incidentTriangles mesh e).card)
  obtain ⟨hT₁, i₁, hi₁⟩ := mem_incidentTriangles_iff.mp h₁
  obtain ⟨hT₂, i₂, hi₂⟩ := mem_incidentTriangles_iff.mp h₂
  have hrel_om := relintSegment_subset_omega_of_two_triangles hconf hreg hT₁ hT₂ h₁₂
    (hi₁.trans hi₂.symm)
  obtain ⟨m, hm⟩ := nonempty_relintSegment (T₁.points (i₁ + 1)) (T₁.points (i₁ + 2))
  have hmf := hsub (by rw [← hi₁, triangleEdge_def]; exact relintSegment_subset_segment _ _ hm)
  rw [frontier, Omega.isOpen.interior_eq] at hmf; exact hmf.2 (hrel_om hm)

/-- Interior edges are characterized by having incidence count `2` in `mesh`. -/
theorem mem_interiorEdges_iff_card_eq_two {Omega : Opens Vec2}
    {mesh : Finset (Affine.Triangle ℝ Vec2)}
    (hconf : IsConformingTriangulation2D (Omega : Set Vec2) mesh)
    (hreg : IsRegularOpen (Omega : Set Vec2))
    {e : Set Vec2} :
    e ∈ interiorEdges (Omega : Set Vec2) mesh ↔
      e ∈ meshEdges mesh ∧ (incidentTriangles mesh e).card = 2 := by
  rw [interiorEdges, Finset.mem_sdiff, mem_boundaryEdges_iff_card_eq_one hconf hreg]
  refine ⟨fun ⟨he, hnot⟩ ↦ ⟨he, ?_⟩, fun ⟨he, hcard⟩ ↦ ⟨he, fun ⟨_, h1⟩ ↦ by omega⟩⟩
  obtain ⟨_, hle2⟩ := card_incidentTriangles_le_two hconf he
  have hne1 : (incidentTriangles mesh e).card ≠ 1 := fun h1 ↦ hnot ⟨he, h1⟩; omega

/-- Every interior edge `e` is shared by two distinct triangles `T₁ ≠ T₂` with opposite unit
normals along `e`, and its relative open segment lies inside `(Omega : Set Vec2)`. -/
theorem exists_two_triangles_of_mem_interiorEdges [DecidableEq (Affine.Triangle ℝ Vec2)]
    {Omega : Opens Vec2} {mesh : Finset (Affine.Triangle ℝ Vec2)}
    (hconf : IsConformingTriangulation2D (Omega : Set Vec2) mesh)
    (hreg : IsRegularOpen (Omega : Set Vec2))
    {e : Set Vec2} (he : e ∈ interiorEdges (Omega : Set Vec2) mesh) :
    ∃ T₁ ∈ mesh, ∃ T₂ ∈ mesh, ∃ i₁ i₂ : Fin 3, T₁ ≠ T₂ ∧ incidentTriangles mesh e = {T₁, T₂} ∧
      triangleEdge T₁ i₁ = e ∧
      triangleEdge T₂ i₂ = e ∧
      triangleNormal T₂ i₂ = -triangleNormal T₁ i₁ ∧
      relintSegment (T₁.points (i₁ + 1)) (T₁.points (i₁ + 2)) ⊆ (Omega : Set Vec2) := by
  classical
  obtain ⟨_, hcard2⟩ := (mem_interiorEdges_iff_card_eq_two hconf hreg).mp he
  obtain ⟨T₁, T₂, h₁₂, hpair⟩ := Finset.card_eq_two.mp hcard2
  obtain ⟨hT₁, i₁, hi₁⟩ := mem_incidentTriangles_iff.mp (by rw [hpair]; simp : T₁ ∈ _)
  obtain ⟨hT₂, i₂, hi₂⟩ := mem_incidentTriangles_iff.mp (by rw [hpair]; simp : T₂ ∈ _)
  exact ⟨T₁, hT₁, T₂, hT₂, i₁, i₂, h₁₂, hpair, hi₁, hi₂,
    opposite_triangleNormal_of_shared_edge hconf hT₁ hT₂ h₁₂ (hi₁.trans hi₂.symm),
    relintSegment_subset_omega_of_two_triangles hconf hreg hT₁ hT₂ h₁₂ (hi₁.trans hi₂.symm)⟩

private lemma exists_ball_avoiding_mesh_sets (mesh : Finset (Affine.Triangle ℝ Vec2)) (x : Vec2) :
    ∃ r > 0, (∀ T ∈ mesh, x ∉ T.closedInterior → Disjoint (Metric.ball x r) T.closedInterior) ∧
      (∀ e ∈ meshEdges mesh, x ∉ e → Disjoint (Metric.ball x r) e) ∧
      (∀ v ∈ meshVertices mesh, v ≠ x → v ∉ Metric.ball x r) := by
  classical
  have hseg_c : ∀ a b : Vec2, IsCompact (segment ℝ a b) := fun a b ↦ by
    rw [segment_eq_image]; exact isCompact_Icc.image
      (((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const))
  let F₁ := mesh.filter fun T ↦ x ∉ T.closedInterior
  let F₂ := (meshEdges mesh).filter fun e ↦ x ∉ e
  let F₃ := (meshVertices mesh).filter fun v ↦ v ≠ x
  obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.mp
    (((isOpen_biInter_finset (s := F₁) fun T _ ↦
        T.isCompact_closedInterior.isClosed.isOpen_compl).inter
      (isOpen_biInter_finset (s := F₂) fun e hm ↦ by
        obtain ⟨T, _, i, hi⟩ := mem_meshEdges_iff.mp (Finset.mem_filter.mp hm).1
        rw [← hi, triangleEdge_def]; exact (hseg_c _ _).isClosed.isOpen_compl)).inter
      (isOpen_biInter_finset (s := F₃) fun _ _ ↦ isClosed_singleton.isOpen_compl)) x
    ⟨⟨mem_biInter fun _ hT ↦ (Finset.mem_filter.mp hT).2,
      mem_biInter fun _ he ↦ (Finset.mem_filter.mp he).2⟩,
     mem_biInter fun _ hv hxv ↦ (Finset.mem_filter.mp hv).2 hxv.symm⟩
  refine ⟨r, hr,
    fun T hT hxT ↦ Set.disjoint_left.mpr fun y hy hyT ↦
      (mem_iInter₂.mp (hb hy).1.1 T (Finset.mem_filter.mpr ⟨hT, hxT⟩)) hyT,
    fun e he hxe ↦ Set.disjoint_left.mpr fun y hy hye ↦
      (mem_iInter₂.mp (hb hy).1.2 e (Finset.mem_filter.mpr ⟨he, hxe⟩)) hye,
    fun v hv hvx hvb ↦ (mem_iInter₂.mp (hb hvb).2 v (Finset.mem_filter.mpr ⟨hv, hvx⟩)) rfl⟩

private lemma nonempty_sdiff_of_isOpen_of_measure_zero {U N : Set Vec2} (hU : IsOpen U)
    (hne : U.Nonempty) (hN : (volume : Measure Vec2) N = 0) : (U \ N).Nonempty := by
  by_contra hemp; rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hemp
  exact (hU.measure_pos volume hne).ne' (measure_mono_null hemp hN)

private lemma exists_mem_openTriangle_in_ball {T : Affine.Triangle ℝ Vec2} {x : Vec2}
    (hx : x ∈ T.closedInterior) {r : ℝ} (hr : 0 < r) :
    ∃ q ∈ openTriangle T, q ∈ Metric.ball x r := by
  obtain ⟨q, hq_op, hq_b⟩ := Metric.mem_closure_iff.mp (closure_openTriangle T ▸ hx) r hr
  exact ⟨q, hq_op, by simpa [dist_comm] using hq_b⟩

private lemma exists_ball_point_avoiding_vertices (mesh : Finset (Affine.Triangle ℝ Vec2))
    (w z : Vec2) {δ : ℝ} (hδ : 0 < δ) :
    ∃ z' ∈ Metric.ball z δ, Disjoint (relintSegment w z') (meshVertices mesh : Set Vec2) := by
  classical
  let L (v : Vec2) : AffineSubspace ℝ Vec2 := AffineSubspace.mk' w (ℝ ∙ (v - w))
  have hL_null : ∀ v : Vec2, v ≠ w → (volume : Measure Vec2) (L v : Set Vec2) = 0 := fun v hvw ↦
    Measure.addHaar_affineSubspace volume (L v) fun htop ↦ by
      have hspan : (ℝ ∙ (v - w)) = ⊤ := eq_top_iff.mpr fun u _ ↦ by
        have hmem : w + u ∈ L v := htop.symm ▸ trivial
        rwa [AffineSubspace.mem_mk', vsub_eq_sub, add_sub_cancel_left] at hmem
      have hfr := finrank_span_singleton (K := ℝ) (sub_ne_zero.mpr hvw)
      rw [hspan, finrank_top, finrank_euclideanSpace_fin] at hfr; omega
  let bad : Set Vec2 := (⋃ v ∈ (meshVertices mesh).filter (· ≠ w), (L v : Set Vec2)) ∪ {w}
  have hbad_null : (volume : Measure Vec2) bad = 0 :=
    measure_union_null (le_antisymm ((measure_biUnion_finset_le _ _).trans_eq
      (Finset.sum_eq_zero fun v hv ↦ hL_null v (Finset.mem_filter.mp hv).2)) bot_le)
      (measure_singleton w)
  obtain ⟨z', hz'_ball, hz'_not_bad⟩ := nonempty_sdiff_of_isOpen_of_measure_zero
    Metric.isOpen_ball ⟨z, Metric.mem_ball_self hδ⟩ hbad_null
  refine ⟨z', hz'_ball, Set.disjoint_left.mpr fun v hv_seg hv_vert ↦ ?_⟩
  obtain ⟨t, ⟨ht0, _⟩, htv⟩ := mem_relintSegment_iff.mp hv_seg; by_cases hvw : v = w
  · apply hz'_not_bad (Or.inr ?_)
    have h1 : t • (z' - w) = 0 := by
      have : ((1 - t) • w + t • z') - w = t • (z' - w) := by module
      rw [htv, hvw, sub_self] at this; exact this.symm
    exact sub_eq_zero.mp ((smul_eq_zero.mp h1).resolve_left ht0.ne')
  · apply hz'_not_bad (Or.inl (mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_coe.mp hv_vert, hvw⟩)
      ?_))
    rw [SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub, Submodule.mem_span_singleton]
    refine ⟨t⁻¹, ?_⟩
    have h1 : v - w = t • (z' - w) := by
      have : ((1 - t) • w + t • z') - w = t • (z' - w) := by module
      rw [htv] at this; exact this
    rw [h1, smul_smul, inv_mul_cancel₀ ht0.ne', one_smul]

/-- **Topological boundary decomposition**: for a conforming triangulation of a regular-open
planar domain `Omega`, `frontier (Omega : Set Vec2)` equals the union of all boundary edges. -/
theorem frontier_eq_biUnion_boundaryEdges {Omega : Opens Vec2}
    {mesh : Finset (Affine.Triangle ℝ Vec2)}
    (hconf : IsConformingTriangulation2D (Omega : Set Vec2) mesh)
    (hreg : IsRegularOpen (Omega : Set Vec2)) :
    frontier (Omega : Set Vec2) = ⋃ e ∈ boundaryEdges (Omega : Set Vec2) mesh, e := by
  classical
  refine Subset.antisymm (fun x hx ↦ ?_) (iUnion₂_subset fun e he ↦ (mem_boundaryEdges_iff.mp he).2)
  by_contra hx_not_bdry
  have hno_bdry : ∀ e ∈ meshEdges mesh, x ∈ e → e ∈ interiorEdges (Omega : Set Vec2) mesh :=
    fun e he hxe ↦ mem_interiorEdges_iff.mpr ⟨he, fun hsub ↦ hx_not_bdry
      (mem_biUnion (mem_boundaryEdges_iff.mpr ⟨he, hsub⟩) hxe)⟩
  obtain ⟨r₀, hr₀, hball_tri, _⟩ := exists_ball_avoiding_mesh_sets mesh x
  let pairs := (mesh ×ˢ (Finset.univ : Finset (Fin 3))).filter fun p ↦
    x ∈ p.1.closedInterior ∧ x ∉ triangleEdge p.1 p.2
  obtain ⟨r₁, hr₁, hb_pairs⟩ := Metric.isOpen_iff.mp
    (isOpen_biInter_finset (s := pairs) fun p _ ↦
      isOpen_lt (f := fun y : Vec2 ↦ ⟪y, triangleNormal p.1 p.2⟫_ℝ)
        (g := fun _ : Vec2 ↦ triangleOffset p.1 p.2)
        (continuous_id.inner continuous_const) continuous_const) x
    (mem_biInter fun p hp ↦ by
      obtain ⟨hxT, hxe⟩ := (Finset.mem_filter.mp hp).2
      rw [mem_triangleEdge_iff_inner_eq p.1 p.2 hxT] at hxe
      exact lt_of_le_of_ne (TauCeti.mem_closedPolyhedron_iff.mp
        (closedInterior_eq_closedPolyhedron p.1 ▸ hxT) p.2) hxe)
  let r : ℝ := min r₀ r₁; have hr : 0 < r := lt_min hr₀ hr₁
  have hsub_cl : Metric.ball x r ⊆ closure (Omega : Set Vec2) := by
    intro z hz; by_contra hz_not_cl; obtain ⟨δ, hδ, hb_z⟩ := Metric.isOpen_iff.mp
      (Metric.isOpen_ball.inter isClosed_closure.isOpen_compl) z ⟨hz, hz_not_cl⟩
    obtain ⟨T₀, hT₀, hxT₀⟩ : ∃ T₀ ∈ mesh, x ∈ T₀.closedInterior := by
      have hx_cl := hx.1; rw [← hconf.1, mem_iUnion₂] at hx_cl
      obtain ⟨T₀, hT₀, hxT₀⟩ := hx_cl; exact ⟨T₀, hT₀, hxT₀⟩
    obtain ⟨w, hw_open, hw_ball⟩ := exists_mem_openTriangle_in_ball hxT₀ hr
    obtain ⟨z', hz'_ball, hz'_avoid⟩ := exists_ball_point_avoiding_vertices mesh w z hδ
    have hz'_in_r : z' ∈ Metric.ball x r := (hb_z hz'_ball).1
    have hz'_not_cl : z' ∉ closure (Omega : Set Vec2) := (hb_z hz'_ball).2
    let S : Set ℝ := {t ∈ Icc (0 : ℝ) 1 | (1 - t) • w + t • z' ∈ closure (Omega : Set Vec2)}
    have hw_om : w ∈ (Omega : Set Vec2) :=
      openTriangle_subset_of_isConformingTriangulation2D hconf hreg hT₀ hw_open
    have h0S : (0 : ℝ) ∈ S := ⟨⟨le_rfl, zero_le_one⟩, by simpa using subset_closure hw_om⟩
    have hS_bdd : BddAbove S := ⟨1, fun _ ht ↦ ht.1.2⟩; set tStar : ℝ := sSup S
    have htStar_mem : tStar ∈ S := (isClosed_Icc.inter (isClosed_closure.preimage
      (((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const)))).csSup_mem ⟨0, h0S⟩ hS_bdd
    have htStar_lt1 : tStar < 1 := lt_of_le_of_ne htStar_mem.1.2 fun h1 ↦
      hz'_not_cl (by have h := htStar_mem.2; rw [h1] at h; simpa using h)
    have hstep : ∀ {t : ℝ}, 0 ≤ t → t < 1 →
        (1 - t) • w + t • z' ∈ (Omega : Set Vec2) → ∃ t' ∈ S, t < t' := by
      intro t ht0 ht1 hp_om; obtain ⟨ε, hε, hb_p⟩ := Metric.isOpen_iff.mp Omega.isOpen _ hp_om
      have hwz : w ≠ z' := fun h ↦ hz'_not_cl (h ▸ subset_closure hw_om)
      have hn_pos : 0 < ‖z' - w‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hwz))
      let δt : ℝ := min ((1 - t) / 2) (ε / (2 * ‖z' - w‖))
      have hδt : 0 < δt := lt_min (half_pos (sub_pos.mpr ht1)) (div_pos hε (mul_pos two_pos hn_pos))
      refine ⟨t + δt, ⟨⟨by linarith, by linarith [min_le_left ((1 - t) / 2) (ε / (2 * ‖z' - w‖))]⟩,
        subset_closure (hb_p ?_)⟩, by linarith⟩
      rw [Metric.mem_ball, dist_eq_norm,
        show ((1 - (t + δt)) • w + (t + δt) • z') - ((1 - t) • w + t • z') = δt • (z' - w) by
          module, norm_smul, Real.norm_eq_abs, abs_of_pos hδt]
      calc δt * ‖z' - w‖ ≤ (ε / (2 * ‖z' - w‖)) * ‖z' - w‖ :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) hn_pos.le
        _ = ε / 2 := by field_simp [hn_pos.ne']
        _ < ε := half_lt_self hε
    have htStar_pos : 0 < tStar := by
      obtain ⟨t₁, ht₁S, ht₁_pos⟩ := hstep le_rfl zero_lt_one (by simpa using hw_om)
      exact ht₁_pos.trans_le (le_csSup hS_bdd ht₁S)
    let pStar : Vec2 := (1 - tStar) • w + tStar • z'
    have hpStar_rel : pStar ∈ relintSegment w z' :=
      mem_relintSegment_iff.mpr ⟨tStar, ⟨htStar_pos, htStar_lt1⟩, rfl⟩
    have hpStar_ball : pStar ∈ Metric.ball x r :=
      (convex_ball x r).segment_subset hw_ball hz'_in_r
        (relintSegment_subset_segment w z' hpStar_rel)
    have hpStar_not_om : pStar ∉ (Omega : Set Vec2) := fun hp_om ↦ by
      obtain ⟨t', ht'S, hgt'⟩ := hstep htStar_mem.1.1 htStar_lt1 hp_om
      linarith [le_csSup hS_bdd ht'S]
    have hpStar_cl : pStar ∈ closure (Omega : Set Vec2) := htStar_mem.2
    rw [← hconf.1, mem_iUnion₂] at hpStar_cl; obtain ⟨T, hT, hpT⟩ := hpStar_cl
    have hxT : x ∈ T.closedInterior := by
      by_contra hxT; exact Set.disjoint_left.mp (hball_tri T hT hxT)
        (Metric.ball_subset_ball (min_le_left _ _) hpStar_ball) hpT
    obtain ⟨i, hpi⟩ := exists_triangleEdge_of_closed_not_open hpT fun hpo ↦
      hpStar_not_om (openTriangle_subset_of_isConformingTriangulation2D hconf hreg hT hpo)
    have hp_rel_edge : pStar ∈ relintSegment (T.points (i + 1)) (T.points (i + 2)) :=
      mem_relintSegment_of_mem_edge_not_vert hpi
        (fun h1 ↦ Set.disjoint_left.mp hz'_avoid hpStar_rel
          (by rw [h1, Finset.mem_coe, mem_meshVertices_iff]; exact ⟨T, hT, i + 1, rfl⟩))
        (fun h2 ↦ Set.disjoint_left.mp hz'_avoid hpStar_rel
          (by rw [h2, Finset.mem_coe, mem_meshVertices_iff]; exact ⟨T, hT, i + 2, rfl⟩))
    by_cases hxi : x ∈ triangleEdge T i
    · obtain ⟨T₁', _, _, _, i₁', _, _, _, hi₁', _, _, hrel_sub⟩ :=
        exists_two_triangles_of_mem_interiorEdges hconf hreg
          (hno_bdry (triangleEdge T i) (mem_meshEdges_iff.mpr ⟨T, hT, i, rfl⟩) hxi)
      have hend := segment_eq_segment_endpoints (triangle_point_succ_ne_succ_two T i)
        (by simpa [triangleEdge_def] using hi₁'.symm)
      exact hpStar_not_om (hrel_sub (relintSegment_eq_of_endpoints hend ▸ hp_rel_edge))
    · have hlt_off := mem_iInter₂.mp
        (hb_pairs (Metric.ball_subset_ball (min_le_right _ _) hpStar_ball)) (T, i)
        (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hT, Finset.mem_univ i⟩, hxT, hxi⟩)
      change ⟪pStar, triangleNormal T i⟫_ℝ < triangleOffset T i at hlt_off
      rw [mem_triangleEdge_iff_inner_eq T i hpT] at hpi; linarith
  have hxf := hx.2; rw [Omega.isOpen.interior_eq] at hxf
  exact hxf (by rw [hreg]; exact mem_interior.mpr ⟨Metric.ball x r, hsub_cl, Metric.isOpen_ball,
    Metric.mem_ball_self hr⟩)

/-- Canonical local edge index `i : Fin 3` of an edge `e` belonging to triangle `T`. -/
def edgeIndexOf (T : Affine.Triangle ℝ Vec2) (e : Set Vec2) : Fin 3 := by
  classical exact if h : ∃ i : Fin 3, triangleEdge T i = e then h.choose else 0

theorem triangleEdge_edgeIndexOf {T : Affine.Triangle ℝ Vec2} {e : Set Vec2}
    (h : ∃ i : Fin 3, triangleEdge T i = e) : triangleEdge T (edgeIndexOf T e) = e := by
  classical simp only [edgeIndexOf]; split_ifs; exact h.choose_spec

theorem edgeIndexOf_eq_of_triangleEdge_eq {T : Affine.Triangle ℝ Vec2} {e : Set Vec2}
    {i : Fin 3} (hi : triangleEdge T i = e) : edgeIndexOf T e = i :=
  triangleEdge_injective T ((triangleEdge_edgeIndexOf ⟨i, hi⟩).trans hi.symm)

/-- Decompose a sum over all triangle-edge pairs `(T, i)` (`T ∈ mesh`, `i : Fin 3`) into boundary
edges plus interior edges. -/
theorem sum_triangleEdge_eq_boundary_add_interior {M : Type*} [AddCommMonoid M]
    (Omega : Opens Vec2) (mesh : Finset (Affine.Triangle ℝ Vec2))
    (F : Affine.Triangle ℝ Vec2 → Fin 3 → M) :
    (∑ T ∈ mesh, ∑ i : Fin 3, F T i) = (∑ e ∈ boundaryEdges (Omega : Set Vec2) mesh,
        ∑ T ∈ incidentTriangles mesh e, F T (edgeIndexOf T e)) +
      (∑ e ∈ interiorEdges (Omega : Set Vec2) mesh,
        ∑ T ∈ incidentTriangles mesh e, F T (edgeIndexOf T e)) := by
  classical
  have hmesh : (∑ T ∈ mesh, ∑ i : Fin 3, F T i) =
      ∑ e ∈ meshEdges mesh, ∑ T ∈ incidentTriangles mesh e, F T (edgeIndexOf T e) := by
    rw [← Finset.sum_product', ← Finset.sum_fiberwise_of_maps_to (fun p hp ↦
      mem_meshEdges_iff.mpr ⟨p.1, (Finset.mem_product.mp hp).1, p.2, rfl⟩)]
    refine Finset.sum_congr rfl fun e _ ↦ Finset.sum_bij (fun p _ ↦ p.1)
      (fun p hp ↦ mem_incidentTriangles_iff.mpr
        ⟨(Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1, p.2, (Finset.mem_filter.mp hp).2⟩)
      (fun p₁ hp₁ p₂ hp₂ hfst ↦ Prod.ext hfst (triangleEdge_injective p₁.1
        ((Finset.mem_filter.mp hp₁).2.trans (hfst ▸ (Finset.mem_filter.mp hp₂).2).symm)))
      (fun T hT ↦ let ⟨hTm, i, hi⟩ := mem_incidentTriangles_iff.mp hT
        ⟨(T, i), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hTm, Finset.mem_univ i⟩, hi⟩, rfl⟩)
      (fun p hp ↦ by rw [edgeIndexOf_eq_of_triangleEdge_eq (Finset.mem_filter.mp hp).2])
  rw [hmesh, interiorEdges, ← Finset.sum_sdiff boundaryEdges_subset_meshEdges, add_comm]

/-- On every interior edge `e`, the incident triangle sum reduces to `F T₁ i₁ + F T₂ i₂` for the
two adjacent triangles `T₁ ≠ T₂` sharing `e` with opposite normals. -/
theorem sum_incidentTriangles_interiorEdge_eq_add [DecidableEq (Affine.Triangle ℝ Vec2)]
    {M : Type*} [AddCommMonoid M]
    {Omega : Opens Vec2} {mesh : Finset (Affine.Triangle ℝ Vec2)}
    (hconf : IsConformingTriangulation2D (Omega : Set Vec2) mesh)
    (hreg : IsRegularOpen (Omega : Set Vec2))
    (F : Affine.Triangle ℝ Vec2 → Fin 3 → M)
    {e : Set Vec2} (he : e ∈ interiorEdges (Omega : Set Vec2) mesh) :
    ∃ T₁ ∈ mesh, ∃ T₂ ∈ mesh, ∃ i₁ i₂ : Fin 3, T₁ ≠ T₂ ∧ incidentTriangles mesh e = {T₁, T₂} ∧
      triangleEdge T₁ i₁ = e ∧
      triangleEdge T₂ i₂ = e ∧
      triangleNormal T₂ i₂ = -triangleNormal T₁ i₁ ∧
      (∑ T ∈ incidentTriangles mesh e, F T (edgeIndexOf T e)) = F T₁ i₁ + F T₂ i₂ := by
  obtain ⟨T₁, hT₁, T₂, hT₂, i₁, i₂, hne, hpair, hi₁, hi₂, hopp, _⟩ :=
    exists_two_triangles_of_mem_interiorEdges hconf hreg he
  refine ⟨T₁, hT₁, T₂, hT₂, i₁, i₂, hne, hpair, hi₁, hi₂, hopp, ?_⟩
  rw [hpair, Finset.sum_pair hne, edgeIndexOf_eq_of_triangleEdge_eq hi₁,
    edgeIndexOf_eq_of_triangleEdge_eq hi₂]

private lemma setIntegral_triangleEdge_inner_normal (T : Affine.Triangle ℝ Vec2) (i : Fin 3) :
    ∫ y in triangleEdge T i, ⟪y, triangleNormal T i⟫_ℝ ∂(μHE[1] : Measure Vec2) =
      triangleEdgeLength T i * triangleOffset T i := by
  rw [triangleEdge_def,
    setIntegral_segment_euclideanHausdorffMeasure_one _ _ (triangle_point_succ_ne_succ_two T i),
    ← triangleEdgeLength_def, smul_eq_mul]
  congr 1; simp_rw [show ∀ t : ℝ,
      ⟪(1 - t) • T.points (i + 1) + t • T.points (i + 2), triangleNormal T i⟫_ℝ =
        triangleOffset T i from fun t ↦ by
    have h1 : (1 - t) • T.points (i + 1) + t • T.points (i + 2) =
        T.points (i + 1) + t • (T.points (i + 2) - T.points (i + 1)) := by module
    rw [h1, inner_add_left, real_inner_smul_left, inner_sub_triangleNormal_eq_zero,
      mul_zero, add_zero, triangleOffset_def]]; simp

private lemma sum_triangleEdge_inner_normal_eq_two_mul_area (T : Affine.Triangle ℝ Vec2) :
    ∑ i : Fin 3, ∫ y in triangleEdge T i, ⟪y, triangleNormal T i⟫_ℝ ∂(μHE[1] : Measure Vec2) =
      2 * triangleArea T := by
  simp_rw [setIntegral_triangleEdge_inner_normal]
  have hterm : ∀ i : Fin 3, triangleEdgeLength T i * triangleOffset T i =
      2 * triangleArea T + (-(triangleSignedArea T).sign) *
        ⟪T.points i, rot90Vec2 (T.points (i + 2) - T.points (i + 1))⟫_ℝ := fun i ↦ by
    have h1 := triangleOffset_sub_inner_vertex T i; have hne := (triangleEdgeLength_pos T i).ne'
    have hmul : triangleEdgeLength T i * triangleOffset T i =
        2 * triangleArea T + triangleEdgeLength T i * ⟪T.points i, triangleNormal T i⟫_ℝ := by
      have : triangleEdgeLength T i * (triangleOffset T i - ⟪T.points i, triangleNormal T i⟫_ℝ) =
          2 * triangleArea T := by rw [h1]; field_simp [hne]
      linarith
    rw [hmul, triangleNormal_def, real_inner_smul_right]; congr 1; field_simp [hne]
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hdet_sum : ∑ i : Fin 3, ⟪T.points i, rot90Vec2 (T.points (i + 2) - T.points (i + 1))⟫_ℝ =
      4 * triangleSignedArea T := by
    rw [Fin.sum_univ_three]
    simp only [inner_rot90Vec2_eq_det, PiLp.sub_apply, Fin.reduceAdd, triangleSignedArea_def,
      triangleSignedAreaPts_def]; ring
  have hsgn_mul : (triangleSignedArea T).sign * triangleSignedArea T = triangleArea T := by
    rw [triangleArea_def]; rcases lt_or_gt_of_ne (triangleSignedArea_ne_zero T) with h | h
    · rw [Real.sign_of_neg h, abs_of_neg h]; ring
    · rw [Real.sign_of_pos h, abs_of_pos h]; ring
  rw [hdet_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have halg : (-(triangleSignedArea T).sign) * (4 * triangleSignedArea T) =
      -(4 * ((triangleSignedArea T).sign * triangleSignedArea T)) := by ring
  rw [halg, hsgn_mul]; ring

/-- **Boundary edge existence**: every conforming triangulation of a nonempty regular-open planar
domain `Omega` has at least one boundary edge (`(boundaryEdges (Omega : Set Vec2) mesh).Nonempty`).
-/
theorem nonempty_boundaryEdges {Omega : Opens Vec2}
    {mesh : Finset (Affine.Triangle ℝ Vec2)}
    (hconf : IsConformingTriangulation2D (Omega : Set Vec2) mesh)
    (hne : (Omega : Set Vec2).Nonempty)
    (hreg : IsRegularOpen (Omega : Set Vec2)) :
    (boundaryEdges (Omega : Set Vec2) mesh).Nonempty := by
  classical
  by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
  have hsum_zero : ∑ T ∈ mesh, 2 * triangleArea T = 0 := by
    simp_rw [← sum_triangleEdge_inner_normal_eq_two_mul_area]
    rw [sum_triangleEdge_eq_boundary_add_interior Omega, hemp, Finset.sum_empty, zero_add]
    refine Finset.sum_eq_zero fun e he ↦ ?_
    obtain ⟨T₁, _, T₂, _, i₁, i₂, _, _, hi₁, hi₂, hopp, hpair⟩ :=
      sum_incidentTriangles_interiorEdge_eq_add hconf hreg
        (fun T i ↦ ∫ y in triangleEdge T i, ⟪y, triangleNormal T i⟫_ℝ ∂(μHE[1] : Measure Vec2)) he
    rw [hpair, hi₁, hi₂, hopp]; simp_rw [inner_neg_right]; rw [integral_neg, add_neg_cancel]
  have hvol_le : (volume : Measure Vec2) (Omega : Set Vec2) ≤
      ∑ T ∈ mesh, ENNReal.ofReal (triangleArea T) := calc
    (volume : Measure Vec2) (Omega : Set Vec2) ≤ volume (closure (Omega : Set Vec2)) :=
      measure_mono subset_closure
    _ = volume (⋃ T ∈ mesh, T.closedInterior) := by rw [← hconf.1]
    _ ≤ ∑ T ∈ mesh, volume T.closedInterior := measure_biUnion_finset_le _ _
    _ = ∑ T ∈ mesh, ENNReal.ofReal (triangleArea T) := by simp [volume_closedInterior_triangle]
  have hmesh_ne : mesh.Nonempty := by
    by_contra hm_emp; rw [Finset.not_nonempty_iff_eq_empty] at hm_emp
    rw [hm_emp, Finset.sum_empty] at hvol_le
    exact (lt_of_lt_of_le (Omega.isOpen.measure_pos volume hne) hvol_le).false
  obtain ⟨T₀, hT₀⟩ := hmesh_ne
  linarith [Finset.sum_pos' (fun T _ ↦ mul_nonneg zero_le_two (triangleArea_nonneg T))
    ⟨T₀, hT₀, mul_pos two_pos (triangleArea_pos T₀)⟩]

/-- Dual adjacency relation on triangles in `mesh`: `T₁` and `T₂` are distinct and share an
interior edge `e ∈ interiorEdges (Omega : Set Vec2) mesh`. -/
def MeshAdj [DecidableEq (Affine.Triangle ℝ Vec2)] (Omega : Opens Vec2)
    (mesh : Finset (Affine.Triangle ℝ Vec2)) (T₁ T₂ : Affine.Triangle ℝ Vec2) : Prop :=
  T₁ ∈ mesh ∧ T₂ ∈ mesh ∧ T₁ ≠ T₂ ∧
    ∃ e ∈ interiorEdges (Omega : Set Vec2) mesh, incidentTriangles mesh e = {T₁, T₂}

theorem meshAdj_def [DecidableEq (Affine.Triangle ℝ Vec2)] (Omega : Opens Vec2)
    (mesh : Finset (Affine.Triangle ℝ Vec2)) (T₁ T₂ : Affine.Triangle ℝ Vec2) :
    MeshAdj Omega mesh T₁ T₂ ↔ T₁ ∈ mesh ∧ T₂ ∈ mesh ∧ T₁ ≠ T₂ ∧
      ∃ e ∈ interiorEdges (Omega : Set Vec2) mesh, incidentTriangles mesh e = {T₁, T₂} := by rfl

private lemma meshAdj_symm [DecidableEq (Affine.Triangle ℝ Vec2)] {Omega : Opens Vec2}
    {mesh : Finset (Affine.Triangle ℝ Vec2)} {T₁ T₂ : Affine.Triangle ℝ Vec2}
    (h : MeshAdj Omega mesh T₁ T₂) : MeshAdj Omega mesh T₂ T₁ := by
  obtain ⟨h₁, h₂, hne, e, he, hpair⟩ := h
  exact ⟨h₂, h₁, hne.symm, e, he, hpair.trans (Finset.pair_comm T₁ T₂)⟩

private lemma not_isPreconnected_of_open_split {S U₁ U₂ : Set Vec2} (hS : IsPreconnected S)
    (hU₁ : IsOpen U₁) (hU₂ : IsOpen U₂) (hcov : S ⊆ U₁ ∪ U₂) (hdisj : Disjoint U₁ U₂)
    (h1 : (S ∩ U₁).Nonempty) (h2 : (S ∩ U₂).Nonempty) : False :=
  (isPreconnected_iff_subset_of_disjoint.mp hS U₁ U₂ hU₁ hU₂ hcov
    (by rw [Set.disjoint_iff_inter_eq_empty.mp hdisj, inter_empty])).elim
    (fun hs ↦ let ⟨_, hpS, hp2⟩ := h2; Set.disjoint_left.mp hdisj (hs hpS) hp2)
    (fun hs ↦ let ⟨_, hpS, hp1⟩ := h1; Set.disjoint_left.mp hdisj hp1 (hs hpS))

private lemma isConnected_puncturedBall (x : Vec2) {r : ℝ} (hr : 0 < r) :
    IsConnected (Metric.ball x r \ {x}) := by
  let S : Set Vec2 := Metric.ball x r \ {x}
  have hseg : ∀ {u w : Vec2}, 0 < ‖u‖ → ‖u‖ < r → 0 < ‖w‖ → ‖w‖ < r →
      (∀ t ∈ Icc (0 : ℝ) 1, (1 - t) • u + t • w ≠ 0) → JoinedIn S (x + u) (x + w) := by
    intro u w _ hur _ hwr havoid; refine ⟨
      { toFun := fun t ↦ x + ((1 - (t : ℝ)) • u + (t : ℝ) • w)
        continuous_toFun := continuous_const.add
          (((continuous_const.sub continuous_subtype_val).smul continuous_const).add
            (continuous_subtype_val.smul continuous_const))
        source' := by simp
        target' := by simp }, fun t ↦ ?_⟩
    have ht : (t : ℝ) ∈ Icc (0 : ℝ) 1 := t.2
    refine ⟨?_, fun heq ↦ havoid t ht (by simpa using heq)⟩
    change ‖(x + ((1 - (t : ℝ)) • u + (t : ℝ) • w)) - x‖ < r; rw [add_sub_cancel_left]
    calc ‖(1 - (t : ℝ)) • u + (t : ℝ) • w‖ ≤ ‖(1 - (t : ℝ)) • u‖ + ‖(t : ℝ) • w‖ := norm_add_le _ _
      _ = (1 - (t : ℝ)) * ‖u‖ + (t : ℝ) * ‖w‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ht.2),
            Real.norm_of_nonneg ht.1]
      _ < (1 - (t : ℝ)) * r + (t : ℝ) * r := by
          rcases eq_or_lt_of_le ht.1 with ht0 | ht0
          · rw [← ht0]; linarith
          · linarith [mul_le_mul_of_nonneg_left hur.le (sub_nonneg.mpr ht.2),
              mul_lt_mul_of_pos_left hwr ht0]
      _ = r := by ring
  set u₀ : Vec2 := (r / 2) • vec2 1 0; set w : Vec2 := (r / 2) • vec2 0 1
  have hu₀_n : ‖u₀‖ = r / 2 := by
    have hn : ‖vec2 1 0‖ = 1 :=
      (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by rw [norm_vec2_sq]; norm_num)
    rw [norm_smul, hn, mul_one, Real.norm_of_nonneg (by positivity)]
  have hw_n : ‖w‖ = r / 2 := by
    have hn : ‖vec2 0 1‖ = 1 :=
      (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by rw [norm_vec2_sq]; norm_num)
    rw [norm_smul, hn, mul_one, Real.norm_of_nonneg (by positivity)]
  have hu₀0 : 0 < ‖u₀‖ := by rw [hu₀_n]; positivity
  have hw0 : 0 < ‖w‖ := by rw [hw_n]; positivity
  have huw : ⟪u₀, w⟫_ℝ = 0 := by rw [inner_eq_coord_sum]; simp [u₀, w, vec2_zero, vec2_one]
  refine IsPathConnected.isConnected ⟨x + u₀,
    ⟨by simpa [Metric.mem_ball, dist_eq_norm, hu₀_n] using half_lt_self hr,
      fun heq ↦ hu₀0.ne' (norm_eq_zero.mpr (by simpa using heq))⟩, fun b hb ↦ ?_⟩
  set v : Vec2 := b - x; rw [← add_sub_cancel x b]
  have hv0 : 0 < ‖v‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hb.2)
  have hvr : ‖v‖ < r := by simpa [v, Metric.mem_ball, dist_eq_norm] using hb.1
  by_cases h0 : ∀ t ∈ Icc (0 : ℝ) 1, (1 - t) • u₀ + t • v ≠ 0
  · exact hseg hu₀0 (by rw [hu₀_n]; linarith) hv0 hvr h0
  · push Not at h0; obtain ⟨t₀, _, hcomb0⟩ := h0
    have hvw : ⟪v, w⟫_ℝ = 0 := by
      have ht₀ : t₀ ≠ 0 := fun h ↦ hu₀0.ne' (norm_eq_zero.mpr (by simpa [h] using hcomb0))
      have := congrArg (fun z : Vec2 ↦ ⟪z, w⟫_ℝ) hcomb0
      rw [inner_add_left, real_inner_smul_left, huw, mul_zero, zero_add,
        real_inner_smul_left, inner_zero_left] at this
      exact (mul_eq_zero.mp (by linarith : t₀ * ⟪v, w⟫_ℝ = 0)).resolve_left ht₀
    have horth : ∀ (a c : Vec2), 0 < ‖a‖ → 0 < ‖c‖ → ⟪a, c⟫_ℝ = 0 →
        ∀ t ∈ Icc (0 : ℝ) 1, (1 - t) • a + t • c ≠ 0 := fun a c ha hc hac t _ hz ↦ by
      have h1 := congrArg (fun z : Vec2 ↦ ⟪z, c⟫_ℝ) hz
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, hac,
        real_inner_self_eq_norm_sq, inner_zero_left] at h1
      have ht0 : t = 0 := (mul_eq_zero.mp (by linarith)).resolve_right (pow_ne_zero 2 hc.ne')
      rw [ht0, sub_zero, one_smul, zero_smul, add_zero] at hz; exact ha.ne' (norm_eq_zero.mpr hz)
    exact (hseg hu₀0 (by rw [hu₀_n]; linarith) hw0 (by rw [hw_n]; linarith)
        (horth u₀ w hu₀0 hw0 huw)).trans
      (hseg hw0 (by rw [hw_n]; linarith) hv0 hvr fun t ht hz ↦
        horth v w hv0 hw0 hvw (1 - t) ⟨sub_nonneg.mpr ht.2, sub_le_self _ ht.1⟩
          (by simpa [sub_sub_cancel, add_comm] using hz))

private lemma openTriangle_subset_interior_biUnion {F : Finset (Affine.Triangle ℝ Vec2)}
    {T : Affine.Triangle ℝ Vec2} (hTF : T ∈ F) :
    openTriangle T ⊆ interior (⋃ T' ∈ F, T'.closedInterior) :=
  interior_maximal ((openTriangle_subset_closedInterior T).trans (subset_biUnion_of_mem hTF))
    (isOpen_openTriangle T)

private lemma volume_biUnion_triangle_boundary_eq_zero (mesh : Finset (Affine.Triangle ℝ Vec2)) :
    (volume : Measure Vec2) (⋃ T ∈ mesh, (T.closedInterior \ openTriangle T)) = 0 := by
  refine le_antisymm ((measure_biUnion_finset_le _ _).trans_eq (Finset.sum_eq_zero fun T _ ↦ ?_))
    bot_le
  rw [measure_sdiff (openTriangle_subset_closedInterior T) (isOpen_openTriangle T).nullMeasurableSet
    (by rw [volume_openTriangle]; exact ENNReal.ofReal_ne_top),
    volume_closedInterior_triangle, volume_openTriangle, tsub_self]

private lemma volume_sdiff_biUnion_openTriangle_eq_zero {Omega : Opens Vec2}
    {mesh : Finset (Affine.Triangle ℝ Vec2)}
    (hconf : IsConformingTriangulation2D (Omega : Set Vec2) mesh) :
    (volume : Measure Vec2) ((Omega : Set Vec2) \ ⋃ T ∈ mesh, openTriangle T) = 0 := by
  refine measure_mono_null (fun x ⟨hx_om, hx_not⟩ ↦ ?_)
    (volume_biUnion_triangle_boundary_eq_zero mesh)
  have hx_cl : x ∈ closure (Omega : Set Vec2) := subset_closure hx_om
  rw [← hconf.1, mem_iUnion₂] at hx_cl
  obtain ⟨T, hT, hxT⟩ := hx_cl; exact mem_biUnion hT ⟨hxT, fun hxo ↦ hx_not (mem_biUnion hT hxo)⟩

/-- **Dual-graph connectivity**: on any connected regular-open domain `Omega`, the dual adjacency
graph of a conforming triangulation `mesh` is connected. -/
theorem dual_graph_connected [DecidableEq (Affine.Triangle ℝ Vec2)] {Omega : Opens Vec2}
    {mesh : Finset (Affine.Triangle ℝ Vec2)}
    (hconf : IsConformingTriangulation2D (Omega : Set Vec2) mesh)
    (hreg : IsRegularOpen (Omega : Set Vec2))
    (hconn : IsConnected (Omega : Set Vec2)) :
    ∀ T₁ ∈ mesh, ∀ T₂ ∈ mesh, Relation.ReflTransGen (MeshAdj Omega mesh) T₁ T₂ := by
  classical
  intro T₁ hT₁; let C := mesh.filter fun T ↦ Relation.ReflTransGen (MeshAdj Omega mesh) T₁ T
  let D_comp := mesh \ C
  by_contra hnot_all; push Not at hnot_all; obtain ⟨T₂, hT₂, hnot_reach⟩ := hnot_all
  have hT₁_C : T₁ ∈ C := Finset.mem_filter.mpr ⟨hT₁, Relation.ReflTransGen.refl⟩
  have hT₂_D : T₂ ∈ D_comp :=
    Finset.mem_sdiff.mpr ⟨hT₂, fun hC ↦ hnot_reach (Finset.mem_filter.mp hC).2⟩
  let U₁ : Set Vec2 := (Omega : Set Vec2) ∩ interior (⋃ T ∈ C, T.closedInterior)
  let U₂ : Set Vec2 := (Omega : Set Vec2) ∩ interior (⋃ T ∈ D_comp, T.closedInterior)
  have hU₁_ne : ((Omega : Set Vec2) ∩ U₁).Nonempty :=
    let ⟨p, hp⟩ := nonempty_openTriangle T₁
    let hp_om := openTriangle_subset_of_isConformingTriangulation2D hconf hreg hT₁ hp
    ⟨p, hp_om, hp_om, openTriangle_subset_interior_biUnion hT₁_C hp⟩
  have hU₂_ne : ((Omega : Set Vec2) ∩ U₂).Nonempty :=
    let ⟨p, hp⟩ := nonempty_openTriangle T₂
    let hp_om := openTriangle_subset_of_isConformingTriangulation2D hconf hreg hT₂ hp
    ⟨p, hp_om, hp_om, openTriangle_subset_interior_biUnion hT₂_D hp⟩
  have hdisj : Disjoint U₁ U₂ := by
    rw [Set.disjoint_left]; intro x hx₁ hx₂
    obtain ⟨r₁, hr₁, hb₁⟩ := Metric.isOpen_iff.mp isOpen_interior x hx₁.2
    obtain ⟨r₂, hr₂, hb₂⟩ := Metric.isOpen_iff.mp isOpen_interior x hx₂.2
    obtain ⟨y, hy_ball, hy_not_bdry⟩ := nonempty_sdiff_of_isOpen_of_measure_zero Metric.isOpen_ball
      ⟨x, Metric.mem_ball_self (lt_min hr₁ hr₂)⟩ (volume_biUnion_triangle_boundary_eq_zero mesh)
    have hy_in_side : ∀ {F : Finset (Affine.Triangle ℝ Vec2)}, F ⊆ mesh →
        y ∈ interior (⋃ T' ∈ F, T'.closedInterior) → ∃ T ∈ F, y ∈ openTriangle T := by
      intro F hF hyF; have hy_cl := interior_subset hyF; rw [mem_iUnion₂] at hy_cl
      obtain ⟨T, hTF, hyT⟩ := hy_cl; refine ⟨T, hTF, ?_⟩
      by_contra hyo; exact hy_not_bdry (mem_biUnion (hF hTF) ⟨hyT, hyo⟩)
    obtain ⟨Ta, hTaC, hyTa⟩ := hy_in_side (Finset.filter_subset _ mesh)
      (hb₁ (Metric.ball_subset_ball (min_le_left _ _) hy_ball))
    obtain ⟨Tb, hTbD, hyTb⟩ := hy_in_side Finset.sdiff_subset
      (hb₂ (Metric.ball_subset_ball (min_le_right _ _) hy_ball))
    exact Set.disjoint_left.mp (hconf.2.1 Ta (Finset.mem_filter.mp hTaC).1
      Tb (Finset.mem_sdiff.mp hTbD).1
      (fun heq ↦ (Finset.mem_sdiff.mp hTbD).2 (heq ▸ hTaC))) hyTa hyTb
  have hcov : (Omega : Set Vec2) ⊆ U₁ ∪ U₂ := by
    intro x hx; obtain ⟨r₀, hr₀, hb_om⟩ := Metric.isOpen_iff.mp Omega.isOpen x hx
    obtain ⟨r₁, hr₁, hball_tri, hball_edge, hball_vert⟩ := exists_ball_avoiding_mesh_sets mesh x
    set r : ℝ := min r₀ r₁; have hr : 0 < r := lt_min hr₀ hr₁
    let star := mesh.filter fun T ↦ x ∈ T.closedInterior
    let starC := star ∩ C; let starD := star \ C
    have hstar_ball : Metric.ball x r ⊆ ⋃ T ∈ star, T.closedInterior := by
      intro y hy; have hy_cl : y ∈ closure (Omega : Set Vec2) :=
        subset_closure (hb_om (Metric.ball_subset_ball (min_le_left _ _) hy))
      rw [← hconf.1, mem_iUnion₂] at hy_cl; obtain ⟨T, hT, hyT⟩ := hy_cl
      have hxT : x ∈ T.closedInterior := by
        by_contra hxT; exact Set.disjoint_left.mp (hball_tri T hT hxT)
          (Metric.ball_subset_ball (min_le_right _ _) hy) hyT
      exact mem_biUnion (Finset.mem_filter.mpr ⟨hT, hxT⟩) hyT
    have hstar_one_side : starC = ∅ ∨ starD = ∅ := by
      by_contra hboth; push Not at hboth; let B_punc : Set Vec2 := Metric.ball x r \ {x}
      let V₁ : Set Vec2 := Metric.ball x r ∩ interior (⋃ T ∈ starC, T.closedInterior)
      let V₂ : Set Vec2 := Metric.ball x r ∩ interior (⋃ T ∈ starD, T.closedInterior)
      have hV_side_ne : ∀ {F : Finset (Affine.Triangle ℝ Vec2)}, F ⊆ star → F.Nonempty →
          (B_punc ∩ (Metric.ball x r ∩ interior (⋃ T ∈ F, T.closedInterior))).Nonempty := by
        intro F hF ⟨T, hTF⟩
        obtain ⟨q, hq_op, hq_b⟩ :=
          exists_mem_openTriangle_in_ball (Finset.mem_filter.mp (hF hTF)).2 hr
        obtain ⟨p, ⟨hp_b, hp_op⟩, hp_ne⟩ := nonempty_sdiff_of_isOpen_of_measure_zero
          (Metric.isOpen_ball.inter (isOpen_openTriangle T)) ⟨q, hq_b, hq_op⟩
          (measure_singleton x)
        exact ⟨p, ⟨hp_b, hp_ne⟩, hp_b, openTriangle_subset_interior_biUnion hTF hp_op⟩
      have hV_disj : Disjoint V₁ V₂ := hdisj.mono
        (inter_subset_inter ((Metric.ball_subset_ball (min_le_left _ _)).trans hb_om)
          (interior_mono (biUnion_mono Finset.inter_subset_right fun _ _ ↦ Subset.rfl)))
        (inter_subset_inter ((Metric.ball_subset_ball (min_le_left _ _)).trans hb_om)
          (interior_mono (biUnion_mono (fun T hT ↦ Finset.mem_sdiff.mpr
            ⟨(Finset.mem_filter.mp (Finset.mem_sdiff.mp hT).1).1,
              (Finset.mem_sdiff.mp hT).2⟩) fun _ _ ↦ Subset.rfl)))
      have hV_cov : B_punc ⊆ V₁ ∪ V₂ := by
        intro z ⟨hz_ball, hz_ne_x⟩; by_cases hz_edge : ∃ e ∈ meshEdges mesh, z ∈ e
        · obtain ⟨e, he, hze⟩ := hz_edge
          have hxe : x ∈ e := by
            by_contra hxe; exact Set.disjoint_left.mp (hball_edge e he hxe)
              (Metric.ball_subset_ball (min_le_right _ _) hz_ball) hze
          have he_int : e ∈ interiorEdges (Omega : Set Vec2) mesh := by
            rw [mem_interiorEdges_iff]; refine ⟨he, fun hsub ↦ ?_⟩
            have hzf := hsub hze; rw [frontier, Omega.isOpen.interior_eq] at hzf
            exact hzf.2 (hb_om (Metric.ball_subset_ball (min_le_left _ _) hz_ball))
          obtain ⟨Ta, hTa, Tb, hTb, ia, ib, hne_ab, hpair, hia, hib, hopp, _⟩ :=
            exists_two_triangles_of_mem_interiorEdges hconf hreg he_int
          have hTa_star : Ta ∈ star :=
            Finset.mem_filter.mpr ⟨hTa, triangleEdge_subset_closedInterior Ta ia (hia ▸ hxe)⟩
          have hTb_star : Tb ∈ star :=
            Finset.mem_filter.mpr ⟨hTb, triangleEdge_subset_closedInterior Tb ib (hib ▸ hxe)⟩
          have hadj_ab : MeshAdj Omega mesh Ta Tb := ⟨hTa, hTb, hne_ab, e, he_int, hpair⟩
          have hequiv : Ta ∈ C ↔ Tb ∈ C :=
            ⟨fun hCa ↦ Finset.mem_filter.mpr
              ⟨hTb, (Finset.mem_filter.mp hCa).2.trans (Relation.ReflTransGen.single hadj_ab)⟩,
             fun hCb ↦ Finset.mem_filter.mpr
              ⟨hTa, (Finset.mem_filter.mp hCb).2.trans
                (Relation.ReflTransGen.single (meshAdj_symm hadj_ab))⟩⟩
          have hz_int_ab := relintSegment_subset_interior_union_two_triangles (hia.trans hib.symm)
            hopp (mem_relintSegment_of_mem_edge_not_vert (hia.symm ▸ hze)
              (fun h1 ↦ hball_vert z (mem_meshVertices_iff.mpr ⟨Ta, hTa, ia + 1, h1.symm⟩)
                hz_ne_x (Metric.ball_subset_ball (min_le_right _ _) hz_ball))
              (fun h2 ↦ hball_vert z (mem_meshVertices_iff.mpr ⟨Ta, hTa, ia + 2, h2.symm⟩)
                hz_ne_x (Metric.ball_subset_ball (min_le_right _ _) hz_ball)))
          have hside : ∀ {F : Finset (Affine.Triangle ℝ Vec2)}, Ta ∈ F → Tb ∈ F →
              z ∈ Metric.ball x r ∩ interior (⋃ T ∈ F, T.closedInterior) := fun hFa hFb ↦
            ⟨hz_ball, interior_mono (union_subset (subset_biUnion_of_mem hFa)
              (subset_biUnion_of_mem hFb)) hz_int_ab⟩
          by_cases hTaC : Ta ∈ C
          · exact Or.inl (hside (Finset.mem_inter.mpr ⟨hTa_star, hTaC⟩)
              (Finset.mem_inter.mpr ⟨hTb_star, hequiv.mp hTaC⟩))
          · exact Or.inr (hside (Finset.mem_sdiff.mpr ⟨hTa_star, hTaC⟩)
              (Finset.mem_sdiff.mpr ⟨hTb_star, fun h ↦ hTaC (hequiv.mpr h)⟩))
        · push Not at hz_edge
          have hz_star := hstar_ball hz_ball; rw [mem_iUnion₂] at hz_star
          obtain ⟨T, hT_star, hzT⟩ := hz_star; have hz_open : z ∈ openTriangle T := by
            by_contra hnot; obtain ⟨i, hzi⟩ := exists_triangleEdge_of_closed_not_open hzT hnot
            exact hz_edge (triangleEdge T i)
              (mem_meshEdges_iff.mpr ⟨T, (Finset.mem_filter.mp hT_star).1, i, rfl⟩) hzi
          by_cases hTC : T ∈ C
          · exact Or.inl ⟨hz_ball,
              openTriangle_subset_interior_biUnion (Finset.mem_inter.mpr ⟨hT_star, hTC⟩) hz_open⟩
          · exact Or.inr ⟨hz_ball,
              openTriangle_subset_interior_biUnion (Finset.mem_sdiff.mpr ⟨hT_star, hTC⟩) hz_open⟩
      exact False.elim (not_isPreconnected_of_open_split
        (isConnected_puncturedBall x hr).isPreconnected
        (Metric.isOpen_ball.inter isOpen_interior) (Metric.isOpen_ball.inter isOpen_interior)
        hV_cov hV_disj (hV_side_ne Finset.inter_subset_left hboth.1)
        (hV_side_ne Finset.sdiff_subset hboth.2))
    have hstar_to_U : ∀ {F : Finset (Affine.Triangle ℝ Vec2)}, star ⊆ F →
        x ∈ (Omega : Set Vec2) ∩ interior (⋃ T ∈ F, T.closedInterior) := fun hsub ↦
      ⟨hx, interior_maximal (hstar_ball.trans (biUnion_mono hsub fun _ _ ↦ Subset.rfl))
        Metric.isOpen_ball (Metric.mem_ball_self hr)⟩
    rcases hstar_one_side with hC0 | hD0
    · exact Or.inr (hstar_to_U fun T hT ↦ Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp hT).1,
        fun hTC ↦ (Finset.notMem_empty T) (hC0 ▸ Finset.mem_inter.mpr ⟨hT, hTC⟩)⟩)
    · exact Or.inl (hstar_to_U fun T hT ↦ by
        by_contra hTC; exact (Finset.notMem_empty T) (hD0 ▸ Finset.mem_sdiff.mpr ⟨hT, hTC⟩))
  exact not_isPreconnected_of_open_split hconn.isPreconnected
    (Omega.isOpen.inter isOpen_interior) (Omega.isOpen.inter isOpen_interior)
    hcov hdisj hU₁_ne hU₂_ne

end IncidenceAndConnectivity

/-! ### 3. Broken Piecewise-Polynomial Spaces and Elementwise Integration -/

section BrokenPolynomialSpace

/-- Broken piecewise-polynomial space $\mathbb{P}_k(\mathcal{T}_h) \subset L^2(\Omega)$: the
`ℝ`-submodule spanned by `L^2(Ω)` functions agreeing almost everywhere on each open element
`openTriangle T` (`T ∈ mesh`) with a polynomial of total degree at most `k`. -/
def brokenPolySpace (Omega : Opens Vec2) (mesh : Finset (Affine.Triangle ℝ Vec2)) (k : ℕ) :
    Submodule ℝ (Lp ℝ 2 (volume.restrict (Omega : Set Vec2))) :=
  Submodule.span ℝ {v : Lp ℝ 2 (volume.restrict (Omega : Set Vec2)) |
    ∀ T ∈ mesh, ∃ q ∈ Module.polyFunSubmodule Vec2 k,
      (v : Vec2 → ℝ) =ᵐ[volume.restrict (openTriangle T)] q}

theorem brokenPolySpace_def (Omega : Opens Vec2) (mesh : Finset (Affine.Triangle ℝ Vec2)) (k : ℕ) :
    brokenPolySpace Omega mesh k =
      Submodule.span ℝ {v : Lp ℝ 2 (volume.restrict (Omega : Set Vec2)) |
        ∀ T ∈ mesh, ∃ q ∈ Module.polyFunSubmodule Vec2 k,
          (v : Vec2 → ℝ) =ᵐ[volume.restrict (openTriangle T)] q} := by rfl

/-- Membership characterization for `brokenPolySpace` whenever every element `openTriangle T`
(`T ∈ mesh`) lies inside `Omega`. -/
theorem mem_brokenPolySpace_iff {Omega : Opens Vec2} {mesh : Finset (Affine.Triangle ℝ Vec2)}
    (hsub : ∀ T ∈ mesh, openTriangle T ⊆ (Omega : Set Vec2)) {k : ℕ}
    {v : Lp ℝ 2 (volume.restrict (Omega : Set Vec2))} :
    v ∈ brokenPolySpace Omega mesh k ↔
      ∀ T ∈ mesh, ∃ q ∈ Module.polyFunSubmodule Vec2 k,
        (v : Vec2 → ℝ) =ᵐ[volume.restrict (openTriangle T)] q := by
  refine ⟨fun hv ↦ ?_, fun hv ↦ Submodule.subset_span hv⟩
  induction hv using Submodule.span_induction with
  | mem _ h => exact h
  | zero => intro T hT; exact ⟨0, Submodule.zero_mem _,
      ae_restrict_of_ae_restrict_of_subset (hsub T hT) (Lp.coeFn_zero ℝ 2 _)⟩
  | add u w _ _ hu hw =>
    intro T hT; obtain ⟨qu, hqu, haeu⟩ := hu T hT; obtain ⟨qw, hqw, haew⟩ := hw T hT
    refine ⟨qu + qw, Submodule.add_mem _ hqu hqw, ?_⟩
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (hsub T hT) (Lp.coeFn_add u w),
      haeu, haew] with x hx hxu hxw
    rw [hx, Pi.add_apply, hxu, hxw]; rfl
  | smul c u _ hu =>
    intro T hT; obtain ⟨qu, hqu, haeu⟩ := hu T hT; refine ⟨c • qu, Submodule.smul_mem _ c hqu, ?_⟩
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (hsub T hT) (Lp.coeFn_smul c u),
      haeu] with x hx hxu
    rw [hx, Pi.smul_apply, hxu]; rfl

private lemma polyFunSubmodule_eq_of_aeEq_openTriangle {T : Affine.Triangle ℝ Vec2} {k : ℕ}
    {q₁ q₂ : Vec2 → ℝ} (hq₁ : q₁ ∈ Module.polyFunSubmodule Vec2 k)
    (hq₂ : q₂ ∈ Module.polyFunSubmodule Vec2 k)
    (hae : q₁ =ᵐ[volume.restrict (openTriangle T)] q₂) : q₁ = q₂ := by
  have hdiff_mem : q₁ - q₂ ∈ Module.polyFunSubmodule Vec2 k := Submodule.sub_mem _ hq₁ hq₂
  have hcont : Continuous (q₁ - q₂) := (contDiff_of_mem_polyFunSubmodule hdiff_mem).continuous
  have hzero : ∀ x ∈ openTriangle T, (q₁ - q₂) x = 0 := by
    intro x hx; by_contra hne
    have hU_pos : 0 < (volume : Measure Vec2) (openTriangle T ∩ {y : Vec2 | (q₁ - q₂) y ≠ 0}) :=
      ((isOpen_openTriangle T).inter (isOpen_ne_fun hcont continuous_const)).measure_pos
        volume ⟨x, hx, hne⟩
    have hae' : ∀ᵐ y ∂volume, y ∈ openTriangle T → q₁ y = q₂ y :=
      (ae_restrict_iff' (isOpen_openTriangle T).measurableSet).mp hae
    exact hU_pos.ne' (measure_mono_null
      (fun y hy ↦ by intro hnot; exact hy.2 (sub_eq_zero.mpr (hnot hy.1))) hae')
  have hint : (interior (openTriangle T)).Nonempty := by
    rw [(isOpen_openTriangle T).interior_eq]; exact nonempty_openTriangle T
  exact sub_eq_zero.mp (FiniteElement.polyFunSubmodule_eq_zero_of_eqOn_zero hint hdiff_mem hzero)

/-- Canonical local polynomial restriction `v|_T ∈ ℙ_k(ℝ²)` of `v ∈ brokenPolySpace Omega mesh k`
to an element `T ∈ mesh`. -/
def brokenPolyAt {Omega : Opens Vec2} {mesh : Finset (Affine.Triangle ℝ Vec2)} {k : ℕ}
    (v : brokenPolySpace Omega mesh k) {T : Affine.Triangle ℝ Vec2} (_ : T ∈ mesh) :
    Module.polyFunSubmodule Vec2 k := by
  classical
  exact if h : ∃ q ∈ Module.polyFunSubmodule Vec2 k,
      (v.1 : Vec2 → ℝ) =ᵐ[volume.restrict (openTriangle T)] q
    then ⟨h.choose, h.choose_spec.1⟩ else 0

theorem brokenPolyAt_ae {Omega : Opens Vec2} {mesh : Finset (Affine.Triangle ℝ Vec2)}
    (hsub : ∀ T ∈ mesh, openTriangle T ⊆ (Omega : Set Vec2)) {k : ℕ}
    (v : brokenPolySpace Omega mesh k) {T : Affine.Triangle ℝ Vec2} (hT : T ∈ mesh) :
    (v.1 : Vec2 → ℝ) =ᵐ[volume.restrict (openTriangle T)] (brokenPolyAt v hT : Vec2 → ℝ) := by
  classical
  have hex := (mem_brokenPolySpace_iff hsub).mp v.2 T hT
  rw [brokenPolyAt]; split_ifs with h'
  · exact h'.choose_spec.2
  · exact False.elim (h' hex)

theorem brokenPolyAt_unique {Omega : Opens Vec2} {mesh : Finset (Affine.Triangle ℝ Vec2)}
    (hsub : ∀ T ∈ mesh, openTriangle T ⊆ (Omega : Set Vec2)) {k : ℕ}
    (v : brokenPolySpace Omega mesh k) {T : Affine.Triangle ℝ Vec2} (hT : T ∈ mesh)
    {q : Vec2 → ℝ} (hq : q ∈ Module.polyFunSubmodule Vec2 k)
    (hae : (v.1 : Vec2 → ℝ) =ᵐ[volume.restrict (openTriangle T)] q) :
    brokenPolyAt v hT = ⟨q, hq⟩ := by
  ext1; exact polyFunSubmodule_eq_of_aeEq_openTriangle (brokenPolyAt v hT).2 hq
    ((brokenPolyAt_ae hsub v hT).symm.trans hae)

@[simp]
theorem brokenPolyAt_zero {Omega : Opens Vec2} {mesh : Finset (Affine.Triangle ℝ Vec2)}
    (hsub : ∀ T ∈ mesh, openTriangle T ⊆ (Omega : Set Vec2)) {k : ℕ}
    {T : Affine.Triangle ℝ Vec2} (hT : T ∈ mesh) :
    brokenPolyAt (0 : brokenPolySpace Omega mesh k) hT = 0 :=
  brokenPolyAt_unique hsub 0 hT (Submodule.zero_mem _)
    (ae_restrict_of_ae_restrict_of_subset (hsub T hT) (Lp.coeFn_zero ℝ 2 _))

@[simp]
theorem brokenPolyAt_add {Omega : Opens Vec2} {mesh : Finset (Affine.Triangle ℝ Vec2)}
    (hsub : ∀ T ∈ mesh, openTriangle T ⊆ (Omega : Set Vec2)) {k : ℕ}
    (u v : brokenPolySpace Omega mesh k) {T : Affine.Triangle ℝ Vec2} (hT : T ∈ mesh) :
    brokenPolyAt (u + v) hT = brokenPolyAt u hT + brokenPolyAt v hT := by
  refine brokenPolyAt_unique hsub (u + v) hT
    (Submodule.add_mem _ (brokenPolyAt u hT).2 (brokenPolyAt v hT).2) ?_
  filter_upwards [ae_restrict_of_ae_restrict_of_subset (hsub T hT) (Lp.coeFn_add u.1 v.1),
    brokenPolyAt_ae hsub u hT, brokenPolyAt_ae hsub v hT] with x hx hxu hxv
  rw [Submodule.coe_add, hx, Pi.add_apply, hxu, hxv]; rfl

@[simp]
theorem brokenPolyAt_smul {Omega : Opens Vec2} {mesh : Finset (Affine.Triangle ℝ Vec2)}
    (hsub : ∀ T ∈ mesh, openTriangle T ⊆ (Omega : Set Vec2)) {k : ℕ}
    (c : ℝ) (v : brokenPolySpace Omega mesh k) {T : Affine.Triangle ℝ Vec2} (hT : T ∈ mesh) :
    brokenPolyAt (c • v) hT = c • brokenPolyAt v hT := by
  refine brokenPolyAt_unique hsub (c • v) hT (Submodule.smul_mem _ c (brokenPolyAt v hT).2) ?_
  filter_upwards [ae_restrict_of_ae_restrict_of_subset (hsub T hT) (Lp.coeFn_smul c v.1),
    brokenPolyAt_ae hsub v hT] with x hx hxv
  rw [Submodule.coe_smul, hx, Pi.smul_apply, hxv]; rfl

/-- Elementwise restriction map `brokenPolySpace Omega mesh k →ₗ[ℝ] (mesh → ℙ_k(ℝ²))`. -/
def brokenPolyEvalLM (Omega : Opens Vec2) (mesh : Finset (Affine.Triangle ℝ Vec2))
    (hsub : ∀ T ∈ mesh, openTriangle T ⊆ (Omega : Set Vec2)) (k : ℕ) :
    brokenPolySpace Omega mesh k →ₗ[ℝ] (mesh → Module.polyFunSubmodule Vec2 k) where
  toFun v T := brokenPolyAt v T.2
  map_add' u v := funext fun T ↦ brokenPolyAt_add hsub u v T.2
  map_smul' c v := funext fun T ↦ brokenPolyAt_smul hsub c v T.2

theorem brokenPolyEvalLM_apply {Omega : Opens Vec2} {mesh : Finset (Affine.Triangle ℝ Vec2)}
    (hsub : ∀ T ∈ mesh, openTriangle T ⊆ (Omega : Set Vec2)) (k : ℕ)
    (v : brokenPolySpace Omega mesh k) (T : mesh) :
    brokenPolyEvalLM Omega mesh hsub k v T = brokenPolyAt v T.2 := by rfl

theorem brokenPolyEvalLM_injective {Omega : Opens Vec2} {mesh : Finset (Affine.Triangle ℝ Vec2)}
    (hconf : IsConformingTriangulation2D (Omega : Set Vec2) mesh)
    (hreg : IsRegularOpen (Omega : Set Vec2)) (k : ℕ) :
    Function.Injective (brokenPolyEvalLM Omega mesh
      (fun _ hT ↦ openTriangle_subset_of_isConformingTriangulation2D hconf hreg hT) k) := by
  have hsub : ∀ T ∈ mesh, openTriangle T ⊆ (Omega : Set Vec2) :=
    fun _ hT ↦ openTriangle_subset_of_isConformingTriangulation2D hconf hreg hT
  intro u v huv; ext1; rw [Lp.ext_iff]; have hae_un : ∀ T ∈ mesh,
      ∀ᵐ x ∂volume, x ∈ openTriangle T → (u.1 : Vec2 → ℝ) x = (v.1 : Vec2 → ℝ) x := fun T hT ↦ by
    have hbeq : brokenPolyAt u hT = brokenPolyAt v hT := congrFun huv ⟨T, hT⟩
    have hae_v := brokenPolyAt_ae hsub v hT
    rw [← hbeq] at hae_v
    exact (ae_restrict_iff' (isOpen_openTriangle T).measurableSet).mp
      ((brokenPolyAt_ae hsub u hT).trans hae_v.symm)
  have hae_all : ∀ᵐ x ∂volume,
      x ∈ (Omega : Set Vec2) → (u.1 : Vec2 → ℝ) x = (v.1 : Vec2 → ℝ) x := by
    filter_upwards [(ae_ball_iff mesh.countable_toSet).mpr hae_un,
      compl_mem_ae_iff.mpr (volume_sdiff_biUnion_openTriangle_eq_zero hconf)] with x hxT hxnd hx_om
    by_cases hun : x ∈ ⋃ T ∈ mesh, openTriangle T
    · obtain ⟨T, hT, hx_open⟩ := mem_iUnion₂.mp hun; exact hxT T hT hx_open
    · exact False.elim (hxnd ⟨hx_om, hun⟩)
  exact (ae_restrict_iff' Omega.isOpen.measurableSet).mpr hae_all

/-- Finite-dimensionality of `brokenPolySpace Omega mesh k` on a conforming triangulation. -/
theorem finiteDimensional_brokenPolySpace {Omega : Opens Vec2}
    {mesh : Finset (Affine.Triangle ℝ Vec2)}
    (hconf : IsConformingTriangulation2D (Omega : Set Vec2) mesh)
    (hreg : IsRegularOpen (Omega : Set Vec2)) (k : ℕ) :
    FiniteDimensional ℝ (brokenPolySpace Omega mesh k) :=
  FiniteDimensional.of_injective _ (brokenPolyEvalLM_injective hconf hreg k)

/-- Completeness of `brokenPolySpace Omega mesh k` as a closed finite-dimensional subspace of
`L^2(Ω)`. -/
theorem instCompleteSpaceBrokenPolySpace {Omega : Opens Vec2}
    {mesh : Finset (Affine.Triangle ℝ Vec2)}
    (hconf : IsConformingTriangulation2D (Omega : Set Vec2) mesh)
    (hreg : IsRegularOpen (Omega : Set Vec2)) (k : ℕ) :
    CompleteSpace (brokenPolySpace Omega mesh k) := by
  have := finiteDimensional_brokenPolySpace hconf hreg k
  have := (brokenPolySpace Omega mesh k).isClosed_of_finiteDimensional
  exact IsClosed.completeSpace_coe

/-- Elementwise decomposition of Bochner integrals over `Omega` into sums over `openTriangle T`
(`T ∈ mesh`). -/
theorem setIntegral_openTriangle_sum_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Omega : Opens Vec2} {mesh : Finset (Affine.Triangle ℝ Vec2)}
    (hconf : IsConformingTriangulation2D (Omega : Set Vec2) mesh)
    (hreg : IsRegularOpen (Omega : Set Vec2))
    {f : Vec2 → E} (hf : IntegrableOn f (Omega : Set Vec2) volume) :
    ∫ x in (Omega : Set Vec2), f x = ∑ T ∈ mesh, ∫ x in openTriangle T, f x := by
  have hsub : (⋃ T ∈ mesh, openTriangle T) ⊆ (Omega : Set Vec2) :=
    iUnion₂_subset fun _ hT ↦ openTriangle_subset_of_isConformingTriangulation2D hconf hreg hT
  have hae_set : (Omega : Set Vec2) =ᵐ[volume] (⋃ T ∈ mesh, openTriangle T) :=
    ae_eq_set.mpr ⟨volume_sdiff_biUnion_openTriangle_eq_zero hconf,
      by simp [Set.sdiff_eq_empty.mpr hsub]⟩
  rw [setIntegral_congr_set hae_set]
  exact integral_biUnion_finset mesh (fun T _ ↦ (isOpen_openTriangle T).measurableSet)
    hconf.2.1 (fun T hT ↦ hf.mono_set
      (openTriangle_subset_of_isConformingTriangulation2D hconf hreg hT))

/-- Elementwise decomposition of the `L^2(Ω)` inner product on `brokenPolySpace Omega mesh k`. -/
theorem inner_brokenPolySpace_eq_sum {Omega : Opens Vec2}
    {mesh : Finset (Affine.Triangle ℝ Vec2)}
    (hconf : IsConformingTriangulation2D (Omega : Set Vec2) mesh)
    (hreg : IsRegularOpen (Omega : Set Vec2)) {k : ℕ}
    (u v : brokenPolySpace Omega mesh k) :
    inner ℝ u v = ∑ T ∈ mesh.attach,
      ∫ x in openTriangle T.1,
        (brokenPolyAt u T.2 : Vec2 → ℝ) x * (brokenPolyAt v T.2 : Vec2 → ℝ) x := by
  have hsub : ∀ T ∈ mesh, openTriangle T ⊆ (Omega : Set Vec2) :=
    fun _ hT ↦ openTriangle_subset_of_isConformingTriangulation2D hconf hreg hT
  change inner ℝ u.1 v.1 = _; rw [L2.inner_def]
  have hint : IntegrableOn (fun x ↦ (u.1 : Vec2 → ℝ) x * (v.1 : Vec2 → ℝ) x)
      (Omega : Set Vec2) volume := (Lp.memLp u.1).integrable_mul (Lp.memLp v.1)
  have hinner_eq :
      (∫ x in (Omega : Set Vec2), inner ℝ ((u.1 : Vec2 → ℝ) x) ((v.1 : Vec2 → ℝ) x)) =
      ∫ x in (Omega : Set Vec2), (u.1 : Vec2 → ℝ) x * (v.1 : Vec2 → ℝ) x :=
    setIntegral_congr_fun Omega.isOpen.measurableSet fun x _ ↦ by simp [mul_comm]
  rw [hinner_eq, setIntegral_openTriangle_sum_eq hconf hreg hint, ← Finset.sum_attach]
  refine Finset.sum_congr rfl fun T _ ↦ integral_congr_ae ?_
  filter_upwards [brokenPolyAt_ae hsub u T.2, brokenPolyAt_ae hsub v T.2] with x hxu hxv
  rw [hxu, hxv]

end BrokenPolynomialSpace

end FiniteElement.SimplicialSobolev

end
