/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.ConvexPolyhedronSobolev.FacetGaussGreen
public import PaperLib.NumericalAnalysis.FiniteVolume.TPFA.CartesianGrid

import Mathlib.Analysis.Calculus.FDeriv.Mul
import TauCeti.Geometry.Euclidean.Volume.Measure

/-!
# General Conforming Polyhedral Meshes for Hybridizable Discontinuous Galerkin Methods

Formalizes general conforming $d$-dimensional polyhedral finite-element meshes (`PolyhedralMesh`)
on $\Omega \subseteq \mathbb{R}^d$ ($d \ge 1$) without two-point flux approximation (TPFA)
cell-center orthogonality constraints, together with cellwise Gauss--Green and Green's identities,
unconditional interior-facet component-to-boundary reachability, bridges from TPFA admissible
meshes and non-uniform Cartesian grids, and a concrete non-Cartesian 2D simplicial right-triangle
mesh on $(0, 1)^2$.

## Main definitions

* `PaperLib.HybridizableDG.PolyhedralMesh`,
  `PolyhedralMesh.cellMeasure`, `PolyhedralMesh.faceMeasure`,
  `PolyhedralMesh.cellDiam`, `PolyhedralMesh.meshSize`,
  `PolyhedralMesh.incidentCells`, `PolyhedralMesh.faceCell`,
  `PolyhedralMesh.AdjInt`,
  `PolyhedralMesh.ofAdmissibleMesh`, `PolyhedralMesh.ofCartesianGrid`,
  `PaperLib.HybridizableDG.unitSquare2D`,
  `PaperLib.HybridizableDG.splitUnitSquareTriMesh`

## Main results

* `PaperLib.HybridizableDG.PolyhedralMesh.isOpen_cell`,
  `PolyhedralMesh.convex_cell`, `PolyhedralMesh.measurableSet_cell`,
  `PolyhedralMesh.isCompact_closure_cell`, `PolyhedralMesh.isCompact_face`,
  `PolyhedralMesh.measurableSet_face`, `PolyhedralMesh.face_nonempty`,
  `PolyhedralMesh.cellFaces_nonempty`, `PolyhedralMesh.cellMeasure_pos`,
  `PolyhedralMesh.volume_cell_lt_top`, `PolyhedralMesh.euclideanHausdorffMeasure_face_lt_top`,
  `PolyhedralMesh.faceMeasure_pos`, `PolyhedralMesh.cellDiam_pos`,
  `PolyhedralMesh.cellDiam_le_meshSize`, `PolyhedralMesh.meshSize_pos`,
  `PolyhedralMesh.isBounded_closure_domain`, `PolyhedralMesh.isBounded_domain`,
  `PolyhedralMesh.volume_domain_lt_top`, `PolyhedralMesh.mem_intFaces_or_bdryFaces`,
  `PolyhedralMesh.not_mem_intFaces_iff_mem_bdryFaces`, `PolyhedralMesh.incidentCells_nonempty`,
  `PolyhedralMesh.mem_cellFaces_faceCell`, `PolyhedralMesh.otherCell_of_mem_intFaces`,
  `PolyhedralMesh.incidentCells_int`, `PolyhedralMesh.incidentCells_bdry`,
  `PolyhedralMesh.unique_cell_of_mem_bdryFaces`,
  `PolyhedralMesh.exists_polyhedronFacet_of_mem_cellFaces`, `PolyhedralMesh.outNormal_int_neg`
* `PaperLib.HybridizableDG.PolyhedralMesh.setIntegral_cell_trace_fderiv`,
  `PolyhedralMesh.setIntegral_cell_fderiv_apply`,
  `PolyhedralMesh.setIntegral_cell_grad_inner_add_div`
* `PaperLib.HybridizableDG.PolyhedralMesh.AdjInt.symm`,
  `PolyhedralMesh.exists_bdryFace_reachable`, `PolyhedralMesh.bdryFaces_nonempty`

## References

* Bernardo Cockburn, Jayadeep Gopalakrishnan, and Raytcho Lazarov, *Unified Hybridization of
  Discontinuous Galerkin, Mixed, and Continuous Galerkin Methods for Second Order Elliptic
  Problems*, SIAM J. Numer. Anal. 47 (2009), 1319–1365. DOI `10.1137/070706616`.
* Susanne C. Brenner and L. Ridgway Scott, *The Mathematical Theory of Finite Element Methods*,
  Springer, 2008. DOI `10.1007/978-0-387-75934-0`.
* Gary Cohen and Sébastien Pernet, *Finite Element and Discontinuous Galerkin Methods for
  Transient Wave Equations*, Springer, 2017. DOI `10.1007/978-94-017-7761-2`.
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Metric Module Set TauCeti TopologicalSpace
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace PaperLib.HybridizableDG

/-! ### 1. General Conforming Polyhedral Mesh -/

/-- A general conforming $d$-dimensional polyhedral finite-element mesh on
$\Omega \subseteq \mathbb{R}^d$ ($d \ge 1$) without TPFA orthogonality restrictions. -/
structure PolyhedralMesh (d : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin d))) where
  /-- Finite index type of mesh cells (elements). -/
  Cell : Type*
  /-- Finite index type of mesh faces (facets). -/
  Face : Type*
  /-- Fintype instance on cells. -/
  cellFintype : Fintype Cell
  /-- Fintype instance on faces. -/
  faceFintype : Fintype Face
  /-- Nonemptiness of the cell index type. -/
  cellNonempty : Nonempty Cell
  /-- Positive ambient spatial dimension `d ≥ 1`. -/
  dim_pos : 0 < d
  /-- Open polyhedral cell `K ⊆ Ω`. -/
  cell : Cell → Set (EuclideanSpace ℝ (Fin d))
  /-- Every cell is nonempty. -/
  cell_nonempty : ∀ K, (cell K).Nonempty
  /-- Every cell is bounded. -/
  cell_isBounded : ∀ K, Bornology.IsBounded (cell K)
  /-- Every cell admits a finite unit-normal open polyhedron presentation. -/
  cell_polyhedral : ∀ K, ∃ (ι : Type) (_ : Fintype ι)
    (ν : ι → EuclideanSpace ℝ (Fin d)) (c : ι → ℝ),
    (∀ j, ‖ν j‖ = 1) ∧ Pairwise (fun i j ↦ ν i ≠ ν j) ∧
      cell K = openPolyhedron ν c
  /-- Every cell is contained in `Ω`. -/
  cell_subset : ∀ K, cell K ⊆ Ω
  /-- Distinct cells are pairwise disjoint. -/
  cell_pairwise_disjoint : Pairwise (Function.onFun Disjoint cell)
  /-- The closed cells cover `closure Ω`. -/
  iUnion_closure_cell : (⋃ K, closure (cell K)) = closure Ω
  /-- Closed convex face `F`. -/
  face : Face → Set (EuclideanSpace ℝ (Fin d))
  /-- Unit normal direction of the affine hyperplane supporting `face F`. -/
  faceNormal : Face → EuclideanSpace ℝ (Fin d)
  /-- Affine hyperplane offset of `face F`. -/
  faceOffset : Face → ℝ
  /-- `faceNormal F` is a unit vector. -/
  faceNormal_norm : ∀ F, ‖faceNormal F‖ = 1
  /-- `face F` lies in `{x | ⟪x, faceNormal F⟫ = faceOffset F}`. -/
  face_subset_hyperplane : ∀ F, face F ⊆ {x | ⟪x, faceNormal F⟫ = faceOffset F}
  /-- Every face is closed. -/
  face_isClosed : ∀ F, IsClosed (face F)
  /-- Every face is bounded. -/
  face_isBounded : ∀ F, Bornology.IsBounded (face F)
  /-- Every face is convex. -/
  face_convex : ∀ F, Convex ℝ (face F)
  /-- Every face has strictly positive `(d - 1)`-dimensional Euclidean Hausdorff measure. -/
  face_hausdorff_pos : ∀ F, 0 < μHE[d - 1] (face F)
  /-- Distinct faces intersect in a `μHE[d - 1]`-null set. -/
  face_pairwise_null : Pairwise fun F F' ↦ μHE[d - 1] (face F ∩ face F') = 0
  /-- Finite set of faces forming `frontier (cell K)`. -/
  cellFaces : Cell → Finset Face
  /-- The faces of `K` cover `frontier (cell K)`. -/
  frontier_cell_eq : ∀ K, frontier (cell K) = ⋃ F ∈ cellFaces K, face F
  /-- Every face belongs to at least one cell. -/
  iUnion_cellFaces : (⋃ K, (cellFaces K : Set Face)) = univ
  /-- Unit normal to `face F` pointing outward from `cell K`. -/
  outNormal : Cell → Face → EuclideanSpace ℝ (Fin d)
  /-- `outNormal K F` is a unit vector for `F ∈ cellFaces K`. -/
  outNormal_norm : ∀ K, ∀ F ∈ cellFaces K, ‖outNormal K F‖ = 1
  /-- `outNormal K F` is parallel to `faceNormal F`. -/
  outNormal_parallel : ∀ K, ∀ F ∈ cellFaces K,
    outNormal K F = faceNormal F ∨ outNormal K F = -faceNormal F
  /-- `outNormal K F` points strictly outward from `cell K` toward `face F`. -/
  outNormal_strict_outward : ∀ K, ∀ F ∈ cellFaces K,
    ∀ x ∈ cell K, ∀ y ∈ face F, 0 < ⟪y - x, outNormal K F⟫
  /-- Finite set of interior faces. -/
  intFaces : Finset Face
  /-- Finite set of boundary faces. -/
  bdryFaces : Finset Face
  /-- Interior and boundary faces are disjoint. -/
  disjoint_int_bdry : Disjoint intFaces bdryFaces
  /-- Interior and boundary faces partition all faces. -/
  faces_partition : (intFaces : Set Face) ∪ bdryFaces = univ
  /-- Each interior face separates two distinct cells along
  `closure (cell K) ∩ closure (cell L)`. -/
  intFaces_spec : ∀ F ∈ intFaces, ∃ K L : Cell, K ≠ L ∧
    (∀ M : Cell, F ∈ cellFaces M ↔ M = K ∨ M = L) ∧
      closure (cell K) ∩ closure (cell L) = face F
  /-- Each boundary face belongs to a unique cell and lies in `frontier Ω`. -/
  bdryFaces_spec : ∀ F ∈ bdryFaces, (∃! K : Cell, F ∈ cellFaces K) ∧ face F ⊆ frontier Ω

namespace PolyhedralMesh

/-! ### 2. Basic Geometric API -/

section DomainBounds

variable {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}

/-- Canonical `Fintype` instance on the cell index type `M.Cell`. -/
instance instFintypeCell (M : PolyhedralMesh d Ω) : Fintype M.Cell := M.cellFintype

/-- Canonical `Fintype` instance on the face index type `M.Face`. -/
instance instFintypeFace (M : PolyhedralMesh d Ω) : Fintype M.Face := M.faceFintype

/-- Canonical `Nonempty` instance on the cell index type `M.Cell`. -/
@[expose] instance instNonemptyCell (M : PolyhedralMesh d Ω) : Nonempty M.Cell := M.cellNonempty

/-- Every closed cell `closure (M.cell K)` is compact. -/
theorem isCompact_closure_cell (M : PolyhedralMesh d Ω) (K : M.Cell) :
    IsCompact (closure (M.cell K)) :=
  (M.cell_isBounded K).isCompact_closure

/-- The closure `closure Ω` of the meshed domain is bounded. -/
theorem isBounded_closure_domain (M : PolyhedralMesh d Ω) : Bornology.IsBounded (closure Ω) := by
  rw [← M.iUnion_closure_cell]
  exact isBounded_iUnion.2 fun K ↦ (M.cell_isBounded K).closure

/-- The meshed domain `Ω` is bounded. -/
theorem isBounded_domain (M : PolyhedralMesh d Ω) : Bornology.IsBounded Ω :=
  M.isBounded_closure_domain.subset subset_closure

/-- The meshed domain `Ω` has finite Lebesgue measure `volume Ω < ⊤`. -/
theorem volume_domain_lt_top (M : PolyhedralMesh d Ω) : volume Ω < ⊤ :=
  (measure_mono subset_closure).trans_lt <|
    (M.iUnion_closure_cell ▸ isCompact_iUnion M.isCompact_closure_cell).measure_lt_top

end DomainBounds

section BasicAPI

variable {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))} (M : PolyhedralMesh d Ω)

/-- Every cell `M.cell K` is open. -/
theorem isOpen_cell (K : M.Cell) : IsOpen (M.cell K) := by
  obtain ⟨_, _, ν, c, _, _, hK⟩ := M.cell_polyhedral K
  exact hK ▸ isOpen_openPolyhedron ν c

/-- Every cell `M.cell K` is convex. -/
theorem convex_cell (K : M.Cell) : Convex ℝ (M.cell K) := by
  obtain ⟨_, _, ν, c, _, _, hK⟩ := M.cell_polyhedral K
  exact hK ▸ convex_openPolyhedron ν c

/-- Every cell `M.cell K` is Borel measurable. -/
theorem measurableSet_cell (K : M.Cell) : MeasurableSet (M.cell K) :=
  (M.isOpen_cell K).measurableSet

/-- Every face `M.face F` is compact. -/
theorem isCompact_face (F : M.Face) : IsCompact (M.face F) :=
  Metric.isCompact_of_isClosed_isBounded (M.face_isClosed F) (M.face_isBounded F)

/-- Every face `M.face F` is Borel measurable. -/
theorem measurableSet_face (F : M.Face) : MeasurableSet (M.face F) :=
  (M.face_isClosed F).measurableSet

/-- Every face `M.face F` is nonempty. -/
theorem face_nonempty (F : M.Face) : (M.face F).Nonempty := by
  by_contra h
  rw [Set.not_nonempty_iff_eq_empty] at h
  have hpos := M.face_hausdorff_pos F
  simp [h] at hpos

/-- Every cell `K` has a nonempty set of faces `M.cellFaces K`. -/
theorem cellFaces_nonempty (K : M.Cell) : (M.cellFaces K).Nonempty := by
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty] at h
  rcases isClopen_iff.1 ⟨frontier_subset_iff_isClosed.1 (by simp [M.frontier_cell_eq K, h]),
    M.isOpen_cell K⟩ with hempty | huniv
  · exact (M.cell_nonempty K).ne_empty hempty
  · obtain ⟨R, hR⟩ := (M.cell_isBounded K).subset_closedBall 0
    have h0R : 0 ≤ R := by simpa [mem_closedBall_zero_iff] using hR (a := 0) (by simp [huniv])
    have hmem := hR (a := (R + 1) • EuclideanSpace.single ⟨0, M.dim_pos⟩ (1 : ℝ))
      (by simp [huniv])
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by linarith),
      PiLp.norm_single, norm_one, mul_one] at hmem
    linarith

/-- Lebesgue measure $m_K = \mathrm{vol}(K)$ of cell `K`. -/
def cellMeasure (K : M.Cell) : ℝ := volume.real (M.cell K)

/-- Definitional unfolding of `PolyhedralMesh.cellMeasure`. -/
theorem cellMeasure_def (K : M.Cell) : M.cellMeasure K = volume.real (M.cell K) := by rfl

/-- Every cell `M.cell K` has finite Lebesgue measure. -/
theorem volume_cell_lt_top (K : M.Cell) : volume (M.cell K) < ⊤ :=
  (measure_mono subset_closure).trans_lt (M.isCompact_closure_cell K).measure_lt_top

/-- Every cell has strictly positive finite Lebesgue measure `0 < M.cellMeasure K`. -/
theorem cellMeasure_pos (K : M.Cell) : 0 < M.cellMeasure K :=
  ENNReal.toReal_pos ((M.isOpen_cell K).measure_pos volume (M.cell_nonempty K)).ne'
    (M.volume_cell_lt_top K).ne

/-- Every face has finite `(d - 1)`-dimensional Euclidean Hausdorff measure. -/
theorem euclideanHausdorffMeasure_face_lt_top (F : M.Face) : μHE[d - 1] (M.face F) < ⊤ := by
  obtain ⟨R, hR⟩ := (M.face_isBounded F).subset_closedBall 0
  refine (measure_mono (subset_inter hR (M.face_subset_hyperplane F))).trans_lt ?_
  have hmeas : MeasurableSet
      {x : EuclideanSpace ℝ (Fin d) | ⟪x, M.faceNormal F⟫ = M.faceOffset F} :=
    (isClosed_eq (continuous_id.inner continuous_const) continuous_const).measurableSet
  rw [show d - 1 = finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1 by simp,
    ← Measure.restrict_apply' hmeas,
    TauCeti.euclideanHausdorffMeasure_restrict_setOf_inner_eq (M.faceNormal_norm F),
    Measure.map_apply (isometry_smul_add_coe (M.faceOffset F)).continuous.measurable
      measurableSet_closedBall]
  exact ((isometry_smul_add_coe (ν := M.faceNormal F) (M.faceOffset F)).isClosedEmbedding
    |>.isCompact_preimage (isCompact_closedBall 0 R)).measure_lt_top

/-- $(d - 1)$-dimensional Euclidean Hausdorff measure $m_F = \mathcal{H}^{d-1}(F)$. -/
def faceMeasure (F : M.Face) : ℝ := (μHE[d - 1]).real (M.face F)

/-- Definitional unfolding of `PolyhedralMesh.faceMeasure`. -/
theorem faceMeasure_def (F : M.Face) : M.faceMeasure F = (μHE[d - 1]).real (M.face F) := by rfl

/-- Every face has strictly positive finite Hausdorff measure `0 < M.faceMeasure F`. -/
theorem faceMeasure_pos (F : M.Face) : 0 < M.faceMeasure F :=
  ENNReal.toReal_pos (M.face_hausdorff_pos F).ne' (M.euclideanHausdorffMeasure_face_lt_top F).ne

/-- Euclidean diameter $h_K = \mathrm{diam}(K)$ of cell `K`. -/
def cellDiam (K : M.Cell) : ℝ := Metric.diam (M.cell K)

/-- Definitional unfolding of `PolyhedralMesh.cellDiam`. -/
theorem cellDiam_def (K : M.Cell) : M.cellDiam K = Metric.diam (M.cell K) := by rfl

/-- Every cell has strictly positive diameter `0 < M.cellDiam K`. -/
theorem cellDiam_pos (K : M.Cell) : 0 < M.cellDiam K := by
  obtain ⟨x, hx⟩ := M.cell_nonempty K
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 (M.isOpen_cell K) x hx
  let y := x + (r / 2) • EuclideanSpace.single ⟨0, M.dim_pos⟩ (1 : ℝ)
  have hy : y ∈ M.cell K := hball <| by
    rw [mem_ball, dist_eq_norm, show y - x = (r / 2) • EuclideanSpace.single ⟨0, M.dim_pos⟩ (1 : ℝ)
        by simp [y],
      norm_smul, Real.norm_of_nonneg (by positivity), PiLp.norm_single, norm_one, mul_one]
    exact half_lt_self hr
  have hdist : 0 < dist x y := by
    rw [dist_comm, dist_eq_norm, show y - x = (r / 2) • EuclideanSpace.single ⟨0, M.dim_pos⟩ (1 : ℝ)
        by simp [y],
      norm_smul, Real.norm_of_nonneg (by positivity), PiLp.norm_single, norm_one, mul_one]
    exact half_pos hr
  exact hdist.trans_le (Metric.dist_le_diam_of_mem (M.cell_isBounded K) hx hy)

/-- Global mesh size $h_{\mathcal{T}} = \max_{K \in \mathcal{T}} h_K$. -/
def meshSize : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun K : M.Cell ↦ M.cellDiam K

/-- Definitional unfolding of `PolyhedralMesh.meshSize`. -/
theorem meshSize_def :
    M.meshSize = Finset.univ.sup' Finset.univ_nonempty fun K : M.Cell ↦ M.cellDiam K := by rfl

/-- Every cell diameter is bounded above by the global mesh size. -/
theorem cellDiam_le_meshSize (K : M.Cell) : M.cellDiam K ≤ M.meshSize :=
  Finset.le_sup' (fun C : M.Cell ↦ M.cellDiam C) (Finset.mem_univ K)

/-- The global mesh size is strictly positive: `0 < M.meshSize`. -/
theorem meshSize_pos : 0 < M.meshSize :=
  let ⟨K⟩ := M.cellNonempty
  (M.cellDiam_pos K).trans_le (M.cellDiam_le_meshSize K)

/-- Every face belongs to either `intFaces` or `bdryFaces`. -/
theorem mem_intFaces_or_bdryFaces (F : M.Face) : F ∈ M.intFaces ∨ F ∈ M.bdryFaces := by
  have hmem : F ∈ (M.intFaces : Set M.Face) ∪ M.bdryFaces := by
    rw [M.faces_partition]
    trivial
  exact hmem

/-- A face is not in `intFaces` if and only if it belongs to `bdryFaces`. -/
@[simp, grind =]
theorem not_mem_intFaces_iff_mem_bdryFaces {F : M.Face} :
    F ∉ M.intFaces ↔ F ∈ M.bdryFaces :=
  ⟨fun hnot ↦ (M.mem_intFaces_or_bdryFaces F).resolve_left hnot,
    fun hbdry hint ↦ Finset.disjoint_left.1 M.disjoint_int_bdry hint hbdry⟩

/-- The finite set of cells incident to face `F`. -/
def incidentCells (F : M.Face) : Finset M.Cell :=
  @Finset.filter M.Cell (fun K ↦ F ∈ M.cellFaces K) (Classical.decPred _) Finset.univ

/-- Membership in `M.incidentCells F` is equivalent to `F ∈ M.cellFaces K`. -/
@[simp, grind =]
theorem mem_incidentCells_iff {F : M.Face} {K : M.Cell} :
    K ∈ M.incidentCells F ↔ F ∈ M.cellFaces K := by
  classical simp [incidentCells]

/-- Every face is incident to at least one cell. -/
theorem incidentCells_nonempty (F : M.Face) : (M.incidentCells F).Nonempty := by
  obtain ⟨K, hK⟩ := mem_iUnion.1 (M.iUnion_cellFaces.symm ▸ mem_univ F)
  exact ⟨K, M.mem_incidentCells_iff.2 hK⟩

/-- A canonical cell incident to face `F`. -/
def faceCell (F : M.Face) : M.Cell := (M.incidentCells_nonempty F).choose

/-- `M.faceCell F` is always incident to `F`. -/
theorem mem_cellFaces_faceCell (F : M.Face) : F ∈ M.cellFaces (M.faceCell F) :=
  M.mem_incidentCells_iff.1 (M.incidentCells_nonempty F).choose_spec

/-- Every interior face incident to `K` is also incident to some distinct cell `L ≠ K`. -/
theorem otherCell_of_mem_intFaces {F : M.Face} (hF : F ∈ M.intFaces) {K : M.Cell}
    (hK : F ∈ M.cellFaces K) : ∃ L : M.Cell, K ≠ L ∧ F ∈ M.cellFaces L := by
  obtain ⟨K', L', hne', hiff, -⟩ := M.intFaces_spec F hF
  rcases (hiff K).1 hK with rfl | rfl
  · exact ⟨L', hne', (hiff L').2 (Or.inr rfl)⟩
  · exact ⟨K', hne'.symm, (hiff K').2 (Or.inl rfl)⟩

/-- An interior face `F` with distinct incident cells `K ≠ L` has `incidentCells F = {K, L}`. -/
theorem incidentCells_int {F : M.Face} {K L : M.Cell} (hKL : K ≠ L)
    (hK : F ∈ M.cellFaces K) (hL : F ∈ M.cellFaces L) (hF : F ∈ M.intFaces) :
    M.incidentCells F = by classical exact {K, L} := by
  classical
  obtain ⟨_, _, _, hiff, -⟩ := M.intFaces_spec F hF
  ext M'
  simp only [mem_incidentCells_iff, Finset.mem_insert, Finset.mem_singleton, hiff M']
  rcases (hiff K).1 hK with rfl | rfl <;> rcases (hiff L).1 hL with rfl | rfl <;>
    first | exact absurd rfl hKL | rfl | exact or_comm

/-- A boundary face `F ∈ M.bdryFaces` incident to `K` has `incidentCells F = {K}`. -/
theorem incidentCells_bdry {F : M.Face} (hF : F ∈ M.bdryFaces) {K : M.Cell}
    (hK : F ∈ M.cellFaces K) : M.incidentCells F = {K} := by
  classical
  ext M'
  simp only [mem_incidentCells_iff, Finset.mem_singleton]
  refine ⟨fun hM' ↦ ?_, fun h ↦ h ▸ hK⟩
  obtain ⟨⟨_, _, hu⟩, -⟩ := M.bdryFaces_spec F hF
  exact (hu M' hM').trans (hu K hK).symm

/-- Two cells sharing a boundary face `F ∈ M.bdryFaces` must coincide. -/
theorem unique_cell_of_mem_bdryFaces {F : M.Face} (hF : F ∈ M.bdryFaces) {K L : M.Cell}
    (hK : F ∈ M.cellFaces K) (hL : F ∈ M.cellFaces L) : K = L := by
  obtain ⟨⟨_, _, hu⟩, -⟩ := M.bdryFaces_spec F hF
  exact (hu K hK).trans (hu L hL).symm

private lemma halfSpace_normal_eq_of_ball_subset {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {ν ν' : E} (hν : ‖ν‖ = 1) (hν' : ‖ν'‖ = 1) {c c' : ℝ}
    {y : E} (hy : ⟪y, ν⟫ = c) (hy' : ⟪y, ν'⟫ = c') {δ : ℝ} (hδ : 0 < δ)
    (hsub : {z | ⟪z, ν'⟫ < c'} ∩ ball y δ ⊆ {z | ⟪z, ν⟫ < c}) : ν' = ν := by
  by_contra hne
  by_cases hneg : ν' = -ν
  · have hlt := hsub (a := y + (δ / 2) • ν) ⟨by
      change ⟪y + (δ / 2) • ν, ν'⟫ < c'
      rw [hneg, inner_neg_right, inner_add_left, real_inner_smul_left,
        real_inner_self_eq_norm_sq, hν, hy, ← hy', hneg, inner_neg_right, hy]
      linarith,
      by rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, hν, mul_one,
          Real.norm_of_nonneg (by positivity)]
         exact half_lt_self hδ⟩
    rw [mem_ofPred_eq, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hν, hy]
      at hlt
    linarith
  · let w := ν' - ⟪ν', ν⟫ • ν
    have hw_nu : ⟪w, ν⟫ = 0 := by simp [w, inner_sub_left, real_inner_smul_left, hν]
    have hw_ne : w ≠ 0 := fun hw0 ↦ by
      have hsub0 : ν' = ⟪ν', ν⟫ • ν := sub_eq_zero.1 hw0
      rcases (abs_eq zero_le_one).1
          (by simpa [norm_smul, hν, hν'] using (congrArg norm hsub0).symm) with h1 | hm1
      · exact hne (by simpa [h1] using hsub0)
      · exact hneg (by simpa [hm1] using hsub0)
    have hw_pos : 0 < ⟪w, ν'⟫ := by
      have heq : ⟪w, ν'⟫ = ⟪w, w⟫ := by
        conv_rhs => simp only [w, inner_sub_right, real_inner_smul_right, hw_nu, mul_zero, sub_zero]
      rw [heq, real_inner_self_eq_norm_sq]
      exact sq_pos_of_pos (norm_pos_iff.2 hw_ne)
    let t := δ / (2 * ‖w‖ + 2)
    have ht_pos : 0 < t := by positivity
    have hlt := hsub (a := y - t • w) ⟨by
      change ⟪y - t • w, ν'⟫ < c'
      rw [inner_sub_left, real_inner_smul_left, hy']
      nlinarith,
      by rw [mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
           Real.norm_of_nonneg ht_pos.le]
         have : ‖w‖ / (‖w‖ + 1) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
         have : t * ‖w‖ = (δ / 2) * (‖w‖ / (‖w‖ + 1)) := by dsimp [t]; field_simp
         nlinarith [half_lt_self hδ]⟩
    rw [mem_ofPred_eq, inner_sub_left, real_inner_smul_left, hw_nu, hy, mul_zero, sub_zero] at hlt
    exact lt_irrefl c hlt

private lemma face_subset_outNormal_hyperplane {K : M.Cell} {F : M.Face}
    (hK : F ∈ M.cellFaces K) {y₀ : EuclideanSpace ℝ (Fin d)} (hy₀ : y₀ ∈ M.face F) :
    M.face F ⊆ {x | ⟪x, M.outNormal K F⟫ = ⟪y₀, M.outNormal K F⟫} := fun y hy ↦ by
  have h1 := M.face_subset_hyperplane F hy
  have h2 := M.face_subset_hyperplane F hy₀
  rcases M.outNormal_parallel K F hK with h | h <;> simp_all

/-- Every face `F ∈ M.cellFaces K` lies inside a unique polyhedron facet `i` of a unit-normal
open polyhedron presentation of `M.cell K`, with matching normal `M.outNormal K F = ν i`. -/
theorem exists_polyhedronFacet_of_mem_cellFaces {K : M.Cell} {F : M.Face}
    (hK : F ∈ M.cellFaces K) {ι : Type} [Finite ι] {ν : ι → EuclideanSpace ℝ (Fin d)}
    {c : ι → ℝ} (hν : ∀ j, ‖ν j‖ = 1) (hdist : Pairwise (fun i j ↦ ν i ≠ ν j))
    (hcell : M.cell K = openPolyhedron ν c) :
    ∃ i : ι, M.outNormal K F = ν i ∧ M.face F ⊆ polyhedronFacet ν c i := by
  have := Fintype.ofFinite ι
  have hdim : finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1 = d - 1 := by simp
  obtain ⟨y, hy_face, hy_nr⟩ := not_subset.1 fun hsub ↦ (M.face_hausdorff_pos F).ne' <|
    measure_mono_null hsub <|
      hdim ▸ euclideanHausdorffMeasure_polyhedronRidgeLocus_eq_zero hν hdist c
  have hyf : y ∈ frontier (openPolyhedron ν c) :=
    hcell ▸ M.frontier_cell_eq K ▸ mem_biUnion hK hy_face
  obtain ⟨i, hyi⟩ := mem_iUnion.1
    (((frontier_openPolyhedron_eq_iUnion_openPolyhedronFacet_union_ridgeLocus ν c).subset
      hyf).resolve_right hy_nr)
  obtain ⟨δ, hδ, hball, -⟩ := exists_ball_inter_openPolyhedron_eq_halfSpace hν c hyi
  have hνi : ν i = M.outNormal K F := halfSpace_normal_eq_of_ball_subset
    (M.outNormal_norm K F hK) (hν i) rfl hyi.2.1 hδ fun z hz ↦ sub_pos.1 <| by
      simpa [inner_sub_left] using M.outNormal_strict_outward K F hK z
        (hcell.symm ▸ (hball.symm.subset hz).1) y hy_face
  refine ⟨i, hνi.symm, fun z hz ↦
    ⟨hcell ▸ M.frontier_cell_eq K ▸ mem_biUnion hK hz, ?_⟩⟩
  rw [mem_polyhedronHyperplane_iff, hνi,
    show c i = ⟪y, M.outNormal K F⟫ by rw [← hyi.2.1, hνi]]
  exact face_subset_outNormal_hyperplane M hK hy_face hz

/-- On an interior face `F` shared by two distinct cells `K ≠ L`, the outward unit normals are
opposite: `M.outNormal L F = -M.outNormal K F`. -/
theorem outNormal_int_neg {F : M.Face} (_ : F ∈ M.intFaces) {K L : M.Cell} (hKL : K ≠ L)
    (hK : F ∈ M.cellFaces K) (hL : F ∈ M.cellFaces L) :
    M.outNormal L F = -M.outNormal K F := by
  have hne : M.outNormal L F ≠ M.outNormal K F := fun hEq ↦ by
    obtain ⟨_, _, νK, cK, hνK, hdistK, hcellK⟩ := M.cell_polyhedral K
    obtain ⟨_, _, νL, cL, hνL, hdistL, hcellL⟩ := M.cell_polyhedral L
    obtain ⟨i, hνKi, hsubK⟩ := exists_polyhedronFacet_of_mem_cellFaces M hK hνK hdistK hcellK
    obtain ⟨j, hνLj, hsubL⟩ := exists_polyhedronFacet_of_mem_cellFaces M hL hνL hdistL hcellL
    have hdim : finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1 = d - 1 := by simp
    obtain ⟨y, hy_face, hy_nr⟩ := not_subset.1 fun hsub :
        M.face F ⊆ polyhedronRidgeLocus νK cK ∪ polyhedronRidgeLocus νL cL ↦
      (M.face_hausdorff_pos F).ne' <| measure_mono_null hsub <| measure_union_null
        (hdim ▸ euclideanHausdorffMeasure_polyhedronRidgeLocus_eq_zero hνK hdistK cK)
        (hdim ▸ euclideanHausdorffMeasure_polyhedronRidgeLocus_eq_zero hνL hdistL cL)
    have hopen {ι : Type} [Fintype ι] {ν : ι → EuclideanSpace ℝ (Fin d)} {c : ι → ℝ}
        {k : ι} (hf : y ∈ polyhedronFacet ν c k) (hnr : y ∉ polyhedronRidgeLocus ν c) :
        y ∈ openPolyhedronFacet ν c k :=
      ⟨hf.1, hf.2, fun l hlk ↦ lt_of_le_of_ne
        (closure_openPolyhedron_subset_closedPolyhedron ν c hf.1.1 l)
        fun heq ↦ hnr (mem_polyhedronRidgeLocus_iff.2 ⟨k, l, hlk, hf, heq⟩)⟩
    obtain ⟨δ₁, hδ₁, hballK, -⟩ := exists_ball_inter_openPolyhedron_eq_halfSpace hνK cK
      (hopen (hsubK hy_face) fun h ↦ hy_nr (Or.inl h))
    obtain ⟨δ₂, hδ₂, hballL, -⟩ := exists_ball_inter_openPolyhedron_eq_halfSpace hνL cL
      (hopen (hsubL hy_face) fun h ↦ hy_nr (Or.inr h))
    let ν := M.outNormal K F
    have hν : ‖ν‖ = 1 := M.outNormal_norm K F hK
    have hνEqL : νL j = ν := hνLj.symm.trans hEq
    have hcK : cK i = ⟪y, ν⟫ := by rw [← (hsubK hy_face).2.out, ← hνKi]
    have hcL : cL j = ⟪y, ν⟫ := by rw [← (hsubL hy_face).2.out, hνEqL]
    let δ := min δ₁ δ₂
    have hδ : 0 < δ := lt_min hδ₁ hδ₂
    have hz_lt : ⟪y - (δ / 2) • ν, ν⟫ < ⟪y, ν⟫ := by
      rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hν]
      linarith
    have hball_pt {δ' : ℝ} (hle : δ ≤ δ') : y - (δ / 2) • ν ∈ ball y δ' := by
      rw [mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
        Real.norm_of_nonneg (by positivity), hν, mul_one]
      exact (half_lt_self hδ).trans_le hle
    exact (M.cell_pairwise_disjoint hKL).le_bot
      ⟨hcellK.symm ▸ (hballK.symm.subset ⟨by simpa [← hνKi, hcK] using hz_lt,
          hball_pt (min_le_left _ _)⟩).1,
       hcellL.symm ▸ (hballL.symm.subset ⟨by simpa [hνEqL, hcL] using hz_lt,
          hball_pt (min_le_right _ _)⟩).1⟩
  rcases M.outNormal_parallel K F hK with hKp | hKn <;>
    rcases M.outNormal_parallel L F hL with hLp | hLn <;>
    first | exact absurd (hLp.trans hKp.symm) hne | rw [hLn, hKp] |
      rw [hLp, hKn, neg_neg] | exact absurd (hLn.trans hKn.symm) hne

end BasicAPI

/-! ### 3. Cellwise Gauss--Green and Green's Identity -/

section GaussGreen

variable {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))} (M : PolyhedralMesh d Ω)

/-- Cellwise Gauss--Green divergence theorem for vector fields `Φ ∈ C¹(ℝ^d; ℝ^d)`:
$\int_K \mathrm{div}\,\Phi(x)\,dx
  = \sum_{F \in \mathcal{F}_K} \int_F \langle \Phi(y), n_{K, F}\rangle\,
    d\mathcal{H}^{d-1}(y)$. -/
theorem setIntegral_cell_trace_fderiv (K : M.Cell)
    {Φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hΦ : ContDiff ℝ 1 Φ) :
    ∫ x in M.cell K, LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d)) (fderiv ℝ Φ x).toLinearMap =
      ∑ F ∈ M.cellFaces K, ∫ y in M.face F, ⟪Φ y, M.outNormal K F⟫ ∂μHE[d - 1] := by
  classical
  obtain ⟨ι, _, ν, c, hν, hdist, hcell⟩ := M.cell_polyhedral K
  have hgg := TauCeti.setIntegral_openPolyhedron_trace_fderiv hν hdist c
    (hcell ▸ M.cell_isBounded K) hΦ
  rw [← hcell, finrank_euclideanSpace_fin] at hgg
  rw [hgg]
  have hdim : finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1 = d - 1 := by simp
  choose fIdx hfIdx using fun F (hK : F ∈ M.cellFaces K) ↦
    M.exists_polyhedronFacet_of_mem_cellFaces hK hν hdist hcell
  let F_of (i : ι) := (M.cellFaces K).filter (fun F ↦ M.outNormal K F = ν i)
  have hfacet_ae (i : ι) :
      polyhedronFacet ν c i =ᵐ[μHE[d - 1]] ⋃ F ∈ F_of i, M.face F := by
    have hsub1 : (⋃ F ∈ F_of i, M.face F) ⊆ polyhedronFacet ν c i :=
      iUnion₂_subset fun F hF ↦ by
        rw [Finset.mem_filter] at hF
        exact (by_contra fun hne ↦ hdist hne ((hfIdx F hF.1).1.symm.trans hF.2) :
          fIdx F hF.1 = i) ▸ (hfIdx F hF.1).2
    refine ae_eq_set.2 ⟨measure_mono_null (t := polyhedronRidgeLocus ν c) (fun x hx ↦ ?_)
        (hdim ▸ euclideanHausdorffMeasure_polyhedronRidgeLocus_eq_zero hν hdist c),
      by rw [sdiff_eq_empty.2 hsub1, measure_empty]⟩
    obtain ⟨F, hFK, hxF⟩ := mem_iUnion₂.1 (M.frontier_cell_eq K ▸ hcell ▸ hx.1.1)
    have hne : fIdx F hFK ≠ i := fun heq ↦
      hx.2 (mem_biUnion (Finset.mem_filter.2 ⟨hFK, heq ▸ (hfIdx F hFK).1⟩) hxF)
    exact mem_polyhedronRidgeLocus_iff.2
      ⟨fIdx F hFK, i, hne.symm, ⟨hx.1.1, ((hfIdx F hFK).2 hxF).2⟩, hx.1.2⟩
  have hsum_i (i : ι) : ∫ y in polyhedronFacet ν c i, ⟪Φ y, ν i⟫ ∂μHE[d - 1] =
      ∑ F ∈ F_of i, ∫ y in M.face F, ⟪Φ y, M.outNormal K F⟫ ∂μHE[d - 1] := by
    rw [setIntegral_congr_set (hfacet_ae i)]
    have hcont : Continuous fun y : EuclideanSpace ℝ (Fin d) ↦ ⟪Φ y, ν i⟫ :=
      hΦ.continuous.inner continuous_const
    have hint (F : M.Face) : IntegrableOn (fun y ↦ ⟪Φ y, ν i⟫) (M.face F) μHE[d - 1] :=
      let ⟨_, hC⟩ := (M.isCompact_face F).exists_bound_of_continuousOn hcont.continuousOn
      Measure.integrableOn_of_bounded (M.euclideanHausdorffMeasure_face_lt_top F).ne
        hcont.aestronglyMeasurable ((ae_restrict_mem (M.measurableSet_face F)).mono hC)
    have hbi (s : Finset M.Face) :
        ∫ y in ⋃ F ∈ s, M.face F, ⟪Φ y, ν i⟫ ∂μHE[d - 1] =
          ∑ F ∈ s, ∫ y in M.face F, ⟪Φ y, ν i⟫ ∂μHE[d - 1] := by
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.set_biUnion_insert, Finset.sum_insert ha, setIntegral_union₀ _ _ (hint a)
          (integrableOn_finset_iUnion.2 fun F _ ↦ hint F), ih]
        · rw [AEDisjoint, inter_iUnion₂]
          exact (measure_biUnion_null_iff s.countable_toSet).2 fun F hF ↦
            M.face_pairwise_null fun h ↦ ha (h ▸ hF)
        · exact (MeasurableSet.biUnion s.countable_toSet
            fun F _ ↦ M.measurableSet_face F).nullMeasurableSet
    rw [hbi]
    exact Finset.sum_congr rfl fun F hF ↦ by rw [(Finset.mem_filter.1 hF).2]
  simp_rw [hsum_i]
  obtain ⟨F₀, hF₀⟩ := M.cellFaces_nonempty K
  rw [← Finset.sum_fiberwise_of_maps_to
    (g := fun F ↦ if h : F ∈ M.cellFaces K then fIdx F h else fIdx F₀ hF₀)
    (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr (by
    ext F
    simp only [F_of, Finset.mem_filter]
    refine ⟨fun ⟨hFK, hνeq⟩ ↦ ⟨hFK, ?_⟩,
      fun ⟨hFK, hfi⟩ ↦ ⟨hFK, (dite_eq_left hFK ▸ hfi) ▸ (hfIdx F hFK).1⟩⟩
    rw [dite_eq_left hFK]
    exact by_contra fun hne ↦ hdist hne ((hfIdx F hFK).1.symm.trans hνeq)) fun _ _ ↦ rfl

private lemma trace_smulRight_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (L : E →L[ℝ] ℝ) (v : E) :
    LinearMap.trace ℝ E (L.smulRight v).toLinearMap = L v := by
  let b := stdOrthonormalBasis ℝ E
  rw [LinearMap.trace_eq_sum_inner _ b]
  simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.smulRight_apply, inner_smul_right]
  conv_rhs => rw [← b.sum_repr' v, map_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]

/-- Scalar directional cellwise Gauss--Green theorem for `g ∈ C¹(ℝ^d; ℝ)` and `v ∈ ℝ^d`:
$\int_K Dg(x)(v)\,dx
  = \sum_{F \in \mathcal{F}_K} \langle v, n_{K, F}\rangle
    \int_F g(y)\,d\mathcal{H}^{d-1}(y)$. -/
theorem setIntegral_cell_fderiv_apply (K : M.Cell) {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : ContDiff ℝ 1 g) (v : EuclideanSpace ℝ (Fin d)) :
    ∫ x in M.cell K, fderiv ℝ g x v =
      ∑ F ∈ M.cellFaces K,
        ⟪v, M.outNormal K F⟫ * ∫ y in M.face F, g y ∂μHE[d - 1] := by
  let Φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun x ↦ g x • v
  have hdiv := M.setIntegral_cell_trace_fderiv K (Φ := Φ) (hg.smul contDiff_const)
  have hlhs (x) :
      LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d)) (fderiv ℝ Φ x).toLinearMap =
        fderiv ℝ g x v := by
    rw [((hg.differentiable one_ne_zero x).hasFDerivAt.smul_const v).fderiv]
    exact trace_smulRight_eq (fderiv ℝ g x) v
  simp_rw [hlhs] at hdiv
  rw [hdiv]
  exact Finset.sum_congr rfl fun F _ ↦ by
    simp_rw [Φ, real_inner_smul_left, mul_comm _ ⟪v, M.outNormal K F⟫, integral_const_mul]

/-- Cellwise Green's product identity for `q ∈ C¹(ℝ^d; ℝ)` and `Φ ∈ C¹(ℝ^d; ℝ^d)`:
$\int_K Dq(x)(\Phi(x))\,dx + \int_K q(x)\,\mathrm{div}\,\Phi(x)\,dx
  = \sum_{F \in \mathcal{F}_K} \int_F q(y)\,\langle \Phi(y), n_{K, F}\rangle\,
    d\mathcal{H}^{d-1}(y)$. -/
theorem setIntegral_cell_grad_inner_add_div (K : M.Cell)
    {q : EuclideanSpace ℝ (Fin d) → ℝ} (hq : ContDiff ℝ 1 q)
    {Φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hΦ : ContDiff ℝ 1 Φ) :
    (∫ x in M.cell K, fderiv ℝ q x (Φ x)) +
      (∫ x in M.cell K, q x * LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
        (fderiv ℝ Φ x).toLinearMap) =
      ∑ F ∈ M.cellFaces K, ∫ y in M.face F, q y * ⟪Φ y, M.outNormal K F⟫ ∂μHE[d - 1] := by
  let Ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun x ↦ q x • Φ x
  have hdiv := M.setIntegral_cell_trace_fderiv K (Φ := Ψ) (hq.smul hΦ)
  have hpt (x : EuclideanSpace ℝ (Fin d)) :
      LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d)) (fderiv ℝ Ψ x).toLinearMap =
        fderiv ℝ q x (Φ x) + q x * LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
          (fderiv ℝ Φ x).toLinearMap := by
    have hfd := (hq.differentiable one_ne_zero x).hasFDerivAt.smul
      (hΦ.differentiable one_ne_zero x).hasFDerivAt
    rw [show fderiv ℝ Ψ x = fderiv ℝ (q • Φ) x from rfl, hfd.fderiv,
      ContinuousLinearMap.toLinearMap_add, map_add, ContinuousLinearMap.toLinearMap_smul,
      map_smul, smul_eq_mul, trace_smulRight_eq (fderiv ℝ q x) (Φ x), add_comm]
  have hint_q : IntegrableOn (fun x ↦ fderiv ℝ q x (Φ x)) (M.cell K) := by
    have hcont : Continuous fun x ↦ fderiv ℝ q x (Φ x) :=
      (hq.continuous_fderiv one_ne_zero).clm_apply hΦ.continuous
    exact (hcont.continuousOn.integrableOn_compact (M.isCompact_closure_cell K)).mono_set
      subset_closure
  have hint_div : IntegrableOn
      (fun x ↦ q x * LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d)) (fderiv ℝ Φ x).toLinearMap)
      (M.cell K) := by
    let b := stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin d))
    have htr_cont : Continuous fun x ↦
        LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d)) (fderiv ℝ Φ x).toLinearMap := by
      have heq : (fun x ↦ LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
            (fderiv ℝ Φ x).toLinearMap) =
          fun x ↦ ∑ k, ⟪b k, fderiv ℝ Φ x (b k)⟫ := by
        ext x
        exact LinearMap.trace_eq_sum_inner _ b
      rw [heq]
      have : Continuous (fderiv ℝ Φ) := hΦ.continuous_fderiv one_ne_zero
      fun_prop
    have hcont : Continuous fun x ↦
        q x * LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d)) (fderiv ℝ Φ x).toLinearMap :=
      hq.continuous.mul htr_cont
    exact (hcont.continuousOn.integrableOn_compact (M.isCompact_closure_cell K)).mono_set
      subset_closure
  simp_rw [hpt] at hdiv
  rw [integral_add hint_q hint_div] at hdiv
  rw [hdiv]
  exact Finset.sum_congr rfl fun F _ ↦ by simp_rw [Ψ, real_inner_smul_left]

end GaussGreen

/-! ### 4. Interior-Facet Component-to-Boundary Reachability -/

section BoundaryReachability

variable {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))} (M : PolyhedralMesh d Ω)

/-- Symmetric cell adjacency across a shared interior face. -/
def AdjInt (K L : M.Cell) : Prop :=
  K ≠ L ∧ ∃ F ∈ M.intFaces, F ∈ M.cellFaces K ∧ F ∈ M.cellFaces L

/-- Definitional unfolding of `PolyhedralMesh.AdjInt`. -/
theorem adjInt_def (K L : M.Cell) :
    M.AdjInt K L = (K ≠ L ∧ ∃ F ∈ M.intFaces, F ∈ M.cellFaces K ∧ F ∈ M.cellFaces L) := by rfl

/-- Equivalence unfolding `PolyhedralMesh.AdjInt`. -/
@[grind =]
theorem adjInt_iff {K L : M.Cell} :
    M.AdjInt K L ↔ K ≠ L ∧ ∃ F ∈ M.intFaces, F ∈ M.cellFaces K ∧ F ∈ M.cellFaces L :=
  Iff.rfl

/-- `PolyhedralMesh.AdjInt` is symmetric. -/
theorem AdjInt.symm {K L : M.Cell} (h : M.AdjInt K L) : M.AdjInt L K :=
  ⟨h.1.symm, let ⟨F, hFi, hFK, hFL⟩ := h.2; ⟨F, hFi, hFL, hFK⟩⟩

/-- **Unconditional boundary reachability**: starting from any cell `K₀`, there is a chain of
interior-face-adjacent cells reaching some cell `Kb` incident to a boundary face. -/
theorem exists_bdryFace_reachable (K₀ : M.Cell) :
    ∃ Kb : M.Cell, Relation.ReflTransGen M.AdjInt K₀ Kb ∧
      ∃ F ∈ M.bdryFaces, F ∈ M.cellFaces Kb := by
  classical
  by_contra hno
  push Not at hno
  let C : Finset M.Cell := Finset.univ.filter fun K ↦ Relation.ReflTransGen M.AdjInt K₀ K
  have hK₀ : K₀ ∈ C := Finset.mem_filter.2 ⟨Finset.mem_univ K₀, Relation.ReflTransGen.refl⟩
  have hgg_sum :
      ∑ K ∈ C, ∫ x in M.cell K, LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
          (fderiv ℝ (fun y : EuclideanSpace ℝ (Fin d) ↦ y) x).toLinearMap =
        ∑ K ∈ C, ∑ F ∈ M.cellFaces K, ∫ y in M.face F, ⟪y, M.outNormal K F⟫ ∂μHE[d - 1] :=
    Finset.sum_congr rfl fun K _ ↦ M.setIntegral_cell_trace_fderiv K contDiff_id
  have hlhs_pos :
      0 < ∑ K ∈ C, ∫ x in M.cell K, LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
        (fderiv ℝ (fun y : EuclideanSpace ℝ (Fin d) ↦ y) x).toLinearMap := by
    have hterm (K : M.Cell) :
        ∫ x in M.cell K, LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
            (fderiv ℝ (fun y : EuclideanSpace ℝ (Fin d) ↦ y) x).toLinearMap =
          (d : ℝ) * M.cellMeasure K := by
      have hid (x : EuclideanSpace ℝ (Fin d)) :
          LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
              (fderiv ℝ (fun y : EuclideanSpace ℝ (Fin d) ↦ y) x).toLinearMap =
            (d : ℝ) := by
        rw [fderiv_fun_id]
        change LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d)) LinearMap.id = (d : ℝ)
        rw [LinearMap.trace_id, finrank_euclideanSpace_fin]
      simp_rw [hid, MeasureTheory.setIntegral_const, smul_eq_mul, mul_comm _ (d : ℝ),
        M.cellMeasure_def]
    simp_rw [hterm]
    have hposK₀ : 0 < (d : ℝ) * M.cellMeasure K₀ :=
      mul_pos (Nat.cast_pos.2 M.dim_pos) (M.cellMeasure_pos K₀)
    have hnonneg : ∀ K ∈ C, 0 ≤ (d : ℝ) * M.cellMeasure K := fun K _ ↦
      mul_nonneg (Nat.cast_nonneg d) (M.cellMeasure_pos K).le
    exact hposK₀.trans_le (Finset.single_le_sum hnonneg hK₀)
  have hrhs_zero :
      ∑ K ∈ C, ∑ F ∈ M.cellFaces K, ∫ y in M.face F, ⟪y, M.outNormal K F⟫ ∂μHE[d - 1] = 0 := by
    have hswap :
        ∑ K ∈ C, ∑ F ∈ M.cellFaces K, ∫ y in M.face F, ⟪y, M.outNormal K F⟫ ∂μHE[d - 1] =
          ∑ F : M.Face, ∑ K ∈ C.filter (fun K ↦ F ∈ M.cellFaces K),
            ∫ y in M.face F, ⟪y, M.outNormal K F⟫ ∂μHE[d - 1] := by
      calc ∑ K ∈ C, ∑ F ∈ M.cellFaces K,
              ∫ y in M.face F, ⟪y, M.outNormal K F⟫ ∂μHE[d - 1]
          = ∑ K ∈ C, ∑ F : M.Face,
              (if F ∈ M.cellFaces K then ∫ y in M.face F, ⟪y, M.outNormal K F⟫ ∂μHE[d - 1]
               else 0) :=
            Finset.sum_congr rfl fun K _ ↦ by rw [← Finset.sum_filter]; simp
        _ = ∑ F : M.Face, ∑ K ∈ C,
              (if F ∈ M.cellFaces K then ∫ y in M.face F, ⟪y, M.outNormal K F⟫ ∂μHE[d - 1]
               else 0) := Finset.sum_comm
        _ = ∑ F : M.Face, ∑ K ∈ C.filter (fun K ↦ F ∈ M.cellFaces K),
              ∫ y in M.face F, ⟪y, M.outNormal K F⟫ ∂μHE[d - 1] :=
            Finset.sum_congr rfl fun F _ ↦ by rw [← Finset.sum_filter]
    rw [hswap]
    refine Finset.sum_eq_zero fun F _ ↦ ?_
    rcases M.mem_intFaces_or_bdryFaces F with hFi | hFb
    · obtain ⟨K, L, hKL, hiff, -⟩ := M.intFaces_spec F hFi
      have hFK : F ∈ M.cellFaces K := (hiff K).2 (Or.inl rfl)
      have hFL : F ∈ M.cellFaces L := (hiff L).2 (Or.inr rfl)
      have hKL_mem : K ∈ C ↔ L ∈ C := by
        simp only [C, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun hK ↦ hK.tail ⟨hKL, F, hFi, hFK, hFL⟩,
          fun hL ↦ hL.tail ⟨hKL.symm, F, hFi, hFL, hFK⟩⟩
      by_cases hKC : K ∈ C
      · have hLC : L ∈ C := hKL_mem.1 hKC
        have hfilt : C.filter (fun M' ↦ F ∈ M.cellFaces M') = {K, L} := by
          ext M'
          simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, hiff M']
          exact ⟨fun ⟨_, hM'⟩ ↦ hM', fun hM' ↦ ⟨hM'.elim (· ▸ hKC) (· ▸ hLC), hM'⟩⟩
        rw [hfilt, Finset.sum_pair hKL, M.outNormal_int_neg hFi hKL hFK hFL]
        simp_rw [inner_neg_right, integral_neg]
        ring
      · have hLC : L ∉ C := mt hKL_mem.2 hKC
        have hfilt : C.filter (fun M' ↦ F ∈ M.cellFaces M') = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro M' hM'C hM'F
          rcases (hiff M').1 hM'F with rfl | rfl
          · exact hKC hM'C
          · exact hLC hM'C
        rw [hfilt, Finset.sum_empty]
    · have hfilt : C.filter (fun K ↦ F ∈ M.cellFaces K) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro K hKC
        exact hno K (Finset.mem_filter.1 hKC).2 F hFb
      rw [hfilt, Finset.sum_empty]
  linarith

/-- Every polyhedral mesh has at least one boundary face. -/
theorem bdryFaces_nonempty : M.bdryFaces.Nonempty := by
  obtain ⟨K₀⟩ := M.cellNonempty
  obtain ⟨_, _, F, hFb, _⟩ := M.exists_bdryFace_reachable K₀
  exact ⟨F, hFb⟩

end BoundaryReachability

end PolyhedralMesh

/-! ### 5. Canonical Mesh Realizations -/

section PolyhedralBridge

open PaperLib.NumericalAnalysis.TPFA

/-- Forget the TPFA orthogonality and boundary-split data of an `AdmissibleMesh` to obtain a
general `PaperLib.HybridizableDG.PolyhedralMesh` on `Ω`. -/
@[expose] def PolyhedralMesh.ofAdmissibleMesh {d : ℕ}
    {Ω ΓD ΓN : Set (EuclideanSpace ℝ (Fin d))}
    (M : AdmissibleMesh d Ω ΓD ΓN) : PolyhedralMesh d Ω where
  Cell := M.Cell
  Face := M.Face
  cellFintype := M.cellFintype
  faceFintype := M.faceFintype
  cellNonempty := M.cellNonempty
  dim_pos := M.dim_pos
  cell := M.cell
  cell_nonempty := M.cell_nonempty
  cell_isBounded := M.cell_isBounded
  cell_polyhedral := M.cell_polyhedral
  cell_subset := M.cell_subset
  cell_pairwise_disjoint := M.cell_pairwise_disjoint
  iUnion_closure_cell := M.iUnion_closure_cell
  face := M.face
  faceNormal := M.faceNormal
  faceOffset := M.faceOffset
  faceNormal_norm := M.faceNormal_norm
  face_subset_hyperplane := M.face_subset_hyperplane
  face_isClosed := M.face_isClosed
  face_isBounded := M.face_isBounded
  face_convex := M.face_convex
  face_hausdorff_pos := M.face_hausdorff_pos
  face_pairwise_null := M.face_pairwise_null
  cellFaces := M.cellFaces
  frontier_cell_eq := M.frontier_cell_eq
  iUnion_cellFaces := M.iUnion_cellFaces
  outNormal := M.outNormal
  outNormal_norm := M.outNormal_norm
  outNormal_parallel := M.outNormal_parallel
  outNormal_strict_outward := M.outNormal_strict_outward
  intFaces := M.intFaces
  bdryFaces := by classical exact M.dirFaces ∪ M.neuFaces
  disjoint_int_bdry := by
    classical
    exact Finset.disjoint_union_right.2 ⟨M.disjoint_int_dir, M.disjoint_int_neu⟩
  faces_partition := by
    classical
    simpa [Finset.coe_union, Set.union_assoc] using M.faces_partition
  intFaces_spec := M.intFaces_spec
  bdryFaces_spec F hF := by
    classical
    rcases Finset.mem_union.1 hF with hd | hn
    · exact ⟨(M.dirFaces_spec F hd).1, (M.dirFaces_spec F hd).2.1⟩
    · exact ⟨(M.neuFaces_spec F hn).1, (M.neuFaces_spec F hn).2.1⟩

section SimpAPI

variable {d : ℕ} {Ω ΓD ΓN : Set (EuclideanSpace ℝ (Fin d))} (M : AdmissibleMesh d Ω ΓD ΓN)

/-- Cell projection of `PolyhedralMesh.ofAdmissibleMesh`. -/
@[simp]
theorem PolyhedralMesh.ofAdmissibleMesh_cell :
    (PolyhedralMesh.ofAdmissibleMesh M).cell = M.cell := rfl

/-- Face projection of `PolyhedralMesh.ofAdmissibleMesh`. -/
@[simp]
theorem PolyhedralMesh.ofAdmissibleMesh_face :
    (PolyhedralMesh.ofAdmissibleMesh M).face = M.face := rfl

/-- Cell-faces projection of `PolyhedralMesh.ofAdmissibleMesh`. -/
@[simp]
theorem PolyhedralMesh.ofAdmissibleMesh_cellFaces :
    (PolyhedralMesh.ofAdmissibleMesh M).cellFaces = M.cellFaces := rfl

/-- Outward-normal projection of `PolyhedralMesh.ofAdmissibleMesh`. -/
@[simp]
theorem PolyhedralMesh.ofAdmissibleMesh_outNormal :
    (PolyhedralMesh.ofAdmissibleMesh M).outNormal = M.outNormal := rfl

/-- Interior-faces projection of `PolyhedralMesh.ofAdmissibleMesh`. -/
@[simp]
theorem PolyhedralMesh.ofAdmissibleMesh_intFaces :
    (PolyhedralMesh.ofAdmissibleMesh M).intFaces = M.intFaces := rfl

/-- Membership in the boundary faces of `PolyhedralMesh.ofAdmissibleMesh M` is membership in
`M.dirFaces` or `M.neuFaces`. -/
@[simp, grind =]
theorem PolyhedralMesh.mem_ofAdmissibleMesh_bdryFaces_iff {F : M.Face} :
    F ∈ (PolyhedralMesh.ofAdmissibleMesh M).bdryFaces ↔ F ∈ M.dirFaces ∨ F ∈ M.neuFaces := by
  classical exact Finset.mem_union

end SimpAPI

/-- Realize a non-uniform $d$-dimensional Cartesian grid `G` as a `PolyhedralMesh d G.domain`. -/
def PolyhedralMesh.ofCartesianGrid {d : ℕ} (G : CartesianGrid d) : PolyhedralMesh d G.domain :=
  PolyhedralMesh.ofAdmissibleMesh G.toAdmissibleMesh

/-- Definitional unfolding of `PolyhedralMesh.ofCartesianGrid`. -/
theorem PolyhedralMesh.ofCartesianGrid_def {d : ℕ} (G : CartesianGrid d) :
    PolyhedralMesh.ofCartesianGrid G = PolyhedralMesh.ofAdmissibleMesh G.toAdmissibleMesh := by rfl

end PolyhedralBridge

section SimplicialWitness

/-- The open unit square $(0, 1)^2 \subseteq \mathbb{R}^2$. -/
def unitSquare2D : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x 0 ∈ Set.Ioo (0 : ℝ) 1 ∧ x 1 ∈ Set.Ioo (0 : ℝ) 1}

/-- Definitional unfolding of `unitSquare2D`. -/
theorem unitSquare2D_def :
    unitSquare2D = {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Set.Ioo (0 : ℝ) 1 ∧
      x 1 ∈ Set.Ioo (0 : ℝ) 1} := by rfl

/-- Pointwise membership characterization of `unitSquare2D`. -/
@[simp, grind =]
theorem mem_unitSquare2D_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ unitSquare2D ↔ x 0 ∈ Set.Ioo (0 : ℝ) 1 ∧ x 1 ∈ Set.Ioo (0 : ℝ) 1 := Iff.rfl

private lemma fin3_forall_iff {P : Fin 3 → Prop} : (∀ j : Fin 3, P j) ↔ P 0 ∧ P 1 ∧ P 2 :=
  ⟨fun h ↦ ⟨h 0, h 1, h 2⟩, fun ⟨h0, h1, h2⟩ j ↦ by fin_cases j <;> assumption⟩

private lemma norm_diagUnitNormal :
    ‖(Real.sqrt 2 / 2) • (-EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
      EuclideanSpace.single (1 : Fin 2) (1 : ℝ))‖ = 1 := by
  have hsq : ‖-EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
      EuclideanSpace.single (1 : Fin 2) (1 : ℝ)‖ ^ 2 = 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp
    norm_num
  have hnorm : ‖-EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
      EuclideanSpace.single (1 : Fin 2) (1 : ℝ)‖ = Real.sqrt 2 := by
    rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
  rw [norm_smul, Real.norm_of_nonneg (by positivity), hnorm]
  ring_nf
  rw [Real.sq_sqrt zero_le_two]
  norm_num

private lemma norm_diagUnitNormal_neg :
    ‖-((Real.sqrt 2 / 2) • (-EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
      EuclideanSpace.single (1 : Fin 2) (1 : ℝ)))‖ = 1 := by
  rw [norm_neg]
  exact norm_diagUnitNormal

private lemma isBounded_of_subset_unitClosedSquare {S : Set (EuclideanSpace ℝ (Fin 2))}
    (hS : S ⊆ {x | 0 ≤ x 0 ∧ x 0 ≤ 1 ∧ 0 ≤ x 1 ∧ x 1 ≤ 1}) :
    Bornology.IsBounded S := by
  refine (Metric.isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin 2))) (r := 2)).subset
    fun x hx ↦ ?_
  rcases hS hx with ⟨h0a, h0b, h1a, h1b⟩
  rw [mem_closedBall_zero_iff]
  refine (sq_le_sq₀ (norm_nonneg x) (by norm_num)).1 ?_
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [Real.norm_eq_abs, sq_abs]
  nlinarith

private lemma hausdorff_one_pos_of_unitSeg {S : Set (EuclideanSpace ℝ (Fin 2))}
    (p v : EuclideanSpace ℝ (Fin 2)) (hv : ‖v‖ = 1)
    (hsub : (fun t : ℝ ↦ p + t • v) '' Icc (0 : ℝ) 1 ⊆ S) :
    0 < μHE[2 - 1] S := by
  have hiso : Isometry (fun t : ℝ ↦ p + t • v) := Isometry.of_dist_eq fun t₁ t₂ ↦ by
    rw [dist_eq_norm, show p + t₁ • v - (p + t₂ • v) = (t₁ - t₂) • v by module,
      norm_smul, hv, mul_one, Real.norm_eq_abs, Real.dist_eq]
  have h1 : μHE[2 - 1] ((fun t : ℝ ↦ p + t • v) '' Icc (0 : ℝ) 1) = 1 := by
    rw [show (2 - 1 : ℕ) = 1 by rfl, hiso.euclideanHausdorffMeasure_image,
      Measure.euclideanHausdorffMeasure_one, hausdorffMeasure_real, Real.volume_Icc]
    norm_num
  exact zero_lt_one.trans_le (h1 ▸ measure_mono hsub)

private noncomputable def triFalseNorm : Fin 3 → EuclideanSpace ℝ (Fin 2)
  | 0 => -EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
  | 1 => EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  | 2 => (Real.sqrt 2 / 2) • (-EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
      EuclideanSpace.single (1 : Fin 2) (1 : ℝ))

private def triFalseOff : Fin 3 → ℝ
  | 0 => 0
  | 1 => 1
  | 2 => 0

private noncomputable def triTrueNorm : Fin 3 → EuclideanSpace ℝ (Fin 2)
  | 0 => EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
  | 1 => -EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  | 2 => -((Real.sqrt 2 / 2) • (-EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
      EuclideanSpace.single (1 : Fin 2) (1 : ℝ)))

private def triTrueOff : Fin 3 → ℝ
  | 0 => 1
  | 1 => 0
  | 2 => 0

private lemma tri_false_openPolyhedron :
    openPolyhedron triFalseNorm triFalseOff =
      {x : EuclideanSpace ℝ (Fin 2) | 0 < x 1 ∧ x 1 < x 0 ∧ x 0 < 1} := by
  have hs2 : 0 < Real.sqrt 2 / 2 := by positivity
  ext x
  simp only [mem_openPolyhedron_iff, fin3_forall_iff, triFalseNorm, triFalseOff,
    inner_neg_right, inner_smul_right, inner_add_right, EuclideanSpace.inner_single_right,
    conj_trivial, one_mul, neg_lt_zero, mem_ofPred_eq]
  exact ⟨fun ⟨h0, h1, h2⟩ ↦ ⟨h0, by nlinarith [h2], h1⟩,
    fun ⟨h1, h10, h0⟩ ↦ ⟨h1, h0, mul_neg_of_pos_of_neg hs2 (by linarith [h10])⟩⟩

private lemma tri_false_closedPolyhedron :
    closedPolyhedron triFalseNorm triFalseOff =
      {x : EuclideanSpace ℝ (Fin 2) | 0 ≤ x 1 ∧ x 1 ≤ x 0 ∧ x 0 ≤ 1} := by
  have hs2 : 0 < Real.sqrt 2 / 2 := by positivity
  ext x
  simp only [mem_closedPolyhedron_iff, fin3_forall_iff, triFalseNorm, triFalseOff,
    inner_neg_right, inner_smul_right, inner_add_right, EuclideanSpace.inner_single_right,
    conj_trivial, one_mul, neg_nonpos, mem_ofPred_eq]
  exact ⟨fun ⟨h0, h1, h2⟩ ↦ ⟨h0, by nlinarith [h2], h1⟩,
    fun ⟨h1, h10, h0⟩ ↦ ⟨h1, h0, mul_nonpos_of_nonneg_of_nonpos hs2.le (by linarith [h10])⟩⟩

private lemma tri_true_openPolyhedron :
    openPolyhedron triTrueNorm triTrueOff =
      {x : EuclideanSpace ℝ (Fin 2) | 0 < x 0 ∧ x 0 < x 1 ∧ x 1 < 1} := by
  have hs2 : 0 < Real.sqrt 2 / 2 := by positivity
  ext x
  simp only [mem_openPolyhedron_iff, fin3_forall_iff, triTrueNorm, triTrueOff,
    inner_neg_right, inner_smul_right, inner_add_right, EuclideanSpace.inner_single_right,
    conj_trivial, one_mul, neg_lt_zero, mem_ofPred_eq]
  exact ⟨fun ⟨h0, h1, h2⟩ ↦ ⟨h1, by nlinarith [h2], h0⟩,
    fun ⟨h0, h01, h1⟩ ↦ ⟨h1, h0, by nlinarith [h01]⟩⟩

private lemma tri_true_closedPolyhedron :
    closedPolyhedron triTrueNorm triTrueOff =
      {x : EuclideanSpace ℝ (Fin 2) | 0 ≤ x 0 ∧ x 0 ≤ x 1 ∧ x 1 ≤ 1} := by
  have hs2 : 0 < Real.sqrt 2 / 2 := by positivity
  ext x
  simp only [mem_closedPolyhedron_iff, fin3_forall_iff, triTrueNorm, triTrueOff,
    inner_neg_right, inner_smul_right, inner_add_right, EuclideanSpace.inner_single_right,
    conj_trivial, one_mul, neg_nonpos, mem_ofPred_eq]
  exact ⟨fun ⟨h0, h1, h2⟩ ↦ ⟨h1, by nlinarith [h2], h0⟩,
    fun ⟨h0, h01, h1⟩ ↦ ⟨h1, h0, by nlinarith [h01]⟩⟩

private lemma tri_cell_polyhedral (K : Bool) :
    ∃ (ι : Type) (_ : Fintype ι) (ν : ι → EuclideanSpace ℝ (Fin 2)) (c : ι → ℝ),
      (∀ j, ‖ν j‖ = 1) ∧ Pairwise (fun i j ↦ ν i ≠ ν j) ∧
        (if K then {x : EuclideanSpace ℝ (Fin 2) | 0 < x 0 ∧ x 0 < x 1 ∧ x 1 < 1}
         else {x : EuclideanSpace ℝ (Fin 2) | 0 < x 1 ∧ x 1 < x 0 ∧ x 0 < 1}) =
          openPolyhedron ν c := by
  have hs2 : 0 < Real.sqrt 2 / 2 := by positivity
  cases K
  · refine ⟨Fin 3, inferInstance, triFalseNorm, triFalseOff, ?_, ?_, tri_false_openPolyhedron.symm⟩
    · intro j
      fin_cases j <;> first | (simp [triFalseNorm]; done) | exact norm_diagUnitNormal
    · intro i j hij heq
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) heq
      fin_cases i <;> fin_cases j <;>
        simp [triFalseNorm] at h0 <;> first | exact hij rfl | linarith
  · refine ⟨Fin 3, inferInstance, triTrueNorm, triTrueOff, ?_, ?_, tri_true_openPolyhedron.symm⟩
    · intro j
      fin_cases j <;> first | (simp [triTrueNorm]; done) | exact norm_diagUnitNormal_neg
    · intro i j hij heq
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) heq
      fin_cases i <;> fin_cases j <;>
        simp [triTrueNorm] at h0 <;> first | exact hij rfl | linarith

private lemma tri_isOpen_cell (K : Bool) :
    IsOpen (if K then {x : EuclideanSpace ℝ (Fin 2) | 0 < x 0 ∧ x 0 < x 1 ∧ x 1 < 1}
      else {x : EuclideanSpace ℝ (Fin 2) | 0 < x 1 ∧ x 1 < x 0 ∧ x 0 < 1}) := by
  obtain ⟨_, _, ν, c, _, _, h⟩ := tri_cell_polyhedral K
  rw [h]
  exact isOpen_openPolyhedron ν c

private lemma tri_closure_cell (K : Bool) :
    closure (if K then {x : EuclideanSpace ℝ (Fin 2) | 0 < x 0 ∧ x 0 < x 1 ∧ x 1 < 1}
      else {x : EuclideanSpace ℝ (Fin 2) | 0 < x 1 ∧ x 1 < x 0 ∧ x 0 < 1}) =
      if K then {x : EuclideanSpace ℝ (Fin 2) | 0 ≤ x 0 ∧ x 0 ≤ x 1 ∧ x 1 ≤ 1}
      else {x : EuclideanSpace ℝ (Fin 2) | 0 ≤ x 1 ∧ x 1 ≤ x 0 ∧ x 0 ≤ 1} := by
  cases K
  · have hne : (openPolyhedron triFalseNorm triFalseOff).Nonempty := by
      rw [tri_false_openPolyhedron]
      exact ⟨WithLp.toLp 2 ![3 / 4, 1 / 4], by simp; norm_num⟩
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [← tri_false_openPolyhedron, closure_openPolyhedron_eq_closedPolyhedron hne,
      tri_false_closedPolyhedron]
  · have hne : (openPolyhedron triTrueNorm triTrueOff).Nonempty := by
      rw [tri_true_openPolyhedron]
      exact ⟨WithLp.toLp 2 ![1 / 4, 3 / 4], by simp; norm_num⟩
    simp only [↓reduceIte]
    rw [← tri_true_openPolyhedron, closure_openPolyhedron_eq_closedPolyhedron hne,
      tri_true_closedPolyhedron]

private lemma unitSquare2D_eq_openPolyhedron :
    unitSquare2D = openPolyhedron (unitCubeNormal 2) (unitCubeThreshold 2) := by
  rw [openPolyhedron_unitCube]
  ext x
  simp [unitSquare2D, Fin.forall_fin_two]

private lemma isOpen_unitSquare2D : IsOpen unitSquare2D := by
  rw [unitSquare2D_eq_openPolyhedron]
  exact isOpen_openPolyhedron _ _

private lemma closure_unitSquare2D :
    closure unitSquare2D =
      {x : EuclideanSpace ℝ (Fin 2) | 0 ≤ x 0 ∧ x 0 ≤ 1 ∧ 0 ≤ x 1 ∧ x 1 ≤ 1} := by
  rw [unitSquare2D_eq_openPolyhedron,
    closure_openPolyhedron_eq_closedPolyhedron
      (nonempty_and_isBounded_openPolyhedron_unitCube 2).1,
    closedPolyhedron_unitCube]
  ext x
  simp [Fin.forall_fin_two, and_assoc]

private lemma hausdorff_one_eq_zero_of_subsingleton {S : Set (EuclideanSpace ℝ (Fin 2))}
    (hS : S.Subsingleton) : μHE[2 - 1] S = 0 := by
  rcases hS.eq_empty_or_singleton with rfl | ⟨p, rfl⟩
  · exact measure_empty
  · let ψ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ p + t • EuclideanSpace.single 0 1
    have hiso : Isometry ψ := Isometry.of_dist_eq fun t₁ t₂ ↦ by
      rw [dist_eq_norm, show ψ t₁ - ψ t₂ = (t₁ - t₂) • EuclideanSpace.single (0 : Fin 2) 1
          by simp [ψ, sub_smul],
        norm_smul, PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs, Real.dist_eq]
    have himg : ψ '' ({0} : Set ℝ) = {p} := by simp [ψ]
    rw [← himg, show (2 - 1 : ℕ) = 1 by rfl, hiso.euclideanHausdorffMeasure_image,
      Measure.euclideanHausdorffMeasure_one, hausdorffMeasure_real, measure_singleton]

/-- Concrete non-Cartesian 2D simplicial right-triangle mesh splitting `unitSquare2D` along the
diagonal $x_0 = x_1$ into two open triangles (`Bool`) and five closed line-segment edges (`Fin 5`).
-/
def splitUnitSquareTriMesh : PolyhedralMesh 2 unitSquare2D where
  Cell := Bool
  Face := Fin 5
  cellFintype := inferInstance
  faceFintype := inferInstance
  cellNonempty := ⟨false⟩
  dim_pos := by decide
  cell K := if K then {x | 0 < x 0 ∧ x 0 < x 1 ∧ x 1 < 1}
    else {x | 0 < x 1 ∧ x 1 < x 0 ∧ x 0 < 1}
  cell_nonempty K := by
    cases K
    · exact ⟨WithLp.toLp 2 ![3 / 4, 1 / 4], by simp; norm_num⟩
    · exact ⟨WithLp.toLp 2 ![1 / 4, 3 / 4], by simp; norm_num⟩
  cell_isBounded K := by
    refine isBounded_of_subset_unitClosedSquare fun x hx ↦ ?_
    cases K <;> simp only [Bool.false_eq_true, ↓reduceIte, mem_ofPred_eq] at hx <;>
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  cell_polyhedral K := by exact tri_cell_polyhedral K
  cell_subset K x hx := by
    cases K <;> simp only [Bool.false_eq_true, ↓reduceIte, mem_ofPred_eq] at hx <;>
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  cell_pairwise_disjoint K L hKL := by
    change Disjoint _ _
    rw [Set.disjoint_left]
    intro x hxK hxL
    cases K <;> cases L <;> simp only [Bool.false_eq_true, ↓reduceIte, mem_ofPred_eq] at hxK hxL
    · exact hKL rfl
    · linarith
    · linarith
    · exact hKL rfl
  iUnion_closure_cell := by
    ext x
    simp only [mem_iUnion, Bool.exists_bool, tri_closure_cell, closure_unitSquare2D,
      Bool.false_eq_true, ↓reduceIte, mem_ofPred_eq]
    constructor
    · rintro (⟨h1, h10, h0⟩ | ⟨h0, h01, h1⟩) <;>
        exact ⟨by linarith, by linarith, by linarith, by linarith⟩
    · rintro ⟨hx0a, hx0b, hx1a, hx1b⟩
      rcases le_total (x 0) (x 1) with h01 | h10
      · exact Or.inr ⟨hx0a, h01, hx1b⟩
      · exact Or.inl ⟨hx1a, h10, hx0b⟩
  face F := match F with
    | 0 => {x | x 1 = 0 ∧ x 0 ∈ Set.Icc (0 : ℝ) 1}
    | 1 => {x | x 0 = 1 ∧ x 1 ∈ Set.Icc (0 : ℝ) 1}
    | 2 => {x | x 1 = 1 ∧ x 0 ∈ Set.Icc (0 : ℝ) 1}
    | 3 => {x | x 0 = 0 ∧ x 1 ∈ Set.Icc (0 : ℝ) 1}
    | 4 => {x | x 0 = x 1 ∧ x 0 ∈ Set.Icc (0 : ℝ) 1}
  faceNormal F := match F with
    | 0 => -EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
    | 1 => EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
    | 2 => EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
    | 3 => -EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
    | 4 => (Real.sqrt 2 / 2) • (-EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
  faceOffset F := match F with
    | 0 => 0
    | 1 => 1
    | 2 => 1
    | 3 => 0
    | 4 => 0
  faceNormal_norm F := by
    fin_cases F <;> dsimp <;> first | (simp; done) | exact norm_diagUnitNormal
  face_subset_hyperplane F x hx := by
    fin_cases F <;> dsimp at hx ⊢ <;>
      simp only [inner_neg_right, inner_smul_right, inner_add_right,
        EuclideanSpace.inner_single_right, conj_trivial, one_mul]
    · linarith [hx.1]
    · exact hx.1
    · exact hx.1
    · linarith [hx.1]
    · rw [hx.1]; ring
  face_isClosed F := by
    have c0 : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 :=
      (EuclideanSpace.proj 0).continuous
    have c1 : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1 :=
      (EuclideanSpace.proj 1).continuous
    fin_cases F <;> dsimp
    · exact (isClosed_eq c1 continuous_const).inter (isClosed_Icc.preimage c0)
    · exact (isClosed_eq c0 continuous_const).inter (isClosed_Icc.preimage c1)
    · exact (isClosed_eq c1 continuous_const).inter (isClosed_Icc.preimage c0)
    · exact (isClosed_eq c0 continuous_const).inter (isClosed_Icc.preimage c1)
    · exact (isClosed_eq c0 c1).inter (isClosed_Icc.preimage c0)
  face_isBounded F := by
    refine isBounded_of_subset_unitClosedSquare fun x hx ↦ ?_
    fin_cases F <;> simp only [mem_ofPred_eq, mem_Icc] at hx <;>
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  face_convex F x hx y hy a b ha hb hab := by
    fin_cases F <;> dsimp at hx hy ⊢ <;> simp only [mem_Icc] at hx hy ⊢
    · exact ⟨by simp [hx.1, hy.1],
        ⟨by nlinarith [hx.2.1, hy.2.1], by nlinarith [hx.2.2, hy.2.2]⟩⟩
    · exact ⟨by simpa [hx.1, hy.1] using hab,
        ⟨by nlinarith [hx.2.1, hy.2.1], by nlinarith [hx.2.2, hy.2.2]⟩⟩
    · exact ⟨by simpa [hx.1, hy.1] using hab,
        ⟨by nlinarith [hx.2.1, hy.2.1], by nlinarith [hx.2.2, hy.2.2]⟩⟩
    · exact ⟨by simp [hx.1, hy.1],
        ⟨by nlinarith [hx.2.1, hy.2.1], by nlinarith [hx.2.2, hy.2.2]⟩⟩
    · exact ⟨by simp [hx.1, hy.1],
        ⟨by nlinarith [hx.2.1, hy.2.1], by nlinarith [hx.2.2, hy.2.2]⟩⟩
  face_hausdorff_pos F := by
    fin_cases F <;> dsimp
    · refine hausdorff_one_pos_of_unitSeg 0 (EuclideanSpace.single 0 1) (by simp) ?_
      rintro _ ⟨t, ht, rfl⟩
      simpa using ht
    · refine hausdorff_one_pos_of_unitSeg (EuclideanSpace.single 0 1)
        (EuclideanSpace.single 1 1) (by simp) ?_
      rintro _ ⟨t, ht, rfl⟩
      simpa using ht
    · refine hausdorff_one_pos_of_unitSeg (EuclideanSpace.single 1 1)
        (EuclideanSpace.single 0 1) (by simp) ?_
      rintro _ ⟨t, ht, rfl⟩
      simpa using ht
    · refine hausdorff_one_pos_of_unitSeg 0 (EuclideanSpace.single 1 1) (by simp) ?_
      rintro _ ⟨t, ht, rfl⟩
      simpa using ht
    · refine hausdorff_one_pos_of_unitSeg 0
        ((Real.sqrt 2 / 2) • (EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1)) ?_ ?_
      · have hsq : ‖EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
            EuclideanSpace.single (1 : Fin 2) (1 : ℝ)‖ ^ 2 = 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
          simp
          norm_num
        have hnorm : ‖EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
            EuclideanSpace.single (1 : Fin 2) (1 : ℝ)‖ = Real.sqrt 2 := by
          rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
        rw [norm_smul, Real.norm_of_nonneg (by positivity), hnorm]
        ring_nf
        rw [Real.sq_sqrt zero_le_two]
        norm_num
      · rintro _ ⟨t, ht, rfl⟩
        have hs2_nn : 0 ≤ Real.sqrt 2 / 2 := by positivity
        have hs2_le : Real.sqrt 2 / 2 ≤ 1 := by
          have : Real.sqrt 2 ≤ 2 := by
            rw [← Real.sqrt_sq zero_le_two]
            exact Real.sqrt_le_sqrt (by norm_num)
          linarith
        simp only [zero_add, PiLp.smul_apply, PiLp.add_apply, PiLp.single_apply, smul_eq_mul,
          Fin.isValue, Fin.reduceEq, ↓reduceIte, add_zero, zero_add, mul_one, mem_ofPred_eq,
          mem_Icc]
        exact ⟨trivial, mul_nonneg ht.1 hs2_nn, by nlinarith [ht.2, hs2_le]⟩
  face_pairwise_null F F' hne := by
    refine hausdorff_one_eq_zero_of_subsingleton fun x hx y hy ↦ ?_
    rcases hx with ⟨hx1, hx2⟩
    rcases hy with ⟨hy1, hy2⟩
    ext i
    fin_cases F <;> fin_cases F' <;> dsimp at hx1 hx2 hy1 hy2 <;>
      first | exact absurd rfl hne |
        (fin_cases i <;> dsimp <;> linarith [hx1.1, hx2.1, hy1.1, hy2.1])
  cellFaces K := if K then {2, 3, 4} else {0, 1, 4}
  frontier_cell_eq K := by
    rw [(tri_isOpen_cell K).frontier_eq, tri_closure_cell K]
    cases K
    · ext x
      simp only [Bool.false_eq_true, ↓reduceIte, Set.mem_sdiff, mem_iUnion,
        Finset.mem_insert, Finset.mem_singleton, exists_prop]
      constructor
      · rintro ⟨⟨h01, h10, hx0⟩, hnot⟩
        by_cases h1 : x 1 = 0
        · exact ⟨0, Or.inl rfl, h1, by linarith, hx0⟩
        · by_cases h2 : x 0 = 1
          · exact ⟨1, Or.inr (Or.inl rfl), h2, by linarith, by linarith⟩
          · by_cases h3 : x 0 = x 1
            · exact ⟨4, Or.inr (Or.inr rfl), h3, by linarith, hx0⟩
            · exact absurd ⟨lt_of_le_of_ne h01 (Ne.symm h1), lt_of_le_of_ne h10 (Ne.symm h3),
                lt_of_le_of_ne hx0 h2⟩ hnot
      · rintro ⟨F, rfl | rfl | rfl, hF⟩
        · exact ⟨⟨by linarith [hF.1], by linarith [hF.1, hF.2.1], hF.2.2⟩,
            fun h ↦ by linarith [h.1, hF.1]⟩
        · exact ⟨⟨hF.2.1, by linarith [hF.1, hF.2.2], by linarith [hF.1]⟩,
            fun h ↦ by linarith [h.2.2, hF.1]⟩
        · exact ⟨⟨by linarith [hF.1, hF.2.1], by linarith [hF.1], hF.2.2⟩,
            fun h ↦ by linarith [h.2.1, hF.1]⟩
    · ext x
      simp only [↓reduceIte, Set.mem_sdiff, mem_iUnion,
        Finset.mem_insert, Finset.mem_singleton, exists_prop]
      constructor
      · rintro ⟨⟨hx0, h01, h11⟩, hnot⟩
        by_cases h1 : x 1 = 1
        · exact ⟨2, Or.inl rfl, h1, by linarith, by linarith⟩
        · by_cases h2 : x 0 = 0
          · exact ⟨3, Or.inr (Or.inl rfl), h2, by linarith, h11⟩
          · by_cases h3 : x 0 = x 1
            · exact ⟨4, Or.inr (Or.inr rfl), h3, hx0, by linarith⟩
            · exact absurd ⟨lt_of_le_of_ne hx0 (Ne.symm h2), lt_of_le_of_ne h01 h3,
                lt_of_le_of_ne h11 h1⟩ hnot
      · rintro ⟨F, rfl | rfl | rfl, hF⟩
        · exact ⟨⟨hF.2.1, by linarith [hF.1, hF.2.2], by linarith [hF.1]⟩,
            fun h ↦ by linarith [h.2.2, hF.1]⟩
        · exact ⟨⟨by linarith [hF.1], by linarith [hF.1, hF.2.1], hF.2.2⟩,
            fun h ↦ by linarith [h.1, hF.1]⟩
        · exact ⟨⟨hF.2.1, by linarith [hF.1], by linarith [hF.1, hF.2.2]⟩,
            fun h ↦ by linarith [h.2.1, hF.1]⟩
  iUnion_cellFaces := by
    ext F
    fin_cases F <;> simp
  outNormal K F := match F with
    | 0 => -EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
    | 1 => EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
    | 2 => EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
    | 3 => -EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
    | 4 =>
      let n := (Real.sqrt 2 / 2) • (-EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
      if K then -n else n
  outNormal_norm K F hF := by
    cases K <;> fin_cases F <;> dsimp at hF ⊢ <;>
      first | exact absurd hF (by decide) | (simp; done) | exact norm_diagUnitNormal |
        exact norm_diagUnitNormal_neg
  outNormal_parallel K F hF := by
    cases K <;> fin_cases F <;> dsimp at hF ⊢ <;> simp at hF ⊢
  outNormal_strict_outward K F hF x hx y hy := by
    have hs2 : 0 < Real.sqrt 2 / 2 := by positivity
    cases K <;> fin_cases F <;> dsimp at hF hx hy ⊢ <;>
      try exact absurd hF (by decide)
    all_goals simp only [mem_Icc] at hy
    · simp only [inner_neg_right, inner_sub_left, EuclideanSpace.inner_single_right, conj_trivial,
        one_mul, hy.1]
      linarith [hx.1]
    · simp only [inner_sub_left, EuclideanSpace.inner_single_right, conj_trivial, one_mul, hy.1]
      linarith [hx.2.2]
    · simp only [inner_sub_left, inner_smul_right, inner_add_right, inner_neg_right,
        EuclideanSpace.inner_single_right, conj_trivial, one_mul, hy.1]
      nlinarith [hx.2.1]
    · simp only [inner_sub_left, EuclideanSpace.inner_single_right, conj_trivial, one_mul, hy.1]
      linarith [hx.2.2]
    · simp only [inner_neg_right, inner_sub_left, EuclideanSpace.inner_single_right, conj_trivial,
        one_mul, hy.1]
      linarith [hx.1]
    · simp only [inner_neg_right, inner_sub_left, inner_smul_right, inner_add_right,
        EuclideanSpace.inner_single_right, conj_trivial, one_mul, hy.1]
      nlinarith [hx.2.1]
  intFaces := {4}
  bdryFaces := {0, 1, 2, 3}
  disjoint_int_bdry := by decide
  faces_partition := by
    ext F
    fin_cases F <;> simp
  intFaces_spec F hF := by
    have r4 : F = 4 := by simpa using hF
    subst r4
    refine ⟨false, true, by decide, fun M ↦ by cases M <;> decide, ?_⟩
    rw [tri_closure_cell false, tri_closure_cell true]
    ext x
    simp only [Bool.false_eq_true, ↓reduceIte, mem_inter_iff, mem_ofPred_eq, mem_Icc]
    exact ⟨fun ⟨⟨_, h10, _⟩, ⟨hx0, h01', h11⟩⟩ ↦ ⟨le_antisymm h01' h10, hx0, by linarith [h11]⟩,
      fun ⟨heq, hx0, hx1⟩ ↦ ⟨⟨by linarith [heq, hx0], by linarith [heq], by linarith [hx1]⟩,
        ⟨hx0, by linarith [heq], by linarith [heq, hx1]⟩⟩⟩
  bdryFaces_spec F hF := by
    have hfr : frontier unitSquare2D =
        {x : EuclideanSpace ℝ (Fin 2) | 0 ≤ x 0 ∧ x 0 ≤ 1 ∧ 0 ≤ x 1 ∧ x 1 ≤ 1} \
          unitSquare2D := by
      rw [isOpen_unitSquare2D.frontier_eq, closure_unitSquare2D]
    fin_cases F <;> dsimp at hF ⊢ <;> try exact absurd hF (by decide)
    · refine ⟨⟨false, by decide, fun M hM ↦ by cases M <;> simp_all⟩, fun x hx ↦ ?_⟩
      rw [hfr]
      exact ⟨⟨hx.2.1, hx.2.2, by linarith [hx.1], by linarith [hx.1]⟩,
        fun h ↦ by linarith [h.2.1, hx.1]⟩
    · refine ⟨⟨false, by decide, fun M hM ↦ by cases M <;> simp_all⟩, fun x hx ↦ ?_⟩
      rw [hfr]
      exact ⟨⟨by linarith [hx.1], by linarith [hx.1], hx.2.1, hx.2.2⟩,
        fun h ↦ by linarith [h.1.2, hx.1]⟩
    · refine ⟨⟨true, by decide, fun M hM ↦ by cases M <;> simp_all⟩, fun x hx ↦ ?_⟩
      rw [hfr]
      exact ⟨⟨hx.2.1, hx.2.2, by linarith [hx.1], by linarith [hx.1]⟩,
        fun h ↦ by linarith [h.2.2, hx.1]⟩
    · refine ⟨⟨true, by decide, fun M hM ↦ by cases M <;> simp_all⟩, fun x hx ↦ ?_⟩
      rw [hfr]
      exact ⟨⟨by linarith [hx.1], by linarith [hx.1], hx.2.1, hx.2.2⟩,
        fun h ↦ by linarith [h.1.1, hx.1]⟩

/-- `splitUnitSquareTriMesh` has `2` triangular cells. -/
@[simp]
theorem card_splitUnitSquareTriMesh_cell : Fintype.card splitUnitSquareTriMesh.Cell = 2 :=
  Fintype.card_bool

/-- `splitUnitSquareTriMesh` has `1` interior diagonal face. -/
@[simp]
theorem card_splitUnitSquareTriMesh_intFaces : splitUnitSquareTriMesh.intFaces.card = 1 :=
  Finset.card_singleton (4 : Fin 5)

end SimplicialWitness

end PaperLib.HybridizableDG
