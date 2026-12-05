/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumericalAnalysis.FiniteVolume.TPFA.CartesianGrid
public import Mathlib.LinearAlgebra.CrossProduct

import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.MeasureTheory.Function.L2Space
import TauCeti.Geometry.Euclidean.Volume.Measure
import TauCeti.MeasureTheory.Measure.Lebesgue.OrthogonalSlices

/-!
# Conforming Polyhedral Meshes, Cellwise Gauss--Green, and Face Jumps

Formalizes $d$-dimensional conforming polyhedral finite element meshes (`PolyhedralMesh`) on
domains $\Omega \subseteq \mathbb{R}^d$ ($d \ge 1$) in Lean with standard axioms, without affine
reference mappings or TPFA two-point center orthogonality:

* Conforming polyhedral meshes (`PolyhedralMesh`), cell diameters (`cellDiam`), global mesh size
  (`meshSize`), opposite outward normals (`outNormal_int_neg`), inscribed-ball shape regularity
  (`IsShapeRegular`), $\rho \le 1/2$ and facet cone-height bounds, and cellwise $C^1$ Gauss--Green.
* Interior neighbor involution (`neighborCell`), two-sided face jumps (`faceJump`) and averages
  (`faceAvg`), single-valued jump vanishing, global antisymmetric face cancellation, and broken
  boundary jump/average pairing laws (general bilinear, normal flux, and 3D cross product).
* Forgetful coercion `PaperLib.NumericalAnalysis.TPFA.AdmissibleMesh.toConformingPolyhedralMesh` and
  uniform cubic mesh `uniformCubeMesh` on $(0, 1)^d$ with mesh size $\sqrt{d}/N$ and
  $\bigl(1/(2\sqrt{d}), 2d\bigr)$-shape regularity.

## Main declarations

* `NumericalAnalysis.PolyhedralFEM.PolyhedralMesh`, `PolyhedralMesh.cellDiam`,
  `PolyhedralMesh.meshSize`, `PolyhedralMesh.IsShapeRegular`
* `NumericalAnalysis.PolyhedralFEM.PolyhedralMesh.outNormal_int_neg`,
  `PolyhedralMesh.IsShapeRegular.le_half`,
  `PolyhedralMesh.IsShapeRegular.cone_height_ge`,
  `PolyhedralMesh.IsShapeRegular.exists_ball_and_cone_height`,
  `PolyhedralMesh.setIntegral_cell_trace_fderiv`, `PolyhedralMesh.setIntegral_cell_fderiv_apply`
* `PolyhedralMesh.neighborCell`, `PolyhedralMesh.faceJump`, `PolyhedralMesh.faceAvg`,
  `PolyhedralMesh.faceJump_add_faceAvg`, `PolyhedralMesh.sum_cellFaces_eq_zero_of_antisymm`,
  `PolyhedralMesh.sum_cellFaces_setIntegral_faceAvg_eq_faceJump`
* `PaperLib.NumericalAnalysis.TPFA.AdmissibleMesh.toConformingPolyhedralMesh`, `uniformCubeMesh`,
  `uniformCubeMesh_meshSize`, `uniformCubeMesh_isShapeRegular`
-/

@[expose] public section

noncomputable section

open Bornology Filter MeasureTheory Metric Module Set TauCeti TopologicalSpace
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace NumericalAnalysis.PolyhedralFEM

/-! ### 1. Conforming Polyhedral Mesh Structure and Basic Geometry -/

/-- A conforming $d$-dimensional polyhedral mesh on $\Omega \subseteq \mathbb{R}^d$ ($d \ge 1$)
consisting of pairwise disjoint open bounded convex polyhedra covering $\overline{\Omega}$ and
closed bounded convex $(d - 1)$-dimensional faces partitioned into interior and boundary faces. -/
structure PolyhedralMesh (d : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin d))) where
  /-- Finite index type of mesh polyhedral elements (cells). -/
  Cell : Type*
  /-- Finite index type of mesh faces. -/
  Face : Type*
  /-- `Fintype` instance on cells. -/
  cellFintype : Fintype Cell
  /-- `Fintype` instance on faces. -/
  faceFintype : Fintype Face
  /-- Nonemptiness of the cell index type. -/
  cellNonempty : Nonempty Cell
  /-- Positive ambient spatial dimension `d ≥ 1`. -/
  dim_pos : 0 < d
  /-- Open polyhedral element `K ⊆ Ω`. -/
  cell : Cell → Set (EuclideanSpace ℝ (Fin d))
  /-- Every cell is nonempty. -/
  cell_nonempty : ∀ K, (cell K).Nonempty
  /-- Every cell is bounded. -/
  cell_isBounded : ∀ K, Bornology.IsBounded (cell K)
  /-- Every cell admits a finite unit-normal open polyhedron presentation. -/
  cell_polyhedral : ∀ K, ∃ (ι : Type) (_ : Fintype ι)
    (ν : ι → EuclideanSpace ℝ (Fin d)) (c : ι → ℝ),
    (∀ j, ‖ν j‖ = 1) ∧ Pairwise (fun i j ↦ ν i ≠ ν j) ∧ cell K = openPolyhedron ν c
  /-- Every cell is contained in `Ω`. -/
  cell_subset : ∀ K, cell K ⊆ Ω
  /-- Distinct cells are pairwise disjoint. -/
  cell_pairwise_disjoint : Pairwise (Function.onFun Disjoint cell)
  /-- The closed cells cover `closure Ω`. -/
  iUnion_closure_cell : (⋃ K, closure (cell K)) = closure Ω
  /-- Closed convex face `σ`. -/
  face : Face → Set (EuclideanSpace ℝ (Fin d))
  /-- Unit normal direction of the affine hyperplane supporting `face σ`. -/
  faceNormal : Face → EuclideanSpace ℝ (Fin d)
  /-- Affine hyperplane offset of `face σ`. -/
  faceOffset : Face → ℝ
  /-- `faceNormal σ` is a unit vector. -/
  faceNormal_norm : ∀ σ, ‖faceNormal σ‖ = 1
  /-- `face σ` lies in `{x | ⟪x, faceNormal σ⟫ = faceOffset σ}`. -/
  face_subset_hyperplane : ∀ σ, face σ ⊆ {x | ⟪x, faceNormal σ⟫ = faceOffset σ}
  /-- Every face is closed. -/
  face_isClosed : ∀ σ, IsClosed (face σ)
  /-- Every face is bounded. -/
  face_isBounded : ∀ σ, Bornology.IsBounded (face σ)
  /-- Every face is convex. -/
  face_convex : ∀ σ, Convex ℝ (face σ)
  /-- Every face has strictly positive `(d - 1)`-dimensional Euclidean Hausdorff measure. -/
  face_hausdorff_pos : ∀ σ, 0 < μHE[d - 1] (face σ)
  /-- Distinct faces intersect in a `μHE[d - 1]`-null set. -/
  face_pairwise_null : Pairwise fun σ σ' ↦ μHE[d - 1] (face σ ∩ face σ') = 0
  /-- Finite set of faces forming `frontier (cell K)`. -/
  cellFaces : Cell → Finset Face
  /-- The faces of `K` cover `frontier (cell K)`. -/
  frontier_cell_eq : ∀ K, frontier (cell K) = ⋃ σ ∈ cellFaces K, face σ
  /-- Every face belongs to at least one cell. -/
  iUnion_cellFaces : (⋃ K, (cellFaces K : Set Face)) = univ
  /-- Unit normal to `face σ` pointing outward from `cell K`. -/
  outNormal : Cell → Face → EuclideanSpace ℝ (Fin d)
  /-- `outNormal K σ` is a unit vector for `σ ∈ cellFaces K`. -/
  outNormal_norm : ∀ K, ∀ σ ∈ cellFaces K, ‖outNormal K σ‖ = 1
  /-- `outNormal K σ` is parallel to `faceNormal σ`. -/
  outNormal_parallel : ∀ K, ∀ σ ∈ cellFaces K,
    outNormal K σ = faceNormal σ ∨ outNormal K σ = -faceNormal σ
  /-- `outNormal K σ` points strictly outward from `cell K` toward `face σ`. -/
  outNormal_strict_outward : ∀ K, ∀ σ ∈ cellFaces K,
    ∀ x ∈ cell K, ∀ y ∈ face σ, 0 < ⟪y - x, outNormal K σ⟫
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
  intFaces_spec : ∀ σ ∈ intFaces, ∃ K L : Cell, K ≠ L ∧
    (∀ K' : Cell, σ ∈ cellFaces K' ↔ K' = K ∨ K' = L) ∧
      closure (cell K) ∩ closure (cell L) = face σ
  /-- Two distinct closed cells meet either in an interior face or in a `μHE[d - 1]`-null set. -/
  inter_closure_cells_eq_or_null : ∀ K L : Cell, K ≠ L →
    (∃ σ ∈ intFaces, closure (cell K) ∩ closure (cell L) = face σ) ∨
    μHE[d - 1] (closure (cell K) ∩ closure (cell L)) = 0
  /-- Each boundary face belongs to a unique cell and lies in `frontier Ω`. -/
  bdryFaces_spec : ∀ σ ∈ bdryFaces, (∃! K : Cell, σ ∈ cellFaces K) ∧ face σ ⊆ frontier Ω
  /-- Boundary faces cover `frontier Ω`. -/
  iUnion_bdryFaces : (⋃ σ ∈ bdryFaces, face σ) = frontier Ω

namespace PolyhedralMesh

section BasicAPI

variable {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))} (M : PolyhedralMesh d Ω)

/-- Canonical `Fintype` instance on `M.Cell`. -/
instance instFintypeCell : Fintype M.Cell := M.cellFintype

/-- Canonical `Fintype` instance on `M.Face`. -/
instance instFintypeFace : Fintype M.Face := M.faceFintype

/-- Canonical `Nonempty` instance on `M.Cell`. -/
instance instNonemptyCell : Nonempty M.Cell := M.cellNonempty

/-- Every cell `M.cell K` is open. -/
theorem isOpen_cell (K : M.Cell) : IsOpen (M.cell K) := by
  obtain ⟨_, _, ν, c, _, _, hK⟩ := M.cell_polyhedral K; exact hK ▸ isOpen_openPolyhedron ν c

/-- Every cell `M.cell K` is convex. -/
theorem convex_cell (K : M.Cell) : Convex ℝ (M.cell K) := by
  obtain ⟨_, _, ν, c, _, _, hK⟩ := M.cell_polyhedral K; exact hK ▸ convex_openPolyhedron ν c

/-- Every cell `M.cell K` is Borel measurable. -/
theorem measurableSet_cell (K : M.Cell) : MeasurableSet (M.cell K) :=
  (M.isOpen_cell K).measurableSet

/-- Every closed cell `closure (M.cell K)` is compact. -/
theorem isCompact_closure_cell (K : M.Cell) : IsCompact (closure (M.cell K)) :=
  (M.cell_isBounded K).isCompact_closure

/-- Every face `M.face σ` is compact. -/
theorem isCompact_face (σ : M.Face) : IsCompact (M.face σ) :=
  Metric.isCompact_of_isClosed_isBounded (M.face_isClosed σ) (M.face_isBounded σ)

/-- Every face `M.face σ` is Borel measurable. -/
theorem measurableSet_face (σ : M.Face) : MeasurableSet (M.face σ) :=
  (M.face_isClosed σ).measurableSet

/-- Every face `M.face σ` is nonempty. -/
theorem face_nonempty (σ : M.Face) : (M.face σ).Nonempty := by
  by_contra h; rw [Set.not_nonempty_iff_eq_empty] at h
  have hpos := M.face_hausdorff_pos σ; simp [h] at hpos

/-- Every face `σ ∈ M.cellFaces K` lies in `closure (M.cell K)`. -/
theorem face_subset_closure_cell {K : M.Cell} {σ : M.Face} (hK : σ ∈ M.cellFaces K) :
    M.face σ ⊆ closure (M.cell K) :=
  (M.frontier_cell_eq K ▸ subset_biUnion_of_mem hK).trans frontier_subset_closure

/-- Every cell `K` has a nonempty set of faces `M.cellFaces K`. -/
theorem cellFaces_nonempty (K : M.Cell) : (M.cellFaces K).Nonempty := by
  by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h
  rcases isClopen_iff.1 ⟨frontier_subset_iff_isClosed.1 (by simp [M.frontier_cell_eq K, h]),
    M.isOpen_cell K⟩ with hempty | huniv
  · exact (M.cell_nonempty K).ne_empty hempty
  · obtain ⟨R, hR⟩ := (M.cell_isBounded K).subset_closedBall 0
    have h0R : 0 ≤ R := by simpa [mem_closedBall_zero_iff] using hR (a := 0) (by simp [huniv])
    have hmem := hR (a := (R + 1) • EuclideanSpace.single ⟨0, M.dim_pos⟩ (1 : ℝ))
      (by simp [huniv])
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by linarith),
      PiLp.norm_single, norm_one, mul_one] at hmem; linarith

/-- Canonical `Nonempty` instance on `M.Face`. -/
instance instNonemptyFace : Nonempty M.Face :=
  let ⟨K⟩ := M.cellNonempty; let ⟨σ, _⟩ := M.cellFaces_nonempty K; ⟨σ⟩

/-- Lebesgue measure $\mathrm{vol}(K)$ of cell `K`. -/
def cellMeasure (K : M.Cell) : ℝ := volume.real (M.cell K)

theorem cellMeasure_def (K : M.Cell) : M.cellMeasure K = volume.real (M.cell K) := rfl

/-- Every cell has strictly positive finite Lebesgue measure `0 < M.cellMeasure K`. -/
theorem cellMeasure_pos (K : M.Cell) : 0 < M.cellMeasure K :=
  ENNReal.toReal_pos ((M.isOpen_cell K).measure_pos volume (M.cell_nonempty K)).ne'
    ((M.isCompact_closure_cell K).measure_lt_top.trans_le' (measure_mono subset_closure)).ne

/-- Every face has finite `(d - 1)`-dimensional Euclidean Hausdorff measure. -/
theorem euclideanHausdorffMeasure_face_lt_top (σ : M.Face) : μHE[d - 1] (M.face σ) < ⊤ := by
  obtain ⟨R, hR⟩ := (M.face_isBounded σ).subset_closedBall 0
  refine (measure_mono (subset_inter hR (M.face_subset_hyperplane σ))).trans_lt ?_
  have hmeas : MeasurableSet
      {x : EuclideanSpace ℝ (Fin d) | ⟪x, M.faceNormal σ⟫ = M.faceOffset σ} :=
    (isClosed_eq (continuous_id.inner continuous_const) continuous_const).measurableSet
  rw [show d - 1 = finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1 by simp,
    ← Measure.restrict_apply' hmeas,
    TauCeti.euclideanHausdorffMeasure_restrict_setOf_inner_eq (M.faceNormal_norm σ),
    Measure.map_apply (isometry_smul_add_coe (M.faceOffset σ)).continuous.measurable
      measurableSet_closedBall]
  exact ((isometry_smul_add_coe (ν := M.faceNormal σ) (M.faceOffset σ)).isClosedEmbedding
    |>.isCompact_preimage (isCompact_closedBall 0 R)).measure_lt_top

/-- $(d - 1)$-dimensional Euclidean Hausdorff measure $\mathcal{H}^{d-1}(\sigma)$ of face `σ`. -/
def faceMeasure (σ : M.Face) : ℝ := (μHE[d - 1]).real (M.face σ)

theorem faceMeasure_def (σ : M.Face) : M.faceMeasure σ = (μHE[d - 1]).real (M.face σ) := rfl

/-- Every face has strictly positive finite Hausdorff measure `0 < M.faceMeasure σ`. -/
theorem faceMeasure_pos (σ : M.Face) : 0 < M.faceMeasure σ :=
  ENNReal.toReal_pos (M.face_hausdorff_pos σ).ne' (M.euclideanHausdorffMeasure_face_lt_top σ).ne

/-- Every face belongs to either `intFaces` or `bdryFaces`. -/
theorem mem_intFaces_or_bdryFaces (σ : M.Face) : σ ∈ M.intFaces ∨ σ ∈ M.bdryFaces := by
  have hmem : σ ∈ (M.intFaces : Set M.Face) ∪ M.bdryFaces := by rw [M.faces_partition]; trivial
  exact hmem

/-- No boundary face belongs to `intFaces`. -/
theorem not_mem_intFaces_of_mem_bdryFaces {σ : M.Face} (hσ : σ ∈ M.bdryFaces) : σ ∉ M.intFaces :=
  Finset.disjoint_right.1 M.disjoint_int_bdry hσ

private lemma intFaces_union_bdryFaces [DecidableEq M.Face] :
    M.intFaces ∪ M.bdryFaces = Finset.univ := by ext σ; simp [M.mem_intFaces_or_bdryFaces σ]

/-- The finite set of cells incident to face `σ`. -/
def incidentCells (σ : M.Face) : Finset M.Cell :=
  @Finset.filter M.Cell (fun K ↦ σ ∈ M.cellFaces K) (Classical.decPred _) Finset.univ

@[simp, grind =]
theorem mem_incidentCells_iff {σ : M.Face} {K : M.Cell} :
    K ∈ M.incidentCells σ ↔ σ ∈ M.cellFaces K := by classical simp [incidentCells]

/-- Every face is incident to at least one cell. -/
theorem incidentCells_nonempty (σ : M.Face) : (M.incidentCells σ).Nonempty := by
  obtain ⟨K, hK⟩ := mem_iUnion.1 (M.iUnion_cellFaces.symm ▸ mem_univ σ)
  exact ⟨K, M.mem_incidentCells_iff.2 hK⟩

/-- A canonical cell incident to face `σ`. -/
def faceCell (σ : M.Face) : M.Cell := (M.incidentCells_nonempty σ).choose

theorem mem_cellFaces_faceCell (σ : M.Face) : σ ∈ M.cellFaces (M.faceCell σ) :=
  M.mem_incidentCells_iff.1 (M.incidentCells_nonempty σ).choose_spec

/-- Every interior face incident to `K` is also incident to a distinct cell `L ≠ K`. -/
theorem otherCell_of_mem_intFaces {σ : M.Face} (hσ : σ ∈ M.intFaces) {K : M.Cell}
    (hK : σ ∈ M.cellFaces K) : ∃ L : M.Cell, L ≠ K ∧ σ ∈ M.cellFaces L := by
  obtain ⟨K', L', hne', hiff, -⟩ := M.intFaces_spec σ hσ
  rcases (hiff K).1 hK with rfl | rfl
  · exact ⟨L', hne'.symm, (hiff L').2 (Or.inr rfl)⟩
  · exact ⟨K', hne', (hiff K').2 (Or.inl rfl)⟩

/-- An interior face `σ` with distinct incident cells `K ≠ L` has `incidentCells σ = {K, L}`. -/
theorem incidentCells_int {σ : M.Face} {K L : M.Cell} (hKL : K ≠ L)
    (hK : σ ∈ M.cellFaces K) (hL : σ ∈ M.cellFaces L) (hσ : σ ∈ M.intFaces) :
    M.incidentCells σ = by classical exact {K, L} := by
  classical
  obtain ⟨_, _, _, hiff, -⟩ := M.intFaces_spec σ hσ
  ext K'; simp only [mem_incidentCells_iff, Finset.mem_insert, Finset.mem_singleton, hiff K']
  rcases (hiff K).1 hK with rfl | rfl <;> rcases (hiff L).1 hL with rfl | rfl <;>
    first | exact absurd rfl hKL | rfl | exact or_comm

/-- A boundary face `σ ∈ M.bdryFaces` incident to `K` has `incidentCells σ = {K}`. -/
theorem incidentCells_bdry {σ : M.Face} {K : M.Cell} (hσ : σ ∈ M.bdryFaces)
    (hK : σ ∈ M.cellFaces K) : M.incidentCells σ = {K} := by
  classical
  obtain ⟨⟨_, _, hu⟩, -⟩ := M.bdryFaces_spec σ hσ
  ext K'; simp only [mem_incidentCells_iff, Finset.mem_singleton]
  exact ⟨fun hK' ↦ (hu K' hK').trans (hu K hK).symm, fun h ↦ h ▸ hK⟩

end BasicAPI

/-! ### 2. Cell Diameters, Outward Normals, Shape Regularity, and Cellwise Gauss--Green -/

section GeometryAndGaussGreen

variable {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))} (M : PolyhedralMesh d Ω)

/-- Euclidean diameter $h_K = \mathrm{diam}(K)$ of cell `K`. -/
def cellDiam (K : M.Cell) : ℝ := Metric.diam (M.cell K)

theorem cellDiam_def (K : M.Cell) : M.cellDiam K = Metric.diam (M.cell K) := rfl

/-- Every cell diameter is strictly positive: `0 < M.cellDiam K`. -/
theorem cellDiam_pos (K : M.Cell) : 0 < M.cellDiam K := by
  obtain ⟨x, hx⟩ := M.cell_nonempty K
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 (M.isOpen_cell K) x hx
  let u : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, M.dim_pos⟩ (1 : ℝ)
  have hu : ‖u‖ = 1 := by simp [u, PiLp.norm_single]
  have hxp : x + (r / 2) • u ∈ M.cell K := hball <| by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, hu, mul_one,
      Real.norm_of_nonneg (by positivity)]; exact half_lt_self hr
  have hxm : x - (r / 2) • u ∈ M.cell K := hball <| by
    rw [mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, hu, mul_one,
      Real.norm_of_nonneg (by positivity)]; exact half_lt_self hr
  have hdist : dist (x + (r / 2) • u) (x - (r / 2) • u) = r := by
    rw [dist_eq_norm, show (x + (r / 2) • u) - (x - (r / 2) • u) = r • u by module,
      norm_smul, hu, mul_one, Real.norm_of_nonneg hr.le]
  exact hr.trans_le (hdist ▸ Metric.dist_le_diam_of_mem (M.cell_isBounded K) hxp hxm)

/-- Any two points in `closure (M.cell K)` lie at distance at most `M.cellDiam K`. -/
theorem dist_le_cellDiam_of_mem_closure {K : M.Cell} {x y : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ closure (M.cell K)) (hy : y ∈ closure (M.cell K)) : dist x y ≤ M.cellDiam K := by
  rw [cellDiam_def, ← Metric.diam_closure]
  exact Metric.dist_le_diam_of_mem (M.cell_isBounded K).closure hx hy

/-- Global mesh size $h = \max_{K \in \mathcal{M}} h_K$. -/
def meshSize : ℝ := Finset.univ.sup' Finset.univ_nonempty M.cellDiam

theorem meshSize_def : M.meshSize = Finset.univ.sup' Finset.univ_nonempty M.cellDiam := rfl

/-- Every cell diameter is bounded above by the global mesh size: `M.cellDiam K ≤ M.meshSize`. -/
theorem cellDiam_le_meshSize (K : M.Cell) : M.cellDiam K ≤ M.meshSize :=
  Finset.le_sup' M.cellDiam (Finset.mem_univ K)

/-- The global mesh size is strictly positive: `0 < M.meshSize`. -/
theorem meshSize_pos : 0 < M.meshSize :=
  let ⟨K⟩ := M.cellNonempty; (M.cellDiam_pos K).trans_le (M.cellDiam_le_meshSize K)

private lemma halfSpace_normal_eq_of_ball_subset {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] {ν ν' : F} (hν : ‖ν‖ = 1) (hν' : ‖ν'‖ = 1) {c c' : ℝ}
    {y : F} (hy : ⟪y, ν⟫ = c) (hy' : ⟪y, ν'⟫ = c') {δ : ℝ} (hδ : 0 < δ)
    (hsub : {z | ⟪z, ν'⟫ < c'} ∩ ball y δ ⊆ {z | ⟪z, ν⟫ < c}) : ν' = ν := by
  by_contra hne; by_cases hneg : ν' = -ν
  · have hlt := hsub (a := y + (δ / 2) • ν) ⟨by
      change ⟪y + (δ / 2) • ν, ν'⟫ < c'
      rw [hneg, inner_neg_right, inner_add_left, real_inner_smul_left,
        real_inner_self_eq_norm_sq, hν, hy, ← hy', hneg, inner_neg_right, hy]; linarith,
      by rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, hν, mul_one,
          Real.norm_of_nonneg (by positivity)]; exact half_lt_self hδ⟩
    rw [mem_ofPred_eq, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hν, hy]
      at hlt; linarith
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
      rw [heq, real_inner_self_eq_norm_sq]; exact sq_pos_of_pos (norm_pos_iff.2 hw_ne)
    let t := δ / (2 * ‖w‖ + 2); have ht_pos : 0 < t := by positivity
    have hlt := hsub (a := y - t • w) ⟨by
      change ⟪y - t • w, ν'⟫ < c'; rw [inner_sub_left, real_inner_smul_left, hy']; nlinarith,
      by rw [mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
           Real.norm_of_nonneg ht_pos.le]
         have : ‖w‖ / (‖w‖ + 1) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
         have : t * ‖w‖ = (δ / 2) * (‖w‖ / (‖w‖ + 1)) := by dsimp [t]; field_simp
         nlinarith [half_lt_self hδ]⟩
    rw [mem_ofPred_eq, inner_sub_left, real_inner_smul_left, hw_nu, hy, mul_zero, sub_zero] at hlt
    exact lt_irrefl c hlt

private lemma face_subset_outNormal_hyperplane {K : M.Cell} {σ : M.Face}
    (hK : σ ∈ M.cellFaces K) {y₀ : EuclideanSpace ℝ (Fin d)} (hy₀ : y₀ ∈ M.face σ) :
    M.face σ ⊆ {x | ⟪x, M.outNormal K σ⟫ = ⟪y₀, M.outNormal K σ⟫} := fun y hy ↦ by
  have h1 := M.face_subset_hyperplane σ hy; have h2 := M.face_subset_hyperplane σ hy₀
  rcases M.outNormal_parallel K σ hK with h | h <;> simp_all

/-- Every face `σ ∈ M.cellFaces K` lies inside a unique polyhedron facet `i` of a unit-normal
open polyhedron presentation of `M.cell K`, with matching normal `M.outNormal K σ = ν i`. -/
theorem exists_polyhedronFacet_of_mem_cellFaces {K : M.Cell} {σ : M.Face}
    (hK : σ ∈ M.cellFaces K) {ι : Type} [Finite ι] {ν : ι → EuclideanSpace ℝ (Fin d)}
    {c : ι → ℝ} (hν : ∀ j, ‖ν j‖ = 1) (hdist : Pairwise (fun i j ↦ ν i ≠ ν j))
    (hcell : M.cell K = openPolyhedron ν c) :
    ∃ i : ι, M.outNormal K σ = ν i ∧ M.face σ ⊆ polyhedronFacet ν c i := by
  have := Fintype.ofFinite ι
  have hdim : finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1 = d - 1 := by simp
  obtain ⟨y, hy_face, hy_nr⟩ := not_subset.1 fun hsub ↦ (M.face_hausdorff_pos σ).ne' <|
    measure_mono_null hsub <|
      hdim ▸ euclideanHausdorffMeasure_polyhedronRidgeLocus_eq_zero hν hdist c
  have hyf : y ∈ frontier (openPolyhedron ν c) :=
    hcell ▸ M.frontier_cell_eq K ▸ mem_biUnion hK hy_face
  obtain ⟨i, hyi⟩ := mem_iUnion.1
    (((frontier_openPolyhedron_eq_iUnion_openPolyhedronFacet_union_ridgeLocus ν c).subset
      hyf).resolve_right hy_nr)
  obtain ⟨δ, hδ, hball, -⟩ := exists_ball_inter_openPolyhedron_eq_halfSpace hν c hyi
  have hνi : ν i = M.outNormal K σ := halfSpace_normal_eq_of_ball_subset
    (M.outNormal_norm K σ hK) (hν i) rfl hyi.2.1 hδ fun z hz ↦ sub_pos.1 <| by
      simpa [inner_sub_left] using M.outNormal_strict_outward K σ hK z
        (hcell.symm ▸ (hball.symm.subset hz).1) y hy_face
  refine ⟨i, hνi.symm, fun z hz ↦ ⟨hcell ▸ M.frontier_cell_eq K ▸ mem_biUnion hK hz, ?_⟩⟩
  rw [mem_polyhedronHyperplane_iff, hνi, show c i = ⟪y, M.outNormal K σ⟫ by rw [← hyi.2.1, hνi]]
  exact face_subset_outNormal_hyperplane M hK hy_face hz

/-- On any face `σ` shared by two distinct cells `K ≠ L`, `M.outNormal L σ = - M.outNormal K σ`. -/
theorem outNormal_int_neg {σ : M.Face} {K L : M.Cell} (hKL : K ≠ L)
    (hK : σ ∈ M.cellFaces K) (hL : σ ∈ M.cellFaces L) :
    M.outNormal L σ = -M.outNormal K σ := by
  have hne : M.outNormal L σ ≠ M.outNormal K σ := fun hEq ↦ by
    obtain ⟨_, _, νK, cK, hνK, hdistK, hcellK⟩ := M.cell_polyhedral K
    obtain ⟨_, _, νL, cL, hνL, hdistL, hcellL⟩ := M.cell_polyhedral L
    obtain ⟨i, hνKi, hsubK⟩ := exists_polyhedronFacet_of_mem_cellFaces M hK hνK hdistK hcellK
    obtain ⟨j, hνLj, hsubL⟩ := exists_polyhedronFacet_of_mem_cellFaces M hL hνL hdistL hcellL
    have hdim : finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1 = d - 1 := by simp
    obtain ⟨y, hy_face, hy_nr⟩ := not_subset.1 fun hsub :
        M.face σ ⊆ polyhedronRidgeLocus νK cK ∪ polyhedronRidgeLocus νL cL ↦
      (M.face_hausdorff_pos σ).ne' <| measure_mono_null hsub <| measure_union_null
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
    let ν := M.outNormal K σ; have hν : ‖ν‖ = 1 := M.outNormal_norm K σ hK
    have hνEqL : νL j = ν := hνLj.symm.trans hEq
    have hcK : cK i = ⟪y, ν⟫ := by rw [← (hsubK hy_face).2.out, ← hνKi]
    have hcL : cL j = ⟪y, ν⟫ := by rw [← (hsubL hy_face).2.out, hνEqL]
    let δ := min δ₁ δ₂; have hδ : 0 < δ := lt_min hδ₁ hδ₂
    have hz_lt : ⟪y - (δ / 2) • ν, ν⟫ < ⟪y, ν⟫ := by
      rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hν]; linarith
    have hball_pt {δ' : ℝ} (hle : δ ≤ δ') : y - (δ / 2) • ν ∈ ball y δ' := by
      rw [mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
        Real.norm_of_nonneg (by positivity), hν, mul_one]
      exact (half_lt_self hδ).trans_le hle
    exact (M.cell_pairwise_disjoint hKL).le_bot
      ⟨hcellK.symm ▸ (hballK.symm.subset ⟨by simpa [← hνKi, hcK] using hz_lt,
          hball_pt (min_le_left _ _)⟩).1,
       hcellL.symm ▸ (hballL.symm.subset ⟨by simpa [hνEqL, hcL] using hz_lt,
          hball_pt (min_le_right _ _)⟩).1⟩
  rcases M.outNormal_parallel K σ hK with hKp | hKn <;>
    rcases M.outNormal_parallel L σ hL with hLp | hLn <;>
    first | exact absurd (hLp.trans hKp.symm) hne | rw [hLn, hKp] |
      rw [hLp, hKn, neg_neg] | exact absurd (hLn.trans hKn.symm) hne

/-- Inscribed-ball shape regularity of a polyhedral mesh with parameter `ρ > 0` and uniform face
cardinality bound `N_face`. -/
def IsShapeRegular (ρ : ℝ) (N_face : ℕ) : Prop :=
  0 < ρ ∧ (∀ K : M.Cell, (M.cellFaces K).card ≤ N_face) ∧
    ∀ K : M.Cell, ∃ xK ∈ M.cell K, Metric.ball xK (ρ * M.cellDiam K) ⊆ M.cell K

theorem isShapeRegular_def (ρ : ℝ) (N_face : ℕ) :
    M.IsShapeRegular ρ N_face =
      (0 < ρ ∧ (∀ K : M.Cell, (M.cellFaces K).card ≤ N_face) ∧
        ∀ K : M.Cell, ∃ xK ∈ M.cell K, Metric.ball xK (ρ * M.cellDiam K) ⊆ M.cell K) := rfl

@[simp, grind =]
theorem isShapeRegular_iff {ρ : ℝ} {N_face : ℕ} :
    M.IsShapeRegular ρ N_face ↔
      0 < ρ ∧ (∀ K : M.Cell, (M.cellFaces K).card ≤ N_face) ∧
        ∀ K : M.Cell, ∃ xK ∈ M.cell K, Metric.ball xK (ρ * M.cellDiam K) ⊆ M.cell K := Iff.rfl

/-- Cellwise Gauss--Green divergence theorem for vector fields `Φ ∈ C¹(ℝ^d; ℝ^d)`. -/
theorem setIntegral_cell_trace_fderiv (K : M.Cell)
    {Φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hΦ : ContDiff ℝ 1 Φ) :
    ∫ x in M.cell K, LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
      (fderiv ℝ Φ x : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) =
    ∑ σ ∈ M.cellFaces K, ∫ y in M.face σ, ⟪Φ y, M.outNormal K σ⟫ ∂μHE[d - 1] := by
  classical
  obtain ⟨ι, _, ν, c, hν, hdist, hcell⟩ := M.cell_polyhedral K
  have hgg := TauCeti.setIntegral_openPolyhedron_trace_fderiv hν hdist c
    (hcell ▸ M.cell_isBounded K) hΦ
  rw [← hcell, finrank_euclideanSpace_fin] at hgg; rw [hgg]
  have hdim : finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1 = d - 1 := by simp
  choose fIdx hfIdx using fun σ (hK : σ ∈ M.cellFaces K) ↦
    M.exists_polyhedronFacet_of_mem_cellFaces hK hν hdist hcell
  let F_of (i : ι) := (M.cellFaces K).filter (fun σ ↦ M.outNormal K σ = ν i)
  have hfacet_ae (i : ι) : polyhedronFacet ν c i =ᵐ[μHE[d - 1]] ⋃ σ ∈ F_of i, M.face σ := by
    have hsub1 : (⋃ σ ∈ F_of i, M.face σ) ⊆ polyhedronFacet ν c i :=
      iUnion₂_subset fun σ hσ ↦ by
        rw [Finset.mem_filter] at hσ
        exact (by_contra fun hne ↦ hdist hne ((hfIdx σ hσ.1).1.symm.trans hσ.2) :
          fIdx σ hσ.1 = i) ▸ (hfIdx σ hσ.1).2
    refine ae_eq_set.2 ⟨measure_mono_null (t := polyhedronRidgeLocus ν c) (fun x hx ↦ ?_)
        (hdim ▸ euclideanHausdorffMeasure_polyhedronRidgeLocus_eq_zero hν hdist c),
      by rw [sdiff_eq_empty.2 hsub1, measure_empty]⟩
    obtain ⟨σ, hσK, hxσ⟩ := mem_iUnion₂.1 (M.frontier_cell_eq K ▸ hcell ▸ hx.1.1)
    have hne : fIdx σ hσK ≠ i := fun heq ↦
      hx.2 (mem_biUnion (Finset.mem_filter.2 ⟨hσK, heq ▸ (hfIdx σ hσK).1⟩) hxσ)
    exact mem_polyhedronRidgeLocus_iff.2
      ⟨fIdx σ hσK, i, hne.symm, ⟨hx.1.1, ((hfIdx σ hσK).2 hxσ).2⟩, hx.1.2⟩
  have hsum_i (i : ι) : ∫ y in polyhedronFacet ν c i, ⟪Φ y, ν i⟫ ∂μHE[d - 1] =
      ∑ σ ∈ F_of i, ∫ y in M.face σ, ⟪Φ y, M.outNormal K σ⟫ ∂μHE[d - 1] := by
    rw [setIntegral_congr_set (hfacet_ae i)]
    have hcont : Continuous fun y : EuclideanSpace ℝ (Fin d) ↦ ⟪Φ y, ν i⟫ :=
      hΦ.continuous.inner continuous_const
    have hint (σ : M.Face) : IntegrableOn (fun y ↦ ⟪Φ y, ν i⟫) (M.face σ) μHE[d - 1] :=
      let ⟨_, hC⟩ := (M.isCompact_face σ).exists_bound_of_continuousOn hcont.continuousOn
      Measure.integrableOn_of_bounded (M.euclideanHausdorffMeasure_face_lt_top σ).ne
        hcont.aestronglyMeasurable ((ae_restrict_mem (M.measurableSet_face σ)).mono hC)
    have hbi (s : Finset M.Face) : ∫ y in ⋃ σ ∈ s, M.face σ, ⟪Φ y, ν i⟫ ∂μHE[d - 1] =
        ∑ σ ∈ s, ∫ y in M.face σ, ⟪Φ y, ν i⟫ ∂μHE[d - 1] := by
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.set_biUnion_insert, Finset.sum_insert ha, setIntegral_union₀ _ _ (hint a)
          (integrableOn_finset_iUnion.2 fun σ _ ↦ hint σ), ih]
        · rw [AEDisjoint, inter_iUnion₂]
          exact (measure_biUnion_null_iff s.countable_toSet).2 fun σ hσ ↦
            M.face_pairwise_null fun h ↦ ha (h ▸ hσ)
        · exact (MeasurableSet.biUnion s.countable_toSet
            fun σ _ ↦ M.measurableSet_face σ).nullMeasurableSet
    rw [hbi]; exact Finset.sum_congr rfl fun σ hσ ↦ by rw [(Finset.mem_filter.1 hσ).2]
  simp_rw [hsum_i]; obtain ⟨σ₀, hσ₀⟩ := M.cellFaces_nonempty K
  rw [← Finset.sum_fiberwise_of_maps_to
    (g := fun σ ↦ if h : σ ∈ M.cellFaces K then fIdx σ h else fIdx σ₀ hσ₀)
    (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr (by
    ext σ; simp only [F_of, Finset.mem_filter]
    refine ⟨fun ⟨hσK, hνeq⟩ ↦ ⟨hσK, ?_⟩,
      fun ⟨hσK, hfi⟩ ↦ ⟨hσK, (dite_eq_left hσK ▸ hfi) ▸ (hfIdx σ hσK).1⟩⟩
    rw [dite_eq_left hσK]
    exact by_contra fun hne ↦ hdist hne ((hfIdx σ hσK).1.symm.trans hνeq)) fun _ _ ↦ rfl

/-- Scalar directional cellwise Gauss--Green theorem for `g ∈ C¹(ℝ^d; ℝ)` and `v ∈ ℝ^d`. -/
theorem setIntegral_cell_fderiv_apply (K : M.Cell) {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : ContDiff ℝ 1 g) (v : EuclideanSpace ℝ (Fin d)) :
    ∫ x in M.cell K, fderiv ℝ g x v =
      ∑ σ ∈ M.cellFaces K, ⟪v, M.outNormal K σ⟫ * ∫ y in M.face σ, g y ∂μHE[d - 1] := by
  let Φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun x ↦ g x • v
  have hdiv := M.setIntegral_cell_trace_fderiv K (Φ := Φ) (hg.smul contDiff_const)
  have hlhs (x) : LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
      (fderiv ℝ Φ x : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) =
      fderiv ℝ g x v := by
    let b := stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin d))
    rw [((hg.differentiable one_ne_zero x).hasFDerivAt.smul_const v).fderiv,
      LinearMap.trace_eq_sum_inner _ b]
    simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.smulRight_apply, inner_smul_right]
    conv_rhs => rw [← b.sum_repr' v, map_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]
  simp_rw [hlhs] at hdiv; rw [hdiv]
  exact Finset.sum_congr rfl fun σ _ ↦ by
    simp_rw [Φ, real_inner_smul_left, mul_comm _ ⟪v, M.outNormal K σ⟫, integral_const_mul]

end GeometryAndGaussGreen

section ShapeRegularAPI

variable {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))} {M : PolyhedralMesh d Ω}

/-- Shape-regularity parameter positivity `0 < ρ`. -/
theorem IsShapeRegular.pos {ρ : ℝ} {N_face : ℕ} (hreg : M.IsShapeRegular ρ N_face) : 0 < ρ :=
  hreg.1

/-- Uniform cell-face cardinality bound `(M.cellFaces K).card ≤ N_face`. -/
theorem IsShapeRegular.card_cellFaces_le {ρ : ℝ} {N_face : ℕ}
    (hreg : M.IsShapeRegular ρ N_face) (K : M.Cell) : (M.cellFaces K).card ≤ N_face :=
  hreg.2.1 K

/-- Any inscribed-ball shape-regularity parameter satisfies `ρ ≤ 1 / 2`. -/
theorem IsShapeRegular.le_half {ρ : ℝ} {N_face : ℕ} (hreg : M.IsShapeRegular ρ N_face) :
    ρ ≤ 1 / 2 := by
  obtain ⟨K⟩ := M.cellNonempty; obtain ⟨xK, -, hball⟩ := hreg.2.2 K
  by_contra hgt; have hKpos : 0 < M.cellDiam K := M.cellDiam_pos K
  let t : ℝ := ((1 / 2 + ρ) / 2) * M.cellDiam K
  have ht_pos : 0 < t := mul_pos (by linarith [not_le.1 hgt]) hKpos
  have ht_lt : t < ρ * M.cellDiam K := mul_lt_mul_of_pos_right (by linarith [not_le.1 hgt]) hKpos
  let u : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, M.dim_pos⟩ (1 : ℝ)
  have hu : ‖u‖ = 1 := by simp [u, PiLp.norm_single]
  have hxp : xK + t • u ∈ M.cell K := hball <| by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, hu, mul_one,
      Real.norm_of_nonneg ht_pos.le]; exact ht_lt
  have hxm : xK - t • u ∈ M.cell K := hball <| by
    rw [mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, hu, mul_one,
      Real.norm_of_nonneg ht_pos.le]; exact ht_lt
  have hdist := Metric.dist_le_diam_of_mem (M.cell_isBounded K) hxp hxm
  rw [dist_eq_norm, show (xK + t • u) - (xK - t • u) = (2 * t) • u by module,
    norm_smul, hu, mul_one, Real.norm_of_nonneg (by positivity)] at hdist
  have h2t : 2 * t = (1 / 2 + ρ) * M.cellDiam K := by dsimp [t]; ring
  nlinarith [M.cellDiam_def K]

/-- Facet cone-height bound `ρ * M.cellDiam K ≤ ⟪y - xK, M.outNormal K σ⟫` under
`ball xK (ρ * M.cellDiam K) ⊆ M.cell K`. -/
theorem IsShapeRegular.cone_height_ge {ρ : ℝ} {N_face : ℕ} (hreg : M.IsShapeRegular ρ N_face)
    {K : M.Cell} {xK : EuclideanSpace ℝ (Fin d)}
    (hball : Metric.ball xK (ρ * M.cellDiam K) ⊆ M.cell K) {σ : M.Face}
    (hσ : σ ∈ M.cellFaces K) {y : EuclideanSpace ℝ (Fin d)} (hy : y ∈ M.face σ) :
    ρ * M.cellDiam K ≤ ⟪y - xK, M.outNormal K σ⟫ := by
  have hxK : xK ∈ M.cell K := hball (Metric.mem_ball_self (mul_pos hreg.pos (M.cellDiam_pos K)))
  let s : ℝ := ⟪y - xK, M.outNormal K σ⟫
  have hs_pos : 0 < s := M.outNormal_strict_outward K σ hσ xK hxK y hy
  by_contra hlt
  have hxs : xK + s • M.outNormal K σ ∈ M.cell K := hball <| by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, M.outNormal_norm K σ hσ, mul_one,
      Real.norm_of_nonneg hs_pos.le]; exact not_le.1 hlt
  have hout := M.outNormal_strict_outward K σ hσ (xK + s • M.outNormal K σ) hxs y hy
  rw [show y - (xK + s • M.outNormal K σ) = (y - xK) - s • M.outNormal K σ by abel,
    inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
    M.outNormal_norm K σ hσ] at hout
  change 0 < s - s * 1 ^ 2 at hout; linarith

/-- Under `(ρ, N_face)`-shape regularity, every cell `K` admits `xK ∈ M.cell K` satisfying the
inscribed-ball, diameter, and facet cone-height bounds simultaneously. -/
theorem IsShapeRegular.exists_ball_and_cone_height {ρ : ℝ} {N_face : ℕ}
    (hreg : M.IsShapeRegular ρ N_face) (K : M.Cell) :
    ∃ xK ∈ M.cell K, Metric.ball xK (ρ * M.cellDiam K) ⊆ M.cell K ∧
      (∀ z ∈ closure (M.cell K), ‖z - xK‖ ≤ M.cellDiam K) ∧
      ∀ σ ∈ M.cellFaces K, ∀ y ∈ M.face σ, ρ * M.cellDiam K ≤ ⟪y - xK, M.outNormal K σ⟫ := by
  obtain ⟨xK, hxK, hball⟩ := hreg.2.2 K
  exact ⟨xK, hxK, hball,
    fun z hz ↦ dist_eq_norm z xK ▸ M.dist_le_cellDiam_of_mem_closure hz (subset_closure hxK),
    fun σ hσ y hy ↦ hreg.cone_height_ge hball hσ hy⟩

end ShapeRegularAPI

/-! ### 3. Interior Neighbor Involution, Face Jumps/Averages, and Broken Boundary Sums -/

section JumpsAndAverages

variable {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))} (M : PolyhedralMesh d Ω)

/-- Across an interior face `σ ∈ M.intFaces` of cell `K` (`σ ∈ M.cellFaces K`), returns the unique
distinct neighboring cell `L ≠ K` sharing `σ`; returns `K` itself otherwise. -/
def neighborCell (K : M.Cell) (σ : M.Face) : M.Cell := by
  classical
  exact if h : σ ∈ M.intFaces ∧ σ ∈ M.cellFaces K then
    (M.otherCell_of_mem_intFaces h.1 h.2).choose else K

private lemma neighborCell_of_not_int_or_not_mem {K : M.Cell} {σ : M.Face}
    (h : ¬(σ ∈ M.intFaces ∧ σ ∈ M.cellFaces K)) : M.neighborCell K σ = K := by
  classical simp [neighborCell, h]

/-- For an interior face `σ ∈ M.intFaces` of `K`, `M.neighborCell K σ ≠ K`. -/
theorem neighborCell_ne {K : M.Cell} {σ : M.Face} (hσ : σ ∈ M.intFaces)
    (hK : σ ∈ M.cellFaces K) : M.neighborCell K σ ≠ K := by
  classical
  rw [neighborCell, dite_eq_left ⟨hσ, hK⟩]; exact (M.otherCell_of_mem_intFaces hσ hK).choose_spec.1

/-- For an interior face `σ ∈ M.intFaces` of `K`, `σ ∈ M.cellFaces (M.neighborCell K σ)`. -/
theorem mem_cellFaces_neighborCell {K : M.Cell} {σ : M.Face} (hσ : σ ∈ M.intFaces)
    (hK : σ ∈ M.cellFaces K) : σ ∈ M.cellFaces (M.neighborCell K σ) := by
  classical
  rw [neighborCell, dite_eq_left ⟨hσ, hK⟩]; exact (M.otherCell_of_mem_intFaces hσ hK).choose_spec.2

/-- If `K` and `L` (`L ≠ K`) share `σ ∈ M.intFaces`, then `M.neighborCell K σ = L`. -/
theorem neighborCell_eq_of_two {K L : M.Cell} {σ : M.Face} (hLK : L ≠ K)
    (hK : σ ∈ M.cellFaces K) (hL : σ ∈ M.cellFaces L) (hσ : σ ∈ M.intFaces) :
    M.neighborCell K σ = L := by
  obtain ⟨_, _, -, hiff, -⟩ := M.intFaces_spec σ hσ
  have hne := M.neighborCell_ne hσ hK; have hmem := M.mem_cellFaces_neighborCell hσ hK
  rcases (hiff K).1 hK with rfl | rfl <;> rcases (hiff L).1 hL with rfl | rfl <;>
    rcases (hiff (M.neighborCell _ σ)).1 hmem with hN | hN <;>
    first | exact absurd rfl hLK | exact absurd hN hne | exact hN

/-- `neighborCell` is an involution on `M.Cell` for every face `σ`. -/
@[simp]
theorem neighborCell_involutive (K : M.Cell) (σ : M.Face) :
    M.neighborCell (M.neighborCell K σ) σ = K := by
  by_cases h : σ ∈ M.intFaces ∧ σ ∈ M.cellFaces K
  · exact M.neighborCell_eq_of_two (M.neighborCell_ne h.1 h.2).symm
      (M.mem_cellFaces_neighborCell h.1 h.2) h.2 h.1
  · rw [M.neighborCell_of_not_int_or_not_mem h, M.neighborCell_of_not_int_or_not_mem h]

/-- Across `σ ∈ M.intFaces` of `K`, `M.outNormal (M.neighborCell K σ) σ = -M.outNormal K σ`. -/
theorem outNormal_neighborCell {K : M.Cell} {σ : M.Face} (hσ : σ ∈ M.intFaces)
    (hK : σ ∈ M.cellFaces K) : M.outNormal (M.neighborCell K σ) σ = -M.outNormal K σ :=
  M.outNormal_int_neg (M.neighborCell_ne hσ hK).symm hK (M.mem_cellFaces_neighborCell hσ hK)

section TraceAlgebra

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Oriented cell-face jump $[\tau]_{K,\sigma}(x)$: equals
$\frac{1}{2}(\tau_K(x) - \tau_{K'}(x))$ on interior faces and $\tau_K(x)$ on boundary faces. -/
def faceJump (τ : M.Cell → EuclideanSpace ℝ (Fin d) → V)
    (K : M.Cell) (σ : M.Face) (x : EuclideanSpace ℝ (Fin d)) : V := by
  classical exact if σ ∈ M.intFaces then (2 : ℝ)⁻¹ • (τ K x - τ (M.neighborCell K σ) x) else τ K x

theorem faceJump_def (τ : M.Cell → EuclideanSpace ℝ (Fin d) → V)
    (K : M.Cell) (σ : M.Face) (x : EuclideanSpace ℝ (Fin d)) :
    M.faceJump τ K σ x = by
      classical
      exact if σ ∈ M.intFaces then (2 : ℝ)⁻¹ • (τ K x - τ (M.neighborCell K σ) x) else τ K x := rfl

/-- Oriented cell-face average $\{\tau\}_{K,\sigma}(x)$: equals
$\frac{1}{2}(\tau_K(x) + \tau_{K'}(x))$ on interior faces and $0$ on boundary faces. -/
def faceAvg (τ : M.Cell → EuclideanSpace ℝ (Fin d) → V)
    (K : M.Cell) (σ : M.Face) (x : EuclideanSpace ℝ (Fin d)) : V := by
  classical exact if σ ∈ M.intFaces then (2 : ℝ)⁻¹ • (τ K x + τ (M.neighborCell K σ) x) else 0

theorem faceAvg_def (τ : M.Cell → EuclideanSpace ℝ (Fin d) → V)
    (K : M.Cell) (σ : M.Face) (x : EuclideanSpace ℝ (Fin d)) :
    M.faceAvg τ K σ x = by
      classical
      exact if σ ∈ M.intFaces then (2 : ℝ)⁻¹ • (τ K x + τ (M.neighborCell K σ) x) else 0 := rfl

/-- On `σ ∈ M.intFaces`, `M.faceJump τ K σ x = (2 : ℝ)⁻¹ • (τ K x - τ (M.neighborCell K σ) x)`. -/
theorem faceJump_int (τ : M.Cell → EuclideanSpace ℝ (Fin d) → V) {K : M.Cell} {σ : M.Face}
    (hσ : σ ∈ M.intFaces) (x : EuclideanSpace ℝ (Fin d)) :
    M.faceJump τ K σ x = (2 : ℝ)⁻¹ • (τ K x - τ (M.neighborCell K σ) x) := by
  classical rw [faceJump_def, ite_eq_left hσ]

/-- Outside `M.intFaces`, `M.faceJump τ K σ x = τ K x`. -/
theorem faceJump_not_int (τ : M.Cell → EuclideanSpace ℝ (Fin d) → V) {K : M.Cell} {σ : M.Face}
    (hσ : σ ∉ M.intFaces) (x : EuclideanSpace ℝ (Fin d)) : M.faceJump τ K σ x = τ K x := by
  classical rw [faceJump_def, ite_eq_right hσ]

/-- On `σ ∈ M.bdryFaces`, `M.faceJump τ K σ x = τ K x`. -/
theorem faceJump_bdry (τ : M.Cell → EuclideanSpace ℝ (Fin d) → V) {K : M.Cell} {σ : M.Face}
    (hσ : σ ∈ M.bdryFaces) (x : EuclideanSpace ℝ (Fin d)) : M.faceJump τ K σ x = τ K x :=
  M.faceJump_not_int τ (M.not_mem_intFaces_of_mem_bdryFaces hσ) x

/-- On `σ ∈ M.intFaces`, `M.faceAvg τ K σ x = (2 : ℝ)⁻¹ • (τ K x + τ (M.neighborCell K σ) x)`. -/
theorem faceAvg_int (τ : M.Cell → EuclideanSpace ℝ (Fin d) → V) {K : M.Cell} {σ : M.Face}
    (hσ : σ ∈ M.intFaces) (x : EuclideanSpace ℝ (Fin d)) :
    M.faceAvg τ K σ x = (2 : ℝ)⁻¹ • (τ K x + τ (M.neighborCell K σ) x) := by
  classical rw [faceAvg_def, ite_eq_left hσ]

/-- Outside `M.intFaces`, `M.faceAvg τ K σ x = 0`. -/
theorem faceAvg_not_int (τ : M.Cell → EuclideanSpace ℝ (Fin d) → V) {K : M.Cell} {σ : M.Face}
    (hσ : σ ∉ M.intFaces) (x : EuclideanSpace ℝ (Fin d)) : M.faceAvg τ K σ x = 0 := by
  classical rw [faceAvg_def, ite_eq_right hσ]

/-- On `σ ∈ M.bdryFaces`, `M.faceAvg τ K σ x = 0`. -/
theorem faceAvg_bdry (τ : M.Cell → EuclideanSpace ℝ (Fin d) → V) {K : M.Cell} {σ : M.Face}
    (hσ : σ ∈ M.bdryFaces) (x : EuclideanSpace ℝ (Fin d)) : M.faceAvg τ K σ x = 0 :=
  M.faceAvg_not_int τ (M.not_mem_intFaces_of_mem_bdryFaces hσ) x

/-- Exact pointwise decomposition `[\tau]_{K,\sigma} + \{\tau\}_{K,\sigma} = \tau_K`. -/
@[simp]
theorem faceJump_add_faceAvg (τ : M.Cell → EuclideanSpace ℝ (Fin d) → V)
    (K : M.Cell) (σ : M.Face) (x : EuclideanSpace ℝ (Fin d)) :
    M.faceJump τ K σ x + M.faceAvg τ K σ x = τ K x := by
  by_cases hσ : σ ∈ M.intFaces
  · rw [M.faceJump_int τ hσ x, M.faceAvg_int τ hσ x, ← smul_add,
      show (τ K x - τ (M.neighborCell K σ) x) + (τ K x + τ (M.neighborCell K σ) x) =
        (2 : ℝ) • τ K x by rw [two_smul]; abel,
      smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
  · rw [M.faceJump_not_int τ hσ x, M.faceAvg_not_int τ hσ x, add_zero]

/-- Antisymmetry of `faceJump` across an interior face. -/
theorem faceJump_neighborCell (τ : M.Cell → EuclideanSpace ℝ (Fin d) → V) {K : M.Cell}
    {σ : M.Face} (hσ : σ ∈ M.intFaces) (x : EuclideanSpace ℝ (Fin d)) :
    M.faceJump τ (M.neighborCell K σ) σ x = -M.faceJump τ K σ x := by
  rw [M.faceJump_int τ hσ x, M.faceJump_int τ hσ x, M.neighborCell_involutive, ← smul_neg, neg_sub]

/-- Symmetry of `faceAvg` under `neighborCell` on every face. -/
@[simp]
theorem faceAvg_neighborCell (τ : M.Cell → EuclideanSpace ℝ (Fin d) → V)
    (K : M.Cell) (σ : M.Face) (x : EuclideanSpace ℝ (Fin d)) :
    M.faceAvg τ (M.neighborCell K σ) σ x = M.faceAvg τ K σ x := by
  by_cases hσ : σ ∈ M.intFaces
  · rw [M.faceAvg_int τ hσ x, M.faceAvg_int τ hσ x, M.neighborCell_involutive, add_comm]
  · rw [M.faceAvg_not_int τ hσ x, M.faceAvg_not_int τ hσ x]

theorem faceJump_add (τ₁ τ₂ : M.Cell → EuclideanSpace ℝ (Fin d) → V)
    (K : M.Cell) (σ : M.Face) (x : EuclideanSpace ℝ (Fin d)) :
    M.faceJump (τ₁ + τ₂) K σ x = M.faceJump τ₁ K σ x + M.faceJump τ₂ K σ x := by
  by_cases hσ : σ ∈ M.intFaces
  · simp only [M.faceJump_int _ hσ x, Pi.add_apply, ← smul_add]; congr 1; abel
  · simp [M.faceJump_not_int _ hσ x]

theorem faceJump_sub (τ₁ τ₂ : M.Cell → EuclideanSpace ℝ (Fin d) → V)
    (K : M.Cell) (σ : M.Face) (x : EuclideanSpace ℝ (Fin d)) :
    M.faceJump (τ₁ - τ₂) K σ x = M.faceJump τ₁ K σ x - M.faceJump τ₂ K σ x := by
  by_cases hσ : σ ∈ M.intFaces
  · simp only [M.faceJump_int _ hσ x, Pi.sub_apply, ← smul_sub]; congr 1; abel
  · simp [M.faceJump_not_int _ hσ x]

theorem faceJump_smul (c : ℝ) (τ : M.Cell → EuclideanSpace ℝ (Fin d) → V)
    (K : M.Cell) (σ : M.Face) (x : EuclideanSpace ℝ (Fin d)) :
    M.faceJump (c • τ) K σ x = c • M.faceJump τ K σ x := by
  by_cases hσ : σ ∈ M.intFaces
  · rw [M.faceJump_int _ hσ x, M.faceJump_int _ hσ x]; dsimp only [Pi.smul_apply]
    rw [← smul_sub, smul_comm]
  · simp [M.faceJump_not_int _ hσ x]

theorem faceAvg_add (τ₁ τ₂ : M.Cell → EuclideanSpace ℝ (Fin d) → V)
    (K : M.Cell) (σ : M.Face) (x : EuclideanSpace ℝ (Fin d)) :
    M.faceAvg (τ₁ + τ₂) K σ x = M.faceAvg τ₁ K σ x + M.faceAvg τ₂ K σ x := by
  by_cases hσ : σ ∈ M.intFaces
  · simp only [M.faceAvg_int _ hσ x, Pi.add_apply, ← smul_add]; congr 1; abel
  · simp [M.faceAvg_not_int _ hσ x]

theorem faceAvg_sub (τ₁ τ₂ : M.Cell → EuclideanSpace ℝ (Fin d) → V)
    (K : M.Cell) (σ : M.Face) (x : EuclideanSpace ℝ (Fin d)) :
    M.faceAvg (τ₁ - τ₂) K σ x = M.faceAvg τ₁ K σ x - M.faceAvg τ₂ K σ x := by
  by_cases hσ : σ ∈ M.intFaces
  · simp only [M.faceAvg_int _ hσ x, Pi.sub_apply, ← smul_sub]; congr 1; abel
  · simp [M.faceAvg_not_int _ hσ x]

theorem faceAvg_smul (c : ℝ) (τ : M.Cell → EuclideanSpace ℝ (Fin d) → V)
    (K : M.Cell) (σ : M.Face) (x : EuclideanSpace ℝ (Fin d)) :
    M.faceAvg (c • τ) K σ x = c • M.faceAvg τ K σ x := by
  by_cases hσ : σ ∈ M.intFaces
  · rw [M.faceAvg_int _ hσ x, M.faceAvg_int _ hσ x]; dsimp only [Pi.smul_apply]
    rw [← smul_add, smul_comm]
  · simp [M.faceAvg_not_int _ hσ x]

/-- Single-valued interior trace jump vanishing. -/
theorem faceJump_eq_zero_of_eq {τ : M.Cell → EuclideanSpace ℝ (Fin d) → V} {K : M.Cell}
    {σ : M.Face} {x : EuclideanSpace ℝ (Fin d)} (hσ : σ ∈ M.intFaces)
    (heq : τ K x = τ (M.neighborCell K σ) x) : M.faceJump τ K σ x = 0 := by
  rw [M.faceJump_int τ hσ x, heq, sub_self, smul_zero]

/-- Single-valued interior trace average identity. -/
theorem faceAvg_eq_self_of_eq {τ : M.Cell → EuclideanSpace ℝ (Fin d) → V} {K : M.Cell}
    {σ : M.Face} {x : EuclideanSpace ℝ (Fin d)} (hσ : σ ∈ M.intFaces)
    (heq : τ K x = τ (M.neighborCell K σ) x) : M.faceAvg τ K σ x = τ K x := by
  rw [M.faceAvg_int τ hσ x, ← heq, ← two_smul ℝ (τ K x), smul_smul,
    inv_mul_cancel₀ two_ne_zero, one_smul]

/-- Global jump vanishing when interior traces match and boundary traces vanish. -/
theorem faceJump_eq_zero_of_int_eq_and_bdry_zero {τ : M.Cell → EuclideanSpace ℝ (Fin d) → V}
    {K : M.Cell} {σ : M.Face} {x : EuclideanSpace ℝ (Fin d)}
    (hint : σ ∈ M.intFaces → τ K x = τ (M.neighborCell K σ) x)
    (hbdry : σ ∈ M.bdryFaces → τ K x = 0) : M.faceJump τ K σ x = 0 := by
  rcases M.mem_intFaces_or_bdryFaces σ with hσ | hσ
  · exact M.faceJump_eq_zero_of_eq hσ (hint hσ)
  · rw [M.faceJump_bdry τ hσ x, hbdry hσ]

end TraceAlgebra

/-- `MemLp` regularity on faces is preserved by `faceJump`. -/
theorem memLp_faceJump {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {τ : M.Cell → EuclideanSpace ℝ (Fin d) → E} {p : ℝ≥0∞}
    (hτ : ∀ K, ∀ σ ∈ M.cellFaces K, MemLp (τ K) p (μHE[d - 1].restrict (M.face σ)))
    {K : M.Cell} {σ : M.Face} (hK : σ ∈ M.cellFaces K) :
    MemLp (M.faceJump τ K σ) p (μHE[d - 1].restrict (M.face σ)) := by
  by_cases hσ : σ ∈ M.intFaces
  · rw [funext (M.faceJump_int τ hσ)]
    exact ((hτ K σ hK).sub (hτ _ σ (M.mem_cellFaces_neighborCell hσ hK))).const_smul (2 : ℝ)⁻¹
  · exact funext (M.faceJump_not_int τ hσ) ▸ hτ K σ hK

/-- `MemLp` regularity on faces is preserved by `faceAvg`. -/
theorem memLp_faceAvg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {τ : M.Cell → EuclideanSpace ℝ (Fin d) → E} {p : ℝ≥0∞}
    (hτ : ∀ K, ∀ σ ∈ M.cellFaces K, MemLp (τ K) p (μHE[d - 1].restrict (M.face σ)))
    {K : M.Cell} {σ : M.Face} (hK : σ ∈ M.cellFaces K) :
    MemLp (M.faceAvg τ K σ) p (μHE[d - 1].restrict (M.face σ)) := by
  by_cases hσ : σ ∈ M.intFaces
  · rw [funext (M.faceAvg_int τ hσ)]
    exact ((hτ K σ hK).add (hτ _ σ (M.mem_cellFaces_neighborCell hσ hK))).const_smul (2 : ℝ)⁻¹
  · rw [funext (M.faceAvg_not_int τ hσ)]; exact MemLp.zero

/-- Split a broken cell-boundary double sum into interior face pairs and boundary faces. -/
theorem sum_cellFaces_eq_sum_intFaces_add_bdryFaces {α : Type*} [AddCommMonoid α]
    (F : M.Cell → M.Face → α) :
    ∑ K : M.Cell, ∑ σ ∈ M.cellFaces K, F K σ =
      (∑ σ ∈ M.intFaces, ∑ K ∈ M.incidentCells σ, F K σ) +
        ∑ σ ∈ M.bdryFaces, ∑ K ∈ M.incidentCells σ, F K σ := by
  classical
  have hswap : ∑ K : M.Cell, ∑ σ ∈ M.cellFaces K, F K σ =
      ∑ σ : M.Face, ∑ K ∈ M.incidentCells σ, F K σ := by
    calc
      ∑ K : M.Cell, ∑ σ ∈ M.cellFaces K, F K σ
          = ∑ K : M.Cell, ∑ σ : M.Face, if σ ∈ M.cellFaces K then F K σ else 0 :=
            Finset.sum_congr rfl fun K _ ↦ by rw [← Finset.sum_filter, Finset.filter_univ_mem]
      _ = ∑ σ : M.Face, ∑ K : M.Cell, if σ ∈ M.cellFaces K then F K σ else 0 := Finset.sum_comm
      _ = ∑ σ : M.Face, ∑ K ∈ M.incidentCells σ, F K σ :=
            Finset.sum_congr rfl fun σ _ ↦ by
              rw [← Finset.sum_filter]
              exact Finset.sum_congr (by ext K; simp [mem_incidentCells_iff]) fun _ _ ↦ rfl
  rw [hswap, ← M.intFaces_union_bdryFaces, Finset.sum_union M.disjoint_int_bdry]

/-- Global antisymmetric pair-cancellation lemma on `(K, σ)` (`σ ∈ M.cellFaces K`). -/
theorem sum_cellFaces_eq_zero_of_antisymm {α : Type*} [AddCommGroup α] (F : M.Cell → M.Face → α)
    (hbdry : ∀ K, ∀ σ ∈ M.bdryFaces, σ ∈ M.cellFaces K → F K σ = 0)
    (hint : ∀ K, ∀ σ ∈ M.intFaces, σ ∈ M.cellFaces K → F (M.neighborCell K σ) σ = -F K σ) :
    ∑ K : M.Cell, ∑ σ ∈ M.cellFaces K, F K σ = 0 := by
  classical
  rw [M.sum_cellFaces_eq_sum_intFaces_add_bdryFaces]
  have h1 : ∑ σ ∈ M.intFaces, ∑ K ∈ M.incidentCells σ, F K σ = 0 := by
    refine Finset.sum_eq_zero fun σ hσ ↦ ?_
    let K := M.faceCell σ; have hK : σ ∈ M.cellFaces K := M.mem_cellFaces_faceCell σ
    have hKL : K ≠ M.neighborCell K σ := (M.neighborCell_ne hσ hK).symm
    rw [M.incidentCells_int hKL hK (M.mem_cellFaces_neighborCell hσ hK) hσ,
      Finset.sum_pair hKL, hint K σ hσ hK, add_neg_cancel]
  have h2 : ∑ σ ∈ M.bdryFaces, ∑ K ∈ M.incidentCells σ, F K σ = 0 :=
    Finset.sum_eq_zero fun σ hσ ↦ Finset.sum_eq_zero fun K hK ↦
      hbdry K σ hσ (M.mem_incidentCells_iff.1 hK)
  rw [h1, h2, add_zero]

/-- General bilinear vector-normal pairing cancellation across a conforming polyhedral mesh: if
`B a b n` is $\mathbb{R}$-linear in `b` and odd in `n` (`B a b (-n) = -B a b n`), then replacing
`v K y` by `M.faceJump v K σ y` against `M.faceAvg w K σ y` preserves the broken face sum. -/
theorem sum_cellFaces_setIntegral_faceAvg_eq_faceJump
    {U V : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup V] [Module ℝ V]
    (B : U → V → EuclideanSpace ℝ (Fin d) → ℝ)
    (hB_add : ∀ a b₁ b₂ n, B a (b₁ + b₂) n = B a b₁ n + B a b₂ n)
    (hB_smul : ∀ a (r : ℝ) b n, B a (r • b) n = r * B a b n)
    (hB_neg : ∀ a b n, B a b (-n) = -B a b n)
    (w : M.Cell → EuclideanSpace ℝ (Fin d) → U) (v : M.Cell → EuclideanSpace ℝ (Fin d) → V)
    (hint : ∀ K, ∀ σ ∈ M.cellFaces K,
      IntegrableOn (fun y ↦ B (M.faceAvg w K σ y) (v K y) (M.outNormal K σ))
        (M.face σ) μHE[d - 1]) :
    ∑ K : M.Cell, ∑ σ ∈ M.cellFaces K,
        ∫ y in M.face σ, B (M.faceAvg w K σ y) (v K y) (M.outNormal K σ) ∂μHE[d - 1] =
      ∑ K : M.Cell, ∑ σ ∈ M.cellFaces K,
        ∫ y in M.face σ,
          B (M.faceAvg w K σ y) (M.faceJump v K σ y) (M.outNormal K σ) ∂μHE[d - 1] := by
  have hB_zero (a : U) (n : EuclideanSpace ℝ (Fin d)) : B a 0 n = 0 := by
    simpa using hB_smul a 0 0 n
  have hB_sub (a : U) (b₁ b₂ : V) (n : EuclideanSpace ℝ (Fin d)) :
      B a (b₁ - b₂) n = B a b₁ n - B a b₂ n := by
    rw [sub_eq_add_neg, ← neg_one_smul ℝ b₂, hB_add, hB_smul]; ring
  have hint_jump (K : M.Cell) (σ : M.Face) (hK : σ ∈ M.cellFaces K) :
      IntegrableOn (fun y ↦ B (M.faceAvg w K σ y) (M.faceJump v K σ y) (M.outNormal K σ))
        (M.face σ) μHE[d - 1] := by
    by_cases hσ : σ ∈ M.intFaces
    · have hL : σ ∈ M.cellFaces (M.neighborCell K σ) := M.mem_cellFaces_neighborCell hσ hK
      have hfn : (fun y ↦ B (M.faceAvg w K σ y) (M.faceJump v K σ y) (M.outNormal K σ)) =
          fun y ↦ (2 : ℝ)⁻¹ * (B (M.faceAvg w K σ y) (v K y) (M.outNormal K σ) +
            B (M.faceAvg w (M.neighborCell K σ) σ y) (v (M.neighborCell K σ) y)
              (M.outNormal (M.neighborCell K σ) σ)) := by
        ext y; rw [M.faceJump_int v hσ y, hB_smul, hB_sub, M.faceAvg_neighborCell w K σ y,
          M.outNormal_neighborCell hσ hK, hB_neg]; ring
      rw [hfn]; exact ((hint K σ hK).add (hint (M.neighborCell K σ) σ hL)).const_mul (2 : ℝ)⁻¹
    · have hfn : (fun y ↦ B (M.faceAvg w K σ y) (M.faceJump v K σ y) (M.outNormal K σ)) =
          fun y ↦ B (M.faceAvg w K σ y) (v K y) (M.outNormal K σ) :=
        funext fun y ↦ by rw [M.faceJump_not_int v hσ y]
      exact hfn ▸ hint K σ hK
  rw [← sub_eq_zero, ← Finset.sum_sub_distrib]; simp_rw [← Finset.sum_sub_distrib]
  have hcongr : (∑ K : M.Cell, ∑ σ ∈ M.cellFaces K,
      ((∫ y in M.face σ, B (M.faceAvg w K σ y) (v K y) (M.outNormal K σ) ∂μHE[d - 1]) -
        ∫ y in M.face σ,
          B (M.faceAvg w K σ y) (M.faceJump v K σ y) (M.outNormal K σ) ∂μHE[d - 1])) =
      ∑ K : M.Cell, ∑ σ ∈ M.cellFaces K,
        ∫ y in M.face σ,
          B (M.faceAvg w K σ y) (M.faceAvg v K σ y) (M.outNormal K σ) ∂μHE[d - 1] :=
    Finset.sum_congr rfl fun K _ ↦ Finset.sum_congr rfl fun σ hK ↦ by
      rw [← integral_sub (hint K σ hK) (hint_jump K σ hK)]
      exact setIntegral_congr_fun (M.measurableSet_face σ) fun y _ ↦ by
        rw [← hB_sub, sub_eq_of_eq_add' (M.faceJump_add_faceAvg v K σ y).symm]
  rw [hcongr]
  refine M.sum_cellFaces_eq_zero_of_antisymm _ (fun K σ hσ _ ↦ ?_) (fun K σ hσ hK ↦ ?_)
  · simp_rw [M.faceAvg_bdry v hσ, hB_zero, integral_zero]
  · simp_rw [M.faceAvg_neighborCell, M.outNormal_neighborCell hσ hK, hB_neg, integral_neg]

private lemma integrableOn_inner_of_memLp_two {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {σ : M.Face} {f g : EuclideanSpace ℝ (Fin d) → E}
    (hf : MemLp f 2 (μHE[d - 1].restrict (M.face σ)))
    (hg : MemLp g 2 (μHE[d - 1].restrict (M.face σ))) :
    IntegrableOn (fun y ↦ ⟪f y, g y⟫) (M.face σ) μHE[d - 1] :=
  (L2.integrable_inner (𝕜 := ℝ) (hf.toLp f) (hg.toLp g)).congr
    ((hf.coeFn_toLp.and hg.coeFn_toLp).mono fun _ ⟨h1, h2⟩ ↦ by simp [h1, h2])

private lemma integrableOn_inner_outNormal_mul_of_memLp_two {σ : M.Face}
    (n : EuclideanSpace ℝ (Fin d)) {v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {q : EuclideanSpace ℝ (Fin d) → ℝ}
    (hv : MemLp v 2 (μHE[d - 1].restrict (M.face σ)))
    (hq : MemLp q 2 (μHE[d - 1].restrict (M.face σ))) :
    IntegrableOn (fun y ↦ ⟪v y, n⟫ * q y) (M.face σ) μHE[d - 1] := by
  have hvn : MemLp (fun y ↦ ⟪v y, n⟫) 2 (μHE[d - 1].restrict (M.face σ)) :=
    (funext fun y ↦ real_inner_comm (v y) n) ▸ (innerSL ℝ n).comp_memLp' hv
  simpa [RCLike.inner_apply, mul_comm] using M.integrableOn_inner_of_memLp_two hq hvn

/-- Broken normal-flux decomposition into jump and average contributions for square-integrable
face traces. -/
theorem sum_cellFaces_setIntegral_inner_outNormal_mul_eq_jump_add_avg
    (v : M.Cell → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (q : M.Cell → EuclideanSpace ℝ (Fin d) → ℝ)
    (hv : ∀ K, ∀ σ ∈ M.cellFaces K, MemLp (v K) 2 (μHE[d - 1].restrict (M.face σ)))
    (hq : ∀ K, ∀ σ ∈ M.cellFaces K, MemLp (q K) 2 (μHE[d - 1].restrict (M.face σ))) :
    ∑ K : M.Cell, ∑ σ ∈ M.cellFaces K,
        ∫ y in M.face σ, ⟪v K y, M.outNormal K σ⟫ * q K y ∂μHE[d - 1] =
      (∑ K : M.Cell, ∑ σ ∈ M.cellFaces K,
        ∫ y in M.face σ, ⟪v K y, M.outNormal K σ⟫ * M.faceJump q K σ y ∂μHE[d - 1]) +
      ∑ K : M.Cell, ∑ σ ∈ M.cellFaces K,
        ∫ y in M.face σ, ⟪v K y, M.outNormal K σ⟫ * M.faceAvg q K σ y ∂μHE[d - 1] := by
  rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun K _ ↦ ?_
  rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun σ hK ↦ ?_
  rw [← integral_add
    (M.integrableOn_inner_outNormal_mul_of_memLp_two (M.outNormal K σ) (hv K σ hK)
      (M.memLp_faceJump hq hK))
    (M.integrableOn_inner_outNormal_mul_of_memLp_two (M.outNormal K σ) (hv K σ hK)
      (M.memLp_faceAvg hq hK))]
  exact setIntegral_congr_fun (M.measurableSet_face σ) fun y _ ↦ by
    rw [← mul_add, M.faceJump_add_faceAvg]

/-- Scalar normal-flux average/jump cancellation law for square-integrable face traces. -/
theorem sum_cellFaces_setIntegral_inner_outNormal_mul_faceAvg [DecidableEq M.Face]
    (v : M.Cell → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (q : M.Cell → EuclideanSpace ℝ (Fin d) → ℝ)
    (hv : ∀ K, ∀ σ ∈ M.cellFaces K, MemLp (v K) 2 (μHE[d - 1].restrict (M.face σ)))
    (hq : ∀ K, ∀ σ ∈ M.cellFaces K, MemLp (q K) 2 (μHE[d - 1].restrict (M.face σ))) :
    ∑ K : M.Cell, ∑ σ ∈ M.cellFaces K,
        ∫ y in M.face σ, ⟪v K y, M.outNormal K σ⟫ * M.faceAvg q K σ y ∂μHE[d - 1] =
      ∑ K : M.Cell, ∑ σ ∈ M.cellFaces K ∩ M.intFaces,
        ∫ y in M.face σ,
          ⟪M.faceJump v K σ y, M.outNormal K σ⟫ * M.faceAvg q K σ y ∂μHE[d - 1] := by
  rw [M.sum_cellFaces_setIntegral_faceAvg_eq_faceJump
    (B := fun (a : ℝ) (b : EuclideanSpace ℝ (Fin d)) n ↦ ⟪b, n⟫ * a)
    (fun a b₁ b₂ n ↦ by rw [inner_add_left, add_mul])
    (fun a r b n ↦ by rw [real_inner_smul_left, mul_assoc])
    (fun a b n ↦ by rw [inner_neg_right, neg_mul]) q v
    fun K σ hK ↦ M.integrableOn_inner_outNormal_mul_of_memLp_two (M.outNormal K σ)
      (hv K σ hK) (M.memLp_faceAvg hq hK)]
  refine Finset.sum_congr rfl fun K _ ↦ (Finset.sum_subset Finset.inter_subset_left
    fun σ hK hnot ↦ ?_).symm
  have hσ : σ ∉ M.intFaces := fun hi ↦ hnot (Finset.mem_inter.2 ⟨hK, hi⟩)
  simp_rw [M.faceAvg_not_int q hσ, mul_zero, integral_zero]

end JumpsAndAverages

/-- Three-dimensional tangential cross-product average/jump cancellation law ($d = 3$) for
square-integrable vector face traces. -/
theorem sum_cellFaces_setIntegral_inner_faceAvg_cross_outNormal
    {Ω₃ : Set (EuclideanSpace ℝ (Fin 3))} (M₃ : PolyhedralMesh 3 Ω₃)
    (w v : M₃.Cell → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (hw : ∀ K, ∀ σ ∈ M₃.cellFaces K, MemLp (w K) 2 (μHE[2].restrict (M₃.face σ)))
    (hv : ∀ K, ∀ σ ∈ M₃.cellFaces K, MemLp (v K) 2 (μHE[2].restrict (M₃.face σ))) :
    ∑ K : M₃.Cell, ∑ σ ∈ M₃.cellFaces K,
        ∫ y in M₃.face σ,
          ⟪M₃.faceAvg w K σ y,
            WithLp.toLp 2 (crossProduct (v K y).ofLp (M₃.outNormal K σ).ofLp)⟫ ∂μHE[2] =
      ∑ K : M₃.Cell, ∑ σ ∈ M₃.cellFaces K,
        ∫ y in M₃.face σ,
          ⟪M₃.faceAvg w K σ y,
            WithLp.toLp 2
              (crossProduct (M₃.faceJump v K σ y).ofLp (M₃.outNormal K σ).ofLp)⟫ ∂μHE[2] := by
  let B : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ :=
    fun a b n ↦ ⟪a, WithLp.toLp 2 (crossProduct b.ofLp n.ofLp)⟫
  refine M₃.sum_cellFaces_setIntegral_faceAvg_eq_faceJump B
    (fun a b₁ b₂ n ↦ by
      dsimp only [B]; rw [WithLp.ofLp_add, crossProduct.map_add, LinearMap.add_apply,
        WithLp.toLp_add, inner_add_right])
    (fun a r b n ↦ by
      dsimp only [B]; rw [WithLp.ofLp_smul, crossProduct.map_smul, LinearMap.smul_apply,
        WithLp.toLp_smul, real_inner_smul_right])
    (fun a b n ↦ by
      dsimp only [B]; rw [WithLp.ofLp_neg, map_neg (crossProduct b.ofLp), WithLp.toLp_neg,
        inner_neg_right]) w v fun K σ hK ↦ ?_
  let Lcross : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun b ↦ WithLp.toLp 2 (crossProduct b.ofLp (M₃.outNormal K σ).ofLp)
        map_add' := fun b₁ b₂ ↦ by
          rw [WithLp.ofLp_add, crossProduct.map_add, LinearMap.add_apply, WithLp.toLp_add]
        map_smul' := fun r b ↦ by
          rw [WithLp.ofLp_smul, crossProduct.map_smul, LinearMap.smul_apply, WithLp.toLp_smul]
          rfl }
  exact M₃.integrableOn_inner_of_memLp_two (M₃.memLp_faceAvg hw hK)
    (Lcross.comp_memLp' (hv K σ hK))

end PolyhedralMesh

end NumericalAnalysis.PolyhedralFEM

/-! ### 4. Forgetful Coercion from `TPFA.AdmissibleMesh` and Uniform $d$-D Cubic Mesh Witness -/

namespace PaperLib.NumericalAnalysis.TPFA

/-- Forgetful coercion from an admissible TPFA mesh across `hΩ : Ω = Ω'` when
`ΓD ∪ closure ΓN = frontier Ω'`, keeping all cell/face data definitionally unchanged. -/
def AdmissibleMesh.toPolyhedralMeshOfEq {d : ℕ} {Ω Ω' ΓD ΓN : Set (EuclideanSpace ℝ (Fin d))}
    (M : AdmissibleMesh d Ω ΓD ΓN) (hΩ : Ω = Ω') (hbdry : ΓD ∪ closure ΓN = frontier Ω') :
    NumericalAnalysis.PolyhedralFEM.PolyhedralMesh d Ω' where
  Cell := M.Cell; Face := M.Face
  cellFintype := M.cellFintype; faceFintype := M.faceFintype
  cellNonempty := M.cellNonempty; dim_pos := M.dim_pos
  cell := M.cell; cell_nonempty := M.cell_nonempty
  cell_isBounded := M.cell_isBounded; cell_polyhedral := M.cell_polyhedral
  cell_subset K := hΩ ▸ M.cell_subset K; cell_pairwise_disjoint := M.cell_pairwise_disjoint
  iUnion_closure_cell := hΩ ▸ M.iUnion_closure_cell
  face := M.face; faceNormal := M.faceNormal; faceOffset := M.faceOffset
  faceNormal_norm := M.faceNormal_norm; face_subset_hyperplane := M.face_subset_hyperplane
  face_isClosed := M.face_isClosed; face_isBounded := M.face_isBounded
  face_convex := M.face_convex; face_hausdorff_pos := M.face_hausdorff_pos
  face_pairwise_null := M.face_pairwise_null
  cellFaces := M.cellFaces; frontier_cell_eq := M.frontier_cell_eq
  iUnion_cellFaces := M.iUnion_cellFaces; outNormal := M.outNormal
  outNormal_norm := M.outNormal_norm; outNormal_parallel := M.outNormal_parallel
  outNormal_strict_outward := M.outNormal_strict_outward
  intFaces := M.intFaces; bdryFaces := by classical exact M.dirFaces ∪ M.neuFaces
  disjoint_int_bdry := by
    classical exact Finset.disjoint_union_right.2 ⟨M.disjoint_int_dir, M.disjoint_int_neu⟩
  faces_partition := by classical rw [Finset.coe_union, ← Set.union_assoc, M.faces_partition]
  intFaces_spec := M.intFaces_spec
  inter_closure_cells_eq_or_null := M.inter_closure_cells_eq_or_null
  bdryFaces_spec σ hσ := by
    classical
    rcases Finset.mem_union.1 hσ with hd | hn
    · exact ⟨(M.dirFaces_spec σ hd).1, hΩ ▸ (M.dirFaces_spec σ hd).2.1⟩
    · exact ⟨(M.neuFaces_spec σ hn).1, hΩ ▸ (M.neuFaces_spec σ hn).2.1⟩
  iUnion_bdryFaces := by
    classical rw [Finset.set_biUnion_union, M.iUnion_dirFaces, M.iUnion_neuFaces, hbdry]

/-- Forgetful coercion from an admissible TPFA mesh on `(Ω, ΓD, ΓN)` with
`ΓD ∪ closure ΓN = frontier Ω` to a conforming `PolyhedralMesh d Ω` by merging `dirFaces` and
`neuFaces` into `bdryFaces`. -/
def AdmissibleMesh.toConformingPolyhedralMesh
    {d : ℕ} {Ω ΓD ΓN : Set (EuclideanSpace ℝ (Fin d))}
    (M : AdmissibleMesh d Ω ΓD ΓN) (hbdry : ΓD ∪ closure ΓN = frontier Ω) :
    NumericalAnalysis.PolyhedralFEM.PolyhedralMesh d Ω :=
  M.toPolyhedralMeshOfEq rfl hbdry

/-- On any `CartesianGrid`, `G.dirBoundary ∪ closure G.neuBoundary = frontier G.domain`. -/
theorem CartesianGrid.dirBoundary_union_closure_neuBoundary {d : ℕ} (G : CartesianGrid d) :
    G.dirBoundary ∪ closure G.neuBoundary = frontier G.domain := by
  let M := G.toAdmissibleMesh
  refine subset_antisymm (union_subset ?_ ?_) fun x hx ↦ ?_
  · rw [← M.iUnion_dirFaces]; exact iUnion₂_subset fun σ hσ ↦ (M.dirFaces_spec σ hσ).2.1
  · rw [← M.iUnion_neuFaces]; exact iUnion₂_subset fun σ hσ ↦ (M.neuFaces_spec σ hσ).2.1
  · have hopen : IsOpen G.domain := by
      rw [show G.domain = ⋂ k : Fin d, (EuclideanSpace.proj k) ⁻¹' Ioo 0 (G.length k) by
        ext y; change (∀ k, y k ∈ Ioo 0 (G.length k)) ↔ _; simp]
      exact isOpen_iInter_of_finite fun k ↦ isOpen_Ioo.preimage (EuclideanSpace.proj k).continuous
    have hclosed : IsClosed G.closedDomain := by
      rw [show G.closedDomain = ⋂ k : Fin d, (EuclideanSpace.proj k) ⁻¹' Icc 0 (G.length k) by
        ext y; change (∀ k, y k ∈ Icc 0 (G.length k)) ↔ _; simp]
      exact isClosed_iInter fun k ↦ isClosed_Icc.preimage (EuclideanSpace.proj k).continuous
    have hdom_sub : closure G.domain ⊆ G.closedDomain :=
      closure_minimal (fun y hy k ↦ ⟨(hy k).1.le, (hy k).2.le⟩) hclosed
    have hxcc : x ∈ G.closedDomain := hdom_sub (frontier_subset_closure hx)
    rw [frontier, hopen.interior_eq] at hx
    have hnot : ¬ ∀ k : Fin d, x k ∈ Ioo 0 (G.length k) := hx.2
    obtain ⟨k, hxk⟩ := not_forall.1 hnot
    obtain ⟨s, hxs⟩ : ∃ s : Bool, x ∈ G.sideSet k s := by
      rcases (hxcc k).1.eq_or_lt with h0 | h0
      · exact ⟨false, hxcc, h0.symm⟩
      · exact (hxcc k).2.eq_or_lt.elim (⟨true, hxcc, ·⟩) (fun hL ↦ absurd ⟨h0, hL⟩ hxk)
    cases hb : G.isDirichlet k s
    · right; exact subset_closure (mem_iUnion.2 ⟨k, mem_iUnion.2 ⟨s, mem_iUnion.2 ⟨hb, hxs⟩⟩⟩)
    · left; exact mem_iUnion.2 ⟨k, mem_iUnion.2 ⟨s, mem_iUnion.2 ⟨hb, hxs⟩⟩⟩

end PaperLib.NumericalAnalysis.TPFA

namespace NumericalAnalysis.PolyhedralFEM

/-- Uniform $N \times \dots \times N$ Cartesian grid on $(0, 1)^d$ with step width $1 / N$. -/
def uniformCubeGrid (d : ℕ) (hd : 0 < d) (N : ℕ) (hN : 0 < N) :
    PaperLib.NumericalAnalysis.TPFA.CartesianGrid d where
  dim_pos := hd; nCells _ := N; nCells_pos _ := hN
  width _ _ := 1 / (N : ℝ); width_pos _ _ := (by positivity); isDirichlet _ _ := true

private lemma uniformCubeGrid_node {d : ℕ} (hd : 0 < d) {N : ℕ} (hN : 0 < N)
    (k : Fin d) (j : Fin ((uniformCubeGrid d hd N hN).nCells k + 1)) :
    (uniformCubeGrid d hd N hN).node k j = (j.1 : ℝ) / (N : ℝ) := by
  induction j using Fin.induction with
  | zero => simp
  | succ i ih =>
    rw [(uniformCubeGrid d hd N hN).node_succ k i, ih]
    change (i.1 : ℝ) / (N : ℝ) + 1 / (N : ℝ) = ((i.1 + 1 : ℕ) : ℝ) / (N : ℝ); push_cast; ring

/-- The ambient domain of `uniformCubeGrid` is the open unit hypercube $(0, 1)^d$. -/
theorem uniformCubeGrid_domain (d : ℕ) (hd : 0 < d) (N : ℕ) (hN : 0 < N) :
    (uniformCubeGrid d hd N hN).domain =
      {x : EuclideanSpace ℝ (Fin d) | ∀ k, x k ∈ Set.Ioo 0 1} := by
  have hlen (k : Fin d) : (uniformCubeGrid d hd N hN).length k = 1 :=
    (uniformCubeGrid_node hd hN k (Fin.last _)).trans (div_self (Nat.cast_ne_zero.2 hN.ne'))
  ext x; change (∀ k, x k ∈ Set.Ioo 0 ((uniformCubeGrid d hd N hN).length k)) ↔ _; simp [hlen]

/-- Conforming polyhedral mesh on the open unit hypercube $(0, 1)^d$ formed by the uniform
$N \times \dots \times N$ partition into open subcubes of edge length $1 / N$. -/
def uniformCubeMesh (d : ℕ) (hd : 0 < d) (N : ℕ) (hN : 0 < N) :
    PolyhedralMesh d {x : EuclideanSpace ℝ (Fin d) | ∀ k, x k ∈ Set.Ioo 0 1} :=
  (uniformCubeGrid d hd N hN).toAdmissibleMesh.toPolyhedralMeshOfEq
    (uniformCubeGrid_domain d hd N hN)
    ((uniformCubeGrid_domain d hd N hN) ▸
      (uniformCubeGrid d hd N hN).dirBoundary_union_closure_neuBoundary)

/-- Every subcube cell of `uniformCubeMesh d hd N hN` has Euclidean diameter $\sqrt{d} / N$. -/
theorem uniformCubeMesh_cellDiam {d : ℕ} (hd : 0 < d) {N : ℕ} (hN : 0 < N)
    (K : (uniformCubeMesh d hd N hN).Cell) :
    (uniformCubeMesh d hd N hN).cellDiam K = Real.sqrt d / (N : ℝ) := by
  let G := uniformCubeGrid d hd N hN
  have hinv_pos : 0 < 1 / (N : ℝ) := div_pos one_pos (Nat.cast_pos.2 hN)
  have hdpos : (0 : ℝ) < d := Nat.cast_pos.2 hd
  have hwidth (k : Fin d) : G.node k (K k).succ - G.node k (K k).castSucc = 1 / (N : ℝ) := by
    rw [G.node_succ]; simp [G, uniformCubeGrid]
  refine le_antisymm ?_ ?_
  · rw [PolyhedralMesh.cellDiam_def]
    refine Metric.diam_le_of_forall_dist_le (by positivity) fun x hx y hy ↦ ?_
    rw [dist_eq_norm, EuclideanSpace.norm_eq]
    have hsq : ∑ k : Fin d, ‖(x - y) k‖ ^ 2 ≤ (d : ℝ) * (1 / (N : ℝ)) ^ 2 := by
      calc
        ∑ k : Fin d, ‖(x - y) k‖ ^ 2 ≤ ∑ _k : Fin d, (1 / (N : ℝ)) ^ 2 :=
            Finset.sum_le_sum fun k _ ↦ by
              obtain ⟨hx1, hx2⟩ := hx k; obtain ⟨hy1, hy2⟩ := hy k; have hwk := hwidth k
              dsimp only [G] at hwk; rw [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
              exact sq_le_sq.2 (by
                rw [abs_of_pos hinv_pos]; exact abs_le.2 ⟨by linarith, by linarith⟩)
        _ = (d : ℝ) * (1 / (N : ℝ)) ^ 2 := by simp
    calc
      Real.sqrt (∑ k : Fin d, ‖(x - y) k‖ ^ 2)
          ≤ Real.sqrt ((d : ℝ) * (1 / (N : ℝ)) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = Real.sqrt d * (1 / (N : ℝ)) := by rw [Real.sqrt_mul hdpos.le, Real.sqrt_sq hinv_pos.le]
      _ = Real.sqrt d / (N : ℝ) := by ring
  · have hcl : G.closedCellSet K ⊆ closure ((uniformCubeMesh d hd N hN).cell K) := by
      have ho : (uniformCubeMesh d hd N hN).cell K = (EuclideanSpace.equiv (Fin d) ℝ).toHomeomorph
          ⁻¹' Set.univ.pi (fun k ↦ Ioo (G.node k (K k).castSucc) (G.node k (K k).succ)) := by
        ext x; change (∀ k, x k ∈ Ioo (G.node k (K k).castSucc) (G.node k (K k).succ)) ↔ _; simp
      rw [ho, ← Homeomorph.preimage_closure, closure_pi_set]; intro x hx k _; dsimp only
      rw [closure_Ioo (G.node_castSucc_lt_succ k (K k)).ne]; exact hx k
    let p₀ : EuclideanSpace ℝ (Fin d) :=
      (EuclideanSpace.equiv (Fin d) ℝ).symm fun k ↦ G.node k (K k).castSucc
    let p₁ : EuclideanSpace ℝ (Fin d) :=
      (EuclideanSpace.equiv (Fin d) ℝ).symm fun k ↦ G.node k (K k).succ
    have hp₀ := hcl (a := p₀) fun k ↦ ⟨le_rfl, (G.node_castSucc_lt_succ k (K k)).le⟩
    have hp₁ := hcl (a := p₁) fun k ↦ ⟨(G.node_castSucc_lt_succ k (K k)).le, le_rfl⟩
    have hdist : dist p₁ p₀ = Real.sqrt d / (N : ℝ) := by
      rw [dist_eq_norm, EuclideanSpace.norm_eq]
      have hterm (k : Fin d) : ‖(p₁ - p₀) k‖ ^ 2 = (1 / (N : ℝ)) ^ 2 := by
        change ‖G.node k (K k).succ - G.node k (K k).castSucc‖ ^ 2 = (1 / (N : ℝ)) ^ 2
        rw [hwidth k, Real.norm_of_nonneg hinv_pos.le]
      simp_rw [hterm]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [Real.sqrt_mul hdpos.le, Real.sqrt_sq hinv_pos.le]; ring
    exact hdist ▸ (uniformCubeMesh d hd N hN).dist_le_cellDiam_of_mem_closure hp₁ hp₀

/-- The global mesh size of `uniformCubeMesh d hd N hN` equals $\sqrt{d} / N$. -/
theorem uniformCubeMesh_meshSize (d : ℕ) (hd : 0 < d) (N : ℕ) (hN : 0 < N) :
    (uniformCubeMesh d hd N hN).meshSize = Real.sqrt d / (N : ℝ) := by
  simp [PolyhedralMesh.meshSize, uniformCubeMesh_cellDiam hd hN]

/-- The uniform $d$-dimensional cubic mesh `uniformCubeMesh d hd N hN` is
$\bigl(1 / (2\sqrt{d}), 2d\bigr)$-shape-regular for every $N \ge 1$. -/
theorem uniformCubeMesh_isShapeRegular (d : ℕ) (hd : 0 < d) (N : ℕ) (hN : 0 < N) :
    (uniformCubeMesh d hd N hN).IsShapeRegular (1 / (2 * Real.sqrt d)) (2 * d) := by
  set G := uniformCubeGrid d hd N hN
  have hsqrt_pos : 0 < Real.sqrt d := Real.sqrt_pos.2 (Nat.cast_pos.2 hd)
  refine ⟨by positivity, fun K ↦ ?_, fun K ↦ ?_⟩
  · change (G.cellFacesFinset K).card ≤ 2 * d
    exact Finset.card_image_le.trans (by simp [mul_comm])
  · refine ⟨G.cellCenter K, G.toAdmissibleMesh.center_mem K, ?_⟩
    rw [uniformCubeMesh_cellDiam hd hN,
      show 1 / (2 * Real.sqrt d) * (Real.sqrt d / (N : ℝ)) = 1 / (2 * (N : ℝ)) by
        have := hsqrt_pos.ne'; field_simp]
    intro z hz k
    change z k ∈ Ioo (G.node k (K k).castSucc) (G.node k (K k).succ)
    rw [Metric.mem_ball, dist_eq_norm] at hz
    have hcoord : |z k - G.cellCenter K k| < 1 / (2 * (N : ℝ)) := by
      have hle := PiLp.norm_apply_le (z - G.cellCenter K) k
      rw [PiLp.sub_apply, Real.norm_eq_abs] at hle; exact hle.trans_lt hz
    have hwk : G.node k (K k).succ = G.node k (K k).castSucc + 1 / (N : ℝ) := by
      rw [G.node_succ]; simp [G, uniformCubeGrid]
    have hck : G.cellCenter K k = G.node k (K k).castSucc + 1 / (2 * (N : ℝ)) := by
      change (G.node k (K k).castSucc + G.node k (K k).succ) / 2 =
        G.node k (K k).castSucc + 1 / (2 * (N : ℝ))
      rw [hwk]; ring
    have htwo : 1 / (2 * (N : ℝ)) + 1 / (2 * (N : ℝ)) = 1 / (N : ℝ) := by ring
    obtain ⟨hlo, hhi⟩ := abs_lt.1 hcoord
    exact ⟨by linarith, by linarith⟩

end NumericalAnalysis.PolyhedralFEM
