/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.ConvexPolyhedronSobolev.FacetGaussGreen

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Geometry.Euclidean.Volume.Measure
import TauCeti.MeasureTheory.Measure.Lebesgue.OrthogonalSlices

/-!
# Admissible TPFA Polyhedral Finite-Volume Mesh

Formalizes $d$-dimensional admissible two-point flux approximation (TPFA) polyhedral finite-volume
meshes (`AdmissibleMesh`) on $\Omega \subseteq \mathbb{R}^d$ ($d \ge 1$) with mixed
Dirichlet/Neumann boundary partition $(\Gamma^{\mathrm{D}}, \Gamma^{\mathrm{N}})$: control volumes,
faces, outward normals, distances, transmissivities, mesh size/regularity, mirror values, and
half-diamonds/diamonds with exact $d$-dimensional volumes. (Cellwise Gauss--Green, subdomain
adaptation, and discrete summation by parts live in `MeshCalculus.lean`; the non-uniform Cartesian
grid realization and mixed-boundary witness live in `CartesianGrid.lean`.)

## Main declarations

* `PaperLib.NumericalAnalysis.TPFA.AdmissibleMesh`, `AdmissibleMesh.cellMeasure`,
  `AdmissibleMesh.faceMeasure`, `AdmissibleMesh.distCellFace`, `AdmissibleMesh.distFace`,
  `AdmissibleMesh.transmissivity`, `AdmissibleMesh.meshSize`, `AdmissibleMesh.regularity`,
  `AdmissibleMesh.mirror`, `AdmissibleMesh.mirrorCenter`, `AdmissibleMesh.halfDiamond`,
  `AdmissibleMesh.diamond`
* `PaperLib.NumericalAnalysis.TPFA.AdmissibleMesh.outNormal_int_neg`,
  `AdmissibleMesh.distFace_int_eq_add`, `AdmissibleMesh.distFace_int_eq_dist`,
  `AdmissibleMesh.distFace_le_two_mul_meshSize`, `AdmissibleMesh.regularity_pos`,
  `AdmissibleMesh.regularity_le_one`
* `PaperLib.NumericalAnalysis.TPFA.AdmissibleMesh.volume_real_halfDiamond`,
  `AdmissibleMesh.volume_real_diamond`, `AdmissibleMesh.diamond_eq_convexHull_of_inter_nonempty`,
  `AdmissibleMesh.sum_volume_real_halfDiamond_eq_cellMeasure`,
  `AdmissibleMesh.sum_volume_real_diamond_eq_volume_real`
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Metric Module Set TauCeti TopologicalSpace
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace PaperLib.NumericalAnalysis.TPFA

/-! ### 1. Admissible TPFA Polyhedral Finite-Volume Mesh -/

/-- An admissible $d$-dimensional TPFA polyhedral finite-volume mesh on
$\Omega \subseteq \mathbb{R}^d$ ($d \ge 1$) with boundary partition
$\partial\Omega = \Gamma^{\mathrm{D}} \cup \overline{\Gamma^{\mathrm{N}}}$. -/
structure AdmissibleMesh (d : ℕ) (Ω ΓD ΓN : Set (EuclideanSpace ℝ (Fin d))) where
  /-- Finite index type of mesh control volumes (cells). -/
  Cell : Type*
  /-- Finite index type of mesh faces. -/
  Face : Type*
  /-- Fintype instance on cells. -/
  cellFintype : Fintype Cell
  /-- Fintype instance on faces. -/
  faceFintype : Fintype Face
  /-- Nonemptiness of the cell index type. -/
  cellNonempty : Nonempty Cell
  /-- Positive ambient spatial dimension `d ≥ 1`. -/
  dim_pos : 0 < d
  /-- Open polyhedral control volume `K ⊆ Ω`. -/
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
  /-- Finite set of internal faces. -/
  intFaces : Finset Face
  /-- Finite set of Dirichlet boundary faces. -/
  dirFaces : Finset Face
  /-- Finite set of Neumann boundary faces. -/
  neuFaces : Finset Face
  /-- Internal and Dirichlet faces are disjoint. -/
  disjoint_int_dir : Disjoint intFaces dirFaces
  /-- Internal and Neumann faces are disjoint. -/
  disjoint_int_neu : Disjoint intFaces neuFaces
  /-- Dirichlet and Neumann faces are disjoint. -/
  disjoint_dir_neu : Disjoint dirFaces neuFaces
  /-- Internal, Dirichlet, and Neumann faces partition all faces. -/
  faces_partition : (intFaces : Set Face) ∪ dirFaces ∪ neuFaces = univ
  /-- Each internal face separates two distinct cells along
  `closure (cell K) ∩ closure (cell L)`. -/
  intFaces_spec : ∀ σ ∈ intFaces, ∃ K L : Cell, K ≠ L ∧
    (∀ M : Cell, σ ∈ cellFaces M ↔ M = K ∨ M = L) ∧
      closure (cell K) ∩ closure (cell L) = face σ
  /-- Two distinct closed cells meet either in an internal face or in a `μHE[d - 1]`-null set. -/
  inter_closure_cells_eq_or_null : ∀ K L : Cell, K ≠ L →
    (∃ σ ∈ intFaces, closure (cell K) ∩ closure (cell L) = face σ) ∨
    μHE[d - 1] (closure (cell K) ∩ closure (cell L)) = 0
  /-- Each Dirichlet face belongs to a unique cell and lies in `frontier Ω ∩ ΓD`. -/
  dirFaces_spec : ∀ σ ∈ dirFaces,
    (∃! K : Cell, σ ∈ cellFaces K) ∧ face σ ⊆ frontier Ω ∧ face σ ⊆ ΓD
  /-- Each Neumann face belongs to a unique cell and lies in `frontier Ω ∩ closure ΓN`. -/
  neuFaces_spec : ∀ σ ∈ neuFaces,
    (∃! K : Cell, σ ∈ cellFaces K) ∧ face σ ⊆ frontier Ω ∧ face σ ⊆ closure ΓN
  /-- Dirichlet faces cover `ΓD`. -/
  iUnion_dirFaces : (⋃ σ ∈ dirFaces, face σ) = ΓD
  /-- Neumann faces cover `closure ΓN`. -/
  iUnion_neuFaces : (⋃ σ ∈ neuFaces, face σ) = closure ΓN
  /-- Cell center `x_K ∈ cell K`. -/
  center : Cell → EuclideanSpace ℝ (Fin d)
  /-- Cell centers are pairwise distinct. -/
  center_injective : Function.Injective center
  /-- Every cell center lies strictly inside its cell. -/
  center_mem : ∀ K, center K ∈ cell K
  /-- TPFA orthogonality on internal faces: `x_L - x_K` is parallel to `outNormal K σ`. -/
  int_orthogonal : ∀ σ ∈ intFaces, ∀ K L : Cell, K ≠ L →
    σ ∈ cellFaces K → σ ∈ cellFaces L →
      ∃ t : ℝ, center L - center K = t • outNormal K σ
  /-- TPFA orthogonality on boundary faces: `x_σ - x_K ⊥ face σ` for some `x_σ ∈ face σ`. -/
  boundary_orthogonal : ∀ σ, (σ ∈ dirFaces ∨ σ ∈ neuFaces) → ∀ K : Cell,
    σ ∈ cellFaces K → ∃ xσ ∈ face σ, ∃ t : ℝ, xσ - center K = t • outNormal K σ

namespace AdmissibleMesh

section BasicAPI

variable {d : ℕ} {Ω ΓD ΓN : Set (EuclideanSpace ℝ (Fin d))} (M : AdmissibleMesh d Ω ΓD ΓN)

/-- Canonical `Fintype` instance on the cell index type `M.Cell`. -/
instance instFintypeCell : Fintype M.Cell := M.cellFintype

/-- Canonical `Fintype` instance on the face index type `M.Face`. -/
instance instFintypeFace : Fintype M.Face := M.faceFintype

/-- Canonical `Nonempty` instance on the cell index type `M.Cell`. -/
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

/-- Lebesgue measure $m_K = \mathrm{vol}(K)$ of cell `K`. -/
@[expose]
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

/-- $(d - 1)$-dimensional Euclidean Hausdorff measure $m_\sigma = \mathcal{H}^{d-1}(\sigma)$. -/
@[expose]
def faceMeasure (σ : M.Face) : ℝ := (μHE[d - 1]).real (M.face σ)

theorem faceMeasure_def (σ : M.Face) : M.faceMeasure σ = (μHE[d - 1]).real (M.face σ) := rfl

/-- Every face has strictly positive finite Hausdorff measure `0 < M.faceMeasure σ`. -/
theorem faceMeasure_pos (σ : M.Face) : 0 < M.faceMeasure σ :=
  ENNReal.toReal_pos (M.face_hausdorff_pos σ).ne' (M.euclideanHausdorffMeasure_face_lt_top σ).ne

/-- Every face belongs to either `intFaces`, `dirFaces`, or `neuFaces`. -/
theorem mem_int_or_dir_or_neu (σ : M.Face) :
    σ ∈ M.intFaces ∨ σ ∈ M.dirFaces ∨ σ ∈ M.neuFaces := by
  have hmem : σ ∈ ((M.intFaces : Set M.Face) ∪ M.dirFaces ∪ M.neuFaces) := by
    rw [M.faces_partition]; trivial
  exact hmem.elim (fun h ↦ h.elim Or.inl (Or.inr ∘ Or.inl)) (Or.inr ∘ Or.inr)

/-- Any Dirichlet or Neumann boundary face is not an internal face. -/
theorem not_mem_intFaces_of_dir_or_neu {σ : M.Face}
    (hσ : σ ∈ M.dirFaces ∨ σ ∈ M.neuFaces) : σ ∉ M.intFaces :=
  hσ.elim (Finset.disjoint_right.1 M.disjoint_int_dir ·)
    (Finset.disjoint_right.1 M.disjoint_int_neu ·)

/-- The finite set of cells incident to face `σ`. -/
@[expose]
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
@[expose]
def faceCell (σ : M.Face) : M.Cell := (M.incidentCells_nonempty σ).choose

theorem faceCell_mem_incidentCells (σ : M.Face) : M.faceCell σ ∈ M.incidentCells σ :=
  (M.incidentCells_nonempty σ).choose_spec

theorem mem_cellFaces_faceCell (σ : M.Face) : σ ∈ M.cellFaces (M.faceCell σ) :=
  M.mem_incidentCells_iff.1 (M.faceCell_mem_incidentCells σ)

/-- Every internal face incident to `K` is also incident to some distinct cell `L ≠ K`. -/
theorem otherCell_of_mem_intFaces {σ : M.Face} (hσ : σ ∈ M.intFaces) {K : M.Cell}
    (hK : σ ∈ M.cellFaces K) : ∃ L : M.Cell, K ≠ L ∧ σ ∈ M.cellFaces L := by
  obtain ⟨K', L', hne', hiff, -⟩ := M.intFaces_spec σ hσ
  rcases (hiff K).1 hK with rfl | rfl
  · exact ⟨L', hne', (hiff L').2 (Or.inr rfl)⟩
  · exact ⟨K', hne'.symm, (hiff K').2 (Or.inl rfl)⟩

/-- An internal face `σ` with distinct incident cells `K ≠ L` has `incidentCells σ = {K, L}`. -/
theorem incidentCells_int {σ : M.Face} {K L : M.Cell} (hKL : K ≠ L)
    (hK : σ ∈ M.cellFaces K) (hL : σ ∈ M.cellFaces L) (hσ : σ ∈ M.intFaces) :
    M.incidentCells σ = by classical exact {K, L} := by
  classical
  obtain ⟨_, _, _, hiff, -⟩ := M.intFaces_spec σ hσ
  ext M'; simp only [mem_incidentCells_iff, Finset.mem_insert, Finset.mem_singleton, hiff M']
  rcases (hiff K).1 hK with rfl | rfl <;> rcases (hiff L).1 hL with rfl | rfl <;>
    first | exact absurd rfl hKL | rfl | exact or_comm

/-- A boundary face `σ ∉ M.intFaces` incident to `K` has `incidentCells σ = {K}`. -/
theorem incidentCells_ext {σ : M.Face} {K : M.Cell} (hσ : σ ∉ M.intFaces)
    (hK : σ ∈ M.cellFaces K) : M.incidentCells σ = {K} := by
  classical
  ext M'; simp only [mem_incidentCells_iff, Finset.mem_singleton]
  refine ⟨fun hM' ↦ ?_, fun h ↦ h ▸ hK⟩
  rcases M.mem_int_or_dir_or_neu σ with hi | hd | hn
  · exact absurd hi hσ
  · obtain ⟨⟨_, _, hu⟩, -⟩ := M.dirFaces_spec σ hd; exact (hu M' hM').trans (hu K hK).symm
  · obtain ⟨⟨_, _, hu⟩, -⟩ := M.neuFaces_spec σ hn; exact (hu M' hM').trans (hu K hK).symm

private lemma halfSpace_normal_eq_of_ball_subset {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] {ν ν' : F} (hν : ‖ν‖ = 1) (hν' : ‖ν'‖ = 1) {c c' : ℝ}
    {y : F} (hy : ⟪y, ν⟫ = c) (hy' : ⟪y, ν'⟫ = c') {δ : ℝ} (hδ : 0 < δ)
    (hsub : {z | ⟪z, ν'⟫ < c'} ∩ ball y δ ⊆ {z | ⟪z, ν⟫ < c}) : ν' = ν := by
  by_contra hne
  by_cases hneg : ν' = -ν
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
  refine ⟨i, hνi.symm, fun z hz ↦
    ⟨hcell ▸ M.frontier_cell_eq K ▸ mem_biUnion hK hz, ?_⟩⟩
  rw [mem_polyhedronHyperplane_iff, hνi,
    show c i = ⟪y, M.outNormal K σ⟫ by rw [← hyi.2.1, hνi]]
  exact face_subset_outNormal_hyperplane M hK hy_face hz

/-- On a face `σ` shared by two distinct cells `K ≠ L`, the outward unit normals are opposite:
`M.outNormal L σ = - M.outNormal K σ`. -/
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

end BasicAPI

/-! ### 2. Distances, Transmissivities, Mesh Size, Regularity, and Mirror Values -/

section GeometryAndMirror

variable {d : ℕ} {Ω ΓD ΓN : Set (EuclideanSpace ℝ (Fin d))} (M : AdmissibleMesh d Ω ΓD ΓN)

/-- Orthogonal distance $d_{K\sigma} = \mathrm{dist}(x_K, H_\sigma)$ from `M.center K`
to the hyperplane supporting `M.face σ`. -/
@[expose]
def distCellFace (K : M.Cell) (σ : M.Face) : ℝ :=
  |M.faceOffset σ - ⟪M.center K, M.faceNormal σ⟫|

theorem distCellFace_def (K : M.Cell) (σ : M.Face) :
    M.distCellFace K σ = |M.faceOffset σ - ⟪M.center K, M.faceNormal σ⟫| := rfl

/-- For `σ ∈ M.cellFaces K` and `y ∈ M.face σ`,
`M.distCellFace K σ = ⟪y - M.center K, M.outNormal K σ⟫`. -/
theorem distCellFace_eq_inner {K : M.Cell} {σ : M.Face} (hK : σ ∈ M.cellFaces K)
    {y : EuclideanSpace ℝ (Fin d)} (hy : y ∈ M.face σ) :
    M.distCellFace K σ = ⟪y - M.center K, M.outNormal K σ⟫ := by
  have hy_off : ⟪y, M.faceNormal σ⟫ = M.faceOffset σ := M.face_subset_hyperplane σ hy
  have hpos := M.outNormal_strict_outward K σ hK (M.center K) (M.center_mem K) y hy
  rw [distCellFace_def]
  rcases M.outNormal_parallel K σ hK with h | h
  · simp only [h, inner_sub_left, hy_off] at hpos ⊢; rw [abs_of_pos hpos]
  · simp only [h, inner_neg_right, inner_sub_left, hy_off] at hpos ⊢
    rw [abs_of_neg (by linarith)]

/-- For `σ ∈ M.cellFaces K`, `0 < M.distCellFace K σ`. -/
theorem distCellFace_pos {K : M.Cell} {σ : M.Face} (hK : σ ∈ M.cellFaces K) :
    0 < M.distCellFace K σ :=
  let ⟨y, hy⟩ := M.face_nonempty σ
  M.distCellFace_eq_inner hK hy ▸
    M.outNormal_strict_outward K σ hK (M.center K) (M.center_mem K) y hy

/-- For `σ ∈ M.cellFaces K`,
`M.distCellFace K σ ≤ Metric.infDist (M.center K) (M.face σ)`. -/
theorem distCellFace_le_infDist {K : M.Cell} {σ : M.Face} (hK : σ ∈ M.cellFaces K) :
    M.distCellFace K σ ≤ Metric.infDist (M.center K) (M.face σ) :=
  (Metric.le_infDist (M.face_nonempty σ)).2 fun y hy ↦ by
    rw [M.distCellFace_eq_inner hK hy, dist_comm, dist_eq_norm]
    exact (real_inner_le_norm _ _).trans (by rw [M.outNormal_norm K σ hK, mul_one])

/-- For `σ ∈ M.cellFaces K`, `M.distCellFace K σ < Metric.diam (M.cell K)`. -/
theorem distCellFace_lt_diam {K : M.Cell} {σ : M.Face} (hK : σ ∈ M.cellFaces K) :
    M.distCellFace K σ < Metric.diam (M.cell K) := by
  obtain ⟨y, hy⟩ := M.face_nonempty σ
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 (M.isOpen_cell K) (M.center K) (M.center_mem K)
  let x' := M.center K - (r / 2) • M.outNormal K σ
  have hx' : x' ∈ M.cell K := hball <| by
    rw [mem_ball, dist_eq_norm, show x' - M.center K = (-(r / 2)) • M.outNormal K σ by simp [x'],
      norm_smul, norm_neg, Real.norm_of_nonneg (by positivity), M.outNormal_norm K σ hK, mul_one]
    exact half_lt_self hr
  have hle_diam : dist x' y ≤ Metric.diam (M.cell K) := Metric.diam_closure (s := M.cell K) ▸
    Metric.dist_le_diam_of_mem (M.cell_isBounded K).closure (subset_closure hx')
      (frontier_subset_closure (M.frontier_cell_eq K ▸ mem_biUnion hK hy))
  have hle := real_inner_le_norm (y - x') (M.outNormal K σ)
  rw [M.outNormal_norm K σ hK, mul_one,
    show ⟪y - x', M.outNormal K σ⟫ = M.distCellFace K σ + r / 2 by
      rw [M.distCellFace_eq_inner hK hy,
        show y - x' = (y - M.center K) + (r / 2) • M.outNormal K σ by simp [x']; abel,
        inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
        M.outNormal_norm K σ hK]; ring, ← dist_eq_norm, dist_comm] at hle
  linarith

/-- Face distance $d_\sigma$: equals $|x_K - x_L|$ on internal faces and $d_{K\sigma}$ on
boundary faces. -/
@[expose]
def distFace (σ : M.Face) : ℝ := ∑ K ∈ M.incidentCells σ, M.distCellFace K σ

theorem distFace_def (σ : M.Face) :
    M.distFace σ = ∑ K ∈ M.incidentCells σ, M.distCellFace K σ := rfl

/-- On an internal face `σ` separating `K ≠ L`,
`M.distFace σ = M.distCellFace K σ + M.distCellFace L σ`. -/
theorem distFace_int_eq_add {σ : M.Face} (hσ : σ ∈ M.intFaces) {K L : M.Cell} (hKL : K ≠ L)
    (hK : σ ∈ M.cellFaces K) (hL : σ ∈ M.cellFaces L) :
    M.distFace σ = M.distCellFace K σ + M.distCellFace L σ := by
  classical rw [distFace_def, M.incidentCells_int hKL hK hL hσ, Finset.sum_pair hKL]

/-- On a boundary face `σ ∉ M.intFaces` of cell `K`, `M.distFace σ = M.distCellFace K σ`. -/
theorem distFace_ext_eq {σ : M.Face} (hσ : σ ∉ M.intFaces) {K : M.Cell}
    (hK : σ ∈ M.cellFaces K) : M.distFace σ = M.distCellFace K σ := by
  rw [distFace_def, M.incidentCells_ext hσ hK, Finset.sum_singleton]

/-- Every face distance is strictly positive: `0 < M.distFace σ`. -/
theorem distFace_pos (σ : M.Face) : 0 < M.distFace σ := by
  rcases M.mem_int_or_dir_or_neu σ with hσ | hσ
  · obtain ⟨K, L, hKL, hiff, -⟩ := M.intFaces_spec σ hσ
    have hK := (hiff K).2 (Or.inl rfl); have hL := (hiff L).2 (Or.inr rfl)
    rw [M.distFace_int_eq_add hσ hKL hK hL]
    exact add_pos (M.distCellFace_pos hK) (M.distCellFace_pos hL)
  · have hK := M.mem_cellFaces_faceCell σ
    rw [M.distFace_ext_eq (not_mem_intFaces_of_dir_or_neu M hσ) hK]; exact M.distCellFace_pos hK

/-- On an internal face `σ` separating `K ≠ L`,
`M.center L - M.center K = M.distFace σ • M.outNormal K σ`. -/
theorem center_sub_center_eq_distFace_smul {σ : M.Face} (hσ : σ ∈ M.intFaces) {K L : M.Cell}
    (hKL : K ≠ L) (hK : σ ∈ M.cellFaces K) (hL : σ ∈ M.cellFaces L) :
    M.center L - M.center K = M.distFace σ • M.outNormal K σ := by
  obtain ⟨t, ht⟩ := M.int_orthogonal σ hσ K L hKL hK hL
  obtain ⟨y, hy⟩ := M.face_nonempty σ
  have ht_eq : t = M.distFace σ := by
    have h1 := M.distCellFace_eq_inner hK hy; have h2 := M.distCellFace_eq_inner hL hy
    rw [M.outNormal_int_neg hKL hK hL, inner_neg_right] at h2
    rw [M.distFace_int_eq_add hσ hKL hK hL,
      show M.distCellFace K σ + M.distCellFace L σ =
        ⟪M.center L - M.center K, M.outNormal K σ⟫ by
        rw [h1, h2, ← inner_neg_left, ← inner_add_left]; congr 1; abel,
      ht, real_inner_smul_left, real_inner_self_eq_norm_sq, M.outNormal_norm K σ hK]; ring
  rw [← ht_eq, ht]

/-- On an internal face `σ` separating `K ≠ L`,
`M.distFace σ = dist (M.center K) (M.center L)`. -/
theorem distFace_int_eq_dist {σ : M.Face} (hσ : σ ∈ M.intFaces) {K L : M.Cell} (hKL : K ≠ L)
    (hK : σ ∈ M.cellFaces K) (hL : σ ∈ M.cellFaces L) :
    M.distFace σ = dist (M.center K) (M.center L) := by
  rw [dist_comm, dist_eq_norm, M.center_sub_center_eq_distFace_smul hσ hKL hK hL, norm_smul,
    M.outNormal_norm K σ hK, mul_one, Real.norm_of_nonneg (M.distFace_pos σ).le]

/-- Canonical orthogonal projection `x_σ = x_K + d_{Kσ} n_{Kσ}` of `M.center K` onto
`M.face σ`. -/
@[expose]
def boundaryProj (K : M.Cell) (σ : M.Face) : EuclideanSpace ℝ (Fin d) :=
  M.center K + M.distCellFace K σ • M.outNormal K σ

theorem boundaryProj_def (K : M.Cell) (σ : M.Face) :
    M.boundaryProj K σ = M.center K + M.distCellFace K σ • M.outNormal K σ := rfl

/-- For a boundary face `σ` of cell `K`, `M.boundaryProj K σ ∈ M.face σ` and
`M.distCellFace K σ = dist (M.center K) (M.boundaryProj K σ)
  = Metric.infDist (M.center K) (M.face σ)`. -/
theorem boundaryProj_mem_and_dist {σ : M.Face} (hσ : σ ∈ M.dirFaces ∨ σ ∈ M.neuFaces)
    {K : M.Cell} (hK : σ ∈ M.cellFaces K) :
    M.boundaryProj K σ ∈ M.face σ ∧
      M.distCellFace K σ = dist (M.center K) (M.boundaryProj K σ) ∧
      M.distCellFace K σ = Metric.infDist (M.center K) (M.face σ) := by
  obtain ⟨xσ, hxσ, t, hxt⟩ := M.boundary_orthogonal σ hσ K hK
  have ht_eq : t = M.distCellFace K σ := by
    have hinner := M.distCellFace_eq_inner hK hxσ
    rw [hxt, real_inner_smul_left, real_inner_self_eq_norm_sq, M.outNormal_norm K σ hK] at hinner
    linarith
  have hmem : M.boundaryProj K σ ∈ M.face σ := by
    rwa [show M.boundaryProj K σ = xσ by rw [boundaryProj_def, ← ht_eq, ← hxt]; abel]
  have hdist : M.distCellFace K σ = dist (M.center K) (M.boundaryProj K σ) := by
    rw [dist_comm, dist_eq_norm, boundaryProj_def, add_sub_cancel_left, norm_smul,
      M.outNormal_norm K σ hK, mul_one, Real.norm_of_nonneg (M.distCellFace_pos hK).le]
  exact ⟨hmem, hdist, le_antisymm (M.distCellFace_le_infDist hK)
    (hdist.symm ▸ Metric.infDist_le_dist_of_mem hmem)⟩

/-- Face transmissivity $a_\sigma = m_\sigma / d_\sigma$. -/
@[expose]
def transmissivity (σ : M.Face) : ℝ := M.faceMeasure σ / M.distFace σ

theorem transmissivity_def (σ : M.Face) :
    M.transmissivity σ = M.faceMeasure σ / M.distFace σ := rfl

theorem transmissivity_pos (σ : M.Face) : 0 < M.transmissivity σ :=
  div_pos (M.faceMeasure_pos σ) (M.distFace_pos σ)

/-- Global mesh size $\mathrm{size}_{\mathcal{T}} = \max_{K \in \mathcal{T}} \mathrm{diam}(K)$. -/
@[expose]
def meshSize : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun K : M.Cell ↦ Metric.diam (M.cell K)

theorem meshSize_def :
    M.meshSize = Finset.univ.sup' Finset.univ_nonempty fun K : M.Cell ↦ Metric.diam (M.cell K) :=
  rfl

theorem diam_cell_le_meshSize (K : M.Cell) : Metric.diam (M.cell K) ≤ M.meshSize :=
  Finset.le_sup' (fun C : M.Cell ↦ Metric.diam (M.cell C)) (Finset.mem_univ K)

private lemma diam_cell_pos (K : M.Cell) : 0 < Metric.diam (M.cell K) :=
  let ⟨_, hσ⟩ := M.cellFaces_nonempty K
  (M.distCellFace_pos hσ).trans (M.distCellFace_lt_diam hσ)

theorem meshSize_pos : 0 < M.meshSize :=
  let ⟨K⟩ := M.cellNonempty; (diam_cell_pos M K).trans_le (M.diam_cell_le_meshSize K)

/-- Every face distance satisfies `M.distFace σ ≤ 2 * M.meshSize`. -/
theorem distFace_le_two_mul_meshSize (σ : M.Face) : M.distFace σ ≤ 2 * M.meshSize := by
  rcases M.mem_int_or_dir_or_neu σ with hσ | hσ
  · obtain ⟨K, L, hKL, hiff, -⟩ := M.intFaces_spec σ hσ
    have hK := (hiff K).2 (Or.inl rfl); have hL := (hiff L).2 (Or.inr rfl)
    rw [M.distFace_int_eq_add hσ hKL hK hL]
    linarith [M.distCellFace_lt_diam hK, M.distCellFace_lt_diam hL,
      M.diam_cell_le_meshSize K, M.diam_cell_le_meshSize L]
  · have hK := M.mem_cellFaces_faceCell σ
    rw [M.distFace_ext_eq (not_mem_intFaces_of_dir_or_neu M hσ) hK]
    linarith [M.distCellFace_lt_diam hK, M.diam_cell_le_meshSize (M.faceCell σ), M.meshSize_pos]

/-- Mesh regularity parameter
$\mathrm{reg}_{\mathcal{T}} = \min_{K} \frac{1}{\#\mathcal{E}_K}
\min_{\sigma \in \mathcal{E}_K} \frac{d_{K\sigma}}{\mathrm{diam}(K)}$. -/
@[expose]
def regularity : ℝ :=
  (Finset.univ : Finset M.Cell).inf' Finset.univ_nonempty fun K ↦
    (1 / ((M.cellFaces K).card : ℝ)) * (M.cellFaces K).inf' (M.cellFaces_nonempty K) fun σ ↦
      M.distCellFace K σ / Metric.diam (M.cell K)

theorem regularity_def :
    M.regularity = (Finset.univ : Finset M.Cell).inf' Finset.univ_nonempty fun K ↦
      (1 / ((M.cellFaces K).card : ℝ)) * (M.cellFaces K).inf' (M.cellFaces_nonempty K) fun σ ↦
        M.distCellFace K σ / Metric.diam (M.cell K) := rfl

theorem regularity_pos : 0 < M.regularity := by
  rw [regularity_def, Finset.lt_inf'_iff]
  refine fun K _ ↦ mul_pos (one_div_pos.2 (Nat.cast_pos.2 (M.cellFaces_nonempty K).card_pos)) ?_
  rw [Finset.lt_inf'_iff]; exact fun σ hσ ↦ div_pos (M.distCellFace_pos hσ) (diam_cell_pos M K)

theorem regularity_le_one : M.regularity ≤ 1 := by
  obtain ⟨K⟩ := M.cellNonempty; obtain ⟨σ, hσ⟩ := M.cellFaces_nonempty K
  refine (Finset.inf'_le (fun C : M.Cell ↦ (1 / ((M.cellFaces C).card : ℝ)) *
    (M.cellFaces C).inf' (M.cellFaces_nonempty C) fun τ ↦
      M.distCellFace C τ / Metric.diam (M.cell C)) (Finset.mem_univ K)).trans ?_
  have hinv : 1 / ((M.cellFaces K).card : ℝ) ≤ 1 :=
    div_le_one_of_le₀ (by exact_mod_cast (M.cellFaces_nonempty K).card_pos) (by positivity)
  have hinf : (M.cellFaces K).inf' (M.cellFaces_nonempty K)
      (fun τ ↦ M.distCellFace K τ / Metric.diam (M.cell K)) ≤ 1 :=
    (Finset.inf'_le _ hσ).trans
      ((div_le_one (diam_cell_pos M K)).2 (M.distCellFace_lt_diam hσ).le)
  have hnn : 0 ≤ (M.cellFaces K).inf' (M.cellFaces_nonempty K)
      (fun τ ↦ M.distCellFace K τ / Metric.diam (M.cell K)) := (Finset.le_inf'_iff _ _).2
    fun τ hτ ↦ (div_pos (M.distCellFace_pos hτ) (diam_cell_pos M K)).le
  simpa using mul_le_mul hinv hinf hnn zero_le_one

/-- Mirror value $u_{K\sigma}$ of a cell/Dirichlet discrete field `(uCell, uDir)`. -/
@[expose]
def mirror {X : Type*} (uCell : M.Cell → X) (uDir : M.Face → X) (K : M.Cell)
    (σ : M.Face) : X :=
  @ite X (σ ∈ M.dirFaces) (Classical.propDecidable _) (uDir σ)
    (@dite X (∃ L : M.Cell, L ≠ K ∧ σ ∈ M.cellFaces L) (Classical.propDecidable _)
      (fun h ↦ uCell h.choose) (fun _ ↦ uCell K))

theorem mirror_def {X : Type*} (uCell : M.Cell → X) (uDir : M.Face → X)
    (K : M.Cell) (σ : M.Face) :
    M.mirror uCell uDir K σ =
      @ite X (σ ∈ M.dirFaces) (Classical.propDecidable _) (uDir σ)
        (@dite X (∃ L : M.Cell, L ≠ K ∧ σ ∈ M.cellFaces L) (Classical.propDecidable _)
          (fun h ↦ uCell h.choose) (fun _ ↦ uCell K)) := rfl

/-- On an internal face `σ` separating `K ≠ L`, `M.mirror uCell uDir K σ = uCell L`. -/
theorem mirror_int {X : Type*} (uCell : M.Cell → X) (uDir : M.Face → X)
    {σ : M.Face} (hσ : σ ∈ M.intFaces) {K L : M.Cell} (hKL : K ≠ L)
    (hK : σ ∈ M.cellFaces K) (hL : σ ∈ M.cellFaces L) :
    M.mirror uCell uDir K σ = uCell L := by
  have hnotD : σ ∉ M.dirFaces := Finset.disjoint_left.1 M.disjoint_int_dir hσ
  have hex : ∃ L' : M.Cell, L' ≠ K ∧ σ ∈ M.cellFaces L' := ⟨L, hKL.symm, hL⟩
  rw [mirror_def, ite_eq_right hnotD, dite_eq_left hex]
  obtain ⟨_, _, _, hiff, -⟩ := M.intFaces_spec σ hσ
  exact congrArg uCell <| by
    rcases (hiff K).1 hK with rfl | rfl <;> rcases (hiff L).1 hL with rfl | rfl <;>
      rcases (hiff _).1 hex.choose_spec.2 with hC | hC <;>
      first | exact absurd rfl hKL | exact absurd hC hex.choose_spec.1 | exact hC

@[simp, grind =]
theorem mirror_dir {X : Type*} (uCell : M.Cell → X) (uDir : M.Face → X)
    (K : M.Cell) {σ : M.Face} (hσ : σ ∈ M.dirFaces) : M.mirror uCell uDir K σ = uDir σ := by
  rw [mirror_def, ite_eq_left hσ]

@[simp, grind =]
theorem mirror_neu {X : Type*} (uCell : M.Cell → X) (uDir : M.Face → X)
    {K : M.Cell} {σ : M.Face} (hσ : σ ∈ M.neuFaces) (hK : σ ∈ M.cellFaces K) :
    M.mirror uCell uDir K σ = uCell K := by
  have hnotD : σ ∉ M.dirFaces := (Finset.disjoint_left.1 M.disjoint_dir_neu).mt (by simp [hσ])
  have hno : ¬ ∃ L : M.Cell, L ≠ K ∧ σ ∈ M.cellFaces L := fun ⟨L, hLK, hL⟩ ↦ by
    obtain ⟨⟨_, _, huniq⟩, -⟩ := M.neuFaces_spec σ hσ
    exact hLK ((huniq L hL).trans (huniq K hK).symm)
  rw [mirror_def, ite_eq_right hnotD, dite_eq_right hno]

/-- Mirror center $x_{K\sigma}$ associated with `(K, σ)`. -/
@[expose]
def mirrorCenter (K : M.Cell) (σ : M.Face) : EuclideanSpace ℝ (Fin d) :=
  M.mirror M.center (fun τ ↦ M.boundaryProj (M.faceCell τ) τ) K σ

theorem mirrorCenter_def (K : M.Cell) (σ : M.Face) : M.mirrorCenter K σ =
    M.mirror M.center (fun τ ↦ M.boundaryProj (M.faceCell τ) τ) K σ := rfl

/-- For any `σ ∈ M.cellFaces K` not in `M.neuFaces`,
`M.mirrorCenter K σ - M.center K = M.distFace σ • M.outNormal K σ`. -/
theorem mirrorCenter_sub_center {K : M.Cell} {σ : M.Face} (hK : σ ∈ M.cellFaces K)
    (hnotN : σ ∉ M.neuFaces) :
    M.mirrorCenter K σ - M.center K = M.distFace σ • M.outNormal K σ := by
  rcases M.mem_int_or_dir_or_neu σ with hσ | hσ | hσ
  · obtain ⟨L, hKL, hL⟩ := otherCell_of_mem_intFaces M hσ hK
    rw [mirrorCenter_def, M.mirror_int _ _ hσ hKL hK hL]
    exact M.center_sub_center_eq_distFace_smul hσ hKL hK hL
  · have hfc : M.faceCell σ = K := Finset.mem_singleton.1
      (M.incidentCells_ext (not_mem_intFaces_of_dir_or_neu M (Or.inl hσ)) hK
        ▸ M.faceCell_mem_incidentCells σ)
    rw [mirrorCenter_def, M.mirror_dir _ _ K hσ, hfc, boundaryProj_def, add_sub_cancel_left,
      M.distFace_ext_eq (not_mem_intFaces_of_dir_or_neu M (Or.inl hσ)) hK]
  · exact absurd hσ hnotN

end GeometryAndMirror

/-! ### 3. Half-Diamonds, Diamonds, and Exact Measure Identities -/

section HalfDiamonds

open scoped Pointwise

variable {d : ℕ} {Ω ΓD ΓN : Set (EuclideanSpace ℝ (Fin d))} (M : AdmissibleMesh d Ω ΓD ΓN)

/-- Geometric cone (pyramid) with apex `x₀` over base `S`. -/
@[expose]
def cone {E : Type*} [AddCommGroup E] [Module ℝ E] (x₀ : E) (S : Set E) : Set E :=
  {z | ∃ t ∈ Icc (0 : ℝ) 1, ∃ y ∈ S, z = (1 - t) • x₀ + t • y}

/-- A cone over a convex set is convex. -/
theorem convex_cone {E : Type*} [AddCommGroup E] [Module ℝ E] (x₀ : E) {S : Set E}
    (hScvx : Convex ℝ S) : Convex ℝ (cone x₀ S) := by
  rintro x ⟨t₁, ht₁, y₁, hy₁, rfl⟩ y ⟨t₂, ht₂, y₂, hy₂, rfl⟩ a b ha hb hab
  set s := a * t₁ + b * t₂
  have hs0 : 0 ≤ s := add_nonneg (mul_nonneg ha ht₁.1) (mul_nonneg hb ht₂.1)
  have hexpr :
      a • ((1 - t₁) • x₀ + t₁ • y₁) + b • ((1 - t₂) • x₀ + t₂ • y₂) =
        (1 - s) • x₀ + ((a * t₁) • y₁ + (b * t₂) • y₂) := by
    rw [show 1 - s = a * (1 - t₁) + b * (1 - t₂) by dsimp [s]; linarith]; module
  by_cases hs : s = 0
  · refine ⟨0, ⟨le_rfl, zero_le_one⟩, y₁, hy₁, ?_⟩
    have h1 : a * t₁ = 0 := by linarith [mul_nonneg ha ht₁.1, mul_nonneg hb ht₂.1]
    have h2 : b * t₂ = 0 := by linarith [mul_nonneg ha ht₁.1, mul_nonneg hb ht₂.1]
    rw [hexpr, hs, h1, h2]; simp
  · have hsp : 0 < s := lt_of_le_of_ne hs0 (Ne.symm hs)
    refine ⟨s, ⟨hs0, by nlinarith [ht₁.2, ht₂.2]⟩,
      (a * t₁ / s) • y₁ + (b * t₂ / s) • y₂, hScvx hy₁ hy₂
        (div_nonneg (mul_nonneg ha ht₁.1) hsp.le) (div_nonneg (mul_nonneg hb ht₂.1) hsp.le)
        (by rw [← add_div, div_self hsp.ne']), ?_⟩
    rw [hexpr, smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hsp.ne',
      mul_div_cancel₀ _ hsp.ne']

/-- For nonempty convex `S`, `convexHull ℝ (insert x₀ S) = cone x₀ S`. -/
theorem convexHull_insert_eq_cone {E : Type*} [AddCommGroup E] [Module ℝ E]
    (x₀ : E) {S : Set E} (hSne : S.Nonempty) (hScvx : Convex ℝ S) :
    convexHull ℝ (insert x₀ S) = cone x₀ S :=
  subset_antisymm (convexHull_min (insert_subset_iff.2
      ⟨⟨0, ⟨le_rfl, zero_le_one⟩, hSne.some, hSne.some_mem, by simp⟩, fun y hy ↦
        ⟨1, ⟨zero_le_one, le_rfl⟩, y, hy, by simp⟩⟩) (convex_cone x₀ hScvx))
    fun _ ⟨t, ht, _, hy, hz⟩ ↦ hz ▸ convex_convexHull ℝ (insert x₀ S)
      (subset_convexHull ℝ _ (mem_insert x₀ S))
      (subset_convexHull ℝ _ (mem_insert_of_mem x₀ hy))
      (sub_nonneg.2 ht.2) ht.1 (sub_add_cancel 1 t)

/-- A cone with compact base is compact. -/
theorem isCompact_cone {E : Type*} [TopologicalSpace E] [AddCommGroup E] [Module ℝ E]
    [ContinuousAdd E] [ContinuousSMul ℝ E] (x₀ : E) {S : Set E} (hS : IsCompact S) :
    IsCompact (cone x₀ S) := by
  rw [show cone x₀ S = (fun p : ℝ × E ↦ (1 - p.1) • x₀ + p.1 • p.2) ''
      (Icc (0 : ℝ) 1 ×ˢ S) by
    ext z; exact ⟨fun ⟨t, ht, y, hy, hz⟩ ↦ ⟨⟨t, y⟩, ⟨ht, hy⟩, hz.symm⟩,
      fun ⟨⟨t, y⟩, ⟨ht, hy⟩, hz⟩ ↦ ⟨t, ht, y, hy, hz.symm⟩⟩]
  exact (isCompact_Icc.prod hS).image (by fun_prop)

private lemma ae_ne_real (a : ℝ) : ∀ᵐ t : ℝ ∂volume, t ≠ a := by
  rw [ae_iff]; simp only [not_ne_iff, ofPred_eq_eq_singleton, Real.volume_singleton]

private lemma volume_setOf_inner_eq_zero {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    {ν : F} (hν : ‖ν‖ = 1) (c : ℝ) : volume {x : F | ⟪x, ν⟫ = c} = 0 := by
  have hm : MeasurableSet {x : F | ⟪x, ν⟫ = c} :=
    (isClosed_eq (continuous_id.inner continuous_const) continuous_const).measurableSet
  rw [TauCeti.volume_eq_lintegral_volume_hyperplaneSection ν hν hm.nullMeasurableSet]
  refine (lintegral_congr_ae <| (ae_ne_real c).mono fun t ht ↦ ?_).trans lintegral_zero
  have h0 : {y : (ℝ ∙ ν)ᗮ | (y : F) + t • ν ∈ {x | ⟪x, ν⟫ = c}} = ∅ := by
    ext y; simp [inner_add_left, real_inner_smul_left, hν,
      Submodule.mem_orthogonal_singleton_iff_inner_left.1 y.2, ht]
  change volume _ = 0; rw [h0, measure_empty]

private lemma volume_cone_hyperplane {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (hdim_pos : 0 < Module.finrank ℝ E) {x₀ ν : E} (hν : ‖ν‖ = 1) {c₀ : ℝ}
    {S : Set E} (hS_comp : IsCompact S) (hS_sub : S ⊆ {x | ⟪x, ν⟫ = c₀})
    (hh : 0 < c₀ - ⟪x₀, ν⟫) :
    volume (cone x₀ S) = ENNReal.ofReal ((c₀ - ⟪x₀, ν⟫) / (Module.finrank ℝ E : ℝ)) *
      μHE[Module.finrank ℝ E - 1] S := by
  classical
  set d := Module.finrank ℝ E; set s₀ := ⟪x₀, ν⟫; set h := c₀ - s₀
  have hν0 : ν ≠ 0 := norm_ne_zero_iff.1 (hν ▸ one_ne_zero)
  rw [TauCeti.volume_eq_lintegral_volume_hyperplaneSection ν hν
    (isCompact_cone x₀ hS_comp).measurableSet.nullMeasurableSet]
  have horth {v : E} {r : ℝ} (hvr : ⟪v, ν⟫ = r) : v - r • ν ∈ (ℝ ∙ ν)ᗮ := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left, inner_sub_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, hν, hvr]; ring
  let w₀ : (ℝ ∙ ν)ᗮ := ⟨x₀ - s₀ • ν, horth rfl⟩
  let A : Set (ℝ ∙ ν)ᗮ := {u | (u : E) + c₀ • ν ∈ S}
  have hA_vol : volume A = μHE[d - 1] S := by
    have hmap := congrArg (fun μ : Measure E ↦ μ S)
      (TauCeti.euclideanHausdorffMeasure_restrict_setOf_inner_eq hν c₀)
    rw [Measure.restrict_apply hS_comp.measurableSet, inter_eq_left.2 hS_sub,
      Measure.map_apply (TauCeti.isometry_smul_add_coe c₀).continuous.measurable
        hS_comp.measurableSet,
      show (fun u : (ℝ ∙ ν)ᗮ ↦ c₀ • ν + (u : E)) ⁻¹' S = A by
        ext; simp [A, add_comm]] at hmap
    exact hmap.symm
  have hinner_eq {w : (ℝ ∙ ν)ᗮ} {s t' : ℝ} {y : E} (hy : y ∈ S)
      (hzy : (w : E) + s • ν = (1 - t') • x₀ + t' • y) :
      s = (1 - t') * s₀ + t' * c₀ := by
    simpa [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hν,
      Submodule.mem_orthogonal_singleton_iff_inner_left.1 w.2, (hS_sub hy).out]
      using congrArg (fun v ↦ ⟪v, ν⟫) hzy
  have hsec (s : ℝ) (hs_ne : s ≠ s₀) :
      volume {w : (ℝ ∙ ν)ᗮ | (w : E) + s • ν ∈ cone x₀ S} = (Ioc s₀ c₀).indicator
        (fun s ↦ ENNReal.ofReal (((s - s₀) / h) ^ (d - 1)) * μHE[d - 1] S) s := by
    by_cases hs : s ∈ Ioc s₀ c₀
    · rw [indicator_of_mem hs]; set t := (s - s₀) / h
      have ht_pos : 0 < t := div_pos (sub_pos.2 hs.1) hh
      have hs_eq : s = (1 - t) * s₀ + t * c₀ := by
        have hh_ne : h ≠ 0 := hh.ne'
        have hmul : t * h = s - s₀ := div_mul_cancel₀ (s - s₀) hh_ne
        nlinarith [show h = c₀ - s₀ from rfl]
      have hx₀ : x₀ = (w₀ : E) + s₀ • ν := by simp [w₀]
      have hset : {w : (ℝ ∙ ν)ᗮ | (w : E) + s • ν ∈ cone x₀ S} =
          (fun v : (ℝ ∙ ν)ᗮ ↦ (-((1 - t) • w₀)) + v) ⁻¹' (t • A) := by
        ext w; simp only [mem_preimage, Set.mem_smul_set, mem_ofPred_eq]; constructor
        · rintro ⟨t', _, y, hy, hzy⟩
          obtain rfl : t' = t := eq_div_of_mul_eq hh.ne' (by linarith [hinner_eq hy hzy])
          refine ⟨⟨y - c₀ • ν, horth (hS_sub hy)⟩, by simpa [A] using hy, ?_⟩
          ext1; simp only [Submodule.coe_add, Submodule.coe_neg, Submodule.coe_smul_of_tower]
          have hw : (w : E) = (1 - t) • (w₀ : E) + t • (y - c₀ • ν) :=
            calc (w : E) = ((w : E) + s • ν) - s • ν := (add_sub_cancel_right _ _).symm
              _ = (1 - t) • ((w₀ : E) + s₀ • ν) + t • y -
                    ((1 - t) * s₀ + t * c₀) • ν := by rw [hzy, ← hx₀, ← hs_eq]
              _ = (1 - t) • (w₀ : E) + t • (y - c₀ • ν) := by module
          rw [hw]; module
        · rintro ⟨u, hu, hwu⟩
          refine ⟨t, ⟨ht_pos.le, (div_le_one hh).2 (by linarith [hs.2])⟩,
            (u : E) + c₀ • ν, hu, ?_⟩
          rw [eq_add_of_sub_eq' (by simpa [sub_eq_add_neg, add_comm] using hwu.symm :
            w - (1 - t) • w₀ = t • u)]
          simp only [Submodule.coe_add, Submodule.coe_smul_of_tower, hs_eq]; rw [hx₀]; module
      have hfin : Module.finrank ℝ (ℝ ∙ ν)ᗮ = d - 1 := by
        have hfact : Fact (Module.finrank ℝ E = (d - 1) + 1) :=
          ⟨(Nat.sub_add_cancel hdim_pos).symm⟩
        exact Submodule.finrank_orthogonal_span_singleton hν0
      rw [hset, measure_preimage_add volume _ (t • A), Measure.addHaar_smul volume t A,
        hfin, abs_of_pos (pow_pos ht_pos _), hA_vol]
    · rw [indicator_of_notMem hs]
      have hempty : {w : (ℝ ∙ ν)ᗮ | (w : E) + s • ν ∈ cone x₀ S} = ∅ := by
        ext w; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
        rintro ⟨t, ht, y, hy, hzy⟩; have := hinner_eq hy hzy
        exact hs ⟨lt_of_le_of_ne (by nlinarith [ht.1]) hs_ne.symm, by nlinarith [ht.2]⟩
      simp [hempty]
  rw [lintegral_congr_ae ((ae_ne_real s₀).mono hsec), lintegral_indicator measurableSet_Ioc,
    lintegral_mul_const _ (Measurable.ennreal_ofReal (by fun_prop)),
    ← ofReal_integral_eq_lintegral_ofReal
      ((Continuous.continuousOn (by fun_prop)).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
      ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦
        pow_nonneg (div_nonneg (sub_nonneg.2 hs.1.le) hh.le) _),
    ← intervalIntegral.integral_of_le (by linarith : s₀ ≤ c₀),
    show ∫ s in s₀..c₀, ((s - s₀) / h) ^ (d - 1) = h / d by
      rw [show ∫ s in s₀..c₀, ((s - s₀) / h) ^ (d - 1) =
          ∫ x in (0 : ℝ)..h, (x / h) ^ (d - 1) by
        simpa [h] using intervalIntegral.integral_comp_sub_right
          (fun x : ℝ ↦ (x / h) ^ (d - 1)) s₀ (a := s₀) (b := c₀),
        intervalIntegral.integral_comp_div (fun x : ℝ ↦ x ^ (d - 1)) hh.ne',
        zero_div, div_self hh.ne', integral_pow, Nat.sub_add_cancel hdim_pos, one_pow,
        zero_pow hdim_pos.ne', sub_zero, Nat.cast_sub hdim_pos, Nat.cast_one, sub_add_cancel,
        smul_eq_mul]; ring]

/-- Half-diamond $\Delta_{K\sigma} = \mathrm{conv}(\{x_K\} \cup \sigma)$ associated with cell `K`
and face `σ`. -/
@[expose]
def halfDiamond (K : M.Cell) (σ : M.Face) : Set (EuclideanSpace ℝ (Fin d)) :=
  cone (M.center K) (M.face σ)

theorem halfDiamond_def (K : M.Cell) (σ : M.Face) :
    M.halfDiamond K σ = cone (M.center K) (M.face σ) := rfl

theorem halfDiamond_eq_convexHull (K : M.Cell) (σ : M.Face) :
    M.halfDiamond K σ = convexHull ℝ (insert (M.center K) (M.face σ)) :=
  (convexHull_insert_eq_cone (M.center K) (M.face_nonempty σ) (M.face_convex σ)).symm

theorem halfDiamond_subset_closure_cell {K : M.Cell} {σ : M.Face} (hK : σ ∈ M.cellFaces K) :
    M.halfDiamond K σ ⊆ closure (M.cell K) :=
  M.halfDiamond_eq_convexHull K σ ▸ convexHull_min (Set.insert_subset_iff.2
    ⟨subset_closure (M.center_mem K), fun _ hy ↦
      frontier_subset_closure (M.frontier_cell_eq K ▸ mem_biUnion hK hy)⟩)
    (M.convex_cell K).closure

/-- Exact $d$-dimensional Lebesgue measure of a half-diamond:
$\mathrm{vol}(\Delta_{K\sigma}) = m_\sigma d_{K\sigma} / d$. -/
theorem volume_real_halfDiamond {K : M.Cell} {σ : M.Face} (hK : σ ∈ M.cellFaces K) :
    volume.real (M.halfDiamond K σ) = M.faceMeasure σ * M.distCellFace K σ / d := by
  obtain ⟨y₀, hy₀⟩ := M.face_nonempty σ
  have hh : ⟪y₀, M.outNormal K σ⟫ - ⟪M.center K, M.outNormal K σ⟫ =
      M.distCellFace K σ := by rw [M.distCellFace_eq_inner hK hy₀, inner_sub_left]
  have hvol := volume_cone_hyperplane (by rw [finrank_euclideanSpace_fin]; exact M.dim_pos)
    (M.outNormal_norm K σ hK) (M.isCompact_face σ)
    (face_subset_outNormal_hyperplane M hK hy₀) (hh.symm ▸ M.distCellFace_pos hK)
  rw [hh, finrank_euclideanSpace_fin] at hvol
  simp only [halfDiamond, Measure.real, hvol, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (div_nonneg (M.distCellFace_pos hK).le (Nat.cast_nonneg d)),
    faceMeasure_def]; ring

private lemma open_convex_closure_combo {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} (hUo : IsOpen U) (hUc : Convex ℝ U) {x y : E} (hx : x ∈ U)
    (hy : y ∈ closure U) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    (1 - t) • x + t • y ∈ U := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hUo x hx
  rcases eq_or_lt_of_le ht0 with rfl | ht_pos
  · simpa using hx
  · obtain ⟨y', hy'U, hy'd⟩ := Metric.mem_closure_iff.1 hy (r * (1 - t) / t) (by positivity)
    have h1t : 1 - t ≠ 0 := (sub_pos.2 ht1).ne'
    have hx' : x + (t / (1 - t)) • (y - y') ∈ U := hball <| by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (div_nonneg ht0 (sub_pos.2 ht1).le), ← dist_eq_norm]
      have := mul_lt_mul_of_pos_left hy'd (div_pos ht_pos (sub_pos.2 ht1))
      have : t / (1 - t) * (r * (1 - t) / t) = r := by have := ht_pos.ne'; field_simp
      linarith
    rw [show (1 - t) • x + t • y = (1 - t) • (x + (t / (1 - t)) • (y - y')) + t • y' by
      simp only [smul_add, smul_smul, mul_div_cancel₀ _ h1t]; module]
    exact hUc hx' hy'U (sub_pos.2 ht1).le ht0 (sub_add_cancel 1 t)

/-- Distinct faces of a cell have volume-null intersection of half-diamonds. -/
theorem volume_inter_halfDiamond_eq_zero {K : M.Cell} {σ σ' : M.Face}
    (hK : σ ∈ M.cellFaces K) (hK' : σ' ∈ M.cellFaces K) (hne : σ ≠ σ') :
    volume (M.halfDiamond K σ ∩ M.halfDiamond K σ') = 0 := by
  have hstep {τ₁ τ₂ : M.Face} (hτ₁ : τ₁ ∈ M.cellFaces K)
      (hτ₂ : τ₂ ∈ M.cellFaces K) {t₁ t₂ : ℝ} {y₁ y₂ : EuclideanSpace ℝ (Fin d)}
      (ht₁ : 0 < t₁) (hlt : t₁ < t₂) (hy₁ : y₁ ∈ M.face τ₁)
      (hy₂ : y₂ ∈ M.face τ₂) :
      (1 - t₁) • M.center K + t₁ • y₁ ≠
        (1 - t₂) • M.center K + t₂ • y₂ := fun hzeq ↦ by
    have ht₂ : 0 < t₂ := ht₁.trans hlt
    have hsmul : t₂ • (y₂ - M.center K) = t₁ • (y₁ - M.center K) :=
      calc t₂ • (y₂ - M.center K)
          = ((1 - t₂) • M.center K + t₂ • y₂) - M.center K := by module
        _ = ((1 - t₁) • M.center K + t₁ • y₁) - M.center K := by rw [← hzeq]
        _ = t₁ • (y₁ - M.center K) := by module
    have hy₂K : y₂ ∈ M.cell K := by
      have hy₂_eq :
          y₂ = (1 - t₂⁻¹ * t₁) • M.center K + (t₂⁻¹ * t₁) • y₁ := by
        have hsub : y₂ - M.center K = (t₂⁻¹ * t₁) • (y₁ - M.center K) := by
          rw [← inv_smul_smul₀ ht₂.ne' (y₂ - M.center K), hsmul, smul_smul]
        rw [← add_sub_cancel (M.center K) y₂, sub_eq_iff_eq_add.1 hsub]
        module
      rw [hy₂_eq]
      exact open_convex_closure_combo (M.isOpen_cell K) (M.convex_cell K) (M.center_mem K)
        (frontier_subset_closure (M.frontier_cell_eq K ▸ mem_biUnion hτ₁ hy₁))
        (mul_nonneg (inv_nonneg.2 ht₂.le) ht₁.le) ((inv_mul_lt_one₀ ht₂).2 hlt)
    exact (M.frontier_cell_eq K ▸ mem_biUnion hτ₂ hy₂ : y₂ ∈ frontier (M.cell K)).2
      (mem_interior_iff_mem_nhds.2 ((M.isOpen_cell K).mem_nhds hy₂K))
  have hsub : M.halfDiamond K σ ∩ M.halfDiamond K σ' ⊆
      insert (M.center K) (cone (M.center K) (M.face σ ∩ M.face σ')) := by
    rintro z ⟨⟨t, ht, y, hy, rfl⟩, ⟨t', ht', y', hy', hz'⟩⟩
    by_cases ht0 : t = 0
    · exact Or.inl (by subst ht0; simp)
    by_cases ht'0 : t' = 0
    · exact Or.inl (by rw [ht'0] at hz'; simpa using hz')
    obtain rfl : t = t' := by_contra fun hneq ↦ (lt_or_gt_of_ne hneq).elim
      (fun hlt ↦ hstep hK hK' (lt_of_le_of_ne ht.1 (Ne.symm ht0)) hlt hy hy' hz')
      (fun hgt ↦ hstep hK' hK (lt_of_le_of_ne ht'.1 (Ne.symm ht'0)) hgt hy' hy hz'.symm)
    obtain rfl : y = y' := sub_eq_zero.1 ((smul_eq_zero.1 (by
      have hdiff : t • (y - y') = 0 := by
        have := congrArg (· - ((1 - t) • M.center K + t • y')) hz'
        rw [sub_self] at this
        convert this using 1
        module
      exact hdiff)).resolve_left ht0)
    exact Or.inr ⟨t, ht, y, ⟨hy, hy'⟩, rfl⟩
  refine measure_mono_null hsub <| insert_eq _ _ ▸ measure_union_null (measure_mono_null
    (singleton_subset_iff.2 (show ⟪M.center K, M.faceNormal σ⟫ = _ from rfl))
    (volume_setOf_inner_eq_zero (M.faceNormal_norm σ) ⟪M.center K, M.faceNormal σ⟫)) ?_
  obtain ⟨y₀, hy₀⟩ := M.face_nonempty σ
  have hvol := volume_cone_hyperplane (x₀ := M.center K)
    (by rw [finrank_euclideanSpace_fin]; exact M.dim_pos) (M.outNormal_norm K σ hK)
    ((M.isCompact_face σ).inter (M.isCompact_face σ'))
    (inter_subset_left.trans (face_subset_outNormal_hyperplane M hK hy₀))
    (by rw [← inner_sub_left]
        exact M.outNormal_strict_outward K σ hK _ (M.center_mem K) y₀ hy₀)
  rwa [finrank_euclideanSpace_fin, M.face_pairwise_null hne, mul_zero] at hvol

/-- The half-diamonds of cell `K` cover `closure (M.cell K)`. -/
theorem iUnion_halfDiamond_eq_closure_cell (K : M.Cell) :
    (⋃ σ ∈ M.cellFaces K, M.halfDiamond K σ) = closure (M.cell K) := by
  refine subset_antisymm
    (iUnion₂_subset fun σ hK ↦ M.halfDiamond_subset_closure_cell hK) fun z hz ↦ ?_
  by_cases hzc : z = M.center K
  · obtain ⟨σ, hσ⟩ := M.cellFaces_nonempty K
    exact mem_biUnion hσ ⟨0, ⟨le_rfl, zero_le_one⟩, (M.face_nonempty σ).some,
      (M.face_nonempty σ).some_mem, by simp [hzc]⟩
  · let S : Set ℝ := {r | 1 ≤ r ∧ M.center K + r • (z - M.center K) ∈ closure (M.cell K)}
    obtain ⟨R, hR⟩ := (M.cell_isBounded K).closure.subset_closedBall (M.center K)
    have hzn : 0 < ‖z - M.center K‖ := norm_pos_iff.2 (sub_ne_zero.2 hzc)
    have hS_comp : IsCompact S :=
      (isCompact_Icc (a := 1) (b := R / ‖z - M.center K‖ + 1)).of_isClosed_subset
      (isClosed_Ici.inter (isClosed_closure.preimage (by fun_prop))) fun r hr ↦ ⟨hr.1, by
        have hdist : r * ‖z - M.center K‖ ≤ R := by
          have := hR hr.2; rwa [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
            Real.norm_of_nonneg (by linarith [hr.1])] at this
        linarith [(le_div_iff₀ hzn).2 hdist]⟩
    obtain ⟨r₀, hr₀S, hr₀_max⟩ :=
      hS_comp.exists_isMaxOn ⟨1, le_rfl, by simpa using hz⟩ continuousOn_id
    let y := M.center K + r₀ • (z - M.center K)
    have hy_not : y ∉ M.cell K := fun hyK ↦ by
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (M.isOpen_cell K) y hyK
      set δ := ε / (2 * ‖z - M.center K‖); have hδ : 0 < δ := by positivity
      have hy₁ : M.center K + (r₀ + δ) • (z - M.center K) ∈ closure (M.cell K) :=
        subset_closure <| hball <| by
          rw [mem_ball, dist_eq_norm,
            show M.center K + (r₀ + δ) • (z - M.center K) - y = δ • (z - M.center K) by
              simp only [y]; module, norm_smul, Real.norm_of_nonneg hδ.le]
          have : δ * ‖z - M.center K‖ = ε / 2 := by
            have := hzn.ne'; dsimp [δ]; field_simp
          linarith [half_lt_self hε]
      exact absurd (hr₀_max ⟨by linarith [hr₀S.1], hy₁⟩)
        (not_le_of_gt (lt_add_of_pos_right r₀ hδ))
    have hy_fr : y ∈ frontier (M.cell K) := ⟨hr₀S.2, fun hi ↦ hy_not (interior_subset hi)⟩
    rw [M.frontier_cell_eq K] at hy_fr
    obtain ⟨σ, hK, hyσ⟩ := mem_iUnion₂.1 hy_fr
    refine mem_biUnion hK ⟨r₀⁻¹, ⟨inv_nonneg.2 (by linarith [hr₀S.1]),
      inv_le_one_of_one_le₀ hr₀S.1⟩, y, hyσ, ?_⟩
    simp only [y]
    rw [smul_add, smul_smul, inv_mul_cancel₀ (by linarith [hr₀S.1]), one_smul]; module

private lemma volume_frontier_cell_eq_zero (K : M.Cell) : volume (frontier (M.cell K)) = 0 := by
  rw [M.frontier_cell_eq K]
  exact (measure_biUnion_null_iff (M.cellFaces K).countable_toSet).2 fun σ _ ↦
    measure_mono_null (M.face_subset_hyperplane σ)
      (volume_setOf_inner_eq_zero (M.faceNormal_norm σ) (M.faceOffset σ))

/-- The half-diamond volumes of cell `K` sum to `M.cellMeasure K`:
$\sum_{\sigma \in \mathcal{E}_K} \mathrm{vol}(\Delta_{K\sigma}) = m_K$. -/
theorem sum_volume_real_halfDiamond_eq_cellMeasure (K : M.Cell) :
    ∑ σ ∈ M.cellFaces K, volume.real (M.halfDiamond K σ) = M.cellMeasure K := by
  classical
  have hvol_union : volume (⋃ σ ∈ M.cellFaces K, M.halfDiamond K σ) =
      ∑ σ ∈ M.cellFaces K, volume (M.halfDiamond K σ) := measure_biUnion_finset₀
    (fun _ hσ _ hσ' hne ↦ M.volume_inter_halfDiamond_eq_zero hσ hσ' hne)
    fun σ _ ↦ (isCompact_cone (M.center K) (M.isCompact_face σ)).measurableSet.nullMeasurableSet
  have hcl_eq : volume (closure (M.cell K)) = volume (M.cell K) := le_antisymm
    (by rw [closure_eq_interior_union_frontier, (M.isOpen_cell K).interior_eq]
        exact (measure_union_le _ _).trans (by rw [volume_frontier_cell_eq_zero M K, add_zero]))
    (measure_mono subset_closure)
  rw [M.iUnion_halfDiamond_eq_closure_cell K, hcl_eq] at hvol_union
  have hfin : ∀ σ ∈ M.cellFaces K, volume (M.halfDiamond K σ) ≠ ⊤ := fun σ _ ↦
    (isCompact_cone (M.center K) (M.isCompact_face σ)).measure_lt_top.ne
  rw [cellMeasure_def, Measure.real, hvol_union, ENNReal.toReal_sum hfin]
  rfl

/-- Diamond $\Delta_\sigma$ associated with face `σ`: union of the half-diamonds of its incident
cells. -/
@[expose]
def diamond (σ : M.Face) : Set (EuclideanSpace ℝ (Fin d)) :=
  ⋃ K ∈ M.incidentCells σ, M.halfDiamond K σ

theorem diamond_def (σ : M.Face) :
    M.diamond σ = ⋃ K ∈ M.incidentCells σ, M.halfDiamond K σ := rfl

theorem diamond_int {σ : M.Face} (hσ : σ ∈ M.intFaces) {K L : M.Cell} (hKL : K ≠ L)
    (hK : σ ∈ M.cellFaces K) (hL : σ ∈ M.cellFaces L) :
    M.diamond σ = M.halfDiamond K σ ∪ M.halfDiamond L σ := by
  classical simp [diamond, M.incidentCells_int hKL hK hL hσ]

theorem diamond_ext {σ : M.Face} (hσ : σ ∉ M.intFaces) {K : M.Cell}
    (hK : σ ∈ M.cellFaces K) : M.diamond σ = M.halfDiamond K σ := by
  simp [diamond, M.incidentCells_ext hσ hK]

theorem diamond_eq_convexHull_ext {σ : M.Face} (hσ : σ ∉ M.intFaces) {K : M.Cell}
    (hK : σ ∈ M.cellFaces K) :
    M.diamond σ = convexHull ℝ (insert (M.center K) (M.face σ)) := by
  rw [M.diamond_ext hσ hK, M.halfDiamond_eq_convexHull]

/-- When `[center K, center L] ∩ face σ ≠ ∅` on an internal face `σ = K|L`,
`M.diamond σ = convexHull ℝ (insert (M.center K) (insert (M.center L) (M.face σ)))`. -/
theorem diamond_eq_convexHull_of_inter_nonempty {σ : M.Face} (hσ : σ ∈ M.intFaces)
    {K L : M.Cell} (hKL : K ≠ L) (hK : σ ∈ M.cellFaces K) (hL : σ ∈ M.cellFaces L)
    (hinter : (segment ℝ (M.center K) (M.center L) ∩ M.face σ).Nonempty) :
    M.diamond σ = convexHull ℝ (insert (M.center K) (insert (M.center L) (M.face σ))) := by
  rw [M.diamond_int hσ hKL hK hL]
  refine subset_antisymm (union_subset
    (M.halfDiamond_eq_convexHull K σ ▸
      convexHull_mono (insert_subset_insert (subset_insert _ _)))
    (M.halfDiamond_eq_convexHull L σ ▸ convexHull_mono fun x hx ↦
      hx.elim (fun h ↦ Or.inr (Or.inl h)) (fun h ↦ Or.inr (Or.inr h)))) ?_
  obtain ⟨xσ, ⟨s₀, t₀, hs₀0, ht₀0, hst₀, hxσ_seg⟩, hxσ_face⟩ := hinter
  rw [show s₀ = 1 - t₀ by linarith] at hxσ_seg
  have ht₀_val : t₀ * M.distFace σ = M.distCellFace K σ := by
    rw [M.distCellFace_eq_inner hK hxσ_face,
      show xσ - M.center K = t₀ • (M.center L - M.center K) by rw [← hxσ_seg]; module,
      M.center_sub_center_eq_distFace_smul hσ hKL hK hL, smul_smul, real_inner_smul_left,
      real_inner_self_eq_norm_sq, M.outNormal_norm K σ hK]; ring
  have ht₀_pos : 0 < t₀ := lt_of_le_of_ne ht₀0 fun h0 ↦ by
    rw [← h0, zero_mul] at ht₀_val; linarith [M.distCellFace_pos hK]
  have ht₀_lt1 : t₀ < 1 := lt_of_le_of_ne (by linarith) fun h1 ↦ by
    rw [h1, one_mul, M.distFace_int_eq_add hσ hKL hK hL] at ht₀_val
    linarith [M.distCellFace_pos hL]
  have hbranch (A B : M.Cell) {r : ℝ} (hr : 0 < r)
      (hseg : (1 - r) • M.center A + r • M.center B = xσ) {w} (hw : w ∈ M.face σ)
      {a b c : ℝ} (_ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (habc : a + b + c = 1)
      (hle : b * (1 - r) ≤ a * r) :
      a • M.center A + b • M.center B + c • w ∈ M.halfDiamond A σ := by
    rw [M.halfDiamond_eq_convexHull, show a • M.center A + b • M.center B + c • w =
      (a - b * (1 - r) / r) • M.center A + (b / r) • xσ + c • w by
        rw [← hseg, smul_add, smul_smul, smul_smul, div_mul_cancel₀ _ hr.ne',
          show b / r * (1 - r) = b * (1 - r) / r by ring]; module]
    set p := a - b * (1 - r) / r; set q := b / r
    have hp : 0 ≤ p := sub_nonneg.2 ((div_le_iff₀ hr).2 hle)
    have hq : 0 ≤ q := div_nonneg hb hr.le
    have hpqc : p + q + c = 1 := by have := hr.ne'; dsimp [p, q]; field_simp; nlinarith
    have hS := convex_convexHull ℝ (insert (M.center A) (M.face σ))
    have hA := subset_convexHull ℝ _ (mem_insert (M.center A) (M.face σ))
    by_cases hqc : q + c = 0
    · have : p = 1 ∧ q = 0 ∧ c = 0 := ⟨by linarith, by linarith, by linarith⟩
      simp [this.1, this.2.1, this.2.2, hA]
    · have hpos : 0 < q + c := lt_of_le_of_ne (add_nonneg hq hc) (Ne.symm hqc)
      convert hS hA (hS (subset_convexHull ℝ _ (mem_insert_of_mem _ hxσ_face))
        (subset_convexHull ℝ _ (mem_insert_of_mem _ hw)) (div_nonneg hq hpos.le)
        (div_nonneg hc hpos.le) (by rw [← add_div, div_self hpos.ne'])) hp hpos.le
        (by linarith) using 1
      rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hpos.ne',
        mul_div_cancel₀ _ hpos.ne', add_assoc]
  refine (convexHull_mono (insert_subset_insert
    (M.halfDiamond_eq_convexHull L σ ▸ subset_convexHull ℝ _))).trans ?_
  rw [halfDiamond_def, convexHull_insert_eq_cone (M.center K)
    (S := cone (M.center L) (M.face σ))
    ⟨M.center L, 0, ⟨le_rfl, zero_le_one⟩, (M.face_nonempty σ).some,
      (M.face_nonempty σ).some_mem, by simp⟩ (convex_cone _ (M.face_convex σ))]
  rintro _ ⟨t₁, ht₁, _, ⟨t₂, ht₂, w, hw, rfl⟩, rfl⟩
  set α := 1 - t₁; set β := t₁ * (1 - t₂); set γ := t₁ * t₂
  rw [show (1 - t₁) • M.center K + t₁ • ((1 - t₂) • M.center L + t₂ • w) =
    α • M.center K + β • M.center L + γ • w by dsimp [α, β, γ]; module]
  have hα : 0 ≤ α := sub_nonneg.2 ht₁.2
  have hβ : 0 ≤ β := mul_nonneg ht₁.1 (sub_nonneg.2 ht₂.2)
  have hγ : 0 ≤ γ := mul_nonneg ht₁.1 ht₂.1
  rcases le_total (β * (1 - t₀)) (α * t₀) with hle | hle
  · exact Or.inl (hbranch K L ht₀_pos hxσ_seg hw hα hβ hγ (by dsimp [α, β, γ]; ring) hle)
  · rw [show α • M.center K + β • M.center L + γ • w =
      β • M.center L + α • M.center K + γ • w by abel]
    exact Or.inr (hbranch L K (sub_pos.2 ht₀_lt1)
      (by rw [sub_sub_cancel, add_comm]; exact hxσ_seg) hw hβ hα hγ
      (by dsimp [α, β, γ]; ring) (by rwa [sub_sub_cancel]))

private lemma volume_inter_halfDiamond_ne_cell_eq_zero {K L : M.Cell} {σ σ' : M.Face}
    (hKL : K ≠ L) (hK : σ ∈ M.cellFaces K) (hL : σ' ∈ M.cellFaces L) :
    volume (M.halfDiamond K σ ∩ M.halfDiamond L σ') = 0 := by
  refine measure_mono_null (t := frontier (M.cell K))
    (fun x hx ↦ ⟨M.halfDiamond_subset_closure_cell hK hx.1, fun hxK ↦ ?_⟩)
    (volume_frontier_cell_eq_zero M K)
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 (M.isOpen_cell K) x (interior_subset hxK)
  obtain ⟨y, hyL, _⟩ :=
    Metric.mem_closure_iff.1 (M.halfDiamond_subset_closure_cell hL hx.2) r hr
  exact (M.cell_pairwise_disjoint hKL).le_bot ⟨hball (by rwa [mem_ball, dist_comm]), hyL⟩

/-- Distinct diamonds have volume-null intersection. -/
theorem volume_inter_diamond_eq_zero {σ σ' : M.Face} (hne : σ ≠ σ') :
    volume (M.diamond σ ∩ M.diamond σ') = 0 := by
  simp only [diamond_def, iUnion₂_inter_iUnion₂]
  refine (measure_biUnion_null_iff (M.incidentCells σ).countable_toSet).2 fun K hK ↦
    (measure_biUnion_null_iff (M.incidentCells σ').countable_toSet).2 fun L hL ↦ ?_
  simp only [Finset.mem_coe, mem_incidentCells_iff] at hK hL
  by_cases hKL : K = L
  · subst hKL; exact M.volume_inter_halfDiamond_eq_zero hK hL hne
  · exact volume_inter_halfDiamond_ne_cell_eq_zero M hKL hK hL

/-- Exact $d$-dimensional Lebesgue measure of a diamond:
$\mathrm{vol}(\Delta_\sigma) = m_\sigma d_\sigma / d$. -/
theorem volume_real_diamond (σ : M.Face) :
    volume.real (M.diamond σ) = M.faceMeasure σ * M.distFace σ / d := by
  classical
  have hvol := measure_biUnion_finset₀ (s := M.incidentCells σ)
    (f := fun K ↦ M.halfDiamond K σ)
    (fun K hK L hL hKL ↦ volume_inter_halfDiamond_ne_cell_eq_zero M hKL
      (M.mem_incidentCells_iff.1 hK) (M.mem_incidentCells_iff.1 hL)) fun K _ ↦
    (isCompact_cone (M.center K) (M.isCompact_face σ)).measurableSet.nullMeasurableSet
  have hfin : ∀ K ∈ M.incidentCells σ, volume (M.halfDiamond K σ) ≠ ⊤ := fun K _ ↦
    (isCompact_cone (M.center K) (M.isCompact_face σ)).measure_lt_top.ne
  rw [diamond_def, Measure.real, hvol, ENNReal.toReal_sum hfin]
  have hterm : ∑ K ∈ M.incidentCells σ, (volume (M.halfDiamond K σ)).toReal =
      ∑ K ∈ M.incidentCells σ, M.faceMeasure σ * M.distCellFace K σ / d :=
    Finset.sum_congr rfl fun K hK ↦ M.volume_real_halfDiamond (M.mem_incidentCells_iff.1 hK)
  rw [hterm, ← Finset.sum_div, ← Finset.mul_sum, distFace_def]

theorem volume_real_diamond_eq_transmissivity (σ : M.Face) :
    volume.real (M.diamond σ) = M.transmissivity σ * M.distFace σ ^ 2 / d := by
  rw [M.volume_real_diamond σ, transmissivity_def]
  have : M.distFace σ ≠ 0 := (M.distFace_pos σ).ne'; field_simp

/-- Exchange of summation between cell-indexed face sums and face-indexed incident-cell sums. -/
theorem sum_cell_face_comm (g : M.Cell → M.Face → ℝ) :
    ∑ K : M.Cell, ∑ σ ∈ M.cellFaces K, g K σ =
      ∑ σ : M.Face, ∑ K ∈ M.incidentCells σ, g K σ := by
  classical
  calc ∑ K : M.Cell, ∑ σ ∈ M.cellFaces K, g K σ
      = ∑ K : M.Cell, ∑ σ : M.Face, if σ ∈ M.cellFaces K then g K σ else 0 :=
          Finset.sum_congr rfl fun K _ ↦ by rw [← Finset.sum_filter]; simp
    _ = ∑ σ : M.Face, ∑ K : M.Cell,
          if σ ∈ M.cellFaces K then g K σ else 0 := Finset.sum_comm
    _ = ∑ σ : M.Face, ∑ K ∈ M.incidentCells σ, g K σ :=
          Finset.sum_congr rfl fun σ _ ↦ by
            rw [← Finset.sum_filter]
            exact Finset.sum_congr (by ext K; simp [mem_incidentCells_iff]) fun _ _ ↦ rfl

/-- The cell measures sum to `volume.real Ω`:
`∑ K : M.Cell, M.cellMeasure K = volume.real Ω`. -/
theorem sum_cellMeasure_eq_volume_real : ∑ K : M.Cell, M.cellMeasure K = volume.real Ω := by
  have hfr : Ω ⊆ (⋃ K : M.Cell, M.cell K) ∪ ⋃ K : M.Cell, frontier (M.cell K) :=
    fun x hx ↦ by
      obtain ⟨K, hxK⟩ := mem_iUnion.1 (M.iUnion_closure_cell.symm ▸ subset_closure hx)
      exact by_cases (fun h : x ∈ M.cell K ↦ Or.inl (mem_iUnion.2 ⟨K, h⟩))
        (fun h ↦ Or.inr (mem_iUnion.2 ⟨K, hxK, fun hi ↦ h (interior_subset hi)⟩))
  have hvol : volume Ω = volume (⋃ K : M.Cell, M.cell K) :=
    le_antisymm ((measure_mono hfr).trans ((measure_union_le _ _).trans (by
      rw [measure_iUnion_null fun K ↦ volume_frontier_cell_eq_zero M K, add_zero])))
      (measure_mono (iUnion_subset M.cell_subset))
  have hsum := measure_iUnion (μ := (volume : Measure (EuclideanSpace ℝ (Fin d))))
    M.cell_pairwise_disjoint M.measurableSet_cell
  rw [tsum_fintype] at hsum; simp_rw [cellMeasure_def, Measure.real]
  rw [hvol, hsum, ENNReal.toReal_sum fun K _ ↦
    ((M.isCompact_closure_cell K).measure_lt_top.trans_le' (measure_mono subset_closure)).ne]

/-- The diamond volumes partition `volume.real Ω`:
`∑ σ : M.Face, volume.real (M.diamond σ) = volume.real Ω`. -/
theorem sum_volume_real_diamond_eq_volume_real :
    ∑ σ : M.Face, volume.real (M.diamond σ) = volume.real Ω := by
  have hdiam_sum (σ : M.Face) : volume.real (M.diamond σ) =
      ∑ K ∈ M.incidentCells σ, volume.real (M.halfDiamond K σ) := by
    rw [M.volume_real_diamond σ, distFace_def, Finset.mul_sum, Finset.sum_div]
    exact Finset.sum_congr rfl fun K hK ↦
      (M.volume_real_halfDiamond (M.mem_incidentCells_iff.1 hK)).symm
  simp_rw [hdiam_sum, ← M.sum_cell_face_comm, M.sum_volume_real_halfDiamond_eq_cellMeasure]
  exact M.sum_cellMeasure_eq_volume_real

end HalfDiamonds

end AdmissibleMesh

end PaperLib.NumericalAnalysis.TPFA
