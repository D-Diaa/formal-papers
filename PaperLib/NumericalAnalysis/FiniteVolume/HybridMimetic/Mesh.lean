module

public import PaperLib.Analysis.ConvexPolyhedronSobolev.FacetGaussGreen
public import PaperLib.NumericalAnalysis.FiniteVolume.TPFA.CartesianGrid
import PaperLib.NumericalAnalysis.FiniteVolume.TPFA.Mesh

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Geometry.Euclidean.Volume.Measure
import TauCeti.MeasureTheory.Measure.Lebesgue.OrthogonalSlices

/-!
# Polytopal Meshes with Face Barycenters, Half-Diamonds, and Gauss--Green

Formalizes $d$-dimensional general polytopal finite-volume meshes (`PolytopalMesh`) on
$\Omega \subseteq \mathbb{R}^d$ ($d \ge 1$) with interior/exterior face partition, face
barycenters, half-diamond partitions, regularity parameters, cellwise Gauss--Green divergence
identities, and a non-uniform Cartesian grid realization for Hybrid Mimetic Mixed (HMM) methods.

## Main declarations

* `PaperLib.NumericalAnalysis.HybridMimetic.PolytopalMesh`, `cellMeasure`, `faceMeasure`,
  `distCellFace`, `distFace`, `incidentCells`, `otherCell`, `faceCell`, `meshSize`, `halfDiamond`,
  `intFaceRatio`, `extRegularity`, `fullRegularity`, `IsExtRegular`, `IsRegular`.
* `PolytopalMesh.outNormal_int_neg`, `distFace_int_eq_add`, `distCellFace_pos`,
  `distCellFace_lt_diam`, `dist_faceCenter_center_le_diam`, `volume_frontier_cell_eq_zero`,
  `volume_real_halfDiamond`, `volume_inter_halfDiamond_eq_zero`,
  `iUnion_halfDiamond_eq_closure_cell`, `ae_eq_iUnion_halfDiamond`, `ae_eq_iUnion_cell`,
  `sum_volume_real_halfDiamond_eq_cellMeasure`, `sum_faceMeasure_mul_distCellFace_eq`,
  `sum_cell_face_comm`, `sum_cellMeasure_eq_volume_real`, `setIntegral_cell_trace_fderiv`,
  `setIntegral_cell_fderiv_apply`, `integral_face_inner_sub_center`.
* `PolytopalMesh.IsRegular.pos`, `IsRegular.distCellFace_div_le`,
  `IsRegular.diam_div_distCellFace_le`, `IsRegular.card_cellFaces_le`,
  `IsRegular.diam_le_mul_distCellFace`, `extRegularity_le_fullRegularity`.
* `PaperLib.NumericalAnalysis.HybridMimetic.gridFaceCenter`,
  `PaperLib.NumericalAnalysis.HybridMimetic.toHybridPolytopalMesh`,
  `PaperLib.NumericalAnalysis.HybridMimetic.exists_nontrivial_polytopalMesh_2D`.
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Metric Module Set TauCeti TopologicalSpace
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace PaperLib.NumericalAnalysis.HybridMimetic

/-! ### 1. Polytopal Finite-Volume Mesh with Face Barycenters -/

/-- A $d$-dimensional polytopal finite-volume mesh on $\Omega \subseteq \mathbb{R}^d$ ($d \ge 1$)
with interior/exterior face partition and exact face barycenters, without mesh orthogonality
assumptions. -/
@[ext]
structure PolytopalMesh (d : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin d))) where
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
  /-- Finite set of exterior (boundary) faces. -/
  extFaces : Finset Face
  /-- Internal and exterior faces are disjoint. -/
  disjoint_int_ext : Disjoint intFaces extFaces
  /-- Internal and exterior faces partition all faces. -/
  faces_partition : (intFaces : Set Face) ∪ extFaces = univ
  /-- Each internal face separates two distinct cells along
  `closure (cell K) ∩ closure (cell L)`. -/
  intFaces_spec : ∀ σ ∈ intFaces, ∃ K L : Cell, K ≠ L ∧
    (∀ M : Cell, σ ∈ cellFaces M ↔ M = K ∨ M = L) ∧
      closure (cell K) ∩ closure (cell L) = face σ
  /-- Two distinct closed cells meet either in an internal face or in a `μHE[d - 1]`-null set. -/
  inter_closure_cells_eq_or_null : ∀ K L : Cell, K ≠ L →
    (∃ σ ∈ intFaces, closure (cell K) ∩ closure (cell L) = face σ) ∨
    μHE[d - 1] (closure (cell K) ∩ closure (cell L)) = 0
  /-- Each exterior face belongs to a unique cell and lies in `frontier Ω`. -/
  extFaces_spec : ∀ σ ∈ extFaces, (∃! K : Cell, σ ∈ cellFaces K) ∧ face σ ⊆ frontier Ω
  /-- Exterior faces cover `frontier Ω`. -/
  iUnion_extFaces : (⋃ σ ∈ extFaces, face σ) = frontier Ω
  /-- Cell center `x_K ∈ cell K`. -/
  center : Cell → EuclideanSpace ℝ (Fin d)
  /-- Cell centers are pairwise distinct. -/
  center_injective : Function.Injective center
  /-- Every cell center lies strictly inside its cell. -/
  center_mem : ∀ K, center K ∈ cell K
  /-- Face barycenter `x̄_σ ∈ face σ`. -/
  faceCenter : Face → EuclideanSpace ℝ (Fin d)
  /-- Every face barycenter lies on its face. -/
  faceCenter_mem : ∀ σ, faceCenter σ ∈ face σ
  /-- Exact `(d - 1)`-dimensional Hausdorff barycenter identity on every face. -/
  faceCenter_barycenter : ∀ σ,
    ∫ y in face σ, y ∂μHE[d - 1] = (μHE[d - 1] (face σ)).toReal • faceCenter σ

namespace PolytopalMesh

section BasicAPI

variable {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))} (M : PolytopalMesh d Ω)

/-- Canonical `Fintype` instance on `M.Cell`. -/
instance instFintypeCell : Fintype M.Cell := M.cellFintype
/-- Canonical `Fintype` instance on `M.Face`. -/
instance instFintypeFace : Fintype M.Face := M.faceFintype
/-- Canonical `Nonempty` instance on `M.Cell`. -/
instance instNonemptyCell : Nonempty M.Cell := M.cellNonempty

theorem isOpen_cell (K : M.Cell) : IsOpen (M.cell K) :=
  let ⟨_, _, ν, c, _, _, hK⟩ := M.cell_polyhedral K; hK ▸ isOpen_openPolyhedron ν c
theorem convex_cell (K : M.Cell) : Convex ℝ (M.cell K) :=
  let ⟨_, _, ν, c, _, _, hK⟩ := M.cell_polyhedral K; hK ▸ convex_openPolyhedron ν c
theorem measurableSet_cell (K : M.Cell) : MeasurableSet (M.cell K) :=
  (M.isOpen_cell K).measurableSet
theorem isCompact_closure_cell (K : M.Cell) : IsCompact (closure (M.cell K)) :=
  (M.cell_isBounded K).isCompact_closure
theorem isCompact_face (σ : M.Face) : IsCompact (M.face σ) :=
  Metric.isCompact_of_isClosed_isBounded (M.face_isClosed σ) (M.face_isBounded σ)
theorem measurableSet_face (σ : M.Face) : MeasurableSet (M.face σ) :=
  (M.face_isClosed σ).measurableSet
theorem face_nonempty (σ : M.Face) : (M.face σ).Nonempty := by
  by_contra h; rw [Set.not_nonempty_iff_eq_empty] at h
  have hpos := M.face_hausdorff_pos σ; simp [h] at hpos

private lemma not_isBounded_univ (hd : 0 < d) :
    ¬ Bornology.IsBounded (univ : Set (EuclideanSpace ℝ (Fin d))) := fun h ↦ by
  obtain ⟨R, hR⟩ := h.subset_closedBall 0
  have h0R : 0 ≤ R := by simpa [mem_closedBall_zero_iff] using hR (a := 0) (mem_univ 0)
  have hmem := hR (a := (R + 1) • EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ)) (mem_univ _)
  rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by linarith),
    PiLp.norm_single, norm_one, mul_one] at hmem; linarith

theorem cellFaces_nonempty (K : M.Cell) : (M.cellFaces K).Nonempty := by
  by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h
  rcases isClopen_iff.1 ⟨frontier_subset_iff_isClosed.1 (by simp [M.frontier_cell_eq K, h]),
      M.isOpen_cell K⟩ with hempty | huniv
  · exact (M.cell_nonempty K).ne_empty hempty
  · exact not_isBounded_univ M.dim_pos (huniv ▸ M.cell_isBounded K)

/-- Every polytopal mesh has at least one exterior boundary face. -/
theorem extFaces_nonempty : M.extFaces.Nonempty := by
  by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h
  have hfr : frontier Ω = ∅ := by simpa [h] using M.iUnion_extFaces.symm
  have hcl_open : IsOpen (closure Ω) := by
    have hsub : closure Ω ⊆ interior Ω := fun x hx ↦ by_contra fun hni ↦
      (Set.eq_empty_iff_forall_notMem.1 hfr x) ⟨hx, hni⟩
    rw [subset_antisymm hsub (interior_subset.trans subset_closure)]; exact isOpen_interior
  rcases isClopen_iff.1 ⟨isClosed_closure, hcl_open⟩ with hempty | huniv
  · obtain ⟨K⟩ := M.cellNonempty; obtain ⟨x, hx⟩ := M.cell_nonempty K
    exact Set.eq_empty_iff_forall_notMem.1 hempty x (subset_closure (M.cell_subset K hx))
  · exact not_isBounded_univ M.dim_pos (huniv ▸
      (M.iUnion_closure_cell ▸ isCompact_iUnion fun K ↦ M.isCompact_closure_cell K).isBounded)

/-- Canonical `Nonempty` instance on `M.Face`. -/
instance instNonemptyFace : Nonempty M.Face := ⟨M.extFaces_nonempty.choose⟩

/-- Lebesgue measure $m_K = \mathrm{vol}(K)$ of cell `K`. -/
@[expose] def cellMeasure (K : M.Cell) : ℝ := volume.real (M.cell K)
theorem cellMeasure_def (K : M.Cell) : M.cellMeasure K = volume.real (M.cell K) := rfl
@[simp] theorem cellMeasure_pos (K : M.Cell) : 0 < M.cellMeasure K :=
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
@[expose] def faceMeasure (σ : M.Face) : ℝ := (μHE[d - 1]).real (M.face σ)
theorem faceMeasure_def (σ : M.Face) : M.faceMeasure σ = (μHE[d - 1]).real (M.face σ) := rfl
@[simp] theorem faceMeasure_pos (σ : M.Face) : 0 < M.faceMeasure σ :=
  ENNReal.toReal_pos (M.face_hausdorff_pos σ).ne' (M.euclideanHausdorffMeasure_face_lt_top σ).ne

theorem mem_int_or_ext (σ : M.Face) : σ ∈ M.intFaces ∨ σ ∈ M.extFaces := by
  have hmem : σ ∈ ((M.intFaces : Set M.Face) ∪ M.extFaces) := by rw [M.faces_partition]; trivial
  exact hmem
theorem not_mem_intFaces_of_ext {σ : M.Face} (hσ : σ ∈ M.extFaces) : σ ∉ M.intFaces :=
  Finset.disjoint_right.1 M.disjoint_int_ext hσ
theorem not_mem_extFaces_of_int {σ : M.Face} (hσ : σ ∈ M.intFaces) : σ ∉ M.extFaces :=
  Finset.disjoint_left.1 M.disjoint_int_ext hσ
@[simp, grind =] theorem not_mem_intFaces_iff {σ : M.Face} : σ ∉ M.intFaces ↔ σ ∈ M.extFaces :=
  ⟨fun h ↦ (M.mem_int_or_ext σ).resolve_left h, M.not_mem_intFaces_of_ext⟩
@[simp, grind =] theorem not_mem_extFaces_iff {σ : M.Face} : σ ∉ M.extFaces ↔ σ ∈ M.intFaces :=
  ⟨fun h ↦ (M.mem_int_or_ext σ).resolve_right h, M.not_mem_extFaces_of_int⟩

/-- The finite set of cells incident to face `σ`. -/
@[expose] def incidentCells (σ : M.Face) : Finset M.Cell :=
  @Finset.filter M.Cell (fun K ↦ σ ∈ M.cellFaces K) (Classical.decPred _) Finset.univ
theorem incidentCells_def (σ : M.Face) : M.incidentCells σ =
    @Finset.filter M.Cell (fun K ↦ σ ∈ M.cellFaces K) (Classical.decPred _) Finset.univ := rfl
@[simp, grind =] theorem mem_incidentCells_iff {σ : M.Face} {K : M.Cell} :
    K ∈ M.incidentCells σ ↔ σ ∈ M.cellFaces K := by classical simp [incidentCells]
theorem incidentCells_nonempty (σ : M.Face) : (M.incidentCells σ).Nonempty :=
  let ⟨K, hK⟩ := mem_iUnion.1 (M.iUnion_cellFaces.symm ▸ mem_univ σ)
  ⟨K, M.mem_incidentCells_iff.2 hK⟩

/-- A canonical cell incident to face `σ`. -/
@[expose] def faceCell (σ : M.Face) : M.Cell := (M.incidentCells_nonempty σ).choose
theorem faceCell_def (σ : M.Face) : M.faceCell σ = (M.incidentCells_nonempty σ).choose := rfl
theorem faceCell_mem_incidentCells (σ : M.Face) : M.faceCell σ ∈ M.incidentCells σ :=
  (M.incidentCells_nonempty σ).choose_spec
@[simp] theorem mem_cellFaces_faceCell (σ : M.Face) : σ ∈ M.cellFaces (M.faceCell σ) :=
  M.mem_incidentCells_iff.1 (M.faceCell_mem_incidentCells σ)
theorem faceCell_eq_of_mem_extFaces {σ : M.Face} (hσ : σ ∈ M.extFaces) {K : M.Cell}
    (hK : σ ∈ M.cellFaces K) : M.faceCell σ = K :=
  let ⟨⟨_, _, hu⟩, _⟩ := M.extFaces_spec σ hσ
  (hu _ (M.mem_cellFaces_faceCell σ)).trans (hu K hK).symm
theorem otherCell_of_mem_intFaces {σ : M.Face} (hσ : σ ∈ M.intFaces) {K : M.Cell}
    (hK : σ ∈ M.cellFaces K) : ∃ L : M.Cell, K ≠ L ∧ σ ∈ M.cellFaces L := by
  obtain ⟨K', L', hne', hiff, -⟩ := M.intFaces_spec σ hσ
  rcases (hiff K).1 hK with rfl | rfl
  · exact ⟨L', hne', (hiff L').2 (Or.inr rfl)⟩
  · exact ⟨K', hne'.symm, (hiff K').2 (Or.inl rfl)⟩

/-- On an internal face `σ` incident to `K`, `M.otherCell σ K` returns the opposite cell sharing
`σ`; on an exterior face (or non-incident cell), it returns `K`. -/
@[expose] def otherCell (σ : M.Face) (K : M.Cell) : M.Cell :=
  @dite M.Cell (∃ L : M.Cell, L ≠ K ∧ σ ∈ M.cellFaces L) (Classical.dec _)
    (fun h ↦ h.choose) (fun _ ↦ K)
theorem otherCell_def (σ : M.Face) (K : M.Cell) : M.otherCell σ K =
    @dite M.Cell (∃ L : M.Cell, L ≠ K ∧ σ ∈ M.cellFaces L) (Classical.dec _)
      (fun h ↦ h.choose) (fun _ ↦ K) := rfl
theorem otherCell_int {σ : M.Face} (hσ : σ ∈ M.intFaces) {K L : M.Cell} (hKL : K ≠ L)
    (hK : σ ∈ M.cellFaces K) (hL : σ ∈ M.cellFaces L) : M.otherCell σ K = L := by
  have hex : ∃ L' : M.Cell, L' ≠ K ∧ σ ∈ M.cellFaces L' := ⟨L, hKL.symm, hL⟩
  rw [otherCell_def, dite_eq_left hex]; obtain ⟨_, _, _, hiff, -⟩ := M.intFaces_spec σ hσ
  rcases (hiff K).1 hK with rfl | rfl <;> rcases (hiff L).1 hL with rfl | rfl <;>
    rcases (hiff _).1 hex.choose_spec.2 with hC | hC <;>
    first | exact absurd rfl hKL | exact absurd hC hex.choose_spec.1 | exact hC
theorem otherCell_ne {σ : M.Face} (hσ : σ ∈ M.intFaces) {K : M.Cell} (hK : σ ∈ M.cellFaces K) :
    M.otherCell σ K ≠ K :=
  let ⟨_L, hKL, hL⟩ := M.otherCell_of_mem_intFaces hσ hK
  (M.otherCell_int hσ hKL hK hL).symm ▸ hKL.symm
@[simp] theorem mem_cellFaces_otherCell {σ : M.Face} (hσ : σ ∈ M.intFaces) {K : M.Cell}
    (hK : σ ∈ M.cellFaces K) : σ ∈ M.cellFaces (M.otherCell σ K) :=
  let ⟨_L, hKL, hL⟩ := M.otherCell_of_mem_intFaces hσ hK
  (M.otherCell_int hσ hKL hK hL).symm ▸ hL
@[simp, grind =] theorem otherCell_otherCell {σ : M.Face} (hσ : σ ∈ M.intFaces) {K : M.Cell}
    (hK : σ ∈ M.cellFaces K) : M.otherCell σ (M.otherCell σ K) = K :=
  M.otherCell_int hσ (M.otherCell_ne hσ hK) (M.mem_cellFaces_otherCell hσ hK) hK
@[simp, grind =] theorem otherCell_self_of_ext {σ : M.Face} (hσ : σ ∈ M.extFaces) {K : M.Cell}
    (hK : σ ∈ M.cellFaces K) : M.otherCell σ K = K := by
  have hno : ¬ ∃ L : M.Cell, L ≠ K ∧ σ ∈ M.cellFaces L := fun ⟨L, hLK, hL⟩ ↦ by
    obtain ⟨⟨_, _, hu⟩, -⟩ := M.extFaces_spec σ hσ; exact hLK ((hu L hL).trans (hu K hK).symm)
  rw [otherCell_def, dite_eq_right hno]
theorem incidentCells_int {σ : M.Face} {K L : M.Cell} (hKL : K ≠ L)
    (hK : σ ∈ M.cellFaces K) (hL : σ ∈ M.cellFaces L) (hσ : σ ∈ M.intFaces) :
    M.incidentCells σ = by classical exact {K, L} := by
  classical obtain ⟨_, _, _, hiff, -⟩ := M.intFaces_spec σ hσ
  ext M'; simp only [mem_incidentCells_iff, Finset.mem_insert, Finset.mem_singleton, hiff M']
  rcases (hiff K).1 hK with rfl | rfl <;> rcases (hiff L).1 hL with rfl | rfl <;>
    first | exact absurd rfl hKL | rfl | exact or_comm
@[simp, grind =] theorem incidentCells_ext_eq {σ : M.Face} (hσ : σ ∈ M.extFaces) :
    M.incidentCells σ = {M.faceCell σ} := by
  classical ext M'; simp only [mem_incidentCells_iff, Finset.mem_singleton]
  exact ⟨fun hM' ↦ (M.faceCell_eq_of_mem_extFaces hσ hM').symm,
    fun h ↦ h ▸ M.mem_cellFaces_faceCell σ⟩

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
  obtain ⟨i, hyi⟩ := mem_iUnion.1
    (((frontier_openPolyhedron_eq_iUnion_openPolyhedronFacet_union_ridgeLocus ν c).subset
      (hcell ▸ M.frontier_cell_eq K ▸ mem_biUnion hK hy_face)).resolve_right hy_nr)
  obtain ⟨δ, hδ, hball, -⟩ := exists_ball_inter_openPolyhedron_eq_halfSpace hν c hyi
  have hνi : ν i = M.outNormal K σ := halfSpace_normal_eq_of_ball_subset
    (M.outNormal_norm K σ hK) (hν i) rfl hyi.2.1 hδ fun z hz ↦ sub_pos.1 <| by
      simpa [inner_sub_left] using M.outNormal_strict_outward K σ hK z
        (hcell.symm ▸ (hball.symm.subset hz).1) y hy_face
  refine ⟨i, hνi.symm, fun z hz ↦ ⟨hcell ▸ M.frontier_cell_eq K ▸ mem_biUnion hK hz, ?_⟩⟩
  rw [mem_polyhedronHyperplane_iff, hνi, show c i = ⟪y, M.outNormal K σ⟫ by rw [← hyi.2.1, hνi]]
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
    have hopen {ι : Type} [Fintype ι] {ν : ι → EuclideanSpace ℝ (Fin d)} {c : ι → ℝ} {k : ι}
        (hf : y ∈ polyhedronFacet ν c k) (hnr : y ∉ polyhedronRidgeLocus ν c) :
        y ∈ openPolyhedronFacet ν c k := ⟨hf.1, hf.2, fun l hlk ↦ lt_of_le_of_ne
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
        Real.norm_of_nonneg (by positivity), hν, mul_one]; exact (half_lt_self hδ).trans_le hle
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

/-! ### 2. Distances, Mesh Size, and Regularity Parameters -/

section GeometryAndRegularity

variable {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))} (M : PolytopalMesh d Ω)

/-- Orthogonal distance $d_{K\sigma} = \mathrm{dist}(x_K, H_\sigma)$ from `M.center K`
to the hyperplane supporting `M.face σ`. -/
@[expose] def distCellFace (K : M.Cell) (σ : M.Face) : ℝ :=
  |M.faceOffset σ - ⟪M.center K, M.faceNormal σ⟫|
theorem distCellFace_def (K : M.Cell) (σ : M.Face) :
    M.distCellFace K σ = |M.faceOffset σ - ⟪M.center K, M.faceNormal σ⟫| := rfl
theorem distCellFace_eq_inner {K : M.Cell} {σ : M.Face} (hK : σ ∈ M.cellFaces K)
    {y : EuclideanSpace ℝ (Fin d)} (hy : y ∈ M.face σ) :
    M.distCellFace K σ = ⟪y - M.center K, M.outNormal K σ⟫ := by
  have hy_off := M.face_subset_hyperplane σ hy
  have hpos := M.outNormal_strict_outward K σ hK (M.center K) (M.center_mem K) y hy
  rw [distCellFace_def]; rcases M.outNormal_parallel K σ hK with h | h
  · simp only [h, inner_sub_left, hy_off.out] at hpos ⊢; rw [abs_of_pos hpos]
  · simp only [h, inner_neg_right, inner_sub_left, hy_off.out] at hpos ⊢
    rw [abs_of_neg (by linarith)]
@[simp, grind =] theorem inner_faceCenter_sub_center_outNormal {K : M.Cell} {σ : M.Face}
    (hK : σ ∈ M.cellFaces K) :
    ⟪M.faceCenter σ - M.center K, M.outNormal K σ⟫ = M.distCellFace K σ :=
  (M.distCellFace_eq_inner hK (M.faceCenter_mem σ)).symm
/-- For `σ ∈ M.cellFaces K`, `0 < M.distCellFace K σ`. -/
theorem distCellFace_pos {K : M.Cell} {σ : M.Face} (hK : σ ∈ M.cellFaces K) :
    0 < M.distCellFace K σ :=
  let ⟨y, hy⟩ := M.face_nonempty σ
  M.distCellFace_eq_inner hK hy ▸
    M.outNormal_strict_outward K σ hK (M.center K) (M.center_mem K) y hy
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
        M.outNormal_norm K σ hK]; ring, ← dist_eq_norm, dist_comm] at hle; linarith
/-- For `σ ∈ M.cellFaces K`, `dist (M.faceCenter σ) (M.center K) ≤ Metric.diam (M.cell K)`. -/
theorem dist_faceCenter_center_le_diam {K : M.Cell} {σ : M.Face} (hK : σ ∈ M.cellFaces K) :
    dist (M.faceCenter σ) (M.center K) ≤ Metric.diam (M.cell K) := by
  rw [← Metric.diam_closure (s := M.cell K)]
  exact Metric.dist_le_diam_of_mem (M.cell_isBounded K).closure
    (frontier_subset_closure (M.frontier_cell_eq K ▸ mem_biUnion hK (M.faceCenter_mem σ)))
    (subset_closure (M.center_mem K))
theorem norm_faceCenter_sub_center_le_diam {K : M.Cell} {σ : M.Face} (hK : σ ∈ M.cellFaces K) :
    ‖M.faceCenter σ - M.center K‖ ≤ Metric.diam (M.cell K) :=
  dist_eq_norm (M.faceCenter σ) (M.center K) ▸ M.dist_faceCenter_center_le_diam hK

/-- Face distance $d_\sigma = \sum_{K : \sigma \in \mathcal{E}_K} d_{K\sigma}$. -/
@[expose] def distFace (σ : M.Face) : ℝ := ∑ K ∈ M.incidentCells σ, M.distCellFace K σ
theorem distFace_def (σ : M.Face) :
    M.distFace σ = ∑ K ∈ M.incidentCells σ, M.distCellFace K σ := rfl
/-- On an internal face `σ` separating `K ≠ L`,
`M.distFace σ = M.distCellFace K σ + M.distCellFace L σ`. -/
theorem distFace_int_eq_add {σ : M.Face} (hσ : σ ∈ M.intFaces) {K L : M.Cell} (hKL : K ≠ L)
    (hK : σ ∈ M.cellFaces K) (hL : σ ∈ M.cellFaces L) :
    M.distFace σ = M.distCellFace K σ + M.distCellFace L σ := by
  classical rw [distFace_def, M.incidentCells_int hKL hK hL hσ, Finset.sum_pair hKL]
@[simp, grind =] theorem distFace_ext_eq {σ : M.Face} (hσ : σ ∈ M.extFaces) :
    M.distFace σ = M.distCellFace (M.faceCell σ) σ := by
  rw [distFace_def, M.incidentCells_ext_eq hσ, Finset.sum_singleton]
@[simp] theorem distFace_pos (σ : M.Face) : 0 < M.distFace σ := by
  rcases M.mem_int_or_ext σ with hσ | hσ
  · obtain ⟨K, L, hKL, hiff, -⟩ := M.intFaces_spec σ hσ
    have hK := (hiff K).2 (Or.inl rfl); have hL := (hiff L).2 (Or.inr rfl)
    rw [M.distFace_int_eq_add hσ hKL hK hL]
    exact add_pos (M.distCellFace_pos hK) (M.distCellFace_pos hL)
  · rw [M.distFace_ext_eq hσ]; exact M.distCellFace_pos (M.mem_cellFaces_faceCell σ)

/-- Global mesh size $h_{\mathcal{T}} = \max_{K \in \mathcal{M}} \mathrm{diam}(K)$. -/
@[expose] def meshSize : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun K : M.Cell ↦ Metric.diam (M.cell K)
theorem meshSize_def : M.meshSize =
    Finset.univ.sup' Finset.univ_nonempty fun K : M.Cell ↦ Metric.diam (M.cell K) := rfl
theorem diam_cell_le_meshSize (K : M.Cell) : Metric.diam (M.cell K) ≤ M.meshSize :=
  Finset.le_sup' (fun C : M.Cell ↦ Metric.diam (M.cell C)) (Finset.mem_univ K)
@[simp] theorem meshSize_pos : 0 < M.meshSize :=
  let ⟨K⟩ := M.cellNonempty; let ⟨_, hσ⟩ := M.cellFaces_nonempty K
  ((M.distCellFace_pos hσ).trans (M.distCellFace_lt_diam hσ)).trans_le (M.diam_cell_le_meshSize K)
@[grind =] theorem meshSize_le_iff {h : ℝ} :
    M.meshSize ≤ h ↔ ∀ K : M.Cell, Metric.diam (M.cell K) ≤ h := by simp [meshSize_def]
theorem distFace_le_two_mul_meshSize (σ : M.Face) : M.distFace σ ≤ 2 * M.meshSize := by
  rcases M.mem_int_or_ext σ with hσ | hσ
  · obtain ⟨K, L, hKL, hiff, -⟩ := M.intFaces_spec σ hσ
    have hK := (hiff K).2 (Or.inl rfl); have hL := (hiff L).2 (Or.inr rfl)
    rw [M.distFace_int_eq_add hσ hKL hK hL]; linarith [M.distCellFace_lt_diam hK,
      M.distCellFace_lt_diam hL, M.diam_cell_le_meshSize K, M.diam_cell_le_meshSize L]
  · rw [M.distFace_ext_eq hσ]; linarith [M.distCellFace_lt_diam (M.mem_cellFaces_faceCell σ),
      M.diam_cell_le_meshSize (M.faceCell σ), M.meshSize_pos]

/-- Symmetric interior face orthogonal-distance ratio `max (d_{Kσ}/d_{Lσ}) (d_{Lσ}/d_{Kσ})`
(equals `1` on exterior faces). -/
@[expose] def intFaceRatio (σ : M.Face) : ℝ :=
  @ite ℝ (σ ∈ M.intFaces) (Classical.dec _) (let K := M.faceCell σ; let L := M.otherCell σ K
    max (M.distCellFace K σ / M.distCellFace L σ) (M.distCellFace L σ / M.distCellFace K σ)) 1
theorem intFaceRatio_def (σ : M.Face) : M.intFaceRatio σ =
    @ite ℝ (σ ∈ M.intFaces) (Classical.dec _) (let K := M.faceCell σ; let L := M.otherCell σ K
      max (M.distCellFace K σ / M.distCellFace L σ) (M.distCellFace L σ / M.distCellFace K σ)) 1 :=
  rfl
@[simp, grind =] theorem intFaceRatio_ext_eq {σ : M.Face} (hσ : σ ∈ M.extFaces) :
    M.intFaceRatio σ = 1 := by
  classical rw [intFaceRatio_def, ite_eq_right (M.not_mem_intFaces_of_ext hσ)]
theorem intFaceRatio_int_eq {σ : M.Face} (hσ : σ ∈ M.intFaces) {K L : M.Cell} (hKL : K ≠ L)
    (hK : σ ∈ M.cellFaces K) (hL : σ ∈ M.cellFaces L) :
    M.intFaceRatio σ = max (M.distCellFace K σ / M.distCellFace L σ)
      (M.distCellFace L σ / M.distCellFace K σ) := by
  classical rw [intFaceRatio_def, ite_eq_left hσ]; obtain ⟨_, _, _, hiff, -⟩ := M.intFaces_spec σ hσ
  have hmem : M.faceCell σ = K ∨ M.faceCell σ = L := by
    have hfc := (hiff _).1 (M.mem_cellFaces_faceCell σ)
    rcases (hiff K).1 hK with rfl | rfl <;> rcases (hiff L).1 hL with rfl | rfl <;>
      first | exact absurd rfl hKL | exact hfc | exact hfc.symm
  rcases hmem with hfc | hfc
  · dsimp only; rw [hfc, M.otherCell_int hσ hKL hK hL]
  · dsimp only; rw [hfc, M.otherCell_int hσ hKL.symm hL hK, max_comm]
theorem distCellFace_div_le_intFaceRatio {σ : M.Face} {K L : M.Cell}
    (hK : σ ∈ M.cellFaces K) (hL : σ ∈ M.cellFaces L) :
    M.distCellFace K σ / M.distCellFace L σ ≤ M.intFaceRatio σ := by
  rcases M.mem_int_or_ext σ with hσ | hσ
  · by_cases hKL : K = L
    · subst hKL; rw [div_self (M.distCellFace_pos hK).ne']
      obtain ⟨A, B, hAB, hiff, -⟩ := M.intFaces_spec σ hσ
      have hA := (hiff A).2 (Or.inl rfl); have hB := (hiff B).2 (Or.inr rfl)
      rw [M.intFaceRatio_int_eq hσ hAB hA hB]
      exact (le_total (M.distCellFace A σ) (M.distCellFace B σ)).elim
        (fun hle ↦ ((one_le_div (M.distCellFace_pos hA)).2 hle).trans (le_max_right _ _))
        (fun hle ↦ ((one_le_div (M.distCellFace_pos hB)).2 hle).trans (le_max_left _ _))
    · rw [M.intFaceRatio_int_eq hσ hKL hK hL]; exact le_max_left _ _
  · rw [M.intFaceRatio_ext_eq hσ, ← M.faceCell_eq_of_mem_extFaces hσ hK,
      ← M.faceCell_eq_of_mem_extFaces hσ hL,
      div_self (M.distCellFace_pos (M.mem_cellFaces_faceCell σ)).ne']
@[grind =] theorem intFaceRatio_le_iff {σ : M.Face} {θ : ℝ} :
    M.intFaceRatio σ ≤ θ ↔ ∀ K L : M.Cell, σ ∈ M.cellFaces K → σ ∈ M.cellFaces L →
      M.distCellFace K σ / M.distCellFace L σ ≤ θ := by
  classical
  refine ⟨fun h K L hK hL ↦ (M.distCellFace_div_le_intFaceRatio hK hL).trans h, fun h ↦ ?_⟩
  have hK := M.mem_cellFaces_faceCell σ
  rcases M.mem_int_or_ext σ with hσ | hσ
  · rw [intFaceRatio_def, ite_eq_left hσ]; have hL := M.mem_cellFaces_otherCell hσ hK
    exact max_le (h _ _ hK hL) (h _ _ hL hK)
  · rw [M.intFaceRatio_ext_eq hσ]
    simpa [div_self (M.distCellFace_pos hK).ne'] using h (M.faceCell σ) (M.faceCell σ) hK hK

/-- Exterior mesh regularity parameter
$\mathrm{reg}_{\mathrm{ext}}(\mathcal{T}) = \max\bigl(\max_{\sigma \in \mathcal{E}_{\mathrm{int}}}
\frac{d_{K\sigma}}{d_{L\sigma}}, \; \max_{\sigma \in \mathcal{E}_{\mathrm{ext}}}
\frac{\mathrm{diam}(K)}{d_{K\sigma}}, \; \max_{K \in \mathcal{M}} \#\mathcal{E}_K\bigr)$. -/
@[expose] def extRegularity : ℝ :=
  max ((Finset.univ : Finset M.Face).sup' Finset.univ_nonempty M.intFaceRatio)
    (max (M.extFaces.sup' M.extFaces_nonempty fun σ ↦
        Metric.diam (M.cell (M.faceCell σ)) / M.distCellFace (M.faceCell σ) σ)
      ((Finset.univ : Finset M.Cell).sup' Finset.univ_nonempty fun K ↦
        ((M.cellFaces K).card : ℝ)))
theorem extRegularity_def : M.extRegularity =
    max ((Finset.univ : Finset M.Face).sup' Finset.univ_nonempty M.intFaceRatio)
      (max (M.extFaces.sup' M.extFaces_nonempty fun σ ↦
          Metric.diam (M.cell (M.faceCell σ)) / M.distCellFace (M.faceCell σ) σ)
        ((Finset.univ : Finset M.Cell).sup' Finset.univ_nonempty fun K ↦
          ((M.cellFaces K).card : ℝ))) := rfl

/-- Full (interior-and-exterior) mesh regularity parameter
$\mathrm{reg}_{\mathrm{full}}(\mathcal{T}) = \max\bigl(\max_{\sigma \in \mathcal{E}_{\mathrm{int}}}
\frac{d_{K\sigma}}{d_{L\sigma}}, \; \max_{K \in \mathcal{M}} \max_{\sigma \in \mathcal{E}_K}
\frac{\mathrm{diam}(K)}{d_{K\sigma}}, \; \max_{K \in \mathcal{M}} \#\mathcal{E}_K\bigr)$. -/
@[expose] def fullRegularity : ℝ :=
  max ((Finset.univ : Finset M.Face).sup' Finset.univ_nonempty M.intFaceRatio)
    (max ((Finset.univ : Finset M.Cell).sup' Finset.univ_nonempty fun K ↦
        (M.cellFaces K).sup' (M.cellFaces_nonempty K) fun σ ↦
          Metric.diam (M.cell K) / M.distCellFace K σ)
      ((Finset.univ : Finset M.Cell).sup' Finset.univ_nonempty fun K ↦
        ((M.cellFaces K).card : ℝ)))
theorem fullRegularity_def : M.fullRegularity =
    max ((Finset.univ : Finset M.Face).sup' Finset.univ_nonempty M.intFaceRatio)
      (max ((Finset.univ : Finset M.Cell).sup' Finset.univ_nonempty fun K ↦
          (M.cellFaces K).sup' (M.cellFaces_nonempty K) fun σ ↦
            Metric.diam (M.cell K) / M.distCellFace K σ)
        ((Finset.univ : Finset M.Cell).sup' Finset.univ_nonempty fun K ↦
          ((M.cellFaces K).card : ℝ))) := rfl

/-- Exterior regularity is bounded above by full regularity:
`M.extRegularity ≤ M.fullRegularity`. -/
theorem extRegularity_le_fullRegularity : M.extRegularity ≤ M.fullRegularity := by
  refine max_le (le_max_left _ _) (max_le (le_trans (Finset.sup'_le _ _ fun σ _ ↦ ?_)
    (le_trans (le_max_left _ _) (le_max_right _ _)))
    (le_trans (le_max_right _ _) (le_max_right _ _)))
  exact le_trans (Finset.le_sup' (fun τ ↦ Metric.diam (M.cell (M.faceCell σ)) /
      M.distCellFace (M.faceCell σ) τ) (M.mem_cellFaces_faceCell σ))
    (Finset.le_sup' (fun K ↦ (M.cellFaces K).sup' (M.cellFaces_nonempty K) fun τ ↦
      Metric.diam (M.cell K) / M.distCellFace K τ) (Finset.mem_univ (M.faceCell σ)))

theorem one_lt_extRegularity : 1 < M.extRegularity := by
  obtain ⟨σ, hσ⟩ := M.extFaces_nonempty; have hfc := M.mem_cellFaces_faceCell σ
  exact ((one_lt_div (M.distCellFace_pos hfc)).2 (M.distCellFace_lt_diam hfc)).trans_le <|
    (Finset.le_sup' (fun τ ↦ Metric.diam (M.cell (M.faceCell τ)) /
      M.distCellFace (M.faceCell τ) τ) hσ).trans <| (le_max_left _ _).trans (le_max_right _ _)
@[simp] theorem extRegularity_pos : 0 < M.extRegularity :=
  zero_lt_one.trans M.one_lt_extRegularity
@[simp] theorem fullRegularity_pos : 0 < M.fullRegularity :=
  M.extRegularity_pos.trans_le M.extRegularity_le_fullRegularity

private lemma regularityMax_le_iff {aspect θ : ℝ} (h_one : aspect ≤ θ → 1 ≤ θ) :
    max ((Finset.univ : Finset M.Face).sup' Finset.univ_nonempty M.intFaceRatio)
      (max aspect ((Finset.univ : Finset M.Cell).sup' Finset.univ_nonempty fun K ↦
        ((M.cellFaces K).card : ℝ))) ≤ θ ↔
      (∀ σ ∈ M.intFaces, ∀ K L : M.Cell, σ ∈ M.cellFaces K → σ ∈ M.cellFaces L →
        M.distCellFace K σ / M.distCellFace L σ ≤ θ) ∧
      aspect ≤ θ ∧ (∀ K : M.Cell, ((M.cellFaces K).card : ℝ) ≤ θ) := by
  refine ⟨fun h ↦ ?_, fun ⟨h1, h2, h3⟩ ↦ ?_⟩
  · rw [max_le_iff, max_le_iff] at h
    exact ⟨fun σ _ K L hK hL ↦ ((M.distCellFace_div_le_intFaceRatio hK hL).trans
      (Finset.le_sup' M.intFaceRatio (Finset.mem_univ σ))).trans h.1, h.2.1,
      fun K ↦ (Finset.le_sup' (fun C : M.Cell ↦ ((M.cellFaces C).card : ℝ))
        (Finset.mem_univ K)).trans h.2.2⟩
  · refine max_le (Finset.sup'_le _ _ fun σ _ ↦ M.intFaceRatio_le_iff.2 fun K L hK hL ↦ ?_)
      (max_le h2 (Finset.sup'_le _ _ fun K _ ↦ h3 K))
    rcases M.mem_int_or_ext σ with hi | he
    · exact h1 σ hi K L hK hL
    · rw [← M.faceCell_eq_of_mem_extFaces he hK, ← M.faceCell_eq_of_mem_extFaces he hL,
        div_self (M.distCellFace_pos (M.mem_cellFaces_faceCell σ)).ne']; exact h_one h2

theorem extRegularity_le_iff {θ : ℝ} : M.extRegularity ≤ θ ↔
    (∀ σ ∈ M.intFaces, ∀ K L : M.Cell, σ ∈ M.cellFaces K → σ ∈ M.cellFaces L →
      M.distCellFace K σ / M.distCellFace L σ ≤ θ) ∧
    (∀ σ ∈ M.extFaces, ∀ K : M.Cell, σ ∈ M.cellFaces K →
      Metric.diam (M.cell K) / M.distCellFace K σ ≤ θ) ∧
    (∀ K : M.Cell, ((M.cellFaces K).card : ℝ) ≤ θ) := by
  have h1 : (M.extFaces.sup' M.extFaces_nonempty fun σ ↦ Metric.diam (M.cell (M.faceCell σ)) /
      M.distCellFace (M.faceCell σ) σ) ≤ θ → 1 ≤ θ := fun h ↦ by
    obtain ⟨σ, hσ⟩ := M.extFaces_nonempty; have hfc := M.mem_cellFaces_faceCell σ
    exact ((one_lt_div (M.distCellFace_pos hfc)).2 (M.distCellFace_lt_diam hfc)).le.trans
      ((Finset.le_sup' (fun τ ↦ Metric.diam (M.cell (M.faceCell τ)) /
        M.distCellFace (M.faceCell τ) τ) hσ).trans h)
  rw [extRegularity, regularityMax_le_iff M h1]
  refine and_congr_right fun _ ↦ and_congr_left fun _ ↦ ⟨fun h σ hσ K hK ↦
      (M.faceCell_eq_of_mem_extFaces hσ hK ▸ Finset.le_sup' (fun τ ↦
        Metric.diam (M.cell (M.faceCell τ)) / M.distCellFace (M.faceCell τ) τ) hσ).trans h,
    fun h ↦ Finset.sup'_le _ _ fun σ hσ ↦ h σ hσ (M.faceCell σ) (M.mem_cellFaces_faceCell σ)⟩

theorem fullRegularity_le_iff {θ : ℝ} : M.fullRegularity ≤ θ ↔
    (∀ σ ∈ M.intFaces, ∀ K L : M.Cell, σ ∈ M.cellFaces K → σ ∈ M.cellFaces L →
      M.distCellFace K σ / M.distCellFace L σ ≤ θ) ∧
    (∀ K : M.Cell, ∀ σ ∈ M.cellFaces K, Metric.diam (M.cell K) / M.distCellFace K σ ≤ θ) ∧
    (∀ K : M.Cell, ((M.cellFaces K).card : ℝ) ≤ θ) := by
  have h1 : ((Finset.univ : Finset M.Cell).sup' Finset.univ_nonempty fun K ↦
      (M.cellFaces K).sup' (M.cellFaces_nonempty K) fun σ ↦
        Metric.diam (M.cell K) / M.distCellFace K σ) ≤ θ → 1 ≤ θ := fun h ↦ by
    obtain ⟨K⟩ := M.cellNonempty; obtain ⟨σ, hσ⟩ := M.cellFaces_nonempty K
    exact ((one_lt_div (M.distCellFace_pos hσ)).2 (M.distCellFace_lt_diam hσ)).le.trans
      (((Finset.le_sup' (fun τ ↦ Metric.diam (M.cell K) / M.distCellFace K τ) hσ).trans
        (Finset.le_sup' (fun C : M.Cell ↦ (M.cellFaces C).sup' (M.cellFaces_nonempty C)
          fun τ ↦ Metric.diam (M.cell C) / M.distCellFace C τ) (Finset.mem_univ K))).trans h)
  rw [fullRegularity, regularityMax_le_iff M h1]
  refine and_congr_right fun _ ↦ and_congr_left fun _ ↦ ⟨fun h K σ hσ ↦
      ((Finset.le_sup' (fun τ ↦ Metric.diam (M.cell K) / M.distCellFace K τ) hσ).trans
        (Finset.le_sup' (fun C : M.Cell ↦ (M.cellFaces C).sup' (M.cellFaces_nonempty C)
          fun τ ↦ Metric.diam (M.cell C) / M.distCellFace C τ) (Finset.mem_univ K))).trans h,
    fun h ↦ Finset.sup'_le _ _ fun K _ ↦ Finset.sup'_le _ _ fun σ hσ ↦ h K σ hσ⟩

/-- Exterior regularity predicate `M.extRegularity ≤ θ`. -/
@[expose] def IsExtRegular (θ : ℝ) : Prop := M.extRegularity ≤ θ
theorem isExtRegular_def (θ : ℝ) : M.IsExtRegular θ = (M.extRegularity ≤ θ) := rfl
@[simp, grind =] theorem isExtRegular_iff {θ : ℝ} :
    M.IsExtRegular θ ↔ M.extRegularity ≤ θ := Iff.rfl
theorem IsExtRegular.pos {M : PolytopalMesh d Ω} {θ : ℝ} (h : M.IsExtRegular θ) : 0 < θ :=
  M.extRegularity_pos.trans_le h
theorem IsExtRegular.distCellFace_div_le {M : PolytopalMesh d Ω} {θ : ℝ} (h : M.IsExtRegular θ)
    {σ : M.Face} {K L : M.Cell} (hK : σ ∈ M.cellFaces K) (hL : σ ∈ M.cellFaces L) :
    M.distCellFace K σ / M.distCellFace L σ ≤ θ :=
  (M.distCellFace_div_le_intFaceRatio hK hL).trans
    ((Finset.le_sup' M.intFaceRatio (Finset.mem_univ σ)).trans ((le_max_left _ _).trans h))
theorem IsExtRegular.diam_div_distCellFace_le {M : PolytopalMesh d Ω} {θ : ℝ}
    (h : M.IsExtRegular θ) {σ : M.Face} (hσ : σ ∈ M.extFaces) {K : M.Cell}
    (hK : σ ∈ M.cellFaces K) : Metric.diam (M.cell K) / M.distCellFace K σ ≤ θ :=
  (M.extRegularity_le_iff.1 h).2.1 σ hσ K hK
theorem IsExtRegular.card_cellFaces_le {M : PolytopalMesh d Ω} {θ : ℝ} (h : M.IsExtRegular θ)
    (K : M.Cell) : ((M.cellFaces K).card : ℝ) ≤ θ := (M.extRegularity_le_iff.1 h).2.2 K

/-- Full mesh regularity predicate `M.fullRegularity ≤ θ`. -/
@[expose] def IsRegular (θ : ℝ) : Prop := M.fullRegularity ≤ θ
theorem isRegular_def (θ : ℝ) : M.IsRegular θ = (M.fullRegularity ≤ θ) := rfl
@[simp, grind =] theorem isRegular_iff {θ : ℝ} : M.IsRegular θ ↔ M.fullRegularity ≤ θ := Iff.rfl
/-- Full regularity entails `0 < θ`. -/
theorem IsRegular.pos {M : PolytopalMesh d Ω} {θ : ℝ} (h : M.IsRegular θ) : 0 < θ :=
  M.fullRegularity_pos.trans_le h
/-- Full regularity implies exterior regularity with the same constant. -/
theorem IsRegular.isExtRegular {M : PolytopalMesh d Ω} {θ : ℝ} (h : M.IsRegular θ) :
    M.IsExtRegular θ := M.extRegularity_le_fullRegularity.trans h
/-- Full regularity bounds face orthogonal-distance ratios `d_{Kσ} / d_{Lσ} ≤ θ`. -/
theorem IsRegular.distCellFace_div_le {M : PolytopalMesh d Ω} {θ : ℝ} (h : M.IsRegular θ)
    {σ : M.Face} {K L : M.Cell} (hK : σ ∈ M.cellFaces K) (hL : σ ∈ M.cellFaces L) :
    M.distCellFace K σ / M.distCellFace L σ ≤ θ := h.isExtRegular.distCellFace_div_le hK hL
/-- Full regularity bounds `diam(K) / d_{Kσ} ≤ θ` for `σ ∈ M.cellFaces K`. -/
theorem IsRegular.diam_div_distCellFace_le {M : PolytopalMesh d Ω} {θ : ℝ} (h : M.IsRegular θ)
    {K : M.Cell} {σ : M.Face} (hK : σ ∈ M.cellFaces K) :
    Metric.diam (M.cell K) / M.distCellFace K σ ≤ θ := (M.fullRegularity_le_iff.1 h).2.1 K σ hK
/-- Full regularity bounds face counts `#(M.cellFaces K) ≤ θ`. -/
theorem IsRegular.card_cellFaces_le {M : PolytopalMesh d Ω} {θ : ℝ} (h : M.IsRegular θ)
    (K : M.Cell) : ((M.cellFaces K).card : ℝ) ≤ θ := (M.fullRegularity_le_iff.1 h).2.2 K
/-- Full regularity implies `Metric.diam (M.cell K) ≤ θ * M.distCellFace K σ`. -/
theorem IsRegular.diam_le_mul_distCellFace {M : PolytopalMesh d Ω} {θ : ℝ} (h : M.IsRegular θ)
    {K : M.Cell} {σ : M.Face} (hK : σ ∈ M.cellFaces K) :
    Metric.diam (M.cell K) ≤ θ * M.distCellFace K σ :=
  (div_le_iff₀ (M.distCellFace_pos hK)).1 (h.diam_div_distCellFace_le hK)
/-- Full regularity implies `‖M.faceCenter σ - M.center K‖ ≤ θ * M.distCellFace K σ`. -/
theorem IsRegular.norm_faceCenter_sub_center_le {M : PolytopalMesh d Ω} {θ : ℝ} (h : M.IsRegular θ)
    {K : M.Cell} {σ : M.Face} (hK : σ ∈ M.cellFaces K) :
    ‖M.faceCenter σ - M.center K‖ ≤ θ * M.distCellFace K σ :=
  (M.norm_faceCenter_sub_center_le_diam hK).trans (h.diam_le_mul_distCellFace hK)

end GeometryAndRegularity

/-! ### 3. Half-Diamonds and Exact Volume Partition Identities -/
section HalfDiamonds
open scoped Pointwise
variable {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))} (M : PolytopalMesh d Ω)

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
    volume (TPFA.AdmissibleMesh.cone x₀ S) =
      ENNReal.ofReal ((c₀ - ⟪x₀, ν⟫) / (Module.finrank ℝ E : ℝ)) *
        μHE[Module.finrank ℝ E - 1] S := by
  classical
  set d := Module.finrank ℝ E; set s₀ := ⟪x₀, ν⟫; set h := c₀ - s₀
  have hν0 : ν ≠ 0 := norm_ne_zero_iff.1 (hν ▸ one_ne_zero)
  rw [TauCeti.volume_eq_lintegral_volume_hyperplaneSection ν hν
    (TPFA.AdmissibleMesh.isCompact_cone x₀ hS_comp).measurableSet.nullMeasurableSet]
  have horth {v : E} {r : ℝ} (hvr : ⟪v, ν⟫ = r) : v - r • ν ∈ (ℝ ∙ ν)ᗮ := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left, inner_sub_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, hν, hvr]; ring
  let w₀ : (ℝ ∙ ν)ᗮ := ⟨x₀ - s₀ • ν, horth rfl⟩; let A : Set (ℝ ∙ ν)ᗮ := {u | (u : E) + c₀ • ν ∈ S}
  have hA_vol : volume A = μHE[d - 1] S := by
    have hmap := congrArg (fun μ : Measure E ↦ μ S)
      (TauCeti.euclideanHausdorffMeasure_restrict_setOf_inner_eq hν c₀)
    rw [Measure.restrict_apply hS_comp.measurableSet, inter_eq_left.2 hS_sub,
      Measure.map_apply (TauCeti.isometry_smul_add_coe c₀).continuous.measurable
        hS_comp.measurableSet,
      show (fun u : (ℝ ∙ ν)ᗮ ↦ c₀ • ν + (u : E)) ⁻¹' S = A by ext; simp [A, add_comm]] at hmap
    exact hmap.symm
  have hinner_eq {w : (ℝ ∙ ν)ᗮ} {s t' : ℝ} {y : E} (hy : y ∈ S)
      (hzy : (w : E) + s • ν = (1 - t') • x₀ + t' • y) : s = (1 - t') * s₀ + t' * c₀ := by
    simpa [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hν,
      Submodule.mem_orthogonal_singleton_iff_inner_left.1 w.2, (hS_sub hy).out]
      using congrArg (fun v ↦ ⟪v, ν⟫) hzy
  have hsec (s : ℝ) (hs_ne : s ≠ s₀) :
      volume {w : (ℝ ∙ ν)ᗮ | (w : E) + s • ν ∈ TPFA.AdmissibleMesh.cone x₀ S} =
        (Ioc s₀ c₀).indicator
          (fun s ↦ ENNReal.ofReal (((s - s₀) / h) ^ (d - 1)) * μHE[d - 1] S) s := by
    by_cases hs : s ∈ Ioc s₀ c₀
    · rw [indicator_of_mem hs]; set t := (s - s₀) / h
      have ht_pos : 0 < t := div_pos (sub_pos.2 hs.1) hh
      have hs_eq : s = (1 - t) * s₀ + t * c₀ := by
        have := div_mul_cancel₀ (s - s₀) hh.ne'; have : h = c₀ - s₀ := rfl; nlinarith
      have hx₀ : x₀ = (w₀ : E) + s₀ • ν := by simp [w₀]
      have hset : {w : (ℝ ∙ ν)ᗮ | (w : E) + s • ν ∈ TPFA.AdmissibleMesh.cone x₀ S} =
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
              _ = _ := by module
          rw [hw]; module
        · rintro ⟨u, hu, hwu⟩
          refine ⟨t, ⟨ht_pos.le, (div_le_one hh).2 (by linarith [hs.2])⟩, (u : E) + c₀ • ν, hu, ?_⟩
          rw [eq_add_of_sub_eq' (by simpa [sub_eq_add_neg, add_comm] using hwu.symm :
            w - (1 - t) • w₀ = t • u)]
          simp only [Submodule.coe_add, Submodule.coe_smul_of_tower, hs_eq]; rw [hx₀]; module
      have hfin : Module.finrank ℝ (ℝ ∙ ν)ᗮ = d - 1 :=
        have : Fact (Module.finrank ℝ E = (d - 1) + 1) := ⟨(Nat.sub_add_cancel hdim_pos).symm⟩
        Submodule.finrank_orthogonal_span_singleton hν0
      rw [hset, measure_preimage_add volume _ (t • A), Measure.addHaar_smul volume t A,
        hfin, abs_of_pos (pow_pos ht_pos _), hA_vol]
    · rw [indicator_of_notMem hs]
      have hempty : {w : (ℝ ∙ ν)ᗮ | (w : E) + s • ν ∈ TPFA.AdmissibleMesh.cone x₀ S} = ∅ := by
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
      rw [show ∫ s in s₀..c₀, ((s - s₀) / h) ^ (d - 1) = ∫ x in (0 : ℝ)..h, (x / h) ^ (d - 1) by
          simpa [h] using intervalIntegral.integral_comp_sub_right
            (fun x : ℝ ↦ (x / h) ^ (d - 1)) s₀ (a := s₀) (b := c₀),
        intervalIntegral.integral_comp_div (fun x : ℝ ↦ x ^ (d - 1)) hh.ne', zero_div,
        div_self hh.ne', integral_pow, Nat.sub_add_cancel hdim_pos, one_pow, zero_pow hdim_pos.ne',
        sub_zero, Nat.cast_sub hdim_pos, Nat.cast_one, sub_add_cancel, smul_eq_mul]; ring]

private lemma open_convex_closure_combo {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} (hUo : IsOpen U) (hUc : Convex ℝ U) {x y : E} (hx : x ∈ U)
    (hy : y ∈ closure U) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) : (1 - t) • x + t • y ∈ U := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hUo x hx
  rcases eq_or_lt_of_le ht0 with rfl | ht_pos
  · simpa using hx
  · obtain ⟨y', hy'U, hy'd⟩ := Metric.mem_closure_iff.1 hy (r * (1 - t) / t) (by positivity)
    have hx' : x + (t / (1 - t)) • (y - y') ∈ U := hball <| by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (div_nonneg ht0 (sub_pos.2 ht1).le), ← dist_eq_norm]
      have := mul_lt_mul_of_pos_left hy'd (div_pos ht_pos (sub_pos.2 ht1))
      have : t / (1 - t) * (r * (1 - t) / t) = r := by have := ht_pos.ne'; field_simp
      linarith
    rw [show (1 - t) • x + t • y = (1 - t) • (x + (t / (1 - t)) • (y - y')) + t • y' by
      simp only [smul_add, smul_smul, mul_div_cancel₀ _ (sub_pos.2 ht1).ne']; module]
    exact hUc hx' hy'U (sub_pos.2 ht1).le ht0 (sub_add_cancel 1 t)

/-- The topological boundary of each cell has zero Lebesgue measure. -/
theorem volume_frontier_cell_eq_zero (K : M.Cell) : volume (frontier (M.cell K)) = 0 := by
  rw [M.frontier_cell_eq K]; exact (measure_biUnion_null_iff (M.cellFaces K).countable_toSet).2
    fun σ _ ↦ measure_mono_null (M.face_subset_hyperplane σ)
      (volume_setOf_inner_eq_zero (M.faceNormal_norm σ) (M.faceOffset σ))

/-- Half-diamond $\Delta_{K\sigma} = \mathrm{conv}(\{x_K\} \cup \sigma)$ associated with cell `K`
and face `σ`. -/
@[expose] def halfDiamond (K : M.Cell) (σ : M.Face) : Set (EuclideanSpace ℝ (Fin d)) :=
  convexHull ℝ (insert (M.center K) (M.face σ))
theorem halfDiamond_def (K : M.Cell) (σ : M.Face) :
    M.halfDiamond K σ = convexHull ℝ (insert (M.center K) (M.face σ)) := rfl
private lemma halfDiamond_eq_cone (K : M.Cell) (σ : M.Face) :
    M.halfDiamond K σ = TPFA.AdmissibleMesh.cone (M.center K) (M.face σ) :=
  TPFA.AdmissibleMesh.convexHull_insert_eq_cone (M.center K) (M.face_nonempty σ) (M.face_convex σ)
@[simp] theorem center_mem_halfDiamond (K : M.Cell) (σ : M.Face) :
    M.center K ∈ M.halfDiamond K σ := subset_convexHull ℝ _ (mem_insert _ _)
theorem face_subset_halfDiamond (K : M.Cell) (σ : M.Face) : M.face σ ⊆ M.halfDiamond K σ :=
  (subset_insert (M.center K) (M.face σ)).trans (subset_convexHull ℝ _)
theorem isCompact_halfDiamond (K : M.Cell) (σ : M.Face) : IsCompact (M.halfDiamond K σ) :=
  halfDiamond_eq_cone M K σ ▸ TPFA.AdmissibleMesh.isCompact_cone (M.center K) (M.isCompact_face σ)
theorem halfDiamond_subset_closure_cell {K : M.Cell} {σ : M.Face} (hK : σ ∈ M.cellFaces K) :
    M.halfDiamond K σ ⊆ closure (M.cell K) :=
  M.halfDiamond_def K σ ▸ convexHull_min (Set.insert_subset_iff.2 ⟨subset_closure (M.center_mem K),
    fun _ hy ↦ frontier_subset_closure (M.frontier_cell_eq K ▸ mem_biUnion hK hy)⟩)
    (M.convex_cell K).closure

/-- Exact $d$-dimensional Lebesgue measure of a half-diamond:
$\mathrm{vol}(\Delta_{K\sigma}) = m_\sigma d_{K\sigma} / d$. -/
@[simp, grind =] theorem volume_real_halfDiamond {K : M.Cell} {σ : M.Face}
    (hK : σ ∈ M.cellFaces K) :
    volume.real (M.halfDiamond K σ) = M.faceMeasure σ * M.distCellFace K σ / d := by
  obtain ⟨y₀, hy₀⟩ := M.face_nonempty σ
  have hh : ⟪y₀, M.outNormal K σ⟫ - ⟪M.center K, M.outNormal K σ⟫ = M.distCellFace K σ := by
    rw [M.distCellFace_eq_inner hK hy₀, inner_sub_left]
  have hvol := volume_cone_hyperplane (by rw [finrank_euclideanSpace_fin]; exact M.dim_pos)
    (M.outNormal_norm K σ hK) (M.isCompact_face σ)
    (face_subset_outNormal_hyperplane M hK hy₀) (hh.symm ▸ M.distCellFace_pos hK)
  rw [hh, finrank_euclideanSpace_fin] at hvol
  simp only [halfDiamond_eq_cone, Measure.real, hvol, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (div_nonneg (M.distCellFace_pos hK).le (Nat.cast_nonneg d)),
    faceMeasure_def]; ring

/-- Distinct faces of a cell have volume-null intersection of half-diamonds. -/
theorem volume_inter_halfDiamond_eq_zero {K : M.Cell} {σ σ' : M.Face}
    (hK : σ ∈ M.cellFaces K) (hK' : σ' ∈ M.cellFaces K) (hne : σ ≠ σ') :
    volume (M.halfDiamond K σ ∩ M.halfDiamond K σ') = 0 := by
  have hstep {τ₁ τ₂ : M.Face} (hτ₁ : τ₁ ∈ M.cellFaces K) (hτ₂ : τ₂ ∈ M.cellFaces K)
      {t₁ t₂ : ℝ} {y₁ y₂ : EuclideanSpace ℝ (Fin d)} (ht₁ : 0 < t₁) (hlt : t₁ < t₂)
      (hy₁ : y₁ ∈ M.face τ₁) (hy₂ : y₂ ∈ M.face τ₂) :
      (1 - t₁) • M.center K + t₁ • y₁ ≠ (1 - t₂) • M.center K + t₂ • y₂ := fun hzeq ↦ by
    have ht₂ : 0 < t₂ := ht₁.trans hlt
    have hsmul : t₂ • (y₂ - M.center K) = t₁ • (y₁ - M.center K) :=
      calc t₂ • (y₂ - M.center K) = ((1 - t₂) • M.center K + t₂ • y₂) - M.center K := by module
        _ = ((1 - t₁) • M.center K + t₁ • y₁) - M.center K := by rw [← hzeq]
        _ = t₁ • (y₁ - M.center K) := by module
    have hy₂K : y₂ ∈ M.cell K := by
      rw [show y₂ = (1 - t₂⁻¹ * t₁) • M.center K + (t₂⁻¹ * t₁) • y₁ by
        have hsub : y₂ - M.center K = (t₂⁻¹ * t₁) • (y₁ - M.center K) := by
          rw [← inv_smul_smul₀ ht₂.ne' (y₂ - M.center K), hsmul, smul_smul]
        rw [← add_sub_cancel (M.center K) y₂, sub_eq_iff_eq_add.1 hsub]; module]
      exact open_convex_closure_combo (M.isOpen_cell K) (M.convex_cell K) (M.center_mem K)
        (frontier_subset_closure (M.frontier_cell_eq K ▸ mem_biUnion hτ₁ hy₁))
        (mul_nonneg (inv_nonneg.2 ht₂.le) ht₁.le) ((inv_mul_lt_one₀ ht₂).2 hlt)
    exact (M.frontier_cell_eq K ▸ mem_biUnion hτ₂ hy₂ : y₂ ∈ frontier (M.cell K)).2
      (mem_interior_iff_mem_nhds.2 ((M.isOpen_cell K).mem_nhds hy₂K))
  have hsub : M.halfDiamond K σ ∩ M.halfDiamond K σ' ⊆
      insert (M.center K) (TPFA.AdmissibleMesh.cone (M.center K) (M.face σ ∩ M.face σ')) := by
    rw [halfDiamond_eq_cone, halfDiamond_eq_cone]
    rintro z ⟨⟨t, ht, y, hy, rfl⟩, ⟨t', ht', y', hy', hz'⟩⟩
    by_cases ht0 : t = 0
    · exact Or.inl (by subst ht0; simp)
    by_cases ht'0 : t' = 0
    · exact Or.inl (by rw [ht'0] at hz'; simpa using hz')
    obtain rfl : t = t' := by_contra fun hneq ↦ (lt_or_gt_of_ne hneq).elim
      (fun hlt ↦ hstep hK hK' (lt_of_le_of_ne ht.1 (Ne.symm ht0)) hlt hy hy' hz')
      (fun hgt ↦ hstep hK' hK (lt_of_le_of_ne ht'.1 (Ne.symm ht'0)) hgt hy' hy hz'.symm)
    obtain rfl : y = y' := sub_eq_zero.1 ((smul_eq_zero.1 (by
      have := congrArg (· - ((1 - t) • M.center K + t • y')) hz'; rw [sub_self] at this
      convert this using 1; module)).resolve_left ht0)
    exact Or.inr ⟨t, ht, y, ⟨hy, hy'⟩, rfl⟩
  refine measure_mono_null hsub <| insert_eq _ _ ▸ measure_union_null (measure_mono_null
    (singleton_subset_iff.2 (show ⟪M.center K, M.faceNormal σ⟫ = _ from rfl))
    (volume_setOf_inner_eq_zero (M.faceNormal_norm σ) ⟪M.center K, M.faceNormal σ⟫)) ?_
  obtain ⟨y₀, hy₀⟩ := M.face_nonempty σ
  have hvol := volume_cone_hyperplane (x₀ := M.center K)
    (by rw [finrank_euclideanSpace_fin]; exact M.dim_pos) (M.outNormal_norm K σ hK)
    ((M.isCompact_face σ).inter (M.isCompact_face σ'))
    (inter_subset_left.trans (face_subset_outNormal_hyperplane M hK hy₀))
    (by rw [← inner_sub_left]; exact M.outNormal_strict_outward K σ hK _ (M.center_mem K) y₀ hy₀)
  rwa [finrank_euclideanSpace_fin, M.face_pairwise_null hne, mul_zero] at hvol

/-- The half-diamonds of cell `K` cover `closure (M.cell K)`. -/
theorem iUnion_halfDiamond_eq_closure_cell (K : M.Cell) :
    (⋃ σ ∈ M.cellFaces K, M.halfDiamond K σ) = closure (M.cell K) := by
  refine subset_antisymm (iUnion₂_subset fun σ hK ↦ M.halfDiamond_subset_closure_cell hK)
    fun z hz ↦ ?_
  by_cases hzc : z = M.center K
  · obtain ⟨σ, hσ⟩ := M.cellFaces_nonempty K
    exact mem_biUnion hσ (hzc ▸ M.center_mem_halfDiamond K σ)
  · let S : Set ℝ := {r | 1 ≤ r ∧ M.center K + r • (z - M.center K) ∈ closure (M.cell K)}
    obtain ⟨R, hR⟩ := (M.cell_isBounded K).closure.subset_closedBall (M.center K)
    have hzn : 0 < ‖z - M.center K‖ := norm_pos_iff.2 (sub_ne_zero.2 hzc)
    have hS_comp : IsCompact S := (isCompact_Icc (a := 1)
      (b := R / ‖z - M.center K‖ + 1)).of_isClosed_subset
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
          rw [mem_ball, dist_eq_norm, show M.center K + (r₀ + δ) • (z - M.center K) - y =
              δ • (z - M.center K) by simp only [y]; module, norm_smul, Real.norm_of_nonneg hδ.le]
          have : δ * ‖z - M.center K‖ = ε / 2 := by have := hzn.ne'; dsimp [δ]; field_simp
          linarith [half_lt_self hε]
      exact absurd (hr₀_max ⟨by linarith [hr₀S.1], hy₁⟩) (not_le_of_gt (lt_add_of_pos_right r₀ hδ))
    have hy_fr : y ∈ frontier (M.cell K) := ⟨hr₀S.2, fun hi ↦ hy_not (interior_subset hi)⟩
    rw [M.frontier_cell_eq K] at hy_fr; obtain ⟨σ, hK, hyσ⟩ := mem_iUnion₂.1 hy_fr
    refine mem_biUnion hK ?_; rw [halfDiamond_eq_cone]
    refine ⟨r₀⁻¹, ⟨inv_nonneg.2 (by linarith [hr₀S.1]), inv_le_one_of_one_le₀ hr₀S.1⟩, y, hyσ, ?_⟩
    simp only [y]; rw [smul_add, smul_smul, inv_mul_cancel₀ (by linarith [hr₀S.1]), one_smul]
    module

/-- The half-diamond volumes of cell `K` sum to `M.cellMeasure K`:
$\sum_{\sigma \in \mathcal{E}_K} \mathrm{vol}(\Delta_{K\sigma}) = m_K$. -/
theorem sum_volume_real_halfDiamond_eq_cellMeasure (K : M.Cell) :
    ∑ σ ∈ M.cellFaces K, volume.real (M.halfDiamond K σ) = M.cellMeasure K := by
  classical
  have hvol_union : volume (⋃ σ ∈ M.cellFaces K, M.halfDiamond K σ) =
      ∑ σ ∈ M.cellFaces K, volume (M.halfDiamond K σ) := measure_biUnion_finset₀
    (fun _ hσ _ hσ' hne ↦ M.volume_inter_halfDiamond_eq_zero hσ hσ' hne)
    fun σ _ ↦ (M.isCompact_halfDiamond K σ).measurableSet.nullMeasurableSet
  have hcl_eq : volume (closure (M.cell K)) = volume (M.cell K) := le_antisymm
    (by rw [closure_eq_interior_union_frontier, (M.isOpen_cell K).interior_eq]
        exact (measure_union_le _ _).trans (by rw [volume_frontier_cell_eq_zero M K, add_zero]))
    (measure_mono subset_closure)
  rw [M.iUnion_halfDiamond_eq_closure_cell K, hcl_eq] at hvol_union
  rw [cellMeasure_def, Measure.real, hvol_union,
    ENNReal.toReal_sum fun σ _ ↦ (M.isCompact_halfDiamond K σ).measure_lt_top.ne]; rfl

/-- Half-diamond volume sum identity:
$\sum_{\sigma \in \mathcal{E}_K} m_\sigma d_{K\sigma} = d \, m_K$. -/
theorem sum_faceMeasure_mul_distCellFace_eq (K : M.Cell) :
    ∑ σ ∈ M.cellFaces K, M.faceMeasure σ * M.distCellFace K σ = (d : ℝ) * M.cellMeasure K := by
  have hsum := M.sum_volume_real_halfDiamond_eq_cellMeasure K
  rw [show ∑ σ ∈ M.cellFaces K, volume.real (M.halfDiamond K σ) =
      (∑ σ ∈ M.cellFaces K, M.faceMeasure σ * M.distCellFace K σ) / (d : ℝ) from by
    rw [Finset.sum_div]; exact Finset.sum_congr rfl fun σ hσ ↦ M.volume_real_halfDiamond hσ] at hsum
  rw [mul_comm, ← div_eq_iff (Nat.cast_ne_zero.2 M.dim_pos.ne')]; exact hsum

/-- Exchange of summation between cell-indexed face sums and face-indexed incident-cell sums. -/
theorem sum_cell_face_comm {α : Type*} [AddCommMonoid α] (g : M.Cell → M.Face → α) :
    ∑ K : M.Cell, ∑ σ ∈ M.cellFaces K, g K σ =
      ∑ σ : M.Face, ∑ K ∈ M.incidentCells σ, g K σ := by
  classical
  calc ∑ K : M.Cell, ∑ σ ∈ M.cellFaces K, g K σ
      = ∑ K : M.Cell, ∑ σ : M.Face, if σ ∈ M.cellFaces K then g K σ else 0 :=
          Finset.sum_congr rfl fun K _ ↦ by rw [← Finset.sum_filter]; simp
    _ = ∑ σ : M.Face, ∑ K : M.Cell, if σ ∈ M.cellFaces K then g K σ else 0 := Finset.sum_comm
    _ = ∑ σ : M.Face, ∑ K ∈ M.incidentCells σ, g K σ := Finset.sum_congr rfl fun σ _ ↦ by
          rw [← Finset.sum_filter]
          exact Finset.sum_congr (by ext K; simp [mem_incidentCells_iff]) fun _ _ ↦ rfl

/-- Each cell `K` agrees Lebesgue-a.e. with the union of its half-diamonds. -/
theorem ae_eq_iUnion_halfDiamond (K : M.Cell) :
    M.cell K =ᵐ[volume] ⋃ σ ∈ M.cellFaces K, M.halfDiamond K σ := by
  rw [M.iUnion_halfDiamond_eq_closure_cell K, ae_eq_set]
  exact ⟨by rw [sdiff_eq_empty.2 subset_closure, measure_empty],
    measure_mono_null (t := frontier (M.cell K))
      (fun _ hx ↦ ⟨hx.1, fun hi ↦ hx.2 (interior_subset hi)⟩) (M.volume_frontier_cell_eq_zero K)⟩

/-- Each domain `Ω` agrees Lebesgue-a.e. with the disjoint union of mesh cells `⋃ K, M.cell K`. -/
theorem ae_eq_iUnion_cell : (⋃ K : M.Cell, M.cell K) =ᵐ[volume] Ω := by
  rw [ae_eq_set]; refine ⟨by rw [sdiff_eq_empty.2 (iUnion_subset M.cell_subset), measure_empty],
    measure_mono_null (fun x ⟨hxΩ, hxU⟩ ↦ ?_)
      (measure_iUnion_null fun K ↦ M.volume_frontier_cell_eq_zero K)⟩
  obtain ⟨K, hxK⟩ := mem_iUnion.1 (M.iUnion_closure_cell.symm ▸ subset_closure hxΩ)
  exact mem_iUnion.2 ⟨K, hxK, fun hi ↦ hxU (mem_iUnion.2 ⟨K, interior_subset hi⟩)⟩

/-- The cell measures sum to `volume.real Ω`: `∑ K : M.Cell, M.cellMeasure K = volume.real Ω`. -/
theorem sum_cellMeasure_eq_volume_real : ∑ K : M.Cell, M.cellMeasure K = volume.real Ω := by
  have hsum := measure_iUnion (μ := (volume : Measure (EuclideanSpace ℝ (Fin d))))
    M.cell_pairwise_disjoint M.measurableSet_cell
  rw [tsum_fintype] at hsum; simp_rw [cellMeasure_def, Measure.real]
  rw [← measure_congr M.ae_eq_iUnion_cell, hsum, ENNReal.toReal_sum fun K _ ↦
    ((M.isCompact_closure_cell K).measure_lt_top.trans_le' (measure_mono subset_closure)).ne]

end HalfDiamonds
/-! ### 4. Cellwise Gauss--Green and Face Barycenter Integrals -/
section GaussGreenAndBarycenter
variable {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))} (M : PolytopalMesh d Ω)

private lemma integrableOn_face_of_continuous (σ : M.Face) {G : Type*}
    [NormedAddCommGroup G] {f : EuclideanSpace ℝ (Fin d) → G}
    (hf : Continuous f) : IntegrableOn f (M.face σ) μHE[d - 1] :=
  let ⟨_, hC⟩ := (M.isCompact_face σ).exists_bound_of_continuousOn hf.continuousOn
  Measure.integrableOn_of_bounded (M.euclideanHausdorffMeasure_face_lt_top σ).ne
    hf.aestronglyMeasurable ((ae_restrict_mem (M.measurableSet_face σ)).mono hC)

/-- Cellwise Gauss--Green divergence theorem for vector fields `Φ ∈ C¹(ℝ^d; ℝ^d)`:
$\int_K \mathrm{div}\,\Phi(x)\,dx
  = \sum_{\sigma \in \mathcal{E}_K} \int_\sigma \langle \Phi(y), n_{K\sigma}\rangle\,
    d\mathcal{H}^{d-1}(y)$. -/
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
    have hint (σ : M.Face) : IntegrableOn (fun y ↦ ⟪Φ y, ν i⟫) (M.face σ) μHE[d - 1] :=
      M.integrableOn_face_of_continuous σ (hΦ.continuous.inner continuous_const)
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
    rw [dite_eq_left hσK]; exact by_contra fun hne ↦ hdist hne ((hfIdx σ hσK).1.symm.trans hνeq))
    fun _ _ ↦ rfl

/-- Scalar directional cellwise Gauss--Green theorem for `g ∈ C¹(ℝ^d; ℝ)` and `v ∈ ℝ^d`:
$\int_K Dg(x)(v)\,dx
  = \sum_{\sigma \in \mathcal{E}_K} \langle v, n_{K\sigma}\rangle
    \int_\sigma g(y)\,d\mathcal{H}^{d-1}(y)$. -/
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

@[simp, grind =] theorem setIntegral_face_id (σ : M.Face) :
    ∫ y in M.face σ, y ∂μHE[d - 1] = M.faceMeasure σ • M.faceCenter σ := M.faceCenter_barycenter σ

/-- Centered barycenter integral $\int_\sigma (y - x_K)\,d\mathcal{H}^{d-1}(y)
= m_\sigma (\overline{x}_\sigma - x_K)$. -/
theorem integral_face_sub_center (K : M.Cell) (σ : M.Face) :
    ∫ y in M.face σ, (y - M.center K) ∂μHE[d - 1] =
      M.faceMeasure σ • (M.faceCenter σ - M.center K) := by
  have hsub := integral_sub (M.integrableOn_face_of_continuous σ continuous_id)
    (integrableOn_const (C := M.center K) (s := M.face σ) (μ := μHE[d - 1])
      (hs := (M.euclideanHausdorffMeasure_face_lt_top σ).ne))
  change ∫ y in M.face σ, (y - M.center K) ∂μHE[d - 1] =
    (∫ y in M.face σ, y ∂μHE[d - 1]) - ∫ _ in M.face σ, M.center K ∂μHE[d - 1] at hsub
  rw [hsub, M.setIntegral_face_id σ, setIntegral_const, smul_sub]; rfl

/-- Centered linear functional barycenter identity
$\int_\sigma \langle v, y - x_K \rangle\,d\mathcal{H}^{d-1}(y)
= m_\sigma \langle v, \overline{x}_\sigma - x_K \rangle$. -/
theorem integral_face_inner_sub_center (K : M.Cell) (σ : M.Face) (v : EuclideanSpace ℝ (Fin d)) :
    ∫ y in M.face σ, ⟪v, y - M.center K⟫ ∂μHE[d - 1] =
      M.faceMeasure σ * ⟪v, M.faceCenter σ - M.center K⟫ := by
  have hcomp := (innerSL ℝ v).integral_comp_comm
    (M.integrableOn_face_of_continuous σ (continuous_id.sub continuous_const :
      Continuous fun y : EuclideanSpace ℝ (Fin d) ↦ y - M.center K))
  change ∫ y in M.face σ, ⟪v, y - M.center K⟫ ∂μHE[d - 1] =
    (innerSL ℝ v) (∫ y in M.face σ, (y - M.center K) ∂μHE[d - 1]) at hcomp
  rw [hcomp, M.integral_face_sub_center K σ]
  change ⟪v, M.faceMeasure σ • (M.faceCenter σ - M.center K)⟫ = _; rw [real_inner_smul_right]

end GaussGreenAndBarycenter
end PolytopalMesh

end PaperLib.NumericalAnalysis.HybridMimetic

/-! ### 5. Non-Uniform Cartesian Grid Realization -/

open PaperLib.NumericalAnalysis.TPFA PaperLib.NumericalAnalysis.TPFA.CartesianGrid

namespace PaperLib.NumericalAnalysis.HybridMimetic

section HybridMesh

variable {d : ℕ} (G : CartesianGrid d)

/-- Exact geometric barycenter $\overline{x}_\sigma$ of a Cartesian face `σ`: equals the node
coordinate along `σ.axis` and the interval midpoint along transverse coordinates `m ≠ σ.axis`. -/
@[expose] def gridFaceCenter (σ : G.FaceIdx) : EuclideanSpace ℝ (Fin d) :=
  (EuclideanSpace.equiv (Fin d) ℝ).symm fun k ↦
    if hk : k = σ.axis then G.node σ.axis σ.slice
    else (G.node k (σ.trans k hk).castSucc + G.node k (σ.trans k hk).succ) / 2

@[simp, grind =] theorem gridFaceCenter_apply (σ : G.FaceIdx) (k : Fin d) :
    gridFaceCenter G σ k = if hk : k = σ.axis then G.node σ.axis σ.slice
      else (G.node k (σ.trans k hk).castSucc + G.node k (σ.trans k hk).succ) / 2 := rfl

private lemma mem_faceSet_iff {σ : G.FaceIdx} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ G.faceSet σ ↔ x σ.axis = G.node σ.axis σ.slice ∧ ∀ m (hm : m ≠ σ.axis),
      x m ∈ Icc (G.node m (σ.trans m hm).castSucc) (G.node m (σ.trans m hm).succ) := Iff.rfl

/-- Every Cartesian face barycenter `gridFaceCenter G σ` lies in `G.faceSet σ`. -/
theorem gridFaceCenter_mem (σ : G.FaceIdx) : gridFaceCenter G σ ∈ G.faceSet σ := by
  rw [mem_faceSet_iff (G := G)]; refine ⟨by simp, fun m hm ↦ ?_⟩
  have hlt := G.node_castSucc_lt_succ m (σ.trans m hm)
  rw [gridFaceCenter_apply G σ m, dite_eq_right hm]; exact ⟨by linarith, by linarith⟩

/-- Exact `(d - 1)`-dimensional Hausdorff barycenter identity on every Cartesian face `G.faceSet σ`,
proved via translation to `gridFaceCenter G σ` and odd symmetry `u ↦ -u` on `(ℝ ∙ e_k)ᗮ`. -/
theorem gridFaceCenter_barycenter (σ : G.FaceIdx) :
    ∫ y in G.faceSet σ, y ∂μHE[d - 1] = (μHE[d - 1] (G.faceSet σ)).toReal • gridFaceCenter G σ := by
  classical
  set c := gridFaceCenter G σ; set ν := basisVec (d := d) σ.axis; set c₀ := G.node σ.axis σ.slice
  have hν : ‖ν‖ = 1 := norm_basisVec σ.axis
  have hsub : G.faceSet σ ⊆ {x | ⟪x, ν⟫ = c₀} := fun x hx ↦ by
    simpa [ν, c₀, inner_basisVec] using (mem_faceSet_iff (G := G).1 hx).1
  have hclosed := G.faceSet_isClosed σ; have hmeas := hclosed.measurableSet
  have hfin := G.toAdmissibleMesh.euclideanHausdorffMeasure_face_lt_top σ
  have hint_id : IntegrableOn (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
      (G.faceSet σ) μHE[d - 1] :=
    let ⟨_, hC⟩ := (Metric.isCompact_of_isClosed_isBounded hclosed
      (G.toAdmissibleMesh.face_isBounded σ)).exists_bound_of_continuousOn continuous_id.continuousOn
    Measure.integrableOn_of_bounded hfin.ne continuous_id.aestronglyMeasurable
      ((ae_restrict_mem hmeas).mono hC)
  have hc_orth : c - c₀ • ν ∈ (ℝ ∙ ν)ᗮ := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left, inner_sub_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, hν, inner_basisVec, show c σ.axis = c₀ by simp [c, c₀]]; ring
  let cperp : (ℝ ∙ ν)ᗮ := ⟨c - c₀ • ν, hc_orth⟩
  let φ : (ℝ ∙ ν)ᗮ → EuclideanSpace ℝ (Fin d) := fun u ↦ c₀ • ν + (u : EuclideanSpace ℝ (Fin d))
  let S : Set (ℝ ∙ ν)ᗮ := {u | c + (u : EuclideanSpace ℝ (Fin d)) ∈ G.faceSet σ}
  have hφ_pre : φ ⁻¹' G.faceSet σ = (fun u : (ℝ ∙ ν)ᗮ ↦ -cperp + u) ⁻¹' S := by
    ext u; simp only [mem_preimage, S, mem_ofPred_eq,
      show c + ((-cperp + u : (ℝ ∙ ν)ᗮ) : EuclideanSpace ℝ (Fin d)) = φ u by
        simp only [φ, cperp, Submodule.coe_add, Submodule.coe_neg]; abel]
  have hS_symm : Neg.neg ⁻¹' S = S := by
    ext u; have hu_ax : (u : EuclideanSpace ℝ (Fin d)) σ.axis = 0 := by
      simpa [ν, inner_basisVec] using Submodule.mem_orthogonal_singleton_iff_inner_left.1 u.2
    simp only [mem_preimage, S, mem_ofPred_eq, mem_faceSet_iff (G := G)]
    constructor <;> rintro ⟨-, hm⟩ <;> refine ⟨by simp [c, hu_ax], fun m hm_ne ↦ ?_⟩ <;>
      have hmm := hm m hm_ne <;> simp only [Submodule.coe_neg, PiLp.add_apply, PiLp.neg_apply, c,
        gridFaceCenter_apply G σ m, dite_eq_right hm_ne] at hmm ⊢ <;>
      exact ⟨by linarith [hmm.2], by linarith [hmm.1]⟩
  have hI_zero : (∫ u in S, (u : EuclideanSpace ℝ (Fin d)) ∂(volume : Measure (ℝ ∙ ν)ᗮ)) = 0 := by
    have heq := (Measure.measurePreserving_neg (volume : Measure (ℝ ∙ ν)ᗮ)).setIntegral_preimage_emb
      (Homeomorph.neg (ℝ ∙ ν)ᗮ).measurableEmbedding
      (fun u : (ℝ ∙ ν)ᗮ ↦ (u : EuclideanSpace ℝ (Fin d))) S
    rw [hS_symm] at heq; simp only [Submodule.coe_neg, integral_neg] at heq
    exact (smul_eq_zero.1 (by rw [two_smul]; exact add_eq_zero_iff_eq_neg.2 heq.symm :
      (2 : ℝ) • ∫ u in S, (u : EuclideanSpace ℝ (Fin d)) ∂(volume : Measure (ℝ ∙ ν)ᗮ) = 0)
      ).resolve_left two_ne_zero
  have hdiff_zero : ∫ y in G.faceSet σ, (y - c) ∂μHE[d - 1] = 0 := by
    have hset : (∫ y in G.faceSet σ, (y - c) ∂μHE[d - 1]) =
        ∫ y in G.faceSet σ, (y - c) ∂(μHE[d - 1].restrict {x | ⟪x, ν⟫ = c₀}) := by
      simp only [Measure.restrict_restrict hmeas, inter_eq_left.2 hsub]
    rw [hset, show d - 1 = finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1 by simp,
      TauCeti.euclideanHausdorffMeasure_restrict_setOf_inner_eq hν c₀,
      (TauCeti.isometry_smul_add_coe (ν := ν) c₀).isClosedEmbedding.setIntegral_map (G.faceSet σ)]
    have heq := (measurePreserving_add_left (volume : Measure (ℝ ∙ ν)ᗮ)
      (-cperp)).setIntegral_preimage_emb (Homeomorph.addLeft (-cperp)).measurableEmbedding
      (fun u : (ℝ ∙ ν)ᗮ ↦ (u : EuclideanSpace ℝ (Fin d))) S
    rw [← hφ_pre] at heq
    change ∫ u in φ ⁻¹' G.faceSet σ, (φ u - c) ∂(volume : Measure (ℝ ∙ ν)ᗮ) = 0
    rw [show (fun u : (ℝ ∙ ν)ᗮ ↦ φ u - c) =
        (fun u : (ℝ ∙ ν)ᗮ ↦ ((-cperp + u : (ℝ ∙ ν)ᗮ) : EuclideanSpace ℝ (Fin d))) from
      funext fun u ↦ by simp only [φ, cperp, Submodule.coe_add, Submodule.coe_neg]; abel,
      heq, hI_zero]
  have hadd := integral_add (hint_id.sub (integrableOn_const hfin.ne)) (integrableOn_const hfin.ne)
  change (∫ y in G.faceSet σ, (y - c + c) ∂μHE[d - 1]) =
    (∫ y in G.faceSet σ, (y - c) ∂μHE[d - 1]) + ∫ _ in G.faceSet σ, c ∂μHE[d - 1] at hadd
  rw [setIntegral_congr_fun hmeas (fun y _ ↦ sub_add_cancel y c)] at hadd
  rw [hadd, hdiff_zero, zero_add, setIntegral_const]; rfl

private lemma frontier_domain_subset :
    frontier G.domain ⊆ G.dirBoundary ∪ closure G.neuBoundary := by
  have hdom_eq : G.domain = (EuclideanSpace.equiv (Fin d) ℝ).toHomeomorph ⁻¹'
      Set.univ.pi (fun k ↦ Ioo (0 : ℝ) (G.length k)) := by
    ext x; exact ⟨fun hx k _ ↦ hx k, fun hx k ↦ hx k trivial⟩
  have hopen : IsOpen G.domain := hdom_eq ▸ (isOpen_set_pi Set.finite_univ fun _ _ ↦
    isOpen_Ioo).preimage (EuclideanSpace.equiv (Fin d) ℝ).toHomeomorph.continuous
  have hcl : closure G.domain = G.closedDomain := by
    rw [hdom_eq, ← Homeomorph.preimage_closure, closure_pi_set]; ext x
    simp only [mem_preimage, mem_univ_pi]
    exact forall_congr' fun k ↦ by rw [closure_Ioo (G.length_pos k).ne]; rfl
  intro x hx; have hxcl : x ∈ G.closedDomain := hcl ▸ hx.1
  have hxnot : x ∉ G.domain := fun h ↦ hx.2 (hopen.interior_eq.symm ▸ h)
  change ¬ ∀ k, x k ∈ Ioo (0 : ℝ) (G.length k) at hxnot; push Not at hxnot
  obtain ⟨k, hk⟩ := hxnot
  have hk_end : x k = 0 ∨ x k = G.length k := by
    rcases (hxcl k).1.eq_or_lt with h0 | h0
    · exact Or.inl h0.symm
    · exact ((hxcl k).2.eq_or_lt).elim Or.inr fun hL ↦ absurd ⟨h0, hL⟩ hk
  let s : Bool := decide (x k = G.length k)
  have hside : x ∈ G.sideSet k s := ⟨hxcl, by
    rcases hk_end with h0 | hL
    · have hs : s = false := decide_eq_false (by linarith [G.length_pos k]); simp [hs, h0]
    · have hs : s = true := decide_eq_true hL; simp [hs, hL]⟩
  cases hb : G.isDirichlet k s
  · exact Or.inr (subset_closure (mem_iUnion.2 ⟨k, mem_iUnion.2 ⟨s, mem_iUnion.2 ⟨hb, hside⟩⟩⟩))
  · exact Or.inl (mem_iUnion.2 ⟨k, mem_iUnion.2 ⟨s, mem_iUnion.2 ⟨hb, hside⟩⟩⟩)

/-- Realize a non-uniform `d`-dimensional Cartesian grid `G` as a canonical
`PolytopalMesh` on `G.domain`. -/
@[expose] def toHybridPolytopalMesh : PolytopalMesh.{0, 0} d G.domain :=
  let A := G.toAdmissibleMesh
  { Cell := G.CellIdx, Face := G.FaceIdx, dim_pos := G.dim_pos,
    cellFintype := A.cellFintype, faceFintype := A.faceFintype, cellNonempty := A.cellNonempty,
    cell := A.cell, cell_nonempty := A.cell_nonempty, cell_isBounded := A.cell_isBounded,
    cell_subset := A.cell_subset, cell_polyhedral := A.cell_polyhedral,
    cell_pairwise_disjoint := A.cell_pairwise_disjoint,
    iUnion_closure_cell := A.iUnion_closure_cell, face := A.face, faceNormal := A.faceNormal,
    faceOffset := A.faceOffset, faceNormal_norm := A.faceNormal_norm,
    face_subset_hyperplane := A.face_subset_hyperplane, face_isClosed := A.face_isClosed,
    face_convex := A.face_convex, face_isBounded := A.face_isBounded,
    face_hausdorff_pos := A.face_hausdorff_pos, face_pairwise_null := A.face_pairwise_null,
    cellFaces := A.cellFaces, frontier_cell_eq := A.frontier_cell_eq,
    iUnion_cellFaces := A.iUnion_cellFaces, outNormal := A.outNormal,
    outNormal_norm := A.outNormal_norm, outNormal_parallel := A.outNormal_parallel,
    outNormal_strict_outward := A.outNormal_strict_outward,
    intFaces := G.intFacesFinset, extFaces := G.dirFacesFinset ∪ G.neuFacesFinset,
    disjoint_int_ext := Finset.disjoint_union_right.2 ⟨A.disjoint_int_dir, A.disjoint_int_neu⟩,
    faces_partition := by
      have h := A.faces_partition
      change (G.intFacesFinset : Set G.FaceIdx) ∪ ↑(G.dirFacesFinset ∪ G.neuFacesFinset) = univ
      rw [Finset.coe_union, ← Set.union_assoc]; exact h,
    intFaces_spec := A.intFaces_spec,
    inter_closure_cells_eq_or_null := A.inter_closure_cells_eq_or_null,
    extFaces_spec := fun σ hσ ↦ by
      rcases Finset.mem_union.1 hσ with h | h
      · exact ⟨(A.dirFaces_spec σ h).1, (A.dirFaces_spec σ h).2.1⟩
      · exact ⟨(A.neuFaces_spec σ h).1, (A.neuFaces_spec σ h).2.1⟩,
    iUnion_extFaces := by
      refine subset_antisymm (iUnion₂_subset fun σ hσ ↦ ?_) fun x hx ↦ ?_
      · rcases Finset.mem_union.1 hσ with h | h
        · exact (A.dirFaces_spec σ h).2.1
        · exact (A.neuFaces_spec σ h).2.1
      · rcases frontier_domain_subset G hx with hD | hN
        · rw [← A.iUnion_dirFaces] at hD; obtain ⟨σ, hσ, hxσ⟩ := mem_iUnion₂.1 hD
          exact mem_biUnion (Finset.mem_union_left _ hσ) hxσ
        · rw [← A.iUnion_neuFaces] at hN; obtain ⟨σ, hσ, hxσ⟩ := mem_iUnion₂.1 hN
          exact mem_biUnion (Finset.mem_union_right _ hσ) hxσ,
    center := A.center, center_injective := A.center_injective, center_mem := A.center_mem,
    faceCenter := gridFaceCenter G, faceCenter_mem := gridFaceCenter_mem G,
    faceCenter_barycenter := gridFaceCenter_barycenter G }

@[simp] theorem toHybridPolytopalMesh_cell (K : G.CellIdx) :
    (toHybridPolytopalMesh G).cell K = G.cellSet K := rfl
@[simp] theorem toHybridPolytopalMesh_face (σ : G.FaceIdx) :
    (toHybridPolytopalMesh G).face σ = G.faceSet σ := rfl
@[simp] theorem toHybridPolytopalMesh_cellFaces (K : G.CellIdx) :
    (toHybridPolytopalMesh G).cellFaces K = G.cellFacesFinset K := rfl
@[simp] theorem toHybridPolytopalMesh_center (K : G.CellIdx) :
    (toHybridPolytopalMesh G).center K = G.cellCenter K := rfl
@[simp] theorem toHybridPolytopalMesh_faceCenter (σ : G.FaceIdx) :
    (toHybridPolytopalMesh G).faceCenter σ = gridFaceCenter G σ := rfl
@[simp] theorem toHybridPolytopalMesh_intFaces :
    (toHybridPolytopalMesh G).intFaces = G.intFacesFinset := rfl
@[simp] theorem toHybridPolytopalMesh_extFaces :
    (toHybridPolytopalMesh G).extFaces = G.dirFacesFinset ∪ G.neuFacesFinset := rfl

/-- Exact cell-to-face orthogonal distance on `toHybridPolytopalMesh G`: equals half the cell
width along `σ.axis`. -/
theorem toHybridPolytopalMesh_distCellFace {K : G.CellIdx} {σ : G.FaceIdx}
    (hK : σ ∈ (toHybridPolytopalMesh G).cellFaces K) :
    (toHybridPolytopalMesh G).distCellFace K σ = G.width σ.axis (K σ.axis) / 2 := by
  have hsl : σ.slice = (K σ.axis).castSucc ∨ σ.slice = (K σ.axis).succ := by
    rw [toHybridPolytopalMesh_cellFaces] at hK
    change σ ∈ (Finset.univ : Finset (Fin d × Bool)).image (fun p ↦ G.cellSideFace K p.1 p.2) at hK
    obtain ⟨⟨k, s⟩, _, rfl⟩ := Finset.mem_image.1 hK
    cases s <;> [exact Or.inl rfl; exact Or.inr rfl]
  change |G.node σ.axis σ.slice - ⟪G.cellCenter K, basisVec σ.axis⟫| = _
  rw [inner_basisVec, show G.cellCenter K σ.axis =
    (G.node σ.axis (K σ.axis).castSucc + G.node σ.axis (K σ.axis).succ) / 2 from rfl]
  have hsucc := G.node_succ σ.axis (K σ.axis); have hpos := G.width_pos σ.axis (K σ.axis)
  rcases hsl with h | h
  · rw [h, show G.node σ.axis (K σ.axis).castSucc - (G.node σ.axis (K σ.axis).castSucc +
        G.node σ.axis (K σ.axis).succ) / 2 = -(G.width σ.axis (K σ.axis) / 2) by linarith,
      abs_neg, abs_of_pos (half_pos hpos)]
  · rw [h, show G.node σ.axis (K σ.axis).succ - (G.node σ.axis (K σ.axis).castSucc +
        G.node σ.axis (K σ.axis).succ) / 2 = G.width σ.axis (K σ.axis) / 2 by linarith,
      abs_of_pos (half_pos hpos)]

/-- Euclidean diameter bound on a Cartesian grid cell in terms of its side widths. -/
theorem toHybridPolytopalMesh_diam_cell_le (K : G.CellIdx) :
    Metric.diam ((toHybridPolytopalMesh G).cell K) ≤
      Real.sqrt (∑ k : Fin d, G.width k (K k) ^ 2) := by
  refine Metric.diam_le_of_forall_dist_le (Real.sqrt_nonneg _) fun x hx y hy ↦ ?_
  change ∀ k, x k ∈ Ioo (G.node k (K k).castSucc) (G.node k (K k).succ) at hx
  change ∀ k, y k ∈ Ioo (G.node k (K k).castSucc) (G.node k (K k).succ) at hy
  rw [EuclideanSpace.dist_eq]; refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun k _ ↦ ?_)
  have hxk := hx k; have hyk := hy k; have hsucc := G.node_succ k (K k); rw [Real.dist_eq]
  exact pow_le_pow_left₀ (abs_nonneg _)
    (abs_le.2 ⟨by linarith [hxk.1, hyk.2], by linarith [hxk.2, hyk.1]⟩) 2

end HybridMesh

/-! ### 6. Concrete 2D Non-Uniform Nontrivial Witness -/
/-- Concrete 2D non-uniform `2 × 2` Cartesian polytopal mesh with widths `(1, 1/10)` along both
axes, inheriting from `TPFA.cartesianWitness2D`. -/
private def cartesianWitness2D : PolytopalMesh.{0, 0} 2 TPFA.cartesianWitness2D.domain :=
  toHybridPolytopalMesh TPFA.cartesianWitness2D

private lemma cartesianWitness2D_width_bounds (k : Fin 2) (j : Fin 2) :
    (1 : ℝ) / 10 ≤ TPFA.cartesianWitness2D.width k j ∧ TPFA.cartesianWitness2D.width k j ≤ 1 := by
  change (1 : ℝ) / 10 ≤ (if j.1 = 0 then (1 : ℝ) else 1 / 10) ∧
    (if j.1 = 0 then (1 : ℝ) else 1 / 10) ≤ 1; split_ifs <;> norm_num

/-- Non-vacuity witness: there exists a nontrivial 2D `PolytopalMesh` on a non-uniform grid with
nonempty `intFaces`, nonempty `extFaces`, `Nontrivial` cell type, and `IsRegular 100`. -/
theorem exists_nontrivial_polytopalMesh_2D :
    ∃ (Ω : Set (EuclideanSpace ℝ (Fin 2))) (M : PolytopalMesh.{0, 0} 2 Ω),
      Nontrivial M.Cell ∧ M.intFaces.Nonempty ∧ M.extFaces.Nonempty ∧ M.IsRegular 100 := by
  let G := TPFA.cartesianWitness2D; let M : PolytopalMesh.{0, 0} 2 G.domain := cartesianWitness2D
  refine ⟨G.domain, M, ⟨⟨(fun _ ↦ (0 : Fin 2) : G.CellIdx),
      (fun _ ↦ (1 : Fin 2) : G.CellIdx), fun h ↦ absurd (congrFun h 0) (by decide)⟩⟩,
    ⟨⟨0, (1 : Fin 3), fun _ _ ↦ (0 : Fin 2)⟩, ?_⟩, M.extFaces_nonempty, ?_⟩
  · change ⟨0, (1 : Fin 3), fun _ _ ↦ (0 : Fin 2)⟩ ∈ Finset.univ.filter G.isInternalFace
    rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, by decide, by decide⟩
  · rw [PolytopalMesh.isRegular_iff, PolytopalMesh.fullRegularity_le_iff]
    have hdb : ∀ (K : G.CellIdx) (σ : G.FaceIdx),
        σ ∈ (toHybridPolytopalMesh G).cellFaces K →
        (1 : ℝ) / 20 ≤ (toHybridPolytopalMesh G).distCellFace K σ ∧
          (toHybridPolytopalMesh G).distCellFace K σ ≤ 1 / 2 := fun K σ hK ↦ by
      rw [toHybridPolytopalMesh_distCellFace G hK]
      have := cartesianWitness2D_width_bounds σ.axis (K σ.axis); exact ⟨by linarith, by linarith⟩
    refine ⟨fun σ _ K L hK hL ↦ (div_le_div₀ (by positivity) (hdb K σ hK).2 (by positivity)
        (hdb L σ hL).1).trans (by norm_num), fun K σ hσ ↦ ?_, fun K ↦ ?_⟩
    · have hdiam : Metric.diam ((toHybridPolytopalMesh G).cell K) ≤ 2 :=
        (toHybridPolytopalMesh_diam_cell_le G K).trans <| by
          have hb0 := cartesianWitness2D_width_bounds 0 (K 0)
          have hb1 := cartesianWitness2D_width_bounds 1 (K 1)
          exact (Real.sqrt_le_sqrt (by rw [Fin.sum_univ_two]; nlinarith [hb0.1, hb0.2, hb1.1,
            hb1.2] : ∑ k : Fin 2, G.width k (K k) ^ 2 ≤ 4)).trans <| by
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      exact (div_le_div₀ (by positivity) hdiam (by positivity) (hdb K σ hσ).1).trans (by norm_num)
    · have hcard : (M.cellFaces K).card ≤ 4 := by
        change ((Finset.univ : Finset (Fin 2 × Bool)).image
          (fun p ↦ G.cellSideFace K p.1 p.2)).card ≤ 4; exact Finset.card_image_le.trans (by decide)
      exact_mod_cast hcard.trans (by decide)
end PaperLib.NumericalAnalysis.HybridMimetic
