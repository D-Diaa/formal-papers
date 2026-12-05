/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumericalAnalysis.FiniteVolume.TPFA.CartesianGrid
public import PaperLib.NumericalAnalysis.FiniteVolume.TPFA.MeshCalculus

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Geometry.Euclidean.Volume.Measure

/-!
# Lowest-Order Rectangular Raviart–Thomas Space (`RT₀`) on Cartesian Grids

Constructs the foundational geometry, Lebesgue/Hausdorff measure identities, subgrid
interior/boundary face decompositions, discrete normal orientation, and canonical face-flux
parameterization of the lowest-order Raviart–Thomas finite element space $\mathrm{RT}_0$ on a
non-uniform $d$-dimensional Cartesian grid `PaperLib.NumericalAnalysis.TPFA.CartesianGrid d`.

## Main declarations

* `FiniteElement.RectangularRT0.cellVolume`, `FiniteElement.RectangularRT0.faceArea`,
  `FiniteElement.RectangularRT0.volume_cellSet`,
  `FiniteElement.RectangularRT0.hausdorffMeasure_faceSet`,
  `FiniteElement.RectangularRT0.setIntegral_cellSet_coord`
* `FiniteElement.RectangularRT0.subFaces`, `FiniteElement.RectangularRT0.subIncidentCells`,
  `FiniteElement.RectangularRT0.subInteriorFaces`,
  `FiniteElement.RectangularRT0.subBoundaryFaces`,
  `FiniteElement.RectangularRT0.cellFaceSign`, `FiniteElement.RectangularRT0.subBoundaryCell`,
  `FiniteElement.RectangularRT0.subOutSign`, `FiniteElement.RectangularRT0.subOutNormal`
* `FiniteElement.RectangularRT0.rt0CellCoord`, `FiniteElement.RectangularRT0.rt0CellField`,
  `FiniteElement.RectangularRT0.rt0Field`, `FiniteElement.RectangularRT0.rt0CellDiv`,
  `FiniteElement.RectangularRT0.inner_rt0CellField_basisVec_on_faceSet`,
  `FiniteElement.RectangularRT0.sum_sub_cellVolume_mul_rt0CellDiv`,
  `FiniteElement.RectangularRT0.sum_sub_setIntegral_cellSet_grad_add_div`,
  `FiniteElement.RectangularRT0.setIntegral_cellSet_rt0_inner`,
  `FiniteElement.RectangularRT0.setIntegral_cellSet_rt0_norm_sq_ge`
-/

@[expose] public section

noncomputable section

open MeasureTheory PaperLib.NumericalAnalysis.TPFA Set TauCeti
open scoped ENNReal RealInnerProductSpace

namespace FiniteElement.RectangularRT0

/-! ### 1. Definitional Bridges to `CartesianGrid` -/

section Bridges

variable {d : ℕ} (G : CartesianGrid d)

private lemma node_eq_sum (k : Fin d) (j : Fin (G.nCells k + 1)) :
    G.node k j =
      ∑ m ∈ (Finset.univ : Finset (Fin (G.nCells k))).filter (fun m ↦ m.1 < j.1),
        G.width k m := rfl

private lemma length_def (k : Fin d) : G.length k = G.node k (Fin.last (G.nCells k)) := rfl

@[simp, grind =]
theorem mem_domain_iff {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ G.domain ↔ ∀ k, x k ∈ Ioo (0 : ℝ) (G.length k) := Iff.rfl

@[simp, grind =]
theorem mem_closedDomain_iff {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ G.closedDomain ↔ ∀ k, x k ∈ Icc (0 : ℝ) (G.length k) := Iff.rfl

@[simp, grind =]
theorem mem_sideSet_iff {k : Fin d} {s : Bool} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ G.sideSet k s ↔ x ∈ G.closedDomain ∧ x k = if s then G.length k else 0 := Iff.rfl

@[simp, grind =]
theorem mem_cellSet_iff {K : G.CellIdx} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ G.cellSet K ↔ ∀ k, x k ∈ Ioo (G.node k (K k).castSucc) (G.node k (K k).succ) := Iff.rfl

@[simp, grind =]
theorem mem_closedCellSet_iff {K : G.CellIdx} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ G.closedCellSet K ↔
      ∀ k, x k ∈ Icc (G.node k (K k).castSucc) (G.node k (K k).succ) := Iff.rfl

@[simp, grind =]
theorem mem_faceSet_iff {σ : G.FaceIdx} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ G.faceSet σ ↔
      x σ.axis = G.node σ.axis σ.slice ∧
        ∀ m (hm : m ≠ σ.axis),
          x m ∈ Icc (G.node m (σ.trans m hm).castSucc) (G.node m (σ.trans m hm).succ) :=
  Iff.rfl

private lemma cellSideFace_def (K : G.CellIdx) (k : Fin d) (s : Bool) :
    G.cellSideFace K k s =
      ⟨k, if s then (K k).succ else (K k).castSucc, fun m _ ↦ K m⟩ := rfl

@[simp, grind =]
theorem cellSideFace_axis (K : G.CellIdx) (k : Fin d) (s : Bool) :
    (G.cellSideFace K k s).axis = k := rfl

@[simp, grind =]
theorem cellSideFace_slice (K : G.CellIdx) (k : Fin d) (s : Bool) :
    (G.cellSideFace K k s).slice = if s then (K k).succ else (K k).castSucc := rfl

@[simp, grind =]
theorem cellSideFace_trans (K : G.CellIdx) (k : Fin d) (s : Bool) {m : Fin d} (hm : m ≠ k) :
    (G.cellSideFace K k s).trans m hm = K m := rfl

private lemma cellFacesFinset_def (K : G.CellIdx) :
    G.cellFacesFinset K =
      (Finset.univ : Finset (Fin d × Bool)).image fun p ↦ G.cellSideFace K p.1 p.2 := rfl

@[simp, grind =]
theorem mem_cellFacesFinset_iff {K : G.CellIdx} {σ : G.FaceIdx} :
    σ ∈ G.cellFacesFinset K ↔
      (σ.slice = (K σ.axis).castSucc ∨ σ.slice = (K σ.axis).succ) ∧
        ∀ m (hm : m ≠ σ.axis), σ.trans m hm = K m := by
  rw [cellFacesFinset_def, Finset.mem_image]
  constructor
  · rintro ⟨⟨k, s⟩, _, rfl⟩
    refine ⟨?_, fun m hm ↦ rfl⟩
    cases s
    · left; rfl
    · right; rfl
  · rintro ⟨hsl, htr⟩
    cases σ with | mk ax sl tr =>
    rcases hsl with hsl | hsl
    · refine ⟨(ax, false), Finset.mem_univ _, ?_⟩
      simp only [cellSideFace_def, Bool.false_eq_true, ↓reduceIte,
        CartesianGrid.FaceIdx.mk.injEq, true_and]
      exact ⟨heq_of_eq hsl.symm, heq_of_eq (funext fun m ↦ funext fun hm ↦ (htr m hm).symm)⟩
    · refine ⟨(ax, true), Finset.mem_univ _, ?_⟩
      simp only [cellSideFace_def, ↓reduceIte, CartesianGrid.FaceIdx.mk.injEq, true_and]
      exact ⟨heq_of_eq hsl.symm, heq_of_eq (funext fun m ↦ funext fun hm ↦ (htr m hm).symm)⟩

theorem cellSideFace_mem_cellFacesFinset (K : G.CellIdx) (k : Fin d) (s : Bool) :
    G.cellSideFace K k s ∈ G.cellFacesFinset K := by
  rw [mem_cellFacesFinset_iff]
  refine ⟨?_, fun _ _ ↦ rfl⟩
  cases s
  · left; rfl
  · right; rfl

theorem cellSideFace_injective (K : G.CellIdx) :
    Function.Injective fun p : Fin d × Bool ↦ G.cellSideFace K p.1 p.2 := by
  rintro ⟨k₁, s₁⟩ ⟨k₂, s₂⟩ h
  have hax : k₁ = k₂ := congrArg CartesianGrid.FaceIdx.axis h
  subst hax
  have hsl := congrArg (fun σ : G.FaceIdx ↦ σ.slice.1) h
  simp only [cellSideFace_slice] at hsl
  cases s₁ <;> cases s₂ <;> simp at hsl ⊢

private lemma cellOutNormal_def (K : G.CellIdx) (σ : G.FaceIdx) :
    G.cellOutNormal K σ =
      if σ.slice = (K σ.axis).succ then
        CartesianGrid.basisVec σ.axis
      else -CartesianGrid.basisVec σ.axis := rfl

@[simp, grind =]
theorem isInternalFace_iff {σ : G.FaceIdx} :
    G.isInternalFace σ ↔ 0 < σ.slice.1 ∧ σ.slice.1 < G.nCells σ.axis := Iff.rfl

@[simp, grind =]
theorem isDirFace_iff {σ : G.FaceIdx} :
    G.isDirFace σ ↔
      (σ.slice.1 = 0 ∧ G.isDirichlet σ.axis false = true) ∨
        (σ.slice.1 = G.nCells σ.axis ∧ G.isDirichlet σ.axis true = true) := Iff.rfl

@[simp, grind =]
theorem isNeuFace_iff {σ : G.FaceIdx} :
    G.isNeuFace σ ↔
      (σ.slice.1 = 0 ∧ G.isDirichlet σ.axis false = false) ∨
        (σ.slice.1 = G.nCells σ.axis ∧ G.isDirichlet σ.axis true = false) := Iff.rfl

private lemma intFacesFinset_def : G.intFacesFinset = Finset.univ.filter G.isInternalFace := rfl

private lemma dirFacesFinset_def : G.dirFacesFinset = Finset.univ.filter G.isDirFace := rfl

private lemma neuFacesFinset_def : G.neuFacesFinset = Finset.univ.filter G.isNeuFace := rfl

@[simp, grind =]
theorem mem_intFacesFinset_iff {σ : G.FaceIdx} :
    σ ∈ G.intFacesFinset ↔ G.isInternalFace σ := by
  rw [intFacesFinset_def, Finset.mem_filter]; exact and_iff_right (Finset.mem_univ _)

@[simp, grind =]
theorem mem_dirFacesFinset_iff {σ : G.FaceIdx} :
    σ ∈ G.dirFacesFinset ↔ G.isDirFace σ := by
  rw [dirFacesFinset_def, Finset.mem_filter]; exact and_iff_right (Finset.mem_univ _)

@[simp, grind =]
theorem mem_neuFacesFinset_iff {σ : G.FaceIdx} :
    σ ∈ G.neuFacesFinset ↔ G.isNeuFace σ := by
  rw [neuFacesFinset_def, Finset.mem_filter]; exact and_iff_right (Finset.mem_univ _)

end Bridges

/-! ### 2. Cell Volumes, Face Areas, and Coordinate Integration -/

section GeometryAndMeasure

variable {d : ℕ} (G : CartesianGrid d)

/-- Exact volume $|K| = \prod_{k=0}^{d-1} w_{k, K_k}$ of cell `K`. -/
def cellVolume (K : G.CellIdx) : ℝ := ∏ k : Fin d, G.width k (K k)

theorem cellVolume_def (K : G.CellIdx) :
    cellVolume G K = ∏ k : Fin d, G.width k (K k) := rfl

theorem cellVolume_pos (K : G.CellIdx) : 0 < cellVolume G K :=
  Finset.prod_pos fun k _ ↦ G.width_pos k (K k)

/-- Exact `(d - 1)`-dimensional face area $|\sigma| = \prod_{m \ne k} w_{m, \sigma_m}$ of face
`σ`. -/
def faceArea (σ : G.FaceIdx) : ℝ :=
  ∏ m : Fin d, if hm : m = σ.axis then 1 else G.width m (σ.trans m hm)

theorem faceArea_def (σ : G.FaceIdx) :
    faceArea G σ = ∏ m : Fin d, if hm : m = σ.axis then 1 else G.width m (σ.trans m hm) := rfl

theorem faceArea_pos (σ : G.FaceIdx) : 0 < faceArea G σ :=
  Finset.prod_pos fun m _ ↦ by
    split_ifs
    · exact one_pos
    · exact G.width_pos m _

@[simp, grind =]
theorem faceArea_cellSideFace (K : G.CellIdx) (k : Fin d) (s : Bool) :
    faceArea G (G.cellSideFace K k s) = ∏ m : Fin d, if m = k then 1 else G.width m (K m) := by
  rw [faceArea_def]
  refine Finset.prod_congr rfl fun m _ ↦ ?_
  by_cases hm : m = k
  · have hm' : m = (G.cellSideFace K k s).axis := hm
    rw [dite_eq_left hm', ite_eq_left hm]
  · have hm' : m ≠ (G.cellSideFace K k s).axis := hm
    rw [dite_eq_right hm', ite_eq_right hm]; rfl

theorem faceArea_cellSideFace_mul_width (K : G.CellIdx) (k : Fin d) (s : Bool) :
    faceArea G (G.cellSideFace K k s) * G.width k (K k) = cellVolume G K := by
  rw [faceArea_cellSideFace, cellVolume_def,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k),
    ← Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ k)]
  congr 1
  simp only [↓reduceIte, one_mul]
  refine Finset.prod_congr rfl fun m hm ↦ ?_
  rw [ite_eq_right (Finset.mem_erase.1 hm).1]

theorem faceArea_mul_width_of_mem {K : G.CellIdx} {σ : G.FaceIdx}
    (hσ : σ ∈ G.cellFacesFinset K) :
    faceArea G σ * G.width σ.axis (K σ.axis) = cellVolume G K := by
  rw [mem_cellFacesFinset_iff] at hσ
  have heq : faceArea G σ = faceArea G (G.cellSideFace K σ.axis true) := by
    rw [faceArea_def, faceArea_cellSideFace]
    refine Finset.prod_congr rfl fun m _ ↦ ?_
    by_cases hm : m = σ.axis
    · have hm' : m = σ.axis := hm
      rw [dite_eq_left hm', ite_eq_left hm]
    · have hm' : m ≠ σ.axis := hm
      rw [dite_eq_right hm', ite_eq_right hm, hσ.2 m hm]
  rw [heq, faceArea_cellSideFace_mul_width]

private def orthoBasisLinearEquiv (k : Fin d) :
    (ℝ ∙ CartesianGrid.basisVec k)ᗮ ≃ₗ[ℝ] EuclideanSpace ℝ {m : Fin d // m ≠ k} where
  toFun y := WithLp.toLp 2 fun m ↦ (y : EuclideanSpace ℝ (Fin d)) m.1
  invFun z := ⟨WithLp.toLp 2 fun m ↦ if hm : m = k then 0 else z ⟨m, hm⟩, by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left, CartesianGrid.inner_basisVec]; simp⟩
  map_add' _ _ := by ext m; simp
  map_smul' _ _ := by ext m; simp
  left_inv y := by
    apply Subtype.ext; ext m
    have hyk : (y : EuclideanSpace ℝ (Fin d)) k = 0 := by
      simpa [CartesianGrid.inner_basisVec] using
        Submodule.mem_orthogonal_singleton_iff_inner_left.1 y.2
    by_cases hm : m = k
    · subst hm; simp [hyk]
    · simp [hm]
  right_inv z := by ext m; simp [m.2]

private def orthoBasisEquiv (k : Fin d) :
    (ℝ ∙ CartesianGrid.basisVec k)ᗮ ≃ₗᵢ[ℝ] EuclideanSpace ℝ {m : Fin d // m ≠ k} :=
  { orthoBasisLinearEquiv k with
    norm_map' := fun y ↦ by
      have hyk : (y : EuclideanSpace ℝ (Fin d)) k = 0 := by
        simpa [CartesianGrid.inner_basisVec] using
          Submodule.mem_orthogonal_singleton_iff_inner_left.1 y.2
      change ‖WithLp.toLp 2 fun m : {m : Fin d // m ≠ k} ↦
          (y : EuclideanSpace ℝ (Fin d)) m.1‖ = ‖(y : EuclideanSpace ℝ (Fin d))‖
      rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
      congr 1
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k), hyk, norm_zero, sq,
        mul_zero, zero_add]
      change (∑ m : {m : Fin d // m ≠ k}, ‖(y : EuclideanSpace ℝ (Fin d)) m.1‖ ^ 2) = _
      exact (Finset.sum_subtype (Finset.univ.erase k) (fun m ↦ by simp)
        (fun m ↦ ‖(y : EuclideanSpace ℝ (Fin d)) m‖ ^ 2)).symm }

private lemma pi_subtype_prod_eq_faceArea {σ : G.FaceIdx} :
    (∏ m : {m : Fin d // m ≠ σ.axis}, G.width m.1 (σ.trans m.1 m.2)) = faceArea G σ := by
  rw [faceArea_def, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ σ.axis),
    dite_eq_left rfl, one_mul, Finset.prod_subtype (p := fun m : Fin d ↦ m ≠ σ.axis)
      (Finset.univ.erase σ.axis) (by simp)
      (fun m ↦ if hm : m = σ.axis then 1 else G.width m (σ.trans m hm))]
  refine Finset.prod_congr rfl fun m _ ↦ ?_
  rw [dite_eq_right m.2]

/-- Exact ambient Lebesgue measure of cell `K`:
`volume (G.cellSet K) = ENNReal.ofReal (cellVolume G K)`. -/
theorem volume_cellSet (K : G.CellIdx) :
    volume (G.cellSet K) = ENNReal.ofReal (cellVolume G K) := by
  have hpre : (WithLp.toLp 2 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) ⁻¹' G.cellSet K =
      Set.univ.pi fun k ↦ Ioo (G.node k (K k).castSucc) (G.node k (K k).succ) := by
    ext y; simp [mem_cellSet_iff, mem_pi, mem_Ioo]
  have hmeas : MeasurableSet (G.cellSet K) := G.toAdmissibleMesh.measurableSet_cell K
  rw [← (PiLp.volume_preserving_toLp (Fin d)).measure_preimage hmeas.nullMeasurableSet, hpre,
    Real.volume_pi_Ioo,
    ← ENNReal.ofReal_prod_of_nonneg fun k _ ↦ sub_nonneg.2 (G.node_castSucc_lt_succ k (K k)).le,
    cellVolume_def]
  congr 1
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [G.node_succ k (K k)]; ring

theorem volume_real_cellSet (K : G.CellIdx) :
    volume.real (G.cellSet K) = cellVolume G K := by
  rw [measureReal_def, volume_cellSet, ENNReal.toReal_ofReal (cellVolume_pos G K).le]

theorem admissibleMesh_cellMeasure (K : G.CellIdx) :
    G.toAdmissibleMesh.cellMeasure K = cellVolume G K :=
  (AdmissibleMesh.cellMeasure_def G.toAdmissibleMesh K).trans (volume_real_cellSet G K)

/-- Exact `(d - 1)`-dimensional Euclidean Hausdorff measure of face `σ`:
`μHE[d - 1] (G.faceSet σ) = ENNReal.ofReal (faceArea G σ)`. -/
theorem hausdorffMeasure_faceSet (σ : G.FaceIdx) :
    μHE[d - 1] (G.faceSet σ) = ENNReal.ofReal (faceArea G σ) := by
  set ν := CartesianGrid.basisVec σ.axis
  set c := G.node σ.axis σ.slice
  have hν : ‖ν‖ = 1 := CartesianGrid.norm_basisVec σ.axis
  have hsub : G.faceSet σ ⊆ {x | ⟪x, ν⟫ = c} := fun x hx ↦ by
    rw [mem_faceSet_iff] at hx
    simpa [ν, c, CartesianGrid.inner_basisVec] using hx.1
  have hclosed := G.faceSet_isClosed σ
  have hmap := congrArg (fun μ : Measure (EuclideanSpace ℝ (Fin d)) ↦ μ (G.faceSet σ))
    (TauCeti.euclideanHausdorffMeasure_restrict_setOf_inner_eq hν c)
  rw [finrank_euclideanSpace_fin, Measure.restrict_apply hclosed.measurableSet,
    inter_eq_left.2 hsub, Measure.map_apply
      (TauCeti.isometry_smul_add_coe c).continuous.measurable hclosed.measurableSet] at hmap
  rw [hmap]
  let φ := orthoBasisEquiv σ.axis
  let e2 := MeasurableEquiv.toLp 2 ({m : Fin d // m ≠ σ.axis} → ℝ)
  let B : Set ({m : Fin d // m ≠ σ.axis} → ℝ) := Set.univ.pi fun m ↦
    Icc (G.node m.1 (σ.trans m.1 m.2).castSucc) (G.node m.1 (σ.trans m.1 m.2).succ)
  have hpre : φ ⁻¹' (e2.symm ⁻¹' B) =
      (fun u : (ℝ ∙ ν)ᗮ ↦ c • ν + (u : EuclideanSpace ℝ (Fin d))) ⁻¹' G.faceSet σ := by
    ext u
    have hu_ax : (u : EuclideanSpace ℝ (Fin d)) σ.axis = 0 := by
      simpa [ν, CartesianGrid.inner_basisVec] using
        Submodule.mem_orthogonal_singleton_iff_inner_left.1 u.2
    have hνm : ∀ {m : Fin d}, m ≠ σ.axis → ν m = 0 := fun hm ↦ by
      simp [ν, CartesianGrid.basisVec_apply, hm]
    have hlhs : u ∈ φ ⁻¹' (e2.symm ⁻¹' B) ↔ ∀ m : Fin d, (hm : m ≠ σ.axis) →
        (u : EuclideanSpace ℝ (Fin d)) m ∈
          Icc (G.node m (σ.trans m hm).castSucc) (G.node m (σ.trans m hm).succ) := by
      simp only [mem_preimage, B, mem_pi, mem_univ, forall_true_left, Subtype.forall]
      rfl
    rw [hlhs, mem_preimage, mem_faceSet_iff]
    refine ⟨fun h ↦ ⟨?_, fun m hm ↦ ?_⟩, fun h m hm ↦ ?_⟩
    · simp [c, ν, CartesianGrid.basisVec_apply, hu_ax]
    · simpa [hνm hm] using h m hm
    · simpa [hνm hm] using h.2 m hm
  have hmeas_box : MeasurableSet B := MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
  have hmp1 : MeasurePreserving φ volume volume := φ.measurePreserving
  have hmp2 : MeasurePreserving e2.symm volume volume :=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp _
  rw [← hpre, hmp1.measure_preimage (hmp2.measurable hmeas_box).nullMeasurableSet,
    hmp2.measure_preimage hmeas_box.nullMeasurableSet, MeasureTheory.volume_pi_pi]
  simp_rw [Real.volume_Icc]
  rw [← ENNReal.ofReal_prod_of_nonneg fun m _ ↦
      sub_nonneg.2 (G.node_castSucc_lt_succ m.1 (σ.trans m.1 m.2)).le,
    ← pi_subtype_prod_eq_faceArea G]
  congr 1
  refine Finset.prod_congr rfl fun m _ ↦ ?_
  rw [G.node_succ m.1 (σ.trans m.1 m.2)]; ring

theorem hausdorffMeasure_real_faceSet (σ : G.FaceIdx) :
    (μHE[d - 1]).real (G.faceSet σ) = faceArea G σ := by
  rw [measureReal_def, hausdorffMeasure_faceSet, ENNReal.toReal_ofReal (faceArea_pos G σ).le]

theorem admissibleMesh_faceMeasure (σ : G.FaceIdx) :
    G.toAdmissibleMesh.faceMeasure σ = faceArea G σ :=
  (AdmissibleMesh.faceMeasure_def G.toAdmissibleMesh σ).trans
    (hausdorffMeasure_real_faceSet G σ)

theorem setIntegral_cellSet_const (K : G.CellIdx) (c : ℝ) :
    ∫ _ in G.cellSet K, c = cellVolume G K * c := by
  rw [setIntegral_const, smul_eq_mul, volume_real_cellSet]

theorem setIntegral_faceSet_const (σ : G.FaceIdx) (c : ℝ) :
    ∫ _ in G.faceSet σ, c ∂μHE[d - 1] = faceArea G σ * c := by
  rw [setIntegral_const, smul_eq_mul, hausdorffMeasure_real_faceSet]

private lemma pi_subtype_eq_toLp_preimage (K : G.CellIdx) (j : Fin d) :
    (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin d ↦ ℝ) (· = j)) ⁻¹'
      ((Set.univ.pi fun m : {m : Fin d // m = j} ↦
          Ioo (G.node m.1 (K m.1).castSucc) (G.node m.1 (K m.1).succ)) ×ˢ
       (Set.univ.pi fun m : {m : Fin d // m ≠ j} ↦
          Ioo (G.node m.1 (K m.1).castSucc) (G.node m.1 (K m.1).succ))) =
      Set.univ.pi fun k ↦ Ioo (G.node k (K k).castSucc) (G.node k (K k).succ) := by
  ext y
  simp only [mem_preimage, mem_prod, mem_pi, mem_univ, forall_true_left, Subtype.forall,
    MeasurableEquiv.piEquivPiSubtypeProd, MeasurableEquiv.coe_mk, Equiv.piEquivPiSubtypeProd_apply]
  exact ⟨fun ⟨h1, h2⟩ k ↦ if hk : k = j then h1 k hk else h2 k hk,
    fun h ↦ ⟨fun k _ ↦ h k, fun k _ ↦ h k⟩⟩

private lemma pi_subtype_unique_preimage (K : G.CellIdx) (j : Fin d) :
    (MeasurableEquiv.funUnique {m : Fin d // m = j} ℝ) ⁻¹'
      Ioo (G.node j (K j).castSucc) (G.node j (K j).succ) =
      Set.univ.pi fun m : {m : Fin d // m = j} ↦
        Ioo (G.node m.1 (K m.1).castSucc) (G.node m.1 (K m.1).succ) := by
  ext u
  simp only [mem_preimage, MeasurableEquiv.funUnique_apply, mem_pi, mem_univ,
    forall_true_left, Subtype.forall]
  exact ⟨fun h m hm ↦ by subst hm; exact h, fun h ↦ h j rfl⟩

/-- Exact Fubini reduction for an integral over cell `K` of a function depending only on coordinate
`x j`: $\int_K f(x_j)\,dx = |F_{K,j}| \int_{y_{j,K_j}}^{y_{j,K_j}+w_{j,K_j}} f(t)\,dt$. -/
theorem setIntegral_cellSet_coord (K : G.CellIdx) (j : Fin d) (f : ℝ → ℝ) :
    ∫ x in G.cellSet K, f (x j) =
      faceArea G (G.cellSideFace K j true) *
        ∫ t in Ioo (G.node j (K j).castSucc) (G.node j (K j).succ), f t := by
  let a := fun k : Fin d ↦ G.node k (K k).castSucc
  let b := fun k : Fin d ↦ G.node k (K k).succ
  let eqBox : Set ({m : Fin d // m = j} → ℝ) := Set.univ.pi fun m ↦ Ioo (a m.1) (b m.1)
  let neBox : Set ({m : Fin d // m ≠ j} → ℝ) := Set.univ.pi fun m ↦ Ioo (a m.1) (b m.1)
  let e1 := MeasurableEquiv.toLp 2 (Fin d → ℝ)
  have hmp1 : MeasurePreserving e1 volume volume :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)).symm
  have heq : e1 ⁻¹' G.cellSet K = Set.univ.pi fun k ↦ Ioo (a k) (b k) := by
    ext y; simp [e1, MeasurableEquiv.coe_toLp, mem_cellSet_iff, mem_pi, a, b]
  rw [← hmp1.setIntegral_preimage_emb e1.measurableEmbedding
    (fun x : EuclideanSpace ℝ (Fin d) ↦ f (x j)) (G.cellSet K), heq]
  let e2 := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin d ↦ ℝ) (· = j)
  have hmp2 : MeasurePreserving e2 volume volume := by
    convert volume_preserving_piEquivPiSubtypeProd (fun _ : Fin d ↦ ℝ) (· = j)
  have hfn : (fun y : Fin d → ℝ ↦ f ((e1 y) j)) =
      (fun p : ({m : Fin d // m = j} → ℝ) × ({m : Fin d // m ≠ j} → ℝ) ↦
        f (p.1 ⟨j, rfl⟩) * (1 : ℝ)) ∘ e2 := by
    ext y; simp [e1, e2, MeasurableEquiv.piEquivPiSubtypeProd]
  have hpre2 : e2 ⁻¹' (eqBox ×ˢ neBox) = Set.univ.pi fun k ↦ Ioo (a k) (b k) :=
    pi_subtype_eq_toLp_preimage G K j
  rw [← hpre2, hfn]
  change ∫ y in e2 ⁻¹' (eqBox ×ˢ neBox),
      (fun p : ({m : Fin d // m = j} → ℝ) × ({m : Fin d // m ≠ j} → ℝ) ↦
        f (p.1 ⟨j, rfl⟩) * (1 : ℝ)) (e2 y) = _
  rw [hmp2.setIntegral_preimage_emb e2.measurableEmbedding
      (fun p : ({m : Fin d // m = j} → ℝ) × ({m : Fin d // m ≠ j} → ℝ) ↦
        f (p.1 ⟨j, rfl⟩) * (1 : ℝ)) (eqBox ×ˢ neBox),
    Measure.volume_eq_prod, setIntegral_prod_mul (μ := volume) (ν := volume)
      (fun p ↦ f (p ⟨j, rfl⟩)) (fun _ ↦ 1) eqBox neBox]
  have hvol_ne : (∫ _ in neBox, (1 : ℝ)) = faceArea G (G.cellSideFace K j true) := by
    rw [setIntegral_const, smul_eq_mul, mul_one, measureReal_def, Real.volume_pi_Ioo,
      ENNReal.toReal_prod, faceArea_cellSideFace]
    have hprod_ne : (∏ m : {m : Fin d // m ≠ j}, (ENNReal.ofReal (b m.1 - a m.1)).toReal) =
        ∏ m : {m : Fin d // m ≠ j}, G.width m.1 (K m.1) := by
      refine Finset.prod_congr rfl fun m _ ↦ ?_
      rw [ENNReal.toReal_ofReal (sub_nonneg.2 (G.node_castSucc_lt_succ m.1 (K m.1)).le)]
      change G.node m.1 (K m.1).succ - G.node m.1 (K m.1).castSucc = G.width m.1 (K m.1)
      rw [G.node_succ m.1 (K m.1)]; ring
    have h1 : (∏ m ∈ Finset.univ.erase j, if m = j then (1 : ℝ) else G.width m (K m)) =
        ∏ m ∈ Finset.univ.erase j, G.width m (K m) :=
      Finset.prod_congr rfl fun m hm ↦ ite_eq_right (Finset.mem_erase.1 hm).1
    rw [hprod_ne, ← Finset.prod_subtype (p := fun m : Fin d ↦ m ≠ j) (Finset.univ.erase j)
        (by simp) fun m ↦ G.width m (K m), ← h1]
    have hmul := Finset.mul_prod_erase Finset.univ
      (fun m : Fin d ↦ if m = j then (1 : ℝ) else G.width m (K m)) (Finset.mem_univ j)
    simpa using hmul
  let e3 := MeasurableEquiv.funUnique {m : Fin d // m = j} ℝ
  have hmp3 : MeasurePreserving e3 volume volume := by
    convert volume_preserving_funUnique {m : Fin d // m = j} ℝ
  have hpre3 : e3 ⁻¹' Ioo (a j) (b j) = eqBox := pi_subtype_unique_preimage G K j
  have hint_eq : ∫ u in eqBox, f (u ⟨j, rfl⟩) = ∫ t in Ioo (a j) (b j), f t := by
    rw [← hpre3]
    change ∫ u in e3 ⁻¹' Ioo (a j) (b j), f (e3 u) = ∫ t in Ioo (a j) (b j), f t
    exact hmp3.setIntegral_preimage_emb e3.measurableEmbedding f (Ioo (a j) (b j))
  rw [hvol_ne, hint_eq, mul_comm]

end GeometryAndMeasure

/-! ### 3. Subgrid Face Classification and Outward Orientation -/

section Subgrid

variable {d : ℕ} (G : CartesianGrid d)

/-- Lower adjacent cell of face `σ` (defined when `0 < σ.slice.1`). -/
def faceLowerCell (σ : G.FaceIdx) (h : 0 < σ.slice.1) : G.CellIdx :=
  fun m ↦ if hm : m = σ.axis then hm ▸ ⟨σ.slice.1 - 1, by have := σ.slice.2; omega⟩ else
    σ.trans m hm

/-- Upper adjacent cell of face `σ` (defined when `σ.slice.1 < G.nCells σ.axis`). -/
def faceUpperCell (σ : G.FaceIdx) (h : σ.slice.1 < G.nCells σ.axis) : G.CellIdx :=
  fun m ↦ if hm : m = σ.axis then hm ▸ ⟨σ.slice.1, h⟩ else σ.trans m hm

theorem faceLowerCell_axis (σ : G.FaceIdx) (h : 0 < σ.slice.1) :
    (faceLowerCell G σ h σ.axis).1 + 1 = σ.slice.1 := by
  simp only [faceLowerCell, ↓reduceDIte]; omega

theorem faceUpperCell_axis (σ : G.FaceIdx) (h : σ.slice.1 < G.nCells σ.axis) :
    (faceUpperCell G σ h σ.axis).1 = σ.slice.1 := by
  simp only [faceUpperCell, ↓reduceDIte]

private lemma faceLowerCell_ne (σ : G.FaceIdx) (h : 0 < σ.slice.1) {m : Fin d}
    (hm : m ≠ σ.axis) : faceLowerCell G σ h m = σ.trans m hm :=
  dite_eq_right hm

private lemma faceUpperCell_ne (σ : G.FaceIdx) (h : σ.slice.1 < G.nCells σ.axis) {m : Fin d}
    (hm : m ≠ σ.axis) : faceUpperCell G σ h m = σ.trans m hm :=
  dite_eq_right hm

theorem faceLowerCell_mem_cellFacesFinset (σ : G.FaceIdx) (h : 0 < σ.slice.1) :
    σ ∈ G.cellFacesFinset (faceLowerCell G σ h) := by
  rw [mem_cellFacesFinset_iff]
  refine ⟨Or.inr (Fin.ext ?_), fun m hm ↦ (faceLowerCell_ne G σ h hm).symm⟩
  rw [Fin.val_succ]; exact (faceLowerCell_axis G σ h).symm

theorem faceUpperCell_mem_cellFacesFinset (σ : G.FaceIdx) (h : σ.slice.1 < G.nCells σ.axis) :
    σ ∈ G.cellFacesFinset (faceUpperCell G σ h) := by
  rw [mem_cellFacesFinset_iff]
  refine ⟨Or.inl (Fin.ext ?_), fun m hm ↦ (faceUpperCell_ne G σ h hm).symm⟩
  rw [Fin.val_castSucc]; exact (faceUpperCell_axis G σ h).symm

theorem mem_cellFacesFinset_iff_eq_lower_or_upper {σ : G.FaceIdx} {K : G.CellIdx} :
    σ ∈ G.cellFacesFinset K ↔
      (∃ h : 0 < σ.slice.1, K = faceLowerCell G σ h) ∨
        (∃ h : σ.slice.1 < G.nCells σ.axis, K = faceUpperCell G σ h) := by
  constructor
  · intro hK
    rw [mem_cellFacesFinset_iff] at hK
    rcases hK.1 with hlo | hhi
    · right
      have hlt : σ.slice.1 < G.nCells σ.axis := by rw [hlo]; exact (K σ.axis).2
      refine ⟨hlt, funext fun m ↦ ?_⟩
      by_cases hm : m = σ.axis
      · subst hm
        exact Fin.ext (by
          simpa [faceUpperCell] using (congrArg Fin.val hlo).symm)
      · rw [faceUpperCell_ne G σ hlt hm, hK.2 m hm]
    · left
      have hpos : 0 < σ.slice.1 := by rw [hhi, Fin.val_succ]; exact Nat.succ_pos _
      refine ⟨hpos, funext fun m ↦ ?_⟩
      by_cases hm : m = σ.axis
      · subst hm
        exact Fin.ext (by
          have hval : σ.slice.1 = (K σ.axis).1 + 1 := congrArg Fin.val hhi
          have hax := faceLowerCell_axis G σ hpos
          omega)
      · rw [faceLowerCell_ne G σ hpos hm, hK.2 m hm]
  · rintro (⟨h, rfl⟩ | ⟨h, rfl⟩)
    · exact faceLowerCell_mem_cellFacesFinset G σ h
    · exact faceUpperCell_mem_cellFacesFinset G σ h

theorem faceLowerCell_ne_faceUpperCell (σ : G.FaceIdx) (h0 : 0 < σ.slice.1)
    (hN : σ.slice.1 < G.nCells σ.axis) :
    faceLowerCell G σ h0 ≠ faceUpperCell G σ hN := fun heq ↦ by
  have h1 := faceLowerCell_axis G σ h0
  have h2 := faceUpperCell_axis G σ hN
  rw [heq] at h1; omega

/-- Faces incident to at least one cell in subgrid `S : Finset G.CellIdx`. -/
def subFaces (S : Finset G.CellIdx) : Finset G.FaceIdx := S.biUnion G.cellFacesFinset

theorem subFaces_def (S : Finset G.CellIdx) :
    subFaces G S = S.biUnion G.cellFacesFinset := rfl

@[simp, grind =]
theorem mem_subFaces_iff {S : Finset G.CellIdx} {σ : G.FaceIdx} :
    σ ∈ subFaces G S ↔ ∃ K ∈ S, σ ∈ G.cellFacesFinset K := by
  rw [subFaces_def, Finset.mem_biUnion]

theorem cellSideFace_mem_subFaces {S : Finset G.CellIdx} {K : G.CellIdx} (hK : K ∈ S)
    (k : Fin d) (s : Bool) : G.cellSideFace K k s ∈ subFaces G S :=
  (mem_subFaces_iff G).2 ⟨K, hK, cellSideFace_mem_cellFacesFinset G K k s⟩

/-- Cells of subgrid `S` incident to face `σ`. -/
def subIncidentCells (S : Finset G.CellIdx) (σ : G.FaceIdx) : Finset G.CellIdx :=
  S.filter fun K ↦ σ ∈ G.cellFacesFinset K

@[simp, grind =]
theorem mem_subIncidentCells_iff {S : Finset G.CellIdx} {σ : G.FaceIdx} {K : G.CellIdx} :
    K ∈ subIncidentCells G S σ ↔ K ∈ S ∧ σ ∈ G.cellFacesFinset K :=
  Finset.mem_filter

theorem card_subIncidentCells_le_two (S : Finset G.CellIdx) (σ : G.FaceIdx) :
    (subIncidentCells G S σ).card ≤ 2 := by
  classical
  by_cases h0 : 0 < σ.slice.1 <;> by_cases hN : σ.slice.1 < G.nCells σ.axis
  · refine (Finset.card_le_card
        (t := {faceLowerCell G σ h0, faceUpperCell G σ hN}) fun K hK ↦ ?_).trans
      Finset.card_le_two
    rw [mem_subIncidentCells_iff, mem_cellFacesFinset_iff_eq_lower_or_upper] at hK
    rcases hK.2 with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp
  · refine (Finset.card_le_card (t := {faceLowerCell G σ h0}) fun K hK ↦ ?_).trans (by simp)
    rw [mem_subIncidentCells_iff, mem_cellFacesFinset_iff_eq_lower_or_upper] at hK
    rcases hK.2 with ⟨_, rfl⟩ | ⟨hN', _⟩
    · simp
    · exact absurd hN' hN
  · refine (Finset.card_le_card (t := {faceUpperCell G σ hN}) fun K hK ↦ ?_).trans (by simp)
    rw [mem_subIncidentCells_iff, mem_cellFacesFinset_iff_eq_lower_or_upper] at hK
    rcases hK.2 with ⟨h0', _⟩ | ⟨_, rfl⟩
    · exact absurd h0' h0
    · simp
  · have : subIncidentCells G S σ = ∅ := by
      ext K; rw [mem_subIncidentCells_iff, mem_cellFacesFinset_iff_eq_lower_or_upper]
      simp only [Finset.notMem_empty, iff_false, not_and]
      intro _
      rintro (⟨h0', _⟩ | ⟨hN', _⟩)
      · exact h0 h0'
      · exact hN hN'
    simp [this]

/-- Faces separating two distinct cells belonging to `S`. -/
def subInteriorFaces (S : Finset G.CellIdx) : Finset G.FaceIdx :=
  (subFaces G S).filter fun σ ↦ (subIncidentCells G S σ).card = 2

/-- Faces bounding `S` (incident to a unique cell in `S`). -/
def subBoundaryFaces (S : Finset G.CellIdx) : Finset G.FaceIdx :=
  (subFaces G S).filter fun σ ↦ (subIncidentCells G S σ).card = 1

theorem subInteriorFaces_def (S : Finset G.CellIdx) :
    subInteriorFaces G S = (subFaces G S).filter fun σ ↦ (subIncidentCells G S σ).card = 2 := rfl

theorem subBoundaryFaces_def (S : Finset G.CellIdx) :
    subBoundaryFaces G S = (subFaces G S).filter fun σ ↦ (subIncidentCells G S σ).card = 1 := rfl

@[simp, grind =]
theorem mem_subInteriorFaces_iff {S : Finset G.CellIdx} {σ : G.FaceIdx} :
    σ ∈ subInteriorFaces G S ↔ σ ∈ subFaces G S ∧ (subIncidentCells G S σ).card = 2 :=
  Finset.mem_filter

@[simp, grind =]
theorem mem_subBoundaryFaces_iff {S : Finset G.CellIdx} {σ : G.FaceIdx} :
    σ ∈ subBoundaryFaces G S ↔ σ ∈ subFaces G S ∧ (subIncidentCells G S σ).card = 1 :=
  Finset.mem_filter

theorem card_subIncidentCells_pos_of_mem {S : Finset G.CellIdx} {σ : G.FaceIdx}
    (hσ : σ ∈ subFaces G S) : 0 < (subIncidentCells G S σ).card := by
  obtain ⟨K, hKS, hKσ⟩ := (mem_subFaces_iff G).1 hσ
  exact Finset.card_pos.2 ⟨K, (mem_subIncidentCells_iff G).2 ⟨hKS, hKσ⟩⟩

theorem disjoint_subInteriorFaces_subBoundaryFaces (S : Finset G.CellIdx) :
    Disjoint (subInteriorFaces G S) (subBoundaryFaces G S) := by
  rw [Finset.disjoint_left]
  intro σ h1 h2
  rw [mem_subInteriorFaces_iff] at h1
  rw [mem_subBoundaryFaces_iff] at h2
  omega

theorem subInteriorFaces_union_subBoundaryFaces (S : Finset G.CellIdx) :
    subInteriorFaces G S ∪ subBoundaryFaces G S = subFaces G S := by
  ext σ
  simp only [Finset.mem_union, mem_subInteriorFaces_iff, mem_subBoundaryFaces_iff]
  constructor
  · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  · intro hσ
    have hpos := card_subIncidentCells_pos_of_mem G hσ
    have hle := card_subIncidentCells_le_two G S σ
    have hcard : (subIncidentCells G S σ).card = 1 ∨ (subIncidentCells G S σ).card = 2 := by omega
    rcases hcard with h1 | h2
    · exact Or.inr ⟨hσ, h1⟩
    · exact Or.inl ⟨hσ, h2⟩

theorem mem_subInteriorFaces_iff_lower_upper {S : Finset G.CellIdx} {σ : G.FaceIdx} :
    σ ∈ subInteriorFaces G S ↔
      ∃ (h0 : 0 < σ.slice.1) (hN : σ.slice.1 < G.nCells σ.axis),
        faceLowerCell G σ h0 ∈ S ∧ faceUpperCell G σ hN ∈ S := by
  rw [mem_subInteriorFaces_iff]
  constructor
  · rintro ⟨hσ, hcard⟩
    by_cases h0 : 0 < σ.slice.1 <;> by_cases hN : σ.slice.1 < G.nCells σ.axis
    · have hsub : subIncidentCells G S σ ⊆ {faceLowerCell G σ h0, faceUpperCell G σ hN} := by
        intro K hK
        rw [mem_subIncidentCells_iff, mem_cellFacesFinset_iff_eq_lower_or_upper] at hK
        rcases hK.2 with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp
      have hne := faceLowerCell_ne_faceUpperCell G σ h0 hN
      have heq := Finset.eq_of_subset_of_card_le hsub (by simp [hcard, hne])
      have hL : faceLowerCell G σ h0 ∈ S :=
        ((mem_subIncidentCells_iff G).1 (heq ▸ Finset.mem_insert_self _ _)).1
      have hU : faceUpperCell G σ hN ∈ S :=
        ((mem_subIncidentCells_iff G).1 (heq ▸ Finset.mem_insert_of_mem
          (Finset.mem_singleton_self _))).1
      exact ⟨h0, hN, hL, hU⟩
    · exfalso
      have hle : (subIncidentCells G S σ).card ≤ 1 :=
        (Finset.card_le_card (t := {faceLowerCell G σ h0}) fun K hK ↦ by
          rw [mem_subIncidentCells_iff, mem_cellFacesFinset_iff_eq_lower_or_upper] at hK
          rcases hK.2 with ⟨_, rfl⟩ | ⟨hN', _⟩
          · exact Finset.mem_singleton_self _
          · exact absurd hN' hN).trans (by simp)
      omega
    · exfalso
      have hle : (subIncidentCells G S σ).card ≤ 1 :=
        (Finset.card_le_card (t := {faceUpperCell G σ hN}) fun K hK ↦ by
          rw [mem_subIncidentCells_iff, mem_cellFacesFinset_iff_eq_lower_or_upper] at hK
          rcases hK.2 with ⟨h0', _⟩ | ⟨_, rfl⟩
          · exact absurd h0' h0
          · exact Finset.mem_singleton_self _).trans (by simp)
      omega
    · exfalso
      obtain ⟨K, -, hKσ⟩ := (mem_subFaces_iff G).1 hσ
      rw [mem_cellFacesFinset_iff_eq_lower_or_upper] at hKσ
      rcases hKσ with ⟨h0', _⟩ | ⟨hN', _⟩
      · exact h0 h0'
      · exact hN hN'
  · rintro ⟨h0, hN, hL, hU⟩
    have heq : subIncidentCells G S σ = {faceLowerCell G σ h0, faceUpperCell G σ hN} := by
      ext K; rw [mem_subIncidentCells_iff, mem_cellFacesFinset_iff_eq_lower_or_upper]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨_, ⟨_, rfl⟩ | ⟨_, rfl⟩⟩ <;> [left; right] <;> rfl
      · rintro (rfl | rfl)
        · exact ⟨hL, Or.inl ⟨h0, rfl⟩⟩
        · exact ⟨hU, Or.inr ⟨hN, rfl⟩⟩
    refine ⟨(mem_subFaces_iff G).2 ⟨faceLowerCell G σ h0, hL,
      faceLowerCell_mem_cellFacesFinset G σ h0⟩, ?_⟩
    rw [heq, Finset.card_pair (faceLowerCell_ne_faceUpperCell G σ h0 hN)]

theorem subInteriorFaces_subset_intFaces (S : Finset G.CellIdx) :
    subInteriorFaces G S ⊆ G.intFacesFinset := fun σ hσ ↦ by
  obtain ⟨h0, hN, -⟩ := (mem_subInteriorFaces_iff_lower_upper G).1 hσ
  exact (mem_intFacesFinset_iff G).2 ((isInternalFace_iff G).2 ⟨h0, hN⟩)

theorem subInteriorFaces_univ : subInteriorFaces G Finset.univ = G.intFacesFinset := by
  ext σ
  rw [mem_subInteriorFaces_iff_lower_upper, mem_intFacesFinset_iff, isInternalFace_iff]
  exact ⟨fun ⟨h0, hN, _⟩ ↦ ⟨h0, hN⟩, fun ⟨h0, hN⟩ ↦ ⟨h0, hN, Finset.mem_univ _, Finset.mem_univ _⟩⟩

theorem subBoundaryFaces_univ :
    subBoundaryFaces G Finset.univ = G.dirFacesFinset ∪ G.neuFacesFinset := by
  ext σ
  have hpart : σ ∈ G.intFacesFinset ∨ σ ∈ G.dirFacesFinset ∪ G.neuFacesFinset := by
    rw [Finset.mem_union, mem_intFacesFinset_iff, mem_dirFacesFinset_iff, mem_neuFacesFinset_iff,
      isInternalFace_iff, isDirFace_iff, isNeuFace_iff]
    have hle := σ.slice.2
    by_cases h0 : σ.slice.1 = 0
    · right
      cases hb : G.isDirichlet σ.axis false
      · exact Or.inr (Or.inl ⟨h0, rfl⟩)
      · exact Or.inl (Or.inl ⟨h0, rfl⟩)
    · by_cases hN : σ.slice.1 = G.nCells σ.axis
      · right
        cases hb : G.isDirichlet σ.axis true
        · exact Or.inr (Or.inr ⟨hN, rfl⟩)
        · exact Or.inl (Or.inr ⟨hN, rfl⟩)
      · left; omega
  have hsub : σ ∈ subFaces G Finset.univ := by
    by_cases hN : σ.slice.1 < G.nCells σ.axis
    · exact (mem_subFaces_iff G).2 ⟨faceUpperCell G σ hN, Finset.mem_univ _,
        faceUpperCell_mem_cellFacesFinset G σ hN⟩
    · have h0 : 0 < σ.slice.1 := by have := G.nCells_pos σ.axis; have := σ.slice.2; omega
      exact (mem_subFaces_iff G).2 ⟨faceLowerCell G σ h0, Finset.mem_univ _,
        faceLowerCell_mem_cellFacesFinset G σ h0⟩
  have hdisj : σ ∈ G.intFacesFinset → σ ∉ G.dirFacesFinset ∪ G.neuFacesFinset := by
    rw [Finset.mem_union, mem_intFacesFinset_iff, mem_dirFacesFinset_iff, mem_neuFacesFinset_iff,
      isInternalFace_iff, isDirFace_iff, isNeuFace_iff]
    rintro ⟨h0, hN⟩ (⟨⟨h, _⟩ | ⟨h, _⟩⟩ | ⟨⟨h, _⟩ | ⟨h, _⟩⟩) <;> omega
  constructor
  · intro hσ
    rcases hpart with hi | hd
    · exfalso
      rw [← subInteriorFaces_univ G] at hi
      exact (Finset.disjoint_left.1 (disjoint_subInteriorFaces_subBoundaryFaces G _) hi hσ)
    · exact hd
  · intro hσ
    have hnot : σ ∉ subInteriorFaces G Finset.univ := fun hi ↦ by
      rw [subInteriorFaces_univ] at hi; exact hdisj hi hσ
    have hu := subInteriorFaces_union_subBoundaryFaces G Finset.univ
    rw [← hu] at hsub
    exact (Finset.mem_union.1 hsub).resolve_left hnot

/-- Sign `+1` or `-1` relating cell `K`'s outward normal to `+e_{σ.axis}` on face `σ`. -/
def cellFaceSign (K : G.CellIdx) (σ : G.FaceIdx) : ℝ :=
  if σ.slice = (K σ.axis).succ then 1 else -1

theorem cellFaceSign_def (K : G.CellIdx) (σ : G.FaceIdx) :
    cellFaceSign G K σ = if σ.slice = (K σ.axis).succ then 1 else -1 := rfl

@[simp, grind =]
theorem cellFaceSign_cellSideFace_false (K : G.CellIdx) (k : Fin d) :
    cellFaceSign G K (G.cellSideFace K k false) = -1 := by
  rw [cellFaceSign_def]
  change (if (K k).castSucc = (K k).succ then (1 : ℝ) else -1) = -1
  exact ite_eq_right (Fin.castSucc_lt_succ (i := K k)).ne

@[simp, grind =]
theorem cellFaceSign_cellSideFace_true (K : G.CellIdx) (k : Fin d) :
    cellFaceSign G K (G.cellSideFace K k true) = 1 := by
  rw [cellFaceSign_def]
  change (if (K k).succ = (K k).succ then (1 : ℝ) else -1) = 1
  exact ite_eq_left rfl

theorem cellFaceSign_sq (K : G.CellIdx) (σ : G.FaceIdx) : (cellFaceSign G K σ) ^ 2 = 1 := by
  rw [cellFaceSign_def]; split_ifs <;> norm_num

theorem cellOutNormal_eq_smul_basisVec (K : G.CellIdx) (σ : G.FaceIdx) :
    G.cellOutNormal K σ = cellFaceSign G K σ • CartesianGrid.basisVec σ.axis := by
  rw [cellOutNormal_def, cellFaceSign_def]
  split_ifs <;> simp

theorem cellFaceSign_int_add_eq_zero {σ : G.FaceIdx} (h0 : 0 < σ.slice.1)
    (hN : σ.slice.1 < G.nCells σ.axis) :
    cellFaceSign G (faceLowerCell G σ h0) σ + cellFaceSign G (faceUpperCell G σ hN) σ = 0 := by
  rw [cellFaceSign_def, cellFaceSign_def,
    ite_eq_left (Fin.ext (by rw [Fin.val_succ, faceLowerCell_axis G σ h0])),
    ite_eq_right fun h ↦ by
      have := congrArg Fin.val h; rw [Fin.val_succ, faceUpperCell_axis] at this; omega]
  ring

theorem cellFaceSign_subInteriorFaces_add {S : Finset G.CellIdx} {σ : G.FaceIdx}
    (hσ : σ ∈ subInteriorFaces G S) :
    ∑ K ∈ subIncidentCells G S σ, cellFaceSign G K σ = 0 := by
  obtain ⟨h0, hN, hL, hU⟩ := (mem_subInteriorFaces_iff_lower_upper G).1 hσ
  have heq : subIncidentCells G S σ = {faceLowerCell G σ h0, faceUpperCell G σ hN} := by
    ext K; rw [mem_subIncidentCells_iff, mem_cellFacesFinset_iff_eq_lower_or_upper]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨_, ⟨_, rfl⟩ | ⟨_, rfl⟩⟩ <;> [left; right] <;> rfl
    · rintro (rfl | rfl)
      · exact ⟨hL, Or.inl ⟨h0, rfl⟩⟩
      · exact ⟨hU, Or.inr ⟨hN, rfl⟩⟩
  rw [heq, Finset.sum_pair (faceLowerCell_ne_faceUpperCell G σ h0 hN)]
  exact cellFaceSign_int_add_eq_zero G h0 hN

/-- Canonical unique cell in `S` incident to boundary face `σ ∈ subBoundaryFaces G S`
(arbitrary default if `σ ∉ subBoundaryFaces G S`). -/
def subBoundaryCell (S : Finset G.CellIdx) (σ : G.FaceIdx) : G.CellIdx := by
  classical
  exact if h : (subIncidentCells G S σ).Nonempty then h.choose else fun k ↦ ⟨0, G.nCells_pos k⟩

theorem subBoundaryCell_mem {S : Finset G.CellIdx} {σ : G.FaceIdx}
    (hσ : σ ∈ subBoundaryFaces G S) : subBoundaryCell G S σ ∈ S := by
  classical
  have hne : (subIncidentCells G S σ).Nonempty := Finset.card_pos.1 (by
    rw [((mem_subBoundaryFaces_iff G).1 hσ).2]; exact one_pos)
  rw [subBoundaryCell, dite_eq_left hne]
  exact ((mem_subIncidentCells_iff G).1 hne.choose_spec).1

theorem subBoundaryCell_mem_cellFacesFinset {S : Finset G.CellIdx} {σ : G.FaceIdx}
    (hσ : σ ∈ subBoundaryFaces G S) : σ ∈ G.cellFacesFinset (subBoundaryCell G S σ) := by
  classical
  have hne : (subIncidentCells G S σ).Nonempty := Finset.card_pos.1 (by
    rw [((mem_subBoundaryFaces_iff G).1 hσ).2]; exact one_pos)
  rw [subBoundaryCell, dite_eq_left hne]
  exact ((mem_subIncidentCells_iff G).1 hne.choose_spec).2

theorem eq_subBoundaryCell_of_mem {S : Finset G.CellIdx} {σ : G.FaceIdx}
    (hσ : σ ∈ subBoundaryFaces G S) {K : G.CellIdx} (hKS : K ∈ S)
    (hKσ : σ ∈ G.cellFacesFinset K) : K = subBoundaryCell G S σ := by
  have h1 := ((mem_subBoundaryFaces_iff G).1 hσ).2
  obtain ⟨L, hL⟩ := Finset.card_eq_one.1 h1
  have hKmem : K ∈ subIncidentCells G S σ := (mem_subIncidentCells_iff G).2 ⟨hKS, hKσ⟩
  have hBmem : subBoundaryCell G S σ ∈ subIncidentCells G S σ :=
    (mem_subIncidentCells_iff G).2
      ⟨subBoundaryCell_mem G hσ, subBoundaryCell_mem_cellFacesFinset G hσ⟩
  rw [hL, Finset.mem_singleton] at hKmem hBmem
  exact hKmem.trans hBmem.symm

/-- Outward normal sign `±1` of subgrid `S` relative to `+e_{σ.axis}` on boundary face `σ`. -/
def subOutSign (S : Finset G.CellIdx) (σ : G.FaceIdx) : ℝ :=
  cellFaceSign G (subBoundaryCell G S σ) σ

theorem subOutSign_def (S : Finset G.CellIdx) (σ : G.FaceIdx) :
    subOutSign G S σ = cellFaceSign G (subBoundaryCell G S σ) σ := rfl

theorem subOutSign_sq (S : Finset G.CellIdx) (σ : G.FaceIdx) : (subOutSign G S σ) ^ 2 = 1 :=
  cellFaceSign_sq G _ _

/-- Outward unit normal vector of subgrid `S` on boundary face `σ`. -/
def subOutNormal (S : Finset G.CellIdx) (σ : G.FaceIdx) : EuclideanSpace ℝ (Fin d) :=
  subOutSign G S σ • CartesianGrid.basisVec σ.axis

theorem subOutNormal_def (S : Finset G.CellIdx) (σ : G.FaceIdx) :
    subOutNormal G S σ = subOutSign G S σ • CartesianGrid.basisVec σ.axis := rfl

theorem subOutNormal_eq_cellOutNormal {S : Finset G.CellIdx} {σ : G.FaceIdx}
    {K : G.CellIdx} (hσ : σ ∈ subBoundaryFaces G S) (hKS : K ∈ S)
    (hKσ : σ ∈ G.cellFacesFinset K) : subOutNormal G S σ = G.cellOutNormal K σ := by
  rw [subOutNormal_def, subOutSign_def, ← eq_subBoundaryCell_of_mem G hσ hKS hKσ,
    cellOutNormal_eq_smul_basisVec]

end Subgrid

/-! ### 4. Canonical `RT₀` Basis Fields, Traces, Divergence, and Inner Products -/

section RT0Fields

variable {d : ℕ} (G : CartesianGrid d)

/-- `j`-th coordinate profile of the cellwise $\mathrm{RT}_0$ vector field associated with face
fluxes `φ : G.FaceIdx → ℝ` on cell `K`. -/
def rt0CellCoord (φ : G.FaceIdx → ℝ) (K : G.CellIdx) (j : Fin d) (t : ℝ) : ℝ :=
  ((t - G.node j (K j).castSucc) * φ (G.cellSideFace K j true) +
   (G.node j (K j).succ - t) * φ (G.cellSideFace K j false)) / G.width j (K j)

theorem rt0CellCoord_def (φ : G.FaceIdx → ℝ) (K : G.CellIdx) (j : Fin d) (t : ℝ) :
    rt0CellCoord G φ K j t =
      ((t - G.node j (K j).castSucc) * φ (G.cellSideFace K j true) +
       (G.node j (K j).succ - t) * φ (G.cellSideFace K j false)) / G.width j (K j) := rfl

/-- Cellwise $\mathrm{RT}_0$ vector field $\mathbf{v}_\phi|_K$ determined by face normal fluxes
`φ : G.FaceIdx → ℝ`. -/
def rt0CellField (φ : G.FaceIdx → ℝ) (K : G.CellIdx) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun j ↦ rt0CellCoord G φ K j (x j)

@[simp, grind =]
theorem rt0CellField_apply (φ : G.FaceIdx → ℝ) (K : G.CellIdx)
    (x : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    rt0CellField G φ K x j = rt0CellCoord G φ K j (x j) := rfl

@[simp, grind =]
theorem rt0CellField_zero (K : G.CellIdx) (x : EuclideanSpace ℝ (Fin d)) :
    rt0CellField G 0 K x = 0 := by
  ext j; simp [rt0CellCoord_def]

@[simp, grind =]
theorem rt0CellField_add (φ ψ : G.FaceIdx → ℝ) (K : G.CellIdx) (x : EuclideanSpace ℝ (Fin d)) :
    rt0CellField G (φ + ψ) K x = rt0CellField G φ K x + rt0CellField G ψ K x := by
  ext j; simp only [rt0CellField_apply, Pi.add_apply, PiLp.add_apply, rt0CellCoord_def]; ring

@[simp, grind =]
theorem rt0CellField_smul (c : ℝ) (φ : G.FaceIdx → ℝ) (K : G.CellIdx)
    (x : EuclideanSpace ℝ (Fin d)) :
    rt0CellField G (c • φ) K x = c • rt0CellField G φ K x := by
  ext j; simp only [rt0CellField_apply, Pi.smul_apply, smul_eq_mul, PiLp.smul_apply,
    rt0CellCoord_def]; ring

private lemma rt0CellField_eq_sum_basisVec (φ : G.FaceIdx → ℝ) (K : G.CellIdx) :
    rt0CellField G φ K =
      fun y ↦ ∑ j : Fin d, rt0CellCoord G φ K j (y j) • CartesianGrid.basisVec j := by
  ext y m
  rw [rt0CellField_apply, WithLp.ofLp_sum, Finset.sum_apply,
    Finset.sum_eq_single m (fun j _ hj ↦ by
      simp [PiLp.smul_apply, CartesianGrid.basisVec_apply, hj.symm]) (by simp)]
  simp [PiLp.smul_apply, CartesianGrid.basisVec_apply]

theorem rt0CellField_contDiff (φ : G.FaceIdx → ℝ) (K : G.CellIdx) :
    ContDiff ℝ 1 (rt0CellField G φ K) := by
  rw [rt0CellField_eq_sum_basisVec]
  refine ContDiff.sum fun j _ ↦ ?_
  have hproj : ContDiff ℝ 1 (PiLp.proj 2 (fun _ : Fin d ↦ ℝ) j :
      EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) := ContinuousLinearMap.contDiff _
  have hcoord : ContDiff ℝ 1 fun x : EuclideanSpace ℝ (Fin d) ↦ rt0CellCoord G φ K j (x j) := by
    simp_rw [rt0CellCoord_def]
    exact (((hproj.sub contDiff_const).mul contDiff_const).add
      ((contDiff_const.sub hproj).mul contDiff_const)).div_const _
  exact hcoord.smul contDiff_const

/-- Global piecewise $\mathrm{RT}_0$ vector field `rt0Field G φ` matching `rt0CellField G φ K`
on each open cell `G.cellSet K`. -/
def rt0Field (φ : G.FaceIdx → ℝ) (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) := by
  classical
  exact if h : ∃ K : G.CellIdx, x ∈ G.cellSet K then rt0CellField G φ h.choose x else 0

theorem rt0Field_eq_of_mem_cellSet {φ : G.FaceIdx → ℝ} {K : G.CellIdx}
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ G.cellSet K) :
    rt0Field G φ x = rt0CellField G φ K x := by
  classical
  have hex : ∃ L : G.CellIdx, x ∈ G.cellSet L := ⟨K, hx⟩
  rw [rt0Field, dite_eq_left hex]
  have hEq : hex.choose = K := by_contra fun hne ↦
    (Set.disjoint_left.1 (G.cell_disjoint hne) hex.choose_spec hx)
  rw [hEq]

@[simp, grind =]
theorem rt0Field_zero (x : EuclideanSpace ℝ (Fin d)) : rt0Field G 0 x = 0 := by
  classical
  rw [rt0Field]; split_ifs <;> simp

@[simp, grind =]
theorem rt0Field_add (φ ψ : G.FaceIdx → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    rt0Field G (φ + ψ) x = rt0Field G φ x + rt0Field G ψ x := by
  classical
  rw [rt0Field, rt0Field, rt0Field]; split_ifs <;> simp

@[simp, grind =]
theorem rt0Field_smul (c : ℝ) (φ : G.FaceIdx → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    rt0Field G (c • φ) x = c • rt0Field G φ x := by
  classical
  rw [rt0Field, rt0Field]; split_ifs <;> simp

/-- Normal trace invariance of `rt0CellField G φ K`: at every point `y ∈ G.faceSet σ` of any
face `σ ∈ G.cellFacesFinset K`,
$\langle \mathbf{v}_\phi|_K(y), e_{\sigma.\mathrm{axis}} \rangle = \phi_\sigma$. -/
theorem inner_rt0CellField_basisVec_on_faceSet (φ : G.FaceIdx → ℝ) {K : G.CellIdx}
    {σ : G.FaceIdx} (hσ : σ ∈ G.cellFacesFinset K) {y : EuclideanSpace ℝ (Fin d)}
    (hy : y ∈ G.faceSet σ) :
    ⟪rt0CellField G φ K y, CartesianGrid.basisVec σ.axis⟫ = φ σ := by
  cases σ with | mk ax sl tr =>
  dsimp only at hσ hy ⊢
  rw [CartesianGrid.inner_basisVec, rt0CellField_apply, rt0CellCoord_def]
  rw [mem_faceSet_iff] at hy
  rw [mem_cellFacesFinset_iff] at hσ
  dsimp only at hy hσ
  have hw := (G.width_pos ax (K ax)).ne'
  rcases hσ.1 with rfl | rfl
  · have hface : G.cellSideFace K ax false = ⟨ax, (K ax).castSucc, tr⟩ := by
      simp only [cellSideFace_def, Bool.false_eq_true, ↓reduceIte,
        CartesianGrid.FaceIdx.mk.injEq, true_and]
      exact ⟨HEq.rfl, heq_of_eq (funext fun m ↦ funext fun hm ↦ (hσ.2 m hm).symm)⟩
    rw [hy.1, sub_self, zero_mul, zero_add, G.node_succ ax (K ax), add_sub_cancel_left,
      hface, mul_div_cancel_left₀ _ hw]
  · have hface : G.cellSideFace K ax true = ⟨ax, (K ax).succ, tr⟩ := by
      simp only [cellSideFace_def, ↓reduceIte, CartesianGrid.FaceIdx.mk.injEq, true_and]
      exact ⟨HEq.rfl, heq_of_eq (funext fun m ↦ funext fun hm ↦ (hσ.2 m hm).symm)⟩
    rw [hy.1, sub_self, zero_mul, add_zero, G.node_succ ax (K ax), add_sub_cancel_left,
      hface, mul_div_cancel_left₀ _ hw]

theorem inner_rt0CellField_cellOutNormal_on_faceSet (φ : G.FaceIdx → ℝ) {K : G.CellIdx}
    {σ : G.FaceIdx} (hσ : σ ∈ G.cellFacesFinset K) {y : EuclideanSpace ℝ (Fin d)}
    (hy : y ∈ G.faceSet σ) :
    ⟪rt0CellField G φ K y, G.cellOutNormal K σ⟫ = cellFaceSign G K σ * φ σ := by
  rw [cellOutNormal_eq_smul_basisVec, real_inner_smul_right,
    inner_rt0CellField_basisVec_on_faceSet G φ hσ hy]

/-- Continuity of normal traces across any shared grid face (`H(div)`-conformity): two cells
`K` and `L` sharing face `σ` have identical normal traces on `G.faceSet σ`. -/
theorem inner_rt0CellField_basisVec_agree (φ : G.FaceIdx → ℝ) {K L : G.CellIdx}
    {σ : G.FaceIdx} (hK : σ ∈ G.cellFacesFinset K) (hL : σ ∈ G.cellFacesFinset L)
    {y : EuclideanSpace ℝ (Fin d)} (hy : y ∈ G.faceSet σ) :
    ⟪rt0CellField G φ K y, CartesianGrid.basisVec σ.axis⟫ =
      ⟪rt0CellField G φ L y, CartesianGrid.basisVec σ.axis⟫ := by
  rw [inner_rt0CellField_basisVec_on_faceSet G φ hK hy,
    inner_rt0CellField_basisVec_on_faceSet G φ hL hy]

/-- Constant cell divergence $\nabla \cdot \mathbf{v}_\phi|_K$ on cell `K`. -/
def rt0CellDiv (φ : G.FaceIdx → ℝ) (K : G.CellIdx) : ℝ :=
  ∑ j : Fin d, (φ (G.cellSideFace K j true) - φ (G.cellSideFace K j false)) / G.width j (K j)

theorem rt0CellDiv_def (φ : G.FaceIdx → ℝ) (K : G.CellIdx) :
    rt0CellDiv G φ K =
      ∑ j : Fin d,
        (φ (G.cellSideFace K j true) - φ (G.cellSideFace K j false)) / G.width j (K j) := rfl

@[simp, grind =]
theorem rt0CellDiv_zero (K : G.CellIdx) : rt0CellDiv G 0 K = 0 := by
  simp [rt0CellDiv_def]

@[simp, grind =]
theorem rt0CellDiv_add (φ ψ : G.FaceIdx → ℝ) (K : G.CellIdx) :
    rt0CellDiv G (φ + ψ) K = rt0CellDiv G φ K + rt0CellDiv G ψ K := by
  simp only [rt0CellDiv_def, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

@[simp, grind =]
theorem rt0CellDiv_smul (c : ℝ) (φ : G.FaceIdx → ℝ) (K : G.CellIdx) :
    rt0CellDiv G (c • φ) K = c * rt0CellDiv G φ K := by
  simp only [rt0CellDiv_def, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

theorem trace_fderiv_rt0CellField_eq_rt0CellDiv (φ : G.FaceIdx → ℝ) (K : G.CellIdx)
    (x : EuclideanSpace ℝ (Fin d)) :
    LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
      (fderiv ℝ (rt0CellField G φ K) x :
        EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) = rt0CellDiv G φ K := by
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  let slope (j : Fin d) : ℝ :=
    (φ (G.cellSideFace K j true) - φ (G.cellSideFace K j false)) / G.width j (K j)
  let intercept (j : Fin d) : ℝ :=
    (G.node j (K j).succ * φ (G.cellSideFace K j false) -
     G.node j (K j).castSucc * φ (G.cellSideFace K j true)) / G.width j (K j)
  have hderiv : ∀ j : Fin d,
      HasDerivAt (fun t : ℝ ↦ rt0CellCoord G φ K j t) (slope j) (x j) := fun j ↦ by
    have heq : (fun t : ℝ ↦ rt0CellCoord G φ K j t) = fun t ↦ slope j * t + intercept j := by
      ext t; rw [rt0CellCoord_def]; dsimp only [slope, intercept]; ring
    rw [heq]
    simpa [mul_one] using ((hasDerivAt_id (x j)).const_mul (slope j)).add_const (intercept j)
  have hfd : HasFDerivAt (rt0CellField G φ K)
      (∑ j : Fin d, (slope j • (PiLp.proj 2 (fun _ : Fin d ↦ ℝ) j :
        EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)).smulRight (CartesianGrid.basisVec j)) x := by
    have hfun : rt0CellField G φ K =
        fun y ↦ ∑ j : Fin d, rt0CellCoord G φ K j (y j) • CartesianGrid.basisVec j := by
      ext y m
      rw [rt0CellField_apply, WithLp.ofLp_sum, Finset.sum_apply,
        Finset.sum_eq_single m (fun j _ hj ↦ by
          simp [PiLp.smul_apply, CartesianGrid.basisVec_apply, hj.symm]) (by simp)]
      simp [PiLp.smul_apply, CartesianGrid.basisVec_apply]
    rw [hfun]
    refine HasFDerivAt.fun_sum fun j _ ↦ ?_
    have hcomp := (hderiv j).comp_hasFDerivAt x
      (PiLp.proj 2 (fun _ : Fin d ↦ ℝ) j : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).hasFDerivAt
    simpa [smul_smul] using hcomp.smul_const (CartesianGrid.basisVec j)
  rw [hfd.fderiv, LinearMap.trace_eq_sum_inner _ b, rt0CellDiv_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hbj : ∀ i : Fin d, (b i : EuclideanSpace ℝ (Fin d)) = CartesianGrid.basisVec i := fun i ↦ by
    ext m; simp [b, CartesianGrid.basisVec_apply, PiLp.single_apply]
  simp only [ContinuousLinearMap.coe_coe, sum_apply, ContinuousLinearMap.smulRight_apply,
    smul_apply, PiLp.proj_apply, inner_sum, inner_smul_right, hbj, smul_eq_mul]
  rw [Finset.sum_eq_single j (fun k _ hkj ↦ by
    simp [CartesianGrid.inner_basisVec, CartesianGrid.basisVec_apply, hkj]) (by simp)]
  simp [CartesianGrid.norm_basisVec, CartesianGrid.basisVec_apply, slope]

theorem cellVolume_mul_rt0CellDiv_eq_sum_cellFaces (φ : G.FaceIdx → ℝ) (K : G.CellIdx) :
    cellVolume G K * rt0CellDiv G φ K =
      ∑ σ ∈ G.cellFacesFinset K, cellFaceSign G K σ * faceArea G σ * φ σ := by
  rw [cellFacesFinset_def, Finset.sum_image (fun p _ q _ h ↦ cellSideFace_injective G K h),
    Fintype.sum_prod_type, rt0CellDiv_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Fintype.univ_bool, Finset.sum_pair (by decide : true ≠ false), cellFaceSign_cellSideFace_true,
    cellFaceSign_cellSideFace_false, ← faceArea_cellSideFace_mul_width G K j true,
    show faceArea G (G.cellSideFace K j false) = faceArea G (G.cellSideFace K j true) by
      simp [faceArea_cellSideFace]]
  have hw := (G.width_pos j (K j)).ne'
  field_simp [hw]
  ring

private lemma sum_subFaces_swap (S : Finset G.CellIdx) (f : G.CellIdx → G.FaceIdx → ℝ) :
    (∑ K ∈ S, ∑ σ ∈ G.cellFacesFinset K, f K σ) =
      (∑ σ ∈ subInteriorFaces G S, ∑ K ∈ subIncidentCells G S σ, f K σ) +
      ∑ σ ∈ subBoundaryFaces G S, f (subBoundaryCell G S σ) σ := by
  classical
  have hswap : (∑ K ∈ S, ∑ σ ∈ G.cellFacesFinset K, f K σ) =
      ∑ σ ∈ subFaces G S, ∑ K ∈ subIncidentCells G S σ, f K σ := by
    simp only [subIncidentCells, Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun K hK ↦ ?_
    have hset : (subFaces G S).filter (· ∈ G.cellFacesFinset K) = G.cellFacesFinset K := by
      rw [Finset.filter_mem_eq_inter, Finset.inter_eq_right]
      exact fun _ hσ ↦ (mem_subFaces_iff G).2 ⟨K, hK, hσ⟩
    rw [← Finset.sum_filter, hset]
  rw [hswap, ← subInteriorFaces_union_subBoundaryFaces G S,
    Finset.sum_union (disjoint_subInteriorFaces_subBoundaryFaces G S)]
  congr 1
  refine Finset.sum_congr rfl fun σ hσ ↦ ?_
  obtain ⟨K, hK⟩ := Finset.card_eq_one.1 ((mem_subBoundaryFaces_iff G).1 hσ).2
  have hBmem : subBoundaryCell G S σ ∈ subIncidentCells G S σ :=
    (mem_subIncidentCells_iff G).2
      ⟨subBoundaryCell_mem G hσ, subBoundaryCell_mem_cellFacesFinset G hσ⟩
  have hBK : subBoundaryCell G S σ = K := Finset.mem_singleton.1 (hK ▸ hBmem)
  rw [hK, Finset.sum_singleton, hBK]

/-- Discrete subdomain Gauss–Green identity for any subdomain cell set `S : Finset G.CellIdx`:
splits the volume divergence pairing `∑ K ∈ S, cellVolume G K * q K * rt0CellDiv G φ K` into
interior-face flux jumps over `subInteriorFaces G S` plus boundary fluxes over
`subBoundaryFaces G S`. -/
theorem sum_sub_cellVolume_mul_rt0CellDiv (S : Finset G.CellIdx) (φ : G.FaceIdx → ℝ)
    (q : G.CellIdx → ℝ) :
    ∑ K ∈ S, cellVolume G K * q K * rt0CellDiv G φ K =
      (∑ σ ∈ subInteriorFaces G S,
        ∑ K ∈ subIncidentCells G S σ, cellFaceSign G K σ * faceArea G σ * φ σ * q K) +
      ∑ σ ∈ subBoundaryFaces G S,
        subOutSign G S σ * faceArea G σ * φ σ * q (subBoundaryCell G S σ) := by
  have hcell (K : G.CellIdx) : cellVolume G K * q K * rt0CellDiv G φ K =
      ∑ σ ∈ G.cellFacesFinset K, cellFaceSign G K σ * faceArea G σ * φ σ * q K := by
    rw [mul_assoc, mul_comm (q K), ← mul_assoc, cellVolume_mul_rt0CellDiv_eq_sum_cellFaces,
      Finset.sum_mul]
  simp_rw [hcell]
  rw [sum_subFaces_swap G S (fun K σ ↦ cellFaceSign G K σ * faceArea G σ * φ σ * q K)]
  rfl

/-- Cellwise Green / integration-by-parts identity for an $\mathrm{RT}_0$ field against any
`C^1` test scalar `g : EuclideanSpace ℝ (Fin d) → ℝ`. -/
theorem setIntegral_cellSet_grad_add_div_eq_face_sum (φ : G.FaceIdx → ℝ) (K : G.CellIdx)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : ContDiff ℝ 1 g) :
    (∫ x in G.cellSet K, fderiv ℝ g x (rt0Field G φ x) + g x * rt0CellDiv G φ K) =
      ∑ σ ∈ G.cellFacesFinset K,
        cellFaceSign G K σ * φ σ * ∫ y in G.faceSet σ, g y ∂μHE[d - 1] := by
  let Φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun x ↦ g x • rt0CellField G φ K x
  have hΦ : ContDiff ℝ 1 Φ := hg.smul (rt0CellField_contDiff G φ K)
  have hgg : (∫ x in G.cellSet K,
      LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
        (fderiv ℝ Φ x : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))) =
      ∑ σ ∈ G.cellFacesFinset K,
        ∫ y in G.faceSet σ, ⟪Φ y, G.cellOutNormal K σ⟫ ∂μHE[d - 1] :=
    G.toAdmissibleMesh.setIntegral_cell_trace_fderiv K hΦ
  have htrace (x : EuclideanSpace ℝ (Fin d)) :
      LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
        (fderiv ℝ Φ x : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) =
        fderiv ℝ g x (rt0CellField G φ K x) + g x * rt0CellDiv G φ K := by
    let b := stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin d))
    have hfd : fderiv ℝ Φ x =
        (g x • fderiv ℝ (rt0CellField G φ K) x) +
        (fderiv ℝ g x).smulRight (rt0CellField G φ K x) := by
      have hg' := hg.differentiable one_ne_zero x
      have hv' := (rt0CellField_contDiff G φ K).differentiable one_ne_zero x
      exact (hg'.hasFDerivAt.smul hv'.hasFDerivAt).fderiv
    rw [hfd, ContinuousLinearMap.toLinearMap_add, LinearMap.map_add,
      ContinuousLinearMap.toLinearMap_smul, LinearMap.map_smul, smul_eq_mul,
      trace_fderiv_rt0CellField_eq_rt0CellDiv, add_comm]
    congr 1
    rw [LinearMap.trace_eq_sum_inner _ b]
    simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.smulRight_apply, inner_smul_right]
    conv_rhs => rw [← b.sum_repr' (rt0CellField G φ K x), map_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]
  have hlhs : ∫ x in G.cellSet K,
      (fderiv ℝ g x (rt0Field G φ x) + g x * rt0CellDiv G φ K) =
      ∫ x in G.cellSet K,
        LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
          (fderiv ℝ Φ x : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) := by
    refine setIntegral_congr_fun (G.toAdmissibleMesh.measurableSet_cell K) fun x hx ↦ ?_
    rw [rt0Field_eq_of_mem_cellSet G hx, htrace x]
  rw [hlhs, hgg]
  refine Finset.sum_congr rfl fun σ hσ ↦ ?_
  have hrhs : ∫ y in G.faceSet σ, ⟪Φ y, G.cellOutNormal K σ⟫ ∂μHE[d - 1] =
      ∫ y in G.faceSet σ, (cellFaceSign G K σ * φ σ) * g y ∂μHE[d - 1] := by
    refine setIntegral_congr_fun (G.toAdmissibleMesh.measurableSet_face σ) fun y hy ↦ ?_
    simp only [Φ, real_inner_smul_left, inner_rt0CellField_cellOutNormal_on_faceSet G φ hσ hy]
    ring
  rw [hrhs, integral_const_mul]

/-- Subdomain Green / weak $H(\mathrm{div})$ conformity identity on any cell subset `S`: internal
face flux jumps cancel identically against `ContDiff ℝ 1` test functions `g`. -/
theorem sum_sub_setIntegral_cellSet_grad_add_div (S : Finset G.CellIdx) (φ : G.FaceIdx → ℝ)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : ContDiff ℝ 1 g) :
    (∑ K ∈ S, ∫ x in G.cellSet K, fderiv ℝ g x (rt0Field G φ x) + g x * rt0CellDiv G φ K) =
      ∑ σ ∈ subBoundaryFaces G S,
        subOutSign G S σ * φ σ * ∫ y in G.faceSet σ, g y ∂μHE[d - 1] := by
  simp_rw [setIntegral_cellSet_grad_add_div_eq_face_sum G φ _ hg]
  rw [sum_subFaces_swap G S (fun K σ ↦
    cellFaceSign G K σ * φ σ * ∫ y in G.faceSet σ, g y ∂μHE[d - 1])]
  have hint0 : (∑ σ ∈ subInteriorFaces G S, ∑ K ∈ subIncidentCells G S σ,
      cellFaceSign G K σ * φ σ * ∫ y in G.faceSet σ, g y ∂μHE[d - 1]) = 0 :=
    Finset.sum_eq_zero fun σ hσ ↦ by
      simp_rw [mul_assoc]
      rw [← Finset.sum_mul, cellFaceSign_subInteriorFaces_add G hσ, zero_mul]
  rw [hint0, zero_add]
  rfl

private lemma intervalIntegral_rt0_prod (a b w : ℝ) (hw : 0 < w) (hba : b - a = w)
    (φ₀ φ₁ ψ₀ ψ₁ : ℝ) :
    ∫ t in Ioo a b, (((t - a) * φ₁ + (b - t) * φ₀) / w) *
        (((t - a) * ψ₁ + (b - t) * ψ₀) / w) =
      (w / 6) * (2 * φ₀ * ψ₀ + φ₀ * ψ₁ + φ₁ * ψ₀ + 2 * φ₁ * ψ₁) := by
  have hab : a ≤ b := by linarith
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab]
  have heq : (fun t : ℝ ↦ (((t - a) * φ₁ + (b - t) * φ₀) / w) *
      (((t - a) * ψ₁ + (b - t) * ψ₀) / w)) =
      fun t ↦ (((φ₁ - φ₀) * (ψ₁ - ψ₀) / w ^ 2) * (t - a) ^ 2 +
        (((φ₁ - φ₀) * ψ₀ + φ₀ * (ψ₁ - ψ₀)) / w) * (t - a) +
        (φ₀ * ψ₀)) := by
    ext t
    have hbt : b - t = w - (t - a) := by linarith
    rw [hbt]
    have hw0 := hw.ne'
    field_simp [hw0]; ring
  have hc1 : Continuous fun t : ℝ ↦
      ((φ₁ - φ₀) * (ψ₁ - ψ₀) / w ^ 2) * (t - a) ^ 2 := by fun_prop
  have hc2 : Continuous fun t : ℝ ↦
      (((φ₁ - φ₀) * ψ₀ + φ₀ * (ψ₁ - ψ₀)) / w) * (t - a) := by fun_prop
  have hc12 : Continuous fun t : ℝ ↦
      ((φ₁ - φ₀) * (ψ₁ - ψ₀) / w ^ 2) * (t - a) ^ 2 +
        (((φ₁ - φ₀) * ψ₀ + φ₀ * (ψ₁ - ψ₀)) / w) * (t - a) := hc1.add hc2
  have hc3 : Continuous fun _ : ℝ ↦ φ₀ * ψ₀ := continuous_const
  rw [heq, intervalIntegral.integral_add (hc12.intervalIntegrable _ _) (hc3.intervalIntegrable _ _),
    intervalIntegral.integral_add (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const, intervalIntegral.integral_comp_sub_right (fun u ↦ u ^ 2) a,
    intervalIntegral.integral_comp_sub_right (fun u : ℝ ↦ u) a, sub_self, hba,
    integral_pow, integral_id]
  simp only [zero_pow (by decide : 2 + 1 ≠ 0), sub_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, Nat.reduceAdd, smul_eq_mul]
  have hw0 := hw.ne'
  field_simp [hw0]; ring

/-- Exact cellwise $L^2$ inner product of two `RT₀` fields on `G.cellSet K`:
$\int_K \langle \mathbf{v}_\phi, \mathbf{v}_\psi \rangle\,dx
= \sum_{j=0}^{d-1} \frac{|K|}{6}(2\phi_{j,-}\psi_{j,-} + \phi_{j,-}\psi_{j,+}
+ \phi_{j,+}\psi_{j,-} + 2\phi_{j,+}\psi_{j,+})$. -/
theorem setIntegral_cellSet_rt0_inner (φ ψ : G.FaceIdx → ℝ) (K : G.CellIdx) :
    ∫ x in G.cellSet K, ⟪rt0Field G φ x, rt0Field G ψ x⟫ =
      ∑ j : Fin d, (cellVolume G K / 6) *
        (2 * φ (G.cellSideFace K j false) * ψ (G.cellSideFace K j false) +
         φ (G.cellSideFace K j false) * ψ (G.cellSideFace K j true) +
         φ (G.cellSideFace K j true) * ψ (G.cellSideFace K j false) +
         2 * φ (G.cellSideFace K j true) * ψ (G.cellSideFace K j true)) := by
  have heq : ∫ x in G.cellSet K, ⟪rt0Field G φ x, rt0Field G ψ x⟫ =
      ∫ x in G.cellSet K, ∑ j : Fin d,
        rt0CellCoord G φ K j (x j) * rt0CellCoord G ψ K j (x j) := by
    refine setIntegral_congr_fun (G.toAdmissibleMesh.measurableSet_cell K) fun x hx ↦ ?_
    rw [rt0Field_eq_of_mem_cellSet G hx, rt0Field_eq_of_mem_cellSet G hx,
      PiLp.inner_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [rt0CellField_apply, RCLike.inner_apply, conj_trivial]; ring
  have hint : ∀ j ∈ (Finset.univ : Finset (Fin d)),
      IntegrableOn (fun x : EuclideanSpace ℝ (Fin d) ↦
        rt0CellCoord G φ K j (x j) * rt0CellCoord G ψ K j (x j)) (G.cellSet K) := fun j _ ↦ by
    have hcont : Continuous fun x : EuclideanSpace ℝ (Fin d) ↦
        rt0CellCoord G φ K j (x j) * rt0CellCoord G ψ K j (x j) := by
      simp_rw [rt0CellCoord_def]
      have hproj : Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦ x j) :=
        PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) j
      exact (((((hproj.sub continuous_const).mul continuous_const).add
        ((continuous_const.sub hproj).mul continuous_const)).div_const _)).mul
        (((((hproj.sub continuous_const).mul continuous_const).add
        ((continuous_const.sub hproj).mul continuous_const)).div_const _))
    exact hcont.continuousOn.integrableOn_compact
      (G.toAdmissibleMesh.isCompact_closure_cell K) |>.mono_set subset_closure
  rw [heq, integral_finsetSum _ hint]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [setIntegral_cellSet_coord G K j (fun t ↦ rt0CellCoord G φ K j t * rt0CellCoord G ψ K j t)]
  simp_rw [rt0CellCoord_def]
  rw [intervalIntegral_rt0_prod _ _ (G.width j (K j)) (G.width_pos j (K j))
    (by rw [G.node_succ j (K j)]; ring)]
  calc faceArea G (G.cellSideFace K j true) * (G.width j (K j) / 6 *
        (2 * φ (G.cellSideFace K j false) * ψ (G.cellSideFace K j false) +
          φ (G.cellSideFace K j false) * ψ (G.cellSideFace K j true) +
          φ (G.cellSideFace K j true) * ψ (G.cellSideFace K j false) +
          2 * φ (G.cellSideFace K j true) * ψ (G.cellSideFace K j true)))
      = (faceArea G (G.cellSideFace K j true) * G.width j (K j)) / 6 *
        (2 * φ (G.cellSideFace K j false) * ψ (G.cellSideFace K j false) +
          φ (G.cellSideFace K j false) * ψ (G.cellSideFace K j true) +
          φ (G.cellSideFace K j true) * ψ (G.cellSideFace K j false) +
          2 * φ (G.cellSideFace K j true) * ψ (G.cellSideFace K j true)) := by ring
    _ = _ := by rw [faceArea_cellSideFace_mul_width]

/-- Coercive lower bound on the cellwise $L^2$ energy of any `RT₀` field:
the face-flux sum `(cellVolume G K / 6) * ∑ σ ∈ G.cellFacesFinset K, (φ σ) ^ 2` is bounded
above by the cell $L^2$ energy $\int_K \|\mathbf{v}_\phi(x)\|^2\,dx$. -/
theorem setIntegral_cellSet_rt0_norm_sq_ge (φ : G.FaceIdx → ℝ) (K : G.CellIdx) :
    (cellVolume G K / 6) * ∑ σ ∈ G.cellFacesFinset K, (φ σ) ^ 2 ≤
      ∫ x in G.cellSet K, ‖rt0Field G φ x‖ ^ 2 := by
  have heq : ∫ x in G.cellSet K, ‖rt0Field G φ x‖ ^ 2 =
      ∫ x in G.cellSet K, ⟪rt0Field G φ x, rt0Field G φ x⟫ := by
    refine setIntegral_congr_fun (G.toAdmissibleMesh.measurableSet_cell K) fun x _ ↦ ?_
    rw [real_inner_self_eq_norm_sq]
  rw [heq, setIntegral_cellSet_rt0_inner, cellFacesFinset_def,
    Finset.sum_image (fun p _ q _ h ↦ cellSideFace_injective G K h), Fintype.sum_prod_type,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [Fintype.univ_bool, Finset.sum_pair (by decide : true ≠ false)]
  have hvol : 0 ≤ cellVolume G K / 6 := div_nonneg (cellVolume_pos G K).le (by norm_num)
  nlinarith [sq_nonneg (φ (G.cellSideFace K j true) + φ (G.cellSideFace K j false))]

end RT0Fields

end FiniteElement.RectangularRT0
