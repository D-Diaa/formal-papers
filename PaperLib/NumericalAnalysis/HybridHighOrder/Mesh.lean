module

public import PaperLib.Analysis.ConvexPolyhedronSobolev.FacetRegularity
public import PaperLib.NumericalAnalysis.FiniteElement.SimplicialLagrange
public import TauCeti.Analysis.PDE.Spectrum.Interval
public import TauCeti.RingTheory.MvPolynomial.RestrictTotalDegree

/-!
# Polytopal Meshes, HHO Polynomial Spaces, and Broken Sobolev Seminorms

Reusable Layer 3 foundations for Hybrid High-Order (HHO) methods on polytopal meshes:

* **Polytopal meshes**: `HybridHighOrder.PolytopalMesh`, interior/boundary face partitions,
  global mesh size `meshSize`, shape regularity `IsShapeRegular`, cell adjacency `faceCells`, and
  conforming partition conditions `IsConformingPartition`.
* **Canonical realizations & witnesses**: 1D `uniformIntervalMesh` (linked to
  `TauCeti.PDE.intervalDomain` and `TauCeti.openPolyhedronOpens`), 2D `cartesianSquareMesh`
  (linked to `TauCeti.polyhedronBox` and `TauCeti.openPolyhedronOpens`), anisotropic stretched
  witness `anisotropicRectMesh`, and nonconforming witness `nonconformingEmptyFaceMesh`.
* **HHO polynomial spaces & degrees**: `polySpace d k` via `MvPolynomial.restrictTotalDegree`,
  dimension `(d + k).choose k` via `MvPolynomial.finrank_restrictTotalDegree`,
  `FiniteDimensional`, monotonicity, `d = 0, 1, 2, 3` formulas, and `IsAdmissibleHHODegree`.
* **Broken Sobolev seminorms**: `brokenNormSq` and `brokenNorm`, basic norm properties, and
  cellwise-to-global `h^p` aggregation (`brokenNorm_le_of_pointwise`,
  `brokenNorm_le_mul_meshSize_rpow`).

## Main declarations

* `HybridHighOrder.PolytopalMesh`, `HybridHighOrder.PolytopalMesh.isInteriorFace`,
  `HybridHighOrder.PolytopalMesh.boundaryFaces`, `HybridHighOrder.PolytopalMesh.meshSize`,
  `HybridHighOrder.PolytopalMesh.IsShapeRegular`, `HybridHighOrder.PolytopalMesh.faceCells`,
  `HybridHighOrder.PolytopalMesh.IsConformingPartition`.
* `HybridHighOrder.uniformIntervalMesh`, `HybridHighOrder.cartesianSquareMesh`,
  `HybridHighOrder.anisotropicRectMesh`, `HybridHighOrder.nonconformingEmptyFaceMesh`.
* `HybridHighOrder.polySpace`, `HybridHighOrder.finrank_polySpace`,
  `HybridHighOrder.finiteDimensional_polySpace`, `HybridHighOrder.polySpace_mono`,
  `HybridHighOrder.IsAdmissibleHHODegree`.
* `HybridHighOrder.brokenNormSq`, `HybridHighOrder.brokenNorm`,
  `HybridHighOrder.brokenNorm_le_of_pointwise`,
  `HybridHighOrder.brokenNorm_le_mul_meshSize_rpow`.
-/

@[expose] public section

noncomputable section

open Module TopologicalSpace

namespace HybridHighOrder

/-! ### 1. Polytopal Mesh Combinatorics and Geometry -/

/-- A finite polytopal mesh on cell and face index types `Cell` and `Face`, recording interior
faces, cell-to-face incidence, and strictly positive cell and face diameters. -/
@[ext]
structure PolytopalMesh (Cell Face : Type*) where
  /-- The finite subset of interior mesh faces (interfaces). -/
  interiorFaces : Finset Face
  /-- The finite set of faces bounding each mesh cell `K`. -/
  cellFaces : Cell → Finset Face
  /-- Positive Euclidean diameter `h_K` of each cell `K`. -/
  cellDiam : Cell → ℝ
  /-- Positive Euclidean diameter (or 1D local mesh scale) `h_F` of each face `F`. -/
  faceDiam : Face → ℝ
  /-- Every cell diameter is strictly positive. -/
  cellDiam_pos : ∀ K, 0 < cellDiam K
  /-- Every face diameter is strictly positive. -/
  faceDiam_pos : ∀ F, 0 < faceDiam F

namespace PolytopalMesh

section MeshAPI

variable {Cell Face : Type*}

/-- Predicate holding when `F` is an interior face (interface) of `M`. -/
def isInteriorFace (M : PolytopalMesh Cell Face) (F : Face) : Prop :=
  F ∈ M.interiorFaces

/-- Definitional unfolding of `PolytopalMesh.isInteriorFace`. -/
theorem isInteriorFace_def (M : PolytopalMesh Cell Face) (F : Face) :
    M.isInteriorFace F = (F ∈ M.interiorFaces) := rfl

@[simp, grind =]
theorem isInteriorFace_iff (M : PolytopalMesh Cell Face) {F : Face} :
    M.isInteriorFace F ↔ F ∈ M.interiorFaces := Iff.rfl

/-- Decidability of `PolytopalMesh.isInteriorFace` from decidable equality on `Face`. -/
instance instDecidablePredIsInteriorFace [DecidableEq Face] (M : PolytopalMesh Cell Face) :
    DecidablePred M.isInteriorFace :=
  fun F ↦ inferInstanceAs (Decidable (F ∈ M.interiorFaces))

/-- The finite set of boundary faces of `M`, defined as `Finset.univ \ M.interiorFaces`. -/
def boundaryFaces [Fintype Face] [DecidableEq Face] (M : PolytopalMesh Cell Face) :
    Finset Face :=
  Finset.univ \ M.interiorFaces

/-- Definitional unfolding of `PolytopalMesh.boundaryFaces`. -/
theorem boundaryFaces_def [Fintype Face] [DecidableEq Face] (M : PolytopalMesh Cell Face) :
    M.boundaryFaces = Finset.univ \ M.interiorFaces := rfl

@[simp, grind =]
theorem mem_boundaryFaces_iff [Fintype Face] [DecidableEq Face]
    (M : PolytopalMesh Cell Face) {F : Face} :
    F ∈ M.boundaryFaces ↔ ¬ M.isInteriorFace F := by
  simp [boundaryFaces, isInteriorFace]

/-- Interior and boundary faces of a polytopal mesh are disjoint. -/
theorem disjoint_interiorFaces_boundaryFaces [Fintype Face] [DecidableEq Face]
    (M : PolytopalMesh Cell Face) :
    Disjoint M.interiorFaces M.boundaryFaces :=
  disjoint_sdiff_self_right

/-- Interior and boundary faces partition `Finset.univ`. -/
@[simp]
theorem interiorFaces_union_boundaryFaces [Fintype Face] [DecidableEq Face]
    (M : PolytopalMesh Cell Face) :
    M.interiorFaces ∪ M.boundaryFaces = Finset.univ :=
  Finset.union_sdiff_of_subset (Finset.subset_univ _)

/-- Total face count decomposition `|F| = |F^i| + |F^b|`. -/
theorem card_faces_eq_add [Fintype Face] [DecidableEq Face] (M : PolytopalMesh Cell Face) :
    Fintype.card Face = M.interiorFaces.card + M.boundaryFaces.card := by
  rw [← Finset.card_univ, ← M.interiorFaces_union_boundaryFaces,
    Finset.card_union_of_disjoint M.disjoint_interiorFaces_boundaryFaces]

/-- Global mesh size `h = max_{K} h_K` of a nonempty finite polytopal mesh. -/
def meshSize [Fintype Cell] [Nonempty Cell] (M : PolytopalMesh Cell Face) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty M.cellDiam

/-- Definitional unfolding of `PolytopalMesh.meshSize`. -/
theorem meshSize_def [Fintype Cell] [Nonempty Cell] (M : PolytopalMesh Cell Face) :
    M.meshSize = Finset.univ.sup' Finset.univ_nonempty M.cellDiam := rfl

/-- Every cell diameter is bounded above by `M.meshSize`. -/
theorem cellDiam_le_meshSize [Fintype Cell] [Nonempty Cell]
    (M : PolytopalMesh Cell Face) (K : Cell) : M.cellDiam K ≤ M.meshSize :=
  Finset.le_sup' M.cellDiam (Finset.mem_univ K)

/-- The global mesh size of a nonempty polytopal mesh is strictly positive. -/
theorem meshSize_pos [Fintype Cell] [Nonempty Cell] (M : PolytopalMesh Cell Face) :
    0 < M.meshSize := by
  obtain ⟨K⟩ := ‹Nonempty Cell›
  exact (M.cellDiam_pos K).trans_le (M.cellDiam_le_meshSize K)

/-- Characterization of upper bounds on `M.meshSize`. -/
theorem meshSize_le_iff [Fintype Cell] [Nonempty Cell] (M : PolytopalMesh Cell Face) {h : ℝ} :
    M.meshSize ≤ h ↔ ∀ K, M.cellDiam K ≤ h := by
  simp [meshSize_def]

/-- Shape regularity with constant `ρ > 0`: `ρ * h_K ≤ h_F ≤ h_K` for every cell-face pair. -/
def IsShapeRegular (M : PolytopalMesh Cell Face) (ρ : ℝ) : Prop :=
  0 < ρ ∧ ∀ K, ∀ F ∈ M.cellFaces K, ρ * M.cellDiam K ≤ M.faceDiam F ∧ M.faceDiam F ≤ M.cellDiam K

/-- Definitional unfolding of `PolytopalMesh.IsShapeRegular`. -/
theorem isShapeRegular_def (M : PolytopalMesh Cell Face) (ρ : ℝ) :
    M.IsShapeRegular ρ =
      (0 < ρ ∧ ∀ K, ∀ F ∈ M.cellFaces K,
        ρ * M.cellDiam K ≤ M.faceDiam F ∧ M.faceDiam F ≤ M.cellDiam K) := rfl

@[simp, grind =]
theorem isShapeRegular_iff (M : PolytopalMesh Cell Face) {ρ : ℝ} :
    M.IsShapeRegular ρ ↔
      0 < ρ ∧ ∀ K, ∀ F ∈ M.cellFaces K,
        ρ * M.cellDiam K ≤ M.faceDiam F ∧ M.faceDiam F ≤ M.cellDiam K := Iff.rfl

/-- Shape regularity entails `0 < ρ`. -/
theorem IsShapeRegular.pos {M : PolytopalMesh Cell Face} {ρ : ℝ} (h : M.IsShapeRegular ρ) :
    0 < ρ := h.1

/-- Lower face-to-cell diameter bound `ρ * h_K ≤ h_F` from shape regularity. -/
theorem IsShapeRegular.mul_cellDiam_le_faceDiam {M : PolytopalMesh Cell Face} {ρ : ℝ}
    (h : M.IsShapeRegular ρ) {K : Cell} {F : Face} (hF : F ∈ M.cellFaces K) :
    ρ * M.cellDiam K ≤ M.faceDiam F := (h.2 K F hF).1

/-- Upper face-to-cell diameter bound `h_F ≤ h_K` from shape regularity. -/
theorem IsShapeRegular.faceDiam_le_cellDiam {M : PolytopalMesh Cell Face} {ρ : ℝ}
    (h : M.IsShapeRegular ρ) {K : Cell} {F : Face} (hF : F ∈ M.cellFaces K) :
    M.faceDiam F ≤ M.cellDiam K := (h.2 K F hF).2

/-- Monotonicity of shape regularity in `ρ ∈ (0, ρ₀]`. -/
theorem IsShapeRegular.mono {M : PolytopalMesh Cell Face} {ρ ρ' : ℝ}
    (hρ' : 0 < ρ') (hle : ρ' ≤ ρ) (h : M.IsShapeRegular ρ) : M.IsShapeRegular ρ' :=
  ⟨hρ', fun K _ hF ↦
    ⟨(mul_le_mul_of_nonneg_right hle (M.cellDiam_pos K).le).trans (h.mul_cellDiam_le_faceDiam hF),
      h.faceDiam_le_cellDiam hF⟩⟩

/-- The finite set of mesh cells adjacent to face `F`. -/
def faceCells [Fintype Cell] [DecidableEq Face] (M : PolytopalMesh Cell Face) (F : Face) :
    Finset Cell :=
  Finset.univ.filter fun K ↦ F ∈ M.cellFaces K

/-- Definitional unfolding of `PolytopalMesh.faceCells`. -/
theorem faceCells_def [Fintype Cell] [DecidableEq Face] (M : PolytopalMesh Cell Face) (F : Face) :
    M.faceCells F = Finset.univ.filter fun K ↦ F ∈ M.cellFaces K := rfl

@[simp, grind =]
theorem mem_faceCells_iff [Fintype Cell] [DecidableEq Face]
    (M : PolytopalMesh Cell Face) {F : Face} {K : Cell} :
    K ∈ M.faceCells F ↔ F ∈ M.cellFaces K := by
  simp [faceCells]

/-- A polytopal mesh is a conforming partition when every interior face belongs to `2` cells,
every boundary face belongs to `1` cell, and every cell has at least `1` face. -/
def IsConformingPartition [Fintype Cell] [Fintype Face] [DecidableEq Face]
    (M : PolytopalMesh Cell Face) : Prop :=
  (∀ F ∈ M.interiorFaces, (M.faceCells F).card = 2) ∧
    (∀ F ∈ M.boundaryFaces, (M.faceCells F).card = 1) ∧
    (∀ K, 1 ≤ (M.cellFaces K).card)

/-- Definitional unfolding of `PolytopalMesh.IsConformingPartition`. -/
theorem isConformingPartition_def [Fintype Cell] [Fintype Face] [DecidableEq Face]
    (M : PolytopalMesh Cell Face) :
    M.IsConformingPartition =
      ((∀ F ∈ M.interiorFaces, (M.faceCells F).card = 2) ∧
        (∀ F ∈ M.boundaryFaces, (M.faceCells F).card = 1) ∧
        (∀ K, 1 ≤ (M.cellFaces K).card)) := rfl

@[simp, grind =]
theorem isConformingPartition_iff [Fintype Cell] [Fintype Face] [DecidableEq Face]
    (M : PolytopalMesh Cell Face) :
    M.IsConformingPartition ↔
      (∀ F ∈ M.interiorFaces, (M.faceCells F).card = 2) ∧
        (∀ F ∈ M.boundaryFaces, (M.faceCells F).card = 1) ∧
        (∀ K, 1 ≤ (M.cellFaces K).card) := Iff.rfl

/-- Under `IsConformingPartition`, every face `F` is adjacent to at least one cell. -/
theorem IsConformingPartition.faceCells_nonempty [Fintype Cell] [Fintype Face] [DecidableEq Face]
    {M : PolytopalMesh Cell Face} (h : M.IsConformingPartition) (F : Face) :
    (M.faceCells F).Nonempty := by
  have hmem : F ∈ M.interiorFaces ∪ M.boundaryFaces := by
    rw [M.interiorFaces_union_boundaryFaces]; exact Finset.mem_univ F
  rcases Finset.mem_union.mp hmem with hi | hb
  · exact Finset.card_pos.mp (by rw [h.1 F hi]; norm_num)
  · exact Finset.card_pos.mp (by rw [h.2.1 F hb]; norm_num)

end MeshAPI

end PolytopalMesh

/-! ### 2. Canonical Polytopal Mesh Realizations and Separation Witnesses -/

section CanonicalRealizations

/-- Identification of `TauCeti.PDE.intervalDomain a b` with `TauCeti.polyhedronBox`. -/
theorem intervalDomain_eq_polyhedronBox (a b : ℝ) :
    TauCeti.PDE.intervalDomain a b =
      TauCeti.polyhedronBox (fun _ : Fin 1 ↦ a) (fun _ : Fin 1 ↦ b) := by
  ext x; simp [TauCeti.PDE.mem_intervalDomain, Set.mem_Ioo]

/-- Identification of `TauCeti.PDE.intervalDomain a b` with `TauCeti.openPolyhedronOpens`. -/
theorem intervalDomain_eq_openPolyhedronOpens (a b : ℝ) :
    TauCeti.PDE.intervalDomain a b =
      TauCeti.openPolyhedronOpens (TauCeti.polyhedronBoxNormal (ι := Fin 1))
        (TauCeti.polyhedronBoxThreshold (fun _ : Fin 1 ↦ a) (fun _ : Fin 1 ↦ b)) := by
  rw [intervalDomain_eq_polyhedronBox, TauCeti.openPolyhedronOpens_polyhedronBox]

/-- Open cell `(i / N, (i + 1) / N)` of the uniform `N`-cell partition of `(0, 1)`. -/
def uniformIntervalCellDomain (N : ℕ) (i : Fin N) : Opens (EuclideanSpace ℝ (Fin 1)) :=
  TauCeti.PDE.intervalDomain ((i : ℝ) / N) (((i : ℝ) + 1) / N)

/-- Each uniform 1D cell domain coincides with `TauCeti.openPolyhedronOpens`. -/
theorem uniformIntervalCellDomain_eq_openPolyhedronOpens (N : ℕ) (i : Fin N) :
    uniformIntervalCellDomain N i =
      TauCeti.openPolyhedronOpens (TauCeti.polyhedronBoxNormal (ι := Fin 1))
        (TauCeti.polyhedronBoxThreshold (fun _ : Fin 1 ↦ (i : ℝ) / N)
          (fun _ : Fin 1 ↦ ((i : ℝ) + 1) / N)) :=
  intervalDomain_eq_openPolyhedronOpens _ _

/-- Coordinate `j / N` of the `j`-th vertex face of the uniform `N`-cell partition of `[0, 1]`. -/
def uniformIntervalFacePoint (N : ℕ) (j : Fin (N + 1)) : ℝ := (j : ℝ) / N

/-- Canonical 1D uniform interval mesh on `(0, 1)` with `N ≥ 1` cells and `N + 1` faces. -/
def uniformIntervalMesh (N : ℕ) (hN : 0 < N) : PolytopalMesh (Fin N) (Fin (N + 1)) where
  interiorFaces := Finset.univ.filter fun j : Fin (N + 1) ↦ 0 < j.1 ∧ j.1 < N
  cellFaces i := {i.castSucc, i.succ}
  cellDiam := fun _ ↦ 1 / (N : ℝ)
  faceDiam := fun _ ↦ 1 / (N : ℝ)
  cellDiam_pos := fun _ ↦ one_div_pos.mpr (Nat.cast_pos.mpr hN)
  faceDiam_pos := fun _ ↦ one_div_pos.mpr (Nat.cast_pos.mpr hN)

@[simp, grind =]
theorem mem_interiorFaces_uniformIntervalMesh_iff (N : ℕ) (hN : 0 < N) (j : Fin (N + 1)) :
    j ∈ (uniformIntervalMesh N hN).interiorFaces ↔ 0 < j.1 ∧ j.1 < N := by
  simp [uniformIntervalMesh]

theorem isInteriorFace_uniformIntervalMesh_iff (N : ℕ) (hN : 0 < N) (j : Fin (N + 1)) :
    (uniformIntervalMesh N hN).isInteriorFace j ↔ 0 < j.1 ∧ j.1 < N := by
  simp [PolytopalMesh.isInteriorFace, uniformIntervalMesh]

theorem mem_boundaryFaces_uniformIntervalMesh_iff (N : ℕ) (hN : 0 < N) (j : Fin (N + 1)) :
    j ∈ (uniformIntervalMesh N hN).boundaryFaces ↔ j.1 = 0 ∨ j.1 = N := by
  rw [PolytopalMesh.mem_boundaryFaces_iff, isInteriorFace_uniformIntervalMesh_iff]
  omega

@[simp]
theorem cellFaces_uniformIntervalMesh (N : ℕ) (hN : 0 < N) (i : Fin N) :
    (uniformIntervalMesh N hN).cellFaces i = {i.castSucc, i.succ} := rfl

@[simp]
theorem cellDiam_uniformIntervalMesh (N : ℕ) (hN : 0 < N) (i : Fin N) :
    (uniformIntervalMesh N hN).cellDiam i = 1 / (N : ℝ) := rfl

@[simp]
theorem faceDiam_uniformIntervalMesh (N : ℕ) (hN : 0 < N) (j : Fin (N + 1)) :
    (uniformIntervalMesh N hN).faceDiam j = 1 / (N : ℝ) := rfl

/-- The global mesh size of `uniformIntervalMesh N hN` equals `1 / N`. -/
theorem meshSize_uniformIntervalMesh {N : ℕ} (hN : 0 < N) [Nonempty (Fin N)] :
    (uniformIntervalMesh N hN).meshSize = 1 / (N : ℝ) := by
  rw [PolytopalMesh.meshSize_def]
  exact Finset.sup'_const (Finset.univ_nonempty (α := Fin N)) (1 / (N : ℝ))

private lemma card_fin_succ_adj {N : ℕ} (hN : 0 < N) (j : Fin (N + 1)) :
    (Finset.univ.filter fun i : Fin N ↦ j = i.castSucc ∨ j = i.succ).card =
      if 0 < j.1 ∧ j.1 < N then 2 else 1 := by
  have hj_lt := j.isLt
  split_ifs with h
  · let i₁ : Fin N := ⟨j.1 - 1, by omega⟩
    let i₂ : Fin N := ⟨j.1, h.2⟩
    have hne : i₁ ≠ i₂ := by simp [i₁, i₂, Fin.ext_iff]; omega
    have hs : Finset.univ.filter (fun i : Fin N ↦ j = i.castSucc ∨ j = i.succ) = {i₁, i₂} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ, i₁, i₂]
      omega
    rw [hs, Finset.card_pair hne]
  · have h0N : j.1 = 0 ∨ j.1 = N := by omega
    rcases h0N with hj0 | hjN
    · have hs : Finset.univ.filter (fun i : Fin N ↦ j = i.castSucc ∨ j = i.succ) =
          {⟨0, hN⟩} := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]; omega
      rw [hs, Finset.card_singleton]
    · have hs : Finset.univ.filter (fun i : Fin N ↦ j = i.castSucc ∨ j = i.succ) =
          {⟨N - 1, by omega⟩} := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]; omega
      rw [hs, Finset.card_singleton]

/-- `uniformIntervalMesh N hN` has `N - 1` interior faces. -/
theorem card_interiorFaces_uniformIntervalMesh (N : ℕ) (hN : 0 < N) :
    (uniformIntervalMesh N hN).interiorFaces.card = N - 1 := by
  have hlast0 : (Fin.last N : Fin (N + 1)) ≠ 0 := by
    intro heq
    have := congrArg Fin.val heq
    simp [hN.ne'] at this
  have heq : (uniformIntervalMesh N hN).interiorFaces =
      ((Finset.univ : Finset (Fin (N + 1))).erase 0).erase (Fin.last N) := by
    ext j
    have hj := j.isLt
    rw [← PolytopalMesh.isInteriorFace_iff, isInteriorFace_uniformIntervalMesh_iff]
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, ne_eq, Fin.ext_iff,
      Fin.val_zero, Fin.val_last]
    omega
  rw [heq, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hlast0, Finset.mem_univ _⟩),
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  omega

/-- `uniformIntervalMesh N hN` has `2` boundary faces. -/
theorem card_boundaryFaces_uniformIntervalMesh (N : ℕ) (hN : 0 < N) :
    (uniformIntervalMesh N hN).boundaryFaces.card = 2 := by
  have hne : (0 : Fin (N + 1)) ≠ Fin.last N := by
    intro heq
    have := congrArg Fin.val heq
    simp [hN.ne] at this
  have heq : (uniformIntervalMesh N hN).boundaryFaces = {0, Fin.last N} := by
    rw [Finset.ext_iff]; intro j
    rw [mem_boundaryFaces_uniformIntervalMesh_iff, Finset.mem_insert, Finset.mem_singleton,
      Fin.ext_iff, Fin.ext_iff]
    rfl
  rw [heq, Finset.card_pair hne]

/-- Every uniform 1D interval mesh is a conforming partition. -/
theorem isConformingPartition_uniformIntervalMesh (N : ℕ) (hN : 0 < N) :
    (uniformIntervalMesh N hN).IsConformingPartition := by
  refine ⟨fun j hj ↦ ?_, fun j hj ↦ ?_, fun i ↦ ?_⟩
  · have hfc : (uniformIntervalMesh N hN).faceCells j =
        Finset.univ.filter fun i : Fin N ↦ j = i.castSucc ∨ j = i.succ := by
      ext i; simp [PolytopalMesh.mem_faceCells_iff]
    rw [hfc, card_fin_succ_adj hN j,
      ite_eq_left ((isInteriorFace_uniformIntervalMesh_iff N hN j).mp hj)]
  · have hfc : (uniformIntervalMesh N hN).faceCells j =
        Finset.univ.filter fun i : Fin N ↦ j = i.castSucc ∨ j = i.succ := by
      ext i; simp [PolytopalMesh.mem_faceCells_iff]
    have hnot : ¬ (0 < j.1 ∧ j.1 < N) := by
      have := (mem_boundaryFaces_uniformIntervalMesh_iff N hN j).mp hj; omega
    rw [hfc, card_fin_succ_adj hN j, ite_eq_right hnot]
  · exact Finset.card_pos.mpr ⟨i.castSucc, by simp⟩

/-- Rectangular grid conforming-partition theorem factored over `card_fin_succ_adj`. -/
private lemma isConformingPartition_of_rectGrid {Nx Ny : ℕ} (hx : 0 < Nx) (hy : 0 < Ny)
    (M : PolytopalMesh (Fin Nx × Fin Ny) ((Fin (Nx + 1) × Fin Ny) ⊕ (Fin Nx × Fin (Ny + 1))))
    (hi_inl : ∀ p j, Sum.inl (p, j) ∈ M.interiorFaces ↔ 0 < p.1 ∧ p.1 < Nx)
    (hi_inr : ∀ i q, Sum.inr (i, q) ∈ M.interiorFaces ↔ 0 < q.1 ∧ q.1 < Ny)
    (hc : ∀ c, M.cellFaces c =
      {Sum.inl (c.1.castSucc, c.2), Sum.inl (c.1.succ, c.2),
        Sum.inr (c.1, c.2.castSucc), Sum.inr (c.1, c.2.succ)}) :
    M.IsConformingPartition := by
  have hcard_inl : ∀ p j, (M.faceCells (Sum.inl (p, j))).card =
      if 0 < p.1 ∧ p.1 < Nx then 2 else 1 := by
    intro p j
    have hfc : M.faceCells (Sum.inl (p, j)) =
        (Finset.univ.filter fun i : Fin Nx ↦ p = i.castSucc ∨ p = i.succ) ×ˢ {j} := by
      ext ⟨i', j'⟩
      simp only [PolytopalMesh.mem_faceCells_iff, hc, Finset.mem_insert, Finset.mem_singleton,
        Sum.inl.injEq, reduceCtorEq, or_false, Finset.mem_product, Finset.mem_filter,
        Finset.mem_univ, true_and, Prod.ext_iff]
      tauto
    rw [hfc, Finset.card_product, Finset.card_singleton, mul_one, card_fin_succ_adj hx p]
  have hcard_inr : ∀ i q, (M.faceCells (Sum.inr (i, q))).card =
      if 0 < q.1 ∧ q.1 < Ny then 2 else 1 := by
    intro i q
    have hfc : M.faceCells (Sum.inr (i, q)) =
        {i} ×ˢ (Finset.univ.filter fun j : Fin Ny ↦ q = j.castSucc ∨ q = j.succ) := by
      ext ⟨i', j'⟩
      simp only [PolytopalMesh.mem_faceCells_iff, hc, Finset.mem_insert, Finset.mem_singleton,
        Sum.inr.injEq, reduceCtorEq, false_or, Finset.mem_product, Finset.mem_filter,
        Finset.mem_univ, true_and, Prod.ext_iff]
      tauto
    rw [hfc, Finset.card_product, Finset.card_singleton, one_mul, card_fin_succ_adj hy q]
  refine ⟨fun F hF ↦ ?_, fun F hF ↦ ?_, fun c ↦ ?_⟩
  · rcases F with ⟨p, j⟩ | ⟨i, q⟩
    · rw [hcard_inl, ite_eq_left ((hi_inl p j).mp hF)]
    · rw [hcard_inr, ite_eq_left ((hi_inr i q).mp hF)]
  · rw [PolytopalMesh.mem_boundaryFaces_iff, PolytopalMesh.isInteriorFace_iff] at hF
    rcases F with ⟨p, j⟩ | ⟨i, q⟩
    · rw [hcard_inl, ite_eq_right (mt (hi_inl p j).mpr hF)]
    · rw [hcard_inr, ite_eq_right (mt (hi_inr i q).mpr hF)]
  · exact Finset.card_pos.mpr ⟨Sum.inl (c.1.castSucc, c.2), by rw [hc]; simp⟩

/-- Open square cell `(i / N, (i + 1) / N) × (j / N, (j + 1) / N)` of the uniform `N × N`
Cartesian grid on `(0, 1)^2`, realized via `TauCeti.polyhedronBox`. -/
def cartesianSquareCellDomain (N : ℕ) (c : Fin N × Fin N) : Opens (EuclideanSpace ℝ (Fin 2)) :=
  TauCeti.polyhedronBox
    (Fin.cases ((c.1 : ℝ) / N) (fun _ ↦ (c.2 : ℝ) / N))
    (Fin.cases (((c.1 : ℝ) + 1) / N) (fun _ ↦ ((c.2 : ℝ) + 1) / N))

/-- Each 2D Cartesian square cell domain coincides with `TauCeti.openPolyhedronOpens`. -/
theorem cartesianSquareCellDomain_eq_openPolyhedronOpens (N : ℕ) (c : Fin N × Fin N) :
    cartesianSquareCellDomain N c =
      TauCeti.openPolyhedronOpens (TauCeti.polyhedronBoxNormal (ι := Fin 2))
        (TauCeti.polyhedronBoxThreshold
          (Fin.cases ((c.1 : ℝ) / N) (fun _ ↦ (c.2 : ℝ) / N))
          (Fin.cases (((c.1 : ℝ) + 1) / N) (fun _ ↦ ((c.2 : ℝ) + 1) / N))) :=
  (TauCeti.openPolyhedronOpens_polyhedronBox _ _).symm

/-- Canonical `N × N` Cartesian square grid mesh on `(0, 1)^2` with cell diameter `√2 / N` and
face diameter `1 / N`. -/
def cartesianSquareMesh (N : ℕ) (hN : 0 < N) :
    PolytopalMesh (Fin N × Fin N) ((Fin (N + 1) × Fin N) ⊕ (Fin N × Fin (N + 1))) where
  interiorFaces :=
    (Finset.univ.filter fun p : Fin (N + 1) × Fin N ↦ 0 < p.1.1 ∧ p.1.1 < N).disjSum
      (Finset.univ.filter fun q : Fin N × Fin (N + 1) ↦ 0 < q.2.1 ∧ q.2.1 < N)
  cellFaces c :=
    {Sum.inl (c.1.castSucc, c.2), Sum.inl (c.1.succ, c.2),
      Sum.inr (c.1, c.2.castSucc), Sum.inr (c.1, c.2.succ)}
  cellDiam := fun _ ↦ Real.sqrt 2 / (N : ℝ)
  faceDiam := fun _ ↦ 1 / (N : ℝ)
  cellDiam_pos := fun _ ↦ div_pos (Real.sqrt_pos.mpr zero_lt_two) (Nat.cast_pos.mpr hN)
  faceDiam_pos := fun _ ↦ one_div_pos.mpr (Nat.cast_pos.mpr hN)

@[simp]
theorem cellDiam_cartesianSquareMesh (N : ℕ) (hN : 0 < N) (c : Fin N × Fin N) :
    (cartesianSquareMesh N hN).cellDiam c = Real.sqrt 2 / (N : ℝ) := rfl

@[simp]
theorem faceDiam_cartesianSquareMesh (N : ℕ) (hN : 0 < N)
    (F : (Fin (N + 1) × Fin N) ⊕ (Fin N × Fin (N + 1))) :
    (cartesianSquareMesh N hN).faceDiam F = 1 / (N : ℝ) := rfl

/-- The global mesh size of `cartesianSquareMesh N hN` equals `√2 / N`. -/
theorem meshSize_cartesianSquareMesh {N : ℕ} (hN : 0 < N) [Nonempty (Fin N)] :
    (cartesianSquareMesh N hN).meshSize = Real.sqrt 2 / (N : ℝ) := by
  rw [PolytopalMesh.meshSize_def]
  exact Finset.sup'_const (Finset.univ_nonempty (α := Fin N × Fin N)) (Real.sqrt 2 / (N : ℝ))

/-- Every `N × N` Cartesian square mesh is shape-regular with constant `ρ = 1 / √2`. -/
theorem isShapeRegular_cartesianSquareMesh (N : ℕ) (hN : 0 < N) :
    (cartesianSquareMesh N hN).IsShapeRegular (1 / Real.sqrt 2) := by
  have hsqrt : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  refine ⟨div_pos one_pos hsqrt, fun K F _ ↦ ⟨?_, ?_⟩⟩
  · simp only [cellDiam_cartesianSquareMesh, faceDiam_cartesianSquareMesh]
    field_simp; norm_num
  · simp only [cellDiam_cartesianSquareMesh, faceDiam_cartesianSquareMesh]
    have h1le : (1 : ℝ) ≤ Real.sqrt 2 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
    exact div_le_div_of_nonneg_right h1le hNpos.le

/-- Every `N × N` Cartesian square mesh is a conforming partition. -/
theorem isConformingPartition_cartesianSquareMesh (N : ℕ) (hN : 0 < N) :
    (cartesianSquareMesh N hN).IsConformingPartition :=
  isConformingPartition_of_rectGrid hN hN (cartesianSquareMesh N hN)
    (fun p j ↦ by simp [cartesianSquareMesh]) (fun i q ↦ by simp [cartesianSquareMesh])
    (fun _ ↦ rfl)

/-- Anisotropic `2 × 2` stretched rectangle mesh of `4 × 1` cells (`cellDiam = √17`, vertical
`faceDiam = 1`, horizontal `faceDiam = 4`), failing `IsShapeRegular (1 / 2)`. -/
def anisotropicRectMesh :
    PolytopalMesh (Fin 2 × Fin 2) ((Fin 3 × Fin 2) ⊕ (Fin 2 × Fin 3)) where
  interiorFaces :=
    (Finset.univ.filter fun p : Fin 3 × Fin 2 ↦ 0 < p.1.1 ∧ p.1.1 < 2).disjSum
      (Finset.univ.filter fun q : Fin 2 × Fin 3 ↦ 0 < q.2.1 ∧ q.2.1 < 2)
  cellFaces c :=
    {Sum.inl (c.1.castSucc, c.2), Sum.inl (c.1.succ, c.2),
      Sum.inr (c.1, c.2.castSucc), Sum.inr (c.1, c.2.succ)}
  cellDiam := fun _ ↦ Real.sqrt 17
  faceDiam := Sum.elim (fun _ ↦ 1) (fun _ ↦ 4)
  cellDiam_pos := fun _ ↦ Real.sqrt_pos.mpr (by norm_num)
  faceDiam_pos := fun F ↦ by cases F <;> simp

/-- `anisotropicRectMesh` is a conforming partition. -/
theorem isConformingPartition_anisotropicRectMesh :
    anisotropicRectMesh.IsConformingPartition :=
  isConformingPartition_of_rectGrid (by norm_num) (by norm_num) anisotropicRectMesh
    (fun p j ↦ by simp [anisotropicRectMesh]) (fun i q ↦ by simp [anisotropicRectMesh])
    (fun _ ↦ rfl)

/-- Negative shape-regularity witness: `anisotropicRectMesh` fails `IsShapeRegular (1 / 2)`. -/
theorem not_isShapeRegular_anisotropicRectMesh :
    ¬ anisotropicRectMesh.IsShapeRegular (1 / 2) := by
  intro h
  have hmem : Sum.inl (0, 0) ∈ anisotropicRectMesh.cellFaces (0, 0) := by
    simp [anisotropicRectMesh]
  have hle := h.mul_cellDiam_le_faceDiam hmem
  simp only [anisotropicRectMesh, Sum.elim_inl] at hle
  have hgt : (2 : ℝ) < Real.sqrt 17 := Real.lt_sqrt_of_sq_lt (by norm_num)
  linarith

/-- Nonconforming mesh witness on `Nontrivial` carriers `Fin 2` and `Fin 2`. -/
def nonconformingEmptyFaceMesh : PolytopalMesh (Fin 2) (Fin 2) where
  interiorFaces := ∅
  cellFaces := fun _ ↦ ∅
  cellDiam := fun _ ↦ 1
  faceDiam := fun _ ↦ 1
  cellDiam_pos := fun _ ↦ one_pos
  faceDiam_pos := fun _ ↦ one_pos

/-- Negative partition witness: `nonconformingEmptyFaceMesh` fails `IsConformingPartition`. -/
theorem not_isConformingPartition_nonconformingEmptyFaceMesh :
    ¬ nonconformingEmptyFaceMesh.IsConformingPartition := by
  intro h; have h1 := h.2.2 0; simp [nonconformingEmptyFaceMesh] at h1

end CanonicalRealizations

/-! ### 3. HHO Local Polynomial Spaces and Degree Configurations -/

section PolynomialSpaces

/-- Local space `ℙ_d^k` of `d`-variate real polynomials of total degree at most `k`. -/
def polySpace (d k : ℕ) : Submodule ℝ (MvPolynomial (Fin d) ℝ) :=
  MvPolynomial.restrictTotalDegree (Fin d) ℝ k

/-- Definitional unfolding of `HybridHighOrder.polySpace`. -/
theorem polySpace_def (d k : ℕ) :
    polySpace d k = MvPolynomial.restrictTotalDegree (Fin d) ℝ k := rfl

@[simp, grind =]
theorem mem_polySpace_iff {d k : ℕ} {p : MvPolynomial (Fin d) ℝ} :
    p ∈ polySpace d k ↔ p.totalDegree ≤ k :=
  MvPolynomial.mem_restrictTotalDegree (Fin d) k p

/-- Exact dimension `dim ℝ (polySpace d k) = (d + k).choose k`. -/
theorem finrank_polySpace (d k : ℕ) :
    finrank ℝ (polySpace d k) = (d + k).choose k :=
  MvPolynomial.finrank_restrictTotalDegree d k

/-- Every local HHO polynomial space `polySpace d k` is finite-dimensional over `ℝ`. -/
instance finiteDimensional_polySpace (d k : ℕ) : FiniteDimensional ℝ (polySpace d k) :=
  Module.finite_of_finrank_pos <| by
    rw [finrank_polySpace]; exact Nat.choose_pos (Nat.le_add_left k d)

/-- Degree monotonicity `k₁ ≤ k₂ → polySpace d k₁ ≤ polySpace d k₂`. -/
theorem polySpace_mono (d : ℕ) {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    polySpace d k₁ ≤ polySpace d k₂ :=
  MvPolynomial.restrictTotalDegree_mono (Fin d) ℝ h

@[simp]
theorem finrank_polySpace_zero (k : ℕ) : finrank ℝ (polySpace 0 k) = 1 := by
  rw [finrank_polySpace, zero_add, Nat.choose_self]

@[simp]
theorem finrank_polySpace_one (k : ℕ) : finrank ℝ (polySpace 1 k) = k + 1 := by
  rw [finrank_polySpace, add_comm, Nat.choose_succ_self_right]

/-- Dimension in `2` variables: `dim ℝ (polySpace 2 k) = (k + 2) * (k + 1) / 2`. -/
theorem finrank_polySpace_two (k : ℕ) :
    finrank ℝ (polySpace 2 k) = (k + 2) * (k + 1) / 2 := by
  rw [finrank_polySpace, add_comm 2 k, Nat.choose_symm_add, Nat.choose_two_right]; simp

/-- Dimension in `3` variables: `dim ℝ (polySpace 3 k) = (k + 3) * (k + 2) * (k + 1) / 6`. -/
theorem finrank_polySpace_three (k : ℕ) :
    finrank ℝ (polySpace 3 k) = (k + 3) * (k + 2) * (k + 1) / 6 := by
  rw [finrank_polySpace, add_comm 3 k, Nat.choose_symm_add]
  have h2 : 2 * (k + 3).choose 2 = (k + 3) * (k + 2) := by
    rw [Nat.choose_two_right, show k + 3 - 1 = k + 2 by omega]
    exact Nat.mul_div_cancel' (by
      simpa [mul_comm] using (Nat.even_mul_succ_self (k + 2)).two_dvd)
  have h3 : 3 * (k + 3).choose 3 = (k + 3).choose 2 * (k + 1) := by
    have hrec := Nat.choose_succ_right_eq (k + 3) 2
    rw [show k + 3 - 2 = k + 1 by omega] at hrec
    linarith
  have h6 : (k + 3) * (k + 2) * (k + 1) = 6 * (k + 3).choose 3 := by nlinarith [h2, h3]
  rw [h6, Nat.mul_div_cancel_left _ (by norm_num)]

/-- Admissible HHO `(faceDegree, cellDegree)` pair `l ∈ {k - 1, k, k + 1}` (requiring `1 ≤ k`
when `l = k - 1`). -/
def IsAdmissibleHHODegree (k l : ℕ) : Prop :=
  l = k ∨ (1 ≤ k ∧ l = k - 1) ∨ l = k + 1

/-- Definitional unfolding of `HybridHighOrder.IsAdmissibleHHODegree`. -/
theorem isAdmissibleHHODegree_def (k l : ℕ) :
    IsAdmissibleHHODegree k l = (l = k ∨ (1 ≤ k ∧ l = k - 1) ∨ l = k + 1) := rfl

@[simp, grind =]
theorem isAdmissibleHHODegree_iff {k l : ℕ} :
    IsAdmissibleHHODegree k l ↔ l = k ∨ (1 ≤ k ∧ l = k - 1) ∨ l = k + 1 := Iff.rfl

/-- Equal-order HHO configuration `(k, k)` is admissible. -/
theorem isAdmissibleHHODegree_self (k : ℕ) : IsAdmissibleHHODegree k k := Or.inl rfl

/-- Higher-order cell configuration `(k, k + 1)` is admissible. -/
theorem isAdmissibleHHODegree_succ (k : ℕ) : IsAdmissibleHHODegree k (k + 1) := Or.inr (Or.inr rfl)

/-- Reduced-order cell configuration `(k, k - 1)` is admissible when `1 ≤ k`. -/
theorem isAdmissibleHHODegree_pred {k : ℕ} (hk : 1 ≤ k) : IsAdmissibleHHODegree k (k - 1) :=
  Or.inr (Or.inl ⟨hk, rfl⟩)

/-- Negative witness: `(0, 2)` is not an admissible HHO degree pair. -/
theorem not_isAdmissibleHHODegree_zero_two : ¬ IsAdmissibleHHODegree 0 2 := by simp

/-- Negative witness: `(1, 3)` is not an admissible HHO degree pair. -/
theorem not_isAdmissibleHHODegree_one_three : ¬ IsAdmissibleHHODegree 1 3 := by simp

end PolynomialSpaces

/-! ### 4. Broken Sobolev and Energy Seminorm Aggregation -/

section BrokenNorm

/-- Squared broken norm `∑ i, (localNorm i)^2` over a finite index type `ι`. -/
def brokenNormSq {ι : Type*} [Fintype ι] (localNorm : ι → ℝ) : ℝ :=
  ∑ i : ι, (localNorm i) ^ 2

/-- Broken `ℓ^2`-aggregated norm `√(∑ i, (localNorm i)^2)` over a finite index type `ι`. -/
def brokenNorm {ι : Type*} [Fintype ι] (localNorm : ι → ℝ) : ℝ :=
  Real.sqrt (brokenNormSq localNorm)

/-- Definitional unfolding of `HybridHighOrder.brokenNormSq`. -/
theorem brokenNormSq_def {ι : Type*} [Fintype ι] (localNorm : ι → ℝ) :
    brokenNormSq localNorm = ∑ i : ι, (localNorm i) ^ 2 := rfl

/-- Definitional unfolding of `HybridHighOrder.brokenNorm`. -/
theorem brokenNorm_def {ι : Type*} [Fintype ι] (localNorm : ι → ℝ) :
    brokenNorm localNorm = Real.sqrt (brokenNormSq localNorm) := rfl

/-- The squared broken norm is nonnegative. -/
theorem brokenNormSq_nonneg {ι : Type*} [Fintype ι] (localNorm : ι → ℝ) :
    0 ≤ brokenNormSq localNorm :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- The broken norm is nonnegative. -/
theorem brokenNorm_nonneg {ι : Type*} [Fintype ι] (localNorm : ι → ℝ) :
    0 ≤ brokenNorm localNorm :=
  Real.sqrt_nonneg _

@[simp, grind =]
theorem brokenNorm_sq {ι : Type*} [Fintype ι] (localNorm : ι → ℝ) :
    brokenNorm localNorm ^ 2 = brokenNormSq localNorm :=
  Real.sq_sqrt (brokenNormSq_nonneg localNorm)

@[simp]
theorem brokenNormSq_zero {ι : Type*} [Fintype ι] : brokenNormSq (0 : ι → ℝ) = 0 := by
  simp [brokenNormSq]

@[simp]
theorem brokenNorm_zero {ι : Type*} [Fintype ι] : brokenNorm (0 : ι → ℝ) = 0 := by
  simp [brokenNorm]

private lemma norm_toLp_eq_brokenNorm {ι : Type*} [Fintype ι] (localNorm : ι → ℝ) :
    ‖(WithLp.toLp 2 localNorm : EuclideanSpace ℝ ι)‖ = brokenNorm localNorm := by
  rw [EuclideanSpace.norm_eq, brokenNorm_def, brokenNormSq_def]
  simp [Real.norm_eq_abs, sq_abs]

/-- Every absolute local component is bounded by the broken norm. -/
theorem abs_localNorm_le_brokenNorm {ι : Type*} [Fintype ι] (localNorm : ι → ℝ) (i : ι) :
    |localNorm i| ≤ brokenNorm localNorm := by
  rw [← Real.sqrt_sq_eq_abs, brokenNorm_def, brokenNormSq_def]
  exact Real.sqrt_le_sqrt
    (Finset.single_le_sum (fun j _ ↦ sq_nonneg (localNorm j)) (Finset.mem_univ i))

/-- Every local component is bounded above by the broken norm. -/
theorem localNorm_le_brokenNorm {ι : Type*} [Fintype ι] (localNorm : ι → ℝ) (i : ι) :
    localNorm i ≤ brokenNorm localNorm :=
  (le_abs_self (localNorm i)).trans (abs_localNorm_le_brokenNorm localNorm i)

/-- Triangle inequality for the broken norm. -/
theorem brokenNorm_add_le {ι : Type*} [Fintype ι] (u v : ι → ℝ) :
    brokenNorm (u + v) ≤ brokenNorm u + brokenNorm v := by
  rw [← norm_toLp_eq_brokenNorm, ← norm_toLp_eq_brokenNorm, ← norm_toLp_eq_brokenNorm]
  exact norm_add_le (WithLp.toLp 2 u) (WithLp.toLp 2 v)

@[simp]
theorem brokenNorm_smul {ι : Type*} [Fintype ι] (c : ℝ) (localNorm : ι → ℝ) :
    brokenNorm (c • localNorm) = |c| * brokenNorm localNorm := by
  rw [← norm_toLp_eq_brokenNorm, ← norm_toLp_eq_brokenNorm,
    show (WithLp.toLp 2 (c • localNorm) : EuclideanSpace ℝ ι) =
      c • WithLp.toLp 2 localNorm from rfl,
    norm_smul, Real.norm_eq_abs]

@[simp, grind =]
theorem brokenNorm_eq_zero_iff {ι : Type*} [Fintype ι] {localNorm : ι → ℝ} :
    brokenNorm localNorm = 0 ↔ ∀ i, localNorm i = 0 := by
  rw [brokenNorm_def, Real.sqrt_eq_zero (brokenNormSq_nonneg localNorm), brokenNormSq_def,
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]
  simp

/-- Monotonicity of `brokenNorm` under pointwise absolute-value domination. -/
theorem brokenNorm_le_of_abs_le {ι : Type*} [Fintype ι] {u v : ι → ℝ}
    (h : ∀ i, |u i| ≤ |v i|) : brokenNorm u ≤ brokenNorm v := by
  rw [brokenNorm_def, brokenNorm_def, brokenNormSq_def, brokenNormSq_def]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ ?_)
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (h i) 2

/-- Pointwise-to-global broken norm aggregation: if `0 ≤ C` and `∀ i, |u i| ≤ C * |w i|`, then
`brokenNorm u ≤ C * brokenNorm w`. -/
theorem brokenNorm_le_of_pointwise {ι : Type*} [Fintype ι] {u w : ι → ℝ} {C : ℝ}
    (hC : 0 ≤ C) (h : ∀ i, |u i| ≤ C * |w i|) :
    brokenNorm u ≤ C * brokenNorm w := by
  calc brokenNorm u
      ≤ brokenNorm (C • w) := brokenNorm_le_of_abs_le fun i ↦ by
        simpa [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg hC] using h i
    _ = C * brokenNorm w := by rw [brokenNorm_smul, abs_of_nonneg hC]

/-- Cellwise-to-global `h^p` error aggregation over `M`: if `0 ≤ C`, `0 ≤ p`, and
`∀ K, |e K| ≤ C * M.cellDiam K ^ p * |g K|`, then
`brokenNorm e ≤ C * M.meshSize ^ p * brokenNorm g`. -/
theorem brokenNorm_le_mul_meshSize_rpow {Cell Face : Type*} [Fintype Cell] [Nonempty Cell]
    (M : PolytopalMesh Cell Face) {e g : Cell → ℝ} {C p : ℝ} (hC : 0 ≤ C) (hp : 0 ≤ p)
    (h : ∀ K, |e K| ≤ C * M.cellDiam K ^ p * |g K|) :
    brokenNorm e ≤ C * M.meshSize ^ p * brokenNorm g := by
  refine brokenNorm_le_of_pointwise (mul_nonneg hC (Real.rpow_nonneg M.meshSize_pos.le p))
    fun K ↦ (h K).trans ?_
  have hpow : M.cellDiam K ^ p ≤ M.meshSize ^ p :=
    Real.rpow_le_rpow (M.cellDiam_pos K).le (M.cellDiam_le_meshSize K) hp
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hC) (abs_nonneg (g K))

end BrokenNorm

end HybridHighOrder

end
