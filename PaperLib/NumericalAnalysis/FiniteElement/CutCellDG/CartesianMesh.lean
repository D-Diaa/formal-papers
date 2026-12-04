module

public import PaperLib.NumericalAnalysis.FiniteElement.HyperrectangleSobolev.Basic

import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Structured Cartesian Background Grids and Cut-Cell Meshes

Constructs axis-aligned structured Cartesian background grids `CartesianGrid d` on
`EuclideanSpace ℝ (Fin d)` for arbitrary dimension `d : ℕ` on top of `FiniteElement.openBox` and
`FiniteElement.boxMeshSize`, together with cut-cell decompositions relative to an open domain
`Ω : Opens (EuclideanSpace ℝ (Fin d))`, explicit uniform meshes, 2D coordinate specializations,
and a concrete 2D tilted-triangle cut domain `cutTriangleΩ` on the `2 × 2` unit square grid.
All theorems are proved under standard Lean axioms.

## Main definitions

* **Cartesian background grids**: `PaperLib.NumericalAnalysis.CutCellDG.CartesianGrid`,
  `PaperLib.NumericalAnalysis.CutCellDG.CartesianGrid.Index`,
  `PaperLib.NumericalAnalysis.CutCellDG.CartesianGrid.instNonemptyIndex`,
  `PaperLib.NumericalAnalysis.CutCellDG.CartesianGrid.domain`,
  `PaperLib.NumericalAnalysis.CutCellDG.CartesianGrid.cell`,
  `PaperLib.NumericalAnalysis.CutCellDG.CartesianGrid.cellMeshSize`,
  `PaperLib.NumericalAnalysis.CutCellDG.CartesianGrid.meshSize`,
  `PaperLib.NumericalAnalysis.CutCellDG.CartesianGrid.skeleton`.
* **Cut-cell meshes**: `PaperLib.NumericalAnalysis.CutCellDG.CartesianGrid.cutCell`,
  `PaperLib.NumericalAnalysis.CutCellDG.CartesianGrid.activeCells`,
  `PaperLib.NumericalAnalysis.CutCellDG.CartesianGrid.interiorFace`.
* **Uniform grids and 2D examples**:
  `PaperLib.NumericalAnalysis.CutCellDG.CartesianGrid.uniform`,
  `PaperLib.NumericalAnalysis.CutCellDG.CartesianGrid.ofAxes`,
  `PaperLib.NumericalAnalysis.CutCellDG.CartesianGrid.rect`,
  `PaperLib.NumericalAnalysis.CutCellDG.CartesianGrid.index2DEquiv`,
  `PaperLib.NumericalAnalysis.CutCellDG.uniformUnitSquare2x2`,
  `PaperLib.NumericalAnalysis.CutCellDG.cutTriangleΩ`.

## Main results

* **Cell geometry and mesh size**:
  `PaperLib.NumericalAnalysis.CutCellDG.CartesianGrid.card_index`,
  `PaperLib.NumericalAnalysis.CutCellDG.CartesianGrid.mem_domain_iff`,
  `PaperLib.NumericalAnalysis.CutCellDG.CartesianGrid.mem_cell_iff`,
  `PaperLib.NumericalAnalysis.CutCellDG.CartesianGrid.cell_le_domain`,
  `PaperLib.NumericalAnalysis.CutCellDG.CartesianGrid.nonempty_cell`,
  `PaperLib.NumericalAnalysis.CutCellDG.CartesianGrid.convex_cell`,
  `PaperLib.NumericalAnalysis.CutCellDG.CartesianGrid.isBounded_cell`,
  `PaperLib.NumericalAnalysis.CutCellDG.CartesianGrid.volume_cell_pos`,
  `PaperLib.NumericalAnalysis.CutCellDG.CartesianGrid.pairwise_disjoint_cell`,
  `PaperLib.NumericalAnalysis.CutCellDG.CartesianGrid.closure_domain`,
  `PaperLib.NumericalAnalysis.CutCellDG.CartesianGrid.closure_cell`,
  `PaperLib.NumericalAnalysis.CutCellDG.CartesianGrid.norm_sub_le_of_mem_closure_cell`,
  `PaperLib.NumericalAnalysis.CutCellDG.CartesianGrid.meshSize_nonneg`,
  `PaperLib.NumericalAnalysis.CutCellDG.CartesianGrid.meshSize_pos`.
* **Measure-zero skeleton and cell partition**:
  `PaperLib.NumericalAnalysis.CutCellDG.closure_openBox`,
  `PaperLib.NumericalAnalysis.CutCellDG.volume_coord_hyperplane_eq_zero`,
  `PaperLib.NumericalAnalysis.CutCellDG.CartesianGrid.iUnion_closure_cell_eq_closure_domain`,
  `PaperLib.NumericalAnalysis.CutCellDG.CartesianGrid.volume_skeleton_eq_zero`,
  `PaperLib.NumericalAnalysis.CutCellDG.CartesianGrid.domain_diff_iUnion_cell_subset_skeleton`,
  `PaperLib.NumericalAnalysis.CutCellDG.CartesianGrid.volume_domain_diff_iUnion_cell_eq_zero`,
  `PaperLib.NumericalAnalysis.CutCellDG.CartesianGrid.iUnion_cell_eq_domain_diff_skeleton`,
  `PaperLib.NumericalAnalysis.CutCellDG.CartesianGrid.sum_volume_cell_eq_volume_domain`.
* **Cut-cell partition and interior faces**:
  `PaperLib.NumericalAnalysis.CutCellDG.CartesianGrid.mem_cutCell_iff`,
  `PaperLib.NumericalAnalysis.CutCellDG.CartesianGrid.mem_activeCells_iff`,
  `PaperLib.NumericalAnalysis.CutCellDG.CartesianGrid.activeCells_nonempty`,
  `PaperLib.NumericalAnalysis.CutCellDG.CartesianGrid.pairwise_disjoint_cutCell`,
  `PaperLib.NumericalAnalysis.CutCellDG.CartesianGrid.iUnion_closure_cutCell_eq_closure`,
  `PaperLib.NumericalAnalysis.CutCellDG.CartesianGrid.volume_diff_biUnion_cutCell_eq_zero`,
  `PaperLib.NumericalAnalysis.CutCellDG.CartesianGrid.sum_volume_cutCell_eq_volume`,
  `PaperLib.NumericalAnalysis.CutCellDG.CartesianGrid.interiorFace_subset_skeleton`,
  `PaperLib.NumericalAnalysis.CutCellDG.CartesianGrid.volume_interiorFace_eq_zero`.
* **Uniform grids and 2D specializations**:
  `PaperLib.NumericalAnalysis.CutCellDG.CartesianGrid.domain_uniform`,
  `PaperLib.NumericalAnalysis.CutCellDG.CartesianGrid.meshSize_uniform`,
  `PaperLib.NumericalAnalysis.CutCellDG.CartesianGrid.card_index_uniform`,
  `PaperLib.NumericalAnalysis.CutCellDG.CartesianGrid.domain_rect`,
  `PaperLib.NumericalAnalysis.CutCellDG.CartesianGrid.volume_cell_two_dim`,
  `PaperLib.NumericalAnalysis.CutCellDG.CartesianGrid.cellMeshSize_two_dim`,
  `PaperLib.NumericalAnalysis.CutCellDG.meshSize_uniformUnitSquare2x2`,
  `PaperLib.NumericalAnalysis.CutCellDG.cutTriangleΩ_subset_domain`,
  `PaperLib.NumericalAnalysis.CutCellDG.nonempty_cutTriangleΩ`,
  `PaperLib.NumericalAnalysis.CutCellDG.convex_cutTriangleΩ`.

## References

* S. C. Brenner and L. R. Scott (2002), *The Mathematical Theory of Finite Element Methods*,
  Texts in Applied Mathematics **15**, Springer, doi:10.1007/978-1-4757-3658-8.
* R. J. LeVeque (2007), *Finite Difference Methods for Ordinary and Partial Differential
  Equations*, SIAM, doi:10.1137/1.9780898717839.
-/

public section

noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped ENNReal

namespace PaperLib.NumericalAnalysis.CutCellDG

section HyperrectangleHelpers

variable {d : ℕ}

/-- Closure of an open nonempty axis-aligned hyperrectangle `FiniteElement.openBox a b` in
`EuclideanSpace ℝ (Fin d)` equals the closed hyperrectangle `{x | ∀ k, a k ≤ x k ∧ x k ≤ b k}`. -/
theorem closure_openBox {a b : Fin d → ℝ} (hab : ∀ k : Fin d, a k < b k) :
    closure (FiniteElement.openBox a b : Set (EuclideanSpace ℝ (Fin d))) =
      {x : EuclideanSpace ℝ (Fin d) | ∀ k : Fin d, a k ≤ x k ∧ x k ≤ b k} := by
  let e : EuclideanSpace ℝ (Fin d) ≃ₜ (Fin d → ℝ) := PiLp.homeomorph 2 (fun _ : Fin d ↦ ℝ)
  have hpre : (FiniteElement.openBox a b : Set (EuclideanSpace ℝ (Fin d))) =
      e ⁻¹' (Set.univ.pi fun k ↦ Ioo (a k) (b k)) := by
    ext x
    simp only [SetLike.mem_coe, FiniteElement.mem_openBox_iff, mem_preimage, mem_pi, mem_univ,
      forall_true_left, mem_Ioo]
    rfl
  rw [hpre, ← e.preimage_closure, closure_pi_set]
  ext x
  simp only [mem_preimage, mem_pi, mem_univ, forall_true_left, mem_ofPred_eq]
  refine forall_congr' fun k ↦ ?_
  rw [closure_Ioo (hab k).ne, mem_Icc]
  rfl

/-- Volume of any coordinate hyperplane `{x : EuclideanSpace ℝ (Fin d) | x k = c}` is zero. -/
theorem volume_coord_hyperplane_eq_zero (k : Fin d) (c : ℝ) :
    volume {x : EuclideanSpace ℝ (Fin d) | x k = c} = 0 := by
  let H : Set (EuclideanSpace ℝ (Fin d)) := {x | x k = c}
  have hH_closed : IsClosed H :=
    isClosed_singleton.preimage (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin d) k).continuous
  have hpre : (WithLp.toLp 2 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) ⁻¹' H =
      Set.univ.pi fun i ↦ if i = k then {c} else Set.univ := by
    ext x
    simp only [mem_preimage, mem_ofPred_eq, mem_pi, mem_univ, forall_true_left, H]
    constructor
    · intro hx i
      split_ifs with h
      · subst h; exact hx
      · trivial
    · intro hx
      simpa using hx k
  change volume H = 0
  rw [← (PiLp.volume_preserving_toLp (Fin d)).measure_preimage
    hH_closed.measurableSet.nullMeasurableSet, hpre]
  change (Measure.pi fun _ : Fin d ↦ (volume : Measure ℝ))
    (Set.univ.pi fun i ↦ if i = k then {c} else Set.univ) = 0
  rw [Measure.pi_pi]
  exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp)

end HyperrectangleHelpers

/-- Structured Cartesian background grid in `EuclideanSpace ℝ (Fin d)` defined by strictly
increasing coordinate breakpoints `coords k : Fin (sizes k + 1) → ℝ` along each axis `k`. -/
structure CartesianGrid (d : ℕ) where
  /-- Number of grid cells along each coordinate axis `k : Fin d`. -/
  sizes : Fin d → ℕ
  /-- Every coordinate axis contains at least one grid cell (`0 < sizes k`). -/
  sizes_pos : ∀ k : Fin d, 0 < sizes k
  /-- Strictly increasing coordinate breakpoints along each axis `k : Fin d`. -/
  coords : ∀ k : Fin d, Fin (sizes k + 1) → ℝ
  /-- Strict monotonicity of the breakpoints `coords k` along each axis. -/
  strictMono : ∀ k : Fin d, StrictMono (coords k)

namespace CartesianGrid

section CoreGrid

variable {d : ℕ}

/-- Monotonicity of the grid breakpoints `G.coords k` along axis `k`. -/
theorem coords_mono (G : CartesianGrid d) (k : Fin d) : Monotone (G.coords k) :=
  (G.strictMono k).monotone

/-- Lower cell endpoint precedes upper cell endpoint along every coordinate axis. -/
theorem coords_castSucc_lt_succ (G : CartesianGrid d) (k : Fin d) (j : Fin (G.sizes k)) :
    G.coords k j.castSucc < G.coords k j.succ :=
  G.strictMono k Fin.castSucc_lt_succ

/-- First grid breakpoint precedes last grid breakpoint along every coordinate axis. -/
theorem coords_zero_lt_last (G : CartesianGrid d) (k : Fin d) :
    G.coords k 0 < G.coords k (Fin.last (G.sizes k)) :=
  G.strictMono k (by simpa [Fin.lt_def] using G.sizes_pos k)

/-- First grid breakpoint is at most the lower endpoint of every cell interval. -/
theorem coords_zero_le_castSucc (G : CartesianGrid d) (k : Fin d) (j : Fin (G.sizes k)) :
    G.coords k 0 ≤ G.coords k j.castSucc :=
  G.coords_mono k (Fin.zero_le _)

/-- Upper endpoint of every cell interval is at most the last grid breakpoint. -/
theorem coords_succ_le_last (G : CartesianGrid d) (k : Fin d) (j : Fin (G.sizes k)) :
    G.coords k j.succ ≤ G.coords k (Fin.last (G.sizes k)) :=
  G.coords_mono k (Fin.le_last _)

/-- Type of multi-indices `∀ k : Fin d, Fin (G.sizes k)` enumerating the cells of `G`. -/
abbrev Index (G : CartesianGrid d) : Type := ∀ k : Fin d, Fin (G.sizes k)

/-- Every Cartesian grid has at least one cell index. -/
@[expose] instance instNonemptyIndex (G : CartesianGrid d) : Nonempty G.Index :=
  ⟨fun k ↦ ⟨0, G.sizes_pos k⟩⟩

/-- Cardinality of the grid cell index type equals the product of axis cell counts. -/
theorem card_index (G : CartesianGrid d) :
    Fintype.card G.Index = ∏ k : Fin d, G.sizes k := by
  simp

/-- Bounding open hyperrectangle domain of `G` spanned by its extreme breakpoints. -/
@[expose] def domain (G : CartesianGrid d) : Opens (EuclideanSpace ℝ (Fin d)) :=
  FiniteElement.openBox (fun k ↦ G.coords k 0) (fun k ↦ G.coords k (Fin.last (G.sizes k)))

/-- Definitional unfolding of `CartesianGrid.domain`. -/
theorem domain_def (G : CartesianGrid d) :
    G.domain =
      FiniteElement.openBox (fun k ↦ G.coords k 0) (fun k ↦ G.coords k (Fin.last (G.sizes k))) :=
  rfl

@[grind =]
theorem mem_domain_iff {G : CartesianGrid d} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ G.domain ↔ ∀ k : Fin d, G.coords k 0 < x k ∧ x k < G.coords k (Fin.last (G.sizes k)) := by
  rw [domain_def, FiniteElement.mem_openBox_iff]

/-- Open grid cell indexed by `idx : G.Index`. -/
@[expose] def cell (G : CartesianGrid d) (idx : G.Index) : Opens (EuclideanSpace ℝ (Fin d)) :=
  FiniteElement.openBox (fun k ↦ G.coords k (idx k).castSucc) (fun k ↦ G.coords k (idx k).succ)

/-- Definitional unfolding of `CartesianGrid.cell`. -/
theorem cell_def (G : CartesianGrid d) (idx : G.Index) :
    G.cell idx = FiniteElement.openBox
      (fun k ↦ G.coords k (idx k).castSucc) (fun k ↦ G.coords k (idx k).succ) :=
  rfl

@[grind =]
theorem mem_cell_iff {G : CartesianGrid d} {idx : G.Index} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ G.cell idx ↔
      ∀ k : Fin d, G.coords k (idx k).castSucc < x k ∧ x k < G.coords k (idx k).succ := by
  rw [cell_def, FiniteElement.mem_openBox_iff]

/-- Every open grid cell is contained in the grid domain `G.domain`. -/
theorem cell_le_domain (G : CartesianGrid d) (idx : G.Index) : G.cell idx ≤ G.domain := by
  intro x hx
  rw [mem_domain_iff]
  rw [mem_cell_iff] at hx
  intro k
  exact ⟨(G.coords_zero_le_castSucc k (idx k)).trans_lt (hx k).1,
    (hx k).2.trans_le (G.coords_succ_le_last k (idx k))⟩

/-- The bounding open grid domain `G.domain` is nonempty. -/
theorem nonempty_domain (G : CartesianGrid d) :
    (G.domain : Set (EuclideanSpace ℝ (Fin d))).Nonempty :=
  FiniteElement.nonempty_openBox G.coords_zero_lt_last

/-- The bounding open grid domain `G.domain` is convex. -/
theorem convex_domain (G : CartesianGrid d) :
    Convex ℝ (G.domain : Set (EuclideanSpace ℝ (Fin d))) :=
  FiniteElement.convex_openBox _ _

/-- The bounding open grid domain `G.domain` is bounded. -/
theorem isBounded_domain (G : CartesianGrid d) :
    Bornology.IsBounded (G.domain : Set (EuclideanSpace ℝ (Fin d))) :=
  FiniteElement.isBounded_openBox _ _

/-- Lebesgue volume of the bounding open grid domain `G.domain`. -/
theorem volume_domain (G : CartesianGrid d) :
    volume (G.domain : Set (EuclideanSpace ℝ (Fin d))) =
      ∏ k : Fin d, ENNReal.ofReal (G.coords k (Fin.last (G.sizes k)) - G.coords k 0) :=
  FiniteElement.volume_openBox _ _

/-- The bounding open grid domain `G.domain` has strictly positive Lebesgue volume. -/
theorem volume_domain_pos (G : CartesianGrid d) :
    0 < volume (G.domain : Set (EuclideanSpace ℝ (Fin d))) :=
  FiniteElement.volume_openBox_pos G.coords_zero_lt_last

/-- The bounding open grid domain `G.domain` has finite Lebesgue volume. -/
theorem volume_domain_ne_top (G : CartesianGrid d) :
    volume (G.domain : Set (EuclideanSpace ℝ (Fin d))) ≠ ⊤ :=
  FiniteElement.volume_openBox_ne_top _ _

/-- Every open grid cell `G.cell idx` is nonempty. -/
theorem nonempty_cell (G : CartesianGrid d) (idx : G.Index) :
    (G.cell idx : Set (EuclideanSpace ℝ (Fin d))).Nonempty :=
  FiniteElement.nonempty_openBox fun k ↦ G.coords_castSucc_lt_succ k (idx k)

/-- Every open grid cell `G.cell idx` is convex. -/
theorem convex_cell (G : CartesianGrid d) (idx : G.Index) :
    Convex ℝ (G.cell idx : Set (EuclideanSpace ℝ (Fin d))) :=
  FiniteElement.convex_openBox _ _

/-- Every open grid cell `G.cell idx` is bounded. -/
theorem isBounded_cell (G : CartesianGrid d) (idx : G.Index) :
    Bornology.IsBounded (G.cell idx : Set (EuclideanSpace ℝ (Fin d))) :=
  FiniteElement.isBounded_openBox _ _

/-- Lebesgue volume of an open grid cell `G.cell idx`. -/
theorem volume_cell (G : CartesianGrid d) (idx : G.Index) :
    volume (G.cell idx : Set (EuclideanSpace ℝ (Fin d))) =
      ∏ k : Fin d, ENNReal.ofReal (G.coords k (idx k).succ - G.coords k (idx k).castSucc) :=
  FiniteElement.volume_openBox _ _

/-- Every open grid cell `G.cell idx` has strictly positive Lebesgue volume. -/
theorem volume_cell_pos (G : CartesianGrid d) (idx : G.Index) :
    0 < volume (G.cell idx : Set (EuclideanSpace ℝ (Fin d))) :=
  FiniteElement.volume_openBox_pos fun k ↦ G.coords_castSucc_lt_succ k (idx k)

/-- Every open grid cell `G.cell idx` has finite Lebesgue volume. -/
theorem volume_cell_ne_top (G : CartesianGrid d) (idx : G.Index) :
    volume (G.cell idx : Set (EuclideanSpace ℝ (Fin d))) ≠ ⊤ :=
  FiniteElement.volume_openBox_ne_top _ _

/-- Maximal coordinate side length `h_K` of a single grid cell `G.cell idx` (`0` if `d = 0`). -/
@[expose] def cellMeshSize (G : CartesianGrid d) (idx : G.Index) : ℝ :=
  FiniteElement.boxMeshSize
    (fun k ↦ G.coords k (idx k).castSucc) (fun k ↦ G.coords k (idx k).succ)

/-- Definitional unfolding of `CartesianGrid.cellMeshSize`. -/
theorem cellMeshSize_def (G : CartesianGrid d) (idx : G.Index) :
    G.cellMeshSize idx = FiniteElement.boxMeshSize
      (fun k ↦ G.coords k (idx k).castSucc) (fun k ↦ G.coords k (idx k).succ) :=
  rfl

/-- Global mesh size `h = max_{idx} h_K` of `G` (`0` if `d = 0`). -/
@[expose] def meshSize (G : CartesianGrid d) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty G.cellMeshSize

/-- Definitional unfolding of `CartesianGrid.meshSize`. -/
theorem meshSize_def (G : CartesianGrid d) :
    G.meshSize = Finset.univ.sup' Finset.univ_nonempty G.cellMeshSize :=
  rfl

/-- Every coordinate side length of `G.cell idx` is bounded above by `G.cellMeshSize idx`. -/
theorem side_le_cellMeshSize (G : CartesianGrid d) (idx : G.Index) (k : Fin d) :
    G.coords k (idx k).succ - G.coords k (idx k).castSucc ≤ G.cellMeshSize idx := by
  rw [cellMeshSize_def]
  exact FiniteElement.le_boxMeshSize
    (fun j ↦ G.coords j (idx j).castSucc) (fun j ↦ G.coords j (idx j).succ) k

/-- Nonnegativity of `G.cellMeshSize idx`. -/
theorem cellMeshSize_nonneg (G : CartesianGrid d) (idx : G.Index) : 0 ≤ G.cellMeshSize idx :=
  FiniteElement.boxMeshSize_nonneg fun k ↦ (G.coords_castSucc_lt_succ k (idx k)).le

/-- Strict positivity of `G.cellMeshSize idx` in positive dimension `0 < d`. -/
theorem cellMeshSize_pos (G : CartesianGrid d) (hd : 0 < d) (idx : G.Index) :
    0 < G.cellMeshSize idx :=
  FiniteElement.boxMeshSize_pos hd fun k ↦ G.coords_castSucc_lt_succ k (idx k)

/-- Each cell mesh size is bounded above by the global mesh size `G.meshSize`. -/
theorem cellMeshSize_le_meshSize (G : CartesianGrid d) (idx : G.Index) :
    G.cellMeshSize idx ≤ G.meshSize :=
  Finset.le_sup' G.cellMeshSize (Finset.mem_univ idx)

/-- Every cell side length is bounded above by the global mesh size `G.meshSize`. -/
theorem side_le_meshSize (G : CartesianGrid d) (idx : G.Index) (k : Fin d) :
    G.coords k (idx k).succ - G.coords k (idx k).castSucc ≤ G.meshSize :=
  (G.side_le_cellMeshSize idx k).trans (G.cellMeshSize_le_meshSize idx)

/-- Nonnegativity of the global mesh size `G.meshSize`. -/
theorem meshSize_nonneg (G : CartesianGrid d) : 0 ≤ G.meshSize := by
  let idx0 : G.Index := Classical.arbitrary G.Index
  exact (G.cellMeshSize_nonneg idx0).trans (G.cellMeshSize_le_meshSize idx0)

/-- Strict positivity of the global mesh size `G.meshSize` whenever `0 < d`. -/
theorem meshSize_pos (G : CartesianGrid d) (hd : 0 < d) : 0 < G.meshSize := by
  let idx0 : G.Index := Classical.arbitrary G.Index
  exact (G.cellMeshSize_pos hd idx0).trans_le (G.cellMeshSize_le_meshSize idx0)

/-- In dimension `d = 0`, the global mesh size `G.meshSize` vanishes. -/
theorem meshSize_eq_zero_of_zero_dim (G : CartesianGrid 0) : G.meshSize = 0 := by
  rw [meshSize_def]
  refine le_antisymm (Finset.sup'_le _ _ fun idx _ ↦ ?_) ?_
  · rw [cellMeshSize_def, FiniteElement.boxMeshSize_def]
    simp
  · exact meshSize_nonneg G

/-- Distinct cell indices yield pairwise disjoint open grid cells. -/
theorem pairwise_disjoint_cell (G : CartesianGrid d) :
    Pairwise fun idx₁ idx₂ ↦
      Disjoint (G.cell idx₁ : Set (EuclideanSpace ℝ (Fin d)))
        (G.cell idx₂ : Set (EuclideanSpace ℝ (Fin d))) := by
  intro idx₁ idx₂ hne
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  rw [SetLike.mem_coe, mem_cell_iff] at hx₁ hx₂
  have hdiff : ∃ k : Fin d, idx₁ k ≠ idx₂ k := by
    by_contra h
    push Not at h
    exact hne (funext h)
  obtain ⟨k, hk⟩ := hdiff
  rcases lt_or_gt_of_ne hk with hlt | hgt
  · have hle : (idx₁ k).succ ≤ (idx₂ k).castSucc := by
      change (idx₁ k).val + 1 ≤ (idx₂ k).val
      exact Nat.succ_le_of_lt hlt
    have hcoord := G.coords_mono k hle
    linarith [(hx₁ k).2, (hx₂ k).1]
  · have hle : (idx₂ k).succ ≤ (idx₁ k).castSucc := by
      change (idx₂ k).val + 1 ≤ (idx₁ k).val
      exact Nat.succ_le_of_lt hgt
    have hcoord := G.coords_mono k hle
    linarith [(hx₂ k).2, (hx₁ k).1]

/-- Explicit closed-hyperrectangle characterization of `closure G.domain`. -/
theorem closure_domain (G : CartesianGrid d) :
    closure (G.domain : Set (EuclideanSpace ℝ (Fin d))) =
      {x : EuclideanSpace ℝ (Fin d) |
        ∀ k : Fin d, G.coords k 0 ≤ x k ∧ x k ≤ G.coords k (Fin.last (G.sizes k))} := by
  rw [domain_def]
  exact closure_openBox G.coords_zero_lt_last

/-- Explicit closed-hyperrectangle characterization of `closure (G.cell idx)`. -/
theorem closure_cell (G : CartesianGrid d) (idx : G.Index) :
    closure (G.cell idx : Set (EuclideanSpace ℝ (Fin d))) =
      {x : EuclideanSpace ℝ (Fin d) |
        ∀ k : Fin d, G.coords k (idx k).castSucc ≤ x k ∧ x k ≤ G.coords k (idx k).succ} := by
  rw [cell_def]
  exact closure_openBox fun k ↦ G.coords_castSucc_lt_succ k (idx k)

/-- Euclidean diameter bound on each closed grid cell: `‖x - y‖ ≤ √d * G.cellMeshSize idx`. -/
theorem norm_sub_le_of_mem_closure_cell (G : CartesianGrid d) (idx : G.Index)
    {x y : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ closure (G.cell idx : Set (EuclideanSpace ℝ (Fin d))))
    (hy : y ∈ closure (G.cell idx : Set (EuclideanSpace ℝ (Fin d)))) :
    ‖x - y‖ ≤ Real.sqrt d * G.cellMeshSize idx := by
  rw [closure_cell] at hx hy
  have hnn : 0 ≤ G.cellMeshSize idx := G.cellMeshSize_nonneg idx
  rw [EuclideanSpace.norm_eq, ← Real.sqrt_sq hnn, ← Real.sqrt_mul (Nat.cast_nonneg d)]
  refine Real.sqrt_le_sqrt ?_
  have hsum : ∑ k : Fin d, ‖(x - y) k‖ ^ 2 ≤ ∑ _k : Fin d, (G.cellMeshSize idx) ^ 2 := by
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have hxk := hx k
    have hyk := hy k
    have habs : |x k - y k| ≤ G.coords k (idx k).succ - G.coords k (idx k).castSucc :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    have hle : |x k - y k| ≤ G.cellMeshSize idx := habs.trans (G.side_le_cellMeshSize idx k)
    have hsq : |x k - y k| ^ 2 ≤ (G.cellMeshSize idx) ^ 2 :=
      sq_le_sq' (by linarith [abs_nonneg (x k - y k)]) hle
    simpa [PiLp.sub_apply, Real.norm_eq_abs, sq_abs] using hsq
  simpa [Finset.sum_const, Finset.card_fin, nsmul_eq_mul] using hsum

private lemma exists_fin_mem_Icc_of_le_last {n : ℕ} (hn : 0 < n) {c : Fin (n + 1) → ℝ}
    (hc : Monotone c) {t : ℝ} (ht0 : c 0 ≤ t) :
    ∀ (m : ℕ) (hm : m ≤ n), t ≤ c ⟨m, Nat.lt_succ_of_le hm⟩ →
      ∃ j : Fin n, c j.castSucc ≤ t ∧ t ≤ c j.succ
  | 0, _, htm => by
    refine ⟨⟨0, hn⟩, ?_, ?_⟩
    · simpa using ht0
    · exact htm.trans (hc (Fin.zero_le (⟨0, hn⟩ : Fin n).succ))
  | m + 1, hm, htm => by
    by_cases hm' : t ≤ c ⟨m, Nat.lt_succ_of_le (Nat.le_of_succ_le hm)⟩
    · exact exists_fin_mem_Icc_of_le_last hn hc ht0 m (Nat.le_of_succ_le hm) hm'
    · refine ⟨⟨m, hm⟩, ?_, ?_⟩
      · exact le_of_not_ge hm'
      · exact htm

/-- The union of closures of all grid cells covers `closure G.domain`. -/
theorem iUnion_closure_cell_eq_closure_domain (G : CartesianGrid d) :
    (⋃ idx : G.Index, closure (G.cell idx : Set (EuclideanSpace ℝ (Fin d)))) =
      closure (G.domain : Set (EuclideanSpace ℝ (Fin d))) := by
  refine subset_antisymm ?_ ?_
  · exact iUnion_subset fun idx ↦ closure_mono (SetLike.coe_subset_coe.mpr (G.cell_le_domain idx))
  · intro x hx
    rw [closure_domain] at hx
    have hcoord : ∀ k : Fin d, ∃ j : Fin (G.sizes k),
        G.coords k j.castSucc ≤ x k ∧ x k ≤ G.coords k j.succ := by
      intro k
      have hxk := hx k
      exact exists_fin_mem_Icc_of_le_last (G.sizes_pos k) (G.coords_mono k) hxk.1
        (G.sizes k) le_rfl (by simpa [Fin.last] using hxk.2)
    choose idx hidx using hcoord
    exact mem_iUnion.mpr ⟨idx, by rw [closure_cell]; exact hidx⟩

/-- Finite union of all axis-aligned grid hyperplanes `{x | x k = G.coords k j}` of `G`. -/
@[expose] def skeleton (G : CartesianGrid d) : Set (EuclideanSpace ℝ (Fin d)) :=
  ⋃ (k : Fin d) (j : Fin (G.sizes k + 1)), {x : EuclideanSpace ℝ (Fin d) | x k = G.coords k j}

/-- Definitional unfolding of `CartesianGrid.skeleton`. -/
theorem skeleton_def (G : CartesianGrid d) :
    G.skeleton =
      ⋃ (k : Fin d) (j : Fin (G.sizes k + 1)),
        {x : EuclideanSpace ℝ (Fin d) | x k = G.coords k j} :=
  rfl

@[grind =]
theorem mem_skeleton_iff {G : CartesianGrid d} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ G.skeleton ↔ ∃ (k : Fin d) (j : Fin (G.sizes k + 1)), x k = G.coords k j := by
  simp [skeleton_def]

/-- The grid skeleton `G.skeleton` is closed in `EuclideanSpace ℝ (Fin d)`. -/
theorem isClosed_skeleton (G : CartesianGrid d) : IsClosed G.skeleton := by
  rw [skeleton_def]
  refine isClosed_iUnion_of_finite fun k ↦ isClosed_iUnion_of_finite fun j ↦ ?_
  exact isClosed_singleton.preimage (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin d) k).continuous

/-- The grid skeleton `G.skeleton` has Lebesgue measure zero. -/
theorem volume_skeleton_eq_zero (G : CartesianGrid d) : volume G.skeleton = 0 := by
  rw [skeleton_def]
  exact measure_iUnion_null fun k ↦ measure_iUnion_null fun j ↦
    volume_coord_hyperplane_eq_zero k (G.coords k j)

/-- Points in `G.domain` outside all open grid cells lie on the grid skeleton `G.skeleton`. -/
theorem domain_diff_iUnion_cell_subset_skeleton (G : CartesianGrid d) :
    (G.domain : Set (EuclideanSpace ℝ (Fin d))) \
        (⋃ idx : G.Index, (G.cell idx : Set (EuclideanSpace ℝ (Fin d)))) ⊆
      G.skeleton := by
  intro x ⟨hxdom, hxnot⟩
  have hxcl : x ∈ closure (G.domain : Set (EuclideanSpace ℝ (Fin d))) := subset_closure hxdom
  rw [← G.iUnion_closure_cell_eq_closure_domain, mem_iUnion] at hxcl
  obtain ⟨idx, hxcl_idx⟩ := hxcl
  rw [closure_cell] at hxcl_idx
  have hxnot_idx : x ∉ G.cell idx := fun h ↦ hxnot (mem_iUnion.mpr ⟨idx, h⟩)
  rw [mem_cell_iff] at hxnot_idx
  push Not at hxnot_idx
  obtain ⟨k, hk⟩ := hxnot_idx
  have hle := hxcl_idx k
  rw [mem_skeleton_iff]
  rcases lt_or_eq_of_le hle.1 with hlt | heq
  · exact ⟨k, (idx k).succ, le_antisymm hle.2 (hk hlt)⟩
  · exact ⟨k, (idx k).castSucc, heq.symm⟩

/-- Complement of the union of open cells in `G.domain` has Lebesgue measure zero. -/
theorem volume_domain_diff_iUnion_cell_eq_zero (G : CartesianGrid d) :
    volume ((G.domain : Set (EuclideanSpace ℝ (Fin d))) \
      ⋃ idx : G.Index, (G.cell idx : Set (EuclideanSpace ℝ (Fin d)))) = 0 :=
  measure_mono_null G.domain_diff_iUnion_cell_subset_skeleton G.volume_skeleton_eq_zero

/-- The union of all open cells equals the grid domain minus the grid skeleton. -/
theorem iUnion_cell_eq_domain_diff_skeleton (G : CartesianGrid d) :
    (⋃ idx : G.Index, (G.cell idx : Set (EuclideanSpace ℝ (Fin d)))) =
      (G.domain : Set (EuclideanSpace ℝ (Fin d))) \ G.skeleton := by
  refine subset_antisymm ?_ ?_
  · intro x hx
    rw [mem_iUnion] at hx
    obtain ⟨idx, hxidx⟩ := hx
    refine ⟨G.cell_le_domain idx hxidx, ?_⟩
    rw [mem_skeleton_iff]
    rintro ⟨k, j, hxj⟩
    rw [SetLike.mem_coe, mem_cell_iff] at hxidx
    have hxk := hxidx k
    rcases le_or_gt j (idx k).castSucc with hle | hgt
    · have hc := G.coords_mono k hle
      linarith [hxk.1]
    · have hle_succ : (idx k).succ ≤ j := by
        change (idx k).val + 1 ≤ j.val
        rw [Fin.lt_def, Fin.val_castSucc] at hgt
        exact Nat.succ_le_of_lt hgt
      have hc := G.coords_mono k hle_succ
      linarith [hxk.2]
  · intro x ⟨hxdom, hxs⟩
    by_contra hxnot
    exact hxs (G.domain_diff_iUnion_cell_subset_skeleton ⟨hxdom, hxnot⟩)

/-- Sum of Lebesgue volumes of all grid cells equals the volume of `G.domain`. -/
theorem sum_volume_cell_eq_volume_domain (G : CartesianGrid d) :
    ∑ idx : G.Index, volume (G.cell idx : Set (EuclideanSpace ℝ (Fin d))) =
      volume (G.domain : Set (EuclideanSpace ℝ (Fin d))) := by
  have hunion : volume (⋃ idx : G.Index, (G.cell idx : Set (EuclideanSpace ℝ (Fin d)))) =
      ∑ idx : G.Index, volume (G.cell idx : Set (EuclideanSpace ℝ (Fin d))) := by
    rw [measure_iUnion G.pairwise_disjoint_cell fun idx ↦ (G.cell idx).isOpen.measurableSet,
      tsum_fintype]
  have hsub : (⋃ idx : G.Index, (G.cell idx : Set (EuclideanSpace ℝ (Fin d)))) ⊆
      (G.domain : Set (EuclideanSpace ℝ (Fin d))) :=
    iUnion_subset fun idx ↦ SetLike.coe_subset_coe.mpr (G.cell_le_domain idx)
  have hdiff : volume (G.domain : Set (EuclideanSpace ℝ (Fin d))) =
      volume (⋃ idx : G.Index, (G.cell idx : Set (EuclideanSpace ℝ (Fin d)))) :=
    (measure_sdiff_null G.volume_domain_diff_iUnion_cell_eq_zero).symm.trans (by
      rw [sdiff_sdiff_eq_self hsub])
  rw [← hunion, hdiff]

end CoreGrid

section CutCellMesh

variable {d : ℕ}

/-- Cut cell `G.cell idx ⊓ Ω` obtained by intersecting an open grid cell with an open domain
`Ω`. -/
@[expose] def cutCell (G : CartesianGrid d) (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (idx : G.Index) : Opens (EuclideanSpace ℝ (Fin d)) :=
  G.cell idx ⊓ Ω

/-- Definitional unfolding of `CartesianGrid.cutCell`. -/
theorem cutCell_def (G : CartesianGrid d) (Ω : Opens (EuclideanSpace ℝ (Fin d))) (idx : G.Index) :
    G.cutCell Ω idx = G.cell idx ⊓ Ω :=
  rfl

@[simp, grind =]
theorem mem_cutCell_iff {G : CartesianGrid d} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {idx : G.Index} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ G.cutCell Ω idx ↔ x ∈ G.cell idx ∧ x ∈ Ω :=
  Iff.rfl

/-- Every cut cell is contained in its parent open grid cell. -/
theorem cutCell_le_cell (G : CartesianGrid d) (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (idx : G.Index) : G.cutCell Ω idx ≤ G.cell idx :=
  inf_le_left

/-- Every cut cell is contained in the cut domain `Ω`. -/
theorem cutCell_le_domain (G : CartesianGrid d) (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (idx : G.Index) : G.cutCell Ω idx ≤ Ω :=
  inf_le_right

/-- Every cut cell is bounded. -/
theorem isBounded_cutCell (G : CartesianGrid d) (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (idx : G.Index) : Bornology.IsBounded (G.cutCell Ω idx : Set (EuclideanSpace ℝ (Fin d))) :=
  (G.isBounded_cell idx).subset (SetLike.coe_subset_coe.mpr (G.cutCell_le_cell Ω idx))

/-- Finite set of grid indices `idx` whose cut cell `G.cutCell Ω idx` is nonempty. -/
noncomputable def activeCells (G : CartesianGrid d) (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    Finset G.Index :=
  @Finset.filter G.Index (fun idx ↦ (G.cutCell Ω idx : Set (EuclideanSpace ℝ (Fin d))).Nonempty)
    (Classical.decPred _) Finset.univ

@[simp, grind =]
theorem mem_activeCells_iff {G : CartesianGrid d} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {idx : G.Index} :
    idx ∈ G.activeCells Ω ↔ (G.cutCell Ω idx : Set (EuclideanSpace ℝ (Fin d))).Nonempty := by
  classical
  simp [activeCells]

/-- Any nonempty open subset `Ω ⊆ G.domain` intersects at least one grid cell. -/
theorem activeCells_nonempty (G : CartesianGrid d) (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (hΩne : (Ω : Set (EuclideanSpace ℝ (Fin d))).Nonempty)
    (hΩsub : (Ω : Set (EuclideanSpace ℝ (Fin d))) ⊆
      (G.domain : Set (EuclideanSpace ℝ (Fin d)))) :
    (G.activeCells Ω).Nonempty := by
  obtain ⟨x, hxΩ⟩ := hΩne
  have hxcl : x ∈ closure (G.domain : Set (EuclideanSpace ℝ (Fin d))) :=
    subset_closure (hΩsub hxΩ)
  rw [← G.iUnion_closure_cell_eq_closure_domain, mem_iUnion] at hxcl
  obtain ⟨idx, hxcl_idx⟩ := hxcl
  have hne : ((G.cell idx : Set (EuclideanSpace ℝ (Fin d))) ∩ (Ω : Set _)).Nonempty :=
    (closure_inter_open_nonempty_iff Ω.isOpen).mp ⟨x, hxcl_idx, hxΩ⟩
  refine ⟨idx, mem_activeCells_iff.mpr ?_⟩
  simpa [cutCell_def] using hne

/-- Distinct cell indices yield pairwise disjoint cut cells. -/
theorem pairwise_disjoint_cutCell (G : CartesianGrid d) (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    Pairwise fun idx₁ idx₂ ↦
      Disjoint (G.cutCell Ω idx₁ : Set (EuclideanSpace ℝ (Fin d)))
        (G.cutCell Ω idx₂ : Set (EuclideanSpace ℝ (Fin d))) := by
  intro idx₁ idx₂ hne
  exact (G.pairwise_disjoint_cell hne).mono
    (SetLike.coe_subset_coe.mpr (G.cutCell_le_cell Ω idx₁))
    (SetLike.coe_subset_coe.mpr (G.cutCell_le_cell Ω idx₂))

private lemma mem_closure_inter_of_isOpen {X : Type*} [TopologicalSpace X]
    {s t : Set X} (ht : IsOpen t) {x : X} (hx : x ∈ closure s) (hxt : x ∈ t) :
    x ∈ closure (s ∩ t) := by
  rw [mem_closure_iff]
  intro o ho hxo
  have hne := mem_closure_iff.mp hx (o ∩ t) (ho.inter ht) ⟨hxo, hxt⟩
  obtain ⟨y, ⟨hyo, hyt⟩, hys⟩ := hne
  exact ⟨y, hyo, hys, hyt⟩

/-- The closures of all active cut cells cover `closure Ω` whenever `Ω ⊆ G.domain`. -/
theorem iUnion_closure_cutCell_eq_closure (G : CartesianGrid d)
    (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (hΩsub : (Ω : Set (EuclideanSpace ℝ (Fin d))) ⊆
      (G.domain : Set (EuclideanSpace ℝ (Fin d)))) :
    (⋃ idx ∈ G.activeCells Ω, closure (G.cutCell Ω idx : Set (EuclideanSpace ℝ (Fin d)))) =
      closure (Ω : Set (EuclideanSpace ℝ (Fin d))) := by
  refine subset_antisymm ?_ ?_
  · exact iUnion₂_subset fun idx _ ↦
      closure_mono (SetLike.coe_subset_coe.mpr (G.cutCell_le_domain Ω idx))
  · have hclosed : IsClosed
        (⋃ idx ∈ G.activeCells Ω, closure (G.cutCell Ω idx : Set (EuclideanSpace ℝ (Fin d)))) :=
      (G.activeCells Ω).finite_toSet.isClosed_biUnion fun _ _ ↦ isClosed_closure
    refine closure_minimal (fun x hxΩ ↦ ?_) hclosed
    have hxcl : x ∈ closure (G.domain : Set (EuclideanSpace ℝ (Fin d))) :=
      subset_closure (hΩsub hxΩ)
    rw [← G.iUnion_closure_cell_eq_closure_domain, mem_iUnion] at hxcl
    obtain ⟨idx, hxcl_idx⟩ := hxcl
    have hxcut : x ∈ closure (G.cutCell Ω idx : Set (EuclideanSpace ℝ (Fin d))) := by
      have hsub := mem_closure_inter_of_isOpen Ω.isOpen hxcl_idx hxΩ
      simpa [cutCell_def] using hsub
    have hact : idx ∈ G.activeCells Ω := by
      rw [mem_activeCells_iff]
      by_contra hempty
      rw [not_nonempty_iff_eq_empty] at hempty
      rw [hempty, closure_empty] at hxcut
      exact hxcut
    exact mem_biUnion hact hxcut

/-- The union of active cut cells equals `(⋃ idx, G.cell idx) ∩ Ω`. -/
theorem biUnion_cutCell_eq_inter (G : CartesianGrid d) (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    (⋃ idx ∈ G.activeCells Ω, (G.cutCell Ω idx : Set (EuclideanSpace ℝ (Fin d)))) =
      (⋃ idx : G.Index, (G.cell idx : Set (EuclideanSpace ℝ (Fin d)))) ∩ (Ω : Set _) := by
  ext x
  simp only [mem_iUnion, SetLike.mem_coe, mem_cutCell_iff, mem_inter_iff, mem_activeCells_iff]
  constructor
  · rintro ⟨idx, _, hxc, hxΩ⟩
    exact ⟨⟨idx, hxc⟩, hxΩ⟩
  · rintro ⟨⟨idx, hxc⟩, hxΩ⟩
    exact ⟨idx, ⟨x, hxc, hxΩ⟩, hxc, hxΩ⟩

/-- Points of `Ω ⊆ G.domain` missed by the active cut cells lie on the grid skeleton. -/
theorem diff_biUnion_cutCell_subset_skeleton (G : CartesianGrid d)
    (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (hΩsub : (Ω : Set (EuclideanSpace ℝ (Fin d))) ⊆
      (G.domain : Set (EuclideanSpace ℝ (Fin d)))) :
    (Ω : Set (EuclideanSpace ℝ (Fin d))) \
        (⋃ idx ∈ G.activeCells Ω, (G.cutCell Ω idx : Set (EuclideanSpace ℝ (Fin d)))) ⊆
      G.skeleton := by
  rw [biUnion_cutCell_eq_inter]
  intro x ⟨hxΩ, hxnot⟩
  refine G.domain_diff_iUnion_cell_subset_skeleton ⟨hΩsub hxΩ, fun h ↦ hxnot ⟨h, hxΩ⟩⟩

/-- Complement of the union of active cut cells inside `Ω ⊆ G.domain` has measure zero. -/
theorem volume_diff_biUnion_cutCell_eq_zero (G : CartesianGrid d)
    (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (hΩsub : (Ω : Set (EuclideanSpace ℝ (Fin d))) ⊆
      (G.domain : Set (EuclideanSpace ℝ (Fin d)))) :
    volume ((Ω : Set (EuclideanSpace ℝ (Fin d))) \
      ⋃ idx ∈ G.activeCells Ω, (G.cutCell Ω idx : Set (EuclideanSpace ℝ (Fin d)))) = 0 :=
  measure_mono_null (G.diff_biUnion_cutCell_subset_skeleton Ω hΩsub) G.volume_skeleton_eq_zero

/-- Sum of Lebesgue volumes of the active cut cells equals the Lebesgue volume of `Ω`. -/
theorem sum_volume_cutCell_eq_volume (G : CartesianGrid d)
    (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (hΩsub : (Ω : Set (EuclideanSpace ℝ (Fin d))) ⊆
      (G.domain : Set (EuclideanSpace ℝ (Fin d)))) :
    ∑ idx ∈ G.activeCells Ω, volume (G.cutCell Ω idx : Set (EuclideanSpace ℝ (Fin d))) =
      volume (Ω : Set (EuclideanSpace ℝ (Fin d))) := by
  have hunion :
      volume (⋃ idx ∈ G.activeCells Ω, (G.cutCell Ω idx : Set (EuclideanSpace ℝ (Fin d)))) =
        ∑ idx ∈ G.activeCells Ω, volume (G.cutCell Ω idx : Set (EuclideanSpace ℝ (Fin d))) :=
    measure_biUnion_finset (fun idx₁ _ idx₂ _ hne ↦ G.pairwise_disjoint_cutCell Ω hne)
      fun idx _ ↦ (G.cutCell Ω idx).isOpen.measurableSet
  have hsub : (⋃ idx ∈ G.activeCells Ω, (G.cutCell Ω idx : Set (EuclideanSpace ℝ (Fin d)))) ⊆
      (Ω : Set (EuclideanSpace ℝ (Fin d))) :=
    iUnion₂_subset fun idx _ ↦ SetLike.coe_subset_coe.mpr (G.cutCell_le_domain Ω idx)
  have hdiff : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) =
      volume (⋃ idx ∈ G.activeCells Ω, (G.cutCell Ω idx : Set (EuclideanSpace ℝ (Fin d)))) :=
    (measure_sdiff_null (G.volume_diff_biUnion_cutCell_eq_zero Ω hΩsub)).symm.trans (by
      rw [sdiff_sdiff_eq_self hsub])
  rw [← hunion, hdiff]

/-- Interior interface `closure (G.cell idx₁) ∩ closure (G.cell idx₂) ∩ Ω` shared by two cells
inside `Ω`. -/
@[expose] def interiorFace (G : CartesianGrid d) (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (idx₁ idx₂ : G.Index) : Set (EuclideanSpace ℝ (Fin d)) :=
  closure (G.cell idx₁ : Set (EuclideanSpace ℝ (Fin d))) ∩
    closure (G.cell idx₂ : Set (EuclideanSpace ℝ (Fin d))) ∩
    (Ω : Set (EuclideanSpace ℝ (Fin d)))

/-- Definitional unfolding of `CartesianGrid.interiorFace`. -/
theorem interiorFace_def (G : CartesianGrid d) (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (idx₁ idx₂ : G.Index) :
    G.interiorFace Ω idx₁ idx₂ =
      closure (G.cell idx₁ : Set (EuclideanSpace ℝ (Fin d))) ∩
        closure (G.cell idx₂ : Set (EuclideanSpace ℝ (Fin d))) ∩
        (Ω : Set (EuclideanSpace ℝ (Fin d))) :=
  rfl

@[grind =]
theorem mem_interiorFace_iff {G : CartesianGrid d} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {idx₁ idx₂ : G.Index} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ G.interiorFace Ω idx₁ idx₂ ↔
      x ∈ closure (G.cell idx₁ : Set (EuclideanSpace ℝ (Fin d))) ∧
        x ∈ closure (G.cell idx₂ : Set (EuclideanSpace ℝ (Fin d))) ∧ x ∈ Ω := by
  simp [interiorFace_def, and_assoc]

/-- Symmetry of `CartesianGrid.interiorFace` in its two cell indices. -/
theorem interiorFace_comm (G : CartesianGrid d) (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (idx₁ idx₂ : G.Index) : G.interiorFace Ω idx₁ idx₂ = G.interiorFace Ω idx₂ idx₁ := by
  simp only [interiorFace_def, inter_comm]

/-- Distinct grid cells meet along a subset of the grid skeleton inside `Ω`. -/
theorem interiorFace_subset_skeleton (G : CartesianGrid d) (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    {idx₁ idx₂ : G.Index} (hne : idx₁ ≠ idx₂) : G.interiorFace Ω idx₁ idx₂ ⊆ G.skeleton := by
  intro x hx
  rw [mem_interiorFace_iff, closure_cell, closure_cell] at hx
  have hdiff : ∃ k : Fin d, idx₁ k ≠ idx₂ k := by
    by_contra h
    push Not at h
    exact hne (funext h)
  obtain ⟨k, hk⟩ := hdiff
  have hx₁ := hx.1 k
  have hx₂ := hx.2.1 k
  rw [mem_skeleton_iff]
  rcases lt_or_gt_of_ne hk with hlt | hgt
  · have hle : (idx₁ k).succ ≤ (idx₂ k).castSucc := by
      change (idx₁ k).val + 1 ≤ (idx₂ k).val
      exact Nat.succ_le_of_lt hlt
    have hcoord := G.coords_mono k hle
    exact ⟨k, (idx₁ k).succ, le_antisymm hx₁.2 (hcoord.trans hx₂.1)⟩
  · have hle : (idx₂ k).succ ≤ (idx₁ k).castSucc := by
      change (idx₂ k).val + 1 ≤ (idx₁ k).val
      exact Nat.succ_le_of_lt hgt
    have hcoord := G.coords_mono k hle
    exact ⟨k, (idx₂ k).succ, le_antisymm hx₂.2 (hcoord.trans hx₁.1)⟩

/-- Every interior face between distinct cells has ambient Lebesgue measure zero. -/
theorem volume_interiorFace_eq_zero (G : CartesianGrid d) (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    {idx₁ idx₂ : G.Index} (hne : idx₁ ≠ idx₂) : volume (G.interiorFace Ω idx₁ idx₂) = 0 :=
  measure_mono_null (G.interiorFace_subset_skeleton Ω hne) G.volume_skeleton_eq_zero

end CutCellMesh

section UniformGrid

/-- Explicit uniform Cartesian grid with `n` subdivisions per axis on `FiniteElement.openBox a b`.
-/
@[expose] def uniform (d n : ℕ) (hn : 0 < n) (a b : Fin d → ℝ)
    (hab : ∀ k : Fin d, a k < b k) : CartesianGrid d where
  sizes := fun _ ↦ n
  sizes_pos := fun _ ↦ hn
  coords := fun k j ↦ a k + ((j : ℕ) : ℝ) / (n : ℝ) * (b k - a k)
  strictMono := fun k j₁ j₂ hj ↦ by
    have hnr : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hbk : 0 < b k - a k := sub_pos.mpr (hab k)
    have hjr : ((j₁ : ℕ) : ℝ) < ((j₂ : ℕ) : ℝ) := Nat.cast_lt.mpr hj
    have hdiv : ((j₁ : ℕ) : ℝ) / (n : ℝ) < ((j₂ : ℕ) : ℝ) / (n : ℝ) :=
      div_lt_div_of_pos_right hjr hnr
    linarith [mul_lt_mul_of_pos_right hdiv hbk]

@[simp, grind =]
theorem uniform_sizes (d n : ℕ) (hn : 0 < n) (a b : Fin d → ℝ) (hab : ∀ k, a k < b k)
    (k : Fin d) : (uniform d n hn a b hab).sizes k = n :=
  rfl

@[grind =]
theorem uniform_coords (d n : ℕ) (hn : 0 < n) (a b : Fin d → ℝ) (hab : ∀ k, a k < b k)
    (k : Fin d) (j : Fin (n + 1)) :
    (uniform d n hn a b hab).coords k j = a k + ((j : ℕ) : ℝ) / (n : ℝ) * (b k - a k) :=
  rfl

@[simp, grind =]
theorem uniform_coords_zero (d n : ℕ) (hn : 0 < n) (a b : Fin d → ℝ) (hab : ∀ k, a k < b k)
    (k : Fin d) : (uniform d n hn a b hab).coords k 0 = a k := by
  change a k + ((0 : ℕ) : ℝ) / (n : ℝ) * (b k - a k) = a k
  simp

@[simp, grind =]
theorem uniform_coords_last (d n : ℕ) (hn : 0 < n) (a b : Fin d → ℝ) (hab : ∀ k, a k < b k)
    (k : Fin d) : (uniform d n hn a b hab).coords k (Fin.last n) = b k := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hval : ((Fin.last n : Fin (n + 1)) : ℕ) = n := Fin.val_last n
  change a k + ((Fin.last n : ℕ) : ℝ) / (n : ℝ) * (b k - a k) = b k
  rw [hval, div_self hn0]
  ring

/-- Domain of `CartesianGrid.uniform d n hn a b hab` coincides with `FiniteElement.openBox a b`. -/
theorem domain_uniform (d n : ℕ) (hn : 0 < n) (a b : Fin d → ℝ) (hab : ∀ k, a k < b k) :
    (uniform d n hn a b hab).domain = FiniteElement.openBox a b := by
  ext x
  simp only [SetLike.mem_coe, mem_domain_iff, FiniteElement.mem_openBox_iff]
  refine forall_congr' fun k ↦ ?_
  have h0 : (uniform d n hn a b hab).coords k 0 = a k := uniform_coords_zero d n hn a b hab k
  have h1 : (uniform d n hn a b hab).coords k (Fin.last ((uniform d n hn a b hab).sizes k)) =
      b k := uniform_coords_last d n hn a b hab k
  rw [h0, h1]

/-- Every cell in `CartesianGrid.uniform` has identical side lengths `(b k - a k) / n`. -/
theorem side_uniform (d n : ℕ) (hn : 0 < n) (a b : Fin d → ℝ) (hab : ∀ k, a k < b k)
    (idx : (uniform d n hn a b hab).Index) (k : Fin d) :
    (uniform d n hn a b hab).coords k (idx k).succ -
      (uniform d n hn a b hab).coords k (idx k).castSucc = (b k - a k) / (n : ℝ) := by
  change (a k + (((idx k).succ : ℕ) : ℝ) / (n : ℝ) * (b k - a k)) -
      (a k + (((idx k).castSucc : ℕ) : ℝ) / (n : ℝ) * (b k - a k)) = (b k - a k) / (n : ℝ)
  simp only [Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
  ring

/-- Cell mesh size of every cell in `CartesianGrid.uniform` equals `boxMeshSize a b / n`. -/
theorem cellMeshSize_uniform (d n : ℕ) (hn : 0 < n) (a b : Fin d → ℝ) (hab : ∀ k, a k < b k)
    (idx : (uniform d n hn a b hab).Index) :
    (uniform d n hn a b hab).cellMeshSize idx = FiniteElement.boxMeshSize a b / (n : ℝ) := by
  rw [cellMeshSize_def, FiniteElement.boxMeshSize_def, FiniteElement.boxMeshSize_def]
  split_ifs with h
  · have hnr : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have hside : ∀ k : Fin d,
        (uniform d n hn a b hab).coords k (idx k).succ -
          (uniform d n hn a b hab).coords k (idx k).castSucc = (b k - a k) / (n : ℝ) :=
      side_uniform d n hn a b hab idx
    refine le_antisymm ?_ ?_
    · refine Finset.sup'_le _ _ fun k hk ↦ ?_
      rw [hside k]
      exact div_le_div_of_nonneg_right (Finset.le_sup' (fun j ↦ b j - a j) hk) hnr
    · rw [div_le_iff₀ (Nat.cast_pos.mpr hn)]
      refine Finset.sup'_le _ _ fun k hk ↦ ?_
      rw [← div_le_iff₀ (Nat.cast_pos.mpr hn), ← hside k]
      exact Finset.le_sup' (fun j ↦
        (uniform d n hn a b hab).coords j (idx j).succ -
          (uniform d n hn a b hab).coords j (idx j).castSucc) hk
  · simp

/-- Global mesh size of `CartesianGrid.uniform` equals `boxMeshSize a b / n`. -/
theorem meshSize_uniform (d n : ℕ) (hn : 0 < n) (a b : Fin d → ℝ) (hab : ∀ k, a k < b k) :
    (uniform d n hn a b hab).meshSize = FiniteElement.boxMeshSize a b / (n : ℝ) := by
  rw [meshSize_def]
  refine le_antisymm ?_ ?_
  · exact Finset.sup'_le _ _ fun idx _ ↦ (cellMeshSize_uniform d n hn a b hab idx).le
  · let idx0 : (uniform d n hn a b hab).Index := Classical.arbitrary _
    exact (cellMeshSize_uniform d n hn a b hab idx0).ge.trans
      (Finset.le_sup' _ (Finset.mem_univ idx0))

/-- Total number of cells in `CartesianGrid.uniform d n hn a b hab` is `n ^ d`. -/
theorem card_index_uniform (d n : ℕ) (hn : 0 < n) (a b : Fin d → ℝ) (hab : ∀ k, a k < b k) :
    Fintype.card (uniform d n hn a b hab).Index = n ^ d := by
  rw [card_index]
  simp [uniform_sizes]

end UniformGrid

section DimensionTwo

/-- Construct a 2D Cartesian grid from strictly increasing `x`- and `y`-axis breakpoint vectors.
-/
@[expose] def ofAxes (nx ny : ℕ) (hnx : 0 < nx) (hny : 0 < ny)
    (xs : Fin (nx + 1) → ℝ) (ys : Fin (ny + 1) → ℝ)
    (hxs : StrictMono xs) (hys : StrictMono ys) : CartesianGrid 2 where
  sizes := ![nx, ny]
  sizes_pos := fun k ↦ by fin_cases k <;> assumption
  coords := fun k ↦ match k with
    | ⟨0, _⟩ => xs
    | ⟨1, _⟩ => ys
  strictMono := fun k ↦ by
    fin_cases k
    · exact hxs
    · exact hys

/-- Uniform `nx × ny` rectangular grid on the open rectangle `(x₀, x₁) × (y₀, y₁)`. -/
@[expose] def rect (nx ny : ℕ) (hnx : 0 < nx) (hny : 0 < ny) (x₀ x₁ y₀ y₁ : ℝ)
    (hx : x₀ < x₁) (hy : y₀ < y₁) : CartesianGrid 2 :=
  ofAxes nx ny hnx hny
    (fun j ↦ x₀ + ((j : ℕ) : ℝ) / (nx : ℝ) * (x₁ - x₀))
    (fun j ↦ y₀ + ((j : ℕ) : ℝ) / (ny : ℝ) * (y₁ - y₀))
    (fun j₁ j₂ hj ↦ by
      have hdiv : ((j₁ : ℕ) : ℝ) / (nx : ℝ) < ((j₂ : ℕ) : ℝ) / (nx : ℝ) :=
        div_lt_div_of_pos_right (Nat.cast_lt.mpr hj) (Nat.cast_pos.mpr hnx)
      linarith [mul_lt_mul_of_pos_right hdiv (sub_pos.mpr hx)])
    (fun j₁ j₂ hj ↦ by
      have hdiv : ((j₁ : ℕ) : ℝ) / (ny : ℝ) < ((j₂ : ℕ) : ℝ) / (ny : ℝ) :=
        div_lt_div_of_pos_right (Nat.cast_lt.mpr hj) (Nat.cast_pos.mpr hny)
      linarith [mul_lt_mul_of_pos_right hdiv (sub_pos.mpr hy)])

/-- Domain of `CartesianGrid.rect` equals the open rectangle `(x₀, x₁) × (y₀, y₁)`. -/
theorem domain_rect (nx ny : ℕ) (hnx : 0 < nx) (hny : 0 < ny) (x₀ x₁ y₀ y₁ : ℝ)
    (hx : x₀ < x₁) (hy : y₀ < y₁) :
    (rect nx ny hnx hny x₀ x₁ y₀ y₁ hx hy).domain = FiniteElement.openBox ![x₀, y₀] ![x₁, y₁] := by
  ext x
  simp only [SetLike.mem_coe, mem_domain_iff, FiniteElement.mem_openBox_iff, Fin.forall_fin_two]
  have hnx0 : (nx : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hnx.ne'
  have hny0 : (ny : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hny.ne'
  simp [rect, ofAxes, Fin.val_last, div_self hnx0, div_self hny0]

/-- Canonical equivalence between pairs `(i, j) : Fin (G.sizes 0) × Fin (G.sizes 1)` and cell
indices `G.Index` in dimension `2`. -/
@[expose] def index2DEquiv (G : CartesianGrid 2) :
    Fin (G.sizes 0) × Fin (G.sizes 1) ≃ G.Index where
  toFun p k := match k with
    | ⟨0, _⟩ => p.1
    | ⟨1, _⟩ => p.2
  invFun idx := (idx 0, idx 1)
  left_inv p := by ext <;> rfl
  right_inv idx := by
    ext k
    fin_cases k <;> rfl

@[simp, grind =]
theorem index2DEquiv_apply_zero (G : CartesianGrid 2) (i : Fin (G.sizes 0))
    (j : Fin (G.sizes 1)) : G.index2DEquiv (i, j) 0 = i :=
  rfl

@[simp, grind =]
theorem index2DEquiv_apply_one (G : CartesianGrid 2) (i : Fin (G.sizes 0))
    (j : Fin (G.sizes 1)) : G.index2DEquiv (i, j) 1 = j :=
  rfl

@[simp, grind =]
theorem index2DEquiv_symm_apply (G : CartesianGrid 2) (idx : G.Index) :
    G.index2DEquiv.symm idx = (idx 0, idx 1) :=
  rfl

/-- Area formula for a 2D Cartesian cell `G.cell idx`. -/
theorem volume_cell_two_dim (G : CartesianGrid 2) (idx : G.Index) :
    volume (G.cell idx : Set (EuclideanSpace ℝ (Fin 2))) =
      ENNReal.ofReal ((G.coords 0 (idx 0).succ - G.coords 0 (idx 0).castSucc) *
        (G.coords 1 (idx 1).succ - G.coords 1 (idx 1).castSucc)) := by
  rw [volume_cell, Fin.prod_univ_two, ENNReal.ofReal_mul (sub_nonneg.mpr
    (G.coords_castSucc_lt_succ 0 (idx 0)).le)]

/-- Cell mesh size formula for a 2D Cartesian cell `G.cell idx`. -/
theorem cellMeshSize_two_dim (G : CartesianGrid 2) (idx : G.Index) :
    G.cellMeshSize idx =
      max (G.coords 0 (idx 0).succ - G.coords 0 (idx 0).castSucc)
        (G.coords 1 (idx 1).succ - G.coords 1 (idx 1).castSucc) := by
  rw [cellMeshSize_def, FiniteElement.boxMeshSize_def]
  split_ifs with hne
  · refine le_antisymm ?_ ?_
    · refine Finset.sup'_le _ _ fun k _ ↦ ?_
      fin_cases k
      · exact le_max_left _ _
      · exact le_max_right _ _
    · exact max_le
        (Finset.le_sup' (fun k : Fin 2 ↦
          G.coords k (idx k).succ - G.coords k (idx k).castSucc) (Finset.mem_univ 0))
        (Finset.le_sup' (fun k : Fin 2 ↦
          G.coords k (idx k).succ - G.coords k (idx k).castSucc) (Finset.mem_univ 1))
  · exact absurd Finset.univ_nonempty hne

end DimensionTwo

end CartesianGrid

section Witnesses

/-- Concrete `2 × 2` uniform Cartesian grid on the unit square `(0, 1)²`. -/
@[expose] def uniformUnitSquare2x2 : CartesianGrid 2 :=
  CartesianGrid.uniform 2 2 (by omega) (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ by norm_num)

/-- Concrete tilted triangular cut domain `{(x₀, x₁) ∈ (0, 1)² | x₀ + x₁ < 1}` inside the
unit square `(0, 1)²`. -/
@[expose] def cutTriangleΩ : Opens (EuclideanSpace ℝ (Fin 2)) where
  carrier := {x | x ∈ FiniteElement.openBox (fun _ : Fin 2 ↦ (0 : ℝ)) (fun _ ↦ 1) ∧
    x 0 + x 1 < 1}
  is_open' := by
    have hEq : {x : EuclideanSpace ℝ (Fin 2) |
        x ∈ FiniteElement.openBox (fun _ : Fin 2 ↦ (0 : ℝ)) (fun _ ↦ 1) ∧ x 0 + x 1 < 1} =
        (FiniteElement.openBox (fun _ : Fin 2 ↦ (0 : ℝ)) (fun _ ↦ 1) : Set _) ∩
          (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 + x 1) ⁻¹' Iio 1 := by
      ext x; simp [Set.mem_Iio]
    rw [hEq]
    exact (FiniteElement.openBox _ _).isOpen.inter
      (isOpen_Iio.preimage ((EuclideanSpace.proj 0).continuous.add
        (EuclideanSpace.proj 1).continuous))

/-- Definitional unfolding of `cutTriangleΩ`. -/
theorem cutTriangleΩ_def :
    (cutTriangleΩ : Set (EuclideanSpace ℝ (Fin 2))) =
      {x | x ∈ FiniteElement.openBox (fun _ : Fin 2 ↦ (0 : ℝ)) (fun _ ↦ 1) ∧ x 0 + x 1 < 1} :=
  rfl

@[grind =]
theorem mem_cutTriangleΩ_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ cutTriangleΩ ↔ (0 < x 0 ∧ x 0 < 1) ∧ (0 < x 1 ∧ x 1 < 1) ∧ x 0 + x 1 < 1 := by
  change (x ∈ FiniteElement.openBox (fun _ : Fin 2 ↦ (0 : ℝ)) (fun _ ↦ 1) ∧ x 0 + x 1 < 1) ↔ _
  rw [FiniteElement.mem_openBox_iff, Fin.forall_fin_two, and_assoc]

/-- `cutTriangleΩ` is contained in the domain of `uniformUnitSquare2x2`. -/
theorem cutTriangleΩ_subset_domain :
    (cutTriangleΩ : Set (EuclideanSpace ℝ (Fin 2))) ⊆
      (uniformUnitSquare2x2.domain : Set (EuclideanSpace ℝ (Fin 2))) := by
  intro x hx
  rw [uniformUnitSquare2x2, CartesianGrid.domain_uniform]
  exact (FiniteElement.mem_openBox_iff.mpr fun k ↦ by
    rw [SetLike.mem_coe, mem_cutTriangleΩ_iff] at hx
    fin_cases k
    · exact hx.1
    · exact hx.2.1)

/-- `cutTriangleΩ` is nonempty, containing `(1 / 4, 1 / 4)`. -/
theorem nonempty_cutTriangleΩ : (cutTriangleΩ : Set (EuclideanSpace ℝ (Fin 2))).Nonempty := by
  refine ⟨WithLp.toLp 2 ![1 / 4, 1 / 4], ?_⟩
  rw [SetLike.mem_coe, mem_cutTriangleΩ_iff]
  norm_num

/-- `cutTriangleΩ` is convex. -/
theorem convex_cutTriangleΩ : Convex ℝ (cutTriangleΩ : Set (EuclideanSpace ℝ (Fin 2))) := by
  intro x hx y hy a b ha hb hab
  rw [SetLike.mem_coe, mem_cutTriangleΩ_iff] at hx hy ⊢
  have hxBox : x ∈ (FiniteElement.openBox (fun _ : Fin 2 ↦ (0 : ℝ)) (fun _ ↦ 1) : Set _) :=
    FiniteElement.mem_openBox_iff.mpr fun k ↦ by fin_cases k <;> [exact hx.1; exact hx.2.1]
  have hyBox : y ∈ (FiniteElement.openBox (fun _ : Fin 2 ↦ (0 : ℝ)) (fun _ ↦ 1) : Set _) :=
    FiniteElement.mem_openBox_iff.mpr fun k ↦ by fin_cases k <;> [exact hy.1; exact hy.2.1]
  have hbox := FiniteElement.convex_openBox (fun _ : Fin 2 ↦ (0 : ℝ)) (fun _ ↦ 1)
    hxBox hyBox ha hb hab
  rw [SetLike.mem_coe, FiniteElement.mem_openBox_iff, Fin.forall_fin_two] at hbox
  refine ⟨hbox.1, hbox.2, ?_⟩
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have h1 : a * (x 0 + x 1) + b * (y 0 + y 1) =
      (a * x 0 + b * y 0) + (a * x 1 + b * y 1) := by ring
  rw [← h1]
  rcases ha.eq_or_lt with rfl | ha'
  · simp only [zero_add] at hab; subst hab; simpa using hy.2.2
  · nlinarith [hx.2.2, hy.2.2]

/-- Mesh size of `uniformUnitSquare2x2` equals `1 / 2`. -/
theorem meshSize_uniformUnitSquare2x2 : uniformUnitSquare2x2.meshSize = 1 / 2 := by
  rw [uniformUnitSquare2x2, CartesianGrid.meshSize_uniform]
  change FiniteElement.boxMeshSize (0 : Fin 2 → ℝ) (1 : Fin 2 → ℝ) / (2 : ℝ) = 1 / 2
  rw [FiniteElement.boxMeshSize_zero_one (by omega)]

private lemma mem_cell_uniformUnitSquare2x2 (i j : ℕ)
    (hi : i < uniformUnitSquare2x2.sizes 0) (hj : j < uniformUnitSquare2x2.sizes 1)
    (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ uniformUnitSquare2x2.cell
        (uniformUnitSquare2x2.index2DEquiv (⟨i, hi⟩, ⟨j, hj⟩)) ↔
      ((i : ℝ) / 2 < x 0 ∧ x 0 < ((i : ℝ) + 1) / 2) ∧
        ((j : ℝ) / 2 < x 1 ∧ x 1 < ((j : ℝ) + 1) / 2) := by
  rw [CartesianGrid.mem_cell_iff, Fin.forall_fin_two,
    CartesianGrid.index2DEquiv_apply_zero, CartesianGrid.index2DEquiv_apply_one]
  change ((0 + ((i : ℕ) : ℝ) / (2 : ℝ) * (1 - 0) < x 0 ∧
      x 0 < 0 + (((i + 1 : ℕ) : ℝ) / (2 : ℝ) * (1 - 0))) ∧
      (0 + ((j : ℕ) : ℝ) / (2 : ℝ) * (1 - 0) < x 1 ∧
      x 1 < 0 + (((j + 1 : ℕ) : ℝ) / (2 : ℝ) * (1 - 0)))) ↔ _
  simp only [Nat.cast_add, Nat.cast_one, sub_zero, mul_one, zero_add]

private lemma mem_closure_cell_uniformUnitSquare2x2 (i j : ℕ)
    (hi : i < uniformUnitSquare2x2.sizes 0) (hj : j < uniformUnitSquare2x2.sizes 1)
    (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ closure (uniformUnitSquare2x2.cell
        (uniformUnitSquare2x2.index2DEquiv (⟨i, hi⟩, ⟨j, hj⟩)) :
        Set (EuclideanSpace ℝ (Fin 2))) ↔
      ((i : ℝ) / 2 ≤ x 0 ∧ x 0 ≤ ((i : ℝ) + 1) / 2) ∧
        ((j : ℝ) / 2 ≤ x 1 ∧ x 1 ≤ ((j : ℝ) + 1) / 2) := by
  rw [CartesianGrid.closure_cell, mem_ofPred_eq, Fin.forall_fin_two,
    CartesianGrid.index2DEquiv_apply_zero, CartesianGrid.index2DEquiv_apply_one]
  change ((0 + ((i : ℕ) : ℝ) / (2 : ℝ) * (1 - 0) ≤ x 0 ∧
      x 0 ≤ 0 + (((i + 1 : ℕ) : ℝ) / (2 : ℝ) * (1 - 0))) ∧
      (0 + ((j : ℕ) : ℝ) / (2 : ℝ) * (1 - 0) ≤ x 1 ∧
      x 1 ≤ 0 + (((j + 1 : ℕ) : ℝ) / (2 : ℝ) * (1 - 0)))) ↔ _
  simp only [Nat.cast_add, Nat.cast_one, sub_zero, mul_one, zero_add]

private lemma cutTriangleΩ_cell_10_vol_lt
    (i10 : uniformUnitSquare2x2.Index)
    (hcell_10 : ∀ x : EuclideanSpace ℝ (Fin 2),
      x ∈ uniformUnitSquare2x2.cell i10 ↔
        (1 / 2 < x 0 ∧ x 0 < 1) ∧ (0 < x 1 ∧ x 1 < 1 / 2)) :
    volume (uniformUnitSquare2x2.cutCell cutTriangleΩ i10 : Set (EuclideanSpace ℝ (Fin 2))) <
      volume (uniformUnitSquare2x2.cell i10 : Set (EuclideanSpace ℝ (Fin 2))) := by
  let B : Opens (EuclideanSpace ℝ (Fin 2)) :=
    FiniteElement.openBox ![3 / 4, 3 / 8] ![7 / 8, 7 / 16]
  have hBsub : (B : Set (EuclideanSpace ℝ (Fin 2))) ⊆
      (uniformUnitSquare2x2.cell i10 : Set _) := by
    intro x hx
    rw [SetLike.mem_coe, FiniteElement.mem_openBox_iff, Fin.forall_fin_two] at hx
    rw [SetLike.mem_coe, hcell_10]
    norm_num at hx
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hBdisj : Disjoint (B : Set (EuclideanSpace ℝ (Fin 2)))
      (uniformUnitSquare2x2.cutCell cutTriangleΩ i10 : Set (EuclideanSpace ℝ (Fin 2))) := by
    rw [Set.disjoint_left]
    intro x hxB hxcut
    rw [SetLike.mem_coe, FiniteElement.mem_openBox_iff, Fin.forall_fin_two] at hxB
    rw [SetLike.mem_coe, CartesianGrid.mem_cutCell_iff, mem_cutTriangleΩ_iff] at hxcut
    norm_num at hxB
    linarith [hxB.1.1, hxB.2.1, hxcut.2.2.2]
  have hBpos : 0 < volume (B : Set (EuclideanSpace ℝ (Fin 2))) :=
    FiniteElement.volume_openBox_pos fun k ↦ by fin_cases k <;> norm_num
  have hadd : volume (B : Set (EuclideanSpace ℝ (Fin 2))) +
      volume (uniformUnitSquare2x2.cutCell cutTriangleΩ i10 : Set (EuclideanSpace ℝ (Fin 2))) ≤
      volume (uniformUnitSquare2x2.cell i10 : Set (EuclideanSpace ℝ (Fin 2))) := by
    rw [← measure_union hBdisj
      (uniformUnitSquare2x2.cutCell cutTriangleΩ i10).isOpen.measurableSet]
    exact measure_mono
      (union_subset hBsub (SetLike.coe_subset_coe.mpr (uniformUnitSquare2x2.cutCell_le_cell _ _)))
  have hfin :
      volume (uniformUnitSquare2x2.cutCell cutTriangleΩ i10 : Set (EuclideanSpace ℝ (Fin 2))) ≠
        ⊤ :=
    ne_top_of_le_ne_top (uniformUnitSquare2x2.volume_cell_ne_top i10)
      (measure_mono (SetLike.coe_subset_coe.mpr (uniformUnitSquare2x2.cutCell_le_cell _ _)))
  have hlt :
      volume (uniformUnitSquare2x2.cutCell cutTriangleΩ i10 : Set (EuclideanSpace ℝ (Fin 2))) <
        volume (B : Set (EuclideanSpace ℝ (Fin 2))) +
          volume (uniformUnitSquare2x2.cutCell cutTriangleΩ i10 :
            Set (EuclideanSpace ℝ (Fin 2))) := by
    simpa using (add_lt_add_iff_left_of_ne_top hfin (b := 0)).mpr hBpos
  exact lt_of_lt_of_le hlt hadd

/-- Non-vacuity witness on `uniformUnitSquare2x2` and `cutTriangleΩ`:
cell `(0, 0)` is an uncut active cell (`cutCell = cell`), cells `(1, 0)` and `(0, 1)` are
genuine strictly cut active cells (`cutCell < cell` and `volume cutCell < volume cell`),
cell `(1, 1)` is inactive (`cutCell = ⊥`), and `(uniformUnitSquare2x2.activeCells cutTriangleΩ).card
= 3`. -/
private theorem cutTriangleΩ_active_witness :
    let G := uniformUnitSquare2x2
    let i00 : G.Index := G.index2DEquiv (⟨0, G.sizes_pos 0⟩, ⟨0, G.sizes_pos 1⟩)
    let i10 : G.Index := G.index2DEquiv (⟨1, by change 1 < 2; omega⟩, ⟨0, G.sizes_pos 1⟩)
    let i01 : G.Index := G.index2DEquiv (⟨0, G.sizes_pos 0⟩, ⟨1, by change 1 < 2; omega⟩)
    let i11 : G.Index :=
      G.index2DEquiv (⟨1, by change 1 < 2; omega⟩, ⟨1, by change 1 < 2; omega⟩)
    i00 ∈ G.activeCells cutTriangleΩ ∧
      G.cutCell cutTriangleΩ i00 = G.cell i00 ∧
      i10 ∈ G.activeCells cutTriangleΩ ∧
      G.cutCell cutTriangleΩ i10 < G.cell i10 ∧
      volume (G.cutCell cutTriangleΩ i10 : Set (EuclideanSpace ℝ (Fin 2))) <
        volume (G.cell i10 : Set (EuclideanSpace ℝ (Fin 2))) ∧
      i01 ∈ G.activeCells cutTriangleΩ ∧
      G.cutCell cutTriangleΩ i01 < G.cell i01 ∧
      i11 ∉ G.activeCells cutTriangleΩ ∧
      G.cutCell cutTriangleΩ i11 = ⊥ ∧
      (G.activeCells cutTriangleΩ).card = 3 := by
  intro G i00 i10 i01 i11
  have hcell_00 : ∀ x : EuclideanSpace ℝ (Fin 2),
      x ∈ G.cell i00 ↔ (0 < x 0 ∧ x 0 < 1 / 2) ∧ (0 < x 1 ∧ x 1 < 1 / 2) := by
    intro x; dsimp only [i00, G]; rw [mem_cell_uniformUnitSquare2x2]; norm_num
  have hcell_10 : ∀ x : EuclideanSpace ℝ (Fin 2),
      x ∈ G.cell i10 ↔ (1 / 2 < x 0 ∧ x 0 < 1) ∧ (0 < x 1 ∧ x 1 < 1 / 2) := by
    intro x; dsimp only [i10, G]; rw [mem_cell_uniformUnitSquare2x2]; norm_num
  have hcell_01 : ∀ x : EuclideanSpace ℝ (Fin 2),
      x ∈ G.cell i01 ↔ (0 < x 0 ∧ x 0 < 1 / 2) ∧ (1 / 2 < x 1 ∧ x 1 < 1) := by
    intro x; dsimp only [i01, G]; rw [mem_cell_uniformUnitSquare2x2]; norm_num
  have hcell_11 : ∀ x : EuclideanSpace ℝ (Fin 2),
      x ∈ G.cell i11 ↔ (1 / 2 < x 0 ∧ x 0 < 1) ∧ (1 / 2 < x 1 ∧ x 1 < 1) := by
    intro x; dsimp only [i11, G]; rw [mem_cell_uniformUnitSquare2x2]; norm_num
  have h00_eq : G.cutCell cutTriangleΩ i00 = G.cell i00 := by
    ext x
    simp only [SetLike.mem_coe, CartesianGrid.mem_cutCell_iff, hcell_00, mem_cutTriangleΩ_iff]
    constructor
    · exact fun h ↦ h.1
    · intro hx; exact ⟨hx, ⟨⟨hx.1.1, by linarith⟩, ⟨hx.2.1, by linarith⟩, by linarith⟩⟩
  have h00_act : i00 ∈ G.activeCells cutTriangleΩ := by
    rw [CartesianGrid.mem_activeCells_iff, h00_eq]
    exact G.nonempty_cell i00
  have h10_act : i10 ∈ G.activeCells cutTriangleΩ := by
    rw [CartesianGrid.mem_activeCells_iff]
    refine ⟨WithLp.toLp 2 ![3 / 4, 1 / 8], ?_⟩
    rw [SetLike.mem_coe, CartesianGrid.mem_cutCell_iff, hcell_10, mem_cutTriangleΩ_iff]
    norm_num
  have h10_lt : G.cutCell cutTriangleΩ i10 < G.cell i10 := by
    refine lt_of_le_not_ge (G.cutCell_le_cell cutTriangleΩ i10) fun hge ↦ ?_
    have hp : WithLp.toLp 2 ![3 / 4, 3 / 8] ∈ G.cell i10 := by rw [hcell_10]; norm_num
    have hcut := hge hp
    rw [CartesianGrid.mem_cutCell_iff, mem_cutTriangleΩ_iff] at hcut
    norm_num at hcut
  have h10_vol : volume (G.cutCell cutTriangleΩ i10 : Set (EuclideanSpace ℝ (Fin 2))) <
      volume (G.cell i10 : Set (EuclideanSpace ℝ (Fin 2))) :=
    cutTriangleΩ_cell_10_vol_lt i10 hcell_10
  have h01_act : i01 ∈ G.activeCells cutTriangleΩ := by
    rw [CartesianGrid.mem_activeCells_iff]
    refine ⟨WithLp.toLp 2 ![1 / 8, 3 / 4], ?_⟩
    rw [SetLike.mem_coe, CartesianGrid.mem_cutCell_iff, hcell_01, mem_cutTriangleΩ_iff]
    norm_num
  have h01_lt : G.cutCell cutTriangleΩ i01 < G.cell i01 := by
    refine lt_of_le_not_ge (G.cutCell_le_cell cutTriangleΩ i01) fun hge ↦ ?_
    have hp : WithLp.toLp 2 ![3 / 8, 3 / 4] ∈ G.cell i01 := by
      rw [hcell_01]; norm_num
    have hcut := hge hp
    rw [CartesianGrid.mem_cutCell_iff, mem_cutTriangleΩ_iff] at hcut
    norm_num at hcut
  have h11_bot : G.cutCell cutTriangleΩ i11 = ⊥ := by
    ext x
    simp only [SetLike.mem_coe, CartesianGrid.mem_cutCell_iff, hcell_11, mem_cutTriangleΩ_iff,
      Opens.coe_bot, mem_empty_iff_false, iff_false, not_and]
    intro hx _ _ hxy
    linarith [hx.1.1, hx.2.1]
  have h11_nact : i11 ∉ G.activeCells cutTriangleΩ := by
    rw [CartesianGrid.mem_activeCells_iff, h11_bot]
    simp
  have hact_eq : G.activeCells cutTriangleΩ = ({i00, i10, i01} : Finset G.Index) := by
    ext idx
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hidx
      by_contra hnot
      have h0 : (idx 0).val = 0 ∨ (idx 0).val = 1 := by
        have hlt : (idx 0).val < 2 := (idx 0).isLt
        omega
      have h1 : (idx 1).val = 0 ∨ (idx 1).val = 1 := by
        have hlt : (idx 1).val < 2 := (idx 1).isLt
        omega
      have hidxeq : idx = i11 := by
        rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1
        · exfalso; apply hnot; left
          ext k; fin_cases k <;> [simpa [i00] using h0; simpa [i00] using h1]
        · exfalso; apply hnot; right; right
          ext k; fin_cases k <;> [simpa [i01] using h0; simpa [i01] using h1]
        · exfalso; apply hnot; right; left
          ext k; fin_cases k <;> [simpa [i10] using h0; simpa [i10] using h1]
        · ext k; fin_cases k <;> [simpa [i11] using h0; simpa [i11] using h1]
      subst hidxeq
      exact h11_nact hidx
    · rintro (rfl | rfl | rfl)
      · exact h00_act
      · exact h10_act
      · exact h01_act
  have h00_10 : i00 ≠ i10 := fun h ↦ by
    have h0 : (i00 0).val = (i10 0).val := congrArg (fun f : G.Index ↦ (f 0).val) h
    simp [i00, i10] at h0
  have h00_01 : i00 ≠ i01 := fun h ↦ by
    have h1 : (i00 1).val = (i01 1).val := congrArg (fun f : G.Index ↦ (f 1).val) h
    simp [i00, i01] at h1
  have h10_01 : i10 ≠ i01 := fun h ↦ by
    have h0 : (i10 0).val = (i01 0).val := congrArg (fun f : G.Index ↦ (f 0).val) h
    simp [i10, i01] at h0
  have hcard : (G.activeCells cutTriangleΩ).card = 3 := by
    rw [hact_eq, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_singleton]
    · simp [h10_01]
    · simp [h00_10, h00_01]
  exact ⟨h00_act, h00_eq, h10_act, h10_lt, h10_vol, h01_act, h01_lt, h11_nact, h11_bot, hcard⟩

/-- Non-vacuity witness for `CartesianGrid.interiorFace`: the shared vertical edge `{1 / 2} × (0,
1 / 2)` between cells `(0, 0)` and `(1, 0)` inside `cutTriangleΩ` is nonempty yet has zero ambient
Lebesgue measure. -/
private theorem cutTriangleΩ_interiorFace_witness :
    let G := uniformUnitSquare2x2
    let i00 : G.Index := G.index2DEquiv (⟨0, G.sizes_pos 0⟩, ⟨0, G.sizes_pos 1⟩)
    let i10 : G.Index := G.index2DEquiv (⟨1, by change 1 < 2; omega⟩, ⟨0, G.sizes_pos 1⟩)
    (G.interiorFace cutTriangleΩ i00 i10).Nonempty ∧
      volume (G.interiorFace cutTriangleΩ i00 i10) = 0 := by
  intro G i00 i10
  have hne : (G.interiorFace cutTriangleΩ i00 i10).Nonempty := by
    refine ⟨WithLp.toLp 2 ![1 / 2, 1 / 4], ?_⟩
    rw [CartesianGrid.mem_interiorFace_iff]
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [i00, G]
      rw [mem_closure_cell_uniformUnitSquare2x2]
      norm_num
    · dsimp only [i10, G]
      rw [mem_closure_cell_uniformUnitSquare2x2]
      norm_num
    · rw [mem_cutTriangleΩ_iff]
      norm_num
  have hneq : i00 ≠ i10 := fun h ↦ by
    have h0 : (i00 0).val = (i10 0).val := congrArg (fun f : G.Index ↦ (f 0).val) h
    simp [i00, i10] at h0
  exact ⟨hne, G.volume_interiorFace_eq_zero cutTriangleΩ hneq⟩

end Witnesses

end PaperLib.NumericalAnalysis.CutCellDG

end
