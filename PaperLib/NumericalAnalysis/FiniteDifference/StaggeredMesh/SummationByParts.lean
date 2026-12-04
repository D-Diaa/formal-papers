/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumericalAnalysis.FiniteDifference.StaggeredMesh.Basic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Primal–Dual Finite Grids, Regularity, and Discrete Summation by Parts

This module develops primal–dual staggered grid geometry and discrete summation-by-parts (SBP)
identities in space and time, proved unconditionally under standard Lean axioms:

1. **Primal–dual mesh geometry and regularity** (`gridDualStar`, `gridDualPrime`,
   `gridClosure`, `gridInteriorDual`, `gridBoundary`, `IsRegularGrid`, `staggeredNormal`,
   `staggeredTrace`): characterization of regular grids $\widetilde{\overline{W}} = W$, boundary
   normals, and traces.
2. **Spatial SBP with explicit boundary defects and gap counterexamples**:
   `sum_mul_staggeredAvg_defect`, `sum_mul_staggeredDiff_defect`, regular spatial SBP theorems
   `sum_mul_staggeredAvg` and `sum_mul_staggeredDiff`, specialization to uniform interval grids
   `uniformStaggeredPrimal` / `uniformStaggeredDual`, and sharp counterexamples
   `not_isRegularGrid_gapTwo`, `sum_mul_staggeredAvg_gapTwo_ne`, `sum_mul_staggeredDiff_gapTwo_ne`.
3. **Uniform-grid discrete time SBP**: all five staggered time summation-by-parts identities across
   primal nodes $\tau_n$ and dual midpoints $\tau_{k+1/2}$.

## Main definitions

* `NumericalAnalysis.gridDualStar`, `NumericalAnalysis.gridDualPrime`: dual star mesh
  $W^* = s_-(W) \cup s_+(W)$ and dual prime mesh $W' = s_-(W) \cap s_+(W)$.
* `NumericalAnalysis.gridClosure`, `NumericalAnalysis.gridInteriorDual`,
  `NumericalAnalysis.gridBoundary`: primal closure $\overline{W} = (W^*)^*$, dual interior
  $\widetilde{W} = (W')'$, and mesh boundary $\partial W = \overline{W} \setminus W$.
* `NumericalAnalysis.IsRegularGrid`: regularity predicate $\widetilde{\overline{W}} = W$.
* `NumericalAnalysis.staggeredNormal`, `NumericalAnalysis.staggeredTrace`: outward unit normal and
  boundary trace relative to $W^*$.

## Main results

* `NumericalAnalysis.sum_mul_staggeredAvg_defect`, `NumericalAnalysis.sum_mul_staggeredAvg`,
  `NumericalAnalysis.sum_mul_staggeredDiff_defect`, `NumericalAnalysis.sum_mul_staggeredDiff`:
  defect-explicit and regular-mesh spatial SBP identities for `staggeredAvg` and `staggeredDiff`.
* `NumericalAnalysis.gridInteriorDual_uniformStaggeredPrimal`,
  `NumericalAnalysis.gridDualStar_uniformStaggeredPrimal`,
  `NumericalAnalysis.gridClosure_uniformStaggeredPrimal`,
  `NumericalAnalysis.gridBoundary_uniformStaggeredPrimal`,
  `NumericalAnalysis.isRegularGrid_uniformStaggeredPrimal`,
  `NumericalAnalysis.staggeredNormal_uniformStaggeredPrimal_left`,
  `NumericalAnalysis.staggeredNormal_uniformStaggeredPrimal_right`,
  `NumericalAnalysis.staggeredTrace_uniformStaggeredPrimal_left`,
  `NumericalAnalysis.staggeredTrace_uniformStaggeredPrimal_right`: uniform interval grid
  regularity, boundary normals, and boundary traces.
* `NumericalAnalysis.not_isRegularGrid_gapTwo`, `NumericalAnalysis.sum_mul_staggeredAvg_gapTwo_ne`,
  `NumericalAnalysis.sum_mul_staggeredDiff_gapTwo_ne`: sharp gapped-mesh counterexamples showing
  regularity is necessary for unregularized spatial SBP.
* `NumericalAnalysis.sum_mul_staggeredShiftNeg_uniform`,
  `NumericalAnalysis.sum_mul_staggeredShiftPos_uniform`,
  `NumericalAnalysis.sum_mul_staggeredDiff_uniform`,
  `NumericalAnalysis.sum_staggeredShiftNeg_mul_staggeredDiff_uniform`,
  `NumericalAnalysis.sum_staggeredShiftPos_mul_staggeredDiff_dual_uniform`: uniform-grid discrete
  temporal SBP identities.

## References

* B. Gustafsson, H.-O. Kreiss, and J. Oliger, *Time-Dependent Problems and Difference Methods*
  (2013), Wiley, doi:10.1002/9781118548448.
* B. Gustafsson, *High Order Difference Methods for Time Dependent PDE* (2007), Springer,
  doi:10.1007/978-3-540-74993-6.
* B. Strand, *Summation by Parts for Finite Difference Approximations for d/dx* (1994),
  *Journal of Computational Physics*, doi:10.1006/jcph.1994.1005.
* H.-O. Kreiss and G. Scherer, *Finite Element and Finite Difference Methods for Hyperbolic
  Partial Differential Equations* (1974), in *Mathematical Aspects of Finite Elements in Partial
  Differential Equations*, Elsevier, doi:10.1016/b978-0-12-208350-1.50012-1.

## Tags

finite difference, staggered mesh, summation by parts, regular grid, boundary trace
-/

public section

open Finset

namespace NumericalAnalysis

/-! ### 1. Primal–Dual Finite Grids, Regularity, and Spatial SBP -/

section DualMeshesAndSBP

/-- Dual star mesh $W^* = s_-(W) \cup s_+(W)$ of a finite real mesh `W` at spacing `h`. -/
@[expose] noncomputable def gridDualStar (h : ℝ) (W : Finset ℝ) : Finset ℝ :=
  W.image (halfShiftNeg h) ∪ W.image (halfShiftPos h)

/-- Definitional expansion of `gridDualStar`. -/
theorem gridDualStar_def (h : ℝ) (W : Finset ℝ) :
    gridDualStar h W = W.image (halfShiftNeg h) ∪ W.image (halfShiftPos h) := rfl

/-- Membership characterization for the dual star mesh `gridDualStar`. -/
@[simp, grind =]
theorem mem_gridDualStar_iff {h : ℝ} {W : Finset ℝ} {y : ℝ} :
    y ∈ gridDualStar h W ↔ y + h / 2 ∈ W ∨ y - h / 2 ∈ W := by
  simp only [gridDualStar_def, mem_union, mem_image, halfShiftNeg_apply, halfShiftPos_apply]
  constructor
  · rintro (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
    · left; simpa [sub_add_cancel] using hx
    · right; simpa [add_sub_cancel_right] using hx
  · rintro (hy | hy)
    · exact Or.inl ⟨y + h / 2, hy, by ring⟩
    · exact Or.inr ⟨y - h / 2, hy, by ring⟩

/-- Dual prime mesh $W' = s_-(W) \cap s_+(W)$ of a finite real mesh `W` at spacing `h`. -/
@[expose] noncomputable def gridDualPrime (h : ℝ) (W : Finset ℝ) : Finset ℝ :=
  W.image (halfShiftNeg h) ∩ W.image (halfShiftPos h)

/-- Definitional expansion of `gridDualPrime`. -/
theorem gridDualPrime_def (h : ℝ) (W : Finset ℝ) :
    gridDualPrime h W = W.image (halfShiftNeg h) ∩ W.image (halfShiftPos h) := rfl

/-- Membership characterization for the dual prime mesh `gridDualPrime`. -/
@[simp, grind =]
theorem mem_gridDualPrime_iff {h : ℝ} {W : Finset ℝ} {y : ℝ} :
    y ∈ gridDualPrime h W ↔ y + h / 2 ∈ W ∧ y - h / 2 ∈ W := by
  simp only [gridDualPrime_def, mem_inter, mem_image, halfShiftNeg_apply, halfShiftPos_apply]
  constructor
  · rintro ⟨⟨x₁, hx₁, h1⟩, ⟨x₂, hx₂, h2⟩⟩
    have hx1 : y + h / 2 = x₁ := by linarith
    have hx2 : y - h / 2 = x₂ := by linarith
    exact ⟨hx1.symm ▸ hx₁, hx2.symm ▸ hx₂⟩
  · rintro ⟨h1, h2⟩
    exact ⟨⟨y + h / 2, h1, by ring⟩, ⟨y - h / 2, h2, by ring⟩⟩

/-- Primal closure $\overline{W} = (W^*)^*$ of a finite mesh `W`. -/
@[expose] noncomputable def gridClosure (h : ℝ) (W : Finset ℝ) : Finset ℝ :=
  gridDualStar h (gridDualStar h W)

/-- Definitional expansion of `gridClosure`. -/
theorem gridClosure_def (h : ℝ) (W : Finset ℝ) :
    gridClosure h W = gridDualStar h (gridDualStar h W) := rfl

/-- Membership characterization for the primal closure `gridClosure`. -/
@[simp, grind =]
theorem mem_gridClosure_iff {h : ℝ} {W : Finset ℝ} {x : ℝ} :
    x ∈ gridClosure h W ↔ x + h / 2 ∈ gridDualStar h W ∨ x - h / 2 ∈ gridDualStar h W := by
  simp [gridClosure_def]

/-- Dual interior $\widetilde{W} = (W')'$ of a finite mesh `W`. -/
@[expose] noncomputable def gridInteriorDual (h : ℝ) (W : Finset ℝ) : Finset ℝ :=
  gridDualPrime h (gridDualPrime h W)

/-- Definitional expansion of `gridInteriorDual`. -/
theorem gridInteriorDual_def (h : ℝ) (W : Finset ℝ) :
    gridInteriorDual h W = gridDualPrime h (gridDualPrime h W) := rfl

/-- Membership characterization for the dual interior `gridInteriorDual`. -/
@[simp, grind =]
theorem mem_gridInteriorDual_iff {h : ℝ} {W : Finset ℝ} {x : ℝ} :
    x ∈ gridInteriorDual h W ↔ x + h ∈ W ∧ x ∈ W ∧ x - h ∈ W := by
  simp only [gridInteriorDual_def, mem_gridDualPrime_iff]
  constructor
  · rintro ⟨⟨h1, h2⟩, ⟨_, h4⟩⟩
    refine ⟨?_, ?_, ?_⟩
    · convert h1 using 1; ring
    · convert h2 using 1; ring
    · convert h4 using 1; ring
  · rintro ⟨h1, h2, h3⟩
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · convert h1 using 1; ring
    · convert h2 using 1; ring
    · convert h2 using 1; ring
    · convert h3 using 1; ring

/-- Mesh boundary $\partial W = \overline{W} \setminus W$. -/
@[expose] noncomputable def gridBoundary (h : ℝ) (W : Finset ℝ) : Finset ℝ :=
  gridClosure h W \ W

/-- Definitional expansion of `gridBoundary`. -/
theorem gridBoundary_def (h : ℝ) (W : Finset ℝ) :
    gridBoundary h W = gridClosure h W \ W := rfl

/-- Membership characterization for the mesh boundary `gridBoundary`. -/
@[simp, grind =]
theorem mem_gridBoundary_iff {h : ℝ} {W : Finset ℝ} {x : ℝ} :
    x ∈ gridBoundary h W ↔ x ∈ gridClosure h W ∧ x ∉ W :=
  Finset.mem_sdiff

/-- Every finite mesh `W` is contained in its primal closure `gridClosure h W`. -/
theorem subset_gridClosure (h : ℝ) (W : Finset ℝ) : W ⊆ gridClosure h W := by
  intro x hx
  rw [mem_gridClosure_iff, mem_gridDualStar_iff]
  exact Or.inl (Or.inr (by simpa using hx))

/-- Every finite mesh `W` is contained in the dual interior of its primal closure. -/
theorem subset_gridInteriorDual_gridClosure (h : ℝ) (W : Finset ℝ) :
    W ⊆ gridInteriorDual h (gridClosure h W) := by
  intro x hx
  have hxPos : x + h / 2 ∈ gridDualStar h W :=
    mem_gridDualStar_iff.mpr (Or.inr (by simpa using hx))
  have hxNeg : x - h / 2 ∈ gridDualStar h W :=
    mem_gridDualStar_iff.mpr (Or.inl (by simpa using hx))
  rw [mem_gridInteriorDual_iff]
  refine ⟨mem_gridClosure_iff.mpr (Or.inr (by convert hxPos using 1; ring)),
    subset_gridClosure h W hx,
    mem_gridClosure_iff.mpr (Or.inl (by convert hxNeg using 1; ring))⟩

/-- A finite mesh `W` at spacing `h` is regular if $\widetilde{\overline{W}} = W$. -/
@[expose] def IsRegularGrid (h : ℝ) (W : Finset ℝ) : Prop :=
  gridInteriorDual h (gridClosure h W) = W

/-- Definitional expansion of `IsRegularGrid`. -/
theorem isRegularGrid_def (h : ℝ) (W : Finset ℝ) :
    IsRegularGrid h W = (gridInteriorDual h (gridClosure h W) = W) := rfl

/-- Equivalence characterization of `IsRegularGrid`. -/
theorem isRegularGrid_iff {h : ℝ} {W : Finset ℝ} :
    IsRegularGrid h W ↔ gridInteriorDual h (gridClosure h W) = W := Iff.rfl

/-- Outward unit normal at boundary points relative to the dual star mesh `W^*`: `+1` when
only `s_-(x) ∈ W^*`, `-1` when only `s_+(x) ∈ W^*`, and `0` otherwise. -/
@[expose] noncomputable def staggeredNormal (h : ℝ) (W : Finset ℝ) (x : ℝ) : ℝ :=
  if halfShiftNeg h x ∈ gridDualStar h W ∧ halfShiftPos h x ∉ gridDualStar h W then 1
  else if halfShiftNeg h x ∉ gridDualStar h W ∧ halfShiftPos h x ∈ gridDualStar h W then -1
  else 0

/-- Definitional expansion of `staggeredNormal`. -/
theorem staggeredNormal_def (h : ℝ) (W : Finset ℝ) (x : ℝ) :
    staggeredNormal h W x =
      if halfShiftNeg h x ∈ gridDualStar h W ∧ halfShiftPos h x ∉ gridDualStar h W then 1
      else if halfShiftNeg h x ∉ gridDualStar h W ∧ halfShiftPos h x ∈ gridDualStar h W then -1
      else 0 := rfl

/-- Boundary trace of a dual-mesh function `v` at boundary node `x`, evaluating `s_- v` when
$n_x(x) = 1$, `s_+ v` when $n_x(x) = -1$, and `0` when $n_x(x) = 0$. -/
@[expose] noncomputable def staggeredTrace (h : ℝ) (W : Finset ℝ) (v : ℝ → ℝ) (x : ℝ) : ℝ :=
  if staggeredNormal h W x = 1 then staggeredShiftNeg h v x
  else if staggeredNormal h W x = -1 then staggeredShiftPos h v x
  else 0

/-- Definitional expansion of `staggeredTrace`. -/
theorem staggeredTrace_def (h : ℝ) (W : Finset ℝ) (v : ℝ → ℝ) (x : ℝ) :
    staggeredTrace h W v x =
      if staggeredNormal h W x = 1 then staggeredShiftNeg h v x
      else if staggeredNormal h W x = -1 then staggeredShiftPos h v x
      else 0 := rfl

private theorem mem_gridDualStar_or_of_mem_gridBoundary {h : ℝ} {W : Finset ℝ} {x : ℝ}
    (hx : x ∈ gridBoundary h W) :
    halfShiftNeg h x ∈ gridDualStar h W ∨ halfShiftPos h x ∈ gridDualStar h W := by
  have hxcl := (mem_gridBoundary_iff.mp hx).1
  rw [mem_gridClosure_iff] at hxcl
  exact hxcl.symm

private theorem staggeredNormal_eq_zero_of_mem_both {h : ℝ} {W : Finset ℝ} {x : ℝ}
    (hn : halfShiftNeg h x ∈ gridDualStar h W) (hp : halfShiftPos h x ∈ gridDualStar h W) :
    staggeredNormal h W x = 0 := by
  rw [staggeredNormal_def, ite_eq_right (fun hboth ↦ hboth.2 hp),
    ite_eq_right (fun hboth ↦ hboth.1 hn)]

private theorem staggeredNormal_eq_one_of_mem_neg_not_pos {h : ℝ} {W : Finset ℝ} {x : ℝ}
    (hn : halfShiftNeg h x ∈ gridDualStar h W) (hp : halfShiftPos h x ∉ gridDualStar h W) :
    staggeredNormal h W x = 1 := by
  rw [staggeredNormal_def, ite_eq_left ⟨hn, hp⟩]

private theorem staggeredNormal_eq_neg_one_of_not_neg_mem_pos {h : ℝ} {W : Finset ℝ} {x : ℝ}
    (hn : halfShiftNeg h x ∉ gridDualStar h W) (hp : halfShiftPos h x ∈ gridDualStar h W) :
    staggeredNormal h W x = -1 := by
  rw [staggeredNormal_def, ite_eq_right (fun hboth ↦ hn hboth.1), ite_eq_left ⟨hn, hp⟩]

private theorem staggeredTrace_eq_zero_of_mem_both {h : ℝ} {W : Finset ℝ} {v : ℝ → ℝ} {x : ℝ}
    (hn : halfShiftNeg h x ∈ gridDualStar h W) (hp : halfShiftPos h x ∈ gridDualStar h W) :
    staggeredTrace h W v x = 0 := by
  rw [staggeredTrace_def, staggeredNormal_eq_zero_of_mem_both hn hp,
    ite_eq_right (by norm_num : (0 : ℝ) ≠ 1), ite_eq_right (by norm_num : (0 : ℝ) ≠ -1)]

private theorem staggeredTrace_eq_shiftNeg_of_mem_neg_not_pos {h : ℝ} {W : Finset ℝ} {v : ℝ → ℝ}
    {x : ℝ} (hn : halfShiftNeg h x ∈ gridDualStar h W)
    (hp : halfShiftPos h x ∉ gridDualStar h W) :
    staggeredTrace h W v x = staggeredShiftNeg h v x := by
  rw [staggeredTrace_def, staggeredNormal_eq_one_of_mem_neg_not_pos hn hp, ite_eq_left rfl]

private theorem staggeredTrace_eq_shiftPos_of_not_neg_mem_pos {h : ℝ} {W : Finset ℝ} {v : ℝ → ℝ}
    {x : ℝ} (hn : halfShiftNeg h x ∉ gridDualStar h W)
    (hp : halfShiftPos h x ∈ gridDualStar h W) :
    staggeredTrace h W v x = staggeredShiftPos h v x := by
  rw [staggeredTrace_def, staggeredNormal_eq_neg_one_of_not_neg_mem_pos hn hp,
    ite_eq_right (by norm_num : (-1 : ℝ) ≠ 1), ite_eq_left rfl]

/-- On a regular mesh `W`, no boundary node `x ∈ gridBoundary h W` has both half-shifted neighbors
in the dual star mesh `gridDualStar h W`. -/
theorem not_both_mem_gridDualStar_of_isRegularGrid {h : ℝ} {W : Finset ℝ}
    (hreg : IsRegularGrid h W) {x : ℝ} (hx : x ∈ gridBoundary h W) :
    ¬ (halfShiftNeg h x ∈ gridDualStar h W ∧ halfShiftPos h x ∈ gridDualStar h W) := by
  rintro ⟨hneg, hpos⟩
  rw [mem_gridBoundary_iff] at hx
  rw [mem_gridDualStar_iff, halfShiftNeg_apply] at hneg
  rw [mem_gridDualStar_iff, halfShiftPos_apply] at hpos
  rcases hneg with hx0 | hxm
  · exact hx.2 (by simpa using hx0)
  rcases hpos with hxp | hx0
  · have hmem : x ∈ gridInteriorDual h (gridClosure h W) := by
      rw [mem_gridInteriorDual_iff]
      refine ⟨subset_gridClosure h W (by convert hxp using 1; ring), hx.1,
        subset_gridClosure h W (by convert hxm using 1; ring)⟩
    rw [isRegularGrid_iff.mp hreg] at hmem
    exact hx.2 hmem
  · exact hx.2 (by simpa using hx0)

/-- On a regular mesh `W`, the outward normal `staggeredNormal h W x` takes values in `{-1, 1}` at
every boundary point `x ∈ gridBoundary h W`. -/
theorem staggeredNormal_eq_one_or_neg_one_of_isRegularGrid {h : ℝ} {W : Finset ℝ}
    (hreg : IsRegularGrid h W) {x : ℝ} (hx : x ∈ gridBoundary h W) :
    staggeredNormal h W x = 1 ∨ staggeredNormal h W x = -1 := by
  have hnb := not_both_mem_gridDualStar_of_isRegularGrid hreg hx
  rcases mem_gridDualStar_or_of_mem_gridBoundary hx with hn | hp
  · exact Or.inl (staggeredNormal_eq_one_of_mem_neg_not_pos hn fun h ↦ hnb ⟨hn, h⟩)
  · exact Or.inr (staggeredNormal_eq_neg_one_of_not_neg_mem_pos (fun h ↦ hnb ⟨h, hp⟩) hp)

private theorem filter_both_mem_gridDualStar_eq_empty {h : ℝ} {W : Finset ℝ}
    (hreg : IsRegularGrid h W) :
    (gridBoundary h W).filter
      (fun x ↦ halfShiftNeg h x ∈ gridDualStar h W ∧ halfShiftPos h x ∈ gridDualStar h W) = ∅ :=
  Finset.filter_eq_empty_iff.mpr fun _ hx ↦
    not_both_mem_gridDualStar_of_isRegularGrid hreg (Finset.mem_coe.mp hx)

private theorem sum_sub_ite_eq_sum_ite_zero {α : Type*} (s : Finset α) (p : α → Prop)
    [DecidablePred p] (f : α → ℝ) :
    ∑ y ∈ s, f y - ∑ y ∈ s, (if p y then f y else 0) =
      ∑ y ∈ s, (if p y then 0 else f y) := by
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring

private theorem sum_ite_sub_eq_neg_sum_ite_zero {α : Type*} (s : Finset α) (p : α → Prop)
    [DecidablePred p] (f : α → ℝ) :
    ∑ y ∈ s, (if p y then f y else 0) - ∑ y ∈ s, f y =
      -(∑ y ∈ s, (if p y then 0 else f y)) := by
  rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring

private theorem sum_shift_split (h : ℝ) (W : Finset ℝ) (f : ℝ → ℝ → ℝ) :
    (∑ x ∈ W, f x (x + h / 2) =
      ∑ y ∈ gridDualStar h W, (if y - h / 2 ∈ W then f (y - h / 2) y else 0)) ∧
    (∑ x ∈ W, f x (x - h / 2) =
      ∑ y ∈ gridDualStar h W, (if y + h / 2 ∈ W then f (y + h / 2) y else 0)) := by
  constructor
  · have hsub : W.image (halfShiftPos h) ⊆ gridDualStar h W := by simp [gridDualStar_def]
    rw [← Finset.sum_subset hsub (fun y _ hyimg ↦ by
      rw [mem_image] at hyimg
      have hyW : y - h / 2 ∉ W := fun hmem ↦ hyimg ⟨y - h / 2, hmem, by
        simp [halfShiftPos_apply]⟩
      simp [hyW])]
    rw [Finset.sum_image (fun a _ b _ hab ↦ halfShiftPos_injective h hab)]
    exact Finset.sum_congr rfl fun x hx ↦ by simp [halfShiftPos_apply, hx]
  · have hsub : W.image (halfShiftNeg h) ⊆ gridDualStar h W := by simp [gridDualStar_def]
    rw [← Finset.sum_subset hsub (fun y _ hyimg ↦ by
      rw [mem_image] at hyimg
      have hyW : y + h / 2 ∉ W := fun hmem ↦ hyimg ⟨y + h / 2, hmem, by
        simp [halfShiftNeg_apply]⟩
      simp [hyW])]
    rw [Finset.sum_image (fun a _ b _ hab ↦ halfShiftNeg_injective h hab)]
    exact Finset.sum_congr rfl fun x hx ↦ by simp [halfShiftNeg_apply, hx]

private theorem sum_dualStar_boundary_split (h : ℝ) (W : Finset ℝ) (f_neg f_pos : ℝ → ℝ → ℝ) :
    (∑ y ∈ gridDualStar h W, (if y + h / 2 ∈ W then 0 else f_neg (y + h / 2) y) =
      ∑ x ∈ gridBoundary h W, (if halfShiftNeg h x ∈ gridDualStar h W
        then f_neg x (x - h / 2) else 0)) ∧
    (∑ y ∈ gridDualStar h W, (if y - h / 2 ∈ W then 0 else f_pos (y - h / 2) y) =
      ∑ x ∈ gridBoundary h W, (if halfShiftPos h x ∈ gridDualStar h W
        then f_pos x (x + h / 2) else 0)) := by
  constructor
  · set S := (gridDualStar h W).filter (fun y ↦ y + h / 2 ∉ W)
    have hL : ∑ y ∈ gridDualStar h W, (if y + h / 2 ∈ W then 0 else f_neg (y + h / 2) y) =
        ∑ y ∈ S, f_neg (y + h / 2) y := by
      rw [Finset.sum_filter]
      exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> rfl
    have himg : S.image (halfShiftPos h) ⊆ gridBoundary h W := by
      intro x hx
      rcases mem_image.mp hx with ⟨y, hy, rfl⟩
      rw [mem_filter] at hy
      rw [mem_gridBoundary_iff, mem_gridClosure_iff, halfShiftPos_apply]
      exact ⟨Or.inr (by simpa [add_sub_cancel_right] using hy.1), hy.2⟩
    rw [hL, ← Finset.sum_subset himg (fun x hx hximg ↦ by
      rw [mem_image] at hximg
      by_cases hn : halfShiftNeg h x ∈ gridDualStar h W
      · exfalso
        refine hximg ⟨halfShiftNeg h x, mem_filter.mpr ⟨hn, ?_⟩, halfShiftPos_halfShiftNeg h x⟩
        simpa [halfShiftNeg_apply] using (mem_gridBoundary_iff.mp hx).2
      · rw [ite_eq_right hn]),
      Finset.sum_image (fun a _ b _ hab ↦ halfShiftPos_injective h hab)]
    refine Finset.sum_congr rfl fun y hy ↦ ?_
    rw [halfShiftNeg_halfShiftPos, ite_eq_left (mem_filter.mp hy).1, halfShiftPos_apply,
      add_sub_cancel_right]
  · set S := (gridDualStar h W).filter (fun y ↦ y - h / 2 ∉ W)
    have hL : ∑ y ∈ gridDualStar h W, (if y - h / 2 ∈ W then 0 else f_pos (y - h / 2) y) =
        ∑ y ∈ S, f_pos (y - h / 2) y := by
      rw [Finset.sum_filter]
      exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> rfl
    have himg : S.image (halfShiftNeg h) ⊆ gridBoundary h W := by
      intro x hx
      rcases mem_image.mp hx with ⟨y, hy, rfl⟩
      rw [mem_filter] at hy
      rw [mem_gridBoundary_iff, mem_gridClosure_iff, halfShiftNeg_apply]
      exact ⟨Or.inl (by simpa [sub_add_cancel] using hy.1), hy.2⟩
    rw [hL, ← Finset.sum_subset himg (fun x hx hximg ↦ by
      rw [mem_image] at hximg
      by_cases hp : halfShiftPos h x ∈ gridDualStar h W
      · exfalso
        refine hximg ⟨halfShiftPos h x, mem_filter.mpr ⟨hp, ?_⟩, halfShiftNeg_halfShiftPos h x⟩
        simpa [halfShiftPos_apply] using (mem_gridBoundary_iff.mp hx).2
      · rw [ite_eq_right hp]),
      Finset.sum_image (fun a _ b _ hab ↦ halfShiftNeg_injective h hab)]
    refine Finset.sum_congr rfl fun y hy ↦ ?_
    rw [halfShiftPos_halfShiftNeg, ite_eq_left (mem_filter.mp hy).1, halfShiftNeg_apply,
      sub_add_cancel]

/-- Defect-explicit discrete integration by parts for `staggeredAvg` on an arbitrary finite mesh
`W : Finset ℝ`. When `W` is regular, the final boundary-defect sum vanishes identically. -/
theorem sum_mul_staggeredAvg_defect (h : ℝ) (W : Finset ℝ) (u v : ℝ → ℝ) :
    h * ∑ x ∈ W, u x * staggeredAvg h v x =
      h * ∑ y ∈ gridDualStar h W, staggeredAvg h u y * v y -
        (h / 2) * ∑ x ∈ gridBoundary h W, u x * staggeredTrace h W v x -
        h * ∑ x ∈ (gridBoundary h W).filter
          (fun x ↦ halfShiftNeg h x ∈ gridDualStar h W ∧ halfShiftPos h x ∈ gridDualStar h W),
          u x * staggeredAvg h v x := by
  -- Step 1: Expand primal and dual-star average sums into half-shifted terms.
  have hsplit := sum_shift_split h W (fun a b ↦ u a * v b)
  have hb := sum_dualStar_boundary_split h W (fun a b ↦ u a * v b) (fun a b ↦ u a * v b)
  have hW : ∑ x ∈ W, u x * staggeredAvg h v x =
      (∑ x ∈ W, u x * v (x + h / 2) + ∑ x ∈ W, u x * v (x - h / 2)) / 2 := by
    rw [eq_div_iff (by norm_num : (2 : ℝ) ≠ 0), Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp only [staggeredAvg_apply]; ring
  have hWs : ∑ y ∈ gridDualStar h W, staggeredAvg h u y * v y =
      (∑ y ∈ gridDualStar h W, u (y + h / 2) * v y +
        ∑ y ∈ gridDualStar h W, u (y - h / 2) * v y) / 2 := by
    rw [eq_div_iff (by norm_num : (2 : ℝ) ≠ 0), Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp only [staggeredAvg_apply]; ring
  -- Step 2: Classify the unmatched dual-star terms over `gridBoundary h W`.
  have hmiss :
      (∑ y ∈ gridDualStar h W, u (y + h / 2) * v y - ∑ x ∈ W, u x * v (x - h / 2)) +
      (∑ y ∈ gridDualStar h W, u (y - h / 2) * v y - ∑ x ∈ W, u x * v (x + h / 2)) =
        ∑ x ∈ gridBoundary h W, u x * staggeredTrace h W v x +
        2 * ∑ x ∈ (gridBoundary h W).filter
          (fun x ↦ halfShiftNeg h x ∈ gridDualStar h W ∧ halfShiftPos h x ∈ gridDualStar h W),
          u x * staggeredAvg h v x := by
    rw [hsplit.2, hsplit.1,
      sum_sub_ite_eq_sum_ite_zero _ (fun y ↦ y + h / 2 ∈ W),
      sum_sub_ite_eq_sum_ite_zero _ (fun y ↦ y - h / 2 ∈ W),
      hb.1, hb.2, ← Finset.sum_add_distrib, Finset.sum_filter,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    by_cases hn : halfShiftNeg h x ∈ gridDualStar h W <;>
      by_cases hp : halfShiftPos h x ∈ gridDualStar h W
    · rw [ite_eq_left hn, ite_eq_left hp, ite_eq_left ⟨hn, hp⟩,
        staggeredTrace_eq_zero_of_mem_both hn hp, staggeredAvg_apply]
      ring
    · rw [ite_eq_left hn, ite_eq_right hp, ite_eq_right (fun hboth ↦ hp hboth.2),
        staggeredTrace_eq_shiftNeg_of_mem_neg_not_pos hn hp, staggeredShiftNeg_apply]
      ring
    · rw [ite_eq_right hn, ite_eq_left hp, ite_eq_right (fun hboth ↦ hn hboth.1),
        staggeredTrace_eq_shiftPos_of_not_neg_mem_pos hn hp, staggeredShiftPos_apply]
      ring
    · exact ((mem_gridDualStar_or_of_mem_gridBoundary hx).elim hn hp).elim
  -- Step 3: Recombine the bulk and boundary contributions.
  calc h * ∑ x ∈ W, u x * staggeredAvg h v x
      = (h / 2) * (∑ x ∈ W, u x * v (x + h / 2) + ∑ x ∈ W, u x * v (x - h / 2)) := by
          rw [hW]; ring
    _ = (h / 2) * (∑ y ∈ gridDualStar h W, u (y + h / 2) * v y +
          ∑ y ∈ gridDualStar h W, u (y - h / 2) * v y) -
        (h / 2) * ((∑ y ∈ gridDualStar h W, u (y + h / 2) * v y - ∑ x ∈ W, u x * v (x - h / 2)) +
          (∑ y ∈ gridDualStar h W, u (y - h / 2) * v y - ∑ x ∈ W, u x * v (x + h / 2))) := by
          ring
    _ = h * ∑ y ∈ gridDualStar h W, staggeredAvg h u y * v y -
        (h / 2) * ∑ x ∈ gridBoundary h W, u x * staggeredTrace h W v x -
        h * ∑ x ∈ (gridBoundary h W).filter
          (fun x ↦ halfShiftNeg h x ∈ gridDualStar h W ∧ halfShiftPos h x ∈ gridDualStar h W),
          u x * staggeredAvg h v x := by
          rw [hWs, hmiss]; ring

/-- Spatial summation by parts for `staggeredAvg` on a regular finite mesh `W`:
$h \sum_W u A_h v = h \sum_{W^*} (A_h u) v - \frac{h}{2} \sum_{\partial W} u\,\mathrm{tr}(v)$. -/
theorem sum_mul_staggeredAvg {h : ℝ} {W : Finset ℝ} (hreg : IsRegularGrid h W)
    (u v : ℝ → ℝ) :
    h * ∑ x ∈ W, u x * staggeredAvg h v x =
      h * ∑ y ∈ gridDualStar h W, staggeredAvg h u y * v y -
        (h / 2) * ∑ x ∈ gridBoundary h W, u x * staggeredTrace h W v x := by
  have hdef := sum_mul_staggeredAvg_defect h W u v
  rw [filter_both_mem_gridDualStar_eq_empty hreg, Finset.sum_empty, mul_zero, sub_zero] at hdef
  exact hdef

/-- Defect-explicit discrete integration by parts for `staggeredDiff` on an arbitrary finite mesh
`W : Finset ℝ`. When `W` is regular, the final boundary-defect sum vanishes identically. -/
theorem sum_mul_staggeredDiff_defect {h : ℝ} (hh : h ≠ 0) (W : Finset ℝ) (u v : ℝ → ℝ) :
    h * ∑ x ∈ W, u x * staggeredDiff h v x =
      -(h * ∑ y ∈ gridDualStar h W, staggeredDiff h u y * v y) +
        ∑ x ∈ gridBoundary h W, u x * staggeredTrace h W v x * staggeredNormal h W x -
        h * ∑ x ∈ (gridBoundary h W).filter
          (fun x ↦ halfShiftNeg h x ∈ gridDualStar h W ∧ halfShiftPos h x ∈ gridDualStar h W),
          u x * staggeredDiff h v x := by
  -- Step 1: Clear the denominator `h` in both primal and dual-star difference sums.
  have hsplit := sum_shift_split h W (fun a b ↦ u a * v b)
  have hb := sum_dualStar_boundary_split h W (fun a b ↦ u a * v b) (fun a b ↦ u a * v b)
  have hW : h * ∑ x ∈ W, u x * staggeredDiff h v x =
      ∑ x ∈ W, u x * v (x + h / 2) - ∑ x ∈ W, u x * v (x - h / 2) := by
    rw [Finset.mul_sum]
    simp only [staggeredDiff_apply, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by field_simp [hh]
  have hWs : h * ∑ y ∈ gridDualStar h W, staggeredDiff h u y * v y =
      ∑ y ∈ gridDualStar h W, u (y + h / 2) * v y -
        ∑ y ∈ gridDualStar h W, u (y - h / 2) * v y := by
    rw [Finset.mul_sum]
    simp only [staggeredDiff_apply, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by field_simp [hh]
  -- Step 2: Reindex primal shifts onto `W^*` and classify unmatched boundary contributions.
  have hsum : (∑ x ∈ W, u x * v (x + h / 2) - ∑ x ∈ W, u x * v (x - h / 2)) +
      (∑ y ∈ gridDualStar h W, u (y + h / 2) * v y -
        ∑ y ∈ gridDualStar h W, u (y - h / 2) * v y) =
      ∑ x ∈ gridBoundary h W, u x * staggeredTrace h W v x * staggeredNormal h W x -
        h * ∑ x ∈ (gridBoundary h W).filter
          (fun x ↦ halfShiftNeg h x ∈ gridDualStar h W ∧ halfShiftPos h x ∈ gridDualStar h W),
          u x * staggeredDiff h v x := by
    rw [hsplit.1, hsplit.2]
    have hre : (∑ y ∈ gridDualStar h W, (if y - h / 2 ∈ W then u (y - h / 2) * v y else 0) -
          ∑ y ∈ gridDualStar h W, (if y + h / 2 ∈ W then u (y + h / 2) * v y else 0)) +
        (∑ y ∈ gridDualStar h W, u (y + h / 2) * v y -
          ∑ y ∈ gridDualStar h W, u (y - h / 2) * v y) =
        (∑ y ∈ gridDualStar h W, u (y + h / 2) * v y -
          ∑ y ∈ gridDualStar h W, (if y + h / 2 ∈ W then u (y + h / 2) * v y else 0)) +
        (∑ y ∈ gridDualStar h W, (if y - h / 2 ∈ W then u (y - h / 2) * v y else 0) -
          ∑ y ∈ gridDualStar h W, u (y - h / 2) * v y) := by ring
    rw [hre, sum_sub_ite_eq_sum_ite_zero _ (fun y ↦ y + h / 2 ∈ W),
      sum_ite_sub_eq_neg_sum_ite_zero _ (fun y ↦ y - h / 2 ∈ W),
      hb.1, hb.2, ← sub_eq_add_neg, ← Finset.sum_sub_distrib,
      Finset.sum_filter, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    by_cases hn : halfShiftNeg h x ∈ gridDualStar h W <;>
      by_cases hp : halfShiftPos h x ∈ gridDualStar h W
    · rw [ite_eq_left hn, ite_eq_left hp, ite_eq_left ⟨hn, hp⟩,
        staggeredTrace_eq_zero_of_mem_both hn hp, staggeredDiff_apply]
      field_simp [hh]; ring
    · rw [ite_eq_left hn, ite_eq_right hp, ite_eq_right (fun hboth ↦ hp hboth.2),
        staggeredNormal_eq_one_of_mem_neg_not_pos hn hp,
        staggeredTrace_eq_shiftNeg_of_mem_neg_not_pos hn hp, staggeredShiftNeg_apply]
      ring
    · rw [ite_eq_right hn, ite_eq_left hp, ite_eq_right (fun hboth ↦ hn hboth.1),
        staggeredNormal_eq_neg_one_of_not_neg_mem_pos hn hp,
        staggeredTrace_eq_shiftPos_of_not_neg_mem_pos hn hp, staggeredShiftPos_apply]
      ring
    · exact ((mem_gridDualStar_or_of_mem_gridBoundary hx).elim hn hp).elim
  linarith

/-- Spatial summation by parts for `staggeredDiff` on a regular finite mesh `W`:
$h \sum_W u D_h v = -h \sum_{W^*} (D_h u) v + \sum_{\partial W} u\,\mathrm{tr}(v)\,n_x$. -/
theorem sum_mul_staggeredDiff {h : ℝ} (hh : h ≠ 0) {W : Finset ℝ} (hreg : IsRegularGrid h W)
    (u v : ℝ → ℝ) :
    h * ∑ x ∈ W, u x * staggeredDiff h v x =
      -(h * ∑ y ∈ gridDualStar h W, staggeredDiff h u y * v y) +
        ∑ x ∈ gridBoundary h W, u x * staggeredTrace h W v x * staggeredNormal h W x := by
  have hdef := sum_mul_staggeredDiff_defect hh W u v
  rw [filter_both_mem_gridDualStar_eq_empty hreg, Finset.sum_empty, mul_zero, sub_zero] at hdef
  exact hdef

/-- The dual interior of the closed uniform grid `{x₀, ..., x₀ + (M + 1)h}` is the interior uniform
grid `{x₀ + h, ..., x₀ + M h}` whenever `h ≠ 0`. -/
theorem gridInteriorDual_uniformStaggeredPrimal (x₀ : ℝ) {h : ℝ} (hh : h ≠ 0) (M : ℕ) :
    gridInteriorDual h (uniformStaggeredPrimal x₀ h 0 (M + 1)) =
      uniformStaggeredPrimal x₀ h 1 M := by
  ext x
  simp only [mem_gridInteriorDual_iff, mem_uniformStaggeredPrimal_iff, mem_Icc,
    uniformStaggeredNode_apply]
  constructor
  · rintro ⟨⟨a, ha, hxa⟩, ⟨b, _, hxb⟩, ⟨c, hc, hxc⟩⟩
    have hba : (b : ℝ) = (a : ℝ) - 1 := mul_right_cancel₀ hh (by linarith)
    have hbc : (b : ℝ) = (c : ℝ) + 1 := mul_right_cancel₀ hh (by linarith)
    have hbaN : b + 1 = a := by exact_mod_cast (show (b : ℝ) + 1 = a by linarith)
    have hbcN : c + 1 = b := by exact_mod_cast (show (c : ℝ) + 1 = b by linarith)
    exact ⟨b, ⟨by omega, by omega⟩, hxb⟩
  · rintro ⟨j, hj, rfl⟩
    exact ⟨⟨j + 1, ⟨by omega, by omega⟩, by push_cast; ring⟩,
      ⟨j, ⟨by omega, by omega⟩, rfl⟩,
      ⟨j - 1, ⟨by omega, by omega⟩, by rw [Nat.cast_sub (by omega)]; push_cast; ring⟩⟩

/-- The dual star mesh of the interior uniform primal grid `1..M` (`M ≥ 1`) is the uniform dual
midpoint grid `0..M`. -/
theorem gridDualStar_uniformStaggeredPrimal (x₀ h : ℝ) {M : ℕ} (hM : 1 ≤ M) :
    gridDualStar h (uniformStaggeredPrimal x₀ h 1 M) = uniformStaggeredDual x₀ h 0 M := by
  ext y
  simp only [mem_gridDualStar_iff, mem_uniformStaggeredDual_iff, mem_uniformStaggeredPrimal_iff,
    mem_Icc, uniformStaggeredNode_apply, uniformStaggeredMid_apply]
  constructor
  · rintro (⟨j, hj, hy⟩ | ⟨j, hj, hy⟩)
    · refine ⟨j - 1, ⟨by omega, by omega⟩, ?_⟩
      rw [Nat.cast_sub hj.1, Nat.cast_one]; linarith
    · refine ⟨j, ⟨by omega, hj.2⟩, ?_⟩; linarith
  · rintro ⟨k, hk, rfl⟩
    by_cases hk0 : k = 0
    · subst hk0
      exact Or.inl ⟨1, ⟨le_rfl, hM⟩, by push_cast; ring⟩
    · exact Or.inr ⟨k, ⟨by omega, hk.2⟩, by ring⟩

/-- The primal closure of the interior uniform grid `1..M` (`M ≥ 1`) is the closed uniform grid
`0..(M + 1)`. -/
theorem gridClosure_uniformStaggeredPrimal (x₀ h : ℝ) {M : ℕ} (hM : 1 ≤ M) :
    gridClosure h (uniformStaggeredPrimal x₀ h 1 M) = uniformStaggeredPrimal x₀ h 0 (M + 1) := by
  ext x
  rw [gridClosure_def, mem_gridDualStar_iff, gridDualStar_uniformStaggeredPrimal x₀ h hM]
  simp only [mem_uniformStaggeredDual_iff, mem_uniformStaggeredPrimal_iff, mem_Icc,
    uniformStaggeredMid_apply, uniformStaggeredNode_apply]
  constructor
  · rintro (⟨k, hk, hx⟩ | ⟨k, hk, hx⟩)
    · exact ⟨k, ⟨by omega, by omega⟩, by linarith⟩
    · exact ⟨k + 1, ⟨by omega, by omega⟩, by push_cast; linarith⟩
  · rintro ⟨j, hj, rfl⟩
    by_cases hj0 : j = 0
    · subst hj0
      exact Or.inl ⟨0, ⟨by omega, by omega⟩, by push_cast; ring⟩
    · exact Or.inr ⟨j - 1, ⟨by omega, by omega⟩, by rw [Nat.cast_sub (by omega)]; push_cast; ring⟩

/-- The boundary of the interior uniform grid `1..M` (`h ≠ 0`, `M ≥ 1`) consists of the two
endpoints `x₀` and `x₀ + (M + 1)h`. -/
theorem gridBoundary_uniformStaggeredPrimal (x₀ : ℝ) {h : ℝ} (hh : h ≠ 0) {M : ℕ}
    (hM : 1 ≤ M) :
    gridBoundary h (uniformStaggeredPrimal x₀ h 1 M) =
      {uniformStaggeredNode x₀ h 0, uniformStaggeredNode x₀ h (M + 1)} := by
  ext x
  rw [mem_gridBoundary_iff, gridClosure_uniformStaggeredPrimal x₀ h hM]
  simp only [mem_uniformStaggeredPrimal_iff, mem_Icc, mem_insert, mem_singleton]
  have hinj := uniformStaggeredNode_injective x₀ hh
  constructor
  · rintro ⟨⟨j, hj, rfl⟩, hnot⟩
    by_cases hj0 : j = 0
    · left; exact congrArg _ hj0
    · right
      have hgt : M < j := Nat.lt_of_not_ge fun hle ↦ hnot ⟨j, ⟨by omega, hle⟩, rfl⟩
      exact congrArg _ (by omega)
  · rintro (rfl | rfl)
    · exact ⟨⟨0, ⟨le_rfl, by omega⟩, rfl⟩, fun ⟨j, hj, heq⟩ ↦ by have := hinj heq; omega⟩
    · exact ⟨⟨M + 1, ⟨by omega, le_rfl⟩, rfl⟩, fun ⟨j, hj, heq⟩ ↦ by have := hinj heq; omega⟩

/-- Every nonempty interior uniform interval grid `1..M` (`h ≠ 0`, `M ≥ 1`) is regular. -/
theorem isRegularGrid_uniformStaggeredPrimal (x₀ : ℝ) {h : ℝ} (hh : h ≠ 0) {M : ℕ}
    (hM : 1 ≤ M) :
    IsRegularGrid h (uniformStaggeredPrimal x₀ h 1 M) := by
  rw [isRegularGrid_iff, gridClosure_uniformStaggeredPrimal x₀ h hM,
    gridInteriorDual_uniformStaggeredPrimal x₀ hh M]

/-- At the left endpoint `x₀`, the outward normal of the uniform grid `1..M` equals `-1`. -/
theorem staggeredNormal_uniformStaggeredPrimal_left (x₀ : ℝ) {h : ℝ} (hh : h ≠ 0) {M : ℕ}
    (hM : 1 ≤ M) :
    staggeredNormal h (uniformStaggeredPrimal x₀ h 1 M) (uniformStaggeredNode x₀ h 0) = -1 := by
  have hstar := gridDualStar_uniformStaggeredPrimal x₀ h hM
  have hneg : halfShiftNeg h (uniformStaggeredNode x₀ h 0) ∉
      gridDualStar h (uniformStaggeredPrimal x₀ h 1 M) := by
    rw [hstar]
    simp only [mem_uniformStaggeredDual_iff, mem_Icc, halfShiftNeg_apply,
      uniformStaggeredNode_apply, uniformStaggeredMid_apply]
    rintro ⟨k, _, heq⟩
    have hmul : ((k : ℝ) + 1 / 2 + 1 / 2) * h = 0 := by linarith
    rcases mul_eq_zero.mp hmul with hpos | hh0
    · linarith [show (0 : ℝ) ≤ k from Nat.cast_nonneg k]
    · exact hh hh0
  have hpos : halfShiftPos h (uniformStaggeredNode x₀ h 0) ∈
      gridDualStar h (uniformStaggeredPrimal x₀ h 1 M) := by
    rw [hstar, mem_uniformStaggeredDual_iff]
    refine ⟨0, mem_Icc.mpr ⟨le_rfl, by omega⟩, ?_⟩
    simp only [uniformStaggeredMid_apply, halfShiftPos_apply, uniformStaggeredNode_apply,
      Nat.cast_zero, zero_mul, add_zero, zero_add]
    ring
  exact staggeredNormal_eq_neg_one_of_not_neg_mem_pos hneg hpos

/-- At the right endpoint `x₀ + (M + 1)h`, the outward normal of the uniform grid `1..M` equals
`1`. -/
theorem staggeredNormal_uniformStaggeredPrimal_right (x₀ : ℝ) {h : ℝ} (hh : h ≠ 0) {M : ℕ}
    (hM : 1 ≤ M) :
    staggeredNormal h (uniformStaggeredPrimal x₀ h 1 M)
      (uniformStaggeredNode x₀ h (M + 1)) = 1 := by
  have hstar := gridDualStar_uniformStaggeredPrimal x₀ h hM
  have hneg : halfShiftNeg h (uniformStaggeredNode x₀ h (M + 1)) ∈
      gridDualStar h (uniformStaggeredPrimal x₀ h 1 M) := by
    rw [hstar, mem_uniformStaggeredDual_iff]
    exact ⟨M, mem_Icc.mpr ⟨by omega, le_rfl⟩, by
      simp only [halfShiftNeg_apply, uniformStaggeredMid_apply, uniformStaggeredNode_apply,
        Nat.cast_add, Nat.cast_one]
      ring⟩
  have hpos : halfShiftPos h (uniformStaggeredNode x₀ h (M + 1)) ∉
      gridDualStar h (uniformStaggeredPrimal x₀ h 1 M) := by
    rw [hstar]
    simp only [mem_uniformStaggeredDual_iff, mem_Icc, halfShiftPos_apply,
      uniformStaggeredNode_apply, uniformStaggeredMid_apply]
    rintro ⟨k, hk, heq⟩
    have hmul : ((k : ℝ) + 1 / 2) * h = ((M : ℝ) + 3 / 2) * h := by
      push_cast at heq; linarith
    have hkN : k = M + 1 := by exact_mod_cast (show (k : ℝ) = (M : ℝ) + 1 by
      linarith [mul_right_cancel₀ hh hmul])
    omega
  exact staggeredNormal_eq_one_of_mem_neg_not_pos hneg hpos

/-- At the left endpoint `x₀`, the boundary trace of `v` on the uniform grid `1..M` evaluates `v`
at the first dual midpoint `x₀ + h / 2`. -/
theorem staggeredTrace_uniformStaggeredPrimal_left (x₀ : ℝ) {h : ℝ} (hh : h ≠ 0) {M : ℕ}
    (hM : 1 ≤ M) (v : ℝ → ℝ) :
    staggeredTrace h (uniformStaggeredPrimal x₀ h 1 M) v (uniformStaggeredNode x₀ h 0) =
      v (uniformStaggeredMid x₀ h 0) := by
  rw [staggeredTrace_def, staggeredNormal_uniformStaggeredPrimal_left x₀ hh hM]
  simp only [show (-1 : ℝ) ≠ 1 by norm_num, ↓reduceIte, staggeredShiftPos_apply,
    uniformStaggeredNode_apply, uniformStaggeredMid_apply, Nat.cast_zero, zero_mul, add_zero,
    zero_add]
  congr 1; ring

/-- At the right endpoint `x₀ + (M + 1)h`, the boundary trace of `v` on the uniform grid `1..M`
evaluates `v` at the last dual midpoint `x₀ + (M + 1 / 2)h`. -/
theorem staggeredTrace_uniformStaggeredPrimal_right (x₀ : ℝ) {h : ℝ} (hh : h ≠ 0) {M : ℕ}
    (hM : 1 ≤ M) (v : ℝ → ℝ) :
    staggeredTrace h (uniformStaggeredPrimal x₀ h 1 M) v
      (uniformStaggeredNode x₀ h (M + 1)) = v (uniformStaggeredMid x₀ h M) := by
  rw [staggeredTrace_def, staggeredNormal_uniformStaggeredPrimal_right x₀ hh hM]
  simp only [↓reduceIte, staggeredShiftNeg_apply, uniformStaggeredNode_apply,
    uniformStaggeredMid_apply, Nat.cast_add, Nat.cast_one]
  congr 1; ring

private theorem gapTwo_boundary_filter {h : ℝ} (hh : h ≠ 0) :
    let W : Finset ℝ := {h, 3 * h}
    (gridBoundary h W).filter
      (fun x ↦ halfShiftNeg h x ∈ gridDualStar h W ∧ halfShiftPos h x ∈ gridDualStar h W) =
      {2 * h} := by
  intro W
  have h2_mem : 2 * h ∈ gridBoundary h W := by
    rw [mem_gridBoundary_iff, mem_gridClosure_iff, mem_gridDualStar_iff]
    refine ⟨Or.inl (Or.inl ?_), ?_⟩
    · simp only [W, mem_insert, mem_singleton]; right; ring
    · simp only [W, mem_insert, mem_singleton]
      rintro (h1 | h3) <;> apply hh <;> linarith
  have hneg : halfShiftNeg h (2 * h) ∈ gridDualStar h W := by
    rw [mem_gridDualStar_iff, halfShiftNeg_apply]
    right; simp only [W, mem_insert, mem_singleton]; left; ring
  have hpos : halfShiftPos h (2 * h) ∈ gridDualStar h W := by
    rw [mem_gridDualStar_iff, halfShiftPos_apply]
    left; simp only [W, mem_insert, mem_singleton]; right; ring
  ext x
  rw [mem_filter, mem_singleton]
  constructor
  · rintro ⟨hxB, hxN, hxP⟩
    rw [mem_gridDualStar_iff, halfShiftNeg_apply] at hxN
    rw [mem_gridDualStar_iff, halfShiftPos_apply] at hxP
    rcases hxN with hxa | hxb
    · exact False.elim ((mem_gridBoundary_iff.mp hxB).2 (by simpa [sub_add_cancel] using hxa))
    · simp only [W, mem_insert, mem_singleton] at hxb
      rcases hxb with h1 | h3
      · linarith
      · exfalso
        rcases hxP with hpa | hpb
        · simp only [W, mem_insert, mem_singleton] at hpa
          rcases hpa with hp1 | hp3 <;> apply hh <;> linarith
        · exact (mem_gridBoundary_iff.mp hxB).2 (by simpa [add_sub_cancel_right] using hpb)
  · rintro rfl; exact ⟨h2_mem, hneg, hpos⟩

/-- Disconnected two-node gapped mesh `{h, 3h}` is not regular when `h ≠ 0` and provides a sharp
counterexample showing that spatial SBP fails without `IsRegularGrid`. -/
theorem not_isRegularGrid_gapTwo {h : ℝ} (hh : h ≠ 0) :
    ¬ IsRegularGrid h ({h, 3 * h} : Finset ℝ) := by
  intro hreg
  have hmem : 2 * h ∈ gridInteriorDual h (gridClosure h ({h, 3 * h} : Finset ℝ)) := by
    rw [mem_gridInteriorDual_iff]
    have h1 : h ∈ gridClosure h ({h, 3 * h} : Finset ℝ) := subset_gridClosure h _ (by simp)
    have h3 : 3 * h ∈ gridClosure h ({h, 3 * h} : Finset ℝ) := subset_gridClosure h _ (by simp)
    have h2 : 2 * h ∈ gridClosure h ({h, 3 * h} : Finset ℝ) := by
      rw [mem_gridClosure_iff, mem_gridDualStar_iff]
      left; left; simp [show (2 * h + h / 2) + h / 2 = 3 * h by ring]
    exact ⟨by convert h3 using 1; ring, h2, by convert h1 using 1; ring⟩
  rw [isRegularGrid_iff.mp hreg] at hmem
  simp only [mem_insert, mem_singleton] at hmem
  rcases hmem with h21 | h23 <;> apply hh <;> linarith

/-- Explicit counterexample showing that the unregularized spatial averaging summation-by-parts
identity fails on the gapped mesh `{h, 3 * h}` for `h ≠ 0`. -/
theorem sum_mul_staggeredAvg_gapTwo_ne {h : ℝ} (hh : h ≠ 0) :
    let W : Finset ℝ := {h, 3 * h}
    let u : ℝ → ℝ := fun x ↦ if x = 2 * h then 1 else 0
    let v : ℝ → ℝ := fun _ ↦ 1
    h * ∑ x ∈ W, u x * staggeredAvg h v x ≠
      h * ∑ y ∈ gridDualStar h W, staggeredAvg h u y * v y -
        (h / 2) * ∑ x ∈ gridBoundary h W, u x * staggeredTrace h W v x := by
  intro W u v hEq
  have hdef := sum_mul_staggeredAvg_defect h W u v
  rw [gapTwo_boundary_filter hh, Finset.sum_singleton] at hdef
  have hzero : h * (u (2 * h) * staggeredAvg h v (2 * h)) = 0 := by linarith
  have hu2 : u (2 * h) = 1 := ite_eq_left rfl
  have hv2 : staggeredAvg h v (2 * h) = 1 := by simp only [v, staggeredAvg_apply]; ring
  rw [hu2, hv2, mul_one, mul_one] at hzero
  exact hh hzero

/-- Explicit counterexample showing that the unregularized spatial difference summation-by-parts
identity fails on the gapped mesh `{h, 3 * h}` for `h ≠ 0`. -/
theorem sum_mul_staggeredDiff_gapTwo_ne {h : ℝ} (hh : h ≠ 0) :
    let W : Finset ℝ := {h, 3 * h}
    let u : ℝ → ℝ := fun x ↦ if x = 2 * h then 1 else 0
    let v : ℝ → ℝ := fun y ↦ if y = 2 * h + h / 2 then 1 else 0
    h * ∑ x ∈ W, u x * staggeredDiff h v x ≠
      -(h * ∑ y ∈ gridDualStar h W, staggeredDiff h u y * v y) +
        ∑ x ∈ gridBoundary h W, u x * staggeredTrace h W v x * staggeredNormal h W x := by
  intro W u v hEq
  have hdef := sum_mul_staggeredDiff_defect hh W u v
  rw [gapTwo_boundary_filter hh, Finset.sum_singleton] at hdef
  have hdiff : h * (u (2 * h) * staggeredDiff h v (2 * h)) = 1 := by
    have hne : 2 * h - h / 2 ≠ 2 * h + h / 2 := fun heq ↦ hh (by linarith)
    simp only [u, v, ↓reduceIte, one_mul, staggeredDiff_apply, hne]
    field_simp [hh]; ring
  linarith

end DualMeshesAndSBP

/-! ### 2. Uniform-Grid Discrete Time Summation by Parts -/

section UniformTimeSBP

private theorem uniformStaggeredNode_add_half (t₀ h : ℝ) (k : ℕ) :
    uniformStaggeredNode t₀ h k + h / 2 = uniformStaggeredMid t₀ h k := by
  simp only [uniformStaggeredNode_apply, uniformStaggeredMid_apply]; ring

private theorem uniformStaggeredNode_succ_sub_half (t₀ h : ℝ) (k : ℕ) :
    uniformStaggeredNode t₀ h (k + 1) - h / 2 = uniformStaggeredMid t₀ h k := by
  simp only [uniformStaggeredNode_apply, uniformStaggeredMid_apply, Nat.cast_add, Nat.cast_one]
  ring

private theorem uniformStaggeredMid_add_half (t₀ h : ℝ) (k : ℕ) :
    uniformStaggeredMid t₀ h k + h / 2 = uniformStaggeredNode t₀ h (k + 1) := by
  simp only [uniformStaggeredMid_apply, uniformStaggeredNode_apply, Nat.cast_add, Nat.cast_one]
  ring

private theorem uniformStaggeredMid_sub_half (t₀ h : ℝ) (k : ℕ) :
    uniformStaggeredMid t₀ h k - h / 2 = uniformStaggeredNode t₀ h k := by
  simp only [uniformStaggeredMid_apply, uniformStaggeredNode_apply]; ring

private theorem sum_Icc_one_eq_sum_range (N : ℕ) (a : ℕ → ℝ) :
    ∑ n ∈ Finset.Icc 1 N, a n = ∑ k ∈ Finset.range N, a (k + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) by
        ext k; simp only [mem_insert, mem_Icc]; omega,
      Finset.sum_insert (by simp), ih, Finset.sum_range_succ, add_comm]

private theorem sum_range_shift (N : ℕ) (a : ℕ → ℝ) :
    ∑ k ∈ Finset.range N, a (k + 1) = ∑ k ∈ Finset.range N, a k + (a N - a 0) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]; ring

private theorem sum_Icc_shiftNeg_uniform (t₀ h : ℝ) (N : ℕ) (f g : ℝ → ℝ) :
    ∑ n ∈ Finset.Icc 1 N, f (uniformStaggeredNode t₀ h n) *
        staggeredShiftNeg h g (uniformStaggeredNode t₀ h n) =
      ∑ k ∈ Finset.range N, staggeredShiftPos h f (uniformStaggeredMid t₀ h k) *
        g (uniformStaggeredMid t₀ h k) := by
  rw [sum_Icc_one_eq_sum_range]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [staggeredShiftNeg_apply, staggeredShiftPos_apply,
    uniformStaggeredNode_succ_sub_half, uniformStaggeredMid_add_half]

private theorem sum_Icc_shiftPos_uniform (t₀ h : ℝ) (N : ℕ) (f g : ℝ → ℝ) :
    ∑ n ∈ Finset.Icc 1 N, f (uniformStaggeredNode t₀ h n) *
        staggeredShiftPos h g (uniformStaggeredNode t₀ h n) =
      ∑ k ∈ Finset.range N, staggeredShiftNeg h f (uniformStaggeredMid t₀ h k) *
        g (uniformStaggeredMid t₀ h k) +
        (f (uniformStaggeredNode t₀ h N) * staggeredShiftPos h g (uniformStaggeredNode t₀ h N) -
          f (uniformStaggeredNode t₀ h 0) *
            staggeredShiftPos h g (uniformStaggeredNode t₀ h 0)) := by
  rw [sum_Icc_one_eq_sum_range, sum_range_shift N (fun k ↦
    f (uniformStaggeredNode t₀ h k) * staggeredShiftPos h g (uniformStaggeredNode t₀ h k))]
  have hsum : ∑ k ∈ Finset.range N, f (uniformStaggeredNode t₀ h k) *
        staggeredShiftPos h g (uniformStaggeredNode t₀ h k) =
      ∑ k ∈ Finset.range N, staggeredShiftNeg h f (uniformStaggeredMid t₀ h k) *
        g (uniformStaggeredMid t₀ h k) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [staggeredShiftPos_apply, staggeredShiftNeg_apply,
      uniformStaggeredNode_add_half, uniformStaggeredMid_sub_half]
  rw [hsum]

/-- Uniform-grid time shift-backward summation identity:
$h \sum_{n=1}^N f(\tau_n) (s_- g)(\tau_n) =
h \sum_{k=0}^{N-1} (s_+ f)(\tau_{k+1/2}) g(\tau_{k+1/2})$. -/
theorem sum_mul_staggeredShiftNeg_uniform (t₀ h : ℝ) (N : ℕ) (f g : ℝ → ℝ) :
    h * ∑ n ∈ Finset.Icc 1 N, f (uniformStaggeredNode t₀ h n) *
        staggeredShiftNeg h g (uniformStaggeredNode t₀ h n) =
      h * ∑ k ∈ Finset.range N, staggeredShiftPos h f (uniformStaggeredMid t₀ h k) *
        g (uniformStaggeredMid t₀ h k) :=
  congrArg (h * ·) (sum_Icc_shiftNeg_uniform t₀ h N f g)

/-- Uniform-grid time shift-forward summation identity:
$h \sum_{n=1}^N f(\tau_n) (s_+ g)(\tau_n) = h \sum_{k=0}^{N-1} (s_- f)(\tau_{k+1/2}) g(\tau_{k+1/2})
+ h [f(\tau_N) (s_+ g)(\tau_N) - f(\tau_0) (s_+ g)(\tau_0)]$. -/
theorem sum_mul_staggeredShiftPos_uniform (t₀ h : ℝ) (N : ℕ) (f g : ℝ → ℝ) :
    h * ∑ n ∈ Finset.Icc 1 N, f (uniformStaggeredNode t₀ h n) *
        staggeredShiftPos h g (uniformStaggeredNode t₀ h n) =
      h * ∑ k ∈ Finset.range N, staggeredShiftNeg h f (uniformStaggeredMid t₀ h k) *
        g (uniformStaggeredMid t₀ h k) +
        h * (f (uniformStaggeredNode t₀ h N) * staggeredShiftPos h g (uniformStaggeredNode t₀ h N) -
          f (uniformStaggeredNode t₀ h 0) *
            staggeredShiftPos h g (uniformStaggeredNode t₀ h 0)) := by
  rw [sum_Icc_shiftPos_uniform, mul_add]

/-- Uniform-grid time summation by parts:
$h \sum_{n=1}^N f(\tau_n) (D_h g)(\tau_n) =
-h \sum_{k=0}^{N-1} g(\tau_{k+1/2}) (D_h f)(\tau_{k+1/2})
+ [f(\tau_N) (s_+ g)(\tau_N) - f(\tau_0) (s_+ g)(\tau_0)]$. -/
theorem sum_mul_staggeredDiff_uniform (t₀ : ℝ) {h : ℝ} (hh : h ≠ 0) (N : ℕ) (f g : ℝ → ℝ) :
    h * ∑ n ∈ Finset.Icc 1 N, f (uniformStaggeredNode t₀ h n) *
        staggeredDiff h g (uniformStaggeredNode t₀ h n) =
      -(h * ∑ k ∈ Finset.range N, g (uniformStaggeredMid t₀ h k) *
        staggeredDiff h f (uniformStaggeredMid t₀ h k)) +
        (f (uniformStaggeredNode t₀ h N) * staggeredShiftPos h g (uniformStaggeredNode t₀ h N) -
          f (uniformStaggeredNode t₀ h 0) *
            staggeredShiftPos h g (uniformStaggeredNode t₀ h 0)) := by
  have hL : h * ∑ n ∈ Finset.Icc 1 N, f (uniformStaggeredNode t₀ h n) *
        staggeredDiff h g (uniformStaggeredNode t₀ h n) =
      ∑ n ∈ Finset.Icc 1 N, f (uniformStaggeredNode t₀ h n) *
        staggeredShiftPos h g (uniformStaggeredNode t₀ h n) -
      ∑ n ∈ Finset.Icc 1 N, f (uniformStaggeredNode t₀ h n) *
        staggeredShiftNeg h g (uniformStaggeredNode t₀ h n) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun _ _ ↦ ?_
    simp only [staggeredDiff_apply, staggeredShiftPos_apply, staggeredShiftNeg_apply]
    field_simp [hh]
  have hR : -(h * ∑ k ∈ Finset.range N, g (uniformStaggeredMid t₀ h k) *
        staggeredDiff h f (uniformStaggeredMid t₀ h k)) =
      ∑ k ∈ Finset.range N, staggeredShiftNeg h f (uniformStaggeredMid t₀ h k) *
        g (uniformStaggeredMid t₀ h k) -
      ∑ k ∈ Finset.range N, staggeredShiftPos h f (uniformStaggeredMid t₀ h k) *
        g (uniformStaggeredMid t₀ h k) := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun _ _ ↦ ?_
    simp only [staggeredDiff_apply, staggeredShiftNeg_apply, staggeredShiftPos_apply]
    field_simp [hh]; ring
  rw [hL, sum_Icc_shiftPos_uniform, sum_Icc_shiftNeg_uniform, hR]
  ring

/-- Uniform-grid primal time SBP with backward-shifted multiplier:
$h \sum_{n=1}^N (s_- f)(\tau_n) (D_h g)(\tau_n) = -h \sum_{n=1}^N (D_h f)(\tau_n) (s_+ g)(\tau_n)
+ [(s_+(fg))(\tau_N) - (s_+(fg))(\tau_0)]$. -/
theorem sum_staggeredShiftNeg_mul_staggeredDiff_uniform (t₀ : ℝ) {h : ℝ} (hh : h ≠ 0) (N : ℕ)
    (f g : ℝ → ℝ) :
    h * ∑ n ∈ Finset.Icc 1 N, staggeredShiftNeg h f (uniformStaggeredNode t₀ h n) *
        staggeredDiff h g (uniformStaggeredNode t₀ h n) =
      -(h * ∑ n ∈ Finset.Icc 1 N, staggeredDiff h f (uniformStaggeredNode t₀ h n) *
        staggeredShiftPos h g (uniformStaggeredNode t₀ h n)) +
        (staggeredShiftPos h (fun t ↦ f t * g t) (uniformStaggeredNode t₀ h N) -
          staggeredShiftPos h (fun t ↦ f t * g t) (uniformStaggeredNode t₀ h 0)) := by
  -- Step 1: Telescope `h * ∑ D_h(fg)(τ_n)` across primal nodes `1..N`.
  have hprod : h * ∑ n ∈ Finset.Icc 1 N,
        staggeredDiff h (fun t ↦ f t * g t) (uniformStaggeredNode t₀ h n) =
      staggeredShiftPos h (fun t ↦ f t * g t) (uniformStaggeredNode t₀ h N) -
        staggeredShiftPos h (fun t ↦ f t * g t) (uniformStaggeredNode t₀ h 0) := by
    rw [Finset.mul_sum, sum_Icc_one_eq_sum_range]
    have hterm : ∑ k ∈ Finset.range N,
          h * staggeredDiff h (fun t ↦ f t * g t) (uniformStaggeredNode t₀ h (k + 1)) =
        ∑ k ∈ Finset.range N,
          (f (uniformStaggeredMid t₀ h (k + 1)) * g (uniformStaggeredMid t₀ h (k + 1)) -
            f (uniformStaggeredMid t₀ h k) * g (uniformStaggeredMid t₀ h k)) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [staggeredDiff_apply, uniformStaggeredNode_add_half, uniformStaggeredNode_succ_sub_half,
        mul_div_cancel₀ _ hh]
    rw [hterm, Finset.sum_range_sub (fun k ↦ f (uniformStaggeredMid t₀ h k) *
      g (uniformStaggeredMid t₀ h k))]
    simp only [staggeredShiftPos_apply, uniformStaggeredNode_add_half]
  -- Step 2: Expand `D_h(fg)` via the asymmetric Leibniz rule `staggeredDiff_mul_shiftPos`.
  have hleib : ∑ n ∈ Finset.Icc 1 N,
        staggeredDiff h (fun t ↦ f t * g t) (uniformStaggeredNode t₀ h n) =
      ∑ n ∈ Finset.Icc 1 N, staggeredDiff h f (uniformStaggeredNode t₀ h n) *
        staggeredShiftPos h g (uniformStaggeredNode t₀ h n) +
      ∑ n ∈ Finset.Icc 1 N, staggeredShiftNeg h f (uniformStaggeredNode t₀ h n) *
        staggeredDiff h g (uniformStaggeredNode t₀ h n) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ staggeredDiff_mul_shiftPos h f g _
  rw [hleib, mul_add] at hprod
  linarith

/-- Uniform-grid dual time SBP with forward-shifted multiplier:
$h \sum_{k=0}^{N-1} (s_+ f)(\tau_{k+1/2}) (D_h g)(\tau_{k+1/2}) =
-h \sum_{k=0}^{N-1} (s_- g)(\tau_{k+1/2}) (D_h f)(\tau_{k+1/2})
+ [f(\tau_N) g(\tau_N) - f(\tau_0) g(\tau_0)]$. -/
theorem sum_staggeredShiftPos_mul_staggeredDiff_dual_uniform (t₀ : ℝ) {h : ℝ} (hh : h ≠ 0)
    (N : ℕ) (f g : ℝ → ℝ) :
    h * ∑ k ∈ Finset.range N, staggeredShiftPos h f (uniformStaggeredMid t₀ h k) *
        staggeredDiff h g (uniformStaggeredMid t₀ h k) =
      -(h * ∑ k ∈ Finset.range N, staggeredShiftNeg h g (uniformStaggeredMid t₀ h k) *
        staggeredDiff h f (uniformStaggeredMid t₀ h k)) +
        (f (uniformStaggeredNode t₀ h N) * g (uniformStaggeredNode t₀ h N) -
          f (uniformStaggeredNode t₀ h 0) * g (uniformStaggeredNode t₀ h 0)) := by
  -- Step 1: Telescope `h * ∑ D_h(fg)(τ_{k+1/2})` across dual midpoints `0..N-1`.
  have hprod : h * ∑ k ∈ Finset.range N,
        staggeredDiff h (fun t ↦ f t * g t) (uniformStaggeredMid t₀ h k) =
      f (uniformStaggeredNode t₀ h N) * g (uniformStaggeredNode t₀ h N) -
        f (uniformStaggeredNode t₀ h 0) * g (uniformStaggeredNode t₀ h 0) := by
    rw [Finset.mul_sum]
    have hterm : ∑ k ∈ Finset.range N,
          h * staggeredDiff h (fun t ↦ f t * g t) (uniformStaggeredMid t₀ h k) =
        ∑ k ∈ Finset.range N,
          (f (uniformStaggeredNode t₀ h (k + 1)) * g (uniformStaggeredNode t₀ h (k + 1)) -
            f (uniformStaggeredNode t₀ h k) * g (uniformStaggeredNode t₀ h k)) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [staggeredDiff_apply, uniformStaggeredMid_add_half, uniformStaggeredMid_sub_half,
        mul_div_cancel₀ _ hh]
    rw [hterm, Finset.sum_range_sub (fun k ↦ f (uniformStaggeredNode t₀ h k) *
      g (uniformStaggeredNode t₀ h k))]
  -- Step 2: Expand `D_h(fg)` via the asymmetric Leibniz rule `staggeredDiff_mul_shiftNeg`.
  have hleib : ∑ k ∈ Finset.range N,
        staggeredDiff h (fun t ↦ f t * g t) (uniformStaggeredMid t₀ h k) =
      ∑ k ∈ Finset.range N, staggeredShiftNeg h g (uniformStaggeredMid t₀ h k) *
        staggeredDiff h f (uniformStaggeredMid t₀ h k) +
      ∑ k ∈ Finset.range N, staggeredShiftPos h f (uniformStaggeredMid t₀ h k) *
        staggeredDiff h g (uniformStaggeredMid t₀ h k) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [staggeredDiff_mul_shiftNeg]
    ring
  rw [hleib, mul_add] at hprod
  linarith

end UniformTimeSBP

end NumericalAnalysis
