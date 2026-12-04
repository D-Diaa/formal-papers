/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import TauCeti.Order.Interval.Set.RealGrid

import Mathlib.Data.Int.Interval
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Uniform Real Grids and Finite Bounded Coverings

Geometric properties of the uniform half-open real grid cells
`Real.gridCell ε k = [k * ε, (k + 1) * ε)` from `TauCeti.Order.Interval.Set.RealGrid`
(nonemptiness, integer shift invariance, positive dilation, and cell oscillation bounds),
together with the active grid index set `PaperLib.Real.gridIndices ε S` and grid cover
`PaperLib.Real.gridCover ε S` of an arbitrary real subset `S ⊆ ℝ`, proved unconditionally under
standard Lean axioms.

## Main definitions

- `PaperLib.Real.gridIndices`: active integer indices `k : ℤ` whose grid cell `Real.gridCell ε k`
  intersects `S`.
- `PaperLib.Real.gridCover`: union of the active grid cells `Real.gridCell ε k` meeting `S`.

## Main results

- `PaperLib.Real.gridCell_nonempty`, `PaperLib.Real.gridCell_eq_empty`,
  `PaperLib.Real.left_mem_gridCell`: nonemptiness, emptiness, and left-endpoint membership for
  `Real.gridCell`.
- `PaperLib.Real.add_intCast_mul_mem_gridCell`, `PaperLib.Real.mul_mem_gridCell_iff`,
  `PaperLib.Real.image_mul_gridCell`: integer-shift and positive-dilation symmetries of
  `Real.gridCell`.
- `PaperLib.Real.abs_sub_lt_of_mem_gridCell`,
  `PaperLib.Real.abs_sub_le_of_mem_gridCell_of_mem_gridCell`: cell oscillation bounds.
- `PaperLib.Real.gridIndices_def`, `PaperLib.Real.mem_gridIndices`,
  `PaperLib.Real.gridCover_def`, `PaperLib.Real.mem_gridCover`: definitional and membership APIs.
- `PaperLib.Real.gridIndices_eq_empty_of_nonpos`, `PaperLib.Real.gridCover_eq_empty_of_nonpos`:
  vanishing at nonpositive step width `ε ≤ 0`.
- `PaperLib.Real.floor_div_mem_gridIndices`, `PaperLib.Real.subset_gridCover`,
  `PaperLib.Real.gridIndices_nonempty_iff`,
  `PaperLib.Real.exists_mem_and_abs_sub_lt_of_mem_gridCover`: enclosure and Hausdorff proximity at
  scale `ε > 0`.
- `PaperLib.Real.gridIndices_subset_Icc_floor`, `PaperLib.Real.finite_gridIndices`: floor-interval
  enclosure and finiteness of active grid indices for bounded subsets `S ⊆ ℝ`.

## References

* [W. Rudin, *Real and Complex Analysis*][rudin1987] (1987), 3rd ed., McGraw-Hill, New York,
  Ch. 2 (Positive Borel Measures), ISBN 0-07-100276-6.
* [P. R. Halmos, *Measure Theory*][halmos1950measure] (1950), Springer-Verlag New York, Ch. I–III,
  doi:10.1007/978-1-4684-9440-2, ISBN 978-1-4684-9440-2.

## Tags

real grid, grid cell, grid cover, interval covering, bounded set
-/

public section

namespace PaperLib.Real

open _root_.Real (gridCell gridCell_eq_Ico mem_gridCell mem_gridCell_iff_floor mem_gridCell_floor)

/-- A uniform grid cell `Real.gridCell ε k` is nonempty if and only if its step width `ε` is
strictly positive. -/
@[scoped simp]
theorem gridCell_nonempty {ε : ℝ} {k : ℤ} :
    (gridCell ε k).Nonempty ↔ 0 < ε := by
  rw [gridCell_eq_Ico, Set.nonempty_Ico]
  constructor <;> intro h <;> linarith

/-- A uniform grid cell `Real.gridCell ε k` is empty if and only if its step width `ε` is
nonpositive. -/
@[scoped simp]
theorem gridCell_eq_empty {ε : ℝ} {k : ℤ} :
    gridCell ε k = ∅ ↔ ε ≤ 0 := by
  rw [← Set.not_nonempty_iff_eq_empty, gridCell_nonempty, not_lt]

/-- For `0 < ε`, the left endpoint `(k : ℝ) * ε` belongs to `Real.gridCell ε k`. -/
theorem left_mem_gridCell {ε : ℝ} (hε : 0 < ε) (k : ℤ) :
    (k : ℝ) * ε ∈ gridCell ε k := by
  rw [mem_gridCell]
  exact ⟨le_rfl, by linarith⟩

/-- Shifting a real number by an integer multiple `(m : ℝ) * ε` shifts its `Real.gridCell` index
by `m`. Tagged `@[scoped simp high]` so it applies before `Real.mem_gridCell` expands endpoint
inequalities. -/
@[scoped simp high]
theorem add_intCast_mul_mem_gridCell {ε : ℝ} (k m : ℤ) (s : ℝ) :
    s + (m : ℝ) * ε ∈ gridCell ε (k + m) ↔ s ∈ gridCell ε k := by
  simp only [mem_gridCell, Int.cast_add]
  constructor <;> intro ⟨h₁, h₂⟩ <;> constructor <;> linarith

/-- Positive dilation by `c > 0` scales both points and step width of `Real.gridCell ε k`. -/
theorem mul_mem_gridCell_iff {c ε : ℝ} (hc : 0 < c) (k : ℤ) (s : ℝ) :
    c * s ∈ gridCell (c * ε) k ↔ s ∈ gridCell ε k := by
  simp only [mem_gridCell]
  rw [mul_left_comm (k : ℝ) c ε, mul_left_comm ((k : ℝ) + 1) c ε,
    mul_le_mul_iff_right₀ hc, mul_lt_mul_iff_right₀ hc]

/-- The image of `Real.gridCell ε k` under positive dilation `(c * ·)` is
`Real.gridCell (c * ε) k`. -/
theorem image_mul_gridCell {c : ℝ} (hc : 0 < c) (ε : ℝ) (k : ℤ) :
    (c * ·) '' gridCell ε k = gridCell (c * ε) k := by
  ext y
  simp only [Set.mem_image]
  constructor
  · rintro ⟨s, hs, rfl⟩
    exact (mul_mem_gridCell_iff hc k s).2 hs
  · intro hy
    refine ⟨c⁻¹ * y, ?_, mul_inv_cancel_left₀ hc.ne' y⟩
    rw [← mul_mem_gridCell_iff hc k (c⁻¹ * y), mul_inv_cancel_left₀ hc.ne']
    exact hy

/-- Any two points belonging to the same uniform grid cell `Real.gridCell ε k` lie at distance
strictly less than `ε`. -/
theorem abs_sub_lt_of_mem_gridCell {ε : ℝ} {k : ℤ} {x y : ℝ}
    (hx : x ∈ gridCell ε k) (hy : y ∈ gridCell ε k) :
    |x - y| < ε := by
  rw [mem_gridCell] at hx hy
  rw [abs_lt]
  constructor <;> linarith

/-- Any two points belonging to the same uniform grid cell `Real.gridCell ε k` lie at distance at
most `ε`. -/
theorem abs_sub_le_of_mem_gridCell_of_mem_gridCell {ε : ℝ} {k : ℤ} {x y : ℝ}
    (hx : x ∈ gridCell ε k) (hy : y ∈ gridCell ε k) :
    |x - y| ≤ ε :=
  (abs_sub_lt_of_mem_gridCell hx hy).le

/-- Active integer indices of uniform grid cells of step width `ε` that intersect `S`. -/
def gridIndices (ε : ℝ) (S : Set ℝ) : Set ℤ :=
  {k : ℤ | (gridCell ε k ∩ S).Nonempty}

/-- Definitional expansion of `PaperLib.Real.gridIndices`. -/
theorem gridIndices_def (ε : ℝ) (S : Set ℝ) :
    gridIndices ε S = {k : ℤ | (gridCell ε k ∩ S).Nonempty} := by
  rfl

/-- An integer `k` belongs to `PaperLib.Real.gridIndices ε S` iff `Real.gridCell ε k` meets `S`. -/
@[simp, grind =]
theorem mem_gridIndices {ε : ℝ} {S : Set ℝ} {k : ℤ} :
    k ∈ gridIndices ε S ↔ (gridCell ε k ∩ S).Nonempty := by
  rfl

/-- Union of the active grid cells of step width `ε` that intersect `S`. -/
def gridCover (ε : ℝ) (S : Set ℝ) : Set ℝ :=
  ⋃ k ∈ gridIndices ε S, gridCell ε k

/-- Definitional expansion of `PaperLib.Real.gridCover`. -/
theorem gridCover_def (ε : ℝ) (S : Set ℝ) :
    gridCover ε S = ⋃ k ∈ gridIndices ε S, gridCell ε k := by
  rfl

/-- A real number `y` belongs to `PaperLib.Real.gridCover ε S` iff it lies in a grid cell meeting
`S`. -/
@[grind =]
theorem mem_gridCover {ε : ℝ} {S : Set ℝ} {y : ℝ} :
    y ∈ gridCover ε S ↔ ∃ k ∈ gridIndices ε S, y ∈ gridCell ε k := by
  simp only [gridCover, Set.mem_iUnion, exists_prop]

/-- For nonpositive step width `ε ≤ 0`, the active grid index set `gridIndices ε S` is empty. -/
theorem gridIndices_eq_empty_of_nonpos {ε : ℝ} (hε : ε ≤ 0) (S : Set ℝ) :
    gridIndices ε S = ∅ := by
  ext k
  simp only [mem_gridIndices, gridCell_eq_empty.2 hε, Set.empty_inter, Set.not_nonempty_empty,
    Set.mem_empty_iff_false]

/-- For nonpositive step width `ε ≤ 0`, the grid cover `gridCover ε S` is empty. -/
theorem gridCover_eq_empty_of_nonpos {ε : ℝ} (hε : ε ≤ 0) (S : Set ℝ) :
    gridCover ε S = ∅ := by
  rw [gridCover_def, gridIndices_eq_empty_of_nonpos hε]
  simp only [Set.mem_empty_iff_false, Set.iUnion_of_empty, Set.iUnion_empty]

/-- For `0 < ε` and `x ∈ S`, the floor index `⌊x / ε⌋` belongs to `gridIndices ε S`. -/
theorem floor_div_mem_gridIndices {ε : ℝ} (hε : 0 < ε) {S : Set ℝ} {x : ℝ} (hx : x ∈ S) :
    ⌊x / ε⌋ ∈ gridIndices ε S :=
  mem_gridIndices.2 ⟨x, mem_gridCell_floor hε x, hx⟩

/-- For `0 < ε`, every subset `S ⊆ ℝ` is contained in its grid cover `gridCover ε S`. -/
theorem subset_gridCover {ε : ℝ} (hε : 0 < ε) (S : Set ℝ) :
    S ⊆ gridCover ε S := fun x hx ↦
  mem_gridCover.2 ⟨⌊x / ε⌋, floor_div_mem_gridIndices hε hx, mem_gridCell_floor hε x⟩

/-- For `0 < ε`, the active index set `gridIndices ε S` is nonempty if and only if `S` is
nonempty. -/
@[simp]
theorem gridIndices_nonempty_iff {ε : ℝ} (hε : 0 < ε) {S : Set ℝ} :
    (gridIndices ε S).Nonempty ↔ S.Nonempty :=
  ⟨fun ⟨_, x, _, hxS⟩ ↦ ⟨x, hxS⟩, fun ⟨x, hxS⟩ ↦ ⟨⌊x / ε⌋, floor_div_mem_gridIndices hε hxS⟩⟩

/-- Every point `y ∈ gridCover ε S` lies within strict distance `ε` of some point of `S`. -/
theorem exists_mem_and_abs_sub_lt_of_mem_gridCover {ε : ℝ} {S : Set ℝ} {y : ℝ}
    (hy : y ∈ gridCover ε S) :
    ∃ x ∈ S, |y - x| < ε := by
  obtain ⟨k, ⟨x, hx_cell, hxS⟩, hy_cell⟩ := mem_gridCover.1 hy
  exact ⟨x, hxS, abs_sub_lt_of_mem_gridCell hy_cell hx_cell⟩

/-- For `0 < ε`, if `S ⊆ Set.Icc a b`, then every active grid index in `gridIndices ε S` lies in
`Set.Icc ⌊a / ε⌋ ⌊b / ε⌋`. -/
theorem gridIndices_subset_Icc_floor {ε a b : ℝ} (hε : 0 < ε) {S : Set ℝ}
    (hS : S ⊆ Set.Icc a b) :
    gridIndices ε S ⊆ Set.Icc ⌊a / ε⌋ ⌊b / ε⌋ := by
  rintro k ⟨x, hx_cell, hxS⟩
  obtain ⟨hax, hxb⟩ := hS hxS
  rw [← (mem_gridCell_iff_floor hε k x).1 hx_cell]
  exact ⟨Int.floor_mono (div_le_div_of_nonneg_right hax hε.le),
    Int.floor_mono (div_le_div_of_nonneg_right hxb hε.le)⟩

/-- For `0 < ε`, any bounded subset `S ⊆ ℝ` activates only finitely many integer grid indices. -/
theorem finite_gridIndices {ε : ℝ} (hε : 0 < ε) {S : Set ℝ} (hS : Bornology.IsBounded S) :
    (gridIndices ε S).Finite := by
  obtain ⟨R, hR⟩ := hS.subset_closedBall 0
  have hsub : S ⊆ Set.Icc (-R) R := fun x hx ↦
    abs_le.1 (by simpa only [_root_.Real.dist_eq, sub_zero] using Metric.mem_closedBall.1 (hR hx))
  exact (Set.finite_Icc ⌊(-R) / ε⌋ ⌊R / ε⌋).subset (gridIndices_subset_Icc_floor hε hsub)

-- Non-vacuity and non-tautology sanity witnesses for `gridIndices` and `gridCover`.
example : ∃ (S : Set ℝ) (k₁ k₂ : ℤ), k₁ ∈ gridIndices 1 S ∧ k₂ ∉ gridIndices 1 S := by
  refine ⟨Set.Icc 0 (1 / 2), 0, 1, ?_, ?_⟩
  · exact mem_gridIndices.2 ⟨0, mem_gridCell.2 (by norm_num), by norm_num⟩
  · rintro ⟨x, hx_cell, hxS⟩
    rw [mem_gridCell] at hx_cell
    rw [Set.mem_Icc] at hxS
    norm_num at hx_cell hxS
    linarith

example : ∃ (S : Set ℝ) (y₁ y₂ : ℝ), y₁ ∈ gridCover 1 S ∧ y₂ ∉ gridCover 1 S := by
  refine ⟨Set.Icc 0 (1 / 2), 3 / 4, 2, ?_, ?_⟩
  · refine mem_gridCover.2 ⟨0, mem_gridIndices.2 ⟨0, mem_gridCell.2 (by norm_num), by norm_num⟩, ?_⟩
    rw [mem_gridCell]
    norm_num
  · intro hy
    obtain ⟨x, hxS, hdist⟩ := exists_mem_and_abs_sub_lt_of_mem_gridCover hy
    rw [Set.mem_Icc] at hxS
    rw [abs_lt] at hdist
    linarith

end PaperLib.Real
