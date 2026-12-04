/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Data.Fintype.Prod

import Mathlib.RingTheory.RootsOfUnity.Complex
import TauCeti.Algebra.Ring.GeomSum

/-!
# de Bruijn's Cyclotomic Coloring and Klarner–de Bruijn Brick Tilings

Formalization of axis-aligned tilings of an `M × N` integer rectangle `Fin M × Fin N` by `a × b`
bricks (with `90°` rotations allowed), proving de Bruijn's cyclotomic root-of-unity impossibility
theorem and the full Klarner–de Bruijn divisibility and nonnegative linear combination
characterization. All results are proved unconditionally under standard Lean axioms.

## Main definitions

- `PaperLib.Combinatorics.Tiling.Brick`: an axis-aligned `a × b` or `b × a` brick inside
  `Fin M × Fin N`, with dimensions `Brick.height`, `Brick.width`, covered cell set `Brick.cells`,
  brick-side swap `Brick.flip`, and grid transpose `Brick.transpose`.
- `PaperLib.Combinatorics.Tiling.IsBrickTiling`: predicate that a finite set of bricks forms a
  pairwise disjoint cover of `Fin M × Fin N`.
- `PaperLib.Combinatorics.Tiling.IsBrickTileable`: existence of a brick tiling of `Fin M × Fin N`
  by `a × b` bricks.

## Main results

- `PaperLib.Combinatorics.Tiling.Brick.card_cells`,
  `PaperLib.Combinatorics.Tiling.IsBrickTiling.card_mul_eq`,
  `PaperLib.Combinatorics.Tiling.mul_dvd_mul_of_isBrickTileable`: area formula and divisibility
  condition `a * b ∣ M * N` for brick tilings.
- `PaperLib.Combinatorics.Tiling.dvd_or_dvd_of_isBrickTileable`,
  `PaperLib.Combinatorics.Tiling.deBruijn_harmonicColoring_brickImpossibility`: de Bruijn's
  harmonic coloring divisibility and impossibility theorem (`a ∣ M ∨ a ∣ N` and `b ∣ M ∨ b ∣ N`).
- `PaperLib.Combinatorics.Tiling.exists_linear_comb_of_isBrickTileable`: boundary column-slice
  decomposition expressing `M = a * x + b * y` in `ℕ`.
- `PaperLib.Combinatorics.Tiling.isBrickTileable_iff`: full Klarner–de Bruijn characterization of
  brick-tileable rectangles for `1 ≤ a, b, M, N`, together with the concrete examples
  `PaperLib.Combinatorics.Tiling.isBrickTileable_two_three_six_five` and
  `PaperLib.Combinatorics.Tiling.not_isBrickTileable_two_three_five_five`.

## References

- N. G. de Bruijn, *Filling boxes with bricks*, Amer. Math. Monthly **76** (1969), no. 1, 37–40.
- D. A. Klarner, *Packing a rectangle with congruent $N$-ominoes*, J. Combin. Theory **7** (1969),
  no. 2, 107–115.
- S. Wagon, *Fourteen proofs of a result about tiling a rectangle*, Amer. Math. Monthly **94**
  (1987), no. 7, 601–617.
- S. W. Golomb, *Polyominoes: Puzzles, Patterns, Problems, and Packings*, 2nd ed., Princeton
  University Press, Princeton, NJ, 1994, ISBN 0-691-02444-8.

## Tags

brick tiling, rectangle tiling, de Bruijn, Klarner, harmonic coloring, roots of unity
-/

public section

namespace PaperLib.Combinatorics.Tiling

section DeBruijnBrickTiling

/-- An axis-aligned `a × b` or `b × a` brick inside the `M × N` grid `Fin M × Fin N`. -/
@[ext]
structure Brick (M N a b : ℕ) where
  /-- Top row coordinate of the brick. -/
  row : ℕ
  /-- Left column coordinate of the brick. -/
  col : ℕ
  /-- Orientation flag: `true` for `a × b` (height `a`, width `b`), `false` for `b × a`. -/
  horiz : Bool
  /-- Row bound ensuring the brick lies inside `Fin M × Fin N`. -/
  row_bound : row + (if horiz then a else b) ≤ M
  /-- Column bound ensuring the brick lies inside `Fin M × Fin N`. -/
  col_bound : col + (if horiz then b else a) ≤ N

instance {M N a b : ℕ} : DecidableEq (Brick M N a b) := fun B₁ B₂ ↦
  decidable_of_iff (B₁.row = B₂.row ∧ B₁.col = B₂.col ∧ B₁.horiz = B₂.horiz) Brick.ext_iff.symm

/-- Height of a brick. -/
def Brick.height {M N a b : ℕ} (B : Brick M N a b) : ℕ :=
  if B.horiz then a else b

/-- Width of a brick. -/
def Brick.width {M N a b : ℕ} (B : Brick M N a b) : ℕ :=
  if B.horiz then b else a

/-- Formula for `Brick.height` in terms of orientation. -/
theorem Brick.height_eq {M N a b : ℕ} (B : Brick M N a b) :
    B.height = if B.horiz then a else b := by
  unfold Brick.height
  rfl

/-- Formula for `Brick.width` in terms of orientation. -/
theorem Brick.width_eq {M N a b : ℕ} (B : Brick M N a b) :
    B.width = if B.horiz then b else a := by
  unfold Brick.width
  rfl

/-- Height of a horizontally oriented (`horiz = true`) brick. -/
@[simp]
theorem Brick.height_of_horiz {M N a b : ℕ} {B : Brick M N a b} (h : B.horiz = true) :
    B.height = a := by
  simp [Brick.height_eq, h]

/-- Height of a vertically oriented (`horiz = false`) brick. -/
@[simp]
theorem Brick.height_of_not_horiz {M N a b : ℕ} {B : Brick M N a b} (h : B.horiz = false) :
    B.height = b := by
  simp [Brick.height_eq, h]

/-- Width of a horizontally oriented (`horiz = true`) brick. -/
@[simp]
theorem Brick.width_of_horiz {M N a b : ℕ} {B : Brick M N a b} (h : B.horiz = true) :
    B.width = b := by
  simp [Brick.width_eq, h]

/-- Width of a vertically oriented (`horiz = false`) brick. -/
@[simp]
theorem Brick.width_of_not_horiz {M N a b : ℕ} {B : Brick M N a b} (h : B.horiz = false) :
    B.width = a := by
  simp [Brick.width_eq, h]

/-- A brick fits vertically inside the `M × N` grid. -/
theorem Brick.row_add_height_le {M N a b : ℕ} (B : Brick M N a b) :
    B.row + B.height ≤ M :=
  B.row_bound

/-- A brick fits horizontally inside the `M × N` grid. -/
theorem Brick.col_add_width_le {M N a b : ℕ} (B : Brick M N a b) :
    B.col + B.width ≤ N :=
  B.col_bound

/-- The area `height * width` of any `a × b` or `b × a` brick equals `a * b`. -/
@[simp]
theorem Brick.height_mul_width {M N a b : ℕ} (B : Brick M N a b) :
    B.height * B.width = a * b := by
  cases hh : B.horiz <;> simp [hh, mul_comm]

/-- The finite set of grid cells covered by a brick `B`. -/
def Brick.cells {M N a b : ℕ} (B : Brick M N a b) : Finset (Fin M × Fin N) :=
  Finset.univ.filter fun p ↦
    B.row ≤ p.1.1 ∧ p.1.1 < B.row + B.height ∧ B.col ≤ p.2.1 ∧ p.2.1 < B.col + B.width

/-- Membership characterization for the grid cells covered by a brick `B`. -/
theorem Brick.mem_cells {M N a b : ℕ} (B : Brick M N a b) (p : Fin M × Fin N) :
    p ∈ B.cells ↔
      B.row ≤ p.1.1 ∧ p.1.1 < B.row + B.height ∧ B.col ≤ p.2.1 ∧ p.2.1 < B.col + B.width := by
  simp only [Brick.cells, Finset.mem_filter, Finset.mem_univ, true_and]

private theorem sum_cells {M N a b : ℕ} {α : Type*} [AddCommMonoid α]
    (B : Brick M N a b) (f : ℕ → ℕ → α) :
    (∑ p ∈ B.cells, f p.1.1 p.2.1) =
      ∑ i ∈ Finset.range B.height, ∑ j ∈ Finset.range B.width, f (B.row + i) (B.col + j) := by
  rw [← Finset.sum_product']
  refine Finset.sum_bij (fun p _ ↦ (p.1.1 - B.row, p.2.1 - B.col))
    (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ heq ↦ ?_) (fun q hq ↦ ?_) (fun p hp ↦ ?_)
  · obtain ⟨h1, h2, h3, h4⟩ := (B.mem_cells p).mp hp
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩
  · obtain ⟨h1, _, h3, _⟩ := (B.mem_cells p₁).mp hp₁
    obtain ⟨h1', _, h3', _⟩ := (B.mem_cells p₂).mp hp₂
    have hq1 := congrArg Prod.fst heq
    have hq2 := congrArg Prod.snd heq
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  · obtain ⟨hq1, hq2⟩ := Finset.mem_product.mp hq
    have hr1 := Finset.mem_range.mp hq1
    have hc1 := Finset.mem_range.mp hq2
    have hrb := B.row_add_height_le
    have hcb := B.col_add_width_le
    refine ⟨(⟨B.row + q.1, by omega⟩, ⟨B.col + q.2, by omega⟩), ?_, ?_⟩
    · rw [B.mem_cells]
      dsimp only
      exact ⟨by omega, by omega, by omega, by omega⟩
    · dsimp only
      exact Prod.ext (by omega) (by omega)
  · obtain ⟨h1, _, h3, _⟩ := (B.mem_cells p).mp hp
    congr 1 <;> omega

/-- Every `a × b` or `b × a` brick covers exactly `a * b` cells. -/
@[simp]
theorem Brick.card_cells {M N a b : ℕ} (B : Brick M N a b) :
    B.cells.card = a * b := by
  have hsum := sum_cells B (fun _ _ ↦ (1 : ℕ))
  simp only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_range] at hsum
  rw [hsum, B.height_mul_width]

/-- Number of cells of a brick `B` lying in column `c`. -/
theorem Brick.card_cells_filter_col {M N a b : ℕ} (B : Brick M N a b) (c : Fin N) :
    (B.cells.filter fun p ↦ p.2 = c).card =
      if B.col ≤ c.1 ∧ c.1 < B.col + B.width then B.height else 0 := by
  have hfilt : (B.cells.filter fun p ↦ p.2 = c).card =
      ∑ p ∈ B.cells, if p.2.1 = c.1 then (1 : ℕ) else 0 := by
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    simp only [Fin.ext_iff]
  rw [hfilt, sum_cells B (fun _ c' ↦ if c' = c.1 then (1 : ℕ) else 0)]
  have hcol : (∑ j ∈ Finset.range B.width, if B.col + j = c.1 then (1 : ℕ) else 0) =
      if B.col ≤ c.1 ∧ c.1 < B.col + B.width then 1 else 0 := by
    split_ifs with hc
    · rw [Finset.sum_eq_single (c.1 - B.col)]
      · simp only [Nat.add_sub_of_le hc.1, ↓reduceIte]
      · intro j _ hne
        simp only [ite_eq_right_iff, one_ne_zero, imp_false]
        omega
      · intro hnot
        exfalso
        exact hnot (Finset.mem_range.mpr (by omega))
    · refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hj' := Finset.mem_range.mp hj
      simp only [ite_eq_right_iff, one_ne_zero, imp_false]
      omega
  simp only [hcol, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_ite, mul_one, mul_zero]

/-- Reinterpret a brick in `Brick M N a b` as a brick in `Brick M N b a` by flipping its
orientation flag while preserving its covered cells. -/
def Brick.flip {M N a b : ℕ} (B : Brick M N a b) : Brick M N b a where
  row := B.row
  col := B.col
  horiz := !B.horiz
  row_bound := by cases hh : B.horiz <;> simpa [hh] using B.row_bound
  col_bound := by cases hh : B.horiz <;> simpa [hh] using B.col_bound

/-- Flipping a brick twice returns the original brick. -/
@[simp]
theorem Brick.flip_flip {M N a b : ℕ} (B : Brick M N a b) : B.flip.flip = B := by
  ext <;> simp [Brick.flip]

/-- Flipping a brick preserves its height. -/
@[simp]
theorem Brick.height_flip {M N a b : ℕ} (B : Brick M N a b) : B.flip.height = B.height := by
  cases hh : B.horiz <;> simp [Brick.flip, hh]

/-- Flipping a brick preserves its width. -/
@[simp]
theorem Brick.width_flip {M N a b : ℕ} (B : Brick M N a b) : B.flip.width = B.width := by
  cases hh : B.horiz <;> simp [Brick.flip, hh]

/-- Flipping a brick preserves its covered cell set. -/
@[simp]
theorem Brick.cells_flip {M N a b : ℕ} (B : Brick M N a b) : B.flip.cells = B.cells := by
  ext p
  simp only [Brick.mem_cells, Brick.height_flip, Brick.width_flip]
  rfl

/-- Transpose a brick in `Fin M × Fin N` to a brick in `Fin N × Fin M` by swapping row and column
coordinates and flipping its orientation flag. -/
def Brick.transpose {M N a b : ℕ} (B : Brick M N a b) : Brick N M a b where
  row := B.col
  col := B.row
  horiz := !B.horiz
  row_bound := by cases hh : B.horiz <;> simpa [hh] using B.col_bound
  col_bound := by cases hh : B.horiz <;> simpa [hh] using B.row_bound

/-- Transposing a brick twice returns the original brick. -/
@[simp]
theorem Brick.transpose_transpose {M N a b : ℕ} (B : Brick M N a b) :
    B.transpose.transpose = B := by
  ext <;> simp [Brick.transpose]

/-- The height of a transposed brick equals the original brick's width. -/
@[simp]
theorem Brick.height_transpose {M N a b : ℕ} (B : Brick M N a b) :
    B.transpose.height = B.width := by
  cases hh : B.horiz <;> simp [Brick.transpose, hh]

/-- The width of a transposed brick equals the original brick's height. -/
@[simp]
theorem Brick.width_transpose {M N a b : ℕ} (B : Brick M N a b) :
    B.transpose.width = B.height := by
  cases hh : B.horiz <;> simp [Brick.transpose, hh]

/-- Membership in the cell set of a transposed brick corresponds to swapping coordinates. -/
theorem Brick.mem_cells_transpose {M N a b : ℕ} (B : Brick M N a b) (p : Fin N × Fin M) :
    p ∈ B.transpose.cells ↔ (p.2, p.1) ∈ B.cells := by
  rw [Brick.mem_cells, Brick.mem_cells, Brick.height_transpose, Brick.width_transpose]
  change B.col ≤ p.1.1 ∧ p.1.1 < B.col + B.width ∧ B.row ≤ p.2.1 ∧ p.2.1 < B.row + B.height ↔
    B.row ≤ p.2.1 ∧ p.2.1 < B.row + B.height ∧ B.col ≤ p.1.1 ∧ p.1.1 < B.col + B.width
  tauto

/-- A finite collection `T` of bricks forms a tiling of `Fin M × Fin N` if their cell sets are
pairwise disjoint and cover `Fin M × Fin N`. -/
def IsBrickTiling (M N a b : ℕ) (T : Finset (Brick M N a b)) : Prop :=
  (T : Set (Brick M N a b)).PairwiseDisjoint Brick.cells ∧ T.biUnion Brick.cells = Finset.univ

/-- Characterization of `IsBrickTiling` by pairwise disjointness and full coverage. -/
theorem isBrickTiling_iff (M N a b : ℕ) (T : Finset (Brick M N a b)) :
    IsBrickTiling M N a b T ↔
      (T : Set (Brick M N a b)).PairwiseDisjoint Brick.cells ∧
        T.biUnion Brick.cells = Finset.univ :=
  Iff.rfl

/-- The bricks in a brick tiling have pairwise disjoint cell sets. -/
theorem IsBrickTiling.pairwiseDisjoint {M N a b : ℕ} {T : Finset (Brick M N a b)}
    (hT : IsBrickTiling M N a b T) :
    (T : Set (Brick M N a b)).PairwiseDisjoint Brick.cells :=
  hT.1

/-- The bricks in a brick tiling cover the entire `M × N` grid. -/
theorem IsBrickTiling.biUnion_cells {M N a b : ℕ} {T : Finset (Brick M N a b)}
    (hT : IsBrickTiling M N a b T) :
    T.biUnion Brick.cells = Finset.univ :=
  hT.2

/-- Area identity for a brick tiling: the number of bricks times `a * b` equals `M * N`. -/
theorem IsBrickTiling.card_mul_eq {M N a b : ℕ} {T : Finset (Brick M N a b)}
    (hT : IsBrickTiling M N a b T) :
    T.card * (a * b) = M * N := by
  have hcard : (T.biUnion Brick.cells).card = M * N := by
    rw [hT.biUnion_cells, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  rw [Finset.card_biUnion hT.pairwiseDisjoint] at hcard
  simpa only [Brick.card_cells, Finset.sum_const, smul_eq_mul] using hcard

/-- An `M × N` rectangle is tileable by `a × b` bricks (with `90°` rotations allowed). -/
def IsBrickTileable (a b M N : ℕ) : Prop :=
  ∃ T : Finset (Brick M N a b), IsBrickTiling M N a b T

/-- Characterization of `IsBrickTileable` as the existence of a valid brick tiling. -/
theorem isBrickTileable_iff_exists (a b M N : ℕ) :
    IsBrickTileable a b M N ↔ ∃ T : Finset (Brick M N a b), IsBrickTiling M N a b T :=
  Iff.rfl

/-- Necessary area divisibility condition: if `a × b` bricks tile an `M × N` rectangle, then
`a * b ∣ M * N`. -/
theorem mul_dvd_mul_of_isBrickTileable {a b M N : ℕ} (h : IsBrickTileable a b M N) :
    a * b ∣ M * N := by
  obtain ⟨T, hT⟩ := h
  exact ⟨T.card, by rw [← hT.card_mul_eq, mul_comm]⟩

/-- Symmetry of brick tileability in the brick dimensions `(a, b)`. -/
theorem IsBrickTileable.symm_brick {a b M N : ℕ} (h : IsBrickTileable a b M N) :
    IsBrickTileable b a M N := by
  obtain ⟨T, hT⟩ := h
  refine ⟨T.image Brick.flip, (isBrickTiling_iff M N b a _).mpr ⟨fun x hx y hy hne ↦ ?_, ?_⟩⟩
  · obtain ⟨B₁, hB₁, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨B₂, hB₂, rfl⟩ := Finset.mem_image.mp hy
    change Disjoint B₁.flip.cells B₂.flip.cells
    rw [Brick.cells_flip, Brick.cells_flip]
    exact hT.pairwiseDisjoint hB₁ hB₂ fun h' ↦ hne (congrArg Brick.flip h')
  · ext p
    simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, iff_true]
    have hp : p ∈ T.biUnion Brick.cells := hT.biUnion_cells ▸ Finset.mem_univ p
    obtain ⟨B, hB, hBp⟩ := Finset.mem_biUnion.mp hp
    exact ⟨B.flip, ⟨B, hB, rfl⟩, B.cells_flip.symm ▸ hBp⟩

/-- Symmetry of brick tileability under transposing the rectangle `(M, N) ↦ (N, M)`. -/
theorem IsBrickTileable.transpose {a b M N : ℕ} (h : IsBrickTileable a b M N) :
    IsBrickTileable a b N M := by
  obtain ⟨T, hT⟩ := h
  refine ⟨T.image Brick.transpose, (isBrickTiling_iff N M a b _).mpr ⟨fun x hx y hy hne ↦ ?_, ?_⟩⟩
  · obtain ⟨B₁, hB₁, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨B₂, hB₂, rfl⟩ := Finset.mem_image.mp hy
    change Disjoint B₁.transpose.cells B₂.transpose.cells
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    exact Finset.disjoint_left.mp
      (hT.pairwiseDisjoint hB₁ hB₂ fun h' ↦ hne (congrArg Brick.transpose h'))
      ((B₁.mem_cells_transpose p).mp hp₁) ((B₂.mem_cells_transpose p).mp hp₂)
  · ext p
    simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, iff_true]
    have hm : (p.2, p.1) ∈ T.biUnion Brick.cells := hT.biUnion_cells ▸ Finset.mem_univ _
    obtain ⟨B, hB, hBp⟩ := Finset.mem_biUnion.mp hm
    exact ⟨B.transpose, ⟨B, hB, rfl⟩, (B.mem_cells_transpose p).mpr hBp⟩

private theorem sum_pow_cells {M N a b : ℕ} {R : Type*} [CommSemiring R]
    (B : Brick M N a b) (ζ : R) :
    (∑ p ∈ B.cells, ζ ^ (p.1.1 + p.2.1)) =
      ζ ^ (B.row + B.col) * (∑ i ∈ Finset.range B.height, ζ ^ i) *
        (∑ j ∈ Finset.range B.width, ζ ^ j) := by
  rw [sum_cells B (fun r c ↦ ζ ^ (r + c))]
  calc ∑ i ∈ Finset.range B.height, ∑ j ∈ Finset.range B.width,
        ζ ^ (B.row + i + (B.col + j))
      = ∑ i ∈ Finset.range B.height, ∑ j ∈ Finset.range B.width,
          (ζ ^ (B.row + B.col) * ζ ^ i) * ζ ^ j := by
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← pow_add, ← pow_add]
        congr 1
        omega
    _ = ∑ i ∈ Finset.range B.height,
          (ζ ^ (B.row + B.col) * ζ ^ i) * ∑ j ∈ Finset.range B.width, ζ ^ j :=
        Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm
    _ = (∑ i ∈ Finset.range B.height, ζ ^ (B.row + B.col) * ζ ^ i) *
          ∑ j ∈ Finset.range B.width, ζ ^ j := (Finset.sum_mul _ _ _).symm
    _ = ζ ^ (B.row + B.col) * (∑ i ∈ Finset.range B.height, ζ ^ i) *
          ∑ j ∈ Finset.range B.width, ζ ^ j := by
        rw [← Finset.mul_sum]

/-- **de Bruijn's Harmonic Coloring Divisibility Lemma**: if `1 ≤ a` and an `M × N` rectangle can
be tiled by `a × b` bricks, then `a` divides `M` or `N`. -/
theorem dvd_or_dvd_of_isBrickTileable {a b M N : ℕ} (ha : 1 ≤ a)
    (ht : IsBrickTileable a b M N) : a ∣ M ∨ a ∣ N := by
  rcases eq_or_lt_of_le ha with rfl | ha2
  · exact Or.inl (one_dvd M)
  obtain ⟨T, hT⟩ := ht
  -- Step 1: Take a primitive `a`-th root of unity `ζ = exp(2πi / a)` in `ℂ`.
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (a : ℂ))
  have hζ : IsPrimitiveRoot ζ a := Complex.isPrimitiveRoot_exp a (by omega)
  have hsum_zero_iff : ∀ k : ℕ, (∑ i ∈ Finset.range k, ζ ^ i) = 0 ↔ a ∣ k := fun k ↦
    (TauCeti.geom_sum_eq_zero_iff_pow_eq_one (hζ.ne_one ha2) k).trans (hζ.pow_eq_one_iff_dvd k)
  -- Step 2: Every brick has zero harmonic weight sum since one of its sides equals `a`.
  have hbrick_sum : ∀ B : Brick M N a b, (∑ p ∈ B.cells, ζ ^ (p.1.1 + p.2.1)) = 0 := fun B ↦ by
    rw [sum_pow_cells]
    cases hh : B.horiz
    · rw [B.width_of_not_horiz hh, (hsum_zero_iff a).mpr dvd_rfl, mul_zero]
    · rw [B.height_of_horiz hh, (hsum_zero_iff a).mpr dvd_rfl, mul_zero, zero_mul]
  -- Step 3: Summing over the tiling factors the total rectangle weight into row and column sums.
  have htot0 : (∑ p : Fin M × Fin N, ζ ^ (p.1.1 + p.2.1)) = 0 := by
    rw [← hT.biUnion_cells, Finset.sum_biUnion hT.pairwiseDisjoint]
    exact Finset.sum_eq_zero fun B _ ↦ hbrick_sum B
  have hprod : (∑ p : Fin M × Fin N, ζ ^ (p.1.1 + p.2.1)) =
      (∑ r ∈ Finset.range M, ζ ^ r) * (∑ c ∈ Finset.range N, ζ ^ c) := by
    rw [Fintype.sum_prod_type]
    simp_rw [pow_add, ← Finset.mul_sum, ← Finset.sum_mul, Fin.sum_univ_eq_sum_range]
  rw [hprod] at htot0
  rcases mul_eq_zero.mp htot0 with hM | hN
  · exact Or.inl ((hsum_zero_iff M).mp hM)
  · exact Or.inr ((hsum_zero_iff N).mp hN)

/-- **de Bruijn's Harmonic Coloring Theorem**: if an `M × N` rectangle can be tiled by `a × b`
bricks (`1 ≤ a, b`), then `a` divides `M` or `N`, and `b` divides `M` or `N`. -/
theorem deBruijn_harmonicColoring_brickImpossibility {a b M N : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (h : ¬ (a ∣ M ∨ a ∣ N) ∨ ¬ (b ∣ M ∨ b ∣ N)) : ¬ IsBrickTileable a b M N := fun ht ↦
  h.elim (fun h1 ↦ h1 (dvd_or_dvd_of_isBrickTileable ha ht))
    (fun h2 ↦ h2 (dvd_or_dvd_of_isBrickTileable hb ht.symm_brick))

/-- An `(a * p) × (b * q)` rectangle can always be tiled directly by a `p × q` grid of horizontal
`a × b` bricks (for `1 ≤ a, b`). -/
theorem isBrickTileable_mul {a b p q : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    IsBrickTileable a b (a * p) (b * q) := by
  let mkB : Fin p × Fin q → Brick (a * p) (b * q) a b := fun ⟨i, j⟩ ↦
    ⟨a * i.1, b * j.1, true, by
      simp only [↓reduceIte]
      calc a * i.1 + a = a * (i.1 + 1) := by ring
        _ ≤ a * p := Nat.mul_le_mul_left a i.2,
     by
      simp only [↓reduceIte]
      calc b * j.1 + b = b * (j.1 + 1) := by ring
        _ ≤ b * q := Nat.mul_le_mul_left b j.2⟩
  refine ⟨Finset.univ.image mkB, (isBrickTiling_iff (a * p) (b * q) a b _).mpr
    ⟨fun x hx y hy hne ↦ ?_, ?_⟩⟩
  · obtain ⟨⟨i₁, j₁⟩, _, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨⟨i₂, j₂⟩, _, rfl⟩ := Finset.mem_image.mp hy
    change Disjoint (mkB (i₁, j₁)).cells (mkB (i₂, j₂)).cells
    rw [Finset.disjoint_left]
    intro z hz₁ hz₂
    obtain ⟨h1, h2, h3, h4⟩ := (Brick.mem_cells _ z).mp hz₁
    obtain ⟨h1', h2', h3', h4'⟩ := (Brick.mem_cells _ z).mp hz₂
    simp only [mkB, Brick.height_eq, Brick.width_eq, ↓reduceIte] at h1 h2 h3 h4 h1' h2' h3' h4'
    have hi : i₁ = i₂ := Fin.ext (by nlinarith)
    have hj : j₁ = j₂ := Fin.ext (by nlinarith)
    exact hne (by subst hi; subst hj; rfl)
  · ext ⟨r, c⟩
    simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and, iff_true]
    have hr_div : r.1 / a < p :=
      (Nat.div_lt_iff_lt_mul (by omega)).mpr (by have := r.2; nlinarith)
    have hc_div : c.1 / b < q :=
      (Nat.div_lt_iff_lt_mul (by omega)).mpr (by have := c.2; nlinarith)
    refine ⟨mkB (⟨r.1 / a, hr_div⟩, ⟨c.1 / b, hc_div⟩),
      ⟨(⟨r.1 / a, hr_div⟩, ⟨c.1 / b, hc_div⟩), rfl⟩, ?_⟩
    rw [Brick.mem_cells]
    simp only [mkB, Brick.height_eq, Brick.width_eq, ↓reduceIte]
    have hr := Nat.div_add_mod r.1 a
    have hr' := Nat.mod_lt r.1 (by omega : 0 < a)
    have hc := Nat.div_add_mod c.1 b
    have hc' := Nat.mod_lt c.1 (by omega : 0 < b)
    omega

/-- Side-by-side concatenation of two brick tilings of `M × N₁` and `M × N₂` into a tiling of
`M × (N₁ + N₂)`. -/
theorem IsBrickTileable.add_right {a b M N₁ N₂ : ℕ}
    (h₁ : IsBrickTileable a b M N₁) (h₂ : IsBrickTileable a b M N₂) :
    IsBrickTileable a b M (N₁ + N₂) := by
  obtain ⟨T₁, hT₁⟩ := h₁
  obtain ⟨T₂, hT₂⟩ := h₂
  let emb₁ : Brick M N₁ a b → Brick M (N₁ + N₂) a b := fun B ↦
    ⟨B.row, B.col, B.horiz, B.row_bound, le_trans B.col_bound (Nat.le_add_right _ _)⟩
  let emb₂ : Brick M N₂ a b → Brick M (N₁ + N₂) a b := fun B ↦
    ⟨B.row, N₁ + B.col, B.horiz, B.row_bound, by have := B.col_bound; omega⟩
  refine ⟨T₁.image emb₁ ∪ T₂.image emb₂,
    (isBrickTiling_iff M (N₁ + N₂) a b _).mpr ⟨fun x hx y hy hne ↦ ?_, ?_⟩⟩
  · change Disjoint x.cells y.cells
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe, Finset.mem_image] at hx hy
    rcases hx with ⟨B₁, hB₁, rfl⟩ | ⟨B₁, hB₁, rfl⟩ <;>
      rcases hy with ⟨B₂, hB₂, rfl⟩ | ⟨B₂, hB₂, rfl⟩
    · have hne' : B₁ ≠ B₂ := fun h ↦ hne (congrArg emb₁ h)
      obtain ⟨r1, r2, c1, c2⟩ := (Brick.mem_cells (emb₁ B₁) p).mp hp₁
      obtain ⟨r1', r2', c1', c2'⟩ := (Brick.mem_cells (emb₁ B₂) p).mp hp₂
      have hc : p.2.1 < N₁ := lt_of_lt_of_le c2 B₁.col_add_width_le
      exact Finset.disjoint_left.mp (hT₁.pairwiseDisjoint hB₁ hB₂ hne')
        ((B₁.mem_cells (p.1, ⟨p.2.1, hc⟩)).mpr ⟨r1, r2, c1, c2⟩)
        ((B₂.mem_cells (p.1, ⟨p.2.1, hc⟩)).mpr ⟨r1', r2', c1', c2'⟩)
    · obtain ⟨_, _, _, c2⟩ := (Brick.mem_cells (emb₁ B₁) p).mp hp₁
      obtain ⟨_, _, c1', _⟩ := (Brick.mem_cells (emb₂ B₂) p).mp hp₂
      have hcb := B₁.col_add_width_le
      simp only [emb₁, emb₂, Brick.width_eq] at c2 c1' hcb
      omega
    · obtain ⟨_, _, c1, _⟩ := (Brick.mem_cells (emb₂ B₁) p).mp hp₁
      obtain ⟨_, _, _, c2'⟩ := (Brick.mem_cells (emb₁ B₂) p).mp hp₂
      have hcb := B₂.col_add_width_le
      simp only [emb₁, emb₂, Brick.width_eq] at c1 c2' hcb
      omega
    · have hne' : B₁ ≠ B₂ := fun h ↦ hne (congrArg emb₂ h)
      obtain ⟨r1, r2, c1, c2⟩ := (Brick.mem_cells (emb₂ B₁) p).mp hp₁
      obtain ⟨r1', r2', c1', c2'⟩ := (Brick.mem_cells (emb₂ B₂) p).mp hp₂
      have hcb := B₁.col_add_width_le
      have hc : p.2.1 - N₁ < N₂ := by
        simp only [emb₂, Brick.width_eq] at c1 c2 hcb
        omega
      let q : Fin M × Fin N₂ := (p.1, ⟨p.2.1 - N₁, hc⟩)
      have hq₁ : q ∈ B₁.cells := by
        rw [B₁.mem_cells]
        simp only [q, emb₂, Brick.height_eq, Brick.width_eq] at r1 r2 c1 c2 ⊢
        exact ⟨r1, r2, by omega, by omega⟩
      have hq₂ : q ∈ B₂.cells := by
        rw [B₂.mem_cells]
        simp only [q, emb₂, Brick.height_eq, Brick.width_eq] at r1' r2' c1' c2' ⊢
        exact ⟨r1', r2', by omega, by omega⟩
      exact Finset.disjoint_left.mp (hT₂.pairwiseDisjoint hB₁ hB₂ hne') hq₁ hq₂
  · ext ⟨r, c⟩
    simp only [Finset.mem_biUnion, Finset.mem_union, Finset.mem_image, Finset.mem_univ, iff_true]
    by_cases hc : c.1 < N₁
    · have hm₁ : (r, (⟨c.1, hc⟩ : Fin N₁)) ∈ T₁.biUnion Brick.cells :=
        hT₁.biUnion_cells ▸ Finset.mem_univ (r, (⟨c.1, hc⟩ : Fin N₁))
      obtain ⟨B, hB, hBp⟩ := Finset.mem_biUnion.mp hm₁
      obtain ⟨r1, r2, c1, c2⟩ := (B.mem_cells _).mp hBp
      exact ⟨emb₁ B, Or.inl ⟨B, hB, rfl⟩, (Brick.mem_cells _ _).mpr ⟨r1, r2, c1, c2⟩⟩
    · have hm₂ : (r, (⟨c.1 - N₁, by omega⟩ : Fin N₂)) ∈ T₂.biUnion Brick.cells :=
        hT₂.biUnion_cells ▸ Finset.mem_univ (r, (⟨c.1 - N₁, by omega⟩ : Fin N₂))
      obtain ⟨B, hB, hBp⟩ := Finset.mem_biUnion.mp hm₂
      obtain ⟨r1, r2, c1, c2⟩ := (B.mem_cells _).mp hBp
      refine ⟨emb₂ B, Or.inr ⟨B, hB, rfl⟩, (Brick.mem_cells _ _).mpr ?_⟩
      simp only [emb₂, Brick.height_eq, Brick.width_eq] at r1 r2 c1 c2 ⊢
      exact ⟨r1, r2, by omega, by omega⟩

/-- Vertical concatenation of two brick tilings of `M₁ × N` and `M₂ × N` into a tiling of
`(M₁ + M₂) × N`. -/
theorem IsBrickTileable.add_bottom {a b M₁ M₂ N : ℕ}
    (h₁ : IsBrickTileable a b M₁ N) (h₂ : IsBrickTileable a b M₂ N) :
    IsBrickTileable a b (M₁ + M₂) N :=
  (h₁.transpose.add_right h₂.transpose).transpose

/-- Boundary column-slice decomposition: if `1 ≤ N` and an `M × N` rectangle is tileable by
`a × b` bricks, then `M` is a nonnegative integer linear combination `a * x + b * y`. -/
theorem exists_linear_comb_of_isBrickTileable {a b M N : ℕ} (hN : 1 ≤ N)
    (ht : IsBrickTileable a b M N) : ∃ x y : ℕ, M = a * x + b * y := by
  obtain ⟨T, hT⟩ := ht
  let c0 : Fin N := ⟨0, by omega⟩
  let col0 : Finset (Fin M × Fin N) := Finset.univ.filter fun p ↦ p.2 = c0
  have hcol0_card : col0.card = M := by
    have heq : col0 = Finset.univ.image (fun r : Fin M ↦ (r, c0)) := by
      ext ⟨r, c⟩
      simp [col0, eq_comm]
    rw [heq, Finset.card_image_of_injective _ fun _ _ h ↦ (Prod.mk.inj h).1, Finset.card_univ,
      Fintype.card_fin]
  have hpart : col0 = T.biUnion (fun B ↦ B.cells.filter fun p ↦ p.2 = c0) := by
    ext p
    simp only [col0, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
    exact ⟨fun h ↦ let ⟨B, hB, hBp⟩ := Finset.mem_biUnion.mp (hT.biUnion_cells ▸ Finset.mem_univ p)
      ⟨B, hB, hBp, h⟩, fun ⟨_, _, _, h⟩ ↦ h⟩
  have hdisj' : (T : Set (Brick M N a b)).PairwiseDisjoint
      (fun B ↦ B.cells.filter fun p ↦ p.2 = c0) := fun B₁ hB₁ B₂ hB₂ hne ↦
    Finset.disjoint_filter_filter (hT.pairwiseDisjoint hB₁ hB₂ hne)
  have hslice : ∀ B : Brick M N a b,
      (B.cells.filter fun p ↦ p.2 = c0).card =
        if B.col = 0 ∧ 0 < B.width then B.height else 0 := fun B ↦ by
    rw [B.card_cells_filter_col c0]
    congr 1
    simp only [c0, Nat.le_zero, eq_iff_iff]
    omega
  let Th := T.filter fun B ↦ B.col = 0 ∧ 0 < B.width ∧ B.horiz = true
  let Tv := T.filter fun B ↦ B.col = 0 ∧ 0 < B.width ∧ B.horiz = false
  refine ⟨Th.card, Tv.card, ?_⟩
  have hsplit : (∑ B ∈ T, (B.cells.filter fun p ↦ p.2 = c0).card) =
      (∑ B ∈ Th, a) + (∑ B ∈ Tv, b) := by
    rw [← Finset.sum_filter_add_sum_filter_not T (fun B ↦ B.col = 0 ∧ 0 < B.width)]
    have hz : (∑ B ∈ T.filter (fun B ↦ ¬ (B.col = 0 ∧ 0 < B.width)),
        (B.cells.filter fun p ↦ p.2 = c0).card) = 0 :=
      Finset.sum_eq_zero fun B hB ↦ by
        rw [hslice B]
        exact ite_eq_right_iff.mpr fun h ↦ ((Finset.mem_filter.mp hB).2 h).elim
    rw [hz, add_zero]
    have hu : T.filter (fun B ↦ B.col = 0 ∧ 0 < B.width) = Th ∪ Tv := by
      ext B
      simp only [Th, Tv, Finset.mem_union, Finset.mem_filter]
      cases B.horiz <;> tauto
    rw [hu, Finset.sum_union (Finset.disjoint_filter.mpr fun _ _ h₁ h₂ ↦ by simp [h₁.2.2] at h₂)]
    congr 1
    · refine Finset.sum_congr rfl fun B hB ↦ ?_
      obtain ⟨_, hc0, hw, hh⟩ := Finset.mem_filter.mp hB
      rw [hslice, ite_eq_left_iff.mpr fun h ↦ (h ⟨hc0, hw⟩).elim, B.height_of_horiz hh]
    · refine Finset.sum_congr rfl fun B hB ↦ ?_
      obtain ⟨_, hc0, hw, hh⟩ := Finset.mem_filter.mp hB
      rw [hslice, ite_eq_left_iff.mpr fun h ↦ (h ⟨hc0, hw⟩).elim, B.height_of_not_horiz hh]
  calc M = col0.card := hcol0_card.symm
    _ = ∑ B ∈ T, (B.cells.filter fun p ↦ p.2 = c0).card := by
        rw [hpart, Finset.card_biUnion hdisj']
    _ = (∑ B ∈ Th, a) + (∑ B ∈ Tv, b) := hsplit
    _ = a * Th.card + b * Tv.card := by simp [mul_comm]

/-- **Klarner–de Bruijn Characterization of Brick-Tileable Rectangles**: for `1 ≤ a, b, M, N`,
an `M × N` rectangle is tileable by `a × b` bricks iff both `a` and `b` divide at least one side
and each side is a non-negative integer combination of `a` and `b`. -/
theorem isBrickTileable_iff {a b M N : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hM : 1 ≤ M) (hN : 1 ≤ N) :
    IsBrickTileable a b M N ↔
      (a ∣ M ∨ a ∣ N) ∧ (b ∣ M ∨ b ∣ N) ∧
      (∃ x y : ℕ, M = a * x + b * y) ∧ (∃ u v : ℕ, N = a * u + b * v) := by
  refine ⟨fun ht ↦ ⟨dvd_or_dvd_of_isBrickTileable ha ht,
    dvd_or_dvd_of_isBrickTileable hb ht.symm_brick,
    exists_linear_comb_of_isBrickTileable hN ht,
    exists_linear_comb_of_isBrickTileable hM ht.transpose⟩, ?_⟩
  rintro ⟨haD, hbD, ⟨x, y, hMx⟩, ⟨u, v, hNu⟩⟩
  rcases haD with ⟨p, rfl⟩ | ⟨p, rfl⟩ <;> rcases hbD with ⟨q, hq⟩ | ⟨q, hq⟩
  · rw [hNu]
    have h₁ : IsBrickTileable a b (a * p) (a * u) := by
      rw [hq]
      exact (isBrickTileable_mul hb ha).symm_brick
    exact h₁.add_right (isBrickTileable_mul ha hb)
  · rw [hq]
    exact isBrickTileable_mul ha hb
  · rw [hq]
    exact (isBrickTileable_mul hb ha).symm_brick
  · rw [hMx]
    have h₁ : IsBrickTileable a b (a * x) (a * p) := by
      rw [hq]
      exact isBrickTileable_mul ha hb
    have h₂ : IsBrickTileable a b (b * y) (a * p) := (isBrickTileable_mul hb ha).symm_brick
    exact h₁.add_bottom h₂

/-- A `6 × 5` rectangle is tileable by `2 × 3` bricks. -/
theorem isBrickTileable_two_three_six_five : IsBrickTileable 2 3 6 5 :=
  (isBrickTileable_iff (by decide) (by decide) (by decide) (by decide)).mpr
    ⟨Or.inl ⟨3, rfl⟩, Or.inl ⟨2, rfl⟩, ⟨3, 0, rfl⟩, ⟨1, 1, rfl⟩⟩

/-- A `5 × 5` rectangle cannot be tiled by `2 × 3` bricks. -/
theorem not_isBrickTileable_two_three_five_five : ¬ IsBrickTileable 2 3 5 5 :=
  deBruijn_harmonicColoring_brickImpossibility (by decide) (by decide) (Or.inl (by decide))

end DeBruijnBrickTiling

end PaperLib.Combinatorics.Tiling

end
