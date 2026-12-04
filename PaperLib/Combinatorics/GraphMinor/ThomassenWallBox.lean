/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.GraphMinor.ThomassenOctGrid
public import Mathlib.GroupTheory.Perm.Fin

/-!
# Box Regions on a Brick Half-Wall

This module defines axis-aligned grid boxes `B = [xL, xR] × [yB, yT]` strictly inside the octant
`y < x` of a subdivided brick half-wall `W : SimpleGraph.BrickWall G`, together with their boundary
decomposition, disjointness, cardinality, connectivity, and radial-path linkage properties. All
results are proved under standard Lean axioms.

## Main definitions

* `PaperLib.SimpleGraph.BoxSpec`, `PaperLib.SimpleGraph.BoxSpec.centered`: axis-aligned grid box
  specifications with `xL < xR`, `yB < yT`, and `yT < xL`, and concentric boxes of radius `t ≥ 1`.
* `PaperLib.SimpleGraph.BrickWall.boxSideB`, `PaperLib.SimpleGraph.BrickWall.boxSideR`,
  `PaperLib.SimpleGraph.BrickWall.boxSideT`, `PaperLib.SimpleGraph.BrickWall.boxSideL`,
  `PaperLib.SimpleGraph.BrickWall.boxSide`: the four cyclic boundary sides (`0 ↦ B`, `1 ↦ R`,
  `2 ↦ T`, `3 ↦ L`).
* `PaperLib.SimpleGraph.BrickWall.boxCycle`, `PaperLib.SimpleGraph.BrickWall.boxInt`,
  `PaperLib.SimpleGraph.BrickWall.boxExt`: boundary cycle, strict interior, and octant exterior.

## Main results

* `PaperLib.SimpleGraph.BrickWall.boxSide_pairwise_disjoint`,
  `PaperLib.SimpleGraph.BrickWall.boxInt_disjoint_boxCycle`: pairwise disjointness of the four
  boundary sides and disjointness of strict interior and boundary cycle.
* `PaperLib.SimpleGraph.BrickWall.boxCycle_centered_subset_boxInt`,
  `PaperLib.SimpleGraph.BrickWall.boxCycle_centered_disjoint`,
  `PaperLib.SimpleGraph.BrickWall.boxInt_centered_mono`: nesting, disjointness, and monotonicity
  for concentric boxes.
* `PaperLib.SimpleGraph.BrickWall.sub_le_encard_boxCycle`: general cardinality lower bound
  `((B.xR - B.xL : ℕ) : ℕ∞) ≤ (BrickWall.boxCycle W B).encard`.
* `PaperLib.SimpleGraph.BrickWall.boxSide_connected`,
  `PaperLib.SimpleGraph.BrickWall.boxSide_adj_next`,
  `PaperLib.SimpleGraph.BrickWall.boxCycle_connected`,
  `PaperLib.SimpleGraph.BrickWall.boxInt_connected`: connectivity of sides, boundary cycle, and
  nonempty strict interior (`B.xL + 2 ≤ B.xR`, `B.yB + 2 ≤ B.yT`).
* `PaperLib.SimpleGraph.BrickWall.exists_three_radial_paths`: three pairwise vertex-disjoint
  radial paths between concentric boxes (`2 ≤ t₁ < t₂`).

## References

* Carsten Thomassen, *The Hadwiger number of infinite vertex-transitive graphs*,
  Combinatorica **12** (1992), no. 4, 481–491. DOI: `10.1007/bf01305240`.
* Neil Robertson, Paul Seymour, and Robin Thomas, *Excluding infinite clique minors*,
  Memoirs of the American Mathematical Society **118** (1996), no. 566.
  DOI: `10.1090/memo/0566`.
* Wolfgang Woess, *Random Walks on Infinite Graphs and Groups*,
  Cambridge University Press, 2000. DOI: `10.1017/cbo9780511470967`.
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

universe u

section BoxRegions

variable {V : Type u} {G : SimpleGraph V}

/-- Specification of a grid box `[xL, xR] × [yB, yT]` strictly inside the octant `y < x`. -/
structure BoxSpec where
  /-- Left column coordinate of the box. -/
  xL : ℕ
  /-- Right column coordinate of the box. -/
  xR : ℕ
  /-- Bottom row coordinate of the box. -/
  yB : ℕ
  /-- Top row coordinate of the box. -/
  yT : ℕ
  /-- Nonempty horizontal span: `xL < xR`. -/
  hwidth : xL < xR
  /-- Nonempty vertical span: `yB < yT`. -/
  hheight : yB < yT
  /-- Octant containment: the box lies strictly below the diagonal `y = x`. -/
  hoct : yT < xL

/-- Concentric box of radius `t ≥ 1` centered at `(xc, yc)` (`t ≤ yc`, `yc + t < xc - t`). -/
@[expose, simps]
def BoxSpec.centered (xc yc t : ℕ) (ht : 1 ≤ t) (hy : t ≤ yc) (hoct : yc + t < xc - t) :
    BoxSpec where
  xL := xc - t
  xR := xc + t
  yB := yc - t
  yT := yc + t
  hwidth := by omega
  hheight := by omega
  hoct := hoct

/-- Bottom side (`0`) of `boxCycle W B`: `[uUp xL yB, uUp xR yB)` on `W.ray yB`. -/
@[expose] def BrickWall.boxSideB (W : BrickWall G) (B : BoxSpec) : Set V :=
  (W.ray B.yB).1 '' Set.Ico (W.uUp B.xL B.yB) (W.uUp B.xR B.yB)

/-- Right side (`1`) of `boxCycle W B`: `(ray yB)(uUp xR yB)`, `node xR y` for `yB < y < yT`, and
`vertInt xR y` for `yB ≤ y < yT`. -/
@[expose] def BrickWall.boxSideR (W : BrickWall G) (B : BoxSpec) : Set V :=
  {(W.ray B.yB).1 (W.uUp B.xR B.yB)} ∪
    (⋃ y ∈ Set.Ioo B.yB B.yT, W.node B.xR y) ∪
    (⋃ y : ℕ, ⋃ (_ : B.yB ≤ y ∧ y < B.yT),
      W.vertInt B.xR y (by have := B.hwidth; have := B.hoct; omega))

/-- Top side (`2`) of `boxCycle W B`: `(uDown xL yT, uDown xR yT]` on `W.ray yT`. -/
@[expose] def BrickWall.boxSideT (W : BrickWall G) (B : BoxSpec) : Set V :=
  (W.ray B.yT).1 '' Set.Ioc (W.uDown B.xL B.yT) (W.uDown B.xR B.yT)

/-- Left side (`3`) of `boxCycle W B`: `(ray yT)(uDown xL yT)`, `node xL y` for `yB < y < yT`, and
`vertInt xL y` for `yB ≤ y < yT`. -/
@[expose] def BrickWall.boxSideL (W : BrickWall G) (B : BoxSpec) : Set V :=
  {(W.ray B.yT).1 (W.uDown B.xL B.yT)} ∪
    (⋃ y ∈ Set.Ioo B.yB B.yT, W.node B.xL y) ∪
    (⋃ y : ℕ, ⋃ (_ : B.yB ≤ y ∧ y < B.yT), W.vertInt B.xL y (by have := B.hoct; omega))

/-- The 4 cyclic boundary sides of `B`: `0 ↦ B`, `1 ↦ R`, `2 ↦ T`, `3 ↦ L`. -/
@[expose] def BrickWall.boxSide (W : BrickWall G) (B : BoxSpec) : Fin 4 → Set V
  | ⟨0, _⟩ => BrickWall.boxSideB W B
  | ⟨1, _⟩ => BrickWall.boxSideR W B
  | ⟨2, _⟩ => BrickWall.boxSideT W B
  | ⟨3, _⟩ => BrickWall.boxSideL W B

/-- The full boundary cycle vertex set of box `B`. -/
@[expose] def BrickWall.boxCycle (W : BrickWall G) (B : BoxSpec) : Set V :=
  BrickWall.boxSideB W B ∪ BrickWall.boxSideR W B ∪ BrickWall.boxSideT W B ∪ BrickWall.boxSideL W B

/-- The strict interior of box `B` in `W.octVerts`. -/
@[expose] def BrickWall.boxInt (W : BrickWall G) (B : BoxSpec) : Set V :=
  (⋃ y ∈ Set.Ioo B.yB B.yT,
    (W.ray y).1 '' Set.Ioo (W.hi B.xL y) (W.lo B.xR y)) ∪
  (⋃ x : ℕ, ⋃ y : ℕ, ⋃ (_ : B.xL < x ∧ x < B.xR ∧ B.yB ≤ y ∧ y < B.yT),
    W.vertInt x y (by have := B.hoct; omega))

/-- The exterior of box `B` in `W.octVerts`. -/
@[expose] def BrickWall.boxExt (W : BrickWall G) (B : BoxSpec) : Set V :=
  W.octVerts \ (BrickWall.boxInt W B ∪ BrickWall.boxCycle W B)

/-- Each boundary side `boxSide W B s` is contained in `boxCycle W B`. -/
lemma BrickWall.boxSide_subset_boxCycle (W : BrickWall G) (B : BoxSpec) (s : Fin 4) :
    BrickWall.boxSide W B s ⊆ BrickWall.boxCycle W B := by
  fin_cases s <;> intro z hz
  · exact Or.inl (Or.inl (Or.inl hz))
  · exact Or.inl (Or.inl (Or.inr hz))
  · exact Or.inl (Or.inr hz)
  · exact Or.inr hz

private lemma boxSideB_subset_octVerts (W : BrickWall G) (B : BoxSpec) :
    BrickWall.boxSideB W B ⊆ W.octVerts := by
  rintro _ ⟨k, ⟨hk1, _⟩, rfl⟩
  left; rw [Set.mem_iUnion]
  have h1 := W.lo_le_lo le_rfl (show B.yB ≤ B.xL by have := B.hheight; have := B.hoct; omega)
  have h2 := (W.uUp_mem_window B.xL B.yB).1
  exact ⟨B.yB, k, show W.lo B.yB B.yB ≤ k by omega, rfl⟩

private lemma boxSideT_subset_octVerts (W : BrickWall G) (B : BoxSpec) :
    BrickWall.boxSideT W B ⊆ W.octVerts := by
  rintro _ ⟨k, ⟨hk1, _⟩, rfl⟩
  left; rw [Set.mem_iUnion]
  have h1 := W.lo_le_lo le_rfl (show B.yT ≤ B.xL by have := B.hoct; omega)
  have h2 := (W.uDown_mem_window B.xL B.yT).1
  exact ⟨B.yT, k, show W.lo B.yT B.yT ≤ k by omega, rfl⟩

private lemma boxSideR_subset_octVerts (W : BrickWall G) (B : BoxSpec) :
    BrickWall.boxSideR W B ⊆ W.octVerts := by
  rintro z ((rfl | hN) | hV)
  · exact W.node_subset_octVerts
      (by have := B.hwidth; have := B.hheight; have := B.hoct; omega)
      ⟨W.uUp B.xR B.yB, W.uUp_mem_window B.xR B.yB, rfl⟩
  · simp only [Set.mem_iUnion] at hN
    obtain ⟨y, ⟨_, hy2⟩, hz⟩ := hN
    exact W.node_subset_octVerts (by have := B.hwidth; have := B.hoct; omega) hz
  · simp only [Set.mem_iUnion] at hV
    obtain ⟨y, _, hz⟩ := hV
    exact W.vertInt_subset_octVerts _ hz

private lemma boxSideL_subset_octVerts (W : BrickWall G) (B : BoxSpec) :
    BrickWall.boxSideL W B ⊆ W.octVerts := by
  rintro z ((rfl | hN) | hV)
  · exact W.node_subset_octVerts (by have := B.hoct; omega)
      ⟨W.uDown B.xL B.yT, W.uDown_mem_window B.xL B.yT, rfl⟩
  · simp only [Set.mem_iUnion] at hN
    obtain ⟨y, ⟨_, hy2⟩, hz⟩ := hN
    exact W.node_subset_octVerts (by have := B.hoct; omega) hz
  · simp only [Set.mem_iUnion] at hV
    obtain ⟨y, _, hz⟩ := hV
    exact W.vertInt_subset_octVerts _ hz

/-- The boundary cycle `boxCycle W B` is contained in `W.octVerts`. -/
lemma BrickWall.boxCycle_subset_octVerts (W : BrickWall G) (B : BoxSpec) :
    BrickWall.boxCycle W B ⊆ W.octVerts := by
  rintro z (((h | h) | h) | h)
  · exact boxSideB_subset_octVerts W B h
  · exact boxSideR_subset_octVerts W B h
  · exact boxSideT_subset_octVerts W B h
  · exact boxSideL_subset_octVerts W B h

/-- The strict interior `boxInt W B` is contained in `W.octVerts`. -/
lemma BrickWall.boxInt_subset_octVerts (W : BrickWall G) (B : BoxSpec) :
    BrickWall.boxInt W B ⊆ W.octVerts := by
  rintro z (hH | hV)
  · simp only [Set.mem_iUnion] at hH
    obtain ⟨y, ⟨_, hy2⟩, k, ⟨hk1, _⟩, rfl⟩ := hH
    left; rw [Set.mem_iUnion]
    have h1 := W.lo_le_lo le_rfl (show y ≤ B.xL by have := B.hoct; omega)
    have h2 := W.lo_le_hi B.xL y
    exact ⟨y, k, show W.lo y y ≤ k by omega, rfl⟩
  · simp only [Set.mem_iUnion] at hV
    obtain ⟨x, y, _, hz⟩ := hV
    exact W.vertInt_subset_octVerts _ hz

/-- Every interior grid node `(x, y)` with `B.xL < x < B.xR` and `B.yB < y < B.yT` lies in
`boxInt W B`. -/
lemma BrickWall.node_subset_boxInt (W : BrickWall G) (B : BoxSpec) {x y : ℕ}
    (hx1 : B.xL < x) (hx2 : x < B.xR) (hy1 : B.yB < y) (hy2 : y < B.yT) :
    W.node x y ⊆ BrickWall.boxInt W B := by
  rintro _ ⟨k, ⟨hk1, hk2⟩, rfl⟩
  left; simp only [Set.mem_iUnion]
  have h1 := W.hi_lt_lo (show y ≤ B.xL by have := B.hoct; omega) hx1
  have h2 := W.hi_lt_lo (show y ≤ x by have := B.hoct; omega) hx2
  exact ⟨y, ⟨hy1, hy2⟩, k, ⟨by omega, by omega⟩, rfl⟩

/-- The four sides `boxSide 0..3` are pairwise disjoint. -/
theorem BrickWall.boxSide_pairwise_disjoint (W : BrickWall G) (B : BoxSpec) :
    Pairwise (fun i j : Fin 4 ↦ Disjoint (BrickWall.boxSide W B i) (BrickWall.boxSide W B j)) := by
  have hBR : Disjoint (BrickWall.boxSideB W B) (BrickWall.boxSideR W B) := by
    rw [Set.disjoint_left]
    rintro _ ⟨k, ⟨_, hk2⟩, rfl⟩ ((heq | hN) | hV)
    · have := (W.ray B.yB).injective heq; omega
    · simp only [Set.mem_iUnion] at hN
      obtain ⟨y, ⟨hy1, _⟩, k', _, heq⟩ := hN
      exact Set.disjoint_left.mp (W.ray_disjoint (by omega : B.yB ≠ y)) ⟨k, rfl⟩ ⟨k', heq⟩
    · simp only [Set.mem_iUnion] at hV
      obtain ⟨y, _, hz, hza, hzb⟩ := hV
      exact W.vert_int_disjoint_ray _ _ _ _ hz hza hzb B.yB ⟨k, rfl⟩
  have hBT : Disjoint (BrickWall.boxSideB W B) (BrickWall.boxSideT W B) := by
    rw [Set.disjoint_left]
    rintro _ ⟨k, _, rfl⟩ ⟨k', _, heq⟩
    exact Set.disjoint_left.mp (W.ray_disjoint (by have := B.hheight; omega)) ⟨k, rfl⟩ ⟨k', heq⟩
  have hBL : Disjoint (BrickWall.boxSideB W B) (BrickWall.boxSideL W B) := by
    rw [Set.disjoint_left]
    rintro _ ⟨k, _, rfl⟩ ((heq | hN) | hV)
    · exact Set.disjoint_left.mp (W.ray_disjoint (by have := B.hheight; omega))
        ⟨k, rfl⟩ ⟨W.uDown B.xL B.yT, heq.symm⟩
    · simp only [Set.mem_iUnion] at hN
      obtain ⟨y, ⟨hy1, _⟩, k', _, heq⟩ := hN
      exact Set.disjoint_left.mp (W.ray_disjoint (by omega : B.yB ≠ y)) ⟨k, rfl⟩ ⟨k', heq⟩
    · simp only [Set.mem_iUnion] at hV
      obtain ⟨y, _, hz, hza, hzb⟩ := hV
      exact W.vert_int_disjoint_ray _ _ _ _ hz hza hzb B.yB ⟨k, rfl⟩
  have hRT : Disjoint (BrickWall.boxSideR W B) (BrickWall.boxSideT W B) := by
    rw [Set.disjoint_left]
    rintro _ ((rfl | hN) | hV) ⟨k, _, heq⟩
    · exact Set.disjoint_left.mp (W.ray_disjoint (by have := B.hheight; omega))
        ⟨W.uUp B.xR B.yB, rfl⟩ ⟨k, heq⟩
    · simp only [Set.mem_iUnion] at hN
      obtain ⟨y, ⟨_, hy2⟩, k', _, rfl⟩ := hN
      exact Set.disjoint_left.mp (W.ray_disjoint (by omega : y ≠ B.yT)) ⟨k', rfl⟩ ⟨k, heq⟩
    · simp only [Set.mem_iUnion] at hV
      obtain ⟨y, _, hz, hza, hzb⟩ := hV
      exact W.vert_int_disjoint_ray _ _ _ _ hz hza hzb B.yT ⟨k, heq⟩
  have hRL : Disjoint (BrickWall.boxSideR W B) (BrickWall.boxSideL W B) := by
    rw [Set.disjoint_left]
    rintro z ((rfl | hN1) | hV1) ((heq | hN2) | hV2)
    · exact Set.disjoint_left.mp (W.ray_disjoint (by have := B.hheight; omega))
        ⟨W.uUp B.xR B.yB, rfl⟩ ⟨W.uDown B.xL B.yT, heq.symm⟩
    · simp only [Set.mem_iUnion] at hN2
      obtain ⟨y, ⟨hy1, _⟩, k, _, heq⟩ := hN2
      exact Set.disjoint_left.mp (W.ray_disjoint (by omega : B.yB ≠ y))
        ⟨W.uUp B.xR B.yB, rfl⟩ ⟨k, heq⟩
    · simp only [Set.mem_iUnion] at hV2
      obtain ⟨y, _, hz, hza, hzb⟩ := hV2
      exact W.vert_int_disjoint_ray _ _ _ _ hz hza hzb B.yB ⟨W.uUp B.xR B.yB, rfl⟩
    · simp only [Set.mem_iUnion] at hN1
      obtain ⟨y, ⟨_, hy2⟩, k, _, rfl⟩ := hN1
      exact Set.disjoint_left.mp (W.ray_disjoint (by omega : y ≠ B.yT))
        ⟨k, rfl⟩ ⟨W.uDown B.xL B.yT, heq.symm⟩
    · simp only [Set.mem_iUnion] at hN1 hN2
      obtain ⟨y₁, ⟨_, hy₁2⟩, hz₁⟩ := hN1
      obtain ⟨y₂, ⟨_, hy₂2⟩, hz₂⟩ := hN2
      exact Set.disjoint_left.mp
        (W.node_disjoint (by have := B.hwidth; have := B.hoct; omega)
          (by have := B.hoct; omega)
          (fun h ↦ by have := congrArg Prod.fst h; have := B.hwidth; omega))
        hz₁ hz₂
    · simp only [Set.mem_iUnion] at hN1 hV2
      obtain ⟨_, _, hz₁⟩ := hN1; obtain ⟨_, _, hz₂⟩ := hV2
      exact Set.disjoint_left.mp (W.vertInt_disjoint_node _) hz₂ hz₁
    · simp only [Set.mem_iUnion] at hV1
      obtain ⟨_, _, hz, hza, hzb⟩ := hV1
      exact W.vert_int_disjoint_ray _ _ _ _ hz hza hzb B.yT ⟨W.uDown B.xL B.yT, heq.symm⟩
    · simp only [Set.mem_iUnion] at hV1 hN2
      obtain ⟨_, _, hz₁⟩ := hV1; obtain ⟨_, _, hz₂⟩ := hN2
      exact Set.disjoint_left.mp (W.vertInt_disjoint_node _) hz₁ hz₂
    · simp only [Set.mem_iUnion] at hV1 hV2
      obtain ⟨_, _, hz₁⟩ := hV1; obtain ⟨_, _, hz₂⟩ := hV2
      exact Set.disjoint_left.mp
        (W.vertInt_disjoint_vertInt _ _
          (fun h ↦ by have := congrArg Prod.fst h; have := B.hwidth; omega)) hz₁ hz₂
  have hTL : Disjoint (BrickWall.boxSideT W B) (BrickWall.boxSideL W B) := by
    rw [Set.disjoint_left]
    rintro _ ⟨k, ⟨hk1, _⟩, rfl⟩ ((heq | hN) | hV)
    · have := (W.ray B.yT).injective heq; omega
    · simp only [Set.mem_iUnion] at hN
      obtain ⟨y, ⟨_, hy2⟩, k', _, heq⟩ := hN
      exact Set.disjoint_left.mp (W.ray_disjoint (by omega : B.yT ≠ y)) ⟨k, rfl⟩ ⟨k', heq⟩
    · simp only [Set.mem_iUnion] at hV
      obtain ⟨y, _, hz, hza, hzb⟩ := hV
      exact W.vert_int_disjoint_ray _ _ _ _ hz hza hzb B.yT ⟨k, rfl⟩
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [BrickWall.boxSide, Disjoint.symm]

/-- The strict interior `boxInt W B` is disjoint from the boundary cycle `boxCycle W B`. -/
lemma BrickWall.boxInt_disjoint_boxCycle (W : BrickWall G) (B : BoxSpec) :
    Disjoint (BrickWall.boxInt W B) (BrickWall.boxCycle W B) := by
  rw [Set.disjoint_left]
  rintro z (hH | hV) (((hB | hR) | hT) | hL)
  · simp only [Set.mem_iUnion] at hH
    obtain ⟨y, ⟨hy1, _⟩, k, _, rfl⟩ := hH
    obtain ⟨k', _, heq⟩ := hB
    exact Set.disjoint_left.mp (W.ray_disjoint (by omega : y ≠ B.yB)) ⟨k, rfl⟩ ⟨k', heq⟩
  · simp only [Set.mem_iUnion] at hH
    obtain ⟨y, ⟨hy1, _⟩, k, ⟨_, hk2⟩, rfl⟩ := hH
    rcases hR with (heq | hN) | hVR
    · exact Set.disjoint_left.mp (W.ray_disjoint (by omega : y ≠ B.yB))
        ⟨k, rfl⟩ ⟨W.uUp B.xR B.yB, heq.symm⟩
    · simp only [Set.mem_iUnion] at hN
      obtain ⟨y', _, k', ⟨hk'1, _⟩, heq⟩ := hN
      by_cases hyy : y = y'
      · subst hyy; have := (W.ray y).injective heq.symm; omega
      · exact Set.disjoint_left.mp (W.ray_disjoint hyy) ⟨k, rfl⟩ ⟨k', heq⟩
    · simp only [Set.mem_iUnion] at hVR
      obtain ⟨_, _, hz, hza, hzb⟩ := hVR
      exact W.vert_int_disjoint_ray _ _ _ _ hz hza hzb y ⟨k, rfl⟩
  · simp only [Set.mem_iUnion] at hH
    obtain ⟨y, ⟨_, hy2⟩, k, _, rfl⟩ := hH
    obtain ⟨k', _, heq⟩ := hT
    exact Set.disjoint_left.mp (W.ray_disjoint (by omega : y ≠ B.yT)) ⟨k, rfl⟩ ⟨k', heq⟩
  · simp only [Set.mem_iUnion] at hH
    obtain ⟨y, ⟨_, hy2⟩, k, ⟨hk1, _⟩, rfl⟩ := hH
    rcases hL with (heq | hN) | hVL
    · exact Set.disjoint_left.mp (W.ray_disjoint (by omega : y ≠ B.yT))
        ⟨k, rfl⟩ ⟨W.uDown B.xL B.yT, heq.symm⟩
    · simp only [Set.mem_iUnion] at hN
      obtain ⟨y', _, k', ⟨_, hk'2⟩, heq⟩ := hN
      by_cases hyy : y = y'
      · subst hyy; have := (W.ray y).injective heq.symm; omega
      · exact Set.disjoint_left.mp (W.ray_disjoint hyy) ⟨k, rfl⟩ ⟨k', heq⟩
    · simp only [Set.mem_iUnion] at hVL
      obtain ⟨_, _, hz, hza, hzb⟩ := hVL
      exact W.vert_int_disjoint_ray _ _ _ _ hz hza hzb y ⟨k, rfl⟩
  · simp only [Set.mem_iUnion] at hV
    obtain ⟨_, _, _, hz, hza, hzb⟩ := hV; obtain ⟨k, _, rfl⟩ := hB
    exact W.vert_int_disjoint_ray _ _ _ _ hz hza hzb B.yB ⟨k, rfl⟩
  · simp only [Set.mem_iUnion] at hV
    obtain ⟨x, y, ⟨_, hx2, _, _⟩, hz, hza, hzb⟩ := hV
    rcases hR with (rfl | hN) | hVR
    · exact W.vert_int_disjoint_ray _ _ _ _ hz hza hzb B.yB ⟨W.uUp B.xR B.yB, rfl⟩
    · simp only [Set.mem_iUnion] at hN
      obtain ⟨y', _, k, _, rfl⟩ := hN
      exact W.vert_int_disjoint_ray _ _ _ _ hz hza hzb y' ⟨k, rfl⟩
    · simp only [Set.mem_iUnion] at hVR
      obtain ⟨_, _, hz', -, -⟩ := hVR
      exact W.vert_int_disjoint_vert _ _ _ _ _ _
        (fun h ↦ by have := congrArg Prod.fst h; omega) z hz hza hzb hz'
  · simp only [Set.mem_iUnion] at hV
    obtain ⟨_, _, _, hz, hza, hzb⟩ := hV; obtain ⟨k, _, rfl⟩ := hT
    exact W.vert_int_disjoint_ray _ _ _ _ hz hza hzb B.yT ⟨k, rfl⟩
  · simp only [Set.mem_iUnion] at hV
    obtain ⟨x, y, ⟨hx1, _, _, _⟩, hz, hza, hzb⟩ := hV
    rcases hL with (rfl | hN) | hVL
    · exact W.vert_int_disjoint_ray _ _ _ _ hz hza hzb B.yT ⟨W.uDown B.xL B.yT, rfl⟩
    · simp only [Set.mem_iUnion] at hN
      obtain ⟨y', _, k, _, rfl⟩ := hN
      exact W.vert_int_disjoint_ray _ _ _ _ hz hza hzb y' ⟨k, rfl⟩
    · simp only [Set.mem_iUnion] at hVL
      obtain ⟨_, _, hz', -, -⟩ := hVL
      exact W.vert_int_disjoint_vert _ _ _ _ _ _
        (fun h ↦ by have := congrArg Prod.fst h; omega) z hz hza hzb hz'

/-- For concentric radii `1 ≤ t₁ < t₂`, the inner `boxCycle` lies strictly inside the outer
`boxInt`. -/
lemma BrickWall.boxCycle_centered_subset_boxInt (W : BrickWall G) (xc yc : ℕ)
    {t₁ t₂ : ℕ} (ht₁ : 1 ≤ t₁) (ht₂ : 1 ≤ t₂) (h12 : t₁ < t₂)
    (hy : t₂ ≤ yc) (hoct : yc + t₂ < xc - t₂) :
    BrickWall.boxCycle W (BoxSpec.centered xc yc t₁ ht₁ (by omega) (by omega)) ⊆
      BrickWall.boxInt W (BoxSpec.centered xc yc t₂ ht₂ hy hoct) := by
  set B₁ := BoxSpec.centered xc yc t₁ ht₁ (by omega) (by omega)
  set B₂ := BoxSpec.centered xc yc t₂ ht₂ hy hoct
  rintro z (((hB | hR) | hT) | hL)
  · obtain ⟨k, ⟨hk1, hk2⟩, rfl⟩ := hB
    left; simp only [Set.mem_iUnion]
    have h1 := W.hi_lt_lo (show B₁.yB ≤ B₂.xL by dsimp [B₁, B₂, BoxSpec.centered]; omega)
      (show B₂.xL < B₁.xL by dsimp [B₁, B₂, BoxSpec.centered]; omega)
    have h2 := W.hi_lt_lo (show B₁.yB ≤ B₁.xR by dsimp [B₁, B₂, BoxSpec.centered]; omega)
      (show B₁.xR < B₂.xR by dsimp [B₁, B₂, BoxSpec.centered]; omega)
    have h3 := (W.uUp_mem_window B₁.xL B₁.yB).1
    have h4 := (W.uUp_mem_window B₁.xR B₁.yB).2
    refine ⟨B₁.yB, ⟨by dsimp [B₁, B₂, BoxSpec.centered]; omega,
      by dsimp [B₁, B₂, BoxSpec.centered]; omega⟩, k, ⟨by omega, by omega⟩, rfl⟩
  · rcases hR with (rfl | hN) | hV
    · exact BrickWall.node_subset_boxInt W B₂
        (by dsimp [B₁, B₂, BoxSpec.centered]; omega) (by dsimp [B₁, B₂, BoxSpec.centered]; omega)
        (by dsimp [B₁, B₂, BoxSpec.centered]; omega) (by dsimp [B₁, B₂, BoxSpec.centered]; omega)
        ⟨W.uUp B₁.xR B₁.yB, W.uUp_mem_window _ _, rfl⟩
    · simp only [Set.mem_iUnion] at hN
      obtain ⟨y, ⟨hy1, hy2⟩, hz⟩ := hN
      exact BrickWall.node_subset_boxInt W B₂
        (by dsimp [B₁, B₂, BoxSpec.centered]; omega) (by dsimp [B₁, B₂, BoxSpec.centered]; omega)
        (by dsimp [B₁, B₂, BoxSpec.centered] at hy1 ⊢; omega)
        (by dsimp [B₁, B₂, BoxSpec.centered] at hy2 ⊢; omega) hz
    · simp only [Set.mem_iUnion] at hV
      obtain ⟨y, ⟨hy1, hy2⟩, hz⟩ := hV
      right; simp only [Set.mem_iUnion]
      exact ⟨B₁.xR, y, ⟨by dsimp [B₁, B₂, BoxSpec.centered]; omega,
        by dsimp [B₁, B₂, BoxSpec.centered]; omega,
        by dsimp [B₁, B₂, BoxSpec.centered] at hy1 ⊢; omega,
        by dsimp [B₁, B₂, BoxSpec.centered] at hy2 ⊢; omega⟩, hz⟩
  · obtain ⟨k, ⟨hk1, hk2⟩, rfl⟩ := hT
    left; simp only [Set.mem_iUnion]
    have h1 := W.hi_lt_lo (show B₁.yT ≤ B₂.xL by dsimp [B₁, B₂, BoxSpec.centered]; omega)
      (show B₂.xL < B₁.xL by dsimp [B₁, B₂, BoxSpec.centered]; omega)
    have h2 := W.hi_lt_lo (show B₁.yT ≤ B₁.xR by dsimp [B₁, B₂, BoxSpec.centered]; omega)
      (show B₁.xR < B₂.xR by dsimp [B₁, B₂, BoxSpec.centered]; omega)
    have h3 := (W.uDown_mem_window B₁.xL B₁.yT).1
    have h4 := (W.uDown_mem_window B₁.xR B₁.yT).2
    refine ⟨B₁.yT, ⟨by dsimp [B₁, B₂, BoxSpec.centered]; omega,
      by dsimp [B₁, B₂, BoxSpec.centered]; omega⟩, k, ⟨by omega, by omega⟩, rfl⟩
  · rcases hL with (rfl | hN) | hV
    · exact BrickWall.node_subset_boxInt W B₂
        (by dsimp [B₁, B₂, BoxSpec.centered]; omega) (by dsimp [B₁, B₂, BoxSpec.centered]; omega)
        (by dsimp [B₁, B₂, BoxSpec.centered]; omega) (by dsimp [B₁, B₂, BoxSpec.centered]; omega)
        ⟨W.uDown B₁.xL B₁.yT, W.uDown_mem_window _ _, rfl⟩
    · simp only [Set.mem_iUnion] at hN
      obtain ⟨y, ⟨hy1, hy2⟩, hz⟩ := hN
      exact BrickWall.node_subset_boxInt W B₂
        (by dsimp [B₁, B₂, BoxSpec.centered]; omega) (by dsimp [B₁, B₂, BoxSpec.centered]; omega)
        (by dsimp [B₁, B₂, BoxSpec.centered] at hy1 ⊢; omega)
        (by dsimp [B₁, B₂, BoxSpec.centered] at hy2 ⊢; omega) hz
    · simp only [Set.mem_iUnion] at hV
      obtain ⟨y, ⟨hy1, hy2⟩, hz⟩ := hV
      right; simp only [Set.mem_iUnion]
      exact ⟨B₁.xL, y, ⟨by dsimp [B₁, B₂, BoxSpec.centered]; omega,
        by dsimp [B₁, B₂, BoxSpec.centered]; omega,
        by dsimp [B₁, B₂, BoxSpec.centered] at hy1 ⊢; omega,
        by dsimp [B₁, B₂, BoxSpec.centered] at hy2 ⊢; omega⟩, hz⟩

/-- For any two distinct concentric radii `1 ≤ t₁ < t₂`, their `boxCycle` sets are disjoint. -/
theorem BrickWall.boxCycle_centered_disjoint (W : BrickWall G) (xc yc : ℕ)
    {t₁ t₂ : ℕ} (ht₁ : 1 ≤ t₁) (ht₂ : 1 ≤ t₂) (h12 : t₁ < t₂)
    (hy : t₂ ≤ yc) (hoct : yc + t₂ < xc - t₂) :
    Disjoint (BrickWall.boxCycle W (BoxSpec.centered xc yc t₁ ht₁ (by omega) (by omega)))
      (BrickWall.boxCycle W (BoxSpec.centered xc yc t₂ ht₂ hy hoct)) :=
  (BrickWall.boxInt_disjoint_boxCycle W _).mono_left
    (BrickWall.boxCycle_centered_subset_boxInt W xc yc ht₁ ht₂ h12 hy hoct)

/-- For concentric radii `1 ≤ t₁ ≤ t₂`, `boxInt` is monotone. -/
lemma BrickWall.boxInt_centered_mono (W : BrickWall G) (xc yc : ℕ)
    {t₁ t₂ : ℕ} (ht₁ : 1 ≤ t₁) (ht₂ : 1 ≤ t₂) (h12 : t₁ ≤ t₂)
    (hy : t₂ ≤ yc) (hoct : yc + t₂ < xc - t₂) :
    BrickWall.boxInt W (BoxSpec.centered xc yc t₁ ht₁ (by omega) (by omega)) ⊆
      BrickWall.boxInt W (BoxSpec.centered xc yc t₂ ht₂ hy hoct) := by
  set B₁ := BoxSpec.centered xc yc t₁ ht₁ (by omega) (by omega)
  set B₂ := BoxSpec.centered xc yc t₂ ht₂ hy hoct
  rintro z (hH | hV)
  · simp only [Set.mem_iUnion] at hH
    obtain ⟨y, ⟨hy1, hy2⟩, k, ⟨hk1, hk2⟩, rfl⟩ := hH
    left; simp only [Set.mem_iUnion]
    have h1 := W.hi_le_hi (show y ≤ B₂.xL by dsimp [B₁, B₂, BoxSpec.centered] at hy2 ⊢; omega)
      (show B₂.xL ≤ B₁.xL by dsimp [B₁, B₂, BoxSpec.centered]; omega)
    have h2 := W.lo_le_lo (show y ≤ B₁.xR by dsimp [B₁, B₂, BoxSpec.centered] at hy2 ⊢; omega)
      (show B₁.xR ≤ B₂.xR by dsimp [B₁, B₂, BoxSpec.centered]; omega)
    exact ⟨y, ⟨by dsimp [B₁, B₂, BoxSpec.centered] at hy1 ⊢; omega,
      by dsimp [B₁, B₂, BoxSpec.centered] at hy2 ⊢; omega⟩, k, ⟨by omega, by omega⟩, rfl⟩
  · simp only [Set.mem_iUnion] at hV
    obtain ⟨x, y, ⟨hx1, hx2, hy1, hy2⟩, hz⟩ := hV
    right; simp only [Set.mem_iUnion]
    exact ⟨x, y, ⟨by dsimp [B₁, B₂, BoxSpec.centered] at hx1 ⊢; omega,
      by dsimp [B₁, B₂, BoxSpec.centered] at hx2 ⊢; omega,
      by dsimp [B₁, B₂, BoxSpec.centered] at hy1 ⊢; omega,
      by dsimp [B₁, B₂, BoxSpec.centered] at hy2 ⊢; omega⟩, hz⟩

/-- Every `boxCycle W B` contains at least `B.xR - B.xL` distinct vertices. -/
theorem BrickWall.sub_le_encard_boxCycle (W : BrickWall G) (B : BoxSpec) :
    ((B.xR - B.xL : ℕ) : ℕ∞) ≤ (BrickWall.boxCycle W B).encard := by
  let f : Fin (B.xR - B.xL) → V := fun i ↦ (W.ray B.yB).1 (W.uUp (B.xL + i.1) B.yB)
  have hf_inj : Function.Injective f := by
    intro i j hij
    have hku := (W.ray B.yB).injective hij
    by_contra hne
    have hval : i.1 ≠ j.1 := fun h ↦ hne (Fin.ext h)
    rcases lt_or_gt_of_ne hval with hlt | hgt
    · have h1 := W.hi_lt_lo
        (show B.yB ≤ B.xL + i.1 by have := B.hheight; have := B.hoct; omega)
        (show B.xL + i.1 < B.xL + j.1 by omega)
      have h2 := (W.uUp_mem_window (B.xL + i.1) B.yB).2
      have h3 := (W.uUp_mem_window (B.xL + j.1) B.yB).1
      omega
    · have h1 := W.hi_lt_lo
        (show B.yB ≤ B.xL + j.1 by have := B.hheight; have := B.hoct; omega)
        (show B.xL + j.1 < B.xL + i.1 by omega)
      have h2 := (W.uUp_mem_window (B.xL + j.1) B.yB).2
      have h3 := (W.uUp_mem_window (B.xL + i.1) B.yB).1
      omega
  have hf_sub : Set.range f ⊆ BrickWall.boxCycle W B := by
    rintro _ ⟨i, rfl⟩
    left; left; left
    refine ⟨W.uUp (B.xL + i.1) B.yB, ⟨?_, ?_⟩, rfl⟩
    · by_cases hi0 : i.1 = 0
      · simp [hi0]
      · have h1 := W.hi_lt_lo (show B.yB ≤ B.xL by have := B.hheight; have := B.hoct; omega)
          (show B.xL < B.xL + i.1 by omega)
        have h2 := (W.uUp_mem_window B.xL B.yB).2
        have h3 := (W.uUp_mem_window (B.xL + i.1) B.yB).1
        omega
    · have h1 := W.hi_lt_lo
        (show B.yB ≤ B.xL + i.1 by have := B.hheight; have := B.hoct; omega)
        (show B.xL + i.1 < B.xR by have := i.2; have := B.hwidth; omega)
      have h2 := (W.uUp_mem_window (B.xL + i.1) B.yB).2
      have h3 := (W.uUp_mem_window B.xR B.yB).1
      omega
  calc ((B.xR - B.xL : ℕ) : ℕ∞) = (Set.range f).encard := by
        rw [← Set.image_univ, hf_inj.encard_image, Set.encard_univ,
          ENat.card_eq_coe_fintype_card, Fintype.card_fin]
    _ ≤ (BrickWall.boxCycle W B).encard := Set.encard_le_encard hf_sub

/-- Every vertex on `W.vert x y` except its top endpoint can walk to its bottom endpoint staying
inside `W.vertInt x y ∪ {uUp x y}`. -/
lemma BrickWall.vert_walk_to_bot (W : BrickWall G) {x y : ℕ} (hy : y < x) {z : V}
    (hz : z ∈ (W.vert x y hy).support) (hztop : z ≠ (W.ray (y + 1)).1 (W.uDown x (y + 1))) :
    ∃ p : G.Walk z ((W.ray y).1 (W.uUp x y)),
      ∀ w ∈ p.support, w ∈ W.vertInt x y hy ∨ w = (W.ray y).1 (W.uUp x y) := by
  classical
  let pre := ((W.vert x y hy).takeUntil z hz).reverse
  refine ⟨pre, fun w hw ↦ ?_⟩
  rw [Walk.support_reverse, List.mem_reverse] at hw
  have hw_sup : w ∈ (W.vert x y hy).support := Walk.support_takeUntil_subset_support _ hz hw
  have hw_not_top : w ≠ (W.ray (y + 1)).1 (W.uDown x (y + 1)) := fun heq ↦
    Walk.endpoint_notMem_support_takeUntil (W.vert_isPath x y hy) hz hztop.symm (heq ▸ hw)
  by_cases hw_bot : w = (W.ray y).1 (W.uUp x y)
  · exact Or.inr hw_bot
  · exact Or.inl ⟨hw_sup, hw_bot, hw_not_top⟩

/-- Every vertex on `W.vert x y` except its bottom endpoint can walk to its top endpoint staying
inside `W.vertInt x y ∪ {uDown x (y+1)}`. -/
lemma BrickWall.vert_walk_to_top (W : BrickWall G) {x y : ℕ} (hy : y < x) {z : V}
    (hz : z ∈ (W.vert x y hy).support) (hzbot : z ≠ (W.ray y).1 (W.uUp x y)) :
    ∃ p : G.Walk z ((W.ray (y + 1)).1 (W.uDown x (y + 1))),
      ∀ w ∈ p.support, w ∈ W.vertInt x y hy ∨ w = (W.ray (y + 1)).1 (W.uDown x (y + 1)) := by
  classical
  let rev := (W.vert x y hy).reverse
  have hrev_path : rev.IsPath := (W.vert_isPath x y hy).reverse
  have hz' : z ∈ rev.support := by rw [Walk.support_reverse, List.mem_reverse]; exact hz
  let pre := (rev.takeUntil z hz').reverse
  refine ⟨pre, fun w hw ↦ ?_⟩
  rw [Walk.support_reverse, List.mem_reverse] at hw
  have hw_sup' : w ∈ rev.support := Walk.support_takeUntil_subset_support _ hz' hw
  have hw_sup : w ∈ (W.vert x y hy).support := by
    rwa [Walk.support_reverse, List.mem_reverse] at hw_sup'
  have hw_not_bot : w ≠ (W.ray y).1 (W.uUp x y) := fun heq ↦
    Walk.endpoint_notMem_support_takeUntil hrev_path hz' hzbot.symm (heq ▸ hw)
  by_cases hw_top : w = (W.ray (y + 1)).1 (W.uDown x (y + 1))
  · exact Or.inr hw_top
  · exact Or.inl ⟨hw_sup, hw_not_bot, hw_top⟩

/-- Each of the 4 sides `boxSide B s` is connected in `G`. -/
theorem BrickWall.boxSide_connected (W : BrickWall G) (B : BoxSpec) (s : Fin 4) :
    (G.induce (BrickWall.boxSide W B s)).Connected := by
  have lift_reach : ∀ {S : Set V} {u v : S} (p : G.Walk u.1 v.1),
      (∀ z ∈ p.support, z ∈ S) → (G.induce S).Reachable u v := fun p hp ↦
    ⟨liftWalkInduce p hp⟩
  fin_cases s
  · -- Side 0: `boxSideB`
    have hlt : W.uUp B.xL B.yB < W.uUp B.xR B.yB := by
      have h1 := W.hi_lt_lo (show B.yB ≤ B.xL by have := B.hheight; have := B.hoct; omega)
        (show B.xL < B.xR by have := B.hwidth; omega)
      have h2 := (W.uUp_mem_window B.xL B.yB).2
      have h3 := (W.uUp_mem_window B.xR B.yB).1
      omega
    have heq : BrickWall.boxSideB W B =
        (W.ray B.yB).1 '' Set.Icc (W.uUp B.xL B.yB) (W.uUp B.xR B.yB - 1) := by
      ext z; simp only [BrickWall.boxSideB, Set.mem_image, Set.mem_Ico, Set.mem_Icc]
      constructor
      · rintro ⟨k, ⟨h1, h2⟩, rfl⟩; exact ⟨k, ⟨h1, by omega⟩, rfl⟩
      · rintro ⟨k, ⟨h1, h2⟩, rfl⟩; exact ⟨k, ⟨h1, by omega⟩, rfl⟩
    change (G.induce (BrickWall.boxSideB W B)).Connected
    rw [heq]
    exact (W.ray B.yB).connected_induce_Icc (by omega)
  · -- Side 1: `boxSideR`
    change (G.induce (BrickWall.boxSideR W B)).Connected
    let base : BrickWall.boxSideR W B := ⟨(W.ray B.yB).1 (W.uUp B.xR B.yB), Or.inl (Or.inl rfl)⟩
    have hstep_up : ∀ y (hy : B.yB ≤ y) (hyt : y < B.yT),
        (G.induce (BrickWall.boxSideR W B)).Reachable base
          ⟨(W.ray y).1 (W.uUp B.xR y), by
            by_cases heq : y = B.yB
            · subst heq; exact Or.inl (Or.inl rfl)
            · exact Or.inl (Or.inr (Set.mem_iUnion₂.mpr
                ⟨y, ⟨by omega, hyt⟩, W.uUp B.xR y, W.uUp_mem_window _ _, rfl⟩))⟩ := by
      intro y hy
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hy
      induction d with
      | zero => intro _; exact .refl _
      | succ d ih =>
        intro hyt
        have hprev := ih (by omega)
        have hlt : B.yB + d < B.xR := by have := B.hwidth; have := B.hoct; omega
        have hvert_in : ∀ w ∈ (W.vert B.xR (B.yB + d) hlt).support, w ∈ BrickWall.boxSideR W B := by
          intro w hw
          by_cases ha : w = (W.ray (B.yB + d)).1 (W.uUp B.xR (B.yB + d))
          · rw [ha]
            by_cases hd0 : d = 0
            · subst hd0; exact Or.inl (Or.inl rfl)
            · exact Or.inl (Or.inr (Set.mem_iUnion₂.mpr
                ⟨B.yB + d, ⟨by omega, by omega⟩, W.uUp B.xR (B.yB + d),
                  W.uUp_mem_window _ _, rfl⟩))
          · by_cases hb : w = (W.ray (B.yB + d + 1)).1 (W.uDown B.xR (B.yB + d + 1))
            · rw [hb]
              exact Or.inl (Or.inr (Set.mem_iUnion₂.mpr
                ⟨B.yB + d + 1, ⟨by omega, hyt⟩, W.uDown B.xR (B.yB + d + 1),
                  W.uDown_mem_window _ _, rfl⟩))
            · exact Or.inr (Set.mem_iUnion.mpr
                ⟨B.yB + d, Set.mem_iUnion.mpr ⟨⟨by omega, by omega⟩, ⟨hw, ha, hb⟩⟩⟩)
        have hr1 : (G.induce (BrickWall.boxSideR W B)).Reachable
            ⟨(W.ray (B.yB + d)).1 (W.uUp B.xR (B.yB + d)), by
              by_cases heq : B.yB + d = B.yB
              · rw [heq]; exact Or.inl (Or.inl rfl)
              · exact Or.inl (Or.inr (Set.mem_iUnion₂.mpr
                  ⟨B.yB + d, ⟨by omega, by omega⟩, W.uUp B.xR (B.yB + d),
                    W.uUp_mem_window _ _, rfl⟩))⟩
            ⟨(W.ray (B.yB + d + 1)).1 (W.uDown B.xR (B.yB + d + 1)),
              Or.inl (Or.inr (Set.mem_iUnion₂.mpr
                ⟨B.yB + d + 1, ⟨by omega, hyt⟩, W.uDown B.xR (B.yB + d + 1),
                  W.uDown_mem_window _ _, rfl⟩))⟩ :=
          lift_reach (W.vert B.xR (B.yB + d) hlt) hvert_in
        obtain ⟨pw, hpw⟩ := W.exists_walk_in_node
          ⟨W.uDown B.xR (B.yB + d + 1), W.uDown_mem_window _ _, rfl⟩
          ⟨W.uUp B.xR (B.yB + d + 1), W.uUp_mem_window _ _, rfl⟩
        have hr2 : (G.induce (BrickWall.boxSideR W B)).Reachable
            ⟨(W.ray (B.yB + d + 1)).1 (W.uDown B.xR (B.yB + d + 1)),
              Or.inl (Or.inr (Set.mem_iUnion₂.mpr
                ⟨B.yB + d + 1, ⟨by omega, hyt⟩, W.uDown B.xR (B.yB + d + 1),
                  W.uDown_mem_window _ _, rfl⟩))⟩
            ⟨(W.ray (B.yB + d + 1)).1 (W.uUp B.xR (B.yB + d + 1)),
              Or.inl (Or.inr (Set.mem_iUnion₂.mpr
                ⟨B.yB + d + 1, ⟨by omega, hyt⟩, W.uUp B.xR (B.yB + d + 1),
                  W.uUp_mem_window _ _, rfl⟩))⟩ :=
          lift_reach pw (fun w hw ↦ Or.inl (Or.inr (Set.mem_iUnion₂.mpr
            ⟨B.yB + d + 1, ⟨by omega, hyt⟩, hpw w hw⟩)))
        exact ((hprev (by omega)).trans hr1).trans hr2
    refine (connected_iff _).mpr ⟨fun u v ↦ ?_, ⟨base⟩⟩
    have hto_base : ∀ u : BrickWall.boxSideR W B,
        (G.induce (BrickWall.boxSideR W B)).Reachable base u := by
      rintro ⟨z, (hz1 | hN) | hV⟩
      · have : z = (W.ray B.yB).1 (W.uUp B.xR B.yB) := hz1
        subst this; exact .refl _
      · simp only [Set.mem_iUnion] at hN
        obtain ⟨y, ⟨hy1, hy2⟩, hzy⟩ := hN
        obtain ⟨pw, hpw⟩ := W.exists_walk_in_node
          ⟨W.uUp B.xR y, W.uUp_mem_window _ _, rfl⟩ hzy
        exact (hstep_up y (le_of_lt hy1) hy2).trans
          (lift_reach pw fun w hw ↦ Or.inl (Or.inr (Set.mem_iUnion₂.mpr
            ⟨y, ⟨hy1, hy2⟩, hpw w hw⟩)))
      · simp only [Set.mem_iUnion] at hV
        obtain ⟨y, ⟨hy1, hy2⟩, hzv, hza, hzb⟩ := hV
        obtain ⟨pw, hpw⟩ := BrickWall.vert_walk_to_bot W
          (by have := B.hwidth; have := B.hoct; omega) hzv hzb
        have hy_mem : (W.ray y).1 (W.uUp B.xR y) ∈ BrickWall.boxSideR W B := by
          by_cases heq : y = B.yB
          · subst heq; exact Or.inl (Or.inl rfl)
          · exact Or.inl (Or.inr (Set.mem_iUnion₂.mpr
              ⟨y, ⟨by omega, hy2⟩, W.uUp B.xR y, W.uUp_mem_window _ _, rfl⟩))
        have hr : (G.induce (BrickWall.boxSideR W B)).Reachable ⟨z, Or.inr hV⟩
            ⟨(W.ray y).1 (W.uUp B.xR y), hy_mem⟩ :=
          lift_reach pw fun w hw ↦ by
            rcases hpw w hw with hint | rfl
            · exact Or.inr (Set.mem_iUnion.mpr ⟨y, Set.mem_iUnion.mpr ⟨⟨hy1, hy2⟩, hint⟩⟩)
            · exact hy_mem
        exact (hstep_up y hy1 hy2).trans hr.symm
    exact (hto_base u).symm.trans (hto_base v)
  · -- Side 2: `boxSideT`
    have hlt : W.uDown B.xL B.yT < W.uDown B.xR B.yT := by
      have h1 := W.hi_lt_lo (show B.yT ≤ B.xL by have := B.hoct; omega)
        (show B.xL < B.xR by have := B.hwidth; omega)
      have h2 := (W.uDown_mem_window B.xL B.yT).2
      have h3 := (W.uDown_mem_window B.xR B.yT).1
      omega
    have heq : BrickWall.boxSideT W B =
        (W.ray B.yT).1 '' Set.Icc (W.uDown B.xL B.yT + 1) (W.uDown B.xR B.yT) := by
      ext z; simp only [BrickWall.boxSideT, Set.mem_image, Set.mem_Ioc, Set.mem_Icc]
      constructor
      · rintro ⟨k, ⟨h1, h2⟩, rfl⟩; exact ⟨k, ⟨by omega, h2⟩, rfl⟩
      · rintro ⟨k, ⟨h1, h2⟩, rfl⟩; exact ⟨k, ⟨by omega, h2⟩, rfl⟩
    change (G.induce (BrickWall.boxSideT W B)).Connected
    rw [heq]
    exact (W.ray B.yT).connected_induce_Icc (by omega)
  · -- Side 3: `boxSideL`
    change (G.induce (BrickWall.boxSideL W B)).Connected
    let base : BrickWall.boxSideL W B := ⟨(W.ray B.yT).1 (W.uDown B.xL B.yT), Or.inl (Or.inl rfl)⟩
    have hstep_dn : ∀ d (hd : d < B.yT - B.yB),
        (G.induce (BrickWall.boxSideL W B)).Reachable base
          ⟨(W.ray (B.yT - d)).1 (W.uDown B.xL (B.yT - d)), by
            by_cases hd0 : d = 0
            · subst hd0; simp only [Nat.sub_zero]; exact Or.inl (Or.inl rfl)
            · exact Or.inl (Or.inr (Set.mem_iUnion₂.mpr
                ⟨B.yT - d, ⟨by omega, by omega⟩, W.uDown B.xL (B.yT - d),
                  W.uDown_mem_window _ _, rfl⟩))⟩ := by
      intro d
      induction d with
      | zero => intro _; simp only [Nat.sub_zero]; exact .refl _
      | succ d ih =>
        intro hd
        have hprev := ih (by omega)
        set y := B.yT - (d + 1)
        have hy1 : y + 1 = B.yT - d := by omega
        have hlt : y < B.xL := by have := B.hoct; omega
        have hvert_in : ∀ w ∈ (W.vert B.xL y hlt).reverse.support, w ∈ BrickWall.boxSideL W B := by
          intro w hw
          rw [Walk.support_reverse, List.mem_reverse] at hw
          by_cases ha : w = (W.ray y).1 (W.uUp B.xL y)
          · rw [ha]
            exact Or.inl (Or.inr (Set.mem_iUnion₂.mpr
              ⟨y, ⟨by omega, by omega⟩, W.uUp B.xL y, W.uUp_mem_window _ _, rfl⟩))
          · by_cases hb : w = (W.ray (y + 1)).1 (W.uDown B.xL (y + 1))
            · rw [hb]
              by_cases hd0 : d = 0
              · have heq : y + 1 = B.yT := by omega
                rw [heq]; exact Or.inl (Or.inl rfl)
              · exact Or.inl (Or.inr (Set.mem_iUnion₂.mpr
                  ⟨y + 1, ⟨by omega, by omega⟩, W.uDown B.xL (y + 1),
                    W.uDown_mem_window _ _, rfl⟩))
            · exact Or.inr (Set.mem_iUnion.mpr
                ⟨y, Set.mem_iUnion.mpr ⟨⟨by omega, by omega⟩, ⟨hw, ha, hb⟩⟩⟩)
        have htop_mem :
            (W.ray (B.yT - d)).1 (W.uDown B.xL (B.yT - d)) ∈ BrickWall.boxSideL W B := by
          by_cases hd0 : d = 0
          · subst hd0; exact Or.inl (Or.inl rfl)
          · exact Or.inl (Or.inr (Set.mem_iUnion₂.mpr
              ⟨B.yT - d, ⟨by omega, by omega⟩, W.uDown B.xL _,
                W.uDown_mem_window _ _, rfl⟩))
        have hu_mem : (W.ray y).1 (W.uUp B.xL y) ∈ BrickWall.boxSideL W B :=
          Or.inl (Or.inr (Set.mem_iUnion₂.mpr
            ⟨y, ⟨by omega, by omega⟩, W.uUp B.xL y, W.uUp_mem_window _ _, rfl⟩))
        have hd_mem : (W.ray y).1 (W.uDown B.xL y) ∈ BrickWall.boxSideL W B :=
          Or.inl (Or.inr (Set.mem_iUnion₂.mpr
            ⟨y, ⟨by omega, by omega⟩, W.uDown B.xL y, W.uDown_mem_window _ _, rfl⟩))
        have hr1 : (G.induce (BrickWall.boxSideL W B)).Reachable
            ⟨(W.ray (B.yT - d)).1 (W.uDown B.xL (B.yT - d)), htop_mem⟩
            ⟨(W.ray y).1 (W.uUp B.xL y), hu_mem⟩ := by
          refine lift_reach ((W.vert B.xL y hlt).reverse.copy (by rw [hy1]) rfl) ?_
          intro w hw; rw [Walk.support_copy] at hw; exact hvert_in w hw
        obtain ⟨pw, hpw⟩ := W.exists_walk_in_node
          ⟨W.uUp B.xL y, W.uUp_mem_window _ _, rfl⟩
          ⟨W.uDown B.xL y, W.uDown_mem_window _ _, rfl⟩
        have hr2 : (G.induce (BrickWall.boxSideL W B)).Reachable
            ⟨(W.ray y).1 (W.uUp B.xL y), hu_mem⟩
            ⟨(W.ray y).1 (W.uDown B.xL y), hd_mem⟩ :=
          lift_reach pw fun w hw ↦ Or.inl (Or.inr (Set.mem_iUnion₂.mpr
            ⟨y, ⟨by omega, by omega⟩, hpw w hw⟩))
        exact (hprev.trans hr1).trans hr2
    refine (connected_iff _).mpr ⟨fun u v ↦ ?_, ⟨base⟩⟩
    have hto_base : ∀ u : BrickWall.boxSideL W B,
        (G.induce (BrickWall.boxSideL W B)).Reachable base u := by
      rintro ⟨z, (hz1 | hN) | hV⟩
      · have : z = (W.ray B.yT).1 (W.uDown B.xL B.yT) := hz1
        subst this; exact .refl _
      · simp only [Set.mem_iUnion] at hN
        obtain ⟨y, ⟨hy1, hy2⟩, hzy⟩ := hN
        have hstep := hstep_dn (B.yT - y) (by omega)
        have hy_eq : B.yT - (B.yT - y) = y := by omega
        obtain ⟨pw, hpw⟩ := W.exists_walk_in_node
          ⟨W.uDown B.xL y, W.uDown_mem_window _ _, rfl⟩ hzy
        have hreach_y : (G.induce (BrickWall.boxSideL W B)).Reachable base
            ⟨(W.ray y).1 (W.uDown B.xL y),
              Or.inl (Or.inr (Set.mem_iUnion₂.mpr
                ⟨y, ⟨hy1, hy2⟩, W.uDown B.xL y, W.uDown_mem_window _ _, rfl⟩))⟩ := by
          have heq : (⟨(W.ray (B.yT - (B.yT - y))).1 (W.uDown B.xL (B.yT - (B.yT - y))),
              by
                by_cases hd0 : B.yT - y = 0
                · omega
                · exact Or.inl (Or.inr (Set.mem_iUnion₂.mpr
                    ⟨B.yT - (B.yT - y), ⟨by omega, by omega⟩, W.uDown B.xL _,
                      W.uDown_mem_window _ _, rfl⟩))⟩ : BrickWall.boxSideL W B) =
              ⟨(W.ray y).1 (W.uDown B.xL y),
                Or.inl (Or.inr (Set.mem_iUnion₂.mpr
                  ⟨y, ⟨hy1, hy2⟩, W.uDown B.xL y, W.uDown_mem_window _ _, rfl⟩))⟩ := by
            apply Subtype.ext; dsimp only; rw [hy_eq]
          exact heq ▸ hstep
        exact hreach_y.trans (lift_reach pw fun w hw ↦
          Or.inl (Or.inr (Set.mem_iUnion₂.mpr ⟨y, ⟨hy1, hy2⟩, hpw w hw⟩)))
      · simp only [Set.mem_iUnion] at hV
        obtain ⟨y, ⟨hy1, hy2⟩, hzv, hza, hzb⟩ := hV
        obtain ⟨pw, hpw⟩ := BrickWall.vert_walk_to_top W (by have := B.hoct; omega) hzv hza
        have hstep := hstep_dn (B.yT - (y + 1)) (by omega)
        have hy_eq : B.yT - (B.yT - (y + 1)) = y + 1 := by omega
        have htop_mem : (W.ray (y + 1)).1 (W.uDown B.xL (y + 1)) ∈ BrickWall.boxSideL W B := by
          by_cases heq : y + 1 = B.yT
          · rw [heq]; exact Or.inl (Or.inl rfl)
          · exact Or.inl (Or.inr (Set.mem_iUnion₂.mpr
              ⟨y + 1, ⟨by omega, by omega⟩, W.uDown B.xL (y + 1),
                W.uDown_mem_window _ _, rfl⟩))
        have hreach_top : (G.induce (BrickWall.boxSideL W B)).Reachable base
            ⟨(W.ray (y + 1)).1 (W.uDown B.xL (y + 1)), htop_mem⟩ := by
          have heq : (⟨(W.ray (B.yT - (B.yT - (y + 1)))).1
                (W.uDown B.xL (B.yT - (B.yT - (y + 1)))),
              by
                by_cases hd0 : B.yT - (y + 1) = 0
                · rw [hd0]; exact Or.inl (Or.inl rfl)
                · exact Or.inl (Or.inr (Set.mem_iUnion₂.mpr
                    ⟨B.yT - (B.yT - (y + 1)), ⟨by omega, by omega⟩, W.uDown B.xL _,
                      W.uDown_mem_window _ _, rfl⟩))⟩ : BrickWall.boxSideL W B) =
              ⟨(W.ray (y + 1)).1 (W.uDown B.xL (y + 1)), htop_mem⟩ := by
            apply Subtype.ext; dsimp only; rw [hy_eq]
          exact heq ▸ hstep
        have hr : (G.induce (BrickWall.boxSideL W B)).Reachable ⟨z, Or.inr hV⟩
            ⟨(W.ray (y + 1)).1 (W.uDown B.xL (y + 1)), htop_mem⟩ :=
          lift_reach pw fun w hw ↦ by
            rcases hpw w hw with hint | rfl
            · exact Or.inr (Set.mem_iUnion.mpr ⟨y, Set.mem_iUnion.mpr ⟨⟨hy1, hy2⟩, hint⟩⟩)
            · exact htop_mem
        exact hreach_top.trans hr.symm
    exact (hto_base u).symm.trans (hto_base v)

/-- Decompose a walk between distinct vertices into its first step and remaining walk. -/
lemma walk_cons_of_ne {u v : V} (p : G.Walk u v) (hne : u ≠ v) :
    ∃ (w : V) (h : G.Adj u w) (q : G.Walk w v), p = Walk.cons h q := by
  cases p with
  | nil => exact (hne rfl).elim
  | cons h q => exact ⟨_, h, q, rfl⟩

/-- Adjacent sides around `boxCycle W B` share an edge in `G`. -/
lemma BrickWall.boxSide_adj_next (W : BrickWall G) (B : BoxSpec) (s : Fin 4) :
    ∃ u ∈ BrickWall.boxSide W B s, ∃ v ∈ BrickWall.boxSide W B (finRotate 4 s), G.Adj u v := by
  fin_cases s
  · -- 0 (B) → 1 (R)
    have hlt : W.uUp B.xL B.yB < W.uUp B.xR B.yB := by
      have h1 := W.hi_lt_lo (show B.yB ≤ B.xL by have := B.hheight; have := B.hoct; omega)
        (show B.xL < B.xR by have := B.hwidth; omega)
      have h2 := (W.uUp_mem_window B.xL B.yB).2
      have h3 := (W.uUp_mem_window B.xR B.yB).1
      omega
    refine ⟨(W.ray B.yB).1 (W.uUp B.xR B.yB - 1),
      ⟨W.uUp B.xR B.yB - 1, ⟨by omega, by omega⟩, rfl⟩,
      (W.ray B.yB).1 (W.uUp B.xR B.yB), Or.inl (Or.inl rfl), ?_⟩
    have hstep := (W.ray B.yB).adj (W.uUp B.xR B.yB - 1)
    rwa [show W.uUp B.xR B.yB - 1 + 1 = W.uUp B.xR B.yB by omega] at hstep
  · -- 1 (R) → 2 (T)
    have hlt : B.yT - 1 < B.xR := by have := B.hwidth; have := B.hheight; have := B.hoct; omega
    have hne : (W.ray B.yT).1 (W.uDown B.xR B.yT) ≠
        (W.ray (B.yT - 1)).1 (W.uUp B.xR (B.yT - 1)) := fun heq ↦
      Set.disjoint_left.mp (W.ray_disjoint (by have := B.hheight; omega : B.yT ≠ B.yT - 1))
        ⟨_, rfl⟩ ⟨_, heq.symm⟩
    let p := (W.vert B.xR (B.yT - 1) hlt).reverse.copy
      (by rw [show B.yT - 1 + 1 = B.yT by have := B.hheight; omega]) rfl
    obtain ⟨w, hadj, rest, hp_eq⟩ := walk_cons_of_ne p hne
    refine ⟨w, ?_, (W.ray B.yT).1 (W.uDown B.xR B.yT), ?_, hadj.symm⟩
    · have hw_sup : w ∈ (W.vert B.xR (B.yT - 1) hlt).support := by
        have h1 : w ∈ p.support := by
          rw [hp_eq]; exact List.mem_cons_of_mem _ rest.start_mem_support
        rw [Walk.support_copy, Walk.support_reverse, List.mem_reverse] at h1
        exact h1
      have hw_not_top : w ≠ (W.ray (B.yT - 1 + 1)).1 (W.uDown B.xR (B.yT - 1 + 1)) := by
        rw [show B.yT - 1 + 1 = B.yT by have := B.hheight; omega]
        exact hadj.ne.symm
      by_cases hbot : w = (W.ray (B.yT - 1)).1 (W.uUp B.xR (B.yT - 1))
      · rw [hbot]
        by_cases hyb : B.yT - 1 = B.yB
        · rw [hyb]; exact Or.inl (Or.inl rfl)
        · exact Or.inl (Or.inr (Set.mem_iUnion₂.mpr
            ⟨B.yT - 1, ⟨by have := B.hheight; omega, by have := B.hheight; omega⟩,
              W.uUp B.xR (B.yT - 1), W.uUp_mem_window _ _, rfl⟩))
      · exact Or.inr (Set.mem_iUnion.mpr
          ⟨B.yT - 1, Set.mem_iUnion.mpr
            ⟨⟨by have := B.hheight; omega, by have := B.hheight; omega⟩,
              ⟨hw_sup, hbot, hw_not_top⟩⟩⟩)
    · refine ⟨W.uDown B.xR B.yT, ⟨?_, le_rfl⟩, rfl⟩
      have h1 := W.hi_lt_lo (show B.yT ≤ B.xL by have := B.hoct; omega)
        (show B.xL < B.xR by have := B.hwidth; omega)
      have h2 := (W.uDown_mem_window B.xL B.yT).2
      have h3 := (W.uDown_mem_window B.xR B.yT).1
      omega
  · -- 2 (T) → 3 (L)
    have hlt : W.uDown B.xL B.yT < W.uDown B.xR B.yT := by
      have h1 := W.hi_lt_lo (show B.yT ≤ B.xL by have := B.hoct; omega)
        (show B.xL < B.xR by have := B.hwidth; omega)
      have h2 := (W.uDown_mem_window B.xL B.yT).2
      have h3 := (W.uDown_mem_window B.xR B.yT).1
      omega
    refine ⟨(W.ray B.yT).1 (W.uDown B.xL B.yT + 1),
      ⟨W.uDown B.xL B.yT + 1, ⟨by omega, by omega⟩, rfl⟩,
      (W.ray B.yT).1 (W.uDown B.xL B.yT), Or.inl (Or.inl rfl),
      ((W.ray B.yT).adj (W.uDown B.xL B.yT)).symm⟩
  · -- 3 (L) → 0 (B)
    have hlt : B.yB < B.xL := by have := B.hheight; have := B.hoct; omega
    have hne : (W.ray B.yB).1 (W.uUp B.xL B.yB) ≠
        (W.ray (B.yB + 1)).1 (W.uDown B.xL (B.yB + 1)) := fun heq ↦
      Set.disjoint_left.mp (W.ray_disjoint (by omega : B.yB ≠ B.yB + 1))
        ⟨_, rfl⟩ ⟨_, heq.symm⟩
    obtain ⟨w, hadj, rest, hp_eq⟩ := walk_cons_of_ne (W.vert B.xL B.yB hlt) hne
    refine ⟨w, ?_, (W.ray B.yB).1 (W.uUp B.xL B.yB), ?_, hadj.symm⟩
    · have hw_sup : w ∈ (W.vert B.xL B.yB hlt).support := by
        rw [hp_eq]; exact List.mem_cons_of_mem _ rest.start_mem_support
      by_cases htop : w = (W.ray (B.yB + 1)).1 (W.uDown B.xL (B.yB + 1))
      · rw [htop]
        by_cases hyt : B.yB + 1 = B.yT
        · rw [hyt]; exact Or.inl (Or.inl rfl)
        · exact Or.inl (Or.inr (Set.mem_iUnion₂.mpr
            ⟨B.yB + 1, ⟨by omega, by have := B.hheight; omega⟩,
              W.uDown B.xL (B.yB + 1), W.uDown_mem_window _ _, rfl⟩))
      · exact Or.inr (Set.mem_iUnion.mpr
          ⟨B.yB, Set.mem_iUnion.mpr
            ⟨⟨le_rfl, by have := B.hheight; omega⟩, ⟨hw_sup, hadj.ne.symm, htop⟩⟩⟩)
    · refine ⟨W.uUp B.xL B.yB, ⟨le_rfl, ?_⟩, rfl⟩
      have h1 := W.hi_lt_lo (show B.yB ≤ B.xL by have := B.hheight; have := B.hoct; omega)
        (show B.xL < B.xR by have := B.hwidth; omega)
      have h2 := (W.uUp_mem_window B.xL B.yB).2
      have h3 := (W.uUp_mem_window B.xR B.yB).1
      omega

/-- `BrickWall.boxCycle W B` is connected in `G`. -/
theorem BrickWall.boxCycle_connected (W : BrickWall G) (B : BoxSpec) :
    (G.induce (BrickWall.boxCycle W B)).Connected := by
  have hsub := BrickWall.boxSide_subset_boxCycle W B
  have hreach_side : ∀ (s : Fin 4) {u v : BrickWall.boxCycle W B},
      u.1 ∈ BrickWall.boxSide W B s → v.1 ∈ BrickWall.boxSide W B s →
      (G.induce (BrickWall.boxCycle W B)).Reachable u v := by
    intro s u v hu hv
    obtain ⟨p⟩ := (BrickWall.boxSide_connected W B s) ⟨u.1, hu⟩ ⟨v.1, hv⟩
    let ι : G.induce (BrickWall.boxSide W B s) →g G.induce (BrickWall.boxCycle W B) :=
      { toFun := fun x ↦ ⟨x.1, hsub s x.2⟩, map_rel' := id }
    exact ⟨p.map ι⟩
  have hlink : ∀ (s : Fin 4) (u v : BrickWall.boxCycle W B),
      u.1 ∈ BrickWall.boxSide W B s → v.1 ∈ BrickWall.boxSide W B (finRotate 4 s) →
      (G.induce (BrickWall.boxCycle W B)).Reachable u v := by
    intro s u v hu hv
    obtain ⟨a, ha, b, hb, hab⟩ := BrickWall.boxSide_adj_next W B s
    exact ((hreach_side s hu ha).trans (Adj.reachable (show (G.induce (BrickWall.boxCycle W B)).Adj
      ⟨a, hsub _ ha⟩ ⟨b, hsub _ hb⟩ from hab))).trans (hreach_side _ hb hv)
  obtain ⟨u₀, hu₀, _, _, _⟩ := BrickWall.boxSide_adj_next W B 0
  let base : BrickWall.boxCycle W B := ⟨u₀, hsub 0 hu₀⟩
  refine (connected_iff _).mpr ⟨fun u v ↦ ?_, ⟨base⟩⟩
  have hto_base : ∀ u : BrickWall.boxCycle W B,
      (G.induce (BrickWall.boxCycle W B)).Reachable base u := by
    intro u
    obtain ⟨u₁, hu₁, _, _, _⟩ := BrickWall.boxSide_adj_next W B 1
    obtain ⟨u₂, hu₂, _, _, _⟩ := BrickWall.boxSide_adj_next W B 2
    rcases u.2 with ((h0 | h1) | h2) | h3
    · exact hreach_side 0 hu₀ h0
    · exact hlink 0 base u hu₀ h1
    · exact (hlink 0 base ⟨u₁, hsub 1 hu₁⟩ hu₀ hu₁).trans (hlink 1 ⟨u₁, hsub 1 hu₁⟩ u hu₁ h2)
    · exact ((hlink 0 base ⟨u₁, hsub 1 hu₁⟩ hu₀ hu₁).trans
        (hlink 1 ⟨u₁, hsub 1 hu₁⟩ ⟨u₂, hsub 2 hu₂⟩ hu₁ hu₂)).trans
        (hlink 2 ⟨u₂, hsub 2 hu₂⟩ u hu₂ h3)
  exact (hto_base u).symm.trans (hto_base v)

/-- `BrickWall.boxInt W B` is connected in `G` whenever `B` has width and height at least `2`. -/
theorem BrickWall.boxInt_connected (W : BrickWall G) (B : BoxSpec)
    (hx : B.xL + 2 ≤ B.xR) (hy : B.yB + 2 ≤ B.yT) :
    (G.induce (BrickWall.boxInt W B)).Connected := by
  have lift_reach : ∀ {u v : BrickWall.boxInt W B} (p : G.Walk u.1 v.1),
      (∀ z ∈ p.support, z ∈ BrickWall.boxInt W B) →
      (G.induce (BrickWall.boxInt W B)).Reachable u v := fun p hp ↦
    ⟨liftWalkInduce p hp⟩
  let baseV : V := (W.ray (B.yB + 1)).1 (W.lo (B.xL + 1) (B.yB + 1))
  have hbase_mem : baseV ∈ BrickWall.boxInt W B :=
    BrickWall.node_subset_boxInt W B (by omega) (by omega) (by omega)
      (by omega) ⟨W.lo _ _, ⟨le_rfl, W.lo_le_hi _ _⟩, rfl⟩
  let base : BrickWall.boxInt W B := ⟨baseV, hbase_mem⟩
  have hreach_node : ∀ {x y : ℕ} (hx1 : B.xL < x) (hx2 : x < B.xR)
      (hy1 : B.yB < y) (hy2 : y < B.yT) {z : V} (hz : z ∈ W.node x y),
      (G.induce (BrickWall.boxInt W B)).Reachable base
        ⟨z, BrickWall.node_subset_boxInt W B hx1 hx2 hy1 hy2 hz⟩ := by
    intro x y hx1 hx2 hy1 hy2 z hz
    let w1 := octHoriz (B.yB + 1) (B.xL + 1) x
      (by have := B.hoct; omega) (by have := B.hoct; omega)
    let w2 := octVert x (B.yB + 1) y
      (by have := B.hoct; omega) (by have := B.hoct; omega)
    let w := w1.append w2
    obtain ⟨P, hP⟩ := W.exists_liftOctWalk w
      ⟨W.lo _ _, ⟨le_rfl, W.lo_le_hi _ _⟩, rfl⟩ hz
    refine lift_reach P fun u hu ↦ ?_
    rcases hP u hu with hN | hE
    · simp only [Set.mem_iUnion] at hN
      obtain ⟨a, ha, hua⟩ := hN
      rw [Walk.mem_support_append_iff, mem_support_octHoriz, mem_support_octVert] at ha
      rcases ha with ⟨_, _, _⟩ | ⟨_, _, _⟩
      · exact BrickWall.node_subset_boxInt W B (by omega) (by omega) (by omega)
          (by omega) hua
      · exact BrickWall.node_subset_boxInt W B (by omega) (by omega) (by omega) (by omega) hua
    · simp only [Set.mem_iUnion] at hE
      obtain ⟨e, he, hue⟩ := hE
      have he_mem : e ∈ w1.darts ∨ e ∈ w2.darts := by
        simpa [w, Walk.darts_append] using he
      rcases W.edgeOpen_mem_cases hue with ⟨c1, c2, hH⟩ | ⟨c1, c2, hH⟩ | ⟨hl, c1, c2, hV⟩ |
          ⟨hl, c1, c2, hV⟩
      · obtain ⟨k, ⟨hk1, hk2⟩, rfl⟩ := hH
        rcases he_mem with he1 | he2
        · obtain ⟨hs1, hs2⟩ := walk_darts_mem_support w1 e he1
          rw [mem_support_octHoriz] at hs1 hs2
          left; simp only [Set.mem_iUnion]
          have ha := W.hi_le_hi (show e.fst.2 ≤ B.xL by have := B.hoct; omega)
            (show B.xL ≤ e.fst.1 by omega)
          have hb := W.lo_le_lo (show e.fst.2 ≤ e.fst.1 + 1 by have := B.hoct; omega)
            (show e.fst.1 + 1 ≤ B.xR by omega)
          exact ⟨e.fst.2, ⟨by omega, by omega⟩, k, ⟨by omega, by omega⟩, rfl⟩
        · obtain ⟨hs1, hs2⟩ := walk_darts_mem_support w2 e he2
          rw [mem_support_octVert] at hs1 hs2; omega
      · obtain ⟨k, ⟨hk1, hk2⟩, rfl⟩ := hH
        rcases he_mem with he1 | he2
        · obtain ⟨hs1, hs2⟩ := walk_darts_mem_support w1 e he1
          rw [mem_support_octHoriz] at hs1 hs2
          left; simp only [Set.mem_iUnion]
          have ha := W.hi_le_hi (show e.snd.2 ≤ B.xL by have := B.hoct; omega)
            (show B.xL ≤ e.snd.1 by omega)
          have hb := W.lo_le_lo (show e.snd.2 ≤ e.snd.1 + 1 by have := B.hoct; omega)
            (show e.snd.1 + 1 ≤ B.xR by omega)
          exact ⟨e.snd.2, ⟨by omega, by omega⟩, k, ⟨by omega, by omega⟩, rfl⟩
        · obtain ⟨hs1, hs2⟩ := walk_darts_mem_support w2 e he2
          rw [mem_support_octVert] at hs1 hs2; omega
      · rcases he_mem with he1 | he2
        · obtain ⟨hs1, hs2⟩ := walk_darts_mem_support w1 e he1
          rw [mem_support_octHoriz] at hs1 hs2; omega
        · obtain ⟨hs1, hs2⟩ := walk_darts_mem_support w2 e he2
          rw [mem_support_octVert] at hs1 hs2
          right; simp only [Set.mem_iUnion]
          exact ⟨e.fst.1, e.fst.2, ⟨by omega, by omega, by omega, by omega⟩, hV⟩
      · rcases he_mem with he1 | he2
        · obtain ⟨hs1, hs2⟩ := walk_darts_mem_support w1 e he1
          rw [mem_support_octHoriz] at hs1 hs2; omega
        · obtain ⟨hs1, hs2⟩ := walk_darts_mem_support w2 e he2
          rw [mem_support_octVert] at hs1 hs2
          right; simp only [Set.mem_iUnion]
          exact ⟨e.snd.1, e.snd.2, ⟨by omega, by omega, by omega, by omega⟩, hV⟩
  refine (connected_iff _).mpr ⟨fun u v ↦ ?_, ⟨base⟩⟩
  have hto_base : ∀ u : BrickWall.boxInt W B,
      (G.induce (BrickWall.boxInt W B)).Reachable base u := by
    rintro ⟨z, hH | hV⟩
    · simp only [Set.mem_iUnion] at hH
      obtain ⟨y, ⟨hy1, hy2⟩, k, ⟨hk1, hk2⟩, rfl⟩ := hH
      have hmid_lo := W.hi_lt_lo (show y ≤ B.xL by have := B.hoct; omega)
        (by omega : B.xL < B.xL + 1)
      have hmid_hi := W.hi_lt_lo (show y ≤ B.xL + 1 by have := B.hoct; omega)
        (by omega : B.xL + 1 < B.xR)
      let pw := (W.ray y).walkBetween (W.lo (B.xL + 1) y) k
      have hr : (G.induce (BrickWall.boxInt W B)).Reachable
          ⟨(W.ray y).1 (W.lo (B.xL + 1) y),
            BrickWall.node_subset_boxInt W B (by omega) (by omega) hy1 hy2
              ⟨W.lo _ _, ⟨le_rfl, W.lo_le_hi _ _⟩, rfl⟩⟩
          ⟨(W.ray y).1 k, Or.inl hH⟩ :=
        lift_reach pw fun w hw ↦ by
          obtain ⟨t, ht1, ht2, rfl⟩ := (W.ray y).support_walkBetween_subset _ _ w hw
          left; simp only [Set.mem_iUnion]
          have hlo_hi := W.lo_le_hi (B.xL + 1) y
          exact ⟨y, ⟨hy1, hy2⟩, t, ⟨by omega, by omega⟩, rfl⟩
      exact (hreach_node (by omega) (by omega) hy1 hy2
        ⟨W.lo _ _, ⟨le_rfl, W.lo_le_hi _ _⟩, rfl⟩).trans hr
    · simp only [Set.mem_iUnion] at hV
      obtain ⟨x, y, ⟨hx1, hx2, hy1, hy2⟩, hzv, hza, hzb⟩ := hV
      by_cases hyb : y = B.yB
      · subst hyb
        obtain ⟨pw, hpw⟩ := BrickWall.vert_walk_to_top W (by have := B.hoct; omega) hzv hza
        have hr : (G.induce (BrickWall.boxInt W B)).Reachable ⟨z, Or.inr hV⟩
            ⟨(W.ray (B.yB + 1)).1 (W.uDown x (B.yB + 1)),
              BrickWall.node_subset_boxInt W B hx1 hx2 (by omega) (by omega)
                ⟨W.uDown _ _, W.uDown_mem_window _ _, rfl⟩⟩ :=
          lift_reach pw fun w hw ↦ by
            rcases hpw w hw with hint | rfl
            · right; simp only [Set.mem_iUnion]
              exact ⟨x, B.yB, ⟨hx1, hx2, le_rfl, hy2⟩, hint⟩
            · exact BrickWall.node_subset_boxInt W B hx1 hx2 (by omega) (by omega)
                ⟨W.uDown _ _, W.uDown_mem_window _ _, rfl⟩
        exact (hreach_node hx1 hx2 (by omega) (by omega)
          ⟨W.uDown _ _, W.uDown_mem_window _ _, rfl⟩).trans hr.symm
      · obtain ⟨pw, hpw⟩ := BrickWall.vert_walk_to_bot W (by have := B.hoct; omega) hzv hzb
        have hr : (G.induce (BrickWall.boxInt W B)).Reachable ⟨z, Or.inr hV⟩
            ⟨(W.ray y).1 (W.uUp x y),
              BrickWall.node_subset_boxInt W B hx1 hx2 (by omega) hy2
                ⟨W.uUp _ _, W.uUp_mem_window _ _, rfl⟩⟩ :=
          lift_reach pw fun w hw ↦ by
            rcases hpw w hw with hint | rfl
            · right; simp only [Set.mem_iUnion]
              exact ⟨x, y, ⟨hx1, hx2, hy1, hy2⟩, hint⟩
            · exact BrickWall.node_subset_boxInt W B hx1 hx2 (by omega) hy2
                ⟨W.uUp _ _, W.uUp_mem_window _ _, rfl⟩
        exact (hreach_node hx1 hx2 (by omega) hy2
          ⟨W.uUp _ _, W.uUp_mem_window _ _, rfl⟩).trans hr.symm
  exact (hto_base u).symm.trans (hto_base v)

/-- Three pairwise vertex-disjoint radial paths from a concentric inner `boxCycle`
(radius `2 ≤ t₁`) to any chosen side `s : Fin 4` of the outer `boxCycle` (radius `t₂ > t₁`),
lying inside `boxInt W B₂` except for their final vertex in `boxSide W B₂ s`. -/
theorem BrickWall.exists_three_radial_paths (W : BrickWall G) (xc yc : ℕ)
    {t₁ t₂ : ℕ} (ht₁ : 2 ≤ t₁) (h12 : t₁ < t₂)
    (hy : t₂ ≤ yc) (hoct : yc + t₂ < xc - t₂) (s : Fin 4) :
    let B₁ := BoxSpec.centered xc yc t₁ (by omega) (by omega) (by omega)
    let B₂ := BoxSpec.centered xc yc t₂ (by omega) hy hoct
    ∃ (a b : Fin 3 → V) (P : ∀ i : Fin 3, G.Walk (a i) (b i)),
      (∀ i, a i ∈ BrickWall.boxCycle W B₁) ∧
      (∀ i, b i ∈ BrickWall.boxSide W B₂ s) ∧
      (∀ i, ∀ z ∈ (P i).support, z = b i ∨ z ∈ BrickWall.boxInt W B₂) ∧
      Pairwise (fun i j ↦ (P i).support.Disjoint (P j).support) := by
  intro B₁ B₂
  have hcol_disj : ∀ (i j : Fin 3) (x₁ x₂ : ℕ), x₁ = xc - 1 + i.1 → x₂ = xc - 1 + j.1 →
      i ≠ j → ∀ (z : V),
        (z ∈ (⋃ y ≤ yc + t₂, W.node x₁ y) ∪
          (⋃ y : ℕ, ⋃ (h : y < x₁), W.vertInt x₁ y h)) →
        (z ∈ (⋃ y ≤ yc + t₂, W.node x₂ y) ∪
          (⋃ y : ℕ, ⋃ (h : y < x₂), W.vertInt x₂ y h)) → False := by
    intro i j x₁ x₂ hx₁ hx₂ hij z h1 h2
    have hne : x₁ ≠ x₂ := fun h ↦ hij (Fin.ext (by omega))
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · simp only [Set.mem_iUnion] at h1 h2
      obtain ⟨y₁, hy₁, hz₁⟩ := h1; obtain ⟨y₂, hy₂, hz₂⟩ := h2
      exact Set.disjoint_left.mp
        (W.node_disjoint (by omega) (by omega) (fun h ↦ hne (congrArg Prod.fst h))) hz₁ hz₂
    · simp only [Set.mem_iUnion] at h1 h2
      obtain ⟨_, _, hz₁⟩ := h1; obtain ⟨_, hy₂, hz₂⟩ := h2
      exact Set.disjoint_left.mp (W.vertInt_disjoint_node hy₂) hz₂ hz₁
    · simp only [Set.mem_iUnion] at h1 h2
      obtain ⟨_, hy₁, hz₁⟩ := h1; obtain ⟨_, _, hz₂⟩ := h2
      exact Set.disjoint_left.mp (W.vertInt_disjoint_node hy₁) hz₁ hz₂
    · simp only [Set.mem_iUnion] at h1 h2
      obtain ⟨_, hy₁, hz₁⟩ := h1; obtain ⟨_, hy₂, hz₂⟩ := h2
      exact Set.disjoint_left.mp
        (W.vertInt_disjoint_vertInt hy₁ hy₂ (fun h ↦ hne (congrArg Prod.fst h))) hz₁ hz₂
  fin_cases s
  · -- Side 0 (`B`): 3 vertical columns `xc - 1 + i`, going from `y = yc - t₁` down to `yc - t₂`.
    have hP : ∀ i : Fin 3,
        ∃ (a b : V) (p : G.Walk a b),
          a ∈ BrickWall.boxCycle W B₁ ∧ b ∈ BrickWall.boxSide W B₂ 0 ∧
          (∀ z ∈ p.support, z = b ∨ z ∈ BrickWall.boxInt W B₂) ∧
          (∀ z ∈ p.support, z ∈ (⋃ y ≤ yc + t₂, W.node (xc - 1 + i.1) y) ∪
            (⋃ y : ℕ, ⋃ (h : y < xc - 1 + i.1), W.vertInt (xc - 1 + i.1) y h)) := by
      intro i
      let x := xc - 1 + i.1
      let a : V := (W.ray (yc - t₁)).1 (W.uUp x (yc - t₁))
      let b : V := (W.ray (yc - t₂)).1 (W.uUp x (yc - t₂))
      have ha : a ∈ BrickWall.boxCycle W B₁ := by
        left; left; left
        refine ⟨W.uUp x (yc - t₁), ⟨?_, ?_⟩, rfl⟩
        · dsimp only [B₁, BoxSpec.centered]
          have h1 := W.hi_lt_lo (show yc - t₁ ≤ xc - t₁ by omega) (show xc - t₁ < x by omega)
          have h2 := (W.uUp_mem_window (xc - t₁) (yc - t₁)).2
          have h3 := (W.uUp_mem_window x (yc - t₁)).1; omega
        · dsimp only [B₁, BoxSpec.centered]
          have h1 := W.hi_lt_lo (show yc - t₁ ≤ x by omega) (show x < xc + t₁ by omega)
          have h2 := (W.uUp_mem_window x (yc - t₁)).2
          have h3 := (W.uUp_mem_window (xc + t₁) (yc - t₁)).1; omega
      have hb : b ∈ BrickWall.boxSide W B₂ 0 := by
        change b ∈ BrickWall.boxSideB W B₂
        refine ⟨W.uUp x (yc - t₂), ⟨?_, ?_⟩, rfl⟩
        · dsimp only [B₂, BoxSpec.centered]
          have h1 := W.hi_lt_lo (show yc - t₂ ≤ xc - t₂ by omega) (show xc - t₂ < x by omega)
          have h2 := (W.uUp_mem_window (xc - t₂) (yc - t₂)).2
          have h3 := (W.uUp_mem_window x (yc - t₂)).1; omega
        · dsimp only [B₂, BoxSpec.centered]
          have h1 := W.hi_lt_lo (show yc - t₂ ≤ x by omega) (show x < xc + t₂ by omega)
          have h2 := (W.uUp_mem_window x (yc - t₂)).2
          have h3 := (W.uUp_mem_window (xc + t₂) (yc - t₂)).1; omega
      let w := octVert x (yc - t₁) (yc - t₂ + 1) (by omega) (by omega)
      obtain ⟨p1, hp1⟩ := W.exists_liftOctWalk w
        ⟨W.uUp x _, W.uUp_mem_window _ _, rfl⟩
        ⟨W.uDown x (yc - t₂ + 1), W.uDown_mem_window _ _, rfl⟩
      let p2 : G.Walk ((W.ray (yc - t₂ + 1)).1 (W.uDown x (yc - t₂ + 1))) b :=
        (W.vert x (yc - t₂) (by omega)).reverse
      refine ⟨a, b, p1.append p2, ha, hb, fun z hz ↦ ?_, fun z hz ↦ ?_⟩
      · rw [Walk.mem_support_append_iff] at hz
        rcases hz with h1 | h2
        · right
          rcases hp1 z h1 with hN | hE
          · simp only [Set.mem_iUnion] at hN
            obtain ⟨q, hq, hzq⟩ := hN; rw [mem_support_octVert] at hq
            exact BrickWall.node_subset_boxInt W B₂ (by dsimp [B₂, BoxSpec.centered]; omega)
              (by dsimp [B₂, BoxSpec.centered]; omega) (by dsimp [B₂, BoxSpec.centered]; omega)
              (by dsimp [B₂, BoxSpec.centered]; omega) hzq
          · simp only [Set.mem_iUnion] at hE
            obtain ⟨e, he, hze⟩ := hE
            obtain ⟨hs1, hs2⟩ := walk_darts_mem_support w e he
            rw [mem_support_octVert] at hs1 hs2
            rcases W.edgeOpen_mem_cases hze with ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _, hV⟩ |
                ⟨_, _, _, hV⟩
            · omega
            · omega
            · right; simp only [Set.mem_iUnion]
              exact ⟨e.fst.1, e.fst.2, ⟨by dsimp [B₂, BoxSpec.centered]; omega,
                by dsimp [B₂, BoxSpec.centered]; omega, by dsimp [B₂, BoxSpec.centered]; omega,
                by dsimp [B₂, BoxSpec.centered]; omega⟩, hV⟩
            · right; simp only [Set.mem_iUnion]
              exact ⟨e.snd.1, e.snd.2, ⟨by dsimp [B₂, BoxSpec.centered]; omega,
                by dsimp [B₂, BoxSpec.centered]; omega, by dsimp [B₂, BoxSpec.centered]; omega,
                by dsimp [B₂, BoxSpec.centered]; omega⟩, hV⟩
        · rw [Walk.support_reverse, List.mem_reverse] at h2
          by_cases hzb : z = b
          · exact Or.inl hzb
          · right
            by_cases hzt : z = (W.ray (yc - t₂ + 1)).1 (W.uDown x (yc - t₂ + 1))
            · rw [hzt]
              exact BrickWall.node_subset_boxInt W B₂ (by dsimp [B₂, BoxSpec.centered]; omega)
                (by dsimp [B₂, BoxSpec.centered]; omega) (by dsimp [B₂, BoxSpec.centered]; omega)
                (by dsimp [B₂, BoxSpec.centered]; omega)
                ⟨W.uDown x _, W.uDown_mem_window _ _, rfl⟩
            · right; simp only [Set.mem_iUnion]
              exact ⟨x, yc - t₂, ⟨by dsimp [B₂, BoxSpec.centered]; omega,
                by dsimp [B₂, BoxSpec.centered]; omega, by dsimp [B₂, BoxSpec.centered]; omega,
                by dsimp [B₂, BoxSpec.centered]; omega⟩, ⟨h2, hzb, hzt⟩⟩
      · rw [Walk.mem_support_append_iff] at hz
        rcases hz with h1 | h2
        · rcases hp1 z h1 with hN | hE
          · simp only [Set.mem_iUnion] at hN
            obtain ⟨q, hq, hzq⟩ := hN; rw [mem_support_octVert] at hq
            left; simp only [Set.mem_iUnion]
            exact ⟨q.2, by omega, by change z ∈ W.node x q.2; rw [← hq.1]; exact hzq⟩
          · simp only [Set.mem_iUnion] at hE
            obtain ⟨e, he, hze⟩ := hE
            obtain ⟨hs1, hs2⟩ := walk_darts_mem_support w e he
            rw [mem_support_octVert] at hs1 hs2
            rcases W.edgeOpen_mem_cases hze with ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨hl, _, _, hV⟩ |
                ⟨hl, _, _, hV⟩
            · omega
            · omega
            · right; simp only [Set.mem_iUnion]
              refine ⟨e.fst.2, by omega, ?_⟩
              have heq : e.fst.1 = xc - 1 + i.1 := hs1.1
              simpa only [heq] using hV
            · right; simp only [Set.mem_iUnion]
              refine ⟨e.snd.2, by omega, ?_⟩
              have heq : e.snd.1 = xc - 1 + i.1 := hs2.1
              simpa only [heq] using hV
        · rw [Walk.support_reverse, List.mem_reverse] at h2
          by_cases hzb : z = b
          · left; simp only [Set.mem_iUnion]
            exact ⟨yc - t₂, by omega, hzb ▸ ⟨W.uUp x _, W.uUp_mem_window _ _, rfl⟩⟩
          · by_cases hzt : z = (W.ray (yc - t₂ + 1)).1 (W.uDown x (yc - t₂ + 1))
            · left; simp only [Set.mem_iUnion]
              exact ⟨yc - t₂ + 1, by omega, hzt ▸ ⟨W.uDown x _, W.uDown_mem_window _ _, rfl⟩⟩
            · right; simp only [Set.mem_iUnion]
              exact ⟨yc - t₂, by omega, ⟨h2, hzb, hzt⟩⟩
    choose a b P ha hb hint hcol using hP
    exact ⟨a, b, P, ha, hb, hint, fun i j hij ↦ List.disjoint_left.mpr fun z hzi hzj ↦
      hcol_disj i j _ _ rfl rfl hij z (hcol i z hzi) (hcol j z hzj)⟩
  · -- Side 1 (`R`): 3 horizontal rows `yc - 1 + i`, going right from `xc + t₁` to `xc + t₂`.
    let y : Fin 3 → ℕ := fun i ↦ yc - 1 + i.1
    let a : Fin 3 → V := fun i ↦ (W.ray (y i)).1 (W.hi (xc + t₁) (y i))
    let b : Fin 3 → V := fun i ↦ (W.ray (y i)).1 (W.lo (xc + t₂) (y i))
    have hle : ∀ i : Fin 3, W.hi (xc + t₁) (y i) ≤ W.lo (xc + t₂) (y i) := fun i ↦
      le_of_lt (W.hi_lt_lo (by dsimp [y]; omega) (by omega))
    let P : ∀ i : Fin 3, G.Walk (a i) (b i) := fun i ↦ (W.ray (y i)).walkOfLe (hle i)
    refine ⟨a, b, P, fun i ↦ ?_, fun i ↦ ?_, fun i z hz ↦ ?_, fun i j hij ↦ ?_⟩
    · left; left; right
      exact Or.inl (Or.inr (Set.mem_iUnion₂.mpr
        ⟨y i, ⟨by dsimp [B₁, BoxSpec.centered, y]; omega,
          by dsimp [B₁, BoxSpec.centered, y]; omega⟩,
          W.hi (xc + t₁) (y i), ⟨W.lo_le_hi _ _, le_rfl⟩, rfl⟩))
    · change b i ∈ BrickWall.boxSideR W B₂
      exact Or.inl (Or.inr (Set.mem_iUnion₂.mpr
        ⟨y i, ⟨by dsimp [B₂, BoxSpec.centered, y]; omega,
          by dsimp [B₂, BoxSpec.centered, y]; omega⟩,
          W.lo (xc + t₂) (y i), ⟨le_rfl, W.lo_le_hi _ _⟩, rfl⟩))
    · obtain ⟨k, hk1, hk2, rfl⟩ := (W.ray (y i)).support_walkOfLe_subset (hle i) z hz
      by_cases heq : k = W.lo (xc + t₂) (y i)
      · exact Or.inl (congrArg (W.ray (y i)).1 heq)
      · right; left; simp only [Set.mem_iUnion]
        have hltL := W.hi_lt_lo (show y i ≤ B₂.xL by dsimp [B₂, BoxSpec.centered, y]; omega)
          (show B₂.xL < xc + t₁ by dsimp [B₂, BoxSpec.centered]; omega)
        have hmid := W.lo_le_hi (xc + t₁) (y i)
        refine ⟨y i, ⟨by dsimp [B₂, BoxSpec.centered, y]; omega,
          by dsimp [B₂, BoxSpec.centered, y]; omega⟩, k, ⟨?_, ?_⟩, rfl⟩
        · omega
        · dsimp only [B₂, BoxSpec.centered]; omega
    · dsimp only; rw [List.disjoint_left]; intro z hz1 hz2
      exact Set.disjoint_left.mp
        (W.ray_disjoint (show y i ≠ y j by dsimp [y]; intro h; exact hij (Fin.ext (by omega))))
        ((W.ray (y i)).mem_range_of_mem_support_walkOfLe (hle i) hz1)
        ((W.ray (y j)).mem_range_of_mem_support_walkOfLe (hle j) hz2)
  · -- Side 2 (`T`): 3 vertical columns `xc - 1 + i`, going up from `yc + t₁` to `yc + t₂`.
    have hP : ∀ i : Fin 3,
        ∃ (a b : V) (p : G.Walk a b),
          a ∈ BrickWall.boxCycle W B₁ ∧ b ∈ BrickWall.boxSide W B₂ 2 ∧
          (∀ z ∈ p.support, z = b ∨ z ∈ BrickWall.boxInt W B₂) ∧
          (∀ z ∈ p.support, z ∈ (⋃ y ≤ yc + t₂, W.node (xc - 1 + i.1) y) ∪
            (⋃ y : ℕ, ⋃ (h : y < xc - 1 + i.1), W.vertInt (xc - 1 + i.1) y h)) := by
      intro i
      let x := xc - 1 + i.1
      let a : V := (W.ray (yc + t₁)).1 (W.uDown x (yc + t₁))
      let b : V := (W.ray (yc + t₂)).1 (W.uDown x (yc + t₂))
      have ha : a ∈ BrickWall.boxCycle W B₁ := by
        left; right
        refine ⟨W.uDown x (yc + t₁), ⟨?_, ?_⟩, rfl⟩
        · dsimp only [B₁, BoxSpec.centered]
          have h1 := W.hi_lt_lo (show yc + t₁ ≤ xc - t₁ by omega) (show xc - t₁ < x by omega)
          have h2 := (W.uDown_mem_window (xc - t₁) (yc + t₁)).2
          have h3 := (W.uDown_mem_window x (yc + t₁)).1; omega
        · dsimp only [B₁, BoxSpec.centered]
          have h1 := W.hi_lt_lo (show yc + t₁ ≤ x by omega) (show x < xc + t₁ by omega)
          have h2 := (W.uDown_mem_window x (yc + t₁)).2
          have h3 := (W.uDown_mem_window (xc + t₁) (yc + t₁)).1; omega
      have hb : b ∈ BrickWall.boxSide W B₂ 2 := by
        change b ∈ BrickWall.boxSideT W B₂
        refine ⟨W.uDown x (yc + t₂), ⟨?_, ?_⟩, rfl⟩
        · dsimp only [B₂, BoxSpec.centered]
          have h1 := W.hi_lt_lo (show yc + t₂ ≤ xc - t₂ by omega) (show xc - t₂ < x by omega)
          have h2 := (W.uDown_mem_window (xc - t₂) (yc + t₂)).2
          have h3 := (W.uDown_mem_window x (yc + t₂)).1; omega
        · dsimp only [B₂, BoxSpec.centered]
          have h1 := W.hi_lt_lo (show yc + t₂ ≤ x by omega) (show x < xc + t₂ by omega)
          have h2 := (W.uDown_mem_window x (yc + t₂)).2
          have h3 := (W.uDown_mem_window (xc + t₂) (yc + t₂)).1; omega
      let w := octVert x (yc + t₁) (yc + t₂ - 1) (by omega) (by omega)
      obtain ⟨p1, hp1⟩ := W.exists_liftOctWalk w
        ⟨W.uDown x _, W.uDown_mem_window _ _, rfl⟩
        ⟨W.uUp x (yc + t₂ - 1), W.uUp_mem_window _ _, rfl⟩
      let p2 : G.Walk ((W.ray (yc + t₂ - 1)).1 (W.uUp x (yc + t₂ - 1))) b :=
        (W.vert x (yc + t₂ - 1) (by omega)).copy rfl
          (by rw [show yc + t₂ - 1 + 1 = yc + t₂ by omega])
      refine ⟨a, b, p1.append p2, ha, hb, fun z hz ↦ ?_, fun z hz ↦ ?_⟩
      · rw [Walk.mem_support_append_iff] at hz
        rcases hz with h1 | h2
        · right
          rcases hp1 z h1 with hN | hE
          · simp only [Set.mem_iUnion] at hN
            obtain ⟨q, hq, hzq⟩ := hN; rw [mem_support_octVert] at hq
            exact BrickWall.node_subset_boxInt W B₂ (by dsimp [B₂, BoxSpec.centered]; omega)
              (by dsimp [B₂, BoxSpec.centered]; omega) (by dsimp [B₂, BoxSpec.centered]; omega)
              (by dsimp [B₂, BoxSpec.centered]; omega) hzq
          · simp only [Set.mem_iUnion] at hE
            obtain ⟨e, he, hze⟩ := hE
            obtain ⟨hs1, hs2⟩ := walk_darts_mem_support w e he
            rw [mem_support_octVert] at hs1 hs2
            rcases W.edgeOpen_mem_cases hze with ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _, hV⟩ |
                ⟨_, _, _, hV⟩
            · omega
            · omega
            · right; simp only [Set.mem_iUnion]
              exact ⟨e.fst.1, e.fst.2, ⟨by dsimp [B₂, BoxSpec.centered]; omega,
                by dsimp [B₂, BoxSpec.centered]; omega, by dsimp [B₂, BoxSpec.centered]; omega,
                by dsimp [B₂, BoxSpec.centered]; omega⟩, hV⟩
            · right; simp only [Set.mem_iUnion]
              exact ⟨e.snd.1, e.snd.2, ⟨by dsimp [B₂, BoxSpec.centered]; omega,
                by dsimp [B₂, BoxSpec.centered]; omega, by dsimp [B₂, BoxSpec.centered]; omega,
                by dsimp [B₂, BoxSpec.centered]; omega⟩, hV⟩
        · rw [Walk.support_copy] at h2
          by_cases hzb : z = b
          · exact Or.inl hzb
          · right
            by_cases hza : z = (W.ray (yc + t₂ - 1)).1 (W.uUp x (yc + t₂ - 1))
            · rw [hza]
              exact BrickWall.node_subset_boxInt W B₂ (by dsimp [B₂, BoxSpec.centered]; omega)
                (by dsimp [B₂, BoxSpec.centered]; omega) (by dsimp [B₂, BoxSpec.centered]; omega)
                (by dsimp [B₂, BoxSpec.centered]; omega)
                ⟨W.uUp x _, W.uUp_mem_window _ _, rfl⟩
            · right; simp only [Set.mem_iUnion]
              have hzb' : z ≠ (W.ray (yc + t₂ - 1 + 1)).1 (W.uDown x (yc + t₂ - 1 + 1)) := by
                rwa [show yc + t₂ - 1 + 1 = yc + t₂ by omega]
              exact ⟨x, yc + t₂ - 1, ⟨by dsimp [B₂, BoxSpec.centered]; omega,
                by dsimp [B₂, BoxSpec.centered]; omega, by dsimp [B₂, BoxSpec.centered]; omega,
                by dsimp [B₂, BoxSpec.centered]; omega⟩, ⟨h2, hza, hzb'⟩⟩
      · rw [Walk.mem_support_append_iff] at hz
        rcases hz with h1 | h2
        · rcases hp1 z h1 with hN | hE
          · simp only [Set.mem_iUnion] at hN
            obtain ⟨q, hq, hzq⟩ := hN; rw [mem_support_octVert] at hq
            left; simp only [Set.mem_iUnion]
            exact ⟨q.2, by omega, by change z ∈ W.node x q.2; rw [← hq.1]; exact hzq⟩
          · simp only [Set.mem_iUnion] at hE
            obtain ⟨e, he, hze⟩ := hE
            obtain ⟨hs1, hs2⟩ := walk_darts_mem_support w e he
            rw [mem_support_octVert] at hs1 hs2
            rcases W.edgeOpen_mem_cases hze with ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨hl, _, _, hV⟩ |
                ⟨hl, _, _, hV⟩
            · omega
            · omega
            · right; simp only [Set.mem_iUnion]
              refine ⟨e.fst.2, by omega, ?_⟩
              have heq : e.fst.1 = xc - 1 + i.1 := hs1.1
              simpa only [heq] using hV
            · right; simp only [Set.mem_iUnion]
              refine ⟨e.snd.2, by omega, ?_⟩
              have heq : e.snd.1 = xc - 1 + i.1 := hs2.1
              simpa only [heq] using hV
        · rw [Walk.support_copy] at h2
          by_cases hzb : z = b
          · left; simp only [Set.mem_iUnion]
            exact ⟨yc + t₂, by omega, hzb ▸ ⟨W.uDown x _, W.uDown_mem_window _ _, rfl⟩⟩
          · by_cases hza : z = (W.ray (yc + t₂ - 1)).1 (W.uUp x (yc + t₂ - 1))
            · left; simp only [Set.mem_iUnion]
              exact ⟨yc + t₂ - 1, by omega, hza ▸ ⟨W.uUp x _, W.uUp_mem_window _ _, rfl⟩⟩
            · right; simp only [Set.mem_iUnion]
              have hzb' : z ≠ (W.ray (yc + t₂ - 1 + 1)).1 (W.uDown x (yc + t₂ - 1 + 1)) := by
                rwa [show yc + t₂ - 1 + 1 = yc + t₂ by omega]
              exact ⟨yc + t₂ - 1, by omega, ⟨h2, hza, hzb'⟩⟩
    choose a b P ha hb hint hcol using hP
    exact ⟨a, b, P, ha, hb, hint, fun i j hij ↦ List.disjoint_left.mpr fun z hzi hzj ↦
      hcol_disj i j _ _ rfl rfl hij z (hcol i z hzi) (hcol j z hzj)⟩
  · -- Side 3 (`L`): 3 horizontal rows `yc - 1 + i`, going left from `xc - t₁` to `xc - t₂`.
    let y : Fin 3 → ℕ := fun i ↦ yc - 1 + i.1
    let a : Fin 3 → V := fun i ↦ (W.ray (y i)).1 (W.lo (xc - t₁) (y i))
    let b : Fin 3 → V := fun i ↦ (W.ray (y i)).1 (W.hi (xc - t₂) (y i))
    have hle : ∀ i : Fin 3, W.hi (xc - t₂) (y i) ≤ W.lo (xc - t₁) (y i) := fun i ↦
      le_of_lt (W.hi_lt_lo (by dsimp [y]; omega) (by omega))
    let P : ∀ i : Fin 3, G.Walk (a i) (b i) := fun i ↦ ((W.ray (y i)).walkOfLe (hle i)).reverse
    refine ⟨a, b, P, fun i ↦ ?_, fun i ↦ ?_, fun i z hz ↦ ?_, fun i j hij ↦ ?_⟩
    · right
      exact Or.inl (Or.inr (Set.mem_iUnion₂.mpr
        ⟨y i, ⟨by dsimp [B₁, BoxSpec.centered, y]; omega,
          by dsimp [B₁, BoxSpec.centered, y]; omega⟩,
          W.lo (xc - t₁) (y i), ⟨le_rfl, W.lo_le_hi _ _⟩, rfl⟩))
    · change b i ∈ BrickWall.boxSideL W B₂
      exact Or.inl (Or.inr (Set.mem_iUnion₂.mpr
        ⟨y i, ⟨by dsimp [B₂, BoxSpec.centered, y]; omega,
          by dsimp [B₂, BoxSpec.centered, y]; omega⟩,
          W.hi (xc - t₂) (y i), ⟨W.lo_le_hi _ _, le_rfl⟩, rfl⟩))
    · rw [Walk.support_reverse, List.mem_reverse] at hz
      obtain ⟨k, hk1, hk2, rfl⟩ := (W.ray (y i)).support_walkOfLe_subset (hle i) z hz
      by_cases heq : k = W.hi (xc - t₂) (y i)
      · exact Or.inl (congrArg (W.ray (y i)).1 heq)
      · right; left; simp only [Set.mem_iUnion]
        have hltR := W.hi_lt_lo (show y i ≤ xc - t₁ by dsimp [y]; omega)
          (show xc - t₁ < B₂.xR by dsimp [B₂, BoxSpec.centered]; omega)
        have hmid := W.lo_le_hi (xc - t₁) (y i)
        refine ⟨y i, ⟨by dsimp [B₂, BoxSpec.centered, y]; omega,
          by dsimp [B₂, BoxSpec.centered, y]; omega⟩, k, ⟨?_, ?_⟩, rfl⟩
        · dsimp only [B₂, BoxSpec.centered]; omega
        · omega
    · dsimp only; rw [List.disjoint_left]; intro z hz1 hz2
      rw [Walk.support_reverse, List.mem_reverse] at hz1 hz2
      exact Set.disjoint_left.mp
        (W.ray_disjoint (show y i ≠ y j by dsimp [y]; intro h; exact hij (Fin.ext (by omega))))
        ((W.ray (y i)).mem_range_of_mem_support_walkOfLe (hle i) hz1)
        ((W.ray (y j)).mem_range_of_mem_support_walkOfLe (hle j) hz2)

-- Non-vacuity witness for a minimal-radius concentric `BoxSpec`.
example : BoxSpec := BoxSpec.centered 5 2 1 (by decide) (by decide) (by decide)

end BoxRegions

end PaperLib.SimpleGraph
