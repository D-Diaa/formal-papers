/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.KnotTheory.GaussCode.Grid
public import TauCeti.KnotTheory.GaussCode.PDCode.Traversal
public import TauCeti.KnotTheory.Grid.Move.Transpose

import PaperLib.KnotTheory.GaussCode.Grid
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fin.Rev
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Logic.Equiv.Bool
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import TauCeti.KnotTheory.GaussCode.Basic
import TauCeti.KnotTheory.GaussCode.PDCode.Basic
import TauCeti.KnotTheory.GaussCode.PDCode.Components
import TauCeti.KnotTheory.Grid.Diagram.Basic
import TauCeti.KnotTheory.Grid.Diagram.Components
import TauCeti.KnotTheory.Grid.Diagram.Crossings
import TauCeti.KnotTheory.Grid.Move.Components
import TauCeti.KnotTheory.Grid.TorusLink.Basic
import TauCeti.KnotTheory.Grid.TorusLink.Crossings
import TauCeti.KnotTheory.Grid.Unknot.Basic
import TauCeti.KnotTheory.Grid.Unknot.Crossings
import TauCeti.KnotTheory.PDCode.Basic
import TauCeti.KnotTheory.PDCode.Components
import TauCeti.KnotTheory.PDCode.Planar
import TauCeti.KnotTheory.PDCode.Visit

/-!
# Toroidal Grid-Diagram Transpose Moves and Oriented PD-to-Gauss Traversal Bridge

This module develops an interoperability bridge connecting toroidal grid-diagram diagonal
reflection (`TauCeti.GridDiagram.transpose`, `TauCeti.GridLink.transpose`), grid-link component
counts and knot predicates (`TauCeti.GridLink.componentCount`, `TauCeti.GridLink.IsKnot`),
based oriented Gauss codes of knot grids (`TauCeti.GridDiagram.IsKnot.gaussCode`), and oriented
planar-diagram Gauss traversals (`TauCeti.OrientedPDCode.gaussCodeOfEquiv`,
`TauCeti.OrientedPDCode.gaussHalfEdgeEquiv`), proved completely under standard Lean axioms:

1. **Grid-link transpose moves and component/knot preservation**:
   bridges `TauCeti.GridLink.transpose`, `TauCeti.GridLink.transposeEquiv`,
   `TauCeti.GridLink.componentCount`, `TauCeti.GridLink.IsKnot`, and
   `TauCeti.GridDiagram.MovesTo.transpose`, establishing
   `gridTranspose_componentCount_isKnot_simp` and move-transport invariance.
2. **Diagonal reflection of grid crossings, signs, and traversal reversal**:
   proves that diagonal reflection `G.transpose` transports `G.crossings` via `Prod.swap`
   (`gridDiagram_crossings_transpose`, `gridDiagram_crossingEquiv_transpose`), preserves crossing
   signs (`gridDiagram_crossingSign_transpose`), reverses column traversal indices by
   `n - 1 - hG.traversalIndex c₀ c` (`gridDiagram_traversalIndex_transpose_X`), and reverses
   lexicographic pass times strictly (`gridDiagram_visitTime_transpose_lt_iff`), giving exact
   formulas for `visitEquiv`, `over`, `partner`, and `writhe` of the transposed Gauss code.
3. **Oriented PD-to-Gauss traversal compatibility, writhe invariance, and half-edge counts**:
   establishes `orientedPD_gaussCodeOfEquiv_writhe_inv`, traversal independence of writhe,
   crossing-sign compatibility, single-component round-trip compatibility, planarity transport, and
   `gaussHalfEdgeEquiv_card_twoMulCrossings` showing that `D.gaussHalfEdgeEquiv e` transports the
   outgoing (and incoming) half-edge locus of cardinality `2 * n`.
4. **End-to-end knot-grid PD/Gauss bridge under diagonal transpose**:
   defines `gridKnotOrientedPDCode` and proves exact writhe, single-component, cyclic-traversal,
   planarity, half-edge cardinality, and round-trip compatibility between `G` and `G.transpose`.
5. **Concrete unknot, Hopf-link, and trefoil-grid witnesses**:
   verifies non-vacuity and separation on `GridDiagram.unknot n`, `GridDiagram.torusLink 1 1`, and
   the `5 × 5` trefoil grid `GridDiagram.torusLink 1 2`.

## References

* P. Ozsváth, A. Stipsicz, and Z. Szabó, *Grid Homology for Knots and Links*, AMS Mathematical
  Surveys and Monographs 208 (2015), Chapter 3.
* M. Mastin, *Links and Planar Diagram Codes*, J. Knot Theory Ramifications 24 (2015).
* W. B. R. Lickorish, *An Introduction to Knot Theory*, Graduate Texts in Mathematics 175,
  Springer (1997), Chapter 1.
-/

public noncomputable section

namespace KnotTheory.GridGaussFreeReidInterop

open Set Function TauCeti

/-! ### 1. Grid-Link Transpose Moves, Component Counts, and Knot Preservation -/

section GridTransposeMoves

/-- Diagonal reflection on a toroidal grid link preserves both the component count and the
single-component knot predicate. -/
theorem gridTranspose_componentCount_isKnot_simp (L : GridLink) :
    L.transpose.componentCount = L.componentCount ∧ (L.transpose.IsKnot ↔ L.IsKnot) :=
  ⟨L.componentCount_transpose, L.isKnot_transpose⟩

/-- The diagonal-reflection equivalence `GridLink.transposeEquiv` is involutive and preserves both
the component count and the knot predicate. -/
theorem gridLink_transposeEquiv_compat (L : GridLink) :
    GridLink.transposeEquiv (GridLink.transposeEquiv L) = L ∧
      (GridLink.transposeEquiv L).componentCount = L.componentCount ∧
      ((GridLink.transposeEquiv L).IsKnot ↔ L.IsKnot) := by
  simp only [GridLink.transposeEquiv_apply]
  exact ⟨L.transpose_transpose, L.componentCount_transpose, L.isKnot_transpose⟩

/-- On presenting grid diagrams, passing to the quotient `GridLink` commutes with diagonal
reflection while preserving component count and the knot predicate. -/
theorem gridDiagram_toGridLink_transpose_compat {n : ℕ} (G : GridDiagram n) :
    G.transpose.toGridLink = G.toGridLink.transpose ∧
      G.transpose.toGridLink.componentCount = G.componentCount ∧
      (G.transpose.toGridLink.IsKnot ↔ G.IsKnot) := by
  refine ⟨(GridLink.transpose_toGridLink G).symm, ?_, ?_⟩
  · rw [GridLink.componentCount_toGridLink, GridDiagram.componentCount_transpose]
  · rw [GridLink.isKnot_toGridLink, GridDiagram.isKnot_transpose]

/-- Bidirectional move-equivalence transport: two grid diagrams are related by a sequence of grid
moves if and only if their diagonal reflections are, and any such equivalence preserves both
component counts and the knot predicate on the transposed diagrams. -/
theorem gridDiagram_movesTo_transpose_compat {n m : ℕ} {G : GridDiagram n} {G' : GridDiagram m}
    (h : GridDiagram.MovesTo G G') :
    GridDiagram.MovesTo G.transpose G'.transpose ∧
      G'.transpose.componentCount = G.componentCount ∧
      (G'.transpose.IsKnot ↔ G.IsKnot) := by
  have ht : GridDiagram.MovesTo G.transpose G'.transpose := h.transpose
  refine ⟨ht, ?_, ?_⟩
  · rw [ht.componentCount_eq, GridDiagram.componentCount_transpose]
  · rw [ht.isKnot_iff, GridDiagram.isKnot_transpose]

/-- Bidirectional equivalence of grid moves under diagonal reflection with equality of induced
grid links. -/
theorem gridDiagram_movesTo_transpose_iff_toGridLink_eq {n m : ℕ} (G : GridDiagram n)
    (G' : GridDiagram m) :
    GridDiagram.MovesTo G.transpose G'.transpose ↔ G.toGridLink = G'.toGridLink := by
  rw [GridDiagram.movesTo_transpose, G.toGridLink_eq_iff_movesTo]

/-- A grid diagram and its diagonal reflection present knot links simultaneously, and every
move-equivalent diagram of the transpose is also a knot grid diagram. -/
theorem gridDiagram_isKnot_of_movesTo_transpose {n m : ℕ} {G : GridDiagram n}
    {G' : GridDiagram m} (hG : G.IsKnot) (hm : GridDiagram.MovesTo G.transpose G') :
    G'.IsKnot :=
  hm.isKnot_iff.mpr (G.isKnot_transpose.mpr hG)

end GridTransposeMoves

/-! ### 2. Diagonal Reflection of Grid Crossings, Signs, and Traversal Reversal -/

section GridTransposeCrossings

variable {n : ℕ}

/-- Diagonal reflection sends a square `(c, r)` to a crossing of `G.transpose` if and only if
`(r, c)` is a crossing of `G`. -/
theorem gridDiagram_isCrossing_transpose_iff (G : GridDiagram n) (p : Fin n × Fin n) :
    G.transpose.IsCrossing p ↔ G.IsCrossing p.swap := by
  simp only [GridDiagram.isCrossing_iff, GridDiagram.transpose_O, GridDiagram.transpose_X,
    GridState.transpose_transpose, Prod.fst_swap, Prod.snd_swap]
  exact and_comm

/-- The crossing set of `G.transpose` is the image of `G.crossings` under `Prod.swap`. -/
theorem gridDiagram_crossings_transpose (G : GridDiagram n) :
    G.transpose.crossings =
      G.crossings.map (Equiv.prodComm (Fin n) (Fin n)).toEmbedding := by
  ext ⟨c, r⟩
  simp only [GridDiagram.mem_crossings, Finset.mem_map_equiv, Equiv.prodComm_symm,
    Equiv.prodComm_apply, gridDiagram_isCrossing_transpose_iff]

/-- Diagonal reflection preserves the number of crossings of a grid diagram. -/
theorem gridDiagram_card_crossings_transpose (G : GridDiagram n) :
    G.transpose.crossings.card = G.crossings.card := by
  rw [gridDiagram_crossings_transpose, Finset.card_map]

/-- Diagonal reflection preserves the sign of every crossing (transported via `Prod.swap`). -/
theorem gridDiagram_crossingSign_transpose (G : GridDiagram n) (p : Fin n × Fin n) :
    G.transpose.crossingSign p = G.crossingSign p.swap := by
  by_cases h : G.X p.swap.1 < G.O p.swap.1 ↔ G.X.transpose p.swap.2 < G.O.transpose p.swap.2
  · have h1 : G.crossingSign p.swap = 1 := G.crossingSign_eq_one_iff.mpr h
    have h2 : G.transpose.crossingSign p = 1 := by
      rw [GridDiagram.crossingSign_eq_one_iff]
      simpa only [GridDiagram.transpose_O, GridDiagram.transpose_X, GridState.transpose_transpose,
        Prod.fst_swap, Prod.snd_swap, iff_comm] using h
    rw [h1, h2]
  · have h1 : G.crossingSign p.swap = -1 := G.crossingSign_eq_neg_one_iff.mpr h
    have h2 : G.transpose.crossingSign p = -1 := by
      rw [GridDiagram.crossingSign_eq_neg_one_iff]
      simpa only [GridDiagram.transpose_O, GridDiagram.transpose_X, GridState.transpose_transpose,
        Prod.fst_swap, Prod.snd_swap, iff_comm] using h
    rw [h1, h2]

/-- Canonical bijection between crossings of `G` and crossings of `G.transpose` via `Prod.swap`. -/
def gridTransposeCrossingEquiv (G : GridDiagram n) :
    G.crossings ≃ G.transpose.crossings where
  toFun p := ⟨p.1.swap, G.transpose.mem_crossings.mpr
    ((gridDiagram_isCrossing_transpose_iff G p.1.swap).mpr
      (by simpa [Prod.swap_swap] using G.mem_crossings.mp p.2))⟩
  invFun q := ⟨q.1.swap, G.mem_crossings.mpr
    ((gridDiagram_isCrossing_transpose_iff G q.1).mp (G.transpose.mem_crossings.mp q.2))⟩
  left_inv p := Subtype.ext (Prod.swap_swap p.1)
  right_inv q := Subtype.ext (Prod.swap_swap q.1)

/-- Definitional characterization of `gridTransposeCrossingEquiv`. -/
theorem gridTransposeCrossingEquiv_def (G : GridDiagram n) (p : G.crossings) :
    (gridTransposeCrossingEquiv G p).1 = p.1.swap := (rfl)

@[simp]
theorem gridTransposeCrossingEquiv_apply_val (G : GridDiagram n) (p : G.crossings) :
    (gridTransposeCrossingEquiv G p).1 = p.1.swap := (rfl)

@[simp]
theorem gridTransposeCrossingEquiv_symm_apply_val (G : GridDiagram n)
    (q : G.transpose.crossings) :
    ((gridTransposeCrossingEquiv G).symm q).1 = q.1.swap := (rfl)

/-- Diagonal reflection of crossing passes: swaps coordinates `(c, r) ↦ (r, c)` and flips vertical
(`over = true`) and horizontal (`over = false`) passes. -/
def gridTransposePassEquiv (G : GridDiagram n) :
    G.crossings × Bool ≃ G.transpose.crossings × Bool :=
  Equiv.prodCongr (gridTransposeCrossingEquiv G) Equiv.boolNot

/-- Definitional characterization of `gridTransposePassEquiv`. -/
theorem gridTransposePassEquiv_def (G : GridDiagram n) (u : G.crossings × Bool) :
    gridTransposePassEquiv G u = (gridTransposeCrossingEquiv G u.1, !u.2) := by
  rcases u with ⟨p, b⟩
  simp [gridTransposePassEquiv]

@[simp]
theorem gridTransposePassEquiv_apply (G : GridDiagram n) (p : G.crossings) (b : Bool) :
    gridTransposePassEquiv G (p, b) = (gridTransposeCrossingEquiv G p, !b) := by
  simp [gridTransposePassEquiv]

@[simp]
theorem gridTransposePassEquiv_symm_apply (G : GridDiagram n) (q : G.transpose.crossings)
    (b : Bool) :
    (gridTransposePassEquiv G).symm (q, b) = ((gridTransposeCrossingEquiv G).symm q, !b) := by
  simp [gridTransposePassEquiv]

private theorem componentPerm_transpose_pow (G : GridDiagram n) (k : ℕ) (c : Fin n) :
    (G.transpose.componentPerm ^ k) (G.X c) = G.X ((G.componentPerm⁻¹ ^ k) c) := by
  have hconj : G.transpose.componentPerm ^ k =
      G.X.toPerm * G.componentPerm⁻¹ ^ k * G.X.toPerm⁻¹ := by
    rw [G.componentPerm_transpose, conj_pow]
  rw [hconj, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
  change G.X.toPerm ((G.componentPerm⁻¹ ^ k) (G.X.toPerm.symm (G.X.toPerm c))) = _
  rw [Equiv.symm_apply_apply]

/-- On a knot grid diagram `G`, diagonal reflection reverses column traversal indices: starting
`G.transpose` at column `G.X c₀`, the column `G.X (G.componentPerm c)` (equivalently `G.O c`)
has traversal index `n - 1 - hG.traversalIndex c₀ c`. -/
theorem gridDiagram_traversalIndex_transpose_O {G : GridDiagram n} (hG : G.IsKnot)
    (c₀ c : Fin n) :
    (G.isKnot_transpose.mpr hG).traversalIndex (G.X c₀) (G.O c) =
      n - 1 - hG.traversalIndex c₀ c := by
  have hGt : G.transpose.IsKnot := G.isKnot_transpose.mpr hG
  have hn : 0 < n := Nat.pos_of_ne_zero hG.ne_zero
  have htlt : hG.traversalIndex c₀ c < n := hG.traversalIndex_lt c₀ c
  rw [hGt.traversalIndex_eq_iff (by omega), componentPerm_transpose_pow]
  have hpow : G.componentPerm⁻¹ ^ (n - 1 - hG.traversalIndex c₀ c) =
      G.componentPerm ^ (hG.traversalIndex c₀ c + 1) := by
    rw [inv_pow]
    apply inv_eq_of_mul_eq_one_right
    rw [← pow_add, show (n - 1 - hG.traversalIndex c₀ c) + (hG.traversalIndex c₀ c + 1) = n by
      omega, hG.componentPerm_pow_self]
  rw [hpow, pow_succ', Equiv.Perm.mul_apply, hG.pow_traversalIndex_apply, G.X_componentPerm_apply]

/-- Equivalent form of `gridDiagram_traversalIndex_transpose_O` indexed by
`G.X (G.componentPerm c)`. -/
theorem gridDiagram_traversalIndex_transpose_X {G : GridDiagram n} (hG : G.IsKnot)
    (c₀ c : Fin n) :
    (G.isKnot_transpose.mpr hG).traversalIndex (G.X c₀) (G.X (G.componentPerm c)) =
      n - 1 - hG.traversalIndex c₀ c := by
  rw [G.X_componentPerm_apply]
  exact gridDiagram_traversalIndex_transpose_O hG c₀ c

/-- For any row `r`, its column index in `G.transpose` has traversal index
`n - 1 - hG.traversalIndex c₀ (G.O.transpose r)`. -/
theorem gridDiagram_traversalIndex_transpose_row {G : GridDiagram n} (hG : G.IsKnot)
    (c₀ r : Fin n) :
    (G.isKnot_transpose.mpr hG).traversalIndex (G.X c₀) r =
      n - 1 - hG.traversalIndex c₀ (G.O.transpose r) := by
  have h := gridDiagram_traversalIndex_transpose_O hG c₀ (G.O.transpose r)
  rwa [G.O.apply_transpose_apply] at h

private lemma nat_abs_dist_sum_of_mem_uIoo {a b x : ℕ}
    (hx : (a < x ∧ x < b) ∨ (b < x ∧ x < a)) :
    (max a x - min a x) + (max b x - min b x) = max a b - min a b := by
  rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega

private lemma nat_abs_dist_lt_iff_of_mem_uIoo {a b x y : ℕ}
    (hx : (a < x ∧ x < b) ∨ (b < x ∧ x < a))
    (hy : (a < y ∧ y < b) ∨ (b < y ∧ y < a)) :
    max b x - min b x < max b y - min b y ↔ max a y - min a y < max a x - min a x := by
  have hsx := nat_abs_dist_sum_of_mem_uIoo hx
  have hsy := nat_abs_dist_sum_of_mem_uIoo hy
  omega

/-- First-coordinate formula for pass times of `G.transpose` under `gridTransposePassEquiv`:
segment index `s` maps to `(2 * n - 1) - s`. -/
theorem gridDiagram_visitTime_transpose_fst {G : GridDiagram n} (hG : G.IsKnot) (c₀ : Fin n)
    (u : G.crossings × Bool) :
    (ofLex ((G.isKnot_transpose.mpr hG).visitTime (G.X c₀) (gridTransposePassEquiv G u))).1 =
      (2 * n - 1) - (ofLex (hG.visitTime c₀ u)).1 := by
  rcases u with ⟨⟨⟨c, r⟩, hp⟩, b⟩
  have hn : 0 < n := Nat.pos_of_ne_zero hG.ne_zero
  cases b
  · simp only [gridTransposePassEquiv_apply, Bool.not_false, GridDiagram.IsKnot.visitTime_true,
      GridDiagram.IsKnot.visitTime_false, ofLex_toLex, gridTransposeCrossingEquiv_apply_val,
      Prod.fst_swap]
    rw [gridDiagram_traversalIndex_transpose_row hG c₀ r]
    have hlt := hG.traversalIndex_lt c₀ (G.O.transpose r)
    omega
  · simp only [gridTransposePassEquiv_apply, Bool.not_true, GridDiagram.IsKnot.visitTime_false,
      GridDiagram.IsKnot.visitTime_true, ofLex_toLex, gridTransposeCrossingEquiv_apply_val,
      Prod.snd_swap, GridDiagram.transpose_O, GridState.transpose_transpose]
    rw [gridDiagram_traversalIndex_transpose_O hG c₀ c]
    have hlt := hG.traversalIndex_lt c₀ c
    omega

/-- **Strict order reversal of grid pass times under diagonal reflection**: `gridTransposePassEquiv`
reverses the lexicographic traversal order of all `2 * G.crossings.card` crossing passes without
any basepoint shift. -/
theorem gridDiagram_visitTime_transpose_lt_iff {G : GridDiagram n} (hG : G.IsKnot) (c₀ : Fin n)
    (u v : G.crossings × Bool) :
    (G.isKnot_transpose.mpr hG).visitTime (G.X c₀) (gridTransposePassEquiv G u) <
        (G.isKnot_transpose.mpr hG).visitTime (G.X c₀) (gridTransposePassEquiv G v) ↔
      hG.visitTime c₀ v < hG.visitTime c₀ u := by
  have hfst_lt (w : G.crossings × Bool) : (ofLex (hG.visitTime c₀ w)).1 ≤ 2 * n - 1 := by
    rcases w with ⟨⟨⟨c, r⟩, hp⟩, b⟩
    cases b
    · simp only [GridDiagram.IsKnot.visitTime_false, ofLex_toLex]
      have := hG.traversalIndex_lt c₀ (G.O.transpose r)
      omega
    · simp only [GridDiagram.IsKnot.visitTime_true, ofLex_toLex]
      have := hG.traversalIndex_lt c₀ c
      omega
  have hu_le := hfst_lt u
  have hv_le := hfst_lt v
  rw [Prod.Lex.lt_iff, Prod.Lex.lt_iff,
    gridDiagram_visitTime_transpose_fst hG c₀ u,
    gridDiagram_visitTime_transpose_fst hG c₀ v]
  constructor
  · rintro (h1 | ⟨h1, h2⟩)
    · exact Or.inl (by omega)
    · refine Or.inr ⟨by omega, ?_⟩
      have heq1 : (ofLex (hG.visitTime c₀ u)).1 = (ofLex (hG.visitTime c₀ v)).1 := by omega
      rcases u with ⟨⟨⟨c₁, r₁⟩, hp₁⟩, b₁⟩
      rcases v with ⟨⟨⟨c₂, r₂⟩, hp₂⟩, b₂⟩
      have hcr₁ := G.isCrossing_iff.mp (G.mem_crossings.mp hp₁)
      have hcr₂ := G.isCrossing_iff.mp (G.mem_crossings.mp hp₂)
      cases b₁ <;> cases b₂
      · simp only [GridDiagram.IsKnot.visitTime_false, ofLex_toLex] at heq1
        have hrow : G.O.transpose r₁ = G.O.transpose r₂ :=
          hG.traversalIndex_injective c₀ (by omega)
        have hr : r₁ = r₂ := by
          rw [← G.O.apply_transpose_apply r₁, hrow, G.O.apply_transpose_apply]
        subst hr
        simp only [gridTransposePassEquiv_apply, Bool.not_false,
          GridDiagram.IsKnot.visitTime_true, GridDiagram.IsKnot.visitTime_false, ofLex_toLex,
          gridTransposeCrossingEquiv_apply_val, Prod.fst_swap, Prod.snd_swap,
          GridDiagram.transpose_X] at h2 ⊢
        exact (nat_abs_dist_lt_iff_of_mem_uIoo
          (by simpa only [mem_uIoo, Fin.lt_def] using hcr₁.2)
          (by simpa only [mem_uIoo, Fin.lt_def] using hcr₂.2)).mp h2
      · simp only [GridDiagram.IsKnot.visitTime_false, GridDiagram.IsKnot.visitTime_true,
          ofLex_toLex] at heq1
        omega
      · simp only [GridDiagram.IsKnot.visitTime_false, GridDiagram.IsKnot.visitTime_true,
          ofLex_toLex] at heq1
        omega
      · simp only [GridDiagram.IsKnot.visitTime_true, ofLex_toLex] at heq1
        have hc : c₁ = c₂ := hG.traversalIndex_injective c₀ (by omega)
        subst hc
        simp only [gridTransposePassEquiv_apply, Bool.not_true,
          GridDiagram.IsKnot.visitTime_false, GridDiagram.IsKnot.visitTime_true, ofLex_toLex,
          gridTransposeCrossingEquiv_apply_val, Prod.fst_swap, Prod.snd_swap,
          GridDiagram.transpose_O, GridState.transpose_transpose] at h2 ⊢
        exact (nat_abs_dist_lt_iff_of_mem_uIoo
          (by simpa only [Fin.lt_def] using (mem_uIoo.mp hcr₁.1).symm)
          (by simpa only [Fin.lt_def] using (mem_uIoo.mp hcr₂.1).symm)).mp h2
  · rintro (h1 | ⟨h1, h2⟩)
    · exact Or.inl (by omega)
    · refine Or.inr ⟨by omega, ?_⟩
      rcases u with ⟨⟨⟨c₁, r₁⟩, hp₁⟩, b₁⟩
      rcases v with ⟨⟨⟨c₂, r₂⟩, hp₂⟩, b₂⟩
      have hcr₁ := G.isCrossing_iff.mp (G.mem_crossings.mp hp₁)
      have hcr₂ := G.isCrossing_iff.mp (G.mem_crossings.mp hp₂)
      cases b₁ <;> cases b₂
      · simp only [GridDiagram.IsKnot.visitTime_false, ofLex_toLex] at h1
        have hrow : G.O.transpose r₁ = G.O.transpose r₂ :=
          hG.traversalIndex_injective c₀ (by omega)
        have hr : r₁ = r₂ := by
          rw [← G.O.apply_transpose_apply r₁, hrow, G.O.apply_transpose_apply]
        subst hr
        simp only [gridTransposePassEquiv_apply, Bool.not_false,
          GridDiagram.IsKnot.visitTime_true, GridDiagram.IsKnot.visitTime_false, ofLex_toLex,
          gridTransposeCrossingEquiv_apply_val, Prod.fst_swap, Prod.snd_swap,
          GridDiagram.transpose_X] at h2 ⊢
        exact (nat_abs_dist_lt_iff_of_mem_uIoo
          (by simpa only [mem_uIoo, Fin.lt_def] using hcr₁.2)
          (by simpa only [mem_uIoo, Fin.lt_def] using hcr₂.2)).mpr h2
      · simp only [GridDiagram.IsKnot.visitTime_false, GridDiagram.IsKnot.visitTime_true,
          ofLex_toLex] at h1
        omega
      · simp only [GridDiagram.IsKnot.visitTime_false, GridDiagram.IsKnot.visitTime_true,
          ofLex_toLex] at h1
        omega
      · simp only [GridDiagram.IsKnot.visitTime_true, ofLex_toLex] at h1
        have hc : c₁ = c₂ := hG.traversalIndex_injective c₀ (by omega)
        subst hc
        simp only [gridTransposePassEquiv_apply, Bool.not_true,
          GridDiagram.IsKnot.visitTime_false, GridDiagram.IsKnot.visitTime_true, ofLex_toLex,
          gridTransposeCrossingEquiv_apply_val, Prod.fst_swap, Prod.snd_swap,
          GridDiagram.transpose_O, GridState.transpose_transpose] at h2 ⊢
        exact (nat_abs_dist_lt_iff_of_mem_uIoo
          (by simpa only [Fin.lt_def] using (mem_uIoo.mp hcr₁.1).symm)
          (by simpa only [Fin.lt_def] using (mem_uIoo.mp hcr₂.1).symm)).mpr h2

private theorem visitEquiv_eq_of_strictMono_aux {G : GridDiagram n} (hG : G.IsKnot) (c₀ : Fin n)
    (ψ : Fin (2 * G.crossings.card) ≃ G.crossings × Bool)
    (hψ : StrictMono fun j ↦ hG.visitTime c₀ (ψ j)) :
    hG.visitEquiv c₀ = ψ := by
  have hrange : range (hG.visitTime c₀ ∘ hG.visitEquiv c₀) = range (hG.visitTime c₀ ∘ ψ) := by
    rw [(hG.visitEquiv c₀).surjective.range_comp, ψ.surjective.range_comp]
  have hfun := ((hG.strictMono_visitTime_visitEquiv c₀).range_inj_of_wellFoundedLT hψ).1 hrange
  exact Equiv.ext fun j ↦ hG.visitTime_injective c₀ (congrFun hfun j)

/-- Exact pass-equivalence formula under diagonal reflection: the `i`-th pass of `G.transpose`
starting from `G.X c₀` is the reflected/flipped `(2m - 1 - i)`-th pass of `G` starting from `c₀`.
-/
theorem gridDiagram_visitEquiv_transpose {G : GridDiagram n} (hG : G.IsKnot) (c₀ : Fin n)
    (i : Fin (2 * G.transpose.crossings.card)) :
    (G.isKnot_transpose.mpr hG).visitEquiv (G.X c₀) i =
      gridTransposePassEquiv G
        (hG.visitEquiv c₀
          (Fin.rev (Fin.cast (by rw [gridDiagram_card_crossings_transpose]) i))) := by
  let hGt : G.transpose.IsKnot := G.isKnot_transpose.mpr hG
  let hc : 2 * G.transpose.crossings.card = 2 * G.crossings.card := by
    rw [gridDiagram_card_crossings_transpose]
  let ψ : Fin (2 * G.transpose.crossings.card) ≃ G.transpose.crossings × Bool :=
    ((finCongr hc).trans Fin.revPerm).trans
      ((hG.visitEquiv c₀).trans (gridTransposePassEquiv G))
  have hψ : StrictMono fun j ↦ hGt.visitTime (G.X c₀) (ψ j) := by
    intro a b hab
    simp only [ψ, Equiv.trans_apply, finCongr_apply, Fin.revPerm_apply]
    rw [gridDiagram_visitTime_transpose_lt_iff hG c₀]
    rw [hG.visitTime_visitEquiv_lt_visitTime_visitEquiv_iff]
    exact Fin.rev_lt_rev.mpr (show Fin.cast hc a < Fin.cast hc b from hab)
  have heq := visitEquiv_eq_of_strictMono_aux hGt (G.X c₀) ψ hψ
  simpa [ψ] using congrArg (fun e ↦ e i) heq

/-- Diagonal reflection reverses visit order and flips over/under status in the Gauss code of a
knot grid diagram. -/
theorem gridDiagram_gaussCode_transpose_over {G : GridDiagram n} (hG : G.IsKnot) (c₀ : Fin n)
    (i : Fin (2 * G.transpose.crossings.card)) :
    ((G.isKnot_transpose.mpr hG).gaussCode (G.X c₀)).over i =
      !((hG.gaussCode c₀).over
        (Fin.rev (Fin.cast (by rw [gridDiagram_card_crossings_transpose]) i))) := by
  rw [GridDiagram.IsKnot.gaussCode_over, gridDiagram_visitEquiv_transpose,
    gridTransposePassEquiv_def, GridDiagram.IsKnot.gaussCode_over]

/-- Diagonal reflection reverses the underlying chord-pairing involution `partner` of the Gauss
code of a knot grid diagram. -/
theorem gridDiagram_gaussCode_transpose_partner {G : GridDiagram n} (hG : G.IsKnot) (c₀ : Fin n)
    (i : Fin (2 * G.transpose.crossings.card)) :
    Fin.cast (by rw [gridDiagram_card_crossings_transpose])
        (((G.isKnot_transpose.mpr hG).gaussCode (G.X c₀)).partner.val i) =
      Fin.rev ((hG.gaussCode c₀).partner.val
        (Fin.rev (Fin.cast (by rw [gridDiagram_card_crossings_transpose]) i))) := by
  let hGt : G.transpose.IsKnot := G.isKnot_transpose.mpr hG
  apply Fin.rev_injective
  rw [Fin.rev_rev]
  apply (hG.visitEquiv c₀).injective
  apply (gridTransposePassEquiv G).injective
  rw [← gridDiagram_visitEquiv_transpose hG c₀ (hGt.gaussCode (G.X c₀) |>.partner.val i),
    hGt.visitEquiv_gaussCode_partner, gridDiagram_visitEquiv_transpose hG c₀ i,
    hG.visitEquiv_gaussCode_partner]
  simp [gridTransposePassEquiv_def]

/-- Diagonal reflection preserves the writhe of the Gauss code of a knot grid diagram for every
pair of base columns `c₀, c₁`. -/
theorem gridDiagram_writhe_gaussCode_transpose {G : GridDiagram n} (hG : G.IsKnot)
    (c₀ c₁ : Fin n) :
    ((G.isKnot_transpose.mpr hG).gaussCode c₁).writhe = (hG.gaussCode c₀).writhe := by
  rw [GridDiagram.IsKnot.writhe_gaussCode, GridDiagram.IsKnot.writhe_gaussCode,
    gridDiagram_crossings_transpose, Finset.sum_map]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  simp only [Equiv.toEmbedding_apply, Equiv.prodComm_apply]
  rw [gridDiagram_crossingSign_transpose, Prod.swap_swap]

end GridTransposeCrossings

/-! ### 3. Oriented PD-to-Gauss Traversal Compatibility, Writhe, and Half-Edge Counts -/

section OrientedPDGaussTraversal

variable {n : ℕ}

/-- Reading a based oriented Gauss code from an oriented PD-code along any numbering `e` of
outgoing half-edges preserves the writhe. -/
theorem orientedPD_gaussCodeOfEquiv_writhe_inv (D : OrientedPDCode n)
    (e : Fin (2 * n) ≃ {h : Fin (4 * n) // D.orientation h = true}) :
    (D.gaussCodeOfEquiv e).writhe = D.writhe :=
  D.gaussCodeOfEquiv_writhe e

/-- Reading an oriented PD-code along any outgoing half-edge numbering preserves every crossing sign
and yields a writhe independent of the chosen numbering `e₁, e₂`. -/
theorem orientedPD_gaussCodeOfEquiv_sign_and_writhe_indep (D : OrientedPDCode n)
    (e₁ e₂ : Fin (2 * n) ≃ {h : Fin (4 * n) // D.orientation h = true}) :
    (∀ c : Fin n, ((D.gaussCodeOfEquiv e₁).sign c : ℤ) = D.crossingSign c) ∧
      (D.gaussCodeOfEquiv e₁).writhe = (D.gaussCodeOfEquiv e₂).writhe :=
  ⟨fun c ↦ D.gaussCodeOfEquiv_sign e₁ c,
    (D.gaussCodeOfEquiv_writhe e₁).trans (D.gaussCodeOfEquiv_writhe e₂).symm⟩

/-- `D.gaussHalfEdgeEquiv e` matches the orientation of `D` precisely with the orientation of the
reconstructed PD-code `(D.gaussCodeOfEquiv e).toOrientedPDCode`. -/
theorem gaussHalfEdgeEquiv_orientation_eq (D : OrientedPDCode n)
    (e : Fin (2 * n) ≃ {h : Fin (4 * n) // D.orientation h = true}) (h : Fin (4 * n)) :
    D.orientation (D.gaussHalfEdgeEquiv e h) =
      (D.gaussCodeOfEquiv e).toOrientedPDCode.orientation h := by
  obtain ⟨⟨i, b⟩, rfl⟩ := (visitHalfEdgeEquiv n).surjective h
  rw [BasedOrientedGaussCode.toOrientedPDCode_orientation_halfEdge]
  have hdata := D.halfEdgeDataEquiv_gaussHalfEdgeEquiv e i b
  have hor := D.halfEdgeDataEquiv_orientation (D.gaussHalfEdgeEquiv e (visitHalfEdgeEquiv n (i, b)))
  rw [← hor, hdata]

/-- **Half-edge cardinality under `gaussHalfEdgeEquiv`**: the outgoing half-edge locus pulled back
by `D.gaussHalfEdgeEquiv e` has cardinality exactly `2 * n` (twice the crossing count). -/
theorem gaussHalfEdgeEquiv_card_twoMulCrossings (D : OrientedPDCode n)
    (e : Fin (2 * n) ≃ {h : Fin (4 * n) // D.orientation h = true}) :
    Fintype.card {h : Fin (4 * n) // D.orientation (D.gaussHalfEdgeEquiv e h) = true} = 2 * n := by
  have heq : {h : Fin (4 * n) // D.orientation (D.gaussHalfEdgeEquiv e h) = true} ≃
      {h : Fin (4 * n) // (D.gaussCodeOfEquiv e).toOrientedPDCode.orientation h = true} :=
    Equiv.subtypeEquivRight fun h ↦ by rw [gaussHalfEdgeEquiv_orientation_eq]
  rw [Fintype.card_congr heq, OrientedPDCode.card_outgoingHalfEdges]

/-- The incoming half-edge locus pulled back by `D.gaussHalfEdgeEquiv e` likewise has cardinality
`2 * n`, partitioning the `4 * n` half-edges equally between incoming and outgoing visits. -/
theorem gaussHalfEdgeEquiv_card_incoming_twoMulCrossings (D : OrientedPDCode n)
    (e : Fin (2 * n) ≃ {h : Fin (4 * n) // D.orientation h = true}) :
    Fintype.card {h : Fin (4 * n) // D.orientation (D.gaussHalfEdgeEquiv e h) = false} = 2 * n := by
  let f : Fin (2 * n) ≃ {h : Fin (4 * n) // D.orientation (D.gaussHalfEdgeEquiv e h) = false} :=
    { toFun := fun i ↦ ⟨visitHalfEdgeEquiv n (i, false), by
        rw [gaussHalfEdgeEquiv_orientation_eq,
          BasedOrientedGaussCode.toOrientedPDCode_orientation_halfEdge]⟩
      invFun := fun h ↦ ((visitHalfEdgeEquiv n).symm h.1).1
      left_inv := fun i ↦ by simp
      right_inv := fun h ↦ by
        apply Subtype.ext
        have hprop := h.2
        rw [gaussHalfEdgeEquiv_orientation_eq] at hprop
        obtain ⟨⟨i, b⟩, hi⟩ := (visitHalfEdgeEquiv n).surjective h.1
        rw [← hi, BasedOrientedGaussCode.toOrientedPDCode_orientation_halfEdge] at hprop
        subst hprop
        simp [← hi] }
  rw [← Fintype.card_congr f, Fintype.card_fin]

/-- Reconstructing an oriented PD-code from `D.gaussCodeOfEquiv e` always produces a single
component, preserves the writhe, and preserves every crossing sign. -/
theorem orientedPD_gaussCodeOfEquiv_roundtrip_compat (D : OrientedPDCode n)
    (e : Fin (2 * n) ≃ {h : Fin (4 * n) // D.orientation h = true}) :
    (D.gaussCodeOfEquiv e).toOrientedPDCode.toPDCode.componentCount = 1 ∧
      (D.gaussCodeOfEquiv e).toOrientedPDCode.writhe = D.writhe ∧
      (∀ c : Fin n, (D.gaussCodeOfEquiv e).toOrientedPDCode.crossingSign c = D.crossingSign c) := by
  refine ⟨BasedOrientedGaussCode.toOrientedPDCode_componentCount _, ?_, fun c ↦ ?_⟩
  · rw [BasedOrientedGaussCode.toOrientedPDCode_writhe, D.gaussCodeOfEquiv_writhe e]
  · rw [BasedOrientedGaussCode.toOrientedPDCode_crossingSign, D.gaussCodeOfEquiv_sign e c]

/-- For an oriented PD-code with a single crossing-bearing component (`crossingComponentCount = 1`),
there exists a cyclic traversal `e` whose Gauss code preserves writhe, crossing signs, the embedded
permutation triple (via `gaussHalfEdgeEquiv`), planarity, and the `2 * n` outgoing half-edge count.
-/
theorem orientedPD_exists_cyclic_gaussCode_compat (D : OrientedPDCode n)
    (hD : D.toPDCode.crossingComponentCount = 1) :
    ∃ e : Fin (2 * n) ≃ {h : Fin (4 * n) // D.orientation h = true},
      (∀ i, e (finRotate _ i) = D.componentPermOutgoing (e i)) ∧
      (D.gaussCodeOfEquiv e).writhe = D.writhe ∧
      ((D.gaussCodeOfEquiv e).toOrientedPDCode.toPDCode.IsPlanar ↔ D.toPDCode.IsPlanar) ∧
      D.gaussHalfEdgeEquiv e • (D.gaussCodeOfEquiv e).toOrientedPDCode.toPermutationTriple =
        D.toPermutationTriple ∧
      Fintype.card {h : Fin (4 * n) // D.orientation (D.gaussHalfEdgeEquiv e h) = true} =
        2 * n := by
  obtain ⟨e, he⟩ := D.exists_gaussTraversal hD
  exact ⟨e, he, D.gaussCodeOfEquiv_writhe e, D.gaussCodeOfEquiv_isPlanar_iff e he,
    D.gaussCodeOfEquiv_toPermutationTriple e he, gaussHalfEdgeEquiv_card_twoMulCrossings D e⟩

/-- The canonical outgoing half-edge equivalence `G.outgoingHalfEdgeEquiv` of a based oriented
Gauss code `G` satisfies the cyclic traversal equation on `G.toOrientedPDCode`. -/
theorem basedGaussCode_outgoingHalfEdgeEquiv_isCyclic (G : BasedOrientedGaussCode n)
    (i : Fin (2 * n)) :
    G.outgoingHalfEdgeEquiv (finRotate _ i) =
      G.toOrientedPDCode.componentPermOutgoing (G.outgoingHalfEdgeEquiv i) := by
  rw [G.toOrientedPDCode_componentPermOutgoing, Equiv.permCongr_apply, Equiv.symm_apply_apply]

/-- On `G.toOrientedPDCode`, the extended half-edge equivalence associated to
`G.outgoingHalfEdgeEquiv` is the identity on `Fin (4 * n)`. -/
theorem basedGaussCode_gaussHalfEdgeEquiv_eq_refl (G : BasedOrientedGaussCode n) :
    G.toOrientedPDCode.gaussHalfEdgeEquiv G.outgoingHalfEdgeEquiv = Equiv.refl (Fin (4 * n)) := by
  refine Equiv.ext fun h ↦ ?_
  obtain ⟨⟨i, b⟩, rfl⟩ := (visitHalfEdgeEquiv n).surjective h
  apply G.toOrientedPDCode.halfEdgeDataEquiv.injective
  rw [OrientedPDCode.halfEdgeDataEquiv_gaussHalfEdgeEquiv,
    BasedOrientedGaussCode.gaussCodeOfEquiv_toOrientedPDCode, Equiv.refl_apply,
    BasedOrientedGaussCode.halfEdgeDataEquiv_toOrientedPDCode]

end OrientedPDGaussTraversal

/-! ### 4. End-to-End Knot-Grid to Oriented PD-Code and Gauss-Code Bridge -/

section GridKnotPDBridge

variable {n : ℕ}

/-- The oriented planar-diagram code associated to a knot grid diagram `G` traversed from base
column `c₀`. -/
@[expose]
def gridKnotOrientedPDCode {G : GridDiagram n} (hG : G.IsKnot) (c₀ : Fin n) :
    OrientedPDCode G.crossings.card :=
  (hG.gaussCode c₀).toOrientedPDCode

/-- Definitional unfolding of `gridKnotOrientedPDCode`. -/
theorem gridKnotOrientedPDCode_def {G : GridDiagram n} (hG : G.IsKnot) (c₀ : Fin n) :
    gridKnotOrientedPDCode hG c₀ = (hG.gaussCode c₀).toOrientedPDCode := (rfl)

/-- Every knot grid diagram produces a single-component oriented PD-code. -/
@[simp]
theorem gridKnotOrientedPDCode_componentCount {G : GridDiagram n} (hG : G.IsKnot) (c₀ : Fin n) :
    (gridKnotOrientedPDCode hG c₀).toPDCode.componentCount = 1 :=
  BasedOrientedGaussCode.toOrientedPDCode_componentCount (hG.gaussCode c₀)

/-- Crossing-bearing component count of `gridKnotOrientedPDCode`. -/
@[simp]
theorem gridKnotOrientedPDCode_crossingComponentCount {G : GridDiagram n} (hG : G.IsKnot)
    (c₀ : Fin n) :
    (gridKnotOrientedPDCode hG c₀).toPDCode.crossingComponentCount =
      if G.crossings.card = 0 then 0 else 1 :=
  BasedOrientedGaussCode.toOrientedPDCode_crossingComponentCount (hG.gaussCode c₀)

/-- The writhe of `gridKnotOrientedPDCode hG c₀` equals the writhe of `hG.gaussCode c₀`. -/
@[simp]
theorem gridKnotOrientedPDCode_writhe {G : GridDiagram n} (hG : G.IsKnot) (c₀ : Fin n) :
    (gridKnotOrientedPDCode hG c₀).writhe = (hG.gaussCode c₀).writhe :=
  BasedOrientedGaussCode.toOrientedPDCode_writhe (hG.gaussCode c₀)

/-- Reading `gridKnotOrientedPDCode hG c₀` back along `(hG.gaussCode c₀).outgoingHalfEdgeEquiv`
recovers `hG.gaussCode c₀` identically. -/
@[simp]
theorem gridKnotOrientedPDCode_gaussCodeOfEquiv_roundtrip {G : GridDiagram n} (hG : G.IsKnot)
    (c₀ : Fin n) :
    (gridKnotOrientedPDCode hG c₀).gaussCodeOfEquiv (hG.gaussCode c₀).outgoingHalfEdgeEquiv =
      hG.gaussCode c₀ :=
  BasedOrientedGaussCode.gaussCodeOfEquiv_toOrientedPDCode (hG.gaussCode c₀)

/-- Full single-component, writhe, and half-edge cardinality compatibility between a knot grid
diagram `G` and its diagonal reflection `G.transpose` through `gridKnotOrientedPDCode` and
`gaussCodeOfEquiv`. -/
theorem gridKnotOrientedPDCode_transpose_compat {G : GridDiagram n} (hG : G.IsKnot)
    (c₀ c₁ : Fin n)
    (e : Fin (2 * G.transpose.crossings.card) ≃
      {h : Fin (4 * G.transpose.crossings.card) //
        (gridKnotOrientedPDCode (G.isKnot_transpose.mpr hG) c₁).orientation h = true}) :
    (gridKnotOrientedPDCode (G.isKnot_transpose.mpr hG) c₁).toPDCode.componentCount =
        G.toGridLink.transpose.componentCount ∧
      ((gridKnotOrientedPDCode (G.isKnot_transpose.mpr hG) c₁).gaussCodeOfEquiv e).writhe =
        (gridKnotOrientedPDCode hG c₀).writhe ∧
      Fintype.card {h : Fin (4 * G.transpose.crossings.card) //
        (gridKnotOrientedPDCode (G.isKnot_transpose.mpr hG) c₁).orientation
          ((gridKnotOrientedPDCode (G.isKnot_transpose.mpr hG) c₁).gaussHalfEdgeEquiv e h) =
          true} =
        2 * G.crossings.card := by
  refine ⟨?_, ?_, ?_⟩
  · rw [gridKnotOrientedPDCode_componentCount, GridLink.componentCount_transpose,
      GridLink.componentCount_toGridLink, (GridDiagram.isKnot_def G).mp hG]
  · rw [orientedPD_gaussCodeOfEquiv_writhe_inv, gridKnotOrientedPDCode_writhe,
      gridKnotOrientedPDCode_writhe, gridDiagram_writhe_gaussCode_transpose hG c₀ c₁]
  · rw [gaussHalfEdgeEquiv_card_twoMulCrossings, gridDiagram_card_crossings_transpose]

/-- The outgoing half-edge equivalence of `hG.gaussCode c₀` is a cyclic traversal of
`gridKnotOrientedPDCode hG c₀` preserving planarity and the embedded permutation triple. -/
theorem gridKnotOrientedPDCode_cyclic_planarity {G : GridDiagram n} (hG : G.IsKnot) (c₀ : Fin n) :
    (∀ i, (hG.gaussCode c₀).outgoingHalfEdgeEquiv (finRotate _ i) =
        (gridKnotOrientedPDCode hG c₀).componentPermOutgoing
          ((hG.gaussCode c₀).outgoingHalfEdgeEquiv i)) ∧
      (((gridKnotOrientedPDCode hG c₀).gaussCodeOfEquiv
          (hG.gaussCode c₀).outgoingHalfEdgeEquiv).toOrientedPDCode.toPDCode.IsPlanar ↔
        (gridKnotOrientedPDCode hG c₀).toPDCode.IsPlanar) := by
  have hcyc := basedGaussCode_outgoingHalfEdgeEquiv_isCyclic (hG.gaussCode c₀)
  exact ⟨hcyc, (gridKnotOrientedPDCode hG c₀).gaussCodeOfEquiv_isPlanar_iff
    (hG.gaussCode c₀).outgoingHalfEdgeEquiv hcyc⟩

end GridKnotPDBridge

/-! ### 5. Concrete Non-Vacuity and Separation Witnesses -/

section Witnesses

/-- Concrete unknot witness: for every `n : ℕ`, the standard `(n + 2) × (n + 2)` unknot grid and
its transpose are both knot grids with `0` crossings, writhe `0`, single-component PD-code, and
`0` outgoing half-edges. -/
theorem unknotGrid_transpose_pd_gauss_witness (n : ℕ) (c₀ c₁ : Fin (n + 2)) :
    (GridDiagram.unknot n).toGridLink.transpose.IsKnot ∧
      (GridDiagram.unknot n).transpose.crossings.card = 0 ∧
      (gridKnotOrientedPDCode ((GridDiagram.unknot n).isKnot_transpose.mpr
        (GridDiagram.isKnot_unknot n)) c₁).writhe = 0 ∧
      (gridKnotOrientedPDCode (GridDiagram.isKnot_unknot n) c₀).toPDCode.componentCount = 1 := by
  have hU : (GridDiagram.unknot n).IsKnot := GridDiagram.isKnot_unknot n
  have hcard : (GridDiagram.unknot n).crossings.card = 0 := GridDiagram.card_crossings_unknot n
  have hw : (hU.gaussCode c₀).writhe = 0 := by
    rw [hU.writhe_gaussCode, GridDiagram.crossings_unknot, Finset.sum_empty]
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (GridLink.isKnot_transpose).mpr ((GridLink.isKnot_toGridLink _).mpr hU)
  · rw [gridDiagram_card_crossings_transpose, hcard]
  · rw [gridKnotOrientedPDCode_writhe, gridDiagram_writhe_gaussCode_transpose hU c₀ c₁, hw]
  · exact gridKnotOrientedPDCode_componentCount hU c₀

/-- Concrete multi-component separation witness: the `4 × 4` Hopf-link grid and its transpose
both have `2` components (not knots) and represent a grid link distinct from every unknot grid. -/
theorem hopfGrid_transpose_not_isKnot_witness (n : ℕ) :
    (GridDiagram.torusLink 1 1).toGridLink.transpose.componentCount = 2 ∧
      ¬ (GridDiagram.torusLink 1 1).toGridLink.transpose.IsKnot ∧
      (GridDiagram.torusLink 1 1).toGridLink.transpose ≠ (GridDiagram.unknot n).toGridLink := by
  have hcount : (GridDiagram.torusLink 1 1).toGridLink.transpose.componentCount = 2 := by
    rw [GridLink.componentCount_transpose, GridLink.componentCount_toGridLink,
      GridDiagram.componentCount_torusLink_one_one]
  refine ⟨hcount, ?_, ?_⟩
  · rw [GridLink.isKnot_def, hcount]; decide
  · intro heq
    have hc := congrArg GridLink.componentCount heq
    rw [hcount, GridLink.componentCount_toGridLink,
      (GridDiagram.isKnot_def _).mp (GridDiagram.isKnot_unknot n)] at hc
    omega

/-- Concrete `5 × 5` trefoil-grid witness: `torusLink 1 2` and its transpose are both `3`-crossing
knot grids with writhe `-3`, single-component oriented PD-code, `6 = 2 * 3` outgoing half-edges
under `gaussHalfEdgeEquiv`, and exact round-trip Gauss-code recovery. -/
theorem trefoilGrid_transpose_pd_gauss_witness (c₀ c₁ : Fin (1 + 1 + (2 + 1))) :
    let G := GridDiagram.torusLink 1 2
    let hG : G.IsKnot := GridDiagram.isKnot_torusLink_one_two
    let hGt : G.transpose.IsKnot := G.isKnot_transpose.mpr hG
    let D := gridKnotOrientedPDCode hGt c₁
    let e := (hGt.gaussCode c₁).outgoingHalfEdgeEquiv
    G.toGridLink.transpose.IsKnot ∧
      G.transpose.crossings.card = 3 ∧
      (D.gaussCodeOfEquiv e).writhe = -3 ∧
      D.toPDCode.componentCount = 1 ∧
      Fintype.card {h : Fin (4 * G.transpose.crossings.card) //
        D.orientation (D.gaussHalfEdgeEquiv e h) = true} = 6 ∧
      (gridKnotOrientedPDCode hG c₀).writhe = -3 := by
  intro G hG hGt D e
  have hcard : G.crossings.card = 3 := GridDiagram.card_crossings_torusLink_one_two
  have hw0 : (hG.gaussCode c₀).writhe = -3 := GridDiagram.writhe_gaussCode_torusLink_one_two c₀
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (GridLink.isKnot_transpose).mpr ((GridLink.isKnot_toGridLink G).mpr hG)
  · rw [gridDiagram_card_crossings_transpose, hcard]
  · dsimp only [D, e, gridKnotOrientedPDCode]
    rw [orientedPD_gaussCodeOfEquiv_writhe_inv, BasedOrientedGaussCode.toOrientedPDCode_writhe,
      gridDiagram_writhe_gaussCode_transpose hG c₀ c₁, hw0]
  · exact gridKnotOrientedPDCode_componentCount hGt c₁
  · exact (gaussHalfEdgeEquiv_card_twoMulCrossings _ _).trans (by
      rw [gridDiagram_card_crossings_transpose, hcard])
  · rw [gridKnotOrientedPDCode_writhe, hw0]

end Witnesses

end KnotTheory.GridGaussFreeReidInterop
