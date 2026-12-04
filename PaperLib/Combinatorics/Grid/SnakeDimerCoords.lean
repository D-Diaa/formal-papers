module

public import PaperLib.Combinatorics.Grid.SnakeBipartiteTwist

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Tile Boundary Probes, Signed Face-Twist Deltas, and Cycle-Basis Coordinates

This module develops the cycle-basis coordinate system on mixed dimer covers
`(snakeGraph w).MixedDimerCover d` of a planar snake graph `Combinatorics.Grid.snakeGraph w`
with respect to the alternating bipartite face-twist orientation `orient : Bool`:

1. **Tile boundary probe edges and signed bipartite face-twist deltas**:
   `Combinatorics.Grid.tileBoundaryProbeEdge w k` selects an exposed boundary edge belonging
   exclusively to tile $T_k$ (the left edge at $k = 0$, the bottom edge after a `.right` step,
   and the left edge after an `.up` step), and `Combinatorics.Grid.bipartiteTwistDelta w orient k`
   records the signed $\pm 1$ edge-multiplicity change of a positive bipartite face twist at tile
   $T_k$, satisfying vertex-incidence conservation `sum_bipartiteTwistDelta_incidence` and probe
   orthogonality `bipartiteTwistDelta_tileBoundaryProbeEdge`.
2. **Cycle-basis / twist-coordinate representation**:
   `Combinatorics.Grid.snakeTwistCoord w d orient D₀ D k` extracts integer tile coordinates from
   probe-edge multiplicity differences, yielding the fundamental representation
   `Combinatorics.Grid.mult_eq_add_sum_snakeTwistCoord`, additivity `snakeTwistCoord_add`,
   injectivity `snakeTwistCoord_injective`, and unit-step coordinate increments
   `snakeTwistCoord_of_step`.

All results are proved under standard Lean axioms.

## Main declarations

- `Combinatorics.Grid.tileBoundaryProbeEdge`, `Combinatorics.Grid.tileBoundaryProbeEdge_def`,
  `Combinatorics.Grid.tileBoundaryProbeEdge_zero`,
  `Combinatorics.Grid.tileBoundaryProbeEdge_succ_right`,
  `Combinatorics.Grid.tileBoundaryProbeEdge_succ_up`,
  `Combinatorics.Grid.tileBoundaryProbeEdge_ne_tileEdges`,
  `Combinatorics.Grid.tileBoundaryProbeEdge_mem_BL`.
- `Combinatorics.Grid.bipartiteTwistDelta`, `Combinatorics.Grid.bipartiteTwistDelta_def`,
  `Combinatorics.Grid.bipartiteTwistDelta_bottom`, `Combinatorics.Grid.bipartiteTwistDelta_top`,
  `Combinatorics.Grid.bipartiteTwistDelta_left`, `Combinatorics.Grid.bipartiteTwistDelta_right`,
  `Combinatorics.Grid.bipartiteTwistDelta_of_ne`,
  `Combinatorics.Grid.sum_bipartiteTwistDelta_incidence`,
  `Combinatorics.Grid.bipartiteTwistDelta_tileBoundaryProbeEdge_of_ne`,
  `Combinatorics.Grid.bipartiteTwistDelta_tileBoundaryProbeEdge_self`,
  `Combinatorics.Grid.bipartiteTwistDelta_tileBoundaryProbeEdge_sq`,
  `Combinatorics.Grid.bipartiteTwistDelta_tileBoundaryProbeEdge`.
- `Combinatorics.Grid.snakeBipartiteFaceTwistAt`,
  `Combinatorics.Grid.snakeBipartiteFaceTwistAt_def`,
  `Combinatorics.Grid.snakeBipartiteFaceTwistStep_iff`,
  `Combinatorics.Grid.bipartiteTwistDelta_of_step`.
- `Combinatorics.Grid.snakeTwistCoord`, `Combinatorics.Grid.snakeTwistCoord_def`,
  `Combinatorics.Grid.mult_eq_add_sum_snakeTwistCoord`,
  `Combinatorics.Grid.snakeTwistCoord_self`, `Combinatorics.Grid.snakeTwistCoord_add`,
  `Combinatorics.Grid.snakeTwistCoord_injective`, `Combinatorics.Grid.snakeTwistCoord_of_step`.
-/

public section

namespace Combinatorics.Grid

section TileGeometry

private def tileBottom (w : List SnakeStep) (k : Fin (w.length + 1)) :
    (snakeGraph w).edgeSet :=
  ⟨snakeTileBottomEdge w k, snakeTileBottomEdge_mem_edgeSet w k⟩

private def tileTop (w : List SnakeStep) (k : Fin (w.length + 1)) :
    (snakeGraph w).edgeSet :=
  ⟨snakeTileTopEdge w k, snakeTileTopEdge_mem_edgeSet w k⟩

private def tileLeft (w : List SnakeStep) (k : Fin (w.length + 1)) :
    (snakeGraph w).edgeSet :=
  ⟨snakeTileLeftEdge w k, snakeTileLeftEdge_mem_edgeSet w k⟩

private def tileRight (w : List SnakeStep) (k : Fin (w.length + 1)) :
    (snakeGraph w).edgeSet :=
  ⟨snakeTileRightEdge w k, snakeTileRightEdge_mem_edgeSet w k⟩

private lemma tileEdges_pairwise_ne (w : List SnakeStep) (k : Fin (w.length + 1)) :
    tileBottom w k ≠ tileTop w k ∧ tileBottom w k ≠ tileLeft w k ∧
    tileBottom w k ≠ tileRight w k ∧ tileTop w k ≠ tileLeft w k ∧
    tileTop w k ≠ tileRight w k ∧ tileLeft w k ≠ tileRight w k := by
  have hBT := snakeTileBottomEdge_ne_topEdge w k
  have hLR := snakeTileLeftEdge_ne_rightEdge w k
  obtain ⟨hBL, hBR, hTL, hTR⟩ := snakeTileHorizontal_ne_vertical w k
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro h <;> apply_fun Subtype.val at h <;> contradiction

private lemma tileCorners_ne (w : List SnakeStep) (k : Fin (w.length + 1)) :
    snakeTileBL w k ≠ snakeTileBR w k ∧ snakeTileBL w k ≠ snakeTileTL w k ∧
    snakeTileBL w k ≠ snakeTileTR w k ∧ snakeTileBR w k ≠ snakeTileTL w k ∧
    snakeTileBR w k ≠ snakeTileTR w k ∧ snakeTileTL w k ≠ snakeTileTR w k := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro h <;>
    have h1 := congrArg (fun v : snakeVertices w ↦ (v : ℤ × ℤ).1) h <;>
    have h2 := congrArg (fun v : snakeVertices w ↦ (v : ℤ × ℤ).2) h <;>
    simp only [snakeTileBL_val, snakeTileBR_val, snakeTileTL_val, snakeTileTR_val] at h1 h2 <;>
    omega

private lemma mem_tileBottom_iff (w : List SnakeStep) (k : Fin (w.length + 1))
    (v : snakeVertices w) :
    v ∈ (tileBottom w k : Sym2 (snakeVertices w)) ↔
      v = snakeTileBL w k ∨ v = snakeTileBR w k := by
  change v ∈ snakeTileBottomEdge w k ↔ _; rw [snakeTileBottomEdge_def]; exact Sym2.mem_iff

private lemma mem_tileTop_iff (w : List SnakeStep) (k : Fin (w.length + 1))
    (v : snakeVertices w) :
    v ∈ (tileTop w k : Sym2 (snakeVertices w)) ↔
      v = snakeTileTL w k ∨ v = snakeTileTR w k := by
  change v ∈ snakeTileTopEdge w k ↔ _; rw [snakeTileTopEdge_def]; exact Sym2.mem_iff

private lemma mem_tileLeft_iff (w : List SnakeStep) (k : Fin (w.length + 1))
    (v : snakeVertices w) :
    v ∈ (tileLeft w k : Sym2 (snakeVertices w)) ↔
      v = snakeTileBL w k ∨ v = snakeTileTL w k := by
  change v ∈ snakeTileLeftEdge w k ↔ _; rw [snakeTileLeftEdge_def]; exact Sym2.mem_iff

private lemma mem_tileRight_iff (w : List SnakeStep) (k : Fin (w.length + 1))
    (v : snakeVertices w) :
    v ∈ (tileRight w k : Sym2 (snakeVertices w)) ↔
      v = snakeTileBR w k ∨ v = snakeTileTR w k := by
  change v ∈ snakeTileRightEdge w k ↔ _; rw [snakeTileRightEdge_def]; exact Sym2.mem_iff

private lemma fst_eq {w : List SnakeStep} {u v : snakeVertices w} (h : u = v) :
    (u : ℤ × ℤ).1 = (v : ℤ × ℤ).1 :=
  congrArg (fun p : snakeVertices w ↦ (p : ℤ × ℤ).1) h

private lemma snd_eq {w : List SnakeStep} {u v : snakeVertices w} (h : u = v) :
    (u : ℤ × ℤ).2 = (v : ℤ × ℤ).2 :=
  congrArg (fun p : snakeVertices w ↦ (p : ℤ × ℤ).2) h

private lemma eq_succ_of_origin_add_up (w : List SnakeStep) (j k : Fin (w.length + 1))
    (hx : (snakeTileOrigin w k).1 = (snakeTileOrigin w j).1)
    (hy : (snakeTileOrigin w k).2 = (snakeTileOrigin w j).2 + 1) :
    ∃ h : j.val < w.length, k = (⟨j.val, h⟩ : Fin w.length).succ ∧ w[j.val]'h = .up := by
  have hsk := fst_add_snd_snakeTileOrigin w k
  have hsj := fst_add_snd_snakeTileOrigin w j
  have hk_lt : k.val < w.length + 1 := k.isLt
  have hj_lt : j.val < w.length := by omega
  let j' : Fin w.length := ⟨j.val, hj_lt⟩
  have hk_eq : k = j'.succ := Fin.ext (by simp [j']; omega)
  have hj_eq : j = j'.castSucc := Fin.ext rfl
  have hsucc := snakeTileOrigin_succ w j'
  rw [← hk_eq, ← hj_eq] at hsucc
  have hvec1 := congrArg Prod.fst hsucc; have hvec2 := congrArg Prod.snd hsucc
  dsimp [j'] at hvec1 hvec2
  refine ⟨hj_lt, hk_eq, ?_⟩
  cases hw : w[j.val]'hj_lt with
  | up => rfl
  | right => rw [hw, SnakeStep.vec_right] at hvec1 hvec2; omega

private lemma eq_succ_of_origin_add_right (w : List SnakeStep) (j k : Fin (w.length + 1))
    (hx : (snakeTileOrigin w k).1 = (snakeTileOrigin w j).1 + 1)
    (hy : (snakeTileOrigin w k).2 = (snakeTileOrigin w j).2) :
    ∃ h : j.val < w.length, k = (⟨j.val, h⟩ : Fin w.length).succ ∧ w[j.val]'h = .right := by
  have hsk := fst_add_snd_snakeTileOrigin w k
  have hsj := fst_add_snd_snakeTileOrigin w j
  have hk_lt : k.val < w.length + 1 := k.isLt
  have hj_lt : j.val < w.length := by omega
  let j' : Fin w.length := ⟨j.val, hj_lt⟩
  have hk_eq : k = j'.succ := Fin.ext (by simp [j']; omega)
  have hj_eq : j = j'.castSucc := Fin.ext rfl
  have hsucc := snakeTileOrigin_succ w j'
  rw [← hk_eq, ← hj_eq] at hsucc
  have hvec1 := congrArg Prod.fst hsucc; have hvec2 := congrArg Prod.snd hsucc
  dsimp [j'] at hvec1 hvec2
  refine ⟨hj_lt, hk_eq, ?_⟩
  cases hw : w[j.val]'hj_lt with
  | right => rfl
  | up => rw [hw, SnakeStep.vec_up] at hvec1 hvec2; omega

private lemma tileHoriz_ne_tileVert (w : List SnakeStep) (j k : Fin (w.length + 1)) :
    tileBottom w j ≠ tileLeft w k ∧ tileBottom w j ≠ tileRight w k ∧
    tileTop w j ≠ tileLeft w k ∧ tileTop w j ≠ tileRight w k := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro h <;>
    have hs := congrArg Subtype.val h <;>
    simp only [tileBottom, tileTop, tileLeft, tileRight, snakeTileBottomEdge_def,
      snakeTileTopEdge_def, snakeTileLeftEdge_def, snakeTileRightEdge_def, Sym2.eq_iff] at hs <;>
    rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    have hy1 := snd_eq h1 <;> have hy2 := snd_eq h2 <;>
    simp only [snakeTileBL_val, snakeTileBR_val, snakeTileTL_val, snakeTileTR_val] at hy1 hy2 <;>
    omega

private def memTileEdges (w : List SnakeStep) (k : Fin (w.length + 1))
    (e : (snakeGraph w).edgeSet) : Prop :=
  e = tileBottom w k ∨ e = tileTop w k ∨ e = tileLeft w k ∨ e = tileRight w k

private lemma vertex_mem_tile_bounds {w : List SnakeStep} {j : Fin (w.length + 1)}
    {e : (snakeGraph w).edgeSet} {v : snakeVertices w}
    (he : memTileEdges w j e) (hv : v ∈ (e : Sym2 (snakeVertices w))) :
    (snakeTileOrigin w j).1 ≤ (v : ℤ × ℤ).1 ∧
    (v : ℤ × ℤ).1 ≤ (snakeTileOrigin w j).1 + 1 ∧
    (snakeTileOrigin w j).2 ≤ (v : ℤ × ℤ).2 ∧
    (v : ℤ × ℤ).2 ≤ (snakeTileOrigin w j).2 + 1 := by
  rcases he with rfl | rfl | rfl | rfl
  · rw [mem_tileBottom_iff] at hv; rcases hv with rfl | rfl <;> simp
  · rw [mem_tileTop_iff] at hv; rcases hv with rfl | rfl <;> simp
  · rw [mem_tileLeft_iff] at hv; rcases hv with rfl | rfl <;> simp
  · rw [mem_tileRight_iff] at hv; rcases hv with rfl | rfl <;> simp

private lemma memTileEdges_inter_of_lt (w : List SnakeStep) {j k : Fin (w.length + 1)}
    (hjk : j < k) {e : (snakeGraph w).edgeSet}
    (hj : memTileEdges w j e) (hk : memTileEdges w k e) :
    ∃ i : Fin w.length, j = i.castSucc ∧ k = i.succ ∧
      e = if w[i.val] = .right then tileRight w i.castSucc else tileTop w i.castSucc := by
  have hjlt : j.val < k.val := hjk
  have hsk := fst_add_snd_snakeTileOrigin w k
  have hsj := fst_add_snd_snakeTileOrigin w j
  rcases hj with rfl | rfl | rfl | rfl
  · have hb := vertex_mem_tile_bounds hk ((mem_tileBottom_iff w j _).mpr (Or.inl rfl))
    simp only [snakeTileBL_val] at hb; omega
  · have hb1 := vertex_mem_tile_bounds hk ((mem_tileTop_iff w j _).mpr (Or.inl rfl))
    have hb2 := vertex_mem_tile_bounds hk ((mem_tileTop_iff w j _).mpr (Or.inr rfl))
    simp only [snakeTileTL_val, snakeTileTR_val] at hb1 hb2
    obtain ⟨hjlt', hk_eq, hup⟩ := eq_succ_of_origin_add_up w j k (by omega) (by omega)
    let i : Fin w.length := ⟨j.val, hjlt'⟩
    have hj_eq : j = i.castSucc := Fin.ext rfl
    have hne : w[i.val] ≠ .right := by simp [i, hup]
    refine ⟨i, hj_eq, hk_eq, ?_⟩
    rw [← hj_eq, ite_eq_right hne]
  · have hb := vertex_mem_tile_bounds hk ((mem_tileLeft_iff w j _).mpr (Or.inl rfl))
    simp only [snakeTileBL_val] at hb; omega
  · have hb1 := vertex_mem_tile_bounds hk ((mem_tileRight_iff w j _).mpr (Or.inl rfl))
    have hb2 := vertex_mem_tile_bounds hk ((mem_tileRight_iff w j _).mpr (Or.inr rfl))
    simp only [snakeTileBR_val, snakeTileTR_val] at hb1 hb2
    obtain ⟨hjlt', hk_eq, hright⟩ := eq_succ_of_origin_add_right w j k (by omega) (by omega)
    let i : Fin w.length := ⟨j.val, hjlt'⟩
    have hj_eq : j = i.castSucc := Fin.ext rfl
    refine ⟨i, hj_eq, hk_eq, ?_⟩
    rw [← hj_eq, ite_eq_left hright]

end TileGeometry

section ProbeAndDelta

/-- Exposed boundary edge of tile $T_k$ in `snakeGraph w`, belonging exclusively to tile $T_k$:
the left edge at $k = 0$, the bottom edge after a `.right` step, and the left edge after an
`.up` step. -/
@[expose] def tileBoundaryProbeEdge (w : List SnakeStep) (k : Fin (w.length + 1)) :
    (snakeGraph w).edgeSet :=
  if hk : k.val = 0 then
    ⟨snakeTileLeftEdge w k, snakeTileLeftEdge_mem_edgeSet w k⟩
  else
    match w[k.val - 1]'(by omega) with
    | .right => ⟨snakeTileBottomEdge w k, snakeTileBottomEdge_mem_edgeSet w k⟩
    | .up => ⟨snakeTileLeftEdge w k, snakeTileLeftEdge_mem_edgeSet w k⟩

/-- Definitional unfolding of `Combinatorics.Grid.tileBoundaryProbeEdge`. -/
theorem tileBoundaryProbeEdge_def (w : List SnakeStep) (k : Fin (w.length + 1)) :
    tileBoundaryProbeEdge w k =
      if hk : k.val = 0 then
        ⟨snakeTileLeftEdge w k, snakeTileLeftEdge_mem_edgeSet w k⟩
      else
        match w[k.val - 1]'(by omega) with
        | .right => ⟨snakeTileBottomEdge w k, snakeTileBottomEdge_mem_edgeSet w k⟩
        | .up => ⟨snakeTileLeftEdge w k, snakeTileLeftEdge_mem_edgeSet w k⟩ := rfl

/-- At the initial tile $T_0$, `tileBoundaryProbeEdge w 0` is the left edge of $T_0$. -/
@[simp]
theorem tileBoundaryProbeEdge_zero (w : List SnakeStep) :
    tileBoundaryProbeEdge w 0 =
      ⟨snakeTileLeftEdge w 0, snakeTileLeftEdge_mem_edgeSet w 0⟩ := by
  rw [tileBoundaryProbeEdge_def]; simp

/-- After a `.right` step $w[k] = \mathrm{right}$, `tileBoundaryProbeEdge w k.succ` is the bottom
edge of tile $T_{k+1}$. -/
@[simp]
theorem tileBoundaryProbeEdge_succ_right (w : List SnakeStep) (k : Fin w.length)
    (h : w[k.val] = .right) :
    tileBoundaryProbeEdge w k.succ =
      ⟨snakeTileBottomEdge w k.succ, snakeTileBottomEdge_mem_edgeSet w k.succ⟩ := by
  rw [tileBoundaryProbeEdge_def]
  split_ifs with h0
  · exact absurd h0 (Nat.succ_ne_zero k.val)
  · have hget : w[k.succ.val - 1]'(by omega) = .right := by simpa using h
    rw [hget]

/-- After an `.up` step $w[k] = \mathrm{up}$, `tileBoundaryProbeEdge w k.succ` is the left edge of
tile $T_{k+1}$. -/
@[simp]
theorem tileBoundaryProbeEdge_succ_up (w : List SnakeStep) (k : Fin w.length)
    (h : w[k.val] = .up) :
    tileBoundaryProbeEdge w k.succ =
      ⟨snakeTileLeftEdge w k.succ, snakeTileLeftEdge_mem_edgeSet w k.succ⟩ := by
  rw [tileBoundaryProbeEdge_def]
  split_ifs with h0
  · exact absurd h0 (Nat.succ_ne_zero k.val)
  · have hget : w[k.succ.val - 1]'(by omega) = .up := by simpa using h
    rw [hget]

private lemma tileBoundaryProbeEdge_eq_left_or_bottom (w : List SnakeStep)
    (k : Fin (w.length + 1)) :
    tileBoundaryProbeEdge w k = tileLeft w k ∨ tileBoundaryProbeEdge w k = tileBottom w k := by
  rcases Nat.eq_zero_or_pos k.val with hk0 | hkpos
  · left; rw [show k = 0 from Fin.ext hk0, tileBoundaryProbeEdge_zero]; rfl
  · let i : Fin w.length := ⟨k.val - 1, by omega⟩
    rw [show k = i.succ from Fin.ext (by simp [i]; omega)]
    cases hi : w[i.val] with
    | right => right; rw [tileBoundaryProbeEdge_succ_right w i hi]; rfl
    | up => left; rw [tileBoundaryProbeEdge_succ_up w i hi]; rfl

/-- The bottom-left corner `snakeTileBL w k` is an endpoint of `tileBoundaryProbeEdge w k`. -/
theorem tileBoundaryProbeEdge_mem_BL (w : List SnakeStep) (k : Fin (w.length + 1)) :
    snakeTileBL w k ∈ (tileBoundaryProbeEdge w k : Sym2 (snakeVertices w)) := by
  rcases tileBoundaryProbeEdge_eq_left_or_bottom w k with h | h <;> rw [h]
  · exact (mem_tileLeft_iff w k _).mpr (Or.inl rfl)
  · exact (mem_tileBottom_iff w k _).mpr (Or.inl rfl)

private lemma not_memTileEdges_tileBoundaryProbeEdge (w : List SnakeStep)
    {j k : Fin (w.length + 1)} (hjk : j ≠ k) :
    ¬ memTileEdges w j (tileBoundaryProbeEdge w k) := by
  intro hj
  have hk : memTileEdges w k (tileBoundaryProbeEdge w k) := by
    rcases tileBoundaryProbeEdge_eq_left_or_bottom w k with h | h <;> rw [h]
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inl rfl
  rcases lt_trichotomy j k with hlt | rfl | hgt
  · obtain ⟨i, rfl, rfl, he⟩ := memTileEdges_inter_of_lt w hlt hj hk
    cases hi : w[i.val] with
    | right =>
      rw [ite_eq_left hi, tileBoundaryProbeEdge_succ_right w i hi] at he
      exact (tileHoriz_ne_tileVert w i.succ i.castSucc).2.1 he
    | up =>
      have hne : w[i.val] ≠ .right := by simp [hi]
      rw [ite_eq_right hne, tileBoundaryProbeEdge_succ_up w i hi] at he
      exact (tileHoriz_ne_tileVert w i.castSucc i.succ).2.2.1 he.symm
  · exact hjk rfl
  · obtain ⟨i, rfl, rfl, he⟩ := memTileEdges_inter_of_lt w hgt hk hj
    obtain ⟨hBT, _, hBR, hTL, _, hLR⟩ := tileEdges_pairwise_ne w i.castSucc
    rcases tileBoundaryProbeEdge_eq_left_or_bottom w i.castSucc with hp | hp <;>
      rw [hp] at he <;> split_ifs at he
    · exact hLR he
    · exact hTL he.symm
    · exact hBR he
    · exact hBT he

/-- For any distinct tile $j \ne k$, `tileBoundaryProbeEdge w k` is none of the four boundary
edges of tile $T_j$. -/
theorem tileBoundaryProbeEdge_ne_tileEdges (w : List SnakeStep)
    {j k : Fin (w.length + 1)} (hjk : j ≠ k) :
    (tileBoundaryProbeEdge w k : Sym2 (snakeVertices w)) ≠ snakeTileBottomEdge w j ∧
    (tileBoundaryProbeEdge w k : Sym2 (snakeVertices w)) ≠ snakeTileTopEdge w j ∧
    (tileBoundaryProbeEdge w k : Sym2 (snakeVertices w)) ≠ snakeTileLeftEdge w j ∧
    (tileBoundaryProbeEdge w k : Sym2 (snakeVertices w)) ≠ snakeTileRightEdge w j := by
  have hnot := not_memTileEdges_tileBoundaryProbeEdge w hjk
  refine ⟨fun h ↦ hnot (Or.inl (Subtype.ext h)),
    fun h ↦ hnot (Or.inr (Or.inl (Subtype.ext h))),
    fun h ↦ hnot (Or.inr (Or.inr (Or.inl (Subtype.ext h)))),
    fun h ↦ hnot (Or.inr (Or.inr (Or.inr (Subtype.ext h))))⟩

/-- Signed bipartite face-twist delta vector on `snakeGraph w` at tile $T_k$ with orientation
`orient`: equals $+1$ on `(bottom, top)` and $-1$ on `(left, right)` when
`xor orient (decide (Odd k.val)) = true`, the opposite signs when `false`, and `0` off $T_k$. -/
@[expose] def bipartiteTwistDelta (w : List SnakeStep) (orient : Bool)
    (k : Fin (w.length + 1)) (e : (snakeGraph w).edgeSet) : ℤ :=
  let isPos := xor orient (decide (Odd k.val))
  if (e : Sym2 (snakeVertices w)) = snakeTileBottomEdge w k ∨
      (e : Sym2 (snakeVertices w)) = snakeTileTopEdge w k then
    if isPos then 1 else -1
  else if (e : Sym2 (snakeVertices w)) = snakeTileLeftEdge w k ∨
      (e : Sym2 (snakeVertices w)) = snakeTileRightEdge w k then
    if isPos then -1 else 1
  else 0

/-- Definitional unfolding of `Combinatorics.Grid.bipartiteTwistDelta`. -/
theorem bipartiteTwistDelta_def (w : List SnakeStep) (orient : Bool)
    (k : Fin (w.length + 1)) (e : (snakeGraph w).edgeSet) :
    bipartiteTwistDelta w orient k e =
      let isPos := xor orient (decide (Odd k.val))
      if (e : Sym2 (snakeVertices w)) = snakeTileBottomEdge w k ∨
          (e : Sym2 (snakeVertices w)) = snakeTileTopEdge w k then
        if isPos then 1 else -1
      else if (e : Sym2 (snakeVertices w)) = snakeTileLeftEdge w k ∨
          (e : Sym2 (snakeVertices w)) = snakeTileRightEdge w k then
        if isPos then -1 else 1
      else 0 := rfl

/-- On the bottom edge of tile $T_k$, `bipartiteTwistDelta` is `+1` or `-1` according to
`xor orient (decide (Odd k.val))`. -/
@[simp]
theorem bipartiteTwistDelta_bottom (w : List SnakeStep) (orient : Bool)
    (k : Fin (w.length + 1)) :
    bipartiteTwistDelta w orient k
        ⟨snakeTileBottomEdge w k, snakeTileBottomEdge_mem_edgeSet w k⟩ =
      if xor orient (decide (Odd k.val)) then 1 else -1 := by
  rw [bipartiteTwistDelta_def]; simp

/-- On the top edge of tile $T_k$, `bipartiteTwistDelta` is `+1` or `-1` according to
`xor orient (decide (Odd k.val))`. -/
@[simp]
theorem bipartiteTwistDelta_top (w : List SnakeStep) (orient : Bool)
    (k : Fin (w.length + 1)) :
    bipartiteTwistDelta w orient k
        ⟨snakeTileTopEdge w k, snakeTileTopEdge_mem_edgeSet w k⟩ =
      if xor orient (decide (Odd k.val)) then 1 else -1 := by
  rw [bipartiteTwistDelta_def]; simp

/-- On the left edge of tile $T_k$, `bipartiteTwistDelta` is `-1` or `+1` according to
`xor orient (decide (Odd k.val))`. -/
@[simp]
theorem bipartiteTwistDelta_left (w : List SnakeStep) (orient : Bool)
    (k : Fin (w.length + 1)) :
    bipartiteTwistDelta w orient k
        ⟨snakeTileLeftEdge w k, snakeTileLeftEdge_mem_edgeSet w k⟩ =
      if xor orient (decide (Odd k.val)) then -1 else 1 := by
  obtain ⟨hBL, _, hTL, _⟩ := snakeTileHorizontal_ne_vertical w k
  rw [bipartiteTwistDelta_def]; simp [hBL.symm, hTL.symm]

/-- On the right edge of tile $T_k$, `bipartiteTwistDelta` is `-1` or `+1` according to
`xor orient (decide (Odd k.val))`. -/
@[simp]
theorem bipartiteTwistDelta_right (w : List SnakeStep) (orient : Bool)
    (k : Fin (w.length + 1)) :
    bipartiteTwistDelta w orient k
        ⟨snakeTileRightEdge w k, snakeTileRightEdge_mem_edgeSet w k⟩ =
      if xor orient (decide (Odd k.val)) then -1 else 1 := by
  obtain ⟨_, hBR, _, hTR⟩ := snakeTileHorizontal_ne_vertical w k
  rw [bipartiteTwistDelta_def]; simp [hBR.symm, hTR.symm]

/-- Off the four boundary edges of tile $T_k$, `bipartiteTwistDelta` vanishes. -/
theorem bipartiteTwistDelta_of_ne (w : List SnakeStep) (orient : Bool)
    (k : Fin (w.length + 1)) (e : (snakeGraph w).edgeSet)
    (hB : (e : Sym2 (snakeVertices w)) ≠ snakeTileBottomEdge w k)
    (hT : (e : Sym2 (snakeVertices w)) ≠ snakeTileTopEdge w k)
    (hL : (e : Sym2 (snakeVertices w)) ≠ snakeTileLeftEdge w k)
    (hR : (e : Sym2 (snakeVertices w)) ≠ snakeTileRightEdge w k) :
    bipartiteTwistDelta w orient k e = 0 := by
  rw [bipartiteTwistDelta_def]; simp [hB, hT, hL, hR]

private lemma bipartiteTwistDelta_eq_zero_of_not_mem (w : List SnakeStep) (orient : Bool)
    (k : Fin (w.length + 1)) (e : (snakeGraph w).edgeSet) (h : ¬ memTileEdges w k e) :
    bipartiteTwistDelta w orient k e = 0 :=
  bipartiteTwistDelta_of_ne w orient k e
    (fun h1 ↦ h (Or.inl (Subtype.ext h1))) (fun h1 ↦ h (Or.inr (Or.inl (Subtype.ext h1))))
    (fun h1 ↦ h (Or.inr (Or.inr (Or.inl (Subtype.ext h1)))))
    (fun h1 ↦ h (Or.inr (Or.inr (Or.inr (Subtype.ext h1)))))

private lemma bipartiteTwistDelta_eq_indicator (w : List SnakeStep) (orient : Bool)
    (k : Fin (w.length + 1)) (x : (snakeGraph w).edgeSet) :
    bipartiteTwistDelta w orient k x =
      (if xor orient (decide (Odd k.val)) then (1 : ℤ) else -1) *
        ((if x = tileBottom w k then 1 else 0) + (if x = tileTop w k then 1 else 0) -
         (if x = tileLeft w k then 1 else 0) - (if x = tileRight w k then 1 else 0)) := by
  obtain ⟨hBT, hBL, hBR, hTL, hTR, hLR⟩ := tileEdges_pairwise_ne w k
  by_cases hxB : x = tileBottom w k
  · subst hxB
    conv_lhs =>
      rw [show tileBottom w k = ⟨snakeTileBottomEdge w k, snakeTileBottomEdge_mem_edgeSet w k⟩
        from rfl, bipartiteTwistDelta_bottom]
    simp only [hBT, hBL, hBR, ↓reduceIte]
    by_cases hb : (orient ^^ decide (Odd k.val)) = true <;> simp [hb]
  · by_cases hxT : x = tileTop w k
    · subst hxT
      conv_lhs =>
        rw [show tileTop w k = ⟨snakeTileTopEdge w k, snakeTileTopEdge_mem_edgeSet w k⟩ from rfl,
          bipartiteTwistDelta_top]
      simp only [hBT.symm, hTL, hTR, ↓reduceIte]
      by_cases hb : (orient ^^ decide (Odd k.val)) = true <;> simp [hb]
    · by_cases hxL : x = tileLeft w k
      · subst hxL
        conv_lhs =>
          rw [show tileLeft w k = ⟨snakeTileLeftEdge w k, snakeTileLeftEdge_mem_edgeSet w k⟩
            from rfl, bipartiteTwistDelta_left]
        simp only [hBL.symm, hTL.symm, hLR, ↓reduceIte]
        by_cases hb : (orient ^^ decide (Odd k.val)) = true <;> simp [hb]
      · by_cases hxR : x = tileRight w k
        · subst hxR
          conv_lhs =>
            rw [show tileRight w k = ⟨snakeTileRightEdge w k, snakeTileRightEdge_mem_edgeSet w k⟩
              from rfl, bipartiteTwistDelta_right]
          simp only [hBR.symm, hTR.symm, hLR.symm, ↓reduceIte]
          by_cases hb : (orient ^^ decide (Odd k.val)) = true <;> simp [hb]
        · rw [bipartiteTwistDelta_eq_zero_of_not_mem w orient k x
            (fun h ↦ by rcases h with h | h | h | h <;> contradiction)]
          simp [hxB, hxT, hxL, hxR]

private lemma sum_incidence_eq_sum_univ_ite {V : Type*} (G : SimpleGraph V)
    [Fintype G.edgeSet] [DecidableEq V] [∀ v, Fintype (G.incidenceSet v)]
    (f : G.edgeSet → ℤ) (v : V) :
    ∑ e : G.incidenceSet v, f ⟨e.1, G.incidenceSet_subset v e.2⟩ =
      ∑ x : G.edgeSet, if v ∈ (x : Sym2 V) then f x else 0 := by
  classical
  rw [← Finset.sum_filter]
  refine Finset.sum_bij
    (fun (e : G.incidenceSet v) _ ↦ (⟨e.1, G.incidenceSet_subset v e.2⟩ : G.edgeSet))
    (fun e _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.2.2⟩)
    (fun _ _ _ _ h ↦ Subtype.ext (congrArg (Subtype.val : G.edgeSet → Sym2 V) h))
    (fun x hx ↦ ⟨⟨x.1, x.2, (Finset.mem_filter.mp hx).2⟩, Finset.mem_univ _, Subtype.ext rfl⟩)
    (fun _ _ ↦ rfl)

/-- At every vertex $v$ of `snakeGraph w`, the sum of `bipartiteTwistDelta w orient k` over edges
incident to $v$ is zero. -/
theorem sum_bipartiteTwistDelta_incidence (w : List SnakeStep) (orient : Bool)
    (k : Fin (w.length + 1)) (v : snakeVertices w) :
    ∑ e : (snakeGraph w).incidenceSet v,
      bipartiteTwistDelta w orient k ⟨e.1, (snakeGraph w).incidenceSet_subset v e.2⟩ = 0 := by
  classical
  rw [sum_incidence_eq_sum_univ_ite]
  set s : ℤ := if xor orient (decide (Odd k.val)) then 1 else -1
  have hsplit : ∀ x : (snakeGraph w).edgeSet,
      (if v ∈ (x : Sym2 (snakeVertices w)) then bipartiteTwistDelta w orient k x else 0) =
      (if v ∈ (x : Sym2 (snakeVertices w)) then
        s * (if x = tileBottom w k then 1 else 0) else 0) +
      (if v ∈ (x : Sym2 (snakeVertices w)) then
        s * (if x = tileTop w k then 1 else 0) else 0) -
      (if v ∈ (x : Sym2 (snakeVertices w)) then
        s * (if x = tileLeft w k then 1 else 0) else 0) -
      (if v ∈ (x : Sym2 (snakeVertices w)) then
        s * (if x = tileRight w k then 1 else 0) else 0) := fun x ↦ by
    by_cases hv : v ∈ (x : Sym2 (snakeVertices w))
    · simp only [hv, ↓reduceIte, bipartiteTwistDelta_eq_indicator, s]; ring
    · simp only [hv, ↓reduceIte]; ring
  simp_rw [hsplit]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hsum_eq : ∀ e₀ : (snakeGraph w).edgeSet,
      (∑ x : (snakeGraph w).edgeSet,
        if v ∈ (x : Sym2 (snakeVertices w)) then s * (if x = e₀ then 1 else 0) else 0) =
      if v ∈ (e₀ : Sym2 (snakeVertices w)) then s else 0 := fun e₀ ↦ by
    rw [Finset.sum_eq_single e₀]
    · by_cases hv : v ∈ (e₀ : Sym2 (snakeVertices w)) <;> simp [hv]
    · intro x _ hne
      by_cases hv : v ∈ (x : Sym2 (snakeVertices w)) <;> simp [hv, hne]
    · intro hmem; exact (hmem (Finset.mem_univ e₀)).elim
  rw [hsum_eq (tileBottom w k), hsum_eq (tileTop w k), hsum_eq (tileLeft w k),
    hsum_eq (tileRight w k)]
  simp only [mem_tileBottom_iff, mem_tileTop_iff, mem_tileLeft_iff, mem_tileRight_iff]
  obtain ⟨hBL_BR, hBL_TL, hBL_TR, hBR_TL, hBR_TR, hTL_TR⟩ := tileCorners_ne w k
  by_cases hvBL : v = snakeTileBL w k
  · subst hvBL; simp [hBL_BR, hBL_TL, hBL_TR]
  · by_cases hvBR : v = snakeTileBR w k
    · subst hvBR; simp [hvBL, hBR_TL, hBR_TR]
    · by_cases hvTL : v = snakeTileTL w k
      · subst hvTL; simp [hvBL, hvBR, hTL_TR]
      · by_cases hvTR : v = snakeTileTR w k
        · subst hvTR; simp [hvBL, hvBR, hvTL]
        · simp [hvBL, hvBR, hvTL, hvTR]

/-- Tile-indexed single positive bipartite face-twist step at tile $T_k$. -/
@[expose] def snakeBipartiteFaceTwistAt (w : List SnakeStep) (d : snakeVertices w → ℕ)
    (orient : Bool) (k : Fin (w.length + 1))
    (D₁ D₂ : (snakeGraph w).MixedDimerCover d) : Prop :=
  if xor orient (decide (Odd k.val)) then
    ∃ (hL : 1 ≤ D₁.mult ⟨snakeTileLeftEdge w k, snakeTileLeftEdge_mem_edgeSet w k⟩)
      (hR : 1 ≤ D₁.mult ⟨snakeTileRightEdge w k, snakeTileRightEdge_mem_edgeSet w k⟩),
      D₂ = snakeFaceTwist w d k D₁ hL hR
  else
    ∃ (hB : 1 ≤ D₁.mult ⟨snakeTileBottomEdge w k, snakeTileBottomEdge_mem_edgeSet w k⟩)
      (hT : 1 ≤ D₁.mult ⟨snakeTileTopEdge w k, snakeTileTopEdge_mem_edgeSet w k⟩),
      D₂ = snakeReverseFaceTwist w d k D₁ hB hT

/-- Definitional unfolding of `Combinatorics.Grid.snakeBipartiteFaceTwistAt`. -/
theorem snakeBipartiteFaceTwistAt_def (w : List SnakeStep) (d : snakeVertices w → ℕ)
    (orient : Bool) (k : Fin (w.length + 1))
    (D₁ D₂ : (snakeGraph w).MixedDimerCover d) :
    snakeBipartiteFaceTwistAt w d orient k D₁ D₂ ↔
      if xor orient (decide (Odd k.val)) then
        ∃ (hL : 1 ≤ D₁.mult ⟨snakeTileLeftEdge w k, snakeTileLeftEdge_mem_edgeSet w k⟩)
          (hR : 1 ≤ D₁.mult ⟨snakeTileRightEdge w k, snakeTileRightEdge_mem_edgeSet w k⟩),
          D₂ = snakeFaceTwist w d k D₁ hL hR
      else
        ∃ (hB : 1 ≤ D₁.mult ⟨snakeTileBottomEdge w k, snakeTileBottomEdge_mem_edgeSet w k⟩)
          (hT : 1 ≤ D₁.mult ⟨snakeTileTopEdge w k, snakeTileTopEdge_mem_edgeSet w k⟩),
          D₂ = snakeReverseFaceTwist w d k D₁ hB hT := Iff.rfl

/-- `snakeBipartiteFaceTwistStep` holds iff `snakeBipartiteFaceTwistAt` holds at some tile $T_k$. -/
theorem snakeBipartiteFaceTwistStep_iff (w : List SnakeStep) (d : snakeVertices w → ℕ)
    (orient : Bool) (D₁ D₂ : (snakeGraph w).MixedDimerCover d) :
    snakeBipartiteFaceTwistStep w d orient D₁ D₂ ↔
      ∃ k : Fin (w.length + 1), snakeBipartiteFaceTwistAt w d orient k D₁ D₂ := by
  rw [snakeBipartiteFaceTwistStep_def]; rfl

/-- A single positive bipartite face twist at tile $T_k$ adds `bipartiteTwistDelta w orient k`
to the integer edge multiplicities. -/
theorem bipartiteTwistDelta_of_step (w : List SnakeStep) (d : snakeVertices w → ℕ)
    (orient : Bool) {k : Fin (w.length + 1)}
    {D₁ D₂ : (snakeGraph w).MixedDimerCover d}
    (hstep : snakeBipartiteFaceTwistAt w d orient k D₁ D₂)
    (e : (snakeGraph w).edgeSet) :
    (D₂.mult e : ℤ) = (D₁.mult e : ℤ) + bipartiteTwistDelta w orient k e := by
  cases hdir : (orient ^^ decide (Odd k.val))
  · simp only [snakeBipartiteFaceTwistAt_def, hdir, Bool.false_eq_true, ↓reduceIte] at hstep
    obtain ⟨hB, hT, rfl⟩ := hstep
    by_cases heB : e = tileBottom w k
    · subst heB
      rw [show tileBottom w k = ⟨snakeTileBottomEdge w k, snakeTileBottomEdge_mem_edgeSet w k⟩
        from rfl]
      simp only [snakeReverseFaceTwist_mult_bottom, bipartiteTwistDelta_bottom, hdir,
        Bool.false_eq_true, ↓reduceIte, Int.ofNat_sub hB]; omega
    · by_cases heT : e = tileTop w k
      · subst heT
        rw [show tileTop w k = ⟨snakeTileTopEdge w k, snakeTileTopEdge_mem_edgeSet w k⟩ from rfl]
        simp only [snakeReverseFaceTwist_mult_top, bipartiteTwistDelta_top, hdir,
          Bool.false_eq_true, ↓reduceIte, Int.ofNat_sub hT]; omega
      · by_cases heL : e = tileLeft w k
        · subst heL
          rw [show tileLeft w k = ⟨snakeTileLeftEdge w k, snakeTileLeftEdge_mem_edgeSet w k⟩
            from rfl]
          simp only [snakeReverseFaceTwist_mult_left, bipartiteTwistDelta_left, hdir,
            Bool.false_eq_true, ↓reduceIte]; omega
        · by_cases heR : e = tileRight w k
          · subst heR
            rw [show tileRight w k = ⟨snakeTileRightEdge w k, snakeTileRightEdge_mem_edgeSet w k⟩
              from rfl]
            simp only [snakeReverseFaceTwist_mult_right, bipartiteTwistDelta_right, hdir,
              Bool.false_eq_true, ↓reduceIte]; omega
          · rw [snakeReverseFaceTwist_mult_of_ne w d k D₁ hB hT e
              (fun h ↦ heB (Subtype.ext h)) (fun h ↦ heT (Subtype.ext h))
              (fun h ↦ heL (Subtype.ext h)) (fun h ↦ heR (Subtype.ext h)),
              bipartiteTwistDelta_eq_zero_of_not_mem w orient k e
                (fun h ↦ by rcases h with h | h | h | h <;> contradiction), add_zero]
  · simp only [snakeBipartiteFaceTwistAt_def, hdir, ↓reduceIte] at hstep
    obtain ⟨hL, hR, rfl⟩ := hstep
    by_cases heB : e = tileBottom w k
    · subst heB
      rw [show tileBottom w k = ⟨snakeTileBottomEdge w k, snakeTileBottomEdge_mem_edgeSet w k⟩
        from rfl]
      simp only [snakeFaceTwist_mult_bottom, bipartiteTwistDelta_bottom, hdir, ↓reduceIte]; omega
    · by_cases heT : e = tileTop w k
      · subst heT
        rw [show tileTop w k = ⟨snakeTileTopEdge w k, snakeTileTopEdge_mem_edgeSet w k⟩ from rfl]
        simp only [snakeFaceTwist_mult_top, bipartiteTwistDelta_top, hdir, ↓reduceIte]; omega
      · by_cases heL : e = tileLeft w k
        · subst heL
          rw [show tileLeft w k = ⟨snakeTileLeftEdge w k, snakeTileLeftEdge_mem_edgeSet w k⟩
            from rfl]
          simp only [snakeFaceTwist_mult_left, bipartiteTwistDelta_left, hdir, ↓reduceIte,
            Int.ofNat_sub hL]; omega
        · by_cases heR : e = tileRight w k
          · subst heR
            rw [show tileRight w k = ⟨snakeTileRightEdge w k, snakeTileRightEdge_mem_edgeSet w k⟩
              from rfl]
            simp only [snakeFaceTwist_mult_right, bipartiteTwistDelta_right, hdir, ↓reduceIte,
              Int.ofNat_sub hR]; omega
          · rw [snakeFaceTwist_mult_of_ne w d k D₁ hL hR e
              (fun h ↦ heB (Subtype.ext h)) (fun h ↦ heT (Subtype.ext h))
              (fun h ↦ heL (Subtype.ext h)) (fun h ↦ heR (Subtype.ext h)),
              bipartiteTwistDelta_eq_zero_of_not_mem w orient k e
                (fun h ↦ by rcases h with h | h | h | h <;> contradiction), add_zero]

/-- On `tileBoundaryProbeEdge w k`, the delta vector of tile $j \ne k$ is zero. -/
@[simp]
theorem bipartiteTwistDelta_tileBoundaryProbeEdge_of_ne (w : List SnakeStep) (orient : Bool)
    {j k : Fin (w.length + 1)} (hjk : j ≠ k) :
    bipartiteTwistDelta w orient j (tileBoundaryProbeEdge w k) = 0 :=
  bipartiteTwistDelta_eq_zero_of_not_mem w orient j _ (not_memTileEdges_tileBoundaryProbeEdge w hjk)

/-- On `tileBoundaryProbeEdge w k`, the delta vector of tile $k$ lies in `{-1, 1}`. -/
theorem bipartiteTwistDelta_tileBoundaryProbeEdge_self (w : List SnakeStep) (orient : Bool)
    (k : Fin (w.length + 1)) :
    bipartiteTwistDelta w orient k (tileBoundaryProbeEdge w k) = 1 ∨
    bipartiteTwistDelta w orient k (tileBoundaryProbeEdge w k) = -1 := by
  rcases tileBoundaryProbeEdge_eq_left_or_bottom w k with h | h <;> rw [h]
  · have hL : tileLeft w k = ⟨snakeTileLeftEdge w k, snakeTileLeftEdge_mem_edgeSet w k⟩ := rfl
    rw [hL, bipartiteTwistDelta_left]
    by_cases hb : (orient ^^ decide (Odd k.val)) = true <;> simp [hb]
  · have hB : tileBottom w k =
        ⟨snakeTileBottomEdge w k, snakeTileBottomEdge_mem_edgeSet w k⟩ := rfl
    rw [hB, bipartiteTwistDelta_bottom]
    by_cases hb : (orient ^^ decide (Odd k.val)) = true <;> simp [hb]

/-- The square of `bipartiteTwistDelta w orient k (tileBoundaryProbeEdge w k)` is `1`. -/
@[simp]
theorem bipartiteTwistDelta_tileBoundaryProbeEdge_sq (w : List SnakeStep) (orient : Bool)
    (k : Fin (w.length + 1)) :
    bipartiteTwistDelta w orient k (tileBoundaryProbeEdge w k) *
      bipartiteTwistDelta w orient k (tileBoundaryProbeEdge w k) = 1 := by
  rcases bipartiteTwistDelta_tileBoundaryProbeEdge_self w orient k with h | h <;>
    rw [h] <;> norm_num

/-- Orthogonality of `bipartiteTwistDelta` on `tileBoundaryProbeEdge`: diagonal entries lie in
`{-1, 1}` and off-diagonal entries vanish. -/
theorem bipartiteTwistDelta_tileBoundaryProbeEdge (w : List SnakeStep) (orient : Bool)
    (k : Fin (w.length + 1)) :
    (bipartiteTwistDelta w orient k (tileBoundaryProbeEdge w k) ∈ ({-1, 1} : Finset ℤ)) ∧
    ∀ j : Fin (w.length + 1), j ≠ k →
      bipartiteTwistDelta w orient j (tileBoundaryProbeEdge w k) = 0 := by
  refine ⟨?_, fun j hjk ↦ bipartiteTwistDelta_tileBoundaryProbeEdge_of_ne w orient hjk⟩
  rcases bipartiteTwistDelta_tileBoundaryProbeEdge_self w orient k with h | h <;> simp [h]

end ProbeAndDelta

section CycleBasis

/-- Signed integer twist coordinate of a mixed dimer cover `D` relative to base cover `D₀` at
tile $T_k$. -/
@[expose] def snakeTwistCoord (w : List SnakeStep) (d : snakeVertices w → ℕ) (orient : Bool)
    (D₀ D : (snakeGraph w).MixedDimerCover d) (k : Fin (w.length + 1)) : ℤ :=
  bipartiteTwistDelta w orient k (tileBoundaryProbeEdge w k) *
    ((D.mult (tileBoundaryProbeEdge w k) : ℤ) - (D₀.mult (tileBoundaryProbeEdge w k) : ℤ))

/-- Definitional unfolding of `Combinatorics.Grid.snakeTwistCoord`. -/
theorem snakeTwistCoord_def (w : List SnakeStep) (d : snakeVertices w → ℕ) (orient : Bool)
    (D₀ D : (snakeGraph w).MixedDimerCover d) (k : Fin (w.length + 1)) :
    snakeTwistCoord w d orient D₀ D k =
      bipartiteTwistDelta w orient k (tileBoundaryProbeEdge w k) *
        ((D.mult (tileBoundaryProbeEdge w k) : ℤ) -
          (D₀.mult (tileBoundaryProbeEdge w k) : ℤ)) := rfl

private lemma eq_zero_of_sum_incidence_eq_zero {V : Type*} (G : SimpleGraph V)
    [∀ v, Fintype (G.incidenceSet v)] (f : G.edgeSet → ℤ) (v : V)
    (hsum : ∑ e : G.incidenceSet v, f ⟨e.1, G.incidenceSet_subset v e.2⟩ = 0)
    (e₀ : G.edgeSet) (hv : v ∈ (e₀ : Sym2 V))
    (hrest : ∀ e : G.edgeSet, v ∈ (e : Sym2 V) → e ≠ e₀ → f e = 0) :
    f e₀ = 0 := by
  classical
  let x₀ : G.incidenceSet v := ⟨e₀.1, e₀.2, hv⟩
  have hsing : ∑ e : G.incidenceSet v, f ⟨e.1, G.incidenceSet_subset v e.2⟩ = f e₀ := by
    rw [Finset.sum_eq_single x₀]
    · intro e _ hne
      apply hrest ⟨e.1, G.incidenceSet_subset v e.2⟩ e.2.2
      intro heq
      exact hne (Subtype.ext (congrArg (Subtype.val : G.edgeSet → Sym2 V) heq))
    · simp
  omega

private lemma edge_mem_tile_of_edgeSet (w : List SnakeStep) (e : (snakeGraph w).edgeSet) :
    ∃ j : Fin (w.length + 1), memTileEdges w j e := by
  rcases e with ⟨x, hx⟩
  induction x using Sym2.ind with
  | _ u v =>
    rw [SimpleGraph.mem_edgeSet, snakeGraph_adj_iff_exists_tile] at hx
    rcases hx with ⟨j, h | h | h | h⟩
    · exact ⟨j, Or.inl (Subtype.ext h)⟩
    · exact ⟨j, Or.inr (Or.inl (Subtype.ext h))⟩
    · exact ⟨j, Or.inr (Or.inr (Or.inl (Subtype.ext h)))⟩
    · exact ⟨j, Or.inr (Or.inr (Or.inr (Subtype.ext h)))⟩

private lemma edge_incident_BL_zero (w : List SnakeStep) (e : (snakeGraph w).edgeSet)
    (hv : snakeTileBL w 0 ∈ (e : Sym2 (snakeVertices w))) :
    e = tileBottom w 0 ∨ e = tileLeft w 0 := by
  obtain ⟨j, hj⟩ := edge_mem_tile_of_edgeSet w e
  have hb := vertex_mem_tile_bounds hj hv
  simp only [snakeTileBL_val, snakeTileOrigin_zero] at hb
  have hsj := fst_add_snd_snakeTileOrigin w j
  have hj0 : j = 0 := Fin.ext (by simp only [Fin.val_zero]; omega)
  subst hj0
  obtain ⟨hBL_BR, hBL_TL, hBL_TR, _, _, _⟩ := tileCorners_ne w 0
  rcases hj with rfl | rfl | rfl | rfl
  · exact Or.inl rfl
  · rw [mem_tileTop_iff] at hv
    rcases hv with h | h
    · exact absurd h hBL_TL
    · exact absurd h hBL_TR
  · exact Or.inr rfl
  · rw [mem_tileRight_iff] at hv
    rcases hv with h | h
    · exact absurd h hBL_BR
    · exact absurd h hBL_TR

private lemma edge_incident_TL (w : List SnakeStep) (k : Fin (w.length + 1))
    (e : (snakeGraph w).edgeSet) (hv : snakeTileTL w k ∈ (e : Sym2 (snakeVertices w))) :
    e = tileLeft w k ∨ e = tileTop w k ∨
    (∃ h : 0 < k.val, e = tileTop w ⟨k.val - 1, by omega⟩) ∨
    (∃ h : k.val < w.length, e = tileBoundaryProbeEdge w ⟨k.val + 1, by omega⟩) := by
  obtain ⟨j, hj⟩ := edge_mem_tile_of_edgeSet w e
  have hb := vertex_mem_tile_bounds hj hv
  simp only [snakeTileTL_val] at hb
  have hsk := fst_add_snd_snakeTileOrigin w k
  have hsj := fst_add_snd_snakeTileOrigin w j
  rcases lt_trichotomy j k with hlt | rfl | hgt
  · have hkpos : 0 < k.val := by omega
    have hxm := snakeTileOrigin_fst_mono w hlt.le
    have hym := snakeTileOrigin_snd_mono w hlt.le
    obtain ⟨hjlt, hk_eq, hright⟩ := eq_succ_of_origin_add_right w j k (by omega) (by omega)
    have hj_eq : j = ⟨k.val - 1, by omega⟩ := Fin.ext (by
      have := congrArg Fin.val hk_eq; dsimp at this ⊢; omega)
    rcases hj with rfl | rfl | rfl | rfl
    · rw [mem_tileBottom_iff] at hv; rcases hv with h | h <;>
        have hx := fst_eq h <;> have hy := snd_eq h <;>
        simp only [snakeTileTL_val, snakeTileBL_val, snakeTileBR_val] at hx hy <;> omega
    · exact Or.inr (Or.inr (Or.inl ⟨hkpos, hj_eq ▸ rfl⟩))
    · rw [mem_tileLeft_iff] at hv; rcases hv with h | h <;>
        have hx := fst_eq h <;> have hy := snd_eq h <;>
        simp only [snakeTileTL_val, snakeTileBL_val] at hx hy <;> omega
    · exact Or.inl (by
        rw [show j = (⟨j.val, hjlt⟩ : Fin w.length).castSucc from Fin.ext rfl, hk_eq]
        exact Subtype.ext (sharedEdge_right w ⟨j.val, hjlt⟩ hright))
  · obtain ⟨_, hBL_TL, _, hBR_TL, _, hTL_TR⟩ := tileCorners_ne w j
    rcases hj with rfl | rfl | rfl | rfl
    · rw [mem_tileBottom_iff] at hv
      rcases hv with h | h
      · exact absurd h.symm hBL_TL
      · exact absurd h.symm hBR_TL
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl rfl
    · rw [mem_tileRight_iff] at hv
      rcases hv with h | h
      · exact absurd h.symm hBR_TL
      · exact absurd h hTL_TR
  · have hxm := snakeTileOrigin_fst_mono w hgt.le
    have hym := snakeTileOrigin_snd_mono w hgt.le
    obtain ⟨hklt, hj_eq, hup⟩ := eq_succ_of_origin_add_up w k j (by omega) (by omega)
    have hj_eq' : j = ⟨k.val + 1, by omega⟩ := Fin.ext (by
      have := congrArg Fin.val hj_eq; dsimp at this ⊢; omega)
    rcases hj with rfl | rfl | rfl | rfl
    · exact Or.inr (Or.inl (by
        rw [hj_eq]; exact Subtype.ext (sharedEdge_up w ⟨k.val, hklt⟩ hup).symm))
    · rw [mem_tileTop_iff] at hv; rcases hv with h | h <;>
        have hx := fst_eq h <;> have hy := snd_eq h <;>
        simp only [snakeTileTL_val, snakeTileTR_val] at hx hy <;> omega
    · exact Or.inr (Or.inr (Or.inr ⟨hklt, by
        let m : Fin w.length := ⟨k.val, hklt⟩
        have hp : tileBoundaryProbeEdge w m.succ = tileLeft w m.succ :=
          tileBoundaryProbeEdge_succ_up w m hup
        rw [hj_eq, ← hp, ← hj_eq, hj_eq']⟩))
    · rw [mem_tileRight_iff] at hv; rcases hv with h | h <;>
        have hx := fst_eq h <;> have hy := snd_eq h <;>
        simp only [snakeTileTL_val, snakeTileBR_val, snakeTileTR_val] at hx hy <;> omega

private lemma edge_incident_BR (w : List SnakeStep) (k : Fin (w.length + 1))
    (e : (snakeGraph w).edgeSet) (hv : snakeTileBR w k ∈ (e : Sym2 (snakeVertices w))) :
    e = tileBottom w k ∨ e = tileRight w k ∨
    (∃ h : 0 < k.val, e = tileRight w ⟨k.val - 1, by omega⟩) ∨
    (∃ h : k.val < w.length, e = tileBoundaryProbeEdge w ⟨k.val + 1, by omega⟩) := by
  obtain ⟨j, hj⟩ := edge_mem_tile_of_edgeSet w e
  have hb := vertex_mem_tile_bounds hj hv
  simp only [snakeTileBR_val] at hb
  have hsk := fst_add_snd_snakeTileOrigin w k
  have hsj := fst_add_snd_snakeTileOrigin w j
  rcases lt_trichotomy j k with hlt | rfl | hgt
  · have hkpos : 0 < k.val := by omega
    have hxm := snakeTileOrigin_fst_mono w hlt.le
    have hym := snakeTileOrigin_snd_mono w hlt.le
    obtain ⟨hjlt, hk_eq, hup⟩ := eq_succ_of_origin_add_up w j k (by omega) (by omega)
    have hj_eq : j = ⟨k.val - 1, by omega⟩ := Fin.ext (by
      have := congrArg Fin.val hk_eq; dsimp at this ⊢; omega)
    rcases hj with rfl | rfl | rfl | rfl
    · rw [mem_tileBottom_iff] at hv; rcases hv with h | h <;>
        have hx := fst_eq h <;> have hy := snd_eq h <;>
        simp only [snakeTileBR_val, snakeTileBL_val] at hx hy <;> omega
    · exact Or.inl (by
        rw [show j = (⟨j.val, hjlt⟩ : Fin w.length).castSucc from Fin.ext rfl, hk_eq]
        exact Subtype.ext (sharedEdge_up w ⟨j.val, hjlt⟩ hup))
    · rw [mem_tileLeft_iff] at hv; rcases hv with h | h <;>
        have hx := fst_eq h <;> have hy := snd_eq h <;>
        simp only [snakeTileBR_val, snakeTileBL_val, snakeTileTL_val] at hx hy <;> omega
    · exact Or.inr (Or.inr (Or.inl ⟨hkpos, hj_eq ▸ rfl⟩))
  · obtain ⟨hBL_BR, _, _, hBR_TL, hBR_TR, _⟩ := tileCorners_ne w j
    rcases hj with rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · rw [mem_tileTop_iff] at hv
      rcases hv with h | h
      · exact absurd h hBR_TL
      · exact absurd h hBR_TR
    · rw [mem_tileLeft_iff] at hv
      rcases hv with h | h
      · exact absurd h.symm hBL_BR
      · exact absurd h hBR_TL
    · exact Or.inr (Or.inl rfl)
  · have hxm := snakeTileOrigin_fst_mono w hgt.le
    have hym := snakeTileOrigin_snd_mono w hgt.le
    obtain ⟨hklt, hj_eq, hright⟩ := eq_succ_of_origin_add_right w k j (by omega) (by omega)
    have hj_eq' : j = ⟨k.val + 1, by omega⟩ := Fin.ext (by
      have := congrArg Fin.val hj_eq; dsimp at this ⊢; omega)
    rcases hj with rfl | rfl | rfl | rfl
    · exact Or.inr (Or.inr (Or.inr ⟨hklt, by
        let m : Fin w.length := ⟨k.val, hklt⟩
        have hp : tileBoundaryProbeEdge w m.succ = tileBottom w m.succ :=
          tileBoundaryProbeEdge_succ_right w m hright
        rw [hj_eq, ← hp, ← hj_eq, hj_eq']⟩))
    · rw [mem_tileTop_iff] at hv; rcases hv with h | h <;>
        have hx := fst_eq h <;> have hy := snd_eq h <;>
        simp only [snakeTileBR_val, snakeTileTL_val, snakeTileTR_val] at hx hy <;> omega
    · exact Or.inr (Or.inl (by
        rw [hj_eq]; exact Subtype.ext (sharedEdge_right w ⟨k.val, hklt⟩ hright).symm))
    · rw [mem_tileRight_iff] at hv; rcases hv with h | h <;>
        have hx := fst_eq h <;> have hy := snd_eq h <;>
        simp only [snakeTileBR_val, snakeTileTR_val] at hx hy <;> omega

/-- **Fundamental cycle-basis representation theorem**: for any two mixed dimer covers `D₀, D` of
`snakeGraph w` with the same vertex weight `d`, the difference `D.mult - D₀.mult` is the linear
combination of `bipartiteTwistDelta w orient k` weighted by `snakeTwistCoord w d orient D₀ D k`. -/
theorem mult_eq_add_sum_snakeTwistCoord (w : List SnakeStep) (d : snakeVertices w → ℕ)
    (orient : Bool) (D₀ D : (snakeGraph w).MixedDimerCover d)
    (e : (snakeGraph w).edgeSet) :
    (D.mult e : ℤ) = (D₀.mult e : ℤ) +
      ∑ k : Fin (w.length + 1),
        snakeTwistCoord w d orient D₀ D k * bipartiteTwistDelta w orient k e := by
  classical
  let f : (snakeGraph w).edgeSet → ℤ := fun x ↦
    (D.mult x : ℤ) - (D₀.mult x : ℤ) -
      ∑ k : Fin (w.length + 1),
        snakeTwistCoord w d orient D₀ D k * bipartiteTwistDelta w orient k x
  have hprobe : ∀ k : Fin (w.length + 1), f (tileBoundaryProbeEdge w k) = 0 := fun k ↦ by
    dsimp [f]
    have hsum : (∑ j : Fin (w.length + 1),
        snakeTwistCoord w d orient D₀ D j *
          bipartiteTwistDelta w orient j (tileBoundaryProbeEdge w k)) =
        snakeTwistCoord w d orient D₀ D k *
          bipartiteTwistDelta w orient k (tileBoundaryProbeEdge w k) := by
      rw [Finset.sum_eq_single k]
      · intro j _ hjk
        rw [bipartiteTwistDelta_tileBoundaryProbeEdge_of_ne w orient hjk, mul_zero]
      · intro hmem; exact (hmem (Finset.mem_univ k)).elim
    rw [hsum, snakeTwistCoord_def]
    have hsq := bipartiteTwistDelta_tileBoundaryProbeEdge_sq w orient k
    have hcalc : (bipartiteTwistDelta w orient k (tileBoundaryProbeEdge w k) *
        ((D.mult (tileBoundaryProbeEdge w k) : ℤ) -
          (D₀.mult (tileBoundaryProbeEdge w k) : ℤ))) *
        bipartiteTwistDelta w orient k (tileBoundaryProbeEdge w k) =
        (bipartiteTwistDelta w orient k (tileBoundaryProbeEdge w k) *
          bipartiteTwistDelta w orient k (tileBoundaryProbeEdge w k)) *
        ((D.mult (tileBoundaryProbeEdge w k) : ℤ) -
          (D₀.mult (tileBoundaryProbeEdge w k) : ℤ)) := by ring
    rw [hcalc, hsq, one_mul]; omega
  have hvertex : ∀ v : snakeVertices w,
      ∑ x : (snakeGraph w).incidenceSet v,
        f ⟨x.1, (snakeGraph w).incidenceSet_subset v x.2⟩ = 0 := fun v ↦ by
    dsimp [f]
    simp only [Finset.sum_sub_distrib]
    have hD : (∑ x : (snakeGraph w).incidenceSet v,
        (D.mult ⟨x.1, (snakeGraph w).incidenceSet_subset v x.2⟩ : ℤ)) = (d v : ℤ) := by
      exact_mod_cast D.sum_incidence_eq v
    have hD₀ : (∑ x : (snakeGraph w).incidenceSet v,
        (D₀.mult ⟨x.1, (snakeGraph w).incidenceSet_subset v x.2⟩ : ℤ)) = (d v : ℤ) := by
      exact_mod_cast D₀.sum_incidence_eq v
    have hΔ : (∑ x : (snakeGraph w).incidenceSet v,
        ∑ k : Fin (w.length + 1),
          snakeTwistCoord w d orient D₀ D k *
            bipartiteTwistDelta w orient k
              ⟨x.1, (snakeGraph w).incidenceSet_subset v x.2⟩) = 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [← Finset.mul_sum, sum_bipartiteTwistDelta_incidence, mul_zero]
    rw [hD, hD₀, hΔ]; omega
  have htile : ∀ m : ℕ, ∀ hm : m < w.length + 1,
      f (tileBottom w ⟨m, hm⟩) = 0 ∧ f (tileTop w ⟨m, hm⟩) = 0 ∧
      f (tileLeft w ⟨m, hm⟩) = 0 ∧ f (tileRight w ⟨m, hm⟩) = 0 := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro hm
      have hBL_zero : f (tileBottom w ⟨m, hm⟩) = 0 ∧ f (tileLeft w ⟨m, hm⟩) = 0 := by
        rcases Nat.eq_zero_or_pos m with rfl | hmpos
        · have hk0 : (⟨0, hm⟩ : Fin (w.length + 1)) = 0 := Fin.ext rfl
          rw [hk0]
          have hL0 : f (tileLeft w 0) = 0 := by
            have hp := hprobe 0; rwa [tileBoundaryProbeEdge_zero] at hp
          refine ⟨?_, hL0⟩
          refine eq_zero_of_sum_incidence_eq_zero (snakeGraph w) f (snakeTileBL w 0)
            (hvertex (snakeTileBL w 0)) (tileBottom w 0)
            ((mem_tileBottom_iff w 0 _).mpr (Or.inl rfl)) fun x hv hne ↦ ?_
          rcases edge_incident_BL_zero w x hv with rfl | rfl
          · exact absurd rfl hne
          · exact hL0
        · have hm1_lt : m - 1 < w.length + 1 := by omega
          obtain ⟨_, hT', _, hR'⟩ := ih (m - 1) (by omega) hm1_lt
          let i : Fin w.length := ⟨m - 1, by omega⟩
          have hk_eq : (⟨m, hm⟩ : Fin (w.length + 1)) = i.succ := Fin.ext (by simp [i]; omega)
          have hk'_eq : (⟨m - 1, hm1_lt⟩ : Fin (w.length + 1)) = i.castSucc := Fin.ext rfl
          rw [hk'_eq] at hT' hR'
          rw [hk_eq]
          cases hi : w[i.val] with
          | right =>
            have hL_zero : f (tileLeft w i.succ) = 0 :=
              (Subtype.ext (sharedEdge_right w i hi).symm : tileLeft w i.succ =
                tileRight w i.castSucc) ▸ hR'
            have hB_zero : f (tileBottom w i.succ) = 0 := by
              have hp := hprobe i.succ; rwa [tileBoundaryProbeEdge_succ_right w i hi] at hp
            exact ⟨hB_zero, hL_zero⟩
          | up =>
            have hB_zero : f (tileBottom w i.succ) = 0 :=
              (Subtype.ext (sharedEdge_up w i hi).symm : tileBottom w i.succ =
                tileTop w i.castSucc) ▸ hT'
            have hL_zero : f (tileLeft w i.succ) = 0 := by
              have hp := hprobe i.succ; rwa [tileBoundaryProbeEdge_succ_up w i hi] at hp
            exact ⟨hB_zero, hL_zero⟩
      have hT_zero : f (tileTop w ⟨m, hm⟩) = 0 := by
        refine eq_zero_of_sum_incidence_eq_zero (snakeGraph w) f (snakeTileTL w ⟨m, hm⟩)
          (hvertex (snakeTileTL w ⟨m, hm⟩)) (tileTop w ⟨m, hm⟩)
          ((mem_tileTop_iff w ⟨m, hm⟩ _).mpr (Or.inl rfl)) fun x hv hne ↦ ?_
        rcases edge_incident_TL w ⟨m, hm⟩ x hv with
          rfl | rfl | ⟨hkpos, rfl⟩ | ⟨hklt, rfl⟩
        · exact hBL_zero.2
        · exact absurd rfl hne
        · dsimp at hkpos; exact (ih (m - 1) (by omega) (by omega)).2.1
        · dsimp at hklt; exact hprobe ⟨m + 1, by omega⟩
      have hR_zero : f (tileRight w ⟨m, hm⟩) = 0 := by
        refine eq_zero_of_sum_incidence_eq_zero (snakeGraph w) f (snakeTileBR w ⟨m, hm⟩)
          (hvertex (snakeTileBR w ⟨m, hm⟩)) (tileRight w ⟨m, hm⟩)
          ((mem_tileRight_iff w ⟨m, hm⟩ _).mpr (Or.inl rfl)) fun x hv hne ↦ ?_
        rcases edge_incident_BR w ⟨m, hm⟩ x hv with
          rfl | rfl | ⟨hkpos, rfl⟩ | ⟨hklt, rfl⟩
        · exact hBL_zero.1
        · exact absurd rfl hne
        · dsimp at hkpos; exact (ih (m - 1) (by omega) (by omega)).2.2.2
        · dsimp at hklt; exact hprobe ⟨m + 1, by omega⟩
      exact ⟨hBL_zero.1, hT_zero, hBL_zero.2, hR_zero⟩
  obtain ⟨k, rfl | rfl | rfl | rfl⟩ := edge_mem_tile_of_edgeSet w e
  · have h0 := (htile k.val k.isLt).1; dsimp [f] at h0; omega
  · have h0 := (htile k.val k.isLt).2.1; dsimp [f] at h0; omega
  · have h0 := (htile k.val k.isLt).2.2.1; dsimp [f] at h0; omega
  · have h0 := (htile k.val k.isLt).2.2.2; dsimp [f] at h0; omega

/-- Every mixed dimer cover has zero twist coordinates relative to itself. -/
@[simp]
theorem snakeTwistCoord_self (w : List SnakeStep) (d : snakeVertices w → ℕ) (orient : Bool)
    (D₀ : (snakeGraph w).MixedDimerCover d) (k : Fin (w.length + 1)) :
    snakeTwistCoord w d orient D₀ D₀ k = 0 := by
  rw [snakeTwistCoord_def, sub_self, mul_zero]

/-- Twist coordinates are additive across triples of mixed dimer covers:
`coord D₀ D₂ k = coord D₀ D₁ k + coord D₁ D₂ k`. -/
theorem snakeTwistCoord_add (w : List SnakeStep) (d : snakeVertices w → ℕ) (orient : Bool)
    (D₀ D₁ D₂ : (snakeGraph w).MixedDimerCover d) (k : Fin (w.length + 1)) :
    snakeTwistCoord w d orient D₀ D₂ k =
      snakeTwistCoord w d orient D₀ D₁ k + snakeTwistCoord w d orient D₁ D₂ k := by
  simp only [snakeTwistCoord_def]; ring

/-- A mixed dimer cover is uniquely determined by its twist coordinates relative to a fixed
base cover `D₀`. -/
theorem snakeTwistCoord_injective (w : List SnakeStep) (d : snakeVertices w → ℕ)
    (orient : Bool) (D₀ : (snakeGraph w).MixedDimerCover d)
    {D₁ D₂ : (snakeGraph w).MixedDimerCover d}
    (h : ∀ k : Fin (w.length + 1),
      snakeTwistCoord w d orient D₀ D₁ k = snakeTwistCoord w d orient D₀ D₂ k) :
    D₁ = D₂ := by
  refine SimpleGraph.MixedDimerCover.ext_mult fun e ↦ ?_
  have h1 := mult_eq_add_sum_snakeTwistCoord w d orient D₀ D₁ e
  have h2 := mult_eq_add_sum_snakeTwistCoord w d orient D₀ D₂ e
  have hsum : (∑ k : Fin (w.length + 1),
      snakeTwistCoord w d orient D₀ D₁ k * bipartiteTwistDelta w orient k e) =
      ∑ k : Fin (w.length + 1),
      snakeTwistCoord w d orient D₀ D₂ k * bipartiteTwistDelta w orient k e :=
    Finset.sum_congr rfl fun k _ ↦ by rw [h k]
  omega

/-- A single positive bipartite face-twist step at tile $T_{k₀}$ increments coordinate $k₀$ by
`1` and leaves all other coordinates unchanged. -/
theorem snakeTwistCoord_of_step (w : List SnakeStep) (d : snakeVertices w → ℕ) (orient : Bool)
    (D₀ : (snakeGraph w).MixedDimerCover d) {k₀ : Fin (w.length + 1)}
    {D₁ D₂ : (snakeGraph w).MixedDimerCover d}
    (hstep : snakeBipartiteFaceTwistAt w d orient k₀ D₁ D₂)
    (k : Fin (w.length + 1)) :
    snakeTwistCoord w d orient D₀ D₂ k =
      snakeTwistCoord w d orient D₀ D₁ k + if k = k₀ then 1 else 0 := by
  rw [snakeTwistCoord_add]
  congr 1
  rw [snakeTwistCoord_def, bipartiteTwistDelta_of_step w d orient hstep]
  have hsub : (D₁.mult (tileBoundaryProbeEdge w k) : ℤ) +
      bipartiteTwistDelta w orient k₀ (tileBoundaryProbeEdge w k) -
      (D₁.mult (tileBoundaryProbeEdge w k) : ℤ) =
      bipartiteTwistDelta w orient k₀ (tileBoundaryProbeEdge w k) := by ring
  rw [hsub]
  by_cases hk : k = k₀
  · subst hk; rw [ite_eq_left rfl, bipartiteTwistDelta_tileBoundaryProbeEdge_sq]
  · rw [ite_eq_right hk, bipartiteTwistDelta_tileBoundaryProbeEdge_of_ne w orient (Ne.symm hk),
      mul_zero]

end CycleBasis

end Combinatorics.Grid
