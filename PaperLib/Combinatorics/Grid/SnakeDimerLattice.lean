module

public import PaperLib.Combinatorics.Grid.SnakeDimerCoords
public import PaperLib.GroupTheory.Perm.MiddleOrder

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.FinCases

/-!
# Distributive Lattice Structure and Left Middle Order Embedding on Snake Graph Dimer Covers

This module develops the lattice and order-theoretic structure of the alternating bipartite
face-twist poset `Combinatorics.Grid.SnakeBipartiteDimerPoset w d orient` on mixed dimer covers
of a planar snake graph `Combinatorics.Grid.snakeGraph w`:

1. **Coordinate characterization and distributive lattice structure**:
   `Combinatorics.Grid.snakeBipartiteFaceTwistLE_iff_coord_le` characterizes the alternating
   bipartite face-twist reachability order via coordinatewise inequalities of
   `Combinatorics.Grid.snakeTwistCoord`. Explicit join `Combinatorics.Grid.supCover` and meet
   `Combinatorics.Grid.infCover` operations equip `Combinatorics.Grid.SnakeBipartiteDimerPoset`
   with a `DistribLattice` instance, an order embedding
   `Combinatorics.Grid.SnakeBipartiteDimerPoset.coordOrderEmb` into `Fin (w.length + 1) → ℤ`,
   and a unique minimum cover `Combinatorics.Grid.SnakeBipartiteDimerPoset.exists_min_of_nonempty`
   whenever nonempty.
2. **Flip-count bounds and left middle order embedding**:
   Relative to a minimum cover `D_min`, the nonnegative tile flip counts
   `Combinatorics.Grid.snakeFlipCount w d orient D_min D k` are bounded by the bottom-left corner
   vertex weights `d (snakeTileBL w k)` (`Combinatorics.Grid.snakeFlipCount_le_tileBL`).
   Reversing the flip-count vector embeds `Combinatorics.Grid.SnakeBipartiteDimerPoset w d orient`
   as an order-isomorphic finite subposet of `Equiv.Perm.LeftMiddle (w.length + 2)` via Lehmer codes
   whenever `d (snakeTileBL w k) ≤ k.val + 1`
   (`Combinatorics.Grid.SnakeBipartiteDimerPoset.orderIsoLeftMiddleSubtype_of_le_tileBL`),
   specializing for $1$-dimer covers (`d = fun _ ↦ 1`) to permutations whose Lehmer codes take
   values in `{0, 1}`
   (`Combinatorics.Grid.SnakeBipartiteDimerPoset.singleDimer_orderIsoLeftMiddleSubtype`).
3. **Non-vacuity witnesses**:
   Concrete witnesses on `w = []` ($1$ tile) and `w = [.right]` ($2$ tiles).

All results are proved under standard Lean axioms.

## Main declarations

- `Combinatorics.Grid.snakeBipartiteFaceTwistLE_iff_coord_le`.
- `Combinatorics.Grid.supCover`, `Combinatorics.Grid.supCover_def`,
  `Combinatorics.Grid.infCover`, `Combinatorics.Grid.infCover_def`,
  `Combinatorics.Grid.snakeTwistCoord_supCover`, `Combinatorics.Grid.snakeTwistCoord_infCover`.
- `Combinatorics.Grid.SnakeBipartiteDimerPoset.le_iff_coord_le`,
  `Combinatorics.Grid.SnakeBipartiteDimerPoset.instDistribLattice`,
  `Combinatorics.Grid.SnakeBipartiteDimerPoset.sup_cover`,
  `Combinatorics.Grid.SnakeBipartiteDimerPoset.inf_cover`,
  `Combinatorics.Grid.SnakeBipartiteDimerPoset.coordOrderEmb`,
  `Combinatorics.Grid.SnakeBipartiteDimerPoset.coordOrderEmb_apply`,
  `Combinatorics.Grid.SnakeBipartiteDimerPoset.exists_min_of_nonempty`.
- `Combinatorics.Grid.snakeFlipCount`, `Combinatorics.Grid.snakeFlipCount_def`,
  `Combinatorics.Grid.snakeFlipCount_self`,
  `Combinatorics.Grid.snakeFlipCount_singleDimer_le_one`,
  `Combinatorics.Grid.snakeFlipCount_le_tileBL`.
- `Combinatorics.Grid.SnakeBipartiteDimerPoset.leftMiddleOrderEmb`,
  `Combinatorics.Grid.SnakeBipartiteDimerPoset.leftMiddleOrderEmb_def`,
  `Combinatorics.Grid.SnakeBipartiteDimerPoset.leftMiddleOrderEmb_apply_lehmerCode`,
  `Combinatorics.Grid.SnakeBipartiteDimerPoset.orderIsoLeftMiddleSubtype`,
  `Combinatorics.Grid.SnakeBipartiteDimerPoset.orderIsoLeftMiddleSubtype_of_le_tileBL`,
  `Combinatorics.Grid.SnakeBipartiteDimerPoset.singleDimer_orderIsoLeftMiddleSubtype`.
- `Combinatorics.Grid.snakeDimerLattice_singleTile_witness`,
  `Combinatorics.Grid.snakeDimerLattice_twoTile_witness`.
-/

public section

namespace Combinatorics.Grid

section TileHelpers

private def tileBottom (w : List SnakeStep) (k : Fin (w.length + 1)) : (snakeGraph w).edgeSet :=
  ⟨snakeTileBottomEdge w k, snakeTileBottomEdge_mem_edgeSet w k⟩
private def tileTop (w : List SnakeStep) (k : Fin (w.length + 1)) : (snakeGraph w).edgeSet :=
  ⟨snakeTileTopEdge w k, snakeTileTopEdge_mem_edgeSet w k⟩
private def tileLeft (w : List SnakeStep) (k : Fin (w.length + 1)) : (snakeGraph w).edgeSet :=
  ⟨snakeTileLeftEdge w k, snakeTileLeftEdge_mem_edgeSet w k⟩
private def tileRight (w : List SnakeStep) (k : Fin (w.length + 1)) : (snakeGraph w).edgeSet :=
  ⟨snakeTileRightEdge w k, snakeTileRightEdge_mem_edgeSet w k⟩

private lemma mem_tileBottom_iff (w : List SnakeStep) (k : Fin (w.length + 1))
    (v : snakeVertices w) : v ∈ (tileBottom w k : Sym2 (snakeVertices w)) ↔
      v = snakeTileBL w k ∨ v = snakeTileBR w k := by
  change v ∈ snakeTileBottomEdge w k ↔ _; rw [snakeTileBottomEdge_def]; exact Sym2.mem_iff
private lemma mem_tileTop_iff (w : List SnakeStep) (k : Fin (w.length + 1))
    (v : snakeVertices w) : v ∈ (tileTop w k : Sym2 (snakeVertices w)) ↔
      v = snakeTileTL w k ∨ v = snakeTileTR w k := by
  change v ∈ snakeTileTopEdge w k ↔ _; rw [snakeTileTopEdge_def]; exact Sym2.mem_iff
private lemma mem_tileLeft_iff (w : List SnakeStep) (k : Fin (w.length + 1))
    (v : snakeVertices w) : v ∈ (tileLeft w k : Sym2 (snakeVertices w)) ↔
      v = snakeTileBL w k ∨ v = snakeTileTL w k := by
  change v ∈ snakeTileLeftEdge w k ↔ _; rw [snakeTileLeftEdge_def]; exact Sym2.mem_iff
private lemma mem_tileRight_iff (w : List SnakeStep) (k : Fin (w.length + 1))
    (v : snakeVertices w) : v ∈ (tileRight w k : Sym2 (snakeVertices w)) ↔
      v = snakeTileBR w k ∨ v = snakeTileTR w k := by
  change v ∈ snakeTileRightEdge w k ↔ _; rw [snakeTileRightEdge_def]; exact Sym2.mem_iff

private lemma eq_succ_of_origin_add_step (w : List SnakeStep) (j k : Fin (w.length + 1))
    (s : SnakeStep)
    (hxy : snakeTileOrigin w k = snakeTileOrigin w j + s.vec) :
    ∃ h : j.val < w.length, k = (⟨j.val, h⟩ : Fin w.length).succ ∧ w[j.val]'h = s := by
  have hsk := fst_add_snd_snakeTileOrigin w k; have hsj := fst_add_snd_snakeTileOrigin w j
  have hk_lt := k.isLt
  have hvec_sum : s.vec.1 + s.vec.2 = 1 := by
    cases s <;> simp [SnakeStep.vec_right, SnakeStep.vec_up]
  have h1 := congrArg Prod.fst hxy; have h2 := congrArg Prod.snd hxy
  have hj_lt : j.val < w.length := by simp at h1 h2; omega
  let j' : Fin w.length := ⟨j.val, hj_lt⟩
  have hk_eq : k = j'.succ := Fin.ext (by simp [j'] at h1 h2 ⊢; omega)
  have hsucc := snakeTileOrigin_succ w j'
  rw [← hk_eq, show j'.castSucc = j from Fin.ext rfl, hxy] at hsucc
  refine ⟨hj_lt, hk_eq, ?_⟩
  cases hw : w[j.val]'hj_lt <;> cases s <;>
    simp [j', hw, SnakeStep.vec_right, SnakeStep.vec_up, Prod.mk.injEq] at hsucc ⊢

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
  have hsk := fst_add_snd_snakeTileOrigin w k; have hsj := fst_add_snd_snakeTileOrigin w j
  rcases hj with rfl | rfl | rfl | rfl
  · have hb := vertex_mem_tile_bounds hk ((mem_tileBottom_iff w j _).mpr (Or.inl rfl))
    simp only [snakeTileBL_val] at hb; omega
  · have hb1 := vertex_mem_tile_bounds hk ((mem_tileTop_iff w j _).mpr (Or.inl rfl))
    have hb2 := vertex_mem_tile_bounds hk ((mem_tileTop_iff w j _).mpr (Or.inr rfl))
    simp only [snakeTileTL_val, snakeTileTR_val] at hb1 hb2
    obtain ⟨hjlt', hk_eq, hup⟩ := eq_succ_of_origin_add_step w j k .up
      (Prod.ext (by simp [SnakeStep.vec_up]; omega) (by simp [SnakeStep.vec_up]; omega))
    let i : Fin w.length := ⟨j.val, hjlt'⟩
    have hj_eq : j = i.castSucc := Fin.ext rfl
    refine ⟨i, hj_eq, hk_eq, ?_⟩
    rw [← hj_eq, ite_eq_right (by simp [i, hup])]
  · have hb := vertex_mem_tile_bounds hk ((mem_tileLeft_iff w j _).mpr (Or.inl rfl))
    simp only [snakeTileBL_val] at hb; omega
  · have hb1 := vertex_mem_tile_bounds hk ((mem_tileRight_iff w j _).mpr (Or.inl rfl))
    have hb2 := vertex_mem_tile_bounds hk ((mem_tileRight_iff w j _).mpr (Or.inr rfl))
    simp only [snakeTileBR_val, snakeTileTR_val] at hb1 hb2
    obtain ⟨hjlt', hk_eq, hright⟩ := eq_succ_of_origin_add_step w j k .right
      (Prod.ext (by simp [SnakeStep.vec_right]; omega) (by simp [SnakeStep.vec_right]; omega))
    let i : Fin w.length := ⟨j.val, hjlt'⟩
    have hj_eq : j = i.castSucc := Fin.ext rfl
    refine ⟨i, hj_eq, hk_eq, ?_⟩
    rw [← hj_eq, ite_eq_left hright]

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

private lemma bipartiteTwistDelta_eq_zero_of_not_mem (w : List SnakeStep) (orient : Bool)
    (k : Fin (w.length + 1)) (e : (snakeGraph w).edgeSet) (h : ¬ memTileEdges w k e) :
    bipartiteTwistDelta w orient k e = 0 :=
  bipartiteTwistDelta_of_ne w orient k e
    (fun h1 ↦ h (Or.inl (Subtype.ext h1))) (fun h1 ↦ h (Or.inr (Or.inl (Subtype.ext h1))))
    (fun h1 ↦ h (Or.inr (Or.inr (Or.inl (Subtype.ext h1)))))
    (fun h1 ↦ h (Or.inr (Or.inr (Or.inr (Subtype.ext h1)))))

private lemma bipartiteTwistDelta_pm_one_of_mem (w : List SnakeStep) (orient : Bool)
    (k : Fin (w.length + 1)) (e : (snakeGraph w).edgeSet) (h : memTileEdges w k e) :
    bipartiteTwistDelta w orient k e = 1 ∨ bipartiteTwistDelta w orient k e = -1 := by
  rcases h with rfl | rfl | rfl | rfl
  · rw [show tileBottom w k = ⟨_, snakeTileBottomEdge_mem_edgeSet w k⟩ from rfl,
      bipartiteTwistDelta_bottom]; by_cases hb : (orient ^^ decide (Odd k.val)) = true <;> simp [hb]
  · rw [show tileTop w k = ⟨_, snakeTileTopEdge_mem_edgeSet w k⟩ from rfl,
      bipartiteTwistDelta_top]; by_cases hb : (orient ^^ decide (Odd k.val)) = true <;> simp [hb]
  · rw [show tileLeft w k = ⟨_, snakeTileLeftEdge_mem_edgeSet w k⟩ from rfl,
      bipartiteTwistDelta_left]; by_cases hb : (orient ^^ decide (Odd k.val)) = true <;> simp [hb]
  · rw [show tileRight w k = ⟨_, snakeTileRightEdge_mem_edgeSet w k⟩ from rfl,
      bipartiteTwistDelta_right]; by_cases hb : (orient ^^ decide (Odd k.val)) = true <;> simp [hb]

end TileHelpers

section OrderAndLattice

private lemma bipartiteTwistDelta_shared_opp (w : List SnakeStep) (orient : Bool)
    (i : Fin w.length) :
    let e := if w[i.val] = .right then tileRight w i.castSucc else tileTop w i.castSucc
    bipartiteTwistDelta w orient i.succ e = - bipartiteTwistDelta w orient i.castSucc e ∧
    (bipartiteTwistDelta w orient i.castSucc e = 1 ∨
      bipartiteTwistDelta w orient i.castSucc e = -1) := by
  intro e
  have hpar : decide (Odd i.succ.val) = !decide (Odd i.castSucc.val) := by
    simp only [Fin.val_succ, Fin.val_castSucc, Nat.odd_add_one, decide_not]
  cases hi : w[i.val] with
  | right =>
    have he1 : e = ⟨snakeTileRightEdge w i.castSucc, snakeTileRightEdge_mem_edgeSet w _⟩ := by
      simp [e, hi, tileRight]
    have he2 : e = ⟨snakeTileLeftEdge w i.succ, snakeTileLeftEdge_mem_edgeSet w _⟩ :=
      he1.trans (Subtype.ext (sharedEdge_right w i hi))
    rw [he2, bipartiteTwistDelta_left, ← he2, he1, bipartiteTwistDelta_right, hpar]
    cases orient <;> cases decide (Odd i.castSucc.val) <;> simp
  | up =>
    have he1 : e = ⟨snakeTileTopEdge w i.castSucc, snakeTileTopEdge_mem_edgeSet w _⟩ := by
      simp [e, hi, tileTop]
    have he2 : e = ⟨snakeTileBottomEdge w i.succ, snakeTileBottomEdge_mem_edgeSet w _⟩ :=
      he1.trans (Subtype.ext (sharedEdge_up w i hi))
    rw [he2, bipartiteTwistDelta_bottom, ← he2, he1, bipartiteTwistDelta_top, hpar]
    cases orient <;> cases decide (Odd i.castSucc.val) <;> simp

private lemma edge_bipartiteTwistDelta_structure (w : List SnakeStep) (orient : Bool)
    (e : (snakeGraph w).edgeSet) :
    (∃ k : Fin (w.length + 1),
      (∀ j ≠ k, bipartiteTwistDelta w orient j e = 0) ∧
      (bipartiteTwistDelta w orient k e = 1 ∨ bipartiteTwistDelta w orient k e = -1)) ∨
    (∃ i : Fin w.length,
      (∀ j, j ≠ i.castSucc → j ≠ i.succ → bipartiteTwistDelta w orient j e = 0) ∧
      bipartiteTwistDelta w orient i.succ e = - bipartiteTwistDelta w orient i.castSucc e ∧
      (bipartiteTwistDelta w orient i.castSucc e = 1 ∨
        bipartiteTwistDelta w orient i.castSucc e = -1)) := by
  obtain ⟨k, hk⟩ := edge_mem_tile_of_edgeSet w e
  by_cases hex : ∃ j : Fin (w.length + 1), j ≠ k ∧ memTileEdges w j e
  · obtain ⟨j, hjk, hj⟩ := hex
    have hinter : ∃ i : Fin w.length,
        e = if w[i.val] = .right then tileRight w i.castSucc else tileTop w i.castSucc := by
      rcases lt_or_gt_of_ne hjk with hlt | hgt
      · obtain ⟨i, _, _, he⟩ := memTileEdges_inter_of_lt w hlt hj hk; exact ⟨i, he⟩
      · obtain ⟨i, _, _, he⟩ := memTileEdges_inter_of_lt w hgt hk hj; exact ⟨i, he⟩
    obtain ⟨i, rfl⟩ := hinter
    refine Or.inr ⟨i, fun m hm1 hm2 ↦ bipartiteTwistDelta_eq_zero_of_not_mem w orient m _
      fun hm ↦ ?_, bipartiteTwistDelta_shared_opp w orient i⟩
    have hi1 : memTileEdges w i.castSucc
        (if w[i.val] = .right then tileRight w i.castSucc else tileTop w i.castSucc) := by
      split_ifs <;> [exact Or.inr (Or.inr (Or.inr rfl)); exact Or.inr (Or.inl rfl)]
    have hi2 : memTileEdges w i.succ
        (if w[i.val] = .right then tileRight w i.castSucc else tileTop w i.castSucc) := by
      split_ifs with h
      · refine Or.inr (Or.inr (Or.inl (Subtype.ext ?_)))
        exact sharedEdge_right w i h
      · have hup : w[i.val] = .up := by cases hw : w[i.val] <;> simp_all
        refine Or.inl (Subtype.ext ?_)
        exact sharedEdge_up w i hup
    have hlt_or : m < i.castSucc ∨ i.succ < m := by
      rcases lt_trichotomy m i.castSucc with h | h | h
      · exact Or.inl h
      · exact absurd h hm1
      · rcases lt_trichotomy m i.succ with h' | h' | h'
        · have h1 : i.castSucc.val < m.val := h
          have h2 : m.val < i.succ.val := h'
          simp only [Fin.val_castSucc, Fin.val_succ] at h1 h2
          omega
        · exact absurd h' hm2
        · exact Or.inr h'
    have hic : i.castSucc < i.succ := Fin.castSucc_lt_succ
    rcases hlt_or with hlt | hgt
    · obtain ⟨a, ha1, ha2, _⟩ := memTileEdges_inter_of_lt w hlt hm hi1
      obtain ⟨b, hb1, hb2, _⟩ :=
        memTileEdges_inter_of_lt w (lt_trans hlt hic) hm hi2
      have ha_val := congrArg Fin.val ha1; have ha_val2 := congrArg Fin.val ha2
      have hb_val := congrArg Fin.val hb1; have hb_val2 := congrArg Fin.val hb2
      simp at ha_val ha_val2 hb_val hb_val2; omega
    · obtain ⟨a, ha1, ha2, _⟩ := memTileEdges_inter_of_lt w hgt hi2 hm
      obtain ⟨b, hb1, hb2, _⟩ :=
        memTileEdges_inter_of_lt w (lt_trans hic hgt) hi1 hm
      have ha_val := congrArg Fin.val ha1; have ha_val2 := congrArg Fin.val ha2
      have hb_val := congrArg Fin.val hb1; have hb_val2 := congrArg Fin.val hb2
      simp at ha_val ha_val2 hb_val hb_val2; omega
  · exact Or.inl ⟨k, fun j hj ↦ bipartiteTwistDelta_eq_zero_of_not_mem w orient j e
      fun h ↦ hex ⟨j, hj, h⟩, bipartiteTwistDelta_pm_one_of_mem w orient k e hk⟩

private lemma exists_step_at_of_delta_neg (w : List SnakeStep) (d : snakeVertices w → ℕ)
    (orient : Bool) (D₁ : (snakeGraph w).MixedDimerCover d) (k : Fin (w.length + 1))
    (hpos : ∀ e : (snakeGraph w).edgeSet, bipartiteTwistDelta w orient k e = -1 → 1 ≤ D₁.mult e) :
    ∃ D₂ : (snakeGraph w).MixedDimerCover d, snakeBipartiteFaceTwistAt w d orient k D₁ D₂ := by
  cases hdir : xor orient (decide (Odd k.val))
  · have hB : 1 ≤ D₁.mult ⟨snakeTileBottomEdge w k, snakeTileBottomEdge_mem_edgeSet w k⟩ :=
      hpos _ (by simp [bipartiteTwistDelta_bottom, hdir])
    have hT : 1 ≤ D₁.mult ⟨snakeTileTopEdge w k, snakeTileTopEdge_mem_edgeSet w k⟩ :=
      hpos _ (by simp [bipartiteTwistDelta_top, hdir])
    exact ⟨snakeReverseFaceTwist w d k D₁ hB hT,
      by simp [snakeBipartiteFaceTwistAt_def, hdir, hB, hT]⟩
  · have hL : 1 ≤ D₁.mult ⟨snakeTileLeftEdge w k, snakeTileLeftEdge_mem_edgeSet w k⟩ :=
      hpos _ (by simp [bipartiteTwistDelta_left, hdir])
    have hR : 1 ≤ D₁.mult ⟨snakeTileRightEdge w k, snakeTileRightEdge_mem_edgeSet w k⟩ :=
      hpos _ (by simp [bipartiteTwistDelta_right, hdir])
    exact ⟨snakeFaceTwist w d k D₁ hL hR,
      by simp [snakeBipartiteFaceTwistAt_def, hdir, hL, hR]⟩

private lemma exists_step_of_coord_le (w : List SnakeStep) (d : snakeVertices w → ℕ)
    (orient : Bool) {D₁ D₂ : (snakeGraph w).MixedDimerCover d}
    (hle : ∀ k : Fin (w.length + 1), 0 ≤ snakeTwistCoord w d orient D₁ D₂ k)
    (hne : D₁ ≠ D₂) :
    ∃ (k₀ : Fin (w.length + 1)) (D₁' : (snakeGraph w).MixedDimerCover d),
      snakeBipartiteFaceTwistAt w d orient k₀ D₁ D₁' ∧
      ∀ k : Fin (w.length + 1), 0 ≤ snakeTwistCoord w d orient D₁' D₂ k := by
  let c := snakeTwistCoord w d orient D₁ D₂
  have hex_pos : ∃ k : Fin (w.length + 1), 0 < c k := by
    by_contra hall
    push Not at hall
    exact hne (snakeTwistCoord_injective w d orient D₁ fun k ↦ by
      have hk : snakeTwistCoord w d orient D₁ D₂ k ≤ 0 := hall k
      rw [snakeTwistCoord_self]
      exact le_antisymm (hle k) hk)
  by_cases hunblocked : ∃ k : Fin (w.length + 1), 0 < c k ∧
      ∀ e : (snakeGraph w).edgeSet, bipartiteTwistDelta w orient k e = -1 → 1 ≤ D₁.mult e
  · obtain ⟨k₀, hk₀_pos, hmult⟩ := hunblocked
    obtain ⟨D₁', hstep⟩ := exists_step_at_of_delta_neg w d orient D₁ k₀ hmult
    refine ⟨k₀, D₁', hstep, fun k ↦ ?_⟩
    have hadd := snakeTwistCoord_add w d orient D₁ D₁' D₂ k
    rw [snakeTwistCoord_of_step w d orient D₁ hstep k, snakeTwistCoord_self, zero_add] at hadd
    have hk₀_pos' : 0 < snakeTwistCoord w d orient D₁ D₂ k₀ := hk₀_pos
    by_cases hk : k = k₀
    · subst hk; simp at hadd; omega
    · simp [hk] at hadd; have := hle k; omega
  · exfalso
    let Blocked : Fin (w.length + 1) → Fin (w.length + 1) → Prop := fun k k' ↦
      ∃ e : (snakeGraph w).edgeSet, D₁.mult e = 0 ∧
        bipartiteTwistDelta w orient k e = -1 ∧ bipartiteTwistDelta w orient k' e = 1 ∧
        (k.val + 1 = k'.val ∨ k'.val + 1 = k.val)
    have hasym : ∀ {a b : Fin (w.length + 1)}, Blocked a b → Blocked b a → False := by
      intro a b ⟨e₁, _, ha1, hb1, hab⟩ ⟨e₂, _, hb2, ha2, _⟩
      have hmem : ∀ {x y : Fin (w.length + 1)} {e : (snakeGraph w).edgeSet},
          bipartiteTwistDelta w orient x e ≠ 0 → bipartiteTwistDelta w orient y e ≠ 0 →
          x < y → ∃ i : Fin w.length, x = i.castSucc ∧ y = i.succ ∧
            e = if w[i.val] = .right then tileRight w i.castSucc else tileTop w i.castSucc := by
        intro x y e hx hy hxy
        have hmx : memTileEdges w x e := by
          by_contra hn; exact hx (bipartiteTwistDelta_eq_zero_of_not_mem w orient x e hn)
        have hmy : memTileEdges w y e := by
          by_contra hn; exact hy (bipartiteTwistDelta_eq_zero_of_not_mem w orient y e hn)
        exact memTileEdges_inter_of_lt w hxy hmx hmy
      have hab_ne : a ≠ b := fun h ↦ by subst h; omega
      rcases lt_or_gt_of_ne hab_ne with hlt | hgt
      · obtain ⟨i, rfl, rfl, heq1⟩ := hmem (e := e₁) (by omega) (by omega) hlt
        obtain ⟨j, hj1, _, heq2⟩ := hmem (e := e₂) (by omega) (by omega) hlt
        have hij : i = j := Fin.ext (by
          have hv := congrArg Fin.val hj1
          simp only [Fin.val_castSucc] at hv
          exact hv)
        subst hij; rw [← heq2] at heq1; rw [heq1] at ha1; omega
      · obtain ⟨i, rfl, rfl, heq1⟩ := hmem (e := e₂) (by omega) (by omega) hgt
        obtain ⟨j, hj1, _, heq2⟩ := hmem (e := e₁) (by omega) (by omega) hgt
        have hij : i = j := Fin.ext (by
          have hv := congrArg Fin.val hj1
          simp only [Fin.val_castSucc] at hv
          exact hv)
        subst hij; rw [← heq2] at heq1; rw [heq1] at hb2; omega
    have hnext : ∀ k : Fin (w.length + 1), 0 < c k →
        ∃ k' : Fin (w.length + 1), 0 < c k' ∧ Blocked k k' := by
      intro k hk_pos
      have hex_e : ∃ e : (snakeGraph w).edgeSet,
          bipartiteTwistDelta w orient k e = -1 ∧ D₁.mult e = 0 := by
        by_contra hn
        push Not at hn
        exact hunblocked ⟨k, hk_pos, fun e he ↦ Nat.pos_of_ne_zero (hn e he)⟩
      obtain ⟨e, hke, hD1e⟩ := hex_e
      have hD2e := mult_eq_add_sum_snakeTwistCoord w d orient D₁ D₂ e
      rw [hD1e, Nat.cast_zero, zero_add] at hD2e
      rcases edge_bipartiteTwistDelta_structure w orient e with
        ⟨k₀, hzero, _⟩ | ⟨i, hzero, hopp, hpm⟩
      · have hkk₀ : k = k₀ := by
          by_contra hne'
          have := hzero k hne'
          omega
        subst hkk₀
        have hsum : (∑ j : Fin (w.length + 1), c j * bipartiteTwistDelta w orient j e) =
            c k * bipartiteTwistDelta w orient k e := by
          rw [Finset.sum_eq_single k]
          · intro j _ hj; rw [hzero j hj, mul_zero]
          · intro hm; exact (hm (Finset.mem_univ k)).elim
        rw [hsum, hke] at hD2e
        omega
      · have hic : i.castSucc < i.succ := Fin.castSucc_lt_succ
        have hsum : (∑ j : Fin (w.length + 1), c j * bipartiteTwistDelta w orient j e) =
            c i.castSucc * bipartiteTwistDelta w orient i.castSucc e +
              c i.succ * bipartiteTwistDelta w orient i.succ e := by
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i.castSucc),
              Finset.sum_eq_single i.succ]
          · intro j hj hne'
            rw [hzero j (Finset.ne_of_mem_erase hj) hne', mul_zero]
          · intro hm
            exact (hm (Finset.mem_erase.mpr ⟨hic.ne', Finset.mem_univ _⟩)).elim
        rw [hsum, hopp] at hD2e
        have hki : k = i.castSucc ∨ k = i.succ := by
          by_contra hn
          push Not at hn
          have := hzero k hn.1 hn.2
          omega
        rcases hpm with h1 | h1 <;>
          simp only [h1, mul_one, mul_neg, neg_neg] at hD2e hopp
        · rcases hki with rfl | rfl
          · refine ⟨i.succ, by omega, e, hD1e, hke, by omega, Or.inl (by simp)⟩
          · refine ⟨i.castSucc, by omega, e, hD1e, hke, by omega, Or.inr (by simp)⟩
        · rcases hki with rfl | rfl
          · refine ⟨i.succ, by omega, e, hD1e, hke, by omega, Or.inl (by simp)⟩
          · refine ⟨i.castSucc, by omega, e, hD1e, hke, by omega, Or.inr (by simp)⟩
    obtain ⟨k₀, hk₀⟩ := hex_pos
    let pair : ℕ → Σ' k : Fin (w.length + 1), 0 < c k :=
      Nat.rec ⟨k₀, hk₀⟩ fun _ p ↦
        ⟨Classical.choose (hnext p.1 p.2), (Classical.choose_spec (hnext p.1 p.2)).1⟩
    let f : ℕ → Fin (w.length + 1) := fun n ↦ (pair n).1
    have hf_step : ∀ n : ℕ, Blocked (f n) (f (n + 1)) := fun n ↦
      (Classical.choose_spec (hnext (pair n).1 (pair n).2)).2
    obtain ⟨_, _, _, _, h01⟩ := hf_step 0
    rcases h01 with hinc | hdec
    · have hall : ∀ n : ℕ, (f n).val + 1 = (f (n + 1)).val := fun n ↦ by
        induction n with
        | zero => exact hinc
        | succ m ih =>
          obtain ⟨_, _, _, _, h1 | h2⟩ := hf_step (m + 1)
          · exact h1
          · exact absurd ((Fin.ext (by omega) : f (m + 1 + 1) = f m) ▸ hf_step (m + 1))
              (hasym (hf_step m))
      have hval : ∀ n : ℕ, (f n).val = (f 0).val + n := fun n ↦ by
        induction n with | zero => simp | succ m ih => have := hall m; omega
      have hlt := (f (w.length + 1)).isLt; rw [hval (w.length + 1)] at hlt; omega
    · have hall : ∀ n : ℕ, (f (n + 1)).val + 1 = (f n).val := fun n ↦ by
        induction n with
        | zero => exact hdec
        | succ m ih =>
          obtain ⟨_, _, _, _, h1 | h2⟩ := hf_step (m + 1)
          · exact absurd ((Fin.ext (by omega) : f (m + 1 + 1) = f m) ▸ hf_step (m + 1))
              (hasym (hf_step m))
          · exact h2
      have hval : ∀ n : ℕ, (f 0).val = (f n).val + n := fun n ↦ by
        induction n with | zero => simp | succ m ih => have := hall m; omega
      have hlt := (f 0).isLt; rw [hval (w.length + 1)] at hlt; omega

/-- Coordinate characterization of `snakeBipartiteFaceTwistLE`: `D₁ ≤ D₂` if and only if every
twist coordinate of `D₁` relative to `D₀` is `≤` that of `D₂`. -/
theorem snakeBipartiteFaceTwistLE_iff_coord_le (w : List SnakeStep)
    (d : snakeVertices w → ℕ) (orient : Bool)
    (D₀ D₁ D₂ : (snakeGraph w).MixedDimerCover d) :
    snakeBipartiteFaceTwistLE w d orient D₁ D₂ ↔
      ∀ k : Fin (w.length + 1),
        snakeTwistCoord w d orient D₀ D₁ k ≤ snakeTwistCoord w d orient D₀ D₂ k := by
  constructor
  · intro h
    rw [snakeBipartiteFaceTwistLE_def] at h
    induction h with
    | refl => intro k; exact le_rfl
    | @tail b c _ hbc ih =>
      obtain ⟨k₀, hk₀⟩ := (snakeBipartiteFaceTwistStep_iff w d orient b c).mp hbc
      intro k
      rw [snakeTwistCoord_of_step w d orient D₀ hk₀ k]
      have hk := ih k
      split_ifs <;> omega
  · intro hle
    have hnn : ∀ k : Fin (w.length + 1), 0 ≤ snakeTwistCoord w d orient D₁ D₂ k := fun k ↦ by
      have hadd := snakeTwistCoord_add w d orient D₀ D₁ D₂ k
      have hk := hle k
      omega
    suffices hmain : ∀ N : ℕ, ∀ D : (snakeGraph w).MixedDimerCover d,
        (∀ k : Fin (w.length + 1), 0 ≤ snakeTwistCoord w d orient D D₂ k) →
        (∑ k : Fin (w.length + 1), (snakeTwistCoord w d orient D D₂ k).toNat) = N →
        snakeBipartiteFaceTwistLE w d orient D D₂ from
      hmain _ D₁ hnn rfl
    intro N
    induction N using Nat.strong_induction_on with
    | ind N ih =>
      intro D hD hsum
      by_cases heq : D = D₂
      · subst heq; exact snakeBipartiteFaceTwistLE_refl w d orient D
      · obtain ⟨k₀, D', hstep, hD'⟩ := exists_step_of_coord_le w d orient hD heq
        have hlt : (∑ k : Fin (w.length + 1), (snakeTwistCoord w d orient D' D₂ k).toNat) < N := by
          rw [← hsum]
          refine Finset.sum_lt_sum (fun k _ ↦ ?_) ⟨k₀, Finset.mem_univ k₀, ?_⟩
          · have hadd := snakeTwistCoord_add w d orient D D' D₂ k
            rw [snakeTwistCoord_of_step w d orient D hstep k, snakeTwistCoord_self,
              zero_add] at hadd
            by_cases hk : k = k₀
            · subst hk; simp at hadd; omega
            · simp [hk] at hadd; have hk1 := hD k; have hk2 := hD' k; omega
          · have hadd := snakeTwistCoord_add w d orient D D' D₂ k₀
            rw [snakeTwistCoord_of_step w d orient D hstep k₀, snakeTwistCoord_self,
              zero_add, ite_eq_left rfl] at hadd
            have hk1 := hD k₀; have hk2 := hD' k₀
            omega
        rw [snakeBipartiteFaceTwistLE_def]
        refine Relation.ReflTransGen.head
          ((snakeBipartiteFaceTwistStep_iff w d orient D D').mpr ⟨k₀, hstep⟩) ?_
        have hrec := ih _ hlt D' hD' rfl
        rwa [snakeBipartiteFaceTwistLE_def] at hrec

private noncomputable def coverOfTwistCoord (w : List SnakeStep) (d : snakeVertices w → ℕ)
    (orient : Bool) (D₀ : (snakeGraph w).MixedDimerCover d)
    (h : Fin (w.length + 1) → ℤ)
    (hnonneg : ∀ e : (snakeGraph w).edgeSet,
      0 ≤ (D₀.mult e : ℤ) + ∑ k : Fin (w.length + 1), h k * bipartiteTwistDelta w orient k e) :
    (snakeGraph w).MixedDimerCover d where
  mult e := ((D₀.mult e : ℤ) +
    ∑ k : Fin (w.length + 1), h k * bipartiteTwistDelta w orient k e).toNat
  sum_incidence v := by
    zify
    have hcast : ∀ e : (snakeGraph w).incidenceSet v,
        (((D₀.mult ⟨e.1, (snakeGraph w).incidenceSet_subset v e.2⟩ : ℤ) +
          ∑ k : Fin (w.length + 1), h k * bipartiteTwistDelta w orient k
            ⟨e.1, (snakeGraph w).incidenceSet_subset v e.2⟩).toNat : ℤ) =
        (D₀.mult ⟨e.1, (snakeGraph w).incidenceSet_subset v e.2⟩ : ℤ) +
          ∑ k : Fin (w.length + 1), h k * bipartiteTwistDelta w orient k
            ⟨e.1, (snakeGraph w).incidenceSet_subset v e.2⟩ := fun e ↦
      Int.toNat_of_nonneg (hnonneg ⟨e.1, (snakeGraph w).incidenceSet_subset v e.2⟩)
    simp_rw [hcast, Finset.sum_add_distrib]
    have hD₀ : (∑ e : (snakeGraph w).incidenceSet v,
        (D₀.mult ⟨e.1, (snakeGraph w).incidenceSet_subset v e.2⟩ : ℤ)) = (d v : ℤ) := by
      exact_mod_cast D₀.sum_incidence_eq v
    have hΔ : (∑ e : (snakeGraph w).incidenceSet v, ∑ k : Fin (w.length + 1),
        h k * bipartiteTwistDelta w orient k
          ⟨e.1, (snakeGraph w).incidenceSet_subset v e.2⟩) = 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [← Finset.mul_sum, sum_bipartiteTwistDelta_incidence, mul_zero]
    rw [hD₀, hΔ, add_zero]

private lemma snakeTwistCoord_coverOfTwistCoord (w : List SnakeStep) (d : snakeVertices w → ℕ)
    (orient : Bool) (D₀ : (snakeGraph w).MixedDimerCover d)
    (h : Fin (w.length + 1) → ℤ)
    (hnonneg : ∀ e : (snakeGraph w).edgeSet,
      0 ≤ (D₀.mult e : ℤ) + ∑ k : Fin (w.length + 1), h k * bipartiteTwistDelta w orient k e)
    (k : Fin (w.length + 1)) :
    snakeTwistCoord w d orient D₀ (coverOfTwistCoord w d orient D₀ h hnonneg) k = h k := by
  rw [snakeTwistCoord_def]
  change bipartiteTwistDelta w orient k (tileBoundaryProbeEdge w k) *
    ((((D₀.mult (tileBoundaryProbeEdge w k) : ℤ) +
      ∑ j : Fin (w.length + 1),
        h j * bipartiteTwistDelta w orient j (tileBoundaryProbeEdge w k)).toNat : ℤ) -
      (D₀.mult (tileBoundaryProbeEdge w k) : ℤ)) = h k
  rw [Int.toNat_of_nonneg (hnonneg (tileBoundaryProbeEdge w k))]
  have hsum : (∑ j : Fin (w.length + 1),
      h j * bipartiteTwistDelta w orient j (tileBoundaryProbeEdge w k)) =
      h k * bipartiteTwistDelta w orient k (tileBoundaryProbeEdge w k) := by
    rw [Finset.sum_eq_single k]
    · intro j _ hj; rw [bipartiteTwistDelta_tileBoundaryProbeEdge_of_ne w orient hj, mul_zero]
    · intro hm; exact (hm (Finset.mem_univ k)).elim
  rw [hsum]
  have hcalc : bipartiteTwistDelta w orient k (tileBoundaryProbeEdge w k) *
      ((D₀.mult (tileBoundaryProbeEdge w k) : ℤ) +
        h k * bipartiteTwistDelta w orient k (tileBoundaryProbeEdge w k) -
        (D₀.mult (tileBoundaryProbeEdge w k) : ℤ)) =
      h k * (bipartiteTwistDelta w orient k (tileBoundaryProbeEdge w k) *
        bipartiteTwistDelta w orient k (tileBoundaryProbeEdge w k)) := by ring
  rw [hcalc, bipartiteTwistDelta_tileBoundaryProbeEdge_sq, mul_one]

private lemma coord_max_min_nonneg (w : List SnakeStep) (d : snakeVertices w → ℕ)
    (orient : Bool) (D₁ D₂ : (snakeGraph w).MixedDimerCover d)
    (e : (snakeGraph w).edgeSet) :
    (0 ≤ (D₁.mult e : ℤ) + ∑ k : Fin (w.length + 1),
      max 0 (snakeTwistCoord w d orient D₁ D₂ k) * bipartiteTwistDelta w orient k e) ∧
    (0 ≤ (D₁.mult e : ℤ) + ∑ k : Fin (w.length + 1),
      min 0 (snakeTwistCoord w d orient D₁ D₂ k) * bipartiteTwistDelta w orient k e) := by
  let h := snakeTwistCoord w d orient D₁ D₂
  have hm2 : 0 ≤
    (D₁.mult e : ℤ) + ∑ k : Fin (w.length + 1), h k * bipartiteTwistDelta w orient k e := by
    rw [← mult_eq_add_sum_snakeTwistCoord w d orient D₁ D₂ e]
    exact Nat.cast_nonneg _
  have hm1 : (0 : ℤ) ≤ (D₁.mult e : ℤ) := Nat.cast_nonneg _
  rcases edge_bipartiteTwistDelta_structure w orient e with
    ⟨k₀, hzero, hpm⟩ | ⟨i, hzero, hopp, hpm⟩
  · have hsum_fn : ∀ f : Fin (w.length + 1) → ℤ,
        (∑ k : Fin (w.length + 1), f k * bipartiteTwistDelta w orient k e) =
        f k₀ * bipartiteTwistDelta w orient k₀ e := fun f ↦ by
      rw [Finset.sum_eq_single k₀]
      · intro j _ hj; rw [hzero j hj, mul_zero]
      · intro hm; exact (hm (Finset.mem_univ k₀)).elim
    rw [hsum_fn h] at hm2
    rw [hsum_fn (fun k ↦ max 0 (h k)), hsum_fn (fun k ↦ min 0 (h k))]
    rcases hpm with h1 | h1 <;> rw [h1] at hm2 ⊢ <;> omega
  · have hic : i.castSucc < i.succ := Fin.castSucc_lt_succ
    have hsum_fn : ∀ f : Fin (w.length + 1) → ℤ,
        (∑ k : Fin (w.length + 1), f k * bipartiteTwistDelta w orient k e) =
        (f i.castSucc - f i.succ) * bipartiteTwistDelta w orient i.castSucc e := fun f ↦ by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i.castSucc),
          Finset.sum_eq_single i.succ]
      · rw [hopp]; ring
      · intro j hj hne'
        rw [hzero j (Finset.ne_of_mem_erase hj) hne', mul_zero]
      · intro hm
        exact (hm (Finset.mem_erase.mpr ⟨hic.ne', Finset.mem_univ _⟩)).elim
    rw [hsum_fn h] at hm2
    rw [hsum_fn (fun k ↦ max 0 (h k)), hsum_fn (fun k ↦ min 0 (h k))]
    rcases hpm with h1 | h1 <;> rw [h1] at hm2 ⊢ <;> omega

/-- Coordinatewise join (supremum) of two mixed dimer covers `D₁, D₂` of `snakeGraph w` in the
alternating bipartite face-twist order. -/
noncomputable def supCover (w : List SnakeStep) (d : snakeVertices w → ℕ) (orient : Bool)
    (D₁ D₂ : (snakeGraph w).MixedDimerCover d) : (snakeGraph w).MixedDimerCover d :=
  coverOfTwistCoord w d orient D₁ (fun k ↦ max 0 (snakeTwistCoord w d orient D₁ D₂ k))
    (fun e ↦ (coord_max_min_nonneg w d orient D₁ D₂ e).1)

/-- Definitional unfolding of `Combinatorics.Grid.supCover` edge multiplicities. -/
theorem supCover_def (w : List SnakeStep) (d : snakeVertices w → ℕ) (orient : Bool)
    (D₁ D₂ : (snakeGraph w).MixedDimerCover d) (e : (snakeGraph w).edgeSet) :
    ((supCover w d orient D₁ D₂).mult e : ℤ) = (D₁.mult e : ℤ) +
      ∑ k : Fin (w.length + 1),
        max 0 (snakeTwistCoord w d orient D₁ D₂ k) * bipartiteTwistDelta w orient k e :=
  Int.toNat_of_nonneg (coord_max_min_nonneg w d orient D₁ D₂ e).1

/-- Coordinatewise meet (infimum) of two mixed dimer covers `D₁, D₂` of `snakeGraph w` in the
alternating bipartite face-twist order. -/
noncomputable def infCover (w : List SnakeStep) (d : snakeVertices w → ℕ) (orient : Bool)
    (D₁ D₂ : (snakeGraph w).MixedDimerCover d) : (snakeGraph w).MixedDimerCover d :=
  coverOfTwistCoord w d orient D₁ (fun k ↦ min 0 (snakeTwistCoord w d orient D₁ D₂ k))
    (fun e ↦ (coord_max_min_nonneg w d orient D₁ D₂ e).2)

/-- Definitional unfolding of `Combinatorics.Grid.infCover` edge multiplicities. -/
theorem infCover_def (w : List SnakeStep) (d : snakeVertices w → ℕ) (orient : Bool)
    (D₁ D₂ : (snakeGraph w).MixedDimerCover d) (e : (snakeGraph w).edgeSet) :
    ((infCover w d orient D₁ D₂).mult e : ℤ) = (D₁.mult e : ℤ) +
      ∑ k : Fin (w.length + 1),
        min 0 (snakeTwistCoord w d orient D₁ D₂ k) * bipartiteTwistDelta w orient k e :=
  Int.toNat_of_nonneg (coord_max_min_nonneg w d orient D₁ D₂ e).2

/-- Twist coordinates of `supCover` are the pointwise maxima of the twist coordinates. -/
@[simp]
theorem snakeTwistCoord_supCover (w : List SnakeStep) (d : snakeVertices w → ℕ) (orient : Bool)
    (D₀ D₁ D₂ : (snakeGraph w).MixedDimerCover d) (k : Fin (w.length + 1)) :
    snakeTwistCoord w d orient D₀ (supCover w d orient D₁ D₂) k =
      max (snakeTwistCoord w d orient D₀ D₁ k) (snakeTwistCoord w d orient D₀ D₂ k) := by
  rw [snakeTwistCoord_add w d orient D₀ D₁ (supCover w d orient D₁ D₂) k,
      supCover, snakeTwistCoord_coverOfTwistCoord,
      snakeTwistCoord_add w d orient D₀ D₁ D₂ k]
  omega

/-- Twist coordinates of `infCover` are the pointwise minima of the twist coordinates. -/
@[simp]
theorem snakeTwistCoord_infCover (w : List SnakeStep) (d : snakeVertices w → ℕ) (orient : Bool)
    (D₀ D₁ D₂ : (snakeGraph w).MixedDimerCover d) (k : Fin (w.length + 1)) :
    snakeTwistCoord w d orient D₀ (infCover w d orient D₁ D₂) k =
      min (snakeTwistCoord w d orient D₀ D₁ k) (snakeTwistCoord w d orient D₀ D₂ k) := by
  rw [snakeTwistCoord_add w d orient D₀ D₁ (infCover w d orient D₁ D₂) k,
      infCover, snakeTwistCoord_coverOfTwistCoord,
      snakeTwistCoord_add w d orient D₀ D₁ D₂ k]
  omega

namespace SnakeBipartiteDimerPoset

/-- Coordinate characterization of `≤` in `SnakeBipartiteDimerPoset w d orient` relative to a
base cover `D₀`. -/
theorem le_iff_coord_le {w : List SnakeStep} {d : snakeVertices w → ℕ} {orient : Bool}
    (D₀ : (snakeGraph w).MixedDimerCover d)
    {x y : SnakeBipartiteDimerPoset w d orient} :
    x ≤ y ↔ ∀ k : Fin (w.length + 1),
      snakeTwistCoord w d orient D₀ x.cover k ≤ snakeTwistCoord w d orient D₀ y.cover k :=
  snakeBipartiteFaceTwistLE_iff_coord_le w d orient D₀ x.cover y.cover

/-- Distributive lattice instance on `SnakeBipartiteDimerPoset w d orient`. -/
noncomputable instance instDistribLattice (w : List SnakeStep)
    (d : snakeVertices w → ℕ) (orient : Bool := false) :
    DistribLattice (SnakeBipartiteDimerPoset w d orient) where
  sup x y := ⟨supCover w d orient x.cover y.cover⟩
  inf x y := ⟨infCover w d orient x.cover y.cover⟩
  le_sup_left x _ := (le_iff_coord_le x.cover).mpr fun _ ↦ by simp [snakeTwistCoord_supCover]
  le_sup_right x _ := (le_iff_coord_le x.cover).mpr fun _ ↦ by simp [snakeTwistCoord_supCover]
  sup_le x _ _ hxz hyz := (le_iff_coord_le x.cover).mpr fun k ↦ by
    rw [snakeTwistCoord_supCover]
    exact max_le ((le_iff_coord_le x.cover).mp hxz k) ((le_iff_coord_le x.cover).mp hyz k)
  inf_le_left x _ := (le_iff_coord_le x.cover).mpr fun _ ↦ by simp [snakeTwistCoord_infCover]
  inf_le_right x _ := (le_iff_coord_le x.cover).mpr fun _ ↦ by simp [snakeTwistCoord_infCover]
  le_inf x _ _ hxy hxz := (le_iff_coord_le x.cover).mpr fun k ↦ by
    rw [snakeTwistCoord_infCover]
    exact le_min ((le_iff_coord_le x.cover).mp hxy k) ((le_iff_coord_le x.cover).mp hxz k)
  le_sup_inf x y z := (le_iff_coord_le x.cover).mpr fun k ↦ by
    change snakeTwistCoord w d orient x.cover
        (infCover w d orient (supCover w d orient x.cover y.cover)
          (supCover w d orient x.cover z.cover)) k ≤
      snakeTwistCoord w d orient x.cover
        (supCover w d orient x.cover (infCover w d orient y.cover z.cover)) k
    rw [snakeTwistCoord_infCover, snakeTwistCoord_supCover, snakeTwistCoord_supCover,
      snakeTwistCoord_supCover, snakeTwistCoord_infCover]
    exact le_sup_inf (α := ℤ)

/-- The underlying cover of `x ⊔ y` in `SnakeBipartiteDimerPoset w d orient` is `supCover`. -/
@[simp]
theorem sup_cover {w : List SnakeStep} {d : snakeVertices w → ℕ} {orient : Bool}
    (x y : SnakeBipartiteDimerPoset w d orient) :
    (x ⊔ y).cover = supCover w d orient x.cover y.cover := rfl

/-- The underlying cover of `x ⊓ y` in `SnakeBipartiteDimerPoset w d orient` is `infCover`. -/
@[simp]
theorem inf_cover {w : List SnakeStep} {d : snakeVertices w → ℕ} {orient : Bool}
    (x y : SnakeBipartiteDimerPoset w d orient) :
    (x ⊓ y).cover = infCover w d orient x.cover y.cover := rfl

/-- Order embedding of `SnakeBipartiteDimerPoset w d orient` into `Fin (w.length + 1) → ℤ` via
twist coordinates relative to a base cover `D₀`. -/
@[expose] noncomputable def coordOrderEmb (w : List SnakeStep) (d : snakeVertices w → ℕ)
    (orient : Bool := false) (D₀ : (snakeGraph w).MixedDimerCover d) :
    SnakeBipartiteDimerPoset w d orient ↪o (Fin (w.length + 1) → ℤ) where
  toFun x := snakeTwistCoord w d orient D₀ x.cover
  inj' _ _ h := SnakeBipartiteDimerPoset.ext
    (snakeTwistCoord_injective w d orient D₀ (congrFun h))
  map_rel_iff' := (le_iff_coord_le D₀).symm

/-- Evaluation of `SnakeBipartiteDimerPoset.coordOrderEmb`. -/
@[simp]
theorem coordOrderEmb_apply {w : List SnakeStep} {d : snakeVertices w → ℕ} {orient : Bool}
    (D₀ : (snakeGraph w).MixedDimerCover d) (x : SnakeBipartiteDimerPoset w d orient) :
    coordOrderEmb w d orient D₀ x = snakeTwistCoord w d orient D₀ x.cover := rfl

/-- Any nonempty finite poset `SnakeBipartiteDimerPoset w d orient` admits a unique minimum
mixed dimer cover `D_min`. -/
theorem exists_min_of_nonempty (w : List SnakeStep) (d : snakeVertices w → ℕ)
    (orient : Bool) [Nonempty (SnakeBipartiteDimerPoset w d orient)] :
    ∃ D_min : (snakeGraph w).MixedDimerCover d,
      ∀ D : (snakeGraph w).MixedDimerCover d, snakeBipartiteFaceTwistLE w d orient D_min D := by
  let x_min : SnakeBipartiteDimerPoset w d orient :=
    Finset.univ.inf' Finset.univ_nonempty id
  exact ⟨x_min.cover, fun D ↦
    (le_iff (w := w) (d := d) (orient := orient)).mp
      (Finset.inf'_le id (Finset.mem_univ (⟨D⟩ : SnakeBipartiteDimerPoset w d orient)))⟩

end SnakeBipartiteDimerPoset

end OrderAndLattice

section MiddleOrderEmbedding

/-- Nonnegative flip count of a mixed dimer cover `D` relative to the minimum cover `D_min` at
tile $T_k$. -/
@[expose] def snakeFlipCount (w : List SnakeStep) (d : snakeVertices w → ℕ) (orient : Bool)
    (D_min D : (snakeGraph w).MixedDimerCover d) (k : Fin (w.length + 1)) : ℕ :=
  (snakeTwistCoord w d orient D_min D k).toNat

/-- Definitional unfolding of `Combinatorics.Grid.snakeFlipCount`. -/
theorem snakeFlipCount_def (w : List SnakeStep) (d : snakeVertices w → ℕ) (orient : Bool)
    (D_min D : (snakeGraph w).MixedDimerCover d) (k : Fin (w.length + 1)) :
    snakeFlipCount w d orient D_min D k =
      (snakeTwistCoord w d orient D_min D k).toNat := rfl

/-- Every cover has zero flip count relative to itself. -/
@[simp]
theorem snakeFlipCount_self (w : List SnakeStep) (d : snakeVertices w → ℕ) (orient : Bool)
    (D_min : (snakeGraph w).MixedDimerCover d) (k : Fin (w.length + 1)) :
    snakeFlipCount w d orient D_min D_min k = 0 := by
  rw [snakeFlipCount_def, snakeTwistCoord_self]; rfl

/-- For $1$-dimer covers (`d = fun _ ↦ 1`), every tile flip count `snakeFlipCount` is at most
`1`. -/
theorem snakeFlipCount_singleDimer_le_one (w : List SnakeStep) (orient : Bool)
    (D_min D : (snakeGraph w).MixedDimerCover (fun _ ↦ 1))
    (k : Fin (w.length + 1)) :
    snakeFlipCount w (fun _ ↦ 1) orient D_min D k ≤ 1 := by
  rw [snakeFlipCount_def, snakeTwistCoord_def]
  have h1 : D.mult (tileBoundaryProbeEdge w k) ≤ 1 :=
    SimpleGraph.MixedDimerCover.mult_le_one D (tileBoundaryProbeEdge w k)
  have h2 : D_min.mult (tileBoundaryProbeEdge w k) ≤ 1 :=
    SimpleGraph.MixedDimerCover.mult_le_one D_min (tileBoundaryProbeEdge w k)
  rcases bipartiteTwistDelta_tileBoundaryProbeEdge_self w orient k with hpm | hpm <;>
    rw [hpm] <;> omega

/-- Every tile flip count `snakeFlipCount w d orient D_min D k` is bounded above by the vertex
weight `d (snakeTileBL w k)` at the bottom-left corner of tile $T_k$. -/
theorem snakeFlipCount_le_tileBL (w : List SnakeStep) (d : snakeVertices w → ℕ)
    (orient : Bool) (D_min D : (snakeGraph w).MixedDimerCover d)
    (k : Fin (w.length + 1)) :
    snakeFlipCount w d orient D_min D k ≤ d (snakeTileBL w k) := by
  rw [snakeFlipCount_def, snakeTwistCoord_def]
  have hmem := tileBoundaryProbeEdge_mem_BL w k
  have h1 : D.mult (tileBoundaryProbeEdge w k) ≤ d (snakeTileBL w k) :=
    SimpleGraph.MixedDimerCover.mult_le_weight D hmem
  have h2 : D_min.mult (tileBoundaryProbeEdge w k) ≤ d (snakeTileBL w k) :=
    SimpleGraph.MixedDimerCover.mult_le_weight D_min hmem
  rcases bipartiteTwistDelta_tileBoundaryProbeEdge_self w orient k with hpm | hpm <;>
    rw [hpm] <;> omega

private def revFlipCode (w : List SnakeStep) (d : snakeVertices w → ℕ) (orient : Bool)
    (D_min D : (snakeGraph w).MixedDimerCover d) (j : Fin (w.length + 2)) : ℕ :=
  if hj : j.val < w.length + 1 then
    snakeFlipCount w d orient D_min D ⟨w.length - j.val, by omega⟩
  else 0

private lemma revFlipCode_lt (w : List SnakeStep) (d : snakeVertices w → ℕ) (orient : Bool)
    (D_min : (snakeGraph w).MixedDimerCover d)
    (hbound : ∀ (D : (snakeGraph w).MixedDimerCover d) (k : Fin (w.length + 1)),
      snakeFlipCount w d orient D_min D k ≤ k.val + 1)
    (D : (snakeGraph w).MixedDimerCover d) (j : Fin (w.length + 2)) :
    revFlipCode w d orient D_min D j < (w.length + 2) - j.val := by
  dsimp [revFlipCode]
  split_ifs with hj
  · have hk := hbound D ⟨w.length - j.val, by omega⟩
    dsimp at hk
    omega
  · omega

private lemma revFlipCode_le_iff (w : List SnakeStep) (d : snakeVertices w → ℕ) (orient : Bool)
    (D_min : (snakeGraph w).MixedDimerCover d)
    (hmin : ∀ D, snakeBipartiteFaceTwistLE w d orient D_min D)
    (D₁ D₂ : (snakeGraph w).MixedDimerCover d) :
    revFlipCode w d orient D_min D₁ ≤ revFlipCode w d orient D_min D₂ ↔
      snakeBipartiteFaceTwistLE w d orient D₁ D₂ := by
  rw [snakeBipartiteFaceTwistLE_iff_coord_le w d orient D_min D₁ D₂]
  have hnn : ∀ D k, 0 ≤ snakeTwistCoord w d orient D_min D k := fun D k ↦ by
    have h := (snakeBipartiteFaceTwistLE_iff_coord_le w d orient D_min D_min D).mp (hmin D) k
    simpa using h
  constructor
  · intro h j
    let i : Fin (w.length + 2) := ⟨w.length - j.val, by omega⟩
    have hi : revFlipCode w d orient D_min D₁ i ≤ revFlipCode w d orient D_min D₂ i := h i
    have hilt : i.val < w.length + 1 := by dsimp [i]; omega
    simp only [revFlipCode, hilt, ↓reduceDIte] at hi
    have heq : (⟨w.length - i.val, by omega⟩ : Fin (w.length + 1)) = j :=
      Fin.ext (by simp [i]; omega)
    rw [heq] at hi
    have h1 := hnn D₁ j
    have h2 := hnn D₂ j
    simp only [snakeFlipCount_def] at hi
    omega
  · intro h i
    dsimp [revFlipCode]
    split_ifs with hi
    · have hk := h ⟨w.length - i.val, by omega⟩
      simp only [snakeFlipCount_def]
      omega
    · exact le_rfl

namespace SnakeBipartiteDimerPoset

/-- Order embedding of `SnakeBipartiteDimerPoset w d orient` into
`Equiv.Perm.LeftMiddle (w.length + 2)` mapping each mixed dimer cover `D` to the permutation
whose Lehmer code reverses the flip counts relative to `D_min`. -/
@[expose] noncomputable def leftMiddleOrderEmb (w : List SnakeStep) (d : snakeVertices w → ℕ)
    (orient : Bool) (D_min : (snakeGraph w).MixedDimerCover d)
    (hmin : ∀ D, snakeBipartiteFaceTwistLE w d orient D_min D)
    (hbound : ∀ (D : (snakeGraph w).MixedDimerCover d) (k : Fin (w.length + 1)),
      snakeFlipCount w d orient D_min D k ≤ k.val + 1) :
    SnakeBipartiteDimerPoset w d orient ↪o Equiv.Perm.LeftMiddle (w.length + 2) where
  toFun x := (Equiv.Perm.LeftMiddle.lehmerCodeOrderIso (w.length + 2)).symm
    ⟨fun j ↦ if hj : j.val < w.length + 1 then
        snakeFlipCount w d orient D_min x.cover ⟨w.length - j.val, by omega⟩
      else 0,
      fun j ↦ by
        dsimp only
        split_ifs with hj
        · have hk := hbound x.cover ⟨w.length - j.val, by omega⟩
          dsimp at hk; omega
        · omega⟩
  inj' x y h := by
    have hc : revFlipCode w d orient D_min x.cover = revFlipCode w d orient D_min y.cover :=
      congrArg Subtype.val
        ((Equiv.Perm.LeftMiddle.lehmerCodeOrderIso (w.length + 2)).symm.injective h)
    exact SnakeBipartiteDimerPoset.ext (snakeBipartiteFaceTwistLE.antisymm w d orient
      ((revFlipCode_le_iff w d orient D_min hmin x.cover y.cover).mp (le_of_eq hc))
      ((revFlipCode_le_iff w d orient D_min hmin y.cover x.cover).mp (le_of_eq hc.symm)))
  map_rel_iff' {x y} := by
    change (Equiv.Perm.LeftMiddle.lehmerCodeOrderIso (w.length + 2)).symm
        ⟨revFlipCode w d orient D_min x.cover, revFlipCode_lt w d orient D_min hbound x.cover⟩ ≤
      (Equiv.Perm.LeftMiddle.lehmerCodeOrderIso (w.length + 2)).symm
        ⟨revFlipCode w d orient D_min y.cover, revFlipCode_lt w d orient D_min hbound y.cover⟩ ↔
      x ≤ y
    rw [OrderIso.le_iff_le]
    exact revFlipCode_le_iff w d orient D_min hmin x.cover y.cover

/-- Definitional unfolding of `SnakeBipartiteDimerPoset.leftMiddleOrderEmb`. -/
theorem leftMiddleOrderEmb_def (w : List SnakeStep) (d : snakeVertices w → ℕ)
    (orient : Bool) (D_min : (snakeGraph w).MixedDimerCover d)
    (hmin : ∀ D, snakeBipartiteFaceTwistLE w d orient D_min D)
    (hbound : ∀ (D : (snakeGraph w).MixedDimerCover d) (k : Fin (w.length + 1)),
      snakeFlipCount w d orient D_min D k ≤ k.val + 1)
    (x : SnakeBipartiteDimerPoset w d orient) :
    leftMiddleOrderEmb w d orient D_min hmin hbound x =
      (Equiv.Perm.LeftMiddle.lehmerCodeOrderIso (w.length + 2)).symm
        ⟨fun j ↦ if hj : j.val < w.length + 1 then
            snakeFlipCount w d orient D_min x.cover ⟨w.length - j.val, by omega⟩
          else 0,
          fun j ↦ by
            dsimp only
            split_ifs with hj
            · have hk := hbound x.cover ⟨w.length - j.val, by omega⟩
              dsimp at hk; omega
            · omega⟩ := rfl

/-- Lehmer code of `SnakeBipartiteDimerPoset.leftMiddleOrderEmb`. -/
@[simp]
theorem leftMiddleOrderEmb_apply_lehmerCode (w : List SnakeStep) (d : snakeVertices w → ℕ)
    (orient : Bool) (D_min : (snakeGraph w).MixedDimerCover d)
    (hmin : ∀ D, snakeBipartiteFaceTwistLE w d orient D_min D)
    (hbound : ∀ (D : (snakeGraph w).MixedDimerCover d) (k : Fin (w.length + 1)),
      snakeFlipCount w d orient D_min D k ≤ k.val + 1)
    (x : SnakeBipartiteDimerPoset w d orient) (j : Fin (w.length + 2)) :
    (leftMiddleOrderEmb w d orient D_min hmin hbound x).elem.lehmerCode j =
      if hj : j.val < w.length + 1 then
        snakeFlipCount w d orient D_min x.cover ⟨w.length - j.val, by omega⟩
      else 0 := by
  rw [leftMiddleOrderEmb_def, Equiv.Perm.LeftMiddle.lehmerCode_lehmerCodeOrderIso_symm]

/-- When every tile flip count satisfies `snakeFlipCount w d orient D_min D k ≤ k.val + 1`,
`SnakeBipartiteDimerPoset w d orient` is order-isomorphic to an explicit finite subposet of
`Equiv.Perm.LeftMiddle (w.length + 2)`. -/
theorem orderIsoLeftMiddleSubtype (w : List SnakeStep) (d : snakeVertices w → ℕ)
    (orient : Bool) (D_min : (snakeGraph w).MixedDimerCover d)
    (hmin : ∀ D, snakeBipartiteFaceTwistLE w d orient D_min D)
    (hbound : ∀ (D : (snakeGraph w).MixedDimerCover d) (k : Fin (w.length + 1)),
      snakeFlipCount w d orient D_min D k ≤ k.val + 1) :
    ∃ S : Finset (Equiv.Perm (Fin (w.length + 2))),
      Nonempty (SnakeBipartiteDimerPoset w d orient ≃o
        { x : Equiv.Perm.LeftMiddle (w.length + 2) // x.elem ∈ S }) := by
  classical
  let emb := leftMiddleOrderEmb w d orient D_min hmin hbound
  let S : Finset (Equiv.Perm (Fin (w.length + 2))) :=
    Finset.univ.image fun x : SnakeBipartiteDimerPoset w d orient ↦ (emb x).elem
  have hex : ∀ y : { x : Equiv.Perm.LeftMiddle (w.length + 2) // x.elem ∈ S },
      ∃ x : SnakeBipartiteDimerPoset w d orient, emb x = y.1 := fun y ↦ by
    obtain ⟨x, _, hx⟩ := Finset.mem_image.mp y.2
    exact ⟨x, Equiv.Perm.LeftMiddle.ext hx⟩
  refine ⟨S, ⟨{
    toFun := fun x ↦ ⟨emb x, Finset.mem_image_of_mem _ (Finset.mem_univ x)⟩
    invFun := fun y ↦ Classical.choose (hex y)
    left_inv := fun x ↦ emb.injective (Classical.choose_spec (hex _))
    right_inv := fun y ↦ Subtype.ext (Classical.choose_spec (hex y))
    map_rel_iff' := fun {a b} ↦ emb.map_rel_iff
  }⟩⟩

/-- Whenever every bottom-left tile weight satisfies `d (snakeTileBL w k) ≤ k.val + 1` and
`SnakeBipartiteDimerPoset w d orient` is nonempty, the poset is order-isomorphic to an explicit
finite subposet of `Equiv.Perm.LeftMiddle (w.length + 2)`. -/
theorem orderIsoLeftMiddleSubtype_of_le_tileBL (w : List SnakeStep)
    (d : snakeVertices w → ℕ) (orient : Bool)
    (hd : ∀ k : Fin (w.length + 1), d (snakeTileBL w k) ≤ k.val + 1)
    [Nonempty (SnakeBipartiteDimerPoset w d orient)] :
    ∃ S : Finset (Equiv.Perm (Fin (w.length + 2))),
      Nonempty (SnakeBipartiteDimerPoset w d orient ≃o
        { x : Equiv.Perm.LeftMiddle (w.length + 2) // x.elem ∈ S }) := by
  obtain ⟨D_min, hmin⟩ := exists_min_of_nonempty w d orient
  exact orderIsoLeftMiddleSubtype w d orient D_min hmin
    fun D k ↦ (snakeFlipCount_le_tileBL w d orient D_min D k).trans (hd k)

private def sumBipartiteTwistDelta (w : List SnakeStep) (orient : Bool)
    (e : (snakeGraph w).edgeSet) : ℤ :=
  ∑ k : Fin (w.length + 1), bipartiteTwistDelta w orient k e

private lemma sumBipartiteTwistDelta_structure (w : List SnakeStep) (orient : Bool)
    (e : (snakeGraph w).edgeSet) :
    (sumBipartiteTwistDelta w orient e = 0 ∧ ¬ ∃! k : Fin (w.length + 1), memTileEdges w k e) ∨
    ((sumBipartiteTwistDelta w orient e = 1 ∨ sumBipartiteTwistDelta w orient e = -1) ∧
      ∃! k : Fin (w.length + 1), memTileEdges w k e) := by
  have hmem_of_ne : ∀ k, bipartiteTwistDelta w orient k e ≠ 0 → memTileEdges w k e := fun k hk ↦ by
    by_contra hnm; exact hk (bipartiteTwistDelta_eq_zero_of_not_mem w orient k e hnm)
  rcases edge_bipartiteTwistDelta_structure w orient e with
    ⟨k, hzero, hpm⟩ | ⟨i, hzero, hopp, hpm⟩
  · right
    have hsum : sumBipartiteTwistDelta w orient e = bipartiteTwistDelta w orient k e :=
      Finset.sum_eq_single k (fun j _ hj ↦ hzero j hj) fun hm ↦ (hm (Finset.mem_univ k)).elim
    refine ⟨hsum ▸ hpm, k, hmem_of_ne k (by omega), fun j hj ↦ ?_⟩
    by_contra hne; have := hzero j hne
    rcases bipartiteTwistDelta_pm_one_of_mem w orient j e hj with h1 | h1 <;> omega
  · left
    have hic : i.castSucc < i.succ := Fin.castSucc_lt_succ
    have hsum : sumBipartiteTwistDelta w orient e = 0 := by
      unfold sumBipartiteTwistDelta
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i.castSucc),
          Finset.sum_eq_single i.succ (fun j hj hne ↦ hzero j (Finset.ne_of_mem_erase hj) hne)
            fun hm ↦ (hm (Finset.mem_erase.mpr ⟨hic.ne', Finset.mem_univ _⟩)).elim, hopp]
      omega
    exact ⟨hsum, fun ⟨k, _, hu⟩ ↦ hic.ne
      ((hu i.castSucc (hmem_of_ne _ (by omega))).trans (hu i.succ (hmem_of_ne _ (by omega))).symm)⟩

private lemma memTileEdges_map_iff (w : List SnakeStep) (k : Fin (w.length + 1))
    (e : (snakeGraph w).edgeSet) :
    memTileEdges w k e ↔
      let o := snakeTileOrigin w k
      let s := (e : Sym2 (snakeVertices w)).map Subtype.val
      s = s(o, (o.1 + 1, o.2)) ∨ s = s((o.1, o.2 + 1), (o.1 + 1, o.2 + 1)) ∨
      s = s(o, (o.1, o.2 + 1)) ∨ s = s((o.1 + 1, o.2), (o.1 + 1, o.2 + 1)) := by
  have heq : ∀ e' : (snakeGraph w).edgeSet, e = e' ↔
      (e : Sym2 (snakeVertices w)).map Subtype.val =
        (e' : Sym2 (snakeVertices w)).map Subtype.val :=
    fun e' ↦ ⟨fun h ↦ h ▸ rfl, fun h ↦ Subtype.ext (Sym2.map.injective Subtype.val_injective h)⟩
  rw [memTileEdges, heq (tileBottom w k), heq (tileTop w k), heq (tileLeft w k),
      heq (tileRight w k)]
  simp only [tileBottom, tileTop, tileLeft, tileRight, snakeTileBottomEdge_def,
    snakeTileTopEdge_def,
    snakeTileLeftEdge_def, snakeTileRightEdge_def, Sym2.map_mk, snakeTileBL_val, snakeTileBR_val,
    snakeTileTL_val, snakeTileTR_val]

private lemma bool_quad_xor_count (sw se nw ne : Bool)
    (h1 : sw = true ∨ se = true ∨ nw = true ∨ ne = true)
    (h2 : ¬ (se = true ∧ nw = true)) (h3 : sw = true → ne = true → se = true ∨ nw = true) :
    (if nw ≠ sw then 1 else 0) + (if ne ≠ se then 1 else 0) +
    (if se ≠ sw then 1 else 0) + (if ne ≠ nw then 1 else 0) = 2 := by
  cases sw <;> cases se <;> cases nw <;> cases ne <;> simp_all

private lemma card_boundary_incidence_eq_two (w : List SnakeStep) (orient : Bool)
    (v : snakeVertices w) :
    (Finset.univ.filter fun e : (snakeGraph w).incidenceSet v ↦
      sumBipartiteTwistDelta w orient ⟨e.1, (snakeGraph w).incidenceSet_subset v e.2⟩ ≠ 0).card =
      2 := by
  classical
  rcases v with ⟨⟨a, b⟩, hv⟩
  let hasO : ℤ × ℤ → Bool := fun p ↦ decide (∃ k : Fin (w.length + 1), snakeTileOrigin w k = p)
  let T : Finset (Sym2 (ℤ × ℤ)) :=
    (Finset.univ.filter fun e : (snakeGraph w).incidenceSet ⟨(a, b), hv⟩ ↦
      sumBipartiteTwistDelta w orient ⟨e.1, (snakeGraph w).incidenceSet_subset _ e.2⟩ ≠ 0).image
      fun e ↦ (e.1 : Sym2 (snakeVertices w)).map Subtype.val
  rw [← Finset.card_image_of_injective (f := fun e : (snakeGraph w).incidenceSet ⟨(a, b), hv⟩ ↦
      (e.1 : Sym2 (snakeVertices w)).map Subtype.val) _ fun _ _ h ↦
      Subtype.ext (Sym2.map.injective Subtype.val_injective h)]
  change T.card = 2
  have hmem_T : ∀ {p q o₁ o₂ : ℤ × ℤ}, o₁ ≠ o₂ → (p = (a, b) ∨ q = (a, b)) →
      gridGraphZ2.Adj p q →
      (∀ (e : (snakeGraph w).edgeSet) (k : Fin (w.length + 1)),
        (e : Sym2 (snakeVertices w)).map Subtype.val = s(p, q) →
        (memTileEdges w k e ↔ snakeTileOrigin w k = o₁ ∨ snakeTileOrigin w k = o₂)) →
      (∀ o, o = o₁ ∨ o = o₂ → p ∈ unitSquareVertices o ∧ q ∈ unitSquareVertices o) →
      (s(p, q) ∈ T ↔ hasO o₁ ≠ hasO o₂) := by
    intro p q o₁ o₂ ho12 hpq hadj htile hsq
    have huniq_iff : ∀ e : (snakeGraph w).edgeSet,
        (e : Sym2 (snakeVertices w)).map Subtype.val = s(p, q) →
        (sumBipartiteTwistDelta w orient e ≠ 0 ↔ hasO o₁ ≠ hasO o₂) := fun e he ↦ by
      have hne0 : sumBipartiteTwistDelta w orient e ≠ 0 ↔
          ∃! k : Fin (w.length + 1), memTileEdges w k e := by
        rcases sumBipartiteTwistDelta_structure w orient e with ⟨h0, hnu⟩ | ⟨_, hu⟩
        · exact ⟨fun h ↦ (h h0).elim, fun h ↦ (hnu h).elim⟩
        · exact ⟨fun _ ↦ hu, fun _ ↦ by omega⟩
      rw [hne0]; constructor
      · rintro ⟨k, hk, hu⟩
        have hfalse : ∀ {x y : ℤ × ℤ}, x ≠ y → snakeTileOrigin w k = x →
            (∀ j, snakeTileOrigin w j = y → memTileEdges w j e) → hasO x = true ∧ hasO y = false :=
          fun hxy hkx hy ↦ ⟨by simp [hasO, ← hkx], by
            simp only [hasO, decide_eq_false_iff_not, not_exists]
            intro j hj; exact hxy (hkx.symm.trans (hu j (hy j hj) ▸ hj))⟩
        rcases (htile e k he).mp hk with ho | ho
        · obtain ⟨h1, h2⟩ := hfalse ho12 ho fun j hj ↦ (htile e j he).mpr (Or.inr hj)
          rw [h1, h2]; decide
        · obtain ⟨h2, h1⟩ := hfalse ho12.symm ho fun j hj ↦ (htile e j he).mpr (Or.inl hj)
          rw [h1, h2]; decide
      · intro hxor
        cases h1 : hasO o₁ <;> cases h2 : hasO o₂
        · exact absurd (h1.trans h2.symm) hxor
        · simp only [hasO, decide_eq_true_eq, decide_eq_false_iff_not, not_exists] at h1 h2
          obtain ⟨k, hk⟩ := h2
          refine ⟨k, (htile e k he).mpr (Or.inr hk), fun j hj ↦ ?_⟩
          rcases (htile e j he).mp hj with hjo | hjo
          · exact (h1 j hjo).elim
          · exact snakeTileOrigin_injective w (hjo.trans hk.symm)
        · simp only [hasO, decide_eq_true_eq, decide_eq_false_iff_not, not_exists] at h1 h2
          obtain ⟨k, hk⟩ := h1
          refine ⟨k, (htile e k he).mpr (Or.inl hk), fun j hj ↦ ?_⟩
          rcases (htile e j he).mp hj with hjo | hjo
          · exact snakeTileOrigin_injective w (hjo.trans hk.symm)
          · exact (h2 j hjo).elim
        · exact absurd (h1.trans h2.symm) hxor
    constructor
    · intro hmem; obtain ⟨e, heF, hemap⟩ := Finset.mem_image.mp hmem
      exact (huniq_iff ⟨e.1, (snakeGraph w).incidenceSet_subset _ e.2⟩ hemap).mp
        (Finset.mem_filter.mp heF).2
    · intro hxor
      obtain ⟨k, hk⟩ : ∃ k : Fin (w.length + 1),
          snakeTileOrigin w k = o₁ ∨ snakeTileOrigin w k = o₂ := by
        cases h1 : hasO o₁
        · have h2 : hasO o₂ = true := by cases h2 : hasO o₂ <;> simp_all
          simp only [hasO, decide_eq_true_eq] at h2; obtain ⟨k, hk⟩ := h2; exact ⟨k, Or.inr hk⟩
        · simp only [hasO, decide_eq_true_eq] at h1; obtain ⟨k, hk⟩ := h1; exact ⟨k, Or.inl hk⟩
      have hedge : s((⟨p, mem_snakeVertices.mpr ⟨k, (hsq _ hk).1⟩⟩ : snakeVertices w),
          ⟨q, mem_snakeVertices.mpr ⟨k, (hsq _ hk).2⟩⟩) ∈ (snakeGraph w).edgeSet :=
        (SimpleGraph.mem_edgeSet _).mpr (snakeGraph_adj.mpr hadj)
      have hinc : s((⟨p, mem_snakeVertices.mpr ⟨k, (hsq _ hk).1⟩⟩ : snakeVertices w),
          ⟨q, mem_snakeVertices.mpr ⟨k, (hsq _ hk).2⟩⟩) ∈
          (snakeGraph w).incidenceSet ⟨(a, b), hv⟩ :=
        ⟨hedge, Sym2.mem_iff.mpr (by rcases hpq with rfl | rfl <;> [left; right] <;> rfl)⟩
      exact Finset.mem_image.mpr
        ⟨⟨_, hinc⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (huniq_iff ⟨_, hedge⟩ rfl).mpr hxor⟩,
          rfl⟩
  let sW : Sym2 (ℤ × ℤ) := s((a - 1, b), (a, b))
  let sE : Sym2 (ℤ × ℤ) := s((a, b), (a + 1, b))
  let sS : Sym2 (ℤ × ℤ) := s((a, b - 1), (a, b))
  let sN : Sym2 (ℤ × ℤ) := s((a, b), (a, b + 1))
  have hT_sub : T ⊆ {sW, sE, sS, sN} := by
    intro s hs; obtain ⟨⟨e0, hedge, hvmem⟩, _, rfl⟩ := Finset.mem_image.mp hs
    induction e0 using Sym2.ind with
    | _ u₁ u₂ =>
      have hadj : gridGraphZ2.Adj u₁.1 u₂.1 :=
        snakeGraph_adj.mp ((SimpleGraph.mem_edgeSet _).mp hedge)
      have hmem4 : ∀ {p : ℤ × ℤ}, gridGraphZ2.Adj (a, b) p → s((a, b), p) ∈ ({sW, sE, sS, sN} :
          Finset (Sym2 (ℤ × ℤ))) := fun {p} hp ↦ by
        rcases p with ⟨x, y⟩; rw [gridGraphZ2_adj_iff] at hp
        rcases hp with ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩ <;> simp only at h1 h2
        · rw [show x = a by omega, show y = b - 1 by omega]; simp [sS, Sym2.eq_swap]
        · rw [show x = a by omega, show y = b + 1 by omega]; simp [sN]
        · rw [show y = b by omega, show x = a - 1 by omega]; simp [sW, Sym2.eq_swap]
        · rw [show y = b by omega, show x = a + 1 by omega]; simp [sE]
      rcases Sym2.mem_iff.mp hvmem with rfl | rfl
      · exact hmem4 hadj
      · rw [Sym2.map_mk, Sym2.eq_swap]; exact hmem4 hadj.symm
  have hhoriz : ∀ (e : (snakeGraph w).edgeSet) (k : Fin (w.length + 1)) (x y : ℤ),
      (e : Sym2 (snakeVertices w)).map Subtype.val = s((x, y), (x + 1, y)) →
      (memTileEdges w k e ↔ snakeTileOrigin w k = (x, y) ∨ snakeTileOrigin w k = (x, y - 1)) := by
    intro e k x y he; rw [memTileEdges_map_iff, he]; rcases snakeTileOrigin w k with ⟨ox, oy⟩
    simp only [Sym2.eq_iff, Prod.mk.injEq]; constructor
    · rintro ((⟨⟨_, _⟩, _⟩ | ⟨⟨_, _⟩, ⟨_, _⟩⟩) | (⟨⟨_, _⟩, _⟩ | ⟨⟨_, _⟩, ⟨_, _⟩⟩) |
              (⟨⟨_, _⟩, ⟨_, _⟩⟩ | ⟨⟨_, _⟩, ⟨_, _⟩⟩) | (⟨⟨_, _⟩, ⟨_, _⟩⟩ | ⟨⟨_, _⟩, ⟨_, _⟩⟩)) <;>
        omega
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · left; left; simp
      · right; left; left; exact ⟨⟨rfl, by omega⟩, ⟨rfl, by omega⟩⟩
  have hvert : ∀ (e : (snakeGraph w).edgeSet) (k : Fin (w.length + 1)) (x y : ℤ),
      (e : Sym2 (snakeVertices w)).map Subtype.val = s((x, y), (x, y + 1)) →
      (memTileEdges w k e ↔ snakeTileOrigin w k = (x, y) ∨ snakeTileOrigin w k = (x - 1, y)) := by
    intro e k x y he; rw [memTileEdges_map_iff, he]; rcases snakeTileOrigin w k with ⟨ox, oy⟩
    simp only [Sym2.eq_iff, Prod.mk.injEq]; constructor
    · rintro ((⟨⟨_, _⟩, ⟨_, _⟩⟩ | ⟨⟨_, _⟩, ⟨_, _⟩⟩) | (⟨⟨_, _⟩, ⟨_, _⟩⟩ | ⟨⟨_, _⟩, ⟨_, _⟩⟩) |
              (⟨⟨_, _⟩, _⟩ | ⟨⟨_, _⟩, ⟨_, _⟩⟩) | (⟨⟨_, _⟩, _⟩ | ⟨⟨_, _⟩, ⟨_, _⟩⟩)) <;> omega
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · right; right; left; left; simp
      · right; right; right; left; exact ⟨⟨by omega, rfl⟩, ⟨by omega, rfl⟩⟩
  have hW : sW ∈ T ↔ hasO (a - 1, b) ≠ hasO (a - 1, b - 1) :=
    hmem_T (by simp; omega) (Or.inr rfl) (by rw [gridGraphZ2_adj_iff]; right; exact ⟨rfl,
      Or.inr (by omega)⟩)
      (fun e k he ↦ hhoriz e k (a - 1) b (by simpa [sW, sub_add_cancel] using he))
      (fun o ho ↦ by rcases ho with rfl | rfl <;> simp [mem_unitSquareVertices])
  have hE : sE ∈ T ↔ hasO (a, b) ≠ hasO (a, b - 1) :=
    hmem_T (by simp; omega) (Or.inl rfl) (by rw [gridGraphZ2_adj_iff]; right; exact ⟨rfl,
      Or.inr (by omega)⟩)
      (fun e k he ↦ hhoriz e k a b he)
      (fun o ho ↦ by rcases ho with rfl | rfl <;> simp [mem_unitSquareVertices])
  have hS : sS ∈ T ↔ hasO (a, b - 1) ≠ hasO (a - 1, b - 1) :=
    hmem_T (by simp; omega) (Or.inr rfl) (by rw [gridGraphZ2_adj_iff]; left; exact ⟨rfl,
      Or.inr (by omega)⟩)
      (fun e k he ↦ hvert e k a (b - 1) (by simpa [sS, sub_add_cancel] using he))
      (fun o ho ↦ by rcases ho with rfl | rfl <;> simp [mem_unitSquareVertices])
  have hN : sN ∈ T ↔ hasO (a, b) ≠ hasO (a - 1, b) :=
    hmem_T (by simp; omega) (Or.inl rfl) (by rw [gridGraphZ2_adj_iff]; left; exact ⟨rfl,
      Or.inr (by omega)⟩)
      (fun e k he ↦ hvert e k a b he)
      (fun o ho ↦ by rcases ho with rfl | rfl <;> simp [mem_unitSquareVertices])
  have hpair : sW ≠ sE ∧ sW ≠ sS ∧ sW ≠ sN ∧ sE ≠ sS ∧ sE ≠ sN ∧ sS ≠ sN := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [sW, sE, sS, sN, Prod.mk.injEq] <;> omega
  have hcard_eq : T.card = (if sW ∈ T then 1 else 0) + (if sE ∈ T then 1 else 0) +
      (if sS ∈ T then 1 else 0) + (if sN ∈ T then 1 else 0) := by
    have hTeq : T = ({sW, sE, sS, sN} : Finset (Sym2 (ℤ × ℤ))).filter (· ∈ T) := by
      ext s; simp only [Finset.mem_filter]; exact ⟨fun h ↦ ⟨hT_sub h, h⟩, fun h ↦ h.2⟩
    calc T.card = (({sW, sE, sS, sN} : Finset (Sym2 (ℤ × ℤ))).filter (· ∈ T)).card :=
          congrArg Finset.card hTeq
      _ = _ := by rw [Finset.card_filter, Finset.sum_insert (by simp [hpair]),
          Finset.sum_insert (by simp [hpair]), Finset.sum_insert (by simp [hpair]),
          Finset.sum_singleton]; omega
  rw [hcard_eq]; simp only [hW, hE, hS, hN]
  refine bool_quad_xor_count (hasO (a - 1, b - 1)) (hasO (a, b - 1)) (hasO (a - 1, b))
    (hasO (a, b)) ?_ ?_ ?_
  · obtain ⟨k, hk⟩ := mem_snakeVertices.mp hv; rw [mem_unitSquareVertices] at hk
    rcases hk with h | h | h | h
    · exact Or.inr (Or.inr (Or.inr (decide_eq_true ⟨k, h.symm⟩)))
    · exact Or.inr (Or.inr (Or.inl (decide_eq_true ⟨k, Prod.ext
        (by have := congrArg Prod.fst h; omega) (by have := congrArg Prod.snd h; omega)⟩)))
    · exact Or.inr (Or.inl (decide_eq_true ⟨k, Prod.ext
        (by have := congrArg Prod.fst h; omega) (by have := congrArg Prod.snd h; omega)⟩))
    · exact Or.inl (decide_eq_true ⟨k, Prod.ext
        (by have := congrArg Prod.fst h; omega) (by have := congrArg Prod.snd h; omega)⟩)
  · rintro ⟨h1, h2⟩; simp only [hasO, decide_eq_true_eq] at h1 h2
    obtain ⟨k₁, hk₁⟩ := h1; obtain ⟨k₂, hk₂⟩ := h2
    have hs1 := fst_add_snd_snakeTileOrigin w k₁; have hs2 := fst_add_snd_snakeTileOrigin w k₂
    rw [hk₁] at hs1; rw [hk₂] at hs2
    rw [show k₁ = k₂ from Fin.ext (by omega), hk₂] at hk₁; have := congrArg Prod.fst hk₁; omega
  · intro h1 h2; simp only [hasO, decide_eq_true_eq] at h1 h2 ⊢
    obtain ⟨k₁, hk₁⟩ := h1; obtain ⟨k₂, hk₂⟩ := h2
    have hs1 := fst_add_snd_snakeTileOrigin w k₁; have hs2 := fst_add_snd_snakeTileOrigin w k₂
    rw [hk₁] at hs1; rw [hk₂] at hs2; have hk2lt := k₂.isLt
    let i : Fin w.length := ⟨k₁.val, by omega⟩; have hsucc := snakeTileOrigin_succ w i
    rw [show i.castSucc = k₁ from Fin.ext rfl, hk₁] at hsucc
    cases hw : w[i.val] with
    | right => left; refine ⟨i.succ, ?_⟩; rw [hsucc, hw, SnakeStep.vec_right]; ext <;> simp
    | up => right; refine ⟨i.succ, ?_⟩; rw [hsucc, hw, SnakeStep.vec_up]; ext <;> simp

private lemma exists_extremal_singleDimers (w : List SnakeStep) (orient : Bool) :
    ∃ D_bot D_top : (snakeGraph w).MixedDimerCover (fun _ ↦ 1),
      ∀ k : Fin (w.length + 1), snakeTwistCoord w (fun _ ↦ 1) orient D_bot D_top k = 1 := by
  classical
  have hbal : ∀ v : snakeVertices w,
      (∑ e : (snakeGraph w).incidenceSet v,
        if sumBipartiteTwistDelta w orient ⟨e.1, (snakeGraph w).incidenceSet_subset v e.2⟩ = 1
          then 1 else 0) = 1 ∧
      (∑ e : (snakeGraph w).incidenceSet v,
        if sumBipartiteTwistDelta w orient ⟨e.1, (snakeGraph w).incidenceSet_subset v e.2⟩ = -1
          then 1 else 0) = 1 := fun v ↦ by
    have hsum0 : (∑ e : (snakeGraph w).incidenceSet v,
        sumBipartiteTwistDelta w orient ⟨e.1, (snakeGraph w).incidenceSet_subset v e.2⟩) = 0 := by
      simp_rw [sumBipartiteTwistDelta]; rw [Finset.sum_comm]
      exact Finset.sum_eq_zero fun k _ ↦ sum_bipartiteTwistDelta_incidence w orient k v
    set nPos : ℕ := ∑ e : (snakeGraph w).incidenceSet v,
      if sumBipartiteTwistDelta w orient ⟨e.1, (snakeGraph w).incidenceSet_subset v e.2⟩ = 1
        then 1 else 0
    set nNeg : ℕ := ∑ e : (snakeGraph w).incidenceSet v,
      if sumBipartiteTwistDelta w orient ⟨e.1, (snakeGraph w).incidenceSet_subset v e.2⟩ = -1
        then 1 else 0
    have hdiff : (nPos : ℤ) - (nNeg : ℤ) = 0 := by
      rw [← hsum0]; push_cast [nPos, nNeg]; rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      rcases sumBipartiteTwistDelta_structure w orient
        ⟨e.1, (snakeGraph w).incidenceSet_subset v e.2⟩ with ⟨h, _⟩ | ⟨h | h, _⟩ <;> simp [h]
    have htot : nPos + nNeg = 2 := by
      rw [← card_boundary_incidence_eq_two w orient v, Finset.card_filter]
      dsimp [nPos, nNeg]; rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      rcases sumBipartiteTwistDelta_structure w orient
        ⟨e.1, (snakeGraph w).incidenceSet_subset v e.2⟩ with ⟨h, _⟩ | ⟨h | h, _⟩ <;> simp [h]
    exact ⟨by omega, by omega⟩
  refine ⟨⟨fun e ↦ if sumBipartiteTwistDelta w orient e = -1 then 1 else 0, fun v ↦ (hbal v).2⟩,
    ⟨fun e ↦ if sumBipartiteTwistDelta w orient e = 1 then 1 else 0, fun v ↦ (hbal v).1⟩,
    fun k ↦ ?_⟩
  rw [snakeTwistCoord_def]
  have hprobe : sumBipartiteTwistDelta w orient (tileBoundaryProbeEdge w k) =
      bipartiteTwistDelta w orient k (tileBoundaryProbeEdge w k) :=
    Finset.sum_eq_single k
      (fun j _ hj ↦ bipartiteTwistDelta_tileBoundaryProbeEdge_of_ne w orient hj)
      fun hm ↦ (hm (Finset.mem_univ k)).elim
  rcases bipartiteTwistDelta_tileBoundaryProbeEdge_self w orient k with h1 | h1 <;>
    simp [hprobe, h1]

/-- Specialization to $1$-dimer covers (`d = fun _ ↦ 1`):
`SnakeBipartiteDimerPoset w (fun _ ↦ 1) orient` is order-isomorphic to a subposet of
`Equiv.Perm.LeftMiddle (w.length + 2)` whose permutations have Lehmer codes taking values in
`{0, 1}`, containing both the identity `1` and the permutation with Lehmer code `(1, …, 1, 0)`. -/
theorem singleDimer_orderIsoLeftMiddleSubtype (w : List SnakeStep) (orient : Bool) :
    ∃ S : Finset (Equiv.Perm (Fin (w.length + 2))),
      (∀ σ ∈ S, ∀ j : Fin (w.length + 2), σ.lehmerCode j ∈ ({0, 1} : Finset ℕ)) ∧
      (1 : Equiv.Perm (Fin (w.length + 2))) ∈ S ∧
      (∀ τ : Equiv.Perm (Fin (w.length + 2)),
        (∀ j : Fin (w.length + 2),
          τ.lehmerCode j = if j.val + 1 < w.length + 2 then 1 else 0) → τ ∈ S) ∧
      Nonempty (SnakeBipartiteDimerPoset w (fun _ ↦ 1) orient ≃o
        { x : Equiv.Perm.LeftMiddle (w.length + 2) // x.elem ∈ S }) := by
  classical
  obtain ⟨D_bot, D_top, hbot_top⟩ := exists_extremal_singleDimers w orient
  have : Nonempty (SnakeBipartiteDimerPoset w (fun _ ↦ 1) orient) := ⟨⟨D_bot⟩⟩
  obtain ⟨D_min, hmin⟩ := exists_min_of_nonempty w (fun _ ↦ 1) orient
  have hbound : ∀ (D : (snakeGraph w).MixedDimerCover (fun _ ↦ 1)) (k : Fin (w.length + 1)),
      snakeFlipCount w (fun _ ↦ 1) orient D_min D k ≤ k.val + 1 := fun D k ↦
    (snakeFlipCount_singleDimer_le_one w orient D_min D k).trans (by omega)
  let emb := leftMiddleOrderEmb w (fun _ ↦ 1) orient D_min hmin hbound
  let S : Finset (Equiv.Perm (Fin (w.length + 2))) :=
    Finset.univ.image fun x : SnakeBipartiteDimerPoset w (fun _ ↦ 1) orient ↦ (emb x).elem
  have hex : ∀ y : { x : Equiv.Perm.LeftMiddle (w.length + 2) // x.elem ∈ S },
      ∃ x : SnakeBipartiteDimerPoset w (fun _ ↦ 1) orient, emb x = y.1 := fun y ↦ by
    obtain ⟨x, _, hx⟩ := Finset.mem_image.mp y.2; exact ⟨x, Equiv.Perm.LeftMiddle.ext hx⟩
  have hperm_eq : ∀ {σ τ : Equiv.Perm (Fin (w.length + 2))},
      (∀ j : Fin (w.length + 2), σ.lehmerCode j = τ.lehmerCode j) → σ = τ := fun {σ τ} h ↦ by
    have hIso : Equiv.Perm.LeftMiddle.lehmerCodeOrderIso (w.length + 2) ⟨σ⟩ =
        Equiv.Perm.LeftMiddle.lehmerCodeOrderIso (w.length + 2) ⟨τ⟩ :=
      Subtype.ext (by
        rw [Equiv.Perm.LeftMiddle.lehmerCodeOrderIso_apply,
          Equiv.Perm.LeftMiddle.lehmerCodeOrderIso_apply]
        exact funext h)
    exact congrArg Equiv.Perm.LeftMiddle.elem
      ((Equiv.Perm.LeftMiddle.lehmerCodeOrderIso (w.length + 2)).injective hIso)
  have hone_mem : (1 : Equiv.Perm (Fin (w.length + 2))) ∈ S := by
    refine Finset.mem_image.mpr ⟨⟨D_min⟩, Finset.mem_univ _, hperm_eq fun j ↦ ?_⟩
    dsimp [emb]; rw [leftMiddleOrderEmb_apply_lehmerCode, Equiv.Perm.lehmerCode_one]
    split_ifs <;> simp
  have htop_mem : ∀ τ : Equiv.Perm (Fin (w.length + 2)),
      (∀ j : Fin (w.length + 2),
        τ.lehmerCode j = if j.val + 1 < w.length + 2 then 1 else 0) → τ ∈ S := fun τ hτ ↦ by
    refine Finset.mem_image.mpr ⟨⟨D_top⟩, Finset.mem_univ _, hperm_eq fun j ↦ ?_⟩
    dsimp [emb]; rw [leftMiddleOrderEmb_apply_lehmerCode, hτ j]
    split_ifs with h1 h2 h2
    · let k : Fin (w.length + 1) := ⟨w.length - j.val, by omega⟩
      have hnn : 0 ≤ snakeTwistCoord w (fun _ ↦ 1) orient D_min D_bot k := by
        have h := (snakeBipartiteFaceTwistLE_iff_coord_le w (fun _ ↦ 1) orient
          D_min D_min D_bot).mp (hmin D_bot) k
        simpa using h
      have hadd := snakeTwistCoord_add w (fun _ ↦ 1) orient D_min D_bot D_top k
      rw [hbot_top k] at hadd
      have hle1 := snakeFlipCount_singleDimer_le_one w orient D_min D_top k
      rw [snakeFlipCount_def] at hle1 ⊢
      change (snakeTwistCoord w (fun _ ↦ 1) orient D_min D_top k).toNat = 1; omega
    · omega
    · omega
    · rfl
  refine ⟨S, fun σ hσ j ↦ ?_, hone_mem, htop_mem, ⟨{
    toFun := fun x ↦ ⟨emb x, Finset.mem_image_of_mem _ (Finset.mem_univ x)⟩
    invFun := fun y ↦ Classical.choose (hex y)
    left_inv := fun x ↦ emb.injective (Classical.choose_spec (hex _))
    right_inv := fun y ↦ Subtype.ext (Classical.choose_spec (hex y))
    map_rel_iff' := fun {a b} ↦ emb.map_rel_iff
  }⟩⟩
  obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hσ
  dsimp [emb]; rw [leftMiddleOrderEmb_apply_lehmerCode]
  split_ifs with hj
  · have hle1 := snakeFlipCount_singleDimer_le_one w orient D_min x.cover
      ⟨w.length - j.val, by omega⟩
    simp only [Finset.mem_insert, Finset.mem_singleton]; omega
  · simp

end SnakeBipartiteDimerPoset

end MiddleOrderEmbedding

section Witnesses

private lemma sum_incidence_eq_sum_sym2 (w : List SnakeStep)
    (g : Sym2 (ℤ × ℤ) → ℕ) (v : snakeVertices w) :
    (∑ e : (snakeGraph w).incidenceSet v,
      g ((e.1 : Sym2 (snakeVertices w)).map Subtype.val)) =
      ∑ s ∈ ((snakeVertices w).filter (gridGraphZ2.Adj v.1)).image (fun u ↦ s(v.1, u)),
        g s := by
  classical
  refine Finset.sum_bij
    (fun (e : (snakeGraph w).incidenceSet v) _ ↦ (e.1 : Sym2 (snakeVertices w)).map Subtype.val)
    (fun e _ ↦ ?_) (fun e₁ _ e₂ _ h ↦ ?_) (fun s hs ↦ ?_) (fun _ _ ↦ rfl)
  · rcases e with ⟨⟨x, y⟩, hx, hmem⟩
    rcases Sym2.mem_iff.mp hmem with rfl | rfl
    · rw [SimpleGraph.mem_edgeSet, snakeGraph_adj] at hx
      exact Finset.mem_image.mpr ⟨y.1, Finset.mem_filter.mpr ⟨y.2, hx⟩, rfl⟩
    · rw [SimpleGraph.mem_edgeSet, snakeGraph_adj] at hx
      exact Finset.mem_image.mpr ⟨x.1, Finset.mem_filter.mpr ⟨x.2, hx.symm⟩, by simp [Sym2.eq_swap]⟩
  · exact Subtype.ext (Sym2.map.injective Subtype.val_injective h)
  · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hs; rw [Finset.mem_filter] at hu
    exact ⟨⟨s(v, ⟨u, hu.1⟩), snakeGraph_adj.mpr hu.2, Sym2.mem_mk_left v _⟩, Finset.mem_univ _, rfl⟩

private lemma snakeVertices_single_right_eq :
    snakeVertices ([SnakeStep.right] : List SnakeStep) =
      {(0, 0), (1, 0), (0, 1), (1, 1), (2, 0), (2, 1)} := by
  have h1 : snakeTileOrigin [SnakeStep.right] 1 = (1, 0) := by rw [snakeTileOrigin_def]; decide
  rw [snakeVertices_def, show (Finset.univ : Finset (Fin 2)) = {0, 1} by decide,
    Finset.biUnion_insert, Finset.singleton_biUnion, snakeTileOrigin_zero, h1,
    unitSquareVertices_def, unitSquareVertices_def]
  decide

/-- Non-vacuity witness on the $1$-tile snake graph `w = []` with `d = fun _ ↦ 1`: exhibits two
distinct covers `D₀ ≠ D₁` with cover relation `⟨D₀⟩ ⋖ ⟨D₁⟩`, join `⟨D₀⟩ ⊔ ⟨D₁⟩ = ⟨D₁⟩`, and
meet `⟨D₀⟩ ⊓ ⟨D₁⟩ = ⟨D₀⟩`. -/
theorem snakeDimerLattice_singleTile_witness :
    let w : List SnakeStep := []
    let d : snakeVertices w → ℕ := fun _ ↦ 1
    ∃ D₀ D₁ : (snakeGraph w).MixedDimerCover d,
      D₀ ≠ D₁ ∧
      (⟨D₀⟩ : SnakeBipartiteDimerPoset w d true) ⋖ ⟨D₁⟩ ∧
      (⟨D₀⟩ : SnakeBipartiteDimerPoset w d true) ⊔ ⟨D₁⟩ = ⟨D₁⟩ ∧
      (⟨D₀⟩ : SnakeBipartiteDimerPoset w d true) ⊓ ⟨D₁⟩ = ⟨D₀⟩ := by
  intro w d
  let g : Sym2 (ℤ × ℤ) → ℕ := fun s ↦
    if s = s((0, 0), (0, 1)) ∨ s = s((1, 0), (1, 1)) then 1 else 0
  let D₀ : (snakeGraph w).MixedDimerCover d :=
    { mult := fun e ↦ g ((e : Sym2 (snakeVertices w)).map Subtype.val)
      sum_incidence := fun v ↦ by
        rcases v with ⟨p, hp⟩; rw [sum_incidence_eq_sum_sym2 w g ⟨p, hp⟩]
        change ∑ s ∈ ((snakeVertices w).filter (gridGraphZ2.Adj p)).image (fun u ↦ s(p, u)),
            g s = 1
        dsimp [w] at hp ⊢; rw [snakeVertices_nil, unitSquareVertices_def] at hp ⊢
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl | rfl <;> decide }
  have hL : 1 ≤ D₀.mult ⟨snakeTileLeftEdge w 0, snakeTileLeftEdge_mem_edgeSet w 0⟩ := by
    change 1 ≤ g ((snakeTileLeftEdge w 0).map Subtype.val)
    rw [snakeTileLeftEdge_def, Sym2.map_mk, snakeTileBL_val, snakeTileTL_val, snakeTileOrigin_zero]
    decide
  have hR : 1 ≤ D₀.mult ⟨snakeTileRightEdge w 0, snakeTileRightEdge_mem_edgeSet w 0⟩ := by
    change 1 ≤ g ((snakeTileRightEdge w 0).map Subtype.val)
    rw [snakeTileRightEdge_def, Sym2.map_mk, snakeTileBR_val, snakeTileTR_val, snakeTileOrigin_zero]
    decide
  let D₁ := snakeFaceTwist w d 0 D₀ hL hR
  have hcov : (⟨D₀⟩ : SnakeBipartiteDimerPoset w d true) ⋖ ⟨D₁⟩ :=
    SnakeBipartiteDimerPoset.covBy_of_snakeBipartiteFaceTwistStep w d
      ((snakeBipartiteFaceTwistStep_def w d true D₀ D₁).mpr ⟨0, by simp [hL, hR, D₁]⟩)
  exact ⟨D₀, D₁, fun heq ↦ hcov.ne (SnakeBipartiteDimerPoset.ext heq), hcov,
    sup_of_le_right hcov.le, inf_of_le_left hcov.le⟩

/-- Non-vacuity witness on the $2$-tile snake graph `w = [.right]` with vertex weights
`d v = if v.1.1 = 1 then 2 else 1`: exhibits incomparable elements `x, y` forming a $4$-element
Boolean diamond (`x ⊓ y < x`, `x ⊓ y < y`, `x < x ⊔ y`, `y < x ⊔ y`). -/
theorem snakeDimerLattice_twoTile_witness :
    let w : List SnakeStep := [.right]
    let d : snakeVertices w → ℕ := fun v ↦ if v.1.1 = 1 then 2 else 1
    ∃ x y : SnakeBipartiteDimerPoset w d true,
      ¬ (x ≤ y) ∧ ¬ (y ≤ x) ∧
      x ⊓ y < x ∧ x ⊓ y < y ∧ x < x ⊔ y ∧ y < x ⊔ y := by
  intro w d
  let g : Sym2 (ℤ × ℤ) → ℕ := fun s ↦
    if s = s((0, 0), (0, 1)) ∨ s = s((1, 0), (1, 1)) ∨
       s = s((1, 0), (2, 0)) ∨ s = s((1, 1), (2, 1)) then 1 else 0
  let D₀ : (snakeGraph w).MixedDimerCover d :=
    { mult := fun e ↦ g ((e : Sym2 (snakeVertices w)).map Subtype.val)
      sum_incidence := fun v ↦ by
        rcases v with ⟨p, hp⟩; rw [sum_incidence_eq_sum_sym2 w g ⟨p, hp⟩]
        change ∑ s ∈ ((snakeVertices w).filter (gridGraphZ2.Adj p)).image (fun u ↦ s(p, u)),
            g s = if p.1 = 1 then 2 else 1
        dsimp [w] at hp ⊢; rw [snakeVertices_single_right_eq] at hp ⊢
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> decide }
  have h1_orig : snakeTileOrigin w 1 = (1, 0) := by rw [snakeTileOrigin_def]; decide
  have hL0 : 1 ≤ D₀.mult ⟨snakeTileLeftEdge w 0, snakeTileLeftEdge_mem_edgeSet w 0⟩ := by
    change 1 ≤ g ((snakeTileLeftEdge w 0).map Subtype.val)
    rw [snakeTileLeftEdge_def, Sym2.map_mk, snakeTileBL_val, snakeTileTL_val, snakeTileOrigin_zero]
    decide
  have hR0 : 1 ≤ D₀.mult ⟨snakeTileRightEdge w 0, snakeTileRightEdge_mem_edgeSet w 0⟩ := by
    change 1 ≤ g ((snakeTileRightEdge w 0).map Subtype.val)
    rw [snakeTileRightEdge_def, Sym2.map_mk, snakeTileBR_val, snakeTileTR_val, snakeTileOrigin_zero]
    decide
  have hB1 : 1 ≤ D₀.mult ⟨snakeTileBottomEdge w 1, snakeTileBottomEdge_mem_edgeSet w 1⟩ := by
    change 1 ≤ g ((snakeTileBottomEdge w 1).map Subtype.val)
    rw [snakeTileBottomEdge_def, Sym2.map_mk, snakeTileBL_val, snakeTileBR_val, h1_orig]; decide
  have hT1 : 1 ≤ D₀.mult ⟨snakeTileTopEdge w 1, snakeTileTopEdge_mem_edgeSet w 1⟩ := by
    change 1 ≤ g ((snakeTileTopEdge w 1).map Subtype.val)
    rw [snakeTileTopEdge_def, Sym2.map_mk, snakeTileTL_val, snakeTileTR_val, h1_orig]; decide
  let Da := snakeFaceTwist w d 0 D₀ hL0 hR0
  let Db := snakeReverseFaceTwist w d 1 D₀ hB1 hT1
  have hsa : snakeBipartiteFaceTwistAt w d true 0 D₀ Da := by
    rw [snakeBipartiteFaceTwistAt_def, show xor true (decide (Odd (0 : Fin (w.length + 1)).val)) =
      true by decide]; exact ⟨hL0, hR0, rfl⟩
  have hsb : snakeBipartiteFaceTwistAt w d true 1 D₀ Db := by
    rw [snakeBipartiteFaceTwistAt_def, show xor true (decide (Odd (1 : Fin (w.length + 1)).val)) =
      false by decide]; exact ⟨hB1, hT1, rfl⟩
  let x : SnakeBipartiteDimerPoset w d true := ⟨Da⟩
  let y : SnakeBipartiteDimerPoset w d true := ⟨Db⟩
  have hxy : ¬ (x ≤ y) := fun h ↦ by
    have h0 := (SnakeBipartiteDimerPoset.le_iff_coord_le D₀).mp h 0
    have ha0 := snakeTwistCoord_of_step w d true D₀ hsa 0
    have hb0 := snakeTwistCoord_of_step w d true D₀ hsb 0
    simp [x, y] at h0 ha0 hb0; omega
  have hyx : ¬ (y ≤ x) := fun h ↦ by
    have h1 := (SnakeBipartiteDimerPoset.le_iff_coord_le D₀).mp h 1
    have ha1 := snakeTwistCoord_of_step w d true D₀ hsa 1
    have hb1 := snakeTwistCoord_of_step w d true D₀ hsb 1
    simp [x, y] at h1 ha1 hb1; omega
  refine ⟨x, y, hxy, hyx,
    lt_of_le_of_ne (inf_le_left (α := SnakeBipartiteDimerPoset w d true))
      fun h ↦ hxy (by have h1 : x ⊓ y ≤ y := inf_le_right; rwa [h] at h1),
    lt_of_le_of_ne (inf_le_right (α := SnakeBipartiteDimerPoset w d true))
      fun h ↦ hyx (by have h1 : x ⊓ y ≤ x := inf_le_left; rwa [h] at h1),
    lt_of_le_of_ne (le_sup_left (α := SnakeBipartiteDimerPoset w d true))
      fun h ↦ hyx (by have h1 : y ≤ x ⊔ y := le_sup_right; rwa [← h] at h1),
    lt_of_le_of_ne (le_sup_right (α := SnakeBipartiteDimerPoset w d true))
      fun h ↦ hxy (by have h1 : x ≤ x ⊔ y := le_sup_left; rwa [← h] at h1)⟩

end Witnesses

end Combinatorics.Grid
