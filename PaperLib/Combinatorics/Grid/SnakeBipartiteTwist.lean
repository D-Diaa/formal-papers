module

public import PaperLib.Combinatorics.Grid.SnakeGraphTwist

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases

/-!
# Alternating Bipartite Face-Twist Order on Mixed Dimer Covers of Snake Graphs

On a planar bipartite graph embedded in $\mathbb{Z} \times \mathbb{Z}$, a positive face twist
around a unit square tile $T_k$ alternates direction according to the parity of the tile index $k$:
because the bottom-left origin $p_k(w) = (x_k, y_k)$ satisfies $x_k + y_k = k$, adjacent tiles
$T_k$ and $T_{k+1}$ carry opposite checkerboard orientations. This module develops:

1. **Reverse face twist** (`Combinatorics.Grid.snakeReverseFaceTwist`): on a tile $T_k$ whose
   bottom and top horizontal edges have positive multiplicity, decreases bottom/top multiplicities
   by `1` and increases left/right vertical multiplicities by `1`.
2. **Alternating bipartite face-twist step & partial order**
   (`Combinatorics.Grid.snakeBipartiteFaceTwistStep`,
   `Combinatorics.Grid.snakeBipartiteFaceTwistLE`,
   `Combinatorics.Grid.SnakeBipartiteDimerPoset`): parameterized by a global bipartite orientation
   flag `orient : Bool`, where tile $T_k$ twists `(left, right) ↦ (bottom, top)` when
   `xor orient (decide (Odd k.val)) = true` and `(bottom, top) ↦ (left, right)` otherwise.
3. **Antisymmetry and covering relations** via an explicit integer edge-weighted potential
   increasing by `1` on every positive bipartite face twist, together with a concrete two-tile
   witness `Combinatorics.Grid.snakeBipartiteFaceTwistStep_twoTile_witness`.

All results are proved under standard Lean axioms.

## Main declarations

- `Combinatorics.Grid.snakeReverseFaceTwist`, `Combinatorics.Grid.snakeReverseFaceTwist_def`,
  `Combinatorics.Grid.snakeReverseFaceTwist_mult_bottom`,
  `Combinatorics.Grid.snakeReverseFaceTwist_mult_top`,
  `Combinatorics.Grid.snakeReverseFaceTwist_mult_left`,
  `Combinatorics.Grid.snakeReverseFaceTwist_mult_right`,
  `Combinatorics.Grid.snakeReverseFaceTwist_mult_of_ne`.
- `Combinatorics.Grid.snakeBipartiteFaceTwistStep`,
  `Combinatorics.Grid.snakeBipartiteFaceTwistStep_def`,
  `Combinatorics.Grid.snakeBipartiteFaceTwistLE`,
  `Combinatorics.Grid.snakeBipartiteFaceTwistLE_def`,
  `Combinatorics.Grid.snakeBipartiteFaceTwistLE.antisymm`.
- `Combinatorics.Grid.SnakeBipartiteDimerPoset`,
  `Combinatorics.Grid.SnakeBipartiteDimerPoset.equiv`,
  `Combinatorics.Grid.SnakeBipartiteDimerPoset.instPartialOrder`,
  `Combinatorics.Grid.SnakeBipartiteDimerPoset.le_iff`,
  `Combinatorics.Grid.SnakeBipartiteDimerPoset.covBy_of_snakeBipartiteFaceTwistStep`,
  `Combinatorics.Grid.snakeBipartiteFaceTwistStep_twoTile_witness`.
-/

public section

namespace Combinatorics.Grid

section BipartiteFaceTwist

variable (w : List SnakeStep) (d : snakeVertices w → ℕ)

private def bTileBottom (k : Fin (w.length + 1)) : (snakeGraph w).edgeSet :=
  ⟨snakeTileBottomEdge w k, snakeTileBottomEdge_mem_edgeSet w k⟩

private def bTileTop (k : Fin (w.length + 1)) : (snakeGraph w).edgeSet :=
  ⟨snakeTileTopEdge w k, snakeTileTopEdge_mem_edgeSet w k⟩

private def bTileLeft (k : Fin (w.length + 1)) : (snakeGraph w).edgeSet :=
  ⟨snakeTileLeftEdge w k, snakeTileLeftEdge_mem_edgeSet w k⟩

private def bTileRight (k : Fin (w.length + 1)) : (snakeGraph w).edgeSet :=
  ⟨snakeTileRightEdge w k, snakeTileRightEdge_mem_edgeSet w k⟩

private lemma bTileEdges_pairwise_ne (k : Fin (w.length + 1)) :
    bTileBottom w k ≠ bTileTop w k ∧
    bTileBottom w k ≠ bTileLeft w k ∧
    bTileBottom w k ≠ bTileRight w k ∧
    bTileTop w k ≠ bTileLeft w k ∧
    bTileTop w k ≠ bTileRight w k ∧
    bTileLeft w k ≠ bTileRight w k := by
  have hBT := snakeTileBottomEdge_ne_topEdge w k
  have hLR := snakeTileLeftEdge_ne_rightEdge w k
  obtain ⟨hBL, hBR, hTL, hTR⟩ := snakeTileHorizontal_ne_vertical w k
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro h <;> apply_fun Subtype.val at h <;> contradiction

private lemma bTileCorners_ne (k : Fin (w.length + 1)) :
    snakeTileBL w k ≠ snakeTileBR w k ∧
    snakeTileBL w k ≠ snakeTileTL w k ∧
    snakeTileBL w k ≠ snakeTileTR w k ∧
    snakeTileBR w k ≠ snakeTileTL w k ∧
    snakeTileBR w k ≠ snakeTileTR w k ∧
    snakeTileTL w k ≠ snakeTileTR w k := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro h <;>
    have h1 := congrArg (fun v : snakeVertices w ↦ v.1.1) h <;>
    have h2 := congrArg (fun v : snakeVertices w ↦ v.1.2) h <;>
    simp only [snakeTileBL_val, snakeTileBR_val, snakeTileTL_val, snakeTileTR_val] at h1 h2 <;>
    omega

private def revTwistMult (k : Fin (w.length + 1)) (m : (snakeGraph w).edgeSet → ℕ)
    (e : (snakeGraph w).edgeSet) : ℕ :=
  if e = bTileLeft w k ∨ e = bTileRight w k then m e + 1
  else if e = bTileBottom w k ∨ e = bTileTop w k then m e - 1
  else m e

private lemma sum_incidence_eq_filter {V : Type*} (G : SimpleGraph V)
    [Fintype G.edgeSet] [DecidableEq V] [∀ v, Fintype (G.incidenceSet v)]
    (f : G.edgeSet → ℕ) (v : V) :
    ∑ e : G.incidenceSet v, f ⟨e.1, G.incidenceSet_subset v e.2⟩ =
      ∑ x ∈ (Finset.univ : Finset G.edgeSet).filter (fun x : G.edgeSet ↦ v ∈ (x : Sym2 V)),
        f x := by
  refine Finset.sum_bij
    (fun (e : G.incidenceSet v) _ ↦ (⟨e.1, G.incidenceSet_subset v e.2⟩ : G.edgeSet))
    (fun e _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.2.2⟩)
    (fun _ _ _ _ h ↦ Subtype.ext (congrArg (Subtype.val : G.edgeSet → Sym2 V) h))
    (fun x hx ↦ ⟨⟨x.1, x.2, (Finset.mem_filter.mp hx).2⟩, Finset.mem_univ _, Subtype.ext rfl⟩)
    (fun _ _ ↦ rfl)

private lemma revTwistMult_apply_left (k : Fin (w.length + 1))
    (m : (snakeGraph w).edgeSet → ℕ) :
    revTwistMult w k m (bTileLeft w k) = m (bTileLeft w k) + 1 :=
  ite_eq_left (Or.inl rfl)

private lemma revTwistMult_apply_right (k : Fin (w.length + 1))
    (m : (snakeGraph w).edgeSet → ℕ) :
    revTwistMult w k m (bTileRight w k) = m (bTileRight w k) + 1 :=
  ite_eq_left (Or.inr rfl)

private lemma revTwistMult_apply_bottom (k : Fin (w.length + 1))
    (m : (snakeGraph w).edgeSet → ℕ) :
    revTwistMult w k m (bTileBottom w k) = m (bTileBottom w k) - 1 := by
  obtain ⟨_, hBL, hBR, _, _, _⟩ := bTileEdges_pairwise_ne w k
  have h1 : ¬ (bTileBottom w k = bTileLeft w k ∨ bTileBottom w k = bTileRight w k) := by
    rintro (h | h)
    · exact hBL h
    · exact hBR h
  exact (ite_eq_right h1).trans (ite_eq_left (Or.inl rfl))

private lemma revTwistMult_apply_top (k : Fin (w.length + 1))
    (m : (snakeGraph w).edgeSet → ℕ) :
    revTwistMult w k m (bTileTop w k) = m (bTileTop w k) - 1 := by
  obtain ⟨_, _, _, hTL, hTR, _⟩ := bTileEdges_pairwise_ne w k
  have h1 : ¬ (bTileTop w k = bTileLeft w k ∨ bTileTop w k = bTileRight w k) := by
    rintro (h | h)
    · exact hTL h
    · exact hTR h
  exact (ite_eq_right h1).trans (ite_eq_left (Or.inr rfl))

private lemma revTwistMult_apply_other (k : Fin (w.length + 1))
    (m : (snakeGraph w).edgeSet → ℕ) {x : (snakeGraph w).edgeSet}
    (hxB : x ≠ bTileBottom w k) (hxT : x ≠ bTileTop w k)
    (hxL : x ≠ bTileLeft w k) (hxR : x ≠ bTileRight w k) :
    revTwistMult w k m x = m x := by
  have h1 : ¬ (x = bTileLeft w k ∨ x = bTileRight w k) := by tauto
  have h2 : ¬ (x = bTileBottom w k ∨ x = bTileTop w k) := by tauto
  exact (ite_eq_right h1).trans (ite_eq_right h2)

private lemma sum_incidence_revTwistMult (k : Fin (w.length + 1))
    (m : (snakeGraph w).edgeSet → ℕ)
    (hB : 1 ≤ m (bTileBottom w k)) (hT : 1 ≤ m (bTileTop w k))
    (v : snakeVertices w) :
    ∑ e : (snakeGraph w).incidenceSet v,
      revTwistMult w k m ⟨e.1, (snakeGraph w).incidenceSet_subset v e.2⟩ =
    ∑ e : (snakeGraph w).incidenceSet v,
      m ⟨e.1, (snakeGraph w).incidenceSet_subset v e.2⟩ := by
  classical
  obtain ⟨hBT, hBL, hBR, hTL, hTR, hLR⟩ := bTileEdges_pairwise_ne w k
  let eB := bTileBottom w k
  let eT := bTileTop w k
  let eL := bTileLeft w k
  let eR := bTileRight w k
  rw [sum_incidence_eq_filter (snakeGraph w) (revTwistMult w k m) v,
      sum_incidence_eq_filter (snakeGraph w) m v]
  set S : Finset (snakeGraph w).edgeSet :=
    (Finset.univ : Finset (snakeGraph w).edgeSet).filter
      (fun x : (snakeGraph w).edgeSet ↦ v ∈ (x : Sym2 (snakeVertices w)))
  have hS_iff : ∀ x : (snakeGraph w).edgeSet, x ∈ S ↔ v ∈ (x : Sym2 (snakeVertices w)) :=
    fun x ↦ by simp [S]
  have hB_mem : eB ∈ S ↔ v = snakeTileBL w k ∨ v = snakeTileBR w k := by
    rw [hS_iff]; change v ∈ snakeTileBottomEdge w k ↔ _
    rw [snakeTileBottomEdge_def]; exact Sym2.mem_iff
  have hT_mem : eT ∈ S ↔ v = snakeTileTL w k ∨ v = snakeTileTR w k := by
    rw [hS_iff]; change v ∈ snakeTileTopEdge w k ↔ _
    rw [snakeTileTopEdge_def]; exact Sym2.mem_iff
  have hL_mem : eL ∈ S ↔ v = snakeTileBL w k ∨ v = snakeTileTL w k := by
    rw [hS_iff]; change v ∈ snakeTileLeftEdge w k ↔ _
    rw [snakeTileLeftEdge_def]; exact Sym2.mem_iff
  have hR_mem : eR ∈ S ↔ v = snakeTileBR w k ∨ v = snakeTileTR w k := by
    rw [hS_iff]; change v ∈ snakeTileRightEdge w k ↔ _
    rw [snakeTileRightEdge_def]; exact Sym2.mem_iff
  obtain ⟨hBL_BR, hBL_TL, hBL_TR, hBR_TL, hBR_TR, hTL_TR⟩ := bTileCorners_ne w k
  by_cases hvBL : v = snakeTileBL w k
  · subst hvBL
    have hBS : eB ∈ S := hB_mem.mpr (Or.inl rfl)
    have hLS : eL ∈ S := hL_mem.mpr (Or.inl rfl)
    have hTS : eT ∉ S := fun h ↦ by rcases hT_mem.mp h with h | h <;> contradiction
    have hRS : eR ∉ S := fun h ↦ by rcases hR_mem.mp h with h | h <;> contradiction
    rw [← Finset.add_sum_erase S (revTwistMult w k m) hBS,
        ← Finset.add_sum_erase (S.erase eB) (revTwistMult w k m)
          (Finset.mem_erase.mpr ⟨hBL.symm, hLS⟩),
        ← Finset.add_sum_erase S m hBS,
        ← Finset.add_sum_erase (S.erase eB) m (Finset.mem_erase.mpr ⟨hBL.symm, hLS⟩)]
    have hsum_rest : ∑ x ∈ (S.erase eB).erase eL, revTwistMult w k m x =
        ∑ x ∈ (S.erase eB).erase eL, m x := Finset.sum_congr rfl fun x hx ↦
      revTwistMult_apply_other w k m
        (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hx))
        (fun h ↦ by
          have hmem := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx)
          rw [h] at hmem; exact hTS hmem)
        (Finset.ne_of_mem_erase hx)
        (fun h ↦ by
          have hmem := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx)
          rw [h] at hmem; exact hRS hmem)
    rw [hsum_rest, revTwistMult_apply_bottom, revTwistMult_apply_left]
    change m eB - 1 + (m eL + 1 + ∑ x ∈ (S.erase eB).erase eL, m x) =
      m eB + (m eL + ∑ x ∈ (S.erase eB).erase eL, m x)
    have hmB : 1 ≤ m eB := hB
    omega
  · by_cases hvBR : v = snakeTileBR w k
    · subst hvBR
      have hBS : eB ∈ S := hB_mem.mpr (Or.inr rfl)
      have hRS : eR ∈ S := hR_mem.mpr (Or.inl rfl)
      have hTS : eT ∉ S := fun h ↦ by rcases hT_mem.mp h with h | h <;> contradiction
      have hLS : eL ∉ S := fun h ↦ by rcases hL_mem.mp h with h | h <;> contradiction
      rw [← Finset.add_sum_erase S (revTwistMult w k m) hBS,
          ← Finset.add_sum_erase (S.erase eB) (revTwistMult w k m)
            (Finset.mem_erase.mpr ⟨hBR.symm, hRS⟩),
          ← Finset.add_sum_erase S m hBS,
          ← Finset.add_sum_erase (S.erase eB) m (Finset.mem_erase.mpr ⟨hBR.symm, hRS⟩)]
      have hsum_rest : ∑ x ∈ (S.erase eB).erase eR, revTwistMult w k m x =
          ∑ x ∈ (S.erase eB).erase eR, m x := Finset.sum_congr rfl fun x hx ↦
        revTwistMult_apply_other w k m
          (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hx))
          (fun h ↦ by
            have hmem := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx)
            rw [h] at hmem; exact hTS hmem)
          (fun h ↦ by
            have hmem := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx)
            rw [h] at hmem; exact hLS hmem)
          (Finset.ne_of_mem_erase hx)
      rw [hsum_rest, revTwistMult_apply_bottom, revTwistMult_apply_right]
      change m eB - 1 + (m eR + 1 + ∑ x ∈ (S.erase eB).erase eR, m x) =
        m eB + (m eR + ∑ x ∈ (S.erase eB).erase eR, m x)
      have hmB : 1 ≤ m eB := hB
      omega
    · by_cases hvTL : v = snakeTileTL w k
      · subst hvTL
        have hTS : eT ∈ S := hT_mem.mpr (Or.inl rfl)
        have hLS : eL ∈ S := hL_mem.mpr (Or.inr rfl)
        have hBS : eB ∉ S := fun h ↦ by rcases hB_mem.mp h with h | h <;> contradiction
        have hRS : eR ∉ S := fun h ↦ by rcases hR_mem.mp h with h | h <;> contradiction
        rw [← Finset.add_sum_erase S (revTwistMult w k m) hTS,
            ← Finset.add_sum_erase (S.erase eT) (revTwistMult w k m)
              (Finset.mem_erase.mpr ⟨hTL.symm, hLS⟩),
            ← Finset.add_sum_erase S m hTS,
            ← Finset.add_sum_erase (S.erase eT) m (Finset.mem_erase.mpr ⟨hTL.symm, hLS⟩)]
        have hsum_rest : ∑ x ∈ (S.erase eT).erase eL, revTwistMult w k m x =
            ∑ x ∈ (S.erase eT).erase eL, m x := Finset.sum_congr rfl fun x hx ↦
          revTwistMult_apply_other w k m
            (fun h ↦ by
              have hmem := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx)
              rw [h] at hmem; exact hBS hmem)
            (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hx))
            (Finset.ne_of_mem_erase hx)
            (fun h ↦ by
              have hmem := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx)
              rw [h] at hmem; exact hRS hmem)
        rw [hsum_rest, revTwistMult_apply_top, revTwistMult_apply_left]
        change m eT - 1 + (m eL + 1 + ∑ x ∈ (S.erase eT).erase eL, m x) =
          m eT + (m eL + ∑ x ∈ (S.erase eT).erase eL, m x)
        have hmT : 1 ≤ m eT := hT
        omega
      · by_cases hvTR : v = snakeTileTR w k
        · subst hvTR
          have hTS : eT ∈ S := hT_mem.mpr (Or.inr rfl)
          have hRS : eR ∈ S := hR_mem.mpr (Or.inr rfl)
          have hBS : eB ∉ S := fun h ↦ by rcases hB_mem.mp h with h | h <;> contradiction
          have hLS : eL ∉ S := fun h ↦ by rcases hL_mem.mp h with h | h <;> contradiction
          rw [← Finset.add_sum_erase S (revTwistMult w k m) hTS,
              ← Finset.add_sum_erase (S.erase eT) (revTwistMult w k m)
                (Finset.mem_erase.mpr ⟨hTR.symm, hRS⟩),
              ← Finset.add_sum_erase S m hTS,
              ← Finset.add_sum_erase (S.erase eT) m (Finset.mem_erase.mpr ⟨hTR.symm, hRS⟩)]
          have hsum_rest : ∑ x ∈ (S.erase eT).erase eR, revTwistMult w k m x =
              ∑ x ∈ (S.erase eT).erase eR, m x := Finset.sum_congr rfl fun x hx ↦
            revTwistMult_apply_other w k m
              (fun h ↦ by
                have hmem := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx)
                rw [h] at hmem; exact hBS hmem)
              (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hx))
              (fun h ↦ by
                have hmem := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx)
                rw [h] at hmem; exact hLS hmem)
              (Finset.ne_of_mem_erase hx)
          rw [hsum_rest, revTwistMult_apply_top, revTwistMult_apply_right]
          change m eT - 1 + (m eR + 1 + ∑ x ∈ (S.erase eT).erase eR, m x) =
            m eT + (m eR + ∑ x ∈ (S.erase eT).erase eR, m x)
          have hmT : 1 ≤ m eT := hT
          omega
        · refine Finset.sum_congr rfl fun x hx ↦ ?_
          have hxB : x ≠ eB := fun h ↦ by
            have hmem := hx; rw [h] at hmem
            rcases hB_mem.mp hmem with h | h <;> contradiction
          have hxT : x ≠ eT := fun h ↦ by
            have hmem := hx; rw [h] at hmem
            rcases hT_mem.mp hmem with h | h <;> contradiction
          have hxL : x ≠ eL := fun h ↦ by
            have hmem := hx; rw [h] at hmem
            rcases hL_mem.mp hmem with h | h <;> contradiction
          have hxR : x ≠ eR := fun h ↦ by
            have hmem := hx; rw [h] at hmem
            rcases hR_mem.mp hmem with h | h <;> contradiction
          exact revTwistMult_apply_other w k m hxB hxT hxL hxR

/-- Reverse face twist at tile $T_k$ on a mixed dimer cover `D` whose bottom and top horizontal
edges on $T_k$ have positive multiplicity: increases the left and right vertical edge
multiplicities by `1` and decreases the bottom and top horizontal edge multiplicities by `1`. -/
def snakeReverseFaceTwist (k : Fin (w.length + 1)) (D : (snakeGraph w).MixedDimerCover d)
    (hB : 1 ≤ D.mult ⟨snakeTileBottomEdge w k, snakeTileBottomEdge_mem_edgeSet w k⟩)
    (hT : 1 ≤ D.mult ⟨snakeTileTopEdge w k, snakeTileTopEdge_mem_edgeSet w k⟩) :
    (snakeGraph w).MixedDimerCover d where
  mult := revTwistMult w k D.mult
  sum_incidence v := (sum_incidence_revTwistMult w k D.mult hB hT v).trans (D.sum_incidence v)

/-- Definitional unfolding of `Combinatorics.Grid.snakeReverseFaceTwist`. -/
theorem snakeReverseFaceTwist_def (k : Fin (w.length + 1)) (D : (snakeGraph w).MixedDimerCover d)
    (hB : 1 ≤ D.mult ⟨snakeTileBottomEdge w k, snakeTileBottomEdge_mem_edgeSet w k⟩)
    (hT : 1 ≤ D.mult ⟨snakeTileTopEdge w k, snakeTileTopEdge_mem_edgeSet w k⟩) :
    (snakeReverseFaceTwist w d k D hB hT).mult =
      fun (e : (snakeGraph w).edgeSet) ↦
        if (e : Sym2 (snakeVertices w)) = snakeTileLeftEdge w k ∨
            (e : Sym2 (snakeVertices w)) = snakeTileRightEdge w k then D.mult e + 1
        else if (e : Sym2 (snakeVertices w)) = snakeTileBottomEdge w k ∨
            (e : Sym2 (snakeVertices w)) = snakeTileTopEdge w k then D.mult e - 1
        else D.mult e := by
  ext e
  simp only [snakeReverseFaceTwist, revTwistMult, bTileBottom, bTileTop, bTileLeft, bTileRight,
    Subtype.ext_iff]

/-- On the left vertical edge of tile $T_k$, a reverse face twist increases multiplicity by `1`. -/
@[simp]
theorem snakeReverseFaceTwist_mult_left (k : Fin (w.length + 1))
    (D : (snakeGraph w).MixedDimerCover d)
    (hB : 1 ≤ D.mult ⟨snakeTileBottomEdge w k, snakeTileBottomEdge_mem_edgeSet w k⟩)
    (hT : 1 ≤ D.mult ⟨snakeTileTopEdge w k, snakeTileTopEdge_mem_edgeSet w k⟩) :
    (snakeReverseFaceTwist w d k D hB hT).mult
        ⟨snakeTileLeftEdge w k, snakeTileLeftEdge_mem_edgeSet w k⟩ =
      D.mult ⟨snakeTileLeftEdge w k, snakeTileLeftEdge_mem_edgeSet w k⟩ + 1 := by
  rw [snakeReverseFaceTwist_def]; simp

/-- On the right vertical edge of tile $T_k$, a reverse face twist increases multiplicity by `1`. -/
@[simp]
theorem snakeReverseFaceTwist_mult_right (k : Fin (w.length + 1))
    (D : (snakeGraph w).MixedDimerCover d)
    (hB : 1 ≤ D.mult ⟨snakeTileBottomEdge w k, snakeTileBottomEdge_mem_edgeSet w k⟩)
    (hT : 1 ≤ D.mult ⟨snakeTileTopEdge w k, snakeTileTopEdge_mem_edgeSet w k⟩) :
    (snakeReverseFaceTwist w d k D hB hT).mult
        ⟨snakeTileRightEdge w k, snakeTileRightEdge_mem_edgeSet w k⟩ =
      D.mult ⟨snakeTileRightEdge w k, snakeTileRightEdge_mem_edgeSet w k⟩ + 1 := by
  rw [snakeReverseFaceTwist_def]; simp

/-- On the bottom horizontal edge of tile $T_k$, a reverse face twist decreases multiplicity
by `1`. -/
@[simp]
theorem snakeReverseFaceTwist_mult_bottom (k : Fin (w.length + 1))
    (D : (snakeGraph w).MixedDimerCover d)
    (hB : 1 ≤ D.mult ⟨snakeTileBottomEdge w k, snakeTileBottomEdge_mem_edgeSet w k⟩)
    (hT : 1 ≤ D.mult ⟨snakeTileTopEdge w k, snakeTileTopEdge_mem_edgeSet w k⟩) :
    (snakeReverseFaceTwist w d k D hB hT).mult
        ⟨snakeTileBottomEdge w k, snakeTileBottomEdge_mem_edgeSet w k⟩ =
      D.mult ⟨snakeTileBottomEdge w k, snakeTileBottomEdge_mem_edgeSet w k⟩ - 1 := by
  obtain ⟨hBL, hBR, _, _⟩ := snakeTileHorizontal_ne_vertical w k
  rw [snakeReverseFaceTwist_def]; simp [hBL, hBR]

/-- On the top horizontal edge of tile $T_k$, a reverse face twist decreases multiplicity by `1`. -/
@[simp]
theorem snakeReverseFaceTwist_mult_top (k : Fin (w.length + 1))
    (D : (snakeGraph w).MixedDimerCover d)
    (hB : 1 ≤ D.mult ⟨snakeTileBottomEdge w k, snakeTileBottomEdge_mem_edgeSet w k⟩)
    (hT : 1 ≤ D.mult ⟨snakeTileTopEdge w k, snakeTileTopEdge_mem_edgeSet w k⟩) :
    (snakeReverseFaceTwist w d k D hB hT).mult
        ⟨snakeTileTopEdge w k, snakeTileTopEdge_mem_edgeSet w k⟩ =
      D.mult ⟨snakeTileTopEdge w k, snakeTileTopEdge_mem_edgeSet w k⟩ - 1 := by
  obtain ⟨_, _, hTL, hTR⟩ := snakeTileHorizontal_ne_vertical w k
  rw [snakeReverseFaceTwist_def]; simp [hTL, hTR]

/-- Off the four boundary edges of tile $T_k$, a reverse face twist leaves edge multiplicities
unchanged. -/
theorem snakeReverseFaceTwist_mult_of_ne (k : Fin (w.length + 1))
    (D : (snakeGraph w).MixedDimerCover d)
    (hB : 1 ≤ D.mult ⟨snakeTileBottomEdge w k, snakeTileBottomEdge_mem_edgeSet w k⟩)
    (hT : 1 ≤ D.mult ⟨snakeTileTopEdge w k, snakeTileTopEdge_mem_edgeSet w k⟩)
    (e : (snakeGraph w).edgeSet)
    (hB' : (e : Sym2 (snakeVertices w)) ≠ snakeTileBottomEdge w k)
    (hT' : (e : Sym2 (snakeVertices w)) ≠ snakeTileTopEdge w k)
    (hL' : (e : Sym2 (snakeVertices w)) ≠ snakeTileLeftEdge w k)
    (hR' : (e : Sym2 (snakeVertices w)) ≠ snakeTileRightEdge w k) :
    (snakeReverseFaceTwist w d k D hB hT).mult e = D.mult e := by
  rw [snakeReverseFaceTwist_def]; simp [hB', hT', hL', hR']

/-- A single positive bipartite face-twist step `D₁ ⋖ D₂` on `(snakeGraph w).MixedDimerCover d`
with global orientation `orient : Bool`: on tile $T_k$, when
`xor orient (decide (Odd k.val)) = true`
it replaces vertical dimers `(left, right)` by horizontal dimers `(bottom, top)` via
`snakeFaceTwist`, and when `xor orient (decide (Odd k.val)) = false` it replaces horizontal dimers
`(bottom, top)` by vertical dimers `(left, right)` via `snakeReverseFaceTwist`. -/
def snakeBipartiteFaceTwistStep (orient : Bool)
    (D₁ D₂ : (snakeGraph w).MixedDimerCover d) : Prop :=
  ∃ k : Fin (w.length + 1),
    if xor orient (decide (Odd k.val)) then
      ∃ (hL : 1 ≤ D₁.mult ⟨snakeTileLeftEdge w k, snakeTileLeftEdge_mem_edgeSet w k⟩)
        (hR : 1 ≤ D₁.mult ⟨snakeTileRightEdge w k, snakeTileRightEdge_mem_edgeSet w k⟩),
        D₂ = snakeFaceTwist w d k D₁ hL hR
    else
      ∃ (hB : 1 ≤ D₁.mult ⟨snakeTileBottomEdge w k, snakeTileBottomEdge_mem_edgeSet w k⟩)
        (hT : 1 ≤ D₁.mult ⟨snakeTileTopEdge w k, snakeTileTopEdge_mem_edgeSet w k⟩),
        D₂ = snakeReverseFaceTwist w d k D₁ hB hT

/-- Definitional unfolding of `Combinatorics.Grid.snakeBipartiteFaceTwistStep`. -/
theorem snakeBipartiteFaceTwistStep_def (orient : Bool)
    (D₁ D₂ : (snakeGraph w).MixedDimerCover d) :
    snakeBipartiteFaceTwistStep w d orient D₁ D₂ ↔
      ∃ k : Fin (w.length + 1),
        if xor orient (decide (Odd k.val)) then
          ∃ (hL : 1 ≤ D₁.mult ⟨snakeTileLeftEdge w k, snakeTileLeftEdge_mem_edgeSet w k⟩)
            (hR : 1 ≤ D₁.mult ⟨snakeTileRightEdge w k, snakeTileRightEdge_mem_edgeSet w k⟩),
            D₂ = snakeFaceTwist w d k D₁ hL hR
        else
          ∃ (hB : 1 ≤ D₁.mult ⟨snakeTileBottomEdge w k, snakeTileBottomEdge_mem_edgeSet w k⟩)
            (hT : 1 ≤ D₁.mult ⟨snakeTileTopEdge w k, snakeTileTopEdge_mem_edgeSet w k⟩),
            D₂ = snakeReverseFaceTwist w d k D₁ hB hT := Iff.rfl

private def bipartiteEdgeWeight (orient : Bool) (e : (snakeGraph w).edgeSet) : ℤ :=
  (if orient then (1 : ℤ) else -1) *
    Sym2.lift ⟨fun u v : snakeVertices w ↦
      if u.1.2 = v.1.2 then
        if Even (min u.1.1 v.1.1 + u.1.2) then -u.1.2 else u.1.2
      else 0,
      fun u v ↦ by
        dsimp only
        by_cases h : u.1.2 = v.1.2
        · rw [ite_eq_left h, ite_eq_left h.symm, h, min_comm u.1.1 v.1.1]
        · rw [ite_eq_right h, ite_eq_right (fun h' ↦ h h'.symm)]⟩ e.1

private lemma bipartiteEdgeWeight_left (orient : Bool) (k : Fin (w.length + 1)) :
    bipartiteEdgeWeight w orient (bTileLeft w k) = 0 := by
  change (if orient then (1 : ℤ) else -1) * (Sym2.lift _ (snakeTileLeftEdge w k)) = 0
  rw [snakeTileLeftEdge_def, Sym2.lift_mk]
  dsimp only
  have hne : (snakeTileBL w k).1.2 ≠ (snakeTileTL w k).1.2 := by
    rw [snakeTileBL_val, snakeTileTL_val]; omega
  rw [ite_eq_right hne, mul_zero]

private lemma bipartiteEdgeWeight_right (orient : Bool) (k : Fin (w.length + 1)) :
    bipartiteEdgeWeight w orient (bTileRight w k) = 0 := by
  change (if orient then (1 : ℤ) else -1) * (Sym2.lift _ (snakeTileRightEdge w k)) = 0
  rw [snakeTileRightEdge_def, Sym2.lift_mk]
  dsimp only
  have hne : (snakeTileBR w k).1.2 ≠ (snakeTileTR w k).1.2 := by
    rw [snakeTileBR_val, snakeTileTR_val]; omega
  rw [ite_eq_right hne, mul_zero]

private lemma bipartiteEdgeWeight_bottom_add_top (orient : Bool) (k : Fin (w.length + 1)) :
    bipartiteEdgeWeight w orient (bTileBottom w k) +
      bipartiteEdgeWeight w orient (bTileTop w k) =
      (if orient then (1 : ℤ) else -1) * (if Odd k.val then -1 else 1) := by
  change (if orient then (1 : ℤ) else -1) * (Sym2.lift _ (snakeTileBottomEdge w k)) +
    (if orient then (1 : ℤ) else -1) * (Sym2.lift _ (snakeTileTopEdge w k)) = _
  rw [snakeTileBottomEdge_def, snakeTileTopEdge_def, Sym2.lift_mk, Sym2.lift_mk]
  dsimp only
  have hyB : (snakeTileBL w k).1.2 = (snakeTileBR w k).1.2 := by
    rw [snakeTileBL_val, snakeTileBR_val]
  have hyT : (snakeTileTL w k).1.2 = (snakeTileTR w k).1.2 := by
    rw [snakeTileTL_val, snakeTileTR_val]
  rw [ite_eq_left hyB, ite_eq_left hyT]
  rw [snakeTileBL_val, snakeTileBR_val, snakeTileTL_val, snakeTileTR_val]
  dsimp only
  have hmin : min (snakeTileOrigin w k).1 ((snakeTileOrigin w k).1 + 1) =
      (snakeTileOrigin w k).1 := by omega
  have hsum : (snakeTileOrigin w k).1 + (snakeTileOrigin w k).2 = (k.val : ℤ) :=
    fst_add_snd_snakeTileOrigin w k
  rw [hmin, hsum]
  have hsum1 : (snakeTileOrigin w k).1 + ((snakeTileOrigin w k).2 + 1) = (k.val : ℤ) + 1 := by
    omega
  rw [hsum1]
  rcases Nat.even_or_odd k.val with ⟨r, hr⟩ | ⟨r, hr⟩
  · have hnotOdd : ¬ Odd k.val := Nat.not_odd_iff_even.mpr ⟨r, hr⟩
    have hev0 : Even (k.val : ℤ) := ⟨(r : ℤ), by omega⟩
    have hnotEv1 : ¬ Even ((k.val : ℤ) + 1) := fun ⟨s, hs⟩ ↦ by omega
    rw [ite_eq_left hev0, ite_eq_right hnotEv1, ite_eq_right hnotOdd]
    ring
  · have hodd : Odd k.val := ⟨r, hr⟩
    have hnotEv0 : ¬ Even (k.val : ℤ) := fun ⟨s, hs⟩ ↦ by omega
    have hev1 : Even ((k.val : ℤ) + 1) := ⟨(r : ℤ) + 1, by omega⟩
    rw [ite_eq_right hnotEv0, ite_eq_left hev1, ite_eq_left hodd]
    ring

private noncomputable def bipartitePotential (orient : Bool)
    (D : (snakeGraph w).MixedDimerCover d) : ℤ :=
  ∑ e : (snakeGraph w).edgeSet, bipartiteEdgeWeight w orient e * (D.mult e : ℤ)

private lemma bipartitePotential_snakeFaceTwist (orient : Bool) (k : Fin (w.length + 1))
    (hk : xor orient (decide (Odd k.val)) = true)
    (D : (snakeGraph w).MixedDimerCover d)
    (hL : 1 ≤ D.mult ⟨snakeTileLeftEdge w k, snakeTileLeftEdge_mem_edgeSet w k⟩)
    (hR : 1 ≤ D.mult ⟨snakeTileRightEdge w k, snakeTileRightEdge_mem_edgeSet w k⟩) :
    bipartitePotential w d orient (snakeFaceTwist w d k D hL hR) =
      bipartitePotential w d orient D + 1 := by
  classical
  obtain ⟨hBT, _, _, _, _, _⟩ := bTileEdges_pairwise_ne w k
  let eB := bTileBottom w k
  let eT := bTileTop w k
  let eL := bTileLeft w k
  let eR := bTileRight w k
  let D' := snakeFaceTwist w d k D hL hR
  have hrest : ∀ e : (snakeGraph w).edgeSet,
      e ≠ eB → e ≠ eT →
      bipartiteEdgeWeight w orient e * (D'.mult e : ℤ) =
        bipartiteEdgeWeight w orient e * (D.mult e : ℤ) := fun e heB heT ↦ by
    by_cases heL : e = eL
    · subst heL
      change bipartiteEdgeWeight w orient (bTileLeft w k) * _ =
        bipartiteEdgeWeight w orient (bTileLeft w k) * _
      rw [bipartiteEdgeWeight_left, zero_mul, zero_mul]
    · by_cases heR : e = eR
      · subst heR
        change bipartiteEdgeWeight w orient (bTileRight w k) * _ =
          bipartiteEdgeWeight w orient (bTileRight w k) * _
        rw [bipartiteEdgeWeight_right, zero_mul, zero_mul]
      · have hB' : (e : Sym2 (snakeVertices w)) ≠ snakeTileBottomEdge w k :=
          fun h ↦ heB (Subtype.ext h)
        have hT' : (e : Sym2 (snakeVertices w)) ≠ snakeTileTopEdge w k :=
          fun h ↦ heT (Subtype.ext h)
        have hL' : (e : Sym2 (snakeVertices w)) ≠ snakeTileLeftEdge w k :=
          fun h ↦ heL (Subtype.ext h)
        have hR' : (e : Sym2 (snakeVertices w)) ≠ snakeTileRightEdge w k :=
          fun h ↦ heR (Subtype.ext h)
        rw [snakeFaceTwist_mult_of_ne w d k D hL hR e hB' hT' hL' hR']
  change (∑ e : (snakeGraph w).edgeSet, bipartiteEdgeWeight w orient e * (D'.mult e : ℤ)) =
    (∑ e : (snakeGraph w).edgeSet, bipartiteEdgeWeight w orient e * (D.mult e : ℤ)) + 1
  rw [← Finset.add_sum_erase Finset.univ
        (fun e ↦ bipartiteEdgeWeight w orient e * (D'.mult e : ℤ)) (Finset.mem_univ eB),
      ← Finset.add_sum_erase (Finset.univ.erase eB)
        (fun e ↦ bipartiteEdgeWeight w orient e * (D'.mult e : ℤ))
        (Finset.mem_erase.mpr ⟨hBT.symm, Finset.mem_univ eT⟩),
      ← Finset.add_sum_erase Finset.univ
        (fun e ↦ bipartiteEdgeWeight w orient e * (D.mult e : ℤ)) (Finset.mem_univ eB),
      ← Finset.add_sum_erase (Finset.univ.erase eB)
        (fun e ↦ bipartiteEdgeWeight w orient e * (D.mult e : ℤ))
        (Finset.mem_erase.mpr ⟨hBT.symm, Finset.mem_univ eT⟩)]
  have hsum_eq :
      ∑ e ∈ (Finset.univ.erase eB).erase eT,
        bipartiteEdgeWeight w orient e * (D'.mult e : ℤ) =
      ∑ e ∈ (Finset.univ.erase eB).erase eT,
        bipartiteEdgeWeight w orient e * (D.mult e : ℤ) :=
    Finset.sum_congr rfl fun e he ↦
      hrest e (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase he)) (Finset.ne_of_mem_erase he)
  have hB_mult : (D'.mult eB : ℤ) = (D.mult eB : ℤ) + 1 := by
    exact_mod_cast snakeFaceTwist_mult_bottom w d k D hL hR
  have hT_mult : (D'.mult eT : ℤ) = (D.mult eT : ℤ) + 1 := by
    exact_mod_cast snakeFaceTwist_mult_top w d k D hL hR
  have hBT_sum : bipartiteEdgeWeight w orient eB + bipartiteEdgeWeight w orient eT = 1 := by
    have h1 := bipartiteEdgeWeight_bottom_add_top w orient k
    have h2 : (if orient then (1 : ℤ) else -1) * (if Odd k.val then -1 else 1) = 1 := by
      cases orient <;> by_cases hodd : Odd k.val <;> simp_all
    exact h1.trans h2
  change bipartiteEdgeWeight w orient eB * (D'.mult eB : ℤ) +
      (bipartiteEdgeWeight w orient eT * (D'.mult eT : ℤ) +
        ∑ e ∈ (Finset.univ.erase eB).erase eT,
          bipartiteEdgeWeight w orient e * (D'.mult e : ℤ)) =
    bipartiteEdgeWeight w orient eB * (D.mult eB : ℤ) +
      (bipartiteEdgeWeight w orient eT * (D.mult eT : ℤ) +
        ∑ e ∈ (Finset.univ.erase eB).erase eT,
          bipartiteEdgeWeight w orient e * (D.mult e : ℤ)) + 1
  rw [hsum_eq, hB_mult, hT_mult, mul_add, mul_one, mul_add, mul_one]
  omega

private lemma bipartitePotential_snakeReverseFaceTwist (orient : Bool) (k : Fin (w.length + 1))
    (hk : xor orient (decide (Odd k.val)) = false)
    (D : (snakeGraph w).MixedDimerCover d)
    (hB : 1 ≤ D.mult ⟨snakeTileBottomEdge w k, snakeTileBottomEdge_mem_edgeSet w k⟩)
    (hT : 1 ≤ D.mult ⟨snakeTileTopEdge w k, snakeTileTopEdge_mem_edgeSet w k⟩) :
    bipartitePotential w d orient (snakeReverseFaceTwist w d k D hB hT) =
      bipartitePotential w d orient D + 1 := by
  classical
  obtain ⟨hBT, _, _, _, _, _⟩ := bTileEdges_pairwise_ne w k
  let eB := bTileBottom w k
  let eT := bTileTop w k
  let eL := bTileLeft w k
  let eR := bTileRight w k
  let D' := snakeReverseFaceTwist w d k D hB hT
  have hrest : ∀ e : (snakeGraph w).edgeSet,
      e ≠ eB → e ≠ eT →
      bipartiteEdgeWeight w orient e * (D'.mult e : ℤ) =
        bipartiteEdgeWeight w orient e * (D.mult e : ℤ) := fun e heB heT ↦ by
    by_cases heL : e = eL
    · subst heL
      change bipartiteEdgeWeight w orient (bTileLeft w k) * _ =
        bipartiteEdgeWeight w orient (bTileLeft w k) * _
      rw [bipartiteEdgeWeight_left, zero_mul, zero_mul]
    · by_cases heR : e = eR
      · subst heR
        change bipartiteEdgeWeight w orient (bTileRight w k) * _ =
          bipartiteEdgeWeight w orient (bTileRight w k) * _
        rw [bipartiteEdgeWeight_right, zero_mul, zero_mul]
      · have hB' : (e : Sym2 (snakeVertices w)) ≠ snakeTileBottomEdge w k :=
          fun h ↦ heB (Subtype.ext h)
        have hT' : (e : Sym2 (snakeVertices w)) ≠ snakeTileTopEdge w k :=
          fun h ↦ heT (Subtype.ext h)
        have hL' : (e : Sym2 (snakeVertices w)) ≠ snakeTileLeftEdge w k :=
          fun h ↦ heL (Subtype.ext h)
        have hR' : (e : Sym2 (snakeVertices w)) ≠ snakeTileRightEdge w k :=
          fun h ↦ heR (Subtype.ext h)
        rw [snakeReverseFaceTwist_mult_of_ne w d k D hB hT e hB' hT' hL' hR']
  change (∑ e : (snakeGraph w).edgeSet, bipartiteEdgeWeight w orient e * (D'.mult e : ℤ)) =
    (∑ e : (snakeGraph w).edgeSet, bipartiteEdgeWeight w orient e * (D.mult e : ℤ)) + 1
  rw [← Finset.add_sum_erase Finset.univ
        (fun e ↦ bipartiteEdgeWeight w orient e * (D'.mult e : ℤ)) (Finset.mem_univ eB),
      ← Finset.add_sum_erase (Finset.univ.erase eB)
        (fun e ↦ bipartiteEdgeWeight w orient e * (D'.mult e : ℤ))
        (Finset.mem_erase.mpr ⟨hBT.symm, Finset.mem_univ eT⟩),
      ← Finset.add_sum_erase Finset.univ
        (fun e ↦ bipartiteEdgeWeight w orient e * (D.mult e : ℤ)) (Finset.mem_univ eB),
      ← Finset.add_sum_erase (Finset.univ.erase eB)
        (fun e ↦ bipartiteEdgeWeight w orient e * (D.mult e : ℤ))
        (Finset.mem_erase.mpr ⟨hBT.symm, Finset.mem_univ eT⟩)]
  have hsum_eq :
      ∑ e ∈ (Finset.univ.erase eB).erase eT,
        bipartiteEdgeWeight w orient e * (D'.mult e : ℤ) =
      ∑ e ∈ (Finset.univ.erase eB).erase eT,
        bipartiteEdgeWeight w orient e * (D.mult e : ℤ) :=
    Finset.sum_congr rfl fun e he ↦
      hrest e (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase he)) (Finset.ne_of_mem_erase he)
  have hB_nat : D'.mult eB = D.mult eB - 1 := snakeReverseFaceTwist_mult_bottom w d k D hB hT
  have hT_nat : D'.mult eT = D.mult eT - 1 := snakeReverseFaceTwist_mult_top w d k D hB hT
  have hB_le : 1 ≤ D.mult eB := hB
  have hT_le : 1 ≤ D.mult eT := hT
  have hB_mult : (D'.mult eB : ℤ) = (D.mult eB : ℤ) - 1 := by omega
  have hT_mult : (D'.mult eT : ℤ) = (D.mult eT : ℤ) - 1 := by omega
  have hBT_sum : bipartiteEdgeWeight w orient eB + bipartiteEdgeWeight w orient eT = -1 := by
    have h1 := bipartiteEdgeWeight_bottom_add_top w orient k
    have h2 : (if orient then (1 : ℤ) else -1) * (if Odd k.val then -1 else 1) = -1 := by
      cases orient <;> by_cases hodd : Odd k.val <;> simp_all
    exact h1.trans h2
  change bipartiteEdgeWeight w orient eB * (D'.mult eB : ℤ) +
      (bipartiteEdgeWeight w orient eT * (D'.mult eT : ℤ) +
        ∑ e ∈ (Finset.univ.erase eB).erase eT,
          bipartiteEdgeWeight w orient e * (D'.mult e : ℤ)) =
    bipartiteEdgeWeight w orient eB * (D.mult eB : ℤ) +
      (bipartiteEdgeWeight w orient eT * (D.mult eT : ℤ) +
        ∑ e ∈ (Finset.univ.erase eB).erase eT,
          bipartiteEdgeWeight w orient e * (D.mult e : ℤ)) + 1
  rw [hsum_eq, hB_mult, hT_mult, mul_sub, mul_one, mul_sub, mul_one]
  omega

private lemma snakeBipartiteFaceTwistStep_potential_add_one (orient : Bool)
    {D₁ D₂ : (snakeGraph w).MixedDimerCover d}
    (h : snakeBipartiteFaceTwistStep w d orient D₁ D₂) :
    bipartitePotential w d orient D₂ = bipartitePotential w d orient D₁ + 1 := by
  obtain ⟨k, hk⟩ := h
  cases hdir : xor orient (decide (Odd k.val))
  · rw [ite_eq_right (by simp [hdir])] at hk
    obtain ⟨hB, hT, rfl⟩ := hk
    exact bipartitePotential_snakeReverseFaceTwist w d orient k hdir D₁ hB hT
  · rw [ite_eq_left hdir] at hk
    obtain ⟨hL, hR, rfl⟩ := hk
    exact bipartitePotential_snakeFaceTwist w d orient k hdir D₁ hL hR

/-- The alternating bipartite face-twist partial order `D₁ ≤ D₂` on
`(snakeGraph w).MixedDimerCover d` with orientation `orient : Bool`. -/
def snakeBipartiteFaceTwistLE (orient : Bool)
    (D₁ D₂ : (snakeGraph w).MixedDimerCover d) : Prop :=
  Relation.ReflTransGen (snakeBipartiteFaceTwistStep w d orient) D₁ D₂

/-- Definitional unfolding of `Combinatorics.Grid.snakeBipartiteFaceTwistLE`. -/
theorem snakeBipartiteFaceTwistLE_def (orient : Bool)
    (D₁ D₂ : (snakeGraph w).MixedDimerCover d) :
    snakeBipartiteFaceTwistLE w d orient D₁ D₂ ↔
      Relation.ReflTransGen (snakeBipartiteFaceTwistStep w d orient) D₁ D₂ := Iff.rfl

/-- Reflexivity of `Combinatorics.Grid.snakeBipartiteFaceTwistLE`. -/
theorem snakeBipartiteFaceTwistLE_refl (orient : Bool)
    (D : (snakeGraph w).MixedDimerCover d) :
    snakeBipartiteFaceTwistLE w d orient D D :=
  Relation.ReflTransGen.refl

/-- Transitivity of `Combinatorics.Grid.snakeBipartiteFaceTwistLE`. -/
theorem snakeBipartiteFaceTwistLE.trans (orient : Bool)
    {D₁ D₂ D₃ : (snakeGraph w).MixedDimerCover d}
    (h₁₂ : snakeBipartiteFaceTwistLE w d orient D₁ D₂)
    (h₂₃ : snakeBipartiteFaceTwistLE w d orient D₂ D₃) :
    snakeBipartiteFaceTwistLE w d orient D₁ D₃ :=
  Relation.ReflTransGen.trans h₁₂ h₂₃

private lemma snakeBipartiteFaceTwistLE_potential_le (orient : Bool)
    {D₁ D₂ : (snakeGraph w).MixedDimerCover d}
    (h : snakeBipartiteFaceTwistLE w d orient D₁ D₂) :
    bipartitePotential w d orient D₁ ≤ bipartitePotential w d orient D₂ ∧
      (D₁ ≠ D₂ → bipartitePotential w d orient D₁ + 1 ≤ bipartitePotential w d orient D₂) := by
  induction h with
  | refl => exact ⟨le_rfl, fun hne ↦ absurd rfl hne⟩
  | @tail b c _ hbc ih =>
    have hstep := snakeBipartiteFaceTwistStep_potential_add_one w d orient hbc
    exact ⟨by omega, fun _ ↦ by omega⟩

/-- Antisymmetry of `Combinatorics.Grid.snakeBipartiteFaceTwistLE`. -/
theorem snakeBipartiteFaceTwistLE.antisymm (orient : Bool)
    {D₁ D₂ : (snakeGraph w).MixedDimerCover d}
    (h₁₂ : snakeBipartiteFaceTwistLE w d orient D₁ D₂)
    (h₂₁ : snakeBipartiteFaceTwistLE w d orient D₂ D₁) :
    D₁ = D₂ := by
  by_contra hne
  have hA := (snakeBipartiteFaceTwistLE_potential_le w d orient h₁₂).2 hne
  have hB := (snakeBipartiteFaceTwistLE_potential_le w d orient h₂₁).1
  omega

/-- Bundled poset wrapper around `(snakeGraph w).MixedDimerCover d` equipped with the alternating
bipartite face-twist partial order `snakeBipartiteFaceTwistLE w d orient`. -/
@[ext]
structure SnakeBipartiteDimerPoset (w : List SnakeStep) (d : snakeVertices w → ℕ)
    (orient : Bool := false) where
  /-- Underlying mixed dimer cover of `snakeGraph w`. -/
  cover : (snakeGraph w).MixedDimerCover d

namespace SnakeBipartiteDimerPoset

/-- Canonical equivalence between `SnakeBipartiteDimerPoset w d orient` and
`(snakeGraph w).MixedDimerCover d`. -/
@[expose] def equiv (w : List SnakeStep) (d : snakeVertices w → ℕ) (orient : Bool := false) :
    SnakeBipartiteDimerPoset w d orient ≃ (snakeGraph w).MixedDimerCover d where
  toFun x := x.cover
  invFun D := ⟨D⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem equiv_apply (orient : Bool) (x : SnakeBipartiteDimerPoset w d orient) :
    equiv w d orient x = x.cover := rfl

@[simp]
theorem equiv_symm_apply (orient : Bool) (D : (snakeGraph w).MixedDimerCover d) :
    (equiv w d orient).symm D = ⟨D⟩ := rfl

noncomputable instance instFintype (w : List SnakeStep) (d : snakeVertices w → ℕ)
    (orient : Bool := false) : Fintype (SnakeBipartiteDimerPoset w d orient) :=
  Fintype.ofEquiv _ (equiv w d orient).symm

/-- Partial order instance on `SnakeBipartiteDimerPoset w d orient` given by
`snakeBipartiteFaceTwistLE w d orient`. -/
instance instPartialOrder (w : List SnakeStep) (d : snakeVertices w → ℕ)
    (orient : Bool := false) : PartialOrder (SnakeBipartiteDimerPoset w d orient) where
  le x y := snakeBipartiteFaceTwistLE w d orient x.cover y.cover
  le_refl x := snakeBipartiteFaceTwistLE_refl w d orient x.cover
  le_trans _ _ _ := snakeBipartiteFaceTwistLE.trans w d orient
  le_antisymm x y hxy hyx :=
    SnakeBipartiteDimerPoset.ext (snakeBipartiteFaceTwistLE.antisymm w d orient hxy hyx)

/-- Characterization of `≤` in `SnakeBipartiteDimerPoset w d orient`. -/
@[simp]
theorem le_iff {orient : Bool} {x y : SnakeBipartiteDimerPoset w d orient} :
    x ≤ y ↔ snakeBipartiteFaceTwistLE w d orient x.cover y.cover := Iff.rfl

/-- Every single positive bipartite face-twist step `snakeBipartiteFaceTwistStep w d orient x.cover
y.cover` is a covering relation `x ⋖ y` in `SnakeBipartiteDimerPoset w d orient`. -/
theorem covBy_of_snakeBipartiteFaceTwistStep {orient : Bool}
    {x y : SnakeBipartiteDimerPoset w d orient}
    (hxy : snakeBipartiteFaceTwistStep w d orient x.cover y.cover) : x ⋖ y := by
  refine ⟨⟨Relation.ReflTransGen.single hxy, fun hyx ↦ ?_⟩, fun z hxz hzy ↦ ?_⟩
  · have hne : x.cover ≠ y.cover := fun heq ↦ by
      have hstep := snakeBipartiteFaceTwistStep_potential_add_one w d orient hxy
      rw [heq] at hstep
      omega
    have h1 := (snakeBipartiteFaceTwistLE_potential_le w d orient
      (Relation.ReflTransGen.single hxy)).2 hne
    have h2 := (snakeBipartiteFaceTwistLE_potential_le w d orient hyx).1
    omega
  · have hxz_le : snakeBipartiteFaceTwistLE w d orient x.cover z.cover := hxz.1
    have hzy_le : snakeBipartiteFaceTwistLE w d orient z.cover y.cover := hzy.1
    have hne1 : x.cover ≠ z.cover := fun heq ↦ hxz.2 (by
      change snakeBipartiteFaceTwistLE w d orient z.cover x.cover
      rw [heq]; exact snakeBipartiteFaceTwistLE_refl w d orient z.cover)
    have hne2 : z.cover ≠ y.cover := fun heq ↦ hzy.2 (by
      change snakeBipartiteFaceTwistLE w d orient y.cover z.cover
      rw [heq]; exact snakeBipartiteFaceTwistLE_refl w d orient y.cover)
    have h1 := (snakeBipartiteFaceTwistLE_potential_le w d orient hxz_le).2 hne1
    have h2 := (snakeBipartiteFaceTwistLE_potential_le w d orient hzy_le).2 hne2
    have hstep := snakeBipartiteFaceTwistStep_potential_add_one w d orient hxy
    omega

end SnakeBipartiteDimerPoset

end BipartiteFaceTwist

section TwoTileWitness

private lemma mem_snakeVertices_single_right (v : ℤ × ℤ) :
    v ∈ snakeVertices ([SnakeStep.right] : List SnakeStep) ↔
      v = (0, 0) ∨ v = (1, 0) ∨ v = (0, 1) ∨ v = (1, 1) ∨ v = (2, 0) ∨ v = (2, 1) := by
  rw [mem_snakeVertices]
  constructor
  · rintro ⟨k, hk⟩
    fin_cases k
    · rw [mem_unitSquareVertices, snakeTileOrigin_def] at hk
      simp at hk
      tauto
    · rw [mem_unitSquareVertices, snakeTileOrigin_def] at hk
      simp at hk
      tauto
  · intro hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
    · refine ⟨0, ?_⟩; rw [mem_unitSquareVertices, snakeTileOrigin_zero]; tauto
    · refine ⟨0, ?_⟩; rw [mem_unitSquareVertices, snakeTileOrigin_zero]; tauto
    · refine ⟨0, ?_⟩; rw [mem_unitSquareVertices, snakeTileOrigin_zero]; tauto
    · refine ⟨0, ?_⟩; rw [mem_unitSquareVertices, snakeTileOrigin_zero]; tauto
    · refine ⟨1, ?_⟩
      have h1 : snakeTileOrigin [SnakeStep.right] 1 = (1, 0) := by
        rw [snakeTileOrigin_def]; decide
      rw [mem_unitSquareVertices, h1]; tauto
    · refine ⟨1, ?_⟩
      have h1 : snakeTileOrigin [SnakeStep.right] 1 = (1, 0) := by
        rw [snakeTileOrigin_def]; decide
      rw [mem_unitSquareVertices, h1]; tauto

private lemma edge_mem_single_right (e : (snakeGraph [SnakeStep.right]).edgeSet) :
    e = bTileLeft [SnakeStep.right] 0 ∨
    e = bTileBottom [SnakeStep.right] 0 ∨
    e = bTileTop [SnakeStep.right] 0 ∨
    e = bTileRight [SnakeStep.right] 0 ∨
    e = bTileBottom [SnakeStep.right] 1 ∨
    e = bTileTop [SnakeStep.right] 1 ∨
    e = bTileRight [SnakeStep.right] 1 := by
  rcases e with ⟨x, hx⟩
  induction x using Sym2.ind with
  | _ u v =>
    rw [SimpleGraph.mem_edgeSet, snakeGraph_adj_iff_exists_tile] at hx
    rcases hx with ⟨k, hk⟩
    fin_cases k
    · rcases hk with h | h | h | h <;> [right; right; left; right]
      · left; exact Subtype.ext h
      · right; left; exact Subtype.ext h
      · exact Subtype.ext h
      · right; right; left; exact Subtype.ext h
    · have hsh : snakeTileLeftEdge [SnakeStep.right] 1 =
          snakeTileRightEdge [SnakeStep.right] 0 :=
        (sharedEdge_right [SnakeStep.right] 0 rfl).symm
      rcases hk with h | h | h | h
      · right; right; right; right; left; exact Subtype.ext h
      · right; right; right; right; right; left; exact Subtype.ext h
      · right; right; right; left; exact Subtype.ext (h.trans hsh)
      · right; right; right; right; right; right; exact Subtype.ext h

private def twoTileInitMult (e : (snakeGraph [SnakeStep.right]).edgeSet) : ℕ :=
  if e = bTileLeft [SnakeStep.right] 0 ∨ e = bTileRight [SnakeStep.right] 1 then 1
  else if e = bTileBottom [SnakeStep.right] 1 ∨ e = bTileTop [SnakeStep.right] 1 then 2
  else 0

private lemma twoTile_edges_distinct :
    let w : List SnakeStep := [SnakeStep.right]
    let e₀ := bTileLeft w 0
    let e₁ := bTileBottom w 0
    let e₂ := bTileTop w 0
    let e₃ := bTileRight w 0
    let e₄ := bTileBottom w 1
    let e₅ := bTileTop w 1
    let e₆ := bTileRight w 1
    e₀ ≠ e₁ ∧ e₀ ≠ e₂ ∧ e₀ ≠ e₃ ∧ e₀ ≠ e₄ ∧ e₀ ≠ e₅ ∧ e₀ ≠ e₆ ∧
    e₁ ≠ e₂ ∧ e₁ ≠ e₃ ∧ e₁ ≠ e₄ ∧ e₁ ≠ e₅ ∧ e₁ ≠ e₆ ∧
    e₂ ≠ e₃ ∧ e₂ ≠ e₄ ∧ e₂ ≠ e₅ ∧ e₂ ≠ e₆ ∧
    e₃ ≠ e₄ ∧ e₃ ≠ e₅ ∧ e₃ ≠ e₆ ∧
    e₄ ≠ e₅ ∧ e₄ ≠ e₆ ∧ e₅ ≠ e₆ := by
  intro w e₀ e₁ e₂ e₃ e₄ e₅ e₆
  have h1_orig : snakeTileOrigin w 1 = (1, 0) := by rw [snakeTileOrigin_def]; decide
  have he₀ : (e₀ : Sym2 (snakeVertices w)).map Subtype.val = s((0, 0), (0, 1)) := by
    dsimp [e₀, bTileLeft]
    rw [snakeTileLeftEdge_def, Sym2.map_mk, snakeTileBL_val, snakeTileTL_val,
      snakeTileOrigin_zero]; norm_num
  have he₁ : (e₁ : Sym2 (snakeVertices w)).map Subtype.val = s((0, 0), (1, 0)) := by
    dsimp [e₁, bTileBottom]
    rw [snakeTileBottomEdge_def, Sym2.map_mk, snakeTileBL_val, snakeTileBR_val,
      snakeTileOrigin_zero]; norm_num
  have he₂ : (e₂ : Sym2 (snakeVertices w)).map Subtype.val = s((0, 1), (1, 1)) := by
    dsimp [e₂, bTileTop]
    rw [snakeTileTopEdge_def, Sym2.map_mk, snakeTileTL_val, snakeTileTR_val,
      snakeTileOrigin_zero]; norm_num
  have he₃ : (e₃ : Sym2 (snakeVertices w)).map Subtype.val = s((1, 0), (1, 1)) := by
    dsimp [e₃, bTileRight]
    rw [snakeTileRightEdge_def, Sym2.map_mk, snakeTileBR_val, snakeTileTR_val,
      snakeTileOrigin_zero]; norm_num
  have he₄ : (e₄ : Sym2 (snakeVertices w)).map Subtype.val = s((1, 0), (2, 0)) := by
    dsimp [e₄, bTileBottom]
    rw [snakeTileBottomEdge_def, Sym2.map_mk, snakeTileBL_val, snakeTileBR_val,
      h1_orig]; norm_num
  have he₅ : (e₅ : Sym2 (snakeVertices w)).map Subtype.val = s((1, 1), (2, 1)) := by
    dsimp [e₅, bTileTop]
    rw [snakeTileTopEdge_def, Sym2.map_mk, snakeTileTL_val, snakeTileTR_val,
      h1_orig]; norm_num
  have he₆ : (e₆ : Sym2 (snakeVertices w)).map Subtype.val = s((2, 0), (2, 1)) := by
    dsimp [e₆, bTileRight]
    rw [snakeTileRightEdge_def, Sym2.map_mk, snakeTileBR_val, snakeTileTR_val,
      h1_orig]; norm_num
  have hcoord : ∀ a b : (snakeGraph w).edgeSet,
      (a : Sym2 (snakeVertices w)).map Subtype.val ≠
        (b : Sym2 (snakeVertices w)).map Subtype.val → a ≠ b := fun a b h hab ↦
    h (congrArg (Sym2.map Subtype.val) (congrArg Subtype.val hab))
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    apply hcoord <;>
    simp only [he₀, he₁, he₂, he₃, he₄, he₅, he₆] <;>
    decide

/-- Concrete positive and negative witness on the two-tile straight snake graph `[SnakeStep.right]`
with standard column multiplicities `(1, 2)` and orientation `true`: the alternating bipartite
face twist at tile `1` maps the bottom cover `D₀` to `D₁` (`D₀ ⋖ D₁`), while `¬ (D₁ ≤ D₀)`. -/
theorem snakeBipartiteFaceTwistStep_twoTile_witness :
    let w : List SnakeStep := [SnakeStep.right]
    let d : snakeVertices w → ℕ := fun v ↦ (v.1.1 + 1).toNat
    ∃ D₀ D₁ : (snakeGraph w).MixedDimerCover d,
      snakeBipartiteFaceTwistStep w d true D₀ D₁ ∧
      ¬ snakeBipartiteFaceTwistLE w d true D₁ D₀ ∧
      (⟨D₀⟩ : SnakeBipartiteDimerPoset w d true) ⋖ ⟨D₁⟩ := by
  classical
  intro w d
  let e₀ := bTileLeft w 0
  let e₁ := bTileBottom w 0
  let e₂ := bTileTop w 0
  let e₃ := bTileRight w 0
  let e₄ := bTileBottom w 1
  let e₅ := bTileTop w 1
  let e₆ := bTileRight w 1
  obtain ⟨h01, h02, h03, h04, h05, h06, h12, h13, h14, h15, h16,
    h23, h24, h25, h26, h34, h35, h36, h45, h46, h56⟩ :=
    (twoTile_edges_distinct :
      e₀ ≠ e₁ ∧ e₀ ≠ e₂ ∧ e₀ ≠ e₃ ∧ e₀ ≠ e₄ ∧ e₀ ≠ e₅ ∧ e₀ ≠ e₆ ∧
      e₁ ≠ e₂ ∧ e₁ ≠ e₃ ∧ e₁ ≠ e₄ ∧ e₁ ≠ e₅ ∧ e₁ ≠ e₆ ∧
      e₂ ≠ e₃ ∧ e₂ ≠ e₄ ∧ e₂ ≠ e₅ ∧ e₂ ≠ e₆ ∧
      e₃ ≠ e₄ ∧ e₃ ≠ e₅ ∧ e₃ ≠ e₆ ∧
      e₄ ≠ e₅ ∧ e₄ ≠ e₆ ∧ e₅ ≠ e₆)
  have huniv : (Finset.univ : Finset (snakeGraph w).edgeSet) =
      {e₀, e₁, e₂, e₃, e₄, e₅, e₆} := by
    ext x
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact edge_mem_single_right x
  have hval : twoTileInitMult e₀ = 1 ∧ twoTileInitMult e₁ = 0 ∧ twoTileInitMult e₂ = 0 ∧
      twoTileInitMult e₃ = 0 ∧ twoTileInitMult e₄ = 2 ∧ twoTileInitMult e₅ = 2 ∧
      twoTileInitMult e₆ = 1 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact ite_eq_left (Or.inl rfl)
    · exact (ite_eq_right (by tauto)).trans (ite_eq_right (by tauto))
    · exact (ite_eq_right (by tauto)).trans (ite_eq_right (by tauto))
    · exact (ite_eq_right (by tauto)).trans (ite_eq_right (by tauto))
    · exact (ite_eq_right (by tauto)).trans (ite_eq_left (Or.inl rfl))
    · exact (ite_eq_right (by tauto)).trans (ite_eq_left (Or.inr rfl))
    · exact ite_eq_left (Or.inr rfl)
  obtain ⟨hv0, hv1, hv2, hv3, hv4, hv5, hv6⟩ := hval
  let D₀ : (snakeGraph w).MixedDimerCover d :=
    { mult := twoTileInitMult
      sum_incidence := fun v ↦ by
        rw [sum_incidence_eq_filter (snakeGraph w) twoTileInitMult v]
        rw [huniv]
        simp only [Finset.filter_insert, Finset.filter_singleton]
        have hmem := (mem_snakeVertices_single_right v.1).mp v.2
        have h0_mem : v ∈ (e₀ : Sym2 (snakeVertices w)) ↔ v.1 = (0, 0) ∨ v.1 = (0, 1) := by
          change v ∈ snakeTileLeftEdge w 0 ↔ _
          rw [snakeTileLeftEdge_def, Sym2.mem_iff, Subtype.ext_iff, Subtype.ext_iff,
            snakeTileBL_val, snakeTileTL_val, snakeTileOrigin_zero]; norm_num
        have h1_mem : v ∈ (e₁ : Sym2 (snakeVertices w)) ↔ v.1 = (0, 0) ∨ v.1 = (1, 0) := by
          change v ∈ snakeTileBottomEdge w 0 ↔ _
          rw [snakeTileBottomEdge_def, Sym2.mem_iff, Subtype.ext_iff, Subtype.ext_iff,
            snakeTileBL_val, snakeTileBR_val, snakeTileOrigin_zero]; norm_num
        have h2_mem : v ∈ (e₂ : Sym2 (snakeVertices w)) ↔ v.1 = (0, 1) ∨ v.1 = (1, 1) := by
          change v ∈ snakeTileTopEdge w 0 ↔ _
          rw [snakeTileTopEdge_def, Sym2.mem_iff, Subtype.ext_iff, Subtype.ext_iff,
            snakeTileTL_val, snakeTileTR_val, snakeTileOrigin_zero]; norm_num
        have h3_mem : v ∈ (e₃ : Sym2 (snakeVertices w)) ↔ v.1 = (1, 0) ∨ v.1 = (1, 1) := by
          change v ∈ snakeTileRightEdge w 0 ↔ _
          rw [snakeTileRightEdge_def, Sym2.mem_iff, Subtype.ext_iff, Subtype.ext_iff,
            snakeTileBR_val, snakeTileTR_val, snakeTileOrigin_zero]; norm_num
        have h1_orig : snakeTileOrigin w 1 = (1, 0) := by
          rw [snakeTileOrigin_def]; decide
        have h4_mem : v ∈ (e₄ : Sym2 (snakeVertices w)) ↔ v.1 = (1, 0) ∨ v.1 = (2, 0) := by
          change v ∈ snakeTileBottomEdge w 1 ↔ _
          rw [snakeTileBottomEdge_def, Sym2.mem_iff, Subtype.ext_iff, Subtype.ext_iff,
            snakeTileBL_val, snakeTileBR_val, h1_orig]; norm_num
        have h5_mem : v ∈ (e₅ : Sym2 (snakeVertices w)) ↔ v.1 = (1, 1) ∨ v.1 = (2, 1) := by
          change v ∈ snakeTileTopEdge w 1 ↔ _
          rw [snakeTileTopEdge_def, Sym2.mem_iff, Subtype.ext_iff, Subtype.ext_iff,
            snakeTileTL_val, snakeTileTR_val, h1_orig]; norm_num
        have h6_mem : v ∈ (e₆ : Sym2 (snakeVertices w)) ↔ v.1 = (2, 0) ∨ v.1 = (2, 1) := by
          change v ∈ snakeTileRightEdge w 1 ↔ _
          rw [snakeTileRightEdge_def, Sym2.mem_iff, Subtype.ext_iff, Subtype.ext_iff,
            snakeTileBR_val, snakeTileTR_val, h1_orig]; norm_num
        rcases hmem with hv | hv | hv | hv | hv | hv
        · have hp0 : v ∈ (e₀ : Sym2 (snakeVertices w)) := h0_mem.mpr (Or.inl hv)
          have hp1 : v ∈ (e₁ : Sym2 (snakeVertices w)) := h1_mem.mpr (Or.inl hv)
          have hn2 : v ∉ (e₂ : Sym2 (snakeVertices w)) := fun h ↦ by
            rcases h2_mem.mp h with h | h <;> rw [hv] at h <;> simp at h
          have hn3 : v ∉ (e₃ : Sym2 (snakeVertices w)) := fun h ↦ by
            rcases h3_mem.mp h with h | h <;> rw [hv] at h <;> simp at h
          have hn4 : v ∉ (e₄ : Sym2 (snakeVertices w)) := fun h ↦ by
            rcases h4_mem.mp h with h | h <;> rw [hv] at h <;> simp at h
          have hn5 : v ∉ (e₅ : Sym2 (snakeVertices w)) := fun h ↦ by
            rcases h5_mem.mp h with h | h <;> rw [hv] at h <;> simp at h
          have hn6 : v ∉ (e₆ : Sym2 (snakeVertices w)) := fun h ↦ by
            rcases h6_mem.mp h with h | h <;> rw [hv] at h <;> simp at h
          simp only [hp0, hp1, hn2, hn3, hn4, hn5, hn6, ↓reduceIte]
          change ∑ x ∈ ({e₀, e₁} : Finset _), twoTileInitMult x = d v
          rw [Finset.sum_pair h01, hv0, hv1]; dsimp [d]; rw [hv]; decide
        · have hn0 : v ∉ (e₀ : Sym2 (snakeVertices w)) := fun h ↦ by
            rcases h0_mem.mp h with h | h <;> rw [hv] at h <;> simp at h
          have hp1 : v ∈ (e₁ : Sym2 (snakeVertices w)) := h1_mem.mpr (Or.inr hv)
          have hn2 : v ∉ (e₂ : Sym2 (snakeVertices w)) := fun h ↦ by
            rcases h2_mem.mp h with h | h <;> rw [hv] at h <;> simp at h
          have hp3 : v ∈ (e₃ : Sym2 (snakeVertices w)) := h3_mem.mpr (Or.inl hv)
          have hp4 : v ∈ (e₄ : Sym2 (snakeVertices w)) := h4_mem.mpr (Or.inl hv)
          have hn5 : v ∉ (e₅ : Sym2 (snakeVertices w)) := fun h ↦ by
            rcases h5_mem.mp h with h | h <;> rw [hv] at h <;> simp at h
          have hn6 : v ∉ (e₆ : Sym2 (snakeVertices w)) := fun h ↦ by
            rcases h6_mem.mp h with h | h <;> rw [hv] at h <;> simp at h
          simp only [hn0, hp1, hn2, hp3, hp4, hn5, hn6, ↓reduceIte]
          change ∑ x ∈ ({e₁, e₃, e₄} : Finset _), twoTileInitMult x = d v
          have h1_not : e₁ ∉ ({e₃, e₄} : Finset (snakeGraph w).edgeSet) := fun h ↦ by
            simp only [Finset.mem_insert, Finset.mem_singleton] at h
            rcases h with h | h
            · exact h13 h
            · exact h14 h
          rw [Finset.sum_insert h1_not, Finset.sum_pair h34, hv1, hv3, hv4]
          dsimp [d]; rw [hv]; decide
        · have hp0 : v ∈ (e₀ : Sym2 (snakeVertices w)) := h0_mem.mpr (Or.inr hv)
          have hn1 : v ∉ (e₁ : Sym2 (snakeVertices w)) := fun h ↦ by
            rcases h1_mem.mp h with h | h <;> rw [hv] at h <;> simp at h
          have hp2 : v ∈ (e₂ : Sym2 (snakeVertices w)) := h2_mem.mpr (Or.inl hv)
          have hn3 : v ∉ (e₃ : Sym2 (snakeVertices w)) := fun h ↦ by
            rcases h3_mem.mp h with h | h <;> rw [hv] at h <;> simp at h
          have hn4 : v ∉ (e₄ : Sym2 (snakeVertices w)) := fun h ↦ by
            rcases h4_mem.mp h with h | h <;> rw [hv] at h <;> simp at h
          have hn5 : v ∉ (e₅ : Sym2 (snakeVertices w)) := fun h ↦ by
            rcases h5_mem.mp h with h | h <;> rw [hv] at h <;> simp at h
          have hn6 : v ∉ (e₆ : Sym2 (snakeVertices w)) := fun h ↦ by
            rcases h6_mem.mp h with h | h <;> rw [hv] at h <;> simp at h
          simp only [hp0, hn1, hp2, hn3, hn4, hn5, hn6, ↓reduceIte]
          change ∑ x ∈ ({e₀, e₂} : Finset _), twoTileInitMult x = d v
          rw [Finset.sum_pair h02, hv0, hv2]; dsimp [d]; rw [hv]; decide
        · have hn0 : v ∉ (e₀ : Sym2 (snakeVertices w)) := fun h ↦ by
            rcases h0_mem.mp h with h | h <;> rw [hv] at h <;> simp at h
          have hn1 : v ∉ (e₁ : Sym2 (snakeVertices w)) := fun h ↦ by
            rcases h1_mem.mp h with h | h <;> rw [hv] at h <;> simp at h
          have hp2 : v ∈ (e₂ : Sym2 (snakeVertices w)) := h2_mem.mpr (Or.inr hv)
          have hp3 : v ∈ (e₃ : Sym2 (snakeVertices w)) := h3_mem.mpr (Or.inr hv)
          have hn4 : v ∉ (e₄ : Sym2 (snakeVertices w)) := fun h ↦ by
            rcases h4_mem.mp h with h | h <;> rw [hv] at h <;> simp at h
          have hp5 : v ∈ (e₅ : Sym2 (snakeVertices w)) := h5_mem.mpr (Or.inl hv)
          have hn6 : v ∉ (e₆ : Sym2 (snakeVertices w)) := fun h ↦ by
            rcases h6_mem.mp h with h | h <;> rw [hv] at h <;> simp at h
          simp only [hn0, hn1, hp2, hp3, hn4, hp5, hn6, ↓reduceIte]
          change ∑ x ∈ ({e₂, e₃, e₅} : Finset _), twoTileInitMult x = d v
          have h2_not : e₂ ∉ ({e₃, e₅} : Finset (snakeGraph w).edgeSet) := fun h ↦ by
            simp only [Finset.mem_insert, Finset.mem_singleton] at h
            rcases h with h | h
            · exact h23 h
            · exact h25 h
          rw [Finset.sum_insert h2_not, Finset.sum_pair h35, hv2, hv3, hv5]
          dsimp [d]; rw [hv]; decide
        · have hn0 : v ∉ (e₀ : Sym2 (snakeVertices w)) := fun h ↦ by
            rcases h0_mem.mp h with h | h <;> rw [hv] at h <;> simp at h
          have hn1 : v ∉ (e₁ : Sym2 (snakeVertices w)) := fun h ↦ by
            rcases h1_mem.mp h with h | h <;> rw [hv] at h <;> simp at h
          have hn2 : v ∉ (e₂ : Sym2 (snakeVertices w)) := fun h ↦ by
            rcases h2_mem.mp h with h | h <;> rw [hv] at h <;> simp at h
          have hn3 : v ∉ (e₃ : Sym2 (snakeVertices w)) := fun h ↦ by
            rcases h3_mem.mp h with h | h <;> rw [hv] at h <;> simp at h
          have hp4 : v ∈ (e₄ : Sym2 (snakeVertices w)) := h4_mem.mpr (Or.inr hv)
          have hn5 : v ∉ (e₅ : Sym2 (snakeVertices w)) := fun h ↦ by
            rcases h5_mem.mp h with h | h <;> rw [hv] at h <;> simp at h
          have hp6 : v ∈ (e₆ : Sym2 (snakeVertices w)) := h6_mem.mpr (Or.inl hv)
          simp only [hn0, hn1, hn2, hn3, hp4, hn5, hp6, ↓reduceIte]
          change ∑ x ∈ ({e₄, e₆} : Finset _), twoTileInitMult x = d v
          rw [Finset.sum_pair h46, hv4, hv6]; dsimp [d]; rw [hv]; decide
        · have hn0 : v ∉ (e₀ : Sym2 (snakeVertices w)) := fun h ↦ by
            rcases h0_mem.mp h with h | h <;> rw [hv] at h <;> simp at h
          have hn1 : v ∉ (e₁ : Sym2 (snakeVertices w)) := fun h ↦ by
            rcases h1_mem.mp h with h | h <;> rw [hv] at h <;> simp at h
          have hn2 : v ∉ (e₂ : Sym2 (snakeVertices w)) := fun h ↦ by
            rcases h2_mem.mp h with h | h <;> rw [hv] at h <;> simp at h
          have hn3 : v ∉ (e₃ : Sym2 (snakeVertices w)) := fun h ↦ by
            rcases h3_mem.mp h with h | h <;> rw [hv] at h <;> simp at h
          have hn4 : v ∉ (e₄ : Sym2 (snakeVertices w)) := fun h ↦ by
            rcases h4_mem.mp h with h | h <;> rw [hv] at h <;> simp at h
          have hp5 : v ∈ (e₅ : Sym2 (snakeVertices w)) := h5_mem.mpr (Or.inr hv)
          have hp6 : v ∈ (e₆ : Sym2 (snakeVertices w)) := h6_mem.mpr (Or.inr hv)
          simp only [hn0, hn1, hn2, hn3, hn4, hp5, hp6, ↓reduceIte]
          change ∑ x ∈ ({e₅, e₆} : Finset _), twoTileInitMult x = d v
          rw [Finset.sum_pair h56, hv5, hv6]; dsimp [d]; rw [hv]; decide }
  have hB : 1 ≤ D₀.mult ⟨snakeTileBottomEdge w 1, snakeTileBottomEdge_mem_edgeSet w 1⟩ := by
    change 1 ≤ twoTileInitMult e₄
    omega
  have hT : 1 ≤ D₀.mult ⟨snakeTileTopEdge w 1, snakeTileTopEdge_mem_edgeSet w 1⟩ := by
    change 1 ≤ twoTileInitMult e₅
    omega
  let D₁ := snakeReverseFaceTwist w d 1 D₀ hB hT
  have hstep : snakeBipartiteFaceTwistStep w d true D₀ D₁ := ⟨1, hB, hT, rfl⟩
  refine ⟨D₀, D₁, hstep, fun hback ↦ ?_,
    SnakeBipartiteDimerPoset.covBy_of_snakeBipartiteFaceTwistStep w d hstep⟩
  have hne : D₀ ≠ D₁ := fun heq ↦ by
    have hm := congrArg (fun D : (snakeGraph w).MixedDimerCover d ↦
      D.mult ⟨snakeTileBottomEdge w 1, snakeTileBottomEdge_mem_edgeSet w 1⟩) heq
    rw [snakeReverseFaceTwist_mult_bottom] at hm
    omega
  have h1 := (snakeBipartiteFaceTwistLE_potential_le w d true
    (Relation.ReflTransGen.single hstep)).2 hne
  have h2 := (snakeBipartiteFaceTwistLE_potential_le w d true hback).1
  omega

end TwoTileWitness

end Combinatorics.Grid
