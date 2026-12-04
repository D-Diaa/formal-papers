module

public import PaperLib.Combinatorics.Grid.SnakeGraph
public import PaperLib.Combinatorics.SimpleGraph.MixedDimer
public import Mathlib.Order.Cover

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Pi

/-!
# Face-Twist Partial Order on Mixed Dimer Covers of Snake Graphs

This module develops the face-twist partial order on mixed dimer covers `G.MixedDimerCover d` of a
planar snake graph `G = snakeGraph w`, using the canonical `SimpleGraph.MixedDimerCover` and
`Combinatorics.Grid.snakeGraph` carriers:

1. **Tile boundary edge distinctness**: Along tile $T_k$ (`k : Fin (w.length + 1)`), the four
   boundary edges (`snakeTileBottomEdge w k`, `snakeTileTopEdge w k`, `snakeTileLeftEdge w k`,
   `snakeTileRightEdge w k`) are pairwise distinct.
2. **Positive face twists**: Under the standard black/white parity coloring where `(1, 0)` (the
   bottom-right vertex of $T_0$) is black, the horizontal edges (`bottom` and `top`) are traversed
   black-to-white (even) and the vertical edges (`left` and `right`) are traversed white-to-black
   (odd) around tile $T_k$ counterclockwise. Whenever `D : (snakeGraph w).MixedDimerCover d`
   assigns positive multiplicity (`1 ≤ D.mult e`) to both vertical edges of tile $T_k$,
   `snakeFaceTwist w d k D hL hR` decreases both vertical edge multiplicities by `1`, increases both
   horizontal edge multiplicities by `1`, and leaves all other edge multiplicities unchanged,
   preserving every vertex incidence sum.
3. **Face-twist partial order**: `snakeFaceTwistStep w d D₁ D₂` holds when `D₂` is obtained from
   `D₁` by a single positive face twist at some tile $T_k$, and `snakeFaceTwistLE w d` is its
   reflexive-transitive closure `Relation.ReflTransGen`. We prove antisymmetry via a strictly
   increasing horizontal-edge multiplicity potential, equip the bundled carrier
   `SnakeMixedDimerPoset w d` with a `PartialOrder`, and prove positive and negative witnesses on
   the $1$-tile snake graph `snakeGraph []`.

All results are proved under standard Lean axioms.

## Main declarations

- `Combinatorics.Grid.snakeTileBottomEdge_ne_topEdge`,
  `Combinatorics.Grid.snakeTileLeftEdge_ne_rightEdge`,
  `Combinatorics.Grid.snakeTileHorizontal_ne_vertical`: pairwise distinctness of the four edges of
  tile $T_k$ in `Combinatorics.Grid.snakeGraph w`.
- `Combinatorics.Grid.snakeFaceTwist`, `Combinatorics.Grid.snakeFaceTwist_def`,
  `Combinatorics.Grid.snakeFaceTwist_mult_bottom`,
  `Combinatorics.Grid.snakeFaceTwist_mult_top`, `Combinatorics.Grid.snakeFaceTwist_mult_left`,
  `Combinatorics.Grid.snakeFaceTwist_mult_right`, `Combinatorics.Grid.snakeFaceTwist_mult_of_ne`:
  positive face-twist operator at tile $T_k$ and its exact edge-multiplicity unfolding lemmas.
- `Combinatorics.Grid.snakeFaceTwistStep`, `Combinatorics.Grid.snakeFaceTwistStep_def`,
  `Combinatorics.Grid.snakeFaceTwistLE`, `Combinatorics.Grid.snakeFaceTwistLE_def`,
  `Combinatorics.Grid.snakeFaceTwistLE_refl`, `Combinatorics.Grid.snakeFaceTwistLE.trans`,
  `Combinatorics.Grid.snakeFaceTwistLE.antisymm`: face-twist covering relation and partial order.
- `Combinatorics.Grid.SnakeMixedDimerPoset`,
  `Combinatorics.Grid.SnakeMixedDimerPoset.equiv`,
  `Combinatorics.Grid.SnakeMixedDimerPoset.instPartialOrder`,
  `Combinatorics.Grid.SnakeMixedDimerPoset.covBy_of_snakeFaceTwistStep`: bundled poset wrapper.
-/

public section

namespace Combinatorics.Grid

section TileEdges

variable (w : List SnakeStep) (k : Fin (w.length + 1))

private lemma snakeTileCorners_ne :
    snakeTileBL w k ≠ snakeTileBR w k ∧
    snakeTileBL w k ≠ snakeTileTL w k ∧
    snakeTileBL w k ≠ snakeTileTR w k ∧
    snakeTileBR w k ≠ snakeTileTL w k ∧
    snakeTileBR w k ≠ snakeTileTR w k ∧
    snakeTileTL w k ≠ snakeTileTR w k := by
  have hBL : (snakeTileBL w k : ℤ × ℤ) = snakeTileOrigin w k := snakeTileBL_val w k
  have hBR : (snakeTileBR w k : ℤ × ℤ) =
      ((snakeTileOrigin w k).1 + 1, (snakeTileOrigin w k).2) := snakeTileBR_val w k
  have hTL : (snakeTileTL w k : ℤ × ℤ) =
      ((snakeTileOrigin w k).1, (snakeTileOrigin w k).2 + 1) := snakeTileTL_val w k
  have hTR : (snakeTileTR w k : ℤ × ℤ) =
      ((snakeTileOrigin w k).1 + 1, (snakeTileOrigin w k).2 + 1) := snakeTileTR_val w k
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro h <;>
    have hp := congrArg (fun p : snakeVertices w ↦ (p : ℤ × ℤ)) h
  · rw [hBL, hBR] at hp; exact absurd (Prod.mk.inj hp).1 (by omega)
  · rw [hBL, hTL] at hp; exact absurd (Prod.mk.inj hp).2 (by omega)
  · rw [hBL, hTR] at hp; exact absurd (Prod.mk.inj hp).1 (by omega)
  · rw [hBR, hTL] at hp; exact absurd (Prod.mk.inj hp).1 (by omega)
  · rw [hBR, hTR] at hp; exact absurd (Prod.mk.inj hp).2 (by omega)
  · rw [hTL, hTR] at hp; exact absurd (Prod.mk.inj hp).1 (by omega)

/-- The bottom and top edges of tile $T_k$ are distinct. -/
theorem snakeTileBottomEdge_ne_topEdge :
    snakeTileBottomEdge w k ≠ snakeTileTopEdge w k := by
  rw [snakeTileBottomEdge_def, snakeTileTopEdge_def]
  intro h
  obtain ⟨_, hBL_TL, hBL_TR, _, _, _⟩ := snakeTileCorners_ne w k
  rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
  · exact hBL_TL h1
  · exact hBL_TR h1

/-- The left and right edges of tile $T_k$ are distinct. -/
theorem snakeTileLeftEdge_ne_rightEdge :
    snakeTileLeftEdge w k ≠ snakeTileRightEdge w k := by
  rw [snakeTileLeftEdge_def, snakeTileRightEdge_def]
  intro h
  obtain ⟨hBL_BR, _, hBL_TR, _, _, _⟩ := snakeTileCorners_ne w k
  rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
  · exact hBL_BR h1
  · exact hBL_TR h1

/-- Every horizontal edge of tile $T_k$ is distinct from every vertical edge of tile $T_k$. -/
theorem snakeTileHorizontal_ne_vertical :
    snakeTileBottomEdge w k ≠ snakeTileLeftEdge w k ∧
    snakeTileBottomEdge w k ≠ snakeTileRightEdge w k ∧
    snakeTileTopEdge w k ≠ snakeTileLeftEdge w k ∧
    snakeTileTopEdge w k ≠ snakeTileRightEdge w k := by
  rw [snakeTileBottomEdge_def, snakeTileTopEdge_def, snakeTileLeftEdge_def, snakeTileRightEdge_def]
  obtain ⟨hBL_BR, hBL_TL, hBL_TR, hBR_TL, hBR_TR, _⟩ := snakeTileCorners_ne w k
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro h <;> rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact hBR_TL h2
  · exact hBL_TL h1
  · exact hBL_BR h1
  · exact hBL_TR h1
  · exact hBL_TL h1.symm
  · exact hBL_TR h2.symm
  · exact hBR_TL h1.symm
  · exact hBR_TR h2.symm

end TileEdges

section FaceTwist

variable (w : List SnakeStep) (d : snakeVertices w → ℕ)

private def tileBottomEdgeSet (k : Fin (w.length + 1)) : (snakeGraph w).edgeSet :=
  ⟨snakeTileBottomEdge w k, snakeTileBottomEdge_mem_edgeSet w k⟩

private def tileTopEdgeSet (k : Fin (w.length + 1)) : (snakeGraph w).edgeSet :=
  ⟨snakeTileTopEdge w k, snakeTileTopEdge_mem_edgeSet w k⟩

private def tileLeftEdgeSet (k : Fin (w.length + 1)) : (snakeGraph w).edgeSet :=
  ⟨snakeTileLeftEdge w k, snakeTileLeftEdge_mem_edgeSet w k⟩

private def tileRightEdgeSet (k : Fin (w.length + 1)) : (snakeGraph w).edgeSet :=
  ⟨snakeTileRightEdge w k, snakeTileRightEdge_mem_edgeSet w k⟩

private lemma tileEdges_pairwise_ne (k : Fin (w.length + 1)) :
    tileBottomEdgeSet w k ≠ tileTopEdgeSet w k ∧
    tileBottomEdgeSet w k ≠ tileLeftEdgeSet w k ∧
    tileBottomEdgeSet w k ≠ tileRightEdgeSet w k ∧
    tileTopEdgeSet w k ≠ tileLeftEdgeSet w k ∧
    tileTopEdgeSet w k ≠ tileRightEdgeSet w k ∧
    tileLeftEdgeSet w k ≠ tileRightEdgeSet w k := by
  have hBT := snakeTileBottomEdge_ne_topEdge w k
  have hLR := snakeTileLeftEdge_ne_rightEdge w k
  obtain ⟨hBL, hBR, hTL, hTR⟩ := snakeTileHorizontal_ne_vertical w k
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro h <;> apply_fun Subtype.val at h <;> contradiction

private def twistMult (k : Fin (w.length + 1)) (m : (snakeGraph w).edgeSet → ℕ)
    (e : (snakeGraph w).edgeSet) : ℕ :=
  if e = tileBottomEdgeSet w k ∨ e = tileTopEdgeSet w k then m e + 1
  else if e = tileLeftEdgeSet w k ∨ e = tileRightEdgeSet w k then m e - 1
  else m e

private lemma sum_incidence_eq_sum_filter_mem {V : Type*} (G : SimpleGraph V)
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

private lemma twistMult_apply_bottom (k : Fin (w.length + 1))
    (m : (snakeGraph w).edgeSet → ℕ) :
    twistMult w k m (tileBottomEdgeSet w k) = m (tileBottomEdgeSet w k) + 1 :=
  ite_eq_left (Or.inl rfl)

private lemma twistMult_apply_top (k : Fin (w.length + 1))
    (m : (snakeGraph w).edgeSet → ℕ) :
    twistMult w k m (tileTopEdgeSet w k) = m (tileTopEdgeSet w k) + 1 :=
  ite_eq_left (Or.inr rfl)

private lemma twistMult_apply_left (k : Fin (w.length + 1))
    (m : (snakeGraph w).edgeSet → ℕ) :
    twistMult w k m (tileLeftEdgeSet w k) = m (tileLeftEdgeSet w k) - 1 := by
  obtain ⟨_, hBL, _, hTL, _, _⟩ := tileEdges_pairwise_ne w k
  have h1 : ¬ (tileLeftEdgeSet w k = tileBottomEdgeSet w k ∨
      tileLeftEdgeSet w k = tileTopEdgeSet w k) := by
    rintro (h | h)
    · exact hBL h.symm
    · exact hTL h.symm
  exact (ite_eq_right h1).trans (ite_eq_left (Or.inl rfl))

private lemma twistMult_apply_right (k : Fin (w.length + 1))
    (m : (snakeGraph w).edgeSet → ℕ) :
    twistMult w k m (tileRightEdgeSet w k) = m (tileRightEdgeSet w k) - 1 := by
  obtain ⟨_, _, hBR, _, hTR, _⟩ := tileEdges_pairwise_ne w k
  have h1 : ¬ (tileRightEdgeSet w k = tileBottomEdgeSet w k ∨
      tileRightEdgeSet w k = tileTopEdgeSet w k) := by
    rintro (h | h)
    · exact hBR h.symm
    · exact hTR h.symm
  exact (ite_eq_right h1).trans (ite_eq_left (Or.inr rfl))

private lemma twistMult_apply_other (k : Fin (w.length + 1))
    (m : (snakeGraph w).edgeSet → ℕ) {x : (snakeGraph w).edgeSet}
    (hxB : x ≠ tileBottomEdgeSet w k) (hxT : x ≠ tileTopEdgeSet w k)
    (hxL : x ≠ tileLeftEdgeSet w k) (hxR : x ≠ tileRightEdgeSet w k) :
    twistMult w k m x = m x := by
  have h1 : ¬ (x = tileBottomEdgeSet w k ∨ x = tileTopEdgeSet w k) := by tauto
  have h2 : ¬ (x = tileLeftEdgeSet w k ∨ x = tileRightEdgeSet w k) := by tauto
  exact (ite_eq_right h1).trans (ite_eq_right h2)

private lemma sum_incidence_twistMult (k : Fin (w.length + 1))
    (m : (snakeGraph w).edgeSet → ℕ)
    (hL : 1 ≤ m (tileLeftEdgeSet w k)) (hR : 1 ≤ m (tileRightEdgeSet w k))
    (v : snakeVertices w) :
    ∑ e : (snakeGraph w).incidenceSet v,
      twistMult w k m ⟨e.1, (snakeGraph w).incidenceSet_subset v e.2⟩ =
    ∑ e : (snakeGraph w).incidenceSet v,
      m ⟨e.1, (snakeGraph w).incidenceSet_subset v e.2⟩ := by
  classical
  obtain ⟨hBT, hBL, hBR, hTL, hTR, hLR⟩ := tileEdges_pairwise_ne w k
  let eB := tileBottomEdgeSet w k
  let eT := tileTopEdgeSet w k
  let eL := tileLeftEdgeSet w k
  let eR := tileRightEdgeSet w k
  rw [sum_incidence_eq_sum_filter_mem (snakeGraph w) (twistMult w k m) v,
      sum_incidence_eq_sum_filter_mem (snakeGraph w) m v]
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
  obtain ⟨hBL_BR, hBL_TL, hBL_TR, hBR_TL, hBR_TR, hTL_TR⟩ := snakeTileCorners_ne w k
  by_cases hvBL : v = snakeTileBL w k
  · subst hvBL
    have hBS : eB ∈ S := hB_mem.mpr (Or.inl rfl)
    have hLS : eL ∈ S := hL_mem.mpr (Or.inl rfl)
    have hTS : eT ∉ S := fun h ↦ by rcases hT_mem.mp h with h | h <;> contradiction
    have hRS : eR ∉ S := fun h ↦ by rcases hR_mem.mp h with h | h <;> contradiction
    rw [← Finset.add_sum_erase S (twistMult w k m) hBS,
        ← Finset.add_sum_erase (S.erase eB) (twistMult w k m)
          (Finset.mem_erase.mpr ⟨hBL.symm, hLS⟩),
        ← Finset.add_sum_erase S m hBS,
        ← Finset.add_sum_erase (S.erase eB) m (Finset.mem_erase.mpr ⟨hBL.symm, hLS⟩)]
    have hsum_rest : ∑ x ∈ (S.erase eB).erase eL, twistMult w k m x =
        ∑ x ∈ (S.erase eB).erase eL, m x := Finset.sum_congr rfl fun x hx ↦
      twistMult_apply_other w k m
        (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hx))
        (fun h ↦ by
          have hmem := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx)
          rw [h] at hmem; exact hTS hmem)
        (Finset.ne_of_mem_erase hx)
        (fun h ↦ by
          have hmem := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx)
          rw [h] at hmem; exact hRS hmem)
    rw [hsum_rest, twistMult_apply_bottom, twistMult_apply_left]
    change m eB + 1 + (m eL - 1 + ∑ x ∈ (S.erase eB).erase eL, m x) =
      m eB + (m eL + ∑ x ∈ (S.erase eB).erase eL, m x)
    have hmL : 1 ≤ m eL := hL
    omega
  · by_cases hvBR : v = snakeTileBR w k
    · subst hvBR
      have hBS : eB ∈ S := hB_mem.mpr (Or.inr rfl)
      have hRS : eR ∈ S := hR_mem.mpr (Or.inl rfl)
      have hTS : eT ∉ S := fun h ↦ by rcases hT_mem.mp h with h | h <;> contradiction
      have hLS : eL ∉ S := fun h ↦ by rcases hL_mem.mp h with h | h <;> contradiction
      rw [← Finset.add_sum_erase S (twistMult w k m) hBS,
          ← Finset.add_sum_erase (S.erase eB) (twistMult w k m)
            (Finset.mem_erase.mpr ⟨hBR.symm, hRS⟩),
          ← Finset.add_sum_erase S m hBS,
          ← Finset.add_sum_erase (S.erase eB) m (Finset.mem_erase.mpr ⟨hBR.symm, hRS⟩)]
      have hsum_rest : ∑ x ∈ (S.erase eB).erase eR, twistMult w k m x =
          ∑ x ∈ (S.erase eB).erase eR, m x := Finset.sum_congr rfl fun x hx ↦
        twistMult_apply_other w k m
          (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hx))
          (fun h ↦ by
            have hmem := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx)
            rw [h] at hmem; exact hTS hmem)
          (fun h ↦ by
            have hmem := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx)
            rw [h] at hmem; exact hLS hmem)
          (Finset.ne_of_mem_erase hx)
      rw [hsum_rest, twistMult_apply_bottom, twistMult_apply_right]
      change m eB + 1 + (m eR - 1 + ∑ x ∈ (S.erase eB).erase eR, m x) =
        m eB + (m eR + ∑ x ∈ (S.erase eB).erase eR, m x)
      have hmR : 1 ≤ m eR := hR
      omega
    · by_cases hvTL : v = snakeTileTL w k
      · subst hvTL
        have hTS : eT ∈ S := hT_mem.mpr (Or.inl rfl)
        have hLS : eL ∈ S := hL_mem.mpr (Or.inr rfl)
        have hBS : eB ∉ S := fun h ↦ by rcases hB_mem.mp h with h | h <;> contradiction
        have hRS : eR ∉ S := fun h ↦ by rcases hR_mem.mp h with h | h <;> contradiction
        rw [← Finset.add_sum_erase S (twistMult w k m) hTS,
            ← Finset.add_sum_erase (S.erase eT) (twistMult w k m)
              (Finset.mem_erase.mpr ⟨hTL.symm, hLS⟩),
            ← Finset.add_sum_erase S m hTS,
            ← Finset.add_sum_erase (S.erase eT) m (Finset.mem_erase.mpr ⟨hTL.symm, hLS⟩)]
        have hsum_rest : ∑ x ∈ (S.erase eT).erase eL, twistMult w k m x =
            ∑ x ∈ (S.erase eT).erase eL, m x := Finset.sum_congr rfl fun x hx ↦
          twistMult_apply_other w k m
            (fun h ↦ by
              have hmem := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx)
              rw [h] at hmem; exact hBS hmem)
            (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hx))
            (Finset.ne_of_mem_erase hx)
            (fun h ↦ by
              have hmem := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx)
              rw [h] at hmem; exact hRS hmem)
        rw [hsum_rest, twistMult_apply_top, twistMult_apply_left]
        change m eT + 1 + (m eL - 1 + ∑ x ∈ (S.erase eT).erase eL, m x) =
          m eT + (m eL + ∑ x ∈ (S.erase eT).erase eL, m x)
        have hmL : 1 ≤ m eL := hL
        omega
      · by_cases hvTR : v = snakeTileTR w k
        · subst hvTR
          have hTS : eT ∈ S := hT_mem.mpr (Or.inr rfl)
          have hRS : eR ∈ S := hR_mem.mpr (Or.inr rfl)
          have hBS : eB ∉ S := fun h ↦ by rcases hB_mem.mp h with h | h <;> contradiction
          have hLS : eL ∉ S := fun h ↦ by rcases hL_mem.mp h with h | h <;> contradiction
          rw [← Finset.add_sum_erase S (twistMult w k m) hTS,
              ← Finset.add_sum_erase (S.erase eT) (twistMult w k m)
                (Finset.mem_erase.mpr ⟨hTR.symm, hRS⟩),
              ← Finset.add_sum_erase S m hTS,
              ← Finset.add_sum_erase (S.erase eT) m (Finset.mem_erase.mpr ⟨hTR.symm, hRS⟩)]
          have hsum_rest : ∑ x ∈ (S.erase eT).erase eR, twistMult w k m x =
              ∑ x ∈ (S.erase eT).erase eR, m x := Finset.sum_congr rfl fun x hx ↦
            twistMult_apply_other w k m
              (fun h ↦ by
                have hmem := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx)
                rw [h] at hmem; exact hBS hmem)
              (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hx))
              (fun h ↦ by
                have hmem := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx)
                rw [h] at hmem; exact hLS hmem)
              (Finset.ne_of_mem_erase hx)
          rw [hsum_rest, twistMult_apply_top, twistMult_apply_right]
          change m eT + 1 + (m eR - 1 + ∑ x ∈ (S.erase eT).erase eR, m x) =
            m eT + (m eR + ∑ x ∈ (S.erase eT).erase eR, m x)
          have hmR : 1 ≤ m eR := hR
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
          exact twistMult_apply_other w k m hxB hxT hxL hxR

/-- Perform a positive face twist at tile $T_k$ on a mixed dimer cover `D` whose left and right
vertical edges on $T_k$ have positive multiplicity, increasing the bottom and top horizontal edge
multiplicities by `1` and decreasing the left and right vertical edge multiplicities by `1`. -/
def snakeFaceTwist (k : Fin (w.length + 1)) (D : (snakeGraph w).MixedDimerCover d)
    (hL : 1 ≤ D.mult ⟨snakeTileLeftEdge w k, snakeTileLeftEdge_mem_edgeSet w k⟩)
    (hR : 1 ≤ D.mult ⟨snakeTileRightEdge w k, snakeTileRightEdge_mem_edgeSet w k⟩) :
    (snakeGraph w).MixedDimerCover d where
  mult := twistMult w k D.mult
  sum_incidence v := (sum_incidence_twistMult w k D.mult hL hR v).trans (D.sum_incidence v)

/-- Definitional unfolding of `Combinatorics.Grid.snakeFaceTwist`. -/
theorem snakeFaceTwist_def (k : Fin (w.length + 1)) (D : (snakeGraph w).MixedDimerCover d)
    (hL : 1 ≤ D.mult ⟨snakeTileLeftEdge w k, snakeTileLeftEdge_mem_edgeSet w k⟩)
    (hR : 1 ≤ D.mult ⟨snakeTileRightEdge w k, snakeTileRightEdge_mem_edgeSet w k⟩) :
    (snakeFaceTwist w d k D hL hR).mult =
      fun (e : (snakeGraph w).edgeSet) ↦
        if (e : Sym2 (snakeVertices w)) = snakeTileBottomEdge w k ∨
            (e : Sym2 (snakeVertices w)) = snakeTileTopEdge w k then D.mult e + 1
        else if (e : Sym2 (snakeVertices w)) = snakeTileLeftEdge w k ∨
            (e : Sym2 (snakeVertices w)) = snakeTileRightEdge w k then D.mult e - 1
        else D.mult e := by
  ext e
  simp only [snakeFaceTwist, twistMult, tileBottomEdgeSet, tileTopEdgeSet, tileLeftEdgeSet,
    tileRightEdgeSet, Subtype.ext_iff]

/-- On the bottom horizontal edge of tile $T_k$, a positive face twist increases multiplicity
by `1`. -/
@[simp]
theorem snakeFaceTwist_mult_bottom (k : Fin (w.length + 1)) (D : (snakeGraph w).MixedDimerCover d)
    (hL : 1 ≤ D.mult ⟨snakeTileLeftEdge w k, snakeTileLeftEdge_mem_edgeSet w k⟩)
    (hR : 1 ≤ D.mult ⟨snakeTileRightEdge w k, snakeTileRightEdge_mem_edgeSet w k⟩) :
    (snakeFaceTwist w d k D hL hR).mult
        ⟨snakeTileBottomEdge w k, snakeTileBottomEdge_mem_edgeSet w k⟩ =
      D.mult ⟨snakeTileBottomEdge w k, snakeTileBottomEdge_mem_edgeSet w k⟩ + 1 := by
  rw [snakeFaceTwist_def]; simp

/-- On the top horizontal edge of tile $T_k$, a positive face twist increases multiplicity
by `1`. -/
@[simp]
theorem snakeFaceTwist_mult_top (k : Fin (w.length + 1)) (D : (snakeGraph w).MixedDimerCover d)
    (hL : 1 ≤ D.mult ⟨snakeTileLeftEdge w k, snakeTileLeftEdge_mem_edgeSet w k⟩)
    (hR : 1 ≤ D.mult ⟨snakeTileRightEdge w k, snakeTileRightEdge_mem_edgeSet w k⟩) :
    (snakeFaceTwist w d k D hL hR).mult
        ⟨snakeTileTopEdge w k, snakeTileTopEdge_mem_edgeSet w k⟩ =
      D.mult ⟨snakeTileTopEdge w k, snakeTileTopEdge_mem_edgeSet w k⟩ + 1 := by
  rw [snakeFaceTwist_def]; simp

/-- On the left vertical edge of tile $T_k$, a positive face twist decreases multiplicity
by `1`. -/
@[simp]
theorem snakeFaceTwist_mult_left (k : Fin (w.length + 1)) (D : (snakeGraph w).MixedDimerCover d)
    (hL : 1 ≤ D.mult ⟨snakeTileLeftEdge w k, snakeTileLeftEdge_mem_edgeSet w k⟩)
    (hR : 1 ≤ D.mult ⟨snakeTileRightEdge w k, snakeTileRightEdge_mem_edgeSet w k⟩) :
    (snakeFaceTwist w d k D hL hR).mult
        ⟨snakeTileLeftEdge w k, snakeTileLeftEdge_mem_edgeSet w k⟩ =
      D.mult ⟨snakeTileLeftEdge w k, snakeTileLeftEdge_mem_edgeSet w k⟩ - 1 := by
  obtain ⟨hBL, _, hTL, _⟩ := snakeTileHorizontal_ne_vertical w k
  rw [snakeFaceTwist_def]; simp [hBL.symm, hTL.symm]

/-- On the right vertical edge of tile $T_k$, a positive face twist decreases multiplicity
by `1`. -/
@[simp]
theorem snakeFaceTwist_mult_right (k : Fin (w.length + 1)) (D : (snakeGraph w).MixedDimerCover d)
    (hL : 1 ≤ D.mult ⟨snakeTileLeftEdge w k, snakeTileLeftEdge_mem_edgeSet w k⟩)
    (hR : 1 ≤ D.mult ⟨snakeTileRightEdge w k, snakeTileRightEdge_mem_edgeSet w k⟩) :
    (snakeFaceTwist w d k D hL hR).mult
        ⟨snakeTileRightEdge w k, snakeTileRightEdge_mem_edgeSet w k⟩ =
      D.mult ⟨snakeTileRightEdge w k, snakeTileRightEdge_mem_edgeSet w k⟩ - 1 := by
  obtain ⟨_, hBR, _, hTR⟩ := snakeTileHorizontal_ne_vertical w k
  rw [snakeFaceTwist_def]; simp [hBR.symm, hTR.symm]

/-- Off the four boundary edges of tile $T_k$, a positive face twist leaves edge multiplicities
unchanged. -/
theorem snakeFaceTwist_mult_of_ne (k : Fin (w.length + 1)) (D : (snakeGraph w).MixedDimerCover d)
    (hL : 1 ≤ D.mult ⟨snakeTileLeftEdge w k, snakeTileLeftEdge_mem_edgeSet w k⟩)
    (hR : 1 ≤ D.mult ⟨snakeTileRightEdge w k, snakeTileRightEdge_mem_edgeSet w k⟩)
    (e : (snakeGraph w).edgeSet)
    (hB : (e : Sym2 (snakeVertices w)) ≠ snakeTileBottomEdge w k)
    (hT : (e : Sym2 (snakeVertices w)) ≠ snakeTileTopEdge w k)
    (hL' : (e : Sym2 (snakeVertices w)) ≠ snakeTileLeftEdge w k)
    (hR' : (e : Sym2 (snakeVertices w)) ≠ snakeTileRightEdge w k) :
    (snakeFaceTwist w d k D hL hR).mult e = D.mult e := by
  rw [snakeFaceTwist_def]; simp [hB, hT, hL', hR']

/-- A single positive face-twist step `D₁ ⋖ D₂` between mixed dimer covers on `snakeGraph w`. -/
def snakeFaceTwistStep (D₁ D₂ : (snakeGraph w).MixedDimerCover d) : Prop :=
  ∃ (k : Fin (w.length + 1))
    (hL : 1 ≤ D₁.mult ⟨snakeTileLeftEdge w k, snakeTileLeftEdge_mem_edgeSet w k⟩)
    (hR : 1 ≤ D₁.mult ⟨snakeTileRightEdge w k, snakeTileRightEdge_mem_edgeSet w k⟩),
    D₂ = snakeFaceTwist w d k D₁ hL hR

/-- Definitional unfolding of `Combinatorics.Grid.snakeFaceTwistStep`. -/
theorem snakeFaceTwistStep_def (D₁ D₂ : (snakeGraph w).MixedDimerCover d) :
    snakeFaceTwistStep w d D₁ D₂ ↔
      ∃ (k : Fin (w.length + 1))
        (hL : 1 ≤ D₁.mult ⟨snakeTileLeftEdge w k, snakeTileLeftEdge_mem_edgeSet w k⟩)
        (hR : 1 ≤ D₁.mult ⟨snakeTileRightEdge w k, snakeTileRightEdge_mem_edgeSet w k⟩),
        D₂ = snakeFaceTwist w d k D₁ hL hR := Iff.rfl

private def edgeIsHorizontal (e : (snakeGraph w).edgeSet) : ℕ :=
  Sym2.lift ⟨fun u v : snakeVertices w ↦ if u.1.2 = v.1.2 then 1 else 0, fun u v ↦ by
    dsimp only
    by_cases h : u.1.2 = v.1.2
    · rw [ite_eq_left h, ite_eq_left h.symm]
    · rw [ite_eq_right h, ite_eq_right (fun h' ↦ h h'.symm)]⟩ e.1

private lemma edgeIsHorizontal_bottom (k : Fin (w.length + 1)) :
    edgeIsHorizontal w (tileBottomEdgeSet w k) = 1 := by
  dsimp only [edgeIsHorizontal, tileBottomEdgeSet]
  rw [snakeTileBottomEdge_def, Sym2.lift_mk]
  have heq : (snakeTileBL w k).1.2 = (snakeTileBR w k).1.2 := by
    rw [snakeTileBL_val, snakeTileBR_val]
  exact ite_eq_left heq

private lemma edgeIsHorizontal_top (k : Fin (w.length + 1)) :
    edgeIsHorizontal w (tileTopEdgeSet w k) = 1 := by
  dsimp only [edgeIsHorizontal, tileTopEdgeSet]
  rw [snakeTileTopEdge_def, Sym2.lift_mk]
  have heq : (snakeTileTL w k).1.2 = (snakeTileTR w k).1.2 := by
    rw [snakeTileTL_val, snakeTileTR_val]
  exact ite_eq_left heq

private lemma edgeIsHorizontal_left (k : Fin (w.length + 1)) :
    edgeIsHorizontal w (tileLeftEdgeSet w k) = 0 := by
  dsimp only [edgeIsHorizontal, tileLeftEdgeSet]
  rw [snakeTileLeftEdge_def, Sym2.lift_mk]
  have hne : (snakeTileBL w k).1.2 ≠ (snakeTileTL w k).1.2 := by
    rw [snakeTileBL_val, snakeTileTL_val]; omega
  exact ite_eq_right hne

private lemma edgeIsHorizontal_right (k : Fin (w.length + 1)) :
    edgeIsHorizontal w (tileRightEdgeSet w k) = 0 := by
  dsimp only [edgeIsHorizontal, tileRightEdgeSet]
  rw [snakeTileRightEdge_def, Sym2.lift_mk]
  have hne : (snakeTileBR w k).1.2 ≠ (snakeTileTR w k).1.2 := by
    rw [snakeTileBR_val, snakeTileTR_val]; omega
  exact ite_eq_right hne

private noncomputable def horizontalMultSum (D : (snakeGraph w).MixedDimerCover d) : ℕ :=
  ∑ e : (snakeGraph w).edgeSet, edgeIsHorizontal w e * D.mult e

private lemma horizontalMultSum_snakeFaceTwist (k : Fin (w.length + 1))
    (D : (snakeGraph w).MixedDimerCover d)
    (hL : 1 ≤ D.mult ⟨snakeTileLeftEdge w k, snakeTileLeftEdge_mem_edgeSet w k⟩)
    (hR : 1 ≤ D.mult ⟨snakeTileRightEdge w k, snakeTileRightEdge_mem_edgeSet w k⟩) :
    horizontalMultSum w d (snakeFaceTwist w d k D hL hR) = horizontalMultSum w d D + 2 := by
  classical
  obtain ⟨hBT, hBL, hBR, hTL, hTR, hLR⟩ := tileEdges_pairwise_ne w k
  let eB := tileBottomEdgeSet w k
  let eT := tileTopEdgeSet w k
  let eL := tileLeftEdgeSet w k
  let eR := tileRightEdgeSet w k
  let D' := snakeFaceTwist w d k D hL hR
  have hrest : ∀ e : (snakeGraph w).edgeSet,
      e ≠ eB → e ≠ eT →
      edgeIsHorizontal w e * D'.mult e = edgeIsHorizontal w e * D.mult e := fun e heB heT ↦ by
    by_cases heL : e = eL
    · subst heL; change edgeIsHorizontal w (tileLeftEdgeSet w k) * _ =
        edgeIsHorizontal w (tileLeftEdgeSet w k) * _
      rw [edgeIsHorizontal_left, zero_mul, zero_mul]
    · by_cases heR : e = eR
      · subst heR; change edgeIsHorizontal w (tileRightEdgeSet w k) * _ =
          edgeIsHorizontal w (tileRightEdgeSet w k) * _
        rw [edgeIsHorizontal_right, zero_mul, zero_mul]
      · have hB' : (e : Sym2 (snakeVertices w)) ≠ snakeTileBottomEdge w k :=
          fun h ↦ heB (Subtype.ext h)
        have hT' : (e : Sym2 (snakeVertices w)) ≠ snakeTileTopEdge w k :=
          fun h ↦ heT (Subtype.ext h)
        have hL' : (e : Sym2 (snakeVertices w)) ≠ snakeTileLeftEdge w k :=
          fun h ↦ heL (Subtype.ext h)
        have hR' : (e : Sym2 (snakeVertices w)) ≠ snakeTileRightEdge w k :=
          fun h ↦ heR (Subtype.ext h)
        rw [snakeFaceTwist_mult_of_ne w d k D hL hR e hB' hT' hL' hR']
  change (∑ e : (snakeGraph w).edgeSet, edgeIsHorizontal w e * D'.mult e) =
    (∑ e : (snakeGraph w).edgeSet, edgeIsHorizontal w e * D.mult e) + 2
  rw [← Finset.add_sum_erase Finset.univ (fun e ↦ edgeIsHorizontal w e * D'.mult e)
        (Finset.mem_univ eB),
      ← Finset.add_sum_erase (Finset.univ.erase eB) (fun e ↦ edgeIsHorizontal w e * D'.mult e)
        (Finset.mem_erase.mpr ⟨hBT.symm, Finset.mem_univ eT⟩),
      ← Finset.add_sum_erase Finset.univ (fun e ↦ edgeIsHorizontal w e * D.mult e)
        (Finset.mem_univ eB),
      ← Finset.add_sum_erase (Finset.univ.erase eB) (fun e ↦ edgeIsHorizontal w e * D.mult e)
        (Finset.mem_erase.mpr ⟨hBT.symm, Finset.mem_univ eT⟩)]
  have hsum_eq :
      ∑ e ∈ (Finset.univ.erase eB).erase eT, edgeIsHorizontal w e * D'.mult e =
      ∑ e ∈ (Finset.univ.erase eB).erase eT, edgeIsHorizontal w e * D.mult e :=
    Finset.sum_congr rfl fun e he ↦
      hrest e (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase he)) (Finset.ne_of_mem_erase he)
  have hB_eq : edgeIsHorizontal w eB * D'.mult eB = edgeIsHorizontal w eB * D.mult eB + 1 := by
    change edgeIsHorizontal w (tileBottomEdgeSet w k) * D'.mult (tileBottomEdgeSet w k) =
      edgeIsHorizontal w (tileBottomEdgeSet w k) * D.mult (tileBottomEdgeSet w k) + 1
    rw [edgeIsHorizontal_bottom, one_mul, one_mul]
    exact snakeFaceTwist_mult_bottom w d k D hL hR
  have hT_eq : edgeIsHorizontal w eT * D'.mult eT = edgeIsHorizontal w eT * D.mult eT + 1 := by
    change edgeIsHorizontal w (tileTopEdgeSet w k) * D'.mult (tileTopEdgeSet w k) =
      edgeIsHorizontal w (tileTopEdgeSet w k) * D.mult (tileTopEdgeSet w k) + 1
    rw [edgeIsHorizontal_top, one_mul, one_mul]
    exact snakeFaceTwist_mult_top w d k D hL hR
  rw [hsum_eq, hB_eq, hT_eq]
  change edgeIsHorizontal w eB * D.mult eB + 1 +
    (edgeIsHorizontal w eT * D.mult eT + 1 +
      ∑ e ∈ (Finset.univ.erase eB).erase eT, edgeIsHorizontal w e * D.mult e) =
    edgeIsHorizontal w eB * D.mult eB +
      (edgeIsHorizontal w eT * D.mult eT +
        ∑ e ∈ (Finset.univ.erase eB).erase eT, edgeIsHorizontal w e * D.mult e) + 2
  omega

private lemma snakeFaceTwistStep_horizontalMultSum_add_two
    {D₁ D₂ : (snakeGraph w).MixedDimerCover d} (h : snakeFaceTwistStep w d D₁ D₂) :
    horizontalMultSum w d D₂ = horizontalMultSum w d D₁ + 2 := by
  obtain ⟨k, hL, hR, rfl⟩ := h
  exact horizontalMultSum_snakeFaceTwist w d k D₁ hL hR

/-- The face-twist partial order `D₁ ≤ D₂` on `(snakeGraph w).MixedDimerCover d`, defined as the
reflexive-transitive closure of single positive face twists `snakeFaceTwistStep w d`. -/
def snakeFaceTwistLE (D₁ D₂ : (snakeGraph w).MixedDimerCover d) : Prop :=
  Relation.ReflTransGen (snakeFaceTwistStep w d) D₁ D₂

/-- Definitional unfolding of `Combinatorics.Grid.snakeFaceTwistLE`. -/
theorem snakeFaceTwistLE_def (D₁ D₂ : (snakeGraph w).MixedDimerCover d) :
    snakeFaceTwistLE w d D₁ D₂ ↔ Relation.ReflTransGen (snakeFaceTwistStep w d) D₁ D₂ := Iff.rfl

/-- Reflexivity of `Combinatorics.Grid.snakeFaceTwistLE`. -/
theorem snakeFaceTwistLE_refl (D : (snakeGraph w).MixedDimerCover d) :
    snakeFaceTwistLE w d D D :=
  Relation.ReflTransGen.refl

/-- Transitivity of `Combinatorics.Grid.snakeFaceTwistLE`. -/
theorem snakeFaceTwistLE.trans {D₁ D₂ D₃ : (snakeGraph w).MixedDimerCover d}
    (h₁₂ : snakeFaceTwistLE w d D₁ D₂) (h₂₃ : snakeFaceTwistLE w d D₂ D₃) :
    snakeFaceTwistLE w d D₁ D₃ :=
  Relation.ReflTransGen.trans h₁₂ h₂₃

private lemma snakeFaceTwistLE_horizontalMultSum_le
    {D₁ D₂ : (snakeGraph w).MixedDimerCover d} (h : snakeFaceTwistLE w d D₁ D₂) :
    horizontalMultSum w d D₁ ≤ horizontalMultSum w d D₂ ∧
      (D₁ ≠ D₂ → horizontalMultSum w d D₁ + 2 ≤ horizontalMultSum w d D₂) := by
  induction h with
  | refl => exact ⟨le_rfl, fun hne ↦ absurd rfl hne⟩
  | @tail b c _ hbc ih =>
    have hstep := snakeFaceTwistStep_horizontalMultSum_add_two w d hbc
    exact ⟨by omega, fun _ ↦ by omega⟩

/-- Antisymmetry of `Combinatorics.Grid.snakeFaceTwistLE`. -/
theorem snakeFaceTwistLE.antisymm {D₁ D₂ : (snakeGraph w).MixedDimerCover d}
    (h₁₂ : snakeFaceTwistLE w d D₁ D₂) (h₂₁ : snakeFaceTwistLE w d D₂ D₁) :
    D₁ = D₂ := by
  by_contra hne
  have hA := (snakeFaceTwistLE_horizontalMultSum_le w d h₁₂).2 hne
  have hB := (snakeFaceTwistLE_horizontalMultSum_le w d h₂₁).1
  omega

/-- Bundled poset wrapper around `(snakeGraph w).MixedDimerCover d` equipped with the face-twist
partial order `snakeFaceTwistLE w d`. -/
structure SnakeMixedDimerPoset (w : List SnakeStep) (d : snakeVertices w → ℕ) where
  /-- Underlying mixed dimer cover of `snakeGraph w`. -/
  cover : (snakeGraph w).MixedDimerCover d

namespace SnakeMixedDimerPoset

/-- Canonical equivalence between `SnakeMixedDimerPoset w d` and
`(snakeGraph w).MixedDimerCover d`. -/
@[expose] def equiv (w : List SnakeStep) (d : snakeVertices w → ℕ) :
    SnakeMixedDimerPoset w d ≃ (snakeGraph w).MixedDimerCover d where
  toFun x := x.cover
  invFun D := ⟨D⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem equiv_apply (x : SnakeMixedDimerPoset w d) : equiv w d x = x.cover := rfl

@[simp]
theorem equiv_symm_apply (D : (snakeGraph w).MixedDimerCover d) :
    (equiv w d).symm D = ⟨D⟩ := rfl

noncomputable instance instFintype (w : List SnakeStep) (d : snakeVertices w → ℕ) :
    Fintype (SnakeMixedDimerPoset w d) :=
  Fintype.ofEquiv _ (equiv w d).symm

/-- Partial order instance on `SnakeMixedDimerPoset w d` given by `snakeFaceTwistLE w d`. -/
instance instPartialOrder (w : List SnakeStep) (d : snakeVertices w → ℕ) :
    PartialOrder (SnakeMixedDimerPoset w d) where
  le x y := snakeFaceTwistLE w d x.cover y.cover
  le_refl x := snakeFaceTwistLE_refl w d x.cover
  le_trans _ _ _ := snakeFaceTwistLE.trans w d
  le_antisymm x y hxy hyx := by
    have hcov := snakeFaceTwistLE.antisymm w d hxy hyx
    cases x; cases y; simp only at hcov; subst hcov; rfl

/-- Characterization of `≤` in `SnakeMixedDimerPoset w d`. -/
theorem le_iff {x y : SnakeMixedDimerPoset w d} :
    x ≤ y ↔ snakeFaceTwistLE w d x.cover y.cover := Iff.rfl

/-- Every single positive face-twist step `snakeFaceTwistStep w d x.cover y.cover` is a covering
relation `x ⋖ y` in `SnakeMixedDimerPoset w d`. -/
theorem covBy_of_snakeFaceTwistStep {x y : SnakeMixedDimerPoset w d}
    (hxy : snakeFaceTwistStep w d x.cover y.cover) : x ⋖ y := by
  refine ⟨⟨Relation.ReflTransGen.single hxy, fun hyx ↦ ?_⟩, fun z hxz hzy ↦ ?_⟩
  · have hne : x.cover ≠ y.cover := fun heq ↦ by
      have hstep := snakeFaceTwistStep_horizontalMultSum_add_two w d hxy
      rw [heq] at hstep
      omega
    have h1 := (snakeFaceTwistLE_horizontalMultSum_le w d
      (Relation.ReflTransGen.single hxy)).2 hne
    have h2 := (snakeFaceTwistLE_horizontalMultSum_le w d hyx).1
    omega
  · have hxz_le : snakeFaceTwistLE w d x.cover z.cover := hxz.1
    have hzy_le : snakeFaceTwistLE w d z.cover y.cover := hzy.1
    have hne1 : x.cover ≠ z.cover := fun heq ↦ hxz.2 (by
      change snakeFaceTwistLE w d z.cover x.cover
      rw [heq]; exact snakeFaceTwistLE_refl w d z.cover)
    have hne2 : z.cover ≠ y.cover := fun heq ↦ hzy.2 (by
      change snakeFaceTwistLE w d y.cover z.cover
      rw [heq]; exact snakeFaceTwistLE_refl w d y.cover)
    have h1 := (snakeFaceTwistLE_horizontalMultSum_le w d hxz_le).2 hne1
    have h2 := (snakeFaceTwistLE_horizontalMultSum_le w d hzy_le).2 hne2
    have hstep := snakeFaceTwistStep_horizontalMultSum_add_two w d hxy
    omega

end SnakeMixedDimerPoset

end FaceTwist

section Witnesses

private lemma mem_snakeVertices_nil (v : ℤ × ℤ) :
    v ∈ snakeVertices ([] : List SnakeStep) ↔
      v = (0, 0) ∨ v = (1, 0) ∨ v = (0, 1) ∨ v = (1, 1) := by
  rw [mem_snakeVertices]
  constructor
  · rintro ⟨k, hk⟩
    have hk0 : k = 0 := Fin.ext (Nat.lt_one_iff.mp k.isLt)
    subst hk0
    rw [mem_unitSquareVertices, snakeTileOrigin_zero] at hk
    exact hk
  · intro hv
    refine ⟨0, ?_⟩
    rw [mem_unitSquareVertices, snakeTileOrigin_zero]
    exact hv

/-- Concrete positive witness: on the $1$-tile snake graph `snakeGraph []` ($C_4$) with uniform
vertex weight `1`, the pure vertical matching twists in one step to the pure horizontal
matching. -/
theorem snakeFaceTwistStep_singleTile_witness :
    let w : List SnakeStep := []
    let d : snakeVertices w → ℕ := fun _ ↦ 1
    let D₀ : (snakeGraph w).MixedDimerCover d :=
      { mult := fun e ↦
          if (e : Sym2 (snakeVertices w)) = snakeTileLeftEdge w 0 ∨
              (e : Sym2 (snakeVertices w)) = snakeTileRightEdge w 0 then 1 else 0
        sum_incidence := fun v ↦ by
          classical
          have hmem : v.1 = (0, 0) ∨ v.1 = (1, 0) ∨ v.1 = (0, 1) ∨ v.1 = (1, 1) :=
            (mem_snakeVertices_nil v.1).mp v.2
          let g : (snakeGraph w).edgeSet → ℕ := fun e ↦
            if (e : Sym2 (snakeVertices w)) = snakeTileLeftEdge w 0 ∨
                (e : Sym2 (snakeVertices w)) = snakeTileRightEdge w 0 then 1 else 0
          change (∑ e : (snakeGraph w).incidenceSet v,
            g ⟨e.1, (snakeGraph w).incidenceSet_subset v e.2⟩) = d v
          rw [sum_incidence_eq_sum_filter_mem (snakeGraph w) g v]
          set S := (Finset.univ : Finset (snakeGraph w).edgeSet).filter
            (fun x : (snakeGraph w).edgeSet ↦ v ∈ (x : Sym2 (snakeVertices w)))
          have hL : tileLeftEdgeSet w 0 ∈ S ↔ v = snakeTileBL w 0 ∨ v = snakeTileTL w 0 := by
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, tileLeftEdgeSet]
            rw [snakeTileLeftEdge_def]; exact Sym2.mem_iff
          have hR : tileRightEdgeSet w 0 ∈ S ↔ v = snakeTileBR w 0 ∨ v = snakeTileTR w 0 := by
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, tileRightEdgeSet]
            rw [snakeTileRightEdge_def]; exact Sym2.mem_iff
          obtain ⟨hBL_BR, _, hBL_TR, hBR_TL, _, hTL_TR⟩ := snakeTileCorners_ne w 0
          rcases hmem with hv | hv | hv | hv
          · have hvBL : v = snakeTileBL w 0 :=
              Subtype.ext (by rw [snakeTileBL_val, snakeTileOrigin_zero]; exact hv)
            have hLS : tileLeftEdgeSet w 0 ∈ S := hL.mpr (Or.inl hvBL)
            have hRS : tileRightEdgeSet w 0 ∉ S := fun h ↦ by
              rcases hR.mp h with h | h
              · exact hBL_BR (hvBL.symm.trans h)
              · exact hBL_TR (hvBL.symm.trans h)
            rw [Finset.sum_eq_single (tileLeftEdgeSet w 0)]
            · simp [g, tileLeftEdgeSet]; rfl
            · intro x hx hne
              have hxL : (x : Sym2 (snakeVertices w)) ≠ snakeTileLeftEdge w 0 :=
                fun h ↦ hne (Subtype.ext h)
              have hxR : (x : Sym2 (snakeVertices w)) ≠ snakeTileRightEdge w 0 :=
                fun h ↦ hRS ((Subtype.ext h : x = tileRightEdgeSet w 0) ▸ hx)
              simp [g, hxL, hxR]
            · intro h; exact (h hLS).elim
          · have hvBR : v = snakeTileBR w 0 :=
              Subtype.ext (by rw [snakeTileBR_val, snakeTileOrigin_zero]; exact hv)
            have hRS : tileRightEdgeSet w 0 ∈ S := hR.mpr (Or.inl hvBR)
            have hLS : tileLeftEdgeSet w 0 ∉ S := fun h ↦ by
              rcases hL.mp h with h | h
              · exact hBL_BR (h.symm.trans hvBR)
              · exact hBR_TL (hvBR.symm.trans h)
            rw [Finset.sum_eq_single (tileRightEdgeSet w 0)]
            · simp [g, tileRightEdgeSet]; rfl
            · intro x hx hne
              have hxR : (x : Sym2 (snakeVertices w)) ≠ snakeTileRightEdge w 0 :=
                fun h ↦ hne (Subtype.ext h)
              have hxL : (x : Sym2 (snakeVertices w)) ≠ snakeTileLeftEdge w 0 :=
                fun h ↦ hLS ((Subtype.ext h : x = tileLeftEdgeSet w 0) ▸ hx)
              simp [g, hxL, hxR]
            · intro h; exact (h hRS).elim
          · have hvTL : v = snakeTileTL w 0 :=
              Subtype.ext (by rw [snakeTileTL_val, snakeTileOrigin_zero]; exact hv)
            have hLS : tileLeftEdgeSet w 0 ∈ S := hL.mpr (Or.inr hvTL)
            have hRS : tileRightEdgeSet w 0 ∉ S := fun h ↦ by
              rcases hR.mp h with h | h
              · exact hBR_TL (h.symm.trans hvTL)
              · exact hTL_TR (hvTL.symm.trans h)
            rw [Finset.sum_eq_single (tileLeftEdgeSet w 0)]
            · simp [g, tileLeftEdgeSet]; rfl
            · intro x hx hne
              have hxL : (x : Sym2 (snakeVertices w)) ≠ snakeTileLeftEdge w 0 :=
                fun h ↦ hne (Subtype.ext h)
              have hxR : (x : Sym2 (snakeVertices w)) ≠ snakeTileRightEdge w 0 :=
                fun h ↦ hRS ((Subtype.ext h : x = tileRightEdgeSet w 0) ▸ hx)
              simp [g, hxL, hxR]
            · intro h; exact (h hLS).elim
          · have hvTR : v = snakeTileTR w 0 :=
              Subtype.ext (by rw [snakeTileTR_val, snakeTileOrigin_zero]; exact hv)
            have hRS : tileRightEdgeSet w 0 ∈ S := hR.mpr (Or.inr hvTR)
            have hLS : tileLeftEdgeSet w 0 ∉ S := fun h ↦ by
              rcases hL.mp h with h | h
              · exact hBL_TR (h.symm.trans hvTR)
              · exact hTL_TR (h.symm.trans hvTR)
            rw [Finset.sum_eq_single (tileRightEdgeSet w 0)]
            · simp [g, tileRightEdgeSet]; rfl
            · intro x hx hne
              have hxR : (x : Sym2 (snakeVertices w)) ≠ snakeTileRightEdge w 0 :=
                fun h ↦ hne (Subtype.ext h)
              have hxL : (x : Sym2 (snakeVertices w)) ≠ snakeTileLeftEdge w 0 :=
                fun h ↦ hLS ((Subtype.ext h : x = tileLeftEdgeSet w 0) ▸ hx)
              simp [g, hxL, hxR]
            · intro h; exact (h hRS).elim }
    ∃ D₁ : (snakeGraph w).MixedDimerCover d,
      snakeFaceTwistStep w d D₀ D₁ ∧ ¬ snakeFaceTwistLE w d D₁ D₀ := by
  intro w d D₀
  have hL : 1 ≤ D₀.mult ⟨snakeTileLeftEdge w 0, snakeTileLeftEdge_mem_edgeSet w 0⟩ := by simp [D₀]
  have hR : 1 ≤ D₀.mult ⟨snakeTileRightEdge w 0, snakeTileRightEdge_mem_edgeSet w 0⟩ := by simp [D₀]
  refine ⟨snakeFaceTwist w d 0 D₀ hL hR, ⟨0, hL, hR, rfl⟩, fun hback ↦ ?_⟩
  have hne : D₀ ≠ snakeFaceTwist w d 0 D₀ hL hR := fun heq ↦ by
    have hm := congrArg (fun D : (snakeGraph w).MixedDimerCover d ↦
      D.mult ⟨snakeTileBottomEdge w 0, snakeTileBottomEdge_mem_edgeSet w 0⟩) heq
    rw [snakeFaceTwist_mult_bottom] at hm
    omega
  have h1 := (snakeFaceTwistLE_horizontalMultSum_le w d
    (Relation.ReflTransGen.single ⟨0, hL, hR, rfl⟩)).2 hne
  have h2 := (snakeFaceTwistLE_horizontalMultSum_le w d hback).1
  omega

end Witnesses

end Combinatorics.Grid
