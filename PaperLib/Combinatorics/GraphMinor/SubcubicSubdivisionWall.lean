module

public import PaperLib.Combinatorics.GraphMinor.GridForcing
public import PaperLib.Combinatorics.GraphMinor.Subdivision.Subcubic
public import PaperLib.Combinatorics.Grid.RectGrid
public import PaperLib.Meta.Megatheorem

import Mathlib.Data.Fin.Basic

/-!
# Elementary Subcubic Wall Graphs and Treewidth Wall Forcing

This module formalizes the canonical elementary wall graph $W_n$ of order $n$ on a finite subtype
of $\mathrm{Fin}\,(n + 1) \times \mathrm{Fin}\,(2n + 2)$, establishes its subcubic degree bounds,
connectedness, bidirectional minor relationships with rectangular grids, Chuzhoy–Tan treewidth
forcing of a subdivision (topological minor) of $W_n$, and concrete witnesses on $W_2$:

1. **Elementary wall graph (`PaperLib.SimpleGraph.IsWallVertex`, `PaperLib.SimpleGraph.WallVertex`,
   `PaperLib.SimpleGraph.wallGraph`)**: obtained from the $(n+1) \times (2n+2)$ rectangular grid
   by deleting the top-right corner $(0, 2n+1)$ and bottom-left corner $(n, 0)$ and retaining
   vertical edges between rows $i$ and $i+1$ precisely in columns $j$ with $i + j$ even. It is
   empty for $n = 0$ (`PaperLib.SimpleGraph.isEmpty_wallVertex_zero`) and nonempty for $n \ge 1$
   (`PaperLib.SimpleGraph.wallGraph_nonempty`).
2. **Degree bounds and connectedness**: every vertex of $W_n$ has degree at most $3$ for all
   $n \in \mathbb{N}$ (`PaperLib.SimpleGraph.wallGraph_degree_le_three`); for even $n \ge 2$, every
   vertex has degree in $\{2, 3\}$ (`PaperLib.SimpleGraph.two_le_wallGraph_degree_of_even`,
   `PaperLib.SimpleGraph.wallGraph_degree_bounds_of_even`); and for $n \ge 1$, $W_n$ is connected
   (`PaperLib.SimpleGraph.wallGraph_connected`).
3. **Grid minor relations**: $W_n$ embeds as a minor of `rectGridGraph (n + 1) (2 * n + 2)`
   (`PaperLib.SimpleGraph.wallGraph_isMinor_rectGridGraph`) and hence of
   `rectGridGraph (2 * n + 2) (2 * n + 2)`
   (`PaperLib.SimpleGraph.wallGraph_isMinor_square_rectGridGraph`) via
   `PaperLib.SimpleGraph.rectGridGraph_le_isMinor`. Conversely, for even $n \ge 2$, contracting
   horizontal pairs $\{2k, 2k+1\}$ yields `rectGridGraph (n + 1) (n + 1)` as a minor of $W_n$
   (`PaperLib.SimpleGraph.isMinor_rectGridGraph_of_even_wallGraph`).
4. **Subcubic wall subdivision forcing**: combining subcubic minor-topological equivalence with the
   Chuzhoy–Tan Excluded Grid theorem (`@[megatheorem_corollary]`) shows that sufficiently large
   treewidth forces a topological minor (subdivision) of $W_n$
   (`PaperLib.SimpleGraph.exists_treewidth_bound_isTopologicalMinor_wallGraph`,
   `PaperLib.SimpleGraph.exists_poly_treewidth_bound_isTopologicalMinor_wallGraph`), alongside
   standard-axiom conditional transfers
   (`PaperLib.SimpleGraph.isTopologicalMinor_wallGraph_of_isMinor_rectGridGraph`,
   `PaperLib.SimpleGraph.isTopologicalMinor_wallGraph_of_isExcludedGridBound`).
5. **Concrete witnesses on $W_2$ and acyclicity obstructions**: standard-axiom proofs for $W_2$
   degree bounds, connectedness, $3 \times 3$ grid minor, $6$-cycle existence for $n \ge 2$
   (`PaperLib.SimpleGraph.exists_isCycle_six_wallGraph`), and non-containment of $W_n$ as a
   topological minor of any acyclic graph
   (`PaperLib.SimpleGraph.not_isTopologicalMinor_wallGraph_of_isAcyclic`,
   `PaperLib.SimpleGraph.not_isTopologicalMinor_wallGraph_two_of_isAcyclic`).

## Main declarations

* `PaperLib.SimpleGraph.IsWallVertex`, `PaperLib.SimpleGraph.isWallVertex_def`,
  `PaperLib.SimpleGraph.isWallVertex_iff`, `PaperLib.SimpleGraph.instDecidablePredIsWallVertex`,
  `PaperLib.SimpleGraph.WallVertex`, `PaperLib.SimpleGraph.instFintypeWallVertex`
* `PaperLib.SimpleGraph.wallGraph`, `PaperLib.SimpleGraph.wallGraph_def`,
  `PaperLib.SimpleGraph.wallGraph_adj`, `PaperLib.SimpleGraph.instDecidableRelWallGraphAdj`,
  `PaperLib.SimpleGraph.isEmpty_wallVertex_zero`, `PaperLib.SimpleGraph.wallGraph_nonempty`
* `PaperLib.SimpleGraph.wallGraph_degree_le_three`,
  `PaperLib.SimpleGraph.two_le_wallGraph_degree_of_even`,
  `PaperLib.SimpleGraph.wallGraph_degree_bounds_of_even`,
  `PaperLib.SimpleGraph.wallGraph_connected`
* `PaperLib.SimpleGraph.wallGraph_isMinor_rectGridGraph`,
  `PaperLib.SimpleGraph.rectGridGraph_le_isMinor`,
  `PaperLib.SimpleGraph.wallGraph_isMinor_square_rectGridGraph`,
  `PaperLib.SimpleGraph.isMinor_rectGridGraph_of_even_wallGraph`
* `PaperLib.SimpleGraph.isTopologicalMinor_wallGraph_of_isMinor_rectGridGraph`,
  `PaperLib.SimpleGraph.isTopologicalMinor_wallGraph_of_isExcludedGridBound`,
  `PaperLib.SimpleGraph.exists_treewidth_bound_isTopologicalMinor_wallGraph`,
  `PaperLib.SimpleGraph.exists_poly_treewidth_bound_isTopologicalMinor_wallGraph`
* `PaperLib.SimpleGraph.wallGraph_two_degree_le_three`,
  `PaperLib.SimpleGraph.two_le_wallGraph_two_degree`,
  `PaperLib.SimpleGraph.wallGraph_two_degree_bounds`,
  `PaperLib.SimpleGraph.wallGraph_two_connected`,
  `PaperLib.SimpleGraph.isMinor_rectGridGraph_three_wallGraph_two`,
  `PaperLib.SimpleGraph.exists_isCycle_six_wallGraph`,
  `PaperLib.SimpleGraph.not_isAcyclic_wallGraph`,
  `PaperLib.SimpleGraph.not_isAcyclic_wallGraph_two`,
  `PaperLib.SimpleGraph.not_isTopologicalMinor_wallGraph_of_isAcyclic`,
  `PaperLib.SimpleGraph.not_isTopologicalMinor_wallGraph_two_of_isAcyclic`
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

/-! ### Elementary wall graph definition and basic API -/

section WallDefinition

/-- Predicate selecting vertices of the order-`n` elementary wall inside
`Fin (n + 1) × Fin (2 * n + 2)` by omitting the top-right corner `(0, 2 * n + 1)` and the
bottom-left corner `(n, 0)`. -/
def IsWallVertex (n : ℕ) (p : Fin (n + 1) × Fin (2 * n + 2)) : Prop :=
  ¬ (p.1.1 = 0 ∧ p.2.1 = 2 * n + 1) ∧ ¬ (p.1.1 = n ∧ p.2.1 = 0)

/-- Definitional expansion of `PaperLib.SimpleGraph.IsWallVertex`. -/
lemma isWallVertex_def (n : ℕ) :
    IsWallVertex n =
      fun p ↦ ¬ (p.1.1 = 0 ∧ p.2.1 = 2 * n + 1) ∧ ¬ (p.1.1 = n ∧ p.2.1 = 0) := by
  funext p
  rw [IsWallVertex]

/-- Characterization of membership in the vertex set of the order-`n` elementary wall. -/
@[simp, grind =]
lemma isWallVertex_iff (n : ℕ) (p : Fin (n + 1) × Fin (2 * n + 2)) :
    IsWallVertex n p ↔ ¬ (p.1.1 = 0 ∧ p.2.1 = 2 * n + 1) ∧ ¬ (p.1.1 = n ∧ p.2.1 = 0) := by
  rw [IsWallVertex]

/-- Decidability of `PaperLib.SimpleGraph.IsWallVertex`. -/
instance instDecidablePredIsWallVertex (n : ℕ) : DecidablePred (IsWallVertex n) :=
  fun p ↦ inferInstanceAs
    (Decidable (¬ (p.1.1 = 0 ∧ p.2.1 = 2 * n + 1) ∧ ¬ (p.1.1 = n ∧ p.2.1 = 0)))

/-- Vertex type of the order-`n` elementary wall graph. -/
@[ext]
structure WallVertex (n : ℕ) where
  /-- Grid coordinate `(row, col)` inside `Fin (n + 1) × Fin (2 * n + 2)`. -/
  val : Fin (n + 1) × Fin (2 * n + 2)
  /-- Witness that `val` avoids the two omitted corners of the wall. -/
  property : IsWallVertex n val
deriving DecidableEq

/-- Finiteness of `PaperLib.SimpleGraph.WallVertex n`. -/
instance instFintypeWallVertex (n : ℕ) : Fintype (WallVertex n) :=
  Fintype.ofEquiv {p : Fin (n + 1) × Fin (2 * n + 2) // IsWallVertex n p}
    { toFun := fun p ↦ ⟨p.1, p.2⟩
      invFun := fun v ↦ ⟨v.val, v.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- The canonical elementary wall graph $W_n$ on `PaperLib.SimpleGraph.WallVertex n`: two vertices
are adjacent iff they are horizontally consecutive in the same row, or vertically consecutive in the
same column `j` with `min i₁ i₂ + j` even. -/
def wallGraph (n : ℕ) : SimpleGraph (WallVertex n) where
  Adj u v :=
    (u.1.1 = v.1.1 ∧ ((u.1.2 : ℤ) - v.1.2).natAbs = 1) ∨
      (u.1.2 = v.1.2 ∧ ((u.1.1 : ℤ) - v.1.1).natAbs = 1 ∧
        Even (min u.1.1.1 v.1.1.1 + u.1.2.1))
  symm := ⟨fun u v h ↦ by
    rcases h with ⟨hr, hc⟩ | ⟨hc, hr, he⟩
    · exact Or.inl ⟨hr.symm, by omega⟩
    · refine Or.inr ⟨hc.symm, by omega, ?_⟩
      simpa [min_comm, hc] using he⟩
  loopless := ⟨fun u h ↦ by
    rcases h with ⟨_, hc⟩ | ⟨_, hr, _⟩ <;> omega⟩

/-- Definitional expansion of `PaperLib.SimpleGraph.wallGraph`. -/
lemma wallGraph_def (n : ℕ) :
    wallGraph n =
      { Adj := fun u v ↦
          (u.1.1 = v.1.1 ∧ ((u.1.2 : ℤ) - v.1.2).natAbs = 1) ∨
            (u.1.2 = v.1.2 ∧ ((u.1.1 : ℤ) - v.1.1).natAbs = 1 ∧
              Even (min u.1.1.1 v.1.1.1 + u.1.2.1))
        symm := ⟨fun u v h ↦ by
          rcases h with ⟨hr, hc⟩ | ⟨hc, hr, he⟩
          · exact Or.inl ⟨hr.symm, by omega⟩
          · refine Or.inr ⟨hc.symm, by omega, ?_⟩
            simpa [min_comm, hc] using he⟩
        loopless := ⟨fun u h ↦ by
          rcases h with ⟨_, hc⟩ | ⟨_, hr, _⟩ <;> omega⟩ } := by
  ext u v
  rw [wallGraph]

/-- Adjacency characterization for `PaperLib.SimpleGraph.wallGraph`. -/
@[simp, grind =]
lemma wallGraph_adj (n : ℕ) (u v : WallVertex n) :
    (wallGraph n).Adj u v ↔
      (u.1.1 = v.1.1 ∧ ((u.1.2 : ℤ) - v.1.2).natAbs = 1) ∨
        (u.1.2 = v.1.2 ∧ ((u.1.1 : ℤ) - v.1.1).natAbs = 1 ∧
          Even (min u.1.1.1 v.1.1.1 + u.1.2.1)) := by
  rw [wallGraph]

/-- Decidability of adjacency in `PaperLib.SimpleGraph.wallGraph`. -/
instance instDecidableRelWallGraphAdj (n : ℕ) : DecidableRel (wallGraph n).Adj := by
  intro u v
  have hdec : Decidable (Even (min u.1.1.1 v.1.1.1 + u.1.2.1)) :=
    decidable_of_iff _ Nat.even_iff.symm
  rw [wallGraph_adj]
  infer_instance

private lemma isWallVertex_mk {n r c : ℕ} (hr : r < n + 1) (hc : c < 2 * n + 2)
    (h1 : ¬ (r = 0 ∧ c = 2 * n + 1)) (h2 : ¬ (r = n ∧ c = 0)) :
    IsWallVertex n (⟨r, hr⟩, ⟨c, hc⟩) := by
  rw [isWallVertex_iff]
  exact ⟨h1, h2⟩

/-- For `n = 0`, `PaperLib.SimpleGraph.WallVertex 0` is empty. -/
theorem isEmpty_wallVertex_zero : IsEmpty (WallVertex 0) := by
  refine ⟨fun v ↦ ?_⟩
  have hv := v.2
  rw [isWallVertex_iff] at hv
  have h1 : v.1.1.1 < 1 := v.1.1.isLt
  have h2 : v.1.2.1 < 2 := v.1.2.isLt
  omega

/-- For every `n ≥ 1`, `PaperLib.SimpleGraph.WallVertex n` is nonempty (containing `(0, 0)`). -/
theorem wallGraph_nonempty {n : ℕ} (hn : 1 ≤ n) : Nonempty (WallVertex n) :=
  ⟨⟨(⟨0, by omega⟩, ⟨0, by omega⟩), isWallVertex_mk _ _ (by omega) (by omega)⟩⟩

end WallDefinition

/-! ### Degree bounds and connectedness -/

section DegreeAndConnectedness

private lemma wallAdj_vert_of_not_horiz {n : ℕ} {v w : WallVertex n}
    (hadj : (wallGraph n).Adj v w)
    (hnl : ¬ (w.1.1 = v.1.1 ∧ w.1.2.1 + 1 = v.1.2.1))
    (hnr : ¬ (w.1.1 = v.1.1 ∧ v.1.2.1 + 1 = w.1.2.1)) :
    v.1.2 = w.1.2 ∧ ((v.1.1 : ℤ) - w.1.1).natAbs = 1 ∧
      Even (min v.1.1.1 w.1.1.1 + v.1.2.1) := by
  rw [wallGraph_adj] at hadj
  rcases hadj with ⟨hr, _⟩ | hv
  · exfalso
    rcases (by omega : w.1.2.1 + 1 = v.1.2.1 ∨ v.1.2.1 + 1 = w.1.2.1) with h | h
    · exact hnl ⟨hr.symm, h⟩
    · exact hnr ⟨hr.symm, h⟩
  · exact hv

private lemma eq_of_wallAdj_vert {n : ℕ} {v w₁ w₂ : WallVertex n}
    (hv₁ : v.1.2 = w₁.1.2 ∧ ((v.1.1 : ℤ) - w₁.1.1).natAbs = 1 ∧
      Even (min v.1.1.1 w₁.1.1.1 + v.1.2.1))
    (hv₂ : v.1.2 = w₂.1.2 ∧ ((v.1.1 : ℤ) - w₂.1.1).natAbs = 1 ∧
      Even (min v.1.1.1 w₂.1.1.1 + v.1.2.1)) : w₁ = w₂ := by
  have hcol : w₁.1.2 = w₂.1.2 := hv₁.1.symm.trans hv₂.1
  have hrow : w₁.1.1.1 = w₂.1.1.1 := by
    rcases (by omega : w₁.1.1.1 + 1 = v.1.1.1 ∨ v.1.1.1 + 1 = w₁.1.1.1) with ha | ha <;>
    rcases (by omega : w₂.1.1.1 + 1 = v.1.1.1 ∨ v.1.1.1 + 1 = w₂.1.1.1) with hb | hb
    · omega
    · have he₁ : Even (w₁.1.1.1 + v.1.2.1) := by
        simpa [Nat.min_eq_right (by omega : w₁.1.1.1 ≤ v.1.1.1)] using hv₁.2.2
      have he₂ : Even (v.1.1.1 + v.1.2.1) := by
        simpa [Nat.min_eq_left (by omega : v.1.1.1 ≤ w₂.1.1.1)] using hv₂.2.2
      rcases he₁ with ⟨_, _⟩; rcases he₂ with ⟨_, _⟩; omega
    · have he₁ : Even (v.1.1.1 + v.1.2.1) := by
        simpa [Nat.min_eq_left (by omega : v.1.1.1 ≤ w₁.1.1.1)] using hv₁.2.2
      have he₂ : Even (w₂.1.1.1 + v.1.2.1) := by
        simpa [Nat.min_eq_right (by omega : w₂.1.1.1 ≤ v.1.1.1)] using hv₂.2.2
      rcases he₁ with ⟨_, _⟩; rcases he₂ with ⟨_, _⟩; omega
    · omega
  exact WallVertex.ext (Prod.ext (Fin.ext hrow) hcol)

/-- Every vertex of `PaperLib.SimpleGraph.wallGraph n` has degree at most `3`. -/
theorem wallGraph_degree_le_three (n : ℕ) (v : WallVertex n) :
    (wallGraph n).degree v ≤ 3 := by
  let f : WallVertex n → Fin 3 := fun w ↦
    if w.1.1 = v.1.1 ∧ w.1.2.1 + 1 = v.1.2.1 then 0
    else if w.1.1 = v.1.1 ∧ v.1.2.1 + 1 = w.1.2.1 then 1
    else 2
  have hinj : Set.InjOn f ↑((wallGraph n).neighborFinset v) := by
    intro w₁ hw₁ w₂ hw₂ heq
    rw [Finset.mem_coe, mem_neighborFinset] at hw₁ hw₂
    by_cases h10 : w₁.1.1 = v.1.1 ∧ w₁.1.2.1 + 1 = v.1.2.1
    · by_cases h20 : w₂.1.1 = v.1.1 ∧ w₂.1.2.1 + 1 = v.1.2.1
      · exact WallVertex.ext (Prod.ext (h10.1.trans h20.1.symm)
          (Fin.ext (Nat.add_right_cancel (h10.2.trans h20.2.symm))))
      · exfalso
        dsimp only [f] at heq
        split_ifs at heq <;> contradiction
    · by_cases h11 : w₁.1.1 = v.1.1 ∧ v.1.2.1 + 1 = w₁.1.2.1
      · by_cases h20 : w₂.1.1 = v.1.1 ∧ w₂.1.2.1 + 1 = v.1.2.1
        · exfalso
          dsimp only [f] at heq
          split_ifs at heq
          contradiction
        · by_cases h21 : w₂.1.1 = v.1.1 ∧ v.1.2.1 + 1 = w₂.1.2.1
          · exact WallVertex.ext (Prod.ext (h11.1.trans h21.1.symm)
              (Fin.ext (h11.2.symm.trans h21.2)))
          · exfalso
            dsimp only [f] at heq
            split_ifs at heq
            contradiction
      · by_cases h20 : w₂.1.1 = v.1.1 ∧ w₂.1.2.1 + 1 = v.1.2.1
        · exfalso
          dsimp only [f] at heq
          split_ifs at heq
          contradiction
        · by_cases h21 : w₂.1.1 = v.1.1 ∧ v.1.2.1 + 1 = w₂.1.2.1
          · exfalso
            dsimp only [f] at heq
            split_ifs at heq
            contradiction
          · exact eq_of_wallAdj_vert
              (wallAdj_vert_of_not_horiz hw₁ h10 h11) (wallAdj_vert_of_not_horiz hw₂ h20 h21)
  rw [← card_neighborFinset_eq_degree]
  have hcard := Finset.card_le_card_of_injOn f (fun _ _ ↦ Finset.mem_univ _) hinj
  simpa using hcard

private lemma exists_horiz_neighbor_of_even {n : ℕ} (hn : 2 ≤ n) (v : WallVertex n) :
    ∃ w : WallVertex n, w.1.1 = v.1.1 ∧ (wallGraph n).Adj v w := by
  rcases v with ⟨⟨i, j⟩, hv⟩
  rw [isWallVertex_iff] at hv
  have hj : j.1 < 2 * n + 2 := j.isLt
  by_cases hj0 : j.1 = 0
  · refine ⟨⟨(i, ⟨1, by omega⟩), isWallVertex_mk i.isLt (by omega)
      (by omega) (by omega)⟩, rfl, ?_⟩
    rw [wallGraph_adj]
    refine Or.inl ⟨rfl, ?_⟩
    change ((j.1 : ℤ) - 1).natAbs = 1
    omega
  · by_cases hjn : i.1 = n ∧ j.1 = 1
    · refine ⟨⟨(i, ⟨2, by omega⟩), isWallVertex_mk i.isLt (by omega)
        (by omega) (by omega)⟩, rfl, ?_⟩
      rw [wallGraph_adj]
      refine Or.inl ⟨rfl, ?_⟩
      change ((j.1 : ℤ) - 2).natAbs = 1
      omega
    · refine ⟨⟨(i, ⟨j.1 - 1, by omega⟩), isWallVertex_mk i.isLt (by omega)
        (by omega) (by omega)⟩, rfl, ?_⟩
      rw [wallGraph_adj]
      refine Or.inl ⟨rfl, ?_⟩
      change ((j.1 : ℤ) - (j.1 - 1 : ℕ)).natAbs = 1
      omega

private lemma exists_two_horiz_neighbors {n : ℕ} (i : Fin (n + 1)) (j : Fin (2 * n + 2))
    (hv : IsWallVertex n (i, j)) (hj_pos : 0 < j.1) (hj_lt : j.1 + 1 < 2 * n + 2)
    (h1 : ¬ (i.1 = 0 ∧ j.1 + 1 = 2 * n + 1)) (h2 : ¬ (i.1 = n ∧ j.1 - 1 = 0)) :
    ∃ w₁ w₂ : WallVertex n,
      w₁ ≠ w₂ ∧ (wallGraph n).Adj ⟨(i, j), hv⟩ w₁ ∧ (wallGraph n).Adj ⟨(i, j), hv⟩ w₂ := by
  let w₁ : WallVertex n :=
    ⟨(i, ⟨j.1 - 1, by omega⟩), isWallVertex_mk i.isLt (by omega) (by omega) h2⟩
  let w₂ : WallVertex n :=
    ⟨(i, ⟨j.1 + 1, hj_lt⟩), isWallVertex_mk i.isLt hj_lt h1 (by omega)⟩
  refine ⟨w₁, w₂, ?_, ?_, ?_⟩
  · intro heq
    have hcol : w₁.1.2.1 = w₂.1.2.1 := congrArg (fun x ↦ x.1.2.1) heq
    dsimp [w₁, w₂] at hcol
    omega
  · rw [wallGraph_adj]
    exact Or.inl ⟨rfl, by dsimp [w₁]; omega⟩
  · rw [wallGraph_adj]
    exact Or.inl ⟨rfl, by dsimp [w₂]; omega⟩

/-- For even `n ≥ 2`, every vertex of `PaperLib.SimpleGraph.wallGraph n` has degree at least `2`. -/
theorem two_le_wallGraph_degree_of_even {n : ℕ} (hn : 2 ≤ n) (heven : Even n)
    (v : WallVertex n) : 2 ≤ (wallGraph n).degree v := by
  rcases v with ⟨⟨i, j⟩, hv⟩
  have htwo : ∃ w₁ w₂ : WallVertex n,
      w₁ ≠ w₂ ∧ (wallGraph n).Adj ⟨(i, j), hv⟩ w₁ ∧ (wallGraph n).Adj ⟨(i, j), hv⟩ w₂ := by
    rcases heven with ⟨m, hm⟩
    have hv' := hv
    rw [isWallVertex_iff] at hv'
    dsimp only at hv'
    have hi : i.1 < n + 1 := i.isLt
    have hj : j.1 < 2 * n + 2 := j.isLt
    by_cases hij : Even (i.1 + j.1)
    · rcases hij with ⟨t, ht⟩
      by_cases hin : i.1 < n
      · obtain ⟨w₁, hw₁_row, hw₁_adj⟩ := exists_horiz_neighbor_of_even hn ⟨(i, j), hv⟩
        let w₂ : WallVertex n :=
          ⟨(⟨i.1 + 1, by omega⟩, j), isWallVertex_mk (by omega) hj (by omega) (by omega)⟩
        refine ⟨w₁, w₂, ?_, hw₁_adj, ?_⟩
        · intro heq
          have hrow : w₁.1.1.1 = w₂.1.1.1 := congrArg (fun x ↦ x.1.1.1) heq
          have hw₁' : w₁.1.1.1 = i.1 := congrArg Fin.val hw₁_row
          dsimp only [w₂] at hrow
          omega
        · rw [wallGraph_adj]
          refine Or.inr ⟨rfl, by dsimp [w₂]; omega, ?_⟩
          dsimp [w₂]
          rw [Nat.min_eq_left (by omega)]
          exact ⟨t, ht⟩
      · exact exists_two_horiz_neighbors i j hv (by omega) (by omega) (by omega) (by omega)
    · have hodd : (i.1 + j.1) % 2 = 1 := by
        have := mt Nat.even_iff.mpr hij
        omega
      by_cases hi0 : 0 < i.1
      · obtain ⟨w₁, hw₁_row, hw₁_adj⟩ := exists_horiz_neighbor_of_even hn ⟨(i, j), hv⟩
        let w₂ : WallVertex n :=
          ⟨(⟨i.1 - 1, by omega⟩, j), isWallVertex_mk (by omega) hj (by omega) (by omega)⟩
        refine ⟨w₁, w₂, ?_, hw₁_adj, ?_⟩
        · intro heq
          have hrow : w₁.1.1.1 = w₂.1.1.1 := congrArg (fun x ↦ x.1.1.1) heq
          have hw₁' : w₁.1.1.1 = i.1 := congrArg Fin.val hw₁_row
          dsimp only [w₂] at hrow
          omega
        · rw [wallGraph_adj]
          refine Or.inr ⟨rfl, by dsimp [w₂]; omega, ?_⟩
          dsimp [w₂]
          rw [Nat.min_eq_right (by omega), Nat.even_iff]
          omega
      · exact exists_two_horiz_neighbors i j hv (by omega) (by omega) (by omega) (by omega)
  obtain ⟨w₁, w₂, hne, h1, h2⟩ := htwo
  have hsub : ({w₁, w₂} : Finset (WallVertex n)) ⊆
      (wallGraph n).neighborFinset ⟨(i, j), hv⟩ := by
    intro w hw
    rw [Finset.mem_insert, Finset.mem_singleton] at hw
    rw [mem_neighborFinset]
    rcases hw with rfl | rfl <;> assumption
  have hle := Finset.card_le_card hsub
  rw [Finset.card_pair hne, card_neighborFinset_eq_degree] at hle
  exact hle

/-- For even `n ≥ 2`, every vertex of `PaperLib.SimpleGraph.wallGraph n` has degree `2` or `3`. -/
theorem wallGraph_degree_bounds_of_even {n : ℕ} (hn : 2 ≤ n) (heven : Even n)
    (v : WallVertex n) : 2 ≤ (wallGraph n).degree v ∧ (wallGraph n).degree v ≤ 3 :=
  ⟨two_le_wallGraph_degree_of_even hn heven v, wallGraph_degree_le_three n v⟩

private lemma wallGraph_reachable_row_le {n : ℕ} :
    ∀ (d : ℕ) (u v : WallVertex n), u.1.1 = v.1.1 →
      u.1.2.1 ≤ v.1.2.1 → v.1.2.1 - u.1.2.1 = d → (wallGraph n).Reachable u v
  | 0, u, v, hrow, hle, hd => by
    have hcol : u.1.2 = v.1.2 := Fin.ext (by omega)
    have huv : u = v := WallVertex.ext (Prod.ext hrow hcol)
    subst huv
    exact .refl _
  | d + 1, u, v, hrow, hle, hd => by
    have hv_lt : v.1.2.1 < 2 * n + 2 := v.1.2.isLt
    have hnext_lt : u.1.2.1 + 1 < 2 * n + 2 := by omega
    have hnext_valid : IsWallVertex n (u.1.1, ⟨u.1.2.1 + 1, hnext_lt⟩) := by
      rw [isWallVertex_iff]
      refine ⟨?_, ?_⟩
      · rintro ⟨hr0, hc0⟩
        have hv1 := v.2
        rw [isWallVertex_iff] at hv1
        have hrow' : v.1.1.1 = u.1.1.1 := congrArg Fin.val hrow.symm
        dsimp only at hr0 hc0
        exact hv1.1 ⟨hrow'.trans hr0, by omega⟩
      · rintro ⟨_, hcn⟩
        dsimp only at hcn
        omega
    let u' : WallVertex n := ⟨(u.1.1, ⟨u.1.2.1 + 1, hnext_lt⟩), hnext_valid⟩
    have hadj : (wallGraph n).Adj u u' := by
      rw [wallGraph_adj]
      exact Or.inl ⟨rfl, by dsimp [u']; omega⟩
    have hrest : (wallGraph n).Reachable u' v :=
      wallGraph_reachable_row_le d u' v hrow (by dsimp [u']; omega) (by dsimp [u']; omega)
    exact hadj.reachable.trans hrest

private lemma wallGraph_reachable_of_same_row {n : ℕ} {u v : WallVertex n}
    (hrow : u.1.1 = v.1.1) : (wallGraph n).Reachable u v := by
  rcases Nat.le_total u.1.2.1 v.1.2.1 with hle | hle
  · exact wallGraph_reachable_row_le (v.1.2.1 - u.1.2.1) u v hrow hle rfl
  · exact (wallGraph_reachable_row_le (u.1.2.1 - v.1.2.1) v u hrow.symm hle rfl).symm

private lemma wallGraph_colOne_valid {n : ℕ} (hn : 1 ≤ n) (r : ℕ) (hr : r < n + 1) :
    IsWallVertex n (⟨r, hr⟩, ⟨1, by omega⟩) :=
  isWallVertex_mk hr (by omega) (by omega) (by omega)

private lemma wallGraph_colTwo_valid {n : ℕ} (hn : 1 ≤ n) (r : ℕ) (hr : r < n + 1) :
    IsWallVertex n (⟨r, hr⟩, ⟨2, by omega⟩) :=
  isWallVertex_mk hr (by omega) (by omega) (by omega)

private lemma wallGraph_reachable_base_colOne {n : ℕ} (hn : 1 ≤ n) :
    ∀ (r : ℕ) (hr : r < n + 1),
      (wallGraph n).Reachable
        ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), wallGraph_colOne_valid hn 0 (by omega)⟩
        ⟨(⟨r, hr⟩, ⟨1, by omega⟩), wallGraph_colOne_valid hn r hr⟩
  | 0, hr => .refl _
  | r + 1, hr => by
    have hprev := wallGraph_reachable_base_colOne hn r (by omega)
    let p₁ : WallVertex n :=
      ⟨(⟨r, by omega⟩, ⟨1, by omega⟩), wallGraph_colOne_valid hn r (by omega)⟩
    let q₁ : WallVertex n :=
      ⟨(⟨r + 1, hr⟩, ⟨1, by omega⟩), wallGraph_colOne_valid hn (r + 1) hr⟩
    by_cases he : Even r
    · let p₂ : WallVertex n :=
        ⟨(⟨r, by omega⟩, ⟨2, by omega⟩), wallGraph_colTwo_valid hn r (by omega)⟩
      let q₂ : WallVertex n :=
        ⟨(⟨r + 1, hr⟩, ⟨2, by omega⟩), wallGraph_colTwo_valid hn (r + 1) hr⟩
      have hp : (wallGraph n).Reachable p₁ p₂ := wallGraph_reachable_of_same_row rfl
      have hadj : (wallGraph n).Adj p₂ q₂ := by
        rw [wallGraph_adj]
        refine Or.inr ⟨rfl, by dsimp [p₂, q₂]; omega, ?_⟩
        dsimp [p₂, q₂]
        rw [Nat.min_eq_left (by omega)]
        rcases he with ⟨t, ht⟩
        exact ⟨t + 1, by omega⟩
      have hq : (wallGraph n).Reachable q₂ q₁ := wallGraph_reachable_of_same_row rfl
      exact hprev.trans (hp.trans (hadj.reachable.trans hq))
    · have hadj : (wallGraph n).Adj p₁ q₁ := by
        rw [wallGraph_adj]
        refine Or.inr ⟨rfl, by dsimp [p₁, q₁]; omega, ?_⟩
        change Even (min r (r + 1) + 1)
        rw [Nat.min_eq_left (by omega), Nat.even_iff]
        have := mt Nat.even_iff.mpr he
        omega
      exact hprev.trans hadj.reachable

/-- For every `n ≥ 1`, `PaperLib.SimpleGraph.wallGraph n` is connected. -/
theorem wallGraph_connected {n : ℕ} (hn : 1 ≤ n) : (wallGraph n).Connected := by
  have hne : Nonempty (WallVertex n) := wallGraph_nonempty hn
  let base : WallVertex n :=
    ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), wallGraph_colOne_valid hn 0 (by omega)⟩
  have hreach : ∀ v : WallVertex n, (wallGraph n).Reachable base v := by
    intro v
    have hrow : (wallGraph n).Reachable base
        ⟨(v.1.1, ⟨1, by omega⟩), wallGraph_colOne_valid hn v.1.1.1 v.1.1.isLt⟩ :=
      wallGraph_reachable_base_colOne hn v.1.1.1 v.1.1.isLt
    have hcol : (wallGraph n).Reachable
        ⟨(v.1.1, ⟨1, by omega⟩), wallGraph_colOne_valid hn v.1.1.1 v.1.1.isLt⟩ v :=
      wallGraph_reachable_of_same_row rfl
    exact hrow.trans hcol
  exact ⟨fun u v ↦ (hreach u).symm.trans (hreach v)⟩

end DegreeAndConnectedness

/-! ### Grid minor containment and contraction -/

section GridMinors

/-- Every elementary wall graph `PaperLib.SimpleGraph.wallGraph n` is a minor of the
`(n + 1) × (2 * n + 2)` rectangular grid graph via the coordinate inclusion. -/
theorem wallGraph_isMinor_rectGridGraph (n : ℕ) :
    IsMinor (wallGraph n) (Combinatorics.Grid.rectGridGraph (n + 1) (2 * n + 2)) := by
  refine IsMinor.of_injective_of_adj (f := WallVertex.val) (fun _ _ h ↦ WallVertex.ext h)
    fun u v hadj ↦ ?_
  rw [wallGraph_adj] at hadj
  rw [Combinatorics.Grid.rectGridGraph_adj, Combinatorics.Grid.rectGridDist_def]
  rcases hadj with ⟨hr, hc⟩ | ⟨hc, hr, _⟩
  · rw [hr]
    simpa using hc
  · rw [hc]
    simpa using hr

/-- Rectangular grid graphs are monotone with respect to `SimpleGraph.IsMinor` in both
dimensions. -/
theorem rectGridGraph_le_isMinor {m₁ n₁ m₂ n₂ : ℕ} (hm : m₁ ≤ m₂) (hn : n₁ ≤ n₂) :
    IsMinor (Combinatorics.Grid.rectGridGraph m₁ n₁)
      (Combinatorics.Grid.rectGridGraph m₂ n₂) := by
  let f : Fin m₁ × Fin n₁ → Fin m₂ × Fin n₂ := fun p ↦ (Fin.castLE hm p.1, Fin.castLE hn p.2)
  have hfinj : Function.Injective f := by
    rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ heq
    simp only [f, Prod.mk.injEq] at heq
    exact Prod.ext (Fin.castLE_injective hm heq.1) (Fin.castLE_injective hn heq.2)
  refine IsMinor.of_injective_of_adj hfinj fun u v hadj ↦ ?_
  rw [Combinatorics.Grid.rectGridGraph_adj, Combinatorics.Grid.rectGridDist_def] at hadj ⊢
  simpa [f] using hadj

/-- Every elementary wall graph `PaperLib.SimpleGraph.wallGraph n` is a minor of the square
`(2 * n + 2) × (2 * n + 2)` rectangular grid graph. -/
theorem wallGraph_isMinor_square_rectGridGraph (n : ℕ) :
    IsMinor (wallGraph n) (Combinatorics.Grid.rectGridGraph (2 * n + 2) (2 * n + 2)) :=
  (wallGraph_isMinor_rectGridGraph n).trans (rectGridGraph_le_isMinor (by omega) le_rfl)

private lemma exists_wall_horiz_bridge {n : ℕ} (i k₁ k₂ : ℕ)
    (hi : i < n + 1) (_hk₁ : k₁ < n + 1) (hk₂ : k₂ < n + 1) (hstep : k₁ + 1 = k₂) :
    ∃ x : WallVertex n,
      (x.1.1 = ⟨i, hi⟩ ∧ (x.1.2.1 = 2 * k₁ ∨ x.1.2.1 = 2 * k₁ + 1)) ∧
      ∃ y : WallVertex n,
        (y.1.1 = ⟨i, hi⟩ ∧ (y.1.2.1 = 2 * k₂ ∨ y.1.2.1 = 2 * k₂ + 1)) ∧
        (wallGraph n).Adj x y := by
  let x : WallVertex n :=
    ⟨(⟨i, hi⟩, ⟨2 * k₁ + 1, by omega⟩), isWallVertex_mk hi (by omega) (by omega) (by omega)⟩
  let y : WallVertex n :=
    ⟨(⟨i, hi⟩, ⟨2 * k₂, by omega⟩), isWallVertex_mk hi (by omega) (by omega) (by omega)⟩
  refine ⟨x, ⟨rfl, Or.inr rfl⟩, y, ⟨rfl, Or.inl rfl⟩, ?_⟩
  rw [wallGraph_adj]
  exact Or.inl ⟨rfl, by dsimp [x, y]; omega⟩

private lemma exists_wall_vert_bridge {n : ℕ} (heven : Even n) (i₁ i₂ k : ℕ)
    (hi₁ : i₁ < n + 1) (hi₂ : i₂ < n + 1) (hk : k < n + 1) (hstep : i₁ + 1 = i₂) :
    ∃ x : WallVertex n,
      (x.1.1 = ⟨i₁, hi₁⟩ ∧ (x.1.2.1 = 2 * k ∨ x.1.2.1 = 2 * k + 1)) ∧
      ∃ y : WallVertex n,
        (y.1.1 = ⟨i₂, hi₂⟩ ∧ (y.1.2.1 = 2 * k ∨ y.1.2.1 = 2 * k + 1)) ∧
        (wallGraph n).Adj x y := by
  by_cases hi1_even : Even i₁
  · have hi2_ne_n : i₂ ≠ n := by
      rcases heven with ⟨m, hm⟩
      rcases hi1_even with ⟨t, ht⟩
      omega
    let x : WallVertex n :=
      ⟨(⟨i₁, hi₁⟩, ⟨2 * k, by omega⟩), isWallVertex_mk hi₁ (by omega) (by omega) (by omega)⟩
    let y : WallVertex n :=
      ⟨(⟨i₂, hi₂⟩, ⟨2 * k, by omega⟩), isWallVertex_mk hi₂ (by omega) (by omega) (by omega)⟩
    refine ⟨x, ⟨rfl, Or.inl rfl⟩, y, ⟨rfl, Or.inl rfl⟩, ?_⟩
    rw [wallGraph_adj]
    refine Or.inr ⟨rfl, by dsimp [x, y]; omega, ?_⟩
    dsimp [x, y]
    rw [Nat.min_eq_left (by omega)]
    rcases hi1_even with ⟨t, ht⟩
    exact ⟨t + k, by omega⟩
  · have hi1_ne0 : i₁ ≠ 0 := by
      rintro rfl
      exact hi1_even Even.zero
    let x : WallVertex n :=
      ⟨(⟨i₁, hi₁⟩, ⟨2 * k + 1, by omega⟩), isWallVertex_mk hi₁ (by omega) (by omega) (by omega)⟩
    let y : WallVertex n :=
      ⟨(⟨i₂, hi₂⟩, ⟨2 * k + 1, by omega⟩), isWallVertex_mk hi₂ (by omega) (by omega) (by omega)⟩
    refine ⟨x, ⟨rfl, Or.inr rfl⟩, y, ⟨rfl, Or.inr rfl⟩, ?_⟩
    rw [wallGraph_adj]
    refine Or.inr ⟨rfl, by dsimp [x, y]; omega, ?_⟩
    dsimp [x, y]
    rw [Nat.min_eq_left (by omega), Nat.even_iff]
    have := mt Nat.even_iff.mpr hi1_even
    omega

/-- For even `n ≥ 2`, contracting horizontal column pairs `{2 * k, 2 * k + 1}` in each row
exhibits `Combinatorics.Grid.rectGridGraph (n + 1) (n + 1)` as a minor of `wallGraph n`. -/
theorem isMinor_rectGridGraph_of_even_wallGraph {n : ℕ} (hn : 2 ≤ n) (heven : Even n) :
    IsMinor (Combinatorics.Grid.rectGridGraph (n + 1) (n + 1)) (wallGraph n) := by
  rw [isMinor_iff]
  let B : Fin (n + 1) × Fin (n + 1) → Set (WallVertex n) := fun g ↦
    {v : WallVertex n | v.1.1 = g.1 ∧ (v.1.2.1 = 2 * g.2.1 ∨ v.1.2.1 = 2 * g.2.1 + 1)}
  have hBne : ∀ g : Fin (n + 1) × Fin (n + 1), (B g).Nonempty := by
    rintro ⟨i, k⟩
    by_cases hcorner : i.1 = n ∧ k.1 = 0
    · exact ⟨⟨(i, ⟨1, by omega⟩), isWallVertex_mk i.isLt (by omega)
        (by omega) (by omega)⟩, by simp [B, hcorner.2]⟩
    · exact ⟨⟨(i, ⟨2 * k.1, by omega⟩), isWallVertex_mk i.isLt (by omega)
        (by omega) (by rintro ⟨h1, h2⟩; exact hcorner ⟨h1, by omega⟩)⟩, by simp [B]⟩
  refine ⟨B, ?_⟩
  rw [isMinorModel_iff]
  refine ⟨hBne, ?_, ?_, ?_⟩
  · intro g
    rw [connected_iff]
    have hne := hBne g
    refine ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ ?_, ⟨⟨hne.some, hne.some_mem⟩⟩⟩
    have hx' : x.1.1 = g.1 ∧ (x.1.2.1 = 2 * g.2.1 ∨ x.1.2.1 = 2 * g.2.1 + 1) := hx
    have hy' : y.1.1 = g.1 ∧ (y.1.2.1 = 2 * g.2.1 ∨ y.1.2.1 = 2 * g.2.1 + 1) := hy
    by_cases hcol : x.1.2.1 = y.1.2.1
    · have hxy : x = y := WallVertex.ext (Prod.ext (hx'.1.trans hy'.1.symm) (Fin.ext hcol))
      subst hxy
      exact .refl _
    · have hadj : ((wallGraph n).induce (B g)).Adj ⟨x, hx⟩ ⟨y, hy⟩ := by
        change (wallGraph n).Adj x y
        rw [wallGraph_adj]
        exact Or.inl ⟨hx'.1.trans hy'.1.symm, by omega⟩
      exact hadj.reachable
  · intro g₁ g₂ hne
    rw [Set.disjoint_left]
    intro v hv₁ hv₂
    have hv₁' : v.1.1 = g₁.1 ∧ (v.1.2.1 = 2 * g₁.2.1 ∨ v.1.2.1 = 2 * g₁.2.1 + 1) := hv₁
    have hv₂' : v.1.1 = g₂.1 ∧ (v.1.2.1 = 2 * g₂.2.1 ∨ v.1.2.1 = 2 * g₂.2.1 + 1) := hv₂
    apply hne
    exact Prod.ext (hv₁'.1.symm.trans hv₂'.1) (Fin.ext (by omega))
  · rintro ⟨i₁, k₁⟩ ⟨i₂, k₂⟩ hadj
    rw [Combinatorics.Grid.rectGridGraph_adj_iff] at hadj
    rcases hadj with ⟨hi, hk | hk⟩ | ⟨hk, hi | hi⟩
    · have hi' : i₁ = i₂ := hi
      subst hi'
      obtain ⟨x, hx, y, hy, hxy⟩ :=
        exists_wall_horiz_bridge i₁.1 k₁.1 k₂.1 i₁.isLt k₁.isLt k₂.isLt hk
      exact ⟨x, hx, y, hy, hxy⟩
    · have hi' : i₁ = i₂ := hi
      subst hi'
      obtain ⟨x, hx, y, hy, hxy⟩ :=
        exists_wall_horiz_bridge i₁.1 k₂.1 k₁.1 i₁.isLt k₂.isLt k₁.isLt hk
      exact ⟨y, hy, x, hx, hxy.symm⟩
    · have hk' : k₁ = k₂ := hk
      subst hk'
      obtain ⟨x, hx, y, hy, hxy⟩ :=
        exists_wall_vert_bridge heven i₁.1 i₂.1 k₁.1 i₁.isLt i₂.isLt k₁.isLt hi
      exact ⟨x, hx, y, hy, hxy⟩
    · have hk' : k₁ = k₂ := hk
      subst hk'
      obtain ⟨x, hx, y, hy, hxy⟩ :=
        exists_wall_vert_bridge heven i₂.1 i₁.1 k₁.1 i₂.isLt i₁.isLt k₁.isLt hi
      exact ⟨y, hy, x, hx, hxy.symm⟩

end GridMinors

/-! ### Treewidth forcing for subcubic wall subdivisions -/

section WallForcing

universe u

/-- Any graph containing the `(2 * n + 2) × (2 * n + 2)` rectangular grid graph as a minor
contains `PaperLib.SimpleGraph.wallGraph n` as a topological minor (subdivision). -/
theorem isTopologicalMinor_wallGraph_of_isMinor_rectGridGraph {V : Type*} {G : SimpleGraph V}
    {n : ℕ} (hmin : IsMinor (Combinatorics.Grid.rectGridGraph (2 * n + 2) (2 * n + 2)) G) :
    IsTopologicalMinor (wallGraph n) G :=
  (isMinor_iff_isTopologicalMinor_of_forall_degree_le_three
    (wallGraph_degree_le_three n)).mp
    ((wallGraph_isMinor_square_rectGridGraph n).trans hmin)

/-- Conditional transfer under standard Lean axioms: any `IsExcludedGridBound` forces
`PaperLib.SimpleGraph.wallGraph n` as a topological minor at the `(2 * n + 2) × (2 * n + 2)`
threshold. -/
theorem isTopologicalMinor_wallGraph_of_isExcludedGridBound {Cgrid cgrid : ℝ}
    (hgrid : IsExcludedGridBound.{u} Cgrid cgrid) (n : ℕ)
    {V : Type u} [Finite V] {G : SimpleGraph V}
    (htw : Cgrid * ((2 * n + 2 : ℕ) : ℝ) ^ cgrid ≤ (G.treewidth : ℝ)) :
    IsTopologicalMinor (wallGraph n) G := by
  rcases isEmpty_or_nonempty V with hE | hNE
  · have hbot : G = ⊥ := eq_bot_iff.mpr fun v ↦ isEmptyElim v
    have htw0 : (G.treewidth : ℝ) = 0 := by
      rw [treewidth_eq_zero_iff.mpr hbot]
      simp
    have hr1 : (1 : ℝ) ≤ ((2 * n + 2 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 1 ≤ 2 * n + 2)
    have hpow : (1 : ℝ) ≤ ((2 * n + 2 : ℕ) : ℝ) ^ cgrid :=
      Real.one_le_rpow hr1 hgrid.pos.le
    have hge1 : 1 ≤ Cgrid * ((2 * n + 2 : ℕ) : ℝ) ^ cgrid := by
      nlinarith [hgrid.one_le]
    linarith
  · exact isTopologicalMinor_wallGraph_of_isMinor_rectGridGraph
      (hgrid.isMinor_rectGridGraph G (by omega) htw)

/-- **Grid Forcing for Subcubic Wall Subdivisions**: for every `n ≥ 2`, there exists a treewidth
threshold `k : ℕ` such that every finite simple graph `G` with `k ≤ G.treewidth` contains the
order-`n` elementary wall `PaperLib.SimpleGraph.wallGraph n` as a topological minor
(subdivision). -/
@[megatheorem_corollary]
theorem exists_treewidth_bound_isTopologicalMinor_wallGraph :
    ∀ n : ℕ, 2 ≤ n →
      ∃ k : ℕ, ∀ {V : Type u} [Finite V] {G : SimpleGraph V},
        k ≤ G.treewidth → IsTopologicalMinor (wallGraph n) G := by
  obtain ⟨C, d, _, _, hforce⟩ := exists_chuzhoyTan_grid_forcing.{u}
  intro n _
  refine ⟨⌈C * ((2 * n + 2 : ℕ) : ℝ) ^ (9 : ℕ) *
    (max 1 (Real.log ((2 * n + 2 : ℕ) : ℝ))) ^ d⌉₊, fun {V} _ {G} htw ↦ ?_⟩
  apply isTopologicalMinor_wallGraph_of_isMinor_rectGridGraph
  apply hforce (by omega)
  exact (Nat.le_ceil _).trans (by exact_mod_cast htw)

/-- **Polynomial Treewidth Wall Forcing**: there exists a universal constant `C ≥ 1` such that for
every `n : ℕ` and every finite simple graph `G` with
`C * ((2 * n + 2 : ℕ) : ℝ) ^ (10 : ℝ) ≤ (G.treewidth : ℝ)`, `G` contains
`PaperLib.SimpleGraph.wallGraph n` as a topological minor (subdivision). -/
@[megatheorem_corollary]
theorem exists_poly_treewidth_bound_isTopologicalMinor_wallGraph :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ (n : ℕ) {V : Type u} [Finite V] {G : SimpleGraph V},
        C * ((2 * n + 2 : ℕ) : ℝ) ^ (10 : ℝ) ≤ (G.treewidth : ℝ) →
          IsTopologicalMinor (wallGraph n) G := by
  obtain ⟨C, hC⟩ := exists_isExcludedGridBound_ten.{u}
  exact ⟨C, hC.one_le, fun n {V} _ {G} htw ↦
    isTopologicalMinor_wallGraph_of_isExcludedGridBound hC n htw⟩

end WallForcing

/-! ### Concrete witnesses on `wallGraph 2` and acyclicity obstructions -/

section ConcreteWitnesses

/-- Concrete witness: every vertex of `PaperLib.SimpleGraph.wallGraph 2` has degree at most `3`. -/
theorem wallGraph_two_degree_le_three (v : WallVertex 2) :
    (wallGraph 2).degree v ≤ 3 :=
  wallGraph_degree_le_three 2 v

/-- Concrete witness: every vertex of `PaperLib.SimpleGraph.wallGraph 2` has degree at least `2`. -/
theorem two_le_wallGraph_two_degree (v : WallVertex 2) :
    2 ≤ (wallGraph 2).degree v :=
  two_le_wallGraph_degree_of_even (by omega) ⟨1, rfl⟩ v

/-- Concrete witness: every vertex of `PaperLib.SimpleGraph.wallGraph 2` has degree `2` or `3`. -/
theorem wallGraph_two_degree_bounds (v : WallVertex 2) :
    2 ≤ (wallGraph 2).degree v ∧ (wallGraph 2).degree v ≤ 3 :=
  ⟨two_le_wallGraph_two_degree v, wallGraph_two_degree_le_three v⟩

/-- Concrete witness: `PaperLib.SimpleGraph.wallGraph 2` is connected. -/
theorem wallGraph_two_connected : (wallGraph 2).Connected :=
  wallGraph_connected (by omega)

/-- Concrete witness: the `3 × 3` rectangular grid graph is a minor of
`PaperLib.SimpleGraph.wallGraph 2`. -/
theorem isMinor_rectGridGraph_three_wallGraph_two :
    IsMinor (Combinatorics.Grid.rectGridGraph 3 3) (wallGraph 2) :=
  isMinor_rectGridGraph_of_even_wallGraph (by omega) ⟨1, rfl⟩

/-- For every `n ≥ 2`, `PaperLib.SimpleGraph.wallGraph n` contains an explicit `6`-cycle around the
top-left brick `(0, 0) - (0, 1) - (0, 2) - (1, 2) - (1, 1) - (1, 0) - (0, 0)`. -/
theorem exists_isCycle_six_wallGraph {n : ℕ} (hn : 2 ≤ n) :
    ∃ (v : WallVertex n) (c : (wallGraph n).Walk v v), c.IsCycle ∧ c.length = 6 := by
  let v₀ : WallVertex n :=
    ⟨(⟨0, by omega⟩, ⟨0, by omega⟩), isWallVertex_mk (by omega) (by omega) (by omega) (by omega)⟩
  let v₁ : WallVertex n :=
    ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), isWallVertex_mk (by omega) (by omega) (by omega) (by omega)⟩
  let v₂ : WallVertex n :=
    ⟨(⟨0, by omega⟩, ⟨2, by omega⟩), isWallVertex_mk (by omega) (by omega) (by omega) (by omega)⟩
  let v₃ : WallVertex n :=
    ⟨(⟨1, by omega⟩, ⟨2, by omega⟩), isWallVertex_mk (by omega) (by omega) (by omega) (by omega)⟩
  let v₄ : WallVertex n :=
    ⟨(⟨1, by omega⟩, ⟨1, by omega⟩), isWallVertex_mk (by omega) (by omega) (by omega) (by omega)⟩
  let v₅ : WallVertex n :=
    ⟨(⟨1, by omega⟩, ⟨0, by omega⟩), isWallVertex_mk (by omega) (by omega) (by omega) (by omega)⟩
  have h01 : (wallGraph n).Adj v₀ v₁ := by
    rw [wallGraph_adj]
    exact Or.inl ⟨rfl, rfl⟩
  have h12 : (wallGraph n).Adj v₁ v₂ := by
    rw [wallGraph_adj]
    exact Or.inl ⟨rfl, rfl⟩
  have h23 : (wallGraph n).Adj v₂ v₃ := by
    rw [wallGraph_adj]
    exact Or.inr ⟨rfl, rfl, ⟨1, rfl⟩⟩
  have h34 : (wallGraph n).Adj v₃ v₄ := by
    rw [wallGraph_adj]
    exact Or.inl ⟨rfl, rfl⟩
  have h45 : (wallGraph n).Adj v₄ v₅ := by
    rw [wallGraph_adj]
    exact Or.inl ⟨rfl, rfl⟩
  have h50 : (wallGraph n).Adj v₅ v₀ := by
    rw [wallGraph_adj]
    exact Or.inr ⟨rfl, rfl, ⟨0, rfl⟩⟩
  let c : (wallGraph n).Walk v₀ v₀ :=
    .cons h01 (.cons h12 (.cons h23 (.cons h34 (.cons h45 (.cons h50 .nil)))))
  refine ⟨v₀, c, ?_, rfl⟩
  let coord : WallVertex n → ℕ × ℕ := fun w ↦ (w.1.1.1, w.1.2.1)
  have hsupp_nodup : c.support.tail.Nodup := by
    apply List.Nodup.of_map coord
    have hmap : c.support.tail.map coord =
        [(0, 1), (0, 2), (1, 2), (1, 1), (1, 0), (0, 0)] := rfl
    rw [hmap]
    decide
  have hedges_nodup : c.edges.Nodup := by
    apply List.Nodup.of_map (Sym2.map coord)
    have hmap : c.edges.map (Sym2.map coord) =
        [s((0, 0), (0, 1)), s((0, 1), (0, 2)), s((0, 2), (1, 2)),
         s((1, 2), (1, 1)), s((1, 1), (1, 0)), s((1, 0), (0, 0))] := rfl
    rw [hmap]
    decide
  exact ⟨⟨⟨hedges_nodup⟩, by simp [c]⟩, hsupp_nodup⟩

/-- For every `n ≥ 2`, `PaperLib.SimpleGraph.wallGraph n` is not acyclic. -/
theorem not_isAcyclic_wallGraph {n : ℕ} (hn : 2 ≤ n) : ¬ (wallGraph n).IsAcyclic := by
  intro hacyc
  obtain ⟨v, c, hc, _⟩ := exists_isCycle_six_wallGraph hn
  exact hacyc c hc

/-- Concrete witness: `PaperLib.SimpleGraph.wallGraph 2` is not acyclic. -/
theorem not_isAcyclic_wallGraph_two : ¬ (wallGraph 2).IsAcyclic :=
  not_isAcyclic_wallGraph (by omega)

/-- No acyclic simple graph (forest) contains `PaperLib.SimpleGraph.wallGraph n` (`n ≥ 2`) as a
topological minor. -/
theorem not_isTopologicalMinor_wallGraph_of_isAcyclic {V : Type*} {G : SimpleGraph V}
    (hG : G.IsAcyclic) {n : ℕ} (hn : 2 ≤ n) : ¬ IsTopologicalMinor (wallGraph n) G := by
  intro htop
  obtain ⟨_, c, hc, _⟩ := exists_isCycle_six_wallGraph hn
  have hK3 : IsMinor (completeGraph (Fin 3)) (wallGraph n) := hc.isMinor_completeGraph_fin3
  exact isAcyclic_iff_not_isMinor_completeGraph_fin3.mp hG (hK3.trans htop.isMinor)

/-- Concrete witness: no acyclic simple graph (tree or forest) contains
`PaperLib.SimpleGraph.wallGraph 2` as a topological minor. -/
theorem not_isTopologicalMinor_wallGraph_two_of_isAcyclic {V : Type*} {G : SimpleGraph V}
    (hG : G.IsAcyclic) : ¬ IsTopologicalMinor (wallGraph 2) G :=
  not_isTopologicalMinor_wallGraph_of_isAcyclic hG (by omega)

end ConcreteWitnesses

end PaperLib.SimpleGraph
