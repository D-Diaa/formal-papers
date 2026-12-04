module

public import PaperLib.Combinatorics.Grid.FlatRectGrid
public import PaperLib.Combinatorics.SlidingPuzzle.Holonomy

import PaperLib.Combinatorics.SlidingPuzzle.OddCycle
import PaperLib.Combinatorics.SlidingPuzzle.RectGrid

/-!
# Concrete Non-Vacuity and Hypothesis-Separation Witnesses for Graph Sliding Puzzles

This module gathers concrete finite-graph non-vacuity, non-tautology, and hypothesis-separation
witnesses corresponding:

1. **Positive and negative witnesses for `Equiv.Perm.ThreeCyclesIn` on `Fin 4`
   (`prop:sp_witnesses_c4(1)`)**:
   - `Equiv.Perm.threeCyclesIn_alternatingGroup_fin_four`,
     `Equiv.Perm.not_threeCyclesIn_bot_fin_four`.
2. **Concrete non-vacuity and non-tautology witnesses on `cycleGraph 4`
   (`prop:sp_witnesses_c4(2)`)**:
   - Concrete statements directly on `SimpleGraph.cycleGraph 4`:
     `SimpleGraph.cycleGraph_four_isBipartite`, `SimpleGraph.isSlidingStep_cycleGraph_four`,
     `SimpleGraph.not_isSlidingStep_cycleGraph_four`,
     `SimpleGraph.slidingReachable_cycleGraph_four_ne`,
     `SimpleGraph.not_slidingReachable_cycleGraph_four`,
     `SimpleGraph.threeCycle_mem_returnBlankSubgroup_cycleGraph_four`,
     `SimpleGraph.notMem_returnBlankSubgroup_swap_cycleGraph_four`,
     `SimpleGraph.returnBlankSubgroup_cycleGraph_four_eq_alt`,
     `SimpleGraph.isPosOfLabelStep_cycleGraph_four`,
     `SimpleGraph.not_isPosOfLabelStep_cycleGraph_four`,
     `SimpleGraph.posOfLabelReachable_cycleGraph_four_ne`,
     `SimpleGraph.not_posOfLabelReachable_cycleGraph_four`,
   - Together with their existential `Fin 4` corollaries (`SimpleGraph.exists_isSlidingStep_fin4`,
     etc.).
3. **Hypothesis-separation witnesses (`P₄`, `K₃`, `C₅`, pan graph, `C₆`, and `K₂ ⊔ K₂`)
   (`prop:sp_witnesses_separation`)**:
   - `Combinatorics.Grid.exists_even_not_mem_returnBlankSubgroup_path_four`: sharpness of
     $2 \le m, 2 \le n$ on `rectGridGraph 1 4`.
   - `Combinatorics.Grid.exists_odd_mem_returnBlankSubgroup_completeGraph_three`: odd holonomy on
     non-bipartite $K_3$.
   - `Combinatorics.Grid.exists_odd_mem_returnBlankSubgroup_cycleGraph_five`: odd $4$-cycle
     holonomy on $C_5$.
   - `SimpleGraph.panGraphFive`, `SimpleGraph.connected_panGraphFive`,
     `SimpleGraph.isBipartite_panGraphFive`,
     `SimpleGraph.fourCycle_mem_returnBlankSubgroup_panGraphFive`,
     `SimpleGraph.threeCycle_notMem_returnBlankSubgroup_panGraphFive`, and
     `Combinatorics.Grid.exists_even_not_mem_returnBlankSubgroup_panGraph_five`: sharpness of
     ear-extension cut-vertex absence even when $|S| \ge 3$ and a $4$-cycle is present, on the
     $5$-vertex pan graph.
   - `Combinatorics.Grid.exists_even_not_mem_returnBlankSubgroup_cycleGraph_six`: sharpness beyond
     $2$-connectivity and bipartiteness on $C_6$.
   - `SimpleGraph.k2DisjointK2`, `SimpleGraph.not_connected_k2DisjointK2`,
     `SimpleGraph.isBipartite_k2DisjointK2`, `SimpleGraph.bipartiteSignInv_eq_one_k2DisjointK2`,
     `SimpleGraph.not_slidingReachable_k2DisjointK2`, and
     `Combinatorics.Grid.exists_disconnected_bipartite_unreachable_even`: sharpness of connectedness
     on $K_2 \sqcup K_2$.
4. **Concrete rectangular grid witnesses (`rectGridGraph 2 2` and `flatRectGridGraph 3 3`)
   (`prop:sp_witnesses_grid`)**:
   - Single-step legal vs. diagonal/row-wrap illegal moves, multi-step reachability of row-wrap
     moves, $8$-puzzle solvability/unsolvability, and exact component counts (`12` and `181440`).

## Main declarations

- `Equiv.Perm.threeCyclesIn_alternatingGroup_fin_four`,
  `Equiv.Perm.not_threeCyclesIn_bot_fin_four`
- `SimpleGraph.cycleGraph_four_isBipartite`, `SimpleGraph.isSlidingStep_cycleGraph_four`,
  `SimpleGraph.not_isSlidingStep_cycleGraph_four`,
  `SimpleGraph.slidingReachable_cycleGraph_four_ne`,
  `SimpleGraph.not_slidingReachable_cycleGraph_four`,
  `SimpleGraph.threeCycle_mem_returnBlankSubgroup_cycleGraph_four`,
  `SimpleGraph.notMem_returnBlankSubgroup_swap_cycleGraph_four`,
  `SimpleGraph.returnBlankSubgroup_cycleGraph_four_eq_alt`,
  `SimpleGraph.isPosOfLabelStep_cycleGraph_four`,
  `SimpleGraph.not_isPosOfLabelStep_cycleGraph_four`,
  `SimpleGraph.posOfLabelReachable_cycleGraph_four_ne`,
  `SimpleGraph.not_posOfLabelReachable_cycleGraph_four`
- `SimpleGraph.exists_isSlidingStep_fin4`, `SimpleGraph.exists_not_isSlidingStep_fin4`,
  `SimpleGraph.exists_slidingReachable_ne_fin4`, `SimpleGraph.exists_not_slidingReachable_fin4`,
  `SimpleGraph.exists_isPosOfLabelStep_fin4`, `SimpleGraph.exists_not_isPosOfLabelStep_fin4`,
  `SimpleGraph.exists_posOfLabelReachable_ne_fin4`,
  `SimpleGraph.exists_not_posOfLabelReachable_fin4`,
  `SimpleGraph.exists_nontrivial_mem_returnBlankSubgroup_fin4`,
  `SimpleGraph.exists_notMem_returnBlankSubgroup_fix_fin4`,
  `SimpleGraph.exists_connected_isBipartite_returnBlankSubgroup_eq_alt_fin4`
- `SimpleGraph.panGraphFive`, `SimpleGraph.panGraphFive_def`,
  `SimpleGraph.connected_panGraphFive`, `SimpleGraph.isBipartite_panGraphFive`,
  `SimpleGraph.fourCycle_mem_returnBlankSubgroup_panGraphFive`,
  `SimpleGraph.threeCycle_notMem_returnBlankSubgroup_panGraphFive`,
  `SimpleGraph.k2DisjointK2`, `SimpleGraph.k2DisjointK2_def`,
  `SimpleGraph.not_connected_k2DisjointK2`, `SimpleGraph.isBipartite_k2DisjointK2`,
  `SimpleGraph.bipartiteSignInv_eq_one_k2DisjointK2`,
  `SimpleGraph.not_slidingReachable_k2DisjointK2`
- `Combinatorics.Grid.exists_even_not_mem_returnBlankSubgroup_path_four`,
  `Combinatorics.Grid.exists_odd_mem_returnBlankSubgroup_completeGraph_three`,
  `Combinatorics.Grid.exists_odd_mem_returnBlankSubgroup_cycleGraph_five`,
  `Combinatorics.Grid.exists_even_not_mem_returnBlankSubgroup_panGraph_five`,
  `Combinatorics.Grid.exists_even_not_mem_returnBlankSubgroup_cycleGraph_six`,
  `Combinatorics.Grid.exists_disconnected_bipartite_unreachable_even`
- `Combinatorics.Grid.isSlidingStep_rectGridGraph_two_two`,
  `Combinatorics.Grid.not_isSlidingStep_diag_rectGridGraph_two_two`,
  `Combinatorics.Grid.slidingReachable_threeCycle_rectGridGraph_two_two`,
  `Combinatorics.Grid.not_slidingReachable_swap_rectGridGraph_two_two`,
  `Combinatorics.Grid.not_slidingReachable_diag_rectGridGraph_two_two`,
  `Combinatorics.Grid.slidingReachable_diag_swap_rectGridGraph_two_two`,
  `Combinatorics.Grid.card_slidingReachable_rectGridGraph_two_two_one`,
  `Combinatorics.Grid.isSlidingStep_flatRectGridGraph_three_three`,
  `Combinatorics.Grid.not_isSlidingStep_rowWrap_flatRectGridGraph_three_three`,
  `Combinatorics.Grid.slidingReachable_rowWrap_flatRectGridGraph_three_three`,
  `Combinatorics.Grid.slidingReachable_threeCycle_flatRectGridGraph_three_three`,
  `Combinatorics.Grid.not_slidingReachable_swap_flatRectGridGraph_three_three`,
  `Combinatorics.Grid.not_slidingReachable_corner_flatRectGridGraph_three_three`,
  `Combinatorics.Grid.slidingReachable_corner_swap_flatRectGridGraph_three_three`,
  `Combinatorics.Grid.card_slidingReachable_flatRectGridGraph_three_three_one`
-/

@[expose] public section

namespace Equiv.Perm

section ThreeCyclesWitnesses

/-- Positive witness for `Equiv.Perm.ThreeCyclesIn` on the nontrivial type `Fin 4`:
`alternatingGroup (Fin 4)` contains every `3`-cycle on `Set.univ`. -/
theorem threeCyclesIn_alternatingGroup_fin_four :
    ThreeCyclesIn (alternatingGroup (Fin 4)) _root_.Set.univ := by
  rw [threeCyclesIn_iff]
  intro a _ b _ c _ hab hbc _
  rw [mem_alternatingGroup, map_mul, sign_swap hab, sign_swap hbc]
  decide

/-- Negative witness for `Equiv.Perm.ThreeCyclesIn` on `Fin 4`: the trivial subgroup `⊥` fails
`3`-cycle closure on `Set.univ`. -/
theorem not_threeCyclesIn_bot_fin_four :
    ¬ ThreeCyclesIn (⊥ : Subgroup (Equiv.Perm (Fin 4))) _root_.Set.univ := by
  rw [threeCyclesIn_iff]
  intro h
  have hmem : Equiv.swap (0 : Fin 4) 1 * Equiv.swap 1 2 ∈ (⊥ : Subgroup (Equiv.Perm (Fin 4))) :=
    h 0 trivial 1 trivial 2 trivial (by decide) (by decide) (by decide)
  rw [Subgroup.mem_bot] at hmem
  have hval := congrArg (fun f : Equiv.Perm (Fin 4) ↦ f 0) hmem
  revert hval
  decide

end ThreeCyclesWitnesses

end Equiv.Perm

namespace SimpleGraph

section Fin4Witnesses

private lemma cycleGraph_four_adj_01 : (cycleGraph 4).Adj (0 : Fin 4) 1 := by
  rw [cycleGraph_adj]; decide

private lemma cycleGraph_four_adj_12 : (cycleGraph 4).Adj (1 : Fin 4) 2 := by
  rw [cycleGraph_adj]; decide

private lemma cycleGraph_four_adj_23 : (cycleGraph 4).Adj (2 : Fin 4) 3 := by
  rw [cycleGraph_adj]; decide

private lemma cycleGraph_four_adj_30 : (cycleGraph 4).Adj (3 : Fin 4) 0 := by
  rw [cycleGraph_adj]; decide

private lemma cycleGraph_four_connected : (cycleGraph 4).Connected := by
  refine Connected.mk fun u v ↦ ?_
  have h0 : ∀ x : Fin 4, (cycleGraph 4).Reachable 0 x := by
    intro x
    fin_cases x
    · exact Reachable.refl 0
    · exact cycleGraph_four_adj_01.reachable
    · exact cycleGraph_four_adj_01.reachable.trans cycleGraph_four_adj_12.reachable
    · exact cycleGraph_four_adj_30.symm.reachable
  exact (h0 u).symm.trans (h0 v)

/-- The `4`-cycle `cycleGraph 4` is bipartite. -/
theorem cycleGraph_four_isBipartite : (cycleGraph 4).IsBipartite := by
  refine ⟨Coloring.mk (fun i : Fin 4 ↦ ⟨i.1 % 2, Nat.mod_lt _ (by decide)⟩) ?_⟩
  intro u v huv
  rw [cycleGraph_adj] at huv
  fin_cases u <;> fin_cases v <;> revert huv <;> decide

/-- Positive single-step witness on `cycleGraph 4`: `(0 1)` is a legal sliding step from `1` with
blank `0`. -/
theorem isSlidingStep_cycleGraph_four :
    (cycleGraph 4).IsSlidingStep (0 : Fin 4) 1 (Equiv.swap 0 1) :=
  isSlidingStep_perm_iff_mul_swap.mpr ⟨0, 1, cycleGraph_four_adj_01, rfl, (one_mul _).symm⟩

/-- Negative single-step witness on `cycleGraph 4`: `(1 2)` is not a legal sliding step from `1`
with blank `0`. -/
theorem not_isSlidingStep_cycleGraph_four :
    ¬ (cycleGraph 4).IsSlidingStep (0 : Fin 4) 1 (Equiv.swap 1 2) := by
  intro h
  exact cycleGraph_four_isBipartite.not_slidingReachable_swap_mul (blank := (0 : Fin 4))
    (C := (1 : Equiv.Perm (Fin 4))) (t₁ := (1 : Fin 4)) (t₂ := (2 : Fin 4))
    (by decide) (by decide) (by decide) (by simpa using h.slidingReachable)

/-- Positive nontrivial reachability witness on `cycleGraph 4`: `(0 1) ≠ 1` is sliding-reachable
from `1` with blank `0`. -/
theorem slidingReachable_cycleGraph_four_ne :
    (1 : Equiv.Perm (Fin 4)) ≠ Equiv.swap 0 1 ∧
      (cycleGraph 4).SlidingReachable (0 : Fin 4) 1 (Equiv.swap 0 1) := by
  refine ⟨fun h ↦ ?_, isSlidingStep_cycleGraph_four.slidingReachable⟩
  have h0 := congrArg (fun π : Equiv.Perm (Fin 4) ↦ π 0) h
  simp at h0

/-- Negative reachability witness on `cycleGraph 4`: `(1 2)` is not sliding-reachable from `1` with
blank `0`. -/
theorem not_slidingReachable_cycleGraph_four :
    ¬ (cycleGraph 4).SlidingReachable (0 : Fin 4) 1 (Equiv.swap 1 2) := by
  simpa using cycleGraph_four_isBipartite.not_slidingReachable_swap_mul (blank := (0 : Fin 4))
    (C := (1 : Equiv.Perm (Fin 4))) (t₁ := (1 : Fin 4)) (t₂ := (2 : Fin 4))
    (by decide) (by decide) (by decide)

/-- Positive return-blank holonomy witness on `cycleGraph 4`: the nontrivial `3`-cycle `(1 2)(2 3)`
lies in `(cycleGraph 4).returnBlankSubgroup 0`. -/
theorem threeCycle_mem_returnBlankSubgroup_cycleGraph_four :
    (Equiv.swap (1 : Fin 4) 2 * Equiv.swap 2 3 : Equiv.Perm (Fin 4)) ≠ 1 ∧
      Equiv.swap (1 : Fin 4) 2 * Equiv.swap 2 3 ∈ (cycleGraph 4).returnBlankSubgroup 0 := by
  refine ⟨fun h ↦ ?_, fourCycle_threeCycle_mem_returnBlankSubgroup (by decide)
    cycleGraph_four_adj_01 cycleGraph_four_adj_12 cycleGraph_four_adj_23
    cycleGraph_four_adj_30⟩
  have h1 := congrArg (fun π : Equiv.Perm (Fin 4) ↦ π 1) h
  exact (by decide :
    ((Equiv.swap (1 : Fin 4) 2 * Equiv.swap (2 : Fin 4) 3 : Equiv.Perm (Fin 4)) 1) ≠ 1) h1

/-- Negative return-blank holonomy witness on `cycleGraph 4`: the `0`-fixing transposition `(1 2)`
does not lie in `(cycleGraph 4).returnBlankSubgroup 0`. -/
theorem notMem_returnBlankSubgroup_swap_cycleGraph_four :
    Equiv.swap (1 : Fin 4) 2 ∉ (cycleGraph 4).returnBlankSubgroup 0 := by
  intro hmem
  have hAlt :=
    cycleGraph_four_isBipartite.returnBlankSubgroup_le_alternatingGroup
      (u₀ := (0 : Fin 4)) hmem
  rw [Equiv.Perm.mem_alternatingGroup, Equiv.Perm.sign_swap (by decide)] at hAlt
  exact absurd hAlt (by decide)

/-- Exact alternating-stabilizer identification on `cycleGraph 4`:
`σ ∈ (cycleGraph 4).returnBlankSubgroup 0 ↔ σ ∈ alternatingGroup (Fin 4) ∧ σ 0 = 0`. -/
theorem returnBlankSubgroup_cycleGraph_four_eq_alt (σ : Equiv.Perm (Fin 4)) :
    σ ∈ (cycleGraph 4).returnBlankSubgroup 0 ↔ σ ∈ alternatingGroup (Fin 4) ∧ σ 0 = 0 := by
  have h123 : Equiv.swap (1 : Fin 4) 2 * Equiv.swap 2 3 ∈ (cycleGraph 4).returnBlankSubgroup 0 :=
    threeCycle_mem_returnBlankSubgroup_cycleGraph_four.2
  have h3 : Equiv.Perm.ThreeCyclesIn ((cycleGraph 4).returnBlankSubgroup 0)
      {x : Fin 4 | x ≠ 0} := by
    have hsub : ({x : Fin 4 | x ≠ 0} : Set (Fin 4)) ⊆ {(1 : Fin 4), 2, 3} := by
      intro x hx
      fin_cases x <;> simp at hx ⊢
    exact (Equiv.Perm.ThreeCyclesIn.of_triple (by decide) (by decide) (by decide) h123).mono hsub
  exact mem_returnBlankSubgroup_iff_alt_and_fix_of_threeCycles cycleGraph_four_isBipartite h3

/-- Positive position-of-label single-step witness on `cycleGraph 4`. -/
theorem isPosOfLabelStep_cycleGraph_four :
    (cycleGraph 4).IsPosOfLabelStep (0 : Fin 4) 1 (Equiv.swap 0 1) := by
  rw [isPosOfLabelStep_iff_isSlidingStep_inv, inv_one, Equiv.swap_inv]
  exact isSlidingStep_cycleGraph_four

/-- Negative position-of-label single-step witness on `cycleGraph 4`. -/
theorem not_isPosOfLabelStep_cycleGraph_four :
    ¬ (cycleGraph 4).IsPosOfLabelStep (0 : Fin 4) 1 (Equiv.swap 1 2) := by
  rw [isPosOfLabelStep_iff_isSlidingStep_inv, inv_one, Equiv.swap_inv]
  exact not_isSlidingStep_cycleGraph_four

/-- Positive nontrivial position-of-label reachability witness on `cycleGraph 4`. -/
theorem posOfLabelReachable_cycleGraph_four_ne :
    (1 : Equiv.Perm (Fin 4)) ≠ Equiv.swap 0 1 ∧
      (cycleGraph 4).PosOfLabelReachable (0 : Fin 4) 1 (Equiv.swap 0 1) := by
  refine ⟨slidingReachable_cycleGraph_four_ne.1, ?_⟩
  rw [posOfLabelReachable_iff_slidingReachable_inv, inv_one, Equiv.swap_inv]
  exact slidingReachable_cycleGraph_four_ne.2

/-- Negative position-of-label reachability witness on `cycleGraph 4`. -/
theorem not_posOfLabelReachable_cycleGraph_four :
    ¬ (cycleGraph 4).PosOfLabelReachable (0 : Fin 4) 1 (Equiv.swap 1 2) := by
  rw [posOfLabelReachable_iff_slidingReachable_inv, inv_one, Equiv.swap_inv]
  exact not_slidingReachable_cycleGraph_four

/-- Positive non-vacuity witness for `SimpleGraph.IsSlidingStep` on `[Nontrivial]` `Fin 4`. -/
theorem exists_isSlidingStep_fin4 :
    ∃ (G : SimpleGraph (Fin 4)) (c₁ c₂ : Equiv.Perm (Fin 4)),
      G.IsSlidingStep (0 : Fin 4) c₁ c₂ :=
  ⟨cycleGraph 4, 1, Equiv.swap 0 1, isSlidingStep_cycleGraph_four⟩

/-- Negative non-tautology witness for `SimpleGraph.IsSlidingStep` on `[Nontrivial]` `Fin 4`. -/
theorem exists_not_isSlidingStep_fin4 :
    ∃ (G : SimpleGraph (Fin 4)) (c₁ c₂ : Equiv.Perm (Fin 4)),
      ¬ G.IsSlidingStep (0 : Fin 4) c₁ c₂ :=
  ⟨cycleGraph 4, 1, Equiv.swap 1 2, not_isSlidingStep_cycleGraph_four⟩

/-- Positive nontrivial witness for `SimpleGraph.SlidingReachable` on `[Nontrivial]` `Fin 4`. -/
theorem exists_slidingReachable_ne_fin4 :
    ∃ (G : SimpleGraph (Fin 4)) (c₁ c₂ : Equiv.Perm (Fin 4)),
      c₁ ≠ c₂ ∧ G.SlidingReachable (0 : Fin 4) c₁ c₂ :=
  ⟨cycleGraph 4, 1, Equiv.swap 0 1, slidingReachable_cycleGraph_four_ne⟩

/-- Negative non-tautology witness for `SimpleGraph.SlidingReachable` on `[Nontrivial]` `Fin 4`. -/
theorem exists_not_slidingReachable_fin4 :
    ∃ (G : SimpleGraph (Fin 4)) (c₁ c₂ : Equiv.Perm (Fin 4)),
      ¬ G.SlidingReachable (0 : Fin 4) c₁ c₂ :=
  ⟨cycleGraph 4, 1, Equiv.swap 1 2, not_slidingReachable_cycleGraph_four⟩

/-- Positive nontrivial witness for `SimpleGraph.returnBlankSubgroup` on `[Nontrivial]` `Fin 4`. -/
theorem exists_nontrivial_mem_returnBlankSubgroup_fin4 :
    ∃ (G : SimpleGraph (Fin 4)) (σ : Equiv.Perm (Fin 4)),
      σ ≠ 1 ∧ σ ∈ G.returnBlankSubgroup (0 : Fin 4) :=
  ⟨cycleGraph 4, Equiv.swap 1 2 * Equiv.swap 2 3,
    threeCycle_mem_returnBlankSubgroup_cycleGraph_four⟩

/-- Negative witness showing a connected bipartite graph on `Fin 4` admits a basepoint-fixing
permutation outside `returnBlankSubgroup`. -/
theorem exists_notMem_returnBlankSubgroup_fix_fin4 :
    ∃ (G : SimpleGraph (Fin 4)) (σ : Equiv.Perm (Fin 4)),
      G.Connected ∧ G.IsBipartite ∧ σ 0 = 0 ∧ σ ∉ G.returnBlankSubgroup (0 : Fin 4) :=
  ⟨cycleGraph 4, Equiv.swap 1 2, cycleGraph_four_connected,
    cycleGraph_four_isBipartite, by decide, notMem_returnBlankSubgroup_swap_cycleGraph_four⟩

/-- Active witness on `Fin 4` satisfying the hypotheses of the alternating solvability criterion:
`cycleGraph 4` is connected and bipartite, and its return-blank holonomy subgroup at `0` equals
the subgroup of even permutations fixing `0`. -/
theorem exists_connected_isBipartite_returnBlankSubgroup_eq_alt_fin4 :
    ∃ G : SimpleGraph (Fin 4), G.Connected ∧ G.IsBipartite ∧
      ∀ σ, σ ∈ G.returnBlankSubgroup (0 : Fin 4) ↔ σ ∈ alternatingGroup (Fin 4) ∧ σ 0 = 0 :=
  ⟨cycleGraph 4, cycleGraph_four_connected, cycleGraph_four_isBipartite,
    returnBlankSubgroup_cycleGraph_four_eq_alt⟩

/-- Positive non-vacuity witness for `SimpleGraph.IsPosOfLabelStep` on `[Nontrivial]` `Fin 4`. -/
theorem exists_isPosOfLabelStep_fin4 :
    ∃ (G : SimpleGraph (Fin 4)) (τ₁ τ₂ : Equiv.Perm (Fin 4)),
      G.IsPosOfLabelStep (0 : Fin 4) τ₁ τ₂ :=
  ⟨cycleGraph 4, 1, Equiv.swap 0 1, isPosOfLabelStep_cycleGraph_four⟩

/-- Negative non-tautology witness for `SimpleGraph.IsPosOfLabelStep` on `[Nontrivial]` `Fin 4`. -/
theorem exists_not_isPosOfLabelStep_fin4 :
    ∃ (G : SimpleGraph (Fin 4)) (τ₁ τ₂ : Equiv.Perm (Fin 4)),
      ¬ G.IsPosOfLabelStep (0 : Fin 4) τ₁ τ₂ :=
  ⟨cycleGraph 4, 1, Equiv.swap 1 2, not_isPosOfLabelStep_cycleGraph_four⟩

/-- Positive nontrivial witness for `SimpleGraph.PosOfLabelReachable` on `[Nontrivial]` `Fin 4`. -/
theorem exists_posOfLabelReachable_ne_fin4 :
    ∃ (G : SimpleGraph (Fin 4)) (τ₁ τ₂ : Equiv.Perm (Fin 4)),
      τ₁ ≠ τ₂ ∧ G.PosOfLabelReachable (0 : Fin 4) τ₁ τ₂ :=
  ⟨cycleGraph 4, 1, Equiv.swap 0 1, posOfLabelReachable_cycleGraph_four_ne⟩

/-- Negative non-tautology witness for `SimpleGraph.PosOfLabelReachable` on `[Nontrivial]`
`Fin 4`. -/
theorem exists_not_posOfLabelReachable_fin4 :
    ∃ (G : SimpleGraph (Fin 4)) (τ₁ τ₂ : Equiv.Perm (Fin 4)),
      ¬ G.PosOfLabelReachable (0 : Fin 4) τ₁ τ₂ :=
  ⟨cycleGraph 4, 1, Equiv.swap 1 2, not_posOfLabelReachable_cycleGraph_four⟩

end Fin4Witnesses

end SimpleGraph

namespace Combinatorics.Grid

section SeparationWitnesses

private lemma path_four_walk_order_preserving :
    ∀ {u v : Fin 1 × Fin 4} (w : (rectGridGraph 1 4).Walk u v)
      (a b : Fin 1 × Fin 4), a ≠ v → b ≠ v → a.2 < b.2 →
        (w.slidePerm a).2 < (w.slidePerm b).2 := by
  intro u v w
  induction w with
  | nil =>
    intro a b _ _ hab
    exact hab
  | @cons x y v hadj p ih =>
    intro a b hav hbv hab
    have hxy : y.2.1 + 1 = x.2.1 ∨ x.2.1 + 1 = y.2.1 := by
      rw [rectGridGraph_adj_iff] at hadj
      rcases hadj with ⟨_, h | h⟩ | ⟨_, h | h⟩
      · exact Or.inr h
      · exact Or.inl h
      · omega
      · omega
    have hpa_ne : p.slidePerm a ≠ y := fun h ↦
      hav (p.slidePerm.injective (h.trans p.slidePerm_terminal.symm))
    have hpb_ne : p.slidePerm b ≠ y := fun h ↦
      hbv (p.slidePerm.injective (h.trans p.slidePerm_terminal.symm))
    have hlt : (p.slidePerm a).2 < (p.slidePerm b).2 := ih a b hav hbv hab
    rw [SimpleGraph.Walk.slidePerm_cons, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
      Equiv.swap_apply_def, Equiv.swap_apply_def]
    simp only [hpa_ne, hpb_ne, ↓reduceIte]
    have hlt' : (p.slidePerm a).2.1 < (p.slidePerm b).2.1 := hlt
    have hne_ay : (p.slidePerm a).2.1 ≠ y.2.1 := fun h ↦
      hpa_ne (Prod.ext (Subsingleton.elim _ _) (Fin.ext h))
    have hne_by : (p.slidePerm b).2.1 ≠ y.2.1 := fun h ↦
      hpb_ne (Prod.ext (Subsingleton.elim _ _) (Fin.ext h))
    split_ifs with h1 h2 h3
    · exfalso
      exact ne_of_lt hlt' (congrArg (fun q : Fin 1 × Fin 4 ↦ q.2.1) (h1.trans h2.symm))
    · subst h1; change y.2.1 < (p.slidePerm b).2.1; omega
    · subst h3; change (p.slidePerm a).2.1 < y.2.1; omega
    · exact hlt

/-- **Sharpness of $2 \le m, 2 \le n$**: on the $1 \times 4$ rectangular grid `rectGridGraph 1 4`,
the even $3$-cycle on the three non-blank tiles fixes the blank `(0, 0)` yet does not lie in the
return-blank holonomy subgroup. -/
theorem exists_even_not_mem_returnBlankSubgroup_path_four :
    ∃ σ : Equiv.Perm (Fin 1 × Fin 4),
      σ ∈ alternatingGroup (Fin 1 × Fin 4) ∧ σ (0, 0) = (0, 0) ∧
        σ ∉ (rectGridGraph 1 4).returnBlankSubgroup (0, 0) := by
  let σ : Equiv.Perm (Fin 1 × Fin 4) :=
    Equiv.swap ((0 : Fin 1), (1 : Fin 4)) (0, 2) * Equiv.swap (0, 2) (0, 3)
  refine ⟨σ, ?_, by decide, ?_⟩
  · rw [Equiv.Perm.mem_alternatingGroup]
    have h12 : ((0 : Fin 1), (1 : Fin 4)) ≠ (0, 2) := by decide
    have h23 : ((0 : Fin 1), (2 : Fin 4)) ≠ (0, 3) := by decide
    simp [σ, Equiv.Perm.sign_mul, Equiv.Perm.sign_swap h12, Equiv.Perm.sign_swap h23]
  · rw [SimpleGraph.mem_returnBlankSubgroup_iff]
    rintro ⟨w, hw⟩
    have hlt := path_four_walk_order_preserving w ((0 : Fin 1), (2 : Fin 4)) (0, 3)
      (by decide) (by decide) (by decide)
    rw [← hw] at hlt
    exact (by decide : ¬ (σ ((0 : Fin 1), (2 : Fin 4))).2 < (σ (0, 3)).2) hlt

/-- **Sharpness of bipartiteness ($K_3$)**: on the non-bipartite complete graph $K_3$
(`⊤ : SimpleGraph (Fin 3)`), the return-blank holonomy subgroup at `0` contains the odd
transposition `Equiv.swap 1 2`. -/
theorem exists_odd_mem_returnBlankSubgroup_completeGraph_three :
    ∃ σ : Equiv.Perm (Fin 3),
      Equiv.Perm.sign σ = -1 ∧ σ ∈ (⊤ : SimpleGraph (Fin 3)).returnBlankSubgroup 0 :=
  ⟨Equiv.swap 1 2, Equiv.Perm.sign_swap (by decide),
    SimpleGraph.swap_one_two_mem_returnBlankSubgroup_completeGraph_fin3⟩

/-- **Sharpness of bipartiteness ($C_5$)**: on the odd cycle $C_5$ (`SimpleGraph.cycleGraph 5`),
the $5$-step closed walk around the cycle induces an odd $4$-cycle in the return-blank holonomy
subgroup at `0`. -/
theorem exists_odd_mem_returnBlankSubgroup_cycleGraph_five :
    ∃ σ : Equiv.Perm (Fin 5),
      Equiv.Perm.sign σ = -1 ∧ σ ∈ (SimpleGraph.cycleGraph 5).returnBlankSubgroup 0 := by
  have h01 : (SimpleGraph.cycleGraph 5).Adj 0 1 := by rw [SimpleGraph.cycleGraph_adj]; decide
  have h12 : (SimpleGraph.cycleGraph 5).Adj 1 2 := by rw [SimpleGraph.cycleGraph_adj]; decide
  have h23 : (SimpleGraph.cycleGraph 5).Adj 2 3 := by rw [SimpleGraph.cycleGraph_adj]; decide
  have h34 : (SimpleGraph.cycleGraph 5).Adj 3 4 := by rw [SimpleGraph.cycleGraph_adj]; decide
  have h40 : (SimpleGraph.cycleGraph 5).Adj 4 0 := by rw [SimpleGraph.cycleGraph_adj]; decide
  let w : (SimpleGraph.cycleGraph 5).Walk 0 0 :=
    SimpleGraph.Walk.cons h01 (SimpleGraph.Walk.cons h12
      (SimpleGraph.Walk.cons h23 (SimpleGraph.Walk.cons h34 (SimpleGraph.Walk.cons h40 .nil))))
  refine ⟨w.slidePerm, ?_, w.slidePerm_mem_returnBlankSubgroup⟩
  rw [w.sign_slidePerm]
  have hlen : w.length = 5 := rfl
  rw [hlen]
  decide

end SeparationWitnesses

end Combinatorics.Grid

namespace SimpleGraph

section PanAndDisconnectedWitnesses

/-- The `5`-vertex pan graph on `Fin 5`, formed by attaching pendant edge `{0, 1}` to the
`4`-cycle `1 - 2 - 3 - 4 - 1`. -/
def panGraphFive : SimpleGraph (Fin 5) where
  Adj u v := (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨
    (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨
    (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2) ∨
    (u = 3 ∧ v = 4) ∨ (u = 4 ∧ v = 3) ∨
    (u = 4 ∧ v = 1) ∨ (u = 1 ∧ v = 4)
  symm := ⟨fun _ _ h ↦ by
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp⟩
  loopless := ⟨fun u h ↦ by fin_cases u <;> simp at h⟩

/-- Definitional adjacency expansion of `SimpleGraph.panGraphFive`. -/
theorem panGraphFive_def (u v : Fin 5) :
    panGraphFive.Adj u v ↔
      (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨
      (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨
      (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2) ∨
      (u = 3 ∧ v = 4) ∨ (u = 4 ∧ v = 3) ∨
      (u = 4 ∧ v = 1) ∨ (u = 1 ∧ v = 4) := Iff.rfl

private lemma panGraphFive_walk_at_zero_fixes_one :
    ∀ {u v : Fin 5} (w : panGraphFive.Walk u v),
      (v = 0 → w.slidePerm 1 = if u = 0 then 1 else 0) ∧
      (v ≠ 0 → w.slidePerm 0 = if u = 0 then 1 else 0) := by
  intro u v w
  induction w with
  | nil =>
    constructor <;> intro hv <;> simp [hv]
  | @cons x y z hxy p ih =>
    constructor
    · intro hz
      have h1 := ih.1 hz
      rw [Walk.slidePerm_cons, Equiv.Perm.mul_apply, h1]
      fin_cases x <;> fin_cases y <;> revert hxy <;> dsimp [panGraphFive] <;> decide
    · intro hz
      have h0 := ih.2 hz
      rw [Walk.slidePerm_cons, Equiv.Perm.mul_apply, h0]
      fin_cases x <;> fin_cases y <;> revert hxy <;> dsimp [panGraphFive] <;> decide

/-- `SimpleGraph.panGraphFive` is connected. -/
theorem connected_panGraphFive : panGraphFive.Connected := by
  refine Connected.mk fun u v ↦ ?_
  have h0 : ∀ x : Fin 5, panGraphFive.Reachable 0 x := by
    have h01 : panGraphFive.Adj 0 1 := by simp [panGraphFive]
    have h12 : panGraphFive.Adj 1 2 := by simp [panGraphFive]
    have h23 : panGraphFive.Adj 2 3 := by simp [panGraphFive]
    have h14 : panGraphFive.Adj 1 4 := by simp [panGraphFive]
    intro x
    fin_cases x
    · exact Reachable.refl 0
    · exact h01.reachable
    · exact h01.reachable.trans h12.reachable
    · exact (h01.reachable.trans h12.reachable).trans h23.reachable
    · exact h01.reachable.trans h14.reachable
  exact (h0 u).symm.trans (h0 v)

/-- `SimpleGraph.panGraphFive` is bipartite. -/
theorem isBipartite_panGraphFive : panGraphFive.IsBipartite := by
  refine ⟨Coloring.mk (fun i : Fin 5 ↦ ⟨i.1 % 2, Nat.mod_lt _ (by decide)⟩) ?_⟩
  intro u v huv
  fin_cases u <;> fin_cases v <;> revert huv <;> simp [panGraphFive]

/-- In `SimpleGraph.panGraphFive`, the `4`-cycle `1 - 2 - 3 - 4 - 1` generates the `3`-cycle
`(2 3)(3 4)` in `panGraphFive.returnBlankSubgroup 1`. -/
theorem fourCycle_mem_returnBlankSubgroup_panGraphFive :
    Equiv.swap (2 : Fin 5) 3 * Equiv.swap 3 4 ∈ panGraphFive.returnBlankSubgroup 1 := by
  have h12 : panGraphFive.Adj 1 2 := by simp [panGraphFive]
  have h23 : panGraphFive.Adj 2 3 := by simp [panGraphFive]
  have h34 : panGraphFive.Adj 3 4 := by simp [panGraphFive]
  have h41 : panGraphFive.Adj 4 1 := by simp [panGraphFive]
  exact fourCycle_threeCycle_mem_returnBlankSubgroup (by decide) h12 h23 h34 h41

/-- On `SimpleGraph.panGraphFive`, every closed walk at `0` fixes cut-vertex `1`, so the even
`3`-cycle `(1 2)(2 3)` lies outside `panGraphFive.returnBlankSubgroup 0` (showing that even when
a connected bipartite graph contains a `4`-cycle and has `|S| ≥ 3`, ear-extension cut-vertex
failure prevents global `3`-cycle closure). -/
theorem threeCycle_notMem_returnBlankSubgroup_panGraphFive :
    (Equiv.swap (1 : Fin 5) 2 * Equiv.swap 2 3) ∈ alternatingGroup (Fin 5) ∧
      (Equiv.swap (1 : Fin 5) 2 * Equiv.swap 2 3 : Equiv.Perm (Fin 5)) (0 : Fin 5) = 0 ∧
      Equiv.swap (1 : Fin 5) 2 * Equiv.swap 2 3 ∉ panGraphFive.returnBlankSubgroup 0 := by
  refine ⟨?_, by decide, ?_⟩
  · rw [Equiv.Perm.mem_alternatingGroup]
    simp [Equiv.Perm.sign_mul, Equiv.Perm.sign_swap (by decide : (1 : Fin 5) ≠ 2),
      Equiv.Perm.sign_swap (by decide : (2 : Fin 5) ≠ 3)]
  · rw [mem_returnBlankSubgroup_iff]
    rintro ⟨w, hw⟩
    have hfix1 : w.slidePerm 1 = 1 := by
      simpa using (panGraphFive_walk_at_zero_fixes_one w).1 rfl
    rw [← hw] at hfix1
    exact (by decide : (Equiv.swap (1 : Fin 5) 2 * Equiv.swap 2 3 : Equiv.Perm (Fin 5)) 1 ≠ 1)
      hfix1

/-- The disconnected graph $K_2 \sqcup K_2$ on `Fin 4` with edge set `{{0, 1}, {2, 3}}`. -/
def k2DisjointK2 : SimpleGraph (Fin 4) where
  Adj u v := (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2)
  symm := ⟨fun _ _ h ↦ by
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp⟩
  loopless := ⟨fun u h ↦ by fin_cases u <;> simp at h⟩

/-- Definitional adjacency expansion of `SimpleGraph.k2DisjointK2`. -/
theorem k2DisjointK2_def (u v : Fin 4) :
    k2DisjointK2.Adj u v ↔
      (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2) := Iff.rfl

private lemma k2DisjointK2_not_reachable_zero_two : ¬ k2DisjointK2.Reachable 0 2 := by
  rintro ⟨w⟩
  have hstay : ∀ {u v : Fin 4} (p : k2DisjointK2.Walk u v), u.1 < 2 → v.1 < 2 := by
    intro u v p
    induction p with
    | nil => exact id
    | @cons x y _ hxy _ ih =>
      intro hx
      apply ih
      fin_cases x <;> fin_cases y <;> revert hx hxy <;> simp [k2DisjointK2]
  exact absurd (hstay w (by decide)) (by decide)

/-- `SimpleGraph.k2DisjointK2` is not connected. -/
theorem not_connected_k2DisjointK2 : ¬ k2DisjointK2.Connected :=
  fun hConn ↦ k2DisjointK2_not_reachable_zero_two (hConn 0 2)

/-- `SimpleGraph.k2DisjointK2` is bipartite. -/
theorem isBipartite_k2DisjointK2 : k2DisjointK2.IsBipartite :=
  ⟨Coloring.mk (fun i : Fin 4 ↦ ⟨i.1 % 2, Nat.mod_lt _ (by decide)⟩) (by
    intro u v huv; fin_cases u <;> fin_cases v <;> revert huv <;> simp [k2DisjointK2])⟩

/-- On `SimpleGraph.k2DisjointK2`, the even `3`-cycle `(1 2)(2 3)` agrees with `1` under
`Coloring.bipartiteSignInv 0` for every proper `2`-coloring `col`. -/
theorem bipartiteSignInv_eq_one_k2DisjointK2 (col : k2DisjointK2.Coloring (Fin 2)) :
    col.bipartiteSignInv 0 (Equiv.swap (1 : Fin 4) 2 * Equiv.swap 2 3) =
      col.bipartiteSignInv 0 1 := by
  let σ : Equiv.Perm (Fin 4) := Equiv.swap 1 2 * Equiv.swap 2 3
  have hsign : Equiv.Perm.sign σ = 1 := by
    simp [σ, Equiv.Perm.sign_mul, Equiv.Perm.sign_swap (by decide : (1 : Fin 4) ≠ 2),
      Equiv.Perm.sign_swap (by decide : (2 : Fin 4) ≠ 3)]
  have hsymm : σ.symm 0 = 0 := by decide
  have h1 : (1 : Equiv.Perm (Fin 4)).symm 0 = 0 := rfl
  change col.bipartiteSignInv 0 σ = col.bipartiteSignInv 0 1
  simp [Coloring.bipartiteSignInv_def, hsign, hsymm, h1]

/-- On `SimpleGraph.k2DisjointK2`, the even `3`-cycle `(1 2)(2 3)` is unreachable from `1` with
blank `0`. -/
theorem not_slidingReachable_k2DisjointK2 :
    ¬ k2DisjointK2.SlidingReachable (0 : Fin 4) 1 (Equiv.swap 1 2 * Equiv.swap 2 3) := by
  let σ : Equiv.Perm (Fin 4) := Equiv.swap 1 2 * Equiv.swap 2 3
  intro hreach
  obtain ⟨w, hw⟩ := slidingReachable_iff_exists_walk.mp hreach
  have h2 : (2 : Fin 4) ∉ w.support := by
    intro hmem
    have hstart : (1 : Equiv.Perm (Fin 4)).symm 0 = 0 := rfl
    exact k2DisjointK2_not_reachable_zero_two
      (hstart ▸ Reachable.trans (Reachable.refl _) ⟨w.takeUntil 2 hmem⟩)
  have hfix := w.slidePerm_apply_of_notMem_support h2
  have hval := congrArg (fun π : Equiv.Perm (Fin 4) ↦ π 2) hw
  rw [Walk.slideEquiv_apply, hfix] at hval
  exact (by decide : σ 2 ≠ 2) hval

end PanAndDisconnectedWitnesses

end SimpleGraph

namespace Combinatorics.Grid

section SeparationWitnesses

/-- **Sharpness of cut-vertex absence beyond $|S| \ge 3$ and $4$-cycles (5-vertex pan graph)**:
there exists a connected bipartite graph on `Fin 5` (`SimpleGraph.panGraphFive`, attaching pendant
edge `{0, 1}` to the $4$-cycle `1-2-3-4-1`) whose return-blank holonomy at `0` fixes cut-vertex `1`
and therefore misses the even $3$-cycle `(1 2)(2 3)`. -/
theorem exists_even_not_mem_returnBlankSubgroup_panGraph_five :
    ∃ (G : SimpleGraph (Fin 5)) (σ : Equiv.Perm (Fin 5)),
      G.Connected ∧ G.IsBipartite ∧ σ ∈ alternatingGroup (Fin 5) ∧ σ 0 = 0 ∧
        σ ∉ G.returnBlankSubgroup 0 :=
  ⟨SimpleGraph.panGraphFive, Equiv.swap 1 2 * Equiv.swap 2 3,
    SimpleGraph.connected_panGraphFive, SimpleGraph.isBipartite_panGraphFive,
    SimpleGraph.threeCycle_notMem_returnBlankSubgroup_panGraphFive⟩

private def cycRankSix (u x : Fin 6) : Fin 5 :=
  ⟨((x.1 + 6 - u.1) % 6) - 1, by omega⟩

private lemma cycSix_slidePerm_step_shift :
    ∀ {u v : Fin 6} (w : (SimpleGraph.cycleGraph 6).Walk u v),
      ∃ k : Fin 5, ∀ x : Fin 6, x ≠ v →
        cycRankSix u (w.slidePerm x) = cycRankSix v x + k := by
  intro u v w
  induction w with
  | nil =>
    exact ⟨0, fun x _ ↦ by simp⟩
  | @cons x y z hxy p ih =>
    obtain ⟨k, hk⟩ := ih
    have hstep : ∃ d : Fin 5, ∀ t : Fin 6, t ≠ y →
        cycRankSix x (Equiv.swap x y t) = cycRankSix y t + d := by
      refine ⟨if (y.1 + 6 - x.1) % 6 = 1 then 1 else 4, fun t ht ↦ ?_⟩
      rw [SimpleGraph.cycleGraph_adj] at hxy
      fin_cases x <;> fin_cases y <;> fin_cases t <;> revert hxy ht <;> decide
    obtain ⟨d, hd⟩ := hstep
    refine ⟨k + d, fun t ht ↦ ?_⟩
    have hpt : p.slidePerm t ≠ y := fun h ↦
      ht (p.slidePerm.injective (h.trans p.slidePerm_terminal.symm))
    rw [SimpleGraph.Walk.slidePerm_cons, Equiv.Perm.mul_apply, hd _ hpt, hk t ht, add_assoc]

/-- **Sharpness beyond $2$-connectivity and bipartiteness ($C_6$)**: on the bipartite $6$-cycle
`SimpleGraph.cycleGraph 6`, every return-blank holonomy element at `0` cyclically shifts the five
non-blank vertices, so the even $3$-cycle `(1 2)(2 3)` does not belong to return-blank holonomy. -/
theorem exists_even_not_mem_returnBlankSubgroup_cycleGraph_six :
    ∃ σ : Equiv.Perm (Fin 6),
      (SimpleGraph.cycleGraph 6).Connected ∧ (SimpleGraph.cycleGraph 6).IsBipartite ∧
      σ ∈ alternatingGroup (Fin 6) ∧ σ 0 = 0 ∧
        σ ∉ (SimpleGraph.cycleGraph 6).returnBlankSubgroup 0 := by
  have hConn : (SimpleGraph.cycleGraph 6).Connected := by
    refine SimpleGraph.Connected.mk fun u v ↦ ?_
    have hstep : ∀ i : Fin 5, (SimpleGraph.cycleGraph 6).Adj i.castSucc i.succ := by
      intro i; fin_cases i <;> rw [SimpleGraph.cycleGraph_adj] <;> decide
    have h0 : ∀ x : Fin 6, (SimpleGraph.cycleGraph 6).Reachable 0 x := by
      intro x
      fin_cases x
      · exact SimpleGraph.Reachable.refl 0
      · exact (hstep 0).reachable
      · exact (hstep 0).reachable.trans (hstep 1).reachable
      · exact ((hstep 0).reachable.trans (hstep 1).reachable).trans (hstep 2).reachable
      · exact (((hstep 0).reachable.trans (hstep 1).reachable).trans (hstep 2).reachable).trans
          (hstep 3).reachable
      · exact ((((hstep 0).reachable.trans (hstep 1).reachable).trans (hstep 2).reachable).trans
          (hstep 3).reachable).trans (hstep 4).reachable
    exact (h0 u).symm.trans (h0 v)
  have hBip : (SimpleGraph.cycleGraph 6).IsBipartite := by
    refine ⟨SimpleGraph.Coloring.mk (fun i : Fin 6 ↦ ⟨i.1 % 2, Nat.mod_lt _ (by decide)⟩) ?_⟩
    intro u v huv
    rw [SimpleGraph.cycleGraph_adj] at huv
    fin_cases u <;> fin_cases v <;> revert huv <;> decide
  let σ : Equiv.Perm (Fin 6) := Equiv.swap 1 2 * Equiv.swap 2 3
  refine ⟨σ, hConn, hBip, ?_, by decide, ?_⟩
  · rw [Equiv.Perm.mem_alternatingGroup]
    simp [σ, Equiv.Perm.sign_mul, Equiv.Perm.sign_swap (by decide : (1 : Fin 6) ≠ 2),
      Equiv.Perm.sign_swap (by decide : (2 : Fin 6) ≠ 3)]
  · rw [SimpleGraph.mem_returnBlankSubgroup_iff]
    rintro ⟨w, hw⟩
    obtain ⟨k, hk⟩ := cycSix_slidePerm_step_shift w
    have h1 := hk 1 (by decide)
    have h4 := hk 4 (by decide)
    rw [← hw] at h1 h4
    have hk0 : k = 0 := by
      have h4' : σ 4 = 4 := by decide
      rw [h4'] at h4
      have h4'' : cycRankSix 0 4 + 0 = cycRankSix 0 4 + k := by simpa using h4
      exact (add_left_cancel h4'').symm
    subst hk0
    exact (by decide : cycRankSix 0 (σ 1) ≠ cycRankSix 0 1 + 0) h1

/-- **Sharpness of connectedness ($K_2 \sqcup K_2$)**: on the disconnected bipartite graph
`SimpleGraph.k2DisjointK2` ($K_2 \sqcup K_2$ on `Fin 4`), the even blank-fixing $3$-cycle
`(1 2)(2 3)` is unreachable from `1` under blank `0` despite agreeing with the bipartite
sign--coloring invariant for every proper $2$-coloring of the graph. -/
theorem exists_disconnected_bipartite_unreachable_even :
    ∃ (G : SimpleGraph (Fin 4)) (σ : Equiv.Perm (Fin 4)),
      ¬ G.Connected ∧ G.IsBipartite ∧
      (∀ col : G.Coloring (Fin 2), col.bipartiteSignInv 0 σ = col.bipartiteSignInv 0 1) ∧
        ¬ G.SlidingReachable (0 : Fin 4) 1 σ :=
  ⟨SimpleGraph.k2DisjointK2, Equiv.swap 1 2 * Equiv.swap 2 3,
    SimpleGraph.not_connected_k2DisjointK2, SimpleGraph.isBipartite_k2DisjointK2,
    SimpleGraph.bipartiteSignInv_eq_one_k2DisjointK2, SimpleGraph.not_slidingReachable_k2DisjointK2⟩

end SeparationWitnesses

section GridConcreteWitnesses

/-- Positive single-step witness on `rectGridGraph 2 2`: sliding blank `(0, 0)` to `(0, 1)`. -/
theorem isSlidingStep_rectGridGraph_two_two :
    (rectGridGraph 2 2).IsSlidingStep ((0 : Fin 2), (0 : Fin 2))
      (1 : Equiv.Perm (Fin 2 × Fin 2))
      (Equiv.swap ((0 : Fin 2), (0 : Fin 2)) ((0 : Fin 2), (1 : Fin 2))) :=
  SimpleGraph.isSlidingStep_perm_iff_mul_swap.mpr
    ⟨((0 : Fin 2), (0 : Fin 2)), ((0 : Fin 2), (1 : Fin 2)),
      by rw [rectGridGraph_adj_iff]; decide, rfl, (one_mul _).symm⟩

/-- Negative single-step witness on `rectGridGraph 2 2`: diagonal swap `((0, 0) (1, 1))`. -/
theorem not_isSlidingStep_diag_rectGridGraph_two_two :
    ¬ (rectGridGraph 2 2).IsSlidingStep ((0 : Fin 2), (0 : Fin 2))
      (1 : Equiv.Perm (Fin 2 × Fin 2))
      (Equiv.swap ((0 : Fin 2), (0 : Fin 2)) ((1 : Fin 2), (1 : Fin 2))) := by
  intro h
  have hadj := h.adj_symm_blank
  rw [show (1 : Equiv.Perm (Fin 2 × Fin 2)).symm ((0 : Fin 2), (0 : Fin 2)) = (0, 0) from rfl,
    show (Equiv.swap ((0 : Fin 2), (0 : Fin 2)) ((1 : Fin 2), (1 : Fin 2))).symm (0, 0) = (1, 1) by
      decide,
    rectGridGraph_adj_iff] at hadj
  revert hadj; decide

/-- Positive solvability witness on `rectGridGraph 2 2`: non-blank `3`-cycle is solvable. -/
theorem slidingReachable_threeCycle_rectGridGraph_two_two :
    (rectGridGraph 2 2).SlidingReachable ((0 : Fin 2), (0 : Fin 2))
      (Equiv.swap ((0 : Fin 2), (1 : Fin 2)) ((1 : Fin 2), (1 : Fin 2)) *
        Equiv.swap ((1 : Fin 2), (1 : Fin 2)) ((1 : Fin 2), (0 : Fin 2))) 1 := by
  rw [slidingReachable_rectGridGraph_one_iff_coloring (by decide) (by decide),
    map_mul, Equiv.Perm.sign_swap (by decide), Equiv.Perm.sign_swap (by decide),
    show (Equiv.swap ((0 : Fin 2), (1 : Fin 2)) ((1 : Fin 2), (1 : Fin 2)) *
      Equiv.swap ((1 : Fin 2), (1 : Fin 2)) ((1 : Fin 2), (0 : Fin 2))).symm
      ((0 : Fin 2), (0 : Fin 2)) = ((0 : Fin 2), (0 : Fin 2)) by decide]
  decide

/-- Negative solvability witness on `rectGridGraph 2 2`: non-blank swap `((0, 1) (1, 0))`. -/
theorem not_slidingReachable_swap_rectGridGraph_two_two :
    ¬ (rectGridGraph 2 2).SlidingReachable ((0 : Fin 2), (0 : Fin 2))
      (Equiv.swap ((0 : Fin 2), (1 : Fin 2)) ((1 : Fin 2), (0 : Fin 2))) 1 := by
  rw [slidingReachable_rectGridGraph_one_iff_coloring (by decide) (by decide),
    Equiv.Perm.sign_swap (by decide),
    show (Equiv.swap ((0 : Fin 2), (1 : Fin 2)) ((1 : Fin 2), (0 : Fin 2))).symm
      ((0 : Fin 2), (0 : Fin 2)) = ((0 : Fin 2), (0 : Fin 2)) by decide]
  decide

/-- Negative solvability witness on `rectGridGraph 2 2`: diagonal swap `((0, 0) (1, 1))`. -/
theorem not_slidingReachable_diag_rectGridGraph_two_two :
    ¬ (rectGridGraph 2 2).SlidingReachable ((0 : Fin 2), (0 : Fin 2))
      (Equiv.swap ((0 : Fin 2), (0 : Fin 2)) ((1 : Fin 2), (1 : Fin 2))) 1 := by
  rw [slidingReachable_rectGridGraph_one_iff_sign_eq_pow_dist (by decide) (by decide),
    Equiv.Perm.sign_swap (by decide),
    show rectGridDist ((Equiv.swap ((0 : Fin 2), (0 : Fin 2)) ((1 : Fin 2), (1 : Fin 2))).symm
      ((0 : Fin 2), (0 : Fin 2))) ((0 : Fin 2), (0 : Fin 2)) = 2 by simp [rectGridDist_def]]
  decide

/-- Odd-component witness on `rectGridGraph 2 2`: `((0, 0) (1, 1))` reaches `((0, 1) (1, 0))`. -/
theorem slidingReachable_diag_swap_rectGridGraph_two_two :
    (rectGridGraph 2 2).SlidingReachable ((0 : Fin 2), (0 : Fin 2))
      (Equiv.swap ((0 : Fin 2), (0 : Fin 2)) ((1 : Fin 2), (1 : Fin 2)))
      (Equiv.swap ((0 : Fin 2), (1 : Fin 2)) ((1 : Fin 2), (0 : Fin 2))) := by
  rw [slidingReachable_rectGridGraph_odd_iff_not_one (by decide) (by decide)
    (Equiv.Perm.sign_swap (by decide)) (by decide)]
  exact not_slidingReachable_diag_rectGridGraph_two_two

/-- Component-size witness on `rectGridGraph 2 2`: solvable component has size `4! / 2 = 12`. -/
theorem card_slidingReachable_rectGridGraph_two_two_one :
    Nat.card {c : Equiv.Perm (Fin 2 × Fin 2) //
      (rectGridGraph 2 2).SlidingReachable ((0 : Fin 2), (0 : Fin 2)) c 1} = 12 := by
  rw [card_slidingReachable_rectGridGraph_one (by decide) (by decide)]
  decide

/-- Positive single-step witness on `flatRectGridGraph 3 3`: sliding blank `2` to `1`. -/
theorem isSlidingStep_flatRectGridGraph_three_three :
    (flatRectGridGraph 3 3).IsSlidingStep (2 : Fin (3 * 3))
      (1 : Equiv.Perm (Fin (3 * 3))) (Equiv.swap (2 : Fin (3 * 3)) (1 : Fin (3 * 3))) :=
  SimpleGraph.isSlidingStep_perm_iff_mul_swap.mpr
    ⟨2, 1, by rw [flatRectGridGraph_adj_iff_offset]; decide, rfl, (one_mul _).symm⟩

/-- Negative single-step witness on `flatRectGridGraph 3 3`: row-wrap swap `(2 3)` is illegal. -/
theorem not_isSlidingStep_rowWrap_flatRectGridGraph_three_three :
    ¬ (flatRectGridGraph 3 3).IsSlidingStep (2 : Fin (3 * 3))
      (1 : Equiv.Perm (Fin (3 * 3))) (Equiv.swap (2 : Fin (3 * 3)) (3 : Fin (3 * 3))) := by
  intro h
  have hadj := h.adj_symm_blank
  rw [show (1 : Equiv.Perm (Fin (3 * 3))).symm (2 : Fin (3 * 3)) = 2 from rfl,
    show (Equiv.swap (2 : Fin (3 * 3)) (3 : Fin (3 * 3))).symm 2 = 3 by decide,
    flatRectGridGraph_adj_iff_offset] at hadj
  revert hadj; decide

/-- Multi-step vs. single-step separation on `flatRectGridGraph 3 3`: row-wrap `(2 3)` is
reachable from `1` with blank `2` despite failing single-step adjacency. -/
theorem slidingReachable_rowWrap_flatRectGridGraph_three_three :
    (flatRectGridGraph 3 3).SlidingReachable (2 : Fin (3 * 3))
      (1 : Equiv.Perm (Fin (3 * 3))) (Equiv.swap (2 : Fin (3 * 3)) (3 : Fin (3 * 3))) := by
  refine ((slidingReachable_flatRectGridGraph_one_iff_sign_eq_pow_dist (by decide) (by decide)
    (2 : Fin (3 * 3)) (Equiv.swap (2 : Fin (3 * 3)) (3 : Fin (3 * 3)))).mpr ?_).symm
  rw [Equiv.Perm.sign_swap (by decide), show (flatRectGridGraph 3 3).dist
    ((Equiv.swap (2 : Fin (3 * 3)) (3 : Fin (3 * 3))).symm (2 : Fin (3 * 3)))
    (2 : Fin (3 * 3)) = 3 by
      simp only [Equiv.symm_swap, Equiv.swap_apply_left, flatRectGridGraph_dist, rectGridDist_def,
        finProdFinEquiv_symm_apply, Fin.coe_divNat, Fin.coe_modNat]; decide]
  decide

/-- Positive `8`-puzzle witness on `flatRectGridGraph 3 3`: `(0 1)(1 4)` is solvable (blank `8`). -/
theorem slidingReachable_threeCycle_flatRectGridGraph_three_three :
    (flatRectGridGraph 3 3).SlidingReachable (8 : Fin (3 * 3))
      (Equiv.swap (0 : Fin (3 * 3)) (1 : Fin (3 * 3)) *
        Equiv.swap (1 : Fin (3 * 3)) (4 : Fin (3 * 3))) 1 := by
  rw [slidingReachable_flatRectGridGraph_one_iff_coloring (by decide) (by decide),
    map_mul, Equiv.Perm.sign_swap (by decide), Equiv.Perm.sign_swap (by decide),
    show (Equiv.swap (0 : Fin (3 * 3)) (1 : Fin (3 * 3)) *
      Equiv.swap (1 : Fin (3 * 3)) (4 : Fin (3 * 3))).symm (8 : Fin (3 * 3)) =
      (8 : Fin (3 * 3)) by decide]
  decide

/-- Negative `8`-puzzle witness on `flatRectGridGraph 3 3`: swap `(6 7)` is unsolvable. -/
theorem not_slidingReachable_swap_flatRectGridGraph_three_three :
    ¬ (flatRectGridGraph 3 3).SlidingReachable (8 : Fin (3 * 3))
      (Equiv.swap (6 : Fin (3 * 3)) (7 : Fin (3 * 3))) 1 := by
  rw [slidingReachable_flatRectGridGraph_one_iff_coloring (by decide) (by decide),
    Equiv.Perm.sign_swap (by decide),
    show (Equiv.swap (6 : Fin (3 * 3)) (7 : Fin (3 * 3))).symm (8 : Fin (3 * 3)) =
      (8 : Fin (3 * 3)) by decide]
  decide

/-- Negative `8`-puzzle witness on `flatRectGridGraph 3 3`: corner swap `(0 8)` is unsolvable. -/
theorem not_slidingReachable_corner_flatRectGridGraph_three_three :
    ¬ (flatRectGridGraph 3 3).SlidingReachable (8 : Fin (3 * 3))
      (Equiv.swap (0 : Fin (3 * 3)) (8 : Fin (3 * 3))) 1 := by
  rw [slidingReachable_flatRectGridGraph_one_iff_sign_eq_pow_dist (by decide) (by decide),
    Equiv.Perm.sign_swap (by decide), show (flatRectGridGraph 3 3).dist
      ((Equiv.swap (0 : Fin (3 * 3)) (8 : Fin (3 * 3))).symm (8 : Fin (3 * 3)))
      (8 : Fin (3 * 3)) = 4 by
        simp only [Equiv.symm_swap, Equiv.swap_apply_right, flatRectGridGraph_dist,
          rectGridDist_def, finProdFinEquiv_symm_apply, Fin.coe_divNat, Fin.coe_modNat]; decide]
  decide

/-- Odd-component `8`-puzzle witness on `flatRectGridGraph 3 3`: `(0 8)` reaches `(6 7)`. -/
theorem slidingReachable_corner_swap_flatRectGridGraph_three_three :
    (flatRectGridGraph 3 3).SlidingReachable (8 : Fin (3 * 3))
      (Equiv.swap (0 : Fin (3 * 3)) (8 : Fin (3 * 3)))
      (Equiv.swap (6 : Fin (3 * 3)) (7 : Fin (3 * 3))) := by
  rw [slidingReachable_flatRectGridGraph_odd_iff_not_one (by decide) (by decide)
    (Equiv.Perm.sign_swap (by decide)) (by decide)]
  exact not_slidingReachable_corner_flatRectGridGraph_three_three

/-- Component-size witness on `flatRectGridGraph 3 3`: solvable component has size `181440`. -/
theorem card_slidingReachable_flatRectGridGraph_three_three_one :
    Nat.card {c : Equiv.Perm (Fin (3 * 3)) //
      (flatRectGridGraph 3 3).SlidingReachable (8 : Fin (3 * 3)) c 1} = 181440 := by
  rw [card_slidingReachable_flatRectGridGraph_one (by decide) (by decide)]
  decide

end GridConcreteWitnesses

end Combinatorics.Grid
