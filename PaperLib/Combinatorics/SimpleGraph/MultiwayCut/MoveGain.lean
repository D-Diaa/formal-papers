/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SimpleGraph.MultiwayCut.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

/-!
# Stable Move-Gain Matrices and Transfer Update Dynamics for Multiway Cuts

This module builds on `PaperLib.Combinatorics.SimpleGraph.MultiwayCut.Basic` to develop the two
stable move-gain matrices for weighted $k$-way graph cuts on a finite undirected simple graph
`G : SimpleGraph V` with symmetric edge weights `w : Sym2 V → R`:

1. **Neighbor segment weights (`PaperLib.SimpleGraph.neighborSegWeight`)**: total weight of edges
   from a vertex `v` into segment `q`, partitioning `weightedDeg G w v` and satisfying local update
   laws under `moveVertex`.
2. **Cut and boundary stable move-gain matrices (`PaperLib.SimpleGraph.cutMoveGain`,
   `PaperLib.SimpleGraph.boundaryMoveGain`, `PaperLib.SimpleGraph.segmentBoundaryDelta`)**: exact
   single-transfer deltas for `cutValue` and `cutBoundary` together with bucket range bounds
   `[-(maxWeightedDeg G w), maxWeightedDeg G w]`.
3. **Single-transfer update dynamics and locality**: exact update formulas at the moved vertex `v`,
   zero-change preservation on non-adjacent vertices `x ≠ v`, and the `k * (G.degree v + 1)`
   affected-entry bound.
4. **Double-transfer correction coefficients and decompositions**
   (`PaperLib.SimpleGraph.cutDoubleCorr`, `PaperLib.SimpleGraph.boundaryDoubleCorr`): exact
   seven-case correction matrices, neighbor update rules `cutMoveGain_moveVertex_of_adj` and
   `boundaryMoveGain_moveVertex_of_adj`, and exact `movePair` decompositions
   `cutValue_movePair_sub` and `cutBoundary_movePair_sub`.
5. **Concrete witnesses on `Fin 4`**: non-trivial positive verification of `cutValue_movePair_sub`
   with nonzero `cutDoubleCorr` on $K_4$, and locality-sharpness witness on $P_4$.

## Main declarations

- `PaperLib.SimpleGraph.neighborSegWeight`,
  `PaperLib.SimpleGraph.sum_neighborSegWeight_eq_weightedDeg`,
  `PaperLib.SimpleGraph.neighborSegWeight_moveVertex_self`,
  `PaperLib.SimpleGraph.neighborSegWeight_moveVertex_of_adj`,
  `PaperLib.SimpleGraph.neighborSegWeight_moveVertex_of_not_adj`
- `PaperLib.SimpleGraph.cutMoveGain`, `PaperLib.SimpleGraph.cutMoveGain_eq_cutValue_sub`,
  `PaperLib.SimpleGraph.boundaryMoveGain`, `PaperLib.SimpleGraph.segmentBoundaryDelta`,
  `PaperLib.SimpleGraph.segmentBoundaryDelta_eq_cutBoundary_sub`,
  `PaperLib.SimpleGraph.boundaryMoveGain_eq_cutBoundary_sub_of_ne`,
  `PaperLib.SimpleGraph.boundaryMoveGain_eq_cutBoundary_sub_of_eq`,
  `PaperLib.SimpleGraph.cutMoveGain_bounds`, `PaperLib.SimpleGraph.boundaryMoveGain_bounds`
- `PaperLib.SimpleGraph.cutMoveGain_moveVertex_self`,
  `PaperLib.SimpleGraph.cutMoveGain_moveVertex_self_prev`,
  `PaperLib.SimpleGraph.boundaryMoveGain_moveVertex_self`,
  `PaperLib.SimpleGraph.cutMoveGain_moveVertex_of_ne_of_not_adj`,
  `PaperLib.SimpleGraph.boundaryMoveGain_moveVertex_of_ne_of_not_adj`,
  `PaperLib.SimpleGraph.card_filter_cutMoveGain_moveVertex_ne_le`,
  `PaperLib.SimpleGraph.card_filter_boundaryMoveGain_moveVertex_ne_le`
- `PaperLib.SimpleGraph.cutDoubleCorr`, `PaperLib.SimpleGraph.boundaryDoubleCorr`,
  `PaperLib.SimpleGraph.cutMoveGain_moveVertex_of_adj`,
  `PaperLib.SimpleGraph.boundaryMoveGain_moveVertex_of_adj`,
  `PaperLib.SimpleGraph.cutValue_movePair_sub`, `PaperLib.SimpleGraph.cutBoundary_movePair_sub`
- `PaperLib.SimpleGraph.exists_cutValue_movePair_witness_finFour`,
  `PaperLib.SimpleGraph.exists_moveGain_locality_witness_finFour`

## References

- B. Korte and J. Vygen, *Combinatorial Optimization*, Springer, 2012,
  DOI `10.1007/978-3-642-24488-9`.
- G. Nemhauser and L. Wolsey, *Integer and Combinatorial Optimization*, Wiley, 1988,
  DOI `10.1002/9781118627372`.
- S. Chopra and M. R. Rao, *On the multiway cut polyhedron*, Networks 21 (1991), no. 1, 51–89,
  DOI `10.1002/net.3230210106`.
- G. Călinescu, H. Karloff, and Y. Rabani, *An Improved Approximation Algorithm for Multiway Cut*,
  J. Comput. System Sci. 60 (2000), no. 3, 564–574, DOI `10.1006/jcss.1999.1687`.
- A. Frieze and M. Jerrum, *Improved approximation algorithms for Max k-Cut and Max Bisection*,
  Lecture Notes in Comput. Sci. 920, Springer, 1995, pp. 1–13,
  DOI `10.1007/3-540-59408-6_37`.
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

/-! ### 1. Neighbor Segment Weights -/

section NeighborSegWeight

variable {V R : Type*} {k : ℕ}

/-- Total weight of edges from vertex `v` to neighbors assigned to segment `q` under `label`. -/
@[expose]
def neighborSegWeight (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] (w : Sym2 V → R)
    [AddCommMonoid R] (label : V → Fin k) (v : V) (q : Fin k) : R :=
  ∑ u ∈ G.neighborFinset v with label u = q, w s(v, u)

lemma neighborSegWeight_def (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] (w : Sym2 V → R)
    [AddCommMonoid R] (label : V → Fin k) (v : V) (q : Fin k) :
    neighborSegWeight G w label v q =
      ∑ u ∈ G.neighborFinset v with label u = q, w s(v, u) := rfl

lemma neighborSegWeight_nonneg {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {w : Sym2 V → R}
    [AddCommMonoid R] [Preorder R] [IsOrderedAddMonoid R]
    (hw : ∀ u v, G.Adj u v → 0 ≤ w s(u, v)) (label : V → Fin k) (v : V) (q : Fin k) :
    0 ≤ neighborSegWeight G w label v q := by
  refine Finset.sum_nonneg fun u hu ↦ ?_
  exact hw v u ((G.mem_neighborFinset v u).mp (Finset.mem_filter.mp hu).1)

/-- Summing neighbor segment weights across all segments recovers `weightedDeg G w v`. -/
theorem sum_neighborSegWeight_eq_weightedDeg (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (w : Sym2 V → R) [AddCommMonoid R] (label : V → Fin k) (v : V) :
    ∑ q : Fin k, neighborSegWeight G w label v q = weightedDeg G w v := by
  classical
  simp_rw [neighborSegWeight_def, Finset.sum_filter]
  rw [Finset.sum_comm, weightedDeg_def]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  simp

lemma neighborSegWeight_le_weightedDeg {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {w : Sym2 V → R} [AddCommMonoid R] [Preorder R] [IsOrderedAddMonoid R]
    (hw : ∀ u v, G.Adj u v → 0 ≤ w s(u, v)) (label : V → Fin k) (v : V) (q : Fin k) :
    neighborSegWeight G w label v q ≤ weightedDeg G w v := by
  rw [neighborSegWeight_def, Finset.sum_filter, weightedDeg_def]
  refine Finset.sum_le_sum fun u hu ↦ ?_
  split_ifs
  · exact le_rfl
  · exact hw v u ((G.mem_neighborFinset v u).mp hu)

@[simp, grind =]
lemma neighborSegWeight_moveVertex_self [DecidableEq V] (G : SimpleGraph V) [Fintype V]
    [DecidableRel G.Adj] (w : Sym2 V → R) [AddCommMonoid R] (label : V → Fin k) (v : V)
    (qv q : Fin k) :
    neighborSegWeight G w (moveVertex label v qv) v q = neighborSegWeight G w label v q := by
  simp only [neighborSegWeight_def, Finset.sum_filter]
  refine Finset.sum_congr rfl fun u hu ↦ ?_
  have huv : u ≠ v := ((G.mem_neighborFinset v u).mp hu).ne'
  rw [moveVertex_of_ne label huv]

lemma neighborSegWeight_moveVertex_of_adj [DecidableEq V] (G : SimpleGraph V) [Fintype V]
    [DecidableRel G.Adj] (w : Sym2 V → R) [AddCommGroup R] (label : V → Fin k) {u v : V}
    (hadj : G.Adj u v) (qv q : Fin k) :
    neighborSegWeight G w (moveVertex label v qv) u q =
      neighborSegWeight G w label u q +
        (if q = qv then w s(u, v) else 0) - (if q = label v then w s(u, v) else 0) := by
  have hv_mem : v ∈ G.neighborFinset u := (G.mem_neighborFinset u v).mpr hadj
  simp only [neighborSegWeight_def, Finset.sum_filter]
  rw [← Finset.add_sum_erase (G.neighborFinset u)
        (fun x ↦ if moveVertex label v qv x = q then w s(u, x) else 0) hv_mem,
      ← Finset.add_sum_erase (G.neighborFinset u)
        (fun x ↦ if label x = q then w s(u, x) else 0) hv_mem]
  have hsum :
      (∑ x ∈ (G.neighborFinset u).erase v,
          if moveVertex label v qv x = q then w s(u, x) else 0) =
        ∑ x ∈ (G.neighborFinset u).erase v, if label x = q then w s(u, x) else 0 := by
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    rw [moveVertex_of_ne label (Finset.ne_of_mem_erase hx)]
  rw [hsum, moveVertex_self]
  by_cases hqv : q = qv
  · subst hqv
    by_cases hlv : q = label v
    · subst hlv; simp [add_sub_cancel_right]
    · simp [hlv, Ne.symm hlv, add_comm]
  · by_cases hlv : q = label v
    · subst hlv; simp [hqv, Ne.symm hqv]
    · simp [hqv, hlv, Ne.symm hqv, Ne.symm hlv]

lemma neighborSegWeight_moveVertex_of_not_adj [DecidableEq V] (G : SimpleGraph V) [Fintype V]
    [DecidableRel G.Adj] (w : Sym2 V → R) [AddCommMonoid R] (label : V → Fin k) {u v : V}
    (hnadj : ¬ G.Adj u v) (qv q : Fin k) :
    neighborSegWeight G w (moveVertex label v qv) u q = neighborSegWeight G w label u q := by
  simp only [neighborSegWeight_def, Finset.sum_filter]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  have hxv : x ≠ v := by
    rintro rfl
    exact hnadj ((G.mem_neighborFinset u x).mp hx)
  rw [moveVertex_of_ne label hxv]

end NeighborSegWeight

/-! ### 2. Cut and Boundary Stable Move-Gain Matrices -/

section MoveGainMatrices

variable {V R : Type*} {k : ℕ}

private lemma sum_edgeFinset_sub_eq_sum_neighborFinset (G : SimpleGraph V)
    [Fintype V] [DecidableRel G.Adj] [AddCommGroup R] (v : V) (f g : Sym2 V → R)
    (hfg : ∀ e ∈ G.edgeFinset, v ∉ e → f e = g e) :
    (∑ e ∈ G.edgeFinset, (f e - g e)) = ∑ u ∈ G.neighborFinset v, (f s(v, u) - g s(v, u)) := by
  classical
  rw [← Finset.sum_filter_add_sum_filter_not G.edgeFinset (fun e ↦ v ∈ e)]
  have hzero : (∑ e ∈ G.edgeFinset with ¬ v ∈ e, (f e - g e)) = 0 := by
    refine Finset.sum_eq_zero fun e he ↦ ?_
    rw [Finset.mem_filter] at he
    rw [hfg e he.1 he.2, sub_self]
  rw [hzero, add_zero]
  symm
  refine Finset.sum_bij (fun u _ ↦ s(v, u)) ?_ ?_ ?_ ?_
  · intro u hu
    rw [Finset.mem_filter, mem_edgeFinset, mem_edgeSet]
    exact ⟨(G.mem_neighborFinset v u).mp hu, by simp⟩
  · intro u₁ _ u₂ _ heq
    rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨h1, h2⟩
    · exact h2
    · exact h2.trans h1
  · intro e he
    rw [Finset.mem_filter, mem_edgeFinset] at he
    induction e using Sym2.inductionOn with
    | _ x y =>
      have hadj : G.Adj x y := (G.mem_edgeSet.mp he.1)
      rcases Sym2.mem_iff.mp he.2 with rfl | rfl
      · exact ⟨y, (G.mem_neighborFinset v y).mpr hadj, rfl⟩
      · exact ⟨x, (G.mem_neighborFinset v x).mpr hadj.symm, Sym2.eq_swap⟩
  · intro _ _; rfl

/-- Entry `(v, q)` of the cut stable move-gain matrix $\widetilde{\mathcal{D}}$: the change in
`cutValue` resulting from moving vertex `v` from `label v` to segment `q`. -/
@[expose]
def cutMoveGain (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] (w : Sym2 V → R)
    [AddCommGroup R] (label : V → Fin k) (v : V) (q : Fin k) : R :=
  neighborSegWeight G w label v (label v) - neighborSegWeight G w label v q

lemma cutMoveGain_def (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] (w : Sym2 V → R)
    [AddCommGroup R] (label : V → Fin k) (v : V) (q : Fin k) :
    cutMoveGain G w label v q =
      neighborSegWeight G w label v (label v) - neighborSegWeight G w label v q := rfl

@[simp, grind =]
lemma cutMoveGain_self_label (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] (w : Sym2 V → R)
    [AddCommGroup R] (label : V → Fin k) (v : V) :
    cutMoveGain G w label v (label v) = 0 := by
  simp [cutMoveGain_def]

/-- Single-transfer cut identity: `cutMoveGain G w label v q` equals the exact change in
`cutValue` under `moveVertex label v q`. -/
theorem cutMoveGain_eq_cutValue_sub [DecidableEq V] (G : SimpleGraph V) [Fintype V]
    [DecidableRel G.Adj] (w : Sym2 V → R) [AddCommGroup R] (label : V → Fin k) (v : V)
    (q : Fin k) :
    cutMoveGain G w label v q = cutValue G w (moveVertex label v q) - cutValue G w label := by
  classical
  symm
  rw [cutValue_def, cutValue_def, multiCutEdges_def, multiCutEdges_def, Finset.sum_filter,
    Finset.sum_filter, ← Finset.sum_sub_distrib]
  have hdiff :
      (∑ e ∈ G.edgeFinset,
          ((if crossesCutBool (moveVertex label v q) e then w e else 0) -
            (if crossesCutBool label e then w e else 0))) =
        ∑ u ∈ G.neighborFinset v,
          ((if crossesCutBool (moveVertex label v q) s(v, u) then w s(v, u) else 0) -
            (if crossesCutBool label s(v, u) then w s(v, u) else 0)) := by
    refine sum_edgeFinset_sub_eq_sum_neighborFinset G v _ _ fun e _ hve ↦ ?_
    induction e using Sym2.inductionOn with
    | _ x y =>
      have hxv : x ≠ v := fun h ↦ hve (by simp [h])
      have hyv : y ≠ v := fun h ↦ hve (by simp [h])
      simp [crossesCutBool_mk, moveVertex_of_ne label hxv, moveVertex_of_ne label hyv]
  rw [hdiff, cutMoveGain_def, neighborSegWeight_def, neighborSegWeight_def,
    Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun u hu ↦ ?_
  have huv : u ≠ v := ((G.mem_neighborFinset v u).mp hu).ne'
  simp only [crossesCutBool_mk, moveVertex_self, moveVertex_of_ne label huv, decide_eq_true_eq]
  by_cases hlv : label u = label v <;> by_cases hqu : label u = q
  · simp [← hlv, ← hqu]
  · simp [← hlv, hqu, Ne.symm hqu]
  · simp [hlv, Ne.symm hlv, ← hqu]
  · simp [hlv, Ne.symm hlv, hqu, Ne.symm hqu]

/-- Entry `(v, q)` of the boundary stable move-gain matrix $\widehat{\mathcal{D}}$: equals
`2 * neighborSegWeight - weightedDeg` when `label v = q` (exit boundary delta of `S_q`) and
`weightedDeg - 2 * neighborSegWeight` when `label v ≠ q` (entry boundary delta of `S_q`). -/
@[expose]
def boundaryMoveGain (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] (w : Sym2 V → R)
    [Ring R] (label : V → Fin k) (v : V) (q : Fin k) : R :=
  if label v = q then 2 * neighborSegWeight G w label v q - weightedDeg G w v
  else weightedDeg G w v - 2 * neighborSegWeight G w label v q

lemma boundaryMoveGain_def (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] (w : Sym2 V → R)
    [Ring R] (label : V → Fin k) (v : V) (q : Fin k) :
    boundaryMoveGain G w label v q =
      if label v = q then 2 * neighborSegWeight G w label v q - weightedDeg G w v
      else weightedDeg G w v - 2 * neighborSegWeight G w label v q := rfl

@[simp, grind =]
lemma boundaryMoveGain_self_label (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (w : Sym2 V → R) [Ring R] (label : V → Fin k) (v : V) :
    boundaryMoveGain G w label v (label v) =
      2 * neighborSegWeight G w label v (label v) - weightedDeg G w v := by
  simp [boundaryMoveGain_def]

lemma boundaryMoveGain_of_eq (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (w : Sym2 V → R) [Ring R] {label : V → Fin k} {v : V} {q : Fin k} (hq : label v = q) :
    boundaryMoveGain G w label v q =
      2 * neighborSegWeight G w label v q - weightedDeg G w v := by
  simp [boundaryMoveGain_def, hq]

lemma boundaryMoveGain_of_ne (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (w : Sym2 V → R) [Ring R] {label : V → Fin k} {v : V} {q : Fin k} (hq : label v ≠ q) :
    boundaryMoveGain G w label v q =
      weightedDeg G w v - 2 * neighborSegWeight G w label v q := by
  simp [boundaryMoveGain_def, hq]

/-- Change in `cutBoundary` of segment `i` induced by moving vertex `v` to segment `q`. -/
@[expose]
def segmentBoundaryDelta (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] (w : Sym2 V → R)
    [Ring R] (label : V → Fin k) (v : V) (q i : Fin k) : R :=
  if label v = q then 0
  else if i = q then boundaryMoveGain G w label v q
  else if i = label v then boundaryMoveGain G w label v (label v)
  else 0

lemma segmentBoundaryDelta_def (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (w : Sym2 V → R) [Ring R] (label : V → Fin k) (v : V) (q i : Fin k) :
    segmentBoundaryDelta G w label v q i =
      if label v = q then 0
      else if i = q then boundaryMoveGain G w label v q
      else if i = label v then boundaryMoveGain G w label v (label v)
      else 0 := rfl

@[simp, grind =]
lemma segmentBoundaryDelta_self_label (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (w : Sym2 V → R) [Ring R] (label : V → Fin k) (v : V) (i : Fin k) :
    segmentBoundaryDelta G w label v (label v) i = 0 := by
  simp [segmentBoundaryDelta_def]

lemma segmentBoundaryDelta_target_of_ne (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (w : Sym2 V → R) [Ring R] {label : V → Fin k} {v : V} {q : Fin k} (hq : q ≠ label v) :
    segmentBoundaryDelta G w label v q q = boundaryMoveGain G w label v q := by
  simp [segmentBoundaryDelta_def, hq.symm]

lemma segmentBoundaryDelta_source_of_ne (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (w : Sym2 V → R) [Ring R] {label : V → Fin k} {v : V} {q : Fin k} (hq : q ≠ label v) :
    segmentBoundaryDelta G w label v q (label v) = boundaryMoveGain G w label v (label v) := by
  simp [segmentBoundaryDelta_def, hq.symm]

lemma segmentBoundaryDelta_of_ne_of_ne (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (w : Sym2 V → R) [Ring R] (label : V → Fin k) (v : V) {q i : Fin k}
    (hiq : i ≠ q) (hip : i ≠ label v) :
    segmentBoundaryDelta G w label v q i = 0 := by
  simp [segmentBoundaryDelta_def, hiq, hip]

private lemma cutBoundary_moveVertex_sub_eq_sum_neighborFinset [DecidableEq V] (G : SimpleGraph V)
    [Fintype V] [DecidableRel G.Adj] (w : Sym2 V → R) [AddCommGroup R] (label : V → Fin k)
    (v : V) (q i : Fin k) :
    cutBoundary G w (segment (moveVertex label v q) i) - cutBoundary G w (segment label i) =
      ∑ u ∈ G.neighborFinset v,
        ((if (moveVertex label v q v = i) ≠ (moveVertex label v q u = i) then
            w s(v, u) else 0) -
          (if (label v = i) ≠ (label u = i) then w s(v, u) else 0)) := by
  classical
  rw [cutBoundary_eq_sum_edgeFinset, cutBoundary_eq_sum_edgeFinset, Finset.sum_filter,
    Finset.sum_filter, ← Finset.sum_sub_distrib]
  have hdiff :
      (∑ e ∈ G.edgeFinset,
          ((if e.Crosses (segment (moveVertex label v q) i : Set V) then w e else 0) -
            (if e.Crosses (segment label i : Set V) then w e else 0))) =
        ∑ u ∈ G.neighborFinset v,
          ((if s(v, u).Crosses (segment (moveVertex label v q) i : Set V) then w s(v, u) else 0) -
            (if s(v, u).Crosses (segment label i : Set V) then w s(v, u) else 0)) := by
    refine sum_edgeFinset_sub_eq_sum_neighborFinset G v _ _ fun e _ hve ↦ ?_
    induction e using Sym2.inductionOn with
    | _ x y =>
      have hxv : x ≠ v := fun h ↦ hve (by simp [h])
      have hyv : y ≠ v := fun h ↦ hve (by simp [h])
      simp [Sym2.crosses_mk_iff, mem_segment_iff, moveVertex_of_ne label hxv,
        moveVertex_of_ne label hyv]
  rw [hdiff]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  simp only [Sym2.crosses_mk_iff, Finset.mem_coe, mem_segment_iff]
  by_cases h2 : moveVertex label v q u = i <;>
    by_cases h3 : label v = i <;> by_cases h4 : label u = i <;>
    simp [h2, h3, h4]

/-- Single-transfer boundary identity: `segmentBoundaryDelta G w label v q i` equals the exact
change in `cutBoundary` of segment `i` under `moveVertex label v q`. -/
theorem segmentBoundaryDelta_eq_cutBoundary_sub [DecidableEq V] (G : SimpleGraph V) [Fintype V]
    [DecidableRel G.Adj] (w : Sym2 V → R) [Ring R] (label : V → Fin k) (v : V) (q i : Fin k) :
    segmentBoundaryDelta G w label v q i =
      cutBoundary G w (segment (moveVertex label v q) i) - cutBoundary G w (segment label i) := by
  by_cases hqv : label v = q
  · rw [← hqv, moveVertex_same_label, segmentBoundaryDelta_self_label, sub_self]
  · by_cases hiq : i = q
    · subst hiq
      rw [segmentBoundaryDelta_target_of_ne G w (Ne.symm hqv),
        boundaryMoveGain_of_ne G w hqv, cutBoundary_moveVertex_sub_eq_sum_neighborFinset,
        weightedDeg_def, neighborSegWeight_def, Finset.sum_filter, Finset.mul_sum,
        ← Finset.sum_sub_distrib]
      symm
      refine Finset.sum_congr rfl fun u hu ↦ ?_
      have huv : u ≠ v := ((G.mem_neighborFinset v u).mp hu).ne'
      by_cases hlu : label u = i
      · simp only [moveVertex_self, moveVertex_of_ne label huv, hqv, hlu, ↓reduceIte, ne_eq,
          not_true_eq_false, false_ne_true, not_false_eq_true]
        rw [two_mul, ← sub_sub, sub_self]
      · simp [moveVertex_self, moveVertex_of_ne label huv, hqv, hlu]
    · by_cases hip : i = label v
      · subst hip
        rw [segmentBoundaryDelta_source_of_ne G w (Ne.symm hqv),
          boundaryMoveGain_self_label, cutBoundary_moveVertex_sub_eq_sum_neighborFinset,
          weightedDeg_def, neighborSegWeight_def, Finset.sum_filter, Finset.mul_sum,
          ← Finset.sum_sub_distrib]
        symm
        refine Finset.sum_congr rfl fun u hu ↦ ?_
        have huv : u ≠ v := ((G.mem_neighborFinset v u).mp hu).ne'
        by_cases hlu : label u = label v
        · simp only [moveVertex_self, moveVertex_of_ne label huv, Ne.symm hqv, hlu, ↓reduceIte,
            ne_eq, false_ne_true, not_false_eq_true, not_true_eq_false, sub_zero]
          rw [two_mul, add_sub_cancel_right]
        · simp [moveVertex_self, moveVertex_of_ne label huv, Ne.symm hqv, hlu]
      · rw [segmentBoundaryDelta_of_ne_of_ne G w label v hiq hip]
        have hseg : segment (moveVertex label v q) i = segment label i := by
          ext x
          simp only [mem_segment_iff]
          by_cases hxv : x = v
          · subst hxv; simp [Ne.symm hiq, Ne.symm hip]
          · simp [moveVertex_of_ne label hxv]
        rw [hseg, sub_self]

/-- Corollary of `segmentBoundaryDelta_eq_cutBoundary_sub` for destination `q ≠ label v`. -/
theorem boundaryMoveGain_eq_cutBoundary_sub_of_ne [DecidableEq V] (G : SimpleGraph V) [Fintype V]
    [DecidableRel G.Adj] (w : Sym2 V → R) [Ring R] (label : V → Fin k) {v : V} {q : Fin k}
    (hq : q ≠ label v) :
    boundaryMoveGain G w label v q =
      cutBoundary G w (segment (moveVertex label v q) q) - cutBoundary G w (segment label q) := by
  rw [← segmentBoundaryDelta_target_of_ne G w hq, segmentBoundaryDelta_eq_cutBoundary_sub]

/-- Corollary of `segmentBoundaryDelta_eq_cutBoundary_sub` for the source segment `label v` when
`q ≠ label v`. -/
theorem boundaryMoveGain_eq_cutBoundary_sub_of_eq [DecidableEq V] (G : SimpleGraph V) [Fintype V]
    [DecidableRel G.Adj] (w : Sym2 V → R) [Ring R] (label : V → Fin k) {v : V} {q : Fin k}
    (hq : q ≠ label v) :
    boundaryMoveGain G w label v (label v) =
      cutBoundary G w (segment (moveVertex label v q) (label v)) -
        cutBoundary G w (segment label (label v)) := by
  rw [← segmentBoundaryDelta_source_of_ne G w hq, segmentBoundaryDelta_eq_cutBoundary_sub]

/-- Bucket-array range bound for `cutMoveGain` under nonnegative edge weights: every entry lies
in `[-maxWeightedDeg G w, maxWeightedDeg G w]`. -/
theorem cutMoveGain_bounds (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] [Nonempty V]
    {w : Sym2 V → R} [AddCommGroup R] [LinearOrder R] [IsOrderedAddMonoid R]
    (hw : ∀ u v, G.Adj u v → 0 ≤ w s(u, v)) (label : V → Fin k) (v : V) (q : Fin k) :
    -(maxWeightedDeg G w) ≤ cutMoveGain G w label v q ∧
      cutMoveGain G w label v q ≤ maxWeightedDeg G w := by
  have h1 : 0 ≤ neighborSegWeight G w label v (label v) :=
    neighborSegWeight_nonneg hw label v (label v)
  have h2 : neighborSegWeight G w label v (label v) ≤ weightedDeg G w v :=
    neighborSegWeight_le_weightedDeg hw label v (label v)
  have h3 : 0 ≤ neighborSegWeight G w label v q := neighborSegWeight_nonneg hw label v q
  have h4 : neighborSegWeight G w label v q ≤ weightedDeg G w v :=
    neighborSegWeight_le_weightedDeg hw label v q
  have hmax : weightedDeg G w v ≤ maxWeightedDeg G w := weightedDeg_le_maxWeightedDeg G w v
  rw [cutMoveGain_def]
  constructor
  · have hsub : -(weightedDeg G w v) ≤ 0 - neighborSegWeight G w label v q := by
      simpa using neg_le_neg h4
    exact (neg_le_neg hmax).trans (hsub.trans (sub_le_sub_right h1 _))
  · exact (sub_le_self _ h3).trans (h2.trans hmax)

/-- Bucket-array range bound for `boundaryMoveGain` under nonnegative edge weights: every entry
lies in `[-maxWeightedDeg G w, maxWeightedDeg G w]`. -/
theorem boundaryMoveGain_bounds (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] [Nonempty V]
    {w : Sym2 V → R} [Ring R] [LinearOrder R] [IsOrderedAddMonoid R]
    (hw : ∀ u v, G.Adj u v → 0 ≤ w s(u, v)) (label : V → Fin k) (v : V) (q : Fin k) :
    -(maxWeightedDeg G w) ≤ boundaryMoveGain G w label v q ∧
      boundaryMoveGain G w label v q ≤ maxWeightedDeg G w := by
  have h0 : 0 ≤ neighborSegWeight G w label v q := neighborSegWeight_nonneg hw label v q
  have hle : neighborSegWeight G w label v q ≤ weightedDeg G w v :=
    neighborSegWeight_le_weightedDeg hw label v q
  have h2nonneg : 0 ≤ 2 * neighborSegWeight G w label v q := by
    rw [two_mul]; exact add_nonneg h0 h0
  have h2le : 2 * neighborSegWeight G w label v q ≤ weightedDeg G w v + weightedDeg G w v := by
    rw [two_mul]; exact add_le_add hle hle
  have hmax : weightedDeg G w v ≤ maxWeightedDeg G w := weightedDeg_le_maxWeightedDeg G w v
  rw [boundaryMoveGain_def]
  split_ifs
  · constructor
    · exact (neg_le_neg hmax).trans (by simpa using sub_le_sub_right h2nonneg (weightedDeg G w v))
    · have hsub : 2 * neighborSegWeight G w label v q - weightedDeg G w v ≤
          (weightedDeg G w v + weightedDeg G w v) - weightedDeg G w v :=
        sub_le_sub_right h2le _
      rw [add_sub_cancel_right] at hsub
      exact hsub.trans hmax
  · constructor
    · have hsub : weightedDeg G w v - (weightedDeg G w v + weightedDeg G w v) ≤
          weightedDeg G w v - 2 * neighborSegWeight G w label v q :=
        sub_le_sub_left h2le _
      rw [sub_add_cancel_left] at hsub
      exact (neg_le_neg hmax).trans hsub
    · exact (sub_le_self _ h2nonneg).trans hmax

end MoveGainMatrices

/-! ### 3. Single-Transfer Move-Gain Update Dynamics and Locality -/

section SingleMoveDynamics

variable {V R : Type*} {k : ℕ}

/-- Exact update of row `v` of `cutMoveGain` after moving `v` to segment `qv`. -/
theorem cutMoveGain_moveVertex_self [DecidableEq V] (G : SimpleGraph V) [Fintype V]
    [DecidableRel G.Adj] (w : Sym2 V → R) [AddCommGroup R] (label : V → Fin k)
    (v : V) (qv i : Fin k) :
    cutMoveGain G w (moveVertex label v qv) v i =
      if i = qv then 0 else cutMoveGain G w label v i - cutMoveGain G w label v qv := by
  simp only [cutMoveGain_def, moveVertex_self, neighborSegWeight_moveVertex_self]
  split_ifs with hi
  · subst hi; simp
  · abel

/-- Special case of `cutMoveGain_moveVertex_self` at the previous segment `label v`. -/
theorem cutMoveGain_moveVertex_self_prev [DecidableEq V] (G : SimpleGraph V) [Fintype V]
    [DecidableRel G.Adj] (w : Sym2 V → R) [AddCommGroup R] (label : V → Fin k)
    (v : V) (qv : Fin k) :
    cutMoveGain G w (moveVertex label v qv) v (label v) = - cutMoveGain G w label v qv := by
  rw [cutMoveGain_moveVertex_self]
  split_ifs with h
  · rw [← h, cutMoveGain_self_label, neg_zero]
  · rw [cutMoveGain_self_label, zero_sub]

/-- Exact update of row `v` of `boundaryMoveGain` after moving `v` to a distinct segment
`qv ≠ label v`: entries at `label v` and `qv` negate, while all other entries are preserved. -/
theorem boundaryMoveGain_moveVertex_self [DecidableEq V] (G : SimpleGraph V) [Fintype V]
    [DecidableRel G.Adj] (w : Sym2 V → R) [Ring R] (label : V → Fin k) {v : V} {qv : Fin k}
    (hq : qv ≠ label v) (i : Fin k) :
    boundaryMoveGain G w (moveVertex label v qv) v i =
      if i = label v ∨ i = qv then - boundaryMoveGain G w label v i
      else boundaryMoveGain G w label v i := by
  simp only [boundaryMoveGain_def, moveVertex_self, neighborSegWeight_moveVertex_self]
  by_cases hil : i = label v
  · subst hil
    simp [hq.symm, hq]
  · by_cases hiq : i = qv
    · subst hiq
      simp [hil, Ne.symm hil]
    · simp [hil, hiq, Ne.symm hil, Ne.symm hiq]

/-- Locality of `cutMoveGain`: moving `v` does not affect any entry `(x, i)` with `x ≠ v` and
`¬ G.Adj x v`. -/
theorem cutMoveGain_moveVertex_of_ne_of_not_adj [DecidableEq V] (G : SimpleGraph V) [Fintype V]
    [DecidableRel G.Adj] (w : Sym2 V → R) [AddCommGroup R] (label : V → Fin k) {x v : V}
    (hxv : x ≠ v) (hnadj : ¬ G.Adj x v) (qv i : Fin k) :
    cutMoveGain G w (moveVertex label v qv) x i = cutMoveGain G w label x i := by
  simp only [cutMoveGain_def, moveVertex_of_ne label hxv,
    neighborSegWeight_moveVertex_of_not_adj G w label hnadj]

/-- Locality of `boundaryMoveGain`: moving `v` does not affect any entry `(x, i)` with `x ≠ v`
and `¬ G.Adj x v`. -/
theorem boundaryMoveGain_moveVertex_of_ne_of_not_adj [DecidableEq V] (G : SimpleGraph V)
    [Fintype V] [DecidableRel G.Adj] (w : Sym2 V → R) [Ring R] (label : V → Fin k) {x v : V}
    (hxv : x ≠ v) (hnadj : ¬ G.Adj x v) (qv i : Fin k) :
    boundaryMoveGain G w (moveVertex label v qv) x i = boundaryMoveGain G w label x i := by
  simp only [boundaryMoveGain_def, moveVertex_of_ne label hxv,
    neighborSegWeight_moveVertex_of_not_adj G w label hnadj]

private lemma card_filter_ne_le_of_eq_of_not_adj {α : Type*} [DecidableEq α]
    (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] (v : V) (f g : V → Fin k → α)
    (hloc : ∀ x i, x ≠ v → ¬ G.Adj x v → f x i = g x i) :
    (Finset.univ.filter fun p : V × Fin k ↦ f p.1 p.2 ≠ g p.1 p.2).card ≤
      k * (G.degree v + 1) := by
  classical
  have hsub :
      (Finset.univ.filter fun p : V × Fin k ↦ f p.1 p.2 ≠ g p.1 p.2) ⊆
        (insert v (G.neighborFinset v)) ×ˢ (Finset.univ : Finset (Fin k)) := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    simp only [Finset.mem_product, Finset.mem_insert, mem_neighborFinset, Finset.mem_univ,
      and_true]
    by_contra hnot
    push Not at hnot
    exact hp (hloc p.1 p.2 hnot.1 (fun h ↦ hnot.2 h.symm))
  calc
    (Finset.univ.filter fun p : V × Fin k ↦ f p.1 p.2 ≠ g p.1 p.2).card ≤
        ((insert v (G.neighborFinset v)) ×ˢ (Finset.univ : Finset (Fin k))).card :=
      Finset.card_le_card hsub
    _ = (insert v (G.neighborFinset v)).card * k := by
      rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
    _ ≤ (G.degree v + 1) * k := by
      rw [← G.card_neighborFinset_eq_degree]
      exact Nat.mul_le_mul_right k (Finset.card_insert_le v (G.neighborFinset v))
    _ = k * (G.degree v + 1) := Nat.mul_comm _ _

/-- At most `k * (G.degree v + 1)` entries of `cutMoveGain` can change when moving vertex `v`. -/
theorem card_filter_cutMoveGain_moveVertex_ne_le [DecidableEq V] (G : SimpleGraph V) [Fintype V]
    [DecidableRel G.Adj] (w : Sym2 V → R) [AddCommGroup R] [DecidableEq R] (label : V → Fin k)
    (v : V) (qv : Fin k) :
    (Finset.univ.filter fun p : V × Fin k ↦
      cutMoveGain G w (moveVertex label v qv) p.1 p.2 ≠ cutMoveGain G w label p.1 p.2).card ≤
        k * (G.degree v + 1) :=
  card_filter_ne_le_of_eq_of_not_adj G v _ _ fun _ i hx hn ↦
    cutMoveGain_moveVertex_of_ne_of_not_adj G w label hx hn qv i

/-- At most `k * (G.degree v + 1)` entries of `boundaryMoveGain` can change when moving vertex
`v`. -/
theorem card_filter_boundaryMoveGain_moveVertex_ne_le [DecidableEq V] (G : SimpleGraph V)
    [Fintype V] [DecidableRel G.Adj] (w : Sym2 V → R) [Ring R] [DecidableEq R]
    (label : V → Fin k) (v : V) (qv : Fin k) :
    (Finset.univ.filter fun p : V × Fin k ↦
      boundaryMoveGain G w (moveVertex label v qv) p.1 p.2 ≠
        boundaryMoveGain G w label p.1 p.2).card ≤
        k * (G.degree v + 1) :=
  card_filter_ne_le_of_eq_of_not_adj G v _ _ fun _ i hx hn ↦
    boundaryMoveGain_moveVertex_of_ne_of_not_adj G w label hx hn qv i

end SingleMoveDynamics

/-! ### 4. Double-Transfer Correction Coefficients and Decompositions -/

section DoubleMoveDynamics

variable {V R : Type*} {k : ℕ}

/-- Double-transfer correction coefficient $\widetilde{\phi}$ adjusting the sum of two single
cut move gains `(pu → qu)` and `(pv → qv)` across an adjacent edge `{u, v}`. -/
@[expose]
def cutDoubleCorr (pu qu pv qv : Fin k) : ℤ :=
  (if qu ≠ qv then 1 else 0) - (if qu ≠ pv then 1 else 0) -
    (if pu ≠ qv then 1 else 0) + (if pu ≠ pv then 1 else 0)

lemma cutDoubleCorr_def (pu qu pv qv : Fin k) :
    cutDoubleCorr pu qu pv qv =
      (if qu ≠ qv then 1 else 0) - (if qu ≠ pv then 1 else 0) -
        (if pu ≠ qv then 1 else 0) + (if pu ≠ pv then 1 else 0) := rfl

@[simp, grind =]
lemma cutDoubleCorr_self_left (pu pv qv : Fin k) : cutDoubleCorr pu pu pv qv = 0 := by
  simp [cutDoubleCorr_def]

@[simp, grind =]
lemma cutDoubleCorr_self_right (pu qu pv : Fin k) : cutDoubleCorr pu qu pv pv = 0 := by
  simp [cutDoubleCorr_def]

lemma cutDoubleCorr_swap (pu qu pv qv : Fin k) :
    cutDoubleCorr pv qv pu qu = cutDoubleCorr pu qu pv qv := by
  simp only [cutDoubleCorr_def, ne_comm]
  ring

lemma cutDoubleCorr_of_source_eq_of_target_eq {pu qu pv qv : Fin k}
    (hpu : pu ≠ qu) (hp : pu = pv) (hq : qu = qv) :
    cutDoubleCorr pu qu pv qv = -2 := by
  subst hp; subst hq; simp [cutDoubleCorr_def, hpu, hpu.symm]

lemma cutDoubleCorr_of_cross_eq {pu qu pv qv : Fin k}
    (hpu : pu ≠ qu) (hpq : qu = pv) (hqp : pu = qv) :
    cutDoubleCorr pu qu pv qv = 2 := by
  subst hpq; subst hqp; simp [cutDoubleCorr_def, hpu, hpu.symm]

lemma cutDoubleCorr_of_source_eq_of_target_ne {pu qu pv qv : Fin k}
    (hpu : pu ≠ qu) (hpv : pv ≠ qv) (hp : pu = pv) (hq : qu ≠ qv) :
    cutDoubleCorr pu qu pv qv = -1 := by
  subst hp; simp [cutDoubleCorr_def, hpu.symm, hpv, hq]

lemma cutDoubleCorr_of_source_eq_target_of_ne {pu qu pv qv : Fin k}
    (hpu : pu ≠ qu) (hpv : pv ≠ qv) (hpq : pu = qv) (hqp : qu ≠ pv) :
    cutDoubleCorr pu qu pv qv = 1 := by
  subst hpq; simp [cutDoubleCorr_def, hpu.symm, hqp, hpv.symm]

lemma cutDoubleCorr_of_source_ne_of_target_eq {pu qu pv qv : Fin k}
    (hpu : pu ≠ qu) (hpv : pv ≠ qv) (hp : pu ≠ pv) (hq : qu = qv) :
    cutDoubleCorr pu qu pv qv = -1 := by
  subst hq; simp [cutDoubleCorr_def, hpu, hpv.symm, hp]

lemma cutDoubleCorr_of_target_eq_source_of_ne {pu qu pv qv : Fin k}
    (hpu : pu ≠ qu) (hpv : pv ≠ qv) (hpq : pu ≠ qv) (hqp : qu = pv) :
    cutDoubleCorr pu qu pv qv = 1 := by
  subst hqp; simp [cutDoubleCorr_def, hpv, hpu, hpq]

lemma cutDoubleCorr_of_disjoint {pu qu pv qv : Fin k}
    (h1 : pu ≠ pv) (h2 : pu ≠ qv) (h3 : qu ≠ pv) (h4 : qu ≠ qv) :
    cutDoubleCorr pu qu pv qv = 0 := by
  simp [cutDoubleCorr_def, h1, h2, h3, h4]

lemma abs_cutDoubleCorr_le_two (pu qu pv qv : Fin k) : |cutDoubleCorr pu qu pv qv| ≤ 2 := by
  rw [cutDoubleCorr_def]; split_ifs <;> norm_num

/-- Double-transfer boundary correction coefficient $\widehat{\phi}^{\{i\}}$ adjusting the
change in `cutBoundary` of segment `i` for moves `(pu → qu)` and `(pv → qv)` across `{u, v}`. -/
@[expose]
def boundaryDoubleCorr (pu qu pv qv i : Fin k) : ℤ :=
  -2 * ((if i = qu then 1 else 0) - (if i = pu then 1 else 0)) *
    ((if i = qv then 1 else 0) - (if i = pv then 1 else 0))

lemma boundaryDoubleCorr_def (pu qu pv qv i : Fin k) :
    boundaryDoubleCorr pu qu pv qv i =
      -2 * ((if i = qu then 1 else 0) - (if i = pu then 1 else 0)) *
        ((if i = qv then 1 else 0) - (if i = pv then 1 else 0)) := rfl

@[simp, grind =]
lemma boundaryDoubleCorr_self_left (pu pv qv i : Fin k) :
    boundaryDoubleCorr pu pu pv qv i = 0 := by
  simp [boundaryDoubleCorr_def]

@[simp, grind =]
lemma boundaryDoubleCorr_self_right (pu qu pv i : Fin k) :
    boundaryDoubleCorr pu qu pv pv i = 0 := by
  simp [boundaryDoubleCorr_def]

lemma boundaryDoubleCorr_swap (pu qu pv qv i : Fin k) :
    boundaryDoubleCorr pv qv pu qu i = boundaryDoubleCorr pu qu pv qv i := by
  simp only [boundaryDoubleCorr_def]; ring

lemma boundaryDoubleCorr_of_ne_left {pu qu pv qv i : Fin k} (hpu : i ≠ pu) (hqu : i ≠ qu) :
    boundaryDoubleCorr pu qu pv qv i = 0 := by
  simp [boundaryDoubleCorr_def, hpu, hqu]

lemma boundaryDoubleCorr_of_ne_right {pu qu pv qv i : Fin k} (hpv : i ≠ pv) (hqv : i ≠ qv) :
    boundaryDoubleCorr pu qu pv qv i = 0 := by
  simp [boundaryDoubleCorr_def, hpv, hqv]

lemma boundaryDoubleCorr_of_source_eq_of_target_eq {pu qu pv qv : Fin k}
    (hpu : pu ≠ qu) (hp : pu = pv) (hq : qu = qv) :
    boundaryDoubleCorr pu qu pv qv pu = -2 ∧ boundaryDoubleCorr pu qu pv qv qu = -2 := by
  subst hp; subst hq; simp [boundaryDoubleCorr_def, hpu, hpu.symm]

lemma boundaryDoubleCorr_of_cross_eq {pu qu pv qv : Fin k}
    (hpu : pu ≠ qu) (hpq : qu = pv) (hqp : pu = qv) :
    boundaryDoubleCorr pu qu pv qv pu = 2 ∧ boundaryDoubleCorr pu qu pv qv qu = 2 := by
  subst hpq; subst hqp; simp [boundaryDoubleCorr_def, hpu, hpu.symm]

lemma boundaryDoubleCorr_of_source_eq_of_target_ne {pu qu pv qv : Fin k}
    (hpu : pu ≠ qu) (hpv : pv ≠ qv) (hp : pu = pv) (hq : qu ≠ qv) :
    boundaryDoubleCorr pu qu pv qv pu = -2 ∧
      boundaryDoubleCorr pu qu pv qv qu = 0 ∧ boundaryDoubleCorr pu qu pv qv qv = 0 := by
  subst hp; simp [boundaryDoubleCorr_def, hpu, hpu.symm, hpv, hpv.symm, hq, hq.symm]

lemma boundaryDoubleCorr_of_source_eq_target_of_ne {pu qu pv qv : Fin k}
    (hpu : pu ≠ qu) (hpv : pv ≠ qv) (hpq : pu = qv) (hqp : qu ≠ pv) :
    boundaryDoubleCorr pu qu pv qv pu = 2 ∧
      boundaryDoubleCorr pu qu pv qv pv = 0 ∧ boundaryDoubleCorr pu qu pv qv qu = 0 := by
  subst hpq; simp [boundaryDoubleCorr_def, hpu, hpu.symm, hpv, hpv.symm, hqp, hqp.symm]

lemma boundaryDoubleCorr_of_source_ne_of_target_eq {pu qu pv qv : Fin k}
    (hpu : pu ≠ qu) (hpv : pv ≠ qv) (hp : pu ≠ pv) (hq : qu = qv) :
    boundaryDoubleCorr pu qu pv qv pu = 0 ∧
      boundaryDoubleCorr pu qu pv qv pv = 0 ∧ boundaryDoubleCorr pu qu pv qv qu = -2 := by
  subst hq; simp [boundaryDoubleCorr_def, hpu, hpu.symm, hp, hp.symm, hpv, hpv.symm]

lemma boundaryDoubleCorr_of_target_eq_source_of_ne {pu qu pv qv : Fin k}
    (hpu : pu ≠ qu) (hpv : pv ≠ qv) (hpq : pu ≠ qv) (hqp : qu = pv) :
    boundaryDoubleCorr pu qu pv qv pu = 0 ∧
      boundaryDoubleCorr pu qu pv qv qu = 2 ∧ boundaryDoubleCorr pu qu pv qv qv = 0 := by
  subst hqp; simp [boundaryDoubleCorr_def, hpu, hpu.symm, hpv, hpv.symm, hpq, hpq.symm]

lemma boundaryDoubleCorr_of_disjoint {pu qu pv qv : Fin k}
    (h1 : pu ≠ pv) (h2 : pu ≠ qv) (h3 : qu ≠ pv) (h4 : qu ≠ qv) (i : Fin k) :
    boundaryDoubleCorr pu qu pv qv i = 0 := by
  rw [boundaryDoubleCorr_def]
  by_cases hiu : i = pu <;> by_cases hiqu : i = qu <;>
    by_cases hiv : i = pv <;> by_cases hiqv : i = qv <;> simp_all

lemma abs_boundaryDoubleCorr_le_two (pu qu pv qv i : Fin k) :
    |boundaryDoubleCorr pu qu pv qv i| ≤ 2 := by
  rw [boundaryDoubleCorr_def]; split_ifs <;> norm_num

/-- Exact neighbor update formula for `cutMoveGain` when moving an adjacent vertex `v` to `qv`. -/
theorem cutMoveGain_moveVertex_of_adj [DecidableEq V] (G : SimpleGraph V) [Fintype V]
    [DecidableRel G.Adj] (w : Sym2 V → R) [AddCommGroup R] (label : V → Fin k) {u v : V}
    (hadj : G.Adj u v) (qv qu : Fin k) :
    cutMoveGain G w (moveVertex label v qv) u qu =
      cutMoveGain G w label u qu + (cutDoubleCorr (label u) qu (label v) qv) • w s(u, v) := by
  have huv : u ≠ v := G.ne_of_adj hadj
  simp only [cutMoveGain_def, moveVertex_of_ne label huv,
    neighborSegWeight_moveVertex_of_adj G w label hadj, cutDoubleCorr_def]
  by_cases huqv : label u = qv <;> by_cases hulv : label u = label v <;>
    by_cases hqqv : qu = qv <;> by_cases hqlv : qu = label v <;>
    simp_all <;> abel

/-- Exact neighbor update formula for `boundaryMoveGain` at segment `i` when moving an adjacent
vertex `v` to `qv`. -/
theorem boundaryMoveGain_moveVertex_of_adj [DecidableEq V] (G : SimpleGraph V) [Fintype V]
    [DecidableRel G.Adj] (w : Sym2 V → R) [Ring R] (label : V → Fin k) {u v : V}
    (hadj : G.Adj u v) (qv i : Fin k) :
    boundaryMoveGain G w (moveVertex label v qv) u i =
      boundaryMoveGain G w label u i +
        ((if label u = i then (2 : ℤ) else -2) *
          ((if i = qv then 1 else 0) - (if i = label v then 1 else 0))) • w s(u, v) := by
  have huv : u ≠ v := G.ne_of_adj hadj
  simp only [boundaryMoveGain_def, moveVertex_of_ne label huv,
    neighborSegWeight_moveVertex_of_adj G w label hadj]
  by_cases hui : label u = i
  · subst hui
    by_cases hiqv : label u = qv <;> by_cases hilv : label u = label v
    · subst hiqv; simp [hilv]
    · subst hiqv
      simp only [↓reduceIte, hilv, sub_zero, mul_one, zsmul_eq_mul, Int.cast_ofNat, two_mul]
      abel
    · rw [hilv] at hiqv
      simp only [↓reduceIte, hilv, hiqv, zero_sub, mul_neg, mul_one, zsmul_eq_mul,
        Int.cast_neg, Int.cast_ofNat, neg_mul, two_mul]
      abel
    · simp [hiqv, hilv]
  · by_cases hiqv : i = qv <;> by_cases hilv : i = label v
    · subst hiqv; subst hilv; simp [hui]
    · subst hiqv
      simp only [hui, ↓reduceIte, hilv, sub_zero, mul_one, zsmul_eq_mul,
        Int.cast_neg, Int.cast_ofNat, neg_mul, two_mul]
      abel
    · subst hilv
      simp only [hui, ↓reduceIte, hiqv, zero_sub, mul_neg, neg_neg, mul_one,
        zsmul_eq_mul, Int.cast_ofNat, two_mul]
      abel
    · simp [hui, hiqv, hilv]

/-- Neighbor entries of `boundaryMoveGain` outside `{label v, qv}` remain unchanged under moving
vertex `v` to `qv`. -/
theorem boundaryMoveGain_moveVertex_of_adj_of_ne [DecidableEq V] (G : SimpleGraph V) [Fintype V]
    [DecidableRel G.Adj] (w : Sym2 V → R) [Ring R] (label : V → Fin k) {u v : V}
    (hadj : G.Adj u v) {qv i : Fin k} (hilv : i ≠ label v) (hiqv : i ≠ qv) :
    boundaryMoveGain G w (moveVertex label v qv) u i = boundaryMoveGain G w label u i := by
  rw [boundaryMoveGain_moveVertex_of_adj G w label hadj]
  simp [hilv, hiqv]

/-- On `i ∈ {label u, qu}` for `qu ≠ label u`, the neighbor update of `boundaryMoveGain` is
governed by `boundaryDoubleCorr (label u) qu (label v) qv i`. -/
theorem boundaryMoveGain_moveVertex_of_adj_eq_doubleCorr [DecidableEq V] (G : SimpleGraph V)
    [Fintype V] [DecidableRel G.Adj] (w : Sym2 V → R) [Ring R] (label : V → Fin k) {u v : V}
    (hadj : G.Adj u v) {qu qv i : Fin k} (hqu : qu ≠ label u) (hi : i = label u ∨ i = qu) :
    boundaryMoveGain G w (moveVertex label v qv) u i =
      boundaryMoveGain G w label u i +
        (boundaryDoubleCorr (label u) qu (label v) qv i) • w s(u, v) := by
  rw [boundaryMoveGain_moveVertex_of_adj G w label hadj, boundaryDoubleCorr_def]
  rcases hi with rfl | rfl
  · simp [hqu.symm, mul_assoc]
  · simp [hqu, Ne.symm hqu, mul_assoc]

/-- Exact double-transfer decomposition for `cutValue` when `u ≠ v`: the change under
`movePair label u qu v qv` equals the sum of single-transfer cut gains plus the
`cutDoubleCorr`-weighted edge correction across `s(u, v)`. -/
theorem cutValue_movePair_sub [DecidableEq V] (G : SimpleGraph V) [Fintype V]
    [DecidableRel G.Adj] (w : Sym2 V → R) [AddCommGroup R] (label : V → Fin k) {u v : V}
    (huv : u ≠ v) (qu qv : Fin k) :
    cutValue G w (movePair label u qu v qv) - cutValue G w label =
      cutMoveGain G w label u qu + cutMoveGain G w label v qv +
        (cutDoubleCorr (label u) qu (label v) qv) • pairEdgeWeight G w s(u, v) := by
  have htelescope :
      cutValue G w (movePair label u qu v qv) - cutValue G w label =
        cutMoveGain G w (moveVertex label u qu) v qv + cutMoveGain G w label u qu := by
    rw [movePair_def, cutMoveGain_eq_cutValue_sub, cutMoveGain_eq_cutValue_sub]
    abel
  rw [htelescope]
  by_cases hadj : G.Adj v u
  · rw [cutMoveGain_moveVertex_of_adj G w label hadj, cutDoubleCorr_swap,
      pairEdgeWeight_of_adj hadj.symm, Sym2.eq_swap (a := v) (b := u)]
    abel
  · rw [cutMoveGain_moveVertex_of_ne_of_not_adj G w label huv.symm hadj,
      pairEdgeWeight_of_not_adj (fun h ↦ hadj h.symm), smul_zero, add_zero, add_comm]

/-- Exact double-transfer decomposition for `cutBoundary` of segment `i` when `u ≠ v`: the change
under `movePair label u qu v qv` equals the sum of single-transfer segment boundary deltas plus
the `boundaryDoubleCorr`-weighted edge correction across `s(u, v)`. -/
theorem cutBoundary_movePair_sub [DecidableEq V] (G : SimpleGraph V) [Fintype V]
    [DecidableRel G.Adj] (w : Sym2 V → R) [Ring R] (label : V → Fin k) {u v : V}
    (huv : u ≠ v) (qu qv i : Fin k) :
    cutBoundary G w (segment (movePair label u qu v qv) i) - cutBoundary G w (segment label i) =
      segmentBoundaryDelta G w label u qu i + segmentBoundaryDelta G w label v qv i +
        (boundaryDoubleCorr (label u) qu (label v) qv i) • pairEdgeWeight G w s(u, v) := by
  have htelescope :
      cutBoundary G w (segment (movePair label u qu v qv) i) - cutBoundary G w (segment label i) =
        segmentBoundaryDelta G w (moveVertex label u qu) v qv i +
          segmentBoundaryDelta G w label u qu i := by
    rw [movePair_def, segmentBoundaryDelta_eq_cutBoundary_sub,
      segmentBoundaryDelta_eq_cutBoundary_sub]
    abel
  rw [htelescope]
  by_cases hqv : label v = qv
  · simp [segmentBoundaryDelta_def, hqv, moveVertex_of_ne label huv.symm]
  · by_cases hiq : i = qv
    · subst hiq
      rw [segmentBoundaryDelta_def]
      simp only [moveVertex_of_ne label huv.symm, hqv, ↓reduceIte]
      rw [segmentBoundaryDelta_target_of_ne G w (Ne.symm hqv)]
      by_cases hadj : G.Adj v u
      · rw [boundaryMoveGain_moveVertex_of_adj G w label hadj, boundaryDoubleCorr_def,
          pairEdgeWeight_of_adj hadj.symm, Sym2.eq_swap (a := v) (b := u)]
        simp only [hqv, Ne.symm hqv, ↓reduceIte, sub_zero, mul_one]
        abel
      · rw [boundaryMoveGain_moveVertex_of_ne_of_not_adj G w label huv.symm hadj,
          pairEdgeWeight_of_not_adj (fun h ↦ hadj h.symm), smul_zero, add_zero, add_comm]
    · by_cases hip : i = label v
      · subst hip
        rw [segmentBoundaryDelta_def]
        simp only [moveVertex_of_ne label huv.symm, hqv, ↓reduceIte]
        rw [segmentBoundaryDelta_source_of_ne G w (Ne.symm hqv)]
        by_cases hadj : G.Adj v u
        · rw [boundaryMoveGain_moveVertex_of_adj G w label hadj, boundaryDoubleCorr_def,
            pairEdgeWeight_of_adj hadj.symm, Sym2.eq_swap (a := v) (b := u)]
          simp only [hqv, ↓reduceIte, zero_sub, mul_neg, mul_one, neg_mul, neg_neg]
          abel
        · rw [boundaryMoveGain_moveVertex_of_ne_of_not_adj G w label huv.symm hadj,
            pairEdgeWeight_of_not_adj (fun h ↦ hadj h.symm), smul_zero, add_zero, add_comm]
      · rw [segmentBoundaryDelta_def]
        simp only [moveVertex_of_ne label huv.symm, hqv, ↓reduceIte, hiq, hip]
        simp only [segmentBoundaryDelta_of_ne_of_ne G w label v hiq hip,
          boundaryDoubleCorr_of_ne_right hip hiq, zero_smul, add_zero, zero_add]

end DoubleMoveDynamics

/-! ### 5. Concrete Witnesses on `Fin 4` -/

section Witnesses

/-- Positive witness on $K_4$: moving vertices `0` and `1` out of segment `0` into segment `1`
under a proper $3$-cut gives a nonzero double-transfer correction `cutDoubleCorr = -2` matching
`cutValue_movePair_sub`. -/
theorem exists_cutValue_movePair_witness_finFour :
    ∃ (l : Fin 4 → Fin 3), IsProperCut l ∧
      cutDoubleCorr (l 0) 1 (l 1) 1 = -2 ∧
      cutValue (⊤ : SimpleGraph (Fin 4)) (fun _ ↦ (1 : ℤ)) (movePair l 0 1 1 1) -
          cutValue (⊤ : SimpleGraph (Fin 4)) (fun _ ↦ (1 : ℤ)) l = -2 ∧
      cutMoveGain (⊤ : SimpleGraph (Fin 4)) (fun _ ↦ (1 : ℤ)) l 0 1 = 0 ∧
      cutMoveGain (⊤ : SimpleGraph (Fin 4)) (fun _ ↦ (1 : ℤ)) l 1 1 = 0 := by
  let l : Fin 4 → Fin 3 := fun v ↦ if v.1 < 2 then 0 else if v.1 = 2 then 1 else 2
  refine ⟨l, (isProperCut_iff_surjective l).mpr fun p ↦ ?_, by decide, ?_, ?_, ?_⟩
  · fin_cases p
    · exact ⟨0, by simp [l]⟩
    · exact ⟨2, by simp [l]⟩
    · exact ⟨3, by simp [l]⟩
  · have hsub := cutValue_movePair_sub (⊤ : SimpleGraph (Fin 4)) (fun _ ↦ (1 : ℤ)) l
      (by decide : (0 : Fin 4) ≠ 1) 1 1
    have hc : cutDoubleCorr (l 0) 1 (l 1) 1 = -2 := by decide
    have hg0 : cutMoveGain (⊤ : SimpleGraph (Fin 4)) (fun _ ↦ (1 : ℤ)) l 0 1 = 0 := by decide
    have hg1 : cutMoveGain (⊤ : SimpleGraph (Fin 4)) (fun _ ↦ (1 : ℤ)) l 1 1 = 0 := by decide
    have hp : pairEdgeWeight (⊤ : SimpleGraph (Fin 4)) (fun _ ↦ (1 : ℤ)) s((0 : Fin 4), 1) = 1 :=
      by decide
    rw [hc, hg0, hg1, hp] at hsub
    simpa using hsub
  · decide
  · decide

/-- Locality and sharpness witness on the $4$-vertex path $P_4$: after moving vertex `2` from
segment `0` to `1`, non-neighbor `0` (`0 ≠ 2`, `¬ G.Adj 0 2`) sees zero change in `cutMoveGain`
and `boundaryMoveGain` across all segments, whereas moved vertex `2` (satisfying `¬ G.Adj 2 2`)
and adjacent neighbor `1` (satisfying `1 ≠ 2`) genuinely change. -/
theorem exists_moveGain_locality_witness_finFour :
    ∃ (G : SimpleGraph (Fin 4)) (_ : DecidableRel G.Adj) (l : Fin 4 → Fin 3),
      ¬ G.Adj 0 2 ∧ ¬ G.Adj 2 2 ∧ G.Adj 1 2 ∧
      (∀ i : Fin 3,
        cutMoveGain G (fun _ ↦ (1 : ℤ)) (moveVertex l 2 1) 0 i =
          cutMoveGain G (fun _ ↦ (1 : ℤ)) l 0 i ∧
        boundaryMoveGain G (fun _ ↦ (1 : ℤ)) (moveVertex l 2 1) 0 i =
          boundaryMoveGain G (fun _ ↦ (1 : ℤ)) l 0 i) ∧
      cutMoveGain G (fun _ ↦ (1 : ℤ)) (moveVertex l 2 1) 2 1 ≠
        cutMoveGain G (fun _ ↦ (1 : ℤ)) l 2 1 ∧
      cutMoveGain G (fun _ ↦ (1 : ℤ)) (moveVertex l 2 1) 1 0 ≠
        cutMoveGain G (fun _ ↦ (1 : ℤ)) l 1 0 := by
  let G : SimpleGraph (Fin 4) :=
    fromRel fun a b : Fin 4 ↦ a.1 + 1 = b.1 ∨ b.1 + 1 = a.1
  let l : Fin 4 → Fin 3 := fun v ↦ if v.1 < 2 then 2 else if v.1 = 2 then 0 else 1
  refine ⟨G, inferInstance, l, ?_, ?_, ?_, fun i ↦ ?_, ?_, ?_⟩
  · decide
  · exact G.loopless.irrefl 2
  · decide
  · exact ⟨cutMoveGain_moveVertex_of_ne_of_not_adj G (fun _ ↦ (1 : ℤ)) l
      (by decide) (by decide) 1 i,
      boundaryMoveGain_moveVertex_of_ne_of_not_adj G (fun _ ↦ (1 : ℤ)) l
      (by decide) (by decide) 1 i⟩
  · decide
  · decide

end Witnesses

end PaperLib.SimpleGraph
