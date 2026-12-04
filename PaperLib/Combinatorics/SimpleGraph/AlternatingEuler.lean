/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Operations
public import Mathlib.Combinatorics.SimpleGraph.Trails
public import Mathlib.Data.Set.Card
public import Mathlib.Data.ZMod.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Symmetric Differences and Kotzig's Alternating Eulerian Circuit Theorem

Develops symmetric-difference graph operations, binary symmetric-difference edge colorings, and
Kotzig's alternating Eulerian circuit theorem on finite simple graphs under standard Lean axioms
(Kotzig, *Matematický časopis* 18 (1968), 76–80; Bang-Jensen and Gutin, *Discrete Mathematics*
165–166 (1997), 39–60, Theorem 7.1):

1. **Symmetric-difference helpers**: `SimpleGraph.symmDiff_adj`, `SimpleGraph.symmDiff_edgeSet`,
   `SimpleGraph.symmDiff_neighborSet`, `SimpleGraph.SymmDiff.adjDecidable`,
   `SimpleGraph.symmDiff_le_of_le`, `SimpleGraph.ncard_neighborSet_eq_iff_ncard_sdiff_eq`, and
   `SimpleGraph.symmDiffColoring` (`symmDiffColoring_def`, `symmDiffColoring_eq_zero`,
   `symmDiffColoring_eq_one`).
2. **Alternating closed trails and Kotzig's theorem**: `SimpleGraph.IsAlternatingClosedTrail`
   (cyclically alternating `ZMod 2`-colored closed trails of even length), the degree-balance
   necessity lemma `SimpleGraph.isEulerian_balanced_of_isAlternatingClosedTrail`, the nonempty
   alternating closed trail existence theorem
   `SimpleGraph.exists_nonempty_alternating_closed_trail`, and Kotzig's alternating Eulerian
   circuit theorem `SimpleGraph.exists_alternating_isEulerian_of_connected`.
3. **Concrete `[Nontrivial]` witnesses and sharpness**:
   `SimpleGraph.exists_alternating_isEulerian_cycleGraph_four` ($C_4$ admits a balanced binary
   coloring and an alternating closed Eulerian trail) and
   `SimpleGraph.not_exists_alternating_isEulerian_cycleGraph_three` (on $C_3$, no binary edge
   coloring admits an alternating closed Eulerian trail, showing sharpness of color-balance even on
   connected Eulerian graphs).

## Main declarations

- `SimpleGraph.symmDiff_adj`, `SimpleGraph.symmDiff_edgeSet`, `SimpleGraph.symmDiff_neighborSet`,
  `SimpleGraph.SymmDiff.adjDecidable`, `SimpleGraph.symmDiff_le_of_le`,
  `SimpleGraph.ncard_neighborSet_eq_iff_ncard_sdiff_eq`, `SimpleGraph.symmDiffColoring`,
  `SimpleGraph.symmDiffColoring_def`, `SimpleGraph.symmDiffColoring_eq_zero`,
  `SimpleGraph.symmDiffColoring_eq_one`
- `SimpleGraph.IsAlternatingClosedTrail`, `SimpleGraph.isAlternatingClosedTrail_def`,
  `SimpleGraph.isAlternatingClosedTrail_iff`,
  `SimpleGraph.isEulerian_balanced_of_isAlternatingClosedTrail`,
  `SimpleGraph.exists_nonempty_alternating_closed_trail`,
  `SimpleGraph.exists_alternating_isEulerian_of_connected`
- `SimpleGraph.exists_alternating_isEulerian_cycleGraph_four`,
  `SimpleGraph.not_exists_alternating_isEulerian_cycleGraph_three`
-/

@[expose] public section

open Finset Set

namespace SimpleGraph

private lemma zmod_two_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x <;> [exact Or.inl rfl; exact Or.inr rfl]

private lemma zmod_two_eq_add_one_of_ne {x y : ZMod 2} (h : x ≠ y) : y = x + 1 := by
  rcases zmod_two_cases x with rfl | rfl <;> rcases zmod_two_cases y with rfl | rfl <;>
    first | exact absurd rfl h | decide

private lemma zmod_two_add_one_add_one (x : ZMod 2) : x + 1 + 1 = x := by
  rcases zmod_two_cases x with rfl | rfl <;> decide

private lemma zmod_two_add_one_ne (x : ZMod 2) : x + 1 ≠ x := by
  rcases zmod_two_cases x with rfl | rfl <;> decide

/-! ### 1. Symmetric-Difference Helpers for Spanning Subgraphs -/

section SymmDiffHelpers

variable {V : Type*}

/-- Adjacency characterization for the symmetric difference `symmDiff H₁ H₂` of two simple
graphs. -/
@[scoped simp, scoped grind =]
theorem symmDiff_adj (H₁ H₂ : SimpleGraph V) (u v : V) :
    (symmDiff H₁ H₂).Adj u v ↔
      (H₁.Adj u v ∧ ¬ H₂.Adj u v) ∨ (H₂.Adj u v ∧ ¬ H₁.Adj u v) := by
  rw [symmDiff_def, sup_adj, sdiff_adj, sdiff_adj]

/-- Edge-set characterization for `symmDiff H₁ H₂`. -/
@[scoped simp]
theorem symmDiff_edgeSet (H₁ H₂ : SimpleGraph V) :
    (symmDiff H₁ H₂).edgeSet = symmDiff H₁.edgeSet H₂.edgeSet := by
  rw [symmDiff_def, edgeSet_sup, edgeSet_sdiff, edgeSet_sdiff, Set.symmDiff_def]

/-- Neighbor-set characterization for `symmDiff H₁ H₂`. -/
@[scoped simp]
theorem symmDiff_neighborSet (H₁ H₂ : SimpleGraph V) (v : V) :
    (symmDiff H₁ H₂).neighborSet v = symmDiff (H₁.neighborSet v) (H₂.neighborSet v) := by
  rw [symmDiff_def, neighborSet_sup, neighborSet_sdiff, neighborSet_sdiff, Set.symmDiff_def]

/-- Scoped decidable adjacency instance for `symmDiff H₁ H₂`. -/
scoped instance SymmDiff.adjDecidable (H₁ H₂ : SimpleGraph V) [DecidableRel H₁.Adj]
    [DecidableRel H₂.Adj] : DecidableRel (symmDiff H₁ H₂).Adj :=
  fun u v ↦ decidable_of_iff' _ (symmDiff_adj H₁ H₂ u v)

/-- The symmetric difference of two spanning subgraphs of `G` is a spanning subgraph of `G`. -/
theorem symmDiff_le_of_le {G H₁ H₂ : SimpleGraph V} (h₁ : H₁ ≤ G) (h₂ : H₂ ≤ G) :
    symmDiff H₁ H₂ ≤ G := by
  rw [symmDiff_def]
  exact sup_le (sdiff_le.trans h₁) (sdiff_le.trans h₂)

/-- Two spanning subgraphs `H₁` and `H₂` have the same degree at `v` if and only if `v` has
equally many neighbors in `H₁ \ H₂` and in `H₂ \ H₁`. -/
theorem ncard_neighborSet_eq_iff_ncard_sdiff_eq [Finite V] (H₁ H₂ : SimpleGraph V) (v : V) :
    (H₁.neighborSet v).ncard = (H₂.neighborSet v).ncard ↔
      (H₁.neighborSet v \ H₂.neighborSet v).ncard =
        (H₂.neighborSet v \ H₁.neighborSet v).ncard :=
  Set.ncard_eq_ncard_iff_ncard_sdiff_eq_ncard_sdiff (Set.toFinite _) (Set.toFinite _)

/-- Binary coloring on `(symmDiff H₁ H₂).edgeSet` assigning `0` to edges in `H₁ \ H₂` and `1` to
edges in `H₂ \ H₁`. -/
noncomputable def symmDiffColoring (H₁ H₂ : SimpleGraph V) :
    (symmDiff H₁ H₂).edgeSet → ZMod 2 :=
  fun e ↦ @ite (ZMod 2) (e.1 ∈ H₁.edgeSet) (Classical.propDecidable _) 0 1

/-- Definitional expansion of `SimpleGraph.symmDiffColoring`. -/
theorem symmDiffColoring_def (H₁ H₂ : SimpleGraph V) :
    symmDiffColoring H₁ H₂ =
      fun e ↦ @ite (ZMod 2) (e.1 ∈ H₁.edgeSet) (Classical.propDecidable _) 0 1 := rfl

/-- An edge `e` of `symmDiff H₁ H₂` has color `0` under `symmDiffColoring H₁ H₂` if and only if
`e.1 ∈ H₁.edgeSet`. -/
@[simp]
theorem symmDiffColoring_eq_zero {H₁ H₂ : SimpleGraph V} (e : (symmDiff H₁ H₂).edgeSet) :
    symmDiffColoring H₁ H₂ e = 0 ↔ e.1 ∈ H₁.edgeSet := by
  dsimp [symmDiffColoring]
  split_ifs with h
  · exact iff_of_true rfl h
  · exact iff_of_false (by decide) h

/-- An edge `e` of `symmDiff H₁ H₂` has color `1` under `symmDiffColoring H₁ H₂` if and only if
`e.1 ∈ H₂.edgeSet`. -/
@[simp]
theorem symmDiffColoring_eq_one {H₁ H₂ : SimpleGraph V} (e : (symmDiff H₁ H₂).edgeSet) :
    symmDiffColoring H₁ H₂ e = 1 ↔ e.1 ∈ H₂.edgeSet := by
  have he : e.1 ∈ symmDiff H₁.edgeSet H₂.edgeSet := symmDiff_edgeSet H₁ H₂ ▸ e.2
  dsimp [symmDiffColoring]
  split_ifs with h
  · refine iff_of_false (by decide) fun h2 ↦ ?_
    rcases he with ⟨_, hn2⟩ | ⟨_, hn1⟩
    exacts [hn2 h2, hn1 h]
  · refine iff_of_true rfl ?_
    rcases he with ⟨h1, _⟩ | ⟨h2, _⟩
    exacts [(h h1).elim, h2]

end SymmDiffHelpers

/-! ### 2. Alternating Closed Trails and Kotzig's Alternating Eulerian Circuit Theorem -/

section KotzigAlternating

variable {V : Type*}

/-- A closed walk `p : G.Walk v₀ v₀` is an *alternating closed trail* with respect to a binary
edge coloring `c : G.edgeSet → ZMod 2` if `p` is a trail of even length whose consecutive edges,
including the wrap-around from the final edge to the initial edge, receive distinct colors. -/
def IsAlternatingClosedTrail {G : SimpleGraph V} (c : G.edgeSet → ZMod 2)
    {v₀ : V} (p : G.Walk v₀ v₀) : Prop :=
  p.IsTrail ∧ Even p.length ∧
    (∀ (i : ℕ) (hi : i + 1 < p.length),
      c ⟨p.edges[i]'(by rw [Walk.length_edges]; omega),
          p.edges_subset_edgeSet (List.getElem_mem _)⟩ ≠
        c ⟨p.edges[i + 1]'(by rw [Walk.length_edges]; omega),
          p.edges_subset_edgeSet (List.getElem_mem _)⟩) ∧
    (∀ hpos : 0 < p.length,
      c ⟨p.edges[p.length - 1]'(by rw [Walk.length_edges]; omega),
          p.edges_subset_edgeSet (List.getElem_mem _)⟩ ≠
        c ⟨p.edges[0]'(by rw [Walk.length_edges]; omega),
          p.edges_subset_edgeSet (List.getElem_mem _)⟩)

/-- Definitional expansion of `SimpleGraph.IsAlternatingClosedTrail`. -/
theorem isAlternatingClosedTrail_def {G : SimpleGraph V} (c : G.edgeSet → ZMod 2)
    {v₀ : V} (p : G.Walk v₀ v₀) :
    IsAlternatingClosedTrail c p =
      (p.IsTrail ∧ Even p.length ∧
        (∀ (i : ℕ) (hi : i + 1 < p.length),
          c ⟨p.edges[i]'(by rw [Walk.length_edges]; omega),
              p.edges_subset_edgeSet (List.getElem_mem _)⟩ ≠
            c ⟨p.edges[i + 1]'(by rw [Walk.length_edges]; omega),
              p.edges_subset_edgeSet (List.getElem_mem _)⟩) ∧
        (∀ hpos : 0 < p.length,
          c ⟨p.edges[p.length - 1]'(by rw [Walk.length_edges]; omega),
              p.edges_subset_edgeSet (List.getElem_mem _)⟩ ≠
            c ⟨p.edges[0]'(by rw [Walk.length_edges]; omega),
              p.edges_subset_edgeSet (List.getElem_mem _)⟩)) := rfl

/-- Logical characterization of `SimpleGraph.IsAlternatingClosedTrail`. -/
@[simp, grind =]
theorem isAlternatingClosedTrail_iff {G : SimpleGraph V} (c : G.edgeSet → ZMod 2)
    {v₀ : V} (p : G.Walk v₀ v₀) :
    IsAlternatingClosedTrail c p ↔
      p.IsTrail ∧ Even p.length ∧
        (∀ (i : ℕ) (hi : i + 1 < p.length),
          c ⟨p.edges[i]'(by rw [Walk.length_edges]; omega),
              p.edges_subset_edgeSet (List.getElem_mem _)⟩ ≠
            c ⟨p.edges[i + 1]'(by rw [Walk.length_edges]; omega),
              p.edges_subset_edgeSet (List.getElem_mem _)⟩) ∧
        (∀ hpos : 0 < p.length,
          c ⟨p.edges[p.length - 1]'(by rw [Walk.length_edges]; omega),
              p.edges_subset_edgeSet (List.getElem_mem _)⟩ ≠
            c ⟨p.edges[0]'(by rw [Walk.length_edges]; omega),
              p.edges_subset_edgeSet (List.getElem_mem _)⟩) := Iff.rfl

private lemma isAlternatingClosedTrail_nil {G : SimpleGraph V} (c : G.edgeSet → ZMod 2) (v₀ : V) :
    IsAlternatingClosedTrail c (Walk.nil : G.Walk v₀ v₀) :=
  ⟨Walk.IsTrail.nil, Even.zero, fun _ hi ↦ absurd hi (by simp), fun hpos ↦ absurd hpos (by simp)⟩

private lemma isAlternatingClosedTrail_getElem_eq {G : SimpleGraph V} {c : G.edgeSet → ZMod 2}
    {v₀ : V} {p : G.Walk v₀ v₀} (hp : IsAlternatingClosedTrail c p) (hpos : 0 < p.length)
    (i : ℕ) (hi : i < p.length) :
    c ⟨p.edges[i]'(by rw [Walk.length_edges]; exact hi),
        p.edges_subset_edgeSet (List.getElem_mem _)⟩ =
      c ⟨p.edges[0]'(by rw [Walk.length_edges]; exact hpos),
          p.edges_subset_edgeSet (List.getElem_mem _)⟩ + (i : ZMod 2) := by
  induction i with
  | zero => simp
  | succ k ih =>
    have hstep := hp.2.2.1 k hi
    rw [ih (by omega)] at hstep
    rw [zmod_two_eq_add_one_of_ne hstep]
    push_cast
    ring

private lemma isAlternatingClosedTrail_last_eq {G : SimpleGraph V} {c : G.edgeSet → ZMod 2}
    {v₀ : V} {p : G.Walk v₀ v₀} (hp : IsAlternatingClosedTrail c p) (hpos : 0 < p.length) :
    c ⟨p.edges[p.length - 1]'(by rw [Walk.length_edges]; omega),
        p.edges_subset_edgeSet (List.getElem_mem _)⟩ =
      c ⟨p.edges[0]'(by rw [Walk.length_edges]; exact hpos),
          p.edges_subset_edgeSet (List.getElem_mem _)⟩ + 1 :=
  zmod_two_eq_add_one_of_ne (hp.2.2.2 hpos).symm

private lemma isAlternatingClosedTrail_cyclic {G : SimpleGraph V} {c : G.edgeSet → ZMod 2}
    {v₀ : V} {p : G.Walk v₀ v₀} (hp : IsAlternatingClosedTrail c p)
    (i : ℕ) (hi : i < p.length) :
    c ⟨p.edges[i]'(by rw [Walk.length_edges]; exact hi),
        p.edges_subset_edgeSet (List.getElem_mem _)⟩ ≠
      c ⟨p.edges[(i + 1) % p.length]'(by rw [Walk.length_edges]; exact Nat.mod_lt _ (by omega)),
        p.edges_subset_edgeSet (List.getElem_mem _)⟩ := by
  by_cases hlt : i + 1 < p.length
  · have hmod : (i + 1) % p.length = i + 1 := Nat.mod_eq_of_lt hlt
    have hs : (⟨p.edges[(i + 1) % p.length]'(by
          rw [Walk.length_edges]; exact Nat.mod_lt _ (by omega)),
        p.edges_subset_edgeSet (List.getElem_mem _)⟩ : G.edgeSet) =
        ⟨p.edges[i + 1]'(by rw [Walk.length_edges]; exact hlt),
          p.edges_subset_edgeSet (List.getElem_mem _)⟩ :=
      Subtype.ext (by simp only [hmod])
    rw [hs]
    exact hp.2.2.1 i hlt
  · have heq : i = p.length - 1 := by omega
    subst heq
    have hmod : (p.length - 1 + 1) % p.length = 0 := by
      rw [show p.length - 1 + 1 = p.length by omega, Nat.mod_self]
    have hs : (⟨p.edges[(p.length - 1 + 1) % p.length]'(by
          rw [Walk.length_edges]; exact Nat.mod_lt _ (by omega)),
        p.edges_subset_edgeSet (List.getElem_mem _)⟩ : G.edgeSet) =
        ⟨p.edges[0]'(by rw [Walk.length_edges]; omega),
          p.edges_subset_edgeSet (List.getElem_mem _)⟩ :=
      Subtype.ext (by simp only [hmod])
    rw [hs]
    exact hp.2.2.2 (by omega)

private lemma isAlternatingClosedTrail_reverse {G : SimpleGraph V} {c : G.edgeSet → ZMod 2}
    {v₀ : V} {p : G.Walk v₀ v₀} (hp : IsAlternatingClosedTrail c p) :
    IsAlternatingClosedTrail c p.reverse := by
  have htrail_rev : p.reverse.IsTrail :=
    ⟨by rw [Walk.edges_reverse, List.nodup_reverse]; exact hp.1.edges_nodup⟩
  refine ⟨htrail_rev, by simpa using hp.2.1, fun i hi ↦ ?_, fun hpos ↦ ?_⟩
  · have hlen : p.reverse.length = p.length := Walk.length_reverse p
    have hi' : i + 1 < p.length := hlen ▸ hi
    have hi1 : i < p.reverse.length := Nat.lt_of_succ_lt hi
    have h1 : p.reverse.edges[i]'(by rw [Walk.length_edges]; exact hi1) =
        p.edges[p.length - 1 - i]'(by rw [Walk.length_edges]; omega) := by
      simp [Walk.edges_reverse, List.getElem_reverse]
    have h2 : p.reverse.edges[i + 1]'(by rw [Walk.length_edges]; exact hi) =
        p.edges[p.length - 2 - i]'(by rw [Walk.length_edges]; omega) := by
      simp [Walk.edges_reverse, List.getElem_reverse, Nat.sub_sub, add_comm]
      congr 2; omega
    have hstep := hp.2.2.1 (p.length - 2 - i) (by omega)
    intro heq
    apply hstep
    have hsub1 : (⟨p.edges[p.length - 2 - i]'(by rw [Walk.length_edges]; omega),
        p.edges_subset_edgeSet (List.getElem_mem _)⟩ : G.edgeSet) =
        ⟨p.reverse.edges[i + 1]'(by rw [Walk.length_edges]; exact hi),
          p.reverse.edges_subset_edgeSet (List.getElem_mem _)⟩ :=
      Subtype.ext h2.symm
    have hsub2 : (⟨p.edges[p.length - 1 - i]'(by rw [Walk.length_edges]; omega),
        p.edges_subset_edgeSet (List.getElem_mem _)⟩ : G.edgeSet) =
        ⟨p.reverse.edges[i]'(by rw [Walk.length_edges]; exact hi1),
          p.reverse.edges_subset_edgeSet (List.getElem_mem _)⟩ :=
      Subtype.ext h1.symm
    have hsub3 : (⟨p.edges[p.length - 2 - i + 1]'(by rw [Walk.length_edges]; omega),
        p.edges_subset_edgeSet (List.getElem_mem _)⟩ : G.edgeSet) =
        ⟨p.edges[p.length - 1 - i]'(by rw [Walk.length_edges]; omega),
          p.edges_subset_edgeSet (List.getElem_mem _)⟩ := by
      congr 2; omega
    rw [hsub1, hsub3, hsub2, heq]
  · have hlen : p.reverse.length = p.length := Walk.length_reverse p
    have hpos' : 0 < p.length := hlen ▸ hpos
    have h1 : p.reverse.edges[p.reverse.length - 1]'(by rw [Walk.length_edges]; omega) =
        p.edges[0]'(by rw [Walk.length_edges]; exact hpos') := by
      simp [Walk.edges_reverse, List.getElem_reverse]
    have h2 : p.reverse.edges[0]'(by rw [Walk.length_edges]; exact hpos) =
        p.edges[p.length - 1]'(by rw [Walk.length_edges]; omega) := by
      simp [Walk.edges_reverse, List.getElem_reverse]
    intro heq
    apply hp.2.2.2 hpos'
    have hsub1 : (⟨p.edges[p.length - 1]'(by rw [Walk.length_edges]; omega),
        p.edges_subset_edgeSet (List.getElem_mem _)⟩ : G.edgeSet) =
        ⟨p.reverse.edges[0]'(by rw [Walk.length_edges]; exact hpos),
          p.reverse.edges_subset_edgeSet (List.getElem_mem _)⟩ :=
      Subtype.ext h2.symm
    have hsub2 : (⟨p.edges[0]'(by rw [Walk.length_edges]; exact hpos'),
        p.edges_subset_edgeSet (List.getElem_mem _)⟩ : G.edgeSet) =
        ⟨p.reverse.edges[p.reverse.length - 1]'(by rw [Walk.length_edges]; omega),
          p.reverse.edges_subset_edgeSet (List.getElem_mem _)⟩ :=
      Subtype.ext h1.symm
    rw [hsub1, hsub2, heq]

private lemma isAlternatingClosedTrail_rotate {G : SimpleGraph V} [DecidableEq V]
    {c : G.edgeSet → ZMod 2} {v₀ u : V} {p : G.Walk v₀ v₀}
    (hp : IsAlternatingClosedTrail c p) (hu : u ∈ p.support) :
    IsAlternatingClosedTrail c (p.rotate u hu) := by
  let q := p.rotate u hu
  have hlen_q : q.length = p.length := Walk.length_rotate p u hu
  refine ⟨hp.1.rotate hu, hlen_q ▸ hp.2.1, ?_⟩
  let m := (p.takeUntil u hu).length
  let k := (p.dropUntil u hu).length
  have hspec : (p.takeUntil u hu).append (p.dropUntil u hu) = p := p.take_spec hu
  have hlen_sum : m + k = p.length := by
    rw [← Walk.length_append, hspec]
  have hq_edges : q.edges = (p.dropUntil u hu).edges ++ (p.takeUntil u hu).edges :=
    Walk.edges_append _ _
  have hp_edges : p.edges = (p.takeUntil u hu).edges ++ (p.dropUntil u hu).edges := by
    rw [← Walk.edges_append, hspec]
  have hedge_eq : ∀ (i : ℕ) (hi : i < p.length),
      q.edges[i]'(by rw [Walk.length_edges, hlen_q]; exact hi) =
        p.edges[(m + i) % p.length]'(by rw [Walk.length_edges]; exact Nat.mod_lt _ (by omega)) := by
    intro i hi
    by_cases hik : i < k
    · have hmod : (m + i) % p.length = m + i := Nat.mod_eq_of_lt (by omega)
      have hL : q.edges[i]'(by rw [Walk.length_edges, hlen_q]; exact hi) =
          (p.dropUntil u hu).edges[i]'(by rw [Walk.length_edges]; exact hik) := by
        simp only [hq_edges]
        exact List.getElem_append_left (by rw [Walk.length_edges]; exact hik)
      have hR : p.edges[(m + i) % p.length]'(by
            rw [Walk.length_edges]; exact Nat.mod_lt _ (by omega)) =
          (p.dropUntil u hu).edges[i]'(by rw [Walk.length_edges]; exact hik) := by
        have h1 : p.edges[(m + i) % p.length]'(by
              rw [Walk.length_edges]; exact Nat.mod_lt _ (by omega)) =
            p.edges[m + i]'(by rw [Walk.length_edges]; omega) := by
          congr 2
        rw [h1]
        simp only [hp_edges]
        rw [List.getElem_append_right (by rw [Walk.length_edges]; omega)]
        congr 2
        simp [m, Walk.length_edges]
      exact hL.trans hR.symm
    · have hmod : (m + i) % p.length = i - k := by
        have heq : m + i = p.length + (i - k) := by omega
        rw [heq, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      have hL : q.edges[i]'(by rw [Walk.length_edges, hlen_q]; exact hi) =
          (p.takeUntil u hu).edges[i - k]'(by rw [Walk.length_edges]; omega) := by
        simp only [hq_edges]
        rw [List.getElem_append_right (by rw [Walk.length_edges]; omega)]
        simp only [k, Walk.length_edges]
      have hR : p.edges[(m + i) % p.length]'(by
            rw [Walk.length_edges]; exact Nat.mod_lt _ (by omega)) =
          (p.takeUntil u hu).edges[i - k]'(by rw [Walk.length_edges]; omega) := by
        have h1 : p.edges[(m + i) % p.length]'(by
              rw [Walk.length_edges]; exact Nat.mod_lt _ (by omega)) =
            p.edges[i - k]'(by rw [Walk.length_edges]; omega) := by
          congr 2
        rw [h1]
        simp only [hp_edges]
        exact List.getElem_append_left (by rw [Walk.length_edges]; omega)
      exact hL.trans hR.symm
  have hcyc : ∀ (i : ℕ) (hi : i < p.length),
      c ⟨q.edges[i]'(by rw [Walk.length_edges, hlen_q]; exact hi),
          q.edges_subset_edgeSet (List.getElem_mem _)⟩ ≠
        c ⟨q.edges[(i + 1) % p.length]'(by
            rw [Walk.length_edges, hlen_q]; exact Nat.mod_lt _ (by omega)),
          q.edges_subset_edgeSet (List.getElem_mem _)⟩ := by
    intro i hi
    have h1 := hedge_eq i hi
    have h2 := hedge_eq ((i + 1) % p.length) (Nat.mod_lt _ (by omega))
    have hmod_eq : (m + (i + 1) % p.length) % p.length = ((m + i) % p.length + 1) % p.length := by
      rw [Nat.add_mod_mod, Nat.mod_add_mod, add_assoc]
    have hstep := isAlternatingClosedTrail_cyclic hp ((m + i) % p.length) (Nat.mod_lt _ (by omega))
    intro heq
    apply hstep
    have hs1 : (⟨p.edges[(m + i) % p.length]'(by
          rw [Walk.length_edges]; exact Nat.mod_lt _ (by omega)),
        p.edges_subset_edgeSet (List.getElem_mem _)⟩ : G.edgeSet) =
        ⟨q.edges[i]'(by rw [Walk.length_edges, hlen_q]; exact hi),
          q.edges_subset_edgeSet (List.getElem_mem _)⟩ :=
      Subtype.ext h1.symm
    have hs2 : (⟨p.edges[((m + i) % p.length + 1) % p.length]'(by
          rw [Walk.length_edges]; exact Nat.mod_lt _ (by omega)),
        p.edges_subset_edgeSet (List.getElem_mem _)⟩ : G.edgeSet) =
        ⟨q.edges[(i + 1) % p.length]'(by
            rw [Walk.length_edges, hlen_q]; exact Nat.mod_lt _ (by omega)),
          q.edges_subset_edgeSet (List.getElem_mem _)⟩ :=
      Subtype.ext ((by simp only [hmod_eq] : p.edges[((m + i) % p.length + 1) % p.length]'(by
        rw [Walk.length_edges]; exact Nat.mod_lt _ (by omega)) =
        p.edges[(m + (i + 1) % p.length) % p.length]'(by
          rw [Walk.length_edges]; exact Nat.mod_lt _ (by omega))).trans h2.symm)
    rw [hs1, hs2, heq]
  refine ⟨fun i hi ↦ ?_, fun hpos ↦ ?_⟩
  · have hi'' : i + 1 < p.length := hlen_q ▸ hi
    have hi' : i < p.length := Nat.lt_of_succ_lt hi''
    have hmod : (i + 1) % p.length = i + 1 := Nat.mod_eq_of_lt hi''
    have hc := hcyc i hi'
    have hs : (⟨q.edges[(i + 1) % p.length]'(by
          rw [Walk.length_edges, hlen_q]; exact Nat.mod_lt _ (by omega)),
        q.edges_subset_edgeSet (List.getElem_mem _)⟩ : G.edgeSet) =
        ⟨q.edges[i + 1]'(by rw [Walk.length_edges]; exact hi),
          q.edges_subset_edgeSet (List.getElem_mem _)⟩ :=
      Subtype.ext (by simp only [hmod])
    rwa [hs] at hc
  · have hpos' : 0 < p.length := hlen_q ▸ hpos
    have hmod : (p.length - 1 + 1) % p.length = 0 := by
      rw [show p.length - 1 + 1 = p.length by omega, Nat.mod_self]
    have hc := hcyc (p.length - 1) (by omega)
    have hs1 : (⟨q.edges[p.length - 1]'(by rw [Walk.length_edges, hlen_q]; omega),
        q.edges_subset_edgeSet (List.getElem_mem _)⟩ : G.edgeSet) =
        ⟨q.edges[q.length - 1]'(by rw [Walk.length_edges]; omega),
          q.edges_subset_edgeSet (List.getElem_mem _)⟩ :=
      Subtype.ext (by simp only [hlen_q])
    have hs2 : (⟨q.edges[(p.length - 1 + 1) % p.length]'(by
          rw [Walk.length_edges, hlen_q]; exact Nat.mod_lt _ (by omega)),
        q.edges_subset_edgeSet (List.getElem_mem _)⟩ : G.edgeSet) =
        ⟨q.edges[0]'(by rw [Walk.length_edges]; exact hpos),
          q.edges_subset_edgeSet (List.getElem_mem _)⟩ :=
      Subtype.ext (by simp only [hmod])
    rwa [hs1, hs2] at hc

private lemma isAlternatingClosedTrail_map {H G : SimpleGraph V} {v₀ : V}
    (φ : H →g G) (hinj : Function.Injective φ) (c : G.edgeSet → ZMod 2)
    {p : H.Walk v₀ v₀} (hp : IsAlternatingClosedTrail (c ∘ φ.mapEdgeSet) p) :
    IsAlternatingClosedTrail c (p.map φ) := by
  refine ⟨hp.1.map hinj, by simpa using hp.2.1, fun i hi ↦ ?_, fun hpos ↦ ?_⟩
  · have hi' : i + 1 < p.length := by simpa using hi
    have h1 : (p.map φ).edges[i]'(by rw [Walk.length_edges]; omega) =
        Sym2.map φ (p.edges[i]'(by rw [Walk.length_edges]; omega)) := by
      simp [Walk.edges_map]
    have h2 : (p.map φ).edges[i + 1]'(by rw [Walk.length_edges]; exact hi) =
        Sym2.map φ (p.edges[i + 1]'(by rw [Walk.length_edges]; exact hi')) := by
      simp [Walk.edges_map]
    have hs1 : (⟨(p.map φ).edges[i]'(by rw [Walk.length_edges]; omega),
        (p.map φ).edges_subset_edgeSet (List.getElem_mem _)⟩ : G.edgeSet) =
        φ.mapEdgeSet ⟨p.edges[i]'(by rw [Walk.length_edges]; omega),
          p.edges_subset_edgeSet (List.getElem_mem _)⟩ :=
      Subtype.ext h1
    have hs2 : (⟨(p.map φ).edges[i + 1]'(by rw [Walk.length_edges]; exact hi),
        (p.map φ).edges_subset_edgeSet (List.getElem_mem _)⟩ : G.edgeSet) =
        φ.mapEdgeSet ⟨p.edges[i + 1]'(by rw [Walk.length_edges]; exact hi'),
          p.edges_subset_edgeSet (List.getElem_mem _)⟩ :=
      Subtype.ext h2
    rw [hs1, hs2]
    exact hp.2.2.1 i hi'
  · have hpos' : 0 < p.length := by simpa using hpos
    have h1 : (p.map φ).edges[(p.map φ).length - 1]'(by rw [Walk.length_edges]; omega) =
        Sym2.map φ (p.edges[p.length - 1]'(by rw [Walk.length_edges]; omega)) := by
      simp [Walk.edges_map]
    have h2 : (p.map φ).edges[0]'(by rw [Walk.length_edges]; exact hpos) =
        Sym2.map φ (p.edges[0]'(by rw [Walk.length_edges]; exact hpos')) := by
      simp [Walk.edges_map]
    have hs1 : (⟨(p.map φ).edges[(p.map φ).length - 1]'(by rw [Walk.length_edges]; omega),
        (p.map φ).edges_subset_edgeSet (List.getElem_mem _)⟩ : G.edgeSet) =
        φ.mapEdgeSet ⟨p.edges[p.length - 1]'(by rw [Walk.length_edges]; omega),
          p.edges_subset_edgeSet (List.getElem_mem _)⟩ :=
      Subtype.ext h1
    have hs2 : (⟨(p.map φ).edges[0]'(by rw [Walk.length_edges]; exact hpos),
        (p.map φ).edges_subset_edgeSet (List.getElem_mem _)⟩ : G.edgeSet) =
        φ.mapEdgeSet ⟨p.edges[0]'(by rw [Walk.length_edges]; exact hpos'),
          p.edges_subset_edgeSet (List.getElem_mem _)⟩ :=
      Subtype.ext h2
    rw [hs1, hs2]
    exact hp.2.2.2 hpos'

private lemma isAlternatingClosedTrail_append_of_first_eq {G : SimpleGraph V}
    {c : G.edgeSet → ZMod 2} {w : V} {p₁ p₂ : G.Walk w w}
    (hp₁ : IsAlternatingClosedTrail c p₁) (hp₂ : IsAlternatingClosedTrail c p₂)
    (hpos₁ : 0 < p₁.length) (hpos₂ : 0 < p₂.length)
    (hdisj : p₁.edges.Disjoint p₂.edges)
    (hfirst : c ⟨p₁.edges[0]'(by rw [Walk.length_edges]; exact hpos₁),
        p₁.edges_subset_edgeSet (List.getElem_mem _)⟩ =
      c ⟨p₂.edges[0]'(by rw [Walk.length_edges]; exact hpos₂),
        p₂.edges_subset_edgeSet (List.getElem_mem _)⟩) :
    IsAlternatingClosedTrail c (p₁.append p₂) := by
  let q := p₁.append p₂
  have hlen : q.length = p₁.length + p₂.length := Walk.length_append p₁ p₂
  have hq_edges : q.edges = p₁.edges ++ p₂.edges := Walk.edges_append p₁ p₂
  refine ⟨(Walk.isTrail_append p₁ p₂).mpr ⟨hp₁.1, hp₂.1, hdisj⟩, hlen ▸ hp₁.2.1.add hp₂.2.1,
    fun i hi ↦ ?_, fun hpos ↦ ?_⟩
  · by_cases hi1 : i + 1 < p₁.length
    · have h1 : q.edges[i]'(by rw [Walk.length_edges]; omega) =
          p₁.edges[i]'(by rw [Walk.length_edges]; omega) := by
        simp only [hq_edges]
        exact List.getElem_append_left (by rw [Walk.length_edges]; omega)
      have h2 : q.edges[i + 1]'(by rw [Walk.length_edges]; exact hi) =
          p₁.edges[i + 1]'(by rw [Walk.length_edges]; exact hi1) := by
        simp only [hq_edges]
        exact List.getElem_append_left (by rw [Walk.length_edges]; exact hi1)
      have hs1 : (⟨q.edges[i]'(by rw [Walk.length_edges]; omega),
          q.edges_subset_edgeSet (List.getElem_mem _)⟩ : G.edgeSet) =
          ⟨p₁.edges[i]'(by rw [Walk.length_edges]; omega),
            p₁.edges_subset_edgeSet (List.getElem_mem _)⟩ := Subtype.ext h1
      have hs2 : (⟨q.edges[i + 1]'(by rw [Walk.length_edges]; exact hi),
          q.edges_subset_edgeSet (List.getElem_mem _)⟩ : G.edgeSet) =
          ⟨p₁.edges[i + 1]'(by rw [Walk.length_edges]; exact hi1),
            p₁.edges_subset_edgeSet (List.getElem_mem _)⟩ := Subtype.ext h2
      rw [hs1, hs2]
      exact hp₁.2.2.1 i hi1
    · by_cases hi_eq : i + 1 = p₁.length
      · have h1 : q.edges[i]'(by rw [Walk.length_edges]; omega) =
            p₁.edges[p₁.length - 1]'(by rw [Walk.length_edges]; omega) := by
          simp only [hq_edges]
          rw [List.getElem_append_left (by rw [Walk.length_edges]; omega)]
          congr 2; omega
        have h2 : q.edges[i + 1]'(by rw [Walk.length_edges]; exact hi) =
            p₂.edges[0]'(by rw [Walk.length_edges]; exact hpos₂) := by
          simp only [hq_edges]
          rw [List.getElem_append_right (by rw [Walk.length_edges]; omega)]
          congr 2; rw [Walk.length_edges]; omega
        have hs1 : (⟨q.edges[i]'(by rw [Walk.length_edges]; omega),
            q.edges_subset_edgeSet (List.getElem_mem _)⟩ : G.edgeSet) =
            ⟨p₁.edges[p₁.length - 1]'(by rw [Walk.length_edges]; omega),
              p₁.edges_subset_edgeSet (List.getElem_mem _)⟩ := Subtype.ext h1
        have hs2 : (⟨q.edges[i + 1]'(by rw [Walk.length_edges]; exact hi),
            q.edges_subset_edgeSet (List.getElem_mem _)⟩ : G.edgeSet) =
            ⟨p₂.edges[0]'(by rw [Walk.length_edges]; exact hpos₂),
              p₂.edges_subset_edgeSet (List.getElem_mem _)⟩ := Subtype.ext h2
        rw [hs1, hs2, ← hfirst]
        exact hp₁.2.2.2 hpos₁
      · have hp1_le : p₁.length ≤ i := by omega
        have hi' : i + 1 < p₁.length + p₂.length := hlen ▸ hi
        have hi2 : (i - p₁.length) + 1 < p₂.length := by omega
        have h1 : q.edges[i]'(by rw [Walk.length_edges]; omega) =
            p₂.edges[i - p₁.length]'(by rw [Walk.length_edges]; omega) := by
          simp only [hq_edges]
          rw [List.getElem_append_right (by rw [Walk.length_edges]; exact hp1_le)]
          congr 2; rw [Walk.length_edges]
        have h2 : q.edges[i + 1]'(by rw [Walk.length_edges]; exact hi) =
            p₂.edges[(i - p₁.length) + 1]'(by rw [Walk.length_edges]; exact hi2) := by
          simp only [hq_edges]
          rw [List.getElem_append_right (by rw [Walk.length_edges]; omega)]
          congr 2; rw [Walk.length_edges]; omega
        have hs1 : (⟨q.edges[i]'(by rw [Walk.length_edges]; omega),
            q.edges_subset_edgeSet (List.getElem_mem _)⟩ : G.edgeSet) =
            ⟨p₂.edges[i - p₁.length]'(by rw [Walk.length_edges]; omega),
              p₂.edges_subset_edgeSet (List.getElem_mem _)⟩ := Subtype.ext h1
        have hs2 : (⟨q.edges[i + 1]'(by rw [Walk.length_edges]; exact hi),
            q.edges_subset_edgeSet (List.getElem_mem _)⟩ : G.edgeSet) =
            ⟨p₂.edges[(i - p₁.length) + 1]'(by rw [Walk.length_edges]; exact hi2),
              p₂.edges_subset_edgeSet (List.getElem_mem _)⟩ := Subtype.ext h2
        rw [hs1, hs2]
        exact hp₂.2.2.1 (i - p₁.length) hi2
  · have hle_last : p₁.edges.length ≤ q.length - 1 := by
      rw [Walk.length_edges, hlen]; omega
    have hidx : q.length - 1 - p₁.edges.length = p₂.length - 1 := by
      rw [Walk.length_edges, hlen]; omega
    have h1 : q.edges[q.length - 1]'(by rw [Walk.length_edges]; omega) =
        p₂.edges[p₂.length - 1]'(by rw [Walk.length_edges]; omega) := by
      simp only [hq_edges, List.getElem_append_right hle_last, hidx]
    have h2 : q.edges[0]'(by rw [Walk.length_edges]; exact hpos) =
        p₁.edges[0]'(by rw [Walk.length_edges]; exact hpos₁) := by
      simp only [hq_edges]
      exact List.getElem_append_left (by rw [Walk.length_edges]; exact hpos₁)
    have hs1 : (⟨q.edges[q.length - 1]'(by rw [Walk.length_edges]; omega),
        q.edges_subset_edgeSet (List.getElem_mem _)⟩ : G.edgeSet) =
        ⟨p₂.edges[p₂.length - 1]'(by rw [Walk.length_edges]; omega),
          p₂.edges_subset_edgeSet (List.getElem_mem _)⟩ := Subtype.ext h1
    have hs2 : (⟨q.edges[0]'(by rw [Walk.length_edges]; exact hpos),
        q.edges_subset_edgeSet (List.getElem_mem _)⟩ : G.edgeSet) =
        ⟨p₁.edges[0]'(by rw [Walk.length_edges]; exact hpos₁),
          p₁.edges_subset_edgeSet (List.getElem_mem _)⟩ := Subtype.ext h2
    rw [hs1, hs2, hfirst]
    exact hp₂.2.2.2 hpos₂

private lemma isAlternatingClosedTrail_splice {G : SimpleGraph V} {c : G.edgeSet → ZMod 2}
    {w : V} {p₁ p₂ : G.Walk w w} (hp₁ : IsAlternatingClosedTrail c p₁)
    (hp₂ : IsAlternatingClosedTrail c p₂) (hpos₁ : 0 < p₁.length) (hpos₂ : 0 < p₂.length)
    (hdisj : p₁.edges.Disjoint p₂.edges) :
    ∃ p : G.Walk w w, IsAlternatingClosedTrail c p ∧ p.length = p₁.length + p₂.length := by
  by_cases hfirst :
      c ⟨p₁.edges[0]'(by rw [Walk.length_edges]; exact hpos₁),
          p₁.edges_subset_edgeSet (List.getElem_mem _)⟩ =
        c ⟨p₂.edges[0]'(by rw [Walk.length_edges]; exact hpos₂),
          p₂.edges_subset_edgeSet (List.getElem_mem _)⟩
  · exact ⟨p₁.append p₂,
      isAlternatingClosedTrail_append_of_first_eq hp₁ hp₂ hpos₁ hpos₂ hdisj hfirst,
      Walk.length_append p₁ p₂⟩
  · have hp₂_rev := isAlternatingClosedTrail_reverse hp₂
    have hpos₂_rev : 0 < p₂.reverse.length := by simpa using hpos₂
    have hdisj_rev : p₁.edges.Disjoint p₂.reverse.edges := by
      simpa [Walk.edges_reverse] using hdisj
    have hlast₂ := isAlternatingClosedTrail_last_eq hp₂ hpos₂
    have hfirst_rev :
        c ⟨p₁.edges[0]'(by rw [Walk.length_edges]; exact hpos₁),
            p₁.edges_subset_edgeSet (List.getElem_mem _)⟩ =
          c ⟨p₂.reverse.edges[0]'(by rw [Walk.length_edges]; exact hpos₂_rev),
            p₂.reverse.edges_subset_edgeSet (List.getElem_mem _)⟩ := by
      have hrev0 : p₂.reverse.edges[0]'(by rw [Walk.length_edges]; exact hpos₂_rev) =
          p₂.edges[p₂.length - 1]'(by rw [Walk.length_edges]; omega) := by
        simp [Walk.edges_reverse, List.getElem_reverse]
      have hs : (⟨p₂.reverse.edges[0]'(by rw [Walk.length_edges]; exact hpos₂_rev),
          p₂.reverse.edges_subset_edgeSet (List.getElem_mem _)⟩ : G.edgeSet) =
          ⟨p₂.edges[p₂.length - 1]'(by rw [Walk.length_edges]; omega),
            p₂.edges_subset_edgeSet (List.getElem_mem _)⟩ := Subtype.ext hrev0
      rw [hs, hlast₂, zmod_two_eq_add_one_of_ne hfirst, zmod_two_add_one_add_one]
    exact ⟨p₁.append p₂.reverse,
      isAlternatingClosedTrail_append_of_first_eq hp₁ hp₂_rev hpos₁ hpos₂_rev hdisj_rev hfirst_rev,
      by simp⟩

private def walkEdgeParityCount {G : SimpleGraph V} [DecidableEq V] {u₀ v : V}
    (t : G.Walk u₀ v) (w : V) (m : ZMod 2) : ℕ :=
  #(Finset.univ.filter fun j : Fin t.length ↦
    w ∈ t.edges[j.1]'(by rw [Walk.length_edges]; exact j.2) ∧ (j.1 : ZMod 2) = m)

private lemma walkEdgeParityCount_eq_add {G : SimpleGraph V} [DecidableEq V] {u₀ v : V}
    (t : G.Walk u₀ v) (w : V) (m : ZMod 2) :
    walkEdgeParityCount t w m =
      (∑ j : Fin t.length,
        if t.getVert j.1 = w ∧ (j.1 : ZMod 2) = m then (1 : ℕ) else 0) +
      (∑ j : Fin t.length,
        if t.getVert (j.1 + 1) = w ∧ (j.1 : ZMod 2) = m then (1 : ℕ) else 0) := by
  rw [walkEdgeParityCount, Finset.card_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hedge : t.edges[j.1]'(by rw [Walk.length_edges]; exact j.2) =
      s(t.getVert j.1, t.getVert (j.1 + 1)) :=
    t.getElem_edges (by rw [Walk.length_edges]; exact j.2)
  have hne : t.getVert j.1 ≠ t.getVert (j.1 + 1) :=
    G.ne_of_adj (t.adj_getVert_succ j.2)
  simp only [hedge, Sym2.mem_iff]
  by_cases h1 : t.getVert j.1 = w <;>
    by_cases h2 : t.getVert (j.1 + 1) = w <;>
    by_cases hm : (j.1 : ZMod 2) = m
  · exact absurd (h1.trans h2.symm) hne
  all_goals simp [h1, h2, hm, Ne.symm]

private lemma walk_arrival_departure_identity {G : SimpleGraph V} [DecidableEq V] {u₀ v : V}
    (t : G.Walk u₀ v) (w : V) (m : ZMod 2) :
    (∑ j : Fin t.length, if t.getVert (j.1 + 1) = w ∧ (j.1 : ZMod 2) = m then (1 : ℕ) else 0) +
      (if u₀ = w ∧ (0 : ZMod 2) = m + 1 then 1 else 0) =
    (∑ j : Fin t.length, if t.getVert j.1 = w ∧ (j.1 : ZMod 2) = m + 1 then (1 : ℕ) else 0) +
      (if v = w ∧ (t.length : ZMod 2) = m + 1 then 1 else 0) := by
  let f : Fin (t.length + 1) → ℕ := fun k ↦
    if t.getVert k.1 = w ∧ (k.1 : ZMod 2) = m + 1 then 1 else 0
  have hsucc : ∑ k : Fin (t.length + 1), f k =
      (if u₀ = w ∧ (0 : ZMod 2) = m + 1 then 1 else 0) +
        ∑ j : Fin t.length, if t.getVert (j.1 + 1) = w ∧ (j.1 : ZMod 2) = m then 1 else 0 := by
    rw [Fin.sum_univ_succ]
    congr 1
    · simp [f]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [f, Fin.val_succ, Nat.cast_add, Nat.cast_one]
      have hiff : (j.1 : ZMod 2) + 1 = m + 1 ↔ (j.1 : ZMod 2) = m := by
        rcases zmod_two_cases (j.1 : ZMod 2) with h | h <;>
          rcases zmod_two_cases m with rfl | rfl <;> rw [h] <;> decide
      simp [hiff]
  have hcast : ∑ k : Fin (t.length + 1), f k =
      (∑ j : Fin t.length, if t.getVert j.1 = w ∧ (j.1 : ZMod 2) = m + 1 then 1 else 0) +
        (if v = w ∧ (t.length : ZMod 2) = m + 1 then 1 else 0) := by
    rw [Fin.sum_univ_castSucc]
    congr 1
    simp [f]
  omega

private lemma walkEdgeParityCount_identity {G : SimpleGraph V} [DecidableEq V] {u₀ v : V}
    (t : G.Walk u₀ v) (w : V) (m : ZMod 2) :
    walkEdgeParityCount t w m +
      (if u₀ = w ∧ (0 : ZMod 2) = m + 1 then 1 else 0) +
      (if v = w ∧ (t.length : ZMod 2) = m then 1 else 0) =
    walkEdgeParityCount t w (m + 1) +
      (if u₀ = w ∧ (0 : ZMod 2) = m then 1 else 0) +
      (if v = w ∧ (t.length : ZMod 2) = m + 1 then 1 else 0) := by
  rw [walkEdgeParityCount_eq_add t w m, walkEdgeParityCount_eq_add t w (m + 1)]
  have h1 := walk_arrival_departure_identity t w m
  have h2 := walk_arrival_departure_identity t w (m + 1)
  rw [zmod_two_add_one_add_one] at h2
  omega

private lemma walkEdgeParityCount_endpoint_lt {G : SimpleGraph V} [DecidableEq V] {u₀ v : V}
    (t : G.Walk u₀ v) (hnot : ¬ (u₀ = v ∧ Even t.length)) :
    walkEdgeParityCount t v (t.length : ZMod 2) <
      walkEdgeParityCount t v ((t.length : ZMod 2) + 1) := by
  have hid := walkEdgeParityCount_identity t v (t.length : ZMod 2)
  have h1 : (if v = v ∧ (t.length : ZMod 2) = (t.length : ZMod 2) then 1 else 0) = 1 :=
    ite_eq_left_iff.mpr fun h ↦ (h ⟨rfl, rfl⟩).elim
  have h2 : (if v = v ∧ (t.length : ZMod 2) = (t.length : ZMod 2) + 1 then 1 else 0) = 0 :=
    ite_eq_right_iff.mpr fun ⟨_, heq⟩ ↦ (zmod_two_add_one_ne (t.length : ZMod 2) heq.symm).elim
  have h3 : (if u₀ = v ∧ (0 : ZMod 2) = (t.length : ZMod 2) then 1 else 0) = 0 :=
    ite_eq_right_iff.mpr fun ⟨huv, hev⟩ ↦
      (hnot ⟨huv, ZMod.natCast_eq_zero_iff_even.mp hev.symm⟩).elim
  rw [h1, h2, h3, add_zero] at hid
  omega

private lemma walkEdgeParityCount_closed_even_eq {G : SimpleGraph V} [DecidableEq V] {v₀ : V}
    (t : G.Walk v₀ v₀) (heven : Even t.length) (w : V) :
    walkEdgeParityCount t w 0 = walkEdgeParityCount t w 1 := by
  have hid := walkEdgeParityCount_identity t w 0
  have hlen0 : (t.length : ZMod 2) = 0 := ZMod.natCast_eq_zero_iff_even.mpr heven
  have h01 : (0 : ZMod 2) + 1 = 1 := by decide
  rw [hlen0, h01] at hid
  omega

private lemma isAlternatingClosedTrail_card_edgesFinset_filter_eq {G : SimpleGraph V}
    [DecidableEq V] [DecidableRel G.Adj] (c : G.edgeSet → ZMod 2) {v₀ : V}
    {p : G.Walk v₀ v₀} (hp : IsAlternatingClosedTrail c p) (w : V) :
    #(hp.1.edgesFinset.filter fun e ↦ w ∈ e ∧ ∃ h : e ∈ G.edgeSet, c ⟨e, h⟩ = 0) =
      #(hp.1.edgesFinset.filter fun e ↦ w ∈ e ∧ ∃ h : e ∈ G.edgeSet, c ⟨e, h⟩ = 1) := by
  by_cases hpos : 0 < p.length
  · let c₀ := c ⟨p.edges[0]'(by rw [Walk.length_edges]; exact hpos),
        p.edges_subset_edgeSet (List.getElem_mem _)⟩
    have hbij : ∀ m : ZMod 2,
        walkEdgeParityCount p w m =
          #(hp.1.edgesFinset.filter fun e ↦
            w ∈ e ∧ ∃ h : e ∈ G.edgeSet, c ⟨e, h⟩ = c₀ + m) := by
      intro m
      rw [walkEdgeParityCount]
      refine Finset.card_bij
        (fun j _ ↦ p.edges[j.1]'(by rw [Walk.length_edges]; exact j.2))
        (fun j hj ↦ ?_)
        (fun _ _ _ _ hij ↦ Fin.ext ((List.Nodup.getElem_inj_iff hp.1.edges_nodup).mp hij))
        fun e he ↦ ?_
      · rw [Finset.mem_filter] at hj ⊢
        have hmem : p.edges[j.1]'(by rw [Walk.length_edges]; exact j.2) ∈ G.edgeSet :=
          p.edges_subset_edgeSet (List.getElem_mem _)
        refine ⟨List.getElem_mem _, hj.2.1, hmem, ?_⟩
        rw [isAlternatingClosedTrail_getElem_eq hp hpos j.1 j.2, hj.2.2]
      · rw [Finset.mem_filter] at he
        have he_edges : e ∈ p.edges := by simpa [Walk.IsTrail.edgesFinset] using he.1
        obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp he_edges
        have hidx' : idx < p.length := by simpa [Walk.length_edges] using hidx
        refine ⟨⟨idx, hidx'⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he.2.1, ?_⟩, rfl⟩
        obtain ⟨hmem, hc⟩ := he.2.2
        have hc' := isAlternatingClosedTrail_getElem_eq hp hpos idx hidx'
        have hsub : (⟨p.edges[idx], p.edges_subset_edgeSet (List.getElem_mem _)⟩ : G.edgeSet) =
            ⟨p.edges[idx], hmem⟩ := rfl
        rw [hsub, hc] at hc'
        exact add_left_cancel hc'.symm
    have heq := walkEdgeParityCount_closed_even_eq p hp.2.1 w
    rw [hbij 0, hbij 1] at heq
    rcases zmod_two_cases c₀ with hc₀ | hc₀
    · simpa [hc₀] using heq
    · have h10 : (1 : ZMod 2) + 0 = 1 := by decide
      have h11 : (1 : ZMod 2) + 1 = 0 := by decide
      rw [hc₀, h10, h11] at heq
      exact heq.symm
  · have hnil : p.edges = [] := by
      rw [← List.length_eq_zero_iff, Walk.length_edges]
      omega
    have hempty : hp.1.edgesFinset = ∅ := by
      ext e
      simp [Walk.IsTrail.edgesFinset, hnil]
    simp [hempty]

private lemma deleteEdges_isAlternatingClosedTrail_balanced {K : SimpleGraph V}
    [Fintype V] [DecidableEq V] [DecidableRel K.Adj] (c : K.edgeSet → ZMod 2)
    (hbal : ∀ v : V,
      #{e ∈ K.incidenceFinset v | ∃ h : e ∈ K.edgeSet, c ⟨e, h⟩ = 0} =
      #{e ∈ K.incidenceFinset v | ∃ h : e ∈ K.edgeSet, c ⟨e, h⟩ = 1})
    {v₀ : V} {t : K.Walk v₀ v₀} (ht : IsAlternatingClosedTrail c t)
    (w : V) :
    #{e ∈ (K.deleteEdges ht.1.edgesFinset).incidenceFinset w |
      ∃ h : e ∈ (K.deleteEdges ht.1.edgesFinset).edgeSet,
        c ⟨e, edgeSet_mono (K.deleteEdges_le _) h⟩ = 0} =
    #{e ∈ (K.deleteEdges ht.1.edgesFinset).incidenceFinset w |
      ∃ h : e ∈ (K.deleteEdges ht.1.edgesFinset).edgeSet,
        c ⟨e, edgeSet_mono (K.deleteEdges_le _) h⟩ = 1} := by
  have hpart : ∀ k : ZMod 2,
      #{e ∈ (K.deleteEdges ht.1.edgesFinset).incidenceFinset w |
        ∃ h : e ∈ (K.deleteEdges ht.1.edgesFinset).edgeSet,
          c ⟨e, edgeSet_mono (K.deleteEdges_le _) h⟩ = k} +
      #(ht.1.edgesFinset.filter fun e ↦ w ∈ e ∧ ∃ h : e ∈ K.edgeSet, c ⟨e, h⟩ = k) =
      #{e ∈ K.incidenceFinset w | ∃ h : e ∈ K.edgeSet, c ⟨e, h⟩ = k} := by
    intro k
    have hdisj : Disjoint
        ((K.deleteEdges ht.1.edgesFinset).incidenceFinset w |>.filter fun e ↦
          ∃ h : e ∈ (K.deleteEdges ht.1.edgesFinset).edgeSet,
            c ⟨e, edgeSet_mono (K.deleteEdges_le _) h⟩ = k)
        (ht.1.edgesFinset.filter fun e ↦ w ∈ e ∧ ∃ h : e ∈ K.edgeSet, c ⟨e, h⟩ = k) := by
      rw [Finset.disjoint_left]
      intro e he1 he2
      induction e using Sym2.ind with | _ a b =>
      simp only [Finset.mem_filter, mem_incidenceFinset, incidenceSet, Set.mem_sep_iff,
        mem_edgeSet, deleteEdges_adj] at he1 he2
      exact he1.1.1.2 he2.1
    have hunion :
        ((K.deleteEdges ht.1.edgesFinset).incidenceFinset w |>.filter fun e ↦
          ∃ h : e ∈ (K.deleteEdges ht.1.edgesFinset).edgeSet,
            c ⟨e, edgeSet_mono (K.deleteEdges_le _) h⟩ = k) ∪
          (ht.1.edgesFinset.filter fun e ↦ w ∈ e ∧ ∃ h : e ∈ K.edgeSet, c ⟨e, h⟩ = k) =
        (K.incidenceFinset w |>.filter fun e ↦ ∃ h : e ∈ K.edgeSet, c ⟨e, h⟩ = k) := by
      ext e
      induction e using Sym2.ind with | _ a b =>
      simp only [Finset.mem_union, Finset.mem_filter, mem_incidenceFinset, incidenceSet,
        Set.mem_sep_iff, mem_edgeSet, deleteEdges_adj]
      by_cases hab : K.Adj a b <;> by_cases hmem : s(a, b) ∈ ht.1.edgesFinset <;> simp [hab, hmem]
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hbal_w := hbal w
  rw [← hpart 0, ← hpart 1, isAlternatingClosedTrail_card_edgesFinset_filter_eq c ht w] at hbal_w
  exact Nat.add_right_cancel hbal_w

/-- Every closed Eulerian trail `p` of a finite simple graph `K` that alternates with respect to a
binary edge coloring `c : K.edgeSet → ZMod 2` forces every vertex `w` of `K` to be incident to
equally many `0`-colored edges and `1`-colored edges. -/
theorem isEulerian_balanced_of_isAlternatingClosedTrail {K : SimpleGraph V}
    [Fintype V] [DecidableEq V] [DecidableRel K.Adj] (c : K.edgeSet → ZMod 2) {v₀ : V}
    {p : K.Walk v₀ v₀} (hp_eul : p.IsEulerian) (hp_alt : IsAlternatingClosedTrail c p) (w : V) :
    #{e ∈ K.incidenceFinset w | ∃ h : e ∈ K.edgeSet, c ⟨e, h⟩ = 0} =
      #{e ∈ K.incidenceFinset w | ∃ h : e ∈ K.edgeSet, c ⟨e, h⟩ = 1} := by
  have hbij : ∀ k : ZMod 2,
      #{e ∈ K.incidenceFinset w | ∃ h : e ∈ K.edgeSet, c ⟨e, h⟩ = k} =
        #(hp_alt.1.edgesFinset.filter fun e ↦ w ∈ e ∧ ∃ h : e ∈ K.edgeSet, c ⟨e, h⟩ = k) := by
    intro k
    refine Finset.card_bij (fun e _ ↦ e) (fun e he ↦ ?_) (fun _ _ _ _ h ↦ h)
      fun e he ↦ ⟨e, ?_, rfl⟩
    · rw [Finset.mem_filter, mem_incidenceFinset] at he
      obtain ⟨⟨heK, hwe⟩, _, hc⟩ := he
      exact Finset.mem_filter.mpr ⟨hp_eul.mem_edges_iff.mpr heK, hwe, heK, hc⟩
    · rw [Finset.mem_filter] at he
      obtain ⟨_, hwe, heK, hc⟩ := he
      exact Finset.mem_filter.mpr ⟨(mem_incidenceFinset (G := K)).mpr ⟨heK, hwe⟩, heK, hc⟩
  rw [hbij 0, hbij 1]
  exact isAlternatingClosedTrail_card_edgesFinset_filter_eq c hp_alt w

private lemma exists_nonempty_alternating_closed_trail_aux {H : SimpleGraph V}
    [Fintype V] [DecidableRel H.Adj] (c : H.edgeSet → ZMod 2)
    (hbal : ∀ v : V,
      #{e ∈ H.incidenceFinset v | ∃ h : e ∈ H.edgeSet, c ⟨e, h⟩ = 0} =
      #{e ∈ H.incidenceFinset v | ∃ h : e ∈ H.edgeSet, c ⟨e, h⟩ = 1})
    (u₀ : V) (c₀ : ZMod 2) (n : ℕ) :
    ∀ {v : V} (t : H.Walk u₀ v),
      t.IsTrail → 0 < t.length →
      (∀ (i : ℕ) (hi : i < t.length),
        c ⟨t.edges[i]'(by rw [Walk.length_edges]; exact hi),
            t.edges_subset_edgeSet (List.getElem_mem _)⟩ = c₀ + (i : ZMod 2)) →
      H.edgeFinset.card - t.length = n →
      ∃ p : H.Walk u₀ u₀, 0 < p.length ∧ IsAlternatingClosedTrail c p := by
  classical
  induction n using Nat.strongRecOn with | ind n ih =>
  intro v t ht hpos halt hn
  by_cases hclosed : u₀ = v ∧ Even t.length
  · obtain ⟨rfl, heven⟩ := hclosed
    refine ⟨t, hpos, ht, heven, fun i hi ↦ ?_, fun _ ↦ ?_⟩
    · rw [halt i (by omega), halt (i + 1) hi]
      push_cast
      rw [← add_assoc]
      exact (zmod_two_add_one_ne (c₀ + (i : ZMod 2))).symm
    · rw [halt (t.length - 1) (by omega), halt 0 hpos]
      obtain ⟨m, hm⟩ := heven
      have hodd : Odd (t.length - 1) := ⟨m - 1, by omega⟩
      have hcast : ((t.length - 1 : ℕ) : ZMod 2) = 1 :=
        ZMod.natCast_eq_one_iff_odd.mpr hodd
      rw [hcast, Nat.cast_zero, add_zero]
      exact zmod_two_add_one_ne c₀
  · have hlt := walkEdgeParityCount_endpoint_lt t hclosed
    let m := (t.length : ZMod 2)
    let S := Finset.univ.filter fun j : Fin t.length ↦
      v ∈ t.edges[j.1]'(by rw [Walk.length_edges]; exact j.2) ∧ (j.1 : ZMod 2) = m
    let T := (H.incidenceFinset v).filter fun e ↦ ∃ h : e ∈ H.edgeSet, c ⟨e, h⟩ = c₀ + m
    let T' := (H.incidenceFinset v).filter fun e ↦ ∃ h : e ∈ H.edgeSet, c ⟨e, h⟩ = c₀ + (m + 1)
    have himg_le : walkEdgeParityCount t v (m + 1) ≤ #T' := by
      rw [walkEdgeParityCount]
      refine Finset.card_le_card_of_injOn
        (fun j ↦ t.edges[j.1]'(by rw [Walk.length_edges]; exact j.2))
        (fun j hj ↦ ?_)
        (fun _ _ _ _ hij ↦ Fin.ext ((List.Nodup.getElem_inj_iff ht.edges_nodup).mp hij))
      rw [Finset.mem_coe, Finset.mem_filter] at hj ⊢
      have hmem : t.edges[j.1]'(by rw [Walk.length_edges]; exact j.2) ∈ H.edgeSet :=
        t.edges_subset_edgeSet (List.getElem_mem _)
      refine ⟨(H.mem_incidenceFinset).mpr ⟨hmem, hj.2.1⟩, hmem, ?_⟩
      rw [halt j.1 j.2, hj.2.2]
    have hT_eq : #T = #T' := by
      rcases zmod_two_cases (c₀ + m) with hcm | hcm
      · have hcm1 : c₀ + (m + 1) = 1 := by
          rw [← add_assoc, hcm]; decide
        simp only [T, T', hcm, hcm1]
        exact hbal v
      · have hcm1 : c₀ + (m + 1) = 0 := by
          rw [← add_assoc, hcm]; decide
        simp only [T, T', hcm, hcm1]
        exact (hbal v).symm
    have hS_eq : #S = walkEdgeParityCount t v m := rfl
    have hS_lt_T : #S < #T := by
      change walkEdgeParityCount t v m < walkEdgeParityCount t v (m + 1) at hlt
      omega
    let f : Fin t.length → Sym2 V := fun j ↦ t.edges[j.1]'(by rw [Walk.length_edges]; exact j.2)
    have hf_sub : S.image f ⊆ T := by
      intro e he
      rw [Finset.mem_image] at he
      obtain ⟨j, hj, rfl⟩ := he
      rw [Finset.mem_filter] at hj ⊢
      have hmem : f j ∈ H.edgeSet := t.edges_subset_edgeSet (List.getElem_mem _)
      refine ⟨(H.mem_incidenceFinset).mpr ⟨hmem, hj.2.1⟩, hmem, ?_⟩
      rw [halt j.1 j.2, hj.2.2]
    have hf_card : #(S.image f) = #S :=
      Finset.card_image_of_injOn
        (fun _ _ _ _ hij ↦ Fin.ext ((List.Nodup.getElem_inj_iff ht.edges_nodup).mp hij))
    have hdiff_pos : 0 < #(T \ S.image f) := by
      rw [Finset.card_sdiff_of_subset hf_sub, hf_card]
      omega
    obtain ⟨e, he_diff⟩ := Finset.card_pos.mp hdiff_pos
    rw [Finset.mem_sdiff, Finset.mem_filter, H.mem_incidenceFinset] at he_diff
    obtain ⟨⟨⟨he_mem, hve⟩, he_mem', hc_e⟩, he_not_img⟩ := he_diff
    have he_not_edges : e ∉ t.edges := by
      intro he_in
      obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp he_in
      have hidx' : idx < t.length := by simpa [Walk.length_edges] using hidx
      have hc_idx := halt idx hidx'
      have hsub : (⟨t.edges[idx], t.edges_subset_edgeSet (List.getElem_mem _)⟩ : H.edgeSet) =
          ⟨t.edges[idx], he_mem'⟩ := rfl
      rw [hsub, hc_e] at hc_idx
      have hm_eq : (idx : ZMod 2) = m := add_left_cancel hc_idx.symm
      exact he_not_img (Finset.mem_image.mpr
        ⟨⟨idx, hidx'⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hve, hm_eq⟩, rfl⟩)
    let w := H.otherVertexOfIncident ⟨he_mem, hve⟩
    have hadj : H.Adj v w := H.incidence_other_prop ⟨he_mem, hve⟩
    have he_eq_mk : s(v, w) = e := Sym2.other_spec' hve
    have hnot_mem : s(v, w) ∉ t.edges := he_eq_mk ▸ he_not_edges
    let t₁ := t.concat hadj
    have ht₁ : t₁.IsTrail := ht.concat hadj hnot_mem
    have hlen₁ : t₁.length = t.length + 1 := Walk.length_concat t hadj
    have hbdd : t₁.length ≤ H.edgeFinset.card := ht₁.length_le_card_edgeFinset
    refine ih (H.edgeFinset.card - t₁.length) (by omega) t₁ ht₁ (by omega) (fun i hi ↦ ?_) rfl
    by_cases hilt : i < t.length
    · have h1 : t₁.edges[i]'(by rw [Walk.length_edges]; exact hi) =
          t.edges[i]'(by rw [Walk.length_edges]; exact hilt) := by
        simp only [t₁, Walk.edges_concat, List.concat_eq_append]
        exact List.getElem_append_left (by rw [Walk.length_edges]; exact hilt)
      have hs : (⟨t₁.edges[i]'(by rw [Walk.length_edges]; exact hi),
          t₁.edges_subset_edgeSet (List.getElem_mem _)⟩ : H.edgeSet) =
          ⟨t.edges[i]'(by rw [Walk.length_edges]; exact hilt),
            t.edges_subset_edgeSet (List.getElem_mem _)⟩ := Subtype.ext h1
      rw [hs]
      exact halt i hilt
    · have hieq : i = t.length := by omega
      subst hieq
      have h1 : t₁.edges[t.length]'(by rw [Walk.length_edges]; exact hi) = e := by
        simp only [t₁, Walk.edges_concat, List.concat_eq_append]
        rw [List.getElem_append_right (by rw [Walk.length_edges])]
        simp [Walk.length_edges, he_eq_mk]
      have hs : (⟨t₁.edges[t.length]'(by rw [Walk.length_edges]; exact hi),
          t₁.edges_subset_edgeSet (List.getElem_mem _)⟩ : H.edgeSet) =
          ⟨e, he_mem'⟩ := Subtype.ext h1
      rw [hs]
      exact hc_e

private lemma exists_nonempty_alternating_closed_trail_at {H : SimpleGraph V}
    [Fintype V] [DecidableRel H.Adj] (c : H.edgeSet → ZMod 2)
    (hbal : ∀ v : V,
      #{e ∈ H.incidenceFinset v | ∃ h : e ∈ H.edgeSet, c ⟨e, h⟩ = 0} =
      #{e ∈ H.incidenceFinset v | ∃ h : e ∈ H.edgeSet, c ⟨e, h⟩ = 1})
    {u₀ v₁ : V} (hadj : H.Adj u₀ v₁) :
    ∃ p : H.Walk u₀ u₀, 0 < p.length ∧ IsAlternatingClosedTrail c p := by
  let t₀ : H.Walk u₀ v₁ := hadj.toWalk
  let c₀ := c ⟨s(u₀, v₁), hadj⟩
  refine exists_nonempty_alternating_closed_trail_aux c hbal u₀ c₀ (H.edgeFinset.card - t₀.length)
    t₀ (by simp [t₀, Walk.isTrail_def]) (by simp [t₀]) (fun i hi ↦ ?_) rfl
  have hi0 : i = 0 := Nat.lt_one_iff.mp hi
  subst hi0
  simp [t₀, c₀]

/-- In any nonempty finite simple graph `H` with a balanced binary edge coloring `c`, there exists
a nonempty alternating closed trail. -/
theorem exists_nonempty_alternating_closed_trail {H : SimpleGraph V}
    [Fintype V] [DecidableRel H.Adj] (hne : H.edgeSet.Nonempty)
    (c : H.edgeSet → ZMod 2)
    (hbal : ∀ v : V,
      #{e ∈ H.incidenceFinset v | ∃ h : e ∈ H.edgeSet, c ⟨e, h⟩ = 0} =
      #{e ∈ H.incidenceFinset v | ∃ h : e ∈ H.edgeSet, c ⟨e, h⟩ = 1}) :
    ∃ (v₀ : V) (p : H.Walk v₀ v₀), 0 < p.length ∧ IsAlternatingClosedTrail c p := by
  obtain ⟨e, he⟩ := hne
  induction e using Sym2.ind with | _ u₀ v₁ =>
  obtain ⟨p, hpos, hp⟩ := exists_nonempty_alternating_closed_trail_at c hbal he
  exact ⟨u₀, p, hpos, hp⟩

private lemma exists_mem_support_adj_deleteEdges {G : SimpleGraph V} {v₀ : V}
    {t : G.Walk v₀ v₀} {s : Set (Sym2 V)} (hs : s = t.edgeSet) {a x₁ : V} (q : G.Walk a x₁)
    {y₁ : V} (hadj₁ : (G.deleteEdges s).Adj x₁ y₁) (ha : a ∈ t.support) :
    ∃ z ∈ t.support, ∃ y, (G.deleteEdges s).Adj z y := by
  induction q with
  | nil => exact ⟨_, ha, y₁, hadj₁⟩
  | @cons a' b _ hab q' ih =>
    by_cases he : s(a', b) ∈ s
    · exact ih hadj₁ (t.snd_mem_support_of_mem_edges (Walk.mem_edgeSet.mp (hs ▸ he)))
    · exact ⟨a', ha, b, deleteEdges_adj.mpr ⟨hab, he⟩⟩

/-- **Kotzig's Alternating Eulerian Circuit Theorem**: every finite connected simple graph `K`
equipped with a binary edge coloring `c : K.edgeSet → ZMod 2` such that every vertex is incident
to equally many `0`-edges and `1`-edges admits a closed Eulerian trail that alternates in color. -/
theorem exists_alternating_isEulerian_of_connected {K : SimpleGraph V}
    [Fintype V] [DecidableEq V] [DecidableRel K.Adj] (hconn : K.Connected)
    (c : K.edgeSet → ZMod 2)
    (hbal : ∀ v : V,
      #{e ∈ K.incidenceFinset v | ∃ h : e ∈ K.edgeSet, c ⟨e, h⟩ = 0} =
      #{e ∈ K.incidenceFinset v | ∃ h : e ∈ K.edgeSet, c ⟨e, h⟩ = 1}) :
    ∃ (v₀ : V) (p : K.Walk v₀ v₀), p.IsEulerian ∧ IsAlternatingClosedTrail c p := by
  by_cases hempty : K.edgeSet = ∅
  · obtain rfl : K = ⊥ := edgeSet_eq_empty.mp hempty
    obtain ⟨v₀⟩ := hconn.nonempty
    exact ⟨v₀, Walk.nil, Walk.isEulerian_of_bot Walk.nil, isAlternatingClosedTrail_nil c v₀⟩
  · have hne : K.edgeSet.Nonempty := Set.nonempty_iff_ne_empty.mpr hempty
    obtain ⟨u_init, p_init, hp_init_pos, hp_init⟩ :=
      exists_nonempty_alternating_closed_trail hne c hbal
    let P : ℕ → Prop := fun n ↦
      ∃ (v : V) (t : K.Walk v v), IsAlternatingClosedTrail c t ∧ t.length = n
    let _ : DecidablePred P := Classical.decPred P
    have hP_init : P p_init.length := ⟨u_init, p_init, hp_init, rfl⟩
    have hPbdd : ∀ n, P n → n ≤ K.edgeFinset.card := fun _ ⟨_, _, ht, hlen⟩ ↦
      hlen ▸ ht.1.length_le_card_edgeFinset
    obtain ⟨v₀, t, ht, ht_len⟩ : P (Nat.findGreatest P K.edgeFinset.card) :=
      Nat.findGreatest_spec (n := K.edgeFinset.card) (m := p_init.length)
        (hPbdd _ hP_init) hP_init
    have ht_max : ∀ (v : V) (t' : K.Walk v v), IsAlternatingClosedTrail c t' →
        t'.length ≤ t.length := fun v t' ht' ↦ by
      have hPt' : P t'.length := ⟨v, t', ht', rfl⟩
      exact ht_len ▸ Nat.le_findGreatest (hPbdd _ hPt') hPt'
    have ht_pos : 0 < t.length :=
      lt_of_lt_of_le hp_init_pos (ht_max u_init p_init hp_init)
    have ht_edge : t.edgeSet = K.edgeSet := by
      refine t.edgeSet_subset_edgeSet.antisymm fun e₁ he₁ ↦ ?_
      by_contra he₁_not
      let K' := K.deleteEdges ht.1.edgesFinset
      have hs_eq : (ht.1.edgesFinset : Set (Sym2 V)) = t.edgeSet := by
        ext e; simp [Walk.mem_edgeSet]
      have he₁_K' : e₁ ∈ K'.edgeSet := by
        rw [edgeSet_deleteEdges, hs_eq]; exact ⟨he₁, he₁_not⟩
      induction e₁ using Sym2.ind with | _ x₁ y₁ =>
      have hadj₁ : K'.Adj x₁ y₁ := K'.mem_edgeSet.mp he₁_K'
      obtain ⟨q⟩ := hconn v₀ x₁
      obtain ⟨z, hzt, y, hadj_zy⟩ :=
        exists_mem_support_adj_deleteEdges hs_eq q hadj₁ t.start_mem_support
      let c' : K'.edgeSet → ZMod 2 := fun e ↦ c ⟨e.1, edgeSet_mono (K.deleteEdges_le _) e.2⟩
      have hbal' := deleteEdges_isAlternatingClosedTrail_balanced c hbal ht
      obtain ⟨t₂', ht₂'_pos, ht₂'⟩ :=
        exists_nonempty_alternating_closed_trail_at c' hbal' hadj_zy
      have hle : K' ≤ K := K.deleteEdges_le _
      let t₂ : K.Walk z z := t₂'.mapLe hle
      have hc'_eq : c' = c ∘ (Hom.ofLE hle).mapEdgeSet := by
        funext ⟨e, he⟩
        exact congrArg c (Subtype.ext (congrFun Sym2.map_id' e).symm)
      have ht₂ : IsAlternatingClosedTrail c t₂ :=
        isAlternatingClosedTrail_map (Hom.ofLE hle) Function.injective_id c (hc'_eq ▸ ht₂')
      have ht₂_pos : 0 < t₂.length := by simpa [t₂] using ht₂'_pos
      let t_rot := t.rotate z hzt
      have ht_rot : IsAlternatingClosedTrail c t_rot := isAlternatingClosedTrail_rotate ht hzt
      have ht_rot_pos : 0 < t_rot.length := by simpa [t_rot] using ht_pos
      have hdisj : t_rot.edges.Disjoint t₂.edges := by
        intro e het het₂
        rw [(t.rotate_edges z hzt).mem_iff, ← Walk.mem_edgeSet] at het
        have het₂' : e ∈ K'.edgeSet :=
          t₂'.edges_subset_edgeSet (by simpa [t₂] using het₂)
        rw [edgeSet_deleteEdges, hs_eq] at het₂'
        exact het₂'.2 het
      obtain ⟨t_new, ht_new, hlen_new⟩ :=
        isAlternatingClosedTrail_splice ht_rot ht₂ ht_rot_pos ht₂_pos hdisj
      have hle_max := ht_max z t_new ht_new
      have hrot_len : t_rot.length = t.length := Walk.length_rotate t z hzt
      omega
    exact ⟨v₀, t, ht.1.isEulerian_iff.mpr ht_edge, ht⟩

end KotzigAlternating

/-! ### 3. Concrete `[Nontrivial]` Witnesses and Sharpness -/

section Witnesses

/-- Concrete `[Nontrivial]` positive witness on `cycleGraph 4` ($C_4$): partitioning the four edges
of `cycleGraph 4` into the two complementary `1`-regular matchings `{s(0, 1), s(2, 3)}` (color `0`)
and `{s(1, 2), s(3, 0)}` (color `1`) yields a balanced `ZMod 2` edge coloring that admits a closed
Eulerian trail satisfying `IsAlternatingClosedTrail`. -/
theorem exists_alternating_isEulerian_cycleGraph_four :
    Nontrivial (Fin 4) ∧
      ∃ c : (cycleGraph 4).edgeSet → ZMod 2,
        (∀ v : Fin 4,
          #{e ∈ (cycleGraph 4).incidenceFinset v |
            ∃ h : e ∈ (cycleGraph 4).edgeSet, c ⟨e, h⟩ = 0} =
          #{e ∈ (cycleGraph 4).incidenceFinset v |
            ∃ h : e ∈ (cycleGraph 4).edgeSet, c ⟨e, h⟩ = 1}) ∧
        ∃ (v₀ : Fin 4) (p : (cycleGraph 4).Walk v₀ v₀),
          p.IsEulerian ∧ IsAlternatingClosedTrail c p := by
  let c : (cycleGraph 4).edgeSet → ZMod 2 :=
    fun e ↦ if e.1 = s(0, 1) ∨ e.1 = s(2, 3) then 0 else 1
  have hbal : ∀ v : Fin 4,
      #{e ∈ (cycleGraph 4).incidenceFinset v |
        ∃ h : e ∈ (cycleGraph 4).edgeSet, c ⟨e, h⟩ = 0} =
      #{e ∈ (cycleGraph 4).incidenceFinset v |
        ∃ h : e ∈ (cycleGraph 4).edgeSet, c ⟨e, h⟩ = 1} := by
    intro v
    fin_cases v <;> decide
  have hconn : (cycleGraph 4).Connected := by
    refine (connected_iff_exists_forall_reachable _).mpr ⟨0, fun v ↦ ?_⟩
    have h01 : (cycleGraph 4).Reachable 0 1 := Adj.reachable (by decide)
    have h12 : (cycleGraph 4).Reachable 1 2 := Adj.reachable (by decide)
    have h23 : (cycleGraph 4).Reachable 2 3 := Adj.reachable (by decide)
    fin_cases v
    exacts [Reachable.rfl, h01, h01.trans h12, (h01.trans h12).trans h23]
  exact ⟨inferInstance, c, hbal, exists_alternating_isEulerian_of_connected hconn c hbal⟩

/-- Concrete `[Nontrivial]` sharpness witness on `cycleGraph 3` ($C_3$): although `cycleGraph 3` is
connected and Eulerian (`2`-regular), no binary edge coloring `c : (cycleGraph 3).edgeSet → ZMod 2`
admits a closed Eulerian trail satisfying `IsAlternatingClosedTrail`, because any Eulerian walk on
`cycleGraph 3` has odd length `3`. -/
theorem not_exists_alternating_isEulerian_cycleGraph_three :
    Nontrivial (Fin 3) ∧
      ∀ c : (cycleGraph 3).edgeSet → ZMod 2,
        ¬ ∃ (v₀ : Fin 3) (p : (cycleGraph 3).Walk v₀ v₀),
          p.IsEulerian ∧ IsAlternatingClosedTrail c p := by
  refine ⟨inferInstance, fun c ⟨v₀, p, hp_eul, hp_alt⟩ ↦ ?_⟩
  have hcard : #hp_alt.1.edgesFinset = #(cycleGraph 3).edgeFinset := by
    congr 1
    ext e
    simp [hp_eul.mem_edges_iff]
  have hlen : p.length = 3 := by
    have h1 : #hp_alt.1.edgesFinset = p.length := by
      simp [Walk.IsTrail.edgesFinset, Walk.length_edges]
    have h2 : #(cycleGraph 3).edgeFinset = 3 := by decide
    omega
  obtain ⟨k, hk⟩ := hp_alt.2.1
  omega

end Witnesses

end SimpleGraph
