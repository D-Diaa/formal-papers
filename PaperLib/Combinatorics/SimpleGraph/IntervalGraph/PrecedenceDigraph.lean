/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.FlowPolytope.Basic
public import PaperLib.Combinatorics.SimpleGraph.IntervalGraph.ContiguousInterval
public import PaperLib.Combinatorics.SimpleGraph.TransitiveOrientation

import PaperLib.Combinatorics.Digraph.Acyclic
import PaperLib.Combinatorics.Digraph.Basic
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Fintype.Card
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Order.Interval.Set.Basic
import Mathlib.Order.SupIndep
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.FinCases

/-!
# Interval Precedence Digraphs, Transitive Complement Orientations, and Ordered Arcs

This module develops strict precedence digraphs of interval families and their realizations as
transitive complement orientations and topologically ordered digraphs under standard Lean axioms:

1. **Interval precedence digraphs**: `intervalPrecedenceDigraph` (transitivity, orientation,
   acyclicity, and `intervalPrecedenceDigraph_isTransitiveOrientationOf_compl`), closed-interval
   endpoint criteria (`intervalPrecedenceDigraph_Icc_adj_iff`,
   `intervalPrecedenceDigraph_finset_Icc_adj_iff`), and board-tiling tournaments
   (`intervalPrecedenceDigraph_boardTiling_tournament`).
2. **Topological ordered digraphs and board edge intervals**: `precedenceOrderedDigraph`,
   `exists_precedenceOrderedDigraph`, and `boardEdgeInterval` mapping `FlowPolytope.OrderedEdge`
   arcs `(u, v)` to contiguous intervals `Finset.Icc (u.val + 1) v.val`.
3. **Positive and negative witnesses**: `contiguousFourIntervals`,
   `contiguousFourIntervals_diamond`, and `not_ordConnected_pair_and_cycleGraph_four`.

## Main definitions

* `PaperLib.Combinatorics.IntervalGraph.intervalPrecedenceDigraph`,
  `PaperLib.Combinatorics.IntervalGraph.precedenceOrderedDigraph`,
  `PaperLib.Combinatorics.IntervalGraph.boardEdgeInterval`,
  `PaperLib.Combinatorics.IntervalGraph.contiguousFourIntervals`.

## Main results

* `PaperLib.Combinatorics.IntervalGraph.intervalPrecedenceDigraph_def`,
  `PaperLib.Combinatorics.IntervalGraph.intervalPrecedenceDigraph_adj`,
  `PaperLib.Combinatorics.IntervalGraph.intervalPrecedenceDigraph_isTransitive`,
  `PaperLib.Combinatorics.IntervalGraph.intervalPrecedenceDigraph_isOriented`,
  `PaperLib.Combinatorics.IntervalGraph.intervalPrecedenceDigraph_isAcyclic`,
  `PaperLib.Combinatorics.IntervalGraph.intervalPrecedenceDigraph_isTransitiveOrientationOf_compl`,
  `PaperLib.Combinatorics.IntervalGraph.intervalPrecedenceDigraph_Icc_adj_iff`,
  `PaperLib.Combinatorics.IntervalGraph.intervalPrecedenceDigraph_finset_Icc_adj_iff`,
  `PaperLib.Combinatorics.IntervalGraph.intervalPrecedenceDigraph_boardTiling_tournament`.
* `PaperLib.Combinatorics.IntervalGraph.precedenceOrderedDigraph_src`,
  `PaperLib.Combinatorics.IntervalGraph.precedenceOrderedDigraph_dst`,
  `PaperLib.Combinatorics.IntervalGraph.exists_precedenceOrderedDigraph`,
  `PaperLib.Combinatorics.IntervalGraph.boardEdgeInterval_def`,
  `PaperLib.Combinatorics.IntervalGraph.mem_boardEdgeInterval_iff`,
  `PaperLib.Combinatorics.IntervalGraph.boardEdgeInterval_card`,
  `PaperLib.Combinatorics.IntervalGraph.boardEdgeInterval_isContiguousInterval`,
  `PaperLib.Combinatorics.IntervalGraph.boardEdgeInterval_subset_Icc`,
  `PaperLib.Combinatorics.IntervalGraph.boardEdgeInterval_precedence_iff`,
  `PaperLib.Combinatorics.IntervalGraph.contiguousIntervalGraph_boardEdgeInterval_adj_iff`,
  and `boardEdgeInterval_precedence_isTransitiveOrientationOf_compl`.
* `PaperLib.Combinatorics.IntervalGraph.contiguousFourIntervals_def`,
  `PaperLib.Combinatorics.IntervalGraph.contiguousFourIntervals_zero`,
  `PaperLib.Combinatorics.IntervalGraph.contiguousFourIntervals_one`,
  `PaperLib.Combinatorics.IntervalGraph.contiguousFourIntervals_two`,
  `PaperLib.Combinatorics.IntervalGraph.contiguousFourIntervals_three`,
  `PaperLib.Combinatorics.IntervalGraph.contiguousFourIntervals_diamond`,
  `PaperLib.Combinatorics.IntervalGraph.not_ordConnected_pair_and_cycleGraph_four`.

## References

* P. C. Gilmore and A. J. Hoffman, *A characterization of comparability graphs and of interval
  graphs*, Canad. J. Math. **16** (1964), 539–548.
* P. C. Fishburn, *Intransitive indifference with unequal indifference intervals*, J. Math. Psych.
  **7** (1970), 144–149.
* M. C. Golumbic, *Algorithmic Graph Theory and Perfect Graphs*, 2nd ed., Annals of Discrete
  Mathematics **57**, Elsevier, 2004, Chapters 5 and 8.

## Tags

interval graph, precedence digraph, transitive orientation, comparability graph, ordered digraph
-/

public section

namespace PaperLib.Combinatorics.IntervalGraph

open Order.AntisymCompareBetween
open scoped Finset

/-! ### 1. Transitive-Arc Precedence Digraphs and Ordered Multigraphs -/

section PrecedenceDigraphs

variable {V α : Type*}

/-- The strict precedence digraph of a family `I : V → Set α` in an ordered type `α`, having a
directed arc `u → v` iff every element of `I u` strictly precedes every element of `I v`. -/
def intervalPrecedenceDigraph [LT α] (I : V → Set α) : Digraph V where
  Adj u v := ∀ a ∈ I u, ∀ b ∈ I v, a < b

/-- Definitional expansion of `intervalPrecedenceDigraph`. -/
theorem intervalPrecedenceDigraph_def [LT α] (I : V → Set α) :
    intervalPrecedenceDigraph I = ⟨fun u v ↦ ∀ a ∈ I u, ∀ b ∈ I v, a < b⟩ := by
  unfold intervalPrecedenceDigraph
  rfl

/-- Adjacency characterization for `intervalPrecedenceDigraph`. -/
@[simp, grind =]
theorem intervalPrecedenceDigraph_adj [LT α] {I : V → Set α} {u v : V} :
    (intervalPrecedenceDigraph I).Adj u v ↔ ∀ a ∈ I u, ∀ b ∈ I v, a < b := by
  unfold intervalPrecedenceDigraph
  rfl

/-- Whenever every `I v` is nonempty in a preorder `α`, `intervalPrecedenceDigraph I` is
transitive. -/
theorem intervalPrecedenceDigraph_isTransitive [Preorder α] {I : V → Set α}
    (hne : ∀ v, (I v).Nonempty) :
    (intervalPrecedenceDigraph I).IsTransitive := by
  intro u v w huv hvw a ha c hc
  obtain ⟨b, hb⟩ := hne v
  exact lt_trans (huv a ha b hb) (hvw b hb c hc)

/-- Whenever every `I v` is nonempty in a preorder `α`, `intervalPrecedenceDigraph I` is
oriented (asymmetric). -/
theorem intervalPrecedenceDigraph_isOriented [Preorder α] {I : V → Set α}
    (hne : ∀ v, (I v).Nonempty) :
    (intervalPrecedenceDigraph I).IsOriented := by
  intro u v huv hvu
  obtain ⟨a, ha⟩ := hne u
  obtain ⟨b, hb⟩ := hne v
  exact lt_asymm (huv a ha b hb) (hvu b hb a ha)

/-- Whenever every `I v` is nonempty in a preorder `α`, `intervalPrecedenceDigraph I` is
acyclic. -/
theorem intervalPrecedenceDigraph_isAcyclic [Preorder α] {I : V → Set α}
    (hne : ∀ v, (I v).Nonempty) :
    (intervalPrecedenceDigraph I).IsAcyclic :=
  (intervalPrecedenceDigraph_isTransitive hne).isAcyclic_of_isOriented
    (intervalPrecedenceDigraph_isOriented hne)

/-- Under any interval representation `IsIntervalRepr G I` in a linear order `α`,
`intervalPrecedenceDigraph I` is a transitive orientation of the complement graph `Gᶜ`. -/
theorem intervalPrecedenceDigraph_isTransitiveOrientationOf_compl [LinearOrder α]
    {G : SimpleGraph V} {I : V → Set α} (hI : IsIntervalRepr G I) :
    (intervalPrecedenceDigraph I).IsTransitiveOrientationOf Gᶜ := by
  rw [Digraph.isTransitiveOrientationOf_iff, Digraph.isOrientationOf_iff]
  refine ⟨⟨intervalPrecedenceDigraph_isOriented hI.nonempty, ?_⟩,
    intervalPrecedenceDigraph_isTransitive hI.nonempty⟩
  ext u v
  simp only [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj, SimpleGraph.compl_adj,
    intervalPrecedenceDigraph_adj]
  constructor
  · rintro ⟨hne, huv | hvu⟩
    · refine ⟨hne, fun hadj ↦ ?_⟩
      obtain ⟨c, hcu, hcv⟩ := hI.inter_nonempty_of_adj hadj
      exact lt_irrefl c (huv c hcu c hcv)
    · refine ⟨hne, fun hadj ↦ ?_⟩
      obtain ⟨c, hcu, hcv⟩ := hI.inter_nonempty_of_adj hadj
      exact lt_irrefl c (hvu c hcv c hcu)
  · rintro ⟨hne, hna⟩
    refine ⟨hne, ?_⟩
    have hdisj : ∀ x, x ∈ I u → x ∉ I v := fun x hxu hxv ↦
      hna ((hI.adj_iff hne).mpr ⟨x, hxu, hxv⟩)
    obtain ⟨a₀, ha₀⟩ := hI.nonempty u
    obtain ⟨b₀, hb₀⟩ := hI.nonempty v
    have hab_ne : a₀ ≠ b₀ := fun h ↦ hdisj a₀ ha₀ (h ▸ hb₀)
    rcases lt_or_gt_of_ne hab_ne with hlt | hgt
    · refine .inl fun a ha b hb ↦ lt_of_not_ge fun hba ↦ ?_
      rcases le_or_gt a₀ b with ha₀b | hba₀
      · exact hdisj b ((hI.ordConnected u).out ha₀ ha ⟨ha₀b, hba⟩) hb
      · exact hdisj a₀ ha₀ ((hI.ordConnected v).out hb hb₀ ⟨le_of_lt hba₀, le_of_lt hlt⟩)
    · refine .inr fun b hb a ha ↦ lt_of_not_ge fun hab ↦ ?_
      rcases le_or_gt b₀ a with hb₀a | hab₀
      · exact hdisj a ha ((hI.ordConnected v).out hb₀ hb ⟨hb₀a, hab⟩)
      · exact hdisj b₀ ((hI.ordConnected u).out ha ha₀ ⟨le_of_lt hab₀, le_of_lt hgt⟩) hb₀

/-- For nonempty closed intervals `Set.Icc (l v) (r v)`, precedence in `intervalPrecedenceDigraph`
reduces to `r u < l v`. -/
theorem intervalPrecedenceDigraph_Icc_adj_iff [LinearOrder α] {l r : V → α}
    (hlr : ∀ v, l v ≤ r v) {u v : V} :
    (intervalPrecedenceDigraph (fun w ↦ Set.Icc (l w) (r w))).Adj u v ↔ r u < l v := by
  rw [intervalPrecedenceDigraph_adj]
  refine ⟨fun h ↦ h (r u) ⟨hlr u, le_rfl⟩ (l v) ⟨le_rfl, hlr v⟩, fun h a ha b hb ↦ ?_⟩
  exact lt_of_le_of_lt ha.2 (lt_of_lt_of_le h hb.1)

/-- Finset-interval counterpart of `intervalPrecedenceDigraph_Icc_adj_iff` in `ℕ`. -/
theorem intervalPrecedenceDigraph_finset_Icc_adj_iff {a b : V → ℕ} (hab : ∀ v, a v ≤ b v)
    {u v : V} :
    (intervalPrecedenceDigraph (fun w ↦ (Finset.Icc (a w) (b w) : Set ℕ))).Adj u v ↔
      b u < a v := by
  have heq : (fun w ↦ (Finset.Icc (a w) (b w) : Set ℕ)) = fun w ↦ Set.Icc (a w) (b w) := by
    funext w; exact Finset.coe_Icc (a w) (b w)
  rw [heq]
  exact intervalPrecedenceDigraph_Icc_adj_iff hab

/-- For any board tiling `T` of `[n]` (`hT : T.IsBoardTiling Λ`), `intervalPrecedenceDigraph` on
`T.parts` is a total strict transitive orientation (tournament) of `⊤ : SimpleGraph T.parts`. -/
theorem intervalPrecedenceDigraph_boardTiling_tournament {n : ℕ} {Λ : Set ℕ}
    {T : Finpartition (Finset.Icc 1 n)} (hT : T.IsBoardTiling Λ) :
    (intervalPrecedenceDigraph (fun A : T.parts ↦ (A.1 : Set ℕ))).IsTransitiveOrientationOf
        (⊤ : SimpleGraph T.parts) ∧
      IsStrictTotalOrder T.parts
        (intervalPrecedenceDigraph (fun A : T.parts ↦ (A.1 : Set ℕ))).Adj := by
  let I : T.parts → Finset ℕ := fun A ↦ A.1
  have hI : ∀ A : T.parts, Finpartition.IsContiguousInterval (I A) :=
    fun A ↦ (Finpartition.isBoardTiling_iff.mp hT A.1 A.2).1
  have hrepr := contiguousIntervalGraph_isIntervalRepr hI
  have hbot : contiguousIntervalGraph I = ⊥ := contiguousIntervalGraph_finpartition_eq_bot T
  have htor := intervalPrecedenceDigraph_isTransitiveOrientationOf_compl hrepr
  rw [hbot, compl_bot] at htor
  refine ⟨htor, {
    irrefl := fun A hA ↦ htor.isLoopless.not_adj_self A hA
    trans := fun _ _ _ h1 h2 ↦ htor.isTransitive h1 h2
    trichotomous := fun A B hAB hBA ↦ by
      by_contra hne
      rcases htor.adj_or_adj_of_adj ((SimpleGraph.top_adj A B).mpr hne) with h | h
      · exact hAB h
      · exact hBA h }⟩

/-- Constructing a `FlowPolytope.OrderedDigraph m` on the arc set of `intervalPrecedenceDigraph I`
from any topological vertex numbering `σ : V ≃ Fin m`. -/
def precedenceOrderedDigraph [LT α] {m : ℕ} (I : V → Set α) (σ : V ≃ Fin m)
    (hσ : ∀ ⦃u v : V⦄, (intervalPrecedenceDigraph I).Adj u v → σ u < σ v) :
    FlowPolytope.OrderedDigraph m
      { p : V × V // (intervalPrecedenceDigraph I).Adj p.1 p.2 } where
  src p := σ p.1.1
  dst p := σ p.1.2
  src_lt_dst p := hσ p.2

/-- Source vertex projection of `precedenceOrderedDigraph`. -/
@[simp, grind =]
theorem precedenceOrderedDigraph_src [LT α] {m : ℕ} (I : V → Set α) (σ : V ≃ Fin m)
    (hσ : ∀ ⦃u v : V⦄, (intervalPrecedenceDigraph I).Adj u v → σ u < σ v)
    (p : { p : V × V // (intervalPrecedenceDigraph I).Adj p.1 p.2 }) :
    (precedenceOrderedDigraph I σ hσ).src p = σ p.1.1 := by
  unfold precedenceOrderedDigraph
  rfl

/-- Target vertex projection of `precedenceOrderedDigraph`. -/
@[simp, grind =]
theorem precedenceOrderedDigraph_dst [LT α] {m : ℕ} (I : V → Set α) (σ : V ≃ Fin m)
    (hσ : ∀ ⦃u v : V⦄, (intervalPrecedenceDigraph I).Adj u v → σ u < σ v)
    (p : { p : V × V // (intervalPrecedenceDigraph I).Adj p.1 p.2 }) :
    (precedenceOrderedDigraph I σ hσ).dst p = σ p.1.2 := by
  unfold precedenceOrderedDigraph
  rfl

/-- Every finite family of nonempty sets `I : V → Set α` in a preorder admits a topological
bijection `σ : V ≃ Fin (Fintype.card V)` realizing `intervalPrecedenceDigraph I` as a
`FlowPolytope.OrderedDigraph`. -/
theorem exists_precedenceOrderedDigraph [Fintype V] [Preorder α] (I : V → Set α)
    (hne : ∀ v, (I v).Nonempty) :
    ∃ (σ : V ≃ Fin (Fintype.card V))
      (hσ : ∀ ⦃u v : V⦄, (intervalPrecedenceDigraph I).Adj u v → σ u < σ v),
      ∀ p : { p : V × V // (intervalPrecedenceDigraph I).Adj p.1 p.2 },
        (precedenceOrderedDigraph I σ hσ).src p = σ p.1.1 ∧
        (precedenceOrderedDigraph I σ hσ).dst p = σ p.1.2 := by
  obtain ⟨σ, hσ⟩ :=
    Digraph.isAcyclic_iff_exists_equiv_fin.mp (intervalPrecedenceDigraph_isAcyclic hne)
  exact ⟨σ, hσ, fun _ ↦ ⟨rfl, rfl⟩⟩

/-- The contiguous board interval `Finset.Icc (u.val + 1) v.val` associated to an ordered edge
`e = (u, v) : FlowPolytope.OrderedEdge (n + 1)` (`u < v`). -/
def boardEdgeInterval {n : ℕ} (e : FlowPolytope.OrderedEdge (n + 1)) : Finset ℕ :=
  Finset.Icc (e.1.1.val + 1) e.1.2.val

/-- Definitional expansion of `boardEdgeInterval`. -/
theorem boardEdgeInterval_def {n : ℕ} (e : FlowPolytope.OrderedEdge (n + 1)) :
    boardEdgeInterval e = Finset.Icc (e.1.1.val + 1) e.1.2.val := by
  unfold boardEdgeInterval
  rfl

/-- Membership characterization for `boardEdgeInterval`. -/
@[simp, grind =]
theorem mem_boardEdgeInterval_iff {n : ℕ} (e : FlowPolytope.OrderedEdge (n + 1)) {k : ℕ} :
    k ∈ boardEdgeInterval e ↔ e.1.1.val + 1 ≤ k ∧ k ≤ e.1.2.val := by
  simp [boardEdgeInterval_def, Finset.mem_Icc]

/-- The cardinality of `boardEdgeInterval e` equals the ordered edge length `e.1.2.val - e.1.1.val`.
-/
theorem boardEdgeInterval_card {n : ℕ} (e : FlowPolytope.OrderedEdge (n + 1)) :
    #(boardEdgeInterval e) = e.1.2.val - e.1.1.val := by
  have : e.1.1.val < e.1.2.val := e.2
  rw [boardEdgeInterval_def, Nat.card_Icc]
  omega

/-- Every `boardEdgeInterval e` is a contiguous positive-integer interval via
`Finpartition.isContiguousInterval_Icc`. -/
theorem boardEdgeInterval_isContiguousInterval {n : ℕ} (e : FlowPolytope.OrderedEdge (n + 1)) :
    Finpartition.IsContiguousInterval (boardEdgeInterval e) :=
  Finpartition.isContiguousInterval_Icc (Nat.succ_le_of_lt (Nat.zero_lt_succ _)) e.2

/-- Every `boardEdgeInterval e` for `e : FlowPolytope.OrderedEdge (n + 1)` is a subset of
`Finset.Icc 1 n`. -/
theorem boardEdgeInterval_subset_Icc {n : ℕ} (e : FlowPolytope.OrderedEdge (n + 1)) :
    boardEdgeInterval e ⊆ Finset.Icc 1 n := by
  intro k hk
  rw [mem_boardEdgeInterval_iff] at hk
  have hle : e.1.2.val ≤ n := Nat.le_of_lt_succ e.1.2.isLt
  exact Finset.mem_Icc.mpr ⟨by omega, le_trans hk.2 hle⟩

/-- Precedence in `intervalPrecedenceDigraph` on `boardEdgeInterval` holds iff `e₁.1.2 ≤ e₂.1.1`. -/
theorem boardEdgeInterval_precedence_iff {n : ℕ} (e₁ e₂ : FlowPolytope.OrderedEdge (n + 1)) :
    (intervalPrecedenceDigraph
      (fun e : FlowPolytope.OrderedEdge (n + 1) ↦ (boardEdgeInterval e : Set ℕ))).Adj e₁ e₂ ↔
        e₁.1.2 ≤ e₂.1.1 := by
  have hab : ∀ e : FlowPolytope.OrderedEdge (n + 1), e.1.1.val + 1 ≤ e.1.2.val := fun e ↦ e.2
  have heq : (fun e : FlowPolytope.OrderedEdge (n + 1) ↦ (boardEdgeInterval e : Set ℕ)) =
      fun e ↦ (Finset.Icc (e.1.1.val + 1) e.1.2.val : Set ℕ) := by
    funext e
    rw [boardEdgeInterval_def]
  rw [heq, intervalPrecedenceDigraph_finset_Icc_adj_iff hab]
  exact ⟨fun h ↦ Fin.le_def.mpr (Nat.lt_succ_iff.mp h),
    fun h ↦ Nat.lt_succ_of_le (Fin.le_def.mp h)⟩

/-- Adjacency in `contiguousIntervalGraph boardEdgeInterval` holds iff `e₁ ≠ e₂` and
`max (e₁.1.1.val + 1) (e₂.1.1.val + 1) ≤ min e₁.1.2.val e₂.1.2.val`. -/
theorem contiguousIntervalGraph_boardEdgeInterval_adj_iff {n : ℕ}
    (e₁ e₂ : FlowPolytope.OrderedEdge (n + 1)) :
    (contiguousIntervalGraph (boardEdgeInterval (n := n))).Adj e₁ e₂ ↔
      e₁ ≠ e₂ ∧ max (e₁.1.1.val + 1) (e₂.1.1.val + 1) ≤ min e₁.1.2.val e₂.1.2.val := by
  rw [contiguousIntervalGraph_adj]
  refine and_congr_right fun _ ↦ ?_
  rw [← Finset.coe_nonempty, Finset.coe_inter, boardEdgeInterval_def, boardEdgeInterval_def,
    Finset.coe_Icc, Finset.coe_Icc, Set.Icc_inter_Icc, Set.nonempty_Icc]

/-- `boardEdgeInterval` realizes `contiguousIntervalGraph boardEdgeInterval` as an interval
representation, and its precedence digraph transitively orients the complement graph. -/
theorem boardEdgeInterval_precedence_isTransitiveOrientationOf_compl (n : ℕ) :
    IsIntervalRepr (contiguousIntervalGraph (boardEdgeInterval (n := n)))
        (fun e ↦ (boardEdgeInterval e : Set ℕ)) ∧
      Digraph.IsTransitiveOrientationOf
        (intervalPrecedenceDigraph
          (fun e : FlowPolytope.OrderedEdge (n + 1) ↦ (boardEdgeInterval e : Set ℕ)))
        (contiguousIntervalGraph (boardEdgeInterval (n := n)))ᶜ := by
  have hrepr := contiguousIntervalGraph_isIntervalRepr
    (boardEdgeInterval_isContiguousInterval (n := n))
  exact ⟨hrepr, intervalPrecedenceDigraph_isTransitiveOrientationOf_compl hrepr⟩

end PrecedenceDigraphs

/-! ### 2. Positive and Negative Witnesses -/

section Witnesses

/-- Explicit `4`-interval witness `[1, 2], [2, 3], [1, 3], [3, 4]` on `Fin 4`. -/
def contiguousFourIntervals : Fin 4 → Finset ℕ
  | 0 => Finset.Icc 1 2
  | 1 => Finset.Icc 2 3
  | 2 => Finset.Icc 1 3
  | 3 => Finset.Icc 3 4

/-- Definitional case expansion of `contiguousFourIntervals`. -/
theorem contiguousFourIntervals_def (v : Fin 4) :
    contiguousFourIntervals v = match v with
      | 0 => Finset.Icc 1 2
      | 1 => Finset.Icc 2 3
      | 2 => Finset.Icc 1 3
      | 3 => Finset.Icc 3 4 := by
  fin_cases v <;> rfl

/-- Evaluation of `contiguousFourIntervals` at `0`. -/
@[simp] theorem contiguousFourIntervals_zero : contiguousFourIntervals 0 = Finset.Icc 1 2 := by
  unfold contiguousFourIntervals
  rfl

/-- Evaluation of `contiguousFourIntervals` at `1`. -/
@[simp] theorem contiguousFourIntervals_one : contiguousFourIntervals 1 = Finset.Icc 2 3 := by
  unfold contiguousFourIntervals
  rfl

/-- Evaluation of `contiguousFourIntervals` at `2`. -/
@[simp] theorem contiguousFourIntervals_two : contiguousFourIntervals 2 = Finset.Icc 1 3 := by
  unfold contiguousFourIntervals
  rfl

/-- Evaluation of `contiguousFourIntervals` at `3`. -/
@[simp] theorem contiguousFourIntervals_three : contiguousFourIntervals 3 = Finset.Icc 3 4 := by
  unfold contiguousFourIntervals
  rfl

/-- Positive 4-interval witness verifying `IsContiguousInterval`, `IsIntervalRepr`,
`IsBetweenConvex`, Helly common point `2` on the clique `{0, 1, 2}`, `indepNum = 2`,
`cliqueNum = 3`, and transitive orientation of the complement graph. -/
theorem contiguousFourIntervals_diamond :
    let I := contiguousFourIntervals
    let G := contiguousIntervalGraph I
    (∀ v, Finpartition.IsContiguousInterval (I v)) ∧
      IsIntervalRepr G (fun v ↦ (I v : Set ℕ)) ∧
      (∀ v, @IsBetweenConvex ℕ (betweennessOfLinearOrder ℕ) (I v : Set ℕ)) ∧
      G.IsClique (({0, 1, 2} : Finset (Fin 4)) : Set (Fin 4)) ∧
      (⋂ v ∈ ({0, 1, 2} : Finset (Fin 4)), (I v : Set ℕ)) = ({2} : Set ℕ) ∧
      G.indepNum = 2 ∧
      G.cliqueNum = 3 ∧
      (intervalPrecedenceDigraph (fun v ↦ (I v : Set ℕ))).IsTransitiveOrientationOf Gᶜ := by
  intro I G
  have hI : ∀ v, Finpartition.IsContiguousInterval (I v) := fun v ↦ by
    fin_cases v <;> exact Finpartition.isContiguousInterval_Icc (by omega) (by omega)
  have hrepr : IsIntervalRepr G (fun v ↦ (I v : Set ℕ)) :=
    contiguousIntervalGraph_isIntervalRepr hI
  have hconv : ∀ v, @IsBetweenConvex ℕ (betweennessOfLinearOrder ℕ) (I v : Set ℕ) :=
    isIntervalRepr_isBetweenConvex hrepr
  have h2_mem : ∀ v ∈ ({0, 1, 2} : Finset (Fin 4)), 2 ∈ I v := by
    intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl <;>
      simp [I, contiguousFourIntervals_zero, contiguousFourIntervals_one,
        contiguousFourIntervals_two]
  have hcl : G.IsClique (({0, 1, 2} : Finset (Fin 4)) : Set (Fin 4)) := by
    intro u hu v hv hne
    rw [Finset.mem_coe] at hu hv
    exact contiguousIntervalGraph_adj.mpr
      ⟨hne, 2, Finset.mem_inter.mpr ⟨h2_mem u hu, h2_mem v hv⟩⟩
  have hinter : (⋂ v ∈ ({0, 1, 2} : Finset (Fin 4)), (I v : Set ℕ)) = ({2} : Set ℕ) := by
    ext x
    simp only [Set.mem_iInter, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton,
      forall_eq_or_imp, forall_eq, Finset.mem_Icc, Set.mem_singleton_iff, I,
      contiguousFourIntervals_zero, contiguousFourIntervals_one, contiguousFourIntervals_two]
    omega
  have hno03 : ¬ G.Adj 0 3 := by
    rw [contiguousIntervalGraph_adj]
    rintro ⟨_, k, hk⟩
    simp only [Finset.mem_inter, I, contiguousFourIntervals_zero,
      contiguousFourIntervals_three, Finset.mem_Icc] at hk
    omega
  have hind_ge : 2 ≤ G.indepNum := by
    have hind03 : G.IsIndepSet (({0, 3} : Finset (Fin 4)) : Set (Fin 4)) := by
      intro u hu v hv hne
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hu hv
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
      · exact (hne rfl).elim
      · exact hno03
      · exact fun hadj ↦ hno03 hadj.symm
      · exact (hne rfl).elim
    simpa using hind03.card_le_indepNum
  have hind_le : G.indepNum ≤ 2 := by
    let P : Finpartition (Finset.univ : Finset (Fin 4)) :=
      { parts := {{0, 1}, {2, 3}}
        supIndep := by
          rw [Finset.supIndep_iff_pairwiseDisjoint]
          intro A hA B hB hAB
          simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hA hB
          rcases hA with rfl | rfl <;> rcases hB with rfl | rfl
          · exact (hAB rfl).elim
          · decide
          · decide
          · exact (hAB rfl).elim
        sup_parts := by decide
        bot_notMem := by decide }
    have hP_cl : ∀ A ∈ P.parts, G.IsClique (A : Set (Fin 4)) := by
      intro A hA u hu v hv hne
      simp only [P, Finset.mem_insert, Finset.mem_singleton] at hA
      rcases hA with rfl | rfl
      · simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hu hv
        have h2u : 2 ∈ I u := by
          rcases hu with rfl | rfl <;>
            simp [I, contiguousFourIntervals_zero, contiguousFourIntervals_one]
        have h2v : 2 ∈ I v := by
          rcases hv with rfl | rfl <;>
            simp [I, contiguousFourIntervals_zero, contiguousFourIntervals_one]
        exact contiguousIntervalGraph_adj.mpr ⟨hne, 2, Finset.mem_inter.mpr ⟨h2u, h2v⟩⟩
      · simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hu hv
        have h3u : 3 ∈ I u := by
          rcases hu with rfl | rfl <;>
            simp [I, contiguousFourIntervals_two, contiguousFourIntervals_three]
        have h3v : 3 ∈ I v := by
          rcases hv with rfl | rfl <;>
            simp [I, contiguousFourIntervals_two, contiguousFourIntervals_three]
        exact contiguousIntervalGraph_adj.mpr ⟨hne, 3, Finset.mem_inter.mpr ⟨h3u, h3v⟩⟩
    have hP_card : #P.parts = 2 := by decide
    exact hP_card ▸ indepNum_le_card_parts_of_clique_finpartition P hP_cl
  have hcl_ge : 3 ≤ G.cliqueNum := by
    simpa using hcl.card_le_cliqueNum
  have hcl_le : G.cliqueNum ≤ 3 := by
    have hle4 : G.cliqueNum ≤ Nat.card (Fin 4) := G.cliqueNum_le_natCard
    have hne4 : G.cliqueNum ≠ Nat.card (Fin 4) := by
      intro heq
      have htop : G = ⊤ := G.cliqueNum_eq_natCard.mp heq
      exact hno03 (htop ▸ (by decide : (⊤ : SimpleGraph (Fin 4)).Adj 0 3))
    simp only [Nat.card_eq_fintype_card, Fintype.card_fin] at hle4 hne4
    omega
  exact ⟨hI, hrepr, hconv, hcl, hinter, le_antisymm hind_le hind_ge,
    le_antisymm hcl_le hcl_ge, intervalPrecedenceDigraph_isTransitiveOrientationOf_compl hrepr⟩

/-- Negative witnesses: `{1, 3} : Finset ℕ` fails `OrdConnected`, `IsBetweenConvex` (since
`between 1 2 3` holds while `2 ∉ {1, 3}`), and `IsContiguousInterval`, while `cycleGraph 4` is a
comparability graph admitting no interval representation. -/
theorem not_ordConnected_pair_and_cycleGraph_four.{u} :
    (@between ℕ (betweennessOfLinearOrder ℕ) 1 2 3 ∧ (2 : ℕ) ∉ ({1, 3} : Finset ℕ)) ∧
      ¬ (({1, 3} : Finset ℕ) : Set ℕ).OrdConnected ∧
      ¬ @IsBetweenConvex ℕ (betweennessOfLinearOrder ℕ) (({1, 3} : Finset ℕ) : Set ℕ) ∧
      ¬ Finpartition.IsContiguousInterval ({1, 3} : Finset ℕ) ∧
      (SimpleGraph.cycleGraph 4).IsComparabilityGraph ∧
      ¬ ∃ (α : Type u) (_ : LinearOrder α) (I : Fin 4 → Set α),
        IsIntervalRepr (SimpleGraph.cycleGraph 4) I := by
  have hbtw : @between ℕ (betweennessOfLinearOrder ℕ) 1 2 3 := by
    rw [betweennessOfLinearOrder_between_iff]
    exact Or.inl ⟨by omega, by omega⟩
  have hnot2 : (2 : ℕ) ∉ ({1, 3} : Finset ℕ) := by decide
  have hnot_conv :
      ¬ @IsBetweenConvex ℕ (betweennessOfLinearOrder ℕ) (({1, 3} : Finset ℕ) : Set ℕ) := by
    let _ := betweennessOfLinearOrder ℕ
    intro h
    rw [isBetweenConvex_iff] at h
    have hmem : (2 : ℕ) ∈ (({1, 3} : Finset ℕ) : Set ℕ) :=
      h (by simp) (by simp) hbtw
    exact hnot2 (Finset.mem_coe.mp hmem)
  have hnot_ord : ¬ (({1, 3} : Finset ℕ) : Set ℕ).OrdConnected := by
    rwa [ordConnected_iff_isBetweenConvex]
  have hnot_contig : ¬ Finpartition.IsContiguousInterval ({1, 3} : Finset ℕ) := by
    intro h
    rcases Finpartition.isContiguousInterval_iff.mp h with ⟨a, b, _, _, heq⟩
    have h1 := Finset.mem_Icc.mp (heq ▸ (by simp : (1 : ℕ) ∈ ({1, 3} : Finset ℕ)))
    have h3 := Finset.mem_Icc.mp (heq ▸ (by simp : (3 : ℕ) ∈ ({1, 3} : Finset ℕ)))
    have h2 : (2 : ℕ) ∈ ({1, 3} : Finset ℕ) :=
      heq.symm ▸ Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    exact hnot2 h2
  have hcomp : (SimpleGraph.cycleGraph 4).IsComparabilityGraph := by
    rw [SimpleGraph.isComparabilityGraph_iff]
    let D : Digraph (Fin 4) :=
      ⟨fun u v ↦ (u = 0 ∧ v = 1) ∨ (u = 2 ∧ v = 1) ∨ (u = 2 ∧ v = 3) ∨ (u = 0 ∧ v = 3)⟩
    refine ⟨D, ?_⟩
    rw [Digraph.isTransitiveOrientationOf_iff, Digraph.isOrientationOf_iff]
    refine ⟨⟨fun u v huv hvu ↦ ?_, ?_⟩, fun u v w huv hvw ↦ ?_⟩
    · have hu0 : u = 0 ∨ u = 2 := by
        rcases huv with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp
      have hu1 : u = 1 ∨ u = 3 := by
        rcases hvu with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp
      rcases hu0 with rfl | rfl <;> rcases hu1 with h | h <;> cases h
    · ext u v
      simp only [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj, D,
        SimpleGraph.cycleGraph_adj]
      fin_cases u <;> fin_cases v <;> decide
    · have hv1 : v = 1 ∨ v = 3 := by
        rcases huv with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp
      have hv0 : v = 0 ∨ v = 2 := by
        rcases hvw with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp
      rcases hv1 with rfl | rfl <;> rcases hv0 with h | h <;> cases h
  exact ⟨⟨hbtw, hnot2⟩, hnot_ord, hnot_conv, hnot_contig, hcomp,
    not_exists_isIntervalRepr_cycleGraph_four.{u}⟩

end Witnesses

end PaperLib.Combinatorics.IntervalGraph
