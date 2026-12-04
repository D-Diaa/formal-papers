/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.BoardTiling.Basic
public import PaperLib.Combinatorics.SimpleGraph.IntervalGraph.Betweenness
public import PaperLib.Combinatorics.SimpleGraph.CliqueCover

import PaperLib.Combinatorics.SimpleGraph.IntervalGraph.Sweepline
import PaperLib.Combinatorics.SimpleGraph.Chordal.Perfection
import PaperLib.Combinatorics.SimpleGraph.Kneser
import Mathlib.Basic.Real.Basic
import Mathlib.Data.ENat.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Erase
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Nat.Cast.Order.Basic
import Mathlib.Data.Nat.Cast.Order.Ring
import Mathlib.Data.Set.Pairwise.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Order.SupIndep

/-!
# Contiguous Positive-Integer Interval Graphs and Partition Independence Duality

This module studies intersection graphs of contiguous positive-integer intervals
(`Finpartition.IsContiguousInterval`, `Finpartition.IsBoardTiling`) and their independence-number /
clique-cover duality under standard Lean axioms:

1. **Contiguous-interval intersection graphs**: `contiguousIntervalGraph`, its decidable adjacency
   instance, embeddings/isomorphisms (`contiguousIntervalGraphEmbedding`,
   `contiguousIntervalGraphIso`), identification with `closedIntervalGraph` on `Finset.Icc`, real
   closed-interval realization, chordality, Berge perfection, and the Helly-contiguity theorems
   `contiguousInterval_toIntervalRepr_clique` and
   `contiguousInterval_Icc_toIntervalRepr_clique`.
2. **Pairwise-disjoint partition independence and clique-cover duality**:
   `isIndepSet_iff_pairwise_disjoint_of_isIntervalRepr`,
   `card_le_indepNum_of_pairwise_disjoint_intervalRepr`, `card_parts_le_indepNum_of_boardTiling`,
   `card_parts_le_indepNum_of_isBoardTiling_contiguous`,
   `contiguousIntervalGraph_finpartition_eq_bot`, `indepNum_contiguousIntervalGraph_finpartition`,
   `isCliqueCoverable_of_clique_finpartition`, `indepNum_le_card_parts_of_clique_finpartition`,
   `indepNum_contiguousIntervalGraph_eq_cliqueCoverNumber`, and
   `exists_clique_finpartition_card_eq_indepNum_of_contiguousInterval`.

## Main definitions

* `PaperLib.Combinatorics.IntervalGraph.contiguousIntervalGraph`,
  `PaperLib.Combinatorics.IntervalGraph.contiguousIntervalGraphEmbedding`,
  `PaperLib.Combinatorics.IntervalGraph.contiguousIntervalGraphIso`.

## Main results

* `PaperLib.Combinatorics.IntervalGraph.contiguousIntervalGraph_def`,
  `PaperLib.Combinatorics.IntervalGraph.contiguousIntervalGraph_adj`,
  `PaperLib.Combinatorics.IntervalGraph.contiguousIntervalGraphEmbedding_apply`,
  `PaperLib.Combinatorics.IntervalGraph.contiguousIntervalGraph_induce`,
  `PaperLib.Combinatorics.IntervalGraph.contiguousIntervalGraphIso_apply`,
  `PaperLib.Combinatorics.IntervalGraph.contiguousIntervalGraph_Icc_eq_closedIntervalGraph`,
  `PaperLib.Combinatorics.IntervalGraph.contiguousIntervalGraph_isIntervalRepr`,
  `PaperLib.Combinatorics.IntervalGraph.contiguousIntervalGraph_isClosedIntervalRepr_real`,
  `PaperLib.Combinatorics.IntervalGraph.contiguousIntervalGraph_isIntervalGraph`,
  `PaperLib.Combinatorics.IntervalGraph.contiguousIntervalGraph_isChordal`,
  `PaperLib.Combinatorics.IntervalGraph.contiguousIntervalGraph_isPerfect`,
  `PaperLib.Combinatorics.IntervalGraph.contiguousInterval_toIntervalRepr_clique`,
  `PaperLib.Combinatorics.IntervalGraph.contiguousInterval_Icc_toIntervalRepr_clique`.
* `PaperLib.Combinatorics.IntervalGraph.isIndepSet_iff_pairwise_disjoint_of_isIntervalRepr`,
  `PaperLib.Combinatorics.IntervalGraph.isIndepSet_of_pairwise_disjoint_intervalRepr`,
  `PaperLib.Combinatorics.IntervalGraph.card_le_indepNum_of_pairwise_disjoint_intervalRepr`,
  `PaperLib.Combinatorics.IntervalGraph.card_parts_le_indepNum_of_boardTiling`,
  `PaperLib.Combinatorics.IntervalGraph.card_parts_le_indepNum_of_isBoardTiling_contiguous`,
  `PaperLib.Combinatorics.IntervalGraph.contiguousIntervalGraph_finpartition_eq_bot`,
  `PaperLib.Combinatorics.IntervalGraph.indepNum_contiguousIntervalGraph_finpartition`,
  `PaperLib.Combinatorics.IntervalGraph.isCliqueCoverable_of_clique_finpartition`,
  `PaperLib.Combinatorics.IntervalGraph.indepNum_le_card_parts_of_clique_finpartition`,
  `PaperLib.Combinatorics.IntervalGraph.indepNum_contiguousIntervalGraph_eq_cliqueCoverNumber`,
  and `exists_clique_finpartition_card_eq_indepNum_of_contiguousInterval`.

## References

* T. Gallai, *Transitiv orientierbare Graphen*, Acta Math. Acad. Sci. Hungar. **18** (1967), 25–66.
* M. C. Golumbic, *Algorithmic Graph Theory and Perfect Graphs*, 2nd ed., Annals of Discrete
  Mathematics **57**, Elsevier, 2004, Chapters 4 and 8.

## Tags

interval graph, contiguous interval, board tiling, independence number, clique cover, perfect graph
-/

public section

namespace PaperLib.Combinatorics.IntervalGraph

open scoped Finset
open PaperLib.SimpleGraph (IsCliqueCoverable isCliqueCoverable_iff cliqueCoverNumber
  cliqueCoverNumber_le_iff_isCliqueCoverable isCliqueCoverable_iff_exists_isCliquePartition)

/-! ### 1. Contiguous Positive-Integer Intervals and Intersection Graphs -/

section ContiguousIntervals

variable {V W : Type*}

/-- The intersection graph on `V` associated to a family of finite sets `I : V → Finset ℕ`:
distinct vertices `u ≠ v` are adjacent iff `I u` and `I v` intersect. -/
def contiguousIntervalGraph (I : V → Finset ℕ) : SimpleGraph V where
  Adj u v := u ≠ v ∧ (I u ∩ I v).Nonempty
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, by rwa [Finset.inter_comm]⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

/-- Definitional expansion of `contiguousIntervalGraph`. -/
theorem contiguousIntervalGraph_def (I : V → Finset ℕ) :
    contiguousIntervalGraph I =
      { Adj := fun u v ↦ u ≠ v ∧ (I u ∩ I v).Nonempty
        symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, by rwa [Finset.inter_comm]⟩⟩
        loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩ } := by
  unfold contiguousIntervalGraph
  rfl

/-- Adjacency characterization for `contiguousIntervalGraph`. -/
@[simp, grind =]
theorem contiguousIntervalGraph_adj {I : V → Finset ℕ} {u v : V} :
    (contiguousIntervalGraph I).Adj u v ↔ u ≠ v ∧ (I u ∩ I v).Nonempty := by
  unfold contiguousIntervalGraph
  rfl

/-- Decidable adjacency for `contiguousIntervalGraph` when `[DecidableEq V]`. -/
instance instDecidableRelContiguousIntervalGraph [DecidableEq V] (I : V → Finset ℕ) :
    DecidableRel (contiguousIntervalGraph I).Adj := fun u v ↦
  decidable_of_iff (u ≠ v ∧ (I u ∩ I v).Nonempty) contiguousIntervalGraph_adj.symm

/-- Pulling back a `Finset ℕ` family along an injection `f : W ↪ V` induces a graph embedding into
`contiguousIntervalGraph I`. -/
def contiguousIntervalGraphEmbedding (I : V → Finset ℕ) (f : W ↪ V) :
    contiguousIntervalGraph (I ∘ f) ↪g contiguousIntervalGraph I where
  toEmbedding := f
  map_rel_iff' {u v} := by
    simp only [contiguousIntervalGraph_adj, Function.comp_apply, f.injective.ne_iff]

/-- Application lemma for `contiguousIntervalGraphEmbedding`. -/
@[simp, grind =]
theorem contiguousIntervalGraphEmbedding_apply (I : V → Finset ℕ) (f : W ↪ V) (w : W) :
    contiguousIntervalGraphEmbedding I f w = f w := by
  unfold contiguousIntervalGraphEmbedding
  rfl

/-- Restricting `contiguousIntervalGraph I` to `S : Set V` agrees with `contiguousIntervalGraph`
on `S`. -/
theorem contiguousIntervalGraph_induce (I : V → Finset ℕ) (S : Set V) :
    (contiguousIntervalGraph I).induce S = contiguousIntervalGraph (fun v : S ↦ I v.1) := by
  ext ⟨u, hu⟩ ⟨v, hv⟩
  simp [Subtype.ext_iff]

/-- Pulling back along a vertex bijection `e : W ≃ V` gives a graph isomorphism. -/
def contiguousIntervalGraphIso (I : V → Finset ℕ) (e : W ≃ V) :
    contiguousIntervalGraph (I ∘ e) ≃g contiguousIntervalGraph I where
  toEquiv := e
  map_rel_iff' {u v} := by
    simp only [contiguousIntervalGraph_adj, Function.comp_apply, e.injective.ne_iff]

/-- Application lemma for `contiguousIntervalGraphIso`. -/
@[simp, grind =]
theorem contiguousIntervalGraphIso_apply (I : V → Finset ℕ) (e : W ≃ V) (w : W) :
    contiguousIntervalGraphIso I e w = e w := by
  unfold contiguousIntervalGraphIso
  rfl

/-- On closed integer intervals `Finset.Icc (a v) (b v)`, `contiguousIntervalGraph` equals
`closedIntervalGraph a b`. -/
theorem contiguousIntervalGraph_Icc_eq_closedIntervalGraph (a b : V → ℕ) :
    contiguousIntervalGraph (fun v ↦ Finset.Icc (a v) (b v)) =
      closedIntervalGraph a b := by
  ext u v
  simp only [contiguousIntervalGraph_adj, closedIntervalGraph_adj,
    ← Finset.coe_nonempty, Finset.coe_inter, Finset.coe_Icc]

/-- If every `I v` is a contiguous positive-integer interval, then `v ↦ (I v : Set ℕ)` is an
order-connected interval representation of `contiguousIntervalGraph I` in `ℕ`. -/
theorem contiguousIntervalGraph_isIntervalRepr {I : V → Finset ℕ}
    (hI : ∀ v, Finpartition.IsContiguousInterval (I v)) :
    IsIntervalRepr (contiguousIntervalGraph I) (fun v ↦ (I v : Set ℕ)) := by
  refine ⟨fun v ↦ ?_, fun u v hne ↦ ?_⟩
  · rcases Finpartition.isContiguousInterval_iff.mp (hI v) with ⟨a, b, _, hab, heq⟩
    dsimp only
    rw [heq, Finset.coe_Icc]
    exact ⟨Set.nonempty_Icc.mpr hab, Set.ordConnected_Icc⟩
  · simp [contiguousIntervalGraph_adj, hne, ← Finset.coe_nonempty]

/-- Lifting each contiguous interval `I v` to the closed real interval
`Set.Icc ((I v).min' _ : ℝ) ((I v).max' _ : ℝ)` yields a closed real-interval representation of
`contiguousIntervalGraph I`. -/
theorem contiguousIntervalGraph_isClosedIntervalRepr_real {I : V → Finset ℕ}
    (hI : ∀ v, Finpartition.IsContiguousInterval (I v)) :
    IsClosedIntervalRepr (contiguousIntervalGraph I)
      (fun v ↦ ((I v).min' (hI v).nonempty : ℝ))
      (fun v ↦ ((I v).max' (hI v).nonempty : ℝ)) := by
  rw [isClosedIntervalRepr_iff_max_le_min]
  refine ⟨fun v ↦ Nat.cast_le.mpr (Finset.min'_le_max' (I v) (hI v).nonempty), fun u v hne ↦ ?_⟩
  rw [contiguousIntervalGraph_adj, and_iff_right hne]
  have hu := (hI u).eq_Icc_min'_max'
  have hv := (hI v).eq_Icc_min'_max'
  constructor
  · rintro ⟨k, hk⟩
    rw [Finset.mem_inter, hu, hv, Finset.mem_Icc, Finset.mem_Icc] at hk
    have hmin : max ((I u).min' (hI u).nonempty) ((I v).min' (hI v).nonempty) ≤
        min ((I u).max' (hI u).nonempty) ((I v).max' (hI v).nonempty) := by omega
    have hcast :
        ((max ((I u).min' (hI u).nonempty) ((I v).min' (hI v).nonempty) : ℕ) : ℝ) ≤
        ((min ((I u).max' (hI u).nonempty) ((I v).max' (hI v).nonempty) : ℕ) : ℝ) :=
      Nat.cast_le.mpr hmin
    simpa only [Nat.cast_max, Nat.cast_min] using hcast
  · intro hreal
    have hle1 : ((I u).min' (hI u).nonempty : ℝ) ≤ ((I v).max' (hI v).nonempty : ℝ) :=
      (le_max_left _ _).trans (hreal.trans (min_le_right _ _))
    have hle2 : ((I v).min' (hI v).nonempty : ℝ) ≤ ((I u).max' (hI u).nonempty : ℝ) :=
      (le_max_right _ _).trans (hreal.trans (min_le_left _ _))
    have hu_le_v : (I u).min' (hI u).nonempty ≤ (I v).max' (hI v).nonempty :=
      Nat.cast_le.mp hle1
    have hv_le_u : (I v).min' (hI v).nonempty ≤ (I u).max' (hI u).nonempty :=
      Nat.cast_le.mp hle2
    have hu_mm := Finset.min'_le_max' (I u) (hI u).nonempty
    have hv_mm := Finset.min'_le_max' (I v) (hI v).nonempty
    let k := max ((I u).min' (hI u).nonempty) ((I v).min' (hI v).nonempty)
    refine ⟨k, Finset.mem_inter.mpr ⟨?_, ?_⟩⟩
    · rw [hu, Finset.mem_Icc]
      exact ⟨le_max_left _ _, max_le hu_mm hv_le_u⟩
    · rw [hv, Finset.mem_Icc]
      exact ⟨le_max_right _ _, max_le hu_le_v hv_mm⟩

/-- Every intersection graph of contiguous positive-integer intervals is a real interval graph. -/
theorem contiguousIntervalGraph_isIntervalGraph {I : V → Finset ℕ}
    (hI : ∀ v, Finpartition.IsContiguousInterval (I v)) :
    IsIntervalGraph (contiguousIntervalGraph I) :=
  (contiguousIntervalGraph_isClosedIntervalRepr_real hI).isIntervalGraph

/-- Every intersection graph of contiguous positive-integer intervals is chordal. -/
theorem contiguousIntervalGraph_isChordal {I : V → Finset ℕ}
    (hI : ∀ v, Finpartition.IsContiguousInterval (I v)) :
    (contiguousIntervalGraph I).IsChordal :=
  (contiguousIntervalGraph_isIntervalRepr hI).isChordal

/-- Every intersection graph of contiguous positive-integer intervals is Berge-perfect. -/
theorem contiguousIntervalGraph_isPerfect {I : V → Finset ℕ}
    (hI : ∀ v, Finpartition.IsContiguousInterval (I v)) :
    (contiguousIntervalGraph I).IsPerfect :=
  (contiguousIntervalGraph_isIntervalGraph hI).isPerfect

/-- **Contiguous Interval Helly-Clique Theorem**: if every `I v` is a contiguous positive-integer
interval and `s` is a nonempty finite clique of `contiguousIntervalGraph I`, then
`v ↦ (I v : Set ℕ)` is an interval representation of `contiguousIntervalGraph I` and the common
intersection `⋂ v ∈ s, (I v : Set ℕ)` is a contiguous positive-integer interval `Finset.Icc a b`
(`1 ≤ a ≤ b`). -/
theorem contiguousInterval_toIntervalRepr_clique {I : V → Finset ℕ}
    (hI : ∀ v, Finpartition.IsContiguousInterval (I v)) {s : Finset V} (hs : s.Nonempty)
    (hcl : (contiguousIntervalGraph I).IsClique (s : Set V)) :
    IsIntervalRepr (contiguousIntervalGraph I) (fun v ↦ (I v : Set ℕ)) ∧
      ∃ a b : ℕ, 1 ≤ a ∧ a ≤ b ∧
        (⋂ v ∈ s, (I v : Set ℕ)) = (Finset.Icc a b : Set ℕ) ∧
        Finpartition.IsContiguousInterval (Finset.Icc a b) := by
  have hrepr := contiguousIntervalGraph_isIntervalRepr hI
  let l : V → ℕ := fun v ↦ (I v).min' (hI v).nonempty
  let r : V → ℕ := fun v ↦ (I v).max' (hI v).nonempty
  have heq_set : (⋂ v ∈ s, (I v : Set ℕ)) = Set.Icc (s.sup' hs l) (s.inf' hs r) := by
    have hrewrite : (⋂ v ∈ s, (I v : Set ℕ)) = ⋂ v ∈ s, Set.Icc (l v) (r v) := by
      refine Set.iInter₂_congr fun v _ ↦ ?_
      rw [← Finset.coe_Icc, ← (hI v).eq_Icc_min'_max']
    rw [hrewrite, isClosedIntervalRepr_biInter_eq_Icc hs]
  obtain ⟨hne, -⟩ := isIntervalRepr_betweenness_helly_inter hrepr hs hcl
  have hle : s.sup' hs l ≤ s.inf' hs r := by
    rw [heq_set, Set.nonempty_Icc] at hne
    exact hne
  have ⟨v₀, hv₀⟩ := hs
  have ha : 1 ≤ s.sup' hs l :=
    le_trans ((hI v₀).one_le_of_mem (Finset.min'_mem (I v₀) (hI v₀).nonempty))
      (Finset.le_sup' l hv₀)
  refine ⟨hrepr, s.sup' hs l, s.inf' hs r, ha, hle, ?_,
    Finpartition.isContiguousInterval_Icc ha hle⟩
  rw [heq_set, Finset.coe_Icc]

/-- Explicit `Finset.Icc (a v) (b v)` specialization of `contiguousInterval_toIntervalRepr_clique`,
parameterized by `Finpartition.isContiguousInterval_Icc` for `1 ≤ a v ≤ b v`. -/
theorem contiguousInterval_Icc_toIntervalRepr_clique {a b : V → ℕ} (ha : ∀ v, 1 ≤ a v)
    (hab : ∀ v, a v ≤ b v) {s : Finset V} (hs : s.Nonempty)
    (hcl : (contiguousIntervalGraph (fun v ↦ Finset.Icc (a v) (b v))).IsClique (s : Set V)) :
    IsIntervalRepr (contiguousIntervalGraph (fun v ↦ Finset.Icc (a v) (b v)))
        (fun v ↦ (Finset.Icc (a v) (b v) : Set ℕ)) ∧
      (⋂ v ∈ s, (Finset.Icc (a v) (b v) : Set ℕ)) =
        (Finset.Icc (s.sup' hs a) (s.inf' hs b) : Set ℕ) ∧
      s.sup' hs a ≤ s.inf' hs b ∧
      1 ≤ s.sup' hs a ∧
      Finpartition.IsContiguousInterval (Finset.Icc (s.sup' hs a) (s.inf' hs b)) := by
  have hI : ∀ v, Finpartition.IsContiguousInterval (Finset.Icc (a v) (b v)) :=
    fun v ↦ Finpartition.isContiguousInterval_Icc (ha v) (hab v)
  have hrepr := contiguousIntervalGraph_isIntervalRepr hI
  have heq : (⋂ v ∈ s, (Finset.Icc (a v) (b v) : Set ℕ)) =
      (Finset.Icc (s.sup' hs a) (s.inf' hs b) : Set ℕ) := by
    have hset : (⋂ v ∈ s, (Finset.Icc (a v) (b v) : Set ℕ)) =
        ⋂ v ∈ s, Set.Icc (a v) (b v) :=
      Set.iInter₂_congr fun v _ ↦ Finset.coe_Icc (a v) (b v)
    rw [hset, isClosedIntervalRepr_biInter_eq_Icc hs, Finset.coe_Icc]
  obtain ⟨hne, -⟩ := isIntervalRepr_betweenness_helly_inter hrepr hs hcl
  have hle : s.sup' hs a ≤ s.inf' hs b := by
    rw [heq, Finset.coe_Icc, Set.nonempty_Icc] at hne
    exact hne
  have ⟨v₀, hv₀⟩ := hs
  have h1 : 1 ≤ s.sup' hs a := le_trans (ha v₀) (Finset.le_sup' a hv₀)
  exact ⟨hrepr, heq, hle, h1, Finpartition.isContiguousInterval_Icc h1 hle⟩

end ContiguousIntervals

/-! ### 2. Pairwise-Disjoint Partition Independence Numbers and Clique Covers -/

section PartitionIndependence

variable {V α : Type*}

/-- Under an interval representation `IsIntervalRepr G I`, a vertex subset `S` is an independent
set of `G` if and only if the family `I` is pairwise disjoint on `S`. -/
theorem isIndepSet_iff_pairwise_disjoint_of_isIntervalRepr [LinearOrder α]
    {G : SimpleGraph V} {I : V → Set α} (hI : IsIntervalRepr G I) (S : Set V) :
    G.IsIndepSet S ↔ S.Pairwise (fun u v ↦ Disjoint (I u) (I v)) := by
  rw [SimpleGraph.isIndepSet_iff]
  refine ⟨fun h u hu v hv huv ↦ ?_, fun h u hu v hv huv ↦ ?_⟩
  · dsimp only
    rw [Set.disjoint_iff_inter_eq_empty, ← Set.not_nonempty_iff_eq_empty]
    exact mt (hI.adj_iff huv).mpr (h hu hv huv)
  · dsimp only
    rw [hI.adj_iff huv, Set.not_nonempty_iff_eq_empty, ← Set.disjoint_iff_inter_eq_empty]
    exact h hu hv huv

/-- Pairwise disjointness of `I` on `S` under `IsIntervalRepr G I` implies `G.IsIndepSet S`. -/
theorem isIndepSet_of_pairwise_disjoint_intervalRepr [LinearOrder α] {G : SimpleGraph V}
    {I : V → Set α} (hI : IsIntervalRepr G I) {S : Set V}
    (hdisj : S.Pairwise (fun u v ↦ Disjoint (I u) (I v))) :
    G.IsIndepSet S :=
  (isIndepSet_iff_pairwise_disjoint_of_isIntervalRepr hI S).mpr hdisj

/-- Any finite pairwise-disjoint subcollection of intervals in `IsIntervalRepr G I` gives a
lower bound `s.card ≤ G.indepNum`. -/
theorem card_le_indepNum_of_pairwise_disjoint_intervalRepr [Finite V] [LinearOrder α]
    {G : SimpleGraph V} {I : V → Set α} (hI : IsIntervalRepr G I) {s : Finset V}
    (hdisj : (s : Set V).Pairwise (fun u v ↦ Disjoint (I u) (I v))) :
    s.card ≤ G.indepNum :=
  (isIndepSet_of_pairwise_disjoint_intervalRepr hI hdisj).card_le_indepNum

/-- A realized `Finpartition (Finset.Icc 1 n)` whose parts contain nonempty represented intervals
`I (f A) ⊆ A.1` yields an independent set `Set.range f` of size `#T.parts ≤ G.indepNum`. -/
theorem card_parts_le_indepNum_of_boardTiling [Finite V] {n : ℕ}
    (T : Finpartition (Finset.Icc 1 n)) {G : SimpleGraph V} {I : V → Set ℕ}
    (hI : IsIntervalRepr G I) {f : T.parts → V} (hreal : ∀ A : T.parts, I (f A) ⊆ (A.1 : Set ℕ)) :
    G.IsIndepSet (Set.range f) ∧ #T.parts ≤ G.indepNum := by
  classical
  have hf_inj : Function.Injective f := by
    intro A B hAB
    obtain ⟨x, hxA⟩ := hI.nonempty (f A)
    have hxB : x ∈ I (f B) := hAB ▸ hxA
    have hmemA : x ∈ A.1 := hreal A hxA
    have hmemB : x ∈ B.1 := hreal B hxB
    exact Subtype.ext (T.eq_of_mem_parts A.2 B.2 hmemA hmemB)
  have hdisj_parts : (Set.univ : Set T.parts).PairwiseDisjoint (fun A ↦ (A.1 : Set ℕ)) := by
    intro A _ B _ hAB
    have hne : A.1 ≠ B.1 := fun h ↦ hAB (Subtype.ext h)
    exact Finset.disjoint_coe.mpr (T.disjoint A.2 B.2 hne)
  have hdisj_range : (Set.range f).Pairwise (fun u v ↦ Disjoint (I u) (I v)) := by
    rintro _ ⟨A, rfl⟩ _ ⟨B, rfl⟩ hne
    have hAB : A ≠ B := fun h ↦ hne (congrArg f h)
    exact Set.disjoint_of_subset (hreal A) (hreal B) (hdisj_parts trivial trivial hAB)
  have hindep : G.IsIndepSet (Set.range f) :=
    isIndepSet_of_pairwise_disjoint_intervalRepr hI hdisj_range
  let S : Finset V := Finset.univ.image f
  have hS_coe : (S : Set V) = Set.range f := by
    ext v; simp [S]
  have hS_card : S.card = #T.parts := by
    rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_coe]
  have hle : S.card ≤ G.indepNum := (hS_coe ▸ hindep).card_le_indepNum
  exact ⟨hindep, hS_card ▸ hle⟩

/-- Specialized board-tiling realization over `contiguousIntervalGraph I` with `T.IsBoardTiling Λ`:
the realized parts form an independent set of size at most `indepNum`, with every realized part
cardinality lying in `Λ`. -/
theorem card_parts_le_indepNum_of_isBoardTiling_contiguous [Finite V] {n : ℕ} {Λ : Set ℕ}
    {T : Finpartition (Finset.Icc 1 n)} (hT : T.IsBoardTiling Λ) {I : V → Finset ℕ}
    (hI : ∀ v, Finpartition.IsContiguousInterval (I v)) {f : T.parts → V}
    (hreal : ∀ A : T.parts, I (f A) = A.1) :
    (contiguousIntervalGraph I).IsIndepSet (Set.range f) ∧
      #T.parts ≤ (contiguousIntervalGraph I).indepNum ∧
      ∀ A : T.parts, #(I (f A)) ∈ Λ := by
  have hrepr := contiguousIntervalGraph_isIntervalRepr hI
  have hsub : ∀ A : T.parts, (I (f A) : Set ℕ) ⊆ (A.1 : Set ℕ) :=
    fun A ↦ by rw [hreal A]
  obtain ⟨hind, hle⟩ := card_parts_le_indepNum_of_boardTiling T hrepr hsub
  exact ⟨hind, hle, fun A ↦ (hreal A) ▸ (Finpartition.isBoardTiling_iff.mp hT A.1 A.2).2⟩

/-- The contiguous-interval intersection graph on the parts of any `P : Finpartition s` is the
edgeless graph `⊥`. -/
theorem contiguousIntervalGraph_finpartition_eq_bot {s : Finset ℕ} (P : Finpartition s) :
    contiguousIntervalGraph (fun A : P.parts ↦ A.1) = ⊥ := by
  ext A B
  simp only [contiguousIntervalGraph_adj, SimpleGraph.bot_adj, iff_false, not_and]
  intro hAB ⟨x, hx⟩
  rw [Finset.mem_inter] at hx
  exact hAB (Subtype.ext (P.eq_of_mem_parts A.2 B.2 hx.1 hx.2))

/-- The independence number of `contiguousIntervalGraph (fun A : P.parts ↦ A.1)` for any
`P : Finpartition s` equals `#P.parts`. -/
theorem indepNum_contiguousIntervalGraph_finpartition {s : Finset ℕ} (P : Finpartition s) :
    (contiguousIntervalGraph (fun A : P.parts ↦ A.1)).indepNum = #P.parts := by
  rw [contiguousIntervalGraph_finpartition_eq_bot, SimpleGraph.indepNum_bot,
    Nat.card_eq_fintype_card, Fintype.card_coe]

/-- Any clique partition `P : Finpartition (Finset.univ : Finset V)` certifies that `G` is
`#P.parts`-clique-coverable (`IsCliqueCoverable G #P.parts`). -/
theorem isCliqueCoverable_of_clique_finpartition [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (P : Finpartition (Finset.univ : Finset V))
    (hcl : ∀ A ∈ P.parts, G.IsClique (A : Set V)) :
    IsCliqueCoverable G #P.parts := by
  rw [isCliqueCoverable_iff]
  let e : P.parts ≃ Fin #P.parts := Fintype.equivFinOfCardEq (Fintype.card_coe P.parts)
  refine ⟨SimpleGraph.Coloring.mk
    (fun v ↦ e ⟨P.part v, P.part_mem.mpr (Finset.mem_univ v)⟩) fun {u v} hcompl heq ↦ ?_⟩
  rw [SimpleGraph.compl_adj] at hcompl
  have hpart : P.part u = P.part v :=
    congrArg Subtype.val (e.injective heq)
  have hu : u ∈ P.part u := P.mem_part_self.mpr (Finset.mem_univ u)
  have hv : v ∈ P.part u := hpart ▸ P.mem_part_self.mpr (Finset.mem_univ v)
  exact hcompl.2 (hcl (P.part u) (P.part_mem.mpr (Finset.mem_univ u)) hu hv hcompl.1)

/-- For any clique partition `P : Finpartition (Finset.univ : Finset V)`, `G.indepNum ≤ #P.parts`.
-/
theorem indepNum_le_card_parts_of_clique_finpartition [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (P : Finpartition (Finset.univ : Finset V))
    (hcl : ∀ A ∈ P.parts, G.IsClique (A : Set V)) :
    G.indepNum ≤ #P.parts :=
  (isCliqueCoverable_of_clique_finpartition P hcl).indepNum_le

/-- For every finite family of contiguous positive-integer intervals `I : V → Finset ℕ`, the
independence number of `contiguousIntervalGraph I` equals its clique cover number
`((contiguousIntervalGraph I).indepNum : ℕ∞) = cliqueCoverNumber (contiguousIntervalGraph I)`. -/
theorem indepNum_contiguousIntervalGraph_eq_cliqueCoverNumber [Finite V] {I : V → Finset ℕ}
    (hI : ∀ v, Finpartition.IsContiguousInterval (I v)) :
    ((contiguousIntervalGraph I).indepNum : ℕ∞) =
      cliqueCoverNumber (contiguousIntervalGraph I) :=
  (contiguousIntervalGraph_isIntervalGraph hI).indepNum_eq_cliqueCoverNumber

/-- Every finite contiguous interval graph admits a clique `Finpartition (Finset.univ : Finset V)`
whose number of parts attains `(contiguousIntervalGraph I).indepNum`. -/
theorem exists_clique_finpartition_card_eq_indepNum_of_contiguousInterval [Fintype V]
    [DecidableEq V] {I : V → Finset ℕ} (hI : ∀ v, Finpartition.IsContiguousInterval (I v)) :
    ∃ P : Finpartition (Finset.univ : Finset V),
      (∀ A ∈ P.parts, (contiguousIntervalGraph I).IsClique (A : Set V)) ∧
      #P.parts = (contiguousIntervalGraph I).indepNum := by
  classical
  let G := contiguousIntervalGraph I
  have heq : (G.indepNum : ℕ∞) = cliqueCoverNumber G :=
    indepNum_contiguousIntervalGraph_eq_cliqueCoverNumber hI
  have hcov : IsCliqueCoverable G G.indepNum := by
    rw [← cliqueCoverNumber_le_iff_isCliqueCoverable, heq]
  obtain ⟨Q, hQ⟩ :=
    (isCliqueCoverable_iff_exists_isCliquePartition G G.indepNum).mp hcov
  let partOf : Fin G.indepNum → Finset V := fun i ↦ Finset.univ.filter (· ∈ Q i)
  let parts : Finset (Finset V) := (Finset.univ.image partOf).erase ∅
  have hmem_parts {A : Finset V} : A ∈ parts ↔ A.Nonempty ∧ ∃ i, partOf i = A := by
    simp only [parts, Finset.mem_erase, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.nonempty_iff_ne_empty, ne_eq]
  let P : Finpartition (Finset.univ : Finset V) :=
    { parts := parts
      supIndep := by
        rw [Finset.supIndep_iff_pairwiseDisjoint]
        intro A hA B hB hAB
        rcases hmem_parts.mp hA with ⟨_, i, rfl⟩
        rcases hmem_parts.mp hB with ⟨_, j, rfl⟩
        have hij : i ≠ j := fun h ↦ hAB (congrArg partOf h)
        change Disjoint (partOf i) (partOf j)
        rw [Finset.disjoint_left]
        intro v hvi hvj
        simp only [partOf, Finset.mem_filter, Finset.mem_univ, true_and] at hvi hvj
        exact Set.disjoint_left.mp (hQ.2.1 i j hij) hvi hvj
      sup_parts := by
        rw [Finset.sup_eq_biUnion]
        ext v
        simp only [Finset.mem_biUnion, id_eq, Finset.mem_univ, iff_true]
        have hv : v ∈ ⋃ i : Fin G.indepNum, Q i := hQ.2.2 ▸ Set.mem_univ v
        rcases Set.mem_iUnion.mp hv with ⟨i, hi⟩
        have hne : (partOf i).Nonempty :=
          ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hi⟩⟩
        exact ⟨partOf i, hmem_parts.mpr ⟨hne, i, rfl⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ v, hi⟩⟩
      bot_notMem := Finset.notMem_erase ∅ _ }
  have hcl : ∀ A ∈ P.parts, G.IsClique (A : Set V) := by
    intro A hA
    rcases hmem_parts.mp hA with ⟨_, i, rfl⟩
    intro u hu v hv huv
    simp only [Finset.mem_coe, partOf, Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
    exact hQ.1 i hu hv huv
  have hcard_le : #P.parts ≤ G.indepNum := by
    calc
      #P.parts ≤ #(Finset.univ.image partOf) := Finset.card_le_card (Finset.erase_subset _ _)
      _ ≤ #(Finset.univ : Finset (Fin G.indepNum)) := Finset.card_image_le
      _ = G.indepNum := Finset.card_fin G.indepNum
  have hcard_ge : G.indepNum ≤ #P.parts :=
    indepNum_le_card_parts_of_clique_finpartition P hcl
  exact ⟨P, hcl, le_antisymm hcard_le hcard_ge⟩

end PartitionIndependence

end PaperLib.Combinatorics.IntervalGraph
