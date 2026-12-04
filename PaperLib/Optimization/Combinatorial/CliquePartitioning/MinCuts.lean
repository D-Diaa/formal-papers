/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.Combinatorial.CliquePartitioning.Cuts

import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Non-Negative Cut Weights and Minimum Cuts on Weighted Simple Graphs

This module develops non-negative cut-weight properties, minimum-weight cuts, and
minimum-crossing-edge minimum-weight cuts on weighted undirected simple graphs `(G, w)` using
`SimpleGraph.cutWeight` and `SimpleGraph.IsGraphCut`. All results are proved unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Non-negative cut weights** (`SimpleGraph.HasNonnegCutWeights`): graphs in which every
  two-shore cut `(S, T)` satisfies `0 ≤ G.cutWeight w S T`, extending automatically to degenerate
  empty-shore bipartitions.
- **Minimum-weight and lexicographically minimal cuts** (`SimpleGraph.IsMinWeightCut`,
  `SimpleGraph.IsMinEdgeMinWeightCut`): cuts minimizing `G.cutWeight w`, and among those cuts,
  minimizing the crossing-edge cardinality `(G.interedgeSet S T).ncard`, with guaranteed finite
  attainment whenever `2 ≤ Nat.card V`.
- **Concrete `Fin 3` benchmark witnesses**: signed-weight graphs satisfying or violating
  `HasNonnegCutWeights`, and a strict tie-breaking witness for `IsMinEdgeMinWeightCut`.

## Main definitions

- `SimpleGraph.HasNonnegCutWeights`: predicate that every two-shore graph cut `(S, T)` of `G` has
  non-negative cut weight `0 ≤ G.cutWeight w S T`.
- `SimpleGraph.IsMinWeightCut`: predicate that `(S, T)` minimizes `G.cutWeight w` over all
  two-shore graph cuts of `G`.
- `SimpleGraph.IsMinEdgeMinWeightCut`: predicate that `(S, T)` is a minimum-weight cut minimizing
  the crossing-edge cardinality `(G.interedgeSet S T).ncard`.

## Main results

- `SimpleGraph.HasNonnegCutWeights.cutWeight_nonneg_of_disjoint_union_univ`: non-negativity of
  `G.cutWeight w S T` for every disjoint bipartition `S ∪ T = Set.univ`.
- `SimpleGraph.IsMinWeightCut.symm`, `SimpleGraph.IsMinEdgeMinWeightCut.symm`: shore symmetry for
  minimum-weight and minimum-crossing-edge minimum-weight cuts.
- `SimpleGraph.exists_isMinWeightCut`, `SimpleGraph.exists_isMinEdgeMinWeightCut`: existence of
  minimum-weight and minimum-crossing-edge minimum-weight cuts on finite graphs with
  `2 ≤ Nat.card V`.
- `SimpleGraph.exists_fin_three_hasNonnegCutWeights`,
  `SimpleGraph.exists_fin_three_not_hasNonnegCutWeights`,
  `SimpleGraph.exists_fin_three_isMinEdgeMinWeightCut_strict_min_ncard`: `Fin 3` separation and
  tie-breaking benchmarks.

## References

* M. Grötschel and Y. Wakabayashi, *A cutting plane algorithm for a clustering problem*,
  Math. Program. 45(1) (1989), 59–96, Section 2.
* [R. Diestel, *Graph Theory*][diestel2025], 6th ed., Springer, Graduate Texts in Mathematics,
  Vol. 173, 2025, Chapter 1, doi:10.1007/978-3-662-70107-2.

## Tags

simple graph, cut weight, minimum cut, clique partitioning, combinatorial optimization
-/

public section

namespace SimpleGraph

section MinCuts

variable {V : Type*}

/-- A weighted graph `(G, w)` has *non-negative cut weights* if every two-shore graph cut `(S, T)`
satisfies `0 ≤ G.cutWeight w S T`. -/
@[expose] def HasNonnegCutWeights (G : SimpleGraph V) (w : G.edgeSet → ℝ) : Prop :=
  ∀ ⦃S T : Set V⦄, IsGraphCut S T → 0 ≤ G.cutWeight w S T

/-- Definitional expansion of `SimpleGraph.HasNonnegCutWeights`. -/
lemma hasNonnegCutWeights_def (G : SimpleGraph V) (w : G.edgeSet → ℝ) :
    G.HasNonnegCutWeights w ↔ ∀ ⦃S T : Set V⦄, IsGraphCut S T → 0 ≤ G.cutWeight w S T :=
  Iff.rfl

/-- Unfolding equivalence for `SimpleGraph.HasNonnegCutWeights`. -/
@[simp, grind =]
theorem hasNonnegCutWeights_iff {G : SimpleGraph V} {w : G.edgeSet → ℝ} :
    G.HasNonnegCutWeights w ↔ ∀ ⦃S T : Set V⦄, IsGraphCut S T → 0 ≤ G.cutWeight w S T :=
  Iff.rfl

/-- Under `G.HasNonnegCutWeights w`, every disjoint bipartition `S ∪ T = Set.univ` (including
degenerate empty-shore bipartitions) has non-negative cut weight. -/
theorem HasNonnegCutWeights.cutWeight_nonneg_of_disjoint_union_univ {G : SimpleGraph V}
    {w : G.edgeSet → ℝ} (h : G.HasNonnegCutWeights w) {S T : Set V}
    (hdisj : Disjoint S T) (hunion : S ∪ T = Set.univ) :
    0 ≤ G.cutWeight w S T := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp
  · rcases T.eq_empty_or_nonempty with rfl | hT
    · simp
    · exact h ⟨hS, hT, hdisj, hunion⟩

/-- `(S, T)` is a *minimum-weight cut* of `(G, w)` if it is a two-shore graph cut minimizing
`G.cutWeight w` among all two-shore graph cuts. -/
@[expose] def IsMinWeightCut (G : SimpleGraph V) (w : G.edgeSet → ℝ) (S T : Set V) : Prop :=
  IsGraphCut S T ∧ ∀ ⦃S' T' : Set V⦄, IsGraphCut S' T' → G.cutWeight w S T ≤ G.cutWeight w S' T'

/-- Definitional expansion of `SimpleGraph.IsMinWeightCut`. -/
lemma isMinWeightCut_def (G : SimpleGraph V) (w : G.edgeSet → ℝ) (S T : Set V) :
    G.IsMinWeightCut w S T ↔
      IsGraphCut S T ∧
        ∀ ⦃S' T' : Set V⦄, IsGraphCut S' T' → G.cutWeight w S T ≤ G.cutWeight w S' T' :=
  Iff.rfl

/-- Unfolding equivalence for `SimpleGraph.IsMinWeightCut`. -/
@[simp, grind =]
theorem isMinWeightCut_iff {G : SimpleGraph V} {w : G.edgeSet → ℝ} {S T : Set V} :
    G.IsMinWeightCut w S T ↔
      IsGraphCut S T ∧
        ∀ ⦃S' T' : Set V⦄, IsGraphCut S' T' → G.cutWeight w S T ≤ G.cutWeight w S' T' :=
  Iff.rfl

/-- Swapping the two shores preserves `IsMinWeightCut`. -/
theorem IsMinWeightCut.symm {G : SimpleGraph V} {w : G.edgeSet → ℝ} {S T : Set V}
    (h : G.IsMinWeightCut w S T) : G.IsMinWeightCut w T S :=
  ⟨h.1.symm, fun _ _ h' ↦ G.cutWeight_comm w T S ▸ h.2 h'⟩

/-- `(S, T)` is a *minimum-crossing-edge minimum-weight cut* of `(G, w)` if it is a
minimum-weight cut that minimizes `(G.interedgeSet S T).ncard` among all minimum-weight cuts. -/
@[expose] def IsMinEdgeMinWeightCut (G : SimpleGraph V) (w : G.edgeSet → ℝ) (S T : Set V) : Prop :=
  G.IsMinWeightCut w S T ∧
    ∀ ⦃S' T' : Set V⦄,
      G.IsMinWeightCut w S' T' → (G.interedgeSet S T).ncard ≤ (G.interedgeSet S' T').ncard

/-- Definitional expansion of `SimpleGraph.IsMinEdgeMinWeightCut`. -/
lemma isMinEdgeMinWeightCut_def (G : SimpleGraph V) (w : G.edgeSet → ℝ) (S T : Set V) :
    G.IsMinEdgeMinWeightCut w S T ↔
      G.IsMinWeightCut w S T ∧
        ∀ ⦃S' T' : Set V⦄,
          G.IsMinWeightCut w S' T' → (G.interedgeSet S T).ncard ≤ (G.interedgeSet S' T').ncard :=
  Iff.rfl

/-- Unfolding equivalence for `SimpleGraph.IsMinEdgeMinWeightCut`. -/
@[simp, grind =]
theorem isMinEdgeMinWeightCut_iff {G : SimpleGraph V} {w : G.edgeSet → ℝ} {S T : Set V} :
    G.IsMinEdgeMinWeightCut w S T ↔
      G.IsMinWeightCut w S T ∧
        ∀ ⦃S' T' : Set V⦄,
          G.IsMinWeightCut w S' T' → (G.interedgeSet S T).ncard ≤ (G.interedgeSet S' T').ncard :=
  Iff.rfl

/-- Swapping the two shores preserves `IsMinEdgeMinWeightCut`. -/
theorem IsMinEdgeMinWeightCut.symm {G : SimpleGraph V} {w : G.edgeSet → ℝ} {S T : Set V}
    (h : G.IsMinEdgeMinWeightCut w S T) : G.IsMinEdgeMinWeightCut w T S :=
  ⟨h.1.symm, fun _ _ h' ↦ G.interedgeSet_comm T S ▸ h.2 h'⟩

/-- Every finite weighted graph with `2 ≤ Nat.card V` admits a minimum-weight cut. -/
theorem exists_isMinWeightCut [Finite V] (hcard : 2 ≤ Nat.card V) (G : SimpleGraph V)
    (w : G.edgeSet → ℝ) :
    ∃ S T : Set V, G.IsMinWeightCut w S T := by
  obtain ⟨S₀, T₀, h₀⟩ := exists_isGraphCut_iff.mpr hcard
  let C : Set (Set V × Set V) := {p | IsGraphCut p.1 p.2}
  obtain ⟨⟨S, T⟩, hST, hmin⟩ :=
    Set.exists_min_image C (fun p ↦ G.cutWeight w p.1 p.2) C.toFinite ⟨(S₀, T₀), h₀⟩
  exact ⟨S, T, hST, fun S' T' h' ↦ hmin (S', T') h'⟩

/-- Every finite weighted graph with `2 ≤ Nat.card V` admits a minimum-crossing-edge
minimum-weight cut. -/
theorem exists_isMinEdgeMinWeightCut [Finite V] (hcard : 2 ≤ Nat.card V) (G : SimpleGraph V)
    (w : G.edgeSet → ℝ) :
    ∃ S T : Set V, G.IsMinEdgeMinWeightCut w S T := by
  obtain ⟨S₀, T₀, h₀⟩ := exists_isMinWeightCut hcard G w
  let M : Set (Set V × Set V) := {p | G.IsMinWeightCut w p.1 p.2}
  obtain ⟨⟨S, T⟩, hST, hmin⟩ :=
    Set.exists_min_image M (fun p ↦ (G.interedgeSet p.1 p.2).ncard) M.toFinite ⟨(S₀, T₀), h₀⟩
  exact ⟨S, T, hST, fun S' T' h' ↦ hmin (S', T') h'⟩

private lemma finThreeCutComplement {S T : Set (Fin 3)} (hST : IsGraphCut S T) :
    ∀ x : Fin 3, x ∈ T ↔ x ∉ S := fun x ↦ by
  constructor
  · exact fun hxT hxS ↦ Set.disjoint_left.mp hST.2.2.1 hxS hxT
  · intro hxS
    have hx : x ∈ S ∪ T := hST.2.2.2 ▸ Set.mem_univ x
    exact hx.resolve_left hxS

private lemma finThree_exists_singleton_pair {S T : Set (Fin 3)} (hST : IsGraphCut S T) :
    ∃ a b c : Fin 3, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      ((S = {a} ∧ T = {b, c}) ∨ (S = {b, c} ∧ T = {a})) := by
  have hmem := finThreeCutComplement hST
  by_cases h0 : (0 : Fin 3) ∈ S <;> by_cases h1 : (1 : Fin 3) ∈ S <;>
    by_cases h2 : (2 : Fin 3) ∈ S
  · exfalso
    obtain ⟨x, hxT⟩ := hST.2.1
    exact (hmem x).mp hxT (by fin_cases x <;> assumption)
  · refine ⟨2, 0, 1, by decide, by decide, by decide, Or.inr ⟨?_, ?_⟩⟩ <;>
      ext x <;> (try rw [hmem]) <;> fin_cases x <;> simp [h0, h1, h2]
  · refine ⟨1, 0, 2, by decide, by decide, by decide, Or.inr ⟨?_, ?_⟩⟩ <;>
      ext x <;> (try rw [hmem]) <;> fin_cases x <;> simp [h0, h1, h2]
  · refine ⟨0, 1, 2, by decide, by decide, by decide, Or.inl ⟨?_, ?_⟩⟩ <;>
      ext x <;> (try rw [hmem]) <;> fin_cases x <;> simp [h0, h1, h2]
  · refine ⟨0, 1, 2, by decide, by decide, by decide, Or.inr ⟨?_, ?_⟩⟩ <;>
      ext x <;> (try rw [hmem]) <;> fin_cases x <;> simp [h0, h1, h2]
  · refine ⟨1, 0, 2, by decide, by decide, by decide, Or.inl ⟨?_, ?_⟩⟩ <;>
      ext x <;> (try rw [hmem]) <;> fin_cases x <;> simp [h0, h1, h2]
  · refine ⟨2, 0, 1, by decide, by decide, by decide, Or.inl ⟨?_, ?_⟩⟩ <;>
      ext x <;> (try rw [hmem]) <;> fin_cases x <;> simp [h0, h1, h2]
  · exfalso
    obtain ⟨x, hxS⟩ := hST.1
    fin_cases x <;> contradiction

private lemma finThree_isGraphCut_singleton_pair {a b c : Fin 3}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    IsGraphCut ({a} : Set (Fin 3)) {b, c} := by
  refine ⟨Set.singleton_nonempty a, ⟨b, Set.mem_insert b {c}⟩, ?_, ?_⟩
  · rw [Set.disjoint_singleton_left]
    rintro (rfl | rfl)
    · exact hab rfl
    · exact hac rfl
  · refine Set.eq_univ_of_forall fun x ↦ ?_
    have ha := a.isLt
    have hb := b.isLt
    have hc := c.isLt
    have hab' : a.1 ≠ b.1 := Fin.val_ne_of_ne hab
    have hac' : a.1 ≠ c.1 := Fin.val_ne_of_ne hac
    have hbc' : b.1 ≠ c.1 := Fin.val_ne_of_ne hbc
    simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_insert_iff, Fin.ext_iff]
    fin_cases x <;> dsimp <;> omega

private lemma cutWeight_singleton_pair_complete {w : (completeGraph (Fin 3)).edgeSet → ℝ}
    {a b c : Fin 3} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (completeGraph (Fin 3)).cutWeight w {a} {b, c} =
      w ⟨s(a, b), (completeGraph (Fin 3)).mem_edgeSet.mpr hab⟩ +
        w ⟨s(a, c), (completeGraph (Fin 3)).mem_edgeSet.mpr hac⟩ := by
  have h_eq : ({b, c} : Set (Fin 3)) = {b} ∪ {c} := (Set.singleton_union).symm
  rw [h_eq, (completeGraph (Fin 3)).cutWeight_union_right w (Set.disjoint_singleton.mpr hbc)
    (Set.disjoint_singleton.mpr hab) (Set.disjoint_singleton.mpr hac),
    (completeGraph (Fin 3)).cutWeight_singleton_singleton_adj w hab,
    (completeGraph (Fin 3)).cutWeight_singleton_singleton_adj w hac]

/-- Positive benchmark witness on `Fin 3`: `completeGraph (Fin 3)` equipped with one negative edge
weight `-1` and two positive edge weights `2` is connected, has a strictly negative edge weight,
yet satisfies `HasNonnegCutWeights`. -/
theorem exists_fin_three_hasNonnegCutWeights :
    ∃ (G : SimpleGraph (Fin 3)) (w : G.edgeSet → ℝ),
      G.Connected ∧ (∃ e, w e < 0) ∧ G.HasNonnegCutWeights w := by
  let G : SimpleGraph (Fin 3) := completeGraph (Fin 3)
  let w : G.edgeSet → ℝ := fun e ↦ if e.1 = s(0, 1) then -1 else 2
  have hneg : ∃ e : G.edgeSet, w e < 0 := ⟨⟨s(0, 1), by simp [G]⟩, by simp [w]⟩
  refine ⟨G, w, connected_top, hneg, fun S T hST ↦ ?_⟩
  have hsingle : ∀ a b c : Fin 3, a ≠ b → a ≠ c → b ≠ c → 0 ≤ G.cutWeight w {a} {b, c} := by
    intro a b c hab hac hbc
    rw [cutWeight_singleton_pair_complete hab hac hbc]
    by_cases h₁ : (s(a, b) : Sym2 (Fin 3)) = s(0, 1) <;>
      by_cases h₂ : (s(a, c) : Sym2 (Fin 3)) = s(0, 1)
    · rcases Sym2.eq_iff.mp (h₁.trans h₂.symm) with ⟨_, h⟩ | ⟨h, _⟩
      · exact False.elim (hbc h)
      · exact False.elim (hac h)
    · simp only [w, h₁, h₂, ↓reduceIte]; norm_num
    · simp only [w, h₁, h₂, ↓reduceIte]; norm_num
    · simp only [w, h₁, h₂, ↓reduceIte]; norm_num
  obtain ⟨a, b, c, hab, hac, hbc, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := finThree_exists_singleton_pair hST
  · exact hsingle a b c hab hac hbc
  · rw [G.cutWeight_comm]
    exact hsingle a b c hab hac hbc

/-- Negative benchmark witness on `Fin 3`: `completeGraph (Fin 3)` with constant negative edge
weight `-1` is connected and violates `HasNonnegCutWeights`. -/
theorem exists_fin_three_not_hasNonnegCutWeights :
    ∃ (G : SimpleGraph (Fin 3)) (w : G.edgeSet → ℝ),
      G.Connected ∧ ¬ G.HasNonnegCutWeights w := by
  let G : SimpleGraph (Fin 3) := completeGraph (Fin 3)
  let w : G.edgeSet → ℝ := fun _ ↦ -1
  refine ⟨G, w, connected_top, fun h ↦ ?_⟩
  have hcut : IsGraphCut ({0} : Set (Fin 3)) {1, 2} :=
    finThree_isGraphCut_singleton_pair (by decide) (by decide) (by decide)
  have hnonneg : 0 ≤ G.cutWeight w {0} {1, 2} := h hcut
  rw [cutWeight_singleton_pair_complete (by decide) (by decide) (by decide)] at hnonneg
  norm_num [w] at hnonneg

/-- Lexicographic tie-breaking witness on `Fin 3`: on the path `0 — 1 — 2` with zero edge
weights, every two-shore cut is minimum-weight (`0`), yet `IsMinEdgeMinWeightCut` strictly rejects
cuts of crossing-edge count `2` in favor of cuts of crossing-edge count `1`. -/
theorem exists_fin_three_isMinEdgeMinWeightCut_strict_min_ncard :
    ∃ (G : SimpleGraph (Fin 3)) (w : G.edgeSet → ℝ) (S₁ T₁ S₂ T₂ : Set (Fin 3)),
      G.Connected ∧ G.IsMinWeightCut w S₁ T₁ ∧ G.IsMinWeightCut w S₂ T₂ ∧
        G.cutWeight w S₁ T₁ = G.cutWeight w S₂ T₂ ∧
        (G.interedgeSet S₁ T₁).ncard < (G.interedgeSet S₂ T₂).ncard ∧
        G.IsMinEdgeMinWeightCut w S₁ T₁ ∧ ¬ G.IsMinEdgeMinWeightCut w S₂ T₂ := by
  let G : SimpleGraph (Fin 3) := SimpleGraph.fromEdgeSet {s(0, 1), s(1, 2)}
  let w : G.edgeSet → ℝ := fun _ ↦ 0
  let S₁ : Set (Fin 3) := {0}
  let T₁ : Set (Fin 3) := {1, 2}
  let S₂ : Set (Fin 3) := {1}
  let T₂ : Set (Fin 3) := {0, 2}
  have h01 : G.Adj 0 1 := by simp [G]
  have h12 : G.Adj 1 2 := by simp [G]
  have hn02 : ¬ G.Adj 0 2 := by simp [G]
  have hconn : G.Connected := by
    refine ⟨fun x y ↦ ?_⟩
    have hreach0 : ∀ z : Fin 3, G.Reachable 0 z := fun z ↦ by
      fin_cases z
      · exact Reachable.refl 0
      · exact h01.reachable
      · exact h01.reachable.trans h12.reachable
    exact (hreach0 x).symm.trans (hreach0 y)
  have hcut1 : IsGraphCut S₁ T₁ :=
    finThree_isGraphCut_singleton_pair (by decide) (by decide) (by decide)
  have hcut2 : IsGraphCut S₂ T₂ :=
    finThree_isGraphCut_singleton_pair (by decide) (by decide) (by decide)
  have hzero : ∀ S T : Set (Fin 3), G.cutWeight w S T = 0 := fun S T ↦ by
    simp [cutWeight_def, w]
  have hmin1 : G.IsMinWeightCut w S₁ T₁ := ⟨hcut1, fun _ _ _ ↦ by simp [hzero]⟩
  have hmin2 : G.IsMinWeightCut w S₂ T₂ := ⟨hcut2, fun _ _ _ ↦ by simp [hzero]⟩
  have hn1 : (G.interedgeSet S₁ T₁).ncard = 1 := by
    rw [G.ncard_interedgeSet_singleton_left (by simp [T₁])]
    have hs : {u ∈ T₁ | G.Adj 0 u} = {1} := by
      ext u
      fin_cases u <;> simp [T₁, h01, hn02]
    rw [hs, Set.ncard_singleton]
  have hn2 : (G.interedgeSet S₂ T₂).ncard = 2 := by
    rw [G.ncard_interedgeSet_singleton_left (by simp [T₂])]
    have hs : {u ∈ T₂ | G.Adj 1 u} = {0, 2} := by
      ext u
      fin_cases u <;> simp [T₂, h01.symm, h12]
    rw [hs, Set.ncard_pair (by decide)]
  have hminedge1 : G.IsMinEdgeMinWeightCut w S₁ T₁ := by
    refine ⟨hmin1, fun S' T' h' ↦ ?_⟩
    have hne : (G.interedgeSet S' T').Nonempty := hconn.interedgeSet_nonempty_of_isGraphCut h'.1
    rw [hn1]
    exact hne.ncard_pos
  have hnot2 : ¬ G.IsMinEdgeMinWeightCut w S₂ T₂ := fun h ↦ by
    have hle := h.2 hmin1
    omega
  exact ⟨G, w, S₁, T₁, S₂, T₂, hconn, hmin1, hmin2, by simp [hzero], by omega, hminedge1, hnot2⟩

end MinCuts

end SimpleGraph
