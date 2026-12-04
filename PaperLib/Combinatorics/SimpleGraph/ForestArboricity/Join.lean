module

public import PaperLib.Combinatorics.FailedZeroForcing.Products
public import PaperLib.Combinatorics.SimpleGraph.ForestArboricity.Basic

import TauCeti.Combinatorics.SimpleGraph.Acyclic

/-!
# Arboricity of Graph Joins, Fans, and Wheel Graphs

This module develops connectivity, edge counts, structural identifications, general Nash–Williams
reduced-arboricity bounds for complete graph joins `SimpleGraph.join`, and explicit spanning-tree
decompositions and exact reduced-arboricity formulas for fan graphs, `P_4 * K̄_3`, and wheel graphs
`SimpleGraph.wheelGraph`. All results are proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

All public declarations live in `namespace PaperLib.SimpleGraph`.

## Main definitions

- `PaperLib.SimpleGraph.topFinOneJoinCycleGraphIsoWheelGraph`: canonical isomorphism identifying
  `(⊤ : SimpleGraph (Fin 1)).join (cycleGraph n)` with `wheelGraph n`.
- `PaperLib.SimpleGraph.wheelSpanningTreeLeft`: first explicit spanning tree of `wheelGraph m`
  consisting of the rim path and a single spoke.
- `PaperLib.SimpleGraph.wheelSpanningTreeLeftIsoPathGraph`: explicit isomorphism identifying
  `wheelSpanningTreeLeft m` with `pathGraph (m + 1)`.
- `PaperLib.SimpleGraph.wheelSpanningTreeRight`: second explicit spanning tree of `wheelGraph m`
  consisting of the remaining spokes and the closing rim edge.

## Main results

- **Join connectivity, edge counts, and identifications**:
  `PaperLib.SimpleGraph.connected_join`, `PaperLib.SimpleGraph.completeBipartiteGraph_le_join`,
  `PaperLib.SimpleGraph.bot_join_bot_eq_completeBipartiteGraph`,
  `PaperLib.SimpleGraph.ncard_edgeSet_join`.
- **General join arboricity bounds**:
  `PaperLib.SimpleGraph.le_reducedArboricity_join_left`,
  `PaperLib.SimpleGraph.le_reducedArboricity_join_right`,
  `PaperLib.SimpleGraph.le_reducedArboricity_join_bipartite`,
  `PaperLib.SimpleGraph.reducedArboricity_join_le`,
  `PaperLib.SimpleGraph.reducedArboricity_join_bounds`.
- **Explicit spanning-tree decompositions and exact families**:
  `PaperLib.SimpleGraph.reducedArboricity_top_fin_one_join_pathGraph`,
  `PaperLib.SimpleGraph.reducedArboricity_pathGraph_four_join_bot_three`,
  `PaperLib.SimpleGraph.isTree_wheelSpanningTreeLeft`,
  `PaperLib.SimpleGraph.isTree_wheelSpanningTreeRight`,
  `PaperLib.SimpleGraph.wheelSpanningTreeLeft_le_wheelGraph`,
  `PaperLib.SimpleGraph.wheelSpanningTreeRight_le_wheelGraph`,
  `PaperLib.SimpleGraph.wheelSpanningTreeLeft_sup_wheelSpanningTreeRight`,
  `PaperLib.SimpleGraph.reducedArboricity_wheelGraph`,
  `PaperLib.SimpleGraph.reducedArboricity_wheelGraph_of_three_le`,
  `PaperLib.SimpleGraph.reducedArboricity_top_fin_one_join_cycleGraph`,
  `PaperLib.SimpleGraph.reducedArboricity_top_fin_one_join_cycleGraph_of_three_le`,
  `PaperLib.SimpleGraph.reducedArboricity_wheelGraph_two`,
  `PaperLib.SimpleGraph.reducedArboricity_wheelGraph_four`.

## Implementation notes

In Mathlib, `cycleGraph 2` is the single-edge graph `⊤` on `Fin 2`, so `wheelGraph 2` and
`(⊤ : SimpleGraph (Fin 1)).join (cycleGraph 2)` are isomorphic to `K_3` and have reduced arboricity
`1`. Accordingly, `PaperLib.SimpleGraph.reducedArboricity_wheelGraph` and
`PaperLib.SimpleGraph.reducedArboricity_top_fin_one_join_cycleGraph` hold over all `m : ℕ` with the
threshold `if 2 ≤ m then 1 else 0`, alongside the `3 ≤ m` specializations.

## References

- C. St. J. A. Nash-Williams (1961), *Edge-disjoint spanning trees of finite graphs*, Journal of the
  London Mathematical Society **36**, 445–450, `doi:10.1112/jlms/s1-36.1.445`.
- C. St. J. A. Nash-Williams (1964), *Decomposition of finite graphs into forests*, Journal of the
  London Mathematical Society **39**, 12, `doi:10.1112/jlms/s1-39.1.12`.
- A. M. Dean, J. P. Hutchinson, and E. R. Scheinerman (1991), *On the thickness and arboricity of a
  graph*, Journal of Combinatorial Theory, Series B **52**, 147–151,
  `doi:10.1016/0095-8956(91)90100-x`.
- R. Diestel (2017), *Graph Theory*, 5th ed., Graduate Texts in Mathematics, Springer,
  `doi:10.1007/978-3-662-53622-3`.
- J. A. Bondy and U. S. R. Murty (2007), *Graph Theory*, Graduate Texts in Mathematics, Springer,
  `doi:10.1007/978-1-84628-970-5`.
- B. Bollobás (1998), *Modern Graph Theory*, Graduate Texts in Mathematics, Springer,
  `doi:10.1007/978-1-4612-0619-4`.

## Tags

simple graph, graph join, fan graph, wheel graph, arboricity, reduced arboricity
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph
open scoped Finset

/-! ### 1. Join Connectivity, Edge Count, and Structural Identifications -/

section JoinStructure

variable {V₁ V₂ : Type*}

/-- The complete join `G₁.join G₂` of two graphs on nonempty vertex types is connected. -/
theorem connected_join [Nonempty V₁] [Nonempty V₂] (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) :
    (G₁.join G₂).Connected := by
  obtain ⟨u₀⟩ := ‹Nonempty V₁›
  obtain ⟨v₀⟩ := ‹Nonempty V₂›
  have hreach : ∀ x : V₁ ⊕ V₂, (G₁.join G₂).Reachable x (Sum.inl u₀) := by
    rintro (u | v)
    · exact (Adj.reachable (join_adj_inl_inr u v₀)).trans
        (Adj.reachable (join_adj_inr_inl v₀ u₀))
    · exact Adj.reachable (join_adj_inr_inl v u₀)
  exact ⟨fun x y ↦ (hreach x).trans (hreach y).symm⟩

/-- Every join `G₁.join G₂` contains the complete bipartite graph `completeBipartiteGraph V₁ V₂`
as a spanning subgraph. -/
theorem completeBipartiteGraph_le_join (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) :
    completeBipartiteGraph V₁ V₂ ≤ G₁.join G₂ := by
  intro x y hxy
  rcases x with u | v <;> rcases y with u' | v' <;> simp at hxy ⊢

/-- The join of two edgeless graphs is the complete bipartite graph. -/
theorem bot_join_bot_eq_completeBipartiteGraph (V₁ V₂ : Type*) :
    (⊥ : SimpleGraph V₁).join (⊥ : SimpleGraph V₂) = completeBipartiteGraph V₁ V₂ := by
  ext x y
  rcases x with u | v <;> rcases y with u' | v' <;> simp

private lemma neighborFinset_join_inl [Fintype V₁] [Fintype V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (u : V₁) :
    (G₁.join G₂).neighborFinset (Sum.inl u) =
      ((G₁.neighborFinset u).map ⟨Sum.inl, Sum.inl_injective⟩).disjUnion
        ((Finset.univ : Finset V₂).map ⟨Sum.inr, Sum.inr_injective⟩)
        (Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
          simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at h1 h2
          rcases h1 with ⟨_, _, rfl⟩
          rcases h2 with ⟨_, _, h⟩
          cases h) := by
  ext (x | y) <;> simp [mem_neighborFinset]

private lemma neighborFinset_join_inr [Fintype V₁] [Fintype V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (v : V₂) :
    (G₁.join G₂).neighborFinset (Sum.inr v) =
      ((Finset.univ : Finset V₁).map ⟨Sum.inl, Sum.inl_injective⟩).disjUnion
        ((G₂.neighborFinset v).map ⟨Sum.inr, Sum.inr_injective⟩)
        (Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
          simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at h1 h2
          rcases h1 with ⟨_, _, rfl⟩
          rcases h2 with ⟨_, _, h⟩
          cases h) := by
  ext (x | y) <;> simp [mem_neighborFinset]

private lemma degree_join_inl [Fintype V₁] [Fintype V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (u : V₁) :
    (G₁.join G₂).degree (Sum.inl u) = G₁.degree u + Fintype.card V₂ := by
  rw [← card_neighborFinset_eq_degree, neighborFinset_join_inl, Finset.card_disjUnion]
  simp [card_neighborFinset_eq_degree]

private lemma degree_join_inr [Fintype V₁] [Fintype V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (v : V₂) :
    (G₁.join G₂).degree (Sum.inr v) = Fintype.card V₁ + G₂.degree v := by
  rw [← card_neighborFinset_eq_degree, neighborFinset_join_inr, Finset.card_disjUnion]
  simp [card_neighborFinset_eq_degree]

/-- The edge count of a finite graph join `G₁.join G₂` equals
`|E(G₁)| + |E(G₂)| + |V₁| * |V₂|`. -/
theorem ncard_edgeSet_join [Finite V₁] [Finite V₂] (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) :
    (G₁.join G₂).edgeSet.ncard =
      G₁.edgeSet.ncard + G₂.edgeSet.ncard + Nat.card V₁ * Nat.card V₂ := by
  let _ : Fintype V₁ := Fintype.ofFinite V₁
  let _ : Fintype V₂ := Fintype.ofFinite V₂
  classical
  rw [← (G₁.join G₂).coe_edgeFinset, Set.ncard_coe_finset,
    ← G₁.coe_edgeFinset, Set.ncard_coe_finset,
    ← G₂.coe_edgeFinset, Set.ncard_coe_finset]
  have hsum := (G₁.join G₂).sum_degrees_eq_twice_card_edges
  rw [Fintype.sum_sum_type] at hsum
  have h1 : ∑ u : V₁, (G₁.join G₂).degree (Sum.inl u) =
      2 * #G₁.edgeFinset + Fintype.card V₁ * Fintype.card V₂ := by
    simp only [degree_join_inl, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      smul_eq_mul, G₁.sum_degrees_eq_twice_card_edges]
  have h2 : ∑ v : V₂, (G₁.join G₂).degree (Sum.inr v) =
      Fintype.card V₂ * Fintype.card V₁ + 2 * #G₂.edgeFinset := by
    simp only [degree_join_inr, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      smul_eq_mul, G₂.sum_degrees_eq_twice_card_edges]
  rw [h1, h2, Nat.mul_comm (Fintype.card V₂) (Fintype.card V₁)] at hsum
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  omega

/-- Explicit graph isomorphism identifying `(⊤ : SimpleGraph (Fin 1)).join (cycleGraph n)` with
`wheelGraph n`, sending `Sum.inl _` to `none` and `Sum.inr i` to `some i`. -/
@[expose]
def topFinOneJoinCycleGraphIsoWheelGraph (n : ℕ) :
    (⊤ : SimpleGraph (Fin 1)).join (cycleGraph n) ≃g wheelGraph n where
  toFun
    | .inl _ => none
    | .inr i => some i
  invFun
    | none => .inl 0
    | some i => .inr i
  left_inv x := by
    rcases x with i | i
    · fin_cases i; rfl
    · rfl
  right_inv x := by cases x <;> rfl
  map_rel_iff' {x y} := by
    rcases x with i | i <;> rcases y with j | j
    · simp [Subsingleton.elim i j]
    · simp
    · simp
    · simp

@[simp]
theorem topFinOneJoinCycleGraphIsoWheelGraph_apply_inl (n : ℕ) (i : Fin 1) :
    topFinOneJoinCycleGraphIsoWheelGraph n (Sum.inl i) = none := rfl

@[simp]
theorem topFinOneJoinCycleGraphIsoWheelGraph_apply_inr (n : ℕ) (i : Fin n) :
    topFinOneJoinCycleGraphIsoWheelGraph n (Sum.inr i) = some i := rfl

@[simp]
theorem topFinOneJoinCycleGraphIsoWheelGraph_symm_apply_none (n : ℕ) :
    (topFinOneJoinCycleGraphIsoWheelGraph n).symm none = Sum.inl 0 := rfl

@[simp]
theorem topFinOneJoinCycleGraphIsoWheelGraph_symm_apply_some (n : ℕ) (i : Fin n) :
    (topFinOneJoinCycleGraphIsoWheelGraph n).symm (some i) = Sum.inr i := rfl

end JoinStructure

/-! ### 2. General Arboricity Bounds for Joins -/

section JoinBounds

variable {V₁ V₂ : Type*}

/-- Left factor lower bound: `reducedArboricity G₁ ≤ reducedArboricity (G₁.join G₂)`. -/
theorem le_reducedArboricity_join_left [Finite V₁] [Finite V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) :
    reducedArboricity G₁ ≤ reducedArboricity (G₁.join G₂) :=
  reducedArboricity_le_of_isContained (Embedding.joinInl : G₁ ↪g G₁.join G₂).isContained

/-- Right factor lower bound: `reducedArboricity G₂ ≤ reducedArboricity (G₁.join G₂)`. -/
theorem le_reducedArboricity_join_right [Finite V₁] [Finite V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) :
    reducedArboricity G₂ ≤ reducedArboricity (G₁.join G₂) :=
  reducedArboricity_le_of_isContained (Embedding.joinInr : G₂ ↪g G₁.join G₂).isContained

/-- Complete bipartite lower bound for the join of two finite nonempty graphs. -/
theorem le_reducedArboricity_join_bipartite [Finite V₁] [Finite V₂] [Nonempty V₁] [Nonempty V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) :
    Nat.ceil (bipDensity (Nat.card V₁) (Nat.card V₂)) - 1 ≤ reducedArboricity (G₁.join G₂) := by
  rw [← reducedArboricity_completeBipartiteGraph (V₁ := V₁) (V₂ := V₂)]
  exact reducedArboricity_mono (completeBipartiteGraph_le_join G₁ G₂)

private def induceJoinEquiv {V₁ V₂ : Type*} (S : Finset (V₁ ⊕ V₂))
    (S₁ : Finset V₁) (hS₁ : ∀ u, u ∈ S₁ ↔ Sum.inl u ∈ S)
    (S₂ : Finset V₂) (hS₂ : ∀ v, v ∈ S₂ ↔ Sum.inr v ∈ S) :
    (S : Set (V₁ ⊕ V₂)) ≃ (S₁ : Set V₁) ⊕ (S₂ : Set V₂) where
  toFun x := match x with
    | ⟨.inl u, hx⟩ => Sum.inl ⟨u, Finset.mem_coe.mpr ((hS₁ u).mpr (Finset.mem_coe.mp hx))⟩
    | ⟨.inr v, hx⟩ => Sum.inr ⟨v, Finset.mem_coe.mpr ((hS₂ v).mpr (Finset.mem_coe.mp hx))⟩
  invFun
    | .inl ⟨u, hx⟩ => ⟨Sum.inl u, Finset.mem_coe.mpr ((hS₁ u).mp (Finset.mem_coe.mp hx))⟩
    | .inr ⟨v, hx⟩ => ⟨Sum.inr v, Finset.mem_coe.mpr ((hS₂ v).mp (Finset.mem_coe.mp hx))⟩
  left_inv x := by rcases x with ⟨u | v, hx⟩ <;> rfl
  right_inv x := by rcases x with ⟨u, hx⟩ | ⟨v, hx⟩ <;> rfl

private def induceJoinIso {V₁ V₂ : Type*} (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    (S : Finset (V₁ ⊕ V₂)) (S₁ : Finset V₁) (hS₁ : ∀ u, u ∈ S₁ ↔ Sum.inl u ∈ S)
    (S₂ : Finset V₂) (hS₂ : ∀ v, v ∈ S₂ ↔ Sum.inr v ∈ S) :
    (G₁.join G₂).induce (S : Set (V₁ ⊕ V₂)) ≃g
      (G₁.induce (S₁ : Set V₁)).join (G₂.induce (S₂ : Set V₂)) where
  toEquiv := induceJoinEquiv S S₁ hS₁ S₂ hS₂
  map_rel_iff' {x y} := by
    rcases x with ⟨u | u, hx⟩ <;> rcases y with ⟨v | v, hy⟩ <;> simp [induceJoinEquiv]

private lemma ncard_edgeSet_induce_le_reducedArboricity_add_one_mul' {V : Type*} [Finite V]
    (G : SimpleGraph V) (S : Finset V) :
    (G.induce (S : Set V)).edgeSet.ncard ≤ (reducedArboricity G + 1) * (#S - 1) := by
  rcases S.eq_empty_or_nonempty with hS | hS
  · have : IsEmpty (S : Set V) := ⟨fun ⟨u, hu⟩ ↦ by simp [hS] at hu⟩
    have hemp : (G.induce (S : Set V)).edgeSet = ∅ :=
      Set.eq_empty_of_forall_notMem fun e _ ↦ by
        induction e using Sym2.ind with | _ x _ => exact isEmptyElim x
    rw [hemp, Set.ncard_empty]
    exact Nat.zero_le _
  · exact ncard_edgeSet_induce_le_reducedArboricity_add_one_mul G hS

/-- Upper bound for the reduced arboricity of the join of two finite graphs:
`reducedArboricity (G₁.join G₂) ≤ reducedArboricity G₁ + reducedArboricity G₂ + B + 1`,
where `B = ⌈|V₁| * |V₂| / (|V₁| + |V₂| - 1)⌉₊ - 1` (with `bipDensity 0 _ = bipDensity _ 0 = 0`). -/
theorem reducedArboricity_join_le [Finite V₁] [Finite V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) :
    reducedArboricity (G₁.join G₂) ≤
      reducedArboricity G₁ + reducedArboricity G₂ +
        (Nat.ceil (bipDensity (Nat.card V₁) (Nat.card V₂)) - 1) + 1 := by
  let _ : Fintype V₁ := Fintype.ofFinite V₁
  let _ : Fintype V₂ := Fintype.ofFinite V₂
  classical
  set B : ℕ := Nat.ceil (bipDensity (Nat.card V₁) (Nat.card V₂)) - 1
  set t : ℕ := reducedArboricity G₁ + reducedArboricity G₂ + B + 1
  rw [reducedArboricity_le_iff_maximalOneDensity_le, maximalOneDensity_def,
    maximalAlphaDensity_le_iff (by norm_num) (by positivity)]
  intro S hS
  let S₁ : Finset V₁ := Finset.univ.filter fun u ↦ Sum.inl u ∈ S
  let S₂ : Finset V₂ := Finset.univ.filter fun v ↦ Sum.inr v ∈ S
  have hS₁ : ∀ u, u ∈ S₁ ↔ Sum.inl u ∈ S := fun u ↦ by simp [S₁]
  have hS₂ : ∀ v, v ∈ S₂ ↔ Sum.inr v ∈ S := fun v ↦ by simp [S₂]
  have heqv := induceJoinEquiv S S₁ hS₁ S₂ hS₂
  have hiso := induceJoinIso G₁ G₂ S S₁ hS₁ S₂ hS₂
  have hScard : #S = #S₁ + #S₂ := by
    have hc := Fintype.card_congr heqv
    simpa [Fintype.card_sum] using hc
  have hedge : ((G₁.join G₂).induce (S : Set (V₁ ⊕ V₂))).edgeSet.ncard =
      (G₁.induce (S₁ : Set V₁)).edgeSet.ncard + (G₂.induce (S₂ : Set V₂)).edgeSet.ncard +
        #S₁ * #S₂ := by
    have h1 : ((G₁.join G₂).induce (S : Set (V₁ ⊕ V₂))).edgeSet.ncard =
        ((G₁.induce (S₁ : Set V₁)).join (G₂.induce (S₂ : Set V₂))).edgeSet.ncard := by
      rw [← ((G₁.join G₂).induce (S : Set (V₁ ⊕ V₂))).coe_edgeFinset, Set.ncard_coe_finset,
        ← ((G₁.induce (S₁ : Set V₁)).join (G₂.induce (S₂ : Set V₂))).coe_edgeFinset,
        Set.ncard_coe_finset, hiso.card_edgeFinset_eq]
    rw [h1, ncard_edgeSet_join, Nat.card_coe_set_eq, Nat.card_coe_set_eq,
      Set.ncard_coe_finset, Set.ncard_coe_finset]
  have hSr : (0 : ℝ) < (#S : ℝ) - 1 := by
    have h2 : (2 : ℝ) ≤ (#S : ℝ) := Nat.ofNat_le_cast.mpr hS
    linarith
  rw [div_le_iff₀ hSr, hedge]
  have h12 : (G₁.induce (S₁ : Set V₁)).edgeSet.ncard +
      (G₂.induce (S₂ : Set V₂)).edgeSet.ncard ≤
      (reducedArboricity G₁ + reducedArboricity G₂ + 1) * (#S - 1) := by
    have hbd₁ := ncard_edgeSet_induce_le_reducedArboricity_add_one_mul' G₁ S₁
    have hbd₂ := ncard_edgeSet_induce_le_reducedArboricity_add_one_mul' G₂ S₂
    have hstep₁ : (reducedArboricity G₁ + 1) * (#S₁ - 1) ≤
        (reducedArboricity G₁ + reducedArboricity G₂ + 1) * (#S₁ - 1) :=
      Nat.mul_le_mul_right _ (by omega)
    have hstep₂ : (reducedArboricity G₂ + 1) * (#S₂ - 1) ≤
        (reducedArboricity G₁ + reducedArboricity G₂ + 1) * (#S₂ - 1) :=
      Nat.mul_le_mul_right _ (by omega)
    calc
      (G₁.induce (S₁ : Set V₁)).edgeSet.ncard + (G₂.induce (S₂ : Set V₂)).edgeSet.ncard
          ≤ (reducedArboricity G₁ + 1) * (#S₁ - 1) +
              (reducedArboricity G₂ + 1) * (#S₂ - 1) := Nat.add_le_add hbd₁ hbd₂
      _ ≤ (reducedArboricity G₁ + reducedArboricity G₂ + 1) * (#S₁ - 1) +
              (reducedArboricity G₁ + reducedArboricity G₂ + 1) * (#S₂ - 1) :=
          Nat.add_le_add hstep₁ hstep₂
      _ = (reducedArboricity G₁ + reducedArboricity G₂ + 1) * ((#S₁ - 1) + (#S₂ - 1)) := by
          rw [← Nat.mul_add]
      _ ≤ (reducedArboricity G₁ + reducedArboricity G₂ + 1) * (#S - 1) :=
          Nat.mul_le_mul_left _ (by omega)
  have h12r : ((G₁.induce (S₁ : Set V₁)).edgeSet.ncard : ℝ) +
      ((G₂.induce (S₂ : Set V₂)).edgeSet.ncard : ℝ) ≤
      ((reducedArboricity G₁ + reducedArboricity G₂ + 1 : ℕ) : ℝ) * ((#S : ℝ) - 1) := by
    have hcast : (((G₁.induce (S₁ : Set V₁)).edgeSet.ncard +
        (G₂.induce (S₂ : Set V₂)).edgeSet.ncard : ℕ) : ℝ) ≤
        (((reducedArboricity G₁ + reducedArboricity G₂ + 1) * (#S - 1) : ℕ) : ℝ) :=
      Nat.cast_le.mpr h12
    simpa [Nat.cast_sub (by omega : 1 ≤ #S)] using hcast
  have hcross : (#S₁ : ℝ) * (#S₂ : ℝ) ≤ ((B + 1 : ℕ) : ℝ) * ((#S : ℝ) - 1) := by
    by_cases h0 : #S₁ = 0 ∨ #S₂ = 0
    · rcases h0 with h0 | h0 <;>
        · rw [h0]
          simp only [Nat.cast_zero, zero_mul, mul_zero]
          positivity
    · push Not at h0
      have hc₁ : 0 < #S₁ := Nat.pos_of_ne_zero h0.1
      have hc₂ : 0 < #S₂ := Nat.pos_of_ne_zero h0.2
      have hbip : bipDensity #S₁ #S₂ ≤ ((B + 1 : ℕ) : ℝ) := by
        have hmono : bipDensity #S₁ #S₂ ≤ bipDensity (Nat.card V₁) (Nat.card V₂) :=
          bipDensity_mono
            (by rw [Nat.card_eq_fintype_card]; exact Finset.card_le_univ S₁)
            (by rw [Nat.card_eq_fintype_card]; exact Finset.card_le_univ S₂)
        have hceil : bipDensity (Nat.card V₁) (Nat.card V₂) ≤ ((B + 1 : ℕ) : ℝ) :=
          (Nat.le_ceil _).trans (Nat.cast_le.mpr (by omega))
        exact hmono.trans hceil
      rw [bipDensity_of_pos hc₁ hc₂] at hbip
      have hden : (#S₁ : ℝ) + (#S₂ : ℝ) - 1 = (#S : ℝ) - 1 := by
        have hc : ((#S : ℕ) : ℝ) = ((#S₁ + #S₂ : ℕ) : ℝ) := congrArg Nat.cast hScard
        push_cast at hc
        linarith
      rw [hden] at hbip
      exact (div_le_iff₀ hSr).mp hbip
  push_cast
  have ht : (t : ℝ) + 1 =
      ((reducedArboricity G₁ + reducedArboricity G₂ + 1 : ℕ) : ℝ) + ((B + 1 : ℕ) : ℝ) := by
    push_cast [t]
    ring
  rw [ht, add_mul]
  exact add_le_add h12r hcross

/-- Combined lower and upper bounds for the reduced arboricity of a join `G₁.join G₂` of two
finite nonempty graphs. -/
theorem reducedArboricity_join_bounds [Finite V₁] [Finite V₂] [Nonempty V₁] [Nonempty V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) :
    max (max (reducedArboricity G₁) (reducedArboricity G₂))
        (Nat.ceil (bipDensity (Nat.card V₁) (Nat.card V₂)) - 1) ≤
      reducedArboricity (G₁.join G₂) ∧
    reducedArboricity (G₁.join G₂) ≤
      reducedArboricity G₁ + reducedArboricity G₂ +
        (Nat.ceil (bipDensity (Nat.card V₁) (Nat.card V₂)) - 1) + 1 :=
  ⟨max_le (max_le (le_reducedArboricity_join_left G₁ G₂) (le_reducedArboricity_join_right G₁ G₂))
      (le_reducedArboricity_join_bipartite G₁ G₂),
    reducedArboricity_join_le G₁ G₂⟩

end JoinBounds

/-! ### 3. Explicit Spanning-Tree Decompositions and Exact Families -/

section FanAndPathJoin

/-- Exact reduced arboricity of the fan graph `(⊤ : SimpleGraph (Fin 1)).join (pathGraph n)`:
`1` for `2 ≤ n`, and `0` for `n < 2`. -/
theorem reducedArboricity_top_fin_one_join_pathGraph (n : ℕ) :
    reducedArboricity ((⊤ : SimpleGraph (Fin 1)).join (pathGraph n)) =
      if 2 ≤ n then 1 else 0 := by
  split_ifs with hn
  · have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    refine le_antisymm ?_ ?_
    · have hle := reducedArboricity_join_le (⊤ : SimpleGraph (Fin 1)) (pathGraph n)
      have h1 : reducedArboricity (⊤ : SimpleGraph (Fin 1)) = 0 :=
        reducedArboricity_eq_zero_iff_isAcyclic.mpr
          (IsAcyclic.of_card_le_two (by rw [ENat.card_eq_coe_natCard, Nat.card_fin]; norm_num))
      have h2 : reducedArboricity (pathGraph n) = 0 := reducedArboricity_pathGraph n
      have hbip : bipDensity (Nat.card (Fin 1)) (Nat.card (Fin n)) = 1 := by
        rw [Nat.card_fin, Nat.card_fin, bipDensity_of_pos (by omega) (by omega),
          Nat.cast_one, one_mul, add_sub_cancel_left]
        exact div_self (Nat.cast_ne_zero.mpr (by omega))
      rw [h1, h2, hbip, Nat.ceil_one] at hle
      simpa using hle
    · let f : Copy (cycleGraph 3) ((⊤ : SimpleGraph (Fin 1)).join (pathGraph n)) :=
        { toHom :=
            { toFun := fun
                | 0 => Sum.inl 0
                | 1 => Sum.inr ⟨0, by omega⟩
                | 2 => Sum.inr ⟨1, by omega⟩
              map_rel' := by
                intro a b hab
                fin_cases a <;> fin_cases b <;>
                  simp_all [pathGraph_adj] }
          injective' := by
            intro a b hab
            fin_cases a <;> fin_cases b <;> simp_all [Fin.ext_iff] }
      have h1 : reducedArboricity (cycleGraph 3) ≤
          reducedArboricity ((⊤ : SimpleGraph (Fin 1)).join (pathGraph n)) :=
        reducedArboricity_le_of_isContained ⟨f⟩
      rwa [reducedArboricity_cycleGraph_three] at h1
  · have hcard : ENat.card (Fin 1 ⊕ Fin n) ≤ 2 := by
      rw [ENat.card_eq_coe_natCard, Nat.card_sum, Nat.card_fin, Nat.card_fin]
      exact_mod_cast (by omega : 1 + n ≤ 2)
    exact reducedArboricity_eq_zero_iff_isAcyclic.mpr (IsAcyclic.of_card_le_two hcard)

/-- Exact reduced arboricity of `P_4 * K̄_3`: `2`. -/
theorem reducedArboricity_pathGraph_four_join_bot_three :
    reducedArboricity ((pathGraph 4).join (⊥ : SimpleGraph (Fin 3))) = 2 := by
  let G := (pathGraph 4).join (⊥ : SimpleGraph (Fin 3))
  refine le_antisymm ?_ ?_
  · have hle := reducedArboricity_join_le (pathGraph 4) (⊥ : SimpleGraph (Fin 3))
    have hbip : bipDensity (Nat.card (Fin 4)) (Nat.card (Fin 3)) = 2 := by
      rw [Nat.card_fin, Nat.card_fin, bipDensity_of_pos (by omega) (by omega)]
      norm_num
    rw [reducedArboricity_pathGraph_four, reducedArboricity_bot, hbip,
      show Nat.ceil (2 : ℝ) = 2 by exact_mod_cast Nat.ceil_natCast 2] at hle
    simpa using hle
  · have hverts : (⊤ : G.Subgraph).verts.ncard = 7 := by simp [G]
    have hsub := subgraph_reducedArboricity_bound (⊤ : G.Subgraph) (by omega)
    have hiso : (⊤ : G.Subgraph).coe ≃g G := Subgraph.topIso
    have hp4 : (pathGraph 4).edgeSet.ncard = 3 := by
      have ht : (pathGraph 4).edgeSet.ncard + 1 = Nat.card (Fin 4) :=
        (isTree_pathGraph_add_one 3).ncard_edgeSet_add_one
      rw [Nat.card_fin] at ht
      omega
    have hedge : (⊤ : G.Subgraph).coe.edgeSet.ncard = 15 := by
      let _ : Fintype (Fin 4 ⊕ Fin 3) := inferInstance
      let _ : Fintype ((⊤ : G.Subgraph).verts) := Fintype.ofFinite _
      classical
      rw [← (⊤ : G.Subgraph).coe.coe_edgeFinset, Set.ncard_coe_finset, hiso.card_edgeFinset_eq,
        ← Set.ncard_coe_finset, G.coe_edgeFinset]
      dsimp only [G]
      rw [ncard_edgeSet_join, hp4, edgeSet_bot, Set.ncard_empty, Nat.card_fin, Nat.card_fin]
    rw [hverts, hedge] at hsub
    have hceil : Nat.ceil (((15 : ℕ) : ℝ) / (((7 : ℕ) : ℝ) - 1)) = 3 :=
      (Nat.ceil_eq_iff (by norm_num)).mpr ⟨by norm_num, by norm_num⟩
    rw [hceil] at hsub
    exact hsub

end FanAndPathJoin

section WheelDecomposition

/-- First explicit spanning tree of `wheelGraph m` on `Option (Fin m)`: the rim path
`0 - 1 - ... - (m - 1)` together with the spoke `none ~ some 0`. -/
@[expose]
def wheelSpanningTreeLeft (m : ℕ) : SimpleGraph (Option (Fin m)) where
  Adj
    | none, none => False
    | none, some i => i.val = 0
    | some i, none => i.val = 0
    | some i, some j => i.val + 1 = j.val ∨ j.val + 1 = i.val
  symm.symm
    | none, none => id
    | none, some _ => id
    | some _, none => id
    | some _, some _ => Or.symm
  loopless.irrefl
    | none => id
    | some _ => fun h ↦ by omega

/-- Definitional unfolding of adjacency in `PaperLib.SimpleGraph.wheelSpanningTreeLeft`. -/
theorem wheelSpanningTreeLeft_def (m : ℕ) :
    (wheelSpanningTreeLeft m).Adj = fun x y ↦ match x, y with
      | none, none => False
      | none, some i => i.val = 0
      | some i, none => i.val = 0
      | some i, some j => i.val + 1 = j.val ∨ j.val + 1 = i.val := rfl

@[simp, grind =]
theorem wheelSpanningTreeLeft_adj_none_some (m : ℕ) (i : Fin m) :
    (wheelSpanningTreeLeft m).Adj none (some i) ↔ i.val = 0 := Iff.rfl

@[simp, grind =]
theorem wheelSpanningTreeLeft_adj_some_none (m : ℕ) (i : Fin m) :
    (wheelSpanningTreeLeft m).Adj (some i) none ↔ i.val = 0 := Iff.rfl

@[simp, grind =]
theorem wheelSpanningTreeLeft_adj_some_some (m : ℕ) (i j : Fin m) :
    (wheelSpanningTreeLeft m).Adj (some i) (some j) ↔
      i.val + 1 = j.val ∨ j.val + 1 = i.val := Iff.rfl

/-- The hub `none` is not adjacent to itself in `wheelSpanningTreeLeft m`. -/
theorem wheelSpanningTreeLeft_adj_none_none (m : ℕ) :
    ¬ (wheelSpanningTreeLeft m).Adj none none := id

/-- Decidability of adjacency in `wheelSpanningTreeLeft m`. -/
instance instDecidableRelWheelSpanningTreeLeftAdj (m : ℕ) :
    DecidableRel (wheelSpanningTreeLeft m).Adj
  | none, none => isFalse id
  | none, some i => inferInstanceAs <| Decidable (i.val = 0)
  | some i, none => inferInstanceAs <| Decidable (i.val = 0)
  | some i, some j => inferInstanceAs <| Decidable (i.val + 1 = j.val ∨ j.val + 1 = i.val)

/-- Explicit isomorphism identifying `wheelSpanningTreeLeft m` with `pathGraph (m + 1)`. -/
@[expose]
def wheelSpanningTreeLeftIsoPathGraph (m : ℕ) :
    wheelSpanningTreeLeft m ≃g pathGraph (m + 1) where
  toFun
    | none => 0
    | some i => i.succ
  invFun := Fin.cases none some
  left_inv x := by cases x <;> simp
  right_inv i := by refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp
  map_rel_iff' {x y} := by
    rcases x with _ | i <;> rcases y with _ | j
    · simp
    · simp [pathGraph_adj]
    · simp [pathGraph_adj]
    · simp [pathGraph_adj]

@[simp]
theorem wheelSpanningTreeLeftIsoPathGraph_apply_none (m : ℕ) :
    wheelSpanningTreeLeftIsoPathGraph m none = 0 := rfl

@[simp]
theorem wheelSpanningTreeLeftIsoPathGraph_apply_some (m : ℕ) (i : Fin m) :
    wheelSpanningTreeLeftIsoPathGraph m (some i) = i.succ := rfl

@[simp]
theorem wheelSpanningTreeLeftIsoPathGraph_symm_apply_zero (m : ℕ) :
    (wheelSpanningTreeLeftIsoPathGraph m).symm 0 = none := rfl

@[simp]
theorem wheelSpanningTreeLeftIsoPathGraph_symm_apply_succ (m : ℕ) (i : Fin m) :
    (wheelSpanningTreeLeftIsoPathGraph m).symm i.succ = some i := rfl

/-- `wheelSpanningTreeLeft m` is a spanning tree on `Option (Fin m)` for every `m : ℕ`. -/
theorem isTree_wheelSpanningTreeLeft (m : ℕ) : (wheelSpanningTreeLeft m).IsTree :=
  (wheelSpanningTreeLeftIsoPathGraph m).isTree_iff.mpr (isTree_pathGraph_add_one m)

/-- Second explicit spanning tree of `wheelGraph m` on `Option (Fin m)`: the closing rim edge
`{some 0, some ⟨m - 1, _⟩}` when `2 ≤ m`, together with the spokes `none ~ some i` for
`i.val ≠ 0`. -/
@[expose]
def wheelSpanningTreeRight (m : ℕ) : SimpleGraph (Option (Fin m)) where
  Adj
    | none, none => False
    | none, some i => i.val ≠ 0
    | some i, none => i.val ≠ 0
    | some i, some j =>
      2 ≤ m ∧ ((i.val = 0 ∧ j.val + 1 = m) ∨ (j.val = 0 ∧ i.val + 1 = m))
  symm.symm
    | none, none => id
    | none, some _ => id
    | some _, none => id
    | some _, some _ => fun ⟨hm, h⟩ ↦ ⟨hm, h.symm⟩
  loopless.irrefl
    | none => id
    | some _ => fun ⟨_, h⟩ ↦ by rcases h with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> omega

/-- Definitional unfolding of adjacency in `PaperLib.SimpleGraph.wheelSpanningTreeRight`. -/
theorem wheelSpanningTreeRight_def (m : ℕ) :
    (wheelSpanningTreeRight m).Adj = fun x y ↦ match x, y with
      | none, none => False
      | none, some i => i.val ≠ 0
      | some i, none => i.val ≠ 0
      | some i, some j =>
        2 ≤ m ∧ ((i.val = 0 ∧ j.val + 1 = m) ∨ (j.val = 0 ∧ i.val + 1 = m)) := rfl

@[simp, grind =]
theorem wheelSpanningTreeRight_adj_none_some (m : ℕ) (i : Fin m) :
    (wheelSpanningTreeRight m).Adj none (some i) ↔ i.val ≠ 0 := Iff.rfl

@[simp, grind =]
theorem wheelSpanningTreeRight_adj_some_none (m : ℕ) (i : Fin m) :
    (wheelSpanningTreeRight m).Adj (some i) none ↔ i.val ≠ 0 := Iff.rfl

@[simp, grind =]
theorem wheelSpanningTreeRight_adj_some_some (m : ℕ) (i j : Fin m) :
    (wheelSpanningTreeRight m).Adj (some i) (some j) ↔
      2 ≤ m ∧ ((i.val = 0 ∧ j.val + 1 = m) ∨ (j.val = 0 ∧ i.val + 1 = m)) := Iff.rfl

/-- The hub `none` is not adjacent to itself in `wheelSpanningTreeRight m`. -/
theorem wheelSpanningTreeRight_adj_none_none (m : ℕ) :
    ¬ (wheelSpanningTreeRight m).Adj none none := id

/-- Decidability of adjacency in `wheelSpanningTreeRight m`. -/
instance instDecidableRelWheelSpanningTreeRightAdj (m : ℕ) :
    DecidableRel (wheelSpanningTreeRight m).Adj
  | none, none => isFalse id
  | none, some i => inferInstanceAs <| Decidable (i.val ≠ 0)
  | some i, none => inferInstanceAs <| Decidable (i.val ≠ 0)
  | some i, some j => inferInstanceAs <|
      Decidable (2 ≤ m ∧ ((i.val = 0 ∧ j.val + 1 = m) ∨ (j.val = 0 ∧ i.val + 1 = m)))

/-- `wheelSpanningTreeRight m` is a spanning tree on `Option (Fin m)` for every `2 ≤ m`. -/
theorem isTree_wheelSpanningTreeRight {m : ℕ} (hm : 2 ≤ m) :
    (wheelSpanningTreeRight m).IsTree := by
  have hConn : (wheelSpanningTreeRight m).Connected := by
    have hnone : ∀ x : Option (Fin m), (wheelSpanningTreeRight m).Reachable x none := by
      rintro (_ | i)
      · exact Reachable.refl none
      · by_cases hi : i.val = 0
        · let last : Fin m := ⟨m - 1, by omega⟩
          have h1 : (wheelSpanningTreeRight m).Adj (some i) (some last) := by
            rw [wheelSpanningTreeRight_adj_some_some]
            exact ⟨hm, Or.inl ⟨hi, by simp [last]; omega⟩⟩
          have h2 : (wheelSpanningTreeRight m).Adj (some last) none := by
            rw [wheelSpanningTreeRight_adj_some_none]
            simp [last]
            omega
          exact (Adj.reachable h1).trans (Adj.reachable h2)
        · exact Adj.reachable ((wheelSpanningTreeRight_adj_some_none m i).mpr hi)
    exact ⟨fun x y ↦ (hnone x).trans (hnone y).symm⟩
  let h : Option (Fin m) → ℕ := fun
    | none => 0
    | some i => if i.val = 0 then 2 else 1
  have hAcyc : (wheelSpanningTreeRight m).IsAcyclic := by
    refine isAcyclic_of_forall_adj_le_eq h ?_
    intro v u w hvu hvw hfu hfw
    rcases v with _ | i
    · rcases u with _ | ju
      · exact (wheelSpanningTreeRight_adj_none_none m hvu).elim
      · simp only [h] at hfu
        split_ifs at hfu <;> omega
    · by_cases hi : i.val = 0
      · rcases u with _ | ju <;> rcases w with _ | jw
        · exact ((wheelSpanningTreeRight_adj_some_none m i).mp hvu hi).elim
        · exact ((wheelSpanningTreeRight_adj_some_none m i).mp hvu hi).elim
        · exact ((wheelSpanningTreeRight_adj_some_none m i).mp hvw hi).elim
        · rw [wheelSpanningTreeRight_adj_some_some] at hvu hvw
          rcases hvu.2 with ⟨_, hju⟩ | ⟨_hju0, _⟩ <;>
            rcases hvw.2 with ⟨_, hjw⟩ | ⟨_hjw0, _⟩
          · exact congrArg some (Fin.ext (by omega))
          · omega
          · omega
          · omega
      · rcases u with _ | ju <;> rcases w with _ | jw
        · rfl
        · rw [wheelSpanningTreeRight_adj_some_some] at hvw
          rcases hvw.2 with ⟨hi0, _⟩ | ⟨hjw0, _⟩
          · exact (hi hi0).elim
          · simp only [h, hi, hjw0, ↓reduceIte] at hfw
            omega
        · rw [wheelSpanningTreeRight_adj_some_some] at hvu
          rcases hvu.2 with ⟨hi0, _⟩ | ⟨hju0, _⟩
          · exact (hi hi0).elim
          · simp only [h, hi, hju0, ↓reduceIte] at hfu
            omega
        · rw [wheelSpanningTreeRight_adj_some_some] at hvu
          rcases hvu.2 with ⟨hi0, _⟩ | ⟨hju0, _⟩
          · exact (hi hi0).elim
          · simp only [h, hi, hju0, ↓reduceIte] at hfu
            omega
  exact ⟨hConn, hAcyc⟩

/-- `wheelSpanningTreeLeft m` is a spanning subgraph of `wheelGraph m`. -/
theorem wheelSpanningTreeLeft_le_wheelGraph (m : ℕ) :
    wheelSpanningTreeLeft m ≤ wheelGraph m := by
  intro x y hxy
  rcases x with _ | i <;> rcases y with _ | j
  · exact (wheelSpanningTreeLeft_adj_none_none m hxy).elim
  · exact wheelGraph_adj_none_some m j
  · exact wheelGraph_adj_some_none m i
  · rw [wheelSpanningTreeLeft_adj_some_some] at hxy
    rw [wheelGraph_adj_some_some]
    exact pathGraph_le_cycleGraph (pathGraph_adj.mpr hxy)

/-- `wheelSpanningTreeRight m` is a spanning subgraph of `wheelGraph m`. -/
theorem wheelSpanningTreeRight_le_wheelGraph (m : ℕ) :
    wheelSpanningTreeRight m ≤ wheelGraph m := by
  intro x y hxy
  rcases x with _ | i <;> rcases y with _ | j
  · exact (wheelSpanningTreeRight_adj_none_none m hxy).elim
  · exact wheelGraph_adj_none_some m j
  · exact wheelGraph_adj_some_none m i
  · rw [wheelSpanningTreeRight_adj_some_some] at hxy
    obtain ⟨hm, hij⟩ := hxy
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
    rw [wheelGraph_adj_some_some, cycleGraph_adj]
    rcases hij with ⟨hi0, hjm⟩ | ⟨hj0, him⟩
    · left
      have hji : j + 1 = i := by
        ext
        simp [Fin.val_add, hi0, hjm, Nat.mod_eq_of_lt (by omega : 1 < k + 2)]
      exact sub_eq_of_eq_add (hji.symm.trans (add_comm j 1))
    · right
      have hij' : i + 1 = j := by
        ext
        simp [Fin.val_add, hj0, him, Nat.mod_eq_of_lt (by omega : 1 < k + 2)]
      exact sub_eq_of_eq_add (hij'.symm.trans (add_comm i 1))

/-- The two spanning trees `wheelSpanningTreeLeft m` and `wheelSpanningTreeRight m` cover
`wheelGraph m`. -/
theorem wheelSpanningTreeLeft_sup_wheelSpanningTreeRight (m : ℕ) :
    wheelSpanningTreeLeft m ⊔ wheelSpanningTreeRight m = wheelGraph m := by
  refine le_antisymm
    (sup_le (wheelSpanningTreeLeft_le_wheelGraph m) (wheelSpanningTreeRight_le_wheelGraph m)) ?_
  intro x y hxy
  rcases x with _ | i <;> rcases y with _ | j
  · exact (wheelGraph_adj_none_none m hxy).elim
  · rw [sup_adj]
    by_cases hj : j.val = 0
    · exact Or.inl ((wheelSpanningTreeLeft_adj_none_some m j).mpr hj)
    · exact Or.inr ((wheelSpanningTreeRight_adj_none_some m j).mpr hj)
  · rw [sup_adj]
    by_cases hi : i.val = 0
    · exact Or.inl ((wheelSpanningTreeLeft_adj_some_none m i).mpr hi)
    · exact Or.inr ((wheelSpanningTreeRight_adj_some_none m i).mpr hi)
  · rw [wheelGraph_adj_some_some] at hxy
    rw [sup_adj, wheelSpanningTreeLeft_adj_some_some, wheelSpanningTreeRight_adj_some_some]
    rcases m with _ | _ | k
    · exact i.elim0
    · exact (cycleGraph_one_adj hxy).elim
    · rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hxy with hji | hij
      · by_cases hi : i.val + 1 < k + 2
        · left
          left
          have hval := congrArg Fin.val hji
          simpa [Fin.val_add, Nat.mod_eq_of_lt hi,
            Nat.mod_eq_of_lt (by omega : 1 < k + 2)] using hval.symm
        · right
          refine ⟨by omega, Or.inr ⟨?_, by omega⟩⟩
          have hval := congrArg Fin.val hji
          have hi' : i.val + 1 = k + 2 := by omega
          simpa [Fin.val_add, hi', Nat.mod_eq_of_lt (by omega : 1 < k + 2)] using hval
      · by_cases hj : j.val + 1 < k + 2
        · left
          right
          have hval := congrArg Fin.val hij
          simpa [Fin.val_add, Nat.mod_eq_of_lt hj,
            Nat.mod_eq_of_lt (by omega : 1 < k + 2)] using hval.symm
        · right
          refine ⟨by omega, Or.inl ⟨?_, by omega⟩⟩
          have hval := congrArg Fin.val hij
          have hj' : j.val + 1 = k + 2 := by omega
          simpa [Fin.val_add, hj', Nat.mod_eq_of_lt (by omega : 1 < k + 2)] using hval

/-- Exact reduced arboricity of `wheelGraph m`: `1` for `2 ≤ m`, and `0` for `m < 2`. -/
theorem reducedArboricity_wheelGraph (m : ℕ) :
    reducedArboricity (wheelGraph m) = if 2 ≤ m then 1 else 0 := by
  split_ifs with hm
  · refine le_antisymm ?_ ?_
    · let F : Fin 2 → SimpleGraph (Option (Fin m)) :=
        Fin.cons (wheelSpanningTreeLeft m) (Fin.cons (wheelSpanningTreeRight m) Fin.elim0)
      have hAcyc : ∀ i, (F i).IsAcyclic := fun i ↦ by
        fin_cases i
        · exact (isTree_wheelSpanningTreeLeft m).isAcyclic
        · exact (isTree_wheelSpanningTreeRight hm).isAcyclic
      have hLe : ∀ i, F i ≤ wheelGraph m := fun i ↦ by
        fin_cases i
        · exact wheelSpanningTreeLeft_le_wheelGraph m
        · exact wheelSpanningTreeRight_le_wheelGraph m
      have hSup : ⨆ i, F i = wheelGraph m := by
        rw [← wheelSpanningTreeLeft_sup_wheelSpanningTreeRight m]
        ext u v
        simp only [iSup_adj, sup_adj]
        constructor
        · rintro ⟨i, hi⟩
          fin_cases i
          · exact Or.inl hi
          · exact Or.inr hi
        · rintro (h | h)
          · exact ⟨0, h⟩
          · exact ⟨1, h⟩
      exact reducedArboricity_le_of_cover F hAcyc hLe hSup
    · let f : Copy (cycleGraph 3) (wheelGraph m) :=
        { toHom :=
            { toFun := fun
                | 0 => none
                | 1 => some ⟨0, by omega⟩
                | 2 => some ⟨1, by omega⟩
              map_rel' := by
                intro a b hab
                fin_cases a <;> fin_cases b
                · simp at hab
                · exact wheelGraph_adj_none_some m _
                · exact wheelGraph_adj_none_some m _
                · exact wheelGraph_adj_some_none m _
                · simp at hab
                · exact (wheelGraph_adj_some_some m _ _).mpr
                    (pathGraph_le_cycleGraph (pathGraph_adj.mpr (Or.inl rfl)))
                · exact wheelGraph_adj_some_none m _
                · exact (wheelGraph_adj_some_some m _ _).mpr
                    (pathGraph_le_cycleGraph (pathGraph_adj.mpr (Or.inr rfl)))
                · simp at hab }
          injective' := by
            intro a b hab
            fin_cases a <;> fin_cases b <;> simp_all [Fin.ext_iff] }
      have h1 : reducedArboricity (cycleGraph 3) ≤ reducedArboricity (wheelGraph m) :=
        reducedArboricity_le_of_isContained ⟨f⟩
      rwa [reducedArboricity_cycleGraph_three] at h1
  · have hcard : ENat.card (Option (Fin m)) ≤ 2 := by
      let _ : Fintype (Option (Fin m)) := inferInstance
      rw [ENat.card_eq_coe_natCard, Nat.card_eq_fintype_card, Fintype.card_option,
        Fintype.card_fin]
      exact_mod_cast (by omega : m + 1 ≤ 2)
    exact reducedArboricity_eq_zero_iff_isAcyclic.mpr (IsAcyclic.of_card_le_two hcard)

/-- For `3 ≤ m`, `reducedArboricity (wheelGraph m) = 1`. -/
theorem reducedArboricity_wheelGraph_of_three_le {m : ℕ} (hm : 3 ≤ m) :
    reducedArboricity (wheelGraph m) = 1 := by
  simp [reducedArboricity_wheelGraph, (by omega : 2 ≤ m)]

/-- Exact reduced arboricity of `(⊤ : SimpleGraph (Fin 1)).join (cycleGraph m)`:
`1` for `2 ≤ m`, and `0` for `m < 2`. -/
theorem reducedArboricity_top_fin_one_join_cycleGraph (m : ℕ) :
    reducedArboricity ((⊤ : SimpleGraph (Fin 1)).join (cycleGraph m)) =
      if 2 ≤ m then 1 else 0 := by
  rw [Iso.reducedArboricity_eq (topFinOneJoinCycleGraphIsoWheelGraph m),
    reducedArboricity_wheelGraph]

/-- For `3 ≤ m`, `reducedArboricity ((⊤ : SimpleGraph (Fin 1)).join (cycleGraph m)) = 1`. -/
theorem reducedArboricity_top_fin_one_join_cycleGraph_of_three_le {m : ℕ} (hm : 3 ≤ m) :
    reducedArboricity ((⊤ : SimpleGraph (Fin 1)).join (cycleGraph m)) = 1 := by
  simp [reducedArboricity_top_fin_one_join_cycleGraph, (by omega : 2 ≤ m)]

/-- Boundary witness `W_3 ≃g K_3`: `reducedArboricity (wheelGraph 2) = 1`. -/
theorem reducedArboricity_wheelGraph_two : reducedArboricity (wheelGraph 2) = 1 := by
  simp [reducedArboricity_wheelGraph]

/-- Concrete witness `W_5 = K_1 * C_4`: `reducedArboricity (wheelGraph 4) = 1`. -/
theorem reducedArboricity_wheelGraph_four : reducedArboricity (wheelGraph 4) = 1 :=
  reducedArboricity_wheelGraph_of_three_le (by decide)

end WheelDecomposition

end PaperLib.SimpleGraph
