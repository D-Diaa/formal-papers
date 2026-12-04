module

public import PaperLib.Combinatorics.Digraph.PhylogeneticNetwork.Defs
import PaperLib.Combinatorics.Digraph.PhylogeneticNetwork.Tree

/-!
# Phylogenetic Line Trees and Permutation Correspondence

This module formalizes the canonical line-tree construction `lineTreeOfPerm P` on
`LineTreeVertex α P.length := Unit ⊕ Fin P.length ⊕ Option α` for any duplicate-free spanning
permutation list `P : List α` over a finite alphabet `α` (`Option α` adds the bottom leaf
`none`), and proves the exact classification theorem `IsLineTree.existsUnique_iso_lineTreeOfPerm`:

1. **Line-tree construction** (`LineTreeVertex`, `lineTreeAdj`, `lineTreeOfPerm`):
   acyclic digraph with root `.inl ()` (outdegree `1`), spine nodes `.inr (.inl i)` (indegree `1`,
   outdegree `2` attached to `some P[i]` and either `.inr (.inl (i + 1))` or `none`), and leaves
   `.inr (.inr x)` (`lineTreeOfPerm_isTree`, `lineTreeOfPerm_isLineTree`).
2. **Cherries and permutation uniqueness** (`IsCherry`, `IsCherry.symm`, `Iso.isCherry_iff`,
   `lineTreeOfPerm_isCherry`):
   every line tree `T` on `Option α` whose bottom cherry is `{some a, none}` is isomorphic to
   `lineTreeOfPerm P` for a unique duplicate-free spanning list `P : List α`
   (`IsLineTree.existsUnique_iso_lineTreeOfPerm`).

## Main definitions

- `PaperLib.PhylogeneticNetwork.LineTreeVertex`
- `PaperLib.PhylogeneticNetwork.lineTreeAdj`
- `PaperLib.PhylogeneticNetwork.lineTreeOfPerm`
- `PaperLib.PhylogeneticNetwork.IsCherry`

## Main results

- `PaperLib.PhylogeneticNetwork.lineTreeOfPerm_adj`
- `PaperLib.PhylogeneticNetwork.lineTreeOfPerm_root`
- `PaperLib.PhylogeneticNetwork.lineTreeOfPerm_taxonVertex`
- `PaperLib.PhylogeneticNetwork.lineTreeOfPerm_isTree`
- `PaperLib.PhylogeneticNetwork.lineTreeOfPerm_isLineTree`
- `PaperLib.PhylogeneticNetwork.IsCherry.symm`
- `PaperLib.PhylogeneticNetwork.Iso.isCherry_iff`
- `PaperLib.PhylogeneticNetwork.lineTreeOfPerm_isCherry`
- `PaperLib.PhylogeneticNetwork.IsLineTree.existsUnique_iso_lineTreeOfPerm`

## References

- A. Dress, K. T. Huber, J. Koolen, V. Moulton, and A. Spillner, *Basic Phylogenetic
  Combinatorics*, Cambridge University Press, 2011. DOI: `10.1017/cbo9781139019767`.
- G. Cardona, F. Rossello, and G. Valiente, *Comparison of tree-child phylogenetic networks*,
  IEEE/ACM Trans. Comput. Biol. Bioinform. **6** (2009), no. 4, 552–569.
  DOI: `10.1109/tcbb.2007.70270`.
- M. Bordewich and C. Semple, *Determining phylogenetic networks from inter-taxa distances*,
  J. Math. Biol. **73** (2015), no. 2, 283–303. DOI: `10.1007/s00285-015-0950-8`.
- R. Janssen, M. Jones, P. L. Erdős, L. van Iersel, and C. Scornavacca, *Exploring the tiers
  of rooted phylogenetic network space using tail moves*, Bull. Math. Biol. **80** (2018),
  no. 8, 2177–2208. DOI: `10.1007/s11538-018-0452-0`.
-/

public section

open Finset Function Relation

namespace PaperLib.PhylogeneticNetwork

section LineTrees

/-- Canonical vertex type `Unit ⊕ Fin n ⊕ Option α` for the line tree associated to a
permutation of length `n` over an alphabet `α` (`none` represents the extra bottom leaf `ℓ`). -/
abbrev LineTreeVertex (α : Type*) (n : ℕ) := Unit ⊕ Fin n ⊕ Option α

/-- Directed adjacency relation for the line tree induced by a list `P : List α`. -/
def lineTreeAdj {α : Type*} (P : List α) (u v : LineTreeVertex α P.length) : Prop :=
  (u = .inl () ∧ ∃ h : 0 < P.length, v = .inr (.inl ⟨0, h⟩)) ∨
  (∃ i j : Fin P.length, u = .inr (.inl i) ∧ v = .inr (.inl j) ∧ i.1 + 1 = j.1) ∨
  (∃ i : Fin P.length, u = .inr (.inl i) ∧ v = .inr (.inr (some P[i]))) ∨
  (∃ h : 0 < P.length,
    u = .inr (.inl ⟨P.length - 1, Nat.sub_lt h Nat.zero_lt_one⟩) ∧ v = .inr (.inr none))

lemma lineTreeAdj_def {α : Type*} (P : List α) (u v : LineTreeVertex α P.length) :
    lineTreeAdj P u v =
      ((u = .inl () ∧ ∃ h : 0 < P.length, v = .inr (.inl ⟨0, h⟩)) ∨
       (∃ i j : Fin P.length, u = .inr (.inl i) ∧ v = .inr (.inl j) ∧ i.1 + 1 = j.1) ∨
       (∃ i : Fin P.length, u = .inr (.inl i) ∧ v = .inr (.inr (some P[i]))) ∨
       (∃ h : 0 < P.length,
         u = .inr (.inl ⟨P.length - 1, Nat.sub_lt h Nat.zero_lt_one⟩) ∧
           v = .inr (.inr none))) := by rfl

lemma lineTreeDigraph_isAcyclic {α : Type*} (P : List α) :
    ({ Adj := lineTreeAdj P } : Digraph (LineTreeVertex α P.length)).IsAcyclic := by
  let rank : LineTreeVertex α P.length → ℕ
    | .inl () => 0
    | .inr (.inl i) => i.1 + 1
    | .inr (.inr _) => P.length + 1
  have hlt : ∀ ⦃u v : LineTreeVertex α P.length⦄, lineTreeAdj P u v → rank u < rank v := by
    rintro u v (⟨rfl, _, rfl⟩ | ⟨i, j, rfl, rfl, hij⟩ | ⟨i, rfl, rfl⟩ | ⟨_, rfl, rfl⟩)
    · exact Nat.zero_lt_succ 0
    · simp only [rank]; omega
    · simp only [rank]; exact Nat.succ_lt_succ i.2
    · simp only [rank]; omega
  have htr : ∀ {u v}, TransGen (lineTreeAdj P) u v → rank u < rank v := fun huv ↦ by
    induction huv with
    | single hadj => exact hlt hadj
    | tail _ hadj ih => exact ih.trans (hlt hadj)
  exact fun v hv ↦ lt_irrefl (rank v) (htr hv)

lemma lineTree_index_bijective {α : Type*} [Fintype α] {P : List α}
    (hnd : P.Nodup) (hlen : P.length = Fintype.card α) :
    Function.Bijective (fun i : Fin P.length ↦ P[i]) := by
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, by simp [hlen]⟩
  intro i j hij
  exact (List.nodup_iff_injective_getElem.mp hnd) hij

lemma lineTree_inDegree_node {α : Type*} [Fintype α] (P : List α) (hpos : 0 < P.length)
    (j : Fin P.length) :
    ({ Adj := lineTreeAdj P } : Digraph (LineTreeVertex α P.length)).inDegree (.inr (.inl j)) =
      1 := by
  rw [Digraph.inDegree_def]
  by_cases hj : j.1 = 0
  · have hset : ({ Adj := lineTreeAdj P } : Digraph (LineTreeVertex α P.length)).inNeighborSet
        (.inr (.inl j)) = {.inl ()} := by
      ext u; simp only [Digraph.mem_inNeighborSet_iff, lineTreeAdj, Set.mem_singleton_iff]
      constructor
      · rintro (⟨rfl, _⟩ | ⟨_, j', _, hj', hij⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩)
        · rfl
        · cases hj'; omega
        · cases h
        · cases h
      · rintro rfl
        have hj0 : j = ⟨0, hpos⟩ := Fin.ext hj
        exact .inl ⟨rfl, hpos, by rw [hj0]⟩
    rw [hset, Set.ncard_singleton]
  · let prev : Fin P.length := ⟨j.1 - 1, by omega⟩
    have hset : ({ Adj := lineTreeAdj P } : Digraph (LineTreeVertex α P.length)).inNeighborSet
        (.inr (.inl j)) = {.inr (.inl prev)} := by
      ext u; simp only [Digraph.mem_inNeighborSet_iff, lineTreeAdj, Set.mem_singleton_iff]
      constructor
      · rintro (⟨_, _, h⟩ | ⟨i, j', rfl, hj', hij⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩)
        · cases h; exact absurd rfl hj
        · cases hj'; congr 2; exact Fin.ext (by dsimp [prev]; omega)
        · cases h
        · cases h
      · rintro rfl; exact .inr (.inl ⟨prev, j, rfl, rfl, by dsimp [prev]; omega⟩)
    rw [hset, Set.ncard_singleton]

/-- The canonical line tree `lineTreeOfPerm P` on `LineTreeVertex α P.length` with taxon labels
`Option α` (`some a` for `a : α` and `none` for the extra bottom leaf `ℓ`). -/
noncomputable def lineTreeOfPerm {α : Type*} [Fintype α] [DecidableEq α] (P : List α)
    (hnd : P.Nodup) (hlen : P.length = Fintype.card α) (hpos : 0 < P.length) :
    PhylogeneticNetwork (LineTreeVertex α P.length) (Option α) :=
  let D : Digraph (LineTreeVertex α P.length) := ⟨lineTreeAdj P⟩
  let r₀ : Fin P.length := ⟨0, hpos⟩
  let rLast : Fin P.length := ⟨P.length - 1, Nat.sub_lt hpos Nat.zero_lt_one⟩
  have hbij := lineTree_index_bijective hnd hlen
  have hout_root : D.outNeighborSet (.inl ()) = {.inr (.inl r₀)} := by
    ext v; simp only [Digraph.mem_outNeighborSet_iff, D, lineTreeAdj, Set.mem_singleton_iff]
    constructor
    · rintro (⟨_, _, rfl⟩ | ⟨_, _, h, _⟩ | ⟨_, h, _⟩ | ⟨_, h, _⟩) <;> try cases h
      rfl
    · rintro rfl; exact .inl ⟨trivial, hpos, rfl⟩
  have hout_node : ∀ i : Fin P.length, D.outNeighborSet (.inr (.inl i)) =
      if hi : i.1 + 1 < P.length then {.inr (.inl ⟨i.1 + 1, hi⟩), .inr (.inr (some P[i]))}
      else {.inr (.inr none), .inr (.inr (some P[i]))} := by
    intro i; ext v
    simp only [Digraph.mem_outNeighborSet_iff, D, lineTreeAdj]
    split_ifs with hi
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro (⟨h, _⟩ | ⟨i', j, hi', rfl, hij⟩ | ⟨i', hi', rfl⟩ | ⟨_, hi', rfl⟩)
        · cases h
        · cases hi'; left; congr 2; exact Fin.ext hij.symm
        · cases hi'; right; rfl
        · cases hi'; dsimp at hi; omega
      · rintro (rfl | rfl)
        · exact .inr (.inl ⟨i, ⟨i.1 + 1, hi⟩, rfl, rfl, rfl⟩)
        · exact .inr (.inr (.inl ⟨i, rfl, rfl⟩))
    · have hilast : i = rLast := Fin.ext (by dsimp [rLast]; omega)
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro (⟨h, _⟩ | ⟨i', j, hi', rfl, hij⟩ | ⟨i', hi', rfl⟩ | ⟨_, _, rfl⟩)
        · cases h
        · cases hi'; omega
        · cases hi'; right; rfl
        · left; rfl
      · rintro (rfl | rfl)
        · exact .inr (.inr (.inr ⟨hpos, by rw [hilast], rfl⟩))
        · exact .inr (.inr (.inl ⟨i, rfl, rfl⟩))
  have hout_leaf : ∀ x : Option α, D.outNeighborSet (.inr (.inr x)) = ∅ := fun x ↦ by
    ext v; simp only [Digraph.mem_outNeighborSet_iff, D, lineTreeAdj, Set.mem_empty_iff_false,
      iff_false]
    rintro (⟨h, _⟩ | ⟨_, _, h, _⟩ | ⟨_, h, _⟩ | ⟨_, h, _⟩) <;> cases h
  have hout_deg_node : ∀ i : Fin P.length, D.outDegree (.inr (.inl i)) = 2 := fun i ↦ by
    rw [Digraph.outDegree_def, hout_node i]
    split_ifs with hi
    · exact Set.ncard_pair (by intro h; cases h)
    · exact Set.ncard_pair (by intro h; cases h)
  have hout_deg_leaf : ∀ x : Option α, D.outDegree (.inr (.inr x)) = 0 := fun x ↦ by
    rw [Digraph.outDegree_def, hout_leaf x, Set.ncard_empty]
  have hin_root : D.inNeighborSet (.inl ()) = ∅ := by
    ext u; simp only [Digraph.mem_inNeighborSet_iff, D, lineTreeAdj, Set.mem_empty_iff_false,
      iff_false]
    rintro (⟨_, _, h⟩ | ⟨_, _, _, h, _⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩) <;> cases h
  have hin_leaf : ∀ x : Option α, D.inDegree (.inr (.inr x)) = 1 := fun x ↦ by
    rw [Digraph.inDegree_def]
    rcases x with _ | a
    · have hset : D.inNeighborSet (.inr (.inr none)) = {.inr (.inl rLast)} := by
        ext u; simp only [Digraph.mem_inNeighborSet_iff, D, lineTreeAdj, Set.mem_singleton_iff]
        constructor
        · rintro (⟨_, _, h⟩ | ⟨_, _, _, h, _⟩ | ⟨_, _, h⟩ | ⟨_, rfl, _⟩)
          · cases h
          · cases h
          · cases h
          · rfl
        · rintro rfl; exact .inr (.inr (.inr ⟨hpos, rfl, trivial⟩))
      rw [hset, Set.ncard_singleton]
    · obtain ⟨i₀, hi₀⟩ := hbij.2 a
      have hset : D.inNeighborSet (.inr (.inr (some a))) = {.inr (.inl i₀)} := by
        ext u; simp only [Digraph.mem_inNeighborSet_iff, D, lineTreeAdj, Set.mem_singleton_iff]
        constructor
        · rintro (⟨_, _, h⟩ | ⟨_, _, _, h, _⟩ | ⟨i, rfl, h'⟩ | ⟨_, _, h⟩)
          · cases h
          · cases h
          · dsimp only at hi₀
            congr 2
            exact hbij.1 ((Option.some.inj (Sum.inr.inj (Sum.inr.inj h'))).symm.trans hi₀.symm)
          · cases h
        · rintro rfl; dsimp only at hi₀; exact .inr (.inr (.inl ⟨i₀, rfl, by rw [hi₀]⟩))
      rw [hset, Set.ncard_singleton]
  { digraph := D
    root := .inl ()
    leafEquiv :=
      { toFun := fun ⟨v, hv⟩ ↦ match v with
          | .inl () => absurd hv (by
              rw [Digraph.outDegree_def, hout_root, Set.ncard_singleton]; decide)
          | .inr (.inl i) => absurd hv (by rw [hout_deg_node i]; decide)
          | .inr (.inr x) => x
        invFun := fun x ↦ ⟨.inr (.inr x), hout_deg_leaf x⟩
        left_inv := fun ⟨v, hv⟩ ↦ by
          rcases v with u | i | x
          · cases u
            exact absurd hv (by rw [Digraph.outDegree_def, hout_root, Set.ncard_singleton]; decide)
          · exact absurd hv (by rw [hout_deg_node i]; decide)
          · rfl
        right_inv := fun _ ↦ rfl }
    isAcyclic := lineTreeDigraph_isAcyclic P
    inDegree_root := by rw [Digraph.inDegree_def, hin_root, Set.ncard_empty]
    outDegree_root := by rw [Digraph.outDegree_def, hout_root, Set.ncard_singleton]
    reachable_from_root := fun v ↦ by
      have hnode : ∀ k : ℕ, ∀ hk : k < P.length,
          ReflTransGen D.Adj (.inl ()) (.inr (.inl ⟨k, hk⟩)) := fun k ↦ by
        induction k with
        | zero => intro hk; exact .single (.inl ⟨rfl, hk, rfl⟩)
        | succ k ih =>
          intro hk
          exact (ih (Nat.lt_of_succ_lt hk)).tail (.inr (.inl ⟨⟨k, Nat.lt_of_succ_lt hk⟩,
            ⟨k + 1, hk⟩, rfl, rfl, rfl⟩))
      rcases v with u | i | x
      · cases u; exact .refl
      · exact hnode i.1 i.2
      · rcases x with _ | a
        · exact (hnode rLast.1 rLast.2).tail (.inr (.inr (.inr ⟨hpos, rfl, rfl⟩)))
        · obtain ⟨i₀, hi₀⟩ := hbij.2 a
          dsimp only at hi₀
          exact (hnode i₀.1 i₀.2).tail (.inr (.inr (.inl ⟨i₀, rfl, by rw [hi₀]⟩)))
    inDegree_leaf := fun v hv ↦ by
      rcases v with u | i | x
      · cases u
        exact absurd hv (by rw [Digraph.outDegree_def, hout_root, Set.ncard_singleton]; decide)
      · exact absurd hv (by rw [hout_deg_node i]; decide)
      · exact hin_leaf x
    node_dichotomy := fun v hr hout ↦ by
      rcases v with u | i | x
      · cases u; exact absurd rfl hr
      · exact .inl ⟨lineTree_inDegree_node P hpos i, hout_deg_node i⟩
      · exact absurd (hout_deg_leaf x) hout }

@[simp] theorem lineTreeOfPerm_adj {α : Type*} [Fintype α] [DecidableEq α] (P : List α)
    (hnd : P.Nodup) (hlen : P.length = Fintype.card α) (hpos : 0 < P.length)
    (u v : LineTreeVertex α P.length) :
    (lineTreeOfPerm P hnd hlen hpos).digraph.Adj u v ↔ lineTreeAdj P u v := by rfl

@[simp] theorem lineTreeOfPerm_root {α : Type*} [Fintype α] [DecidableEq α] (P : List α)
    (hnd : P.Nodup) (hlen : P.length = Fintype.card α) (hpos : 0 < P.length) :
    (lineTreeOfPerm P hnd hlen hpos).root = .inl () := by rfl

@[simp] theorem lineTreeOfPerm_taxonVertex {α : Type*} [Fintype α] [DecidableEq α] (P : List α)
    (hnd : P.Nodup) (hlen : P.length = Fintype.card α) (hpos : 0 < P.length) (x : Option α) :
    (lineTreeOfPerm P hnd hlen hpos).taxonVertex x = .inr (.inr x) := by rfl

/-- Every `lineTreeOfPerm P` is a phylogenetic tree. -/
theorem lineTreeOfPerm_isTree {α : Type*} [Fintype α] [DecidableEq α] (P : List α)
    (hnd : P.Nodup) (hlen : P.length = Fintype.card α) (hpos : 0 < P.length) :
    (lineTreeOfPerm P hnd hlen hpos).IsTree := by
  rw [isTree_iff]
  intro v hv
  rw [isReticulate_iff] at hv
  rcases v with u | i | x
  · cases u
    have hr := (lineTreeOfPerm P hnd hlen hpos).inDegree_root
    rw [lineTreeOfPerm_root] at hr
    rw [hr] at hv; exact absurd hv (by decide)
  · have hin := lineTree_inDegree_node P hpos i
    have hin' : (lineTreeOfPerm P hnd hlen hpos).digraph.inDegree (.inr (.inl i)) = 1 := hin
    omega
  · have hl' : (lineTreeOfPerm P hnd hlen hpos).IsLeaf (.inr (.inr x)) :=
      lineTreeOfPerm_taxonVertex P hnd hlen hpos x ▸
        (lineTreeOfPerm P hnd hlen hpos).isLeaf_taxonVertex x
    rw [hl'.inDegree_eq_one] at hv; omega

/-- Every `lineTreeOfPerm P` is a line tree. -/
theorem lineTreeOfPerm_isLineTree {α : Type*} [Fintype α] [DecidableEq α] (P : List α)
    (hnd : P.Nodup) (hlen : P.length = Fintype.card α) (hpos : 0 < P.length) :
    (lineTreeOfPerm P hnd hlen hpos).IsLineTree := by
  rw [isLineTree_iff]
  refine ⟨lineTreeOfPerm_isTree P hnd hlen hpos, fun v hv ↦ ?_⟩
  rcases v with u | i | x
  · cases u; exact absurd rfl hv.ne_root
  · refine ⟨.inr (.inr (some P[i])), ?_, ?_⟩
    · rw [lineTreeOfPerm_adj]; exact .inr (.inr (.inl ⟨i, rfl, rfl⟩))
    · exact lineTreeOfPerm_taxonVertex P hnd hlen hpos (some P[i]) ▸
        (lineTreeOfPerm P hnd hlen hpos).isLeaf_taxonVertex _
  · exact absurd ((lineTreeOfPerm_taxonVertex P hnd hlen hpos x) ▸
      (lineTreeOfPerm P hnd hlen hpos).isLeaf_taxonVertex x) hv.not_isLeaf

/-- Two distinct taxa `x, y : X` form a cherry in `N` if their taxon vertices share a common
parent vertex. -/
def IsCherry {V X : Type*} [Fintype V] [DecidableEq V] (N : PhylogeneticNetwork V X) (x y : X) :
    Prop :=
  x ≠ y ∧ ∃ v : V, N.digraph.Adj v (N.taxonVertex x) ∧ N.digraph.Adj v (N.taxonVertex y)

lemma isCherry_def {V X : Type*} [Fintype V] [DecidableEq V] (N : PhylogeneticNetwork V X)
    (x y : X) : N.IsCherry x y = (x ≠ y ∧ ∃ v : V, N.digraph.Adj v (N.taxonVertex x) ∧
      N.digraph.Adj v (N.taxonVertex y)) := by rfl

@[grind =] theorem isCherry_iff {V X : Type*} [Fintype V] [DecidableEq V]
    {N : PhylogeneticNetwork V X} {x y : X} : N.IsCherry x y ↔
      x ≠ y ∧ ∃ v : V, N.digraph.Adj v (N.taxonVertex x) ∧ N.digraph.Adj v (N.taxonVertex y) := by
  rfl

theorem IsCherry.symm {V X : Type*} [Fintype V] [DecidableEq V] {N : PhylogeneticNetwork V X}
    {x y : X} (h : N.IsCherry x y) : N.IsCherry y x := by
  exact ⟨h.1.symm, let ⟨v, hx, hy⟩ := h.2; ⟨v, hy, hx⟩⟩

theorem Iso.isCherry_iff {V W X : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {N₁ : PhylogeneticNetwork V X} {N₂ : PhylogeneticNetwork W X} (φ : N₁.Iso N₂) (x y : X) :
    N₂.IsCherry x y ↔ N₁.IsCherry x y := by
  simp only [PhylogeneticNetwork.isCherry_iff]
  refine and_congr_right fun _ ↦ ⟨fun ⟨w, hw1, hw2⟩ ↦ ?_, fun ⟨v, hv1, hv2⟩ ↦ ?_⟩
  · refine ⟨φ.symm w, ?_, ?_⟩
    · rw [← φ.adj_iff, φ.apply_symm_apply, φ.map_taxonVertex]; exact hw1
    · rw [← φ.adj_iff, φ.apply_symm_apply, φ.map_taxonVertex]; exact hw2
  · refine ⟨φ v, ?_, ?_⟩
    · rw [← φ.map_taxonVertex, φ.adj_iff]; exact hv1
    · rw [← φ.map_taxonVertex, φ.adj_iff]; exact hv2

/-- In `lineTreeOfPerm P`, the last letter `P[P.length - 1]` and `none` form a cherry. -/
theorem lineTreeOfPerm_isCherry {α : Type*} [Fintype α] [DecidableEq α] (P : List α)
    (hnd : P.Nodup) (hlen : P.length = Fintype.card α) (hpos : 0 < P.length) :
    (lineTreeOfPerm P hnd hlen hpos).IsCherry
      (some (P[P.length - 1]'(Nat.sub_lt hpos Nat.zero_lt_one))) none := by
  refine ⟨by simp, ⟨.inr (.inl ⟨P.length - 1, Nat.sub_lt hpos Nat.zero_lt_one⟩), ?_, ?_⟩⟩
  · rw [lineTreeOfPerm_adj, lineTreeOfPerm_taxonVertex]
    exact .inr (.inr (.inl ⟨⟨P.length - 1, Nat.sub_lt hpos Nat.zero_lt_one⟩, rfl, rfl⟩))
  · rw [lineTreeOfPerm_adj, lineTreeOfPerm_taxonVertex]
    exact .inr (.inr (.inr ⟨hpos, rfl, rfl⟩))

private lemma lineTreeOfPerm_iso_eq {α : Type*} [Fintype α] [DecidableEq α]
    {P Q : List α} (hndP : P.Nodup) (hlenP : P.length = Fintype.card α) (hposP : 0 < P.length)
    (hndQ : Q.Nodup) (hlenQ : Q.length = Fintype.card α) (hposQ : 0 < Q.length)
    (φ : (lineTreeOfPerm P hndP hlenP hposP).Iso (lineTreeOfPerm Q hndQ hlenQ hposQ)) :
    P = Q := by
  have hlen : P.length = Q.length := hlenP.trans hlenQ.symm
  have hnot_leaf : ∀ (i : Fin P.length) (x : Option α), φ (.inr (.inl i)) ≠ .inr (.inr x) := by
    intro i x heq
    have htax : φ (.inr (.inr x)) = .inr (.inr x) := by
      simpa [lineTreeOfPerm_taxonVertex] using φ.map_taxonVertex x
    cases φ.toIso.injective (heq.trans htax.symm)
  have hspine : ∀ (k : ℕ) (hkP : k < P.length),
      φ (.inr (.inl ⟨k, hkP⟩)) = .inr (.inl ⟨k, hlen ▸ hkP⟩) := by
    intro k
    induction k with
    | zero =>
      intro hkP
      have hadj : (lineTreeOfPerm P hndP hlenP hposP).digraph.Adj
          (.inl ()) (.inr (.inl ⟨0, hkP⟩)) := by
        rw [lineTreeOfPerm_adj]; exact .inl ⟨rfl, hkP, rfl⟩
      have hadjQ := φ.adj_iff.mpr hadj
      have hroot : φ (.inl ()) = .inl () := by simpa [lineTreeOfPerm_root] using φ.map_root
      rw [hroot, lineTreeOfPerm_adj] at hadjQ
      rcases hadjQ with ⟨_, _, h⟩ | ⟨_, _, h, _⟩ | ⟨_, h, _⟩ | ⟨_, h, _⟩ <;> try cases h
      exact h
    | succ k ih =>
      intro hkP
      have hkP' : k < P.length := Nat.lt_of_succ_lt hkP
      have hadj : (lineTreeOfPerm P hndP hlenP hposP).digraph.Adj
          (.inr (.inl ⟨k, hkP'⟩)) (.inr (.inl ⟨k + 1, hkP⟩)) := by
        rw [lineTreeOfPerm_adj]; exact .inr (.inl ⟨⟨k, hkP'⟩, ⟨k + 1, hkP⟩, rfl, rfl, rfl⟩)
      have hadjQ := φ.adj_iff.mpr hadj
      rw [ih hkP', lineTreeOfPerm_adj] at hadjQ
      rcases hadjQ with ⟨h, _⟩ | ⟨i, j, hi, hj, hij⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩
      · cases h
      · cases hi; rw [hj]; congr 2; exact Fin.ext hij.symm
      · exact absurd h (hnot_leaf _ _)
      · exact absurd h (hnot_leaf _ _)
  refine List.ext_getElem hlen fun k hkP hkQ ↦ ?_
  have hadj : (lineTreeOfPerm P hndP hlenP hposP).digraph.Adj
      (.inr (.inl ⟨k, hkP⟩)) (.inr (.inr (some P[k]))) := by
    rw [lineTreeOfPerm_adj]; exact .inr (.inr (.inl ⟨⟨k, hkP⟩, rfl, rfl⟩))
  have hadjQ := φ.adj_iff.mpr hadj
  have htax : φ (.inr (.inr (some P[k]))) = .inr (.inr (some P[k])) := by
    simpa [lineTreeOfPerm_taxonVertex] using φ.map_taxonVertex (some P[k])
  rw [hspine k hkP, htax, lineTreeOfPerm_adj] at hadjQ
  rcases hadjQ with ⟨h, _⟩ | ⟨_, _, _, h, _⟩ | ⟨i, hi, h⟩ | ⟨_, _, h⟩ <;> try cases h
  cases hi
  exact Option.some.inj (Sum.inr.inj (Sum.inr.inj h))

private lemma list_getElem_zero_of_head? {β : Type*} {L : List β} {a : β}
    (h : L.head? = some a) (hpos : 0 < L.length) : L[0]'hpos = a := by
  cases L with
  | nil => simp at h
  | cons x _ => exact Option.some.inj (by simpa using h)

private lemma list_getElem_last_of_getLast? {β : Type*} {L : List β} {a : β}
    (h : L.getLast? = some a) (hpos : 0 < L.length) :
    L[L.length - 1]'(Nat.sub_lt hpos Nat.zero_lt_one) = a := by
  rw [← Option.some_inj, ← List.getElem?_eq_getElem (Nat.sub_lt hpos Nat.zero_lt_one),
    ← List.getLast?_eq_getElem?]
  exact h

private lemma lineTree_internal_on_spine_path {V α : Type*} [Fintype V] [DecidableEq V]
    {T : PhylogeneticNetwork V (Option α)} (hLine : T.IsLineTree) {v_last : V}
    (hnl_last : ¬ T.IsLeaf v_last)
    (hlast_leaf : ∀ c : V, T.digraph.Adj v_last c → T.IsLeaf c) {u : V} (hnl_u : ¬ T.IsLeaf u) :
    u ∈ T.pathFromTo hLine.isTree (T.isBelow_root v_last) := by
  have hT := hLine.isTree
  set Ppath := T.pathFromTo hT (T.isBelow_root v_last)
  have hPpath : T.digraph.IsDirectedPathFromTo Ppath T.root v_last :=
    T.isDirectedPathFromTo_pathFromTo hT (T.isBelow_root v_last)
  set Q := T.pathFromTo hT (T.isBelow_root u)
  have hQ : T.digraph.IsDirectedPathFromTo Q T.root u :=
    T.isDirectedPathFromTo_pathFromTo hT (T.isBelow_root u)
  have hmem_prefix : ∀ k : ℕ, ∀ hk : k < Q.length, Q[k] ∈ Ppath ∧ T.IsBelow v_last Q[k] := by
    intro k
    induction k with
    | zero =>
      intro hk
      rw [list_getElem_zero_of_head? hQ.2.1 hk]
      exact ⟨List.mem_of_head? hPpath.2.1, T.isBelow_root v_last⟩
    | succ k ih =>
      intro hk
      obtain ⟨hkP, hk_bel⟩ := ih (Nat.lt_of_succ_lt hk)
      have hadj_q : T.digraph.Adj Q[k] Q[k + 1] := List.isChain_iff_getElem.mp hQ.1.isChain k hk
      have hnl_next : ¬ T.IsLeaf Q[k + 1] := by
        by_cases hlast_q : k + 1 = Q.length - 1
        · have heq : Q[k + 1] = u := by
            have hl := list_getElem_last_of_getLast? hQ.2.2 hQ.1.length_pos
            simpa [hlast_q] using hl
          rwa [heq]
        · intro hl
          have hk2 : (k + 1) + 1 < Q.length := by omega
          have hadj2 := List.isChain_iff_getElem.mp hQ.1.isChain (k + 1) hk2
          rw [isLeaf_iff, Digraph.outDegree_eq_zero_iff] at hl; exact hl _ hadj2
      have hne_last : Q[k] ≠ v_last := fun heq ↦ hnl_next (hlast_leaf _ (heq ▸ hadj_q))
      obtain ⟨c, hqc, hc_bel⟩ := isBelow_child_of_isBelow_ne hk_bel hne_last.symm
      have hc_eq : Q[k + 1] = c := by
        by_cases hkr : Q[k] = T.root
        · rw [hkr] at hadj_q hqc; obtain ⟨_, _, hu⟩ := T.existsUnique_adj_root
          exact (hu _ hadj_q).trans (hu _ hqc).symm
        · have hnl_k : ¬ T.IsLeaf Q[k] := fun hl ↦ by
            rw [isLeaf_iff, Digraph.outDegree_eq_zero_iff] at hl; exact hl _ hadj_q
          have htk := hT.isTreeNode_of_ne_root_of_not_isLeaf hkr hnl_k
          obtain ⟨l, hql, hll⟩ := (isLineTree_iff.mp hLine).2 Q[k] htk
          obtain ⟨c₁, c₂, _, hset⟩ := htk.exists_children
          have hc_nl : ¬ T.IsLeaf c := fun hl ↦ hnl_last (hl.eq_of_isBelow hc_bel ▸ hl)
          have hm1 : Q[k + 1] ∈ ({c₁, c₂} : Set V) := by
            rw [← hset]; exact Digraph.mem_outNeighborSet_iff.mpr hadj_q
          have hm2 : c ∈ ({c₁, c₂} : Set V) := by
            rw [← hset]; exact Digraph.mem_outNeighborSet_iff.mpr hqc
          have hml : l ∈ ({c₁, c₂} : Set V) := by
            rw [← hset]; exact Digraph.mem_outNeighborSet_iff.mpr hql
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm1 hm2 hml
          rcases hml with rfl | rfl <;> rcases hm1 with h1 | h1 <;> rcases hm2 with h2 | h2
          all_goals first
            | exact h1.trans h2.symm
            | (rw [← h1] at hll; exact absurd hll hnl_next)
            | (rw [← h2] at hll; exact absurd hll hc_nl)
      rw [hc_eq]
      exact ⟨(T.mem_pathFromTo_iff hT (T.isBelow_root v_last)).mpr
        ⟨(isBelow_of_adj hqc).trans ((T.mem_pathFromTo_iff hT _).mp hkP).1, hc_bel⟩, hc_bel⟩
  rw [← list_getElem_last_of_getLast? hQ.2.2 hQ.1.length_pos]
  exact (hmem_prefix (Q.length - 1) (Nat.sub_lt hQ.1.length_pos Nat.zero_lt_one)).1

/-- **Line-tree characterization**: any line tree `T` on `Option α` with lowest cherry
`{some a_last, none}` is isomorphic to `lineTreeOfPerm P` for a unique permutation list `P`. -/
theorem IsLineTree.existsUnique_iso_lineTreeOfPerm {V α : Type*} [Fintype V] [DecidableEq V]
    [Fintype α] [DecidableEq α] {T : PhylogeneticNetwork V (Option α)} (hLine : T.IsLineTree)
    (hCherry : ∃ a : α, T.IsCherry (some a) none) :
    ∃! P : List α, ∃ (hnd : P.Nodup) (hlen : P.length = Fintype.card α) (hpos : 0 < P.length),
      Nonempty (T.Iso (lineTreeOfPerm P hnd hlen hpos)) := by
  have hT := hLine.isTree
  obtain ⟨a_last, -, v_last, hadj_last, hadj_none⟩ := hCherry
  have hnl_last : ¬ T.IsLeaf v_last := fun hl ↦ by
    rw [isLeaf_iff, Digraph.outDegree_eq_zero_iff] at hl; exact hl _ hadj_none
  have hne_tax : T.taxonVertex (some a_last) ≠ T.taxonVertex none := by
    intro h; cases T.taxonVertex.injective h
  have hnr_last : v_last ≠ T.root := by
    rintro rfl; obtain ⟨_, _, huniq⟩ := T.existsUnique_adj_root
    exact hne_tax ((huniq _ hadj_last).trans (huniq _ hadj_none).symm)
  have ht_last := hT.isTreeNode_of_ne_root_of_not_isLeaf hnr_last hnl_last
  have hout_last : T.digraph.outNeighborSet v_last =
      {T.taxonVertex (some a_last), T.taxonVertex none} := by
    obtain ⟨c₁, c₂, _, hset⟩ := ht_last.exists_children
    have hm1 : T.taxonVertex (some a_last) ∈ ({c₁, c₂} : Set V) := by
      rw [← hset]; exact Digraph.mem_outNeighborSet_iff.mpr hadj_last
    have hm2 : T.taxonVertex none ∈ ({c₁, c₂} : Set V) := by
      rw [← hset]; exact Digraph.mem_outNeighborSet_iff.mpr hadj_none
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm1 hm2
    rw [hset]
    rcases hm1 with rfl | rfl <;> rcases hm2 with h2 | h2
    · exact absurd h2.symm hne_tax
    · rw [h2]
    · rw [h2, Set.pair_comm]
    · exact absurd h2.symm hne_tax
  have hlast_leaf : ∀ c : V, T.digraph.Adj v_last c → T.IsLeaf c := fun c hc ↦ by
    have hm : c ∈ ({T.taxonVertex (some a_last), T.taxonVertex none} : Set V) := by
      rw [← hout_last]; exact Digraph.mem_outNeighborSet_iff.mpr hc
    rcases hm with rfl | rfl <;> exact T.isLeaf_taxonVertex _
  set Ppath := T.pathFromTo hT (T.isBelow_root v_last)
  have hPpath : T.digraph.IsDirectedPathFromTo Ppath T.root v_last :=
    T.isDirectedPathFromTo_pathFromTo hT (T.isBelow_root v_last)
  have hinternal_on_path : ∀ u : V, ¬ T.IsLeaf u → u ∈ Ppath := fun _ hnl ↦
    lineTree_internal_on_spine_path hLine hnl_last hlast_leaf hnl
  set spine := Ppath.tail
  have hPcons : Ppath = T.root :: spine := by
    cases hP_eq : Ppath with
    | nil => exact absurd hP_eq hPpath.1.ne_nil
    | cons a t =>
      have ha : a = T.root := Option.some.inj (by simpa [hP_eq] using hPpath.2.1)
      subst ha; simp [spine, hP_eq]
  have hspine_ne : spine ≠ [] := by
    intro hnil; rw [hPcons, hnil] at hPpath
    exact hnr_last (Option.some.inj (by simpa using hPpath.2.2)).symm
  have hspine_nodup : spine.Nodup := (hPcons ▸ hPpath.1.nodup).of_cons
  have hsp_inj : ∀ {a b : ℕ} (ha : a < spine.length) (hb : b < spine.length),
      spine[a] = spine[b] → a = b := fun {a b} ha hb heq ↦
    Fin.ext_iff.mp ((List.nodup_iff_injective_getElem.mp hspine_nodup) (a₁ := ⟨a, ha⟩)
      (a₂ := ⟨b, hb⟩) heq)
  have hspine_mem_iff : ∀ v : V, v ∈ spine ↔ T.IsTreeNode v := fun v ↦ by
    constructor
    · intro hv
      have hvp : v ∈ Ppath := hPcons ▸ List.mem_cons_of_mem _ hv
      have hvr : v ≠ T.root := fun h ↦
        (List.nodup_cons.mp (hPcons ▸ hPpath.1.nodup)).1 (h ▸ hv)
      have hv_bel := ((T.mem_pathFromTo_iff hT (T.isBelow_root v_last)).mp hvp).2
      exact hT.isTreeNode_of_ne_root_of_not_isLeaf hvr
        (fun hl ↦ hnl_last (hl.eq_of_isBelow hv_bel ▸ hl))
    · intro htv
      have hvp := hinternal_on_path v htv.not_isLeaf
      rw [hPcons, List.mem_cons] at hvp
      exact hvp.resolve_left htv.ne_root
  have hroot_child : spine[0]'(List.length_pos_iff.mpr hspine_ne) ∈ spine := List.getElem_mem _
  have hadj_root_0 : T.digraph.Adj T.root (spine[0]'(List.length_pos_iff.mpr hspine_ne)) := by
    have hch := hPpath.1.isChain; rw [hPcons] at hch
    have hlen_sp0 : 0 + 1 < (T.root :: spine).length := by
      simp only [List.length_cons]; exact Nat.succ_lt_succ (List.length_pos_iff.mpr hspine_ne)
    simpa using List.isChain_iff_getElem.mp hch 0 hlen_sp0
  have hlast_spine : spine[spine.length - 1]'(Nat.sub_lt (List.length_pos_iff.mpr hspine_ne)
      Nat.zero_lt_one) = v_last := by
    have hl := hPpath.2.2
    rw [hPcons] at hl
    obtain ⟨s₀, st, hsp⟩ := List.exists_cons_of_ne_nil hspine_ne
    have hl' : spine.getLast? = some v_last := by simpa [hsp] using hl
    exact list_getElem_last_of_getLast? hl' (List.length_pos_iff.mpr hspine_ne)
  have hchain_spine : spine.IsChain T.digraph.Adj := (hPcons ▸ hPpath.1.isChain).tail
  have hstep_leaf : ∀ (i : Fin spine.length), i.1 + 1 < spine.length →
      ∃! a : α, T.digraph.Adj spine[i.1] (T.taxonVertex (some a)) := by
    intro i hi
    have hti := (hspine_mem_iff spine[i.1]).mp (List.getElem_mem _)
    have hadj_next : T.digraph.Adj spine[i.1] spine[i.1 + 1] :=
      List.isChain_iff_getElem.mp hchain_spine i.1 hi
    have hnl_next : ¬ T.IsLeaf spine[i.1 + 1] :=
      ((hspine_mem_iff spine[i.1 + 1]).mp (List.getElem_mem _)).not_isLeaf
    obtain ⟨l, htl, hll⟩ := (isLineTree_iff.mp hLine).2 spine[i.1] hti
    have hl_ne_none : l ≠ T.taxonVertex none := fun h ↦ by
      rw [h] at htl
      have hin1 : (T.digraph.inNeighborSet (T.taxonVertex none)).ncard = 1 := by
        rw [← Digraph.inDegree_def, (T.isLeaf_taxonVertex none).inDegree_eq_one]
      obtain ⟨p, hp⟩ := Set.ncard_eq_one.mp hin1
      have hp1 : spine[i.1] ∈ T.digraph.inNeighborSet (T.taxonVertex none) :=
        Digraph.mem_inNeighborSet_iff.mpr htl
      have hp2 : v_last ∈ T.digraph.inNeighborSet (T.taxonVertex none) :=
        Digraph.mem_inNeighborSet_iff.mpr hadj_none
      rw [hp, Set.mem_singleton_iff] at hp1 hp2
      have hidx := hsp_inj i.2 (Nat.sub_lt (List.length_pos_iff.mpr hspine_ne) Nat.zero_lt_one)
        ((hp1.trans hp2.symm).trans hlast_spine.symm)
      omega
    obtain ⟨x, hx, _⟩ := hll.existsUnique_taxon
    rcases x with _ | a
    · exact absurd hx.symm hl_ne_none
    · rw [← hx] at htl
      refine ⟨a, htl, fun a' ha' ↦ ?_⟩
      obtain ⟨c₁, c₂, _, hset⟩ := hti.exists_children
      have h1 : spine[i.1 + 1] ∈ ({c₁, c₂} : Set V) := by
        rw [← hset]; exact Digraph.mem_outNeighborSet_iff.mpr hadj_next
      have h2 : T.taxonVertex (some a) ∈ ({c₁, c₂} : Set V) := by
        rw [← hset]; exact Digraph.mem_outNeighborSet_iff.mpr htl
      have h3 : T.taxonVertex (some a') ∈ ({c₁, c₂} : Set V) := by
        rw [← hset]; exact Digraph.mem_outNeighborSet_iff.mpr ha'
      have hne_n : T.taxonVertex (some a) ≠ spine[i.1 + 1] := fun h ↦
        hnl_next (h ▸ T.isLeaf_taxonVertex _)
      have hne_n' : T.taxonVertex (some a') ≠ spine[i.1 + 1] := fun h ↦
        hnl_next (h ▸ T.isLeaf_taxonVertex _)
      have heqv : T.taxonVertex (some a') = T.taxonVertex (some a) := by
        rcases h1 with rfl | rfl <;> rcases h2 with h2' | h2' <;> rcases h3 with h3' | h3'
        all_goals first
          | exact h3'.trans h2'.symm
          | exact absurd h2' hne_n
          | exact absurd h3' hne_n'
      exact Option.some.inj (T.taxonVertex.injective heqv)
  let σOf : Fin spine.length → α := fun i ↦
    if hi : i.1 + 1 < spine.length then (hstep_leaf i hi).choose else a_last
  have hσ_adj : ∀ i : Fin spine.length,
      T.digraph.Adj spine[i.1] (T.taxonVertex (some (σOf i))) := by
    intro i; dsimp only [σOf]; split_ifs with hi
    · exact (hstep_leaf i hi).choose_spec.1
    · have hil : i.1 = spine.length - 1 := by omega
      simp only [hil, hlast_spine]; exact hadj_last
  have hσ_inj : Function.Injective σOf := by
    intro i j hij
    have hin1 : (T.digraph.inNeighborSet (T.taxonVertex (some (σOf i)))).ncard = 1 := by
      rw [← Digraph.inDegree_def, (T.isLeaf_taxonVertex _).inDegree_eq_one]
    obtain ⟨p, hp⟩ := Set.ncard_eq_one.mp hin1
    have hp1 : spine[i.1] ∈ T.digraph.inNeighborSet (T.taxonVertex (some (σOf i))) :=
      Digraph.mem_inNeighborSet_iff.mpr (hσ_adj i)
    have hp2 : spine[j.1] ∈ T.digraph.inNeighborSet (T.taxonVertex (some (σOf i))) :=
      Digraph.mem_inNeighborSet_iff.mpr (hij ▸ hσ_adj j)
    rw [hp, Set.mem_singleton_iff] at hp1 hp2
    exact Fin.ext (hsp_inj i.2 j.2 (hp1.trans hp2.symm))
  have hσ_surj : Function.Surjective σOf := by
    intro a
    have hpos_in : 0 < T.digraph.inDegree (T.taxonVertex (some a)) := by
      rw [(T.isLeaf_taxonVertex _).inDegree_eq_one]; decide
    obtain ⟨u, hua⟩ := Digraph.inDegree_pos_iff.mp hpos_in
    have hnl_u : ¬ T.IsLeaf u := fun hl ↦ by
      rw [isLeaf_iff, Digraph.outDegree_eq_zero_iff] at hl; exact hl _ hua
    have hu_path : u ∈ Ppath := hinternal_on_path u hnl_u
    have hu_nr : u ≠ T.root := by
      rintro rfl; obtain ⟨_, _, hu0⟩ := T.existsUnique_adj_root
      have heq := (hu0 _ hua).trans (hu0 _ hadj_root_0).symm
      exact ((hspine_mem_iff _).mp hroot_child).not_isLeaf (heq ▸ T.isLeaf_taxonVertex _)
    rw [hPcons, List.mem_cons] at hu_path
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp (hu_path.resolve_left hu_nr)
    refine ⟨⟨k, hk⟩, ?_⟩
    dsimp only [σOf]
    split_ifs with hk1
    · exact ((hstep_leaf ⟨k, hk⟩ hk1).choose_spec.2 a hua).symm
    · have hkl : k = spine.length - 1 := by omega
      have hsp_last : spine[k] = v_last := by simpa [hkl] using hlast_spine
      have hmem : T.taxonVertex (some a) ∈
          ({T.taxonVertex (some a_last), T.taxonVertex none} : Set V) := by
        rw [← hout_last, ← hsp_last]; exact Digraph.mem_outNeighborSet_iff.mpr hua
      rcases hmem with h1 | h1
      · exact (Option.some.inj (T.taxonVertex.injective h1)).symm
      · cases T.taxonVertex.injective h1
  let P : List α := List.ofFn σOf
  have hndP : P.Nodup := List.nodup_ofFn.mpr hσ_inj
  have hlenP : P.length = Fintype.card α := by
    rw [List.length_ofFn, ← Fintype.card_of_bijective ⟨hσ_inj, hσ_surj⟩, Fintype.card_fin]
  have hposP : 0 < P.length := by rw [List.length_ofFn]; exact List.length_pos_iff.mpr hspine_ne
  let L := lineTreeOfPerm P hndP hlenP hposP
  have hP_get : ∀ i : Fin P.length, P[i] = σOf ⟨i.1, by simpa [P] using i.2⟩ := fun i ↦ by
    simp [P]
  have hlen_sp : spine.length = P.length := (List.length_ofFn).symm
  have hlt_sp : ∀ {k : ℕ}, k < P.length → k < spine.length := fun hk ↦ by omega
  have hlt_P : ∀ {k : ℕ}, k < spine.length → k < P.length := fun hk ↦ by omega
  let toV : LineTreeVertex α P.length → V
    | .inl () => T.root
    | .inr (.inl i) => spine[i.1]'(hlt_sp i.2)
    | .inr (.inr x) => T.taxonVertex x
  have htoV_inj : Function.Injective toV := by
    rintro (u | i | x) (v | j | y) hEq
    · cases u; cases v; rfl
    · cases u; dsimp only [toV] at hEq
      exact absurd hEq.symm ((hspine_mem_iff _).mp (List.getElem_mem _)).ne_root
    · cases u; dsimp only [toV] at hEq
      exact absurd hEq.symm (T.isLeaf_taxonVertex _).ne_root
    · cases v; dsimp only [toV] at hEq
      exact absurd hEq ((hspine_mem_iff _).mp (List.getElem_mem _)).ne_root
    · dsimp only [toV] at hEq
      congr 2; exact Fin.ext (hsp_inj (hlt_sp i.2) (hlt_sp j.2) hEq)
    · dsimp only [toV] at hEq
      have hnl' : ¬ T.IsLeaf spine[i.1] := ((hspine_mem_iff _).mp (List.getElem_mem _)).not_isLeaf
      exact absurd (hEq ▸ T.isLeaf_taxonVertex y) hnl'
    · cases v; dsimp only [toV] at hEq
      exact absurd hEq (T.isLeaf_taxonVertex _).ne_root
    · dsimp only [toV] at hEq
      have hnl' : ¬ T.IsLeaf spine[j.1] := ((hspine_mem_iff _).mp (List.getElem_mem _)).not_isLeaf
      exact absurd (hEq.symm ▸ T.isLeaf_taxonVertex x) hnl'
    · dsimp only [toV] at hEq; congr 2; exact T.taxonVertex.injective hEq
  have htoV_surj : Function.Surjective toV := by
    intro v
    by_cases hr : v = T.root
    · exact ⟨.inl (), hr.symm⟩
    · by_cases hl : T.IsLeaf v
      · obtain ⟨x, hx, _⟩ := hl.existsUnique_taxon; exact ⟨.inr (.inr x), hx⟩
      · have hv_sp : v ∈ spine :=
          (hspine_mem_iff v).mpr (hT.isTreeNode_of_ne_root_of_not_isLeaf hr hl)
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hv_sp
        exact ⟨.inr (.inl ⟨k, hlt_P hk⟩), rfl⟩
  let e : LineTreeVertex α P.length ≃ V := Equiv.ofBijective toV ⟨htoV_inj, htoV_surj⟩
  have he_root : e (.inl ()) = T.root := rfl
  have he_node : ∀ i : Fin P.length, e (.inr (.inl i)) = spine[i.1]'(hlt_sp i.2) := fun _ ↦ rfl
  have he_leaf : ∀ x : Option α, e (.inr (.inr x)) = T.taxonVertex x := fun _ ↦ rfl
  have hno_out_leaf : ∀ (x : Option α) (w : V), ¬ T.digraph.Adj (e (.inr (.inr x))) w := by
    intro x w hadj
    rw [he_leaf] at hadj
    have hl := T.isLeaf_taxonVertex x
    rw [isLeaf_iff, Digraph.outDegree_eq_zero_iff] at hl
    exact hl w hadj
  have hadj_iff : ∀ a b : LineTreeVertex α P.length,
      L.digraph.Adj a b ↔ T.digraph.Adj (e a) (e b) := by
    intro a b
    constructor
    · intro hab
      rw [lineTreeOfPerm_adj] at hab
      rcases hab with ⟨rfl, _, rfl⟩ | ⟨i, j, rfl, rfl, hij⟩ | ⟨i, rfl, rfl⟩ | ⟨_, rfl, rfl⟩
      · rw [he_root, he_node]; exact hadj_root_0
      · rw [he_node, he_node]
        have hch := List.isChain_iff_getElem.mp hchain_spine i.1 (by omega)
        convert hch using 2; exact hij.symm
      · rw [he_node, he_leaf, hP_get i]; exact hσ_adj ⟨i.1, hlt_sp i.2⟩
      · rw [he_node, he_leaf]
        have hidx_last : P.length - 1 < spine.length := hlt_sp (Nat.sub_lt hposP Nat.zero_lt_one)
        have hsp_last : spine[P.length - 1]'hidx_last = v_last := by
          simpa [← hlen_sp] using hlast_spine
        rw [hsp_last]; exact hadj_none
    · intro hab
      rw [lineTreeOfPerm_adj]
      rcases a with u | i | x <;> rcases b with v | j | y
      · cases u; cases v; exact absurd hab (T.isAcyclic.isLoopless (e (.inl ())))
      · cases u; rw [he_root, he_node] at hab
        obtain ⟨_, _, hu⟩ := T.existsUnique_adj_root
        have heq := (hu _ hab).trans (hu _ hadj_root_0).symm
        have hj0 : j = ⟨0, hposP⟩ :=
          Fin.ext (hsp_inj (hlt_sp j.2) (List.length_pos_iff.mpr hspine_ne) heq)
        exact .inl ⟨rfl, hposP, by rw [hj0]⟩
      · cases u; rw [he_root, he_leaf] at hab
        obtain ⟨_, _, hu⟩ := T.existsUnique_adj_root
        have heq := (hu _ hab).trans (hu _ hadj_root_0).symm
        exact absurd (heq ▸ T.isLeaf_taxonVertex y)
          ((hspine_mem_iff _).mp hroot_child).not_isLeaf
      · cases v; rw [he_node, he_root] at hab
        have hpos0 : 0 < T.digraph.inDegree T.root := Digraph.inDegree_pos_iff.mpr ⟨_, hab⟩
        rw [T.inDegree_root] at hpos0; exact absurd hpos0 (by decide)
      · rw [he_node, he_node] at hab
        have hti := (hspine_mem_iff spine[i.1]).mp (List.getElem_mem _)
        by_cases hi1 : i.1 + 1 < spine.length
        · have hadj_n := List.isChain_iff_getElem.mp hchain_spine i.1 hi1
          have hσa := hσ_adj ⟨i.1, hlt_sp i.2⟩
          obtain ⟨c₁, c₂, _, hset⟩ := hti.exists_children
          have hm1 : spine[i.1 + 1] ∈ ({c₁, c₂} : Set V) := by
            rw [← hset]; exact Digraph.mem_outNeighborSet_iff.mpr hadj_n
          have hm2 : T.taxonVertex (some (σOf ⟨i.1, hlt_sp i.2⟩)) ∈ ({c₁, c₂} : Set V) := by
            rw [← hset]; exact Digraph.mem_outNeighborSet_iff.mpr hσa
          have hm3 : spine[j.1] ∈ ({c₁, c₂} : Set V) := by
            rw [← hset]; exact Digraph.mem_outNeighborSet_iff.mpr hab
          have hnl_j := ((hspine_mem_iff spine[j.1]).mp (List.getElem_mem _)).not_isLeaf
          have hne_s : T.taxonVertex (some (σOf ⟨i.1, hlt_sp i.2⟩)) ≠ spine[i.1 + 1] :=
            fun h ↦ ((hspine_mem_iff spine[i.1 + 1]).mp (List.getElem_mem _)).not_isLeaf
              (h ▸ T.isLeaf_taxonVertex _)
          have hne_sj : T.taxonVertex (some (σOf ⟨i.1, hlt_sp i.2⟩)) ≠ spine[j.1] :=
            fun h ↦ hnl_j (h ▸ T.isLeaf_taxonVertex _)
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm1 hm2 hm3
          have heq : spine[j.1] = spine[i.1 + 1] := by
            rcases hm1 with rfl | rfl <;> rcases hm2 with h2 | h2 <;> rcases hm3 with h3 | h3
            all_goals first
              | exact h3
              | exact absurd h2 hne_s
              | exact absurd (h2.trans h3.symm) hne_sj
          exact .inr (.inl ⟨i, j, rfl, rfl, (hsp_inj (hlt_sp j.2) hi1 heq).symm⟩)
        · have hil : i.1 = spine.length - 1 := by omega
          have hnl_j := ((hspine_mem_iff spine[j.1]).mp (List.getElem_mem _)).not_isLeaf
          have hsp_last : spine[i.1]'(hlt_sp i.2) = v_last := by simpa [hil] using hlast_spine
          rw [hsp_last] at hab
          exact absurd (hlast_leaf _ hab) hnl_j
      · rw [he_node, he_leaf] at hab
        rcases y with _ | a
        · have hin1 : (T.digraph.inNeighborSet (T.taxonVertex none)).ncard = 1 := by
            rw [← Digraph.inDegree_def, (T.isLeaf_taxonVertex none).inDegree_eq_one]
          obtain ⟨p, hp⟩ := Set.ncard_eq_one.mp hin1
          have hp1 : spine[i.1] ∈ T.digraph.inNeighborSet (T.taxonVertex none) :=
            Digraph.mem_inNeighborSet_iff.mpr hab
          have hp2 : v_last ∈ T.digraph.inNeighborSet (T.taxonVertex none) :=
            Digraph.mem_inNeighborSet_iff.mpr hadj_none
          rw [hp, Set.mem_singleton_iff] at hp1 hp2
          have hidx := hsp_inj (hlt_sp i.2)
            (Nat.sub_lt (List.length_pos_iff.mpr hspine_ne) Nat.zero_lt_one)
            ((hp1.trans hp2.symm).trans hlast_spine.symm)
          have heq : i = ⟨P.length - 1, Nat.sub_lt hposP Nat.zero_lt_one⟩ :=
            Fin.ext (hidx.trans (congrArg (· - 1) hlen_sp))
          exact .inr (.inr (.inr ⟨hposP, by rw [heq], rfl⟩))
        · have hin1 : (T.digraph.inNeighborSet (T.taxonVertex (some a))).ncard = 1 := by
            rw [← Digraph.inDegree_def, (T.isLeaf_taxonVertex (some a)).inDegree_eq_one]
          obtain ⟨p, hp⟩ := Set.ncard_eq_one.mp hin1
          obtain ⟨j₀, hj₀⟩ := hσ_surj a
          have hp1 : spine[i.1] ∈ T.digraph.inNeighborSet (T.taxonVertex (some a)) :=
            Digraph.mem_inNeighborSet_iff.mpr hab
          have hp2 : spine[j₀.1] ∈ T.digraph.inNeighborSet (T.taxonVertex (some a)) :=
            Digraph.mem_inNeighborSet_iff.mpr (hj₀ ▸ hσ_adj j₀)
          rw [hp, Set.mem_singleton_iff] at hp1 hp2
          have hij : i = ⟨j₀.1, hlt_P j₀.2⟩ :=
            Fin.ext (hsp_inj (hlt_sp i.2) j₀.2 (hp1.trans hp2.symm))
          have hPi : P[i] = a := by rw [hP_get i, hij]; exact hj₀
          exact .inr (.inr (.inl ⟨i, rfl, by rw [hPi]⟩))
      · exact absurd hab (hno_out_leaf x _)
      · exact absurd hab (hno_out_leaf x _)
      · exact absurd hab (hno_out_leaf x _)
  let φLT : L.Iso T :=
    { toIso := { toEquiv := e, map_rel_iff' := fun {a b} ↦ (hadj_iff a b).symm }
      map_root := rfl
      map_taxonVertex := fun x ↦ by
        change e (L.taxonVertex x) = T.taxonVertex x
        rw [lineTreeOfPerm_taxonVertex]; exact he_leaf x }
  refine ⟨P, ⟨hndP, hlenP, hposP, ⟨φLT.symm⟩⟩, ?_⟩
  rintro Q ⟨hndQ, hlenQ, hposQ, ⟨ψ⟩⟩
  exact (lineTreeOfPerm_iso_eq hndP hlenP hposP hndQ hlenQ hposQ (φLT.trans ψ)).symm

end LineTrees

end PaperLib.PhylogeneticNetwork
