/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.ExtremalGraphTheory.CliqueJoin
public import PaperLib.Combinatorics.ExtremalGraphTheory.TriangleLinkGraph

import CslibFrontier.Tactic.FinsetCard

/-!
# Small Matchings, the Erdős–Gallai Matching Bound for `ν ≤ 2`, and Extremal Constructions

This module develops extremal graph theory for graphs with small matching number (`ν(G) ≤ 1` and
`ν(G) ≤ 2`) and explicit parameterized extremal graph families certifying sharpness on canonical
`Mathlib` `SimpleGraph` and `PaperLib` (`SimpleGraph.HasMatchingOfSize`,
`SimpleGraph.maxMatchingSize`, `SimpleGraph.join`, `⊕g`) carriers. All results are proved under
standard Lean axioms.

1. **Classification of graphs with matching number at most `1`**: explicit endpoint
   characterizations `hasMatchingOfSize_two_iff` and `hasMatchingOfSize_three_iff`, the structural
   dichotomy `exists_common_vertex_or_subset_triangle_of_not_hasMatchingOfSize_two` (for nonempty
   `V`, every graph with no `2`-matching has all edges incident to a single vertex or supported on
   a `3`-vertex subset), and the resulting sharp edge bound `|E(G)| ≤ max 3 (|V| - 1)`.
2. **Erdős–Gallai matching theorem for matching number at most `2`**: every finite simple graph
   with `G.maxMatchingSize ≤ 2` satisfies `|E(G)| ≤ max 10 (2 * |V| - 3)`, and hence
   `|E(G)| ≤ 2 * |V| - 3` whenever `7 ≤ |V|`.
3. **Explicit extremal graph constructions**: the disjoint union
   `completeDisjointEmpty n m` ($K_n \sqcup \overline{K}_m$, with edge count `n.choose 2` and
   matching number `n / 2`, specializing at `(5, 1)` to $K_5 \sqcup K_1$ with `ν = 2` and
   `10 > 2 * 6 - 3` edges) and the complete join `completeJoinEmpty r s`
   ($K_r \vee \overline{K}_s$, with edge count `r.choose 2 + r * s` and matching number `r` for
   `r ≤ s`, specializing at `(2, 5)` to $K_2 \vee \overline{K}_5$ with `ν = 2` and
   `11 = 2 * 7 - 3` edges).

## Main definitions

- `PaperLib.SimpleGraph.completeDisjointEmpty`: the disjoint union $K_n \sqcup \overline{K}_m$
  on `Fin n ⊕ Fin m`.
- `PaperLib.SimpleGraph.completeJoinEmpty`: the complete join $K_r \vee \overline{K}_s$
  on `Fin r ⊕ Fin s`.

## Main results

- `PaperLib.SimpleGraph.hasMatchingOfSize_two_iff`,
  `PaperLib.SimpleGraph.hasMatchingOfSize_three_iff`,
  `PaperLib.SimpleGraph.exists_common_vertex_or_subset_triangle_of_not_hasMatchingOfSize_two`,
  `PaperLib.SimpleGraph.card_edgeFinset_le_of_maxMatchingSize_le_one`.
- `PaperLib.SimpleGraph.card_edgeFinset_le_max_of_maxMatchingSize_le_two`,
  `PaperLib.SimpleGraph.card_edgeFinset_le_of_maxMatchingSize_le_two`.
- `PaperLib.SimpleGraph.card_edgeFinset_completeDisjointEmpty`,
  `PaperLib.SimpleGraph.maxMatchingSize_completeDisjointEmpty`,
  `PaperLib.SimpleGraph.maxMatchingSize_completeDisjointEmpty_five_one`,
  `PaperLib.SimpleGraph.card_edgeFinset_completeDisjointEmpty_five_one`.
- `PaperLib.SimpleGraph.card_edgeFinset_completeJoinEmpty`,
  `PaperLib.SimpleGraph.maxMatchingSize_completeJoinEmpty_le`,
  `PaperLib.SimpleGraph.maxMatchingSize_completeJoinEmpty_of_le`,
  `PaperLib.SimpleGraph.maxMatchingSize_completeJoinEmpty_two_five`,
  `PaperLib.SimpleGraph.card_edgeFinset_completeJoinEmpty_two_five`.

## References

- P. Erdős and T. Gallai, *On maximal paths and circuits of graphs*, Acta Mathematica Academiae
  Scientiarum Hungaricae **10** (1959), no. 3–4, 337–356. DOI: `10.1007/bf02024498`.
- V. Chvátal and D. Hanson, *Degrees and matchings*, Journal of Combinatorial Theory, Series B
  **20** (1976), no. 2, 128–138. DOI: `10.1016/0095-8956(76)90004-6`.
- J. A. Bondy and U. S. R. Murty, *Graph Theory*, Graduate Texts in Mathematics, vol. 244,
  Springer, London, 2008. DOI: `10.1007/978-1-84628-970-5`.
- R. Diestel, *Graph Theory*, 5th ed., Graduate Texts in Mathematics, vol. 173, Springer,
  Berlin, 2017. DOI: `10.1007/978-3-662-53622-3`.
-/

public section

open SimpleGraph

namespace PaperLib.SimpleGraph

/-! ### 1. Classification of Graphs with Matching Number at Most `1` -/

section MatchingOne

variable {V : Type*}

private lemma card_triple_le_three [DecidableEq V] (a b c : V) :
    ({a, b, c} : Finset V).card ≤ 3 := by
  finset_card

private lemma card_triple_eq_three [DecidableEq V] {a b c : V}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : ({a, b, c} : Finset V).card = 3 := by
  finset_card

private lemma card_quad_eq_four [DecidableEq V] {a b c d : V}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    ({a, b, c, d} : Finset V).card = 4 := by
  finset_card

private lemma card_inter_le_three_of_notMem [DecidableEq V] {N U : Finset V} {x : V}
    (hU : U.card = 4) (hxU : x ∈ U) (hxN : x ∉ N) : (N ∩ U).card ≤ 3 := by
  finset_card

private lemma disjoint_pair_of_ne {a b c d : V}
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) :
    Disjoint (s(a, b) : Set V) (s(c, d) : Set V) := by
  rw [Set.disjoint_left]
  intro w hw₁ hw₂
  rcases Sym2.mem_iff.mp hw₁ with rfl | rfl <;> rcases Sym2.mem_iff.mp hw₂ with h | h
  · exact hac h
  · exact had h
  · exact hbc h
  · exact hbd h

private lemma ne_of_disjoint_sym2_left_left {a b c d : V}
    (hd : Disjoint (s(a, b) : Set V) (s(c, d) : Set V)) : a ≠ c :=
  fun h ↦ Set.disjoint_left.mp hd (Sym2.mem_mk_left a b) (h ▸ Sym2.mem_mk_left c d)

private lemma ne_of_disjoint_sym2_left_right {a b c d : V}
    (hd : Disjoint (s(a, b) : Set V) (s(c, d) : Set V)) : a ≠ d :=
  fun h ↦ Set.disjoint_left.mp hd (Sym2.mem_mk_left a b) (h ▸ Sym2.mem_mk_right c d)

private lemma ne_of_disjoint_sym2_right_left {a b c d : V}
    (hd : Disjoint (s(a, b) : Set V) (s(c, d) : Set V)) : b ≠ c :=
  fun h ↦ Set.disjoint_left.mp hd (Sym2.mem_mk_right a b) (h ▸ Sym2.mem_mk_left c d)

private lemma ne_of_disjoint_sym2_right_right {a b c d : V}
    (hd : Disjoint (s(a, b) : Set V) (s(c, d) : Set V)) : b ≠ d :=
  fun h ↦ Set.disjoint_left.mp hd (Sym2.mem_mk_right a b) (h ▸ Sym2.mem_mk_right c d)

/-- A graph has a matching of size `2` if and only if it contains two vertex-disjoint edges. -/
theorem hasMatchingOfSize_two_iff {G : SimpleGraph V} :
    G.HasMatchingOfSize 2 ↔
      ∃ a b c d : V, G.Adj a b ∧ G.Adj c d ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d := by
  classical
  constructor
  · rintro ⟨M, hM, hcard⟩
    obtain ⟨e₁, e₂, hne, rfl⟩ := Finset.card_eq_two.mp hcard
    have he₁ : e₁ ∈ G.edgeSet := hM.left (by simp)
    have he₂ : e₂ ∈ G.edgeSet := hM.left (by simp)
    have hdisj : Disjoint (e₁ : Set V) (e₂ : Set V) :=
      hM.right (by simp) (by simp) hne
    induction e₁ with | h a b =>
    induction e₂ with | h c d =>
    exact ⟨a, b, c, d, he₁, he₂,
      ne_of_disjoint_sym2_left_left hdisj, ne_of_disjoint_sym2_left_right hdisj,
      ne_of_disjoint_sym2_right_left hdisj, ne_of_disjoint_sym2_right_right hdisj⟩
  · rintro ⟨a, b, c, d, hab, hcd, hac, had, hbc, hbd⟩
    have hd := disjoint_pair_of_ne hac had hbc hbd
    have hne : s(a, b) ≠ s(c, d) := fun h ↦
      Set.disjoint_left.mp hd (Sym2.mem_mk_left a b) (h ▸ Sym2.mem_mk_left a b)
    refine ⟨{s(a, b), s(c, d)}, ⟨?_, ?_⟩, Finset.card_pair hne⟩
    · intro e he
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at he
      rcases he with rfl | rfl <;> assumption
    · intro e₁ he₁ e₂ he₂ hene
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at he₁ he₂
      rcases he₁ with rfl | rfl <;> rcases he₂ with rfl | rfl
      exacts [absurd rfl hene, hd, hd.symm, absurd rfl hene]

/-- A graph has a matching of size `3` if and only if it contains three edges on `6` pairwise
distinct vertices. -/
theorem hasMatchingOfSize_three_iff {G : SimpleGraph V} :
    G.HasMatchingOfSize 3 ↔
      ∃ a₁ b₁ a₂ b₂ a₃ b₃ : V,
        G.Adj a₁ b₁ ∧ G.Adj a₂ b₂ ∧ G.Adj a₃ b₃ ∧
        [a₁, b₁, a₂, b₂, a₃, b₃].Nodup := by
  classical
  constructor
  · rintro ⟨M, hM, hcard⟩
    obtain ⟨e₁, e₂, e₃, h12, h13, h23, rfl⟩ := Finset.card_eq_three.mp hcard
    have he₁ : e₁ ∈ G.edgeSet := hM.left (by simp)
    have he₂ : e₂ ∈ G.edgeSet := hM.left (by simp)
    have he₃ : e₃ ∈ G.edgeSet := hM.left (by simp)
    have hd12 : Disjoint (e₁ : Set V) (e₂ : Set V) := hM.right (by simp) (by simp) h12
    have hd13 : Disjoint (e₁ : Set V) (e₃ : Set V) := hM.right (by simp) (by simp) h13
    have hd23 : Disjoint (e₂ : Set V) (e₃ : Set V) := hM.right (by simp) (by simp) h23
    induction e₁ with | h a₁ b₁ =>
    induction e₂ with | h a₂ b₂ =>
    induction e₃ with | h a₃ b₃ =>
    have h1 : G.Adj a₁ b₁ := he₁
    have h2 : G.Adj a₂ b₂ := he₂
    have h3 : G.Adj a₃ b₃ := he₃
    refine ⟨a₁, b₁, a₂, b₂, a₃, b₃, h1, h2, h3, ?_⟩
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, not_false_eq_true, and_true]
    exact ⟨⟨h1.ne, ne_of_disjoint_sym2_left_left hd12, ne_of_disjoint_sym2_left_right hd12,
        ne_of_disjoint_sym2_left_left hd13, ne_of_disjoint_sym2_left_right hd13⟩,
      ⟨ne_of_disjoint_sym2_right_left hd12, ne_of_disjoint_sym2_right_right hd12,
        ne_of_disjoint_sym2_right_left hd13, ne_of_disjoint_sym2_right_right hd13⟩,
      ⟨h2.ne, ne_of_disjoint_sym2_left_left hd23, ne_of_disjoint_sym2_left_right hd23⟩,
      ⟨ne_of_disjoint_sym2_right_left hd23, ne_of_disjoint_sym2_right_right hd23⟩,
      h3.ne⟩
  · rintro ⟨a₁, b₁, a₂, b₂, a₃, b₃, h1, h2, h3, hnodup⟩
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, not_false_eq_true, and_true] at hnodup
    obtain ⟨⟨_, ha₁a₂, ha₁b₂, ha₁a₃, ha₁b₃⟩, ⟨hb₁a₂, hb₁b₂, hb₁a₃, hb₁b₃⟩,
      ⟨_, ha₂a₃, ha₂b₃⟩, ⟨hb₂a₃, hb₂b₃⟩, _⟩ := hnodup
    have hd12 := disjoint_pair_of_ne ha₁a₂ ha₁b₂ hb₁a₂ hb₁b₂
    have hd13 := disjoint_pair_of_ne ha₁a₃ ha₁b₃ hb₁a₃ hb₁b₃
    have hd23 := disjoint_pair_of_ne ha₂a₃ ha₂b₃ hb₂a₃ hb₂b₃
    have ne_of_disj : ∀ {u v x y : V},
        Disjoint (s(u, v) : Set V) (s(x, y) : Set V) → s(u, v) ≠ s(x, y) := fun hd h ↦
      Set.disjoint_left.mp hd (Sym2.mem_mk_left _ _) (h ▸ Sym2.mem_mk_left _ _)
    refine ⟨{s(a₁, b₁), s(a₂, b₂), s(a₃, b₃)}, ⟨?_, ?_⟩,
      card_triple_eq_three (ne_of_disj hd12) (ne_of_disj hd13) (ne_of_disj hd23)⟩
    · intro e he
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at he
      rcases he with rfl | rfl | rfl <;> assumption
    · intro e₁ he₁ e₂ he₂ hene
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at he₁ he₂
      rcases he₁ with rfl | rfl | rfl <;> rcases he₂ with rfl | rfl | rfl
      exacts [absurd rfl hene, hd12, hd13, hd12.symm, absurd rfl hene, hd23,
        hd13.symm, hd23.symm, absurd rfl hene]

/-- Structural classification of graphs with matching number at most `1`: on a nonempty vertex
type `V`, if `G` has no matching of size `2`, then either all edges of `G` share a common endpoint
(a star plus isolated vertices) or all edges of `G` lie inside a `3`-vertex subset (a triangle
plus isolated vertices). -/
theorem exists_common_vertex_or_subset_triangle_of_not_hasMatchingOfSize_two [Nonempty V]
    {G : SimpleGraph V} (h : ¬ G.HasMatchingOfSize 2) :
    (∃ c : V, ∀ u v : V, G.Adj u v → u = c ∨ v = c) ∨
      (∃ a b c : V, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
        ∀ u v : V, G.Adj u v → u ∈ ({a, b, c} : Set V) ∧ v ∈ ({a, b, c} : Set V)) := by
  have hno2 : ∀ a b c d : V, G.Adj a b → G.Adj c d → a = c ∨ a = d ∨ b = c ∨ b = d := by
    intro a b c d hab hcd
    by_contra hcon
    push Not at hcon
    obtain ⟨hac, had, hbc, hbd⟩ := hcon
    exact h (hasMatchingOfSize_two_iff.mpr ⟨a, b, c, d, hab, hcd, hac, had, hbc, hbd⟩)
  by_cases hstar : ∃ c : V, ∀ u v : V, G.Adj u v → u = c ∨ v = c
  · exact Or.inl hstar
  · right
    push Not at hstar
    obtain ⟨v₀⟩ := ‹Nonempty V›
    obtain ⟨a, b, hab, -, -⟩ := hstar v₀
    have hab_ne : a ≠ b := hab.ne
    obtain ⟨x, y, hxy, hxa, hya⟩ := hstar a
    have hxb_or_yb : x = b ∨ y = b := by have := hno2 a b x y hab hxy; grind
    have ⟨c, hca, hcb, hbc_adj⟩ : ∃ c : V, c ≠ a ∧ c ≠ b ∧ G.Adj b c := by
      rcases hxb_or_yb with rfl | rfl
      · exact ⟨y, hya, hxy.ne.symm, hxy⟩
      · exact ⟨x, hxa, hxy.ne, hxy.symm⟩
    obtain ⟨p, q, hpq, hpb, hqb⟩ := hstar b
    have h1' := hno2 a b p q hab hpq
    have h2' := hno2 b c p q hbc_adj hpq
    have hac_adj : G.Adj a c := by
      have hpq' : (p = a ∧ q = c) ∨ (p = c ∧ q = a) := by grind
      rcases hpq' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hpq
      · exact hpq.symm
    refine ⟨a, b, c, hab_ne, hca.symm, hcb.symm, fun u v huv ↦ ?_⟩
    have h1 := hno2 a b u v hab huv
    have h2 := hno2 b c u v hbc_adj huv
    have h3 := hno2 a c u v hac_adj huv
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    grind

/-- Every finite simple graph with matching number at most `1` has at most `max 3 (|V| - 1)`
edges. -/
theorem card_edgeFinset_le_of_maxMatchingSize_le_one [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (h : G.maxMatchingSize ≤ 1) :
    G.edgeFinset.card ≤ max 3 (Fintype.card V - 1) := by
  classical
  by_cases hne : Nonempty V
  · have hno2 : ¬ G.HasMatchingOfSize 2 := by
      rw [hasMatchingOfSize_iff_le_maxMatchingSize]
      omega
    rcases exists_common_vertex_or_subset_triangle_of_not_hasMatchingOfSize_two hno2 with
      ⟨c, hc⟩ | ⟨a, b, c, -, -, -, habc⟩
    · refine le_trans ?_ (le_max_right 3 _)
      have hsub : G.edgeFinset ⊆ G.incidenceFinset c := by
        intro e he
        induction e with | h u v =>
        have huv : G.Adj u v := G.mem_edgeFinset.mp he
        rw [mem_incidenceFinset]
        refine ⟨huv, ?_⟩
        rcases hc u v huv with rfl | rfl
        · exact Sym2.mem_mk_left u v
        · exact Sym2.mem_mk_right u v
      calc
        G.edgeFinset.card ≤ (G.incidenceFinset c).card := Finset.card_le_card hsub
        _ = G.degree c := G.card_incidenceFinset_eq_degree c
        _ ≤ Fintype.card V - 1 := by
          have hlt := G.degree_lt_card_verts c
          omega
    · refine le_trans ?_ (le_max_left 3 _)
      have hsub : G.edgeFinset ⊆ ({s(a, b), s(a, c), s(b, c)} : Finset (Sym2 V)) := by
        intro e he
        induction e with | h u v =>
        have huv : G.Adj u v := G.mem_edgeFinset.mp he
        have hne_uv : u ≠ v := huv.ne
        obtain ⟨hu, hv⟩ := habc u v huv
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv
        simp only [Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff]
        grind
      exact (Finset.card_le_card hsub).trans (card_triple_le_three _ _ _)
  · have : IsEmpty V := not_nonempty_iff.mp hne
    have hempty : G.edgeFinset = ∅ := by
      ext e
      induction e with | h u _ =>
      exact IsEmpty.elim ‹IsEmpty V› u
    simp [hempty]

end MatchingOne

/-! ### 2. Erdős–Gallai Matching Theorem for Matching Number at Most `2` -/

section MatchingTwo

variable {V : Type*}

private lemma card_edgeFinset_eq_degree_add_induce_ne [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    G.edgeFinset.card = G.degree v + (G.induce {w : V | w ≠ v}).edgeFinset.card := by
  classical
  let s : Finset (Sym2 V) := G.incidenceFinset v
  have hsub : s ⊆ G.edgeFinset := by
    intro e he
    exact G.mem_edgeFinset.mpr ((mem_incidenceFinset.mp he).left)
  have hsplit : G.edgeFinset.card = s.card + (G.edgeFinset \ s).card := by finset_card
  rw [hsplit, G.card_incidenceFinset_eq_degree v]
  congr 1
  let f : Sym2 {w : V | w ≠ v} ↪ Sym2 V :=
    ⟨Sym2.map Subtype.val, Sym2.map.injective Subtype.val_injective⟩
  have hmap : (G.induce {w : V | w ≠ v}).edgeFinset.map f = G.edgeFinset \ s := by
    ext e
    simp only [Finset.mem_map, mem_edgeFinset, Finset.mem_sdiff, s, mem_incidenceFinset, f,
      Function.Embedding.coeFn_mk]
    induction e with | h x y =>
    constructor
    · rintro ⟨e', he', hfe⟩
      induction e' with | h x' y' =>
      change s(x'.val, y'.val) = s(x, y) at hfe
      rw [Sym2.eq_iff] at hfe
      rcases hfe with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · refine ⟨he', fun h ↦ ?_⟩
        rcases Sym2.mem_iff.mp h.right with hx | hy
        · exact x'.property hx.symm
        · exact y'.property hy.symm
      · refine ⟨he'.symm, fun h ↦ ?_⟩
        rcases Sym2.mem_iff.mp h.right with hy | hx
        · exact y'.property hy.symm
        · exact x'.property hx.symm
    · rintro ⟨hxy, hnot⟩
      have hx : x ≠ v := fun hxv ↦ hnot ⟨hxy, by simp [hxv]⟩
      have hy : y ≠ v := fun hyv ↦ hnot ⟨hxy, by simp [hyv]⟩
      exact ⟨s(⟨x, hx⟩, ⟨y, hy⟩), hxy, rfl⟩
  rw [← Finset.card_map f, hmap]

private lemma card_sdiff_four_pos {α : Type*} [DecidableEq α] {s t : Finset α}
    (hs : 5 ≤ s.card) (ht : t.card ≤ 4) : (s \ t).Nonempty := by
  finset_card

private lemma degree_split_finset [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) (u : V) :
    (G.neighborFinset u ∩ U).card + (G.neighborFinset u \ U).card = G.degree u := by
  rw [Finset.card_inter_add_card_sdiff, card_neighborFinset_eq_degree]

private lemma two_mul_card_edgeFinset_eq_of_isIndepSet_compl [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V)
    (hind : G.IsIndepSet (U : Set V)ᶜ) :
    2 * G.edgeFinset.card =
      ∑ u ∈ U, ((G.neighborFinset u ∩ U).card + 2 * (G.neighborFinset u \ U).card) := by
  classical
  have hhand := G.sum_degrees_eq_twice_card_edges
  have hsplit_sum :
      ∑ v : V, G.degree v = (∑ u ∈ U, G.degree u) + ∑ v ∈ Uᶜ, G.degree v := by
    rw [← Finset.sum_add_sum_compl U]
  have hout :
      ∑ v ∈ Uᶜ, G.degree v = ∑ u ∈ U, (G.neighborFinset u \ U).card := by
    have hdeg_out : ∀ v ∈ Uᶜ, G.degree v = (U.filter fun u ↦ G.Adj u v).card := by
      intro v hv
      rw [← card_neighborFinset_eq_degree]
      congr 1
      ext u
      simp only [mem_neighborFinset, Finset.mem_filter]
      constructor
      · intro hvu
        refine ⟨?_, hvu.symm⟩
        by_contra huU
        have hvU : v ∉ U := Finset.mem_compl.mp hv
        exact hind (by simpa using hvU) (by simpa using huU) hvu.ne hvu
      · rintro ⟨_, huv⟩
        exact huv.symm
    calc
      ∑ v ∈ Uᶜ, G.degree v = ∑ v ∈ Uᶜ, (U.filter fun u ↦ G.Adj u v).card :=
        Finset.sum_congr rfl hdeg_out
      _ = ∑ v ∈ Uᶜ, ∑ u ∈ U, if G.Adj u v then 1 else 0 := by
        refine Finset.sum_congr rfl fun v _ ↦ Finset.card_filter _ _
      _ = ∑ u ∈ U, ∑ v ∈ Uᶜ, if G.Adj u v then 1 else 0 := Finset.sum_comm
      _ = ∑ u ∈ U, (G.neighborFinset u \ U).card := by
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [← Finset.card_filter]
        congr 1
        ext v
        simp [mem_neighborFinset, and_comm]
  rw [← hhand, hsplit_sum, hout, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  have hsp := degree_split_finset G U u
  omega

/-- Erdős–Gallai matching theorem for matching number at most `2`: every finite simple graph `G`
with `G.maxMatchingSize ≤ 2` has at most `max 10 (2 * |V| - 3)` edges. -/
theorem card_edgeFinset_le_max_of_maxMatchingSize_le_two [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (h : G.maxMatchingSize ≤ 2) :
    G.edgeFinset.card ≤ max 10 (2 * Fintype.card V - 3) := by
  classical
  have hno3 : ¬ G.HasMatchingOfSize 3 := by
    rw [hasMatchingOfSize_iff_le_maxMatchingSize]
    omega
  by_cases hdeg5 : ∃ v : V, 5 ≤ G.degree v
  · obtain ⟨v, hv⟩ := hdeg5
    let G' : SimpleGraph {w : V | w ≠ v} := G.induce {w : V | w ≠ v}
    have hG'_no2 : ¬ G'.HasMatchingOfSize 2 := by
      intro h2
      rw [hasMatchingOfSize_two_iff] at h2
      obtain ⟨a₁, b₁, a₂, b₂, h1, h2, ha1a2, ha1b2, hb1a2, hb1b2⟩ := h2
      let U : Finset V := {a₁.val, b₁.val, a₂.val, b₂.val}
      have ha1b1 : a₁.val ≠ b₁.val := (show G.Adj a₁.val b₁.val from h1).ne
      have ha2b2 : a₂.val ≠ b₂.val := (show G.Adj a₂.val b₂.val from h2).ne
      have hU_card : U.card = 4 := card_quad_eq_four ha1b1
        (fun h ↦ ha1a2 (Subtype.ext h)) (fun h ↦ ha1b2 (Subtype.ext h))
        (fun h ↦ hb1a2 (Subtype.ext h)) (fun h ↦ hb1b2 (Subtype.ext h)) ha2b2
      rw [← card_neighborFinset_eq_degree] at hv
      obtain ⟨w, hw⟩ := card_sdiff_four_pos hv hU_card.le
      obtain ⟨hvw, hwU⟩ := Finset.mem_sdiff.mp hw
      have hvw_adj : G.Adj v w := (mem_neighborFinset G v w).mp hvw
      have hnodup : [a₁.val, b₁.val, a₂.val, b₂.val, v, w].Nodup := by
        simp only [U, Finset.mem_insert, Finset.mem_singleton, not_or] at hwU
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
          List.nodup_nil, not_false_eq_true, and_true]
        exact ⟨⟨ha1b1, fun h ↦ ha1a2 (Subtype.ext h), fun h ↦ ha1b2 (Subtype.ext h),
            a₁.property, Ne.symm hwU.left⟩,
          ⟨fun h ↦ hb1a2 (Subtype.ext h), fun h ↦ hb1b2 (Subtype.ext h),
            b₁.property, Ne.symm hwU.right.left⟩,
          ⟨ha2b2, a₂.property, Ne.symm hwU.right.right.left⟩,
          ⟨b₂.property, Ne.symm hwU.right.right.right⟩,
          hvw_adj.ne⟩
      exact hno3 (hasMatchingOfSize_three_iff.mpr
        ⟨a₁.val, b₁.val, a₂.val, b₂.val, v, w, h1, h2, hvw_adj, hnodup⟩)
    have hG'_le1 : G'.maxMatchingSize ≤ 1 := by
      by_contra hgt
      push Not at hgt
      exact hG'_no2 (hasMatchingOfSize_iff_le_maxMatchingSize.mpr hgt)
    have hG'_edges := card_edgeFinset_le_of_maxMatchingSize_le_one G' hG'_le1
    have hcard_sub : Fintype.card {w : V | w ≠ v} = Fintype.card V - 1 := by
      simp [Set.coe_ofPred]
    rw [hcard_sub] at hG'_edges
    have hdeg_le : G.degree v ≤ Fintype.card V - 1 := by
      have hlt := G.degree_lt_card_verts v
      omega
    have hsplit := card_edgeFinset_eq_degree_add_induce_ne G v
    change G.edgeFinset.card = G.degree v + G'.edgeFinset.card at hsplit
    have hN6 : 6 ≤ Fintype.card V := by
      have hlt := G.degree_lt_card_verts v
      omega
    omega
  · push Not at hdeg5
    by_cases h1 : G.maxMatchingSize ≤ 1
    · have hle := card_edgeFinset_le_of_maxMatchingSize_le_one G h1
      omega
    · push Not at h1
      have h2 : G.HasMatchingOfSize 2 := hasMatchingOfSize_iff_le_maxMatchingSize.mpr h1
      rw [hasMatchingOfSize_two_iff] at h2
      obtain ⟨a₁, b₁, a₂, b₂, hab₁, hab₂, ha1a2, ha1b2, hb1a2, hb1b2⟩ := h2
      have ha1b1 : a₁ ≠ b₁ := hab₁.ne
      have ha2b2 : a₂ ≠ b₂ := hab₂.ne
      let U : Finset V := {a₁, b₁, a₂, b₂}
      have hU_card : U.card = 4 := card_quad_eq_four ha1b1 ha1a2 ha1b2 hb1a2 hb1b2 ha2b2
      have hind : G.IsIndepSet (U : Set V)ᶜ := by
        intro u hu v hv _ huv
        have hu' : u ∉ U := by simpa using hu
        have hv' : v ∉ U := by simpa using hv
        simp only [U, Finset.mem_insert, Finset.mem_singleton, not_or] at hu' hv'
        have hnodup : [a₁, b₁, a₂, b₂, u, v].Nodup := by
          simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
            List.nodup_nil, not_false_eq_true, and_true]
          exact ⟨⟨ha1b1, ha1a2, ha1b2, Ne.symm hu'.left, Ne.symm hv'.left⟩,
            ⟨hb1a2, hb1b2, Ne.symm hu'.right.left, Ne.symm hv'.right.left⟩,
            ⟨ha2b2, Ne.symm hu'.right.right.left, Ne.symm hv'.right.right.left⟩,
            ⟨Ne.symm hu'.right.right.right, Ne.symm hv'.right.right.right⟩,
            huv.ne⟩
        exact hno3 (hasMatchingOfSize_three_iff.mpr
          ⟨a₁, b₁, a₂, b₂, u, v, hab₁, hab₂, huv, hnodup⟩)
      have hpair_bound : ∀ x y p q : V,
          G.Adj x y → G.Adj p q → x ≠ p → x ≠ q → y ≠ p → y ≠ q → U = {x, y, p, q} →
          ((G.neighborFinset x ∩ U).card + 2 * (G.neighborFinset x \ U).card) +
          ((G.neighborFinset y ∩ U).card + 2 * (G.neighborFinset y \ U).card) ≤ 10 := by
        intro x y p q hxy hpq hxp hxq hyp hyq hUeq
        have hdx : (G.neighborFinset x ∩ U).card + (G.neighborFinset x \ U).card ≤ 4 := by
          rw [degree_split_finset]; exact Nat.lt_succ_iff.mp (hdeg5 x)
        have hdy : (G.neighborFinset y ∩ U).card + (G.neighborFinset y \ U).card ≤ 4 := by
          rw [degree_split_finset]; exact Nat.lt_succ_iff.mp (hdeg5 y)
        have hxin : 1 ≤ (G.neighborFinset x ∩ U).card := Finset.one_le_card.mpr
          ⟨y, Finset.mem_inter.mpr ⟨(mem_neighborFinset G x y).mpr hxy, by rw [hUeq]; simp⟩⟩
        have hyin : 1 ≤ (G.neighborFinset y ∩ U).card := Finset.one_le_card.mpr
          ⟨x, Finset.mem_inter.mpr ⟨(mem_neighborFinset G y x).mpr hxy.symm, by rw [hUeq]; simp⟩⟩
        have hxin_le3 : (G.neighborFinset x ∩ U).card ≤ 3 := card_inter_le_three_of_notMem hU_card
          (by rw [hUeq]; simp) (G.notMem_neighborFinset_self x)
        have hyin_le3 : (G.neighborFinset y ∩ U).card ≤ 3 := card_inter_le_three_of_notMem hU_card
          (by rw [hUeq]; simp) (G.notMem_neighborFinset_self y)
        have h_no_diff_out : ∀ w₁ ∈ G.neighborFinset x \ U, ∀ w₂ ∈ G.neighborFinset y \ U,
            w₁ = w₂ := by
          intro w₁ hw₁ w₂ hw₂
          by_contra hne
          obtain ⟨hw₁x, hw₁U⟩ := Finset.mem_sdiff.mp hw₁
          obtain ⟨hw₂y, hw₂U⟩ := Finset.mem_sdiff.mp hw₂
          rw [hUeq] at hw₁U hw₂U
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw₁U hw₂U
          have hnodup : [x, w₁, y, w₂, p, q].Nodup := by
            simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
              List.nodup_nil, not_false_eq_true, and_true]
            exact ⟨⟨Ne.symm hw₁U.left, hxy.ne, Ne.symm hw₂U.left, hxp, hxq⟩,
              ⟨hw₁U.right.left, hne, hw₁U.right.right.left, hw₁U.right.right.right⟩,
              ⟨Ne.symm hw₂U.right.left, hyp, hyq⟩,
              ⟨hw₂U.right.right.left, hw₂U.right.right.right⟩,
              hpq.ne⟩
          exact hno3 (hasMatchingOfSize_three_iff.mpr
            ⟨x, w₁, y, w₂, p, q, (mem_neighborFinset G x w₁).mp hw₁x,
              (mem_neighborFinset G y w₂).mp hw₂y, hpq, hnodup⟩)
        by_cases hx0 : (G.neighborFinset x \ U).card = 0
        · omega
        · by_cases hy0 : (G.neighborFinset y \ U).card = 0
          · omega
          · obtain ⟨w₁, hw₁⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hx0)
            obtain ⟨w₂, hw₂⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hy0)
            have hxle1 : (G.neighborFinset x \ U).card ≤ 1 := Finset.card_le_one.mpr fun u hu v hv ↦
              (h_no_diff_out u hu w₂ hw₂).trans (h_no_diff_out v hv w₂ hw₂).symm
            have hyle1 : (G.neighborFinset y \ U).card ≤ 1 := Finset.card_le_one.mpr fun u hu v hv ↦
              (h_no_diff_out w₁ hw₁ u hu).symm.trans (h_no_diff_out w₁ hw₁ v hv)
            omega
      have hpair1 := hpair_bound a₁ b₁ a₂ b₂ hab₁ hab₂ ha1a2 ha1b2 hb1a2 hb1b2 rfl
      have hpair2 := hpair_bound a₂ b₂ a₁ b₁ hab₂ hab₁ ha1a2.symm hb1a2.symm ha1b2.symm hb1b2.symm
        (by ext v; simp only [U, Finset.mem_insert, Finset.mem_singleton]; grind)
      have hsum := two_mul_card_edgeFinset_eq_of_isIndepSet_compl G U hind
      have hU_sum :
          ∑ u ∈ U, ((G.neighborFinset u ∩ U).card + 2 * (G.neighborFinset u \ U).card) =
          (((G.neighborFinset a₁ ∩ U).card + 2 * (G.neighborFinset a₁ \ U).card) +
           ((G.neighborFinset b₁ ∩ U).card + 2 * (G.neighborFinset b₁ \ U).card)) +
          (((G.neighborFinset a₂ ∩ U).card + 2 * (G.neighborFinset a₂ \ U).card) +
           ((G.neighborFinset b₂ ∩ U).card + 2 * (G.neighborFinset b₂ \ U).card)) := by
        simp only [U]
        rw [Finset.sum_insert (by simp [ha1b1, ha1a2, ha1b2]),
          Finset.sum_insert (by simp [hb1a2, hb1b2]),
          Finset.sum_pair ha2b2]
        omega
      rw [hU_sum] at hsum
      have hedg : G.edgeFinset.card ≤ 10 := by omega
      exact hedg.trans (le_max_left 10 _)

/-- For every finite simple graph `G` on at least `7` vertices with `G.maxMatchingSize ≤ 2`,
the edge count satisfies `G.edgeFinset.card ≤ 2 * |V| - 3`. -/
theorem card_edgeFinset_le_of_maxMatchingSize_le_two [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hn : 7 ≤ Fintype.card V) (h : G.maxMatchingSize ≤ 2) :
    G.edgeFinset.card ≤ 2 * Fintype.card V - 3 := by
  have hle := card_edgeFinset_le_max_of_maxMatchingSize_le_two G h
  omega

end MatchingTwo

/-! ### 3. Explicit Extremal Graph Constructions -/

section ExtremalConstructions

/-- The disjoint union $K_n \sqcup \overline{K}_m$ of the complete graph on `Fin n` and the
edgeless graph on `Fin m`. Specializing at `(5, 1)` yields $K_5 \sqcup K_1$ on `6` vertices. -/
@[expose] def completeDisjointEmpty (n m : ℕ) : SimpleGraph (Fin n ⊕ Fin m) :=
  (⊤ : SimpleGraph (Fin n)) ⊕g (⊥ : SimpleGraph (Fin m))

/-- Definitional unfolding of `completeDisjointEmpty`. -/
theorem completeDisjointEmpty_def (n m : ℕ) :
    completeDisjointEmpty n m = (⊤ : SimpleGraph (Fin n)) ⊕g (⊥ : SimpleGraph (Fin m)) :=
  rfl

/-- Decidability of adjacency in `completeDisjointEmpty`. -/
instance instDecidableRelCompleteDisjointEmptyAdj (n m : ℕ) :
    DecidableRel (completeDisjointEmpty n m).Adj :=
  inferInstanceAs (DecidableRel ((⊤ : SimpleGraph (Fin n)) ⊕g (⊥ : SimpleGraph (Fin m))).Adj)

@[simp]
theorem completeDisjointEmpty_adj_inl {n m : ℕ} {u v : Fin n} :
    (completeDisjointEmpty n m).Adj (.inl u) (.inl v) ↔ u ≠ v := by
  simp [completeDisjointEmpty_def]

@[simp]
theorem not_completeDisjointEmpty_adj_inr {n m : ℕ} (u v : Fin m) :
    ¬ (completeDisjointEmpty n m).Adj (.inr u) (.inr v) := by
  simp [completeDisjointEmpty_def]

@[simp]
theorem not_completeDisjointEmpty_adj_inl_inr {n m : ℕ} (u : Fin n) (v : Fin m) :
    ¬ (completeDisjointEmpty n m).Adj (.inl u) (.inr v) := by
  simp [completeDisjointEmpty_def]

@[simp]
theorem not_completeDisjointEmpty_adj_inr_inl {n m : ℕ} (u : Fin m) (v : Fin n) :
    ¬ (completeDisjointEmpty n m).Adj (.inr u) (.inl v) := by
  simp [completeDisjointEmpty_def]

/-- The disjoint union $K_n \sqcup \overline{K}_m$ has exactly `n.choose 2` edges. -/
theorem card_edgeFinset_completeDisjointEmpty (n m : ℕ) :
    (completeDisjointEmpty n m).edgeFinset.card = n.choose 2 := by
  have heq : (completeDisjointEmpty n m).edgeFinset =
      ((⊤ : SimpleGraph (Fin n)) ⊕g (⊥ : SimpleGraph (Fin m))).edgeFinset := by
    ext e
    simp only [mem_edgeFinset]
    rfl
  have h1 : (⊤ : SimpleGraph (Fin n)).edgeFinset.card = n.choose 2 := by
    rw [card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
  have h2 : (⊥ : SimpleGraph (Fin m)).edgeFinset.card = 0 := by
    simp
  have hsum : (⊤ : SimpleGraph (Fin n)).edgeFinset.card +
      (⊥ : SimpleGraph (Fin m)).edgeFinset.card = n.choose 2 := by
    rw [h1, h2, add_zero]
  rw [heq, card_edgeFinset_sum]
  convert hsum

/-- The matching number of $K_n \sqcup \overline{K}_m$ is `n / 2`. -/
theorem maxMatchingSize_completeDisjointEmpty (n m : ℕ) :
    (completeDisjointEmpty n m).maxMatchingSize = n / 2 := by
  classical
  refine le_antisymm ?_ ?_
  · rw [maxMatchingSize_le_iff]
    intro M hM
    let leftEmb : Fin n ↪ Fin n ⊕ Fin m := ⟨Sum.inl, Sum.inl_injective⟩
    have hsub : edgeMatchingVerts M ⊆ Finset.univ.map leftEmb := by
      intro x hx
      obtain ⟨e, heM, hxe⟩ := mem_edgeMatchingVerts_iff.mp hx
      have heAdj : e ∈ (completeDisjointEmpty n m).edgeSet := hM.left heM
      induction e with | h u v =>
      rcases u with u | u <;> rcases v with v | v
      · rcases Sym2.mem_iff.mp hxe with rfl | rfl
        · exact Finset.mem_map.mpr ⟨u, Finset.mem_univ u, rfl⟩
        · exact Finset.mem_map.mpr ⟨v, Finset.mem_univ v, rfl⟩
      · exact (not_completeDisjointEmpty_adj_inl_inr u v heAdj).elim
      · exact (not_completeDisjointEmpty_adj_inr_inl u v heAdj).elim
      · exact (not_completeDisjointEmpty_adj_inr (n := n) u v heAdj).elim
    have hcard := Finset.card_le_card hsub
    rw [hM.card_edgeMatchingVerts, Finset.card_map, Finset.card_univ, Fintype.card_fin] at hcard
    omega
  · apply le_maxMatchingSize_of_hasMatchingOfSize
    let f : Fin (n / 2) → Sym2 (Fin n ⊕ Fin m) := fun i ↦
      s(.inl ⟨2 * i.val, by omega⟩, .inl ⟨2 * i.val + 1, by omega⟩)
    have hf_inj : Function.Injective f := by
      intro i j hij
      rw [Sym2.eq_iff] at hij
      rcases hij with ⟨h1, _⟩ | ⟨h1, _⟩
      · have hval : 2 * i.val = 2 * j.val := congrArg Fin.val (Sum.inl.inj h1)
        exact Fin.ext (by omega)
      · have hval : 2 * i.val = 2 * j.val + 1 := congrArg Fin.val (Sum.inl.inj h1)
        omega
    refine ⟨Finset.univ.image f, ⟨?_, ?_⟩, ?_⟩
    · intro e he
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp he)
      rw [mem_edgeSet, completeDisjointEmpty_adj_inl]
      intro hEq
      have hval : 2 * i.val = 2 * i.val + 1 := congrArg Fin.val hEq
      omega
    · intro e₁ he₁ e₂ he₂ hne
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp he₁)
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp he₂)
      have hij : i ≠ j := fun h ↦ hne (congrArg f h)
      rw [Set.disjoint_left]
      intro w hw₁ hw₂
      rcases Sym2.mem_iff.mp hw₁ with rfl | rfl <;> rcases Sym2.mem_iff.mp hw₂ with h | h
      · have hval : 2 * i.val = 2 * j.val := congrArg Fin.val (Sum.inl.inj h)
        exact hij (Fin.ext (by omega))
      · have hval : 2 * i.val = 2 * j.val + 1 := congrArg Fin.val (Sum.inl.inj h)
        omega
      · have hval : 2 * i.val + 1 = 2 * j.val := congrArg Fin.val (Sum.inl.inj h)
        omega
      · have hval : 2 * i.val + 1 = 2 * j.val + 1 := congrArg Fin.val (Sum.inl.inj h)
        exact hij (Fin.ext (by omega))
    · rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin]

/-- Sharpness matching number at `(5, 1)`: $K_5 \sqcup K_1$ has matching number `2`. -/
theorem maxMatchingSize_completeDisjointEmpty_five_one :
    (completeDisjointEmpty 5 1).maxMatchingSize = 2 := by
  rw [maxMatchingSize_completeDisjointEmpty]

/-- Sharpness edge count at `(5, 1)`: $K_5 \sqcup K_1$ on `6` vertices has `10 > 2 * 6 - 3` edges,
showing that the constant term `10` in `card_edgeFinset_le_max_of_maxMatchingSize_le_two` cannot
be omitted. -/
theorem card_edgeFinset_completeDisjointEmpty_five_one :
    (completeDisjointEmpty 5 1).edgeFinset.card = 10 := by
  rw [card_edgeFinset_completeDisjointEmpty]
  rfl

/-- The complete join $K_r \vee \overline{K}_s$ of the complete graph on `Fin r` and the edgeless
graph on `Fin s`. Specializing at `(2, 5)` yields $K_2 \vee \overline{K}_5$ on `7` vertices. -/
@[expose] def completeJoinEmpty (r s : ℕ) : SimpleGraph (Fin r ⊕ Fin s) :=
  (⊤ : SimpleGraph (Fin r)).join (⊥ : SimpleGraph (Fin s))

/-- Definitional unfolding of `completeJoinEmpty`. -/
theorem completeJoinEmpty_def (r s : ℕ) :
    completeJoinEmpty r s = (⊤ : SimpleGraph (Fin r)).join (⊥ : SimpleGraph (Fin s)) :=
  rfl

/-- Decidability of adjacency in `completeJoinEmpty`. -/
instance instDecidableRelCompleteJoinEmptyAdj (r s : ℕ) :
    DecidableRel (completeJoinEmpty r s).Adj :=
  instDecidableRelJoinAdj (⊤ : SimpleGraph (Fin r)) (⊥ : SimpleGraph (Fin s))

@[simp]
theorem completeJoinEmpty_adj_inl {r s : ℕ} {u v : Fin r} :
    (completeJoinEmpty r s).Adj (.inl u) (.inl v) ↔ u ≠ v :=
  Iff.rfl

@[simp]
theorem not_completeJoinEmpty_adj_inr {r s : ℕ} (u v : Fin s) :
    ¬ (completeJoinEmpty r s).Adj (.inr u) (.inr v) :=
  id

@[simp]
theorem completeJoinEmpty_adj_inl_inr {r s : ℕ} (u : Fin r) (v : Fin s) :
    (completeJoinEmpty r s).Adj (.inl u) (.inr v) :=
  trivial

@[simp]
theorem completeJoinEmpty_adj_inr_inl {r s : ℕ} (u : Fin s) (v : Fin r) :
    (completeJoinEmpty r s).Adj (.inr u) (.inl v) :=
  trivial

/-- The complete join $K_r \vee \overline{K}_s$ has `r.choose 2 + r * s` edges. -/
theorem card_edgeFinset_completeJoinEmpty (r s : ℕ) :
    (completeJoinEmpty r s).edgeFinset.card = r.choose 2 + r * s := by
  have heq : (completeJoinEmpty r s).edgeFinset =
      ((⊤ : SimpleGraph (Fin r)).join (⊥ : SimpleGraph (Fin s))).edgeFinset := by
    ext e
    simp only [mem_edgeFinset]
    rfl
  have h1 : (⊤ : SimpleGraph (Fin r)).edgeFinset.card = r.choose 2 := by
    rw [card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
  have h2 : (⊥ : SimpleGraph (Fin s)).edgeFinset.card = 0 := by
    simp
  have hsum : (⊤ : SimpleGraph (Fin r)).edgeFinset.card +
      (⊥ : SimpleGraph (Fin s)).edgeFinset.card +
      Fintype.card (Fin r) * Fintype.card (Fin s) = r.choose 2 + r * s := by
    rw [h1, h2, add_zero, Fintype.card_fin, Fintype.card_fin]
  rw [heq, card_edgeFinset_join]
  convert hsum

/-- The matching number of $K_r \vee \overline{K}_s$ is at most `r`. -/
theorem maxMatchingSize_completeJoinEmpty_le (r s : ℕ) :
    (completeJoinEmpty r s).maxMatchingSize ≤ r := by
  classical
  rw [maxMatchingSize_le_iff]
  intro M hM
  have hex : ∀ e ∈ M, ∃ u : Fin r, Sum.inl u ∈ e := by
    intro e he
    have heAdj : e ∈ (completeJoinEmpty r s).edgeSet := hM.left he
    induction e with | h x y =>
    cases x with
    | inl u => exact ⟨u, Sym2.mem_mk_left _ _⟩
    | inr u =>
      cases y with
      | inl v => exact ⟨v, Sym2.mem_mk_right _ _⟩
      | inr v => exact (not_completeJoinEmpty_adj_inr (r := r) u v heAdj).elim
  let f : M → Fin r := fun e ↦ (hex e.val e.property).choose
  have hf : Function.Injective f := by
    intro ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ hEq
    apply Subtype.ext
    have h₁ : Sum.inl (f ⟨e₁, he₁⟩) ∈ e₁ := (hex e₁ he₁).choose_spec
    have h₂ : Sum.inl (f ⟨e₂, he₂⟩) ∈ e₂ := (hex e₂ he₂).choose_spec
    rw [← hEq] at h₂
    exact hM.eq_of_mem he₁ he₂ h₁ h₂
  simpa using Fintype.card_le_of_injective f hf

/-- Whenever `r ≤ s`, the matching number of $K_r \vee \overline{K}_s$ equals `r`. -/
theorem maxMatchingSize_completeJoinEmpty_of_le {r s : ℕ} (hrs : r ≤ s) :
    (completeJoinEmpty r s).maxMatchingSize = r := by
  classical
  refine le_antisymm (maxMatchingSize_completeJoinEmpty_le r s) ?_
  apply le_maxMatchingSize_of_hasMatchingOfSize
  let f : Fin r → Sym2 (Fin r ⊕ Fin s) := fun i ↦ s(.inl i, .inr (Fin.castLE hrs i))
  have hf_inj : Function.Injective f := by
    intro i j hij
    rw [Sym2.eq_iff] at hij
    rcases hij with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact Sum.inl.inj h1
    · exact absurd h1 Sum.inl_ne_inr
  refine ⟨Finset.univ.image f, ⟨?_, ?_⟩, ?_⟩
  · intro e he
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp he)
    exact completeJoinEmpty_adj_inl_inr i (Fin.castLE hrs i)
  · intro e₁ he₁ e₂ he₂ hne
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp he₁)
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp he₂)
    have hij : i ≠ j := fun h ↦ hne (congrArg f h)
    rw [Set.disjoint_left]
    intro w hw₁ hw₂
    rcases Sym2.mem_iff.mp hw₁ with rfl | rfl <;> rcases Sym2.mem_iff.mp hw₂ with h | h
    · exact hij (Sum.inl.inj h)
    · exact Sum.inl_ne_inr h
    · exact Sum.inr_ne_inl h
    · exact hij (Fin.castLE_injective hrs (Sum.inr.inj h))
  · rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin]

/-- Sharpness matching number at `(2, 5)`: $K_2 \vee \overline{K}_5$ has matching number `2`. -/
theorem maxMatchingSize_completeJoinEmpty_two_five :
    (completeJoinEmpty 2 5).maxMatchingSize = 2 :=
  maxMatchingSize_completeJoinEmpty_of_le (by omega)

/-- Sharpness edge count at `(2, 5)`: $K_2 \vee \overline{K}_5$ on `7` vertices has
`11 = 2 * 7 - 3` edges, showing that `card_edgeFinset_le_of_maxMatchingSize_le_two` is sharp. -/
theorem card_edgeFinset_completeJoinEmpty_two_five :
    (completeJoinEmpty 2 5).edgeFinset.card = 11 := by
  rw [card_edgeFinset_completeJoinEmpty]
  rfl

end ExtremalConstructions

end PaperLib.SimpleGraph
