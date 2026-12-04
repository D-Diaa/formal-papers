module

public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Matching

import Mathlib.Combinatorics.Hall.Finite

/-!
# Hall Non-Edge Matchings Between Disjoint Cliques

Given two disjoint cliques `A` and `B` in a simple graph `G` such that `G` (or `G` induced on
`A ∪ B`) is `K_{B.card + 1}`-free, Hall's marriage theorem applied to the bipartite complement
yields an injective map from `A` into `B` along non-edges of `G`. Equivalently, `Gᶜ` contains a
matching between `A` and `B` covering `A`.

From such a non-edge matching of size `A.card`, every matched pair `(a, f a)` contributes a
non-edge in `A × B`, giving the subtraction-free bipartite edge upper bound
`#{(a, b) ∈ A ×ˢ B | G.Adj a b} + A.card ≤ A.card * B.card` (and symmetrically with
`min A.card B.card` when `G` is `K_{max A.card B.card + 1}`-free, as well as the corresponding
`Sym2` edge-count bound in `G.edgeFinset`). Because `G.IsClique (A : Set V)` and
`G.CliqueFreeOn (A ∪ B : Set V) (B.card + 1)` automatically imply `A.card ≤ B.card`, the
cardinal comparison `A.card ≤ B.card` is proved as a lemma rather than assumed redundantly.

## Main declarations

- `SimpleGraph.card_lt_of_isClique_of_cliqueFreeOn`,
  `SimpleGraph.card_lt_of_isClique_of_cliqueFree`: clique cardinality bounds from `CliqueFreeOn`
  and `CliqueFree`.
- `SimpleGraph.exists_injective_not_adj_of_isClique_of_cliqueFreeOn`,
  `SimpleGraph.exists_injective_not_adj_of_isClique`: subtype injection `A → B` along non-edges.
- `SimpleGraph.exists_injOn_not_adj_of_isClique_of_cliqueFreeOn`,
  `SimpleGraph.exists_injOn_not_adj_of_isClique`: `Set.InjOn` map `V → V` sending `A` into `B`
  along non-edges.
- `SimpleGraph.exists_isMatching_compl_of_isClique_of_cliqueFreeOn`,
  `SimpleGraph.exists_isMatching_compl_of_isClique`: `Subgraph Gᶜ` matching covering `A` inside
  `A ∪ B`.
- `SimpleGraph.card_bipartiteEdges_add_le_mul_of_isClique_of_cliqueFreeOn`,
  `SimpleGraph.card_bipartiteEdges_add_le_mul_of_isClique`,
  `SimpleGraph.card_bipartiteEdges_le_mul_sub_one_of_isClique_of_cliqueFreeOn`,
  `SimpleGraph.card_bipartiteEdges_le_mul_sub_one_of_isClique`,
  `SimpleGraph.card_bipartiteEdges_add_min_le_mul_of_isClique_of_cliqueFreeOn`,
  `SimpleGraph.card_bipartiteEdges_add_min_le_mul_of_isClique`: ordered bipartite edge upper
  bounds between disjoint cliques.
- `SimpleGraph.card_sym2_bipartiteEdges_eq`,
  `SimpleGraph.card_sym2Edges_add_le_mul_of_isClique_of_cliqueFreeOn`,
  `SimpleGraph.card_sym2Edges_add_le_mul_of_isClique`,
  `SimpleGraph.card_sym2Edges_le_mul_sub_one_of_isClique`,
  `SimpleGraph.card_sym2Edges_add_min_le_mul_of_isClique`: unordered `Sym2` bipartite edge bounds
  in `G.edgeFinset`.
- `SimpleGraph.cycleGraph_four_cliqueFree_three`,
  `SimpleGraph.cycleGraph_four_nonEdge_matching_and_tight_edges`,
  `SimpleGraph.not_cliqueFree_completeGraph_four_three`,
  `SimpleGraph.not_exists_injOn_not_adj_completeGraph_four`,
  `SimpleGraph.not_exists_isMatching_compl_completeGraph_four`,
  `SimpleGraph.card_bipartiteEdges_completeGraph_four`,
  `SimpleGraph.star_four_not_exists_injOn_not_adj`,
  `SimpleGraph.not_exists_isMatching_compl_completeGraph_two`: non-vacuity and sharpness
  witnesses on `Fin 4` and `Fin 2`.
-/

@[expose] public section

namespace SimpleGraph

open Finset

section CliqueSize

variable {V : Type*} {G : SimpleGraph V} {A : Finset V} {s : Set V} {n : ℕ}

/-- A finite clique contained in `s` has strictly fewer than `n` vertices whenever `G` has no
`n`-clique inside `s`. -/
theorem card_lt_of_isClique_of_cliqueFreeOn (hA : G.IsClique (A : Set V))
    (hAs : (A : Set V) ⊆ s) (hfree : G.CliqueFreeOn s n) : A.card < n := by
  by_contra! hle
  obtain ⟨t, htA, htcard⟩ := Finset.exists_subset_card_eq hle
  exact hfree ((Finset.coe_subset.mpr htA).trans hAs) ⟨hA.subset htA, htcard⟩

/-- A finite clique in an `n`-clique-free graph has strictly fewer than `n` vertices. -/
theorem card_lt_of_isClique_of_cliqueFree (hA : G.IsClique (A : Set V))
    (hfree : G.CliqueFree n) : A.card < n :=
  card_lt_of_isClique_of_cliqueFreeOn hA (Set.subset_univ _) hfree.cliqueFreeOn

end CliqueSize

section HallNonEdgeMatching

variable {V : Type*} {G : SimpleGraph V} {A B : Finset V}

private lemma hall_cond_nonAdj_of_isClique [DecidableEq V] [DecidableRel G.Adj]
    (hdisj : Disjoint A B) (hA : G.IsClique (A : Set V)) (hB : G.IsClique (B : Set V))
    (hfree : G.CliqueFreeOn (A ∪ B : Set V) (B.card + 1)) (S : Finset A) :
    S.card ≤ (S.biUnion fun a : A ↦ B.attach.filter fun b : B ↦ ¬ G.Adj a.1 b.1).card := by
  let t : A → Finset B := fun a ↦ B.attach.filter fun b : B ↦ ¬ G.Adj a.1 b.1
  change S.card ≤ (S.biUnion t).card
  by_contra! hlt
  let S' : Finset V := S.image Subtype.val
  let T : Finset B := B.attach \ S.biUnion t
  let B' : Finset V := T.image Subtype.val
  have hS'_sub_A : S' ⊆ A := by
    intro x hx
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx
    exact a.2
  have hB'_sub_B : B' ⊆ B := by
    intro y hy
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hy
    exact b.2
  have hS'_card : S'.card = S.card :=
    Finset.card_image_of_injective S Subtype.val_injective
  have hB'_card : B'.card = T.card :=
    Finset.card_image_of_injective T Subtype.val_injective
  have hU_sub : S.biUnion t ⊆ B.attach := by
    intro b _
    exact Finset.mem_attach B b
  have hT_card : T.card = B.card - (S.biUnion t).card := by
    rw [Finset.card_sdiff_of_subset hU_sub, Finset.card_attach]
  have hSB_disj : Disjoint S' B' :=
    hdisj.mono hS'_sub_A hB'_sub_B
  have hSB_card : B.card + 1 ≤ (S' ∪ B').card := by
    rw [Finset.card_union_of_disjoint hSB_disj, hS'_card, hB'_card, hT_card]
    omega
  have h_adj_cross : ∀ x ∈ S', ∀ y ∈ B', G.Adj x y := by
    intro x hx y hy
    obtain ⟨a, haS, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b, hbT, rfl⟩ := Finset.mem_image.mp hy
    have hb_notMem : b ∉ S.biUnion t := (Finset.mem_sdiff.mp hbT).2
    have hb_not_t : b ∉ t a := fun hbt ↦
      hb_notMem (Finset.mem_biUnion.mpr ⟨a, haS, hbt⟩)
    simp only [t, Finset.mem_filter, Finset.mem_attach, true_and, not_not] at hb_not_t
    exact hb_not_t
  have hSB_clique : G.IsClique ((S' ∪ B' : Finset V) : Set V) := by
    intro x hx y hy hxy
    simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe] at hx hy
    rcases hx with hxS | hxB <;> rcases hy with hyS | hyB
    · exact hA (hS'_sub_A hxS) (hS'_sub_A hyS) hxy
    · exact h_adj_cross x hxS y hyB
    · exact (h_adj_cross y hyS x hxB).symm
    · exact hB (hB'_sub_B hxB) (hB'_sub_B hyB) hxy
  have hSB_sub : ((S' ∪ B' : Finset V) : Set V) ⊆ (A ∪ B : Set V) := by
    intro x hx
    simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe] at hx ⊢
    rcases hx with hxS | hxB
    · exact Or.inl (hS'_sub_A hxS)
    · exact Or.inr (hB'_sub_B hxB)
  have hlt_clique := card_lt_of_isClique_of_cliqueFreeOn hSB_clique hSB_sub hfree
  omega

/-- Given disjoint cliques `A` and `B` in `G` whose union is `(B.card + 1)`-clique-free, there
exists an injective map `f : A → B` pairing every vertex in `A` with a non-adjacent vertex in
`B`. -/
theorem exists_injective_not_adj_of_isClique_of_cliqueFreeOn
    (hdisj : Disjoint A B) (hA : G.IsClique (A : Set V)) (hB : G.IsClique (B : Set V))
    (hfree : G.CliqueFreeOn (A ∪ B : Set V) (B.card + 1)) :
    ∃ f : A → B, Function.Injective f ∧ ∀ a : A, ¬ G.Adj a (f a) := by
  classical
  let t : A → Finset B := fun a ↦ B.attach.filter fun b : B ↦ ¬ G.Adj a.1 b.1
  have hhall : ∀ S : Finset A, S.card ≤ (S.biUnion t).card :=
    hall_cond_nonAdj_of_isClique hdisj hA hB hfree
  obtain ⟨f, hfinj, hmem⟩ :=
    (Finset.all_card_le_biUnion_card_iff_existsInjective' t).mp hhall
  refine ⟨f, hfinj, fun a ↦ ?_⟩
  have hfa := hmem a
  simp only [t, Finset.mem_filter, Finset.mem_attach, true_and] at hfa
  exact hfa

/-- Given disjoint cliques `A` and `B` in a `(B.card + 1)`-clique-free graph `G`, there exists
an injective map `f : A → B` pairing every vertex in `A` with a non-adjacent vertex in `B`. -/
theorem exists_injective_not_adj_of_isClique
    (hdisj : Disjoint A B) (hA : G.IsClique (A : Set V)) (hB : G.IsClique (B : Set V))
    (hfree : G.CliqueFree (B.card + 1)) :
    ∃ f : A → B, Function.Injective f ∧ ∀ a : A, ¬ G.Adj a (f a) :=
  exists_injective_not_adj_of_isClique_of_cliqueFreeOn hdisj hA hB hfree.cliqueFreeOn

/-- Given disjoint cliques `A` and `B` in `G` whose union is `(B.card + 1)`-clique-free, there
exists a function `f : V → V` injective on `A` sending each `a ∈ A` to a non-adjacent vertex
`f a ∈ B`. -/
theorem exists_injOn_not_adj_of_isClique_of_cliqueFreeOn
    (hdisj : Disjoint A B) (hA : G.IsClique (A : Set V)) (hB : G.IsClique (B : Set V))
    (hfree : G.CliqueFreeOn (A ∪ B : Set V) (B.card + 1)) :
    ∃ f : V → V, Set.InjOn f A ∧ ∀ a ∈ A, f a ∈ B ∧ ¬ G.Adj a (f a) := by
  classical
  obtain ⟨f, hfinj, hfnadj⟩ :=
    exists_injective_not_adj_of_isClique_of_cliqueFreeOn hdisj hA hB hfree
  refine ⟨fun v ↦ if hv : v ∈ A then (f ⟨v, hv⟩ : V) else v, ?_, ?_⟩
  · intro a ha b hb hab
    dsimp only at hab
    rw [dite_eq_left (Finset.mem_coe.mp ha), dite_eq_left (Finset.mem_coe.mp hb)] at hab
    exact congrArg Subtype.val (hfinj (Subtype.ext hab))
  · intro a ha
    dsimp only
    rw [dite_eq_left ha]
    exact ⟨(f ⟨a, ha⟩).2, hfnadj ⟨a, ha⟩⟩

/-- Given disjoint cliques `A` and `B` in a `(B.card + 1)`-clique-free graph `G`, there exists a
function `f : V → V` injective on `A` sending each `a ∈ A` to a non-adjacent vertex `f a ∈ B`. -/
theorem exists_injOn_not_adj_of_isClique
    (hdisj : Disjoint A B) (hA : G.IsClique (A : Set V)) (hB : G.IsClique (B : Set V))
    (hfree : G.CliqueFree (B.card + 1)) :
    ∃ f : V → V, Set.InjOn f A ∧ ∀ a ∈ A, f a ∈ B ∧ ¬ G.Adj a (f a) :=
  exists_injOn_not_adj_of_isClique_of_cliqueFreeOn hdisj hA hB hfree.cliqueFreeOn

private lemma exists_isMatching_compl_of_injective_not_adj
    (hdisj : Disjoint A B) (f : A → B) (hfinj : Function.Injective f)
    (hfnadj : ∀ a : A, ¬ G.Adj a (f a)) :
    ∃ M : Subgraph Gᶜ, (A : Set V) ⊆ M.verts ∧ M.verts ⊆ (A ∪ B : Set V) ∧ M.IsMatching := by
  refine ⟨{
    verts := (A : Set V) ∪ (Subtype.val '' Set.range f)
    Adj := fun v w ↦
      (∃ ha : v ∈ A, (f ⟨v, ha⟩ : V) = w) ∨ (∃ hb : w ∈ A, (f ⟨w, hb⟩ : V) = v)
    adj_sub := by
      intro v w hvw
      rcases hvw with ⟨ha, rfl⟩ | ⟨hb, rfl⟩
      · refine ⟨hdisj.forall_ne_finset ha (f ⟨v, ha⟩).2, ?_⟩
        exact hfnadj ⟨v, ha⟩
      · refine ⟨(hdisj.forall_ne_finset hb (f ⟨w, hb⟩).2).symm, ?_⟩
        intro hadj
        exact hfnadj ⟨w, hb⟩ hadj.symm
    edge_vert := by
      intro v w hvw
      rcases hvw with ⟨ha, _⟩ | ⟨hb, rfl⟩
      · exact Or.inl ha
      · exact Or.inr ⟨f ⟨w, hb⟩, ⟨⟨w, hb⟩, rfl⟩, rfl⟩
    symm.symm := fun _ _ hvw ↦ hvw.symm }, ?_, ?_, ?_⟩
  · intro v hv
    exact Or.inl hv
  · intro v hv
    rcases hv with hvA | ⟨b, ⟨a, rfl⟩, rfl⟩
    · exact Or.inl hvA
    · exact Or.inr (f a).2
  · intro v hv
    rcases hv with hvA | ⟨b, ⟨a, rfl⟩, rfl⟩
    · refine ⟨(f ⟨v, hvA⟩ : V), Or.inl ⟨hvA, rfl⟩, ?_⟩
      rintro y (⟨_, rfl⟩ | ⟨hyA, hy⟩)
      · rfl
      · exfalso
        have hyB : v ∈ B := hy ▸ (f ⟨y, hyA⟩).2
        exact hdisj.forall_ne_finset hvA hyB rfl
    · refine ⟨(a : V), Or.inr ⟨a.2, rfl⟩, ?_⟩
      rintro y (⟨hfa, _⟩ | ⟨hyA, hy⟩)
      · exact False.elim (hdisj.forall_ne_finset hfa (f a).2 rfl)
      · have hsub : f ⟨y, hyA⟩ = f a := Subtype.ext hy
        exact congrArg Subtype.val (hfinj hsub)

/-- Given disjoint cliques `A` and `B` in `G` whose union is `(B.card + 1)`-clique-free, the
complement graph `Gᶜ` admits a matching whose vertices lie in `A ∪ B` and cover `A`. -/
theorem exists_isMatching_compl_of_isClique_of_cliqueFreeOn
    (hdisj : Disjoint A B) (hA : G.IsClique (A : Set V)) (hB : G.IsClique (B : Set V))
    (hfree : G.CliqueFreeOn (A ∪ B : Set V) (B.card + 1)) :
    ∃ M : Subgraph Gᶜ, (A : Set V) ⊆ M.verts ∧ M.verts ⊆ (A ∪ B : Set V) ∧ M.IsMatching := by
  obtain ⟨f, hfinj, hfnadj⟩ :=
    exists_injective_not_adj_of_isClique_of_cliqueFreeOn hdisj hA hB hfree
  exact exists_isMatching_compl_of_injective_not_adj hdisj f hfinj hfnadj

/-- Given disjoint cliques `A` and `B` in a `(B.card + 1)`-clique-free graph `G`, the complement
graph `Gᶜ` admits a matching whose vertices lie in `A ∪ B` and cover `A`. -/
theorem exists_isMatching_compl_of_isClique
    (hdisj : Disjoint A B) (hA : G.IsClique (A : Set V)) (hB : G.IsClique (B : Set V))
    (hfree : G.CliqueFree (B.card + 1)) :
    ∃ M : Subgraph Gᶜ, (A : Set V) ⊆ M.verts ∧ M.verts ⊆ (A ∪ B : Set V) ∧ M.IsMatching :=
  exists_isMatching_compl_of_isClique_of_cliqueFreeOn hdisj hA hB hfree.cliqueFreeOn

end HallNonEdgeMatching

section BipartiteEdgeBounds

variable {V : Type*} {G : SimpleGraph V} {A B : Finset V}

/-- Subtraction-free bipartite edge bound between two disjoint cliques `A` and `B` whose union is
`(B.card + 1)`-clique-free: the number of ordered edges from `A` to `B` plus `A.card` is at most
`A.card * B.card`. -/
theorem card_bipartiteEdges_add_le_mul_of_isClique_of_cliqueFreeOn [DecidableRel G.Adj]
    (hdisj : Disjoint A B) (hA : G.IsClique (A : Set V)) (hB : G.IsClique (B : Set V))
    (hfree : G.CliqueFreeOn (A ∪ B : Set V) (B.card + 1)) :
    ((A ×ˢ B).filter fun p ↦ G.Adj p.1 p.2).card + A.card ≤ A.card * B.card := by
  classical
  obtain ⟨f, -, hfnadj⟩ :=
    exists_injOn_not_adj_of_isClique_of_cliqueFreeOn hdisj hA hB hfree
  let E : Finset (V × V) := (A ×ˢ B).filter fun p ↦ G.Adj p.1 p.2
  let M : Finset (V × V) := A.image fun a ↦ (a, f a)
  have hM_card : M.card = A.card := by
    refine Finset.card_image_of_injOn ?_
    intro a₁ _ a₂ _ h
    exact congrArg Prod.fst h
  have hM_sub : M ⊆ A ×ˢ B := by
    intro p hp
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hp
    exact Finset.mem_product.mpr ⟨ha, (hfnadj a ha).1⟩
  have hE_sub : E ⊆ A ×ˢ B := Finset.filter_subset _ _
  have hEM_disj : Disjoint E M := by
    rw [Finset.disjoint_left]
    intro p hpE hpM
    obtain ⟨_, hp_adj⟩ := Finset.mem_filter.mp hpE
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hpM
    exact (hfnadj a ha).2 hp_adj
  calc E.card + A.card
    _ = E.card + M.card := by rw [hM_card]
    _ = (E ∪ M).card := (Finset.card_union_of_disjoint hEM_disj).symm
    _ ≤ (A ×ˢ B).card := Finset.card_le_card (Finset.union_subset hE_sub hM_sub)
    _ = A.card * B.card := Finset.card_product A B

/-- Subtraction-free bipartite edge bound between two disjoint cliques `A` and `B` in a
`(B.card + 1)`-clique-free graph: the number of ordered edges from `A` to `B` plus `A.card` is at
most `A.card * B.card`. -/
theorem card_bipartiteEdges_add_le_mul_of_isClique [DecidableRel G.Adj]
    (hdisj : Disjoint A B) (hA : G.IsClique (A : Set V)) (hB : G.IsClique (B : Set V))
    (hfree : G.CliqueFree (B.card + 1)) :
    ((A ×ˢ B).filter fun p ↦ G.Adj p.1 p.2).card + A.card ≤ A.card * B.card :=
  card_bipartiteEdges_add_le_mul_of_isClique_of_cliqueFreeOn hdisj hA hB hfree.cliqueFreeOn

/-- Guarded natural-subtraction bipartite edge bound between disjoint cliques `A` and `B` with
`1 ≤ B.card` whose union is `(B.card + 1)`-clique-free. -/
theorem card_bipartiteEdges_le_mul_sub_one_of_isClique_of_cliqueFreeOn [DecidableRel G.Adj]
    (hdisj : Disjoint A B) (hBpos : 1 ≤ B.card)
    (hA : G.IsClique (A : Set V)) (hB : G.IsClique (B : Set V))
    (hfree : G.CliqueFreeOn (A ∪ B : Set V) (B.card + 1)) :
    ((A ×ˢ B).filter fun p ↦ G.Adj p.1 p.2).card ≤ A.card * (B.card - 1) := by
  have hadd :=
    card_bipartiteEdges_add_le_mul_of_isClique_of_cliqueFreeOn hdisj hA hB hfree
  have hmul : A.card * (B.card - 1) + A.card = A.card * B.card := by
    conv_rhs => rw [← Nat.sub_add_cancel hBpos, Nat.mul_add, Nat.mul_one]
  omega

/-- Guarded natural-subtraction bipartite edge bound between disjoint cliques `A` and `B` with
`1 ≤ B.card` in a `(B.card + 1)`-clique-free graph. -/
theorem card_bipartiteEdges_le_mul_sub_one_of_isClique [DecidableRel G.Adj]
    (hdisj : Disjoint A B) (hBpos : 1 ≤ B.card)
    (hA : G.IsClique (A : Set V)) (hB : G.IsClique (B : Set V))
    (hfree : G.CliqueFree (B.card + 1)) :
    ((A ×ˢ B).filter fun p ↦ G.Adj p.1 p.2).card ≤ A.card * (B.card - 1) :=
  card_bipartiteEdges_le_mul_sub_one_of_isClique_of_cliqueFreeOn
    hdisj hBpos hA hB hfree.cliqueFreeOn

private lemma card_product_filter_comm [DecidableRel G.Adj] (A B : Finset V) :
    ((A ×ˢ B).filter fun p ↦ G.Adj p.1 p.2).card =
      ((B ×ˢ A).filter fun p ↦ G.Adj p.1 p.2).card := by
  refine Finset.card_bij (fun p _ ↦ p.swap) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_product, Prod.fst_swap, Prod.snd_swap] at hp ⊢
    exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2.symm⟩
  · intro p _ q _ hpq
    exact Prod.swap_injective hpq
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_product] at hq
    exact ⟨q.swap, Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨hq.1.2, hq.1.1⟩, hq.2.symm⟩, Prod.swap_swap q⟩

/-- Symmetric bipartite edge bound between disjoint cliques `A` and `B` without assuming
`A.card ≤ B.card`, when `A ∪ B` is `(max A.card B.card + 1)`-clique-free. -/
theorem card_bipartiteEdges_add_min_le_mul_of_isClique_of_cliqueFreeOn [DecidableRel G.Adj]
    (hdisj : Disjoint A B) (hA : G.IsClique (A : Set V)) (hB : G.IsClique (B : Set V))
    (hfree : G.CliqueFreeOn (A ∪ B : Set V) (max A.card B.card + 1)) :
    ((A ×ˢ B).filter fun p ↦ G.Adj p.1 p.2).card + min A.card B.card ≤ A.card * B.card := by
  rcases le_total A.card B.card with hAB | hBA
  · rw [min_eq_left hAB]
    rw [max_eq_right hAB] at hfree
    exact card_bipartiteEdges_add_le_mul_of_isClique_of_cliqueFreeOn hdisj hA hB hfree
  · rw [min_eq_right hBA, card_product_filter_comm, Nat.mul_comm]
    rw [max_eq_left hBA, Set.union_comm] at hfree
    exact card_bipartiteEdges_add_le_mul_of_isClique_of_cliqueFreeOn hdisj.symm hB hA hfree

/-- Symmetric bipartite edge bound between disjoint cliques `A` and `B` in a
`(max A.card B.card + 1)`-clique-free graph. -/
theorem card_bipartiteEdges_add_min_le_mul_of_isClique [DecidableRel G.Adj]
    (hdisj : Disjoint A B) (hA : G.IsClique (A : Set V)) (hB : G.IsClique (B : Set V))
    (hfree : G.CliqueFree (max A.card B.card + 1)) :
    ((A ×ˢ B).filter fun p ↦ G.Adj p.1 p.2).card + min A.card B.card ≤ A.card * B.card :=
  card_bipartiteEdges_add_min_le_mul_of_isClique_of_cliqueFreeOn hdisj hA hB hfree.cliqueFreeOn

/-- When `A` and `B` are disjoint, the `Sym2` edges in `G.edgeFinset` having one endpoint in `A`
and one in `B` are in bijection with the ordered adjacent pairs in `A ×ˢ B`. -/
theorem card_sym2_bipartiteEdges_eq [Fintype G.edgeSet] [DecidableEq V] [DecidableRel G.Adj]
    (hdisj : Disjoint A B) :
    #{e ∈ G.edgeFinset | ∃ a ∈ A, ∃ b ∈ B, e = s(a, b)} =
      ((A ×ˢ B).filter fun p ↦ G.Adj p.1 p.2).card := by
  symm
  refine Finset.card_bij (fun p _ ↦ s(p.1, p.2)) ?_ ?_ ?_
  · intro p hp
    obtain ⟨hpAB, hp_adj⟩ := Finset.mem_filter.mp hp
    obtain ⟨hpA, hpB⟩ := Finset.mem_product.mp hpAB
    refine Finset.mem_filter.mpr ⟨?_, p.1, hpA, p.2, hpB, rfl⟩
    exact G.mem_edgeFinset.mpr hp_adj
  · intro p hp q hq hpq
    obtain ⟨hpAB, _⟩ := Finset.mem_filter.mp hp
    obtain ⟨hqAB, _⟩ := Finset.mem_filter.mp hq
    obtain ⟨hpA, hpB⟩ := Finset.mem_product.mp hpAB
    obtain ⟨hqA, hqB⟩ := Finset.mem_product.mp hqAB
    rw [Sym2.eq_iff] at hpq
    rcases hpq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Prod.ext h1 h2
    · exact False.elim (hdisj.forall_ne_finset hpA hqB h1)
  · intro e he
    obtain ⟨heG, a, ha, b, hb, rfl⟩ := Finset.mem_filter.mp he
    refine ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, hb⟩, ?_⟩, rfl⟩
    exact G.mem_edgeFinset.mp heG

/-- Unordered `Sym2` bipartite edge bound between disjoint cliques `A` and `B` whose union is
`(B.card + 1)`-clique-free. -/
theorem card_sym2Edges_add_le_mul_of_isClique_of_cliqueFreeOn
    [Fintype G.edgeSet] [DecidableEq V]
    (hdisj : Disjoint A B) (hA : G.IsClique (A : Set V)) (hB : G.IsClique (B : Set V))
    (hfree : G.CliqueFreeOn (A ∪ B : Set V) (B.card + 1)) :
    #{e ∈ G.edgeFinset | ∃ a ∈ A, ∃ b ∈ B, e = s(a, b)} + A.card ≤ A.card * B.card := by
  classical
  rw [card_sym2_bipartiteEdges_eq hdisj]
  exact card_bipartiteEdges_add_le_mul_of_isClique_of_cliqueFreeOn hdisj hA hB hfree

/-- Unordered `Sym2` bipartite edge bound between disjoint cliques `A` and `B` in a
`(B.card + 1)`-clique-free graph. -/
theorem card_sym2Edges_add_le_mul_of_isClique [Fintype G.edgeSet] [DecidableEq V]
    (hdisj : Disjoint A B) (hA : G.IsClique (A : Set V)) (hB : G.IsClique (B : Set V))
    (hfree : G.CliqueFree (B.card + 1)) :
    #{e ∈ G.edgeFinset | ∃ a ∈ A, ∃ b ∈ B, e = s(a, b)} + A.card ≤ A.card * B.card :=
  card_sym2Edges_add_le_mul_of_isClique_of_cliqueFreeOn hdisj hA hB hfree.cliqueFreeOn

/-- Guarded natural-subtraction `Sym2` bipartite edge bound between disjoint cliques `A` and `B`
with `1 ≤ B.card` in a `(B.card + 1)`-clique-free graph. -/
theorem card_sym2Edges_le_mul_sub_one_of_isClique [Fintype G.edgeSet] [DecidableEq V]
    (hdisj : Disjoint A B) (hBpos : 1 ≤ B.card)
    (hA : G.IsClique (A : Set V)) (hB : G.IsClique (B : Set V))
    (hfree : G.CliqueFree (B.card + 1)) :
    #{e ∈ G.edgeFinset | ∃ a ∈ A, ∃ b ∈ B, e = s(a, b)} ≤ A.card * (B.card - 1) := by
  classical
  rw [card_sym2_bipartiteEdges_eq hdisj]
  exact card_bipartiteEdges_le_mul_sub_one_of_isClique hdisj hBpos hA hB hfree

/-- Symmetric `Sym2` bipartite edge bound between disjoint cliques `A` and `B` in a
`(max A.card B.card + 1)`-clique-free graph. -/
theorem card_sym2Edges_add_min_le_mul_of_isClique [Fintype G.edgeSet] [DecidableEq V]
    (hdisj : Disjoint A B) (hA : G.IsClique (A : Set V)) (hB : G.IsClique (B : Set V))
    (hfree : G.CliqueFree (max A.card B.card + 1)) :
    #{e ∈ G.edgeFinset | ∃ a ∈ A, ∃ b ∈ B, e = s(a, b)} + min A.card B.card ≤
      A.card * B.card := by
  classical
  rw [card_sym2_bipartiteEdges_eq hdisj]
  exact card_bipartiteEdges_add_min_le_mul_of_isClique hdisj hA hB hfree

end BipartiteEdgeBounds

section Witnesses

private lemma fin_four_pair_disjoint :
    Disjoint ({0, 1} : Finset (Fin 4)) {2, 3} := by
  decide

/-- The `4`-cycle `cycleGraph 4` on the `[Nontrivial]` carrier `Fin 4` is triangle-free. -/
theorem cycleGraph_four_cliqueFree_three : (cycleGraph 4).CliqueFree 3 := by
  intro t ht
  rw [is3Clique_iff] at ht
  rcases ht with ⟨a, b, c, hab, hac, hbc, -⟩
  have hno : ∀ x y z : Fin 4,
      ¬ ((cycleGraph 4).Adj x y ∧ (cycleGraph 4).Adj x z ∧ (cycleGraph 4).Adj y z) := by
    decide
  exact hno a b c ⟨hab, hac, hbc⟩

private lemma cycleGraph_four_isClique_zero_one :
    (cycleGraph 4).IsClique (({0, 1} : Finset (Fin 4)) : Set (Fin 4)) := by
  rw [Finset.coe_insert, Finset.coe_singleton, isClique_pair]
  decide

private lemma cycleGraph_four_isClique_two_three :
    (cycleGraph 4).IsClique (({2, 3} : Finset (Fin 4)) : Set (Fin 4)) := by
  rw [Finset.coe_insert, Finset.coe_singleton, isClique_pair]
  decide

/-- Positive non-vacuity and sharpness witness on `Fin 4`: in `cycleGraph 4`, the disjoint
`2`-cliques `{0, 1}` and `{2, 3}` satisfy `CliqueFree 3`, admit a non-edge matching in
`(cycleGraph 4)ᶜ`, and attain equality in the bipartite edge bound `2 + 2 = 2 * 2`. -/
theorem cycleGraph_four_nonEdge_matching_and_tight_edges :
    Disjoint ({0, 1} : Finset (Fin 4)) {2, 3} ∧
      (cycleGraph 4).IsClique (({0, 1} : Finset (Fin 4)) : Set (Fin 4)) ∧
      (cycleGraph 4).IsClique (({2, 3} : Finset (Fin 4)) : Set (Fin 4)) ∧
      (cycleGraph 4).CliqueFree (({2, 3} : Finset (Fin 4)).card + 1) ∧
      (∃ M : Subgraph (cycleGraph 4)ᶜ,
        (({0, 1} : Finset (Fin 4)) : Set (Fin 4)) ⊆ M.verts ∧
        M.verts ⊆ (({0, 1} : Finset (Fin 4)) ∪ ({2, 3} : Finset (Fin 4)) : Set (Fin 4)) ∧
        M.IsMatching) ∧
      ((({0, 1} : Finset (Fin 4)) ×ˢ {2, 3}).filter fun p ↦ (cycleGraph 4).Adj p.1 p.2).card +
        ({0, 1} : Finset (Fin 4)).card =
        ({0, 1} : Finset (Fin 4)).card * ({2, 3} : Finset (Fin 4)).card := by
  have hB_card : ({2, 3} : Finset (Fin 4)).card + 1 = 3 := by decide
  have hfree : (cycleGraph 4).CliqueFree (({2, 3} : Finset (Fin 4)).card + 1) := by
    rw [hB_card]
    exact cycleGraph_four_cliqueFree_three
  have hmatch := exists_isMatching_compl_of_isClique fin_four_pair_disjoint
    cycleGraph_four_isClique_zero_one cycleGraph_four_isClique_two_three hfree
  have hle := card_bipartiteEdges_add_le_mul_of_isClique fin_four_pair_disjoint
    cycleGraph_four_isClique_zero_one cycleGraph_four_isClique_two_three hfree
  have hge : ({0, 1} : Finset (Fin 4)).card * ({2, 3} : Finset (Fin 4)).card ≤
      ((({0, 1} : Finset (Fin 4)) ×ˢ {2, 3}).filter fun p ↦ (cycleGraph 4).Adj p.1 p.2).card +
        ({0, 1} : Finset (Fin 4)).card := by
    decide
  exact ⟨fin_four_pair_disjoint, cycleGraph_four_isClique_zero_one,
    cycleGraph_four_isClique_two_three, hfree, hmatch, le_antisymm hle hge⟩

/-- The complete graph `⊤` on `Fin 4` is not `3`-clique-free. -/
theorem not_cliqueFree_completeGraph_four_three : ¬ (⊤ : SimpleGraph (Fin 4)).CliqueFree 3 := by
  intro hfree
  have hcl : (⊤ : SimpleGraph (Fin 4)).IsNClique 3 ({0, 1, 2} : Finset (Fin 4)) := by
    rw [isNClique_iff]
    exact ⟨IsClique.top _, by decide⟩
  exact hfree _ hcl

/-- Negative sharpness witness on `Fin 4`: in `K₄ = ⊤`, the disjoint `2`-cliques `{0, 1}` and
`{2, 3}` fail `CliqueFree 3` and admit no injective non-edge map from `{0, 1}` into `{2, 3}`. -/
theorem not_exists_injOn_not_adj_completeGraph_four :
    Disjoint ({0, 1} : Finset (Fin 4)) {2, 3} ∧
      (⊤ : SimpleGraph (Fin 4)).IsClique (({0, 1} : Finset (Fin 4)) : Set (Fin 4)) ∧
      (⊤ : SimpleGraph (Fin 4)).IsClique (({2, 3} : Finset (Fin 4)) : Set (Fin 4)) ∧
      ¬ (⊤ : SimpleGraph (Fin 4)).CliqueFree (({2, 3} : Finset (Fin 4)).card + 1) ∧
      ¬ ∃ f : Fin 4 → Fin 4,
        Set.InjOn f ({0, 1} : Finset (Fin 4)) ∧
        ∀ a ∈ ({0, 1} : Finset (Fin 4)),
          f a ∈ ({2, 3} : Finset (Fin 4)) ∧ ¬ (⊤ : SimpleGraph (Fin 4)).Adj a (f a) := by
  have hA : (⊤ : SimpleGraph (Fin 4)).IsClique (({0, 1} : Finset (Fin 4)) : Set (Fin 4)) :=
    IsClique.top _
  have hB : (⊤ : SimpleGraph (Fin 4)).IsClique (({2, 3} : Finset (Fin 4)) : Set (Fin 4)) :=
    IsClique.top _
  have hB_card : ({2, 3} : Finset (Fin 4)).card + 1 = 3 := by decide
  have hnotfree : ¬ (⊤ : SimpleGraph (Fin 4)).CliqueFree (({2, 3} : Finset (Fin 4)).card + 1) := by
    rw [hB_card]
    exact not_cliqueFree_completeGraph_four_three
  refine ⟨fin_four_pair_disjoint, hA, hB, hnotfree, ?_⟩
  rintro ⟨f, _, hf⟩
  obtain ⟨hf0B, hf0_nadj⟩ := hf 0 (by decide)
  have h0ne : (0 : Fin 4) ≠ f 0 :=
    fin_four_pair_disjoint.forall_ne_finset (by decide) hf0B
  exact hf0_nadj h0ne

/-- Negative `Subgraph` matching witness on `Fin 4`: in `(⊤ : SimpleGraph (Fin 4))ᶜ`, there is no
matching covering `{0, 1}` inside `{0, 1} ∪ {2, 3}`. -/
theorem not_exists_isMatching_compl_completeGraph_four :
    ¬ ∃ M : Subgraph (⊤ : SimpleGraph (Fin 4))ᶜ,
      (({0, 1} : Finset (Fin 4)) : Set (Fin 4)) ⊆ M.verts ∧
      M.verts ⊆ (({0, 1} : Finset (Fin 4)) ∪ ({2, 3} : Finset (Fin 4)) : Set (Fin 4)) ∧
      M.IsMatching := by
  rintro ⟨M, hAM, _, hM⟩
  obtain ⟨w, hw, -⟩ := hM (hAM (by decide : (0 : Fin 4) ∈ (({0, 1} : Finset (Fin 4)) : Set _)))
  have hadj := M.adj_sub hw
  rw [compl_adj] at hadj
  exact hadj.2 hadj.1

/-- Negative bipartite edge bound witness on `Fin 4`: in `K₄ = ⊤`, the disjoint `2`-cliques
`{0, 1}` and `{2, 3}` strictly exceed `A.card * B.card` when `A.card` is added. -/
theorem card_bipartiteEdges_completeGraph_four :
    ({0, 1} : Finset (Fin 4)).card * ({2, 3} : Finset (Fin 4)).card <
      ((({0, 1} : Finset (Fin 4)) ×ˢ {2, 3}).filter fun p ↦
        (⊤ : SimpleGraph (Fin 4)).Adj p.1 p.2).card +
      ({0, 1} : Finset (Fin 4)).card := by
  decide

private def starFourGraph : SimpleGraph (Fin 4) where
  Adj u v := (u = 1 ∧ v ≠ 1) ∨ (v = 1 ∧ u ≠ 1)
  symm.symm _ _ h := h.symm
  loopless := ⟨fun _ h ↦ by rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact h2 h1⟩

/-- Hypothesis-sharpness witness for `G.IsClique (B : Set V)` on `Fin 4`: the star `K_{1,3}`
centered at `1` is triangle-free with clique `{0, 1}`, yet `{2, 3}` is not a clique and no
non-edge injection maps `{0, 1}` into `{2, 3}` (since `1` is adjacent to both `2` and `3`). -/
theorem star_four_not_exists_injOn_not_adj :
    ∃ G : SimpleGraph (Fin 4),
      Disjoint ({0, 1} : Finset (Fin 4)) {2, 3} ∧
      G.IsClique (({0, 1} : Finset (Fin 4)) : Set (Fin 4)) ∧
      ¬ G.IsClique (({2, 3} : Finset (Fin 4)) : Set (Fin 4)) ∧
      G.CliqueFree (({2, 3} : Finset (Fin 4)).card + 1) ∧
      ¬ ∃ f : Fin 4 → Fin 4,
        Set.InjOn f ({0, 1} : Finset (Fin 4)) ∧
        ∀ a ∈ ({0, 1} : Finset (Fin 4)),
          f a ∈ ({2, 3} : Finset (Fin 4)) ∧ ¬ G.Adj a (f a) := by
  refine ⟨starFourGraph, fin_four_pair_disjoint, ?_, ?_, ?_, ?_⟩
  · rw [Finset.coe_insert, Finset.coe_singleton, isClique_pair]
    intro hne
    exact Or.inr ⟨rfl, hne⟩
  · intro hB
    have h23 := hB (by decide : (2 : Fin 4) ∈ (({2, 3} : Finset (Fin 4)) : Set (Fin 4)))
      (by decide : (3 : Fin 4) ∈ (({2, 3} : Finset (Fin 4)) : Set (Fin 4))) (by decide)
    rcases h23 with ⟨h, _⟩ | ⟨h, _⟩ <;> exact absurd h (by decide)
  · intro t ht
    have hB_card : ({2, 3} : Finset (Fin 4)).card + 1 = 3 := by decide
    rw [hB_card, is3Clique_iff] at ht
    rcases ht with ⟨a, b, c, hab, hac, hbc, -⟩
    rcases hab with ⟨rfl, hb⟩ | ⟨rfl, ha⟩
    · rcases hbc with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact hb rfl
      · exact hac.ne rfl
    · rcases hac with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact ha rfl
      · exact hbc.ne rfl
  · rintro ⟨f, _, hf⟩
    obtain ⟨hf1B, hf1_nadj⟩ := hf 1 (by decide)
    have h1ne : (1 : Fin 4) ≠ f 1 :=
      fin_four_pair_disjoint.forall_ne_finset (by decide) hf1B
    exact hf1_nadj (Or.inl ⟨rfl, h1ne.symm⟩)

/-- Hypothesis-sharpness witness for `Disjoint A B` on the `[Nontrivial]` carrier `Fin 2`: in
`K₂ = ⊤`, `A = B = {0, 1}` are cliques in a `3`-clique-free graph, yet `(⊤ : SimpleGraph (Fin 2))ᶜ`
admits no matching covering `A`. -/
theorem not_exists_isMatching_compl_completeGraph_two :
    (⊤ : SimpleGraph (Fin 2)).IsClique (({0, 1} : Finset (Fin 2)) : Set (Fin 2)) ∧
      (⊤ : SimpleGraph (Fin 2)).CliqueFree (({0, 1} : Finset (Fin 2)).card + 1) ∧
      ¬ ∃ M : Subgraph (⊤ : SimpleGraph (Fin 2))ᶜ,
        (({0, 1} : Finset (Fin 2)) : Set (Fin 2)) ⊆ M.verts ∧
        M.verts ⊆ (({0, 1} : Finset (Fin 2)) : Set (Fin 2)) ∧
        M.IsMatching := by
  refine ⟨IsClique.top _, cliqueFree_of_card_lt (by decide), ?_⟩
  rintro ⟨M, hAM, _, hM⟩
  obtain ⟨w, hw, -⟩ := hM (hAM (by decide : (0 : Fin 2) ∈ (({0, 1} : Finset (Fin 2)) : Set _)))
  have hadj := M.adj_sub hw
  rw [compl_adj] at hadj
  exact hadj.2 hadj.1

end Witnesses

end SimpleGraph
