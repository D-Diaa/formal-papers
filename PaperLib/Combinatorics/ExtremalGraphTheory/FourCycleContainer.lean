module

public import PaperLib.Combinatorics.ExtremalGraphTheory.FourCycleExtremal
public import PaperLib.Combinatorics.HypergraphRegularity.CodegreeContainer

import Mathlib.Tactic.Positivity

/-!
# Four-Cycle Hypergraph, Vertex-Cover Counting, and Sparse Containers

standard Lean axioms $4$-cycle hypergraph container theory on canonical `SimpleGraph` and
`TauCeti.UniformHypergraph` carriers:

1. `SimpleGraph.fourCycleHypergraph` on `↥G.edgeFinset` (`fourCycleHypergraph_def`,
   `mem_edges_fourCycleHypergraph_iff`, `isStrongIndep_fourCycleHypergraph_iff`,
   `maxCodegree_fourCycleHypergraph_{two,three,four}_le`, `card_edges_fourCycleHypergraph_ge`).
2. `SimpleGraph.exists_logb_card_c4FreeSubgraphs_le_of_vertexCover`:
   $\log_2 |\mathcal{I}_{C_4}(G)| \le c_1 |V(G)| \sqrt{|S|}$ for any vertex cover `S` of `G`.
3. `SimpleGraph.exists_sparse_c4Free_cover`: Morris–Saxton $C_4$ sparse container cover theorem.
4. Concrete witnesses `card_edges_fourCycleHypergraph_{top,bot}_fin_four`.
-/

public section

open Finset

namespace SimpleGraph

/-! ### 1. Four-Cycle 4-Uniform Hypergraph -/

section FourCycleHypergraph

variable {V : Type*}

private def crossEdges [DecidableEq V] (A B : Finset V) : Finset (Sym2 V) :=
  (A ×ˢ B).image fun p ↦ s(p.1, p.2)

private lemma mem_crossEdges_iff [DecidableEq V] {A B : Finset V} {e : Sym2 V} :
    e ∈ crossEdges A B ↔ ∃ x ∈ A, ∃ y ∈ B, s(x, y) = e := by
  simp only [crossEdges, mem_image, mem_product, Prod.exists]
  exact ⟨fun ⟨a, b, ⟨ha, hb⟩, h⟩ ↦ ⟨a, ha, b, hb, h⟩, fun ⟨a, ha, b, hb, h⟩ ↦ ⟨a, b, ⟨ha, hb⟩, h⟩⟩

private lemma crossEdges_comm [DecidableEq V] (A B : Finset V) :
    crossEdges A B = crossEdges B A := by
  ext e; simp only [mem_crossEdges_iff]
  exact ⟨fun ⟨x, hx, y, hy, h⟩ ↦ ⟨y, hy, x, hx, Sym2.eq_swap.trans h⟩,
    fun ⟨x, hx, y, hy, h⟩ ↦ ⟨y, hy, x, hx, Sym2.eq_swap.trans h⟩⟩

private lemma pair_mem_of_mem_crossEdges [DecidableEq V] {A B : Finset V} {x y : V}
    (h : s(x, y) ∈ crossEdges A B) : (x ∈ A ∧ y ∈ B) ∨ (x ∈ B ∧ y ∈ A) := by
  obtain ⟨u, hu, v, hv, huv⟩ := mem_crossEdges_iff.mp h
  rcases Sym2.eq_iff.mp huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  exacts [Or.inl ⟨hu, hv⟩, Or.inr ⟨hv, hu⟩]

private lemma eq_pair_of_mem_of_card_two [DecidableEq V] {A : Finset V} {a b : V}
    (ha : a ∈ A) (hb : b ∈ A) (hab : a ≠ b) (hA : #A = 2) : A = {a, b} :=
  (eq_of_subset_of_card_le (insert_subset ha (singleton_subset_iff.mpr hb))
    (by rw [card_pair hab, hA])).symm

private lemma card_crossEdges_of_disjoint [DecidableEq V] {A B : Finset V}
    (hdisj : Disjoint A B) : #(crossEdges A B) = #A * #B := by
  rw [crossEdges, card_image_of_injOn, card_product]
  rintro ⟨x₁, y₁⟩ h₁ ⟨x₂, y₂⟩ h₂ heq
  rw [mem_coe, mem_product] at h₁ h₂
  rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact absurd h₂.2 (Finset.disjoint_left.mp hdisj h₁.1)

private lemma crossEdges_eq_iff [DecidableEq V] {A₁ B₁ A₂ B₂ : Finset V}
    (hA₁ : #A₁ = 2) (hB₁ : #B₁ = 2) (hA₂ : #A₂ = 2) (hB₂ : #B₂ = 2)
    (hd₂ : Disjoint A₂ B₂) :
    crossEdges A₁ B₁ = crossEdges A₂ B₂ ↔ (A₁ = A₂ ∧ B₁ = B₂) ∨ (A₁ = B₂ ∧ B₁ = A₂) := by
  refine ⟨fun heq ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨a, c, hac, rfl⟩ := card_eq_two.mp hA₁
    obtain ⟨b, d, hbd, rfl⟩ := card_eq_two.mp hB₁
    have hmem : ∀ x ∈ ({a, c} : Finset V), ∀ y ∈ ({b, d} : Finset V),
        (x ∈ A₂ ∧ y ∈ B₂) ∨ (x ∈ B₂ ∧ y ∈ A₂) := fun x hx y hy ↦
      pair_mem_of_mem_crossEdges (heq ▸ mem_crossEdges_iff.mpr ⟨x, hx, y, hy, rfl⟩)
    have hnb : ∀ z, ¬ (z ∈ A₂ ∧ z ∈ B₂) := fun z ⟨h1, h2⟩ ↦ Finset.disjoint_left.mp hd₂ h1 h2
    rcases hmem a (by simp) b (by simp) with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · have hdB := ((hmem a (by simp) d (by simp)).resolve_right fun h ↦ hnb a ⟨ha, h.1⟩).2
      have hcA := ((hmem c (by simp) b (by simp)).resolve_right fun h ↦ hnb b ⟨h.2, hb⟩).1
      exact Or.inl ⟨(eq_pair_of_mem_of_card_two ha hcA hac hA₂).symm,
        (eq_pair_of_mem_of_card_two hb hdB hbd hB₂).symm⟩
    · have hdA := ((hmem a (by simp) d (by simp)).resolve_left fun h ↦ hnb a ⟨h.1, ha⟩).2
      have hcB := ((hmem c (by simp) b (by simp)).resolve_left fun h ↦ hnb b ⟨hb, h.2⟩).1
      exact Or.inr ⟨(eq_pair_of_mem_of_card_two ha hcB hac hB₂).symm,
        (eq_pair_of_mem_of_card_two hb hdA hbd hA₂).symm⟩
  · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [rfl, crossEdges_comm _ _]

private def liftCrossEdges [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) : Finset ↥G.edgeFinset :=
  G.edgeFinset.attach.filter fun e ↦ e.1 ∈ crossEdges A B

private lemma image_val_liftCrossEdges [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {A B : Finset V}
    (hadj : ∀ x ∈ A, ∀ y ∈ B, G.Adj x y) :
    (liftCrossEdges G A B).image Subtype.val = crossEdges A B := by
  ext e
  simp only [liftCrossEdges, mem_image, mem_filter, mem_attach, true_and, Subtype.exists]
  refine ⟨fun ⟨_, _, hm, h⟩ ↦ h ▸ hm, fun he ↦ ?_⟩
  obtain ⟨x, hx, y, hy, rfl⟩ := mem_crossEdges_iff.mp he
  exact ⟨s(x, y), G.mem_edgeFinset.mpr (hadj x hx y hy), he, rfl⟩

private def fourCyclePairs [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : Finset (Finset V × Finset V) :=
  let P := (univ : Finset V).powersetCard 2
  (P ×ˢ P).filter fun p ↦ Disjoint p.1 p.2 ∧ ∀ x ∈ p.1, ∀ y ∈ p.2, G.Adj x y

private lemma mem_fourCyclePairs_iff [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {p : Finset V × Finset V} :
    p ∈ fourCyclePairs G ↔
      #p.1 = 2 ∧ #p.2 = 2 ∧ Disjoint p.1 p.2 ∧ ∀ x ∈ p.1, ∀ y ∈ p.2, G.Adj x y := by
  simp [fourCyclePairs, mem_powersetCard, and_assoc]

/-- The **four-cycle $4$-uniform hypergraph** on the edge set `↥G.edgeFinset` of a finite simple
graph `G`: its hyperedges are the $4$-element edge sets of copies of $C_4 \cong K_{2, 2}$ in `G`. -/
def fourCycleHypergraph [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : TauCeti.UniformHypergraph 4 ↥G.edgeFinset where
  edges := (fourCyclePairs G).image fun p ↦ liftCrossEdges G p.1 p.2
  edge_card E hE := by
    obtain ⟨⟨A, B⟩, hp, rfl⟩ := mem_image.mp hE
    obtain ⟨hA, hB, hdisj, hadj⟩ := (mem_fourCyclePairs_iff G).mp hp
    rw [← card_image_of_injective _ Subtype.val_injective, image_val_liftCrossEdges G hadj,
      card_crossEdges_of_disjoint hdisj, hA, hB]

/-- Definitional unfolding of `SimpleGraph.fourCycleHypergraph`. -/
theorem fourCycleHypergraph_def [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (fourCycleHypergraph G).edges =
      (((univ : Finset V).powersetCard 2 ×ˢ (univ : Finset V).powersetCard 2).filter
        fun p ↦ Disjoint p.1 p.2 ∧ ∀ x ∈ p.1, ∀ y ∈ p.2, G.Adj x y).image
          fun p ↦ G.edgeFinset.attach.filter fun e ↦
            e.1 ∈ (p.1 ×ˢ p.2).image fun q ↦ s(q.1, q.2) := by
  rfl

/-- Membership characterization for the hyperedges of `SimpleGraph.fourCycleHypergraph`. -/
theorem mem_edges_fourCycleHypergraph_iff [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {E : Finset ↥G.edgeFinset} :
    E ∈ (fourCycleHypergraph G).edges ↔
      ∃ A B : Finset V, #A = 2 ∧ #B = 2 ∧ Disjoint A B ∧
        (∀ x ∈ A, ∀ y ∈ B, G.Adj x y) ∧
        ∀ e : ↥G.edgeFinset, e ∈ E ↔ ∃ x ∈ A, ∃ y ∈ B, e.1 = s(x, y) := by
  simp only [fourCycleHypergraph, mem_image, Prod.exists, mem_fourCyclePairs_iff]
  refine ⟨fun ⟨A, B, ⟨hA, hB, hd, ha⟩, hE⟩ ↦ ⟨A, B, hA, hB, hd, ha, fun e ↦ by
    subst hE; simp [liftCrossEdges, mem_crossEdges_iff, eq_comm]⟩,
    fun ⟨A, B, hA, hB, hd, ha, hm⟩ ↦ ⟨A, B, ⟨hA, hB, hd, ha⟩, by
      ext e; simp [liftCrossEdges, mem_crossEdges_iff, hm, eq_comm]⟩⟩

private lemma adj_of_mem_image_edgeFinset [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {I : Finset ↥G.edgeFinset} {u v : V}
    (h : s(u, v) ∈ I.image Subtype.val) : G.Adj u v := by
  obtain ⟨e, _, he⟩ := mem_image.mp h
  have h1 : s(u, v) ∈ G.edgeSet := he ▸ G.mem_edgeFinset.mp e.2
  exact G.mem_edgeSet.mp h1

/-- A subset `I : Finset ↥G.edgeFinset` is strongly independent in `fourCycleHypergraph G` if and
only if the corresponding spanning subgraph of `G` is $C_4$-free. -/
theorem isStrongIndep_fourCycleHypergraph_iff [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (I : Finset ↥G.edgeFinset) :
    (fourCycleHypergraph G).IsStrongIndep I ↔
      (cycleGraph 4).Free
        (SimpleGraph.fromEdgeSet ((I.image Subtype.val : Finset (Sym2 V)) : Set (Sym2 V))) := by
  classical
  set H := SimpleGraph.fromEdgeSet ((I.image Subtype.val : Finset (Sym2 V)) : Set (Sym2 V))
  have hadjH : ∀ u v : V, H.Adj u v ↔ s(u, v) ∈ I.image Subtype.val := fun u v ↦ by
    simp only [H, fromEdgeSet_adj, mem_coe]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, (adj_of_mem_image_edgeFinset h).ne⟩⟩
  rw [TauCeti.UniformHypergraph.isStrongIndep_iff,
    free_cycleGraph_four_iff_card_commonNeighbors_le_one]
  constructor
  · intro hind u v huv
    by_contra hlt; push Not at hlt
    obtain ⟨b, hb, d, hd, hbd⟩ := Finset.one_lt_card.mp hlt
    simp only [mem_inter, mem_neighborFinset, hadjH] at hb hd
    have hxyI : ∀ x ∈ ({u, v} : Finset V), ∀ y ∈ ({b, d} : Finset V),
        s(x, y) ∈ I.image Subtype.val := fun x hx y hy ↦ by
      simp only [mem_insert, mem_singleton] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      exacts [hb.1, hd.1, hb.2, hd.2]
    have hdisj : Disjoint ({u, v} : Finset V) ({b, d} : Finset V) :=
      Finset.disjoint_left.mpr fun x hx hx' ↦ G.loopless.irrefl x
        (adj_of_mem_image_edgeFinset (hxyI x hx x hx'))
    have hEmem : liftCrossEdges G {u, v} {b, d} ∈ (fourCycleHypergraph G).edges :=
      (mem_edges_fourCycleHypergraph_iff G).mpr ⟨{u, v}, {b, d}, card_pair huv, card_pair hbd,
        hdisj, fun x hx y hy ↦ adj_of_mem_image_edgeFinset (hxyI x hx y hy),
        fun e ↦ by simp [liftCrossEdges, mem_crossEdges_iff, eq_comm]⟩
    refine hind _ hEmem fun e he ↦ ?_
    obtain ⟨x, hx, y, hy, hxy⟩ := mem_crossEdges_iff.mp (mem_filter.mp he).2
    obtain ⟨e', he'I, he'eq⟩ := mem_image.mp (hxy ▸ hxyI x hx y hy)
    exact Subtype.ext he'eq ▸ he'I
  · intro hfree E hE hsub
    obtain ⟨A, B, hA, hB, _, hadj, hEmem⟩ := (mem_edges_fourCycleHypergraph_iff G).mp hE
    obtain ⟨u, v, huv, rfl⟩ := card_eq_two.mp hA
    obtain ⟨b, d, hbd, rfl⟩ := card_eq_two.mp hB
    have hcn : ({b, d} : Finset V) ⊆ H.neighborFinset u ∩ H.neighborFinset v := fun y hy ↦ by
      simp only [mem_inter, mem_neighborFinset, hadjH]
      exact ⟨mem_image.mpr ⟨⟨s(u, y), G.mem_edgeFinset.mpr (hadj u (by simp) y hy)⟩,
          hsub ((hEmem _).mpr ⟨u, by simp, y, hy, rfl⟩), rfl⟩,
        mem_image.mpr ⟨⟨s(v, y), G.mem_edgeFinset.mpr (hadj v (by simp) y hy)⟩,
          hsub ((hEmem _).mpr ⟨v, by simp, y, hy, rfl⟩), rfl⟩⟩
    have hle := (card_le_card hcn).trans (hfree huv)
    rw [card_pair hbd] at hle; omega

/-- The maximum $4$-codegree of `fourCycleHypergraph G` is at most `1`. -/
theorem maxCodegree_fourCycleHypergraph_four_le [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (fourCycleHypergraph G).maxCodegree 4 ≤ 1 := by
  rw [TauCeti.UniformHypergraph.maxCodegree_def]
  exact Finset.sup_le fun _ hT ↦
    TauCeti.UniformHypergraph.codegree_le_one_of_card_eq _ (mem_powersetCard.mp hT).2

private lemma liftCrossEdges_comm [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) :
    liftCrossEdges G A B = liftCrossEdges G B A := by simp [liftCrossEdges, crossEdges_comm]

private lemma mem_edges_fourCycleHypergraph_lift_iff [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {E : Finset ↥G.edgeFinset} :
    E ∈ (fourCycleHypergraph G).edges ↔
      ∃ A B : Finset V, #A = 2 ∧ #B = 2 ∧ Disjoint A B ∧
        (∀ x ∈ A, ∀ y ∈ B, G.Adj x y) ∧ E = liftCrossEdges G A B := by
  simp only [fourCycleHypergraph, mem_image, Prod.exists, mem_fourCyclePairs_iff, eq_comm]
  exact ⟨fun ⟨A, B, ⟨hA, hB, hd, ha⟩, hE⟩ ↦ ⟨A, B, hA, hB, hd, ha, hE⟩,
    fun ⟨A, B, hA, hB, hd, ha, hE⟩ ↦ ⟨A, B, ⟨hA, hB, hd, ha⟩, hE⟩⟩

private lemma pair_mem_of_mem_image_lift [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {T : Finset ↥G.edgeFinset} {A B : Finset V}
    (hT : T ⊆ liftCrossEdges G A B) {x y : V} (hm : s(x, y) ∈ T.image Subtype.val) :
    (x ∈ A ∧ y ∈ B) ∨ (x ∈ B ∧ y ∈ A) := by
  obtain ⟨e, heT, hxy⟩ := mem_image.mp hm
  exact pair_mem_of_mem_crossEdges (hxy ▸ (mem_filter.mp (hT heT)).2)

/-- The maximum $3$-codegree of `fourCycleHypergraph G` is at most `1`: any three edges of a
$4$-cycle uniquely determine its fourth edge. -/
theorem maxCodegree_fourCycleHypergraph_three_le [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (fourCycleHypergraph G).maxCodegree 3 ≤ 1 := by
  rw [TauCeti.UniformHypergraph.maxCodegree_def]
  refine Finset.sup_le fun T hT ↦ ?_
  have hT3 : #T = 3 := (mem_powersetCard.mp hT).2
  rw [TauCeti.UniformHypergraph.codegree_def, Finset.card_le_one]
  intro E₁ hE₁ E₂ hE₂
  rcases mem_filter.mp hE₁ with ⟨hE₁mem, hTE₁⟩; rcases mem_filter.mp hE₂ with ⟨hE₂mem, hTE₂⟩
  obtain ⟨A₁, B₁, hA₁, hB₁, hd₁, hadj₁, rfl⟩ :=
    (mem_edges_fourCycleHypergraph_lift_iff G).mp hE₁mem
  obtain ⟨A₂, B₂, hA₂, hB₂, hd₂, _, rfl⟩ :=
    (mem_edges_fourCycleHypergraph_lift_iff G).mp hE₂mem
  obtain ⟨a, c, hac, rfl⟩ := card_eq_two.mp hA₁; obtain ⟨b, d, hbd, rfl⟩ := card_eq_two.mp hB₁
  have hmem₂ := fun {x y : V} (hm : s(x, y) ∈ T.image Subtype.val) ↦
    pair_mem_of_mem_image_lift hTE₂ hm
  obtain ⟨e₀, he₀⟩ := card_eq_one.mp (by
    rw [card_sdiff_of_subset hTE₁, (fourCycleHypergraph G).edge_card _ hE₁mem, hT3] :
    #(liftCrossEdges G {a, c} {b, d} \ T) = 1)
  have hinT : ∀ x (hx : x ∈ ({a, c} : Finset V)) y (hy : y ∈ ({b, d} : Finset V)),
      s(x, y) ≠ e₀.1 → s(x, y) ∈ T.image Subtype.val := fun x hx y hy hne ↦ by
    let e : ↥G.edgeFinset := ⟨s(x, y), G.mem_edgeFinset.mpr (hadj₁ x hx y hy)⟩
    have heT : e ∈ T := by
      by_contra hnot
      have : e ∈ liftCrossEdges G {a, c} {b, d} \ T := mem_sdiff.mpr
        ⟨mem_filter.mpr ⟨mem_attach _ _, mem_crossEdges_iff.mpr ⟨x, hx, y, hy, rfl⟩⟩, hnot⟩
      rw [he₀, mem_singleton] at this; exact hne (congrArg Subtype.val this)
    exact mem_image.mpr ⟨e, heT, rfl⟩
  obtain ⟨x₀, hx₀, y₀, hy₀, he₀eq⟩ := mem_crossEdges_iff.mp (show e₀.1 ∈ crossEdges {a, c} {b, d} by
    have h := (mem_sdiff.mp (he₀ ▸ mem_singleton_self e₀)).1; simpa [liftCrossEdges] using h)
  obtain ⟨x, hx⟩ := card_pos.mp (by rw [card_erase_of_mem hx₀, card_pair hac]; omega :
    0 < #(Finset.erase ({a, c} : Finset V) x₀))
  obtain ⟨y, hy⟩ := card_pos.mp (by rw [card_erase_of_mem hy₀, card_pair hbd]; omega :
    0 < #(Finset.erase ({b, d} : Finset V) y₀))
  have hne : ∀ u ∈ ({a, c} : Finset V), ∀ v ∈ ({b, d} : Finset V),
      (u ≠ x₀ ∨ v ≠ y₀) → s(u, v) ≠ e₀.1 := fun u hu _ _ hneq heq ↦ by
    rcases Sym2.eq_iff.mp (heq.trans he₀eq.symm) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rcases hneq with h | h <;> exact h rfl
    · exact Finset.disjoint_left.mp hd₁ hu hy₀
  have hxb := hinT x (mem_of_mem_erase hx) b (by simp)
    (hne x (mem_of_mem_erase hx) b (by simp) (Or.inl (ne_of_mem_erase hx)))
  have hxd := hinT x (mem_of_mem_erase hx) d (by simp)
    (hne x (mem_of_mem_erase hx) d (by simp) (Or.inl (ne_of_mem_erase hx)))
  have hay := hinT a (by simp) y (mem_of_mem_erase hy)
    (hne a (by simp) y (mem_of_mem_erase hy) (Or.inr (ne_of_mem_erase hy)))
  have hcy := hinT c (by simp) y (mem_of_mem_erase hy)
    (hne c (by simp) y (mem_of_mem_erase hy) (Or.inr (ne_of_mem_erase hy)))
  have hnb : ∀ z, ¬ (z ∈ A₂ ∧ z ∈ B₂) := fun z ⟨h1, h2⟩ ↦ Finset.disjoint_left.mp hd₂ h1 h2
  rcases hmem₂ hxb with ⟨hxA, hbB⟩ | ⟨hxB, hbA⟩
  · have hdB := ((hmem₂ hxd).resolve_right fun h ↦ hnb x ⟨hxA, h.1⟩).2
    have hBeq := eq_pair_of_mem_of_card_two hbB hdB hbd hB₂
    have hyB : y ∈ B₂ := hBeq.symm ▸ mem_of_mem_erase hy
    have haA := ((hmem₂ hay).resolve_right fun h ↦ hnb y ⟨h.2, hyB⟩).1
    have hcA := ((hmem₂ hcy).resolve_right fun h ↦ hnb y ⟨h.2, hyB⟩).1
    rw [eq_pair_of_mem_of_card_two haA hcA hac hA₂, hBeq]
  · have hdA := ((hmem₂ hxd).resolve_left fun h ↦ hnb x ⟨h.1, hxB⟩).2
    have hAeq := eq_pair_of_mem_of_card_two hbA hdA hbd hA₂
    have hyA : y ∈ A₂ := hAeq.symm ▸ mem_of_mem_erase hy
    have haB := ((hmem₂ hay).resolve_left fun h ↦ hnb y ⟨hyA, h.2⟩).1
    have hcB := ((hmem₂ hcy).resolve_left fun h ↦ hnb y ⟨hyA, h.2⟩).1
    rw [hAeq, eq_pair_of_mem_of_card_two haB hcB hac hB₂, liftCrossEdges_comm]

private lemma codegree_fourCycleHypergraph_le_maxDegree_of_share_vertex
    [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {T : Finset ↥G.edgeFinset} (w x y : V) (hxy : x ≠ y)
    (hx : s(w, x) ∈ T.image Subtype.val) (hy : s(w, y) ∈ T.image Subtype.val) :
    (fourCycleHypergraph G).codegree T ≤ G.maxDegree := by
  rw [TauCeti.UniformHypergraph.codegree_def]
  have hsub : (fourCycleHypergraph G).edges.filter (T ⊆ ·) ⊆
      (G.neighborFinset x).image (fun z ↦ liftCrossEdges G {w, z} {x, y}) := by
    intro E hE
    rcases mem_filter.mp hE with ⟨hEmem, hTE⟩
    obtain ⟨A, B, hA, hB, hdisj, hadj, rfl⟩ := (mem_edges_fourCycleHypergraph_lift_iff G).mp hEmem
    have hnb : ∀ z, ¬ (z ∈ A ∧ z ∈ B) := fun z ⟨h1, h2⟩ ↦ Finset.disjoint_left.mp hdisj h1 h2
    rcases pair_mem_of_mem_image_lift hTE hx with ⟨hwA, hxB⟩ | ⟨hwB, hxA⟩
    · have hyB := ((pair_mem_of_mem_image_lift hTE hy).resolve_right fun h ↦ hnb w ⟨hwA, h.1⟩).2
      obtain ⟨z, hz⟩ := card_pos.mp (by rw [card_erase_of_mem hwA, hA]; omega : 0 < #(A.erase w))
      exact mem_image.mpr ⟨z,
        (G.mem_neighborFinset x z).mpr (hadj z (mem_of_mem_erase hz) x hxB).symm,
        by rw [eq_pair_of_mem_of_card_two hwA (mem_of_mem_erase hz) (ne_of_mem_erase hz).symm hA,
          eq_pair_of_mem_of_card_two hxB hyB hxy hB]⟩
    · have hyA := ((pair_mem_of_mem_image_lift hTE hy).resolve_left fun h ↦ hnb w ⟨h.1, hwB⟩).2
      obtain ⟨z, hz⟩ := card_pos.mp (by rw [card_erase_of_mem hwB, hB]; omega : 0 < #(B.erase w))
      exact mem_image.mpr ⟨z, (G.mem_neighborFinset x z).mpr (hadj x hxA z (mem_of_mem_erase hz)),
        by rw [eq_pair_of_mem_of_card_two hxA hyA hxy hA,
          eq_pair_of_mem_of_card_two hwB (mem_of_mem_erase hz) (ne_of_mem_erase hz).symm hB,
          liftCrossEdges_comm]⟩
  exact ((card_le_card hsub).trans card_image_le).trans
    (by rw [card_neighborFinset_eq_degree]; exact G.degree_le_maxDegree x)

/-- The maximum $2$-codegree of `fourCycleHypergraph G` is at most `G.maxDegree + 2`: two
vertex-disjoint edges extend to at most `2` four-cycles, while two adjacent edges extend to at
most `G.maxDegree` four-cycles. -/
theorem maxCodegree_fourCycleHypergraph_two_le [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (fourCycleHypergraph G).maxCodegree 2 ≤ G.maxDegree + 2 := by
  rw [TauCeti.UniformHypergraph.maxCodegree_def]
  refine Finset.sup_le fun T hT ↦ ?_
  obtain ⟨⟨s₁, hs₁⟩, ⟨s₂, hs₂⟩, hne, rfl⟩ := card_eq_two.mp (mem_powersetCard.mp hT).2
  induction s₁ using Sym2.ind with | _ u₁ v₁ =>
  induction s₂ using Sym2.ind with | _ u₂ v₂ =>
  have hsne : s(u₁, v₁) ≠ s(u₂, v₂) := fun h ↦ hne (Subtype.ext h)
  by_cases h1 : u₁ = u₂
  · subst h1
    exact (codegree_fourCycleHypergraph_le_maxDegree_of_share_vertex G u₁ v₁ v₂
      (fun h ↦ hsne (by rw [h])) (by simp) (by simp)).trans (Nat.le_add_right _ 2)
  · by_cases h2 : u₁ = v₂
    · subst h2
      exact (codegree_fourCycleHypergraph_le_maxDegree_of_share_vertex G u₁ v₁ u₂
        (fun h ↦ hsne (by rw [h, Sym2.eq_swap])) (by simp)
        (by simp [Sym2.eq_swap])).trans (Nat.le_add_right _ 2)
    · by_cases h3 : v₁ = u₂
      · subst h3
        exact (codegree_fourCycleHypergraph_le_maxDegree_of_share_vertex G v₁ u₁ v₂
          (fun h ↦ hsne (by rw [h, Sym2.eq_swap])) (by simp [Sym2.eq_swap])
          (by simp)).trans (Nat.le_add_right _ 2)
      · by_cases h4 : v₁ = v₂
        · subst h4
          exact (codegree_fourCycleHypergraph_le_maxDegree_of_share_vertex G v₁ u₁ u₂
            h1 (by simp [Sym2.eq_swap]) (by simp [Sym2.eq_swap])).trans (Nat.le_add_right _ 2)
        · rw [TauCeti.UniformHypergraph.codegree_def]
          have hsub : (fourCycleHypergraph G).edges.filter
              ({⟨s(u₁, v₁), hs₁⟩, ⟨s(u₂, v₂), hs₂⟩} ⊆ ·) ⊆
              {liftCrossEdges G {u₁, u₂} {v₁, v₂}, liftCrossEdges G {u₁, v₂} {v₁, u₂}} := by
            intro E hE
            rcases mem_filter.mp hE with ⟨hEmem, hTE⟩
            obtain ⟨A, B, hA, hB, _, _, rfl⟩ := (mem_edges_fourCycleHypergraph_lift_iff G).mp hEmem
            have hp1 := pair_mem_of_mem_image_lift hTE (x := u₁) (y := v₁) (by simp)
            have hp2 := pair_mem_of_mem_image_lift hTE (x := u₂) (y := v₂) (by simp)
            simp only [mem_insert, mem_singleton]
            rcases hp1 with ⟨hu1A, hv1B⟩ | ⟨hu1B, hv1A⟩ <;>
              rcases hp2 with ⟨hu2A, hv2B⟩ | ⟨hu2B, hv2A⟩
            · left; rw [eq_pair_of_mem_of_card_two hu1A hu2A h1 hA,
                eq_pair_of_mem_of_card_two hv1B hv2B h4 hB]
            · right; rw [eq_pair_of_mem_of_card_two hu1A hv2A h2 hA,
                eq_pair_of_mem_of_card_two hv1B hu2B h3 hB]
            · right; rw [eq_pair_of_mem_of_card_two hv1A hu2A h3 hA,
                eq_pair_of_mem_of_card_two hu1B hv2B h2 hB, liftCrossEdges_comm]
            · left; rw [eq_pair_of_mem_of_card_two hv1A hv2A h4 hA,
                eq_pair_of_mem_of_card_two hu1B hu2B h1 hB, liftCrossEdges_comm]
          exact ((card_le_card hsub).trans card_le_two).trans (Nat.le_add_left 2 _)

private lemma sum_offDiag_eq_sum_erase [Fintype V] [DecidableEq V] {M : Type*}
    [AddCommMonoid M] (g : V × V → M) :
    ∑ p ∈ (univ : Finset V).offDiag, g p = ∑ u : V, ∑ v ∈ univ.erase u, g (u, v) := by
  have hEq : (univ : Finset V).offDiag =
      ((univ : Finset V) ×ˢ (univ : Finset V)).filter (fun p ↦ p.1 ≠ p.2) := by
    ext ⟨u, v⟩; simp [mem_offDiag]
  rw [hEq, sum_filter, sum_product]
  refine sum_congr rfl fun u _ ↦ ?_
  rw [← sum_filter]; congr 1; ext v; simp [ne_comm]

private lemma card_fourCyclePairs_eq_two_mul [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    #(fourCyclePairs G) = 2 * #(fourCycleHypergraph G).edges := by
  let f : Finset V × Finset V → Finset ↥G.edgeFinset := fun p ↦ liftCrossEdges G p.1 p.2
  have hfib : ∀ E ∈ (fourCycleHypergraph G).edges,
      #((fourCyclePairs G).filter fun p ↦ f p = E) = 2 := by
    intro E hE
    obtain ⟨⟨A, B⟩, hp, rfl⟩ := mem_image.mp hE
    obtain ⟨hA, hB, hdisj, hadj⟩ := (mem_fourCyclePairs_iff G).mp hp
    have hswap : (B, A) ∈ fourCyclePairs G :=
      (mem_fourCyclePairs_iff G).mpr ⟨hB, hA, hdisj.symm, fun x hx y hy ↦ (hadj y hy x hx).symm⟩
    have hne : (A, B) ≠ (B, A) := fun heq ↦ by
      have hAB : A = B := congrArg Prod.fst heq
      obtain ⟨x, hx⟩ := card_pos.mp (by rw [hA]; decide : 0 < #A)
      exact Finset.disjoint_left.mp hdisj hx (hAB ▸ hx)
    have hset : (fourCyclePairs G).filter (fun p ↦ f p = f (A, B)) = {(A, B), (B, A)} := by
      ext ⟨A', B'⟩
      simp only [mem_filter, mem_insert, mem_singleton, Prod.mk.injEq]
      refine ⟨fun ⟨hp', hfeq⟩ ↦ ?_, fun h ↦ by
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [⟨hp, rfl⟩, ⟨hswap, by simp [f, liftCrossEdges, crossEdges_comm]⟩]⟩
      obtain ⟨hA', hB', _, hadj'⟩ := (mem_fourCyclePairs_iff G).mp hp'
      have hc := congrArg (Finset.image Subtype.val) hfeq
      rw [image_val_liftCrossEdges G hadj', image_val_liftCrossEdges G hadj] at hc
      exact (crossEdges_eq_iff hA' hB' hA hB hdisj).mp hc
    rw [hset, card_pair hne]
  have hsum := Finset.card_eq_sum_card_fiberwise (f := f) (s := fourCyclePairs G)
    (t := (fourCycleHypergraph G).edges) (fun p hp ↦ mem_image_of_mem f hp)
  rw [hsum, sum_congr rfl hfib, sum_const, smul_eq_mul, mul_comm]

private lemma eight_mul_card_edges_fourCycleHypergraph [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    8 * #(fourCycleHypergraph G).edges =
      ∑ u : V, ∑ v ∈ univ.erase u,
        #(G.neighborFinset u ∩ G.neighborFinset v) *
          (#(G.neighborFinset u ∩ G.neighborFinset v) - 1) := by
  let g : Finset V → ℕ := fun A ↦
    #(((univ : Finset V).powersetCard 2).filter
      fun B ↦ Disjoint A B ∧ ∀ x ∈ A, ∀ y ∈ B, G.Adj x y)
  have h1 : #(fourCyclePairs G) = ∑ A ∈ (univ : Finset V).powersetCard 2, g A := by
    rw [fourCyclePairs, card_filter, sum_product]
    exact sum_congr rfl fun A _ ↦ by rw [← card_filter]
  have hinner : ∀ u v : V, u ≠ v →
      g {u, v} = (#(G.neighborFinset u ∩ G.neighborFinset v)).choose 2 := fun u v _ ↦ by
    have hset : ((univ : Finset V).powersetCard 2).filter
        (fun B ↦ Disjoint ({u, v} : Finset V) B ∧
          ∀ x ∈ ({u, v} : Finset V), ∀ y ∈ B, G.Adj x y) =
        (G.neighborFinset u ∩ G.neighborFinset v).powersetCard 2 := by
      ext B; simp only [mem_filter, mem_powersetCard, subset_univ, true_and]
      refine ⟨fun ⟨hB2, _, ha⟩ ↦ ⟨fun y hy ↦ mem_inter.mpr
          ⟨(G.mem_neighborFinset u y).mpr (ha u (by simp) y hy),
           (G.mem_neighborFinset v y).mpr (ha v (by simp) y hy)⟩, hB2⟩,
        fun ⟨hBsub, hB2⟩ ↦ ⟨hB2, Finset.disjoint_left.mpr fun x hx hxB ↦ ?_, fun x hx y hy ↦ ?_⟩⟩
      · rcases mem_inter.mp (hBsub hxB) with ⟨hu, hv⟩; rw [mem_neighborFinset] at hu hv
        rcases mem_insert.mp hx with rfl | hx'
        · exact G.loopless.irrefl x hu
        · rw [mem_singleton.mp hx'] at hv; exact G.loopless.irrefl v hv
      · rcases mem_inter.mp (hBsub hy) with ⟨hu, hv⟩; rw [mem_neighborFinset] at hu hv
        rcases mem_insert.mp hx with rfl | hx'
        · exact hu
        · rwa [mem_singleton.mp hx']
    dsimp only [g]; rw [hset, card_powersetCard]
  have hfib : ∑ p ∈ (univ : Finset V).offDiag, g {p.1, p.2} =
      2 * ∑ A ∈ (univ : Finset V).powersetCard 2, g A := by
    have hmap : ∀ p ∈ (univ : Finset V).offDiag, ({p.1, p.2} : Finset V) ∈
        (univ : Finset V).powersetCard 2 := fun p hp ↦
      mem_powersetCard.mpr ⟨subset_univ _, card_pair (mem_offDiag.mp hp).2.2⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmap, mul_sum]
    refine sum_congr rfl fun A hA ↦ ?_
    obtain ⟨u, v, huv, rfl⟩ := card_eq_two.mp (mem_powersetCard.mp hA).2
    have hset : (univ : Finset V).offDiag.filter (fun p ↦ ({p.1, p.2} : Finset V) = {u, v}) =
        {(u, v), (v, u)} := by
      ext ⟨x, y⟩
      simp only [mem_filter, mem_offDiag, mem_univ, true_and, mem_insert, mem_singleton,
        Prod.mk.injEq]
      refine ⟨fun ⟨hxy, heq⟩ ↦ ?_, fun h ↦ by
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [⟨huv, rfl⟩, ⟨huv.symm, pair_comm _ _⟩]⟩
      have hx : x ∈ ({u, v} : Finset V) := heq ▸ mem_insert_self _ _
      have hy : y ∈ ({u, v} : Finset V) := heq ▸ by simp
      simp only [mem_insert, mem_singleton] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      exacts [absurd rfl hxy, Or.inl ⟨rfl, rfl⟩, Or.inr ⟨rfl, rfl⟩, absurd rfl hxy]
    rw [hset, sum_pair (fun h ↦ huv (Prod.mk.inj h).1), pair_comm v u, two_mul]
  have h2c : ∀ k : ℕ, 2 * k.choose 2 = k * (k - 1) := fun k ↦ by
    rw [Nat.choose_two_right]; exact Nat.mul_div_cancel' (Nat.even_mul_pred_self k).two_dvd
  calc 8 * #(fourCycleHypergraph G).edges
      = 4 * #(fourCyclePairs G) := by rw [card_fourCyclePairs_eq_two_mul]; ring
    _ = 2 * (2 * ∑ A ∈ (univ : Finset V).powersetCard 2, g A) := by rw [h1]; ring
    _ = 2 * ∑ u : V, ∑ v ∈ univ.erase u, g {u, v} := by rw [← hfib, sum_offDiag_eq_sum_erase]
    _ = ∑ u : V, ∑ v ∈ univ.erase u,
          #(G.neighborFinset u ∩ G.neighborFinset v) *
            (#(G.neighborFinset u ∩ G.neighborFinset v) - 1) := by
          rw [mul_sum]; refine sum_congr rfl fun u _ ↦ ?_; rw [mul_sum]
          exact sum_congr rfl fun v hv ↦ by rw [hinner u v (mem_erase.mp hv).1.symm, h2c]

private lemma sq_sum_le_card_mul_sum_sq {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, f i) ^ 2 ≤ (#s : ℝ) * ∑ i ∈ s, f i ^ 2 := by
  have h : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 :=
    sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _
  have hexp : ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 =
      2 * ((#s : ℝ) * ∑ i ∈ s, f i ^ 2 - (∑ i ∈ s, f i) ^ 2) := by
    simp_rw [sub_sq, sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul,
      ← mul_sum, ← sum_mul, ← mul_sum]; ring
  linarith

/-- **Cauchy–Schwarz supersaturation for $4$-cycles**: every finite simple graph `G` on `n ≥ 1`
vertices with at least `4 * n ^ (3 / 2)` edges contains at least `e(G) ^ 4 / n ^ 4` copies of
$C_4$. -/
theorem card_edges_fourCycleHypergraph_ge [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hn : 1 ≤ Fintype.card V)
    (hm : 4 * (Fintype.card V : ℝ) ^ ((3 : ℝ) / 2) ≤ (#G.edgeFinset : ℝ)) :
    (#G.edgeFinset : ℝ) ^ 4 / (Fintype.card V : ℝ) ^ 4 ≤
      (#(fourCycleHypergraph G).edges : ℝ) := by
  set n : ℝ := (Fintype.card V : ℝ)
  set m : ℝ := (#G.edgeFinset : ℝ)
  have hn1 : (1 : ℝ) ≤ n := by dsimp only [n]; exact_mod_cast hn
  have hn_pos : 0 < n := by linarith
  have hdeg_sum : ∑ w : V, (G.degree w : ℝ) = 2 * m := by
    dsimp only [m]; exact_mod_cast G.sum_degrees_eq_twice_card_edges
  set S : ℝ := ∑ u : V, ∑ v ∈ univ.erase u, (#(G.neighborFinset u ∩ G.neighborFinset v) : ℝ)
  have hS_nat : ∑ u : V, ∑ v ∈ univ.erase u, #(G.neighborFinset u ∩ G.neighborFinset v) =
      ∑ w : V, G.degree w * (G.degree w - 1) := by
    calc ∑ u : V, ∑ v ∈ univ.erase u, #(G.neighborFinset u ∩ G.neighborFinset v)
        = ∑ u : V, ∑ v ∈ univ.erase u, ∑ w : V,
            if w ∈ G.neighborFinset u ∧ w ∈ G.neighborFinset v then 1 else 0 :=
          sum_congr rfl fun u _ ↦ sum_congr rfl fun v _ ↦ by
            rw [← sum_filter, sum_const, smul_eq_mul, mul_one]; congr 1; ext w; simp
      _ = ∑ w : V, ∑ u : V, ∑ v ∈ univ.erase u,
            if w ∈ G.neighborFinset u ∧ w ∈ G.neighborFinset v then 1 else 0 := by
          rw [sum_comm]; exact sum_congr rfl fun _ _ ↦ sum_comm
      _ = ∑ w : V, G.degree w * (G.degree w - 1) := sum_congr rfl fun w _ ↦ by
          have h1 : ∀ u : V, (∑ v ∈ univ.erase u,
              if w ∈ G.neighborFinset u ∧ w ∈ G.neighborFinset v then 1 else 0) =
              if u ∈ G.neighborFinset w then G.degree w - 1 else 0 := fun u ↦ by
            by_cases hu : u ∈ G.neighborFinset w
            · have hwu : w ∈ G.neighborFinset u := by simpa [mem_neighborFinset, adj_comm] using hu
              simp only [hwu, true_and, hu, ↓reduceIte, ← sum_filter, sum_const, smul_eq_mul,
                mul_one]
              rw [← card_neighborFinset_eq_degree, ← card_erase_of_mem hu]
              congr 1; ext v; simp [mem_neighborFinset, adj_comm, and_comm]
            · have hwu : w ∉ G.neighborFinset u := by simpa [mem_neighborFinset, adj_comm] using hu
              simp [hwu, hu]
          simp_rw [h1, ← sum_filter, filter_mem_eq_inter, univ_inter, sum_const,
            card_neighborFinset_eq_degree, smul_eq_mul]
  have hS_eq : S = (∑ w : V, (G.degree w : ℝ) ^ 2) - 2 * m := by
    rw [show S = ∑ w : V, ((G.degree w * (G.degree w - 1) : ℕ) : ℝ) by
      dsimp only [S]; exact_mod_cast hS_nat, ← hdeg_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun w _ ↦ ?_
    rcases Nat.eq_zero_or_pos (G.degree w) with h0 | hp
    · simp [h0]
    · rw [Nat.cast_mul, Nat.cast_sub hp, Nat.cast_one]; ring
  have hCS1 : 4 * (m ^ 2 / n) ≤ ∑ w : V, (G.degree w : ℝ) ^ 2 := by
    have hcs := sq_sum_le_card_mul_sum_sq (univ : Finset V) (fun w ↦ (G.degree w : ℝ))
    rw [hdeg_sum, card_univ] at hcs
    rw [show 4 * (m ^ 2 / n) = (4 * m ^ 2) / n by ring, div_le_iff₀ hn_pos]; linarith
  have hm_ge_4n : 4 * n ≤ m := by
    have : n ≤ n ^ ((3 : ℝ) / 2) := by
      simpa using Real.rpow_le_rpow_of_exponent_le hn1 (show (1 : ℝ) ≤ 3 / 2 by norm_num)
    linarith
  have hS_lb : (7 / 2 : ℝ) * (m ^ 2 / n) ≤ S := by
    have h2m : 2 * m ≤ (1 / 2 : ℝ) * (m ^ 2 / n) := by
      rw [show (1 / 2 : ℝ) * (m ^ 2 / n) = m ^ 2 / (2 * n) by ring, le_div_iff₀ (by positivity)]
      nlinarith
    linarith
  have hm2_ge : 16 * n ^ 3 ≤ m ^ 2 := by
    have hrpow : (n ^ ((3 : ℝ) / 2)) ^ 2 = n ^ 3 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le,
        show ((3 : ℝ) / 2) * (2 : ℕ) = (3 : ℕ) by norm_num, Real.rpow_natCast]
    have hsq := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ 4 * n ^ ((3 : ℝ) / 2)) hm 2
    rw [mul_pow, hrpow] at hsq; linarith
  have hS_ge_56 : 56 * n ^ 2 ≤ S := by
    have : 56 * n ^ 2 ≤ (7 / 2 : ℝ) * (m ^ 2 / n) := by
      rw [show (7 / 2 : ℝ) * (m ^ 2 / n) = (7 * m ^ 2) / (2 * n) by ring,
        le_div_iff₀ (by positivity)]; nlinarith
    linarith
  have h8eq : 8 * (#(fourCycleHypergraph G).edges : ℝ) =
      (∑ u : V, ∑ v ∈ univ.erase u, (#(G.neighborFinset u ∩ G.neighborFinset v) : ℝ) ^ 2) - S := by
    rw [show 8 * (#(fourCycleHypergraph G).edges : ℝ) =
      ∑ u : V, ∑ v ∈ univ.erase u, ((#(G.neighborFinset u ∩ G.neighborFinset v) *
        (#(G.neighborFinset u ∩ G.neighborFinset v) - 1) : ℕ) : ℝ) by
      exact_mod_cast eight_mul_card_edges_fourCycleHypergraph G,
      show S = ∑ u : V, ∑ v ∈ univ.erase u,
        (#(G.neighborFinset u ∩ G.neighborFinset v) : ℝ) from rfl, ← sum_sub_distrib]
    refine sum_congr rfl fun u _ ↦ ?_; rw [← sum_sub_distrib]
    refine sum_congr rfl fun v _ ↦ ?_
    rcases Nat.eq_zero_or_pos #(G.neighborFinset u ∩ G.neighborFinset v) with h0 | hp
    · simp [h0]
    · rw [Nat.cast_mul, Nat.cast_sub hp, Nat.cast_one]; ring
  have hCS2 : S ^ 2 / n ^ 2 ≤
      ∑ u : V, ∑ v ∈ univ.erase u, (#(G.neighborFinset u ∩ G.neighborFinset v) : ℝ) ^ 2 := by
    let f : V × V → ℝ := fun p ↦ (#(G.neighborFinset p.1 ∩ G.neighborFinset p.2) : ℝ)
    have hcs := sq_sum_le_card_mul_sum_sq (univ : Finset V).offDiag f
    rw [sum_offDiag_eq_sum_erase f, sum_offDiag_eq_sum_erase (fun p ↦ f p ^ 2)] at hcs
    have hcard_off : (#(univ : Finset V).offDiag : ℝ) ≤ n ^ 2 := by
      dsimp only [n]
      exact_mod_cast (by rw [Finset.offDiag_card, card_univ, sq]; exact Nat.sub_le _ _ :
        #(univ : Finset V).offDiag ≤ Fintype.card V ^ 2)
    rw [div_le_iff₀ (pow_pos hn_pos 2), mul_comm]
    exact hcs.trans (mul_le_mul_of_nonneg_right hcard_off
      (sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _))
  have hS_le : S ≤ (1 / 56 : ℝ) * (S ^ 2 / n ^ 2) := by
    rw [show (1 / 56 : ℝ) * (S ^ 2 / n ^ 2) = S ^ 2 / (56 * n ^ 2) by ring,
      le_div_iff₀ (by positivity)]; nlinarith
  have hS_sq_lb : (49 / 4 : ℝ) * (m ^ 4 / n ^ 4) ≤ S ^ 2 / n ^ 2 := by
    have hsq := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ (7 / 2) * (m ^ 2 / n)) hS_lb 2
    exact le_trans (le_of_eq (by ring)) (div_le_div_of_nonneg_right hsq (sq_nonneg n))
  linarith [show (0 : ℝ) ≤ m ^ 4 / n ^ 4 by positivity]

end FourCycleHypergraph

/-! ### 2. Small Vertex-Cover $C_4$-Free Subgraph Bound -/

section SmallVertexCover

private lemma logb_card_c4FreeSubgraphs_top_le {V : Type*} [Fintype V] [DecidableEq V] {c₀ : ℝ}
    (hkw : ∀ n : ℕ, 1 ≤ n →
      Real.logb 2 ((c4FreeSubgraphs (⊤ : SimpleGraph (Fin n))).card : ℝ) ≤
        c₀ * (n : ℝ) ^ ((3 : ℝ) / 2))
    (hV : 1 ≤ Fintype.card V) :
    Real.logb 2 (#(c4FreeSubgraphs (⊤ : SimpleGraph V)) : ℝ) ≤
      c₀ * (Fintype.card V : ℝ) ^ ((3 : ℝ) / 2) := by
  let e : (⊤ : SimpleGraph V) ≃g (⊤ : SimpleGraph (Fin (Fintype.card V))) :=
    { toEquiv := Fintype.equivFin V, map_rel_iff' := by simp }
  rw [e.card_c4FreeSubgraphs_eq]; exact hkw (Fintype.card V) hV

/-- **Vertex-cover $C_4$-free subgraph counting bound**: there exists an absolute constant
`c₁ > 0` such that if every edge of a finite simple graph `G` has an endpoint in `S`, then
$$\log_2 |\mathcal{I}_{C_4}(G)| \le c_1 |V(G)| \sqrt{|S|}.$$ -/
theorem exists_logb_card_c4FreeSubgraphs_le_of_vertexCover :
    ∃ c₁ : ℝ, 0 < c₁ ∧
      ∀ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (S : Finset V),
        (∀ u v : V, G.Adj u v → u ∈ S ∨ v ∈ S) →
        Real.logb 2 (#(c4FreeSubgraphs G) : ℝ) ≤
          c₁ * (Fintype.card V : ℝ) * Real.sqrt (#S : ℝ) := by
  obtain ⟨c₀, hc₀, hkw⟩ := exists_logb_card_c4FreeSubgraphs_top_le
  refine ⟨3 * c₀, by positivity, fun {V} _ _ G S hcov ↦ ?_⟩
  classical
  set n : ℕ := Fintype.card V; set s : ℕ := #S
  rcases Nat.eq_zero_or_pos s with hs0 | hs_pos
  · have hGbot : G = ⊥ := by
      ext u v; simp only [bot_adj, iff_false]
      intro h; rcases hcov u v h with hu | hu <;> simp [card_eq_zero.mp hs0] at hu
    have heq : c4FreeSubgraphs G = {⊥} := by
      ext I; simp only [mem_c4FreeSubgraphs_iff, mem_singleton, hGbot, le_bot_iff]
      exact ⟨fun h ↦ h.1, fun h ↦ by
        subst h; exact ⟨rfl, (mem_c4FreeSubgraphs_iff.mp (bot_mem_c4FreeSubgraphs ⊥)).2⟩⟩
    simp [heq, hs0]
  · set R : Finset V := univ \ S; set m : ℕ := #R
    have hms : m + s = n := by
      have := card_sdiff_add_card_eq_card (subset_univ S); rwa [card_univ] at this
    rcases Nat.eq_zero_or_pos m with hm0 | hm_pos
    · have hns : n = s := by omega
      have hmono := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
        (Nat.cast_pos.mpr (card_c4FreeSubgraphs_pos G))
        (Nat.cast_le.mpr (card_c4FreeSubgraphs_mono (le_top : G ≤ ⊤)))
      have hrpow : (n : ℝ) ^ ((3 : ℝ) / 2) = (n : ℝ) * Real.sqrt (s : ℝ) := by
        rw [← hns, Real.sqrt_eq_rpow, show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num,
          Real.rpow_add (Nat.cast_pos.mpr (by omega)), Real.rpow_one]
      exact (hmono.trans (logb_card_c4FreeSubgraphs_top_le hkw (by omega))).trans (by
        rw [hrpow]; nlinarith [show (0 : ℝ) ≤ (n : ℝ) * Real.sqrt (s : ℝ) by positivity])
    · set t : ℕ := (m - 1) / s + 1
      let eR : ↥R ≃ Fin m := Fintype.equivFinOfCardEq (by simp [m])
      let B : Fin t → Finset V := fun i ↦
        (R.attach.filter fun v ↦ (eR v).val / s = i.val).image Subtype.val
      have hB_card : ∀ i : Fin t, #(B i) ≤ s := fun i ↦ card_image_le.trans <|
        (card_le_card_of_injOn (fun v : ↥R ↦ (⟨(eR v).val % s, Nat.mod_lt _ hs_pos⟩ : Fin s))
          (fun _ _ ↦ mem_univ _) fun v₁ hv₁ v₂ hv₂ heq ↦ eR.injective (Fin.ext (by
            have hmod : (eR v₁).val % s = (eR v₂).val % s := congrArg Fin.val heq
            rw [← Nat.div_add_mod (eR v₁).val s, ← Nat.div_add_mod (eR v₂).val s,
              (mem_filter.mp (mem_coe.mp hv₁)).2, (mem_filter.mp (mem_coe.mp hv₂)).2,
              hmod]))).trans_eq (by simp)
      have hB_cover : ∀ v ∈ R, ∃ i : Fin t, v ∈ B i := fun v hv ↦
        ⟨⟨(eR ⟨v, hv⟩).val / s, Nat.lt_succ_of_le (Nat.div_le_div_right
          (Nat.le_sub_one_of_lt (eR ⟨v, hv⟩).isLt))⟩,
          mem_image.mpr ⟨⟨v, hv⟩, mem_filter.mpr ⟨mem_attach _ _, rfl⟩, rfl⟩⟩
      let U : Fin t → Finset V := fun i ↦ S ∪ B i
      let φ : SimpleGraph V → ∀ i : Fin t, SimpleGraph ↥(U i) := fun I i ↦ I.induce (U i : Set V)
      have hφ_mem : ∀ I ∈ c4FreeSubgraphs G,
          φ I ∈ Fintype.piFinset (fun i : Fin t ↦ c4FreeSubgraphs (⊤ : SimpleGraph ↥(U i))) := by
        intro I hI; rw [Fintype.mem_piFinset]; intro i
        rw [mem_c4FreeSubgraphs_iff] at hI ⊢
        exact ⟨le_top, fun ⟨c⟩ ↦ hI.2 ⟨{
          toHom := { toFun := fun k ↦ (c k).1, map_rel' := fun ha ↦ c.toHom.map_rel ha }
          injective' := Subtype.val_injective.comp c.injective }⟩⟩
      have hφ_inj : Set.InjOn φ (c4FreeSubgraphs G : Set (SimpleGraph V)) := by
        intro I₁ hI₁ I₂ hI₂ heq
        have h1 : I₁ ≤ G := (mem_c4FreeSubgraphs_iff.mp (mem_coe.mp hI₁)).1
        have h2 : I₂ ≤ G := (mem_c4FreeSubgraphs_iff.mp (mem_coe.mp hI₂)).1
        ext u v
        by_cases hadj : G.Adj u v
        · have hex : ∃ i : Fin t, u ∈ U i ∧ v ∈ U i := by
            rcases hcov u v hadj with huS | hvS
            · by_cases hvS : v ∈ S
              · exact ⟨⟨0, Nat.succ_pos _⟩, mem_union_left _ huS, mem_union_left _ hvS⟩
              · obtain ⟨i, hi⟩ := hB_cover v (mem_sdiff.mpr ⟨mem_univ v, hvS⟩)
                exact ⟨i, mem_union_left _ huS, mem_union_right _ hi⟩
            · by_cases huS : u ∈ S
              · exact ⟨⟨0, Nat.succ_pos _⟩, mem_union_left _ huS, mem_union_left _ hvS⟩
              · obtain ⟨i, hi⟩ := hB_cover u (mem_sdiff.mpr ⟨mem_univ u, huS⟩)
                exact ⟨i, mem_union_right _ hi, mem_union_left _ hvS⟩
          obtain ⟨i, huU, hvU⟩ := hex
          simpa [φ] using congrArg (fun H : SimpleGraph ↥(U i) ↦ H.Adj ⟨u, huU⟩ ⟨v, hvU⟩)
            (congrFun heq i)
        · exact ⟨fun h ↦ absurd (h1 h) hadj, fun h ↦ absurd (h2 h) hadj⟩
      have hcard_prod : (#(c4FreeSubgraphs G) : ℝ) ≤
          ∏ i : Fin t, (#(c4FreeSubgraphs (⊤ : SimpleGraph ↥(U i))) : ℝ) := by
        exact_mod_cast (card_le_card_of_injOn φ (fun I hI ↦ hφ_mem I (mem_coe.mp hI))
          hφ_inj).trans_eq (Fintype.card_piFinset _)
      have hlog_le : Real.logb 2 (#(c4FreeSubgraphs G) : ℝ) ≤
          ∑ i : Fin t, Real.logb 2 (#(c4FreeSubgraphs (⊤ : SimpleGraph ↥(U i))) : ℝ) := by
        refine (Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
          (Nat.cast_pos.mpr (card_c4FreeSubgraphs_pos G)) hcard_prod).trans_eq ?_
        simp only [Real.logb, Real.log_prod fun i _ ↦
          (Nat.cast_pos.mpr (card_c4FreeSubgraphs_pos _)).ne', sum_div]
      have hfactor : ∀ i : Fin t,
          Real.logb 2 (#(c4FreeSubgraphs (⊤ : SimpleGraph ↥(U i))) : ℝ) ≤
            3 * c₀ * (s : ℝ) ^ ((3 : ℝ) / 2) := fun i ↦ by
        have hU_le : (Fintype.card ↥(U i) : ℝ) ≤ 2 * (s : ℝ) := by
          rw [Fintype.card_coe]; have := card_union_le S (B i); have := hB_card i
          exact_mod_cast (by omega : #(S ∪ B i) ≤ 2 * s)
        have h2rpow : (2 : ℝ) ^ ((3 : ℝ) / 2) ≤ 3 := by
          have hsq : ((2 : ℝ) ^ ((3 : ℝ) / 2)) ^ 2 ≤ (3 : ℝ) ^ 2 := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
              show ((3 : ℝ) / 2) * (2 : ℕ) = (3 : ℕ) by norm_num, Real.rpow_natCast]; norm_num
          nlinarith [Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) ((3 : ℝ) / 2)]
        have hpow_le : (Fintype.card ↥(U i) : ℝ) ^ ((3 : ℝ) / 2) ≤
            3 * (s : ℝ) ^ ((3 : ℝ) / 2) :=
          (Real.rpow_le_rpow (Nat.cast_nonneg _) hU_le (by norm_num)).trans <|
            (Real.mul_rpow (by norm_num) (Nat.cast_nonneg _)).trans_le (by gcongr)
        exact (logb_card_c4FreeSubgraphs_top_le hkw (by
          rw [Fintype.card_coe]; exact hs_pos.trans_le (card_le_card subset_union_left))).trans
            ((mul_le_mul_of_nonneg_left hpow_le hc₀.le).trans_eq (by ring))
      have ht_le : (t : ℝ) * (s : ℝ) ≤ (n : ℝ) := by
        have := Nat.div_mul_le_self (m - 1) s
        exact_mod_cast (by dsimp only [t]; rw [add_mul, one_mul]; omega : t * s ≤ n)
      have hs_rpow : (s : ℝ) ^ ((3 : ℝ) / 2) = (s : ℝ) * Real.sqrt (s : ℝ) := by
        rw [Real.sqrt_eq_rpow, show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num,
          Real.rpow_add (Nat.cast_pos.mpr hs_pos), Real.rpow_one]
      calc Real.logb 2 (#(c4FreeSubgraphs G) : ℝ)
          ≤ ∑ _i : Fin t, (3 * c₀ * (s : ℝ) ^ ((3 : ℝ) / 2)) :=
            hlog_le.trans (sum_le_sum fun i _ ↦ hfactor i)
        _ = 3 * c₀ * ((t : ℝ) * (s : ℝ)) * Real.sqrt (s : ℝ) := by
            rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, hs_rpow]; ring
        _ ≤ 3 * c₀ * (n : ℝ) * Real.sqrt (s : ℝ) := by gcongr

end SmallVertexCover

/-! ### 3. Morris–Saxton $C_4$ Sparse Container Cover Theorem -/

section SparseC4Cover

private lemma free_of_le {V W : Type*} {H : SimpleGraph W} {G₁ G₂ : SimpleGraph V}
    (hle : G₁ ≤ G₂) (h : H.Free G₂) : H.Free G₁ :=
  fun ⟨c⟩ ↦ h ⟨{ toHom := (Hom.ofLE hle).comp c.toHom, injective' := c.injective }⟩

private lemma one_add_div_le_one_sub_rpow_neg {x k : ℝ} (hx0 : 0 < x) (hx1 : x < 1) (hk : 0 < k) :
    1 + x / k ≤ (1 - x) ^ (-1 / k) := by
  have h1mx : 0 < 1 - x := by linarith
  have hbase : 0 ≤ 1 + x / k := by positivity
  have h1 : 1 + x / k ≤ Real.exp (x / k) := by linarith [Real.add_one_le_exp (x / k)]
  have h2 : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
  have hexp1 : (1 + x / k) ^ k ≤ Real.exp x :=
    (Real.rpow_le_rpow hbase h1 hk.le).trans_eq (by rw [← Real.exp_mul, div_mul_cancel₀ _ hk.ne'])
  have hprod : (1 + x / k) ^ k * (1 - x) ≤ 1 :=
    (mul_le_mul hexp1 h2 h1mx.le (Real.exp_pos _).le).trans_eq
      (by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero])
  have hrpow := Real.rpow_le_rpow (by positivity) ((le_div_iff₀ h1mx).mpr hprod)
    (by positivity : (0 : ℝ) ≤ 1 / k)
  rw [← Real.rpow_mul hbase, mul_one_div_cancel hk.ne', Real.rpow_one] at hrpow
  refine hrpow.trans_eq ?_
  rw [one_div, ← Real.rpow_neg_one (1 - x), ← Real.rpow_mul h1mx.le]; congr 1; ring

private lemma rpow_potential_step {a x k R R' : ℝ} (ha : 0 ≤ a) (hx0 : 0 < x) (hx1 : x < 1)
    (hk : 0 < k) (hR'0 : 0 < R') (hR0 : 0 < R) (hR' : R' ≤ (1 - x) * R) :
    (a * (x / k)) * R ^ (-1 / k) ≤ a * (R' ^ (-1 / k) - R ^ (-1 / k)) := by
  have hpow : (1 - x) ^ (-1 / k) * R ^ (-1 / k) ≤ R' ^ (-1 / k) := by
    rw [← Real.mul_rpow (by linarith) hR0.le]
    exact Real.rpow_le_rpow_of_nonpos hR'0 hR' (div_nonpos_of_nonpos_of_nonneg (by norm_num) hk.le)
  have hgap : (x / k) * R ^ (-1 / k) ≤ R' ^ (-1 / k) - R ^ (-1 / k) := by
    have := mul_le_mul_of_nonneg_right (one_add_div_le_one_sub_rpow_neg hx0 hx1 hk)
      (by positivity : (0 : ℝ) ≤ R ^ (-1 / k))
    linarith
  exact (mul_le_mul_of_nonneg_left hgap ha).trans_eq' (by ring)

private lemma log_le_mul_rpow_inv {x k : ℝ} (hx : 1 ≤ x) (hk : 0 < k) :
    Real.log x ≤ k * x ^ (1 / k) := by
  have h1 : Real.log (x ^ (1 / k)) ≤ x ^ (1 / k) - 1 :=
    Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos (by linarith) _)
  rw [Real.log_rpow (by linarith)] at h1
  have h2 := mul_le_mul_of_nonneg_left (by linarith : (1 / k) * Real.log x ≤ x ^ (1 / k)) hk.le
  rwa [← mul_assoc, mul_one_div_cancel hk.ne', one_mul] at h2

private lemma mul_rpow_neg_inv_le_of_pow_le {a b x : ℝ} {k : ℕ} (ha : 0 ≤ a) (hb : 0 < b)
    (hk : 0 < k) (h : (a / b) ^ k ≤ x) : a * x ^ (-(1 : ℝ) / (k : ℝ)) ≤ b := by
  by_cases ha0 : a = 0
  · rw [ha0, zero_mul]; exact hb.le
  · have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    have hx_pos : 0 < x :=
      lt_of_lt_of_le (pow_pos (div_pos (lt_of_le_of_ne ha (Ne.symm ha0)) hb) k) h
    have h2 : a / b ≤ x ^ ((1 : ℝ) / (k : ℝ)) := by
      have hr := Real.rpow_le_rpow (by positivity) h (by positivity : (0 : ℝ) ≤ 1 / (k : ℝ))
      rwa [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
        mul_one_div_cancel hk_pos.ne', Real.rpow_one] at hr
    have hmul := mul_le_mul_of_nonneg_right ((div_le_iff₀ hb).mp h2)
      (by positivity : (0 : ℝ) ≤ x ^ (-(1 : ℝ) / (k : ℝ)))
    rw [mul_comm (x ^ ((1 : ℝ) / (k : ℝ))) b, mul_assoc, ← Real.rpow_add hx_pos,
      show (1 : ℝ) / (k : ℝ) + -(1 : ℝ) / (k : ℝ) = 0 by ring, Real.rpow_zero, mul_one] at hmul
    exact hmul

private lemma card_edgeFinset_congr_fintype {V : Type*} (G : SimpleGraph V)
    (h1 h2 : Fintype G.edgeSet) : (@edgeFinset V G h1).card = (@edgeFinset V G h2).card := by
  congr 1; ext e; simp

private def edgeSubgraph {V : Type*} [Fintype V] [DecidableEq V]
    (C : SimpleGraph V) [DecidableRel C.Adj] (A : Finset ↥C.edgeFinset) : SimpleGraph V where
  Adj u v := s(u, v) ∈ A.image Subtype.val
  symm := ⟨fun _ _ h ↦ by rwa [Sym2.eq_swap]⟩
  loopless := ⟨fun u h ↦ C.loopless.irrefl u (adj_of_mem_image_edgeFinset h)⟩

private lemma edgeSubgraph_eq_fromEdgeSet {V : Type*} [Fintype V] [DecidableEq V]
    (C : SimpleGraph V) [DecidableRel C.Adj] (A : Finset ↥C.edgeFinset) :
    edgeSubgraph C A =
      SimpleGraph.fromEdgeSet ((A.image Subtype.val : Finset (Sym2 V)) : Set (Sym2 V)) := by
  ext u v; simp only [edgeSubgraph, fromEdgeSet_adj, mem_coe]
  exact ⟨fun h ↦ ⟨h, (adj_of_mem_image_edgeFinset h).ne⟩, fun h ↦ h.1⟩

private lemma card_edges_fourCycleHypergraph_edgeSubgraph_le {V : Type*} [Fintype V] [DecidableEq V]
    (C : SimpleGraph V) [DecidableRel C.Adj] (A : Finset ↥C.edgeFinset)
    [DecidableRel (edgeSubgraph C A).Adj] :
    #(fourCycleHypergraph (edgeSubgraph C A)).edges ≤
      #((fourCycleHypergraph C).induce A).edges := by
  have hle : edgeSubgraph C A ≤ C := fun _ _ h ↦ adj_of_mem_image_edgeFinset h
  let ψ : Finset ↥(edgeSubgraph C A).edgeFinset → Finset ↥C.edgeFinset :=
    fun E' ↦ C.edgeFinset.attach.filter fun e ↦ e.1 ∈ E'.image Subtype.val
  refine card_le_card_of_injOn ψ ?_ ?_
  · intro E' hE'
    rw [mem_coe, TauCeti.UniformHypergraph.mem_induce_edges_iff]
    obtain ⟨X, Y, hX, hY, hdisj, hadj', hE'iff⟩ :=
      (mem_edges_fourCycleHypergraph_iff (edgeSubgraph C A)).mp (mem_coe.mp hE')
    have hψeq : ψ E' = liftCrossEdges C X Y := by
      ext e
      simp only [ψ, liftCrossEdges, mem_filter, mem_attach, true_and, mem_image,
        mem_crossEdges_iff, Subtype.exists]
      refine ⟨fun ⟨s, hs, hsE', hse⟩ ↦ ?_, fun ⟨x, hx, y, hy, hxy⟩ ↦ ?_⟩
      · obtain ⟨x, hx, y, hy, hxy⟩ := (hE'iff ⟨s, hs⟩).mp hsE'
        exact ⟨x, hx, y, hy, hxy.symm.trans hse⟩
      · have hs' : s(x, y) ∈ (edgeSubgraph C A).edgeFinset :=
          (edgeSubgraph C A).mem_edgeFinset.mpr (hadj' x hx y hy)
        exact ⟨s(x, y), hs', (hE'iff ⟨s(x, y), hs'⟩).mpr ⟨x, hx, y, hy, rfl⟩, hxy⟩
    rw [hψeq]
    refine ⟨(mem_edges_fourCycleHypergraph_iff C).mpr ⟨X, Y, hX, hY, hdisj,
      fun x hx y hy ↦ hle (hadj' x hx y hy),
      fun e ↦ by simp [liftCrossEdges, mem_crossEdges_iff, eq_comm]⟩, fun e he ↦ ?_⟩
    obtain ⟨x, hx, y, hy, hxy⟩ := mem_crossEdges_iff.mp (mem_filter.mp he).2
    obtain ⟨a, haA, haeq⟩ := mem_image.mp (hadj' x hx y hy)
    exact Subtype.ext (haeq.trans hxy) ▸ haA
  · intro E₁ _ E₂ _ hψeq
    have himg : ∀ E' : Finset ↥(edgeSubgraph C A).edgeFinset,
        (ψ E').image Subtype.val = E'.image Subtype.val := fun E' ↦ by
      ext s; simp only [ψ, mem_image, mem_filter, mem_attach, true_and, Subtype.exists]
      exact ⟨fun ⟨_, _, ⟨s', hs', hs'E', hss'⟩, h⟩ ↦ ⟨s', hs', hs'E', hss'.trans h⟩,
        fun ⟨s', hs', hs'E', h⟩ ↦ ⟨s', edgeFinset_mono hle hs', ⟨s', hs', hs'E', rfl⟩, h⟩⟩
    have hval := congrArg (Finset.image Subtype.val) hψeq
    rw [himg E₁, himg E₂] at hval
    ext ⟨s, hs⟩
    have hiff := Finset.ext_iff.mp hval s
    simp only [mem_image, Subtype.exists] at hiff
    exact ⟨fun h ↦ by obtain ⟨_, _, h', heq⟩ := hiff.mp ⟨s, hs, h, rfl⟩; subst heq; exact h',
      fun h ↦ by obtain ⟨_, _, h', heq⟩ := hiff.mpr ⟨s, hs, h, rfl⟩; subst heq; exact h'⟩

private lemma unscaledCodegreeFunctional_fourCycleHypergraph_le {n : ℕ} (hn : 1 ≤ n)
    {θ : ℝ} (hθ16 : 16 ≤ θ) (hθn : θ ≤ Real.sqrt (n : ℝ))
    (C : SimpleGraph (Fin n)) [DecidableRel C.Adj]
    (hCe : (#C.edgeFinset : ℝ) ≤ θ * (n : ℝ) ^ ((3 : ℝ) / 2))
    (hCdeg : (C.maxDegree : ℝ) ≤ θ ^ ((5 : ℝ) / 4) * Real.sqrt (n : ℝ))
    (hHlb : θ ^ 4 * (n : ℝ) ^ 2 / 4 ≤ (#(fourCycleHypergraph C).edges : ℝ)) :
    let R := (#(fourCycleHypergraph C).edges : ℝ) / (θ ^ 4 * (n : ℝ) ^ 2 / 4)
    let τ := R ^ (-(1 : ℝ) / 3) * θ ^ (-(5 : ℝ) / 4)
    (fourCycleHypergraph C).unscaledCodegreeFunctional τ ≤ 16 * θ ^ (-(1 : ℝ) / 4) := by
  intro R τ
  set H := fourCycleHypergraph C; set B : ℝ := θ ^ 4 * (n : ℝ) ^ 2 / 4
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hsqrt_ge1 : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := by
    rw [Real.le_sqrt (by norm_num) hn_pos.le]; exact_mod_cast hn
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := by linarith
  have hθ_pos : 0 < θ := by linarith
  have hB_pos : 0 < B := by positivity
  have hR1 : 1 ≤ R := (one_le_div hB_pos).mpr hHlb
  have hR_pos : 0 < R := by linarith
  have huf := H.unscaledCodegreeFunctional_four_le (by positivity : 0 ≤ τ)
  rw [Fintype.card_coe] at huf
  have hpref : (#C.edgeFinset : ℝ) / (#H.edges : ℝ) ≤ 4 / (R * θ ^ 3 * Real.sqrt (n : ℝ)) := by
    rw [show (#H.edges : ℝ) = R * B from (div_mul_cancel₀ _ hB_pos.ne').symm]
    refine (div_le_div_of_nonneg_right hCe (by positivity)).trans_eq ?_
    have hn32 : (n : ℝ) ^ ((3 : ℝ) / 2) = (n : ℝ) * Real.sqrt (n : ℝ) := by
      rw [Real.sqrt_eq_rpow, show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num,
        Real.rpow_add hn_pos, Real.rpow_one]
    have hsq2 : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
    dsimp only [B]; rw [hn32]
    field_simp [hR_pos.ne', hθ_pos.ne', hsqrt_pos.ne', hn_pos.ne']; nlinarith
  have hΔ2 : (H.maxCodegree 2 : ℝ) ≤ 2 * θ ^ ((5 : ℝ) / 4) * Real.sqrt (n : ℝ) := by
    have hnat : (H.maxCodegree 2 : ℝ) ≤ (C.maxDegree : ℝ) + 2 := by
      exact_mod_cast maxCodegree_fourCycleHypergraph_two_le C
    have hθ54 : (2 : ℝ) ≤ θ ^ ((5 : ℝ) / 4) :=
      (by rw [Real.rpow_one]; linarith : (2 : ℝ) ≤ θ ^ (1 : ℝ)).trans
        (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num))
    nlinarith
  have hΔ3 : (H.maxCodegree 3 : ℝ) ≤ 1 := by
    exact_mod_cast maxCodegree_fourCycleHypergraph_three_le C
  have hΔ4 : (H.maxCodegree 4 : ℝ) ≤ 1 := by
    exact_mod_cast maxCodegree_fourCycleHypergraph_four_le C
  have hθ_mono : θ ^ (-(1 : ℝ) / 2) ≤ θ ^ (-(1 : ℝ) / 4) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have hR_le1 : ∀ {e : ℝ}, e ≤ 0 → R ^ e ≤ 1 := fun he ↦
    (Real.rpow_le_rpow_of_exponent_le hR1 he).trans_eq (Real.rpow_zero _)
  have hinvτ : ∀ k : ℕ, 1 / τ ^ k = R ^ ((k : ℝ) / 3) * θ ^ (5 * (k : ℝ) / 4) := fun k ↦ by
    dsimp only [τ]
    rw [one_div, mul_pow, mul_inv, ← Real.rpow_natCast _ k, ← Real.rpow_mul hR_pos.le,
      ← Real.rpow_natCast _ k, ← Real.rpow_mul hθ_pos.le, ← Real.rpow_neg hR_pos.le,
      ← Real.rpow_neg hθ_pos.le]
    congr 1 <;> congr 1 <;> ring
  have hRpow : ∀ e : ℝ, R ^ e / R = R ^ (e - 1) := fun e ↦ by
    conv_lhs => arg 2; rw [← Real.rpow_one R]
    rw [← Real.rpow_sub hR_pos]
  have hθpow : ∀ e : ℝ, θ ^ e / θ ^ 3 = θ ^ (e - 3) := fun e ↦ by
    rw [← Real.rpow_natCast θ 3, ← Real.rpow_sub hθ_pos]; norm_num
  have hterm2 : 4 / (R * θ ^ 3 * Real.sqrt (n : ℝ)) *
      ((2 * θ ^ ((5 : ℝ) / 4) * Real.sqrt (n : ℝ)) / τ) ≤ 8 * θ ^ (-(1 : ℝ) / 4) := by
    have heq : 4 / (R * θ ^ 3 * Real.sqrt (n : ℝ)) *
        ((2 * θ ^ ((5 : ℝ) / 4) * Real.sqrt (n : ℝ)) / τ) =
        8 * R ^ (-(2 : ℝ) / 3) * θ ^ (-(1 : ℝ) / 2) := by
      have hτ1 : 1 / τ = R ^ ((1 : ℝ) / 3) * θ ^ ((5 : ℝ) / 4) := by simpa using hinvτ 1
      have hθadd : θ ^ ((5 : ℝ) / 4) * θ ^ ((5 : ℝ) / 4) = θ ^ ((5 : ℝ) / 2) := by
        rw [← Real.rpow_add hθ_pos]; norm_num
      rw [div_eq_mul_inv (2 * θ ^ ((5 : ℝ) / 4) * Real.sqrt (n : ℝ)) τ, ← one_div, hτ1]
      calc 4 / (R * θ ^ 3 * Real.sqrt (n : ℝ)) * (2 * θ ^ ((5 : ℝ) / 4) * Real.sqrt (n : ℝ) *
            (R ^ ((1 : ℝ) / 3) * θ ^ ((5 : ℝ) / 4)))
          = 8 * (R ^ ((1 : ℝ) / 3) / R) *
            ((θ ^ ((5 : ℝ) / 4) * θ ^ ((5 : ℝ) / 4)) / θ ^ 3) := by
            field_simp [hR_pos.ne', hθ_pos.ne', hsqrt_pos.ne']; ring
        _ = 8 * R ^ (-(2 : ℝ) / 3) * θ ^ (-(1 : ℝ) / 2) := by rw [hRpow, hθadd, hθpow]; norm_num
    rw [heq]
    nlinarith [mul_le_mul (hR_le1 (by norm_num : (-(2 : ℝ) / 3) ≤ 0)) hθ_mono
      (by positivity) zero_le_one]
  have hterm3 : 4 / (R * θ ^ 3 * Real.sqrt (n : ℝ)) * (1 / τ ^ 2) ≤ 4 * θ ^ (-(1 : ℝ) / 4) := by
    rw [hinvτ 2, show 4 / (R * θ ^ 3 * Real.sqrt (n : ℝ)) *
      (R ^ ((2 : ℕ) / 3 : ℝ) * θ ^ (5 * (2 : ℕ) / 4 : ℝ)) =
      4 * (R ^ ((2 : ℕ) / 3 : ℝ) / R) * (θ ^ (5 * (2 : ℕ) / 4 : ℝ) / θ ^ 3) /
        Real.sqrt (n : ℝ) by ring, hRpow, hθpow,
      show ((2 : ℕ) : ℝ) / 3 - 1 = -(1 : ℝ) / 3 by norm_num,
      show 5 * ((2 : ℕ) : ℝ) / 4 - 3 = -(1 : ℝ) / 2 by norm_num]
    calc 4 * R ^ (-(1 : ℝ) / 3) * θ ^ (-(1 : ℝ) / 2) / Real.sqrt (n : ℝ)
        ≤ 4 * R ^ (-(1 : ℝ) / 3) * θ ^ (-(1 : ℝ) / 2) / 1 :=
          div_le_div_of_nonneg_left (by positivity) zero_lt_one hsqrt_ge1
      _ ≤ 4 * 1 * θ ^ (-(1 : ℝ) / 4) := by
          rw [div_one]; gcongr; exact hR_le1 (by norm_num : (-(1 : ℝ) / 3) ≤ 0)
      _ = 4 * θ ^ (-(1 : ℝ) / 4) := by ring
  have hterm4 : 4 / (R * θ ^ 3 * Real.sqrt (n : ℝ)) * (1 / τ ^ 3) ≤ 4 * θ ^ (-(1 : ℝ) / 4) := by
    have hθs : θ ^ ((3 : ℝ) / 4) = θ ^ (-(1 : ℝ) / 4) * θ := by
      conv_rhs => arg 2; rw [← Real.rpow_one θ]
      rw [← Real.rpow_add hθ_pos]; norm_num
    rw [hinvτ 3, show 4 / (R * θ ^ 3 * Real.sqrt (n : ℝ)) *
      (R ^ ((3 : ℕ) / 3 : ℝ) * θ ^ (5 * (3 : ℕ) / 4 : ℝ)) =
      4 * (R ^ ((3 : ℕ) / 3 : ℝ) / R) * (θ ^ (5 * (3 : ℕ) / 4 : ℝ) / θ ^ 3) /
        Real.sqrt (n : ℝ) by ring, hRpow, hθpow,
      show ((3 : ℕ) : ℝ) / 3 - 1 = 0 by norm_num, Real.rpow_zero,
      show 5 * ((3 : ℕ) : ℝ) / 4 - 3 = (3 : ℝ) / 4 by norm_num, hθs,
      show 4 * 1 * (θ ^ (-(1 : ℝ) / 4) * θ) / Real.sqrt (n : ℝ) =
        4 * θ ^ (-(1 : ℝ) / 4) * (θ / Real.sqrt (n : ℝ)) by ring]
    nlinarith [(div_le_one hsqrt_pos).mpr hθn, show (0 : ℝ) ≤ 4 * θ ^ (-(1 : ℝ) / 4) by positivity]
  have hinner : (H.maxCodegree 2 : ℝ) / τ + (H.maxCodegree 3 : ℝ) / τ ^ 2 +
      (H.maxCodegree 4 : ℝ) / τ ^ 3 ≤
      (2 * θ ^ ((5 : ℝ) / 4) * Real.sqrt (n : ℝ)) / τ + 1 / τ ^ 2 + 1 / τ ^ 3 := by gcongr
  refine huf.trans <| (mul_le_mul hpref hinner (by positivity) (by positivity)).trans ?_
  rw [mul_add, mul_add]; linarith

private lemma stepExp_le_of_rpow {R θ δ₁ e N32 : ℝ} (hR1 : 1 ≤ R) (hθ1 : 1 ≤ θ)
    (hδ₁ : 0 < δ₁) (he0 : 0 ≤ e) (he : e ≤ θ * N32) :
    let τ := R ^ (-(1 : ℝ) / 3) * θ ^ (-(5 : ℝ) / 4)
    τ * Real.log (1 / τ) * e / δ₁ ≤
      (12 / δ₁) * R ^ (-(1 : ℝ) / 6) * θ ^ (-(1 : ℝ) / 8) * N32 := by
  intro τ
  have hR_pos : 0 < R := by linarith
  have hθ_pos : 0 < θ := by linarith
  have hlog : Real.log (1 / τ) ≤ 12 * θ ^ ((1 : ℝ) / 8) * R ^ ((1 : ℝ) / 6) := by
    have h1τ : 1 / τ = R ^ ((1 : ℝ) / 3) * θ ^ ((5 : ℝ) / 4) := by
      dsimp only [τ]
      rw [one_div, mul_inv, ← Real.rpow_neg hR_pos.le, ← Real.rpow_neg hθ_pos.le]
      congr 1 <;> congr 1 <;> ring
    rw [h1τ, Real.log_mul (Real.rpow_pos_of_pos hR_pos _).ne'
      (Real.rpow_pos_of_pos hθ_pos _).ne', Real.log_rpow hR_pos, Real.log_rpow hθ_pos]
    have hlogR := log_le_mul_rpow_inv hR1 (by norm_num : (0 : ℝ) < 6)
    have hlogθ := log_le_mul_rpow_inv hθ1 (by norm_num : (0 : ℝ) < 8)
    have hθ18 : (1 : ℝ) ≤ θ ^ ((1 : ℝ) / 8) := Real.one_le_rpow hθ1 (by norm_num)
    have hR16 : (1 : ℝ) ≤ R ^ ((1 : ℝ) / 6) := Real.one_le_rpow hR1 (by norm_num)
    nlinarith [mul_le_mul_of_nonneg_right hθ18 (by positivity : (0 : ℝ) ≤ 2 * R ^ ((1 : ℝ) / 6)),
      mul_le_mul_of_nonneg_left hR16 (by positivity : (0 : ℝ) ≤ 10 * θ ^ ((1 : ℝ) / 8))]
  have hτlog : τ * Real.log (1 / τ) * e ≤ 12 * R ^ (-(1 : ℝ) / 6) * θ ^ (-(1 : ℝ) / 8) * N32 := by
    refine (mul_le_mul (mul_le_mul_of_nonneg_left hlog (by positivity)) he he0
      (by positivity)).trans_eq ?_
    have hRcomb : R ^ (-(1 : ℝ) / 3) * R ^ ((1 : ℝ) / 6) = R ^ (-(1 : ℝ) / 6) := by
      rw [← Real.rpow_add hR_pos]; norm_num
    have hθcomb : θ ^ (-(5 : ℝ) / 4) * θ ^ ((1 : ℝ) / 8) * θ = θ ^ (-(1 : ℝ) / 8) := by
      rw [← Real.rpow_add hθ_pos]; conv_lhs => arg 2; rw [← Real.rpow_one θ]
      rw [← Real.rpow_add hθ_pos]; norm_num
    dsimp only [τ]
    calc R ^ (-(1 : ℝ) / 3) * θ ^ (-(5 : ℝ) / 4) *
          (12 * θ ^ ((1 : ℝ) / 8) * R ^ ((1 : ℝ) / 6)) * (θ * N32)
        = 12 * (R ^ (-(1 : ℝ) / 3) * R ^ ((1 : ℝ) / 6)) *
          (θ ^ (-(5 : ℝ) / 4) * θ ^ ((1 : ℝ) / 8) * θ) * N32 := by ring
      _ = 12 * R ^ (-(1 : ℝ) / 6) * θ ^ (-(1 : ℝ) / 8) * N32 := by rw [hRcomb, hθcomb]
  exact (div_le_div_of_nonneg_right hτlog hδ₁.le).trans_eq (by ring)

private lemma inner_c4_container_reduction {n : ℕ} (hn : 1 ≤ n)
    {δ₁ θ : ℝ} (hδ₁0 : 0 < δ₁) (hδ₁half : δ₁ ≤ 1 / 2)
    (hstep : ∀ {V : Type} [Fintype V] [DecidableEq V] (H : TauCeti.UniformHypergraph 4 V) {τ : ℝ},
      H.edges.Nonempty → 0 < τ → τ < 1 / 2 → H.unscaledCodegreeFunctional τ ≤ δ₁ →
      ∃ 𝒞 : Finset (Finset V),
        (#𝒞 : ℝ) ≤ Real.exp (τ * Real.log (1 / τ) * (Fintype.card V : ℝ) / δ₁) ∧
        (∀ I : Finset V, H.IsStrongIndep I → ∃ C ∈ 𝒞, I ⊆ C) ∧
        (∀ C ∈ 𝒞, (#(H.induce C).edges : ℝ) ≤ (1 - δ₁) * (#H.edges : ℝ)))
    (hθ16 : 16 ≤ θ) (hθδ : 16 * θ ^ (-(1 : ℝ) / 4) ≤ δ₁) (hθn : θ ≤ Real.sqrt (n : ℝ)) :
    ∀ (k : ℕ) (C : SimpleGraph (Fin n)) [DecidableRel C.Adj],
      #(fourCycleHypergraph C).edges = k →
      (#C.edgeFinset : ℝ) ≤ θ * (n : ℝ) ^ ((3 : ℝ) / 2) →
      (C.maxDegree : ℝ) ≤ θ ^ ((5 : ℝ) / 4) * Real.sqrt (n : ℝ) →
      ∃ ℱ : Finset (SimpleGraph (Fin n)),
        (∀ C' ∈ ℱ, ∀ [Fintype C'.edgeSet],
          (#C'.edgeFinset : ℝ) ≤ (7 / 8 : ℝ) * (θ * (n : ℝ) ^ ((3 : ℝ) / 2))) ∧
        (∀ I : SimpleGraph (Fin n), I ≤ C → (cycleGraph 4).Free I → ∃ C' ∈ ℱ, I ≤ C') ∧
        (#ℱ : ℝ) ≤ if (#C.edgeFinset : ℝ) ≤ (7 / 8 : ℝ) * (θ * (n : ℝ) ^ ((3 : ℝ) / 2)) then 1
          else Real.exp ((72 / δ₁ ^ 2) * θ ^ (-(1 : ℝ) / 8) *
            (2 - ((#(fourCycleHypergraph C).edges : ℝ) /
              (θ ^ 4 * (n : ℝ) ^ 2 / 4)) ^ (-(1 : ℝ) / 6)) * (n : ℝ) ^ ((3 : ℝ) / 2)) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  set M : ℝ := θ * (n : ℝ) ^ ((3 : ℝ) / 2)
  set B : ℝ := θ ^ 4 * (n : ℝ) ^ 2 / 4
  set K₂ : ℝ := 72 / δ₁ ^ 2
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hθ_pos : 0 < θ := by linarith
  have hB_pos : 0 < B := by positivity
  have h4_le_78M : 4 * (n : ℝ) ^ ((3 : ℝ) / 2) ≤ (7 / 8 : ℝ) * M := by
    dsimp only [M]; nlinarith [show (0 : ℝ) < (n : ℝ) ^ ((3 : ℝ) / 2) by positivity]
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro C _ hk hCe hCdeg
    by_cases hbase : (#C.edgeFinset : ℝ) ≤ (7 / 8 : ℝ) * M
    · refine ⟨{C}, fun C' hC' _ ↦ ?_, fun I hIC _ ↦ ⟨C, mem_singleton_self C, hIC⟩, by simp [hbase]⟩
      rcases mem_singleton.mp hC' with rfl; rw [card_edgeFinset_congr_fintype C' _ _]; exact hbase
    · push Not at hbase
      set H := fourCycleHypergraph C
      have hH_lb : B ≤ (#H.edges : ℝ) := by
        have hcs := card_edges_fourCycleHypergraph_ge C (by simpa using hn)
          (by simp only [Fintype.card_fin]; linarith)
        simp only [Fintype.card_fin] at hcs
        have hM4 : B ≤ ((7 / 8 : ℝ) * M) ^ 4 / (n : ℝ) ^ 4 := by
          have hr4 : ((n : ℝ) ^ ((3 : ℝ) / 2)) ^ 4 = (n : ℝ) ^ 6 := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le,
              show ((3 : ℝ) / 2) * (4 : ℕ) = (6 : ℕ) by norm_num, Real.rpow_natCast]
          dsimp only [B, M]; rw [mul_pow, mul_pow, hr4]
          have hdiv : (n : ℝ) ^ 6 / (n : ℝ) ^ 4 = (n : ℝ) ^ 2 := by field_simp [hn_pos.ne']
          have h78 : (1 / 4 : ℝ) ≤ (7 / 8 : ℝ) ^ 4 := by norm_num
          calc θ ^ 4 * (n : ℝ) ^ 2 / 4 = (1 / 4 : ℝ) * (θ ^ 4 * (n : ℝ) ^ 2) := by ring
            _ ≤ (7 / 8 : ℝ) ^ 4 * (θ ^ 4 * (n : ℝ) ^ 2) := by gcongr
            _ = (7 / 8 : ℝ) ^ 4 * (θ ^ 4 * (n : ℝ) ^ 6) / (n : ℝ) ^ 4 := by
                rw [mul_div_assoc, mul_div_assoc, hdiv]
        exact hM4.trans ((div_le_div_of_nonneg_right
          (pow_le_pow_left₀ (by positivity) hbase.le 4) (by positivity)).trans hcs)
      have hH_pos : (0 : ℝ) < (#H.edges : ℝ) := lt_of_lt_of_le hB_pos hH_lb
      set R : ℝ := (#H.edges : ℝ) / B
      have hR1 : 1 ≤ R := (one_le_div hB_pos).mpr hH_lb
      have hR_pos : 0 < R := by linarith
      set τ : ℝ := R ^ (-(1 : ℝ) / 3) * θ ^ (-(5 : ℝ) / 4)
      have hτ_half : τ < 1 / 2 := by
        have hRle : R ^ (-(1 : ℝ) / 3) ≤ 1 :=
          (Real.rpow_le_rpow_of_exponent_le hR1 (by norm_num)).trans_eq (Real.rpow_zero _)
        have hθle : θ ^ (-(5 : ℝ) / 4) ≤ 16 ^ (-(5 : ℝ) / 4) :=
          Real.rpow_le_rpow_of_nonpos (by norm_num) hθ16 (by norm_num)
        have h16 : (16 : ℝ) ^ (-(5 : ℝ) / 4) < 1 / 2 := by
          rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, ← Real.rpow_natCast,
            ← Real.rpow_mul (by norm_num),
            show ((4 : ℕ) : ℝ) * (-(5 : ℝ) / 4) = (-5 : ℤ) by norm_num, Real.rpow_intCast]; norm_num
        dsimp only [τ]; linarith [mul_le_mul hRle hθle (by positivity) zero_le_one]
      obtain ⟨𝒞, h𝒞card, h𝒞cov, h𝒞drop⟩ := hstep H (card_pos.mp (Nat.cast_pos.mp hH_pos))
        (by positivity) hτ_half
        ((unscaledCodegreeFunctional_fourCycleHypergraph_le hn hθ16 hθn C hCe hCdeg hH_lb).trans
          hθδ)
      set stepExp : ℝ := (12 / δ₁) * R ^ (-(1 : ℝ) / 6) * θ ^ (-(1 : ℝ) / 8) *
        (n : ℝ) ^ ((3 : ℝ) / 2)
      have h𝒞card' : (#𝒞 : ℝ) ≤ Real.exp stepExp := h𝒞card.trans <| Real.exp_le_exp.mpr <| by
        rw [Fintype.card_coe]
        exact stepExp_le_of_rpow hR1 (by linarith) hδ₁0 (Nat.cast_nonneg _) hCe
      set ΦR : ℝ := K₂ * θ ^ (-(1 : ℝ) / 8) * (2 - R ^ (-(1 : ℝ) / 6)) * (n : ℝ) ^ ((3 : ℝ) / 2)
      have hstep_le_ΦR : stepExp ≤ ΦR := by
        have hRle1 : R ^ (-(1 : ℝ) / 6) ≤ 1 :=
          (Real.rpow_le_rpow_of_exponent_le hR1 (by norm_num)).trans_eq (Real.rpow_zero _)
        have h12 : 12 / δ₁ ≤ K₂ := by
          dsimp only [K₂]; rw [div_le_div_iff₀ hδ₁0 (pow_pos hδ₁0 2)]; nlinarith
        have hfac := mul_le_mul_of_nonneg_right
          (mul_le_mul h12 (by linarith : R ^ (-(1 : ℝ) / 6) ≤ 2 - R ^ (-(1 : ℝ) / 6))
            (by positivity) (by positivity))
          (by positivity : (0 : ℝ) ≤ θ ^ (-(1 : ℝ) / 8) * (n : ℝ) ^ ((3 : ℝ) / 2))
        dsimp only [stepExp, ΦR]; linarith
      have hsub_ih : ∀ A ∈ 𝒞, ∃ ℱA : Finset (SimpleGraph (Fin n)),
          (∀ C' ∈ ℱA, ∀ [Fintype C'.edgeSet], (#C'.edgeFinset : ℝ) ≤ (7 / 8 : ℝ) * M) ∧
          (∀ I : SimpleGraph (Fin n), I ≤ edgeSubgraph C A → (cycleGraph 4).Free I →
            ∃ C' ∈ ℱA, I ≤ C') ∧
          (#ℱA : ℝ) ≤ Real.exp (ΦR - stepExp) := by
        intro A hA; classical
        set CA : SimpleGraph (Fin n) := edgeSubgraph C A
        have hCAle : CA ≤ C := fun _ _ h ↦ adj_of_mem_image_edgeFinset h
        have hCA_deg : (CA.maxDegree : ℝ) ≤ θ ^ ((5 : ℝ) / 4) * Real.sqrt (n : ℝ) := by
          obtain ⟨v, hv⟩ := CA.exists_maximal_degree_vertex
          have hle : CA.degree v ≤ C.degree v :=
            (card_le_card fun w hw ↦ (C.mem_neighborFinset v w).mpr
              (hCAle ((CA.mem_neighborFinset v w).mp hw))).trans_eq
                (card_neighborFinset_eq_degree C v)
          exact (Nat.cast_le.mpr (hv ▸ hle.trans (C.degree_le_maxDegree v))).trans hCdeg
        have hdrop_real : (#(fourCycleHypergraph CA).edges : ℝ) ≤ (1 - δ₁) * (#H.edges : ℝ) :=
          (Nat.cast_le.mpr (card_edges_fourCycleHypergraph_edgeSubgraph_le C A)).trans (h𝒞drop A hA)
        have hklt : #(fourCycleHypergraph CA).edges < k := by
          rw [← hk]
          exact_mod_cast lt_of_le_of_lt hdrop_real
            (by nlinarith : (1 - δ₁) * (#H.edges : ℝ) < (#H.edges : ℝ))
        obtain ⟨ℱA, hℱA_e, hℱA_cov, hℱA_card⟩ := ih _ hklt CA rfl
          ((Nat.cast_le.mpr (card_le_card (edgeFinset_mono hCAle))).trans hCe) hCA_deg
        refine ⟨ℱA, hℱA_e, hℱA_cov, hℱA_card.trans ?_⟩
        split_ifs with hCA_base
        · rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr (by linarith)
        · push Not at hCA_base
          refine Real.exp_le_exp.mpr ?_
          set RA : ℝ := (#(fourCycleHypergraph CA).edges : ℝ) / B
          have hRA_pos : 0 < RA := by
            have hcs := card_edges_fourCycleHypergraph_ge CA (by simpa using hn)
              (by simp only [Fintype.card_fin]; linarith)
            simp only [Fintype.card_fin] at hcs
            exact div_pos (lt_of_lt_of_le (div_pos (pow_pos (lt_trans (by positivity) hCA_base) 4)
              (pow_pos hn_pos 4)) hcs) hB_pos
          have hRA_le : RA ≤ (1 - δ₁) * R := by
            dsimp only [RA, R]; rw [← mul_div_assoc]
            exact div_le_div_of_nonneg_right hdrop_real hB_pos.le
          have hgap := rpow_potential_step (a := K₂) (x := δ₁) (k := 6) (by positivity)
            hδ₁0 (by linarith) (by norm_num) hRA_pos hR_pos hRA_le
          rw [show K₂ * (δ₁ / 6) = 12 / δ₁ by dsimp only [K₂]; field_simp [hδ₁0.ne']; ring] at hgap
          have hmul := mul_le_mul_of_nonneg_right hgap
            (by positivity : (0 : ℝ) ≤ θ ^ (-(1 : ℝ) / 8) * (n : ℝ) ^ ((3 : ℝ) / 2))
          dsimp only [ΦR, stepExp, RA] at hmul ⊢
          rw [show -(1 : ℝ) / 6 = -1 / 6 by norm_num] at hmul ⊢; linarith
      classical
      choose ℱOf hℱOf using hsub_ih
      refine ⟨𝒞.attach.biUnion fun A ↦ ℱOf A.1 A.2,
        fun C' hC' _ ↦ by
          obtain ⟨⟨A, hA⟩, _, hC'A⟩ := mem_biUnion.mp hC'; exact (hℱOf A hA).1 C' hC'A,
        fun I hIC hIfree ↦ by
          let Ie : Finset ↥C.edgeFinset := C.edgeFinset.attach.filter fun e ↦ e.1 ∈ I.edgeSet
          have hIeq : edgeSubgraph C Ie = I := by
            ext u v
            simp only [edgeSubgraph, mem_image, Ie, mem_filter, mem_attach, true_and,
              Subtype.exists, mem_edgeFinset]
            exact ⟨fun ⟨_, _, huv, heq⟩ ↦ (mem_edgeSet I).mp (heq ▸ huv),
              fun huv ↦ ⟨s(u, v), hIC huv, huv, rfl⟩⟩
          have hind : H.IsStrongIndep Ie := by
            rw [isStrongIndep_fourCycleHypergraph_iff, ← edgeSubgraph_eq_fromEdgeSet, hIeq]
            exact hIfree
          obtain ⟨A, hA, hIeA⟩ := h𝒞cov Ie hind
          obtain ⟨C', hC'A, hIC'⟩ := (hℱOf A hA).2.1 I
            (by rw [← hIeq]; exact fun _ _ h ↦ image_subset_image hIeA h) hIfree
          exact ⟨C', mem_biUnion.mpr ⟨⟨A, hA⟩, mem_attach _ _, hC'A⟩, hIC'⟩, ?_⟩
      rw [ite_eq_right (fun h ↦ absurd h (not_le.mpr hbase))]
      calc (#(𝒞.attach.biUnion fun A ↦ ℱOf A.1 A.2) : ℝ)
          ≤ ∑ A ∈ 𝒞.attach, (#(ℱOf A.1 A.2) : ℝ) := by exact_mod_cast card_biUnion_le
        _ ≤ ∑ _A ∈ 𝒞.attach, Real.exp (ΦR - stepExp) :=
            sum_le_sum fun A _ ↦ (hℱOf A.1 A.2).2.2
        _ = (#𝒞 : ℝ) * Real.exp (ΦR - stepExp) := by rw [sum_const, card_attach, nsmul_eq_mul]
        _ ≤ Real.exp stepExp * Real.exp (ΦR - stepExp) :=
            mul_le_mul_of_nonneg_right h𝒞card' (Real.exp_pos _).le
        _ = Real.exp ΦR := by rw [← Real.exp_add, add_sub_cancel]

private lemma one_round_edge_reduction {n : ℕ} (hn : 1 ≤ n)
    {δ₁ c₁ θ : ℝ} (hδ₁0 : 0 < δ₁) (hδ₁half : δ₁ ≤ 1 / 2) (hc₁ : 0 < c₁)
    (hstep : ∀ {V : Type} [Fintype V] [DecidableEq V] (H : TauCeti.UniformHypergraph 4 V) {τ : ℝ},
      H.edges.Nonempty → 0 < τ → τ < 1 / 2 → H.unscaledCodegreeFunctional τ ≤ δ₁ →
      ∃ 𝒞 : Finset (Finset V),
        (#𝒞 : ℝ) ≤ Real.exp (τ * Real.log (1 / τ) * (Fintype.card V : ℝ) / δ₁) ∧
        (∀ I : Finset V, H.IsStrongIndep I → ∃ C ∈ 𝒞, I ⊆ C) ∧
        (∀ C ∈ 𝒞, (#(H.induce C).edges : ℝ) ≤ (1 - δ₁) * (#H.edges : ℝ)))
    (hvc : ∀ (G : SimpleGraph (Fin n)) (S : Finset (Fin n)),
      (∀ u v : Fin n, G.Adj u v → u ∈ S ∨ v ∈ S) →
      Real.logb 2 (#(c4FreeSubgraphs G) : ℝ) ≤ c₁ * (n : ℝ) * Real.sqrt (#S : ℝ))
    (hθ16 : 16 ≤ θ) (hθδ : 16 * θ ^ (-(1 : ℝ) / 4) ≤ δ₁) (hθn : θ ≤ Real.sqrt (n : ℝ))
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hGe : (#G.edgeFinset : ℝ) ≤ θ * (n : ℝ) ^ ((3 : ℝ) / 2)) :
    ∃ ℱ : Finset (SimpleGraph (Fin n)),
      (∀ H ∈ ℱ, ∀ [Fintype H.edgeSet],
        (#H.edgeFinset : ℝ) ≤ (15 / 16 : ℝ) * (θ * (n : ℝ) ^ ((3 : ℝ) / 2))) ∧
      (∀ I : SimpleGraph (Fin n), I ≤ G → (cycleGraph 4).Free I → ∃ H ∈ ℱ, I ≤ H) ∧
      (#ℱ : ℝ) ≤ (2 : ℝ) ^ (((288 / δ₁ ^ 2 + 2 * c₁) * θ ^ (-(1 : ℝ) / 8)) *
        (n : ℝ) ^ ((3 : ℝ) / 2)) := by
  classical
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  set M : ℝ := θ * (n : ℝ) ^ ((3 : ℝ) / 2)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hθ_pos : 0 < θ := by linarith
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hn32 : (n : ℝ) ^ ((3 : ℝ) / 2) = (n : ℝ) * Real.sqrt (n : ℝ) := by
    rw [Real.sqrt_eq_rpow, show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num,
      Real.rpow_add hn_pos, Real.rpow_one]
  set D : ℝ := θ ^ ((5 : ℝ) / 4) * Real.sqrt (n : ℝ)
  let W : Finset (Fin n) := univ.filter fun v ↦ D < (G.degree v : ℝ)
  let G₀ : SimpleGraph (Fin n) :=
    { Adj := fun u v ↦ G.Adj u v ∧ u ∉ W ∧ v ∉ W
      symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.2, h.2.1⟩⟩
      loopless := ⟨fun _ h ↦ G.loopless.irrefl _ h.1⟩ }
  let GW : SimpleGraph (Fin n) :=
    { Adj := fun u v ↦ G.Adj u v ∧ (u ∈ W ∨ v ∈ W)
      symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
      loopless := ⟨fun _ h ↦ G.loopless.irrefl _ h.1⟩ }
  have hG₀le : G₀ ≤ G := fun _ _ h ↦ h.1
  have hG₀deg : (G₀.maxDegree : ℝ) ≤ D := by
    obtain ⟨v, hv⟩ := G₀.exists_maximal_degree_vertex; rw [hv]
    by_cases hvW : v ∈ W
    · have h0 : G₀.degree v = 0 := by
        rw [← card_neighborFinset_eq_degree, card_eq_zero]; ext w; simp [G₀, hvW]
      rw [h0, Nat.cast_zero]; positivity
    · have hle : G₀.degree v ≤ G.degree v :=
        (card_le_card fun w hw ↦ (G.mem_neighborFinset v w).mpr
          (hG₀le ((G₀.mem_neighborFinset v w).mp hw))).trans_eq (card_neighborFinset_eq_degree G v)
      exact (Nat.cast_le.mpr hle).trans (not_lt.mp fun h ↦ hvW (mem_filter.mpr ⟨mem_univ v, h⟩))
  have hW_card : (#W : ℝ) ≤ 2 * θ ^ (-(1 : ℝ) / 4) * (n : ℝ) := by
    have hsum1 : (#W : ℝ) * D ≤ ∑ v ∈ W, (G.degree v : ℝ) :=
      (by rw [sum_const, nsmul_eq_mul] : (#W : ℝ) * D = ∑ _v ∈ W, D).trans_le
        (sum_le_sum fun v hv ↦ (mem_filter.mp hv).2.le)
    have hsum2 : ∑ v ∈ W, (G.degree v : ℝ) ≤ 2 * M :=
      (sum_le_univ_sum_of_nonneg fun _ ↦ Nat.cast_nonneg _).trans <|
        (by exact_mod_cast G.sum_degrees_eq_twice_card_edges :
          ∑ v : Fin n, (G.degree v : ℝ) = 2 * (#G.edgeFinset : ℝ)).trans_le (by linarith)
    refine ((le_div_iff₀ (by positivity : 0 < D)).mpr (hsum1.trans hsum2)).trans_eq ?_
    have hθeq : θ / θ ^ ((5 : ℝ) / 4) = θ ^ (-(1 : ℝ) / 4) := by
      conv_lhs => arg 1; rw [← Real.rpow_one θ]
      rw [← Real.rpow_sub hθ_pos]; norm_num
    dsimp only [M, D]; rw [hn32, ← hθeq]
    field_simp [hsqrt_pos.ne', (Real.rpow_pos_of_pos hθ_pos _).ne']
  have hsqrtW : Real.sqrt (#W : ℝ) ≤ 2 * θ ^ (-(1 : ℝ) / 8) * Real.sqrt (n : ℝ) := by
    calc Real.sqrt (#W : ℝ)
        ≤ Real.sqrt (2 * θ ^ (-(1 : ℝ) / 4) * (n : ℝ)) := Real.sqrt_le_sqrt hW_card
      _ = Real.sqrt 2 * θ ^ (-(1 : ℝ) / 8) * Real.sqrt (n : ℝ) := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num),
            Real.sqrt_eq_rpow (θ ^ (-(1 : ℝ) / 4)), ← Real.rpow_mul hθ_pos.le]; norm_num
      _ ≤ 2 * θ ^ (-(1 : ℝ) / 8) * Real.sqrt (n : ℝ) := by
          have : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
          gcongr
  have hGW_card : (#(c4FreeSubgraphs GW) : ℝ) ≤
      (2 : ℝ) ^ (2 * c₁ * θ ^ (-(1 : ℝ) / 8) * (n : ℝ) ^ ((3 : ℝ) / 2)) := by
    rw [← Real.logb_le_iff_le_rpow (by norm_num) (Nat.cast_pos.mpr (card_c4FreeSubgraphs_pos GW))]
    calc Real.logb 2 (#(c4FreeSubgraphs GW) : ℝ)
        ≤ c₁ * (n : ℝ) * Real.sqrt (#W : ℝ) := hvc GW W fun _ _ h ↦ h.2
      _ ≤ c₁ * (n : ℝ) * (2 * θ ^ (-(1 : ℝ) / 8) * Real.sqrt (n : ℝ)) := by gcongr
      _ = 2 * c₁ * θ ^ (-(1 : ℝ) / 8) * (n : ℝ) ^ ((3 : ℝ) / 2) := by rw [hn32]; ring
  obtain ⟨ℱ₀, hℱ₀e, hℱ₀cov, hℱ₀card⟩ := inner_c4_container_reduction hn hδ₁0 hδ₁half hstep hθ16
    hθδ hθn _ G₀ rfl ((Nat.cast_le.mpr (card_le_card (edgeFinset_mono hG₀le))).trans hGe) hG₀deg
  have hℱ₀card2 : (#ℱ₀ : ℝ) ≤
      (2 : ℝ) ^ ((288 / δ₁ ^ 2) * θ ^ (-(1 : ℝ) / 8) * (n : ℝ) ^ ((3 : ℝ) / 2)) := by
    have hlog2 : (1 : ℝ) / 2 ≤ Real.log 2 := by
      linarith [Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)]
    set E0 : ℝ := (144 / δ₁ ^ 2) * θ ^ (-(1 : ℝ) / 8) * (n : ℝ) ^ ((3 : ℝ) / 2)
    have hexp_le : (#ℱ₀ : ℝ) ≤ Real.exp E0 := by
      refine hℱ₀card.trans ?_
      split_ifs
      · rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr (by positivity)
      · refine Real.exp_le_exp.mpr ?_
        have hsub : 2 - ((#(fourCycleHypergraph G₀).edges : ℝ) /
            (θ ^ 4 * (n : ℝ) ^ 2 / 4)) ^ (-(1 : ℝ) / 6) ≤ 2 := by
          linarith [Real.rpow_nonneg (by positivity :
            (0 : ℝ) ≤ (#(fourCycleHypergraph G₀).edges : ℝ) / (θ ^ 4 * (n : ℝ) ^ 2 / 4))
            (-(1 : ℝ) / 6)]
        calc (72 / δ₁ ^ 2) * θ ^ (-(1 : ℝ) / 8) * (2 - ((#(fourCycleHypergraph G₀).edges : ℝ) /
              (θ ^ 4 * (n : ℝ) ^ 2 / 4)) ^ (-(1 : ℝ) / 6)) * (n : ℝ) ^ ((3 : ℝ) / 2)
            ≤ (72 / δ₁ ^ 2) * θ ^ (-(1 : ℝ) / 8) * 2 * (n : ℝ) ^ ((3 : ℝ) / 2) := by gcongr
          _ = E0 := by dsimp only [E0]; ring
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    refine hexp_le.trans (Real.exp_le_exp.mpr ?_)
    rw [show (288 / δ₁ ^ 2) * θ ^ (-(1 : ℝ) / 8) * (n : ℝ) ^ ((3 : ℝ) / 2) = 2 * E0 by
      dsimp only [E0]; ring]
    nlinarith [show (0 : ℝ) ≤ E0 by positivity]
  refine ⟨(ℱ₀ ×ˢ c4FreeSubgraphs GW).image fun p ↦ p.1 ⊔ p.2, ?_, ?_, ?_⟩
  · intro H hH _
    obtain ⟨⟨C', IW⟩, hp, rfl⟩ := mem_image.mp hH
    rcases mem_product.mp hp with ⟨hC'mem, hIWmem⟩
    have hIWe : (#IW.edgeFinset : ℝ) ≤ (1 / 16 : ℝ) * M := by
      have hreim := card_edgeFinset_le_reiman_of_free_cycleGraph_four
        (by simpa using hn) (mem_c4FreeSubgraphs_iff.mp hIWmem).2
      simp only [Fintype.card_fin] at hreim
      have hsq : Real.sqrt (4 * (n : ℝ) - 3) ≤ 2 * Real.sqrt (n : ℝ) :=
        (Real.sqrt_le_sqrt (by linarith : 4 * (n : ℝ) - 3 ≤ 4 * (n : ℝ))).trans_eq (by
          rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
            Real.sqrt_sq (by norm_num)])
      have hsqrt1 : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := by
        rw [Real.le_sqrt (by norm_num) hn_pos.le]; exact_mod_cast hn
      have h1 : (n : ℝ) / 4 * (1 + Real.sqrt (4 * (n : ℝ) - 3)) ≤ (n : ℝ) ^ ((3 : ℝ) / 2) := by
        rw [hn32]
        have : (n : ℝ) / 4 * (1 + Real.sqrt (4 * (n : ℝ) - 3)) ≤
            (n : ℝ) / 4 * (1 + 2 * Real.sqrt (n : ℝ)) := by gcongr
        nlinarith
      exact hreim.trans (h1.trans (by
        dsimp only [M]; nlinarith [show (0 : ℝ) < (n : ℝ) ^ ((3 : ℝ) / 2) by positivity]))
    have hsup : (#(C' ⊔ IW).edgeFinset : ℝ) ≤ (#C'.edgeFinset : ℝ) + (#IW.edgeFinset : ℝ) := by
      rw [card_edgeFinset_congr_fintype (C' ⊔ IW) _ _, edgeFinset_sup]
      exact_mod_cast card_union_le C'.edgeFinset IW.edgeFinset
    linarith [hℱ₀e C' hC'mem]
  · intro I hIG hIfree
    obtain ⟨C', hC'mem, hI₀C'⟩ := hℱ₀cov (I ⊓ G₀) inf_le_right (free_of_le inf_le_left hIfree)
    refine ⟨C' ⊔ (I ⊓ GW), mem_image.mpr ⟨(C', I ⊓ GW), mem_product.mpr ⟨hC'mem,
      mem_c4FreeSubgraphs_iff.mpr ⟨inf_le_right, free_of_le inf_le_left hIfree⟩⟩, rfl⟩,
      fun u v huv ↦ ?_⟩
    by_cases hw : u ∈ W ∨ v ∈ W
    · exact Or.inr ⟨huv, hIG huv, hw⟩
    · push Not at hw; exact Or.inl (hI₀C' ⟨huv, hIG huv, hw.1, hw.2⟩)
  · calc (#((ℱ₀ ×ˢ c4FreeSubgraphs GW).image fun p ↦ p.1 ⊔ p.2) : ℝ)
        ≤ (#ℱ₀ : ℝ) * (#(c4FreeSubgraphs GW) : ℝ) := by
          exact_mod_cast card_image_le.trans_eq (card_product _ _)
      _ ≤ (2 : ℝ) ^ ((288 / δ₁ ^ 2) * θ ^ (-(1 : ℝ) / 8) * (n : ℝ) ^ ((3 : ℝ) / 2)) *
          (2 : ℝ) ^ (2 * c₁ * θ ^ (-(1 : ℝ) / 8) * (n : ℝ) ^ ((3 : ℝ) / 2)) :=
          mul_le_mul hℱ₀card2 hGW_card (Nat.cast_nonneg _) (by positivity)
      _ = (2 : ℝ) ^ (((288 / δ₁ ^ 2 + 2 * c₁) * θ ^ (-(1 : ℝ) / 8)) *
          (n : ℝ) ^ ((3 : ℝ) / 2)) := by rw [← Real.rpow_add (by norm_num)]; congr 1; ring

/-- **Morris–Saxton $C_4$ sparse container cover theorem**: for every $\delta > 0$, there exist
$c > 0$ and $N_0 \in \mathbb{N}$ such that for every $n \ge N_0$ there is a container family
$\mathcal{G}$ of simple graphs on `Fin n` with $|\mathcal{G}| \le 2^{\delta n^{3/2}}$,
$e(G) \le c n^{3/2}$ for every $G \in \mathcal{G}$, and every $C_4$-free graph on `Fin n`
contained in some $G \in \mathcal{G}$. -/
theorem exists_sparse_c4Free_cover {δ : ℝ} (hδ : 0 < δ) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      ∃ 𝒢 : Finset (SimpleGraph (Fin n)),
        (#𝒢 : ℝ) ≤ (2 : ℝ) ^ (δ * (n : ℝ) ^ ((3 : ℝ) / 2)) ∧
        (∀ G ∈ 𝒢, ∀ [Fintype G.edgeSet], (#G.edgeFinset : ℝ) ≤ c * (n : ℝ) ^ ((3 : ℝ) / 2)) ∧
        (∀ I : SimpleGraph (Fin n), (cycleGraph 4).Free I → ∃ G ∈ 𝒢, I ≤ G) := by
  obtain ⟨δ₀, hδ₀, hstep0⟩ := TauCeti.UniformHypergraph.exists_container_family_four_uniform.{0}
  obtain ⟨c₁, hc₁, hvc0⟩ := exists_logb_card_c4FreeSubgraphs_le_of_vertexCover
  set δ₁ : ℝ := min (δ₀ / 2) (1 / 2)
  have hδ₁0 : 0 < δ₁ := lt_min (by linarith) (by norm_num)
  have hδ₁lt : δ₁ < δ₀ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hδ₁half : δ₁ ≤ 1 / 2 := min_le_right _ _
  set K₃ : ℝ := 288 / δ₁ ^ 2 + 2 * c₁
  set K₄ : ℝ := 128 * K₃
  set θmin : ℝ := max 16 ((16 / δ₁) ^ 4)
  set c : ℝ := max θmin ((2 * K₄ / δ) ^ 8)
  have hc_ge_θmin : θmin ≤ c := le_max_left _ _
  have hc16 : 16 ≤ c := (le_max_left _ _).trans hc_ge_θmin
  have hc_pos : 0 < c := by linarith
  have hc_δ : 2 * K₄ * c ^ (-(1 : ℝ) / 8) ≤ δ := by
    simpa using mul_rpow_neg_inv_le_of_pow_le (k := 8) (by positivity) hδ (by norm_num)
      (le_max_right θmin _)
  refine ⟨c, hc_pos, 1, fun n hn ↦ ?_⟩
  classical
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn32_pos : (0 : ℝ) < (n : ℝ) ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos hn_pos _
  have houter : ∀ (k : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], #G.edgeFinset = k →
      ∃ 𝒢 : Finset (SimpleGraph (Fin n)),
        (∀ H ∈ 𝒢, ∀ [Fintype H.edgeSet], (#H.edgeFinset : ℝ) ≤ c * (n : ℝ) ^ ((3 : ℝ) / 2)) ∧
        (∀ I : SimpleGraph (Fin n), I ≤ G → (cycleGraph 4).Free I → ∃ H ∈ 𝒢, I ≤ H) ∧
        (#𝒢 : ℝ) ≤ if (#G.edgeFinset : ℝ) ≤ c * (n : ℝ) ^ ((3 : ℝ) / 2) then 1
          else (2 : ℝ) ^ (K₄ * (2 * c ^ (-(1 : ℝ) / 8) -
            ((#G.edgeFinset : ℝ) / (n : ℝ) ^ ((3 : ℝ) / 2)) ^ (-(1 : ℝ) / 8)) *
            (n : ℝ) ^ ((3 : ℝ) / 2)) := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro G _ hk
      by_cases hbase : (#G.edgeFinset : ℝ) ≤ c * (n : ℝ) ^ ((3 : ℝ) / 2)
      · refine ⟨{G}, fun H hH _ ↦ ?_, fun I hIG _ ↦ ⟨G, mem_singleton_self G, hIG⟩, by simp [hbase]⟩
        rcases mem_singleton.mp hH with rfl; rw [card_edgeFinset_congr_fintype H _ _]; exact hbase
      · push Not at hbase
        set θ : ℝ := (#G.edgeFinset : ℝ) / (n : ℝ) ^ ((3 : ℝ) / 2)
        have hθ_gt_c : c < θ := (lt_div_iff₀ hn32_pos).mpr hbase
        have hθ16 : 16 ≤ θ := hc16.trans hθ_gt_c.le
        have hθ_pos : 0 < θ := by linarith
        have hθδ : 16 * θ ^ (-(1 : ℝ) / 4) ≤ δ₁ := by
          simpa using mul_rpow_neg_inv_le_of_pow_le (k := 4) (by norm_num) hδ₁0 (by norm_num)
            (((le_max_right _ _).trans hc_ge_θmin).trans hθ_gt_c.le)
        have hθn : θ ≤ Real.sqrt (n : ℝ) := by
          have hedge_le : (#G.edgeFinset : ℝ) ≤ (n : ℝ) ^ 2 := by
            have h1 := G.card_edgeFinset_le_card_choose_two; rw [Fintype.card_fin] at h1
            have h2n : n.choose 2 ≤ n ^ 2 := by
              rw [Nat.choose_two_right]
              exact (Nat.div_le_self _ _).trans (sq n ▸ Nat.mul_le_mul_left n (Nat.sub_le n 1))
            exact_mod_cast h1.trans h2n
          rw [div_le_iff₀ hn32_pos]
          refine hedge_le.trans_eq ?_
          rw [Real.sqrt_eq_rpow, ← Real.rpow_add hn_pos,
            show (1 : ℝ) / 2 + (3 : ℝ) / 2 = (2 : ℕ) by norm_num, Real.rpow_natCast]
        obtain ⟨ℱ, hℱe, hℱcov, hℱcard⟩ := one_round_edge_reduction hn hδ₁0 hδ₁half hc₁
          (fun {V} _ _ H {τ} hne hτ0 hτh hf ↦ hstep0 hδ₁0 hδ₁lt H hne hτ0 hτh hf)
          (fun H S hS ↦ by simpa [Fintype.card_fin] using hvc0 H S hS)
          hθ16 hθδ hθn G (le_of_eq (div_mul_cancel₀ _ hn32_pos.ne').symm)
        set Ψθ : ℝ := K₄ * (2 * c ^ (-(1 : ℝ) / 8) - θ ^ (-(1 : ℝ) / 8)) * (n : ℝ) ^ ((3 : ℝ) / 2)
        set outerStep : ℝ := K₃ * θ ^ (-(1 : ℝ) / 8) * (n : ℝ) ^ ((3 : ℝ) / 2)
        have houter_le_Ψ : outerStep ≤ Ψθ := by
          have hθc : θ ^ (-(1 : ℝ) / 8) ≤ c ^ (-(1 : ℝ) / 8) :=
            Real.rpow_le_rpow_of_nonpos hc_pos hθ_gt_c.le (by norm_num)
          exact mul_le_mul_of_nonneg_right
            (by dsimp only [K₄]; nlinarith [show (0 : ℝ) < K₃ by positivity,
              show (0 : ℝ) < θ ^ (-(1 : ℝ) / 8) by positivity])
            hn32_pos.le
        have hsub : ∀ H ∈ ℱ, ∃ 𝒢H : Finset (SimpleGraph (Fin n)),
            (∀ G' ∈ 𝒢H, ∀ [Fintype G'.edgeSet],
              (#G'.edgeFinset : ℝ) ≤ c * (n : ℝ) ^ ((3 : ℝ) / 2)) ∧
            (∀ I : SimpleGraph (Fin n), I ≤ H → (cycleGraph 4).Free I → ∃ G' ∈ 𝒢H, I ≤ G') ∧
            (#𝒢H : ℝ) ≤ (2 : ℝ) ^ (Ψθ - outerStep) := by
          intro H hH; classical
          have hHe : (#H.edgeFinset : ℝ) ≤ (15 / 16 : ℝ) * (#G.edgeFinset : ℝ) := by
            have := hℱe H hH; rwa [div_mul_cancel₀ _ hn32_pos.ne'] at this
          have hklt : #H.edgeFinset < k := by
            rw [← hk]
            have hGpos : (0 : ℝ) < (#G.edgeFinset : ℝ) := lt_trans (by positivity) hbase
            exact_mod_cast lt_of_le_of_lt hHe
              (by linarith : (15 / 16 : ℝ) * (#G.edgeFinset : ℝ) < (#G.edgeFinset : ℝ))
          obtain ⟨𝒢H, h𝒢He, h𝒢Hcov, h𝒢Hcard⟩ := ih _ hklt H rfl
          refine ⟨𝒢H, h𝒢He, h𝒢Hcov, h𝒢Hcard.trans ?_⟩
          split_ifs with hHbase
          · rw [← Real.rpow_zero (2 : ℝ)]
            exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
          · push Not at hHbase
            refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
            set θH : ℝ := (#H.edgeFinset : ℝ) / (n : ℝ) ^ ((3 : ℝ) / 2)
            have hθH_le : θH ≤ (1 - 1 / 16 : ℝ) * θ := by
              dsimp only [θH, θ]; rw [show (1 - 1 / 16 : ℝ) = 15 / 16 by norm_num, ← mul_div_assoc]
              exact div_le_div_of_nonneg_right hHe hn32_pos.le
            have hgap := rpow_potential_step (a := K₄) (x := 1 / 16) (k := 8) (by positivity)
              (by norm_num) (by norm_num) (by norm_num)
              (div_pos (lt_trans (by positivity) hHbase) hn32_pos) hθ_pos hθH_le
            rw [show K₄ * ((1 / 16 : ℝ) / 8) = K₃ by dsimp only [K₄]; ring] at hgap
            have hmul := mul_le_mul_of_nonneg_right hgap hn32_pos.le
            dsimp only [Ψθ, outerStep, θH] at hmul ⊢
            rw [show -(1 : ℝ) / 8 = -1 / 8 by norm_num] at hmul ⊢; linarith
        choose 𝒢Of h𝒢Of using hsub
        refine ⟨ℱ.attach.biUnion fun H ↦ 𝒢Of H.1 H.2,
          fun G' hG' _ ↦ by
            obtain ⟨⟨H, hH⟩, _, hG'H⟩ := mem_biUnion.mp hG'; exact (h𝒢Of H hH).1 G' hG'H,
          fun I hIG hIfree ↦ by
            obtain ⟨H, hH, hIH⟩ := hℱcov I hIG hIfree
            obtain ⟨G', hG'H, hIG'⟩ := (h𝒢Of H hH).2.1 I hIH hIfree
            exact ⟨G', mem_biUnion.mpr ⟨⟨H, hH⟩, mem_attach _ _, hG'H⟩, hIG'⟩, ?_⟩
        rw [ite_eq_right (fun h ↦ absurd h (not_le.mpr hbase))]
        calc (#(ℱ.attach.biUnion fun H ↦ 𝒢Of H.1 H.2) : ℝ)
            ≤ ∑ H ∈ ℱ.attach, (#(𝒢Of H.1 H.2) : ℝ) := by exact_mod_cast card_biUnion_le
          _ ≤ ∑ _H ∈ ℱ.attach, (2 : ℝ) ^ (Ψθ - outerStep) :=
              sum_le_sum fun H _ ↦ (h𝒢Of H.1 H.2).2.2
          _ = (#ℱ : ℝ) * (2 : ℝ) ^ (Ψθ - outerStep) := by rw [sum_const, card_attach, nsmul_eq_mul]
          _ ≤ (2 : ℝ) ^ outerStep * (2 : ℝ) ^ (Ψθ - outerStep) :=
              mul_le_mul_of_nonneg_right hℱcard (by positivity)
          _ = (2 : ℝ) ^ Ψθ := by rw [← Real.rpow_add (by norm_num), add_sub_cancel]
  obtain ⟨𝒢, h𝒢e, h𝒢cov, h𝒢card⟩ := houter _ (⊤ : SimpleGraph (Fin n)) rfl
  refine ⟨𝒢, h𝒢card.trans ?_, h𝒢e, fun I hIfree ↦ h𝒢cov I le_top hIfree⟩
  split_ifs
  · rw [← Real.rpow_zero (2 : ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by positivity)
  · refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    have hnn : (0 : ℝ) ≤ ((#(⊤ : SimpleGraph (Fin n)).edgeFinset : ℝ) /
        (n : ℝ) ^ ((3 : ℝ) / 2)) ^ (-(1 : ℝ) / 8) := by positivity
    exact mul_le_mul_of_nonneg_right
      (le_trans (by nlinarith [show (0 : ℝ) < K₄ by positivity]) hc_δ) hn32_pos.le

end SparseC4Cover

/-! ### 4. Concrete Witnesses -/

section Witnesses

/-- Concrete witness: the complete graph $K_4$ on `Fin 4` has exactly `3` copies of $C_4$. -/
theorem card_edges_fourCycleHypergraph_top_fin_four :
    #(fourCycleHypergraph (⊤ : SimpleGraph (Fin 4))).edges = 3 := by
  have h8 := eight_mul_card_edges_fourCycleHypergraph (⊤ : SimpleGraph (Fin 4))
  have hsum : ∑ u : Fin 4, ∑ v ∈ univ.erase u,
      #((⊤ : SimpleGraph (Fin 4)).neighborFinset u ∩ (⊤ : SimpleGraph (Fin 4)).neighborFinset v) *
        (#((⊤ : SimpleGraph (Fin 4)).neighborFinset u ∩
          (⊤ : SimpleGraph (Fin 4)).neighborFinset v) - 1) = 24 := by decide
  omega

/-- Concrete witness: the edgeless graph on `Fin 4` has `0` copies of $C_4$. -/
theorem card_edges_fourCycleHypergraph_bot_fin_four :
    #(fourCycleHypergraph (⊥ : SimpleGraph (Fin 4))).edges = 0 := by
  rw [card_eq_zero]; ext E
  simp only [mem_edges_fourCycleHypergraph_iff, notMem_empty, iff_false]
  rintro ⟨A, B, hA, hB, _, hadj, _⟩
  obtain ⟨x, hx⟩ := card_pos.mp (by rw [hA]; decide : 0 < #A)
  obtain ⟨y, hy⟩ := card_pos.mp (by rw [hB]; decide : 0 < #B)
  exact hadj x hx y hy

end Witnesses

end SimpleGraph
