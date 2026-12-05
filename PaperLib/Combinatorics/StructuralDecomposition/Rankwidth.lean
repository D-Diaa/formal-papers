module

public import PaperLib.Combinatorics.StructuralDecomposition.Cograph
public import PaperLib.Combinatorics.StructuralDecomposition.RankLayout

/-!
# Rank-Width of Disjoint Sums, Cographs, and the Five-Cycle

Building on `PaperLib.Combinatorics.StructuralDecomposition.RankLayout` and
`PaperLib.Combinatorics.StructuralDecomposition.Cograph`, this module establishes the structural
gluing, cograph module-tree, and balanced tree-cut theorems for Oum and Seymour's rank-width under
standard Lean axioms:

1. **Tree bridging, edge-subdivision rerooting, and disjoint-sum rank-width
   (`thm:comb_sd_rankwidth_sum`)**:
   - Rerooting arbitrary subcubic rank layouts by subdividing a tree edge, bridging rooted rank
     layouts across `G ⊕g H`, and proving `hasRankwidthLe_sum_iff` and
     `(G ⊕g H).rankwidth = max G.rankwidth H.rankwidth`.
2. **Bounded rank-width of finite cographs (`thm:comb_sd_rankwidth_cograph`)**:
   - Constructing a rooted subcubic module-tree rank layout for every finite cograph via Seinsche's
     disconnectedness theorem (`IsCograph.not_connected_or_not_connected_compl`), yielding
     `IsCograph.hasRankwidthLe_one` and `IsCograph.rankwidth_le_one`.
3. **Balanced size-`2` cuts and exact rank-width of `cycleGraph 5`
   (`prop:comb_sd_rankwidth_size_two_cut`, `thm:comb_sd_rankwidth_cycle_five`)**:
   - Existence of a tree edge cutting off exactly `2` vertices in every rank layout on `4 ≤
     Nat.card V` (`IsRankLayout.exists_adj_ncard_preimage_treeEdgeSide_eq_two`), exact evaluation
     `(cycleGraph 5).rankwidth = 2` (`rankwidth_cycleGraph_five`), and `[Nontrivial]` separation
     witnesses across widths `0`, `1`, and `2` (`exists_nontrivial_hasRankwidthLe_and_not`).

## Main declarations

* `SimpleGraph.hasRankwidthLe_sum_iff`, `SimpleGraph.rankwidth_sum`
* `SimpleGraph.IsCograph.hasRankwidthLe_one`, `SimpleGraph.IsCograph.rankwidth_le_one`
* `SimpleGraph.IsRankLayout.exists_adj_ncard_preimage_treeEdgeSide_eq_two`,
  `SimpleGraph.rankwidth_cycleGraph_five`,
  `SimpleGraph.exists_nontrivial_hasRankwidthLe_and_not`

## Source correspondence

* `\label{thm:comb_sd_rankwidth_sum}` — `SimpleGraph.hasRankwidthLe_sum_iff`,
  `SimpleGraph.rankwidth_sum`.
* `\label{thm:comb_sd_rankwidth_cograph}` — `SimpleGraph.IsCograph.hasRankwidthLe_one`,
  `SimpleGraph.IsCograph.rankwidth_le_one`.
* `\label{prop:comb_sd_rankwidth_size_two_cut}` —
  `SimpleGraph.IsRankLayout.exists_adj_ncard_preimage_treeEdgeSide_eq_two`.
* `\label{thm:comb_sd_rankwidth_cycle_five}` — `SimpleGraph.rankwidth_cycleGraph_five`,
  `SimpleGraph.exists_nontrivial_hasRankwidthLe_and_not`.
-/

@[expose] public section

namespace SimpleGraph

open Walk

section DisjointSumRankwidth

variable {V W : Type*}

private lemma sum_reachable_inl_iff {I J : Type*} {G : SimpleGraph I} {H : SimpleGraph J}
    {a : I} {y : I ⊕ J} :
    (G ⊕g H).Reachable (.inl a) y ↔ ∃ b : I, y = .inl b ∧ G.Reachable a b := by
  refine ⟨fun ⟨p⟩ ↦ ?_, fun ⟨b, hb, hr⟩ ↦ hb ▸ hr.map Embedding.sumInl.toHom⟩
  have aux : ∀ {x z : I ⊕ J} (w : (G ⊕g H).Walk x z) (a' : I), x = .inl a' →
      ∃ b : I, z = .inl b ∧ G.Reachable a' b := by
    intro x z w; induction w with
    | nil => exact fun a' hx ↦ ⟨a', hx, .refl _⟩
    | @cons _ v _ hadj _ ih =>
      intro a' hx; subst hx; rcases v with c | c
      · obtain ⟨b, hb, hr⟩ := ih c rfl
        exact ⟨b, hb, (sum_adj_inl.mp hadj).reachable.trans hr⟩
      · exact (not_adj_sum_inl_inr a' c hadj).elim
  exact aux p a rfl

private lemma sym2_inl_eq_iff {α β : Type*} {a b c d : α} :
    s((Sum.inl a : α ⊕ β), Sum.inl b) = s(Sum.inl c, Sum.inl d) ↔ s(a, b) = s(c, d) := by
  simp only [Sym2.eq_iff, Sum.inl.injEq]

private lemma sym2_inr_eq_iff {α β : Type*} {a b c d : β} :
    s((Sum.inr a : α ⊕ β), Sum.inr b) = s(Sum.inr c, Sum.inr d) ↔ s(a, b) = s(c, d) := by
  simp only [Sym2.eq_iff, Sum.inr.injEq]

private lemma isBridge_sum_inl {I J : Type*} {G : SimpleGraph I} (H : SimpleGraph J)
    {a b : I} (hbr : G.IsBridge s(a, b)) : (G ⊕g H).IsBridge s(.inl a, .inl b) := by
  refine isBridge_iff.mpr fun hr ↦ ?_
  have hdel : (G ⊕g H).deleteEdges {s(.inl a, .inl b)} ≤ G.deleteEdges {s(a, b)} ⊕g H := by
    rintro (u | u) (v | v) h
    · obtain ⟨h1, h2⟩ := deleteEdges_adj.mp h
      exact sum_adj_inl.mpr (deleteEdges_adj.mpr ⟨sum_adj_inl.mp h1,
        fun heq ↦ h2 (Set.mem_singleton_iff.mpr (sym2_inl_eq_iff.mpr heq))⟩)
    · exact (not_adj_sum_inl_inr u v (deleteEdges_le _ h)).elim
    · exact (not_adj_sum_inl_inr v u (deleteEdges_le _ h).symm).elim
    · exact deleteEdges_le _ h
  obtain ⟨b', hb', hrG⟩ := sum_reachable_inl_iff.mp (hr.mono hdel)
  cases hb'; exact isBridge_iff.mp hbr hrG

private lemma isAcyclic_sum {I J : Type*} {G : SimpleGraph I} {H : SimpleGraph J}
    (hG : G.IsAcyclic) (hH : H.IsAcyclic) : (G ⊕g H).IsAcyclic := by
  refine isAcyclic_iff_forall_adj_isBridge.mpr ?_
  rintro (a | a) (b | b) hadj
  · exact isBridge_sum_inl H (isAcyclic_iff_forall_adj_isBridge.mp hG hadj)
  · exact (not_adj_sum_inl_inr a b hadj).elim
  · exact (not_adj_sum_inl_inr b a hadj.symm).elim
  · refine isBridge_iff.mpr fun ⟨p⟩ ↦ ?_
    have hr' : ((H ⊕g G).deleteEdges {s(.inl a, .inl b)}).Reachable (.inl a) (.inl b) := by
      refine ⟨p.map { toFun := Sum.swap, map_rel' := fun {x y} h ↦ ?_ }⟩
      obtain ⟨h1, h2⟩ := deleteEdges_adj.mp h
      refine deleteEdges_adj.mpr ⟨Iso.sumComm.map_adj_iff.mpr h1, fun heq ↦ h2 ?_⟩
      rw [Set.mem_singleton_iff] at heq ⊢
      rcases x with u | u <;> rcases y with v | v <;>
        simp only [Sum.swap_inl, Sum.swap_inr, Sym2.eq_iff, Sum.inl.injEq, Sum.inr.injEq,
          reduceCtorEq] at heq ⊢ <;> tauto
    exact isBridge_iff.mp (isBridge_sum_inl G (isAcyclic_iff_forall_adj_isBridge.mp hH hadj)) hr'

private lemma reachable_mem_of_closed {α : Type*} {G : SimpleGraph α} {S : Set α}
    (hclosed : ∀ ⦃x y : α⦄, x ∈ S → G.Adj x y → y ∈ S) {x y : α}
    (hx : x ∈ S) (hr : G.Reachable x y) : y ∈ S := by
  obtain ⟨w⟩ := hr
  induction w with
  | nil => exact hx
  | @cons _ _ _ huv _ ih => exact ih (hclosed hx huv)

private lemma not_edge_adj_inl {α β : Type*} {r₁ u v : α} {r₂ : β} :
    ¬ (edge (Sum.inl r₁ : α ⊕ β) (Sum.inr r₂)).Adj (.inl u) (.inl v) := by
  rw [edge_adj]; rintro ⟨⟨_, h⟩ | ⟨h, _⟩, _⟩ <;> cases h

private lemma not_edge_adj_inr {α β : Type*} {r₁ : α} {r₂ u v : β} :
    ¬ (edge (Sum.inl r₁ : α ⊕ β) (Sum.inr r₂)).Adj (.inr u) (.inr v) := by
  rw [edge_adj]; rintro ⟨⟨h, _⟩ | ⟨_, h⟩, _⟩ <;> cases h

private lemma edge_adj_inl_inr_iff {α β : Type*} {r₁ u : α} {r₂ v : β} :
    (edge (Sum.inl r₁ : α ⊕ β) (Sum.inr r₂)).Adj (.inl u) (.inr v) ↔ u = r₁ ∧ v = r₂ := by
  simp [edge_adj]

private lemma sym2_inl_ne_inl_inr {α β : Type*} (u v r₁ : α) (r₂ : β) :
    s((Sum.inl u : α ⊕ β), Sum.inl v) ≠ s(Sum.inl r₁, Sum.inr r₂) := by
  rw [ne_eq, Sym2.eq_iff]; rintro (⟨_, h⟩ | ⟨h, _⟩) <;> cases h

private def bridgeTrees {I J : Type*} (T₁ : SimpleGraph I) (T₂ : SimpleGraph J)
    (r₁ : I) (r₂ : J) : SimpleGraph (I ⊕ J) :=
  (T₁ ⊕g T₂) ⊔ edge (.inl r₁) (.inr r₂)

private lemma isTree_bridgeTrees {I J : Type*} {T₁ : SimpleGraph I} {T₂ : SimpleGraph J}
    (hT₁ : T₁.IsTree) (hT₂ : T₂.IsTree) (r₁ : I) (r₂ : J) :
    (bridgeTrees T₁ T₂ r₁ r₂).IsTree :=
  ⟨hT₁.connected.sum_sup_edge hT₂.connected,
    (isAcyclic_sum hT₁.isAcyclic hT₂.isAcyclic).sup_edge_of_not_reachable
      (not_reachable_sum_inl_inr r₁ r₂)⟩

private lemma neighborSet_bridgeTrees_inl {I J : Type*} (T₁ : SimpleGraph I) (T₂ : SimpleGraph J)
    (r₁ : I) (r₂ : J) (u : I) :
    (bridgeTrees T₁ T₂ r₁ r₂).neighborSet (.inl u) ⊆
      insert (.inr r₂) (Sum.inl '' T₁.neighborSet u) := by
  rintro (v | v) (hsum | hedge)
  · exact Set.mem_insert_of_mem _ ⟨v, sum_adj_inl.mp hsum, rfl⟩
  · exact (not_edge_adj_inl hedge).elim
  · exact (not_adj_sum_inl_inr u v hsum).elim
  · exact (edge_adj_inl_inr_iff.mp hedge).2 ▸ Set.mem_insert _ _

private lemma neighborSet_bridgeTrees_inl_of_ne {I J : Type*} (T₁ : SimpleGraph I)
    (T₂ : SimpleGraph J) {r₁ u : I} (r₂ : J) (hu : u ≠ r₁) :
    (bridgeTrees T₁ T₂ r₁ r₂).neighborSet (.inl u) = Sum.inl '' T₁.neighborSet u := by
  ext (v | v)
  · simp [bridgeTrees, not_edge_adj_inl]
  · simp [bridgeTrees, edge_adj_inl_inr_iff, hu]

private def bridgeTreesSwapIso {I J : Type*} (T₁ : SimpleGraph I) (T₂ : SimpleGraph J)
    (r₁ : I) (r₂ : J) : bridgeTrees T₂ T₁ r₂ r₁ ≃g bridgeTrees T₁ T₂ r₁ r₂ where
  toEquiv := Equiv.sumComm J I
  map_rel_iff' {x y} := by
    rcases x with u | u <;> rcases y with v | v <;>
      simp [bridgeTrees, edge_adj_inl_inr_iff, not_edge_adj_inl, not_edge_adj_inr, adj_comm,
        and_comm]

private lemma neighborSet_bridgeTrees_inr {I J : Type*} (T₁ : SimpleGraph I) (T₂ : SimpleGraph J)
    (r₁ : I) (r₂ : J) (v : J) :
    (bridgeTrees T₁ T₂ r₁ r₂).neighborSet (.inr v) ⊆
      insert (.inl r₁) (Sum.inr '' T₂.neighborSet v) := by
  rintro (u | u) (hsum | hedge)
  · exact (not_adj_sum_inl_inr u v hsum.symm).elim
  · exact (edge_adj_inl_inr_iff.mp hedge.symm).1 ▸ Set.mem_insert _ _
  · exact Set.mem_insert_of_mem _ ⟨u, sum_adj_inr.mp hsum, rfl⟩
  · exact (not_edge_adj_inr hedge).elim

private lemma neighborSet_bridgeTrees_inr_of_ne {I J : Type*} (T₁ : SimpleGraph I)
    (T₂ : SimpleGraph J) (r₁ : I) {r₂ v : J} (hv : v ≠ r₂) :
    (bridgeTrees T₁ T₂ r₁ r₂).neighborSet (.inr v) = Sum.inr '' T₂.neighborSet v := by
  ext (u | u)
  · simp [bridgeTrees, adj_comm, edge_adj_inl_inr_iff, hv]
  · simp [bridgeTrees, not_edge_adj_inr]

private lemma treeEdgeSide_bridgeTrees_bridge {I J : Type*} {T₁ : SimpleGraph I}
    (T₂ : SimpleGraph J) (hT₁ : T₁.Preconnected) (r₁ : I) (r₂ : J) :
    (bridgeTrees T₁ T₂ r₁ r₂).treeEdgeSide (.inl r₁) (.inr r₂) = Set.range Sum.inl := by
  ext x; refine ⟨fun hx ↦ reachable_mem_of_closed ?_ ⟨r₁, rfl⟩ hx, fun ⟨u, hux⟩ ↦ ?_⟩
  · rintro _ (v | v) ⟨u, rfl⟩ hadj
    · exact ⟨v, rfl⟩
    · obtain ⟨hsum | hedge, h2⟩ := deleteEdges_adj.mp hadj
      · exact (not_adj_sum_inl_inr u v hsum).elim
      · obtain ⟨rfl, rfl⟩ := edge_adj_inl_inr_iff.mp hedge
        exact (h2 rfl).elim
  · subst hux; exact (hT₁ r₁ u).map ⟨Sum.inl, fun hab ↦ deleteEdges_adj.mpr
      ⟨Or.inl (sum_adj_inl.mpr hab), sym2_inl_ne_inl_inr _ _ r₁ r₂⟩⟩

private lemma treeEdgeSide_bridgeTrees_inl_of_notMem {I J : Type*} {T₁ : SimpleGraph I}
    (T₂ : SimpleGraph J) (r₁ : I) (r₂ : J) {s t : I} (hr₁ : r₁ ∉ T₁.treeEdgeSide s t) :
    (bridgeTrees T₁ T₂ r₁ r₂).treeEdgeSide (.inl s) (.inl t) =
      Sum.inl '' T₁.treeEdgeSide s t := by
  ext x; refine ⟨fun hx ↦ reachable_mem_of_closed ?_ ⟨s, .refl s, rfl⟩ hx, ?_⟩
  · rintro _ (v | v) ⟨u, hu, rfl⟩ hadj
    · obtain ⟨hsum | hedge, h2⟩ := deleteEdges_adj.mp hadj
      · exact ⟨v, hu.trans (deleteEdges_adj.mpr ⟨sum_adj_inl.mp hsum,
          fun heq ↦ h2 (Set.mem_singleton_iff.mpr (sym2_inl_eq_iff.mpr heq))⟩).reachable, rfl⟩
      · exact (not_edge_adj_inl hedge).elim
    · obtain ⟨hsum | hedge, _⟩ := deleteEdges_adj.mp hadj
      · exact (not_adj_sum_inl_inr u v hsum).elim
      · exact (hr₁ ((edge_adj_inl_inr_iff.mp hedge).1 ▸ hu)).elim
  · rintro ⟨u, hu, rfl⟩
    exact hu.map ⟨Sum.inl, fun hab ↦ deleteEdges_adj.mpr
      ⟨Or.inl (sum_adj_inl.mpr (deleteEdges_adj.mp hab).1), fun heq ↦
        (deleteEdges_adj.mp hab).2 (Set.mem_singleton_iff.mpr
          (sym2_inl_eq_iff.mp (Set.mem_singleton_iff.mp heq)))⟩⟩

private lemma treeEdgeSide_bridgeTrees_inr_of_notMem {I J : Type*} (T₁ : SimpleGraph I)
    {T₂ : SimpleGraph J} (r₁ : I) (r₂ : J) {s t : J} (hr₂ : r₂ ∉ T₂.treeEdgeSide s t) :
    (bridgeTrees T₁ T₂ r₁ r₂).treeEdgeSide (.inr s) (.inr t) =
      Sum.inr '' T₂.treeEdgeSide s t := by
  have heq := (bridgeTreesSwapIso T₁ T₂ r₁ r₂).treeEdgeSide_eq (.inl s) (.inl t)
  rw [show bridgeTreesSwapIso T₁ T₂ r₁ r₂ (.inl s) = .inr s from rfl,
    show bridgeTreesSwapIso T₁ T₂ r₁ r₂ (.inl t) = .inr t from rfl,
    treeEdgeSide_bridgeTrees_inl_of_notMem T₁ r₂ r₁ hr₂, ← Set.image_comp] at heq
  exact heq

private def subdivideEdge {I : Type*} (T : SimpleGraph I) (a b : I) : SimpleGraph (I ⊕ Unit) :=
  (T.deleteEdges {s(a, b)} ⊕g (⊥ : SimpleGraph Unit)) ⊔
    edge (.inl a) (.inr ()) ⊔ edge (.inl b) (.inr ())

private lemma isTree_subdivideEdge {I : Type*} {T : SimpleGraph I} (hT : T.IsTree)
    {a b : I} (hadj : T.Adj a b) : (subdivideEdge T a b).IsTree := by
  let G₀ : SimpleGraph (I ⊕ Unit) := T.deleteEdges {s(a, b)} ⊕g (⊥ : SimpleGraph Unit)
  let G₁ : SimpleGraph (I ⊕ Unit) := G₀ ⊔ edge (.inl a) (.inr ())
  have hacyc₀ : G₀.IsAcyclic := isAcyclic_sum (hT.isAcyclic.anti (deleteEdges_le _)) isAcyclic_bot
  have hacyc₁ : G₁.IsAcyclic := hacyc₀.sup_edge_of_not_reachable (not_reachable_sum_inl_inr a ())
  have hnr₁ : ¬ G₁.Reachable (.inl b) (.inr ()) := by
    intro hr; obtain ⟨p, hp⟩ := hr.symm.exists_isPath
    have hnnil : ¬ p.Nil := Walk.not_nil_of_ne Sum.inr_ne_inl
    let z : I ⊕ Unit := p.snd
    have hadj_first : G₁.Adj (.inr ()) z := p.adj_snd hnnil
    have hza : z = .inl a := by
      rcases hadj_first with h0 | hedge
      · rcases z with u | u
        · exact (not_adj_sum_inl_inr u () h0.symm).elim
        · exact (sum_adj_inr.mp h0).elim
      · rcases z with u | u
        · exact congrArg Sum.inl (edge_adj_inl_inr_iff.mp hedge.symm).1
        · exact (not_edge_adj_inr hedge).elim
    let q : G₁.Walk z (.inl b) := p.tail
    have hp_eq : p = Walk.cons hadj_first q := (p.cons_tail_eq hnnil).symm
    have hnot : (Sum.inr () : I ⊕ Unit) ∉ q.support :=
      (cons_isPath_iff hadj_first q).mp (hp_eq ▸ hp) |>.2
    have hq₀ : ∀ e ∈ q.edges, e ∈ G₀.edgeSet := by
      intro e he; induction e using Sym2.ind with | _ x y =>
        refine (q.edges_subset_edgeSet he : G₁.Adj x y).elim id fun hedge ↦ False.elim ?_
        rcases ((edge_adj _ _ _ _).mp hedge).1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hnot (q.snd_mem_support_of_mem_edges he)
        · exact hnot (q.fst_mem_support_of_mem_edges he)
    have hr₀ : G₀.Reachable (.inl a) (.inl b) := hza ▸ ⟨q.transfer G₀ hq₀⟩
    obtain ⟨b', hb', hrT⟩ := sum_reachable_inl_iff.mp hr₀
    cases hb'
    exact isBridge_iff.mp (isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic hadj) hrT
  refine ⟨?_, hacyc₁.sup_edge_of_not_reachable hnr₁⟩
  have hadj_a : (subdivideEdge T a b).Adj (.inl a) (.inr ()) :=
    Or.inl (Or.inr (edge_adj_inl_inr_iff.mpr ⟨rfl, rfl⟩))
  have hadj_b : (subdivideEdge T a b).Adj (.inl b) (.inr ()) :=
    Or.inr (edge_adj_inl_inr_iff.mpr ⟨rfl, rfl⟩)
  have hreach_T :
      ∀ u v : I, T.Reachable u v → (subdivideEdge T a b).Reachable (.inl u) (.inl v) := by
    intro u v ⟨w⟩; induction w with
    | nil => exact .refl _
    | @cons u x _ hux _ ih =>
      refine Reachable.trans ?_ ih
      by_cases heq : s(u, x) = s(a, b)
      · rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hadj_a.reachable.trans hadj_b.symm.reachable
        · exact hadj_b.reachable.trans hadj_a.symm.reachable
      · have hstep : (subdivideEdge T a b).Adj (.inl u) (.inl x) :=
          Or.inl (Or.inl (sum_adj_inl.mpr (deleteEdges_adj.mpr ⟨hux, heq⟩)))
        exact hstep.reachable
  have hroot : ∀ x : I ⊕ Unit, (subdivideEdge T a b).Reachable (.inr ()) x
    | .inl u => hadj_a.symm.reachable.trans (hreach_T a u (hT.connected a u))
    | .inr () => .refl _
  exact (connected_iff _).mpr ⟨fun x y ↦ (hroot x).symm.trans (hroot y), ⟨.inr ()⟩⟩

private lemma ncard_neighborSet_subdivideEdge_inr {I : Type*} [Finite I] (T : SimpleGraph I)
    (a b : I) : ((subdivideEdge T a b).neighborSet (.inr ())).ncard ≤ 2 := by
  refine (Set.ncard_le_ncard (t := {.inl a, .inl b}) ?_).trans
    ((Set.ncard_insert_le _ _).trans (by rw [Set.ncard_singleton]))
  rintro (u | ⟨⟩) ((h0 | ha) | hb)
  · exact (not_adj_sum_inl_inr u () h0.symm).elim
  · exact (edge_adj_inl_inr_iff.mp ha.symm).1 ▸ Set.mem_insert _ _
  · exact (edge_adj_inl_inr_iff.mp hb.symm).1 ▸ Set.mem_insert_of_mem _ rfl
  · exact (sum_adj_inr.mp h0).elim
  · exact (not_edge_adj_inr ha).elim
  · exact (not_edge_adj_inr hb).elim

private lemma ncard_neighborSet_subdivideEdge_inl_le {I : Type*} [Finite I]
    {T : SimpleGraph I} {a b : I} (hadj : T.Adj a b) (u : I) :
    ((subdivideEdge T a b).neighborSet (.inl u)).ncard ≤ (T.neighborSet u).ncard := by
  have endpoint_case : ∀ {p q : I}, T.Adj p q →
      (∀ x y, (subdivideEdge T a b).Adj x y ↔ (subdivideEdge T p q).Adj x y) →
      ((subdivideEdge T a b).neighborSet (.inl p)).ncard ≤ (T.neighborSet p).ncard := by
    intro p q hpq hiff
    have hsub : (subdivideEdge T a b).neighborSet (.inl p) ⊆
        insert (.inr ()) (Sum.inl '' (T.neighborSet p \ {q})) := by
      rintro (v | ⟨⟩) hv
      · rcases (hiff _ _).mp hv with (h0 | hp) | hq
        · obtain ⟨hT, hne⟩ := deleteEdges_adj.mp (sum_adj_inl.mp h0)
          exact Set.mem_insert_of_mem _ ⟨v, ⟨hT, fun hvq ↦ hne (hvq ▸ rfl)⟩, rfl⟩
        · exact (not_edge_adj_inl hp).elim
        · exact (not_edge_adj_inl hq).elim
      · exact Set.mem_insert _ _
    have h1 := Set.ncard_le_ncard hsub
    have h2 := Set.ncard_insert_le (Sum.inr () : I ⊕ Unit) (Sum.inl '' (T.neighborSet p \ {q}))
    rw [Set.ncard_image_of_injective _ Sum.inl_injective] at h2
    have h3 := Set.ncard_sdiff_singleton_add_one (s := T.neighborSet p) hpq
    omega
  by_cases hua : u = a
  · subst hua; exact endpoint_case hadj (fun _ _ ↦ Iff.rfl)
  · by_cases hub : u = b
    · subst hub
      refine endpoint_case hadj.symm fun x y ↦ ?_
      simp only [subdivideEdge, sup_adj, Sym2.eq_swap (a := a) (b := u)]; tauto
    · have hsub : (subdivideEdge T a b).neighborSet (.inl u) ⊆ Sum.inl '' T.neighborSet u := by
        rintro (v | ⟨⟩) ((h0 | ha) | hb)
        · exact ⟨v, (deleteEdges_adj.mp (sum_adj_inl.mp h0)).1, rfl⟩
        · exact (not_edge_adj_inl ha).elim
        · exact (not_edge_adj_inl hb).elim
        · exact (not_adj_sum_inl_inr u () h0).elim
        · exact (hua (edge_adj_inl_inr_iff.mp ha).1).elim
        · exact (hub (edge_adj_inl_inr_iff.mp hb).1).elim
      exact (Set.ncard_le_ncard hsub).trans_eq (Set.ncard_image_of_injective _ Sum.inl_injective)

private lemma treeEdgeSide_subdivideEdge_left {I : Type*} {T : SimpleGraph I}
    (hT : T.IsTree) {a b : I} (hadj : T.Adj a b) :
    (subdivideEdge T a b).treeEdgeSide (.inl a) (.inr ()) =
      Sum.inl '' T.treeEdgeSide a b := by
  ext x; refine ⟨fun hx ↦ reachable_mem_of_closed ?_ ⟨a, .refl a, rfl⟩ hx, ?_⟩
  · rintro _ (v | ⟨⟩) ⟨u, hu, rfl⟩ hadj_step
    · obtain ⟨(hsum | ha) | hb, _⟩ := deleteEdges_adj.mp hadj_step
      · exact ⟨v, hu.trans (sum_adj_inl.mp hsum).reachable, rfl⟩
      · exact (not_edge_adj_inl ha).elim
      · exact (not_edge_adj_inl hb).elim
    · obtain ⟨(hsum | ha) | hb, h2⟩ := deleteEdges_adj.mp hadj_step
      · exact (not_adj_sum_inl_inr u () hsum).elim
      · exact (h2 ((edge_adj_inl_inr_iff.mp ha).1 ▸ rfl)).elim
      · exact (hT.notMem_treeEdgeSide hadj ((edge_adj_inl_inr_iff.mp hb).1 ▸ hu)).elim
  · rintro ⟨u, hu, rfl⟩
    exact hu.map ⟨Sum.inl, fun hpq ↦ deleteEdges_adj.mpr
      ⟨Or.inl (Or.inl (sum_adj_inl.mpr hpq)), sym2_inl_ne_inl_inr _ _ a ()⟩⟩

private lemma treeEdgeSide_subdivideEdge_right {I : Type*} {T : SimpleGraph I}
    (hT : T.IsTree) {a b : I} (hadj : T.Adj a b) :
    (subdivideEdge T a b).treeEdgeSide (.inl b) (.inr ()) =
      Sum.inl '' T.treeEdgeSide b a := by
  have heq : subdivideEdge T a b = subdivideEdge T b a := by
    ext x y; simp only [subdivideEdge, sup_adj, Sym2.eq_swap (a := a) (b := b)]; tauto
  rw [heq]; exact treeEdgeSide_subdivideEdge_left hT hadj.symm

private lemma treeEdgeSide_subdivideEdge_inl_of_notMem {I : Type*} {T : SimpleGraph I}
    {a b s t : I} (ha_not : a ∉ T.treeEdgeSide s t) (hb_not : b ∉ T.treeEdgeSide s t) :
    (subdivideEdge T a b).treeEdgeSide (.inl s) (.inl t) =
      Sum.inl '' T.treeEdgeSide s t := by
  ext x; refine ⟨fun hx ↦ reachable_mem_of_closed ?_ ⟨s, .refl s, rfl⟩ hx, ?_⟩
  · rintro _ (v | ⟨⟩) ⟨u, hu, rfl⟩ hadj
    · obtain ⟨(hsum | ha) | hb, h2⟩ := deleteEdges_adj.mp hadj
      · exact ⟨v, hu.trans (deleteEdges_adj.mpr ⟨(deleteEdges_adj.mp (sum_adj_inl.mp hsum)).1,
          fun heq ↦ h2 (Set.mem_singleton_iff.mpr (sym2_inl_eq_iff.mpr heq))⟩).reachable, rfl⟩
      · exact (not_edge_adj_inl ha).elim
      · exact (not_edge_adj_inl hb).elim
    · obtain ⟨(hsum | ha) | hb, _⟩ := deleteEdges_adj.mp hadj
      · exact (not_adj_sum_inl_inr u () hsum).elim
      · exact (ha_not ((edge_adj_inl_inr_iff.mp ha).1 ▸ hu)).elim
      · exact (hb_not ((edge_adj_inl_inr_iff.mp hb).1 ▸ hu)).elim
  · rintro ⟨u, hu, rfl⟩; obtain ⟨p⟩ := hu
    have hnot_ab : ∀ e ∈ p.edges, e ≠ s(a, b) := fun e he heq ↦
      ha_not (Walk.reachable_of_mem_support p.start_mem_support
        (p.fst_mem_support_of_mem_edges (heq ▸ he)))
    have aux : ∀ {x y : I} (w : (T.deleteEdges {s(s, t)}).Walk x y),
        (∀ e ∈ w.edges, e ≠ s(a, b)) →
        ((subdivideEdge T a b).deleteEdges {s(.inl s, .inl t)}).Reachable (.inl x) (.inl y) := by
      intro x y w hw; induction w with
      | nil => exact .refl _
      | @cons x z _ hxz _ ih =>
        refine Reachable.trans ?_ (ih fun e he ↦ hw e (List.mem_cons_of_mem _ he))
        obtain ⟨hT_xz, hne_st⟩ := deleteEdges_adj.mp hxz
        have hsub_adj : (subdivideEdge T a b).Adj (.inl x) (.inl z) :=
          Or.inl (Or.inl (sum_adj_inl.mpr (deleteEdges_adj.mpr ⟨hT_xz, hw s(x, z) (by simp)⟩)))
        exact (deleteEdges_adj.mpr ⟨hsub_adj, fun heq ↦ hne_st (Set.mem_singleton_iff.mpr
          (sym2_inl_eq_iff.mp (Set.mem_singleton_iff.mp heq)))⟩).reachable
    exact aux p hnot_ab

/-- Unified edge-subdivision rerooting lemma: subdividing `{a, b}` in a rank layout `(T, lam)`
creates a degree-`2` root `r` such that every subtree away from `r` has `lam`-preimage equal to
an original edge-cut `lam ⁻¹' T.treeEdgeSide s₀ t₀` of `T`, where either `(s₀, t₀)` is `(a, b)`
or `(b, a)`, or `a, b ∉ T.treeEdgeSide s₀ t₀`. -/
private lemma reroot_rankLayout_by_subdivide {U I : Type*} [Finite I]
    {T : SimpleGraph I} {lam : U → I} (hL : IsRankLayout T lam)
    {a b : I} (hadj₀ : T.Adj a b) :
    ∃ (m : ℕ) (T' : SimpleGraph (Fin m)) (r : Fin m) (lam' : U → Fin m),
      IsRankLayout T' lam' ∧ (T'.neighborSet r).ncard ≤ 2 ∧ (∀ u, lam' u ≠ r) ∧
      ∀ ⦃s t : Fin m⦄, T'.Adj s t → r ∉ T'.treeEdgeSide s t →
        (lam' ⁻¹' T'.treeEdgeSide s t = lam ⁻¹' T.treeEdgeSide a b) ∨
        (lam' ⁻¹' T'.treeEdgeSide s t = lam ⁻¹' T.treeEdgeSide b a) ∨
        (∃ s₀ t₀ : I, T.Adj s₀ t₀ ∧ a ∉ T.treeEdgeSide s₀ t₀ ∧ b ∉ T.treeEdgeSide s₀ t₀ ∧
          lam' ⁻¹' T'.treeEdgeSide s t = lam ⁻¹' T.treeEdgeSide s₀ t₀) := by
  let _ : Fintype I := Fintype.ofFinite I
  let S := subdivideEdge T a b
  let lamS : U → I ⊕ Unit := Sum.inl ∘ lam
  have hLS : IsRankLayout S lamS := by
    refine ⟨⟨inferInstance, isTree_subdivideEdge hL.1.2.1 hadj₀, ?_⟩,
      Sum.inl_injective.comp hL.2.1,
      fun u ↦ (ncard_neighborSet_subdivideEdge_inl_le hadj₀ (lam u)).trans (hL.2.2 u)⟩
    rintro (x | ⟨⟩)
    · exact (ncard_neighborSet_subdivideEdge_inl_le hadj₀ x).trans (hL.1.2.2 x)
    · exact (ncard_neighborSet_subdivideEdge_inr T a b).trans (by omega)
  let iso := Iso.map (Fintype.equivFin (I ⊕ Unit)) S
  refine ⟨Fintype.card (I ⊕ Unit), _, iso (.inr ()), iso ∘ lamS, iso.isRankLayout_comp hLS, ?_,
    fun _ ↦ iso.injective.ne Sum.inl_ne_inr, fun s t hadj hr ↦ ?_⟩
  · have hnb : (S.map (Fintype.equivFin (I ⊕ Unit))).neighborSet (iso (.inr ())) =
        iso '' S.neighborSet (.inr ()) := by
      ext y
      refine ⟨fun h ↦ ⟨iso.symm y,
          iso.map_adj_iff.mp (by simpa [iso.apply_symm_apply] using h), iso.apply_symm_apply y⟩,
        ?_⟩
      rintro ⟨_, hz, rfl⟩; exact iso.map_adj_iff.mpr hz
    rw [hnb, Set.ncard_image_of_injective _ iso.injective]
    exact ncard_neighborSet_subdivideEdge_inr T a b
  · obtain ⟨x, rfl⟩ := iso.surjective s; obtain ⟨y, rfl⟩ := iso.surjective t
    have hadj' : S.Adj x y := iso.map_adj_iff.mp hadj
    have hr' : (Sum.inr () : I ⊕ Unit) ∉ S.treeEdgeSide x y :=
      fun hmem ↦ hr (iso.treeEdgeSide_eq x y ▸ ⟨.inr (), hmem, rfl⟩)
    have hpre_eq : (iso ∘ lamS) ⁻¹' (S.map (Fintype.equivFin (I ⊕ Unit))).treeEdgeSide
        (iso x) (iso y) = lamS ⁻¹' S.treeEdgeSide x y := by
      rw [iso.treeEdgeSide_eq, Set.preimage_comp, Set.preimage_image_eq _ iso.injective]
    rw [hpre_eq]
    rcases x with sx | ⟨⟩
    · rcases y with sy | ⟨⟩
      · have hadj_del : (T.deleteEdges {s(a, b)}).Adj sx sy := by
          rcases hadj' with (hsum | ha) | hb
          · exact sum_adj_inl.mp hsum
          · exact (not_edge_adj_inl ha).elim
          · exact (not_edge_adj_inl hb).elim
        have hadj_pa : (S.deleteEdges {s(.inl sx, .inl sy)}).Adj (.inl a) (.inr ()) :=
          deleteEdges_adj.mpr ⟨Or.inl (Or.inr (edge_adj_inl_inr_iff.mpr ⟨rfl, rfl⟩)),
            fun h ↦ sym2_inl_ne_inl_inr sx sy a () (Set.mem_singleton_iff.mp h).symm⟩
        have hadj_pb : (S.deleteEdges {s(.inl sx, .inl sy)}).Adj (.inl b) (.inr ()) :=
          deleteEdges_adj.mpr ⟨Or.inr (edge_adj_inl_inr_iff.mpr ⟨rfl, rfl⟩),
            fun h ↦ sym2_inl_ne_inl_inr sx sy b () (Set.mem_singleton_iff.mp h).symm⟩
        have ha_not : a ∉ T.treeEdgeSide sx sy := by
          intro ⟨p⟩; apply hr'
          have hwalk : ∀ {p₁ p₂ : I} (w : (T.deleteEdges {s(sx, sy)}).Walk p₁ p₂),
              (S.deleteEdges {s(.inl sx, .inl sy)}).Reachable (.inl p₁) (.inl p₂) := by
            intro p₁ p₂ w; induction w with
            | nil => exact .refl _
            | @cons p₁ p_mid _ hp_adj _ ih =>
              refine Reachable.trans ?_ ih
              obtain ⟨hT_step, hne_sxsy⟩ := deleteEdges_adj.mp hp_adj
              by_cases hab_eq : s(p₁, p_mid) = s(a, b)
              · rcases Sym2.eq_iff.mp hab_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · exact hadj_pa.reachable.trans hadj_pb.symm.reachable
                · exact hadj_pb.reachable.trans hadj_pa.symm.reachable
              · have hstep : S.Adj (.inl p₁) (.inl p_mid) :=
                  Or.inl (Or.inl (sum_adj_inl.mpr (deleteEdges_adj.mpr ⟨hT_step, hab_eq⟩)))
                exact (deleteEdges_adj.mpr ⟨hstep, fun h ↦ hne_sxsy (Set.mem_singleton_iff.mpr
                  (sym2_inl_eq_iff.mp (Set.mem_singleton_iff.mp h)))⟩).reachable
          exact (hwalk p).trans hadj_pa.reachable
        have hb_not : b ∉ T.treeEdgeSide sx sy := fun hb_in ↦
          ha_not (hb_in.trans (deleteEdges_adj.mpr ⟨hadj₀.symm, fun h ↦
            (deleteEdges_adj.mp hadj_del).2
              (Set.mem_singleton_iff.mpr ((Set.mem_singleton_iff.mp h).symm.trans Sym2.eq_swap))⟩
            |>.reachable))
        refine Or.inr (Or.inr ⟨sx, sy, (deleteEdges_adj.mp hadj_del).1, ha_not, hb_not, ?_⟩)
        rw [show S = subdivideEdge T a b from rfl,
          treeEdgeSide_subdivideEdge_inl_of_notMem ha_not hb_not,
          show lamS = Sum.inl ∘ lam from rfl, Set.preimage_comp,
          Set.preimage_image_eq _ Sum.inl_injective]
      · rcases hadj' with (hsum | ha) | hb
        · exact (not_adj_sum_inl_inr sx () hsum).elim
        · obtain ⟨rfl, _⟩ := edge_adj_inl_inr_iff.mp ha
          refine Or.inl ?_
          rw [show S = subdivideEdge T sx b from rfl,
            treeEdgeSide_subdivideEdge_left hL.1.2.1 hadj₀,
            show lamS = Sum.inl ∘ lam from rfl, Set.preimage_comp,
            Set.preimage_image_eq _ Sum.inl_injective]
        · obtain ⟨rfl, _⟩ := edge_adj_inl_inr_iff.mp hb
          refine Or.inr (Or.inl ?_)
          rw [show S = subdivideEdge T a sx from rfl,
            treeEdgeSide_subdivideEdge_right hL.1.2.1 hadj₀,
            show lamS = Sum.inl ∘ lam from rfl, Set.preimage_comp,
            Set.preimage_image_eq _ Sum.inl_injective]
    · exact (hr' (self_mem_treeEdgeSide S (.inr ()) y)).elim

private lemma subsingleton_two_layout [Subsingleton V] :
    IsRankLayout (pathGraph 2) (fun _ : V ↦ (0 : Fin 2)) ∧
      ((pathGraph 2).neighborSet 1).ncard ≤ 2 := by
  refine ⟨⟨⟨inferInstance, isTree_pathGraph_add_one 1, fun _ ↦
      (Set.ncard_le_ncard (Set.subset_univ _)).trans (by simp)⟩,
    fun u v _ ↦ Subsingleton.elim u v, fun _ ↦ ?_⟩, ?_⟩
  · have heq : (pathGraph 2).neighborSet 0 = {1} := by ext j; fin_cases j <;> decide
    rw [heq, Set.ncard_singleton]
  · have heq : (pathGraph 2).neighborSet 1 = {0} := by ext j; fin_cases j <;> decide
    rw [heq, Set.ncard_singleton]; omega

private lemma exists_rooted_rankLayout [Finite V] {G : SimpleGraph V} {k : ℕ}
    (hG : G.HasRankwidthLe k) :
    ∃ (m : ℕ) (T : SimpleGraph (Fin m)) (r : Fin m) (lam : V → Fin m),
      IsRankLayout T lam ∧ (T.neighborSet r).ncard ≤ 2 ∧ (∀ v, lam v ≠ r) ∧
      ∀ ⦃s t : Fin m⦄, T.Adj s t → r ∉ T.treeEdgeSide s t →
        G.cutRank (lam ⁻¹' T.treeEdgeSide s t) ≤ k := by
  have sub_case : Subsingleton V →
      ∃ (m : ℕ) (T : SimpleGraph (Fin m)) (r : Fin m) (lam : V → Fin m),
        IsRankLayout T lam ∧ (T.neighborSet r).ncard ≤ 2 ∧ (∀ v, lam v ≠ r) ∧
        ∀ ⦃s t : Fin m⦄, T.Adj s t → r ∉ T.treeEdgeSide s t →
          G.cutRank (lam ⁻¹' T.treeEdgeSide s t) ≤ k := fun hsub ↦ by
    have : Subsingleton V := hsub
    have hbot : G = ⊥ := by
      ext u v; exact iff_of_false (fun h ↦ h.ne (Subsingleton.elim u v)) (by simp)
    subst hbot
    exact ⟨2, pathGraph 2, 1, fun _ ↦ 0, (subsingleton_two_layout (V := V)).1,
      (subsingleton_two_layout (V := V)).2,
      fun _ ↦ zero_ne_one, fun _ _ _ _ ↦
        ((cutRank_eq_zero_iff.mpr fun _ _ _ _ h ↦ h).le).trans (Nat.zero_le k)⟩
  rcases hG with hsub | ⟨m, T, lam, hL, hcut⟩
  · exact sub_case hsub
  · by_cases hnt : Nontrivial V
    · obtain ⟨u₀, v₀, huv₀⟩ := exists_pair_ne V
      have : Nontrivial (Fin m) := ⟨lam u₀, lam v₀, hL.2.1.ne huv₀⟩
      obtain ⟨b₀, hadj₀⟩ := hL.1.2.1.1.preconnected.exists_adj_of_nontrivial (lam u₀)
      obtain ⟨m', T', r, lam', hL', hdeg, hne, horig⟩ := reroot_rankLayout_by_subdivide hL hadj₀
      refine ⟨m', T', r, lam', hL', hdeg, hne, fun s t hadj hr ↦ ?_⟩
      rcases horig hadj hr with heq | heq | ⟨s₀, t₀, hadj_orig, _, _, heq⟩
      · exact heq ▸ hcut hadj₀
      · exact heq ▸ hcut hadj₀.symm
      · exact heq ▸ hcut hadj_orig
    · exact sub_case (not_nontrivial_iff_subsingleton.mp hnt)

private lemma isRankLayout_bridgeTrees {I J : Type*} [Finite I] [Finite J] {T₁ : SimpleGraph I}
    {T₂ : SimpleGraph J} {r₁ : I} {r₂ : J} {lam₁ : V → I} {lam₂ : W → J}
    (hL₁ : IsRankLayout T₁ lam₁) (hL₂ : IsRankLayout T₂ lam₂)
    (hdeg₁ : (T₁.neighborSet r₁).ncard ≤ 2) (hdeg₂ : (T₂.neighborSet r₂).ncard ≤ 2)
    (hne₁ : ∀ v, lam₁ v ≠ r₁) (hne₂ : ∀ w, lam₂ w ≠ r₂) :
    IsRankLayout (bridgeTrees T₁ T₂ r₁ r₂) (Sum.map lam₁ lam₂) := by
  refine ⟨⟨inferInstance, isTree_bridgeTrees hL₁.1.2.1 hL₂.1.2.1 r₁ r₂, ?_⟩,
    hL₁.2.1.sumMap hL₂.2.1, ?_⟩
  · rintro (u | v)
    · by_cases h : u = r₁
      · subst h; refine (Set.ncard_le_ncard (neighborSet_bridgeTrees_inl T₁ T₂ u r₂ u)).trans
          ((Set.ncard_insert_le _ _).trans ?_)
        rw [Set.ncard_image_of_injective _ Sum.inl_injective]; omega
      · rw [neighborSet_bridgeTrees_inl_of_ne T₁ T₂ r₂ h,
          Set.ncard_image_of_injective _ Sum.inl_injective]; exact hL₁.1.2.2 u
    · by_cases h : v = r₂
      · subst h; refine (Set.ncard_le_ncard (neighborSet_bridgeTrees_inr T₁ T₂ r₁ v v)).trans
          ((Set.ncard_insert_le _ _).trans ?_)
        rw [Set.ncard_image_of_injective _ Sum.inr_injective]; omega
      · rw [neighborSet_bridgeTrees_inr_of_ne T₁ T₂ r₁ h,
          Set.ncard_image_of_injective _ Sum.inr_injective]; exact hL₂.1.2.2 v
  · rintro (v | w) <;> dsimp only [Sum.map_inl, Sum.map_inr]
    · rw [neighborSet_bridgeTrees_inl_of_ne T₁ T₂ r₂ (hne₁ v),
        Set.ncard_image_of_injective _ Sum.inl_injective]; exact hL₁.2.2 v
    · rw [neighborSet_bridgeTrees_inr_of_ne T₁ T₂ r₁ (hne₂ w),
        Set.ncard_image_of_injective _ Sum.inr_injective]; exact hL₂.2.2 w

private lemma bridgeTrees_edge_cut_cases {I J : Type*} {T₁ : SimpleGraph I} {T₂ : SimpleGraph J}
    {r₁ : I} {r₂ : J} (hT₁ : T₁.IsTree) (hT₂ : T₂.IsTree) (lam₁ : V → I) (lam₂ : W → J)
    {x y : I ⊕ J} (hadj : (bridgeTrees T₁ T₂ r₁ r₂).Adj x y) :
    let S := Sum.map lam₁ lam₂ ⁻¹' (bridgeTrees T₁ T₂ r₁ r₂).treeEdgeSide x y
    S = Set.range Sum.inl ∨ S = Set.range Sum.inr ∨
      (∃ u v, T₁.Adj u v ∧ r₁ ∉ T₁.treeEdgeSide u v ∧
        (S = Sum.inl '' (lam₁ ⁻¹' T₁.treeEdgeSide u v) ∨
         Sᶜ = Sum.inl '' (lam₁ ⁻¹' T₁.treeEdgeSide u v))) ∨
      (∃ u v, T₂.Adj u v ∧ r₂ ∉ T₂.treeEdgeSide u v ∧
        (S = Sum.inr '' (lam₂ ⁻¹' T₂.treeEdgeSide u v) ∨
         Sᶜ = Sum.inr '' (lam₂ ⁻¹' T₂.treeEdgeSide u v))) := by
  have hTB : (bridgeTrees T₁ T₂ r₁ r₂).IsTree := isTree_bridgeTrees hT₁ hT₂ r₁ r₂
  have hcompl : ∀ a b, (bridgeTrees T₁ T₂ r₁ r₂).Adj a b →
      ((Sum.map lam₁ lam₂) ⁻¹' (bridgeTrees T₁ T₂ r₁ r₂).treeEdgeSide a b)ᶜ =
        (Sum.map lam₁ lam₂) ⁻¹' (bridgeTrees T₁ T₂ r₁ r₂).treeEdgeSide b a :=
    fun a b hab ↦ by rw [← Set.preimage_compl, hTB.compl_treeEdgeSide hab]
  rcases x with u₁ | u₂ <;> rcases y with v₁ | v₂
  · have hadj₁ : T₁.Adj u₁ v₁ :=
      hadj.elim sum_adj_inl.mp fun h ↦ (not_edge_adj_inl h).elim
    rcases hT₁.mem_treeEdgeSide_or hadj₁ r₁ with hr_in | hr_out
    · have hr_not : r₁ ∉ T₁.treeEdgeSide v₁ u₁ :=
        Set.disjoint_left.mp (hT₁.disjoint_treeEdgeSide hadj₁) hr_in
      refine Or.inr (Or.inr (Or.inl ⟨v₁, u₁, hadj₁.symm, hr_not, Or.inr ?_⟩))
      rw [hcompl _ _ hadj, treeEdgeSide_bridgeTrees_inl_of_notMem T₂ r₁ r₂ hr_not]
      ext (z | z) <;> simp
    · have hr_not : r₁ ∉ T₁.treeEdgeSide u₁ v₁ :=
        Set.disjoint_right.mp (hT₁.disjoint_treeEdgeSide hadj₁) hr_out
      refine Or.inr (Or.inr (Or.inl ⟨u₁, v₁, hadj₁, hr_not, Or.inl ?_⟩))
      rw [treeEdgeSide_bridgeTrees_inl_of_notMem T₂ r₁ r₂ hr_not]; ext (z | z) <;> simp
  · rcases hadj with hsum | hedge
    · exact (not_adj_sum_inl_inr u₁ v₂ hsum).elim
    · obtain ⟨rfl, rfl⟩ := edge_adj_inl_inr_iff.mp hedge
      refine Or.inl ?_
      rw [treeEdgeSide_bridgeTrees_bridge T₂ hT₁.1.preconnected u₁ v₂]; ext (z | z) <;> simp
  · rcases hadj.symm with hsum | hedge
    · exact (not_adj_sum_inl_inr v₁ u₂ hsum).elim
    · obtain ⟨rfl, rfl⟩ := edge_adj_inl_inr_iff.mp hedge
      refine Or.inr (Or.inl ?_)
      rw [← compl_inj_iff, hcompl _ _ hadj,
        treeEdgeSide_bridgeTrees_bridge T₂ hT₁.1.preconnected v₁ u₂]
      ext (z | z) <;> simp
  · have hadj₂ : T₂.Adj u₂ v₂ :=
      hadj.elim sum_adj_inr.mp fun h ↦ (not_edge_adj_inr h).elim
    rcases hT₂.mem_treeEdgeSide_or hadj₂ r₂ with hr_in | hr_out
    · have hr_not : r₂ ∉ T₂.treeEdgeSide v₂ u₂ :=
        Set.disjoint_left.mp (hT₂.disjoint_treeEdgeSide hadj₂) hr_in
      refine Or.inr (Or.inr (Or.inr ⟨v₂, u₂, hadj₂.symm, hr_not, Or.inr ?_⟩))
      rw [hcompl _ _ hadj, treeEdgeSide_bridgeTrees_inr_of_notMem T₁ r₁ r₂ hr_not]
      ext (z | z) <;> simp
    · have hr_not : r₂ ∉ T₂.treeEdgeSide u₂ v₂ :=
        Set.disjoint_right.mp (hT₂.disjoint_treeEdgeSide hadj₂) hr_out
      refine Or.inr (Or.inr (Or.inr ⟨u₂, v₂, hadj₂, hr_not, Or.inl ?_⟩))
      rw [treeEdgeSide_bridgeTrees_inr_of_notMem T₁ r₁ r₂ hr_not]; ext (z | z) <;> simp

/-- The disjoint sum `G ⊕g H` of finite simple graphs has rank-width at most `k` if and only if
both `G` and `H` have rank-width at most `k`. -/
theorem hasRankwidthLe_sum_iff [Finite V] [Finite W] {G : SimpleGraph V} {H : SimpleGraph W}
    {k : ℕ} : (G ⊕g H).HasRankwidthLe k ↔ G.HasRankwidthLe k ∧ H.HasRankwidthLe k := by
  refine ⟨fun h ↦ ⟨Embedding.sumInl.hasRankwidthLe h, Embedding.sumInr.hasRankwidthLe h⟩, ?_⟩
  rintro ⟨hG, hH⟩
  by_cases hV : Nonempty V
  · by_cases hW : Nonempty W
    · obtain ⟨m₁, T₁, r₁, lam₁, hL₁, hdeg₁, hne₁, hcut₁⟩ := exists_rooted_rankLayout hG
      obtain ⟨m₂, T₂, r₂, lam₂, hL₂, hdeg₂, hne₂, hcut₂⟩ := exists_rooted_rankLayout hH
      have hL := isRankLayout_bridgeTrees hL₁ hL₂ hdeg₁ hdeg₂ hne₁ hne₂
      have hbr_zero : (G ⊕g H).cutRank (Set.range Sum.inl) = 0 :=
        cutRank_eq_zero_iff.mpr fun _ ⟨a, ha⟩ y hy hadj_xy ↦ by
          subst ha; rcases y with b | b
          · exact hy ⟨b, rfl⟩
          · exact not_adj_sum_inl_inr a b hadj_xy
      have cutRank_sum_inr : ∀ S : Set W,
          (G ⊕g H).cutRank (Sum.inr '' S) = H.cutRank S := fun S ↦ by
        have himg : (Iso.sumComm : H ⊕g G ≃g G ⊕g H) '' (Sum.inl '' S) = Sum.inr '' S := by
          ext (z | z) <;> simp
        rw [← himg, cutRank_def, Iso.sumComm.cutRankOver_image, ← cutRank_def, cutRank_sum_inl]
      refine HasRankwidthLe.of_finite hL fun x y hadj ↦ ?_
      rcases bridgeTrees_edge_cut_cases hL₁.1.2.1 hL₂.1.2.1 lam₁ lam₂ hadj with
          h_inl | h_inr | ⟨u, v, huv, hr_not, hS | hSc⟩ | ⟨u, v, huv, hr_not, hS | hSc⟩
      · rw [h_inl, hbr_zero]; exact Nat.zero_le k
      · have hcompl_inl : (Set.range (Sum.inr : W → V ⊕ W)) = (Set.range Sum.inl)ᶜ := by
          ext (z | z) <;> simp
        rw [h_inr, hcompl_inl, cutRank_compl_set, hbr_zero]; exact Nat.zero_le k
      · rw [hS, cutRank_sum_inl]; exact hcut₁ huv hr_not
      · rw [← cutRank_compl_set, hSc, cutRank_sum_inl]; exact hcut₁ huv hr_not
      · rw [hS, cutRank_sum_inr]; exact hcut₂ huv hr_not
      · rw [← cutRank_compl_set, hSc, cutRank_sum_inr]; exact hcut₂ huv hr_not
    · have : IsEmpty W := not_nonempty_iff.mp hW
      let iso : G ≃g G ⊕g H := { toEquiv := (Equiv.sumEmpty V W).symm, map_rel_iff' := Iff.rfl }
      exact iso.hasRankwidthLe_iff.mp hG
  · have : IsEmpty V := not_nonempty_iff.mp hV
    let iso : H ≃g G ⊕g H := { toEquiv := (Equiv.emptySum V W).symm, map_rel_iff' := Iff.rfl }
    exact iso.hasRankwidthLe_iff.mp hH

/-- The rank-width of the disjoint sum `G ⊕g H` of finite simple graphs equals
`max G.rankwidth H.rankwidth`. -/
@[simp] theorem rankwidth_sum [Finite V] [Finite W] (G : SimpleGraph V) (H : SimpleGraph W) :
    (G ⊕g H).rankwidth = max G.rankwidth H.rankwidth :=
  le_antisymm
    (rankwidth_le_iff.mpr (hasRankwidthLe_sum_iff.mpr
      ⟨rankwidth_le_iff.mp (le_max_left _ _), rankwidth_le_iff.mp (le_max_right _ _)⟩))
    (max_le Embedding.sumInl.rankwidth_le Embedding.sumInr.rankwidth_le)
end DisjointSumRankwidth

/-! ### Rank-width of cographs, balanced size-`2` cuts, and `cycleGraph 5` -/
section CographsAndCycleFive

variable {V : Type*}
private lemma combine_rooted_module_layouts {U₁ U₂ : Type*}
    {G₁ : SimpleGraph U₁} {G₂ : SimpleGraph U₂} {F : SimpleGraph (U₁ ⊕ U₂)}
    (hmod_inl : F.IsModule (Set.range Sum.inl)) (hmod_inr : F.IsModule (Set.range Sum.inr))
    (hlift_inl : ∀ ⦃M : Set U₁⦄, G₁.IsModule M → F.IsModule (Sum.inl '' M))
    (hlift_inr : ∀ ⦃M : Set U₂⦄, G₂.IsModule M → F.IsModule (Sum.inr '' M))
    {m₁ m₂ : ℕ} {T₁ : SimpleGraph (Fin m₁)} {T₂ : SimpleGraph (Fin m₂)} {r₁ : Fin m₁}
    {r₂ : Fin m₂} {lam₁ : U₁ → Fin m₁} {lam₂ : U₂ → Fin m₂} (hL₁ : IsRankLayout T₁ lam₁)
    (hL₂ : IsRankLayout T₂ lam₂) (hdeg₁ : (T₁.neighborSet r₁).ncard ≤ 2)
    (hdeg₂ : (T₂.neighborSet r₂).ncard ≤ 2) (hne₁ : ∀ u, lam₁ u ≠ r₁) (hne₂ : ∀ w, lam₂ w ≠ r₂)
    (hmod₁ : ∀ ⦃s t : Fin m₁⦄, T₁.Adj s t → r₁ ∉ T₁.treeEdgeSide s t →
      G₁.IsModule (lam₁ ⁻¹' T₁.treeEdgeSide s t))
    (hmod₂ : ∀ ⦃s t : Fin m₂⦄, T₂.Adj s t → r₂ ∉ T₂.treeEdgeSide s t →
      G₂.IsModule (lam₂ ⁻¹' T₂.treeEdgeSide s t)) :
    ∃ (m : ℕ) (T : SimpleGraph (Fin m)) (r : Fin m) (lam : U₁ ⊕ U₂ → Fin m),
      IsRankLayout T lam ∧ (T.neighborSet r).ncard ≤ 2 ∧ (∀ z, lam z ≠ r) ∧
      ∀ ⦃s t : Fin m⦄, T.Adj s t → r ∉ T.treeEdgeSide s t →
        F.IsModule (lam ⁻¹' T.treeEdgeSide s t) := by
  let TB := bridgeTrees T₁ T₂ r₁ r₂
  let lamB := Sum.map lam₁ lam₂
  have hLB : IsRankLayout TB lamB := isRankLayout_bridgeTrees hL₁ hL₂ hdeg₁ hdeg₂ hne₁ hne₂
  have hadj_br : TB.Adj (.inl r₁) (.inr r₂) := Or.inr (edge_adj_inl_inr_iff.mpr ⟨rfl, rfl⟩)
  obtain ⟨m, T, r, lam, hL, hdeg, hne, horig⟩ := reroot_rankLayout_by_subdivide hLB hadj_br
  refine ⟨m, T, r, lam, hL, hdeg, hne, fun s t hadj hr ↦ ?_⟩
  rcases horig hadj hr with heq | heq | ⟨sx, sy, hTB_adj, hr₁_not, hr₂_not, heq⟩
  · have hpre : lamB ⁻¹' TB.treeEdgeSide (.inl r₁) (.inr r₂) = Set.range Sum.inl := by
      rw [treeEdgeSide_bridgeTrees_bridge T₂ hL₁.1.2.1.1.preconnected r₁ r₂]
      ext (z | z) <;> simp [lamB]
    exact (heq.trans hpre) ▸ hmod_inl
  · have hpre : lamB ⁻¹' TB.treeEdgeSide (.inr r₂) (.inl r₁) = Set.range Sum.inr := by
      rw [← hLB.1.2.1.compl_treeEdgeSide hadj_br,
        treeEdgeSide_bridgeTrees_bridge T₂ hL₁.1.2.1.1.preconnected r₁ r₂]
      ext (z | z) <;> simp [lamB]
    exact (heq.trans hpre) ▸ hmod_inr
  · rw [heq]
    rcases sx with u₁ | u₂ <;> rcases sy with v₁ | v₂
    · have hadj₁ : T₁.Adj u₁ v₁ := hTB_adj.elim sum_adj_inl.mp fun h ↦ (not_edge_adj_inl h).elim
      have hr₁_not₁ : r₁ ∉ T₁.treeEdgeSide u₁ v₁ := fun hmem ↦
        hr₁_not (hmem.map ⟨Sum.inl, fun hab ↦ deleteEdges_adj.mpr
          ⟨Or.inl (sum_adj_inl.mpr (deleteEdges_adj.mp hab).1), fun h ↦
            (deleteEdges_adj.mp hab).2 (Set.mem_singleton_iff.mpr
              (sym2_inl_eq_iff.mp (Set.mem_singleton_iff.mp h)))⟩⟩)
      have hpre₁ : lamB ⁻¹' TB.treeEdgeSide (.inl u₁) (.inl v₁) =
          Sum.inl '' (lam₁ ⁻¹' T₁.treeEdgeSide u₁ v₁) := by
        rw [treeEdgeSide_bridgeTrees_inl_of_notMem T₂ r₁ r₂ hr₁_not₁]; ext (z | z) <;> simp [lamB]
      exact hpre₁ ▸ hlift_inl (hmod₁ hadj₁ hr₁_not₁)
    · rcases hTB_adj with hsum | hedge
      · exact (not_adj_sum_inl_inr u₁ v₂ hsum).elim
      · obtain ⟨rfl, rfl⟩ := edge_adj_inl_inr_iff.mp hedge
        exact (hr₁_not (self_mem_treeEdgeSide TB _ _)).elim
    · rcases hTB_adj.symm with hsum | hedge
      · exact (not_adj_sum_inl_inr v₁ u₂ hsum).elim
      · obtain ⟨rfl, rfl⟩ := edge_adj_inl_inr_iff.mp hedge
        exact (hr₂_not (self_mem_treeEdgeSide TB _ _)).elim
    · have hadj₂ : T₂.Adj u₂ v₂ := hTB_adj.elim sum_adj_inr.mp fun h ↦ (not_edge_adj_inr h).elim
      have hr₂_not₂ : r₂ ∉ T₂.treeEdgeSide u₂ v₂ := fun hmem ↦
        hr₂_not (hmem.map ⟨Sum.inr, fun hab ↦ deleteEdges_adj.mpr
          ⟨Or.inl (sum_adj_inr.mpr (deleteEdges_adj.mp hab).1), fun h ↦
            (deleteEdges_adj.mp hab).2 (Set.mem_singleton_iff.mpr
              (sym2_inr_eq_iff.mp (Set.mem_singleton_iff.mp h)))⟩⟩)
      have hpre₂ : lamB ⁻¹' TB.treeEdgeSide (.inr u₂) (.inr v₂) =
          Sum.inr '' (lam₂ ⁻¹' T₂.treeEdgeSide u₂ v₂) := by
        rw [treeEdgeSide_bridgeTrees_inr_of_notMem T₁ r₁ r₂ hr₂_not₂]; ext (z | z) <;> simp [lamB]
      exact hpre₂ ▸ hlift_inr (hmod₂ hadj₂ hr₂_not₂)

private lemma not_connected_partition {U : Type*} [Finite U] {H : SimpleGraph U} (x₀ : U)
    (hdisc : ¬ H.Connected) :
    let A : Set U := (H.connectedComponentMk x₀).supp
    Nonempty A ∧ Nonempty (Aᶜ : Set U) ∧ Nat.card A < Nat.card U ∧
      Nat.card (Aᶜ : Set U) < Nat.card U := by
  intro A
  have hAc_ne : Aᶜ.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hemp
    refine hdisc ((connected_iff _).mpr ⟨fun x y ↦ ?_, ⟨x₀⟩⟩)
    have hx : x ∈ A := hemp ▸ Set.mem_univ x
    have hy : y ∈ A := hemp ▸ Set.mem_univ y
    exact ConnectedComponent.exact
      ((ConnectedComponent.mem_supp_iff _ _ |>.mp hx).trans
        (ConnectedComponent.mem_supp_iff _ _ |>.mp hy).symm)
  obtain ⟨y₀, hy₀⟩ := hAc_ne
  exact ⟨⟨⟨x₀, rfl⟩⟩, ⟨⟨y₀, hy₀⟩⟩,
    Nat.card_coe_set_eq A ▸ Set.ncard_lt_card (fun huniv ↦ hy₀ (huniv ▸ Set.mem_univ y₀)),
    Nat.card_coe_set_eq (Aᶜ : Set U) ▸
      Set.ncard_lt_card (fun huniv ↦ (huniv ▸ Set.mem_univ x₀ : x₀ ∈ Aᶜ) (rfl : x₀ ∈ A))⟩

private lemma exists_rooted_module_rankLayout :
    ∀ (n : ℕ) {U : Type*} [Finite U] [Nonempty U] (G : SimpleGraph U),
      Nat.card U = n → G.IsCograph →
      ∃ (m : ℕ) (T : SimpleGraph (Fin m)) (r : Fin m) (lam : U → Fin m),
        IsRankLayout T lam ∧ (T.neighborSet r).ncard ≤ 2 ∧ (∀ u, lam u ≠ r) ∧
        ∀ ⦃s t : Fin m⦄, T.Adj s t → r ∉ T.treeEdgeSide s t →
          G.IsModule (lam ⁻¹' T.treeEdgeSide s t) := by
  intro n; induction n using Nat.strongRecOn with | ind n ih =>
    intro U _ _ G hcard hP4
    by_cases hnt : Nontrivial U
    · obtain ⟨x₀⟩ := ‹Nonempty U›
      have lift_split : ∀ (A : Set U) [Nonempty A] [Nonempty (Aᶜ : Set U)],
          Nat.card A < n → Nat.card (Aᶜ : Set U) < n →
          ∀ (F : SimpleGraph (A ⊕ (Aᶜ : Set U))) (iso : F ≃g G),
            F.IsModule (Set.range Sum.inl) → F.IsModule (Set.range Sum.inr) →
            (∀ ⦃M : Set A⦄, (G.induce A).IsModule M → F.IsModule (Sum.inl '' M)) →
            (∀ ⦃M : Set (Aᶜ : Set U)⦄, (G.induce Aᶜ).IsModule M → F.IsModule (Sum.inr '' M)) →
            ∃ (m : ℕ) (T : SimpleGraph (Fin m)) (r : Fin m) (lam : U → Fin m),
              IsRankLayout T lam ∧ (T.neighborSet r).ncard ≤ 2 ∧ (∀ u, lam u ≠ r) ∧
              ∀ ⦃s t : Fin m⦄, T.Adj s t → r ∉ T.treeEdgeSide s t →
                G.IsModule (lam ⁻¹' T.treeEdgeSide s t) := by
        intro A _ _ hA hAc F iso hinl hinr hl_inl hl_inr
        obtain ⟨m₁, T₁, r₁, lam₁, hL₁, hdeg₁, hne₁, hmod₁⟩ :=
          ih _ hA (G.induce A) rfl (hP4.induce A)
        obtain ⟨m₂, T₂, r₂, lam₂, hL₂, hdeg₂, hne₂, hmod₂⟩ :=
          ih _ hAc (G.induce Aᶜ) rfl (hP4.induce Aᶜ)
        obtain ⟨m, T, r, lam, hL, hdeg, hne, hmod⟩ := combine_rooted_module_layouts
          hinl hinr hl_inl hl_inr hL₁ hL₂ hdeg₁ hdeg₂ hne₁ hne₂ hmod₁ hmod₂
        exact ⟨m, T, r, lam ∘ iso.symm,
          ⟨hL.1, hL.2.1.comp iso.symm.injective, fun u ↦ hL.2.2 (iso.symm u)⟩,
          hdeg, fun u ↦ hne (iso.symm u),
          fun _ _ hadj hr ↦ iso.symm.isModule_preimage_iff.mpr (hmod hadj hr)⟩
      rcases hP4.not_connected_or_not_connected_compl with hdisc | hdisc_c
      · let A : Set U := (G.connectedComponentMk x₀).supp
        obtain ⟨_, _, hcardA, hcardAc⟩ := not_connected_partition x₀ hdisc
        classical
        refine lift_split A (hcard ▸ hcardA) (hcard ▸ hcardAc) (G.induce A ⊕g G.induce Aᶜ)
          ⟨Equiv.Set.sumCompl A, fun {p q} ↦ by
            rcases p with ⟨u, hu⟩ | ⟨u, hu⟩ <;> rcases q with ⟨v, hv⟩ | ⟨v, hv⟩
            · exact Iff.rfl
            · exact iff_of_false
                (fun hadj ↦ hv ((G.connectedComponentMk x₀).mem_supp_of_adj_mem_supp hu hadj))
                (not_adj_sum_inl_inr _ _)
            · exact iff_of_false
                (fun h ↦ hu ((G.connectedComponentMk x₀).mem_supp_of_adj_mem_supp hv h.symm))
                (fun h ↦ not_adj_sum_inl_inr _ _ h.symm)
            · exact Iff.rfl⟩
          (isModule_sum_range_inl _ _) (isModule_sum_range_inr _ _)
          (fun _ hM ↦ hM.sum_inl) (fun _ hM ↦ hM.sum_inr)
      · let A : Set U := (Gᶜ.connectedComponentMk x₀).supp
        obtain ⟨_, _, hcardA, hcardAc⟩ := not_connected_partition x₀ hdisc_c
        classical
        refine lift_split A (hcard ▸ hcardA) (hcard ▸ hcardAc) ((G.induce A).join (G.induce Aᶜ))
          ⟨Equiv.Set.sumCompl A, fun {p q} ↦ by
            rcases p with ⟨u, hu⟩ | ⟨u, hu⟩ <;> rcases q with ⟨v, hv⟩ | ⟨v, hv⟩
            · exact Iff.rfl
            · refine iff_of_true (by_contra fun hnadj ↦ hv
                ((Gᶜ.connectedComponentMk x₀).mem_supp_of_adj_mem_supp hu
                  (G.compl_adj u v |>.mpr ⟨fun huv ↦ hv (huv ▸ hu), hnadj⟩))) trivial
            · refine iff_of_true (by_contra fun hnadj ↦ hu
                ((Gᶜ.connectedComponentMk x₀).mem_supp_of_adj_mem_supp hv
                  (G.compl_adj v u |>.mpr
                    ⟨fun hvu ↦ hu (hvu ▸ hv), fun h ↦ hnadj h.symm⟩))) trivial
            · exact Iff.rfl⟩
          (isModule_join_range_inl _ _) (isModule_join_range_inr _ _)
          (fun _ hM ↦ hM.join_inl) (fun _ hM ↦ hM.join_inr)
    · have : Subsingleton U := not_nontrivial_iff_subsingleton.mp hnt
      exact ⟨2, pathGraph 2, 1, fun _ ↦ 0, (subsingleton_two_layout (V := U)).1,
        (subsingleton_two_layout (V := U)).2,
        fun _ ↦ zero_ne_one,
        fun _ _ _ _ ↦ isModule_of_subsingleton Set.subsingleton_of_subsingleton⟩

/-- Every finite cograph (`P₄`-free simple graph) satisfies `G.HasRankwidthLe 1`. -/
theorem IsCograph.hasRankwidthLe_one [Finite V] {G : SimpleGraph V}
    (hcograph : G.IsCograph) : G.HasRankwidthLe 1 := by
  by_cases hne : Nonempty V
  · obtain ⟨m, T, r, lam, hL, _, _, hmod⟩ :=
      exists_rooted_module_rankLayout (Nat.card V) G rfl hcograph
    refine Or.inr ⟨m, T, lam, hL, fun s t hadj ↦ ?_⟩
    rcases hL.1.2.1.mem_treeEdgeSide_or hadj r with hr_in | hr_out
    · rw [← hL.1.2.1.compl_treeEdgeSide hadj.symm, Set.preimage_compl, cutRank_compl_set]
      exact (hmod hadj.symm
        (Set.disjoint_left.mp (hL.1.2.1.disjoint_treeEdgeSide hadj) hr_in)).cutRank_le_one
    · exact (hmod hadj
        (Set.disjoint_right.mp (hL.1.2.1.disjoint_treeEdgeSide hadj) hr_out)).cutRank_le_one
  · have : IsEmpty V := not_nonempty_iff.mp hne
    exact Or.inl inferInstance

/-- Every finite cograph (`P₄`-free simple graph) has rank-width at most `1`. -/
theorem IsCograph.rankwidth_le_one [Finite V] {G : SimpleGraph V}
    (hcograph : G.IsCograph) : G.rankwidth ≤ 1 :=
  rankwidth_le_iff.mpr hcograph.hasRankwidthLe_one

/-- Every rank layout `(T, lam)` on `4 ≤ Nat.card V` possesses an oriented tree edge `(s, t)`
(`T.Adj s t`) whose vertex cut `lam ⁻¹' T.treeEdgeSide s t` has cardinality `2`. -/
theorem IsRankLayout.exists_adj_ncard_preimage_treeEdgeSide_eq_two {I : Type*} [Finite V]
    {T : SimpleGraph I} {lam : V → I} (hL : IsRankLayout T lam) (hV : 4 ≤ Nat.card V) :
    ∃ s t : I, T.Adj s t ∧ (lam ⁻¹' T.treeEdgeSide s t).ncard = 2 := by
  obtain ⟨⟨hfin, hT, hsubc⟩, hinj, hleaf⟩ := hL
  have : Nontrivial I := Finite.one_lt_card_iff_nontrivial.mp
    (by have := hV.trans (Nat.card_le_card_of_injective lam hinj); omega)
  obtain ⟨x₀⟩ := hT.connected.nonempty
  obtain ⟨y₀, hadj₀⟩ := hT.connected.preconnected.exists_adj_of_nontrivial x₀
  have hp : (lam ⁻¹' T.treeEdgeSide x₀ y₀).ncard + (lam ⁻¹' T.treeEdgeSide y₀ x₀).ncard =
      Nat.card V := by
    rw [← hT.compl_treeEdgeSide hadj₀, Set.preimage_compl, Set.ncard_add_ncard_compl]
  have hex_ge_two : ∃ k : ℕ, ∃ s t : I, T.Adj s t ∧
      2 ≤ (lam ⁻¹' T.treeEdgeSide s t).ncard ∧ (T.treeEdgeSide s t).ncard = k :=
    (le_or_gt 2 (lam ⁻¹' T.treeEdgeSide x₀ y₀).ncard).elim
      (fun h2 ↦ ⟨_, x₀, y₀, hadj₀, h2, rfl⟩) (fun _ ↦ ⟨_, y₀, x₀, hadj₀.symm, by omega, rfl⟩)
  classical
  obtain ⟨s, t, hadj, hge2, hmin_eq⟩ := Nat.find_spec hex_ge_two
  have hmin : ∀ {u v : I}, T.Adj u v → (T.treeEdgeSide u v).ncard < (T.treeEdgeSide s t).ncard →
      (lam ⁻¹' T.treeEdgeSide u v).ncard ≤ 1 := fun {u v} huv hlt ↦ by
    by_contra! hgt1; exact Nat.find_min hex_ge_two (hmin_eq ▸ hlt) ⟨u, v, huv, hgt1, rfl⟩
  refine ⟨s, t, hadj, le_antisymm ?_ hge2⟩
  have hdecomp : lam ⁻¹' T.treeEdgeSide s t =
      (lam ⁻¹' {s}) ∪ ⋃ u ∈ T.neighborSet s \ {t}, lam ⁻¹' T.treeEdgeSide u s := by
    rw [hT.treeEdgeSide_eq_singleton_union_biUnion hadj, Set.preimage_union, Set.preimage_iUnion₂]
  have hne_rem : (T.neighborSet s \ {t}).Nonempty := by
    by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hle1 : (lam ⁻¹' T.treeEdgeSide s t).ncard ≤ 1 := by
      rw [hdecomp, hemp]
      simp only [Set.mem_empty_iff_false, Set.iUnion_of_empty, Set.iUnion_empty, Set.union_empty]
      exact Set.ncard_le_one_iff_subsingleton.mpr fun _ ha _ hb ↦ hinj (ha.trans hb.symm)
    omega
  obtain ⟨u₁, hu₁_in, hu₁_ne⟩ := hne_rem
  have hdeg2 : 2 ≤ (T.neighborSet s).ncard := by
    have hpair : ({u₁, t} : Set I) ⊆ T.neighborSet s := by
      rintro z (rfl | rfl) <;> [exact hu₁_in; exact hadj]
    exact (Set.ncard_pair hu₁_ne).symm ▸ Set.ncard_le_ncard hpair
  have hs_empty : lam ⁻¹' {s} = ∅ := by
    ext v; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
    intro hvs; have h1 := hleaf v; rw [hvs] at h1; omega
  have hrem_le2 : (T.neighborSet s \ {t}).ncard ≤ 2 := by
    have hadd := Set.ncard_sdiff_singleton_add_one (s := T.neighborSet s) (a := t) hadj
    have h3 := hsubc s; omega
  have hu_le1 : ∀ u ∈ T.neighborSet s \ {t}, (lam ⁻¹' T.treeEdgeSide u s).ncard ≤ 1 :=
    fun _ ⟨hus, hut⟩ ↦ hmin hus.symm
      (Set.ncard_lt_ncard (hT.treeEdgeSide_ssubset_of_adj hus.symm hut))
  let _ : Fintype I := Fintype.ofFinite I
  let F := (T.neighborSet s \ {t}).toFinset
  have hF_card : F.card ≤ 2 := by rwa [← Set.ncard_eq_toFinset_card']
  have hrew : (⋃ u ∈ T.neighborSet s \ {t}, lam ⁻¹' T.treeEdgeSide u s) =
      ⋃ u ∈ F, lam ⁻¹' T.treeEdgeSide u s := by ext v; simp [F]
  rw [hdecomp, hs_empty, Set.empty_union, hrew]
  calc
    (⋃ u ∈ F, lam ⁻¹' T.treeEdgeSide u s).ncard
      ≤ ∑ u ∈ F, (lam ⁻¹' T.treeEdgeSide u s).ncard := by
        induction F using Finset.cons_induction with
        | empty => simp
        | cons a B haB ih =>
          have hcons : (⋃ u ∈ Finset.cons a B haB, lam ⁻¹' T.treeEdgeSide u s) =
              (lam ⁻¹' T.treeEdgeSide a s) ∪ ⋃ u ∈ B, lam ⁻¹' T.treeEdgeSide u s := by ext v; simp
          rw [hcons, Finset.sum_cons]
          exact (Set.ncard_union_le _ _).trans (Nat.add_le_add_left ih _)
    _ ≤ ∑ _ ∈ F, 1 := Finset.sum_le_sum fun u hu ↦ hu_le1 u (Set.mem_toFinset.mp hu)
    _ = F.card := by simp
    _ ≤ 2 := hF_card

/-- The `5`-cycle `cycleGraph 5` has rank-width `2`. -/
@[simp] theorem rankwidth_cycleGraph_five : (cycleGraph 5).rankwidth = 2 := by
  apply le_antisymm
  · rw [rankwidth_le_iff]
    refine HasRankwidthLe.of_forall_cutRank_le fun S ↦ ?_
    have hsum : S.ncard + Sᶜ.ncard = 5 := by
      rw [Set.ncard_add_ncard_compl, Nat.card_eq_fintype_card, Fintype.card_fin]
    have hmin2 : min S.ncard Sᶜ.ncard ≤ 2 :=
      (le_or_gt S.ncard 2).elim ((min_le_left _ _).trans)
        fun _ ↦ (min_le_right _ _).trans (by omega)
    exact ((cycleGraph 5).cutRank_le_min_ncard S).trans hmin2
  · by_contra! hlt
    rcases rankwidth_le_iff.mp (by omega : (cycleGraph 5).rankwidth ≤ 1) with
        hsub | ⟨m, T, lam, hL, hcut⟩
    · exact absurd (Subsingleton.elim (0 : Fin 5) 1) (by decide)
    · obtain ⟨s, t, hadj, hcard2⟩ := hL.exists_adj_ncard_preimage_treeEdgeSide_eq_two
        (by rw [Nat.card_eq_fintype_card, Fintype.card_fin]; omega)
      have := cutRank_cycleGraph_five_of_ncard_eq_two hcard2; have := hcut hadj; omega

/-- `[Nontrivial]` separation witness for `SimpleGraph.HasRankwidthLe` across widths `0`, `1`, `2`:
`(⊥ : SimpleGraph (Fin 2))`, `completeGraph (Fin 4)`, and `cycleGraph 5`. -/
theorem exists_nontrivial_hasRankwidthLe_and_not :
    (⊥ : SimpleGraph (Fin 2)).HasRankwidthLe 0 ∧ ¬ (completeGraph (Fin 4)).HasRankwidthLe 0 ∧
      (completeGraph (Fin 4)).HasRankwidthLe 1 ∧ ¬ (cycleGraph 5).HasRankwidthLe 1 ∧
      (cycleGraph 5).HasRankwidthLe 2 := by
  simp only [← rankwidth_le_iff, rankwidth_bot,
    rankwidth_completeGraph_of_two_le (by omega : 2 ≤ 4), rankwidth_cycleGraph_five]
  omega
end CographsAndCycleFive
end SimpleGraph
