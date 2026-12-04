module

public import PaperLib.Combinatorics.SimpleGraph.EdgeDistanceBalanced
public import Mathlib.Combinatorics.SimpleGraph.Star

import Mathlib.Data.Fintype.Card

/-!
# Edge Mostar Index of Simple Graphs

This module introduces the edge Mostar contribution `SimpleGraph.edgeMostarContribution` and the
edge Mostar index `SimpleGraph.edgeMostarIndex` on canonical `Mathlib` `SimpleGraph` carriers under
standard Lean axioms:
\[
  Mo_e(G) = \sum_{e = \{u, v\} \in E(G)} \lvert m_u(e \mid G) - m_v(e \mid G) \rvert,
\]
where $m_u(e \mid G) = \mathrm{closerEdgeCard}\; G\; u\; v$ is the number of edges of $G$
strictly closer to $u$ than to $v$.

## Main declarations

* `SimpleGraph.edgeMostarContribution`, `SimpleGraph.edgeMostarContribution_def`,
  `SimpleGraph.edgeMostarContribution_mk`, `SimpleGraph.edgeMostarContribution_self`,
  `SimpleGraph.edgeMostarContribution_comm`, `SimpleGraph.Iso.edgeMostarContribution_map`,
  `SimpleGraph.edgeMostarContribution_le_card_sub_one`,
  `SimpleGraph.edgeMostarContribution_le_sub_of_le`.
* `SimpleGraph.edgeMostarIndex`, `SimpleGraph.edgeMostarIndex_def`,
  `SimpleGraph.edgeMostarIndex_eq_sum`, `SimpleGraph.edgeMostarIndex_eq_sum_edgeFinset`,
  `SimpleGraph.Iso.edgeMostarIndex_eq`, `SimpleGraph.edgeMostarIndex_bot`,
  `SimpleGraph.edgeMostarIndex_eq_zero_of_subsingleton`,
  `SimpleGraph.edgeMostarIndex_eq_zero_of_isEdgeDistBalanced`.
* `SimpleGraph.edgeMostarContribution_le_card_sub_one_of_isBridge`,
  `SimpleGraph.edgeMostarContribution_eq_card_sub_one_of_isBridge_iff`.
* `SimpleGraph.isEdgeDistBalanced_cycleGraph`, `SimpleGraph.edgeMostarIndex_cycleGraph`,
  `SimpleGraph.edgeMostarIndex_starGraph`.
-/

public section

namespace SimpleGraph

/-! ### 1. Edge Mostar contribution and edge Mostar index -/

section EdgeMostarCore

variable {V W : Type*}

/-- The edge Mostar contribution `|m_u(e | G) - m_v(e | G)|` of an unordered pair `e = s(u, v)`
in `G`. -/
noncomputable def edgeMostarContribution (G : SimpleGraph V) (e : Sym2 V) : ℕ :=
  e.lift ⟨fun a b ↦ Int.natAbs ((G.closerEdgeCard a b : ℤ) - G.closerEdgeCard b a),
    fun _ _ ↦ by dsimp only; rw [← Int.natAbs_neg]; congr 1; ring⟩

/-- Definitional expansion of `SimpleGraph.edgeMostarContribution`. -/
theorem edgeMostarContribution_def (G : SimpleGraph V) (e : Sym2 V) :
    G.edgeMostarContribution e =
      e.lift ⟨fun a b ↦ Int.natAbs ((G.closerEdgeCard a b : ℤ) - G.closerEdgeCard b a),
        fun _ _ ↦ by dsimp only; rw [← Int.natAbs_neg]; congr 1; ring⟩ := by rfl

/-- Endpoint formula for `SimpleGraph.edgeMostarContribution` on `s(a, b)`. -/
@[simp, grind =]
theorem edgeMostarContribution_mk (G : SimpleGraph V) (a b : V) :
    G.edgeMostarContribution s(a, b) =
      Int.natAbs ((G.closerEdgeCard a b : ℤ) - G.closerEdgeCard b a) := by
  rw [edgeMostarContribution_def, Sym2.lift_mk]

/-- The edge Mostar contribution of a diagonal pair `s(a, a)` is `0`. -/
theorem edgeMostarContribution_self (G : SimpleGraph V) (a : V) :
    G.edgeMostarContribution s(a, a) = 0 := by
  simp

/-- Symmetry of `SimpleGraph.edgeMostarContribution` on `s(a, b)`. -/
theorem edgeMostarContribution_comm (G : SimpleGraph V) (a b : V) :
    G.edgeMostarContribution s(a, b) = G.edgeMostarContribution s(b, a) := by
  rw [Sym2.eq_swap]

/-- Graph isomorphisms preserve `SimpleGraph.edgeMostarContribution`. -/
theorem Iso.edgeMostarContribution_map {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H)
    (e : Sym2 V) : H.edgeMostarContribution (e.map f) = G.edgeMostarContribution e := by
  induction e using Sym2.ind with
  | _ a b => simp [f.closerEdgeCard_eq]

/-- On a finite graph, any edge `s(u, v)` satisfies
`edgeMostarContribution G s(u, v) ≤ |E(G)| - 1`, since `s(u, v)` itself is equidistant from `u`
and `v`. -/
theorem edgeMostarContribution_le_card_sub_one [Finite V] {G : SimpleGraph V} {u v : V}
    (hadj : G.Adj u v) : G.edgeMostarContribution s(u, v) ≤ Nat.card G.edgeSet - 1 := by
  have hpart := G.closerEdgeCard_add_add_equidistEdgeCard u v
  have h1 := G.one_le_equidistEdgeCard_of_adj hadj
  rw [edgeMostarContribution_mk]
  omega

/-- Universal lower-bound transfer for the edge Mostar contribution: if at least `k₀` edges of
`G` are equidistant from `u` and `v`, at least `k₁` are strictly closer to `u`, and at least `k₂`
are strictly closer to `v`, then
`edgeMostarContribution G s(u, v) ≤ |E(G)| - (k₀ + 2 * min k₁ k₂)`. -/
theorem edgeMostarContribution_le_sub_of_le [Finite V] (G : SimpleGraph V) {u v : V}
    {k₀ k₁ k₂ : ℕ} (hk₀ : k₀ ≤ G.equidistEdgeCard u v) (hk₁ : k₁ ≤ G.closerEdgeCard u v)
    (hk₂ : k₂ ≤ G.closerEdgeCard v u) :
    G.edgeMostarContribution s(u, v) ≤ Nat.card G.edgeSet - (k₀ + 2 * min k₁ k₂) := by
  have hpart := G.closerEdgeCard_add_add_equidistEdgeCard u v
  rw [edgeMostarContribution_mk]
  omega

/-- The *edge Mostar index* `G.edgeMostarIndex` of a simple graph `G`. -/
noncomputable def edgeMostarIndex (G : SimpleGraph V) : ℕ :=
  ∑ᶠ e : G.edgeSet, G.edgeMostarContribution e.1

/-- Definitional expansion of `SimpleGraph.edgeMostarIndex`. -/
theorem edgeMostarIndex_def (G : SimpleGraph V) :
    G.edgeMostarIndex = ∑ᶠ e : G.edgeSet, G.edgeMostarContribution e.1 := by rfl

/-- When `G.edgeSet` is a `Fintype`, `G.edgeMostarIndex` equals the sum over `G.edgeSet`. -/
theorem edgeMostarIndex_eq_sum (G : SimpleGraph V) [Fintype G.edgeSet] :
    G.edgeMostarIndex = ∑ e : G.edgeSet, G.edgeMostarContribution e.1 :=
  finsum_eq_sum_of_fintype _

/-- When `G.edgeSet` is a `Fintype`, `G.edgeMostarIndex` equals the sum over `G.edgeFinset`. -/
theorem edgeMostarIndex_eq_sum_edgeFinset (G : SimpleGraph V) [Fintype G.edgeSet] :
    G.edgeMostarIndex = ∑ e ∈ G.edgeFinset, G.edgeMostarContribution e := by
  classical
  rw [edgeMostarIndex_eq_sum, ← Finset.sum_subtype G.edgeFinset (fun _ ↦ mem_edgeFinset)]

/-- Graph isomorphisms preserve `SimpleGraph.edgeMostarIndex`. -/
theorem Iso.edgeMostarIndex_eq {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H) :
    H.edgeMostarIndex = G.edgeMostarIndex := by
  rw [edgeMostarIndex, edgeMostarIndex, ← finsum_comp_equiv f.mapEdgeSet]
  refine finsum_congr fun e ↦ ?_
  change H.edgeMostarContribution (e.1.map f) = G.edgeMostarContribution e.1
  exact f.edgeMostarContribution_map e.1

/-- The edge Mostar index of the empty graph `⊥` is `0`. -/
@[simp]
theorem edgeMostarIndex_bot : (⊥ : SimpleGraph V).edgeMostarIndex = 0 := by
  have : IsEmpty (⊥ : SimpleGraph V).edgeSet := ⟨fun e ↦ by
    rcases e with ⟨s, hs⟩
    induction s using Sym2.ind with
    | _ a b => exact hs⟩
  rw [edgeMostarIndex_def]
  exact finsum_of_isEmpty _

/-- The edge Mostar index of any graph on a `Subsingleton` vertex type is `0`. -/
theorem edgeMostarIndex_eq_zero_of_subsingleton [Subsingleton V] (G : SimpleGraph V) :
    G.edgeMostarIndex = 0 := by
  have hbot : G = ⊥ := by ext a b; simp [Subsingleton.elim a b]
  rw [hbot, edgeMostarIndex_bot]

/-- Every edge distance-balanced graph has edge Mostar index `0`. -/
theorem edgeMostarIndex_eq_zero_of_isEdgeDistBalanced {G : SimpleGraph V}
    (h : G.IsEdgeDistBalanced) : G.edgeMostarIndex = 0 := by
  rw [edgeMostarIndex_def]
  rw [isEdgeDistBalanced_def] at h
  have hzero : ∀ e : G.edgeSet, G.edgeMostarContribution e.1 = 0 := by
    rintro ⟨s, hs⟩
    induction s using Sym2.ind with
    | _ a b =>
      rw [mem_edgeSet] at hs
      simp [h hs]
  simp [hzero]

end EdgeMostarCore

/-! ### 2. Cut-edge (bridge) characterization -/

section CutEdge

variable {V : Type*}

private lemma reachable_deleteEdges_walk {G : SimpleGraph V} {u v : V} :
    ∀ {a c : V} (_p : G.Walk a c),
      ((G.deleteEdges {s(u, v)}).Reachable u a ∨ (G.deleteEdges {s(u, v)}).Reachable v a) →
      (G.deleteEdges {s(u, v)}).Reachable u c ∨ (G.deleteEdges {s(u, v)}).Reachable v c
  | _, _, .nil, h => h
  | a, _, .cons (v := b) hab q, h => by
    apply reachable_deleteEdges_walk q
    by_cases he : s(a, b) = s(u, v)
    · rw [Sym2.eq_iff] at he
      rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inr (Reachable.refl _)
      · exact Or.inl (Reachable.refl _)
    · have hadj : (G.deleteEdges {s(u, v)}).Adj a b := deleteEdges_adj.mpr ⟨hab, he⟩
      exact h.imp (fun hu ↦ hu.trans (Adj.reachable hadj))
        (fun hv ↦ hv.trans (Adj.reachable hadj))

private lemma reachable_deleteEdges_or {G : SimpleGraph V} (hconn : G.Connected)
    (u v w : V) :
    (G.deleteEdges {s(u, v)}).Reachable u w ∨ (G.deleteEdges {s(u, v)}).Reachable v w := by
  obtain ⟨p⟩ := hconn u w
  exact reachable_deleteEdges_walk p (Or.inl (Reachable.refl u))

private lemma walk_shorten_across_bridge {G : SimpleGraph V} {u v c : V}
    (hb : G.IsBridge s(u, v)) (hcc : (G.deleteEdges {s(u, v)}).Reachable u c) :
    ∀ {a : V} (r : G.Walk a c),
      ¬ (G.deleteEdges {s(u, v)}).Reachable u a →
      ∃ r' : G.Walk u c, r'.length < r.length
  | _, .nil, ha => (ha hcc).elim
  | a, .cons (v := b) hab q, ha => by
    by_cases hreach : (G.deleteEdges {s(u, v)}).Reachable u b
    · have huv : s(a, b) = s(u, v) := by
        by_contra hne
        exact ha (hreach.trans (Adj.reachable (deleteEdges_adj.mpr ⟨hab, hne⟩)).symm)
      rw [Sym2.eq_iff] at huv
      rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact absurd hreach (fun hr ↦ isBridge_iff.mp hb hr)
      · exact ⟨q, by simp⟩
    · obtain ⟨r', hr'⟩ := walk_shorten_across_bridge hb hcc q hreach
      exact ⟨r', Nat.lt_trans hr' (by simp)⟩

private lemma dist_lt_of_reachable_deleteEdges {G : SimpleGraph V} (hconn : G.Connected)
    {u v c : V} (hb : G.IsBridge s(u, v))
    (hc : (G.deleteEdges {s(u, v)}).Reachable u c) :
    G.dist u c < G.dist v c := by
  obtain ⟨p, hp⟩ := (hconn v c).exists_walk_length_eq_dist
  have hna : ¬ (G.deleteEdges {s(u, v)}).Reachable u v := fun h ↦ isBridge_iff.mp hb h
  obtain ⟨r', hr'⟩ := walk_shorten_across_bridge hb hc p hna
  have hle : G.dist u c ≤ r'.length := dist_le r'
  omega

/-- On a connected graph with a bridge `s(u, v)`, every edge `e' ≠ s(u, v)` has both endpoints
in the same side of `G \ {s(u, v)}` and lies strictly closer to `u` or to `v`. -/
private lemma equidistEdgeSet_eq_singleton_of_isBridge {G : SimpleGraph V} (hconn : G.Connected)
    {u v : V} (hadj : G.Adj u v) (hb : G.IsBridge s(u, v)) :
    G.equidistEdgeSet u v = {⟨s(u, v), hadj⟩} := by
  ext e
  simp only [mem_equidistEdgeSet, Set.mem_singleton_iff, Subtype.ext_iff]
  refine ⟨?_, fun he ↦ by rw [he]; simp [edgeEDist_mk]⟩
  intro heq
  by_contra hne
  rcases e with ⟨s, hs⟩
  induction s using Sym2.ind with
  | _ a b =>
    rw [mem_edgeSet] at hs
    have hadj' : (G.deleteEdges {s(u, v)}).Adj a b := deleteEdges_adj.mpr ⟨hs, hne⟩
    have hreach : (G.deleteEdges {s(u, v)}).Reachable a b := Adj.reachable hadj'
    have hbu : G.IsBridge s(v, u) := by rwa [Sym2.eq_swap]
    have hswap : ({s(v, u)} : Set (Sym2 V)) = {s(u, v)} := by rw [Sym2.eq_swap]
    have hed : G.edgeDist u s(a, b) = G.edgeDist v s(a, b) := by
      rw [← Nat.cast_inj (R := ℕ∞), hconn.coe_edgeDist_eq_edgeEDist,
        hconn.coe_edgeDist_eq_edgeEDist]
      exact heq
    rcases reachable_deleteEdges_or hconn u v a with ha | ha
    · have hb_reach : (G.deleteEdges {s(u, v)}).Reachable u b := ha.trans hreach
      have hda := dist_lt_of_reachable_deleteEdges hconn hb ha
      have hdb := dist_lt_of_reachable_deleteEdges hconn hb hb_reach
      simp only [edgeDist_mk] at hed
      omega
    · have ha' : (G.deleteEdges {s(v, u)}).Reachable v a := by rwa [hswap]
      have hreach' : (G.deleteEdges {s(v, u)}).Reachable a b := by rwa [hswap]
      have hb_reach : (G.deleteEdges {s(v, u)}).Reachable v b := ha'.trans hreach'
      have hda := dist_lt_of_reachable_deleteEdges hconn hbu ha'
      have hdb := dist_lt_of_reachable_deleteEdges hconn hbu hb_reach
      simp only [edgeDist_mk] at hed
      omega

private lemma closerEdgeCard_eq_zero_iff_degree_eq_one [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) {u v : V} (hadj : G.Adj u v)
    (hb : G.IsBridge s(u, v)) :
    G.closerEdgeCard u v = 0 ↔ G.degree u = 1 := by
  classical
  have hfin : (G.closerEdgeSet u v).Finite := Set.toFinite _
  rw [closerEdgeCard_def, Set.ncard_eq_zero hfin, Set.eq_empty_iff_forall_notMem]
  constructor
  · intro hemp
    rw [← card_neighborFinset_eq_degree, Finset.card_eq_one]
    refine ⟨v, ?_⟩
    ext w
    simp only [mem_neighborFinset, Finset.mem_singleton]
    refine ⟨fun huw ↦ ?_, fun hw ↦ hw ▸ hadj⟩
    by_contra hwv
    have hne : s(u, w) ≠ s(u, v) := by
      intro h; rw [Sym2.eq_iff] at h
      rcases h with ⟨_, h⟩ | ⟨h1, _⟩
      · exact hwv h
      · exact hadj.ne h1
    have hadj' : (G.deleteEdges {s(u, v)}).Adj u w := deleteEdges_adj.mpr ⟨huw, hne⟩
    have hdu := dist_lt_of_reachable_deleteEdges hconn hb (Adj.reachable hadj')
    have hmem : ⟨s(u, w), huw⟩ ∈ G.closerEdgeSet u v := by
      rw [hconn.mem_closerEdgeSet_iff_dist]
      simp only [edgeDist_mk, dist_self, Nat.zero_min]
      have hpos : 0 < G.dist v u := hconn.pos_dist_of_ne hadj.ne.symm
      omega
    exact hemp _ hmem
  · intro hdeg e he
    rcases e with ⟨s, hs⟩
    induction s using Sym2.ind with
    | _ a b =>
      rw [mem_edgeSet] at hs
      have hne : s(a, b) ≠ s(u, v) := by
        intro h
        rw [mem_closerEdgeSet] at he
        change G.edgeEDist u s(a, b) < G.edgeEDist v s(a, b) at he
        rw [h] at he
        simp [edgeEDist_mk] at he
      have hdeg_set : G.neighborFinset u = {v} := by
        rw [← card_neighborFinset_eq_degree, Finset.card_eq_one] at hdeg
        obtain ⟨x, hx⟩ := hdeg
        have hvx : v ∈ G.neighborFinset u := (mem_neighborFinset G u v).mpr hadj
        rw [hx, Finset.mem_singleton] at hvx
        rw [hx, hvx]
      have hnone : ∀ w : V, ¬ (G.deleteEdges {s(u, v)}).Adj u w := fun w h ↦ by
        obtain ⟨h1, h2⟩ := deleteEdges_adj.mp h
        have hw : w ∈ G.neighborFinset u := (mem_neighborFinset G u w).mpr h1
        rw [hdeg_set, Finset.mem_singleton] at hw
        subst hw
        exact h2 rfl
      have hreach_eq : ∀ w : V, (G.deleteEdges {s(u, v)}).Reachable u w → w = u := by
        intro w ⟨p⟩
        cases p with
        | nil => rfl
        | cons hadj' _ => exact absurd hadj' (hnone _)
      have hna : ¬ (G.deleteEdges {s(u, v)}).Reachable u a := fun h ↦ by
        have hau := hreach_eq a h
        have hbu : G.Adj u b := hau ▸ hs
        have hb_mem : b ∈ G.neighborFinset u := (mem_neighborFinset G u b).mpr hbu
        rw [hdeg_set, Finset.mem_singleton] at hb_mem
        exact hne (by rw [hau, hb_mem])
      have hbu : G.IsBridge s(v, u) := by rwa [Sym2.eq_swap]
      have hswap : ({s(v, u)} : Set (Sym2 V)) = {s(u, v)} := by rw [Sym2.eq_swap]
      rcases reachable_deleteEdges_or hconn u v a with ha | ha
      · exact hna ha
      · have ha' : (G.deleteEdges {s(v, u)}).Reachable v a := by rwa [hswap]
        have hab' : (G.deleteEdges {s(v, u)}).Adj a b :=
          deleteEdges_adj.mpr ⟨hs, fun hmem ↦ hne (hmem.trans Sym2.eq_swap)⟩
        have hb' : (G.deleteEdges {s(v, u)}).Reachable v b := ha'.trans (Adj.reachable hab')
        have hda := dist_lt_of_reachable_deleteEdges hconn hbu ha'
        have hdb := dist_lt_of_reachable_deleteEdges hconn hbu hb'
        rw [hconn.mem_closerEdgeSet_iff_dist] at he
        simp only [edgeDist_mk] at he
        omega

/-- **Cut-edge bound**: for any bridge `s(u, v)` of a finite graph `G` with `G.Adj u v`,
`G.edgeMostarContribution s(u, v) ≤ Nat.card G.edgeSet - 1`. -/
theorem edgeMostarContribution_le_card_sub_one_of_isBridge [Finite V] {G : SimpleGraph V}
    {u v : V} (hadj : G.Adj u v) (_hb : G.IsBridge s(u, v)) :
    G.edgeMostarContribution s(u, v) ≤ Nat.card G.edgeSet - 1 :=
  edgeMostarContribution_le_card_sub_one hadj

/-- **Cut-edge equality characterization**: for any bridge `s(u, v)` of a finite connected graph
`G`, `G.edgeMostarContribution s(u, v) = Nat.card G.edgeSet - 1` if and only if `s(u, v)` is a
pendant edge (`G.degree u = 1 ∨ G.degree v = 1`). -/
theorem edgeMostarContribution_eq_card_sub_one_of_isBridge_iff [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) {u v : V} (hadj : G.Adj u v)
    (hb : G.IsBridge s(u, v)) :
    G.edgeMostarContribution s(u, v) = Nat.card G.edgeSet - 1 ↔
      G.degree u = 1 ∨ G.degree v = 1 := by
  have heq : G.equidistEdgeCard u v = 1 := by
    rw [equidistEdgeCard_def, equidistEdgeSet_eq_singleton_of_isBridge hconn hadj hb,
      Set.ncard_singleton]
  have hpart := G.closerEdgeCard_add_add_equidistEdgeCard u v
  have hbu : G.IsBridge s(v, u) := by rwa [Sym2.eq_swap]
  rw [edgeMostarContribution_mk,
    ← closerEdgeCard_eq_zero_iff_degree_eq_one hconn hadj hb,
    ← closerEdgeCard_eq_zero_iff_degree_eq_one hconn hadj.symm hbu]
  omega

end CutEdge

/-! ### 3. Cycles and stars -/

section Examples

private def cycleReflectIso (k : ℕ) (a b : Fin (k + 2)) :
    cycleGraph (k + 2) ≃g cycleGraph (k + 2) where
  toFun x := a + b - x
  invFun x := a + b - x
  left_inv x := sub_sub_cancel (a + b) x
  right_inv x := sub_sub_cancel (a + b) x
  map_rel_iff' {x y} := by
    rw [cycleGraph_adj, cycleGraph_adj]
    change (a + b - x) - (a + b - y) = 1 ∨ (a + b - y) - (a + b - x) = 1 ↔
      x - y = 1 ∨ y - x = 1
    have h1 : (a + b - x) - (a + b - y) = y - x := by abel
    have h2 : (a + b - y) - (a + b - x) = x - y := by abel
    rw [h1, h2, or_comm]

/-- Every cycle graph `cycleGraph n` is edge distance-balanced. -/
theorem isEdgeDistBalanced_cycleGraph (n : ℕ) : (cycleGraph n).IsEdgeDistBalanced := by
  rw [isEdgeDistBalanced_def]
  rcases Nat.lt_or_ge n 2 with hn | hn
  · intro a b hab
    have hss : Subsingleton (Fin n) := ⟨fun x y ↦ Fin.ext (by omega)⟩
    exact absurd (Subsingleton.elim a b) hab.ne
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    intro a b hab
    let f := cycleReflectIso k a b
    have hfa : f a = b := by dsimp [f, cycleReflectIso]; abel
    have hfb : f b = a := by dsimp [f, cycleReflectIso]; abel
    calc (cycleGraph (k + 2)).closerEdgeCard a b
        = (cycleGraph (k + 2)).closerEdgeCard (f a) (f b) := (f.closerEdgeCard_eq a b).symm
      _ = (cycleGraph (k + 2)).closerEdgeCard b a := by rw [hfa, hfb]

/-- Every cycle graph `cycleGraph n` has edge Mostar index `0`. -/
theorem edgeMostarIndex_cycleGraph (n : ℕ) : (cycleGraph n).edgeMostarIndex = 0 :=
  edgeMostarIndex_eq_zero_of_isEdgeDistBalanced (isEdgeDistBalanced_cycleGraph n)

private lemma edist_starGraph_center_lt_of_ne {V : Type*} (c x y : V)
    (hx : x ≠ c) (hxy : y ≠ x) :
    (starGraph c).edgeEDist c s(c, y) < (starGraph c).edgeEDist x s(c, y) := by
  have h0 : (starGraph c).edgeEDist c s(c, y) = 0 := by simp [edgeEDist_mk]
  have h1 : (starGraph c).edist x c = 1 :=
    edist_eq_one_iff_adj.mpr (by simp [starGraph_adj, hx])
  have h2 : 1 ≤ (starGraph c).edist x y :=
    (Order.one_le_iff_pos).mpr (edist_pos_of_ne hxy.symm)
  have hx1 : (starGraph c).edgeEDist x s(c, y) = 1 := by
    rw [edgeEDist_mk, h1, min_eq_left h2]
  rw [h0, hx1]
  exact zero_lt_one

/-- The edge Mostar index of the star graph `starGraph c` on a finite vertex type `V` equals
`(Nat.card V - 1) * (Nat.card V - 2)`. -/
theorem edgeMostarIndex_starGraph {V : Type*} [Finite V] (c : V) :
    (starGraph c).edgeMostarIndex = (Nat.card V - 1) * (Nat.card V - 2) := by
  classical
  have hfinV := Fintype.ofFinite V
  let f : {x : V // x ≠ c} → (starGraph c).edgeSet :=
    fun ⟨x, hx⟩ ↦ ⟨s(c, x), by simp [starGraph_adj, hx.symm]⟩
  have hf_bij : Function.Bijective f := by
    refine ⟨?_, ?_⟩
    · rintro ⟨x, hx⟩ ⟨y, hy⟩ hxy
      have hs : s(c, x) = s(c, y) := congrArg Subtype.val hxy
      rw [Sym2.eq_iff] at hs
      rcases hs with ⟨_, h⟩ | ⟨h1, _⟩
      · exact Subtype.ext h
      · exact absurd h1.symm hy
    · rintro ⟨s, hs⟩
      induction s using Sym2.ind with
      | _ a b =>
        rw [mem_edgeSet, starGraph_adj] at hs
        rcases hs.2 with rfl | rfl
        · exact ⟨⟨b, hs.1.symm⟩, rfl⟩
        · exact ⟨⟨a, hs.1⟩, Subtype.ext Sym2.eq_swap⟩
  let eSetEquiv : {x : V // x ≠ c} ≃ (starGraph c).edgeSet := Equiv.ofBijective f hf_bij
  have hcard_edge : Nat.card (starGraph c).edgeSet = Nat.card V - 1 := by
    rw [← Nat.card_congr eSetEquiv, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    have hcompl :
        Fintype.card {x : V // ¬ x = c} = Fintype.card V - Fintype.card {x : V // x = c} :=
      Fintype.card_subtype_compl (fun x : V ↦ x = c)
    have huniq : Fintype.card {x : V // x = c} = 1 := by
      rw [Fintype.card_eq_one_iff]
      exact ⟨⟨c, rfl⟩, fun ⟨y, hy⟩ ↦ Subtype.ext hy⟩
    rw [hcompl, huniq]
  have hcontrib : ∀ x : {x : V // x ≠ c},
      (starGraph c).edgeMostarContribution s(c, x.1) = Nat.card V - 2 := by
    rintro ⟨x, hx⟩
    dsimp only
    have hadj : (starGraph c).Adj c x := by simp [starGraph_adj, hx.symm]
    have hxc_zero : (starGraph c).closerEdgeCard x c = 0 := by
      rw [closerEdgeCard_def, Set.ncard_eq_zero (Set.toFinite _), Set.eq_empty_iff_forall_notMem]
      intro e he
      obtain ⟨⟨y, _⟩, rfl⟩ := hf_bij.2 e
      rw [mem_closerEdgeSet] at he
      have hyx : y ≠ x := by
        intro hyx
        have hed0 : (starGraph c).edgeEDist x s(c, y) = 0 := by rw [hyx]; simp [edgeEDist_mk]
        have hec0 : (starGraph c).edgeEDist c s(c, y) = 0 := by simp [edgeEDist_mk]
        rw [hed0, hec0] at he
        exact lt_irrefl _ he
      exact lt_asymm (edist_starGraph_center_lt_of_ne c x y hx hyx) he
    have heq_set : (starGraph c).equidistEdgeSet c x = {⟨s(c, x), hadj⟩} := by
      ext e
      simp only [mem_equidistEdgeSet, Set.mem_singleton_iff, Subtype.ext_iff]
      refine ⟨fun he ↦ ?_, fun he ↦ by rw [he]; simp [edgeEDist_mk]⟩
      obtain ⟨⟨y, _⟩, rfl⟩ := hf_bij.2 e
      by_contra hne
      have hyx : y ≠ x := fun hyx ↦ hne (by subst hyx; rfl)
      exact ne_of_lt (edist_starGraph_center_lt_of_ne c x y hx hyx) he
    have heq_one : (starGraph c).equidistEdgeCard c x = 1 := by
      rw [equidistEdgeCard_def, heq_set, Set.ncard_singleton]
    have hpart := (starGraph c).closerEdgeCard_add_add_equidistEdgeCard c x
    rw [hcard_edge, hxc_zero, heq_one] at hpart
    have h2 : 2 ≤ Nat.card V := by
      rw [Nat.card_eq_fintype_card]
      exact Fintype.one_lt_card_iff.mpr ⟨c, x, hx.symm⟩
    rw [edgeMostarContribution_mk, hxc_zero]
    omega
  rw [edgeMostarIndex_eq_sum]
  calc ∑ e : (starGraph c).edgeSet, (starGraph c).edgeMostarContribution e.1
      = ∑ x : {x : V // x ≠ c}, (starGraph c).edgeMostarContribution (f x).1 :=
        (Fintype.sum_equiv eSetEquiv.symm _ _ fun e ↦ by
          change (starGraph c).edgeMostarContribution e.1 =
            (starGraph c).edgeMostarContribution (eSetEquiv (eSetEquiv.symm e)).1
          rw [eSetEquiv.apply_symm_apply e])
    _ = ∑ _x : {x : V // x ≠ c}, (Nat.card V - 2) :=
        Finset.sum_congr rfl fun x _ ↦ hcontrib x
    _ = Fintype.card {x : V // x ≠ c} * (Nat.card V - 2) := by
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
    _ = (Nat.card V - 1) * (Nat.card V - 2) := by
        rw [← Nat.card_eq_fintype_card, Nat.card_congr eSetEquiv, hcard_edge]

end Examples

end SimpleGraph
