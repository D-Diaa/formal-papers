module

public import PaperLib.Combinatorics.EdgeColoring.RainbowBounds
public import Mathlib.Basic.Real.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Dong–Li Ore-Type Upper Bound on Rainbow Connection Number

This module formalizes the Ore-type degree-sum upper bound of Dong and Li (2013) on the rainbow
connection number $\mathrm{rc}(G)$ of a finite connected simple graph $G$:
\[
  \mathrm{rc}(G) \;\le\; \frac{6n}{\sigma_2(G) + 2} + 8,
\]
where $n = |V(G)|$ and $\sigma_2(G) = \min \{ \deg_G(u) + \deg_G(v) \mid u \ne v,\, \{u, v\} \notin
E(G) \}$ (`SimpleGraph.oreCommonMin`).

## Main declarations

- `SimpleGraph.oreCommonMin`, `SimpleGraph.oreCommonMin_def`,
  `SimpleGraph.oreCommonMin_le`, `SimpleGraph.exists_eq_oreCommonMin`,
  `SimpleGraph.oreCommonMin_add_two_lt_two_mul_card`
- `SimpleGraph.Connected.isKRainbowConnected_card_sub_one`,
  `SimpleGraph.Connected.rainbowConnectionNumber_toNat_le_card_sub_one`
- `SimpleGraph.isKRainbowConnected_oreCommonMin`,
  `SimpleGraph.rainbowConnectionNumber_le_of_oreCommonMin`,
  `SimpleGraph.rainbowConnectionNumber_toNat_le_top_or_oreCommonMin`
- `SimpleGraph.oreCommonMin_cycleGraph_five`,
  `SimpleGraph.rainbowOreBound_witness_cycleGraph_five`,
  `SimpleGraph.oreCommonMin_pathGraph_four`,
  `SimpleGraph.rainbowConnectionNumber_pathGraph_four`,
  `SimpleGraph.rainbowOreBound_witness_pathGraph_four`
-/

@[expose] public section

namespace SimpleGraph

section OreInvariant

variable {V : Type*}

private lemma exists_ne_not_adj_of_ne_top {G : SimpleGraph V} (hntop : G ≠ ⊤) :
    ∃ u v : V, u ≠ v ∧ ¬ G.Adj u v := by
  by_contra h; push Not at h; apply hntop; ext u v; exact ⟨G.ne_of_adj, h u v⟩

variable [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The minimum degree sum $\sigma_2(G) = \min \{\deg_G(u) + \deg_G(v) \mid u \ne v,\,
\neg G.\mathrm{Adj}\, u\, v\}$ over all pairs of distinct non-adjacent vertices of `G` (taking value
`0` when `G = ⊤`). -/
noncomputable def oreCommonMin : ℕ :=
  sInf {k : ℕ | ∃ u v : V, u ≠ v ∧ ¬ G.Adj u v ∧ G.degree u + G.degree v = k}

/-- Definitional expansion of `SimpleGraph.oreCommonMin`. -/
lemma oreCommonMin_def : G.oreCommonMin =
    sInf {k : ℕ | ∃ u v : V, u ≠ v ∧ ¬ G.Adj u v ∧ G.degree u + G.degree v = k} := rfl

variable {G}

/-- For any two distinct non-adjacent vertices `u ≠ v`,
`G.oreCommonMin ≤ G.degree u + G.degree v`. -/
theorem oreCommonMin_le {u v : V} (huv : u ≠ v) (hnadj : ¬ G.Adj u v) :
    G.oreCommonMin ≤ G.degree u + G.degree v := Nat.sInf_le ⟨u, v, huv, hnadj, rfl⟩

/-- Whenever `G ≠ ⊤`, `G.oreCommonMin` is attained by some pair of distinct non-adjacent
vertices. -/
theorem exists_eq_oreCommonMin (hntop : G ≠ ⊤) :
    ∃ u v : V, u ≠ v ∧ ¬ G.Adj u v ∧ G.degree u + G.degree v = G.oreCommonMin := by
  obtain ⟨u, v, huv, hnadj⟩ := exists_ne_not_adj_of_ne_top hntop
  exact Nat.sInf_mem (⟨G.degree u + G.degree v, u, v, huv, hnadj, rfl⟩ :
    {k : ℕ | ∃ u v : V, u ≠ v ∧ ¬ G.Adj u v ∧ G.degree u + G.degree v = k}.Nonempty)

end OreInvariant

section StructuralOreLemmas

variable {V : Type*}

private lemma nontrivial_of_ne_top {G : SimpleGraph V} (hntop : G ≠ ⊤) : Nontrivial V :=
  let ⟨u, v, huv, _⟩ := exists_ne_not_adj_of_ne_top hntop; ⟨⟨u, v, huv⟩⟩

private lemma three_le_card_of_connected_of_ne_top [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) (hntop : G ≠ ⊤) : 3 ≤ Fintype.card V := by
  classical
  obtain ⟨u, v, huv, hnadj⟩ := exists_ne_not_adj_of_ne_top hntop
  obtain ⟨p⟩ := hconn u v
  have hlen : 2 ≤ p.length := by
    by_contra hlt
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by omega : p.length ≤ 1) with h0 | h1
    · exact huv (Walk.eq_of_length_eq_zero h0)
    · exact hnadj (Walk.adj_of_length_eq_one h1)
  let w := p.getVert 1
  have hadj_uw : G.Adj u w := by simpa [w] using p.adj_getVert_succ (by omega : 0 < p.length)
  have hwv : v ≠ w := fun heq ↦ hnadj (heq ▸ hadj_uw)
  have hsub : ({u, v, w} : Finset V).card ≤ Fintype.card V := Finset.card_le_univ _
  have hcard3 : ({u, v, w} : Finset V).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_pair hwv]; simp [huv, hadj_uw.ne]
  omega

private lemma one_le_degree_of_connected_of_nontrivial [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) [Nontrivial V] (v : V) : 1 ≤ G.degree v := by
  obtain ⟨u, huv⟩ := exists_ne v; obtain ⟨p⟩ := hconn v u
  cases p with
  | nil => exact (huv rfl).elim
  | @cons _ w _ hadj _ =>
    rw [← G.card_neighborFinset_eq_degree]
    exact Finset.card_pos.mpr ⟨w, (G.mem_neighborFinset v w).mpr hadj⟩

private lemma eq_singleton_neighborFinset_of_degree_one [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u v : V} (hu1 : G.degree u = 1) (hadj : G.Adj u v) :
    G.neighborFinset u = {v} := by
  classical
  refine Finset.eq_singleton_iff_unique_mem.mpr ⟨(G.mem_neighborFinset u v).mpr hadj, fun x hx ↦ ?_⟩
  obtain ⟨y, hy⟩ := Finset.card_eq_one.mp ((G.card_neighborFinset_eq_degree u).trans hu1)
  have hvmem : v ∈ G.neighborFinset u := (G.mem_neighborFinset u v).mpr hadj
  rw [hy] at hx hvmem; simp only [Finset.mem_singleton] at hx hvmem; exact hx.trans hvmem.symm

private lemma eq_of_degree_le_one_of_five_le_oreCommonMin [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) (hntop : G ≠ ⊤) (hσ : 5 ≤ G.oreCommonMin)
    {u v : V} (hu : G.degree u ≤ 1) (hv : G.degree v ≤ 1) : u = v := by
  classical
  by_contra huv
  by_cases hadj : G.Adj u v
  · have h3 := three_le_card_of_connected_of_ne_top hconn hntop
    have : Nontrivial V := nontrivial_of_ne_top hntop
    have hNu := eq_singleton_neighborFinset_of_degree_one
      (le_antisymm hu (one_le_degree_of_connected_of_nontrivial hconn u)) hadj
    have hNv := eq_singleton_neighborFinset_of_degree_one
      (le_antisymm hv (one_le_degree_of_connected_of_nontrivial hconn v)) hadj.symm
    obtain ⟨w, _, hw⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (show ({u, v} : Finset V).card < Fintype.card V by rw [Finset.card_pair huv]; omega)
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw
    obtain ⟨p⟩ := hconn u w
    have hclosed : ∀ x ∈ ({u, v} : Finset V), ∀ y, G.Adj x y → y ∈ ({u, v} : Finset V) :=
      fun x hx y hxy ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
        rcases hx with rfl | rfl
        · have hy := (G.mem_neighborFinset _ y).mpr hxy
          rw [hNu, Finset.mem_singleton] at hy; exact Or.inr hy
        · have hy := (G.mem_neighborFinset _ y).mpr hxy
          rw [hNv, Finset.mem_singleton] at hy; exact Or.inl hy
    have hmem : ∀ {a b : V} (q : G.Walk a b), a ∈ ({u, v} : Finset V) →
        b ∈ ({u, v} : Finset V) := by
      intro a b q ha
      induction q with | nil => exact ha | cons had _ ih => exact ih (hclosed _ ha _ had)
    rcases Finset.mem_insert.mp (hmem p (by simp)) with rfl | hvw
    · exact hw.1 rfl
    · exact hw.2 (Finset.mem_singleton.mp hvw)
  · have := oreCommonMin_le huv hadj; omega

private lemma adj_of_two_mul_degree_lt_oreCommonMin [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {u v : V} (huv : u ≠ v) (hu : 2 * G.degree u < G.oreCommonMin)
    (hv : 2 * G.degree v < G.oreCommonMin) : G.Adj u v := by
  by_contra hnadj; have := oreCommonMin_le huv hnadj; omega

/-- Whenever `G ≠ ⊤`, `G.oreCommonMin + 2 < 2 * Fintype.card V`. -/
theorem oreCommonMin_add_two_lt_two_mul_card [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hntop : G ≠ ⊤) : G.oreCommonMin + 2 < 2 * Fintype.card V := by
  classical
  obtain ⟨u, v, huv, hnadj, hsum⟩ := exists_eq_oreCommonMin hntop
  have hdeg_le : ∀ {x y : V}, x ≠ y → ¬ G.Adj x y → G.degree x + 2 ≤ Fintype.card V := by
    intro x y hxy hnxy
    have h1 : (insert x (insert y (G.neighborFinset x))).card = G.degree x + 2 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem
        (fun h ↦ hnxy ((G.mem_neighborFinset x y).mp h)), G.card_neighborFinset_eq_degree]
      simp [hxy, G.notMem_neighborFinset_self x]
    exact h1 ▸ Finset.card_le_univ _
  have hu := hdeg_le huv hnadj; have hv := hdeg_le huv.symm (fun h ↦ hnadj h.symm); omega

end StructuralOreLemmas

section SmallOreCase

variable {V : Type*} [Fintype V]

/-- Any connected graph on a finite vertex type is `(Fintype.card V - 1)`-rainbow-connected via a
spanning tree. -/
theorem Connected.isKRainbowConnected_card_sub_one {G : SimpleGraph V} (hconn : G.Connected) :
    G.IsKRainbowConnected (Fintype.card V - 1) := by
  classical
  obtain ⟨T, hle, hT⟩ := hconn.exists_isTree_le
  have hcard : T.edgeSet.ncard = Fintype.card V - 1 := by
    have h1 := hT.card_edgeFinset
    have h2 : T.edgeFinset.card = T.edgeSet.ncard := by
      rw [edgeFinset, Set.ncard_eq_toFinset_card']
    omega
  exact rainbowConnectionNumber_le_iff_isKRainbowConnected.mp
    ((rainbowConnectionNumber_anti hle).trans
      (hcard ▸ hT.connected.rainbowConnectionNumber_le_ncard_edgeSet))

/-- Any connected graph on a finite vertex type satisfies
`G.rainbowConnectionNumber.toNat ≤ Fintype.card V - 1`. -/
theorem Connected.rainbowConnectionNumber_toNat_le_card_sub_one {G : SimpleGraph V}
    (hconn : G.Connected) : G.rainbowConnectionNumber.toNat ≤ Fintype.card V - 1 := by
  have hne : G.rainbowConnectionNumber ≠ ⊤ :=
    rainbowConnectionNumber_ne_top_iff_preconnected.mpr hconn.preconnected
  have hle := rainbowConnectionNumber_le_iff_isKRainbowConnected.mpr
    hconn.isKRainbowConnected_card_sub_one
  rw [← ENat.natCast_toNat hne, Nat.cast_le] at hle; exact hle

private lemma real_bound_of_oreCommonMin_le_four {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hσ : G.oreCommonMin ≤ 4) :
    (G.rainbowConnectionNumber.toNat : ℝ) ≤
      6 * (Fintype.card V : ℝ) / ((G.oreCommonMin : ℝ) + 2) + 8 := by
  have h1 : (G.rainbowConnectionNumber.toNat : ℝ) ≤ (Fintype.card V : ℝ) := by
    exact_mod_cast hconn.rainbowConnectionNumber_toNat_le_card_sub_one.trans (Nat.sub_le _ _)
  have hden_le : (G.oreCommonMin : ℝ) + 2 ≤ 6 := by
    have hσ' : (G.oreCommonMin : ℝ) ≤ 4 := by exact_mod_cast hσ
    linarith
  have hdiv : (Fintype.card V : ℝ) ≤ 6 * (Fintype.card V : ℝ) / ((G.oreCommonMin : ℝ) + 2) := by
    rw [le_div_iff₀ (by positivity)]; nlinarith
  linarith

end SmallOreCase

section GreedyDominatingTree

variable {V : Type*} [Fintype V]

/-- A connected subgraph tree inside `G` tracked by its nonempty vertex set `verts`, edge set of
`tree`, reachability on `verts`, and exact edge-count invariant `tree.edgeSet.ncard + 1 =
verts.card`. -/
private structure DomTree (G : SimpleGraph V) where
  verts : Finset V
  tree : SimpleGraph V
  nonempty : verts.Nonempty
  le : tree ≤ G
  support_adj : ∀ {u v : V}, tree.Adj u v → u ∈ verts ∧ v ∈ verts
  reach_verts : ∀ {u v : V}, u ∈ verts → v ∈ verts → tree.Reachable u v
  edge_card : tree.edgeSet.ncard + 1 = verts.card

private def DomTree.singleton (G : SimpleGraph V) (v₀ : V) : DomTree G where
  verts := {v₀}
  tree := ⊥
  nonempty := ⟨v₀, Finset.mem_singleton_self v₀⟩
  le := bot_le
  support_adj h := (SimpleGraph.bot_adj _ _ |>.mp h).elim
  reach_verts hu hv := by simp only [Finset.mem_singleton] at hu hv; subst hu hv; rfl
  edge_card := by simp

private noncomputable def DomTree.addLeaf {G : SimpleGraph V} (T : DomTree G) {d v : V}
    (hd : d ∈ T.verts) (hv : v ∉ T.verts) (hadj : G.Adj d v) : DomTree G := by
  classical
  let e : SimpleGraph V := SimpleGraph.fromEdgeSet {s(d, v)}
  have he_adj : ∀ x y : V, e.Adj x y ↔ (x = d ∧ y = v) ∨ (x = v ∧ y = d) := fun x y ↦ by
    simp only [e, fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq_iff, ne_eq]
    exact ⟨fun ⟨h, _⟩ ↦ h, fun h ↦ ⟨h, h.elim (fun ⟨r1, r2⟩ ↦ r1 ▸ r2 ▸ hadj.ne)
      (fun ⟨r1, r2⟩ ↦ r1 ▸ r2 ▸ hadj.ne.symm)⟩⟩
  have he_edge : e.edgeSet = {s(d, v)} := by
    ext z; induction z using Sym2.ind with | _ x y => simp [mem_edgeSet, he_adj]
  have hnotmem : s(d, v) ∉ T.tree.edgeSet := fun hmem ↦
    hv (T.support_adj ((mem_edgeSet _).mp hmem)).2
  refine
    { verts := insert v T.verts, tree := T.tree ⊔ e
      nonempty := ⟨v, Finset.mem_insert_self v T.verts⟩
      le := sup_le T.le fun x y hxy ↦ ((he_adj x y).mp hxy).elim
        (fun ⟨r1, r2⟩ ↦ r1 ▸ r2 ▸ hadj) (fun ⟨r1, r2⟩ ↦ r1 ▸ r2 ▸ hadj.symm)
      support_adj := fun {x y} hxy ↦ by
        rcases hxy with h | h
        · exact ⟨Finset.mem_insert_of_mem (T.support_adj h).1,
            Finset.mem_insert_of_mem (T.support_adj h).2⟩
        · rcases (he_adj x y).mp h with ⟨hx, hy⟩ | ⟨hx, hy⟩ <;> rw [hx, hy]
          · exact ⟨Finset.mem_insert_of_mem hd, Finset.mem_insert_self v T.verts⟩
          · exact ⟨Finset.mem_insert_self v T.verts, Finset.mem_insert_of_mem hd⟩
      reach_verts := fun {x y} hx hy ↦ by
        have hdv_sup : (T.tree ⊔ e).Adj d v := Or.inr ((he_adj d v).mpr (Or.inl ⟨rfl, rfl⟩))
        have hx_to_d : ∀ {z : V}, z ∈ insert v T.verts → (T.tree ⊔ e).Reachable z d := fun hz ↦
          (Finset.mem_insert.mp hz).elim (fun hzv ↦ hzv ▸ hdv_sup.symm.reachable)
            (fun hzT ↦ (T.reach_verts hzT hd).mono le_sup_left)
        exact (hx_to_d hx).trans (hx_to_d hy).symm
      edge_card := by
        rw [edgeSet_sup, he_edge, Set.union_singleton,
          Set.ncard_insert_of_notMem hnotmem (Set.toFinite _),
          Finset.card_insert_of_notMem hv, T.edge_card] }

omit [Fintype V] in
private lemma exists_walk_pred_of_pos {G : SimpleGraph V} {u v : V} (p : G.Walk u v)
    (hp : 0 < p.length) : ∃ y : V, ∃ q : G.Walk u y, q.length + 1 = p.length ∧ G.Adj y v := by
  have hlen : p.reverse.length = p.length := p.length_reverse
  cases h : p.reverse with
  | nil => rw [h, Walk.length_nil] at hlen; omega
  | @cons _ y _ hvy q =>
    have hqlen : p.reverse.length = q.length + 1 := by rw [h, Walk.length_cons]
    exact ⟨y, q.reverse, by rw [Walk.length_reverse]; omega, hvy.symm⟩

omit [Fintype V] in
private lemma exists_verts_of_walk_length_three {G : SimpleGraph V} {u x : V}
    (p : G.Walk u x) (hp : p.length = 3) :
    ∃ v₁ v₂ : V, G.Adj u v₁ ∧ G.Adj v₁ v₂ ∧ G.Adj v₂ x := by
  rcases p with _ | ⟨h1, _ | ⟨h2, _ | ⟨h3, _ | ⟨_, _⟩⟩⟩⟩ <;>
    [simp at hp; simp at hp; simp at hp; exact ⟨_, _, h1, h2, h3⟩; simp at hp]

private structure PhaseOneState (G : SimpleGraph V) where
  centers : Finset V
  dom : DomTree G
  centers_nonempty : centers.Nonempty
  centers_sub : centers ⊆ dom.verts
  centers_sep : ∀ s₁ ∈ centers, ∀ s₂ ∈ centers, s₁ ≠ s₂ → 3 ≤ G.edist s₁ s₂
  card_eq : dom.verts.card + 2 = 3 * centers.card

omit [Fintype V] in
private lemma phaseOneStep [Finite V] {G : SimpleGraph V} (hconn : G.Connected)
    (st : PhaseOneState G) (hfail : ¬ ∀ v : V, ∃ d ∈ st.dom.verts, G.edist d v ≤ 2) :
    ∃ st' : PhaseOneState G, st.dom.verts ⊆ st'.dom.verts ∧ st.dom.tree ≤ st'.dom.tree ∧
      st.centers ⊆ st'.centers ∧ st.dom.verts.card + 3 = st'.dom.verts.card := by
  classical
  have : Fintype V := Fintype.ofFinite V
  push Not at hfail
  let B : Finset V := Finset.univ.filter (fun u ↦ ∀ d ∈ st.dom.verts, 3 ≤ G.edist d u)
  have hB : B.Nonempty := let ⟨v, hv⟩ := hfail
    ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, fun d hd ↦ Order.add_one_le_of_lt (hv d hd)⟩⟩
  obtain ⟨⟨d₀, x⟩, hpair, hmin⟩ := Finset.exists_min_image (st.dom.verts ×ˢ B)
    (fun p ↦ G.dist p.1 p.2) (st.dom.nonempty.product hB)
  obtain ⟨hd₀, hxB⟩ := Finset.mem_product.mp hpair
  have hx_ge3 : ∀ d ∈ st.dom.verts, 3 ≤ G.edist d x := (Finset.mem_filter.mp hxB).2
  have hdist_ge3 : 3 ≤ G.dist d₀ x :=
    Nat.cast_le.mp ((hconn d₀ x).coe_dist_eq_edist.symm ▸ hx_ge3 d₀ hd₀)
  have hstep : ∃ d₁ ∈ st.dom.verts, G.edist d₁ x = 3 := by
    by_cases h3 : G.edist d₀ x = 3
    · exact ⟨d₀, hd₀, h3⟩
    · have h4 : 4 ≤ G.dist d₀ x := by
        have hne3 : G.dist d₀ x ≠ 3 := fun heq ↦
          h3 ((hconn d₀ x).coe_dist_eq_edist.symm.trans (congrArg Nat.cast heq))
        omega
      obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist d₀ x
      obtain ⟨y, q, hq_len, hyx⟩ := exists_walk_pred_of_pos p (by omega)
      have hdy_lt : G.dist d₀ y < G.dist d₀ x := by have := G.dist_le q; omega
      have hy_not_B : y ∉ B := fun hyB ↦ by
        have hle : G.dist d₀ x ≤ G.dist d₀ y := hmin (d₀, y) (Finset.mem_product.mpr ⟨hd₀, hyB⟩)
        omega
      simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, not_forall, not_le] at hy_not_B
      obtain ⟨d₁, hd₁, hlt3⟩ := hy_not_B
      have hdy_le2 : G.edist d₁ y ≤ 2 :=
        Order.le_of_lt_add_one (show G.edist d₁ y < (2 : ℕ∞) + 1 from hlt3)
      have hle3 : G.edist d₁ x ≤ 3 := (G.edist_triangle (v := y)).trans
        ((edist_eq_one_iff_adj.mpr hyx) ▸ add_le_add hdy_le2 le_rfl)
      exact ⟨d₁, hd₁, le_antisymm hle3 (hx_ge3 d₁ hd₁)⟩
  obtain ⟨d₁, hd₁, hed₁⟩ := hstep
  obtain ⟨p, hp⟩ := exists_walk_of_edist_eq_coe hed₁
  obtain ⟨v₁, v₂, hdv₁, hv₁v₂, hv₂x⟩ := exists_verts_of_walk_length_three p hp
  have hv₁_not : v₁ ∉ st.dom.verts := fun hv₁ ↦ absurd ((hx_ge3 v₁ hv₁).trans
    (by simpa using (Walk.cons hv₁v₂ (Walk.cons hv₂x Walk.nil)).edist_le : G.edist v₁ x ≤ 2))
    (by decide)
  have hv₂_not : v₂ ∉ st.dom.verts := fun hv₂ ↦ absurd ((hx_ge3 v₂ hv₂).trans
    (by simpa using (Walk.cons hv₂x Walk.nil).edist_le : G.edist v₂ x ≤ 1)) (by decide)
  have hx_not : x ∉ st.dom.verts := fun hx ↦ absurd (hx_ge3 x hx) (by simp)
  have hv₂_not1 : v₂ ∉ insert v₁ st.dom.verts := by simp [hv₁v₂.symm.ne, hv₂_not]
  have hx_not2 : x ∉ insert v₂ (insert v₁ st.dom.verts) := fun hmem ↦
    (Finset.mem_insert.mp hmem).elim (fun h ↦ hv₂x.ne h.symm) fun hmem' ↦
      (Finset.mem_insert.mp hmem').elim
        (fun h ↦ absurd (hed₁ ▸ (by simpa [h] using hdv₁.toWalk.edist_le : G.edist d₁ x ≤ 1))
          (by decide)) hx_not
  let T1 := st.dom.addLeaf hd₁ hv₁_not hdv₁
  let T2 := T1.addLeaf (Finset.mem_insert_self v₁ st.dom.verts) hv₂_not1 hv₁v₂
  let T3 := T2.addLeaf (Finset.mem_insert_self v₂ _) hx_not2 hv₂x
  have hc1 : T1.verts.card = st.dom.verts.card + 1 := Finset.card_insert_of_notMem hv₁_not
  have hc2 : T2.verts.card = T1.verts.card + 1 := Finset.card_insert_of_notMem hv₂_not1
  have hc3 : T3.verts.card = T2.verts.card + 1 := Finset.card_insert_of_notMem hx_not2
  have hcS : (insert x st.centers).card = st.centers.card + 1 :=
    Finset.card_insert_of_notMem (fun hxS ↦ hx_not (st.centers_sub hxS))
  have hst := st.card_eq
  refine
    ⟨{ centers := insert x st.centers, dom := T3
       centers_nonempty := ⟨x, Finset.mem_insert_self x _⟩
       centers_sub := fun s hs ↦ (Finset.mem_insert.mp hs).elim
         (fun hxs ↦ hxs ▸ Finset.mem_insert_self x _)
         (fun hs' ↦ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
           (Finset.mem_insert_of_mem (st.centers_sub hs'))))
       centers_sep := fun s₁ hs₁ s₂ hs₂ hne ↦ by
         rcases Finset.mem_insert.mp hs₁ with hx₁ | hs₁' <;>
           rcases Finset.mem_insert.mp hs₂ with hx₂ | hs₂'
         · exact (hne (hx₁.trans hx₂.symm)).elim
         · rw [hx₁, edist_comm]; exact hx_ge3 s₂ (st.centers_sub hs₂')
         · rw [hx₂]; exact hx_ge3 s₁ (st.centers_sub hs₁')
         · exact st.centers_sep s₁ hs₁' s₂ hs₂' hne
       card_eq := by omega },
      fun _ hu ↦ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu)),
      le_sup_left.trans (le_sup_left.trans le_sup_left), Finset.subset_insert x st.centers, ?_⟩
  change st.dom.verts.card + 3 = T3.verts.card; omega

private lemma phaseOneRun {G : SimpleGraph V} (hconn : G.Connected) :
    ∀ (k : ℕ) (st : PhaseOneState G), Fintype.card V - st.dom.verts.card ≤ k →
      ∃ st' : PhaseOneState G, st.dom.verts ⊆ st'.dom.verts ∧ st.dom.tree ≤ st'.dom.tree ∧
        st.centers ⊆ st'.centers ∧ (∀ v : V, ∃ d ∈ st'.dom.verts, G.edist d v ≤ 2) := by
  intro k; induction k with
  | zero =>
    intro st hk
    have hfull : st.dom.verts = Finset.univ := by
      apply Finset.eq_univ_of_card; have := Finset.card_le_univ st.dom.verts; omega
    exact ⟨st, Finset.Subset.rfl, le_rfl, Finset.Subset.rfl,
      fun v ↦ ⟨v, hfull ▸ Finset.mem_univ v, by simp⟩⟩
  | succ k ih =>
    intro st hk
    by_cases hdom : ∀ v : V, ∃ d ∈ st.dom.verts, G.edist d v ≤ 2
    · exact ⟨st, Finset.Subset.rfl, le_rfl, Finset.Subset.rfl, hdom⟩
    · obtain ⟨st₁, hsub₁, hle₁, hS₁, hcard₁⟩ := phaseOneStep hconn st hdom
      obtain ⟨st', hsub', hle', hS', hdom'⟩ := ih st₁ (by
        have := Finset.card_le_univ st₁.dom.verts; omega)
      exact ⟨st', hsub₁.trans hsub', hle₁.trans hle', hS₁.trans hS', hdom'⟩

private lemma exists_init_vertex_of_five_le_oreCommonMin {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) (hntop : G ≠ ⊤) (hσ : 5 ≤ G.oreCommonMin) :
    ∃ v₀ : V, (∀ u : V, u ≠ v₀ → 2 ≤ G.degree u) ∧
      (∀ u : V, 2 * G.degree u < G.oreCommonMin → u = v₀ ∨ G.Adj v₀ u) := by
  classical
  by_cases h1 : ∃ w : V, G.degree w ≤ 1
  · obtain ⟨w, hw⟩ := h1
    refine ⟨w, fun u hu ↦ ?_, fun u hu ↦ if huw : u = w then Or.inl huw
      else Or.inr (adj_of_two_mul_degree_lt_oreCommonMin (Ne.symm huw) (by omega) hu)⟩
    by_contra hlt
    exact hu (eq_of_degree_le_one_of_five_le_oreCommonMin hconn hntop hσ (by omega) hw)
  · push Not at h1
    by_cases h2 : ∃ w : V, 2 * G.degree w < G.oreCommonMin
    · obtain ⟨w, hw⟩ := h2
      refine ⟨w, fun u _ ↦ h1 u, fun u hu ↦ if huw : u = w then Or.inl huw
        else Or.inr (adj_of_two_mul_degree_lt_oreCommonMin (Ne.symm huw) hw hu)⟩
    · push Not at h2; obtain ⟨w⟩ := hconn.nonempty
      exact ⟨w, fun u _ ↦ h1 u, fun u hu ↦ absurd hu (not_lt.mpr (h2 u))⟩

private noncomputable def layerOne (G : SimpleGraph V) (D : Finset V) : Finset V := by
  classical exact Finset.univ.filter (fun u ↦ u ∉ D ∧ ∃ d ∈ D, G.Adj d u)

private noncomputable def layerTwo (G : SimpleGraph V) (D : Finset V) : Finset V := by
  classical exact Finset.univ.filter (fun u ↦ u ∉ D ∧ ¬ ∃ d ∈ D, G.Adj d u)

private lemma mem_layerOne_iff {G : SimpleGraph V} {D : Finset V} {u : V} :
    u ∈ layerOne G D ↔ u ∉ D ∧ ∃ d ∈ D, G.Adj d u := by classical simp [layerOne]

private lemma mem_layerTwo_iff {G : SimpleGraph V} {D : Finset V} {u : V} :
    u ∈ layerTwo G D ↔ u ∉ D ∧ ¬ ∃ d ∈ D, G.Adj d u := by classical simp [layerTwo]

private lemma layerTwo_subset_of_subset {G : SimpleGraph V} {D₁ D₂ : Finset V}
    (hsub : D₁ ⊆ D₂) : layerTwo G D₂ ⊆ layerTwo G D₁ := fun _ hz ↦
  let ⟨h1, h2⟩ := mem_layerTwo_iff.mp hz
  mem_layerTwo_iff.mpr ⟨fun hz1 ↦ h1 (hsub hz1), fun ⟨d, hd1, hadj⟩ ↦ h2 ⟨d, hsub hd1, hadj⟩⟩

private lemma exists_layerOne_adj_of_mem_layerTwo {G : SimpleGraph V} {D : Finset V}
    (hdom : ∀ v : V, ∃ d ∈ D, G.edist d v ≤ 2) {z : V} (hz : z ∈ layerTwo G D) :
    ∃ w ∈ layerOne G D, G.Adj w z := by
  obtain ⟨hz1, hz2⟩ := mem_layerTwo_iff.mp hz
  obtain ⟨d, hd, hle2⟩ := hdom z
  have hpos : 0 < G.edist d z := edist_pos_of_ne (fun heq ↦ hz1 (heq ▸ hd))
  have hne1 : G.edist d z ≠ 1 := fun h1 ↦ hz2 ⟨d, hd, edist_eq_one_iff_adj.mp h1⟩
  have h2 : G.edist d z = 2 := le_antisymm hle2
    (Order.add_one_le_of_lt (lt_of_le_of_ne (Order.one_le_iff_pos.mpr hpos) (Ne.symm hne1)))
  obtain ⟨w, hw_adj⟩ := (edist_eq_two_iff.mp h2).2.2
  rw [mem_commonNeighbors] at hw_adj
  exact ⟨w, mem_layerOne_iff.mpr ⟨fun hwD ↦ hz2 ⟨w, hwD, hw_adj.2.symm⟩, d, hd, hw_adj.1⟩,
    hw_adj.2.symm⟩

private lemma closed_ball_disjoint_of_three_le_edist {G : SimpleGraph V} [DecidableRel G.Adj]
    [DecidableEq V] {s₁ s₂ : V} (hsep : 3 ≤ G.edist s₁ s₂) :
    Disjoint (insert s₁ (G.neighborFinset s₁)) (insert s₂ (G.neighborFinset s₂)) :=
  Finset.disjoint_left.mpr fun w hw₁ hw₂ ↦ by
    have h1 : G.edist s₁ w ≤ 1 := (Finset.mem_insert.mp hw₁).elim (fun h ↦ by simp [h])
      (fun h ↦ le_of_eq (edist_eq_one_iff_adj.mpr ((G.mem_neighborFinset s₁ w).mp h)))
    have h2 : G.edist w s₂ ≤ 1 := (Finset.mem_insert.mp hw₂).elim (fun h ↦ by simp [h])
      (fun h ↦ le_of_eq (edist_eq_one_iff_adj.mpr ((G.mem_neighborFinset s₂ w).mp h).symm))
    exact absurd (hsep.trans (G.edist_triangle.trans (add_le_add h1 h2))) (by decide)

private lemma sum_centers_degree_bound {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset V} (hS : 2 ≤ S.card)
    (hsep : ∀ s₁ ∈ S, ∀ s₂ ∈ S, s₁ ≠ s₂ → 3 ≤ G.edist s₁ s₂) :
    S.card * (G.oreCommonMin + 2) ≤ 2 * ∑ s ∈ S, (G.degree s + 1) := by
  classical
  have hpair : ∀ s₁ ∈ S, ∀ s₂ ∈ S, s₁ ≠ s₂ →
      G.oreCommonMin + 2 ≤ (G.degree s₁ + 1) + (G.degree s₂ + 1) := fun s₁ hs₁ s₂ hs₂ hne ↦ by
    have hnadj : ¬ G.Adj s₁ s₂ := fun hadj ↦
      absurd ((edist_eq_one_iff_adj.mpr hadj) ▸ hsep s₁ hs₁ s₂ hs₂ hne) (by decide)
    have := oreCommonMin_le hne hnadj; omega
  have hoff_sum : S.offDiag.card * (G.oreCommonMin + 2) ≤
      ∑ p ∈ S.offDiag, ((G.degree p.1 + 1) + (G.degree p.2 + 1)) := by
    rw [← smul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun p hp ↦
      let ⟨h1, h2, hne⟩ := Finset.mem_offDiag.mp hp; hpair p.1 h1 p.2 h2 hne
  have hleft : ∑ p ∈ S.offDiag, (G.degree p.1 + 1) = (S.card - 1) * ∑ s ∈ S, (G.degree s + 1) := by
    have htot : ∑ p ∈ S ×ˢ S, (G.degree p.1 + 1) =
        (∑ p ∈ S.offDiag, (G.degree p.1 + 1)) + ∑ s ∈ S, (G.degree s + 1) := by
      rw [← Finset.sum_filter_add_sum_filter_not (S ×ˢ S) (fun p ↦ p.1 ≠ p.2)]
      congr 1
      · refine Finset.sum_congr ?_ (fun _ _ ↦ rfl); ext ⟨a, b⟩; simp [Finset.mem_offDiag, and_assoc]
      · refine Finset.sum_bij (fun p _ ↦ p.1)
          (fun p hp ↦ (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1)
          (fun p₁ hp₁ p₂ hp₂ heq ↦ ?_) (fun s hs ↦ ⟨(s, s), by simp [hs], rfl⟩) (fun _ _ ↦ rfl)
        simp only [Finset.mem_filter, not_not] at hp₁ hp₂
        ext <;> [exact heq; exact hp₁.2.symm.trans (heq.trans hp₂.2)]
    have hprod : ∑ p ∈ S ×ˢ S, (G.degree p.1 + 1) = S.card * ∑ s ∈ S, (G.degree s + 1) := by
      rw [Finset.sum_product, Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ ↦ ?_
      dsimp only; rw [Finset.sum_const (G.degree s + 1), smul_eq_mul]
    have hsub1 : (S.card - 1) * ∑ s ∈ S, (G.degree s + 1) + ∑ s ∈ S, (G.degree s + 1) =
        S.card * ∑ s ∈ S, (G.degree s + 1) := by rw [← add_one_mul, Nat.sub_add_cancel (by omega)]
    omega
  have hright : ∑ p ∈ S.offDiag, (G.degree p.2 + 1) = (S.card - 1) * ∑ s ∈ S, (G.degree s + 1) := by
    rw [← hleft]; refine Finset.sum_bij (fun p _ ↦ (p.2, p.1)) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro p hp; obtain ⟨h1, h2, hne⟩ := Finset.mem_offDiag.mp hp
      exact Finset.mem_offDiag.mpr ⟨h2, h1, hne.symm⟩
    · intro p₁ _ p₂ _ heq; ext <;> [exact congrArg Prod.snd heq; exact congrArg Prod.fst heq]
    · intro p hp; obtain ⟨h1, h2, hne⟩ := Finset.mem_offDiag.mp hp
      exact ⟨(p.2, p.1), Finset.mem_offDiag.mpr ⟨h2, h1, hne.symm⟩, rfl⟩
  rw [Finset.offDiag_card, ← Nat.mul_sub_one, Finset.sum_add_distrib, hleft, hright] at hoff_sum
  exact Nat.le_of_mul_le_mul_left (by linarith : (S.card - 1) * (S.card * (G.oreCommonMin + 2)) ≤
    (S.card - 1) * (2 * ∑ s ∈ S, (G.degree s + 1))) (by omega)

private lemma phaseOne_size_bound {G : SimpleGraph V} [DecidableRel G.Adj] (st : PhaseOneState G) :
    (st.centers.card = 1 → (st.dom.verts.card - 1) * (G.oreCommonMin + 2) ≤
      6 * (Fintype.card V - (layerTwo G st.dom.verts).card)) ∧
    (2 ≤ st.centers.card → (st.dom.verts.card + 2) * (G.oreCommonMin + 2) ≤
      6 * (Fintype.card V - (layerTwo G st.dom.verts).card)) := by
  classical
  refine ⟨fun h1 ↦ ?_, fun h2 ↦ ?_⟩
  · have hdom1 : st.dom.verts.card = 1 := by have := st.card_eq; omega
    rw [hdom1]; simp
  · let U := st.centers.biUnion (fun s ↦ insert s (G.neighborFinset s))
    have hU_card : U.card = ∑ s ∈ st.centers, (G.degree s + 1) := by
      rw [Finset.card_biUnion (fun s₁ hs₁ s₂ hs₂ hne ↦
        closed_ball_disjoint_of_three_le_edist (st.centers_sep s₁ hs₁ s₂ hs₂ hne))]
      exact Finset.sum_congr rfl fun s _ ↦ by
        rw [Finset.card_insert_of_notMem (G.notMem_neighborFinset_self s),
          G.card_neighborFinset_eq_degree]
    have hdisj_N2 : Disjoint U (layerTwo G st.dom.verts) := Finset.disjoint_left.mpr fun w hwU hN ↦
      let ⟨s, hs, hws⟩ := Finset.mem_biUnion.mp hwU
      (Finset.mem_insert.mp hws).elim
        (fun h ↦ (mem_layerTwo_iff.mp hN).1 (h ▸ st.centers_sub hs))
        (fun h ↦ (mem_layerTwo_iff.mp hN).2 ⟨s, st.centers_sub hs, (G.mem_neighborFinset s w).mp h⟩)
    have hsum_card : U.card + (layerTwo G st.dom.verts).card ≤ Fintype.card V :=
      (Finset.card_union_of_disjoint hdisj_N2).symm ▸ Finset.card_le_univ _
    have hore := hU_card ▸ sum_centers_degree_bound h2 st.centers_sep
    have hcard_eq := st.card_eq
    have hU_le : U.card ≤ Fintype.card V - (layerTwo G st.dom.verts).card := by omega
    calc
      (st.dom.verts.card + 2) * (G.oreCommonMin + 2)
          = 3 * (st.centers.card * (G.oreCommonMin + 2)) := by rw [hcard_eq]; ring
      _ ≤ 6 * U.card := by linarith [Nat.mul_le_mul_left 3 hore]
      _ ≤ 6 * (Fintype.card V - (layerTwo G st.dom.verts).card) := Nat.mul_le_mul_left 6 hU_le

private lemma phaseTwoStep {G : SimpleGraph V} [DecidableRel G.Adj] (T : DomTree G)
    (hdom : ∀ v : V, ∃ d ∈ T.verts, G.edist d v ≤ 2)
    (hbig : ∃ z ∈ layerTwo G T.verts, G.oreCommonMin + 2 ≤
      3 * ({y : V | y ∈ layerTwo G T.verts ∧ (y = z ∨ G.Adj z y)} : Set V).ncard) :
    ∃ T' : DomTree G, T.verts ⊆ T'.verts ∧ T.tree ≤ T'.tree ∧ T'.verts.card = T.verts.card + 2 ∧
      (∀ v : V, ∃ d ∈ T'.verts, G.edist d v ≤ 2) ∧
      G.oreCommonMin + 2 ≤ 3 * ((layerTwo G T.verts).card - (layerTwo G T'.verts).card) := by
  classical
  obtain ⟨z, hz, hz_card⟩ := hbig
  obtain ⟨w, hw, hwz⟩ := exists_layerOne_adj_of_mem_layerTwo hdom hz
  obtain ⟨hw_not, d, hd, hdw⟩ := mem_layerOne_iff.mp hw
  let T1 := T.addLeaf hd hw_not hdw
  have hz_not1 : z ∉ T1.verts := fun hmem ↦ (Finset.mem_insert.mp hmem).elim
    (fun h ↦ hwz.ne h.symm) (mem_layerTwo_iff.mp hz).1
  let T' := T1.addLeaf (Finset.mem_insert_self w T.verts) hz_not1 hwz
  have hsub : T.verts ⊆ T'.verts := fun _ hu ↦
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu)
  let R : Finset V := insert z (G.neighborFinset z ∩ layerTwo G T.verts)
  have hR_card : R.card =
      ({y : V | y ∈ layerTwo G T.verts ∧ (y = z ∨ G.Adj z y)} : Set V).ncard := by
    rw [show ({y : V | y ∈ layerTwo G T.verts ∧ (y = z ∨ G.Adj z y)} : Set V) = (R : Set V) by
      ext y; simp only [Set.mem_ofPred_eq, Finset.mem_coe, R, Finset.mem_insert, Finset.mem_inter,
        G.mem_neighborFinset]
      exact ⟨fun ⟨hy, h⟩ ↦ h.elim Or.inl (fun ha ↦ Or.inr ⟨ha, hy⟩),
        fun h ↦ h.elim (fun hyz ↦ ⟨hyz ▸ hz, Or.inl hyz⟩) (fun ⟨ha, hy⟩ ↦ ⟨hy, Or.inr ha⟩)⟩,
      Set.ncard_coe_finset]
  have hR_sub : R ⊆ layerTwo G T.verts := fun y hy ↦ (Finset.mem_insert.mp hy).elim
    (fun hyz ↦ hyz ▸ hz) (fun hy' ↦ (Finset.mem_inter.mp hy').2)
  have hR_disj : Disjoint R (layerTwo G T'.verts) := Finset.disjoint_left.mpr fun y hyR hyN2 ↦
    (Finset.mem_insert.mp hyR).elim
      (fun hyz ↦ (mem_layerTwo_iff.mp hyN2).1 (hyz ▸ Finset.mem_insert_self z T1.verts))
      (fun hy' ↦ (mem_layerTwo_iff.mp hyN2).2 ⟨z, Finset.mem_insert_self z T1.verts,
        (G.mem_neighborFinset z y).mp (Finset.mem_inter.mp hy').1⟩)
  have hcard_u := Finset.card_le_card (Finset.union_subset hR_sub (layerTwo_subset_of_subset hsub))
  rw [Finset.card_union_of_disjoint hR_disj] at hcard_u
  have hc1 : T1.verts.card = T.verts.card + 1 := Finset.card_insert_of_notMem hw_not
  have hc2 : T'.verts.card = T1.verts.card + 1 := Finset.card_insert_of_notMem hz_not1
  refine ⟨T', hsub, le_sup_left.trans le_sup_left, by omega,
    fun v ↦ let ⟨d', hd', hle⟩ := hdom v; ⟨d', hsub hd', hle⟩, ?_⟩
  rw [← hR_card] at hz_card; exact hz_card.trans (Nat.mul_le_mul_left 3 (by omega))

private lemma phaseTwoRun {G : SimpleGraph V} [DecidableRel G.Adj] :
    ∀ (k : ℕ) (T : DomTree G), (∀ v : V, ∃ d ∈ T.verts, G.edist d v ≤ 2) →
      Fintype.card V - T.verts.card ≤ k →
      ∃ T' : DomTree G, T.verts ⊆ T'.verts ∧ T.tree ≤ T'.tree ∧
        (∀ v : V, ∃ d ∈ T'.verts, G.edist d v ≤ 2) ∧
        (∀ z ∈ layerTwo G T'.verts,
          3 * ({y : V | y ∈ layerTwo G T'.verts ∧ (y = z ∨ G.Adj z y)} : Set V).ncard <
            G.oreCommonMin + 2) ∧
        (T'.verts.card - T.verts.card) * (G.oreCommonMin + 2) ≤
          6 * ((layerTwo G T.verts).card - (layerTwo G T'.verts).card) := by
  intro k; induction k with
  | zero =>
    intro T hdom hk; classical
    have hfull : T.verts = Finset.univ := by
      apply Finset.eq_univ_of_card; have := Finset.card_le_univ T.verts; omega
    exact ⟨T, Finset.Subset.rfl, le_rfl, hdom,
      fun z hz ↦ absurd (hfull ▸ Finset.mem_univ z) (mem_layerTwo_iff.mp hz).1, by simp⟩
  | succ k ih =>
    intro T hdom hk; classical
    by_cases hbig : ∃ z ∈ layerTwo G T.verts, G.oreCommonMin + 2 ≤
        3 * ({y : V | y ∈ layerTwo G T.verts ∧ (y = z ∨ G.Adj z y)} : Set V).ncard
    · obtain ⟨T₁, hsub₁, hle₁, hcard₁, hdom₁, hdiff₁⟩ := phaseTwoStep T hdom hbig
      obtain ⟨T', hsub', hle', hdom', hsmall', hcost'⟩ := ih T₁ hdom₁ (by
        have := Finset.card_le_univ T₁.verts; omega)
      have hc_le : T.verts.card ≤ T₁.verts.card := Finset.card_le_card hsub₁
      have hc_le' : T₁.verts.card ≤ T'.verts.card := Finset.card_le_card hsub'
      have hN₁ : (layerTwo G T₁.verts).card ≤ (layerTwo G T.verts).card :=
        Finset.card_le_card (layerTwo_subset_of_subset hsub₁)
      have hN' : (layerTwo G T'.verts).card ≤ (layerTwo G T₁.verts).card :=
        Finset.card_le_card (layerTwo_subset_of_subset hsub')
      refine ⟨T', hsub₁.trans hsub', hle₁.trans hle', hdom', hsmall', ?_⟩
      have hsplit : T'.verts.card - T.verts.card = (T'.verts.card - T₁.verts.card) + 2 := by omega
      have hNsplit : (layerTwo G T₁.verts).card - (layerTwo G T'.verts).card +
          ((layerTwo G T.verts).card - (layerTwo G T₁.verts).card) =
          (layerTwo G T.verts).card - (layerTwo G T'.verts).card := by omega
      have h2 : 2 * (G.oreCommonMin + 2) ≤
          6 * ((layerTwo G T.verts).card - (layerTwo G T₁.verts).card) := by
        have := Nat.mul_le_mul_left 2 hdiff₁; omega
      calc
        (T'.verts.card - T.verts.card) * (G.oreCommonMin + 2)
            = (T'.verts.card - T₁.verts.card) * (G.oreCommonMin + 2) +
                2 * (G.oreCommonMin + 2) := by rw [hsplit, add_mul]
        _ ≤ 6 * ((layerTwo G T₁.verts).card - (layerTwo G T'.verts).card) +
              6 * ((layerTwo G T.verts).card - (layerTwo G T₁.verts).card) := add_le_add hcost' h2
        _ = 6 * ((layerTwo G T.verts).card - (layerTwo G T'.verts).card) := by
              rw [← Nat.mul_add, hNsplit]
    · push Not at hbig
      exact ⟨T, Finset.Subset.rfl, le_rfl, hdom, hbig, by simp⟩

private lemma two_mul_le_four_pow_sub_one {r : ℕ} (hr : 2 ≤ r) : 2 * r ≤ 4 ^ (r - 1) := by
  induction r with
  | zero => omega
  | succ r ih =>
    rcases Nat.eq_or_lt_of_le hr with h2 | hgt
    · cases h2; decide
    · have hih := ih (by omega); rw [show r + 1 - 1 = (r - 1) + 1 by omega, pow_succ]; omega

private lemma four_pow_sub_one_bound {σ d n₂ r : ℕ} (hσ : 5 ≤ σ) (hd : σ ≤ 2 * d)
    (hn₂ : 3 * (1 + n₂) < σ + 2) (hr : d ≤ r + n₂) : 2 ≤ r ∧ σ + 2 ≤ 3 * 4 ^ (r - 1) := by
  have hr2 : 2 ≤ r := by omega
  refine ⟨hr2, ?_⟩
  rcases Nat.eq_or_lt_of_le hr2 with rfl | _
  · have : σ ≤ 8 := by omega
    norm_num; omega
  · have := two_mul_le_four_pow_sub_one hr2; omega

omit [Fintype V] in
private lemma card_const_on_subset [Fintype V] [DecidableEq V] (R : Finset V) (hR : R.Nonempty) :
    (Finset.univ.filter (fun c : V → Fin 4 ↦ ∀ w₁ ∈ R, ∀ w₂ ∈ R, c w₁ = c w₂)).card *
      4 ^ (R.card - 1) = 4 ^ Fintype.card V := by
  obtain ⟨w₀, hw₀⟩ := hR
  let S := Finset.univ.filter (fun c : V → Fin 4 ↦ ∀ w₁ ∈ R, ∀ w₂ ∈ R, c w₁ = c w₂)
  let e : S ≃ Fin 4 × ({v : V // v ∉ R} → Fin 4) :=
    { toFun := fun ⟨c, _⟩ ↦ (c w₀, fun v ↦ c v.1)
      invFun := fun ⟨k, g⟩ ↦ ⟨fun v ↦ if hv : v ∈ R then k else g ⟨v, hv⟩, by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
        intro w₁ hw₁ w₂ hw₂; simp [hw₁, hw₂]⟩
      left_inv := fun ⟨c, hc⟩ ↦ by
        ext v; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hc
        by_cases hv : v ∈ R <;> [simp [hv, hc v hv w₀ hw₀]; simp [hv]]
      right_inv := fun ⟨k, g⟩ ↦ by
        ext <;> [simp [hw₀]; (rename_i v; simp [v.2])] }
  have hcardS : S.card = 4 * 4 ^ (Fintype.card {v : V // v ∉ R}) := by
    rw [← Fintype.card_coe S, Fintype.card_congr e, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_fun, Fintype.card_fin]
  have hcompl : Fintype.card {v : V // v ∉ R} + R.card = Fintype.card V := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe, Nat.sub_add_cancel (Finset.card_le_univ R)]
  have hRpos : 1 ≤ R.card := Finset.card_pos.mpr ⟨w₀, hw₀⟩
  have hpow : 4 * 4 ^ (Fintype.card {v : V // v ∉ R}) * 4 ^ (R.card - 1) = 4 ^ Fintype.card V := by
    calc
      4 * 4 ^ (Fintype.card {v : V // v ∉ R}) * 4 ^ (R.card - 1)
          = 4 ^ (Fintype.card {v : V // v ∉ R}) * 4 ^ (1 + (R.card - 1)) := by rw [pow_add]; ring
      _ = 4 ^ (Fintype.card {v : V // v ∉ R}) * 4 ^ R.card := by congr 2; omega
      _ = 4 ^ Fintype.card V := by rw [← pow_add, hcompl]
  exact (congrArg (· * 4 ^ (R.card - 1)) hcardS).trans hpow

omit [Fintype V] in
private lemma exists_fourColoring_small_bad [Finite V] (σ : ℕ) (N₂ : Finset V) (R : V → Finset V)
    (hR : ∀ z ∈ N₂, 2 ≤ (R z).card ∧ σ + 2 ≤ 3 * 4 ^ ((R z).card - 1)) :
    ∃ c₀ : V → Fin 4, 2 * (σ + 2) *
        ({z : V | z ∈ N₂ ∧ ∀ w₁ ∈ R z, ∀ w₂ ∈ R z, c₀ w₁ = c₀ w₂} : Set V).ncard ≤ 6 * N₂.card := by
  classical
  have : Fintype V := Fintype.ofFinite V
  let bad (c : V → Fin 4) : Finset V :=
    N₂.filter (fun z ↦ ∀ w₁ ∈ R z, ∀ w₂ ∈ R z, c w₁ = c w₂)
  let F := (Finset.univ : Finset (V → Fin 4))
  have hsum_swap : ∑ c ∈ F, (bad c).card =
      ∑ z ∈ N₂, (F.filter (fun c ↦ ∀ w₁ ∈ R z, ∀ w₂ ∈ R z, c w₁ = c w₂)).card := by
    simp_rw [bad, Finset.card_filter]; exact Finset.sum_comm
  have hsum_le : ∑ c ∈ F, (2 * (σ + 2) * (bad c).card) ≤ ∑ _c ∈ F, (6 * N₂.card) := by
    rw [← Finset.mul_sum, hsum_swap, Finset.mul_sum]
    have hstep : ∀ z ∈ N₂,
        2 * (σ + 2) * (F.filter (fun c ↦ ∀ w₁ ∈ R z, ∀ w₂ ∈ R z, c w₁ = c w₂)).card ≤
          6 * 4 ^ Fintype.card V := fun z hz ↦ by
      obtain ⟨hr2, hpow⟩ := hR z hz
      have hcard := card_const_on_subset (R z) (Finset.card_pos.mp (by omega))
      calc
        2 * (σ + 2) * (F.filter (fun c ↦ ∀ w₁ ∈ R z, ∀ w₂ ∈ R z, c w₁ = c w₂)).card
            ≤ 2 * (3 * 4 ^ ((R z).card - 1)) *
                (F.filter (fun c ↦ ∀ w₁ ∈ R z, ∀ w₂ ∈ R z, c w₁ = c w₂)).card :=
                  Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hpow)
        _ = 6 * 4 ^ Fintype.card V := by rw [← hcard]; ring
    calc
      ∑ z ∈ N₂, 2 * (σ + 2) * (F.filter (fun c ↦ ∀ w₁ ∈ R z, ∀ w₂ ∈ R z, c w₁ = c w₂)).card
          ≤ ∑ _z ∈ N₂, (6 * 4 ^ Fintype.card V) := Finset.sum_le_sum hstep
      _ = ∑ _c ∈ F, (6 * N₂.card) := by
            simp only [Finset.sum_const, smul_eq_mul]
            rw [show F.card = 4 ^ Fintype.card V by simp [F, Fintype.card_fin]]; ring
  have hex : ∃ c₀ : V → Fin 4, 2 * (σ + 2) * (bad c₀).card ≤ 6 * N₂.card := by
    by_contra hcontra; push Not at hcontra
    have hFne : F.Nonempty := ⟨fun _ ↦ 0, Finset.mem_univ _⟩
    have hlt := Finset.sum_lt_sum_of_nonempty hFne (fun c _ ↦ hcontra c)
    omega
  obtain ⟨c₀, hc₀⟩ := hex
  have hncard : ({z : V | z ∈ N₂ ∧ ∀ w₁ ∈ R z, ∀ w₂ ∈ R z, c₀ w₁ = c₀ w₂} : Set V).ncard =
      (bad c₀).card := by
    rw [show ({z : V | z ∈ N₂ ∧ ∀ w₁ ∈ R z, ∀ w₂ ∈ R z, c₀ w₁ = c₀ w₂} : Set V) =
      ((bad c₀ : Finset V) : Set V) by ext z; simp [bad], Set.ncard_coe_finset]
  exact ⟨c₀, hncard.symm ▸ hc₀⟩

private lemma absorbBadSet {G : SimpleGraph V} (T : DomTree G)
    (hdom : ∀ v : V, ∃ d ∈ T.verts, G.edist d v ≤ 2) (Z : Finset V) (hZ : Z ⊆ layerTwo G T.verts) :
    ∃ T' : DomTree G, T.verts ⊆ T'.verts ∧ T.tree ≤ T'.tree ∧ Z ⊆ T'.verts ∧
      T'.verts.card ≤ T.verts.card + 2 * Z.card := by
  classical
  induction Z using Finset.induction_on with
  | empty => exact ⟨T, Finset.Subset.rfl, le_rfl, Finset.empty_subset _, by simp⟩
  | @insert z Z' hz ih =>
    obtain ⟨T₁, hsub₁, hle₁, hZT₁, hcard₁⟩ := ih ((Finset.subset_insert z Z').trans hZ)
    have hz_N2 : z ∈ layerTwo G T.verts := hZ (Finset.mem_insert_self z Z')
    have hcard_ins : (insert z Z').card = Z'.card + 1 := Finset.card_insert_of_notMem hz
    by_cases hzT₁ : z ∈ T₁.verts
    · exact ⟨T₁, hsub₁, hle₁, Finset.insert_subset hzT₁ hZT₁, by omega⟩
    · by_cases hAdjT₁ : ∃ d ∈ T₁.verts, G.Adj d z
      · obtain ⟨d, hd, hdz⟩ := hAdjT₁
        let T₂ := T₁.addLeaf hd hzT₁ hdz
        have hc2 : T₂.verts.card = T₁.verts.card + 1 := Finset.card_insert_of_notMem hzT₁
        exact ⟨T₂, hsub₁.trans (Finset.subset_insert z T₁.verts), hle₁.trans le_sup_left,
          Finset.insert_subset (Finset.mem_insert_self z T₁.verts)
            (hZT₁.trans (Finset.subset_insert z T₁.verts)), by omega⟩
      · obtain ⟨w, hw, hwz⟩ := exists_layerOne_adj_of_mem_layerTwo hdom hz_N2
        obtain ⟨_, d, hdT, hdw⟩ := mem_layerOne_iff.mp hw
        have hw_not_T₁ : w ∉ T₁.verts := fun hwT₁ ↦ hAdjT₁ ⟨w, hwT₁, hwz⟩
        let T₂ := T₁.addLeaf (hsub₁ hdT) hw_not_T₁ hdw
        have hz_not_T₂ : z ∉ T₂.verts := fun hmem ↦ (Finset.mem_insert.mp hmem).elim
          (fun h ↦ hwz.ne h.symm) hzT₁
        let T₃ := T₂.addLeaf (Finset.mem_insert_self w T₁.verts) hz_not_T₂ hwz
        have hsub₂₃ : T₁.verts ⊆ T₃.verts :=
          (Finset.subset_insert w T₁.verts).trans (Finset.subset_insert z T₂.verts)
        have hc2 : T₂.verts.card = T₁.verts.card + 1 := Finset.card_insert_of_notMem hw_not_T₁
        have hc3 : T₃.verts.card = T₂.verts.card + 1 := Finset.card_insert_of_notMem hz_not_T₂
        exact ⟨T₃, hsub₁.trans hsub₂₃, hle₁.trans (le_sup_left.trans le_sup_left),
          Finset.insert_subset (Finset.mem_insert_self z T₂.verts) (hZT₁.trans hsub₂₃), by omega⟩

private lemma recolorLayerOne {G : SimpleGraph V} [DecidableRel G.Adj]
    (T₃ : DomTree G) (v₀ : V) (hv₀ : v₀ ∈ T₃.verts)
    (hdeg : ∀ u : V, u ≠ v₀ → 2 ≤ G.degree u) (c₀ : V → Fin 4) :
    ∃ c₁ : V → Fin 4,
      (∀ w ∈ layerOne G T₃.verts, (∃ z ∈ layerTwo G T₃.verts, G.Adj w z) → c₁ w = c₀ w) ∧
      (∀ u ∈ layerOne G T₃.verts,
        (∃ d₁ ∈ T₃.verts, ∃ d₂ ∈ T₃.verts, d₁ ≠ d₂ ∧ G.Adj u d₁ ∧ G.Adj u d₂) ∨
        (∃ w ∈ layerOne G T₃.verts, G.Adj u w ∧ c₁ w ≠ c₁ u) ∨
        (∃ z ∈ layerTwo G T₃.verts, G.Adj u z)) := by
  classical
  let N₁ := layerOne G T₃.verts
  let N₂ := layerTwo G T₃.verts
  let M₁ : Finset V := N₁.filter (fun w ↦ ∃ z ∈ N₂, G.Adj w z)
  let H : SimpleGraph (Option N₁) :=
    { Adj := fun a b ↦ match a, b with
        | none, some w => (w.1 ∈ M₁)
        | some w, none => (w.1 ∈ M₁)
        | some u, some w => G.Adj u.1 w.1 ∧ ¬ (u.1 ∈ M₁ ∧ w.1 ∈ M₁)
        | none, none => False
      symm := ⟨fun a b h ↦ by
        cases a <;> cases b <;> simp_all [G.adj_comm, and_comm]⟩
      loopless := ⟨fun a h ↦ by cases a <;> simp_all⟩ }
  obtain ⟨F, hFH, hFAcyc, hFReach⟩ := H.exists_isAcyclic_reachable_eq_le
  let colF : F.Coloring (Fin 2) := hFAcyc.coloringTwo
  let stepOneCol (u : V) : Fin 4 :=
    if hm : ∃ m ∈ M₁, G.Adj u m then c₀ (Classical.choose hm) + 1 else 0
  have stepOneCol_ne : ∀ (u : V) (hm : ∃ m ∈ M₁, G.Adj u m),
      stepOneCol u ≠ c₀ (Classical.choose hm) := fun u hm ↦ by
    have hval : stepOneCol u = c₀ (Classical.choose hm) + 1 := by simp [stepOneCol, hm]
    rw [hval]; intro heq; have := congrArg Fin.val heq; omega
  let c₁ : V → Fin 4 := fun u ↦
    if huN₁ : u ∈ N₁ then
      if u ∈ M₁ then c₀ u
      else if H.Reachable none (some ⟨u, huN₁⟩) then
        if H.dist none (some ⟨u, huN₁⟩) = 2 then stepOneCol u
        else if H.dist none (some ⟨u, huN₁⟩) = 3 then
          if h2 : ∃ w ∈ N₁, G.Adj u w ∧ (∃ m ∈ M₁, G.Adj w m) then
            if stepOneCol (Classical.choose h2) = 0 then 1 else 0 else 0
        else if H.dist none (some ⟨u, huN₁⟩) % 2 = 0 then 2 else 3
      else Fin.castLE (by decide) (colF (some ⟨u, huN₁⟩))
    else 0
  have hd_eq_one_iff : ∀ {w : N₁}, H.dist none (some w) = 1 ↔ w.1 ∈ M₁ := dist_eq_one_iff_adj
  have hd_ge2 : ∀ {w : N₁}, H.Reachable none (some w) → w.1 ∉ M₁ → 2 ≤ H.dist none (some w) :=
    fun hr hwM ↦ by
      have := hr.pos_dist_of_ne (by simp); have := mt hd_eq_one_iff.mp hwM; omega
  refine ⟨c₁, fun w hwN₁ ⟨z, hzN₂, hwz⟩ ↦ ?_, fun u huN₁ ↦ ?_⟩
  · have hwN₁' : w ∈ N₁ := hwN₁
    have hwM₁ : w ∈ M₁ := Finset.mem_filter.mpr ⟨hwN₁', z, hzN₂, hwz⟩
    simp [c₁, hwN₁', hwM₁]
  · have huN₁' : u ∈ N₁ := huN₁
    by_cases huM₁ : u ∈ M₁
    · obtain ⟨z, hzN₂, huz⟩ := (Finset.mem_filter.mp huM₁).2
      exact Or.inr (Or.inr ⟨z, hzN₂, huz⟩)
    · by_cases hdegT : ∃ d₁ ∈ T₃.verts, ∃ d₂ ∈ T₃.verts, d₁ ≠ d₂ ∧ G.Adj u d₁ ∧ G.Adj u d₂
      · exact Or.inl hdegT
      · refine Or.inr (Or.inl ?_)
        by_cases hreach : H.Reachable none (some ⟨u, huN₁'⟩)
        · have hdu_ge2 : 2 ≤ H.dist none (some ⟨u, huN₁'⟩) := hd_ge2 hreach huM₁
          obtain ⟨p, hp⟩ := hreach.exists_walk_length_eq_dist
          obtain ⟨b, q, hq_len, hbu⟩ := exists_walk_pred_of_pos p (by omega)
          have hrb : H.Reachable none b := q.reachable
          cases b with
          | none => exact (huM₁ hbu).elim
          | some w_sub =>
            rcases w_sub with ⟨w, hwN₁⟩
            have huw_G : G.Adj u w := hbu.1.symm
            have hdw_eq : H.dist none (some ⟨w, hwN₁⟩) + 1 = H.dist none (some ⟨u, huN₁'⟩) := by
              have := H.dist_le q; have := hrb.dist_triangle_left (some ⟨u, huN₁'⟩)
              have : H.dist (some ⟨w, hwN₁⟩) (some ⟨u, huN₁'⟩) = 1 := dist_eq_one_iff_adj.mpr hbu
              omega
            by_cases hd2 : H.dist none (some ⟨u, huN₁'⟩) = 2
            · have hm_ex : ∃ m ∈ M₁, G.Adj u m :=
                ⟨w, hd_eq_one_iff.mp (by omega : H.dist none (some ⟨w, hwN₁⟩) = 1), huw_G⟩
              let m' := Classical.choose hm_ex
              have hm' : m' ∈ M₁ ∧ G.Adj u m' := Classical.choose_spec hm_ex
              have hm'N : m' ∈ N₁ := (Finset.mem_filter.mp hm'.1).1
              have hc_m' : c₁ m' = c₀ m' := by simp [c₁, hm'N, hm'.1]
              have hc_u : c₁ u = stepOneCol u := by simp [c₁, huN₁', huM₁, hreach, hd2]
              exact ⟨m', hm'N, hm'.2, hc_m' ▸ hc_u ▸ (stepOneCol_ne u hm_ex).symm⟩
            · have hwM : w ∉ M₁ := fun hwM ↦ by
                have : H.dist none (some ⟨w, hwN₁⟩) = 1 := hd_eq_one_iff.mpr hwM; omega
              by_cases hd3 : H.dist none (some ⟨u, huN₁'⟩) = 3
              · obtain ⟨pw, hpw⟩ := hrb.exists_walk_length_eq_dist
                obtain ⟨c, qw, hqw_len, hcw⟩ := exists_walk_pred_of_pos pw (by omega)
                cases c with
                | none => exact (hwM hcw).elim
                | some mw_sub =>
                  rcases mw_sub with ⟨mw, hmwN₁⟩
                  have hdmw : H.dist none (some ⟨mw, hmwN₁⟩) = 1 := by
                    have := H.dist_le qw; have := qw.reachable.pos_dist_of_ne (by simp); omega
                  have h2 : ∃ w' ∈ N₁, G.Adj u w' ∧ (∃ m ∈ M₁, G.Adj w' m) :=
                    ⟨w, hwN₁, huw_G, mw, hd_eq_one_iff.mp hdmw, hcw.1.symm⟩
                  let w' := Classical.choose h2; have hw'_spec := Classical.choose_spec h2
                  have hw'N : w' ∈ N₁ := hw'_spec.1
                  obtain ⟨mw', hmw'M, hwmw'⟩ := hw'_spec.2.2
                  have hmw'N : mw' ∈ N₁ := (Finset.mem_filter.mp hmw'M).1
                  have hw'M : w' ∉ M₁ := fun hw'M ↦ by
                    have hHr1 : H.Adj none (some ⟨w', hw'N⟩) := hw'M
                    have hHr2 : H.Adj (some ⟨w', hw'N⟩) (some ⟨u, huN₁'⟩) :=
                      ⟨hw'_spec.2.1.symm, fun h ↦ huM₁ h.2⟩
                    have hle := H.dist_le (Walk.cons hHr1 hHr2.toWalk)
                    have : (Walk.cons hHr1 hHr2.toWalk).length = 2 := rfl; omega
                  have hHmw' : H.Adj (some ⟨mw', hmw'N⟩) (some ⟨w', hw'N⟩) :=
                    ⟨hwmw'.symm, fun h ↦ hw'M h.2⟩
                  have hrw' : H.Reachable none (some ⟨w', hw'N⟩) :=
                    (Adj.reachable (G := H) (u := none) (v := some ⟨mw', hmw'N⟩) hmw'M).trans
                      hHmw'.reachable
                  have hdw'2 : H.dist none (some ⟨w', hw'N⟩) = 2 := le_antisymm
                    (H.dist_le (Walk.cons (show H.Adj none (some ⟨mw', hmw'N⟩) from hmw'M)
                      hHmw'.toWalk)) (hd_ge2 hrw' hw'M)
                  have hc_w' : c₁ w' = stepOneCol w' := by simp [c₁, hw'N, hw'M, hrw', hdw'2]
                  have hc_u : c₁ u = if stepOneCol w' = 0 then 1 else 0 := by
                    simp [c₁, huN₁', huM₁, hreach, hd3, h2, w']
                  refine ⟨w', hw'N, hw'_spec.2.1, ?_⟩
                  rw [hc_w', hc_u]; by_cases h0 : stepOneCol w' = 0 <;> simp [h0]
              · refine ⟨w, hwN₁, huw_G, ?_⟩
                by_cases hdw3 : H.dist none (some ⟨w, hwN₁⟩) = 3
                · have hdu4 : H.dist none (some ⟨u, huN₁'⟩) = 4 := by omega
                  have hc_u : c₁ u = 2 := by simp [c₁, huN₁', huM₁, hreach, hdu4]
                  have hcw_eq : c₁ w =
                      if h2 : ∃ w' ∈ N₁, G.Adj w w' ∧ (∃ m ∈ M₁, G.Adj w' m) then
                        if stepOneCol (Classical.choose h2) = 0 then 1 else 0
                      else 0 := by simp [c₁, hwN₁, hwM, hrb, hdw3]
                  rw [hc_u, hcw_eq]; split_ifs <;> decide
                · have hc_u : c₁ u = if H.dist none (some ⟨u, huN₁'⟩) % 2 = 0 then 2 else 3 := by
                    simp [c₁, huN₁', huM₁, hreach, hd2, hd3]
                  have hc_w : c₁ w = if H.dist none (some ⟨w, hwN₁⟩) % 2 = 0 then 2 else 3 := by
                    simp [c₁, hwN₁, hwM, hrb, show H.dist none (some ⟨w, hwN₁⟩) ≠ 2 by omega, hdw3]
                  rw [hc_u, hc_w]
                  have : H.dist none (some ⟨u, huN₁'⟩) % 2 ≠ H.dist none (some ⟨w, hwN₁⟩) % 2 := by
                    omega
                  split_ifs <;> simp_all
        · have hu2 : 2 ≤ G.degree u := hdeg u (fun heq ↦ (mem_layerOne_iff.mp huN₁').1 (heq ▸ hv₀))
          obtain ⟨d₀, hd₀T, hdu⟩ := (mem_layerOne_iff.mp huN₁').2
          have hsub_u : G.neighborFinset u ⊆ insert d₀ (N₁ \ {u}) := fun x hx ↦ by
            have hux : G.Adj u x := (G.mem_neighborFinset u x).mp hx
            by_cases hxT : x ∈ T₃.verts
            · have hxd : x = d₀ := by
                by_contra hne; exact hdegT ⟨d₀, hd₀T, x, hxT, Ne.symm hne, hdu.symm, hux⟩
              rw [hxd]; exact Finset.mem_insert_self d₀ _
            · by_cases hxN₁ : x ∈ N₁
              · exact Finset.mem_insert_of_mem
                  (Finset.mem_sdiff.mpr ⟨hxN₁, Finset.notMem_singleton.mpr hux.symm.ne⟩)
              · exact (huM₁ (Finset.mem_filter.mpr ⟨huN₁', x, mem_layerTwo_iff.mpr ⟨hxT,
                  fun ⟨d, hd, hdx⟩ ↦ hxN₁ (mem_layerOne_iff.mpr ⟨hxT, d, hd, hdx⟩)⟩, hux⟩)).elim
          have hne_inter : (G.neighborFinset u ∩ (N₁ \ {u})).Nonempty := by
            by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
            have hsub1 : G.neighborFinset u ⊆ {d₀} := fun x hx ↦
              (Finset.mem_insert.mp (hsub_u hx)).elim Finset.mem_singleton.mpr fun hx' ↦ by
                have hm := Finset.mem_inter.mpr ⟨hx, hx'⟩; rw [hempty] at hm; simp at hm
            have : G.degree u ≤ 1 := G.card_neighborFinset_eq_degree u ▸
              (Finset.card_le_card hsub1).trans (by simp)
            omega
          obtain ⟨w₀, hw₀_mem⟩ := hne_inter
          have hw₀N₁ : w₀ ∈ N₁ := (Finset.mem_sdiff.mp (Finset.mem_inter.mp hw₀_mem).2).1
          have huw₀ : G.Adj u w₀ := (G.mem_neighborFinset u w₀).mp (Finset.mem_inter.mp hw₀_mem).1
          have hreach_F : F.Reachable (some ⟨u, huN₁'⟩) (some ⟨w₀, hw₀N₁⟩) := by
            rw [hFReach]; exact Adj.reachable ⟨huw₀, fun h ↦ huM₁ h.1⟩
          obtain ⟨p, _⟩ := hreach_F.exists_path_of_dist
          cases p with
          | nil => exact (huw₀.ne rfl).elim
          | @cons _ w_opt _ hFw _ =>
            cases w_opt with
            | none => exact (hreach (hFReach ▸ Adj.reachable hFw.symm)).elim
            | some w_sub =>
              rcases w_sub with ⟨w, hwN₁⟩
              have hHw : H.Adj (some ⟨u, huN₁'⟩) (some ⟨w, hwN₁⟩) := hFH hFw
              have hreach_w : ¬ H.Reachable none (some ⟨w, hwN₁⟩) :=
                fun hrw ↦ hreach (hrw.trans (Adj.reachable hHw.symm))
              have hwM₁ : w ∉ M₁ := fun hwM ↦ hreach_w (Adj.reachable hwM)
              have hc_u : c₁ u = Fin.castLE (by decide) (colF (some ⟨u, huN₁'⟩)) := by
                simp [c₁, huN₁', huM₁, hreach]
              have hc_w : c₁ w = Fin.castLE (by decide) (colF (some ⟨w, hwN₁⟩)) := by
                simp [c₁, hwN₁, hwM₁, hreach_w]
              exact ⟨w, hwN₁, hHw.1, hc_w ▸ hc_u ▸ fun heq ↦
                colF.valid hFw ((Fin.castLE_injective (by decide)) heq.symm)⟩

private lemma buildGoodDomTree {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hntop : G ≠ ⊤) (hσ : 5 ≤ G.oreCommonMin) :
    ∃ (T₃ : DomTree G) (c₁ : V → Fin 4),
      (∀ v : V, ∃ d ∈ T₃.verts, G.edist d v ≤ 2) ∧
      (∀ z ∈ layerTwo G T₃.verts, ∃ w₁ ∈ layerOne G T₃.verts, ∃ w₂ ∈ layerOne G T₃.verts,
        G.Adj w₁ z ∧ G.Adj w₂ z ∧ c₁ w₁ < c₁ w₂) ∧
      (∀ u ∈ layerOne G T₃.verts,
        (∃ d₁ ∈ T₃.verts, ∃ d₂ ∈ T₃.verts, d₁ ≠ d₂ ∧ G.Adj u d₁ ∧ G.Adj u d₂) ∨
        (∃ w ∈ layerOne G T₃.verts, G.Adj u w ∧ c₁ w ≠ c₁ u) ∨
        (∃ z ∈ layerTwo G T₃.verts, G.Adj u z)) ∧
      (T₃.verts.card - 1) * (G.oreCommonMin + 2) ≤ 6 * Fintype.card V := by
  classical
  obtain ⟨v₀, hdeg, hlow⟩ := exists_init_vertex_of_five_le_oreCommonMin hconn hntop hσ
  let st₀ : PhaseOneState G :=
    { centers := {v₀}, dom := DomTree.singleton G v₀
      centers_nonempty := ⟨v₀, Finset.mem_singleton_self v₀⟩, centers_sub := Finset.Subset.rfl
      centers_sep := fun s₁ hs₁ s₂ hs₂ hne ↦ by
        simp only [Finset.mem_singleton] at hs₁ hs₂; exact (hne (hs₁.trans hs₂.symm)).elim
      card_eq := by simp [DomTree.singleton] }
  obtain ⟨st₁, hsub₀₁, _, _, hdom₁⟩ := phaseOneRun hconn (Fintype.card V) st₀ (Nat.sub_le _ _)
  have hsize₁ : (st₁.dom.verts.card - 1) * (G.oreCommonMin + 2) ≤
      6 * (Fintype.card V - (layerTwo G st₁.dom.verts).card) := by
    obtain ⟨hb1, hb2⟩ := phaseOne_size_bound st₁
    rcases Nat.eq_or_lt_of_le (Finset.card_pos.mpr st₁.centers_nonempty) with h1 | h2
    · exact hb1 h1.symm
    · have hle_d : st₁.dom.verts.card - 1 ≤ st₁.dom.verts.card + 2 := by omega
      exact (Nat.mul_le_mul_right _ hle_d).trans (hb2 h2)
  obtain ⟨T₂, hsub₁₂, _, hdom₂, hsmall₂, hcost₂⟩ :=
    phaseTwoRun (Fintype.card V) st₁.dom hdom₁ (Nat.sub_le _ _)
  have hv₀_T₂ : v₀ ∈ T₂.verts := hsub₁₂ (hsub₀₁ (Finset.mem_singleton_self v₀))
  have hsize₂ : (T₂.verts.card - 1) * (G.oreCommonMin + 2) ≤
      6 * (Fintype.card V - (layerTwo G T₂.verts).card) := by
    have hc_le : st₁.dom.verts.card ≤ T₂.verts.card := Finset.card_le_card hsub₁₂
    have hc_pos : 1 ≤ st₁.dom.verts.card := Finset.card_pos.mpr st₁.dom.nonempty
    have hN2_le : (layerTwo G T₂.verts).card ≤ (layerTwo G st₁.dom.verts).card :=
      Finset.card_le_card (layerTwo_subset_of_subset hsub₁₂)
    have hN2_univ : (layerTwo G st₁.dom.verts).card ≤ Fintype.card V := Finset.card_le_univ _
    have hsp1 : T₂.verts.card - 1 =
        (st₁.dom.verts.card - 1) + (T₂.verts.card - st₁.dom.verts.card) := by omega
    have hsp2 : (Fintype.card V - (layerTwo G st₁.dom.verts).card) +
        ((layerTwo G st₁.dom.verts).card - (layerTwo G T₂.verts).card) =
        Fintype.card V - (layerTwo G T₂.verts).card := by omega
    calc
      (T₂.verts.card - 1) * (G.oreCommonMin + 2)
          = (st₁.dom.verts.card - 1) * (G.oreCommonMin + 2) +
              (T₂.verts.card - st₁.dom.verts.card) * (G.oreCommonMin + 2) := by rw [hsp1, add_mul]
      _ ≤ 6 * (Fintype.card V - (layerTwo G st₁.dom.verts).card) +
            6 * ((layerTwo G st₁.dom.verts).card - (layerTwo G T₂.verts).card) :=
          add_le_add hsize₁ hcost₂
      _ = 6 * (Fintype.card V - (layerTwo G T₂.verts).card) := by rw [← Nat.mul_add, hsp2]
  let R : V → Finset V := fun z ↦ G.neighborFinset z ∩ layerOne G T₂.verts
  have hR_bound : ∀ z ∈ layerTwo G T₂.verts,
      2 ≤ (R z).card ∧ G.oreCommonMin + 2 ≤ 3 * 4 ^ ((R z).card - 1) := fun z hz ↦ by
    have hz_prop := mem_layerTwo_iff.mp hz
    have hz_deg : G.oreCommonMin ≤ 2 * G.degree z := by
      by_contra hlt; push Not at hlt
      exact (hlow z hlt).elim (fun h ↦ hz_prop.1 (h ▸ hv₀_T₂)) (fun h ↦ hz_prop.2 ⟨v₀, hv₀_T₂, h⟩)
    let N₂_z := G.neighborFinset z ∩ layerTwo G T₂.verts
    have hsmall_z := hsmall₂ z hz
    have hncard_eq : ({y : V | y ∈ layerTwo G T₂.verts ∧ (y = z ∨ G.Adj z y)} : Set V).ncard =
        1 + N₂_z.card := by
      rw [show ({y : V | y ∈ layerTwo G T₂.verts ∧ (y = z ∨ G.Adj z y)} : Set V) =
          ((insert z N₂_z : Finset V) : Set V) by
        ext y; simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_insert, N₂_z,
          Finset.mem_inter, G.mem_neighborFinset]
        exact ⟨fun ⟨hy, h⟩ ↦ h.elim Or.inl (fun ha ↦ Or.inr ⟨ha, hy⟩),
          fun h ↦ h.elim (fun hyz ↦ ⟨hyz ▸ hz, Or.inl hyz⟩) (fun ⟨ha, hy⟩ ↦ ⟨hy, Or.inr ha⟩)⟩,
        Set.ncard_coe_finset, Finset.card_insert_of_notMem
          (fun h ↦ G.notMem_neighborFinset_self z (Finset.mem_inter.mp h).1), add_comm]
    rw [hncard_eq] at hsmall_z
    have hsub_N : G.neighborFinset z ⊆ R z ∪ N₂_z := fun y hy ↦ by
      have hzy : G.Adj z y := (G.mem_neighborFinset z y).mp hy
      have hyT₂ : y ∉ T₂.verts := fun hyT ↦ hz_prop.2 ⟨y, hyT, hzy.symm⟩
      by_cases hyN₁ : y ∈ layerOne G T₂.verts
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hy, hyN₁⟩)
      · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hy, mem_layerTwo_iff.mpr ⟨hyT₂,
          fun ⟨d, hd, hdy⟩ ↦ hyN₁ (mem_layerOne_iff.mpr ⟨hyT₂, d, hd, hdy⟩)⟩⟩)
    have hdeg_le : G.degree z ≤ (R z).card + N₂_z.card := by
      rw [← G.card_neighborFinset_eq_degree]
      exact (Finset.card_le_card hsub_N).trans (Finset.card_union_le _ _)
    exact four_pow_sub_one_bound hσ hz_deg hsmall_z hdeg_le
  obtain ⟨c₀, hc₀_bad⟩ := exists_fourColoring_small_bad G.oreCommonMin (layerTwo G T₂.verts) R
    hR_bound
  let Z : Finset V :=
    (layerTwo G T₂.verts).filter (fun z ↦ ∀ w₁ ∈ R z, ∀ w₂ ∈ R z, c₀ w₁ = c₀ w₂)
  have hZ_ncard : Z.card = ({z : V | z ∈ layerTwo G T₂.verts ∧
      ∀ w₁ ∈ R z, ∀ w₂ ∈ R z, c₀ w₁ = c₀ w₂} : Set V).ncard := by
    rw [show ({z : V | z ∈ layerTwo G T₂.verts ∧
        ∀ w₁ ∈ R z, ∀ w₂ ∈ R z, c₀ w₁ = c₀ w₂} : Set V) = (Z : Set V) by
      ext z; simp [Z], Set.ncard_coe_finset]
  have hc₀_Z : 2 * Z.card * (G.oreCommonMin + 2) ≤ 6 * (layerTwo G T₂.verts).card := by
    rw [← hZ_ncard] at hc₀_bad; linarith
  obtain ⟨T₃, hsub₂₃, _, hZT₃, hcard₃⟩ := absorbBadSet T₂ hdom₂ Z (Finset.filter_subset _ _)
  obtain ⟨c₁, hc₁_eq, hc₁_N₁⟩ := recolorLayerOne T₃ v₀ (hsub₂₃ hv₀_T₂) hdeg c₀
  refine ⟨T₃, c₁, fun v ↦ let ⟨d, hd, hle⟩ := hdom₂ v; ⟨d, hsub₂₃ hd, hle⟩, fun z hz₃ ↦ ?_,
    hc₁_N₁, ?_⟩
  · have hnot_const : ¬ ∀ w₁ ∈ R z, ∀ w₂ ∈ R z, c₀ w₁ = c₀ w₂ := fun hall ↦
      (mem_layerTwo_iff.mp hz₃).1 (hZT₃ (Finset.mem_filter.mpr
        ⟨layerTwo_subset_of_subset hsub₂₃ hz₃, hall⟩))
    push Not at hnot_const
    obtain ⟨w₁, hw₁R, w₂, hw₂R, hne_c₀⟩ := hnot_const
    have hw₁_adj : G.Adj w₁ z := ((G.mem_neighborFinset z w₁).mp (Finset.mem_inter.mp hw₁R).1).symm
    have hw₂_adj : G.Adj w₂ z := ((G.mem_neighborFinset z w₂).mp (Finset.mem_inter.mp hw₂R).1).symm
    have hw₁_N₁ : w₁ ∈ layerOne G T₃.verts :=
      let ⟨_, d, hd, hdw⟩ := mem_layerOne_iff.mp (Finset.mem_inter.mp hw₁R).2
      mem_layerOne_iff.mpr
        ⟨fun hwT ↦ (mem_layerTwo_iff.mp hz₃).2 ⟨w₁, hwT, hw₁_adj⟩, d, hsub₂₃ hd, hdw⟩
    have hw₂_N₁ : w₂ ∈ layerOne G T₃.verts :=
      let ⟨_, d, hd, hdw⟩ := mem_layerOne_iff.mp (Finset.mem_inter.mp hw₂R).2
      mem_layerOne_iff.mpr
        ⟨fun hwT ↦ (mem_layerTwo_iff.mp hz₃).2 ⟨w₂, hwT, hw₂_adj⟩, d, hsub₂₃ hd, hdw⟩
    have hne_c₁ : c₁ w₁ ≠ c₁ w₂ := by
      rw [hc₁_eq w₁ hw₁_N₁ ⟨z, hz₃, hw₁_adj⟩, hc₁_eq w₂ hw₂_N₁ ⟨z, hz₃, hw₂_adj⟩]; exact hne_c₀
    exact (lt_or_gt_of_ne hne_c₁).elim
      (fun hlt ↦ ⟨w₁, hw₁_N₁, w₂, hw₂_N₁, hw₁_adj, hw₂_adj, hlt⟩)
      (fun hgt ↦ ⟨w₂, hw₂_N₁, w₁, hw₁_N₁, hw₂_adj, hw₁_adj, hgt⟩)
  · have hT₂_pos : 1 ≤ T₂.verts.card := Finset.card_pos.mpr T₂.nonempty
    have hN2_univ : (layerTwo G T₂.verts).card ≤ Fintype.card V := Finset.card_le_univ _
    have hsub3 : T₃.verts.card - 1 ≤ (T₂.verts.card - 1) + 2 * Z.card := by omega
    calc
      (T₃.verts.card - 1) * (G.oreCommonMin + 2)
          ≤ (T₂.verts.card - 1) * (G.oreCommonMin + 2) + 2 * Z.card * (G.oreCommonMin + 2) := by
            rw [← add_mul]; exact Nat.mul_le_mul_right _ hsub3
      _ ≤ 6 * (Fintype.card V - (layerTwo G T₂.verts).card) + 6 * (layerTwo G T₂.verts).card :=
            add_le_add hsize₂ hc₀_Z
      _ = 6 * Fintype.card V := by rw [← Nat.mul_add, Nat.sub_add_cancel hN2_univ]

private def auxA (i : Fin 4) : Fin 8 := ⟨i.val, by omega⟩

private def auxCross (k : Fin 4) : Fin 8 := ⟨k.val + 4, by omega⟩

private abbrev auxG : Fin 8 := 7

private lemma auxCross_ne_auxA (k i : Fin 4) : auxCross k ≠ auxA i := by
  intro h; have := congrArg Fin.val h; simp [auxCross, auxA] at this; omega

private lemma auxA_ne_auxG (i : Fin 4) : auxA i ≠ auxG := by
  intro h; have := congrArg Fin.val h; simp [auxA, auxG] at this; omega

private lemma auxA_inj {i j : Fin 4} (h : auxA i = auxA j) : i = j :=
  Fin.ext (by simpa [auxA] using congrArg Fin.val h)

private lemma auxCross_inj {i j : Fin 4} (h : auxCross i = auxCross j) : i = j :=
  Fin.ext (by have := congrArg Fin.val h; simp [auxCross] at this; omega)

omit [Fintype V] in
private lemma join_through_domTree {G : SimpleGraph V} {α : Type*} (T₃ : DomTree G)
    (lbl : G.EdgeLabeling (T₃.tree.edgeSet ⊕ α))
    (hlbl_tree : ∀ (e : T₃.tree.edgeSet), lbl ((Hom.ofLE T₃.le).mapEdgeSet e) = .inl e)
    {u v d₁ d₂ : V} (hd₁ : d₁ ∈ T₃.verts) (hd₂ : d₂ ∈ T₃.verts)
    (pu : G.Walk u d₁) (pv : G.Walk d₂ v) (Su Sv : Set α)
    (hpu_rb : pu.IsRainbow lbl) (hpv_rb : pv.IsRainbow lbl)
    (hpu_col : ∀ col ∈ pu.edgeList.map (lbl ·), ∃ s ∈ Su, col = .inr s)
    (hpv_col : ∀ col ∈ pv.edgeList.map (lbl ·), ∃ s ∈ Sv, col = .inr s)
    (hdisj : Disjoint Su Sv) : ∃ p : G.Walk u v, p.IsRainbow lbl := by
  classical
  obtain ⟨pt, hpt_path⟩ := (T₃.reach_verts hd₁ hd₂).exists_isPath
  let ptG : G.Walk d₁ d₂ := pt.mapLe T₃.le
  have hpt_map : ptG.edgeList.map (lbl ·) = pt.edgeList.map Sum.inl := by
    rw [Walk.edgeList_mapLe, List.map_map]; exact List.map_congr_left fun e _ ↦ hlbl_tree e
  have hpt_rb : ptG.IsRainbow lbl := by
    rw [Walk.isRainbow_iff, hpt_map, List.nodup_map_iff Sum.inl_injective,
      ← List.nodup_map_iff Subtype.val_injective, Walk.edgeList_map_val]
    exact hpt_path.isTrail.edges_nodup
  refine ⟨(pu.append ptG).append pv, ?_⟩
  rw [Walk.isRainbow_append, Walk.isRainbow_append]
  refine ⟨⟨hpu_rb, hpt_rb, fun col hc₁ hc₂ ↦ ?_⟩, hpv_rb, fun col hc₁ hc₂ ↦ ?_⟩
  · obtain ⟨_, _, rfl⟩ := hpu_col col hc₁
    rw [hpt_map, List.mem_map] at hc₂; obtain ⟨_, _, hcontra⟩ := hc₂; cases hcontra
  · rw [Walk.edgeList_append, List.map_append, List.mem_append] at hc₁
    obtain ⟨s₂, hs₂, rfl⟩ := hpv_col col hc₂
    rcases hc₁ with hc_pu | hc_pt
    · obtain ⟨s₁, hs₁, heq⟩ := hpu_col (.inr s₂) hc_pu
      cases heq; exact Set.disjoint_left.mp hdisj hs₁ hs₂
    · rw [hpt_map, List.mem_map] at hc_pt; obtain ⟨_, _, hcontra⟩ := hc_pt; cases hcontra

private lemma isKRainbowConnected_of_goodDomTree {G : SimpleGraph V}
    (T₃ : DomTree G) (c₁ : V → Fin 4)
    (hN₂ : ∀ z ∈ layerTwo G T₃.verts, ∃ w₁ ∈ layerOne G T₃.verts, ∃ w₂ ∈ layerOne G T₃.verts,
      G.Adj w₁ z ∧ G.Adj w₂ z ∧ c₁ w₁ < c₁ w₂)
    (hN₁ : ∀ u ∈ layerOne G T₃.verts,
      (∃ d₁ ∈ T₃.verts, ∃ d₂ ∈ T₃.verts, d₁ ≠ d₂ ∧ G.Adj u d₁ ∧ G.Adj u d₂) ∨
      (∃ w ∈ layerOne G T₃.verts, G.Adj u w ∧ c₁ w ≠ c₁ u) ∨
      (∃ z ∈ layerTwo G T₃.verts, G.Adj u z)) :
    G.IsKRainbowConnected (T₃.verts.card - 1 + 8) := by
  classical
  have : Fintype T₃.tree.edgeSet := Fintype.ofFinite T₃.tree.edgeSet
  let N₁ := layerOne G T₃.verts; let N₂ := layerTwo G T₃.verts
  have hpart : ∀ v : V, v ∈ T₃.verts ∨ v ∈ N₁ ∨ v ∈ N₂ := fun v ↦
    if hvT : v ∈ T₃.verts then Or.inl hvT
    else if hvN₁ : ∃ d ∈ T₃.verts, G.Adj d v then Or.inr (Or.inl (mem_layerOne_iff.mpr ⟨hvT, hvN₁⟩))
    else Or.inr (Or.inr (mem_layerTwo_iff.mpr ⟨hvT, hvN₁⟩))
  let parent (u : V) (hu : u ∈ N₁) : V := Classical.choose (mem_layerOne_iff.mp hu).2
  have parent_spec : ∀ (u : V) (hu : u ∈ N₁), parent u hu ∈ T₃.verts ∧ G.Adj (parent u hu) u :=
    fun u hu ↦ Classical.choose_spec (mem_layerOne_iff.mp hu).2
  let edgeFun (x y : V) : T₃.tree.edgeSet ⊕ Fin 8 :=
    if htree : T₃.tree.Adj x y then .inl ⟨s(x, y), htree⟩
    else if hxN₁ : x ∈ N₁ then
      if y ∈ T₃.verts then if y = parent x hxN₁ then .inr (auxA (c₁ x)) else .inr auxG
      else if y ∈ N₂ then .inr (auxCross (c₁ x)) else .inr auxG
    else if hyN₁ : y ∈ N₁ then
      if x ∈ T₃.verts then if x = parent y hyN₁ then .inr (auxA (c₁ y)) else .inr auxG
      else if x ∈ N₂ then .inr (auxCross (c₁ y)) else .inr auxG
    else .inr auxG
  have edgeFun_symm : ∀ x y : V, edgeFun x y = edgeFun y x := fun x y ↦ by
    by_cases ht : T₃.tree.Adj x y
    · simp only [edgeFun, ht, ht.symm, dite_true]; exact congrArg Sum.inl (Subtype.ext Sym2.eq_swap)
    · have ht' : ¬ T₃.tree.Adj y x := fun h ↦ ht h.symm
      simp only [edgeFun, ht, ht', dite_false]
      by_cases hx1 : x ∈ N₁ <;> by_cases hy1 : y ∈ N₁
      · have hx2 : x ∉ N₂ := fun h ↦ (mem_layerTwo_iff.mp h).2 (mem_layerOne_iff.mp hx1).2
        have hy2 : y ∉ N₂ := fun h ↦ (mem_layerTwo_iff.mp h).2 (mem_layerOne_iff.mp hy1).2
        simp [hx1, hy1, (mem_layerOne_iff.mp hx1).1, (mem_layerOne_iff.mp hy1).1, hx2, hy2]
      · simp [hx1, hy1]
      · simp [hx1, hy1]
      · simp [hx1, hy1]
  let lbl : G.EdgeLabeling (T₃.tree.edgeSet ⊕ Fin 8) :=
    EdgeLabeling.ofSym2 G (Sym2.lift ⟨edgeFun, edgeFun_symm⟩)
  have hlbl_apply : ∀ {x y : V} (h : G.Adj x y), lbl ⟨s(x, y), h⟩ = edgeFun x y := fun _ ↦ rfl
  have hlbl_tree : ∀ (e : T₃.tree.edgeSet), lbl ((Hom.ofLE T₃.le).mapEdgeSet e) = .inl e := by
    rintro ⟨e, he⟩; induction e using Sym2.ind with | _ x y =>
      have ht : T₃.tree.Adj x y := he
      change lbl ⟨Sym2.map id s(x, y), _⟩ = .inl ⟨s(x, y), he⟩
      simp [lbl, EdgeLabeling.ofSym2_apply, edgeFun, ht]
  have hnt_N₁ : ∀ {u z : V}, u ∈ N₁ → ¬ T₃.tree.Adj u z := fun hu ht ↦
    (mem_layerOne_iff.mp hu).1 (T₃.support_adj ht).1
  have hlbl_parent : ∀ (u : V) (hu : u ∈ N₁),
      lbl ⟨s(u, parent u hu), (parent_spec u hu).2.symm⟩ = .inr (auxA (c₁ u)) := fun u hu ↦ by
    simp [hlbl_apply, edgeFun, hnt_N₁ hu, hu, (parent_spec u hu).1]
  have hlbl_other_dom : ∀ {u d : V} (hu : u ∈ N₁) (hd : d ∈ T₃.verts) (hne : d ≠ parent u hu)
      (hadj : G.Adj u d), lbl ⟨s(u, d), hadj⟩ = .inr auxG := fun hu hd hne _ ↦ by
    simp [hlbl_apply, edgeFun, hnt_N₁ hu, hu, hd, hne]
  have hlbl_N₁_N₁ : ∀ {u w : V} (hu : u ∈ N₁) (hw : w ∈ N₁) (hadj : G.Adj u w),
      lbl ⟨s(u, w), hadj⟩ = .inr auxG := by
    intro u w hu hw hadj
    have hw2 : w ∉ N₂ := fun h ↦ (mem_layerTwo_iff.mp h).2 (mem_layerOne_iff.mp hw).2
    simp [hlbl_apply, edgeFun, hnt_N₁ hu, hu, (mem_layerOne_iff.mp hw).1, hw2]
  have hlbl_cross : ∀ {w z : V} (hw : w ∈ N₁) (hz : z ∈ N₂) (hadj : G.Adj w z),
      lbl ⟨s(w, z), hadj⟩ = .inr (auxCross (c₁ w)) := fun hw hz _ ↦ by
    simp [hlbl_apply, edgeFun, hnt_N₁ hw, hw, (mem_layerTwo_iff.mp hz).1, hz]
  have hrev_col : ∀ {x y : V} {p : G.Walk x y} {S : Set (Fin 8)},
      (∀ col ∈ p.edgeList.map (lbl ·), ∃ s ∈ S, col = .inr s) →
      ∀ col ∈ p.reverse.edgeList.map (lbl ·), ∃ s ∈ S, col = .inr s := fun hp col hcol ↦ by
    rw [Walk.edgeList_reverse, List.map_reverse, List.mem_reverse] at hcol; exact hp col hcol
  have hdirect_N₁ : ∀ (u : V) (hu : u ∈ N₁), ∃ (d : V) (_ : d ∈ T₃.verts) (p : G.Walk u d),
      p.IsRainbow lbl ∧ ∀ col ∈ p.edgeList.map (lbl ·),
        ∃ s ∈ ({auxA (c₁ u)} : Set (Fin 8)), col = .inr s := fun u hu ↦
    ⟨parent u hu, (parent_spec u hu).1, (parent_spec u hu).2.symm.toWalk,
      Walk.isRainbow_toWalk _ _, by simp [Adj.toWalk, hlbl_parent u hu]⟩
  have h2step_N₂ : ∀ {z w : V} (hz : z ∈ N₂) (hw : w ∈ N₁) (hadj : G.Adj w z),
      ∃ (d : V) (_ : d ∈ T₃.verts) (p : G.Walk z d), p.IsRainbow lbl ∧
        ∀ col ∈ p.edgeList.map (lbl ·),
          ∃ s ∈ ({auxCross (c₁ w), auxA (c₁ w)} : Set (Fin 8)), col = .inr s := by
    intro z w hz hw hadj
    let hp := (parent_spec w hw).2.symm
    let p : G.Walk z (parent w hw) := Walk.cons hadj.symm hp.toWalk
    have hc1 : lbl ⟨s(z, w), hadj.symm⟩ = .inr (auxCross (c₁ w)) := by
      simpa [Sym2.eq_swap] using hlbl_cross hw hz hadj
    have hc2 := hlbl_parent w hw
    refine ⟨parent w hw, (parent_spec w hw).1, p,
      (Walk.isRainbow_cons_toWalk_iff _ _ _).mpr (hc1 ▸ hc2 ▸
        fun h ↦ auxCross_ne_auxA _ _ (Sum.inr.inj h)), fun col hcol ↦ ?_⟩
    simp only [p, Adj.toWalk, Walk.edgeList_cons, Walk.edgeList_nil, List.map_cons,
      List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hcol
    exact hcol.elim (fun h ↦ ⟨auxCross (c₁ w), by simp, h ▸ hc1⟩)
      (fun h ↦ ⟨auxA (c₁ w), by simp, h ▸ hc2⟩)
  have haux_N₁ : ∀ (u : V) (hu : u ∈ N₁),
      ∃ (d : V) (_ : d ∈ T₃.verts) (p : G.Walk u d) (Su : Set (Fin 8)), p.IsRainbow lbl ∧
        (∀ col ∈ p.edgeList.map (lbl ·), ∃ s ∈ Su, col = .inr s) ∧ auxA (c₁ u) ∉ Su := by
    intro u hu
    rcases hN₁ u hu with ⟨d₁, hd₁, d₂, hd₂, hne_d, hud₁, hud₂⟩ | ⟨w, hwN₁, huw, hcw⟩ |
        ⟨z, hzN₂, huz⟩
    · have hdiff : d₁ ≠ parent u hu ∨ d₂ ≠ parent u hu := by
        by_contra hall; push Not at hall; exact hne_d (hall.1.trans hall.2.symm)
      exact hdiff.elim
        (fun hd_ne ↦ ⟨d₁, hd₁, hud₁.toWalk, {auxG}, Walk.isRainbow_toWalk _ _,
          by simp [Adj.toWalk, hlbl_other_dom hu hd₁ hd_ne hud₁], by simp [auxA_ne_auxG]⟩)
        (fun hd_ne ↦ ⟨d₂, hd₂, hud₂.toWalk, {auxG}, Walk.isRainbow_toWalk _ _,
          by simp [Adj.toWalk, hlbl_other_dom hu hd₂ hd_ne hud₂], by simp [auxA_ne_auxG]⟩)
    · let hp := (parent_spec w hwN₁).2.symm
      let p : G.Walk u (parent w hwN₁) := Walk.cons huw hp.toWalk
      have hc1 := hlbl_N₁_N₁ hu hwN₁ huw; have hc2 := hlbl_parent w hwN₁
      refine ⟨parent w hwN₁, (parent_spec w hwN₁).1, p, {auxG, auxA (c₁ w)},
        (Walk.isRainbow_cons_toWalk_iff _ _ _).mpr
          (hc1 ▸ hc2 ▸ fun h ↦ auxA_ne_auxG _ (Sum.inr.inj h).symm), fun col hcol ↦ ?_,
        fun hmem ↦ (Set.mem_insert_iff.mp hmem).elim (auxA_ne_auxG _)
          (fun h ↦ hcw (auxA_inj (Set.mem_singleton_iff.mp h)).symm)⟩
      simp only [p, Adj.toWalk, Walk.edgeList_cons, Walk.edgeList_nil, List.map_cons,
        List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hcol
      exact hcol.elim (fun h ↦ ⟨auxG, by simp, h ▸ hc1⟩) (fun h ↦ ⟨auxA (c₁ w), by simp, h ▸ hc2⟩)
    · obtain ⟨w₁, hw₁N₁, w₂, hw₂N₁, hw₁z, hw₂z, hlt_w⟩ := hN₂ z hzN₂
      obtain ⟨w, hwN₁, hwz, hcw⟩ : ∃ w ∈ N₁, G.Adj w z ∧ c₁ w ≠ c₁ u :=
        if h1 : c₁ w₁ = c₁ u then ⟨w₂, hw₂N₁, hw₂z, fun h2 ↦ (ne_of_lt hlt_w) (h1.trans h2.symm)⟩
        else ⟨w₁, hw₁N₁, hw₁z, h1⟩
      let hp := (parent_spec w hwN₁).2.symm
      let p : G.Walk u (parent w hwN₁) := Walk.cons huz (Walk.cons hwz.symm hp.toWalk)
      have hc1 := hlbl_cross hu hzN₂ huz
      have hc2 : lbl ⟨s(z, w), hwz.symm⟩ = .inr (auxCross (c₁ w)) := by
        simpa [Sym2.eq_swap] using hlbl_cross hwN₁ hzN₂ hwz
      have hc3 := hlbl_parent w hwN₁
      refine ⟨parent w hwN₁, (parent_spec w hwN₁).1, p,
        {auxCross (c₁ u), auxCross (c₁ w), auxA (c₁ w)}, ?_, fun col hcol ↦ ?_, ?_⟩
      · rw [Walk.isRainbow_cons, Walk.isRainbow_cons_toWalk_iff]
        simp only [Adj.toWalk, Walk.edgeList_cons, Walk.edgeList_nil, List.map_cons, List.map_nil,
          List.mem_cons, List.not_mem_nil, or_false, hc1, hc2, hc3]
        exact ⟨fun hmem ↦ hmem.elim (fun h12 ↦ hcw (auxCross_inj (Sum.inr.inj h12)).symm)
          (fun h13 ↦ auxCross_ne_auxA _ _ (Sum.inr.inj h13)),
          fun h ↦ auxCross_ne_auxA _ _ (Sum.inr.inj h)⟩
      · simp only [p, Adj.toWalk, Walk.edgeList_cons, Walk.edgeList_nil, List.map_cons,
          List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hcol
        rcases hcol with rfl | rfl | rfl
        · exact ⟨auxCross (c₁ u), by simp, hc1⟩
        · exact ⟨auxCross (c₁ w), by simp, hc2⟩
        · exact ⟨auxA (c₁ w), by simp, hc3⟩
      · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
        exact ⟨fun h ↦ auxCross_ne_auxA _ _ h.symm, fun h ↦ auxCross_ne_auxA _ _ h.symm,
          fun h ↦ hcw (auxA_inj h).symm⟩
  have hrc_lbl : G.IsRainbowConnectedColoring lbl := by
    have hsymm : ∀ {x y : V}, (∃ p : G.Walk x y, p.IsRainbow lbl) →
        ∃ p : G.Walk y x, p.IsRainbow lbl := fun ⟨p, hp⟩ ↦ ⟨p.reverse, hp.reverse⟩
    have hjoin_T : ∀ {u v : V}, u ∈ T₃.verts → v ≠ u → ∃ p : G.Walk u v, p.IsRainbow lbl :=
      fun {u v} hu _ ↦ by
        rcases hpart v with hvT | hvN₁ | hvN₂
        · exact join_through_domTree T₃ lbl hlbl_tree hu hvT Walk.nil Walk.nil ∅ ∅
            (Walk.isRainbow_nil _) (Walk.isRainbow_nil _) (by simp) (by simp) disjoint_bot_left
        · obtain ⟨dv, hdv, pv, hpv_rb, hpv_col⟩ := hdirect_N₁ v hvN₁
          exact join_through_domTree T₃ lbl hlbl_tree hu hdv Walk.nil pv.reverse ∅ {auxA (c₁ v)}
            (Walk.isRainbow_nil _) hpv_rb.reverse (by simp) (hrev_col hpv_col) disjoint_bot_left
        · obtain ⟨w₁, hw₁N₁, _, _, hw₁v, _, _⟩ := hN₂ v hvN₂
          obtain ⟨dv, hdv, pv, hpv_rb, hpv_col⟩ := h2step_N₂ hvN₂ hw₁N₁ hw₁v
          exact join_through_domTree T₃ lbl hlbl_tree hu hdv Walk.nil pv.reverse ∅
            {auxCross (c₁ w₁), auxA (c₁ w₁)} (Walk.isRainbow_nil _) hpv_rb.reverse
            (by simp) (hrev_col hpv_col) disjoint_bot_left
    have hjoin_N₁_N₂ : ∀ {u z : V}, u ∈ N₁ → z ∈ N₂ → ∃ p : G.Walk u z, p.IsRainbow lbl :=
      fun {u z} hu hz ↦ by
        obtain ⟨w₁, hw₁N₁, w₂, hw₂N₁, hw₁z, hw₂z, hlt_w⟩ := hN₂ z hz
        obtain ⟨w, hwN₁, hwz, hcw⟩ : ∃ w ∈ N₁, G.Adj w z ∧ c₁ w ≠ c₁ u :=
          if h1 : c₁ w₁ = c₁ u then ⟨w₂, hw₂N₁, hw₂z, fun h2 ↦ (ne_of_lt hlt_w) (h1.trans h2.symm)⟩
          else ⟨w₁, hw₁N₁, hw₁z, h1⟩
        obtain ⟨du, hdu, pu, hpu_rb, hpu_col⟩ := hdirect_N₁ u hu
        obtain ⟨dz, hdz, pz, hpz_rb, hpz_col⟩ := h2step_N₂ hz hwN₁ hwz
        refine join_through_domTree T₃ lbl hlbl_tree hdu hdz pu pz.reverse
          {auxA (c₁ u)} {auxCross (c₁ w), auxA (c₁ w)} hpu_rb hpz_rb.reverse hpu_col
          (hrev_col hpz_col) ?_
        rw [Set.disjoint_singleton_left, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
        exact ⟨fun h ↦ auxCross_ne_auxA _ _ h.symm, fun h ↦ hcw (auxA_inj h).symm⟩
    intro u v huv
    rcases hpart u with huT | huN₁ | huN₂
    · exact hjoin_T huT huv.symm
    · rcases hpart v with hvT | hvN₁ | hvN₂
      · exact hsymm (hjoin_T hvT huv)
      · by_cases hcu : c₁ u = c₁ v
        · obtain ⟨du, hdu, pu, Su, hpu_rb, hpu_col, hnot_Su⟩ := haux_N₁ u huN₁
          obtain ⟨dv, hdv, pv, hpv_rb, hpv_col⟩ := hdirect_N₁ v hvN₁
          exact join_through_domTree T₃ lbl hlbl_tree hdu hdv pu pv.reverse Su {auxA (c₁ v)}
            hpu_rb hpv_rb.reverse hpu_col (hrev_col hpv_col)
            (Set.disjoint_singleton_right.mpr (hcu ▸ hnot_Su))
        · obtain ⟨du, hdu, pu, hpu_rb, hpu_col⟩ := hdirect_N₁ u huN₁
          obtain ⟨dv, hdv, pv, hpv_rb, hpv_col⟩ := hdirect_N₁ v hvN₁
          exact join_through_domTree T₃ lbl hlbl_tree hdu hdv pu pv.reverse {auxA (c₁ u)}
            {auxA (c₁ v)} hpu_rb hpv_rb.reverse hpu_col (hrev_col hpv_col)
            (Set.disjoint_singleton.mpr fun h ↦ hcu (auxA_inj h))
      · exact hjoin_N₁_N₂ huN₁ hvN₂
    · rcases hpart v with hvT | hvN₁ | hvN₂
      · exact hsymm (hjoin_T hvT huv)
      · exact hsymm (hjoin_N₁_N₂ hvN₁ huN₂)
      · obtain ⟨wu₁, hwu₁, wu₂, hwu₂, hwu₁_adj, hwu₂_adj, hlt_u⟩ := hN₂ u huN₂
        obtain ⟨wv₁, hwv₁, wv₂, hwv₂, hwv₁_adj, hwv₂_adj, hlt_v⟩ := hN₂ v hvN₂
        have hpair_N₂ : ∀ {x y wx wy : V}, x ∈ N₂ → y ∈ N₂ → wx ∈ N₁ → wy ∈ N₁ →
            G.Adj wx x → G.Adj wy y → c₁ wx ≠ c₁ wy → ∃ p : G.Walk x y, p.IsRainbow lbl := by
          intro x y wx wy hx hy hwx hwy hx_adj hy_adj hc_ne
          obtain ⟨dx, hdx, px, hpx_rb, hpx_col⟩ := h2step_N₂ hx hwx hx_adj
          obtain ⟨dy, hdy, py, hpy_rb, hpy_col⟩ := h2step_N₂ hy hwy hy_adj
          refine join_through_domTree T₃ lbl hlbl_tree hdx hdy px py.reverse
            {auxCross (c₁ wx), auxA (c₁ wx)} {auxCross (c₁ wy), auxA (c₁ wy)}
            hpx_rb hpy_rb.reverse hpx_col (hrev_col hpy_col) ?_
          rw [Set.disjoint_left]; rintro _ (rfl | rfl) (h1 | h2)
          · exact hc_ne (auxCross_inj h1)
          · exact auxCross_ne_auxA _ _ h2
          · exact auxCross_ne_auxA _ _ h1.symm
          · exact hc_ne (auxA_inj h2)
        exact if hc_eq : c₁ wu₁ = c₁ wv₂ then hsymm (hpair_N₂ hvN₂ huN₂ hwv₁ hwu₂ hwv₁_adj hwu₂_adj
          (ne_of_lt (lt_trans hlt_v (hc_eq.symm ▸ hlt_u))))
          else hpair_N₂ huN₂ hvN₂ hwu₁ hwv₂ hwu₁_adj hwv₂_adj hc_eq
  have hcard_pal : Fintype.card (T₃.tree.edgeSet ⊕ Fin 8) = T₃.verts.card - 1 + 8 := by
    have h1 := Set.fintypeCard_eq_ncard T₃.tree.edgeSet; have h2 := T₃.edge_card
    rw [Fintype.card_sum, Fintype.card_fin]; omega
  exact hcard_pal ▸ hrc_lbl.isKRainbowConnected

end GreedyDominatingTree

/-! ### Dong–Li Ore-Type Upper Bound -/

section DongLiBound

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- **Dong–Li Ore-type upper bound (`IsKRainbowConnected` form)**: every connected non-complete
finite simple graph `G` is `(6 * Fintype.card V / (G.oreCommonMin + 2) + 8)`-rainbow-connected. -/
theorem isKRainbowConnected_oreCommonMin (hconn : G.Connected) (hntop : G ≠ ⊤) :
    G.IsKRainbowConnected (6 * Fintype.card V / (G.oreCommonMin + 2) + 8) := by
  by_cases hσ : G.oreCommonMin ≤ 4
  · have hdiv : Fintype.card V ≤ 6 * Fintype.card V / (G.oreCommonMin + 2) := by
      have h1 : Fintype.card V * (G.oreCommonMin + 2) ≤ Fintype.card V * 6 :=
        Nat.mul_le_mul_left _ (by omega)
      exact (Nat.le_div_iff_mul_le (by omega)).mpr (by linarith)
    exact hconn.isKRainbowConnected_card_sub_one.mono (by omega)
  · obtain ⟨T₃, c₁, _, hN₂, hN₁, hsize⟩ := buildGoodDomTree hconn hntop (by omega)
    exact (isKRainbowConnected_of_goodDomTree T₃ c₁ hN₂ hN₁).mono
      (Nat.add_le_add_right ((Nat.le_div_iff_mul_le (by omega)).mpr hsize) 8)

/-- **Dong–Li (2013) Ore-type upper bound on rainbow connection number**: for any connected
non-complete finite simple graph `G`,
`(G.rainbowConnectionNumber.toNat : ℝ) ≤ 6 * |V| / (σ₂(G) + 2) + 8`. -/
theorem rainbowConnectionNumber_le_of_oreCommonMin (hconn : G.Connected) (hntop : G ≠ ⊤) :
    (G.rainbowConnectionNumber.toNat : ℝ) ≤
      6 * (Fintype.card V : ℝ) / ((G.oreCommonMin : ℝ) + 2) + 8 := by
  by_cases hσ : G.oreCommonMin ≤ 4
  · exact real_bound_of_oreCommonMin_le_four hconn hσ
  · have hk := isKRainbowConnected_oreCommonMin hconn hntop
    have hne : G.rainbowConnectionNumber ≠ ⊤ :=
      rainbowConnectionNumber_ne_top_iff_preconnected.mpr hconn.preconnected
    have hle_nat : G.rainbowConnectionNumber.toNat ≤
        6 * Fintype.card V / (G.oreCommonMin + 2) + 8 := by
      have hle_enat := rainbowConnectionNumber_le_iff_isKRainbowConnected.mpr hk
      rw [← ENat.natCast_toNat hne, Nat.cast_le] at hle_enat; exact hle_enat
    have h1 : (G.rainbowConnectionNumber.toNat : ℝ) ≤
        ((6 * Fintype.card V / (G.oreCommonMin + 2) : ℕ) : ℝ) + 8 := by exact_mod_cast hle_nat
    have hdiv_le : ((6 * Fintype.card V / (G.oreCommonMin + 2) : ℕ) : ℝ) ≤
        6 * (Fintype.card V : ℝ) / ((G.oreCommonMin : ℝ) + 2) := by
      rw [le_div_iff₀ (by positivity)]
      exact_mod_cast Nat.div_mul_le_self (6 * Fintype.card V) (G.oreCommonMin + 2)
    linarith

/-- Unconditional Dong–Li bound covering complete and non-complete connected finite graphs:
`(G.rainbowConnectionNumber.toNat : ℝ) ≤ 6 * |V| / (σ₂(G) + 2) + 8` (for `G = ⊤`, `rc ≤ 1 ≤ 8`). -/
theorem rainbowConnectionNumber_toNat_le_top_or_oreCommonMin (hconn : G.Connected) :
    (G.rainbowConnectionNumber.toNat : ℝ) ≤
      6 * (Fintype.card V : ℝ) / ((G.oreCommonMin : ℝ) + 2) + 8 := by
  by_cases htop : G = ⊤
  · subst htop
    have h1 : (((⊤ : SimpleGraph V).rainbowConnectionNumber.toNat : ℕ) : ℝ) ≤ 1 := by
      by_cases hnt : Nontrivial V <;> [simp; (have := not_nontrivial_iff_subsingleton.mp hnt; simp)]
    have hpos : (0 : ℝ) ≤
        6 * (Fintype.card V : ℝ) / (((⊤ : SimpleGraph V).oreCommonMin : ℝ) + 2) := by positivity
    linarith
  · exact rainbowConnectionNumber_le_of_oreCommonMin hconn htop

end DongLiBound

/-! ### Concrete Evaluations and Witnesses on `C_5` and `P_4` -/

section ConcreteWitnesses

/-- The $5$-cycle `cycleGraph 5` has minimum non-adjacent degree sum `oreCommonMin = 4`. -/
theorem oreCommonMin_cycleGraph_five : (cycleGraph 5).oreCommonMin = 4 := by
  have hntop : cycleGraph 5 ≠ ⊤ := by rw [ne_eq, cycleGraph_eq_top_iff]; omega
  obtain ⟨u, v, _, _, hsum⟩ := exists_eq_oreCommonMin (G := cycleGraph 5) hntop
  have hu : (cycleGraph 5).degree u = 2 := cycleGraph_degree_three_le (n := 2)
  have hv : (cycleGraph 5).degree v = 2 := cycleGraph_degree_three_le (n := 2)
  omega

/-- Concrete non-vacuity and numerical witness for Dong–Li's bound on $C_5$: `cycleGraph 5` is
connected and non-complete with `oreCommonMin = 4` and `rc(C_5) = 3 ≤ 6 * 5 / (4 + 2) + 8 = 13`. -/
theorem rainbowOreBound_witness_cycleGraph_five :
    (cycleGraph 5).Connected ∧ (cycleGraph 5) ≠ ⊤ ∧ (cycleGraph 5).oreCommonMin = 4 ∧
      ((cycleGraph 5).rainbowConnectionNumber.toNat : ℝ) ≤
        6 * (Fintype.card (Fin 5) : ℝ) / (((cycleGraph 5).oreCommonMin : ℝ) + 2) + 8 := by
  have hconn : (cycleGraph 5).Connected :=
    (connected_pathGraph_add_one 4).mono pathGraph_le_cycleGraph
  have hntop : cycleGraph 5 ≠ ⊤ := by rw [ne_eq, cycleGraph_eq_top_iff]; omega
  exact ⟨hconn, hntop, oreCommonMin_cycleGraph_five,
    rainbowConnectionNumber_le_of_oreCommonMin hconn hntop⟩

/-- The $4$-vertex path `pathGraph 4` has minimum non-adjacent degree sum `oreCommonMin = 2`
(attained at its two degree-$1$ endpoints `0` and `3`). -/
theorem oreCommonMin_pathGraph_four : (pathGraph 4).oreCommonMin = 2 := by
  refine le_antisymm ?_ ?_
  · have hle := oreCommonMin_le (G := pathGraph 4) (u := (0 : Fin 4)) (v := 3)
      (by decide) (by decide)
    have hd0 : (pathGraph 4).degree 0 = 1 := by decide
    have hd3 : (pathGraph 4).degree 3 = 1 := by decide
    omega
  · have hntop : pathGraph 4 ≠ ⊤ := fun htop ↦
      absurd (htop ▸ (by decide : (⊤ : SimpleGraph (Fin 4)).Adj 0 3)) (by decide)
    obtain ⟨u, v, _, _, hsum⟩ := exists_eq_oreCommonMin (G := pathGraph 4) hntop
    have hdeg1 : ∀ x : Fin 4, 1 ≤ (pathGraph 4).degree x := by decide
    have hu := hdeg1 u; have hv := hdeg1 v; omega

/-- Exact rainbow connection number of the $4$-vertex path:
`(pathGraph 4).rainbowConnectionNumber = 3`. -/
theorem rainbowConnectionNumber_pathGraph_four : (pathGraph 4).rainbowConnectionNumber = 3 := by
  rw [show (3 : ℕ∞) = ((2 : ℕ) : ℕ∞) + 1 by rfl, rainbowConnectionNumber_eq_add_one_iff]
  refine ⟨by simpa using (connected_pathGraph_add_one 3).isKRainbowConnected_card_sub_one,
    fun ⟨c, hc⟩ ↦ ?_⟩
  obtain ⟨p, hp⟩ := isRainbowConnectedColoring_iff.mp hc (show (0 : Fin 4) ≠ 3 by decide)
  have hlen_le : p.length ≤ 2 := by simpa using hp.length_le_card_of_fintype
  have hno2 : ∀ w : Fin 4, ¬ ((pathGraph 4).Adj 0 w ∧ (pathGraph 4).Adj w 3) := by decide
  have hgt2 : 2 < (pathGraph 4).edist 0 3 := by
    rw [two_lt_edist_iff]
    refine ⟨by decide, by decide, Set.eq_empty_iff_forall_notMem.mpr fun w hw ↦ ?_⟩
    rw [mem_commonNeighbors] at hw; exact hno2 w ⟨hw.1, hw.2.symm⟩
  have h3le : 3 ≤ p.length := Nat.cast_le.mp ((Order.add_one_le_of_lt hgt2).trans p.edist_le)
  omega

/-- Concrete non-vacuity and numerical witness for Dong–Li's bound on $P_4$: `pathGraph 4` is
connected and non-complete with `oreCommonMin = 2` and `rc(P_4) = 3 ≤ 6 * 4 / (2 + 2) + 8 = 14`. -/
theorem rainbowOreBound_witness_pathGraph_four :
    (pathGraph 4).Connected ∧ (pathGraph 4) ≠ ⊤ ∧ (pathGraph 4).oreCommonMin = 2 ∧
      ((pathGraph 4).rainbowConnectionNumber.toNat : ℝ) ≤
        6 * (Fintype.card (Fin 4) : ℝ) / (((pathGraph 4).oreCommonMin : ℝ) + 2) + 8 := by
  have hconn : (pathGraph 4).Connected := connected_pathGraph_add_one 3
  have hntop : pathGraph 4 ≠ ⊤ := fun htop ↦
    absurd (htop ▸ (by decide : (⊤ : SimpleGraph (Fin 4)).Adj 0 3)) (by decide)
  exact ⟨hconn, hntop, oreCommonMin_pathGraph_four,
    rainbowConnectionNumber_le_of_oreCommonMin hconn hntop⟩

end ConcreteWitnesses

end SimpleGraph
