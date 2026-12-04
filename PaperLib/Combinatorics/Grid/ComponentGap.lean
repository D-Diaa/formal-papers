module

public import PaperLib.Combinatorics.Grid.BoundaryConnectivity
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
public import Mathlib.Data.Fin.VecNotation

import Mathlib.Tactic.FinCases

/-!
# Bounded-Hop Bridging Connectedness, Component Gap, and Translated-Cluster Separation

This module develops bounded-hop bridging graphs, $k$-gap connectedness, and the minimum bridging
gap invariant `Combinatorics.Grid.bridgingGap` on arbitrary simple graphs, establishes the exact
$\ell_\infty$ graph metric on `Combinatorics.Grid.intStarGraph`, and proves a translated-cluster
separation and bridging-gap lower bound theorem on $\mathbb{Z}^d$ (`Fin d → ℤ`) together with
sharp $\mathbb{Z}^2$ witnesses.

## Main declarations

- `Combinatorics.Grid.hopGraph`, `Combinatorics.Grid.hopGraph_adj_iff_dist`: the $m$-hop graph
  joining distinct vertices at walk distance at most $m$.
- `Combinatorics.Grid.IsGapConnected`,
  `Combinatorics.Grid.exists_connected_superset_of_isGapConnected`,
  `Combinatorics.Grid.isGapConnected_of_connected_bridging_superset`,
  `Combinatorics.Grid.isGapConnected_iff_exists_connected_superset`,
  `Combinatorics.Grid.not_isGapConnected_of_biPartition`: $k$-gap connectedness of a subset $P$,
  its characterization via connected bridging walk subgraphs/supersets, and the bipartition
  separation obstruction.
- `Combinatorics.Grid.bridgingGap`, `Combinatorics.Grid.bridgingGap_le_iff`,
  `Combinatorics.Grid.lt_bridgingGap_iff`, `Combinatorics.Grid.bridgingGap_eq_zero_iff`,
  `Combinatorics.Grid.bridgingGap_anti_graph`: minimum bridging gap of a finite subset in a
  connected graph.
- `Combinatorics.Grid.connected_intStarGraph`,
  `Combinatorics.Grid.intStarGraph_dist_eq_intLInfDist`,
  `Combinatorics.Grid.hopGraph_intStarGraph_adj`,
  `Combinatorics.Grid.hopGraph_intLatticeGraph_adj`: connectedness and exact $\ell_\infty$ metric of
  `Combinatorics.Grid.intStarGraph` and hop-adjacency characterizations on $\mathbb{Z}^d$.
- `Combinatorics.Grid.translateFinset`, `Combinatorics.Grid.translatedClusters`,
  `Combinatorics.Grid.pairwiseDisjoint_translateFinset`,
  `Combinatorics.Grid.card_translatedClusters_eq_mul`,
  `Combinatorics.Grid.le_intLInfDist_of_mem_translateFinset`,
  `Combinatorics.Grid.not_connected_induce_intStarGraph_translatedClusters`,
  `Combinatorics.Grid.le_bridgingGap_intStarGraph_translatedClusters`,
  `Combinatorics.Grid.le_bridgingGap_intLatticeGraph_translatedClusters`: translated-cluster
  disjointness, separation, disconnectedness, and bridging-gap lower bounds on $\mathbb{Z}^d$.
- `Combinatorics.Grid.witness_bridgingGap_intStarGraph_translatedClusters_eq`,
  `Combinatorics.Grid.witness_bridgingGap_diagonal_pair`: sharp $\mathbb{Z}^2$ witnesses.
-/

@[expose] public section

open SimpleGraph

namespace Combinatorics.Grid

section HopGraphAndGapConnectedness

/-- The $m$-hop graph on $V$ induced by a simple graph $G$, in which two distinct vertices $u, v$
are adjacent if and only if there is a $G$-walk from $u$ to $v$ of length at most $m$. -/
def hopGraph {V : Type*} (G : SimpleGraph V) (m : ℕ) : SimpleGraph V where
  Adj u v := u ≠ v ∧ ∃ w : G.Walk u v, w.length ≤ m
  symm.symm _ _ h :=
    ⟨h.1.symm, let ⟨w, hw⟩ := h.2; ⟨w.reverse, by rwa [Walk.length_reverse]⟩⟩
  loopless.irrefl _ h := h.1 rfl

/-- Definitional unfolding of `Combinatorics.Grid.hopGraph`. -/
lemma hopGraph_def {V : Type*} (G : SimpleGraph V) (m : ℕ) :
    hopGraph G m =
      { Adj := fun u v ↦ u ≠ v ∧ ∃ w : G.Walk u v, w.length ≤ m
        symm.symm := fun _ _ h ↦
          ⟨h.1.symm, let ⟨w, hw⟩ := h.2; ⟨w.reverse, by rwa [Walk.length_reverse]⟩⟩
        loopless.irrefl := fun _ h ↦ h.1 rfl } := rfl

/-- Adjacency in `Combinatorics.Grid.hopGraph` $G\;m$ means $u \ne v$ and there is a $G$-walk
from $u$ to $v$ of length at most $m$. -/
@[simp, grind =]
lemma hopGraph_adj {V : Type*} {G : SimpleGraph V} {m : ℕ} {u v : V} :
    (hopGraph G m).Adj u v ↔ u ≠ v ∧ ∃ w : G.Walk u v, w.length ≤ m := Iff.rfl

/-- The $0$-hop graph `Combinatorics.Grid.hopGraph` $G\;0$ is the empty graph $\bot$. -/
lemma hopGraph_zero {V : Type*} (G : SimpleGraph V) : hopGraph G 0 = ⊥ := by
  ext u v
  simp only [hopGraph_adj, bot_adj, iff_false, not_and, not_exists]
  intro hne w hw
  exact hne (Walk.eq_of_length_eq_zero (Nat.le_zero.mp hw))

/-- The $1$-hop graph `Combinatorics.Grid.hopGraph` $G\;1$ coincides with $G$. -/
lemma hopGraph_one {V : Type*} (G : SimpleGraph V) : hopGraph G 1 = G := by
  ext u v
  rw [hopGraph_adj]
  constructor
  · rintro ⟨hne, w, hw⟩
    have hpos : 0 < w.length :=
      Nat.pos_of_ne_zero fun h0 ↦ hne (Walk.eq_of_length_eq_zero h0)
    exact w.adj_of_length_eq_one (by omega)
  · intro hadj
    exact ⟨hadj.ne, hadj.toWalk, by simp⟩

/-- Monotonicity of `Combinatorics.Grid.hopGraph` with respect to the hop bound $m$. -/
lemma hopGraph_mono {V : Type*} (G : SimpleGraph V) {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) :
    hopGraph G m₁ ≤ hopGraph G m₂ := by
  intro u v ⟨hne, w, hw⟩
  exact ⟨hne, w, hw.trans hm⟩

/-- Whenever $1 \le m$, every edge of $G$ is an edge of `Combinatorics.Grid.hopGraph` $G\;m$. -/
lemma le_hopGraph_of_pos {V : Type*} (G : SimpleGraph V) {m : ℕ} (hm : 1 ≤ m) :
    G ≤ hopGraph G m :=
  calc
    G = hopGraph G 1 := (hopGraph_one G).symm
    _ ≤ hopGraph G m := hopGraph_mono G hm

/-- Monotonicity of `Combinatorics.Grid.hopGraph` with respect to the underlying graph $G$. -/
lemma hopGraph_mono_graph {V : Type*} {G₁ G₂ : SimpleGraph V} (hG : G₁ ≤ G₂) (m : ℕ) :
    hopGraph G₁ m ≤ hopGraph G₂ m := by
  intro u v ⟨hne, w, hw⟩
  exact ⟨hne, w.map (Hom.ofLE hG), by simpa using hw⟩

/-- Characterization of `Combinatorics.Grid.hopGraph` adjacency via reachability and graph
distance, explicitly guarding Mathlib's totalized `dist = 0` default for unreachable pairs. -/
theorem hopGraph_adj_iff_dist {V : Type*} {G : SimpleGraph V} {m : ℕ} {u v : V} :
    (hopGraph G m).Adj u v ↔ u ≠ v ∧ G.Reachable u v ∧ G.dist u v ≤ m := by
  rw [hopGraph_adj]
  refine ⟨fun ⟨hne, w, hw⟩ ↦ ⟨hne, ⟨w⟩, (G.dist_le w).trans hw⟩, fun ⟨hne, hr, hd⟩ ↦ ?_⟩
  obtain ⟨w, hw⟩ := hr.exists_walk_length_eq_dist
  exact ⟨hne, w, hw.symm ▸ hd⟩

/-- A subset $P \subseteq V$ is *$k$-gap connected* in $G$ if $P$ is nonempty and the induced
subgraph of `Combinatorics.Grid.hopGraph` $G\;(k + 1)$ on $P$ is connected (i.e., $P$ becomes
connected upon bridging pairs of vertices in $P$ separated by at most $k$ intermediate
vertices). -/
def IsGapConnected {V : Type*} (G : SimpleGraph V) (k : ℕ) (P : Set V) : Prop :=
  P.Nonempty ∧ ((hopGraph G (k + 1)).induce P).Connected

/-- Definitional unfolding of `Combinatorics.Grid.IsGapConnected`. -/
lemma isGapConnected_def {V : Type*} (G : SimpleGraph V) (k : ℕ) (P : Set V) :
    IsGapConnected G k P = (P.Nonempty ∧ ((hopGraph G (k + 1)).induce P).Connected) := rfl

/-- Logical characterization of `Combinatorics.Grid.IsGapConnected`. -/
@[simp, grind =]
lemma isGapConnected_iff {V : Type*} {G : SimpleGraph V} {k : ℕ} {P : Set V} :
    IsGapConnected G k P ↔ P.Nonempty ∧ ((hopGraph G (k + 1)).induce P).Connected := Iff.rfl

/-- $0$-gap connectedness of $P$ in $G$ is equivalent to $P$ being nonempty and inducing a
connected subgraph of $G$. -/
lemma isGapConnected_zero_iff {V : Type*} {G : SimpleGraph V} {P : Set V} :
    IsGapConnected G 0 P ↔ P.Nonempty ∧ (G.induce P).Connected := by
  rw [isGapConnected_iff, Nat.zero_add, hopGraph_one]

/-- Monotonicity of `Combinatorics.Grid.IsGapConnected` in the gap bound $k$. -/
lemma IsGapConnected.mono {V : Type*} {G : SimpleGraph V} {k₁ k₂ : ℕ} {P : Set V}
    (hk : k₁ ≤ k₂) (hP : IsGapConnected G k₁ P) : IsGapConnected G k₂ P := by
  refine ⟨hP.1, hP.2.mono fun _ _ h ↦ ?_⟩
  exact hopGraph_mono G (Nat.add_le_add_right hk 1) h

/-- Monotonicity of `Combinatorics.Grid.IsGapConnected` in the underlying graph $G$. -/
lemma IsGapConnected.mono_graph {V : Type*} {G₁ G₂ : SimpleGraph V} {k : ℕ} {P : Set V}
    (hG : G₁ ≤ G₂) (hP : IsGapConnected G₁ k P) : IsGapConnected G₂ k P := by
  refine ⟨hP.1, hP.2.mono fun _ _ h ↦ ?_⟩
  exact hopGraph_mono_graph hG (k + 1) h

/-- Every singleton subset $\{v\}$ is $k$-gap connected in any graph $G$ for every $k \in
\mathbb{N}$. -/
lemma isGapConnected_singleton {V : Type*} (G : SimpleGraph V) (k : ℕ) (v : V) :
    IsGapConnected G k {v} :=
  ⟨Set.singleton_nonempty v, by rw [induce_singleton_eq_top]; exact connected_top⟩

private lemma bridging_walk_endpoints_reachable {V : Type*} {G : SimpleGraph V} {k : ℕ}
    {P : Set V} {u v : V} (hu : u ∈ P) (hv : v ∈ P) (w : G.Walk u v) (hw : w.length ≤ k + 1) :
    ((hopGraph G (k + 1)).induce P).Reachable ⟨u, hu⟩ ⟨v, hv⟩ := by
  by_cases huv : u = v
  · subst huv; exact Reachable.rfl
  · exact Adj.reachable (show ((hopGraph G (k + 1)).induce P).Adj ⟨u, hu⟩ ⟨v, hv⟩ from
      ⟨huv, w, hw⟩)

private lemma exists_half_walk_to_endpoint {V : Type*} {G : SimpleGraph V} {k : ℕ} {P : Set V}
    {u v x : V} (hu : u ∈ P) (hv : v ∈ P) (w : G.Walk u v) (hw : w.length ≤ k + 1)
    (hx : x ∈ w.support) :
    ∃ p : P, (∃ s : G.Walk x p.1, s.length ≤ (k + 1) / 2) ∧
      ((hopGraph G (k + 1)).induce P).Reachable ⟨u, hu⟩ p := by
  classical
  let s₁ := w.takeUntil x hx
  let s₂ := w.dropUntil x hx
  have hlen : s₁.length + s₂.length = w.length := by
    rw [← Walk.length_append, w.take_spec hx]
  by_cases h1 : s₁.length ≤ (k + 1) / 2
  · exact ⟨⟨u, hu⟩, ⟨s₁.reverse, by simpa [s₁] using h1⟩, Reachable.rfl⟩
  · have h2 : s₂.length ≤ (k + 1) / 2 := by omega
    exact ⟨⟨v, hv⟩, ⟨s₂, h2⟩, bridging_walk_endpoints_reachable hu hv w hw⟩

/-- **Forward Bridging-Superset Theorem**: if a finite set $P \subseteq V$ is $k$-gap connected in
$G$, then adjoining one $G$-walk of length at most $k + 1$ for each `(hopGraph G (k + 1))`-edge
within $P$ produces a finite superset $Q \supseteq P$ such that $G[Q]$ is connected and every
added vertex $x \in Q \setminus P$ lies on a $G$-walk of length at most $k + 1$ inside $Q$ between
two vertices of $P$. -/
theorem exists_connected_superset_of_isGapConnected {V : Type*} {G : SimpleGraph V} {k : ℕ}
    {P : Finset V} (hgap : IsGapConnected G k (P : Set V)) :
    ∃ Q : Finset V, P ⊆ Q ∧ (G.induce (Q : Set V)).Connected ∧
      ∀ x ∈ Q, x ∉ P → ∃ u ∈ P, ∃ v ∈ P, ∃ w : G.Walk u v,
        w.length ≤ k + 1 ∧ x ∈ w.support ∧ ∀ z ∈ w.support, z ∈ Q := by
  classical
  let pairs := (P ×ˢ P).filter fun p ↦ (hopGraph G (k + 1)).Adj p.1 p.2
  let bridgeWalk (u v : V) (h : (hopGraph G (k + 1)).Adj u v) : G.Walk u v :=
    Classical.choose h.2
  have bridgeWalk_len : ∀ {u v : V} (h : (hopGraph G (k + 1)).Adj u v),
      (bridgeWalk u v h).length ≤ k + 1 := fun h ↦ Classical.choose_spec h.2
  let bridgeSupp (p : V × V) : Finset V :=
    if h : (hopGraph G (k + 1)).Adj p.1 p.2 then (bridgeWalk p.1 p.2 h).support.toFinset else ∅
  let Q : Finset V := P ∪ pairs.biUnion bridgeSupp
  have hPQ : P ⊆ Q := Finset.subset_union_left
  have hsupp_sub : ∀ {u v : V} (hp : (u, v) ∈ pairs) (h : (hopGraph G (k + 1)).Adj u v),
      ∀ z ∈ (bridgeWalk u v h).support, z ∈ Q := by
    intro u v hp h z hz
    refine Finset.mem_union_right P (Finset.mem_biUnion.mpr ⟨(u, v), hp, ?_⟩)
    simp only [bridgeSupp, h, ↓reduceDIte, List.mem_toFinset]
    exact hz
  let G_Q := G.induce (Q : Set V)
  have hbridge_reach : ∀ {u v : V} (hu : u ∈ P) (hv : v ∈ P)
      (h : (hopGraph G (k + 1)).Adj u v),
      G_Q.Reachable ⟨u, hPQ hu⟩ ⟨v, hPQ hv⟩ := by
    intro u v hu hv h
    have hp : (u, v) ∈ pairs :=
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hu, hv⟩, h⟩
    exact ⟨(bridgeWalk u v h).induce (Q : Set V) fun z hz ↦ hsupp_sub hp h z hz⟩
  have hP_reach : ∀ {a b : (P : Set V)},
      ((hopGraph G (k + 1)).induce (P : Set V)).Reachable a b →
      G_Q.Reachable ⟨a.1, hPQ a.2⟩ ⟨b.1, hPQ b.2⟩ := by
    intro a b ⟨q⟩
    induction q with
    | nil => exact Reachable.rfl
    | @cons a₁ b₁ _ hadj _ ih =>
      exact (hbridge_reach a₁.2 b₁.2 hadj).trans ih
  obtain ⟨u₀, hu₀⟩ := hgap.1
  have hQ_reach : ∀ x : (Q : Set V), G_Q.Reachable ⟨u₀, hPQ hu₀⟩ x := by
    rintro ⟨x, hxQ⟩
    rcases Finset.mem_union.mp hxQ with hxP | hxB
    · exact hP_reach (hgap.2 ⟨u₀, hu₀⟩ ⟨x, hxP⟩)
    · obtain ⟨⟨u, v⟩, hp, hxsupp⟩ := Finset.mem_biUnion.mp hxB
      have huP : u ∈ P := (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
      have hadj : (hopGraph G (k + 1)).Adj u v := (Finset.mem_filter.mp hp).2
      simp only [bridgeSupp, hadj, ↓reduceDIte, List.mem_toFinset] at hxsupp
      let w₁ := (bridgeWalk u v hadj).takeUntil x hxsupp
      have hw₁_sub : ∀ z ∈ w₁.support, z ∈ Q := fun z hz ↦
        hsupp_sub hp hadj z (Walk.support_takeUntil_subset_support _ _ hz)
      have hux : G_Q.Reachable ⟨u, hPQ huP⟩ ⟨x, hxQ⟩ :=
        ⟨w₁.induce (Q : Set V) hw₁_sub⟩
      exact (hP_reach (hgap.2 ⟨u₀, hu₀⟩ ⟨u, huP⟩)).trans hux
  refine ⟨Q, hPQ, ?_, ?_⟩
  · have : Nonempty (Q : Set V) := ⟨⟨u₀, hPQ hu₀⟩⟩
    exact ⟨fun x y ↦ (hQ_reach x).symm.trans (hQ_reach y)⟩
  intro x hxQ hxP
  rcases Finset.mem_union.mp hxQ with hxP' | hxB
  · exact False.elim (hxP hxP')
  · obtain ⟨⟨u, v⟩, hp, hxsupp⟩ := Finset.mem_biUnion.mp hxB
    have huvP := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
    have hadj := (Finset.mem_filter.mp hp).2
    simp only [bridgeSupp, hadj, ↓reduceDIte, List.mem_toFinset] at hxsupp
    exact ⟨u, huvP.1, v, huvP.2, bridgeWalk u v hadj, bridgeWalk_len hadj, hxsupp,
      fun z hz ↦ hsupp_sub hp hadj z hz⟩

/-- **Converse Bridging-Superset Theorem**: if $P \subseteq V$ is nonempty and lies in the vertex
set of a connected subgraph $H$ of $G$ every edge of which belongs to some $G$-walk of length at
most $k + 1$ between two vertices of $P$, then $P$ is $k$-gap connected in $G$. -/
theorem isGapConnected_of_connected_bridging_superset {V : Type*} {G : SimpleGraph V} {k : ℕ}
    {P : Set V} (hP : P.Nonempty) (H : G.Subgraph) (hPH : P ⊆ H.verts) (hH : H.Connected)
    (hedge : ∀ ⦃x y : V⦄, H.Adj x y →
      ∃ u ∈ P, ∃ v ∈ P, ∃ w : G.Walk u v, w.length ≤ k + 1 ∧ s(x, y) ∈ w.edges) :
    IsGapConnected G k P := by
  let G' := (hopGraph G (k + 1)).induce P
  suffices hwalk : ∀ {a b : H.verts} (q : H.coe.Walk a b) (pa pb : P),
      (∃ sa : G.Walk pa.1 a.1, sa.length ≤ (k + 1) / 2) →
      (∃ sb : G.Walk b.1 pb.1, sb.length ≤ (k + 1) / 2) →
      G'.Reachable pa pb by
    refine ⟨hP, { preconnected := fun a b ↦ ?_, nonempty := ⟨⟨hP.some, hP.some_mem⟩⟩ }⟩
    obtain ⟨q⟩ := hH ⟨a.1, hPH a.2⟩ ⟨b.1, hPH b.2⟩
    exact hwalk q a b ⟨Walk.nil, Nat.zero_le _⟩ ⟨Walk.nil, Nat.zero_le _⟩
  intro a b q
  induction q with
  | nil =>
    rintro pa pb ⟨sa, hsa⟩ ⟨sb, hsb⟩
    by_cases hpab : pa.1 = pb.1
    · rw [Subtype.ext hpab]
    · refine Adj.reachable ?_
      change ((hopGraph G (k + 1)).induce P).Adj pa pb
      rw [comap_adj, Function.Embedding.coe_subtype, hopGraph_adj]
      exact ⟨hpab, sa.append sb, by rw [Walk.length_append]; omega⟩
  | @cons x z y hadj _ ih =>
    rintro px py ⟨sx, hsx⟩ ⟨sy, hsy⟩
    obtain ⟨u, hu, v, hv, w, hwlen, he⟩ := hedge hadj
    have hx_supp : x.1 ∈ w.support := w.fst_mem_support_of_mem_edges he
    have hz_supp : z.1 ∈ w.support := w.snd_mem_support_of_mem_edges he
    obtain ⟨p₁, ⟨t₁, ht₁⟩, hr₁⟩ := exists_half_walk_to_endpoint hu hv w hwlen hx_supp
    obtain ⟨p₂, ⟨t₂, ht₂⟩, hr₂⟩ := exists_half_walk_to_endpoint hu hv w hwlen hz_supp
    have hpx₁ : G'.Reachable px p₁ := by
      by_cases hEq : px.1 = p₁.1
      · rw [Subtype.ext hEq]
      · refine Adj.reachable ?_
        change ((hopGraph G (k + 1)).induce P).Adj px p₁
        rw [comap_adj, Function.Embedding.coe_subtype, hopGraph_adj]
        exact ⟨hEq, sx.append t₁, by rw [Walk.length_append]; omega⟩
    have h₁₂ : G'.Reachable p₁ p₂ := hr₁.symm.trans hr₂
    have h₂y : G'.Reachable p₂ py := ih p₂ py ⟨t₂.reverse, by simpa using ht₂⟩ ⟨sy, hsy⟩
    exact hpx₁.trans (h₁₂.trans h₂y)

/-- **Bridging-Superset Characterization of $k$-Gap Connectedness**: for a finite nonempty subset
$P \subseteq V$, $P$ is $k$-gap connected in $G$ if and only if there exist a finite superset
$Q \supseteq P$ and a connected subgraph $H$ of $G$ on vertex set $Q$ built from $G$-walks of
length at most $k + 1$ between vertices of $P$ (so that $G[Q]$ is connected and every vertex of
$Q \setminus P$ and every edge of $H$ lies on such a walk inside $Q$). -/
theorem isGapConnected_iff_exists_connected_superset {V : Type*} {G : SimpleGraph V} {k : ℕ}
    {P : Finset V} (hP : P.Nonempty) :
    IsGapConnected G k (P : Set V) ↔
      ∃ (Q : Finset V) (H : G.Subgraph),
        P ⊆ Q ∧ H.verts = (Q : Set V) ∧ H.Connected ∧ (G.induce (Q : Set V)).Connected ∧
          (∀ x ∈ Q, x ∉ P → ∃ u ∈ P, ∃ v ∈ P, ∃ w : G.Walk u v,
            w.length ≤ k + 1 ∧ x ∈ w.support ∧ ∀ z ∈ w.support, z ∈ Q) ∧
          (∀ ⦃x y : V⦄, H.Adj x y → ∃ u ∈ P, ∃ v ∈ P, ∃ w : G.Walk u v,
            w.length ≤ k + 1 ∧ s(x, y) ∈ w.edges ∧ ∀ z ∈ w.support, z ∈ Q) := by
  classical
  constructor
  · intro hgap
    let pairs := (P ×ˢ P).filter fun p ↦ (hopGraph G (k + 1)).Adj p.1 p.2
    let bridgeWalk (u v : V) (h : (hopGraph G (k + 1)).Adj u v) : G.Walk u v :=
      Classical.choose h.2
    have bridgeWalk_len : ∀ {u v : V} (h : (hopGraph G (k + 1)).Adj u v),
        (bridgeWalk u v h).length ≤ k + 1 := fun h ↦ Classical.choose_spec h.2
    let bridgeSupp (p : V × V) : Finset V :=
      if h : (hopGraph G (k + 1)).Adj p.1 p.2 then (bridgeWalk p.1 p.2 h).support.toFinset else ∅
    let Q : Finset V := P ∪ pairs.biUnion bridgeSupp
    have hPQ : P ⊆ Q := Finset.subset_union_left
    have hsupp_sub : ∀ {u v : V} (hp : (u, v) ∈ pairs) (h : (hopGraph G (k + 1)).Adj u v),
        ∀ z ∈ (bridgeWalk u v h).support, z ∈ Q := by
      intro u v hp h z hz
      refine Finset.mem_union_right P (Finset.mem_biUnion.mpr ⟨(u, v), hp, ?_⟩)
      simp only [bridgeSupp, h, ↓reduceDIte, List.mem_toFinset]
      exact hz
    let H : G.Subgraph :=
      { verts := (Q : Set V)
        Adj := fun x y ↦ ∃ p ∈ pairs, ∃ h : (hopGraph G (k + 1)).Adj p.1 p.2,
          s(x, y) ∈ (bridgeWalk p.1 p.2 h).edges
        adj_sub := fun ⟨p, _, h, he⟩ ↦ (bridgeWalk p.1 p.2 h).edges_subset_edgeSet he
        edge_vert := fun ⟨p, hp, h, he⟩ ↦
          hsupp_sub hp h _ ((bridgeWalk p.1 p.2 h).fst_mem_support_of_mem_edges he)
        symm.symm := fun _ _ ⟨p, hp, h, he⟩ ↦ ⟨p, hp, h, Sym2.eq_swap ▸ he⟩ }
    have hH_walk : ∀ {u v : V} (hp : (u, v) ∈ pairs) (h : (hopGraph G (k + 1)).Adj u v)
        {a b : V} (q : G.Walk a b),
        (∀ z ∈ q.support, z ∈ Q) → (∀ e ∈ q.edges, e ∈ (bridgeWalk u v h).edges) →
        ∀ (ha : a ∈ Q) (hb : b ∈ Q), H.coe.Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
      intro u v hp h a b q hqV hqE ha hb
      induction q with
      | nil => exact Reachable.rfl
      | @cons a₁ b₁ _ _ q' ih =>
        have hb₁ := hqV b₁ (by simp)
        have hadjH : H.coe.Adj ⟨a₁, ha⟩ ⟨b₁, hb₁⟩ := ⟨(u, v), hp, h, hqE _ (by simp)⟩
        exact hadjH.reachable.trans
          (ih (fun z hz ↦ hqV z (List.mem_cons_of_mem a₁ hz))
            (fun e he ↦ hqE e (List.mem_cons_of_mem _ he)) hb₁ hb)
    have hH_bridge : ∀ {u v : V} (hu : u ∈ P) (hv : v ∈ P)
        (h : (hopGraph G (k + 1)).Adj u v),
        H.coe.Reachable ⟨u, hPQ hu⟩ ⟨v, hPQ hv⟩ := by
      intro u v hu hv h
      have hp : (u, v) ∈ pairs :=
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hu, hv⟩, h⟩
      exact hH_walk hp h (bridgeWalk u v h)
        (fun z hz ↦ hsupp_sub hp h z hz) (fun _ he ↦ he) (hPQ hu) (hPQ hv)
    have hH_P : ∀ {a b : (P : Set V)},
        ((hopGraph G (k + 1)).induce (P : Set V)).Reachable a b →
        H.coe.Reachable ⟨a.1, hPQ a.2⟩ ⟨b.1, hPQ b.2⟩ := by
      intro a b ⟨q⟩
      induction q with
      | nil => exact Reachable.rfl
      | @cons a₁ b₁ _ hadj _ ih => exact (hH_bridge a₁.2 b₁.2 hadj).trans ih
    obtain ⟨u₀, hu₀⟩ := hP
    have hH_all : ∀ x : H.verts, H.coe.Reachable ⟨u₀, hPQ hu₀⟩ x := by
      rintro ⟨x, hxQ⟩
      rcases Finset.mem_union.mp hxQ with hxP | hxB
      · exact hH_P (hgap.2 ⟨u₀, hu₀⟩ ⟨x, hxP⟩)
      · obtain ⟨⟨u, v⟩, hp, hxsupp⟩ := Finset.mem_biUnion.mp hxB
        have huP := (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
        have hadj := (Finset.mem_filter.mp hp).2
        simp only [bridgeSupp, hadj, ↓reduceDIte, List.mem_toFinset] at hxsupp
        let w₁ := (bridgeWalk u v hadj).takeUntil x hxsupp
        have hux : H.coe.Reachable ⟨u, hPQ huP⟩ ⟨x, hxQ⟩ :=
          hH_walk hp hadj w₁
            (fun z hz ↦ hsupp_sub hp hadj z (Walk.support_takeUntil_subset_support _ _ hz))
            (fun e he ↦ Walk.edges_takeUntil_subset_edges _ _ he)
            (hPQ huP) hxQ
        exact (hH_P (hgap.2 ⟨u₀, hu₀⟩ ⟨u, huP⟩)).trans hux
    have hH_conn : H.Connected :=
      ⟨{ preconnected := fun x y ↦ (hH_all x).symm.trans (hH_all y),
         nonempty := ⟨⟨u₀, hPQ hu₀⟩⟩ }⟩
    have hGQ_conn : (G.induce (Q : Set V)).Connected :=
      hH_conn.coe.mono fun _ _ hadjH ↦ H.adj_sub hadjH
    refine ⟨Q, H, hPQ, rfl, hH_conn, hGQ_conn, ?_, ?_⟩
    · intro x hxQ hxP
      rcases Finset.mem_union.mp hxQ with hxP' | hxB
      · exact False.elim (hxP hxP')
      · obtain ⟨⟨u, v⟩, hp, hxsupp⟩ := Finset.mem_biUnion.mp hxB
        have huvP := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
        have hadj := (Finset.mem_filter.mp hp).2
        simp only [bridgeSupp, hadj, ↓reduceDIte, List.mem_toFinset] at hxsupp
        exact ⟨u, huvP.1, v, huvP.2, bridgeWalk u v hadj, bridgeWalk_len hadj, hxsupp,
          fun z hz ↦ hsupp_sub hp hadj z hz⟩
    · intro x y ⟨⟨u, v⟩, hp, hadj, he⟩
      have huvP := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
      exact ⟨u, huvP.1, v, huvP.2, bridgeWalk u v hadj, bridgeWalk_len hadj, he,
        fun z hz ↦ hsupp_sub hp hadj z hz⟩
  · rintro ⟨Q, H, hPQ, hverts, hH, _, _, hedge⟩
    refine isGapConnected_of_connected_bridging_superset hP H (hverts ▸ hPQ) hH ?_
    intro x y hadj
    obtain ⟨u, hu, v, hv, w, hlen, he, _⟩ := hedge hadj
    exact ⟨u, hu, v, hv, w, hlen, he⟩

/-- **Bipartition Separation Obstruction (Hop-Adjacency Form)**: if $P = P_1 \cup P_2$ with
$P_1, P_2$ nonempty and no vertex of $P_1$ equals or is `(hopGraph G (k + 1))`-adjacent to any
vertex of $P_2$, then $P$ is not $k$-gap connected in $G$. -/
theorem not_isGapConnected_of_biPartition_hop {V : Type*} {G : SimpleGraph V} {k : ℕ}
    {P P₁ P₂ : Set V} (hunion : P = P₁ ∪ P₂) (hP₁ : P₁.Nonempty) (hP₂ : P₂.Nonempty)
    (hsep : ∀ u ∈ P₁, ∀ v ∈ P₂, u ≠ v ∧ ¬ (hopGraph G (k + 1)).Adj u v) :
    ¬ IsGapConnected G k P := by
  intro hgap
  obtain ⟨u₀, hu₀⟩ := hP₁
  obtain ⟨v₀, hv₀⟩ := hP₂
  have hu₀P : u₀ ∈ P := hunion ▸ Or.inl hu₀
  have hv₀P : v₀ ∈ P := hunion ▸ Or.inr hv₀
  obtain ⟨q⟩ := hgap.2 ⟨u₀, hu₀P⟩ ⟨v₀, hv₀P⟩
  suffices hfalse : ∀ {a b : P} (w : ((hopGraph G (k + 1)).induce P).Walk a b),
      a.1 ∈ P₁ → b.1 ∈ P₂ → False from hfalse q hu₀ hv₀
  intro a b w
  induction w with
  | nil => intro ha hb; exact (hsep _ ha _ hb).1 rfl
  | @cons a₁ c _ hadj _ ih =>
    intro ha hb
    have hcP : c.1 ∈ P₁ ∪ P₂ := hunion ▸ c.2
    rcases hcP with hc₁ | hc₂
    · exact ih hc₁ hb
    · exact (hsep a₁.1 ha c.1 hc₂).2 hadj

/-- **Bipartition Separation Obstruction (Walk-Length Form)**: if $P = P_1 \cup P_2$ with
$P_1, P_2$ nonempty and every $G$-walk between any $u \in P_1$ and $v \in P_2$ has length strictly
greater than $k + 1$ (with $u \ne v$), then $P$ is not $k$-gap connected in $G$. -/
theorem not_isGapConnected_of_biPartition {V : Type*} {G : SimpleGraph V} {k : ℕ}
    {P P₁ P₂ : Set V} (hunion : P = P₁ ∪ P₂) (hP₁ : P₁.Nonempty) (hP₂ : P₂.Nonempty)
    (hsep : ∀ u ∈ P₁, ∀ v ∈ P₂, u ≠ v ∧ ∀ w : G.Walk u v, k + 1 < w.length) :
    ¬ IsGapConnected G k P := by
  refine not_isGapConnected_of_biPartition_hop hunion hP₁ hP₂ fun u hu v hv ↦ ?_
  refine ⟨(hsep u hu v hv).1, fun hadj ↦ ?_⟩
  obtain ⟨_, w, hw⟩ := hopGraph_adj.mp hadj
  have hlt := (hsep u hu v hv).2 w
  omega

/-- Every finite nonempty subset $P \subseteq V$ in a connected graph $G$ is $k$-gap connected
for some $k \in \mathbb{N}$ (specifically $k = \sup_{p \in P} \mathrm{dist}_G(p_0, p)$). -/
theorem exists_isGapConnected_of_connected {V : Type*} {G : SimpleGraph V} (hG : G.Connected)
    {P : Finset V} (hP : P.Nonempty) :
    ∃ k : ℕ, IsGapConnected G k (P : Set V) := by
  classical
  obtain ⟨p₀, hp₀⟩ := hP
  let M : ℕ := P.sup fun p ↦ G.dist p₀ p
  refine ⟨M, ⟨p₀, hp₀⟩, { preconnected := fun a b ↦ ?_, nonempty := ⟨⟨p₀, hp₀⟩⟩ }⟩
  have hreach₀ : ∀ x : (P : Set V),
      ((hopGraph G (M + 1)).induce (P : Set V)).Reachable ⟨p₀, hp₀⟩ x := by
    rintro ⟨x, hx⟩
    by_cases hx₀ : p₀ = x
    · subst hx₀; exact Reachable.rfl
    · have hle : G.dist p₀ x ≤ M + 1 :=
        (Finset.le_sup (f := fun p ↦ G.dist p₀ p) hx).trans (Nat.le_succ M)
      exact Adj.reachable (hopGraph_adj_iff_dist.mpr ⟨hx₀, hG p₀ x, hle⟩)
  exact (hreach₀ a).symm.trans (hreach₀ b)

/-- The minimum bridging gap $\mathrm{bridgingGap}_G(P)$ of a finite vertex subset $P$ in a
connected simple graph $G$, defined as the least $k \in \mathbb{N}$ for which $P$ is $k$-gap
connected (and $0$ when $P = \emptyset$). -/
noncomputable def bridgingGap {V : Type*} (G : SimpleGraph V) (hG : G.Connected)
    (P : Finset V) : ℕ :=
  if hP : P.Nonempty then
    @Nat.find (fun k ↦ IsGapConnected G k (P : Set V)) (Classical.decPred _)
      (exists_isGapConnected_of_connected hG hP)
  else 0

/-- The bridging gap of the empty set is $0$. -/
@[simp]
theorem bridgingGap_empty {V : Type*} (G : SimpleGraph V) (hG : G.Connected) :
    bridgingGap G hG ∅ = 0 := by
  simp [bridgingGap]

/-- A finite nonempty subset $P$ is $k$-gap connected in $G$ at $k =
\mathrm{bridgingGap}_G(P)$. -/
theorem isGapConnected_bridgingGap {V : Type*} {G : SimpleGraph V} (hG : G.Connected)
    {P : Finset V} (hP : P.Nonempty) :
    IsGapConnected G (bridgingGap G hG P) (P : Set V) := by
  simp only [bridgingGap, hP, ↓reduceDIte]
  exact @Nat.find_spec (fun k ↦ IsGapConnected G k (P : Set V)) (Classical.decPred _)
    (exists_isGapConnected_of_connected hG hP)

/-- Characterization of `bridgingGap G hG P ≤ k`: for nonempty $P$, the bridging gap is at most
$k$ if and only if $P$ is $k$-gap connected in $G$. -/
theorem bridgingGap_le_iff {V : Type*} {G : SimpleGraph V} (hG : G.Connected)
    {P : Finset V} (hP : P.Nonempty) {k : ℕ} :
    bridgingGap G hG P ≤ k ↔ IsGapConnected G k (P : Set V) := by
  refine ⟨fun h ↦ (isGapConnected_bridgingGap hG hP).mono h, fun hk ↦ ?_⟩
  simp only [bridgingGap, hP, ↓reduceDIte]
  exact @Nat.find_min' (fun m ↦ IsGapConnected G m (P : Set V)) (Classical.decPred _)
    (exists_isGapConnected_of_connected hG hP) k hk

/-- Characterization of `k < bridgingGap G hG P`: for nonempty $P$, $k$ lies strictly below the
bridging gap if and only if $P$ is not $k$-gap connected in $G$. -/
theorem lt_bridgingGap_iff {V : Type*} {G : SimpleGraph V} (hG : G.Connected)
    {P : Finset V} (hP : P.Nonempty) {k : ℕ} :
    k < bridgingGap G hG P ↔ ¬ IsGapConnected G k (P : Set V) := by
  rw [← not_le, bridgingGap_le_iff hG hP]

/-- For a nonempty finite subset $P$, `bridgingGap G hG P = 0` if and only if $G[P]$ is
connected. -/
theorem bridgingGap_eq_zero_iff {V : Type*} {G : SimpleGraph V} (hG : G.Connected)
    {P : Finset V} (hP : P.Nonempty) :
    bridgingGap G hG P = 0 ↔ (G.induce (P : Set V)).Connected := by
  rw [← Nat.le_zero, bridgingGap_le_iff hG hP, isGapConnected_zero_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hP, h⟩⟩

/-- Antitonicity of `Combinatorics.Grid.bridgingGap` with respect to the graph inclusion order:
if $G_1 \le G_2$, then $\mathrm{bridgingGap}_{G_2}(P) \le \mathrm{bridgingGap}_{G_1}(P)$. -/
theorem bridgingGap_anti_graph {V : Type*} {G₁ G₂ : SimpleGraph V} (hle : G₁ ≤ G₂)
    (hG₁ : G₁.Connected) (hG₂ : G₂.Connected) (P : Finset V) :
    bridgingGap G₂ hG₂ P ≤ bridgingGap G₁ hG₁ P := by
  by_cases hP : P.Nonempty
  · rw [bridgingGap_le_iff hG₂ hP]
    exact (isGapConnected_bridgingGap hG₁ hP).mono_graph hle
  · rw [Finset.not_nonempty_iff_eq_empty.mp hP, bridgingGap_empty, bridgingGap_empty]

/-- The bridging gap of any singleton $\{v\}$ is $0$. -/
lemma bridgingGap_singleton {V : Type*} (G : SimpleGraph V) (hG : G.Connected) (v : V) :
    bridgingGap G hG {v} = 0 := by
  rw [← Nat.le_zero, bridgingGap_le_iff hG (Finset.singleton_nonempty v), Finset.coe_singleton]
  exact isGapConnected_singleton G 0 v

end HopGraphAndGapConnectedness

section IntStarGraphMetric

/-- The $\ell_\infty$-adjacency graph `Combinatorics.Grid.intStarGraph` $d$ is connected for every
dimension $d \in \mathbb{N}$. -/
theorem connected_intStarGraph (d : ℕ) : (intStarGraph d).Connected :=
  (SimpleGraph.connected_intLatticeGraph d).mono (intLatticeGraph_le_intStarGraph d)

/-- Every walk from $x$ to $y$ in `Combinatorics.Grid.intStarGraph` has length at least
`Combinatorics.Grid.intLInfDist` $x\;y$. -/
lemma intLInfDist_le_walk_length_intStarGraph {d : ℕ} {x y : Fin d → ℤ}
    (w : (intStarGraph d).Walk x y) :
    intLInfDist x y ≤ w.length := by
  induction w with
  | nil => simp
  | @cons a b c hadj p ih =>
    rw [Walk.length_cons]
    calc
      intLInfDist a c ≤ intLInfDist a b + intLInfDist b c := intLInfDist_triangle a b c
      _ = 1 + intLInfDist b c := by rw [intStarGraph_adj_iff.mp hadj]
      _ ≤ 1 + p.length := Nat.add_le_add_left ih 1
      _ = p.length + 1 := Nat.add_comm 1 p.length

/-- Between any two lattice points $x, y \in \mathbb{Z}^d$, there exists a walk in
`Combinatorics.Grid.intStarGraph` of length equal to `Combinatorics.Grid.intLInfDist` $x\;y$. -/
lemma exists_walk_intStarGraph_length_eq_intLInfDist (d : ℕ) (x y : Fin d → ℤ) :
    ∃ w : (intStarGraph d).Walk x y, w.length = intLInfDist x y := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, intLInfDist x y = n := ⟨intLInfDist x y, rfl⟩
  induction n generalizing x with
  | zero =>
    have hxy : x = y := intLInfDist_eq_zero_iff.mp hn
    subst hxy
    exact ⟨Walk.nil, by simp⟩
  | succ n ih =>
    have hne : x ≠ y := fun h ↦ by subst h; simp at hn
    obtain ⟨i₀, hi₀⟩ : ∃ i : Fin d, x i ≠ y i := by
      by_contra! h
      exact hne (funext h)
    let x' : Fin d → ℤ := fun i ↦
      if x i < y i then x i + 1 else if y i < x i then x i - 1 else x i
    have hadj : (intStarGraph d).Adj x x' := by
      rw [intStarGraph_adj_iff]
      apply le_antisymm
      · refine intLInfDist_le_iff.mpr fun i ↦ ?_
        dsimp only [x']
        split_ifs <;> omega
      · have hi₀_step : (x i₀ - x' i₀).natAbs = 1 := by
          dsimp only [x']
          split_ifs <;> omega
        rw [← hi₀_step, intLInfDist_def]
        exact natAbs_le_intLInfNorm (x - x') i₀
    have hdist : intLInfDist x' y = n := by
      have hle : intLInfDist x' y ≤ n := by
        refine intLInfDist_le_iff.mpr fun i ↦ ?_
        have hi : (x i - y i).natAbs ≤ n + 1 := by
          rw [← hn, intLInfDist_def]
          exact natAbs_le_intLInfNorm (x - y) i
        dsimp only [x']
        split_ifs <;> omega
      have hge : n ≤ intLInfDist x' y := by
        have htri := intLInfDist_triangle x x' y
        rw [intStarGraph_adj_iff.mp hadj, hn] at htri
        omega
      exact le_antisymm hle hge
    obtain ⟨p, hp⟩ := ih x' hdist
    exact ⟨Walk.cons hadj p, by rw [Walk.length_cons, hp, hdist, hn]⟩

/-- Graph distance on `Combinatorics.Grid.intStarGraph` coincides with
`Combinatorics.Grid.intLInfDist` for all $x, y \in \mathbb{Z}^d$. -/
@[simp, grind =]
theorem intStarGraph_dist_eq_intLInfDist (d : ℕ) (x y : Fin d → ℤ) :
    (intStarGraph d).dist x y = intLInfDist x y := by
  apply le_antisymm
  · obtain ⟨w, hw⟩ := exists_walk_intStarGraph_length_eq_intLInfDist d x y
    exact ((intStarGraph d).dist_le w).trans hw.le
  · obtain ⟨w, hw⟩ := (connected_intStarGraph d).exists_walk_length_eq_dist x y
    exact (intLInfDist_le_walk_length_intStarGraph w).trans hw.le

/-- Adjacency in the $m$-hop graph of `Combinatorics.Grid.intStarGraph` $d$ holds if and only if
$x \ne y$ and $\|x - y\|_\infty \le m$. -/
@[simp high, grind =]
theorem hopGraph_intStarGraph_adj {d m : ℕ} {x y : Fin d → ℤ} :
    (hopGraph (intStarGraph d) m).Adj x y ↔ x ≠ y ∧ intLInfDist x y ≤ m := by
  rw [hopGraph_adj_iff_dist]
  simp [connected_intStarGraph d x y]

/-- Adjacency in the $m$-hop graph of `SimpleGraph.intLatticeGraph` $d$ holds if and only if
$x \ne y$ and $\|x - y\|_1 \le m$. -/
@[simp high, grind =]
theorem hopGraph_intLatticeGraph_adj {d m : ℕ} {x y : Fin d → ℤ} :
    (hopGraph (intLatticeGraph d) m).Adj x y ↔ x ≠ y ∧ intL1Dist x y ≤ m := by
  rw [hopGraph_adj_iff_dist]
  simp [(SimpleGraph.connected_intLatticeGraph d) x y]

end IntStarGraphMetric

section TranslatedClusters

/-- Translation $S_0 + t = \{x + t \mid x \in S_0\}$ of a finite subset $S_0$ in an additive
commutative group $\Gamma$. -/
def translateFinset {Γ : Type*} [AddCommGroup Γ] (t : Γ) (S₀ : Finset Γ) : Finset Γ :=
  S₀.map ⟨fun x ↦ x + t, add_left_injective t⟩

/-- Definitional unfolding of `Combinatorics.Grid.translateFinset`. -/
lemma translateFinset_def {Γ : Type*} [AddCommGroup Γ] (t : Γ) (S₀ : Finset Γ) :
    translateFinset t S₀ = S₀.map ⟨fun x ↦ x + t, add_left_injective t⟩ := rfl

/-- Membership characterization for `Combinatorics.Grid.translateFinset`: $p \in S_0 + t$ if and
only if $p - t \in S_0$. -/
@[simp, grind =]
lemma mem_translateFinset {Γ : Type*} [AddCommGroup Γ] {t p : Γ} {S₀ : Finset Γ} :
    p ∈ translateFinset t S₀ ↔ p - t ∈ S₀ := by
  rw [translateFinset_def, Finset.mem_map]
  refine ⟨fun ⟨x, hx, hEq⟩ ↦ ?_, fun hp ↦ ⟨p - t, hp, sub_add_cancel p t⟩⟩
  simpa [← hEq] using hx

/-- Translation preserves cardinality: $|S_0 + t| = |S_0|$. -/
@[simp, grind =]
lemma card_translateFinset {Γ : Type*} [AddCommGroup Γ] (t : Γ) (S₀ : Finset Γ) :
    (translateFinset t S₀).card = S₀.card :=
  Finset.card_map _

/-- Union of translated clusters $\bigcup_{t \in T} (S_0 + t)$ for a finite center set $T$ and
base cluster $S_0$. -/
def translatedClusters {Γ : Type*} [AddCommGroup Γ] [DecidableEq Γ] (T S₀ : Finset Γ) :
    Finset Γ :=
  T.biUnion fun t ↦ translateFinset t S₀

/-- Definitional unfolding of `Combinatorics.Grid.translatedClusters`. -/
lemma translatedClusters_def {Γ : Type*} [AddCommGroup Γ] [DecidableEq Γ] (T S₀ : Finset Γ) :
    translatedClusters T S₀ = T.biUnion fun t ↦ translateFinset t S₀ := rfl

/-- Membership characterization for `Combinatorics.Grid.translatedClusters`:
$p \in \bigcup_{t \in T} (S_0 + t)$ if and only if there exists $t \in T$ with $p - t \in S_0$. -/
@[simp, grind =]
lemma mem_translatedClusters {Γ : Type*} [AddCommGroup Γ] [DecidableEq Γ]
    {T S₀ : Finset Γ} {p : Γ} :
    p ∈ translatedClusters T S₀ ↔ ∃ t ∈ T, p - t ∈ S₀ := by
  simp [translatedClusters_def]

/-- **Pointwise $\ell_\infty$-Separation of Translated Clusters**: if $S_0 \subseteq \mathbb{Z}^d$
has $\ell_\infty$-diameter at most $D$ and $\|t_1 - t_2\|_\infty \ge L$, then any $p \in S_0 + t_1$
and $q \in S_0 + t_2$ satisfy $\|p - q\|_\infty \ge L - D$. -/
theorem le_intLInfDist_of_mem_translateFinset {d D L : ℕ} {S₀ : Finset (Fin d → ℤ)}
    (hdiam : ∀ x ∈ S₀, ∀ y ∈ S₀, intLInfDist x y ≤ D) {t₁ t₂ p q : Fin d → ℤ}
    (ht : L ≤ intLInfDist t₁ t₂) (hp : p ∈ translateFinset t₁ S₀)
    (hq : q ∈ translateFinset t₂ S₀) :
    L - D ≤ intLInfDist p q := by
  rw [mem_translateFinset] at hp hq
  have h1 : intLInfDist t₁ t₂ = intLInfDist p (p - t₁ + t₂) := by
    rw [← intLInfDist_add_left (p - t₁) t₁ t₂, sub_add_cancel]
  have h2 : intLInfDist q (p - t₁ + t₂) = intLInfDist (q - t₂) (p - t₁) := by
    conv_lhs => rw [← sub_add_cancel q t₂]
    rw [intLInfDist_add_right]
  have htri : intLInfDist t₁ t₂ ≤ intLInfDist p q + D := by
    calc
      intLInfDist t₁ t₂ = intLInfDist p (p - t₁ + t₂) := h1
      _ ≤ intLInfDist p q + intLInfDist q (p - t₁ + t₂) := intLInfDist_triangle _ _ _
      _ = intLInfDist p q + intLInfDist (q - t₂) (p - t₁) := by rw [h2]
      _ ≤ intLInfDist p q + D := Nat.add_le_add_left (hdiam _ hq _ hp) _
  omega

/-- **Pointwise $\ell_1$-Separation of Translated Clusters**: if $S_0 \subseteq \mathbb{Z}^d$ has
$\ell_\infty$-diameter at most $D$ and $\|t_1 - t_2\|_\infty \ge L$, then any $p \in S_0 + t_1$ and
$q \in S_0 + t_2$ satisfy $\|p - q\|_1 \ge L - D$. -/
theorem le_intL1Dist_of_mem_translateFinset {d D L : ℕ} {S₀ : Finset (Fin d → ℤ)}
    (hdiam : ∀ x ∈ S₀, ∀ y ∈ S₀, intLInfDist x y ≤ D) {t₁ t₂ p q : Fin d → ℤ}
    (ht : L ≤ intLInfDist t₁ t₂) (hp : p ∈ translateFinset t₁ S₀)
    (hq : q ∈ translateFinset t₂ S₀) :
    L - D ≤ intL1Dist p q :=
  (le_intLInfDist_of_mem_translateFinset hdiam ht hp hq).trans (intLInfDist_le_intL1Dist p q)

/-- **Pairwise Disjointness of Separated Translated Clusters**: if $S_0 \subseteq \mathbb{Z}^d$
has $\ell_\infty$-diameter at most $D$ and distinct centers in $T$ are separated by $\ell_\infty$
distance at least $L > D$, then the translated clusters $\{S_0 + t\}_{t \in T}$ are pairwise
disjoint. -/
theorem pairwiseDisjoint_translateFinset {d D L : ℕ} {S₀ T : Finset (Fin d → ℤ)}
    (hdiam : ∀ x ∈ S₀, ∀ y ∈ S₀, intLInfDist x y ≤ D)
    (hsep : ∀ t₁ ∈ T, ∀ t₂ ∈ T, t₁ ≠ t₂ → L ≤ intLInfDist t₁ t₂) (hDL : D < L) :
    (T : Set (Fin d → ℤ)).PairwiseDisjoint (fun t ↦ translateFinset t S₀) := by
  intro t₁ ht₁ t₂ ht₂ hne
  dsimp only [Function.onFun]
  rw [Finset.disjoint_left]
  intro p hp₁ hp₂
  have hle := le_intLInfDist_of_mem_translateFinset hdiam (hsep t₁ ht₁ t₂ ht₂ hne) hp₁ hp₂
  rw [intLInfDist_self] at hle
  omega

/-- **Cardinality of Translated Clusters**: under the separation hypotheses $D < L$, the union
$\bigcup_{t \in T} (S_0 + t)$ has cardinality $|T| \cdot |S_0|$. -/
theorem card_translatedClusters_eq_mul {d D L : ℕ} {S₀ T : Finset (Fin d → ℤ)}
    (hdiam : ∀ x ∈ S₀, ∀ y ∈ S₀, intLInfDist x y ≤ D)
    (hsep : ∀ t₁ ∈ T, ∀ t₂ ∈ T, t₁ ≠ t₂ → L ≤ intLInfDist t₁ t₂) (hDL : D < L) :
    (translatedClusters T S₀).card = T.card * S₀.card := by
  rw [translatedClusters_def,
    Finset.card_biUnion (pairwiseDisjoint_translateFinset hdiam hsep hDL)]
  simp

private lemma not_isGapConnected_translatedClusters_aux {d D L k : ℕ}
    {S₀ T : Finset (Fin d → ℤ)} (hS₀ : S₀.Nonempty) (hT : 2 ≤ T.card)
    (hdiam : ∀ x ∈ S₀, ∀ y ∈ S₀, intLInfDist x y ≤ D)
    (hsep : ∀ t₁ ∈ T, ∀ t₂ ∈ T, t₁ ≠ t₂ → L ≤ intLInfDist t₁ t₂)
    (hDL : D < L) (hk : k < L - D - 1) :
    ¬ IsGapConnected (intStarGraph d) k (translatedClusters T S₀ : Set (Fin d → ℤ)) := by
  have hT_pos : T.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨t₀, ht₀⟩ := hT_pos
  let T' := T.erase t₀
  have hT'_card : T'.card = T.card - 1 := Finset.card_erase_of_mem ht₀
  obtain ⟨t₁, ht₁⟩ := Finset.card_pos.mp (by omega : 0 < T'.card)
  obtain ⟨x₀, hx₀⟩ := hS₀
  let P₁ : Set (Fin d → ℤ) := (translateFinset t₀ S₀ : Set (Fin d → ℤ))
  let P₂ : Set (Fin d → ℤ) := (translatedClusters T' S₀ : Set (Fin d → ℤ))
  have hunion : (translatedClusters T S₀ : Set (Fin d → ℤ)) = P₁ ∪ P₂ := by
    ext p
    simp only [Finset.mem_coe, mem_translatedClusters, Set.mem_union, P₁, P₂,
      mem_translateFinset, T', Finset.mem_erase]
    constructor
    · rintro ⟨t, htT, hp⟩
      by_cases hEq : t = t₀
      · subst hEq; exact Or.inl hp
      · exact Or.inr ⟨t, ⟨hEq, htT⟩, hp⟩
    · rintro (hp | ⟨t, ⟨_, htT⟩, hp⟩)
      · exact ⟨t₀, ht₀, hp⟩
      · exact ⟨t, htT, hp⟩
  have hP₁ : P₁.Nonempty := ⟨x₀ + t₀, by simpa [P₁] using hx₀⟩
  have hP₂ : P₂.Nonempty := ⟨x₀ + t₁, by
    simp only [P₂, Finset.mem_coe, mem_translatedClusters]
    exact ⟨t₁, ht₁, by simpa using hx₀⟩⟩
  refine not_isGapConnected_of_biPartition hunion hP₁ hP₂ fun u hu v hv ↦ ?_
  simp only [P₂, Finset.mem_coe, mem_translatedClusters, T', Finset.mem_erase] at hv
  obtain ⟨t, ⟨ht_ne, htT⟩, hv_mem⟩ := hv
  have hdist : L - D ≤ intLInfDist u v :=
    le_intLInfDist_of_mem_translateFinset hdiam (hsep t₀ ht₀ t htT ht_ne.symm) hu
      (mem_translateFinset.mpr hv_mem)
  have hne : u ≠ v := fun hEq ↦ by subst hEq; rw [intLInfDist_self] at hdist; omega
  refine ⟨hne, fun w ↦ ?_⟩
  have hw := intLInfDist_le_walk_length_intStarGraph w
  omega

/-- **Bridging-Gap Lower Bound in `intStarGraph`**: under the cluster diameter bound $D$ and
center separation $L > D$ with $|T| \ge 2$ and $S_0 \ne \emptyset$, the bridging gap of
`translatedClusters T S₀` in `intStarGraph d` is at least $L - D - 1$. -/
theorem le_bridgingGap_intStarGraph_translatedClusters {d D L : ℕ} {S₀ T : Finset (Fin d → ℤ)}
    (hS₀ : S₀.Nonempty) (hT : 2 ≤ T.card)
    (hdiam : ∀ x ∈ S₀, ∀ y ∈ S₀, intLInfDist x y ≤ D)
    (hsep : ∀ t₁ ∈ T, ∀ t₂ ∈ T, t₁ ≠ t₂ → L ≤ intLInfDist t₁ t₂) (hDL : D < L) :
    L - D - 1 ≤ bridgingGap (intStarGraph d) (connected_intStarGraph d)
      (translatedClusters T S₀) := by
  by_contra! hlt
  obtain ⟨t₀, ht₀⟩ := Finset.card_pos.mp (by omega : 0 < T.card)
  have ⟨x₀, hx₀⟩ := hS₀
  have hP : (translatedClusters T S₀).Nonempty :=
    ⟨x₀ + t₀, mem_translatedClusters.mpr ⟨t₀, ht₀, by simpa using hx₀⟩⟩
  exact not_isGapConnected_translatedClusters_aux hS₀ hT hdiam hsep hDL hlt
    (isGapConnected_bridgingGap (connected_intStarGraph d) hP)

/-- **Bridging-Gap Lower Bound in `intLatticeGraph`**: under the cluster diameter bound $D$ and
center separation $L > D$ with $|T| \ge 2$ and $S_0 \ne \emptyset$, the bridging gap of
`translatedClusters T S₀` in `SimpleGraph.intLatticeGraph d` is at least $L - D - 1$. -/
theorem le_bridgingGap_intLatticeGraph_translatedClusters {d D L : ℕ} {S₀ T : Finset (Fin d → ℤ)}
    (hS₀ : S₀.Nonempty) (hT : 2 ≤ T.card)
    (hdiam : ∀ x ∈ S₀, ∀ y ∈ S₀, intLInfDist x y ≤ D)
    (hsep : ∀ t₁ ∈ T, ∀ t₂ ∈ T, t₁ ≠ t₂ → L ≤ intLInfDist t₁ t₂) (hDL : D < L) :
    L - D - 1 ≤ bridgingGap (intLatticeGraph d) (SimpleGraph.connected_intLatticeGraph d)
      (translatedClusters T S₀) :=
  (le_bridgingGap_intStarGraph_translatedClusters hS₀ hT hdiam hsep hDL).trans
    (bridgingGap_anti_graph (intLatticeGraph_le_intStarGraph d)
      (SimpleGraph.connected_intLatticeGraph d) (connected_intStarGraph d) _)

/-- **Disconnectedness in `intStarGraph`**: when $D + 1 < L$, $|T| \ge 2$, and $S_0 \ne \emptyset$,
the induced subgraph of `intStarGraph d` on `translatedClusters T S₀` is not connected. -/
theorem not_connected_induce_intStarGraph_translatedClusters {d D L : ℕ}
    {S₀ T : Finset (Fin d → ℤ)} (hS₀ : S₀.Nonempty) (hT : 2 ≤ T.card)
    (hdiam : ∀ x ∈ S₀, ∀ y ∈ S₀, intLInfDist x y ≤ D)
    (hsep : ∀ t₁ ∈ T, ∀ t₂ ∈ T, t₁ ≠ t₂ → L ≤ intLInfDist t₁ t₂) (hDL : D + 1 < L) :
    ¬ ((intStarGraph d).induce (translatedClusters T S₀ : Set (Fin d → ℤ))).Connected := by
  have hge := le_bridgingGap_intStarGraph_translatedClusters hS₀ hT hdiam hsep (by omega : D < L)
  obtain ⟨t₀, ht₀⟩ := Finset.card_pos.mp (by omega : 0 < T.card)
  have ⟨x₀, hx₀⟩ := hS₀
  have hP : (translatedClusters T S₀).Nonempty :=
    ⟨x₀ + t₀, mem_translatedClusters.mpr ⟨t₀, ht₀, by simpa using hx₀⟩⟩
  rw [← bridgingGap_eq_zero_iff (connected_intStarGraph d) hP]
  omega

/-- **Disconnectedness in `intLatticeGraph`**: when $D + 1 < L$, $|T| \ge 2$, and
$S_0 \ne \emptyset$, the induced subgraph of `SimpleGraph.intLatticeGraph d` on
`translatedClusters T S₀` is not connected. -/
theorem not_connected_induce_intLatticeGraph_translatedClusters {d D L : ℕ}
    {S₀ T : Finset (Fin d → ℤ)} (hS₀ : S₀.Nonempty) (hT : 2 ≤ T.card)
    (hdiam : ∀ x ∈ S₀, ∀ y ∈ S₀, intLInfDist x y ≤ D)
    (hsep : ∀ t₁ ∈ T, ∀ t₂ ∈ T, t₁ ≠ t₂ → L ≤ intLInfDist t₁ t₂) (hDL : D + 1 < L) :
    ¬ ((intLatticeGraph d).induce (translatedClusters T S₀ : Set (Fin d → ℤ))).Connected := by
  intro hconn
  exact not_connected_induce_intStarGraph_translatedClusters hS₀ hT hdiam hsep hDL
    (hconn.mono fun _ _ hadj ↦ intLatticeGraph_le_intStarGraph d hadj)

end TranslatedClusters

section SharpnessWitnesses

/-- **Sharpness & Non-Vacuity Witness on $\mathbb{Z}^2$**: for the $3 \times 3$ box
$S_0 = B^\infty_1(0)$ ($D = 2$) and the four corner centers $T = \{(\pm 8, \pm 8)\}$ ($L = 16$),
the bridging gap of `translatedClusters T S₀` in `intStarGraph 2` equals $16 - 2 - 1 = 13$
exactly. -/
theorem witness_bridgingGap_intStarGraph_translatedClusters_eq :
    let S₀ : Finset (Fin 2 → ℤ) := intLInfBall 0 1
    let T : Finset (Fin 2 → ℤ) := {![-8, -8], ![-8, 8], ![8, -8], ![8, 8]}
    bridgingGap (intStarGraph 2) (connected_intStarGraph 2) (translatedClusters T S₀) = 13 := by
  intro S₀ T
  let t₁ : Fin 2 → ℤ := ![-8, -8]
  let t₂ : Fin 2 → ℤ := ![-8, 8]
  let t₃ : Fin 2 → ℤ := ![8, -8]
  let t₄ : Fin 2 → ℤ := ![8, 8]
  have hS₀_ne : S₀.Nonempty := ⟨0, self_mem_intLInfBall 0 1⟩
  have hT_card : 2 ≤ T.card := by
    have h12 : t₁ ≠ t₂ := fun h ↦ by have := congr_fun h 1; simp [t₁, t₂] at this
    have h13 : t₁ ≠ t₃ := fun h ↦ by have := congr_fun h 0; simp [t₁, t₃] at this
    have h14 : t₁ ≠ t₄ := fun h ↦ by have := congr_fun h 0; simp [t₁, t₄] at this
    have h23 : t₂ ≠ t₃ := fun h ↦ by have := congr_fun h 0; simp [t₂, t₃] at this
    have h24 : t₂ ≠ t₄ := fun h ↦ by have := congr_fun h 0; simp [t₂, t₄] at this
    have h34 : t₃ ≠ t₄ := fun h ↦ by have := congr_fun h 1; simp [t₃, t₄] at this
    have hcard : T.card = 4 := by
      dsimp only [T]
      rw [Finset.card_insert_of_notMem (by simp [t₁, t₂, t₃, t₄, h12, h13, h14]),
        Finset.card_insert_of_notMem (by simp [t₂, t₃, t₄, h23, h24]),
        Finset.card_insert_of_notMem (by simp [t₃, t₄, h34]), Finset.card_singleton]
    omega
  have hdiam : ∀ x ∈ S₀, ∀ y ∈ S₀, intLInfDist x y ≤ 2 := by
    intro x hx y hy
    rw [mem_intLInfBall, intLInfDist_zero_left, intLInfNorm_le_iff] at hx hy
    refine intLInfDist_le_iff.mpr fun i ↦ ?_
    have hxi := hx i
    have hyi := hy i
    omega
  have hsep : ∀ a ∈ T, ∀ b ∈ T, a ≠ b → 16 ≤ intLInfDist a b := by
    intro a ha b hb hab
    have hcoord : ∀ c ∈ T, ∀ i : Fin 2, c i = -8 ∨ c i = 8 := by
      intro c hc i
      simp only [T, Finset.mem_insert, Finset.mem_singleton] at hc
      fin_cases i <;> rcases hc with rfl | rfl | rfl | rfl <;> simp
    obtain ⟨i, hi⟩ : ∃ i : Fin 2, a i ≠ b i := by
      by_contra! h
      exact hab (funext h)
    have h16 : 16 ≤ (a i - b i).natAbs := by
      rcases hcoord a ha i with ha' | ha' <;> rcases hcoord b hb i with hb' | hb' <;> omega
    exact h16.trans (by rw [intLInfDist_def]; exact natAbs_le_intLInfNorm (a - b) i)
  have hlow : 13 ≤ bridgingGap (intStarGraph 2) (connected_intStarGraph 2)
      (translatedClusters T S₀) :=
    le_bridgingGap_intStarGraph_translatedClusters hS₀_ne hT_card hdiam hsep (by omega : 2 < 16)
  let P := translatedClusters T S₀
  have hP_ne : P.Nonempty := ⟨t₁, mem_translatedClusters.mpr ⟨t₁, by simp [T, t₁], by simp [S₀]⟩⟩
  have hup : bridgingGap (intStarGraph 2) (connected_intStarGraph 2) P ≤ 13 := by
    rw [bridgingGap_le_iff (connected_intStarGraph 2) hP_ne]
    let p₁ : Fin 2 → ℤ := ![-7, -7]
    let p₂ : Fin 2 → ℤ := ![-7, 7]
    let p₃ : Fin 2 → ℤ := ![7, 7]
    let p₄ : Fin 2 → ℤ := ![7, -7]
    have hp_mem : ∀ (t x : Fin 2 → ℤ), t ∈ T → (∀ i : Fin 2, (x i).natAbs ≤ 1) →
        x + t ∈ P := fun t x ht hx ↦ by
      rw [mem_translatedClusters]
      refine ⟨t, ht, ?_⟩
      rw [add_sub_cancel_right, mem_intLInfBall, intLInfDist_zero_left, intLInfNorm_le_iff]
      exact hx
    have hp₁P : p₁ ∈ P := by
      have hp_eq : (![1, 1] : Fin 2 → ℤ) + t₁ = p₁ := by ext i; fin_cases i <;> rfl
      exact hp_eq ▸ hp_mem t₁ ![1, 1] (by simp [T, t₁]) (fun i ↦ by fin_cases i <;> decide)
    have hp₂P : p₂ ∈ P := by
      have hp_eq : (![1, -1] : Fin 2 → ℤ) + t₂ = p₂ := by ext i; fin_cases i <;> rfl
      exact hp_eq ▸ hp_mem t₂ ![1, -1] (by simp [T, t₂]) (fun i ↦ by fin_cases i <;> decide)
    have hp₃P : p₃ ∈ P := by
      have hp_eq : (![-1, -1] : Fin 2 → ℤ) + t₄ = p₃ := by ext i; fin_cases i <;> rfl
      exact hp_eq ▸ hp_mem t₄ ![-1, -1] (by simp [T, t₄]) (fun i ↦ by fin_cases i <;> decide)
    have hp₄P : p₄ ∈ P := by
      have hp_eq : (![-1, 1] : Fin 2 → ℤ) + t₃ = p₄ := by ext i; fin_cases i <;> rfl
      exact hp_eq ▸ hp_mem t₃ ![-1, 1] (by simp [T, t₃]) (fun i ↦ by fin_cases i <;> decide)
    let H := (hopGraph (intStarGraph 2) 14).induce (P : Set (Fin 2 → ℤ))
    have hreach_14 : ∀ {a b : Fin 2 → ℤ} (ha : a ∈ P) (hb : b ∈ P),
        intLInfDist a b ≤ 14 → H.Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
      intro a b ha hb hle
      by_cases hab : a = b
      · obtain rfl := hab; exact Reachable.rfl
      · exact Adj.reachable (hopGraph_intStarGraph_adj.mpr ⟨hab, hle⟩)
    have h12 : H.Reachable ⟨p₁, hp₁P⟩ ⟨p₂, hp₂P⟩ :=
      hreach_14 hp₁P hp₂P (intLInfDist_le_iff.mpr fun i ↦ by fin_cases i <;> decide)
    have h23 : H.Reachable ⟨p₂, hp₂P⟩ ⟨p₃, hp₃P⟩ :=
      hreach_14 hp₂P hp₃P (intLInfDist_le_iff.mpr fun i ↦ by fin_cases i <;> decide)
    have h34 : H.Reachable ⟨p₃, hp₃P⟩ ⟨p₄, hp₄P⟩ :=
      hreach_14 hp₃P hp₄P (intLInfDist_le_iff.mpr fun i ↦ by fin_cases i <;> decide)
    have hreach_p₁ : ∀ x : (P : Set (Fin 2 → ℤ)), H.Reachable ⟨p₁, hp₁P⟩ x := by
      rintro ⟨x, hxP⟩
      obtain ⟨t, htT, hxS⟩ := mem_translatedClusters.mp hxP
      rw [mem_intLInfBall, intLInfDist_zero_left, intLInfNorm_le_iff] at hxS
      have hcluster : ∀ (c : Fin 2 → ℤ) (hc : c ∈ P),
          (∀ i : Fin 2, (c i - t i).natAbs ≤ 1) → H.Reachable ⟨c, hc⟩ ⟨x, hxP⟩ := by
        intro c hc hct
        refine hreach_14 hc hxP (intLInfDist_le_iff.mpr fun i ↦ ?_)
        have h1 := hct i
        have h2 := hxS i
        simp only [Pi.sub_apply] at h2
        omega
      simp only [T, Finset.mem_insert, Finset.mem_singleton] at htT
      rcases htT with rfl | rfl | rfl | rfl
      · exact hcluster p₁ hp₁P (fun i ↦ by fin_cases i <;> decide)
      · exact h12.trans (hcluster p₂ hp₂P (fun i ↦ by fin_cases i <;> decide))
      · exact (h12.trans (h23.trans h34)).trans
          (hcluster p₄ hp₄P (fun i ↦ by fin_cases i <;> decide))
      · exact (h12.trans h23).trans (hcluster p₃ hp₃P (fun i ↦ by fin_cases i <;> decide))
    refine ⟨hP_ne, ?_⟩
    have : Nonempty (P : Set (Fin 2 → ℤ)) := ⟨⟨p₁, hp₁P⟩⟩
    exact ⟨fun x y ↦ (hreach_p₁ x).symm.trans (hreach_p₁ y)⟩
  exact le_antisymm hup hlow

/-- **Diagonal-Pair Separation Witness on $\mathbb{Z}^2$**: the diagonal pair
$P = \{(0, 0), (1, 1)\} \subseteq \mathbb{Z}^2$ is immediately adjacent in `intStarGraph 2`
($\mathrm{bridgingGap} = 0$), whereas in `intLatticeGraph 2` it has $\mathrm{bridgingGap} = 1$. -/
theorem witness_bridgingGap_diagonal_pair :
    let P : Finset (Fin 2 → ℤ) := {0, ![1, 1]}
    bridgingGap (intStarGraph 2) (connected_intStarGraph 2) P = 0 ∧
      bridgingGap (intLatticeGraph 2) (SimpleGraph.connected_intLatticeGraph 2) P = 1 := by
  intro P
  have hP_ne : P.Nonempty := ⟨0, by simp [P]⟩
  have h0P : (0 : Fin 2 → ℤ) ∈ P := by simp [P]
  have h1P : (![1, 1] : Fin 2 → ℤ) ∈ P := by simp [P]
  have hmem : ∀ x ∈ P, x = 0 ∨ x = ![1, 1] := by
    intro x hx
    simpa [P] using hx
  have hstar : bridgingGap (intStarGraph 2) (connected_intStarGraph 2) P = 0 := by
    rw [bridgingGap_eq_zero_iff (connected_intStarGraph 2) hP_ne]
    have hadj : ((intStarGraph 2).induce (P : Set (Fin 2 → ℤ))).Adj ⟨0, h0P⟩ ⟨![1, 1], h1P⟩ := by
      change (intStarGraph 2).Adj 0 ![1, 1]
      rw [intStarGraph_adj_iff]
      refine le_antisymm (intLInfDist_le_iff.mpr fun i ↦ by fin_cases i <;> decide) ?_
      have h0 : (1 : ℕ) ≤ ((0 - (![1, 1] : Fin 2 → ℤ)) 0).natAbs := by decide
      exact h0.trans (by rw [intLInfDist_def]; exact natAbs_le_intLInfNorm (0 - ![1, 1]) 0)
    have : Nonempty (P : Set (Fin 2 → ℤ)) := ⟨⟨0, h0P⟩⟩
    refine ⟨fun a b ↦ ?_⟩
    rcases hmem a.1 a.2 with ha | ha <;> rcases hmem b.1 b.2 with hb | hb
    · rw [Subtype.ext (ha.trans hb.symm)]
    · have ha' : a = ⟨0, h0P⟩ := Subtype.ext ha
      have hb' : b = ⟨![1, 1], h1P⟩ := Subtype.ext hb
      rw [ha', hb']; exact hadj.reachable
    · have ha' : a = ⟨![1, 1], h1P⟩ := Subtype.ext ha
      have hb' : b = ⟨0, h0P⟩ := Subtype.ext hb
      rw [ha', hb']; exact hadj.symm.reachable
    · rw [Subtype.ext (ha.trans hb.symm)]
  have hlat_low :
      1 ≤ bridgingGap (intLatticeGraph 2) (SimpleGraph.connected_intLatticeGraph 2) P := by
    by_contra! hlt
    have hzero :
        bridgingGap (intLatticeGraph 2) (SimpleGraph.connected_intLatticeGraph 2) P = 0 := by
      omega
    rw [bridgingGap_eq_zero_iff (SimpleGraph.connected_intLatticeGraph 2) hP_ne] at hzero
    obtain ⟨w⟩ := hzero ⟨0, h0P⟩ ⟨![1, 1], h1P⟩
    have hne : (⟨0, h0P⟩ : (P : Set (Fin 2 → ℤ))) ≠ ⟨![1, 1], h1P⟩ := fun h ↦ by
      have := congr_fun (congrArg Subtype.val h) 0
      simp at this
    have hadj := w.adj_snd (fun hnil ↦ hne (Walk.Nil.eq hnil))
    have h2 : w.snd.1 = ![1, 1] := by
      rcases hmem w.snd.1 w.snd.2 with h0 | h1
      · exact False.elim (hadj.ne (Subtype.ext h0.symm))
      · exact h1
    have hadj_lat : (intLatticeGraph 2).Adj 0 ![1, 1] := by
      simpa [h2] using hadj
    rw [intLatticeGraph_adj, show (Finset.univ : Finset (Fin 2)) = {0, 1} by decide,
      Finset.sum_pair (by decide)] at hadj_lat
    simp at hadj_lat
    omega
  have hlat_up :
      bridgingGap (intLatticeGraph 2) (SimpleGraph.connected_intLatticeGraph 2) P ≤ 1 := by
    rw [bridgingGap_le_iff (SimpleGraph.connected_intLatticeGraph 2) hP_ne]
    have hne : (0 : Fin 2 → ℤ) ≠ ![1, 1] := fun h ↦ by
      have := congr_fun h 0
      simp at this
    have hdist : intL1Dist (0 : Fin 2 → ℤ) ![1, 1] ≤ 2 := by
      rw [intL1Dist_def, intL1Norm_def, show (Finset.univ : Finset (Fin 2)) = {0, 1} by decide,
        Finset.sum_pair (by decide)]
      simp
    have hadj : ((hopGraph (intLatticeGraph 2) 2).induce (P : Set (Fin 2 → ℤ))).Adj
        ⟨0, h0P⟩ ⟨![1, 1], h1P⟩ := hopGraph_intLatticeGraph_adj.mpr ⟨hne, hdist⟩
    have : Nonempty (P : Set (Fin 2 → ℤ)) := ⟨⟨0, h0P⟩⟩
    refine ⟨hP_ne, ⟨fun a b ↦ ?_⟩⟩
    rcases hmem a.1 a.2 with ha | ha <;> rcases hmem b.1 b.2 with hb | hb
    · rw [Subtype.ext (ha.trans hb.symm)]
    · have ha' : a = ⟨0, h0P⟩ := Subtype.ext ha
      have hb' : b = ⟨![1, 1], h1P⟩ := Subtype.ext hb
      rw [ha', hb']; exact hadj.reachable
    · have ha' : a = ⟨![1, 1], h1P⟩ := Subtype.ext ha
      have hb' : b = ⟨0, h0P⟩ := Subtype.ext hb
      rw [ha', hb']; exact hadj.symm.reachable
    · rw [Subtype.ext (ha.trans hb.symm)]
  exact ⟨hstar, le_antisymm hlat_up hlat_low⟩

end SharpnessWitnesses

end Combinatorics.Grid
