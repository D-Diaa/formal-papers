module

public import PaperLib.Combinatorics.SimpleGraph.ConnectivityDensity
public import PaperLib.Meta.Megatheorem
public import Mathlib.Combinatorics.SimpleGraph.Star

import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import TauCeti.Combinatorics.SimpleGraph.Connectivity.EdgeSide

/-!
# Modulo-`2k` Graph Factors, `k`-Divisible Subgraphs, and Thomassen's Theorem

This module develops $k$-divisible subgraphs, parity spanning subgraphs ($k = 1$) via spanning
trees, hypothesis-sharpness counterexamples, and Thomassen's modulo-$2k$ graph factor theorem:

1. **`k`-divisible subgraphs (`PaperLib.SimpleGraph.IsKDivisible`,
   `PaperLib.SimpleGraph.HasNonemptyKDivisibleSubgraph`)**:
   - `IsKDivisible G k` asserts that every vertex has finite neighborhood divisible by `k`, with
     finite-degree equivalence, isomorphism invariance, and `Subgraph` characterization.
   - `HasNonemptyKDivisibleSubgraph G k` asserts existence of a nonempty (`H ≠ ⊥`, i.e., having at
     least one edge) `k`-divisible spanning subgraph `H ≤ G`, with monotonicity, embedding
     pushforward, isomorphism invariance, and equivalence with `G.Subgraph` witnesses having
     nonempty edge set.
2. **Unmarked base case (`k = 1`) and sharpness witnesses (under standard Lean axioms)**:
   - `PaperLib.SimpleGraph.exists_subgraph_degree_modEq_one_of_connected`: every finite connected
     simple graph of even order has a spanning subgraph in which every vertex has odd degree
     (keeping precisely those spanning-tree edges whose fundamental cut splits `V` into two odd
     sets).
   - `PaperLib.SimpleGraph.exists_subgraph_degree_modEq_one_of_isEdgeConnected`: handles the
     `k = 1` case of Thomassen's theorem unconditionally (`5`-edge-connected even-order graphs, also
     `V = ∅`).
   - Sharpness counterexamples: `⊤ : SimpleGraph (Fin 7)` (`6`-edge-connected, odd order) admits no
     all-odd-degree spanning subgraph; `starGraph ⟨0, _⟩ : SimpleGraph (Fin (2 * k))` (even order,
     connected) admits no `k mod 2k` spanning subgraph for `k ≥ 2`;
     `completeBipartiteGraph (Fin k) (Fin k)` has a nonempty `k`-divisible subgraph for `k ≥ 1`;
     `starGraph ⟨0, _⟩ : SimpleGraph (Fin k)` has none for `k ≥ 2`.
3. **Thomassen's modulo-factor pillar and Botler–Colucci–Kohayakawa edge bound**:
   - `PaperLib.SimpleGraph.exists_subgraph_degree_modEq_of_isEdgeConnected` (`megatheorem`):
     Thomassen (2014), Theorem 1 — for `k ≥ 1`, every `(12k - 7)`-edge-connected finite graph of
     even order has a spanning subgraph in which every vertex has degree congruent to `k (mod 2k)`.
   - `@[megatheorem_corollary]`
     `PaperLib.SimpleGraph.card_edgeFinset_lt_of_not_hasNonemptyKDivisibleSubgraph`:
     combining Mader's density theorem (`ConnectivityDensity`) with Thomassen's theorem proves that
     any nonempty finite graph with no nonempty `k`-divisible subgraph has strictly fewer than
     `2 * (12 * k - 6) * Fintype.card V` edges.

## Main declarations

- `PaperLib.SimpleGraph.IsKDivisible`, `PaperLib.SimpleGraph.isKDivisible_iff_degree`
- `PaperLib.SimpleGraph.HasNonemptyKDivisibleSubgraph`,
  `PaperLib.SimpleGraph.hasNonemptyKDivisibleSubgraph_iff_exists_subgraph`
- `PaperLib.SimpleGraph.exists_subgraph_degree_modEq_one_of_connected`
- `PaperLib.SimpleGraph.exists_subgraph_degree_modEq_one_of_isEdgeConnected`
- `PaperLib.SimpleGraph.not_exists_subgraph_degree_modEq_top_fin_seven`
- `PaperLib.SimpleGraph.not_exists_subgraph_degree_modEq_starGraph_two_mul`
- `PaperLib.SimpleGraph.hasNonemptyKDivisibleSubgraph_completeBipartiteGraph_self`
- `PaperLib.SimpleGraph.not_hasNonemptyKDivisibleSubgraph_starGraph`
- `PaperLib.SimpleGraph.exists_subgraph_degree_modEq_of_isEdgeConnected` (`megatheorem`)
- `PaperLib.SimpleGraph.exists_subgraph_degree_modEq_of_isEdgeConnected_fintype`
  (`@[megatheorem_corollary]`)
- `PaperLib.SimpleGraph.exists_nonempty_kDivisible_subgraph_of_two_mul_le`
  (`@[megatheorem_corollary]`)
- `PaperLib.SimpleGraph.card_edgeFinset_lt_of_not_hasNonemptyKDivisibleSubgraph`
  (`@[megatheorem_corollary]`)
-/

public section

open Finset

universe u

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

section KDivisible

variable {V W : Type*}

/-- A simple graph `G` is *`k`-divisible* if every vertex `v : V` has finite neighborhood of
cardinality divisible by `k`. -/
@[expose] def IsKDivisible (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∀ v : V, (G.neighborSet v).Finite ∧ k ∣ (G.neighborSet v).ncard

/-- Definitional expansion of `PaperLib.SimpleGraph.IsKDivisible`. -/
lemma isKDivisible_def (G : SimpleGraph V) (k : ℕ) :
    IsKDivisible G k ↔ ∀ v : V, (G.neighborSet v).Finite ∧ k ∣ (G.neighborSet v).ncard :=
  Iff.rfl

/-- Logical characterization of `PaperLib.SimpleGraph.IsKDivisible`. -/
@[grind =]
theorem isKDivisible_iff {G : SimpleGraph V} {k : ℕ} :
    IsKDivisible G k ↔ ∀ v : V, (G.neighborSet v).Finite ∧ k ∣ (G.neighborSet v).ncard :=
  Iff.rfl

/-- On a finite simple graph with decidable adjacency, `IsKDivisible G k` holds iff `k` divides
`G.degree v` for every vertex `v : V`. -/
theorem isKDivisible_iff_degree [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} :
    IsKDivisible G k ↔ ∀ v : V, k ∣ G.degree v := by
  refine ⟨fun h v ↦ ?_, fun h v ↦ ⟨Set.toFinite _, ?_⟩⟩
  · have hd := (h v).2
    rwa [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, card_neighborSet_eq_degree] at hd
  · rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, card_neighborSet_eq_degree]
    exact h v

/-- The edgeless graph `⊥` is `k`-divisible for every `k : ℕ`. -/
theorem isKDivisible_bot (k : ℕ) : IsKDivisible (⊥ : SimpleGraph V) k := fun _ ↦
  ⟨Set.finite_empty, by simp⟩

/-- Graph isomorphisms preserve and reflect `PaperLib.SimpleGraph.IsKDivisible`. -/
theorem Iso.isKDivisible_iff {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H) {k : ℕ} :
    IsKDivisible G k ↔ IsKDivisible H k := by
  have hncard : ∀ v : V, (H.neighborSet (φ v)).ncard = (G.neighborSet v).ncard ∧
      ((H.neighborSet (φ v)).Finite ↔ (G.neighborSet v).Finite) := fun v ↦ by
    have himg : φ '' G.neighborSet v = H.neighborSet (φ v) := by
      ext w
      refine ⟨?_, ?_⟩
      · rintro ⟨u, hu, rfl⟩
        exact φ.map_rel_iff.mpr hu
      · intro hw
        refine ⟨φ.symm w, ?_, φ.apply_symm_apply w⟩
        exact φ.map_rel_iff.mp (by simpa [φ.apply_symm_apply] using hw)
    rw [← himg, Set.ncard_image_of_injective _ φ.injective,
      Set.finite_image_iff φ.injective.injOn]
    exact ⟨rfl, Iff.rfl⟩
  refine ⟨fun h w ↦ ?_, fun h v ↦ ?_⟩
  · obtain ⟨v, rfl⟩ := φ.surjective w
    obtain ⟨hfin, hdvd⟩ := h v
    exact ⟨(hncard v).2.mpr hfin, (hncard v).1 ▸ hdvd⟩
  · obtain ⟨hfin, hdvd⟩ := h (φ v)
    exact ⟨(hncard v).2.mp hfin, (hncard v).1 ▸ hdvd⟩

/-- A simple graph `G` *contains a nonempty `k`-divisible subgraph* if there exists a spanning
subgraph `H ≤ G` with at least one edge (`H ≠ ⊥`) such that `IsKDivisible H k`. -/
@[expose] def HasNonemptyKDivisibleSubgraph (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ H : SimpleGraph V, H ≤ G ∧ H ≠ ⊥ ∧ IsKDivisible H k

/-- Definitional expansion of `PaperLib.SimpleGraph.HasNonemptyKDivisibleSubgraph`. -/
lemma hasNonemptyKDivisibleSubgraph_def (G : SimpleGraph V) (k : ℕ) :
    HasNonemptyKDivisibleSubgraph G k ↔
      ∃ H : SimpleGraph V, H ≤ G ∧ H ≠ ⊥ ∧ IsKDivisible H k :=
  Iff.rfl

/-- Logical characterization of `PaperLib.SimpleGraph.HasNonemptyKDivisibleSubgraph`. -/
@[grind =]
theorem hasNonemptyKDivisibleSubgraph_iff {G : SimpleGraph V} {k : ℕ} :
    HasNonemptyKDivisibleSubgraph G k ↔
      ∃ H : SimpleGraph V, H ≤ G ∧ H ≠ ⊥ ∧ IsKDivisible H k :=
  Iff.rfl

/-- The edgeless graph `⊥` contains no nonempty `k`-divisible subgraph. -/
theorem not_hasNonemptyKDivisibleSubgraph_bot (k : ℕ) :
    ¬ HasNonemptyKDivisibleSubgraph (⊥ : SimpleGraph V) k := by
  rintro ⟨H, hle, hne, -⟩
  exact hne (le_antisymm hle bot_le)

/-- Monotonicity of `PaperLib.SimpleGraph.HasNonemptyKDivisibleSubgraph` under supergraphs. -/
theorem HasNonemptyKDivisibleSubgraph.mono {G₁ G₂ : SimpleGraph V} {k : ℕ}
    (h : HasNonemptyKDivisibleSubgraph G₁ k) (h12 : G₁ ≤ G₂) :
    HasNonemptyKDivisibleSubgraph G₂ k :=
  let ⟨H, hle, hne, hdiv⟩ := h
  ⟨H, hle.trans h12, hne, hdiv⟩

/-- Graph embeddings preserve `PaperLib.SimpleGraph.HasNonemptyKDivisibleSubgraph`. -/
theorem HasNonemptyKDivisibleSubgraph.of_embedding {H : SimpleGraph W} {G : SimpleGraph V}
    (f : H ↪g G) {k : ℕ} (h : HasNonemptyKDivisibleSubgraph H k) :
    HasNonemptyKDivisibleSubgraph G k := by
  obtain ⟨K, hKH, hKne, hKdiv⟩ := h
  let K' : SimpleGraph V := K.map f.toEmbedding
  have hK'G : K' ≤ G := fun x y hxy ↦ by
    obtain ⟨u, v, huv, rfl, rfl⟩ := (K.map_adj f.toEmbedding x y).mp hxy
    exact f.map_rel_iff.mpr (hKH huv)
  have hK'ne : K' ≠ ⊥ := by
    intro hbot
    apply hKne
    ext u v
    have : K'.Adj (f u) (f v) ↔ False := by simp [hbot]
    refine ⟨fun huv ↦ this.mp ((K.map_adj f.toEmbedding (f u) (f v)).mpr ⟨u, v, huv, rfl, rfl⟩),
      False.elim⟩
  refine ⟨K', hK'G, hK'ne, fun v ↦ ?_⟩
  by_cases hv : ∃ w : W, f w = v
  · obtain ⟨w, rfl⟩ := hv
    have himg : K'.neighborSet (f w) = f '' K.neighborSet w := by
      ext y
      simp only [mem_neighborSet, K', map_adj, Set.mem_image]
      refine ⟨?_, ?_⟩
      · rintro ⟨a, b, hab, haw, rfl⟩
        exact ⟨b, (f.injective haw) ▸ hab, rfl⟩
      · rintro ⟨b, hwb, rfl⟩
        exact ⟨w, b, hwb, rfl, rfl⟩
    rw [himg, Set.ncard_image_of_injective _ f.injective]
    exact ⟨(hKdiv w).1.image f, (hKdiv w).2⟩
  · have hempty : K'.neighborSet v = ∅ := by
      ext y
      simp only [mem_neighborSet, K', map_adj, Set.mem_empty_iff_false, iff_false, not_exists,
        not_and]
      intro a b _ hav _
      exact hv ⟨a, hav⟩
    rw [hempty]
    exact ⟨Set.finite_empty, by simp⟩

/-- Graph isomorphisms preserve and reflect `PaperLib.SimpleGraph.HasNonemptyKDivisibleSubgraph`. -/
theorem Iso.hasNonemptyKDivisibleSubgraph_iff {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) {k : ℕ} :
    HasNonemptyKDivisibleSubgraph G k ↔ HasNonemptyKDivisibleSubgraph H k :=
  ⟨fun h ↦ h.of_embedding φ.toEmbedding, fun h ↦ h.of_embedding φ.symm.toEmbedding⟩

/-- Equivalence between `HasNonemptyKDivisibleSubgraph G k` and the existence of a `G.Subgraph`
with at least one edge whose vertex degrees inside the subgraph are all finite and divisible by
`k`. -/
theorem hasNonemptyKDivisibleSubgraph_iff_exists_subgraph {G : SimpleGraph V} {k : ℕ} :
    HasNonemptyKDivisibleSubgraph G k ↔
      ∃ J : G.Subgraph, J.verts.Nonempty ∧ J.coe.edgeSet.Nonempty ∧
        ∀ v ∈ J.verts, (J.neighborSet v).Finite ∧ k ∣ (J.neighborSet v).ncard := by
  constructor
  · rintro ⟨H, hHG, hHne, hHdiv⟩
    have hex : ∃ u v : V, H.Adj u v := by
      by_contra! hno
      apply hHne
      ext u v
      exact ⟨fun h ↦ (hno u v h).elim, False.elim⟩
    obtain ⟨u₀, v₀, huv₀⟩ := hex
    let J : G.Subgraph :=
      { verts := Set.univ
        Adj := H.Adj
        adj_sub := fun h ↦ hHG h
        edge_vert := fun _ ↦ Set.mem_univ _
        symm := H.symm }
    refine ⟨J, ⟨u₀, Set.mem_univ u₀⟩, ⟨s(⟨u₀, Set.mem_univ u₀⟩, ⟨v₀, Set.mem_univ v₀⟩), huv₀⟩,
      fun v _ ↦ ?_⟩
    have hns : J.neighborSet v = H.neighborSet v := rfl
    rw [hns]
    exact hHdiv v
  · rintro ⟨J, -, ⟨e, he⟩, hJdiv⟩
    induction e using Sym2.inductionOn with
    | _ u v =>
      let H : SimpleGraph V :=
        { Adj := J.Adj
          symm := J.symm
          loopless := ⟨fun x hx ↦ G.loopless.irrefl x (J.adj_sub hx)⟩ }
      have hHG : H ≤ G := fun _ _ h ↦ J.adj_sub h
      have hHne : H ≠ ⊥ := fun hbot ↦ by
        have hadj : H.Adj u.1 v.1 := he
        simp [hbot] at hadj
      refine ⟨H, hHG, hHne, fun x ↦ ?_⟩
      by_cases hx : x ∈ J.verts
      · have hns : H.neighborSet x = J.neighborSet x := rfl
        rw [hns]
        exact hJdiv x hx
      · have hempty : H.neighborSet x = ∅ := by
          ext y
          exact ⟨fun h ↦ hx (J.edge_vert h), False.elim⟩
        rw [hempty]
        exact ⟨Set.finite_empty, by simp⟩

end KDivisible

section ParityBaseAndSharpness

variable {V : Type*}

private lemma odd_sum_iff_odd_card_filter {α : Type*} (s : Finset α) (f : α → ℕ) :
    Odd (∑ a ∈ s, f a) ↔ Odd #(s.filter fun a ↦ Odd (f a)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.filter_insert]
    split_ifs with hfa
    · rw [Finset.card_insert_of_notMem (by simp [ha]), Nat.odd_iff, Nat.odd_iff]
      rw [Nat.odd_iff, Nat.odd_iff] at ih
      have hfa' : f a % 2 = 1 := Nat.odd_iff.mp hfa
      have hsum : (f a + ∑ x ∈ s, f x) % 2 = (f a % 2 + (∑ a ∈ s, f a) % 2) % 2 :=
        Nat.add_mod _ _ _
      have hcard : (#(s.filter fun a ↦ Odd (f a)) + 1) % 2 =
          (#(s.filter fun a ↦ Odd (f a)) % 2 + 1) % 2 := Nat.add_mod _ _ _
      omega
    · rw [Nat.odd_iff, Nat.odd_iff]
      rw [Nat.odd_iff, Nat.odd_iff] at ih
      have hfa' : f a % 2 = 0 := Nat.even_iff.mp (Nat.not_odd_iff_even.mp hfa)
      have hsum : (f a + ∑ x ∈ s, f x) % 2 = (f a % 2 + (∑ a ∈ s, f a) % 2) % 2 :=
        Nat.add_mod _ _ _
      omega

private lemma odd_edgeSide_comm [Fintype V] {T : SimpleGraph V}
    (hTtree : T.IsTree) (heven : Even (Fintype.card V)) {u v : V} (hadj : T.Adj u v) :
    Odd (T.edgeSide u v).card ↔ Odd (T.edgeSide v u).card := by
  classical
  have hbr := isAcyclic_iff_forall_adj_isBridge.mp hTtree.isAcyclic
  have hcompl : (T.edgeSide u v)ᶜ = T.edgeSide v u :=
    (hbr hadj).compl_edgeSide hTtree.connected.preconnected
  have hsum : (T.edgeSide u v).card + (T.edgeSide v u).card = Fintype.card V := by
    have := Finset.card_add_card_compl (T.edgeSide u v)
    rwa [hcompl] at this
  rcases heven with ⟨n, hn⟩
  rw [Nat.odd_iff, Nat.odd_iff]
  omega

/-- **Spanning-tree parity-subgraph base case (`k = 1`)**: every finite connected simple graph of
even order admits a spanning subgraph `H ≤ G` in which every vertex has odd degree (`≡ 1 [MOD 2]`).
-/
theorem exists_subgraph_degree_modEq_one_of_connected [Fintype V] (G : SimpleGraph V)
    (hconn : G.Connected) (heven : Even (Fintype.card V)) :
    ∃ H : SimpleGraph V, H ≤ G ∧ ∀ v : V, (H.neighborSet v).ncard ≡ 1 [MOD 2] := by
  classical
  obtain ⟨T, hTG, hTtree⟩ := hconn.exists_isTree_le
  have hbr := isAcyclic_iff_forall_adj_isBridge.mp hTtree.isAcyclic
  let H : SimpleGraph V :=
    { Adj := fun u v ↦ T.Adj u v ∧ Odd (T.edgeSide u v).card
      symm := ⟨fun _ _ ⟨hadj, hodd⟩ ↦
        ⟨hadj.symm, (odd_edgeSide_comm hTtree heven hadj).mp hodd⟩⟩
      loopless := ⟨fun u ⟨hadj, _⟩ ↦ T.loopless.irrefl u hadj⟩ }
  refine ⟨H, fun u v h ↦ hTG h.1, fun v ↦ ?_⟩
  have hpart : Finset.univ.erase v = (T.neighborFinset v).biUnion fun y ↦ T.edgeSide y v := by
    ext z
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_biUnion,
      mem_neighborFinset]
    refine ⟨fun hzv ↦ (hTtree.connected v z).exists_adj_mem_edgeSide hzv, ?_⟩
    rintro ⟨y, hvy, hzy⟩ rfl
    exact (hbr hvy.symm).notMem_edgeSide hzy
  have hdisj : ((T.neighborFinset v : Finset V) : Set V).PairwiseDisjoint
      (fun y ↦ T.edgeSide y v) := by
    intro y₁ hy₁ y₂ hy₂ hne
    rw [Finset.mem_coe, mem_neighborFinset] at hy₁ hy₂
    refine Finset.disjoint_left.mpr fun z hz₁ hz₂ ↦ ?_
    obtain ⟨p₂⟩ := mem_edgeSide.mp hz₂
    have hy₂_mem : y₂ ∈ T.edgeSide y₁ v := by
      suffices key : ∀ {a b : V} (q : (T.deleteEdges {s(y₂, v)}).Walk a b),
          a ∈ T.edgeSide y₂ v → (b ∈ T.edgeSide y₁ v → a ∈ T.edgeSide y₁ v) from
        key p₂ (self_mem_edgeSide T y₂ v) hz₁
      intro a b q
      induction q with
      | nil => exact fun _ ↦ id
      | @cons a c b hadj q ih =>
        intro ha hb
        have hac_T : T.Adj a c := (deleteEdges_adj.mp hadj).1
        have hc : c ∈ T.edgeSide y₂ v :=
          mem_edgeSide.mpr ((mem_edgeSide.mp ha).trans hadj.reachable)
        have ha_ne : a ≠ v := fun h ↦ (hbr hy₂.symm).notMem_edgeSide (h ▸ ha)
        have hc_ne : c ≠ v := fun h ↦ (hbr hy₂.symm).notMem_edgeSide (h ▸ hc)
        exact (hac_T.mem_edgeSide_iff_of_ne ha_ne hc_ne).mpr (ih hc hb)
    exact (hbr hy₁.symm).notMem_edgeSide_of_adj hy₂ hne.symm hy₂_mem
  have hcard_sum : Fintype.card V - 1 = ∑ y ∈ T.neighborFinset v, (T.edgeSide y v).card := by
    have hcard_eq : (Finset.univ.erase v).card =
        ((T.neighborFinset v).biUnion fun y ↦ T.edgeSide y v).card :=
      congrArg Finset.card hpart
    rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ,
      Finset.card_biUnion hdisj] at hcard_eq
    exact hcard_eq
  have hVpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr hconn.nonempty
  have hodd_sub : Odd (Fintype.card V - 1) := by
    rcases heven with ⟨n, hn⟩
    exact ⟨n - 1, by omega⟩
  have hodd_sum : Odd (∑ y ∈ T.neighborFinset v, (T.edgeSide y v).card) := by
    rwa [← hcard_sum]
  have hodd_filt : Odd #((T.neighborFinset v).filter fun y ↦ Odd (T.edgeSide y v).card) :=
    (odd_sum_iff_odd_card_filter (T.neighborFinset v) fun y ↦ (T.edgeSide y v).card).mp hodd_sum
  have hfilt_eq : (T.neighborFinset v).filter (fun y ↦ Odd (T.edgeSide y v).card) =
      H.neighborFinset v := by
    ext y
    simp only [Finset.mem_filter, mem_neighborFinset, H]
    exact ⟨fun ⟨hvy, hodd⟩ ↦ ⟨hvy, (odd_edgeSide_comm hTtree heven hvy).symm.mp hodd⟩,
      fun ⟨hvy, hodd⟩ ↦ ⟨hvy, (odd_edgeSide_comm hTtree heven hvy).mp hodd⟩⟩
  rw [hfilt_eq, card_neighborFinset_eq_degree] at hodd_filt
  rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, card_neighborSet_eq_degree, Nat.ModEq,
    Nat.odd_iff.mp hodd_filt]

/-- Unconditional `k = 1` case of Thomassen's modulo-factor theorem under standard Lean axioms:
any `5`-edge-connected finite graph of even order admits an all-odd-degree spanning subgraph. -/
theorem exists_subgraph_degree_modEq_one_of_isEdgeConnected [Finite V] (G : SimpleGraph V)
    (heven : Even (Nat.card V)) (hconn : G.IsEdgeConnected 5) :
    ∃ H : SimpleGraph V, H ≤ G ∧ ∀ v : V, (H.neighborSet v).ncard ≡ 1 [MOD 2] := by
  cases isEmpty_or_nonempty V
  · exact ⟨⊥, bot_le, fun v ↦ isEmptyElim v⟩
  · have := Fintype.ofFinite V
    have hGconn : G.Connected := hconn.connected (by decide)
    rw [Nat.card_eq_fintype_card] at heven
    exact exists_subgraph_degree_modEq_one_of_connected G hGconn heven

/-- **Sharpness counterexample (necessity of even order)**: `⊤ : SimpleGraph (Fin 7)` is
`6`-edge-connected (hence `(12 * 1 - 7)`-edge-connected), yet has no spanning subgraph in which
every vertex has degree congruent to `1 [MOD 2]`. -/
theorem not_exists_subgraph_degree_modEq_top_fin_seven :
    (⊤ : SimpleGraph (Fin 7)).IsEdgeConnected 5 ∧
      ¬ ∃ H : SimpleGraph (Fin 7), H ≤ (⊤ : SimpleGraph (Fin 7)) ∧
        ∀ v : Fin 7, (H.neighborSet v).ncard ≡ 1 [MOD 2] := by
  classical
  refine ⟨?_, ?_⟩
  · refine isEdgeConnected_iff_forall_card_edgeBoundaryFinset.mpr fun S hS hSc ↦ ?_
    have hle : S.card * Sᶜ.card ≤ ((⊤ : SimpleGraph (Fin 7)).edgeBoundaryFinset S).card := by
      rw [← Finset.card_product]
      refine Finset.card_le_card_of_injOn (fun p ↦ s(p.1, p.2)) ?_ ?_
      · rintro ⟨x, y⟩ hxy
        obtain ⟨hx, hy⟩ := Finset.mem_product.mp (Finset.mem_coe.mp hxy)
        have hne : x ≠ y := fun h ↦ (Finset.mem_compl.mp hy) (h ▸ hx)
        rw [Finset.mem_coe, sym2_mem_edgeBoundaryFinset_iff]
        exact ⟨hne, Or.inl ⟨hx, Finset.mem_compl.mp hy⟩⟩
      · rintro ⟨x₁, y₁⟩ h₁ ⟨x₂, y₂⟩ h₂ heq
        obtain ⟨hx₁, hy₁⟩ := Finset.mem_product.mp (Finset.mem_coe.mp h₁)
        obtain ⟨hx₂, hy₂⟩ := Finset.mem_product.mp (Finset.mem_coe.mp h₂)
        rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rfl
        · exact ((Finset.mem_compl.mp hy₁) hx₂).elim
    have hsum : S.card + Sᶜ.card = 7 := by simp
    have hpos₁ : 1 ≤ S.card := hS.card_pos
    have hpos₂ : 1 ≤ Sᶜ.card := hSc.card_pos
    have hmul : 5 ≤ S.card * Sᶜ.card := by nlinarith
    exact hmul.trans hle
  · rintro ⟨H, -, hmod⟩
    have hodd : ∀ v : Fin 7, H.degree v % 2 = 1 := fun v ↦ by
      have hm := hmod v
      rwa [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, card_neighborSet_eq_degree,
        Nat.ModEq] at hm
    have hsum_mod : (∑ v : Fin 7, H.degree v) % 2 = 1 := by
      have hodd_sum : Odd (∑ v : Fin 7, H.degree v) := by
        rw [odd_sum_iff_odd_card_filter]
        have hcard : #(Finset.univ.filter fun v : Fin 7 ↦ Odd (H.degree v)) = 7 := by
          rw [Finset.filter_true_of_mem fun v _ ↦ by
            have hm := hmod v
            rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, card_neighborSet_eq_degree,
              Nat.ModEq] at hm
            exact Nat.odd_iff.mpr (by omega), Finset.card_univ, Fintype.card_fin]
        convert (by decide : Odd (7 : ℕ))
      exact Nat.odd_iff.mp hodd_sum
    have hhand := H.sum_degrees_eq_twice_card_edges
    omega

/-- **Sharpness counterexample (necessity of high edge-connectivity for `k ≥ 2`)**: for every
`k ≥ 2`, `starGraph ⟨0, _⟩ : SimpleGraph (Fin (2 * k))` is a connected even-order graph, yet has no
spanning subgraph in which every vertex has degree congruent to `k [MOD 2 * k]`. -/
theorem not_exists_subgraph_degree_modEq_starGraph_two_mul {k : ℕ} (hk : 2 ≤ k) :
    (starGraph (⟨0, by omega⟩ : Fin (2 * k))).Connected ∧ Even (Fintype.card (Fin (2 * k))) ∧
      ¬ ∃ H : SimpleGraph (Fin (2 * k)), H ≤ starGraph (⟨0, by omega⟩ : Fin (2 * k)) ∧
        ∀ v : Fin (2 * k), (H.neighborSet v).ncard ≡ k [MOD 2 * k] := by
  classical
  let root : Fin (2 * k) := ⟨0, by omega⟩
  let G := starGraph root
  refine ⟨?_, ?_, ?_⟩
  · rw [connected_iff_exists_forall_reachable]
    refine ⟨root, fun w ↦ ?_⟩
    by_cases hw : w = root
    · exact hw ▸ Reachable.rfl
    · exact (starGraph_adj.mpr ⟨Ne.symm hw, Or.inl rfl⟩).reachable
  · rw [Fintype.card_fin]
    exact ⟨k, two_mul k⟩
  · rintro ⟨H, hHG, hmod⟩
    let leaf : Fin (2 * k) := ⟨1, by omega⟩
    have hleaf_ne : leaf ≠ root := fun h ↦ by
      have := congrArg Fin.val h
      simp [leaf, root] at this
    have hdeg_le : H.degree leaf ≤ 1 := by
      rw [← card_neighborFinset_eq_degree]
      refine (Finset.card_le_card (t := G.neighborFinset leaf) fun w hw ↦ ?_).trans ?_
      · exact (mem_neighborFinset G leaf w).mpr (hHG ((mem_neighborFinset H leaf w).mp hw))
      · rw [card_neighborFinset_eq_degree, degree_starGraph_of_ne_center hleaf_ne]
    have hm := hmod leaf
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, card_neighborSet_eq_degree, Nat.ModEq,
      Nat.mod_eq_of_lt (by omega : H.degree leaf < 2 * k),
      Nat.mod_eq_of_lt (by omega : k < 2 * k)] at hm
    omega

/-- Positive `IsKDivisible` witness: for `k ≥ 1`, `completeBipartiteGraph (Fin k) (Fin k)`
contains a nonempty `k`-divisible subgraph (itself). -/
theorem hasNonemptyKDivisibleSubgraph_completeBipartiteGraph_self {k : ℕ} (hk : 1 ≤ k) :
    HasNonemptyKDivisibleSubgraph (completeBipartiteGraph (Fin k) (Fin k)) k := by
  classical
  let G := completeBipartiteGraph (Fin k) (Fin k)
  let z : Fin k := ⟨0, hk⟩
  have hne : G ≠ ⊥ := fun hbot ↦ by
    have hadj : G.Adj (Sum.inl z) (Sum.inr z) := by simp [G]
    simp [hbot] at hadj
  refine ⟨G, le_rfl, hne, isKDivisible_iff_degree.mpr fun v ↦ ?_⟩
  have hdeg : G.degree v = k := by
    rw [← card_neighborFinset_eq_degree]
    cases v with
    | inl i =>
      have hbij : G.neighborFinset (Sum.inl i) =
          (Finset.univ : Finset (Fin k)).map Function.Embedding.inr := by
        ext x; cases x <;> simp [G]
      rw [hbij, Finset.card_map, Finset.card_univ, Fintype.card_fin]
    | inr j =>
      have hbij : G.neighborFinset (Sum.inr j) =
          (Finset.univ : Finset (Fin k)).map Function.Embedding.inl := by
        ext x; cases x <;> simp [G]
      rw [hbij, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  rw [hdeg]

/-- Negative `IsKDivisible` witness: for `k ≥ 2`, the star `starGraph ⟨0, _⟩ : SimpleGraph (Fin k)`
contains no nonempty `k`-divisible subgraph (every nonempty subgraph has a leaf of degree `1`). -/
theorem not_hasNonemptyKDivisibleSubgraph_starGraph {k : ℕ} (hk : 2 ≤ k) :
    ¬ HasNonemptyKDivisibleSubgraph (starGraph (⟨0, by omega⟩ : Fin k)) k := by
  classical
  let root : Fin k := ⟨0, by omega⟩
  let G := starGraph root
  rintro ⟨H, hHG, hHne, hHdiv⟩
  have hex : ∃ u v : Fin k, H.Adj u v := by
    by_contra! hno
    apply hHne
    ext u v
    exact ⟨fun h ↦ (hno u v h).elim, False.elim⟩
  obtain ⟨u, v, huv⟩ := hex
  have huvG : G.Adj u v := hHG huv
  obtain ⟨huv_ne, rfl | rfl⟩ := starGraph_adj.mp huvG
  · have hdeg_ge : 1 ≤ H.degree v := by
      rw [← card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨root, (mem_neighborFinset H v root).mpr huv.symm⟩
    have hdeg_le : H.degree v ≤ 1 := by
      rw [← card_neighborFinset_eq_degree]
      refine (Finset.card_le_card fun w hw ↦
        (mem_neighborFinset G v w).mpr (hHG ((mem_neighborFinset H v w).mp hw))).trans ?_
      rw [card_neighborFinset_eq_degree, degree_starGraph_of_ne_center huv_ne.symm]
    have hdvd : k ∣ H.degree v := (isKDivisible_iff_degree.mp hHdiv) v
    have h1 : k ∣ 1 := (show H.degree v = 1 by omega) ▸ hdvd
    have hle := Nat.le_of_dvd (by decide) h1
    omega
  · have hdeg_ge : 1 ≤ H.degree u := by
      rw [← card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨root, (mem_neighborFinset H u root).mpr huv⟩
    have hdeg_le : H.degree u ≤ 1 := by
      rw [← card_neighborFinset_eq_degree]
      refine (Finset.card_le_card fun w hw ↦
        (mem_neighborFinset G u w).mpr (hHG ((mem_neighborFinset H u w).mp hw))).trans ?_
      rw [card_neighborFinset_eq_degree, degree_starGraph_of_ne_center huv_ne]
    have hdvd : k ∣ H.degree u := (isKDivisible_iff_degree.mp hHdiv) u
    have h1 : k ∣ 1 := (show H.degree u = 1 by omega) ▸ hdvd
    have hle := Nat.le_of_dvd (by decide) h1
    omega

end ParityBaseAndSharpness

section ThomassenModuloFactor

/-- **Thomassen's Modulo-`2k` Factor Theorem** (Thomassen 2014, *J. Combin. Theory Ser. B* 106,
174–177, Theorem 1): if `k ≥ 1` and `G` is a `(12 * k - 7)`-edge-connected finite simple graph on
an even number of vertices, then `G` has a spanning subgraph `H ≤ G` in which every vertex has
degree congruent to `k` modulo `2 * k`. -/
megatheorem exists_subgraph_degree_modEq_of_isEdgeConnected
    {V : Type u} [Finite V] (G : SimpleGraph V) {k : ℕ} (hk : 1 ≤ k)
    (heven : Even (Nat.card V))
    (hconn : G.IsEdgeConnected ((12 * k - 7 : ℕ) : ℕ∞)) :
    ∃ H : SimpleGraph V, H ≤ G ∧ ∀ v : V, (H.neighborSet v).ncard ≡ k [MOD 2 * k]

/-- `[Fintype V]` / `SimpleGraph.degree` interface for Thomassen's modulo-`2k` factor theorem. -/
@[megatheorem_corollary]
theorem exists_subgraph_degree_modEq_of_isEdgeConnected_fintype
    {V : Type u} [Fintype V] (G : SimpleGraph V) {k : ℕ} (hk : 1 ≤ k)
    (heven : Even (Fintype.card V))
    (hconn : G.IsEdgeConnected ((12 * k - 7 : ℕ) : ℕ∞)) :
    ∃ (H : SimpleGraph V) (_ : DecidableRel H.Adj),
      H ≤ G ∧ ∀ v : V, H.degree v ≡ k [MOD 2 * k] := by
  classical
  have hev' : Even (Nat.card V) := by rwa [Nat.card_eq_fintype_card]
  obtain ⟨H, hHG, hmod⟩ := exists_subgraph_degree_modEq_of_isEdgeConnected G hk hev' hconn
  refine ⟨H, Classical.decRel H.Adj, hHG, fun v ↦ ?_⟩
  have hv := hmod v
  rwa [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, card_neighborSet_eq_degree] at hv

/-- **Dense graphs contain nonempty `k`-divisible subgraphs**: for `k ≥ 1`, any finite simple
graph on a nonempty vertex type satisfying `#G.edgeFinset ≥ 2 * (12 * k - 6) * Fintype.card V`
contains a nonempty `k`-divisible subgraph. -/
@[megatheorem_corollary]
theorem exists_nonempty_kDivisible_subgraph_of_two_mul_le {V : Type u} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} (hk : 1 ≤ k)
    (he : 2 * (12 * k - 6) * Fintype.card V ≤ #G.edgeFinset) :
    HasNonemptyKDivisibleSubgraph G k := by
  classical
  have hm : 2 ≤ 12 * k - 6 := by omega
  obtain ⟨U, hUne, hUeven, hUconn⟩ :=
    exists_even_card_induce_isEdgeConnected_of_two_mul_le G hm he
  have hsub : (12 * k - 6) - 1 = 12 * k - 7 := by omega
  rw [hsub] at hUconn
  have hevU : Even (Nat.card (U : Set V)) := by
    rwa [Nat.card_coe_set_eq, Set.ncard_coe_finset]
  obtain ⟨H₀, hH₀le, hH₀mod⟩ :=
    exists_subgraph_degree_modEq_of_isEdgeConnected (G.induce (U : Set V)) hk hevU hUconn
  let H : SimpleGraph V :=
    { Adj := fun x y ↦ ∃ hx : x ∈ U, ∃ hy : y ∈ U, H₀.Adj ⟨x, hx⟩ ⟨y, hy⟩
      symm := ⟨fun _ _ ⟨hx, hy, hadj⟩ ↦ ⟨hy, hx, hadj.symm⟩⟩
      loopless := ⟨fun _ ⟨hx, _, hadj⟩ ↦ H₀.loopless.irrefl ⟨_, hx⟩ hadj⟩ }
  have hHG : H ≤ G := fun _ _ ⟨hx, hy, hadj⟩ ↦ hH₀le hadj
  obtain ⟨u₀, hu₀⟩ := hUne
  have hpos₀ : 0 < (H₀.neighborSet ⟨u₀, hu₀⟩).ncard := by
    by_contra h0
    have hz : (H₀.neighborSet ⟨u₀, hu₀⟩).ncard = 0 := by omega
    have hm₀ := hH₀mod ⟨u₀, hu₀⟩
    rw [hz, Nat.ModEq, Nat.zero_mod, Nat.mod_eq_of_lt (by omega : k < 2 * k)] at hm₀
    omega
  obtain ⟨u₁, hu₁⟩ := Set.ncard_pos (Set.toFinite _) |>.mp hpos₀
  have hHne : H ≠ ⊥ := fun hbot ↦ by
    have hadj : H.Adj u₀ u₁.1 := ⟨hu₀, u₁.2, hu₁⟩
    simp [hbot] at hadj
  refine ⟨H, hHG, hHne, fun v ↦ ⟨Set.toFinite _, ?_⟩⟩
  by_cases hv : v ∈ U
  · have himg : Subtype.val '' H₀.neighborSet ⟨v, hv⟩ = H.neighborSet v := by
      ext w
      simp only [Set.mem_image, mem_neighborSet, H]
      refine ⟨?_, ?_⟩
      · rintro ⟨y, hy, rfl⟩
        exact ⟨hv, y.2, hy⟩
      · rintro ⟨_, hw, hadj⟩
        exact ⟨⟨w, hw⟩, hadj, rfl⟩
    rw [← himg, Set.ncard_image_of_injective _ Subtype.val_injective]
    have hm := hH₀mod ⟨v, hv⟩
    rw [Nat.ModEq, Nat.mod_eq_of_lt (by omega : k < 2 * k)] at hm
    refine Nat.dvd_of_mod_eq_zero ?_
    rw [← Nat.mod_mod_of_dvd (H₀.neighborSet ⟨v, hv⟩).ncard ⟨2, Nat.mul_comm 2 k⟩, hm,
      Nat.mod_self]
  · have hempty : H.neighborSet v = ∅ := by
      ext w
      simp only [mem_neighborSet, H, Set.mem_empty_iff_false, iff_false, not_exists]
      intro hv' _ _
      exact hv hv'
    rw [hempty, Set.ncard_empty]
    exact dvd_zero k

/-- **Botler–Colucci–Kohayakawa edge-density bound**: if `k ≥ 1` and a finite simple graph `G`
on a nonempty vertex type contains no nonempty `k`-divisible subgraph, then
`#G.edgeFinset < 2 * (12 * k - 6) * Fintype.card V`. -/
@[megatheorem_corollary]
theorem card_edgeFinset_lt_of_not_hasNonemptyKDivisibleSubgraph {V : Type u} [Fintype V]
    [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} (hk : 1 ≤ k)
    (hno : ¬ HasNonemptyKDivisibleSubgraph G k) :
    #G.edgeFinset < 2 * (12 * k - 6) * Fintype.card V := by
  by_contra! hle
  exact hno (exists_nonempty_kDivisible_subgraph_of_two_mul_le G hk hle)

end ThomassenModuloFactor

end PaperLib.SimpleGraph
