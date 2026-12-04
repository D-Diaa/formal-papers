module

public import PaperLib.Probability.Combinatorics.FreeProcess.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Copy
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Combinatorics.SimpleGraph.Paths

import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.SimpleGraph.Paths

/-!
# Graph Saturation Bridge Lemmas, Cycle Characterization, and Kászonyi–Tuza Bound

Foundational bridge lemmas and classical bounds on canonical `SimpleGraph` saturation carriers
from `PaperLib.Probability.Combinatorics.FreeProcess.Basic`:

1. **Adjacency/copy bridges and cycle characterization**:
   equivalence between `SimpleGraph.IsSaturated` and the missing-edge subgraph condition
   (`SimpleGraph.isSaturated_iff_forall_isContained`), `Finset`-card characterization of
   `SimpleGraph.saturationNumber` (`SimpleGraph.saturationNumber_eq_ite_saturationEdgeCounts`),
   isomorphism invariance, attainment, and the path-of-length-`k - 1` characterization of
   `cycleGraph k`-saturated graphs (`3 ≤ k`).
2. **Kászonyi–Tuza upper bound (1986)**:
   `SimpleGraph.two_mul_saturationNumber_le_of_isMaximumIndepSet`, proving
   `2 * saturationNumber n F ≤ (2 * b + d - 1) * n - b * (b + d)` whenever `F` has at least one
   edge, `S` is a maximum independent set of `F`, `b = |V(F)| - |S| - 1`,
   `d = min_{x ∈ V(F) \ S} |N_F(x) ∩ S|`, and `|V(F)| ≤ n`.

## Main declarations

* `SimpleGraph.isSaturated_iff_forall_isContained`, `SimpleGraph.IsSaturated.free`,
  `SimpleGraph.IsSaturated.isContained_sup_edge`, `SimpleGraph.Iso.isSaturated_iff`,
  `SimpleGraph.exists_isSaturated_supergraph`, `SimpleGraph.isSaturated_cycleGraph_iff`,
  `SimpleGraph.IsSaturated.connected_of_cycleGraph`,
  `SimpleGraph.IsSaturated.dist_le_of_cycleGraph`.
* `SimpleGraph.saturationEdgeCounts`, `SimpleGraph.saturationNumber_eq_ite_saturationEdgeCounts`,
  `SimpleGraph.saturationNumber_le_card_edgeFinset`,
  `SimpleGraph.exists_isSaturated_card_edgeFinset_eq_saturationNumber`,
  `SimpleGraph.saturationNumber_congr_right`, `SimpleGraph.saturationNumber_bot_of_card_le`,
  `SimpleGraph.saturationNumber_bot_of_lt_card`.
* `SimpleGraph.two_mul_saturationNumber_le_of_isMaximumIndepSet`,
  `SimpleGraph.saturationNumber_le_of_isMaximumIndepSet`.
-/

public section

open Finset

namespace SimpleGraph

/-! ### 1. Saturation Predicates and Basic Bounds -/

section IsSaturated

variable {V V' W W' : Type*}

/-- Equivalence between `F.IsSaturated G` and the explicit missing-edge subgraph creation
characterization. -/
theorem isSaturated_iff_forall_isContained (F : SimpleGraph W) (G : SimpleGraph V) :
    IsSaturated F G ↔
      F.Free G ∧ ∀ ⦃u v : V⦄, u ≠ v → ¬G.Adj u v → F ⊑ (G ⊔ fromEdgeSet {s(u, v)}) := by
  rw [isSaturated_iff]
  refine and_congr_right fun _ ↦ ?_
  rw [Set.eq_empty_iff_forall_notMem]
  refine ⟨fun h u v hne hadj ↦ ?_, fun h e he ↦ ?_⟩
  · by_contra hfree
    exact h s(u, v) (mem_openEdgeSet.mpr
      ⟨by simp [hne], by simpa [mem_edgeSet] using hadj, hfree⟩)
  · rcases e with ⟨u, v⟩
    rw [mem_openEdgeSet] at he
    have hne : u ≠ v := by simpa [mem_edgeSet] using he.1
    have hadj : ¬G.Adj u v := by simpa [mem_edgeSet] using he.2.1
    exact he.2.2 (h hne hadj)

/-- If `G` is `F`-saturated, then `G` is `F`-free. -/
lemma IsSaturated.free' {F : SimpleGraph W} {G : SimpleGraph V} (h : IsSaturated F G) :
    F.Free G :=
  h.1

/-- If `G` is `F`-saturated and `u ≠ v` are nonadjacent in `G`, then `G ⊔ fromEdgeSet {s(u, v)}`
contains a copy of `F`. -/
lemma IsSaturated.isContained_sup_edge' {F : SimpleGraph W} {G : SimpleGraph V}
    (h : IsSaturated F G) {u v : V} (hne : u ≠ v) (hadj : ¬G.Adj u v) :
    F ⊑ (G ⊔ fromEdgeSet {s(u, v)}) :=
  ((isSaturated_iff_forall_isContained F G).mp h).2 hne hadj

/-- Transport of graph saturation along graph isomorphisms on both the pattern and the host. -/
theorem Iso.isSaturated_iff' {F : SimpleGraph W} {F' : SimpleGraph W'}
    {G : SimpleGraph V} {G' : SimpleGraph V'} (eF : F ≃g F') (eG : G ≃g G') :
    IsSaturated F G ↔ IsSaturated F' G' := by
  rw [isSaturated_iff_forall_isContained, isSaturated_iff_forall_isContained]
  have isoSup (u v : V) :
      (G ⊔ fromEdgeSet {s(u, v)}) ≃g (G' ⊔ fromEdgeSet {s(eG u, eG v)}) :=
    { toEquiv := eG.toEquiv
      map_rel_iff' := by
        intro a b
        change (G' ⊔ fromEdgeSet {s(eG u, eG v)}).Adj (eG a) (eG b) ↔
          (G ⊔ fromEdgeSet {s(u, v)}).Adj a b
        simp [sup_adj, fromEdgeSet_adj, eG.map_rel_iff, eG.injective.eq_iff] }
  have isoSupSym (u' v' : V') :
      (G ⊔ fromEdgeSet {s(eG.symm u', eG.symm v')}) ≃g (G' ⊔ fromEdgeSet {s(u', v')}) := by
    simpa using isoSup (eG.symm u') (eG.symm v')
  refine ⟨fun h ↦ ⟨(free_congr eF eG).mp h.1, fun u' v' hne hadj ↦ ?_⟩,
    fun h ↦ ⟨(free_congr eF eG).mpr h.1, fun u v hne hadj ↦ ?_⟩⟩
  · have h1 := h.2 (eG.symm.injective.ne hne) fun ha ↦
      hadj (eG.symm.map_adj_iff.mp (by simpa using ha))
    exact (isContained_congr eF (isoSupSym u' v')).mp h1
  · have h1 := h.2 (eG.injective.ne hne) fun ha ↦
      hadj (eG.map_adj_iff.mp (by simpa using ha))
    exact (isContained_congr eF (isoSup u v)).mpr h1

/-- Every finite `F`-free simple graph `G₀` extends to an `F`-saturated spanning supergraph `G`
on the same vertex type. -/
theorem exists_isSaturated_supergraph [Finite V] {F : SimpleGraph W} {G₀ : SimpleGraph V}
    (hG₀ : F.Free G₀) : ∃ G : SimpleGraph V, G₀ ≤ G ∧ IsSaturated F G := by
  obtain ⟨G, hle, hsat⟩ := exists_isHostSaturated_ge (H := ⊤) le_top hG₀
  exact ⟨G, hle, isHostSaturated_top_iff.mp hsat⟩

/-- Path characterization of `C_k`-saturated graphs (`3 ≤ k`): a simple graph `G` is
`cycleGraph k`-saturated if and only if `G` is `cycleGraph k`-free and every pair of distinct
nonadjacent vertices `u ≠ v` is joined by a simple path walk in `G` of length `k - 1`. -/
theorem isSaturated_cycleGraph_iff {k : ℕ} (hk : 3 ≤ k) {G : SimpleGraph V} :
    IsSaturated (cycleGraph k) G ↔
      (cycleGraph k).Free G ∧
        ∀ ⦃u v : V⦄, u ≠ v → ¬G.Adj u v →
          ∃ p : G.Walk u v, p.IsPath ∧ p.length = k - 1 := by
  classical
  rw [isSaturated_iff_forall_isContained]
  refine and_congr_right fun hfree ↦ ⟨fun hsat u v hne hadj ↦ ?_, fun hpath u v hne hadj ↦ ?_⟩
  · obtain ⟨r, c, hc, hlen⟩ := (cycleGraph_isContained_iff (by omega : 2 < k)).mp (hsat hne hadj)
    let e : Sym2 V := s(u, v)
    have he : e ∈ c.edges := by
      by_contra hem
      have hadj_all : ∀ f ∈ c.edges, f ∈ G.edgeSet := by
        intro f hf
        rcases f with ⟨a, b⟩
        have hadj' : (G ⊔ fromEdgeSet {e}).Adj a b := c.adj_of_mem_edges hf
        rcases hadj' with hG | hsing
        · exact hG
        · rw [fromEdgeSet_adj, Set.mem_singleton_iff] at hsing
          exact False.elim (hem (hsing.1 ▸ hf))
      have hcyc : (c.transfer G hadj_all).IsCycle := hc.transfer hadj_all
      exact hfree ((cycleGraph_isContained_iff (by omega : 2 < k)).mpr
        ⟨r, c.transfer G hadj_all, hcyc, by rw [c.length_transfer, hlen]⟩)
    have hu_supp : u ∈ c.support := c.fst_mem_support_of_mem_edges he
    let c' := c.rotate u hu_supp
    have hc' : c'.IsCycle := (Walk.isCycle_rotate hu_supp).mpr hc
    have hc'len : c'.length = k := (c.length_rotate u hu_supp).trans hlen
    have he' : e ∈ c'.edges := (c.rotate_edges u hu_supp).perm.mem_iff.mpr he
    have hv_eq_snd_or_pen : v = c'.snd ∨ v = c'.penultimate :=
      hc'.isPath_tail.eq_snd_or_eq_penultimate_of_end_mem_edges he'
    rcases hv_eq_snd_or_pen with hvs | hvp
    · have hnil := hc'.not_nil
      have hadj_tail : (G ⊔ fromEdgeSet {e}).Adj u c'.snd := c'.adj_snd hnil
      let q : (G ⊔ fromEdgeSet {e}).Walk c'.snd u := c'.tail
      have hceq : c' = Walk.cons hadj_tail q := (c'.cons_tail_eq hnil).symm
      have hq_path : q.IsPath := hc'.isPath_tail
      have hq_len : q.length = k - 1 := by
        have := congrArg Walk.length hceq
        rw [Walk.length_cons] at this
        omega
      have he_not_q : e ∉ q.edges := by
        have hnd := hc'.edges_nodup
        rw [hceq, Walk.edges_cons, List.nodup_cons] at hnd
        have hsym : s(u, c'.snd) = e := by simp [e, hvs]
        simpa [hsym] using hnd.1
      have htr : ∀ f ∈ q.edges, f ∈ G.edgeSet := by
        intro f hf
        rcases f with ⟨a, b⟩
        have hadj' : (G ⊔ fromEdgeSet {e}).Adj a b := q.adj_of_mem_edges hf
        refine hadj'.elim id fun hsing ↦ False.elim (he_not_q ?_)
        rw [fromEdgeSet_adj, Set.mem_singleton_iff] at hsing
        simpa [hsing.1] using hf
      let p : G.Walk u v := (q.transfer G htr).reverse.copy rfl hvs.symm
      exact ⟨p, (Walk.isPath_copy _ _ _).mpr ((hq_path.transfer htr).reverse),
        by simp [p, hq_len]⟩
    · have hnil := hc'.not_nil
      let q : (G ⊔ fromEdgeSet {e}).Walk u c'.penultimate := c'.dropLast
      have hceq : c' = q.concat (c'.adj_penultimate hnil) :=
        (c'.concat_dropLast (c'.adj_penultimate hnil)).symm
      have hq_path : q.IsPath := hc'.isPath_dropLast
      have hq_len : q.length = k - 1 := by
        have := congrArg Walk.length hceq
        rw [Walk.length_concat] at this
        omega
      have he_not_q : e ∉ q.edges := by
        have hnd := hc'.edges_nodup
        rw [hceq, Walk.edges_concat, List.nodup_concat] at hnd
        have hsym : s(c'.penultimate, u) = e := by simp [e, Sym2.eq_swap, hvp]
        simpa [hsym] using hnd.1
      have htr : ∀ f ∈ q.edges, f ∈ G.edgeSet := by
        intro f hf
        rcases f with ⟨a, b⟩
        have hadj' : (G ⊔ fromEdgeSet {e}).Adj a b := q.adj_of_mem_edges hf
        refine hadj'.elim id fun hsing ↦ False.elim (he_not_q ?_)
        rw [fromEdgeSet_adj, Set.mem_singleton_iff] at hsing
        simpa [hsing.1] using hf
      let p : G.Walk u v := (q.transfer G htr).copy rfl hvp.symm
      exact ⟨p, (Walk.isPath_copy _ _ _).mpr (hq_path.transfer htr),
        by simp [p, hq_len]⟩
  · obtain ⟨p, hp, hlen⟩ := hpath hne hadj
    let G' : SimpleGraph V := G ⊔ fromEdgeSet {s(u, v)}
    have hadj' : G'.Adj v u := Or.inr ⟨Sym2.eq_swap, hne.symm⟩
    let p' : G'.Walk u v := p.mapLe le_sup_left
    have hp' : p'.IsPath := Walk.IsPath.mapLe le_sup_left hp
    have hnot : s(v, u) ∉ p'.edges := fun hm ↦ by
      have hmem : s(v, u) ∈ p.edges := by
        simpa [p', Walk.mapLe, Walk.edges_map] using hm
      exact hadj (G.adj_symm (p.adj_of_mem_edges hmem))
    have hcyc : (Walk.cons hadj' p').IsCycle := (Walk.cons_isCycle_iff p' hadj').mpr ⟨hp', hnot⟩
    exact (cycleGraph_isContained_iff (by omega : 2 < k)).mpr
      ⟨v, Walk.cons hadj' p', hcyc, by rw [Walk.length_cons, Walk.length_mapLe, hlen]; omega⟩

/-- Every `cycleGraph k`-saturated simple graph with `3 ≤ k` is connected (when `Nonempty V`). -/
theorem IsSaturated.connected_of_cycleGraph [Nonempty V] {k : ℕ} (hk : 3 ≤ k)
    {G : SimpleGraph V} (h : IsSaturated (cycleGraph k) G) : G.Connected := by
  refine ⟨fun u v ↦ ?_⟩
  by_cases huv : u = v
  · subst huv; exact Reachable.refl _
  · by_cases hadj : G.Adj u v
    · exact hadj.reachable
    · obtain ⟨p, _⟩ := ((isSaturated_cycleGraph_iff hk).mp h).2 huv hadj
      exact ⟨p⟩

/-- In a `cycleGraph k`-saturated graph with `3 ≤ k`, every pair of vertices has graph distance at
most `k - 1`. -/
theorem IsSaturated.dist_le_of_cycleGraph {k : ℕ} (hk : 3 ≤ k)
    {G : SimpleGraph V} (h : IsSaturated (cycleGraph k) G) (u v : V) :
    G.dist u v ≤ k - 1 := by
  by_cases huv : u = v
  · subst huv; simp
  · by_cases hadj : G.Adj u v
    · rw [dist_eq_one_iff_adj.mpr hadj]
      omega
    · obtain ⟨p, _, hlen⟩ := ((isSaturated_cycleGraph_iff hk).mp h).2 huv hadj
      exact (G.dist_le p).trans_eq hlen

end IsSaturated

/-! ### 2. The Saturation Number `sat(n, F)` -/

section SaturationNumber

variable {W W' : Type*}

/-- The `Finset` of edge cardinalities of all `F`-saturated simple graphs on `Fin n`. -/
noncomputable def saturationEdgeCounts (n : ℕ) (F : SimpleGraph W) : Finset ℕ := by
  classical
  exact (Finset.univ.filter fun G : SimpleGraph (Fin n) ↦ IsSaturated F G).image
    (fun G : SimpleGraph (Fin n) ↦ G.edgeFinset.card)

lemma mem_saturationEdgeCounts_iff {n m : ℕ} {F : SimpleGraph W} :
    m ∈ saturationEdgeCounts n F ↔
      ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
        IsSaturated F G ∧ G.edgeFinset.card = m := by
  classical
  simp only [saturationEdgeCounts, mem_image, mem_filter, mem_univ, true_and]
  refine ⟨fun ⟨G, hsat, hcard⟩ ↦ ⟨G, inferInstance, hsat, hcard⟩,
    fun ⟨G, _, hsat, hcard⟩ ↦ ⟨G, hsat, ?_⟩⟩
  convert hcard

/-- Equivalence between `SimpleGraph.saturationNumber` (from `FreeProcess.Basic`) and the minimum
element of `saturationEdgeCounts n F` (or `0` when empty). -/
theorem saturationNumber_eq_ite_saturationEdgeCounts (n : ℕ) (F : SimpleGraph W) :
    saturationNumber n F =
      if h : (saturationEdgeCounts n F).Nonempty then (saturationEdgeCounts n F).min' h else 0 := by
  classical
  have hset : (fun G : SimpleGraph (Fin n) ↦ G.edgeSet.ncard) ''
      {G | (⊤ : SimpleGraph (Fin n)).IsHostSaturated F G} = (saturationEdgeCounts n F : Set ℕ) := by
    ext m
    simp only [Set.mem_image, Set.mem_ofPred_eq, Finset.mem_coe, mem_saturationEdgeCounts_iff,
      isHostSaturated_top_iff]
    constructor
    · rintro ⟨G, hsat, rfl⟩
      refine ⟨G, inferInstance, hsat, ?_⟩
      rw [← G.coe_edgeFinset, Set.ncard_coe_finset]
    · rintro ⟨G, inst, hsat, hm⟩
      refine ⟨G, hsat, ?_⟩
      rw [← G.coe_edgeFinset, Set.ncard_coe_finset]
      convert hm
  rw [saturationNumber_def, hostSaturationNumber_def, hset]
  split_ifs with h
  · refine le_antisymm (Nat.sInf_le (Finset.min'_mem _ h)) ?_
    exact Finset.min'_le _ _ (Finset.mem_coe.mp (Nat.sInf_mem (Finset.coe_nonempty.mpr h)))
  · rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.coe_empty, Nat.sInf_empty]

/-- If `F` has at least one edge (`F ≠ ⊥`), then `saturationEdgeCounts n F` is nonempty for all
`n : ℕ`. -/
lemma saturationEdgeCounts_nonempty {n : ℕ} {F : SimpleGraph W} (hF : F ≠ ⊥) :
    (saturationEdgeCounts n F).Nonempty := by
  classical
  obtain ⟨G, _, hG⟩ := exists_isSaturated_supergraph (V := Fin n) (F := F) (G₀ := ⊥) (free_bot hF)
  exact ⟨G.edgeFinset.card, mem_saturationEdgeCounts_iff.mpr ⟨G, inferInstance, hG, rfl⟩⟩

/-- For any `F`-saturated finite simple graph `G` on `V` with `Fintype.card V = n`,
`saturationNumber n F ≤ #G.edgeFinset`. -/
theorem saturationNumber_le_card_edgeFinset {V : Type*} [Fintype V] {n : ℕ}
    (hc : Fintype.card V = n) {F : SimpleGraph W} {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsSaturated F G) : saturationNumber n F ≤ G.edgeFinset.card := by
  classical
  let e : V ≃ Fin n := Fintype.equivFinOfCardEq hc
  let G' : SimpleGraph (Fin n) := G.map e
  let eG : G ≃g G' := Iso.map e G
  have hG' : IsSaturated F G' := (Iso.isSaturated_iff' (Iso.refl (G := F)) eG).mp hG
  have hm : G'.edgeFinset.card ∈ saturationEdgeCounts n F :=
    mem_saturationEdgeCounts_iff.mpr ⟨G', inferInstance, hG', rfl⟩
  have hne : (saturationEdgeCounts n F).Nonempty := ⟨_, hm⟩
  rw [saturationNumber_eq_ite_saturationEdgeCounts, dite_eq_left hne]
  have hle : (saturationEdgeCounts n F).min' hne ≤ G'.edgeFinset.card :=
    (saturationEdgeCounts n F).min'_le _ hm
  rw [← eG.card_edgeFinset_eq] at hle
  convert hle

/-- If `F ≠ ⊥`, there exists an `F`-saturated simple graph `G` on `Fin n` attaining
`#G.edgeFinset = saturationNumber n F`. -/
theorem exists_isSaturated_card_edgeFinset_eq_saturationNumber (n : ℕ) {F : SimpleGraph W}
    (hF : F ≠ ⊥) :
    ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
      IsSaturated F G ∧ G.edgeFinset.card = saturationNumber n F := by
  have hne : (saturationEdgeCounts n F).Nonempty := saturationEdgeCounts_nonempty hF
  have hmem := (saturationEdgeCounts n F).min'_mem hne
  rw [mem_saturationEdgeCounts_iff] at hmem
  obtain ⟨G, inst, hsat, hcard⟩ := hmem
  refine ⟨G, inst, hsat, ?_⟩
  rw [saturationNumber_eq_ite_saturationEdgeCounts, dite_eq_left hne, hcard]

/-- `saturationNumber n F` is invariant under graph isomorphism of `F`. -/
theorem saturationNumber_congr_right (n : ℕ) {F : SimpleGraph W} {F' : SimpleGraph W'}
    (e : F ≃g F') : saturationNumber n F = saturationNumber n F' := by
  have hset : saturationEdgeCounts n F = saturationEdgeCounts n F' := by
    ext m
    simp only [mem_saturationEdgeCounts_iff]
    constructor <;> rintro ⟨G, inst, hsat, hcard⟩
    · exact ⟨G, inst, (Iso.isSaturated_iff' e (Iso.refl (G := G))).mp hsat, hcard⟩
    · exact ⟨G, inst, (Iso.isSaturated_iff' e (Iso.refl (G := G))).mpr hsat, hcard⟩
  simp only [saturationNumber_eq_ite_saturationEdgeCounts, hset]

/-- For the edgeless graph `⊥ : SimpleGraph W` on at most `n` vertices, no graph on `Fin n` is
`⊥`-free, so `saturationNumber n (⊥ : SimpleGraph W) = 0`. -/
theorem saturationNumber_bot_of_card_le [Fintype W] {n : ℕ} (hn : Fintype.card W ≤ n) :
    saturationNumber n (⊥ : SimpleGraph W) = 0 := by
  have hne : ¬ (saturationEdgeCounts n (⊥ : SimpleGraph W)).Nonempty := by
    rintro ⟨m, hm⟩
    obtain ⟨G, _, hsat, _⟩ := mem_saturationEdgeCounts_iff.mp hm
    exact hsat.free' (bot_isContained_iff_card_le.mpr (by simpa using hn))
  simp [saturationNumber_eq_ite_saturationEdgeCounts, hne]

/-- For the edgeless graph `⊥ : SimpleGraph W` on strictly more than `n` vertices, every graph on
`Fin n` is `⊥`-free, so the complete graph `⊤` is the unique `⊥`-saturated graph and
`saturationNumber n (⊥ : SimpleGraph W) = n.choose 2`. -/
theorem saturationNumber_bot_of_lt_card [Fintype W] {n : ℕ} (hn : n < Fintype.card W) :
    saturationNumber n (⊥ : SimpleGraph W) = n.choose 2 := by
  classical
  have hfree : (⊥ : SimpleGraph W).Free (⊤ : SimpleGraph (Fin n)) := by
    rw [Free, bot_isContained_iff_card_le, Fintype.card_fin]
    omega
  have hsat_top : IsSaturated (⊥ : SimpleGraph W) (⊤ : SimpleGraph (Fin n)) :=
    (isSaturated_iff_forall_isContained _ _).mpr
      ⟨hfree, fun u v hne hadj ↦ False.elim (hadj (by simp [hne]))⟩
  apply le_antisymm
  · exact (saturationNumber_le_card_edgeFinset (Fintype.card_fin n) hsat_top).trans_eq
      (by simpa [Fintype.card_fin] using card_edgeFinset_top_eq_card_choose_two (V := Fin n))
  · have hne : (saturationEdgeCounts n (⊥ : SimpleGraph W)).Nonempty :=
      ⟨_, mem_saturationEdgeCounts_iff.mpr ⟨⊤, inferInstance, hsat_top, rfl⟩⟩
    obtain ⟨G, _, hsat, hcard⟩ :=
      mem_saturationEdgeCounts_iff.mp ((saturationEdgeCounts n (⊥ : SimpleGraph W)).min'_mem hne)
    have hall : ∀ u v : Fin n, u ≠ v → G.Adj u v := by
      intro u v huv
      by_contra hadj
      obtain ⟨f⟩ := hsat.isContained_sup_edge' huv hadj
      have hcardW : Fintype.card W ≤ n :=
        (Fintype.card_le_of_embedding f.toEmbedding).trans_eq (Fintype.card_fin n)
      omega
    have heq : G = ⊤ := by
      ext a b
      exact ⟨fun h ↦ h.ne, fun h ↦ hall a b h⟩
    have hmin_eq : saturationNumber n (⊥ : SimpleGraph W) = G.edgeFinset.card := by
      rw [saturationNumber_eq_ite_saturationEdgeCounts, dite_eq_left hne, hcard]
    rw [hmin_eq]
    have hcard_eq : G.edgeFinset = (⊤ : SimpleGraph (Fin n)).edgeFinset := by
      ext e
      simp [mem_edgeFinset, heq]
    have htop := card_edgeFinset_top_eq_card_choose_two (V := Fin n)
    rw [Fintype.card_fin] at htop
    rw [hcard_eq]
    omega

end SaturationNumber

/-! ### 3. Kászonyi–Tuza Upper Bound (1986) -/

section KaszonyiTuza

/-- **Kászonyi–Tuza upper bound (1986)**: if `F` is a finite simple graph with at least one edge,
`S` is a maximum independent set of `F`, `b = |V(F)| - |S| - 1`,
`d = min_{x ∈ V(F) \ S} |N_F(x) ∩ S|`, and `|V(F)| ≤ n`, then
`2 * sat(n, F) ≤ (2 * b + d - 1) * n - b * (b + d)`. -/
theorem two_mul_saturationNumber_le_of_isMaximumIndepSet
    {W : Type*} [Fintype W] [DecidableEq W] {F : SimpleGraph W} [DecidableRel F.Adj]
    {S : Finset W} (hS : F.IsMaximumIndepSet S)
    {n : ℕ} (hn : Fintype.card W ≤ n)
    (b d : ℕ) (hb : b = Fintype.card W - S.card - 1)
    (hd : ∃ x ∉ S, (F.neighborFinset x ∩ S).card = d ∧
      ∀ y ∉ S, d ≤ (F.neighborFinset y ∩ S).card) :
    2 * saturationNumber n F ≤ (2 * b + d - 1) * n - b * (b + d) := by
  classical
  obtain ⟨x₀, hx₀S, hx₀d, _⟩ := hd
  have hScard_lt : S.card < Fintype.card W := by
    have hss : S ⊂ Finset.univ := Finset.ssubset_univ_iff.mpr fun heq ↦ hx₀S (heq ▸ mem_univ x₀)
    simpa [Finset.card_univ] using Finset.card_lt_card hss
  have hS_add_b : S.card + b + 1 = Fintype.card W := by omega
  have hd_pos : 1 ≤ d := by
    by_contra hd0
    have hdz : d = 0 := by omega
    have hdisj : (F.neighborFinset x₀ ∩ S) = ∅ := Finset.card_eq_zero.mp (hx₀d.trans hdz)
    have hind : F.IsIndepSet (↑(insert x₀ S) : Set W) := by
      intro a ha b' hb' hab
      simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at ha hb'
      rcases ha with rfl | ha <;> rcases hb' with rfl | hb'
      · exact (hab rfl).elim
      · intro hadj
        have : b' ∈ F.neighborFinset a ∩ S := mem_inter.mpr ⟨(mem_neighborFinset ..).mpr hadj, hb'⟩
        rw [hdisj] at this
        exact Finset.notMem_empty _ this
      · intro hadj
        have : a ∈ F.neighborFinset b' ∩ S :=
          mem_inter.mpr ⟨(mem_neighborFinset ..).mpr (F.adj_symm hadj), ha⟩
        rw [hdisj] at this
        exact Finset.notMem_empty _ this
      · exact hS.isIndepSet ha hb' hab
    have hle := hS.maximum (insert x₀ S) hind
    rw [Finset.card_insert_of_notMem hx₀S] at hle
    omega
  have hd_le_S : d ≤ S.card := by
    rw [← hx₀d]
    exact Finset.card_le_card Finset.inter_subset_right
  let B : Finset (Fin n) := Finset.univ.filter fun i ↦ i.val < b
  let U : Finset (Fin n) := Finset.univ.filter fun i ↦ b ≤ i.val
  have hbn : b < n := by omega
  have hBcard : B.card = b := by
    have hbij : B = Finset.image (fun j : Fin b ↦ ⟨j.val, by omega⟩) Finset.univ := by
      ext i
      simp only [B, mem_filter, mem_univ, true_and, mem_image, Fin.ext_iff]
      exact ⟨fun hi ↦ ⟨⟨i.val, hi⟩, rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.isLt⟩
    rw [hbij, Finset.card_image_of_injective]
    · simp
    · intro j₁ j₂ h
      dsimp only at h
      exact Fin.ext (Fin.mk.inj h)
  have hBU_disj : Disjoint B U := Finset.disjoint_left.mpr fun i hiB hiU ↦ by
    simp only [B, U, mem_filter, mem_univ, true_and] at hiB hiU
    omega
  have hBU_union : B ∪ U = Finset.univ := by
    ext i
    simp only [B, U, mem_union, mem_filter, mem_univ, true_and, iff_true]
    omega
  have hUcard : U.card = n - b := by
    have h := Finset.card_union_of_disjoint hBU_disj
    rw [hBU_union, Finset.card_univ, Fintype.card_fin, hBcard] at h
    omega
  let G₀ : SimpleGraph (Fin n) :=
    { Adj := fun i j ↦ i ≠ j ∧ (i ∈ B ∨ j ∈ B)
      symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, h.symm⟩⟩
      loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩ }
  have hG₀_free : F.Free G₀ := by
    intro ⟨f⟩
    let T : Finset W := Finset.univ.filter fun w ↦ f w ∈ U
    let TB : Finset W := Finset.univ.filter fun w ↦ f w ∈ B
    have hTB_le : TB.card ≤ B.card := by
      refine Finset.card_le_card_of_injOn f (fun w hw ↦ (mem_filter.mp hw).2) ?_
      intro a _ b' _ hab
      exact f.injective hab
    have hpart : TB.card + T.card = Fintype.card W := by
      have hdisj : Disjoint TB T := Finset.disjoint_left.mpr fun w h1 h2 ↦
        Finset.disjoint_left.mp hBU_disj (mem_filter.mp h1).2 (mem_filter.mp h2).2
      have hun : TB ∪ T = Finset.univ := by
        ext w
        simp only [TB, T, mem_union, mem_filter, mem_univ, true_and, iff_true]
        have : f w ∈ B ∪ U := hBU_union ▸ mem_univ (f w)
        exact mem_union.mp this
      rw [← Finset.card_union_of_disjoint hdisj, hun, Finset.card_univ]
    have hTcard : S.card + 1 ≤ T.card := by omega
    have hTind : F.IsIndepSet (T : Set W) := by
      intro w₁ hw₁ w₂ hw₂ _ hadj
      have hU₁ : f w₁ ∈ U := (mem_filter.mp hw₁).2
      have hU₂ : f w₂ ∈ U := (mem_filter.mp hw₂).2
      have hGadj := f.toHom.map_rel hadj
      rcases hGadj.2 with hB₁ | hB₂
      · exact Finset.disjoint_left.mp hBU_disj hB₁ hU₁
      · exact Finset.disjoint_left.mp hBU_disj hB₂ hU₂
    have hmax := hS.maximum T hTind
    omega
  obtain ⟨G, hG₀G, hGsat⟩ := exists_isSaturated_supergraph hG₀_free
  have hdeg_U : ∀ u ∈ U, (G.neighborFinset u ∩ U).card ≤ d - 1 := by
    intro u huU
    by_contra hge
    have hge' : d ≤ (G.neighborFinset u ∩ U).card := by omega
    obtain ⟨D, hDsub, hDcard⟩ := Finset.exists_subset_card_eq hge'
    have hDU : D ⊆ U := hDsub.trans Finset.inter_subset_right
    have huD : u ∉ D := fun huD ↦
      G.loopless.irrefl u ((mem_neighborFinset ..).mp (mem_inter.mp (hDsub huD)).1)
    let N₀ : Finset W := F.neighborFinset x₀ ∩ S
    let S' : Finset W := S \ N₀
    let R : Finset W := Finset.univ \ insert x₀ S
    let U' : Finset (Fin n) := U \ insert u D
    have hN₀card : N₀.card = d := hx₀d
    have hS'card : S'.card = S.card - d := by
      rw [Finset.card_sdiff_of_subset Finset.inter_subset_right, hN₀card]
    have hRcard : R.card = b := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
        Finset.card_insert_of_notMem hx₀S]
      omega
    have hU'card : U'.card = U.card - (d + 1) := by
      have hsub : insert u D ⊆ U := Finset.insert_subset_iff.mpr ⟨huU, hDU⟩
      rw [Finset.card_sdiff_of_subset hsub, Finset.card_insert_of_notMem huD, hDcard]
    have hS'U' : S'.card ≤ U'.card := by omega
    obtain ⟨eN₀⟩ : Nonempty (N₀ ↪ D) :=
      Function.Embedding.nonempty_of_card_le (by simp [Fintype.card_coe, hN₀card, hDcard])
    obtain ⟨eS'⟩ : Nonempty (S' ↪ U') :=
      Function.Embedding.nonempty_of_card_le (by simpa [Fintype.card_coe] using hS'U')
    obtain ⟨eR⟩ : Nonempty (R ↪ B) :=
      Function.Embedding.nonempty_of_card_le (by simp [Fintype.card_coe, hRcard, hBcard])
    let φFun : W → Fin n := fun w ↦
      if hw0 : w = x₀ then u
      else if hwN : w ∈ N₀ then (eN₀ ⟨w, hwN⟩).val
      else if hwS : w ∈ S' then (eS' ⟨w, hwS⟩).val
      else (eR ⟨w, mem_sdiff.mpr ⟨mem_univ _, fun hm ↦ by
        rcases mem_insert.mp hm with rfl | hmS
        · exact hw0 rfl
        · by_cases hmN : w ∈ N₀
          · exact hwN hmN
          · exact hwS (mem_sdiff.mpr ⟨hmS, hmN⟩)⟩⟩).val
    have hφ_in_D : ∀ w (hwN : w ∈ N₀), φFun w ∈ D := fun w hwN ↦ by
      have hne : w ≠ x₀ := fun heq ↦ hx₀S (heq ▸ (mem_inter.mp hwN).2)
      simp only [φFun, dite_eq_right hne, dite_eq_left hwN]
      exact Finset.coe_mem _
    have hφ_in_U' : ∀ w (hwS : w ∈ S'), φFun w ∈ U' := fun w hwS ↦ by
      have hne : w ≠ x₀ := fun heq ↦ hx₀S (heq ▸ (mem_sdiff.mp hwS).1)
      have hnN : w ∉ N₀ := (mem_sdiff.mp hwS).2
      simp only [φFun, dite_eq_right hne, dite_eq_right hnN, dite_eq_left hwS]
      exact Finset.coe_mem _
    have hφ_in_B : ∀ w, w ∉ insert x₀ S → φFun w ∈ B := fun w hw ↦ by
      have hne : w ≠ x₀ := fun heq ↦ hw (heq ▸ mem_insert_self _ _)
      have hnS : w ∉ S := fun hm ↦ hw (mem_insert_of_mem hm)
      have hnN : w ∉ N₀ := fun hm ↦ hnS (mem_inter.mp hm).2
      have hnS' : w ∉ S' := fun hm ↦ hnS (mem_sdiff.mp hm).1
      simp only [φFun, dite_eq_right hne, dite_eq_right hnN, dite_eq_right hnS']
      exact Finset.coe_mem _
    have hφ_x₀ : φFun x₀ = u := by simp only [φFun, dite_eq_left rfl]
    have hφ_inj : Function.Injective φFun := by
      intro w₁ w₂ heq
      by_cases h10 : w₁ = x₀ <;> by_cases h20 : w₂ = x₀
      · exact h10.trans h20.symm
      · rw [h10, hφ_x₀] at heq
        by_cases h2N : w₂ ∈ N₀
        · exact False.elim (huD (heq ▸ hφ_in_D w₂ h2N))
        · by_cases h2S : w₂ ∈ S'
          · exact False.elim ((mem_sdiff.mp (heq ▸ hφ_in_U' w₂ h2S)).2 (mem_insert_self _ _))
          · have h2R : w₂ ∉ insert x₀ S := fun hm ↦ by
              rcases mem_insert.mp hm with rfl | hmS
              · exact h20 rfl
              · exact h2S (mem_sdiff.mpr ⟨hmS, h2N⟩)
            exact False.elim (Finset.disjoint_left.mp hBU_disj (heq ▸ hφ_in_B w₂ h2R) huU)
      · rw [h20, hφ_x₀] at heq
        by_cases h1N : w₁ ∈ N₀
        · exact False.elim (huD (heq.symm ▸ hφ_in_D w₁ h1N))
        · by_cases h1S : w₁ ∈ S'
          · exact False.elim ((mem_sdiff.mp (heq.symm ▸ hφ_in_U' w₁ h1S)).2 (mem_insert_self _ _))
          · have h1R : w₁ ∉ insert x₀ S := fun hm ↦ by
              rcases mem_insert.mp hm with rfl | hmS
              · exact h10 rfl
              · exact h1S (mem_sdiff.mpr ⟨hmS, h1N⟩)
            exact False.elim (Finset.disjoint_left.mp hBU_disj (heq.symm ▸ hφ_in_B w₁ h1R) huU)
      · by_cases h1N : w₁ ∈ N₀ <;> by_cases h2N : w₂ ∈ N₀
        · simp only [φFun, dite_eq_right h10, dite_eq_right h20,
            dite_eq_left h1N, dite_eq_left h2N] at heq
          exact congrArg Subtype.val (eN₀.injective (Subtype.ext heq))
        · have h1D := hφ_in_D w₁ h1N
          by_cases h2S : w₂ ∈ S'
          · have h2U' := heq ▸ hφ_in_U' w₂ h2S
            exact False.elim ((mem_sdiff.mp h2U').2 (mem_insert_of_mem h1D))
          · have h2R : w₂ ∉ insert x₀ S := fun hm ↦ by
              rcases mem_insert.mp hm with rfl | hmS
              · exact h20 rfl
              · exact h2S (mem_sdiff.mpr ⟨hmS, h2N⟩)
            exact False.elim (Finset.disjoint_left.mp hBU_disj (heq ▸ hφ_in_B w₂ h2R) (hDU h1D))
        · have h2D := hφ_in_D w₂ h2N
          by_cases h1S : w₁ ∈ S'
          · have h1U' := heq ▸ hφ_in_U' w₁ h1S
            exact False.elim ((mem_sdiff.mp h1U').2 (mem_insert_of_mem h2D))
          · have h1R : w₁ ∉ insert x₀ S := fun hm ↦ by
              rcases mem_insert.mp hm with rfl | hmS
              · exact h10 rfl
              · exact h1S (mem_sdiff.mpr ⟨hmS, h1N⟩)
            exact False.elim (Finset.disjoint_left.mp hBU_disj
              (heq.symm ▸ hφ_in_B w₁ h1R) (hDU h2D))
        · by_cases h1S : w₁ ∈ S' <;> by_cases h2S : w₂ ∈ S'
          · simp only [φFun, dite_eq_right h10, dite_eq_right h20,
              dite_eq_right h1N, dite_eq_right h2N,
              dite_eq_left h1S, dite_eq_left h2S] at heq
            exact congrArg Subtype.val (eS'.injective (Subtype.ext heq))
          · have h1U' := hφ_in_U' w₁ h1S
            have h2R : w₂ ∉ insert x₀ S := fun hm ↦ by
              rcases mem_insert.mp hm with rfl | hmS
              · exact h20 rfl
              · exact h2S (mem_sdiff.mpr ⟨hmS, h2N⟩)
            exact False.elim (Finset.disjoint_left.mp hBU_disj (heq ▸ hφ_in_B w₂ h2R)
              (mem_sdiff.mp h1U').1)
          · have h2U' := hφ_in_U' w₂ h2S
            have h1R : w₁ ∉ insert x₀ S := fun hm ↦ by
              rcases mem_insert.mp hm with rfl | hmS
              · exact h10 rfl
              · exact h1S (mem_sdiff.mpr ⟨hmS, h1N⟩)
            exact False.elim (Finset.disjoint_left.mp hBU_disj (heq.symm ▸ hφ_in_B w₁ h1R)
              (mem_sdiff.mp h2U').1)
          · have h1R : w₁ ∉ insert x₀ S := fun hm ↦ by
              rcases mem_insert.mp hm with rfl | hmS
              · exact h10 rfl
              · exact h1S (mem_sdiff.mpr ⟨hmS, h1N⟩)
            have h2R : w₂ ∉ insert x₀ S := fun hm ↦ by
              rcases mem_insert.mp hm with rfl | hmS
              · exact h20 rfl
              · exact h2S (mem_sdiff.mpr ⟨hmS, h2N⟩)
            simp only [φFun, dite_eq_right h10, dite_eq_right h20,
              dite_eq_right h1N, dite_eq_right h2N,
              dite_eq_right h1S, dite_eq_right h2S] at heq
            exact congrArg Subtype.val (eR.injective (Subtype.ext heq))
    have hφ_copy : F ⊑ G := by
      refine ⟨⟨⟨φFun, fun {w₁ w₂} hadj ↦ ?_⟩, hφ_inj⟩⟩
      have hne : φFun w₁ ≠ φFun w₂ := hφ_inj.ne (F.ne_of_adj hadj)
      by_cases h1 : w₁ ∈ insert x₀ S
      · by_cases h2 : w₂ ∈ insert x₀ S
        · rcases mem_insert.mp h1 with rfl | hw1S <;> rcases mem_insert.mp h2 with rfl | hw2S
          · exact False.elim (F.loopless.irrefl _ hadj)
          · have hw2N : w₂ ∈ N₀ := mem_inter.mpr ⟨(mem_neighborFinset ..).mpr hadj, hw2S⟩
            have hmem : φFun w₂ ∈ D := hφ_in_D w₂ hw2N
            rw [hφ_x₀]
            exact (mem_neighborFinset ..).mp (mem_inter.mp (hDsub hmem)).1
          · have hw1N : w₁ ∈ N₀ :=
              mem_inter.mpr ⟨(mem_neighborFinset ..).mpr (F.adj_symm hadj), hw1S⟩
            have hmem : φFun w₁ ∈ D := hφ_in_D w₁ hw1N
            rw [hφ_x₀]
            exact G.adj_symm ((mem_neighborFinset ..).mp (mem_inter.mp (hDsub hmem)).1)
          · exact False.elim (hS.isIndepSet hw1S hw2S (F.ne_of_adj hadj) hadj)
        · exact hG₀G ⟨hne, Or.inr (hφ_in_B w₂ h2)⟩
      · exact hG₀G ⟨hne, Or.inl (hφ_in_B w₁ h1)⟩
    exact hGsat.free' hφ_copy
  have hsum_eq : 2 * G.edgeFinset.card = ∑ v ∈ B, G.degree v + ∑ u ∈ U, G.degree u := by
    rw [← G.sum_degrees_eq_twice_card_edges, ← hBU_union, Finset.sum_union hBU_disj]
  have hsumB : ∑ v ∈ B, G.degree v ≤ b * (n - 1) := by
    calc ∑ v ∈ B, G.degree v
        ≤ ∑ _v ∈ B, (n - 1) := Finset.sum_le_sum fun v _ ↦ by
          have := G.degree_lt_card_verts v
          rw [Fintype.card_fin] at this
          omega
      _ = b * (n - 1) := by rw [Finset.sum_const, hBcard, smul_eq_mul]
  have hsumU : ∑ u ∈ U, G.degree u ≤ (n - b) * (b + d - 1) := by
    calc ∑ u ∈ U, G.degree u
        ≤ ∑ _u ∈ U, (b + d - 1) := Finset.sum_le_sum fun u hu ↦ by
          have hsub : G.neighborFinset u ⊆ B ∪ (G.neighborFinset u ∩ U) := by
            intro w hw
            have hwBU : w ∈ B ∪ U := hBU_union ▸ mem_univ w
            rcases mem_union.mp hwBU with hwB | hwU
            · exact mem_union_left _ hwB
            · exact mem_union_right _ (mem_inter.mpr ⟨hw, hwU⟩)
          have hle := Finset.card_le_card hsub |>.trans (Finset.card_union_le _ _)
          rw [card_neighborFinset_eq_degree, hBcard] at hle
          have hdu := hdeg_U u hu
          omega
      _ = (n - b) * (b + d - 1) := by rw [Finset.sum_const, hUcard, smul_eq_mul]
  have hsat_le : saturationNumber n F ≤ G.edgeFinset.card :=
    saturationNumber_le_card_edgeFinset (Fintype.card_fin n) hGsat
  have hle_rhs : b * (b + d) ≤ (2 * b + d - 1) * n := by
    by_cases hb0 : b = 0
    · simp [hb0]
    · have hb1 : 1 ≤ b := Nat.pos_of_ne_zero hb0
      have hbd1 : 1 ≤ 2 * b + d := by omega
      have hmul : (b + d) ≤ n - 1 := by omega
      have h1 : b * (b + d) ≤ b * (n - 1) := Nat.mul_le_mul_left b hmul
      have h2 : b ≤ 2 * b + d - 1 := by omega
      have h3 : b * (n - 1) ≤ (2 * b + d - 1) * n := Nat.mul_le_mul h2 (Nat.sub_le n 1)
      exact h1.trans h3
  have hbound : b * (n - 1) + (n - b) * (b + d - 1) = (2 * b + d - 1) * n - b * (b + d) := by
    zify [show 1 ≤ n by omega, show b ≤ n by omega, show 1 ≤ b + d by omega,
      show 1 ≤ 2 * b + d by omega, hle_rhs]
    ring
  omega

/-- Real-valued form of the Kászonyi–Tuza upper bound (`1986`). -/
theorem saturationNumber_le_of_isMaximumIndepSet
    {W : Type*} [Fintype W] [DecidableEq W] {F : SimpleGraph W} [DecidableRel F.Adj]
    {S : Finset W} (hS : F.IsMaximumIndepSet S)
    {n : ℕ} (hn : Fintype.card W ≤ n)
    (b d : ℕ) (hb : b = Fintype.card W - S.card - 1)
    (hd : ∃ x ∉ S, (F.neighborFinset x ∩ S).card = d ∧
      ∀ y ∉ S, d ≤ (F.neighborFinset y ∩ S).card) :
    (saturationNumber n F : ℝ) ≤ ((2 * (b : ℝ) + d - 1) * n - b * (b + d)) / 2 := by
  have hnat := two_mul_saturationNumber_le_of_isMaximumIndepSet hS hn b d hb hd
  obtain ⟨x₀, hx₀S, hx₀d, _⟩ := hd
  have hScard_lt : S.card < Fintype.card W := by
    have hss : S ⊂ Finset.univ := Finset.ssubset_univ_iff.mpr fun heq ↦ hx₀S (heq ▸ mem_univ x₀)
    simpa [Finset.card_univ] using Finset.card_lt_card hss
  have hd_pos : 1 ≤ d := by
    by_contra hd0
    have hdz : d = 0 := by omega
    have hdisj : F.neighborFinset x₀ ∩ S = ∅ := Finset.card_eq_zero.mp (hx₀d.trans hdz)
    have hind : F.IsIndepSet (↑(insert x₀ S) : Set W) := by
      intro a ha b' hb' hab
      simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at ha hb'
      rcases ha with rfl | ha <;> rcases hb' with rfl | hb'
      · exact (hab rfl).elim
      · intro hadj
        have : b' ∈ F.neighborFinset a ∩ S :=
          mem_inter.mpr ⟨(mem_neighborFinset ..).mpr hadj, hb'⟩
        rw [hdisj] at this
        exact Finset.notMem_empty _ this
      · intro hadj
        have : a ∈ F.neighborFinset b' ∩ S :=
          mem_inter.mpr ⟨(mem_neighborFinset ..).mpr (F.adj_symm hadj), ha⟩
        rw [hdisj] at this
        exact Finset.notMem_empty _ this
      · exact hS.isIndepSet ha hb' hab
    have hle := hS.maximum (insert x₀ S) hind
    rw [Finset.card_insert_of_notMem hx₀S] at hle
    omega
  have hd_le_S : d ≤ S.card := by
    rw [← hx₀d]
    exact Finset.card_le_card Finset.inter_subset_right
  have hle_rhs : b * (b + d) ≤ (2 * b + d - 1) * n := by
    by_cases hb0 : b = 0
    · simp [hb0]
    · have hb1 : 1 ≤ b := Nat.pos_of_ne_zero hb0
      have hmul : b + d ≤ n - 1 := by omega
      exact (Nat.mul_le_mul_left b hmul).trans (Nat.mul_le_mul (by omega) (Nat.sub_le n 1))
  have hcast : ((2 * saturationNumber n F : ℕ) : ℝ) ≤
      (((2 * b + d - 1) * n - b * (b + d) : ℕ) : ℝ) := by exact_mod_cast hnat
  have hbd1 : 1 ≤ 2 * b + d := by omega
  rw [Nat.cast_sub hle_rhs, Nat.cast_mul (2 * b + d - 1) n, Nat.cast_sub hbd1] at hcast
  push_cast at hcast
  linarith

end KaszonyiTuza

end SimpleGraph
