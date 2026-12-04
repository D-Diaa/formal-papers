/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.Hypergraph.BergeBfsTree

import PaperLib.Combinatorics.ExtremalGraphTheory.BondySimonovits
import PaperLib.Combinatorics.Hypergraph.BergeLcaDetour

/-!
# Bipartite Core Induction and Non-Tree Subfamily Bound for Berge Odd Cycles

In a finite linear Berge-`C_{2k+1}`-free `3`-uniform hypergraph `H` (`2 ≤ k`) with connected
primal graph rooted at `r₀`, every non-tree subfamily `F_edges ⊆ H.edges \ E_T` whose hyperedges
each meet layer `L_m` (`1 ≤ m ≤ k`) in at least two vertices and lie within primal distance `k` of
`r₀` satisfies `#F_edges ≤ (4 * k + 8) * #(L_m)` via max-cut bipartite core extraction and
inductive subtree localization. In particular, for `1 ≤ m < k`, every subfamily of non-tree
hyperedges meeting `L_m` in at least two vertices automatically satisfies the depth bound.

All results in this module are proved under standard Lean axioms.

## Main declarations

- `PaperLib.UniformHypergraph.card_nonTree_subfamily_le`: non-tree subfamily bound for
  depth-bounded hyperedges anchored in layer `L_m` (`1 ≤ m ≤ k`).
- `PaperLib.UniformHypergraph.card_nonTree_subfamily_le_of_lt`: specialized non-tree subfamily
  bound at layers `1 ≤ m < k`, without an explicit depth hypothesis.

## References

- Stasys Jukna, *Extremal Combinatorics*, 2nd ed., Springer, 2011.
- Alain Bretto, *Hypergraph Theory: An Introduction*, Springer, 2013.
- Ervin Győri and Nathan Lemons, *Hypergraphs with no cycle of a given length*,
  Combinatorics, Probability and Computing **21** (2012), 193–201.
- Zoltán Füredi, Alexandr Kostochka, and Ruth Luo, *Avoiding long Berge cycles*,
  J. Combin. Theory Ser. B **137** (2018), 55–64.
-/

public section

open Finset SimpleGraph TauCeti TauCeti.UniformHypergraph PaperLib.Combinatorics.Hypergraph

namespace PaperLib.UniformHypergraph

/-! ### Greedy simple paths and connected bipartite core extraction -/

section GraphHelpers

variable {U : Type*}

/-- Greedy backward path construction: in a finite graph `K` where every vertex has degree at least
`d`, for any starting vertex `v`, forbidden finset `B`, and length `L` with `L + #B < d`, there
exists a simple path `p : K.Walk u v` of length `L` whose vertices before `v` (`p.support.dropLast`)
avoid `B` (and if `v ∉ B`, all of `p.support` avoids `B`). -/
private lemma exists_isPath_ending_at_avoiding [Fintype U]
    (K : SimpleGraph U) [DecidableRel K.Adj] {d : ℕ} (hdeg : ∀ x : U, d ≤ K.degree x)
    (v : U) (B : Finset U) :
    ∀ (L : ℕ), L + #B < d →
      ∃ (u : U) (p : K.Walk u v), p.IsPath ∧ p.length = L ∧
        ∀ z ∈ p.support, z = v ∨ z ∉ B
  | 0, _ => ⟨v, .nil, .nil, rfl, fun z hz ↦ Or.inl (by simpa using hz)⟩
  | L + 1, hL => by
    classical
    rcases exists_isPath_ending_at_avoiding K hdeg v B L (by omega) with
      ⟨u, p, hp_path, hp_len, hp_av⟩
    let forb : Finset U := B ∪ p.support.toFinset
    have hcard_supp : #p.support.toFinset ≤ L + 1 :=
      (List.toFinset_card_le _).trans_eq (by rw [Walk.length_support, hp_len])
    have hcard_forb : #forb < K.degree u :=
      calc #forb ≤ #B + #p.support.toFinset := card_union_le B p.support.toFinset
        _ ≤ #B + (L + 1) := Nat.add_le_add_left hcard_supp #B
        _ < d := by omega
        _ ≤ K.degree u := hdeg u
    rw [← SimpleGraph.card_neighborFinset_eq_degree] at hcard_forb
    obtain ⟨u', hu'⟩ := exists_mem_notMem_of_card_lt_card hcard_forb
    rw [SimpleGraph.mem_neighborFinset] at hu'
    refine ⟨u', .cons hu'.1.symm p,
      hp_path.cons (fun h ↦ hu'.2 (mem_union_right _ (List.mem_toFinset.mpr h))),
      by rw [Walk.length_cons, hp_len], fun z hz ↦ ?_⟩
    rcases List.mem_cons.mp (Walk.support_cons _ _ ▸ hz) with rfl | hzp
    · exact Or.inr fun h ↦ hu'.2 (mem_union_left _ h)
    · exact hp_av z hzp

/-- Greedy forward path construction: in a finite graph `K` where every vertex has degree at least
`d`, for any starting vertex `u`, forbidden finset `B`, and length `L` with `L + #B < d`, there
exists a simple path `p : K.Walk u v` of length `L` whose vertices after `u` (`p.support.tail`)
avoid `B`. -/
private lemma exists_isPath_starting_at_avoiding [Fintype U]
    (K : SimpleGraph U) [DecidableRel K.Adj] {d : ℕ} (hdeg : ∀ x : U, d ≤ K.degree x)
    (u : U) (B : Finset U) (L : ℕ) (hL : L + #B < d) :
    ∃ (v : U) (p : K.Walk u v), p.IsPath ∧ p.length = L ∧
      ∀ z ∈ p.support, z = u ∨ z ∉ B := by
  rcases exists_isPath_ending_at_avoiding K hdeg u B L hL with ⟨v, p, hp, hlen, hav⟩
  refine ⟨v, p.reverse, hp.reverse, by rw [Walk.length_reverse, hlen], fun z hz ↦ ?_⟩
  rw [Walk.support_reverse, List.mem_reverse] at hz
  exact hav z hz

/-- Extracting a connected bipartite induced core of minimum degree `≥ d + 1` from a finite graph
`Γ` with `#Γ.edgeFinset > 2 * d * Fintype.card U`. -/
private lemma exists_connected_bipartite_core [Fintype U]
    (Γ : SimpleGraph U) [DecidableRel Γ.Adj] {d : ℕ}
    (hgt : 2 * d * Fintype.card U < #Γ.edgeFinset) :
    ∃ (Γ₀ : SimpleGraph U) (_ : DecidableRel Γ₀.Adj) (T₀ : Finset U) (_ : Nonempty T₀)
      (side : T₀ → Bool),
      Γ₀ ≤ Γ ∧
      (Γ₀.induce (T₀ : Set U)).Connected ∧
      (∀ x y : T₀, (Γ₀.induce (T₀ : Set U)).Adj x y → side x ≠ side y) ∧
      (∀ x : T₀, d + 1 ≤ (Γ₀.induce (T₀ : Set U)).degree x) := by
  classical
  rcases SimpleGraph.exists_isBipartite_le_two_mul_card_edgeFinset_ge Γ with
    ⟨Γ_bip, _, hle, hbip, hcard_bip⟩
  have hgt_bip : d * Fintype.card U < #Γ_bip.edgeFinset := by nlinarith
  rcases SimpleGraph.exists_induce_minDegree_ge_of_card_edgeFinset_gt hgt_bip with
    ⟨S, ⟨s₀, hs₀⟩, hmin⟩
  let K_S := Γ_bip.induce (S : Set U)
  let T₀ : Finset U := S.filter fun u ↦ ∃ hu : u ∈ S, K_S.Reachable ⟨s₀, hs₀⟩ ⟨u, hu⟩
  have hs₀T₀ : s₀ ∈ T₀ := mem_filter.mpr ⟨hs₀, hs₀, Reachable.rfl⟩
  have hT₀S : T₀ ⊆ S := filter_subset _ _
  have hclosed : ∀ {x y : U} (_ : x ∈ T₀) (hy : y ∈ S), Γ_bip.Adj x y → y ∈ T₀ := by
    intro x y hx hy hadj
    rcases (mem_filter.mp hx).2 with ⟨hxS, hreach⟩
    exact mem_filter.mpr ⟨hy, hy, hreach.trans (SimpleGraph.Adj.reachable hadj)⟩
  rcases hbip with ⟨f_col, hf_col⟩
  have : Nonempty T₀ := ⟨⟨s₀, hs₀T₀⟩⟩
  refine ⟨Γ_bip, inferInstance, T₀, inferInstance, fun x ↦ decide ((f_col x.1).1 = 1),
    hle, ⟨fun x y ↦ ?_⟩, ?_, ?_⟩
  · suffices hto : ∀ z : T₀, (Γ_bip.induce (T₀ : Set U)).Reachable ⟨s₀, hs₀T₀⟩ z from
      (hto x).symm.trans (hto y)
    rintro ⟨z, hzT₀⟩
    rcases (mem_filter.mp hzT₀).2 with ⟨_, ⟨p⟩⟩
    have hwalk : ∀ {a b : S} (_ : K_S.Walk a b) (ha : a.1 ∈ T₀),
        ∃ hb : b.1 ∈ T₀, (Γ_bip.induce (T₀ : Set U)).Reachable ⟨a.1, ha⟩ ⟨b.1, hb⟩ := by
      intro a b q
      induction q with
      | nil => exact fun ha ↦ ⟨ha, Reachable.rfl⟩
      | @cons a b' _ hadj q' ih =>
        intro ha
        have hb' : b'.1 ∈ T₀ := hclosed ha b'.2 hadj
        rcases ih hb' with ⟨hc', hrc⟩
        have hadjT : (Γ_bip.induce (T₀ : Set U)).Adj ⟨a.1, ha⟩ ⟨b'.1, hb'⟩ := hadj
        exact ⟨hc', hadjT.reachable.trans hrc⟩
    exact (hwalk p hs₀T₀).2
  · intro x y hadj
    have hne : (f_col x.1).1 ≠ (f_col y.1).1 := fun h ↦ hf_col hadj (Fin.ext h)
    have hx2 := (f_col x.1).2
    have hy2 := (f_col y.1).2
    rcases (by omega : ((f_col x.1).1 = 0 ∧ (f_col y.1).1 = 1) ∨
      ((f_col x.1).1 = 1 ∧ (f_col y.1).1 = 0)) with ⟨hx0, hy1⟩ | ⟨hx1, hy0⟩
    · simp [hx0, hy1]
    · simp [hx1, hy0]
  · rintro ⟨x, hxT₀⟩
    have hxS : x ∈ S := hT₀S hxT₀
    have hdeg_S : d + 1 ≤ K_S.degree ⟨x, hxS⟩ :=
      hmin.trans (SimpleGraph.minDegree_le_degree K_S ⟨x, hxS⟩)
    have hdeg_eq : (Γ_bip.induce (T₀ : Set U)).degree ⟨x, hxT₀⟩ = K_S.degree ⟨x, hxS⟩ := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree,
        ← SimpleGraph.card_neighborFinset_eq_degree]
      refine card_bij (fun y _ ↦ ⟨y.1, hT₀S y.2⟩) ?_ ?_ ?_
      · intro y hy; rw [SimpleGraph.mem_neighborFinset] at hy ⊢; exact hy
      · intro _ _ _ _ h; exact Subtype.ext (Subtype.mk.inj h)
      · intro y hy
        rw [SimpleGraph.mem_neighborFinset] at hy
        exact ⟨⟨y.1, hclosed hxT₀ y.2 hy⟩, (SimpleGraph.mem_neighborFinset _ _ _).mpr hy, rfl⟩
    omega

/-- Parity of walk length in a `Bool`-bipartite graph determines endpoint colors. -/
private lemma bool_side_eq_iff_even_length {W : Type*} {K : SimpleGraph W} {side : W → Bool}
    (hbip : ∀ x y, K.Adj x y → side x ≠ side y) :
    ∀ {u v : W} (p : K.Walk u v), (side u == side v) = decide (Even p.length)
  | u, _, .nil => by simp
  | u, v, .cons (v := u') hadj q => by
    have hrec := bool_side_eq_iff_even_length hbip q
    have hne := hbip u u' hadj
    rw [Walk.length_cons]
    by_cases hev : Even q.length
    · have hnot : ¬ Even (q.length + 1) := by rwa [Nat.even_add_one, not_not]
      rw [decide_eq_true hev] at hrec; rw [decide_eq_false hnot]
      cases hu : side u <;> cases hu' : side u' <;> cases hv : side v <;> simp_all
    · have hev1 : Even (q.length + 1) := by rwa [Nat.even_add_one]
      rw [decide_eq_true hev1]; rw [decide_eq_false hev] at hrec
      cases hu : side u <;> cases hu' : side u' <;> cases hv : side v <;> simp_all

/-- If `f` is constant across neighbors of any vertex, `f` is constant along even-length walks. -/
private lemma walk_even_const {W α : Type*} {K : SimpleGraph W} {f : W → α}
    (hnb : ∀ v y₁ y₂, K.Adj v y₁ → K.Adj v y₂ → f y₁ = f y₂) :
    ∀ {a b : W} (w : K.Walk a b) (k_step : ℕ), w.length = 2 * k_step → f a = f b
  | a, b, w, 0, hlen => by
    have hab : a = b := Walk.eq_of_length_eq_zero (by omega)
    subst hab; rfl
  | _, _, .nil, _ + 1, hlen => by simp at hlen
  | _, _, .cons _ .nil, _ + 1, hlen => by simp at hlen; omega
  | a, _, .cons hadj_a (.cons hadj_b w₂), ks + 1, hlen =>
    (hnb _ a _ hadj_a.symm hadj_b).trans
      (walk_even_const hnb w₂ ks (by simp at hlen; omega))

/-- The second endpoint of the `i`-th dart of a walk equals the `i`-th entry of `support.tail`. -/
private lemma walk_snd_darts_getElem {W : Type*} {G : SimpleGraph W} :
    ∀ {u v : W} (p : G.Walk u v) {i : ℕ} (hi : i < p.darts.length),
      (p.darts[i]'hi).snd = p.support.tail[i]'(by
        rw [List.length_tail, Walk.length_support, ← Walk.length_darts]; omega)
  | _, _, .nil, i, hi => by simp at hi
  | _, _, .cons _ q, 0, _ => by
    cases q with
    | nil =>
      simp only [Walk.darts_cons, Walk.support_cons, Walk.support_nil,
        List.tail_cons, List.getElem_cons_zero]
    | cons _ _ =>
      simp only [Walk.darts_cons, Walk.support_cons, List.tail_cons, List.getElem_cons_zero]
  | _, _, .cons _ q, i + 1, hi => by
    have hi' : i < q.darts.length := by rw [Walk.darts_cons, List.length_cons] at hi; omega
    have ih := walk_snd_darts_getElem q hi'
    cases q with
    | nil => simp at hi'
    | cons _ q' =>
      simp only [Walk.darts_cons, Walk.support_cons, List.tail_cons,
        List.getElem_cons_succ] at ih ⊢
      exact ih

/-- The start vertex of a simple path does not belong to `p.support.tail`. -/
private lemma walk_start_notMem_tail_support {W : Type*} {G : SimpleGraph W}
    {u v : W} {p : G.Walk u v} (hp : p.IsPath) : u ∉ p.support.tail := by
  cases p with
  | nil => simp
  | cons hadj q =>
    rw [Walk.support_cons, List.tail_cons]
    have hnd := hp.support_nodup
    rw [Walk.support_cons, List.nodup_cons] at hnd
    exact hnd.1

end GraphHelpers

/-! ### Non-tree subfamily bound and rainbow `C_{2k+1}` closure -/

section NonTreeSubfamily

variable {V : Type*}

/-- Closing a path `P` (with witnesses outside `E_T` and support in `L_m`) and a rainbow detour
`Q` (with witnesses in `E_T`) between distinct endpoints `u ≠ v` in `L_m` when internal vertices of
`Q` lie strictly above `L_m` yields a Berge copy of `cycleGraph (P.length + Q.length)`. -/
private lemma containsBerge_of_layer_path_and_detour [Fintype V]
    {H : UniformHypergraph 3 V} (hlin : H.IsLinear) (hconn : H.primalGraph.Connected)
    {r₀ u v : V} {m : ℕ} (hu : H.primalGraph.edist r₀ u = (m : ℕ∞))
    (hv : H.primalGraph.edist r₀ v = (m : ℕ∞)) (huv : u ≠ v)
    {P : H.primalGraph.Walk u v} (hP_path : P.IsPath)
    (hP_supp : ∀ z ∈ P.support, H.primalGraph.edist r₀ z = (m : ℕ∞))
    (hP_nodup : (P.darts.map (dartEdgeWitness hlin)).Nodup)
    (hP_nonTree : ∀ e ∈ P.darts.map (dartEdgeWitness hlin), e ∉ bfsTreeEdges hlin hconn r₀)
    (hQ_int : ∀ z ∈ (hlin.rainbowDetour hconn hu hv).support,
      H.primalGraph.edist r₀ z = (m : ℕ∞) → z = u ∨ z = v)
    {L_cyc : ℕ} (hL3 : 3 ≤ L_cyc)
    (hL_sum : P.length + (hlin.rainbowDetour hconn hu hv).length = L_cyc) :
    H.ContainsBerge (cycleGraph L_cyc) := by
  let Q := hlin.rainbowDetour hconn hu hv
  rcases hlin.rainbowDetour_spec hconn hu hv with ⟨hQ_path, hQ_nodup, hQ_tree, _, _⟩
  have hcyc : (P.append Q.reverse).IsCycle := by
    refine hP_path.isCycle_append hQ_path.reverse (fun z hzP hzQ ↦ ?_) ?_
    · have hzP_m : H.primalGraph.edist r₀ z = (m : ℕ∞) := hP_supp z (List.mem_of_mem_tail hzP)
      have hzQ_mem : z ∈ Q.support := by
        have := List.mem_of_mem_tail hzQ; rwa [Walk.support_reverse, List.mem_reverse] at this
      rcases hQ_int z hzQ_mem hzP_m with rfl | rfl
      · exact walk_start_notMem_tail_support hP_path hzP
      · exact walk_start_notMem_tail_support hQ_path.reverse hzQ
    · rw [Walk.length_reverse]
      have hsumQ : P.length + Q.length = L_cyc := hL_sum
      omega
  have hrainbow : ((P.append Q.reverse).darts.map (dartEdgeWitness hlin)).Nodup := by
    rw [darts_map_dartEdgeWitness_append, darts_map_dartEdgeWitness_reverse,
      List.nodup_append]
    refine ⟨hP_nodup, List.nodup_reverse.mpr hQ_nodup, fun e heP b hb hbe ↦ ?_⟩
    subst hbe; rw [List.mem_reverse] at hb; exact hP_nonTree e heP (hQ_tree e hb)
  refine containsBerge_cycleGraph_of_isCycle hlin hL3 hcyc ?_ hrainbow
  rw [Walk.length_append, Walk.length_reverse]; exact hL_sum

/-- **Max-cut bipartite core bound**: in a finite linear Berge-`C_{2k+1}`-free `3`-uniform
hypergraph `H` (`2 ≤ k`) with connected primal graph rooted at `r₀`, for any `1 ≤ m ≤ k` and any
subfamily `F_edges ⊆ H.edges \ bfsTreeEdges hlin hconn r₀` such that every `e ∈ F_edges` meets
`bfsLayer H.primalGraph r₀ m` in at least two vertices and satisfies
`H.primalGraph.edist r₀ c ≤ (k : ℕ∞)` for all `c ∈ e`, one has
`#F_edges ≤ (4 * k + 8) * #(bfsLayer H.primalGraph r₀ m)`. -/
theorem card_nonTree_subfamily_le [Fintype V] [DecidableEq V]
    {H : UniformHypergraph 3 V} (hlin : H.IsLinear) (hconn : H.primalGraph.Connected)
    {k : ℕ} (hk : 2 ≤ k) (hfree : H.IsBergeFree (cycleGraph (2 * k + 1)))
    (r₀ : V) {m : ℕ} (hm1 : 1 ≤ m) (hmk : m ≤ k) {F_edges : Finset (Finset V)}
    (hF_sub : F_edges ⊆ H.edges \ bfsTreeEdges hlin hconn r₀)
    (hF_pair : ∀ e ∈ F_edges, 2 ≤ #(e ∩ bfsLayer H.primalGraph r₀ m))
    (hF_depth : ∀ e ∈ F_edges, ∀ c ∈ e, H.primalGraph.edist r₀ c ≤ (k : ℕ∞)) :
    #F_edges ≤ (4 * k + 8) * #(bfsLayer H.primalGraph r₀ m) := by
  by_contra hgt_F; push Not at hgt_F
  let L := bfsLayer H.primalGraph r₀
  have he_H : ∀ e : F_edges, e.1 ∈ H.edges := fun e ↦ (mem_sdiff.mp (hF_sub e.2)).1
  have he_notT : ∀ e : F_edges, e.1 ∉ bfsTreeEdges hlin hconn r₀ :=
    fun e ↦ (mem_sdiff.mp (hF_sub e.2)).2
  have hF_quad : ∀ e : F_edges, ∃ (x y c : V) (m_c : ℕ),
      x ≠ y ∧ x ∈ bfsLayer H.primalGraph r₀ m ∧ y ∈ bfsLayer H.primalGraph r₀ m ∧
      c ∈ bfsLayer H.primalGraph r₀ m_c ∧ m_c ≤ k ∧ e.1 = {x, y, c} := by
    intro e
    have hcard_inter : 1 < #(e.1 ∩ bfsLayer H.primalGraph r₀ m) := by
      have := hF_pair e.1 e.2; omega
    rcases one_lt_card.mp hcard_inter with ⟨x, hx_inter, y, hy_inter, hxy⟩
    rcases mem_inter.mp hx_inter with ⟨hx_e, hx_L⟩
    rcases mem_inter.mp hy_inter with ⟨hy_e, hy_L⟩
    have hxy_sub : ({x, y} : Finset V) ⊆ e.1 := by
      intro z hz
      rcases mem_insert.mp hz with rfl | hz'
      · exact hx_e
      · rw [mem_singleton.mp hz']; exact hy_e
    have hcard_sdiff : #(e.1 \ {x, y}) = 1 := by
      rw [card_sdiff_of_subset hxy_sub, H.edge_card e.1 (he_H e), card_pair hxy]
    rcases card_eq_one.mp hcard_sdiff with ⟨c, hc_sdiff⟩
    have hc_mem : c ∈ e.1 \ {x, y} := hc_sdiff ▸ mem_singleton_self c
    rcases mem_sdiff.mp hc_mem with ⟨hc_e, hc_nxy⟩
    have hc_nx : c ≠ x := fun h ↦ hc_nxy (mem_insert.mpr (Or.inl h))
    have hc_ny : c ≠ y := fun h ↦ hc_nxy (mem_insert.mpr (Or.inr (mem_singleton.mpr h)))
    have he_eq : e.1 = {x, y, c} := by
      refine (eq_of_subset_of_card_le (fun z hz ↦ ?_) ?_).symm
      · simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl | rfl
        · exact hx_e
        · exact hy_e
        · exact hc_e
      · rw [H.edge_card e.1 (he_H e),
          card_insert_of_notMem (by simp [hxy, hc_nx.symm]), card_pair hc_ny.symm]
    have hc_ed_le : H.primalGraph.edist r₀ c ≤ (k : ℕ∞) := hF_depth e.1 e.2 c hc_e
    have hc_ne_top : H.primalGraph.edist r₀ c ≠ ⊤ :=
      (hc_ed_le.trans_lt (ENat.natCast_lt_top k)).ne
    rcases ENat.ne_top_iff_exists.mp hc_ne_top with ⟨m_c, hm_c⟩
    have hc_L : c ∈ bfsLayer H.primalGraph r₀ m_c := mem_bfsLayer_iff.mpr hm_c.symm
    have hmc_le : m_c ≤ k := by
      rw [← Nat.cast_le (α := ℕ∞), hm_c]
      exact hc_ed_le
    exact ⟨x, y, c, m_c, hxy, hx_L, hy_L, hc_L, hmc_le, he_eq⟩
  choose x_f y_f c_f mc_f hxy_ne hx_L hy_L hc_L hmc_le he_eq using hF_quad
  have hc_ne_x : ∀ e : F_edges, c_f e ≠ x_f e := fun e hEq ↦ by
    have hc3 := H.edge_card e.1 (he_H e); rw [he_eq e, hEq] at hc3
    have hle : #({x_f e, y_f e, x_f e} : Finset V) ≤ 2 :=
      (card_le_card fun z hz ↦ by simp only [mem_insert, mem_singleton] at hz ⊢; tauto).trans
        card_le_two
    omega
  have hc_ne_y : ∀ e : F_edges, c_f e ≠ y_f e := fun e hEq ↦ by
    have hc3 := H.edge_card e.1 (he_H e); rw [he_eq e, hEq] at hc3
    have hle : #({x_f e, y_f e, y_f e} : Finset V) ≤ 2 :=
      (card_le_card fun z hz ↦ by simp only [mem_insert, mem_singleton] at hz ⊢; tauto).trans
        card_le_two
    omega
  let pairOf : F_edges → Sym2 (L m) := fun e ↦ s(⟨x_f e, hx_L e⟩, ⟨y_f e, hy_L e⟩)
  have hpair_inj : Function.Injective pairOf := by
    intro e₁ e₂ hEq
    have hx₁_in : x_f e₁ ∈ e₂.1 := by
      have hm_in : (⟨x_f e₁, hx_L e₁⟩ : L m) ∈ pairOf e₂ := hEq ▸ Sym2.mem_mk_left _ _
      rw [he_eq e₂]; rcases Sym2.mem_iff.mp hm_in with h | h
      · exact mem_insert.mpr (Or.inl (congrArg Subtype.val h))
      · exact mem_insert.mpr (Or.inr (mem_insert.mpr (Or.inl (congrArg Subtype.val h))))
    have hy₁_in : y_f e₁ ∈ e₂.1 := by
      have hm_in : (⟨y_f e₁, hy_L e₁⟩ : L m) ∈ pairOf e₂ := hEq ▸ Sym2.mem_mk_right _ _
      rw [he_eq e₂]; rcases Sym2.mem_iff.mp hm_in with h | h
      · exact mem_insert.mpr (Or.inl (congrArg Subtype.val h))
      · exact mem_insert.mpr (Or.inr (mem_insert.mpr (Or.inl (congrArg Subtype.val h))))
    ext1; exact hlin.eq_of_mem_of_ne (hxy_ne e₁) (he_H e₁) (he_H e₂)
      (by rw [he_eq e₁]; simp) (by rw [he_eq e₁]; simp) hx₁_in hy₁_in
  let Γ : SimpleGraph (L m) := {
    Adj u v := u ≠ v ∧ ∃ e : F_edges, s(u, v) = pairOf e
    symm := ⟨fun _ _ ⟨hne, e, hEq⟩ ↦ ⟨hne.symm, e, Sym2.eq_swap.trans hEq⟩⟩
    loopless := ⟨fun _ h ↦ h.1 rfl⟩ }
  classical
  have hΓ_card : #F_edges ≤ #Γ.edgeFinset := by
    have hmap_sub : F_edges.attach.image pairOf ⊆ Γ.edgeFinset := by
      intro p hp; rcases mem_image.mp hp with ⟨e, _, rfl⟩
      rw [SimpleGraph.mem_edgeFinset]
      exact ⟨Subtype.coe_ne_coe.mp (hxy_ne e), e, rfl⟩
    calc #F_edges = #(F_edges.attach.image pairOf) :=
          card_attach.symm.trans (card_image_of_injective _ hpair_inj).symm
      _ ≤ #Γ.edgeFinset := card_le_card hmap_sub
  have hΓ_gt : 2 * (2 * k + 4) * Fintype.card (L m) < #Γ.edgeFinset := by
    dsimp only [L]; rw [Fintype.card_coe]; nlinarith [hgt_F, hΓ_card]
  rcases exists_connected_bipartite_core Γ hΓ_gt with
    ⟨Γ₀, _, T₀, hT₀_ne, side, hΓ₀_le, hK₀_conn, hK₀_bip, hK₀_deg⟩
  let K₀ := Γ₀.induce (T₀ : Set (L m))
  let ιK : T₀ → V := fun x ↦ x.1.1
  have hιK_inj : Function.Injective ιK := fun _ _ h ↦ Subtype.ext (Subtype.ext h)
  have hιK_edist : ∀ x : T₀, H.primalGraph.edist r₀ (ιK x) = (m : ℕ∞) := fun x ↦
    mem_bfsLayer_iff.mp x.1.2
  have hK₀_hom : ∀ {x y : T₀}, K₀.Adj x y →
      ∃ (hadj : H.primalGraph.Adj (ιK x) (ιK y)) (e : F_edges),
        s(x.1, y.1) = pairOf e ∧ hlin.uniqueEdge hadj = e.1 := by
    intro x y hadjK
    rcases hΓ₀_le hadjK with ⟨hneL, e, hpairEq⟩
    have hneV : ιK x ≠ ιK y := fun hEq ↦ hneL (Subtype.ext hEq)
    have hx_in : ιK x ∈ e.1 := by
      have hm_in : x.1 ∈ pairOf e := hpairEq ▸ Sym2.mem_mk_left _ _
      rw [he_eq e]; rcases Sym2.mem_iff.mp hm_in with h | h
      · exact mem_insert.mpr (Or.inl (congrArg Subtype.val h))
      · exact mem_insert.mpr (Or.inr (mem_insert.mpr (Or.inl (congrArg Subtype.val h))))
    have hy_in : ιK y ∈ e.1 := by
      have hm_in : y.1 ∈ pairOf e := hpairEq ▸ Sym2.mem_mk_right _ _
      rw [he_eq e]; rcases Sym2.mem_iff.mp hm_in with h | h
      · exact mem_insert.mpr (Or.inl (congrArg Subtype.val h))
      · exact mem_insert.mpr (Or.inr (mem_insert.mpr (Or.inl (congrArg Subtype.val h))))
    have hadjH : H.primalGraph.Adj (ιK x) (ιK y) :=
      primalGraph_adj.mpr ⟨hneV, e.1, he_H e, hx_in, hy_in⟩
    exact ⟨hadjH, e, hpairEq, hlin.uniqueEdge_eq_of_mem hadjH (he_H e) hx_in hy_in⟩
  let homK : K₀ →g H.primalGraph := ⟨ιK, fun hadj ↦ (hK₀_hom hadj).choose⟩
  have hmap_path_props : ∀ {x y : T₀} (p : K₀.Walk x y), p.IsPath →
      (p.map homK).IsPath ∧ (p.map homK).length = p.length ∧
      (∀ z ∈ (p.map homK).support, ∃ w ∈ p.support, z = ιK w) ∧
      ((p.map homK).darts.map (dartEdgeWitness hlin)).Nodup ∧
      (∀ e ∈ (p.map homK).darts.map (dartEdgeWitness hlin),
        e ∈ F_edges ∧ e ∉ bfsTreeEdges hlin hconn r₀) := by
    intro x y p hp
    have hsupp : (p.map homK).support = p.support.map ιK := Walk.support_map homK p
    have hp_map : (p.map homK).IsPath := by
      rw [Walk.isPath_def, hsupp]; exact hp.support_nodup.map hιK_inj
    have hdart_eq : ∀ (i : ℕ) (hi : i < (p.map homK).darts.length),
        have hi_p : i < p.darts.length := by rwa [Walk.darts_map, List.length_map] at hi
        ∃ e : F_edges,
          s((p.darts[i]'hi_p).fst.1, (p.darts[i]'hi_p).snd.1) = pairOf e ∧
          dartEdgeWitness hlin (((p.map homK).darts[i]'hi)) = e.1 := by
      intro i hi
      have hi_p : i < p.darts.length := by rwa [Walk.darts_map, List.length_map] at hi
      let d := p.darts[i]'hi_p
      rcases hK₀_hom d.adj with ⟨hadjH, e, hpairEq, hwitEq⟩
      refine ⟨e, hpairEq, ?_⟩
      have hd_eq : ((p.map homK).darts[i]'hi) = homK.mapDart d := by
        simp only [Walk.darts_map, List.getElem_map]; rfl
      rw [hd_eq]
      apply hlin.uniqueEdge_eq_of_mem _ (he_H e)
      · change ιK d.fst ∈ e.1; rw [← hwitEq]; exact hlin.left_mem_uniqueEdge hadjH
      · change ιK d.snd ∈ e.1; rw [← hwitEq]; exact hlin.right_mem_uniqueEdge hadjH
    have hnodup_wits : ((p.map homK).darts.map (dartEdgeWitness hlin)).Nodup := by
      rw [List.nodup_iff_injective_getElem]
      rintro ⟨i₁, hi₁⟩ ⟨i₂, hi₂⟩ hEq
      rw [List.length_map] at hi₁ hi₂
      rcases hdart_eq i₁ hi₁ with ⟨e₁, hp₁, hw₁⟩
      rcases hdart_eq i₂ hi₂ with ⟨e₂, hp₂, hw₂⟩
      simp only [List.getElem_map] at hEq; rw [hw₁, hw₂] at hEq
      have he₁₂ : e₁ = e₂ := Subtype.ext hEq
      subst he₁₂
      have hi₁_p : i₁ < p.darts.length := by rwa [Walk.darts_map, List.length_map] at hi₁
      have hi₂_p : i₂ < p.darts.length := by rwa [Walk.darts_map, List.length_map] at hi₂
      have hedge_eq : (p.darts[i₁]'hi₁_p).edge = (p.darts[i₂]'hi₂_p).edge :=
        Sym2.map.injective Subtype.val_injective (hp₁.trans hp₂.symm)
      have hed_nodup := hp.edges_nodup
      rw [Walk.edges, List.nodup_iff_injective_getElem] at hed_nodup
      have hfin := @hed_nodup ⟨i₁, by rw [List.length_map]; exact hi₁_p⟩
        ⟨i₂, by rw [List.length_map]; exact hi₂_p⟩ (by simpa using hedge_eq)
      exact Fin.ext (Fin.mk.inj hfin)
    have hmem_F : ∀ e ∈ (p.map homK).darts.map (dartEdgeWitness hlin),
        e ∈ F_edges ∧ e ∉ bfsTreeEdges hlin hconn r₀ := by
      intro e he; rcases List.mem_iff_getElem.mp he with ⟨i, hi, rfl⟩
      rw [List.length_map] at hi; rcases hdart_eq i hi with ⟨e_f, _, hw⟩
      rw [List.getElem_map, hw]; exact ⟨e_f.2, he_notT e_f⟩
    refine ⟨hp_map, Walk.length_map homK p, fun z hz ↦ ?_, hnodup_wits, hmem_F⟩
    rw [hsupp, List.mem_map] at hz; rcases hz with ⟨w, hw, rfl⟩; exact ⟨w, hw, rfl⟩
  -- Inductive claim over `d ∈ {0, ..., m}`: all vertices of `K₀` share a single depth-`d` BFS
  -- ancestor `w_d`!
  have hind : ∀ d ≤ m, ∃ w_d : V, H.primalGraph.edist r₀ w_d = (d : ℕ∞) ∧
      ∀ u : T₀, (bfsParent H.primalGraph r₀)^[m - d] (ιK u) = w_d := by
    intro d hd
    induction d with
    | zero =>
      refine ⟨r₀, SimpleGraph.edist_self, fun u ↦ ?_⟩
      simpa using iterate_bfsParent_eq_root (hιK_edist u)
    | succ d ih =>
      rcases ih (by omega) with ⟨w_d, hw_d_ed, hw_d_anc⟩
      let π : T₀ → V := fun u ↦ (bfsParent H.primalGraph r₀)^[m - 1 - d] (ιK u)
      have hπ_ne_root : ∀ u : T₀, π u ≠ r₀ := fun u ↦
        iterate_bfsParent_ne_root_of_lt (hιK_edist u) (by omega)
      have hπ_parent : ∀ u : T₀, bfsParent H.primalGraph r₀ (π u) = w_d := fun u ↦ by
        dsimp only [π]
        rw [← Function.iterate_succ_apply' (bfsParent H.primalGraph r₀), Nat.succ_eq_add_one,
          show m - 1 - d + 1 = m - d by omega]
        exact hw_d_anc u
      have hπ_edist : ∀ u : T₀, H.primalGraph.edist r₀ (π u) = ((d + 1 : ℕ) : ℕ∞) := fun u ↦ by
        simpa [π, show m - (m - 1 - d) = d + 1 by omega] using
          edist_iterate_bfsParent (hιK_edist u) (t := m - 1 - d) (by omega)
      let ω : T₀ → Finset V := fun u ↦
        hlin.uniqueEdge (bfsParent_adj_of_ne hconn (hπ_ne_root u))
      have hω_congr : ∀ {u v : T₀}, π u = π v → ω u = ω v := fun {u v} hEq ↦ by
        apply hlin.uniqueEdge_eq_of_mem _ (hlin.uniqueEdge_mem _)
        · rw [hEq]; exact hlin.left_mem_uniqueEdge _
        · rw [hEq]; exact hlin.right_mem_uniqueEdge _
      have hlca_eq_d : ∀ {u v : T₀}, π u ≠ π v →
          H.bfsLcaDepth r₀ (ιK u) (ιK v) m m = d := by
        intro u v hne_π; apply le_antisymm
        · by_contra hgt
          let D := H.bfsLcaDepth r₀ (ιK u) (ιK v) m m
          have hle_m : D ≤ m :=
            (H.bfsLcaDepth_le_min r₀ (ιK u) (ιK v) m m).trans (min_le_left _ _)
          have hanc : (bfsParent H.primalGraph r₀)^[m - D] (ιK u) =
              (bfsParent H.primalGraph r₀)^[m - D] (ιK v) :=
            bfsLcaDepth_ancestor_eq (hιK_edist u) (hιK_edist v)
          have hstep := congrArg ((bfsParent H.primalGraph r₀)^[D - (d + 1)]) hanc
          rw [← Function.iterate_add_apply, ← Function.iterate_add_apply,
            show D - (d + 1) + (m - D) = m - 1 - d by omega] at hstep
          exact hne_π hstep
        · exact le_bfsLcaDepth_of_ancestor_eq (by omega) ((hw_d_anc u).trans (hw_d_anc v).symm)
      have hdetour_above_Lm : ∀ {u v : T₀} (hπ_ne : π u ≠ π v),
          (hlin.bfsLcaCollides hconn (hιK_edist u) (hιK_edist v) ↔ ω u = ω v) ∧
          ∀ z ∈ (hlin.rainbowDetour hconn (hιK_edist u) (hιK_edist v)).support,
            H.primalGraph.edist r₀ z = (m : ℕ∞) → z = ιK u ∨ z = ιK v := by
        intro u v hπ_ne
        have hd_eq := hlca_eq_d hπ_ne
        have hiff : hlin.bfsLcaCollides hconn (hιK_edist u) (hιK_edist v) ↔ ω u = ω v := by
          rw [hlin.bfsLcaCollides_iff]
          constructor
          · rintro ⟨_, _, hne₁, hne₂, hEq⟩
            have h1 : hlin.uniqueEdge (bfsParent_adj_of_ne hconn hne₁) = ω u := by
              apply hlin.uniqueEdge_eq_of_mem _ (hlin.uniqueEdge_mem _)
              · rw [hd_eq]; exact hlin.left_mem_uniqueEdge _
              · rw [hd_eq]; exact hlin.right_mem_uniqueEdge _
            have h2 : hlin.uniqueEdge (bfsParent_adj_of_ne hconn hne₂) = ω v := by
              apply hlin.uniqueEdge_eq_of_mem _ (hlin.uniqueEdge_mem _)
              · rw [hd_eq]; exact hlin.left_mem_uniqueEdge _
              · rw [hd_eq]; exact hlin.right_mem_uniqueEdge _
            exact h1.symm.trans (hEq.trans h2)
          · intro hEq
            have hne₁ :
                (bfsParent H.primalGraph r₀)^[m - 1 - H.bfsLcaDepth r₀ (ιK u) (ιK v) m m]
                  (ιK u) ≠ r₀ := by
              rw [hd_eq]; exact hπ_ne_root u
            have hne₂ :
                (bfsParent H.primalGraph r₀)^[m - 1 - H.bfsLcaDepth r₀ (ιK u) (ιK v) m m]
                  (ιK v) ≠ r₀ := by
              rw [hd_eq]; exact hπ_ne_root v
            refine ⟨by omega, by omega, hne₁, hne₂, ?_⟩
            have h1 : hlin.uniqueEdge (bfsParent_adj_of_ne hconn hne₁) = ω u := by
              apply hlin.uniqueEdge_eq_of_mem _ (hlin.uniqueEdge_mem _)
              · rw [hd_eq]; exact hlin.left_mem_uniqueEdge _
              · rw [hd_eq]; exact hlin.right_mem_uniqueEdge _
            have h2 : hlin.uniqueEdge (bfsParent_adj_of_ne hconn hne₂) = ω v := by
              apply hlin.uniqueEdge_eq_of_mem _ (hlin.uniqueEdge_mem _)
              · rw [hd_eq]; exact hlin.left_mem_uniqueEdge _
              · rw [hd_eq]; exact hlin.right_mem_uniqueEdge _
            exact h1.trans (hEq.trans h2.symm)
        refine ⟨hiff, ?_⟩
        rcases hlin.rainbowDetour_spec hconn (hιK_edist u) (hιK_edist v) with
          ⟨_, _, _, hcol_s, hncol_s⟩
        intro z hz hzm
        have hanc_z : (∃ s ≤ m, z = (bfsParent H.primalGraph r₀)^[s] (ιK u)) ∨
            (∃ s ≤ m, z = (bfsParent H.primalGraph r₀)^[s] (ιK v)) := by
          by_cases hc : hlin.bfsLcaCollides hconn (hιK_edist u) (hιK_edist v)
          · rcases (hcol_s hc).2 z hz with ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩
            · exact Or.inl ⟨s, by omega, rfl⟩
            · exact Or.inr ⟨s, by omega, rfl⟩
          · rcases (hncol_s hc).2 z hz with ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩
            · exact Or.inl ⟨s, by omega, rfl⟩
            · exact Or.inr ⟨s, by omega, rfl⟩
        rcases hanc_z with ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩
        · have hed := edist_iterate_bfsParent (hιK_edist u) hs; rw [hzm] at hed
          have hs0 : s = 0 := by have := Nat.cast_injective hed; omega
          subst hs0; exact Or.inl rfl
        · have hed := edist_iterate_bfsParent (hιK_edist v) hs; rw [hzm] at hed
          have hs0 : s = 0 := by have := Nat.cast_injective hed; omega
          subst hs0; exact Or.inr rfl
      let ℓ_d : ℕ := 2 * (k - m + d) + 1
      have hpart_a : ∀ {u v : T₀} (p : K₀.Walk u v), p.IsPath → p.length = ℓ_d → ω u = ω v := by
        intro u v p hp hplen; by_contra hω_ne
        have hπ_ne : π u ≠ π v := fun hEq ↦ hω_ne (hω_congr hEq)
        have huv_ne : ιK u ≠ ιK v := fun hEq ↦ hπ_ne (by rw [hιK_inj hEq])
        rcases hdetour_above_Lm hπ_ne with ⟨hcol_iff, hQ_int⟩
        have hncol : ¬ hlin.bfsLcaCollides hconn (hιK_edist u) (hιK_edist v) :=
          fun hc ↦ hω_ne (hcol_iff.mp hc)
        rcases hlin.rainbowDetour_spec hconn (hιK_edist u) (hιK_edist v) with
          ⟨_, _, _, _, hncol_s⟩
        have hQ_len : (hlin.rainbowDetour hconn (hιK_edist u) (hιK_edist v)).length =
            2 * (m - d) := by rw [(hncol_s hncol).1, hlca_eq_d hπ_ne]; omega
        rcases hmap_path_props p hp with ⟨hpM, hpM_len, hpM_supp, hpM_nd, hpM_nonT⟩
        exact isBergeFree_iff.mp hfree (containsBerge_of_layer_path_and_detour hlin hconn
          (hιK_edist u) (hιK_edist v) huv_ne hpM
          (fun z hz ↦ by rcases hpM_supp z hz with ⟨w, _, rfl⟩; exact hιK_edist w)
          hpM_nd (fun e he ↦ (hpM_nonT e he).2) hQ_int
          (L_cyc := 2 * k + 1) (by omega) (by rw [hpM_len, hplen, hQ_len]; omega))
      have hpart_b : ∀ {u v : T₀} (p : K₀.Walk u v), p.IsPath → p.length = ℓ_d + 1 →
          ω u = ω v → π u = π v := by
        intro u v p hp hplen hω_eq; by_contra hπ_ne
        have huv_ne : ιK u ≠ ιK v := fun hEq ↦ hπ_ne (by rw [hιK_inj hEq])
        rcases hdetour_above_Lm hπ_ne with ⟨hcol_iff, hQ_int⟩
        have hcol : hlin.bfsLcaCollides hconn (hιK_edist u) (hιK_edist v) := hcol_iff.mpr hω_eq
        rcases hlin.rainbowDetour_spec hconn (hιK_edist u) (hιK_edist v) with
          ⟨_, _, _, hcol_s, _⟩
        have hQ_len : (hlin.rainbowDetour hconn (hιK_edist u) (hιK_edist v)).length =
            2 * (m - d) - 1 := by rw [(hcol_s hcol).1, hlca_eq_d hπ_ne]; omega
        rcases hmap_path_props p hp with ⟨hpM, hpM_len, hpM_supp, hpM_nd, hpM_nonT⟩
        exact isBergeFree_iff.mp hfree (containsBerge_of_layer_path_and_detour hlin hconn
          (hιK_edist u) (hιK_edist v) huv_ne hpM
          (fun z hz ↦ by rcases hpM_supp z hz with ⟨w, _, rfl⟩; exact hιK_edist w)
          hpM_nd (fun e he ↦ (hpM_nonT e he).2) hQ_int
          (L_cyc := 2 * k + 1) (by omega) (by rw [hpM_len, hplen, hQ_len]; omega))
      have hω_neighbors_eq : ∀ (v y₁ y₂ : T₀), K₀.Adj v y₁ → K₀.Adj v y₂ → ω y₁ = ω y₂ := by
        intro v y₁ y₂ hadj₁ hadj₂
        have hlen_le : (ℓ_d - 1) + #({y₁, y₂} : Finset T₀) < 2 * k + 4 + 1 := by
          have hc2 : #({y₁, y₂} : Finset T₀) ≤ 2 := card_le_two; omega
        rcases exists_isPath_ending_at_avoiding K₀ hK₀_deg v {y₁, y₂} (ℓ_d - 1) hlen_le with
          ⟨u₀, p, hp_path, hp_len, hp_av⟩
        have hy₁_not : y₁ ∉ p.support := fun h ↦
          (hp_av y₁ h).elim (fun hEq ↦ hadj₁.ne hEq.symm) (fun hnot ↦ hnot (by simp))
        have hy₂_not : y₂ ∉ p.support := fun h ↦
          (hp_av y₂ h).elim (fun hEq ↦ hadj₂.ne hEq.symm) (fun hnot ↦ hnot (by simp))
        have hp₁ : (p.append (.cons hadj₁ .nil)).IsPath := by
          have hrev : ((p.append (.cons hadj₁ .nil)).reverse).IsPath := by
            rw [Walk.reverse_append, Walk.reverse_cons, Walk.reverse_nil, Walk.nil_append]
            exact hp_path.reverse.cons (by rwa [Walk.support_reverse, List.mem_reverse])
          simpa only [Walk.reverse_reverse] using hrev.reverse
        have hp₂ : (p.append (.cons hadj₂ .nil)).IsPath := by
          have hrev : ((p.append (.cons hadj₂ .nil)).reverse).IsPath := by
            rw [Walk.reverse_append, Walk.reverse_cons, Walk.reverse_nil, Walk.nil_append]
            exact hp_path.reverse.cons (by rwa [Walk.support_reverse, List.mem_reverse])
          simpa only [Walk.reverse_reverse] using hrev.reverse
        exact (hpart_a _ hp₁ (by rw [Walk.length_append, hp_len]; simp; omega)).symm.trans
          (hpart_a _ hp₂ (by rw [Walk.length_append, hp_len]; simp; omega))
      have hπ_neighbors_eq : ∀ (v y₁ y₂ : T₀), K₀.Adj v y₁ → K₀.Adj v y₂ → π y₁ = π y₂ := by
        intro v y₁ y₂ hadj₁ hadj₂
        have hω₁₂ : ω y₁ = ω y₂ := hω_neighbors_eq v y₁ y₂ hadj₁ hadj₂
        have hlen_le : ℓ_d + #({y₁, y₂} : Finset T₀) < 2 * k + 4 + 1 := by
          have hc2 : #({y₁, y₂} : Finset T₀) ≤ 2 := card_le_two; omega
        rcases exists_isPath_starting_at_avoiding K₀ hK₀_deg v {y₁, y₂} ℓ_d hlen_le with
          ⟨q_end, q, hq_path, hq_len, hq_av⟩
        have hy₁_not : y₁ ∉ q.support := fun h ↦
          (hq_av y₁ h).elim (fun hEq ↦ hadj₁.ne hEq.symm) (fun hnot ↦ hnot (by simp))
        have hy₂_not : y₂ ∉ q.support := fun h ↦
          (hq_av y₂ h).elim (fun hEq ↦ hadj₂.ne hEq.symm) (fun hnot ↦ hnot (by simp))
        suffices hω_all : ω y₁ = ω q_end from
          (hpart_b (.cons hadj₁.symm q) (hq_path.cons hy₁_not)
            (by rw [Walk.length_cons, hq_len]) hω_all).trans
          (hpart_b (.cons hadj₂.symm q) (hq_path.cons hy₂_not)
            (by rw [Walk.length_cons, hq_len]) (hω₁₂.symm.trans hω_all)).symm
        have hside_yq : side y₁ = side q_end := by
          have hev_bool := bool_side_eq_iff_even_length hK₀_bip (Walk.cons hadj₁.symm q)
          have hev_len : Even (Walk.cons hadj₁.symm q).length := by
            rw [Walk.length_cons, hq_len]; exact ⟨k - m + d + 1, by omega⟩
          rwa [decide_eq_true hev_len, beq_iff_eq] at hev_bool
        rcases hK₀_conn y₁ q_end with ⟨w⟩
        have hev_w := bool_side_eq_iff_even_length hK₀_bip w
        rw [hside_yq, beq_self_eq_true, eq_comm, decide_eq_true_iff] at hev_w
        rcases hev_w with ⟨ks, hks⟩
        exact walk_even_const hω_neighbors_eq w ks (by omega)
      have hπ_same_side : ∀ a b : T₀, side a = side b → π a = π b := by
        intro a b hside_eq
        rcases hK₀_conn a b with ⟨w⟩
        have hev_bool := bool_side_eq_iff_even_length hK₀_bip w
        rw [hside_eq, beq_self_eq_true, eq_comm, decide_eq_true_iff] at hev_bool
        rcases hev_bool with ⟨ks, hks⟩
        exact walk_even_const hπ_neighbors_eq w ks (by omega)
      obtain ⟨x₀⟩ := hT₀_ne
      have hx₀_deg_pos : 0 < K₀.degree x₀ := by have := hK₀_deg x₀; dsimp only [K₀]; omega
      obtain ⟨y₀, hadj_xy₀⟩ := (K₀.degree_pos_iff_exists_adj x₀).mp hx₀_deg_pos
      have hside_xy₀ : side x₀ ≠ side y₀ := hK₀_bip x₀ y₀ hadj_xy₀
      have hside_or : ∀ u : T₀, side u = side x₀ ∨ side u = side y₀ := fun u ↦ by
        rcases Bool.eq_false_or_eq_true (side u) with hu | hu <;>
          rcases Bool.eq_false_or_eq_true (side x₀) with hx | hx <;>
          rcases Bool.eq_false_or_eq_true (side y₀) with hy | hy
        all_goals
          first
          | exact absurd (hx.trans hy.symm) hside_xy₀
          | exact Or.inl (hu.trans hx.symm)
          | exact Or.inr (hu.trans hy.symm)
      by_cases hπ_xy_eq : π x₀ = π y₀
      · refine ⟨π x₀, hπ_edist x₀, fun u ↦ ?_⟩
        have hu_π : π u = π x₀ := (hside_or u).elim (hπ_same_side u x₀)
          fun hsy ↦ (hπ_same_side u y₀ hsy).trans hπ_xy_eq.symm
        simpa [π, show m - (d + 1) = m - 1 - d by omega] using hu_π
      · exfalso
        have hd_lt_m1 : d + 1 < m := by
          by_contra hd_eq_m1
          have hm_sub : m - 1 - d = 0 := by omega
          have hcard_nb : 2 ≤ #(K₀.neighborFinset y₀) := by
            rw [SimpleGraph.card_neighborFinset_eq_degree]
            have := hK₀_deg y₀; dsimp only [K₀]; omega
          rcases one_lt_card.mp (by omega : 1 < #(K₀.neighborFinset y₀)) with
            ⟨a₁, ha₁, a₂, ha₂, ha_ne⟩
          rw [SimpleGraph.mem_neighborFinset] at ha₁ ha₂
          have hπ_eq : π a₁ = π a₂ := hπ_neighbors_eq y₀ a₁ a₂ ha₁ ha₂
          dsimp only [π] at hπ_eq; rw [hm_sub] at hπ_eq
          exact ha_ne (hιK_inj hπ_eq)
        rcases hK₀_hom hadj_xy₀ with ⟨hadjH_xy₀, e₀, hpair_e₀, hwit_e₀⟩
        let c₀ := c_f e₀
        let m_c := mc_f e₀
        have hc₀_ed : H.primalGraph.edist r₀ c₀ = (m_c : ℕ∞) := mem_bfsLayer_iff.mp (hc_L e₀)
        have hmc_le_k : m_c ≤ k := hmc_le e₀
        have hmc_bound : m_c + m ≤ 2 * k := by omega
        have he₀_verts : ∀ z : V, z ∈ e₀.1 ↔ z = ιK x₀ ∨ z = ιK y₀ ∨ z = c₀ := by
          intro z
          rw [he_eq e₀, mem_insert, mem_insert, mem_singleton]
          have hxL : x₀.1 ∈ pairOf e₀ := hpair_e₀ ▸ Sym2.mem_mk_left _ _
          have hyL : y₀.1 ∈ pairOf e₀ := hpair_e₀ ▸ Sym2.mem_mk_right _ _
          have hxe : (⟨x_f e₀, hx_L e₀⟩ : L m) ∈ s(x₀.1, y₀.1) :=
            hpair_e₀.symm ▸ Sym2.mem_mk_left _ _
          have hye : (⟨y_f e₀, hy_L e₀⟩ : L m) ∈ s(x₀.1, y₀.1) :=
            hpair_e₀.symm ▸ Sym2.mem_mk_right _ _
          constructor
          · rintro (rfl | rfl | rfl)
            · rcases Sym2.mem_iff.mp hxe with h | h
              · exact Or.inl (congrArg Subtype.val h)
              · exact Or.inr (Or.inl (congrArg Subtype.val h))
            · rcases Sym2.mem_iff.mp hye with h | h
              · exact Or.inl (congrArg Subtype.val h)
              · exact Or.inr (Or.inl (congrArg Subtype.val h))
            · exact Or.inr (Or.inr rfl)
          · rintro (rfl | rfl | rfl)
            · rcases Sym2.mem_iff.mp hxL with h | h
              · exact Or.inl (congrArg Subtype.val h)
              · exact Or.inr (Or.inl (congrArg Subtype.val h))
            · rcases Sym2.mem_iff.mp hyL with h | h
              · exact Or.inl (congrArg Subtype.val h)
              · exact Or.inr (Or.inl (congrArg Subtype.val h))
            · exact Or.inr (Or.inr rfl)
        have hc₀_ne_x₀ : c₀ ≠ ιK x₀ := fun hEq ↦ by
          have hxL : x₀.1 ∈ pairOf e₀ := hpair_e₀ ▸ Sym2.mem_mk_left _ _
          rcases Sym2.mem_iff.mp hxL with h | h
          · exact hc_ne_x e₀ (hEq.trans (congrArg Subtype.val h))
          · exact hc_ne_y e₀ (hEq.trans (congrArg Subtype.val h))
        have hc₀_ne_y₀ : c₀ ≠ ιK y₀ := fun hEq ↦ by
          have hyL : y₀.1 ∈ pairOf e₀ := hpair_e₀ ▸ Sym2.mem_mk_right _ _
          rcases Sym2.mem_iff.mp hyL with h | h
          · exact hc_ne_x e₀ (hEq.trans (congrArg Subtype.val h))
          · exact hc_ne_y e₀ (hEq.trans (congrArg Subtype.val h))
        have hadj_cx₀ : H.primalGraph.Adj c₀ (ιK x₀) :=
          primalGraph_adj.mpr ⟨hc₀_ne_x₀, e₀.1, he_H e₀,
            (he₀_verts _).mpr (Or.inr (Or.inr rfl)), (he₀_verts _).mpr (Or.inl rfl)⟩
        have hadj_cy₀ : H.primalGraph.Adj c₀ (ιK y₀) :=
          primalGraph_adj.mpr ⟨hc₀_ne_y₀, e₀.1, he_H e₀,
            (he₀_verts _).mpr (Or.inr (Or.inr rfl)), (he₀_verts _).mpr (Or.inr (Or.inl rfl))⟩
        have hmc_diff := bfsLayer_adj_diff_le_one (hc_L e₀) x₀.1.2 hadj_cx₀
        have hmc_ge_d1 : d + 1 ≤ m_c := by omega
        have hpc₀_ne_x₀ : bfsParent H.primalGraph r₀ c₀ ≠ ιK x₀ := fun hEq ↦ by
          have hc₀_ne_r : c₀ ≠ r₀ := iterate_bfsParent_ne_root_of_lt hc₀_ed (by omega : 0 < m_c)
          have hwit_c : hlin.uniqueEdge (bfsParent_adj_of_ne hconn hc₀_ne_r) = e₀.1 :=
            hlin.uniqueEdge_eq_of_mem _ (he_H e₀)
              (by rw [hEq]; exact (he₀_verts _).mpr (Or.inl rfl))
              ((he₀_verts _).mpr (Or.inr (Or.inr rfl)))
          exact he_notT e₀ ((mem_bfsTreeEdges_iff hlin hconn r₀).mpr ⟨c₀, hc₀_ne_r, hwit_c⟩)
        have hpc₀_ne_y₀ : bfsParent H.primalGraph r₀ c₀ ≠ ιK y₀ := fun hEq ↦ by
          have hc₀_ne_r : c₀ ≠ r₀ := iterate_bfsParent_ne_root_of_lt hc₀_ed (by omega : 0 < m_c)
          have hwit_c : hlin.uniqueEdge (bfsParent_adj_of_ne hconn hc₀_ne_r) = e₀.1 :=
            hlin.uniqueEdge_eq_of_mem _ (he_H e₀)
              (by rw [hEq]; exact (he₀_verts _).mpr (Or.inr (Or.inl rfl)))
              ((he₀_verts _).mpr (Or.inr (Or.inr rfl)))
          exact he_notT e₀ ((mem_bfsTreeEdges_iff hlin hconn r₀).mpr ⟨c₀, hc₀_ne_r, hwit_c⟩)
        have htarget_detour : ∀ (t₀ : T₀), (t₀ = x₀ ∨ t₀ = y₀) →
            (bfsParent H.primalGraph r₀)^[m_c - 1 - d] c₀ ≠ π t₀ →
            ∃ q₀ : ℕ, 2 ≤ q₀ ∧ q₀ ≤ 2 * k ∧
              ∀ u : T₀, side u = side t₀ →
                ιK u ≠ c₀ ∧ ιK u ≠ bfsParent H.primalGraph r₀ c₀ ∧
                (hlin.rainbowDetour hconn hc₀_ed (hιK_edist u)).length = q₀ ∧
                (∀ z ∈ (hlin.rainbowDetour hconn hc₀_ed (hιK_edist u)).support,
                  H.primalGraph.edist r₀ z = (m : ℕ∞) →
                    z = ιK u ∨ z = c₀ ∨ z = bfsParent H.primalGraph r₀ c₀) := by
          intro t₀ ht₀_xy hzc_ne_t₀
          have hsupp_Lm : ∀ u : T₀,
              ∀ z ∈ (hlin.rainbowDetour hconn hc₀_ed (hιK_edist u)).support,
                H.primalGraph.edist r₀ z = (m : ℕ∞) →
                  z = ιK u ∨ z = c₀ ∨ z = bfsParent H.primalGraph r₀ c₀ := by
            intro u z hz hzm
            rcases hlin.rainbowDetour_spec hconn hc₀_ed (hιK_edist u) with
              ⟨_, _, _, hcol_s, hncol_s⟩
            have hanc_z : (∃ s ≤ m_c, z = (bfsParent H.primalGraph r₀)^[s] c₀) ∨
                (∃ s ≤ m, z = (bfsParent H.primalGraph r₀)^[s] (ιK u)) := by
              by_cases hc : hlin.bfsLcaCollides hconn hc₀_ed (hιK_edist u)
              · rcases (hcol_s hc).2 z hz with ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩
                · exact Or.inl ⟨s, by omega, rfl⟩
                · exact Or.inr ⟨s, by omega, rfl⟩
              · rcases (hncol_s hc).2 z hz with ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩
                · exact Or.inl ⟨s, by omega, rfl⟩
                · exact Or.inr ⟨s, by omega, rfl⟩
            rcases hanc_z with ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩
            · have hed := edist_iterate_bfsParent hc₀_ed hs; rw [hzm] at hed
              have : m = m_c - s := Nat.cast_injective hed
              rcases (by omega : s = 0 ∨ s = 1) with rfl | rfl
              · exact Or.inr (Or.inl rfl)
              · exact Or.inr (Or.inr rfl)
            · have hed := edist_iterate_bfsParent (hιK_edist u) hs; rw [hzm] at hed
              have hs0 : s = 0 := by have := Nat.cast_injective hed; omega
              subst hs0; exact Or.inl rfl
          have hu_disj_cp : ∀ u : T₀, side u = side t₀ →
              ιK u ≠ c₀ ∧ ιK u ≠ bfsParent H.primalGraph r₀ c₀ := by
            intro u hsu
            have hπu : π u = π t₀ := hπ_same_side u t₀ hsu
            refine ⟨fun hEq ↦ ?_, fun hEq ↦ ?_⟩
            · have hm_eq : m = m_c := Nat.cast_injective ((hιK_edist u).symm.trans (hEq ▸ hc₀_ed))
              apply hzc_ne_t₀; rw [← hm_eq, ← hEq]; exact hπu
            · have hp_ed :
                  H.primalGraph.edist r₀ (bfsParent H.primalGraph r₀ c₀) = ((m_c - 1 : ℕ) : ℕ∞) :=
                (bfsParent_spec (by omega : 1 ≤ m_c) hc₀_ed).2
              have hm_eq : m = m_c - 1 :=
                Nat.cast_injective ((hιK_edist u).symm.trans (hEq ▸ hp_ed))
              apply hzc_ne_t₀
              have hiter : (bfsParent H.primalGraph r₀)^[m_c - 1 - d] c₀ =
                  (bfsParent H.primalGraph r₀)^[m - 1 - d] (bfsParent H.primalGraph r₀ c₀) := by
                rw [← Function.iterate_succ_apply, Nat.succ_eq_add_one,
                  show m - 1 - d + 1 = m_c - 1 - d by omega]
              rw [hiter, ← hEq]; exact hπu
          have hlca_le_d : ∀ u : T₀, side u = side t₀ →
              H.bfsLcaDepth r₀ c₀ (ιK u) m_c m ≤ d := by
            intro u hsu
            have hπu : π u = π t₀ := hπ_same_side u t₀ hsu
            by_contra hgt
            let D := H.bfsLcaDepth r₀ c₀ (ιK u) m_c m
            have hD_min := H.bfsLcaDepth_le_min r₀ c₀ (ιK u) m_c m
            have hanc : (bfsParent H.primalGraph r₀)^[m_c - D] c₀ =
                (bfsParent H.primalGraph r₀)^[m - D] (ιK u) :=
              bfsLcaDepth_ancestor_eq hc₀_ed (hιK_edist u)
            have hstep := congrArg ((bfsParent H.primalGraph r₀)^[D - (d + 1)]) hanc
            rw [← Function.iterate_add_apply, ← Function.iterate_add_apply,
              show D - (d + 1) + (m_c - D) = m_c - 1 - d by omega,
              show D - (d + 1) + (m - D) = m - 1 - d by omega] at hstep
            exact hzc_ne_t₀ (hstep.trans hπu)
          have hanc_eq_t₀ : ∀ (u : T₀), side u = side t₀ → ∀ d' ≤ d + 1,
              (bfsParent H.primalGraph r₀)^[m - d'] (ιK u) =
                (bfsParent H.primalGraph r₀)^[m - d'] (ιK t₀) := by
            intro u hsu d' hd'
            have hπu : (bfsParent H.primalGraph r₀)^[m - 1 - d] (ιK u) =
                (bfsParent H.primalGraph r₀)^[m - 1 - d] (ιK t₀) := hπ_same_side u t₀ hsu
            have hstep := congrArg ((bfsParent H.primalGraph r₀)^[d + 1 - d']) hπu
            rwa [← Function.iterate_add_apply, ← Function.iterate_add_apply,
              show d + 1 - d' + (m - 1 - d) = m - d' by omega] at hstep
          have hlca_const : ∀ u : T₀, side u = side t₀ →
              H.bfsLcaDepth r₀ c₀ (ιK u) m_c m = H.bfsLcaDepth r₀ c₀ (ιK t₀) m_c m := by
            intro u hsu
            have hle_u := hlca_le_d u hsu; have hle_t := hlca_le_d t₀ rfl
            apply le_antisymm
            · have hanc_u := bfsLcaDepth_ancestor_eq hc₀_ed (hιK_edist u)
              set D := H.bfsLcaDepth r₀ c₀ (ιK u) m_c m
              exact le_bfsLcaDepth_of_ancestor_eq (H.bfsLcaDepth_le_min r₀ c₀ (ιK u) m_c m)
                (hanc_u.trans (hanc_eq_t₀ u hsu D (by omega)))
            · have hanc_t := bfsLcaDepth_ancestor_eq hc₀_ed (hιK_edist t₀)
              set D := H.bfsLcaDepth r₀ c₀ (ιK t₀) m_c m
              exact le_bfsLcaDepth_of_ancestor_eq (H.bfsLcaDepth_le_min r₀ c₀ (ιK t₀) m_c m)
                (hanc_t.trans (hanc_eq_t₀ u hsu D (by omega)).symm)
          have hcol_const : ∀ u : T₀, side u = side t₀ →
              (hlin.bfsLcaCollides hconn hc₀_ed (hιK_edist u) ↔
                hlin.bfsLcaCollides hconn hc₀_ed (hιK_edist t₀)) := by
            intro u hsu
            have hd_ut := hlca_const u hsu; have hd_le := hlca_le_d t₀ rfl
            let D := H.bfsLcaDepth r₀ c₀ (ιK t₀) m_c m
            have hchild_eq : (bfsParent H.primalGraph r₀)^[m - 1 - D] (ιK u) =
                (bfsParent H.primalGraph r₀)^[m - 1 - D] (ιK t₀) := by
              simpa [show m - (D + 1) = m - 1 - D by omega] using
                hanc_eq_t₀ u hsu (D + 1) (by omega)
            rw [hlin.bfsLcaCollides_iff, hlin.bfsLcaCollides_iff]
            constructor
            · rintro ⟨h1, h2, hne₁, hne₂, hEq⟩
              have hne₁' : (bfsParent H.primalGraph r₀)^[m_c - 1 - D] c₀ ≠ r₀ := by
                rwa [hd_ut] at hne₁
              have hne₂' : (bfsParent H.primalGraph r₀)^[m - 1 - D] (ιK t₀) ≠ r₀ := by
                rw [← hchild_eq]; rwa [hd_ut] at hne₂
              refine ⟨by omega, by omega, hne₁', hne₂', ?_⟩
              have hL : hlin.uniqueEdge (bfsParent_adj_of_ne hconn hne₁') =
                  hlin.uniqueEdge (bfsParent_adj_of_ne hconn hne₁) :=
                uniqueEdge_bfsParent_congr hlin hconn hne₁' hne₁ (by rw [hd_ut])
              have hR : hlin.uniqueEdge (bfsParent_adj_of_ne hconn hne₂) =
                  hlin.uniqueEdge (bfsParent_adj_of_ne hconn hne₂') :=
                uniqueEdge_bfsParent_congr hlin hconn hne₂ hne₂'
                  (by rw [hd_ut]; exact hchild_eq)
              exact hL.trans (hEq.trans hR)
            · rintro ⟨h1, h2, hne₁', hne₂', hEq⟩
              have hne₁ :
                  (bfsParent H.primalGraph r₀)^[m_c - 1 - H.bfsLcaDepth r₀ c₀ (ιK u) m_c m] c₀ ≠
                    r₀ := by
                rwa [hd_ut]
              have hne₂ :
                  (bfsParent H.primalGraph r₀)^[m - 1 - H.bfsLcaDepth r₀ c₀ (ιK u) m_c m] (ιK u) ≠
                    r₀ := by
                rw [hd_ut]
                change (bfsParent H.primalGraph r₀)^[m - 1 - D] (ιK u) ≠ r₀
                rwa [hchild_eq]
              refine ⟨by omega, by omega, hne₁, hne₂, ?_⟩
              have hL : hlin.uniqueEdge (bfsParent_adj_of_ne hconn hne₁) =
                  hlin.uniqueEdge (bfsParent_adj_of_ne hconn hne₁') :=
                uniqueEdge_bfsParent_congr hlin hconn hne₁ hne₁' (by rw [hd_ut])
              have hR : hlin.uniqueEdge (bfsParent_adj_of_ne hconn hne₂') =
                  hlin.uniqueEdge (bfsParent_adj_of_ne hconn hne₂) :=
                uniqueEdge_bfsParent_congr hlin hconn hne₂' hne₂
                  (by rw [hd_ut]; exact hchild_eq.symm)
              exact hL.trans (hEq.trans hR)
          let D := H.bfsLcaDepth r₀ c₀ (ιK t₀) m_c m
          have hD_le_d : D ≤ d := hlca_le_d t₀ rfl
          let q₀ := (hlin.rainbowDetour hconn hc₀_ed (hιK_edist t₀)).length
          have hq₀_bounds : 2 ≤ q₀ ∧ q₀ ≤ 2 * k ∧
              ∀ u : T₀, side u = side t₀ →
                (hlin.rainbowDetour hconn hc₀_ed (hιK_edist u)).length = q₀ := by
            rcases hlin.rainbowDetour_spec hconn hc₀_ed (hιK_edist t₀) with
              ⟨_, _, _, hcol_t, hncol_t⟩
            by_cases hc_t : hlin.bfsLcaCollides hconn hc₀_ed (hιK_edist t₀)
            · have hq₀_val : q₀ = m_c + m - 2 * D - 1 := (hcol_t hc_t).1
              refine ⟨by omega, by omega, fun u hsu ↦ ?_⟩
              rcases hlin.rainbowDetour_spec hconn hc₀_ed (hιK_edist u) with ⟨_, _, _, hcol_u, _⟩
              rw [(hcol_u ((hcol_const u hsu).mpr hc_t)).1, hlca_const u hsu, hq₀_val]
            · have hq₀_val : q₀ = m_c + m - 2 * D := (hncol_t hc_t).1
              refine ⟨by omega, by omega, fun u hsu ↦ ?_⟩
              rcases hlin.rainbowDetour_spec hconn hc₀_ed (hιK_edist u) with ⟨_, _, _, _, hncol_u⟩
              rw [(hncol_u (fun h ↦ hc_t ((hcol_const u hsu).mp h))).1, hlca_const u hsu, hq₀_val]
          exact ⟨q₀, hq₀_bounds.1, hq₀_bounds.2.1, fun u hsu ↦
            ⟨(hu_disj_cp u hsu).1, (hu_disj_cp u hsu).2, hq₀_bounds.2.2 u hsu, hsupp_Lm u⟩⟩
        have hex_t₀ : ∃ t₀ : T₀, (t₀ = x₀ ∨ t₀ = y₀) ∧
            (bfsParent H.primalGraph r₀)^[m_c - 1 - d] c₀ ≠ π t₀ := by
          by_cases hzx : (bfsParent H.primalGraph r₀)^[m_c - 1 - d] c₀ = π x₀
          · exact ⟨y₀, Or.inr rfl, fun hzy ↦ hπ_xy_eq (hzx.symm.trans hzy)⟩
          · exact ⟨x₀, Or.inl rfl, hzx⟩
        rcases hex_t₀ with ⟨t₀, ht₀_xy, hzc_ne_t₀⟩
        rcases htarget_detour t₀ ht₀_xy hzc_ne_t₀ with ⟨q₀, hq₀_ge2, hq₀_le, hq₀_spec⟩
        let s_len : ℕ := 2 * k + 1 - q₀
        let v₁ : T₀ := if decide (Even (s_len - 1)) then t₀ else (if t₀ = x₀ then y₀ else x₀)
        have hv₁_xy : v₁ = x₀ ∨ v₁ = y₀ := by
          dsimp only [v₁]; rcases ht₀_xy with rfl | rfl <;> split_ifs <;> simp
        have hadj_cv₁ : H.primalGraph.Adj c₀ (ιK v₁) :=
          hv₁_xy.elim (fun h ↦ h ▸ hadj_cx₀) (fun h ↦ h ▸ hadj_cy₀)
        have hwit_cv₁ : dartEdgeWitness hlin ⟨(c₀, ιK v₁), hadj_cv₁⟩ = e₀.1 := by
          apply hlin.uniqueEdge_eq_of_mem hadj_cv₁ (he_H e₀)
          · exact (he₀_verts _).mpr (Or.inr (Or.inr rfl))
          · rcases hv₁_xy with h1 | h1
            · rw [h1]; exact (he₀_verts _).mpr (Or.inl rfl)
            · rw [h1]; exact (he₀_verts _).mpr (Or.inr (Or.inl rfl))
        let B_forb : Finset T₀ :=
          {x₀, y₀} ∪ univ.filter
            (fun w : T₀ ↦ ιK w = c₀ ∨ ιK w = bfsParent H.primalGraph r₀ c₀)
        have hB_card : #B_forb ≤ 4 := by
          have hc1 : #(univ.filter (fun w : T₀ ↦ ιK w = c₀)) ≤ 1 :=
            card_le_one.mpr fun a ha b hb ↦
              hιK_inj ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)
          have hc2 : #(univ.filter (fun w : T₀ ↦ ιK w = bfsParent H.primalGraph r₀ c₀)) ≤ 1 :=
            card_le_one.mpr fun a ha b hb ↦
              hιK_inj ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)
          have hfilt_sub :
              univ.filter (fun w : T₀ ↦ ιK w = c₀ ∨ ιK w = bfsParent H.primalGraph r₀ c₀) ⊆
              univ.filter (fun w : T₀ ↦ ιK w = c₀) ∪
              univ.filter (fun w : T₀ ↦ ιK w = bfsParent H.primalGraph r₀ c₀) := fun w hw ↦ by
            simp only [mem_filter, mem_union, mem_univ, true_and] at hw ⊢; exact hw
          have hcard_f :
              #(univ.filter
                (fun w : T₀ ↦ ιK w = c₀ ∨ ιK w = bfsParent H.primalGraph r₀ c₀)) ≤ 2 :=
            (card_le_card hfilt_sub).trans ((card_union_le _ _).trans (by omega))
          have hxy2 : #({x₀, y₀} : Finset T₀) ≤ 2 := card_le_two
          exact (card_union_le _ _).trans (by omega)
        rcases exists_isPath_starting_at_avoiding K₀ hK₀_deg v₁ B_forb (s_len - 1) (by omega) with
          ⟨v_s, pK, hpK_path, hpK_len, hpK_av⟩
        have hside_vs : side v_s = side t₀ := by
          have hev_bool := bool_side_eq_iff_even_length hK₀_bip pK
          rw [hpK_len] at hev_bool
          by_cases hev : Even (s_len - 1)
          · have hv₁_eq : v₁ = t₀ := by simp [v₁, hev]
            rw [hv₁_eq, decide_eq_true hev, beq_iff_eq] at hev_bool; exact hev_bool.symm
          · rw [decide_eq_false hev] at hev_bool
            have hv₁_side_ne : side v₁ ≠ side t₀ := by
              have hv₁_eq : v₁ = if t₀ = x₀ then y₀ else x₀ := by simp [v₁, hev]
              rcases ht₀_xy with htx | hty
              · simp only [hv₁_eq, htx, ↓reduceIte]; exact hside_xy₀.symm
              · have hyx' : y₀ ≠ x₀ := fun h ↦ hside_xy₀ (congrArg side h.symm)
                simp only [hv₁_eq, hty, hyx', ↓reduceIte]; exact hside_xy₀
            have hne1 : side v₁ ≠ side v_s := fun h ↦ by simp [h] at hev_bool
            have hbool_eq : ∀ {a b c : Bool}, a ≠ b → a ≠ c → b = c := by decide
            exact hbool_eq hne1 hv₁_side_ne
        rcases hq₀_spec v_s hside_vs with ⟨_, _, hQ_len, hQ_Lm⟩
        have hv₁_not_cp : ιK v₁ ≠ c₀ ∧ ιK v₁ ≠ bfsParent H.primalGraph r₀ c₀ :=
          hv₁_xy.elim (fun h ↦ h ▸ ⟨hc₀_ne_x₀.symm, hpc₀_ne_x₀.symm⟩)
            (fun h ↦ h ▸ ⟨hc₀_ne_y₀.symm, hpc₀_ne_y₀.symm⟩)
        have hpK_no_cp : ∀ w ∈ pK.support,
            ιK w ≠ c₀ ∧ ιK w ≠ bfsParent H.primalGraph r₀ c₀ := fun w hw ↦
          (hpK_av w hw).elim (fun h ↦ h ▸ hv₁_not_cp) fun hnotB ↦
            ⟨fun hEq ↦ hnotB (mem_union_right _ (mem_filter.mpr ⟨mem_univ _, Or.inl hEq⟩)),
             fun hEq ↦ hnotB (mem_union_right _ (mem_filter.mpr ⟨mem_univ _, Or.inr hEq⟩))⟩
        rcases hmap_path_props pK hpK_path with ⟨hpM_path, hpM_len, hpM_supp, hpM_nd, hpM_nonT⟩
        have hc₀_not_pM : c₀ ∉ (pK.map homK).support := fun hmem ↦ by
          rcases hpM_supp c₀ hmem with ⟨w, hw, hEq⟩; exact (hpK_no_cp w hw).1 hEq.symm
        let P_full : H.primalGraph.Walk c₀ (ιK v_s) := .cons hadj_cv₁ (pK.map homK)
        have hP_full_path : P_full.IsPath := hpM_path.cons hc₀_not_pM
        have he₀_not_pM_wits : e₀.1 ∉ (pK.map homK).darts.map (dartEdgeWitness hlin) := by
          intro hmem; rcases List.mem_iff_getElem.mp hmem with ⟨i, hi, hEqW⟩
          rw [List.length_map] at hi; simp only [List.getElem_map] at hEqW
          let dM := (pK.map homK).darts[i]'hi
          have hdM_snd_in : dM.snd ∈ e₀.1 :=
            hEqW ▸ mem_dartEdgeWitness_of_mem_edge hlin dM (Sym2.mem_mk_right _ _)
          have hi_p : i < pK.darts.length := by rwa [Walk.darts_map, List.length_map] at hi
          let dK := pK.darts[i]'hi_p
          have hdM_eq : dM = homK.mapDart dK := by
            simp only [dM, dK, Walk.darts_map, List.getElem_map]
          have hw₂_tail : dK.snd ∈ pK.support.tail := by
            have hsnd := walk_snd_darts_getElem pK hi_p
            change dK.snd = pK.support.tail[i]'(by
              rw [List.length_tail, Walk.length_support, ← Walk.length_darts]; omega) at hsnd
            rw [hsnd]; exact List.getElem_mem _
          have hw₂_mem : dK.snd ∈ pK.support := List.mem_of_mem_tail hw₂_tail
          have hw₂_ne_v₁ : dK.snd ≠ v₁ := fun hEq ↦
            walk_start_notMem_tail_support hpK_path
              (Eq.mp (congrArg (· ∈ pK.support.tail) hEq) hw₂_tail)
          have hw₂_notB : dK.snd ∉ B_forb := (hpK_av dK.snd hw₂_mem).resolve_left hw₂_ne_v₁
          have hdM_snd_val : dM.snd = ιK dK.snd := by rw [hdM_eq]; rfl
          rw [hdM_snd_val, he₀_verts] at hdM_snd_in
          rcases hdM_snd_in with hEq | hEq | hEq
          · exact hw₂_notB (mem_union_left _ (hιK_inj hEq ▸ mem_insert_self _ _))
          · exact hw₂_notB (mem_union_left _
              (hιK_inj hEq ▸ mem_insert_of_mem (mem_singleton_self _)))
          · exact (hpK_no_cp dK.snd hw₂_mem).1 hEq
        have hP_full_nd : (P_full.darts.map (dartEdgeWitness hlin)).Nodup := by
          dsimp only [P_full]; rw [Walk.darts_cons, List.map_cons, hwit_cv₁, List.nodup_cons]
          exact ⟨he₀_not_pM_wits, hpM_nd⟩
        have hP_full_nonT : ∀ e ∈ P_full.darts.map (dartEdgeWitness hlin),
            e ∉ bfsTreeEdges hlin hconn r₀ := by
          intro e he; dsimp only [P_full] at he
          rw [Walk.darts_cons, List.map_cons, hwit_cv₁, List.mem_cons] at he
          exact he.elim (fun h ↦ h ▸ he_notT e₀) fun he' ↦ (hpM_nonT e he').2
        let Q := hlin.rainbowDetour hconn hc₀_ed (hιK_edist v_s)
        rcases hlin.rainbowDetour_spec hconn hc₀_ed (hιK_edist v_s) with
          ⟨hQ_path, hQ_nd, hQ_tree, _, _⟩
        have hQ_path' : Q.IsPath := hQ_path
        have hcyc : (P_full.append Q.reverse).IsCycle := by
          refine hP_full_path.isCycle_append hQ_path'.reverse (fun z hzP hzQ ↦ ?_) ?_
          · dsimp only [P_full] at hzP; rw [Walk.support_cons, List.tail_cons] at hzP
            rcases hpM_supp z hzP with ⟨w, hw, rfl⟩
            have hzQ_mem : ιK w ∈ Q.support := by
              have := List.mem_of_mem_tail hzQ; rwa [Walk.support_reverse, List.mem_reverse] at this
            rcases hQ_Lm (ιK w) hzQ_mem (hιK_edist w) with hEq_vs | hEq_c | hEq_pc
            · exact walk_start_notMem_tail_support hQ_path'.reverse
                (Eq.mp (congrArg (· ∈ Q.reverse.support.tail) hEq_vs) hzQ)
            · exact (hpK_no_cp w hw).1 hEq_c
            · exact (hpK_no_cp w hw).2 hEq_pc
          · have hQlen : 2 ≤ Q.reverse.length := by
              rw [Walk.length_reverse]
              dsimp only [Q]
              rw [hQ_len]
              exact hq₀_ge2
            have hPlen : 1 ≤ P_full.length := by
              dsimp only [P_full]; rw [Walk.length_cons, hpM_len, hpK_len]; omega
            omega
        have hrainbow : ((P_full.append Q.reverse).darts.map (dartEdgeWitness hlin)).Nodup := by
          rw [darts_map_dartEdgeWitness_append, darts_map_dartEdgeWitness_reverse,
            List.nodup_append]
          refine ⟨hP_full_nd, List.nodup_reverse.mpr hQ_nd, fun e heP b hb hbe ↦ ?_⟩
          subst hbe; rw [List.mem_reverse] at hb; exact hP_full_nonT e heP (hQ_tree e hb)
        exact isBergeFree_iff.mp hfree
          (containsBerge_cycleGraph_of_isCycle hlin (m := 2 * k + 1) (by omega) hcyc
            (by rw [Walk.length_append, Walk.length_reverse, hQ_len]; dsimp only [P_full]
                rw [Walk.length_cons, hpM_len, hpK_len]; omega) hrainbow)
  rcases hind m le_rfl with ⟨w_m, _, hw_m_all⟩
  obtain ⟨x₀⟩ := hT₀_ne
  have hx₀_deg_pos : 0 < K₀.degree x₀ := by have := hK₀_deg x₀; dsimp only [K₀]; omega
  obtain ⟨y₀, hadj_xy₀⟩ := (K₀.degree_pos_iff_exists_adj x₀).mp hx₀_deg_pos
  have hx_eq : ιK x₀ = w_m := by simpa using hw_m_all x₀
  have hy_eq : ιK y₀ = w_m := by simpa using hw_m_all y₀
  exact hadj_xy₀.ne (hιK_inj (hx_eq.trans hy_eq.symm))

/-- **Non-tree subfamily bound below depth `k`**: for `1 ≤ m < k`, every subfamily
`F_edges ⊆ H.edges \ bfsTreeEdges hlin hconn r₀` whose hyperedges each meet
`bfsLayer H.primalGraph r₀ m` in at least two vertices automatically satisfies
`H.primalGraph.edist r₀ c ≤ (k : ℕ∞)` for all `c ∈ e`, and hence
`#F_edges ≤ (4 * k + 8) * #(bfsLayer H.primalGraph r₀ m)`. -/
theorem card_nonTree_subfamily_le_of_lt [Fintype V] [DecidableEq V]
    {H : UniformHypergraph 3 V} (hlin : H.IsLinear) (hconn : H.primalGraph.Connected)
    {k : ℕ} (hk : 2 ≤ k) (hfree : H.IsBergeFree (cycleGraph (2 * k + 1)))
    (r₀ : V) {m : ℕ} (hm1 : 1 ≤ m) (hmk : m < k) {F_edges : Finset (Finset V)}
    (hF_sub : F_edges ⊆ H.edges \ bfsTreeEdges hlin hconn r₀)
    (hF_pair : ∀ e ∈ F_edges, 2 ≤ #(e ∩ bfsLayer H.primalGraph r₀ m)) :
    #F_edges ≤ (4 * k + 8) * #(bfsLayer H.primalGraph r₀ m) := by
  refine card_nonTree_subfamily_le hlin hconn hk hfree r₀ hm1 hmk.le hF_sub hF_pair ?_
  intro e he c hc_e
  have hpos : 0 < #(e ∩ bfsLayer H.primalGraph r₀ m) := by have := hF_pair e he; omega
  rcases card_pos.mp hpos with ⟨x, hx_inter⟩
  rcases mem_inter.mp hx_inter with ⟨hx_e, hx_L⟩
  have hx_ed : H.primalGraph.edist r₀ x = (m : ℕ∞) := mem_bfsLayer_iff.mp hx_L
  by_cases hcx : c = x
  · subst hcx
    rw [hx_ed]
    exact Nat.cast_le.mpr hmk.le
  · have he_H : e ∈ H.edges := (mem_sdiff.mp (hF_sub he)).1
    have hadj : H.primalGraph.Adj x c :=
      primalGraph_adj.mpr ⟨Ne.symm hcx, e, he_H, hx_e, hc_e⟩
    calc H.primalGraph.edist r₀ c
        ≤ H.primalGraph.edist r₀ x + H.primalGraph.edist x c := SimpleGraph.edist_triangle
      _ = (m : ℕ∞) + 1 := by
        rw [hx_ed, SimpleGraph.edist_eq_one_iff_adj.mpr hadj]
      _ ≤ (k : ℕ∞) := by exact_mod_cast (by omega : m + 1 ≤ k)

end NonTreeSubfamily

end PaperLib.UniformHypergraph
