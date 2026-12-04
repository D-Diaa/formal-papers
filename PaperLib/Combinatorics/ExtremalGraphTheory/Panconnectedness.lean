module

public import PaperLib.Combinatorics.ExtremalGraphTheory.LocalPancyclicity

import Mathlib.Data.Fin.Tuple.Sort
import PaperLib.Combinatorics.SimpleGraph.Hamiltonian
import TauCeti.Combinatorics.SimpleGraph.Paths

/-!
# Panconnectedness and Minimum-Degree Edge-Pancyclicity

This module introduces strong panconnectedness (`PaperLib.SimpleGraph.IsPanconnected`) for
finite simple graphs and proves that every finite simple graph $G$ of order $n \ge 3$ with
minimum degree $\delta(G) \ge (n + 2) / 2$ (equivalently `n + 2 ≤ 2 * G.degree v` for all $v$)
is panconnected (`PaperLib.SimpleGraph.isPanconnected_of_minDegree_add_two_le`) and hence
edge-pancyclic (`PaperLib.SimpleGraph.isEdgePancyclic_of_minDegree_add_two_le`). It also
establishes Hamiltonian connectedness between arbitrary distinct vertices under
$\delta(G) \ge (n + 1) / 2$ for $n \ge 4$
(`PaperLib.SimpleGraph.exists_isHamiltonian_walk_between_of_minDegree`) and provides positive and
sharpness witnesses showing that `n + 1 ≤ 2 * δ(G)` does not suffice on `Fin 7`.

## Main declarations

* `PaperLib.SimpleGraph.IsPanconnected`, `PaperLib.SimpleGraph.isPanconnected_def`,
  `PaperLib.SimpleGraph.isPanconnected_iff`, `PaperLib.SimpleGraph.IsPanconnected.mono`,
  `PaperLib.SimpleGraph.Iso.isPanconnected_iff`,
  `PaperLib.SimpleGraph.IsPanconnected.isEdgePancyclic`,
  `PaperLib.SimpleGraph.IsPanconnected.exists_isHamiltonian_walk`: panconnectedness predicate,
  monotonicity, isomorphism invariance, edge-pancyclicity implication, and Hamiltonian paths.
* `PaperLib.SimpleGraph.exists_isHamiltonian_walk_between_of_minDegree`: every graph on
  $n \ge 4$ vertices with $n + 1 \le 2 d(v)$ for all $v$ admits a Hamiltonian path between any
  two distinct vertices.
* `PaperLib.SimpleGraph.isPanconnected_of_minDegree_add_two_le`,
  `PaperLib.SimpleGraph.isEdgePancyclic_of_minDegree_add_two_le`,
  `PaperLib.SimpleGraph.isEdgePancyclic_of_minDegree_ge`: minimum-degree panconnectedness and
  edge-pancyclicity for `n + 2 ≤ 2 * G.degree v`.
* `PaperLib.SimpleGraph.isPanconnected_top_fin4`, `PaperLib.SimpleGraph.k3BarJoinTwoK2Fin7`,
  `PaperLib.SimpleGraph.k3BarJoinTwoK2Fin7_def`, `PaperLib.SimpleGraph.k3BarJoinTwoK2Fin7_adj`,
  `PaperLib.SimpleGraph.degree_k3BarJoinTwoK2Fin7`,
  `PaperLib.SimpleGraph.not_isPancyclicEdge_k3BarJoinTwoK2Fin7_three_four`,
  `PaperLib.SimpleGraph.not_isEdgePancyclic_k3BarJoinTwoK2Fin7`,
  `PaperLib.SimpleGraph.not_isPanconnected_k3BarJoinTwoK2Fin7`: `Fin 4` positive witness and
  `Fin 7` sharpness witness $\overline{K_3} + (K_2 \sqcup K_2)$ with $2\delta = n + 1$.
-/

public section

open Finset Function SimpleGraph

namespace PaperLib.SimpleGraph

/-! ### 1. Panconnectedness predicate and basic API -/

section PanconnectedAPI

/-- A finite simple graph `G` is *(strongly) panconnected* if `3 ≤ Fintype.card V` and for
every pair of distinct vertices `u ≠ v` and every `ℓ` with `2 ≤ ℓ ≤ Fintype.card V - 1`, there is a
path from `u` to `v` in `G` of length `ℓ`. -/
@[expose] def IsPanconnected {V : Type*} [Fintype V] (G : SimpleGraph V) : Prop :=
  3 ≤ Fintype.card V ∧
    ∀ ⦃u v : V⦄, u ≠ v → ∀ ℓ : ℕ, 2 ≤ ℓ → ℓ ≤ Fintype.card V - 1 →
      ∃ p : G.Walk u v, p.IsPath ∧ p.length = ℓ

/-- Definitional expansion of `PaperLib.SimpleGraph.IsPanconnected`. -/
theorem isPanconnected_def {V : Type*} [Fintype V] (G : SimpleGraph V) :
    IsPanconnected G =
      (3 ≤ Fintype.card V ∧
        ∀ ⦃u v : V⦄, u ≠ v → ∀ ℓ : ℕ, 2 ≤ ℓ → ℓ ≤ Fintype.card V - 1 →
          ∃ p : G.Walk u v, p.IsPath ∧ p.length = ℓ) :=
  rfl

/-- Logical characterization of `PaperLib.SimpleGraph.IsPanconnected`. -/
@[grind =]
theorem isPanconnected_iff {V : Type*} [Fintype V] {G : SimpleGraph V} :
    IsPanconnected G ↔
      3 ≤ Fintype.card V ∧
        ∀ ⦃u v : V⦄, u ≠ v → ∀ ℓ : ℕ, 2 ≤ ℓ → ℓ ≤ Fintype.card V - 1 →
          ∃ p : G.Walk u v, p.IsPath ∧ p.length = ℓ :=
  Iff.rfl

/-- Panconnectedness is upward closed under spanning-subgraph inclusion. -/
theorem IsPanconnected.mono {V : Type*} [Fintype V] {G H : SimpleGraph V} (hle : G ≤ H)
    (hG : IsPanconnected G) : IsPanconnected H := by
  obtain ⟨hcard, hpath⟩ := isPanconnected_iff.mp hG
  refine isPanconnected_iff.mpr ⟨hcard, fun u v huv ℓ hℓ2 hℓ_le ↦ ?_⟩
  obtain ⟨p, hp, hlen⟩ := hpath huv ℓ hℓ2 hℓ_le
  exact ⟨p.mapLe hle, hp.mapLe hle, (Walk.length_mapLe hle p).trans hlen⟩

/-- Graph isomorphisms preserve `PaperLib.SimpleGraph.IsPanconnected`. -/
theorem Iso.isPanconnected_iff {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) : IsPanconnected G ↔ IsPanconnected H := by
  have hcard : Fintype.card V = Fintype.card W := e.card_eq
  refine ⟨fun hG ↦ ?_, fun hH ↦ ?_⟩
  · obtain ⟨hc, hp⟩ := PaperLib.SimpleGraph.isPanconnected_iff.mp hG
    refine PaperLib.SimpleGraph.isPanconnected_iff.mpr ⟨hcard ▸ hc, fun u v huv ℓ h2 hle ↦ ?_⟩
    obtain ⟨p, hpp, hlen⟩ := hp (e.symm.injective.ne huv) ℓ h2 (hcard ▸ hle)
    refine ⟨(p.map e.toHom).copy (e.apply_symm_apply u) (e.apply_symm_apply v), ?_, ?_⟩
    · rw [Walk.isPath_copy]
      exact hpp.map e.injective
    · simpa using hlen
  · obtain ⟨hc, hp⟩ := PaperLib.SimpleGraph.isPanconnected_iff.mp hH
    refine PaperLib.SimpleGraph.isPanconnected_iff.mpr ⟨hcard.symm ▸ hc, fun u v huv ℓ h2 hle ↦ ?_⟩
    obtain ⟨p, hpp, hlen⟩ := hp (e.injective.ne huv) ℓ h2 (hcard.symm ▸ hle)
    refine ⟨(p.map e.symm.toHom).copy (e.symm_apply_apply u) (e.symm_apply_apply v), ?_, ?_⟩
    · rw [Walk.isPath_copy]
      exact hpp.map e.symm.injective
    · simpa using hlen

/-- Every panconnected graph is edge-pancyclic. -/
theorem IsPanconnected.isEdgePancyclic {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : IsPanconnected G) : IsEdgePancyclic G := by
  classical
  obtain ⟨hcard, hpath⟩ := isPanconnected_iff.mp hG
  refine isEdgePancyclic_iff.mpr ⟨hcard, fun e he ↦ ?_⟩
  induction e using Sym2.ind with
  | _ u v =>
    have hadj : G.Adj u v := G.mem_edgeSet.mp he
    refine isPancyclicEdge_sym2_iff.mpr ⟨hadj, fun m hm3 hm_le ↦ ?_⟩
    obtain ⟨p, hp, hlen⟩ := hpath hadj.ne (m - 1) (by omega) (by omega)
    have hnotmem : s(u, v) ∉ p.reverse.edges := by
      rw [Walk.edges_reverse, List.mem_reverse, hp.mk_start_mem_edges_iff]
      rintro ⟨hvsnd, hnil⟩
      have h1 : p.getVert 1 = v := by
        cases p with
        | nil => exact (hnil .nil).elim
        | cons _ q => simpa [Walk.getVert_cons] using hvsnd.symm
      have hend := (hp.getVert_eq_end_iff (by omega : 1 ≤ p.length)).mp h1
      omega
    let c : G.Walk u u := Walk.cons hadj p.reverse
    have hc : c.IsCycle := (Walk.cons_isCycle_iff p.reverse hadj).mpr ⟨hp.reverse, hnotmem⟩
    exact ⟨c, hc, by simp [c, hlen]; omega, Walk.edges_cons _ _ ▸ List.mem_cons_self⟩

/-- Every panconnected graph admits a Hamiltonian path between any pair of distinct vertices. -/
theorem IsPanconnected.exists_isHamiltonian_walk {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hG : IsPanconnected G) {u v : V} (huv : u ≠ v) :
    ∃ p : G.Walk u v, p.IsHamiltonian := by
  obtain ⟨hcard, hpath⟩ := isPanconnected_iff.mp hG
  obtain ⟨p, hp, hlen⟩ := hpath huv (Fintype.card V - 1) (by omega) le_rfl
  exact ⟨p, Walk.isHamiltonian_iff_isPath_and_length_eq.mpr ⟨hp, hlen⟩⟩

end PanconnectedAPI

/-! ### 2. Hamiltonian paths between prescribed distinct vertices -/

section PairVertexHamiltonian

private def pairVertexGraph {V : Type*} (G : SimpleGraph V) (u v : V) :
    SimpleGraph (Option V) where
  Adj a b :=
    match a, b with
    | none, some x => x = u ∨ x = v
    | some x, none => x = u ∨ x = v
    | some x, some y => G.Adj x y
    | none, none => False
  symm.symm a b h := by
    cases a <;> cases b <;> simp_all [adj_comm]
  loopless.irrefl a h := by
    cases a <;> simp_all

private instance instDecidableRelPairVertexGraph {V : Type*} (G : SimpleGraph V)
    [DecidableEq V] [DecidableRel G.Adj] (u v : V) :
    DecidableRel (pairVertexGraph G u v).Adj := fun a b ↦ by
  cases a <;> cases b
  · exact isFalse id
  · exact inferInstanceAs (Decidable (_ = u ∨ _ = v))
  · exact inferInstanceAs (Decidable (_ = u ∨ _ = v))
  · exact inferInstanceAs (Decidable (G.Adj _ _))

private lemma degree_pairVertexGraph_none {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u v : V} (huv : u ≠ v) :
    (pairVertexGraph G u v).degree none = 2 := by
  have hset : (pairVertexGraph G u v).neighborFinset none = {some u, some v} := by
    ext x
    rw [mem_neighborFinset, mem_insert, mem_singleton]
    cases x with
    | none =>
      refine iff_of_false (fun h ↦ h) ?_
      rintro (h | h) <;> cases h
    | some y =>
      constructor
      · intro h
        rcases h with rfl | rfl <;> simp
      · rintro (h | h) <;> injection h with h' <;> simp [pairVertexGraph, h']
  rw [← card_neighborFinset_eq_degree, hset, card_pair (Option.some_injective V |>.ne huv)]

private lemma degree_le_pairVertexGraph_some {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (u v x : V) :
    G.degree x ≤ (pairVertexGraph G u v).degree (some x) := by
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
  refine Finset.card_le_card_of_injOn Option.some
    (fun y hy ↦ by
      rw [mem_coe, mem_neighborFinset] at hy ⊢
      exact hy)
    (fun _ _ _ _ h ↦ Option.some_injective V h)

private lemma lift_pairVertexGraph_walk {V : Type*} {G : SimpleGraph V} {u v : V}
    {a b : Option V} (w : (pairVertexGraph G u v).Walk a b) (hw : none ∉ w.support) :
    ∃ (x y : V) (_ : a = some x) (_ : b = some y) (p : G.Walk x y),
      p.support.map Option.some = w.support := by
  induction w with
  | @nil a =>
    cases a with
    | none => exact (hw (by simp)).elim
    | some x => exact ⟨x, x, rfl, rfl, .nil, rfl⟩
  | @cons a _ _ hadj w' ih =>
    have ha_ne : a ≠ none := fun h ↦ hw (by simp [h])
    obtain ⟨x₀, y, rfl, rfl, p', hp'⟩ := ih fun h ↦ hw (by simp [h])
    cases a with
    | none => exact (ha_ne rfl).elim
    | some x =>
      have hadj' : G.Adj x x₀ := hadj
      exact ⟨x, y, rfl, rfl, .cons hadj' p', by
        rw [Walk.support_cons, Walk.support_cons, List.map_cons, hp']⟩

/-- Any finite simple graph on `n ≥ 4` vertices with `n + 1 ≤ 2 * G.degree x` for all `x` admits a
Hamiltonian path between any pair of distinct vertices. -/
theorem exists_isHamiltonian_walk_between_of_minDegree {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hn : 4 ≤ Fintype.card V)
    (hdeg : ∀ x : V, Fintype.card V + 1 ≤ 2 * G.degree x) {u v : V} (huv : u ≠ v) :
    ∃ p : G.Walk u v, p.IsHamiltonian := by
  let H := pairVertexGraph G u v
  let N := Fintype.card (Option V)
  have hN : N = Fintype.card V + 1 := Fintype.card_option
  have hN5 : 5 ≤ N := by omega
  let e₀ : Fin N ≃ Option V := (Fintype.equivFin (Option V)).symm
  let perm := Tuple.sort fun i ↦ H.degree (e₀ i)
  let w : Fin N ≃ Option V := perm.trans e₀
  have hw_mono : Monotone fun i ↦ H.degree (w i) := Tuple.monotone_sort fun i ↦ H.degree (e₀ i)
  have hdeg_some : ∀ x : V, (Fintype.card V + 2) / 2 ≤ H.degree (some x) := fun x ↦ by
    have h1 := hdeg x
    have h2 : G.degree x ≤ H.degree (some x) := degree_le_pairVertexGraph_some u v x
    omega
  have hdeg_ge_two : ∀ a : Option V, 2 ≤ H.degree a := fun a ↦ by
    cases a with
    | none =>
      have hnone : H.degree none = 2 := degree_pairVertexGraph_none huv
      omega
    | some x => have := hdeg_some x; omega
  have hdeg_ge_k : ∀ k : Fin N, 1 ≤ k.val → (Fintype.card V + 2) / 2 ≤ H.degree (w k) := by
    intro k hk1
    by_contra! hlt
    let S : Finset (Fin N) := univ.filter fun j ↦ j.val ≤ k.val
    have hS_card : 2 ≤ #S := by
      let i₀ : Fin N := ⟨0, by omega⟩
      let i₁ : Fin N := ⟨1, by omega⟩
      have hi₀₁ : i₀ ≠ i₁ := fun h ↦ by
        have := congrArg Fin.val h; simp [i₀, i₁] at this
      have hsub : {i₀, i₁} ⊆ S := by
        intro j hj
        rw [mem_insert, mem_singleton] at hj
        rw [mem_filter]
        rcases hj with rfl | rfl
        · exact ⟨mem_univ _, by simp [i₀]⟩
        · exact ⟨mem_univ _, by simpa [i₁] using hk1⟩
      exact le_trans (by rw [card_pair hi₀₁]) (card_le_card hsub)
    have hS_none : ∃ j ∈ S, w j ≠ none := by
      by_contra! hall
      have hle1 : #S ≤ 1 := Finset.card_le_one.mpr fun a ha b hb ↦
        w.injective ((hall a ha).trans (hall b hb).symm)
      omega
    obtain ⟨j, hjS, hjne⟩ := hS_none
    obtain ⟨x, hwx⟩ := Option.ne_none_iff_exists'.mp hjne
    have hj_le : H.degree (w j) ≤ H.degree (w k) :=
      hw_mono (Fin.mk_le_mk.mpr (mem_filter.mp hjS).2)
    have hx := hdeg_some x
    rw [← hwx] at hx
    omega
  have hH_ham : H.IsHamiltonian := by
    refine isHamiltonian_of_posa w (by omega) hw_mono ?_ ?_
    · intro k hk
      by_cases hk0 : k.val = 0
      · rw [hk0]
        exact hdeg_ge_two (w k)
      · have hk1 : 1 ≤ k.val := Nat.one_le_iff_ne_zero.mpr hk0
        have := hdeg_ge_k k hk1
        omega
    · intro k hk
      have hk1 : 1 ≤ k.val + 1 := by omega
      have := hdeg_ge_k ⟨k.val + 1, val_add_one_lt_of_two_mul_eq_sub_one hk⟩ hk1
      omega
  have : Nontrivial (Option V) := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨c, hc⟩ := hH_ham.exists_isHamiltonianCycle none
  have hlen_c : c.length = Fintype.card V + 1 := by rw [hc.length_eq, Fintype.card_option]
  cases c with
  | nil => simp at hlen_c
  | @cons _ s _ h1 w' =>
    have hpath_w' : w'.IsPath := ((Walk.cons_isCycle_iff w' h1).mp hc.isCycle).1
    have hlen_w' : w'.length = Fintype.card V := by
      rw [Walk.length_cons] at hlen_c; omega
    have hw'_nil : ¬ w'.Nil := by rw [Walk.not_nil_iff_lt_length, hlen_w']; omega
    let q := w'.dropLast
    have hnone_not_mem : none ∉ q.support := fun hmem ↦ by
      have hnd := hpath_w'.support_nodup
      rw [← w'.support_dropLast_concat hw'_nil, List.nodup_append'] at hnd
      exact hnd.2.2 hmem (List.mem_singleton_self none)
    obtain ⟨a, b, ha, hb, p, hp_supp⟩ := lift_pairVertexGraph_walk q hnone_not_mem
    have hpath_q : w'.dropLast.IsPath := hpath_w'.dropLast
    have hp_path : p.IsPath := Walk.isPath_def p |>.mpr
      (List.Nodup.of_map Option.some (hp_supp.symm ▸ hpath_q.support_nodup))
    have hp_len : p.length = Fintype.card V - 1 := by
      have hls := congrArg List.length hp_supp
      rw [List.length_map, Walk.length_support, Walk.length_support, Walk.length_dropLast,
        hlen_w'] at hls
      omega
    have hadj_none_a : H.Adj none (some a) := ha ▸ h1
    have hadj_none_b : H.Adj none (some b) := (hb ▸ w'.adj_penultimate hw'_nil).symm
    have hab_ne : a ≠ b := by
      intro rfl
      have hlen0 : p.length = 0 := by
        have h0 : p.getVert 0 = p.getVert p.length := by simp
        exact (hp_path.getVert_injOn (Nat.zero_le _) (le_refl p.length) h0).symm
      omega
    have ha_uv : a = u ∨ a = v := hadj_none_a
    have hb_uv : b = u ∨ b = v := hadj_none_b
    rcases ha_uv with rfl | rfl
    · rcases hb_uv with rfl | rfl
      · exact (hab_ne rfl).elim
      · exact ⟨p, Walk.isHamiltonian_iff_isPath_and_length_eq.mpr ⟨hp_path, hp_len⟩⟩
    · rcases hb_uv with rfl | rfl
      · exact ⟨p.reverse, Walk.isHamiltonian_iff_isPath_and_length_eq.mpr
          ⟨hp_path.reverse, by simpa using hp_len⟩⟩
      · exact (hab_ne rfl).elim

end PairVertexHamiltonian

/-! ### 3. Short paths, induced subgraphs, and path splicing -/

section SmallAndSplicing

private lemma exists_isPath_two_of_minDegree {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hn : 4 ≤ Fintype.card V)
    (hdeg : ∀ x : V, Fintype.card V + 2 ≤ 2 * G.degree x) {u v : V} (huv : u ≠ v) :
    ∃ p : G.Walk u v, p.IsPath ∧ p.length = 2 := by
  classical
  let A : Finset V := G.neighborFinset u \ {v}
  let B : Finset V := G.neighborFinset v \ {u}
  have hsub : A ∪ B ⊆ univ \ ({u, v} : Finset V) := by
    intro w hw
    simp only [mem_sdiff, mem_univ, true_and, mem_insert, mem_singleton, not_or]
    rcases mem_union.mp hw with hwA | hwB
    · rw [mem_sdiff, mem_neighborFinset, mem_singleton] at hwA
      exact ⟨(G.ne_of_adj hwA.1).symm, hwA.2⟩
    · rw [mem_sdiff, mem_neighborFinset, mem_singleton] at hwB
      exact ⟨hwB.2, (G.ne_of_adj hwB.1).symm⟩
  have hcard_target : #(univ \ ({u, v} : Finset V)) = Fintype.card V - 2 := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, card_pair huv]
  have hA : G.degree u - 1 ≤ #A := by
    have hle : #(G.neighborFinset u) ≤ #A + #({v} : Finset V) := card_le_card_sdiff_add_card
    rw [card_singleton, card_neighborFinset_eq_degree] at hle
    omega
  have hB : G.degree v - 1 ≤ #B := by
    have hle : #(G.neighborFinset v) ≤ #B + #({u} : Finset V) := card_le_card_sdiff_add_card
    rw [card_singleton, card_neighborFinset_eq_degree] at hle
    omega
  have hdu := hdeg u
  have hdv := hdeg v
  have hinter_pos : 0 < #(A ∩ B) := by
    have hunion : #(A ∪ B) ≤ Fintype.card V - 2 := (card_le_card hsub).trans_eq hcard_target
    have hsum := card_union_add_card_inter A B
    omega
  obtain ⟨w, hw⟩ := Finset.card_pos.mp hinter_pos
  rw [mem_inter, mem_sdiff, mem_sdiff, mem_neighborFinset, mem_neighborFinset,
    mem_singleton, mem_singleton] at hw
  have huw : u ≠ w := G.ne_of_adj hw.1.1
  let p : G.Walk u v := Walk.cons hw.1.1 (Walk.cons hw.2.1.symm .nil)
  refine ⟨p, ?_, rfl⟩
  rw [Walk.cons_isPath_iff, Walk.cons_isPath_iff]
  simp [huw, hw.1.2, huv]

private lemma exists_isPath_three_of_minDegree {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hn : 4 ≤ Fintype.card V)
    (hdeg : ∀ x : V, Fintype.card V + 2 ≤ 2 * G.degree x) {u v : V} (huv : u ≠ v) :
    ∃ p : G.Walk u v, p.IsPath ∧ p.length = 3 := by
  classical
  let A : Finset V := G.neighborFinset u \ {v}
  let B : Finset V := G.neighborFinset v \ {u}
  have hA : G.degree u - 1 ≤ #A := by
    have hle : #(G.neighborFinset u) ≤ #A + #({v} : Finset V) := card_le_card_sdiff_add_card
    rw [card_singleton, card_neighborFinset_eq_degree] at hle
    omega
  have hB : G.degree v - 1 ≤ #B := by
    have hle : #(G.neighborFinset v) ≤ #B + #({u} : Finset V) := card_le_card_sdiff_add_card
    rw [card_singleton, card_neighborFinset_eq_degree] at hle
    omega
  have hdu := hdeg u
  have hdv := hdeg v
  have hex : ∃ x ∈ A, ∃ y ∈ B, x ≠ y ∧ G.Adj x y := by
    by_contra! hno
    have hA_ne : A.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨x, hxA⟩ := hA_ne
    have hdisj : Disjoint (G.neighborFinset x) B := by
      rw [Finset.disjoint_left]
      intro y hyN hyB
      rw [mem_neighborFinset] at hyN
      by_cases hxy : x = y
      · subst hxy; exact G.loopless.irrefl x hyN
      · exact hno x hxA y hyB hxy hyN
    have hle : #(G.neighborFinset x) + #B ≤ Fintype.card V := by
      rw [← card_union_of_disjoint hdisj]
      exact (card_le_univ _).trans_eq card_univ
    rw [card_neighborFinset_eq_degree] at hle
    have hdx := hdeg x
    omega
  obtain ⟨x, hxA, y, hyB, hxy, hadj_xy⟩ := hex
  rw [mem_sdiff, mem_neighborFinset, mem_singleton] at hxA hyB
  have hux : u ≠ x := G.ne_of_adj hxA.1
  have hyu : y ≠ u := hyB.2
  have hyv : y ≠ v := G.ne_of_adj hyB.1.symm
  let p : G.Walk u v := Walk.cons hxA.1 (Walk.cons hadj_xy (Walk.cons hyB.1.symm .nil))
  refine ⟨p, ?_, rfl⟩
  rw [Walk.cons_isPath_iff, Walk.cons_isPath_iff, Walk.cons_isPath_iff]
  simp [hux, hxA.2, hxy, hyu.symm, hyv, huv]

private lemma exists_isPath_sub_two_of_minDegree {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hn : 5 ≤ Fintype.card V)
    (hdeg : ∀ x : V, Fintype.card V + 2 ≤ 2 * G.degree x) {u v : V} (huv : u ≠ v) :
    ∃ p : G.Walk u v, p.IsPath ∧ p.length = Fintype.card V - 2 := by
  classical
  have hrem : (univ \ ({u, v} : Finset V)).Nonempty := Finset.card_pos.mp <| by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, card_pair huv]; omega
  obtain ⟨w, hw⟩ := hrem
  simp only [mem_sdiff, mem_univ, true_and, mem_insert, mem_singleton, not_or] at hw
  let V' := {x : V // x ≠ w}
  let G' : SimpleGraph V' := G.induce {x : V | x ≠ w}
  have hcardV' : Fintype.card V' = Fintype.card V - 1 := by
    have hset : (univ.erase w : Finset V).card = Fintype.card V - 1 := by
      rw [card_erase_of_mem (mem_univ w), card_univ]
    rw [← hset]
    refine Fintype.card_of_subtype (univ.erase w) fun x ↦ by simp
  have hV'4 : 4 ≤ Fintype.card V' := by omega
  have hdegG' : ∀ x : V', Fintype.card V' + 1 ≤ 2 * G'.degree x := fun x ↦ by
    have hmap : (G.neighborFinset x.1).erase w ⊆
        (G'.neighborFinset x).map ⟨Subtype.val, Subtype.val_injective⟩ := by
      intro z hz
      rw [mem_erase, mem_neighborFinset] at hz
      rw [mem_map]
      exact ⟨⟨z, hz.1⟩, by rw [mem_neighborFinset]; exact hz.2, rfl⟩
    have hcard_le : G.degree x.1 - 1 ≤ G'.degree x := by
      rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree, ← card_map
        ⟨Subtype.val, Subtype.val_injective⟩]
      have her : G.degree x.1 - 1 ≤ #((G.neighborFinset x.1).erase w) := by
        rw [← card_neighborFinset_eq_degree]
        have hsub : G.neighborFinset x.1 ⊆ insert w ((G.neighborFinset x.1).erase w) := by
          intro z hz
          by_cases hzw : z = w
          · subst hzw; simp
          · simp [hzw, hz]
        have hle := (card_le_card hsub).trans (card_insert_le _ _)
        omega
      exact her.trans (card_le_card hmap)
    have hdx := hdeg x.1
    omega
  let u' : V' := ⟨u, Ne.symm hw.1⟩
  let v' : V' := ⟨v, Ne.symm hw.2⟩
  have hu'v' : u' ≠ v' := fun h ↦ huv (congrArg Subtype.val h)
  obtain ⟨p', hp'⟩ := exists_isHamiltonian_walk_between_of_minDegree hV'4 hdegG' hu'v'
  let f : G' →g G := (Embedding.induce {x : V | x ≠ w}).toHom
  have hu' : f u' = u := rfl
  have hv' : f v' = v := rfl
  refine ⟨(p'.map f).copy hu' hv', ?_, ?_⟩
  · rw [Walk.isPath_copy]; exact hp'.isPath.map Subtype.val_injective
  · rw [Walk.length_copy, Walk.length_map, hp'.length_eq, hcardV']; omega

private lemma splice_walk {V : Type*} {G : SimpleGraph V} {u v : V} (P : G.Walk u v)
    (hP : P.IsPath) {i j : ℕ} (hij : i < j) (hj : j ≤ P.length) {y₁ y₂ : V}
    (Q : G.Walk y₁ y₂) (hQ : Q.IsPath)
    (hQP : Q.support.Disjoint P.support)
    (h1 : G.Adj (P.getVert i) y₁) (h2 : G.Adj y₂ (P.getVert j)) :
    ∃ W : G.Walk u v, W.IsPath ∧ W.length = P.length - (j - i) + Q.length + 2 := by
  let P₁ := P.take i
  let P₂ := P.drop j
  have hP₁ : P₁.IsPath := hP.take i
  have hP₂ : P₂.IsPath := hP.drop j
  have hP₁P₂ : P₁.support.Disjoint P₂.support := by
    have hnd := hP.support_nodup
    rw [← List.take_append_drop j P.support, List.nodup_append'] at hnd
    intro x hx₁ hx₂
    rw [Walk.support_take] at hx₁
    rw [Walk.drop_support_eq_support_drop_min, Nat.min_eq_left hj] at hx₂
    have hx_take : x ∈ P.support.take j := List.take_subset_take_left _ (by omega) hx₁
    exact hnd.2.2 hx_take hx₂
  have hQP₁ : Q.support.Disjoint P₁.support := fun x hxQ hx₁ ↦
    hQP hxQ ((Walk.support_take P i ▸ List.take_subset _ _) hx₁)
  have hQP₂ : Q.support.Disjoint P₂.support := fun x hxQ hx₂ ↦
    hQP hxQ ((Walk.drop_support_eq_support_drop_min P j ▸ List.drop_subset _ _) hx₂)
  let R : G.Walk y₂ v := Walk.cons h2 P₂
  have hR : R.IsPath := by
    rw [Walk.cons_isPath_iff]
    exact ⟨hP₂, fun hmem ↦ hQP₂ Q.end_mem_support hmem⟩
  let S : G.Walk y₁ v := Q.append R
  have hS : S.IsPath := by
    rw [Walk.isPath_append]
    refine ⟨hQ, ?_, ?_⟩
    · simpa [R] using hP₂
    · intro x hxQ hxR
      simp only [R, Walk.support_cons, List.tail_cons] at hxR
      exact hQP₂ hxQ hxR
  let T : G.Walk (P.getVert i) v := Walk.cons h1 S
  have hT : T.IsPath := by
    rw [Walk.cons_isPath_iff]
    refine ⟨hS, fun hmem ↦ ?_⟩
    rw [Walk.mem_support_append_iff] at hmem
    rcases hmem with hmemQ | hmemR
    · exact hQP hmemQ (Walk.getVert_mem_support P i)
    · simp only [R, Walk.support_cons, List.mem_cons] at hmemR
      rcases hmemR with rfl | hmem₂
      · exact hQP Q.end_mem_support (Walk.getVert_mem_support P i)
      · exact hP₁P₂ P₁.end_mem_support hmem₂
  let W : G.Walk u v := P₁.append T
  have hW : W.IsPath := by
    rw [Walk.isPath_append]
    refine ⟨hP₁, by simpa [T] using hS, fun x hx₁ hxS ↦ ?_⟩
    simp only [T, Walk.support_cons, List.tail_cons] at hxS
    rw [Walk.mem_support_append_iff] at hxS
    rcases hxS with hxQ | hxR
    · exact hQP₁ hxQ hx₁
    · simp only [R, Walk.support_cons, List.mem_cons] at hxR
      rcases hxR with rfl | hx₂
      · exact hQP₁ Q.end_mem_support hx₁
      · exact hP₁P₂ hx₁ hx₂
  refine ⟨W, hW, ?_⟩
  simp only [W, P₁, T, S, R, P₂, Walk.length_append, Walk.length_cons, Walk.take_length,
    Walk.drop_length]
  rw [Nat.min_eq_left (by omega : i ≤ P.length)]
  omega

end SmallAndSplicing

/-! ### 4. Consecutive-free set bounds and gap-counting lemma -/

section GapCounting

private lemma card_no_consec_range_le (m : ℕ) :
    ∀ S : Finset ℕ, (∀ i ∈ S, i < m) → (∀ i ∈ S, i + 1 ∉ S) → 2 * #S ≤ m + 1 := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro S hSm hnc
    match m with
    | 0 =>
      have : S = ∅ := eq_empty_iff_forall_notMem.mpr fun i hi ↦ by have := hSm i hi; omega
      simp [this]
    | 1 =>
      have hsub : S ⊆ {0} := fun i hi ↦ by rw [mem_singleton]; have := hSm i hi; omega
      have := card_le_card hsub
      simp only [card_singleton] at this
      omega
    | m + 2 =>
      let S₁ := S ∩ range m
      let S₂ := S ∩ {m, m + 1}
      have hS₁ : 2 * #S₁ ≤ m + 1 :=
        ih m (by omega) S₁ (fun i hi ↦ mem_range.mp (mem_inter.mp hi).2)
          (fun i hi hhi ↦ hnc i (mem_inter.mp hi).1 (mem_inter.mp hhi).1)
      have hS₂ : #S₂ ≤ 1 := by
        rw [card_le_one]
        intro a ha b hb
        rw [mem_inter, mem_insert, mem_singleton] at ha hb
        rcases ha with ⟨ha1, rfl | rfl⟩ <;> rcases hb with ⟨hb1, rfl | rfl⟩
        · rfl
        · exact (hnc _ ha1 hb1).elim
        · exact (hnc _ hb1 ha1).elim
        · rfl
      have hcov : S = S₁ ∪ S₂ := by
        ext i
        simp only [S₁, S₂, mem_union, mem_inter, mem_range, mem_insert, mem_singleton]
        constructor
        · intro hi
          have := hSm i hi
          rcases (by omega : i < m ∨ i = m ∨ i = m + 1) with h | h | h
          · exact .inl ⟨hi, h⟩
          · exact .inr ⟨hi, .inl h⟩
          · exact .inr ⟨hi, .inr h⟩
        · rintro (⟨hi, _⟩ | ⟨hi, _⟩) <;> exact hi
      have hcard_le : #S ≤ #S₁ + #S₂ := by rw [hcov]; exact card_union_le _ _
      omega

private lemma card_no_consec_Icc_le {a b : ℕ} (hab : a ≤ b) {S : Finset ℕ}
    (hS : ∀ i ∈ S, a ≤ i ∧ i ≤ b) (hnc : ∀ i ∈ S, i + 1 ∉ S) :
    2 * #S ≤ b - a + 2 := by
  have := card_no_consec_range_le (b - a + 1) (S.image (· - a))
    (fun j hj ↦ by
      rw [mem_image] at hj
      obtain ⟨i, hi, rfl⟩ := hj
      have := hS i hi
      omega)
    (fun j hj hjp1 ↦ by
      rw [mem_image] at hj hjp1
      obtain ⟨i₁, hi₁, rfl⟩ := hj
      obtain ⟨i₂, hi₂, heq⟩ := hjp1
      have h1 := hS i₁ hi₁
      have h2 := hS i₂ hi₂
      have heq' : i₂ = i₁ + 1 := by omega
      exact hnc i₁ hi₁ (heq' ▸ hi₂))
  have hinj : Set.InjOn (· - a) (S : Set ℕ) := fun x hx y hy hxy ↦ by
    have hx' := hS x hx
    have hy' := hS y hy
    dsimp only at hxy
    omega
  rwa [card_image_of_injOn hinj] at this

private lemma card_no_consec_odd_eq_even (k : ℕ) :
    ∀ S : Finset ℕ, (∀ i ∈ S, i < 2 * k + 1) → (∀ i ∈ S, i + 1 ∉ S) →
      2 * #S = 2 * k + 2 → ∀ i < 2 * k + 1, i ∈ S ↔ Even i := by
  induction k with
  | zero =>
    intro S hSm _ hcard i hi
    have hS1 : #S = 1 := by omega
    obtain ⟨a, rfl⟩ := card_eq_one.mp hS1
    have ha0 : a = 0 := by have := hSm a (mem_singleton_self a); omega
    subst ha0
    have hi0 : i = 0 := by omega
    subst hi0
    simp
  | succ k ih =>
    intro S hSm hnc hcard i hi
    let S₁ := S ∩ range (2 * k + 1)
    let S₂ := S ∩ {2 * k + 1, 2 * k + 2}
    have hS₁_le : 2 * #S₁ ≤ 2 * k + 2 :=
      card_no_consec_range_le (2 * k + 1) S₁
        (fun x hx ↦ mem_range.mp (mem_inter.mp hx).2)
        (fun x hx hxp1 ↦ hnc x (mem_inter.mp hx).1 (mem_inter.mp hxp1).1)
    have hS₂_le : #S₂ ≤ 1 := by
      rw [card_le_one]
      intro a ha b hb
      rw [mem_inter, mem_insert, mem_singleton] at ha hb
      rcases ha.2 with rfl | rfl <;> rcases hb.2 with rfl | rfl
      · rfl
      · exact (hnc (2 * k + 1) ha.1 (by simpa using hb.1)).elim
      · exact (hnc (2 * k + 1) hb.1 (by simpa using ha.1)).elim
      · rfl
    have hcov : S = S₁ ∪ S₂ := by
      ext x
      simp only [S₁, S₂, mem_union, mem_inter, mem_range, mem_insert, mem_singleton]
      constructor
      · intro hx
        have := hSm x hx
        rcases (by omega : x < 2 * k + 1 ∨ x = 2 * k + 1 ∨ x = 2 * k + 2) with h | h | h
        · exact .inl ⟨hx, h⟩
        · exact .inr ⟨hx, .inl h⟩
        · exact .inr ⟨hx, .inr h⟩
      · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
    have hdisj : Disjoint S₁ S₂ := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rw [mem_inter, mem_range] at hx1
      rw [mem_inter, mem_insert, mem_singleton] at hx2
      omega
    have hsum : #S = #S₁ + #S₂ := by rw [hcov, card_union_of_disjoint hdisj]
    have hS₁_eq : 2 * #S₁ = 2 * k + 2 := by omega
    have hS₂_eq : #S₂ = 1 := by omega
    have ihS₁ := ih S₁ (fun x hx ↦ mem_range.mp (mem_inter.mp hx).2)
      (fun x hx hxp1 ↦ hnc x (mem_inter.mp hx).1 (mem_inter.mp hxp1).1) hS₁_eq
    have h2k_in : 2 * k ∈ S :=
      (mem_inter.mp ((ihS₁ (2 * k) (by omega)).mpr ⟨k, by omega⟩)).1
    have h2kp1_not : 2 * k + 1 ∉ S := hnc (2 * k) h2k_in
    have h2kp2_in : 2 * k + 2 ∈ S := by
      obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hS₂_eq
      have hx_mem : x ∈ S₂ := hx ▸ mem_singleton_self x
      rw [mem_inter, mem_insert, mem_singleton] at hx_mem
      rcases hx_mem.2 with rfl | rfl
      · exact (h2kp1_not hx_mem.1).elim
      · exact hx_mem.1
    rcases Nat.lt_or_ge i (2 * k + 1) with hi_lt | hi_ge
    · constructor
      · intro hiS
        exact (ihS₁ i hi_lt).mp (mem_inter.mpr ⟨hiS, mem_range.mpr hi_lt⟩)
      · intro hev
        exact (mem_inter.mp ((ihS₁ i hi_lt).mpr hev)).1
    · rcases (by omega : i = 2 * k + 1 ∨ i = 2 * k + 2) with rfl | rfl
      · simp [h2kp1_not]
      · simp [h2kp2_in, show Even (2 * k + 2) from ⟨k + 1, by omega⟩]

private lemma card_no_consec_Icc_le_zero {a b : ℕ} (hba : b < a) {S : Finset ℕ}
    (hS : ∀ i ∈ S, a ≤ i ∧ i ≤ b) : #S = 0 := by
  have : S = ∅ := eq_empty_iff_forall_notMem.mpr fun i hi ↦ by have := hS i hi; omega
  simp [this]

private lemma no_gap_avoiding_sets_aux {ℓ d : ℕ} (hd : 4 ≤ d) (hld : d + 2 ≤ ℓ)
    {A₁ A₂ : Finset ℕ}
    (hA₁_sub : ∀ i ∈ A₁, i < ℓ) (hA₂_sub : ∀ j ∈ A₂, j < ℓ)
    (hA₁_nc : ∀ i ∈ A₁, i + 1 ∉ A₁) (hA₂_nc : ∀ j ∈ A₂, j + 1 ∉ A₂)
    (hA₁_lb : ℓ - d + 4 ≤ 2 * #A₁) (hA₂_lb : ℓ - d + 4 ≤ 2 * #A₂)
    (hA₁_3 : 3 ≤ #A₁) (hA₂_3 : 3 ≤ #A₂)
    (havoid : ∀ i ∈ A₁, ∀ j ∈ A₂, (i ≤ j + 1 ∧ j ≤ i + 1) ∨ (i + d + 1 ≤ j ∨ j + d + 1 ≤ i))
    (ha₀_le_b₀ : A₁.min' (Finset.card_pos.mp (by omega)) ≤
      A₂.min' (Finset.card_pos.mp (by omega))) : False := by
  have hA₁_ne : A₁.Nonempty := Finset.card_pos.mp (by omega)
  have hA₂_ne : A₂.Nonempty := Finset.card_pos.mp (by omega)
  let a₀ := A₁.min' hA₁_ne
  let a₁ := A₁.max' hA₁_ne
  let b₀ := A₂.min' hA₂_ne
  let b₁ := A₂.max' hA₂_ne
  have ha₀_mem : a₀ ∈ A₁ := A₁.min'_mem hA₁_ne
  have ha₁_mem : a₁ ∈ A₁ := A₁.max'_mem hA₁_ne
  have hb₀_mem : b₀ ∈ A₂ := A₂.min'_mem hA₂_ne
  have hb₁_mem : b₁ ∈ A₂ := A₂.max'_mem hA₂_ne
  have ha₀_le : ∀ x ∈ A₁, a₀ ≤ x := fun x hx ↦ A₁.min'_le x hx
  have ha₁_ge : ∀ x ∈ A₁, x ≤ a₁ := fun x hx ↦ A₁.le_max' x hx
  have hb₀_le : ∀ y ∈ A₂, b₀ ≤ y := fun y hy ↦ A₂.min'_le y hy
  have hb₁_ge : ∀ y ∈ A₂, y ≤ b₁ := fun y hy ↦ A₂.le_max' y hy
  have ha₁_lt : a₁ < ℓ := hA₁_sub a₁ ha₁_mem
  have hb₁_lt : b₁ < ℓ := hA₂_sub b₁ hb₁_mem
  have hspan : ∀ (X Y : Finset ℕ), (∀ x ∈ X, x < ℓ) → (∀ y ∈ Y, y < ℓ) →
      (∀ x ∈ X, x + 1 ∉ X) → (∀ y ∈ Y, y + 1 ∉ Y) →
      3 ≤ #X → ℓ - d + 4 ≤ 2 * #Y →
      (∀ x ∈ X, ∀ y ∈ Y, (x ≤ y + 1 ∧ y ≤ x + 1) ∨ (x + d + 1 ≤ y ∨ y + d + 1 ≤ x)) →
      ∀ (hX : X.Nonempty), X.min' hX + d + 1 ≤ X.max' hX := by
    intro X Y hXsub hYsub hXnc hYnc hX3 hYlb hXY hX
    by_contra! hle
    let x₀ := X.min' hX
    let x₁ := X.max' hX
    have hx₀_mem : x₀ ∈ X := X.min'_mem hX
    have hx₁_mem : x₁ ∈ X := X.max'_mem hX
    have h4 : x₀ + 4 ≤ x₁ := by
      have hlt : ({x₀, x₁} : Finset ℕ).card < #X := Finset.card_le_two.trans_lt hX3
      obtain ⟨m, hmX, hmnot⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
      simp only [mem_insert, mem_singleton, not_or] at hmnot
      have hge₀ : x₀ ≤ m := X.min'_le m hmX
      have hle₁ : m ≤ x₁ := X.le_max' m hmX
      have hm_ne1 : m ≠ x₀ + 1 := fun h ↦ hXnc x₀ hx₀_mem (h ▸ hmX)
      have hx₁_ne : x₁ ≠ m + 1 := fun h ↦ hXnc m hmX (h ▸ hx₁_mem)
      omega
    have hYsplit : ∀ y ∈ Y, y + d + 1 ≤ x₁ ∨ x₀ + d + 1 ≤ y := fun y hy ↦ by
      have c0 := hXY x₀ hx₀_mem y hy
      have c1 := hXY x₁ hx₁_mem y hy
      omega
    let YL := Y.filter fun y ↦ y + d + 1 ≤ x₁
    let YR := Y.filter fun y ↦ x₀ + d + 1 ≤ y
    have hY_cov : #Y ≤ #YL + #YR := by
      calc #Y = #(YL ∪ YR) := by
            congr 1; ext y; simp only [YL, YR, mem_union, mem_filter]
            exact ⟨fun hy ↦ (hYsplit y hy).elim (fun h ↦ .inl ⟨hy, h⟩) (fun h ↦ .inr ⟨hy, h⟩),
              fun h ↦ h.elim And.left And.left⟩
        _ ≤ #YL + #YR := card_union_le _ _
    have hYL_bound : 2 * #YL ≤ if d + 1 ≤ x₁ then x₁ - d + 1 else 0 := by
      split_ifs with hdx
      · exact card_no_consec_Icc_le (a := 0) (b := x₁ - d - 1) (Nat.zero_le _)
          (fun y hy ↦ ⟨Nat.zero_le _, by have := (mem_filter.mp hy).2; omega⟩)
          (fun y hy hyp1 ↦ hYnc y (mem_filter.mp hy).1 (mem_filter.mp hyp1).1) |>.trans
          (by omega)
      · have : #YL = 0 := card_no_consec_Icc_le_zero (a := 1) (b := 0) (by omega) fun y hy ↦ by
          have := (mem_filter.mp hy).2; omega
        omega
    have hYR_bound : 2 * #YR ≤ if x₀ + d + 1 < ℓ then ℓ - x₀ - d else 0 := by
      split_ifs with hx0d
      · exact card_no_consec_Icc_le (a := x₀ + d + 1) (b := ℓ - 1) (by omega)
          (fun y hy ↦ ⟨(mem_filter.mp hy).2, by have := hYsub y (mem_filter.mp hy).1; omega⟩)
          (fun y hy hyp1 ↦ hYnc y (mem_filter.mp hy).1 (mem_filter.mp hyp1).1) |>.trans
          (by omega)
      · have : #YR = 0 := card_no_consec_Icc_le_zero (a := 1) (b := 0) (by omega) fun y hy ↦ by
          have := (mem_filter.mp hy).2; have := hYsub y (mem_filter.mp hy).1; omega
        omega
    have hx₁_lt : x₁ < ℓ := hXsub x₁ hx₁_mem
    have hsum_le : 2 * #Y ≤ ℓ - d + 1 := by
      split_ifs at hYL_bound hYR_bound with hdx hx0d <;> omega
    omega
  have ha_span : a₀ + d + 1 ≤ a₁ :=
    hspan A₁ A₂ hA₁_sub hA₂_sub hA₁_nc hA₂_nc hA₁_3 hA₂_lb havoid hA₁_ne
  have hb_span : b₀ + d + 1 ≤ b₁ :=
    hspan A₂ A₁ hA₂_sub hA₁_sub hA₂_nc hA₁_nc hA₂_3 hA₁_lb
      (fun y hy x hx ↦ by
        rcases havoid x hx y hy with ⟨h1, h2⟩ | (h1 | h2)
        · exact .inl ⟨h2, h1⟩
        · exact .inr (.inr h1)
        · exact .inr (.inl h2)) hA₂_ne
  have hb₀_le_a₀p1 : b₀ ≤ a₀ + 1 := by
    by_contra! hgt
    have ha₀b₀ : a₀ + d + 1 ≤ b₀ := by
      rcases havoid a₀ ha₀_mem b₀ hb₀_mem with ⟨_, h2⟩ | (h1 | h2)
      · omega
      · exact h1
      · omega
    have hA₂_bound : 2 * #A₂ ≤ ℓ - d := by
      exact (card_no_consec_Icc_le (a := a₀ + d + 1) (b := ℓ - 1) (by omega)
        (fun y hy ↦ ⟨by have := hb₀_le y hy; omega, by have := hA₂_sub y hy; omega⟩)
        hA₂_nc).trans (by omega)
    omega
  have ha₁_b₁_close : a₁ ≤ b₁ + 1 ∧ b₁ ≤ a₁ + 1 := by
    by_contra hfar
    rcases havoid a₁ ha₁_mem b₁ hb₁_mem with ⟨h1, h2⟩ | (h1 | h2)
    · exact hfar ⟨h1, h2⟩
    · have hA₁_bound : 2 * #A₁ ≤ ℓ - d := by
        exact (card_no_consec_Icc_le (a := 0) (b := b₁ - d - 1) (Nat.zero_le _)
          (fun x hx ↦ ⟨Nat.zero_le _, by have := ha₁_ge x hx; omega⟩)
          hA₁_nc).trans (by omega)
      omega
    · have hA₂_bound : 2 * #A₂ ≤ ℓ - d := by
        exact (card_no_consec_Icc_le (a := 0) (b := a₁ - d - 1) (Nat.zero_le _)
          (fun y hy ↦ ⟨Nat.zero_le _, by have := hb₁_ge y hy; omega⟩)
          hA₂_nc).trans (by omega)
      omega
  have hsum8 : 8 ≤ #A₁ + #A₂ := by
    by_cases hld3 : ℓ - d ≤ 2
    · have ha01 : a₀ = 0 ∧ a₁ = d + 1 ∧ ℓ = d + 2 := by omega
      have hb01 : b₀ = 0 ∧ b₁ = d + 1 := by omega
      have hsubA₁ : A₁ ⊆ {0, d + 1} := fun x hx ↦ by
        rw [mem_insert, mem_singleton]
        by_contra! hne
        have := ha₀_le x hx
        have := ha₁_ge x hx
        rcases havoid x hx b₀ hb₀_mem with ⟨h1, h2⟩ | (h1 | h2)
        · have hx1 : x = 1 := by omega
          exact hA₁_nc 0 (ha01.1 ▸ ha₀_mem) (by simpa [hx1] using hx)
        · omega
        · omega
      have hcard_le := card_le_card hsubA₁
      have hcard2 : ({0, d + 1} : Finset ℕ).card ≤ 2 := Finset.card_le_two
      omega
    · omega
  let L₁ := A₁.filter fun x ↦ x ≤ a₀ + d
  let L₂ := A₂.filter fun y ↦ y ≤ a₀ + d
  have hL_bound : #L₁ + #L₂ ≤ 3 := by
    have hL₂_sub : L₂ ⊆ {b₀} := fun y hy ↦ by
      rw [mem_singleton]
      rw [mem_filter] at hy
      have := hb₀_le y hy.1
      have hnc_b₀ : y ≠ b₀ + 1 := fun h ↦ hA₂_nc b₀ hb₀_mem (h ▸ hy.1)
      rcases havoid a₀ ha₀_mem y hy.1 with ⟨h1, h2⟩ | (h1 | h2) <;> omega
    have hL₁_sub : L₁ ⊆ {a₀, a₀ + 2} := fun x hx ↦ by
      rw [mem_insert, mem_singleton]
      rw [mem_filter] at hx
      have := ha₀_le x hx.1
      have hnc0 : x ≠ a₀ + 1 := fun h ↦ hA₁_nc a₀ ha₀_mem (h ▸ hx.1)
      rcases havoid x hx.1 b₀ hb₀_mem with ⟨h1, h2⟩ | (h1 | h2) <;> omega
    have hc1 := (card_le_card hL₁_sub).trans Finset.card_le_two
    have hc2 := (card_le_card hL₂_sub).trans_eq (card_singleton _)
    omega
  let c₁ := max a₁ b₁
  let R₁ := A₁.filter fun x ↦ c₁ - d ≤ x
  let R₂ := A₂.filter fun y ↦ c₁ - d ≤ y
  have hR_bound : #R₁ + #R₂ ≤ 3 := by
    rcases le_total a₁ b₁ with h_ab | h_ba
    · have hc₁ : c₁ = b₁ := max_eq_right h_ab
      have hR₁_sub : R₁ ⊆ {a₁} := fun x hx ↦ by
        rw [mem_singleton]
        rw [mem_filter] at hx
        have := ha₁_ge x hx.1
        have hnc_a₁ : x ≠ a₁ - 1 := fun h ↦ hA₁_nc (a₁ - 1) (h ▸ hx.1)
          (by simpa [Nat.sub_add_cancel (by omega : 1 ≤ a₁)] using ha₁_mem)
        rcases havoid x hx.1 b₁ hb₁_mem with ⟨h1, h2⟩ | (h1 | h2) <;> omega
      have hR₂_sub : R₂ ⊆ {b₁ - 2, b₁} := fun y hy ↦ by
        rw [mem_insert, mem_singleton]
        rw [mem_filter] at hy
        have := hb₁_ge y hy.1
        have hnc1 : y ≠ b₁ - 1 := fun h ↦ hA₂_nc (b₁ - 1) (h ▸ hy.1)
          (by simpa [Nat.sub_add_cancel (by omega : 1 ≤ b₁)] using hb₁_mem)
        rcases havoid a₁ ha₁_mem y hy.1 with ⟨h1, h2⟩ | (h1 | h2) <;> omega
      have hc1 := (card_le_card hR₁_sub).trans_eq (card_singleton _)
      have hc2 := (card_le_card hR₂_sub).trans Finset.card_le_two
      omega
    · have hc₁ : c₁ = a₁ := max_eq_left h_ba
      have hR₂_sub : R₂ ⊆ {b₁} := fun y hy ↦ by
        rw [mem_singleton]
        rw [mem_filter] at hy
        have := hb₁_ge y hy.1
        have hnc_b₁ : y ≠ b₁ - 1 := fun h ↦ hA₂_nc (b₁ - 1) (h ▸ hy.1)
          (by simpa [Nat.sub_add_cancel (by omega : 1 ≤ b₁)] using hb₁_mem)
        rcases havoid a₁ ha₁_mem y hy.1 with ⟨h1, h2⟩ | (h1 | h2) <;> omega
      have hR₁_sub : R₁ ⊆ {a₁ - 2, a₁} := fun x hx ↦ by
        rw [mem_insert, mem_singleton]
        rw [mem_filter] at hx
        have := ha₁_ge x hx.1
        have hnc1 : x ≠ a₁ - 1 := fun h ↦ hA₁_nc (a₁ - 1) (h ▸ hx.1)
          (by simpa [Nat.sub_add_cancel (by omega : 1 ≤ a₁)] using ha₁_mem)
        rcases havoid x hx.1 b₁ hb₁_mem with ⟨h1, h2⟩ | (h1 | h2) <;> omega
      have hc1 := (card_le_card hR₁_sub).trans Finset.card_le_two
      have hc2 := (card_le_card hR₂_sub).trans_eq (card_singleton _)
      omega
  let M₁ := A₁.filter fun x ↦ a₀ + d + 1 ≤ x ∧ x + d + 1 ≤ c₁
  let M₂ := A₂.filter fun y ↦ a₀ + d + 1 ≤ y ∧ y + d + 1 ≤ c₁
  have hc₁_ge : d + 1 ≤ c₁ := le_trans (by omega : d + 1 ≤ a₁) (le_max_left _ _)
  have hc₁_lt : c₁ < ℓ := max_lt ha₁_lt hb₁_lt
  have hcov₁ : #A₁ ≤ #L₁ + #M₁ + #R₁ := by
    have hsub : A₁ ⊆ L₁ ∪ M₁ ∪ R₁ := fun x hx ↦ by
      simp only [L₁, M₁, R₁, mem_union, mem_filter]
      rcases (by omega : x ≤ a₀ + d ∨ (a₀ + d + 1 ≤ x ∧ x + d + 1 ≤ c₁) ∨ c₁ - d ≤ x) with
        h | h | h
      · exact .inl (.inl ⟨hx, h⟩)
      · exact .inl (.inr ⟨hx, h⟩)
      · exact .inr ⟨hx, h⟩
    exact (card_le_card hsub).trans
      ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
  have hcov₂ : #A₂ ≤ #L₂ + #M₂ + #R₂ := by
    have hsub : A₂ ⊆ L₂ ∪ M₂ ∪ R₂ := fun y hy ↦ by
      simp only [L₂, M₂, R₂, mem_union, mem_filter]
      rcases (by omega : y ≤ a₀ + d ∨ (a₀ + d + 1 ≤ y ∧ y + d + 1 ≤ c₁) ∨ c₁ - d ≤ y) with
        h | h | h
      · exact .inl (.inl ⟨hy, h⟩)
      · exact .inl (.inr ⟨hy, h⟩)
      · exact .inr ⟨hy, h⟩
    exact (card_le_card hsub).trans
      ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
  by_cases hM_empty : c₁ < a₀ + 2 * d + 2
  · have hM₁0 : #M₁ = 0 := card_no_consec_Icc_le_zero (a := 1) (b := 0) (by omega) fun x hx ↦ by
      have := (mem_filter.mp hx).2; omega
    have hM₂0 : #M₂ = 0 := card_no_consec_Icc_le_zero (a := 1) (b := 0) (by omega) fun y hy ↦ by
      have := (mem_filter.mp hy).2; omega
    omega
  · have hM_ne : a₀ + d + 1 ≤ c₁ - d - 1 := by omega
    have hM₁_le : 2 * #M₁ ≤ (c₁ - d - 1) - (a₀ + d + 1) + 2 :=
      card_no_consec_Icc_le hM_ne (fun x hx ↦ ⟨(mem_filter.mp hx).2.1, by
        have := (mem_filter.mp hx).2.2; omega⟩)
        (fun x hx hxp1 ↦ hA₁_nc x (mem_filter.mp hx).1 (mem_filter.mp hxp1).1)
    have hM₂_le : 2 * #M₂ ≤ (c₁ - d - 1) - (a₀ + d + 1) + 2 :=
      card_no_consec_Icc_le hM_ne (fun y hy ↦ ⟨(mem_filter.mp hy).2.1, by
        have := (mem_filter.mp hy).2.2; omega⟩)
        (fun y hy hyp1 ↦ hA₂_nc y (mem_filter.mp hy).1 (mem_filter.mp hyp1).1)
    omega

private lemma no_gap_avoiding_sets {ℓ d : ℕ} (hd : 4 ≤ d) (hld : d + 2 ≤ ℓ)
    {A₁ A₂ : Finset ℕ}
    (hA₁_sub : ∀ i ∈ A₁, i < ℓ) (hA₂_sub : ∀ j ∈ A₂, j < ℓ)
    (hA₁_nc : ∀ i ∈ A₁, i + 1 ∉ A₁) (hA₂_nc : ∀ j ∈ A₂, j + 1 ∉ A₂)
    (hA₁_lb : ℓ - d + 4 ≤ 2 * #A₁) (hA₂_lb : ℓ - d + 4 ≤ 2 * #A₂)
    (hA₁_3 : 3 ≤ #A₁) (hA₂_3 : 3 ≤ #A₂)
    (havoid : ∀ i ∈ A₁, ∀ j ∈ A₂, (i ≤ j + 1 ∧ j ≤ i + 1) ∨ (i + d + 1 ≤ j ∨ j + d + 1 ≤ i)) :
    False := by
  have hA₁_ne : A₁.Nonempty := Finset.card_pos.mp (by omega)
  have hA₂_ne : A₂.Nonempty := Finset.card_pos.mp (by omega)
  rcases le_total (A₁.min' hA₁_ne) (A₂.min' hA₂_ne) with h12 | h21
  · exact no_gap_avoiding_sets_aux hd hld hA₁_sub hA₂_sub hA₁_nc hA₂_nc hA₁_lb hA₂_lb
      hA₁_3 hA₂_3 havoid h12
  · exact no_gap_avoiding_sets_aux hd hld hA₂_sub hA₁_sub hA₂_nc hA₁_nc hA₂_lb hA₁_lb
      hA₂_3 hA₁_3 (fun y hy x hx ↦ by
        rcases havoid x hx y hy with ⟨h1, h2⟩ | (h1 | h2)
        · exact .inl ⟨h2, h1⟩
        · exact .inr (.inr h1)
        · exact .inr (.inl h2)) h21

end GapCounting

/-! ### 5. Minimum-degree panconnectedness and edge-pancyclicity theorem -/

section MinDegreePanconnected

private lemma isPanconnected_strong_aux (n : ℕ) :
    ∀ {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj],
      Fintype.card V = n → 3 ≤ n → (∀ v : V, n + 2 ≤ 2 * G.degree v) → IsPanconnected G := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V _ G _ hcard hn3 hdeg
    classical
    have hn4 : 4 ≤ n := by
      have ⟨v⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card V)
      have hdv_lt := G.degree_lt_card_verts v
      have hdv := hdeg v
      omega
    refine isPanconnected_iff.mpr ⟨by omega, fun u v huv ℓ hℓ2 hℓ_le ↦ ?_⟩
    rw [hcard] at hℓ_le
    have hdeg' : ∀ x : V, Fintype.card V + 2 ≤ 2 * G.degree x := fun x ↦ hcard ▸ hdeg x
    suffices hstep : ∀ m : ℕ, 2 ≤ m → m ≤ n - 1 →
        ∀ ⦃u' v' : V⦄, u' ≠ v' → ∃ p : G.Walk u' v', p.IsPath ∧ p.length = m from
      hstep ℓ hℓ2 hℓ_le huv
    intro m hm2 hm_le
    induction m using Nat.strong_induction_on with
    | ind m ihm =>
      intro a b hab
      rcases (by omega : m = 2 ∨ m = 3 ∨ m = n - 1 ∨ m = n - 2 ∨ (4 ≤ m ∧ m ≤ n - 3)) with
        rfl | rfl | rfl | rfl | ⟨hm4, hm_n3⟩
      · exact exists_isPath_two_of_minDegree (hcard ▸ hn4) hdeg' hab
      · exact exists_isPath_three_of_minDegree (hcard ▸ hn4) hdeg' hab
      · obtain ⟨p, hp⟩ := exists_isHamiltonian_walk_between_of_minDegree (G := G) (by omega)
          (fun x ↦ by have := hdeg' x; omega) hab
        exact ⟨p, hp.isPath, by rw [hp.length_eq, hcard]⟩
      · by_cases hn5 : 5 ≤ n
        · obtain ⟨p, hp, hlen⟩ := exists_isPath_sub_two_of_minDegree (G := G) (by omega) hdeg' hab
          exact ⟨p, hp, by rw [hlen, hcard]⟩
        · have hn_eq4 : n = 4 := by omega
          subst hn_eq4
          exact exists_isPath_two_of_minDegree (hcard ▸ hn4) hdeg' hab
      · by_contra! hfail
        obtain ⟨P, hP, hPlen⟩ := ihm (m - 1) (by omega) (by omega) (by omega) hab
        let Pverts : Finset V := P.support.toFinset
        have hPverts_card : #Pverts = m := by
          rw [List.toFinset_card_of_nodup hP.support_nodup, Walk.length_support, hPlen]
          omega
        let R : Finset V := univ \ Pverts
        let d := #R
        have hd_eq : d = n - m := by
          rw [show d = #(univ \ Pverts) from rfl, card_sdiff_of_subset (subset_univ _),
            card_univ, hcard, hPverts_card]
        have hd3 : 3 ≤ d := by omega
        let idxSet : V → Finset ℕ := fun y ↦ (range m).filter fun i ↦ G.Adj y (P.getVert i)
        have h_no_adj_consec : ∀ y ∈ R, ∀ i ∈ idxSet y, i + 1 ∉ idxSet y := by
          intro y hyR i hi hip1
          rw [mem_filter, mem_range] at hi hip1
          have hyP : y ∉ P.support := by
            rw [mem_sdiff, List.mem_toFinset] at hyR; exact hyR.2
          obtain ⟨W, hW, hWlen⟩ := splice_walk P hP (i := i) (j := i + 1) (by omega)
            (by omega) (.nil : G.Walk y y) Walk.IsPath.nil
            (by simp [hyP]) hi.2.symm hip1.2
          have hWlen' : W.length = m := by rw [hWlen, hPlen, Walk.length_nil]; omega
          exact hfail W hW hWlen'
        have hidx_card_le : ∀ y ∈ R, 2 * #(idxSet y) ≤ m + 1 := fun y hyR ↦
          card_no_consec_range_le m (idxSet y) (fun i hi ↦ mem_range.mp (mem_filter.mp hi).1)
            (h_no_adj_consec y hyR)
        have hdegP_eq : ∀ y : V, #(G.neighborFinset y ∩ Pverts) = #(idxSet y) := fun y ↦ by
          symm
          refine Finset.card_bij (fun i _ ↦ P.getVert i)
            (fun i hi ↦ by
              rw [mem_filter, mem_range] at hi
              rw [mem_inter, mem_neighborFinset, List.mem_toFinset]
              exact ⟨hi.2, Walk.getVert_mem_support P i⟩)
            (fun i hi j hj hij ↦ by
              rw [mem_filter, mem_range] at hi hj
              exact hP.getVert_injOn (by rw [Set.mem_ofPred_eq, hPlen]; omega)
                (by rw [Set.mem_ofPred_eq, hPlen]; omega) hij)
            (fun z hz ↦ by
              rw [mem_inter, mem_neighborFinset, List.mem_toFinset] at hz
              obtain ⟨k, rfl, hk⟩ := Walk.mem_support_iff_exists_getVert.mp hz.2
              have hk_lt : k < m := by omega
              exact ⟨k, mem_filter.mpr ⟨mem_range.mpr hk_lt, hz.1⟩, rfl⟩)
        have hdeg_split : ∀ y : V, G.degree y = #(G.neighborFinset y ∩ R) + #(idxSet y) := by
          intro y
          rw [← hdegP_eq y, ← card_neighborFinset_eq_degree]
          have hdisj : Disjoint (G.neighborFinset y ∩ R) (G.neighborFinset y ∩ Pverts) := by
            rw [Finset.disjoint_left]
            intro z hz1 hz2
            rw [mem_inter, mem_sdiff] at hz1
            rw [mem_inter] at hz2
            exact hz1.2.2 hz2.2
          rw [← card_union_of_disjoint hdisj]
          congr 1
          ext z
          simp only [R, mem_union, mem_inter, mem_sdiff, mem_univ, true_and]
          tauto
        have hdegR_ge : ∀ y ∈ R, d + 1 ≤ 2 * #(G.neighborFinset y ∩ R) := fun y hyR ↦ by
          have h1 := hdeg y
          have h2 := hdeg_split y
          have h3 := hidx_card_le y hyR
          omega
        have hcommon_R : ∀ y₁ ∈ R, ∀ y₂ ∈ R, y₁ ≠ y₂ →
            ∃ z ∈ R, z ≠ y₁ ∧ z ≠ y₂ ∧ G.Adj y₁ z ∧ G.Adj z y₂ := by
          intro y₁ hy₁ y₂ hy₂ hy₁₂
          let N₁ := (G.neighborFinset y₁ ∩ R) \ {y₂}
          let N₂ := (G.neighborFinset y₂ ∩ R) \ {y₁}
          have hsub : N₁ ∪ N₂ ⊆ R \ {y₁, y₂} := by
            intro z hz
            rw [mem_sdiff, mem_insert, mem_singleton, not_or]
            rcases mem_union.mp hz with hz1 | hz2
            · rw [mem_sdiff, mem_inter, mem_neighborFinset, mem_singleton] at hz1
              exact ⟨hz1.1.2, (G.ne_of_adj hz1.1.1).symm, hz1.2⟩
            · rw [mem_sdiff, mem_inter, mem_neighborFinset, mem_singleton] at hz2
              exact ⟨hz2.1.2, hz2.2, (G.ne_of_adj hz2.1.1).symm⟩
          have htarget : #(R \ {y₁, y₂}) = d - 2 := by
            rw [card_sdiff_of_subset (fun z hz ↦ by
              rw [mem_insert, mem_singleton] at hz
              rcases hz with rfl | rfl <;> assumption), card_pair hy₁₂]
          have hN₁ : #(G.neighborFinset y₁ ∩ R) - 1 ≤ #N₁ :=
            Nat.sub_le_of_le_add ((card_le_card_sdiff_add_card).trans (by rw [card_singleton]))
          have hN₂ : #(G.neighborFinset y₂ ∩ R) - 1 ≤ #N₂ :=
            Nat.sub_le_of_le_add ((card_le_card_sdiff_add_card).trans (by rw [card_singleton]))
          have hr1 := hdegR_ge y₁ hy₁
          have hr2 := hdegR_ge y₂ hy₂
          have hinter : 0 < #(N₁ ∩ N₂) := by
            have hun := (card_le_card hsub).trans_eq htarget
            have hsum := card_union_add_card_inter N₁ N₂
            omega
          obtain ⟨z, hz⟩ := Finset.card_pos.mp hinter
          simp only [N₁, N₂, mem_inter, mem_sdiff, mem_neighborFinset, mem_singleton] at hz
          exact ⟨z, hz.1.1.2, (G.ne_of_adj hz.1.1.1).symm, hz.1.2, hz.1.1.1, hz.2.1.1.symm⟩
        by_cases hm_half : 2 * m ≤ n + 1
        · have hdegP_le : ∀ x ∈ Pverts, #(idxSet x) ≤ m - 1 := fun x hx ↦ by
            rw [← hdegP_eq x]
            have hsub : G.neighborFinset x ∩ Pverts ⊆ Pverts.erase x := fun z hz ↦ by
              rw [mem_inter, mem_neighborFinset] at hz
              exact mem_erase.mpr ⟨(G.ne_of_adj hz.1).symm, hz.2⟩
            exact (card_le_card hsub).trans (by rw [card_erase_of_mem hx, hPverts_card])
          have hx₀_mem : P.getVert 0 ∈ Pverts :=
            List.mem_toFinset.mpr (Walk.getVert_mem_support P 0)
          have hx₃_mem : P.getVert 3 ∈ Pverts :=
            List.mem_toFinset.mpr (Walk.getVert_mem_support P 3)
          have hx₀R : 2 ≤ #(G.neighborFinset (P.getVert 0) ∩ R) := by
            have h1 := hdeg (P.getVert 0)
            have h2 := hdeg_split (P.getVert 0)
            have h3 := hdegP_le (P.getVert 0) hx₀_mem
            omega
          have hx₃R : 2 ≤ #(G.neighborFinset (P.getVert 3) ∩ R) := by
            have h1 := hdeg (P.getVert 3)
            have h2 := hdeg_split (P.getVert 3)
            have h3 := hdegP_le (P.getVert 3) hx₃_mem
            omega
          obtain ⟨y₁, hy₁⟩ :=
            Finset.card_pos.mp (by omega : 0 < #(G.neighborFinset (P.getVert 0) ∩ R))
          have htwo : 1 < #(G.neighborFinset (P.getVert 3) ∩ R) := by omega
          obtain ⟨y₂, hy₂, hy₁₂⟩ := Finset.exists_mem_ne htwo y₁
          rw [mem_inter, mem_neighborFinset] at hy₁ hy₂
          obtain ⟨z, hzR, hzy₁, hzy₂, hy₁z, hzy₂_adj⟩ :=
            hcommon_R y₁ hy₁.2 y₂ hy₂.2 hy₁₂.symm
          let Q : G.Walk y₁ y₂ := Walk.cons hy₁z (Walk.cons hzy₂_adj .nil)
          have hQ_path : Q.IsPath := by
            rw [Walk.cons_isPath_iff, Walk.cons_isPath_iff]
            simp [hzy₁.symm, hzy₂, hy₁₂.symm]
          have hQP : Q.support.Disjoint P.support := by
            intro w hwQ hwP
            simp only [Q, Walk.support_cons, Walk.support_nil, List.mem_cons,
              List.not_mem_nil, or_false] at hwQ
            have hwP' : w ∈ Pverts := List.mem_toFinset.mpr hwP
            rcases hwQ with rfl | rfl | rfl
            · exact (mem_sdiff.mp hy₁.2).2 hwP'
            · exact (mem_sdiff.mp hzR).2 hwP'
            · exact (mem_sdiff.mp hy₂.2).2 hwP'
          obtain ⟨W, hW, hWlen⟩ := splice_walk P hP (i := 0) (j := 3) (by omega)
            (by omega) Q hQ_path hQP hy₁.1 hy₂.1.symm
          have hWlen' : W.length = m := by rw [hWlen, hPlen]; simp [Q]; omega
          exact hfail W hW hWlen'
        · push Not at hm_half
          have hm5 : 5 ≤ m := by omega
          have hidx_lb : ∀ y ∈ R, m - d + 4 ≤ 2 * #(idxSet y) := fun y hyR ↦ by
            have h1 := hdeg y
            have h2 := hdeg_split y
            have hR_le : #(G.neighborFinset y ∩ R) ≤ d - 1 := by
              have hsub : G.neighborFinset y ∩ R ⊆ R.erase y := fun z hz ↦ by
                rw [mem_inter, mem_neighborFinset] at hz
                exact mem_erase.mpr ⟨(G.ne_of_adj hz.1).symm, hz.2⟩
              exact (card_le_card hsub).trans (by rw [card_erase_of_mem hyR])
            omega
          have hidx_le_m : ∀ y ∈ R, 2 * #(idxSet y) ≤ m := by
            intro y hyR
            by_contra! hgt
            have hm_odd : ∃ k, m = 2 * k + 1 := by
              have hle := hidx_card_le y hyR
              have heq : 2 * #(idxSet y) = m + 1 := by omega
              exact ⟨m / 2, by omega⟩
            obtain ⟨k, hm_eq⟩ := hm_odd
            have heven := card_no_consec_odd_eq_even k (idxSet y)
              (fun i hi ↦ hm_eq ▸ mem_range.mp (mem_filter.mp hi).1)
              (h_no_adj_consec y hyR) (by have := hidx_card_le y hyR; omega)
            have hRy_pos : 0 < #(G.neighborFinset y ∩ R) := by
              have := hdegR_ge y hyR; omega
            obtain ⟨y₁, hy₁⟩ := Finset.card_pos.mp hRy_pos
            rw [mem_inter, mem_neighborFinset] at hy₁
            have hy₁_ne : y ≠ y₁ := G.ne_of_adj hy₁.1
            obtain ⟨z, hzR, hzy, hzy₁, hyz, hzy₁_adj⟩ :=
              hcommon_R y hyR y₁ hy₁.2 hy₁_ne
            have hidx_y₁_pos : 0 < #(idxSet y₁) := by
              have := hidx_lb y₁ hy₁.2; omega
            obtain ⟨j, hj⟩ := Finset.card_pos.mp hidx_y₁_pos
            have hj_lt : j < m := mem_range.mp (mem_filter.mp hj).1
            have hj_adj : G.Adj y₁ (P.getVert j) := (mem_filter.mp hj).2
            by_cases hj_even : Even j
            · by_cases hj2 : j + 2 < m
              · have hj2_in : j + 2 ∈ idxSet y :=
                  (heven (j + 2) (by omega)).mpr (hj_even.add even_two)
                have hyj2 : G.Adj y (P.getVert (j + 2)) := (mem_filter.mp hj2_in).2
                let Q : G.Walk y₁ y := Walk.cons hy₁.1.symm .nil
                have hQ_path : Q.IsPath := by simp [Q, hy₁_ne.symm]
                have hQP : Q.support.Disjoint P.support := by
                  intro w hwQ hwP
                  simp only [Q, Walk.support_cons, Walk.support_nil, List.mem_cons,
                    List.not_mem_nil, or_false] at hwQ
                  rcases hwQ with rfl | rfl
                  · exact (mem_sdiff.mp hy₁.2).2 (List.mem_toFinset.mpr hwP)
                  · exact (mem_sdiff.mp hyR).2 (List.mem_toFinset.mpr hwP)
                obtain ⟨W, hW, hWlen⟩ := splice_walk P hP (i := j) (j := j + 2) (by omega)
                  (by omega) Q hQ_path hQP hj_adj.symm hyj2
                have hWlen' : W.length = m := by rw [hWlen, hPlen]; simp [Q]; omega
                exact hfail W hW hWlen'
              · have hj_ge2 : 2 ≤ j := by omega
                have hj2_in : j - 2 ∈ idxSet y := by
                  refine (heven (j - 2) (by omega)).mpr ?_
                  obtain ⟨t, rfl⟩ := hj_even
                  exact ⟨t - 1, by omega⟩
                have hyj2 : G.Adj y (P.getVert (j - 2)) := (mem_filter.mp hj2_in).2
                let Q : G.Walk y y₁ := Walk.cons hy₁.1 .nil
                have hQ_path : Q.IsPath := by simp [Q, hy₁_ne]
                have hQP : Q.support.Disjoint P.support := by
                  intro w hwQ hwP
                  simp only [Q, Walk.support_cons, Walk.support_nil, List.mem_cons,
                    List.not_mem_nil, or_false] at hwQ
                  rcases hwQ with rfl | rfl
                  · exact (mem_sdiff.mp hyR).2 (List.mem_toFinset.mpr hwP)
                  · exact (mem_sdiff.mp hy₁.2).2 (List.mem_toFinset.mpr hwP)
                obtain ⟨W, hW, hWlen⟩ := splice_walk P hP (i := j - 2) (j := j) (by omega)
                  (by omega) Q hQ_path hQP hyj2.symm hj_adj
                have hWlen' : W.length = m := by rw [hWlen, hPlen]; simp [Q]; omega
                exact hfail W hW hWlen'
            · by_cases hj3 : 3 ≤ j
              · have hj3_in : j - 3 ∈ idxSet y := by
                  refine (heven (j - 3) (by omega)).mpr ?_
                  rw [Nat.not_even_iff_odd] at hj_even
                  obtain ⟨t, rfl⟩ := hj_even
                  exact ⟨t - 1, by omega⟩
                have hyj3 : G.Adj y (P.getVert (j - 3)) := (mem_filter.mp hj3_in).2
                let Q : G.Walk y y₁ := Walk.cons hyz (Walk.cons hzy₁_adj .nil)
                have hQ_path : Q.IsPath := by
                  rw [Walk.cons_isPath_iff, Walk.cons_isPath_iff]
                  simp [hzy.symm, hzy₁, hy₁_ne]
                have hQP : Q.support.Disjoint P.support := by
                  intro w hwQ hwP
                  simp only [Q, Walk.support_cons, Walk.support_nil, List.mem_cons,
                    List.not_mem_nil, or_false] at hwQ
                  rcases hwQ with rfl | rfl | rfl
                  · exact (mem_sdiff.mp hyR).2 (List.mem_toFinset.mpr hwP)
                  · exact (mem_sdiff.mp hzR).2 (List.mem_toFinset.mpr hwP)
                  · exact (mem_sdiff.mp hy₁.2).2 (List.mem_toFinset.mpr hwP)
                obtain ⟨W, hW, hWlen⟩ := splice_walk P hP (i := j - 3) (j := j) (by omega)
                  (by omega) Q hQ_path hQP hyj3.symm hj_adj
                have hWlen' : W.length = m := by rw [hWlen, hPlen]; simp [Q]; omega
                exact hfail W hW hWlen'
              · have hj_eq1 : j = 1 := by
                  rw [Nat.not_even_iff_odd] at hj_even
                  obtain ⟨t, rfl⟩ := hj_even
                  omega
                have hj3_lt : j + 3 < m := by omega
                have hj3_in : j + 3 ∈ idxSet y := by
                  refine (heven (j + 3) (by omega)).mpr ?_
                  subst hj_eq1
                  exact ⟨2, by omega⟩
                have hyj3 : G.Adj y (P.getVert (j + 3)) := (mem_filter.mp hj3_in).2
                let Q : G.Walk y₁ y := Walk.cons hzy₁_adj.symm (Walk.cons hyz.symm .nil)
                have hQ_path : Q.IsPath := by
                  rw [Walk.cons_isPath_iff, Walk.cons_isPath_iff]
                  simp [hzy₁.symm, hzy, hy₁_ne.symm]
                have hQP : Q.support.Disjoint P.support := by
                  intro w hwQ hwP
                  simp only [Q, Walk.support_cons, Walk.support_nil, List.mem_cons,
                    List.not_mem_nil, or_false] at hwQ
                  rcases hwQ with rfl | rfl | rfl
                  · exact (mem_sdiff.mp hy₁.2).2 (List.mem_toFinset.mpr hwP)
                  · exact (mem_sdiff.mp hzR).2 (List.mem_toFinset.mpr hwP)
                  · exact (mem_sdiff.mp hyR).2 (List.mem_toFinset.mpr hwP)
                obtain ⟨W, hW, hWlen⟩ := splice_walk P hP (i := j) (j := j + 3) (by omega)
                  (by omega) Q hQ_path hQP hj_adj.symm hyj3
                have hWlen' : W.length = m := by rw [hWlen, hPlen]; simp [Q]; omega
                exact hfail W hW hWlen'
          have hdegR_strong : ∀ y ∈ R, d + 2 ≤ 2 * #(G.neighborFinset y ∩ R) := fun y hyR ↦ by
            have h1 := hdeg y
            have h2 := hdeg_split y
            have h3 := hidx_le_m y hyR
            omega
          let GR := G.induce (R : Set V)
          have hGR_card : Fintype.card ↥(R : Set V) = d := Fintype.card_coe R
          have hGR_deg : ∀ y : ↥(R : Set V), d + 2 ≤ 2 * GR.degree y := fun y ↦ by
            have hbij : #(G.neighborFinset y.1 ∩ R) = GR.degree y := by
              rw [← card_neighborFinset_eq_degree]
              refine Finset.card_bij (fun z hz ↦ ⟨z, (mem_inter.mp hz).2⟩)
                (fun z hz ↦ by
                  rw [mem_neighborFinset]
                  exact (mem_neighborFinset G y.1 z).mp (mem_inter.mp hz).1)
                (fun _ _ _ _ h ↦ congrArg Subtype.val h)
                (fun z hz ↦ by
                  rw [mem_neighborFinset] at hz
                  exact ⟨z.1, mem_inter.mpr ⟨(mem_neighborFinset G y.1 z.1).mpr hz, z.2⟩, rfl⟩)
            rw [← hbij]
            exact hdegR_strong y.1 y.2
          have hd4 : 4 ≤ d := by
            obtain ⟨y₀, hy₀⟩ := Finset.card_pos.mp (by omega : 0 < #R)
            have hsub : G.neighborFinset y₀ ∩ R ⊆ R.erase y₀ := fun z hz ↦ by
              rw [mem_inter, mem_neighborFinset] at hz
              exact mem_erase.mpr ⟨(G.ne_of_adj hz.1).symm, hz.2⟩
            have hle := (card_le_card hsub).trans (by rw [card_erase_of_mem hy₀])
            have hst := hdegR_strong y₀ hy₀
            omega
          have hd_lt : d < n := by omega
          have hGR_pan : IsPanconnected GR := ih d hd_lt hGR_card (by omega) hGR_deg
          obtain ⟨y₁₀, hy₁₀⟩ := Finset.card_pos.mp (by omega : 0 < #R)
          have hy₁₀_deg : 0 < #(G.neighborFinset y₁₀ ∩ R) := by
            have := hdegR_strong y₁₀ hy₁₀; omega
          obtain ⟨y₂₀, hy₂₀⟩ := Finset.card_pos.mp hy₁₀_deg
          rw [mem_inter, mem_neighborFinset] at hy₂₀
          have hy₁₂_adj : G.Adj y₁₀ y₂₀ := hy₂₀.1
          have hy₂₀R : y₂₀ ∈ R := hy₂₀.2
          have hy₁₂_ne : y₁₀ ≠ y₂₀ := G.ne_of_adj hy₁₂_adj
          have h_path_GR : ∀ t : ℕ, 1 ≤ t → t ≤ d - 1 →
              ∃ (Q : G.Walk y₁₀ y₂₀), Q.IsPath ∧ Q.length = t ∧ Q.support.Disjoint P.support := by
            intro t ht1 ht_le
            rcases ht1.eq_or_lt with rfl | ht2
            · refine ⟨Walk.cons hy₁₂_adj .nil, by simp [hy₁₂_ne], rfl, fun w hwQ hwP ↦ ?_⟩
              simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
                or_false] at hwQ
              rcases hwQ with rfl | rfl
              · exact (mem_sdiff.mp hy₁₀).2 (List.mem_toFinset.mpr hwP)
              · exact (mem_sdiff.mp hy₂₀R).2 (List.mem_toFinset.mpr hwP)
            · obtain ⟨Q', hQ', hQ'len⟩ := (isPanconnected_iff.mp hGR_pan).2
                (u := ⟨y₁₀, hy₁₀⟩) (v := ⟨y₂₀, hy₂₀R⟩) (fun h ↦ hy₁₂_ne (congrArg Subtype.val h))
                t ht2 (hGR_card ▸ ht_le)
              let f : GR →g G := (Embedding.induce (R : Set V)).toHom
              have hy1 : f ⟨y₁₀, hy₁₀⟩ = y₁₀ := rfl
              have hy2 : f ⟨y₂₀, hy₂₀R⟩ = y₂₀ := rfl
              refine ⟨(Q'.map f).copy hy1 hy2, ?_, ?_, ?_⟩
              · rw [Walk.isPath_copy]; exact hQ'.map Subtype.val_injective
              · rw [Walk.length_copy, Walk.length_map]; exact hQ'len
              · intro w hwQ hwP
                rw [Walk.support_copy, Walk.support_map, List.mem_map] at hwQ
                obtain ⟨z, _, rfl⟩ := hwQ
                exact (mem_sdiff.mp z.2).2 (List.mem_toFinset.mpr hwP)
          have havoid : ∀ i ∈ idxSet y₁₀, ∀ j ∈ idxSet y₂₀,
              (i ≤ j + 1 ∧ j ≤ i + 1) ∨ (i + d + 1 ≤ j ∨ j + d + 1 ≤ i) := by
            intro i hi j hj
            rw [mem_filter, mem_range] at hi hj
            by_contra! hbad
            rcases lt_trichotomy i j with hij | rfl | hji
            · have hdiff : 2 ≤ j - i ∧ j - i ≤ d := by omega
              obtain ⟨Q, hQ, hQlen, hQP⟩ := h_path_GR (j - i - 1) (by omega) (by omega)
              obtain ⟨W, hW, hWlen⟩ := splice_walk P hP hij (by omega) Q hQ hQP
                hi.2.symm hj.2
              have hWlen' : W.length = m := by rw [hWlen, hPlen, hQlen]; omega
              exact hfail W hW hWlen'
            · omega
            · have hdiff : 2 ≤ i - j ∧ i - j ≤ d := by omega
              obtain ⟨Q, hQ, hQlen, hQP⟩ := h_path_GR (i - j - 1) (by omega) (by omega)
              obtain ⟨W, hW, hWlen⟩ := splice_walk P hP hji (by omega) Q.reverse hQ.reverse
                (by simpa using hQP) hj.2.symm hi.2
              have hWlen' : W.length = m := by
                rw [hWlen, hPlen, Walk.length_reverse, hQlen]; omega
              exact hfail W hW hWlen'
          have h3a : 3 ≤ #(idxSet y₁₀) := by have := hidx_lb y₁₀ hy₁₀; omega
          have h3b : 3 ≤ #(idxSet y₂₀) := by have := hidx_lb y₂₀ hy₂₀R; omega
          exact no_gap_avoiding_sets (ℓ := m) (d := d) hd4 (by omega)
            (fun i hi ↦ mem_range.mp (mem_filter.mp hi).1)
            (fun j hj ↦ mem_range.mp (mem_filter.mp hj).1)
            (h_no_adj_consec y₁₀ hy₁₀) (h_no_adj_consec y₂₀ hy₂₀R)
            (hidx_lb y₁₀ hy₁₀) (hidx_lb y₂₀ hy₂₀R)
            h3a h3b havoid

/-- Every finite simple graph on `n ≥ 3` vertices satisfying `n + 2 ≤ 2 * G.degree v` for all
vertices `v` is strongly panconnected. -/
theorem isPanconnected_of_minDegree_add_two_le {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hn : 3 ≤ Fintype.card V)
    (hdeg : ∀ v : V, Fintype.card V + 2 ≤ 2 * G.degree v) : IsPanconnected G :=
  isPanconnected_strong_aux (Fintype.card V) rfl hn hdeg

/-- **Minimum-degree edge-pancyclicity (Metzger–Bondy–Williamson)**: every finite simple graph
on `n ≥ 3` vertices
with `n + 2 ≤ 2 * G.degree v` for every vertex `v` is edge-pancyclic. -/
theorem isEdgePancyclic_of_minDegree_add_two_le {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hn : 3 ≤ Fintype.card V)
    (hdeg : ∀ v : V, Fintype.card V + 2 ≤ 2 * G.degree v) : IsEdgePancyclic G :=
  (isPanconnected_of_minDegree_add_two_le hn hdeg).isEdgePancyclic

/-- Ceiling-division form of minimum-degree edge-pancyclicity:
`(Fintype.card V + 3) / 2 ≤ G.degree v` for all `v` on `3 ≤ Fintype.card V` implies
`IsEdgePancyclic G`. -/
theorem isEdgePancyclic_of_minDegree_ge {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hn : 3 ≤ Fintype.card V)
    (hdeg : ∀ v : V, (Fintype.card V + 3) / 2 ≤ G.degree v) : IsEdgePancyclic G :=
  isEdgePancyclic_of_minDegree_add_two_le hn fun v ↦ by have := hdeg v; omega

end MinDegreePanconnected

/-! ### 6. Positive and sharpness witnesses -/

section Witnesses

/-- Positive witness: the complete graph `(⊤ : SimpleGraph (Fin 4))` is panconnected. -/
theorem isPanconnected_top_fin4 : IsPanconnected (⊤ : SimpleGraph (Fin 4)) :=
  isPanconnected_of_minDegree_add_two_le (by decide) (by decide)

/-- Seven-vertex sharpness graph $\overline{K_3} + (K_2 \sqcup K_2)$ on `Fin 7`, with independent
set `{0, 1, 2}` completely joined to two disjoint edges `{3, 4}` and `{5, 6}`. -/
@[expose] def k3BarJoinTwoK2Fin7 : SimpleGraph (Fin 7) where
  Adj u v :=
    (u.val < 3 ∧ 3 ≤ v.val) ∨ (3 ≤ u.val ∧ v.val < 3) ∨
      s(u, v) = s(3, 4) ∨ s(u, v) = s(5, 6)
  symm.symm u v h := by
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | h | h
    · exact .inr (.inl ⟨h2, h1⟩)
    · exact .inl ⟨h2, h1⟩
    · rw [Sym2.eq_swap] at h; exact .inr (.inr (.inl h))
    · rw [Sym2.eq_swap] at h; exact .inr (.inr (.inr h))
  loopless.irrefl u h := by
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | h | h
    · omega
    · omega
    · have : (s(u, u) : Sym2 (Fin 7)) = s(3, 4) → False := fun heq ↦ by
        rcases Sym2.eq_iff.mp heq with ⟨h3, h4⟩ | ⟨h4, h3⟩ <;> omega
      exact this h
    · have : (s(u, u) : Sym2 (Fin 7)) = s(5, 6) → False := fun heq ↦ by
        rcases Sym2.eq_iff.mp heq with ⟨h5, h6⟩ | ⟨h6, h5⟩ <;> omega
      exact this h

/-- Definitional expansion of `PaperLib.SimpleGraph.k3BarJoinTwoK2Fin7`. -/
theorem k3BarJoinTwoK2Fin7_def :
    k3BarJoinTwoK2Fin7 = SimpleGraph.mk
      (fun u v : Fin 7 ↦
        (u.val < 3 ∧ 3 ≤ v.val) ∨ (3 ≤ u.val ∧ v.val < 3) ∨
          s(u, v) = s(3, 4) ∨ s(u, v) = s(5, 6))
      k3BarJoinTwoK2Fin7.symm k3BarJoinTwoK2Fin7.loopless :=
  rfl

/-- Adjacency characterization of `PaperLib.SimpleGraph.k3BarJoinTwoK2Fin7`. -/
@[simp, grind =]
theorem k3BarJoinTwoK2Fin7_adj (u v : Fin 7) :
    k3BarJoinTwoK2Fin7.Adj u v ↔
      (u.val < 3 ∧ 3 ≤ v.val) ∨ (3 ≤ u.val ∧ v.val < 3) ∨
        s(u, v) = s(3, 4) ∨ s(u, v) = s(5, 6) :=
  Iff.rfl

/-- Decidable adjacency instance for `PaperLib.SimpleGraph.k3BarJoinTwoK2Fin7`. -/
instance instDecidableRelK3BarJoinTwoK2Fin7 : DecidableRel k3BarJoinTwoK2Fin7.Adj :=
  fun u v ↦
    inferInstanceAs (Decidable ((u.val < 3 ∧ 3 ≤ v.val) ∨ (3 ≤ u.val ∧ v.val < 3) ∨
      s(u, v) = s(3, 4) ∨ s(u, v) = s(5, 6)))

/-- Every vertex of `k3BarJoinTwoK2Fin7` has degree `4`, so
`2 * degree v = Fintype.card (Fin 7) + 1`. -/
theorem degree_k3BarJoinTwoK2Fin7 : ∀ v : Fin 7, k3BarJoinTwoK2Fin7.degree v = 4 := by decide

private lemma not_adj_of_lt_three {x y : Fin 7} (hx : x.val < 3) (hy : y.val < 3) :
    ¬ k3BarJoinTwoK2Fin7.Adj x y := by
  revert x y hx hy; decide

private lemma adj_three_or_four_imp_lt_three {z : Fin 7} (hz3 : z ≠ 4)
    (h1 : k3BarJoinTwoK2Fin7.Adj 3 z) : z.val < 3 := by
  revert z hz3 h1; decide

private lemma adj_four_imp_lt_three {z : Fin 7} (hz4 : z ≠ 3)
    (h1 : k3BarJoinTwoK2Fin7.Adj 4 z) : z.val < 3 := by
  revert z hz4 h1; decide

/-- Sharpness witness: the edge `s(3, 4)` of `k3BarJoinTwoK2Fin7` does not lie on any `4`-cycle. -/
theorem not_isPancyclicEdge_k3BarJoinTwoK2Fin7_three_four :
    ¬ IsPancyclicEdge k3BarJoinTwoK2Fin7 s(3, 4) := by
  intro h
  obtain ⟨hadj, hcyc⟩ := isPancyclicEdge_sym2_iff.mp h
  obtain ⟨c, hc, hlen, hs34⟩ := hcyc 4 (by decide) (by decide)
  have hinj : ∀ i j : ℕ, i ≤ 3 → j ≤ 3 → c.getVert i = c.getVert j → i = j :=
    fun i j hi hj ↦ hc.getVert_injOn' (by rw [Set.mem_ofPred_eq, hlen]; omega)
      (by rw [Set.mem_ofPred_eq, hlen]; omega)
  have hv12 : c.getVert 1 ≠ c.getVert 2 := fun h ↦ by
    have := hinj 1 2 (by omega) (by omega) h; omega
  have hv23 : c.getVert 2 ≠ c.getVert 3 := fun h ↦ by
    have := hinj 2 3 (by omega) (by omega) h; omega
  have hv13 : c.getVert 1 ≠ c.getVert 3 := fun h ↦ by
    have := hinj 1 3 (by omega) (by omega) h; omega
  have hc4 : c.getVert 4 = 3 := by simpa [hlen] using c.getVert_length
  rcases hc.isPath_dropLast.eq_snd_or_eq_penultimate_of_start_mem_edges hs34 with h1 | h3
  · have hv1 : c.getVert 1 = 4 := by
      cases c with
      | nil => simp at hlen
      | cons _ p =>
        simpa [Walk.getVert_cons, Walk.snd] using h1.symm
    have h12_adj := c.adj_getVert_succ (by omega : 1 < c.length)
    rw [hv1] at h12_adj
    have h2_lt := adj_four_imp_lt_three (fun heq ↦ by
      have := hinj 2 0 (by omega) (by omega) (heq.trans c.getVert_zero.symm); omega) h12_adj
    have h34_adj := c.adj_getVert_succ (by omega : 3 < c.length)
    rw [hc4] at h34_adj
    have h3_lt := adj_three_or_four_imp_lt_three (hv1 ▸ hv13.symm) h34_adj.symm
    exact not_adj_of_lt_three h2_lt h3_lt (c.adj_getVert_succ (by omega : 2 < c.length))
  · have hv3 : c.getVert 3 = 4 := by simpa only [Walk.penultimate, hlen] using h3.symm
    have h01_adj := c.adj_getVert_succ (by omega : 0 < c.length)
    rw [c.getVert_zero] at h01_adj
    have h1_lt := adj_three_or_four_imp_lt_three (hv3 ▸ hv13) h01_adj
    have h23_adj := c.adj_getVert_succ (by omega : 2 < c.length)
    rw [hv3] at h23_adj
    have h2_lt := adj_four_imp_lt_three (fun heq ↦ by
      have := hinj 2 0 (by omega) (by omega) (heq.trans c.getVert_zero.symm); omega) h23_adj.symm
    exact not_adj_of_lt_three h1_lt h2_lt (c.adj_getVert_succ (by omega : 1 < c.length))

/-- Sharpness witness: `k3BarJoinTwoK2Fin7` has `2 * δ = n + 1` yet is not edge-pancyclic. -/
theorem not_isEdgePancyclic_k3BarJoinTwoK2Fin7 : ¬ IsEdgePancyclic k3BarJoinTwoK2Fin7 := fun h ↦
  not_isPancyclicEdge_k3BarJoinTwoK2Fin7_three_four
    ((isEdgePancyclic_iff.mp h).2 s(3, 4) (by decide))

/-- Sharpness witness: `k3BarJoinTwoK2Fin7` has `2 * δ = n + 1` yet is not panconnected. -/
theorem not_isPanconnected_k3BarJoinTwoK2Fin7 : ¬ IsPanconnected k3BarJoinTwoK2Fin7 := fun h ↦
  not_isEdgePancyclic_k3BarJoinTwoK2Fin7 h.isEdgePancyclic

end Witnesses

end PaperLib.SimpleGraph
