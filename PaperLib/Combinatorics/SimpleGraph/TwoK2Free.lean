/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SimpleGraph.InducedMatching

import PaperLib.Combinatorics.SimpleGraph.SmallInducedCycle
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Tactic.FinCases

/-!
# Order Bound for Connected `2K₂`-Free Subcubic Graphs

This module establishes the sharp vertex-order upper bound for finite connected `2K₂`-free simple
graphs of maximum degree at most `3`: every such graph has at most `7` vertices. It also provides
equivalent formulations via `SimpleGraph.maxDegree`, `SimpleGraph.IsInducedSubgraphFree`, and
`SimpleGraph.IsInducedMatching`, together with a `7`-vertex sharpness witness and strict separation
witnesses showing none of the three hypotheses (connectedness, degree at most `3`, and
`2K₂`-freeness) can be omitted. All results are proved unconditionally under standard Lean axioms.

## Main definitions

- `PaperLib.SimpleGraph.twoK2FreeSevenGraph`: `7`-vertex connected `2K₂`-free subcubic sharpness
  witness obtained from a `5`-cycle by adjoining two adjacent vertices.
- `PaperLib.SimpleGraph.instDecidableRelTwoK2FreeSevenGraph`: decidable adjacency instance for
  `PaperLib.SimpleGraph.twoK2FreeSevenGraph`.

## Main results

- `PaperLib.SimpleGraph.card_le_seven_of_connected_of_degree_le_three_of_isEmpty_twoK2Graph`:
  every finite connected `2K₂`-free simple graph with every vertex of degree at most `3` has at
  most `7` vertices.
- `PaperLib.SimpleGraph.card_le_seven_of_connected_of_maxDegree_le_three_of_isEmpty_twoK2Graph`:
  `SimpleGraph.maxDegree ≤ 3` formulation of the order bound.
- `PaperLib.SimpleGraph.isInducedSubgraphFree_twoK2Graph_iff`: equivalence between
  `H.IsInducedSubgraphFree twoK2Graph` and absence of a `2`-edge induced matching in `H`.
- `PaperLib.SimpleGraph.card_le_seven_of_connected_of_degree_le_three_of_isInducedSubgraphFree`,
  `PaperLib.SimpleGraph.card_le_seven_of_connected_of_maxDegree_le_three_of_isInducedSubgraphFree`,
  `PaperLib.SimpleGraph.card_le_seven_of_connected_of_degree_le_three_of_not_isInducedMatching`:
  equivalently phrased corollaries using `SimpleGraph.IsInducedSubgraphFree` and
  `SimpleGraph.IsInducedMatching`.
- `PaperLib.SimpleGraph.twoK2FreeSevenGraph_adj`,
  `PaperLib.SimpleGraph.twoK2FreeSevenGraph_connected`,
  `PaperLib.SimpleGraph.twoK2FreeSevenGraph_degree_le_three`,
  `PaperLib.SimpleGraph.twoK2FreeSevenGraph_maxDegree_eq_three`,
  `PaperLib.SimpleGraph.isEmpty_twoK2Graph_embedding_twoK2FreeSevenGraph`,
  `PaperLib.SimpleGraph.exists_connected_degree_le_three_isEmpty_twoK2Graph_card_eq_seven`:
  sharp `7`-vertex witness attaining equality in the upper bound.
- `PaperLib.SimpleGraph.nonempty_twoK2Graph_embedding_pathGraph_eight`,
  `PaperLib.SimpleGraph.exists_connected_degree_le_three_seven_lt_card`,
  `PaperLib.SimpleGraph.isEmpty_twoK2Graph_embedding_completeBipartiteGraph_of_subsingleton_left`,
  `PaperLib.SimpleGraph.isEmpty_twoK2Graph_embedding_completeBipartiteGraph_one_seven`,
  `PaperLib.SimpleGraph.exists_connected_isEmpty_twoK2Graph_seven_lt_card`,
  `PaperLib.SimpleGraph.exists_degree_le_three_isEmpty_twoK2Graph_seven_lt_card`:
  separation witnesses showing necessity of `2K₂`-freeness (`pathGraph 8`), degree at most `3`
  (`completeBipartiteGraph (Fin 1) (Fin 7)`), and connectedness (`⊥` on `Fin 8`).

## References

* F. R. K. Chung, A. Gyárfás, Z. Tuza, and W. T. Trotter, *The maximum number of edges in
  $2K_2$-free graphs of bounded degree*, Discrete Mathematics **81** (1990), 129–135,
  doi:10.1016/0012-365x(90)90144-7.
* N. M. M. de Abreu, *Old and new results on algebraic connectivity of graphs*, Linear Algebra and
  its Applications **423** (2006), no. 1, 53–73, doi:10.1016/j.laa.2006.08.017.
* B. Bollobás, *Modern Graph Theory*, Graduate Texts in Mathematics **184**, Springer, 1998,
  doi:10.1007/978-1-4612-0619-4.
* S. Jukna, *Extremal Combinatorics*, 2nd ed., Springer, 2011, doi:10.1007/978-3-642-17364-6.

## Tags

simple graph, 2K2-free, induced matching, subcubic graph, extremal graph theory
-/

public section

open _root_.SimpleGraph

namespace PaperLib.SimpleGraph

/-! ### 1. Induced `C₅` Case -/

section InducedC5Case

private lemma cycleGraph_five_adj_succ (i : Fin 5) : (cycleGraph 5).Adj i (i + 1) := by
  fin_cases i <;> decide

private lemma cycleGraph_five_adj_pred (i : Fin 5) : (cycleGraph 5).Adj i (i - 1) := by
  fin_cases i <;> decide

private lemma cycleGraph_five_pred_ne_succ (i : Fin 5) : i - 1 ≠ i + 1 := by
  fin_cases i <;> decide

private lemma cycleGraph_five_adj_opp (i : Fin 5) : (cycleGraph 5).Adj (i + 2) (i + 3) := by
  fin_cases i <;> decide

private lemma cycleGraph_five_not_adj_opp_left (i : Fin 5) : ¬ (cycleGraph 5).Adj i (i + 2) := by
  fin_cases i <;> decide

private lemma cycleGraph_five_not_adj_opp_right (i : Fin 5) : ¬ (cycleGraph 5).Adj i (i + 3) := by
  fin_cases i <;> decide

private lemma cycleGraph_five_opp_ne_left (i : Fin 5) : i + 2 ≠ i := by
  fin_cases i <;> decide

private lemma cycleGraph_five_opp_ne_right (i : Fin 5) : i + 3 ≠ i := by
  fin_cases i <;> decide

private lemma cycleGraph_five_exists_adj_ne_pair (a b : Fin 5) :
    ∃ u v : Fin 5, (cycleGraph 5).Adj u v ∧ u ≠ a ∧ u ≠ b ∧ v ≠ a ∧ v ≠ b := by
  fin_cases a <;> fin_cases b <;> decide

private lemma exists_cycleGraph_five_adj_notMem {A : Finset (Fin 5)} (hA : A.card ≤ 2) :
    ∃ u v : Fin 5, (cycleGraph 5).Adj u v ∧ u ∉ A ∧ v ∉ A := by
  have hpair : ∃ a b : Fin 5, ∀ x ∈ A, x = a ∨ x = b := by
    rcases Nat.lt_or_eq_of_le hA with hlt | h2
    · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hlt) with h0 | h1
      · refine ⟨0, 0, fun x hx ↦ ?_⟩
        rw [Finset.card_eq_zero.mp (Nat.lt_one_iff.mp h0)] at hx
        exact False.elim (Finset.notMem_empty x hx)
      · obtain ⟨a, ha⟩ := Finset.card_eq_one.mp h1
        refine ⟨a, a, fun x hx ↦ Or.inl ?_⟩
        rw [ha, Finset.mem_singleton] at hx
        exact hx
    · obtain ⟨a, b, _, hab⟩ := Finset.card_eq_two.mp h2
      refine ⟨a, b, fun x hx ↦ ?_⟩
      rw [hab, Finset.mem_insert, Finset.mem_singleton] at hx
      exact hx
  obtain ⟨a, b, hab⟩ := hpair
  obtain ⟨u, v, huv, hua, hub, hva, hvb⟩ := cycleGraph_five_exists_adj_ne_pair a b
  exact ⟨u, v, huv, fun hu ↦ (hab u hu).elim hua hub, fun hv ↦ (hab v hv).elim hva hvb⟩

private lemma exists_adj_range_of_isEmpty_twoK2Graph {V : Type*} [Fintype V]
    {H : SimpleGraph V} [DecidableRel H.Adj] (hconn : H.Connected)
    (hdeg : ∀ v : V, H.degree v ≤ 3) (hfree : IsEmpty (twoK2Graph ↪g H))
    (f : cycleGraph 5 ↪g H) (z : V) :
    ∃ i : Fin 5, H.Adj z (f i) := by
  classical
  by_contra hz
  push Not at hz
  let Bad : Finset V := Finset.univ.filter fun w ↦ ∀ i : Fin 5, ¬ H.Adj w (f i)
  have hzBad : z ∈ Bad := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩
  let P : Finset (V × Fin 5) := Bad ×ˢ (Finset.univ : Finset (Fin 5))
  have hPne : P.Nonempty := ⟨(z, 0), Finset.mem_product.mpr ⟨hzBad, Finset.mem_univ 0⟩⟩
  obtain ⟨⟨w₀, i₀⟩, hw₀P, hw₀min⟩ := P.exists_min_image (fun p ↦ H.dist p.1 (f p.2)) hPne
  have hw₀Bad : w₀ ∈ Bad := (Finset.mem_product.mp hw₀P).1
  have hw₀_nadj : ∀ j : Fin 5, ¬ H.Adj w₀ (f j) := (Finset.mem_filter.mp hw₀Bad).2
  have hw₀_not_mem : ∀ j : Fin 5, w₀ ≠ f j := fun j h ↦ by
    have hadj : H.Adj (f j) (f (j + 1)) := f.map_adj_iff.mpr (cycleGraph_five_adj_succ j)
    exact hw₀_nadj (j + 1) (h ▸ hadj)
  let d := H.dist w₀ (f i₀)
  have hd_ge : 2 ≤ d :=
    hconn.one_lt_dist_of_ne_of_not_adj (hw₀_not_mem i₀) (hw₀_nadj i₀)
  obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist w₀ (f i₀)
  let x := p.getVert (d - 2)
  let y := p.getVert (d - 1)
  have hxy : H.Adj x y := by
    have hlt : d - 2 < p.length := by omega
    simpa [x, y, show d - 2 + 1 = d - 1 by omega] using p.adj_getVert_succ hlt
  have hdist_x : H.dist w₀ x ≤ d - 2 :=
    (dist_le (p.take (d - 2))).trans (by simp)
  have hx_nadj : ∀ j : Fin 5, ¬ H.Adj x (f j) := fun j hadj ↦ by
    have hle : H.dist w₀ (f j) ≤ d - 1 := by
      have htri : H.dist w₀ (f j) ≤ H.dist w₀ x + H.dist x (f j) := hconn.dist_triangle
      have h1 : H.dist x (f j) = 1 := dist_eq_one_iff_adj.mpr hadj
      omega
    have hmemP : (w₀, j) ∈ P := Finset.mem_product.mpr ⟨hw₀Bad, Finset.mem_univ j⟩
    have hmin : d ≤ H.dist w₀ (f j) := hw₀min (w₀, j) hmemP
    omega
  have hx_not_mem : ∀ j : Fin 5, x ≠ f j := fun j h ↦
    hx_nadj (j + 1) (h ▸ f.map_adj_iff.mpr (cycleGraph_five_adj_succ j))
  let Ny : Finset (Fin 5) := Finset.univ.filter fun j ↦ H.Adj y (f j)
  have hNy_card : Ny.card ≤ 2 := by
    have hinj : ∀ j ∈ Ny, ∀ k ∈ Ny, f j = f k → j = k := fun _ _ _ _ h ↦ f.injective h
    have hsub : insert x (Ny.image f) ⊆ H.neighborFinset y := by
      intro u hu
      rcases Finset.mem_insert.mp hu with rfl | hu'
      · exact (mem_neighborFinset _ _ _).mpr hxy.symm
      · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hu'
        exact (mem_neighborFinset _ _ _).mpr (Finset.mem_filter.mp hj).2
    have hx_not_img : x ∉ Ny.image f := by
      intro hximg
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hximg
      exact hx_not_mem j hj.symm
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hx_not_img, Finset.card_image_of_injOn hinj,
      card_neighborFinset_eq_degree] at hcard
    have := hdeg y
    omega
  obtain ⟨u, v, huv_adj, huNy, hvNy⟩ := exists_cycleGraph_five_adj_notMem hNy_card
  have hyu : ¬ H.Adj y (f u) := fun h ↦ huNy (Finset.mem_filter.mpr ⟨Finset.mem_univ u, h⟩)
  have hyv : ¬ H.Adj y (f v) := fun h ↦ hvNy (Finset.mem_filter.mpr ⟨Finset.mem_univ v, h⟩)
  exact hfree.false (twoK2GraphEmbedding hxy (f.map_adj_iff.mpr huv_adj)
    (hx_nadj u) (hx_nadj v) hyu hyv)

private lemma two_le_card_adj_range {V : Type*} [Fintype V]
    {H : SimpleGraph V} [DecidableRel H.Adj] (hconn : H.Connected)
    (hdeg : ∀ v : V, H.degree v ≤ 3) (hfree : IsEmpty (twoK2Graph ↪g H))
    (f : cycleGraph 5 ↪g H) (z : V) :
    2 ≤ (Finset.univ.filter fun i : Fin 5 ↦ H.Adj z (f i)).card := by
  classical
  obtain ⟨i, hi_adj⟩ := exists_adj_range_of_isEmpty_twoK2Graph hconn hdeg hfree f z
  let Nz : Finset (Fin 5) := Finset.univ.filter fun j : Fin 5 ↦ H.Adj z (f j)
  have hiNz : i ∈ Nz := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi_adj⟩
  by_contra hlt
  change ¬ 2 ≤ Nz.card at hlt
  have hle1 : Nz.card ≤ 1 := by omega
  have hall : ∀ j ∈ Nz, j = i := fun j hj ↦ Finset.card_le_one.mp hle1 j hj i hiNz
  have hzj : ¬ H.Adj z (f (i + 2)) := fun h ↦
    cycleGraph_five_opp_ne_left i (hall (i + 2) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
  have hzk : ¬ H.Adj z (f (i + 3)) := fun h ↦
    cycleGraph_five_opp_ne_right i (hall (i + 3) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
  have hjk : H.Adj (f (i + 2)) (f (i + 3)) :=
    f.map_adj_iff.mpr (cycleGraph_five_adj_opp i)
  have hij : ¬ H.Adj (f i) (f (i + 2)) := fun h ↦
    cycleGraph_five_not_adj_opp_left i (f.map_adj_iff.mp h)
  have hik : ¬ H.Adj (f i) (f (i + 3)) := fun h ↦
    cycleGraph_five_not_adj_opp_right i (f.map_adj_iff.mp h)
  exact hfree.false (twoK2GraphEmbedding hi_adj hjk hzj hzk hij hik)

private lemma card_le_seven_of_hasInducedCycle_five {V : Type*} [Fintype V]
    {H : SimpleGraph V} [DecidableRel H.Adj] (hconn : H.Connected)
    (hdeg : ∀ v : V, H.degree v ≤ 3) (hfree : IsEmpty (twoK2Graph ↪g H))
    (hc5 : H.HasInducedCycle 5) :
    Fintype.card V ≤ 7 := by
  classical
  obtain ⟨f⟩ := hc5
  let C : Finset V := Finset.univ.image f
  have hC_card : C.card = 5 := by
    rw [Finset.card_image_of_injective _ f.injective, Finset.card_fin]
  let O : Finset V := Finset.univ \ C
  have hO_card : O.card = Fintype.card V - 5 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ C), Finset.card_univ, hC_card]
  have hcount :
      ∑ u ∈ C, (O.filter (H.Adj u)).card = ∑ z ∈ O, (C.filter (H.Adj z)).card := by
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_
    simp [H.adj_comm]
  have hupper : ∑ u ∈ C, (O.filter (H.Adj u)).card ≤ 5 := by
    have hpt : ∀ u ∈ C, (O.filter (H.Adj u)).card ≤ 1 := by
      intro u hu
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu
      let a := f (i - 1)
      let b := f (i + 1)
      have hab_ne : a ≠ b := f.injective.ne (cycleGraph_five_pred_ne_succ i)
      have ha_adj : H.Adj (f i) a := f.map_adj_iff.mpr (cycleGraph_five_adj_pred i)
      have hb_adj : H.Adj (f i) b := f.map_adj_iff.mpr (cycleGraph_five_adj_succ i)
      have ha_C : a ∈ C := Finset.mem_image.mpr ⟨i - 1, Finset.mem_univ _, rfl⟩
      have hb_C : b ∈ C := Finset.mem_image.mpr ⟨i + 1, Finset.mem_univ _, rfl⟩
      have hsub : ({a, b} : Finset V) ∪ O.filter (H.Adj (f i)) ⊆ H.neighborFinset (f i) := by
        intro w hw
        rcases Finset.mem_union.mp hw with hwab | hwO
        · rcases Finset.mem_insert.mp hwab with rfl | hwb
          · exact (mem_neighborFinset _ _ _).mpr ha_adj
          · rw [Finset.mem_singleton.mp hwb]
            exact (mem_neighborFinset _ _ _).mpr hb_adj
        · exact (mem_neighborFinset _ _ _).mpr (Finset.mem_filter.mp hwO).2
      have hdisj : Disjoint ({a, b} : Finset V) (O.filter (H.Adj (f i))) := by
        rw [Finset.disjoint_left]
        intro w hwab hwO
        have hwO' : w ∈ O := (Finset.mem_filter.mp hwO).1
        have hw_not_C : w ∉ C := (Finset.mem_sdiff.mp hwO').2
        rcases Finset.mem_insert.mp hwab with rfl | hwb
        · exact hw_not_C ha_C
        · rw [Finset.mem_singleton.mp hwb] at hw_not_C
          exact hw_not_C hb_C
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_pair hab_ne,
        card_neighborFinset_eq_degree] at hcard
      have := hdeg (f i)
      omega
    calc ∑ u ∈ C, (O.filter (H.Adj u)).card
        ≤ ∑ _u ∈ C, 1 := Finset.sum_le_sum hpt
      _ = 5 := by simp [hC_card]
  have hlower : 2 * O.card ≤ ∑ z ∈ O, (C.filter (H.Adj z)).card := by
    have hpt : ∀ z ∈ O, 2 ≤ (C.filter (H.Adj z)).card := fun z _ ↦ by
      have himg : C.filter (H.Adj z) =
          (Finset.univ.filter fun i : Fin 5 ↦ H.Adj z (f i)).image f := by
        ext u
        simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and, C]
        constructor
        · rintro ⟨⟨i, rfl⟩, hadj⟩
          exact ⟨i, hadj, rfl⟩
        · rintro ⟨i, hadj, rfl⟩
          exact ⟨⟨i, rfl⟩, hadj⟩
      rw [himg, Finset.card_image_of_injective _ f.injective]
      exact two_le_card_adj_range hconn hdeg hfree f z
    calc 2 * O.card
        = ∑ _z ∈ O, 2 := by simp [Nat.mul_comm]
      _ ≤ ∑ z ∈ O, (C.filter (H.Adj z)).card := Finset.sum_le_sum hpt
  omega

end InducedC5Case

/-! ### 2. `C₅`-Free Case via Minimal Connected Dominating Set -/

section C5FreeCase

private lemma connected_induce_univ {V : Type*} {H : SimpleGraph V} (hconn : H.Connected) :
    (H.induce (Set.univ : Set V)).Connected :=
  hconn.map ⟨fun x ↦ ⟨x, Set.mem_univ x⟩, id⟩ fun ⟨x, _⟩ ↦ ⟨x, rfl⟩

private lemma exists_induced_p3_of_not_isClique {V : Type*} {H : SimpleGraph V}
    {D : Set V} (hconn : (H.induce D).Connected) (hncl : ¬ H.IsClique D) :
    ∃ a ∈ D, ∃ b ∈ D, ∃ c ∈ D, H.Adj a b ∧ H.Adj b c ∧ ¬ H.Adj a c ∧ a ≠ c := by
  rw [IsClique, Set.Pairwise] at hncl
  push Not at hncl
  obtain ⟨u, huD, v, hvD, huv, hnadj⟩ := hncl
  have hdist : 1 < (H.induce D).dist ⟨u, huD⟩ ⟨v, hvD⟩ :=
    hconn.one_lt_dist_of_ne_of_not_adj (fun h ↦ huv (congrArg Subtype.val h)) hnadj
  obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist ⟨u, huD⟩ ⟨v, hvD⟩
  obtain ⟨a, b, c, hab, hbc, hnac, hac⟩ := p.exists_adj_adj_not_adj_ne hp hdist
  exact ⟨a.1, a.2, b.1, b.2, c.1, c.2, hab, hbc, hnac, fun h ↦ hac (Subtype.ext h)⟩

private lemma exists_adj_not_reachable_of_walk {V : Type*} [DecidableEq V]
    {H : SimpleGraph V} {D : Finset V} {a b : V} (hb' : b ∈ (D.erase a : Set V))
    {u v : (D : Set V)} (p : (H.induce (D : Set V)).Walk u v)
    (hu' : u.1 ∈ (D.erase a : Set V))
    (hunreach : ¬ (H.induce ((D.erase a : Finset V) : Set V)).Reachable
      ⟨b, hb'⟩ ⟨u.1, hu'⟩)
    (hv_reach : ∀ hv' : v.1 ∈ (D.erase a : Set V),
      (H.induce ((D.erase a : Finset V) : Set V)).Reachable ⟨b, hb'⟩ ⟨v.1, hv'⟩) :
    ∃ a' : V, ∃ ha' : a' ∈ (D.erase a : Set V),
      H.Adj a a' ∧
        ¬ (H.induce ((D.erase a : Finset V) : Set V)).Reachable ⟨b, hb'⟩ ⟨a', ha'⟩ := by
  induction p with
  | nil => exact False.elim (hunreach (hv_reach hu'))
  | cons hadj _p' ih =>
    rename_i x w z
    by_cases hwa : w.1 = a
    · exact ⟨x.1, hu', hwa ▸ hadj.symm, hunreach⟩
    · have hw' : w.1 ∈ ((D.erase a : Finset V) : Set V) :=
        Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hwa, w.2⟩)
      have hwunreach :
          ¬ (H.induce ((D.erase a : Finset V) : Set V)).Reachable ⟨b, hb'⟩ ⟨w.1, hw'⟩ := by
        intro hreach
        have hadj' : (H.induce ((D.erase a : Finset V) : Set V)).Adj ⟨w.1, hw'⟩ ⟨x.1, hu'⟩ :=
          hadj.symm
        exact hunreach (hreach.trans hadj'.reachable)
      exact ih hw' hwunreach hv_reach

private lemma exists_pendant_of_minimal_conn_dom {V : Type*} [DecidableEq V]
    {H : SimpleGraph V} {D : Finset V}
    (hD_dom : ∀ v : V, v ∈ D ∨ ∃ u ∈ D, H.Adj u v)
    (hD_conn : (H.induce (D : Set V)).Connected)
    (hD_min : ∀ a ∈ D,
      ¬ ((∀ v : V, v ∈ D.erase a ∨ ∃ u ∈ D.erase a, H.Adj u v) ∧
          (H.induce ((D.erase a : Finset V) : Set V)).Connected))
    {a b c : V} (ha : a ∈ D) (hb : b ∈ D) (hc : c ∈ D)
    (hab : H.Adj a b) (hbc : H.Adj b c) (hac_ne : a ≠ c) :
    ∃ a' : V, H.Adj a a' ∧ ¬ H.Adj b a' ∧ ¬ H.Adj c a' := by
  by_cases hdom' : ∀ v : V, v ∈ D.erase a ∨ ∃ u ∈ D.erase a, H.Adj u v
  · have hnconn' : ¬ (H.induce ((D.erase a : Finset V) : Set V)).Connected :=
      fun hc' ↦ hD_min a ha ⟨hdom', hc'⟩
    have hb' : b ∈ ((D.erase a : Finset V) : Set V) :=
      Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hab.ne.symm, hb⟩)
    have hc' : c ∈ ((D.erase a : Finset V) : Set V) :=
      Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hac_ne.symm, hc⟩)
    have hne' : Nonempty ((D.erase a : Finset V) : Set V) := ⟨⟨b, hb'⟩⟩
    have hq : ∃ q : ((D.erase a : Finset V) : Set V),
        ¬ (H.induce ((D.erase a : Finset V) : Set V)).Reachable ⟨b, hb'⟩ q := by
      by_contra! hall
      exact hnconn' ⟨fun y z ↦ (hall y).symm.trans (hall z)⟩
    obtain ⟨q, hq_unreach⟩ := hq
    have hqD : q.1 ∈ (D : Set V) := Finset.erase_subset a D q.2
    obtain ⟨p⟩ := hD_conn ⟨q.1, hqD⟩ ⟨b, hb⟩
    obtain ⟨a', ha', haa', ha'_unreach⟩ :=
      exists_adj_not_reachable_of_walk hb' p q.2 hq_unreach fun _ ↦ Reachable.refl _
    have hnba' : ¬ H.Adj b a' := fun hadj ↦
      ha'_unreach (Adj.reachable (show (H.induce _).Adj ⟨b, hb'⟩ ⟨a', ha'⟩ from hadj))
    have hnca' : ¬ H.Adj c a' := fun hadj ↦ by
      have hbc' : (H.induce ((D.erase a : Finset V) : Set V)).Adj ⟨b, hb'⟩ ⟨c, hc'⟩ := hbc
      have hca' : (H.induce ((D.erase a : Finset V) : Set V)).Adj ⟨c, hc'⟩ ⟨a', ha'⟩ := hadj
      exact ha'_unreach (hbc'.reachable.trans hca'.reachable)
    exact ⟨a', haa', hnba', hnca'⟩
  · push Not at hdom'
    obtain ⟨a', ha'_not_mem, ha'_nadj⟩ := hdom'
    have hb_erase : b ∈ D.erase a := Finset.mem_erase.mpr ⟨hab.ne.symm, hb⟩
    have hc_erase : c ∈ D.erase a := Finset.mem_erase.mpr ⟨hac_ne.symm, hc⟩
    have hnba' : ¬ H.Adj b a' := ha'_nadj b hb_erase
    have hnca' : ¬ H.Adj c a' := ha'_nadj c hc_erase
    have ha'_ne_a : a' ≠ a := fun h ↦ hnba' (h ▸ hab.symm)
    have ha'_not_D : a' ∉ D := fun h ↦ ha'_not_mem (Finset.mem_erase.mpr ⟨ha'_ne_a, h⟩)
    obtain ⟨u, huD, hua'⟩ := (hD_dom a').resolve_left ha'_not_D
    have hua : u = a := by
      by_contra hne
      exact ha'_nadj u (Finset.mem_erase.mpr ⟨hne, huD⟩) hua'
    exact ⟨a', hua ▸ hua', hnba', hnca'⟩

private lemma card_le_seven_of_dominating_clique {V : Type*} [Fintype V]
    {H : SimpleGraph V} [DecidableRel H.Adj] (hdeg : ∀ v : V, H.degree v ≤ 3)
    {D : Finset V} (hDne : D.Nonempty) (hDcl : H.IsClique (D : Set V))
    (hDdom : ∀ v : V, v ∈ D ∨ ∃ u ∈ D, H.Adj u v) :
    Fintype.card V ≤ 7 := by
  classical
  obtain ⟨v₀, hv₀⟩ := hDne
  have hd_le : D.card ≤ 4 := by
    have hsub : D.erase v₀ ⊆ H.neighborFinset v₀ := fun w hw ↦ by
      rw [Finset.mem_erase] at hw
      exact (mem_neighborFinset _ _ _).mpr (hDcl hv₀ hw.2 hw.1.symm)
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hv₀, card_neighborFinset_eq_degree] at h1
    have := hdeg v₀
    omega
  have h1_le : 1 ≤ D.card := Finset.card_pos.mpr ⟨v₀, hv₀⟩
  have hdeg_out : ∀ v ∈ D, ((Finset.univ \ D).filter (H.Adj v)).card ≤ 4 - D.card := by
    intro v hv
    have hsub : D.erase v ∪ (Finset.univ \ D).filter (H.Adj v) ⊆ H.neighborFinset v := by
      intro w hw
      rcases Finset.mem_union.mp hw with hwD | hwO
      · rw [Finset.mem_erase] at hwD
        exact (mem_neighborFinset _ _ _).mpr (hDcl hv hwD.2 hwD.1.symm)
      · exact (mem_neighborFinset _ _ _).mpr (Finset.mem_filter.mp hwO).2
    have hdisj : Disjoint (D.erase v) ((Finset.univ \ D).filter (H.Adj v)) := by
      rw [Finset.disjoint_left]
      intro w hw1 hw2
      exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hw2).1).2 (Finset.erase_subset v D hw1)
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_erase_of_mem hv,
      card_neighborFinset_eq_degree] at hcard
    have := hdeg v
    omega
  have hbi : Finset.univ \ D ⊆ D.biUnion fun v ↦ (Finset.univ \ D).filter (H.Adj v) := by
    intro w hw
    have hwD : w ∉ D := (Finset.mem_sdiff.mp hw).2
    obtain ⟨v, hvD, hvw⟩ := (hDdom w).resolve_left hwD
    exact Finset.mem_biUnion.mpr ⟨v, hvD, Finset.mem_filter.mpr ⟨hw, hvw⟩⟩
  have hcompl : (Finset.univ \ D).card ≤ D.card * (4 - D.card) :=
    (Finset.card_le_card hbi).trans <|
      Finset.card_biUnion_le.trans <|
        (Finset.sum_le_sum hdeg_out).trans_eq (by simp)
  have hsplit : Fintype.card V - D.card = (Finset.univ \ D).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ D), Finset.card_univ]
  have hbound : Fintype.card V ≤ D.card + D.card * (4 - D.card) := by omega
  rcases show D.card = 1 ∨ D.card = 2 ∨ D.card = 3 ∨ D.card = 4 by omega with
    h | h | h | h <;> simp only [h] at hbound <;> omega

private lemma card_le_seven_of_not_hasInducedCycle_five {V : Type*} [Fintype V]
    {H : SimpleGraph V} [DecidableRel H.Adj] (hconn : H.Connected)
    (hdeg : ∀ v : V, H.degree v ≤ 3) (hfree : IsEmpty (twoK2Graph ↪g H))
    (hc5 : ¬ H.HasInducedCycle 5) :
    Fintype.card V ≤ 7 := by
  classical
  let DomConn : Finset (Finset V) :=
    Finset.univ.filter fun D : Finset V ↦
      (∀ v : V, v ∈ D ∨ ∃ u ∈ D, H.Adj u v) ∧ (H.induce (D : Set V)).Connected
  have huniv : Finset.univ ∈ DomConn := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun v ↦ Or.inl (Finset.mem_univ v), ?_⟩
    rw [Finset.coe_univ]
    exact connected_induce_univ hconn
  obtain ⟨D, hD_mem, hD_min_card⟩ :=
    DomConn.exists_min_image Finset.card ⟨Finset.univ, huniv⟩
  obtain ⟨hD_dom, hD_conn⟩ := (Finset.mem_filter.mp hD_mem).2
  have hD_min : ∀ a ∈ D,
      ¬ ((∀ v : V, v ∈ D.erase a ∨ ∃ u ∈ D.erase a, H.Adj u v) ∧
          (H.induce ((D.erase a : Finset V) : Set V)).Connected) := fun a ha h' ↦ by
    have hmem' : D.erase a ∈ DomConn := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h'⟩
    have hle := hD_min_card (D.erase a) hmem'
    have hlt := Finset.card_erase_lt_of_mem ha
    omega
  have hDcl : H.IsClique (D : Set V) := by
    by_contra hncl
    obtain ⟨a, ha, b, hb, c, hc, hab, hbc, hnac, hac_ne⟩ :=
      exists_induced_p3_of_not_isClique hD_conn hncl
    obtain ⟨a', haa', hnba', hnca'⟩ :=
      exists_pendant_of_minimal_conn_dom hD_dom hD_conn hD_min ha hb hc hab hbc hac_ne
    obtain ⟨c', hcc', hnbc', hnac'⟩ :=
      exists_pendant_of_minimal_conn_dom hD_dom hD_conn hD_min
        hc hb ha hbc.symm hab.symm hac_ne.symm
    by_cases ha'c' : H.Adj a' c'
    · exact hc5 ((hasInducedCycle_five_iff H).mpr
        ⟨a', a, b, c, c', haa'.symm, hab, hbc, hcc', ha'c'.symm,
          fun h ↦ hnba' h.symm, fun h ↦ hnca' h.symm, hnac, hnac', hnbc'⟩)
    · exact hfree.false (twoK2GraphEmbedding haa'.symm hcc'
        (fun h ↦ hnca' h.symm) ha'c' hnac hnac')
  have hDne : D.Nonempty := by
    obtain ⟨⟨v, hv⟩⟩ := hD_conn.nonempty
    exact ⟨v, hv⟩
  exact card_le_seven_of_dominating_clique hdeg hDne hDcl hD_dom

end C5FreeCase

/-! ### 3. Main Order Bound and Equivalences -/

section MainTheorems

/-- Every finite connected `2K₂`-free simple graph in which every vertex has degree at most `3`
has at most `7` vertices. -/
theorem card_le_seven_of_connected_of_degree_le_three_of_isEmpty_twoK2Graph
    {V : Type*} [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (hconn : H.Connected) (hdeg : ∀ v : V, H.degree v ≤ 3)
    (hfree : IsEmpty (twoK2Graph ↪g H)) :
    Fintype.card V ≤ 7 := by
  by_cases hc5 : H.HasInducedCycle 5
  · exact card_le_seven_of_hasInducedCycle_five hconn hdeg hfree hc5
  · exact card_le_seven_of_not_hasInducedCycle_five hconn hdeg hfree hc5

/-- Maximum-degree variant: every finite connected `2K₂`-free simple graph with
`H.maxDegree ≤ 3` has at most `7` vertices. -/
theorem card_le_seven_of_connected_of_maxDegree_le_three_of_isEmpty_twoK2Graph
    {V : Type*} [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (hconn : H.Connected) (hdeg : H.maxDegree ≤ 3)
    (hfree : IsEmpty (twoK2Graph ↪g H)) :
    Fintype.card V ≤ 7 :=
  card_le_seven_of_connected_of_degree_le_three_of_isEmpty_twoK2Graph H hconn
    (fun v ↦ (H.degree_le_maxDegree v).trans hdeg) hfree

/-- A graph `H` is induced-`2K₂`-free if and only if it has no `2`-edge induced matching. -/
theorem isInducedSubgraphFree_twoK2Graph_iff {V : Type*} (H : SimpleGraph V) :
    H.IsInducedSubgraphFree twoK2Graph ↔
      ¬ ∃ e₁ e₂ : Sym2 V, e₁ ≠ e₂ ∧ H.IsInducedMatching {e₁, e₂} := by
  rw [isInducedSubgraphFree_iff,
    exists_isInducedMatching_card_two_iff_nonempty_twoK2Graph_embedding, not_nonempty_iff]

/-- `SimpleGraph.IsInducedSubgraphFree` variant: every finite connected induced-`2K₂`-free simple
graph with every vertex of degree at most `3` has at most `7` vertices. -/
theorem card_le_seven_of_connected_of_degree_le_three_of_isInducedSubgraphFree
    {V : Type*} [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (hconn : H.Connected) (hdeg : ∀ v : V, H.degree v ≤ 3)
    (hfree : H.IsInducedSubgraphFree twoK2Graph) :
    Fintype.card V ≤ 7 :=
  card_le_seven_of_connected_of_degree_le_three_of_isEmpty_twoK2Graph H hconn hdeg
    ((isInducedSubgraphFree_iff H twoK2Graph).mp hfree)

/-- `SimpleGraph.IsInducedSubgraphFree` and `SimpleGraph.maxDegree` variant: every finite connected
induced-`2K₂`-free simple graph with `H.maxDegree ≤ 3` has at most `7` vertices. -/
theorem card_le_seven_of_connected_of_maxDegree_le_three_of_isInducedSubgraphFree
    {V : Type*} [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (hconn : H.Connected) (hdeg : H.maxDegree ≤ 3)
    (hfree : H.IsInducedSubgraphFree twoK2Graph) :
    Fintype.card V ≤ 7 :=
  card_le_seven_of_connected_of_maxDegree_le_three_of_isEmpty_twoK2Graph H hconn hdeg
    ((isInducedSubgraphFree_iff H twoK2Graph).mp hfree)

/-- Induced-matching variant: every finite connected simple graph with every vertex of degree at
most `3` and no `2`-edge induced matching has at most `7` vertices. -/
theorem card_le_seven_of_connected_of_degree_le_three_of_not_isInducedMatching
    {V : Type*} [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (hconn : H.Connected) (hdeg : ∀ v : V, H.degree v ≤ 3)
    (hfree : ¬ ∃ e₁ e₂ : Sym2 V, e₁ ≠ e₂ ∧ H.IsInducedMatching {e₁, e₂}) :
    Fintype.card V ≤ 7 :=
  card_le_seven_of_connected_of_degree_le_three_of_isInducedSubgraphFree H hconn hdeg
    ((isInducedSubgraphFree_twoK2Graph_iff H).mpr hfree)

end MainTheorems

/-! ### 4. Sharpness and Separation Witnesses -/

section Witnesses

/-- A connected `7`-vertex `2K₂`-free simple graph with maximum degree `3`, obtained from a
`5`-cycle on `0..4` by adjoining two adjacent vertices `5` (adjacent to `0`, `2`, `6`) and `6`
(adjacent to `1`, `3`, `5`). -/
@[expose] def twoK2FreeSevenGraph : SimpleGraph (Fin 7) where
  Adj u v :=
    let a := min u.val v.val
    let b := max u.val v.val
    (a = 0 ∧ (b = 1 ∨ b = 4 ∨ b = 5)) ∨
    (a = 1 ∧ (b = 2 ∨ b = 6)) ∨
    (a = 2 ∧ (b = 3 ∨ b = 5)) ∨
    (a = 3 ∧ (b = 4 ∨ b = 6)) ∨
    (a = 5 ∧ b = 6)
  symm := ⟨fun u v h ↦ by simpa only [min_comm, max_comm] using h⟩
  loopless := ⟨fun u h ↦ by fin_cases u <;> simp at h⟩

/-- Adjacency characterization of `PaperLib.SimpleGraph.twoK2FreeSevenGraph`. -/
theorem twoK2FreeSevenGraph_adj (u v : Fin 7) :
    twoK2FreeSevenGraph.Adj u v ↔
      let a := min u.val v.val
      let b := max u.val v.val
      (a = 0 ∧ (b = 1 ∨ b = 4 ∨ b = 5)) ∨
      (a = 1 ∧ (b = 2 ∨ b = 6)) ∨
      (a = 2 ∧ (b = 3 ∨ b = 5)) ∨
      (a = 3 ∧ (b = 4 ∨ b = 6)) ∨
      (a = 5 ∧ b = 6) :=
  Iff.rfl

/-- Decidable adjacency instance for `PaperLib.SimpleGraph.twoK2FreeSevenGraph`. -/
instance instDecidableRelTwoK2FreeSevenGraph :
    DecidableRel twoK2FreeSevenGraph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (
    let a := min u.val v.val
    let b := max u.val v.val
    (a = 0 ∧ (b = 1 ∨ b = 4 ∨ b = 5)) ∨
    (a = 1 ∧ (b = 2 ∨ b = 6)) ∨
    (a = 2 ∧ (b = 3 ∨ b = 5)) ∨
    (a = 3 ∧ (b = 4 ∨ b = 6)) ∨
    (a = 5 ∧ b = 6)))

/-- `PaperLib.SimpleGraph.twoK2FreeSevenGraph` is connected. -/
theorem twoK2FreeSevenGraph_connected : twoK2FreeSevenGraph.Connected := by
  refine (connected_iff_exists_forall_reachable _).mpr ⟨0, fun v ↦ ?_⟩
  have h01 : twoK2FreeSevenGraph.Adj 0 1 := by decide
  have h12 : twoK2FreeSevenGraph.Adj 1 2 := by decide
  have h23 : twoK2FreeSevenGraph.Adj 2 3 := by decide
  have h04 : twoK2FreeSevenGraph.Adj 0 4 := by decide
  have h05 : twoK2FreeSevenGraph.Adj 0 5 := by decide
  have h16 : twoK2FreeSevenGraph.Adj 1 6 := by decide
  fin_cases v
  · exact Reachable.refl 0
  · exact h01.reachable
  · exact h01.reachable.trans h12.reachable
  · exact (h01.reachable.trans h12.reachable).trans h23.reachable
  · exact h04.reachable
  · exact h05.reachable
  · exact h01.reachable.trans h16.reachable

/-- Every vertex of `PaperLib.SimpleGraph.twoK2FreeSevenGraph` has degree at most `3`. -/
theorem twoK2FreeSevenGraph_degree_le_three (v : Fin 7) :
    twoK2FreeSevenGraph.degree v ≤ 3 := by
  fin_cases v <;> decide

/-- `PaperLib.SimpleGraph.twoK2FreeSevenGraph` has maximum degree `3`. -/
theorem twoK2FreeSevenGraph_maxDegree_eq_three : twoK2FreeSevenGraph.maxDegree = 3 := by
  refine le_antisymm (maxDegree_le_of_forall_degree_le _ 3 twoK2FreeSevenGraph_degree_le_three) ?_
  have h0 : twoK2FreeSevenGraph.degree 0 = 3 := by decide
  exact h0 ▸ twoK2FreeSevenGraph.degree_le_maxDegree 0

private lemma twoK2FreeSevenGraph_no_induced_matching (a b : Fin 7)
    (hab : twoK2FreeSevenGraph.Adj a b) :
    ∀ c d : Fin 7, twoK2FreeSevenGraph.Adj c d →
      twoK2FreeSevenGraph.Adj a c ∨ twoK2FreeSevenGraph.Adj a d ∨
        twoK2FreeSevenGraph.Adj b c ∨ twoK2FreeSevenGraph.Adj b d := by
  fin_cases a <;> fin_cases b
  all_goals
    first
    | exact absurd hab (by decide)
    | decide

/-- `PaperLib.SimpleGraph.twoK2FreeSevenGraph` contains no induced `2K₂`. -/
theorem isEmpty_twoK2Graph_embedding_twoK2FreeSevenGraph :
    IsEmpty (twoK2Graph ↪g twoK2FreeSevenGraph) := by
  refine ⟨fun f ↦ ?_⟩
  have hab : twoK2FreeSevenGraph.Adj (f (.inl 0)) (f (.inl 1)) :=
    f.map_adj_iff.mpr (by decide)
  have hcd : twoK2FreeSevenGraph.Adj (f (.inr 0)) (f (.inr 1)) :=
    f.map_adj_iff.mpr (by decide)
  have hac : ¬ twoK2FreeSevenGraph.Adj (f (.inl 0)) (f (.inr 0)) := fun h ↦
    absurd (f.map_adj_iff.mp h) (by decide)
  have had : ¬ twoK2FreeSevenGraph.Adj (f (.inl 0)) (f (.inr 1)) := fun h ↦
    absurd (f.map_adj_iff.mp h) (by decide)
  have hbc : ¬ twoK2FreeSevenGraph.Adj (f (.inl 1)) (f (.inr 0)) := fun h ↦
    absurd (f.map_adj_iff.mp h) (by decide)
  have hbd : ¬ twoK2FreeSevenGraph.Adj (f (.inl 1)) (f (.inr 1)) := fun h ↦
    absurd (f.map_adj_iff.mp h) (by decide)
  rcases twoK2FreeSevenGraph_no_induced_matching _ _ hab _ _ hcd with h | h | h | h
  · exact hac h
  · exact had h
  · exact hbc h
  · exact hbd h

/-- Sharpness witness: there exists a finite connected `2K₂`-free simple graph with every vertex
of degree at most `3` and exactly `7` vertices. -/
theorem exists_connected_degree_le_three_isEmpty_twoK2Graph_card_eq_seven :
    ∃ (V : Type) (_ : Fintype V) (H : SimpleGraph V) (_ : DecidableRel H.Adj),
      H.Connected ∧ (∀ v : V, H.degree v ≤ 3) ∧
        IsEmpty (twoK2Graph ↪g H) ∧ Fintype.card V = 7 :=
  ⟨Fin 7, inferInstance, twoK2FreeSevenGraph, inferInstance,
    twoK2FreeSevenGraph_connected, twoK2FreeSevenGraph_degree_le_three,
    isEmpty_twoK2Graph_embedding_twoK2FreeSevenGraph, Fintype.card_fin 7⟩

/-- The `8`-vertex path graph `pathGraph 8` contains an induced `2K₂`. -/
theorem nonempty_twoK2Graph_embedding_pathGraph_eight :
    Nonempty (twoK2Graph ↪g pathGraph 8) :=
  ⟨twoK2GraphEmbedding (G := pathGraph 8) (v₀ := 0) (v₁ := 1) (v₂ := 3) (v₃ := 4)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)⟩

/-- Separation witness for `2K₂`-freeness: `pathGraph 8` is connected with every vertex of degree
at most `3` and `8 > 7` vertices (showing `IsEmpty (twoK2Graph ↪g H)` cannot be omitted). -/
theorem exists_connected_degree_le_three_seven_lt_card :
    ∃ (V : Type) (_ : Fintype V) (H : SimpleGraph V) (_ : DecidableRel H.Adj),
      H.Connected ∧ (∀ v : V, H.degree v ≤ 3) ∧ 7 < Fintype.card V := by
  refine ⟨Fin 8, inferInstance, pathGraph 8, inferInstance,
    connected_pathGraph.mpr (by decide), fun v ↦ ?_, by decide⟩
  fin_cases v <;> decide

/-- Any complete bipartite graph `completeBipartiteGraph U W` with `Subsingleton U` is
`2K₂`-free. -/
theorem isEmpty_twoK2Graph_embedding_completeBipartiteGraph_of_subsingleton_left
    {U W : Type*} [Subsingleton U] :
    IsEmpty (twoK2Graph ↪g completeBipartiteGraph U W) := by
  refine ⟨fun f ↦ ?_⟩
  have hL : (completeBipartiteGraph U W).Adj (f (.inl 0)) (f (.inl 1)) :=
    f.map_adj_iff.mpr (by decide)
  have hR : (completeBipartiteGraph U W).Adj (f (.inr 0)) (f (.inr 1)) :=
    f.map_adj_iff.mpr (by decide)
  have get_left : ∀ x y : U ⊕ W, (completeBipartiteGraph U W).Adj x y →
      ∃ u : U, x = .inl u ∨ y = .inl u := by
    rintro (u | u) (v | v) hxy
    · simp at hxy
    · exact ⟨u, Or.inl rfl⟩
    · exact ⟨v, Or.inr rfl⟩
    · simp at hxy
  obtain ⟨u₁, hu₁⟩ := get_left _ _ hL
  obtain ⟨u₂, hu₂⟩ := get_left _ _ hR
  have hu : u₁ = u₂ := Subsingleton.elim u₁ u₂
  subst hu
  rcases hu₁ with h1 | h1 <;> rcases hu₂ with h2 | h2
  · exact absurd (f.injective (h1.trans h2.symm)) (by decide)
  · exact absurd (f.injective (h1.trans h2.symm)) (by decide)
  · exact absurd (f.injective (h1.trans h2.symm)) (by decide)
  · exact absurd (f.injective (h1.trans h2.symm)) (by decide)

/-- The star graph `completeBipartiteGraph (Fin 1) (Fin 7)` is `2K₂`-free. -/
theorem isEmpty_twoK2Graph_embedding_completeBipartiteGraph_one_seven :
    IsEmpty (twoK2Graph ↪g completeBipartiteGraph (Fin 1) (Fin 7)) :=
  isEmpty_twoK2Graph_embedding_completeBipartiteGraph_of_subsingleton_left

/-- Separation witness for the degree bound: `completeBipartiteGraph (Fin 1) (Fin 7)` is
connected and `2K₂`-free with `8 > 7` vertices (showing `∀ v, H.degree v ≤ 3` cannot be
omitted). -/
theorem exists_connected_isEmpty_twoK2Graph_seven_lt_card :
    ∃ (V : Type) (_ : Fintype V) (H : SimpleGraph V) (_ : DecidableRel H.Adj),
      H.Connected ∧ IsEmpty (twoK2Graph ↪g H) ∧ 7 < Fintype.card V := by
  refine ⟨Fin 1 ⊕ Fin 7, inferInstance, completeBipartiteGraph (Fin 1) (Fin 7),
    fun x y ↦ inferInstanceAs (Decidable (x.isLeft ∧ y.isRight ∨ x.isRight ∧ y.isLeft)),
    ?_, isEmpty_twoK2Graph_embedding_completeBipartiteGraph_one_seven, by decide⟩
  refine (connected_iff_exists_forall_reachable _).mpr ⟨.inl 0, fun x ↦ ?_⟩
  rcases x with i | j
  · rw [Fin.eq_zero i]
  · exact (show (completeBipartiteGraph (Fin 1) (Fin 7)).Adj (.inl 0) (.inr j) by simp).reachable

/-- Separation witness for connectedness: the edgeless graph `⊥` on `Fin 8` has every vertex of
degree `0 ≤ 3` and is `2K₂`-free with `8 > 7` vertices (showing `H.Connected` cannot be
omitted). -/
theorem exists_degree_le_three_isEmpty_twoK2Graph_seven_lt_card :
    ∃ (V : Type) (_ : Fintype V) (H : SimpleGraph V) (_ : DecidableRel H.Adj),
      (∀ v : V, H.degree v ≤ 3) ∧ IsEmpty (twoK2Graph ↪g H) ∧ 7 < Fintype.card V := by
  refine ⟨Fin 8, inferInstance, ⊥, inferInstance, fun v ↦ by simp, ⟨fun f ↦ ?_⟩, by decide⟩
  exact f.map_adj_iff.mpr (by decide : twoK2Graph.Adj (.inl 0) (.inl 1))

end Witnesses

end PaperLib.SimpleGraph
