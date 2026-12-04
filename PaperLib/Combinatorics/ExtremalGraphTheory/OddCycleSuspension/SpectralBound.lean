/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.ExtremalGraphTheory.BipartiteEditDistance
public import PaperLib.Combinatorics.ExtremalGraphTheory.ErdosGallaiCliques
public import PaperLib.Combinatorics.SpectralGraph.SpectralRadius
public import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan

import PaperLib.Combinatorics.ExtremalGraphTheory.EdgeCriticalStability
import PaperLib.Combinatorics.ExtremalGraphTheory.TuranStability
import PaperLib.Combinatorics.SimpleGraph.EdgeCritical
import Mathlib.Combinatorics.SimpleGraph.Walk.Maps
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Spectral Radius Bounds and Bipartite Cores in Odd-Cycle-Free Graphs

This module proves two foundational structural and spectral results for odd-cycle-free finite
simple graphs in Lean with standard axioms:

1. **Zhai–Lin–Shu spectral radius bound**: for every finite `C_{2ℓ+1}`-free simple graph `G`
   (`2 ≤ ℓ`) with `m = #G.edgeFinset` edges, every vertex neighborhood induces a
   `P_{2ℓ}`-free subgraph (`IsPathGraphFree (2 * ℓ - 1)`), yielding the sharp quadratic bound
   `ρ(G)^2 ≤ m + (ℓ - 1) ρ(G)` (`1 ≤ ℓ`), the Zhai–Lin–Shu formula
   `ρ(G) ≤ (ℓ - 1/2 + √(4m + (ℓ - 1/2)^2)) / 2`, and its linear-radical corollary
   `ρ(G) ≤ √m + ℓ`.
2. **Zou–Li–Peng bipartite-core lemma**: for fixed `ℓ ≥ 2` and `c ≥ 2`, every sufficiently large
   `n`-vertex `C_{2ℓ+1}`-free simple graph with at least `(n - c)^2 / 4` edges admits an induced
   bipartite core `W` of size at least `n - 2c` in which every vertex of `W` has at least `11c`
   neighbors in `W` (`11c ≤ (G.induce W).minDegree`) and every vertex outside `W` has strictly
   fewer than `11c` neighbors in `W`.
3. **Concrete positive and negative witnesses**: `cycleGraph 4` (`C_5`-free), `⊤` on `Fin 5`
   (not `C_5`-free, `ρ = 4`), and balanced bipartite Turán graphs `turanGraph n 2` witnessing
   joint satisfiability of the bipartite-core hypotheses.

## Main declarations

- **Neighborhood path-freeness and Zhai–Lin–Shu spectral bounds**:
  `SimpleGraph.isPathGraphFree_induce_neighborSet_of_free_cycleGraph`,
  `SimpleGraph.isPathGraphFree_induce_neighborFinset_of_free_cycleGraph`,
  `SimpleGraph.adjSpectralRadius_sq_le_of_free_cycleGraph_odd`,
  `SimpleGraph.adjSpectralRadius_le_of_free_cycleGraph_odd`,
  `SimpleGraph.adjSpectralRadius_le_sqrt_add_of_free_cycleGraph_odd`.
- **Induced minimum degree bridge and Zou–Li–Peng bipartite-core lemma**:
  `SimpleGraph.le_minDegree_induce_iff_forall_le_degreeIn`,
  `SimpleGraph.exists_bipartite_core_of_free_cycleGraph_odd`,
  `SimpleGraph.exists_bipartite_core_of_free_cycleGraph_odd_nat`.
- **Concrete witnesses**:
  `SimpleGraph.free_cycleGraph_five_cycleGraph_four`,
  `SimpleGraph.adjSpectralRadius_cycleGraph_four_le_zhai_lin_shu`,
  `SimpleGraph.not_free_cycleGraph_five_top_fin_five`,
  `SimpleGraph.adjSpectralRadius_top_fin_five`,
  `SimpleGraph.free_cycleGraph_odd_turanGraph_two`,
  `SimpleGraph.exists_turanGraph_two_bipartite_core`.
-/

public section

open Finset
open scoped Matrix

namespace SimpleGraph

/-! ### 1. Neighborhood Path-Freeness and Zhai–Lin–Shu Spectral Radius Bound -/

section SpectralBound

/-- Closing a path `q` of positive length with a common external neighbor `u ∉ q.support` of both
endpoints produces a copy of `cycleGraph (q.length + 2)`. -/
private lemma not_free_cycleGraph_of_isPath_adj {V : Type*} {G : SimpleGraph V}
    {u a b : V} {q : G.Walk a b} (hq : q.IsPath) (hu : u ∉ q.support)
    (hua : G.Adj u a) (hub : G.Adj u b) (hlen : 1 ≤ q.length) :
    ¬ (cycleGraph (q.length + 2)).Free G := by
  intro hfree
  let c : G.Walk b b := Walk.cons hub.symm (Walk.cons hua q)
  have hc_len : c.length = q.length + 2 := by simp [c]
  have hc : c.IsCycle :=
    Walk.isCycle_iff_isPath_tail_and_le_length.mpr ⟨hq.cons hu, by rw [hc_len]; omega⟩
  exact hfree ((cycleGraph_isContained_iff (by omega)).mpr ⟨b, c, hc, hc_len⟩)

/-- If `G` is `cycleGraph (k + 2)`-free (`1 ≤ k`), then for every vertex `u`, the subgraph induced
on `G.neighborSet u` contains no path of length `k`. -/
theorem isPathGraphFree_induce_neighborSet_of_free_cycleGraph {V : Type*}
    {G : SimpleGraph V} {k : ℕ} (hk : 1 ≤ k) (hfree : (cycleGraph (k + 2)).Free G) (u : V) :
    (G.induce (G.neighborSet u)).IsPathGraphFree k := by
  rw [isPathGraphFree_iff_not_exists_isPath_length_eq]
  rintro ⟨a, b, p, hp, hlen⟩
  let f : G.induce (G.neighborSet u) →g G := ⟨Subtype.val, fun h ↦ h⟩
  let q : G.Walk a.1 b.1 := p.map f
  have hq : q.IsPath := hp.map Subtype.val_injective
  have hq_len : q.length = k := (p.length_map f).trans hlen
  have hu : u ∉ q.support := by
    rw [show q.support = p.support.map f from p.support_map f, List.mem_map]
    rintro ⟨x, _, hxu⟩
    exact (G.ne_of_adj x.2) hxu.symm
  exact not_free_cycleGraph_of_isPath_adj hq hu a.2 b.2 (by omega) (hq_len ▸ hfree)

/-- Finite-graph `neighborFinset` specialization: if `G` is `cycleGraph (k + 2)`-free (`1 ≤ k`),
then `(G.induce (G.neighborFinset u : Set V)).IsPathGraphFree k`. -/
theorem isPathGraphFree_induce_neighborFinset_of_free_cycleGraph {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} (hk : 1 ≤ k)
    (hfree : (cycleGraph (k + 2)).Free G) (u : V) :
    (G.induce (G.neighborFinset u : Set V)).IsPathGraphFree k := by
  rw [coe_neighborFinset]
  exact isPathGraphFree_induce_neighborSet_of_free_cycleGraph hk hfree u

private lemma isPathGraphFree_induce_of_subset {V : Type*} {G : SimpleGraph V} {S T : Finset V}
    {k : ℕ} (hST : S ⊆ T) (hT : (G.induce (T : Set V)).IsPathGraphFree k) :
    (G.induce (S : Set V)).IsPathGraphFree k := by
  intro a b p hp
  let emb : (S : Set V) ↪ (T : Set V) :=
    ⟨fun x ↦ ⟨x.1, hST x.2⟩, fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)⟩
  let hom : G.induce (S : Set V) →g G.induce (T : Set V) := ⟨emb, fun h ↦ h⟩
  simpa only [Walk.length_map] using hT (p.map hom) (hp.map emb.injective)

/-- Weighted Erdős–Gallai inequality on ordered adjacent pairs in an induced subgraph `G[S]`. -/
private lemma sum_min_neighborFinsetIn_le_of_isPathGraphFree {V : Type*}
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} (hk : 1 ≤ k) {S : Finset V}
    (hS : (G.induce (S : Set V)).IsPathGraphFree k) {y : V → ℝ} (hy : ∀ v ∈ S, 0 ≤ y v) :
    ∑ v ∈ S, ∑ w ∈ G.neighborFinsetIn S v, min (y v) (y w) ≤
      ((k - 1 : ℕ) : ℝ) * ∑ v ∈ S, y v := by
  classical
  induction hn : S.card using Nat.strongRecOn generalizing S y with
  | ind n ih =>
    rcases S.eq_empty_or_nonempty with rfl | hne
    · simp
    · obtain ⟨v₀, hv₀S, hv₀_min⟩ := S.exists_min_image y hne
      let m₀ : ℝ := y v₀
      have hm₀ : 0 ≤ m₀ := hy v₀ hv₀S
      let y' : V → ℝ := fun v ↦ y v - m₀
      have hy' : ∀ v ∈ S, 0 ≤ y' v := fun v hv ↦ sub_nonneg.mpr (hv₀_min v hv)
      have hy'0 : y' v₀ = 0 := sub_self (y v₀)
      have hmin_shift : ∀ v ∈ S, ∀ w ∈ G.neighborFinsetIn S v,
          min (y v) (y w) = m₀ + min (y' v) (y' w) := fun v _ w _ ↦ by
        dsimp only [y', m₀]
        rcases le_total (y v) (y w) with hvw | hvw
        · rw [min_eq_left hvw, min_eq_left (sub_le_sub_right hvw _), add_sub_cancel]
        · rw [min_eq_right hvw, min_eq_right (sub_le_sub_right hvw _), add_sub_cancel]
      have hsplit : ∑ v ∈ S, ∑ w ∈ G.neighborFinsetIn S v, min (y v) (y w) =
          (2 * (G.induce (S : Set V)).edgeFinset.card : ℝ) * m₀ +
            ∑ v ∈ S, ∑ w ∈ G.neighborFinsetIn S v, min (y' v) (y' w) := by
        calc
          ∑ v ∈ S, ∑ w ∈ G.neighborFinsetIn S v, min (y v) (y w)
              = ∑ v ∈ S, ∑ w ∈ G.neighborFinsetIn S v, (m₀ + min (y' v) (y' w)) :=
                Finset.sum_congr rfl fun v hv ↦
                  Finset.sum_congr rfl fun w hw ↦ hmin_shift v hv w hw
          _ = (∑ v ∈ S, (G.degreeIn S v : ℝ) * m₀) +
                ∑ v ∈ S, ∑ w ∈ G.neighborFinsetIn S v, min (y' v) (y' w) := by
                simp_rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, G.degreeIn_def]
          _ = (2 * (G.induce (S : Set V)).edgeFinset.card : ℝ) * m₀ +
                ∑ v ∈ S, ∑ w ∈ G.neighborFinsetIn S v, min (y' v) (y' w) := by
                rw [← Finset.sum_mul]
                have hhand : (∑ v ∈ S, (G.degreeIn S v : ℝ)) =
                    2 * ((G.induce (S : Set V)).edgeFinset.card : ℝ) := by
                  exact_mod_cast G.sum_degreeIn_eq_two_mul_card_edgeFinset_induce S
                rw [hhand]
      let S' : Finset V := S.erase v₀
      have herase_sum : ∑ v ∈ S, ∑ w ∈ G.neighborFinsetIn S v, min (y' v) (y' w) =
          ∑ v ∈ S', ∑ w ∈ G.neighborFinsetIn S' v, min (y' v) (y' w) := by
        rw [← Finset.add_sum_erase S _ hv₀S]
        have hv₀_term : ∑ w ∈ G.neighborFinsetIn S v₀, min (y' v₀) (y' w) = 0 :=
          Finset.sum_eq_zero fun w hw ↦ by
            rw [hy'0, min_eq_left (hy' w (G.neighborFinsetIn_subset S v₀ hw))]
        rw [hv₀_term, zero_add]
        refine Finset.sum_congr rfl fun v hv ↦ ?_
        have hvS : v ∈ S := mem_of_mem_erase hv
        by_cases hadj : G.Adj v v₀
        · have hv₀_in : v₀ ∈ G.neighborFinsetIn S v := mem_neighborFinsetIn.mpr ⟨hv₀S, hadj⟩
          have herase_nbhd : (G.neighborFinsetIn S v).erase v₀ = G.neighborFinsetIn S' v := by
            ext w; simp only [S', mem_erase, mem_neighborFinsetIn]; tauto
          rw [← Finset.add_sum_erase _ _ hv₀_in, herase_nbhd, hy'0, min_eq_right (hy' v hvS),
            zero_add]
        · have heq_nbhd : G.neighborFinsetIn S v = G.neighborFinsetIn S' v := by
            ext w
            simp only [S', mem_neighborFinsetIn, mem_erase]
            exact ⟨fun ⟨hwS, hvw⟩ ↦ ⟨⟨fun hw0 ↦ hadj (hw0 ▸ hvw), hwS⟩, hvw⟩,
              fun ⟨⟨_, hwS⟩, hvw⟩ ↦ ⟨hwS, hvw⟩⟩
          rw [heq_nbhd]
      have heg : (2 * (G.induce (S : Set V)).edgeFinset.card : ℝ) ≤
          ((k - 1 : ℕ) : ℝ) * (S.card : ℝ) := by
        have hnat := hS.two_mul_card_edgeFinset_le hk
        have hcard_S : Fintype.card (S : Set V) = S.card := by simp
        rw [hcard_S] at hnat
        exact_mod_cast hnat
      have hih := ih S'.card (hn ▸ card_erase_lt_of_mem hv₀S)
        (isPathGraphFree_induce_of_subset (erase_subset v₀ S) hS)
        (fun v hv ↦ hy' v (mem_of_mem_erase hv)) rfl
      have hy_decomp : (S.card : ℝ) * m₀ + ∑ v ∈ S', y' v = ∑ v ∈ S, y v := by
        have hsum_y' : ∑ v ∈ S, y' v = ∑ v ∈ S', y' v := by
          rw [← Finset.add_sum_erase S _ hv₀S, hy'0, zero_add]
        rw [← hsum_y']
        simp only [y', Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
        ring
      rw [hsplit, herase_sum]
      calc
        (2 * (G.induce (S : Set V)).edgeFinset.card : ℝ) * m₀ +
            ∑ v ∈ S', ∑ w ∈ G.neighborFinsetIn S' v, min (y' v) (y' w)
            ≤ (((k - 1 : ℕ) : ℝ) * (S.card : ℝ)) * m₀ +
                ((k - 1 : ℕ) : ℝ) * ∑ v ∈ S', y' v :=
              add_le_add (mul_le_mul_of_nonneg_right heg hm₀) hih
        _ = ((k - 1 : ℕ) : ℝ) * ((S.card : ℝ) * m₀ + ∑ v ∈ S', y' v) := by ring
        _ = ((k - 1 : ℕ) : ℝ) * ∑ v ∈ S, y v := by rw [hy_decomp]

/-- Double-sum edge decomposition around a maximum-entry vertex `u` (`y u = 1`, `y ≤ 1`). -/
private lemma two_mul_sq_le_two_mul_card_edgeFinset_add_sum_min {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u : V} {y : V → ℝ} {r : ℝ}
    (hy1 : ∀ v, y v ≤ 1)
    (heig : ∀ v, ∑ w ∈ G.neighborFinset v, y w = r * y v) (hu1 : y u = 1) :
    2 * r ^ 2 ≤ 2 * (G.edgeFinset.card : ℝ) +
      ∑ v ∈ G.neighborFinset u, ∑ w ∈ G.neighborFinsetIn (G.neighborFinset u) v,
        min (y v) (y w) := by
  classical
  let N : Finset V := G.neighborFinset u
  have hr_eq : r = ∑ v ∈ N, y v := by
    have h := heig u; rwa [hu1, mul_one, eq_comm] at h
  have hr_sq : r ^ 2 = (∑ v ∈ N, ∑ w ∈ G.neighborFinsetIn N v, y w) +
      (∑ v ∈ N, ∑ w ∈ G.neighborFinsetIn Nᶜ v, y w) := by
    calc
      r ^ 2 = r * ∑ v ∈ N, y v := by rw [sq]; congr 1
      _ = ∑ v ∈ N, ∑ w ∈ G.neighborFinset v, y w := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun v _ ↦ (heig v).symm
      _ = ∑ v ∈ N, (∑ w ∈ G.neighborFinsetIn N v, y w +
            ∑ w ∈ G.neighborFinsetIn Nᶜ v, y w) := by
          refine Finset.sum_congr rfl fun v _ ↦ ?_
          have hunion : G.neighborFinset v =
              G.neighborFinsetIn N v ∪ G.neighborFinsetIn Nᶜ v := by
            ext w; simp only [mem_neighborFinset, mem_union, mem_neighborFinsetIn, mem_compl]; tauto
          rw [hunion, Finset.sum_union (disjoint_compl_right.mono
            (G.neighborFinsetIn_subset N v) (G.neighborFinsetIn_subset Nᶜ v))]
      _ = (∑ v ∈ N, ∑ w ∈ G.neighborFinsetIn N v, y w) +
            (∑ v ∈ N, ∑ w ∈ G.neighborFinsetIn Nᶜ v, y w) := Finset.sum_add_distrib
  have hswap : ∑ v ∈ N, ∑ w ∈ G.neighborFinsetIn N v, y w =
      ∑ v ∈ N, ∑ w ∈ G.neighborFinsetIn N v, y v := by
    simp_rw [G.neighborFinsetIn_def, Finset.sum_filter]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by simp [adj_comm]
  have hinside : 2 * (∑ v ∈ N, ∑ w ∈ G.neighborFinsetIn N v, y w) ≤
      2 * ((G.induce (N : Set V)).edgeFinset.card : ℝ) +
        ∑ v ∈ N, ∑ w ∈ G.neighborFinsetIn N v, min (y v) (y w) := by
    have h2 : 2 * (∑ v ∈ N, ∑ w ∈ G.neighborFinsetIn N v, y w) =
        ∑ v ∈ N, ∑ w ∈ G.neighborFinsetIn N v, (y v + y w) := by
      calc
        2 * (∑ v ∈ N, ∑ w ∈ G.neighborFinsetIn N v, y w)
            = (∑ v ∈ N, ∑ w ∈ G.neighborFinsetIn N v, y v) +
                (∑ v ∈ N, ∑ w ∈ G.neighborFinsetIn N v, y w) := by rw [← hswap]; ring
        _ = ∑ v ∈ N, ∑ w ∈ G.neighborFinsetIn N v, (y v + y w) := by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_add_distrib ..).symm
    have hpt : ∀ v w : V, y v + y w ≤ 1 + min (y v) (y w) := fun v w ↦ by
      rcases le_total (y v) (y w) with hvw | hvw
      · rw [min_eq_left hvw]; linarith [hy1 w]
      · rw [min_eq_right hvw]; linarith [hy1 v]
    calc
      2 * (∑ v ∈ N, ∑ w ∈ G.neighborFinsetIn N v, y w)
          ≤ ∑ v ∈ N, ∑ w ∈ G.neighborFinsetIn N v, (1 + min (y v) (y w)) :=
          h2.trans_le (Finset.sum_le_sum fun v _ ↦ Finset.sum_le_sum fun w _ ↦ hpt v w)
      _ = (∑ v ∈ N, (G.degreeIn N v : ℝ)) +
            ∑ v ∈ N, ∑ w ∈ G.neighborFinsetIn N v, min (y v) (y w) := by
          simp_rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, G.degreeIn_def]
      _ = 2 * ((G.induce (N : Set V)).edgeFinset.card : ℝ) +
            ∑ v ∈ N, ∑ w ∈ G.neighborFinsetIn N v, min (y v) (y w) := by
          congr 1; exact_mod_cast G.sum_degreeIn_eq_two_mul_card_edgeFinset_induce N
  have hcross : ∑ v ∈ N, ∑ w ∈ G.neighborFinsetIn Nᶜ v, y w ≤ (G.cutEdgeCount N Nᶜ : ℝ) := by
    calc
      ∑ v ∈ N, ∑ w ∈ G.neighborFinsetIn Nᶜ v, y w
          ≤ ∑ v ∈ N, ∑ _w ∈ G.neighborFinsetIn Nᶜ v, (1 : ℝ) :=
            Finset.sum_le_sum fun v _ ↦ Finset.sum_le_sum fun w _ ↦ hy1 w
      _ = ∑ v ∈ N, (G.degreeIn Nᶜ v : ℝ) := by
            simp_rw [Finset.sum_const, nsmul_eq_mul, mul_one, G.degreeIn_def]
      _ = (G.cutEdgeCount N Nᶜ : ℝ) := by
            exact_mod_cast (G.cutEdgeCount_eq_sum_degreeIn_left N Nᶜ).symm
  have hedge_tot : ((G.induce (N : Set V)).edgeFinset.card : ℝ) + (G.cutEdgeCount N Nᶜ : ℝ) ≤
      (G.edgeFinset.card : ℝ) := by
    have hpart := G.cutEdgeCount_add_induce_eq_card_edgeFinset (isBipartition_compl N)
    exact_mod_cast (by omega : (G.induce (N : Set V)).edgeFinset.card + G.cutEdgeCount N Nᶜ ≤
      G.edgeFinset.card)
  linarith

/-- **Quadratic spectral bound for odd-cycle-free graphs**: if `1 ≤ ℓ` and `G` is
`cycleGraph (2 * ℓ + 1)`-free, then
`G.adjSpectralRadius ^ 2 ≤ G.edgeFinset.card + (ℓ - 1) * G.adjSpectralRadius`. -/
theorem adjSpectralRadius_sq_le_of_free_cycleGraph_odd {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (hfree : (cycleGraph (2 * ℓ + 1)).Free G) :
    G.adjSpectralRadius ^ 2 ≤
      (G.edgeFinset.card : ℝ) + ((ℓ : ℝ) - 1) * G.adjSpectralRadius := by
  classical
  rcases isEmpty_or_nonempty V with hV | hV
  · simp
  · set r : ℝ := G.adjSpectralRadius
    obtain ⟨x, hx_nn, hx1, heig⟩ := G.exists_unit_nonneg_eigenvector_adjSpectralRadius
    obtain ⟨u, -, hu_max⟩ := Finset.univ.exists_max_image x Finset.univ_nonempty
    have hxu_pos : 0 < x u := by
      have hx_ne : x ≠ 0 := fun h0 ↦ by simp [h0] at hx1
      obtain ⟨v₀, hv₀⟩ := Function.ne_iff.mp hx_ne
      exact lt_of_lt_of_le ((hx_nn v₀).lt_of_ne' hv₀) (hu_max v₀ (mem_univ v₀))
    let y : V → ℝ := fun v ↦ x v / x u
    have hy0 : ∀ v, 0 ≤ y v := fun v ↦ div_nonneg (hx_nn v) hxu_pos.le
    have hy1 : ∀ v, y v ≤ 1 := fun v ↦ (div_le_one hxu_pos).mpr (hu_max v (mem_univ v))
    have hu1 : y u = 1 := div_self hxu_pos.ne'
    have hy_eig : ∀ v, ∑ w ∈ G.neighborFinset v, y w = r * y v := fun v ↦ by
      have hv := congrFun heig v
      simp only [adjMatrix_mulVec_apply, Pi.smul_apply, smul_eq_mul] at hv
      dsimp only [y]; rw [← Finset.sum_div, hv, mul_div_assoc]
    have hr_sum : ∑ v ∈ G.neighborFinset u, y v = r := by simpa [hu1] using hy_eig u
    have hpf : (G.induce (G.neighborFinset u : Set V)).IsPathGraphFree (2 * ℓ - 1) := by
      have hk2 : (2 * ℓ - 1) + 2 = 2 * ℓ + 1 := by omega
      exact isPathGraphFree_induce_neighborFinset_of_free_cycleGraph (by omega)
        (hk2.symm ▸ hfree) u
    have hmin_bound := sum_min_neighborFinsetIn_le_of_isPathGraphFree (by omega : 1 ≤ 2 * ℓ - 1)
      hpf (fun v _ ↦ hy0 v)
    have hk_cast : (((2 * ℓ - 1 - 1 : ℕ)) : ℝ) = 2 * ((ℓ : ℝ) - 1) := by
      have hsub : 2 * ℓ - 1 - 1 = 2 * (ℓ - 1) := by omega
      rw [hsub, Nat.cast_mul, Nat.cast_two, Nat.cast_sub hℓ, Nat.cast_one]
    rw [hk_cast, hr_sum] at hmin_bound
    have hdouble := two_mul_sq_le_two_mul_card_edgeFinset_add_sum_min hy1 hy_eig hu1
    linarith

/-- **Zhai–Lin–Shu spectral radius bound**: for `2 ≤ ℓ` and any finite `cycleGraph (2 * ℓ + 1)`-free
simple graph `G`,
`G.adjSpectralRadius ≤ (ℓ - 1 / 2 + √(4 * #G.edgeFinset + (ℓ - 1 / 2) ^ 2)) / 2`. -/
theorem adjSpectralRadius_le_of_free_cycleGraph_odd {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {ℓ : ℕ} (hℓ : 2 ≤ ℓ)
    (hfree : (cycleGraph (2 * ℓ + 1)).Free G) :
    G.adjSpectralRadius ≤
      ((ℓ : ℝ) - 1 / 2 + Real.sqrt (4 * (G.edgeFinset.card : ℝ) + ((ℓ : ℝ) - 1 / 2) ^ 2)) / 2 := by
  set r : ℝ := G.adjSpectralRadius
  set m : ℝ := (G.edgeFinset.card : ℝ)
  set a : ℝ := (ℓ : ℝ) - 1 / 2
  have hr_nn : 0 ≤ r := G.adjSpectralRadius_nonneg
  have hm_nn : 0 ≤ m := Nat.cast_nonneg _
  have hℓ_real : (2 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
  have hquad := adjSpectralRadius_sq_le_of_free_cycleGraph_odd (by omega : 1 ≤ ℓ) hfree
  have hquad' : r ^ 2 ≤ m + a * r := by
    have hle : ((ℓ : ℝ) - 1) * r ≤ a * r :=
      mul_le_mul_of_nonneg_right (by dsimp only [a]; linarith) hr_nn
    linarith
  have hsq : (2 * r - a) ^ 2 ≤ (Real.sqrt (4 * m + a ^ 2)) ^ 2 := by
    rw [Real.sq_sqrt (by positivity)]; nlinarith
  have hroot : 2 * r - a ≤ Real.sqrt (4 * m + a ^ 2) :=
    (abs_le_of_sq_le_sq' hsq (Real.sqrt_nonneg _)).2
  linarith

/-- **Linear-radical Zhai–Lin–Shu corollary**: for `2 ≤ ℓ` and any finite
`cycleGraph (2 * ℓ + 1)`-free simple graph `G`,
`G.adjSpectralRadius ≤ √(#G.edgeFinset) + ℓ`. -/
theorem adjSpectralRadius_le_sqrt_add_of_free_cycleGraph_odd {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {ℓ : ℕ} (hℓ : 2 ≤ ℓ)
    (hfree : (cycleGraph (2 * ℓ + 1)).Free G) :
    G.adjSpectralRadius ≤ Real.sqrt (G.edgeFinset.card : ℝ) + (ℓ : ℝ) := by
  have hmain := adjSpectralRadius_le_of_free_cycleGraph_odd hℓ hfree
  set m : ℝ := (G.edgeFinset.card : ℝ)
  set a : ℝ := (ℓ : ℝ) - 1 / 2
  have hm_nn : 0 ≤ m := Nat.cast_nonneg _
  have hℓ_real : (2 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
  have ha_nn : 0 ≤ a := by dsimp only [a]; linarith
  have hsqrt_le : Real.sqrt (4 * m + a ^ 2) ≤ 2 * Real.sqrt m + a := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * Real.sqrt m + a)]
    refine Real.sqrt_le_sqrt ?_
    have hsq_m : (Real.sqrt m) ^ 2 = m := Real.sq_sqrt hm_nn
    have hprod_nn : 0 ≤ 4 * a * Real.sqrt m := by positivity
    nlinarith
  have ha_le : a ≤ (ℓ : ℝ) := by dsimp only [a]; linarith
  linarith

end SpectralBound

/-! ### 2. Induced Minimum Degree Bridge and Iterative Low-Degree Peeling -/

section PeelingAndMinDegree

/-- For any nonempty vertex finset `W`, `d ≤ (G.induce (W : Set V)).minDegree` holds if and only if
`d ≤ G.degreeIn W w` for every `w ∈ W`. -/
theorem le_minDegree_induce_iff_forall_le_degreeIn {V : Type*} {G : SimpleGraph V}
    [DecidableRel G.Adj] {W : Finset V} (hW : W.Nonempty) (d : ℕ) :
    d ≤ (G.induce (W : Set V)).minDegree ↔ ∀ w ∈ W, d ≤ G.degreeIn W w := by
  have : Nonempty (W : Set V) := hW.to_subtype
  refine ⟨fun hd w hw ↦ ?_, fun hall ↦ ?_⟩
  · rw [G.degreeIn_eq_degree_induce hw]
    exact hd.trans ((G.induce (W : Set V)).minDegree_le_degree ⟨w, hw⟩)
  · refine (G.induce (W : Set V)).le_minDegree_of_forall_le_degree d fun w ↦ ?_
    rw [← G.degreeIn_eq_degree_induce w.2]
    exact hall w.1 w.2

private lemma card_edgeFinset_induce_erase_add_degreeIn {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {S : Finset V} {u : V} (hu : u ∈ S) :
    (G.induce ((S.erase u : Finset V) : Set V)).edgeFinset.card + G.degreeIn S u =
      (G.induce (S : Set V)).edgeFinset.card := by
  have hdisj : Disjoint ({u} : Finset V) (S.erase u) :=
    Finset.disjoint_singleton_left.mpr (notMem_erase u S)
  have hunion : {u} ∪ S.erase u = S := by
    ext x; simp only [mem_union, mem_singleton, mem_erase]
    exact ⟨fun h ↦ h.elim (fun hxu ↦ hxu ▸ hu) And.right,
      fun hxS ↦ if hxu : x = u then Or.inl hxu else Or.inr ⟨hxu, hxS⟩⟩
  have hsum_S := (G.sum_degreeIn_eq_two_mul_card_edgeFinset_induce S).symm
  have hsum_S' := (G.sum_degreeIn_eq_two_mul_card_edgeFinset_induce (S.erase u)).symm
  have hsplit_S : ∑ v ∈ S, G.degreeIn S v =
      G.degreeIn S u + (∑ v ∈ S.erase u, G.degreeIn {u} v) +
        ∑ v ∈ S.erase u, G.degreeIn (S.erase u) v := by
    conv_lhs => rw [← hunion, Finset.sum_union hdisj, Finset.sum_singleton]
    have hdeg_split : ∑ v ∈ S.erase u, G.degreeIn ({u} ∪ S.erase u) v =
        (∑ v ∈ S.erase u, G.degreeIn {u} v) + ∑ v ∈ S.erase u, G.degreeIn (S.erase u) v := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun v _ ↦ G.degreeIn_union hdisj v
    rw [hdeg_split, hunion, add_assoc]
  have hcross : ∑ v ∈ S.erase u, G.degreeIn {u} v = G.degreeIn S u := by
    rw [← G.cutEdgeCount_eq_sum_degreeIn_left (S.erase u) {u}, G.cutEdgeCount_comm,
      G.cutEdgeCount_eq_sum_degreeIn_left, Finset.sum_singleton, G.degreeIn_erase_self]
  omega

private lemma peel_step_or_core {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (d k : ℕ) (hk : k ≤ n) :
    (∃ W : Finset (Fin n), n - k ≤ W.card ∧
      (∀ w ∈ W, d ≤ G.degreeIn W w) ∧
      (∀ v ∉ W, G.degreeIn W v < d) ∧
      (G.edgeFinset.card : ℝ) - (k : ℝ) * (d : ℝ) ≤
        ((G.induce (W : Set (Fin n))).edgeFinset.card : ℝ)) ∨
    (∃ S : Finset (Fin n), S.card = n - k ∧
      (∀ v ∉ S, G.degreeIn S v < d) ∧
      (G.edgeFinset.card : ℝ) - (k : ℝ) * (d : ℝ) ≤
        ((G.induce (S : Set (Fin n))).edgeFinset.card : ℝ)) := by
  induction k with
  | zero =>
    right
    have hiso : G.induce ((univ : Finset (Fin n)) : Set (Fin n)) ≃g G :=
      { toFun := Subtype.val, invFun := fun v ↦ ⟨v, mem_univ v⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_rel_iff' := Iff.rfl }
    refine ⟨univ, by simp, fun v hv ↦ (hv (mem_univ v)).elim, ?_⟩
    rw [Nat.cast_zero, zero_mul, sub_zero, hiso.card_edgeFinset_eq]
  | succ k ih =>
    rcases ih (by omega) with ⟨W, hW_card, hW_in, hW_out, hW_edges⟩ | ⟨S, hS_card, hS_out, hS_edges⟩
    · left
      refine ⟨W, by omega, hW_in, hW_out, ?_⟩
      have hd_nn : (0 : ℝ) ≤ d := Nat.cast_nonneg _
      rw [Nat.cast_add, Nat.cast_one]; linarith
    · by_cases hall : ∀ w ∈ S, d ≤ G.degreeIn S w
      · left
        refine ⟨S, by omega, hall, hS_out, ?_⟩
        have hd_nn : (0 : ℝ) ≤ d := Nat.cast_nonneg _
        rw [Nat.cast_add, Nat.cast_one]; linarith
      · push Not at hall
        obtain ⟨u, huS, hu_deg⟩ := hall
        right
        let S' : Finset (Fin n) := S.erase u
        refine ⟨S', by rw [card_erase_of_mem huS, hS_card]; omega, fun v hv ↦ ?_, ?_⟩
        · by_cases hvu : v = u
          · subst hvu; simpa only [S', G.degreeIn_erase_self] using hu_deg
          · exact (G.degreeIn_mono_set (erase_subset u S) v).trans_lt
              (hS_out v fun h ↦ hv (mem_erase.mpr ⟨hvu, h⟩))
        · have hedge_real : ((G.induce (S' : Set (Fin n))).edgeFinset.card : ℝ) +
              (G.degreeIn S u : ℝ) = ((G.induce (S : Set (Fin n))).edgeFinset.card : ℝ) := by
            exact_mod_cast card_edgeFinset_induce_erase_add_degreeIn G huS
          have hu_real : (G.degreeIn S u : ℝ) ≤ (d : ℝ) := by exact_mod_cast hu_deg.le
          rw [Nat.cast_add, Nat.cast_one]; linarith

private lemma isEdgeCritical_and_chromaticNumber_cycleGraph_odd {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    (cycleGraph (2 * ℓ + 1)).IsEdgeCritical ∧
      (cycleGraph (2 * ℓ + 1)).chromaticNumber = (2 + 1 : ℕ) := by
  have h3 : 3 ≤ 2 * ℓ + 1 := by omega
  have hcrit := isEdgeChromaticCritical_cycleGraph_odd ⟨ℓ, rfl⟩ h3
  have hadj := TauCeti.cycleGraph_adj_add_one h3 ⟨0, by omega⟩
  have he := (cycleGraph (2 * ℓ + 1)).mem_edgeSet.mpr hadj
  exact ⟨⟨_, he, hcrit.1.symm ▸ hcrit.2 _ he⟩, by simpa using hcrit.1⟩

private lemma card_edgeFinset_induce_le_sq_div_four {n ℓ N_sim : ℕ}
    (hsim : ∀ m : ℕ, N_sim ≤ m → ∀ (H : SimpleGraph (Fin m)) [DecidableRel H.Adj],
      (cycleGraph (2 * ℓ + 1)).Free H → H.edgeFinset.card ≤ (turanGraph m 2).edgeFinset.card)
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (hfree : (cycleGraph (2 * ℓ + 1)).Free G)
    {S : Finset (Fin n)} (hS : N_sim ≤ S.card) :
    ((G.induce (S : Set (Fin n))).edgeFinset.card : ℝ) ≤ (S.card : ℝ) ^ 2 / 4 := by
  let m : ℕ := S.card
  let e : (S : Set (Fin n)) ≃ Fin m := Fintype.equivFinOfCardEq (Fintype.card_coe S)
  let H : SimpleGraph (Fin m) := (G.induce (S : Set (Fin n))).comap e.symm
  let φ : G.induce (S : Set (Fin n)) ≃g H := { toEquiv := e, map_rel_iff' := by simp [H] }
  have hfree_H : (cycleGraph (2 * ℓ + 1)).Free H := fun ⟨f⟩ ↦
    hfree ⟨(Copy.induce G (S : Set (Fin n))).comp (φ.symm.toCopy.comp f)⟩
  have hle_real : ((G.induce (S : Set (Fin n))).edgeFinset.card : ℝ) ≤
      ((turanGraph m 2).edgeFinset.card : ℝ) := by
    rw [φ.card_edgeFinset_eq]
    exact_mod_cast hsim m hS H hfree_H
  have hturan_real := card_edgeFinset_turanGraph_le_real m 2 (by omega)
  dsimp only [m] at hturan_real hle_real
  linarith

private lemma exists_peeled_core_fin {ℓ c : ℕ} (hℓ : 2 ≤ ℓ) (hc : 2 ≤ c) :
    ∃ N₁ : ℕ, ∀ {n : ℕ}, N₁ ≤ n → ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      (cycleGraph (2 * ℓ + 1)).Free G →
      ((n : ℝ) - (c : ℝ)) ^ 2 / 4 ≤ (G.edgeFinset.card : ℝ) →
      ∃ W : Finset (Fin n),
        n - 2 * c ≤ W.card ∧
        (∀ w ∈ W, 11 * c ≤ G.degreeIn W w) ∧
        (∀ v ∉ W, G.degreeIn W v < 11 * c) ∧
        (G.edgeFinset.card : ℝ) - 22 * (c : ℝ) ^ 2 ≤
          ((G.induce (W : Set (Fin n))).edgeFinset.card : ℝ) := by
  obtain ⟨hcrit, hχ⟩ := isEdgeCritical_and_chromaticNumber_cycleGraph_odd (by omega : 1 ≤ ℓ)
  obtain ⟨N_sim, hsim_all⟩ :=
    exists_isIso_turanGraph_of_isEdgeCritical (cycleGraph (2 * ℓ + 1)) hcrit (by omega) hχ
  let N₁ : ℕ := N_sim + 4 * (2 * c + 1) * (11 * c) + 3 * c + 4
  refine ⟨N₁, fun {n} hn G _ hfree hedges ↦ ?_⟩
  have hmul_eq : ((2 * c : ℕ) : ℝ) * ((11 * c : ℕ) : ℝ) = 22 * (c : ℝ) ^ 2 := by push_cast; ring
  rcases peel_step_or_core G (11 * c) (2 * c) (by omega) with
      ⟨W, hW_card, hW_in, hW_out, hW_edges⟩ | ⟨S, hS_card, hS_out, hS_edges⟩
  · exact ⟨W, hW_card, hW_in, hW_out, by rwa [hmul_eq] at hW_edges⟩
  · by_cases hall : ∀ w ∈ S, 11 * c ≤ G.degreeIn S w
    · exact ⟨S, by omega, hall, hS_out, by rwa [hmul_eq] at hS_edges⟩
    · exfalso
      push Not at hall
      obtain ⟨u, huS, hu_deg⟩ := hall
      let S' : Finset (Fin n) := S.erase u
      have hS'_card : S'.card = n - (2 * c + 1) := by rw [card_erase_of_mem huS, hS_card]; omega
      have hub := card_edgeFinset_induce_le_sq_div_four
        (fun m hm ↦ (hsim_all m hm).1) hfree (by omega : N_sim ≤ S'.card)
      have hedge_erase_real : ((G.induce (S' : Set (Fin n))).edgeFinset.card : ℝ) +
          (G.degreeIn S u : ℝ) = ((G.induce (S : Set (Fin n))).edgeFinset.card : ℝ) := by
        exact_mod_cast card_edgeFinset_induce_erase_add_degreeIn G huS
      have hu_real : (G.degreeIn S u : ℝ) ≤ 11 * (c : ℝ) := by exact_mod_cast hu_deg.le
      have hS'_cast : (S'.card : ℝ) = (n : ℝ) - 2 * (c : ℝ) - 1 := by
        rw [hS'_card, Nat.cast_sub (by omega : 2 * c + 1 ≤ n)]; push_cast; ring
      rw [hS'_cast] at hub
      rw [hmul_eq] at hS_edges
      have hn_large : (4 * (2 * (c : ℝ) + 1) * (11 * (c : ℝ)) + 3 * (c : ℝ) + 4) ≤ (n : ℝ) := by
        exact_mod_cast (by omega : 4 * (2 * c + 1) * (11 * c) + 3 * c + 4 ≤ n)
      have hc_real : (2 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
      nlinarith

end PeelingAndMinDegree

/-! ### 3. Greedy Alternating Paths and Bipartite-Core Structure -/

section AlternatingPathsAndCore

private lemma exists_mem_sdiff_of_card_lt {α : Type*} {s t : Finset α}
    (h : t.card < s.card) : ∃ x ∈ s, x ∉ t := by
  classical
  have hpos : 0 < (s \ t).card := by
    have hle : s.card ≤ (s \ t).card + t.card := card_le_card_sdiff_add_card
    omega
  obtain ⟨x, hx⟩ := card_pos.mp hpos
  exact ⟨x, (mem_sdiff.mp hx).1, (mem_sdiff.mp hx).2⟩

private lemma exists_even_isPath_avoiding {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {A₁ B₁ : Finset V} (hdisj : Disjoint A₁ B₁) {M : ℕ}
    (hdegA : ∀ a ∈ A₁, M ≤ G.degreeIn B₁ a)
    (hdegB : ∀ b ∈ B₁, M ≤ G.degreeIn A₁ b)
    (hcomB : ∀ b₁ ∈ B₁, ∀ b₂ ∈ B₁,
      M ≤ (G.neighborFinsetIn A₁ b₁ ∩ G.neighborFinsetIn A₁ b₂).card)
    {k : ℕ} (hk : 1 ≤ k) :
    ∀ {b b' : V} {F : Finset V},
      b ∈ B₁ → b' ∈ B₁ → b ≠ b' → b ∉ F → b' ∉ F → F.card + 2 * k ≤ M →
      ∃ p : G.Walk b b', p.IsPath ∧ p.length = 2 * k ∧ ∀ x ∈ p.support, x ∉ F := by
  induction k, hk using Nat.le_induction with
  | base =>
    intro b b' F hb hb' hbb' hbF hb'F hFM
    have hlt : F.card < (G.neighborFinsetIn A₁ b ∩ G.neighborFinsetIn A₁ b').card :=
      lt_of_lt_of_le (by omega : F.card < M) (hcomB b hb b' hb')
    obtain ⟨a, haI, haF⟩ := exists_mem_sdiff_of_card_lt hlt
    rcases mem_inter.mp haI with ⟨hab, hab'⟩
    rw [mem_neighborFinsetIn] at hab hab'
    have hab_ne : a ≠ b := fun h ↦ Finset.disjoint_left.mp hdisj hab.1 (h ▸ hb)
    have hab'_ne : a ≠ b' := fun h ↦ Finset.disjoint_left.mp hdisj hab.1 (h ▸ hb')
    let p : G.Walk b b' := Walk.cons hab.2 (Walk.cons hab'.2.symm Walk.nil)
    refine ⟨p, Walk.IsPath.mk' (by simp [p, hab_ne.symm, hbb', hab'_ne]), by simp [p], ?_⟩
    intro x hx
    simp only [p, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
      or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact hbF
    · exact haF
    · exact hb'F
  | succ k hk ih =>
    intro b b' F hb hb' hbb' hbF hb'F hFM
    have hF_lt : F.card < (G.neighborFinsetIn A₁ b).card := by
      rw [← G.degreeIn_def]; exact lt_of_lt_of_le (by omega : F.card < M) (hdegB b hb)
    obtain ⟨a₁, ha₁_nb, ha₁F⟩ := exists_mem_sdiff_of_card_lt hF_lt
    rw [mem_neighborFinsetIn] at ha₁_nb
    let F₁ : Finset V := insert b (insert b' F)
    have hF₁_card : F₁.card ≤ F.card + 2 :=
      (card_insert_le _ _).trans (Nat.add_le_add_right (card_insert_le _ _) 1)
    have hF₁_lt : F₁.card < (G.neighborFinsetIn B₁ a₁).card := by
      rw [← G.degreeIn_def]; exact lt_of_lt_of_le (by omega : F₁.card < M) (hdegA a₁ ha₁_nb.1)
    obtain ⟨b₁, hb₁_nb, hb₁F₁⟩ := exists_mem_sdiff_of_card_lt hF₁_lt
    rw [mem_neighborFinsetIn] at hb₁_nb
    dsimp only [F₁] at hb₁F₁
    simp only [mem_insert, not_or] at hb₁F₁
    rcases hb₁F₁ with ⟨hb₁_ne_b, hb₁_ne_b', hb₁F⟩
    let F' : Finset V := insert b (insert a₁ F)
    have hF'_card : F'.card ≤ F.card + 2 :=
      (card_insert_le _ _).trans (Nat.add_le_add_right (card_insert_le _ _) 1)
    have hb₁_ne_a₁ : b₁ ≠ a₁ := fun h ↦ Finset.disjoint_right.mp hdisj hb₁_nb.1 (h ▸ ha₁_nb.1)
    have hb'_ne_a₁ : b' ≠ a₁ := fun h ↦ Finset.disjoint_right.mp hdisj hb' (h ▸ ha₁_nb.1)
    have hb_ne_a₁ : b ≠ a₁ := fun h ↦ Finset.disjoint_right.mp hdisj hb (h ▸ ha₁_nb.1)
    have hb₁F' : b₁ ∉ F' := by simp [F', hb₁_ne_b, hb₁_ne_a₁, hb₁F]
    have hb'F' : b' ∉ F' := by simp [F', hbb'.symm, hb'_ne_a₁, hb'F]
    obtain ⟨q, hq_path, hq_len, hq_avoid⟩ :=
      ih hb₁_nb.1 hb' hb₁_ne_b' hb₁F' hb'F' (by omega)
    have ha₁_not_q : a₁ ∉ q.support := fun h ↦
      hq_avoid a₁ h (mem_insert_of_mem (mem_insert_self a₁ F))
    have hb_not_q : b ∉ q.support := fun h ↦ hq_avoid b h (mem_insert_self b _)
    let q₁ : G.Walk a₁ b' := Walk.cons hb₁_nb.2 q
    have hq₁_path : q₁.IsPath := hq_path.cons ha₁_not_q
    have hb_not_q₁ : b ∉ q₁.support := by
      simp only [q₁, Walk.support_cons, List.mem_cons, not_or]; exact ⟨hb_ne_a₁, hb_not_q⟩
    let p : G.Walk b b' := Walk.cons ha₁_nb.2 q₁
    refine ⟨p, hq₁_path.cons hb_not_q₁, by simp only [p, q₁, Walk.length_cons, hq_len]; omega, ?_⟩
    intro x hx
    simp only [p, q₁, Walk.support_cons, List.mem_cons] at hx
    rcases hx with rfl | rfl | hxq
    · exact hbF
    · exact ha₁F
    · exact fun hxF ↦ hq_avoid x hxq (mem_insert_of_mem (mem_insert_of_mem hxF))

private lemma exists_odd_isPath_avoiding {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {A₁ B₁ : Finset V} (hdisj : Disjoint A₁ B₁) {M : ℕ}
    (hdegA : ∀ a ∈ A₁, M ≤ G.degreeIn B₁ a)
    (hdegB : ∀ b ∈ B₁, M ≤ G.degreeIn A₁ b)
    (hcomB : ∀ b₁ ∈ B₁, ∀ b₂ ∈ B₁,
      M ≤ (G.neighborFinsetIn A₁ b₁ ∩ G.neighborFinsetIn A₁ b₂).card)
    {k : ℕ} (hk : 1 ≤ k) {a b : V} {F : Finset V}
    (ha : a ∈ A₁) (hb : b ∈ B₁) (haF : a ∉ F) (hbF : b ∉ F) (hFM : F.card + 2 * k + 2 ≤ M) :
    ∃ p : G.Walk a b, p.IsPath ∧ p.length = 2 * k + 1 ∧ ∀ x ∈ p.support, x ∉ F := by
  let F₀ : Finset V := insert b F
  have hF₀_card : F₀.card ≤ F.card + 1 := card_insert_le b F
  have hF₀_lt : F₀.card < (G.neighborFinsetIn B₁ a).card := by
    rw [← G.degreeIn_def]; exact lt_of_lt_of_le (by omega : F₀.card < M) (hdegA a ha)
  obtain ⟨b₁, hb₁_nb, hb₁F₀⟩ := exists_mem_sdiff_of_card_lt hF₀_lt
  rw [mem_neighborFinsetIn] at hb₁_nb
  dsimp only [F₀] at hb₁F₀; simp only [mem_insert, not_or] at hb₁F₀
  rcases hb₁F₀ with ⟨hb₁_ne_b, hb₁F⟩
  let F' : Finset V := insert a F
  have hF'_le : F'.card ≤ F.card + 1 := card_insert_le a F
  have hb₁_ne_a : b₁ ≠ a := fun h ↦ Finset.disjoint_right.mp hdisj hb₁_nb.1 (h ▸ ha)
  have hb_ne_a : b ≠ a := fun h ↦ Finset.disjoint_right.mp hdisj hb (h ▸ ha)
  have hb₁F' : b₁ ∉ F' := by simp [F', hb₁_ne_a, hb₁F]
  have hbF' : b ∉ F' := by simp [F', hb_ne_a, hbF]
  have hF'_card : F'.card + 2 * k ≤ M := by omega
  obtain ⟨q, hq_path, hq_len, hq_avoid⟩ :=
    exists_even_isPath_avoiding hdisj hdegA hdegB hcomB hk hb₁_nb.1 hb hb₁_ne_b hb₁F' hbF' hF'_card
  have ha_not_q : a ∉ q.support := fun h ↦ hq_avoid a h (mem_insert_self a F)
  refine ⟨Walk.cons hb₁_nb.2 q, hq_path.cons ha_not_q, by simp [hq_len], fun x hx ↦ ?_⟩
  simp only [Walk.support_cons, List.mem_cons] at hx
  rcases hx with rfl | hxq
  · exact haF
  · exact fun hxF ↦ hq_avoid x hxq (mem_insert_of_mem hxF)

private lemma not_adj_both_of_free_cycleGraph_odd {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (hfree : (cycleGraph (2 * ℓ + 1)).Free G)
    {A₁ B₁ : Finset V} (hdisj : Disjoint A₁ B₁)
    (hdegA : ∀ a ∈ A₁, 2 * ℓ + 2 ≤ G.degreeIn B₁ a)
    (hdegB : ∀ b ∈ B₁, 2 * ℓ + 2 ≤ G.degreeIn A₁ b)
    (hcomB : ∀ b₁ ∈ B₁, ∀ b₂ ∈ B₁,
      2 * ℓ + 2 ≤ (G.neighborFinsetIn A₁ b₁ ∩ G.neighborFinsetIn A₁ b₂).card)
    {v a b : V} (ha : a ∈ A₁) (hb : b ∈ B₁) (hva : G.Adj v a) (hvb : G.Adj v b) :
    False := by
  obtain ⟨p, hp_path, hp_len, hp_avoid⟩ :=
    exists_odd_isPath_avoiding hdisj hdegA hdegB hcomB (by omega : 1 ≤ ℓ - 1) ha hb
      (Finset.notMem_singleton.mpr hva.ne.symm) (Finset.notMem_singleton.mpr hvb.ne.symm)
      (by rw [card_singleton]; omega)
  have hv_not_p : v ∉ p.support := fun hv ↦ hp_avoid v hv (mem_singleton_self v)
  have hlen_eq : p.length + 2 = 2 * ℓ + 1 := by omega
  exact not_free_cycleGraph_of_isPath_adj hp_path hv_not_p hva hvb (by omega)
    (hlen_eq.symm ▸ hfree)

private lemma degreeIn_filter_two_le_eq_zero {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (hfree : (cycleGraph (2 * ℓ + 1)).Free G)
    {A₁ B₁ W : Finset V} (hdisj : Disjoint A₁ B₁)
    (hdegA : ∀ a ∈ A₁, 2 * ℓ + 2 ≤ G.degreeIn B₁ a)
    (hdegB : ∀ b ∈ B₁, 2 * ℓ + 2 ≤ G.degreeIn A₁ b)
    (hcomB : ∀ b₁ ∈ B₁, ∀ b₂ ∈ B₁,
      2 * ℓ + 2 ≤ (G.neighborFinsetIn A₁ b₁ ∩ G.neighborFinsetIn A₁ b₂).card)
    {u : V} (hu : u ∈ W.filter (fun w ↦ 2 ≤ G.degreeIn B₁ w)) :
    G.degreeIn (W.filter (fun w ↦ 2 ≤ G.degreeIn B₁ w)) u = 0 := by
  let X : Finset V := W.filter (fun w ↦ 2 ≤ G.degreeIn B₁ w)
  change G.degreeIn X u = 0
  by_contra hne0
  obtain ⟨u', hu'⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hne0)
  rw [mem_neighborFinsetIn] at hu'
  rcases hu' with ⟨hu'X, huu'⟩
  have hu_deg : 2 ≤ G.degreeIn B₁ u := (mem_filter.mp hu).2
  have hu'_deg : 2 ≤ G.degreeIn B₁ u' := (mem_filter.mp hu'X).2
  have hnot_B₁ : ∀ x : V, 2 ≤ G.degreeIn B₁ x → x ∉ B₁ := fun x hx hxB₁ ↦ by
    obtain ⟨b₀, hb₀⟩ := Finset.card_pos.mp
      (G.degreeIn_def B₁ x ▸ (by omega : 0 < G.degreeIn B₁ x))
    rw [mem_neighborFinsetIn] at hb₀
    obtain ⟨a₀, ha₀⟩ := Finset.card_pos.mp
      (lt_of_lt_of_le (by omega : 0 < 2 * ℓ + 2) (hdegB x hxB₁))
    rw [mem_neighborFinsetIn] at ha₀
    exact not_adj_both_of_free_cycleGraph_odd hℓ hfree hdisj hdegA hdegB hcomB
      ha₀.1 hb₀.1 ha₀.2 hb₀.2
  have hu_notB₁ : u ∉ B₁ := hnot_B₁ u hu_deg
  have hu'_notB₁ : u' ∉ B₁ := hnot_B₁ u' hu'_deg
  obtain ⟨b, hb_nb⟩ := Finset.card_pos.mp
    (G.degreeIn_def B₁ u ▸ (by omega : 0 < G.degreeIn B₁ u))
  rw [mem_neighborFinsetIn] at hb_nb
  have hlt_u' : ({b} : Finset V).card < (G.neighborFinsetIn B₁ u').card := by
    rw [card_singleton, ← G.degreeIn_def]; omega
  obtain ⟨b', hb'_nb, hb'_ne_s⟩ := exists_mem_sdiff_of_card_lt hlt_u'
  rw [mem_neighborFinsetIn] at hb'_nb
  have hb'_ne_b : b' ≠ b := Finset.notMem_singleton.mp hb'_ne_s
  let F : Finset V := {u, u'}
  have hbF : b ∉ F := by
    simp only [F, mem_insert, mem_singleton, not_or]
    exact ⟨fun h ↦ hu_notB₁ (h ▸ hb_nb.1), fun h ↦ hu'_notB₁ (h ▸ hb_nb.1)⟩
  have hb'F : b' ∉ F := by
    simp only [F, mem_insert, mem_singleton, not_or]
    exact ⟨fun h ↦ hu_notB₁ (h ▸ hb'_nb.1), fun h ↦ hu'_notB₁ (h ▸ hb'_nb.1)⟩
  have hF_card : F.card + 2 * (ℓ - 1) ≤ 2 * ℓ + 2 := by
    have hle : F.card ≤ 2 := (card_insert_le u {u'}).trans (by simp)
    omega
  obtain ⟨q, hq_path, hq_len, hq_avoid⟩ :=
    exists_even_isPath_avoiding hdisj hdegA hdegB hcomB (by omega : 1 ≤ ℓ - 1)
      hb_nb.1 hb'_nb.1 hb'_ne_b.symm hbF hb'F hF_card
  have hu_not_q : u ∉ q.support := fun h ↦ hq_avoid u h (mem_insert_self u {u'})
  have hu'_not_q : u' ∉ q.support := fun h ↦
    hq_avoid u' h (mem_insert_of_mem (mem_singleton_self u'))
  let q₁ : G.Walk u b' := Walk.cons hb_nb.2 q
  have hq₁_path : q₁.IsPath := hq_path.cons hu_not_q
  have hu'_not_q₁ : u' ∉ q₁.support := by
    simp only [q₁, Walk.support_cons, List.mem_cons, not_or]
    exact ⟨huu'.ne.symm, hu'_not_q⟩
  have hlen_eq : q₁.length + 2 = 2 * ℓ + 1 := by simp only [q₁, Walk.length_cons, hq_len]; omega
  exact not_free_cycleGraph_of_isPath_adj hq₁_path hu'_not_q₁ huu'.symm hb'_nb.2 (by omega)
    (hlen_eq.symm ▸ hfree)

private lemma exists_maxCut_partition_on_core {n ℓ : ℕ} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] {W : Finset (Fin n)} {δ_stab : ℝ} {N_stab : ℕ}
    (hstab : ∀ {V' : Type} [Fintype V'] [DecidableEq V'] (H : SimpleGraph V') [DecidableRel H.Adj],
      N_stab ≤ Fintype.card V' →
      (cycleGraph (2 * ℓ + 1)).Free H →
      (1 - 1 / ((2 : ℕ) : ℝ) - δ_stab) * ((Fintype.card V').choose 2 : ℝ) ≤
        (H.edgeFinset.card : ℝ) →
      ∃ (H' : SimpleGraph V') (_ : DecidableRel H'.Adj),
        H' ≤ H ∧ H'.Colorable 2 ∧
        (#(H.edgeFinset \ H'.edgeFinset) : ℝ) ≤ (1 / 10000 : ℝ) * (Fintype.card V' : ℝ) ^ 2)
    (hfree : (cycleGraph (2 * ℓ + 1)).Free G)
    (hN_stab : N_stab ≤ W.card)
    (hH_stab_in : (1 - 1 / ((2 : ℕ) : ℝ) - δ_stab) * (W.card.choose 2 : ℝ) ≤
      ((G.induce (W : Set (Fin n))).edgeFinset.card : ℝ)) :
    ∃ A B : Finset (Fin n),
      Disjoint A B ∧ A ∪ B = W ∧
      (∀ a ∈ A, G.degreeIn A a ≤ G.degreeIn B a) ∧
      (∀ b ∈ B, G.degreeIn B b ≤ G.degreeIn A b) ∧
      ((G.induce (W : Set (Fin n))).edgeFinset.card : ℝ) - (1 / 10000 : ℝ) * (n : ℝ) ^ 2 ≤
        (G.cutEdgeCount A B : ℝ) := by
  let H : SimpleGraph (W : Set (Fin n)) := G.induce (W : Set (Fin n))
  have hcard_W : Fintype.card (W : Set (Fin n)) = W.card := Fintype.card_coe W
  have hfree_H : (cycleGraph (2 * ℓ + 1)).Free H := fun h ↦
    hfree (h.trans ⟨Copy.induce G (W : Set (Fin n))⟩)
  obtain ⟨H', _, hH'_le, hH'_col, hH'_del⟩ :=
    hstab H (hcard_W.symm ▸ hN_stab) hfree_H (hcard_W.symm ▸ hH_stab_in)
  let s : Finset (Sym2 (W : Set (Fin n))) := H.edgeFinset \ H'.edgeFinset
  have hdel_eq : H.deleteEdges (s : Set (Sym2 (W : Set (Fin n)))) = H' := by
    have hs_coe : (s : Set (Sym2 (W : Set (Fin n)))) = H.edgeSet \ H'.edgeSet := by
      simp [s, Finset.coe_sdiff, coe_edgeFinset]
    rw [hs_coe]; exact deleteEdges_sdiff_eq_of_le hH'_le
  have hbdist : H.bipartiteDist ≤ s.card :=
    (H.isCloseToBipartite_iff_bipartiteDist_le s.card).mp ⟨s, le_rfl, hdel_eq ▸ hH'_col⟩
  obtain ⟨A_sub, B_sub, hmax⟩ := H.exists_isMaxCut
  let emb : (W : Set (Fin n)) ↪ Fin n := Function.Embedding.subtype _
  let A : Finset (Fin n) := A_sub.map emb
  let B : Finset (Fin n) := B_sub.map emb
  have hdeg_map : ∀ (S_sub : Finset (W : Set (Fin n))) (w : (W : Set (Fin n))),
      H.degreeIn S_sub w = G.degreeIn (S_sub.map emb) w.1 := fun S_sub w ↦ by
    rw [H.degreeIn_def, G.degreeIn_def]
    refine Finset.card_bij (fun x _ ↦ x.1)
      (fun x hx ↦ by
        rw [mem_neighborFinsetIn] at hx ⊢; exact ⟨mem_map.mpr ⟨x, hx.1, rfl⟩, hx.2⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h) fun y hy ↦ by
        rw [mem_neighborFinsetIn] at hy; rcases mem_map.mp hy.1 with ⟨x, hx, rfl⟩
        exact ⟨x, mem_neighborFinsetIn.mpr ⟨hx, hy.2⟩, rfl⟩
  have hcut_eq : G.cutEdgeCount A B = H.cutEdgeCount A_sub B_sub := by
    rw [G.cutEdgeCount_eq_sum_degreeIn_left, H.cutEdgeCount_eq_sum_degreeIn_left,
      Finset.sum_map A_sub emb (G.degreeIn B)]
    exact Finset.sum_congr rfl fun w _ ↦ (hdeg_map B_sub w).symm
  refine ⟨A, B, Finset.disjoint_map emb |>.mpr hmax.1.1, ?_, ?_, ?_, ?_⟩
  · ext x; simp only [A, B, ← Finset.map_union, hmax.1.2, mem_map, mem_univ, emb,
      Function.Embedding.coe_subtype, Subtype.exists, Finset.mem_coe, exists_prop, true_and,
      exists_eq_right]
  · intro a ha; rcases mem_map.mp ha with ⟨w, hw, rfl⟩
    change G.degreeIn (A_sub.map emb) w.1 ≤ G.degreeIn (B_sub.map emb) w.1
    rw [← hdeg_map A_sub w, ← hdeg_map B_sub w]; exact hmax.degreeIn_le_degreeIn_other hw
  · intro b hb; rcases mem_map.mp hb with ⟨w, hw, rfl⟩
    change G.degreeIn (B_sub.map emb) w.1 ≤ G.degreeIn (A_sub.map emb) w.1
    rw [← hdeg_map B_sub w, ← hdeg_map A_sub w]; exact hmax.degreeIn_le_degreeIn_other_right hw
  · have hcut_max : H.cutEdgeCount A_sub B_sub + H.bipartiteDist = H.edgeFinset.card := by
      rw [((H.isMaxCut_iff_cutEdgeCount_eq_maxCutSize).mp hmax).2, add_comm,
        H.bipartiteDist_add_maxCutSize]
    have hW_le_n : (W.card : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (card_le_univ W |>.trans_eq (Fintype.card_fin n))
    have hsq_le : (W.card : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hW_le_n 2
    rw [hcard_W] at hH'_del
    have hbdist_real : (H.bipartiteDist : ℝ) ≤ (s.card : ℝ) := by exact_mod_cast hbdist
    have hcut_real : (G.cutEdgeCount A B : ℝ) + (H.bipartiteDist : ℝ) =
        (H.edgeFinset.card : ℝ) := by rw [hcut_eq]; exact_mod_cast hcut_max
    linarith

private lemma cut_part_and_sdiff_bounds {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {A B : Finset (Fin n)} (hn_pos : (0 : ℝ) < n)
    (hAB_sum : (A.card : ℝ) + (B.card : ℝ) ≤ (n : ℝ))
    (hcut_sq : (2498 / 10000 : ℝ) * (n : ℝ) ^ 2 ≤ (G.cutEdgeCount A B : ℝ)) :
    (48 / 100 : ℝ) * (n : ℝ) ≤ (A.card : ℝ) ∧
    (A.card : ℝ) ≤ (52 / 100 : ℝ) * (n : ℝ) ∧
    (48 / 100 : ℝ) * (n : ℝ) ≤ (B.card : ℝ) ∧
    (B.card : ℝ) ≤ (52 / 100 : ℝ) * (n : ℝ) ∧
    ((A \ A.filter (fun a ↦ 2 * n ≤ 5 * G.degreeIn B a)).card : ℝ) ≤ (1 / 100 : ℝ) * (n : ℝ) := by
  have hcut_prod : (G.cutEdgeCount A B : ℝ) ≤ (A.card : ℝ) * (B.card : ℝ) := by
    rw [G.cutEdgeCount_eq_sum_degreeIn_left]
    exact_mod_cast (Finset.sum_le_sum fun a _ ↦ G.degreeIn_le_card B a).trans_eq
      (by rw [Finset.sum_const, smul_eq_mul])
  have hA_nn : (0 : ℝ) ≤ A.card := Nat.cast_nonneg _
  have hB_nn : (0 : ℝ) ≤ B.card := Nat.cast_nonneg _
  have hA_sq : ((A.card : ℝ) - (n : ℝ) / 2) ^ 2 ≤ ((2 / 100 : ℝ) * (n : ℝ)) ^ 2 := by nlinarith
  have hB_sq : ((B.card : ℝ) - (n : ℝ) / 2) ^ 2 ≤ ((2 / 100 : ℝ) * (n : ℝ)) ^ 2 := by nlinarith
  have hA_abs := abs_le_of_sq_le_sq' hA_sq (by positivity)
  have hB_abs := abs_le_of_sq_le_sq' hB_sq (by positivity)
  have hB_lb : (48 / 100 : ℝ) * (n : ℝ) ≤ (B.card : ℝ) := by linarith
  let A₁ : Finset (Fin n) := A.filter (fun a ↦ 2 * n ≤ 5 * G.degreeIn B a)
  have hA₁_sub : A₁ ⊆ A := filter_subset _ _
  have hsplit : G.cutEdgeCount A B =
      (∑ a ∈ A₁, G.degreeIn B a) + ∑ a ∈ A \ A₁, G.degreeIn B a := by
    rw [G.cutEdgeCount_eq_sum_degreeIn_left, ← Finset.sum_union disjoint_sdiff_self_right,
      Finset.union_sdiff_of_subset hA₁_sub]
  have h1 : (∑ a ∈ A₁, (G.degreeIn B a : ℝ)) ≤ (A₁.card : ℝ) * (B.card : ℝ) := by
    calc
      (∑ a ∈ A₁, (G.degreeIn B a : ℝ)) ≤ ∑ _a ∈ A₁, (B.card : ℝ) :=
        Finset.sum_le_sum fun a _ ↦ by exact_mod_cast G.degreeIn_le_card B a
      _ = (A₁.card : ℝ) * (B.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
  have h2 : (∑ a ∈ A \ A₁, (G.degreeIn B a : ℝ)) ≤
      ((A \ A₁).card : ℝ) * ((2 / 5 : ℝ) * (n : ℝ)) := by
    calc
      (∑ a ∈ A \ A₁, (G.degreeIn B a : ℝ)) ≤ ∑ _a ∈ A \ A₁, ((2 / 5 : ℝ) * (n : ℝ)) :=
        Finset.sum_le_sum fun a ha ↦ by
          have hlt : ¬ (2 * n ≤ 5 * G.degreeIn B a) :=
            fun h ↦ (mem_sdiff.mp ha).2 (mem_filter.mpr ⟨(mem_sdiff.mp ha).1, h⟩)
          have hreal_lt : 5 * (G.degreeIn B a : ℝ) ≤ 2 * (n : ℝ) := by
            exact_mod_cast (Nat.lt_of_not_ge hlt).le
          linarith
      _ = ((A \ A₁).card : ℝ) * ((2 / 5 : ℝ) * (n : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
  have hcard_add : ((A \ A₁).card : ℝ) + (A₁.card : ℝ) = (A.card : ℝ) := by
    exact_mod_cast card_sdiff_add_card_eq_card hA₁_sub
  have hcut_r : (G.cutEdgeCount A B : ℝ) =
      (∑ a ∈ A₁, (G.degreeIn B a : ℝ)) + ∑ a ∈ A \ A₁, (G.degreeIn B a : ℝ) := by
    exact_mod_cast hsplit
  have hprod_quarter : (A.card : ℝ) * (B.card : ℝ) ≤ (n : ℝ) ^ 2 / 4 := by
    nlinarith [sq_nonneg ((A.card : ℝ) - (B.card : ℝ))]
  have hsdiff_nn : (0 : ℝ) ≤ (A \ A₁).card := Nat.cast_nonneg _
  refine ⟨by linarith, by linarith, hB_lb, by linarith, ?_⟩
  change ((A \ A₁).card : ℝ) ≤ (1 / 100 : ℝ) * (n : ℝ)
  nlinarith

private lemma high_degree_and_common_neighbors {n M : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] {A B A₁ B₁ : Finset (Fin n)}
    (hA₁_eq : A₁ = A.filter (fun a ↦ 2 * n ≤ 5 * G.degreeIn B a))
    (hB₁_sub : B₁ ⊆ B)
    (hB_ub : (B.card : ℝ) ≤ (52 / 100 : ℝ) * (n : ℝ))
    (hB_sdiff : ((B \ B₁).card : ℝ) ≤ (1 / 100 : ℝ) * (n : ℝ))
    (hM_le : (M : ℝ) ≤ (26 / 100 : ℝ) * (n : ℝ)) :
    (∀ a ∈ A₁, M ≤ G.degreeIn B₁ a) ∧
    (∀ a₁ ∈ A₁, ∀ a₂ ∈ A₁, M ≤ (G.neighborFinsetIn B₁ a₁ ∩ G.neighborFinsetIn B₁ a₂).card) := by
  have hdeg_real : ∀ a ∈ A₁, (39 / 100 : ℝ) * (n : ℝ) ≤ (G.degreeIn B₁ a : ℝ) := fun a ha ↦ by
    have haB : 2 * (n : ℝ) ≤ 5 * (G.degreeIn B a : ℝ) := by
      exact_mod_cast (mem_filter.mp (hA₁_eq ▸ ha)).2
    have hsplit : G.degreeIn B a = G.degreeIn B₁ a + G.degreeIn (B \ B₁) a := by
      conv_lhs => rw [← Finset.union_sdiff_of_subset hB₁_sub,
        G.degreeIn_union disjoint_sdiff_self_right]
    have hle_sdiff : (G.degreeIn (B \ B₁) a : ℝ) ≤ ((B \ B₁).card : ℝ) := by
      exact_mod_cast G.degreeIn_le_card (B \ B₁) a
    have hsplit_r : (G.degreeIn B a : ℝ) =
        (G.degreeIn B₁ a : ℝ) + (G.degreeIn (B \ B₁) a : ℝ) := by exact_mod_cast hsplit
    linarith
  refine ⟨fun a ha ↦ ?_, fun a₁ ha₁ a₂ ha₂ ↦ ?_⟩
  · have hr : (M : ℝ) ≤ (G.degreeIn B₁ a : ℝ) := by linarith [hdeg_real a ha]
    exact_mod_cast hr
  · let S₁ := G.neighborFinsetIn B₁ a₁
    let S₂ := G.neighborFinsetIn B₁ a₂
    have hunion_le : (S₁ ∪ S₂).card ≤ B.card :=
      card_le_card (union_subset ((G.neighborFinsetIn_subset B₁ a₁).trans hB₁_sub)
        ((G.neighborFinsetIn_subset B₁ a₂).trans hB₁_sub))
    have hinter_add := card_inter_add_card_union S₁ S₂
    have hr : (M : ℝ) ≤ ((S₁ ∩ S₂).card : ℝ) := by
      have h1 : (S₁.card : ℝ) = (G.degreeIn B₁ a₁ : ℝ) := rfl
      have h2 : (S₂.card : ℝ) = (G.degreeIn B₁ a₂ : ℝ) := rfl
      have h3 : ((S₁ ∩ S₂).card : ℝ) + ((S₁ ∪ S₂).card : ℝ) =
          (S₁.card : ℝ) + (S₂.card : ℝ) := by exact_mod_cast hinter_add
      have h4 : ((S₁ ∪ S₂).card : ℝ) ≤ (B.card : ℝ) := by exact_mod_cast hunion_le
      linarith [hdeg_real a₁ ha₁, hdeg_real a₂ ha₂]
    exact_mod_cast hr

private lemma sdiff_cross_degree_le {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {W A B A₁ B₁ : Finset (Fin n)} (hAB_union : A ∪ B = W)
    (hA₁_eq : A₁ = A.filter (fun a ↦ 2 * n ≤ 5 * G.degreeIn B a))
    (hA₁_sub : A₁ ⊆ A) (hB₁_sub : B₁ ⊆ B)
    (hmaxB : ∀ b ∈ B, G.degreeIn B b ≤ G.degreeIn A b)
    (hA_sdiff_le : ((A \ A₁).card : ℝ) ≤ (1 / 100 : ℝ) * (n : ℝ))
    (hB₁_card_lb : (47 / 100 : ℝ) * (n : ℝ) ≤ (B₁.card : ℝ))
    (hno_both : ∀ v a b : Fin n, a ∈ A₁ → b ∈ B₁ → G.Adj v a → G.Adj v b → False)
    {x : Fin n} (hx : x ∈ W.filter (fun w ↦ 2 ≤ G.degreeIn B₁ w) \ A₁) :
    (G.degreeIn B₁ x : ℝ) ≤ (B₁.card : ℝ) - (7 / 100 : ℝ) * (n : ℝ) := by
  rcases mem_sdiff.mp hx with ⟨hxX, hx_notA₁⟩
  have hxW : x ∈ W := (mem_filter.mp hxX).1
  rcases mem_union.mp (hAB_union ▸ hxW) with hxA | hxB
  · have hlt : ¬ (2 * n ≤ 5 * G.degreeIn B x) :=
      fun h ↦ hx_notA₁ (hA₁_eq ▸ mem_filter.mpr ⟨hxA, h⟩)
    have hr1 : 5 * (G.degreeIn B x : ℝ) ≤ 2 * (n : ℝ) := by
      exact_mod_cast (Nat.lt_of_not_ge hlt).le
    have hr2 : (G.degreeIn B₁ x : ℝ) ≤ (G.degreeIn B x : ℝ) := by
      exact_mod_cast G.degreeIn_mono_set hB₁_sub x
    linarith
  · have hA₁0 : G.degreeIn A₁ x = 0 := by
      by_contra hne
      obtain ⟨a, ha⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hne)
      obtain ⟨b, hb⟩ := Finset.card_pos.mp
        (lt_of_lt_of_le Nat.zero_lt_two (mem_filter.mp hxX).2)
      rw [mem_neighborFinsetIn] at ha hb
      exact hno_both x a b ha.1 hb.1 ha.2 hb.2
    have hdegA_le : G.degreeIn A x ≤ (A \ A₁).card := by
      conv_lhs => rw [← Finset.union_sdiff_of_subset hA₁_sub,
        G.degreeIn_union disjoint_sdiff_self_right, hA₁0, zero_add]
      exact G.degreeIn_le_card (A \ A₁) x
    have hle_chain : G.degreeIn B₁ x ≤ (A \ A₁).card :=
      (G.degreeIn_mono_set hB₁_sub x).trans ((hmaxB x hxB).trans hdegA_le)
    have hr_chain : (G.degreeIn B₁ x : ℝ) ≤ ((A \ A₁).card : ℝ) := by exact_mod_cast hle_chain
    linarith

/-- Step 4 edge-counting contradiction showing `W \ (X ∪ Y) = ∅`. -/
private lemma sdiff_union_eq_empty_of_core {n c : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] {W A B A₁ B₁ X Y : Finset (Fin n)}
    (hn_pos : (0 : ℝ) < n) (hc_real : (2 : ℝ) ≤ c)
    (hW_le_n : W.card ≤ n)
    (hW_in : ∀ w ∈ W, 11 * c ≤ G.degreeIn W w)
    (hH_lb_c : (n : ℝ) ^ 2 / 4 - (11 / 20 : ℝ) * (c : ℝ) * (n : ℝ) ≤
      ((G.induce (W : Set (Fin n))).edgeFinset.card : ℝ))
    (hAB_disj : Disjoint A B) (hAB_union : A ∪ B = W)
    (hA₁_sub : A₁ ⊆ A) (hB₁_sub : B₁ ⊆ B)
    (hA_sdiff_le : ((A \ A₁).card : ℝ) ≤ (1 / 100 : ℝ) * (n : ℝ))
    (hB_sdiff_le : ((B \ B₁).card : ℝ) ≤ (1 / 100 : ℝ) * (n : ℝ))
    (hX_sub_W : X ⊆ W) (hY_sub_W : Y ⊆ W)
    (hnot_X : ∀ z ∈ W \ (X ∪ Y), ¬ 2 ≤ G.degreeIn B₁ z)
    (hnot_Y : ∀ z ∈ W \ (X ∪ Y), ¬ 2 ≤ G.degreeIn A₁ z)
    (hA₁_sub_X : A₁ ⊆ X) (hB₁_sub_Y : B₁ ⊆ Y)
    (hXY_disj : Disjoint X Y)
    (hX_indep : ∀ x ∈ X, G.degreeIn X x = 0)
    (hY_indep : ∀ y ∈ Y, G.degreeIn Y y = 0)
    (hX'_miss : ∀ x ∈ X \ A₁, (G.degreeIn B₁ x : ℝ) ≤ (B₁.card : ℝ) - (7 / 100 : ℝ) * (n : ℝ))
    (hY'_miss : ∀ y ∈ Y \ B₁, (G.degreeIn A₁ y : ℝ) ≤ (A₁.card : ℝ) - (7 / 100 : ℝ) * (n : ℝ))
    (hno_both : ∀ v a b : Fin n, a ∈ A₁ → b ∈ B₁ → G.Adj v a → G.Adj v b → False) :
    W \ (X ∪ Y) = ∅ := by
  let U : Finset (Fin n) := X ∪ Y
  let Z₀ : Finset (Fin n) := W \ U
  change Z₀ = ∅
  by_contra hZ₀_ne
  obtain ⟨z₀, hz₀⟩ := Finset.nonempty_iff_ne_empty.mpr hZ₀_ne
  let X' : Finset (Fin n) := X \ A₁
  let Y' : Finset (Fin n) := Y \ B₁
  let R : Finset (Fin n) := W \ (A₁ ∪ B₁)
  have hA₁B₁_disj : Disjoint A₁ B₁ := hAB_disj.mono hA₁_sub hB₁_sub
  have hU_sub_W : U ⊆ W := union_subset hX_sub_W hY_sub_W
  have hA₁B₁_sub_U : A₁ ∪ B₁ ⊆ U := union_subset_union hA₁_sub_X hB₁_sub_Y
  have hR_eq_AB : R = (A \ A₁) ∪ (B \ B₁) := by
    ext v; simp only [R, ← hAB_union, mem_sdiff, mem_union]
    exact ⟨fun ⟨hvAB, hn⟩ ↦ hvAB.imp (fun hA ↦ ⟨hA, fun h1 ↦ hn (Or.inl h1)⟩)
        (fun hB ↦ ⟨hB, fun h1 ↦ hn (Or.inr h1)⟩),
      fun h ↦ h.elim
        (fun ⟨hA, hnA⟩ ↦ ⟨Or.inl hA, fun h1 ↦ h1.elim hnA
          fun hB₁ ↦ Finset.disjoint_left.mp hAB_disj hA (hB₁_sub hB₁)⟩)
        (fun ⟨hB, hnB⟩ ↦ ⟨Or.inr hB, fun h1 ↦ h1.elim
          (fun hA₁ ↦ Finset.disjoint_right.mp hAB_disj hB (hA₁_sub hA₁)) hnB⟩)⟩
  have hR_eq_XY : R = X' ∪ Y' ∪ Z₀ := by
    ext v; simp only [R, X', Y', Z₀, U, mem_sdiff, mem_union]
    constructor
    · rintro ⟨hvW, hvAB⟩
      by_cases hvU : v ∈ X ∨ v ∈ Y
      · exact Or.inl (hvU.imp (fun hvX ↦ ⟨hvX, fun h ↦ hvAB (Or.inl h)⟩)
          (fun hvY ↦ ⟨hvY, fun h ↦ hvAB (Or.inr h)⟩))
      · exact Or.inr ⟨hvW, hvU⟩
    · rintro ((⟨hvX, hvA⟩ | ⟨hvY, hvB⟩) | ⟨hvW, hvXY⟩)
      · exact ⟨hX_sub_W hvX, fun h ↦ h.elim hvA fun hB₁ ↦
          Finset.disjoint_left.mp hXY_disj hvX (hB₁_sub_Y hB₁)⟩
      · exact ⟨hY_sub_W hvY, fun h ↦ h.elim (fun hA₁ ↦
          Finset.disjoint_right.mp hXY_disj hvY (hA₁_sub_X hA₁)) hvB⟩
      · exact ⟨hvW, fun h ↦ hvXY (h.imp (@hA₁_sub_X _) (@hB₁_sub_Y _))⟩
  have hR_card_XY : R.card = X'.card + Y'.card + Z₀.card := by
    have hd1 : Disjoint X' Y' := hXY_disj.mono sdiff_subset sdiff_subset
    have hd2 : Disjoint (X' ∪ Y') Z₀ :=
      disjoint_sdiff_self_right.mono_left (union_subset (sdiff_subset.trans subset_union_left)
        (sdiff_subset.trans subset_union_right))
    rw [hR_eq_XY, card_union_of_disjoint hd2, card_union_of_disjoint hd1]
  have hR_card_AB : R.card = (A \ A₁).card + (B \ B₁).card := by
    rw [hR_eq_AB, card_union_of_disjoint (hAB_disj.mono sdiff_subset sdiff_subset)]
  have hZ₀_deg_W : ∀ z ∈ Z₀, G.degreeIn W z ≤ R.card := fun z hz ↦ by
    have hz_notX := hnot_X z hz
    have hz_notY := hnot_Y z hz
    have hdeg_AB : G.degreeIn (A₁ ∪ B₁) z ≤ 1 := by
      rw [G.degreeIn_union hA₁B₁_disj]
      by_cases hA0 : G.degreeIn A₁ z = 0
      · omega
      · obtain ⟨a, ha⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hA0)
        rw [mem_neighborFinsetIn] at ha
        have hB0 : G.degreeIn B₁ z = 0 := by
          by_contra hB_ne
          obtain ⟨b, hb⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hB_ne)
          rw [mem_neighborFinsetIn] at hb
          exact hno_both z a b ha.1 hb.1 ha.2 hb.2
        omega
    have hzR : z ∈ R := by rw [hR_eq_XY]; exact mem_union_right _ hz
    have hW_split : W = (A₁ ∪ B₁) ∪ R :=
      (Finset.union_sdiff_of_subset (hA₁B₁_sub_U.trans hU_sub_W)).symm
    rw [hW_split, G.degreeIn_union disjoint_sdiff_self_right]
    change G.degreeIn (A₁ ∪ B₁) z + G.degreeIn R z ≤ R.card
    have hdegR : G.degreeIn R z ≤ R.card - 1 := by
      rw [← G.degreeIn_erase_self R z, ← card_erase_of_mem hzR]
      exact G.degreeIn_le_card (R.erase z) z
    have hR_pos : 1 ≤ R.card := card_pos.mpr ⟨z, hzR⟩
    omega
  have hcut_XY : (G.cutEdgeCount X Y : ℝ) ≤
      (X.card : ℝ) * (Y.card : ℝ) - (7 / 100 : ℝ) * (n : ℝ) * ((X'.card : ℝ) + (Y'.card : ℝ)) := by
    have hX_split : X = A₁ ∪ X' := (Finset.union_sdiff_of_subset hA₁_sub_X).symm
    have hY_split : Y = B₁ ∪ Y' := (Finset.union_sdiff_of_subset hB₁_sub_Y).symm
    have hcut4 : G.cutEdgeCount X Y =
        G.cutEdgeCount A₁ B₁ + G.cutEdgeCount A₁ Y' +
          G.cutEdgeCount X' B₁ + G.cutEdgeCount X' Y' := by
      conv_lhs => rw [hX_split, hY_split]
      rw [G.cutEdgeCount_union_left disjoint_sdiff_self_right,
        G.cutEdgeCount_union_right A₁ disjoint_sdiff_self_right,
        G.cutEdgeCount_union_right X' disjoint_sdiff_self_right]
      ring
    have hc1 : (G.cutEdgeCount A₁ B₁ : ℝ) ≤ (A₁.card : ℝ) * (B₁.card : ℝ) := by
      rw [G.cutEdgeCount_eq_sum_degreeIn_left]
      exact_mod_cast (Finset.sum_le_sum fun a _ ↦ G.degreeIn_le_card B₁ a).trans_eq
        (by rw [Finset.sum_const, smul_eq_mul])
    have hc4 : (G.cutEdgeCount X' Y' : ℝ) ≤ (X'.card : ℝ) * (Y'.card : ℝ) := by
      rw [G.cutEdgeCount_eq_sum_degreeIn_left]
      exact_mod_cast (Finset.sum_le_sum fun x _ ↦ G.degreeIn_le_card Y' x).trans_eq
        (by rw [Finset.sum_const, smul_eq_mul])
    have hc3 : (G.cutEdgeCount X' B₁ : ℝ) ≤
        (X'.card : ℝ) * ((B₁.card : ℝ) - (7 / 100 : ℝ) * (n : ℝ)) := by
      rw [G.cutEdgeCount_eq_sum_degreeIn_left, Nat.cast_sum]
      exact (Finset.sum_le_sum fun x hx ↦ hX'_miss x hx).trans_eq
        (by rw [Finset.sum_const, nsmul_eq_mul])
    have hc2 : (G.cutEdgeCount A₁ Y' : ℝ) ≤
        (Y'.card : ℝ) * ((A₁.card : ℝ) - (7 / 100 : ℝ) * (n : ℝ)) := by
      rw [G.cutEdgeCount_eq_sum_degreeIn_right, Nat.cast_sum]
      exact (Finset.sum_le_sum fun y hy ↦ hY'_miss y hy).trans_eq
        (by rw [Finset.sum_const, nsmul_eq_mul])
    have hX_card_add : (X'.card : ℝ) + (A₁.card : ℝ) = (X.card : ℝ) := by
      exact_mod_cast card_sdiff_add_card_eq_card hA₁_sub_X
    have hY_card_add : (Y'.card : ℝ) + (B₁.card : ℝ) = (Y.card : ℝ) := by
      exact_mod_cast card_sdiff_add_card_eq_card hB₁_sub_Y
    have hcut4_r : (G.cutEdgeCount X Y : ℝ) =
        (G.cutEdgeCount A₁ B₁ : ℝ) + (G.cutEdgeCount A₁ Y' : ℝ) +
          (G.cutEdgeCount X' B₁ : ℝ) + (G.cutEdgeCount X' Y' : ℝ) := by exact_mod_cast hcut4
    have hdist : (A₁.card : ℝ) * (B₁.card : ℝ) +
        (Y'.card : ℝ) * ((A₁.card : ℝ) - (7 / 100 : ℝ) * (n : ℝ)) +
        (X'.card : ℝ) * ((B₁.card : ℝ) - (7 / 100 : ℝ) * (n : ℝ)) +
        (X'.card : ℝ) * (Y'.card : ℝ) =
        ((A₁.card : ℝ) + (X'.card : ℝ)) * ((B₁.card : ℝ) + (Y'.card : ℝ)) -
          (7 / 100 : ℝ) * (n : ℝ) * ((X'.card : ℝ) + (Y'.card : ℝ)) := by ring
    rw [show (A₁.card : ℝ) + (X'.card : ℝ) = (X.card : ℝ) by linarith,
      show (B₁.card : ℝ) + (Y'.card : ℝ) = (Y.card : ℝ) by linarith] at hdist
    linarith
  have hsum_W_le : 2 * (G.induce (W : Set (Fin n))).edgeFinset.card ≤
      2 * G.cutEdgeCount X Y + 2 * (Z₀.card * R.card) := by
    have hsum_U : ∑ w ∈ U, G.degreeIn U w = 2 * G.cutEdgeCount X Y := by
      rw [Finset.sum_union hXY_disj]
      have hsumX : ∑ x ∈ X, G.degreeIn U x = G.cutEdgeCount X Y := by
        rw [G.cutEdgeCount_eq_sum_degreeIn_left]
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        rw [G.degreeIn_union hXY_disj, hX_indep x hx, zero_add]
      have hsumY : ∑ y ∈ Y, G.degreeIn U y = G.cutEdgeCount X Y := by
        rw [G.cutEdgeCount_eq_sum_degreeIn_right]
        refine Finset.sum_congr rfl fun y hy ↦ ?_
        rw [G.degreeIn_union hXY_disj, hY_indep y hy, add_zero]
      rw [hsumX, hsumY]; ring
    have hW_split : W = U ∪ Z₀ := (Finset.union_sdiff_of_subset hU_sub_W).symm
    have hUZ₀_disj : Disjoint U Z₀ := disjoint_sdiff_self_right
    have hhand := (G.sum_degreeIn_eq_two_mul_card_edgeFinset_induce W).symm
    have h1 : ∑ w ∈ W, G.degreeIn W w =
        (∑ u ∈ U, G.degreeIn U u) + (∑ u ∈ U, G.degreeIn Z₀ u) + ∑ z ∈ Z₀, G.degreeIn W z := by
      conv_lhs => rw [hW_split, Finset.sum_union hUZ₀_disj]
      have hU_part : ∑ u ∈ U, G.degreeIn (U ∪ Z₀) u =
          (∑ u ∈ U, G.degreeIn U u) + ∑ u ∈ U, G.degreeIn Z₀ u := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun u _ ↦ G.degreeIn_union hUZ₀_disj u
      rw [hU_part, ← hW_split, add_assoc]
    have h2 : ∑ u ∈ U, G.degreeIn Z₀ u ≤ ∑ z ∈ Z₀, G.degreeIn W z := by
      rw [← G.cutEdgeCount_eq_sum_degreeIn_left U Z₀, G.cutEdgeCount_eq_sum_degreeIn_right]
      exact Finset.sum_le_sum fun z _ ↦ G.degreeIn_mono_set hU_sub_W z
    have h3 : ∑ z ∈ Z₀, G.degreeIn W z ≤ Z₀.card * R.card :=
      (Finset.sum_le_sum fun z hz ↦ hZ₀_deg_W z hz).trans_eq
        (by rw [Finset.sum_const, smul_eq_mul])
    omega
  let eW : ℝ := ((G.induce (W : Set (Fin n))).edgeFinset.card : ℝ)
  let r : ℝ := (R.card : ℝ)
  let z : ℝ := (Z₀.card : ℝ)
  have hXY_prod : 4 * ((X.card : ℝ) * (Y.card : ℝ)) ≤ (n : ℝ) ^ 2 - 2 * (n : ℝ) * z + z ^ 2 := by
    have hUZ_card : Z₀.card + U.card = W.card := card_sdiff_add_card_eq_card hU_sub_W
    have hXY_card : X.card + Y.card = U.card := (card_union_of_disjoint hXY_disj).symm
    have hle : X.card + Y.card + Z₀.card ≤ n := by omega
    have hr : (X.card : ℝ) + (Y.card : ℝ) ≤ (n : ℝ) - z := by
      have hr' : (X.card : ℝ) + (Y.card : ℝ) + z ≤ (n : ℝ) := by dsimp only [z]; exact_mod_cast hle
      linarith
    have hsq_le : ((X.card : ℝ) + (Y.card : ℝ)) ^ 2 ≤ ((n : ℝ) - z) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hr 2
    have h4 : 4 * ((X.card : ℝ) * (Y.card : ℝ)) ≤ ((X.card : ℝ) + (Y.card : ℝ)) ^ 2 := by
      linarith [sq_nonneg ((X.card : ℝ) - (Y.card : ℝ))]
    have hexp : ((n : ℝ) - z) ^ 2 = (n : ℝ) ^ 2 - 2 * (n : ℝ) * z + z ^ 2 := by ring
    linarith
  have hr_le_02n : r ≤ (2 / 100 : ℝ) * (n : ℝ) := by
    have hr_ab : r = ((A \ A₁).card : ℝ) + ((B \ B₁).card : ℝ) := by
      dsimp only [r]; exact_mod_cast hR_card_AB
    linarith
  have hz_nn : 0 ≤ z := Nat.cast_nonneg _
  have hz_le_02n : z ≤ (2 / 100 : ℝ) * (n : ℝ) := by
    have hz_le_r : z ≤ r := by dsimp only [z, r]; exact_mod_cast (by omega : Z₀.card ≤ R.card)
    linarith
  have hz_sq : z ^ 2 ≤ ((2 / 100 : ℝ) * (n : ℝ)) * z := by
    rw [sq]; exact mul_le_mul_of_nonneg_right hz_le_02n hz_nn
  have hzr_le : z * r ≤ z * ((2 / 100 : ℝ) * (n : ℝ)) :=
    mul_le_mul_of_nonneg_left hr_le_02n hz_nn
  have hr_card_XY_r : r = (X'.card : ℝ) + (Y'.card : ℝ) + z := by
    dsimp only [r, z]; exact_mod_cast hR_card_XY
  have hsum_W_le_r : 2 * eW ≤ 2 * (G.cutEdgeCount X Y : ℝ) + 2 * (z * r) := by
    dsimp only [eW, z, r]; exact_mod_cast hsum_W_le
  have hnz_nn : 0 ≤ (n : ℝ) * z := by positivity
  have hub : 2 * eW ≤ (n : ℝ) ^ 2 / 2 - (14 / 100 : ℝ) * (n : ℝ) * r := by
    have hlin1 : z ^ 2 / 2 + 2 * (z * r) ≤ (5 / 100 : ℝ) * ((n : ℝ) * z) := by
      linarith [show ((2 / 100 : ℝ) * (n : ℝ)) * z = (2 / 100 : ℝ) * ((n : ℝ) * z) by ring,
        show z * ((2 / 100 : ℝ) * (n : ℝ)) = (2 / 100 : ℝ) * ((n : ℝ) * z) by ring]
    have hlin2 : (14 / 100 : ℝ) * (n : ℝ) * r =
        (14 / 100 : ℝ) * (n : ℝ) * ((X'.card : ℝ) + (Y'.card : ℝ)) +
          (14 / 100 : ℝ) * ((n : ℝ) * z) := by rw [hr_card_XY_r]; ring
    linarith
  have hcn_pos : 0 < (c : ℝ) * (n : ℝ) := mul_pos (by linarith) hn_pos
  have hmul_lt : ((14 / 100 : ℝ) * (n : ℝ)) * r < ((14 / 100 : ℝ) * (n : ℝ)) * (8 * (c : ℝ)) := by
    have h1 : (14 / 100 : ℝ) * (n : ℝ) * r ≤ (11 / 10 : ℝ) * ((c : ℝ) * (n : ℝ)) := by linarith
    have h2 : (11 / 10 : ℝ) * ((c : ℝ) * (n : ℝ)) < (112 / 100 : ℝ) * ((c : ℝ) * (n : ℝ)) := by
      linarith
    have h3 : (112 / 100 : ℝ) * ((c : ℝ) * (n : ℝ)) =
        ((14 / 100 : ℝ) * (n : ℝ)) * (8 * (c : ℝ)) := by ring
    linarith
  have hr_lt_8c : r < 8 * (c : ℝ) :=
    lt_of_mul_lt_mul_left hmul_lt (by positivity : (0 : ℝ) ≤ (14 / 100 : ℝ) * (n : ℝ))
  dsimp only [r] at hr_lt_8c
  have hR_nat_lt : R.card < 8 * c := by exact_mod_cast hr_lt_8c
  have hz₀_lb : 11 * c ≤ G.degreeIn W z₀ := hW_in z₀ (mem_sdiff.mp hz₀).1
  have hz₀_ub : G.degreeIn W z₀ ≤ R.card := hZ₀_deg_W z₀ hz₀
  omega

/-- Steps 2–4 of Zou–Li–Peng on `Fin n`: for `n` sufficiently large, the peeled core `W` is
bipartite. -/
private lemma exists_bipartite_core_of_free_cycleGraph_odd_fin {ℓ c : ℕ}
    (hℓ : 2 ≤ ℓ) (hc : 2 ≤ c) :
    ∃ n₀ : ℕ, ∀ {n : ℕ}, n₀ ≤ n → ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      (cycleGraph (2 * ℓ + 1)).Free G →
      ((n : ℝ) - (c : ℝ)) ^ 2 / 4 ≤ (G.edgeFinset.card : ℝ) →
      ∃ W : Finset (Fin n),
        (G.induce (W : Set (Fin n))).IsBipartite ∧
        n - 2 * c ≤ W.card ∧
        11 * c ≤ (G.induce (W : Set (Fin n))).minDegree ∧
        (∀ w ∈ W, 11 * c ≤ G.degreeIn W w) ∧
        (∀ v ∉ W, G.degreeIn W v < 11 * c) := by
  obtain ⟨N₁, hpeel⟩ := exists_peeled_core_fin hℓ hc
  obtain ⟨_, hχ⟩ := isEdgeCritical_and_chromaticNumber_cycleGraph_odd (by omega : 1 ≤ ℓ)
  obtain ⟨δ_stab, hδ_pos, N_stab, hstab⟩ :=
    exists_colorable_sub_of_free_card_edgeFinset_ge.{0, 0} (cycleGraph (2 * ℓ + 1))
      (by omega : 1 ≤ 2) hχ (by norm_num : (0 : ℝ) < 1 / 10000)
  obtain ⟨N_δ, hN_δ⟩ := exists_nat_ge ((8 * (c : ℝ)) / δ_stab)
  let n₀ : ℕ := max (max N₁ (N_stab + 2 * c))
    (max N_δ (1000000 * c + 100 * (2 * ℓ + 2) + 1000))
  refine ⟨n₀, fun {n} hn G _ hfree hedges ↦ ?_⟩
  have hN₁ : N₁ ≤ n := (le_trans (le_max_left _ _) (le_max_left _ _)).trans hn
  have hN_stab_n : N_stab + 2 * c ≤ n := (le_trans (le_max_right _ _) (le_max_left _ _)).trans hn
  have hN_δ_n : N_δ ≤ n := (le_trans (le_max_left _ _) (le_max_right _ _)).trans hn
  have hbig : 1000000 * c + 100 * (2 * ℓ + 2) + 1000 ≤ n :=
    (le_trans (le_max_right _ _) (le_max_right _ _)).trans hn
  obtain ⟨W, hW_card, hW_in, hW_out, hW_edges⟩ := hpeel hN₁ G hfree hedges
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hc_real : (2 : ℝ) ≤ c := by exact_mod_cast hc
  have hn_big_c : 1000000 * (c : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast (by omega : 1000000 * c ≤ n)
  have hW_le_n : W.card ≤ n := (card_le_univ W).trans_eq (Fintype.card_fin n)
  have hH_lb_c : (n : ℝ) ^ 2 / 4 - (11 / 20 : ℝ) * (c : ℝ) * (n : ℝ) ≤
      ((G.induce (W : Set (Fin n))).edgeFinset.card : ℝ) := by
    have h22 : 22 * (c : ℝ) ^ 2 ≤ (1 / 20 : ℝ) * (c : ℝ) * (n : ℝ) := by nlinarith
    nlinarith
  have hH_lb_sq : (2499 / 10000 : ℝ) * (n : ℝ) ^ 2 ≤
      ((G.induce (W : Set (Fin n))).edgeFinset.card : ℝ) := by nlinarith
  have hH_stab_in : (1 - 1 / ((2 : ℕ) : ℝ) - δ_stab) * (W.card.choose 2 : ℝ) ≤
      ((G.induce (W : Set (Fin n))).edgeFinset.card : ℝ) := by
    have hW_half : (n : ℝ) / 2 + 1 ≤ (W.card : ℝ) := by
      have hle : 2 * c ≤ n := by omega
      have hsub : ((n - 2 * c : ℕ) : ℝ) ≤ (W.card : ℝ) := by exact_mod_cast hW_card
      rw [Nat.cast_sub hle, Nat.cast_mul, Nat.cast_two] at hsub
      linarith
    have hchoose_eq : (W.card.choose 2 : ℝ) = (W.card : ℝ) * ((W.card : ℝ) - 1) / 2 := by
      rw [Nat.cast_choose_two]
    have hW_real_le : (W.card : ℝ) ≤ (n : ℝ) := by exact_mod_cast hW_le_n
    have hchoose_ub : (W.card.choose 2 : ℝ) ≤ (n : ℝ) ^ 2 / 2 := by rw [hchoose_eq]; nlinarith
    have hchoose_lb : (n : ℝ) ^ 2 / 8 ≤ (W.card.choose 2 : ℝ) := by rw [hchoose_eq]; nlinarith
    have hδ_mul : (c : ℝ) * (n : ℝ) ≤ δ_stab * ((n : ℝ) ^ 2 / 8) := by
      have hdiv_le : (8 * (c : ℝ)) / δ_stab ≤ (n : ℝ) :=
        hN_δ.trans (by exact_mod_cast hN_δ_n)
      have h8c : 8 * (c : ℝ) ≤ (n : ℝ) * δ_stab := (div_le_iff₀ hδ_pos).mp hdiv_le
      nlinarith
    have hδ_choose : δ_stab * ((n : ℝ) ^ 2 / 8) ≤ δ_stab * (W.card.choose 2 : ℝ) :=
      mul_le_mul_of_nonneg_left hchoose_lb hδ_pos.le
    have hcn_nn : 0 ≤ (c : ℝ) * (n : ℝ) := by positivity
    have hexp : (1 - 1 / ((2 : ℕ) : ℝ) - δ_stab) * (W.card.choose 2 : ℝ) =
        (W.card.choose 2 : ℝ) / 2 - δ_stab * (W.card.choose 2 : ℝ) := by push_cast; ring
    linarith
  obtain ⟨A, B, hAB_disj, hAB_union, hmaxA, hmaxB, hcut_lb⟩ :=
    exists_maxCut_partition_on_core hstab hfree (by omega) hH_stab_in
  have hcut_sq : (2498 / 10000 : ℝ) * (n : ℝ) ^ 2 ≤ (G.cutEdgeCount A B : ℝ) := by linarith
  have hAB_sum_le : (A.card : ℝ) + (B.card : ℝ) ≤ (n : ℝ) := by
    have hsum : A.card + B.card = W.card := by
      rw [← card_union_of_disjoint hAB_disj, hAB_union]
    exact_mod_cast (hsum ▸ hW_le_n)
  obtain ⟨_, hA_ub, _, hB_ub, hA_sdiff_le⟩ :=
    cut_part_and_sdiff_bounds G hn_pos hAB_sum_le hcut_sq
  obtain ⟨hB_lb, _, hA_lb, _, hB_sdiff_le⟩ :=
    cut_part_and_sdiff_bounds G hn_pos (by linarith : (B.card : ℝ) + (A.card : ℝ) ≤ (n : ℝ))
      (G.cutEdgeCount_comm A B ▸ hcut_sq)
  let A₁ : Finset (Fin n) := A.filter (fun a ↦ 2 * n ≤ 5 * G.degreeIn B a)
  let B₁ : Finset (Fin n) := B.filter (fun b ↦ 2 * n ≤ 5 * G.degreeIn A b)
  have hA₁_sub : A₁ ⊆ A := filter_subset _ _
  have hB₁_sub : B₁ ⊆ B := filter_subset _ _
  have hA₁B₁_disj : Disjoint A₁ B₁ := hAB_disj.mono hA₁_sub hB₁_sub
  have hM_le_n : ((2 * ℓ + 2 : ℕ) : ℝ) ≤ (26 / 100 : ℝ) * (n : ℝ) := by
    have hreal : 100 * ((2 * ℓ + 2 : ℕ) : ℝ) ≤ 26 * (n : ℝ) := by
      exact_mod_cast (by omega : 100 * (2 * ℓ + 2) ≤ 26 * n)
    linarith
  obtain ⟨hdegA_M, hcomA_M⟩ :=
    high_degree_and_common_neighbors G rfl hB₁_sub hB_ub hB_sdiff_le hM_le_n
  obtain ⟨hdegB_M, hcomB_M⟩ :=
    high_degree_and_common_neighbors G rfl hA₁_sub hA_ub hA_sdiff_le hM_le_n
  have hno_both : ∀ v a b : Fin n, a ∈ A₁ → b ∈ B₁ → G.Adj v a → G.Adj v b → False :=
    fun v a b ha hb hva hvb ↦
      not_adj_both_of_free_cycleGraph_odd hℓ hfree hA₁B₁_disj hdegA_M hdegB_M hcomB_M ha hb hva hvb
  let X : Finset (Fin n) := W.filter (fun w ↦ 2 ≤ G.degreeIn B₁ w)
  let Y : Finset (Fin n) := W.filter (fun w ↦ 2 ≤ G.degreeIn A₁ w)
  have hXY_disj : Disjoint X Y := by
    rw [Finset.disjoint_left]
    intro w hwX hwY
    obtain ⟨b, hb⟩ := Finset.card_pos.mp (lt_of_lt_of_le Nat.zero_lt_two (mem_filter.mp hwX).2)
    obtain ⟨a, ha⟩ := Finset.card_pos.mp (lt_of_lt_of_le Nat.zero_lt_two (mem_filter.mp hwY).2)
    rw [mem_neighborFinsetIn] at hb ha
    exact hno_both w a b ha.1 hb.1 ha.2 hb.2
  have hA₁_sub_X : A₁ ⊆ X := fun a ha ↦
    mem_filter.mpr ⟨hAB_union ▸ mem_union_left B (hA₁_sub ha),
      (by omega : 2 ≤ 2 * ℓ + 2).trans (hdegA_M a ha)⟩
  have hB₁_sub_Y : B₁ ⊆ Y := fun b hb ↦
    mem_filter.mpr ⟨hAB_union ▸ mem_union_right A (hB₁_sub hb),
      (by omega : 2 ≤ 2 * ℓ + 2).trans (hdegB_M b hb)⟩
  have hX_indep : ∀ x ∈ X, G.degreeIn X x = 0 := fun x hx ↦
    degreeIn_filter_two_le_eq_zero hℓ hfree hA₁B₁_disj hdegA_M hdegB_M hcomB_M hx
  have hY_indep : ∀ y ∈ Y, G.degreeIn Y y = 0 := fun y hy ↦
    degreeIn_filter_two_le_eq_zero hℓ hfree hA₁B₁_disj.symm hdegB_M hdegA_M hcomA_M hy
  have hA₁_card_lb : (47 / 100 : ℝ) * (n : ℝ) ≤ (A₁.card : ℝ) := by
    have hcard_add : ((A \ A₁).card : ℝ) + (A₁.card : ℝ) = (A.card : ℝ) := by
      exact_mod_cast card_sdiff_add_card_eq_card hA₁_sub
    linarith
  have hB₁_card_lb : (47 / 100 : ℝ) * (n : ℝ) ≤ (B₁.card : ℝ) := by
    have hcard_add : ((B \ B₁).card : ℝ) + (B₁.card : ℝ) = (B.card : ℝ) := by
      exact_mod_cast card_sdiff_add_card_eq_card hB₁_sub
    linarith
  have hZ₀_empty : W \ (X ∪ Y) = ∅ :=
    sdiff_union_eq_empty_of_core G hn_pos hc_real hW_le_n hW_in hH_lb_c
      hAB_disj hAB_union hA₁_sub hB₁_sub hA_sdiff_le hB_sdiff_le
      (filter_subset _ _) (filter_subset _ _)
      (fun z hz h2 ↦ (mem_sdiff.mp hz).2
        (mem_union_left Y (mem_filter.mpr ⟨(mem_sdiff.mp hz).1, h2⟩)))
      (fun z hz h2 ↦ (mem_sdiff.mp hz).2
        (mem_union_right X (mem_filter.mpr ⟨(mem_sdiff.mp hz).1, h2⟩)))
      hA₁_sub_X hB₁_sub_Y hXY_disj hX_indep hY_indep
      (fun x hx ↦ sdiff_cross_degree_le G hAB_union rfl hA₁_sub hB₁_sub hmaxB
        hA_sdiff_le hB₁_card_lb hno_both hx)
      (fun y hy ↦ sdiff_cross_degree_le G (Finset.union_comm A B ▸ hAB_union) rfl hB₁_sub hA₁_sub
        hmaxA hB_sdiff_le hA₁_card_lb (fun v b a hb ha hvb hva ↦ hno_both v a b ha hb hva hvb) hy)
      hno_both
  have hW_eq_XY : W = X ∪ Y := Subset.antisymm (sdiff_eq_empty_iff_subset.mp hZ₀_empty)
    (union_subset (filter_subset _ _) (filter_subset _ _))
  have hW_bip : (G.induce (W : Set (Fin n))).IsBipartite := by
    refine ⟨Coloring.mk (fun w ↦ if w.1 ∈ X then (0 : Fin 2) else 1) ?_⟩
    intro w₁ w₂ hadj
    change G.Adj w₁.1 w₂.1 at hadj
    by_cases h1 : w₁.1 ∈ X <;> by_cases h2 : w₂.1 ∈ X
    · exfalso
      have hpos : 0 < G.degreeIn X w₁.1 :=
        card_pos.mpr ⟨w₂.1, mem_neighborFinsetIn.mpr ⟨h2, hadj⟩⟩
      exact (hX_indep w₁.1 h1 ▸ hpos).false
    · simp [h1, h2]
    · simp [h1, h2]
    · exfalso
      have hy₁ : w₁.1 ∈ Y := (mem_union.mp (hW_eq_XY ▸ w₁.2)).resolve_left h1
      have hy₂ : w₂.1 ∈ Y := (mem_union.mp (hW_eq_XY ▸ w₂.2)).resolve_left h2
      have hpos : 0 < G.degreeIn Y w₁.1 :=
        card_pos.mpr ⟨w₂.1, mem_neighborFinsetIn.mpr ⟨hy₂, hadj⟩⟩
      exact (hY_indep w₁.1 hy₁ ▸ hpos).false
  have hW_ne : W.Nonempty := card_pos.mp (by omega : 0 < W.card)
  have hW_mindeg : 11 * c ≤ (G.induce (W : Set (Fin n))).minDegree :=
    (le_minDegree_induce_iff_forall_le_degreeIn hW_ne (11 * c)).mpr hW_in
  exact ⟨W, hW_bip, hW_card, hW_mindeg, hW_in, hW_out⟩

/-- **Zou–Li–Peng bipartite-core lemma**: for fixed `ℓ ≥ 2` and `c ≥ 2`, there exists `n₀ : ℕ`
such that every `cycleGraph (2 * ℓ + 1)`-free finite simple graph `G` on `|V| ≥ n₀` vertices with
at least `(|V| - c) ^ 2 / 4` edges contains an induced bipartite core `W : Finset V` of cardinality
at least `|V| - 2 * c` with `(G.induce (W : Set V)).minDegree ≥ 11 * c` (equivalently
`∀ w ∈ W, 11 * c ≤ G.degreeIn W w`) and `∀ v ∉ W, G.degreeIn W v < 11 * c`. -/
theorem exists_bipartite_core_of_free_cycleGraph_odd.{u} {ℓ c : ℕ} (hℓ : 2 ≤ ℓ) (hc : 2 ≤ c) :
    ∃ n₀ : ℕ, ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      n₀ ≤ Fintype.card V →
      (cycleGraph (2 * ℓ + 1)).Free G →
      ((Fintype.card V : ℝ) - (c : ℝ)) ^ 2 / 4 ≤ (G.edgeFinset.card : ℝ) →
      ∃ W : Finset V,
        (G.induce (W : Set V)).IsBipartite ∧
        Fintype.card V - 2 * c ≤ W.card ∧
        11 * c ≤ (G.induce (W : Set V)).minDegree ∧
        (∀ w ∈ W, 11 * c ≤ G.degreeIn W w) ∧
        (∀ v ∉ W, G.degreeIn W v < 11 * c) := by
  obtain ⟨n₀, hfin⟩ := exists_bipartite_core_of_free_cycleGraph_odd_fin hℓ hc
  refine ⟨max n₀ (2 * c + 1), fun {V} _ G _ hn hfree hedges ↦ ?_⟩
  classical
  let n : ℕ := Fintype.card V
  have hn₀ : n₀ ≤ n := (le_max_left n₀ _).trans hn
  have h2c : 2 * c + 1 ≤ n := (le_max_right n₀ _).trans hn
  let e : V ≃ Fin n := Fintype.equivFin V
  let G' : SimpleGraph (Fin n) := G.comap e.symm
  let φ : G ≃g G' := { toEquiv := e, map_rel_iff' := by simp [G'] }
  have hfree' : (cycleGraph (2 * ℓ + 1)).Free G' := fun ⟨f⟩ ↦ hfree ⟨φ.symm.toCopy.comp f⟩
  have hedges' : ((n : ℝ) - (c : ℝ)) ^ 2 / 4 ≤ (G'.edgeFinset.card : ℝ) := by
    rwa [← φ.card_edgeFinset_eq]
  obtain ⟨W', hW'_bip, hW'_card, -, hW'_in, hW'_out⟩ := hfin hn₀ G' hfree' hedges'
  let W : Finset V := W'.map e.symm.toEmbedding
  have hdeg_eq : ∀ v : V, G.degreeIn W v = G'.degreeIn W' (e v) := fun v ↦ by
    rw [G.degreeIn_def, G'.degreeIn_def]
    refine Finset.card_bij (fun x _ ↦ e x) ?_ (fun _ _ _ _ h ↦ e.injective h) ?_
    · intro x hx
      rw [mem_neighborFinsetIn] at hx ⊢
      rcases mem_map.mp hx.1 with ⟨j, hj, rfl⟩
      simpa [G'] using ⟨hj, hx.2⟩
    · intro j hj
      rw [mem_neighborFinsetIn] at hj
      refine ⟨e.symm j, mem_neighborFinsetIn.mpr ⟨mem_map.mpr ⟨j, hj.1, rfl⟩, ?_⟩,
        e.apply_symm_apply j⟩
      simpa [G'] using hj.2
  have hW_in : ∀ w ∈ W, 11 * c ≤ G.degreeIn W w := fun w hw ↦ by
    rcases mem_map.mp hw with ⟨j, hj, rfl⟩
    rw [hdeg_eq, Equiv.coe_toEmbedding, e.apply_symm_apply]
    exact hW'_in j hj
  have hW_out : ∀ v ∉ W, G.degreeIn W v < 11 * c := fun v hv ↦ by
    rw [hdeg_eq]
    exact hW'_out (e v) fun hj ↦ hv (mem_map.mpr ⟨e v, hj, e.symm_apply_apply v⟩)
  have hW_card : n - 2 * c ≤ W.card := by rwa [card_map]
  have hW_ne : W.Nonempty := card_pos.mp (by omega : 0 < W.card)
  have hW_mindeg : 11 * c ≤ (G.induce (W : Set V)).minDegree :=
    (le_minDegree_induce_iff_forall_le_degreeIn hW_ne (11 * c)).mpr hW_in
  let ψ : G.induce (W : Set V) →g G'.induce (W' : Set (Fin n)) :=
    { toFun := fun w ↦ ⟨e w.1, by
        rcases mem_map.mp w.2 with ⟨j, hj, hj_eq⟩
        change e w.1 ∈ W'
        rwa [← hj_eq, Equiv.coe_toEmbedding, e.apply_symm_apply]⟩
      map_rel' := fun {a b} hab ↦ by
        change G.Adj (e.symm (e a.1)) (e.symm (e b.1))
        simpa using hab }
  exact ⟨W, hW'_bip.of_hom ψ, hW_card, hW_mindeg, hW_in, hW_out⟩

/-- Cleared-denominator natural-number version of the **Zou–Li–Peng bipartite-core lemma** under
`(Fintype.card V - c) ^ 2 ≤ 4 * G.edgeFinset.card`. -/
theorem exists_bipartite_core_of_free_cycleGraph_odd_nat.{u} {ℓ c : ℕ} (hℓ : 2 ≤ ℓ) (hc : 2 ≤ c) :
    ∃ n₀ : ℕ, ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      n₀ ≤ Fintype.card V →
      (cycleGraph (2 * ℓ + 1)).Free G →
      (Fintype.card V - c) ^ 2 ≤ 4 * G.edgeFinset.card →
      ∃ W : Finset V,
        (G.induce (W : Set V)).IsBipartite ∧
        Fintype.card V - 2 * c ≤ W.card ∧
        11 * c ≤ (G.induce (W : Set V)).minDegree ∧
        (∀ w ∈ W, 11 * c ≤ G.degreeIn W w) ∧
        (∀ v ∉ W, G.degreeIn W v < 11 * c) := by
  obtain ⟨n₀, hcore⟩ := exists_bipartite_core_of_free_cycleGraph_odd.{u} hℓ hc
  refine ⟨max n₀ c, fun {V} _ G _ hn hfree hedges ↦ ?_⟩
  have hn₀ : n₀ ≤ Fintype.card V := (le_max_left n₀ c).trans hn
  have hc_le : c ≤ Fintype.card V := (le_max_right n₀ c).trans hn
  have hedges_real : ((Fintype.card V : ℝ) - (c : ℝ)) ^ 2 / 4 ≤ (G.edgeFinset.card : ℝ) := by
    have hr : (((Fintype.card V - c : ℕ) ^ 2 : ℕ) : ℝ) ≤ ((4 * G.edgeFinset.card : ℕ) : ℝ) := by
      exact_mod_cast hedges
    rw [Nat.cast_pow, Nat.cast_sub hc_le, Nat.cast_mul, Nat.cast_ofNat] at hr
    linarith
  exact hcore G hn₀ hfree hedges_real

end AlternatingPathsAndCore

/-! ### 4. Concrete Positive and Negative Witnesses -/

section Witnesses

/-- Positive witness: `cycleGraph 4` (`C_4`) is `C_5`-free. -/
theorem free_cycleGraph_five_cycleGraph_four : (cycleGraph 5).Free (cycleGraph 4) := by
  rintro ⟨f⟩; have hle := Fintype.card_le_of_injective f f.injective; simp at hle

/-- Concrete Zhai–Lin–Shu witness on `cycleGraph 4`: `(cycleGraph 4).adjSpectralRadius` satisfies
the `ℓ = 2` (`C_5`-free) Zhai–Lin–Shu bound. -/
theorem adjSpectralRadius_cycleGraph_four_le_zhai_lin_shu :
    (cycleGraph 4).adjSpectralRadius ≤
      (2 - 1 / 2 + Real.sqrt (4 * ((cycleGraph 4).edgeFinset.card : ℝ) + (2 - 1 / 2) ^ 2)) / 2 := by
  simpa using adjSpectralRadius_le_of_free_cycleGraph_odd (ℓ := 2) (by omega)
    free_cycleGraph_five_cycleGraph_four

/-- Negative witness on `Fin 5`: the complete graph `⊤ : SimpleGraph (Fin 5)` (`K_5`) is not
`C_5`-free. -/
theorem not_free_cycleGraph_five_top_fin_five : ¬ (cycleGraph 5).Free (⊤ : SimpleGraph (Fin 5)) :=
  fun h ↦ h (IsContained.of_le le_top)

/-- On `Fin 5`, the complete graph `⊤` (`K_5`) has adjacency spectral radius `4`. -/
theorem adjSpectralRadius_top_fin_five : (⊤ : SimpleGraph (Fin 5)).adjSpectralRadius = 4 := by
  rw [adjSpectralRadius_top, Fintype.card_fin]; norm_num

/-- Every balanced bipartite Turán graph `turanGraph n 2` is `cycleGraph (2 * ℓ + 1)`-free for all
`1 ≤ ℓ` (providing arbitrary-order dense odd-cycle-free graphs). -/
theorem free_cycleGraph_odd_turanGraph_two {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (n : ℕ) :
    (cycleGraph (2 * ℓ + 1)).Free (turanGraph n 2) :=
  free_turanGraph_of_chromaticNumber_eq (by omega)
    (isEdgeCritical_and_chromaticNumber_cycleGraph_odd hℓ).2 n

/-- Joint non-vacuity witness for the Zou–Li–Peng bipartite-core lemma: for all `ℓ ≥ 2`, `c ≥ 2`,
and `N : ℕ`, there exists `n ≥ N` such that `turanGraph n 2` satisfies all hypotheses of
`exists_bipartite_core_of_free_cycleGraph_odd_nat` and admits a bipartite core `W` of size at least
`n - 2 * c` with minimum induced degree at least `11 * c`. -/
theorem exists_turanGraph_two_bipartite_core {ℓ c : ℕ} (hℓ : 2 ≤ ℓ) (hc : 2 ≤ c) (N : ℕ) :
    ∃ (n : ℕ) (W : Finset (Fin n)),
      N ≤ n ∧ (cycleGraph (2 * ℓ + 1)).Free (turanGraph n 2) ∧
      (n - c) ^ 2 ≤ 4 * (turanGraph n 2).edgeFinset.card ∧
      ((turanGraph n 2).induce (W : Set (Fin n))).IsBipartite ∧
      n - 2 * c ≤ W.card ∧ 11 * c ≤ ((turanGraph n 2).induce (W : Set (Fin n))).minDegree ∧
      (∀ w ∈ W, 11 * c ≤ (turanGraph n 2).degreeIn W w) ∧
      (∀ v ∉ W, (turanGraph n 2).degreeIn W v < 11 * c) := by
  obtain ⟨n₀, hcore⟩ := exists_bipartite_core_of_free_cycleGraph_odd_nat.{0} hℓ hc
  set n : ℕ := 2 * (max (max N n₀) c + 2)
  have hn_even : 2 ∣ n := ⟨max (max N n₀) c + 2, rfl⟩
  have hn_n₀ : n₀ ≤ Fintype.card (Fin n) := by rw [Fintype.card_fin]; omega
  have hfree := free_cycleGraph_odd_turanGraph_two (ℓ := ℓ) (by omega) n
  have hedges_eq : ((turanGraph n 2).edgeFinset.card : ℝ) = (n : ℝ) ^ 2 / 4 := by
    linarith [(card_edgeFinset_turanGraph_eq_iff_dvd n 2 (by omega)).mpr hn_even]
  have hedges : (n - c) ^ 2 ≤ 4 * (turanGraph n 2).edgeFinset.card := by
    have hc_le : c ≤ n := by omega
    have hr : ((n : ℝ) - (c : ℝ)) ^ 2 ≤ 4 * ((turanGraph n 2).edgeFinset.card : ℝ) := by
      rw [hedges_eq]
      have hc_nn : (0 : ℝ) ≤ c := Nat.cast_nonneg _
      have hc_real_le : (c : ℝ) ≤ (n : ℝ) := by exact_mod_cast hc_le
      nlinarith
    exact_mod_cast (by push_cast [hc_le]; exact hr :
      (((n - c : ℕ) ^ 2 : ℕ) : ℝ) ≤ ((4 * (turanGraph n 2).edgeFinset.card : ℕ) : ℝ))
  obtain ⟨W, hW_bip, hW_card, hW_mindeg, hW_in, hW_out⟩ :=
    hcore (turanGraph n 2) hn_n₀ hfree (by rwa [Fintype.card_fin])
  rw [Fintype.card_fin] at hW_card
  exact ⟨n, W, by omega, hfree, hedges, hW_bip, hW_card, hW_mindeg, hW_in, hW_out⟩

end Witnesses

end SimpleGraph
