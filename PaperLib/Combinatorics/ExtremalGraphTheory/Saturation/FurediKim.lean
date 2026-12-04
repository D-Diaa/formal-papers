/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Data.Real.Basic
public import PaperLib.Probability.Combinatorics.FreeProcess.Basic

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PaperLib.Combinatorics.ExtremalGraphTheory.Saturation.Basic
import PaperLib.Combinatorics.ExtremalGraphTheory.Saturation.FurediKimFree
import PaperLib.Combinatorics.ExtremalGraphTheory.Saturation.FurediKimSaturated

/-!
# Füredi–Kim Cycle Saturation Upper Bound (2013)

Establishes the Füredi–Kim upper bound on the cycle saturation number
`SimpleGraph.saturationNumber n (SimpleGraph.cycleGraph k)` for all `7 ≤ k` and `2 * k - 5 ≤ n`
using the explicit `cycleGraph k`-saturated graph `fkGraph (k - 4) m r` on `n` vertices:
* `PaperLib.SimpleGraph.saturationNumber_cycleGraph_mul_lt`:
  `(k - 4) * saturationNumber n (cycleGraph k) < (k - 3) * n + (k - 4) * (k - 4).choose 2`.
* `PaperLib.SimpleGraph.saturationNumber_cycleGraph_lt`:
  `(saturationNumber n (cycleGraph k) : ℝ) < ((k - 3 : ℝ) / (k - 4 : ℝ)) * n + (k - 4).choose 2`.

## Main results

* `PaperLib.SimpleGraph.saturationNumber_cycleGraph_mul_lt`: integer-cleared Füredi–Kim cycle
  saturation upper bound for `7 ≤ k` and `2 * k - 5 ≤ n`.
* `PaperLib.SimpleGraph.saturationNumber_cycleGraph_lt`: real-valued Füredi–Kim cycle saturation
  upper bound `sat(n, C_k) < ((k - 3) / (k - 4)) * n + (k - 4).choose 2`.

## References

* Zoltán Füredi and Younjin Kim, *Cycle-saturated graphs with minimum number of edges*,
  J. Graph Theory 73 (2013), no. 2, 203–215, `doi:10.1002/jgt.21668`.
* Jill R. Faudree, Ralph J. Faudree, and John R. Schmitt, *A survey of minimum saturated graphs*,
  Electron. J. Combin. 18 (2011), Dynamic Survey 19, `doi:10.37236/41`.
* Béla Bollobás, *Modern Graph Theory*, Graduate Texts in Mathematics, vol. 184, Springer, 1998,
  `doi:10.1007/978-1-4612-0619-4`.
-/

open Finset SimpleGraph
open SimpleGraph.FurediKimInternal

namespace PaperLib.SimpleGraph

section FurediKimHelpers

private lemma fkGraph_degree_x {t m r : ℕ} (ht : 3 ≤ t) :
    (fkGraph t m r).degree .x = t + m + 1 := by
  let G := fkGraph t m r
  rw [← card_neighborFinset_eq_degree]
  let fc : Fin (t - 1) ↪ FKVertex t m r := ⟨.clique, fun _ _ h ↦ FKVertex.clique.inj h⟩
  let fp : Fin m ↪ FKVertex t m r :=
    ⟨fun p ↦ .path p ⟨0, by omega⟩, fun _ _ h ↦ (FKVertex.path.inj h).1⟩
  have hset : G.neighborFinset .x =
      ({.y, .z} : Finset (FKVertex t m r)) ∪ Finset.univ.map fc ∪ Finset.univ.map fp := by
    ext v
    simp only [G, mem_neighborFinset, fkGraph_x_adj_iff, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton, Finset.mem_map, Finset.mem_univ, true_and, fc, fp]
    constructor
    · rintro (rfl | rfl | ⟨a, rfl⟩ | ⟨p, i, rfl, hi0⟩)
      · left; left; left; rfl
      · left; left; right; rfl
      · left; right; exact ⟨a, rfl⟩
      · right; refine ⟨p, congrArg (FKVertex.path p) (Fin.ext hi0.symm)⟩
    · rintro (((rfl | rfl) | ⟨a, rfl⟩) | ⟨p, rfl⟩)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl ⟨a, rfl⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨p, ⟨0, by omega⟩, rfl, rfl⟩))
  rw [hset, Finset.card_union_of_disjoint, Finset.card_union_of_disjoint]
  · have h2 : ({.y, .z} : Finset (FKVertex t m r)).card = 2 := by
      rw [Finset.card_pair (by simp)]
    simp [h2]
    omega
  · rw [Finset.disjoint_left]
    intro v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_map, Finset.mem_univ,
      true_and] at hv1 hv2
    rcases hv2 with ⟨a, rfl⟩
    rcases hv1 with h | h <;> cases h
  · rw [Finset.disjoint_left]
    intro v hv1 hv2
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_map,
      Finset.mem_univ, true_and] at hv1 hv2
    rcases hv2 with ⟨p, rfl⟩
    rcases hv1 with (h | h) | ⟨a, h⟩ <;> cases h

private lemma fkGraph_degree_y {t m r : ℕ} (ht : 3 ≤ t) :
    (fkGraph t m r).degree .y = 2 + m := by
  let G := fkGraph t m r
  rw [← card_neighborFinset_eq_degree]
  let fp : Fin m ↪ FKVertex t m r :=
    ⟨fun p ↦ .path p ⟨t - 1, by omega⟩, fun _ _ h ↦ (FKVertex.path.inj h).1⟩
  have hset : G.neighborFinset .y =
      ({.x, .z} : Finset (FKVertex t m r)) ∪ Finset.univ.map fp := by
    ext v
    simp only [G, mem_neighborFinset, fkGraph_y_adj_iff, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton, Finset.mem_map, Finset.mem_univ, true_and, fp]
    constructor
    · rintro (rfl | rfl | ⟨p, i, rfl, hit⟩)
      · left; left; rfl
      · left; right; rfl
      · right; refine ⟨p, congrArg (FKVertex.path p) (Fin.ext (by dsimp; omega))⟩
    · rintro ((rfl | rfl) | ⟨p, rfl⟩)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr ⟨p, ⟨t - 1, by omega⟩, rfl, by dsimp; omega⟩)
  rw [hset, Finset.card_union_of_disjoint]
  · have h2 : ({.x, .z} : Finset (FKVertex t m r)).card = 2 := by
      rw [Finset.card_pair (by simp)]
    simp [h2]
  · rw [Finset.disjoint_left]
    intro v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_map] at hv1 hv2
    rcases hv2 with ⟨p, _, rfl⟩
    rcases hv1 with h | h <;> cases h

private lemma fkGraph_degree_z {t m r : ℕ} (ht : 3 ≤ t) :
    (fkGraph t m r).degree .z = 3 + (if m = 1 then 1 else 0) := by
  let G := fkGraph t m r
  rw [← card_neighborFinset_eq_degree]
  by_cases hm1 : m = 1
  · have hset : G.neighborFinset .z =
        ({.x, .y, .w, .path ⟨0, by omega⟩ ⟨0, by omega⟩} : Finset (FKVertex t m r)) := by
      ext v
      simp only [G, mem_neighborFinset, fkGraph_z_adj_iff, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · rintro (rfl | rfl | rfl | ⟨p, i, rfl, _, hi0⟩)
        · left; rfl
        · right; left; rfl
        · right; right; left; rfl
        · right; right; right
          exact congrArg₂ FKVertex.path (Fin.ext (by omega)) (Fin.ext hi0)
      · rintro (rfl | rfl | rfl | rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr ⟨⟨0, by omega⟩, ⟨0, by omega⟩, rfl, hm1, rfl⟩))
    rw [hset, ite_eq_left hm1]
    rw [Finset.card_insert_of_notMem (by simp), Finset.card_insert_of_notMem (by simp),
      Finset.card_pair (by simp)]
  · have hset : G.neighborFinset .z = ({.x, .y, .w} : Finset (FKVertex t m r)) := by
      ext v
      simp only [G, mem_neighborFinset, fkGraph_z_adj_iff, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · rintro (rfl | rfl | rfl | ⟨_, _, _, hm', _⟩)
        · left; rfl
        · right; left; rfl
        · right; right; rfl
        · exact absurd hm' hm1
      · rintro (rfl | rfl | rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
    rw [hset, ite_eq_right hm1, Finset.card_insert_of_notMem (by simp),
      Finset.card_pair (by simp)]

private lemma fkGraph_degree_w {t m r : ℕ} (ht : 3 ≤ t) :
    (fkGraph t m r).degree .w = t := by
  let G := fkGraph t m r
  rw [← card_neighborFinset_eq_degree]
  let fc : Fin (t - 1) ↪ FKVertex t m r := ⟨.clique, fun _ _ h ↦ FKVertex.clique.inj h⟩
  have hset : G.neighborFinset .w = insert .z (Finset.univ.map fc) := by
    ext v
    simp only [G, mem_neighborFinset, fkGraph_w_adj_iff, Finset.mem_insert, Finset.mem_map,
      Finset.mem_univ, true_and, fc]
    constructor
    · rintro (rfl | ⟨a, rfl⟩)
      · left; rfl
      · right; exact ⟨a, rfl⟩
    · rintro (rfl | ⟨a, rfl⟩)
      · left; rfl
      · right; exact ⟨a, rfl⟩
  rw [hset, Finset.card_insert_of_notMem (by simp [fc])]
  simp
  omega

private lemma fkGraph_degree_clique {t m r : ℕ} (ht : 3 ≤ t) (a : Fin (t - 1)) :
    (fkGraph t m r).degree (.clique a) = t + (if a.val < r then 1 else 0) := by
  let G := fkGraph t m r
  rw [← card_neighborFinset_eq_degree]
  let fc : Fin (t - 1) ↪ FKVertex t m r := ⟨.clique, fun _ _ h ↦ FKVertex.clique.inj h⟩
  let tailSet : Finset (FKVertex t m r) :=
    if ha : a.val < r then {.pend ⟨a.val, ha⟩} else ∅
  have hset : G.neighborFinset (.clique a) =
      ({.x, .w} : Finset (FKVertex t m r)) ∪ (Finset.univ.erase a).map fc ∪ tailSet := by
    ext v
    simp only [G, mem_neighborFinset, fkGraph_clique_adj_iff, Finset.mem_union,
      Finset.mem_insert, Finset.mem_singleton, Finset.mem_map, Finset.mem_erase,
      Finset.mem_univ, and_true, fc]
    constructor
    · rintro (rfl | rfl | ⟨b, rfl, hba⟩ | ⟨j, rfl, hj⟩)
      · left; left; left; rfl
      · left; left; right; rfl
      · left; right; exact ⟨b, hba, rfl⟩
      · right
        have ha : a.val < r := by omega
        simp only [tailSet, dite_eq_left ha, Finset.mem_singleton]
        exact congrArg FKVertex.pend (Fin.ext hj)
    · rintro (((rfl | rfl) | ⟨b, hba, rfl⟩) | hv)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl ⟨b, rfl, hba⟩))
      · by_cases ha : a.val < r
        · simp only [tailSet, dite_eq_left ha, Finset.mem_singleton] at hv
          subst hv
          exact Or.inr (Or.inr (Or.inr ⟨⟨a.val, ha⟩, rfl, rfl⟩))
        · simp [tailSet, dite_eq_right ha] at hv
  rw [hset, Finset.card_union_of_disjoint, Finset.card_union_of_disjoint]
  · have h2 : ({.x, .w} : Finset (FKVertex t m r)).card = 2 := by
      rw [Finset.card_pair (by simp)]
    have hc_card : ((Finset.univ.erase a).map fc).card = t - 2 := by
      rw [Finset.card_map, Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ,
        Fintype.card_fin]
      omega
    have htail : tailSet.card = if a.val < r then 1 else 0 := by
      dsimp only [tailSet]
      split_ifs <;> simp
    rw [h2, hc_card, htail]
    omega
  · rw [Finset.disjoint_left]
    intro v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_map] at hv1 hv2
    rcases hv2 with ⟨b, _, rfl⟩
    rcases hv1 with h | h <;> cases h
  · rw [Finset.disjoint_left]
    intro v hv1 hv2
    by_cases ha : a.val < r
    · simp only [tailSet, dite_eq_left ha, Finset.mem_singleton] at hv2
      subst hv2
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
        Finset.mem_map] at hv1
      rcases hv1 with (h | h) | ⟨b, _, h⟩ <;> cases h
    · simp [tailSet, dite_eq_right ha] at hv2

private lemma fkGraph_degree_path {t m r : ℕ} (ht : 3 ≤ t) (p : Fin m) (i : Fin t) :
    (fkGraph t m r).degree (.path p i) = 2 + (if i.val = 0 ∧ m = 1 then 1 else 0) := by
  let G := fkGraph t m r
  rw [← card_neighborFinset_eq_degree]
  by_cases hi0 : i.val = 0
  · let S0 : Finset (FKVertex t m r) := {.x, .path p ⟨1, by omega⟩}
    let Sz : Finset (FKVertex t m r) := if m = 1 then {.z} else ∅
    have hset : G.neighborFinset (.path p i) = S0 ∪ Sz := by
      ext v
      simp only [G, mem_neighborFinset, fkGraph_path_adj_iff, Finset.mem_union, S0,
        Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro (⟨rfl, _⟩ | ⟨rfl, h⟩ | ⟨rfl, hm1, _⟩ | ⟨j, rfl, hj⟩)
        · left; left; rfl
        · omega
        · right; simp [Sz, hm1]
        · left; right; exact congrArg (FKVertex.path p) (Fin.ext (by dsimp; omega))
      · rintro ((rfl | rfl) | hv)
        · exact Or.inl ⟨rfl, hi0⟩
        · exact Or.inr (Or.inr (Or.inr ⟨⟨1, by omega⟩, rfl, Or.inl (by dsimp; omega)⟩))
        · by_cases hm1 : m = 1
          · simp only [Sz, ite_eq_left hm1, Finset.mem_singleton] at hv
            subst hv
            exact Or.inr (Or.inr (Or.inl ⟨rfl, hm1, hi0⟩))
          · simp [Sz, hm1] at hv
    rw [hset, Finset.card_union_of_disjoint]
    · have hS0 : S0.card = 2 := by rw [Finset.card_pair (by simp)]
      have hSz : Sz.card = if m = 1 then 1 else 0 := by
        dsimp only [Sz]
        split_ifs <;> simp
      rw [hS0, hSz, if_congr (and_iff_right hi0) rfl rfl]
    · rw [Finset.disjoint_left]
      intro v hv1 hv2
      by_cases hm1 : m = 1
      · simp only [Sz, ite_eq_left hm1, Finset.mem_singleton] at hv2
        subst hv2
        simp only [S0, Finset.mem_insert, Finset.mem_singleton] at hv1
        rcases hv1 with h | h <;> cases h
      · simp [Sz, hm1] at hv2
  · by_cases hit : i.val + 1 = t
    · have hset : G.neighborFinset (.path p i) = {.y, .path p ⟨t - 2, by omega⟩} := by
        ext v
        simp only [G, mem_neighborFinset, fkGraph_path_adj_iff, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · rintro (⟨_, h⟩ | ⟨rfl, _⟩ | ⟨_, _, h⟩ | ⟨j, rfl, hj⟩)
          · exact absurd h hi0
          · left; rfl
          · exact absurd h hi0
          · right; exact congrArg (FKVertex.path p) (Fin.ext (by dsimp; omega))
        · rintro (rfl | rfl)
          · exact Or.inr (Or.inl ⟨rfl, hit⟩)
          · exact Or.inr (Or.inr (Or.inr ⟨⟨t - 2, by omega⟩, rfl, Or.inr (by dsimp; omega)⟩))
      rw [hset, Finset.card_pair (by simp), ite_eq_right (by tauto), add_zero]
    · have hset : G.neighborFinset (.path p i) =
          {.path p ⟨i.val - 1, by omega⟩, .path p ⟨i.val + 1, by omega⟩} := by
        ext v
        simp only [G, mem_neighborFinset, fkGraph_path_adj_iff, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · rintro (⟨_, h⟩ | ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨j, rfl, hj⟩)
          · exact absurd h hi0
          · exact absurd h hit
          · exact absurd h hi0
          · rcases hj with hj | hj
            · right; exact congrArg (FKVertex.path p) (Fin.ext (by dsimp; omega))
            · left; exact congrArg (FKVertex.path p) (Fin.ext (by dsimp; omega))
        · rintro (rfl | rfl)
          · exact Or.inr (Or.inr (Or.inr ⟨⟨i.val - 1, by omega⟩, rfl, Or.inr (by dsimp; omega)⟩))
          · exact Or.inr (Or.inr (Or.inr ⟨⟨i.val + 1, by omega⟩, rfl, Or.inl rfl⟩))
      have hne_pair : FKVertex.path (t := t) (m := m) (r := r) p ⟨i.val - 1, by omega⟩ ≠
          .path p ⟨i.val + 1, by omega⟩ := by
        intro h
        have hval := congrArg Fin.val (FKVertex.path.inj h).2
        dsimp at hval
        omega
      rw [hset, Finset.card_pair hne_pair, ite_eq_right (by tauto), add_zero]

private lemma fkGraph_degree_pend {t m r : ℕ} (hr : r < t) (j : Fin r) :
    (fkGraph t m r).degree (.pend j) = 1 := by
  let G := fkGraph t m r
  rw [← card_neighborFinset_eq_degree]
  have hset : G.neighborFinset (.pend j) = {.clique ⟨j.val, by omega⟩} := by
    ext v
    simp only [G, mem_neighborFinset, fkGraph_pend_adj_iff, Finset.mem_singleton]
    constructor
    · rintro ⟨a, rfl, ha⟩; exact congrArg FKVertex.clique (Fin.ext ha.symm)
    · rintro rfl; exact ⟨⟨j.val, by omega⟩, rfl, rfl⟩
  rw [hset, Finset.card_singleton]

private lemma fkGraph_card_edgeFinset {t m r : ℕ} (ht : 3 ≤ t) (hm : 1 ≤ m) (hr : r < t) :
    (fkGraph t m r).edgeFinset.card =
      t.choose 2 + (t + 3) + m * (t + 1) + (if m = 1 then 1 else 0) + r := by
  let G := fkGraph t m r
  have hsum := G.sum_degrees_eq_twice_card_edges
  -- Step 1: decompose the degree sum across the four vertex classes of `FKVertex t m r`.
  have hsum_all : ∑ v : FKVertex t m r, G.degree v =
      G.degree .x + G.degree .y + G.degree .z + G.degree .w +
      (∑ a : Fin (t - 1), G.degree (.clique a)) +
      (∑ p : Fin m, ∑ i : Fin t, G.degree (.path p i)) +
      (∑ j : Fin r, G.degree (.pend j)) := by
    rw [Fintype.sum_equiv (fkVertexEquiv t m r) _
      (fun s ↦ G.degree ((fkVertexEquiv t m r).symm s))
      (fun v ↦ by rw [Equiv.symm_apply_apply])]
    simp only [Fintype.sum_sum_type, Fintype.sum_prod_type]
    have huniv4 : (Finset.univ : Finset (Fin 4)) = {0, 1, 2, 3} := by decide
    rw [huniv4]
    simp only [Finset.sum_insert (by decide : (0 : Fin 4) ∉ ({1, 2, 3} : Finset (Fin 4))),
      Finset.sum_insert (by decide : (1 : Fin 4) ∉ ({2, 3} : Finset (Fin 4))),
      Finset.sum_insert (by decide : (2 : Fin 4) ∉ ({3} : Finset (Fin 4))),
      Finset.sum_singleton]
    simp only [fkVertexEquiv_symm_inl_0, fkVertexEquiv_symm_inl_1, fkVertexEquiv_symm_inl_2,
      fkVertexEquiv_symm_inl_3, fkVertexEquiv_symm_clique, fkVertexEquiv_symm_path,
      fkVertexEquiv_symm_pend]
    ac_rfl
  -- Step 2: evaluate the sums over the clique, path branches, and pendant vertices.
  have hsum_c : ∑ a : Fin (t - 1), G.degree (.clique a) = (t - 1) * t + r := by
    simp_rw [G, fkGraph_degree_clique ht, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    have hboole : ∑ a : Fin (t - 1), (if a.val < r then 1 else 0) = r := by
      rw [Finset.sum_boole]
      let embr : Fin r ↪ Fin (t - 1) :=
        ⟨fun j ↦ ⟨j.val, by omega⟩,
          fun _ _ h ↦ Fin.ext (congrArg (Fin.val : Fin (t - 1) → ℕ) h)⟩
      have hfilt : (Finset.univ.filter (fun a : Fin (t - 1) ↦ a.val < r)) =
          Finset.univ.map embr := by
        ext a
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, embr]
        constructor
        · intro ha; exact ⟨⟨a.val, ha⟩, Fin.ext rfl⟩
        · rintro ⟨j, rfl⟩; exact j.isLt
      rw [hfilt, Finset.card_map, Finset.card_univ, Fintype.card_fin, Nat.cast_id]
    rw [hboole]
  have hsum_p : ∑ p : Fin m, ∑ i : Fin t, G.degree (.path p i) =
      2 * m * t + (if m = 1 then 1 else 0) := by
    have hinner : ∀ p : Fin m, ∑ i : Fin t, G.degree (.path p i) =
        2 * t + (if m = 1 then 1 else 0) := by
      intro p
      simp_rw [G, fkGraph_degree_path ht, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      have h0 : ∑ i : Fin t, (if i.val = 0 ∧ m = 1 then 1 else 0) =
          if m = 1 then 1 else 0 := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin t))]
        have hrest : ∑ i ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin t),
            (if i.val = 0 ∧ m = 1 then 1 else 0) = 0 := by
          refine Finset.sum_eq_zero fun i hi ↦ ?_
          have hne0 : i.val ≠ 0 := fun h ↦ (Finset.mem_erase.mp hi).1 (Fin.ext h)
          simp [hne0]
        rw [hrest, add_zero]
        simp
      rw [h0]
      ring
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    by_cases hm1 : m = 1
    · subst hm1; simp
    · simp [hm1]; ring
  have hsum_pend : ∑ j : Fin r, G.degree (.pend j) = r := by
    simp [G, fkGraph_degree_pend hr]
  -- Step 3: substitute all degree formulas into the handshaking identity.
  rw [hsum_all, fkGraph_degree_x ht, fkGraph_degree_y ht, fkGraph_degree_z ht,
    fkGraph_degree_w ht, hsum_c, hsum_p, hsum_pend] at hsum
  dsimp only [G] at hsum
  have ht1 : (t - 1) * t = 2 * t.choose 2 := by
    rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self t).two_dvd,
      Nat.mul_comm]
  have h2mt : 2 * m * t = 2 * (m * t) := by ring
  have hmt1 : m * (t + 1) = m * t + m := by ring
  rw [ht1, h2mt] at hsum
  rw [hmt1]
  omega

end FurediKimHelpers

public section

/-- **Füredi–Kim cycle saturation upper bound (2013)**, integer-cleared form:
for all `k ≥ 7` and `n ≥ 2 * k - 5`,
`(k - 4) * saturationNumber n (cycleGraph k) < (k - 3) * n + (k - 4) * (k - 4).choose 2`. -/
theorem saturationNumber_cycleGraph_mul_lt {k n : ℕ} (hk : 7 ≤ k) (hn : 2 * k - 5 ≤ n) :
    (k - 4) * saturationNumber n (cycleGraph k) <
      (k - 3) * n + (k - 4) * (k - 4).choose 2 := by
  let t := k - 4
  have ht : 3 ≤ t := by omega
  have hrem_ge : t ≤ n - (t + 3) := by omega
  let m := (n - (t + 3)) / t
  let r := (n - (t + 3)) % t
  have hm : 1 ≤ m := Nat.div_pos hrem_ge (by omega)
  have hr : r < t := Nat.mod_lt _ (by omega)
  have hcard : Fintype.card (FKVertex t m r) = n := by
    rw [card_fkVertex]
    have hdiv := Nat.div_add_mod (n - (t + 3)) t
    change t * m + r = n - (t + 3) at hdiv
    have hmul : m * t = t * m := Nat.mul_comm _ _
    omega
  have hk_eq : t + 4 = k := by omega
  have hsat : IsSaturated (cycleGraph k) (fkGraph t m r) := by
    rw [← hk_eq]
    exact fkGraph_isSaturated ht hm hr
  have hle := saturationNumber_le_card_edgeFinset hcard hsat
  have hedges := fkGraph_card_edgeFinset ht hm hr
  have hk3 : k - 3 = t + 1 := by omega
  rw [hk3]
  have hmul : t * saturationNumber n (cycleGraph k) ≤ t * (fkGraph t m r).edgeFinset.card :=
    Nat.mul_le_mul_left t hle
  rw [hedges] at hmul
  have hn_eq : n = t + 3 + m * t + r := by
    have hdiv := Nat.div_add_mod (n - (t + 3)) t
    change t * m + r = n - (t + 3) at hdiv
    have := Nat.mul_comm m t
    omega
  by_cases hm1 : m = 1
  · simp only [hm1, ↓reduceIte, one_mul] at hmul hn_eq ⊢
    nlinarith
  · simp only [hm1, ↓reduceIte, add_zero] at hmul hn_eq ⊢
    nlinarith

/-- **Füredi–Kim cycle saturation upper bound (2013)**, real form:
for all `k ≥ 7` and `n ≥ 2 * k - 5`,
`saturationNumber n (cycleGraph k) < ((k - 3) / (k - 4)) * n + (k - 4).choose 2`. -/
theorem saturationNumber_cycleGraph_lt {k n : ℕ} (hk : 7 ≤ k) (hn : 2 * k - 5 ≤ n) :
    (saturationNumber n (cycleGraph k) : ℝ) <
      ((k - 3 : ℝ) / (k - 4 : ℝ)) * (n : ℝ) + ((k - 4).choose 2 : ℝ) := by
  have hnat := saturationNumber_cycleGraph_mul_lt hk hn
  have hcast : (((k - 4) * saturationNumber n (cycleGraph k) : ℕ) : ℝ) <
      (((k - 3) * n + (k - 4) * (k - 4).choose 2 : ℕ) : ℝ) := by exact_mod_cast hnat
  have hk4_pos : (0 : ℝ) < (k - 4 : ℝ) := by
    have : (4 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 4 < k)
    linarith
  have hk4_eq : ((k - 4 : ℕ) : ℝ) = (k : ℝ) - 4 := by
    rw [Nat.cast_sub (by omega : 4 ≤ k)]; norm_num
  have hk3_eq : ((k - 3 : ℕ) : ℝ) = (k : ℝ) - 3 := by
    rw [Nat.cast_sub (by omega : 3 ≤ k)]; norm_num
  push_cast at hcast
  rw [hk4_eq, hk3_eq] at hcast
  nlinarith [div_mul_cancel₀ ((k : ℝ) - 3) hk4_pos.ne']

end

end PaperLib.SimpleGraph
