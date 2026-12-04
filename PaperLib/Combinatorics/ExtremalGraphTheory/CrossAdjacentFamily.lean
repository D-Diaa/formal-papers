/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Star

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card

/-!
# Extremal Sum Bounds for Cross-Adjacent Families in Triangle-Free Graphs

This module develops extremal upper bounds on the total cardinality `∑ i ∈ I, (B i).card` of a
finite family `B : ι → Finset V` of vertex subsets in a triangle-free simple graph `G`
(`G.CliqueFree 3`) that is *cross-adjacent*: for all distinct `i, j ∈ I` and all `x ∈ B i`,
`y ∈ B j`, either `x = y` or `G.Adj x y`. All results are proved under standard Lean axioms.

## Main results

- `PaperLib.SimpleGraph.subset_pair_of_cliqueFree_three_of_adj_cross`: in a triangle-free graph,
  if `A` contains an edge `a ~ b` and every cross-pair between `A` and `B` is equal or adjacent,
  then `B ⊆ {a, b}`.
- `PaperLib.SimpleGraph.card_le_one_of_isIndepSet_of_subset_pair_adj`: an independent set
  contained in the endpoints `{a, b}` of an edge has cardinality at most `1`.
- `PaperLib.SimpleGraph.sum_card_le_max_of_cliqueFree_three_of_exists_not_isIndepSet` and
  `PaperLib.SimpleGraph.sum_card_le_of_cliqueFree_three_cross_adj_of_exists_not_isIndepSet`:
  sharp (`max (2 * I.card) (I.card + m - 1)`) and uniform (`2 * I.card + (m - 2)`) sum bounds
  when at least one set `B i` is not independent and every `(B i).card ≤ m`.
- `PaperLib.SimpleGraph.sum_card_le_add_sub_one_of_cliqueFree_three_of_isIndepSet` and
  `PaperLib.SimpleGraph.sum_card_le_of_cliqueFree_three_cross_adj_of_isIndepSet`:
  sharp (`I.card + k - 1` for `3 ≤ I.card`) and uniform (`I.card + 2 * k - 2`) sum bounds
  when every `B i` is nonempty, independent, and of cardinality at most `k`.
- `PaperLib.SimpleGraph.sum_card_le_max_of_cliqueFree_three_cross_adj` and
  `PaperLib.SimpleGraph.sum_card_le_of_cliqueFree_three_cross_adj`: combined two-branch and
  three-branch upper bounds when `(B i).card ≤ m` for all `i ∈ I` and `(B i).card ≤ k` for
  independent `B i`.
- `PaperLib.SimpleGraph.starGraph_cross_adj_sum_eq_two_mul` and
  `PaperLib.SimpleGraph.starGraph_cross_adj_sum_eq_add_sub_one`: sharpness constructions on
  `SimpleGraph.starGraph` attaining `2 * n` and `n + m - 1` (and `2 * n + (m - 2)` when `m = 2`
  or `n = 1`).
- `PaperLib.SimpleGraph.completeBipartiteGraph_cross_adj_pair_sum_eq` and
  `PaperLib.SimpleGraph.completeBipartiteGraph_cross_adj_sum_eq_add_sub_one`: sharpness
  constructions on `completeBipartiteGraph (Fin k) (Fin k)` attaining `2 * k` at `|I| = 2` and
  `n + k - 1` for all `n ≥ 1` (and `n + 2 * k - 2` when `k = 1`).

## References

- J. A. Bondy and U. S. R. Murty, *Graph Theory*, Graduate Texts in Mathematics, vol. 244,
  Springer, London, 2008. DOI: `10.1007/978-1-84628-970-5`.
- R. Diestel, *Graph Theory*, 5th ed., Graduate Texts in Mathematics, vol. 173, Springer,
  Berlin, 2017. DOI: `10.1007/978-3-662-53622-3`.
-/

public section

open Finset SimpleGraph

namespace PaperLib.SimpleGraph

/-! ### 1. Cross-Adjacency Containment and Independent-Subset Bounds -/

section Containment

private lemma not_adj_of_cliqueFree_three {V : Type*} {G : SimpleGraph V} (hG : G.CliqueFree 3)
    {a b c : V} (hab : G.Adj a b) (hac : G.Adj a c) (hbc : G.Adj b c) : False := by
  classical
  have hne_ab : a ≠ b := G.ne_of_adj hab
  have hne_ac : a ≠ c := G.ne_of_adj hac
  have hne_bc : b ≠ c := G.ne_of_adj hbc
  have hclique : G.IsNClique 3 ({a, b, c} : Finset V) := by
    rw [isNClique_iff]
    refine ⟨?_, ?_⟩
    · intro x hx y hy hxy
      simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
      · exact absurd rfl hxy
      · exact hab
      · exact hac
      · exact hab.symm
      · exact absurd rfl hxy
      · exact hbc
      · exact hac.symm
      · exact hbc.symm
      · exact absurd rfl hxy
    · rw [card_insert_of_notMem, card_insert_of_notMem, card_singleton]
      · simp only [mem_singleton]
        exact hne_bc
      · simp only [mem_insert, mem_singleton, not_or]
        exact ⟨hne_ab, hne_ac⟩
  exact hG {a, b, c} hclique

/-- In a triangle-free graph `G`, if `A` contains two adjacent vertices `a` and `b`, and every
cross-pair `x ∈ A`, `y ∈ B` satisfies `x = y ∨ G.Adj x y`, then `B ⊆ {a, b}`. -/
theorem subset_pair_of_cliqueFree_three_of_adj_cross {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} (hG : G.CliqueFree 3) {A B : Finset V} {a b : V}
    (ha : a ∈ A) (hb : b ∈ A) (hab : G.Adj a b)
    (hcross : ∀ x ∈ A, ∀ y ∈ B, x = y ∨ G.Adj x y) :
    B ⊆ {a, b} := by
  intro y hy
  simp only [mem_insert, mem_singleton]
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨hya, hyb⟩
  have hay : G.Adj a y := (hcross a ha y hy).resolve_left hya.symm
  have hby : G.Adj b y := (hcross b hb y hy).resolve_left hyb.symm
  exact not_adj_of_cliqueFree_three hG hab hay hby

/-- If `a` and `b` are adjacent in `G` and `S ⊆ {a, b}` is an independent set of `G`, then
`S.card ≤ 1`. -/
theorem card_le_one_of_isIndepSet_of_subset_pair_adj {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {a b : V} (hab : G.Adj a b) {S : Finset V}
    (hS : G.IsIndepSet (S : Set V)) (hsub : S ⊆ {a, b}) :
    S.card ≤ 1 := by
  by_contra hlt
  have htwo : 1 < S.card := by omega
  obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.mp htwo
  have hx' : x = a ∨ x = b := by
    have := hsub hx
    simpa only [mem_insert, mem_singleton] using this
  have hy' : y = a ∨ y = b := by
    have := hsub hy
    simpa only [mem_insert, mem_singleton] using this
  have hadj : G.Adj x y := by
    rcases hx' with rfl | rfl <;> rcases hy' with rfl | rfl
    · exact absurd rfl hxy
    · exact hab
    · exact hab.symm
    · exact absurd rfl hxy
  exact hS hx hy hxy hadj

end Containment

/-! ### 2. Sum Bounds for Cross-Adjacent Families -/

section SumBounds

private lemma exists_adj_of_not_isIndepSet {V : Type*} {G : SimpleGraph V} {S : Finset V}
    (h : ¬ G.IsIndepSet (S : Set V)) : ∃ a ∈ S, ∃ b ∈ S, G.Adj a b := by
  rw [isIndepSet_iff] at h
  unfold Set.Pairwise at h
  push Not at h
  obtain ⟨a, ha, b, hb, _, hab⟩ := h
  exact ⟨a, ha, b, hb, hab⟩

private lemma exists_mem_ne_of_one_lt_card {α : Type*} {s : Finset α}
    (hs : 1 < s.card) (z : α) : ∃ x ∈ s, x ≠ z := by
  obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.mp hs
  by_cases hxz : x = z
  · exact ⟨y, hy, fun hyz ↦ hxy (hxz.trans hyz.symm)⟩
  · exact ⟨x, hx, hxz⟩

/-- **Sharp non-independent regime sum bound**: in a triangle-free graph `G`, if a cross-adjacent
family `B : ι → Finset V` indexed by `I` satisfies `(B i).card ≤ m` for all `i ∈ I` and at least
one `B i₀` is not independent, then `∑ i ∈ I, (B i).card ≤ max (2 * I.card) (I.card + m - 1)`. -/
theorem sum_card_le_max_of_cliqueFree_three_of_exists_not_isIndepSet
    {V ι : Type*} {G : SimpleGraph V} (hG : G.CliqueFree 3)
    {I : Finset ι} {B : ι → Finset V} {m : ℕ}
    (hcross : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ∀ x ∈ B i, ∀ y ∈ B j, x = y ∨ G.Adj x y)
    (hcard : ∀ i ∈ I, (B i).card ≤ m)
    (hnot : ∃ i ∈ I, ¬ G.IsIndepSet (B i : Set V)) :
    ∑ i ∈ I, (B i).card ≤ max (2 * I.card) (I.card + m - 1) := by
  classical
  obtain ⟨i₀, hi₀, hnot₀⟩ := hnot
  obtain ⟨a, ha, b, hb, hab⟩ := exists_adj_of_not_isIndepSet hnot₀
  have hsub_other : ∀ j ∈ I.erase i₀, B j ⊆ {a, b} := by
    intro j hj
    have hjI : j ∈ I := mem_of_mem_erase hj
    have hne : i₀ ≠ j := (ne_of_mem_erase hj).symm
    exact subset_pair_of_cliqueFree_three_of_adj_cross hG ha hb hab (hcross i₀ hi₀ j hjI hne)
  by_cases hle2 : (B i₀).card ≤ 2
  · have hall : ∀ i ∈ I, (B i).card ≤ 2 := by
      intro i hi
      by_cases hi_eq : i = i₀
      · simpa only [hi_eq] using hle2
      · have hsub : B i ⊆ {a, b} := hsub_other i (mem_erase.mpr ⟨hi_eq, hi⟩)
        exact (card_le_card hsub).trans card_le_two
    have hsum : ∑ i ∈ I, (B i).card ≤ ∑ _i ∈ I, 2 := sum_le_sum hall
    rw [sum_const, smul_eq_mul, mul_comm] at hsum
    exact hsum.trans (le_max_left _ _)
  · have hge3 : 3 ≤ (B i₀).card := by omega
    have hother_le1 : ∀ j ∈ I.erase i₀, (B j).card ≤ 1 := by
      intro j hj
      have hsub : B j ⊆ {a, b} := hsub_other j hj
      by_contra hgt1
      have hge2 : 2 ≤ (B j).card := by omega
      have hcard_pair : ({a, b} : Finset V).card = 2 := card_pair (G.ne_of_adj hab)
      have heq_pair : B j = {a, b} :=
        eq_of_subset_of_card_le hsub (by rw [hcard_pair]; exact hge2)
      have haj : a ∈ B j := by rw [heq_pair]; simp only [mem_insert, mem_singleton, true_or]
      have hbj : b ∈ B j := by rw [heq_pair]; simp only [mem_insert, mem_singleton, or_true]
      have hjI : j ∈ I := mem_of_mem_erase hj
      have hne : j ≠ i₀ := ne_of_mem_erase hj
      have hsub₀ : B i₀ ⊆ {a, b} :=
        subset_pair_of_cliqueFree_three_of_adj_cross hG haj hbj hab (hcross j hjI i₀ hi₀ hne)
      have hle2' : (B i₀).card ≤ 2 := (card_le_card hsub₀).trans card_le_two
      omega
    have hsplit : ∑ i ∈ I, (B i).card = (B i₀).card + ∑ j ∈ I.erase i₀, (B j).card :=
      (add_sum_erase I (fun i ↦ (B i).card) hi₀).symm
    have hsum_rest : ∑ j ∈ I.erase i₀, (B j).card ≤ (I.erase i₀).card := by
      calc ∑ j ∈ I.erase i₀, (B j).card
          ≤ ∑ _j ∈ I.erase i₀, 1 := sum_le_sum hother_le1
        _ = (I.erase i₀).card := by rw [sum_const, smul_eq_mul, mul_one]
    have hcard_erase : (I.erase i₀).card = I.card - 1 := card_erase_of_mem hi₀
    have hIpos : 1 ≤ I.card := card_pos.mpr ⟨i₀, hi₀⟩
    have hm₀ : (B i₀).card ≤ m := hcard i₀ hi₀
    have hbound : ∑ i ∈ I, (B i).card ≤ I.card + m - 1 := by omega
    exact hbound.trans (le_max_right _ _)

/-- **Non-independent regime sum bound**: in a triangle-free graph `G`, if a cross-adjacent
family `B : ι → Finset V` indexed by `I` satisfies `(B i).card ≤ m` for all `i ∈ I` and at least
one `B i` is not independent, then `∑ i ∈ I, (B i).card ≤ 2 * I.card + (m - 2)`. -/
theorem sum_card_le_of_cliqueFree_three_cross_adj_of_exists_not_isIndepSet
    {V ι : Type*} {G : SimpleGraph V} (hG : G.CliqueFree 3)
    {I : Finset ι} {B : ι → Finset V} {m : ℕ}
    (hcross : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ∀ x ∈ B i, ∀ y ∈ B j, x = y ∨ G.Adj x y)
    (hcard : ∀ i ∈ I, (B i).card ≤ m)
    (hnot : ∃ i ∈ I, ¬ G.IsIndepSet (B i : Set V)) :
    ∑ i ∈ I, (B i).card ≤ 2 * I.card + (m - 2) := by
  classical
  have hmax := sum_card_le_max_of_cliqueFree_three_of_exists_not_isIndepSet
    hG hcross hcard hnot
  obtain ⟨i₀, hi₀, hnot₀⟩ := hnot
  obtain ⟨a, ha, b, hb, hab⟩ := exists_adj_of_not_isIndepSet hnot₀
  have hpair : ({a, b} : Finset V) ⊆ B i₀ := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have h2le : 2 ≤ (B i₀).card := by
    rw [← card_pair (G.ne_of_adj hab)]
    exact card_le_card hpair
  have hm2 : 2 ≤ m := h2le.trans (hcard i₀ hi₀)
  have hIpos : 1 ≤ I.card := card_pos.mpr ⟨i₀, hi₀⟩
  omega

/-- **Sharp all-independent regime sum bound for `3 ≤ I.card`**: in a triangle-free graph `G`,
if `3 ≤ I.card` and a cross-adjacent family `B : ι → Finset V` consists of nonempty independent
sets with `(B i).card ≤ k` for all `i ∈ I`, then `∑ i ∈ I, (B i).card ≤ I.card + k - 1`. -/
theorem sum_card_le_add_sub_one_of_cliqueFree_three_of_isIndepSet
    {V ι : Type*} {G : SimpleGraph V} (hG : G.CliqueFree 3)
    {I : Finset ι} {B : ι → Finset V} {k : ℕ} (hI : 3 ≤ I.card)
    (hne : ∀ i ∈ I, (B i).Nonempty)
    (hcross : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ∀ x ∈ B i, ∀ y ∈ B j, x = y ∨ G.Adj x y)
    (hindep : ∀ i ∈ I, G.IsIndepSet (B i : Set V))
    (hcard : ∀ i ∈ I, (B i).card ≤ k) :
    ∑ i ∈ I, (B i).card ≤ I.card + k - 1 := by
  classical
  have hat_most_one : ∀ i₁ ∈ I, ∀ i₂ ∈ I, i₁ ≠ i₂ → 2 ≤ (B i₁).card → 2 ≤ (B i₂).card → False := by
    intro i₁ hi₁ i₂ hi₂ hne₁₂ hcard₁ hcard₂
    have hi₂_er : i₂ ∈ I.erase i₁ := mem_erase.mpr ⟨hne₁₂.symm, hi₂⟩
    have hcard_er : ((I.erase i₁).erase i₂).card = I.card - 2 := by
      rw [card_erase_of_mem hi₂_er, card_erase_of_mem hi₁]
      omega
    have hpos_er : 0 < ((I.erase i₁).erase i₂).card := by omega
    obtain ⟨j, hj⟩ := card_pos.mp hpos_er
    have hj_ne₂ : j ≠ i₂ := ne_of_mem_erase hj
    have hj_er₁ : j ∈ I.erase i₁ := mem_of_mem_erase hj
    have hj_ne₁ : j ≠ i₁ := ne_of_mem_erase hj_er₁
    have hjI : j ∈ I := mem_of_mem_erase hj_er₁
    obtain ⟨z, hz⟩ := hne j hjI
    have hz_not₁ : z ∉ B i₁ := by
      intro hz₁
      obtain ⟨u, hu, huz⟩ := exists_mem_ne_of_one_lt_card (by omega : 1 < (B i₁).card) z
      have hadj : G.Adj u z := (hcross i₁ hi₁ j hjI hj_ne₁.symm u hu z hz).resolve_left huz
      exact hindep i₁ hi₁ hu hz₁ huz hadj
    have hz_not₂ : z ∉ B i₂ := by
      intro hz₂
      obtain ⟨v, hv, hvz⟩ := exists_mem_ne_of_one_lt_card (by omega : 1 < (B i₂).card) z
      have hadj : G.Adj v z := (hcross i₂ hi₂ j hjI hj_ne₂.symm v hv z hz).resolve_left hvz
      exact hindep i₂ hi₂ hv hz₂ hvz hadj
    obtain ⟨v₀, hv₀⟩ := hne i₂ hi₂
    have hsub₁ : B i₁ ⊆ {v₀} := by
      intro u hu
      simp only [mem_singleton]
      have huz : u ≠ z := fun h ↦ hz_not₁ (h ▸ hu)
      have hv₀z : v₀ ≠ z := fun h ↦ hz_not₂ (h ▸ hv₀)
      have hadj_uz : G.Adj u z := (hcross i₁ hi₁ j hjI hj_ne₁.symm u hu z hz).resolve_left huz
      have hadj_vz : G.Adj v₀ z := (hcross i₂ hi₂ j hjI hj_ne₂.symm v₀ hv₀ z hz).resolve_left hv₀z
      rcases hcross i₁ hi₁ i₂ hi₂ hne₁₂ u hu v₀ hv₀ with rfl | hadj_uv
      · rfl
      · exact (not_adj_of_cliqueFree_three hG hadj_uv hadj_uz hadj_vz).elim
    have hle1 : (B i₁).card ≤ 1 := (card_le_card hsub₁).trans (by rw [card_singleton])
    omega
  obtain ⟨i_any, hi_any⟩ := card_pos.mp (by omega : 0 < I.card)
  have hk1 : 1 ≤ k := (card_pos.mpr (hne i_any hi_any)).trans_le (hcard i_any hi_any)
  by_cases hex : ∃ i₀ ∈ I, 2 ≤ (B i₀).card
  · obtain ⟨i₀, hi₀, hcard₀⟩ := hex
    have hother_le1 : ∀ j ∈ I.erase i₀, (B j).card ≤ 1 := by
      intro j hj
      by_contra hgt1
      exact hat_most_one i₀ hi₀ j (mem_of_mem_erase hj) (ne_of_mem_erase hj).symm
        hcard₀ (by omega)
    have hsplit : ∑ i ∈ I, (B i).card = (B i₀).card + ∑ j ∈ I.erase i₀, (B j).card :=
      (add_sum_erase I (fun i ↦ (B i).card) hi₀).symm
    have hsum_rest : ∑ j ∈ I.erase i₀, (B j).card ≤ (I.erase i₀).card := by
      calc ∑ j ∈ I.erase i₀, (B j).card
          ≤ ∑ _j ∈ I.erase i₀, 1 := sum_le_sum hother_le1
        _ = (I.erase i₀).card := by rw [sum_const, smul_eq_mul, mul_one]
    have hcard_erase : (I.erase i₀).card = I.card - 1 := card_erase_of_mem hi₀
    have hk₀ : (B i₀).card ≤ k := hcard i₀ hi₀
    omega
  · push Not at hex
    have hall : ∀ i ∈ I, (B i).card ≤ 1 := fun i hi ↦ Nat.lt_succ_iff.mp (hex i hi)
    have hsum : ∑ i ∈ I, (B i).card ≤ I.card := by
      calc ∑ i ∈ I, (B i).card
          ≤ ∑ _i ∈ I, 1 := sum_le_sum hall
        _ = I.card := by rw [sum_const, smul_eq_mul, mul_one]
    omega

/-- **All-independent regime sum bound**: in a triangle-free graph `G`, if a cross-adjacent
family `B : ι → Finset V` indexed by `I` consists of nonempty independent sets with
`(B i).card ≤ k` for all `i ∈ I`, then `∑ i ∈ I, (B i).card ≤ I.card + 2 * k - 2`. -/
theorem sum_card_le_of_cliqueFree_three_cross_adj_of_isIndepSet
    {V ι : Type*} {G : SimpleGraph V} (hG : G.CliqueFree 3)
    {I : Finset ι} {B : ι → Finset V} {k : ℕ}
    (hne : ∀ i ∈ I, (B i).Nonempty)
    (hcross : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ∀ x ∈ B i, ∀ y ∈ B j, x = y ∨ G.Adj x y)
    (hindep : ∀ i ∈ I, G.IsIndepSet (B i : Set V))
    (hcard : ∀ i ∈ I, (B i).card ≤ k) :
    ∑ i ∈ I, (B i).card ≤ I.card + 2 * k - 2 := by
  by_cases hI3 : 3 ≤ I.card
  · obtain ⟨i₀, hi₀⟩ := card_pos.mp (by omega : 0 < I.card)
    have hk1 : 1 ≤ k := (card_pos.mpr (hne i₀ hi₀)).trans_le (hcard i₀ hi₀)
    have hsharp := sum_card_le_add_sub_one_of_cliqueFree_three_of_isIndepSet
      hG hI3 hne hcross hindep hcard
    omega
  · rcases eq_empty_or_nonempty I with rfl | ⟨i₀, hi₀⟩
    · simp only [sum_empty, Nat.zero_le]
    · have hk1 : 1 ≤ k := (card_pos.mpr (hne i₀ hi₀)).trans_le (hcard i₀ hi₀)
      have hIpos : 1 ≤ I.card := card_pos.mpr ⟨i₀, hi₀⟩
      have hsum : ∑ i ∈ I, (B i).card ≤ I.card * k := by
        calc ∑ i ∈ I, (B i).card
            ≤ ∑ _i ∈ I, k := sum_le_sum hcard
          _ = I.card * k := by rw [sum_const, smul_eq_mul]
      have hI_cases : I.card = 1 ∨ I.card = 2 := by omega
      rcases hI_cases with h1 | h2
      · rw [h1] at hsum ⊢
        omega
      · rw [h2] at hsum ⊢
        omega

/-- **Combined two-branch triangle-free cross-adjacent sum bound**: if `G` is triangle-free and a
cross-adjacent family `B : ι → Finset V` of nonempty subsets satisfies `(B i).card ≤ m` for all
`i ∈ I` and `(B i).card ≤ k` whenever `B i` is independent, then
`∑ i ∈ I, (B i).card ≤ max (2 * I.card + (m - 2)) (I.card + 2 * k - 2)`. -/
theorem sum_card_le_max_of_cliqueFree_three_cross_adj
    {V ι : Type*} {G : SimpleGraph V} (hG : G.CliqueFree 3)
    {I : Finset ι} {B : ι → Finset V} {m k : ℕ}
    (hne : ∀ i ∈ I, (B i).Nonempty)
    (hcross : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ∀ x ∈ B i, ∀ y ∈ B j, x = y ∨ G.Adj x y)
    (hcard : ∀ i ∈ I, (B i).card ≤ m)
    (hindep : ∀ i ∈ I, G.IsIndepSet (B i : Set V) → (B i).card ≤ k) :
    ∑ i ∈ I, (B i).card ≤ max (2 * I.card + (m - 2)) (I.card + 2 * k - 2) := by
  by_cases hnot : ∃ i ∈ I, ¬ G.IsIndepSet (B i : Set V)
  · exact (sum_card_le_of_cliqueFree_three_cross_adj_of_exists_not_isIndepSet
      hG hcross hcard hnot).trans (le_max_left _ _)
  · push Not at hnot
    have hk : ∀ i ∈ I, (B i).card ≤ k := fun i hi ↦ hindep i hi (hnot i hi)
    exact (sum_card_le_of_cliqueFree_three_cross_adj_of_isIndepSet
      hG hne hcross hnot hk).trans (le_max_right _ _)

/-- **Symmetric three-branch triangle-free cross-adjacent sum bound**: under the hypotheses of
`sum_card_le_max_of_cliqueFree_three_cross_adj`,
`∑ i ∈ I, (B i).card ≤ max (2 * I.card + (m - 2)) (max (2 * I.card + (k - 2)) (I.card + 2 * k - 2))`
holds for all `m k : ℕ`. -/
theorem sum_card_le_of_cliqueFree_three_cross_adj
    {V ι : Type*} {G : SimpleGraph V} (hG : G.CliqueFree 3)
    {I : Finset ι} {B : ι → Finset V} {m k : ℕ}
    (hne : ∀ i ∈ I, (B i).Nonempty)
    (hcross : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ∀ x ∈ B i, ∀ y ∈ B j, x = y ∨ G.Adj x y)
    (hcard : ∀ i ∈ I, (B i).card ≤ m)
    (hindep : ∀ i ∈ I, G.IsIndepSet (B i : Set V) → (B i).card ≤ k) :
    ∑ i ∈ I, (B i).card ≤
      max (2 * I.card + (m - 2)) (max (2 * I.card + (k - 2)) (I.card + 2 * k - 2)) := by
  have h := sum_card_le_max_of_cliqueFree_three_cross_adj hG hne hcross hcard hindep
  exact h.trans (max_le_max_left _ (le_max_right _ _))

end SumBounds

/-! ### 3. Sharpness Constructions on Stars and Complete Bipartite Graphs -/

section Sharpness

private lemma cliqueFree_completeBipartiteGraph_three (α β : Type*) :
    (completeBipartiteGraph α β).CliqueFree 3 := by
  classical
  intro t ht
  rw [isNClique_iff] at ht
  obtain ⟨hclique, hcard⟩ := ht
  obtain ⟨x, y, z, hxy, hxz, hyz, ht_eq⟩ := card_eq_three.mp hcard
  have hx : x ∈ t := by rw [ht_eq]; simp only [mem_insert, true_or]
  have hy : y ∈ t := by rw [ht_eq]; simp only [mem_insert, true_or, or_true]
  have hz : z ∈ t := by rw [ht_eq]; simp only [mem_insert, mem_singleton, or_true]
  have hadj_xy := hclique hx hy hxy
  have hadj_xz := hclique hx hz hxz
  have hadj_yz := hclique hy hz hyz
  simp only [completeBipartiteGraph_adj] at hadj_xy hadj_xz hadj_yz
  cases x <;> cases y <;> cases z <;> simp_all

/-- **Sharpness in the non-independent regime (edge-pair branch `2 * n`)**: for every `m ≥ 2`,
`n : ℕ`, and center `c : Fin m`, the star graph `starGraph c` is triangle-free and admits a
pairwise cross-adjacent family `B : Fin n → Finset (Fin m)` of nonempty non-independent subsets
of size at most `m` with `∑ i : Fin n, (B i).card = 2 * n`. When `m = 2`, this equals
`2 * n + (m - 2)`. -/
theorem starGraph_cross_adj_sum_eq_two_mul {m n : ℕ} (hm : 2 ≤ m) (c : Fin m) :
    (starGraph c).CliqueFree 3 ∧
      ∃ B : Fin n → Finset (Fin m),
        (∀ i : Fin n, (B i).Nonempty) ∧
        (∀ i j : Fin n, i ≠ j → ∀ x ∈ B i, ∀ y ∈ B j, x = y ∨ (starGraph c).Adj x y) ∧
        (∀ i : Fin n, (B i).card ≤ m) ∧
        (∀ i : Fin n, ¬ (starGraph c).IsIndepSet (B i : Set (Fin m))) ∧
        ∑ i : Fin n, (B i).card = 2 * n := by
  refine ⟨cliqueFree_starGraph_three c, ?_⟩
  have h1lt : 1 < (univ : Finset (Fin m)).card := by rw [card_univ, Fintype.card_fin]; omega
  obtain ⟨d, _, hdc⟩ := exists_mem_ne_of_one_lt_card h1lt c
  have hcd : (starGraph c).Adj c d := by
    rw [starGraph_adj]
    exact ⟨hdc.symm, Or.inl rfl⟩
  refine ⟨fun _ ↦ {c, d}, ?_, ?_, ?_, ?_, ?_⟩
  · intro _
    exact ⟨c, by simp only [mem_insert, true_or]⟩
  · intro _ _ _ x hx y hy
    simp only [mem_insert, mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr hcd
    · exact Or.inr hcd.symm
    · exact Or.inl rfl
  · intro _
    rw [card_pair hdc.symm]
    exact hm
  · intro _ hindep
    have hc_mem : c ∈ ({c, d} : Finset (Fin m)) := by simp only [mem_insert, true_or]
    have hd_mem : d ∈ ({c, d} : Finset (Fin m)) := by
      simp only [mem_insert, mem_singleton, or_true]
    exact hindep hc_mem hd_mem hdc.symm hcd
  · simp only [card_pair hdc.symm, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]

/-- **Sharpness in the non-independent regime (star branch `n + m - 1`)**: for every `m ≥ 2`,
`n ≥ 1`, and center `c : Fin m`, the star graph `starGraph c` is triangle-free and admits a
pairwise cross-adjacent family `B : Fin n → Finset (Fin m)` of nonempty subsets of size at most
`m` containing a non-independent set with `∑ i : Fin n, (B i).card = n + m - 1`. When `n = 1`,
this equals `2 * n + (m - 2)`, and together with `starGraph_cross_adj_sum_eq_two_mul` it attains
`max (2 * n) (n + m - 1)` for all `m ≥ 2` and `n ≥ 1`. -/
theorem starGraph_cross_adj_sum_eq_add_sub_one {m n : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n) (c : Fin m) :
    (starGraph c).CliqueFree 3 ∧
      ∃ B : Fin n → Finset (Fin m),
        (∀ i : Fin n, (B i).Nonempty) ∧
        (∀ i j : Fin n, i ≠ j → ∀ x ∈ B i, ∀ y ∈ B j, x = y ∨ (starGraph c).Adj x y) ∧
        (∀ i : Fin n, (B i).card ≤ m) ∧
        (∃ i : Fin n, ¬ (starGraph c).IsIndepSet (B i : Set (Fin m))) ∧
        ∑ i : Fin n, (B i).card = n + m - 1 := by
  refine ⟨cliqueFree_starGraph_three c, ?_⟩
  let i₀ : Fin n := ⟨0, hn⟩
  let B : Fin n → Finset (Fin m) := fun i ↦ if i = i₀ then univ else {c}
  refine ⟨B, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    by_cases hi : i = i₀
    · simp only [B, ite_true, hi]
      exact ⟨c, mem_univ c⟩
    · simp only [B, ite_false, hi]
      exact ⟨c, mem_singleton_self c⟩
  · intro i j hij x hx y hy
    by_cases hj : j = i₀
    · have hi : i ≠ i₀ := by rwa [hj] at hij
      simp only [B, hi, ite_false, mem_singleton] at hx
      rw [hx]
      by_cases hcy : c = y
      · exact Or.inl hcy
      · exact Or.inr (starGraph_adj.mpr ⟨hcy, Or.inl rfl⟩)
    · simp only [B, hj, ite_false, mem_singleton] at hy
      rw [hy]
      by_cases hxc : x = c
      · exact Or.inl hxc
      · exact Or.inr (starGraph_adj.mpr ⟨hxc, Or.inr rfl⟩)
  · intro i
    by_cases hi : i = i₀
    · simp only [B, hi, ite_true, card_univ, Fintype.card_fin, le_refl]
    · simp only [B, hi, ite_false, card_singleton]
      omega
  · refine ⟨i₀, ?_⟩
    have h1lt : 1 < (univ : Finset (Fin m)).card := by rw [card_univ, Fintype.card_fin]; omega
    obtain ⟨d, _, hdc⟩ := exists_mem_ne_of_one_lt_card h1lt c
    have hcd : (starGraph c).Adj c d := starGraph_adj.mpr ⟨hdc.symm, Or.inl rfl⟩
    intro hindep
    simp only [B, ite_true] at hindep
    exact hindep (mem_univ c) (mem_univ d) hdc.symm hcd
  · have hsplit : ∑ i : Fin n, (B i).card =
        (B i₀).card + ∑ j ∈ univ.erase i₀, (B j).card :=
      (add_sum_erase univ (fun i ↦ (B i).card) (mem_univ i₀)).symm
    have hrest : ∑ j ∈ univ.erase i₀, (B j).card = (univ.erase i₀).card := by
      have hcongr : ∀ j ∈ univ.erase i₀, (B j).card = 1 := by
        intro j hj
        have hne : j ≠ i₀ := ne_of_mem_erase hj
        simp only [B, hne, ite_false, card_singleton]
      rw [sum_congr rfl hcongr, sum_const, smul_eq_mul, mul_one]
    have hB0 : (B i₀).card = m := by
      simp only [B, ite_true, card_univ, Fintype.card_fin]
    have hcard_er : (univ.erase i₀).card = n - 1 := by
      rw [card_erase_of_mem (mem_univ i₀), card_univ, Fintype.card_fin]
    rw [hsplit, hB0, hrest, hcard_er]
    omega

/-- **Sharpness in the all-independent regime (`|I| = 2`)**: for every `k ≥ 1`, the complete
bipartite graph `completeBipartiteGraph (Fin k) (Fin k)` is triangle-free and admits a pairwise
cross-adjacent family `B : Fin 2 → Finset (Fin k ⊕ Fin k)` of nonempty independent sets of size
at most `k` with `∑ i : Fin 2, (B i).card = 2 * k` (attaining `I.card + 2 * k - 2` at
`I.card = 2`). -/
theorem completeBipartiteGraph_cross_adj_pair_sum_eq {k : ℕ} (hk : 1 ≤ k) :
    (completeBipartiteGraph (Fin k) (Fin k)).CliqueFree 3 ∧
      ∃ B : Fin 2 → Finset (Fin k ⊕ Fin k),
        (∀ i : Fin 2, (B i).Nonempty) ∧
        (∀ i j : Fin 2, i ≠ j → ∀ x ∈ B i, ∀ y ∈ B j,
          x = y ∨ (completeBipartiteGraph (Fin k) (Fin k)).Adj x y) ∧
        (∀ i : Fin 2, (completeBipartiteGraph (Fin k) (Fin k)).IsIndepSet
          (B i : Set (Fin k ⊕ Fin k))) ∧
        (∀ i : Fin 2, (B i).card ≤ k) ∧
        ∑ i : Fin 2, (B i).card = 2 * k := by
  refine ⟨cliqueFree_completeBipartiteGraph_three (Fin k) (Fin k), ?_⟩
  let L : Finset (Fin k ⊕ Fin k) := univ.map ⟨Sum.inl, Sum.inl_injective⟩
  let R : Finset (Fin k ⊕ Fin k) := univ.map ⟨Sum.inr, Sum.inr_injective⟩
  let B : Fin 2 → Finset (Fin k ⊕ Fin k) := fun i ↦ if i = 0 then L else R
  let z₀ : Fin k := ⟨0, hk⟩
  refine ⟨B, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    by_cases hi : i = 0
    · simp only [B, hi, ite_true]
      exact ⟨Sum.inl z₀, mem_map.mpr ⟨z₀, mem_univ z₀, rfl⟩⟩
    · simp only [B, hi, ite_false]
      exact ⟨Sum.inr z₀, mem_map.mpr ⟨z₀, mem_univ z₀, rfl⟩⟩
  · intro i j hij x hx y hy
    by_cases hi : i = 0
    · have hj : j ≠ 0 := by rwa [hi, ne_comm] at hij
      simp only [B, hi, hj, ite_true, ite_false] at hx hy
      obtain ⟨a, _, rfl⟩ := mem_map.mp hx
      obtain ⟨b, _, rfl⟩ := mem_map.mp hy
      exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · have hj : j = 0 := by
        apply Fin.ext
        have hi_ne : i.val ≠ 0 := fun h ↦ hi (Fin.ext h)
        have hij_val : i.val ≠ j.val := fun h ↦ hij (Fin.ext h)
        omega
      simp only [B, hi, hj, ite_true, ite_false] at hx hy
      obtain ⟨a, _, rfl⟩ := mem_map.mp hx
      obtain ⟨b, _, rfl⟩ := mem_map.mp hy
      exact Or.inr (Or.inr ⟨rfl, rfl⟩)
  · intro i x hx y hy _ hadj
    by_cases hi : i = 0
    · simp only [B, hi, ite_true, mem_coe] at hx hy
      obtain ⟨a, _, rfl⟩ := mem_map.mp hx
      obtain ⟨b, _, rfl⟩ := mem_map.mp hy
      simp only [Function.Embedding.coeFn_mk, completeBipartiteGraph_adj, Sum.isLeft_inl,
        Sum.isRight_inl, Bool.false_eq_true, and_false, false_and, or_self] at hadj
    · simp only [B, hi, ite_false, mem_coe] at hx hy
      obtain ⟨a, _, rfl⟩ := mem_map.mp hx
      obtain ⟨b, _, rfl⟩ := mem_map.mp hy
      simp only [Function.Embedding.coeFn_mk, completeBipartiteGraph_adj, Sum.isLeft_inr,
        Sum.isRight_inr, Bool.false_eq_true, and_false, false_and, or_self] at hadj
  · intro i
    by_cases hi : i = 0
    · simp only [B, L, hi, ite_true, card_map, card_univ, Fintype.card_fin, le_refl]
    · simp only [B, R, hi, ite_false, card_map, card_univ, Fintype.card_fin, le_refl]
  · rw [Fin.sum_univ_two]
    simp only [B, L, R, ite_true, one_ne_zero, ite_false, card_map, card_univ, Fintype.card_fin]
    omega

/-- **Sharpness in the all-independent regime (general `n ≥ 1`, attaining `n + k - 1`)**: for
every `k ≥ 1` and `n ≥ 1`, `completeBipartiteGraph (Fin k) (Fin k)` is triangle-free and admits a
pairwise cross-adjacent family `B : Fin n → Finset (Fin k ⊕ Fin k)` of nonempty independent sets
of size at most `k` with `∑ i : Fin n, (B i).card = n + k - 1`. For `n ≥ 3`, this attains the
sharp bound of `sum_card_le_add_sub_one_of_cliqueFree_three_of_isIndepSet`, and for `k = 1` it
attains `n + 2 * k - 2`. -/
theorem completeBipartiteGraph_cross_adj_sum_eq_add_sub_one {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) :
    (completeBipartiteGraph (Fin k) (Fin k)).CliqueFree 3 ∧
      ∃ B : Fin n → Finset (Fin k ⊕ Fin k),
        (∀ i : Fin n, (B i).Nonempty) ∧
        (∀ i j : Fin n, i ≠ j → ∀ x ∈ B i, ∀ y ∈ B j,
          x = y ∨ (completeBipartiteGraph (Fin k) (Fin k)).Adj x y) ∧
        (∀ i : Fin n, (completeBipartiteGraph (Fin k) (Fin k)).IsIndepSet
          (B i : Set (Fin k ⊕ Fin k))) ∧
        (∀ i : Fin n, (B i).card ≤ k) ∧
        ∑ i : Fin n, (B i).card = n + k - 1 := by
  refine ⟨cliqueFree_completeBipartiteGraph_three (Fin k) (Fin k), ?_⟩
  let i₀ : Fin n := ⟨0, hn⟩
  let z₀ : Fin k := ⟨0, hk⟩
  let L : Finset (Fin k ⊕ Fin k) := univ.map ⟨Sum.inl, Sum.inl_injective⟩
  let B : Fin n → Finset (Fin k ⊕ Fin k) := fun i ↦ if i = i₀ then L else {Sum.inr z₀}
  refine ⟨B, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    by_cases hi : i = i₀
    · simp only [B, hi, ite_true]
      exact ⟨Sum.inl z₀, mem_map.mpr ⟨z₀, mem_univ z₀, rfl⟩⟩
    · simp only [B, hi, ite_false]
      exact ⟨Sum.inr z₀, mem_singleton_self _⟩
  · intro i j hij x hx y hy
    by_cases hi : i = i₀
    · by_cases hj : j = i₀
      · exact absurd (hi.trans hj.symm) hij
      · simp only [B, hi, hj, ite_true, ite_false, mem_singleton] at hx hy
        obtain ⟨a, _, rfl⟩ := mem_map.mp hx
        rw [hy]
        exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · by_cases hj : j = i₀
      · simp only [B, hi, hj, ite_true, ite_false, mem_singleton] at hx hy
        rw [hx]
        obtain ⟨b, _, rfl⟩ := mem_map.mp hy
        exact Or.inr (Or.inr ⟨rfl, rfl⟩)
      · simp only [B, hi, hj, ite_false, mem_singleton] at hx hy
        exact Or.inl (hx.trans hy.symm)
  · intro i x hx y hy hxy hadj
    by_cases hi : i = i₀
    · simp only [B, hi, ite_true, mem_coe] at hx hy
      obtain ⟨a, _, rfl⟩ := mem_map.mp hx
      obtain ⟨b, _, rfl⟩ := mem_map.mp hy
      simp only [Function.Embedding.coeFn_mk, completeBipartiteGraph_adj, Sum.isLeft_inl,
        Sum.isRight_inl, Bool.false_eq_true, and_false, false_and, or_self] at hadj
    · simp only [B, hi, ite_false, mem_coe, mem_singleton] at hx hy
      exact hxy (hx.trans hy.symm)
  · intro i
    by_cases hi : i = i₀
    · simp only [B, L, hi, ite_true, card_map, card_univ, Fintype.card_fin, le_refl]
    · simp only [B, hi, ite_false, card_singleton]
      exact hk
  · have hsplit : ∑ i : Fin n, (B i).card =
        (B i₀).card + ∑ j ∈ univ.erase i₀, (B j).card :=
      (add_sum_erase univ (fun i ↦ (B i).card) (mem_univ i₀)).symm
    have hrest : ∑ j ∈ univ.erase i₀, (B j).card = (univ.erase i₀).card := by
      have hcongr : ∀ j ∈ univ.erase i₀, (B j).card = 1 := by
        intro j hj
        have hne : j ≠ i₀ := ne_of_mem_erase hj
        simp only [B, hne, ite_false, card_singleton]
      rw [sum_congr rfl hcongr, sum_const, smul_eq_mul, mul_one]
    have hB0 : (B i₀).card = k := by
      simp only [B, L, ite_true, card_map, card_univ, Fintype.card_fin]
    have hcard_er : (univ.erase i₀).card = n - 1 := by
      rw [card_erase_of_mem (mem_univ i₀), card_univ, Fintype.card_fin]
    rw [hsplit, hB0, hrest, hcard_er]
    omega

end Sharpness

end PaperLib.SimpleGraph
