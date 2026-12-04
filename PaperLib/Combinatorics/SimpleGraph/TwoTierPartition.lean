module

public import PaperLib.Combinatorics.SimpleGraph.RootedTree
public import Mathlib.Combinatorics.SimpleGraph.Star
public import Mathlib.Order.Partition.Finpartition

import TauCeti.Combinatorics.SimpleGraph.Acyclic

/-!
# Two-Tier Bounded-Degree Tree and Component Partitions

This module develops two-tier connected decompositions of finite trees and finite graphs whose
degrees satisfy both a global maximum bound `C₁` and a stronger threshold `C₂ ≤ C₁` away from at
most `r` exceptional high-degree vertices:

1. **Rooted sector degree-cardinality bound (`SimpleGraph.IsTree.card_sector_le`)**: in any finite
   rooted tree `(T, w)`, if every strict child `c` of a vertex `v` has sector size at most `ℓ - 1`,
   then the sector of `v` has size at most `1 + (T.degree v - 1) * (ℓ - 1)` when `v ≠ w`, and at
   most `1 + T.degree w * (ℓ - 1)` when `v = w`.
2. **Two-tier tree partition (`SimpleGraph.IsTree.exists_finpartition_twoTier`,
   `SimpleGraph.IsTree.exists_indexed_twoTier_partition`)**: every finite tree `T` on at least
   `ℓ ≥ 1` vertices with maximum degree at most `C₁` and at most `r` vertices of degree exceeding
   `C₂` (`1 ≤ C₂ ≤ C₁`) admits a `Finpartition` of `Finset.univ` (as well as an ordered indexed
   family `A : Fin s → Finset V`) into connected induced subgraphs of order in `[ℓ, C₁ * ℓ]`, at
   most `r` of which have order strictly exceeding `C₂ * ℓ`.
3. **Subgraph and component-union companions
   (`SimpleGraph.exists_finpartition_twoTier_of_induce`,
   `SimpleGraph.exists_finpartition_twoTier_of_component_union`)**: extending the tree theorem via
   spanning trees on connected components to arbitrary finite subsets `S : Finset V` whose induced
   connected components have order at least `ℓ`, and in particular to unions of large components of
   a finite simple graph `G`.
4. **Concrete positive and sharpness witnesses**: positive realizations on the 8-vertex spider tree
   `SimpleGraph.twoTierSpiderGraph` (`C₁ = 5, C₂ = 2, ℓ = 2, r = 1`) and `starGraph (0 : Fin 5)`
   (`C₁ = 4, C₂ = 2, ℓ = 2, r = 1`), together with sharpness counterexamples showing that `r` cannot
   be lowered to `0` on either graph, `1 ≤ C₂` cannot be weakened to `C₂ = 0` on `pathGraph 1`,
   and `1 ≤ ℓ` cannot be weakened to `ℓ = 0` on `pathGraph 2`.

## Main declarations

- `SimpleGraph.IsTree.card_sector_le`
- `SimpleGraph.IsTree.exists_finpartition_twoTier`
- `SimpleGraph.IsTree.exists_indexed_twoTier_partition`
- `SimpleGraph.exists_finpartition_twoTier_of_induce`
- `SimpleGraph.exists_finpartition_twoTier_of_component_union`
- `SimpleGraph.twoTierSpiderGraph`, `SimpleGraph.twoTierSpiderGraph_def`,
  `SimpleGraph.twoTierSpiderGraph_adj`, `SimpleGraph.isTree_twoTierSpiderGraph`
- `SimpleGraph.exists_finpartition_twoTier_spider`,
  `SimpleGraph.not_exists_finpartition_twoTier_spider_zero`,
  `SimpleGraph.exists_finpartition_twoTier_starGraph_five`,
  `SimpleGraph.not_exists_finpartition_twoTier_starGraph_five_zero`,
  `SimpleGraph.not_exists_finpartition_twoTier_pathGraph_one_zero`,
  `SimpleGraph.not_exists_finpartition_twoTier_pathGraph_two_ell_zero`

## Proof notes

None.
-/

@[expose] public section

open Finset

namespace SimpleGraph

/-! ### Rooted-Tree Sector and Induced-Subgraph Helpers -/

section Helpers

variable {V : Type*} {T : SimpleGraph V}

private lemma isTree_induce_sector (hT : T.IsTree) (o u : V) :
    (T.induce (hT.sector o u)).IsTree where
  connected := by
    have : Nonempty (hT.sector o u) := ⟨⟨u, hT.self_mem_sector o u⟩⟩
    refine ⟨?_⟩
    have hreach : ∀ v : hT.sector o u,
        (T.induce (hT.sector o u)).Reachable ⟨u, hT.self_mem_sector o u⟩ v := by
      rintro ⟨v, hv⟩
      have hsupp : ∀ w ∈ (hT.uniquePath u v).support, w ∈ hT.sector o u := by
        intro w hw
        have huv : T.dist o u + T.dist u v = T.dist o v :=
          hT.isAncestor_iff_dist_add_dist_eq.mp hv
        have huwv : T.dist u w + T.dist w v = T.dist u v :=
          hT.dist_add_dist_eq_of_mem_uniquePath_support hw
        have htri1 : T.dist o w ≤ T.dist o u + T.dist u w := hT.connected.dist_triangle
        have htri2 : T.dist o v ≤ T.dist o w + T.dist w v := hT.connected.dist_triangle
        exact hT.isAncestor_iff_dist_add_dist_eq.mpr (by omega)
      exact ⟨(hT.uniquePath u v).induce (hT.sector o u) hsupp⟩
    intro v w
    exact (hreach v).symm.trans (hreach w)
  isAcyclic := hT.isAcyclic.induce (hT.sector o u)

private lemma isTree_induce_compl_sector (hT : T.IsTree) {o u : V} (hu : u ≠ o) :
    (T.induce (hT.sector o u)ᶜ).IsTree where
  connected := by
    have ho : o ∈ (hT.sector o u)ᶜ := by
      simp only [Set.mem_compl_iff, IsTree.mem_sector_iff, hT.isAncestor_root_iff]
      exact hu
    have : Nonempty ((hT.sector o u)ᶜ : Set V) := ⟨⟨o, ho⟩⟩
    refine ⟨?_⟩
    have hreach : ∀ v : ((hT.sector o u)ᶜ : Set V),
        (T.induce (hT.sector o u)ᶜ).Reachable ⟨o, ho⟩ v := by
      rintro ⟨v, hv⟩
      have hsupp : ∀ w ∈ (hT.uniquePath o v).support, w ∈ (hT.sector o u)ᶜ := by
        intro w hw hw_sec
        have hwv : hT.IsAncestor o w v := (hT.isAncestor_def o w v).mpr hw
        exact hv (hT.isAncestor_trans hw_sec hwv)
      exact ⟨(hT.uniquePath o v).induce (hT.sector o u)ᶜ hsupp⟩
    intro v w
    exact (hreach v).symm.trans (hreach w)
  isAcyclic := hT.isAcyclic.induce (hT.sector o u)ᶜ

private lemma degree_induce_le {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    (s : Set V) [Fintype s] (v : s) :
    (G.induce s).degree v ≤ G.degree v.1 := by
  classical
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
  refine Finset.card_le_card_of_injOn Subtype.val ?_ ?_
  · intro w hw
    rw [Finset.mem_coe, mem_neighborFinset] at hw ⊢
    exact hw
  · intro _ _ _ _ h
    exact Subtype.ext h

private lemma connected_induce_map_val {G : SimpleGraph V} {s : Set V} {B : Finset s}
    (hB : ((G.induce s).induce (B : Set s)).Connected) :
    (G.induce ((B.map ⟨Subtype.val, Subtype.val_injective⟩ : Finset V) : Set V)).Connected := by
  let e : (B : Set s) ≃ ((B.map ⟨Subtype.val, Subtype.val_injective⟩ : Finset V) : Set V) :=
    { toFun := fun x ↦ ⟨x.1.1, by simp⟩
      invFun := fun y ↦
        have hy : ∃ x ∈ B, x.1 = y.1 := by simpa using y.2
        ⟨Classical.choose hy, (Classical.choose_spec hy).1⟩
      left_inv := fun x ↦ by
        apply Subtype.ext
        apply Subtype.ext
        exact (Classical.choose_spec (show ∃ z ∈ B, z.1 = x.1.1 by exact ⟨x.1, x.2, rfl⟩)).2
      right_inv := fun y ↦
        Subtype.ext (Classical.choose_spec (show ∃ x ∈ B, x.1 = y.1 by simpa using y.2)).2 }
  have iso : (G.induce s).induce (B : Set s) ≃g
      G.induce ((B.map ⟨Subtype.val, Subtype.val_injective⟩ : Finset V) : Set V) :=
    { toEquiv := e
      map_rel_iff' := Iff.rfl }
  exact iso.connected_iff.mp hB

private lemma connected_induce_univ [Fintype V] {G : SimpleGraph V} (hG : G.Connected) :
    (G.induce ((Finset.univ : Finset V) : Set V)).Connected := by
  let e : V ≃ ((Finset.univ : Finset V) : Set V) :=
    { toFun := fun v ↦ ⟨v, by simp⟩
      invFun := fun v ↦ v.1
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ Subtype.ext rfl }
  have iso : G ≃g G.induce ((Finset.univ : Finset V) : Set V) :=
    { toEquiv := e
      map_rel_iff' := Iff.rfl }
  exact iso.connected_iff.mp hG

private lemma exists_finpartition_insert_compl [Fintype V] [DecidableEq V]
    {S : Finset V} (hS : S.Nonempty)
    (P' : Finpartition (Finset.univ : Finset ((S : Set V)ᶜ : Set V))) :
    ∃ P : Finpartition (Finset.univ : Finset V),
      P.parts =
        insert S (P'.parts.image fun B' ↦ B'.map ⟨Subtype.val, Subtype.val_injective⟩) := by
  let lift : Finset ((S : Set V)ᶜ : Set V) → Finset V :=
    fun B' ↦ B'.map ⟨Subtype.val, Subtype.val_injective⟩
  let parts : Finset (Finset V) := insert S (P'.parts.image lift)
  have hparts_sub : ∀ p ∈ parts, p ⊆ Finset.univ := fun _ _ ↦ Finset.subset_univ _
  have hparts_not_empty : ∅ ∉ parts := by
    simp only [parts, Finset.mem_insert, Finset.mem_image, not_or, not_exists, not_and]
    refine ⟨hS.ne_empty.symm, fun B' hB' hmap ↦ ?_⟩
    obtain ⟨x, hx⟩ := P'.nonempty_of_mem_parts hB'
    exact Finset.notMem_empty x.1 (hmap ▸ Finset.mem_map.mpr ⟨x, hx, rfl⟩)
  have hlift_notMem : ∀ B' : Finset ((S : Set V)ᶜ : Set V), ∀ x ∈ lift B', x ∉ S := by
    intro B' x hx hxS
    obtain ⟨y, _, rfl⟩ := Finset.mem_map.mp hx
    exact y.2 hxS
  have hparts_uniq : ∀ v ∈ (Finset.univ : Finset V), ∃! t ∈ parts, v ∈ t := by
    intro v _
    by_cases hv : v ∈ S
    · refine ⟨S, ⟨Finset.mem_insert_self _ _, hv⟩, ?_⟩
      rintro t ⟨ht, hvt⟩
      rcases Finset.mem_insert.mp ht with rfl | ht_img
      · rfl
      · obtain ⟨B', _, rfl⟩ := Finset.mem_image.mp ht_img
        exact (hlift_notMem B' v hvt hv).elim
    · have hvR : v ∈ (S : Set V)ᶜ := hv
      obtain ⟨B', ⟨hB'_mem, hvB'⟩, hB'_uniq⟩ := P'.existsUnique_mem (Finset.mem_univ ⟨v, hvR⟩)
      refine ⟨lift B', ⟨Finset.mem_insert_of_mem (Finset.mem_image_of_mem lift hB'_mem),
        Finset.mem_map.mpr ⟨⟨v, hvR⟩, hvB', rfl⟩⟩, ?_⟩
      rintro t ⟨ht, hvt⟩
      rcases Finset.mem_insert.mp ht with rfl | ht_img
      · exact (hv hvt).elim
      · obtain ⟨B'', hB''_mem, rfl⟩ := Finset.mem_image.mp ht_img
        obtain ⟨y, hyB'', hyv⟩ := Finset.mem_map.mp hvt
        have hy_eq : y = ⟨v, hvR⟩ := Subtype.ext hyv
        rw [hy_eq] at hyB''
        rw [hB'_uniq B'' ⟨hB''_mem, hyB''⟩]
  exact ⟨Finpartition.ofExistsUnique parts hparts_sub hparts_uniq hparts_not_empty, rfl⟩

private lemma lift_finpartition_subtype [DecidableEq V] {C : Finset V}
    (P : Finpartition (Finset.univ : Finset (C : Set V))) :
    ∃ Q : Finpartition C, Q.parts =
      P.parts.image (fun B' ↦ B'.map ⟨Subtype.val, Subtype.val_injective⟩) := by
  let lift : Finset (C : Set V) → Finset V :=
    fun B' ↦ B'.map ⟨Subtype.val, Subtype.val_injective⟩
  let parts : Finset (Finset V) := P.parts.image lift
  have hsub : ∀ p ∈ parts, p ⊆ C := by
    intro p hp x hx
    obtain ⟨B', _, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨y, _, rfl⟩ := Finset.mem_map.mp hx
    exact y.2
  have hnot_empty : ∅ ∉ parts := by
    intro h
    obtain ⟨B', hB', hmap⟩ := Finset.mem_image.mp h
    obtain ⟨x, hx⟩ := P.nonempty_of_mem_parts hB'
    have hx_empty : x.1 ∈ (∅ : Finset V) := by
      rw [← hmap]
      exact Finset.mem_map.mpr ⟨x, hx, rfl⟩
    exact Finset.notMem_empty x.1 hx_empty
  have huniq : ∀ x ∈ C, ∃! t ∈ parts, x ∈ t := by
    intro x hx
    obtain ⟨B', ⟨hB'_mem, hxB'⟩, hB'_uniq⟩ := P.existsUnique_mem (Finset.mem_univ ⟨x, hx⟩)
    refine ⟨lift B', ⟨Finset.mem_image_of_mem lift hB'_mem,
      Finset.mem_map.mpr ⟨⟨x, hx⟩, hxB', rfl⟩⟩, ?_⟩
    rintro t ⟨ht, hxt⟩
    obtain ⟨B'', hB''_mem, rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨y, hyB'', hyx⟩ := Finset.mem_map.mp hxt
    have hy_eq : y = ⟨x, hx⟩ := Subtype.ext hyx
    rw [hy_eq] at hyB''
    rw [hB'_uniq B'' ⟨hB''_mem, hyB''⟩]
  exact ⟨Finpartition.ofExistsUnique parts hsub huniq hnot_empty, rfl⟩

/-- In a finite tree `T` rooted at `w`, if every child `c` of `v` has sector cardinality at most
`m`, then `(hT.sector w v).ncard` is at most `1 + T.degree v * m` when `v = w`, and when `v ≠ w`
we have `1 ≤ T.degree v` and `(hT.sector w v).ncard ≤ 1 + (T.degree v - 1) * m`. -/
theorem IsTree.card_sector_le [Fintype V] [DecidableRel T.Adj]
    (hT : T.IsTree) {w v : V} {m : ℕ}
    (hchild : ∀ c ∈ hT.childrenFinset w v, (hT.sector w c).ncard ≤ m) :
    (v = w → (hT.sector w v).ncard ≤ 1 + T.degree v * m) ∧
      (v ≠ w → 1 ≤ T.degree v ∧ (hT.sector w v).ncard ≤ 1 + (T.degree v - 1) * m) := by
  classical
  let secFin : V → Finset V := fun x ↦ (hT.sector w x).toFinset
  have hncard_eq : ∀ x : V, (secFin x).card = (hT.sector w x).ncard := fun x ↦ by
    rw [← Set.ncard_coe_finset]
    simp [secFin]
  have hsec_eq : secFin v = insert v ((hT.childrenFinset w v).biUnion secFin) := by
    ext x
    simp only [secFin, Set.mem_toFinset, Finset.mem_insert, Finset.mem_biUnion,
      IsTree.mem_childrenFinset_iff]
    rw [hT.sector_eq_insert_biUnion_children w v]
    simp
  have hv_not_biUnion : v ∉ (hT.childrenFinset w v).biUnion secFin := by
    simp only [Finset.mem_biUnion, IsTree.mem_childrenFinset_iff, not_exists, not_and]
    intro c hc hv_in
    exact hT.notMem_sector_of_isChild hc (by simpa [secFin] using hv_in)
  have hdisj : ((hT.childrenFinset w v : Set V)).PairwiseDisjoint secFin := by
    intro c₁ hc₁ c₂ hc₂ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro x hx₁ hx₂
    have h1 : hT.IsChild w v c₁ := (hT.mem_childrenFinset_iff).mp hc₁
    have h2 : hT.IsChild w v c₂ := (hT.mem_childrenFinset_iff).mp hc₂
    exact Set.disjoint_left.mp (hT.disjoint_sector_of_isChild_ne h1 h2 hne)
      (by simpa [secFin] using hx₁) (by simpa [secFin] using hx₂)
  have hcard_sec : (secFin v).card ≤ 1 + (hT.childrenFinset w v).card * m := by
    rw [hsec_eq, Finset.card_insert_of_notMem hv_not_biUnion, Finset.card_biUnion hdisj]
    have hsum : ∑ c ∈ hT.childrenFinset w v, (secFin c).card ≤
        ∑ _c ∈ hT.childrenFinset w v, m := by
      refine Finset.sum_le_sum fun c hc ↦ ?_
      rw [hncard_eq c]
      exact hchild c hc
    rw [Finset.sum_const, smul_eq_mul] at hsum
    omega
  have hsub : hT.childrenFinset w v ⊆ T.neighborFinset v := by
    intro c hc
    rw [mem_neighborFinset]
    exact ((hT.mem_childrenFinset_iff).mp hc).adj
  rw [← hncard_eq v]
  refine ⟨fun _ ↦ ?_, fun hv ↦ ?_⟩
  · have hdeg : (hT.childrenFinset w v).card ≤ T.degree v := by
      rw [← card_neighborFinset_eq_degree]
      exact Finset.card_le_card hsub
    have hmul := Nat.mul_le_mul_right m hdeg
    omega
  · have hpar : hT.IsChild w (hT.treeParent w v) v := hT.isChild_treeParent hv
    have hpar_mem : hT.treeParent w v ∈ T.neighborFinset v :=
      (mem_neighborFinset T v _).mpr hpar.adj.symm
    have hpar_not_child : hT.treeParent w v ∉ hT.childrenFinset w v := by
      intro hmem
      have hch : hT.IsChild w v (hT.treeParent w v) := (hT.mem_childrenFinset_iff).mp hmem
      have h1 := hpar.vertexLength_eq
      have h2 := hch.vertexLength_eq
      omega
    have hins : insert (hT.treeParent w v) (hT.childrenFinset w v) ⊆ T.neighborFinset v :=
      Finset.insert_subset hpar_mem hsub
    have hcard := Finset.card_le_card hins
    rw [Finset.card_insert_of_notMem hpar_not_child, card_neighborFinset_eq_degree] at hcard
    have hch_le : (hT.childrenFinset w v).card ≤ T.degree v - 1 := by omega
    have hmul := Nat.mul_le_mul_right m hch_le
    exact ⟨by omega, by omega⟩

end Helpers

/-! ### Two-Tier Bounded-Degree Tree Partition -/

section TwoTierTreePartition

private lemma mul_sub_one_add_le_mul {d ℓ : ℕ} (hd : 1 ≤ d) (hℓ : 1 ≤ ℓ) :
    1 + d * (ℓ - 1) ≤ d * ℓ := by
  obtain ⟨d', rfl⟩ := Nat.exists_eq_add_of_le hd
  obtain ⟨ℓ', rfl⟩ := Nat.exists_eq_add_of_le hℓ
  have h1 : 1 + ℓ' - 1 = ℓ' := by omega
  rw [h1]
  have h2 : (1 + d') * (1 + ℓ') = (1 + d') * ℓ' + (1 + d') := by
    rw [Nat.add_comm 1 ℓ', Nat.mul_add, Nat.mul_one]
  omega

private lemma sub_one_mul_sub_one_add_le {d ℓ : ℕ} (hd : 1 ≤ d) (hℓ : 1 ≤ ℓ) :
    1 + (d - 1) * (ℓ - 1) + (ℓ - 1) ≤ d * ℓ := by
  obtain ⟨d', rfl⟩ := Nat.exists_eq_add_of_le hd
  obtain ⟨ℓ', rfl⟩ := Nat.exists_eq_add_of_le hℓ
  have h1 : 1 + d' - 1 = d' := by omega
  have h2 : 1 + ℓ' - 1 = ℓ' := by omega
  rw [h1, h2]
  have h3 : (1 + d') * (1 + ℓ') = 1 + d' * ℓ' + ℓ' + d' := by
    rw [Nat.add_comm 1 d', Nat.add_comm 1 ℓ', Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul]
    omega
  omega

private lemma card_filter_lt_of_indiscrete {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) {C₁ C₂ ℓ r : ℕ}
    (hn : ℓ ≤ Fintype.card V)
    (hhigh : (Finset.univ.filter fun v : V ↦ C₂ < T.degree v).card ≤ r)
    (huniv_le : Fintype.card V ≤ C₁ * ℓ)
    (hdeg_of_gt : C₂ * ℓ < Fintype.card V → ∃ v : V, C₂ < T.degree v) :
    ∃ P : Finpartition (Finset.univ : Finset V),
      (∀ A ∈ P.parts, (T.induce (A : Set V)).Connected ∧ ℓ ≤ A.card ∧ A.card ≤ C₁ * ℓ) ∧
      (P.parts.filter fun A : Finset V ↦ C₂ * ℓ < A.card).card ≤ r := by
  have huniv_ne : (Finset.univ : Finset V) ≠ ⊥ := by
    rw [Finset.bot_eq_empty, ← Finset.nonempty_iff_ne_empty, Finset.univ_nonempty_iff]
    exact hT.connected.nonempty
  refine ⟨Finpartition.indiscrete huniv_ne, fun A hA ↦ ?_, ?_⟩
  · rw [Finpartition.indiscrete_parts, Finset.mem_singleton] at hA
    subst hA
    exact ⟨connected_induce_univ hT.connected, by simpa using hn, by simpa using huniv_le⟩
  · by_cases hlt : C₂ * ℓ < Fintype.card V
    · obtain ⟨v, hv⟩ := hdeg_of_gt hlt
      have hv_mem : v ∈ Finset.univ.filter fun u : V ↦ C₂ < T.degree u :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩
      have hr_pos : 1 ≤ (Finset.univ.filter fun u : V ↦ C₂ < T.degree u).card :=
        Finset.card_pos.mpr ⟨v, hv_mem⟩
      have hcard_le : (Finpartition.indiscrete huniv_ne).parts.card = 1 := by
        simp [Finpartition.indiscrete_parts]
      have hfilt_le := Finset.card_filter_le (Finpartition.indiscrete huniv_ne).parts
        (fun A : Finset V ↦ C₂ * ℓ < A.card)
      omega
    · have hfilt_empty :
          (Finpartition.indiscrete huniv_ne).parts.filter
            (fun A : Finset V ↦ C₂ * ℓ < A.card) = ∅ := by
        rw [Finpartition.indiscrete_parts, Finset.filter_singleton]
        split_ifs with h
        · simp only [Finset.card_univ] at h
          exact (hlt h).elim
        · rfl
      rw [hfilt_empty, Finset.card_empty]
      exact Nat.zero_le r

/-- **Two-tier bounded-degree tree partition**: every finite tree `T` on at least `ℓ ≥ 1` vertices
with maximum degree at most `C₁` and at most `r` vertices of degree exceeding `C₂` (`1 ≤ C₂ ≤ C₁`)
admits a `Finpartition` of `Finset.univ` into connected induced subgraphs of order in `[ℓ, C₁ * ℓ]`,
such that at most `r` parts have order strictly greater than `C₂ * ℓ`. -/
theorem IsTree.exists_finpartition_twoTier
    {V : Type*} [Fintype V] [DecidableEq V] {T : SimpleGraph V} [DecidableRel T.Adj]
    (hT : T.IsTree) {C₁ C₂ ℓ r : ℕ} (hℓ : 1 ≤ ℓ) (hC₂ : 1 ≤ C₂) (hC : C₂ ≤ C₁)
    (hn : ℓ ≤ Fintype.card V) (hdeg : ∀ v : V, T.degree v ≤ C₁)
    (hhigh : (Finset.univ.filter fun v : V ↦ C₂ < T.degree v).card ≤ r) :
    ∃ P : Finpartition (Finset.univ : Finset V),
      (∀ A ∈ P.parts, (T.induce (A : Set V)).Connected ∧ ℓ ≤ A.card ∧ A.card ≤ C₁ * ℓ) ∧
      (P.parts.filter fun A : Finset V ↦ C₂ * ℓ < A.card).card ≤ r := by
  induction hn_eq : Fintype.card V using Nat.strong_induction_on generalizing V r with
  | ind n ih =>
    subst hn_eq
    classical
    obtain ⟨w⟩ := hT.connected.nonempty
    let secFin : V → Finset V := fun x ↦ (hT.sector w x).toFinset
    have hsec_w : secFin w = Finset.univ := by
      ext u
      simp [secFin]
    let Sge : Finset V := Finset.univ.filter fun x ↦ ℓ ≤ (secFin x).card
    have hw_mem : w ∈ Sge := by
      simp [Sge, hsec_w, hn]
    obtain ⟨v, hv_mem, hv_max⟩ := Finset.exists_max_image Sge (T.vertexLength w) ⟨w, hw_mem⟩
    have hv_ge : ℓ ≤ (secFin v).card := (Finset.mem_filter.mp hv_mem).2
    have hchild_lt : ∀ c ∈ hT.childrenFinset w v, (secFin c).card ≤ ℓ - 1 := by
      intro c hc
      have hch : hT.IsChild w v c := (hT.mem_childrenFinset_iff).mp hc
      have hc_not_mem : c ∉ Sge := by
        intro hc_mem
        have hle := hv_max c hc_mem
        have hlen := hch.vertexLength_eq
        omega
      have hlt : (secFin c).card < ℓ := by
        by_contra hge
        push Not at hge
        exact hc_not_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ c, hge⟩)
      omega
    have hncard_eq : ∀ x : V, (hT.sector w x).ncard = (secFin x).card := fun x ↦ by
      rw [← Set.ncard_coe_finset]
      simp [secFin]
    have hchild_lt_ncard : ∀ c ∈ hT.childrenFinset w v, (hT.sector w c).ncard ≤ ℓ - 1 := by
      intro c hc
      rw [hncard_eq c]
      exact hchild_lt c hc
    obtain ⟨hsec_root, hsec_ne⟩ := hT.card_sector_le hchild_lt_ncard
    by_cases hv_eq_w : v = w
    · have hsec_v_bound : Fintype.card V ≤ 1 + T.degree v * (ℓ - 1) := by
        have h1 := hsec_root hv_eq_w
        rw [hncard_eq v, hv_eq_w, hsec_w, Finset.card_univ] at h1
        rwa [← hv_eq_w] at h1
      subst hv_eq_w
      by_cases hdeg_w : T.degree v = 0
      · rw [hdeg_w, zero_mul, add_zero] at hsec_v_bound
        have hcard1 : Fintype.card V = 1 := by omega
        have hℓ1 : ℓ = 1 := by omega
        have hC₁1 : 1 ≤ C₁ := hC₂.trans hC
        have huniv_le : Fintype.card V ≤ C₁ * ℓ := by rw [hcard1, hℓ1, mul_one]; exact hC₁1
        refine card_filter_lt_of_indiscrete hT hn hhigh huniv_le fun hgt ↦ ?_
        exfalso
        have h1 : 1 ≤ C₂ * ℓ := by rw [hℓ1, mul_one]; exact hC₂
        omega
      · have hw_pos : 1 ≤ T.degree v := Nat.pos_of_ne_zero hdeg_w
        have huniv_deg : Fintype.card V ≤ T.degree v * ℓ :=
          hsec_v_bound.trans (mul_sub_one_add_le_mul hw_pos hℓ)
        have huniv_le : Fintype.card V ≤ C₁ * ℓ :=
          huniv_deg.trans (Nat.mul_le_mul_right ℓ (hdeg v))
        refine card_filter_lt_of_indiscrete hT hn hhigh huniv_le fun hgt ↦ ⟨v, ?_⟩
        have hlt_mul : C₂ * ℓ < T.degree v * ℓ := lt_of_lt_of_le hgt huniv_deg
        exact Nat.lt_of_mul_lt_mul_right hlt_mul
    · obtain ⟨hv_deg_pos, hsec_v_ncard⟩ := hsec_ne hv_eq_w
      let S : Finset V := secFin v
      have hsec_v_bound : S.card ≤ 1 + (T.degree v - 1) * (ℓ - 1) := by
        change (secFin v).card ≤ 1 + (T.degree v - 1) * (ℓ - 1)
        rwa [← hncard_eq v]
      let R : Set V := (S : Set V)ᶜ
      have hcard_R : Fintype.card R = Fintype.card V - S.card := by
        have hcompl : Sᶜ = R.toFinset := by
          ext u
          simp [R]
        rw [← Set.toFinset_card, ← hcompl, Finset.card_compl]
      by_cases hR_lt : Fintype.card R < ℓ
      · have hS_le_univ : S.card ≤ Fintype.card V := Finset.card_le_univ S
        have huniv_deg : Fintype.card V ≤ T.degree v * ℓ := by
          have h1 : Fintype.card V = S.card + Fintype.card R := by omega
          have h2 : Fintype.card R ≤ ℓ - 1 := by omega
          have h3 := sub_one_mul_sub_one_add_le hv_deg_pos hℓ
          omega
        have huniv_le : Fintype.card V ≤ C₁ * ℓ :=
          huniv_deg.trans (Nat.mul_le_mul_right ℓ (hdeg v))
        refine card_filter_lt_of_indiscrete hT hn hhigh huniv_le fun hgt ↦ ⟨v, ?_⟩
        have hlt_mul : C₂ * ℓ < T.degree v * ℓ := lt_of_lt_of_le hgt huniv_deg
        exact Nat.lt_of_mul_lt_mul_right hlt_mul
      · push Not at hR_lt
        have hS_ne : S.Nonempty := ⟨v, by simp [S, secFin]⟩
        have hS_pos : 0 < S.card := hS_ne.card_pos
        have hR_lt_V : Fintype.card R < Fintype.card V := by omega
        have hS_coe : (S : Set V) = hT.sector w v := Set.coe_toFinset _
        have hR_eq : R = (hT.sector w v)ᶜ := by simp [R, hS_coe]
        have hT_R : (T.induce R).IsTree := by
          rw [hR_eq]
          exact isTree_induce_compl_sector hT hv_eq_w
        have hdeg_R : ∀ x : R, (T.induce R).degree x ≤ C₁ := fun x ↦
          (degree_induce_le R x).trans (hdeg x.1)
        have hS_deg_mul : S.card ≤ T.degree v * ℓ := by
          have hsub_le := sub_one_mul_sub_one_add_le hv_deg_pos hℓ
          omega
        let H : Finset V := Finset.univ.filter fun x : V ↦ C₂ < T.degree x
        let H' : Finset R := Finset.univ.filter fun x : R ↦ C₂ < (T.induce R).degree x
        let liftR : R ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
        have hH'_sub : H'.map liftR ⊆ H := by
          intro x hx
          obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hx
          have hy_deg : C₂ < (T.induce R).degree y := (Finset.mem_filter.mp hy).2
          exact Finset.mem_filter.mpr
            ⟨Finset.mem_univ y.1, lt_of_lt_of_le hy_deg (degree_induce_le R y)⟩
        have hv_notMem_R : v ∉ H'.map liftR := by
          intro hv_map
          obtain ⟨y, _, hy⟩ := Finset.mem_map.mp hv_map
          have hv_mem_S : v ∈ S := by simp [S, secFin]
          have hy_eq : y.1 = v := hy
          exact y.2 (hy_eq ▸ hv_mem_S)
        by_cases hv_low : T.degree v ≤ C₂
        · have hhigh_R : H'.card ≤ r := by
            calc H'.card = (H'.map liftR).card := (Finset.card_map liftR).symm
              _ ≤ H.card := Finset.card_le_card hH'_sub
              _ ≤ r := hhigh
          obtain ⟨P', hP'_props, hP'_high⟩ :=
            ih (Fintype.card R) hR_lt_V hT_R hR_lt hdeg_R hhigh_R rfl
          obtain ⟨P, hP_parts⟩ := exists_finpartition_insert_compl hS_ne P'
          have hS_le_C₂ : S.card ≤ C₂ * ℓ :=
            hS_deg_mul.trans (Nat.mul_le_mul_right ℓ hv_low)
          have hS_le_C₁ : S.card ≤ C₁ * ℓ :=
            hS_le_C₂.trans (Nat.mul_le_mul_right ℓ hC)
          refine ⟨P, fun A hA ↦ ?_, ?_⟩
          · rw [hP_parts] at hA
            rcases Finset.mem_insert.mp hA with rfl | hA_img
            · refine ⟨?_, hv_ge, hS_le_C₁⟩
              rw [hS_coe]
              exact (isTree_induce_sector hT w v).connected
            · obtain ⟨B', hB'_mem, rfl⟩ := Finset.mem_image.mp hA_img
              obtain ⟨hB'_conn, hB'_ge, hB'_le⟩ := hP'_props B' hB'_mem
              exact ⟨connected_induce_map_val hB'_conn, by simpa using hB'_ge,
                by simpa using hB'_le⟩
          · let liftFin : Finset R → Finset V :=
              fun B' ↦ B'.map ⟨Subtype.val, Subtype.val_injective⟩
            have hfilt_sub :
                P.parts.filter (fun A : Finset V ↦ C₂ * ℓ < A.card) ⊆
                  (P'.parts.filter (fun B' : Finset R ↦ C₂ * ℓ < B'.card)).image liftFin := by
              intro A hA
              obtain ⟨hAP, hA_gt⟩ := Finset.mem_filter.mp hA
              rw [hP_parts] at hAP
              rcases Finset.mem_insert.mp hAP with rfl | hA_img
              · exact (Nat.not_lt_of_le hS_le_C₂ hA_gt).elim
              · obtain ⟨B', hB'_mem, rfl⟩ := Finset.mem_image.mp hA_img
                refine Finset.mem_image.mpr ⟨B', Finset.mem_filter.mpr ⟨hB'_mem, ?_⟩, rfl⟩
                simpa [liftFin] using hA_gt
            calc (P.parts.filter fun A : Finset V ↦ C₂ * ℓ < A.card).card
                ≤ ((P'.parts.filter fun B' : Finset R ↦ C₂ * ℓ < B'.card).image liftFin).card :=
                  Finset.card_le_card hfilt_sub
              _ ≤ (P'.parts.filter fun B' : Finset R ↦ C₂ * ℓ < B'.card).card :=
                  Finset.card_image_le
              _ ≤ r := hP'_high
        · push Not at hv_low
          have hv_mem_H : v ∈ H := Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv_low⟩
          have hins_sub : insert v (H'.map liftR) ⊆ H :=
            Finset.insert_subset hv_mem_H hH'_sub
          have hcard_ins : 1 + H'.card ≤ r := by
            calc 1 + H'.card = 1 + (H'.map liftR).card := by rw [Finset.card_map]
              _ = (insert v (H'.map liftR)).card := by
                rw [Finset.card_insert_of_notMem hv_notMem_R, Nat.add_comm]
              _ ≤ H.card := Finset.card_le_card hins_sub
              _ ≤ r := hhigh
          have hhigh_R : H'.card ≤ r - 1 := by omega
          obtain ⟨P', hP'_props, hP'_high⟩ :=
            ih (Fintype.card R) hR_lt_V hT_R hR_lt hdeg_R hhigh_R rfl
          obtain ⟨P, hP_parts⟩ := exists_finpartition_insert_compl hS_ne P'
          have hS_le_C₁ : S.card ≤ C₁ * ℓ :=
            hS_deg_mul.trans (Nat.mul_le_mul_right ℓ (hdeg v))
          refine ⟨P, fun A hA ↦ ?_, ?_⟩
          · rw [hP_parts] at hA
            rcases Finset.mem_insert.mp hA with rfl | hA_img
            · refine ⟨?_, hv_ge, hS_le_C₁⟩
              rw [hS_coe]
              exact (isTree_induce_sector hT w v).connected
            · obtain ⟨B', hB'_mem, rfl⟩ := Finset.mem_image.mp hA_img
              obtain ⟨hB'_conn, hB'_ge, hB'_le⟩ := hP'_props B' hB'_mem
              exact ⟨connected_induce_map_val hB'_conn, by simpa using hB'_ge,
                by simpa using hB'_le⟩
          · let liftFin : Finset R → Finset V :=
              fun B' ↦ B'.map ⟨Subtype.val, Subtype.val_injective⟩
            have hfilt_sub :
                P.parts.filter (fun A : Finset V ↦ C₂ * ℓ < A.card) ⊆
                  insert S
                    ((P'.parts.filter (fun B' : Finset R ↦ C₂ * ℓ < B'.card)).image liftFin) := by
              intro A hA
              obtain ⟨hAP, hA_gt⟩ := Finset.mem_filter.mp hA
              rw [hP_parts] at hAP
              rcases Finset.mem_insert.mp hAP with rfl | hA_img
              · exact Finset.mem_insert_self _ _
              · obtain ⟨B', hB'_mem, rfl⟩ := Finset.mem_image.mp hA_img
                refine Finset.mem_insert_of_mem
                  (Finset.mem_image.mpr ⟨B', Finset.mem_filter.mpr ⟨hB'_mem, ?_⟩, rfl⟩)
                simpa [liftFin] using hA_gt
            have hle_ins :
                (insert S ((P'.parts.filter fun B' : Finset R ↦
                  C₂ * ℓ < B'.card).image liftFin)).card ≤
                  1 + ((P'.parts.filter fun B' : Finset R ↦
                    C₂ * ℓ < B'.card).image liftFin).card := by
              have h := Finset.card_insert_le S
                ((P'.parts.filter fun B' : Finset R ↦ C₂ * ℓ < B'.card).image liftFin)
              omega
            have hle_img :
                ((P'.parts.filter fun B' : Finset R ↦ C₂ * ℓ < B'.card).image liftFin).card ≤
                  (P'.parts.filter fun B' : Finset R ↦ C₂ * ℓ < B'.card).card :=
              Finset.card_image_le
            have hle_filt := Finset.card_le_card hfilt_sub
            omega

/-- **Indexed two-tier tree partition**: ordering the parts of
`SimpleGraph.IsTree.exists_finpartition_twoTier` with the large parts first yields disjoint
connected parts `A : Fin s → Finset V` covering `Finset.univ` such that `ℓ ≤ (A i).card ≤ C₁ * ℓ`
for all `i`, and `(A i).card ≤ C₂ * ℓ` for all `i` with `r ≤ i.1`. -/
theorem IsTree.exists_indexed_twoTier_partition
    {V : Type*} [Fintype V] [DecidableEq V] {T : SimpleGraph V} [DecidableRel T.Adj]
    (hT : T.IsTree) {C₁ C₂ ℓ r : ℕ} (hℓ : 1 ≤ ℓ) (hC₂ : 1 ≤ C₂) (hC : C₂ ≤ C₁)
    (hn : ℓ ≤ Fintype.card V) (hdeg : ∀ v : V, T.degree v ≤ C₁)
    (hhigh : (Finset.univ.filter fun v : V ↦ C₂ < T.degree v).card ≤ r) :
    ∃ (s : ℕ) (A : Fin s → Finset V),
      Pairwise (fun i j ↦ Disjoint (A i) (A j)) ∧
      Finset.univ.biUnion A = Finset.univ ∧
      (∀ i : Fin s, (T.induce (A i : Set V)).Connected) ∧
      (∀ i : Fin s, ℓ ≤ (A i).card ∧ (A i).card ≤ C₁ * ℓ) ∧
      (∀ i : Fin s, r ≤ i.1 → (A i).card ≤ C₂ * ℓ) := by
  classical
  obtain ⟨P, hP_props, hP_high⟩ := hT.exists_finpartition_twoTier hℓ hC₂ hC hn hdeg hhigh
  let hi : Finset (Finset V) := P.parts.filter fun A : Finset V ↦ C₂ * ℓ < A.card
  let lo : Finset (Finset V) := P.parts.filter fun A : Finset V ↦ A.card ≤ C₂ * ℓ
  let L : List (Finset V) := hi.toList ++ lo.toList
  have hdisj_hilo : ∀ a ∈ hi.toList, ∀ b ∈ lo.toList, a ≠ b := by
    intro a ha b hb hab
    subst hab
    rw [Finset.mem_toList, Finset.mem_filter] at ha hb
    omega
  have hL_nodup : L.Nodup := List.nodup_append.mpr ⟨hi.nodup_toList, lo.nodup_toList, hdisj_hilo⟩
  have hmem_L_iff : ∀ A : Finset V, A ∈ L ↔ A ∈ P.parts := by
    intro A
    simp only [L, List.mem_append, Finset.mem_toList, hi, lo, Finset.mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h
      by_cases hgt : C₂ * ℓ < A.card
      · exact Or.inl ⟨h, hgt⟩
      · exact Or.inr ⟨h, by omega⟩
  let A : Fin L.length → Finset V := fun i ↦ L[i]
  refine ⟨L.length, A, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    have hAi : A i ∈ P.parts := (hmem_L_iff (A i)).mp (List.getElem_mem _)
    have hAj : A j ∈ P.parts := (hmem_L_iff (A j)).mp (List.getElem_mem _)
    have hne : A i ≠ A j := fun heq ↦
      hij (Fin.ext ((hL_nodup.getElem_inj_iff).mp heq))
    exact P.disjoint hAi hAj hne
  · ext v
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨_, _⟩
      trivial
    · intro _
      obtain ⟨B, ⟨hB, hvB⟩, _⟩ := P.existsUnique_mem (Finset.mem_univ v)
      obtain ⟨k, hk, hLk⟩ := List.mem_iff_getElem.mp ((hmem_L_iff B).mpr hB)
      refine ⟨⟨k, hk⟩, ?_⟩
      change v ∈ L[k]
      rw [hLk]
      exact hvB
  · intro i
    exact (hP_props (A i) ((hmem_L_iff (A i)).mp (List.getElem_mem _))).1
  · intro i
    exact (hP_props (A i) ((hmem_L_iff (A i)).mp (List.getElem_mem _))).2
  · intro i hi_ge
    have hhi_len : hi.toList.length ≤ r := by
      simpa [Finset.length_toList] using hP_high
    have hi_ge_len : hi.toList.length ≤ i.1 := hhi_len.trans hi_ge
    have hmem_lo : A i ∈ lo.toList := by
      simp [A, L, List.getElem_append_right hi_ge_len]
    rw [Finset.mem_toList, Finset.mem_filter] at hmem_lo
    exact hmem_lo.2

end TwoTierTreePartition

/-! ### Induced-Subgraph and Component-Union Two-Tier Partitions -/

section ComponentPartitions

/-- **Two-tier partition of an arbitrary large-component induced subgraph**: let `G` be a finite
simple graph and `S : Finset V` be a vertex subset such that every connected component of
`G.induce (S : Set V)` has order at least `ℓ ≥ 1` and every `v ∈ S` has `G.degree v ≤ C₁`. For
any `1 ≤ C₂ ≤ C₁`, `S` admits a `Finpartition` into connected induced subgraphs of order in
`[ℓ, C₁ * ℓ]` with at most `(S.filter fun v ↦ C₂ < G.degree v).card` parts of order exceeding
`C₂ * ℓ`. -/
theorem exists_finpartition_twoTier_of_induce
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset V} {C₁ C₂ ℓ : ℕ} (hℓ : 1 ≤ ℓ) (hC₂ : 1 ≤ C₂) (hC : C₂ ≤ C₁)
    (hcomp : ∀ c : (G.induce (S : Set V)).ConnectedComponent, ℓ ≤ c.supp.ncard)
    (hdeg : ∀ v ∈ S, G.degree v ≤ C₁) :
    ∃ P : Finpartition S,
      (∀ A ∈ P.parts, (G.induce (A : Set V)).Connected ∧ ℓ ≤ A.card ∧ A.card ≤ C₁ * ℓ) ∧
      (P.parts.filter fun A : Finset V ↦ C₂ * ℓ < A.card).card ≤
        (S.filter fun v : V ↦ C₂ < G.degree v).card := by
  classical
  let GS : SimpleGraph (S : Set V) := G.induce (S : Set V)
  let compSetoid : Setoid (S : Set V) := Setoid.ker GS.connectedComponentMk
  let P₀ : Finpartition (Finset.univ : Finset (S : Set V)) :=
    Finpartition.ofSetSetoid compSetoid Finset.univ
  have hP₀_comp : ∀ C ∈ P₀.parts, ∃ c : GS.ConnectedComponent, (C : Set (S : Set V)) = c.supp := by
    intro C hC
    rw [Finpartition.ofSetSetoid_parts, Finset.mem_image] at hC
    obtain ⟨a, -, rfl⟩ := hC
    refine ⟨GS.connectedComponentMk a, ?_⟩
    ext v
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq,
      ConnectedComponent.mem_supp_iff]
    exact eq_comm
  have hQ_exists : ∀ C ∈ P₀.parts, ∃ Q : Finpartition C,
      (∀ B ∈ Q.parts, (GS.induce (B : Set (S : Set V))).Connected ∧
        ℓ ≤ B.card ∧ B.card ≤ C₁ * ℓ) ∧
      (Q.parts.filter fun B : Finset (S : Set V) ↦ C₂ * ℓ < B.card).card ≤
        (C.filter fun v : (S : Set V) ↦ C₂ < G.degree v.1).card := by
    intro C hC_mem
    obtain ⟨c, hc⟩ := hP₀_comp C hC_mem
    have hC_conn : (GS.induce (C : Set (S : Set V))).Connected := hc ▸ c.connected_toSimpleGraph
    obtain ⟨T, hT_le, hT_tree⟩ := hC_conn.exists_isTree_le
    have hT_deg : ∀ x : (C : Set (S : Set V)), T.degree x ≤ C₁ := fun x ↦
      (((SimpleGraph.degree_le_of_le hT_le).trans (degree_induce_le (C : Set (S : Set V)) x)).trans
        (degree_induce_le (S : Set V) x.1)).trans (hdeg x.1.1 x.1.2)
    have hcard_C : ℓ ≤ Fintype.card (C : Set (S : Set V)) := by
      have hncard := hcomp c
      rw [← hc, Set.ncard_coe_finset] at hncard
      simpa [Fintype.card_coe] using hncard
    let rC : ℕ := (C.filter fun v : (S : Set V) ↦ C₂ < G.degree v.1).card
    have hhigh_T : (Finset.univ.filter fun x : (C : Set (S : Set V)) ↦ C₂ < T.degree x).card ≤
        rC := by
      let f : (C : Set (S : Set V)) ↪ (S : Set V) := ⟨Subtype.val, Subtype.val_injective⟩
      calc (Finset.univ.filter fun x : (C : Set (S : Set V)) ↦ C₂ < T.degree x).card
          = ((Finset.univ.filter fun x : (C : Set (S : Set V)) ↦ C₂ < T.degree x).map f).card :=
            (Finset.card_map f).symm
        _ ≤ rC := by
          refine Finset.card_le_card fun y hy ↦ ?_
          obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hy
          have hx_deg : C₂ < T.degree x := (Finset.mem_filter.mp hx).2
          have hx_G : C₂ < G.degree x.1.1 :=
            lt_of_lt_of_le hx_deg (((SimpleGraph.degree_le_of_le hT_le).trans
              (degree_induce_le (C : Set (S : Set V)) x)).trans (degree_induce_le (S : Set V) x.1))
          exact Finset.mem_filter.mpr ⟨x.2, hx_G⟩
    obtain ⟨P_C, hP_C_props, hP_C_high⟩ :=
      hT_tree.exists_finpartition_twoTier hℓ hC₂ hC hcard_C hT_deg hhigh_T
    obtain ⟨Q, hQ_parts⟩ := lift_finpartition_subtype P_C
    refine ⟨Q, fun B hB ↦ ?_, ?_⟩
    · rw [hQ_parts, Finset.mem_image] at hB
      obtain ⟨B', hB'_mem, rfl⟩ := hB
      obtain ⟨hB'_conn, hB'_ge, hB'_le⟩ := hP_C_props B' hB'_mem
      have hB'_conn_GS : ((GS.induce (C : Set (S : Set V))).induce
          (B' : Set (C : Set (S : Set V)))).Connected :=
        hB'_conn.mono (fun _ _ h ↦ hT_le h)
      exact ⟨connected_induce_map_val hB'_conn_GS, by simpa using hB'_ge, by simpa using hB'_le⟩
    · let liftC : Finset (C : Set (S : Set V)) → Finset (S : Set V) :=
        fun B' ↦ B'.map ⟨Subtype.val, Subtype.val_injective⟩
      have hfilt_sub :
          Q.parts.filter (fun B : Finset (S : Set V) ↦ C₂ * ℓ < B.card) ⊆
            (P_C.parts.filter fun B' : Finset (C : Set (S : Set V)) ↦ C₂ * ℓ < B'.card).image
              liftC := by
        intro B hB
        obtain ⟨hBQ, hB_gt⟩ := Finset.mem_filter.mp hB
        rw [hQ_parts, Finset.mem_image] at hBQ
        obtain ⟨B', hB'_mem, rfl⟩ := hBQ
        refine Finset.mem_image.mpr ⟨B', Finset.mem_filter.mpr ⟨hB'_mem, ?_⟩, rfl⟩
        simpa [liftC] using hB_gt
      calc (Q.parts.filter fun B : Finset (S : Set V) ↦ C₂ * ℓ < B.card).card
          ≤ ((P_C.parts.filter fun B' : Finset (C : Set (S : Set V)) ↦
              C₂ * ℓ < B'.card).image liftC).card := Finset.card_le_card hfilt_sub
        _ ≤ (P_C.parts.filter fun B' : Finset (C : Set (S : Set V)) ↦ C₂ * ℓ < B'.card).card :=
            Finset.card_image_le
        _ ≤ rC := hP_C_high
  let Q : ∀ C ∈ P₀.parts, Finpartition C := fun C hC ↦ Classical.choose (hQ_exists C hC)
  let PS : Finpartition (Finset.univ : Finset (S : Set V)) := P₀.bind Q
  obtain ⟨P, hP_parts⟩ := lift_finpartition_subtype PS
  refine ⟨P, fun A hA ↦ ?_, ?_⟩
  · rw [hP_parts, Finset.mem_image] at hA
    obtain ⟨B, hB_mem, rfl⟩ := hA
    obtain ⟨C, hC, hBQ⟩ := Finpartition.mem_bind.mp hB_mem
    obtain ⟨hB_conn, hB_ge, hB_le⟩ := (Classical.choose_spec (hQ_exists C hC)).1 B hBQ
    exact ⟨connected_induce_map_val hB_conn, by simpa using hB_ge, by simpa using hB_le⟩
  · let liftS : Finset (S : Set V) → Finset V :=
      fun B ↦ B.map ⟨Subtype.val, Subtype.val_injective⟩
    have hfilt_P :
        (P.parts.filter fun A : Finset V ↦ C₂ * ℓ < A.card).card ≤
          (PS.parts.filter fun B : Finset (S : Set V) ↦ C₂ * ℓ < B.card).card := by
      have hsub : P.parts.filter (fun A : Finset V ↦ C₂ * ℓ < A.card) ⊆
          (PS.parts.filter fun B : Finset (S : Set V) ↦ C₂ * ℓ < B.card).image liftS := by
        intro A hA
        obtain ⟨hAP, hA_gt⟩ := Finset.mem_filter.mp hA
        rw [hP_parts, Finset.mem_image] at hAP
        obtain ⟨B, hB_mem, rfl⟩ := hAP
        refine Finset.mem_image.mpr ⟨B, Finset.mem_filter.mpr ⟨hB_mem, ?_⟩, rfl⟩
        simpa [liftS] using hA_gt
      exact (Finset.card_le_card hsub).trans Finset.card_image_le
    have hPS_sub :
        PS.parts.filter (fun B : Finset (S : Set V) ↦ C₂ * ℓ < B.card) ⊆
          P₀.parts.biUnion fun C ↦
            if hC : C ∈ P₀.parts then
              (Q C hC).parts.filter fun B : Finset (S : Set V) ↦ C₂ * ℓ < B.card
            else ∅ := by
      intro B hB
      obtain ⟨hBPS, hB_gt⟩ := Finset.mem_filter.mp hB
      obtain ⟨C, hC, hBQ⟩ := Finpartition.mem_bind.mp hBPS
      refine Finset.mem_biUnion.mpr ⟨C, hC, ?_⟩
      simp only [hC, ↓reduceDIte]
      exact Finset.mem_filter.mpr ⟨hBQ, hB_gt⟩
    have hsum_PS :
        (PS.parts.filter fun B : Finset (S : Set V) ↦ C₂ * ℓ < B.card).card ≤
          ∑ C ∈ P₀.parts,
            (C.filter fun v : (S : Set V) ↦ C₂ < G.degree v.1).card := by
      calc (PS.parts.filter fun B : Finset (S : Set V) ↦ C₂ * ℓ < B.card).card
          ≤ (P₀.parts.biUnion fun C ↦
              if hC : C ∈ P₀.parts then
                (Q C hC).parts.filter fun B : Finset (S : Set V) ↦ C₂ * ℓ < B.card
              else ∅).card := Finset.card_le_card hPS_sub
        _ ≤ ∑ C ∈ P₀.parts,
              (if hC : C ∈ P₀.parts then
                (Q C hC).parts.filter fun B : Finset (S : Set V) ↦ C₂ * ℓ < B.card
              else ∅).card := Finset.card_biUnion_le
        _ = ∑ C ∈ P₀.parts,
              (if hC : C ∈ P₀.parts then
                ((Q C hC).parts.filter fun B : Finset (S : Set V) ↦ C₂ * ℓ < B.card).card
              else 0) := by
            refine Finset.sum_congr rfl fun C hC ↦ ?_
            simp only [hC, ↓reduceDIte]
        _ ≤ ∑ C ∈ P₀.parts,
              (C.filter fun v : (S : Set V) ↦ C₂ < G.degree v.1).card := by
            refine Finset.sum_le_sum fun C hC ↦ ?_
            simp only [hC, ↓reduceDIte]
            exact (Classical.choose_spec (hQ_exists C hC)).2
    have hdisj_filter :
        (P₀.parts : Set (Finset (S : Set V))).PairwiseDisjoint
          fun C ↦ C.filter fun v : (S : Set V) ↦ C₂ < G.degree v.1 := by
      intro C₁ hC₁ C₂' hC₂' hne
      exact Finset.disjoint_filter_filter (P₀.disjoint hC₁ hC₂' hne)
    have hsum_eq_S :
        ∑ C ∈ P₀.parts, (C.filter fun v : (S : Set V) ↦ C₂ < G.degree v.1).card =
          (S.filter fun v : V ↦ C₂ < G.degree v).card := by
      rw [← Finset.card_biUnion hdisj_filter]
      have hbi :
          (P₀.parts.biUnion fun C ↦ C.filter fun v : (S : Set V) ↦ C₂ < G.degree v.1) =
            Finset.univ.filter fun v : (S : Set V) ↦ C₂ < G.degree v.1 := by
        ext v
        simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨_, _, _, hv⟩
          exact hv
        · intro hv
          obtain ⟨C, ⟨hC, hvC⟩, _⟩ := P₀.existsUnique_mem (Finset.mem_univ v)
          exact ⟨C, hC, hvC, hv⟩
      rw [hbi]
      let liftV : (S : Set V) ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
      rw [← Finset.card_map liftV]
      congr 1
      ext u
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, liftV,
        Function.Embedding.coeFn_mk, Subtype.exists]
      exact ⟨fun ⟨v, hvS, hvdeg, hvu⟩ ↦ ⟨hvu ▸ hvS, hvu ▸ hvdeg⟩,
        fun ⟨huS, hudeg⟩ ↦ ⟨u, huS, hudeg, rfl⟩⟩
    exact hfilt_P.trans (hsum_PS.trans_eq hsum_eq_S)

/-- **Two-tier partition of a union of large components**: let `G` be a finite simple graph with
maximum degree at most `C₁` and at most `r` vertices of degree exceeding `C₂` (`1 ≤ C₂ ≤ C₁`). If
`S : Finset V` is closed under `G`-adjacency and every vertex `v ∈ S` lies in a connected
component of `G` of order at least `ℓ ≥ 1`, then `S` admits a `Finpartition` into connected induced
subgraphs of order in `[ℓ, C₁ * ℓ]` with at most `r` parts of order exceeding `C₂ * ℓ`. -/
theorem exists_finpartition_twoTier_of_component_union
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset V} {C₁ C₂ ℓ r : ℕ} (hℓ : 1 ≤ ℓ) (hC₂ : 1 ≤ C₂) (hC : C₂ ≤ C₁)
    (hclosed : ∀ ⦃u v : V⦄, u ∈ S → G.Adj u v → v ∈ S)
    (hcomp : ∀ v ∈ S, ℓ ≤ (G.connectedComponentMk v).supp.ncard)
    (hdeg : ∀ v : V, G.degree v ≤ C₁)
    (hhigh : (Finset.univ.filter fun v : V ↦ C₂ < G.degree v).card ≤ r) :
    ∃ P : Finpartition S,
      (∀ A ∈ P.parts, (G.induce (A : Set V)).Connected ∧ ℓ ≤ A.card ∧ A.card ≤ C₁ * ℓ) ∧
      (P.parts.filter fun A : Finset V ↦ C₂ * ℓ < A.card).card ≤ r := by
  have hcomp_ind : ∀ c : (G.induce (S : Set V)).ConnectedComponent, ℓ ≤ c.supp.ncard := by
    intro c
    obtain ⟨x, hx⟩ := c.nonempty_supp
    have hx' : (G.induce (S : Set V)).connectedComponentMk x = c :=
      (ConnectedComponent.mem_supp_iff _ _).mp hx
    have hwalk_S : ∀ {a b : V}, a ∈ S → G.Walk a b → b ∈ S := by
      intro a b ha p
      induction p with
      | nil => exact ha
      | @cons u v w huv _ ih => exact ih (hclosed ha huv)
    have himg : Subtype.val '' c.supp = (G.connectedComponentMk x.1).supp := by
      ext z
      constructor
      · rintro ⟨y, hy, rfl⟩
        have hy' : (G.induce (S : Set V)).connectedComponentMk y = c :=
          (ConnectedComponent.mem_supp_iff _ _).mp hy
        have hreach : (G.induce (S : Set V)).Reachable x y :=
          ConnectedComponent.exact (hx'.trans hy'.symm)
        exact (ConnectedComponent.mem_supp_iff _ _).mpr
          (ConnectedComponent.sound
            (hreach.map (Embedding.induce (G := G) (S : Set V)).toHom)).symm
      · intro hz
        obtain ⟨p⟩ := ConnectedComponent.exact ((ConnectedComponent.mem_supp_iff _ _).mp hz)
        have hzS : z ∈ S := hwalk_S x.2 p.reverse
        have hsupp : ∀ w ∈ p.reverse.support, w ∈ (S : Set V) := fun w hw ↦
          hwalk_S x.2 (p.reverse.takeUntil w hw)
        have hreach : (G.induce (S : Set V)).Reachable x ⟨z, hzS⟩ := ⟨p.reverse.induce _ hsupp⟩
        have hzc : ⟨z, hzS⟩ ∈ c.supp :=
          (ConnectedComponent.mem_supp_iff _ _).mpr
            ((ConnectedComponent.sound hreach).symm.trans hx')
        exact ⟨⟨z, hzS⟩, hzc, rfl⟩
    have hcard_eq : c.supp.ncard = (G.connectedComponentMk x.1).supp.ncard := by
      rw [← himg, Set.ncard_image_of_injective _ Subtype.val_injective]
    rw [hcard_eq]
    exact hcomp x.1 x.2
  obtain ⟨P, hP_props, hP_high⟩ :=
    exists_finpartition_twoTier_of_induce hℓ hC₂ hC hcomp_ind (fun v _ ↦ hdeg v)
  refine ⟨P, hP_props, hP_high.trans ?_⟩
  exact (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ S))).trans hhigh

end ComponentPartitions

/-! ### Concrete Positive and Sharpness Witnesses -/

section Witnesses

/-- Explicit 8-vertex spider tree formed by attaching four leaves (`1, 2, 3, 4`) and a 3-vertex
path (`5 - 6 - 7`) to a central vertex `0` of degree `5`. -/
def twoTierSpiderGraph : SimpleGraph (Fin 8) :=
  SimpleGraph.fromRel fun u v : Fin 8 ↦ (![0, 0, 0, 0, 0, 0, 5, 6] : Fin 8 → Fin 8) u = v

instance instDecidableRelTwoTierSpiderGraphAdj : DecidableRel twoTierSpiderGraph.Adj :=
  inferInstanceAs
    (DecidableRel (SimpleGraph.fromRel
      fun u v : Fin 8 ↦ (![0, 0, 0, 0, 0, 0, 5, 6] : Fin 8 → Fin 8) u = v).Adj)

theorem twoTierSpiderGraph_def :
    twoTierSpiderGraph =
      SimpleGraph.fromRel fun u v : Fin 8 ↦ (![0, 0, 0, 0, 0, 0, 5, 6] : Fin 8 → Fin 8) u = v :=
  rfl

@[simp, grind =]
theorem twoTierSpiderGraph_adj {u v : Fin 8} :
    twoTierSpiderGraph.Adj u v ↔
      u ≠ v ∧
        ((![0, 0, 0, 0, 0, 0, 5, 6] : Fin 8 → Fin 8) u = v ∨
          (![0, 0, 0, 0, 0, 0, 5, 6] : Fin 8 → Fin 8) v = u) :=
  Iff.rfl

/-- `twoTierSpiderGraph` is a tree. -/
theorem isTree_twoTierSpiderGraph : twoTierSpiderGraph.IsTree := by
  have hconn : twoTierSpiderGraph.Connected := by
    refine Connected.mk fun u v ↦ ?_
    have h0 : ∀ x : Fin 8, twoTierSpiderGraph.Reachable 0 x := by
      intro x
      fin_cases x
      · exact Reachable.refl 0
      · exact Adj.reachable (by decide)
      · exact Adj.reachable (by decide)
      · exact Adj.reachable (by decide)
      · exact Adj.reachable (by decide)
      · exact Adj.reachable (by decide)
      · exact (Adj.reachable (by decide : twoTierSpiderGraph.Adj 0 5)).trans
          (Adj.reachable (by decide : twoTierSpiderGraph.Adj 5 6))
      · exact ((Adj.reachable (by decide : twoTierSpiderGraph.Adj 0 5)).trans
          (Adj.reachable (by decide : twoTierSpiderGraph.Adj 5 6))).trans
            (Adj.reachable (by decide : twoTierSpiderGraph.Adj 6 7))
    exact (h0 u).symm.trans (h0 v)
  have hacyc : twoTierSpiderGraph.IsAcyclic := by
    let h : Fin 8 → ℕ := ![0, 1, 1, 1, 1, 1, 2, 3]
    exact isAcyclic_of_forall_adj_le_eq h (by decide)
  exact ⟨hconn, hacyc⟩

private lemma exists_unique_adj_mem_of_connected_card {V : Type*}
    {G : SimpleGraph V} {u x : V} {A : Finset V} (hA : (G.induce (A : Set V)).Connected)
    (hcard : 2 ≤ A.card) (hxA : x ∈ A) (huniq : ∀ y : V, G.Adj x y → y = u) : u ∈ A := by
  classical
  have hne : (A.erase x).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem hxA]
    omega
  obtain ⟨y, hy⟩ := hne
  obtain ⟨hy_ne, hyA⟩ := Finset.mem_erase.mp hy
  obtain ⟨p⟩ := hA ⟨x, hxA⟩ ⟨y, hyA⟩
  cases p with
  | nil => exact (hy_ne rfl).elim
  | @cons _ z _ hxz _ =>
    have hzu : z.1 = u := huniq z.1 hxz
    exact hzu ▸ z.2

/-- Positive two-tier witness: `twoTierSpiderGraph` (`C₁ = 5, C₂ = 2, ℓ = 2, r = 1`) admits a
valid two-tier connected `Finpartition` with at most one part of cardinality exceeding `4`. -/
theorem exists_finpartition_twoTier_spider :
    ∃ P : Finpartition (Finset.univ : Finset (Fin 8)),
      (∀ A ∈ P.parts, (twoTierSpiderGraph.induce (A : Set (Fin 8))).Connected ∧
        2 ≤ A.card ∧ A.card ≤ 5 * 2) ∧
      (P.parts.filter fun A : Finset (Fin 8) ↦ 2 * 2 < A.card).card ≤ 1 := by
  have hdeg : ∀ v : Fin 8, twoTierSpiderGraph.degree v ≤ 5 := by
    intro v
    fin_cases v <;> decide
  have hhigh : (Finset.univ.filter fun v : Fin 8 ↦ 2 < twoTierSpiderGraph.degree v).card ≤ 1 := by
    decide
  exact isTree_twoTierSpiderGraph.exists_finpartition_twoTier
    (C₁ := 5) (C₂ := 2) (ℓ := 2) (r := 1) (by omega) (by omega) (by omega)
    (by decide) hdeg hhigh

/-- Sharpness witness for `r`: lowering `r` from `1` to `0` on `twoTierSpiderGraph`
(`C₁ = 5, C₂ = 2, ℓ = 2`) makes the two-tier partition impossible, because the four leaves
`1, 2, 3, 4` force the part containing `0` to have cardinality at least `5 > 2 * 2`. -/
theorem not_exists_finpartition_twoTier_spider_zero :
    ¬ ∃ P : Finpartition (Finset.univ : Finset (Fin 8)),
      (∀ A ∈ P.parts, (twoTierSpiderGraph.induce (A : Set (Fin 8))).Connected ∧
        2 ≤ A.card ∧ A.card ≤ 5 * 2) ∧
      (P.parts.filter fun A : Finset (Fin 8) ↦ 2 * 2 < A.card).card ≤ 0 := by
  rintro ⟨P, hP_props, hP_high⟩
  obtain ⟨A, ⟨hA, h0A⟩, _⟩ := P.existsUnique_mem (Finset.mem_univ (0 : Fin 8))
  have hleaf_in_A : ∀ x : Fin 8, (∀ y : Fin 8, twoTierSpiderGraph.Adj x y → y = 0) → x ∈ A := by
    intro x hx_adj
    obtain ⟨B, ⟨hB, hxB⟩, _⟩ := P.existsUnique_mem (Finset.mem_univ x)
    obtain ⟨hB_conn, hB_ge, _⟩ := hP_props B hB
    have h0B : (0 : Fin 8) ∈ B := exists_unique_adj_mem_of_connected_card hB_conn hB_ge hxB hx_adj
    have hAB : A = B := by
      by_contra hne
      exact Finset.disjoint_left.mp (P.disjoint hA hB hne) h0A h0B
    exact hAB ▸ hxB
  have hsub : ({0, 1, 2, 3, 4} : Finset (Fin 8)) ⊆ A := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact h0A
    · exact hleaf_in_A 1 (by decide)
    · exact hleaf_in_A 2 (by decide)
    · exact hleaf_in_A 3 (by decide)
    · exact hleaf_in_A 4 (by decide)
  have hA_card : 5 ≤ A.card := by
    have h5 : ({0, 1, 2, 3, 4} : Finset (Fin 8)).card = 5 := by decide
    exact h5 ▸ Finset.card_le_card hsub
  have hA_filt : A ∈ P.parts.filter (fun B : Finset (Fin 8) ↦ 2 * 2 < B.card) :=
    Finset.mem_filter.mpr ⟨hA, by omega⟩
  have hpos := Finset.card_pos.mpr ⟨A, hA_filt⟩
  omega

/-- Positive witness on `starGraph (0 : Fin 5)` with `C₁ = 4, C₂ = 2, ℓ = 2, r = 1`. -/
theorem exists_finpartition_twoTier_starGraph_five :
    ∃ P : Finpartition (Finset.univ : Finset (Fin 5)),
      (∀ A ∈ P.parts, ((starGraph (0 : Fin 5)).induce (A : Set (Fin 5))).Connected ∧
        2 ≤ A.card ∧ A.card ≤ 4 * 2) ∧
      (P.parts.filter fun A : Finset (Fin 5) ↦ 2 * 2 < A.card).card ≤ 1 := by
  have hT : (starGraph (0 : Fin 5)).IsTree := isTree_starGraph 0
  have hdeg : ∀ v : Fin 5, (starGraph (0 : Fin 5)).degree v ≤ 4 := by
    intro v
    fin_cases v <;> decide
  have hhigh :
      (Finset.univ.filter fun v : Fin 5 ↦ 2 < (starGraph (0 : Fin 5)).degree v).card ≤ 1 := by
    decide
  exact hT.exists_finpartition_twoTier (C₁ := 4) (C₂ := 2) (ℓ := 2) (r := 1)
    (by omega) (by omega) (by omega) (by decide) hdeg hhigh

/-- Sharpness witness for `r` on `starGraph (0 : Fin 5)`: lowering `r` from `1` to `0` fails
because every connected subset of order at least `2` must contain the center `0`, forcing the sole
part to be `Finset.univ` of cardinality `5 > 2 * 2`. -/
theorem not_exists_finpartition_twoTier_starGraph_five_zero :
    ¬ ∃ P : Finpartition (Finset.univ : Finset (Fin 5)),
      (∀ A ∈ P.parts, ((starGraph (0 : Fin 5)).induce (A : Set (Fin 5))).Connected ∧
        2 ≤ A.card ∧ A.card ≤ 4 * 2) ∧
      (P.parts.filter fun A : Finset (Fin 5) ↦ 2 * 2 < A.card).card ≤ 0 := by
  rintro ⟨P, hP_props, hP_high⟩
  obtain ⟨A, ⟨hA, h0A⟩, _⟩ := P.existsUnique_mem (Finset.mem_univ (0 : Fin 5))
  have hsub : (Finset.univ : Finset (Fin 5)) ⊆ A := by
    intro x _
    by_cases hx : x = 0
    · exact hx ▸ h0A
    · obtain ⟨B, ⟨hB, hxB⟩, _⟩ := P.existsUnique_mem (Finset.mem_univ x)
      obtain ⟨hB_conn, hB_ge, _⟩ := hP_props B hB
      have h0B : (0 : Fin 5) ∈ B :=
        exists_unique_adj_mem_of_connected_card hB_conn hB_ge hxB fun y hy ↦ by
          rw [starGraph_adj] at hy
          exact hy.2.resolve_left hx
      have hAB : A = B := by
        by_contra hne
        exact Finset.disjoint_left.mp (P.disjoint hA hB hne) h0A h0B
      exact hAB ▸ hxB
  have hA_eq : A = Finset.univ := Finset.eq_univ_iff_forall.mpr fun x ↦ hsub (Finset.mem_univ x)
  have hA_filt : A ∈ P.parts.filter (fun B : Finset (Fin 5) ↦ 2 * 2 < B.card) :=
    Finset.mem_filter.mpr ⟨hA, by rw [hA_eq]; decide⟩
  have hpos := Finset.card_pos.mpr ⟨A, hA_filt⟩
  omega

/-- Sharpness witness for `1 ≤ C₂`: on the 1-vertex tree `pathGraph 1` with `C₁ = 1, ℓ = 1,
r = 0`, setting `C₂ = 0` violates the two-tier bound since its sole part has size `1 > 0 * 1`. -/
theorem not_exists_finpartition_twoTier_pathGraph_one_zero :
    ¬ ∃ P : Finpartition (Finset.univ : Finset (Fin 1)),
      (∀ A ∈ P.parts, ((pathGraph 1).induce (A : Set (Fin 1))).Connected ∧
        1 ≤ A.card ∧ A.card ≤ 1 * 1) ∧
      (P.parts.filter fun A : Finset (Fin 1) ↦ 0 * 1 < A.card).card ≤ 0 := by
  rintro ⟨P, _, hP_high⟩
  obtain ⟨A, ⟨hA, _⟩, _⟩ := P.existsUnique_mem (Finset.mem_univ (0 : Fin 1))
  have hA_ne : A.Nonempty := P.nonempty_of_mem_parts hA
  have hA_filt : A ∈ P.parts.filter (fun B : Finset (Fin 1) ↦ 0 * 1 < B.card) :=
    Finset.mem_filter.mpr ⟨hA, by simpa using hA_ne.card_pos⟩
  have hpos := Finset.card_pos.mpr ⟨A, hA_filt⟩
  omega

/-- Sharpness witness for `1 ≤ ℓ`: on `pathGraph 2` with `C₁ = 1, C₂ = 1, r = 0`, setting `ℓ = 0`
causes every nonempty part to satisfy `1 * 0 < A.card`, contradicting `r = 0`. -/
theorem not_exists_finpartition_twoTier_pathGraph_two_ell_zero :
    ¬ ∃ P : Finpartition (Finset.univ : Finset (Fin 2)),
      (∀ A ∈ P.parts, ((pathGraph 2).induce (A : Set (Fin 2))).Connected ∧
        0 ≤ A.card ∧ A.card ≤ 1 * 0) ∧
      (P.parts.filter fun A : Finset (Fin 2) ↦ 1 * 0 < A.card).card ≤ 0 := by
  rintro ⟨P, hP_props, _⟩
  obtain ⟨A, ⟨hA, _⟩, _⟩ := P.existsUnique_mem (Finset.mem_univ (0 : Fin 2))
  have hA_ne := P.nonempty_of_mem_parts hA
  have hA_le := (hP_props A hA).2.2
  have hpos := hA_ne.card_pos
  omega

end Witnesses

end SimpleGraph
