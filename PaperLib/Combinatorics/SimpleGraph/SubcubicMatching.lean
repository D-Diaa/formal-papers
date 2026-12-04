module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Matching
public import Mathlib.Data.Rat.Defs
public import PaperLib.Combinatorics.SimpleGraph.GallaiEdmonds

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Munaro's Matching Lower Bound for Triangle-Free Subcubic Graphs

This module proves Andrea Munaro's sharp matching lower bound for finite triangle-free subcubic
graphs under standard Lean axioms using the Gallai–Edmonds structure theorem: every finite
triangle-free simple graph `G` of maximum degree at most `3` satisfies
`3 * |E(G)| ≤ 10 * ν(G)`, equivalently
`2 * ν(G) ≥ (9 / 10) * n₃ + (3 / 5) * n₂ + (3 / 10) * n₁`,
where `nᵢ` is the number of vertices of degree `i` and `ν(G)` is the maximum matching size.

## Main results

- `PaperLib.SimpleGraph.three_mul_edge_le_five_mul_maxMatchedOn_of_subcubic_triangleFree`:
  `3 * G.edgeFinset.card ≤ 5 * G.maxMatchedOn Finset.univ` for triangle-free subcubic `G`.
- `PaperLib.SimpleGraph.exists_isMatching_three_mul_edge_le_ten_mul_ncard`:
  existence of a matching `M : G.Subgraph` with `3 * G.edgeFinset.card ≤ 10 * M.edgeSet.ncard`.
- `PaperLib.SimpleGraph.munaro_degree_count_bound`:
  the degree-count form
  `(9 / 10 : ℚ) * n₃ + (3 / 5) * n₂ + (3 / 10) * n₁ ≤ (2 * M.edgeSet.ncard : ℚ)` for any maximum
  matching `M` (expressed via `∀ M', M'.IsMatching → M'.edgeSet.ncard ≤ M.edgeSet.ncard`).

## References

- A. Munaro, *On line graphs of subcubic triangle-free graphs*, Discrete Mathematics **340** (2017),
  no. 6, 1210–1226, doi:10.1016/j.disc.2017.01.006.
-/

public section

namespace PaperLib.SimpleGraph

open Finset

section Munaro

variable {V : Type*}

/-- Ordered adjacent pairs `(u, v) ∈ S × T` in `G`. -/
private def orderedAdjCount (G : _root_.SimpleGraph V) [DecidableRel G.Adj]
    (S T : Finset V) : ℕ :=
  ((S ×ˢ T).filter fun p ↦ G.Adj p.1 p.2).card

private lemma orderedAdjCount_comm (G : _root_.SimpleGraph V) [DecidableRel G.Adj]
    (S T : Finset V) : orderedAdjCount G S T = orderedAdjCount G T S := by
  unfold orderedAdjCount
  refine Finset.card_bij (fun p _ ↦ (p.2, p.1)) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_product] at hp ⊢
    exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2.symm⟩
  · intro p₁ _ p₂ _ h
    exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_product] at hp
    exact ⟨(p.2, p.1), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp.1.2, hp.1.1⟩,
      hp.2.symm⟩, rfl⟩

private lemma orderedAdjCount_eq_sum (G : _root_.SimpleGraph V) [DecidableRel G.Adj]
    (S T : Finset V) :
    orderedAdjCount G S T = ∑ u ∈ S, (T.filter fun v ↦ G.Adj u v).card := by
  unfold orderedAdjCount
  rw [Finset.card_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [Finset.card_filter]

private lemma orderedAdjCount_univ_left [Fintype V] (G : _root_.SimpleGraph V)
    [DecidableRel G.Adj] (S : Finset V) :
    orderedAdjCount G S Finset.univ = ∑ u ∈ S, G.degree u := by
  classical
  rw [orderedAdjCount_eq_sum]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [← _root_.SimpleGraph.card_neighborFinset_eq_degree]
  congr 1
  ext v
  simp [_root_.SimpleGraph.mem_neighborFinset]

private lemma orderedAdjCount_univ_univ [Fintype V] (G : _root_.SimpleGraph V)
    [DecidableRel G.Adj] :
    orderedAdjCount G Finset.univ Finset.univ = 2 * G.edgeFinset.card := by
  classical
  rw [orderedAdjCount_univ_left, _root_.SimpleGraph.sum_degrees_eq_twice_card_edges]

private lemma orderedAdjCount_union_right [DecidableEq V] (G : _root_.SimpleGraph V)
    [DecidableRel G.Adj] (S T₁ T₂ : Finset V) (hd : Disjoint T₁ T₂) :
    orderedAdjCount G S (T₁ ∪ T₂) = orderedAdjCount G S T₁ + orderedAdjCount G S T₂ := by
  rw [orderedAdjCount_eq_sum, orderedAdjCount_eq_sum, orderedAdjCount_eq_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [Finset.filter_union, Finset.card_union_of_disjoint]
  exact Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hd

private lemma orderedAdjCount_biUnion_right [DecidableEq V] {ι : Type*}
    (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (I : Finset ι)
    (f : ι → Finset V) (hd : (I : Set ι).PairwiseDisjoint f) :
    orderedAdjCount G S (I.biUnion f) = ∑ i ∈ I, orderedAdjCount G S (f i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp [orderedAdjCount]
  | @insert a s ha ih =>
    rw [Finset.biUnion_insert, orderedAdjCount_union_right, Finset.sum_insert ha]
    · rw [ih (hd.subset (Finset.subset_insert a s))]
    · rw [Finset.disjoint_left]
      intro x hxa hxs
      rcases Finset.mem_biUnion.mp hxs with ⟨b, hb, hxb⟩
      exact Finset.disjoint_left.mp
        (hd (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem hb) (fun h ↦ ha (h ▸ hb)))
        hxa hxb

private lemma orderedAdjCount_union_left [DecidableEq V] (G : _root_.SimpleGraph V)
    [DecidableRel G.Adj] (S₁ S₂ T : Finset V) (hd : Disjoint S₁ S₂) :
    orderedAdjCount G (S₁ ∪ S₂) T = orderedAdjCount G S₁ T + orderedAdjCount G S₂ T := by
  rw [orderedAdjCount_comm, orderedAdjCount_union_right _ _ _ _ hd,
    orderedAdjCount_comm G T S₁, orderedAdjCount_comm G T S₂]

private lemma orderedAdjCount_biUnion_left [DecidableEq V] {ι : Type*}
    (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (I : Finset ι) (f : ι → Finset V)
    (T : Finset V) (hd : (I : Set ι).PairwiseDisjoint f) :
    orderedAdjCount G (I.biUnion f) T = ∑ i ∈ I, orderedAdjCount G (f i) T := by
  rw [orderedAdjCount_comm, orderedAdjCount_biUnion_right G T I f hd]
  refine Finset.sum_congr rfl fun i _ ↦ orderedAdjCount_comm G T (f i)

private lemma orderedAdjCount_eq_zero_of_no_adj (G : _root_.SimpleGraph V)
    [DecidableRel G.Adj] {S T : Finset V} (h : ∀ u ∈ S, ∀ v ∈ T, ¬ G.Adj u v) :
    orderedAdjCount G S T = 0 := by
  rw [orderedAdjCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro p hp
  rw [Finset.mem_product] at hp
  exact h p.1 hp.1 p.2 hp.2

private lemma even_orderedAdjCount_self (G : _root_.SimpleGraph V)
    [DecidableRel G.Adj] (S : Finset V) :
    Even (orderedAdjCount G S S) := by
  classical
  let H : _root_.SimpleGraph S := G.induce (S : Set V)
  have hcard : orderedAdjCount G S S = ∑ u : S, H.degree u := by
    rw [orderedAdjCount_eq_sum]
    rw [← Finset.sum_attach S]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [← _root_.SimpleGraph.card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun v hv ↦ ⟨v, (Finset.mem_filter.mp hv).1⟩) ?_ ?_ ?_
    · intro v hv
      simp only [Finset.mem_filter] at hv
      exact (_root_.SimpleGraph.mem_neighborFinset H u ⟨v, hv.1⟩).mpr hv.2
    · intro v₁ _ v₂ _ h
      exact congrArg Subtype.val h
    · intro v hv
      have hadj : G.Adj u.1 v.1 := (_root_.SimpleGraph.mem_neighborFinset H u v).mp hv
      exact ⟨v.1, Finset.mem_filter.mpr ⟨v.2, hadj⟩, Subtype.eta v v.2⟩
  rw [hcard, _root_.SimpleGraph.sum_degrees_eq_twice_card_edges]
  exact even_two_mul _

/-- Mantel's bound for `5` vertices: a triangle-free graph on `5` vertices has at most `12`
ordered adjacent pairs (at most `6` edges). -/
private lemma orderedAdjCount_le_twelve_of_card_five
    {G : _root_.SimpleGraph V} [DecidableRel G.Adj] (htf : G.CliqueFree 3)
    {K : Finset V} (hK : K.card = 5) :
    orderedAdjCount G K K ≤ 12 := by
  classical
  have hsum_adj : ∀ u ∈ K, ∀ v ∈ K, G.Adj u v →
      (K.filter fun w ↦ G.Adj u w).card + (K.filter fun w ↦ G.Adj v w).card ≤ 5 := by
    intro u hu v hv huv
    have hdisj : Disjoint (K.filter fun w ↦ G.Adj u w) (K.filter fun w ↦ G.Adj v w) := by
      rw [Finset.disjoint_left]
      intro w hwu hwv
      have hw1 := (Finset.mem_filter.mp hwu).2
      have hw2 := (Finset.mem_filter.mp hwv).2
      exact htf {u, v, w} (by
        refine ⟨?_, ?_⟩
        · intro x hx y hy hxy
          simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
          rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
          · exact (hxy rfl).elim
          · exact huv
          · exact hw1
          · exact huv.symm
          · exact (hxy rfl).elim
          · exact hw2
          · exact hw1.symm
          · exact hw2.symm
          · exact (hxy rfl).elim
        · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
          · simp [G.ne_of_adj hw2]
          · simp [G.ne_of_adj huv, G.ne_of_adj hw1])
    calc (K.filter fun w ↦ G.Adj u w).card + (K.filter fun w ↦ G.Adj v w).card
        = ((K.filter fun w ↦ G.Adj u w) ∪ (K.filter fun w ↦ G.Adj v w)).card :=
          (Finset.card_union_of_disjoint hdisj).symm
      _ ≤ K.card := Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _)
          (Finset.filter_subset _ _))
      _ = 5 := hK
  have hdeg_le : ∀ u ∈ K, (K.filter fun w ↦ G.Adj u w).card ≤ 4 := by
    intro u hu
    have hsub : (K.filter fun w ↦ G.Adj u w) ⊆ K.erase u := fun w hw ↦
      Finset.mem_erase.mpr ⟨(G.ne_of_adj (Finset.mem_filter.mp hw).2).symm,
        (Finset.mem_filter.mp hw).1⟩
    have h := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hu, hK] at h
    exact h
  rw [orderedAdjCount_eq_sum]
  by_cases hall : ∀ u ∈ K, (K.filter fun w ↦ G.Adj u w).card ≤ 2
  · calc ∑ u ∈ K, (K.filter fun w ↦ G.Adj u w).card
        ≤ ∑ _u ∈ K, 2 := Finset.sum_le_sum fun u hu ↦ hall u hu
      _ = 10 := by rw [Finset.sum_const, hK]; rfl
      _ ≤ 12 := by omega
  · push Not at hall
    obtain ⟨u, huK, hu3⟩ := hall
    let Nu := K.filter fun w ↦ G.Adj u w
    have hu_not_Nu : u ∉ Nu := fun h ↦ G.ne_of_adj (Finset.mem_filter.mp h).2 rfl
    have hNu_le : Nu.card ≤ 4 := hdeg_le u huK
    have hNu_sub : Nu ⊆ K := Finset.filter_subset _ _
    have hrest_card : (K \ insert u Nu).card = 4 - Nu.card := by
      have hsub : insert u Nu ⊆ K := Finset.insert_subset huK hNu_sub
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub,
        Finset.card_insert_of_notMem hu_not_Nu, hK]
      omega
    have hsplit : ∑ v ∈ K, (K.filter fun w ↦ G.Adj v w).card =
        (K.filter fun w ↦ G.Adj u w).card +
        ∑ v ∈ Nu, (K.filter fun w ↦ G.Adj v w).card +
        ∑ v ∈ K \ insert u Nu, (K.filter fun w ↦ G.Adj v w).card := by
      have hsub : insert u Nu ⊆ K := Finset.insert_subset huK hNu_sub
      rw [← Finset.sum_sdiff hsub, Finset.sum_insert hu_not_Nu]
      ring
    rw [hsplit]
    have hNu_deg : ∀ v ∈ Nu, (K.filter fun w ↦ G.Adj v w).card ≤ 5 - Nu.card := by
      intro v hv
      have h := hsum_adj u huK v (hNu_sub hv) (Finset.mem_filter.mp hv).2
      change Nu.card + (K.filter fun w ↦ G.Adj v w).card ≤ 5 at h
      omega
    have hsum_Nu : ∑ v ∈ Nu, (K.filter fun w ↦ G.Adj v w).card ≤ Nu.card * (5 - Nu.card) := by
      calc ∑ v ∈ Nu, (K.filter fun w ↦ G.Adj v w).card
          ≤ ∑ _v ∈ Nu, (5 - Nu.card) := Finset.sum_le_sum hNu_deg
        _ = Nu.card * (5 - Nu.card) := by rw [Finset.sum_const, smul_eq_mul]
    have hrest_deg : ∀ v ∈ K \ insert u Nu, (K.filter fun w ↦ G.Adj v w).card ≤ 3 := by
      intro v hv
      have hvK : v ∈ K := (Finset.mem_sdiff.mp hv).1
      have hv_not : v ∉ insert u Nu := (Finset.mem_sdiff.mp hv).2
      have hvu : v ≠ u := fun h ↦ hv_not (Finset.mem_insert.mpr (Or.inl h))
      have hv_nadj : ¬ G.Adj u v := fun h ↦
        hv_not (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hvK, h⟩))
      have hsub : (K.filter fun w ↦ G.Adj v w) ⊆ (K.erase v).erase u := by
        intro w hw
        have hwK := (Finset.mem_filter.mp hw).1
        have hwv := (Finset.mem_filter.mp hw).2
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨(G.ne_of_adj hwv).symm, hwK⟩⟩
        intro hwu
        rw [hwu] at hwv
        exact hv_nadj hwv.symm
      have h := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hvu.symm, huK⟩),
        Finset.card_erase_of_mem hvK, hK] at h
      exact h
    have hsum_rest : ∑ v ∈ K \ insert u Nu, (K.filter fun w ↦ G.Adj v w).card ≤
        (4 - Nu.card) * 3 := by
      calc ∑ v ∈ K \ insert u Nu, (K.filter fun w ↦ G.Adj v w).card
          ≤ ∑ _v ∈ K \ insert u Nu, 3 := Finset.sum_le_sum hrest_deg
        _ = (4 - Nu.card) * 3 := by rw [Finset.sum_const, hrest_card, smul_eq_mul]
    have hu3' : 3 ≤ Nu.card := hu3
    change Nu.card + _ + _ ≤ 12
    have hcard_cases : Nu.card = 3 ∨ Nu.card = 4 := by omega
    rcases hcard_cases with h3 | h4
    · rw [h3] at hsum_Nu hsum_rest ⊢; omega
    · rw [h4] at hsum_Nu hsum_rest ⊢; omega

/-- Key odd-component inequality for Munaro's bound: for any odd-sized vertex subset `K` of a
triangle-free subcubic graph `G`, `9 * e(K, K) ≤ 30 * |K| - 30 + 2 * e(A, K)`. -/
private lemma odd_component_munaro_ineq [Fintype V] {G : _root_.SimpleGraph V}
    [DecidableRel G.Adj] (hdeg : ∀ v : V, G.degree v ≤ 3) (htf : G.CliqueFree 3)
    {A K : Finset V} (hd : Disjoint A K) (hodd : Odd K.card)
    (hclosed : ∀ u ∈ K, ∀ v : V, G.Adj u v → v ∈ K ∨ v ∈ A) :
    9 * orderedAdjCount G K K ≤ 30 * K.card - 30 + 2 * orderedAdjCount G A K := by
  classical
  have hsum_K : orderedAdjCount G K K + orderedAdjCount G A K ≤ 3 * K.card := by
    have hKA : orderedAdjCount G K (K ∪ A) = orderedAdjCount G K K + orderedAdjCount G K A :=
      orderedAdjCount_union_right G K K A hd.symm
    rw [orderedAdjCount_comm G K A] at hKA
    rw [← hKA]
    have hsub : orderedAdjCount G K (K ∪ A) = orderedAdjCount G K Finset.univ := by
      rw [orderedAdjCount_eq_sum, orderedAdjCount_eq_sum]
      refine Finset.sum_congr rfl fun u hu ↦ ?_
      congr 1
      ext v
      simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨hclosed u hu v h, h⟩⟩
    rw [hsub, orderedAdjCount_univ_left]
    calc ∑ u ∈ K, G.degree u ≤ ∑ _u ∈ K, 3 := Finset.sum_le_sum fun u _ ↦ hdeg u
      _ = 3 * K.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  set s := K.card
  set e := orderedAdjCount G K K
  set b := orderedAdjCount G A K
  have hs_pos : 1 ≤ s := hodd.pos
  by_cases hbig : 30 ≤ 3 * s + 11 * b
  · omega
  · have heven : Even e := even_orderedAdjCount_self G K
    rcases hodd with ⟨k, hk⟩
    have hcases : s = 1 ∨ s = 3 ∨ s = 5 ∨ (s = 7 ∧ b = 0) ∨ (s = 9 ∧ b = 0) := by omega
    rcases hcases with hs1 | hs3 | hs5 | ⟨hs7, hb0⟩ | ⟨hs9, hb0⟩
    · have he0 : e = 0 := by
        obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hs1
        change orderedAdjCount G {x} {x} = 0
        rw [orderedAdjCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro p hp
        simp only [Finset.mem_product, Finset.mem_singleton] at hp
        rw [hp.1, hp.2]
        exact fun h ↦ G.ne_of_adj h rfl
      omega
    · have he4 : e ≤ 4 := by
        have hnot6 : ¬ (6 ≤ e) := by
          intro h6
          have hle : e ≤ s * (s - 1) := by
            change orderedAdjCount G K K ≤ s * (s - 1)
            rw [orderedAdjCount_eq_sum]
            calc ∑ u ∈ K, (K.filter fun w ↦ G.Adj u w).card
                ≤ ∑ u ∈ K, (K.erase u).card := Finset.sum_le_sum fun u _ ↦
                  Finset.card_le_card fun w hw ↦
                    Finset.mem_erase.mpr ⟨(G.ne_of_adj (Finset.mem_filter.mp hw).2).symm,
                      (Finset.mem_filter.mp hw).1⟩
              _ = ∑ _u ∈ K, (s - 1) := Finset.sum_congr rfl fun u hu ↦
                  Finset.card_erase_of_mem hu
              _ = s * (s - 1) := by rw [Finset.sum_const, smul_eq_mul]
          rw [hs3] at hle
          have he6 : e = 6 := by omega
          refine htf K ⟨?_, hs3⟩
          intro u hu v hv huv
          by_contra hna
          have hsub : (K.filter fun w ↦ G.Adj u w) ⊆ (K.erase u).erase v := fun w hw ↦
            Finset.mem_erase.mpr ⟨fun h ↦ hna (h ▸ (Finset.mem_filter.mp hw).2),
              Finset.mem_erase.mpr ⟨(G.ne_of_adj (Finset.mem_filter.mp hw).2).symm,
                (Finset.mem_filter.mp hw).1⟩⟩
          have hcu : (K.filter fun w ↦ G.Adj u w).card ≤ 1 := by
            have hc := Finset.card_le_card hsub
            have hK3 : K.card = 3 := hs3
            rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨huv.symm, hv⟩),
              Finset.card_erase_of_mem hu, hK3] at hc
            exact hc
          have hsum_le : e ≤ 1 + (s - 1) * (s - 1) := by
            change orderedAdjCount G K K ≤ 1 + (s - 1) * (s - 1)
            rw [orderedAdjCount_eq_sum, ← Finset.add_sum_erase _ _ hu]
            have hrest : ∑ x ∈ K.erase u, (K.filter fun w ↦ G.Adj x w).card ≤
                (s - 1) * (s - 1) := by
              calc ∑ x ∈ K.erase u, (K.filter fun w ↦ G.Adj x w).card
                  ≤ ∑ x ∈ K.erase u, (K.erase x).card := Finset.sum_le_sum fun x _ ↦
                    Finset.card_le_card fun w hw ↦
                      Finset.mem_erase.mpr ⟨(G.ne_of_adj (Finset.mem_filter.mp hw).2).symm,
                        (Finset.mem_filter.mp hw).1⟩
                _ = ∑ _x ∈ K.erase u, (s - 1) := Finset.sum_congr rfl fun x hx ↦
                    Finset.card_erase_of_mem (Finset.mem_of_mem_erase hx)
                _ = (s - 1) * (s - 1) := by
                    rw [Finset.sum_const, Finset.card_erase_of_mem hu, smul_eq_mul]
            omega
          rw [hs3] at hsum_le
          omega
        rcases heven with ⟨r, hr⟩
        omega
      omega
    · have he12 : e ≤ 12 := orderedAdjCount_le_twelve_of_card_five htf hs5
      omega
    · rcases heven with ⟨r, hr⟩
      omega
    · rcases heven with ⟨r, hr⟩
      omega

/-- **Munaro's Matching Lower Bound** (in terms of `maxMatchedOn`): every finite triangle-free
subcubic simple graph `G` satisfies `3 * |E(G)| ≤ 5 * G.maxMatchedOn Finset.univ`. -/
theorem three_mul_edge_le_five_mul_maxMatchedOn_of_subcubic_triangleFree [Fintype V]
    {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : ∀ v : V, G.degree v ≤ 3) (htf : G.CliqueFree 3) :
    3 * G.edgeFinset.card ≤ 5 * G.maxMatchedOn Finset.univ := by
  classical
  have hprops := G.gallaiEdmondsComps_props Finset.univ
  have hstruct := G.gallai_edmonds_structure Finset.univ
  set A : Finset V := G.gallaiEdmondsA Finset.univ
  set D : Finset V := G.gallaiEdmondsD Finset.univ
  set Comps : Finset (Finset V) := G.gallaiEdmondsComps Finset.univ
  set C : Finset V := Finset.univ \ (D ∪ A)
  have hdisj_DA : Disjoint D A := G.disjoint_gallaiEdmondsD_gallaiEdmondsA Finset.univ
  have hdisj_C_DA : Disjoint C (D ∪ A) := Finset.disjoint_sdiff.symm
  have hdisj_CD : Disjoint C D := Disjoint.mono_right Finset.subset_union_left hdisj_C_DA
  have hdisj_CA : Disjoint C A := Disjoint.mono_right Finset.subset_union_right hdisj_C_DA
  have huniv : A ∪ C ∪ D = Finset.univ := by
    ext v
    simp only [C, Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and]
    tauto
  have hcard_univ : A.card + C.card + D.card = Fintype.card V := by
    rw [← Finset.card_union_of_disjoint hdisj_CA.symm,
      ← Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdisj_DA.symm, hdisj_CD⟩),
      huniv, Finset.card_univ]
  have hD_card : D.card = ∑ K ∈ Comps, K.card := by
    rw [← hprops.2.2.2, Finset.card_biUnion hprops.2.2.1]
    rfl
  have hno_CK : ∀ K ∈ Comps, ∀ u ∈ K, ∀ v ∈ C, ¬ G.Adj u v := by
    intro K hK u hu v hv huv
    have huD : u ∈ D := (hprops.1 K hK).2.1 hu
    have hv_not : v ∉ D ∪ A := (Finset.mem_sdiff.mp hv).2
    have hvA : v ∈ A :=
      (_root_.SimpleGraph.mem_gallaiEdmondsA).mpr
        ⟨Finset.mem_univ v, fun h ↦ hv_not (Finset.mem_union_left _ h), u, huD, huv⟩
    exact hv_not (Finset.mem_union_right _ hvA)
  have hclosed_K : ∀ K ∈ Comps, ∀ u ∈ K, ∀ v : V, G.Adj u v → v ∈ K ∨ v ∈ A := by
    intro K hK u hu v huv
    by_cases hvD : v ∈ D
    · exact Or.inl (hprops.2.1 K hK u hu v hvD huv)
    · exact Or.inr ((_root_.SimpleGraph.mem_gallaiEdmondsA).mpr
        ⟨Finset.mem_univ v, hvD, u, (hprops.1 K hK).2.1 hu, huv⟩)
  have hno_KK : ∀ K₁ ∈ Comps, ∀ K₂ ∈ Comps, K₁ ≠ K₂ →
      orderedAdjCount G K₁ K₂ = 0 := by
    intro K₁ hK₁ K₂ hK₂ hne
    refine orderedAdjCount_eq_zero_of_no_adj G fun u hu v hv huv ↦ ?_
    have hv₁ : v ∈ K₁ := hprops.2.1 K₁ hK₁ u hu v ((hprops.1 K₂ hK₂).2.1 hv) huv
    exact Finset.disjoint_left.mp (hprops.2.2.1 hK₁ hK₂ hne) hv₁ hv
  have hdeg_A : orderedAdjCount G A A + orderedAdjCount G A C +
      ∑ K ∈ Comps, orderedAdjCount G A K ≤ 3 * A.card := by
    have hbi := orderedAdjCount_biUnion_right G A Comps id hprops.2.2.1
    rw [hprops.2.2.2] at hbi
    change orderedAdjCount G A D = ∑ K ∈ Comps, orderedAdjCount G A K at hbi
    rw [← hbi, add_assoc,
      ← orderedAdjCount_union_right G A C D hdisj_CD,
      ← orderedAdjCount_union_right G A A (C ∪ D)
        (Finset.disjoint_union_right.mpr ⟨hdisj_CA.symm, hdisj_DA.symm⟩)]
    have hACD : A ∪ (C ∪ D) = Finset.univ := by rw [← Finset.union_assoc, huniv]
    rw [hACD, orderedAdjCount_univ_left]
    calc ∑ a ∈ A, G.degree a ≤ ∑ _a ∈ A, 3 := Finset.sum_le_sum fun a _ ↦ hdeg a
      _ = 3 * A.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hdeg_C : orderedAdjCount G C C + orderedAdjCount G A C ≤ 3 * C.card := by
    rw [orderedAdjCount_comm G A C, ← orderedAdjCount_union_right G C C A hdisj_CA]
    have hCA_eq : orderedAdjCount G C (C ∪ A) = orderedAdjCount G C Finset.univ := by
      rw [← huniv, orderedAdjCount_union_right G C (A ∪ C) D
        (Finset.disjoint_union_left.mpr ⟨hdisj_DA.symm, hdisj_CD⟩)]
      have hCD0 : orderedAdjCount G C D = 0 := by
        rw [← hprops.2.2.2, orderedAdjCount_biUnion_right G C Comps id hprops.2.2.1]
        refine Finset.sum_eq_zero fun K hK ↦ ?_
        rw [orderedAdjCount_comm]
        exact orderedAdjCount_eq_zero_of_no_adj G (hno_CK K hK)
      rw [hCD0, add_zero, Finset.union_comm A C]
    rw [hCA_eq, orderedAdjCount_univ_left]
    calc ∑ c ∈ C, G.degree c ≤ ∑ _c ∈ C, 3 := Finset.sum_le_sum fun c _ ↦ hdeg c
      _ = 3 * C.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have htotal : orderedAdjCount G Finset.univ Finset.univ =
      orderedAdjCount G A A + 2 * orderedAdjCount G A C + orderedAdjCount G C C +
      ∑ K ∈ Comps, (2 * orderedAdjCount G A K + orderedAdjCount G K K) := by
    have hdisj_AC_D : Disjoint (A ∪ C) D :=
      Finset.disjoint_union_left.mpr ⟨hdisj_DA.symm, hdisj_CD⟩
    rw [← huniv, orderedAdjCount_union_left G (A ∪ C) D (A ∪ C ∪ D) hdisj_AC_D,
      orderedAdjCount_union_right G (A ∪ C) (A ∪ C) D hdisj_AC_D,
      orderedAdjCount_union_right G D (A ∪ C) D hdisj_AC_D,
      orderedAdjCount_union_left G A C (A ∪ C) hdisj_CA.symm,
      orderedAdjCount_union_right G A A C hdisj_CA.symm,
      orderedAdjCount_union_right G C A C hdisj_CA.symm,
      orderedAdjCount_union_right G D A C hdisj_CA.symm,
      orderedAdjCount_union_left G A C D hdisj_CA.symm]
    have hCD0 : orderedAdjCount G C D = 0 := by
      rw [← hprops.2.2.2, orderedAdjCount_biUnion_right G C Comps id hprops.2.2.1]
      refine Finset.sum_eq_zero fun K hK ↦ ?_
      rw [orderedAdjCount_comm]
      exact orderedAdjCount_eq_zero_of_no_adj G (hno_CK K hK)
    have hDC0 : orderedAdjCount G D C = 0 := by rw [orderedAdjCount_comm, hCD0]
    have hDD : orderedAdjCount G D D = ∑ K ∈ Comps, orderedAdjCount G K K := by
      rw [← hprops.2.2.2, orderedAdjCount_biUnion_left G Comps id _ hprops.2.2.1]
      refine Finset.sum_congr rfl fun K hK ↦ ?_
      change orderedAdjCount G K (Comps.biUnion id) = orderedAdjCount G K K
      rw [orderedAdjCount_biUnion_right G K Comps id hprops.2.2.1]
      exact Finset.sum_eq_single K (fun K' hK' hne ↦ hno_KK K hK K' hK' hne.symm)
        (fun h ↦ (h hK).elim)
    have hAD : orderedAdjCount G A D = ∑ K ∈ Comps, orderedAdjCount G A K := by
      rw [← hprops.2.2.2, orderedAdjCount_biUnion_right G A Comps id hprops.2.2.1]
      rfl
    have hDA : orderedAdjCount G D A = ∑ K ∈ Comps, orderedAdjCount G A K := by
      rw [orderedAdjCount_comm, hAD]
    have hCA : orderedAdjCount G C A = orderedAdjCount G A C := orderedAdjCount_comm G C A
    rw [hCD0, hDC0, hDD, hAD, hDA, hCA, Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  have hcomp_sum : ∑ K ∈ Comps, (9 * orderedAdjCount G K K) ≤
      ∑ K ∈ Comps, (30 * K.card - 30 + 2 * orderedAdjCount G A K) :=
    Finset.sum_le_sum fun K hK ↦
      odd_component_munaro_ineq hdeg htf (Disjoint.mono_right (hprops.1 K hK).2.1 hdisj_DA.symm)
        (hstruct.1 K hK) (hclosed_K K hK)
  have hcomp_rhs : ∑ K ∈ Comps, (30 * K.card - 30 + 2 * orderedAdjCount G A K) +
      30 * Comps.card = 30 * D.card + 2 * ∑ K ∈ Comps, orderedAdjCount G A K := by
    have hsub_eq : ∀ K ∈ Comps, 30 * K.card - 30 + 30 = 30 * K.card := fun K hK ↦ by
      have hpos : 1 ≤ K.card := (hstruct.1 K hK).pos
      omega
    calc ∑ K ∈ Comps, (30 * K.card - 30 + 2 * orderedAdjCount G A K) + 30 * Comps.card
        = ∑ K ∈ Comps, (30 * K.card - 30 + 2 * orderedAdjCount G A K) + ∑ _K ∈ Comps, 30 := by
          rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ = ∑ K ∈ Comps, (30 * K.card - 30 + 30 + 2 * orderedAdjCount G A K) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun K _ ↦ by ring
      _ = ∑ K ∈ Comps, (30 * K.card + 2 * orderedAdjCount G A K) :=
          Finset.sum_congr rfl fun K hK ↦ by rw [hsub_eq K hK]
      _ = 30 * D.card + 2 * ∑ K ∈ Comps, orderedAdjCount G A K := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hD_card]
  have h18 : 9 * orderedAdjCount G Finset.univ Finset.univ + 30 * Comps.card ≤
      60 * A.card + 30 * C.card + 30 * D.card := by
    have h9 : 9 * orderedAdjCount G Finset.univ Finset.univ =
        9 * orderedAdjCount G A A + 18 * orderedAdjCount G A C + 9 * orderedAdjCount G C C +
        18 * ∑ K ∈ Comps, orderedAdjCount G A K + ∑ K ∈ Comps, 9 * orderedAdjCount G K K := by
      rw [htotal]
      have hs1 : 9 * ∑ K ∈ Comps, (2 * orderedAdjCount G A K + orderedAdjCount G K K) =
          18 * ∑ K ∈ Comps, orderedAdjCount G A K + ∑ K ∈ Comps, 9 * orderedAdjCount G K K := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun K _ ↦ by ring
      linarith
    linarith
  rw [orderedAdjCount_univ_univ] at h18
  have hmax : Fintype.card V + A.card = G.maxMatchedOn Finset.univ + Comps.card := hstruct.2
  omega

/-- Bridge from `SimpleGraph.maxMatchedOn` to Mathlib's `SimpleGraph.Subgraph.IsMatching`. -/
private lemma exists_isMatching_two_mul_ncard_eq_maxMatchedOn [Fintype V]
    (G : _root_.SimpleGraph V) :
    ∃ M : G.Subgraph, M.IsMatching ∧ 2 * M.edgeSet.ncard = G.maxMatchedOn Finset.univ := by
  classical
  obtain ⟨m, hm, hmatched⟩ := G.exists_isMatchOn_maxMatchedOn Finset.univ
  let M : G.Subgraph :=
    { verts := {v : V | (m v).isSome}
      Adj := fun u v ↦ m u = some v
      adj_sub := fun {u v} h ↦ (hm.1 u v h).2.2
      edge_vert := fun {u v} h ↦ by simp [h]
      symm := ⟨fun {u v} h ↦ hm.2 u v h⟩ }
  have hM : M.IsMatching := by
    intro v hv
    rcases Option.isSome_iff_exists.mp hv with ⟨w, hw⟩
    refine ⟨w, hw, fun w' hw' ↦ Option.some.inj (Eq.trans (Eq.symm hw') hw)⟩
  refine ⟨M, hM, ?_⟩
  have hverts : M.verts.ncard = G.maxMatchedOn Finset.univ := by
    rw [← hmatched, _root_.SimpleGraph.matchedOn]
    have hset : M.verts = ((Finset.univ.filter fun v ↦ (m v).isSome) : Set V) := by
      ext v; simp [M]
    rw [hset, Set.ncard_coe_finset]
  have h2 : M.verts.ncard = 2 * M.edgeSet.ncard := by
    have hcard_verts : M.verts.ncard = (M.verts.toFinset).card := by
      rw [← Set.ncard_coe_finset, Set.coe_toFinset]
    have hcard_edges : M.edgeSet.ncard = (M.edgeSet.toFinset).card := by
      rw [← Set.ncard_coe_finset, Set.coe_toFinset]
    rw [hcard_verts, hcard_edges]
    let f : V → Sym2 V := fun v ↦ match m v with | some w => s(v, w) | none => s(v, v)
    have hmap : M.verts.toFinset.card =
        ∑ e ∈ M.edgeSet.toFinset, (M.verts.toFinset.filter fun v ↦ f v = e).card := by
      rw [← Finset.card_biUnion]
      · congr 1
        ext v
        simp only [Finset.mem_biUnion, Finset.mem_filter, Set.mem_toFinset]
        refine ⟨fun hv ↦ ?_, fun ⟨_, _, hv, _⟩ ↦ hv⟩
        rcases Option.isSome_iff_exists.mp hv with ⟨w, hw⟩
        refine ⟨s(v, w), ?_, hv, by simp [f, hw]⟩
        exact hw
      · intro e₁ _ e₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro v hv₁ hv₂
        exact hne ((Finset.mem_filter.mp hv₁).2.symm.trans (Finset.mem_filter.mp hv₂).2)
    rw [hmap]
    have hfib : ∀ e ∈ M.edgeSet.toFinset, (M.verts.toFinset.filter fun v ↦ f v = e).card = 2 := by
      intro e he
      have he' : e ∈ M.edgeSet := Set.mem_toFinset.mp he
      induction e using Sym2.ind with
      | _ u w =>
        have huw : m u = some w := he'
        have hwu : m w = some u := hm.2 u w huw
        have hne : u ≠ w := G.ne_of_adj (hm.1 u w huw).2.2
        have hEq : (M.verts.toFinset.filter fun v ↦ f v = s(u, w)) = {u, w} := by
          ext v
          simp only [Finset.mem_filter, Set.mem_toFinset, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hv, hfv⟩
            rcases Option.isSome_iff_exists.mp hv with ⟨z, hz⟩
            simp only [f, hz] at hfv
            rcases Sym2.eq_iff.mp hfv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact Or.inl rfl
            · exact Or.inr rfl
          · rintro (rfl | rfl)
            · exact ⟨by simp [M, huw], by simp [f, huw]⟩
            · exact ⟨by simp [M, hwu], by simp [f, hwu, Sym2.eq_swap]⟩
        rw [hEq, Finset.card_pair hne]
    rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, mul_comm]
  omega

/-- **Munaro's Matching Lower Bound**: every finite triangle-free subcubic simple graph `G`
admits a matching `M` with `3 * |E(G)| ≤ 10 * |E(M)|`. -/
theorem exists_isMatching_three_mul_edge_le_ten_mul_ncard [Fintype V]
    {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : ∀ v : V, G.degree v ≤ 3) (htf : G.CliqueFree 3) :
    ∃ M : G.Subgraph, M.IsMatching ∧ 3 * G.edgeFinset.card ≤ 10 * M.edgeSet.ncard := by
  obtain ⟨M, hM, hcard⟩ := exists_isMatching_two_mul_ncard_eq_maxMatchedOn G
  have h := three_mul_edge_le_five_mul_maxMatchedOn_of_subcubic_triangleFree hdeg htf
  exact ⟨M, hM, by omega⟩

/-- **Munaro's Matching Lower Bound (degree-count form)**: in any finite triangle-free subcubic
simple graph `G`, every maximum matching `M` satisfies
`(9 / 10) * n₃ + (3 / 5) * n₂ + (3 / 10) * n₁ ≤ 2 * |E(M)|`,
where `nᵢ` is the number of vertices of degree `i`. -/
theorem munaro_degree_count_bound [Fintype V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : ∀ v : V, G.degree v ≤ 3) (htf : G.CliqueFree 3) {M : G.Subgraph}
    (hmax : ∀ M' : G.Subgraph, M'.IsMatching → M'.edgeSet.ncard ≤ M.edgeSet.ncard) :
    (9 / 10 : ℚ) * ((Finset.univ.filter fun v ↦ G.degree v = 3).card : ℚ) +
      (3 / 5 : ℚ) * ((Finset.univ.filter fun v ↦ G.degree v = 2).card : ℚ) +
      (3 / 10 : ℚ) * ((Finset.univ.filter fun v ↦ G.degree v = 1).card : ℚ) ≤
      (2 * M.edgeSet.ncard : ℚ) := by
  obtain ⟨M₀, hM₀, hbound⟩ := exists_isMatching_three_mul_edge_le_ten_mul_ncard hdeg htf
  have hle : M₀.edgeSet.ncard ≤ M.edgeSet.ncard := hmax M₀ hM₀
  have h3E : 3 * G.edgeFinset.card ≤ 10 * M.edgeSet.ncard := by omega
  have hsum : 2 * G.edgeFinset.card =
      3 * (Finset.univ.filter fun v ↦ G.degree v = 3).card +
      2 * (Finset.univ.filter fun v ↦ G.degree v = 2).card +
      1 * (Finset.univ.filter fun v ↦ G.degree v = 1).card := by
    rw [← _root_.SimpleGraph.sum_degrees_eq_twice_card_edges]
    have hsplit : ∑ v : V, G.degree v =
        ∑ d ∈ Finset.range 4, ∑ v ∈ Finset.univ.filter (fun v ↦ G.degree v = d), G.degree v := by
      rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.range 4) (g := fun v ↦ G.degree v)
        (fun v _ ↦ Finset.mem_range.mpr (by have := hdeg v; omega))]
    rw [hsplit]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    have hcongr : ∀ d, ∑ v ∈ Finset.univ.filter (fun v ↦ G.degree v = d), G.degree v =
        d * (Finset.univ.filter fun v ↦ G.degree v = d).card := fun d ↦ by
      rw [Finset.sum_congr rfl (fun v hv ↦ (Finset.mem_filter.mp hv).2),
        Finset.sum_const, smul_eq_mul, mul_comm]
    rw [hcongr 0, hcongr 1, hcongr 2, hcongr 3, zero_mul, zero_add]
    ring
  have h3E_q : (3 * G.edgeFinset.card : ℚ) ≤ (10 * M.edgeSet.ncard : ℚ) := by exact_mod_cast h3E
  have hsum_q : (2 * G.edgeFinset.card : ℚ) =
      3 * ((Finset.univ.filter fun v ↦ G.degree v = 3).card : ℚ) +
      2 * ((Finset.univ.filter fun v ↦ G.degree v = 2).card : ℚ) +
      1 * ((Finset.univ.filter fun v ↦ G.degree v = 1).card : ℚ) := by
    exact_mod_cast hsum
  linarith

/-! ### Private Sharpness Witness (`K₃,₃` with One Subdivided Edge) -/

/-- `K₃,₃` with one edge subdivided (`7` vertices, `10` edges, triangle-free subcubic,
`ν = 3`, achieving `3 * |E| = 30 = 10 * ν`). -/
private def subdividedK33 : _root_.SimpleGraph (Fin 7) :=
  _root_.SimpleGraph.fromRel fun i j : Fin 7 ↦
    (i.val < 3 ∧ 3 ≤ j.val ∧ j.val < 6 ∧ ¬ (i.val = 0 ∧ j.val = 3)) ∨
    (i.val = 6 ∧ (j.val = 0 ∨ j.val = 3))

private instance instDecidableRelSubdividedK33 : DecidableRel subdividedK33.Adj := by
  intro i j
  unfold subdividedK33
  infer_instance

private theorem subdividedK33_sharp :
    (∀ v : Fin 7, subdividedK33.degree v ≤ 3) ∧
    subdividedK33.CliqueFree 3 ∧
    3 * subdividedK33.edgeFinset.card = 30 ∧
    subdividedK33.maxMatchedOn Finset.univ = 6 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · decide
  · intro s hs
    rcases Finset.card_eq_three.mp hs.2 with ⟨a, b, c, hab, hac, hbc, rfl⟩
    have h1 : subdividedK33.Adj a b := hs.1 (by simp) (by simp) hab
    have h2 : subdividedK33.Adj a c := hs.1 (by simp) (by simp) hac
    have h3 : subdividedK33.Adj b c := hs.1 (by simp) (by simp) hbc
    have hnt : ∀ x y z : Fin 7, subdividedK33.Adj x y → subdividedK33.Adj x z →
        subdividedK33.Adj y z → False := by decide
    exact hnt a b c h1 h2 h3
  · decide
  · have hle : subdividedK33.maxMatchedOn Finset.univ ≤ 6 := by
      have heven := subdividedK33.even_maxMatchedOn Finset.univ
      have hcard := subdividedK33.maxMatchedOn_le_card Finset.univ
      rw [Finset.card_univ, Fintype.card_fin] at hcard
      rcases heven with ⟨r, hr⟩
      omega
    have hge : 6 ≤ subdividedK33.maxMatchedOn Finset.univ := by
      let m : Fin 7 → Option (Fin 7) := fun i ↦
        match i.val with
        | 0 => some 4
        | 4 => some 0
        | 1 => some 5
        | 5 => some 1
        | 2 => some 3
        | 3 => some 2
        | _ => none
      have hm : subdividedK33.IsMatchOn Finset.univ m := by
        refine ⟨?_, ?_⟩
        · intro u v h
          refine ⟨Finset.mem_univ u, Finset.mem_univ v, ?_⟩
          revert h; fin_cases u <;> fin_cases v <;> decide
        · intro u v h
          revert h; fin_cases u <;> fin_cases v <;> decide
      have hval : _root_.SimpleGraph.matchedOn Finset.univ m = 6 := by decide
      rw [← hval]
      exact subdividedK33.matchedOn_le_maxMatchedOn hm
    omega

end Munaro

end PaperLib.SimpleGraph
