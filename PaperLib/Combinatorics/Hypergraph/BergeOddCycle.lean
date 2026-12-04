module

public import PaperLib.Combinatorics.Hypergraph.BergeCycleCore
public import Mathlib.Analysis.Asymptotics.Defs

import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Extremal Number of Berge Odd Cycles in Linear `3`-Uniform Hypergraphs

This module proves, completing Step 5 of the
breadth-first layer and rainbow tree-detour argument:

- **Degree summation and explicit bound (`card_edges_le_of_isLinear_three_free_cycleGraph_odd`,
  `linearBergeExtremalNumber_three_cycleGraph_odd_le`,
  `isBigO_linearBergeExtremalNumber_three_cycleGraph_odd`)**: every finite linear
  Berge-`C_{2k+1}`-free `3`-uniform hypergraph `H` (`k ≥ 2`) satisfies
  `(#H.edges : ℝ) ≤ 12 * k * |V|^(1 + 1/k) + 82 * k * |V|`, yielding the same bound on
  `linearBergeExtremalNumber 3 n (cycleGraph (2 * k + 1))` and `=O[atTop] fun n ↦ n^(1 + 1/k)`.
- **Witnesses**: exact evaluation `linearBergeExtremalNumber 3 3 (cycleGraph (2 * k + 1)) = 1`
  and negative `5`-edge expansion witness `expansionThreeCycleFive`.

## Main declarations

- `TauCeti.UniformHypergraph.card_edges_le_of_isLinear_three_free_cycleGraph_odd`,
  `linearBergeExtremalNumber_three_cycleGraph_odd_le`,
  `isBigO_linearBergeExtremalNumber_three_cycleGraph_odd`: explicit and asymptotic odd-cycle bounds.
- `TauCeti.UniformHypergraph.linearBergeExtremalNumber_three_three_cycleGraph_odd`,
  `expansionThreeCycleFive`, `isLinear_expansionThreeCycleFive`,
  `not_isBergeFree_expansionThreeCycleFive`: concrete base-case and negative witnesses.
-/

public section

open Asymptotics Filter Finset SimpleGraph PaperLib.Combinatorics.Hypergraph

namespace TauCeti.UniformHypergraph

/-! ### Step 5: Degree summation at layer `L_i` and main linear Berge odd-cycle theorem -/

section Step5

variable {V : Type*}

private lemma sum_union_le_nat {α : Type*} [DecidableEq α] (s t : Finset α) (f : α → ℕ) :
    ∑ x ∈ s ∪ t, f x ≤ ∑ x ∈ s, f x + ∑ x ∈ t, f x := by
  have := sum_union_inter (s₁ := s) (s₂ := t) (f := f); omega

/-- Decomposition of a `3`-element finset `e ⊆ S ∪ T` (with `Disjoint S T`, `(e ∩ S).Nonempty`,
and `(e ∩ T).Nonempty`) into either `(#(e ∩ S) = 2 ∧ #(e ∩ T) = 1)` or
`(#(e ∩ S) = 1 ∧ #(e ∩ T) = 2)`, together with explicit element extraction. -/
private lemma three_subset_union_cases [DecidableEq V] {e S T : Finset V}
    (hc3 : #e = 3) (hdisj : Disjoint S T) (hsub : e ⊆ S ∪ T)
    (hS : (e ∩ S).Nonempty) (hT : (e ∩ T).Nonempty) :
    (#(e ∩ S) = 2 ∧ #(e ∩ T) = 1 ∧ ∃ x y c, x ≠ y ∧ x ∈ S ∧ y ∈ S ∧ c ∈ T ∧ e = {x, y, c}) ∨
    (#(e ∩ S) = 1 ∧ #(e ∩ T) = 2 ∧ ∃ x y c, x ≠ y ∧ x ∈ T ∧ y ∈ T ∧ c ∈ S ∧ e = {x, y, c}) := by
  have hex : ∀ {A B : Finset V}, (e ∩ A) ∪ (e ∩ B) = e → #(e ∩ A) = 2 → #(e ∩ B) = 1 →
      ∃ x y c, x ≠ y ∧ x ∈ A ∧ y ∈ A ∧ c ∈ B ∧ e = {x, y, c} := by
    intro A B hun h2 h1
    rcases card_eq_two.mp h2 with ⟨x, y, hxy, hEq2⟩
    rcases card_eq_one.mp h1 with ⟨c, hEq1⟩
    exact ⟨x, y, c, hxy, (mem_inter.mp (hEq2 ▸ mem_insert_self x {y})).2,
      (mem_inter.mp (hEq2 ▸ mem_insert_of_mem (mem_singleton_self y))).2,
      (mem_inter.mp (hEq1 ▸ mem_singleton_self c)).2, by
      rw [← hun, hEq2, hEq1]; ext z; simp only [mem_union, mem_insert, mem_singleton]; tauto⟩
  have hun : (e ∩ S) ∪ (e ∩ T) = e := by rw [← inter_union_distrib_left, inter_eq_left.mpr hsub]
  have hsum : #(e ∩ S) + #(e ∩ T) = 3 := by
    rw [← card_union_of_disjoint (hdisj.mono inter_subset_right inter_subset_right), hun, hc3]
  have := card_pos.mpr hS; have := card_pos.mpr hT
  rcases (by omega : (#(e ∩ S) = 2 ∧ #(e ∩ T) = 1) ∨ (#(e ∩ S) = 1 ∧ #(e ∩ T) = 2)) with
    ⟨h2, h1⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨h2, h1, hex hun h2 h1⟩
  · exact Or.inr ⟨h1, h2, hex (by rwa [Finset.union_comm]) h2 h1⟩

/-- Every tree-edge witness `e ∈ E_T` contained in `L_{j} ∪ L_{j+1}` has `e = ψ(p(x), x)` for some
`x ∈ L_{j+1}`, so `#({e ∈ E_T | e ⊆ L_j ∪ L_{j+1}}) ≤ #(L_{j+1})`. -/
private lemma card_bfsTreeEdges_subset_two_layers_le [Fintype V] [DecidableEq V]
    {H : UniformHypergraph 3 V} (hlin : H.IsLinear) (hconn : H.primalGraph.Connected)
    (r₀ : V) (j : ℕ) :
    #((bfsTreeEdges hlin hconn r₀).filter
      fun e ↦ e ⊆ bfsLayer H.primalGraph r₀ j ∪ bfsLayer H.primalGraph r₀ (j + 1)) ≤
      #(bfsLayer H.primalGraph r₀ (j + 1)) := by
  have hj1_ne_r : ∀ x ∈ bfsLayer H.primalGraph r₀ (j + 1), x ≠ r₀ := fun x hx hEq ↦ by
    rw [mem_bfsLayer_iff, hEq, SimpleGraph.edist_self] at hx
    have : 0 = j + 1 := by exact_mod_cast hx
    omega
  have hsub : (bfsTreeEdges hlin hconn r₀).filter
      (fun e ↦ e ⊆ bfsLayer H.primalGraph r₀ j ∪ bfsLayer H.primalGraph r₀ (j + 1)) ⊆
      (bfsLayer H.primalGraph r₀ (j + 1)).attach.image
        (fun x ↦ hlin.uniqueEdge (bfsParent_adj_of_ne hconn (hj1_ne_r x.1 x.2))) := by
    intro e he
    rcases mem_filter.mp he with ⟨heT, he_sub⟩
    rcases (mem_bfsTreeEdges_iff hlin hconn r₀).mp heT with ⟨x, hx_ne, rfl⟩
    have hp_in : bfsParent H.primalGraph r₀ x ∈
        bfsLayer H.primalGraph r₀ j ∪ bfsLayer H.primalGraph r₀ (j + 1) :=
      he_sub (hlin.left_mem_uniqueEdge _)
    have hx_in : x ∈ bfsLayer H.primalGraph r₀ j ∪ bfsLayer H.primalGraph r₀ (j + 1) :=
      he_sub (hlin.right_mem_uniqueEdge _)
    rcases exists_mem_bfsLayer_of_connected hconn r₀ x with ⟨mx, hmx⟩
    have hmx_pos : 1 ≤ mx := by
      by_contra h0; have hm0 : mx = 0 := by omega
      rw [hm0, mem_bfsLayer_zero_iff] at hmx; exact hx_ne hmx
    have hp_layer : bfsParent H.primalGraph r₀ x ∈ bfsLayer H.primalGraph r₀ (mx - 1) :=
      mem_bfsLayer_iff.mpr (bfsParent_spec hmx_pos (mem_bfsLayer_iff.mp hmx)).2
    have hmx_eq : mx = j + 1 := by
      rcases mem_union.mp hx_in with hxj | hxj1
      · have h1 : mx = j := by
          by_contra hne
          exact Finset.disjoint_left.mp (disjoint_bfsLayer H.primalGraph r₀ hne) hmx hxj
        rcases mem_union.mp hp_in with hpj | hpj1
        · exact False.elim (Finset.disjoint_left.mp
            (disjoint_bfsLayer H.primalGraph r₀ (i := mx - 1) (j := j) (by omega))
            hp_layer hpj)
        · exact False.elim (Finset.disjoint_left.mp
            (disjoint_bfsLayer H.primalGraph r₀ (i := mx - 1) (j := j + 1) (by omega))
            hp_layer hpj1)
      · by_contra hne
        exact Finset.disjoint_left.mp (disjoint_bfsLayer H.primalGraph r₀ hne) hmx hxj1
    exact mem_image.mpr ⟨⟨x, hmx_eq ▸ hmx⟩, mem_attach _ _, rfl⟩
  exact (card_le_card hsub).trans (card_image_le.trans (by rw [card_attach]))

/-- **Extremal edge bound for Berge odd cycles in finite linear `3`-uniform hypergraphs**
(`\label{thm:hg_linear_berge_odd_cycle}`): for every `k ≥ 2` and every finite Berge-`C_{2k+1}`-free
linear `3`-uniform hypergraph `H` on `V` (`n = Fintype.card V`),
`(#H.edges : ℝ) ≤ 12 * k * n ^ (1 + 1 / k) + 82 * k * n`. -/
theorem card_edges_le_of_isLinear_three_free_cycleGraph_odd [Fintype V]
    {H : UniformHypergraph 3 V} {k : ℕ} (hk : 2 ≤ k) (hlin : H.IsLinear)
    (hfree : H.IsBergeFree (cycleGraph (2 * k + 1))) :
    (#H.edges : ℝ) ≤
      12 * (k : ℝ) * (Fintype.card V : ℝ) ^ (1 + 1 / (k : ℝ)) +
        82 * (k : ℝ) * (Fintype.card V : ℝ) := by
  classical
  set n : ℕ := Fintype.card V
  by_contra hgt; push Not at hgt
  let M : ℝ := 12 * (k : ℝ) * (n : ℝ) ^ (1 / (k : ℝ)) + 82 * (k : ℝ)
  have hM_nonneg : 0 ≤ M := by positivity
  have hMn_eq : M * (n : ℝ) =
      12 * (k : ℝ) * (n : ℝ) ^ (1 + 1 / (k : ℝ)) + 82 * (k : ℝ) * (n : ℝ) := by
    have hn_pos : 1 ≤ n := by
      by_contra hn0
      have hcard0 : Fintype.card V = 0 := by omega
      have : IsEmpty V := Fintype.card_eq_zero_iff.mp hcard0
      have hemp : #H.edges = 0 := by
        rw [card_eq_zero, eq_empty_iff_forall_notMem]
        intro e he; have hc := H.edge_card e he
        obtain ⟨x, _⟩ := card_pos.mp (by omega : 0 < #e)
        exact isEmptyElim x
      rw [hemp, Nat.cast_zero] at hgt
      have hnonneg :
          0 ≤ 12 * (k : ℝ) * (n : ℝ) ^ (1 + 1 / (k : ℝ)) + 82 * (k : ℝ) * (n : ℝ) := by positivity
      linarith
    have hn_rpow : (n : ℝ) ^ (1 / (k : ℝ)) * (n : ℝ) = (n : ℝ) ^ (1 + 1 / (k : ℝ)) := by
      have hn_pos_R : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
      rw [show (1 : ℝ) + 1 / (k : ℝ) = 1 / (k : ℝ) + 1 by ring, Real.rpow_add hn_pos_R,
        Real.rpow_one]
    dsimp only [M]
    calc (12 * (k : ℝ) * (n : ℝ) ^ (1 / (k : ℝ)) + 82 * (k : ℝ)) * (n : ℝ)
        = 12 * (k : ℝ) * ((n : ℝ) ^ (1 / (k : ℝ)) * (n : ℝ)) + 82 * (k : ℝ) * (n : ℝ) := by ring
      _ = 12 * (k : ℝ) * (n : ℝ) ^ (1 + 1 / (k : ℝ)) + 82 * (k : ℝ) * (n : ℝ) := by rw [hn_rpow]
  have hgt_M : M * (n : ℝ) < (#H.edges : ℝ) := by rwa [hMn_eq]
  rcases exists_connected_minDegree_subhypergraph_of_card_edges_gt (by decide) hlin hfree
      hM_nonneg hgt_M with ⟨V₀, ⟨r₀⟩, hlin₀, hfree₀, hconn₀, hdeg₀⟩
  let H₀ := induceSub H V₀
  let n₀ : ℕ := Fintype.card V₀
  have hn₀_le_n : n₀ ≤ n := by
    dsimp only [n₀, n]; rw [Fintype.card_coe]; exact card_le_univ V₀
  have hn₀_rpow_le : (n₀ : ℝ) ^ (1 / (k : ℝ)) ≤ (n : ℝ) ^ (1 / (k : ℝ)) :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hn₀_le_n) (by positivity)
  let M₀ : ℝ := 12 * (k : ℝ) * (n₀ : ℝ) ^ (1 / (k : ℝ)) + 82 * (k : ℝ)
  have hM₀_le_M : M₀ ≤ M := by
    dsimp only [M₀, M]
    exact add_le_add_left (mul_le_mul_of_nonneg_left hn₀_rpow_le (by positivity)) _
  have hdeg_M₀ : ∀ v : V₀, M₀ < (H₀.degree v : ℝ) := fun v ↦ hM₀_le_M.trans_lt (hdeg₀ v)
  have hr₀_deg : (n₀ : ℝ) ^ (1 / (k : ℝ)) < 2 * (H₀.degree r₀ : ℝ) := by
    have h1 := hdeg_M₀ r₀; dsimp only [M₀] at h1
    have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hrpow_nn : (0 : ℝ) ≤ (n₀ : ℝ) ^ (1 / (k : ℝ)) := by positivity
    nlinarith
  rcases exists_sparse_bfsLayer_rpow_of_isLinear (by decide : 2 ≤ 3) hlin₀ hk r₀
      (by simpa only [n₀, show (3 - 1 : ℕ) = 2 by rfl, Nat.cast_ofNat] using hr₀_deg) with
    ⟨i, hi1, hik, hLi_pos, hLi_prev, hLi_next⟩
  let L := bfsLayer H₀.primalGraph r₀
  let E_T := bfsTreeEdges hlin₀ hconn₀ r₀
  let incLi := H₀.edges.filter fun e ↦ (e ∩ L i).Nonempty
  let A_i := H₀.edges.filter fun e ↦ e ⊆ L i
  let B_i := H₀.edges.filter fun e ↦
    e ⊆ L (i - 1) ∪ L i ∧ (e ∩ L (i - 1)).Nonempty ∧ (e ∩ L i).Nonempty
  let C_i := H₀.edges.filter fun e ↦
    e ⊆ L i ∪ L (i + 1) ∧ (e ∩ L i).Nonempty ∧ (e ∩ L (i + 1)).Nonempty
  have hinc_sub : incLi ⊆ A_i ∪ (B_i ∪ C_i) := by
    intro e he
    rcases mem_filter.mp he with ⟨heH, v, hv⟩
    rcases mem_inter.mp hv with ⟨hve, hvi⟩
    rcases incEdges_bfsLayer_subset hconn₀ r₀ hi1 heH hve hvi with hA | ⟨hB1, hB2⟩ | ⟨hC1, hC2⟩
    · exact mem_union_left _ (mem_filter.mpr ⟨heH, hA⟩)
    · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨heH, hB1, hB2, ⟨v, hv⟩⟩))
    · exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨heH, hC1, ⟨v, hv⟩, hC2⟩))
  have hA_nonTree : A_i ⊆ H₀.edges \ E_T := by
    intro e he; rcases mem_filter.mp he with ⟨heH, heL⟩
    refine mem_sdiff.mpr ⟨heH, fun heT ↦ ?_⟩
    rcases (mem_bfsTreeEdges_iff hlin₀ hconn₀ r₀).mp heT with ⟨x, hx_ne, rfl⟩
    have hp_i : bfsParent H₀.primalGraph r₀ x ∈ L i := heL (hlin₀.left_mem_uniqueEdge _)
    have hx_i : x ∈ L i := heL (hlin₀.right_mem_uniqueEdge _)
    have hp_ed := (bfsParent_spec hi1 (mem_bfsLayer_iff.mp hx_i)).2
    exact Finset.disjoint_left.mp
      (disjoint_bfsLayer H₀.primalGraph r₀ (i := i - 1) (j := i) (by omega))
      (mem_bfsLayer_iff.mpr hp_ed) hp_i
  have hA_card : #A_i ≤ (4 * k + 8) * #(L i) := by
    refine PaperLib.UniformHypergraph.card_nonTree_subfamily_le_of_lt hlin₀ hconn₀ hk hfree₀ r₀ hi1
      (by omega) hA_nonTree fun e he ↦ ?_
    rcases mem_filter.mp he with ⟨heH, heL⟩
    rw [inter_eq_left.mpr heL, H₀.edge_card e heH]
    omega
  let B_T := E_T.filter fun e ↦ e ⊆ L (i - 1) ∪ L i
  let B_12 := (B_i \ E_T).filter fun e ↦ #(e ∩ L i) = 2
  let B_21 := (B_i \ E_T).filter fun e ↦ #(e ∩ L (i - 1)) = 2
  have hB_nonTree : B_i \ E_T ⊆ H₀.edges \ E_T := fun e he ↦
    Finset.mem_sdiff.mpr
      ⟨(Finset.mem_filter.mp (Finset.mem_sdiff.mp he).1).1, (Finset.mem_sdiff.mp he).2⟩
  have hBT_card : #B_T ≤ #(L i) := by
    simpa [B_T, L, Nat.sub_add_cancel hi1] using
      card_bfsTreeEdges_subset_two_layers_le hlin₀ hconn₀ r₀ (i - 1)
  have hB12_card : #B_12 ≤ (4 * k + 8) * #(L i) := by
    refine PaperLib.UniformHypergraph.card_nonTree_subfamily_le_of_lt hlin₀ hconn₀ hk hfree₀ r₀ hi1
      (by omega) ((filter_subset _ _).trans hB_nonTree) fun e he ↦ ?_
    exact le_of_eq (mem_filter.mp he).2.symm
  have hB21_card : #B_21 ≤ (4 * k + 8) * #(L i) := by
    by_cases hi_eq1 : i = 1
    · have hemp : B_21 = ∅ := eq_empty_iff_forall_notMem.mpr fun e he ↦ by
        have hc2 := (mem_filter.mp he).2; rw [hi_eq1, Nat.sub_self] at hc2
        have hle1 : #(e ∩ L 0) ≤ #(L 0) := card_le_card inter_subset_right
        dsimp only [L] at *; rw [card_bfsLayer_zero H₀.primalGraph r₀] at hle1; omega
      rw [hemp, card_empty]; exact Nat.zero_le _
    · refine (PaperLib.UniformHypergraph.card_nonTree_subfamily_le_of_lt hlin₀ hconn₀ hk hfree₀ r₀
        (by omega : 1 ≤ i - 1) (by omega) ((filter_subset _ _).trans hB_nonTree)
        fun e he ↦ ?_).trans (Nat.mul_le_mul_left _ hLi_prev)
      exact le_of_eq (mem_filter.mp he).2.symm
  let C_T := E_T.filter fun e ↦ e ⊆ L i ∪ L (i + 1)
  let C_21 := (C_i \ E_T).filter fun e ↦ #(e ∩ L i) = 2
  let C_12 := (C_i \ E_T).filter fun e ↦ #(e ∩ L (i + 1)) = 2
  have hC_nonTree : C_i \ E_T ⊆ H₀.edges \ E_T := fun e he ↦
    Finset.mem_sdiff.mpr
      ⟨(Finset.mem_filter.mp (Finset.mem_sdiff.mp he).1).1, (Finset.mem_sdiff.mp he).2⟩
  have hCT_card : #C_T ≤ #(L (i + 1)) := card_bfsTreeEdges_subset_two_layers_le hlin₀ hconn₀ r₀ i
  have hC21_card : #C_21 ≤ (4 * k + 8) * #(L i) := by
    refine PaperLib.UniformHypergraph.card_nonTree_subfamily_le_of_lt hlin₀ hconn₀ hk hfree₀ r₀ hi1
      (by omega) ((filter_subset _ _).trans hC_nonTree) fun e he ↦ ?_
    exact le_of_eq (mem_filter.mp he).2.symm
  have hC12_card : #C_12 ≤ (4 * k + 8) * #(L (i + 1)) := by
    refine PaperLib.UniformHypergraph.card_nonTree_subfamily_le hlin₀ hconn₀ hk hfree₀ r₀
      (by omega : 1 ≤ i + 1) (by omega) ((filter_subset _ _).trans hC_nonTree)
      (fun e he ↦ ?_) (fun e he c hc ↦ ?_)
    · exact le_of_eq (mem_filter.mp he).2.symm
    · rcases mem_union.mp ((mem_filter.mp (Finset.mem_sdiff.mp (mem_filter.mp he).1).1).2.1 hc)
        with hci | hci1
      · rw [mem_bfsLayer_iff.mp hci]
        exact Nat.cast_le.mpr (by omega)
      · rw [mem_bfsLayer_iff.mp hci1]
        exact Nat.cast_le.mpr (by omega)
  have hdeg_sum_eq : ∑ v ∈ L i, H₀.degree v = ∑ e ∈ incLi, #(e ∩ L i) := by
    calc ∑ v ∈ L i, H₀.degree v
        = ∑ v ∈ L i, ∑ e ∈ H₀.edges, (if v ∈ e then 1 else 0) :=
          sum_congr rfl fun v _ ↦ by rw [degree_def, incEdges_def, card_filter]
      _ = ∑ e ∈ H₀.edges, ∑ v ∈ L i, (if v ∈ e then 1 else 0) := sum_comm
      _ = ∑ e ∈ H₀.edges, #(e ∩ L i) :=
          sum_congr rfl fun e _ ↦ by rw [← card_filter, inter_comm]; congr 1
      _ = ∑ e ∈ incLi, #(e ∩ L i) := by
          symm; refine sum_subset (filter_subset _ _) fun e he hnot ↦ ?_
          rw [mem_filter, not_and, not_nonempty_iff_eq_empty] at hnot
          rw [hnot he, card_empty]
  have hB_sum_le : ∑ e ∈ B_i, #(e ∩ L i) ≤ 2 * #B_T + 2 * #B_12 + #B_21 := by
    have hB_part : B_i ⊆ (B_i ∩ E_T) ∪ (B_12 ∪ B_21) := by
      intro e he
      by_cases heT : e ∈ E_T
      · exact mem_union_left _ (mem_inter.mpr ⟨he, heT⟩)
      · rcases mem_filter.mp he with ⟨heH, hsub, hprev, hcur⟩
        rcases three_subset_union_cases (H₀.edge_card e heH)
          (disjoint_bfsLayer H₀.primalGraph r₀ (by omega)) hsub hprev hcur with
          ⟨hS2, _, _⟩ | ⟨_, hT2, _⟩
        · exact mem_union_right _ (mem_union_right _
            (mem_filter.mpr ⟨mem_sdiff.mpr ⟨he, heT⟩, hS2⟩))
        · exact mem_union_right _ (mem_union_left _
            (mem_filter.mpr ⟨mem_sdiff.mpr ⟨he, heT⟩, hT2⟩))
    have hBT_sub : B_i ∩ E_T ⊆ B_T := fun e he ↦
      mem_filter.mpr ⟨(mem_inter.mp he).2, (mem_filter.mp (mem_inter.mp he).1).2.1⟩
    have he_le2 : ∀ e ∈ B_i, #(e ∩ L i) ≤ 2 := fun e he ↦ by
      rcases mem_filter.mp he with ⟨heH, hsub, hprev, hcur⟩
      rcases three_subset_union_cases (H₀.edge_card e heH)
        (disjoint_bfsLayer H₀.primalGraph r₀ (by omega)) hsub hprev hcur with
        ⟨_, h1, _⟩ | ⟨_, h2, _⟩ <;> (dsimp only [L] at *; omega)
    have he_B21_le1 : ∀ e ∈ B_21, #(e ∩ L i) ≤ 1 := fun e he ↦ by
      rcases mem_filter.mp he with ⟨heB_nT, hc2⟩
      rcases mem_filter.mp (mem_sdiff.mp heB_nT).1 with ⟨heH, hsub, hprev, hcur⟩
      rcases three_subset_union_cases (H₀.edge_card e heH)
        (disjoint_bfsLayer H₀.primalGraph r₀ (by omega)) hsub hprev hcur with
        ⟨_, h1, _⟩ | ⟨h1, _, _⟩ <;> (dsimp only [L] at *; omega)
    calc ∑ e ∈ B_i, #(e ∩ L i)
        ≤ ∑ e ∈ (B_i ∩ E_T) ∪ (B_12 ∪ B_21), #(e ∩ L i) := sum_le_sum_of_subset hB_part
      _ ≤ ∑ e ∈ B_i ∩ E_T, #(e ∩ L i) + (∑ e ∈ B_12, #(e ∩ L i) + ∑ e ∈ B_21, #(e ∩ L i)) :=
          (sum_union_le_nat _ _ _).trans (Nat.add_le_add_left (sum_union_le_nat _ _ _) _)
      _ ≤ ∑ _e ∈ B_i ∩ E_T, 2 + (∑ _e ∈ B_12, 2 + ∑ _e ∈ B_21, 1) :=
          Nat.add_le_add (sum_le_sum fun e he ↦ he_le2 e (mem_inter.mp he).1)
            (Nat.add_le_add (sum_le_sum fun e he ↦ le_of_eq (mem_filter.mp he).2)
              (sum_le_sum he_B21_le1))
      _ = 2 * #(B_i ∩ E_T) + 2 * #B_12 + #B_21 := by simp [mul_comm]; omega
      _ ≤ 2 * #B_T + 2 * #B_12 + #B_21 := by have := card_le_card hBT_sub; omega
  have hC_sum_le : ∑ e ∈ C_i, #(e ∩ L i) ≤ 2 * #C_T + 2 * #C_21 + #C_12 := by
    have hC_part : C_i ⊆ (C_i ∩ E_T) ∪ (C_21 ∪ C_12) := by
      intro e he
      by_cases heT : e ∈ E_T
      · exact mem_union_left _ (mem_inter.mpr ⟨he, heT⟩)
      · rcases mem_filter.mp he with ⟨heH, hsub, hcur, hnext⟩
        rcases three_subset_union_cases (H₀.edge_card e heH)
          (disjoint_bfsLayer H₀.primalGraph r₀ (by omega)) hsub hcur hnext with
          ⟨hS2, _, _⟩ | ⟨_, hT2, _⟩
        · exact mem_union_right _ (mem_union_left _
            (mem_filter.mpr ⟨mem_sdiff.mpr ⟨he, heT⟩, hS2⟩))
        · exact mem_union_right _ (mem_union_right _
            (mem_filter.mpr ⟨mem_sdiff.mpr ⟨he, heT⟩, hT2⟩))
    have hCT_sub : C_i ∩ E_T ⊆ C_T := fun e he ↦
      mem_filter.mpr ⟨(mem_inter.mp he).2, (mem_filter.mp (mem_inter.mp he).1).2.1⟩
    have he_le2 : ∀ e ∈ C_i, #(e ∩ L i) ≤ 2 := fun e he ↦ by
      rcases mem_filter.mp he with ⟨heH, hsub, hcur, hnext⟩
      rcases three_subset_union_cases (H₀.edge_card e heH)
        (disjoint_bfsLayer H₀.primalGraph r₀ (by omega)) hsub hcur hnext with
        ⟨h2, _, _⟩ | ⟨h1, _, _⟩ <;> (dsimp only [L] at *; omega)
    have he_C12_le1 : ∀ e ∈ C_12, #(e ∩ L i) ≤ 1 := fun e he ↦ by
      rcases mem_filter.mp he with ⟨heC_nT, hc2⟩
      rcases mem_filter.mp (mem_sdiff.mp heC_nT).1 with ⟨heH, hsub, hcur, hnext⟩
      rcases three_subset_union_cases (H₀.edge_card e heH)
        (disjoint_bfsLayer H₀.primalGraph r₀ (by omega)) hsub hcur hnext with
        ⟨_, h1, _⟩ | ⟨h1, _, _⟩ <;> (dsimp only [L] at *; omega)
    calc ∑ e ∈ C_i, #(e ∩ L i)
        ≤ ∑ e ∈ (C_i ∩ E_T) ∪ (C_21 ∪ C_12), #(e ∩ L i) := sum_le_sum_of_subset hC_part
      _ ≤ ∑ e ∈ C_i ∩ E_T, #(e ∩ L i) + (∑ e ∈ C_21, #(e ∩ L i) + ∑ e ∈ C_12, #(e ∩ L i)) :=
          (sum_union_le_nat _ _ _).trans (Nat.add_le_add_left (sum_union_le_nat _ _ _) _)
      _ ≤ ∑ _e ∈ C_i ∩ E_T, 2 + (∑ _e ∈ C_21, 2 + ∑ _e ∈ C_12, 1) :=
          Nat.add_le_add (sum_le_sum fun e he ↦ he_le2 e (mem_inter.mp he).1)
            (Nat.add_le_add (sum_le_sum fun e he ↦ le_of_eq (mem_filter.mp he).2)
              (sum_le_sum he_C12_le1))
      _ = 2 * #(C_i ∩ E_T) + 2 * #C_21 + #C_12 := by simp [mul_comm]; omega
      _ ≤ 2 * #C_T + 2 * #C_21 + #C_12 := by have := card_le_card hCT_sub; omega
  have hA_sum_le : ∑ e ∈ A_i, #(e ∩ L i) ≤ 3 * #A_i := by
    calc ∑ e ∈ A_i, #(e ∩ L i) ≤ ∑ _e ∈ A_i, 3 := sum_le_sum fun e he ↦
          (card_le_card inter_subset_left).trans_eq (H₀.edge_card e (mem_filter.mp he).1)
      _ = 3 * #A_i := by simp [mul_comm]
  have hdeg_nat_le : ∑ v ∈ L i, H₀.degree v ≤
      (32 * k + 66) * #(L i) + (4 * k + 10) * #(L (i + 1)) := by
    calc ∑ v ∈ L i, H₀.degree v
        = ∑ e ∈ incLi, #(e ∩ L i) := hdeg_sum_eq
      _ ≤ ∑ e ∈ A_i ∪ (B_i ∪ C_i), #(e ∩ L i) := sum_le_sum_of_subset hinc_sub
      _ ≤ ∑ e ∈ A_i, #(e ∩ L i) + (∑ e ∈ B_i, #(e ∩ L i) + ∑ e ∈ C_i, #(e ∩ L i)) :=
          (sum_union_le_nat _ _ _).trans (Nat.add_le_add_left (sum_union_le_nat _ _ _) _)
      _ ≤ 3 * #A_i + ((2 * #B_T + 2 * #B_12 + #B_21) + (2 * #C_T + 2 * #C_21 + #C_12)) :=
          Nat.add_le_add hA_sum_le (Nat.add_le_add hB_sum_le hC_sum_le)
      _ ≤ (32 * k + 66) * #(L i) + (4 * k + 10) * #(L (i + 1)) := by
          have h1 : 3 * #A_i ≤ 3 * ((4 * k + 8) * #(L i)) := Nat.mul_le_mul_left 3 hA_card
          have h2 : 2 * #B_T ≤ 2 * #(L i) := Nat.mul_le_mul_left 2 hBT_card
          have h3 : 2 * #B_12 ≤ 2 * ((4 * k + 8) * #(L i)) := Nat.mul_le_mul_left 2 hB12_card
          have h4 : 2 * #C_T ≤ 2 * #(L (i + 1)) := Nat.mul_le_mul_left 2 hCT_card
          have h5 : 2 * #C_21 ≤ 2 * ((4 * k + 8) * #(L i)) := Nat.mul_le_mul_left 2 hC21_card
          dsimp only [L] at *; nlinarith
  have hdeg_real_gt : M₀ * (#(L i) : ℝ) < ((∑ v ∈ L i, H₀.degree v : ℕ) : ℝ) := by
    rw [Nat.cast_sum]
    calc M₀ * (#(L i) : ℝ) = ∑ _v ∈ L i, M₀ := by simp [mul_comm]
      _ < ∑ v ∈ L i, (H₀.degree v : ℝ) :=
        sum_lt_sum_of_nonempty (card_pos.mp hLi_pos) fun v _ ↦ hdeg_M₀ v
  have hdeg_real_le : ((∑ v ∈ L i, H₀.degree v : ℕ) : ℝ) ≤ M₀ * (#(L i) : ℝ) := by
    have hcast : ((∑ v ∈ L i, H₀.degree v : ℕ) : ℝ) ≤
        ((32 * k + 66 : ℕ) : ℝ) * (#(L i) : ℝ) +
          ((4 * k + 10 : ℕ) : ℝ) * (#(L (i + 1)) : ℝ) := by exact_mod_cast hdeg_nat_le
    have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hc1 : ((32 * k + 66 : ℕ) : ℝ) ≤ 82 * (k : ℝ) := by push_cast; linarith
    have hc2 : ((4 * k + 10 : ℕ) : ℝ) ≤ 12 * (k : ℝ) := by push_cast; linarith
    have hLi_nn : (0 : ℝ) ≤ (#(L i) : ℝ) := Nat.cast_nonneg _
    have hLi1_nn : (0 : ℝ) ≤ (#(L (i + 1)) : ℝ) := Nat.cast_nonneg _
    dsimp only [M₀, L, n₀] at *; nlinarith [hLi_next]
  linarith

/-- **Linear Berge extremal bound for odd cycles (`k ≥ 2`)**
(`\label{thm:hg_linear_berge_odd_cycle}`): for every `k ≥ 2` and `n : ℕ`,
`(linearBergeExtremalNumber 3 n (cycleGraph (2 * k + 1)) : ℝ) ≤ 12 * k * n^(1 + 1/k) + 82 * k * n`.
-/
theorem linearBergeExtremalNumber_three_cycleGraph_odd_le {k : ℕ} (hk : 2 ≤ k) (n : ℕ) :
    (linearBergeExtremalNumber 3 n (cycleGraph (2 * k + 1)) : ℝ) ≤
      12 * (k : ℝ) * (n : ℝ) ^ (1 + 1 / (k : ℝ)) + 82 * (k : ℝ) * (n : ℝ) := by
  have hne_bot : cycleGraph (2 * k + 1) ≠ ⊥ := fun hbot ↦ by
    have : NeZero (2 * k + 1) := ⟨by omega⟩
    have hadj := TauCeti.cycleGraph_adj_add_one (m := 2 * k + 1) (by omega) 0
    rw [hbot] at hadj; exact hadj
  rcases exists_isLinear_isBergeFree_card_edges_eq 3 n hne_bot with ⟨H, hlin, hfree, hcard⟩
  rw [← hcard]
  simpa [Fintype.card_fin] using card_edges_le_of_isLinear_three_free_cycleGraph_odd hk hlin hfree

/-- **Asymptotic `O_k(n^{1 + 1/k})` linear Berge extremal bound for odd cycles (`k ≥ 2`)**:
`(fun n ↦ (linearBergeExtremalNumber 3 n (cycleGraph (2 * k + 1)) : ℝ)) =O[atTop]
  fun n ↦ (n : ℝ) ^ (1 + 1 / (k : ℝ))`. -/
theorem isBigO_linearBergeExtremalNumber_three_cycleGraph_odd {k : ℕ} (hk : 2 ≤ k) :
    (fun n : ℕ ↦ (linearBergeExtremalNumber 3 n (cycleGraph (2 * k + 1)) : ℝ)) =O[atTop]
      fun n : ℕ ↦ (n : ℝ) ^ (1 + 1 / (k : ℝ)) := by
  refine IsBigO.of_bound (94 * (k : ℝ)) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hle := linearBergeExtremalNumber_three_cycleGraph_odd_le hk n
  have hn_le_rpow : (n : ℝ) ≤ (n : ℝ) ^ (1 + 1 / (k : ℝ)) := by
    conv_lhs => rw [← Real.rpow_one (n : ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by
      have : (0 : ℝ) ≤ 1 / (k : ℝ) := by positivity
      linarith)
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]
  have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  nlinarith

end Step5

/-! ### Base-case evaluation and negative expansion witness -/

section Witnesses

/-- **Exact base-case witness on `3` vertices**: for every `k ≥ 1`, the linear Berge extremal number
of `cycleGraph (2 * k + 1)` on `3` vertices is `1`. -/
theorem linearBergeExtremalNumber_three_three_cycleGraph_odd {k : ℕ} (hk : 1 ≤ k) :
    linearBergeExtremalNumber 3 3 (cycleGraph (2 * k + 1)) = 1 := by
  apply le_antisymm
  · have h := choose_two_mul_linearBergeExtremalNumber_le 3 3 (cycleGraph (2 * k + 1))
    have hc : Nat.choose 3 2 = 3 := by decide
    rw [hc] at h; omega
  · let H₁ : UniformHypergraph 3 (Fin 3) := {
      edges := {univ}
      edge_card e he := by rw [mem_singleton.mp he]; decide }
    have hlin₁ : H₁.IsLinear := by
      rw [isLinear_iff_card_inter_le_one]
      intro e₁ he₁ e₂ he₂ hne
      exact absurd ((mem_singleton.mp he₁).trans (mem_singleton.mp he₂).symm) hne
    have hfree₁ : H₁.IsBergeFree (cycleGraph (2 * k + 1)) := by
      rw [isBergeFree_iff]
      intro hcb
      rcases containsBerge_iff.mp hcb with ⟨_, fE, _⟩
      have hle := Fintype.card_le_of_injective fE fE.injective
      have hcardH : Fintype.card H₁.edges = 1 :=
        (Fintype.card_coe _).trans (card_singleton univ)
      have : NeZero (2 * k + 1) := ⟨by omega⟩
      have hadj0 : (cycleGraph (2 * k + 1)).Adj 0 1 := by
        simpa using TauCeti.cycleGraph_adj_add_one (m := 2 * k + 1) (by omega) 0
      have hadj1 : (cycleGraph (2 * k + 1)).Adj 1 2 := by
        have h12 : (1 : Fin (2 * k + 1)) + 1 = 2 := by
          apply Fin.ext
          change (1 % (2 * k + 1) + 1 % (2 * k + 1)) % (2 * k + 1) = 2 % (2 * k + 1)
          rw [Nat.mod_eq_of_lt (by omega : 1 < 2 * k + 1)]
        simpa [h12] using TauCeti.cycleGraph_adj_add_one (m := 2 * k + 1) (by omega) 1
      let e0 : (cycleGraph (2 * k + 1)).edgeSet :=
        ⟨s(0, 1), (cycleGraph (2 * k + 1)).mem_edgeSet.mpr hadj0⟩
      let e1 : (cycleGraph (2 * k + 1)).edgeSet :=
        ⟨s(1, 2), (cycleGraph (2 * k + 1)).mem_edgeSet.mpr hadj1⟩
      have hne_e : e0 ≠ e1 := fun hEq ↦ by
        have h0in : (0 : Fin (2 * k + 1)) ∈ (e1 : Sym2 (Fin (2 * k + 1))) := by
          rw [← congrArg Subtype.val hEq]
          exact Sym2.mem_mk_left _ _
        dsimp only [e1] at h0in
        rcases Sym2.mem_iff.mp h0in with h01 | h02
        · exact absurd (congrArg Fin.val h01) (by
            change 0 ≠ 1 % (2 * k + 1); rw [Nat.mod_eq_of_lt (by omega)]; omega)
        · exact absurd (congrArg Fin.val h02) (by
            change 0 ≠ 2 % (2 * k + 1); rw [Nat.mod_eq_of_lt (by omega)]; omega)
      have h2le : 2 ≤ Fintype.card (cycleGraph (2 * k + 1)).edgeSet := by
        calc 2 = ({e0, e1} : Finset (cycleGraph (2 * k + 1)).edgeSet).card :=
              (card_pair hne_e).symm
          _ ≤ Fintype.card (cycleGraph (2 * k + 1)).edgeSet := card_le_univ _
      omega
    simpa [H₁] using hlin₁.card_edges_le_linearBergeExtremalNumber hfree₁

/-- The explicit `5`-edge `3`-uniform expansion of `C_5` on `Fin 10`: edges `{0,1,5}`, `{1,2,6}`,
`{2,3,7}`, `{3,4,8}`, `{4,0,9}`. -/
def expansionThreeCycleFive : UniformHypergraph 3 (Fin 10) where
  edges := {{0, 1, 5}, {1, 2, 6}, {2, 3, 7}, {3, 4, 8}, {4, 0, 9}}
  edge_card e he := by
    simp only [mem_insert, mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl | rfl <;> decide

/-- `expansionThreeCycleFive` is a linear `3`-uniform hypergraph on `Fin 10`. -/
theorem isLinear_expansionThreeCycleFive : expansionThreeCycleFive.IsLinear := by
  rw [isLinear_iff_card_inter_le_one]
  intro e₁ he₁ e₂ he₂ hne
  dsimp only [expansionThreeCycleFive] at he₁ he₂
  simp only [mem_insert, mem_singleton] at he₁ he₂
  rcases he₁ with rfl | rfl | rfl | rfl | rfl <;>
    rcases he₂ with rfl | rfl | rfl | rfl | rfl <;>
    first | exact absurd rfl hne | decide

/-- **Negative witness**: `expansionThreeCycleFive` is NOT Berge-`C_5`-free (`#edges = 5` forms a
rainbow `C_5` on core vertices `0, 1, 2, 3, 4`). -/
theorem not_isBergeFree_expansionThreeCycleFive :
    ¬ expansionThreeCycleFive.IsBergeFree (cycleGraph 5) := by
  rw [isBergeFree_iff, not_not]
  have mem0 : ({0, 1, 5} : Finset (Fin 10)) ∈ expansionThreeCycleFive.edges := mem_insert_self _ _
  have mem1 : ({1, 2, 6} : Finset (Fin 10)) ∈ expansionThreeCycleFive.edges :=
    mem_insert_of_mem (mem_insert_self _ _)
  have mem2 : ({2, 3, 7} : Finset (Fin 10)) ∈ expansionThreeCycleFive.edges :=
    mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))
  have mem3 : ({3, 4, 8} : Finset (Fin 10)) ∈ expansionThreeCycleFive.edges :=
    mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _)))
  have mem4 : ({4, 0, 9} : Finset (Fin 10)) ∈ expansionThreeCycleFive.edges :=
    mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem
      (mem_singleton_self _))))
  have p01 : expansionThreeCycleFive.primalGraph.Adj 0 1 :=
    primalGraph_adj.mpr ⟨by decide, {0, 1, 5}, mem0, by decide, by decide⟩
  have p12 : expansionThreeCycleFive.primalGraph.Adj 1 2 :=
    primalGraph_adj.mpr ⟨by decide, {1, 2, 6}, mem1, by decide, by decide⟩
  have p23 : expansionThreeCycleFive.primalGraph.Adj 2 3 :=
    primalGraph_adj.mpr ⟨by decide, {2, 3, 7}, mem2, by decide, by decide⟩
  have p34 : expansionThreeCycleFive.primalGraph.Adj 3 4 :=
    primalGraph_adj.mpr ⟨by decide, {3, 4, 8}, mem3, by decide, by decide⟩
  have p40 : expansionThreeCycleFive.primalGraph.Adj 4 0 :=
    primalGraph_adj.mpr ⟨by decide, {4, 0, 9}, mem4, by decide, by decide⟩
  let c : expansionThreeCycleFive.primalGraph.Walk 0 0 :=
    .cons p01 (.cons p12 (.cons p23 (.cons p34 (.cons p40 .nil))))
  have hc_cyc : c.IsCycle := by
    rw [Walk.cons_isCycle_iff, Walk.isPath_def]
    refine ⟨?_, ?_⟩
    · change ([1, 2, 3, 4, 0] : List (Fin 10)).Nodup; decide
    · change s((0 : Fin 10), 1) ∉
        ([s(1, 2), s(2, 3), s(3, 4), s(4, 0)] : List (Sym2 (Fin 10)))
      decide
  have h01 : dartEdgeWitness isLinear_expansionThreeCycleFive ⟨(0, 1), p01⟩ = {0, 1, 5} :=
    isLinear_expansionThreeCycleFive.uniqueEdge_eq_of_mem p01 mem0 (by decide) (by decide)
  have h12 : dartEdgeWitness isLinear_expansionThreeCycleFive ⟨(1, 2), p12⟩ = {1, 2, 6} :=
    isLinear_expansionThreeCycleFive.uniqueEdge_eq_of_mem p12 mem1 (by decide) (by decide)
  have h23 : dartEdgeWitness isLinear_expansionThreeCycleFive ⟨(2, 3), p23⟩ = {2, 3, 7} :=
    isLinear_expansionThreeCycleFive.uniqueEdge_eq_of_mem p23 mem2 (by decide) (by decide)
  have h34 : dartEdgeWitness isLinear_expansionThreeCycleFive ⟨(3, 4), p34⟩ = {3, 4, 8} :=
    isLinear_expansionThreeCycleFive.uniqueEdge_eq_of_mem p34 mem3 (by decide) (by decide)
  have h40 : dartEdgeWitness isLinear_expansionThreeCycleFive ⟨(4, 0), p40⟩ = {4, 0, 9} :=
    isLinear_expansionThreeCycleFive.uniqueEdge_eq_of_mem p40 mem4 (by decide) (by decide)
  have hnd : (c.darts.map (dartEdgeWitness isLinear_expansionThreeCycleFive)).Nodup := by
    change [dartEdgeWitness isLinear_expansionThreeCycleFive ⟨(0, 1), p01⟩,
      dartEdgeWitness isLinear_expansionThreeCycleFive ⟨(1, 2), p12⟩,
      dartEdgeWitness isLinear_expansionThreeCycleFive ⟨(2, 3), p23⟩,
      dartEdgeWitness isLinear_expansionThreeCycleFive ⟨(3, 4), p34⟩,
      dartEdgeWitness isLinear_expansionThreeCycleFive ⟨(4, 0), p40⟩].Nodup
    rw [h01, h12, h23, h34, h40]; decide
  exact containsBerge_cycleGraph_of_isCycle isLinear_expansionThreeCycleFive
    (by decide) hc_cyc rfl hnd

end Witnesses

end TauCeti.UniformHypergraph
