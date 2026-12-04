/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.MatchingEnumeration.ForestBound
public import PaperLib.Combinatorics.SimpleGraph.Sachs.PermBridge
public import PaperLib.Combinatorics.SkewSpectrum.BlockDiagonal

/-!
# Edge Deletion Recurrences for Skew Characteristic Polynomials

This module develops matrix and graph edge-deletion operations (`Matrix.deleteEdgeMatrix`) and
proves the Hou–Lei non-even-cycle edge-deletion characteristic polynomial identity together with
its even-coefficient and pendant-edge specializations, plus the canonical linear-order skew
adjacency matrix and concrete witnesses on `pawGraph` and `C₄`.

## Main declarations

* **Matrix edge deletion (`Matrix`)**:
  `Matrix.deleteEdgeMatrix`, `Matrix.deleteEdgeMatrix_def`,
  `Matrix.deleteEdgeMatrix_apply_of_eq`, `Matrix.deleteEdgeMatrix_apply_of_ne`,
  `Matrix.deleteEdgeMatrix_apply`, `Matrix.transpose_deleteEdgeMatrix_eq_neg`.
* **Non-even-cycle and pendant edge-deletion recurrences (`SimpleGraph`)**:
  `SimpleGraph.IsSkewAdjMatrix.deleteEdges_singleton`,
  `SimpleGraph.IsSkewAdjMatrix.charpoly_eq_deleteEdgeMatrix_add_submatrix`,
  `SimpleGraph.IsSkewAdjMatrix.charpoly_eq_deleteEdgeMatrix_add_submatrix_of_simpleCycle`,
  `SimpleGraph.IsSkewAdjMatrix.skewCharpolyCoeff_eq_deleteEdgeMatrix_add_submatrix`,
  `SimpleGraph.IsSkewAdjMatrix.skewCharpolyCoeff_eq_erase_add_erase_of_degree_eq_one`.
* **Canonical linear-order orientation and concrete witnesses (`SimpleGraph`)**:
  `SimpleGraph.linearOrderSkewAdjMatrix`, `SimpleGraph.linearOrderSkewAdjMatrix_def`,
  `SimpleGraph.linearOrderSkewAdjMatrix_apply`,
  `SimpleGraph.isSkewAdjMatrix_linearOrderSkewAdjMatrix`,
  `SimpleGraph.skewCharpolyCoeff_pawGraph_four`,
  `SimpleGraph.not_charpoly_eq_deleteEdgeMatrix_add_submatrix_cycleGraph_four`.
-/

@[expose] public section

open Matrix Polynomial
open scoped Finset

/-! ### 1. Matrix Edge Deletion -/

namespace Matrix

section DeleteEdgeMatrix

variable {V : Type*}

/-- Matrix obtained from `S : Matrix V V ℝ` by zeroing out the undirected pair `e : Sym2 V`. -/
noncomputable def deleteEdgeMatrix (S : Matrix V V ℝ) (e : Sym2 V) : Matrix V V ℝ := by
  classical
  exact Matrix.of fun i j ↦ if s(i, j) = e then 0 else S i j

/-- Definitional unfolding of `Matrix.deleteEdgeMatrix`. -/
theorem deleteEdgeMatrix_def (S : Matrix V V ℝ) (e : Sym2 V) :
    deleteEdgeMatrix S e = by
      classical exact Matrix.of fun i j ↦ if s(i, j) = e then 0 else S i j :=
  rfl

/-- Entrywise evaluation of `Matrix.deleteEdgeMatrix` on the deleted edge. -/
@[simp, grind =]
theorem deleteEdgeMatrix_apply_of_eq {S : Matrix V V ℝ} {e : Sym2 V} {i j : V}
    (h : s(i, j) = e) : deleteEdgeMatrix S e i j = 0 := by
  classical
  dsimp [deleteEdgeMatrix]
  simp [h]

/-- Entrywise evaluation of `Matrix.deleteEdgeMatrix` away from the deleted edge. -/
@[simp, grind =]
theorem deleteEdgeMatrix_apply_of_ne {S : Matrix V V ℝ} {e : Sym2 V} {i j : V}
    (h : s(i, j) ≠ e) : deleteEdgeMatrix S e i j = S i j := by
  classical
  dsimp [deleteEdgeMatrix]
  simp [h]

/-- Entrywise evaluation of `Matrix.deleteEdgeMatrix` with `[DecidableEq V]`. -/
theorem deleteEdgeMatrix_apply [DecidableEq V] (S : Matrix V V ℝ) (e : Sym2 V) (i j : V) :
    deleteEdgeMatrix S e i j = if s(i, j) = e then 0 else S i j := by
  by_cases h : s(i, j) = e <;> simp [h]

/-- Zeroing out an edge preserves skew-symmetry (`Sᵀ = -S`). -/
theorem transpose_deleteEdgeMatrix_eq_neg {S : Matrix V V ℝ} (hS : Sᵀ = -S) (e : Sym2 V) :
    (deleteEdgeMatrix S e)ᵀ = -deleteEdgeMatrix S e := by
  classical
  ext i j
  have hji : S j i = -S i j := by
    simpa only [Matrix.transpose_apply, Matrix.neg_apply] using congrFun (congrFun hS i) j
  rw [Matrix.transpose_apply, Matrix.neg_apply, deleteEdgeMatrix_apply, deleteEdgeMatrix_apply,
    Sym2.eq_swap, hji]
  split_ifs <;> simp

end DeleteEdgeMatrix

end Matrix

/-! ### 2. Non-Even-Cycle and Pendant Edge-Deletion Recurrences -/

namespace SimpleGraph

section SkewDeleteEdge

variable {V : Type*}

/-- Deleting a single edge `e` from `G` yields `IsSkewAdjMatrix` for `deleteEdgeMatrix S e`. -/
theorem IsSkewAdjMatrix.deleteEdges_singleton {G : SimpleGraph V} {S : Matrix V V ℝ}
    (hS : G.IsSkewAdjMatrix S) (e : Sym2 V) :
    (G.deleteEdges {e}).IsSkewAdjMatrix (Matrix.deleteEdgeMatrix S e) := by
  refine ⟨Matrix.transpose_deleteEdgeMatrix_eq_neg hS.transpose_eq_neg e,
    fun i j hij ↦ ?_, fun i j hij ↦ ?_⟩
  · rw [deleteEdges_adj, Set.mem_singleton_iff] at hij
    rw [Matrix.deleteEdgeMatrix_apply_of_ne hij.2]
    exact hS.eq_one_or_neg_one_of_adj hij.1
  · rw [deleteEdges_adj, Set.mem_singleton_iff, not_and_or, not_not] at hij
    rcases hij with hij | hij
    · by_cases he : s(i, j) = e
      · rw [Matrix.deleteEdgeMatrix_apply_of_eq he]
      · rw [Matrix.deleteEdgeMatrix_apply_of_ne he, hS.eq_zero_of_not_adj hij]
    · rw [Matrix.deleteEdgeMatrix_apply_of_eq hij]

end SkewDeleteEdge

section NonEvenCycleDeletion

private lemma biUnion_sym2Map_toFinset {V : Type*} {P : Set V} [DecidableEq V] [DecidableEq P]
    (s : Finset (Sym2 P)) :
    s.biUnion (fun f ↦ ((Function.Embedding.subtype (· ∈ P)).sym2Map f).toFinset) =
      (s.biUnion Sym2.toFinset).map (Function.Embedding.subtype (· ∈ P)) := by
  ext x
  simp only [Finset.mem_biUnion, Finset.mem_map, Sym2.mem_toFinset]
  refine ⟨fun ⟨f, hf, hxf⟩ ↦ ?_, fun ⟨y, ⟨f, hf, hy⟩, hyx⟩ ↦ ?_⟩
  · change x ∈ Sym2.map Subtype.val f at hxf
    obtain ⟨y, hy, hyx⟩ := Sym2.mem_map.mp hxf
    exact ⟨y, ⟨f, hf, hy⟩, hyx⟩
  · exact ⟨f, hf, Sym2.mem_map.mpr ⟨y, hy, hyx⟩⟩

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma elemEvenSubgraphs_deleteEdges_card_sum {G : SimpleGraph V} {S : Matrix V V ℝ}
    (hS : G.IsSkewAdjMatrix S) {u v : V}
    (hno : ∀ c : Equiv.Perm V, G.IsEvenDicycle c → s(u, v) ∉ dicycleEdges c)
    (k : ℕ) :
    ∑ U ∈ ((G.elemEvenSubgraphs (2 * k)).filter (fun U ↦ 0 < U.cycleCount)).filter
        (fun U ↦ s(u, v) ∉ U.edges),
        (-1 : ℝ) ^ (U.posCycleCount S) * (2 : ℝ) ^ U.cycleCount =
      ∑ U ∈ ((G.deleteEdges {s(u, v)}).elemEvenSubgraphs (2 * k)).filter
        (fun U ↦ 0 < U.cycleCount),
        (-1 : ℝ) ^ (U.posCycleCount (Matrix.deleteEdgeMatrix S s(u, v))) *
          (2 : ℝ) ^ U.cycleCount := by
  classical
  let e : Sym2 V := s(u, v)
  let G' := G.deleteEdges {e}
  let S' := Matrix.deleteEdgeMatrix S e
  have hS' : G'.IsSkewAdjMatrix S' := hS.deleteEdges_singleton e
  have hmem_iff : ∀ U : ElemEvenSubgraph V,
      (G.IsElemEvenSubgraph (2 * k) U ∧ 0 < U.cycleCount ∧ e ∉ U.edges) ↔
      (G'.IsElemEvenSubgraph (2 * k) U ∧ 0 < U.cycleCount) := by
    intro U
    constructor
    · rintro ⟨hU, hUc, hne⟩
      refine ⟨⟨fun f hf ↦ ?_, fun C hC ↦ ?_, hU.2.2.1, hU.2.2.2.1, hU.2.2.2.2.1,
        hU.2.2.2.2.2⟩, hUc⟩
      · have hfG : f ∈ G.edgeSet := hU.1 f hf
        have hfe : f ≠ e := fun h ↦ hne (h ▸ hf)
        rw [edgeSet_deleteEdges, Set.mem_sdiff, Set.mem_singleton_iff]
        exact ⟨hfG, hfe⟩
      · obtain ⟨c, hc, rfl⟩ := hU.2.1 C hC
        have hnot : e ∉ dicycleEdges c := hno c hc
        refine ⟨c, ⟨hc.isCycle, hc.four_le_card_support, hc.even_card_support, fun x hx ↦ ?_⟩, rfl⟩
        rw [deleteEdges_adj, Set.mem_singleton_iff]
        exact ⟨hc.adj_apply hx, fun hEq ↦ hnot (hEq ▸ mem_dicycleEdges_iff.mpr ⟨x, hx, rfl⟩)⟩
    · rintro ⟨hU, hUc⟩
      have hG'_le : G' ≤ G := deleteEdges_le {e}
      have hU_G : G.IsElemEvenSubgraph (2 * k) U :=
        ⟨fun f hf ↦ edgeSet_mono hG'_le (hU.1 f hf),
         fun C hC ↦ let ⟨c, hc, hCeq⟩ := hU.2.1 C hC
           ⟨c, ⟨hc.isCycle, hc.four_le_card_support, hc.even_card_support,
             fun x hx ↦ hG'_le (hc.adj_apply hx)⟩, hCeq⟩,
         hU.2.2.1, hU.2.2.2.1, hU.2.2.2.2.1, hU.2.2.2.2.2⟩
      refine ⟨hU_G, hUc, fun heU ↦ ?_⟩
      have he' := hU.1 e heU
      rw [edgeSet_deleteEdges, Set.mem_sdiff, Set.mem_singleton_iff] at he'
      exact he'.2 rfl
  have hfin_eq :
      ((G.elemEvenSubgraphs (2 * k)).filter (fun U ↦ 0 < U.cycleCount)).filter
          (fun U ↦ e ∉ U.edges) =
        (G'.elemEvenSubgraphs (2 * k)).filter (fun U ↦ 0 < U.cycleCount) := by
    ext U
    simp only [Finset.mem_filter, mem_elemEvenSubgraphs_iff]
    constructor
    · rintro ⟨⟨hU, hUc⟩, hne⟩; exact (hmem_iff U).mp ⟨hU, hUc, hne⟩
    · rintro ⟨hU, hUc⟩
      obtain ⟨h1, h2, h3⟩ := (hmem_iff U).mpr ⟨hU, hUc⟩
      exact ⟨⟨h1, h2⟩, h3⟩
  rw [hfin_eq]
  refine Finset.sum_congr rfl fun U hU ↦ ?_
  have hpos_eq : U.posCycleCount S = U.posCycleCount S' := by
    rw [ElemEvenSubgraph.posCycleCount_def, ElemEvenSubgraph.posCycleCount_def]
    congr 1; ext C
    simp only [Finset.mem_filter, and_congr_right_iff]
    intro hC
    have hU' := mem_elemEvenSubgraphs_iff.mp (Finset.mem_filter.mp hU).1
    obtain ⟨c, hc, rfl⟩ := hU'.2.1 C hC
    have hcG : G.IsEvenDicycle c :=
      ⟨hc.isCycle, hc.four_le_card_support, hc.even_card_support,
        fun x hx ↦ (deleteEdges_le {e}) (hc.adj_apply hx)⟩
    have hcs : cycleSign S s(c, c⁻¹) = cycleSign S' s(c, c⁻¹) := by
      rw [cycleSign_pair_inv hS.transpose_eq_neg hc.even_card_support,
        cycleSign_pair_inv hS'.transpose_eq_neg hc.even_card_support,
        dicycleSign_eq_prod, dicycleSign_eq_prod]
      refine Finset.prod_congr rfl fun x hx ↦ ?_
      have hne : s(x, c x) ≠ e :=
        fun hEq ↦ hno c hcG (mem_dicycleEdges_iff.mpr ⟨x, hx, hEq⟩)
      exact (Matrix.deleteEdgeMatrix_apply_of_ne hne).symm
    rw [hcs]
  rw [hpos_eq]

private lemma support_ofSubtype_eq_map {P : Set V} [DecidablePred (· ∈ P)]
    [Fintype P] [DecidableEq P] (c : Equiv.Perm P) :
    (Equiv.Perm.ofSubtype c).support = c.support.map (Function.Embedding.subtype (· ∈ P)) := by
  ext x
  rw [Equiv.Perm.mem_support, Finset.mem_map]
  by_cases hx : x ∈ P
  · refine ⟨fun hne ↦ ?_, ?_⟩
    · refine ⟨⟨x, hx⟩, Equiv.Perm.mem_support.mpr fun hc ↦ hne ?_, rfl⟩
      simpa [Equiv.Perm.ofSubtype_apply_of_mem c hx] using congrArg Subtype.val hc
    · rintro ⟨⟨y, hy⟩, hyc, rfl⟩
      rw [Equiv.Perm.ofSubtype_apply_of_mem c hx]
      intro heq
      exact Equiv.Perm.mem_support.mp hyc (Subtype.ext (by simpa using heq))
  · simp only [Equiv.Perm.ofSubtype_apply_of_not_mem c hx, ne_eq, not_true_eq_false, false_iff]
    rintro ⟨⟨y, hy⟩, _, rfl⟩
    exact hx hy

private lemma biUnion_pairMap_cycleSupport {P : Set V} [DecidablePred (· ∈ P)]
    [Fintype P] [DecidableEq P] (s : Finset (Sym2 (Equiv.Perm P))) :
    let pairMap : Sym2 (Equiv.Perm P) → Sym2 (Equiv.Perm V) :=
      Sym2.map (Equiv.Perm.ofSubtype (p := (· ∈ P)))
    s.biUnion (fun C ↦ cycleSupport (pairMap C)) =
      (s.biUnion cycleSupport).map (Function.Embedding.subtype (· ∈ P)) := by
  intro pairMap
  have hcycsupp : ∀ C : Sym2 (Equiv.Perm P),
      cycleSupport (pairMap C) = (cycleSupport C).map (Function.Embedding.subtype (· ∈ P)) := by
    intro C
    induction C using Sym2.ind with | _ c₁ c₂ =>
      simp only [pairMap, Sym2.map_mk, cycleSupport_mk, Finset.map_union]
      rw [support_ofSubtype_eq_map c₁, support_ofSubtype_eq_map c₂]
  ext x
  simp only [Finset.mem_biUnion, Finset.mem_map]
  refine ⟨fun ⟨C, hC, hx⟩ ↦ ?_, fun ⟨y, ⟨C, hC, hy⟩, hyx⟩ ↦ ?_⟩
  · rw [hcycsupp, Finset.mem_map] at hx
    obtain ⟨y, hy, hyx⟩ := hx
    exact ⟨y, ⟨C, hC, hy⟩, hyx⟩
  · exact ⟨C, hC, by rw [hcycsupp]; exact Finset.mem_map.mpr ⟨y, hy, hyx⟩⟩

private lemma sym2_map_injective {α β : Type*} {f : α → β} (hf : Function.Injective f) :
    Function.Injective (Sym2.map f) := by
  intro x y hxy
  induction x using Sym2.ind with | _ a₁ a₂ =>
    induction y using Sym2.ind with | _ b₁ b₂ =>
      simp only [Sym2.map_mk, Sym2.eq_iff] at hxy
      rcases hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [hf h1, hf h2]
      · rw [hf h1, hf h2, Sym2.eq_swap]

omit [Fintype V] [DecidableEq V] in
private lemma isCycle_ofSubtype {P : Set V} [DecidablePred (· ∈ P)]
    {c : Equiv.Perm P} (hc : c.IsCycle) : (Equiv.Perm.ofSubtype (p := (· ∈ P)) c).IsCycle := by
  obtain ⟨x, hx, hsame⟩ := hc
  let emb : Equiv.Perm P →* Equiv.Perm V := Equiv.Perm.ofSubtype (p := (· ∈ P))
  refine ⟨x.1, ?_, fun y hy ↦ ?_⟩
  · intro heq
    rw [Equiv.Perm.ofSubtype_apply_of_mem c x.2] at heq
    exact hx (Subtype.ext heq)
  · have hyP : y ∈ P := by
      by_contra hnot
      exact hy (Equiv.Perm.ofSubtype_apply_of_not_mem c hnot)
    have hyc : c ⟨y, hyP⟩ ≠ ⟨y, hyP⟩ := fun heq ↦ hy <| by
      rw [Equiv.Perm.ofSubtype_apply_of_mem c hyP]
      exact congrArg Subtype.val heq
    obtain ⟨m, hm⟩ := hsame hyc
    refine ⟨m, ?_⟩
    change ((emb c ^ m) x.1) = y
    rw [← map_zpow emb c m, Equiv.Perm.ofSubtype_apply_of_mem _ x.2, hm]

private lemma finset_biUnion_map {α β γ : Type*} [DecidableEq γ] (s : Finset α) (f : α ↪ β)
    (g : β → Finset γ) : (s.map f).biUnion g = s.biUnion (fun x ↦ g (f x)) := by
  ext z; simp

private lemma subtypePerm_cycle_of_support_subset {P : Set V} [DecidablePred (· ∈ P)]
    [Fintype P] [DecidableEq P] {c : Equiv.Perm V} (hc : c.IsCycle)
    (hP : ∀ x ∈ c.support, x ∈ P) :
    ∃ c'' : Equiv.Perm P,
      Equiv.Perm.ofSubtype c'' = c ∧ c''.IsCycle ∧ #c''.support = #c.support := by
  have hP_iff : ∀ x : V, c x ∈ P ↔ x ∈ P := fun x ↦ by
    by_cases hxs : x ∈ c.support
    · exact ⟨fun _ ↦ hP x hxs, fun _ ↦ hP (c x) (Equiv.Perm.apply_mem_support.mpr hxs)⟩
    · have hfx : c x = x := Equiv.Perm.notMem_support.mp hxs
      rw [hfx]
  let c'' : Equiv.Perm P := c.subtypePerm hP_iff
  have hc''_eq : Equiv.Perm.ofSubtype c'' = c := by
    ext x
    by_cases hx : x ∈ P
    · simp [c'', Equiv.Perm.ofSubtype_apply_of_mem _ hx]
    · have hx' : x ∉ c.support := fun hxs ↦ hx (hP x hxs)
      rw [Equiv.Perm.ofSubtype_apply_of_not_mem _ hx, Equiv.Perm.notMem_support.mp hx']
  have hcard'' : #c''.support = #c.support := by
    rw [← hc''_eq, support_ofSubtype_eq_map, Finset.card_map]
  have hc''_cyc : c''.IsCycle := by
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (by linarith [hc.two_le_card_support] : 0 < #c.support)
    have hpow_nat : ∀ (n : ℕ) (a : P), ((c'' ^ n) a).1 = (c ^ n) a.1 := fun n a ↦ by
      induction n with
      | zero => rfl
      | succ n hn =>
        rw [pow_succ', Equiv.Perm.mul_apply, pow_succ', Equiv.Perm.mul_apply, ← hn]
        rfl
    have hinv : ∀ b : P, (c''⁻¹ b).1 = c⁻¹ b.1 := fun b ↦ by
      have hb : (Equiv.Perm.ofSubtype c''⁻¹) b.1 = (c''⁻¹ b).1 :=
        Equiv.Perm.ofSubtype_apply_of_mem c''⁻¹ b.2
      rw [map_inv, hc''_eq] at hb
      exact hb.symm
    have hpow_inv : ∀ (n : ℕ) (a : P), ((c''⁻¹ ^ n) a).1 = (c⁻¹ ^ n) a.1 := fun n a ↦ by
      induction n with
      | zero => rfl
      | succ n hn =>
        rw [pow_succ', Equiv.Perm.mul_apply, pow_succ', Equiv.Perm.mul_apply, ← hn]
        exact hinv _
    refine ⟨⟨x, hP x hx⟩, ?_, fun y hy ↦ ?_⟩
    · simp only [ne_eq, Subtype.ext_iff, c'', Equiv.Perm.subtypePerm_apply]
      exact Equiv.Perm.mem_support.mp hx
    · have hy' : y.1 ∈ c.support := by
        rw [← hc''_eq, support_ofSubtype_eq_map, Finset.mem_map]
        exact ⟨y, Equiv.Perm.mem_support.mpr hy, rfl⟩
      obtain ⟨m, hm⟩ := hc.sameCycle (Equiv.Perm.mem_support.mp hx) (Equiv.Perm.mem_support.mp hy')
      refine ⟨m, Subtype.ext ?_⟩
      cases m with
      | ofNat n =>
        simp only [Int.ofNat_eq_natCast, zpow_natCast] at hm ⊢
        exact (hpow_nat n _).trans hm
      | negSucc n =>
        simp only [zpow_negSucc, ← inv_pow] at hm ⊢
        exact (hpow_inv (n + 1) _).trans hm
  exact ⟨c'', hc''_eq, hc''_cyc, hcard''⟩

private lemma elemEvenSubgraphs_induce_card_sum {G : SimpleGraph V} {S : Matrix V V ℝ}
    (hS : G.IsSkewAdjMatrix S) {u v : V} (huv : G.Adj u v)
    (k : ℕ) (hk : 1 ≤ k) :
    ∑ U ∈ ((G.elemEvenSubgraphs (2 * k)).filter (fun U ↦ 0 < U.cycleCount)).filter
        (fun U ↦ s(u, v) ∈ U.edges),
        (-1 : ℝ) ^ (U.posCycleCount S) * (2 : ℝ) ^ U.cycleCount =
      ∑ U ∈ ((G.induce {w : V | w ≠ u ∧ w ≠ v}).elemEvenSubgraphs (2 * k - 2)).filter
        (fun U ↦ 0 < U.cycleCount),
        (-1 : ℝ) ^ (U.posCycleCount (S.submatrix
          (Subtype.val : {w : V | w ≠ u ∧ w ≠ v} → V) Subtype.val)) *
          (2 : ℝ) ^ U.cycleCount := by
  classical
  let e : Sym2 V := s(u, v)
  let P : Set V := {w : V | w ≠ u ∧ w ≠ v}
  let fP : P → V := Subtype.val
  let G'' := G.induce P
  let S'' := S.submatrix fP fP
  have hS'' : G''.IsSkewAdjMatrix S'' := hS.induce P
  let emb : P ↪ V := Function.Embedding.subtype (· ∈ P)
  let permEmb : Equiv.Perm P →* Equiv.Perm V := Equiv.Perm.ofSubtype (p := (· ∈ P))
  let pairMap : Sym2 (Equiv.Perm P) → Sym2 (Equiv.Perm V) := Sym2.map permEmb
  have hpairInj : Function.Injective pairMap := sym2_map_injective Equiv.Perm.ofSubtype_injective
  let lift : ElemEvenSubgraph P → ElemEvenSubgraph V := fun U'' ↦
    ⟨insert e (U''.edges.map emb.sym2Map), U''.cycles.map ⟨pairMap, hpairInj⟩⟩
  have hsupp_ofSub : ∀ c : Equiv.Perm P, (permEmb c).support = c.support.map emb :=
    support_ofSubtype_eq_map
  have hpair_eq : ∀ c : Equiv.Perm P, pairMap s(c, c⁻¹) = s(permEmb c, (permEmb c)⁻¹) := fun c ↦ by
    simp only [pairMap, Sym2.map_mk, map_inv]
  have hcycsupp : ∀ C : Sym2 (Equiv.Perm P), cycleSupport (pairMap C) = (cycleSupport C).map emb :=
    fun C ↦ by
      induction C using Sym2.ind with | _ c₁ c₂ =>
        simp only [pairMap, Sym2.map_mk, cycleSupport_mk, Finset.map_union]
        rw [hsupp_ofSub c₁, hsupp_ofSub c₂]
  have he_toF : e.toFinset = {u, v} := Sym2.toFinset_mk_eq
  have he_disj_map : ∀ s : Finset P, Disjoint e.toFinset (s.map emb) := fun s ↦ by
    rw [he_toF, Finset.disjoint_left]
    intro x hx hmap
    obtain ⟨⟨y, hy⟩, _, rfl⟩ := Finset.mem_map.mp hmap
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with hxu | hxv
    · exact hy.1 hxu
    · exact hy.2 hxv
  have hlift_isCycle : ∀ c : Equiv.Perm P, G''.IsEvenDicycle c → G.IsEvenDicycle (permEmb c) := by
    intro c hc
    have hcard : #(permEmb c).support = #c.support := by
      rw [hsupp_ofSub, Finset.card_map]
    refine ⟨isCycle_ofSubtype hc.isCycle, hcard ▸ hc.four_le_card_support,
      hcard ▸ hc.even_card_support, fun x hx ↦ ?_⟩
    rw [hsupp_ofSub, Finset.mem_map] at hx
    obtain ⟨⟨y, hy⟩, hyc, rfl⟩ := hx
    change G.Adj y (permEmb c y)
    rw [show permEmb c y = (c ⟨y, hy⟩).1 from Equiv.Perm.ofSubtype_apply_of_mem c hy]
    exact hc.adj_apply hyc
  have hlift_csign : ∀ c : Equiv.Perm P, G''.IsEvenDicycle c →
      cycleSign S (pairMap s(c, c⁻¹)) = cycleSign S'' s(c, c⁻¹) := fun c hc ↦ by
    rw [hpair_eq, cycleSign_pair_inv hS.transpose_eq_neg (hlift_isCycle c hc).even_card_support,
      cycleSign_pair_inv hS''.transpose_eq_neg hc.even_card_support,
      dicycleSign_eq_prod, dicycleSign_eq_prod, hsupp_ofSub, Finset.prod_map]
    refine Finset.prod_congr rfl fun y _ ↦ ?_
    change S y.1 (permEmb c y.1) = S y.1 (c y).1
    rw [show permEmb c y.1 = (c y).1 from Equiv.Perm.ofSubtype_apply_of_mem c y.2]
  have hsupp_lift : ∀ U'' : ElemEvenSubgraph P,
      (lift U'').edges.biUnion Sym2.toFinset ∪ (lift U'').cycles.biUnion cycleSupport =
        e.toFinset ∪
          (U''.edges.biUnion Sym2.toFinset ∪ U''.cycles.biUnion cycleSupport).map emb := by
    intro U''
    dsimp [lift]
    rw [Finset.biUnion_insert, finset_biUnion_map, finset_biUnion_map, Finset.map_union]
    erw [biUnion_sym2Map_toFinset, biUnion_pairMap_cycleSupport]
    rw [Finset.union_assoc]
  have hP_not_mem_sym2 : ∀ (x : V) (f'' : Sym2 P), x ∉ P → x ∉ (emb.sym2Map f'').toFinset := by
    intro x f'' hnx hx
    rw [Sym2.mem_toFinset] at hx
    change x ∈ Sym2.map Subtype.val f'' at hx
    obtain ⟨⟨y, hy⟩, _, rfl⟩ := Sym2.mem_map.mp hx
    exact hnx hy
  have he_disj_sym2 : ∀ f'' : Sym2 P, Disjoint e.toFinset (emb.sym2Map f'').toFinset := by
    intro f''
    rw [he_toF, Finset.disjoint_left]
    intro x hx hfx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hP_not_mem_sym2 _ f'' (fun h ↦ h.1 rfl) hfx
    · exact hP_not_mem_sym2 _ f'' (fun h ↦ h.2 rfl) hfx
  have hdisj_sym2Map : ∀ {f₁ f₂ : Sym2 P},
      Disjoint (emb.sym2Map f₁).toFinset (emb.sym2Map f₂).toFinset →
      Disjoint f₁.toFinset f₂.toFinset := by
    intro f₁ f₂ hd
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    exact Finset.disjoint_left.mp hd
      (Sym2.mem_toFinset.mpr (Sym2.mem_map.mpr ⟨x, Sym2.mem_toFinset.mp hx1, rfl⟩))
      (Sym2.mem_toFinset.mpr (Sym2.mem_map.mpr ⟨x, Sym2.mem_toFinset.mp hx2, rfl⟩))
  have hdisj_sym2Map_of : ∀ {f₁ f₂ : Sym2 P},
      Disjoint f₁.toFinset f₂.toFinset →
      Disjoint (emb.sym2Map f₁).toFinset (emb.sym2Map f₂).toFinset := by
    intro f₁ f₂ hd
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rw [Sym2.mem_toFinset] at hx1 hx2
    change x ∈ Sym2.map Subtype.val f₁ at hx1
    change x ∈ Sym2.map Subtype.val f₂ at hx2
    obtain ⟨y₁, hy₁, rfl⟩ := Sym2.mem_map.mp hx1
    obtain ⟨y₂, hy₂, heq⟩ := Sym2.mem_map.mp hx2
    exact Finset.disjoint_left.mp hd (Sym2.mem_toFinset.mpr hy₁)
      (Sym2.mem_toFinset.mpr (emb.injective heq ▸ hy₂))
  have hpre_sub : ∀ U : ElemEvenSubgraph V, G.IsElemEvenSubgraph (2 * k) U → e ∈ U.edges →
      ∃ U'' : ElemEvenSubgraph P, G''.IsElemEvenSubgraph (2 * k - 2) U'' ∧ lift U'' = U := by
    intro U hU heU
    have hP_edge : ∀ e' ∈ U.edges.erase e, ∀ x ∈ e', x ∈ P := fun e' he' x hx ↦ by
      have hnot : x ∉ e.toFinset := Finset.disjoint_right.mp
        (hU.2.2.1 heU (Finset.mem_of_mem_erase he') (Finset.ne_of_mem_erase he').symm)
        (Sym2.mem_toFinset.mpr hx)
      rw [he_toF, Finset.mem_insert, Finset.mem_singleton, not_or] at hnot; exact hnot
    have hP_cyc : ∀ C ∈ U.cycles, ∀ c, G.IsEvenDicycle c → C = s(c, c⁻¹) →
        ∀ x ∈ c.support, x ∈ P := fun C hC c _ hCeq x hx ↦ by
      have hnot : x ∉ e.toFinset := Finset.disjoint_right.mp (hU.2.2.2.2.1 heU hC)
        (by rw [hCeq, cycleSupport_pair_inv]; exact hx)
      rw [he_toF, Finset.mem_insert, Finset.mem_singleton, not_or] at hnot; exact hnot
    let edges'' : Finset (Sym2 P) :=
      (U.edges.erase e).preimage emb.sym2Map emb.sym2Map.injective.injOn
    have hedges''_map : edges''.map emb.sym2Map = U.edges.erase e := by
      ext f; simp only [edges'', Finset.mem_map, Finset.mem_preimage]
      refine ⟨fun ⟨_, ha, h⟩ ↦ h ▸ ha, fun hf ↦ ?_⟩
      induction f using Sym2.ind with | _ a b =>
        exact ⟨s(⟨a, hP_edge _ hf a (Sym2.mem_mk_left a b)⟩,
          ⟨b, hP_edge _ hf b (Sym2.mem_mk_right a b)⟩), hf, rfl⟩
    let cycles'' : Finset (Sym2 (Equiv.Perm P)) := U.cycles.preimage pairMap hpairInj.injOn
    have hcycles''_map : cycles''.map ⟨pairMap, hpairInj⟩ = U.cycles := by
      ext C; simp only [cycles'', Finset.mem_map, Finset.mem_preimage, Function.Embedding.coeFn_mk]
      refine ⟨fun ⟨_, ha, h⟩ ↦ h ▸ ha, fun hC ↦ ?_⟩
      obtain ⟨c, hc, hCeq⟩ := hU.2.1 C hC
      obtain ⟨c'', hc''_eq, _, _⟩ := subtypePerm_cycle_of_support_subset hc.isCycle
        (hP_cyc C hC c hc hCeq)
      exact ⟨s(c'', c''⁻¹), by rw [hpair_eq, hc''_eq, ← hCeq]; exact hC,
        by rw [hpair_eq, hc''_eq, ← hCeq]⟩
    have hc''_isEven : ∀ C'' ∈ cycles'', ∃ c'', G''.IsEvenDicycle c'' ∧ C'' = s(c'', c''⁻¹) := by
      intro C'' hC''
      have hC_mem : pairMap C'' ∈ U.cycles := Finset.mem_preimage.mp hC''
      obtain ⟨c, hc, hCeq⟩ := hU.2.1 (pairMap C'') hC_mem
      obtain ⟨c'', hc''_eq, hc''_cyc, hcard''⟩ := subtypePerm_cycle_of_support_subset hc.isCycle
        (hP_cyc _ hC_mem c hc hCeq)
      refine ⟨c'', ⟨hc''_cyc, hcard'' ▸ hc.four_le_card_support, hcard'' ▸ hc.even_card_support,
        fun y hy ↦ ?_⟩, by apply hpairInj; rw [hpair_eq, hc''_eq, ← hCeq]⟩
      have hy' : y.1 ∈ c.support := by
        rw [← hc''_eq, hsupp_ofSub, Finset.mem_map]; exact ⟨y, hy, rfl⟩
      change G.Adj y.1 (c'' y).1
      rw [show (c'' y).1 = c y.1 from by
        rw [← hc''_eq]; exact (Equiv.Perm.ofSubtype_apply_of_mem c'' y.2).symm]
      exact hc.adj_apply hy'
    have hedges''_adj : ∀ f ∈ edges'', f ∈ G''.edgeSet := fun f hf ↦ by
      have hadj := hU.1 _ (Finset.mem_of_mem_erase (Finset.mem_preimage.mp hf))
      induction f using Sym2.ind with | _ a b => exact hadj
    have hedges''_disj : ∀ ⦃e₁⦄, e₁ ∈ edges'' → ∀ ⦃e₂⦄, e₂ ∈ edges'' → e₁ ≠ e₂ →
        Disjoint e₁.toFinset e₂.toFinset := fun e₁ h₁ e₂ h₂ hne ↦ hdisj_sym2Map <|
      hU.2.2.1 (Finset.mem_of_mem_erase (Finset.mem_preimage.mp h₁))
        (Finset.mem_of_mem_erase (Finset.mem_preimage.mp h₂))
        (fun h ↦ hne (emb.sym2Map.injective h))
    have hcyc''_disj : ∀ ⦃C₁⦄, C₁ ∈ cycles'' → ∀ ⦃C₂⦄, C₂ ∈ cycles'' → C₁ ≠ C₂ →
        Disjoint (cycleSupport C₁) (cycleSupport C₂) := fun C₁ h₁ C₂ h₂ hne ↦ by
      have hd := hU.2.2.2.1 (Finset.mem_preimage.mp h₁) (Finset.mem_preimage.mp h₂)
        (fun h ↦ hne (hpairInj h))
      rwa [hcycsupp, hcycsupp, Finset.disjoint_map] at hd
    have hec''_disj : ∀ ⦃f⦄, f ∈ edges'' → ∀ ⦃C⦄, C ∈ cycles'' →
        Disjoint f.toFinset (cycleSupport C) := fun f hf C hC ↦ by
      have hd := hU.2.2.2.2.1 (Finset.mem_of_mem_erase (Finset.mem_preimage.mp hf))
        (Finset.mem_preimage.mp hC)
      rw [hcycsupp, Finset.disjoint_left] at hd
      rw [Finset.disjoint_left]
      intro x hxf hxC
      exact hd (Sym2.mem_toFinset.mpr (Sym2.mem_map.mpr ⟨x, Sym2.mem_toFinset.mp hxf, rfl⟩))
        (Finset.mem_map_of_mem emb hxC)
    let U'' : ElemEvenSubgraph P := ⟨edges'', cycles''⟩
    have hlift_eq : lift U'' = U := by
      ext f
      · dsimp [lift, U'']; rw [hedges''_map, Finset.insert_erase heU]
      · dsimp [lift, U'']; rw [hcycles''_map]
    have hcard_U'' : #(U''.edges.biUnion Sym2.toFinset ∪ U''.cycles.biUnion cycleSupport) =
        2 * k - 2 := by
      have hcard_full := hU.2.2.2.2.2
      rw [← hlift_eq, hsupp_lift U'', Finset.card_union_of_disjoint (he_disj_map _), he_toF,
        Finset.card_pair huv.ne, Finset.card_map] at hcard_full
      omega
    exact ⟨U'', ⟨hedges''_adj, hc''_isEven, hedges''_disj, hcyc''_disj, hec''_disj, hcard_U''⟩,
      hlift_eq⟩
  refine (Finset.sum_nbij lift (fun U'' hU'' ↦ ?_) (fun U₁ h₁ U₂ h₂ hEq ↦ ?_)
    (fun U hU ↦ ?_) (fun U'' hU'' ↦ ?_)).symm
  · obtain ⟨hU''_mem, hU''_pos⟩ := Finset.mem_filter.mp hU''
    have hU''_g := mem_elemEvenSubgraphs_iff.mp hU''_mem
    have hU_g : G.IsElemEvenSubgraph (2 * k) (lift U'') := by
      refine ⟨fun f hf ↦ ?_, fun C hC ↦ ?_, fun f₁ h₁ f₂ h₂ hne ↦ ?_,
        fun C₁ h₁ C₂ h₂ hne ↦ ?_, fun f hf C hC ↦ ?_, ?_⟩
      · simp only [lift, Finset.mem_insert, Finset.mem_map] at hf
        rcases hf with rfl | ⟨f'', hf'', rfl⟩
        · exact huv
        · have hadj := hU''_g.1 f'' hf''
          induction f'' using Sym2.ind with | _ a b => exact hadj
      · simp only [lift, Finset.mem_map, Function.Embedding.coeFn_mk] at hC
        obtain ⟨C'', hC'', rfl⟩ := hC; obtain ⟨c'', hc'', rfl⟩ := hU''_g.2.1 C'' hC''
        exact ⟨permEmb c'', hlift_isCycle c'' hc'', hpair_eq c''⟩
      · simp only [lift, Finset.mem_insert, Finset.mem_map] at h₁ h₂
        rcases h₁ with rfl | ⟨f₁, hf₁, rfl⟩ <;> rcases h₂ with rfl | ⟨f₂, hf₂, rfl⟩
        · exact (hne rfl).elim
        · exact he_disj_sym2 f₂
        · exact (he_disj_sym2 f₁).symm
        · exact hdisj_sym2Map_of (hU''_g.2.2.1 hf₁ hf₂ fun h ↦ hne (by rw [h]))
      · simp only [lift, Finset.mem_map, Function.Embedding.coeFn_mk] at h₁ h₂
        obtain ⟨C₁, hC₁, rfl⟩ := h₁; obtain ⟨C₂, hC₂, rfl⟩ := h₂
        rw [hcycsupp, hcycsupp, Finset.disjoint_map]
        exact hU''_g.2.2.2.1 hC₁ hC₂ fun h ↦ hne (by rw [h])
      · simp only [lift, Finset.mem_insert, Finset.mem_map,
          Function.Embedding.coeFn_mk] at hf hC
        obtain ⟨C'', hC'', rfl⟩ := hC
        rcases hf with rfl | ⟨f'', hf'', rfl⟩
        · rw [hcycsupp]; exact he_disj_map _
        · rw [hcycsupp, Finset.disjoint_left]; intro x hxf hxC
          rw [Sym2.mem_toFinset] at hxf; change x ∈ Sym2.map Subtype.val f'' at hxf
          obtain ⟨y₁, hy₁, rfl⟩ := Sym2.mem_map.mp hxf
          obtain ⟨y₂, hy₂, heq⟩ := Finset.mem_map.mp hxC
          exact Finset.disjoint_left.mp (hU''_g.2.2.2.2.1 hf'' hC'')
            (Sym2.mem_toFinset.mpr hy₁) (emb.injective heq ▸ hy₂)
      · rw [hsupp_lift U'', Finset.card_union_of_disjoint (he_disj_map _), he_toF,
          Finset.card_pair huv.ne, Finset.card_map, hU''_g.2.2.2.2.2]
        omega
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨mem_elemEvenSubgraphs_iff.mpr hU_g, ?_⟩,
      Finset.mem_insert_self _ _⟩
    simpa [lift, ElemEvenSubgraph.cycleCount_def] using hU''_pos
  · have he_not_map : ∀ U₀ : ElemEvenSubgraph P, e ∉ U₀.edges.map emb.sym2Map := by
      intro U₀ hm; obtain ⟨f'', _, hfe⟩ := Finset.mem_map.mp hm
      exact hP_not_mem_sym2 u f'' (fun h ↦ h.1 rfl)
        (by rw [hfe, he_toF]; exact Finset.mem_insert_self _ _)
    have hed : U₁.edges = U₂.edges := by
      have hmap :=
        congrArg (fun s : Finset (Sym2 V) ↦ s.erase e) (congrArg ElemEvenSubgraph.edges hEq)
      dsimp [lift] at hmap
      rw [Finset.erase_insert (he_not_map U₁), Finset.erase_insert (he_not_map U₂)] at hmap
      exact Finset.map_injective emb.sym2Map hmap
    exact ElemEvenSubgraph.ext hed <|
      Finset.map_injective ⟨pairMap, hpairInj⟩ (congrArg ElemEvenSubgraph.cycles hEq)
  · obtain ⟨hUm, heU⟩ := Finset.mem_filter.mp hU
    obtain ⟨hUg, hUp⟩ := Finset.mem_filter.mp hUm
    obtain ⟨U'', hU''_g, hlift_eq⟩ := hpre_sub U (mem_elemEvenSubgraphs_iff.mp hUg) heU
    exact ⟨U'', Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨mem_elemEvenSubgraphs_iff.mpr hU''_g,
      by rw [← hlift_eq] at hUp; simpa [lift, ElemEvenSubgraph.cycleCount_def] using hUp⟩),
      hlift_eq⟩
  · obtain ⟨hU''_mem, _⟩ := Finset.mem_filter.mp hU''
    have hU''_g := mem_elemEvenSubgraphs_iff.mp hU''_mem
    have hcnt : (lift U'').cycleCount = U''.cycleCount := by
      simp [lift, ElemEvenSubgraph.cycleCount_def]
    have hpos : (lift U'').posCycleCount S = U''.posCycleCount S'' := by
      rw [ElemEvenSubgraph.posCycleCount_def, ElemEvenSubgraph.posCycleCount_def]
      dsimp [lift]
      rw [Finset.filter_map]
      refine (Finset.card_map _).trans ?_
      congr 1; ext C''
      simp only [Finset.mem_filter, Function.Embedding.coeFn_mk, Function.comp_apply,
        and_congr_right_iff]
      intro hC''
      obtain ⟨c'', hc'', rfl⟩ := hU''_g.2.1 C'' hC''
      rw [hlift_csign c'' hc'']
    rw [hcnt, hpos]

/-- **Non-Even-Cycle Edge-Deletion Identity (`Lemma \label{cut}`)**: if an edge `s(u, v)` of `G`
lies on no even dicycle of `G`, then for every skew adjacency matrix `S` of `G`,
`S.charpoly = (deleteEdgeMatrix S s(u, v)).charpoly + (S|_{V \ {u, v}}).charpoly`. -/
theorem IsSkewAdjMatrix.charpoly_eq_deleteEdgeMatrix_add_submatrix
    {G : SimpleGraph V} {S : Matrix V V ℝ} (hS : G.IsSkewAdjMatrix S)
    {u v : V} (huv : G.Adj u v)
    (hno : ∀ c : Equiv.Perm V, G.IsEvenDicycle c → s(u, v) ∉ dicycleEdges c) :
    S.charpoly =
      (Matrix.deleteEdgeMatrix S s(u, v)).charpoly +
        (S.submatrix (Subtype.val : {w : V | w ≠ u ∧ w ≠ v} → V) Subtype.val).charpoly := by
  classical
  let e : Sym2 V := s(u, v)
  let G' := G.deleteEdges {e}
  let S' := Matrix.deleteEdgeMatrix S e
  let P : Set V := {w : V | w ≠ u ∧ w ≠ v}
  let fP : P → V := Subtype.val
  let G'' := G.induce P
  let S'' := S.submatrix fP fP
  have hS' : G'.IsSkewAdjMatrix S' := hS.deleteEdges_singleton e
  have hS'' : G''.IsSkewAdjMatrix S'' := hS.induce P
  have h2le : 2 ≤ Fintype.card V := Fintype.one_lt_card_iff.mpr ⟨u, v, huv.ne⟩
  have hcardP : Fintype.card P = Fintype.card V - 2 := by
    rw [Fintype.card_of_subtype ((Finset.univ.erase u).erase v)
        (fun x ↦ by simp [P, and_comm]),
      Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨huv.ne.symm, Finset.mem_univ v⟩),
      Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, Nat.sub_sub]
  have hcoeff_two_mul : ∀ k : ℕ, 1 ≤ k →
      S.skewCharpolyCoeff (2 * k) =
        S'.skewCharpolyCoeff (2 * k) + S''.skewCharpolyCoeff (2 * k - 2) := by
    intro k hk
    obtain ⟨t, rfl⟩ : ∃ t, k = t + 1 := ⟨k - 1, by omega⟩
    rw [hS.skewCharpolyCoeff_eq_matchingCount_add_sum_of_even ⟨t + 1, by ring⟩,
      hS'.skewCharpolyCoeff_eq_matchingCount_add_sum_of_even ⟨t + 1, by ring⟩,
      hS''.skewCharpolyCoeff_eq_matchingCount_add_sum_of_even ⟨t, by omega⟩]
    have hm : G.matchingCount (2 * (t + 1)) =
        G'.matchingCount (2 * (t + 1)) + G''.matchingCount (2 * (t + 1) - 2) := by
      have hm_edge := G.edgeMatchingCount_eq_deleteEdges_add_induce huv t
      rw [edgeMatchingCount_eq_matchingCount, edgeMatchingCount_eq_matchingCount,
        edgeMatchingCount_eq_matchingCount] at hm_edge
      simpa only [show 2 * (t + 1) - 2 = 2 * t by omega] using hm_edge
    rw [← Finset.sum_filter_add_sum_filter_not
      ((G.elemEvenSubgraphs (2 * (t + 1))).filter (fun U ↦ 0 < U.cycleCount))
      (fun U ↦ e ∈ U.edges),
      elemEvenSubgraphs_induce_card_sum hS huv (t + 1) hk,
      elemEvenSubgraphs_deleteEdges_card_sum hS hno (t + 1),
      hm]
    simp only [show 2 * (t + 1) - 2 = 2 * t by omega, Nat.cast_add]
    ring
  ext m
  rw [Polynomial.coeff_add]
  by_cases hm : m ≤ Fintype.card V
  · set j := Fintype.card V - m with hj
    have hm_eq : m = Fintype.card V - j := by omega
    change S.charpoly.coeff m = S'.charpoly.coeff m + S''.charpoly.coeff m
    rw [hm_eq, ← Matrix.skewCharpolyCoeff_of_le S (by omega : j ≤ Fintype.card V),
      ← Matrix.skewCharpolyCoeff_of_le S' (by omega : j ≤ Fintype.card V)]
    rcases Nat.even_or_odd j with ⟨k, hjk⟩ | hodd
    · rcases k with _ | k
      · have hj0 : j = 0 := by omega
        simp only [hj0, Matrix.skewCharpolyCoeff_zero, Nat.sub_zero]
        have hnat : S''.charpoly.natDegree < Fintype.card V := by
          rw [S''.charpoly_natDegree_eq_dim, hcardP]; omega
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt hnat, add_zero]
      · have hj_eq : j = 2 * (k + 1) := by omega
        have hjle : 2 * (k + 1) ≤ Fintype.card V := by omega
        have hj2 : 2 * (k + 1) - 2 ≤ Fintype.card P := by rw [hcardP]; omega
        rw [hj_eq,
          show Fintype.card V - 2 * (k + 1) = Fintype.card P - (2 * (k + 1) - 2) by
            rw [hcardP]; omega,
          ← Matrix.skewCharpolyCoeff_of_le S'' hj2]
        exact hcoeff_two_mul (k + 1) (Nat.succ_pos k)
    · rw [hS.skewCharpolyCoeff_eq_zero_of_odd hodd, hS'.skewCharpolyCoeff_eq_zero_of_odd hodd,
        zero_add]
      by_cases hj2 : 2 ≤ j
      · have hj_sub : j - 2 ≤ Fintype.card P := by rw [hcardP]; omega
        have hj_odd : Odd (j - 2) := by
          rcases hodd with ⟨r, hr⟩; exact ⟨r - 1, by omega⟩
        rw [show Fintype.card V - j = Fintype.card P - (j - 2) by rw [hcardP]; omega,
          ← Matrix.skewCharpolyCoeff_of_le S'' hj_sub,
          hS''.skewCharpolyCoeff_eq_zero_of_odd hj_odd]
      · have hnat : S''.charpoly.natDegree < Fintype.card V - j := by
          rw [S''.charpoly_natDegree_eq_dim, hcardP]; omega
        exact (Polynomial.coeff_eq_zero_of_natDegree_lt hnat).symm
  · have hm_gt : Fintype.card V < m := Nat.lt_of_not_le hm
    change S.charpoly.coeff m = S'.charpoly.coeff m + S''.charpoly.coeff m
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [S.charpoly_natDegree_eq_dim]; exact hm_gt),
      Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [S'.charpoly_natDegree_eq_dim]; exact hm_gt),
      Polynomial.coeff_eq_zero_of_natDegree_lt
        (by rw [S''.charpoly_natDegree_eq_dim, hcardP]; omega),
      add_zero]

/-- Companion form of `Lemma \label{cut}` taking non-membership in even-length `SimpleCycle`s. -/
theorem IsSkewAdjMatrix.charpoly_eq_deleteEdgeMatrix_add_submatrix_of_simpleCycle
    {G : SimpleGraph V} {S : Matrix V V ℝ} (hS : G.IsSkewAdjMatrix S)
    {u v : V} (huv : G.Adj u v)
    (hno : ∀ γ : SimpleCycle G, Even γ.length → s(u, v) ∉ γ.edges) :
    S.charpoly =
      (Matrix.deleteEdgeMatrix S s(u, v)).charpoly +
        (S.submatrix (Subtype.val : {w : V | w ≠ u ∧ w ≠ v} → V) Subtype.val).charpoly :=
  hS.charpoly_eq_deleteEdgeMatrix_add_submatrix huv fun c hc hmem ↦
    hno (PaperLib.SimpleGraph.IsEvenDicycle.toSimpleCycle hc)
      (by simpa [PaperLib.SimpleGraph.IsEvenDicycle.length_toSimpleCycle]
        using hc.even_card_support)
      (by simpa [PaperLib.SimpleGraph.IsEvenDicycle.edges_toSimpleCycle] using hmem)

/-- **Even-Coefficient Non-Even-Cycle Deletion Recurrence (`Corollary \label{bre}`)**:
if `s(u, v)` lies on no even dicycle of `G` and `1 ≤ k`, then
`c_{2k}(S) = c_{2k}(S - e) + c_{2k - 2}(S - u - v)`. -/
theorem IsSkewAdjMatrix.skewCharpolyCoeff_eq_deleteEdgeMatrix_add_submatrix
    {G : SimpleGraph V} {S : Matrix V V ℝ} (hS : G.IsSkewAdjMatrix S)
    {u v : V} (huv : G.Adj u v)
    (hno : ∀ c : Equiv.Perm V, G.IsEvenDicycle c → s(u, v) ∉ dicycleEdges c)
    {k : ℕ} (hk : 1 ≤ k) :
    S.skewCharpolyCoeff (2 * k) =
      (Matrix.deleteEdgeMatrix S s(u, v)).skewCharpolyCoeff (2 * k) +
        (S.submatrix (Subtype.val : {w : V | w ≠ u ∧ w ≠ v} → V) Subtype.val).skewCharpolyCoeff
          (2 * k - 2) := by
  let S' := Matrix.deleteEdgeMatrix S s(u, v)
  let P : Set V := {w : V | w ≠ u ∧ w ≠ v}
  let fP : P → V := Subtype.val
  let S'' := S.submatrix fP fP
  change S.skewCharpolyCoeff (2 * k) =
    S'.skewCharpolyCoeff (2 * k) + S''.skewCharpolyCoeff (2 * k - 2)
  have h2le : 2 ≤ Fintype.card V := Fintype.one_lt_card_iff.mpr ⟨u, v, huv.ne⟩
  have hcardP : Fintype.card P = Fintype.card V - 2 := by
    rw [Fintype.card_of_subtype ((Finset.univ.erase u).erase v)
        (fun x ↦ by simp [P, and_comm]),
      Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨huv.ne.symm, Finset.mem_univ v⟩),
      Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, Nat.sub_sub]
  by_cases hkn : 2 * k ≤ Fintype.card V
  · rw [Matrix.skewCharpolyCoeff_of_le S hkn, Matrix.skewCharpolyCoeff_of_le S' hkn,
      Matrix.skewCharpolyCoeff_of_le S'' (by rw [hcardP]; omega),
      show Fintype.card P - (2 * k - 2) = Fintype.card V - 2 * k by rw [hcardP]; omega,
      hS.charpoly_eq_deleteEdgeMatrix_add_submatrix huv hno, Polynomial.coeff_add]
  · have hgt : Fintype.card V < 2 * k := Nat.lt_of_not_le hkn
    rw [Matrix.skewCharpolyCoeff_of_gt S hgt, Matrix.skewCharpolyCoeff_of_gt S' hgt,
      Matrix.skewCharpolyCoeff_of_gt S'' (by rw [hcardP]; omega), add_zero]

private lemma not_mem_dicycleEdges_of_degree_eq_one {G : SimpleGraph V} [DecidableRel G.Adj]
    {v : V} (hv : G.degree v = 1) (e : Sym2 V) (hve : v ∈ e)
    (c : Equiv.Perm V) (hc : G.IsEvenDicycle c) : e ∉ dicycleEdges c := by
  intro hmem
  have hv_supp : v ∈ c.support := mem_support_iff_exists_mem_dicycleEdges.mpr ⟨e, hmem, hve⟩
  have hcinv : c⁻¹ v ∈ c.support := by
    rw [← Equiv.Perm.support_inv] at hv_supp
    simpa [Equiv.Perm.support_inv] using Equiv.Perm.apply_mem_support.mpr hv_supp
  have hne : c v ≠ c⁻¹ v := fun h ↦ hc.apply_apply_ne_self hv_supp (by rw [h]; simp)
  have hsub : ({c v, c⁻¹ v} : Finset V) ⊆ G.neighborFinset v := by
    intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rw [mem_neighborFinset]
    rcases hw with rfl | rfl
    · exact hc.adj_apply hv_supp
    · have hadj := hc.adj_apply hcinv
      rw [show c (c⁻¹ v) = v by simp] at hadj
      exact hadj.symm
  have hcard : 2 ≤ G.degree v := by
    rw [← G.card_neighborFinset_eq_degree, ← Finset.card_pair hne]
    exact Finset.card_le_card hsub
  omega

/-- **Pendant-Edge Deletion Recurrence (`Corollary \label{bre}`, eq. `(\ref{brela2})`)**:
if `v` is a pendant vertex (`G.degree v = 1`) with unique neighbor `u` and `1 ≤ k`, then for every
skew adjacency matrix `S` of `G`,
`c_{2k}(S) = c_{2k}(S - v) + c_{2k - 2}(S - u - v)`. -/
theorem IsSkewAdjMatrix.skewCharpolyCoeff_eq_erase_add_erase_of_degree_eq_one
    {G : SimpleGraph V} [DecidableRel G.Adj] {S : Matrix V V ℝ} (hS : G.IsSkewAdjMatrix S)
    {u v : V} (hv : G.degree v = 1) (huv : G.Adj u v) {k : ℕ} (hk : 1 ≤ k) :
    S.skewCharpolyCoeff (2 * k) =
      (S.submatrix (Subtype.val : {w : V | w ≠ v} → V) Subtype.val).skewCharpolyCoeff (2 * k) +
        (S.submatrix (Subtype.val : {w : V | w ≠ u ∧ w ≠ v} → V) Subtype.val).skewCharpolyCoeff
          (2 * k - 2) := by
  have hno : ∀ c : Equiv.Perm V, G.IsEvenDicycle c → s(u, v) ∉ dicycleEdges c :=
    not_mem_dicycleEdges_of_degree_eq_one hv s(u, v) (Sym2.mem_mk_right u v)
  have hrec := hS.skewCharpolyCoeff_eq_deleteEdgeMatrix_add_submatrix huv hno hk
  let S' := Matrix.deleteEdgeMatrix S s(u, v)
  have hS' : (G.deleteEdges {s(u, v)}).IsSkewAdjMatrix S' := hS.deleteEdges_singleton s(u, v)
  have hdeg0 : (G.deleteEdges {s(u, v)}).degree v = 0 := by
    classical
    rw [← card_neighborFinset_eq_degree, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro w hw
    rw [mem_neighborFinset, deleteEdges_adj, Set.mem_singleton_iff] at hw
    obtain ⟨w₀, hw₀⟩ := Finset.card_eq_one.mp (by rwa [G.card_neighborFinset_eq_degree])
    have hu_eq : u = w₀ := Finset.mem_singleton.mp (hw₀ ▸ (G.mem_neighborFinset v u).mpr huv.symm)
    have hw_eq : w = w₀ := Finset.mem_singleton.mp (hw₀ ▸ (G.mem_neighborFinset v w).mpr hw.1)
    subst hu_eq
    subst hw_eq
    exact hw.2 Sym2.eq_swap
  have hiso := hS'.skewCharpolyCoeff_induce_of_degree_eq_zero hdeg0 (2 * k)
  let fV : {w : V | w ≠ v} → V := Subtype.val
  have hsub_eq : S'.submatrix fV fV = S.submatrix fV fV := by
    ext i j
    have hne : s(i.1, j.1) ≠ s(u, v) := fun h ↦ by
      rcases Sym2.eq_iff.mp h with ⟨_, hj⟩ | ⟨hi, _⟩
      · exact j.2 hj
      · exact i.2 hi
    exact Matrix.deleteEdgeMatrix_apply_of_ne hne
  rw [hsub_eq] at hiso
  rw [hrec, hiso]

end NonEvenCycleDeletion

/-! ### 3. Canonical Linear-Order Skew Adjacency Matrix and Concrete Witnesses -/

section LinearOrderOrientation

/-- Canonical skew adjacency matrix of a simple graph `G` with respect to a linear order on `V`,
orienting each edge from smaller to larger vertex (`i → j` when `i < j`). -/
def linearOrderSkewAdjMatrix {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    [LinearOrder V] : Matrix V V ℝ :=
  Matrix.of fun i j ↦ if G.Adj i j then (if i < j then 1 else -1) else 0

/-- Definitional unfolding of `SimpleGraph.linearOrderSkewAdjMatrix`. -/
theorem linearOrderSkewAdjMatrix_def {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    [LinearOrder V] :
    G.linearOrderSkewAdjMatrix =
      Matrix.of fun i j ↦ if G.Adj i j then (if i < j then 1 else -1) else 0 :=
  rfl

/-- Entrywise evaluation of `SimpleGraph.linearOrderSkewAdjMatrix`. -/
@[simp, grind =]
theorem linearOrderSkewAdjMatrix_apply {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    [LinearOrder V] (i j : V) :
    G.linearOrderSkewAdjMatrix i j = if G.Adj i j then (if i < j then 1 else -1) else 0 :=
  rfl

/-- `G.linearOrderSkewAdjMatrix` is a skew adjacency matrix of `G`. -/
theorem isSkewAdjMatrix_linearOrderSkewAdjMatrix {V : Type*} (G : SimpleGraph V)
    [DecidableRel G.Adj] [LinearOrder V] :
    G.IsSkewAdjMatrix G.linearOrderSkewAdjMatrix := by
  refine ⟨?_, fun i j hij ↦ ?_, fun i j hij ↦ by simp [hij]⟩
  · ext i j
    rw [Matrix.transpose_apply, Matrix.neg_apply, linearOrderSkewAdjMatrix_apply,
      linearOrderSkewAdjMatrix_apply]
    by_cases hij : G.Adj i j
    · have hji : G.Adj j i := hij.symm
      rcases lt_or_gt_of_ne hij.ne with hlt | hgt
      · simp [hij, hji, hlt, lt_asymm hlt]
      · simp [hij, hji, hgt, lt_asymm hgt]
    · have hji : ¬ G.Adj j i := fun h ↦ hij h.symm
      simp [hij, hji]
  · simp only [linearOrderSkewAdjMatrix_apply, hij, ↓reduceIte]
    split_ifs <;> simp

end LinearOrderOrientation

section Witnesses

/-- Concrete pendant-edge deletion witness on `pawGraph` (`S_4^3`): applying
`skewCharpolyCoeff_eq_erase_add_erase_of_degree_eq_one` at pendant vertex `3` (adjacent to `2`)
yields `c_4(S_paw) = c_4(K_3) + c_2(K_2) = 0 + 1 = 1`. -/
theorem skewCharpolyCoeff_pawGraph_four :
    pawGraph.linearOrderSkewAdjMatrix.skewCharpolyCoeff 4 = 1 := by
  have hS := isSkewAdjMatrix_linearOrderSkewAdjMatrix pawGraph
  have hdeg : pawGraph.degree 3 = 1 := by decide
  have hadj : pawGraph.Adj 2 3 := by decide
  have hrec := hS.skewCharpolyCoeff_eq_erase_add_erase_of_degree_eq_one
    hdeg hadj (show 1 ≤ 2 by omega)
  have h0 :
      (pawGraph.linearOrderSkewAdjMatrix.submatrix
        (Subtype.val : {w : Fin 4 | w ≠ 3} → Fin 4) Subtype.val).skewCharpolyCoeff 4 = 0 :=
    Matrix.skewCharpolyCoeff_of_gt _ (by decide)
  have h2 :
      (pawGraph.linearOrderSkewAdjMatrix.submatrix
        (Subtype.val : {w : Fin 4 | w ≠ 2 ∧ w ≠ 3} → Fin 4)
        Subtype.val).skewCharpolyCoeff 2 = 1 := by
    have hind := hS.induce {w : Fin 4 | w ≠ 2 ∧ w ≠ 3}
    rw [hind.skewCharpolyCoeff_two]
    have he : (pawGraph.induce {w : Fin 4 | w ≠ 2 ∧ w ≠ 3}).edgeFinset.card = 1 := by decide
    rw [he, Nat.cast_one]
  simpa only [Nat.mul_two, show 2 * 2 = 4 by rfl, show 4 - 2 = 2 by rfl, h0, h2, zero_add]
    using hrec

private def cycleGraphFourDeleteEdgeIsoPathFour :
    (cycleGraph 4).deleteEdges {s((0 : Fin 4), 1)} ≃g pathGraph 4 where
  toEquiv :=
    { toFun := fun
        | 0 => 0
        | 3 => 1
        | 2 => 2
        | 1 => 3
      invFun := fun
        | 0 => 0
        | 1 => 3
        | 2 => 2
        | 3 => 1
      left_inv := fun i ↦ by fin_cases i <;> rfl
      right_inv := fun i ↦ by fin_cases i <;> rfl }
  map_rel_iff' := fun {a b} ↦ by fin_cases a <;> fin_cases b <;> decide

/-- Sharpness witness for `charpoly_eq_deleteEdgeMatrix_add_submatrix`: on `C_4^+`, deleting the
cycle edge `s(0, 1)` (which lies on an even cycle) fails the non-even-cycle edge-deletion formula
because the `X^0` coefficients differ (`4 ≠ 1 + 1`). -/
theorem not_charpoly_eq_deleteEdgeMatrix_add_submatrix_cycleGraph_four :
    skewAdjMatrixCycleGraphFourPos.charpoly ≠
      (Matrix.deleteEdgeMatrix skewAdjMatrixCycleGraphFourPos s(0, 1)).charpoly +
        (skewAdjMatrixCycleGraphFourPos.submatrix
          (Subtype.val : {w : Fin 4 | w ≠ 0 ∧ w ≠ 1} → Fin 4) Subtype.val).charpoly := by
  intro h
  have hc := congrArg (fun p : Polynomial ℝ ↦ p.coeff 0) h
  rw [Polynomial.coeff_add] at hc
  have hl : skewAdjMatrixCycleGraphFourPos.charpoly.coeff 0 = 4 := by
    rw [charpoly_cycleGraph_four_pos]; simp
  have h2 :
      (skewAdjMatrixCycleGraphFourPos.submatrix
        (Subtype.val : {w : Fin 4 | w ≠ 0 ∧ w ≠ 1} → Fin 4) Subtype.val).charpoly.coeff 0 = 1 := by
    let P : Set (Fin 4) := {w : Fin 4 | w ≠ 0 ∧ w ≠ 1}
    let fP : P → Fin 4 := Subtype.val
    let S'' := skewAdjMatrixCycleGraphFourPos.submatrix fP fP
    have hcP : Fintype.card P = 2 := by decide
    have hS'' : ((cycleGraph 4).induce P).IsSkewAdjMatrix S'' :=
      isSkewAdjMatrix_cycleGraph_four_pos.induce P
    have he : ((cycleGraph 4).induce P).edgeFinset.card = 1 := by decide
    rw [← Nat.sub_self (Fintype.card P), ← Matrix.skewCharpolyCoeff_of_le S'' le_rfl, hcP,
      hS''.skewCharpolyCoeff_two, he, Nat.cast_one]
  have h1 :
      (Matrix.deleteEdgeMatrix skewAdjMatrixCycleGraphFourPos s(0, 1)).charpoly.coeff 0 = 1 := by
    let S' := Matrix.deleteEdgeMatrix skewAdjMatrixCycleGraphFourPos s(0, 1)
    have hS' : ((cycleGraph 4).deleteEdges {s(0, 1)}).IsSkewAdjMatrix S' :=
      isSkewAdjMatrix_cycleGraph_four_pos.deleteEdges_singleton s(0, 1)
    have hodd : ((cycleGraph 4).deleteEdges {s(0, 1)}).IsOddCycleGraph :=
      (cycleGraphFourDeleteEdgeIsoPathFour.isOddCycleGraph_iff).mpr
        (isTree_pathGraph_add_one 3).isOddCycleGraph
    have hmatch : ((cycleGraph 4).deleteEdges {s(0, 1)}).matchingCount (2 * 2) = 1 := by
      classical
      rw [← edgeMatchingCount_eq_matchingCount,
        cycleGraphFourDeleteEdgeIsoPathFour.edgeMatchingCount_eq, edgeMatchingCount_pathGraph]
      decide
    rw [← Nat.sub_self (Fintype.card (Fin 4)), ← Matrix.skewCharpolyCoeff_of_le S' le_rfl,
      Fintype.card_fin, hodd.skewCharpolyCoeff_eq_matchingCount hS' 4, hmatch, Nat.cast_one]
  linarith

end Witnesses

end SimpleGraph
