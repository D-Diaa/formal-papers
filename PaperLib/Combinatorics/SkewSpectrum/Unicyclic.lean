/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.MatchingEnumeration.ForestBound
public import PaperLib.Combinatorics.SkewSpectrum.UnicyclicSwitching

/-!
# Unicyclic Skew Sachs Coefficients, Quasi-Order Dominance, and Extremal Orientations

This module develops the skew Sachs coefficient expansion and coefficientwise quasi-order
dominance for finite unicyclic simple graphs:

1. **Cycle vertex set, cycle deletion `G - C`, and pendant existence**:
   defines `SimpleGraph.IsUnicyclic.cycleVertFinset` and
   `SimpleGraph.IsUnicyclic.cycleDeletedGraph` (`G - C`), proves `G - C` is acyclic
   (`SimpleGraph.IsUnicyclic.isAcyclic_cycleDeletedGraph`), and proves that every unicyclic graph
   strictly larger than its unique cycle (`hG.girth < Fintype.card V`) has a pendant vertex
   outside its cycle (`SimpleGraph.IsUnicyclic.exists_isPendant_of_girth_lt_card`).
2. **Unicyclic skew Sachs coefficient formulas**:
   proves the exact formulas for `S.skewCharpolyCoeff (2 * k)` when `G` has odd girth, when
   `2 * k < hG.girth`, and when `G` has even girth with `hG.girth ≤ 2 * k`, together with the
   specializations to `IsCycleMinOriented` (`G⁻`) and `IsCycleMaxOriented` (`G⁺`).
3. **Unicyclic quasi-order dominance and skew energy inequalities**:
   establishes `Smin ≼ S ≼ Smax` for every skew adjacency matrix `S` of `G`, strict dominance
   `Smin ≺ Smax` and strict energy gap `Smin.skewEnergy < Smax.skewEnergy` when `Even hG.girth`,
   and uniform skew energy when `Odd hG.girth`.
4. **Concrete witnesses**:
   verifies `skewCoeffLt_cycleGraph_four` (`C_4^- ≺ C_4^+`) via the general unicyclic theorem,
   together with `isUnicyclic_pawGraph` (`girth = 3 < 4`) witnessing pendant existence and uniform
   odd-girth skew energy.

## Main declarations

* **Cycle vertices, `G - C`, and pendant existence**:
  `SimpleGraph.IsUnicyclic.cycleVertFinset`, `SimpleGraph.IsUnicyclic.cycleVertFinset_def`,
  `SimpleGraph.IsUnicyclic.card_cycleVertFinset`,
  `SimpleGraph.IsUnicyclic.mem_cycleVertFinset_iff_mem_edges`,
  `SimpleGraph.IsUnicyclic.two_le_degree_of_mem_cycleVertFinset`,
  `SimpleGraph.IsUnicyclic.cycleDeletedGraph`, `SimpleGraph.IsUnicyclic.cycleDeletedGraph_def`,
  `SimpleGraph.IsUnicyclic.isAcyclic_cycleDeletedGraph`,
  `SimpleGraph.IsUnicyclic.exists_isPendant_of_girth_lt_card`.
* **Unicyclic skew Sachs coefficient formulas**:
  `SimpleGraph.IsUnicyclic.skewCharpolyCoeff_eq_of_odd_girth`,
  `SimpleGraph.IsUnicyclic.skewCharpolyCoeff_eq_of_lt_girth`,
  `SimpleGraph.IsUnicyclic.skewCharpolyCoeff_eq_of_even_girth`,
  `SimpleGraph.IsUnicyclic.skewCharpolyCoeff_eq_of_isCycleMinOriented`,
  `SimpleGraph.IsUnicyclic.skewCharpolyCoeff_eq_of_isCycleMaxOriented`.
* **Quasi-order dominance and skew energy**:
  `SimpleGraph.IsUnicyclic.skewCoeffLe_of_isCycleMaxOriented`,
  `SimpleGraph.IsUnicyclic.skewCoeffLe_of_isCycleMinOriented`,
  `SimpleGraph.IsUnicyclic.skewCoeffLe_of_isCycleMinOriented_of_isCycleMaxOriented`,
  `SimpleGraph.IsUnicyclic.skewCoeffLt_of_isCycleMinOriented_of_isCycleMaxOriented`,
  `SimpleGraph.IsUnicyclic.skewEnergy_le_of_isCycleMaxOriented`,
  `SimpleGraph.IsUnicyclic.skewEnergy_le_of_isCycleMinOriented`,
  `SimpleGraph.IsUnicyclic.skewEnergy_lt_of_isCycleMinOriented_of_isCycleMaxOriented`,
  `SimpleGraph.IsUnicyclic.skewEnergy_eq_of_odd_girth`.
* **Concrete witnesses**:
  `SimpleGraph.skewCoeffLt_cycleGraph_four`, `SimpleGraph.isUnicyclic_pawGraph`,
  `SimpleGraph.girth_pawGraph`, `SimpleGraph.exists_isPendant_pawGraph`.
-/

@[expose] public section

open Matrix Polynomial
open scoped Finset

namespace SimpleGraph

/-! ### 1. Cycle Vertices, Cycle Deletion `G - C`, and Pendant Existence -/

section CycleDeleted

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The finset of vertices lying on the unique cycle of a finite unicyclic graph `G`. -/
noncomputable def IsUnicyclic.cycleVertFinset {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsUnicyclic) : Finset V :=
  hG.uniqueCyclePerm.support

/-- Definitional unfolding of `IsUnicyclic.cycleVertFinset`. -/
theorem IsUnicyclic.cycleVertFinset_def {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsUnicyclic) :
    hG.cycleVertFinset = hG.uniqueCyclePerm.support :=
  rfl

/-- The number of cycle vertices equals `hG.girth`. -/
@[simp]
theorem IsUnicyclic.card_cycleVertFinset {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsUnicyclic) : #hG.cycleVertFinset = hG.girth :=
  hG.card_support_uniqueCyclePerm

/-- A vertex lies in `hG.cycleVertFinset` if and only if it belongs to some edge of
`hG.uniqueSimpleCycle`. -/
theorem IsUnicyclic.mem_cycleVertFinset_iff_mem_edges {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsUnicyclic) {v : V} :
    v ∈ hG.cycleVertFinset ↔ ∃ e ∈ hG.uniqueSimpleCycle.edges, v ∈ e := by
  rw [IsUnicyclic.cycleVertFinset_def]
  constructor
  · intro hv
    refine ⟨s(v, hG.uniqueCyclePerm v), ?_, Sym2.mem_mk_left _ _⟩
    rw [← hG.dicycleEdges_uniqueCyclePerm]
    exact mem_dicycleEdges_iff.mpr ⟨v, hv, rfl⟩
  · rintro ⟨e, he, hve⟩
    rw [← hG.dicycleEdges_uniqueCyclePerm] at he
    obtain ⟨x, hx, rfl⟩ := mem_dicycleEdges_iff.mp he
    rcases Sym2.mem_iff.mp hve with rfl | rfl
    · exact hx
    · exact Equiv.Perm.apply_mem_support.mpr hx

omit [DecidableEq V] in
private lemma two_le_degree_of_mem_cycleVertFinset_aux {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsUnicyclic) {u : V} {w : G.Walk u u} (hw : w.IsCycle)
    (hweq : SimpleCycle.ofWalk w hw = hG.uniqueSimpleCycle) {e : Sym2 V}
    (he : e ∈ hG.uniqueSimpleCycle.edges) {v : V} (hve : v ∈ e) : 2 ≤ G.degree v := by
  classical
  have hew : e ∈ w.edges := by
    rw [← List.mem_toFinset, ← SimpleCycle.edges_ofWalk_eq_toFinset w hw, hweq]
    exact he
  induction e using Sym2.ind with | _ a b =>
  rcases Sym2.mem_iff.mp hve with rfl | rfl
  · exact two_le_degree_of_mem_cycle_support hw (Walk.fst_mem_support_of_mem_edges w hew)
  · exact two_le_degree_of_mem_cycle_support hw (Walk.snd_mem_support_of_mem_edges w hew)

/-- Every vertex on the unique cycle of a unicyclic graph has degree at least `2`. -/
theorem IsUnicyclic.two_le_degree_of_mem_cycleVertFinset {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsUnicyclic) {v : V} (hv : v ∈ hG.cycleVertFinset) : 2 ≤ G.degree v := by
  obtain ⟨e, he, hve⟩ := hG.mem_cycleVertFinset_iff_mem_edges.mp hv
  obtain ⟨u, w, hw, hweq⟩ := hG.uniqueSimpleCycle.exists_ofWalk_eq
  exact two_le_degree_of_mem_cycleVertFinset_aux hG hw hweq he hve

/-- The induced subgraph `G - C` obtained by deleting all vertices on the unique cycle. -/
def IsUnicyclic.cycleDeletedGraph {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsUnicyclic) : SimpleGraph {v : V | v ∉ hG.cycleVertFinset} :=
  G.induce {v : V | v ∉ hG.cycleVertFinset}

/-- Definitional unfolding of `IsUnicyclic.cycleDeletedGraph`. -/
theorem IsUnicyclic.cycleDeletedGraph_def {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsUnicyclic) :
    hG.cycleDeletedGraph = G.induce {v : V | v ∉ hG.cycleVertFinset} :=
  rfl

/-- Deleting the unique cycle vertices leaves an acyclic graph (`G - C` is a forest). -/
theorem IsUnicyclic.isAcyclic_cycleDeletedGraph {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsUnicyclic) : hG.cycleDeletedGraph.IsAcyclic := by
  rw [isAcyclic_iff_forall_not_isCycle]
  intro v c hc
  change (G.induce {x : V | x ∉ hG.cycleVertFinset}).Walk v v at c
  let w : G.Walk v.1 v.1 := c.map (Embedding.induce {x : V | x ∉ hG.cycleVertFinset}).toHom
  have hw : w.IsCycle := hc.map Subtype.val_injective
  let γ : SimpleCycle G := SimpleCycle.ofWalk w hw
  have hγ : γ = hG.uniqueSimpleCycle := hG.eq_uniqueSimpleCycle γ
  have hne : w.edges ≠ [] := by
    intro he
    have := congrArg List.length he
    rw [Walk.length_edges, List.length_nil] at this
    linarith [hw.three_le_length]
  obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil w.edges hne
  have he_map : e ∈ c.edges.map (Sym2.map Subtype.val) := by
    change e ∈ (c.map (Embedding.induce {x : V | x ∉ hG.cycleVertFinset}).toHom).edges at he
    rw [Walk.edges_map] at he
    exact he
  obtain ⟨e', _, rfl⟩ := List.mem_map.mp he_map
  have he_uniq : Sym2.map Subtype.val e' ∈ hG.uniqueSimpleCycle.edges := by
    rw [← hγ]
    exact (SimpleCycle.edges_ofWalk_eq_toFinset w hw).symm ▸ List.mem_toFinset.mpr he
  induction e' using Sym2.ind with | _ a b =>
  have ha : a.1 ∈ hG.cycleVertFinset :=
    hG.mem_cycleVertFinset_iff_mem_edges.mpr
      ⟨s(a.1, b.1), he_uniq, Sym2.mem_mk_left _ _⟩
  exact a.2 ha

omit [Fintype V] [DecidableEq V] in
private lemma exists_walk_last_mem {G : SimpleGraph V} {s : Finset V}
    (hclosed : ∀ x ∈ s, ∀ y, G.Adj x y → y ∈ s) :
    ∀ {u w : V} (_p : G.Walk u w), u ∈ s → w ∈ s
  | _, _, .nil, hu => hu
  | _, _, .cons hadj q, hu => exists_walk_last_mem hclosed q (hclosed _ hu _ hadj)

/-- Every finite unicyclic graph with `hG.girth < Fintype.card V` contains a pendant vertex
(`G.degree v = 1`) outside the unique cycle. -/
theorem IsUnicyclic.exists_isPendant_of_girth_lt_card {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsUnicyclic) (hlt : hG.girth < Fintype.card V) :
    ∃ v : V, G.degree v = 1 ∧ v ∉ hG.cycleVertFinset := by
  by_contra hnone
  push Not at hnone
  have h1le : ∀ v : V, 1 ≤ G.degree v := fun v ↦ by
    have hnt : Nontrivial V :=
      Fintype.one_lt_card_iff_nontrivial.mp (by linarith [hG.three_le_girth])
    obtain ⟨u, huv⟩ := exists_ne v
    obtain ⟨p⟩ := hG.1 v u
    cases p with
    | nil => exact absurd rfl huv.symm
    | @cons _ w _ hvw _ =>
      rw [← G.card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨w, (G.mem_neighborFinset v w).mpr hvw⟩
  have h2le : ∀ v : V, 2 ≤ G.degree v := fun v ↦ by
    by_cases hv : v ∈ hG.cycleVertFinset
    · exact hG.two_le_degree_of_mem_cycleVertFinset hv
    · have hne1 : G.degree v ≠ 1 := fun hd ↦ hv (hnone v hd)
      have hpos := h1le v
      omega
  have hsum_eq : ∑ v : V, G.degree v = 2 * Fintype.card V := by
    rw [G.sum_degrees_eq_twice_card_edges, hG.2]
  have hsum_ge : ∑ _v : V, (2 : ℕ) = 2 * Fintype.card V := by
    simp [mul_comm]
  have hdeg2 : ∀ v : V, G.degree v = 2 := by
    have hdiff : ∑ v : V, (G.degree v - 2) = 0 := by
      have hadd : ∑ v : V, (G.degree v - 2 + 2) = ∑ v : V, G.degree v :=
        Finset.sum_congr rfl fun v _ ↦ Nat.sub_add_cancel (h2le v)
      rw [Finset.sum_add_distrib, hsum_ge, hsum_eq] at hadd
      omega
    intro v
    have hv0 : G.degree v - 2 = 0 :=
      Finset.sum_eq_zero_iff.mp hdiff v (Finset.mem_univ v)
    have hv2 := h2le v
    omega
  let c := hG.uniqueCyclePerm
  have hc_closed : ∀ x ∈ hG.cycleVertFinset, ∀ y, G.Adj x y → y ∈ hG.cycleVertFinset := by
    intro x hx y hxy
    have hx' : x ∈ c.support := hx
    have hne : c x ≠ c⁻¹ x := by
      intro hEq
      have hpow2 : (c ^ 2) x = x := by
        calc (c ^ 2) x = c (c x) := by rw [pow_two, Equiv.Perm.mul_apply]
          _ = c (c⁻¹ x) := by rw [hEq]
          _ = x := by change (c * c⁻¹) x = x; simp
      have hdvd2 : #c.support ∣ 2 := hG.uniqueCyclePerm_isCycle.orderOf ▸
        orderOf_dvd_of_pow_eq_one
          ((hG.uniqueCyclePerm_isCycle.pow_eq_one_iff' (Equiv.Perm.mem_support.mp hx')).mpr hpow2)
      have hle2 : #c.support ≤ 2 := Nat.le_of_dvd (by decide) hdvd2
      linarith [hG.three_le_girth, hG.card_support_uniqueCyclePerm]
    have h1 : c x ∈ G.neighborFinset x :=
      (G.mem_neighborFinset x (c x)).mpr (hG.adj_uniqueCyclePerm hx')
    have h2 : c⁻¹ x ∈ G.neighborFinset x := by
      rw [G.mem_neighborFinset, adj_comm]
      have hxinv : c⁻¹ x ∈ c.support := by
        rw [← Equiv.Perm.support_inv]
        exact Equiv.Perm.apply_mem_support.mpr (Equiv.Perm.support_inv c ▸ hx')
      have hadj := hG.adj_uniqueCyclePerm hxinv
      change G.Adj (c⁻¹ x) (c (c⁻¹ x)) at hadj
      rwa [show c (c⁻¹ x) = x from by change (c * c⁻¹) x = x; simp] at hadj
    have hsub : {c x, c⁻¹ x} ⊆ G.neighborFinset x := by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz'
      · exact h1
      · rw [Finset.mem_singleton.mp hz']; exact h2
    have hcard_pair : ({c x, c⁻¹ x} : Finset V).card = 2 := Finset.card_pair hne
    have hcard_nf : (G.neighborFinset x).card = 2 := by
      rw [G.card_neighborFinset_eq_degree, hdeg2 x]
    have hnf_eq : G.neighborFinset x = {c x, c⁻¹ x} :=
      (Finset.eq_of_subset_of_card_le hsub (by rw [hcard_nf, hcard_pair])).symm
    have hy_nf : y ∈ {c x, c⁻¹ x} := hnf_eq ▸ (G.mem_neighborFinset x y).mpr hxy
    rcases Finset.mem_insert.mp hy_nf with rfl | hy'
    · exact Equiv.Perm.apply_mem_support.mpr hx'
    · rw [Finset.mem_singleton.mp hy', IsUnicyclic.cycleVertFinset_def, ← Equiv.Perm.support_inv]
      exact Equiv.Perm.apply_mem_support.mpr (Equiv.Perm.support_inv c ▸ hx')
  obtain ⟨u, hu⟩ := Finset.card_pos.mp
    (by rw [hG.card_cycleVertFinset]; linarith [hG.three_le_girth])
  have hsub_ne : hG.cycleVertFinset ≠ Finset.univ := fun hEq ↦ by
    have := congrArg Finset.card hEq
    rw [hG.card_cycleVertFinset, Finset.card_univ] at this
    omega
  obtain ⟨w, hw_not⟩ : ∃ w : V, w ∉ hG.cycleVertFinset := by
    by_contra hall
    push Not at hall
    exact hsub_ne (Finset.eq_univ_iff_forall.mpr hall)
  obtain ⟨p⟩ := hG.1 u w
  exact hw_not (exists_walk_last_mem hc_closed p hu)

end CycleDeleted

/-! ### 2. Unicyclic Skew Sachs Coefficient Formulas (`Corollary \ref{coef2}`) -/

section UnicyclicCoeffs

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- For an odd-girth unicyclic graph `G` and any skew adjacency matrix `S` of `G`,
`S.skewCharpolyCoeff (2 * k) = G.edgeMatchingCount k`. -/
theorem IsUnicyclic.skewCharpolyCoeff_eq_of_odd_girth {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsUnicyclic) (hodd : Odd hG.girth) {S : Matrix V V ℝ} (hS : G.IsSkewAdjMatrix S)
    (k : ℕ) :
    S.skewCharpolyCoeff (2 * k) = (G.edgeMatchingCount k : ℝ) := by
  rw [(hG.odd_girth_iff_isOddCycleGraph.mp hodd).skewCharpolyCoeff_eq_matchingCount hS,
    edgeMatchingCount_eq_matchingCount]

/-- When `2 * k < hG.girth`, no `2 * k`-vertex elementary even subgraph of `G` contains a cycle,
so `S.skewCharpolyCoeff (2 * k) = G.edgeMatchingCount k`. -/
theorem IsUnicyclic.skewCharpolyCoeff_eq_of_lt_girth {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsUnicyclic) {S : Matrix V V ℝ} (hS : G.IsSkewAdjMatrix S)
    {k : ℕ} (hlt : 2 * k < hG.girth) :
    S.skewCharpolyCoeff (2 * k) = (G.edgeMatchingCount k : ℝ) := by
  rw [hS.skewCharpolyCoeff_eq_matchingCount_add_sum_of_even ⟨k, by ring⟩,
    edgeMatchingCount_eq_matchingCount]
  have hfilt : (G.elemEvenSubgraphs (2 * k)).filter (fun U ↦ 0 < U.cycleCount) = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro U hU
    obtain ⟨hUm, hUc⟩ := Finset.mem_filter.mp hU
    have hU' := mem_elemEvenSubgraphs_iff.mp hUm
    rw [ElemEvenSubgraph.cycleCount_def] at hUc
    obtain ⟨C, hC⟩ := Finset.card_pos.mp hUc
    obtain ⟨c, hc, rfl⟩ := hU'.2.1 C hC
    have hpair := hG.pair_inv_eq_uniqueEvenCyclePair hc
    have hcard_sub : #(cycleSupport s(c, c⁻¹)) ≤
        #(U.edges.biUnion Sym2.toFinset ∪ U.cycles.biUnion cycleSupport) :=
      Finset.card_le_card
        (Finset.subset_union_right.trans' (Finset.subset_biUnion_of_mem cycleSupport hC))
    rw [hU'.2.2.2.2.2, cycleSupport_pair_inv] at hcard_sub
    have hlen : #c.support = hG.girth := by
      have hed : dicycleEdges c = hG.uniqueSimpleCycle.edges := by
        rw [← PaperLib.SimpleGraph.IsEvenDicycle.edges_toSimpleCycle hc,
          hG.eq_uniqueSimpleCycle (PaperLib.SimpleGraph.IsEvenDicycle.toSimpleCycle hc)]
      have hc1 : #c.support = #(dicycleEdges c) := hc.card_dicycleEdges.symm
      rw [hc1, hed, ← SimpleCycle.length_def, ← hG.girth_def]
    omega
  rw [hfilt, Finset.sum_empty, add_zero]

/-- **Unicyclic Skew Sachs Coefficient Formula (`Corollary \ref{coef2}`)**: for an even-girth
unicyclic graph `G` and `hG.girth ≤ 2 * k`,
`c_{2k}(S) = m_k(G) - 2 * uniqueCycleSign S * m_{k - ℓ/2}(G - C)`. -/
theorem IsUnicyclic.skewCharpolyCoeff_eq_of_even_girth {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsUnicyclic) (heven : Even hG.girth) {S : Matrix V V ℝ} (hS : G.IsSkewAdjMatrix S)
    {k : ℕ} (hle : hG.girth ≤ 2 * k) :
    S.skewCharpolyCoeff (2 * k) =
      (G.edgeMatchingCount k : ℝ) -
        2 * hG.uniqueCycleSign S *
          (hG.cycleDeletedGraph.edgeMatchingCount (k - hG.girth / 2) : ℝ) := by
  classical
  rw [hS.skewCharpolyCoeff_eq_matchingCount_add_sum_of_even ⟨k, by ring⟩,
    edgeMatchingCount_eq_matchingCount]
  let P : Set V := {v : V | v ∉ hG.cycleVertFinset}
  let emb : P ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  let C₀ := hG.uniqueEvenCyclePair
  have hc₀ := hG.isEvenDicycle_uniqueCyclePerm heven
  have hC₀_supp : cycleSupport C₀ = hG.cycleVertFinset := by
    change cycleSupport hG.uniqueEvenCyclePair = hG.cycleVertFinset
    rw [IsUnicyclic.uniqueEvenCyclePair_def, cycleSupport_pair_inv, IsUnicyclic.cycleVertFinset_def]
  have hhalf : 2 * (k - hG.girth / 2) = 2 * k - hG.girth := by
    rcases heven with ⟨m, hm⟩
    omega
  have hdisj_emb : ∀ e : Sym2 P, Disjoint (emb.sym2Map e).toFinset hG.cycleVertFinset := fun e ↦ by
    rw [Finset.disjoint_left]
    intro x hx hmem
    obtain ⟨y, _, rfl⟩ := Sym2.mem_map.mp (Sym2.mem_toFinset.mp hx)
    exact y.2 hmem
  let lift : Finset (Sym2 P) → ElemEvenSubgraph V := fun M ↦
    ⟨M.map emb.sym2Map, {C₀}⟩
  have hsum :
      ∑ U ∈ (G.elemEvenSubgraphs (2 * k)).filter (fun U ↦ 0 < U.cycleCount),
          (-1 : ℝ) ^ (U.posCycleCount S) * (2 : ℝ) ^ U.cycleCount =
        -(2 * hG.uniqueCycleSign S *
          (hG.cycleDeletedGraph.edgeMatchingCount (k - hG.girth / 2) : ℝ)) := by
    rw [hG.cycleDeletedGraph.edgeMatchingCount_eq_card_edgeMatchings]
    have hbij :
        ∑ U ∈ (G.elemEvenSubgraphs (2 * k)).filter (fun U ↦ 0 < U.cycleCount),
            (-1 : ℝ) ^ (U.posCycleCount S) * (2 : ℝ) ^ U.cycleCount =
          ∑ M ∈ hG.cycleDeletedGraph.edgeMatchings (k - hG.girth / 2),
            (-1 : ℝ) ^ ((lift M).posCycleCount S) * (2 : ℝ) ^ (lift M).cycleCount := by
      refine (Finset.sum_nbij lift (fun M hM ↦ ?_) (fun M₁ _ M₂ _ hEq ↦ ?_)
        (fun U hU ↦ ?_) (fun _ _ ↦ rfl)).symm
      · have hM' := (isEdgeMatching_iff_card.mp (mem_edgeMatchings_iff.mp hM))
        have hlift_g : G.IsElemEvenSubgraph (2 * k) (lift M) := by
          refine ⟨fun e he ↦ ?_, fun C hC ↦ ?_, fun e₁ h₁ e₂ h₂ hne ↦ ?_,
            fun C₁ h₁ C₂ h₂ hne ↦ ?_, fun e he C hC ↦ ?_, ?_⟩
          · obtain ⟨e', he', rfl⟩ := Finset.mem_map.mp he
            have hadj := hM'.1 e' he'
            induction e' using Sym2.ind with | _ a b => exact hadj
          · rw [Finset.mem_singleton.mp hC]
            exact ⟨hG.uniqueCyclePerm, hc₀, rfl⟩
          · obtain ⟨e₁', h₁', rfl⟩ := Finset.mem_map.mp h₁
            obtain ⟨e₂', h₂', rfl⟩ := Finset.mem_map.mp h₂
            have hd := hM'.2.1 h₁' h₂' fun h ↦ hne (by rw [h])
            rw [Finset.disjoint_left]
            intro x hx₁ hx₂
            obtain ⟨y₁, hy₁, rfl⟩ := Sym2.mem_map.mp (Sym2.mem_toFinset.mp hx₁)
            obtain ⟨y₂, hy₂, hyeq⟩ := Sym2.mem_map.mp (Sym2.mem_toFinset.mp hx₂)
            exact Finset.disjoint_left.mp hd (Sym2.mem_toFinset.mpr hy₁)
              (Sym2.mem_toFinset.mpr (emb.injective hyeq ▸ hy₂))
          · exact absurd ((Finset.mem_singleton.mp h₁).trans (Finset.mem_singleton.mp h₂).symm) hne
          · obtain ⟨e', _, rfl⟩ := Finset.mem_map.mp he
            rw [Finset.mem_singleton.mp hC, hC₀_supp]
            exact hdisj_emb e'
          · dsimp [lift]
            have hcsing : ({C₀} : Finset (Sym2 (Equiv.Perm V))).biUnion cycleSupport =
                cycleSupport C₀ := by
              ext x; simp
            rw [hcsing, hC₀_supp]
            have hbiU : (M.map emb.sym2Map).biUnion Sym2.toFinset =
                (M.biUnion Sym2.toFinset).map emb := by
              ext x
              simp only [Finset.mem_biUnion, Finset.mem_map, Sym2.mem_toFinset]
              constructor
              · rintro ⟨_, ⟨e, he, rfl⟩, hx⟩
                obtain ⟨y, hy, rfl⟩ := Sym2.mem_map.mp hx
                exact ⟨y, ⟨e, he, hy⟩, rfl⟩
              · rintro ⟨y, ⟨e, he, hy⟩, rfl⟩
                exact ⟨emb.sym2Map e, ⟨e, he, rfl⟩, Sym2.mem_map.mpr ⟨y, hy, rfl⟩⟩
            have hdisj_M : Disjoint ((M.biUnion Sym2.toFinset).map emb) hG.cycleVertFinset := by
              rw [Finset.disjoint_left]
              intro x hx hxC
              obtain ⟨y, _, rfl⟩ := Finset.mem_map.mp hx
              exact y.2 hxC
            have hMK := (isEdgeMatching_iff_isKMatching.mp (mem_edgeMatchings_iff.mp hM))
            rw [hbiU, Finset.card_union_of_disjoint hdisj_M, Finset.card_map,
              hMK.2.2, hhalf, hG.card_cycleVertFinset]
            omega
        exact Finset.mem_filter.mpr ⟨mem_elemEvenSubgraphs_iff.mpr hlift_g,
          by simp [lift, ElemEvenSubgraph.cycleCount_def]⟩
      · exact Finset.map_injective emb.sym2Map (congrArg ElemEvenSubgraph.edges hEq)
      · obtain ⟨hUm, hUc⟩ := Finset.mem_filter.mp hU
        have hUg := mem_elemEvenSubgraphs_iff.mp hUm
        rw [ElemEvenSubgraph.cycleCount_def] at hUc
        have hcyc_eq : U.cycles = {C₀} := by
          obtain ⟨C₁, hC₁⟩ := Finset.card_pos.mp hUc
          have hC₁_eq : C₁ = C₀ := by
            obtain ⟨c, hc, rfl⟩ := hUg.2.1 C₁ hC₁
            exact hG.pair_inv_eq_uniqueEvenCyclePair hc
          subst hC₁_eq
          refine Finset.eq_singleton_iff_unique_mem.mpr ⟨hC₁, fun C hC ↦ ?_⟩
          obtain ⟨c, hc, rfl⟩ := hUg.2.1 C hC
          exact hG.pair_inv_eq_uniqueEvenCyclePair hc
        have hP_edge : ∀ e ∈ U.edges, ∀ x ∈ e, x ∈ P := fun e he x hx ↦ by
          have hdisj := hUg.2.2.2.2.1 he (hcyc_eq ▸ Finset.mem_singleton_self C₀)
          rw [hC₀_supp] at hdisj
          exact Finset.disjoint_left.mp hdisj (Sym2.mem_toFinset.mpr hx)
        let M : Finset (Sym2 P) := U.edges.preimage emb.sym2Map emb.sym2Map.injective.injOn
        have hM_map : M.map emb.sym2Map = U.edges := by
          ext e
          simp only [M, Finset.mem_map, Finset.mem_preimage]
          refine ⟨fun ⟨_, ha, h⟩ ↦ h ▸ ha, fun he ↦ ?_⟩
          induction e using Sym2.ind with | _ a b =>
          exact ⟨s(⟨a, hP_edge _ he a (Sym2.mem_mk_left _ _)⟩,
              ⟨b, hP_edge _ he b (Sym2.mem_mk_right _ _)⟩), he, rfl⟩
        have hM_isK : hG.cycleDeletedGraph.IsKMatching (2 * (k - hG.girth / 2)) M := by
          refine ⟨fun e he ↦ ?_, fun e₁ h₁ e₂ h₂ hne ↦ ?_, ?_⟩
          · have heU : emb.sym2Map e ∈ U.edges := Finset.mem_preimage.mp he
            have hadj := hUg.1 _ heU
            induction e using Sym2.ind with | _ a b => exact hadj
          · have h₁U := Finset.mem_preimage.mp h₁
            have h₂U := Finset.mem_preimage.mp h₂
            have hd := hUg.2.2.1 h₁U h₂U fun h ↦ hne (emb.sym2Map.injective h)
            rw [Finset.disjoint_left]
            intro x hx₁ hx₂
            exact Finset.disjoint_left.mp hd
              (Sym2.mem_toFinset.mpr (Sym2.mem_map.mpr ⟨x, Sym2.mem_toFinset.mp hx₁, rfl⟩))
              (Sym2.mem_toFinset.mpr (Sym2.mem_map.mpr ⟨x, Sym2.mem_toFinset.mp hx₂, rfl⟩))
          · have hsupp_eq : U.edges.biUnion Sym2.toFinset = (M.biUnion Sym2.toFinset).map emb := by
              rw [← hM_map]
              ext x
              simp only [Finset.mem_biUnion, Finset.mem_map, Sym2.mem_toFinset]
              constructor
              · rintro ⟨_, ⟨e, he, rfl⟩, hx⟩
                obtain ⟨y, hy, rfl⟩ := Sym2.mem_map.mp hx
                exact ⟨y, ⟨e, he, hy⟩, rfl⟩
              · rintro ⟨y, ⟨e, he, hy⟩, rfl⟩
                exact ⟨emb.sym2Map e, ⟨e, he, rfl⟩, Sym2.mem_map.mpr ⟨y, hy, rfl⟩⟩
            have hdisj_U : Disjoint (U.edges.biUnion Sym2.toFinset) hG.cycleVertFinset := by
              rw [Finset.disjoint_left]
              intro x hx hxC
              obtain ⟨e, he, hxe⟩ := Finset.mem_biUnion.mp hx
              exact hP_edge e he x (Sym2.mem_toFinset.mp hxe) hxC
            have hcard_U := hUg.2.2.2.2.2
            have hcsing : ({C₀} : Finset (Sym2 (Equiv.Perm V))).biUnion cycleSupport =
                cycleSupport C₀ := by
              ext x; simp
            rw [hcyc_eq, hcsing, hC₀_supp,
              Finset.card_union_of_disjoint hdisj_U, hsupp_eq, Finset.card_map,
              hG.card_cycleVertFinset] at hcard_U
            omega
        have hM_mem : M ∈ hG.cycleDeletedGraph.edgeMatchings (k - hG.girth / 2) :=
          mem_edgeMatchings_iff.mpr (isEdgeMatching_iff_isKMatching.mpr hM_isK)
        refine ⟨M, Finset.mem_coe.mpr hM_mem, ?_⟩
        exact ElemEvenSubgraph.ext hM_map hcyc_eq.symm
    rw [hbij]
    have hconst : ∀ M : Finset (Sym2 P),
        (-1 : ℝ) ^ ((lift M).posCycleCount S) * (2 : ℝ) ^ (lift M).cycleCount =
          -(2 * hG.uniqueCycleSign S) := fun M ↦ by
      have hcc : (lift M).cycleCount = 1 := by simp [lift, ElemEvenSubgraph.cycleCount_def]
      rw [hcc, pow_one, ElemEvenSubgraph.posCycleCount_def]
      dsimp [lift]
      rcases hG.uniqueCycleSign_eq_one_or_neg_one heven hS with hsign | hsign
      · have hfilt : (@Finset.filter _ (fun C ↦ cycleSign S C = 1) (Classical.decPred _)
            ({C₀} : Finset (Sym2 (Equiv.Perm V)))).card = 1 := by
          have hmem : cycleSign S C₀ = 1 := hsign
          rw [Finset.filter_singleton, ite_eq_left_iff.mpr (fun hn ↦ absurd hmem hn),
            Finset.card_singleton]
        rw [hfilt, pow_one, hsign]
        ring
      · have hfilt : (@Finset.filter _ (fun C ↦ cycleSign S C = 1) (Classical.decPred _)
            ({C₀} : Finset (Sym2 (Equiv.Perm V)))).card = 0 := by
          have hmem : ¬ cycleSign S C₀ = 1 := by
            rw [← IsUnicyclic.uniqueCycleSign_def, hsign]
            norm_num
          rw [Finset.filter_singleton, ite_eq_right_iff.mpr (fun hm ↦ absurd hm hmem),
            Finset.card_empty]
        rw [hfilt, pow_zero, hsign]
        ring
    rw [Finset.sum_congr rfl fun M _ ↦ hconst M, Finset.sum_const, nsmul_eq_mul]
    ring
  rw [hsum]
  ring

/-- For an even-girth min-cycle-oriented matrix `S` (`G⁻`) and `hG.girth ≤ 2 * k`,
`c_{2k}(S) = m_k(G) - 2 * m_{k - ℓ/2}(G - C)`. -/
theorem IsUnicyclic.skewCharpolyCoeff_eq_of_isCycleMinOriented {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsUnicyclic) (heven : Even hG.girth) {S : Matrix V V ℝ}
    (hmin : hG.IsCycleMinOriented S) {k : ℕ} (hle : hG.girth ≤ 2 * k) :
    S.skewCharpolyCoeff (2 * k) =
      (G.edgeMatchingCount k : ℝ) -
        2 * (hG.cycleDeletedGraph.edgeMatchingCount (k - hG.girth / 2) : ℝ) := by
  rw [hG.skewCharpolyCoeff_eq_of_even_girth heven hmin.isSkewAdjMatrix hle,
    hmin.uniqueCycleSign_eq heven, mul_one]

/-- For an even-girth max-cycle-oriented matrix `S` (`G⁺`) and `hG.girth ≤ 2 * k`,
`c_{2k}(S) = m_k(G) + 2 * m_{k - ℓ/2}(G - C)`. -/
theorem IsUnicyclic.skewCharpolyCoeff_eq_of_isCycleMaxOriented {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsUnicyclic) (heven : Even hG.girth) {S : Matrix V V ℝ}
    (hmax : hG.IsCycleMaxOriented S) {k : ℕ} (hle : hG.girth ≤ 2 * k) :
    S.skewCharpolyCoeff (2 * k) =
      (G.edgeMatchingCount k : ℝ) +
        2 * (hG.cycleDeletedGraph.edgeMatchingCount (k - hG.girth / 2) : ℝ) := by
  rw [hG.skewCharpolyCoeff_eq_of_even_girth heven hmax.isSkewAdjMatrix hle,
    hmax.uniqueCycleSign_eq heven]
  ring

end UnicyclicCoeffs

/-! ### 3. Unicyclic Quasi-Order Dominance (`Lemma \ref{coeff}`) and Skew Energy -/

section UnicyclicOrder

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Upper Dominance in `G` (`Lemma \ref{coeff}`, upper bound)**: every skew adjacency matrix `S`
of a unicyclic graph `G` satisfies `S ≼ Smax` (`S.SkewCoeffLe Smax`) for any max-cycle-oriented
`Smax` (`G⁺`). -/
theorem IsUnicyclic.skewCoeffLe_of_isCycleMaxOriented {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsUnicyclic) {S Smax : Matrix V V ℝ} (hS : G.IsSkewAdjMatrix S)
    (hmax : hG.IsCycleMaxOriented Smax) : S.SkewCoeffLe Smax := by
  intro k
  rcases Nat.even_or_odd hG.girth with heven | hodd
  · by_cases hlt : 2 * k < hG.girth
    · rw [hG.skewCharpolyCoeff_eq_of_lt_girth hS hlt,
        hG.skewCharpolyCoeff_eq_of_lt_girth hmax.isSkewAdjMatrix hlt]
    · have hle : hG.girth ≤ 2 * k := Nat.le_of_not_lt hlt
      rw [hG.skewCharpolyCoeff_eq_of_even_girth heven hS hle,
        hG.skewCharpolyCoeff_eq_of_isCycleMaxOriented heven hmax hle]
      have hnn : (0 : ℝ) ≤ (hG.cycleDeletedGraph.edgeMatchingCount (k - hG.girth / 2) : ℝ) :=
        Nat.cast_nonneg _
      rcases hG.uniqueCycleSign_eq_one_or_neg_one heven hS with hs | hs <;>
        rw [hs] <;> linarith
  · rw [hG.skewCharpolyCoeff_eq_of_odd_girth hodd hS,
      hG.skewCharpolyCoeff_eq_of_odd_girth hodd hmax.isSkewAdjMatrix]

/-- **Lower Dominance in `G` (`Lemma \ref{coeff}`, lower bound)**: any min-cycle-oriented matrix
`Smin` (`G⁻`) satisfies `Smin ≼ S` (`Smin.SkewCoeffLe S`) for every skew adjacency matrix `S`
of `G`. -/
theorem IsUnicyclic.skewCoeffLe_of_isCycleMinOriented {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsUnicyclic) {Smin S : Matrix V V ℝ} (hmin : hG.IsCycleMinOriented Smin)
    (hS : G.IsSkewAdjMatrix S) : Smin.SkewCoeffLe S := by
  intro k
  rcases Nat.even_or_odd hG.girth with heven | hodd
  · by_cases hlt : 2 * k < hG.girth
    · rw [hG.skewCharpolyCoeff_eq_of_lt_girth hmin.isSkewAdjMatrix hlt,
        hG.skewCharpolyCoeff_eq_of_lt_girth hS hlt]
    · have hle : hG.girth ≤ 2 * k := Nat.le_of_not_lt hlt
      rw [hG.skewCharpolyCoeff_eq_of_isCycleMinOriented heven hmin hle,
        hG.skewCharpolyCoeff_eq_of_even_girth heven hS hle]
      have hnn : (0 : ℝ) ≤ (hG.cycleDeletedGraph.edgeMatchingCount (k - hG.girth / 2) : ℝ) :=
        Nat.cast_nonneg _
      rcases hG.uniqueCycleSign_eq_one_or_neg_one heven hS with hs | hs <;>
        rw [hs] <;> linarith
  · rw [hG.skewCharpolyCoeff_eq_of_odd_girth hodd hmin.isSkewAdjMatrix,
      hG.skewCharpolyCoeff_eq_of_odd_girth hodd hS]

/-- For any unicyclic graph `G`, `G⁻ ≼ G⁺`. -/
theorem IsUnicyclic.skewCoeffLe_of_isCycleMinOriented_of_isCycleMaxOriented {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsUnicyclic) {Smin Smax : Matrix V V ℝ}
    (hmin : hG.IsCycleMinOriented Smin) (hmax : hG.IsCycleMaxOriented Smax) :
    Smin.SkewCoeffLe Smax :=
  hG.skewCoeffLe_of_isCycleMaxOriented hmin.isSkewAdjMatrix hmax

/-- For an even-girth unicyclic graph `G`, `G⁻ ≺ G⁺` (`Smin.SkewCoeffLt Smax`), strictly at
degree index `k = hG.girth / 2`. -/
theorem IsUnicyclic.skewCoeffLt_of_isCycleMinOriented_of_isCycleMaxOriented {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsUnicyclic) (heven : Even hG.girth)
    {Smin Smax : Matrix V V ℝ} (hmin : hG.IsCycleMinOriented Smin)
    (hmax : hG.IsCycleMaxOriented Smax) : Smin.SkewCoeffLt Smax := by
  refine ⟨hG.skewCoeffLe_of_isCycleMinOriented_of_isCycleMaxOriented hmin hmax, hG.girth / 2, ?_⟩
  have h2k : 2 * (hG.girth / 2) = hG.girth := by
    rcases heven with ⟨m, hm⟩; omega
  rw [hG.skewCharpolyCoeff_eq_of_isCycleMinOriented heven hmin (by omega),
    hG.skewCharpolyCoeff_eq_of_isCycleMaxOriented heven hmax (by omega)]
  simp only [Nat.sub_self, edgeMatchingCount_zero, Nat.cast_one, mul_one]
  linarith

/-- Every skew adjacency matrix `S` of a unicyclic graph `G` has skew energy at most that of
`G⁺`. -/
theorem IsUnicyclic.skewEnergy_le_of_isCycleMaxOriented {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsUnicyclic) {S Smax : Matrix V V ℝ} (hS : G.IsSkewAdjMatrix S)
    (hmax : hG.IsCycleMaxOriented Smax) : S.skewEnergy ≤ Smax.skewEnergy :=
  (hG.skewCoeffLe_of_isCycleMaxOriented hS hmax).skewEnergy_le
    hS.transpose_eq_neg hmax.isSkewAdjMatrix.transpose_eq_neg

/-- Every skew adjacency matrix `S` of a unicyclic graph `G` has skew energy at least that of
`G⁻`. -/
theorem IsUnicyclic.skewEnergy_le_of_isCycleMinOriented {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsUnicyclic) {Smin S : Matrix V V ℝ} (hmin : hG.IsCycleMinOriented Smin)
    (hS : G.IsSkewAdjMatrix S) : Smin.skewEnergy ≤ S.skewEnergy :=
  (hG.skewCoeffLe_of_isCycleMinOriented hmin hS).skewEnergy_le
    hmin.isSkewAdjMatrix.transpose_eq_neg hS.transpose_eq_neg

/-- On an even-girth unicyclic graph `G`, `G⁻` has strictly smaller skew energy than `G⁺`. -/
theorem IsUnicyclic.skewEnergy_lt_of_isCycleMinOriented_of_isCycleMaxOriented
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsUnicyclic) (heven : Even hG.girth)
    {Smin Smax : Matrix V V ℝ} (hmin : hG.IsCycleMinOriented Smin)
    (hmax : hG.IsCycleMaxOriented Smax) : Smin.skewEnergy < Smax.skewEnergy :=
  (hG.skewCoeffLt_of_isCycleMinOriented_of_isCycleMaxOriented heven hmin hmax).skewEnergy_lt
    hmin.isSkewAdjMatrix.transpose_eq_neg hmax.isSkewAdjMatrix.transpose_eq_neg

/-- On an odd-girth unicyclic graph `G`, all skew adjacency matrices have the same skew energy. -/
theorem IsUnicyclic.skewEnergy_eq_of_odd_girth {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsUnicyclic) (hodd : Odd hG.girth) {S₁ S₂ : Matrix V V ℝ}
    (hS₁ : G.IsSkewAdjMatrix S₁) (hS₂ : G.IsSkewAdjMatrix S₂) :
    S₁.skewEnergy = S₂.skewEnergy :=
  Matrix.skewEnergy_of_charpoly_eq
    ((hG.odd_girth_iff_isOddCycleGraph.mp hodd).charpoly_eq_of_isSkewAdjMatrix hS₁ hS₂)

end UnicyclicOrder

/-! ### 4. Concrete Witnesses -/

section Witnesses

/-- Strict coefficientwise dominance witness on `C₄`: `C_4^- ≺ C_4^+`. -/
theorem skewCoeffLt_cycleGraph_four :
    skewAdjMatrixCycleGraphFourNeg.SkewCoeffLt skewAdjMatrixCycleGraphFourPos :=
  isUnicyclic_cycleGraph_four.skewCoeffLt_of_isCycleMinOriented_of_isCycleMaxOriented
    (by rw [girth_cycleGraph_four]; decide)
    isCycleMinOriented_cycleGraph_four_neg
    isCycleMaxOriented_cycleGraph_four_pos

/-- The paw graph on `Fin 4` is unicyclic. -/
theorem isUnicyclic_pawGraph : pawGraph.IsUnicyclic := by
  rw [isUnicyclic_def]
  refine ⟨pawGraph_connected, ?_⟩
  have h : pawGraph.edgeFinset.card = 4 := by decide
  simpa using h

/-- The girth of `pawGraph` is `3`. -/
theorem girth_pawGraph : isUnicyclic_pawGraph.girth = 3 := by
  have hle : isUnicyclic_pawGraph.girth ≤ 4 :=
    isUnicyclic_pawGraph.girth_le_card.trans (by simp)
  have h3 : 3 ≤ isUnicyclic_pawGraph.girth := isUnicyclic_pawGraph.three_le_girth
  have hnot_bip : ¬ pawGraph.IsBipartite := by
    rintro ⟨c⟩
    have h01 : c 0 ≠ c 1 := c.valid ((pawGraph_adj 0 1).mpr (by decide))
    have h12 : c 1 ≠ c 2 := c.valid ((pawGraph_adj 1 2).mpr (by decide))
    have h02 : c 0 ≠ c 2 := c.valid ((pawGraph_adj 0 2).mpr (by decide))
    have hv0 : (c 0).val < 2 := (c 0).isLt
    have hv1 : (c 1).val < 2 := (c 1).isLt
    have hv2 : (c 2).val < 2 := (c 2).isLt
    have hn01 : (c 0).val ≠ (c 1).val := fun h ↦ h01 (Fin.ext h)
    have hn12 : (c 1).val ≠ (c 2).val := fun h ↦ h12 (Fin.ext h)
    have hn02 : (c 0).val ≠ (c 2).val := fun h ↦ h02 (Fin.ext h)
    omega
  have hodd : Odd isUnicyclic_pawGraph.girth := by
    rw [← Nat.not_even_iff_odd, isUnicyclic_pawGraph.even_girth_iff_isBipartite]
    exact hnot_bip
  rcases hodd with ⟨m, hm⟩
  omega

/-- Positive witness for `exists_isPendant_of_girth_lt_card`: `pawGraph` has girth `3 < 4` and a
pendant vertex outside its triangle. -/
theorem exists_isPendant_pawGraph :
    ∃ v : Fin 4, pawGraph.degree v = 1 ∧ v ∉ isUnicyclic_pawGraph.cycleVertFinset :=
  isUnicyclic_pawGraph.exists_isPendant_of_girth_lt_card (by rw [girth_pawGraph]; decide)

end Witnesses

end SimpleGraph
