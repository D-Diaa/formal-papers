/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.Combinatorics.SetBernoulli.Basic
public import PaperLib.Probability.Concentration.MultiplicativeChernoff
public import PaperLib.Probability.MarkovianEvolvingGraph.EdgeMarkovianKernel

import Mathlib.Tactic.Positivity

/-!
# Binomial External Neighborhood Laws and Two-Regime Vertex Expansion in `G(V, p)`

This module establishes the exact binomial distribution of external vertex neighborhoods in
`G(V, p)` and proves high-probability two-regime node expansion above the connectivity threshold:

1. **Exact binomial law of external neighborhoods (`SimpleGraph.externalNeighborProb`,
   `SimpleGraph.hasLaw_card_externalNeighborFinset_binomialRandom`)**: for any `I : Finset V`,
   `G ↦ (G.externalNeighborFinset I).card` under `G(V, p)` has exact distribution
   `Bin(Fintype.card V - I.card, 1 - (1 - p) ^ I.card)` and expectation
   `(Fintype.card V - I.card) * (1 - (1 - p) ^ I.card)`.
2. **Two-regime node expansion of `G(V, p)` (`SimpleGraph.edgeExpansionRate`,
   `SimpleGraph.binomialRandom_real_forall_isNodeExpander_ge`)**: when `2 ≤ |V|` and
   `256 * log |V| / |V| ≤ p`, `G(V, p)` is simultaneously an `(m, edgeExpansionRate |V| p m)`-node
   expander for all `1 ≤ m ≤ |V| / 2` with probability at least `1 - 1 / |V| ^ 4`, and its
   stationary realization along `edgeMarkovianKernel V p q` inherits the same expansion bound at
   every step `t`.

## Main declarations

* `SimpleGraph.externalNeighborProb`,
  `SimpleGraph.binomialRandom_real_disjoint_externalNeighborFinset`,
  `SimpleGraph.hasLaw_card_externalNeighborFinset_binomialRandom`,
  `SimpleGraph.integral_card_externalNeighborFinset_binomialRandom`,
  `SimpleGraph.binomialRandom_real_maxDegree_tail_le`,
  `SimpleGraph.externalNeighborProb_nontrivial_witness`.
* `SimpleGraph.edgeExpansionRate`, `SimpleGraph.edgeExpansionRate_pos`,
  `SimpleGraph.edgeExpansionRate_anti`,
  `SimpleGraph.binomialRandom_real_forall_isNodeExpander_ge`,
  `SimpleGraph.binomialRandom_real_isNodeExpander_ge`,
  `SimpleGraph.edgeMarkovian_stationary_forall_isNodeExpander_ge`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped BigOperators ENNReal NNReal ProbabilityTheory

namespace SimpleGraph

/-! ### 1. Exact binomial law of external neighborhoods in `G(V, p)` -/

section ExternalNeighborhoodBinomial

variable {V : Type*} [Fintype V]

/-- Single-vertex attachment probability `1 - (1 - p) ^ m` in `[0, 1]` to a subset of size `m` in
`G(V, p)`. -/
noncomputable def externalNeighborProb (p : unitInterval) (m : ℕ) : unitInterval :=
  ⟨1 - (1 - (p : ℝ)) ^ m,
    ⟨sub_nonneg.mpr (pow_le_one₀ (sub_nonneg.mpr p.2.2) (by linarith [p.2.1])),
      sub_le_self 1 (pow_nonneg (sub_nonneg.mpr p.2.2) m)⟩⟩

/-- Real coercion `(externalNeighborProb p m : ℝ) = 1 - (1 - p) ^ m`. -/
@[simp]
theorem coe_externalNeighborProb (p : unitInterval) (m : ℕ) :
    (externalNeighborProb p m : ℝ) = 1 - (1 - (p : ℝ)) ^ m := rfl

/-- Exact probability `(1 - p) ^ (|I| * |T|)` that no edge of `G(V, p)` joins disjoint subsets
`I` and `T` (`Disjoint (G.externalNeighborFinset I) T`). -/
theorem binomialRandom_real_disjoint_externalNeighborFinset (p : unitInterval)
    {I T : Finset V} (hdisj : Disjoint I T) :
    (G(V, p)).real {G : SimpleGraph V | Disjoint (G.externalNeighborFinset I) T} =
      (1 - (p : ℝ)) ^ (I.card * T.card) := by
  classical
  let C : Finset (Sym2 V) := (I ×ˢ T).image fun x : V × V ↦ s(x.1, x.2)
  have hCu : (C : Set (Sym2 V)) ⊆ Sym2.diagSetᶜ := by
    intro e he
    simp only [C, Finset.mem_coe, Finset.mem_image, Finset.mem_product] at he
    obtain ⟨⟨w, u⟩, ⟨hw, hu⟩, rfl⟩ := he
    simp only [Set.mem_compl_iff, Sym2.mem_diagSet, Sym2.mk_isDiag_iff]
    rintro rfl
    exact Finset.disjoint_left.mp hdisj hw hu
  have hC_card : C.card = I.card * T.card := by
    have hinj : Set.InjOn (fun x : V × V ↦ s(x.1, x.2)) (I ×ˢ T : Finset (V × V)) := by
      rintro ⟨w₁, u₁⟩ h₁ ⟨w₂, u₂⟩ h₂ heq
      obtain ⟨hw₁, _⟩ := Finset.mem_product.mp (Finset.mem_coe.mp h₁)
      obtain ⟨_, hu₂⟩ := Finset.mem_product.mp (Finset.mem_coe.mp h₂)
      rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact False.elim (Finset.disjoint_left.mp hdisj hw₁ hu₂)
    rw [Finset.card_image_of_injOn hinj, Finset.card_product]
  have hpre : fromEdgeSet ⁻¹' {G : SimpleGraph V | Disjoint (G.externalNeighborFinset I) T} =
      {S : Set (Sym2 V) | Disjoint (C : Set (Sym2 V)) S} := by
    ext S
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Finset.disjoint_left,
      mem_externalNeighborFinset_iff, fromEdgeSet_adj, Set.disjoint_left, C, Finset.mem_coe,
      Finset.mem_image, Finset.mem_product]
    constructor
    · rintro hS _ ⟨x, ⟨hw, hu⟩, rfl⟩ heS
      have hne : x.1 ≠ x.2 := fun hwu ↦ Finset.disjoint_left.mp hdisj hw (hwu ▸ hu)
      have huI : x.2 ∉ I := Finset.disjoint_right.mp hdisj hu
      exact hS ⟨huI, x.1, hw, heS, hne⟩ hu
    · rintro hS u ⟨_, w, hw, heS, _⟩ huT
      exact hS ⟨(w, u), ⟨hw, huT⟩, rfl⟩ heS
  rw [binomialRandom_eq_map, map_measureReal_apply measurable_fromEdgeSet
      (Set.toFinite _).measurableSet, hpre,
    ProbabilityTheory.setBernoulli_real_disjoint_finset p hCu, hC_card]

private lemma binomialRandom_real_disjoint_and_subset_externalNeighborFinset
    (p : unitInterval) (I : Finset V) :
    ∀ S : Finset V, Disjoint I S →
      ∀ T : Finset V, Disjoint I T → Disjoint S T →
        (G(V, p)).real
            {G : SimpleGraph V |
              Disjoint (G.externalNeighborFinset I) T ∧ S ⊆ G.externalNeighborFinset I} =
          (1 - (p : ℝ)) ^ (I.card * T.card) * (1 - (1 - (p : ℝ)) ^ I.card) ^ S.card := by
  classical
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro _ T hIT _
    simp [binomialRandom_real_disjoint_externalNeighborFinset p hIT]
  | @insert u S huS ih =>
    intro hIuS T hIT hST
    have huI : u ∉ I := fun huI ↦ Finset.disjoint_left.mp hIuS huI (Finset.mem_insert_self u S)
    have hIS : Disjoint I S := hIuS.mono_right (Finset.subset_insert u S)
    have huT : u ∉ T := Finset.disjoint_left.mp hST (Finset.mem_insert_self u S)
    have hST' : Disjoint S T := hST.mono_left (Finset.subset_insert u S)
    have hI_insT : Disjoint I (insert u T) := Finset.disjoint_insert_right.mpr ⟨huI, hIT⟩
    have hS_insT : Disjoint S (insert u T) := Finset.disjoint_insert_right.mpr ⟨huS, hST'⟩
    let E : Set (SimpleGraph V) :=
      {G | Disjoint (G.externalNeighborFinset I) T ∧ S ⊆ G.externalNeighborFinset I}
    let E₁ : Set (SimpleGraph V) :=
      {G | Disjoint (G.externalNeighborFinset I) T ∧ insert u S ⊆ G.externalNeighborFinset I}
    let E₂ : Set (SimpleGraph V) :=
      {G | Disjoint (G.externalNeighborFinset I) (insert u T) ∧ S ⊆ G.externalNeighborFinset I}
    have hpart : E = E₁ ∪ E₂ := by
      ext G
      simp only [E, E₁, E₂, Set.mem_ofPred_eq, Set.mem_union, Finset.insert_subset_iff,
        Finset.disjoint_insert_right]
      by_cases huG : u ∈ G.externalNeighborFinset I <;> tauto
    have hdisjE : Disjoint E₁ E₂ := Set.disjoint_left.mpr fun G h₁ h₂ ↦
      (Finset.disjoint_insert_right.mp h₂.1).1 (h₁.2 (Finset.mem_insert_self u S))
    have hunion : (G(V, p)).real E = (G(V, p)).real E₁ + (G(V, p)).real E₂ := by
      rw [hpart, measureReal_union hdisjE (Set.toFinite E₂).measurableSet]
    have hE := ih hIS T hIT hST'
    have hE₂ := ih hIS (insert u T) hI_insT hS_insT
    change (G(V, p)).real E = _ at hE
    change (G(V, p)).real E₂ = _ at hE₂
    rw [Finset.card_insert_of_notMem huT, mul_add, mul_one, pow_add] at hE₂
    rw [Finset.card_insert_of_notMem huS, pow_succ]
    change (G(V, p)).real E₁ = _
    linarith

/-- **Exact Binomial External Neighborhood Law**: for any `I : Finset V` and `p : unitInterval`,
under `G(V, p)` the external neighborhood cardinality `G ↦ (G.externalNeighborFinset I).card` has
exact distribution `Bin(Fintype.card V - I.card, externalNeighborProb p I.card)`. -/
theorem hasLaw_card_externalNeighborFinset_binomialRandom (I : Finset V) (p : unitInterval) :
    HasLaw (fun G : SimpleGraph V ↦ (G.externalNeighborFinset I).card)
      Bin(Fintype.card V - I.card, externalNeighborProb p I.card) G(V, p) := by
  classical
  have hmeas_card : Measurable (fun G : SimpleGraph V ↦ (G.externalNeighborFinset I).card) :=
    fun _ _ ↦ (Set.toFinite _).measurableSet
  refine ⟨hmeas_card.aemeasurable, Measure.ext_of_measureReal_singleton fun k ↦ ?_⟩
  rw [map_measureReal_apply hmeas_card (measurableSet_singleton k),
    ProbabilityTheory.binomial_real_singleton]
  let U : Finset V := Finset.univ \ I
  have hU_card : U.card = Fintype.card V - I.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
  have hIU : Disjoint I U := disjoint_sdiff_self_right
  have hpre : (fun G : SimpleGraph V ↦ (G.externalNeighborFinset I).card) ⁻¹' {k} =
      ⋃ S ∈ U.powersetCard k, {G : SimpleGraph V | G.externalNeighborFinset I = S} := by
    ext G
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion, Finset.mem_powersetCard,
      Set.mem_ofPred_eq]
    constructor
    · intro hk
      refine ⟨G.externalNeighborFinset I, ⟨fun u hu ↦ ?_, hk⟩, rfl⟩
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, (G.mem_externalNeighborFinset_iff.mp hu).1⟩
    · rintro ⟨S, ⟨_, hSc⟩, rfl⟩
      exact hSc
  have hdisj : Set.PairwiseDisjoint (↑(U.powersetCard k) : Set (Finset V))
      (fun S ↦ {G : SimpleGraph V | G.externalNeighborFinset I = S}) :=
    fun _ _ _ _ hne ↦ Set.disjoint_left.mpr fun _ h₁ h₂ ↦ hne (h₁.symm.trans h₂)
  rw [hpre, measureReal_biUnion_finset hdisj (fun _ _ ↦ (Set.toFinite _).measurableSet)]
  have hterm : ∀ S ∈ U.powersetCard k,
      (G(V, p)).real {G : SimpleGraph V | G.externalNeighborFinset I = S} =
        (externalNeighborProb p I.card : ℝ) ^ k *
          (1 - (externalNeighborProb p I.card : ℝ)) ^ (Fintype.card V - I.card - k) := by
    intro S hS
    obtain ⟨hSU, hScard⟩ := Finset.mem_powersetCard.mp hS
    have hIS : Disjoint I S := hIU.mono_right hSU
    have hIT : Disjoint I (U \ S) := hIU.mono_right Finset.sdiff_subset
    have hST : Disjoint S (U \ S) := disjoint_sdiff_self_right
    have heqS : {G : SimpleGraph V | G.externalNeighborFinset I = S} =
        {G : SimpleGraph V |
          Disjoint (G.externalNeighborFinset I) (U \ S) ∧ S ⊆ G.externalNeighborFinset I} := by
      ext G
      simp only [Set.mem_ofPred_eq]
      constructor
      · intro hG; rw [hG]; exact ⟨hST, Finset.Subset.refl S⟩
      · rintro ⟨hd, hsub⟩
        refine Finset.Subset.antisymm (fun u hu ↦ ?_) hsub
        have huU : u ∈ U :=
          Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, (G.mem_externalNeighborFinset_iff.mp hu).1⟩
        by_contra huS
        exact Finset.disjoint_left.mp hd hu (Finset.mem_sdiff.mpr ⟨huU, huS⟩)
    have hTcard : (U \ S).card = Fintype.card V - I.card - k := by
      rw [Finset.card_sdiff_of_subset hSU, hU_card, hScard]
    rw [heqS, binomialRandom_real_disjoint_and_subset_externalNeighborFinset p I S hIS (U \ S)
      hIT hST, hScard, hTcard, coe_externalNeighborProb]
    have hbase : 1 - (1 - (1 - (p : ℝ)) ^ I.card) = (1 - (p : ℝ)) ^ I.card := by ring
    rw [hbase, ← pow_mul, mul_comm]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_powersetCard, hU_card,
    nsmul_eq_mul]
  ring

/-- **Exact Expectation of External Neighborhood Size in `G(V, p)`**:
`𝔼[|N_G(I)|] = (|V| - |I|) * (1 - (1 - p) ^ |I|)`. -/
theorem integral_card_externalNeighborFinset_binomialRandom (I : Finset V) (p : unitInterval) :
    ∫ G, ((G.externalNeighborFinset I).card : ℝ) ∂G(V, p) =
      ((Fintype.card V - I.card : ℕ) : ℝ) * (1 - (1 - (p : ℝ)) ^ I.card) := by
  have hcast : HasLaw (Nat.cast : ℕ → ℝ)
      Bin(ℝ, Fintype.card V - I.card, externalNeighborProb p I.card)
      Bin(Fintype.card V - I.card, externalNeighborProb p I.card) :=
    ⟨Measurable.of_discrete.aemeasurable, rfl⟩
  have hlaw := hcast.fun_comp (hasLaw_card_externalNeighborFinset_binomialRandom I p)
  have hint := ProbabilityTheory.integral_of_hasLaw_binomial hlaw
  change ∫ G, ((G.externalNeighborFinset I).card : ℝ) ∂G(V, p) = _ at hint
  rw [hint, coe_externalNeighborProb, mul_comm]

/-- Concrete `[Nontrivial]` witness: on any nontrivial finite vertex type `V`, a singleton `{v}` at
`p = 1 / 2` has strictly positive expected external neighborhood `(Fintype.card V - 1) / 2`. -/
theorem externalNeighborProb_nontrivial_witness [Nontrivial V] :
    ∃ (v : V) (p : unitInterval), (p : ℝ) = 1 / 2 ∧
      0 < ∫ G, ((G.externalNeighborFinset {v}).card : ℝ) ∂G(V, p) := by
  obtain ⟨v, _, _⟩ := exists_pair_ne V
  have hcard : 2 ≤ Fintype.card V := Fintype.one_lt_card
  let p : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  refine ⟨v, p, rfl, ?_⟩
  rw [integral_card_externalNeighborFinset_binomialRandom, Finset.card_singleton]
  have hpos : (0 : ℝ) < ((Fintype.card V - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hp : 1 - (1 - (p : ℝ)) ^ (1 : ℕ) = (1 / 2 : ℝ) := by
    change 1 - (1 - (1 / 2 : ℝ)) ^ 1 = _; ring
  rw [hp]
  positivity


/-- Multiplicative Chernoff upper-tail bound on the maximum degree `G.maxDegree` under `G(V, p)`
on a nonempty finite vertex set `V`. -/
theorem binomialRandom_real_maxDegree_tail_le [Nonempty V]
    [∀ G : SimpleGraph V, DecidableRel G.Adj] (p : unitInterval) {δ : ℝ} (hδ : 0 ≤ δ) :
    (G(V, p)).real
        {G : SimpleGraph V |
          (1 + δ) * (((Fintype.card V - 1 : ℕ) : ℝ) * (p : ℝ)) ≤ (G.maxDegree : ℝ)} ≤
      (Fintype.card V : ℝ) *
        Real.exp (-(((Fintype.card V - 1 : ℕ) : ℝ) * (p : ℝ)) * δ ^ 2 / (2 + 2 * δ / 3)) := by
  classical
  let B : V → Set (SimpleGraph V) := fun v ↦
    {G : SimpleGraph V |
      (1 + δ) * ((externalNeighborProb p 1 : ℝ) * ((Fintype.card V - 1 : ℕ) : ℝ)) ≤
        ((G.externalNeighborFinset {v}).card : ℝ)}
  have hp1 : (externalNeighborProb p 1 : ℝ) = (p : ℝ) := by simp
  have hsub :
      {G : SimpleGraph V |
        (1 + δ) * (((Fintype.card V - 1 : ℕ) : ℝ) * (p : ℝ)) ≤ (G.maxDegree : ℝ)} ⊆
      ⋃ v ∈ (Finset.univ : Finset V), B v := by
    intro G hG
    obtain ⟨v, hv⟩ := G.exists_maximal_degree_vertex
    refine Set.mem_biUnion (Finset.mem_univ v) ?_
    have hext : (G.externalNeighborFinset {v}).card = G.degree v := by
      rw [← G.card_neighborFinset_eq_degree v]
      congr 1; ext u
      simp only [mem_externalNeighborFinset_iff, Finset.mem_singleton, exists_eq_left,
        mem_neighborFinset]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨(G.ne_of_adj h).symm, h⟩⟩
    simp only [B, Set.mem_ofPred_eq, hp1, hext, ← hv]
    simp only [Set.mem_ofPred_eq] at hG
    linarith
  have hB_le : ∀ v ∈ (Finset.univ : Finset V),
      (G(V, p)).real (B v) ≤
        Real.exp (-(((Fintype.card V - 1 : ℕ) : ℝ) * (p : ℝ)) * δ ^ 2 / (2 + 2 * δ / 3)) := by
    intro v _
    have hlaw := hasLaw_card_externalNeighborFinset_binomialRandom ({v} : Finset V) p
    rw [Finset.card_singleton] at hlaw
    have hch := ProbabilityTheory.measureReal_ge_one_add_mul_le_exp_of_hasLaw_binomial hlaw hδ
    refine hch.trans ?_
    rw [hp1]
    exact le_of_eq (by congr 1; ring)
  calc (G(V, p)).real _
      ≤ (G(V, p)).real (⋃ v ∈ (Finset.univ : Finset V), B v) :=
        measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ ∑ v ∈ (Finset.univ : Finset V), (G(V, p)).real (B v) :=
        measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _v ∈ (Finset.univ : Finset V),
          Real.exp (-(((Fintype.card V - 1 : ℕ) : ℝ) * (p : ℝ)) * δ ^ 2 / (2 + 2 * δ / 3)) :=
        Finset.sum_le_sum hB_le
    _ = (Fintype.card V : ℝ) *
          Real.exp (-(((Fintype.card V - 1 : ℕ) : ℝ) * (p : ℝ)) * δ ^ 2 / (2 + 2 * δ / 3)) := by
        simp

end ExternalNeighborhoodBinomial

/-! ### 2. Two-regime node expansion of `G(V, p)` above the connectivity threshold -/

section TwoRegimeNodeExpansion

/-- Two-regime vertex expansion rate `min (n * p / 32, n / (32 * m))` for `G(V, p)` on `n`
vertices. -/
noncomputable def edgeExpansionRate (n : ℕ) (p : unitInterval) (m : ℕ) : ℝ :=
  min ((n : ℝ) * (p : ℝ) / 32) ((n : ℝ) / (32 * (m : ℝ)))

/-- Definitional unfolding of `SimpleGraph.edgeExpansionRate`. -/
theorem edgeExpansionRate_def (n : ℕ) (p : unitInterval) (m : ℕ) :
    edgeExpansionRate n p m = min ((n : ℝ) * (p : ℝ) / 32) ((n : ℝ) / (32 * (m : ℝ))) := rfl

/-- Positivity of `edgeExpansionRate n p m` when `1 ≤ n`, `1 ≤ m`, and `0 < p`. -/
theorem edgeExpansionRate_pos {n m : ℕ} {p : unitInterval} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (hp : 0 < (p : ℝ)) :
    0 < edgeExpansionRate n p m := by
  rw [edgeExpansionRate_def]
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  exact lt_min (by positivity) (by positivity)

/-- `edgeExpansionRate n p` is antitone on positive integers `1 ≤ i ≤ j`. -/
theorem edgeExpansionRate_anti (n : ℕ) (p : unitInterval) {i j : ℕ}
    (hi : 1 ≤ i) (hij : i ≤ j) :
    edgeExpansionRate n p j ≤ edgeExpansionRate n p i := by
  rw [edgeExpansionRate_def, edgeExpansionRate_def]
  refine min_le_min_left _ ?_
  exact div_le_div_of_nonneg_left (Nat.cast_nonneg n)
    (mul_pos (by norm_num) (Nat.cast_pos.mpr hi))
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hij) (by norm_num))

private lemma exp_one_gt_two_point_five : (2.5 : ℝ) < Real.exp 1 := by
  have h := Real.sum_le_exp_of_nonneg (zero_le_one : (0 : ℝ) ≤ 1) 4
  simp [Finset.sum_range_succ, Nat.factorial] at h
  linarith

private lemma exp_one_lt_three : Real.exp 1 < 3 := by
  have h := Real.exp_bound (x := 1) (by norm_num) (n := 5) (by omega)
  rw [abs_le] at h
  have hsum := h.2
  simp [Finset.sum_range_succ, Nat.factorial] at hsum
  linarith

private lemma threshold_consequences {n : ℕ} {p : unitInterval} (hn2 : 2 ≤ n)
    (hp : 256 * Real.log (n : ℝ) / (n : ℝ) ≤ (p : ℝ)) :
    (128 : ℝ) < (n : ℝ) ∧ (4 : ℝ) < Real.log (n : ℝ) ∧ (1024 : ℝ) < (n : ℝ) * (p : ℝ) ∧
      0 < (p : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by
    rw [div_lt_iff₀ (by norm_num), mul_comm, ← Real.log_rpow (by norm_num)]
    have h4 : (2 : ℝ) ^ (2 : ℝ) = 4 := by norm_num
    rw [h4, Real.lt_log_iff_exp_lt (by norm_num)]
    linarith [exp_one_lt_three]
  have hlogn_ge : Real.log 2 ≤ Real.log (n : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hn2)
  have hp_pos : 0 < (p : ℝ) := lt_of_lt_of_le (div_pos (by linarith) hn_pos) hp
  have hmul_le : 256 * Real.log (n : ℝ) ≤ (n : ℝ) * (p : ℝ) := by
    have := (div_le_iff₀ hn_pos).mp hp; linarith
  have hnp_le_n : (n : ℝ) * (p : ℝ) ≤ (n : ℝ) :=
    mul_le_of_le_one_right hn_pos.le p.2.2
  have hn_gt_128 : (128 : ℝ) < (n : ℝ) := by linarith
  have hlogn_gt_4 : (4 : ℝ) < Real.log (n : ℝ) := by
    rw [Real.lt_log_iff_exp_lt hn_pos]
    have he4 : Real.exp 4 = (Real.exp 1) ^ (4 : ℕ) := by
      rw [← Real.exp_nat_mul]; norm_num
    have hpow : (Real.exp 1) ^ (4 : ℕ) < (3 : ℝ) ^ (4 : ℕ) :=
      pow_lt_pow_left₀ exp_one_lt_three (Real.exp_pos 1).le (by omega)
    linarith
  exact ⟨hn_gt_128, hlogn_gt_4, by linarith, hp_pos⟩

private lemma one_sub_one_sub_pow_ge_half_mul {p : unitInterval} {m : ℕ}
    (hmp : (m : ℝ) * (p : ℝ) ≤ 1) :
    (m : ℝ) * (p : ℝ) / 2 ≤ 1 - (1 - (p : ℝ)) ^ m := by
  have h1p_le : 1 - (p : ℝ) ≤ Real.exp (-(p : ℝ)) := by
    linarith [Real.add_one_le_exp (-(p : ℝ))]
  have hpow_le : (1 - (p : ℝ)) ^ m ≤ Real.exp (-(m : ℝ) * (p : ℝ)) := by
    calc (1 - (p : ℝ)) ^ m
        ≤ (Real.exp (-(p : ℝ))) ^ m := pow_le_pow_left₀ (sub_nonneg.mpr p.2.2) h1p_le m
      _ = Real.exp (-(m : ℝ) * (p : ℝ)) := by
        rw [← Real.exp_nat_mul]; ring_nf
  have hx_mem : (m : ℝ) * (p : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨mul_nonneg (Nat.cast_nonneg m) p.2.1, hmp⟩
  have hconv := ProbabilityTheory.exp_mul_le_one_add_mul_exp_sub_one hx_mem (-1)
  have hexp_m1 : Real.exp (-1) ≤ 1 / 2 := by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]
    linarith [exp_one_gt_two_point_five]
  have hneg : (-1 : ℝ) * ((m : ℝ) * (p : ℝ)) = -(m : ℝ) * (p : ℝ) := by ring
  rw [hneg] at hconv
  have hprod : ((m : ℝ) * (p : ℝ)) * (Real.exp (-1) - 1) ≤
      ((m : ℝ) * (p : ℝ)) * (1 / 2 - 1) :=
    mul_le_mul_of_nonneg_left (by linarith) hx_mem.1
  linarith

private lemma choose_le_pow_nat (n k : ℕ) : n.choose k ≤ n ^ k := by
  have h1 : n.choose k * k.factorial = n.descFactorial k := by
    rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
  calc n.choose k ≤ n.choose k * k.factorial := Nat.le_mul_of_pos_right _ (Nat.factorial_pos k)
    _ = n.descFactorial k := h1
    _ ≤ n ^ k := Nat.descFactorial_le_pow n k

private lemma choose_le_exp_five_div_thirty_two {n k : ℕ} (hk : 32 * k ≤ n) :
    (n.choose k : ℝ) ≤ Real.exp (5 * (n : ℝ) / 32) := by
  by_cases hk0 : k = 0
  · subst hk0
    simp only [Nat.choose_zero_right, Nat.cast_one]
    exact Real.one_le_exp (by positivity)
  have hk_pos : 0 < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk0)
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hdesc : (n.choose k : ℝ) * (k.factorial : ℝ) ≤ (n : ℝ) ^ k := by
    exact_mod_cast (show n.choose k * k.factorial ≤ n ^ k by
      rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
      exact Nat.descFactorial_le_pow n k)
  have hfact_exp : (k : ℝ) ^ k / (k.factorial : ℝ) ≤ Real.exp (k : ℝ) := by
    have hsum := Real.sum_le_exp_of_nonneg (Nat.cast_nonneg k) (k + 1)
    have hmem : k ∈ Finset.range (k + 1) := Finset.mem_range.mpr (Nat.lt_succ_self k)
    exact (Finset.single_le_sum (f := fun i : ℕ ↦ (k : ℝ) ^ i / (i.factorial : ℝ))
      (fun i _ ↦ by positivity) hmem).trans hsum
  have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hstirling : (n.choose k : ℝ) ≤ ((n : ℝ) / (k : ℝ)) ^ k * Real.exp (k : ℝ) := by
    refine ((le_div_iff₀ hfac_pos).mpr hdesc).trans ?_
    rw [div_pow, div_le_iff₀ hfac_pos]
    have hrew : ((n : ℝ) ^ k / (k : ℝ) ^ k * Real.exp (k : ℝ)) * (k.factorial : ℝ) =
        (n : ℝ) ^ k * (Real.exp (k : ℝ) * (k.factorial : ℝ) / (k : ℝ) ^ k) := by field_simp
    rw [hrew]
    have hge1 : 1 ≤ Real.exp (k : ℝ) * (k.factorial : ℝ) / (k : ℝ) ^ k := by
      rw [one_le_div (pow_pos hk_pos k)]
      exact (div_le_iff₀ hfac_pos).mp hfact_exp
    exact le_mul_of_one_le_right (by positivity) hge1
  have hpow_exp : ((n : ℝ) / (k : ℝ)) ^ k * Real.exp (k : ℝ) =
      Real.exp ((k : ℝ) * (Real.log ((n : ℝ) / (k : ℝ)) + 1)) := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos (div_pos hn_pos hk_pos), ← Real.exp_add]
    ring_nf
  rw [hpow_exp] at hstirling
  refine hstirling.trans (Real.exp_le_exp.mpr ?_)
  have hlog32_lt : Real.log 32 < 4 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    have he4 : Real.exp 4 = (Real.exp 1) ^ (4 : ℕ) := by
      rw [← Real.exp_nat_mul]; norm_num
    have hpow : (2.5 : ℝ) ^ (4 : ℕ) < (Real.exp 1) ^ (4 : ℕ) :=
      pow_lt_pow_left₀ exp_one_gt_two_point_five (by norm_num) (by omega)
    linarith [show (32 : ℝ) < (2.5 : ℝ) ^ (4 : ℕ) by norm_num]
  have hsplit : (n : ℝ) / (k : ℝ) = ((n : ℝ) / (32 * (k : ℝ))) * 32 := by field_simp
  have hlog_ub : Real.log ((n : ℝ) / (k : ℝ)) ≤ (n : ℝ) / (32 * (k : ℝ)) - 1 + 4 := by
    rw [hsplit, Real.log_mul (by positivity) (by norm_num)]
    linarith [Real.log_le_sub_one_of_pos (div_pos hn_pos (by positivity : 0 < 32 * (k : ℝ)))]
  have hkR : 32 * (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hk
  calc (k : ℝ) * (Real.log ((n : ℝ) / (k : ℝ)) + 1)
      ≤ (k : ℝ) * ((n : ℝ) / (32 * (k : ℝ)) + 4) :=
        mul_le_mul_of_nonneg_left (by linarith) hk_pos.le
    _ = (n : ℝ) / 32 + 4 * (k : ℝ) := by field_simp
    _ ≤ 5 * (n : ℝ) / 32 := by linarith

private lemma bad_subset_size_prob_le_small {V : Type*} [Fintype V] {p : unitInterval}
    (hn2 : 2 ≤ Fintype.card V)
    (hp : 256 * Real.log (Fintype.card V : ℝ) / (Fintype.card V : ℝ) ≤ (p : ℝ))
    {m : ℕ} (hm : m ∈ Finset.Icc 1 (Fintype.card V / 2)) (hregime : (m : ℝ) * (p : ℝ) ≤ 1) :
    (G(V, p)).real
        {G : SimpleGraph V |
          ∃ I : Finset V, I.card = m ∧
            ((G.externalNeighborFinset I).card : ℝ) <
              edgeExpansionRate (Fintype.card V) p m * (m : ℝ)} ≤
      1 / (Fintype.card V : ℝ) ^ (5 : ℕ) := by
  classical
  set n := Fintype.card V
  obtain ⟨hm1, _⟩ := Finset.mem_Icc.mp hm
  obtain ⟨hn_gt_128, _, _, _⟩ := threshold_consequences hn2 hp
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
  have hrate : edgeExpansionRate n p m = (n : ℝ) * (p : ℝ) / 32 := by
    rw [edgeExpansionRate_def, min_eq_left]
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    nlinarith
  have hbad_single : ∀ I ∈ (Finset.univ : Finset V).powersetCard m,
      (G(V, p)).real
          {G : SimpleGraph V |
            ((G.externalNeighborFinset I).card : ℝ) < edgeExpansionRate n p m * (m : ℝ)} ≤
        Real.exp (-8 * (m : ℝ) * Real.log (n : ℝ)) := by
    intro I hI
    have hIcard : I.card = m := (Finset.mem_powersetCard.mp hI).2
    have hnm_ge : (n : ℝ) / 2 ≤ ((n - m : ℕ) : ℝ) := by
      have : 2 * (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 2 * m ≤ n by omega)
      rw [Nat.cast_sub (by omega)]
      linarith
    have hq_ge := one_sub_one_sub_pow_ge_half_mul hregime
    let μ : ℝ := (externalNeighborProb p m : ℝ) * ((n - m : ℕ) : ℝ)
    have hμ_ge : (n : ℝ) * (m : ℝ) * (p : ℝ) / 4 ≤ μ := by
      have hprod := mul_le_mul hq_ge hnm_ge (by positivity) (externalNeighborProb p m).2.1
      dsimp only [μ]
      rw [coe_externalNeighborProb]
      linarith
    have hsub_ev : {G : SimpleGraph V |
          ((G.externalNeighborFinset I).card : ℝ) < edgeExpansionRate n p m * (m : ℝ)} ⊆
        {G : SimpleGraph V |
          ((G.externalNeighborFinset I).card : ℝ) ≤ (1 - (1 / 2 : ℝ)) * μ} := by
      intro G hG
      simp only [Set.mem_ofPred_eq, hrate] at hG ⊢
      linarith
    have hlaw := hasLaw_card_externalNeighborFinset_binomialRandom I p
    rw [hIcard] at hlaw
    have hch := ProbabilityTheory.measureReal_le_one_sub_mul_le_exp_of_hasLaw_binomial hlaw
      (δ := 1 / 2) (by norm_num)
    refine (measureReal_mono hsub_ev (measure_ne_top _ _)).trans
      (hch.trans (Real.exp_le_exp.mpr ?_))
    have hnp_log : 256 * Real.log (n : ℝ) ≤ (n : ℝ) * (p : ℝ) := by
      linarith [(div_le_iff₀ hn_pos).mp hp]
    have := mul_le_mul_of_nonneg_left hnp_log hm_pos.le
    linarith
  have hunion_eq :
      {G : SimpleGraph V |
        ∃ I : Finset V, I.card = m ∧
          ((G.externalNeighborFinset I).card : ℝ) < edgeExpansionRate n p m * (m : ℝ)} =
        ⋃ I ∈ (Finset.univ : Finset V).powersetCard m,
          {G : SimpleGraph V |
            ((G.externalNeighborFinset I).card : ℝ) < edgeExpansionRate n p m * (m : ℝ)} := by
    ext G; simp [Finset.mem_powersetCard]
  rw [hunion_eq]
  calc (G(V, p)).real _
      ≤ ∑ I ∈ (Finset.univ : Finset V).powersetCard m,
          (G(V, p)).real
            {G : SimpleGraph V |
              ((G.externalNeighborFinset I).card : ℝ) < edgeExpansionRate n p m * (m : ℝ)} :=
        measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _I ∈ (Finset.univ : Finset V).powersetCard m,
          Real.exp (-8 * (m : ℝ) * Real.log (n : ℝ)) := Finset.sum_le_sum hbad_single
    _ = (n.choose m : ℝ) * Real.exp (-8 * (m : ℝ) * Real.log (n : ℝ)) := by
        simp [Finset.card_powersetCard, n]
    _ ≤ ((n : ℝ) ^ m) * Real.exp (-8 * (m : ℝ) * Real.log (n : ℝ)) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast choose_le_pow_nat n m) (by positivity)
    _ = Real.exp (-7 * (m : ℝ) * Real.log (n : ℝ)) := by
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos hn_pos, ← Real.exp_add]; ring_nf
    _ ≤ Real.exp (-5 * Real.log (n : ℝ)) := by
        refine Real.exp_le_exp.mpr ?_
        have hmR1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm1
        have hln_nn : 0 ≤ Real.log (n : ℝ) := (Real.log_pos (by linarith)).le
        nlinarith
    _ = 1 / (n : ℝ) ^ (5 : ℕ) := by
        have : -5 * Real.log (n : ℝ) = -(Real.log (n : ℝ) * (5 : ℝ)) := by ring
        rw [this, Real.exp_neg, ← Real.rpow_def_of_pos hn_pos]
        norm_num [one_div]

private lemma bad_subset_size_prob_le_large {V : Type*} [Fintype V] {p : unitInterval}
    (hn2 : 2 ≤ Fintype.card V)
    (hp : 256 * Real.log (Fintype.card V : ℝ) / (Fintype.card V : ℝ) ≤ (p : ℝ))
    {m : ℕ} (hm : m ∈ Finset.Icc 1 (Fintype.card V / 2)) (hregime : 1 < (m : ℝ) * (p : ℝ)) :
    (G(V, p)).real
        {G : SimpleGraph V |
          ∃ I : Finset V, I.card = m ∧
            ((G.externalNeighborFinset I).card : ℝ) <
              edgeExpansionRate (Fintype.card V) p m * (m : ℝ)} ≤
      1 / (Fintype.card V : ℝ) ^ (5 : ℕ) := by
  classical
  set n := Fintype.card V
  obtain ⟨hm1, _⟩ := Finset.mem_Icc.mp hm
  obtain ⟨hn_gt_128, hlogn_gt_4, _, _⟩ := threshold_consequences hn2 hp
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
  have hrate_mul : edgeExpansionRate n p m * (m : ℝ) = (n : ℝ) / 32 := by
    rw [edgeExpansionRate_def, min_eq_right]
    · field_simp
    · rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  set b : ℕ := n / 32
  set a : ℕ := n - m - b
  have ha_ge : 15 * (n : ℝ) / 32 ≤ (a : ℝ) := by
    have hm_le : 2 * (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 2 * m ≤ n by omega)
    have hb_le : 32 * (b : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.mul_div_le n 32
    have haR : (a : ℝ) = (n : ℝ) - (m : ℝ) - (b : ℝ) := by
      rw [show a = n - (m + b) from Nat.sub_sub n m b, Nat.cast_sub (by omega), Nat.cast_add]; ring
    linarith
  let pairs : Finset (Finset V × Finset V) :=
    ((Finset.univ : Finset V).powersetCard m).biUnion fun I ↦
      ((Finset.univ \ I).powersetCard a).image fun A ↦ (I, A)
  have hsub_pairs :
      {G : SimpleGraph V |
        ∃ I : Finset V, I.card = m ∧
          ((G.externalNeighborFinset I).card : ℝ) < edgeExpansionRate n p m * (m : ℝ)} ⊆
        ⋃ P ∈ pairs, {G : SimpleGraph V | Disjoint (G.externalNeighborFinset P.1) P.2} := by
    rintro G ⟨I, hIcard, hlt⟩
    rw [hrate_mul] at hlt
    have hlt_nat : 32 * (G.externalNeighborFinset I).card < n := by
      exact_mod_cast (show 32 * ((G.externalNeighborFinset I).card : ℝ) < (n : ℝ) by linarith)
    let R : Finset V := (Finset.univ \ I) \ G.externalNeighborFinset I
    have hsub_ext : G.externalNeighborFinset I ⊆ Finset.univ \ I := fun u hu ↦
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, (G.mem_externalNeighborFinset_iff.mp hu).1⟩
    have hR_card : a ≤ R.card := by
      rw [Finset.card_sdiff_of_subset hsub_ext,
        Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hIcard]
      omega
    obtain ⟨A, hAR, hAcard⟩ := Finset.exists_subset_card_eq hR_card
    have hmemP : (I, A) ∈ pairs := by
      simp only [pairs, Finset.mem_biUnion, Finset.mem_powersetCard, Finset.mem_image]
      exact ⟨I, ⟨Finset.subset_univ I, hIcard⟩, A, ⟨hAR.trans Finset.sdiff_subset, hAcard⟩, rfl⟩
    exact Set.mem_biUnion hmemP (disjoint_sdiff_self_right.mono_right hAR)
  have hpair_prob : ∀ P ∈ pairs,
      (G(V, p)).real {G : SimpleGraph V | Disjoint (G.externalNeighborFinset P.1) P.2} ≤
        Real.exp (-(p : ℝ) * (m : ℝ) * (a : ℝ)) := by
    intro P hP
    simp only [pairs, Finset.mem_biUnion, Finset.mem_powersetCard, Finset.mem_image] at hP
    obtain ⟨I, ⟨_, hIc⟩, A, ⟨hAU, hAc⟩, rfl⟩ := hP
    dsimp only
    rw [binomialRandom_real_disjoint_externalNeighborFinset p
      (disjoint_sdiff_self_right.mono_right hAU), hIc, hAc]
    calc (1 - (p : ℝ)) ^ (m * a)
        ≤ (Real.exp (-(p : ℝ))) ^ (m * a) :=
          pow_le_pow_left₀ (sub_nonneg.mpr p.2.2) (by linarith [Real.add_one_le_exp (-(p : ℝ))]) _
      _ = Real.exp (-(p : ℝ) * (m : ℝ) * (a : ℝ)) := by
          rw [← Real.exp_nat_mul]; push_cast; ring_nf
  have hcard_pairs : pairs.card = n.choose m * (n - m).choose a := by
    simp only [pairs]; rw [Finset.card_biUnion]
    · have hconst : ∀ I ∈ (Finset.univ : Finset V).powersetCard m,
          (((Finset.univ \ I).powersetCard a).image fun A ↦ (I, A)).card = (n - m).choose a := by
        intro I hI
        obtain ⟨hIu, hIc⟩ := Finset.mem_powersetCard.mp hI
        rw [Finset.card_image_of_injective _ fun _ _ h ↦ (Prod.mk.inj h).2,
          Finset.card_powersetCard, Finset.card_sdiff_of_subset hIu, Finset.card_univ, hIc]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_powersetCard,
        Finset.card_univ, smul_eq_mul]
    · intro I₁ _ I₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]; rintro ⟨J, _⟩ h₁ h₂
      simp only [Finset.mem_image] at h₁ h₂
      obtain ⟨_, _, hJ₁⟩ := h₁; obtain ⟨_, _, hJ₂⟩ := h₂
      exact hne ((Prod.mk.inj hJ₁).1.trans (Prod.mk.inj hJ₂).1.symm)
  have hunion_bound :
      (G(V, p)).real
        {G : SimpleGraph V |
          ∃ I : Finset V, I.card = m ∧
            ((G.externalNeighborFinset I).card : ℝ) < edgeExpansionRate n p m * (m : ℝ)} ≤
        (n.choose m : ℝ) * ((n - m).choose a : ℝ) *
          Real.exp (-(p : ℝ) * (m : ℝ) * (a : ℝ)) := by
    refine (measureReal_mono hsub_pairs (measure_ne_top _ _)).trans ?_
    calc (G(V, p)).real (⋃ P ∈ pairs, _)
        ≤ ∑ P ∈ pairs, (G(V, p)).real _ := measureReal_biUnion_finset_le _ _
      _ ≤ ∑ _P ∈ pairs, Real.exp (-(p : ℝ) * (m : ℝ) * (a : ℝ)) := Finset.sum_le_sum hpair_prob
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, hcard_pairs]; push_cast; ring
  refine hunion_bound.trans ?_
  have h256 : 256 * Real.log (n : ℝ) ≤ (n : ℝ) := by
    have := (div_le_iff₀ hn_pos).mp hp
    have := mul_le_of_le_one_right hn_pos.le p.2.2
    linarith
  have hexp_n5 : Real.exp (-5 * Real.log (n : ℝ)) = 1 / (n : ℝ) ^ (5 : ℕ) := by
    have : -5 * Real.log (n : ℝ) = -(Real.log (n : ℝ) * (5 : ℝ)) := by ring
    rw [this, Real.exp_neg, ← Real.rpow_def_of_pos hn_pos]; norm_num [one_div]
  rw [← hexp_n5]
  by_cases hm32 : 32 * m ≤ n
  · have hchoose_a_le : (n - m).choose a ≤ n.choose b := by
      rw [← Nat.choose_symm (Nat.sub_le (n - m) b), show (n - m) - a = b by omega]
      exact Nat.choose_le_choose b (Nat.sub_le n m)
    have hcm := choose_le_exp_five_div_thirty_two hm32
    have hca : ((n - m).choose a : ℝ) ≤ Real.exp (5 * (n : ℝ) / 32) :=
      (Nat.cast_le.mpr hchoose_a_le).trans (choose_le_exp_five_div_thirty_two (Nat.mul_div_le n 32))
    have hpma_ge : 15 * (n : ℝ) / 32 ≤ (p : ℝ) * (m : ℝ) * (a : ℝ) := by nlinarith
    calc (n.choose m : ℝ) * ((n - m).choose a : ℝ) * Real.exp (-(p : ℝ) * (m : ℝ) * (a : ℝ))
        ≤ Real.exp (5 * (n : ℝ) / 32) * Real.exp (5 * (n : ℝ) / 32) *
            Real.exp (-(p : ℝ) * (m : ℝ) * (a : ℝ)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul hcm hca (by positivity) (by positivity))
            (by positivity)
      _ = Real.exp (10 * (n : ℝ) / 32 - (p : ℝ) * (m : ℝ) * (a : ℝ)) := by
          rw [← Real.exp_add, ← Real.exp_add]; ring_nf
      _ ≤ Real.exp (-5 * Real.log (n : ℝ)) := Real.exp_le_exp.mpr (by linarith)
  · push Not at hm32
    have h2n_m : (n.choose m : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast Nat.choose_le_two_pow n m
    have h2n_a : ((n - m).choose a : ℝ) ≤ (2 : ℝ) ^ n := by
      exact_mod_cast (Nat.choose_le_two_pow (n - m) a).trans
        (Nat.pow_le_pow_right (by omega) (Nat.sub_le n m))
    have h4_exp : ((2 : ℝ) ^ n) * ((2 : ℝ) ^ n) ≤ Real.exp (2 * (n : ℝ)) := by
      have h2_exp : (2 : ℝ) ≤ Real.exp 1 := by linarith [exp_one_gt_two_point_five]
      calc ((2 : ℝ) ^ n) * ((2 : ℝ) ^ n)
          ≤ (Real.exp 1) ^ n * (Real.exp 1) ^ n :=
            mul_le_mul (pow_le_pow_left₀ (by norm_num) h2_exp n)
              (pow_le_pow_left₀ (by norm_num) h2_exp n) (by positivity) (by positivity)
        _ = Real.exp (2 * (n : ℝ)) := by rw [← Real.exp_nat_mul, ← Real.exp_add]; ring_nf
    have hm_gt : (n : ℝ) / 32 ≤ (m : ℝ) := by
      have : (n : ℝ) ≤ 32 * (m : ℝ) := by exact_mod_cast hm32.le
      linarith
    have hpm_ge : 8 * Real.log (n : ℝ) ≤ (p : ℝ) * (m : ℝ) := by
      have h1 := mul_le_mul hp hm_gt (by positivity) p.2.1
      have hrew : (256 * Real.log (n : ℝ) / (n : ℝ)) * ((n : ℝ) / 32) = 8 * Real.log (n : ℝ) := by
        field_simp; ring
      linarith
    have hpma_ge : (15 / 4 : ℝ) * (n : ℝ) * Real.log (n : ℝ) ≤ (p : ℝ) * (m : ℝ) * (a : ℝ) := by
      have := mul_le_mul hpm_ge ha_ge (by positivity) (by positivity)
      linarith
    calc (n.choose m : ℝ) * ((n - m).choose a : ℝ) * Real.exp (-(p : ℝ) * (m : ℝ) * (a : ℝ))
        ≤ ((2 : ℝ) ^ n * (2 : ℝ) ^ n) * Real.exp (-(p : ℝ) * (m : ℝ) * (a : ℝ)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul h2n_m h2n_a (by positivity) (by positivity))
            (by positivity)
      _ ≤ Real.exp (2 * (n : ℝ)) * Real.exp (-(p : ℝ) * (m : ℝ) * (a : ℝ)) :=
          mul_le_mul_of_nonneg_right h4_exp (by positivity)
      _ = Real.exp (2 * (n : ℝ) - (p : ℝ) * (m : ℝ) * (a : ℝ)) := by rw [← Real.exp_add]; ring_nf
      _ ≤ Real.exp (-5 * Real.log (n : ℝ)) := by
          refine Real.exp_le_exp.mpr ?_
          have h128_ln : 128 * Real.log (n : ℝ) ≤ (n : ℝ) * Real.log (n : ℝ) :=
            mul_le_mul_of_nonneg_right hn_gt_128.le (by linarith)
          have h4n : 4 * (n : ℝ) ≤ (n : ℝ) * Real.log (n : ℝ) := by nlinarith
          linarith

/-- **Simultaneous Multi-Scale Node Expansion of `G(V, p)`**: when `2 ≤ |V|` and
`256 * log |V| / |V| ≤ p`, `G(V, p)` is simultaneously an `(m, edgeExpansionRate |V| p m)`-node
expander for all `1 ≤ m ≤ |V| / 2` with probability at least `1 - 1 / |V| ^ 4`. -/
theorem binomialRandom_real_forall_isNodeExpander_ge {V : Type*} [Fintype V] {p : unitInterval}
    (hn2 : 2 ≤ Fintype.card V)
    (hp : 256 * Real.log (Fintype.card V : ℝ) / (Fintype.card V : ℝ) ≤ (p : ℝ)) :
    1 - 1 / (Fintype.card V : ℝ) ^ (4 : ℕ) ≤
      (G(V, p)).real
        {G : SimpleGraph V |
          ∀ m ∈ Finset.Icc 1 (Fintype.card V / 2),
            G.IsNodeExpander (m : ℝ) (edgeExpansionRate (Fintype.card V) p m)} := by
  set n := Fintype.card V
  let badM : ℕ → Set (SimpleGraph V) := fun m ↦
    {G : SimpleGraph V |
      ∃ I : Finset V, I.card = m ∧
        ((G.externalNeighborFinset I).card : ℝ) < edgeExpansionRate n p m * (m : ℝ)}
  have hgood_eq :
      {G : SimpleGraph V |
        ∀ m ∈ Finset.Icc 1 (n / 2), G.IsNodeExpander (m : ℝ) (edgeExpansionRate n p m)} =
        (⋃ m ∈ Finset.Icc 1 (n / 2), badM m)ᶜ := by
    ext G
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_iUnion, exists_prop, badM, not_exists,
      not_and, not_lt, isNodeExpander_def]
    constructor
    · intro hG m hm I hIm
      exact hIm ▸ hG m hm I (by rw [hIm])
    · intro hG m hm I hI_le
      by_cases hI0 : I.card = 0
      · simp [hI0]
      · have hr_le_m : I.card ≤ m := by exact_mod_cast hI_le
        have hr_mem : I.card ∈ Finset.Icc 1 (n / 2) :=
          Finset.mem_Icc.mpr ⟨by omega, hr_le_m.trans (Finset.mem_Icc.mp hm).2⟩
        have hanti := edgeExpansionRate_anti n p (by omega : 1 ≤ I.card) hr_le_m
        exact (mul_le_mul_of_nonneg_right hanti (Nat.cast_nonneg _)).trans
          (hG I.card hr_mem I rfl)
  have hunion_meas : MeasurableSet (⋃ m ∈ Finset.Icc 1 (n / 2), badM m) :=
    (Set.toFinite _).measurableSet
  have hbad_each : ∀ m ∈ Finset.Icc 1 (n / 2), (G(V, p)).real (badM m) ≤ 1 / (n : ℝ) ^ (5 : ℕ) := by
    intro m hm
    by_cases hreg : (m : ℝ) * (p : ℝ) ≤ 1
    · exact bad_subset_size_prob_le_small hn2 hp hm hreg
    · exact bad_subset_size_prob_le_large hn2 hp hm (lt_of_not_ge hreg)
  have hunion_le : (G(V, p)).real (⋃ m ∈ Finset.Icc 1 (n / 2), badM m) ≤
      1 / (n : ℝ) ^ (4 : ℕ) := by
    calc (G(V, p)).real (⋃ m ∈ Finset.Icc 1 (n / 2), badM m)
        ≤ ∑ m ∈ Finset.Icc 1 (n / 2), (G(V, p)).real (badM m) :=
          measureReal_biUnion_finset_le _ _
      _ ≤ ∑ _m ∈ Finset.Icc 1 (n / 2), (1 / (n : ℝ) ^ (5 : ℕ)) := Finset.sum_le_sum hbad_each
      _ = ((Finset.Icc 1 (n / 2)).card : ℝ) * (1 / (n : ℝ) ^ (5 : ℕ)) := by simp
      _ ≤ (n : ℝ) * (1 / (n : ℝ) ^ (5 : ℕ)) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          rw [Nat.card_Icc]
          exact_mod_cast (show n / 2 + 1 - 1 ≤ n by omega)
      _ = 1 / (n : ℝ) ^ (4 : ℕ) := by
          have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          field_simp
  rw [hgood_eq, measureReal_compl hunion_meas, probReal_univ]
  linarith

/-- Per-scale node expansion of `G(V, p)`: for each `m ∈ Icc 1 (|V| / 2)`, `G(V, p)` is an
`(m, edgeExpansionRate |V| p m)`-expander with probability at least `1 - 1 / |V| ^ 4`. -/
theorem binomialRandom_real_isNodeExpander_ge {V : Type*} [Fintype V] {p : unitInterval}
    (hn2 : 2 ≤ Fintype.card V)
    (hp : 256 * Real.log (Fintype.card V : ℝ) / (Fintype.card V : ℝ) ≤ (p : ℝ))
    {m : ℕ} (hm : m ∈ Finset.Icc 1 (Fintype.card V / 2)) :
    IsExpanderWithProb G(V, p) (m : ℝ) (edgeExpansionRate (Fintype.card V) p m)
      (1 - 1 / (Fintype.card V : ℝ) ^ (4 : ℕ)) := by
  rw [isExpanderWithProb_def]
  exact (binomialRandom_real_forall_isNodeExpander_ge hn2 hp).trans
    (measureReal_mono fun G hG ↦ hG m hm)

/-- Stationary time-`t` node expansion of an edge-Markovian evolving graph started from
`G(V, edgeStationaryProb p q)`. -/
theorem edgeMarkovian_stationary_forall_isNodeExpander_ge {V : Type*} [Fintype V]
    {p q : unitInterval} (hn2 : 2 ≤ Fintype.card V)
    (hp : 256 * Real.log (Fintype.card V : ℝ) / (Fintype.card V : ℝ) ≤
      (edgeStationaryProb p q : ℝ))
    (t : ℕ) :
    1 - 1 / (Fintype.card V : ℝ) ^ (4 : ℕ) ≤
      (markovChainLaw G(V, edgeStationaryProb p q) (edgeMarkovianKernel V p q)).real
        {ω : ℕ → SimpleGraph V |
          ∀ m ∈ Finset.Icc 1 (Fintype.card V / 2),
            (ω t).IsNodeExpander (m : ℝ)
              (edgeExpansionRate (Fintype.card V) (edgeStationaryProb p q) m)} := by
  let E : Set (SimpleGraph V) :=
    {G | ∀ m ∈ Finset.Icc 1 (Fintype.card V / 2),
      G.IsNodeExpander (m : ℝ) (edgeExpansionRate (Fintype.card V) (edgeStationaryProb p q) m)}
  have hE : MeasurableSet E := (Set.toFinite E).measurableSet
  have heq : (markovChainLaw G(V, edgeStationaryProb p q) (edgeMarkovianKernel V p q)).real
      ((fun ω : ℕ → SimpleGraph V ↦ ω t) ⁻¹' E) =
      (G(V, edgeStationaryProb p q)).real E := by
    rw [Measure.real, ← Measure.map_apply (measurable_pi_apply t) hE,
      Measure.markovChainLaw_map_eval, (invariant_edgeMarkovianKernel V p q).pow_comp]
    rfl
  exact (binomialRandom_real_forall_isNodeExpander_ge hn2 hp).trans heq.symm.le

end TwoRegimeNodeExpansion

end SimpleGraph
