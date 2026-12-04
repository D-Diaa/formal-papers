/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.Polytope.ContainersGTheoremCore.RandomTuran
public import Mathlib.Probability.Combinatorics.BinomialRandomGraph.Defs

import TauCeti.Combinatorics.SimpleGraph.Measurable

/-!
# Bridging Bernoulli Edge Sampling to `G(n, p)` for Supersaturated Random Turán

Bridges the finite-set Bernoulli edge-sampling model (`Finset.bernoulliWeight`,
`SimpleGraph.edgeSampleGraph`) of `RandomTuran.lean` to Mathlib's binomial random graph measure
`SimpleGraph.binomialRandom` (`G(V, p)`), establishing the full Conlon–Gowers–Schacht
supersaturated random Turán theorem for `G(Fin n, p n)` strictly under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `SimpleGraph.edgeFinset_edgeSampleGraph`, `SimpleGraph.edgeSampleGraph_edgeFinset`,
  `SimpleGraph.edgeSampleGraph_bijective_powerset`: bijection between subsets of
  `(⊤ : SimpleGraph V).edgeFinset` and `SimpleGraph V`.
- `SimpleGraph.binomialRandom_real_eq_sum_bernoulliWeight`: exact event-probability identity
  equating `(G(V, p)).real S` with the filtered `Finset.bernoulliWeight` sum over
  `(⊤ : SimpleGraph V).edgeFinset.powerset`.
- `SimpleGraph.tendsto_binomialRandom_supersaturated_random_turan`: unconditional proof of the
  Conlon–Gowers–Schacht supersaturated random Turán theorem for `G(Fin n, p n)` under standard
  Lean axioms.
- `SimpleGraph.binomialRandom_real_top_fin_three`,
  `SimpleGraph.exists_nontrivial_binomialRandom_bernoulliWeight_witness`: non-degenerate `K_3`
  witnesses computed via `binomialRandom_real_eq_sum_bernoulliWeight`.
-/

open Finset MeasureTheory ProbabilityTheory unitInterval
open scoped BigOperators ENNReal ProbabilityTheory

namespace PaperLib.SimpleGraph
open PaperLib _root_.SimpleGraph

public section

/-! ### 1. Bijection Between Edge Subsets of `K_V` and Simple Graphs -/

section EdgeSampleBijection

/-- For any edge subset `A ⊆ (⊤ : SimpleGraph V).edgeFinset`, the edge finset of
`edgeSampleGraph A` recovers `A`. -/
theorem edgeFinset_edgeSampleGraph {V : Type*} [Fintype V] [DecidableEq V]
    {A : Finset (Sym2 V)} (hA : A ⊆ (⊤ : SimpleGraph V).edgeFinset) :
    (edgeSampleGraph A).edgeFinset = A := by
  ext e
  rw [mem_edgeFinset]
  induction e using Sym2.ind with | _ u v =>
  rw [mem_edgeSet, edgeSampleGraph_adj]
  refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, ?_⟩⟩
  have htop := hA h
  rwa [mem_edgeFinset, mem_edgeSet, top_adj] at htop

/-- Constructing `edgeSampleGraph` from the edge finset of a simple graph `G` recovers `G`. -/
@[simp]
theorem edgeSampleGraph_edgeFinset {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    edgeSampleGraph G.edgeFinset = G := by
  ext u v
  rw [edgeSampleGraph_adj, mem_edgeFinset, mem_edgeSet]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, G.ne_of_adj h⟩⟩

/-- On any finite vertex type `V`, `edgeSampleGraph` gives a bijection between
`(⊤ : SimpleGraph V).edgeFinset.powerset` and `SimpleGraph V`. -/
theorem edgeSampleGraph_bijective_powerset (V : Type*) [Fintype V] [DecidableEq V] :
    Function.Bijective
      (fun A : ↥(⊤ : SimpleGraph V).edgeFinset.powerset ↦ edgeSampleGraph A.1) := by
  constructor
  · intro A₁ A₂ hEq
    dsimp only at hEq
    apply Subtype.ext
    have h1 := edgeFinset_edgeSampleGraph (Finset.mem_powerset.mp A₁.2)
    have h2 := edgeFinset_edgeSampleGraph (Finset.mem_powerset.mp A₂.2)
    rw [← h1, ← h2]
    ext e
    simp only [mem_edgeFinset, hEq]
  · intro G
    classical
    refine ⟨⟨G.edgeFinset, Finset.mem_powerset.mpr ?_⟩, edgeSampleGraph_edgeFinset G⟩
    intro e he
    rw [mem_edgeFinset] at he ⊢
    exact edgeSet_mono le_top he

end EdgeSampleBijection

/-! ### 2. Exact Measure Bridge Between `G(V, p)` and `Finset.bernoulliWeight` -/

section MeasureBridge

private lemma card_edgeFinset_top (V : Type*) [Fintype V] [DecidableEq V] :
    #(⊤ : SimpleGraph V).edgeFinset = (Fintype.card V).choose 2 := by
  rw [← Set.ncard_coe_finset, coe_edgeFinset, edgeSet_top, ← Nat.card_coe_set_eq,
    Nat.card_eq_fintype_card, Sym2.card_diagSet_compl]

private lemma binomialRandom_real_singleton_edgeSampleGraph {V : Type*} [Fintype V] [DecidableEq V]
    (p : unitInterval) {A : Finset (Sym2 V)} (hA : A ⊆ (⊤ : SimpleGraph V).edgeFinset) :
    (G(V, p)).real {edgeSampleGraph A} =
      Finset.bernoulliWeight (p : ℝ) (⊤ : SimpleGraph V).edgeFinset A := by
  have hsing : (G(V, p)).real {edgeSampleGraph A} =
      (p : ℝ) ^ (edgeSampleGraph A).edgeSet.ncard *
        (1 - (p : ℝ)) ^ ((Fintype.card V).choose 2 - (edgeSampleGraph A).edgeSet.ncard) := by
    simp [measureReal_def, Nat.card_eq_fintype_card]
  rw [hsing, Finset.bernoulliWeight_def, ← (edgeSampleGraph A).coe_edgeFinset,
    Set.ncard_coe_finset, edgeFinset_edgeSampleGraph hA, Finset.card_sdiff_of_subset hA,
    card_edgeFinset_top]

/-- Exact identity expressing any event probability `(G(V, p)).real S` on a finite vertex type `V`
as the sum of `Finset.bernoulliWeight (p : ℝ) (⊤ : SimpleGraph V).edgeFinset A` over edge subsets
`A ⊆ (⊤ : SimpleGraph V).edgeFinset` satisfying `edgeSampleGraph A ∈ S`. -/
theorem binomialRandom_real_eq_sum_bernoulliWeight {V : Type*} [Fintype V] [DecidableEq V]
    (p : unitInterval) (S : Set (SimpleGraph V)) :
    (G(V, p)).real S =
      ∑ A ∈ @Finset.filter _ (fun A ↦ edgeSampleGraph A ∈ S) (Classical.decPred _)
          (⊤ : SimpleGraph V).edgeFinset.powerset,
        Finset.bernoulliWeight (p : ℝ) (⊤ : SimpleGraph V).edgeFinset A := by
  have hfin : S.Finite := Set.toFinite S
  have hS_eq : S = (hfin.toFinset : Set (SimpleGraph V)) := (Set.Finite.coe_toFinset hfin).symm
  have hreal_sum : (G(V, p)).real S = ∑ G ∈ hfin.toFinset, (G(V, p)).real {G} := by
    rw [measureReal_def]
    conv_lhs => rw [hS_eq]
    rw [← MeasureTheory.sum_measure_singleton, ENNReal.toReal_sum fun _ _ ↦ measure_ne_top _ _]
    rfl
  rw [hreal_sum]
  symm
  refine Finset.sum_bij (fun A _ ↦ edgeSampleGraph A) ?_ ?_ ?_ ?_
  · intro A hA
    exact (Set.Finite.mem_toFinset hfin).mpr
      ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hA).2
  · intro A₁ hA₁ A₂ hA₂ hEq
    have h1 := edgeFinset_edgeSampleGraph
      (Finset.mem_powerset.mp ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hA₁).1)
    have h2 := edgeFinset_edgeSampleGraph
      (Finset.mem_powerset.mp ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hA₂).1)
    rw [← h1, ← h2]
    ext e
    simp only [mem_edgeFinset, hEq]
  · intro G hG
    have hGS : G ∈ S := (Set.Finite.mem_toFinset hfin).mp hG
    obtain ⟨⟨A, hApow⟩, hAG⟩ := (edgeSampleGraph_bijective_powerset V).2 G
    dsimp only at hAG
    exact ⟨A, (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr ⟨hApow, hAG.symm ▸ hGS⟩, hAG⟩
  · intro A hA
    exact (binomialRandom_real_singleton_edgeSampleGraph p
      (Finset.mem_powerset.mp ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hA).1)).symm

end MeasureBridge

/-! ### 3. Supersaturated Random Turán Theorem for `G(Fin n, p n)` -/

section BinomialSupersaturatedRandomTuran

/-- **Conlon–Gowers–Schacht Supersaturated Random Turán Theorem in `G(n, p)`**: proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
For every simple graph `L` on a finite vertex type `W` with nonempty edge set and every `0 < ε`,
there exists `0 < δ` such that for any edge-probability sequence `p : ℕ → unitInterval` above the
`2`-density threshold `(p n : ℝ) * (n : ℝ) ^ (1 / L.twoDensity) → +∞`, with probability tending
to `1` in `G(Fin n, p n)`, every subgraph `G' ≤ G` having at least
`(1 - 1 / ((L.chromaticNumber.toNat : ℝ) - 1) + ε) * (p n : ℝ) * (n.choose 2 : ℝ)` edges contains
at least `δ * (n : ℝ) ^ Nat.card W * (p n : ℝ) ^ L.edgeSet.ncard` unlabelled copies of `L`. -/
theorem tendsto_binomialRandom_supersaturated_random_turan {W : Type*} [Finite W]
    {L : SimpleGraph W} (hL : L.edgeSet.Nonempty) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ p : ℕ → unitInterval,
        Filter.Tendsto (fun n : ℕ ↦ (p n : ℝ) * (n : ℝ) ^ (1 / L.twoDensity))
          Filter.atTop Filter.atTop →
        Filter.Tendsto
          (fun n : ℕ ↦
            (G(Fin n, p n)).real
              {G : SimpleGraph (Fin n) |
                ∀ G' : SimpleGraph (Fin n), G' ≤ G →
                  (1 - 1 / ((L.chromaticNumber.toNat : ℝ) - 1) + ε) *
                      (p n : ℝ) * (n.choose 2 : ℝ) ≤ (G'.edgeSet.ncard : ℝ) →
                  δ * (n : ℝ) ^ Nat.card W * (p n : ℝ) ^ L.edgeSet.ncard ≤
                    (G'.copyCount L : ℝ)})
          Filter.atTop (nhds 1) := by
  obtain ⟨δ, hδ, hmain⟩ := tendsto_bernoulliWeight_supersaturated_random_turan hL hε
  refine ⟨δ, hδ, fun p hp_thr ↦ ?_⟩
  have hzero := hmain (fun n ↦ (p n : ℝ)) (fun n ↦ ⟨(p n).2.1, (p n).2.2⟩) hp_thr
  let S : ∀ n : ℕ, Set (SimpleGraph (Fin n)) := fun n ↦
    {G : SimpleGraph (Fin n) |
      ∀ G' : SimpleGraph (Fin n), G' ≤ G →
        (1 - 1 / ((L.chromaticNumber.toNat : ℝ) - 1) + ε) *
            (p n : ℝ) * (n.choose 2 : ℝ) ≤ (G'.edgeSet.ncard : ℝ) →
        δ * (n : ℝ) ^ Nat.card W * (p n : ℝ) ^ L.edgeSet.ncard ≤
          (G'.copyCount L : ℝ)}
  have hcompl_eq : ∀ n : ℕ,
      (G(Fin n, p n)).real (S n)ᶜ =
        ∑ A ∈ @Finset.filter _
            (fun A ↦ ∃ G' : SimpleGraph (Fin n), G' ≤ edgeSampleGraph A ∧
              (1 - 1 / ((L.chromaticNumber.toNat : ℝ) - 1) + ε) *
                (p n : ℝ) * (n.choose 2 : ℝ) ≤ (G'.edgeSet.ncard : ℝ) ∧
              (G'.copyCount L : ℝ) <
                δ * (n : ℝ) ^ Nat.card W * (p n : ℝ) ^ L.edgeSet.ncard)
            (Classical.decPred _) (⊤ : SimpleGraph (Fin n)).edgeFinset.powerset,
          Finset.bernoulliWeight (p n : ℝ) (⊤ : SimpleGraph (Fin n)).edgeFinset A := by
    intro n
    rw [binomialRandom_real_eq_sum_bernoulliWeight (p n) (S n)ᶜ]
    congr 1
    ext A
    simp only [Finset.mem_filter, Set.mem_compl_iff, Set.mem_ofPred_eq, S]
    push Not
    rfl
  have heq : (fun n : ℕ ↦ (G(Fin n, p n)).real (S n)) =
      fun n : ℕ ↦ 1 - (G(Fin n, p n)).real (S n)ᶜ := by
    ext n
    rw [probReal_compl_eq_one_sub (Set.toFinite (S n)).measurableSet]
    ring
  rw [show (fun n : ℕ ↦ (G(Fin n, p n)).real (S n)) =
      fun n : ℕ ↦ 1 - (G(Fin n, p n)).real (S n)ᶜ from heq]
  simp_rw [hcompl_eq]
  simpa using tendsto_const_nhds.sub hzero

end BinomialSupersaturatedRandomTuran

/-! ### 4. Concrete Non-Degenerate `K_3` Witnesses -/

section Witnesses

/-- Computing `(G(Fin 3, p)).real {G | (⊤ : SimpleGraph (Fin 3)) ≤ G} = (p : ℝ) ^ 3` directly via
`binomialRandom_real_eq_sum_bernoulliWeight`. -/
theorem binomialRandom_real_top_fin_three (p : unitInterval) :
    (G(Fin 3, p)).real {G : SimpleGraph (Fin 3) | (⊤ : SimpleGraph (Fin 3)) ≤ G} =
      (p : ℝ) ^ 3 := by
  rw [binomialRandom_real_eq_sum_bernoulliWeight]
  have hfilt :
      @Finset.filter _ (fun A ↦ edgeSampleGraph A ∈
          {G : SimpleGraph (Fin 3) | (⊤ : SimpleGraph (Fin 3)) ≤ G})
        (Classical.decPred _) (⊤ : SimpleGraph (Fin 3)).edgeFinset.powerset =
      {(⊤ : SimpleGraph (Fin 3)).edgeFinset} := by
    ext A
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_singleton, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hsub, htop⟩
      have htop' : (⊤ : SimpleGraph (Fin 3)).edgeFinset ⊆ (edgeSampleGraph A).edgeFinset := by
        intro e he
        rw [mem_edgeFinset] at he ⊢
        exact edgeSet_mono htop he
      rw [edgeFinset_edgeSampleGraph hsub] at htop'
      exact Finset.Subset.antisymm hsub htop'
    · rintro rfl
      refine ⟨Finset.Subset.rfl, ?_⟩
      rw [edgeSampleGraph_edgeFinset]
  rw [hfilt, Finset.sum_singleton, Finset.bernoulliWeight_self, card_edgeFinset_top,
    Fintype.card_fin]
  norm_num

/-- Non-degenerate numerical witness on `Fin 3` (`K_3`) at `p = 1/2`: the complete-graph event has
probability `1/8`, its complement has probability `7/8`, and `1/8 < 7/8`. -/
private theorem exists_nontrivial_binomialRandom_bernoulliWeight_witness :
    ∃ p : unitInterval,
      (p : ℝ) = 1 / 2 ∧
      (G(Fin 3, p)).real {G : SimpleGraph (Fin 3) | (⊤ : SimpleGraph (Fin 3)) ≤ G} = 1 / 8 ∧
      (G(Fin 3, p)).real {G : SimpleGraph (Fin 3) | (⊤ : SimpleGraph (Fin 3)) ≤ G}ᶜ = 7 / 8 ∧
      (G(Fin 3, p)).real {G : SimpleGraph (Fin 3) | (⊤ : SimpleGraph (Fin 3)) ≤ G} <
        (G(Fin 3, p)).real {G : SimpleGraph (Fin 3) | (⊤ : SimpleGraph (Fin 3)) ≤ G}ᶜ := by
  let p : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  have hp_val : (p : ℝ) = 1 / 2 := rfl
  have htop : (G(Fin 3, p)).real {G : SimpleGraph (Fin 3) | (⊤ : SimpleGraph (Fin 3)) ≤ G} =
      1 / 8 := by
    rw [binomialRandom_real_top_fin_three, hp_val]
    norm_num
  have hcompl : (G(Fin 3, p)).real {G : SimpleGraph (Fin 3) | (⊤ : SimpleGraph (Fin 3)) ≤ G}ᶜ =
      7 / 8 := by
    rw [probReal_compl_eq_one_sub (Set.toFinite _).measurableSet, htop]
    norm_num
  exact ⟨p, hp_val, htop, hcompl, by linarith⟩

end Witnesses

end

end PaperLib.SimpleGraph
