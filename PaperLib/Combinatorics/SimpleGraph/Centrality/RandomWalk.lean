module

public import PaperLib.Combinatorics.SimpleGraph.Centrality.Basic
public import PaperLib.Probability.CoveringHittingTimes.MeanHitting
public import PaperLib.Probability.RandomWalk.ElectricalNetwork.Basic

import PaperLib.Probability.CoveringHittingTimes.TailBounds
import TauCeti.Probability.MarkovChain.Reachability
import Mathlib.Tactic.Linarith

/-!
# Random-Walk Centrality Measures and Stability

This module defines random-walk closeness centrality (White–Smyth 2003) and random-walk
betweenness centrality (Newman 2005) on finite simple graphs via the canonical unit-conductance
simple random walk `SimpleGraph.randomWalkKernel`, proves finiteness of mean hitting times within
connected components, establishes nonnegativity and base-graph evaluations, and states the
random-walk betweenness asymptotic pairwise stability conjecture together with unconditional
stability of `⊥` and non-stability of `⊤` on `Fin 2`.

## Main declarations

* **Mean hitting-time finiteness**:
  `SimpleGraph.meanHittingTime_randomWalkKernel_ne_top_of_reachable`.
* **Random-walk closeness centrality**: `SimpleGraph.randomWalkClosenessCentrality`,
  `SimpleGraph.randomWalkClosenessCentrality_def`,
  `SimpleGraph.randomWalkClosenessCentrality_eq_of_measurableSpace`,
  `SimpleGraph.randomWalkClosenessCentrality_nonneg`,
  `SimpleGraph.randomWalkClosenessCentrality_bot`.
* **Random-walk betweenness centrality**: `SimpleGraph.randomWalkBetweennessCentrality`,
  `SimpleGraph.randomWalkBetweennessCentrality_def`,
  `SimpleGraph.randomWalkBetweennessCentrality_eq_of_measurableSpace`,
  `SimpleGraph.randomWalkBetweennessCentrality_nonneg`,
  `SimpleGraph.randomWalkBetweennessCentrality_bot`,
  `SimpleGraph.randomWalkBetweennessCentrality_eq_zero_of_card_le_two`.
* **Stability conjecture and sharpness**: `SimpleGraph.RandomWalkBetweennessStabilityConjecture`,
  `SimpleGraph.randomWalkBetweennessStabilityConjecture_def`,
  `SimpleGraph.randomWalkBetweennessStabilityConjecture_iff`,
  `SimpleGraph.isAsymptoticallyPairwiseStable_bot_randomWalkBetweenness`,
  `SimpleGraph.not_isAsymptoticallyPairwiseStable_top_randomWalkBetweenness_fin_two`.

## References

* M. O. Jackson and A. Wolinsky, *A strategic model of social and economic networks*, J. Econom.
  Theory 71 (1996), 44–74.
* S. White and P. Smyth, *Algorithms for estimating relative importance in networks*, Proc. 9th
  ACM SIGKDD (2003), 266–275.
* M. E. J. Newman, *A measure of betweenness centrality based on random walks*, Social Networks 27
  (2005), 39–54.

This formalization relies only on standard Lean axioms.
-/

public section

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal NNReal

namespace SimpleGraph

/-! ### 1. Random-Walk Mean Hitting Times and Centralities -/

section RandomWalkCentralities

private lemma measurableSpace_eq_top_of_finite {V : Type*} [Finite V] [m : MeasurableSpace V]
    [MeasurableSingletonClass V] : m = ⊤ := by
  refine le_antisymm le_top fun s _ ↦ ?_
  rw [← Set.biUnion_of_singleton s]
  exact Set.Finite.measurableSet_biUnion (Set.toFinite s) fun x _ ↦ measurableSet_singleton x

variable {V : Type*} [Fintype V]

private lemma reaches_randomWalkKernel_of_adj [MeasurableSpace V] [MeasurableSingletonClass V]
    {G : SimpleGraph V} {x y : V} (h : G.Adj x y) : G.randomWalkKernel.Reaches x y := by
  apply Kernel.reaches_of_pos
  have hdeg : 0 < vertexConductance G.unitConductance x := by
    have hle := le_vertexConductance G.unitConductance x y
    rw [unitConductance_of_adj h, NNReal.coe_one] at hle; linarith
  rw [randomWalkKernel_def, conductanceKernel_apply_singleton_of_pos hdeg,
    unitConductance_of_adj h, NNReal.coe_one, ENNReal.ofReal_pos]
  exact div_pos one_pos hdeg

private lemma reaches_randomWalkKernel_iff [MeasurableSpace V] [MeasurableSingletonClass V]
    {G : SimpleGraph V} {x y : V} : G.randomWalkKernel.Reaches x y ↔ G.Reachable x y := by
  constructor
  · intro hr; obtain ⟨n, hn⟩ := (Kernel.reaches_def x y).mp hr
    clear hr
    induction n generalizing x with
    | zero =>
      rw [pow_zero, Kernel.one_def, Kernel.id_apply,
        Measure.dirac_apply' _ (measurableSet_singleton y)] at hn
      by_contra hnr
      have hne : x ≠ y := fun hxy ↦ hnr (hxy ▸ Reachable.refl x)
      simp [hne] at hn
    | succ n ih =>
      rw [Nat.add_comm n 1, Kernel.pow_add_apply_eq_lintegral _ 1 n x (measurableSet_singleton y),
        pow_one] at hn
      by_contra hnr
      have hzero : ∫⁻ z, (G.randomWalkKernel ^ n) z {y} ∂G.randomWalkKernel x = 0 := by
        by_cases hdeg0 : vertexConductance G.unitConductance x = 0
        · have hdir : G.randomWalkKernel x = Measure.dirac x := by
            rw [randomWalkKernel_def, conductanceKernel_apply_of_eq_zero hdeg0]
          rw [hdir, lintegral_dirac' _
            ((G.randomWalkKernel ^ n).measurable_coe (measurableSet_singleton y))]
          by_contra hpos; exact hnr (ih (pos_iff_ne_zero.mpr hpos))
        · have hdeg_pos : 0 < vertexConductance G.unitConductance x :=
            (vertexConductance_nonneg _ _).lt_of_ne' hdeg0
          rw [lintegral_fintype]
          refine Finset.sum_eq_zero fun z _ ↦ ?_
          by_cases hadj : G.Adj x z
          · have hz0 : (G.randomWalkKernel ^ n) z {y} = 0 := by
              by_contra hne; exact hnr (hadj.reachable.trans (ih (pos_iff_ne_zero.mpr hne)))
            rw [hz0, zero_mul]
          · rw [randomWalkKernel_def, conductanceKernel_apply_singleton_of_pos hdeg_pos,
              unitConductance_of_not_adj hadj, NNReal.coe_zero, zero_div, ENNReal.ofReal_zero,
              mul_zero]
      rw [hzero] at hn; exact lt_irrefl 0 hn
  · rintro ⟨w⟩
    induction w with
    | nil => exact Kernel.Reaches.refl _
    | cons hadj _ ih => exact (reaches_randomWalkKernel_of_adj hadj).trans ih

/-- **Finiteness of random-walk mean hitting times within connected components**: on any finite
simple graph `G`, if `j` can reach `i`, then `G.randomWalkKernel.meanHittingTime j i ≠ ⊤`. -/
theorem meanHittingTime_randomWalkKernel_ne_top_of_reachable [MeasurableSpace V]
    [MeasurableSingletonClass V] {G : SimpleGraph V} {j i : V} (hji : G.Reachable j i) :
    G.randomWalkKernel.meanHittingTime j i ≠ ⊤ := by
  classical
  let A : Set V := {x : V | ¬ G.Reachable x i} ∪ {i}
  have hA : MeasurableSet A := (measurableSpace_eq_top_of_finite (V := V)) ▸ trivial
  have hreach : ∀ x : V, ∃ n : ℕ, 0 < (G.randomWalkKernel ^ n) x A := fun x ↦ by
    by_cases hxi : G.Reachable x i
    · obtain ⟨n, hn⟩ := (Kernel.reaches_def x i).mp (reaches_randomWalkKernel_iff.mpr hxi)
      exact ⟨n, hn.trans_le (measure_mono Set.subset_union_right)⟩
    · refine ⟨0, ?_⟩
      rw [pow_zero, Kernel.one_def, Kernel.id_apply, Measure.dirac_apply' _ hA,
        Set.indicator_of_mem (Or.inl hxi)]
      exact zero_lt_one
  have hfinA := G.randomWalkKernel.meanSetHittingTime_ne_top_of_finite hA hreach j
  suffices heq : G.randomWalkKernel.meanHittingTime j i =
      G.randomWalkKernel.meanSetHittingTime A j by rwa [heq]
  rw [Kernel.meanHittingTime_def, Kernel.meanSetHittingTime_def, Kernel.meanSetHittingTime_def]
  refine lintegral_congr_ae ?_
  filter_upwards [G.randomWalkKernel.ae_eval_zero_eq_self j,
    G.randomWalkKernel.ae_forall_reaches (Measure.dirac j)] with ω h0 hrec
  have hω : ∀ k : ℕ, G.Reachable (ω k) i := fun k ↦
    (reaches_randomWalkKernel_iff.mp (h0 ▸ hrec 0 k (Nat.zero_le k))).symm.trans hji
  simp only [hittingAfter]
  have hiff : ∀ k : ℕ, (0 ≤ k ∧ ω k ∈ ({i} : Set V)) ↔ (0 ≤ k ∧ ω k ∈ A) := fun k ↦ by
    simp [A, hω k]
  simp_rw [hiff]

/-- **Random-walk closeness centrality** (White–Smyth 2003): reciprocal of the sum of expected
first-hitting times `E_j[τ_i]` over all vertices `j` in the connected component of `i`
(`0` if `i` is isolated). -/
noncomputable def randomWalkClosenessCentrality (G : SimpleGraph V) (i : V) : ℝ :=
  let _ : MeasurableSpace V := ⊤
  have _ : MeasurableSingletonClass V := ⟨fun _ ↦ trivial⟩
  (∑ j : V, @ite ℝ (G.Reachable j i) (Classical.propDecidable _)
    (G.randomWalkKernel.meanHittingTime j i).toReal 0)⁻¹

/-- Definitional expansion of `SimpleGraph.randomWalkClosenessCentrality`. -/
theorem randomWalkClosenessCentrality_def (G : SimpleGraph V) (i : V) :
    G.randomWalkClosenessCentrality i =
      let _ : MeasurableSpace V := ⊤
      have _ : MeasurableSingletonClass V := ⟨fun _ ↦ trivial⟩
      (∑ j : V, @ite ℝ (G.Reachable j i) (Classical.propDecidable _)
        (G.randomWalkKernel.meanHittingTime j i).toReal 0)⁻¹ := by
  rfl

/-- Evaluation of `SimpleGraph.randomWalkClosenessCentrality` with respect to any discrete
`[MeasurableSpace V] [MeasurableSingletonClass V]`. -/
theorem randomWalkClosenessCentrality_eq_of_measurableSpace [m : MeasurableSpace V]
    [MeasurableSingletonClass V] (G : SimpleGraph V) (i : V) :
    G.randomWalkClosenessCentrality i =
      (∑ j : V, @ite ℝ (G.Reachable j i) (Classical.propDecidable _)
        (G.randomWalkKernel.meanHittingTime j i).toReal 0)⁻¹ := by
  have hm : m = ⊤ := measurableSpace_eq_top_of_finite
  subst hm; rw [randomWalkClosenessCentrality_def]

/-- Random-walk closeness centrality is nonnegative. -/
theorem randomWalkClosenessCentrality_nonneg (G : SimpleGraph V) (i : V) :
    0 ≤ G.randomWalkClosenessCentrality i := by
  classical
  rw [randomWalkClosenessCentrality_def]
  refine inv_nonneg.mpr (Finset.sum_nonneg fun j _ ↦ ?_)
  split_ifs
  · exact ENNReal.toReal_nonneg
  · exact le_rfl

/-- Random-walk closeness centrality on `⊥` is `0`. -/
@[simp, grind =]
theorem randomWalkClosenessCentrality_bot (i : V) :
    (⊥ : SimpleGraph V).randomWalkClosenessCentrality i = 0 := by
  classical
  let _ : MeasurableSpace V := ⊤
  have _ : MeasurableSingletonClass V := ⟨fun _ ↦ trivial⟩
  rw [randomWalkClosenessCentrality_eq_of_measurableSpace]
  have hsum : ∑ j : V, (@ite ℝ ((⊥ : SimpleGraph V).Reachable j i) (Classical.propDecidable _)
      ((⊥ : SimpleGraph V).randomWalkKernel.meanHittingTime j i).toReal 0) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by
      split_ifs with hr
      · cases reachable_bot.mp hr; simp [Kernel.meanHittingTime_self]
      · rfl
  rw [hsum, inv_zero]

/-- **Random-walk betweenness centrality** (Newman 2005; hitting-before formulation): sum over
ordered pairs `(j, k)` of distinct vertices distinct from `i` in the same connected component of
the probability that the simple random walk started at `j` hits `i` strictly before `k`. -/
noncomputable def randomWalkBetweennessCentrality (G : SimpleGraph V) (i : V) : ℝ :=
  let _ : MeasurableSpace V := ⊤
  have _ : MeasurableSingletonClass V := ⟨fun _ ↦ trivial⟩
  ∑ j : V, ∑ k : V,
    @ite ℝ (j ≠ i ∧ k ≠ i ∧ j ≠ k ∧ G.Reachable j k) (Classical.propDecidable _)
      ((markovChainLaw (Measure.dirac j) G.randomWalkKernel).real
        {ω | hittingAfter (fun n ω ↦ ω n) {i} 0 ω < hittingAfter (fun n ω ↦ ω n) {k} 0 ω})
      0

/-- Definitional expansion of `SimpleGraph.randomWalkBetweennessCentrality`. -/
theorem randomWalkBetweennessCentrality_def (G : SimpleGraph V) (i : V) :
    G.randomWalkBetweennessCentrality i =
      let _ : MeasurableSpace V := ⊤
      have _ : MeasurableSingletonClass V := ⟨fun _ ↦ trivial⟩
      ∑ j : V, ∑ k : V,
        @ite ℝ (j ≠ i ∧ k ≠ i ∧ j ≠ k ∧ G.Reachable j k) (Classical.propDecidable _)
          ((markovChainLaw (Measure.dirac j) G.randomWalkKernel).real
            {ω | hittingAfter (fun n ω ↦ ω n) {i} 0 ω <
              hittingAfter (fun n ω ↦ ω n) {k} 0 ω})
          0 := by
  rfl

/-- Evaluation of `SimpleGraph.randomWalkBetweennessCentrality` with respect to any discrete
`[MeasurableSpace V] [MeasurableSingletonClass V]`. -/
theorem randomWalkBetweennessCentrality_eq_of_measurableSpace [m : MeasurableSpace V]
    [MeasurableSingletonClass V] (G : SimpleGraph V) (i : V) :
    G.randomWalkBetweennessCentrality i =
      ∑ j : V, ∑ k : V,
        @ite ℝ (j ≠ i ∧ k ≠ i ∧ j ≠ k ∧ G.Reachable j k) (Classical.propDecidable _)
          ((markovChainLaw (Measure.dirac j) G.randomWalkKernel).real
            {ω | hittingAfter (fun n ω ↦ ω n) {i} 0 ω <
              hittingAfter (fun n ω ↦ ω n) {k} 0 ω})
          0 := by
  have hm : m = ⊤ := measurableSpace_eq_top_of_finite
  subst hm; rw [randomWalkBetweennessCentrality_def]

/-- Random-walk betweenness centrality is nonnegative. -/
theorem randomWalkBetweennessCentrality_nonneg (G : SimpleGraph V) (i : V) :
    0 ≤ G.randomWalkBetweennessCentrality i := by
  classical
  rw [randomWalkBetweennessCentrality_def]
  refine Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun k _ ↦ ?_
  split_ifs
  · exact MeasureTheory.measureReal_nonneg
  · exact le_rfl

/-- Random-walk betweenness centrality on `⊥` is `0`. -/
@[simp, grind =]
theorem randomWalkBetweennessCentrality_bot (i : V) :
    (⊥ : SimpleGraph V).randomWalkBetweennessCentrality i = 0 := by
  classical
  rw [randomWalkBetweennessCentrality_def]
  refine Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ ?_
  split_ifs with h <;> [exact absurd (reachable_bot.mp h.2.2.2) h.2.2.1; rfl]

/-- On any graph with `|V| ≤ 2`, random-walk betweenness centrality vanishes identically because
no triple of pairwise distinct vertices exists. -/
theorem randomWalkBetweennessCentrality_eq_zero_of_card_le_two (hcard : Fintype.card V ≤ 2)
    (G : SimpleGraph V) (i : V) : G.randomWalkBetweennessCentrality i = 0 := by
  classical
  rw [randomWalkBetweennessCentrality_def]
  refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun k _ ↦ ?_
  split_ifs with h
  · obtain ⟨hji, hki, hjk, -⟩ := h
    have h3 : 3 ≤ ({i, j, k} : Finset V).card := by
      rw [Finset.card_insert_of_notMem (by simp [hji.symm, hki.symm]),
        Finset.card_insert_of_notMem (by simp [hjk]), Finset.card_singleton]
    have hle := Finset.card_le_univ ({i, j, k} : Finset V); omega
  · rfl

end RandomWalkCentralities

/-! ### 2. Random-Walk Betweenness Stability Conjecture and Sharpness -/

section StabilityConjectureAndSharpness

/-- **Random-walk betweenness stability conjecture**: for every `n ≥ 3`, the asymptotically
pairwise stable networks under random-walk betweenness centrality are precisely the empty graph
`⊥` and the complete graph `⊤`. -/
def RandomWalkBetweennessStabilityConjecture : Prop :=
  ∀ (n : ℕ), 3 ≤ n → ∀ (G : SimpleGraph (Fin n)),
    G.IsAsymptoticallyPairwiseStable (fun i H ↦ H.randomWalkBetweennessCentrality i) ↔
      G = ⊥ ∨ G = ⊤

/-- Definitional expansion of `SimpleGraph.RandomWalkBetweennessStabilityConjecture`. -/
theorem randomWalkBetweennessStabilityConjecture_def :
    RandomWalkBetweennessStabilityConjecture =
      (∀ (n : ℕ), 3 ≤ n → ∀ (G : SimpleGraph (Fin n)),
        G.IsAsymptoticallyPairwiseStable (fun i H ↦ H.randomWalkBetweennessCentrality i) ↔
          G = ⊥ ∨ G = ⊤) := by rfl

/-- Logical characterization of `SimpleGraph.RandomWalkBetweennessStabilityConjecture`. -/
@[simp, grind =]
theorem randomWalkBetweennessStabilityConjecture_iff :
    RandomWalkBetweennessStabilityConjecture ↔
      ∀ (n : ℕ), 3 ≤ n → ∀ (G : SimpleGraph (Fin n)),
        G.IsAsymptoticallyPairwiseStable (fun i H ↦ H.randomWalkBetweennessCentrality i) ↔
          G = ⊥ ∨ G = ⊤ := by
  rw [randomWalkBetweennessStabilityConjecture_def]

private lemma bot_insertEdge_adj_iff {V : Type*} {i j u v : V} (hij : i ≠ j) :
    ((⊥ : SimpleGraph V).insertEdge i j).Adj u v ↔ (u = i ∧ v = j) ∨ (u = j ∧ v = i) := by
  simp only [insertEdge_adj, bot_adj, false_or, Sym2.eq_iff]
  refine ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨?_, h⟩⟩
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact hij; exact hij.symm]

private lemma reachable_bot_insertEdge_mem {V : Type*} {i j u v : V} (hij : i ≠ j)
    (hr : ((⊥ : SimpleGraph V).insertEdge i j).Reachable u v) (hu : u = i ∨ u = j) :
    v = i ∨ v = j := by
  obtain ⟨w⟩ := hr
  induction w with
  | nil => exact hu
  | @cons a b _ hab _ ih =>
    rcases (bot_insertEdge_adj_iff hij).mp hab with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact ih (Or.inr rfl)
    · exact ih (Or.inl rfl)

/-- On every finite vertex type `V`, the empty graph `⊥` is asymptotically pairwise stable under
random-walk betweenness centrality (adding a single edge produces a component of size `2`, so no
distinct third vertex lies in that component). -/
theorem isAsymptoticallyPairwiseStable_bot_randomWalkBetweenness {V : Type*} [Fintype V] :
    (⊥ : SimpleGraph V).IsAsymptoticallyPairwiseStable
      (fun i H ↦ H.randomWalkBetweennessCentrality i) := by
  classical
  rw [isAsymptoticallyPairwiseStable_bot_iff]; intro i j hij
  left; rw [randomWalkBetweennessCentrality_bot]
  have hzero : ((⊥ : SimpleGraph V).insertEdge i j).randomWalkBetweennessCentrality i = 0 := by
    rw [randomWalkBetweennessCentrality_def]
    refine Finset.sum_eq_zero fun u _ ↦ Finset.sum_eq_zero fun v _ ↦ ?_
    split_ifs with h
    · obtain ⟨hui, hvi, huv, ⟨w⟩⟩ := h
      cases w with
      | nil => exact absurd rfl huv
      | @cons _ b _ hadj w' =>
        rcases (bot_insertEdge_adj_iff hij).mp hadj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact absurd rfl hui
        · rcases reachable_bot_insertEdge_mem hij ⟨w'⟩ (Or.inl rfl) with rfl | rfl
          · exact absurd rfl hvi
          · exact absurd rfl huv
    · rfl
  exact hzero.le

/-- **Sharpness of `3 ≤ n` in `RandomWalkBetweennessStabilityConjecture`**: on `Fin 2`, `⊤` is
NOT asymptotically pairwise stable under random-walk betweenness centrality (because the measure
vanishes identically on `Fin 2`). -/
theorem not_isAsymptoticallyPairwiseStable_top_randomWalkBetweenness_fin_two :
    ¬ (⊤ : SimpleGraph (Fin 2)).IsAsymptoticallyPairwiseStable
      (fun i H ↦ H.randomWalkBetweennessCentrality i) := by
  rw [isAsymptoticallyPairwiseStable_top_iff]; push Not
  refine ⟨0, 1, by decide, fun hlt ↦ ?_⟩
  rw [randomWalkBetweennessCentrality_eq_zero_of_card_le_two (by simp),
    randomWalkBetweennessCentrality_eq_zero_of_card_le_two (by simp)] at hlt
  exact absurd hlt (lt_irrefl 0)

end StabilityConjectureAndSharpness

end SimpleGraph

end
