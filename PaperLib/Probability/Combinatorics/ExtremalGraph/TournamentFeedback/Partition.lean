/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Probability.Independence.Basic
public import PaperLib.Combinatorics.Digraph.FeedbackArcSet
public import PaperLib.Probability.Combinatorics.ExtremalGraph.Tournament

import Mathlib.Algebra.Order.Chebyshev
import PaperLib.Probability.Concentration.Hoeffding

/-!
# Pair-Indicator Concentration and Hierarchical Base-`r` Partitioning for Random Tournaments

This module develops (under standard Lean axioms) the two structural components of W. Fernandez de
la Vega's hierarchical bucketing method for forward arcs in random tournaments under
`Digraph.uniformTournamentMeasure`:

1. **Pair-indicator independence and Hoeffding concentration**:
   arc indicators `PaperLib.Digraph.arcIndicator` on pairwise edge-distinct vertex pairs are
   `[0, 1]`-valued, have expectation `1 / 2`, are mutually independent under
   `Digraph.uniformTournamentMeasure`, and satisfy Hoeffding's upper-tail inequality.
2. **Hierarchical base-`r` quantile partitioning**:
   quantile bucketing `PaperLib.Digraph.quantileBucket`, between-block pair sets
   `PaperLib.Digraph.betweenBlockPairs`, and residual within-block pair sets
   `PaperLib.Digraph.residualPairs` partition the forward pairs of any vertex ordering on a finite
   vertex type into `L` edge-disjoint levels plus a small residual block with explicit cardinality
   bounds.

## Main definitions

- `PaperLib.Digraph.arcIndicator`
- `PaperLib.Digraph.quantileBucket`
- `PaperLib.Digraph.betweenBlockPairs`
- `PaperLib.Digraph.residualPairs`

## Main results

- `PaperLib.Digraph.integral_arcIndicator_uniformTournamentMeasure`,
  `PaperLib.Digraph.iIndepFun_arcIndicator_uniformTournamentMeasure`,
  `PaperLib.Digraph.uniformTournamentMeasure_real_sum_arcIndicator_ge_le`,
  `PaperLib.Digraph.uniformTournamentMeasure_real_ncard_arcSet_inter_ge_le`:
  expectation, mutual independence, and Hoeffding upper tails for distinct-pair arc indicators.
- `PaperLib.Digraph.quantileBucket_lt`, `PaperLib.Digraph.quantileBucket_mono`,
  `PaperLib.Digraph.ncard_quantileBucket_eq_le`,
  `PaperLib.Digraph.quantileBucket_pow_div_pow`:
  range, monotonicity, fiber size, and base-`r` coarsening laws for quantile bucketing.
- `PaperLib.Digraph.forwardArcCount_eq_sum_betweenBlockPairs_add_residualPairs`,
  `PaperLib.Digraph.card_choose_two_eq_sum_betweenBlockPairs_add_residualPairs`,
  `PaperLib.Digraph.ncard_betweenBlockPairs_le`,
  `PaperLib.Digraph.ncard_residualPairs_le`:
  hierarchical forward-pair partition and cardinality bounds.

## References

- W. Fernandez de la Vega, *On the maximum cardinality of a consistent set of arcs in a random
  tournament*, Journal of Combinatorial Theory, Series B 35(3) (1983), 328–332,
  `doi:10.1016/0095-8956(83)90060-6`.
- Noga Alon and Joel H. Spencer, *The Probabilistic Method*, 2nd ed., John Wiley & Sons (2000),
  `doi:10.1002/0471722154`.
- Wassily Hoeffding, *Probability Inequalities for Sums of Bounded Random Variables*, Journal of
  the American Statistical Association 58 (1963), no. 301, 13–30,
  `doi:10.1080/01621459.1963.10500830`.

## Tags

random tournament, feedback arc set, Hoeffding inequality, quantile partitioning
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal Finset
open Digraph (uniformTournamentMeasure uniformTournamentMeasure_def
  uniformTournamentMeasure_real_adj_orientation mem_arcSet_iff mem_forwardArcSet_iff
  forwardArcCount_def arcCount_def ofLinearOrder ofLinearOrder_adj isTournament_ofLinearOrder)

namespace PaperLib

namespace Digraph

/-! ### 1. Independence and Hoeffding Concentration for Pair Indicators -/

section PairIndicatorHoeffding

/-- The real-valued indicator `1` if `(u, v)` is an arc of `D` and `0` otherwise. -/
@[expose]
noncomputable def arcIndicator {V : Type*} (u v : V) (D : Digraph V) : ℝ :=
  {D' : Digraph V | D'.Adj u v}.indicator 1 D

/-- Definitional unfolding of `PaperLib.Digraph.arcIndicator`. -/
lemma arcIndicator_def {V : Type*} (u v : V) (D : Digraph V) :
    arcIndicator u v D = {D' : Digraph V | D'.Adj u v}.indicator 1 D := rfl

/-- When `D.Adj u v`, `arcIndicator u v D = 1`. -/
@[simp] theorem arcIndicator_of_adj {V : Type*} {u v : V} {D : Digraph V} (h : D.Adj u v) :
    arcIndicator u v D = 1 :=
  Set.indicator_of_mem h _

/-- When `¬ D.Adj u v`, `arcIndicator u v D = 0`. -/
@[simp] theorem arcIndicator_of_not_adj {V : Type*} {u v : V} {D : Digraph V} (h : ¬ D.Adj u v) :
    arcIndicator u v D = 0 :=
  Set.indicator_of_notMem h _

/-- `arcIndicator u v D` always takes values in `[0, 1]`. -/
theorem arcIndicator_mem_Icc {V : Type*} (u v : V) (D : Digraph V) :
    arcIndicator u v D ∈ Set.Icc (0 : ℝ) 1 := by
  classical
  by_cases h : D.Adj u v
  · simp [h]
  · simp [h]

private lemma measurableSet_adj {V : Type*} (u v : V) :
    MeasurableSet {D : Digraph V | D.Adj u v} := by
  have hm : Measurable (fun D : Digraph V ↦ D.Adj u v) :=
    (measurable_pi_apply v).comp ((measurable_pi_apply u).comp (comap_measurable _))
  simpa using hm (MeasurableSet.singleton True)

/-- `arcIndicator u v` is measurable with respect to the coordinate `σ`-algebra on `Digraph V`. -/
theorem measurable_arcIndicator {V : Type*} (u v : V) : Measurable (arcIndicator u v) :=
  measurable_const.indicator (measurableSet_adj u v)

/-- Finite-type instance on `Digraph V` for finite `V`. -/
@[instance_reducible]
private noncomputable def fintypeDigraph (V : Type*) [Fintype V] : Fintype (Digraph V) := by
  classical
  exact Fintype.ofEquiv (V → V → Bool)
    { toFun := fun f ↦ ⟨fun u v ↦ f u v = true⟩
      invFun := fun D u v ↦ decide (D.Adj u v)
      left_inv := fun f ↦ by ext u v; cases h : f u v <;> simp [h]
      right_inv := fun D ↦ by ext u v; simp }

/-- Almost every digraph under `uniformTournamentMeasure V` is a tournament. -/
theorem ae_isTournament_uniformTournamentMeasure {V : Type*} [Finite V] :
    ∀ᵐ D ∂uniformTournamentMeasure V, D.IsTournament := by
  let _ : Fintype V := Fintype.ofFinite V
  let _ : Fintype (Digraph V) := fintypeDigraph V
  rw [ae_iff, uniformTournamentMeasure_def, ProbabilityTheory.uniformOn,
    cond_apply (Set.toFinite _).measurableSet]
  simp [show {D : Digraph V | D.IsTournament} ∩
      {D : Digraph V | ¬ D.IsTournament} = ∅ by ext D; simp]

/-- Under `Digraph.uniformTournamentMeasure V`, the expectation of `arcIndicator u v` is
`1 / 2` whenever `u ≠ v`. -/
theorem integral_arcIndicator_uniformTournamentMeasure {V : Type*} [Finite V]
    {u v : V} (hne : u ≠ v) :
    ∫ D, arcIndicator u v D ∂uniformTournamentMeasure V = 1 / 2 := by
  have hfun : (fun D : Digraph V ↦ arcIndicator u v D) =
      {D' : Digraph V | D'.Adj u v}.indicator 1 := rfl
  rw [hfun, MeasureTheory.integral_indicator_one (measurableSet_adj u v)]
  have h := uniformTournamentMeasure_real_adj_orientation (V := V)
    ({()} : Finset Unit) (u := fun _ ↦ u) (v := fun _ ↦ v) (fun _ _ ↦ hne)
    (fun _ _ _ _ _ ↦ rfl)
  simp only [Finset.mem_singleton, Finset.card_singleton, pow_one] at h
  simpa [one_div] using h

/-- **Mutual independence of arc indicators**: for a family of ordered pairs `(u i, v i)`
with `u i ≠ v i` and pairwise distinct unordered pairs `s(u i, v i)`, the indicators
`arcIndicator (u i) (v i)` are mutually independent under
`Digraph.uniformTournamentMeasure V`. -/
theorem iIndepFun_arcIndicator_uniformTournamentMeasure {V I : Type*} [Finite V]
    {u v : I → V} (hne : ∀ i, u i ≠ v i)
    (hinj : Function.Injective fun i ↦ s(u i, v i)) :
    iIndepFun (fun i D ↦ arcIndicator (u i) (v i) D)
      (uniformTournamentMeasure V) := by
  classical
  rw [ProbabilityTheory.iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro J sets hsets
  let μ := uniformTournamentMeasure V
  have h1 : μ (⋂ i ∈ J, (fun D ↦ arcIndicator (u i) (v i) D) ⁻¹' sets i) ≠ ⊤ :=
    measure_ne_top _ _
  have h2 : (∏ i ∈ J, μ ((fun D ↦ arcIndicator (u i) (v i) D) ⁻¹' sets i)) ≠ ⊤ :=
    ENNReal.prod_ne_top fun i _ ↦ measure_ne_top _ _
  rw [← ENNReal.toReal_eq_toReal_iff' h1 h2, ENNReal.toReal_prod]
  simp only [← MeasureTheory.measureReal_def]
  change μ.real (⋂ i ∈ J, arcIndicator (u i) (v i) ⁻¹' sets i) =
    ∏ i ∈ J, μ.real (arcIndicator (u i) (v i) ⁻¹' sets i)
  by_cases h_empty : ∃ i ∈ J, (0 : ℝ) ∉ sets i ∧ (1 : ℝ) ∉ sets i
  · obtain ⟨i₀, hi₀J, h0, h1⟩ := h_empty
    have hpre_empty : arcIndicator (u i₀) (v i₀) ⁻¹' sets i₀ = ∅ := by
      ext D
      simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
      by_cases hadj : D.Adj (u i₀) (v i₀) <;> simp [hadj, h0, h1]
    have h_inter_empty : (⋂ i ∈ J, arcIndicator (u i) (v i) ⁻¹' sets i) = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      intro D hD
      have hmem := Set.mem_iInter₂.mp hD i₀ hi₀J
      rw [hpre_empty] at hmem
      exact hmem
    rw [h_inter_empty, MeasureTheory.measureReal_empty,
      Finset.prod_eq_zero hi₀J (by rw [hpre_empty, MeasureTheory.measureReal_empty])]
  · push Not at h_empty
    have hcov : ∀ i ∈ J, (0 : ℝ) ∈ sets i ∨ (1 : ℝ) ∈ sets i := fun i hi ↦ by
      by_cases h0 : (0 : ℝ) ∈ sets i
      · exact .inl h0
      · exact .inr (h_empty i hi h0)
    let J₀ : Finset I := J.filter fun i ↦ (0 : ℝ) ∈ sets i ∧ (1 : ℝ) ∉ sets i
    let J₁ : Finset I := J.filter fun i ↦ (0 : ℝ) ∉ sets i ∧ (1 : ℝ) ∈ sets i
    let J' : Finset I := J₀ ∪ J₁
    let u' : I → V := fun i ↦ if i ∈ J₀ then v i else u i
    let v' : I → V := fun i ↦ if i ∈ J₀ then u i else v i
    have hne' : ∀ i ∈ J', u' i ≠ v' i := fun i _ ↦ by
      dsimp only [u', v']
      split_ifs
      · exact (hne i).symm
      · exact hne i
    have hinj' : Set.InjOn (fun i ↦ s(u' i, v' i)) (J' : Set I) := fun i _ j _ hij ↦ by
      have hsi : s(u' i, v' i) = s(u i, v i) := by
        dsimp only [u', v']; split_ifs <;> simp [Sym2.eq_swap]
      have hsj : s(u' j, v' j) = s(u j, v j) := by
        dsimp only [u', v']; split_ifs <;> simp [Sym2.eq_swap]
      dsimp only at hij
      rw [hsi, hsj] at hij
      exact hinj hij
    have hae : ∀ᵐ D ∂μ, D.IsTournament := ae_isTournament_uniformTournamentMeasure
    have h_ae_pre (K : Finset I) (hKJ : K ⊆ J) :
        μ.real (⋂ i ∈ K, arcIndicator (u i) (v i) ⁻¹' sets i) =
          μ.real {D : Digraph V | ∀ i ∈ K ∩ J', D.Adj (u' i) (v' i)} := by
      refine MeasureTheory.measureReal_congr (hae.mono fun D hD ↦ ?_)
      simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_ofPred_eq, Finset.mem_inter]
      refine ⟨fun h i ⟨hiK, hiJ'⟩ ↦ ?_, fun h i hiK ↦ ?_⟩
      · have hmem := h i hiK
        rcases Finset.mem_union.mp hiJ' with hi0 | hi1
        · have hi0' := Finset.mem_filter.mp hi0
          have hnot : ¬ D.Adj (u i) (v i) := fun hadj ↦ by
            rw [arcIndicator_of_adj hadj] at hmem; exact hi0'.2.2 hmem
          have hvu : D.Adj (v i) (u i) := (hD.adj_iff_not_adj (hne i).symm).mpr hnot
          simpa [u', v', hi0] using hvu
        · have hi1' := Finset.mem_filter.mp hi1
          have hi0 : i ∉ J₀ := fun h0 ↦ (Finset.mem_filter.mp h0).2.2 hi1'.2.2
          have hadj : D.Adj (u i) (v i) := by
            by_contra hnot
            rw [arcIndicator_of_not_adj hnot] at hmem
            exact hi1'.2.1 hmem
          simpa [u', v', hi0] using hadj
      · have hiJ := hKJ hiK
        by_cases h0 : (0 : ℝ) ∈ sets i
        · by_cases h1 : (1 : ℝ) ∈ sets i
          · by_cases hadj : D.Adj (u i) (v i) <;> simp [hadj, h0, h1]
          · have hi0 : i ∈ J₀ := Finset.mem_filter.mpr ⟨hiJ, h0, h1⟩
            have hiJ' : i ∈ J' := Finset.mem_union_left _ hi0
            have hadj' := h i ⟨hiK, hiJ'⟩
            simp only [u', v', hi0, ↓reduceIte] at hadj'
            have hnot : ¬ D.Adj (u i) (v i) := hD.isOriented.not_adj_symm hadj'
            simpa [hnot] using h0
        · have h1 : (1 : ℝ) ∈ sets i := (hcov i hiJ).resolve_left h0
          have hi1 : i ∈ J₁ := Finset.mem_filter.mpr ⟨hiJ, h0, h1⟩
          have hi0 : i ∉ J₀ := fun hmem ↦ h0 (Finset.mem_filter.mp hmem).2.1
          have hiJ' : i ∈ J' := Finset.mem_union_right _ hi1
          have hadj' := h i ⟨hiK, hiJ'⟩
          simp only [u', v', hi0, ↓reduceIte] at hadj'
          simpa [hadj'] using h1
    have h_eval (K : Finset I) (hKJ : K ⊆ J) :
        μ.real (⋂ i ∈ K, arcIndicator (u i) (v i) ⁻¹' sets i) =
          ((2 : ℝ) ^ #(K ∩ J'))⁻¹ := by
      rw [h_ae_pre K hKJ]
      exact uniformTournamentMeasure_real_adj_orientation (K ∩ J')
        (fun i hi ↦ hne' i (Finset.mem_inter.mp hi).2)
        (hinj'.mono fun i hi ↦ Finset.mem_coe.mpr (Finset.mem_inter.mp (Finset.mem_coe.mp hi)).2)
    rw [h_eval J Finset.Subset.rfl, show J ∩ J' = J' from Finset.inter_eq_right.mpr
      (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
    have h_single (i : I) (hi : i ∈ J) :
        μ.real (arcIndicator (u i) (v i) ⁻¹' sets i) =
          if i ∈ J' then (2 : ℝ)⁻¹ else 1 := by
      have h_i := h_eval {i} (Finset.singleton_subset_iff.mpr hi)
      simp only [Finset.mem_singleton, Set.iInter_iInter_eq_left] at h_i
      rw [h_i]
      by_cases hiJ' : i ∈ J'
      · have heq : ({i} ∩ J' : Finset I) = {i} :=
          Finset.inter_eq_left.mpr (Finset.singleton_subset_iff.mpr hiJ')
        rw [heq, Finset.card_singleton, pow_one]
        simp [hiJ']
      · have heq : ({i} ∩ J' : Finset I) = ∅ := Finset.singleton_inter_of_notMem hiJ'
        rw [heq, Finset.card_empty, pow_zero, inv_one]
        simp [hiJ']
    have h_prod : ∏ i ∈ J, μ.real (arcIndicator (u i) (v i) ⁻¹' sets i) =
        ∏ i ∈ J, (if i ∈ J' then (2 : ℝ)⁻¹ else 1) :=
      Finset.prod_congr rfl h_single
    rw [h_prod, Finset.prod_ite_mem,
      Finset.inter_eq_right.mpr (Finset.union_subset (Finset.filter_subset _ _)
        (Finset.filter_subset _ _)), Finset.prod_const, inv_pow]

/-- **Hoeffding upper-tail inequality for distinct-pair arc indicators**: for any subset `S ⊆ I`
and real `t ≥ 0`,
`ℙ(∑ i ∈ S, arcIndicator (u i) (v i) D ≥ |S| / 2 + t) ≤ exp(-2 * t ^ 2 / |S|)`. -/
theorem uniformTournamentMeasure_real_sum_arcIndicator_ge_le
    {V I : Type*} [Finite V] {u v : I → V}
    (hne : ∀ i, u i ≠ v i) (hinj : Function.Injective fun i ↦ s(u i, v i))
    (S : Finset I) {t : ℝ} (ht : 0 ≤ t) :
    (uniformTournamentMeasure V).real
        {D : Digraph V | (#S : ℝ) / 2 + t ≤ ∑ i ∈ S, arcIndicator (u i) (v i) D} ≤
      Real.exp (-2 * t ^ 2 / (#S : ℝ)) := by
  have h_indep := iIndepFun_arcIndicator_uniformTournamentMeasure (V := V) hne hinj
  have h_meas : ∀ i ∈ S, AEMeasurable (arcIndicator (u i) (v i))
      (uniformTournamentMeasure V) :=
    fun i _ ↦ (measurable_arcIndicator (u i) (v i)).aemeasurable
  have h_mem : ∀ i ∈ S, ∀ᵐ D ∂uniformTournamentMeasure V,
      arcIndicator (u i) (v i) D ∈ Set.Icc (0 : ℝ) 1 :=
    fun i _ ↦ Filter.Eventually.of_forall (fun D ↦ arcIndicator_mem_Icc (u i) (v i) D)
  have h_hoeff := ProbabilityTheory.hoeffding_sum_sub_integral_ge_le h_indep h_meas h_mem
    zero_le_one ht
  have h_int : ∀ i ∈ S,
      ∫ D, arcIndicator (u i) (v i) D ∂uniformTournamentMeasure V = 1 / 2 :=
    fun i _ ↦ integral_arcIndicator_uniformTournamentMeasure (hne i)
  have hsum_int (D : Digraph V) :
      ∑ i ∈ S, (arcIndicator (u i) (v i) D -
        ∫ D', arcIndicator (u i) (v i) D' ∂uniformTournamentMeasure V) =
      (∑ i ∈ S, arcIndicator (u i) (v i) D) - (#S : ℝ) / 2 := by
    rw [Finset.sum_sub_distrib, Finset.sum_congr rfl fun i hi ↦ h_int i hi,
      Finset.sum_const, nsmul_eq_mul]
    ring
  have h_eq : {D : Digraph V | (#S : ℝ) / 2 + t ≤ ∑ i ∈ S, arcIndicator (u i) (v i) D} =
      {D : Digraph V | t ≤ ∑ i ∈ S, (arcIndicator (u i) (v i) D -
        ∫ D', arcIndicator (u i) (v i) D' ∂uniformTournamentMeasure V)} := by
    ext D
    simp only [Set.mem_ofPred_eq, hsum_int D]
    constructor <;> intro h <;> linarith
  rw [h_eq]
  simpa using h_hoeff

/-- **Hoeffding upper-tail inequality for an arc-pair set `P ⊆ V × V`**: whenever `p.1 ≠ p.2` for
all `p ∈ P` and `(u, v) ↦ s(u, v)` is injective on `P`, for every `t ≥ 0`,
`ℙ(|A(D) ∩ P| ≥ |P| / 2 + t) ≤ exp(-2 * t ^ 2 / |P|)`. -/
theorem uniformTournamentMeasure_real_ncard_arcSet_inter_ge_le
    {V : Type*} [Finite V] (P : Set (V × V))
    (hne : ∀ p ∈ P, p.1 ≠ p.2)
    (hinj : Set.InjOn (fun p : V × V ↦ s(p.1, p.2)) P)
    {t : ℝ} (ht : 0 ≤ t) :
    (uniformTournamentMeasure V).real
        {D : Digraph V | (P.ncard : ℝ) / 2 + t ≤ ((D.arcSet ∩ P).ncard : ℝ)} ≤
      Real.exp (-2 * t ^ 2 / (P.ncard : ℝ)) := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let _ : Fintype P := Fintype.ofFinite P
  have hne' : ∀ p : P, p.1.1 ≠ p.1.2 := fun p ↦ hne p.1 p.2
  have hinj' : Function.Injective fun p : P ↦ s(p.1.1, p.1.2) := fun p q hpq ↦
    Subtype.ext (hinj p.2 q.2 hpq)
  have h := uniformTournamentMeasure_real_sum_arcIndicator_ge_le (V := V) (I := P)
    hne' hinj' Finset.univ ht
  have hP_card : (#(Finset.univ : Finset P) : ℝ) = (P.ncard : ℝ) := by
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  have h_sum_eq (D : Digraph V) :
      ∑ p : P, arcIndicator p.1.1 p.1.2 D = ((D.arcSet ∩ P).ncard : ℝ) := by
    have hsub : (D.arcSet ∩ P).ncard = #{p : P | D.Adj p.1.1 p.1.2} := by
      let S : Finset P := Finset.univ.filter fun p : P ↦ D.Adj p.1.1 p.1.2
      have heq : D.arcSet ∩ P = Subtype.val '' (S : Set P) := by
        ext ⟨x, y⟩
        simp [S, mem_arcSet_iff, and_comm]
      rw [heq, Set.ncard_image_of_injective _ Subtype.val_injective, Set.ncard_coe_finset]
    rw [hsub, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    by_cases hadj : D.Adj p.1.1 p.1.2
    · simp [hadj]
    · simp [hadj]
  simp_rw [hP_card, h_sum_eq] at h
  exact h

end PairIndicatorHoeffding

/-! ### 2. Hierarchical Base-`r` Partitioning of Linear Orderings -/

section HierarchicalPartition

/-- The quantile bucketing map `q_{n, m}(x) = ⌊x * m / n⌋`. -/
@[expose]
def quantileBucket (n m x : ℕ) : ℕ := x * m / n

/-- Definitional unfolding of `PaperLib.Digraph.quantileBucket`. -/
lemma quantileBucket_def (n m x : ℕ) : quantileBucket n m x = x * m / n := rfl

/-- Quantile bucketing sends `0` to `0`. -/
@[simp] theorem quantileBucket_zero (n m : ℕ) : quantileBucket n m 0 = 0 := by
  simp [quantileBucket_def]

/-- Quantile bucketing into `1` bucket maps every `x < n` to `0`. -/
@[simp] theorem quantileBucket_one {n x : ℕ} (hx : x < n) : quantileBucket n 1 x = 0 := by
  simp [quantileBucket_def, Nat.div_eq_of_lt hx]

/-- **Range bound**: for `x < n` and `m ≥ 1`, `quantileBucket n m x < m`. -/
theorem quantileBucket_lt {n m x : ℕ} (hx : x < n) (hm : 0 < m) : quantileBucket n m x < m := by
  rw [quantileBucket_def, Nat.div_lt_iff_lt_mul (lt_of_le_of_lt (Nat.zero_le x) hx)]
  nlinarith

/-- **Monotonicity**: `quantileBucket n m` is monotone in `x`. -/
theorem quantileBucket_mono (n m : ℕ) : Monotone (quantileBucket n m) := fun _ _ hxy ↦
  Nat.div_le_div_right (Nat.mul_le_mul_right m hxy)

/-- **Fiber size bound**: for `n ≥ 1`, `m ≥ 1`, and any bucket `b`, the fiber
`{x ∈ {0, ..., n - 1} | quantileBucket n m x = b}` has cardinality at most `n / m + 1`. -/
theorem ncard_quantileBucket_eq_le {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (b : ℕ) :
    {x : ℕ | x < n ∧ quantileBucket n m x = b}.ncard ≤ n / m + 1 := by
  classical
  let F : Finset ℕ := (Finset.range n).filter fun x ↦ quantileBucket n m x = b
  have hF_coe : (F : Set ℕ) = {x : ℕ | x < n ∧ quantileBucket n m x = b} := by
    ext x; simp [F]
  rw [← hF_coe, Set.ncard_coe_finset]
  by_cases hne : F.Nonempty
  · let xmin := F.min' hne
    let xmax := F.max' hne
    have hxmin_mem : xmin ∈ F := Finset.min'_mem F hne
    have hxmax_mem : xmax ∈ F := Finset.max'_mem F hne
    have hxmin_eq : xmin * m / n = b := (Finset.mem_filter.mp hxmin_mem).2
    have hxmax_eq : xmax * m / n = b := (Finset.mem_filter.mp hxmax_mem).2
    have h1 : b * n ≤ xmin * m := by
      rw [← hxmin_eq]
      exact Nat.div_mul_le_self (xmin * m) n
    have h2 : xmax * m < (b + 1) * n := by
      rw [← hxmax_eq, mul_comm _ n]
      exact Nat.lt_mul_div_succ (xmax * m) hn
    have hxmin_le_xmax : xmin ≤ xmax := Finset.min'_le F xmax hxmax_mem
    have hdiff_mul : (xmax - xmin) * m < n := by
      rw [Nat.sub_mul]
      have : (b + 1) * n = b * n + n := by ring
      omega
    have hdiff_le : xmax - xmin ≤ n / m := (Nat.le_div_iff_mul_le hm).mpr hdiff_mul.le
    have hsub : F ⊆ Finset.Icc xmin xmax := fun x hx ↦
      Finset.mem_Icc.mpr ⟨Finset.min'_le F x hx, Finset.le_max' F x hx⟩
    calc #F ≤ #(Finset.Icc xmin xmax) := Finset.card_le_card hsub
      _ = xmax + 1 - xmin := Nat.card_Icc xmin xmax
      _ = (xmax - xmin) + 1 := by omega
      _ ≤ n / m + 1 := Nat.add_le_add_right hdiff_le 1
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
    exact Nat.zero_le _

/-- Real-valued fiber size bound for `quantileBucket`: along any bijection `σ : V ≃ Fin n` with
`n ≥ 1` and `m ≥ 1`, `{v : V | quantileBucket n m (σ v) = b}` has cardinality at most
`n / m + 1`. -/
theorem ncard_quantileBucket_comp_eq_le_real {V : Type*} [Fintype V] (m : ℕ)
    (hn : 0 < Fintype.card V) (hm : 0 < m) (σ : V ≃ Fin (Fintype.card V)) (b : ℕ) :
    (({v : V | quantileBucket (Fintype.card V) m (σ v) = b}).ncard : ℝ) ≤
      (Fintype.card V : ℝ) / (m : ℝ) + 1 := by
  have hbij : ({v : V | quantileBucket (Fintype.card V) m (σ v) = b}).ncard =
      ({x : ℕ | x < Fintype.card V ∧ quantileBucket (Fintype.card V) m x = b}).ncard := by
    have himg : ({x : ℕ | x < Fintype.card V ∧ quantileBucket (Fintype.card V) m x = b}) =
        (fun v : V ↦ (σ v : ℕ)) '' {v : V | quantileBucket (Fintype.card V) m (σ v) = b} := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_image]
      constructor
      · rintro ⟨hx, hq⟩
        exact ⟨σ.symm ⟨x, hx⟩, by simpa using hq, by simp⟩
      · rintro ⟨v, hv, rfl⟩
        exact ⟨(σ v).isLt, hv⟩
    rw [himg, Set.ncard_image_of_injective _ fun a b hab ↦ σ.injective (Fin.ext hab)]
  rw [hbij]
  have hnat := ncard_quantileBucket_eq_le hn hm b
  have hreal : ((Fintype.card V / m : ℕ) : ℝ) ≤ (Fintype.card V : ℝ) / (m : ℝ) :=
    Nat.cast_div_le
  have h1 : (({x : ℕ | x < Fintype.card V ∧ quantileBucket (Fintype.card V) m x = b}).ncard : ℝ) ≤
      ((Fintype.card V / m + 1 : ℕ) : ℝ) := by exact_mod_cast hnat
  push_cast at h1
  linarith

/-- **Base-`r` coarsening**: for `r ≥ 1` and `0 ≤ j ≤ L`,
`⌊quantileBucket n (r ^ L) x / r ^ (L - j)⌋ = quantileBucket n (r ^ j) x`. -/
theorem quantileBucket_pow_div_pow {r n j L : ℕ} (hr : 0 < r) (hjL : j ≤ L) (x : ℕ) :
    quantileBucket n (r ^ L) x / r ^ (L - j) = quantileBucket n (r ^ j) x := by
  rw [quantileBucket_def, quantileBucket_def, Nat.div_div_eq_div_mul]
  have hpow : r ^ L = r ^ j * r ^ (L - j) := by rw [← pow_add, Nat.add_sub_of_le hjL]
  rw [hpow, ← mul_assoc]
  exact Nat.mul_div_mul_right (x * r ^ j) n (pow_pos hr (L - j))

/-- Single-step base-`r` coarsening:
`quantileBucket n (r ^ (j + 1)) x / r = quantileBucket n (r ^ j) x`. -/
theorem quantileBucket_pow_succ_div {r n : ℕ} (hr : 0 < r) (j x : ℕ) :
    quantileBucket n (r ^ (j + 1)) x / r = quantileBucket n (r ^ j) x := by
  simpa using quantileBucket_pow_div_pow hr (Nat.le_succ j) x

/-- The level-`j` between-block forward pair set `P_{r, j}(φ)`: pairs `(u, v)` with
`⌊φ(u) / r⌋ = ⌊φ(v) / r⌋` and `φ(u) < φ(v)`. -/
@[expose]
def betweenBlockPairs {V : Type*} (r : ℕ) (φ : V → ℕ) : Set (V × V) :=
  {p | φ p.1 / r = φ p.2 / r ∧ φ p.1 < φ p.2}

/-- Definitional unfolding of `PaperLib.Digraph.betweenBlockPairs`. -/
lemma betweenBlockPairs_def {V : Type*} (r : ℕ) (φ : V → ℕ) :
    betweenBlockPairs r φ = {p | φ p.1 / r = φ p.2 / r ∧ φ p.1 < φ p.2} := rfl

/-- Membership characterization for `PaperLib.Digraph.betweenBlockPairs`. -/
@[simp] theorem mem_betweenBlockPairs_iff {V : Type*} {r : ℕ} {φ : V → ℕ} {p : V × V} :
    p ∈ betweenBlockPairs r φ ↔ φ p.1 / r = φ p.2 / r ∧ φ p.1 < φ p.2 := .rfl

/-- The residual within-block forward pair set `R(σ, ψ)`: pairs `(u, v)` with `σ(u) < σ(v)` and
`ψ(u) = ψ(v)`. -/
@[expose]
def residualPairs {V : Type*} (σ ψ : V → ℕ) : Set (V × V) :=
  {p | σ p.1 < σ p.2 ∧ ψ p.1 = ψ p.2}

/-- Definitional unfolding of `PaperLib.Digraph.residualPairs`. -/
lemma residualPairs_def {V : Type*} (σ ψ : V → ℕ) :
    residualPairs σ ψ = {p | σ p.1 < σ p.2 ∧ ψ p.1 = ψ p.2} := rfl

/-- Membership characterization for `PaperLib.Digraph.residualPairs`. -/
@[simp] theorem mem_residualPairs_iff {V : Type*} {σ ψ : V → ℕ} {p : V × V} :
    p ∈ residualPairs σ ψ ↔ σ p.1 < σ p.2 ∧ ψ p.1 = ψ p.2 := .rfl

/-- Every pair `(u, v) ∈ betweenBlockPairs r φ` has `u ≠ v`. -/
theorem ne_of_mem_betweenBlockPairs {V : Type*} {r : ℕ} {φ : V → ℕ} {p : V × V}
    (hp : p ∈ betweenBlockPairs r φ) : p.1 ≠ p.2 :=
  fun h ↦ by simp [h] at hp

/-- The map `(u, v) ↦ s(u, v)` is injective on `betweenBlockPairs r φ`. -/
theorem injOn_sym2_betweenBlockPairs {V : Type*} (r : ℕ) (φ : V → ℕ) :
    Set.InjOn (fun p : V × V ↦ s(p.1, p.2)) (betweenBlockPairs r φ) := by
  rintro ⟨u, v⟩ huv ⟨u', v'⟩ huv' heq
  rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exfalso
    exact lt_asymm huv.2 huv'.2

private lemma quantileBucket_levels_pairwise_disjoint {V : Type*} [Fintype V]
    {r L : ℕ} (hr : 2 ≤ r) (σ : V ≃ Fin (Fintype.card V)) :
    (Finset.Icc 1 L : Set ℕ).PairwiseDisjoint
      (fun j ↦ betweenBlockPairs r (fun v ↦ quantileBucket (Fintype.card V) (r ^ j) (σ v))) := by
  intro j hj k hk hne
  rw [Finset.mem_coe, Finset.mem_Icc] at hj hk
  wlog hjk : j < k generalizing j k
  · exact (this hk hj hne.symm (lt_of_le_of_ne (le_of_not_gt hjk) hne.symm)).symm
  refine Set.disjoint_left.mpr fun p hpj hpk ↦ ?_
  have h1 : quantileBucket (Fintype.card V) (r ^ (k - 1)) (σ p.1) =
      quantileBucket (Fintype.card V) (r ^ (k - 1)) (σ p.2) := by
    have hk_eq : k = (k - 1) + 1 := by omega
    calc quantileBucket (Fintype.card V) (r ^ (k - 1)) (σ p.1)
        = quantileBucket (Fintype.card V) (r ^ ((k - 1) + 1)) (σ p.1) / r :=
            (quantileBucket_pow_succ_div (by omega) (k - 1) (σ p.1)).symm
      _ = quantileBucket (Fintype.card V) (r ^ k) (σ p.1) / r := by rw [← hk_eq]
      _ = quantileBucket (Fintype.card V) (r ^ k) (σ p.2) / r := hpk.1
      _ = quantileBucket (Fintype.card V) (r ^ ((k - 1) + 1)) (σ p.2) / r := by rw [← hk_eq]
      _ = quantileBucket (Fintype.card V) (r ^ (k - 1)) (σ p.2) :=
            quantileBucket_pow_succ_div (by omega) (k - 1) (σ p.2)
  have h2 : quantileBucket (Fintype.card V) (r ^ j) (σ p.1) =
      quantileBucket (Fintype.card V) (r ^ j) (σ p.2) := by
    calc quantileBucket (Fintype.card V) (r ^ j) (σ p.1)
        = quantileBucket (Fintype.card V) (r ^ (k - 1)) (σ p.1) / r ^ (k - 1 - j) :=
            (quantileBucket_pow_div_pow (by omega) (by omega) (σ p.1)).symm
      _ = quantileBucket (Fintype.card V) (r ^ (k - 1)) (σ p.2) / r ^ (k - 1 - j) := by rw [h1]
      _ = quantileBucket (Fintype.card V) (r ^ j) (σ p.2) :=
            quantileBucket_pow_div_pow (by omega) (by omega) (σ p.2)
  exact ne_of_lt hpj.2 h2

private lemma betweenBlockPairs_disjoint_residualPairs {V : Type*} [Fintype V]
    {r L j : ℕ} (hr : 2 ≤ r) (hjL : j ≤ L) (σ : V ≃ Fin (Fintype.card V)) :
    Disjoint
      (betweenBlockPairs r (fun v ↦ quantileBucket (Fintype.card V) (r ^ j) (σ v)))
      (residualPairs (fun v ↦ (σ v : ℕ))
        (fun v ↦ quantileBucket (Fintype.card V) (r ^ L) (σ v))) := by
  refine Set.disjoint_left.mpr fun p hpB hpR ↦ ?_
  have hpReq : quantileBucket (Fintype.card V) (r ^ L) (σ p.1) =
      quantileBucket (Fintype.card V) (r ^ L) (σ p.2) := hpR.2
  have heq : quantileBucket (Fintype.card V) (r ^ j) (σ p.1) =
      quantileBucket (Fintype.card V) (r ^ j) (σ p.2) := by
    calc quantileBucket (Fintype.card V) (r ^ j) (σ p.1)
        = quantileBucket (Fintype.card V) (r ^ L) (σ p.1) / r ^ (L - j) :=
            (quantileBucket_pow_div_pow (by omega) hjL (σ p.1)).symm
      _ = quantileBucket (Fintype.card V) (r ^ L) (σ p.2) / r ^ (L - j) := by rw [hpReq]
      _ = quantileBucket (Fintype.card V) (r ^ j) (σ p.2) :=
            quantileBucket_pow_div_pow (by omega) hjL (σ p.2)
  exact ne_of_lt hpB.2 heq

private lemma biUnion_betweenBlockPairs_union_residualPairs {V : Type*} [Fintype V]
    {r L : ℕ} (hr : 2 ≤ r) (hL : 1 ≤ L) (σ : V ≃ Fin (Fintype.card V)) :
    (⋃ j ∈ Finset.Icc 1 L,
        betweenBlockPairs r (fun v ↦ quantileBucket (Fintype.card V) (r ^ j) (σ v))) ∪
      residualPairs (fun v ↦ (σ v : ℕ))
        (fun v ↦ quantileBucket (Fintype.card V) (r ^ L) (σ v)) =
      {p : V × V | (σ p.1 : ℕ) < (σ p.2 : ℕ)} := by
  ext ⟨u, v⟩
  simp only [Set.mem_union, Set.mem_iUnion, Finset.mem_Icc, mem_betweenBlockPairs_iff,
    mem_residualPairs_iff, Set.mem_ofPred_eq]
  constructor
  · rintro (⟨j, _, _, hlt⟩ | ⟨hlt, _⟩)
    · by_contra hge
      exact not_le_of_gt hlt (quantileBucket_mono (Fintype.card V) (r ^ j) (not_lt.mp hge))
    · exact hlt
  · intro huv
    have hleL : quantileBucket (Fintype.card V) (r ^ L) (σ u) ≤
        quantileBucket (Fintype.card V) (r ^ L) (σ v) :=
      quantileBucket_mono _ _ huv.le
    rcases eq_or_lt_of_le hleL with heqL | hltL
    · exact .inr ⟨huv, heqL⟩
    · left
      let S : Finset ℕ := (Finset.Icc 1 L).filter fun j ↦
        quantileBucket (Fintype.card V) (r ^ j) (σ u) <
          quantileBucket (Fintype.card V) (r ^ j) (σ v)
      have hLS : L ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hL, le_rfl⟩, hltL⟩
      let j := S.min' ⟨L, hLS⟩
      have hj_mem : j ∈ S := S.min'_mem ⟨L, hLS⟩
      have hj_icc : 1 ≤ j ∧ j ≤ L := Finset.mem_Icc.mp (Finset.mem_filter.mp hj_mem).1
      have hj_lt : quantileBucket (Fintype.card V) (r ^ j) (σ u) <
          quantileBucket (Fintype.card V) (r ^ j) (σ v) := (Finset.mem_filter.mp hj_mem).2
      refine ⟨j, hj_icc, ?_, hj_lt⟩
      by_cases hj1 : j = 1
      · have hdiv_u : quantileBucket (Fintype.card V) (r ^ 1) (σ u) / r = 0 := by
          simpa using (quantileBucket_pow_succ_div (by omega) 0 (σ u)).trans
            (quantileBucket_one (σ u).isLt)
        have hdiv_v : quantileBucket (Fintype.card V) (r ^ 1) (σ v) / r = 0 := by
          simpa using (quantileBucket_pow_succ_div (by omega) 0 (σ v)).trans
            (quantileBucket_one (σ v).isLt)
        rw [hj1]
        exact hdiv_u.trans hdiv_v.symm
      · have hj_pred_not : j - 1 ∉ S := fun h ↦ by
          have := S.min'_le (j - 1) h
          omega
        have hj_pred_icc : j - 1 ∈ Finset.Icc 1 L := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        have h_nlt : ¬ quantileBucket (Fintype.card V) (r ^ (j - 1)) (σ u) <
            quantileBucket (Fintype.card V) (r ^ (j - 1)) (σ v) := by
          intro hlt
          exact hj_pred_not (Finset.mem_filter.mpr ⟨hj_pred_icc, hlt⟩)
        have h_le : quantileBucket (Fintype.card V) (r ^ (j - 1)) (σ u) ≤
            quantileBucket (Fintype.card V) (r ^ (j - 1)) (σ v) :=
          quantileBucket_mono _ _ huv.le
        have h_eq : quantileBucket (Fintype.card V) (r ^ (j - 1)) (σ u) =
            quantileBucket (Fintype.card V) (r ^ (j - 1)) (σ v) :=
          le_antisymm h_le (not_lt.mp h_nlt)
        have hj_succ : j = (j - 1) + 1 := by omega
        calc quantileBucket (Fintype.card V) (r ^ j) (σ u) / r
            = quantileBucket (Fintype.card V) (r ^ ((j - 1) + 1)) (σ u) / r := by rw [← hj_succ]
          _ = quantileBucket (Fintype.card V) (r ^ (j - 1)) (σ u) :=
                quantileBucket_pow_succ_div (by omega) (j - 1) (σ u)
          _ = quantileBucket (Fintype.card V) (r ^ (j - 1)) (σ v) := h_eq
          _ = quantileBucket (Fintype.card V) (r ^ ((j - 1) + 1)) (σ v) / r :=
                (quantileBucket_pow_succ_div (by omega) (j - 1) (σ v)).symm
          _ = quantileBucket (Fintype.card V) (r ^ j) (σ v) / r := by rw [← hj_succ]

/-- **Hierarchical decomposition of `forwardArcCount`**: for `r ≥ 2`, `L ≥ 1`, and any bijection
`σ : V ≃ Fin (Fintype.card V)`, the forward-arc count `D.forwardArcCount σ` decomposes as the
sum over `1 ≤ j ≤ L` of `|A(D) ∩ P_{r, j}(φ_j)|` plus `|A(D) ∩ R(σ, φ_L)|`. -/
theorem forwardArcCount_eq_sum_betweenBlockPairs_add_residualPairs {V : Type*} [Fintype V]
    (D : Digraph V) {r L : ℕ} (hr : 2 ≤ r) (hL : 1 ≤ L)
    (σ : V ≃ Fin (Fintype.card V)) :
    D.forwardArcCount σ =
      (∑ j ∈ Finset.Icc 1 L,
          (D.arcSet ∩ betweenBlockPairs r
            (fun v ↦ quantileBucket (Fintype.card V) (r ^ j) (σ v))).ncard) +
        (D.arcSet ∩ residualPairs (fun v ↦ (σ v : ℕ))
          (fun v ↦ quantileBucket (Fintype.card V) (r ^ L) (σ v))).ncard := by
  classical
  let P (j : ℕ) : Set (V × V) :=
    betweenBlockPairs r (fun v ↦ quantileBucket (Fintype.card V) (r ^ j) (σ v))
  let R : Set (V × V) :=
    residualPairs (fun v ↦ (σ v : ℕ))
      (fun v ↦ quantileBucket (Fintype.card V) (r ^ L) (σ v))
  let Pfin (j : ℕ) : Finset (V × V) :=
    (Finset.univ : Finset (V × V)).filter fun p ↦ p ∈ D.arcSet ∩ P j
  let Rfin : Finset (V × V) := (Finset.univ : Finset (V × V)).filter fun p ↦ p ∈ D.arcSet ∩ R
  have hPfin_coe (j : ℕ) : (Pfin j : Set (V × V)) = D.arcSet ∩ P j := by
    ext p; simp [Pfin]
  have hRfin_coe : (Rfin : Set (V × V)) = D.arcSet ∩ R := by
    ext p; simp [Rfin]
  have hdisjP : (Finset.Icc 1 L : Set ℕ).PairwiseDisjoint Pfin := fun j hj k hk hne ↦ by
    dsimp only [Function.onFun]
    rw [← Finset.disjoint_coe, hPfin_coe j, hPfin_coe k]
    exact (quantileBucket_levels_pairwise_disjoint hr σ hj hk hne).mono
      Set.inter_subset_right Set.inter_subset_right
  have hdisjPR : Disjoint ((Finset.Icc 1 L).biUnion Pfin) Rfin := by
    rw [← Finset.disjoint_coe, Finset.coe_biUnion, hRfin_coe]
    simp_rw [hPfin_coe]
    rw [Set.disjoint_iUnion₂_left]
    intro j hj
    exact (betweenBlockPairs_disjoint_residualPairs hr (Finset.mem_Icc.mp hj).2 σ).mono
      Set.inter_subset_right Set.inter_subset_right
  have hunion : (((Finset.Icc 1 L).biUnion Pfin ∪ Rfin : Finset (V × V)) : Set (V × V)) =
      D.forwardArcSet σ := by
    rw [Finset.coe_union, Finset.coe_biUnion, hRfin_coe]
    simp_rw [hPfin_coe]
    rw [← Set.inter_iUnion₂, ← Set.inter_union_distrib_left]
    have hbi := biUnion_betweenBlockPairs_union_residualPairs hr hL σ
    simp only [Finset.mem_coe]
    change D.arcSet ∩ ((⋃ i ∈ Finset.Icc 1 L, P i) ∪ R) = D.forwardArcSet σ
    rw [show ((⋃ i ∈ Finset.Icc 1 L, P i) ∪ R) = {p : V × V | (σ p.1 : ℕ) < (σ p.2 : ℕ)} from hbi]
    ext ⟨u, v⟩
    simp only [Set.mem_inter_iff, mem_arcSet_iff, Set.mem_ofPred_eq, mem_forwardArcSet_iff]
    exact and_congr_right fun _ ↦ Fin.lt_def.symm
  rw [forwardArcCount_def, ← hunion, Set.ncard_coe_finset,
    Finset.card_union_of_disjoint hdisjPR, Finset.card_biUnion hdisjP]
  simp only [← Set.ncard_coe_finset, hPfin_coe, hRfin_coe]
  rfl

/-- **Hierarchical decomposition of `(|V|).choose 2`**: the between-block and residual pair sets
partition all `(|V|).choose 2` forward pairs of `σ`. -/
theorem card_choose_two_eq_sum_betweenBlockPairs_add_residualPairs {V : Type*} [Fintype V]
    {r L : ℕ} (hr : 2 ≤ r) (hL : 1 ≤ L) (σ : V ≃ Fin (Fintype.card V)) :
    (Fintype.card V).choose 2 =
      (∑ j ∈ Finset.Icc 1 L,
          (betweenBlockPairs r
            (fun v ↦ quantileBucket (Fintype.card V) (r ^ j) (σ v))).ncard) +
        (residualPairs (fun v ↦ (σ v : ℕ))
          (fun v ↦ quantileBucket (Fintype.card V) (r ^ L) (σ v))).ncard := by
  let l : LinearOrder V := LinearOrder.lift' σ σ.injective
  let D := ofLinearOrder l
  have hT := isTournament_ofLinearOrder l
  have harc : D.arcCount = (Fintype.card V).choose 2 := hT.arcCount_eq_choose_two
  have hfwd : D.forwardArcCount σ = D.arcCount := by
    rw [forwardArcCount_def, arcCount_def]
    congr 1
    ext ⟨u, v⟩
    simp only [mem_forwardArcSet_iff, mem_arcSet_iff, D, ofLinearOrder_adj, l, LinearOrder.lift']
    exact and_iff_left_of_imp id
  have hdecomp := forwardArcCount_eq_sum_betweenBlockPairs_add_residualPairs D hr hL σ
  rw [hfwd, harc] at hdecomp
  have hsubP : ∀ j ∈ Finset.Icc 1 L,
      D.arcSet ∩ betweenBlockPairs r (fun v ↦ quantileBucket (Fintype.card V) (r ^ j) (σ v)) =
        betweenBlockPairs r (fun v ↦ quantileBucket (Fintype.card V) (r ^ j) (σ v)) := by
    intro j _
    refine Set.inter_eq_right.mpr fun ⟨u, v⟩ hp ↦ ?_
    change σ u < σ v
    by_contra hge
    exact not_le_of_gt hp.2 (quantileBucket_mono _ _ (not_lt.mp hge))
  have hsubR : D.arcSet ∩
      residualPairs (fun v ↦ (σ v : ℕ))
        (fun v ↦ quantileBucket (Fintype.card V) (r ^ L) (σ v)) =
      residualPairs (fun v ↦ (σ v : ℕ))
        (fun v ↦ quantileBucket (Fintype.card V) (r ^ L) (σ v)) :=
    Set.inter_eq_right.mpr fun ⟨u, v⟩ hp ↦ by
      change σ u < σ v
      exact Fin.lt_def.mpr hp.1
  rw [hdecomp, Finset.sum_congr rfl fun j hj ↦ by rw [hsubP j hj], hsubR]

/-- **Between-block cardinality bound**: for `1 ≤ j ≤ L`, `|P_{r, j}(φ_j)|` is at most
`((r - 1) / 2) * n ^ 2 / r ^ j + ((r - 1) / (2 * r)) * n ≤ ((r - 1) / 2) * n ^ 2 / r ^ j`
`+ n / 2`. -/
theorem ncard_betweenBlockPairs_le {V : Type*} [Fintype V]
    {r j : ℕ} (hr : 2 ≤ r) (hj : 1 ≤ j) (σ : V ≃ Fin (Fintype.card V)) :
    ((betweenBlockPairs r
        (fun v ↦ quantileBucket (Fintype.card V) (r ^ j) (σ v))).ncard : ℝ) ≤
      ((r : ℝ) - 1) / 2 * ((Fintype.card V : ℝ) ^ 2 / (r : ℝ) ^ j) +
        ((r : ℝ) - 1) / (2 * (r : ℝ)) * (Fintype.card V : ℝ) ∧
    ((betweenBlockPairs r
        (fun v ↦ quantileBucket (Fintype.card V) (r ^ j) (σ v))).ncard : ℝ) ≤
      ((r : ℝ) - 1) / 2 * ((Fintype.card V : ℝ) ^ 2 / (r : ℝ) ^ j) +
        (Fintype.card V : ℝ) / 2 := by
  classical
  let n := Fintype.card V
  by_cases hn0 : n = 0
  · have : IsEmpty V := Fintype.card_eq_zero_iff.mp hn0
    have hempty : betweenBlockPairs r
        (fun v ↦ quantileBucket n (r ^ j) (σ v)) = ∅ := Set.eq_empty_of_isEmpty _
    change ((betweenBlockPairs r (fun v ↦ quantileBucket n (r ^ j) (σ v))).ncard : ℝ) ≤ _ ∧
      ((betweenBlockPairs r (fun v ↦ quantileBucket n (r ^ j) (σ v))).ncard : ℝ) ≤ _
    rw [hempty, Set.ncard_empty]
    simp
  have hn : 0 < n := Nat.pos_of_ne_zero hn0
  let φ : V → ℕ := fun v ↦ quantileBucket n (r ^ j) (σ v)
  let B : ℕ → Finset V := fun b ↦ Finset.univ.filter fun v ↦ φ v / r = b
  let S : ℕ → ℕ → Finset V := fun b a ↦ Finset.univ.filter fun v ↦ φ v = b * r + a
  have hφ_lt : ∀ v, φ v < r ^ j := fun v ↦ quantileBucket_lt (σ v).isLt (pow_pos (by omega) j)
  have hj_eq : j = (j - 1) + 1 := by omega
  have hdiv_lt : ∀ v, φ v / r < r ^ (j - 1) := fun v ↦ by
    rw [Nat.div_lt_iff_lt_mul (by omega)]
    calc φ v < r ^ j := hφ_lt v
      _ = r ^ (j - 1) * r := by conv_lhs => rw [hj_eq, pow_succ]
  have hsum_B : ∑ b ∈ Finset.range (r ^ (j - 1)), (#(B b) : ℝ) = (n : ℝ) := by
    have hnat : ∑ b ∈ Finset.range (r ^ (j - 1)), #(B b) = n := by
      rw [← Finset.card_biUnion]
      · have huniv : (Finset.range (r ^ (j - 1))).biUnion B = Finset.univ := by
          ext v
          simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, Finset.mem_univ,
            true_and, iff_true, B]
          exact ⟨φ v / r, hdiv_lt v, rfl⟩
        rw [huniv, Finset.card_univ]
      · intro b₁ _ b₂ _ hne
        exact Finset.disjoint_left.mpr fun v hv1 hv2 ↦ hne <| by
          rw [← (Finset.mem_filter.mp hv1).2, (Finset.mem_filter.mp hv2).2]
    exact_mod_cast hnat
  have hB_le : ∀ b, (#(B b) : ℝ) ≤ (n : ℝ) / (r : ℝ) ^ (j - 1) + 1 := fun b ↦ by
    have heq : B b = ({v : V | quantileBucket n (r ^ (j - 1)) (σ v) = b}).toFinset := by
      ext v
      simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_toFinset,
        Set.mem_ofPred_eq]
      have hdiv : φ v / r = quantileBucket n (r ^ (j - 1)) (σ v) := by
        dsimp only [φ]
        conv_lhs => rw [hj_eq]
        exact quantileBucket_pow_succ_div (by omega) (j - 1) (σ v)
      rw [hdiv]
    rw [heq, ← Set.ncard_eq_toFinset_card']
    simpa [n] using ncard_quantileBucket_comp_eq_le_real (r ^ (j - 1)) hn
      (pow_pos (by omega) (j - 1)) σ b
  have h_identity : 2 * ((betweenBlockPairs r φ).ncard : ℝ) =
      ∑ b ∈ Finset.range (r ^ (j - 1)),
        ((#(B b) : ℝ) ^ 2 - ∑ a ∈ Finset.range r, (#(S b a) : ℝ) ^ 2) := by
    have h_pair_sum : (betweenBlockPairs r φ).ncard =
        ∑ b ∈ Finset.range (r ^ (j - 1)), #((B b ×ˢ B b).filter fun p ↦ φ p.1 < φ p.2) := by
      let Pfin := (Finset.univ : Finset (V × V)).filter fun p ↦ p ∈ betweenBlockPairs r φ
      have hP_ncard : (betweenBlockPairs r φ).ncard = #Pfin := by
        rw [← Set.ncard_coe_finset Pfin]
        congr 1; ext p; simp [Pfin]
      rw [hP_ncard, ← Finset.card_biUnion]
      · congr 1; ext ⟨u, v⟩
        simp only [Pfin, Finset.mem_filter, Finset.mem_univ, true_and, mem_betweenBlockPairs_iff,
          Finset.mem_biUnion, Finset.mem_range, Finset.mem_product, B]
        constructor
        · rintro ⟨hdiv, hlt⟩
          exact ⟨φ u / r, hdiv_lt u, ⟨rfl, hdiv.symm⟩, hlt⟩
        · rintro ⟨b, _, ⟨⟨hu, hv⟩, hlt⟩⟩
          exact ⟨hu.trans hv.symm, hlt⟩
      · intro b₁ _ b₂ _ hne
        exact Finset.disjoint_left.mpr fun ⟨u, v⟩ h1 h2 ↦ hne <| by
          have h1' := (Finset.mem_product.mp (Finset.mem_filter.mp h1).1).1
          have h2' := (Finset.mem_product.mp (Finset.mem_filter.mp h2).1).1
          exact (Finset.mem_filter.mp h1').2.symm.trans (Finset.mem_filter.mp h2').2
    have h_block (b : ℕ) :
        2 * #((B b ×ˢ B b).filter fun p ↦ φ p.1 < φ p.2) +
          ∑ a ∈ Finset.range r, #(S b a) ^ 2 = #(B b) ^ 2 := by
      let L1 := (B b ×ˢ B b).filter fun p ↦ φ p.1 < φ p.2
      let L2 := (B b ×ˢ B b).filter fun p ↦ φ p.2 < φ p.1
      let Eqset := (B b ×ˢ B b).filter fun p ↦ φ p.1 = φ p.2
      have hL2_card : #L2 = #L1 := Finset.card_bij (fun p _ ↦ (p.2, p.1))
        (fun p hp ↦ by
          simp only [L1, L2, Finset.mem_filter, Finset.mem_product] at hp ⊢
          exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩)
        (fun _ _ _ _ h ↦ Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1)
        (fun p hp ↦ ⟨(p.2, p.1), by
          simp only [L1, L2, Finset.mem_filter, Finset.mem_product] at hp ⊢
          exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩, rfl⟩)
      have hEq_card : #Eqset = ∑ a ∈ Finset.range r, #(S b a) ^ 2 := by
        have hbi : Eqset = (Finset.range r).biUnion (fun a ↦ S b a ×ˢ S b a) := by
          ext ⟨u, v⟩
          simp only [Eqset, Finset.mem_filter, Finset.mem_product, B, Finset.mem_univ, true_and,
            Finset.mem_biUnion, Finset.mem_range, S]
          constructor
          · rintro ⟨⟨hu, hv⟩, heq⟩
            refine ⟨φ u % r, Nat.mod_lt _ (by omega), ?_, ?_⟩
            · rw [← hu, Nat.div_add_mod']
            · rw [← heq, ← hu, Nat.div_add_mod']
          · rintro ⟨a, ha, hu, hv⟩
            have hdivu : φ u / r = b := by
              rw [hu, add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt ha,
                zero_add]
            have hdivv : φ v / r = b := by
              rw [hv, add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt ha,
                zero_add]
            exact ⟨⟨hdivu, hdivv⟩, hu.trans hv.symm⟩
        rw [hbi, Finset.card_biUnion]
        · refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [Finset.card_product, ← sq]
        · intro a₁ _ a₂ _ hne
          exact Finset.disjoint_left.mpr fun ⟨u, _⟩ h1 h2 ↦ hne <| by
            have hu1 := (Finset.mem_filter.mp (Finset.mem_product.mp h1).1).2
            have hu2 := (Finset.mem_filter.mp (Finset.mem_product.mp h2).1).2
            omega
      have hpart : #(B b ×ˢ B b) = #L1 + #L2 + #Eqset := by
        have h12 : Disjoint L1 L2 := Finset.disjoint_left.mpr fun p h1 h2 ↦
          lt_asymm (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
        have h123 : Disjoint (L1 ∪ L2) Eqset := Finset.disjoint_left.mpr fun p h12 h3 ↦ by
          have heq := (Finset.mem_filter.mp h3).2
          rcases Finset.mem_union.mp h12 with h1 | h2
          · exact ne_of_lt (Finset.mem_filter.mp h1).2 heq
          · exact ne_of_gt (Finset.mem_filter.mp h2).2 heq
        have hunion : L1 ∪ L2 ∪ Eqset = B b ×ˢ B b := by
          ext p
          simp only [Finset.mem_union, Finset.mem_filter, L1, L2, Eqset]
          constructor
          · rintro ((h | h) | h) <;> exact h.1
          · intro hp
            rcases lt_trichotomy (φ p.1) (φ p.2) with h | h | h
            · exact .inl (.inl ⟨hp, h⟩)
            · exact .inr ⟨hp, h⟩
            · exact .inl (.inr ⟨hp, h⟩)
        rw [← hunion, Finset.card_union_of_disjoint h123, Finset.card_union_of_disjoint h12]
      rw [Finset.card_product, ← sq] at hpart
      dsimp only [L1] at hpart hL2_card
      omega
    have h_sum_real : ∀ b,
        2 * (#((B b ×ˢ B b).filter fun p ↦ φ p.1 < φ p.2) : ℝ) =
          (#(B b) : ℝ) ^ 2 - ∑ a ∈ Finset.range r, (#(S b a) : ℝ) ^ 2 := fun b ↦ by
      have hnat : (2 * #((B b ×ˢ B b).filter fun p ↦ φ p.1 < φ p.2) +
          ∑ a ∈ Finset.range r, #(S b a) ^ 2 : ℕ) = #(B b) ^ 2 := h_block b
      have hreal : ((2 * #((B b ×ˢ B b).filter fun p ↦ φ p.1 < φ p.2) +
          ∑ a ∈ Finset.range r, #(S b a) ^ 2 : ℕ) : ℝ) = (#(B b) ^ 2 : ℕ) := by
        exact_mod_cast hnat
      push_cast at hreal
      linarith
    rw [h_pair_sum, Nat.cast_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ ↦ h_sum_real b
  have h_cs (b : ℕ) :
      (#(B b) : ℝ) ^ 2 / (r : ℝ) ≤ ∑ a ∈ Finset.range r, (#(S b a) : ℝ) ^ 2 := by
    have hsum_S : ∑ a ∈ Finset.range r, (#(S b a) : ℝ) = (#(B b) : ℝ) := by
      have hnat : ∑ a ∈ Finset.range r, #(S b a) = #(B b) := by
        rw [← Finset.card_biUnion]
        · congr 1; ext v
          simp only [Finset.mem_biUnion, Finset.mem_range, S, Finset.mem_filter, Finset.mem_univ,
            true_and, B]
          constructor
          · rintro ⟨a, ha, huv⟩
            rw [huv, add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt ha, zero_add]
          · intro hdiv
            refine ⟨φ v % r, Nat.mod_lt _ (by omega), ?_⟩
            rw [← hdiv, mul_comm (φ v / r) r, Nat.div_add_mod]
        · intro a₁ _ a₂ _ hne
          exact Finset.disjoint_left.mpr fun v h1 h2 ↦ hne <| by
            have hv1 := (Finset.mem_filter.mp h1).2
            have hv2 := (Finset.mem_filter.mp h2).2
            omega
      exact_mod_cast hnat
    have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.range r) (f := fun a ↦ (#(S b a) : ℝ))
    rw [hsum_S, Finset.card_range] at hcs
    rw [div_le_iff₀ (Nat.cast_pos.mpr (by omega) : (0 : ℝ) < (r : ℝ)), mul_comm]
    exact hcs
  have h_bound_two : 2 * ((betweenBlockPairs r φ).ncard : ℝ) ≤
      ((r : ℝ) - 1) / (r : ℝ) * (((n : ℝ) / (r : ℝ) ^ (j - 1) + 1) * (n : ℝ)) := by
    have h1 : 2 * ((betweenBlockPairs r φ).ncard : ℝ) ≤
        ∑ b ∈ Finset.range (r ^ (j - 1)), (((r : ℝ) - 1) / (r : ℝ) * (#(B b) : ℝ) ^ 2) := by
      rw [h_identity]
      refine Finset.sum_le_sum fun b _ ↦ ?_
      have hcs := h_cs b
      have hrpos : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have halg (a : ℝ) : a - a / (r : ℝ) = ((r : ℝ) - 1) / (r : ℝ) * a := by
        field_simp
      calc (#(B b) : ℝ) ^ 2 - ∑ a ∈ Finset.range r, (#(S b a) : ℝ) ^ 2
          ≤ (#(B b) : ℝ) ^ 2 - (#(B b) : ℝ) ^ 2 / (r : ℝ) := by linarith
        _ = ((r : ℝ) - 1) / (r : ℝ) * (#(B b) : ℝ) ^ 2 := halg _
    have h2 : ∑ b ∈ Finset.range (r ^ (j - 1)), (#(B b) : ℝ) ^ 2 ≤
        ((n : ℝ) / (r : ℝ) ^ (j - 1) + 1) * (n : ℝ) := by
      calc ∑ b ∈ Finset.range (r ^ (j - 1)), (#(B b) : ℝ) ^ 2
          ≤ ∑ b ∈ Finset.range (r ^ (j - 1)), ((n : ℝ) / (r : ℝ) ^ (j - 1) + 1) * (#(B b) : ℝ) := by
              refine Finset.sum_le_sum fun b _ ↦ ?_
              rw [sq]
              exact mul_le_mul_of_nonneg_right (hB_le b) (Nat.cast_nonneg _)
        _ = ((n : ℝ) / (r : ℝ) ^ (j - 1) + 1) * ∑ b ∈ Finset.range (r ^ (j - 1)), (#(B b) : ℝ) := by
              rw [← Finset.mul_sum]
        _ = ((n : ℝ) / (r : ℝ) ^ (j - 1) + 1) * (n : ℝ) := by rw [hsum_B]
    rw [← Finset.mul_sum] at h1
    have hr_sub : (0 : ℝ) ≤ ((r : ℝ) - 1) / (r : ℝ) := by
      have : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (by omega : 1 ≤ r)
      positivity
    exact h1.trans (mul_le_mul_of_nonneg_left h2 hr_sub)
  have hr_ne : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hrpow : (r : ℝ) ^ j = (r : ℝ) ^ (j - 1) * (r : ℝ) := by
    have hnat : r ^ j = r ^ (j - 1) * r := by conv_lhs => rw [hj_eq, pow_succ]
    exact_mod_cast hnat
  have hmain : ((betweenBlockPairs r φ).ncard : ℝ) ≤
      ((r : ℝ) - 1) / 2 * ((n : ℝ) ^ 2 / (r : ℝ) ^ j) +
        ((r : ℝ) - 1) / (2 * (r : ℝ)) * (n : ℝ) := by
    have hrjm1 : (r : ℝ) ^ (j - 1) ≠ 0 := pow_ne_zero _ hr_ne
    have hcalc : (((r : ℝ) - 1) / (r : ℝ) * (((n : ℝ) / (r : ℝ) ^ (j - 1) + 1) * (n : ℝ))) / 2 =
        ((r : ℝ) - 1) / 2 * ((n : ℝ) ^ 2 / (r : ℝ) ^ j) +
          ((r : ℝ) - 1) / (2 * (r : ℝ)) * (n : ℝ) := by
      rw [hrpow]
      field_simp
    have hhalf : ((betweenBlockPairs r φ).ncard : ℝ) ≤
        (((r : ℝ) - 1) / (r : ℝ) * (((n : ℝ) / (r : ℝ) ^ (j - 1) + 1) * (n : ℝ))) / 2 := by
      linarith [h_bound_two]
    exact hhalf.trans_eq hcalc
  refine ⟨hmain, hmain.trans ?_⟩
  have hr1 : ((r : ℝ) - 1) / (2 * (r : ℝ)) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (mul_pos two_pos (Nat.cast_pos.mpr (by omega))) two_pos]
    linarith
  change ((r : ℝ) - 1) / 2 * ((n : ℝ) ^ 2 / (r : ℝ) ^ j) +
      ((r : ℝ) - 1) / (2 * (r : ℝ)) * (n : ℝ) ≤
    ((r : ℝ) - 1) / 2 * ((n : ℝ) ^ 2 / (r : ℝ) ^ j) + (n : ℝ) / 2
  nlinarith [show (0 : ℝ) ≤ (n : ℝ) from Nat.cast_nonneg _]

/-- **Residual pair-set cardinality bound**: for `r ≥ 2`, `L ≥ 1`, and any bijection
`σ : V ≃ Fin (Fintype.card V)`, `|R(σ, φ_L)| ≤ n ^ 2 / (2 * r ^ L)`. -/
theorem ncard_residualPairs_le {V : Type*} [Fintype V]
    {r L : ℕ} (hr : 2 ≤ r) (σ : V ≃ Fin (Fintype.card V)) :
    ((residualPairs (fun v ↦ (σ v : ℕ))
        (fun v ↦ quantileBucket (Fintype.card V) (r ^ L) (σ v))).ncard : ℝ) ≤
      (Fintype.card V : ℝ) ^ 2 / (2 * (r : ℝ) ^ L) := by
  classical
  let n := Fintype.card V
  by_cases hn0 : n = 0
  · have : IsEmpty V := Fintype.card_eq_zero_iff.mp hn0
    have hempty : residualPairs (fun v ↦ (σ v : ℕ))
        (fun v ↦ quantileBucket n (r ^ L) (σ v)) = ∅ := Set.eq_empty_of_isEmpty _
    change ((residualPairs (fun v ↦ (σ v : ℕ))
        (fun v ↦ quantileBucket n (r ^ L) (σ v))).ncard : ℝ) ≤ _
    rw [hempty, Set.ncard_empty]
    simp
  have hn : 0 < n := Nat.pos_of_ne_zero hn0
  let φ : V → ℕ := fun v ↦ quantileBucket n (r ^ L) (σ v)
  let F : ℕ → Finset V := fun c ↦ Finset.univ.filter fun v ↦ φ v = c
  have hφ_lt : ∀ v, φ v < r ^ L := fun v ↦ quantileBucket_lt (σ v).isLt (pow_pos (by omega) L)
  have hsum_F : ∑ c ∈ Finset.range (r ^ L), (#(F c) : ℝ) = (n : ℝ) := by
    have hnat : ∑ c ∈ Finset.range (r ^ L), #(F c) = n := by
      rw [← Finset.card_biUnion]
      · have huniv : (Finset.range (r ^ L)).biUnion F = Finset.univ := by
          ext v
          simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, Finset.mem_univ,
            true_and, iff_true, F]
          exact ⟨φ v, hφ_lt v, rfl⟩
        rw [huniv, Finset.card_univ]
      · intro c₁ _ c₂ _ hne
        exact Finset.disjoint_left.mpr fun v hv1 hv2 ↦ hne <| by
          rw [← (Finset.mem_filter.mp hv1).2, (Finset.mem_filter.mp hv2).2]
    exact_mod_cast hnat
  have hF_le : ∀ c, (#(F c) : ℝ) ≤ (n : ℝ) / (r : ℝ) ^ L + 1 := fun c ↦ by
    have heq : F c = ({v : V | φ v = c}).toFinset := by
      ext v; simp [F]
    rw [heq, ← Set.ncard_eq_toFinset_card']
    simpa [n, φ] using ncard_quantileBucket_comp_eq_le_real (r ^ L) hn (pow_pos (by omega) L) σ c
  have h_identity : 2 * ((residualPairs (fun v ↦ (σ v : ℕ)) φ).ncard : ℝ) + (n : ℝ) =
      ∑ c ∈ Finset.range (r ^ L), (#(F c) : ℝ) ^ 2 := by
    have h_pair_sum : (residualPairs (fun v ↦ (σ v : ℕ)) φ).ncard =
        ∑ c ∈ Finset.range (r ^ L),
          #((F c ×ˢ F c).filter fun p ↦ (σ p.1 : ℕ) < (σ p.2 : ℕ)) := by
      let Rfin := (Finset.univ : Finset (V × V)).filter fun p ↦
        p ∈ residualPairs (fun v ↦ (σ v : ℕ)) φ
      have hR_ncard : (residualPairs (fun v ↦ (σ v : ℕ)) φ).ncard = #Rfin := by
        rw [← Set.ncard_coe_finset Rfin]
        congr 1; ext p; simp [Rfin]
      rw [hR_ncard, ← Finset.card_biUnion]
      · congr 1; ext ⟨u, v⟩
        simp only [Rfin, Finset.mem_filter, Finset.mem_univ, true_and, mem_residualPairs_iff,
          Finset.mem_biUnion, Finset.mem_range, Finset.mem_product, F]
        constructor
        · rintro ⟨hlt, heq⟩
          exact ⟨φ u, hφ_lt u, ⟨rfl, heq.symm⟩, hlt⟩
        · rintro ⟨c, _, ⟨⟨hu, hv⟩, hlt⟩⟩
          exact ⟨hlt, hu.trans hv.symm⟩
      · intro c₁ _ c₂ _ hne
        exact Finset.disjoint_left.mpr fun ⟨u, v⟩ h1 h2 ↦ hne <| by
          have h1' := (Finset.mem_product.mp (Finset.mem_filter.mp h1).1).1
          have h2' := (Finset.mem_product.mp (Finset.mem_filter.mp h2).1).1
          exact (Finset.mem_filter.mp h1').2.symm.trans (Finset.mem_filter.mp h2').2
    have h_block (c : ℕ) :
        2 * #((F c ×ˢ F c).filter fun p ↦ (σ p.1 : ℕ) < (σ p.2 : ℕ)) + #(F c) = #(F c) ^ 2 := by
      let L1 := (F c ×ˢ F c).filter fun p ↦ (σ p.1 : ℕ) < (σ p.2 : ℕ)
      let L2 := (F c ×ˢ F c).filter fun p ↦ (σ p.2 : ℕ) < (σ p.1 : ℕ)
      let Diag := (F c ×ˢ F c).filter fun p ↦ p.1 = p.2
      have hL2_card : #L2 = #L1 := Finset.card_bij (fun p _ ↦ (p.2, p.1))
        (fun p hp ↦ by
          simp only [L1, L2, Finset.mem_filter, Finset.mem_product] at hp ⊢
          exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩)
        (fun _ _ _ _ h ↦ Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1)
        (fun p hp ↦ ⟨(p.2, p.1), by
          simp only [L1, L2, Finset.mem_filter, Finset.mem_product] at hp ⊢
          exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩, rfl⟩)
      have hDiag_card : #Diag = #(F c) := Finset.card_bij (fun p _ ↦ p.1)
        (fun p hp ↦ (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1)
        (fun p₁ hp₁ p₂ hp₂ h ↦ by
          have e1 := (Finset.mem_filter.mp hp₁).2
          have e2 := (Finset.mem_filter.mp hp₂).2
          exact Prod.ext h (e1.symm.trans (h.trans e2)))
        (fun v hv ↦ ⟨(v, v), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hv, hv⟩, rfl⟩, rfl⟩)
      have hpart : #(F c ×ˢ F c) = #L1 + #L2 + #Diag := by
        have h12 : Disjoint L1 L2 := Finset.disjoint_left.mpr fun p h1 h2 ↦
          lt_asymm (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
        have h123 : Disjoint (L1 ∪ L2) Diag := Finset.disjoint_left.mpr fun p h12 h3 ↦ by
          have heq := (Finset.mem_filter.mp h3).2
          rcases Finset.mem_union.mp h12 with h1 | h2
          · exact ne_of_lt (Finset.mem_filter.mp h1).2 (by rw [heq])
          · exact ne_of_gt (Finset.mem_filter.mp h2).2 (by rw [heq])
        have hunion : L1 ∪ L2 ∪ Diag = F c ×ˢ F c := by
          ext p
          simp only [Finset.mem_union, Finset.mem_filter, L1, L2, Diag]
          constructor
          · rintro ((h | h) | h) <;> exact h.1
          · intro hp
            rcases lt_trichotomy (σ p.1 : ℕ) (σ p.2 : ℕ) with h | h | h
            · exact .inl (.inl ⟨hp, h⟩)
            · exact .inr ⟨hp, σ.injective (Fin.ext h)⟩
            · exact .inl (.inr ⟨hp, h⟩)
        rw [← hunion, Finset.card_union_of_disjoint h123, Finset.card_union_of_disjoint h12]
      rw [Finset.card_product, ← sq] at hpart
      dsimp only [L1] at hpart hL2_card
      omega
    have h_sum_real : 2 * ((residualPairs (fun v ↦ (σ v : ℕ)) φ).ncard : ℝ) +
        ∑ c ∈ Finset.range (r ^ L), (#(F c) : ℝ) =
        ∑ c ∈ Finset.range (r ^ L), (#(F c) : ℝ) ^ 2 := by
      rw [h_pair_sum, Nat.cast_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      exact_mod_cast h_block c
    rwa [hsum_F] at h_sum_real
  have hsum_sq : ∑ c ∈ Finset.range (r ^ L), (#(F c) : ℝ) ^ 2 ≤
      ((n : ℝ) / (r : ℝ) ^ L + 1) * (n : ℝ) := by
    calc ∑ c ∈ Finset.range (r ^ L), (#(F c) : ℝ) ^ 2
        ≤ ∑ c ∈ Finset.range (r ^ L), ((n : ℝ) / (r : ℝ) ^ L + 1) * (#(F c) : ℝ) := by
            refine Finset.sum_le_sum fun c _ ↦ ?_
            rw [sq]
            exact mul_le_mul_of_nonneg_right (hF_le c) (Nat.cast_nonneg _)
      _ = ((n : ℝ) / (r : ℝ) ^ L + 1) * ∑ c ∈ Finset.range (r ^ L), (#(F c) : ℝ) := by
            rw [← Finset.mul_sum]
      _ = ((n : ℝ) / (r : ℝ) ^ L + 1) * (n : ℝ) := by rw [hsum_F]
  have hcalc : ((n : ℝ) / (r : ℝ) ^ L + 1) * (n : ℝ) - (n : ℝ) =
      (n : ℝ) ^ 2 / (r : ℝ) ^ L := by ring
  have htwo : 2 * ((residualPairs (fun v ↦ (σ v : ℕ)) φ).ncard : ℝ) ≤
      (n : ℝ) ^ 2 / (r : ℝ) ^ L := by
    linarith [h_identity, hsum_sq, hcalc]
  have hres : ((residualPairs (fun v ↦ (σ v : ℕ)) φ).ncard : ℝ) ≤
      (n : ℝ) ^ 2 / (2 * (r : ℝ) ^ L) := by
    rw [show (n : ℝ) ^ 2 / (2 * (r : ℝ) ^ L) = ((n : ℝ) ^ 2 / (r : ℝ) ^ L) / 2 by ring]
    linarith [htwo]
  exact hres

end HierarchicalPartition

end Digraph

end PaperLib
