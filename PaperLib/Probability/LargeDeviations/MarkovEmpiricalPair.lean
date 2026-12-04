module

public import PaperLib.Probability.LargeDeviations.MarkovEmpirical
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp

import PaperLib.Probability.LargeDeviations.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import TauCeti.Data.EReal.Operations

/-!
# Whittle's Bound and Empirical Pair Large Deviation Principle for Markov Chains

Following Dembo and Zeitouni, *Large Deviations Techniques and Applications*, 2nd ed. (Springer,
1998), Section 3.1 (Lemma 3.1.13 / Theorem 3.1.13), this module establishes Whittle's non-asymptotic
pair-count upper bound and the full empirical pair large deviation principle for finite-state
irreducible Markov chains under standard Lean axioms:

1. **Whittle's Pair-Count Upper Bound**: `ProbabilityTheory.whittle_pair_empirical_upper_bound`,
   bounding the pushforward probability of any set `Γ : Set (α × α → ℝ)` under
   `markovPairEmpirical n` by `|α| * (n + 2) ^ |α|² * exp (-(n + 1) * inf_{Q ∈ Γ} D_cond(Q ‖ P))`
   via auxiliary pair-count transition matrices `R_Q`.
2. **Empirical Pair Large Deviation Principle (Dembo–Zeitouni Theorem 3.1.13)**:
   `ProbabilityTheory.hasLDP_markovPairEmpirical`, establishing the full `HasLDP` at speed
   `(n + 1)⁻¹` with good rate function `ProbabilityTheory.markovPairRate P` for any irreducible
   row-stochastic transition matrix `P` and arbitrary initial probability law `ν₀`, combining
   compactness of shift-balance defect layers with Radon–Nikodym tilting on irreducible convex
   perturbations.

## Main declarations

- `ProbabilityTheory.whittle_pair_empirical_upper_bound`
- `ProbabilityTheory.hasLDP_markovPairEmpirical`
-/

public section

namespace ProbabilityTheory

open Filter Matrix MeasureTheory TauCeti.Probability Topology
open scoped BigOperators ENNReal NNReal

/-! ### 1. Prefix pair counts, word factorization, and Whittle's upper bound -/

section WhittleBound

variable {α : Type*}

private def prefixWord (n : ℕ) (ω : ℕ → α) : Fin (n + 2) → α :=
  fun k ↦ ω k.1

private lemma prefixWord_eq (n : ℕ) :
    prefixWord (α := α) n = fun ω (k : Fin (n + 2)) ↦ ω k.1 :=
  rfl

private lemma measurable_prefixWord [MeasurableSpace α] (n : ℕ) :
    Measurable (prefixWord (α := α) n) :=
  measurable_pi_iff.mpr fun k ↦ measurable_pi_apply k.1

private def wordPairCount [DecidableEq α] (n : ℕ) (w : Fin (n + 2) → α) : α × α → ℕ :=
  fun q ↦ (Finset.univ.filter fun k : Fin (n + 1) ↦ (w k.castSucc, w k.succ) = q).card

private noncomputable def wordPairEmpirical [DecidableEq α] (n : ℕ) (w : Fin (n + 2) → α) :
    α × α → ℝ :=
  fun q ↦ ((n + 1 : ℝ))⁻¹ * (wordPairCount n w q : ℝ)

private lemma markovPairEmpirical_eq_wordPairEmpirical_comp [DecidableEq α] (n : ℕ) (ω : ℕ → α) :
    markovPairEmpirical n ω = wordPairEmpirical n (prefixWord n ω) := by
  ext q
  simp only [markovPairEmpirical_apply, wordPairEmpirical, wordPairCount]
  congr 1
  rw [Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases h : (ω k.1, ω (k.1 + 1)) = q
  · have h' : (prefixWord n ω k.castSucc, prefixWord n ω k.succ) = q := by
      simpa [prefixWord, Fin.val_castSucc, Fin.val_succ] using h
    simp [h, h']
  · have h' : (prefixWord n ω k.castSucc, prefixWord n ω k.succ) ≠ q := by
      simpa [prefixWord, Fin.val_castSucc, Fin.val_succ] using h
    simp [h, h']

private lemma map_markovPairEmpirical_eq_map_wordPairEmpirical [Fintype α] [DecidableEq α]
    [MeasurableSpace α] [DiscreteMeasurableSpace α] {P : Matrix α α ℝ}
    (hP : P ∈ Matrix.rowStochastic ℝ α) (ν₀ : Measure α) (n : ℕ) :
    (markovChainLaw ν₀ (markovTransitionKernel hP)).map (markovPairEmpirical n) =
      ((markovChainLaw ν₀ (markovTransitionKernel hP)).map (prefixWord n)).map
        (wordPairEmpirical n) := by
  have heq : markovPairEmpirical (α := α) n = wordPairEmpirical n ∘ prefixWord n :=
    funext (markovPairEmpirical_eq_wordPairEmpirical_comp n)
  rw [heq, ← Measure.map_map (measurable_of_countable (f := wordPairEmpirical n))
    (measurable_prefixWord n)]

private lemma sum_wordPairCount [Fintype α] [DecidableEq α] (n : ℕ) (w : Fin (n + 2) → α) :
    ∑ q : α × α, wordPairCount n w q = n + 1 := by
  have h := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin (n + 1))))
    (t := (Finset.univ : Finset (α × α)))
    (f := fun k : Fin (n + 1) ↦ (w k.castSucc, w k.succ)) (fun _ _ ↦ Finset.mem_univ _)
  simpa [wordPairCount, Finset.card_univ, Fintype.card_fin] using h.symm

private lemma wordPairCount_le_succ [DecidableEq α] (n : ℕ) (w : Fin (n + 2) → α)
    (q : α × α) : wordPairCount n w q ≤ n + 1 := by
  have h := Finset.card_filter_le (Finset.univ : Finset (Fin (n + 1)))
    (fun k : Fin (n + 1) ↦ (w k.castSucc, w k.succ) = q)
  simpa [wordPairCount, Finset.card_univ, Fintype.card_fin] using h

private lemma wordPairCount_eq_of_wordPairEmpirical_eq [DecidableEq α] {n : ℕ}
    {w₁ w₂ : Fin (n + 2) → α} (h : wordPairEmpirical n w₁ = wordPairEmpirical n w₂) :
    wordPairCount n w₁ = wordPairCount n w₂ := by
  ext q
  have hq := congrFun h q
  simp only [wordPairEmpirical] at hq
  exact Nat.cast_injective (mul_left_cancel₀ (inv_ne_zero (by positivity : (n + 1 : ℝ) ≠ 0)) hq)

private lemma prod_wordPairCount [Fintype α] [DecidableEq α] {M : Type*} [CommMonoid M]
    (n : ℕ) (w : Fin (n + 2) → α) (g : α × α → M) :
    ∏ k : Fin (n + 1), g (w k.castSucc, w k.succ) =
      ∏ q : α × α, g q ^ wordPairCount n w q := by
  symm
  calc ∏ q : α × α, g q ^ wordPairCount n w q
      = ∏ q : α × α, ∏ _k ∈ Finset.univ.filter (fun k : Fin (n + 1) ↦
          (w k.castSucc, w k.succ) = q), g q := by
          refine Finset.prod_congr rfl fun q _ ↦ ?_
          rw [Finset.prod_const, wordPairCount]
    _ = ∏ k : Fin (n + 1), g (w k.castSucc, w k.succ) :=
          Finset.prod_fiberwise' Finset.univ (fun k : Fin (n + 1) ↦ (w k.castSucc, w k.succ)) g

private noncomputable def pairCountMatrix [Fintype α] [DecidableEq α] (N : α × α → ℕ) :
    Matrix α α ℝ :=
  Matrix.of fun a b ↦
    if 0 < ∑ c : α, N (a, c) then (N (a, b) : ℝ) / (∑ c : α, N (a, c) : ℝ)
    else if a = b then 1 else 0

private lemma pairCountMatrix_mem_rowStochastic [Fintype α] [DecidableEq α] (N : α × α → ℕ) :
    pairCountMatrix N ∈ Matrix.rowStochastic ℝ α := by
  rw [Matrix.mem_rowStochastic]
  refine ⟨fun a b ↦ ?_, ?_⟩
  · dsimp only [pairCountMatrix, Matrix.of_apply]
    split_ifs <;> positivity
  · ext a
    rw [Matrix.mulVec_apply_eq_sum]
    dsimp only [pairCountMatrix, Matrix.of_apply, Pi.one_apply]
    simp only [mul_one]
    by_cases ha : 0 < ∑ c : α, N (a, c)
    · simp only [ite_eq_left ha]
      rw [← Finset.sum_div, ← Nat.cast_sum, div_self (Nat.cast_ne_zero (R := ℝ).mpr ha.ne')]
    · simp only [ite_eq_right ha, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

private lemma pairCountMatrix_apply_of_pos [Fintype α] [DecidableEq α] (N : α × α → ℕ)
    {a b : α} (h : 0 < N (a, b)) :
    pairCountMatrix N a b = (N (a, b) : ℝ) / (∑ c : α, N (a, c) : ℝ) := by
  have hout : 0 < ∑ c : α, N (a, c) :=
    h.trans_le (Finset.single_le_sum (f := fun c ↦ N (a, c))
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ b))
  simp [pairCountMatrix, hout]

private lemma prod_wordPairCount_eq_mul_exp [Fintype α] [DecidableEq α] {P : Matrix α α ℝ}
    {n : ℕ} (w₀ : Fin (n + 2) → α)
    (hsupp : ∀ a b : α, P a b ≤ 0 → wordPairEmpirical n w₀ (a, b) = 0) :
    ∏ q : α × α, P q.1 q.2 ^ wordPairCount n w₀ q =
      (∏ q : α × α, pairCountMatrix (wordPairCount n w₀) q.1 q.2 ^ wordPairCount n w₀ q) *
        Real.exp (-((n + 1 : ℝ) * ∑ q : α × α,
          if 0 < wordPairEmpirical n w₀ q then
            wordPairEmpirical n w₀ q * Real.log (wordPairEmpirical n w₀ q /
              ((∑ c : α, wordPairEmpirical n w₀ (q.1, c)) * P q.1 q.2))
          else 0)) := by
  set N := wordPairCount n w₀
  set Q₀ := wordPairEmpirical n w₀
  set R := pairCountMatrix N
  rw [Finset.mul_sum, ← Finset.sum_neg_distrib, Real.exp_sum, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun q _ ↦ ?_
  rcases Nat.eq_zero_or_pos (N q) with hN0 | hNpos
  · have hQ0 : Q₀ q = 0 := by
      dsimp [Q₀, wordPairEmpirical]
      rw [show wordPairCount n w₀ q = 0 from hN0]
      simp
    simp [hN0, hQ0]
  · have hQpos : 0 < Q₀ q := by
      simp only [Q₀, wordPairEmpirical]
      exact mul_pos (by positivity) (Nat.cast_pos.mpr hNpos)
    have hPpos : 0 < P q.1 q.2 := lt_of_not_ge fun hle ↦ hQpos.ne' (hsupp q.1 q.2 hle)
    have hR_apply : R q.1 q.2 = (N q : ℝ) / (∑ c : α, N (q.1, c) : ℝ) :=
      pairCountMatrix_apply_of_pos N hNpos
    have hout_pos : 0 < ∑ c : α, N (q.1, c) :=
      hNpos.trans_le (Finset.single_le_sum (f := fun c ↦ N (q.1, c))
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ q.2))
    have hRpos : 0 < R q.1 q.2 := by
      rw [hR_apply]
      exact div_pos (Nat.cast_pos.mpr hNpos) (by exact_mod_cast hout_pos)
    have hR_eq_Q : R q.1 q.2 = Q₀ q / (∑ c : α, Q₀ (q.1, c)) := by
      rw [hR_apply]
      simp only [Q₀, wordPairEmpirical, ← Finset.mul_sum]
      exact (mul_div_mul_left (N q : ℝ) (∑ c : α, (N (q.1, c) : ℝ))
        (inv_ne_zero (by positivity : (n + 1 : ℝ) ≠ 0))).symm
    have hr_pos : 0 < ∑ c : α, Q₀ (q.1, c) := by
      simp only [Q₀, wordPairEmpirical, ← Finset.mul_sum]
      exact mul_pos (by positivity) (by exact_mod_cast hout_pos)
    have hnQ : (n + 1 : ℝ) * Q₀ q = (N q : ℝ) := by
      simp only [Q₀, wordPairEmpirical]
      rw [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
    rw [ite_eq_left hQpos]
    have hneg_log : -((n + 1 : ℝ) * (Q₀ q *
        Real.log (Q₀ q / ((∑ c : α, Q₀ (q.1, c)) * P q.1 q.2)))) =
        (N q : ℝ) * Real.log (P q.1 q.2 / R q.1 q.2) := by
      have harg : (Q₀ q / ((∑ c : α, Q₀ (q.1, c)) * P q.1 q.2))⁻¹ = P q.1 q.2 / R q.1 q.2 := by
        rw [hR_eq_Q]
        field_simp [hQpos.ne', hr_pos.ne', hPpos.ne']
      rw [← mul_assoc, hnQ, ← mul_neg, ← Real.log_inv, harg]
    rw [hneg_log, Real.exp_nat_mul, Real.exp_log (div_pos hPpos hRpos), div_pow,
      mul_div_cancel₀ _ (pow_ne_zero _ hRpos.ne')]

private lemma isProbabilityMeasure_map_of_measurable {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : Ω → Ω'} (hf : Measurable f) : IsProbabilityMeasure (μ.map f) :=
  ⟨by rw [Measure.map_apply hf MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩

private lemma whittle_single_table_bound [Fintype α] [Nonempty α] [DecidableEq α]
    [MeasurableSpace α] [DiscreteMeasurableSpace α] {P : Matrix α α ℝ}
    (hP : P ∈ Matrix.rowStochastic ℝ α) (ν₀ : Measure α) [IsProbabilityMeasure ν₀]
    (n : ℕ) (Q : α × α → ℝ) (hQ : Q ∈ Set.range (wordPairEmpirical (α := α) n)) :
    ((markovChainLaw ν₀ (markovTransitionKernel hP)).map (prefixWord n))
        (wordPairEmpirical n ⁻¹' {Q}) ≤
      (Fintype.card α : ℝ≥0∞) *
        EReal.exp (-((n + 1 : ℝ) : EReal) * (markovPairCondDiv P Q : EReal)) := by
  obtain ⟨w₀, rfl⟩ := hQ
  set N : α × α → ℕ := wordPairCount n w₀
  set Q₀ : α × α → ℝ := wordPairEmpirical n w₀
  set S : Finset (Fin (n + 2) → α) :=
    Finset.univ.filter fun w : Fin (n + 2) → α ↦ wordPairEmpirical n w = Q₀
  have hS_pre : wordPairEmpirical n ⁻¹' {Q₀} = (S : Set (Fin (n + 2) → α)) := by
    ext w; simp [S, Q₀]
  have hμ_sum : ((markovChainLaw ν₀ (markovTransitionKernel hP)).map (prefixWord n))
      (wordPairEmpirical n ⁻¹' {Q₀}) =
      ∑ w ∈ S, ((markovChainLaw ν₀ (markovTransitionKernel hP)).map (prefixWord n)) {w} := by
    rw [hS_pre]
    have hunion : (S : Set (Fin (n + 2) → α)) = ⋃ w ∈ S, {w} := by ext w; simp
    rw [hunion, measure_biUnion_finset (fun _ _ _ _ hne ↦ Set.disjoint_singleton.mpr hne)
      (fun _ _ ↦ measurableSet_singleton _)]
  have hN_eq : ∀ w ∈ S, wordPairCount n w = N := fun w hw ↦
    wordPairCount_eq_of_wordPairEmpirical_eq (Finset.mem_filter.mp hw).2
  by_cases hsupp : ∀ a b : α, P a b ≤ 0 → Q₀ (a, b) = 0
  · have hQ₀_nonneg : ∀ q, 0 ≤ Q₀ q := fun q ↦
      mul_nonneg (by positivity) (Nat.cast_nonneg _)
    have hQ₀_sum : ∑ q : α × α, Q₀ q = 1 := by
      simp only [Q₀, wordPairEmpirical, ← Finset.mul_sum, ← Nat.cast_sum, sum_wordPairCount]
      push_cast
      exact inv_mul_cancel₀ (by positivity)
    set R : Matrix α α ℝ := pairCountMatrix N
    have hR : R ∈ Matrix.rowStochastic ℝ α := pairCountMatrix_mem_rowStochastic N
    let ν_unif : Measure α := markovInitMeasure (fun _ : α ↦ (Fintype.card α : ℝ)⁻¹)
    have hν_unif : IsProbabilityMeasure ν_unif :=
      isProbabilityMeasure_markovInitMeasure (fun _ ↦ by positivity) <| by
        simp [Finset.sum_const, Fintype.card_pos.ne']
    let μ_unif : Measure (Fin (n + 2) → α) :=
      (markovChainLaw ν_unif (markovTransitionKernel hR)).map (prefixWord n)
    have hμ_unif : IsProbabilityMeasure μ_unif :=
      isProbabilityMeasure_map_of_measurable (measurable_prefixWord n)
    set prodR : ℝ := ∏ q : α × α, R q.1 q.2 ^ N q
    have hprodR_nonneg : 0 ≤ prodR := Finset.prod_nonneg fun q _ ↦
      pow_nonneg (nonneg_of_mem_rowStochastic hR) _
    have hμ_unif_w : ∀ w ∈ S, μ_unif {w} =
        ENNReal.ofReal (Fintype.card α : ℝ)⁻¹ * ENNReal.ofReal prodR := by
      intro w hw
      have hcyl := markovChainLaw_markovTransitionKernel_prefix_succ_singleton hR ν_unif n w
      change ((markovChainLaw ν_unif (markovTransitionKernel hR)).map (prefixWord n)) {w} = _
      rw [prefixWord_eq, hcyl, markovInitMeasure_singleton,
        ← ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ nonneg_of_mem_rowStochastic hR,
        prod_wordPairCount n w (fun q ↦ R q.1 q.2), hN_eq w hw]
    have hcard_prodR : (S.card : ℝ≥0∞) * ENNReal.ofReal prodR ≤ Fintype.card α := by
      have hunif_le : (S.card : ℝ≥0∞) *
          (ENNReal.ofReal (Fintype.card α : ℝ)⁻¹ * ENNReal.ofReal prodR) ≤ 1 := by
        have hsum_unif : ∑ w ∈ S, μ_unif {w} ≤ 1 := by
          have hunion : (S : Set (Fin (n + 2) → α)) = ⋃ w ∈ S, {w} := by ext w; simp
          rw [← measure_biUnion_finset (fun _ _ _ _ hne ↦ Set.disjoint_singleton.mpr hne)
            (fun _ _ ↦ measurableSet_singleton _), ← hunion]
          exact (measure_mono (Set.subset_univ _)).trans_eq hμ_unif.measure_univ
        calc (S.card : ℝ≥0∞) *
              (ENNReal.ofReal (Fintype.card α : ℝ)⁻¹ * ENNReal.ofReal prodR)
            = ∑ _w ∈ S, (ENNReal.ofReal (Fintype.card α : ℝ)⁻¹ * ENNReal.ofReal prodR) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ = ∑ w ∈ S, μ_unif {w} := Finset.sum_congr rfl fun w hw ↦ (hμ_unif_w w hw).symm
          _ ≤ 1 := hsum_unif
      have hcard_inv : (Fintype.card α : ℝ≥0∞) * ENNReal.ofReal (Fintype.card α : ℝ)⁻¹ = 1 := by
        rw [ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr Fintype.card_pos), ENNReal.ofReal_natCast,
          ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_pos.ne')
            (ENNReal.natCast_ne_top _)]
      have hmul := mul_le_mul_of_nonneg_left hunif_le (bot_le (a := (Fintype.card α : ℝ≥0∞)))
      calc (S.card : ℝ≥0∞) * ENNReal.ofReal prodR
          = (S.card : ℝ≥0∞) * (((Fintype.card α : ℝ≥0∞) *
              ENNReal.ofReal (Fintype.card α : ℝ)⁻¹) * ENNReal.ofReal prodR) := by
              rw [hcard_inv, one_mul]
        _ = (Fintype.card α : ℝ≥0∞) *
              ((S.card : ℝ≥0∞) * (ENNReal.ofReal (Fintype.card α : ℝ)⁻¹ * ENNReal.ofReal prodR)) :=
              by ring
        _ ≤ (Fintype.card α : ℝ≥0∞) * 1 := hmul
        _ = Fintype.card α := mul_one _
    set D : ℝ := ∑ q : α × α,
      if 0 < Q₀ q then Q₀ q * Real.log (Q₀ q / ((∑ c : α, Q₀ (q.1, c)) * P q.1 q.2)) else 0
    have hD_nonneg : 0 ≤ D := by
      have hle : ∑ q : α × α, (Q₀ q - (∑ c : α, Q₀ (q.1, c)) * P q.1 q.2) ≤ D := by
        refine Finset.sum_le_sum fun q _ ↦ ?_
        rcases (hQ₀_nonneg q).eq_or_lt with hq0 | hq_pos
        · rw [← hq0, ite_eq_right (lt_irrefl (0 : ℝ)), zero_sub, neg_nonpos]
          exact mul_nonneg (Finset.sum_nonneg fun c _ ↦ hQ₀_nonneg (q.1, c))
            (nonneg_of_mem_rowStochastic hP)
        · rw [ite_eq_left hq_pos]
          have hP_pos : 0 < P q.1 q.2 := lt_of_not_ge fun hle ↦ hq_pos.ne' (hsupp q.1 q.2 hle)
          have hr_pos : 0 < ∑ c : α, Q₀ (q.1, c) :=
            hq_pos.trans_le
              (Finset.single_le_sum (fun c _ ↦ hQ₀_nonneg (q.1, c)) (Finset.mem_univ q.2))
          set d : ℝ := (∑ c : α, Q₀ (q.1, c)) * P q.1 q.2
          have hd_pos : 0 < d := mul_pos hr_pos hP_pos
          have hlog := Real.self_sub_one_le_mul_log (div_nonneg hq_pos.le hd_pos.le)
          have hmul := mul_le_mul_of_nonneg_left hlog hd_pos.le
          have h1 : d * (Q₀ q / d - 1) = Q₀ q - d := by field_simp [hd_pos.ne']
          have h2 : d * (Q₀ q / d * Real.log (Q₀ q / d)) = Q₀ q * Real.log (Q₀ q / d) := by
            field_simp [hd_pos.ne']
          linarith
      have h0 : ∑ q : α × α, (Q₀ q - (∑ c : α, Q₀ (q.1, c)) * P q.1 q.2) = 0 := by
        rw [Finset.sum_sub_distrib, hQ₀_sum, Fintype.sum_prod_type]
        have hrow : ∑ a : α, ∑ b : α, (∑ c : α, Q₀ (a, c)) * P a b = 1 := by
          calc ∑ a : α, ∑ b : α, (∑ c : α, Q₀ (a, c)) * P a b
              = ∑ a : α, (∑ c : α, Q₀ (a, c)) * ∑ b : α, P a b := by
                  refine Finset.sum_congr rfl fun a _ ↦ ?_
                  rw [← Finset.mul_sum]
            _ = ∑ a : α, ∑ c : α, Q₀ (a, c) := by
                  refine Finset.sum_congr rfl fun a _ ↦ ?_
                  rw [sum_row_of_mem_rowStochastic hP a, mul_one]
            _ = 1 := by simpa [Fintype.sum_prod_type] using hQ₀_sum
        rw [hrow, sub_self]
      linarith
    have hdiv_eq : markovPairCondDiv P Q₀ = ENNReal.ofReal D :=
      markovPairCondDiv_of_mem hQ₀_nonneg hQ₀_sum hsupp
    have hexp_eq : EReal.exp (-((n + 1 : ℝ) : EReal) * (markovPairCondDiv P Q₀ : EReal)) =
        ENNReal.ofReal (Real.exp (-((n + 1 : ℝ) * D))) := by
      rw [hdiv_eq, EReal.coe_ennreal_ofReal, max_eq_left hD_nonneg, ← EReal.coe_neg,
        ← EReal.coe_mul, EReal.exp_coe, neg_mul]
    have hw_le : ∀ w ∈ S,
        ((markovChainLaw ν₀ (markovTransitionKernel hP)).map (prefixWord n)) {w} ≤
          ENNReal.ofReal prodR *
            EReal.exp (-((n + 1 : ℝ) : EReal) * (markovPairCondDiv P Q₀ : EReal)) := by
      intro w hw
      have hcyl := markovChainLaw_markovTransitionKernel_prefix_succ_singleton hP ν₀ n w
      rw [prefixWord_eq, hcyl]
      have hν0_le : ν₀ {w 0} ≤ 1 := (measure_mono (Set.subset_univ _)).trans_eq measure_univ
      calc ν₀ {w 0} * ∏ k : Fin (n + 1), ENNReal.ofReal (P (w k.castSucc) (w k.succ))
          ≤ 1 * ∏ k : Fin (n + 1), ENNReal.ofReal (P (w k.castSucc) (w k.succ)) :=
            mul_le_mul_of_nonneg_right hν0_le bot_le
        _ = ENNReal.ofReal (∏ q : α × α, P q.1 q.2 ^ N q) := by
            rw [one_mul, ← ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ nonneg_of_mem_rowStochastic hP,
              prod_wordPairCount n w (fun q ↦ P q.1 q.2), hN_eq w hw]
        _ = ENNReal.ofReal prodR *
              EReal.exp (-((n + 1 : ℝ) : EReal) * (markovPairCondDiv P Q₀ : EReal)) := by
            rw [prod_wordPairCount_eq_mul_exp w₀ hsupp,
              ENNReal.ofReal_mul hprodR_nonneg, hexp_eq]
    rw [hμ_sum]
    calc ∑ w ∈ S, ((markovChainLaw ν₀ (markovTransitionKernel hP)).map (prefixWord n)) {w}
        ≤ ∑ _w ∈ S, (ENNReal.ofReal prodR *
            EReal.exp (-((n + 1 : ℝ) : EReal) * (markovPairCondDiv P Q₀ : EReal))) :=
          Finset.sum_le_sum hw_le
      _ = ((S.card : ℝ≥0∞) * ENNReal.ofReal prodR) *
            EReal.exp (-((n + 1 : ℝ) : EReal) * (markovPairCondDiv P Q₀ : EReal)) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]
      _ ≤ (Fintype.card α : ℝ≥0∞) *
            EReal.exp (-((n + 1 : ℝ) : EReal) * (markovPairCondDiv P Q₀ : EReal)) :=
          mul_le_mul_of_nonneg_right hcard_prodR bot_le
  · push Not at hsupp
    obtain ⟨a, b, hPab, hQab⟩ := hsupp
    have hNab : 0 < N (a, b) := by
      by_contra h0
      have hN0 : N (a, b) = 0 := Nat.eq_zero_of_not_pos h0
      have hQab0 : Q₀ (a, b) = 0 := by
        dsimp [Q₀, wordPairEmpirical]
        rw [show wordPairCount n w₀ (a, b) = 0 from hN0]
        simp
      exact hQab hQab0
    have hw_zero : ∀ w ∈ S,
        ((markovChainLaw ν₀ (markovTransitionKernel hP)).map (prefixWord n)) {w} = 0 := by
      intro w hw
      have hNw : 0 < wordPairCount n w (a, b) := by rwa [hN_eq w hw]
      obtain ⟨k, hk⟩ := Finset.card_pos.mp hNw
      have hk_eq : (w k.castSucc, w k.succ) = (a, b) := (Finset.mem_filter.mp hk).2
      have hcyl := markovChainLaw_markovTransitionKernel_prefix_succ_singleton hP ν₀ n w
      rw [prefixWord_eq, hcyl]
      have hprod0 : ∏ j : Fin (n + 1), ENNReal.ofReal (P (w j.castSucc) (w j.succ)) = 0 := by
        refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
        have ha' : w k.castSucc = a := congrArg Prod.fst hk_eq
        have hb' : w k.succ = b := congrArg Prod.snd hk_eq
        rw [ha', hb', ENNReal.ofReal_eq_zero.mpr hPab]
      rw [hprod0, mul_zero]
    rw [hμ_sum, Finset.sum_eq_zero hw_zero]
    exact bot_le

/-- **Whittle's non-asymptotic pair-count upper bound**: for any finite nonempty state space `α`,
row-stochastic transition matrix `P`, initial probability measure `ν₀`, horizon `n : ℕ`, and
arbitrary set `Γ : Set (α × α → ℝ)`,
`(markovChainLaw ν₀ (markovTransitionKernel hP)).map (markovPairEmpirical n) Γ` is bounded above by
`Fintype.card α * (n + 2) ^ (Fintype.card α ^ 2) * exp (-(n + 1) * inf_{Q ∈ Γ} D_cond(Q ‖ P))`.
-/
theorem whittle_pair_empirical_upper_bound [Fintype α] [Nonempty α] [DecidableEq α]
    [MeasurableSpace α] [DiscreteMeasurableSpace α] {P : Matrix α α ℝ}
    (hP : P ∈ Matrix.rowStochastic ℝ α) (ν₀ : Measure α) [IsProbabilityMeasure ν₀] (n : ℕ)
    (Γ : Set (α × α → ℝ)) :
    ((markovChainLaw ν₀ (markovTransitionKernel hP)).map (markovPairEmpirical n)) Γ ≤
      (Fintype.card α : ℝ≥0∞) * ((n + 2 : ℝ≥0∞) ^ (Fintype.card α ^ 2)) *
        EReal.exp
          (-((n + 1 : ℝ) : EReal) * ((sInf (markovPairCondDiv P '' Γ) : ℝ≥0∞) : EReal)) := by
  classical
  rw [map_markovPairEmpirical_eq_map_wordPairEmpirical hP ν₀ n]
  let μ_pref := (markovChainLaw ν₀ (markovTransitionKernel hP)).map (prefixWord n)
  let R : Set (α × α → ℝ) := Set.range (wordPairEmpirical (α := α) n)
  have hR_fin : R.Finite := Set.finite_range _
  have hsub_fin : (Γ ∩ R).Finite := hR_fin.subset Set.inter_subset_right
  have hcompl0 : (μ_pref.map (wordPairEmpirical n)) Rᶜ = 0 := by
    rw [Measure.map_apply (measurable_of_countable _) hR_fin.measurableSet.compl,
      show wordPairEmpirical n ⁻¹' Rᶜ = ∅ by ext w; simp [R], measure_empty]
  have hmap_le : (μ_pref.map (wordPairEmpirical n)) Γ ≤
      ∑ Q ∈ hsub_fin.toFinset, μ_pref (wordPairEmpirical n ⁻¹' {Q}) := by
    have hunion : Γ ∩ R = ⋃ Q ∈ hsub_fin.toFinset, {Q} := by
      ext Q; simp
    calc (μ_pref.map (wordPairEmpirical n)) Γ
        ≤ (μ_pref.map (wordPairEmpirical n)) ((Γ ∩ R) ∪ Rᶜ) :=
          measure_mono fun Q hQ ↦ if hQR : Q ∈ R then Or.inl ⟨hQ, hQR⟩ else Or.inr hQR
      _ ≤ (μ_pref.map (wordPairEmpirical n)) (Γ ∩ R) + (μ_pref.map (wordPairEmpirical n)) Rᶜ :=
          measure_union_le _ _
      _ = (μ_pref.map (wordPairEmpirical n)) (Γ ∩ R) := by rw [hcompl0, add_zero]
      _ = μ_pref (wordPairEmpirical n ⁻¹' (Γ ∩ R)) :=
          Measure.map_apply (measurable_of_countable _) hsub_fin.measurableSet
      _ = μ_pref (⋃ Q ∈ hsub_fin.toFinset, wordPairEmpirical n ⁻¹' {Q}) := by
          congr 1; ext w; simp
      _ = ∑ Q ∈ hsub_fin.toFinset, μ_pref (wordPairEmpirical n ⁻¹' {Q}) :=
          measure_biUnion_finset
            (fun _ _ _ _ hne ↦ Set.disjoint_left.mpr fun w h1 h2 ↦
              hne ((Set.mem_preimage.mp h1).symm.trans (Set.mem_preimage.mp h2)))
            (fun _ _ ↦ .of_discrete)
  have hcard_le : (hsub_fin.toFinset.card : ℝ≥0∞) ≤
      (n + 2 : ℝ≥0∞) ^ (Fintype.card α ^ 2) := by
    let encode : (α × α → Fin (n + 2)) → (α × α → ℝ) :=
      fun c q ↦ ((n + 1 : ℝ))⁻¹ * (c q : ℝ)
    have hR_sub : R ⊆ Set.range encode := by
      rintro _ ⟨w, rfl⟩
      refine ⟨fun q ↦ ⟨wordPairCount n w q, Nat.lt_succ_of_le (wordPairCount_le_succ n w q)⟩, ?_⟩
      rfl
    have h1 : hsub_fin.toFinset.card ≤ Fintype.card (α × α → Fin (n + 2)) := by
      calc hsub_fin.toFinset.card
          ≤ (Set.range encode).toFinset.card :=
            Finset.card_le_card fun Q hQ ↦ by
              rw [Set.mem_toFinset]
              exact hR_sub (hsub_fin.mem_toFinset.mp hQ).2
        _ ≤ Fintype.card (α × α → Fin (n + 2)) := by
            rw [← Finset.card_univ]
            simpa only [Set.toFinset_range] using Finset.card_image_le
    have h2 : Fintype.card (α × α → Fin (n + 2)) = (n + 2) ^ (Fintype.card α ^ 2) := by
      rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_prod, sq]
    exact_mod_cast h1.trans_eq h2
  let E : ℝ≥0∞ :=
    EReal.exp (-((n + 1 : ℝ) : EReal) * ((sInf (markovPairCondDiv P '' Γ) : ℝ≥0∞) : EReal))
  have hsum_le : ∑ Q ∈ hsub_fin.toFinset, μ_pref (wordPairEmpirical n ⁻¹' {Q}) ≤
      ∑ _Q ∈ hsub_fin.toFinset, ((Fintype.card α : ℝ≥0∞) * E) := by
    refine Finset.sum_le_sum fun Q hQ ↦ ?_
    have hQR : Q ∈ R := (hsub_fin.mem_toFinset.mp hQ).2
    have hQΓ : Q ∈ Γ := (hsub_fin.mem_toFinset.mp hQ).1
    refine (whittle_single_table_bound hP ν₀ n Q hQR).trans ?_
    refine mul_le_mul_of_nonneg_left (EReal.exp_monotone ?_) bot_le
    have hinf : sInf (markovPairCondDiv P '' Γ) ≤ markovPairCondDiv P Q := sInf_le ⟨Q, hQΓ, rfl⟩
    rw [mul_comm (-((n + 1 : ℝ) : EReal)), mul_comm (-((n + 1 : ℝ) : EReal))]
    exact EReal.mul_le_mul_of_nonpos_right (EReal.coe_ennreal_le_coe_ennreal_iff.mpr hinf)
      (by rw [← EReal.coe_neg]; exact EReal.coe_le_coe_iff.mpr (by linarith))
  calc (μ_pref.map (wordPairEmpirical n)) Γ
      ≤ ∑ _Q ∈ hsub_fin.toFinset, ((Fintype.card α : ℝ≥0∞) * E) := hmap_le.trans hsum_le
    _ = (hsub_fin.toFinset.card : ℝ≥0∞) * ((Fintype.card α : ℝ≥0∞) * E) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (n + 2 : ℝ≥0∞) ^ (Fintype.card α ^ 2) * ((Fintype.card α : ℝ≥0∞) * E) :=
        mul_le_mul_of_nonneg_right hcard_le bot_le
    _ = (Fintype.card α : ℝ≥0∞) * ((n + 2 : ℝ≥0∞) ^ (Fintype.card α ^ 2)) * E := by ring

end WhittleBound

/-! ### 2. Empirical pair large deviation principle (Dembo–Zeitouni Theorem 3.1.13) -/

section PairLDP

variable {α : Type*}

private lemma tendsto_inv_add_one_mul_log_add_two :
    Tendsto (fun n : ℕ ↦ ((n + 1 : ℝ))⁻¹ * Real.log (n + 2 : ℝ)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ ↦ Real.log (n + 2 : ℝ) / (n + 2 : ℝ)) atTop (𝓝 0) :=
    (by simpa [Real.rpow_one] using
      Real.tendsto_pow_log_div_mul_add_atTop (a := 1) (b := 0) 1 one_ne_zero :
        Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0)).comp
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have h2 : Tendsto (fun n : ℕ ↦ (n + 2 : ℝ) / (n + 1 : ℝ)) atTop (𝓝 (1 + 0)) :=
    (tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat).congr fun n ↦ by
      have : (n + 1 : ℝ) ≠ 0 := by positivity
      field_simp; ring
  refine (zero_mul (1 + 0 : ℝ) ▸ h1.mul h2).congr fun n ↦ ?_
  have : (n + 1 : ℝ) ≠ 0 := by positivity
  have : (n + 2 : ℝ) ≠ 0 := by positivity
  field_simp

private lemma log_ennreal_add_two (n : ℕ) :
    ENNReal.log (n + 2 : ℝ≥0∞) = (Real.log ((n : ℝ) + 2) : EReal) := by
  have hbase : ((n + 2 : ℕ) : ℝ≥0∞) = (n + 2 : ℝ≥0∞) := by push_cast; rfl
  rw [ENNReal.log_pos_real (hbase ▸ Nat.cast_ne_zero.mpr (by omega))
    (hbase ▸ ENNReal.natCast_ne_top _), ← hbase, ENNReal.toReal_natCast, Nat.cast_add,
    Nat.cast_ofNat]

private lemma log_ennreal_card [Fintype α] [Nonempty α] :
    ENNReal.log (Fintype.card α : ℝ≥0∞) = (Real.log (Fintype.card α : ℝ) : EReal) := by
  rw [ENNReal.log_pos_real (Nat.cast_ne_zero.mpr Fintype.card_pos.ne') (ENNReal.natCast_ne_top _),
    ENNReal.toReal_natCast]

private lemma ereal_whittle_log_bound (d : ℕ) (hd : 0 < d) (n : ℕ) (s : ℝ≥0∞) :
    ((((n + 1 : ℝ≥0))⁻¹ : ℝ≥0) : ℝ) *
        (ENNReal.log (d : ℝ≥0∞) + ((d ^ 2 : ℕ) : ℝ) * ENNReal.log (n + 2 : ℝ≥0∞) +
          (-((n + 1 : ℝ) : EReal) * (s : EReal))) =
      (((n + 1 : ℝ))⁻¹ * Real.log (d : ℝ) +
          (d ^ 2 : ℝ) * (((n + 1 : ℝ))⁻¹ * Real.log (n + 2 : ℝ)) : EReal) + (-((s : EReal))) := by
  have hlogd : ENNReal.log (d : ℝ≥0∞) = (Real.log (d : ℝ) : EReal) := by
    rw [ENNReal.log_pos_real (Nat.cast_ne_zero.mpr hd.ne') (ENNReal.natCast_ne_top _),
      ENNReal.toReal_natCast]
  have hspd : (((((n + 1 : ℝ≥0))⁻¹ : ℝ≥0) : ℝ) : EReal) = ((((n + 1 : ℝ))⁻¹ : ℝ) : EReal) := by
    push_cast; rfl
  rw [hspd, hlogd, log_ennreal_add_two]
  rcases eq_top_or_lt_top s with rfl | hlt
  · rw [EReal.coe_ennreal_top,
      EReal.mul_top_of_neg (by rw [← EReal.coe_neg]; exact EReal.coe_lt_coe_iff.mpr (by linarith)),
      EReal.neg_top, EReal.add_bot, EReal.add_bot,
      EReal.mul_bot_of_pos (EReal.coe_pos.mpr (by positivity))]
  · rw [← EReal.coe_ennreal_toReal hlt.ne]
    simp only [← EReal.coe_neg, ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_eq_coe_iff]
    push_cast
    have hn : (n + 1 : ℝ) ≠ 0 := by positivity
    field_simp

private def shiftDefectBall [Fintype α] (m : ℕ) : Set (α × α → ℝ) :=
  {Q | ∀ a : α, |(∑ b : α, Q (a, b)) - ∑ b : α, Q (b, a)| ≤ ((m + 1 : ℝ))⁻¹}

private lemma isClosed_shiftDefectBall [Fintype α] (m : ℕ) :
    IsClosed (shiftDefectBall (α := α) m) := by
  have heq : shiftDefectBall (α := α) m =
      ⋂ a : α, {Q : α × α → ℝ | |(∑ b : α, Q (a, b)) - ∑ b : α, Q (b, a)| ≤ ((m + 1 : ℝ))⁻¹} :=
    by ext Q; simp [shiftDefectBall]
  rw [heq]
  refine isClosed_iInter fun a ↦ isClosed_le ?_ continuous_const
  exact continuous_abs.comp
    ((by fun_prop : Continuous fun Q : α × α → ℝ ↦ ∑ b, Q (a, b)).sub
      (by fun_prop : Continuous fun Q : α × α → ℝ ↦ ∑ b, Q (b, a)))

private lemma markovPairEmpirical_mem_shiftDefectBall [Fintype α] [DecidableEq α]
    {m n : ℕ} (hmn : m ≤ n) (ω : ℕ → α) :
    markovPairEmpirical n ω ∈ shiftDefectBall (α := α) m := fun a ↦
  (abs_sum_markovPairEmpirical_sub_le n ω a).trans <|
    inv_anti₀ (by positivity) (by exact_mod_cast Nat.succ_le_succ hmn)

private lemma pairLDP_upper_bound [Fintype α] [Nonempty α] [DecidableEq α]
    [MeasurableSpace α] [DiscreteMeasurableSpace α] {P : Matrix α α ℝ}
    (hP : P ∈ Matrix.rowStochastic ℝ α) (ν₀ : Measure α) [IsProbabilityMeasure ν₀]
    (F : Set (α × α → ℝ)) (hF : IsClosed F) :
    limsup (fun n : ℕ ↦ ((((n + 1 : ℝ≥0))⁻¹ : ℝ≥0) : ℝ) * ENNReal.log
        (((markovChainLaw ν₀ (markovTransitionKernel hP)).map (markovPairEmpirical n)) F)) atTop ≤
      -((⨅ Q ∈ F, markovPairRate P Q : ℝ≥0∞) : EReal) := by
  let μ : ℕ → Measure (α × α → ℝ) := fun n ↦
    (markovChainLaw ν₀ (markovTransitionKernel hP)).map (markovPairEmpirical n)
  let err : ℕ → ℝ := fun n ↦
    ((n + 1 : ℝ))⁻¹ * Real.log (Fintype.card α : ℝ) +
      ((Fintype.card α : ℝ) ^ 2) * (((n + 1 : ℝ))⁻¹ * Real.log (n + 2 : ℝ))
  have herr_tendsto : Tendsto err atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ ((n + 1 : ℝ))⁻¹ * Real.log (Fintype.card α : ℝ))
        atTop (𝓝 0) := by
      simpa using tendsto_one_div_add_atTop_nhds_zero_nat.mul_const (Real.log (Fintype.card α : ℝ))
    have h2 : Tendsto (fun n : ℕ ↦
        ((Fintype.card α : ℝ) ^ 2) * (((n + 1 : ℝ))⁻¹ * Real.log (n + 2 : ℝ))) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul tendsto_inv_add_one_mul_log_add_two
    simpa [err] using h1.add h2
  have hm_bound : ∀ m : ℕ,
      limsup (fun n : ℕ ↦ ((((n + 1 : ℝ≥0))⁻¹ : ℝ≥0) : ℝ) * ENNReal.log (μ n F)) atTop ≤
        -((sInf (markovPairCondDiv P '' (F ∩ shiftDefectBall m)) : ℝ≥0∞) : EReal) := by
    intro m
    have hev : ∀ᶠ n : ℕ in atTop,
        ((((n + 1 : ℝ≥0))⁻¹ : ℝ≥0) : ℝ) * ENNReal.log (μ n F) ≤
          (err n : EReal) +
            (-((sInf (markovPairCondDiv P '' (F ∩ shiftDefectBall m)) : ℝ≥0∞) : EReal)) := by
      refine eventually_atTop.mpr ⟨m, fun n hmn ↦ ?_⟩
      have hmeas_eq : μ n F = μ n (F ∩ shiftDefectBall m) := by
        rw [Measure.map_apply (measurable_markovPairEmpirical n) hF.measurableSet,
          Measure.map_apply (measurable_markovPairEmpirical n)
            (hF.inter (isClosed_shiftDefectBall m)).measurableSet]
        congr 1
        ext ω
        exact ⟨fun hω ↦ ⟨hω, markovPairEmpirical_mem_shiftDefectBall hmn ω⟩, fun hω ↦ hω.1⟩
      have hub := ENNReal.log_monotone
        (hmeas_eq ▸ whittle_pair_empirical_upper_bound hP ν₀ n (F ∩ shiftDefectBall m))
      rw [ENNReal.log_mul_add, ENNReal.log_mul_add, ENNReal.log_pow, EReal.log_exp] at hub
      have hspd_nonneg : (0 : EReal) ≤ (((((n + 1 : ℝ≥0))⁻¹ : ℝ≥0) : ℝ) : EReal) :=
        EReal.coe_nonneg.mpr (by positivity)
      calc ((((n + 1 : ℝ≥0))⁻¹ : ℝ≥0) : ℝ) * ENNReal.log (μ n F)
          ≤ ((((n + 1 : ℝ≥0))⁻¹ : ℝ≥0) : ℝ) *
              (ENNReal.log (Fintype.card α : ℝ≥0∞) +
                ((Fintype.card α ^ 2 : ℕ) : ℝ) * ENNReal.log (n + 2 : ℝ≥0∞) +
                (-((n + 1 : ℝ) : EReal) *
                  ((sInf (markovPairCondDiv P '' (F ∩ shiftDefectBall m)) : ℝ≥0∞) : EReal))) :=
            mul_le_mul_of_nonneg_left hub hspd_nonneg
        _ = (err n : EReal) +
              (-((sInf (markovPairCondDiv P '' (F ∩ shiftDefectBall m)) : ℝ≥0∞) : EReal)) := by
            have h := ereal_whittle_log_bound (Fintype.card α) Fintype.card_pos n
              (sInf (markovPairCondDiv P '' (F ∩ shiftDefectBall m)))
            simpa [err, add_assoc] using h
    exact (limsup_le_limsup hev).trans_eq
      ((limsup_coe_add_of_tendsto_zero herr_tendsto _).trans (limsup_const _))
  refine EReal.le_of_forall_lt_iff_le.mp fun r hr ↦ ?_
  rcases le_or_gt 0 r with hr0 | hr_neg
  · have hμ_le1 : ∀ n : ℕ, μ n F ≤ 1 := fun n ↦
      (measure_mono (Set.subset_univ _)).trans_eq
        (isProbabilityMeasure_map_of_measurable (measurable_markovPairEmpirical n)).measure_univ
    have hpt : ∀ n : ℕ, ((((n + 1 : ℝ≥0))⁻¹ : ℝ≥0) : ℝ) * ENNReal.log (μ n F) ≤ (0 : EReal) :=
      fun n ↦ mul_nonpos_of_nonneg_of_nonpos (EReal.coe_nonneg.mpr (by positivity))
        (ENNReal.log_le_zero_iff.mpr (hμ_le1 n))
    exact (limsup_le_limsup (Eventually.of_forall hpt)).trans
      ((limsup_const (0 : EReal)).le.trans (EReal.coe_nonneg.mpr hr0))
  · set c : ℝ := -r
    have hc_pos : 0 < c := neg_pos.mpr hr_neg
    have hlt_inf : ENNReal.ofReal c < ⨅ Q ∈ F, markovPairRate P Q := by
      rw [← EReal.coe_ennreal_lt_coe_ennreal_iff, EReal.coe_ennreal_ofReal, max_eq_left hc_pos.le,
        ← EReal.neg_lt_neg_iff]
      simpa [c, EReal.coe_neg] using hr
    set K : Set (α × α → ℝ) := {Q | markovPairCondDiv P Q ≤ ENNReal.ofReal c}
    have hK_comp : IsCompact K :=
      (isGoodRateFunction_markovPairCondDiv P).isCompact_sublevel _ ENNReal.ofReal_ne_top
    have hdisj_iInter : Disjoint K (⋂ m : ℕ, F ∩ shiftDefectBall m) := by
      refine Set.disjoint_left.mpr fun Q hQK hQint ↦ ?_
      have hQF : Q ∈ F := (Set.mem_iInter.mp hQint 0).1
      have hQ_bal_aux : ∀ a : α, (∑ b : α, Q (a, b)) = ∑ b : α, Q (b, a) := by
        intro a
        have hinv : Tendsto (fun m : ℕ ↦ ((m + 1 : ℝ))⁻¹) atTop (𝓝 0) := by
          simpa [one_div] using
            (tendsto_one_div_add_atTop_nhds_zero_nat :
              Tendsto (fun m : ℕ ↦ (1 : ℝ) / ((m : ℝ) + 1)) atTop (𝓝 0))
        have hle0 : |(∑ b : α, Q (a, b)) - ∑ b : α, Q (b, a)| ≤ 0 :=
          le_of_tendsto_of_tendsto tendsto_const_nhds hinv
            (Eventually.of_forall fun m ↦ (Set.mem_iInter.mp hQint m).2 a)
        exact sub_eq_zero.mp (abs_nonpos_iff.mp hle0)
      have hQ_lt_top : markovPairCondDiv P Q < ∞ :=
        lt_of_le_of_lt hQK ENNReal.ofReal_lt_top
      have hQ_mem : (∀ q, 0 ≤ Q q) ∧ (∑ q : α × α, Q q = 1) ∧
          ∀ a b : α, P a b ≤ 0 → Q (a, b) = 0 := by
        by_contra hnot
        exact hQ_lt_top.ne (markovPairCondDiv_eq_top_of_not hnot)
      have hQ_shift : IsShiftBalancedPairProb Q :=
        isShiftBalancedPairProb_iff.mpr ⟨hQ_mem.1, hQ_mem.2.1, hQ_bal_aux⟩
      have hrate_eq : markovPairRate P Q = markovPairCondDiv P Q :=
        (markovPairCondDiv_eq_markovPairRate_of_isShiftBalancedPairProb hQ_shift).symm
      have hle_c : markovPairRate P Q ≤ ENNReal.ofReal c := hrate_eq ▸ hQK
      exact not_lt_of_ge (le_trans (biInf_le _ hQF) hle_c) hlt_inf
    obtain ⟨u, hu⟩ := hK_comp.elim_finite_subfamily_closed (fun m ↦ F ∩ shiftDefectBall m)
      (fun m ↦ hF.inter (isClosed_shiftDefectBall m)) hdisj_iInter
    set M : ℕ := u.sup id
    have hdisj_M : Disjoint K (F ∩ shiftDefectBall M) := by
      rcases u.eq_empty_or_nonempty with rfl | hu_ne
      · have hK_empty : K = ∅ := Set.eq_empty_of_forall_notMem fun Q hQK ↦ by
          have hQ_int : Q ∈ ⋂ m ∈ (∅ : Finset ℕ), F ∩ shiftDefectBall m := by simp
          exact Set.disjoint_left.mp hu hQK hQ_int
        rw [hK_empty]
        exact Set.empty_disjoint _
      · refine hu.mono_right fun Q hQ ↦ Set.mem_iInter₂.mpr fun m hm ↦ ?_
        refine ⟨hQ.1, fun a ↦ (hQ.2 a).trans ?_⟩
        have hmM : m ≤ M := Finset.le_sup (f := id) hm
        exact inv_anti₀ (by positivity) (by exact_mod_cast Nat.succ_le_succ hmM)
    have hc_le_sInf : ENNReal.ofReal c ≤ sInf (markovPairCondDiv P '' (F ∩ shiftDefectBall M)) := by
      refine le_sInf ?_
      rintro _ ⟨Q, hQ, rfl⟩
      by_contra hlt
      exact Set.disjoint_left.mp hdisj_M (le_of_lt (not_le.mp hlt)) hQ
    refine (hm_bound M).trans ?_
    rw [EReal.neg_le]
    simpa [c, EReal.coe_neg, EReal.coe_ennreal_ofReal, max_eq_left hc_pos.le] using
      EReal.coe_ennreal_le_coe_ennreal_iff.mpr hc_le_sInf

private lemma pairLDP_lower_bound_of_pos_support [Fintype α] [Nonempty α] [DecidableEq α]
    [MeasurableSpace α] [DiscreteMeasurableSpace α] {P : Matrix α α ℝ}
    (hP : P ∈ Matrix.rowStochastic ℝ α) (hirr : P.IsIrreducible)
    (ν₀ : Measure α) [IsProbabilityMeasure ν₀] {G : Set (α × α → ℝ)} (hG : IsOpen G)
    {Q : α × α → ℝ} (hQG : Q ∈ G) (hQ : IsShiftBalancedPairProb Q)
    (hsupp : ∀ a b : α, 0 < Q (a, b) ↔ 0 < P a b) :
    -(markovPairRate P Q : EReal) ≤
      liminf (fun n : ℕ ↦ ((((n + 1 : ℝ≥0))⁻¹ : ℝ≥0) : ℝ) * ENNReal.log
        (((markovChainLaw ν₀ (markovTransitionKernel hP)).map (markovPairEmpirical n)) G))
        atTop := by
  classical
  obtain ⟨hQ_nonneg, hQ_sum, hQ_bal⟩ := isShiftBalancedPairProb_iff.mp hQ
  have hsupp0 : ∀ a b : α, P a b ≤ 0 → Q (a, b) = 0 := fun a b hle ↦ by
    refine le_antisymm ?_ (hQ_nonneg (a, b))
    by_contra hlt
    exact (not_lt.mpr hle) ((hsupp a b).mp (not_le.mp hlt))
  let πQ : α → ℝ := fun a ↦ ∑ b : α, Q (a, b)
  have hπQ_pos : ∀ a : α, 0 < πQ a := fun a ↦ by
    obtain ⟨b, hb⟩ := (Matrix.isIrreducible_iff_isStronglyConnected_and_exists_pos
      (fun _ _ ↦ nonneg_of_mem_rowStochastic hP)).mp hirr |>.2 a
    exact ((hsupp a b).mpr hb).trans_le
      (Finset.single_le_sum (fun c _ ↦ hQ_nonneg (a, c)) (Finset.mem_univ b))
  have hπQ_sum : ∑ a : α, πQ a = 1 := by
    simpa [πQ, Fintype.sum_prod_type] using hQ_sum
  let R : Matrix α α ℝ := Matrix.of fun a b ↦ Q (a, b) / πQ a
  have hR : R ∈ Matrix.rowStochastic ℝ α := by
    rw [Matrix.mem_rowStochastic]
    refine ⟨fun a b ↦ div_nonneg (hQ_nonneg (a, b)) (hπQ_pos a).le, ?_⟩
    ext a
    rw [Matrix.mulVec_apply_eq_sum]
    simp only [R, Matrix.of_apply, Pi.one_apply, mul_one]
    rw [← Finset.sum_div, div_self (hπQ_pos a).ne']
  have hR_pos_iff : ∀ a b : α, 0 < R a b ↔ 0 < P a b := fun a b ↦ by
    simp only [R, Matrix.of_apply, div_pos_iff_of_pos_right (hπQ_pos a), hsupp a b]
  have hR_irr : R.IsIrreducible := by
    have hdig : R.supportDigraph = P.supportDigraph := by
      refine Digraph.ext (funext fun u ↦ funext fun v ↦ propext ?_)
      simp [Matrix.supportDigraph_adj, hR_pos_iff u v]
    rw [Matrix.isIrreducible_iff_forall_transGen (fun _ _ ↦ nonneg_of_mem_rowStochastic hR), hdig]
    exact (Matrix.isIrreducible_iff_forall_transGen
      (fun _ _ ↦ nonneg_of_mem_rowStochastic hP)).mp hirr
  have hπQ_stat : πQ ᵥ* R = πQ := by
    ext b
    rw [Matrix.vecMul_apply_eq_sum]
    calc ∑ a : α, πQ a * R a b = ∑ a : α, Q (a, b) := by
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          exact mul_div_cancel₀ _ (hπQ_pos a).ne'
      _ = ∑ a : α, Q (b, a) := (hQ_bal b).symm
      _ = πQ b := rfl
  have hR_zero_iff : ∀ Q' : α × α → ℝ, markovPairRate R Q' = 0 ↔ Q' = Q := fun Q' ↦ by
    rw [markovPairRate_eq_zero_iff hR hR_irr hπQ_pos hπQ_sum hπQ_stat, funext_iff, Prod.forall]
    refine forall₂_congr fun a b ↦ ?_
    simp [R, mul_div_cancel₀ _ (hπQ_pos a).ne']
  obtain ⟨x₀, hx₀⟩ : ∃ x₀ : α, ν₀ {x₀} ≠ 0 := by
    by_contra! hall
    have hsum0 : ∑ a : α, ν₀ {a} = 0 := Finset.sum_eq_zero fun a _ ↦ hall a
    have hsum1 : ∑ a : α, ν₀ {a} = 1 := by
      have huniv : (⋃ a ∈ (Finset.univ : Finset α), ({a} : Set α)) = Set.univ := by ext x; simp
      rw [← measure_biUnion_finset (fun _ _ _ _ h ↦ Set.disjoint_singleton.mpr h)
        (fun _ _ ↦ measurableSet_singleton _), huniv, measure_univ]
    exact zero_ne_one (hsum0.symm.trans hsum1)
  have hx₀_pos : 0 < ν₀ {x₀} := pos_iff_ne_zero.mpr hx₀
  have hx₀_ne_top : ν₀ {x₀} ≠ ∞ := measure_ne_top _ _
  let I_real : ℝ := ∑ q : α × α,
    if 0 < Q q then Q q * Real.log (Q q / ((∑ c : α, Q (q.1, c)) * P q.1 q.2)) else 0
  have hI_nonneg : 0 ≤ I_real := by
    have h0 : ∑ q : α × α, (Q q - (∑ c : α, Q (q.1, c)) * P q.1 q.2) = 0 := by
      rw [Finset.sum_sub_distrib, hQ_sum, Fintype.sum_prod_type]
      have hrow : ∑ a : α, ∑ b : α, πQ a * P a b = 1 := by
        calc ∑ a : α, ∑ b : α, πQ a * P a b
            = ∑ a : α, πQ a * ∑ b : α, P a b :=
              Finset.sum_congr rfl fun a _ ↦ (Finset.mul_sum _ _ _).symm
          _ = ∑ a : α, πQ a := Finset.sum_congr rfl fun a _ ↦ by
              rw [sum_row_of_mem_rowStochastic hP a, mul_one]
          _ = 1 := hπQ_sum
      rw [hrow, sub_self]
    have hle : ∑ q : α × α, (Q q - (∑ c : α, Q (q.1, c)) * P q.1 q.2) ≤ I_real := by
      refine Finset.sum_le_sum fun q _ ↦ ?_
      rcases (hQ_nonneg q).eq_or_lt with hq0 | hq_pos
      · rw [← hq0, ite_eq_right (lt_irrefl (0 : ℝ)), zero_sub, neg_nonpos]
        exact mul_nonneg (hπQ_pos q.1).le (nonneg_of_mem_rowStochastic hP)
      · rw [ite_eq_left hq_pos]
        have hP_pos : 0 < P q.1 q.2 := (hsupp q.1 q.2).mp hq_pos
        set d : ℝ := (∑ c : α, Q (q.1, c)) * P q.1 q.2
        have hd_pos : 0 < d := mul_pos (hπQ_pos q.1) hP_pos
        have hlog := Real.self_sub_one_le_mul_log (div_nonneg hq_pos.le hd_pos.le)
        have hmul := mul_le_mul_of_nonneg_left hlog hd_pos.le
        have h1 : d * (Q q / d - 1) = Q q - d := by field_simp [hd_pos.ne']
        have h2 : d * (Q q / d * Real.log (Q q / d)) = Q q * Real.log (Q q / d) := by
          field_simp [hd_pos.ne']
        linarith
    linarith
  have hrate_eq : markovPairRate P Q = ENNReal.ofReal I_real :=
    markovPairRate_of_isShiftBalancedPairProb hQ hsupp0
  rw [hrate_eq, EReal.coe_ennreal_ofReal, max_eq_left hI_nonneg]
  refine EReal.le_of_forall_lt_iff_le.mp fun r hr ↦ ?_
  by_contra! hlt_r
  have hr_lt : r < -I_real := EReal.coe_lt_coe_iff.mp (by simpa [← EReal.coe_neg] using hlt_r)
  set ε : ℝ := (-I_real) - r
  have hε : 0 < ε := by linarith
  obtain ⟨δ₀, hδ₀_pos, hδ₀_sub⟩ := Metric.isOpen_iff.mp hG Q hQG
  let w_log : α × α → ℝ := fun q ↦
    if 0 < P q.1 q.2 then Real.log (R q.1 q.2 / P q.1 q.2) else 0
  set C : ℝ := ∑ q : α × α, |w_log q|
  set δ : ℝ := min δ₀ (ε / (1 + C))
  have hδ_pos : 0 < δ := lt_min hδ₀_pos (div_pos hε (by positivity))
  have hδ_le_δ₀ : δ ≤ δ₀ := min_le_left _ _
  let μ_R : ℕ → Measure (α × α → ℝ) := fun n ↦
    (markovChainLaw (Measure.dirac x₀) (markovTransitionKernel hR)).map (markovPairEmpirical n)
  let F_comp : Set (α × α → ℝ) := (Metric.ball Q δ)ᶜ
  have hF_closed : IsClosed F_comp := Metric.isOpen_ball.isClosed_compl
  have hinf_pos : 0 < sInf (markovPairRate R '' F_comp) :=
    sInf_compl_ball_pos_of_unique_zero (isGoodRateFunction_markovPairRate R) hR_zero_iff hδ_pos
  have hupper_R := pairLDP_upper_bound hR (Measure.dirac x₀) F_comp hF_closed
  obtain ⟨γ, hγ0, hγ_inf⟩ := EReal.exists_between_coe_real (EReal.coe_ennreal_pos.mpr hinf_pos)
  have hγ_pos : 0 < γ := EReal.coe_pos.mp hγ0
  have hlt_neg : -((sInf (markovPairRate R '' F_comp) : ℝ≥0∞) : EReal) < ((-γ : ℝ) : EReal) := by
    rw [EReal.coe_neg, EReal.neg_lt_neg_iff]
    exact hγ_inf
  have hup_lt : limsup (fun n : ℕ ↦ ((((n + 1 : ℝ≥0))⁻¹ : ℝ≥0) : ℝ) *
      ENNReal.log (μ_R n F_comp)) atTop < ((-γ : ℝ) : EReal) :=
    lt_of_le_of_lt (by simpa only [← sInf_image] using hupper_R) hlt_neg
  have hev_R : ∀ᶠ n : ℕ in atTop, (1 / 2 : ℝ≥0∞) ≤ μ_R n (Metric.ball Q δ) := by
    have hev1 := eventually_lt_of_limsup_lt hup_lt
    obtain ⟨N, hN⟩ := exists_nat_gt (Real.log 2 / γ)
    refine (hev1.and (eventually_ge_atTop N)).mono fun n ⟨hn1, hnN⟩ ↦ ?_
    have hμ_add : μ_R n (Metric.ball Q δ) + μ_R n F_comp = 1 := by
      have hprob : IsProbabilityMeasure (μ_R n) :=
        isProbabilityMeasure_map_of_measurable (measurable_markovPairEmpirical n)
      simpa [F_comp] using measure_add_measure_compl Metric.isOpen_ball.measurableSet (μ := μ_R n)
    have hF_lt_half : μ_R n F_comp ≤ (1 / 2 : ℝ≥0∞) := by
      by_cases h0 : μ_R n F_comp = 0
      · rw [h0]; exact bot_le
      · have hne_top : μ_R n F_comp ≠ ∞ := measure_ne_top _ _
        rw [ENNReal.log_pos_real h0 hne_top] at hn1
        have hn1_real : (((n + 1 : ℝ))⁻¹ * Real.log (μ_R n F_comp).toReal) < -γ := by
          have : (((((n + 1 : ℝ≥0))⁻¹ : ℝ≥0) : ℝ) : EReal) *
              (Real.log (μ_R n F_comp).toReal : EReal) =
              ((((n + 1 : ℝ))⁻¹ * Real.log (μ_R n F_comp).toReal : ℝ) : EReal) := by
            push_cast; rfl
          exact EReal.coe_lt_coe_iff.mp (this ▸ hn1)
        have hn_pos : (0 : ℝ) < n + 1 := by positivity
        have hlog_lt : Real.log (μ_R n F_comp).toReal < -γ * (n + 1 : ℝ) := by
          simpa [mul_comm] using (inv_mul_lt_iff₀ hn_pos).mp hn1_real
        have hN_lt : (Real.log 2 / γ) < (n + 1 : ℝ) :=
          lt_of_lt_of_le hN (by exact_mod_cast (hnN.trans (Nat.le_succ n)))
        have hγn : Real.log 2 < γ * (n + 1 : ℝ) := by
          simpa [mul_comm] using (div_lt_iff₀ hγ_pos).mp hN_lt
        have htoReal_lt : (μ_R n F_comp).toReal ≤ 1 / 2 := by
          have hexp := Real.exp_lt_exp.mpr
            (lt_trans hlog_lt (show -γ * (n + 1 : ℝ) < -Real.log 2 by linarith))
          rw [Real.exp_log (ENNReal.toReal_pos h0 hne_top), Real.exp_neg, Real.exp_log two_pos]
            at hexp
          linarith
        exact (ENNReal.ofReal_toReal hne_top).symm ▸ (ENNReal.ofReal_le_ofReal htoReal_lt).trans_eq
          (by rw [show (1 / 2 : ℝ) = ((2⁻¹ : ℝ≥0) : ℝ) by norm_num, ENNReal.ofReal_coe_nnreal]
              norm_num)
    have h1 : (1 / 2 : ℝ≥0∞) + μ_R n F_comp ≤ 1 := by
      calc (1 / 2 : ℝ≥0∞) + μ_R n F_comp ≤ (1 / 2 : ℝ≥0∞) + (1 / 2 : ℝ≥0∞) :=
            add_le_add_right hF_lt_half _
        _ = 1 := ENNReal.add_halves 1
    exact ENNReal.le_of_add_le_add_right (measure_ne_top _ _) (h1.trans_eq hμ_add.symm)
  have hcomp_ball : ∀ n : ℕ,
      ν₀ {x₀} * ENNReal.ofReal (Real.exp (-((n + 1 : ℝ) * (I_real + ε)))) *
          μ_R n (Metric.ball Q δ) ≤
        ((markovChainLaw ν₀ (markovTransitionKernel hP)).map (markovPairEmpirical n)) G := by
    intro n
    have hball_sub : Metric.ball Q δ ⊆ G :=
      (Metric.ball_subset_ball hδ_le_δ₀).trans hδ₀_sub
    refine le_trans ?_ (measure_mono hball_sub)
    rw [map_markovPairEmpirical_eq_map_wordPairEmpirical hP ν₀ n,
      Measure.map_apply (measurable_of_countable (f := wordPairEmpirical n))
        Metric.isOpen_ball.measurableSet]
    change _ * ((markovChainLaw (Measure.dirac x₀) (markovTransitionKernel hR)).map
        (markovPairEmpirical n)) (Metric.ball Q δ) ≤ _
    rw [map_markovPairEmpirical_eq_map_wordPairEmpirical hR (Measure.dirac x₀) n,
      Measure.map_apply (measurable_of_countable (f := wordPairEmpirical n))
        Metric.isOpen_ball.measurableSet]
    let B : Finset (Fin (n + 2) → α) :=
      Finset.univ.filter fun w : Fin (n + 2) → α ↦ wordPairEmpirical n w ∈ Metric.ball Q δ
    have hB_pre : wordPairEmpirical n ⁻¹' Metric.ball Q δ = (B : Set (Fin (n + 2) → α)) := by
      ext w; simp [B]
    have hsum_eq : ∀ (μ_pref : Measure (Fin (n + 2) → α)),
        μ_pref (wordPairEmpirical n ⁻¹' Metric.ball Q δ) = ∑ w ∈ B, μ_pref {w} := fun μ_pref ↦ by
      rw [hB_pre]
      have hunion : (B : Set (Fin (n + 2) → α)) = ⋃ w ∈ B, {w} := by ext w; simp
      rw [hunion, measure_biUnion_finset (fun _ _ _ _ hne ↦ Set.disjoint_singleton.mpr hne)
        (fun _ _ ↦ measurableSet_singleton _)]
    rw [hsum_eq, hsum_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun w hw ↦ ?_
    set N := wordPairCount n w
    set Q' := wordPairEmpirical n w
    have hQ'B : Q' ∈ Metric.ball Q δ := (Finset.mem_filter.mp hw).2
    have hcylP := markovChainLaw_markovTransitionKernel_prefix_succ_singleton hP ν₀ n w
    have hcylR :=
      markovChainLaw_markovTransitionKernel_prefix_succ_singleton hR (Measure.dirac x₀) n w
    rw [prefixWord_eq, hcylP, hcylR]
    by_cases hw0 : w 0 = x₀
    · by_cases hsupp_w : ∀ q : α × α, 0 < N q → 0 < P q.1 q.2
      · rw [hw0, Measure.dirac_apply_of_mem (Set.mem_singleton _), one_mul]
        rw [← ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ nonneg_of_mem_rowStochastic hP,
          ← ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ nonneg_of_mem_rowStochastic hR,
          prod_wordPairCount n w (fun q ↦ P q.1 q.2),
          prod_wordPairCount n w (fun q ↦ R q.1 q.2)]
        have hI_eq : I_real = ∑ q : α × α, Q q * w_log q := by
          refine Finset.sum_congr rfl fun q _ ↦ ?_
          by_cases hPpos : 0 < P q.1 q.2
          · have hQpos : 0 < Q q := (hsupp q.1 q.2).mpr hPpos
            rw [ite_eq_left hQpos]
            simp only [w_log, ite_eq_left hPpos, R, Matrix.of_apply]
            have hinv : (Q q / ((∑ c : α, Q (q.1, c)) * P q.1 q.2)) =
                (Q q / (∑ c : α, Q (q.1, c))) / P q.1 q.2 := by
              rw [div_div]
            rw [hinv]
          · have hQ0 : Q q = 0 := hsupp0 q.1 q.2 (not_lt.mp hPpos)
            simp [hQ0, hPpos, w_log]
        have hdiff_le : ∑ q : α × α, Q' q * w_log q ≤ I_real + ε := by
          rw [hI_eq]
          have hsub : (∑ q : α × α, Q' q * w_log q) - ∑ q : α × α, Q q * w_log q ≤ ε := by
            calc (∑ q : α × α, Q' q * w_log q) - ∑ q : α × α, Q q * w_log q
                = ∑ q : α × α, (Q' q - Q q) * w_log q := by
                  rw [← Finset.sum_sub_distrib]
                  refine Finset.sum_congr rfl fun q _ ↦ by ring
              _ ≤ ∑ q : α × α, |(Q' q - Q q) * w_log q| :=
                  Finset.sum_le_sum fun q _ ↦ le_abs_self _
              _ ≤ ∑ q : α × α, δ * |w_log q| := by
                  refine Finset.sum_le_sum fun q _ ↦ ?_
                  rw [abs_mul]
                  have hdist : |Q' q - Q q| < δ := by
                    simpa [Real.dist_eq] using (dist_pi_lt_iff hδ_pos).mp hQ'B q
                  exact mul_le_mul_of_nonneg_right hdist.le (abs_nonneg _)
              _ = δ * C := (Finset.mul_sum _ _ _).symm
              _ ≤ (ε / (1 + C)) * C :=
                  mul_le_mul_of_nonneg_right (min_le_right _ _)
                    (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
              _ ≤ ε := by
                  have hC1 : 0 < 1 + C := by positivity
                  rw [div_mul_eq_mul_div, div_le_iff₀ hC1]
                  nlinarith
          linarith
        have hprod_eq : ∏ q : α × α, P q.1 q.2 ^ N q =
            (∏ q : α × α, R q.1 q.2 ^ N q) *
              Real.exp (-((n + 1 : ℝ) * ∑ q : α × α, Q' q * w_log q)) := by
          rw [Finset.mul_sum, ← Finset.sum_neg_distrib, Real.exp_sum, ← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun q _ ↦ ?_
          rcases Nat.eq_zero_or_pos (N q) with hN0 | hNpos
          · have hQ'0 : Q' q = 0 := by
              dsimp [Q', wordPairEmpirical]
              rw [show wordPairCount n w q = 0 from hN0]
              simp
            simp [hN0, hQ'0]
          · have hPpos : 0 < P q.1 q.2 := hsupp_w q hNpos
            have hRpos : 0 < R q.1 q.2 := (hR_pos_iff q.1 q.2).mpr hPpos
            have hnQ' : (n + 1 : ℝ) * Q' q = (N q : ℝ) := by
              simp only [Q', wordPairEmpirical]
              rw [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
            have harg : -(n + 1 : ℝ) * (Q' q * w_log q) =
                (N q : ℝ) * Real.log (P q.1 q.2 / R q.1 q.2) := by
              have hinv : (R q.1 q.2 / P q.1 q.2)⁻¹ = P q.1 q.2 / R q.1 q.2 := inv_div _ _
              calc -(n + 1 : ℝ) * (Q' q * w_log q)
                  = -((n + 1 : ℝ) * Q' q * Real.log (R q.1 q.2 / P q.1 q.2)) := by
                    simp only [w_log, ite_eq_left hPpos]; ring
                _ = (N q : ℝ) * -Real.log (R q.1 q.2 / P q.1 q.2) := by rw [hnQ']; ring
                _ = (N q : ℝ) * Real.log (P q.1 q.2 / R q.1 q.2) := by rw [← Real.log_inv, hinv]
            rw [show -((n + 1 : ℝ) * (Q' q * w_log q)) = -(n + 1 : ℝ) * (Q' q * w_log q) by ring,
              harg, Real.exp_nat_mul, Real.exp_log (div_pos hPpos hRpos), div_pow,
              mul_div_cancel₀ _ (pow_ne_zero _ hRpos.ne')]
        have hexp_le : Real.exp (-((n + 1 : ℝ) * (I_real + ε))) * (∏ q : α × α, R q.1 q.2 ^ N q) ≤
            ∏ q : α × α, P q.1 q.2 ^ N q := by
          rw [hprod_eq, mul_comm (Real.exp _)]
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
            (Finset.prod_nonneg fun _ _ ↦ pow_nonneg (nonneg_of_mem_rowStochastic hR) _)
          nlinarith
        calc ν₀ {x₀} * ENNReal.ofReal (Real.exp (-((n + 1 : ℝ) * (I_real + ε)))) *
              ENNReal.ofReal (∏ q : α × α, R q.1 q.2 ^ N q)
            = ν₀ {x₀} * ENNReal.ofReal (Real.exp (-((n + 1 : ℝ) * (I_real + ε))) *
                ∏ q : α × α, R q.1 q.2 ^ N q) := by
              rw [mul_assoc, ← ENNReal.ofReal_mul (Real.exp_nonneg _)]
          _ ≤ ν₀ {x₀} * ENNReal.ofReal (∏ q : α × α, P q.1 q.2 ^ N q) :=
              mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal hexp_le) bot_le
      · push Not at hsupp_w
        obtain ⟨q, hNq, hPq⟩ := hsupp_w
        obtain ⟨k, hk⟩ := Finset.card_pos.mp hNq
        have hk_eq : (w k.castSucc, w k.succ) = q := (Finset.mem_filter.mp hk).2
        have hRq0 : R q.1 q.2 = 0 := by
          by_contra hne
          exact (not_lt.mpr hPq) ((hR_pos_iff q.1 q.2).mp
            (lt_of_le_of_ne (nonneg_of_mem_rowStochastic hR) (Ne.symm hne)))
        have hprod0 : ∏ j : Fin (n + 1), ENNReal.ofReal (R (w j.castSucc) (w j.succ)) = 0 := by
          refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
          have ha' : w k.castSucc = q.1 := congrArg Prod.fst hk_eq
          have hb' : w k.succ = q.2 := congrArg Prod.snd hk_eq
          rw [ha', hb', hRq0, ENNReal.ofReal_zero]
        rw [hprod0, mul_zero, mul_zero]
        exact bot_le
    · rw [Measure.dirac_apply' x₀ (measurableSet_singleton (w 0)),
        Set.indicator_of_notMem (Ne.symm hw0), zero_mul, mul_zero]
      exact bot_le
  have hev_log : ∀ᶠ n : ℕ in atTop,
      ((r : ℝ) : EReal) +
        (((((n + 1 : ℝ))⁻¹ * Real.log ((ν₀ {x₀}).toReal / 2) : ℝ)) : EReal) ≤
        ((((n + 1 : ℝ≥0))⁻¹ : ℝ≥0) : ℝ) *
          ENNReal.log (((markovChainLaw ν₀ (markovTransitionKernel hP)).map
            (markovPairEmpirical n)) G) := by
    refine hev_R.mono fun n hnR ↦ ?_
    have hconst_pos : 0 < (ν₀ {x₀}).toReal / 2 :=
      div_pos (ENNReal.toReal_pos hx₀_pos.ne' hx₀_ne_top) two_pos
    have hmul_le : ENNReal.ofReal ((ν₀ {x₀}).toReal / 2) *
        ENNReal.ofReal (Real.exp (-((n + 1 : ℝ) * (I_real + ε)))) ≤
        ((markovChainLaw ν₀ (markovTransitionKernel hP)).map (markovPairEmpirical n)) G := by
      calc ENNReal.ofReal ((ν₀ {x₀}).toReal / 2) *
              ENNReal.ofReal (Real.exp (-((n + 1 : ℝ) * (I_real + ε))))
          = ν₀ {x₀} * ENNReal.ofReal (Real.exp (-((n + 1 : ℝ) * (I_real + ε)))) *
              (1 / 2 : ℝ≥0∞) := by
            rw [div_eq_mul_inv, ENNReal.ofReal_mul (ENNReal.toReal_nonneg),
              ENNReal.ofReal_toReal hx₀_ne_top,
              show ENNReal.ofReal (2 : ℝ)⁻¹ = (1 / 2 : ℝ≥0∞) by
                rw [show (2 : ℝ)⁻¹ = ((2⁻¹ : ℝ≥0) : ℝ) by norm_num, ENNReal.ofReal_coe_nnreal]
                norm_num]
            ring
        _ ≤ ν₀ {x₀} * ENNReal.ofReal (Real.exp (-((n + 1 : ℝ) * (I_real + ε)))) *
              μ_R n (Metric.ball Q δ) := mul_le_mul_of_nonneg_left hnR bot_le
        _ ≤ ((markovChainLaw ν₀ (markovTransitionKernel hP)).map (markovPairEmpirical n)) G :=
            hcomp_ball n
    have hlog := ENNReal.log_monotone hmul_le
    rw [ENNReal.log_mul_add, ENNReal.log_ofReal_of_pos hconst_pos,
      ENNReal.log_ofReal_of_pos (Real.exp_pos _), Real.log_exp] at hlog
    have hspd_nonneg : (0 : EReal) ≤ (((((n + 1 : ℝ≥0))⁻¹ : ℝ≥0) : ℝ) : EReal) :=
      EReal.coe_nonneg.mpr (by positivity)
    have hmul := mul_le_mul_of_nonneg_left hlog hspd_nonneg
    refine le_trans ?_ hmul
    have hr_eq : -(I_real + ε) = r := by dsimp [ε]; ring
    have hspd : (((((n + 1 : ℝ≥0))⁻¹ : ℝ≥0) : ℝ) : EReal) = ((((n + 1 : ℝ))⁻¹ : ℝ) : EReal) := by
      push_cast; rfl
    rw [hspd, ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_mul, EReal.coe_le_coe_iff]
    have hn : (n + 1 : ℝ) ≠ 0 := by positivity
    rw [mul_add]
    have hcancel : ((n + 1 : ℝ))⁻¹ * (-((n + 1 : ℝ) * (I_real + ε))) = r := by
      rw [← hr_eq]
      field_simp
    linarith
  have hc_tendsto : Tendsto (fun n : ℕ ↦
      ((n + 1 : ℝ))⁻¹ * Real.log ((ν₀ {x₀}).toReal / 2)) atTop (𝓝 0) := by
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat.mul_const
      (Real.log ((ν₀ {x₀}).toReal / 2))
  have ht_real : Tendsto (fun n : ℕ ↦ r + ((n + 1 : ℝ))⁻¹ * Real.log ((ν₀ {x₀}).toReal / 2))
      atTop (𝓝 (r + 0)) := tendsto_const_nhds.add hc_tendsto
  have ht : Tendsto (fun n : ℕ ↦ ((r : ℝ) : EReal) +
      (((((n + 1 : ℝ))⁻¹ * Real.log ((ν₀ {x₀}).toReal / 2) : ℝ)) : EReal))
      atTop (𝓝 ((r : ℝ) : EReal)) := by
    simpa only [← EReal.coe_add, add_zero] using EReal.tendsto_coe.mpr ht_real
  have hlim_rhs : liminf (fun n : ℕ ↦
      ((r : ℝ) : EReal) +
        (((((n + 1 : ℝ))⁻¹ * Real.log ((ν₀ {x₀}).toReal / 2) : ℝ)) : EReal)) atTop =
      (r : EReal) := ht.liminf_eq
  exact absurd (hlim_rhs ▸ liminf_le_liminf hev_log) (not_le_of_gt hr)

private lemma pairLDP_lower_bound [Fintype α] [Nonempty α] [DecidableEq α]
    [MeasurableSpace α] [DiscreteMeasurableSpace α] {P : Matrix α α ℝ}
    (hP : P ∈ Matrix.rowStochastic ℝ α) (hirr : P.IsIrreducible)
    (ν₀ : Measure α) [IsProbabilityMeasure ν₀] (G : Set (α × α → ℝ)) (hG : IsOpen G) :
    -((⨅ Q ∈ G, markovPairRate P Q : ℝ≥0∞) : EReal) ≤
      liminf (fun n : ℕ ↦ ((((n + 1 : ℝ≥0))⁻¹ : ℝ≥0) : ℝ) * ENNReal.log
        (((markovChainLaw ν₀ (markovTransitionKernel hP)).map (markovPairEmpirical n)) G))
        atTop := by
  rw [EReal.neg_le, EReal.coe_ennreal_iInf]
  refine le_iInf fun Q ↦ ?_
  rw [EReal.coe_ennreal_iInf]
  refine le_iInf fun hQG ↦ EReal.neg_le.mp ?_
  rcases eq_top_or_lt_top (markovPairRate P Q) with htop | hlt
  · rw [htop, EReal.coe_ennreal_top, EReal.neg_top]
    exact bot_le
  · have hmem : IsShiftBalancedPairProb Q ∧ ∀ a b : α, P a b ≤ 0 → Q (a, b) = 0 := by
      by_contra hnot
      exact hlt.ne (markovPairRate_eq_top_of_not hnot)
    obtain ⟨hQ_nonneg, hQ_sum, hQ_bal⟩ := isShiftBalancedPairProb_iff.mp hmem.1
    obtain ⟨π, ⟨hπ_pos, hπ_sum, hπP⟩, _⟩ :=
      Matrix.existsUnique_stationaryVec_of_isIrreducible_rowStochastic hP hirr
    let QP : α × α → ℝ := fun q ↦ π q.1 * P q.1 q.2
    have hQP_zero : markovPairRate P QP = 0 :=
      (markovPairRate_eq_zero_iff hP hirr hπ_pos hπ_sum hπP QP).mpr fun _ _ ↦ rfl
    have hcont : Continuous (fun θ : ℝ ↦ (1 - θ) • Q + θ • QP) := by fun_prop
    have hnhds : (fun θ : ℝ ↦ (1 - θ) • Q + θ • QP) ⁻¹' G ∈ 𝓝 (0 : ℝ) :=
      (hcont.tendsto 0).eventually (by simpa using hG.mem_nhds hQG)
    obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.mem_nhds_iff.mp hnhds
    let θ₀ : ℝ := min (1 / 2) (δ / 2)
    have hθ₀_pos : 0 < θ₀ := lt_min (by norm_num) (half_pos hδ_pos)
    have hθ₀_lt1 : θ₀ < 1 := (min_le_left _ _).trans_lt (by norm_num)
    have hθ₀_ball : θ₀ ∈ Metric.ball (0 : ℝ) δ := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hθ₀_pos]
      exact (min_le_right _ _).trans_lt (half_lt_self hδ_pos)
    let Qθ : α × α → ℝ := (1 - θ₀) • Q + θ₀ • QP
    have hQθ_G : Qθ ∈ G := hδ_ball hθ₀_ball
    let t₁ : ℝ≥0 := ⟨1 - θ₀, sub_nonneg.mpr hθ₀_lt1.le⟩
    let t₂ : ℝ≥0 := ⟨θ₀, hθ₀_pos.le⟩
    have ht_sum : t₁ + t₂ = 1 :=
      Subtype.ext (show ((t₁ + t₂ : ℝ≥0) : ℝ) = 1 by change (1 - θ₀) + θ₀ = 1; ring)
    have hQθ_rate_le : markovPairRate P Qθ ≤ markovPairRate P Q := by
      calc markovPairRate P Qθ
          ≤ (t₁ : ℝ≥0∞) * markovPairRate P Q + (t₂ : ℝ≥0∞) * markovPairRate P QP :=
            markovPairRate_combo_le hP ht_sum Q QP
        _ = (t₁ : ℝ≥0∞) * markovPairRate P Q := by rw [hQP_zero, mul_zero, add_zero]
        _ ≤ 1 * markovPairRate P Q := by
            refine mul_le_mul_of_nonneg_right ?_ bot_le
            have ht1_le : t₁ ≤ 1 := NNReal.coe_le_coe.mp (show (t₁ : ℝ) ≤ 1 by
              change 1 - θ₀ ≤ 1; linarith)
            exact_mod_cast ht1_le
        _ = markovPairRate P Q := one_mul _
    have hQθ_bal : IsShiftBalancedPairProb Qθ := by
      have hQP_nonneg : ∀ q : α × α, 0 ≤ QP q := fun q ↦
        mul_nonneg (hπ_pos q.1).le (nonneg_of_mem_rowStochastic hP)
      have hQP_sum : ∑ q : α × α, QP q = 1 := by
        rw [Fintype.sum_prod_type]
        simp only [QP, ← Finset.mul_sum, sum_row_of_mem_rowStochastic hP, mul_one, hπ_sum]
      have hQP_bal : ∀ a : α, (∑ b : α, QP (a, b)) = ∑ b : α, QP (b, a) := fun a ↦ by
        simp only [QP, ← Finset.mul_sum, sum_row_of_mem_rowStochastic hP a, mul_one]
        simpa only [Matrix.vecMul_apply_eq_sum] using (congrFun hπP a).symm
      refine isShiftBalancedPairProb_iff.mpr
        ⟨fun q ↦ add_nonneg (mul_nonneg (sub_nonneg.mpr hθ₀_lt1.le) (hQ_nonneg q))
          (mul_nonneg hθ₀_pos.le (hQP_nonneg q)), ?_, fun a ↦ ?_⟩
      · simp only [Qθ, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
          ← Finset.mul_sum, hQ_sum, hQP_sum, mul_one]
        ring
      · simp only [Qθ, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
          ← Finset.mul_sum, hQ_bal a, hQP_bal a]
    have hQθ_supp : ∀ a b : α, 0 < Qθ (a, b) ↔ 0 < P a b := fun a b ↦ by
      constructor
      · intro hpos
        by_contra hle
        have hP0 : P a b ≤ 0 := not_lt.mp hle
        have hQ0 : Q (a, b) = 0 := hmem.2 a b hP0
        have hPeq0 : P a b = 0 := le_antisymm hP0 (nonneg_of_mem_rowStochastic hP)
        simp [Qθ, QP, hQ0, hPeq0] at hpos
      · intro hPpos
        have h1 : 0 ≤ (1 - θ₀) * Q (a, b) :=
          mul_nonneg (sub_nonneg.mpr hθ₀_lt1.le) (hQ_nonneg (a, b))
        have h2 : 0 < θ₀ * (π a * P a b) := mul_pos hθ₀_pos (mul_pos (hπ_pos a) hPpos)
        change 0 < (1 - θ₀) * Q (a, b) + θ₀ * (π a * P a b)
        linarith
    have hlow := pairLDP_lower_bound_of_pos_support hP hirr ν₀ hG hQθ_G hQθ_bal hQθ_supp
    exact (EReal.neg_le_neg_iff.mpr (EReal.coe_ennreal_le_coe_ennreal_iff.mpr hQθ_rate_le)).trans
      hlow

/-- **Empirical pair large deviation principle (Dembo–Zeitouni Theorem 3.1.13)**: for any
nonempty finite discrete state space `α`, irreducible row-stochastic transition matrix `P`, and
initial probability measure `ν₀`, the pushforward laws of `markovPairEmpirical n` under
`markovChainLaw ν₀ (markovTransitionKernel hP)` satisfy the full large deviation principle on
`α × α → ℝ` along `atTop` at speed `(n + 1)⁻¹` with good rate function `markovPairRate P`. -/
theorem hasLDP_markovPairEmpirical [Fintype α] [Nonempty α] [DecidableEq α]
    [MeasurableSpace α] [DiscreteMeasurableSpace α] {P : Matrix α α ℝ}
    (hP : P ∈ Matrix.rowStochastic ℝ α) (hirr : P.IsIrreducible)
    (ν₀ : Measure α) [IsProbabilityMeasure ν₀] :
    HasLDP atTop (fun n : ℕ ↦ ((n + 1 : ℝ≥0))⁻¹)
      (fun n ↦ (markovChainLaw ν₀ (markovTransitionKernel hP)).map (markovPairEmpirical n))
      (markovPairRate P) where
  lowerSemicontinuous := (isGoodRateFunction_markovPairRate P).lowerSemicontinuous
  lower_bound := pairLDP_lower_bound hP hirr ν₀
  upper_bound := pairLDP_upper_bound hP ν₀

end PairLDP

end ProbabilityTheory
