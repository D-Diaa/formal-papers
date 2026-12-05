module

public import PaperLib.Optimization.ChanceConstrained.Basic
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Probability.Distributions.Gaussian.Quantile

import Mathlib.Probability.Moments.SubGaussian

/-!
# Sample-Based Concentration Bounds, Replications, and Penalty Reformulations

Reusable probability and optimization infrastructure for sample-based joint chance-constrained
programming (JCC) under standard Lean axioms:

1. **Hoeffding concentration for empirical JCC rates (Luedtke–Ahmed 2008)**: upper- and lower-tail
   exponential concentration bounds for `ChanceConstrained.sampleJCCViolationRate`, lower-bound
   feasibility probability under conservative risk budgets `γ ≤ γHat`, explicit sample-size
   thresholds `ChanceConstrained.luedtkeAhmedLowerSampleBound` and
   `ChanceConstrained.luedtkeAhmedLowerSampleSize`, bad-decision tail bounds under `γHat ≤ γ`, and
   finite-decision sample average approximation (SAA) union-bound and `Filter.Tendsto` convergence.
2. **$M$-replication lower-bound confidence amplification**: deterministic optimal-value lower
   bound over sampled feasible decisions, independent $M$-replication union amplification from
   `1 - δ` to `1 - δ ^ M`, and confidence amplification for the minimum of $M$ replication
   estimators.
3. **$L^1$ hinge penalty reformulation and cardinality equivalence**: signed violation-split
   feasibility `ChanceConstrained.IsViolationSplit`, canonical tight violation and surplus slacks
   `ChanceConstrained.tightViolationSlack` and `ChanceConstrained.tightSurplusSlack`, minimality and
   complementarity characterizations, bridges to `ChanceConstrained.sampleJCCRate` and
   `ChanceConstrained.sampleJCCViolationRate`, exact ceiling/floor cardinality equivalence, and
   Lagrange penalty monotonicity.
4. **Binomial normal-quantile upper bound**: `ChanceConstrained.binomialNormalUpperBound`, closed
   form via `Real.erfInv`, conservative dominance, worst-case variance bound, anti-monotonicity in
   sample size `N` and risk level `δ`, and boundary evaluations at `0` and `1`.
5. **Penalty-sign sharpness**: a negative-penalty counterexample showing that objective
   monotonicity reverses when `α < 0`.

## Main declarations

- **Hoeffding & SAA**: `ChanceConstrained.measureReal_sampleJCCViolationRate_ge_le`,
  `ChanceConstrained.measureReal_sampleJCCViolationRate_le_le`,
  `ChanceConstrained.le_measureReal_isSampleJCCFeasible`,
  `ChanceConstrained.luedtkeAhmedLowerSampleBound`,
  `ChanceConstrained.luedtkeAhmedLowerSampleSize`,
  `ChanceConstrained.exp_neg_two_mul_le_of_luedtkeAhmedLowerSampleSize_le`,
  `ChanceConstrained.one_sub_le_measureReal_isSampleJCCFeasible_of_sampleSize`,
  `ChanceConstrained.measureReal_isSampleJCCFeasible_le_of_not_isMeasureJCCFeasible`,
  `ChanceConstrained.measureReal_exists_bad_isSampleJCCFeasible_le`,
  `ChanceConstrained.tendsto_measureReal_forall_isSampleJCCFeasible_implies`.
- **$M$-replication**: `ChanceConstrained.sInf_image_isSampleJCCFeasible_le`,
  `ChanceConstrained.one_sub_pow_le_measureReal_iUnion`,
  `ChanceConstrained.one_sub_le_measureReal_iUnion`,
  `ChanceConstrained.one_sub_pow_le_measureReal_inf'_le`,
  `ChanceConstrained.one_sub_le_measureReal_inf'_le`.
- **$L^1$ hinge & cardinality**: `ChanceConstrained.IsViolationSplit`,
  `ChanceConstrained.tightViolationSlack`, `ChanceConstrained.tightSurplusSlack`,
  `ChanceConstrained.isViolationSplit_tight`,
  `ChanceConstrained.sum_tightViolationSlack_le_of_isViolationSplit`,
  `ChanceConstrained.eq_tightViolationSlack_of_isViolationSplit_of_mul_eq_zero`,
  `ChanceConstrained.sampleJCCRate_fin_one_eq_card_div`,
  `ChanceConstrained.sampleJCCViolationRate_fin_one_eq_card_div`,
  `ChanceConstrained.ceil_one_sub_mul_le_card_iff_card_compl_le_floor_mul`,
  `ChanceConstrained.isSampleJCCFeasible_fin_one_iff_ceil_card_le`,
  `ChanceConstrained.isSampleJCCFeasible_fin_one_iff_card_le_floor`,
  `ChanceConstrained.penalty_sum_anti_and_obj_mono`.
- **Binomial normal bound & sharpness**: `ChanceConstrained.binomialNormalUpperBound`,
  `ChanceConstrained.binomialNormalUpperBound_eq_erfInv`,
  `ChanceConstrained.le_binomialNormalUpperBound`,
  `ChanceConstrained.binomialNormalUpperBound_le_worstCase`,
  `ChanceConstrained.binomialNormalUpperBound_anti_sampleSize`,
  `ChanceConstrained.binomialNormalUpperBound_anti_delta`,
  `ChanceConstrained.binomialNormalUpperBound_zero`,
  `ChanceConstrained.binomialNormalUpperBound_one`,
  `ChanceConstrained.exists_negative_penalty_reverses_obj_mono`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace ChanceConstrained

/-! ### 1. Hoeffding concentration for empirical JCC rates (Luedtke–Ahmed 2008) -/

section HoeffdingConcentration

private lemma isProbabilityMeasure_of_map_eq
    {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {P : Measure Ξ} {N : ℕ} (hN : 0 < N)
    {ξ : Fin N → Ω → Ξ} (h_meas : ∀ i, Measurable (ξ i)) (h_law : ∀ i, μ.map (ξ i) = P) :
    IsProbabilityMeasure P := ⟨by
  rw [← h_law ⟨0, hN⟩, Measure.map_apply (h_meas ⟨0, hN⟩) MeasurableSet.univ,
    Set.preimage_univ, measure_univ]⟩

private lemma integral_compl_indicator_comp_eq
    {Ω Ξ X : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {μ : Measure Ω} {P : Measure Ξ} {m : ℕ} {g : Fin m → X → Ξ → ℝ} {x : X}
    {ξ : Ω → Ξ} (h_meas : Measurable ξ) (h_law : μ.map ξ = P)
    (hm : MeasurableSet (jointSatisfiedEvent g x)) :
    μ[fun ω ↦ (jointSatisfiedEvent g x)ᶜ.indicator (1 : Ξ → ℝ) (ξ ω)] =
      P.real (jointSatisfiedEvent g x)ᶜ := by
  have hind : AEStronglyMeasurable ((jointSatisfiedEvent g x)ᶜ.indicator (1 : Ξ → ℝ))
      (μ.map ξ) := (measurable_const.indicator hm.compl).aestronglyMeasurable
  change ∫ ω, (jointSatisfiedEvent g x)ᶜ.indicator (1 : Ξ → ℝ) (ξ ω) ∂μ =
    P.real (jointSatisfiedEvent g x)ᶜ
  rw [← integral_map h_meas.aemeasurable hind, h_law, integral_indicator_one hm.compl]

private lemma hasSubgaussianMGF_centered_violation_indicator
    {Ω Ξ X : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {P : Measure Ξ}
    {m : ℕ} {g : Fin m → X → Ξ → ℝ} {x : X} {ξ : Ω → Ξ}
    (h_meas : Measurable ξ) (h_law : μ.map ξ = P)
    (hm : MeasurableSet (jointSatisfiedEvent g x)) :
    HasSubgaussianMGF
      (fun ω ↦ (jointSatisfiedEvent g x)ᶜ.indicator (1 : Ξ → ℝ) (ξ ω) -
        P.real (jointSatisfiedEvent g x)ᶜ)
      ((‖(1 : ℝ) - 0‖₊ / 2) ^ 2) μ := by
  have hae : AEMeasurable
      (fun ω ↦ (jointSatisfiedEvent g x)ᶜ.indicator (1 : Ξ → ℝ) (ξ ω)) μ :=
    ((measurable_const.indicator hm.compl).comp h_meas).aemeasurable
  have hb : ∀ᵐ ω ∂μ,
      (jointSatisfiedEvent g x)ᶜ.indicator (1 : Ξ → ℝ) (ξ ω) ∈ Set.Icc (0 : ℝ) 1 :=
    ae_of_all μ fun ω ↦ by by_cases hmem : ξ ω ∈ (jointSatisfiedEvent g x)ᶜ <;> simp [hmem]
  have hsub := ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc hae hb
  rwa [integral_compl_indicator_comp_eq h_meas h_law hm] at hsub

private lemma measurable_sampleJCCRate
    {Ω Ξ X : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {m N : ℕ} {g : Fin m → X → Ξ → ℝ} {x : X} {ξ : Fin N → Ω → Ξ}
    (h_meas : ∀ i, Measurable (ξ i)) (hm : MeasurableSet (jointSatisfiedEvent g x)) :
    Measurable fun ω ↦ sampleJCCRate g x (fun i ↦ ξ i ω) := by
  simp_rw [sampleJCCRate_def]
  exact measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ ↦
    (measurable_const.indicator hm).comp (h_meas i))

private lemma measurableSet_isSampleJCCFeasible
    {Ω Ξ X : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {m N : ℕ} {g : Fin m → X → Ξ → ℝ} {γHat : ℝ} {x : X} {ξ : Fin N → Ω → Ξ}
    (h_meas : ∀ i, Measurable (ξ i)) (hm : MeasurableSet (jointSatisfiedEvent g x)) :
    MeasurableSet {ω | IsSampleJCCFeasible g (fun i ↦ ξ i ω) γHat x} := by
  simp_rw [isSampleJCCFeasible_iff]
  exact measurableSet_le measurable_const (measurable_sampleJCCRate h_meas hm)

private lemma hoeffding_exponent_eq {N : ℕ} (hN : 0 < N) (ε : ℝ) :
    -((N : ℝ) * ε) ^ 2 / (2 * ((∑ _i : Fin N, (‖(1 : ℝ) - 0‖₊ / 2) ^ 2 : ℝ≥0) : ℝ)) =
      -2 * (N : ℝ) * ε ^ 2 := by
  have hnorm : (((‖(1 : ℝ) - 0‖₊ / 2) ^ 2 : ℝ≥0) : ℝ) = 1 / 4 := by norm_num
  rw [NNReal.coe_sum, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, hnorm]
  field_simp [Nat.cast_ne_zero.mpr hN.ne']; ring

private lemma hoeffding_signed_centered_sum_le
    {Ω Ξ X : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {P : Measure Ξ}
    {m N : ℕ} (hN : 0 < N) {g : Fin m → X → Ξ → ℝ} {x : X} {ξ : Fin N → Ω → Ξ}
    (h_indep : ProbabilityTheory.iIndepFun ξ μ) (h_meas : ∀ i, Measurable (ξ i))
    (h_law : ∀ i, μ.map (ξ i) = P) (hm : MeasurableSet (jointSatisfiedEvent g x))
    {ε s : ℝ} (hε : 0 ≤ ε) (hs : s = 1 ∨ s = -1) :
    μ.real {ω | (N : ℝ) * ε ≤ ∑ i : Fin N,
        s * ((jointSatisfiedEvent g x)ᶜ.indicator (1 : Ξ → ℝ) (ξ i ω) -
          P.real (jointSatisfiedEvent g x)ᶜ)} ≤
      Real.exp (-2 * (N : ℝ) * ε ^ 2) := by
  let φ : Ξ → ℝ := fun z ↦
    s * ((jointSatisfiedEvent g x)ᶜ.indicator (1 : Ξ → ℝ) z - P.real (jointSatisfiedEvent g x)ᶜ)
  have hφ : Measurable φ :=
    measurable_const.mul ((measurable_const.indicator hm.compl).sub_const _)
  have h_subG : ∀ i ∈ (Finset.univ : Finset (Fin N)),
      HasSubgaussianMGF (fun ω ↦ φ (ξ i ω)) ((‖(1 : ℝ) - 0‖₊ / 2) ^ 2) μ := by
    intro i _
    have hbase := hasSubgaussianMGF_centered_violation_indicator (h_meas i) (h_law i) hm
    rcases hs with rfl | rfl
    · simpa [φ] using hbase
    · have hneg : HasSubgaussianMGF (fun ω ↦ -((jointSatisfiedEvent g x)ᶜ.indicator (1 : Ξ → ℝ)
          (ξ i ω) - P.real (jointSatisfiedEvent g x)ᶜ)) ((‖(1 : ℝ) - 0‖₊ / 2) ^ 2) μ :=
        hbase.neg
      simpa [φ, neg_sub] using hneg
  have h_hoeff := ProbabilityTheory.HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun
    (h_indep.comp (fun _ ↦ φ) (fun _ ↦ hφ)) h_subG (mul_nonneg (Nat.cast_nonneg N) hε)
  exact h_hoeff.trans_eq (by rw [hoeffding_exponent_eq hN ε])

/-- Upper-tail Hoeffding concentration bound for the empirical joint-constraint violation rate
`sampleJCCViolationRate` over `N > 0` i.i.d. scenarios. -/
theorem measureReal_sampleJCCViolationRate_ge_le
    {Ω Ξ X : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {P : Measure Ξ}
    {m N : ℕ} (hN : 0 < N) {g : Fin m → X → Ξ → ℝ} {x : X} {ξ : Fin N → Ω → Ξ}
    (h_indep : ProbabilityTheory.iIndepFun ξ μ) (h_meas : ∀ i, Measurable (ξ i))
    (h_law : ∀ i, μ.map (ξ i) = P) (hm : MeasurableSet (jointSatisfiedEvent g x))
    {ε : ℝ} (hε : 0 ≤ ε) :
    μ.real {ω | P.real (jointSatisfiedEvent g x)ᶜ + ε ≤
        sampleJCCViolationRate g x (fun i ↦ ξ i ω)} ≤
      Real.exp (-2 * (N : ℝ) * ε ^ 2) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hset : {ω | P.real (jointSatisfiedEvent g x)ᶜ + ε ≤
      sampleJCCViolationRate g x (fun i ↦ ξ i ω)} =
      {ω | (N : ℝ) * ε ≤ ∑ i : Fin N,
        (1 : ℝ) * ((jointSatisfiedEvent g x)ᶜ.indicator (1 : Ξ → ℝ) (ξ i ω) -
          P.real (jointSatisfiedEvent g x)ᶜ)} := by
    ext ω
    simp only [Set.mem_ofPred_eq, one_mul, sampleJCCViolationRate_def, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← div_eq_inv_mul, le_div_iff₀ hN_pos]
    constructor <;> intro h <;> linarith
  rw [hset]
  exact hoeffding_signed_centered_sum_le hN h_indep h_meas h_law hm hε (Or.inl rfl)

/-- Lower-tail Hoeffding concentration bound for the empirical joint-constraint violation rate
`sampleJCCViolationRate` over `N > 0` i.i.d. scenarios. -/
theorem measureReal_sampleJCCViolationRate_le_le
    {Ω Ξ X : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {P : Measure Ξ}
    {m N : ℕ} (hN : 0 < N) {g : Fin m → X → Ξ → ℝ} {x : X} {ξ : Fin N → Ω → Ξ}
    (h_indep : ProbabilityTheory.iIndepFun ξ μ) (h_meas : ∀ i, Measurable (ξ i))
    (h_law : ∀ i, μ.map (ξ i) = P) (hm : MeasurableSet (jointSatisfiedEvent g x))
    {ε : ℝ} (hε : 0 ≤ ε) :
    μ.real {ω | sampleJCCViolationRate g x (fun i ↦ ξ i ω) ≤
        P.real (jointSatisfiedEvent g x)ᶜ - ε} ≤
      Real.exp (-2 * (N : ℝ) * ε ^ 2) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hset : {ω | sampleJCCViolationRate g x (fun i ↦ ξ i ω) ≤
      P.real (jointSatisfiedEvent g x)ᶜ - ε} =
      {ω | (N : ℝ) * ε ≤ ∑ i : Fin N,
        (-1 : ℝ) * ((jointSatisfiedEvent g x)ᶜ.indicator (1 : Ξ → ℝ) (ξ i ω) -
          P.real (jointSatisfiedEvent g x)ᶜ)} := by
    ext ω
    simp only [Set.mem_ofPred_eq, neg_one_mul, sampleJCCViolationRate_def, Finset.sum_neg_distrib,
      Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← div_eq_inv_mul,
      div_le_iff₀ hN_pos, sub_mul]
    constructor <;> intro h <;> linarith
  rw [hset]
  exact hoeffding_signed_centered_sum_le hN h_indep h_meas h_law hm hε (Or.inr rfl)

/-- Lower-bound sample-JCC feasibility probability: if `x` is `IsMeasureJCCFeasible P g γ x` and
`γ ≤ γHat`, then `x` is `IsSampleJCCFeasible` at slackened tolerance `γHat` with probability at
least `1 - Real.exp (-2 * (N : ℝ) * (γHat - γ) ^ 2)`. -/
theorem le_measureReal_isSampleJCCFeasible
    {Ω Ξ X : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {P : Measure Ξ}
    {m N : ℕ} (hN : 0 < N) {g : Fin m → X → Ξ → ℝ} {γ γHat : ℝ} {x : X}
    {ξ : Fin N → Ω → Ξ} (h_indep : ProbabilityTheory.iIndepFun ξ μ)
    (h_meas : ∀ i, Measurable (ξ i)) (h_law : ∀ i, μ.map (ξ i) = P)
    (hm : MeasurableSet (jointSatisfiedEvent g x)) (hγ : γ ≤ γHat)
    (hfeas : IsMeasureJCCFeasible P g γ x) :
    1 - Real.exp (-2 * (N : ℝ) * (γHat - γ) ^ 2) ≤
      μ.real {ω | IsSampleJCCFeasible g (fun i ↦ ξ i ω) γHat x} := by
  let instP : IsProbabilityMeasure P := isProbabilityMeasure_of_map_eq hN h_meas h_law
  have hP_le : P.real (jointSatisfiedEvent g x)ᶜ ≤ γ := by
    rw [probReal_compl_eq_one_sub hm]; rw [isMeasureJCCFeasible_iff] at hfeas; linarith
  let S : Set Ω := {ω | IsSampleJCCFeasible g (fun i ↦ ξ i ω) γHat x}
  have hS_meas : MeasurableSet S := measurableSet_isSampleJCCFeasible h_meas hm
  have hcompl_sub : Sᶜ ⊆ {ω | P.real (jointSatisfiedEvent g x)ᶜ + (γHat - γ) ≤
      sampleJCCViolationRate g x (fun i ↦ ξ i ω)} := by
    intro ω hω
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, S] at hω ⊢
    rw [isSampleJCCFeasible_iff_violationRate_le hN] at hω
    linarith [not_le.mp hω]
  have htail : μ.real Sᶜ ≤ Real.exp (-2 * (N : ℝ) * (γHat - γ) ^ 2) :=
    (measureReal_mono hcompl_sub).trans
      (measureReal_sampleJCCViolationRate_ge_le hN h_indep h_meas h_law hm (sub_nonneg.mpr hγ))
  rw [probReal_compl_eq_one_sub hS_meas] at htail
  linarith

/-- Explicit Luedtke–Ahmed real lower-bound sample-size formula
`(1 / (2 * (γHat - γ) ^ 2)) * Real.log (1 / δ)`. -/
noncomputable def luedtkeAhmedLowerSampleBound (γ γHat δ : ℝ) : ℝ :=
  (1 / (2 * (γHat - γ) ^ 2)) * Real.log (1 / δ)

theorem luedtkeAhmedLowerSampleBound_def (γ γHat δ : ℝ) :
    luedtkeAhmedLowerSampleBound γ γHat δ =
      (1 / (2 * (γHat - γ) ^ 2)) * Real.log (1 / δ) := by rfl

@[simp, grind =] theorem luedtkeAhmedLowerSampleBound_one (γ γHat : ℝ) :
    luedtkeAhmedLowerSampleBound γ γHat 1 = 0 := by simp [luedtkeAhmedLowerSampleBound_def]

@[simp, grind =] theorem luedtkeAhmedLowerSampleBound_self (γ δ : ℝ) :
    luedtkeAhmedLowerSampleBound γ γ δ = 0 := by simp [luedtkeAhmedLowerSampleBound_def]

/-- Nonnegativity of `luedtkeAhmedLowerSampleBound` for `δ ∈ (0, 1]`. -/
theorem luedtkeAhmedLowerSampleBound_nonneg {γ γHat δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    0 ≤ luedtkeAhmedLowerSampleBound γ γHat δ :=
  mul_nonneg (by positivity) (Real.log_nonneg ((one_le_div hδ0).mpr hδ1))

/-- Explicit Luedtke–Ahmed integer sample size
`max 1 (Nat.ceil (luedtkeAhmedLowerSampleBound γ γHat δ))`. -/
noncomputable def luedtkeAhmedLowerSampleSize (γ γHat δ : ℝ) : ℕ :=
  max 1 (Nat.ceil (luedtkeAhmedLowerSampleBound γ γHat δ))

theorem luedtkeAhmedLowerSampleSize_def (γ γHat δ : ℝ) :
    luedtkeAhmedLowerSampleSize γ γHat δ =
      max 1 (Nat.ceil (luedtkeAhmedLowerSampleBound γ γHat δ)) := by rfl

@[simp, grind =] theorem luedtkeAhmedLowerSampleSize_one (γ γHat : ℝ) :
    luedtkeAhmedLowerSampleSize γ γHat 1 = 1 := by simp [luedtkeAhmedLowerSampleSize_def]

@[simp, grind =] theorem luedtkeAhmedLowerSampleSize_self (γ δ : ℝ) :
    luedtkeAhmedLowerSampleSize γ γ δ = 1 := by simp [luedtkeAhmedLowerSampleSize_def]

@[simp] theorem luedtkeAhmedLowerSampleSize_pos (γ γHat δ : ℝ) :
    0 < luedtkeAhmedLowerSampleSize γ γHat δ := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)

@[simp] theorem one_le_luedtkeAhmedLowerSampleSize (γ γHat δ : ℝ) :
    1 ≤ luedtkeAhmedLowerSampleSize γ γHat δ := le_max_left _ _

/-- Any sample count `N ≥ luedtkeAhmedLowerSampleSize γ γHat δ` keeps the Hoeffding error tail at
most `δ` when `γ < γHat` and `0 < δ` (in particular for `δ ∈ (0, 1]`). -/
theorem exp_neg_two_mul_le_of_luedtkeAhmedLowerSampleSize_le
    {γ γHat δ : ℝ} {N : ℕ} (hγ : γ < γHat) (hδ0 : 0 < δ)
    (hN : luedtkeAhmedLowerSampleSize γ γHat δ ≤ N) :
    Real.exp (-2 * (N : ℝ) * (γHat - γ) ^ 2) ≤ δ := by
  have hbound_le : luedtkeAhmedLowerSampleBound γ γHat δ ≤ (N : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr
      ((le_max_right 1 _).trans (luedtkeAhmedLowerSampleSize_def γ γHat δ ▸ hN)))
  rw [luedtkeAhmedLowerSampleBound_def] at hbound_le
  have hgap : 0 < 2 * (γHat - γ) ^ 2 := by positivity
  have hlog : Real.log (1 / δ) ≤ 2 * (N : ℝ) * (γHat - γ) ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hbound_le hgap.le
    rw [← mul_assoc, mul_one_div_cancel hgap.ne', one_mul] at hmul; linarith
  have hexp_le : -2 * (N : ℝ) * (γHat - γ) ^ 2 ≤ Real.log δ := by
    rw [one_div, Real.log_inv] at hlog; linarith
  exact (Real.exp_le_exp.mpr hexp_le).trans_eq (Real.exp_log hδ0)

/-- Explicit sample-size guarantee: when `γ < γHat`, `0 < δ` (in particular for `δ ∈ (0, 1]`),
`luedtkeAhmedLowerSampleSize γ γHat δ ≤ N`, and `IsMeasureJCCFeasible P g γ x`, the sample JCC at
tolerance `γHat` is feasible with probability at least `1 - δ`. -/
theorem one_sub_le_measureReal_isSampleJCCFeasible_of_sampleSize
    {Ω Ξ X : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {P : Measure Ξ}
    {m N : ℕ} {g : Fin m → X → Ξ → ℝ} {γ γHat δ : ℝ} {x : X}
    {ξ : Fin N → Ω → Ξ} (h_indep : ProbabilityTheory.iIndepFun ξ μ)
    (h_meas : ∀ i, Measurable (ξ i)) (h_law : ∀ i, μ.map (ξ i) = P)
    (hm : MeasurableSet (jointSatisfiedEvent g x))
    (hγ : γ < γHat) (hδ0 : 0 < δ)
    (hN : luedtkeAhmedLowerSampleSize γ γHat δ ≤ N)
    (hfeas : IsMeasureJCCFeasible P g γ x) :
    1 - δ ≤ μ.real {ω | IsSampleJCCFeasible g (fun i ↦ ξ i ω) γHat x} := by
  have hexp := exp_neg_two_mul_le_of_luedtkeAhmedLowerSampleSize_le hγ hδ0 hN
  have hprob := le_measureReal_isSampleJCCFeasible
    (lt_of_lt_of_le (luedtkeAhmedLowerSampleSize_pos γ γHat δ) hN)
    h_indep h_meas h_law hm hγ.le hfeas
  linarith

/-- Bad-decision upper tail: if `x` fails `IsMeasureJCCFeasible P g γ x` and `γHat ≤ γ`, then the
probability that `x` passes the tighter sample JCC `IsSampleJCCFeasible g _ γHat x` is at most
`Real.exp (-2 * (N : ℝ) * (γ - γHat) ^ 2)`. -/
theorem measureReal_isSampleJCCFeasible_le_of_not_isMeasureJCCFeasible
    {Ω Ξ X : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {P : Measure Ξ}
    {m N : ℕ} (hN : 0 < N) {g : Fin m → X → Ξ → ℝ} {γ γHat : ℝ} {x : X}
    {ξ : Fin N → Ω → Ξ} (h_indep : ProbabilityTheory.iIndepFun ξ μ)
    (h_meas : ∀ i, Measurable (ξ i)) (h_law : ∀ i, μ.map (ξ i) = P)
    (hm : MeasurableSet (jointSatisfiedEvent g x)) (hγ : γHat ≤ γ)
    (hnfeas : ¬ IsMeasureJCCFeasible P g γ x) :
    μ.real {ω | IsSampleJCCFeasible g (fun i ↦ ξ i ω) γHat x} ≤
      Real.exp (-2 * (N : ℝ) * (γ - γHat) ^ 2) := by
  let instP : IsProbabilityMeasure P := isProbabilityMeasure_of_map_eq hN h_meas h_law
  have hP_gt : γ < P.real (jointSatisfiedEvent g x)ᶜ := by
    rw [probReal_compl_eq_one_sub hm, isMeasureJCCFeasible_iff] at *; linarith [lt_of_not_ge hnfeas]
  have hsub : {ω | IsSampleJCCFeasible g (fun i ↦ ξ i ω) γHat x} ⊆
      {ω | sampleJCCViolationRate g x (fun i ↦ ξ i ω) ≤
        P.real (jointSatisfiedEvent g x)ᶜ - (γ - γHat)} := fun ω hω ↦ by
    simp only [Set.mem_ofPred_eq] at hω ⊢
    rw [isSampleJCCFeasible_iff_violationRate_le hN] at hω; linarith
  exact (measureReal_mono hsub).trans
    (measureReal_sampleJCCViolationRate_le_le hN h_indep h_meas h_law hm (sub_nonneg.mpr hγ))

/-- Finite-decision SAA union bound: over any finite candidate set `D : Finset X` with measurable
joint-satisfaction events, the probability that some true-infeasible decision in `D` appears
sample-JCC feasible at tightened level `γHat ≤ γ` is at most
`(D.card : ℝ) * Real.exp (-2 * (N : ℝ) * (γ - γHat) ^ 2)`. -/
theorem measureReal_exists_bad_isSampleJCCFeasible_le
    {Ω Ξ X : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {P : Measure Ξ}
    {m N : ℕ} (hN : 0 < N) {g : Fin m → X → Ξ → ℝ} {γ γHat : ℝ} (D : Finset X)
    {ξ : Fin N → Ω → Ξ} (h_indep : ProbabilityTheory.iIndepFun ξ μ)
    (h_meas : ∀ i, Measurable (ξ i)) (h_law : ∀ i, μ.map (ξ i) = P)
    (hmD : ∀ x ∈ D, MeasurableSet (jointSatisfiedEvent g x)) (hγ : γHat ≤ γ) :
    μ.real {ω | ∃ x ∈ D, IsSampleJCCFeasible g (fun i ↦ ξ i ω) γHat x ∧
        ¬ IsMeasureJCCFeasible P g γ x} ≤
      (D.card : ℝ) * Real.exp (-2 * (N : ℝ) * (γ - γHat) ^ 2) := by
  classical
  let badD : Finset X := D.filter fun x ↦ ¬ IsMeasureJCCFeasible P g γ x
  have hset : {ω | ∃ x ∈ D, IsSampleJCCFeasible g (fun i ↦ ξ i ω) γHat x ∧
      ¬ IsMeasureJCCFeasible P g γ x} =
      ⋃ x ∈ badD, {ω | IsSampleJCCFeasible g (fun i ↦ ξ i ω) γHat x} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_filter, badD]
    exact ⟨fun ⟨x, hxD, hf, hn⟩ ↦ ⟨x, ⟨hxD, hn⟩, hf⟩,
      fun ⟨x, ⟨hxD, hn⟩, hf⟩ ↦ ⟨x, hxD, hf, hn⟩⟩
  rw [hset]
  refine (measureReal_biUnion_finset_le badD _).trans ?_
  calc ∑ x ∈ badD, μ.real {ω | IsSampleJCCFeasible g (fun i ↦ ξ i ω) γHat x}
      ≤ ∑ _x ∈ badD, Real.exp (-2 * (N : ℝ) * (γ - γHat) ^ 2) :=
        Finset.sum_le_sum fun x hx ↦
          let hmem := Finset.mem_filter.mp hx
          measureReal_isSampleJCCFeasible_le_of_not_isMeasureJCCFeasible
            hN h_indep h_meas h_law (hmD x hmem.1) hγ hmem.2
    _ = (badD.card : ℝ) * Real.exp (-2 * (N : ℝ) * (γ - γHat) ^ 2) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (D.card : ℝ) * Real.exp (-2 * (N : ℝ) * (γ - γHat) ^ 2) :=
        mul_le_mul_of_nonneg_right
          (Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset _ D))) (Real.exp_pos _).le

/-- Asymptotic finite-decision SAA feasibility convergence: for a finite candidate set `D` and an
i.i.d. sequence `ξSeq : ℕ → Ω → Ξ`, if `γHat < γ`, then the probability that every
sample-feasible decision in `D` at tolerance `γHat` is genuinely measure-JCC feasible at tolerance
`γ` converges to `1` as `N → ∞`. -/
theorem tendsto_measureReal_forall_isSampleJCCFeasible_implies
    {Ω Ξ X : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {P : Measure Ξ}
    {m : ℕ} {g : Fin m → X → Ξ → ℝ} {γ γHat : ℝ} (D : Finset X)
    {ξSeq : ℕ → Ω → Ξ} (h_indep : ProbabilityTheory.iIndepFun ξSeq μ)
    (h_meas : ∀ i, Measurable (ξSeq i)) (h_law : ∀ i, μ.map (ξSeq i) = P)
    (hmD : ∀ x ∈ D, MeasurableSet (jointSatisfiedEvent g x)) (hγ : γHat < γ) :
    Filter.Tendsto
      (fun N : ℕ ↦ μ.real {ω | ∀ x ∈ D,
        IsSampleJCCFeasible g (fun i : Fin N ↦ ξSeq i ω) γHat x →
          IsMeasureJCCFeasible P g γ x})
      Filter.atTop (nhds 1) := by
  let good : ℕ → Set Ω := fun N ↦ {ω | ∀ x ∈ D,
    IsSampleJCCFeasible g (fun i : Fin N ↦ ξSeq i ω) γHat x → IsMeasureJCCFeasible P g γ x}
  have hgood_meas : ∀ N : ℕ, MeasurableSet (good N) := fun N ↦ by
    have h_eq : good N = ⋂ x ∈ D,
        ({ω | IsSampleJCCFeasible g (fun i : Fin N ↦ ξSeq i ω) γHat x}ᶜ ∪
          {ω | IsMeasureJCCFeasible P g γ x}) := by ext ω; simp [good, imp_iff_not_or]
    rw [h_eq]
    exact Finset.measurableSet_biInter D fun x hx ↦
      (measurableSet_isSampleJCCFeasible (fun i : Fin N ↦ h_meas i.val) (hmD x hx)).compl.union
        (MeasurableSet.const _)
  have hlin : Filter.Tendsto (fun N : ℕ ↦ -(2 * (γ - γHat) ^ 2) * (N : ℝ))
      Filter.atTop Filter.atBot :=
    Filter.Tendsto.const_mul_atTop_of_neg (neg_neg_iff_pos.mpr (by positivity))
      tendsto_natCast_atTop_atTop
  have hrate : Filter.Tendsto
      (fun N : ℕ ↦ (D.card : ℝ) * Real.exp (-2 * (N : ℝ) * (γ - γHat) ^ 2))
      Filter.atTop (nhds 0) := by
    have hexp : Filter.Tendsto
        (fun N : ℕ ↦ Real.exp (-2 * (N : ℝ) * (γ - γHat) ^ 2)) Filter.atTop (nhds 0) :=
      (Real.tendsto_exp_atBot.comp hlin).congr fun N ↦ by simp only [Function.comp_apply]; ring_nf
    simpa using tendsto_const_nhds.mul hexp
  have hcompl_ev : ∀ᶠ N : ℕ in Filter.atTop,
      μ.real (good N)ᶜ ≤ (D.card : ℝ) * Real.exp (-2 * (N : ℝ) * (γ - γHat) ^ 2) :=
    Filter.eventually_atTop.mpr ⟨1, fun N hN ↦ by
      have h_eq : (good N)ᶜ = {ω | ∃ x ∈ D, IsSampleJCCFeasible g (fun i : Fin N ↦ ξSeq i ω)
          γHat x ∧ ¬ IsMeasureJCCFeasible P g γ x} := by ext ω; simp [good]
      rw [h_eq]
      exact measureReal_exists_bad_isSampleJCCFeasible_le hN D (h_indep.precomp Fin.val_injective)
        (fun i ↦ h_meas i.val) (fun i ↦ h_law i.val) hmD hγ.le⟩
  have hcompl_tend : Filter.Tendsto (fun N : ℕ ↦ μ.real (good N)ᶜ) Filter.atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrate
      (Filter.Eventually.of_forall fun _ ↦ measureReal_nonneg) hcompl_ev
  rw [show (fun N : ℕ ↦ μ.real (good N)) = fun N : ℕ ↦ 1 - μ.real (good N)ᶜ from
    funext fun N ↦ by rw [probReal_compl_eq_one_sub (hgood_meas N), sub_sub_cancel]]
  simpa using tendsto_const_nhds.sub hcompl_tend

end HoeffdingConcentration

/-! ### 2. M-replication lower-bound confidence amplification -/

section MReplication

/-- Deterministic optimal-value lower bound: any feasible decision `xStar` with
`IsSampleJCCFeasible g ξSample γHat xStar` bounds the sample-JCC infimal objective value from
above whenever the image is bounded below. -/
theorem sInf_image_isSampleJCCFeasible_le
    {X Ξ : Type*} {m N : ℕ} {Xset : Set X} {obj : X → ℝ}
    {g : Fin m → X → Ξ → ℝ} {ξSample : Fin N → Ξ} {γHat : ℝ} {xStar : X}
    (hx : xStar ∈ Xset) (hfeas : IsSampleJCCFeasible g ξSample γHat xStar)
    (hbdd : BddBelow (obj '' {x ∈ Xset | IsSampleJCCFeasible g ξSample γHat x})) :
    sInf (obj '' {x ∈ Xset | IsSampleJCCFeasible g ξSample γHat x}) ≤ obj xStar :=
  csInf_le hbdd ⟨xStar, ⟨hx, hfeas⟩, rfl⟩

/-- Independent $M$-replication confidence amplification: if `M` independent measurable events
`A j` each occur with probability at least `1 - δ`, then their union occurs with probability at
least `1 - δ ^ M`. -/
theorem one_sub_pow_le_measureReal_iUnion
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {M : ℕ} {A : Fin M → Set Ω} (hA_meas : ∀ j, MeasurableSet (A j))
    (hA_indep : ProbabilityTheory.iIndepSet A μ) {δ : ℝ}
    (hA_prob : ∀ j, 1 - δ ≤ μ.real (A j)) :
    1 - δ ^ M ≤ μ.real (⋃ j : Fin M, A j) := by
  have h_indep_compl : μ (⋂ j : Fin M, (A j)ᶜ) = ∏ j : Fin M, μ (A j)ᶜ :=
    ((iIndepSet_iff_iIndep A μ).mp hA_indep).meas_iInter fun j ↦
      (MeasurableSpace.measurableSet_generateFrom (Set.mem_singleton (A j))).compl
  have hreal_prod : μ.real (⋃ j : Fin M, A j)ᶜ = ∏ j : Fin M, μ.real (A j)ᶜ := by
    rw [Set.compl_iUnion]; simp only [Measure.real, h_indep_compl, ENNReal.toReal_prod]
  have hprod_le : ∏ j : Fin M, μ.real (A j)ᶜ ≤ δ ^ M := by
    calc ∏ j : Fin M, μ.real (A j)ᶜ
        ≤ ∏ _j : Fin M, δ := Finset.prod_le_prod₀ (fun _ _ ↦ measureReal_nonneg) fun j _ ↦ by
          rw [probReal_compl_eq_one_sub (hA_meas j)]; linarith [hA_prob j]
      _ = δ ^ M := by simp
  have hcompl_le : μ.real (⋃ j : Fin M, A j)ᶜ ≤ δ ^ M := hreal_prod.trans_le hprod_le
  rw [probReal_compl_eq_one_sub (MeasurableSet.iUnion hA_meas)] at hcompl_le
  linarith

/-- Single-level corollary of `one_sub_pow_le_measureReal_iUnion` for `M > 0` and `0 ≤ δ ≤ 1`: the
union of independent events of probability at least `1 - δ` has probability at least `1 - δ`. -/
theorem one_sub_le_measureReal_iUnion
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {M : ℕ} (hM : 0 < M) {A : Fin M → Set Ω} (hA_meas : ∀ j, MeasurableSet (A j))
    (hA_indep : ProbabilityTheory.iIndepSet A μ) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hA_prob : ∀ j, 1 - δ ≤ μ.real (A j)) :
    1 - δ ≤ μ.real (⋃ j : Fin M, A j) := by
  have hpow : δ ^ M ≤ δ := (pow_le_pow_of_le_one hδ0 hδ1 hM).trans_eq (pow_one δ)
  linarith [one_sub_pow_le_measureReal_iUnion hA_meas hA_indep hA_prob]

/-- Replication-minimum confidence amplification: if `νHat j ω ≤ νStar` whenever `ω ∈ A j` for
independent measurable events `A j` each of probability at least `1 - δ` (`0 < M`), then the
minimum of `νHat j ω` over `j : Fin M` is at most `νStar` with probability at least `1 - δ ^ M`. -/
theorem one_sub_pow_le_measureReal_inf'_le
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {M : ℕ} (hM : 0 < M) {A : Fin M → Set Ω} (hA_meas : ∀ j, MeasurableSet (A j))
    (hA_indep : ProbabilityTheory.iIndepSet A μ) {δ : ℝ}
    (hA_prob : ∀ j, 1 - δ ≤ μ.real (A j))
    {νHat : Fin M → Ω → ℝ} {νStar : ℝ} (hν : ∀ j ω, ω ∈ A j → νHat j ω ≤ νStar) :
    1 - δ ^ M ≤
      μ.real {ω | Finset.univ.inf' ⟨⟨0, hM⟩, Finset.mem_univ _⟩ (fun j ↦ νHat j ω) ≤ νStar} := by
  have hsub : (⋃ j : Fin M, A j) ⊆
      {ω | Finset.univ.inf' ⟨⟨0, hM⟩, Finset.mem_univ _⟩ (fun j ↦ νHat j ω) ≤ νStar} := by
    intro ω hω
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hω
    exact (Finset.inf'_le (fun i ↦ νHat i ω) (Finset.mem_univ j)).trans (hν j ω hj)
  exact (one_sub_pow_le_measureReal_iUnion hA_meas hA_indep hA_prob).trans (measureReal_mono hsub)

/-- Single-level corollary of `one_sub_pow_le_measureReal_inf'_le` (`0 < M`, `0 ≤ δ ≤ 1`): the
replication minimum is at most `νStar` with probability at least `1 - δ`. -/
theorem one_sub_le_measureReal_inf'_le
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {M : ℕ} (hM : 0 < M) {A : Fin M → Set Ω} (hA_meas : ∀ j, MeasurableSet (A j))
    (hA_indep : ProbabilityTheory.iIndepSet A μ) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hA_prob : ∀ j, 1 - δ ≤ μ.real (A j))
    {νHat : Fin M → Ω → ℝ} {νStar : ℝ} (hν : ∀ j ω, ω ∈ A j → νHat j ω ≤ νStar) :
    1 - δ ≤
      μ.real {ω | Finset.univ.inf' ⟨⟨0, hM⟩, Finset.mem_univ _⟩ (fun j ↦ νHat j ω) ≤ νStar} := by
  have hpow : δ ^ M ≤ δ := (pow_le_pow_of_le_one hδ0 hδ1 hM).trans_eq (pow_one δ)
  linarith [one_sub_pow_le_measureReal_inf'_le hM hA_meas hA_indep hA_prob hν]

end MReplication

/-! ### 3. L¹ hinge penalty reformulation and cardinality threshold equivalence -/

section HingePenalty

section SplitDefs
variable {X Ξ : Type*} {N : ℕ} (h : X → Ξ → ℝ) (x : X) (ξ : Fin N → Ξ)

/-- Nonnegative signed split of constraint residuals: `0 ≤ βPlus n`, `0 ≤ βMinus n`, and
`h x (ξ n) + βPlus n - βMinus n = 0` for every sample `n : Fin N`. -/
def IsViolationSplit (βPlus βMinus : Fin N → ℝ) : Prop :=
  (∀ n, 0 ≤ βPlus n ∧ 0 ≤ βMinus n) ∧ ∀ n, h x (ξ n) + βPlus n - βMinus n = 0

theorem isViolationSplit_def (βPlus βMinus : Fin N → ℝ) :
    IsViolationSplit h x ξ βPlus βMinus ↔
      (∀ n, 0 ≤ βPlus n ∧ 0 ≤ βMinus n) ∧ ∀ n, h x (ξ n) + βPlus n - βMinus n = 0 := Iff.rfl

theorem isViolationSplit_iff {h : X → Ξ → ℝ} {x : X} {ξ : Fin N → Ξ}
    {βPlus βMinus : Fin N → ℝ} :
    IsViolationSplit h x ξ βPlus βMinus ↔
      (∀ n, 0 ≤ βPlus n ∧ 0 ≤ βMinus n) ∧ ∀ n, h x (ξ n) + βPlus n - βMinus n = 0 := Iff.rfl

/-- Canonical tight violation slack `max (h x (ξ n)) 0`. -/
def tightViolationSlack (n : Fin N) : ℝ := max (h x (ξ n)) 0

theorem tightViolationSlack_def :
    tightViolationSlack h x ξ = fun n ↦ max (h x (ξ n)) 0 := by rfl

@[simp, grind =]
theorem tightViolationSlack_apply (n : Fin N) :
    tightViolationSlack h x ξ n = max (h x (ξ n)) 0 := by rfl

/-- Canonical tight surplus slack `max (-h x (ξ n)) 0`. -/
def tightSurplusSlack (n : Fin N) : ℝ := max (-h x (ξ n)) 0

theorem tightSurplusSlack_def :
    tightSurplusSlack h x ξ = fun n ↦ max (-h x (ξ n)) 0 := by rfl

@[simp, grind =]
theorem tightSurplusSlack_apply (n : Fin N) :
    tightSurplusSlack h x ξ n = max (-h x (ξ n)) 0 := by rfl

end SplitDefs

section SplitProps
variable {X Ξ : Type*} {N : ℕ} {h : X → Ξ → ℝ} {x : X} {ξ : Fin N → Ξ}
variable {βPlus βMinus : Fin N → ℝ}

/-- Nonnegativity of `tightViolationSlack`. -/
theorem tightViolationSlack_nonneg (n : Fin N) : 0 ≤ tightViolationSlack h x ξ n := le_max_right _ _

/-- Nonnegativity of `tightSurplusSlack`. -/
theorem tightSurplusSlack_nonneg (n : Fin N) : 0 ≤ tightSurplusSlack h x ξ n := le_max_right _ _

/-- The canonical pair `(tightSurplusSlack, tightViolationSlack)` satisfies `IsViolationSplit`. -/
theorem isViolationSplit_tight :
    IsViolationSplit h x ξ (tightSurplusSlack h x ξ) (tightViolationSlack h x ξ) := by
  refine ⟨fun n ↦ ⟨tightSurplusSlack_nonneg n, tightViolationSlack_nonneg n⟩, fun n ↦ ?_⟩
  simp only [tightSurplusSlack_apply, tightViolationSlack_apply]
  rcases le_or_gt (h x (ξ n)) 0 with hn | hn
  · rw [max_eq_left (neg_nonneg.mpr hn), max_eq_right hn]; ring
  · rw [max_eq_right (neg_nonpos.mpr hn.le), max_eq_left hn.le]; ring

/-- Componentwise minimality of `tightViolationSlack` among all `IsViolationSplit` tuples. -/
theorem tightViolationSlack_le_of_isViolationSplit
    (hs : IsViolationSplit h x ξ βPlus βMinus) (n : Fin N) :
    tightViolationSlack h x ξ n ≤ βMinus n :=
  max_le (by linarith [(hs.1 n).1, hs.2 n]) (hs.1 n).2

/-- Componentwise minimality of `tightSurplusSlack` among all `IsViolationSplit` tuples. -/
theorem tightSurplusSlack_le_of_isViolationSplit
    (hs : IsViolationSplit h x ξ βPlus βMinus) (n : Fin N) :
    tightSurplusSlack h x ξ n ≤ βPlus n :=
  max_le (by linarith [(hs.1 n).2, hs.2 n]) (hs.1 n).1

/-- Total-violation minimality: `∑ n, tightViolationSlack h x ξ n ≤ ∑ n, βMinus n` for every
`IsViolationSplit` tuple. -/
theorem sum_tightViolationSlack_le_of_isViolationSplit
    (hs : IsViolationSplit h x ξ βPlus βMinus) :
    ∑ n : Fin N, tightViolationSlack h x ξ n ≤ ∑ n : Fin N, βMinus n :=
  Finset.sum_le_sum fun n _ ↦ tightViolationSlack_le_of_isViolationSplit hs n

/-- `tightViolationSlack h x ξ n = 0` iff `h x (ξ n) ≤ 0`. -/
theorem tightViolationSlack_eq_zero_iff (n : Fin N) :
    tightViolationSlack h x ξ n = 0 ↔ h x (ξ n) ≤ 0 := max_eq_right_iff

/-- `0 < tightViolationSlack h x ξ n` iff `0 < h x (ξ n)`. -/
theorem tightViolationSlack_pos_iff (n : Fin N) :
    0 < tightViolationSlack h x ξ n ↔ 0 < h x (ξ n) := lt_max_iff.trans (by simp)

/-- Complementarity uniqueness: any `IsViolationSplit` pair with `βPlus n * βMinus n = 0` recovers
`βMinus n = tightViolationSlack h x ξ n`. -/
theorem eq_tightViolationSlack_of_isViolationSplit_of_mul_eq_zero
    (hs : IsViolationSplit h x ξ βPlus βMinus) {n : Fin N} (hcomp : βPlus n * βMinus n = 0) :
    βMinus n = tightViolationSlack h x ξ n := by
  rw [tightViolationSlack_apply]
  rcases mul_eq_zero.mp hcomp with hp | hm
  · have hEq : βMinus n = h x (ξ n) := by linarith [hs.2 n]
    rw [hEq, max_eq_left (hEq ▸ (hs.1 n).2)]
  · rw [hm, max_eq_right (by linarith [(hs.1 n).1, hs.2 n])]

/-- Under `IsViolationSplit` and complementarity `βPlus n * βMinus n = 0`, `βMinus n = 0` iff
`h x (ξ n) ≤ 0`. -/
theorem eq_zero_iff_of_isViolationSplit_of_mul_eq_zero
    (hs : IsViolationSplit h x ξ βPlus βMinus) {n : Fin N} (hcomp : βPlus n * βMinus n = 0) :
    βMinus n = 0 ↔ h x (ξ n) ≤ 0 :=
  (eq_tightViolationSlack_of_isViolationSplit_of_mul_eq_zero hs hcomp) ▸
    tightViolationSlack_eq_zero_iff n

/-- Under `IsViolationSplit` and complementarity `βPlus n * βMinus n = 0`, `0 < βMinus n` iff
`0 < h x (ξ n)`. -/
theorem pos_iff_of_isViolationSplit_of_mul_eq_zero
    (hs : IsViolationSplit h x ξ βPlus βMinus) {n : Fin N} (hcomp : βPlus n * βMinus n = 0) :
    0 < βMinus n ↔ 0 < h x (ξ n) :=
  (eq_tightViolationSlack_of_isViolationSplit_of_mul_eq_zero hs hcomp) ▸
    tightViolationSlack_pos_iff n

/-- Bridge from `sampleJCCRate` of the single constraint `fun _ : Fin 1 ↦ h` to zero indicators of
`tightViolationSlack`. -/
theorem sampleJCCRate_fin_one_eq_tightViolationSlack
    (h : X → Ξ → ℝ) (x : X) (ξ : Fin N → Ξ) :
    sampleJCCRate (fun _ : Fin 1 ↦ h) x ξ =
      (N : ℝ)⁻¹ * ∑ n : Fin N, if tightViolationSlack h x ξ n = 0 then (1 : ℝ) else 0 := by
  classical
  rw [sampleJCCRate_def]
  refine congrArg ((N : ℝ)⁻¹ * ·) (Finset.sum_congr rfl fun n _ ↦ ?_)
  simp [Set.indicator_apply, mem_jointSatisfiedEvent_iff]

/-- Bridge from `sampleJCCViolationRate` of the single constraint `fun _ : Fin 1 ↦ h` to positivity
indicators of `tightViolationSlack`. -/
theorem sampleJCCViolationRate_fin_one_eq_tightViolationSlack
    (h : X → Ξ → ℝ) (x : X) (ξ : Fin N → Ξ) :
    sampleJCCViolationRate (fun _ : Fin 1 ↦ h) x ξ =
      (N : ℝ)⁻¹ * ∑ n : Fin N, if 0 < tightViolationSlack h x ξ n then (1 : ℝ) else 0 := by
  classical
  rw [sampleJCCViolationRate_def]
  refine congrArg ((N : ℝ)⁻¹ * ·) (Finset.sum_congr rfl fun n _ ↦ ?_)
  simp [Set.indicator_apply, mem_jointSatisfiedEvent_iff]

/-- Cardinality expression for `sampleJCCRate (fun _ : Fin 1 ↦ h) x ξ` via `tightViolationSlack`. -/
theorem sampleJCCRate_fin_one_eq_card_div
    (h : X → Ξ → ℝ) (x : X) (ξ : Fin N → Ξ) :
    sampleJCCRate (fun _ : Fin 1 ↦ h) x ξ =
      (((Finset.univ.filter fun n : Fin N ↦ tightViolationSlack h x ξ n = 0).card : ℕ) : ℝ) /
        (N : ℝ) := by
  classical
  rw [sampleJCCRate_fin_one_eq_tightViolationSlack, div_eq_inv_mul]; simp

/-- Cardinality expression for `sampleJCCViolationRate (fun _ : Fin 1 ↦ h) x ξ` via
`tightViolationSlack`. -/
theorem sampleJCCViolationRate_fin_one_eq_card_div
    (h : X → Ξ → ℝ) (x : X) (ξ : Fin N → Ξ) :
    sampleJCCViolationRate (fun _ : Fin 1 ↦ h) x ξ =
      (((Finset.univ.filter fun n : Fin N ↦ 0 < tightViolationSlack h x ξ n).card : ℕ) : ℝ) /
        (N : ℝ) := by
  classical
  rw [sampleJCCViolationRate_fin_one_eq_tightViolationSlack, div_eq_inv_mul]; simp

end SplitProps

section CardinalityEquiv

/-- Exact integer ceiling/floor cardinality equivalence: for any predicate `p : Fin N → Prop` and
threshold `γHat : ℝ`, having at least `⌈(1 - γHat) * N⌉` indices satisfying `p` is equivalent to
having at most `⌊γHat * N⌋` indices violating `p`. -/
theorem ceil_one_sub_mul_le_card_iff_card_compl_le_floor_mul
    {N : ℕ} (p : Fin N → Prop) [DecidablePred p] (γHat : ℝ) :
    ⌈(1 - γHat) * (N : ℝ)⌉ ≤ (((Finset.univ.filter p).card : ℕ) : ℤ) ↔
      (((Finset.univ.filter (fun n ↦ ¬ p n)).card : ℕ) : ℤ) ≤ ⌊γHat * (N : ℝ)⌋ := by
  have hsum_nat : (Finset.univ.filter p).card + (Finset.univ.filter (fun n ↦ ¬ p n)).card = N := by
    simpa [Finset.card_fin] using Finset.card_filter_add_card_filter_not p
      (s := (Finset.univ : Finset (Fin N)))
  have hsum_real : ((Finset.univ.filter p).card : ℝ) +
      ((Finset.univ.filter (fun n ↦ ¬ p n)).card : ℝ) = (N : ℝ) := by exact_mod_cast hsum_nat
  rw [Int.ceil_le, Int.le_floor]
  norm_cast
  constructor <;> intro h <;> linarith

/-- Ceiling-cardinality characterization of `IsSampleJCCFeasible` for a single constraint when
`0 < N`. -/
theorem isSampleJCCFeasible_fin_one_iff_ceil_card_le
    {X Ξ : Type*} {N : ℕ} (hN : 0 < N) (h : X → Ξ → ℝ) (ξ : Fin N → Ξ) (γHat : ℝ) (x : X) :
    IsSampleJCCFeasible (fun _ : Fin 1 ↦ h) ξ γHat x ↔
      ⌈(1 - γHat) * (N : ℝ)⌉ ≤
        (((Finset.univ.filter fun n : Fin N ↦ tightViolationSlack h x ξ n = 0).card : ℕ) : ℤ) := by
  classical
  rw [isSampleJCCFeasible_iff, sampleJCCRate_fin_one_eq_card_div,
    le_div_iff₀ (Nat.cast_pos.mpr hN), Int.ceil_le]
  norm_cast

/-- Floor-cardinality characterization of `IsSampleJCCFeasible` for a single constraint when
`0 < N`. -/
theorem isSampleJCCFeasible_fin_one_iff_card_le_floor
    {X Ξ : Type*} {N : ℕ} (hN : 0 < N) (h : X → Ξ → ℝ) (ξ : Fin N → Ξ) (γHat : ℝ) (x : X) :
    IsSampleJCCFeasible (fun _ : Fin 1 ↦ h) ξ γHat x ↔
      (((Finset.univ.filter fun n : Fin N ↦ 0 < tightViolationSlack h x ξ n).card : ℕ) : ℤ) ≤
        ⌊γHat * (N : ℝ)⌋ := by
  classical
  rw [isSampleJCCFeasible_iff_violationRate_le hN, sampleJCCViolationRate_fin_one_eq_card_div,
    div_le_iff₀ (Nat.cast_pos.mpr hN), Int.le_floor]
  norm_cast

end CardinalityEquiv

section PenaltyMonotonicity

/-- Exact Lagrange $L^1$ hinge-penalty monotonicity: for `0 ≤ α₁ < α₂`, any minimizer `x₂` at
penalty weight `α₂` achieves no greater total hinge violation than a minimizer `x₁` at `α₁`,
while `x₁` achieves no greater objective value `f` than `x₂`. -/
theorem penalty_sum_anti_and_obj_mono
    {X Ξ : Type*} {N : ℕ} {Xset : Set X} {f : X → ℝ} {h : X → Ξ → ℝ} {ξ : Fin N → Ξ}
    {α₁ α₂ : ℝ} (hα₁ : 0 ≤ α₁) (hα₁₂ : α₁ < α₂) {x₁ x₂ : X}
    (hx₁ : x₁ ∈ Xset) (hx₂ : x₂ ∈ Xset)
    (hmin₁ : ∀ x ∈ Xset, f x₁ + α₁ * ∑ n : Fin N, max (h x₁ (ξ n)) 0 ≤
      f x + α₁ * ∑ n : Fin N, max (h x (ξ n)) 0)
    (hmin₂ : ∀ x ∈ Xset, f x₂ + α₂ * ∑ n : Fin N, max (h x₂ (ξ n)) 0 ≤
      f x + α₂ * ∑ n : Fin N, max (h x (ξ n)) 0) :
    ∑ n : Fin N, max (h x₂ (ξ n)) 0 ≤ ∑ n : Fin N, max (h x₁ (ξ n)) 0 ∧ f x₁ ≤ f x₂ := by
  let V : X → ℝ := fun x ↦ ∑ n : Fin N, max (h x (ξ n)) 0
  have h1 := hmin₁ x₂ hx₂
  have h2 := hmin₂ x₁ hx₁
  have hV : V x₂ ≤ V x₁ :=
    le_of_mul_le_mul_left (by linarith : (α₂ - α₁) * V x₂ ≤ (α₂ - α₁) * V x₁) (sub_pos.mpr hα₁₂)
  have hf : f x₁ ≤ f x₂ := by
    have hmul : α₁ * V x₂ ≤ α₁ * V x₁ := mul_le_mul_of_nonneg_left hV hα₁
    change f x₁ + α₁ * V x₁ ≤ f x₂ + α₁ * V x₂ at h1
    linarith
  exact ⟨hV, hf⟩

end PenaltyMonotonicity

end HingePenalty

/-! ### 4. Binomial normal-quantile upper bound -/

section BinomialNormal

/-- Normal-approximation upper confidence bound for a binomial proportion `pHat` from `N` trials
at upper tail level `δ`: `pHat + Φ⁻¹(1 - δ) * √(pHat * (1 - pHat) / N)`. -/
noncomputable def binomialNormalUpperBound (pHat δ : ℝ) (N : ℕ) : ℝ :=
  pHat + (ProbabilityTheory.gaussianReal 0 1).quantile (1 - δ) *
    Real.sqrt (pHat * (1 - pHat) / (N : ℝ))

theorem binomialNormalUpperBound_def (pHat δ : ℝ) (N : ℕ) :
    binomialNormalUpperBound pHat δ N =
      pHat + (ProbabilityTheory.gaussianReal 0 1).quantile (1 - δ) *
        Real.sqrt (pHat * (1 - pHat) / (N : ℝ)) := by rfl

theorem binomialNormalUpperBound_apply (pHat δ : ℝ) (N : ℕ) :
    binomialNormalUpperBound pHat δ N =
      pHat + (ProbabilityTheory.gaussianReal 0 1).quantile (1 - δ) *
        Real.sqrt (pHat * (1 - pHat) / (N : ℝ)) := by rfl

private lemma quantile_gaussianReal_zero_one_one_sub_nonneg
    {δ : ℝ} (hδ : δ ∈ Set.Ioc 0 (1 / 2 : ℝ)) :
    0 ≤ (ProbabilityTheory.gaussianReal 0 1).quantile (1 - δ) := by
  have hmem : 1 - δ ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hδ.2], by linarith [hδ.1]⟩
  rw [TauCeti.Probability.quantile_gaussianReal_zero_one hmem]
  have harg : (0 : ℝ) ≤ 2 * (1 - δ) - 1 := by linarith [hδ.2]
  rcases harg.eq_or_lt with h0 | hpos
  · rw [← h0, Real.erfInv_zero, mul_zero]
  · exact mul_nonneg (Real.sqrt_nonneg 2)
      (Real.erfInv_pos_iff.mpr ⟨hpos, by linarith [hδ.1]⟩).le

/-- Closed-form expression of `binomialNormalUpperBound` in terms of `Real.erfInv` for
`δ ∈ Set.Ioo 0 1`. -/
theorem binomialNormalUpperBound_eq_erfInv
    (pHat : ℝ) {δ : ℝ} (hδ : δ ∈ Set.Ioo 0 1) (N : ℕ) :
    binomialNormalUpperBound pHat δ N =
      pHat + Real.sqrt 2 * Real.erfInv (1 - 2 * δ) *
        Real.sqrt (pHat * (1 - pHat) / (N : ℝ)) := by
  have hmem : 1 - δ ∈ Set.Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hδ.2, sub_lt_self 1 hδ.1⟩
  rw [binomialNormalUpperBound_def, TauCeti.Probability.quantile_gaussianReal_zero_one hmem]
  ring_nf

/-- For any `pHat : ℝ` and `δ ∈ (0, 1 / 2]`, `binomialNormalUpperBound pHat δ N` never falls
below `pHat` (in particular for `pHat ∈ [0, 1]`). -/
theorem le_binomialNormalUpperBound
    (pHat : ℝ) {δ : ℝ} (hδ : δ ∈ Set.Ioc 0 (1 / 2 : ℝ)) (N : ℕ) :
    pHat ≤ binomialNormalUpperBound pHat δ N := by
  rw [binomialNormalUpperBound_def]
  exact le_add_of_nonneg_right
    (mul_nonneg (quantile_gaussianReal_zero_one_one_sub_nonneg hδ) (Real.sqrt_nonneg _))

/-- Worst-case variance upper bound (`pHat * (1 - pHat) ≤ 1 / 4`) for `0 < N`, any `pHat : ℝ`,
and `δ ∈ (0, 1 / 2]`. -/
theorem binomialNormalUpperBound_le_worstCase
    (pHat : ℝ) {δ : ℝ} (hδ : δ ∈ Set.Ioc 0 (1 / 2 : ℝ)) {N : ℕ} (hN : 0 < N) :
    binomialNormalUpperBound pHat δ N ≤
      pHat + (ProbabilityTheory.gaussianReal 0 1).quantile (1 - δ) / (2 * Real.sqrt N) := by
  rw [binomialNormalUpperBound_def, div_eq_mul_inv]
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hdiv : pHat * (1 - pHat) / (N : ℝ) ≤ (4 * (N : ℝ))⁻¹ := by
    rw [div_le_iff₀ hN_pos]
    calc pHat * (1 - pHat) ≤ 1 / 4 := by linarith [sq_nonneg (pHat - 1 / 2)]
      _ = (4 * (N : ℝ))⁻¹ * (N : ℝ) := by field_simp [hN_pos.ne']
  have hsq_eq : Real.sqrt ((4 * (N : ℝ))⁻¹) = (2 * Real.sqrt N)⁻¹ := by
    have h4 : Real.sqrt 4 = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
    rw [Real.sqrt_inv, Real.sqrt_mul (by norm_num), h4]
  exact add_le_add_right (mul_le_mul_of_nonneg_left ((Real.sqrt_le_sqrt hdiv).trans_eq hsq_eq)
    (quantile_gaussianReal_zero_one_one_sub_nonneg hδ)) pHat

/-- Anti-monotonicity of `binomialNormalUpperBound` in the sample size `N` (`0 < N₁ ≤ N₂`) when
`pHat ∈ [0, 1]` and `δ ∈ (0, 1 / 2]`. -/
theorem binomialNormalUpperBound_anti_sampleSize
    {pHat δ : ℝ} (hp : pHat ∈ Set.Icc 0 1) (hδ : δ ∈ Set.Ioc 0 (1 / 2 : ℝ))
    {N₁ N₂ : ℕ} (hN₁ : 0 < N₁) (hN : N₁ ≤ N₂) :
    binomialNormalUpperBound pHat δ N₂ ≤ binomialNormalUpperBound pHat δ N₁ := by
  rw [binomialNormalUpperBound_def, binomialNormalUpperBound_def]
  have hdiv : pHat * (1 - pHat) / (N₂ : ℝ) ≤ pHat * (1 - pHat) / (N₁ : ℝ) :=
    div_le_div_of_nonneg_left (mul_nonneg hp.1 (sub_nonneg.mpr hp.2))
      (Nat.cast_pos.mpr hN₁) (Nat.cast_le.mpr hN)
  exact add_le_add_right (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hdiv)
    (quantile_gaussianReal_zero_one_one_sub_nonneg hδ)) pHat

/-- Anti-monotonicity of `binomialNormalUpperBound` in the tail risk level `δ`
(`0 < δ₁ ≤ δ₂ < 1`, in particular `0 < δ₁ ≤ δ₂ ≤ 1 / 2`). -/
theorem binomialNormalUpperBound_anti_delta
    (pHat : ℝ) {δ₁ δ₂ : ℝ} (hδ₁ : 0 < δ₁) (hδ₁₂ : δ₁ ≤ δ₂) (hδ₂ : δ₂ < 1) (N : ℕ) :
    binomialNormalUpperBound pHat δ₂ N ≤ binomialNormalUpperBound pHat δ₁ N := by
  rw [binomialNormalUpperBound_def, binomialNormalUpperBound_def]
  have hm₁ : 1 - δ₁ ∈ Set.Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr (hδ₁₂.trans_lt hδ₂), sub_lt_self 1 hδ₁⟩
  have hm₂ : 1 - δ₂ ∈ Set.Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hδ₂, sub_lt_self 1 (hδ₁.trans_le hδ₁₂)⟩
  rw [TauCeti.Probability.quantile_gaussianReal_zero_one hm₁,
    TauCeti.Probability.quantile_gaussianReal_zero_one hm₂]
  have ha₁ : 2 * (1 - δ₁) - 1 ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith [hm₁.1], by linarith [hm₁.2]⟩
  have ha₂ : 2 * (1 - δ₂) - 1 ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith [hm₂.1], by linarith [hm₂.2]⟩
  have hq : Real.sqrt 2 * Real.erfInv (2 * (1 - δ₂) - 1) ≤
      Real.sqrt 2 * Real.erfInv (2 * (1 - δ₁) - 1) :=
    mul_le_mul_of_nonneg_left (Real.strictMonoOn_erfInv.monotoneOn ha₂ ha₁ (by linarith))
      (Real.sqrt_nonneg 2)
  exact add_le_add_right (mul_le_mul_of_nonneg_right hq (Real.sqrt_nonneg _)) pHat

/-- Endpoint evaluation at `pHat = 0`. -/
theorem binomialNormalUpperBound_zero (δ : ℝ) (N : ℕ) :
    binomialNormalUpperBound 0 δ N = 0 := by simp [binomialNormalUpperBound_def]

/-- Endpoint evaluation at `pHat = 1`. -/
theorem binomialNormalUpperBound_one (δ : ℝ) (N : ℕ) :
    binomialNormalUpperBound 1 δ N = 1 := by simp [binomialNormalUpperBound_def]

end BinomialNormal

/-! ### 5. Penalty-sign sharpness -/

section Sharpness

/-- Sharpness witness for `penalty_sum_anti_and_obj_mono`: when `0 ≤ α₁` is dropped (`α₁ < 0`
and `α₂ < 0` with `α₁ < α₂`), the penalty-sum monotonicity still holds while objective
monotonicity `f x₁ ≤ f x₂` strictly reverses (`f x₂ < f x₁`). -/
theorem exists_negative_penalty_reverses_obj_mono :
    ∃ (Xset : Set ℝ) (f : ℝ → ℝ) (h : ℝ → Unit → ℝ) (ξ : Fin 1 → Unit)
      (α₁ α₂ x₁ x₂ : ℝ),
      α₁ < 0 ∧ α₂ < 0 ∧ α₁ < α₂ ∧ x₁ ∈ Xset ∧ x₂ ∈ Xset ∧
      (∀ x ∈ Xset, f x₁ + α₁ * ∑ n : Fin 1, max (h x₁ (ξ n)) 0 ≤
        f x + α₁ * ∑ n : Fin 1, max (h x (ξ n)) 0) ∧
      (∀ x ∈ Xset, f x₂ + α₂ * ∑ n : Fin 1, max (h x₂ (ξ n)) 0 ≤
        f x + α₂ * ∑ n : Fin 1, max (h x (ξ n)) 0) ∧
      ∑ n : Fin 1, max (h x₂ (ξ n)) 0 ≤ ∑ n : Fin 1, max (h x₁ (ξ n)) 0 ∧
      f x₂ < f x₁ := by
  refine ⟨Set.Icc (0 : ℝ) 1, id, fun x _ ↦ x, fun _ ↦ (), -2, -1 / 2, 1, 0,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_, by norm_num⟩
  · intro x hx
    simp only [Fin.sum_univ_one, id_eq, max_eq_left hx.1, max_eq_left (by norm_num : (0 : ℝ) ≤ 1)]
    linarith [hx.2]
  · intro x hx
    simp only [Fin.sum_univ_one, id_eq, max_eq_left hx.1, max_eq_left (le_refl (0 : ℝ))]
    linarith [hx.1]
  · simp

end Sharpness

end ChanceConstrained
