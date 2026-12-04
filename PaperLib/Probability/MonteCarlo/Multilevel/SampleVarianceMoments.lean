module

public import PaperLib.Probability.MonteCarlo.Multilevel.PowerSumMoments

import Mathlib.Probability.Independence.Integration

/-!
# Higher-Order Sample Moments, Unbiased $h$-Statistics, and Cho's Variance Formula

This module establishes $L^2$/$L^4$ integrability, centered degree-$4$ power-sum expectations,
Cho's exact variance formula for the Bessel-corrected sample variance, unbiasedness of Dwyer's
fourth $h$-statistic, the Tracy--Gupta polyache, and the sample variance-of-variance estimator,
and a concrete four-coordinate i.i.d. Rademacher witness:

1. **Measurability and $L^2$/$L^4$ integrability**
   (`ProbabilityTheory.memLp_mcSampleBesselVariance_two`,
   `ProbabilityTheory.integrable_hStat4`, `ProbabilityTheory.integrable_polyache22`,
   `ProbabilityTheory.integrable_mcSampleVarFactor`): on any probability space, $L^4(\mu)$
   membership of $Y_0, \dots, Y_{N-1}$ implies $S_N^2(Y) \in L^2(\mu)$ and Bochner integrability
   of $h_4(N, Y)$, $h_{\{2,2\}}(N, Y)$, and $\widehat{V}_{2,N}(Y)$.
2. **Unbiasedness and Cho's variance formula**: via centered fourfold-product expectations for
   independent common-moment (and in particular i.i.d.) $L^4(\mu)$ observations, unbiasedness
   `ProbabilityTheory.integral_hStat4_eq` and `ProbabilityTheory.integral_polyache22_eq` for
   $N \ge 4$, Cho's sample-variance variance identity
   `ProbabilityTheory.variance_mcSampleBesselVariance_eq` for $N \ge 2$, and unbiasedness
   `ProbabilityTheory.integral_mcSampleVarFactor_eq` and
   `ProbabilityTheory.integral_mcSampleVarFactor_eq_mul_variance` for $N \ge 4$.
3. **Joint non-vacuity witness** (`ProbabilityTheory.exists_iid_four_sampleMoments_witness`):
   four i.i.d. symmetric $\{-1, +1\}$ Rademacher coordinates on `Fin 4 → Bool` jointly satisfying
   all hypotheses with $\mu_2 = \mu_4 = 1$, $\mathrm{Var}(S_4^2) = 1/6$, and
   $\mathbb{E}[\widehat{V}_{2,4}] = 2/3$.

## Main declarations

- `ProbabilityTheory.memLp_mcSampleBesselVariance_two`,
  `ProbabilityTheory.integrable_hStat4`, `ProbabilityTheory.integrable_polyache22`,
  `ProbabilityTheory.integrable_mcSampleVarFactor`
- `ProbabilityTheory.integral_hStat4_eq_of_moments`, `ProbabilityTheory.integral_hStat4_eq`,
  `ProbabilityTheory.integral_polyache22_eq_of_moments`, `ProbabilityTheory.integral_polyache22_eq`
- `ProbabilityTheory.variance_mcSampleBesselVariance_eq_of_moments`,
  `ProbabilityTheory.variance_mcSampleBesselVariance_eq`,
  `ProbabilityTheory.integral_mcSampleVarFactor_eq_of_moments`,
  `ProbabilityTheory.integral_mcSampleVarFactor_eq`,
  `ProbabilityTheory.integral_mcSampleVarFactor_eq_mul_variance`
- `ProbabilityTheory.exists_iid_four_sampleMoments_witness`
-/

public section

namespace ProbabilityTheory

open Finset MeasureTheory
open scoped ENNReal

/-! ### $L^2$/$L^4$ integrability, centered expectations, and Cho's variance formula -/

section MeasureTheoreticSampleMoments

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- On a probability space, for $Y_0, \dots, Y_{N-1} \in L^4(\mu)$, the Bessel sample variance
$\omega \mapsto S_N^2(n \mapsto Y_n(\omega))$ belongs to $L^2(\mu)$. -/
theorem memLp_mcSampleBesselVariance_two [IsProbabilityMeasure μ] {N : ℕ} {Y : ℕ → Ω → ℝ}
    (hY : ∀ n < N, MemLp (Y n) 4 μ) :
    MemLp (fun ω ↦ mcSampleBesselVariance N (fun n ↦ Y n ω)) 2 μ := by
  have hmean : MemLp (fun ω ↦ mcSampleMean N (fun n ↦ Y n ω)) 4 μ := memLp_mcSampleMean hY
  have hterm : ∀ n ∈ range N,
      MemLp (fun ω ↦ (Y n ω - mcSampleMean N (fun k ↦ Y k ω)) ^ 2) 2 μ := by
    intro n hn
    have hdiff : MemLp (fun ω ↦ Y n ω - mcSampleMean N (fun k ↦ Y k ω)) 4 μ :=
      (hY n (mem_range.mp hn)).sub hmean
    have hmeas : AEStronglyMeasurable
        (fun ω ↦ (Y n ω - mcSampleMean N (fun k ↦ Y k ω)) ^ 2) μ :=
      hdiff.aestronglyMeasurable.pow 2
    rw [memLp_two_iff_integrable_sq hmeas]
    have hpow4 : (fun x ↦ ((Y n x - mcSampleMean N (fun k ↦ Y k x)) ^ 2) ^ 2) =
        fun x ↦ (Y n x - mcSampleMean N (fun k ↦ Y k x)) ^ 4 := by
      ext x; ring
    rw [hpow4]
    exact integrable_pow_four_of_memLp_four hdiff
  have hsum : MemLp
      (fun ω ↦ ∑ n ∈ range N, (Y n ω - mcSampleMean N (fun k ↦ Y k ω)) ^ 2) 2 μ :=
    memLp_finsetSum (range N) hterm
  simpa only [mcSampleBesselVariance_apply] using hsum.const_mul (((N : ℝ) - 1)⁻¹)

private lemma integrable_quad_combo [IsProbabilityMeasure μ]
    {N : ℕ} {Z : ℕ → Ω → ℝ} (hZ : ∀ n < N, MemLp (Z n) 4 μ)
    (c₁ c₂ c₃ c₄ c₅ denom : ℝ) :
    Integrable (fun ω ↦ (c₁ * powerSum 1 N (fun n ↦ Z n ω) ^ 4 +
        c₂ * powerSum 1 N (fun n ↦ Z n ω) ^ 2 * powerSum 2 N (fun n ↦ Z n ω) +
        c₃ * powerSum 2 N (fun n ↦ Z n ω) ^ 2 +
        c₄ * powerSum 1 N (fun n ↦ Z n ω) * powerSum 3 N (fun n ↦ Z n ω) +
        c₅ * powerSum 4 N (fun n ↦ Z n ω)) / denom) μ := by
  have i1 := (integrable_powerSum_one_pow_four hZ).const_mul c₁
  have i2 : Integrable (fun ω ↦ c₂ * powerSum 1 N (fun n ↦ Z n ω) ^ 2 *
      powerSum 2 N (fun n ↦ Z n ω)) μ := by
    simpa only [mul_assoc] using (integrable_powerSum_one_sq_mul_two hZ).const_mul c₂
  have i3 := (integrable_powerSum_two_sq hZ).const_mul c₃
  have i4 : Integrable (fun ω ↦ c₄ * powerSum 1 N (fun n ↦ Z n ω) *
      powerSum 3 N (fun n ↦ Z n ω)) μ := by
    simpa only [mul_assoc] using (integrable_powerSum_one_mul_three hZ).const_mul c₄
  have i5 := (integrable_powerSum le_rfl hZ).const_mul c₅
  exact ((((i1.add i2).add i3).add i4).add i5).div_const denom

private lemma integral_quad_combo [IsProbabilityMeasure μ]
    {N : ℕ} {Z : ℕ → Ω → ℝ} (hZ : ∀ n < N, MemLp (Z n) 4 μ)
    (c₁ c₂ c₃ c₄ c₅ denom : ℝ) :
    ∫ ω, (c₁ * powerSum 1 N (fun n ↦ Z n ω) ^ 4 +
        c₂ * powerSum 1 N (fun n ↦ Z n ω) ^ 2 * powerSum 2 N (fun n ↦ Z n ω) +
        c₃ * powerSum 2 N (fun n ↦ Z n ω) ^ 2 +
        c₄ * powerSum 1 N (fun n ↦ Z n ω) * powerSum 3 N (fun n ↦ Z n ω) +
        c₅ * powerSum 4 N (fun n ↦ Z n ω)) / denom ∂μ =
      (c₁ * ∫ ω, powerSum 1 N (fun n ↦ Z n ω) ^ 4 ∂μ +
        c₂ * ∫ ω, powerSum 1 N (fun n ↦ Z n ω) ^ 2 * powerSum 2 N (fun n ↦ Z n ω) ∂μ +
        c₃ * ∫ ω, powerSum 2 N (fun n ↦ Z n ω) ^ 2 ∂μ +
        c₄ * ∫ ω, powerSum 1 N (fun n ↦ Z n ω) * powerSum 3 N (fun n ↦ Z n ω) ∂μ +
        c₅ * ∫ ω, powerSum 4 N (fun n ↦ Z n ω) ∂μ) / denom := by
  have i1 := (integrable_powerSum_one_pow_four hZ).const_mul c₁
  have i2 : Integrable (fun ω ↦ c₂ * powerSum 1 N (fun n ↦ Z n ω) ^ 2 *
      powerSum 2 N (fun n ↦ Z n ω)) μ := by
    simpa only [mul_assoc] using (integrable_powerSum_one_sq_mul_two hZ).const_mul c₂
  have i3 := (integrable_powerSum_two_sq hZ).const_mul c₃
  have i4 : Integrable (fun ω ↦ c₄ * powerSum 1 N (fun n ↦ Z n ω) *
      powerSum 3 N (fun n ↦ Z n ω)) μ := by
    simpa only [mul_assoc] using (integrable_powerSum_one_mul_three hZ).const_mul c₄
  have i5 := (integrable_powerSum le_rfl hZ).const_mul c₅
  have h12 : Integrable (fun ω ↦ c₁ * powerSum 1 N (fun n ↦ Z n ω) ^ 4 +
      c₂ * powerSum 1 N (fun n ↦ Z n ω) ^ 2 * powerSum 2 N (fun n ↦ Z n ω)) μ := i1.add i2
  have h123 : Integrable (fun ω ↦ (c₁ * powerSum 1 N (fun n ↦ Z n ω) ^ 4 +
      c₂ * powerSum 1 N (fun n ↦ Z n ω) ^ 2 * powerSum 2 N (fun n ↦ Z n ω)) +
      c₃ * powerSum 2 N (fun n ↦ Z n ω) ^ 2) μ := h12.add i3
  have h1234 : Integrable (fun ω ↦ ((c₁ * powerSum 1 N (fun n ↦ Z n ω) ^ 4 +
      c₂ * powerSum 1 N (fun n ↦ Z n ω) ^ 2 * powerSum 2 N (fun n ↦ Z n ω)) +
      c₃ * powerSum 2 N (fun n ↦ Z n ω) ^ 2) +
      c₄ * powerSum 1 N (fun n ↦ Z n ω) * powerSum 3 N (fun n ↦ Z n ω)) μ := h123.add i4
  rw [integral_div, integral_add h1234 i5, integral_add h123 i4, integral_add h12 i3,
    integral_add i1 i2, integral_const_mul, integral_const_mul, integral_const_mul]
  simp only [mul_assoc, integral_const_mul]

/-- On a probability space, for $Y_0, \dots, Y_{N-1} \in L^4(\mu)$, Dwyer's fourth $h$-statistic
$\omega \mapsto h_4(N, n \mapsto Y_n(\omega))$ is Bochner integrable. -/
theorem integrable_hStat4 [IsProbabilityMeasure μ] {N : ℕ} {Y : ℕ → Ω → ℝ}
    (hY : ∀ n < N, MemLp (Y n) 4 μ) :
    Integrable (fun ω ↦ hStat4 N (fun n ↦ Y n ω)) μ := by
  simpa only [hStat4_apply] using integrable_quad_combo hY (-3) (6 * (N : ℝ)) (9 - 6 * (N : ℝ))
    (-4 * (N : ℝ) ^ 2 + 8 * (N : ℝ) - 12) ((N : ℝ) ^ 3 - 2 * (N : ℝ) ^ 2 + 3 * (N : ℝ))
    ((N : ℝ) * ((N : ℝ) - 1) * ((N : ℝ) - 2) * ((N : ℝ) - 3))

/-- On a probability space, for $Y_0, \dots, Y_{N-1} \in L^4(\mu)$, the Tracy--Gupta polyache
$\omega \mapsto h_{\{2,2\}}(N, n \mapsto Y_n(\omega))$ is Bochner integrable. -/
theorem integrable_polyache22 [IsProbabilityMeasure μ] {N : ℕ} {Y : ℕ → Ω → ℝ}
    (hY : ∀ n < N, MemLp (Y n) 4 μ) :
    Integrable (fun ω ↦ polyache22 N (fun n ↦ Y n ω)) μ := by
  have heq : (fun ω ↦ polyache22 N (fun n ↦ Y n ω)) =
      fun ω ↦ (1 * powerSum 1 N (fun n ↦ Y n ω) ^ 4 +
        (-2 * (N : ℝ)) * powerSum 1 N (fun n ↦ Y n ω) ^ 2 * powerSum 2 N (fun n ↦ Y n ω) +
        ((N : ℝ) ^ 2 - 3 * (N : ℝ) + 3) * powerSum 2 N (fun n ↦ Y n ω) ^ 2 +
        (4 * (N : ℝ) - 4) * powerSum 1 N (fun n ↦ Y n ω) * powerSum 3 N (fun n ↦ Y n ω) +
        (-(N : ℝ) ^ 2 + (N : ℝ)) * powerSum 4 N (fun n ↦ Y n ω)) /
        ((N : ℝ) * ((N : ℝ) - 1) * ((N : ℝ) - 2) * ((N : ℝ) - 3)) := by
    ext ω; simp only [polyache22_apply]; ring
  rw [heq]
  exact integrable_quad_combo hY 1 (-2 * (N : ℝ)) ((N : ℝ) ^ 2 - 3 * (N : ℝ) + 3)
    (4 * (N : ℝ) - 4) (-(N : ℝ) ^ 2 + (N : ℝ))
    ((N : ℝ) * ((N : ℝ) - 1) * ((N : ℝ) - 2) * ((N : ℝ) - 3))

/-- On a probability space, for $Y_0, \dots, Y_{N-1} \in L^4(\mu)$, the sample variance-of-variance
factor $\omega \mapsto \widehat{V}_{2,N}(n \mapsto Y_n(\omega))$ is Bochner integrable. -/
theorem integrable_mcSampleVarFactor [IsProbabilityMeasure μ] {N : ℕ} {Y : ℕ → Ω → ℝ}
    (hY : ∀ n < N, MemLp (Y n) 4 μ) :
    Integrable (fun ω ↦ mcSampleVarFactor N (fun n ↦ Y n ω)) μ := by
  have heq : (fun ω ↦ mcSampleVarFactor N (fun n ↦ Y n ω)) =
      (fun ω ↦ hStat4 N (fun n ↦ Y n ω)) -
        fun ω ↦ polyache22 N (fun n ↦ Y n ω) * ((N : ℝ) - 3) / ((N : ℝ) - 1) := by
    ext ω; simp [mcSampleVarFactor_apply]
  rw [heq]
  exact (integrable_hStat4 hY).sub
    (((integrable_polyache22 hY).mul_const ((N : ℝ) - 3)).div_const ((N : ℝ) - 1))

private noncomputable def quadExpect (μ₂ μ₄ : ℝ) (i j k l : ℕ) : ℝ :=
  if i = j ∧ k = l then (if i = k then μ₄ else μ₂ ^ 2)
  else if (i = k ∧ j = l) ∨ (i = l ∧ j = k) then μ₂ ^ 2 else 0

private lemma quadExpect_split (μ₂ μ₄ : ℝ) (i j k l : ℕ) :
    quadExpect μ₂ μ₄ i j k l =
      (if i = j then if k = l then if i = k then μ₄ else μ₂ ^ 2 else 0 else 0) +
      (if i = k then if j = l then if i ≠ j then μ₂ ^ 2 else 0 else 0 else 0) +
      (if i = l then if j = k then if i ≠ j then μ₂ ^ 2 else 0 else 0 else 0) := by
  dsimp [quadExpect]
  by_cases h1 : i = j <;> by_cases h2 : k = l <;> by_cases h3 : i = k <;>
    by_cases h4 : j = l <;> by_cases h5 : i = l <;> by_cases h6 : j = k <;>
    simp_all

private lemma sum_range_ne_const (N : ℕ) (c : ℝ) :
    ∑ i ∈ range N, ∑ j ∈ range N, (if i ≠ j then c else 0) =
      (N : ℝ) * ((N : ℝ) - 1) * c := by
  rcases eq_or_ne N 0 with rfl | hN0
  · simp
  · have hN1 : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr hN0
    have hinner : ∀ i ∈ range N, ∑ j ∈ range N, (if i ≠ j then c else 0) =
        ((N : ℝ) - 1) * c := by
      intro i hi
      have heq : ∑ j ∈ range N, (if i ≠ j then c else 0) =
          ∑ j ∈ (range N).erase i, c := by
        rw [sum_congr rfl fun j _ ↦ if_congr ne_comm rfl rfl, ← sum_filter, Finset.filter_ne']
      rw [heq, sum_const, card_erase_of_mem hi, card_range, nsmul_eq_mul,
        Nat.cast_sub hN1, Nat.cast_one]
    rw [sum_congr rfl hinner, sum_const, card_range, nsmul_eq_mul]
    ring

private lemma sum_range_ite_left (N : ℕ) (P : Prop) [Decidable P] (f : ℕ → ℝ) :
    ∑ k ∈ range N, (if P then f k else 0) = if P then ∑ k ∈ range N, f k else 0 := by
  split_ifs <;> simp

private lemma sum_quadExpect_four (N : ℕ) (μ₂ μ₄ : ℝ) :
    ∑ i ∈ range N, ∑ j ∈ range N, ∑ k ∈ range N, ∑ l ∈ range N, quadExpect μ₂ μ₄ i j k l =
      (N : ℝ) * μ₄ + 3 * (N : ℝ) * ((N : ℝ) - 1) * μ₂ ^ 2 := by
  simp_rw [quadExpect_split, sum_add_distrib]
  have s1 : ∑ i ∈ range N, ∑ j ∈ range N, ∑ k ∈ range N, ∑ l ∈ range N,
      (if i = j then if k = l then if i = k then μ₄ else μ₂ ^ 2 else 0 else 0) =
      (N : ℝ) * μ₄ + (N : ℝ) * ((N : ℝ) - 1) * μ₂ ^ 2 := by
    have hstep : ∀ i ∈ range N, ∑ j ∈ range N, ∑ k ∈ range N, ∑ l ∈ range N,
        (if i = j then if k = l then if i = k then μ₄ else μ₂ ^ 2 else 0 else 0) =
        μ₄ + ∑ k ∈ range N, (if i ≠ k then μ₂ ^ 2 else 0) := by
      intro i hi
      simp_rw [sum_range_ite_left]
      simp only [Finset.sum_ite_eq, hi, ↓reduceIte]
      have hinner : ∑ x ∈ range N, (if x ∈ range N then if i = x then μ₄ else μ₂ ^ 2 else 0) =
          ∑ k ∈ range N, if i = k then μ₄ else μ₂ ^ 2 :=
        sum_congr rfl fun k hk ↦ by simp [hk]
      have hsplit : ∀ k ∈ range N, (if i = k then μ₄ else μ₂ ^ 2) =
          (if i = k then μ₄ else 0) + (if i ≠ k then μ₂ ^ 2 else 0) := by
        intro k _; by_cases hik : i = k <;> simp [hik]
      rw [hinner, sum_congr rfl hsplit, sum_add_distrib]
      simp [Finset.sum_ite_eq, hi]
    rw [sum_congr rfl hstep, sum_add_distrib, sum_const, card_range, nsmul_eq_mul,
      sum_range_ne_const]
  have s2 : ∑ i ∈ range N, ∑ j ∈ range N, ∑ k ∈ range N, ∑ l ∈ range N,
      (if i = k then if j = l then if i ≠ j then μ₂ ^ 2 else 0 else 0 else 0) =
      (N : ℝ) * ((N : ℝ) - 1) * μ₂ ^ 2 := by
    have hstep : ∀ i ∈ range N, ∑ j ∈ range N, ∑ k ∈ range N, ∑ l ∈ range N,
        (if i = k then if j = l then if i ≠ j then μ₂ ^ 2 else 0 else 0 else 0) =
        ∑ j ∈ range N, (if i ≠ j then μ₂ ^ 2 else 0) := by
      intro i hi
      refine sum_congr rfl fun j hj ↦ ?_
      simp_rw [sum_range_ite_left]
      simp [Finset.sum_ite_eq, hi, hj]
    rw [sum_congr rfl hstep, sum_range_ne_const]
  have s3 : ∑ i ∈ range N, ∑ j ∈ range N, ∑ k ∈ range N, ∑ l ∈ range N,
      (if i = l then if j = k then if i ≠ j then μ₂ ^ 2 else 0 else 0 else 0) =
      (N : ℝ) * ((N : ℝ) - 1) * μ₂ ^ 2 := by
    have hstep : ∀ i ∈ range N, ∑ j ∈ range N, ∑ k ∈ range N, ∑ l ∈ range N,
        (if i = l then if j = k then if i ≠ j then μ₂ ^ 2 else 0 else 0 else 0) =
        ∑ j ∈ range N, (if i ≠ j then μ₂ ^ 2 else 0) := by
      intro i hi
      refine sum_congr rfl fun j hj ↦ ?_
      simp [Finset.sum_ite_eq, hi, hj]
    rw [sum_congr rfl hstep, sum_range_ne_const]
  rw [s1, s2, s3]; ring

private lemma sum_quadExpect_three (N : ℕ) (μ₂ μ₄ : ℝ) :
    ∑ i ∈ range N, ∑ j ∈ range N, ∑ k ∈ range N, quadExpect μ₂ μ₄ i j k k =
      (N : ℝ) * μ₄ + (N : ℝ) * ((N : ℝ) - 1) * μ₂ ^ 2 := by
  have hterm : ∀ i j k : ℕ, quadExpect μ₂ μ₄ i j k k =
      if i = j then (if i = k then μ₄ else 0) + (if i ≠ k then μ₂ ^ 2 else 0) else 0 := by
    intro i j k; dsimp [quadExpect]
    by_cases hij : i = j <;> by_cases hik : i = k <;> by_cases hjk : j = k <;> simp_all
  simp_rw [hterm]
  have hstep : ∀ i ∈ range N, ∑ j ∈ range N, ∑ k ∈ range N,
      (if i = j then (if i = k then μ₄ else 0) + (if i ≠ k then μ₂ ^ 2 else 0) else 0) =
      μ₄ + ∑ k ∈ range N, (if i ≠ k then μ₂ ^ 2 else 0) := by
    intro i hi
    simp_rw [sum_range_ite_left]
    simp [Finset.sum_ite_eq, hi, sum_add_distrib]
  rw [sum_congr rfl hstep, sum_add_distrib, sum_const, card_range, nsmul_eq_mul,
    sum_range_ne_const]

private lemma sum_quadExpect_two_sq (N : ℕ) (μ₂ μ₄ : ℝ) :
    ∑ i ∈ range N, ∑ j ∈ range N, quadExpect μ₂ μ₄ i i j j =
      (N : ℝ) * μ₄ + (N : ℝ) * ((N : ℝ) - 1) * μ₂ ^ 2 := by
  have hterm : ∀ i j : ℕ, quadExpect μ₂ μ₄ i i j j =
      (if i = j then μ₄ else 0) + (if i ≠ j then μ₂ ^ 2 else 0) := by
    intro i j; dsimp [quadExpect]; by_cases hij : i = j <;> simp [hij]
  simp_rw [hterm, sum_add_distrib]
  have s1 : ∑ i ∈ range N, ∑ j ∈ range N, (if i = j then μ₄ else 0) = (N : ℝ) * μ₄ := by
    have hstep : ∀ i ∈ range N, ∑ j ∈ range N, (if i = j then μ₄ else 0) = μ₄ := fun i hi ↦ by
      simp [Finset.sum_ite_eq, hi]
    rw [sum_congr rfl hstep, sum_const, card_range, nsmul_eq_mul]
  rw [s1, sum_range_ne_const]

private lemma sum_quadExpect_one_three (N : ℕ) (μ₂ μ₄ : ℝ) :
    ∑ i ∈ range N, ∑ j ∈ range N, quadExpect μ₂ μ₄ i j j j = (N : ℝ) * μ₄ := by
  have hterm : ∀ i j : ℕ, quadExpect μ₂ μ₄ i j j j = (if i = j then μ₄ else 0) := by
    intro i j; dsimp [quadExpect]; by_cases hij : i = j <;> simp [hij]
  simp_rw [hterm]
  have hstep : ∀ i ∈ range N, ∑ j ∈ range N, (if i = j then μ₄ else 0) = μ₄ := fun i hi ↦ by
    simp [Finset.sum_ite_eq, hi]
  rw [sum_congr rfl hstep, sum_const, card_range, nsmul_eq_mul]

private lemma integral_Z_single_vanish {N : ℕ} {Z : ℕ → Ω → ℝ}
    (hZ : ∀ n < N, MemLp (Z n) 4 μ) (hZ1 : ∀ n < N, ∫ ω, Z n ω ∂μ = 0)
    (hZ_indep : iIndepFun (fun i : Fin N ↦ Z i) μ)
    {a b c d : ℕ} (ha : a < N) (hb : b < N) (hc : c < N) (hd : d < N)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) :
    ∫ ω, Z a ω * Z b ω * Z c ω * Z d ω ∂μ = 0 := by
  let ja : Fin N := ⟨a, ha⟩
  let jb : Fin N := ⟨b, hb⟩
  let jc : Fin N := ⟨c, hc⟩
  let jd : Fin N := ⟨d, hd⟩
  let e : Fin N → ℕ := fun x ↦
    (if x = ja then 1 else 0) + (if x = jb then 1 else 0) +
      (if x = jc then 1 else 0) + (if x = jd then 1 else 0)
  have hprod : ∀ ω, Z a ω * Z b ω * Z c ω * Z d ω = ∏ x : Fin N, Z x.1 ω ^ e x := by
    intro ω
    have hpow : ∀ x : Fin N, Z x.1 ω ^ e x =
        Z x.1 ω ^ (if x = ja then 1 else 0) * Z x.1 ω ^ (if x = jb then 1 else 0) *
          Z x.1 ω ^ (if x = jc then 1 else 0) * Z x.1 ω ^ (if x = jd then 1 else 0) := by
      intro x; simp only [e, pow_add]
    simp_rw [hpow, prod_mul_distrib]
    have hs (j : Fin N) : ∏ x : Fin N, Z x.1 ω ^ (if x = j then 1 else 0) = Z j.1 ω := by
      rw [prod_eq_single j (fun x _ hxj ↦ by simp [hxj]) (fun hj ↦ absurd (mem_univ j) hj)]
      simp
    rw [hs ja, hs jb, hs jc, hs jd]
  simp_rw [hprod]
  rw [hZ_indep.integral_fun_prod_comp (fun x ↦ (hZ x.1 x.2).aemeasurable)
    (fun x ↦ (continuous_pow (e x)).measurable.aestronglyMeasurable)]
  refine prod_eq_zero (mem_univ ja) ?_
  have hea : e ja = 1 := by
    have h1 : ja ≠ jb := fun h ↦ hab (congrArg Fin.val h)
    have h2 : ja ≠ jc := fun h ↦ hac (congrArg Fin.val h)
    have h3 : ja ≠ jd := fun h ↦ had (congrArg Fin.val h)
    simp [e, h1, h2, h3]
  rw [hea]
  simpa only [pow_one] using hZ1 a ha

private lemma integral_Z_pair_sq {N : ℕ} {Z : ℕ → Ω → ℝ} {μ₂ : ℝ}
    (hZ : ∀ n < N, MemLp (Z n) 4 μ) (hZ2 : ∀ n < N, ∫ ω, Z n ω ^ 2 ∂μ = μ₂)
    (hZ_indep : iIndepFun (fun i : Fin N ↦ Z i) μ)
    {a b : ℕ} (ha : a < N) (hb : b < N) (hab : a ≠ b) :
    ∫ ω, Z a ω * Z a ω * Z b ω * Z b ω ∂μ = μ₂ ^ 2 := by
  have hab_fin : (⟨a, ha⟩ : Fin N) ≠ ⟨b, hb⟩ := fun h ↦ hab (congrArg Fin.val h)
  have hind : (fun ω ↦ Z a ω ^ 2) ⟂ᵢ[μ] (fun ω ↦ Z b ω ^ 2) :=
    (hZ_indep.indepFun hab_fin).comp (measurable_id.pow_const 2) (measurable_id.pow_const 2)
  have hmul : (fun ω ↦ Z a ω * Z a ω * Z b ω * Z b ω) =
      fun ω ↦ (Z a ω ^ 2) * (Z b ω ^ 2) := by
    ext ω; ring
  rw [hmul, hind.integral_fun_mul_eq_mul_integral
    ((hZ a ha).aestronglyMeasurable.pow 2) ((hZ b hb).aestronglyMeasurable.pow 2),
    hZ2 a ha, hZ2 b hb, pow_two]

private lemma integral_mul_four_perm {a b c d e f g h : Ω → ℝ}
    (hperm : ∀ ω, a ω * b ω * c ω * d ω = e ω * f ω * g ω * h ω) :
    ∫ ω, a ω * b ω * c ω * d ω ∂μ = ∫ ω, e ω * f ω * g ω * h ω ∂μ :=
  integral_congr_ae (Filter.Eventually.of_forall hperm)

private lemma integral_Z_mul_four {N : ℕ} {Z : ℕ → Ω → ℝ} {μ₂ μ₄ : ℝ}
    (hZ : ∀ n < N, MemLp (Z n) 4 μ)
    (hZ1 : ∀ n < N, ∫ ω, Z n ω ∂μ = 0)
    (hZ2 : ∀ n < N, ∫ ω, Z n ω ^ 2 ∂μ = μ₂)
    (hZ4 : ∀ n < N, ∫ ω, Z n ω ^ 4 ∂μ = μ₄)
    (hZ_indep : iIndepFun (fun i : Fin N ↦ Z i) μ)
    {i₁ i₂ i₃ i₄ : ℕ} (hi₁ : i₁ < N) (hi₂ : i₂ < N) (hi₃ : i₃ < N) (hi₄ : i₄ < N) :
    ∫ ω, Z i₁ ω * Z i₂ ω * Z i₃ ω * Z i₄ ω ∂μ = quadExpect μ₂ μ₄ i₁ i₂ i₃ i₄ := by
  rcases eq_or_ne i₁ i₂ with rfl | h12
  · rcases eq_or_ne i₁ i₃ with rfl | h13
    · rcases eq_or_ne i₁ i₄ with rfl | h14
      · simp_rw [show ∀ x : ℝ, x * x * x * x = x ^ 4 from fun x ↦ by ring]
        rw [hZ4 i₁ hi₁]; simp [quadExpect]
      · rw [integral_mul_four_perm (e := Z i₄) (f := Z i₁) (g := Z i₁) (h := Z i₁)
            (fun _ ↦ by ring),
          integral_Z_single_vanish hZ hZ1 hZ_indep hi₄ hi₁ hi₁ hi₁ h14.symm h14.symm h14.symm]
        simp [quadExpect, h14]
    · rcases eq_or_ne i₃ i₄ with rfl | h34
      · rw [integral_Z_pair_sq hZ hZ2 hZ_indep hi₁ hi₃ h13]
        simp [quadExpect, h13]
      · rw [integral_mul_four_perm (e := Z i₃) (f := Z i₁) (g := Z i₁) (h := Z i₄)
            (fun _ ↦ by ring),
          integral_Z_single_vanish hZ hZ1 hZ_indep hi₃ hi₁ hi₁ hi₄ h13.symm h13.symm h34]
        simp [quadExpect, h13, h34]
  · rcases eq_or_ne i₁ i₃ with rfl | h13
    · rcases eq_or_ne i₂ i₄ with rfl | h24
      · rw [integral_mul_four_perm (e := Z i₁) (f := Z i₁) (g := Z i₂) (h := Z i₂)
            (fun _ ↦ by ring),
          integral_Z_pair_sq hZ hZ2 hZ_indep hi₁ hi₂ h12]
        simp [quadExpect, h12]
      · rw [integral_mul_four_perm (e := Z i₂) (f := Z i₁) (g := Z i₁) (h := Z i₄)
            (fun _ ↦ by ring),
          integral_Z_single_vanish hZ hZ1 hZ_indep hi₂ hi₁ hi₁ hi₄ h12.symm h12.symm h24]
        simp [quadExpect, h12, h12.symm, h24]
    · rcases eq_or_ne i₁ i₄ with rfl | h14
      · rcases eq_or_ne i₂ i₃ with rfl | h23
        · rw [integral_mul_four_perm (e := Z i₁) (f := Z i₁) (g := Z i₂) (h := Z i₂)
              (fun _ ↦ by ring),
            integral_Z_pair_sq hZ hZ2 hZ_indep hi₁ hi₂ h12]
          simp [quadExpect, h12]
        · rw [integral_mul_four_perm (e := Z i₂) (f := Z i₁) (g := Z i₃) (h := Z i₁)
              (fun _ ↦ by ring),
            integral_Z_single_vanish hZ hZ1 hZ_indep hi₂ hi₁ hi₃ hi₁ h12.symm h23 h12.symm]
          simp [quadExpect, h12, h12.symm, h13, h23]
      · rw [integral_Z_single_vanish hZ hZ1 hZ_indep hi₁ hi₂ hi₃ hi₄ h12 h13 h14]
        simp [quadExpect, h12, h13, h14]

private lemma integral_sum_range₂ {N : ℕ} {f : ℕ → ℕ → Ω → ℝ}
    (hf : ∀ i < N, ∀ j < N, Integrable (f i j) μ) :
    ∫ ω, ∑ i ∈ range N, ∑ j ∈ range N, f i j ω ∂μ =
      ∑ i ∈ range N, ∑ j ∈ range N, ∫ ω, f i j ω ∂μ := by
  rw [integral_finsetSum _ fun i hi ↦
    integrable_finsetSum _ fun j hj ↦ hf i (mem_range.mp hi) j (mem_range.mp hj)]
  exact sum_congr rfl fun i hi ↦
    integral_finsetSum _ fun j hj ↦ hf i (mem_range.mp hi) j (mem_range.mp hj)

private lemma integral_sum_range₃ {N : ℕ} {f : ℕ → ℕ → ℕ → Ω → ℝ}
    (hf : ∀ i < N, ∀ j < N, ∀ k < N, Integrable (f i j k) μ) :
    ∫ ω, ∑ i ∈ range N, ∑ j ∈ range N, ∑ k ∈ range N, f i j k ω ∂μ =
      ∑ i ∈ range N, ∑ j ∈ range N, ∑ k ∈ range N, ∫ ω, f i j k ω ∂μ := by
  rw [integral_finsetSum _ fun i hi ↦ integrable_finsetSum _ fun j hj ↦
    integrable_finsetSum _ fun k hk ↦
      hf i (mem_range.mp hi) j (mem_range.mp hj) k (mem_range.mp hk)]
  exact sum_congr rfl fun i hi ↦
    integral_sum_range₂ (fun j hj k hk ↦ hf i (mem_range.mp hi) j hj k hk)

private lemma integral_sum_range₄ {N : ℕ} {f : ℕ → ℕ → ℕ → ℕ → Ω → ℝ}
    (hf : ∀ i < N, ∀ j < N, ∀ k < N, ∀ l < N, Integrable (f i j k l) μ) :
    ∫ ω, ∑ i ∈ range N, ∑ j ∈ range N, ∑ k ∈ range N, ∑ l ∈ range N, f i j k l ω ∂μ =
      ∑ i ∈ range N, ∑ j ∈ range N, ∑ k ∈ range N, ∑ l ∈ range N, ∫ ω, f i j k l ω ∂μ := by
  rw [integral_finsetSum _ fun i hi ↦ integrable_finsetSum _ fun j hj ↦
    integrable_finsetSum _ fun k hk ↦ integrable_finsetSum _ fun l hl ↦
      hf i (mem_range.mp hi) j (mem_range.mp hj) k (mem_range.mp hk) l (mem_range.mp hl)]
  exact sum_congr rfl fun i hi ↦
    integral_sum_range₃ (fun j hj k hk l hl ↦ hf i (mem_range.mp hi) j hj k hk l hl)

private lemma integral_powSum_moments [IsProbabilityMeasure μ]
    {N : ℕ} {Z : ℕ → Ω → ℝ} {μ₂ μ₄ : ℝ}
    (hZ : ∀ n < N, MemLp (Z n) 4 μ)
    (hZ1 : ∀ n < N, ∫ ω, Z n ω ∂μ = 0)
    (hZ2 : ∀ n < N, ∫ ω, Z n ω ^ 2 ∂μ = μ₂)
    (hZ4 : ∀ n < N, ∫ ω, Z n ω ^ 4 ∂μ = μ₄)
    (hZ_indep : iIndepFun (fun i : Fin N ↦ Z i) μ) :
    (∫ ω, powerSum 1 N (fun n ↦ Z n ω) ^ 4 ∂μ =
        (N : ℝ) * μ₄ + 3 * (N : ℝ) * ((N : ℝ) - 1) * μ₂ ^ 2) ∧
    (∫ ω, powerSum 1 N (fun n ↦ Z n ω) ^ 2 * powerSum 2 N (fun n ↦ Z n ω) ∂μ =
        (N : ℝ) * μ₄ + (N : ℝ) * ((N : ℝ) - 1) * μ₂ ^ 2) ∧
    (∫ ω, powerSum 2 N (fun n ↦ Z n ω) ^ 2 ∂μ =
        (N : ℝ) * μ₄ + (N : ℝ) * ((N : ℝ) - 1) * μ₂ ^ 2) ∧
    (∫ ω, powerSum 1 N (fun n ↦ Z n ω) * powerSum 3 N (fun n ↦ Z n ω) ∂μ = (N : ℝ) * μ₄) ∧
    (∫ ω, powerSum 4 N (fun n ↦ Z n ω) ∂μ = (N : ℝ) * μ₄) := by
  have hi4 (i : ℕ) (hi : i < N) (j : ℕ) (hj : j < N) (k : ℕ) (hk : k < N)
      (l : ℕ) (hl : l < N) : Integrable (fun ω ↦ Z i ω * Z j ω * Z k ω * Z l ω) μ :=
    integrable_mul_four_of_memLp_four (hZ i hi) (hZ j hj) (hZ k hk) (hZ l hl)
  have hz4 {i₁ i₂ i₃ i₄ : ℕ} (h1 : i₁ < N) (h2 : i₂ < N) (h3 : i₃ < N) (h4 : i₄ < N) :
      ∫ ω, Z i₁ ω * Z i₂ ω * Z i₃ ω * Z i₄ ω ∂μ = quadExpect μ₂ μ₄ i₁ i₂ i₃ i₄ :=
    integral_Z_mul_four hZ hZ1 hZ2 hZ4 hZ_indep h1 h2 h3 h4
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp_rw [powerSum_one_pow_four_eq]
    rw [integral_sum_range₄ hi4]
    exact (sum_congr rfl fun i hi ↦ sum_congr rfl fun j hj ↦ sum_congr rfl fun k hk ↦
      sum_congr rfl fun l hl ↦ hz4 (mem_range.mp hi) (mem_range.mp hj) (mem_range.mp hk)
        (mem_range.mp hl)).trans (sum_quadExpect_four N μ₂ μ₄)
  · simp_rw [powerSum_one_sq_mul_two_eq]
    rw [integral_sum_range₃ (fun i hi j hj k hk ↦ hi4 i hi j hj k hk k hk)]
    exact (sum_congr rfl fun i hi ↦ sum_congr rfl fun j hj ↦ sum_congr rfl fun k hk ↦
      hz4 (mem_range.mp hi) (mem_range.mp hj) (mem_range.mp hk) (mem_range.mp hk)).trans
      (sum_quadExpect_three N μ₂ μ₄)
  · simp_rw [powerSum_two_sq_eq]
    rw [integral_sum_range₂ (fun i hi j hj ↦ hi4 i hi i hi j hj j hj)]
    exact (sum_congr rfl fun i hi ↦ sum_congr rfl fun j hj ↦
      hz4 (mem_range.mp hi) (mem_range.mp hi) (mem_range.mp hj) (mem_range.mp hj)).trans
      (sum_quadExpect_two_sq N μ₂ μ₄)
  · simp_rw [powerSum_one_mul_three_eq]
    rw [integral_sum_range₂ (fun i hi j hj ↦ hi4 i hi j hj j hj j hj)]
    exact (sum_congr rfl fun i hi ↦ sum_congr rfl fun j hj ↦
      hz4 (mem_range.mp hi) (mem_range.mp hj) (mem_range.mp hj) (mem_range.mp hj)).trans
      (sum_quadExpect_one_three N μ₂ μ₄)
  · simp only [powerSum_apply]
    rw [integral_finsetSum _ fun i hi ↦
      integrable_pow_four_of_memLp_four (hZ i (mem_range.mp hi))]
    rw [sum_congr rfl fun i hi ↦ hZ4 i (mem_range.mp hi), sum_const, card_range, nsmul_eq_mul]

private lemma centered_of_moments [IsProbabilityMeasure μ]
    {N : ℕ} {Y : ℕ → Ω → ℝ} {m μ₂ μ₄ : ℝ}
    (hY : ∀ n < N, MemLp (Y n) 4 μ)
    (hm : ∀ n < N, ∫ ω, Y n ω ∂μ = m)
    (h2 : ∀ n < N, centralMoment (Y n) 2 μ = μ₂)
    (h4 : ∀ n < N, centralMoment (Y n) 4 μ = μ₄)
    (hindep : iIndepFun (fun i : Fin N ↦ Y i) μ) :
    let Z : ℕ → Ω → ℝ := fun n ω ↦ Y n ω - m
    (∀ n < N, MemLp (Z n) 4 μ) ∧
    (∀ n < N, ∫ ω, Z n ω ∂μ = 0) ∧
    (∀ n < N, ∫ ω, Z n ω ^ 2 ∂μ = μ₂) ∧
    (∀ n < N, ∫ ω, Z n ω ^ 4 ∂μ = μ₄) ∧
    iIndepFun (fun i : Fin N ↦ Z i) μ := by
  intro Z
  refine ⟨fun n hn ↦ (hY n hn).sub (memLp_const m), ?_, ?_, ?_, ?_⟩
  · intro n hn
    rw [integral_sub (integrable_of_memLp_four (hY n hn)) (integrable_const m), hm n hn,
      integral_const, probReal_univ, smul_eq_mul, one_mul, sub_self]
  · intro n hn
    have h := h2 n hn
    simpa only [centralMoment, Pi.pow_apply, Pi.sub_apply, hm n hn] using h
  · intro n hn
    have h := h4 n hn
    simpa only [centralMoment, Pi.pow_apply, Pi.sub_apply, hm n hn] using h
  · exact hindep.comp (fun _ x ↦ x - m) (fun _ ↦ measurable_sub_const m)

private lemma nat_cast_sub_ne_zero {N k : ℕ} (hk : k < N) : (N : ℝ) - (k : ℝ) ≠ 0 := by
  have h : (k : ℝ) < (N : ℝ) := by exact_mod_cast hk
  linarith

/-- Unbiasedness of Dwyer's fourth $h$-statistic under independent $L^4(\mu)$ observations with
common mean $m$, second central moment $\mu_2$, and fourth central moment $\mu_4$, for $N \ge 4$. -/
theorem integral_hStat4_eq_of_moments [IsProbabilityMeasure μ]
    {N : ℕ} (hN : 4 ≤ N) {Y : ℕ → Ω → ℝ} {m μ₂ μ₄ : ℝ}
    (hY : ∀ n < N, MemLp (Y n) 4 μ)
    (hm : ∀ n < N, ∫ ω, Y n ω ∂μ = m)
    (h2 : ∀ n < N, centralMoment (Y n) 2 μ = μ₂)
    (h4 : ∀ n < N, centralMoment (Y n) 4 μ = μ₄)
    (hindep : iIndepFun (fun i : Fin N ↦ Y i) μ) :
    ∫ ω, hStat4 N (fun n ↦ Y n ω) ∂μ = μ₄ := by
  let Z : ℕ → Ω → ℝ := fun n ω ↦ Y n ω - m
  obtain ⟨hZ, hZ1, hZ2, hZ4, hZ_indep⟩ := centered_of_moments hY hm h2 h4 hindep
  obtain ⟨hm14, hm122, hm22, hm13, hm4⟩ := integral_powSum_moments hZ hZ1 hZ2 hZ4 hZ_indep
  have hshift : (fun ω ↦ hStat4 N (fun n ↦ Y n ω)) = fun ω ↦ hStat4 N (fun n ↦ Z n ω) := by
    ext ω; exact (hStat4_sub_const N (fun n ↦ Y n ω) m).symm
  rw [hshift]
  simp only [hStat4_apply]
  rw [integral_quad_combo hZ (-3) (6 * (N : ℝ)) (9 - 6 * (N : ℝ))
    (-4 * (N : ℝ) ^ 2 + 8 * (N : ℝ) - 12) ((N : ℝ) ^ 3 - 2 * (N : ℝ) ^ 2 + 3 * (N : ℝ))
    ((N : ℝ) * ((N : ℝ) - 1) * ((N : ℝ) - 2) * ((N : ℝ) - 3)),
    hm14, hm122, hm22, hm13, hm4]
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hN1 : (N : ℝ) - 1 ≠ 0 := by simpa using nat_cast_sub_ne_zero (by omega : 1 < N)
  have hN2 : (N : ℝ) - 2 ≠ 0 := by simpa using nat_cast_sub_ne_zero (by omega : 2 < N)
  have hN3 : (N : ℝ) - 3 ≠ 0 := by simpa using nat_cast_sub_ne_zero (by omega : 3 < N)
  field_simp [hN0, hN1, hN2, hN3]
  ring

/-- Unbiasedness of Dwyer's fourth $h$-statistic `ProbabilityTheory.hStat4` for i.i.d. $L^4(\mu)$
observations on a probability space when $N \ge 4$. -/
theorem integral_hStat4_eq [IsProbabilityMeasure μ]
    {N : ℕ} (hN : 4 ≤ N) {Y : ℕ → Ω → ℝ}
    (hY : ∀ n < N, MemLp (Y n) 4 μ)
    (hid : ∀ n < N, IdentDistrib (Y n) (Y 0) μ μ)
    (hindep : iIndepFun (fun i : Fin N ↦ Y i) μ) :
    ∫ ω, hStat4 N (fun n ↦ Y n ω) ∂μ = centralMoment (Y 0) 4 μ :=
  integral_hStat4_eq_of_moments hN hY (fun n hn ↦ (hid n hn).integral_eq)
    (fun n hn ↦ (hid n hn).centralMoment_eq 2) (fun n hn ↦ (hid n hn).centralMoment_eq 4) hindep

/-- Unbiasedness of the Tracy--Gupta polyache under independent $L^4(\mu)$ observations with
common mean $m$, second central moment $\mu_2$, and fourth central moment $\mu_4$, for $N \ge 4$. -/
theorem integral_polyache22_eq_of_moments [IsProbabilityMeasure μ]
    {N : ℕ} (hN : 4 ≤ N) {Y : ℕ → Ω → ℝ} {m μ₂ μ₄ : ℝ}
    (hY : ∀ n < N, MemLp (Y n) 4 μ)
    (hm : ∀ n < N, ∫ ω, Y n ω ∂μ = m)
    (h2 : ∀ n < N, centralMoment (Y n) 2 μ = μ₂)
    (h4 : ∀ n < N, centralMoment (Y n) 4 μ = μ₄)
    (hindep : iIndepFun (fun i : Fin N ↦ Y i) μ) :
    ∫ ω, polyache22 N (fun n ↦ Y n ω) ∂μ = μ₂ ^ 2 := by
  let Z : ℕ → Ω → ℝ := fun n ω ↦ Y n ω - m
  obtain ⟨hZ, hZ1, hZ2, hZ4, hZ_indep⟩ := centered_of_moments hY hm h2 h4 hindep
  obtain ⟨hm14, hm122, hm22, hm13, hm4⟩ := integral_powSum_moments hZ hZ1 hZ2 hZ4 hZ_indep
  have hshift : (fun ω ↦ polyache22 N (fun n ↦ Y n ω)) =
      fun ω ↦ (1 * powerSum 1 N (fun n ↦ Z n ω) ^ 4 +
        (-2 * (N : ℝ)) * powerSum 1 N (fun n ↦ Z n ω) ^ 2 * powerSum 2 N (fun n ↦ Z n ω) +
        ((N : ℝ) ^ 2 - 3 * (N : ℝ) + 3) * powerSum 2 N (fun n ↦ Z n ω) ^ 2 +
        (4 * (N : ℝ) - 4) * powerSum 1 N (fun n ↦ Z n ω) * powerSum 3 N (fun n ↦ Z n ω) +
        (-(N : ℝ) ^ 2 + (N : ℝ)) * powerSum 4 N (fun n ↦ Z n ω)) /
        ((N : ℝ) * ((N : ℝ) - 1) * ((N : ℝ) - 2) * ((N : ℝ) - 3)) := by
    ext ω
    rw [← polyache22_sub_const N (fun n ↦ Y n ω) m, polyache22_apply]
    ring
  rw [hshift, integral_quad_combo hZ 1 (-2 * (N : ℝ)) ((N : ℝ) ^ 2 - 3 * (N : ℝ) + 3)
    (4 * (N : ℝ) - 4) (-(N : ℝ) ^ 2 + (N : ℝ))
    ((N : ℝ) * ((N : ℝ) - 1) * ((N : ℝ) - 2) * ((N : ℝ) - 3)),
    hm14, hm122, hm22, hm13, hm4]
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hN1 : (N : ℝ) - 1 ≠ 0 := by simpa using nat_cast_sub_ne_zero (by omega : 1 < N)
  have hN2 : (N : ℝ) - 2 ≠ 0 := by simpa using nat_cast_sub_ne_zero (by omega : 2 < N)
  have hN3 : (N : ℝ) - 3 ≠ 0 := by simpa using nat_cast_sub_ne_zero (by omega : 3 < N)
  field_simp [hN0, hN1, hN2, hN3]
  ring

/-- Unbiasedness of the Tracy--Gupta polyache `ProbabilityTheory.polyache22` for i.i.d. $L^4(\mu)$
observations on a probability space when $N \ge 4$. -/
theorem integral_polyache22_eq [IsProbabilityMeasure μ]
    {N : ℕ} (hN : 4 ≤ N) {Y : ℕ → Ω → ℝ}
    (hY : ∀ n < N, MemLp (Y n) 4 μ)
    (hid : ∀ n < N, IdentDistrib (Y n) (Y 0) μ μ)
    (hindep : iIndepFun (fun i : Fin N ↦ Y i) μ) :
    ∫ ω, polyache22 N (fun n ↦ Y n ω) ∂μ = centralMoment (Y 0) 2 μ ^ 2 :=
  integral_polyache22_eq_of_moments hN hY (fun n hn ↦ (hid n hn).integral_eq)
    (fun n hn ↦ (hid n hn).centralMoment_eq 2) (fun n hn ↦ (hid n hn).centralMoment_eq 4) hindep

/-- **Cho's variance formula** under common-moment independent $L^4(\mu)$ observations: for
$N \ge 2$, $\mathrm{Var}_\mu(S_N^2) = V_2(N, \mu_2, \mu_4) / N$. -/
theorem variance_mcSampleBesselVariance_eq_of_moments [IsProbabilityMeasure μ]
    {N : ℕ} (hN : 2 ≤ N) {Y : ℕ → Ω → ℝ} {m μ₂ μ₄ : ℝ}
    (hY : ∀ n < N, MemLp (Y n) 4 μ)
    (hm : ∀ n < N, ∫ ω, Y n ω ∂μ = m)
    (h2 : ∀ n < N, centralMoment (Y n) 2 μ = μ₂)
    (h4 : ∀ n < N, centralMoment (Y n) 4 μ = μ₄)
    (hindep : iIndepFun (fun i : Fin N ↦ Y i) μ) :
    variance (fun ω ↦ mcSampleBesselVariance N (fun n ↦ Y n ω)) μ =
      sampleVarPopFactor N μ₂ μ₄ / (N : ℝ) := by
  let Z : ℕ → Ω → ℝ := fun n ω ↦ Y n ω - m
  obtain ⟨hZ, hZ1, hZ2, hZ4, hZ_indep⟩ := centered_of_moments hY hm h2 h4 hindep
  obtain ⟨hm14, hm122, hm22, -, -⟩ := integral_powSum_moments hZ hZ1 hZ2 hZ4 hZ_indep
  have hshift : (fun ω ↦ mcSampleBesselVariance N (fun n ↦ Y n ω)) =
      fun ω ↦ mcSampleBesselVariance N (fun n ↦ Z n ω) := by
    ext ω; exact (mcSampleBesselVariance_add_const N (fun n ↦ Y n ω) (-m)).symm
  rw [hshift, variance_eq_sub (memLp_mcSampleBesselVariance_two hZ)]
  have hZ_L2 : ∀ n < N, MemLp (Z n) 2 μ := fun n hn ↦ (hZ n hn).mono_exponent (by norm_num)
  have hZ_var : ∀ n < N, variance (Z n) μ = μ₂ := by
    intro n hn
    rw [← centralMoment_two_eq_variance (hZ_L2 n hn).aemeasurable]
    simp only [centralMoment, Pi.pow_apply, Pi.sub_apply]
    rw [show ∫ ω, Z n ω ∂μ = 0 from hZ1 n hn]
    simpa only [sub_zero] using hZ2 n hn
  have hZ_cov : ∀ i < N, ∀ j < N, i ≠ j → cov[Z i, Z j; μ] = 0 := by
    intro i hi j hj hij
    have hij_fin : (⟨i, hi⟩ : Fin N) ≠ ⟨j, hj⟩ := fun h ↦ hij (congrArg Fin.val h)
    exact (hZ_indep.indepFun hij_fin).covariance_eq_zero (hZ_L2 i hi) (hZ_L2 j hj)
  have hmean : ∫ ω, mcSampleBesselVariance N (fun n ↦ Z n ω) ∂μ = μ₂ :=
    integral_mcSampleBesselVariance_eq hN hZ_L2 hZ1 hZ_var hZ_cov
  have hsq_eq : ((fun ω ↦ mcSampleBesselVariance N (fun n ↦ Z n ω)) ^ 2) =
      fun ω ↦ (1 * powerSum 1 N (fun n ↦ Z n ω) ^ 4 +
        (-2 * (N : ℝ)) * powerSum 1 N (fun n ↦ Z n ω) ^ 2 * powerSum 2 N (fun n ↦ Z n ω) +
        (N : ℝ) ^ 2 * powerSum 2 N (fun n ↦ Z n ω) ^ 2 +
        0 * powerSum 1 N (fun n ↦ Z n ω) * powerSum 3 N (fun n ↦ Z n ω) +
        0 * powerSum 4 N (fun n ↦ Z n ω)) / ((N : ℝ) * ((N : ℝ) - 1)) ^ 2 := by
    ext ω; simp only [Pi.pow_apply, mcSampleBesselVariance_eq_powerSum, div_pow]; ring
  have hsec : ∫ ω, ((fun ω ↦ mcSampleBesselVariance N (fun n ↦ Z n ω)) ^ 2) ω ∂μ =
      (1 * ((N : ℝ) * μ₄ + 3 * (N : ℝ) * ((N : ℝ) - 1) * μ₂ ^ 2) +
        (-2 * (N : ℝ)) * ((N : ℝ) * μ₄ + (N : ℝ) * ((N : ℝ) - 1) * μ₂ ^ 2) +
        (N : ℝ) ^ 2 * ((N : ℝ) * μ₄ + (N : ℝ) * ((N : ℝ) - 1) * μ₂ ^ 2) + 0 + 0) /
        ((N : ℝ) * ((N : ℝ) - 1)) ^ 2 := by
    rw [hsq_eq, integral_quad_combo hZ 1 (-2 * (N : ℝ)) ((N : ℝ) ^ 2) 0 0
      (((N : ℝ) * ((N : ℝ) - 1)) ^ 2), hm14, hm122, hm22]
    simp
  change (∫ ω, ((fun ω ↦ mcSampleBesselVariance N (fun n ↦ Z n ω)) ^ 2) ω ∂μ) -
      (∫ ω, mcSampleBesselVariance N (fun n ↦ Z n ω) ∂μ) ^ 2 =
    sampleVarPopFactor N μ₂ μ₄ / (N : ℝ)
  rw [hsec, hmean, sampleVarPopFactor_apply]
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hN1 : (N : ℝ) - 1 ≠ 0 := by simpa using nat_cast_sub_ne_zero (by omega : 1 < N)
  field_simp [hN0, hN1]
  ring

/-- **Cho's variance formula**: for i.i.d. $L^4(\mu)$ observations $Y_0, \dots, Y_{N-1}$ ($N \ge 2$)
on a probability space,
$\mathrm{Var}_\mu(S_N^2) = \frac{1}{N}\left(\mu_4 - \mu_2^2 \frac{N - 3}{N - 1}\right)$. -/
theorem variance_mcSampleBesselVariance_eq [IsProbabilityMeasure μ]
    {N : ℕ} (hN : 2 ≤ N) {Y : ℕ → Ω → ℝ}
    (hY : ∀ n < N, MemLp (Y n) 4 μ)
    (hid : ∀ n < N, IdentDistrib (Y n) (Y 0) μ μ)
    (hindep : iIndepFun (fun i : Fin N ↦ Y i) μ) :
    variance (fun ω ↦ mcSampleBesselVariance N (fun n ↦ Y n ω)) μ =
      sampleVarPopFactor N (centralMoment (Y 0) 2 μ) (centralMoment (Y 0) 4 μ) / (N : ℝ) :=
  variance_mcSampleBesselVariance_eq_of_moments hN hY (fun n hn ↦ (hid n hn).integral_eq)
    (fun n hn ↦ (hid n hn).centralMoment_eq 2) (fun n hn ↦ (hid n hn).centralMoment_eq 4) hindep

/-- Unbiasedness of `ProbabilityTheory.mcSampleVarFactor` under common-moment independent
$L^4(\mu)$ observations for $N \ge 4$. -/
theorem integral_mcSampleVarFactor_eq_of_moments [IsProbabilityMeasure μ]
    {N : ℕ} (hN : 4 ≤ N) {Y : ℕ → Ω → ℝ} {m μ₂ μ₄ : ℝ}
    (hY : ∀ n < N, MemLp (Y n) 4 μ)
    (hm : ∀ n < N, ∫ ω, Y n ω ∂μ = m)
    (h2 : ∀ n < N, centralMoment (Y n) 2 μ = μ₂)
    (h4 : ∀ n < N, centralMoment (Y n) 4 μ = μ₄)
    (hindep : iIndepFun (fun i : Fin N ↦ Y i) μ) :
    ∫ ω, mcSampleVarFactor N (fun n ↦ Y n ω) ∂μ = sampleVarPopFactor N μ₂ μ₄ := by
  have hint1 := integrable_hStat4 hY
  have hint2 : Integrable (fun ω ↦ polyache22 N (fun n ↦ Y n ω) *
      ((N : ℝ) - 3) / ((N : ℝ) - 1)) μ :=
    ((integrable_polyache22 hY).mul_const ((N : ℝ) - 3)).div_const ((N : ℝ) - 1)
  simp only [mcSampleVarFactor_apply, sampleVarPopFactor_apply]
  rw [integral_sub hint1 hint2, integral_div, integral_mul_const,
    integral_hStat4_eq_of_moments hN hY hm h2 h4 hindep,
    integral_polyache22_eq_of_moments hN hY hm h2 h4 hindep]

/-- Unbiasedness of `ProbabilityTheory.mcSampleVarFactor` for i.i.d. $L^4(\mu)$ observations on a
probability space when $N \ge 4$:
$\int_\Omega \widehat{V}_{2,N}(n \mapsto Y_n(\omega))\,\mathrm{d}\mu(\omega) =
V_2(N, \mu_2(Y_0), \mu_4(Y_0))$. -/
theorem integral_mcSampleVarFactor_eq [IsProbabilityMeasure μ]
    {N : ℕ} (hN : 4 ≤ N) {Y : ℕ → Ω → ℝ}
    (hY : ∀ n < N, MemLp (Y n) 4 μ)
    (hid : ∀ n < N, IdentDistrib (Y n) (Y 0) μ μ)
    (hindep : iIndepFun (fun i : Fin N ↦ Y i) μ) :
    ∫ ω, mcSampleVarFactor N (fun n ↦ Y n ω) ∂μ =
      sampleVarPopFactor N (centralMoment (Y 0) 2 μ) (centralMoment (Y 0) 4 μ) :=
  integral_mcSampleVarFactor_eq_of_moments hN hY (fun n hn ↦ (hid n hn).integral_eq)
    (fun n hn ↦ (hid n hn).centralMoment_eq 2) (fun n hn ↦ (hid n hn).centralMoment_eq 4) hindep

/-- Variance-scaled unbiasedness of `ProbabilityTheory.mcSampleVarFactor`: for i.i.d. $L^4(\mu)$
observations on a probability space with $N \ge 4$,
$\int_\Omega \widehat{V}_{2,N}(n \mapsto Y_n(\omega))\,\mathrm{d}\mu(\omega) =
N\,\mathrm{Var}_\mu(S_N^2)$. -/
theorem integral_mcSampleVarFactor_eq_mul_variance [IsProbabilityMeasure μ]
    {N : ℕ} (hN : 4 ≤ N) {Y : ℕ → Ω → ℝ}
    (hY : ∀ n < N, MemLp (Y n) 4 μ)
    (hid : ∀ n < N, IdentDistrib (Y n) (Y 0) μ μ)
    (hindep : iIndepFun (fun i : Fin N ↦ Y i) μ) :
    ∫ ω, mcSampleVarFactor N (fun n ↦ Y n ω) ∂μ =
      (N : ℝ) * variance (fun ω ↦ mcSampleBesselVariance N (fun n ↦ Y n ω)) μ := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [integral_mcSampleVarFactor_eq hN hY hid hindep,
    variance_mcSampleBesselVariance_eq (by omega) hY hid hindep, mul_div_cancel₀ _ hN0]

end MeasureTheoreticSampleMoments

/-! ### Four-coordinate i.i.d. Rademacher non-vacuity witness -/

section Witnesses

/-- Joint non-vacuity witness on `Fin 4 → Bool`: four i.i.d. symmetric $\{-1, +1\}$ Rademacher
coordinates satisfy all hypotheses of `ProbabilityTheory.integral_hStat4_eq`,
`ProbabilityTheory.integral_polyache22_eq`,
`ProbabilityTheory.variance_mcSampleBesselVariance_eq`, and
`ProbabilityTheory.integral_mcSampleVarFactor_eq`, with $\mu_2 = 1$, $\mu_4 = 1$,
$\mathrm{Var}(S_4^2) = 1/6$, and $\mathbb{E}[\widehat{V}_{2,4}] = 2/3$. -/
theorem exists_iid_four_sampleMoments_witness :
    ∃ (μ : Measure (Fin 4 → Bool)) (Y : ℕ → (Fin 4 → Bool) → ℝ),
      IsProbabilityMeasure μ ∧
      (∀ n < 4, MemLp (Y n) 4 μ) ∧
      (∀ n < 4, IdentDistrib (Y n) (Y 0) μ μ) ∧
      iIndepFun (fun i : Fin 4 ↦ Y i) μ ∧
      centralMoment (Y 0) 2 μ = 1 ∧
      centralMoment (Y 0) 4 μ = 1 ∧
      ∫ ω, hStat4 4 (fun n ↦ Y n ω) ∂μ = 1 ∧
      ∫ ω, polyache22 4 (fun n ↦ Y n ω) ∂μ = 1 ∧
      variance (fun ω ↦ mcSampleBesselVariance 4 (fun n ↦ Y n ω)) μ = 1 / 6 ∧
      ∫ ω, mcSampleVarFactor 4 (fun n ↦ Y n ω) ∂μ = 2 / 3 := by
  let ν : Measure Bool :=
    (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false
  have hhalf : (1 / 2 : ℝ≥0∞) ≠ ∞ := by norm_num
  have hν_prob : IsProbabilityMeasure ν := by
    constructor
    simp only [ν, add_apply, smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
      Set.indicator_univ, Pi.one_apply, smul_eq_mul, mul_one]
    rw [← ENNReal.add_div, one_add_one_eq_two, ENNReal.div_self two_ne_zero ENNReal.ofNat_ne_top]
  let μ : Measure (Fin 4 → Bool) := Measure.pi (fun _ : Fin 4 ↦ ν)
  have hμ_prob : IsProbabilityMeasure μ := inferInstance
  let coord : Bool → ℝ := fun b ↦ if b then 1 else -1
  let Y : ℕ → (Fin 4 → Bool) → ℝ := fun n ω ↦ if h : n < 4 then coord (ω ⟨n, h⟩) else 0
  have hcoord_meas : Measurable coord := Measurable.of_discrete
  have hY_meas : ∀ n < 4, Measurable (Y n) := fun n hn ↦ by
    have h_eq : Y n = fun ω ↦ coord (ω ⟨n, hn⟩) := by ext ω; simp [Y, hn]
    rw [h_eq]
    exact hcoord_meas.comp (measurable_pi_apply (⟨n, hn⟩ : Fin 4))
  have hY_memLp : ∀ n < 4, MemLp (Y n) 4 μ := fun n hn ↦
    MemLp.of_bound (hY_meas n hn).aestronglyMeasurable 1 (Filter.Eventually.of_forall fun ω ↦ by
      simp only [Y, hn, ↓reduceDIte, coord]; split_ifs <;> norm_num)
  have h_mp : ∀ i : Fin 4, MeasurePreserving (fun ω : Fin 4 → Bool ↦ ω i) μ ν :=
    fun i ↦ measurePreserving_eval (fun _ : Fin 4 ↦ ν) i
  have hid : ∀ n < 4, IdentDistrib (Y n) (Y 0) μ μ := fun n hn ↦ by
    have hYn_eq : Y n = coord ∘ (fun ω : Fin 4 → Bool ↦ ω ⟨n, hn⟩) := by ext ω; simp [Y, hn]
    have hY0_eq : Y 0 = coord ∘ (fun ω : Fin 4 → Bool ↦ ω 0) := by ext ω; simp [Y]
    rw [hYn_eq, hY0_eq]
    refine ⟨(hcoord_meas.comp (measurable_pi_apply (⟨n, hn⟩ : Fin 4))).aemeasurable,
      (hcoord_meas.comp (measurable_pi_apply (0 : Fin 4))).aemeasurable, ?_⟩
    rw [← Measure.map_map hcoord_meas (measurable_pi_apply (⟨n, hn⟩ : Fin 4)),
      ← Measure.map_map hcoord_meas (measurable_pi_apply (0 : Fin 4)),
      (h_mp ⟨n, hn⟩).map_eq, (h_mp 0).map_eq]
  have hindep : iIndepFun (fun i : Fin 4 ↦ Y i) μ := by
    have hpi : iIndepFun (fun (i : Fin 4) (ω : Fin 4 → Bool) ↦ coord (ω i)) μ :=
      (iIndepFun_pi (fun _ ↦ measurable_id.aemeasurable)).comp (fun _ ↦ coord)
        (fun _ ↦ hcoord_meas)
    exact hpi.congr fun i ↦ Filter.EventuallyEq.of_eq (by ext ω; simp [Y, i.2])
  have hint_ν : ∀ g : Bool → ℝ, ∫ b, g b ∂ν = (g true + g false) / 2 := fun g ↦ by
    have h1 : Integrable g ((1 / 2 : ℝ≥0∞) • Measure.dirac true) :=
      (integrable_dirac eNorm_lt_top).smul_measure hhalf
    have h2 : Integrable g ((1 / 2 : ℝ≥0∞) • Measure.dirac false) :=
      (integrable_dirac eNorm_lt_top).smul_measure hhalf
    dsimp only [ν]
    rw [integral_add_measure h1 h2, integral_smul_measure, integral_smul_measure,
      integral_dirac, integral_dirac]
    norm_num [ENNReal.toReal_div]; ring
  have h_push : ∀ p : ℕ, ∫ ω, Y 0 ω ^ p ∂μ = ∫ b, coord b ^ p ∂ν := fun p ↦ by
    have hY0_eq : (fun ω ↦ Y 0 ω ^ p) = fun ω ↦ (fun b ↦ coord b ^ p) (ω 0) := by
      ext ω; simp [Y]
    have hmp : Measure.map (fun ω : Fin 4 → Bool ↦ ω 0) μ = ν := (h_mp 0).map_eq
    have hp_meas : AEStronglyMeasurable (fun b ↦ coord b ^ p) ν :=
      (Measurable.of_discrete : Measurable (fun b ↦ coord b ^ p)).aestronglyMeasurable
    have hint := integral_map (h_mp 0).aemeasurable (hmp ▸ hp_meas)
    rw [hmp] at hint
    rw [hY0_eq, ← hint]
  have hm1 : ∫ ω, Y 0 ω ∂μ = 0 := by
    simpa only [pow_one] using (h_push 1).trans (by rw [hint_ν]; norm_num [coord])
  have hc2 : centralMoment (Y 0) 2 μ = 1 := by
    simp only [centralMoment, Pi.pow_apply, Pi.sub_apply, hm1, sub_zero]
    rw [h_push 2, hint_ν]; norm_num [coord]
  have hc4 : centralMoment (Y 0) 4 μ = 1 := by
    simp only [centralMoment, Pi.pow_apply, Pi.sub_apply, hm1, sub_zero]
    rw [h_push 4, hint_ν]; norm_num [coord]
  refine ⟨μ, Y, hμ_prob, hY_memLp, hid, hindep, hc2, hc4, ?_, ?_, ?_, ?_⟩
  · rw [integral_hStat4_eq le_rfl hY_memLp hid hindep, hc4]
  · rw [integral_polyache22_eq le_rfl hY_memLp hid hindep, hc2, one_pow]
  · rw [variance_mcSampleBesselVariance_eq (by omega) hY_memLp hid hindep, hc2, hc4,
      sampleVarPopFactor_apply]
    norm_num
  · rw [integral_mcSampleVarFactor_eq le_rfl hY_memLp hid hindep, hc2, hc4,
      sampleVarPopFactor_apply]
    norm_num

end Witnesses

end ProbabilityTheory
