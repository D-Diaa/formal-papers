module

public import PaperLib.InformationTheory.ChannelCoding.BinarySymmetric
public import PaperLib.InformationTheory.KullbackLeibler.DivergenceBounds
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.Probability.Kernel.Defs

/-!
# Base-2 Binary Cross-Entropy, Posterior Bit Probabilities, and Channel Coding Losses

Extensions to base-2 binary entropy (`concavity`, lower/upper bounds, continuity), extended
base-2 Bernoulli Kullback–Leibler divergence and binary cross-entropy loss on `unitInterval`,
exact pointwise Bernoulli cross-entropy decomposition, posterior bit probabilities for bit-vector
encoders over arbitrary measurable Markov kernels via Radon–Nikodym disintegration,
measurable-singleton Bayes' rule closed forms, and canonical definitions of per-bit and average
binary cross-entropy, conditional bit entropy, soft-MAP decoder, and bit error rate.

## Main declarations

* `InformationTheory.binEntropy2_half`, `binEntropy2_nonneg`, `binEntropy2_le_one`,
  `binEntropy2_continuous`, `concaveOn_binEntropy2`, `two_mul_le_binEntropy2`,
  `two_mul_min_le_binEntropy2`, `binEntropy2_min_eq`, `binaryKL2`, `binaryKL2_def`,
  `binaryKL2_self`, `binaryKL2_eq_zero_iff`, `binaryKL2_symm`, `binaryKL2_zero_right`,
  `binaryKL2_one_right`, `binaryKL2_of_pos_of_lt_one`, `measurable_binaryKL2`,
  `bitBCELoss`, `bitBCELoss_def`, `measurable_bitBCELoss`,
  `mul_bitBCELoss_true_add_mul_bitBCELoss_false`.
* `InformationTheory.uniformBitPMF`, `sum_uniformBitPMF`, `channelMarginalMeasure`,
  `isProbabilityMeasure_channelMarginalMeasure`,
  `kappa_absolutelyContinuous_channelMarginalMeasure`, `posteriorBitProb`,
  `measurable_posteriorBitProb`, `lintegral_posteriorBitProb_disintegration`,
  `integral_posteriorBitProb_disintegration`, `posteriorBitProb_eq_div_of_singleton`,
  `coe_posteriorBitProb_eq_div_of_singleton`,
  `coe_posteriorBitProb_uniformBitPMF_eq_div_of_singleton`.
* `InformationTheory.bitCrossEntropy`, `avgCrossEntropy`, `bitCondEntropy`,
  `bitCondEntropy_nonneg`, `bitCondEntropy_le_one`, `avgCondEntropy`, `avgCondEntropy_nonneg`,
  `avgCondEntropy_le_one`, `softMAPDecoder`, `measurable_softMAPDecoder`, `bitErrorRate`,
  `avgBitErrorRate`, `mapBitErrorRate`, `mapAvgBitErrorRate`.
-/

public section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Real Set

namespace InformationTheory

/-! ### Base-2 binary entropy, relative entropy, and cross-entropy loss -/

section Base2BinaryEntropy

/-- Base-2 binary entropy equals `1` at `1 / 2`. -/
theorem binEntropy2_half : binEntropy2 (1 / 2) = 1 := by
  simpa only [one_div] using binEntropy2_two_inv

/-- Base-2 binary entropy is nonnegative on `[0, 1]`. -/
theorem binEntropy2_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : 0 ≤ binEntropy2 p := by
  rw [binEntropy2_def]
  exact div_nonneg (Real.binEntropy_nonneg hp0 hp1) (Real.log_pos one_lt_two).le

/-- Base-2 binary entropy is bounded above by `1` everywhere on `ℝ`. -/
theorem binEntropy2_le_one (p : ℝ) : binEntropy2 p ≤ 1 := by
  rw [binEntropy2_def]
  exact (div_le_one (Real.log_pos one_lt_two)).mpr Real.binEntropy_le_log_two

/-- Base-2 binary entropy is continuous everywhere on `ℝ`. -/
@[fun_prop]
theorem binEntropy2_continuous : Continuous binEntropy2 := by
  have heq : binEntropy2 = fun p ↦ Real.binEntropy p / Real.log 2 := funext binEntropy2_def
  rw [heq]; fun_prop

/-- Base-2 binary entropy is concave on `[0, 1]`. -/
theorem concaveOn_binEntropy2 : ConcaveOn ℝ (Set.Icc 0 1) binEntropy2 := by
  have hc := Real.strictConcave_binEntropy.concaveOn
  refine ⟨hc.1, fun x hx y hy a b ha hb hab ↦ ?_⟩
  simp only [binEntropy2_def, smul_eq_mul]
  rw [show a * (Real.binEntropy x / Real.log 2) + b * (Real.binEntropy y / Real.log 2) =
      (a * Real.binEntropy x + b * Real.binEntropy y) / Real.log 2 by ring]
  exact div_le_div_of_nonneg_right (hc.2 hx hy ha hb hab) (Real.log_pos one_lt_two).le

/-- Linear lower bound `2 * p ≤ binEntropy2 p` on `[0, 1 / 2]`. -/
theorem two_mul_le_binEntropy2 {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 2) : 2 * p ≤ binEntropy2 p := by
  have hc := concaveOn_binEntropy2.2 (⟨le_rfl, zero_le_one⟩ : (0 : ℝ) ∈ Set.Icc 0 1)
    (⟨by norm_num, by norm_num⟩ : (1 / 2 : ℝ) ∈ Set.Icc 0 1)
    (by linarith : 0 ≤ 1 - 2 * p) (by linarith : 0 ≤ 2 * p) (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, binEntropy2_zero, binEntropy2_half, mul_one] at hc
  rwa [show 2 * p * (1 / 2 : ℝ) = p by ring] at hc

/-- Piecewise-linear lower bound `2 * min p (1 - p) ≤ binEntropy2 p` on `[0, 1]`. -/
theorem two_mul_min_le_binEntropy2 {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    2 * min p (1 - p) ≤ binEntropy2 p := by
  rcases le_total p (1 / 2) with hp | hp
  · rw [min_eq_left (by linarith)]; exact two_mul_le_binEntropy2 hp0 hp
  · rw [min_eq_right (by linarith), ← binEntropy2_one_sub p]
    exact two_mul_le_binEntropy2 (sub_nonneg.mpr hp1) (by linarith)

/-- Invariance of `binEntropy2` under folding `p ↦ min p (1 - p)`. -/
theorem binEntropy2_min_eq (p : ℝ) : binEntropy2 (min p (1 - p)) = binEntropy2 p := by
  rcases le_total p (1 - p) with hp | hp
  · rw [min_eq_left hp]
  · rw [min_eq_right hp, binEntropy2_one_sub]

end Base2BinaryEntropy

section Base2BinaryKLAndBCE

/-- Extended-nonnegative base-2 Bernoulli Kullback–Leibler divergence on `unitInterval`. -/
noncomputable def binaryKL2 (p q : unitInterval) : ℝ≥0∞ :=
  binaryKL p q / ENNReal.ofReal (Real.log 2)

/-- Definitional unfolding of `binaryKL2`. -/
theorem binaryKL2_def (p q : unitInterval) :
    binaryKL2 p q = binaryKL p q / ENNReal.ofReal (Real.log 2) := by rfl

/-- Base-2 binary relative entropy from any parameter `p` to itself is zero. -/
@[simp, grind =]
theorem binaryKL2_self (p : unitInterval) : binaryKL2 p p = 0 := by simp [binaryKL2_def]

/-- Base-2 binary relative entropy vanishes if and only if the two parameters coincide. -/
@[simp, grind =]
theorem binaryKL2_eq_zero_iff {p q : unitInterval} : binaryKL2 p q = 0 ↔ p = q := by
  rw [binaryKL2_def, div_eq_mul_inv, mul_eq_zero,
    or_iff_left (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top), binaryKL_eq_zero_iff]

/-- Reflection symmetry of `binaryKL2` under `p ↦ 1 - p`. -/
theorem binaryKL2_symm (p q : unitInterval) :
    binaryKL2 (unitInterval.symm p) (unitInterval.symm q) = binaryKL2 p q := by
  rw [binaryKL2_def, binaryKL2_def, binaryKL_symm]

/-- Boundary evaluation of `binaryKL2 p 0`. -/
theorem binaryKL2_zero_right (p : unitInterval) : binaryKL2 p 0 = if p = 0 then 0 else ∞ := by
  rw [binaryKL2_def, binaryKL_zero_right]
  split_ifs <;> simp [ENNReal.top_div_of_ne_top ENNReal.ofReal_ne_top]

/-- Boundary evaluation of `binaryKL2 p 1`. -/
theorem binaryKL2_one_right (p : unitInterval) : binaryKL2 p 1 = if p = 1 then 0 else ∞ := by
  rw [binaryKL2_def, binaryKL_one_right]
  split_ifs <;> simp [ENNReal.top_div_of_ne_top ENNReal.ofReal_ne_top]

/-- Closed-form real expression for `binaryKL2 p q` when `0 < q < 1`. -/
theorem binaryKL2_of_pos_of_lt_one (p : unitInterval) {q : unitInterval}
    (hq0 : 0 < (q : ℝ)) (hq1 : (q : ℝ) < 1) : binaryKL2 p q = ENNReal.ofReal
      (((p : ℝ) * Real.log ((p : ℝ) / q) +
        (1 - (p : ℝ)) * Real.log ((1 - (p : ℝ)) / (1 - q))) / Real.log 2) := by
  rw [binaryKL2_def, binaryKL_of_pos_of_lt_one p hq0 hq1,
    ← ENNReal.ofReal_div_of_pos (Real.log_pos one_lt_two)]

private lemma binaryKL_eq_ite (p q : unitInterval) :
    binaryKL p q = if q = 0 then (if p = 0 then 0 else ∞)
      else if q = 1 then (if p = 1 then 0 else ∞)
      else ENNReal.ofReal ((p : ℝ) * Real.log ((p : ℝ) / q) +
        (1 - (p : ℝ)) * Real.log ((1 - (p : ℝ)) / (1 - q))) := by
  by_cases hq0 : q = 0
  · subst hq0; simp only [↓reduceIte]; exact binaryKL_zero_right p
  · by_cases hq1 : q = 1
    · subst hq1; simp only [hq0, ↓reduceIte]; exact binaryKL_one_right p
    · simp only [hq0, hq1, ↓reduceIte]
      exact binaryKL_of_pos_of_lt_one p (lt_of_le_of_ne q.2.1 (Subtype.coe_ne_coe.mpr hq0).symm)
        (lt_of_le_of_ne q.2.2 (Subtype.coe_ne_coe.mpr hq1))

/-- Measurability of `y ↦ binaryKL2 (p y) (q y)` for measurable maps `p, q : 𝒴 → unitInterval`. -/
@[fun_prop]
theorem measurable_binaryKL2 {𝒴 : Type*} [MeasurableSpace 𝒴] {p q : 𝒴 → unitInterval}
    (hp : Measurable p) (hq : Measurable q) : Measurable fun y ↦ binaryKL2 (p y) (q y) := by
  have hbin : Measurable fun y ↦ binaryKL (p y) (q y) := by
    simp_rw [binaryKL_eq_ite]
    refine Measurable.ite (hq (measurableSet_singleton 0))
      (Measurable.ite (hp (measurableSet_singleton 0)) measurable_const measurable_const)
      (Measurable.ite (hq (measurableSet_singleton 1))
        (Measurable.ite (hp (measurableSet_singleton 1)) measurable_const measurable_const) ?_)
    have hpR : Measurable fun y ↦ (p y : ℝ) := continuous_subtype_val.measurable.comp hp
    have hqR : Measurable fun y ↦ (q y : ℝ) := continuous_subtype_val.measurable.comp hq
    fun_prop
  simpa only [binaryKL2_def, div_eq_mul_inv] using hbin.mul_const _

/-- Extended-nonnegative base-2 binary cross-entropy loss `-log₂ q` for `u = true` (with `∞` at
`q = 0`) and `-log₂ (1 - q)` for `u = false` (with `∞` at `q = 1`). -/
noncomputable def bitBCELoss (u : Bool) (q : unitInterval) : ℝ≥0∞ :=
  let r : unitInterval := cond u q (unitInterval.symm q)
  if r = 0 then ∞ else ENNReal.ofReal (-Real.log (r : ℝ) / Real.log 2)

/-- Definitional unfolding of `bitBCELoss`. -/
theorem bitBCELoss_def (u : Bool) (q : unitInterval) :
    bitBCELoss u q = let r : unitInterval := cond u q (unitInterval.symm q)
      if r = 0 then ∞ else ENNReal.ofReal (-Real.log (r : ℝ) / Real.log 2) := by rfl

/-- Cross-entropy loss at `u = true` and `q = 0` equals `∞`. -/
@[simp, grind =] theorem bitBCELoss_true_zero : bitBCELoss true 0 = ∞ := by
  rw [bitBCELoss_def]; exact ite_eq_left rfl

/-- Cross-entropy loss at `u = true` and `q = 1` equals `0`. -/
@[simp, grind =] theorem bitBCELoss_true_one : bitBCELoss true 1 = 0 := by
  rw [bitBCELoss_def]; exact (ite_eq_right one_ne_zero).trans (by simp)

/-- Cross-entropy loss at `u = false` and `q = 0` equals `0`. -/
@[simp, grind =] theorem bitBCELoss_false_zero : bitBCELoss false 0 = 0 := by
  rw [bitBCELoss_def]
  change (if unitInterval.symm (0 : unitInterval) = 0 then ∞
    else ENNReal.ofReal (-Real.log (unitInterval.symm (0 : unitInterval) : ℝ) / Real.log 2)) = 0
  rw [unitInterval.symm_zero, ite_eq_right one_ne_zero, Set.Icc.coe_one]; simp

/-- Cross-entropy loss at `u = false` and `q = 1` equals `∞`. -/
@[simp, grind =] theorem bitBCELoss_false_one : bitBCELoss false 1 = ∞ := by
  rw [bitBCELoss_def]; exact ite_eq_left unitInterval.symm_one

/-- Closed form for `bitBCELoss true q` when `q ≠ 0`. -/
theorem bitBCELoss_true_of_ne_zero {q : unitInterval} (hq : q ≠ 0) :
    bitBCELoss true q = ENNReal.ofReal (-Real.log (q : ℝ) / Real.log 2) := by
  rw [bitBCELoss_def]; exact ite_eq_right hq

/-- Closed form for `bitBCELoss false q` when `q ≠ 1`. -/
theorem bitBCELoss_false_of_ne_one {q : unitInterval} (hq : q ≠ 1) :
    bitBCELoss false q = ENNReal.ofReal (-Real.log (1 - (q : ℝ)) / Real.log 2) := by
  rw [bitBCELoss_def]; exact ite_eq_right (mt unitInterval.symm_eq_zero.mp hq)

/-- Measurability of `q ↦ bitBCELoss u q` for every `u : Bool`. -/
@[fun_prop]
theorem measurable_bitBCELoss (u : Bool) : Measurable (bitBCELoss u) := by
  let r : unitInterval → unitInterval := fun q ↦ cond u q (unitInterval.symm q)
  have hr : Measurable r := by
    cases u
    · exact unitInterval.continuous_symm.measurable
    · exact measurable_id
  have heq : bitBCELoss u = fun q : unitInterval ↦
      if r q = 0 then ∞ else ENNReal.ofReal (-Real.log (r q : ℝ) / Real.log 2) :=
    funext fun q ↦ bitBCELoss_def u q
  rw [heq]
  refine Measurable.ite (hr (measurableSet_singleton 0)) measurable_const ?_
  have hrR : Measurable fun q : unitInterval ↦ (r q : ℝ) :=
    continuous_subtype_val.measurable.comp hr
  fun_prop

private lemma mul_log_div_ge_sub {p q : ℝ} (hp0 : 0 ≤ p) (hq0 : 0 < q) :
    p - q ≤ p * Real.log (p / q) := by
  rcases hp0.eq_or_lt with rfl | hp_pos
  · simp; linarith
  · have hlog := Real.log_le_sub_one_of_pos (div_pos hq0 hp_pos)
    rw [Real.log_div hq0.ne' hp_pos.ne'] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog hp_pos.le
    rw [mul_sub, mul_sub, mul_div_cancel₀ _ hp_pos.ne', mul_one] at hmul
    rw [Real.log_div hp_pos.ne' hq0.ne']; linarith

private lemma mul_log_div_eq_mul_log_sub {p q : ℝ} (hq : q ≠ 0) :
    p * Real.log (p / q) = p * (Real.log p - Real.log q) := by
  rcases eq_or_ne p 0 with rfl | hp
  · simp
  · rw [Real.log_div hp hq]

/-- **Exact pointwise Bernoulli cross-entropy identity**: for all `p, q : unitInterval` (including
boundaries `p, q ∈ {0, 1}`), the expected base-2 cross-entropy decomposes into base-2 binary KL
divergence plus base-2 binary entropy. -/
theorem mul_bitBCELoss_true_add_mul_bitBCELoss_false (p q : unitInterval) :
    (unitInterval.toNNReal p : ℝ≥0∞) * bitBCELoss true q +
        (unitInterval.toNNReal (unitInterval.symm p) : ℝ≥0∞) * bitBCELoss false q =
      binaryKL2 p q + ENNReal.ofReal (binEntropy2 p) := by
  by_cases hq0 : q = 0
  · subst hq0
    rw [bitBCELoss_true_zero, bitBCELoss_false_zero, mul_zero, add_zero, binaryKL2_zero_right]
    by_cases hp0 : p = 0
    · subst hp0
      rw [unitInterval.toNNReal_zero, ENNReal.coe_zero, zero_mul, ite_eq_left rfl,
        Set.Icc.coe_zero, binEntropy2_zero, ENNReal.ofReal_zero, add_zero]
    · have hp_ne : (unitInterval.toNNReal p : ℝ≥0∞) ≠ 0 := by
        intro h; apply hp0; ext
        exact congrArg NNReal.toReal (ENNReal.coe_eq_zero.mp h)
      rw [ite_eq_right hp0, ENNReal.mul_top hp_ne, top_add]
  by_cases hq1 : q = 1
  · subst hq1
    rw [bitBCELoss_true_one, bitBCELoss_false_one, mul_zero, zero_add, binaryKL2_one_right]
    by_cases hp1 : p = 1
    · subst hp1
      rw [unitInterval.symm_one, unitInterval.toNNReal_zero, ENNReal.coe_zero, zero_mul,
        ite_eq_left rfl, Set.Icc.coe_one, binEntropy2_one, ENNReal.ofReal_zero, add_zero]
    · have hsp_ne : (unitInterval.toNNReal (unitInterval.symm p) : ℝ≥0∞) ≠ 0 := by
        intro h; apply hp1; ext
        exact (sub_eq_zero.mp (congrArg NNReal.toReal (ENNReal.coe_eq_zero.mp h))).symm
      rw [ite_eq_right hp1, ENNReal.mul_top hsp_ne, top_add]
  have hq0_pos : 0 < (q : ℝ) := lt_of_le_of_ne q.2.1 (Subtype.coe_ne_coe.mpr hq0).symm
  have hq1_lt : (q : ℝ) < 1 := lt_of_le_of_ne q.2.2 (Subtype.coe_ne_coe.mpr hq1)
  have h1q_pos : 0 < 1 - (q : ℝ) := sub_pos.mpr hq1_lt
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  rw [bitBCELoss_true_of_ne_zero hq0, bitBCELoss_false_of_ne_one hq1,
    binaryKL2_of_pos_of_lt_one p hq0_pos hq1_lt,
    ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_coe_nnreal,
    unitInterval.coe_toNNReal, unitInterval.coe_toNNReal, unitInterval.coe_symm_eq]
  have hneg_log_q : 0 ≤ -Real.log (q : ℝ) / Real.log 2 :=
    div_nonneg (neg_nonneg.mpr (Real.log_nonpos q.2.1 hq1_lt.le)) hlog2_pos.le
  have hneg_log_1q : 0 ≤ -Real.log (1 - (q : ℝ)) / Real.log 2 :=
    div_nonneg (neg_nonneg.mpr (Real.log_nonpos h1q_pos.le (sub_le_self 1 q.2.1))) hlog2_pos.le
  have hkl_nonneg : 0 ≤ ((p : ℝ) * Real.log ((p : ℝ) / q) +
      (1 - (p : ℝ)) * Real.log ((1 - (p : ℝ)) / (1 - q))) / Real.log 2 :=
    div_nonneg (by linarith [mul_log_div_ge_sub p.2.1 hq0_pos,
      mul_log_div_ge_sub (sub_nonneg.mpr p.2.2) h1q_pos]) hlog2_pos.le
  rw [← ENNReal.ofReal_mul p.2.1, ← ENNReal.ofReal_mul (sub_nonneg.mpr p.2.2),
    ← ENNReal.ofReal_add (mul_nonneg p.2.1 hneg_log_q)
      (mul_nonneg (sub_nonneg.mpr p.2.2) hneg_log_1q),
    ← ENNReal.ofReal_add hkl_nonneg (binEntropy2_nonneg p.2.1 p.2.2)]
  congr 1
  rw [binEntropy2_def, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub,
    mul_log_div_eq_mul_log_sub hq0_pos.ne', mul_log_div_eq_mul_log_sub h1q_pos.ne']
  dsimp only [Real.negMulLog]
  ring

end Base2BinaryKLAndBCE

/-! ### Channel coding setup and Radon–Nikodym posterior bit probabilities -/

section ChannelPosterior

/-- Uniform prior probability mass function on length-`k` bit vectors `Fin k → Bool`. -/
noncomputable def uniformBitPMF (k : ℕ) : (Fin k → Bool) → ℝ≥0 := fun _ ↦ (2 : ℝ≥0)⁻¹ ^ k

/-- Definitional unfolding of `uniformBitPMF`. -/
theorem uniformBitPMF_def (k : ℕ) : uniformBitPMF k = fun _ ↦ (2 : ℝ≥0)⁻¹ ^ k := by rfl

/-- Pointwise evaluation of `uniformBitPMF`. -/
@[simp, grind =]
theorem uniformBitPMF_apply (k : ℕ) (u : Fin k → Bool) :
    uniformBitPMF k u = (2 : ℝ≥0)⁻¹ ^ k := by rfl

/-- Every entry of `uniformBitPMF k` is strictly nonzero. -/
theorem uniformBitPMF_ne_zero (k : ℕ) (u : Fin k → Bool) : uniformBitPMF k u ≠ 0 := by
  simp [uniformBitPMF_apply]

/-- Total mass of `uniformBitPMF k` equals `1`. -/
theorem sum_uniformBitPMF (k : ℕ) : ∑ u : Fin k → Bool, uniformBitPMF k u = 1 := by
  simp_rw [uniformBitPMF_apply]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, ← mul_pow,
    mul_inv_cancel₀ (two_ne_zero' ℝ≥0), one_pow]

variable {k : ℕ} {𝒳 𝒴 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]

private lemma finset_sum_measure_apply {ι : Type*} (t : Finset ι) (μ : ι → Measure 𝒴)
    (s : Set 𝒴) : (∑ i ∈ t, μ i) s = ∑ i ∈ t, μ i s := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih => rw [Finset.sum_insert ha, add_apply, ih, Finset.sum_insert ha]

/-- Marginal output measure on `𝒴` induced by prior `pU`, encoder `f : (Fin k → Bool) → 𝒳`,
and channel kernel `κ : Kernel 𝒳 𝒴`. -/
noncomputable def channelMarginalMeasure (pU : (Fin k → Bool) → ℝ≥0) (κ : Kernel 𝒳 𝒴)
    (f : (Fin k → Bool) → 𝒳) : Measure 𝒴 := ∑ u : Fin k → Bool, (pU u : ℝ≥0∞) • κ (f u)

/-- Definitional unfolding of `channelMarginalMeasure`. -/
theorem channelMarginalMeasure_def (pU : (Fin k → Bool) → ℝ≥0) (κ : Kernel 𝒳 𝒴)
    (f : (Fin k → Bool) → 𝒳) :
    channelMarginalMeasure pU κ f = ∑ u : Fin k → Bool, (pU u : ℝ≥0∞) • κ (f u) := by rfl

/-- Measurable-set evaluation of `channelMarginalMeasure`. -/
@[simp]
theorem channelMarginalMeasure_apply (pU : (Fin k → Bool) → ℝ≥0) (κ : Kernel 𝒳 𝒴)
    (f : (Fin k → Bool) → 𝒳) (s : Set 𝒴) :
    channelMarginalMeasure pU κ f s = ∑ u : Fin k → Bool, (pU u : ℝ≥0∞) * κ (f u) s := by
  rw [channelMarginalMeasure_def, finset_sum_measure_apply]; simp

/-- For any Markov kernel `κ` and `ℝ≥0`-valued weight function `pU`, `channelMarginalMeasure pU κ f`
is a finite measure. -/
instance instIsFiniteMeasureChannelMarginalMeasure (pU : (Fin k → Bool) → ℝ≥0)
    (κ : Kernel 𝒳 𝒴) [IsMarkovKernel κ] (f : (Fin k → Bool) → 𝒳) :
    IsFiniteMeasure (channelMarginalMeasure pU κ f) where
  measure_univ_lt_top := by
    rw [channelMarginalMeasure_apply]; simp only [measure_univ, mul_one]; norm_cast
    exact ENNReal.coe_lt_top

/-- Whenever `∑ u, pU u = 1` and `κ` is a Markov kernel, `channelMarginalMeasure pU κ f` is a
probability measure. -/
theorem isProbabilityMeasure_channelMarginalMeasure (pU : (Fin k → Bool) → ℝ≥0)
    (κ : Kernel 𝒳 𝒴) [IsMarkovKernel κ] (f : (Fin k → Bool) → 𝒳)
    (hpU : ∑ u : Fin k → Bool, pU u = 1) :
    IsProbabilityMeasure (channelMarginalMeasure pU κ f) where
  measure_univ := by
    rw [channelMarginalMeasure_apply]; simp only [measure_univ, mul_one]; norm_cast

/-- Under the uniform bit prior `uniformBitPMF k`, `channelMarginalMeasure` is a probability
measure for every Markov kernel `κ`. -/
instance instIsProbabilityMeasureChannelMarginalMeasureUniform (κ : Kernel 𝒳 𝒴)
    [IsMarkovKernel κ] (f : (Fin k → Bool) → 𝒳) :
    IsProbabilityMeasure (channelMarginalMeasure (uniformBitPMF k) κ f) :=
  isProbabilityMeasure_channelMarginalMeasure (uniformBitPMF k) κ f (sum_uniformBitPMF k)

/-- Each weighted branch `(pU u : ℝ≥0∞) • κ (f u)` is absolutely continuous with respect to
`channelMarginalMeasure pU κ f`. -/
theorem smul_kappa_absolutelyContinuous_channelMarginalMeasure
    (pU : (Fin k → Bool) → ℝ≥0) (κ : Kernel 𝒳 𝒴) (f : (Fin k → Bool) → 𝒳) (u : Fin k → Bool) :
    (pU u : ℝ≥0∞) • κ (f u) ≪ channelMarginalMeasure pU κ f := by
  refine Measure.absolutelyContinuous_of_le ?_
  rw [channelMarginalMeasure_def]
  exact Finset.single_le_sum (f := fun v ↦ (pU v : ℝ≥0∞) • κ (f v))
    (fun _ _ ↦ Measure.zero_le _) (Finset.mem_univ u)

/-- Whenever `pU u ≠ 0`, `κ (f u)` is absolutely continuous with respect to
`channelMarginalMeasure pU κ f`. -/
theorem kappa_absolutelyContinuous_channelMarginalMeasure
    (pU : (Fin k → Bool) → ℝ≥0) (κ : Kernel 𝒳 𝒴) (f : (Fin k → Bool) → 𝒳)
    {u : Fin k → Bool} (hu : pU u ≠ 0) : κ (f u) ≪ channelMarginalMeasure pU κ f := by
  refine Measure.AbsolutelyContinuous.mk fun s _ hs ↦ ?_
  rw [channelMarginalMeasure_apply, Finset.sum_eq_zero_iff] at hs
  exact (mul_eq_zero.mp (hs u (Finset.mem_univ u))).resolve_left (ENNReal.coe_ne_zero.mpr hu)

/-- Under `uniformBitPMF k`, `κ (f u) ≪ channelMarginalMeasure (uniformBitPMF k) κ f` for every
input bit vector `u`. -/
theorem kappa_absolutelyContinuous_channelMarginalMeasure_uniform
    (κ : Kernel 𝒳 𝒴) (f : (Fin k → Bool) → 𝒳) (u : Fin k → Bool) :
    κ (f u) ≪ channelMarginalMeasure (uniformBitPMF k) κ f :=
  kappa_absolutelyContinuous_channelMarginalMeasure (uniformBitPMF k) κ f
    (uniformBitPMF_ne_zero k u)

private noncomputable def posteriorBitWeight (pU : (Fin k → Bool) → ℝ≥0) (κ : Kernel 𝒳 𝒴)
    (f : (Fin k → Bool) → 𝒳) (i : Fin k) (b : Bool) (y : 𝒴) : ℝ≥0∞ :=
  ∑ u ∈ Finset.univ.filter (fun u : Fin k → Bool ↦ u i = b),
    (pU u : ℝ≥0∞) * (κ (f u)).rnDeriv (channelMarginalMeasure pU κ f) y

private lemma measurable_posteriorBitWeight (pU : (Fin k → Bool) → ℝ≥0) (κ : Kernel 𝒳 𝒴)
    (f : (Fin k → Bool) → 𝒳) (i : Fin k) (b : Bool) :
    Measurable (posteriorBitWeight pU κ f i b) :=
  Finset.measurable_sum _ fun _ _ ↦ (Measure.measurable_rnDeriv _ _).const_mul _

/-- Canonical measurable posterior bit probability `P(Uᵢ = true ∣ Y = y)` in `unitInterval`,
constructed via Radon–Nikodym derivatives against `channelMarginalMeasure pU κ f` and clamped to
`[0, 1]`. -/
noncomputable def posteriorBitProb (pU : (Fin k → Bool) → ℝ≥0) (κ : Kernel 𝒳 𝒴)
    (f : (Fin k → Bool) → 𝒳) (i : Fin k) (y : 𝒴) : unitInterval :=
  Set.projIcc 0 1 zero_le_one
    (∑ u ∈ Finset.univ.filter (fun u : Fin k → Bool ↦ u i = true),
      (pU u : ℝ≥0∞) * (κ (f u)).rnDeriv (channelMarginalMeasure pU κ f) y).toReal

/-- Definitional unfolding of `posteriorBitProb`. -/
theorem posteriorBitProb_def (pU : (Fin k → Bool) → ℝ≥0) (κ : Kernel 𝒳 𝒴)
    (f : (Fin k → Bool) → 𝒳) (i : Fin k) (y : 𝒴) :
    posteriorBitProb pU κ f i y =
      Set.projIcc 0 1 zero_le_one
        (∑ u ∈ Finset.univ.filter (fun u : Fin k → Bool ↦ u i = true),
          (pU u : ℝ≥0∞) * (κ (f u)).rnDeriv (channelMarginalMeasure pU κ f) y).toReal := by rfl

/-- Measurability of `y ↦ posteriorBitProb pU κ f i y` on any measurable space `𝒴`. -/
@[fun_prop]
theorem measurable_posteriorBitProb (pU : (Fin k → Bool) → ℝ≥0) (κ : Kernel 𝒳 𝒴)
    (f : (Fin k → Bool) → 𝒳) (i : Fin k) : Measurable (posteriorBitProb pU κ f i) :=
  continuous_projIcc.measurable.comp
    (ENNReal.measurable_toReal.comp (measurable_posteriorBitWeight pU κ f i true))

private lemma filter_ne_true_eq_filter_false (k : ℕ) (i : Fin k) :
    Finset.univ.filter (fun u : Fin k → Bool ↦ ¬ u i = true) =
      Finset.univ.filter (fun u : Fin k → Bool ↦ u i = false) := by
  ext u; cases u i <;> simp

private lemma withDensity_finset_sum {α ι : Type*} [MeasurableSpace α] (μ : Measure α)
    (s : Finset ι) (g : ι → α → ℝ≥0∞) (hg : ∀ i ∈ s, Measurable (g i)) :
    μ.withDensity (fun x ↦ ∑ i ∈ s, g i x) = ∑ i ∈ s, μ.withDensity (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [show (fun x ↦ g a x + ∑ i ∈ s, g i x) = g a + (fun x ↦ ∑ i ∈ s, g i x) from rfl,
      withDensity_add_left (hg a (Finset.mem_insert_self a s)),
      ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)]

private lemma lintegral_finset_sum' {α ι : Type*} [MeasurableSpace α] (μ : Measure α)
    (s : Finset ι) (g : ι → α → ℝ≥0∞) (hg : ∀ i ∈ s, Measurable (g i)) :
    ∫⁻ x, (∑ i ∈ s, g i x) ∂μ = ∑ i ∈ s, ∫⁻ x, g i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [lintegral_add_left (hg a (Finset.mem_insert_self a s)),
      ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)]

private lemma integral_finset_sum' {α ι : Type*} [MeasurableSpace α] (μ : Measure α)
    (s : Finset ι) (g : ι → α → ℝ) (hg : ∀ i ∈ s, Integrable (g i) μ) :
    ∫ x, (∑ i ∈ s, g i x) ∂μ = ∑ i ∈ s, ∫ x, g i x ∂μ := by
  classical
  have hint : ∀ u : Finset ι, (∀ i ∈ u, Integrable (g i) μ) →
      Integrable (fun x ↦ ∑ i ∈ u, g i x) μ := fun u hu ↦ by
    induction u using Finset.induction_on with
    | empty => simp
    | insert a t ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hu a (Finset.mem_insert_self a t)).add
        (ih fun i hi ↦ hu i (Finset.mem_insert_of_mem hi))
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hg a (Finset.mem_insert_self a s))
      (hint s fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)]

private lemma ae_sum_mul_rnDeriv_eq_one (pU : (Fin k → Bool) → ℝ≥0) (κ : Kernel 𝒳 𝒴)
    [IsMarkovKernel κ] (f : (Fin k → Bool) → 𝒳) :
    (fun y ↦ ∑ u : Fin k → Bool,
      (pU u : ℝ≥0∞) * (κ (f u)).rnDeriv (channelMarginalMeasure pU κ f) y) =ᵐ[
        channelMarginalMeasure pU κ f] 1 := by
  set μY := channelMarginalMeasure pU κ f
  let D : 𝒴 → ℝ≥0∞ := fun y ↦ ∑ u : Fin k → Bool, (pU u : ℝ≥0∞) * (κ (f u)).rnDeriv μY y
  have hD_meas : Measurable D :=
    Finset.measurable_sum _ fun _ _ ↦ (Measure.measurable_rnDeriv _ _).const_mul _
  have hwith : μY.withDensity D = μY.withDensity 1 := by
    rw [withDensity_one, withDensity_finset_sum μY Finset.univ
      (fun u y ↦ (pU u : ℝ≥0∞) * (κ (f u)).rnDeriv μY y)
      (fun _ _ ↦ (Measure.measurable_rnDeriv _ _).const_mul _)]
    change (∑ u : Fin k → Bool, μY.withDensity fun y ↦ (pU u : ℝ≥0∞) * (κ (f u)).rnDeriv μY y) =
      ∑ u : Fin k → Bool, (pU u : ℝ≥0∞) • κ (f u)
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    have hsmul : μY.withDensity (fun y ↦ (pU u : ℝ≥0∞) * (κ (f u)).rnDeriv μY y) =
        (pU u : ℝ≥0∞) • μY.withDensity ((κ (f u)).rnDeriv μY) := by
      ext s hs
      rw [withDensity_apply _ hs, smul_apply, smul_eq_mul, withDensity_apply _ hs,
        lintegral_const_mul _ (Measure.measurable_rnDeriv _ _)]
    rw [hsmul]
    rcases eq_or_ne (pU u) 0 with hu0 | hu0
    · simp [hu0]
    · rw [Measure.withDensity_rnDeriv_eq (κ (f u)) μY
        (kappa_absolutelyContinuous_channelMarginalMeasure pU κ f hu0)]
  exact (Measure.rnDeriv_withDensity μY hD_meas).symm.trans
    (hwith ▸ Measure.rnDeriv_withDensity μY measurable_const)

private lemma ae_posteriorBitWeight_true_add_false (pU : (Fin k → Bool) → ℝ≥0) (κ : Kernel 𝒳 𝒴)
    [IsMarkovKernel κ] (f : (Fin k → Bool) → 𝒳) (i : Fin k) :
    (fun y ↦ posteriorBitWeight pU κ f i true y + posteriorBitWeight pU κ f i false y) =ᵐ[
      channelMarginalMeasure pU κ f] 1 := by
  filter_upwards [ae_sum_mul_rnDeriv_eq_one pU κ f] with y hy
  simp only [posteriorBitWeight, Pi.one_apply]
  have hpart := Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun u : Fin k → Bool ↦ u i = true)
    (fun u : Fin k → Bool ↦ (pU u : ℝ≥0∞) * (κ (f u)).rnDeriv (channelMarginalMeasure pU κ f) y)
  rw [filter_ne_true_eq_filter_false] at hpart
  exact hpart.trans hy

/-- Almost everywhere under `channelMarginalMeasure pU κ f`, the `ℝ≥0∞`-coerced
`posteriorBitProb pU κ f i y` equals
`∑ u with u i = true, (pU u : ℝ≥0∞) * rnDeriv (κ (f u)) μY y`. -/
theorem ae_posteriorBitProb_eq (pU : (Fin k → Bool) → ℝ≥0) (κ : Kernel 𝒳 𝒴)
    [IsMarkovKernel κ] (f : (Fin k → Bool) → 𝒳) (i : Fin k) :
    ∀ᵐ y ∂(channelMarginalMeasure pU κ f),
      (unitInterval.toNNReal (posteriorBitProb pU κ f i y) : ℝ≥0∞) =
        ∑ u ∈ Finset.univ.filter (fun u : Fin k → Bool ↦ u i = true),
          (pU u : ℝ≥0∞) * (κ (f u)).rnDeriv (channelMarginalMeasure pU κ f) y := by
  filter_upwards [ae_posteriorBitWeight_true_add_false pU κ f i] with y hy
  simp only [Pi.one_apply] at hy
  change (unitInterval.toNNReal (posteriorBitProb pU κ f i y) : ℝ≥0∞) =
    posteriorBitWeight pU κ f i true y
  have hle1 : posteriorBitWeight pU κ f i true y ≤ 1 := le_trans le_self_add hy.le
  have hnetop : posteriorBitWeight pU κ f i true y ≠ ∞ := (hle1.trans_lt ENNReal.one_lt_top).ne
  have hreal_le1 : (posteriorBitWeight pU κ f i true y).toReal ≤ 1 :=
    ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hle1)
  rw [← ENNReal.ofReal_coe_nnreal, unitInterval.coe_toNNReal, posteriorBitProb_def]
  have hproj :
      ((Set.projIcc 0 1 zero_le_one (posteriorBitWeight pU κ f i true y).toReal : unitInterval) :
        ℝ) = (posteriorBitWeight pU κ f i true y).toReal :=
    congrArg Subtype.val (Set.projIcc_of_mem zero_le_one ⟨ENNReal.toReal_nonneg, hreal_le1⟩)
  change ENNReal.ofReal
      ((Set.projIcc 0 1 zero_le_one (posteriorBitWeight pU κ f i true y).toReal : unitInterval) :
        ℝ) = posteriorBitWeight pU κ f i true y
  rw [hproj, ENNReal.ofReal_toReal hnetop]

/-- Almost everywhere under `channelMarginalMeasure pU κ f`, the complementary weight
`unitInterval.symm (posteriorBitProb pU κ f i y)` equals
`∑ u with u i = false, (pU u : ℝ≥0∞) * rnDeriv (κ (f u)) μY y`. -/
theorem ae_symm_posteriorBitProb_eq (pU : (Fin k → Bool) → ℝ≥0) (κ : Kernel 𝒳 𝒴)
    [IsMarkovKernel κ] (f : (Fin k → Bool) → 𝒳) (i : Fin k) :
    ∀ᵐ y ∂(channelMarginalMeasure pU κ f),
      (unitInterval.toNNReal (unitInterval.symm (posteriorBitProb pU κ f i y)) : ℝ≥0∞) =
        ∑ u ∈ Finset.univ.filter (fun u : Fin k → Bool ↦ u i = false),
          (pU u : ℝ≥0∞) * (κ (f u)).rnDeriv (channelMarginalMeasure pU κ f) y := by
  filter_upwards [ae_posteriorBitWeight_true_add_false pU κ f i,
    ae_posteriorBitProb_eq pU κ f i] with y hy htrue
  simp only [Pi.one_apply] at hy
  change (unitInterval.toNNReal (unitInterval.symm (posteriorBitProb pU κ f i y)) : ℝ≥0∞) =
    posteriorBitWeight pU κ f i false y
  have hsum_pi : (unitInterval.toNNReal (posteriorBitProb pU κ f i y) : ℝ≥0∞) +
      (unitInterval.toNNReal (unitInterval.symm (posteriorBitProb pU κ f i y)) : ℝ≥0∞) = 1 := by
    rw [← ENNReal.coe_add, unitInterval.toNNReal_add_toNNReal_symm, ENNReal.coe_one]
  rw [htrue] at hsum_pi
  have hnetop : posteriorBitWeight pU κ f i true y ≠ ∞ :=
    ((le_trans le_self_add hy.le).trans_lt ENNReal.one_lt_top).ne
  exact (ENNReal.add_right_inj hnetop).mp (hsum_pi.trans hy.symm)

private lemma ae_toReal_posterior_eq (pU : (Fin k → Bool) → ℝ≥0) (κ : Kernel 𝒳 𝒴)
    (f : (Fin k → Bool) → 𝒳) (i : Fin k) (b : Bool) (q : 𝒴 → unitInterval)
    (hq : ∀ᵐ y ∂(channelMarginalMeasure pU κ f),
      (unitInterval.toNNReal (q y) : ℝ≥0∞) =
        ∑ u ∈ Finset.univ.filter (fun u : Fin k → Bool ↦ u i = b),
          (pU u : ℝ≥0∞) * (κ (f u)).rnDeriv (channelMarginalMeasure pU κ f) y) :
    ∀ᵐ y ∂(channelMarginalMeasure pU κ f),
      (q y : ℝ) = ∑ u ∈ Finset.univ.filter (fun u : Fin k → Bool ↦ u i = b),
        (pU u : ℝ) * ((κ (f u)).rnDeriv (channelMarginalMeasure pU κ f) y).toReal := by
  filter_upwards [hq] with y hy
  have hcongr := congrArg ENNReal.toReal hy
  rw [ENNReal.coe_toReal, unitInterval.coe_toNNReal] at hcongr
  rw [hcongr, ENNReal.toReal_sum]
  · exact Finset.sum_congr rfl fun u _ ↦ by rw [ENNReal.toReal_mul, ENNReal.coe_toReal]
  · intro u hu
    have hle : (pU u : ℝ≥0∞) * (κ (f u)).rnDeriv (channelMarginalMeasure pU κ f) y ≤ 1 := by
      have h1 := Finset.single_le_sum (f := fun v ↦ (pU v : ℝ≥0∞) *
        (κ (f v)).rnDeriv (channelMarginalMeasure pU κ f) y) (fun _ _ ↦ bot_le) hu
      rw [← hy] at h1
      exact h1.trans (by exact_mod_cast (q y).2.2)
    exact (hle.trans_lt ENNReal.one_lt_top).ne

/-- Real-valued almost-everywhere posterior identity for bit `i` equal to `true`. -/
theorem ae_coe_posteriorBitProb_eq (pU : (Fin k → Bool) → ℝ≥0) (κ : Kernel 𝒳 𝒴)
    [IsMarkovKernel κ] (f : (Fin k → Bool) → 𝒳) (i : Fin k) :
    ∀ᵐ y ∂(channelMarginalMeasure pU κ f),
      (posteriorBitProb pU κ f i y : ℝ) =
        ∑ u ∈ Finset.univ.filter (fun u : Fin k → Bool ↦ u i = true),
          (pU u : ℝ) * ((κ (f u)).rnDeriv (channelMarginalMeasure pU κ f) y).toReal :=
  ae_toReal_posterior_eq pU κ f i true (posteriorBitProb pU κ f i)
    (ae_posteriorBitProb_eq pU κ f i)

/-- Real-valued almost-everywhere posterior identity for bit `i` equal to `false`. -/
theorem ae_one_sub_posteriorBitProb_eq (pU : (Fin k → Bool) → ℝ≥0) (κ : Kernel 𝒳 𝒴)
    [IsMarkovKernel κ] (f : (Fin k → Bool) → 𝒳) (i : Fin k) :
    ∀ᵐ y ∂(channelMarginalMeasure pU κ f),
      1 - (posteriorBitProb pU κ f i y : ℝ) =
        ∑ u ∈ Finset.univ.filter (fun u : Fin k → Bool ↦ u i = false),
          (pU u : ℝ) * ((κ (f u)).rnDeriv (channelMarginalMeasure pU κ f) y).toReal :=
  ae_toReal_posterior_eq pU κ f i false (fun y ↦ unitInterval.symm (posteriorBitProb pU κ f i y))
    (ae_symm_posteriorBitProb_eq pU κ f i)

private lemma mul_lintegral_kappa_eq_lintegral_mul_rnDeriv (pU : (Fin k → Bool) → ℝ≥0)
    (κ : Kernel 𝒳 𝒴) [IsMarkovKernel κ] (f : (Fin k → Bool) → 𝒳)
    (u : Fin k → Bool) {φ : 𝒴 → ℝ≥0∞} (hφ : Measurable φ) :
    (pU u : ℝ≥0∞) * ∫⁻ y, φ y ∂(κ (f u)) =
      ∫⁻ y, ((pU u : ℝ≥0∞) * (κ (f u)).rnDeriv (channelMarginalMeasure pU κ f) y) * φ y
        ∂(channelMarginalMeasure pU κ f) := by
  rcases eq_or_ne (pU u) 0 with hu0 | hu0
  · simp [hu0]
  · rw [← lintegral_rnDeriv_mul (kappa_absolutelyContinuous_channelMarginalMeasure pU κ f hu0)
      hφ.aemeasurable, ← lintegral_const_mul _ (by fun_prop)]
    exact lintegral_congr fun y ↦ by ring

/-- **Lebesgue (`ℝ≥0∞`) posterior disintegration identity** for bit `i`: for any measurable
nonnegative extended-real function `φ : Bool → 𝒴 → ℝ≥0∞`, the joint expectation over `(U, Y)`
equals the marginal expectation over `Y` weighted by `posteriorBitProb pU κ f i y` and its
complement `unitInterval.symm (posteriorBitProb pU κ f i y)`. -/
theorem lintegral_posteriorBitProb_disintegration (pU : (Fin k → Bool) → ℝ≥0)
    (κ : Kernel 𝒳 𝒴) [IsMarkovKernel κ] (f : (Fin k → Bool) → 𝒳)
    (i : Fin k) (φ : Bool → 𝒴 → ℝ≥0∞) (hφ : ∀ b, Measurable (φ b)) :
    ∑ u : Fin k → Bool, (pU u : ℝ≥0∞) * ∫⁻ y, φ (u i) y ∂(κ (f u)) =
      ∫⁻ y, ((unitInterval.toNNReal (posteriorBitProb pU κ f i y) : ℝ≥0∞) * φ true y +
        (unitInterval.toNNReal (unitInterval.symm (posteriorBitProb pU κ f i y)) : ℝ≥0∞) *
          φ false y) ∂(channelMarginalMeasure pU κ f) := by
  set μY := channelMarginalMeasure pU κ f
  have hpart := Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun u : Fin k → Bool ↦ u i = true)
    (fun u : Fin k → Bool ↦ (pU u : ℝ≥0∞) * ∫⁻ y, φ (u i) y ∂(κ (f u)))
  rw [← hpart, filter_ne_true_eq_filter_false]
  have hsum_branch (b : Bool) :
      ∑ u ∈ Finset.univ.filter (fun u : Fin k → Bool ↦ u i = b),
          (pU u : ℝ≥0∞) * ∫⁻ y, φ (u i) y ∂(κ (f u)) =
        ∫⁻ y, posteriorBitWeight pU κ f i b y * φ b y ∂μY := by
    have hcongr : ∑ u ∈ Finset.univ.filter (fun u : Fin k → Bool ↦ u i = b),
          (pU u : ℝ≥0∞) * ∫⁻ y, φ (u i) y ∂(κ (f u)) =
        ∑ u ∈ Finset.univ.filter (fun u : Fin k → Bool ↦ u i = b),
          ∫⁻ y, ((pU u : ℝ≥0∞) * (κ (f u)).rnDeriv μY y) * φ b y ∂μY := by
      refine Finset.sum_congr rfl fun u hu ↦ ?_
      rw [(Finset.mem_filter.mp hu).2]
      exact mul_lintegral_kappa_eq_lintegral_mul_rnDeriv pU κ f u (hφ b)
    rw [hcongr, ← lintegral_finset_sum' μY _
      (fun u y ↦ ((pU u : ℝ≥0∞) * (κ (f u)).rnDeriv μY y) * φ b y)
      fun u _ ↦ ((Measure.measurable_rnDeriv _ _).const_mul _).mul (hφ b)]
    exact lintegral_congr fun y ↦ by dsimp [posteriorBitWeight, μY]; rw [Finset.sum_mul]
  rw [hsum_branch true, hsum_branch false]
  have htrue_ae : (fun y ↦ posteriorBitWeight pU κ f i true y * φ true y) =ᵐ[μY]
      fun y ↦ (unitInterval.toNNReal (posteriorBitProb pU κ f i y) : ℝ≥0∞) * φ true y := by
    filter_upwards [ae_posteriorBitProb_eq pU κ f i] with y hy
    change _ = posteriorBitWeight pU κ f i true y at hy; rw [hy]
  have hfalse_ae : (fun y ↦ posteriorBitWeight pU κ f i false y * φ false y) =ᵐ[μY]
      fun y ↦ (unitInterval.toNNReal (unitInterval.symm (posteriorBitProb pU κ f i y)) : ℝ≥0∞) *
        φ false y := by
    filter_upwards [ae_symm_posteriorBitProb_eq pU κ f i] with y hy
    change _ = posteriorBitWeight pU κ f i false y at hy; rw [hy]
  rw [lintegral_congr_ae htrue_ae, lintegral_congr_ae hfalse_ae, ← lintegral_add_left]
  exact ((unitInterval.toNNReal_continuous.measurable.comp
    (measurable_posteriorBitProb pU κ f i)).coe_nnreal_ennreal).mul (hφ true)

private lemma mul_integral_kappa_eq_integral_mul_rnDeriv (pU : (Fin k → Bool) → ℝ≥0)
    (κ : Kernel 𝒳 𝒴) [IsMarkovKernel κ] (f : (Fin k → Bool) → 𝒳)
    (u : Fin k → Bool) (ψ : 𝒴 → ℝ) :
    (pU u : ℝ) * ∫ y, ψ y ∂(κ (f u)) =
      ∫ y, ((pU u : ℝ) * ((κ (f u)).rnDeriv (channelMarginalMeasure pU κ f) y).toReal) * ψ y
        ∂(channelMarginalMeasure pU κ f) := by
  rcases eq_or_ne (pU u) 0 with hu0 | hu0
  · simp [hu0]
  · have hac := kappa_absolutelyContinuous_channelMarginalMeasure pU κ f hu0
    rw [← integral_toReal_rnDeriv_mul hac, ← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun y ↦ by ring)

private lemma integrable_unitInterval_mul (μ : Measure 𝒴) [IsFiniteMeasure μ]
    (q : 𝒴 → unitInterval) (hq : Measurable q) (φ : 𝒴 → ℝ) (hφ : Measurable φ)
    (C : ℝ) (hbdd : ∀ y, |φ y| ≤ C) :
    Integrable (fun y ↦ (q y : ℝ) * φ y) μ := by
  refine Integrable.of_bound
    ((continuous_subtype_val.measurable.comp hq).mul hφ).aestronglyMeasurable
    (max C 0) (Filter.Eventually.of_forall fun y ↦ ?_)
  set qy := q y
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg qy.2.1]
  exact (mul_le_mul qy.2.2 ((hbdd y).trans (le_max_left C 0))
    (abs_nonneg _) zero_le_one).trans_eq (one_mul _)

/-- **Bochner (`ℝ`) posterior disintegration identity** for bit `i`: for any bounded measurable
function `ψ : Bool → 𝒴 → ℝ`, the joint expectation over `(U, Y)` equals the marginal expectation
over `Y` weighted by `posteriorBitProb pU κ f i y` and `1 - posteriorBitProb pU κ f i y`. -/
theorem integral_posteriorBitProb_disintegration (pU : (Fin k → Bool) → ℝ≥0)
    (κ : Kernel 𝒳 𝒴) [IsMarkovKernel κ] (f : (Fin k → Bool) → 𝒳)
    (i : Fin k) (ψ : Bool → 𝒴 → ℝ) (hψ_meas : ∀ b, Measurable (ψ b))
    (C : ℝ) (hψ_bdd : ∀ b y, |ψ b y| ≤ C) :
    ∑ u : Fin k → Bool, (pU u : ℝ) * ∫ y, ψ (u i) y ∂(κ (f u)) =
      ∫ y, ((posteriorBitProb pU κ f i y : ℝ) * ψ true y +
        (1 - (posteriorBitProb pU κ f i y : ℝ)) * ψ false y) ∂(channelMarginalMeasure pU κ f) := by
  set μY := channelMarginalMeasure pU κ f
  have hint_branch : ∀ (b : Bool) (u : Fin k → Bool),
      Integrable (fun y ↦
        ((pU u : ℝ) * ((κ (f u)).rnDeriv μY y).toReal) * ψ b y) μY := by
    intro b u
    have hbdd := ((Measure.integrable_toReal_rnDeriv (μ := κ (f u)) (ν := μY)).const_mul
      (pU u : ℝ)).bdd_mul (hψ_meas b).aestronglyMeasurable
      (Filter.Eventually.of_forall fun y ↦ by simpa [Real.norm_eq_abs] using hψ_bdd b y)
    simpa only [mul_comm (ψ b _)] using hbdd
  have hpart := Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun u : Fin k → Bool ↦ u i = true)
    (fun u : Fin k → Bool ↦ (pU u : ℝ) * ∫ y, ψ (u i) y ∂(κ (f u)))
  rw [← hpart, filter_ne_true_eq_filter_false]
  have hsum_branch (b : Bool) :
      ∑ u ∈ Finset.univ.filter (fun u : Fin k → Bool ↦ u i = b),
          (pU u : ℝ) * ∫ y, ψ (u i) y ∂(κ (f u)) =
        ∫ y, (∑ u ∈ Finset.univ.filter (fun u : Fin k → Bool ↦ u i = b),
          (pU u : ℝ) * ((κ (f u)).rnDeriv μY y).toReal) * ψ b y ∂μY := by
    have hcongr : ∑ u ∈ Finset.univ.filter (fun u : Fin k → Bool ↦ u i = b),
          (pU u : ℝ) * ∫ y, ψ (u i) y ∂(κ (f u)) =
        ∑ u ∈ Finset.univ.filter (fun u : Fin k → Bool ↦ u i = b),
          ∫ y, ((pU u : ℝ) * ((κ (f u)).rnDeriv μY y).toReal) * ψ b y ∂μY := by
      refine Finset.sum_congr rfl fun u hu ↦ ?_
      rw [(Finset.mem_filter.mp hu).2]
      exact mul_integral_kappa_eq_integral_mul_rnDeriv pU κ f u (ψ b)
    rw [hcongr, ← integral_finset_sum' μY _
      (fun u y ↦ ((pU u : ℝ) * ((κ (f u)).rnDeriv μY y).toReal) * ψ b y)
      fun u _ ↦ hint_branch b u]
    exact integral_congr_ae (Filter.Eventually.of_forall fun y ↦ by simp [Finset.sum_mul])
  rw [hsum_branch true, hsum_branch false]
  have htrue_ae : (fun y ↦ (∑ u ∈ Finset.univ.filter (fun u : Fin k → Bool ↦ u i = true),
        (pU u : ℝ) * ((κ (f u)).rnDeriv μY y).toReal) * ψ true y) =ᵐ[μY]
      fun y ↦ (posteriorBitProb pU κ f i y : ℝ) * ψ true y := by
    filter_upwards [ae_coe_posteriorBitProb_eq pU κ f i] with y hy; rw [← hy]
  have hfalse_ae : (fun y ↦ (∑ u ∈ Finset.univ.filter (fun u : Fin k → Bool ↦ u i = false),
        (pU u : ℝ) * ((κ (f u)).rnDeriv μY y).toReal) * ψ false y) =ᵐ[μY]
      fun y ↦ (1 - (posteriorBitProb pU κ f i y : ℝ)) * ψ false y := by
    filter_upwards [ae_one_sub_posteriorBitProb_eq pU κ f i] with y hy; rw [← hy]
  have hint_true := integrable_unitInterval_mul μY (posteriorBitProb pU κ f i)
    (measurable_posteriorBitProb pU κ f i) (ψ true) (hψ_meas true) C (hψ_bdd true)
  have hint_false := integrable_unitInterval_mul μY
    (fun y ↦ unitInterval.symm (posteriorBitProb pU κ f i y))
    (unitInterval.continuous_symm.measurable.comp (measurable_posteriorBitProb pU κ f i))
    (ψ false) (hψ_meas false) C (hψ_bdd false)
  simp only [unitInterval.coe_symm_eq] at hint_false
  rw [integral_congr_ae htrue_ae, integral_congr_ae hfalse_ae,
    ← integral_add hint_true hint_false]

private lemma ae_apply_of_singleton_ne_zero {μ : Measure 𝒴}
    {P : 𝒴 → Prop} (hP : ∀ᵐ z ∂μ, P z) {y : 𝒴} (hy : μ {y} ≠ 0) : P y := by
  by_contra hny
  have hle : μ {y} ≤ μ {z | ¬ P z} := measure_mono (Set.singleton_subset_iff.mpr hny)
  rw [ae_iff.mp hP] at hle
  exact hy (le_bot_iff.mp hle)

private lemma mul_rnDeriv_singleton_eq [MeasurableSingletonClass 𝒴] (μ ν : Measure 𝒴)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hμν : μ ≪ ν) (y : 𝒴) :
    ν {y} * μ.rnDeriv ν y = μ {y} := by
  have hset := Measure.setLIntegral_rnDeriv hμν {y}
  simpa only [lintegral_singleton, mul_comm] using hset

/-- Closed-form `ℝ≥0∞` posterior bit probability on an output space with measurable singletons
at any output `y` with nonzero marginal mass `channelMarginalMeasure pU κ f {y} ≠ 0`. -/
theorem posteriorBitProb_eq_div_of_singleton [MeasurableSingletonClass 𝒴]
    (pU : (Fin k → Bool) → ℝ≥0) (κ : Kernel 𝒳 𝒴) [IsMarkovKernel κ]
    (f : (Fin k → Bool) → 𝒳) (i : Fin k) {y : 𝒴}
    (hy : channelMarginalMeasure pU κ f {y} ≠ 0) :
    (unitInterval.toNNReal (posteriorBitProb pU κ f i y) : ℝ≥0∞) =
      (∑ u ∈ Finset.univ.filter (fun u : Fin k → Bool ↦ u i = true),
        (pU u : ℝ≥0∞) * κ (f u) {y}) / channelMarginalMeasure pU κ f {y} := by
  set μY := channelMarginalMeasure pU κ f
  rw [ae_apply_of_singleton_ne_zero (ae_posteriorBitProb_eq pU κ f i) hy]
  refine (ENNReal.eq_div_iff hy (measure_ne_top μY {y})).mpr ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rcases eq_or_ne (pU u) 0 with hu0 | hu0
  · simp [hu0]
  · rw [← mul_assoc, mul_comm (μY {y}) (pU u : ℝ≥0∞), mul_assoc,
      mul_rnDeriv_singleton_eq (κ (f u)) μY
        (kappa_absolutelyContinuous_channelMarginalMeasure pU κ f hu0) y]

/-- Closed-form real posterior bit probability on an output space with measurable singletons
at any output `y` with `channelMarginalMeasure pU κ f {y} ≠ 0`. -/
theorem coe_posteriorBitProb_eq_div_of_singleton [MeasurableSingletonClass 𝒴]
    (pU : (Fin k → Bool) → ℝ≥0) (κ : Kernel 𝒳 𝒴) [IsMarkovKernel κ]
    (f : (Fin k → Bool) → 𝒳) (i : Fin k) {y : 𝒴}
    (hy : channelMarginalMeasure pU κ f {y} ≠ 0) :
    (posteriorBitProb pU κ f i y : ℝ) =
      (∑ u ∈ Finset.univ.filter (fun u : Fin k → Bool ↦ u i = true),
        (pU u : ℝ) * (κ (f u) {y}).toReal) / (channelMarginalMeasure pU κ f {y}).toReal := by
  have h := congrArg ENNReal.toReal (posteriorBitProb_eq_div_of_singleton pU κ f i hy)
  rw [ENNReal.coe_toReal, unitInterval.coe_toNNReal, ENNReal.toReal_div] at h
  rw [h, ENNReal.toReal_sum (fun u _ ↦ ENNReal.mul_ne_top ENNReal.coe_ne_top (measure_ne_top _ _))]
  congr 1
  exact Finset.sum_congr rfl fun u _ ↦ by rw [ENNReal.toReal_mul, ENNReal.coe_toReal]

/-- Closed-form real posterior bit probability under the uniform prior `uniformBitPMF k` on an
output space with measurable singletons, where the `2⁻ᵏ` prior factor cancels. -/
theorem coe_posteriorBitProb_uniformBitPMF_eq_div_of_singleton
    [MeasurableSingletonClass 𝒴] (κ : Kernel 𝒳 𝒴) [IsMarkovKernel κ]
    (f : (Fin k → Bool) → 𝒳) (i : Fin k) {y : 𝒴}
    (hy : channelMarginalMeasure (uniformBitPMF k) κ f {y} ≠ 0) :
    (posteriorBitProb (uniformBitPMF k) κ f i y : ℝ) =
      (∑ u ∈ Finset.univ.filter (fun u : Fin k → Bool ↦ u i = true),
        (κ (f u) {y}).toReal) /
      ∑ u : Fin k → Bool, (κ (f u) {y}).toReal := by
  rw [coe_posteriorBitProb_eq_div_of_singleton (uniformBitPMF k) κ f i hy]
  have hden : (channelMarginalMeasure (uniformBitPMF k) κ f {y}).toReal =
      ((2 : ℝ)⁻¹ ^ k) * ∑ u : Fin k → Bool, (κ (f u) {y}).toReal := by
    rw [channelMarginalMeasure_apply,
      ENNReal.toReal_sum (fun u _ ↦ ENNReal.mul_ne_top ENNReal.coe_ne_top (measure_ne_top _ _)),
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun u _ ↦ by
      rw [ENNReal.toReal_mul, uniformBitPMF_apply, ENNReal.coe_toReal]; simp
  have hnum : (∑ u ∈ Finset.univ.filter (fun u : Fin k → Bool ↦ u i = true),
        (uniformBitPMF k u : ℝ) * (κ (f u) {y}).toReal) =
      ((2 : ℝ)⁻¹ ^ k) *
        ∑ u ∈ Finset.univ.filter (fun u : Fin k → Bool ↦ u i = true), (κ (f u) {y}).toReal := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun u _ ↦ by rw [uniformBitPMF_apply]; simp
  rw [hnum, hden, mul_div_mul_left _ _ (by positivity)]

end ChannelPosterior

/-! ### Cross-entropy decomposition, soft-MAP optimality, and BER–BCE bounds -/

section BCEDecompositionAndBERBounds

variable {k : ℕ} {𝒳 𝒴 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]

/-- Expected base-2 binary cross-entropy of soft decoder `g` on bit `i`. -/
noncomputable def bitCrossEntropy (pU : (Fin k → Bool) → ℝ≥0) (κ : Kernel 𝒳 𝒴)
    (f : (Fin k → Bool) → 𝒳) (g : 𝒴 → Fin k → unitInterval) (i : Fin k) : ℝ≥0∞ :=
  ∑ u : Fin k → Bool, (pU u : ℝ≥0∞) * ∫⁻ y, bitBCELoss (u i) (g y i) ∂(κ (f u))

/-- Definitional unfolding of `bitCrossEntropy`. -/
theorem bitCrossEntropy_def (pU : (Fin k → Bool) → ℝ≥0) (κ : Kernel 𝒳 𝒴)
    (f : (Fin k → Bool) → 𝒳) (g : 𝒴 → Fin k → unitInterval) (i : Fin k) :
    bitCrossEntropy pU κ f g i =
      ∑ u : Fin k → Bool, (pU u : ℝ≥0∞) * ∫⁻ y, bitBCELoss (u i) (g y i) ∂(κ (f u)) := by rfl

/-- Average base-2 binary cross-entropy across all `k` message bits. -/
noncomputable def avgCrossEntropy (pU : (Fin k → Bool) → ℝ≥0) (κ : Kernel 𝒳 𝒴)
    (f : (Fin k → Bool) → 𝒳) (g : 𝒴 → Fin k → unitInterval) : ℝ≥0∞ :=
  ((k : ℝ≥0∞))⁻¹ * ∑ i : Fin k, bitCrossEntropy pU κ f g i

/-- Definitional unfolding of `avgCrossEntropy`. -/
theorem avgCrossEntropy_def (pU : (Fin k → Bool) → ℝ≥0) (κ : Kernel 𝒳 𝒴)
    (f : (Fin k → Bool) → 𝒳) (g : 𝒴 → Fin k → unitInterval) :
    avgCrossEntropy pU κ f g = ((k : ℝ≥0∞))⁻¹ * ∑ i : Fin k, bitCrossEntropy pU κ f g i := by
  rfl

/-- Conditional base-2 entropy `H₂(Uᵢ ∣ Y)` of bit `i` given channel output `Y`. -/
noncomputable def bitCondEntropy (pU : (Fin k → Bool) → ℝ≥0) (κ : Kernel 𝒳 𝒴)
    (f : (Fin k → Bool) → 𝒳) (i : Fin k) : ℝ :=
  ∫ y, binEntropy2 (posteriorBitProb pU κ f i y) ∂(channelMarginalMeasure pU κ f)

/-- Definitional unfolding of `bitCondEntropy`. -/
theorem bitCondEntropy_def (pU : (Fin k → Bool) → ℝ≥0) (κ : Kernel 𝒳 𝒴)
    (f : (Fin k → Bool) → 𝒳) (i : Fin k) :
    bitCondEntropy pU κ f i =
      ∫ y, binEntropy2 (posteriorBitProb pU κ f i y) ∂(channelMarginalMeasure pU κ f) := by rfl

/-- Integrability of `y ↦ binEntropy2 (posteriorBitProb pU κ f i y)` against the marginal
output measure `channelMarginalMeasure pU κ f`. -/
theorem integrable_binEntropy2_posteriorBitProb (pU : (Fin k → Bool) → ℝ≥0)
    (κ : Kernel 𝒳 𝒴) [IsMarkovKernel κ] (f : (Fin k → Bool) → 𝒳) (i : Fin k) :
    Integrable (fun y ↦ binEntropy2 (posteriorBitProb pU κ f i y))
      (channelMarginalMeasure pU κ f) := by
  refine Integrable.of_bound
    (binEntropy2_continuous.measurable.comp
      (continuous_subtype_val.measurable.comp
        (measurable_posteriorBitProb pU κ f i))).aestronglyMeasurable
    1 (Filter.Eventually.of_forall fun y ↦ ?_)
  set hp := posteriorBitProb pU κ f i y
  rw [Real.norm_eq_abs, abs_of_nonneg (binEntropy2_nonneg hp.2.1 hp.2.2)]
  exact binEntropy2_le_one hp

/-- Conditional bit entropy `bitCondEntropy pU κ f i` is nonnegative. -/
theorem bitCondEntropy_nonneg (pU : (Fin k → Bool) → ℝ≥0) (κ : Kernel 𝒳 𝒴)
    (f : (Fin k → Bool) → 𝒳) (i : Fin k) : 0 ≤ bitCondEntropy pU κ f i := by
  rw [bitCondEntropy_def]
  exact integral_nonneg fun y ↦
    binEntropy2_nonneg (posteriorBitProb pU κ f i y).2.1 (posteriorBitProb pU κ f i y).2.2

/-- Conditional bit entropy `bitCondEntropy pU κ f i` is at most `1` when `∑ u, pU u = 1`. -/
theorem bitCondEntropy_le_one (pU : (Fin k → Bool) → ℝ≥0) (κ : Kernel 𝒳 𝒴)
    [IsMarkovKernel κ] (f : (Fin k → Bool) → 𝒳) (hpU : ∑ u : Fin k → Bool, pU u = 1)
    (i : Fin k) : bitCondEntropy pU κ f i ≤ 1 := by
  have : IsProbabilityMeasure (channelMarginalMeasure pU κ f) :=
    isProbabilityMeasure_channelMarginalMeasure pU κ f hpU
  rw [bitCondEntropy_def]
  calc ∫ y, binEntropy2 (posteriorBitProb pU κ f i y) ∂(channelMarginalMeasure pU κ f)
      ≤ ∫ _y, (1 : ℝ) ∂(channelMarginalMeasure pU κ f) :=
        integral_mono (integrable_binEntropy2_posteriorBitProb pU κ f i) (integrable_const 1)
          fun y ↦ binEntropy2_le_one _
    _ = 1 := by simp

/-- Average conditional base-2 bit entropy across all `k` bits. -/
noncomputable def avgCondEntropy (pU : (Fin k → Bool) → ℝ≥0) (κ : Kernel 𝒳 𝒴)
    (f : (Fin k → Bool) → 𝒳) : ℝ := (k : ℝ)⁻¹ * ∑ i : Fin k, bitCondEntropy pU κ f i

/-- Definitional unfolding of `avgCondEntropy`. -/
theorem avgCondEntropy_def (pU : (Fin k → Bool) → ℝ≥0) (κ : Kernel 𝒳 𝒴)
    (f : (Fin k → Bool) → 𝒳) :
    avgCondEntropy pU κ f = (k : ℝ)⁻¹ * ∑ i : Fin k, bitCondEntropy pU κ f i := by rfl

/-- Average conditional bit entropy `avgCondEntropy pU κ f` is nonnegative. -/
theorem avgCondEntropy_nonneg (pU : (Fin k → Bool) → ℝ≥0) (κ : Kernel 𝒳 𝒴)
    (f : (Fin k → Bool) → 𝒳) : 0 ≤ avgCondEntropy pU κ f := by
  rw [avgCondEntropy_def]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg k))
    (Finset.sum_nonneg fun i _ ↦ bitCondEntropy_nonneg pU κ f i)

/-- Average conditional bit entropy `avgCondEntropy pU κ f` is at most `1` when `∑ u, pU u = 1`. -/
theorem avgCondEntropy_le_one (pU : (Fin k → Bool) → ℝ≥0) (κ : Kernel 𝒳 𝒴)
    [IsMarkovKernel κ] (f : (Fin k → Bool) → 𝒳) (hpU : ∑ u : Fin k → Bool, pU u = 1) :
    avgCondEntropy pU κ f ≤ 1 := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp [avgCondEntropy_def]
  · have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
    rw [avgCondEntropy_def, inv_mul_le_iff₀ hk_pos]
    calc ∑ i : Fin k, bitCondEntropy pU κ f i
        ≤ ∑ _i : Fin k, (1 : ℝ) :=
          Finset.sum_le_sum fun i _ ↦ bitCondEntropy_le_one pU κ f hpU i
      _ = (k : ℝ) * 1 := by simp

/-- Canonical soft maximum a posteriori (soft-MAP) bit decoder mapping `y` to the vector of
posterior bit probabilities `i ↦ posteriorBitProb pU κ f i y`. -/
noncomputable def softMAPDecoder (pU : (Fin k → Bool) → ℝ≥0) (κ : Kernel 𝒳 𝒴)
    (f : (Fin k → Bool) → 𝒳) : 𝒴 → Fin k → unitInterval := fun y i ↦ posteriorBitProb pU κ f i y

/-- Definitional unfolding of `softMAPDecoder`. -/
theorem softMAPDecoder_def (pU : (Fin k → Bool) → ℝ≥0) (κ : Kernel 𝒳 𝒴)
    (f : (Fin k → Bool) → 𝒳) :
    softMAPDecoder pU κ f = fun y i ↦ posteriorBitProb pU κ f i y := by rfl

/-- Pointwise evaluation of `softMAPDecoder`. -/
@[simp, grind =]
theorem softMAPDecoder_apply (pU : (Fin k → Bool) → ℝ≥0) (κ : Kernel 𝒳 𝒴)
    (f : (Fin k → Bool) → 𝒳) (y : 𝒴) (i : Fin k) :
    softMAPDecoder pU κ f y i = posteriorBitProb pU κ f i y := by rfl

/-- Measurability of `softMAPDecoder pU κ f`. -/
@[fun_prop]
theorem measurable_softMAPDecoder (pU : (Fin k → Bool) → ℝ≥0) (κ : Kernel 𝒳 𝒴)
    (f : (Fin k → Bool) → 𝒳) : Measurable (softMAPDecoder pU κ f) := by
  rw [softMAPDecoder_def]
  exact Measurable.of_eval fun i ↦ measurable_posteriorBitProb pU κ f i

/-- Expected hard-thresholded bit error rate `P[Uᵢ ≠ 1_{gᵢ(Y) > 1/2}]` of soft decoder `g` on
bit `i`. -/
noncomputable def bitErrorRate (pU : (Fin k → Bool) → ℝ≥0) (κ : Kernel 𝒳 𝒴)
    (f : (Fin k → Bool) → 𝒳) (g : 𝒴 → Fin k → unitInterval) (i : Fin k) : ℝ :=
  ∑ u : Fin k → Bool, (pU u : ℝ) *
    ∫ y, (if decide ((g y i : ℝ) > 1 / 2) = u i then (0 : ℝ) else 1) ∂(κ (f u))

/-- Definitional unfolding of `bitErrorRate`. -/
theorem bitErrorRate_def (pU : (Fin k → Bool) → ℝ≥0) (κ : Kernel 𝒳 𝒴)
    (f : (Fin k → Bool) → 𝒳) (g : 𝒴 → Fin k → unitInterval) (i : Fin k) :
    bitErrorRate pU κ f g i = ∑ u : Fin k → Bool, (pU u : ℝ) *
      ∫ y, (if decide ((g y i : ℝ) > 1 / 2) = u i then (0 : ℝ) else 1) ∂(κ (f u)) := by rfl

/-- Average hard-thresholded bit error rate across all `k` message bits. -/
noncomputable def avgBitErrorRate (pU : (Fin k → Bool) → ℝ≥0) (κ : Kernel 𝒳 𝒴)
    (f : (Fin k → Bool) → 𝒳) (g : 𝒴 → Fin k → unitInterval) : ℝ :=
  (k : ℝ)⁻¹ * ∑ i : Fin k, bitErrorRate pU κ f g i

/-- Definitional unfolding of `avgBitErrorRate`. -/
theorem avgBitErrorRate_def (pU : (Fin k → Bool) → ℝ≥0) (κ : Kernel 𝒳 𝒴)
    (f : (Fin k → Bool) → 𝒳) (g : 𝒴 → Fin k → unitInterval) :
    avgBitErrorRate pU κ f g = (k : ℝ)⁻¹ * ∑ i : Fin k, bitErrorRate pU κ f g i := by rfl

/-- Per-bit error rate of the soft-MAP decoder on bit `i`. -/
noncomputable def mapBitErrorRate (pU : (Fin k → Bool) → ℝ≥0) (κ : Kernel 𝒳 𝒴)
    (f : (Fin k → Bool) → 𝒳) (i : Fin k) : ℝ := bitErrorRate pU κ f (softMAPDecoder pU κ f) i

/-- Definitional unfolding of `mapBitErrorRate`. -/
theorem mapBitErrorRate_def (pU : (Fin k → Bool) → ℝ≥0) (κ : Kernel 𝒳 𝒴)
    (f : (Fin k → Bool) → 𝒳) (i : Fin k) :
    mapBitErrorRate pU κ f i = bitErrorRate pU κ f (softMAPDecoder pU κ f) i := by rfl

/-- Average bit error rate of the soft-MAP decoder across all `k` bits. -/
noncomputable def mapAvgBitErrorRate (pU : (Fin k → Bool) → ℝ≥0) (κ : Kernel 𝒳 𝒴)
    (f : (Fin k → Bool) → 𝒳) : ℝ := avgBitErrorRate pU κ f (softMAPDecoder pU κ f)

/-- Definitional unfolding of `mapAvgBitErrorRate`. -/
theorem mapAvgBitErrorRate_def (pU : (Fin k → Bool) → ℝ≥0) (κ : Kernel 𝒳 𝒴)
    (f : (Fin k → Bool) → 𝒳) :
    mapAvgBitErrorRate pU κ f = avgBitErrorRate pU κ f (softMAPDecoder pU κ f) := by rfl

end BCEDecompositionAndBERBounds

end InformationTheory
