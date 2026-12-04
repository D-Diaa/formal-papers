module

public import PaperLib.Algebra.Group.ForwardDifference

/-!
# Uniform Mid-Tread Quantization and Causal Slope Prediction

This module formalizes uniform $n$-bit mid-tread quantization, discrete forward-difference slope
estimation, causal constant-slope one-step prediction, combined analog-to-digital conversion (ADC)
uncertainty predictors, and continuous-to-discrete sampling-plus-quantization error bounds for
discrete-time sliding mode control.

## Main declarations

* `SlidingMode.quantizationStep`, `SlidingMode.quantizationBound`,
  `SlidingMode.uniformMidTreadQuantize`: uniform $n$-bit mid-tread quantizer step size
  $\mathrm{FSR} / 2^n$, half-LSB error bound $\frac{1}{2} \mathrm{FSR} / 2^n$, and nearest-level
  quantizer.
* `SlidingMode.abs_sub_uniformMidTreadQuantize_le`,
  `SlidingMode.exists_abs_sub_uniformMidTreadQuantize_eq`: tight half-LSB quantization error bound
  and sharpness witness at the midpoint of a quantization cell.
* `SlidingMode.discreteSlope`, `SlidingMode.causalPredictedNext`,
  `SlidingMode.adcUncertaintyPred`: forward-difference slope $\Delta_{[1]} x(i) / T$, causal
  constant-slope one-step extrapolation $x(i+1) + \Delta_{[1]} x(i)$, and combined sampling and
  quantization uncertainty predictor $\Delta_{[1]} x(i) + \frac{1}{2} \mathrm{FSR} / 2^n$.
* `SlidingMode.causalPredictedNext_eq_of_affine`, `SlidingMode.causalPredictedNext_sub_actual`,
  `SlidingMode.exists_causalPredictedNext_ne_actual`: exactness of causal constant-slope prediction
  on affine signals, second-difference prediction error identity, and quadratic sharpness witness.
* `SlidingMode.abs_sub_sample_le_of_hasDerivAt`, `SlidingMode.abs_sub_quantized_sample_le`:
  mean-value sampling error bound and combined zero-order-hold sampling plus uniform quantization
  error bound over a sampling interval $[t_0, t_0 + T]$.
-/

@[expose] public section

namespace SlidingMode

open Filter
open scoped Topology fwdDiff

section UniformQuantizer

/-- The quantization step size (one least significant bit, LSB) of an `n`-bit uniform quantizer
with full-scale range `fsr`: $\mathrm{FSR} / 2^n$. -/
noncomputable def quantizationStep (fsr : ℝ) (n : ℕ) : ℝ :=
  fsr / (2 : ℝ) ^ n

/-- The half-LSB quantization error bound of an `n`-bit uniform quantizer with full-scale range
`fsr`: $\frac{1}{2} (\mathrm{FSR} / 2^n)$. -/
noncomputable def quantizationBound (fsr : ℝ) (n : ℕ) : ℝ :=
  (1 / 2 : ℝ) * (fsr / (2 : ℝ) ^ n)

/-- The uniform `n`-bit mid-tread quantizer with full-scale range `fsr`, rounding `x` to the
nearest integer multiple of `quantizationStep fsr n` (breaking half-step ties towards $+\infty$). -/
noncomputable def uniformMidTreadQuantize (fsr : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  let q := quantizationStep fsr n
  (round (x / q) : ℝ) * q

/-- Definitional unfolding of `SlidingMode.quantizationStep`. -/
theorem quantizationStep_def (fsr : ℝ) (n : ℕ) :
    quantizationStep fsr n = fsr / (2 : ℝ) ^ n := rfl

@[simp, grind =]
theorem quantizationStep_zero (fsr : ℝ) :
    quantizationStep fsr 0 = fsr := by
  simp [quantizationStep]

@[simp, grind =]
theorem quantizationStep_succ (fsr : ℝ) (n : ℕ) :
    quantizationStep fsr (n + 1) = quantizationStep fsr n / 2 := by
  rw [quantizationStep, quantizationStep, pow_succ, div_mul_eq_div_div]

theorem quantizationStep_nonneg {fsr : ℝ} (hfsr : 0 ≤ fsr) (n : ℕ) :
    0 ≤ quantizationStep fsr n := by
  rw [quantizationStep]
  positivity

theorem quantizationStep_pos {fsr : ℝ} (hfsr : 0 < fsr) (n : ℕ) :
    0 < quantizationStep fsr n := by
  rw [quantizationStep]
  positivity

/-- Definitional unfolding of `SlidingMode.quantizationBound`. -/
theorem quantizationBound_def (fsr : ℝ) (n : ℕ) :
    quantizationBound fsr n = (1 / 2 : ℝ) * (fsr / (2 : ℝ) ^ n) := rfl

@[grind =]
theorem quantizationBound_eq_half_step (fsr : ℝ) (n : ℕ) :
    quantizationBound fsr n = (1 / 2 : ℝ) * quantizationStep fsr n := rfl

@[simp, grind =]
theorem quantizationBound_zero (fsr : ℝ) :
    quantizationBound fsr 0 = (1 / 2 : ℝ) * fsr := by
  simp [quantizationBound]

@[simp, grind =]
theorem quantizationBound_succ (fsr : ℝ) (n : ℕ) :
    quantizationBound fsr (n + 1) = quantizationBound fsr n / 2 := by
  rw [quantizationBound_eq_half_step, quantizationStep_succ, quantizationBound_eq_half_step]
  ring

theorem quantizationBound_nonneg {fsr : ℝ} (hfsr : 0 ≤ fsr) (n : ℕ) :
    0 ≤ quantizationBound fsr n := by
  rw [quantizationBound]
  positivity

theorem quantizationBound_pos {fsr : ℝ} (hfsr : 0 < fsr) (n : ℕ) :
    0 < quantizationBound fsr n := by
  rw [quantizationBound]
  positivity

/-- Increasing the bit resolution `n` monotonically decreases the half-LSB quantization bound for
any nonnegative full-scale range `fsr`. -/
theorem quantizationBound_antitone {fsr : ℝ} (hfsr : 0 ≤ fsr) :
    Antitone (quantizationBound fsr) := by
  intro m n hmn
  rw [quantizationBound, quantizationBound]
  have hpow : (2 : ℝ) ^ m ≤ (2 : ℝ) ^ n :=
    pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hmn
  have hdiv : fsr / (2 : ℝ) ^ n ≤ fsr / (2 : ℝ) ^ m :=
    div_le_div_of_nonneg_left hfsr (by positivity) hpow
  linarith

/-- As the bit resolution `n → ∞`, the half-LSB quantization bound converges to `0` for every
full-scale range `fsr`. -/
theorem tendsto_quantizationBound_zero (fsr : ℝ) :
    Tendsto (quantizationBound fsr) atTop (𝓝 0) := by
  have hhalf : Tendsto (fun n : ℕ ↦ ((1 / 2 : ℝ) ^ n)) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hmul : Tendsto (fun n : ℕ ↦ ((1 / 2 : ℝ) * fsr) * (1 / 2 : ℝ) ^ n) atTop (𝓝 0) := by
    simpa only [mul_zero] using hhalf.const_mul ((1 / 2 : ℝ) * fsr)
  refine hmul.congr fun n ↦ ?_
  rw [quantizationBound, one_div_pow]
  ring

/-- Definitional unfolding of `SlidingMode.uniformMidTreadQuantize`. -/
theorem uniformMidTreadQuantize_def (fsr : ℝ) (n : ℕ) (x : ℝ) :
    uniformMidTreadQuantize fsr n x =
      (round (x / quantizationStep fsr n) : ℝ) * quantizationStep fsr n := rfl

@[simp, grind =]
theorem uniformMidTreadQuantize_zero (fsr : ℝ) (n : ℕ) :
    uniformMidTreadQuantize fsr n 0 = 0 := by
  simp [uniformMidTreadQuantize]

/-- For every positive full-scale range `fsr`, bit resolution `n`, and input `x : ℝ`, the uniform
mid-tread quantization error is bounded by the half-LSB bound `quantizationBound fsr n`. -/
theorem abs_sub_uniformMidTreadQuantize_le {fsr : ℝ} (hfsr : 0 < fsr) (n : ℕ) (x : ℝ) :
    |x - uniformMidTreadQuantize fsr n x| ≤ quantizationBound fsr n := by
  set q := quantizationStep fsr n with hq_def
  have hq : 0 < q := quantizationStep_pos hfsr n
  have hsub : x - uniformMidTreadQuantize fsr n x = (x / q - (round (x / q) : ℝ)) * q := by
    rw [uniformMidTreadQuantize_def, ← hq_def]
    field_simp [hq.ne']
  rw [hsub, abs_mul, abs_of_pos hq, quantizationBound_eq_half_step]
  exact mul_le_mul_of_nonneg_right (abs_sub_round (x / q)) hq.le

/-- Sharpness of the half-LSB error bound: for every positive full-scale range `fsr` and bit
resolution `n`, the midpoint `q / 2` attains `|x - uniformMidTreadQuantize fsr n x| =
quantizationBound fsr n`. -/
theorem exists_abs_sub_uniformMidTreadQuantize_eq {fsr : ℝ} (hfsr : 0 < fsr) (n : ℕ) :
    ∃ x : ℝ, |x - uniformMidTreadQuantize fsr n x| = quantizationBound fsr n := by
  set q := quantizationStep fsr n with hq_def
  have hq : 0 < q := quantizationStep_pos hfsr n
  refine ⟨q / 2, ?_⟩
  have hdiv : (q / 2) / q = (2⁻¹ : ℝ) := by
    field_simp [hq.ne']
  rw [uniformMidTreadQuantize_def, ← hq_def, hdiv, round_two_inv, Int.cast_one, one_mul,
    quantizationBound_eq_half_step, ← hq_def]
  have hring : q / 2 - q = -(1 / 2 * q) := by ring
  rw [hring, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 1 / 2 * q)]

end UniformQuantizer

section CausalSlopePrediction

/-- The forward-difference discrete slope `(x (i + 1) - x i) / T` of a sampled signal `x` over
sampling period `T`. -/
noncomputable def discreteSlope (T : ℝ) (x : ℕ → ℝ) (i : ℕ) : ℝ :=
  Δ_[1] x i / T

/-- Causal constant-slope one-step prediction $\hat{x}(i + 2) = x(i + 1) + \Delta_{[1]} x(i)$
using the two preceding samples `x i` and `x (i + 1)` without natural-number subtraction. -/
noncomputable def causalPredictedNext (x : ℕ → ℝ) (i : ℕ) : ℝ :=
  x (i + 1) + Δ_[1] x i

/-- Combined online ADC uncertainty predictor $\Delta_{[1]} x(i) + \frac{1}{2} \mathrm{FSR} / 2^n$,
combining the causal one-step sampling increment with the half-LSB quantization bound. -/
noncomputable def adcUncertaintyPred (fsr : ℝ) (n : ℕ) (x : ℕ → ℝ) (i : ℕ) : ℝ :=
  Δ_[1] x i + quantizationBound fsr n

/-- Definitional unfolding of `SlidingMode.discreteSlope`. -/
theorem discreteSlope_def (T : ℝ) (x : ℕ → ℝ) (i : ℕ) :
    discreteSlope T x i = Δ_[1] x i / T := rfl

/-- Definitional unfolding of `SlidingMode.causalPredictedNext`. -/
theorem causalPredictedNext_def (x : ℕ → ℝ) (i : ℕ) :
    causalPredictedNext x i = x (i + 1) + Δ_[1] x i := rfl

/-- Definitional unfolding of `SlidingMode.adcUncertaintyPred`. -/
theorem adcUncertaintyPred_def (fsr : ℝ) (n : ℕ) (x : ℕ → ℝ) (i : ℕ) :
    adcUncertaintyPred fsr n x i = Δ_[1] x i + quantizationBound fsr n := rfl

@[simp, grind =]
theorem discreteSlope_mul_step {T : ℝ} (hT : T ≠ 0) (x : ℕ → ℝ) (i : ℕ) :
    discreteSlope T x i * T = Δ_[1] x i := by
  rw [discreteSlope, div_mul_cancel₀ _ hT]

/-- For any nonzero sampling period `T`, the causal constant-slope prediction equals
`x (i + 1) + discreteSlope T x i * T`. -/
theorem causalPredictedNext_eq_add_slope_mul {T : ℝ} (hT : T ≠ 0) (x : ℕ → ℝ) (i : ℕ) :
    causalPredictedNext x i = x (i + 1) + discreteSlope T x i * T := by
  rw [causalPredictedNext, discreteSlope_mul_step hT]

/-- Explicit two-point linear extrapolation formula `causalPredictedNext x i = 2 * x (i + 1) - x i`.
-/
theorem causalPredictedNext_eq_two_mul_sub (x : ℕ → ℝ) (i : ℕ) :
    causalPredictedNext x i = 2 * x (i + 1) - x i := by
  rw [causalPredictedNext, fwdDiff_apply]
  ring

/-- Causal constant-slope prediction is exact for every discrete-time affine signal
`k ↦ a + b * k`. -/
theorem causalPredictedNext_eq_of_affine (a b : ℝ) (i : ℕ) :
    causalPredictedNext (fun k ↦ a + b * (k : ℝ)) i = a + b * ((i + 2 : ℕ) : ℝ) := by
  rw [causalPredictedNext_eq_two_mul_sub]
  push_cast
  ring

/-- The one-step prediction error `causalPredictedNext x i - x (i + 2)` equals the negated
second-order forward difference `-Δ_[1] (Δ_[1] x) i`. -/
theorem causalPredictedNext_sub_actual (x : ℕ → ℝ) (i : ℕ) :
    causalPredictedNext x i - x (i + 2) = -Δ_[1] (Δ_[1] x) i := by
  rw [causalPredictedNext_eq_two_mul_sub, fwdDiff_apply, fwdDiff_apply, fwdDiff_apply]
  ring

@[simp]
theorem adcUncertaintyPred_const (fsr : ℝ) (n : ℕ) (c : ℝ) (i : ℕ) :
    adcUncertaintyPred fsr n (fun _ ↦ c) i = quantizationBound fsr n := by
  simp [adcUncertaintyPred, fwdDiff_apply]

/-- For nonnegative full-scale range `fsr`, the combined ADC uncertainty predictor is antitone in
the bit resolution `n`. -/
theorem adcUncertaintyPred_antitone_bits {fsr : ℝ} (hfsr : 0 ≤ fsr) (x : ℕ → ℝ) (i : ℕ) :
    Antitone (fun n ↦ adcUncertaintyPred fsr n x i) := by
  intro m n hmn
  dsimp only
  rw [adcUncertaintyPred_def, adcUncertaintyPred_def]
  exact add_le_add_right (quantizationBound_antitone hfsr hmn) _

/-- For any constant signal, the combined ADC uncertainty predictor converges to `0` as the bit
resolution `n → ∞`. -/
theorem tendsto_adcUncertaintyPred_of_const (fsr c : ℝ) (i : ℕ) :
    Tendsto (fun n ↦ adcUncertaintyPred fsr n (fun _ ↦ c) i) atTop (𝓝 0) := by
  simpa only [adcUncertaintyPred_const] using tendsto_quantizationBound_zero fsr

/-- Sharpness witness for causal constant-slope prediction: the quadratic signal `k ↦ k ^ 2` has
nonzero prediction error at every step `i`. -/
theorem exists_causalPredictedNext_ne_actual :
    ∃ (x : ℕ → ℝ) (i : ℕ), causalPredictedNext x i ≠ x (i + 2) := by
  refine ⟨fun k ↦ (k : ℝ) ^ 2, 0, ?_⟩
  rw [causalPredictedNext_eq_two_mul_sub]
  norm_num

end CausalSlopePrediction

section SamplingQuantizationBound

/-- Mean-value sampling error bound: if `x` has derivative `x'` bounded in absolute value by `M`
on the sampling interval `[t₀, t₀ + T]` (`0 ≤ T`), then `|x t - x t₀| ≤ M * T` for all
`t ∈ [t₀, t₀ + T]`. -/
theorem abs_sub_sample_le_of_hasDerivAt {t₀ T M : ℝ} (hT : 0 ≤ T) {x x' : ℝ → ℝ}
    (hderiv : ∀ τ ∈ Set.Icc t₀ (t₀ + T), HasDerivAt x (x' τ) τ)
    (hbound : ∀ τ ∈ Set.Icc t₀ (t₀ + T), |x' τ| ≤ M)
    {t : ℝ} (ht : t ∈ Set.Icc t₀ (t₀ + T)) :
    |x t - x t₀| ≤ M * T := by
  have hconv : Convex ℝ (Set.Icc t₀ (t₀ + T)) := convex_Icc t₀ (t₀ + T)
  have ht₀ : t₀ ∈ Set.Icc t₀ (t₀ + T) := Set.left_mem_Icc.mpr (by linarith)
  have hM : 0 ≤ M := le_trans (abs_nonneg (x' t₀)) (hbound t₀ ht₀)
  have hmvt : ‖x t - x t₀‖ ≤ M * ‖t - t₀‖ :=
    hconv.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun τ hτ ↦ (hderiv τ hτ).hasDerivWithinAt)
      (fun τ hτ ↦ by simpa only [Real.norm_eq_abs] using hbound τ hτ)
      ht₀ ht
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht.1)] at hmvt
  exact le_trans hmvt (mul_le_mul_of_nonneg_left (by linarith [ht.2]) hM)

/-- Combined zero-order-hold sampling and uniform `n`-bit mid-tread quantization error bound: under
a derivative bound `|x' τ| ≤ M` on `[t₀, t₀ + T]` (`0 ≤ T`) and `0 < fsr`, the deviation between
`x t` and the quantized held sample `uniformMidTreadQuantize fsr n (x t₀)` is at most
`M * T + quantizationBound fsr n`. -/
theorem abs_sub_quantized_sample_le {fsr t₀ T M : ℝ} (hfsr : 0 < fsr) (hT : 0 ≤ T)
    (n : ℕ) {x x' : ℝ → ℝ}
    (hderiv : ∀ τ ∈ Set.Icc t₀ (t₀ + T), HasDerivAt x (x' τ) τ)
    (hbound : ∀ τ ∈ Set.Icc t₀ (t₀ + T), |x' τ| ≤ M)
    {t : ℝ} (ht : t ∈ Set.Icc t₀ (t₀ + T)) :
    |x t - uniformMidTreadQuantize fsr n (x t₀)| ≤ M * T + quantizationBound fsr n := by
  have hsplit :
      x t - uniformMidTreadQuantize fsr n (x t₀) =
        (x t - x t₀) + (x t₀ - uniformMidTreadQuantize fsr n (x t₀)) := by ring
  rw [hsplit]
  exact le_trans (abs_add_le _ _)
    (add_le_add (abs_sub_sample_le_of_hasDerivAt hT hderiv hbound ht)
      (abs_sub_uniformMidTreadQuantize_le hfsr n (x t₀)))

end SamplingQuantizationBound

end SlidingMode
