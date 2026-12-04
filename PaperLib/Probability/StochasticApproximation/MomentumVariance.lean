module

public import PaperLib.Probability.StochasticApproximation.VarianceReduction

/-!
# Exponential Moving Average Momentum Variance Contraction

Exponential moving average (EMA) estimator sequences in real vector spaces and complete real inner
product spaces, conditional orthogonal decomposition of tracking errors, one-step mean-square error
contraction bounds in both unbiased and bounded-bias regimes, finite-horizon telescoping sum
bounds, and nontrivial fair-coin `Bool` variance-reduction and sharpness witnesses:

1. **EMA iteration sequence and basic API**
   (`ProbabilityTheory.emaIter`, `ProbabilityTheory.emaIter_def`, `ProbabilityTheory.emaIter_zero`,
   `ProbabilityTheory.emaIter_succ`, `ProbabilityTheory.emaIter_const`,
   `ProbabilityTheory.emaIter_stronglyMeasurable_of_le`,
   `ProbabilityTheory.emaIter_stronglyAdapted`, `ProbabilityTheory.emaIter_memLp_of_le`,
   `ProbabilityTheory.emaIter_memLp`):
   recursive momentum estimator `z 0 = z₀`, `z (t + 1) ω = (1 - b) • z t ω + b • g (t + 1) ω`,
   together with its defining equations, constant-input invariance, filtration adaptedness, and
   `L^p` closure.
2. **Conditional orthogonal decomposition and one-step contraction bounds**
   (`ProbabilityTheory.emaIter_condExp_norm_sub_sq_ae_eq`,
   `ProbabilityTheory.emaIter_integral_norm_sub_sq_eq`,
   `ProbabilityTheory.emaIter_integral_sq_error_le_of_unbiased`,
   `ProbabilityTheory.emaIter_integral_sq_error_le_of_unbiased_condVar`,
   `ProbabilityTheory.emaIter_integral_sq_error_le_of_integral_bias`,
   `ProbabilityTheory.emaIter_integral_sq_error_le_of_bias`,
   `ProbabilityTheory.emaIter_integral_sq_error_le_of_bias_condVar`):
   exact conditional Pythagorean splitting of `‖target (t + 1) - z (t + 1)‖^2` with respect to
   `ℱ t` and one-step mean-square contraction bounds for `0 < b ≤ 1` in both the unbiased
   (`μ[g (t + 1) | ℱ t] =ᵐ[μ] target (t + 1)`) and biased
   (`‖μ[g (t + 1) | ℱ t] - target (t + 1)‖ ≤ δ`) settings.
3. **Finite-horizon telescoping sum bounds**
   (`ProbabilityTheory.sum_emaIter_integral_sq_error_le_of_unbiased`,
   `ProbabilityTheory.sum_emaIter_integral_sq_error_le_of_unbiased_condVar`,
   `ProbabilityTheory.sum_emaIter_succ_integral_sq_error_le_of_unbiased`,
   `ProbabilityTheory.sum_emaIter_integral_sq_error_le_of_integral_bias`,
   `ProbabilityTheory.sum_emaIter_integral_sq_error_le_of_bias`,
   `ProbabilityTheory.sum_emaIter_integral_sq_error_le_of_bias_condVar`,
   `ProbabilityTheory.sum_emaIter_succ_integral_sq_error_le_of_bias`):
   accumulated `T`-step tracking-error bounds over `t ∈ Finset.range T` (and shifted `t + 1`).
4. **Non-vacuity and sharpness witnesses**
   (`ProbabilityTheory.exists_nontrivial_emaIter_bool`,
   `ProbabilityTheory.not_emaIter_contract_of_one_le_b`,
   `ProbabilityTheory.not_emaIter_step_bound_of_one_lt_b`,
   `ProbabilityTheory.not_emaIter_step_bound_at_zero`):
   fair-coin `Bool` variance-reduction witness with `b = 1 / 2` and sharpness counterexamples at
   `1 ≤ b` (`b = 1` and `b = 2`), `1 < b`, and `b = 0`.

## Main declarations

* `ProbabilityTheory.emaIter`, `ProbabilityTheory.emaIter_def`, `ProbabilityTheory.emaIter_zero`,
  `ProbabilityTheory.emaIter_succ`, `ProbabilityTheory.emaIter_const`,
  `ProbabilityTheory.emaIter_stronglyMeasurable_of_le`,
  `ProbabilityTheory.emaIter_stronglyAdapted`, `ProbabilityTheory.emaIter_memLp_of_le`,
  `ProbabilityTheory.emaIter_memLp`.
* `ProbabilityTheory.emaIter_condExp_norm_sub_sq_ae_eq`,
  `ProbabilityTheory.emaIter_integral_norm_sub_sq_eq`.
* `ProbabilityTheory.emaIter_integral_sq_error_le_of_unbiased`,
  `ProbabilityTheory.emaIter_integral_sq_error_le_of_unbiased_condVar`,
  `ProbabilityTheory.emaIter_integral_sq_error_le_of_integral_bias`,
  `ProbabilityTheory.emaIter_integral_sq_error_le_of_bias`,
  `ProbabilityTheory.emaIter_integral_sq_error_le_of_bias_condVar`.
* `ProbabilityTheory.sum_emaIter_integral_sq_error_le_of_unbiased`,
  `ProbabilityTheory.sum_emaIter_integral_sq_error_le_of_unbiased_condVar`,
  `ProbabilityTheory.sum_emaIter_succ_integral_sq_error_le_of_unbiased`,
  `ProbabilityTheory.sum_emaIter_integral_sq_error_le_of_integral_bias`,
  `ProbabilityTheory.sum_emaIter_integral_sq_error_le_of_bias`,
  `ProbabilityTheory.sum_emaIter_integral_sq_error_le_of_bias_condVar`,
  `ProbabilityTheory.sum_emaIter_succ_integral_sq_error_le_of_bias`.
* `ProbabilityTheory.exists_nontrivial_emaIter_bool`,
  `ProbabilityTheory.not_emaIter_contract_of_one_le_b`,
  `ProbabilityTheory.not_emaIter_step_bound_of_one_lt_b`,
  `ProbabilityTheory.not_emaIter_step_bound_at_zero`.
-/

open Filter Finset MeasureTheory Set Topology
open scoped ENNReal NNReal MeasureTheory ProbabilityTheory InnerProductSpace

namespace ProbabilityTheory

/-! ### Exponential moving average sequence and basic API -/

section EmaIterDefs

variable {Ω E : Type*}

/-- Exponential moving average (EMA) sequence `z` with smoothing weight `b : ℝ` driven by
an input sequence `g : ℕ → Ω → E` from initial state `z₀ : Ω → E`: `z 0 = z₀` and
`z (t + 1) ω = (1 - b) • z t ω + b • g (t + 1) ω`. -/
@[expose] public def emaIter [AddCommMonoid E] [Module ℝ E]
    (b : ℝ) (g : ℕ → Ω → E) (z₀ : Ω → E) : ℕ → Ω → E
  | 0 => z₀
  | t + 1 => fun ω ↦ (1 - b) • emaIter b g z₀ t ω + b • g (t + 1) ω

/-- Definitional pattern-matching characterization of `ProbabilityTheory.emaIter`. -/
public theorem emaIter_def [AddCommMonoid E] [Module ℝ E]
    (b : ℝ) (g : ℕ → Ω → E) (z₀ : Ω → E) (t : ℕ) :
    emaIter b g z₀ t =
      match t with
      | 0 => z₀
      | m + 1 => fun ω ↦ (1 - b) • emaIter b g z₀ m ω + b • g (m + 1) ω := by
  cases t <;> rfl

/-- At step `0`, `ProbabilityTheory.emaIter` equals the initial state `z₀`. -/
@[simp, grind =]
public theorem emaIter_zero [AddCommMonoid E] [Module ℝ E]
    (b : ℝ) (g : ℕ → Ω → E) (z₀ : Ω → E) (ω : Ω) :
    emaIter b g z₀ 0 ω = z₀ ω := rfl

/-- One-step recurrence for `ProbabilityTheory.emaIter`:
`emaIter b g z₀ (t + 1) ω = (1 - b) • emaIter b g z₀ t ω + b • g (t + 1) ω`. -/
@[simp, grind =]
public theorem emaIter_succ [AddCommMonoid E] [Module ℝ E]
    (b : ℝ) (g : ℕ → Ω → E) (z₀ : Ω → E) (t : ℕ) (ω : Ω) :
    emaIter b g z₀ (t + 1) ω = (1 - b) • emaIter b g z₀ t ω + b • g (t + 1) ω := rfl

/-- Constant inputs and initial values are preserved at every step by
`ProbabilityTheory.emaIter`. -/
public theorem emaIter_const [AddCommMonoid E] [Module ℝ E]
    (b : ℝ) (c : E) (t : ℕ) (ω : Ω) :
    emaIter b (fun _ _ ↦ c) (fun _ ↦ c) t ω = c := by
  induction t with
  | zero => simp
  | succ m ih => rw [emaIter_succ, ih, ← add_smul, sub_add_cancel, one_smul]

/-- Strong `ℱ t`-measurability of `ProbabilityTheory.emaIter b g z₀ t` for `t ≤ T` when `z₀` is
strongly `ℱ 0`-measurable and each `g (k + 1)` (`k < T`) is strongly `ℱ (k + 1)`-measurable. -/
public theorem emaIter_stronglyMeasurable_of_le {mΩ : MeasurableSpace Ω}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {ℱ : Filtration ℕ mΩ} (b : ℝ) {g : ℕ → Ω → E} {z₀ : Ω → E} {T t : ℕ}
    (ht : t ≤ T) (hz₀ : StronglyMeasurable[ℱ 0] z₀)
    (hg : ∀ k < T, StronglyMeasurable[ℱ (k + 1)] (g (k + 1))) :
    StronglyMeasurable[ℱ t] (emaIter b g z₀ t) := by
  induction t with
  | zero => simpa only [emaIter_def] using hz₀
  | succ m ih =>
    rw [emaIter_def]
    exact (((ih (Nat.le_of_succ_le ht)).mono (ℱ.mono (Nat.le_succ m))).const_smul (1 - b)).add
      ((hg m ht).const_smul b)

/-- Strong adaptedness of `ProbabilityTheory.emaIter b g z₀` with respect to a filtration `ℱ`
when `z₀` is strongly `ℱ 0`-measurable and each `g (t + 1)` is strongly `ℱ (t + 1)`-measurable. -/
public theorem emaIter_stronglyAdapted {mΩ : MeasurableSpace Ω}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {ℱ : Filtration ℕ mΩ} (b : ℝ) {g : ℕ → Ω → E} {z₀ : Ω → E}
    (hz₀ : StronglyMeasurable[ℱ 0] z₀)
    (hg : ∀ t, StronglyMeasurable[ℱ (t + 1)] (g (t + 1))) :
    StronglyAdapted ℱ (emaIter b g z₀) :=
  fun _ ↦ emaIter_stronglyMeasurable_of_le b le_rfl hz₀ fun k _ ↦ hg k

/-- `L^p(μ; E)` membership of `ProbabilityTheory.emaIter b g z₀ t` for `t ≤ T` when `z₀` and
each `g (k + 1)` (`k < T`) belong to `L^p(μ; E)`. -/
public theorem emaIter_memLp_of_le {mΩ : MeasurableSpace Ω}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure Ω} {p : ℝ≥0∞} (b : ℝ) {g : ℕ → Ω → E} {z₀ : Ω → E} {T t : ℕ}
    (ht : t ≤ T) (hz₀ : MemLp z₀ p μ) (hg : ∀ k < T, MemLp (g (k + 1)) p μ) :
    MemLp (emaIter b g z₀ t) p μ := by
  induction t with
  | zero => simpa only [emaIter_def] using hz₀
  | succ m ih =>
    rw [emaIter_def]
    exact ((ih (Nat.le_of_succ_le ht)).const_smul' (1 - b)).add ((hg m ht).const_smul' b)

/-- `L^p(μ; E)` membership of `ProbabilityTheory.emaIter b g z₀ t` for every `t : ℕ` when `z₀`
and every `g (t + 1)` belong to `L^p(μ; E)`. -/
public theorem emaIter_memLp {mΩ : MeasurableSpace Ω}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure Ω} {p : ℝ≥0∞} (b : ℝ) {g : ℕ → Ω → E} {z₀ : Ω → E}
    (hz₀ : MemLp z₀ p μ) (hg : ∀ t, MemLp (g (t + 1)) p μ) (t : ℕ) :
    MemLp (emaIter b g z₀ t) p μ :=
  emaIter_memLp_of_le b le_rfl hz₀ fun k _ ↦ hg k

end EmaIterDefs

/-! ### Algebraic Young bounds and conditional orthogonal decomposition -/

section EmaAlgebraHelpers

private lemma norm_add_sq_le_young {E : Type*} [SeminormedAddCommGroup E]
    (u v : E) {c : ℝ} (hc : 0 < c) :
    ‖u + v‖ ^ 2 ≤ (1 + c) * ‖u‖ ^ 2 + (1 + 1 / c) * ‖v‖ ^ 2 := by
  have h1 : ‖u + v‖ ≤ ‖u‖ + ‖v‖ := norm_add_le u v
  have h2 : ‖u + v‖ ^ 2 ≤ (‖u‖ + ‖v‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  have hsq : 0 ≤ (c * ‖u‖ - ‖v‖) ^ 2 / c := div_nonneg (sq_nonneg _) hc.le
  have hid : (1 + c) * ‖u‖ ^ 2 + (1 + 1 / c) * ‖v‖ ^ 2 - (‖u‖ + ‖v‖) ^ 2 =
      (c * ‖u‖ - ‖v‖) ^ 2 / c := by
    field_simp [hc.ne']
    ring
  linarith

private lemma ema_unbiased_drift_sq_le {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (A B : E) {b : ℝ} (hb₀ : 0 < b) (hb₁ : b ≤ 1) :
    ‖(1 - b) • (A + B)‖ ^ 2 ≤ (1 - b) * ‖A‖ ^ 2 + (1 / b) * ‖B‖ ^ 2 := by
  have h1b_nn : 0 ≤ 1 - b := sub_nonneg.mpr hb₁
  have hsmul : ‖(1 - b) • (A + B)‖ ^ 2 = (1 - b) ^ 2 * ‖A + B‖ ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg h1b_nn, mul_pow]
  have hyoung := norm_add_sq_le_young A B hb₀
  have hA : (1 - b) ^ 2 * (1 + b) ≤ 1 - b := by
    have hdiff : (1 - b) - (1 - b) ^ 2 * (1 + b) = (1 - b) * b ^ 2 := by ring
    have : 0 ≤ (1 - b) * b ^ 2 := mul_nonneg h1b_nn (sq_nonneg b)
    linarith
  have hB : (1 - b) ^ 2 * (1 + 1 / b) ≤ 1 / b := by
    have hdiff : 1 - (1 - b) ^ 2 * (b + 1) = b * (1 + b * (1 - b)) := by ring
    have hnum : (1 - b) ^ 2 * (b + 1) ≤ 1 := by
      have : 0 ≤ b * (1 + b * (1 - b)) := mul_nonneg hb₀.le (by nlinarith)
      linarith
    have hdiv : ((1 - b) ^ 2 * (b + 1)) / b ≤ 1 / b :=
      div_le_div_of_nonneg_right hnum hb₀.le
    refine le_trans (le_of_eq ?_) hdiv
    field_simp [hb₀.ne']
  calc ‖(1 - b) • (A + B)‖ ^ 2
      = (1 - b) ^ 2 * ‖A + B‖ ^ 2 := hsmul
    _ ≤ (1 - b) ^ 2 * ((1 + b) * ‖A‖ ^ 2 + (1 + 1 / b) * ‖B‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hyoung (sq_nonneg _)
    _ = ((1 - b) ^ 2 * (1 + b)) * ‖A‖ ^ 2 + ((1 - b) ^ 2 * (1 + 1 / b)) * ‖B‖ ^ 2 := by ring
    _ ≤ (1 - b) * ‖A‖ ^ 2 + (1 / b) * ‖B‖ ^ 2 :=
        add_le_add (mul_le_mul_of_nonneg_right hA (sq_nonneg _))
          (mul_le_mul_of_nonneg_right hB (sq_nonneg _))

private lemma ema_biased_drift_sq_le {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (A B C : E) {b : ℝ} (hb₀ : 0 < b) (hb₁ : b ≤ 1) :
    ‖(1 - b) • (A + B) + b • C‖ ^ 2 ≤
      (1 - b / 2) * ‖A‖ ^ 2 + (9 / (2 * b)) * ‖B‖ ^ 2 + 3 * b * ‖C‖ ^ 2 := by
  have hb2 : 0 < b / 2 := by linarith
  have h1b_nn : 0 ≤ 1 - b := sub_nonneg.mpr hb₁
  have houter := norm_add_sq_le_young ((1 - b) • (A + B)) (b • C) hb2
  have hinner := norm_add_sq_le_young A B hb2
  have hAB_smul : ‖(1 - b) • (A + B)‖ ^ 2 = (1 - b) ^ 2 * ‖A + B‖ ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg h1b_nn, mul_pow]
  have hC_smul : ‖b • C‖ ^ 2 = b ^ 2 * ‖C‖ ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg hb₀.le, mul_pow]
  have hA : (1 + b / 2) * (1 - b) ^ 2 * (1 + b / 2) ≤ 1 - b / 2 := by
    let x : ℝ := (1 + b / 2) * (1 - b)
    have hx_nn : 0 ≤ x := mul_nonneg (by linarith) h1b_nn
    have hx_le : x ≤ 1 - b / 2 := by
      have : x = 1 - b / 2 - b ^ 2 / 2 := by dsimp [x]; ring
      linarith [sq_nonneg b]
    have hx_le_one : x ≤ 1 := by linarith
    have hx_sq : x ^ 2 ≤ x := by nlinarith
    calc (1 + b / 2) * (1 - b) ^ 2 * (1 + b / 2)
        = x ^ 2 := by dsimp [x]; ring
      _ ≤ x := hx_sq
      _ ≤ 1 - b / 2 := hx_le
  have hB : (1 + b / 2) * (1 - b) ^ 2 * (1 + 1 / (b / 2)) ≤ 9 / (2 * b) := by
    have h1 : 1 + b / 2 ≤ 3 / 2 := by linarith
    have h2 : (1 - b) ^ 2 ≤ 1 := by nlinarith
    have h3 : 1 + 1 / (b / 2) ≤ 3 / b := by
      have h1le : 1 ≤ 1 / b := (one_le_div hb₀).mpr hb₁
      have hrew : 1 + 1 / (b / 2) = 1 + 2 / b := by field_simp [hb₀.ne']
      linarith [show 2 / b + 1 / b = 3 / b by ring]
    have h12 : (1 + b / 2) * (1 - b) ^ 2 ≤ 3 / 2 := by
      calc (1 + b / 2) * (1 - b) ^ 2 ≤ (3 / 2) * 1 :=
            mul_le_mul h1 h2 (sq_nonneg _) (by norm_num)
        _ = 3 / 2 := by ring
    calc (1 + b / 2) * (1 - b) ^ 2 * (1 + 1 / (b / 2))
        ≤ (3 / 2) * (3 / b) :=
          mul_le_mul h12 h3 (by positivity) (by norm_num)
      _ = 9 / (2 * b) := by ring
  have hC : (1 + 1 / (b / 2)) * b ^ 2 ≤ 3 * b := by
    have hrew : (1 + 1 / (b / 2)) * b ^ 2 = b ^ 2 + 2 * b := by field_simp [hb₀.ne']
    rw [hrew]
    nlinarith
  have hterm1 : (1 + b / 2) * ‖(1 - b) • (A + B)‖ ^ 2 ≤
      ((1 + b / 2) * (1 - b) ^ 2 * (1 + b / 2)) * ‖A‖ ^ 2 +
        ((1 + b / 2) * (1 - b) ^ 2 * (1 + 1 / (b / 2))) * ‖B‖ ^ 2 := by
    rw [hAB_smul]
    calc (1 + b / 2) * ((1 - b) ^ 2 * ‖A + B‖ ^ 2)
        = ((1 + b / 2) * (1 - b) ^ 2) * ‖A + B‖ ^ 2 := by ring
      _ ≤ ((1 + b / 2) * (1 - b) ^ 2) * ((1 + b / 2) * ‖A‖ ^ 2 + (1 + 1 / (b / 2)) * ‖B‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hinner (by positivity)
      _ = ((1 + b / 2) * (1 - b) ^ 2 * (1 + b / 2)) * ‖A‖ ^ 2 +
            ((1 + b / 2) * (1 - b) ^ 2 * (1 + 1 / (b / 2))) * ‖B‖ ^ 2 := by ring
  calc ‖(1 - b) • (A + B) + b • C‖ ^ 2
      ≤ (1 + b / 2) * ‖(1 - b) • (A + B)‖ ^ 2 + (1 + 1 / (b / 2)) * ‖b • C‖ ^ 2 := houter
    _ ≤ (((1 + b / 2) * (1 - b) ^ 2 * (1 + b / 2)) * ‖A‖ ^ 2 +
          ((1 + b / 2) * (1 - b) ^ 2 * (1 + 1 / (b / 2))) * ‖B‖ ^ 2) +
          ((1 + 1 / (b / 2)) * b ^ 2) * ‖C‖ ^ 2 := by
        rw [hC_smul]
        linarith
    _ ≤ (1 - b / 2) * ‖A‖ ^ 2 + (9 / (2 * b)) * ‖B‖ ^ 2 + 3 * b * ‖C‖ ^ 2 := by
        have hA' := mul_le_mul_of_nonneg_right hA (sq_nonneg ‖A‖)
        have hB' := mul_le_mul_of_nonneg_right hB (sq_nonneg ‖B‖)
        have hC' := mul_le_mul_of_nonneg_right hC (sq_nonneg ‖C‖)
        linarith

end EmaAlgebraHelpers

section EmaOrthogonalSplit

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {μ : Measure Ω} [IsFiniteMeasure μ] {ℱ : Filtration ℕ mΩ}

/-- **Conditional orthogonal decomposition for EMA tracking error:** at step `t`, if
`emaIter b g z₀ t` and `target (t + 1)` are strongly `ℱ t`-measurable and in `L^2(μ; E)`, and
`g (t + 1) ∈ L^2(μ; E)`, then the conditional squared tracking error decomposes orthogonally into
the `ℱ t`-measurable mean-drift term and `b ^ 2` times the conditional estimator variance. -/
public theorem emaIter_condExp_norm_sub_sq_ae_eq
    (b : ℝ) {g : ℕ → Ω → E} {z₀ : Ω → E} {target : ℕ → Ω → E} {t : ℕ}
    (hz_meas : StronglyMeasurable[ℱ t] (emaIter b g z₀ t))
    (htarget_meas : StronglyMeasurable[ℱ t] (target (t + 1)))
    (hz_L2 : MemLp (emaIter b g z₀ t) 2 μ)
    (htarget_L2 : MemLp (target (t + 1)) 2 μ)
    (hg_L2 : MemLp (g (t + 1)) 2 μ) :
    μ[fun ω ↦ ‖target (t + 1) ω - emaIter b g z₀ (t + 1) ω‖ ^ 2 | ℱ t] =ᵐ[μ]
      fun ω ↦ ‖(1 - b) • (target (t + 1) ω - emaIter b g z₀ t ω) +
          b • (target (t + 1) ω - μ[g (t + 1) | ℱ t] ω)‖ ^ 2 +
        b ^ 2 * μ[fun ω' ↦ ‖g (t + 1) ω' - μ[g (t + 1) | ℱ t] ω'‖ ^ 2 | ℱ t] ω := by
  let gbar : Ω → E := μ[g (t + 1) | ℱ t]
  let X : Ω → E := fun ω ↦
    (1 - b) • (target (t + 1) ω - emaIter b g z₀ t ω) + b • (target (t + 1) ω - gbar ω)
  let Y : Ω → E := fun ω ↦ b • (gbar ω - g (t + 1) ω)
  let Z : Ω → E := fun ω ↦ target (t + 1) ω - emaIter b g z₀ (t + 1) ω
  have hgbar_meas : StronglyMeasurable[ℱ t] gbar := stronglyMeasurable_condExp
  have hgbar_L2 : MemLp gbar 2 μ := hg_L2.condExp one_le_two
  have hX_meas : StronglyMeasurable[ℱ t] X :=
    ((htarget_meas.sub hz_meas).const_smul (1 - b)).add
      ((htarget_meas.sub hgbar_meas).const_smul b)
  have hX_L2 : MemLp X 2 μ :=
    ((htarget_L2.sub hz_L2).const_smul (1 - b)).add ((htarget_L2.sub hgbar_L2).const_smul b)
  have hY_L2 : MemLp Y 2 μ := (hgbar_L2.sub hg_L2).const_smul b
  have hY_zero : μ[Y | ℱ t] =ᵐ[μ] 0 := by
    have hsub_zero : μ[gbar - g (t + 1) | ℱ t] =ᵐ[μ] 0 := by
      have h1 := condExp_sub (integrable_condExp (f := g (t + 1)) (m := ℱ t))
        (hg_L2.integrable one_le_two) (ℱ t)
      have h2 : μ[gbar | ℱ t] = gbar :=
        condExp_of_stronglyMeasurable (ℱ.le t) hgbar_meas integrable_condExp
      filter_upwards [h1] with ω hω
      rw [Pi.zero_apply, hω, Pi.sub_apply, h2, sub_self]
    have hY_fn : Y = b • (gbar - g (t + 1)) := rfl
    rw [hY_fn]
    filter_upwards [condExp_smul b (gbar - g (t + 1)) (ℱ t), hsub_zero] with ω hsm h0
    rw [Pi.zero_apply, hsm, Pi.smul_apply, h0, Pi.zero_apply, smul_zero]
  have hZ : Z =ᵐ[μ] X + Y := by
    refine ae_of_all _ fun ω ↦ ?_
    simp only [Z, X, Y, Pi.add_apply, emaIter_succ, smul_sub]
    have hsum : (1 - b) • target (t + 1) ω + b • target (t + 1) ω = target (t + 1) ω := by
      rw [← add_smul, sub_add_cancel, one_smul]
    calc target (t + 1) ω - ((1 - b) • emaIter b g z₀ t ω + b • g (t + 1) ω)
        = ((1 - b) • target (t + 1) ω + b • target (t + 1) ω) -
            ((1 - b) • emaIter b g z₀ t ω + b • g (t + 1) ω) := by rw [hsum]
      _ = ((1 - b) • target (t + 1) ω - (1 - b) • emaIter b g z₀ t ω +
            (b • target (t + 1) ω - b • gbar ω)) + (b • gbar ω - b • g (t + 1) ω) := by abel
  have hcond := condExp_norm_add_sq_ae_eq_of_condExp_zero hX_meas hX_L2 hY_L2 hY_zero hZ
  have hY_sq : (fun ω ↦ ‖Y ω‖ ^ 2) = b ^ 2 • fun ω ↦ ‖g (t + 1) ω - gbar ω‖ ^ 2 := by
    ext ω
    simp only [Y, Pi.smul_apply, smul_eq_mul, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      norm_sub_rev]
  have hcond_Y : μ[(fun ω ↦ ‖Y ω‖ ^ 2) | ℱ t] =ᵐ[μ]
      fun ω ↦ b ^ 2 * μ[fun ω' ↦ ‖g (t + 1) ω' - gbar ω'‖ ^ 2 | ℱ t] ω := by
    rw [hY_sq]
    filter_upwards [condExp_smul (b ^ 2) (fun ω ↦ ‖g (t + 1) ω - gbar ω‖ ^ 2) (ℱ t)] with ω hω
    simpa only [Pi.smul_apply, smul_eq_mul] using hω
  filter_upwards [hcond, hcond_Y] with ω hc hy
  simp only [Z, X, gbar, Pi.add_apply] at hc
  rw [hc, hy]

/-- **Unconditional orthogonal decomposition for EMA tracking error:** integrating
`ProbabilityTheory.emaIter_condExp_norm_sub_sq_ae_eq` yields an exact second-moment identity. -/
public theorem emaIter_integral_norm_sub_sq_eq
    (b : ℝ) {g : ℕ → Ω → E} {z₀ : Ω → E} {target : ℕ → Ω → E} {t : ℕ}
    (hz_meas : StronglyMeasurable[ℱ t] (emaIter b g z₀ t))
    (htarget_meas : StronglyMeasurable[ℱ t] (target (t + 1)))
    (hz_L2 : MemLp (emaIter b g z₀ t) 2 μ)
    (htarget_L2 : MemLp (target (t + 1)) 2 μ)
    (hg_L2 : MemLp (g (t + 1)) 2 μ) :
    ∫ ω, ‖target (t + 1) ω - emaIter b g z₀ (t + 1) ω‖ ^ 2 ∂μ =
      ∫ ω, ‖(1 - b) • (target (t + 1) ω - emaIter b g z₀ t ω) +
          b • (target (t + 1) ω - μ[g (t + 1) | ℱ t] ω)‖ ^ 2 ∂μ +
        b ^ 2 * ∫ ω, ‖g (t + 1) ω - μ[g (t + 1) | ℱ t] ω‖ ^ 2 ∂μ := by
  let gbar : Ω → E := μ[g (t + 1) | ℱ t]
  let X : Ω → E := fun ω ↦
    (1 - b) • (target (t + 1) ω - emaIter b g z₀ t ω) + b • (target (t + 1) ω - gbar ω)
  have hgbar_L2 : MemLp gbar 2 μ := hg_L2.condExp one_le_two
  have hX_sq : Integrable (fun ω ↦ ‖X ω‖ ^ 2) μ :=
    (((htarget_L2.sub hz_L2).const_smul (1 - b)).add
      ((htarget_L2.sub hgbar_L2).const_smul b)).integrable_norm_pow (by norm_num)
  have hcond_eq := emaIter_condExp_norm_sub_sq_ae_eq b hz_meas htarget_meas hz_L2 htarget_L2 hg_L2
  have hLHS : ∫ ω, ‖target (t + 1) ω - emaIter b g z₀ (t + 1) ω‖ ^ 2 ∂μ =
      ∫ ω, μ[fun ω' ↦ ‖target (t + 1) ω' - emaIter b g z₀ (t + 1) ω'‖ ^ 2 | ℱ t] ω ∂μ :=
    (integral_condExp (ℱ.le t)).symm
  have hvar_cond :
      ∫ ω, μ[fun ω' ↦ ‖g (t + 1) ω' - gbar ω'‖ ^ 2 | ℱ t] ω ∂μ =
        ∫ ω, ‖g (t + 1) ω - gbar ω‖ ^ 2 ∂μ :=
    integral_condExp (ℱ.le t)
  rw [hLHS, integral_congr_ae hcond_eq,
    integral_add (f := fun ω ↦ ‖X ω‖ ^ 2) hX_sq (integrable_condExp.const_mul (b ^ 2)),
    integral_const_mul, hvar_cond]

end EmaOrthogonalSplit

/-! ### One-step EMA estimation error contraction (unbiased and biased forms) -/

section EmaOneStepContraction

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {μ : Measure Ω} {ℱ : Filtration ℕ mΩ}

private lemma integral_sq_sub_condExp_le_of_condExp_le [IsProbabilityMeasure μ]
    {f : Ω → E} {t : ℕ} {σ : ℝ} (hf_L2 : MemLp f 2 μ)
    (hvar : μ[fun ω ↦ ‖f ω - μ[f | ℱ t] ω‖ ^ 2 | ℱ t] ≤ᵐ[μ] fun _ ↦ σ ^ 2) :
    ∫ ω, ‖f ω - μ[f | ℱ t] ω‖ ^ 2 ∂μ ≤ σ ^ 2 := by
  have hdiff_sq : Integrable (fun ω ↦ ‖f ω - μ[f | ℱ t] ω‖ ^ 2) μ :=
    (hf_L2.sub (hf_L2.condExp one_le_two)).integrable_norm_pow (by norm_num)
  have hint := integral_mono_ae integrable_condExp (integrable_const (σ ^ 2)) hvar
  rw [integral_condExp (ℱ.le t), integral_const, probReal_univ, one_smul] at hint
  exact hint

/-- **One-step EMA estimation error contraction (unbiased estimator):** for `0 < b ≤ 1`, if
`emaIter b g z₀ t` and `target (t + 1)` are strongly `ℱ t`-measurable, `emaIter b g z₀ t`,
`target t`, `target (t + 1)`, and `g (t + 1)` belong to `L^2(μ; E)`, `μ[g (t + 1) | ℱ t] =ᵐ[μ]
target (t + 1)`, and `∫ ω, ‖g (t + 1) ω - μ[g (t + 1) | ℱ t] ω‖ ^ 2 ∂μ ≤ σ ^ 2`, then
`∫ ω, ‖target (t + 1) ω - z (t + 1) ω‖ ^ 2 ∂μ ≤ (1 - b) * ∫ ω, ‖target t ω - z t ω‖ ^ 2 ∂μ +
(1 / b) * ∫ ω, ‖target (t + 1) ω - target t ω‖ ^ 2 ∂μ + b ^ 2 * σ ^ 2`. -/
public theorem emaIter_integral_sq_error_le_of_unbiased [IsFiniteMeasure μ]
    {b σ : ℝ} (hb₀ : 0 < b) (hb₁ : b ≤ 1)
    {g : ℕ → Ω → E} {z₀ : Ω → E} {target : ℕ → Ω → E} {t : ℕ}
    (hz_meas : StronglyMeasurable[ℱ t] (emaIter b g z₀ t))
    (htarget_meas : StronglyMeasurable[ℱ t] (target (t + 1)))
    (hz_L2 : MemLp (emaIter b g z₀ t) 2 μ)
    (htarget_L2 : MemLp (target t) 2 μ)
    (htarget_succ_L2 : MemLp (target (t + 1)) 2 μ)
    (hg_L2 : MemLp (g (t + 1)) 2 μ)
    (hunbiased : μ[g (t + 1) | ℱ t] =ᵐ[μ] target (t + 1))
    (hvar : ∫ ω, ‖g (t + 1) ω - μ[g (t + 1) | ℱ t] ω‖ ^ 2 ∂μ ≤ σ ^ 2) :
    ∫ ω, ‖target (t + 1) ω - emaIter b g z₀ (t + 1) ω‖ ^ 2 ∂μ ≤
      (1 - b) * ∫ ω, ‖target t ω - emaIter b g z₀ t ω‖ ^ 2 ∂μ +
        (1 / b) * ∫ ω, ‖target (t + 1) ω - target t ω‖ ^ 2 ∂μ + b ^ 2 * σ ^ 2 := by
  have heq := emaIter_integral_norm_sub_sq_eq b hz_meas htarget_meas hz_L2 htarget_succ_L2 hg_L2
  have hA_sq : Integrable (fun ω ↦ ‖target t ω - emaIter b g z₀ t ω‖ ^ 2) μ :=
    (htarget_L2.sub hz_L2).integrable_norm_pow (by norm_num)
  have hB_sq : Integrable (fun ω ↦ ‖target (t + 1) ω - target t ω‖ ^ 2) μ :=
    (htarget_succ_L2.sub htarget_L2).integrable_norm_pow (by norm_num)
  have hdrift_ae :
      (fun ω ↦ ‖(1 - b) • (target (t + 1) ω - emaIter b g z₀ t ω) +
          b • (target (t + 1) ω - μ[g (t + 1) | ℱ t] ω)‖ ^ 2) ≤ᵐ[μ]
        fun ω ↦ (1 - b) * ‖target t ω - emaIter b g z₀ t ω‖ ^ 2 +
          (1 / b) * ‖target (t + 1) ω - target t ω‖ ^ 2 := by
    filter_upwards [hunbiased] with ω hω
    rw [hω, sub_self, smul_zero, add_zero]
    have hsplit : target (t + 1) ω - emaIter b g z₀ t ω =
        (target t ω - emaIter b g z₀ t ω) + (target (t + 1) ω - target t ω) := by abel
    rw [hsplit]
    exact ema_unbiased_drift_sq_le _ _ hb₀ hb₁
  have hdrift_int : Integrable (fun ω ↦
      ‖(1 - b) • (target (t + 1) ω - emaIter b g z₀ t ω) +
        b • (target (t + 1) ω - μ[g (t + 1) | ℱ t] ω)‖ ^ 2) μ :=
    (((htarget_succ_L2.sub hz_L2).const_smul (1 - b)).add
      ((htarget_succ_L2.sub (hg_L2.condExp one_le_two)).const_smul b)).integrable_norm_pow
      (by norm_num)
  have hdrift := integral_mono_ae hdrift_int
    ((hA_sq.const_mul (1 - b)).add (hB_sq.const_mul (1 / b))) hdrift_ae
  simp only [Pi.add_apply] at hdrift
  rw [integral_add (f := fun ω ↦ (1 - b) * ‖target t ω - emaIter b g z₀ t ω‖ ^ 2)
      (hA_sq.const_mul (1 - b)) (hB_sq.const_mul (1 / b)),
    integral_const_mul, integral_const_mul] at hdrift
  have hvar_mul : b ^ 2 * ∫ ω, ‖g (t + 1) ω - μ[g (t + 1) | ℱ t] ω‖ ^ 2 ∂μ ≤ b ^ 2 * σ ^ 2 :=
    mul_le_mul_of_nonneg_left hvar (sq_nonneg b)
  linarith

/-- **One-step EMA estimation error contraction (unbiased estimator, conditional variance):**
specialization of `ProbabilityTheory.emaIter_integral_sq_error_le_of_unbiased` on a probability
measure under an `ℱ t`-conditional variance bound `μ[‖g (t + 1) - μ[g (t + 1) | ℱ t]‖^2 | ℱ t]
≤ᵐ[μ] σ ^ 2`. -/
public theorem emaIter_integral_sq_error_le_of_unbiased_condVar [IsProbabilityMeasure μ]
    {b σ : ℝ} (hb₀ : 0 < b) (hb₁ : b ≤ 1)
    {g : ℕ → Ω → E} {z₀ : Ω → E} {target : ℕ → Ω → E} {t : ℕ}
    (hz_meas : StronglyMeasurable[ℱ t] (emaIter b g z₀ t))
    (htarget_meas : StronglyMeasurable[ℱ t] (target (t + 1)))
    (hz_L2 : MemLp (emaIter b g z₀ t) 2 μ)
    (htarget_L2 : MemLp (target t) 2 μ)
    (htarget_succ_L2 : MemLp (target (t + 1)) 2 μ)
    (hg_L2 : MemLp (g (t + 1)) 2 μ)
    (hunbiased : μ[g (t + 1) | ℱ t] =ᵐ[μ] target (t + 1))
    (hvar : μ[fun ω ↦ ‖g (t + 1) ω - μ[g (t + 1) | ℱ t] ω‖ ^ 2 | ℱ t] ≤ᵐ[μ] fun _ ↦ σ ^ 2) :
    ∫ ω, ‖target (t + 1) ω - emaIter b g z₀ (t + 1) ω‖ ^ 2 ∂μ ≤
      (1 - b) * ∫ ω, ‖target t ω - emaIter b g z₀ t ω‖ ^ 2 ∂μ +
        (1 / b) * ∫ ω, ‖target (t + 1) ω - target t ω‖ ^ 2 ∂μ + b ^ 2 * σ ^ 2 :=
  emaIter_integral_sq_error_le_of_unbiased hb₀ hb₁ hz_meas htarget_meas hz_L2 htarget_L2
    htarget_succ_L2 hg_L2 hunbiased (integral_sq_sub_condExp_le_of_condExp_le hg_L2 hvar)

/-- **One-step EMA estimation error contraction (integrated-bias form):** for `0 < b ≤ 1` on a
finite measure space, if `∫ ω, ‖μ[g (t + 1) | ℱ t] ω - target (t + 1) ω‖ ^ 2 ∂μ ≤ δ ^ 2` and
`∫ ω, ‖g (t + 1) ω - μ[g (t + 1) | ℱ t] ω‖ ^ 2 ∂μ ≤ σ ^ 2`, then
`∫ ω, ‖target (t + 1) ω - z (t + 1) ω‖ ^ 2 ∂μ ≤ (1 - b / 2) * ∫ ω, ‖target t ω - z t ω‖ ^ 2 ∂μ
+ (9 / (2 * b)) * ∫ ω, ‖target (t + 1) ω - target t ω‖ ^ 2 ∂μ + 3 * b * δ ^ 2 + b ^ 2 * σ ^ 2`. -/
public theorem emaIter_integral_sq_error_le_of_integral_bias [IsFiniteMeasure μ]
    {b δ σ : ℝ} (hb₀ : 0 < b) (hb₁ : b ≤ 1)
    {g : ℕ → Ω → E} {z₀ : Ω → E} {target : ℕ → Ω → E} {t : ℕ}
    (hz_meas : StronglyMeasurable[ℱ t] (emaIter b g z₀ t))
    (htarget_meas : StronglyMeasurable[ℱ t] (target (t + 1)))
    (hz_L2 : MemLp (emaIter b g z₀ t) 2 μ)
    (htarget_L2 : MemLp (target t) 2 μ)
    (htarget_succ_L2 : MemLp (target (t + 1)) 2 μ)
    (hg_L2 : MemLp (g (t + 1)) 2 μ)
    (hbias : ∫ ω, ‖μ[g (t + 1) | ℱ t] ω - target (t + 1) ω‖ ^ 2 ∂μ ≤ δ ^ 2)
    (hvar : ∫ ω, ‖g (t + 1) ω - μ[g (t + 1) | ℱ t] ω‖ ^ 2 ∂μ ≤ σ ^ 2) :
    ∫ ω, ‖target (t + 1) ω - emaIter b g z₀ (t + 1) ω‖ ^ 2 ∂μ ≤
      (1 - b / 2) * ∫ ω, ‖target t ω - emaIter b g z₀ t ω‖ ^ 2 ∂μ +
        (9 / (2 * b)) * ∫ ω, ‖target (t + 1) ω - target t ω‖ ^ 2 ∂μ +
        3 * b * δ ^ 2 + b ^ 2 * σ ^ 2 := by
  have heq := emaIter_integral_norm_sub_sq_eq b hz_meas htarget_meas hz_L2 htarget_succ_L2 hg_L2
  have hgbar_L2 : MemLp (μ[g (t + 1) | ℱ t]) 2 μ := hg_L2.condExp one_le_two
  have hA_sq : Integrable (fun ω ↦ ‖target t ω - emaIter b g z₀ t ω‖ ^ 2) μ :=
    (htarget_L2.sub hz_L2).integrable_norm_pow (by norm_num)
  have hB_sq : Integrable (fun ω ↦ ‖target (t + 1) ω - target t ω‖ ^ 2) μ :=
    (htarget_succ_L2.sub htarget_L2).integrable_norm_pow (by norm_num)
  have hC_sq : Integrable (fun ω ↦ ‖target (t + 1) ω - μ[g (t + 1) | ℱ t] ω‖ ^ 2) μ :=
    (htarget_succ_L2.sub hgbar_L2).integrable_norm_pow (by norm_num)
  have hdrift_int : Integrable (fun ω ↦
      ‖(1 - b) • (target (t + 1) ω - emaIter b g z₀ t ω) +
        b • (target (t + 1) ω - μ[g (t + 1) | ℱ t] ω)‖ ^ 2) μ :=
    (((htarget_succ_L2.sub hz_L2).const_smul (1 - b)).add
      ((htarget_succ_L2.sub hgbar_L2).const_smul b)).integrable_norm_pow (by norm_num)
  have hdrift_pt : ∀ ω,
      ‖(1 - b) • (target (t + 1) ω - emaIter b g z₀ t ω) +
          b • (target (t + 1) ω - μ[g (t + 1) | ℱ t] ω)‖ ^ 2 ≤
        (1 - b / 2) * ‖target t ω - emaIter b g z₀ t ω‖ ^ 2 +
          (9 / (2 * b)) * ‖target (t + 1) ω - target t ω‖ ^ 2 +
          3 * b * ‖target (t + 1) ω - μ[g (t + 1) | ℱ t] ω‖ ^ 2 := fun ω ↦ by
    have hsplit : target (t + 1) ω - emaIter b g z₀ t ω =
        (target t ω - emaIter b g z₀ t ω) + (target (t + 1) ω - target t ω) := by abel
    rw [hsplit]
    exact ema_biased_drift_sq_le _ _ _ hb₀ hb₁
  have hdrift := integral_mono hdrift_int
    (((hA_sq.const_mul (1 - b / 2)).add (hB_sq.const_mul (9 / (2 * b)))).add
      (hC_sq.const_mul (3 * b))) hdrift_pt
  simp only [Pi.add_apply] at hdrift
  rw [integral_add (f := fun ω ↦ (1 - b / 2) * ‖target t ω - emaIter b g z₀ t ω‖ ^ 2 +
        (9 / (2 * b)) * ‖target (t + 1) ω - target t ω‖ ^ 2)
      ((hA_sq.const_mul (1 - b / 2)).add (hB_sq.const_mul (9 / (2 * b))))
      (hC_sq.const_mul (3 * b)),
    integral_add (f := fun ω ↦ (1 - b / 2) * ‖target t ω - emaIter b g z₀ t ω‖ ^ 2)
      (hA_sq.const_mul (1 - b / 2)) (hB_sq.const_mul (9 / (2 * b))),
    integral_const_mul, integral_const_mul, integral_const_mul] at hdrift
  have hC_rev : ∫ ω, ‖target (t + 1) ω - μ[g (t + 1) | ℱ t] ω‖ ^ 2 ∂μ =
      ∫ ω, ‖μ[g (t + 1) | ℱ t] ω - target (t + 1) ω‖ ^ 2 ∂μ := by
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    dsimp only
    rw [norm_sub_rev]
  have hbias_mul : 3 * b * ∫ ω, ‖target (t + 1) ω - μ[g (t + 1) | ℱ t] ω‖ ^ 2 ∂μ ≤
      3 * b * δ ^ 2 := by
    rw [hC_rev]
    exact mul_le_mul_of_nonneg_left hbias (by linarith)
  have hvar_mul : b ^ 2 * ∫ ω, ‖g (t + 1) ω - μ[g (t + 1) | ℱ t] ω‖ ^ 2 ∂μ ≤ b ^ 2 * σ ^ 2 :=
    mul_le_mul_of_nonneg_left hvar (sq_nonneg b)
  linarith

/-- **One-step EMA estimation error contraction (pointwise-a.e. bounded bias):** on a
probability space for `0 < b ≤ 1`, if `∀ᵐ ω ∂μ, ‖μ[g (t + 1) | ℱ t] ω - target (t + 1) ω‖ ≤ δ`
and `∫ ω, ‖g (t + 1) ω - μ[g (t + 1) | ℱ t] ω‖ ^ 2 ∂μ ≤ σ ^ 2`, then
`∫ ω, ‖target (t + 1) ω - z (t + 1) ω‖ ^ 2 ∂μ ≤ (1 - b / 2) * ∫ ω, ‖target t ω - z t ω‖ ^ 2 ∂μ
+ (9 / (2 * b)) * ∫ ω, ‖target (t + 1) ω - target t ω‖ ^ 2 ∂μ + 3 * b * δ ^ 2 + b ^ 2 * σ ^ 2`. -/
public theorem emaIter_integral_sq_error_le_of_bias [IsProbabilityMeasure μ]
    {b δ σ : ℝ} (hb₀ : 0 < b) (hb₁ : b ≤ 1)
    {g : ℕ → Ω → E} {z₀ : Ω → E} {target : ℕ → Ω → E} {t : ℕ}
    (hz_meas : StronglyMeasurable[ℱ t] (emaIter b g z₀ t))
    (htarget_meas : StronglyMeasurable[ℱ t] (target (t + 1)))
    (hz_L2 : MemLp (emaIter b g z₀ t) 2 μ)
    (htarget_L2 : MemLp (target t) 2 μ)
    (htarget_succ_L2 : MemLp (target (t + 1)) 2 μ)
    (hg_L2 : MemLp (g (t + 1)) 2 μ)
    (hbias : ∀ᵐ ω ∂μ, ‖μ[g (t + 1) | ℱ t] ω - target (t + 1) ω‖ ≤ δ)
    (hvar : ∫ ω, ‖g (t + 1) ω - μ[g (t + 1) | ℱ t] ω‖ ^ 2 ∂μ ≤ σ ^ 2) :
    ∫ ω, ‖target (t + 1) ω - emaIter b g z₀ (t + 1) ω‖ ^ 2 ∂μ ≤
      (1 - b / 2) * ∫ ω, ‖target t ω - emaIter b g z₀ t ω‖ ^ 2 ∂μ +
        (9 / (2 * b)) * ∫ ω, ‖target (t + 1) ω - target t ω‖ ^ 2 ∂μ +
        3 * b * δ ^ 2 + b ^ 2 * σ ^ 2 := by
  have hC_sq : Integrable (fun ω ↦ ‖μ[g (t + 1) | ℱ t] ω - target (t + 1) ω‖ ^ 2) μ :=
    ((hg_L2.condExp one_le_two).sub htarget_succ_L2).integrable_norm_pow (by norm_num)
  have hbias_int : ∫ ω, ‖μ[g (t + 1) | ℱ t] ω - target (t + 1) ω‖ ^ 2 ∂μ ≤ δ ^ 2 := by
    have h1 := integral_mono_ae hC_sq (integrable_const (δ ^ 2))
      (hbias.mono fun ω hω ↦ pow_le_pow_left₀ (norm_nonneg _) hω 2)
    rwa [integral_const, probReal_univ, one_smul] at h1
  exact emaIter_integral_sq_error_le_of_integral_bias hb₀ hb₁ hz_meas htarget_meas hz_L2
    htarget_L2 htarget_succ_L2 hg_L2 hbias_int hvar

/-- **One-step EMA estimation error contraction (bounded bias, conditional variance):**
specialization of `ProbabilityTheory.emaIter_integral_sq_error_le_of_bias` under an
`ℱ t`-conditional variance bound `μ[‖g (t + 1) - μ[g (t + 1) | ℱ t]‖^2 | ℱ t] ≤ᵐ[μ] σ ^ 2`. -/
public theorem emaIter_integral_sq_error_le_of_bias_condVar [IsProbabilityMeasure μ]
    {b δ σ : ℝ} (hb₀ : 0 < b) (hb₁ : b ≤ 1)
    {g : ℕ → Ω → E} {z₀ : Ω → E} {target : ℕ → Ω → E} {t : ℕ}
    (hz_meas : StronglyMeasurable[ℱ t] (emaIter b g z₀ t))
    (htarget_meas : StronglyMeasurable[ℱ t] (target (t + 1)))
    (hz_L2 : MemLp (emaIter b g z₀ t) 2 μ)
    (htarget_L2 : MemLp (target t) 2 μ)
    (htarget_succ_L2 : MemLp (target (t + 1)) 2 μ)
    (hg_L2 : MemLp (g (t + 1)) 2 μ)
    (hbias : ∀ᵐ ω ∂μ, ‖μ[g (t + 1) | ℱ t] ω - target (t + 1) ω‖ ≤ δ)
    (hvar : μ[fun ω ↦ ‖g (t + 1) ω - μ[g (t + 1) | ℱ t] ω‖ ^ 2 | ℱ t] ≤ᵐ[μ] fun _ ↦ σ ^ 2) :
    ∫ ω, ‖target (t + 1) ω - emaIter b g z₀ (t + 1) ω‖ ^ 2 ∂μ ≤
      (1 - b / 2) * ∫ ω, ‖target t ω - emaIter b g z₀ t ω‖ ^ 2 ∂μ +
        (9 / (2 * b)) * ∫ ω, ‖target (t + 1) ω - target t ω‖ ^ 2 ∂μ +
        3 * b * δ ^ 2 + b ^ 2 * σ ^ 2 :=
  emaIter_integral_sq_error_le_of_bias hb₀ hb₁ hz_meas htarget_meas hz_L2 htarget_L2
    htarget_succ_L2 hg_L2 hbias (integral_sq_sub_condExp_le_of_condExp_le hg_L2 hvar)

end EmaOneStepContraction

/-! ### Finite-horizon telescoping sum bounds -/

section EmaTelescoping

private lemma sum_telescoping_contraction {E D : ℕ → ℝ} {c₁ c₂ C₀ : ℝ} {T : ℕ}
    (hc₁ : 0 < c₁) (hET : 0 ≤ E T)
    (hstep : ∀ t < T, E (t + 1) ≤ (1 - c₁) * E t + c₂ * D t + C₀) :
    ∑ t ∈ Finset.range T, E t ≤
      (1 / c₁) * E 0 + (c₂ / c₁) * ∑ t ∈ Finset.range T, D t + (T : ℝ) * (C₀ / c₁) := by
  have hsum : ∑ t ∈ Finset.range T, c₁ * E t ≤
      ∑ t ∈ Finset.range T, ((E t - E (t + 1)) + c₂ * D t + C₀) :=
    Finset.sum_le_sum fun t ht ↦ by linarith [hstep t (Finset.mem_range.mp ht)]
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_range_sub' E T, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul] at hsum
  have hmul := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hc₁.le)
  rw [inv_mul_cancel_left₀ hc₁.ne'] at hmul
  have hle : c₁⁻¹ * (E 0 - E T + c₂ * ∑ t ∈ Finset.range T, D t + (T : ℝ) * C₀) ≤
      c₁⁻¹ * (E 0 + c₂ * ∑ t ∈ Finset.range T, D t + (T : ℝ) * C₀) :=
    mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hc₁.le)
  refine (hmul.trans hle).trans_eq ?_
  ring

private lemma sum_succ_telescoping_contraction {E D : ℕ → ℝ} {c₁ c₂ C₀ : ℝ} {T : ℕ}
    (hc₁ : 0 < c₁) (hc₁_le : c₁ ≤ 1) (hET : 0 ≤ E T)
    (hstep : ∀ t < T, E (t + 1) ≤ (1 - c₁) * E t + c₂ * D t + C₀) :
    ∑ t ∈ Finset.range T, E (t + 1) ≤
      ((1 - c₁) / c₁) * E 0 + (c₂ / c₁) * ∑ t ∈ Finset.range T, D t + (T : ℝ) * (C₀ / c₁) := by
  have hdiff : ∑ t ∈ Finset.range T, E (t + 1) = ∑ t ∈ Finset.range T, E t - (E 0 - E T) := by
    have htel : ∑ t ∈ Finset.range T, (E t - E (t + 1)) = E 0 - E T := Finset.sum_range_sub' E T
    rw [Finset.sum_sub_distrib] at htel
    linarith
  have h1 : c₁ * ∑ t ∈ Finset.range T, E t ≤
      (E 0 - E T) + c₂ * ∑ t ∈ Finset.range T, D t + (T : ℝ) * C₀ := by
    have h0 : ∑ t ∈ Finset.range T, c₁ * E t ≤
        ∑ t ∈ Finset.range T, ((E t - E (t + 1)) + c₂ * D t + C₀) :=
      Finset.sum_le_sum fun t ht ↦ by linarith [hstep t (Finset.mem_range.mp ht)]
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_range_sub' E T, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul] at h0
    exact h0
  have hmul := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hc₁.le)
  rw [inv_mul_cancel_left₀ hc₁.ne'] at hmul
  have h01 : 0 ≤ (1 - c₁) / c₁ := div_nonneg (sub_nonneg.mpr hc₁_le) hc₁.le
  have hsub_le : ((1 - c₁) / c₁) * (E 0 - E T) ≤ ((1 - c₁) / c₁) * E 0 :=
    mul_le_mul_of_nonneg_left (by linarith) h01
  have hcomp : c₁⁻¹ * ((E 0 - E T) + c₂ * ∑ t ∈ Finset.range T, D t + (T : ℝ) * C₀) -
        (E 0 - E T) =
      ((1 - c₁) / c₁) * (E 0 - E T) + (c₂ / c₁) * ∑ t ∈ Finset.range T, D t +
        (T : ℝ) * (C₀ / c₁) := by
    field_simp [hc₁.ne']
    ring
  linarith

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {μ : Measure Ω} {ℱ : Filtration ℕ mΩ}

/-- **Finite-horizon EMA telescoping bound (unbiased estimator):** for `0 < b ≤ 1` and horizon
`T : ℕ`, summing the one-step unbiased contraction bounds over `t < T` yields
`∑ t ∈ Finset.range T, ∫ ω, ‖target t ω - z t ω‖ ^ 2 ∂μ ≤
(1 / b) * ∫ ω, ‖target 0 ω - z 0 ω‖ ^ 2 ∂μ +
(1 / b ^ 2) * ∑ t ∈ Finset.range T, ∫ ω, ‖target (t + 1) ω - target t ω‖ ^ 2 ∂μ +
(T : ℝ) * b * σ ^ 2`. -/
public theorem sum_emaIter_integral_sq_error_le_of_unbiased [IsFiniteMeasure μ]
    {b σ : ℝ} (hb₀ : 0 < b) (hb₁ : b ≤ 1)
    {g : ℕ → Ω → E} {z₀ : Ω → E} {target : ℕ → Ω → E} {T : ℕ}
    (hz₀_meas : StronglyMeasurable[ℱ 0] z₀)
    (hz₀_L2 : MemLp z₀ 2 μ)
    (hg_meas : ∀ t < T, StronglyMeasurable[ℱ (t + 1)] (g (t + 1)))
    (hg_L2 : ∀ t < T, MemLp (g (t + 1)) 2 μ)
    (htarget_meas : ∀ t < T, StronglyMeasurable[ℱ t] (target (t + 1)))
    (htarget_L2 : ∀ t ≤ T, MemLp (target t) 2 μ)
    (hunbiased : ∀ t < T, μ[g (t + 1) | ℱ t] =ᵐ[μ] target (t + 1))
    (hvar : ∀ t < T, ∫ ω, ‖g (t + 1) ω - μ[g (t + 1) | ℱ t] ω‖ ^ 2 ∂μ ≤ σ ^ 2) :
    ∑ t ∈ Finset.range T, ∫ ω, ‖target t ω - emaIter b g z₀ t ω‖ ^ 2 ∂μ ≤
      (1 / b) * ∫ ω, ‖target 0 ω - emaIter b g z₀ 0 ω‖ ^ 2 ∂μ +
        (1 / b ^ 2) * ∑ t ∈ Finset.range T, ∫ ω, ‖target (t + 1) ω - target t ω‖ ^ 2 ∂μ +
        (T : ℝ) * b * σ ^ 2 := by
  let Eseq : ℕ → ℝ := fun t ↦ ∫ ω, ‖target t ω - emaIter b g z₀ t ω‖ ^ 2 ∂μ
  let Dseq : ℕ → ℝ := fun t ↦ ∫ ω, ‖target (t + 1) ω - target t ω‖ ^ 2 ∂μ
  have hET : 0 ≤ Eseq T := integral_nonneg fun _ ↦ sq_nonneg _
  have hstep : ∀ t < T, Eseq (t + 1) ≤ (1 - b) * Eseq t + (1 / b) * Dseq t + b ^ 2 * σ ^ 2 :=
    fun t ht ↦ emaIter_integral_sq_error_le_of_unbiased hb₀ hb₁
      (emaIter_stronglyMeasurable_of_le b ht.le hz₀_meas hg_meas)
      (htarget_meas t ht)
      (emaIter_memLp_of_le b ht.le hz₀_L2 hg_L2)
      (htarget_L2 t ht.le) (htarget_L2 (t + 1) ht) (hg_L2 t ht) (hunbiased t ht) (hvar t ht)
  refine (sum_telescoping_contraction hb₀ hET hstep).trans_eq ?_
  dsimp only [Eseq, Dseq]
  field_simp [hb₀.ne']

/-- **Finite-horizon EMA telescoping bound (unbiased estimator, conditional variance):**
specialization of `ProbabilityTheory.sum_emaIter_integral_sq_error_le_of_unbiased` on a probability
space under conditional variance bounds `μ[‖g (t + 1) - μ[g (t + 1) | ℱ t]‖^2 | ℱ t] ≤ᵐ[μ]
σ ^ 2` for `t < T`. -/
public theorem sum_emaIter_integral_sq_error_le_of_unbiased_condVar [IsProbabilityMeasure μ]
    {b σ : ℝ} (hb₀ : 0 < b) (hb₁ : b ≤ 1)
    {g : ℕ → Ω → E} {z₀ : Ω → E} {target : ℕ → Ω → E} {T : ℕ}
    (hz₀_meas : StronglyMeasurable[ℱ 0] z₀)
    (hz₀_L2 : MemLp z₀ 2 μ)
    (hg_meas : ∀ t < T, StronglyMeasurable[ℱ (t + 1)] (g (t + 1)))
    (hg_L2 : ∀ t < T, MemLp (g (t + 1)) 2 μ)
    (htarget_meas : ∀ t < T, StronglyMeasurable[ℱ t] (target (t + 1)))
    (htarget_L2 : ∀ t ≤ T, MemLp (target t) 2 μ)
    (hunbiased : ∀ t < T, μ[g (t + 1) | ℱ t] =ᵐ[μ] target (t + 1))
    (hvar : ∀ t < T,
      μ[fun ω ↦ ‖g (t + 1) ω - μ[g (t + 1) | ℱ t] ω‖ ^ 2 | ℱ t] ≤ᵐ[μ] fun _ ↦ σ ^ 2) :
    ∑ t ∈ Finset.range T, ∫ ω, ‖target t ω - emaIter b g z₀ t ω‖ ^ 2 ∂μ ≤
      (1 / b) * ∫ ω, ‖target 0 ω - emaIter b g z₀ 0 ω‖ ^ 2 ∂μ +
        (1 / b ^ 2) * ∑ t ∈ Finset.range T, ∫ ω, ‖target (t + 1) ω - target t ω‖ ^ 2 ∂μ +
        (T : ℝ) * b * σ ^ 2 :=
  sum_emaIter_integral_sq_error_le_of_unbiased hb₀ hb₁ hz₀_meas hz₀_L2 hg_meas hg_L2 htarget_meas
    htarget_L2 hunbiased
    fun t ht ↦ integral_sq_sub_condExp_le_of_condExp_le (hg_L2 t ht) (hvar t ht)

/-- **Shifted finite-horizon EMA telescoping bound (unbiased estimator):** under the hypotheses of
`ProbabilityTheory.sum_emaIter_integral_sq_error_le_of_unbiased`, summing steps `t + 1` over
`t ∈ Finset.range T` satisfies
`∑ t ∈ Finset.range T, ∫ ω, ‖target (t + 1) ω - z (t + 1) ω‖ ^ 2 ∂μ ≤
((1 - b) / b) * ∫ ω, ‖target 0 ω - z 0 ω‖ ^ 2 ∂μ +
(1 / b ^ 2) * ∑ t ∈ Finset.range T, ∫ ω, ‖target (t + 1) ω - target t ω‖ ^ 2 ∂μ +
(T : ℝ) * b * σ ^ 2`. -/
public theorem sum_emaIter_succ_integral_sq_error_le_of_unbiased [IsFiniteMeasure μ]
    {b σ : ℝ} (hb₀ : 0 < b) (hb₁ : b ≤ 1)
    {g : ℕ → Ω → E} {z₀ : Ω → E} {target : ℕ → Ω → E} {T : ℕ}
    (hz₀_meas : StronglyMeasurable[ℱ 0] z₀)
    (hz₀_L2 : MemLp z₀ 2 μ)
    (hg_meas : ∀ t < T, StronglyMeasurable[ℱ (t + 1)] (g (t + 1)))
    (hg_L2 : ∀ t < T, MemLp (g (t + 1)) 2 μ)
    (htarget_meas : ∀ t < T, StronglyMeasurable[ℱ t] (target (t + 1)))
    (htarget_L2 : ∀ t ≤ T, MemLp (target t) 2 μ)
    (hunbiased : ∀ t < T, μ[g (t + 1) | ℱ t] =ᵐ[μ] target (t + 1))
    (hvar : ∀ t < T, ∫ ω, ‖g (t + 1) ω - μ[g (t + 1) | ℱ t] ω‖ ^ 2 ∂μ ≤ σ ^ 2) :
    ∑ t ∈ Finset.range T, ∫ ω, ‖target (t + 1) ω - emaIter b g z₀ (t + 1) ω‖ ^ 2 ∂μ ≤
      ((1 - b) / b) * ∫ ω, ‖target 0 ω - emaIter b g z₀ 0 ω‖ ^ 2 ∂μ +
        (1 / b ^ 2) * ∑ t ∈ Finset.range T, ∫ ω, ‖target (t + 1) ω - target t ω‖ ^ 2 ∂μ +
        (T : ℝ) * b * σ ^ 2 := by
  let Eseq : ℕ → ℝ := fun t ↦ ∫ ω, ‖target t ω - emaIter b g z₀ t ω‖ ^ 2 ∂μ
  let Dseq : ℕ → ℝ := fun t ↦ ∫ ω, ‖target (t + 1) ω - target t ω‖ ^ 2 ∂μ
  have hET : 0 ≤ Eseq T := integral_nonneg fun _ ↦ sq_nonneg _
  have hstep : ∀ t < T, Eseq (t + 1) ≤ (1 - b) * Eseq t + (1 / b) * Dseq t + b ^ 2 * σ ^ 2 :=
    fun t ht ↦ emaIter_integral_sq_error_le_of_unbiased hb₀ hb₁
      (emaIter_stronglyMeasurable_of_le b ht.le hz₀_meas hg_meas)
      (htarget_meas t ht)
      (emaIter_memLp_of_le b ht.le hz₀_L2 hg_L2)
      (htarget_L2 t ht.le) (htarget_L2 (t + 1) ht) (hg_L2 t ht) (hunbiased t ht) (hvar t ht)
  refine (sum_succ_telescoping_contraction hb₀ hb₁ hET hstep).trans_eq ?_
  dsimp only [Eseq, Dseq]
  field_simp [hb₀.ne']

/-- **Finite-horizon EMA telescoping bound (integrated-bias form):** for `0 < b ≤ 1` and horizon
`T : ℕ` on a finite measure space, if `∫ ω, ‖μ[g (t + 1) | ℱ t] ω - target (t + 1) ω‖ ^ 2 ∂μ ≤
δ ^ 2` and `∫ ω, ‖g (t + 1) ω - μ[g (t + 1) | ℱ t] ω‖ ^ 2 ∂μ ≤ σ ^ 2` for all `t < T`, then
`∑ t ∈ Finset.range T, ∫ ω, ‖target t ω - z t ω‖ ^ 2 ∂μ ≤
(2 / b) * ∫ ω, ‖target 0 ω - z 0 ω‖ ^ 2 ∂μ +
(9 / b ^ 2) * ∑ t ∈ Finset.range T, ∫ ω, ‖target (t + 1) ω - target t ω‖ ^ 2 ∂μ +
6 * (T : ℝ) * δ ^ 2 + 2 * (T : ℝ) * b * σ ^ 2`. -/
public theorem sum_emaIter_integral_sq_error_le_of_integral_bias [IsFiniteMeasure μ]
    {b δ σ : ℝ} (hb₀ : 0 < b) (hb₁ : b ≤ 1)
    {g : ℕ → Ω → E} {z₀ : Ω → E} {target : ℕ → Ω → E} {T : ℕ}
    (hz₀_meas : StronglyMeasurable[ℱ 0] z₀)
    (hz₀_L2 : MemLp z₀ 2 μ)
    (hg_meas : ∀ t < T, StronglyMeasurable[ℱ (t + 1)] (g (t + 1)))
    (hg_L2 : ∀ t < T, MemLp (g (t + 1)) 2 μ)
    (htarget_meas : ∀ t < T, StronglyMeasurable[ℱ t] (target (t + 1)))
    (htarget_L2 : ∀ t ≤ T, MemLp (target t) 2 μ)
    (hbias : ∀ t < T, ∫ ω, ‖μ[g (t + 1) | ℱ t] ω - target (t + 1) ω‖ ^ 2 ∂μ ≤ δ ^ 2)
    (hvar : ∀ t < T, ∫ ω, ‖g (t + 1) ω - μ[g (t + 1) | ℱ t] ω‖ ^ 2 ∂μ ≤ σ ^ 2) :
    ∑ t ∈ Finset.range T, ∫ ω, ‖target t ω - emaIter b g z₀ t ω‖ ^ 2 ∂μ ≤
      (2 / b) * ∫ ω, ‖target 0 ω - emaIter b g z₀ 0 ω‖ ^ 2 ∂μ +
        (9 / b ^ 2) * ∑ t ∈ Finset.range T, ∫ ω, ‖target (t + 1) ω - target t ω‖ ^ 2 ∂μ +
        6 * (T : ℝ) * δ ^ 2 + 2 * (T : ℝ) * b * σ ^ 2 := by
  let Eseq : ℕ → ℝ := fun t ↦ ∫ ω, ‖target t ω - emaIter b g z₀ t ω‖ ^ 2 ∂μ
  let Dseq : ℕ → ℝ := fun t ↦ ∫ ω, ‖target (t + 1) ω - target t ω‖ ^ 2 ∂μ
  have hET : 0 ≤ Eseq T := integral_nonneg fun _ ↦ sq_nonneg _
  have hb2 : 0 < b / 2 := by linarith
  have hstep : ∀ t < T,
      Eseq (t + 1) ≤ (1 - b / 2) * Eseq t + (9 / (2 * b)) * Dseq t +
        (3 * b * δ ^ 2 + b ^ 2 * σ ^ 2) := fun t ht ↦ by
    linarith [emaIter_integral_sq_error_le_of_integral_bias hb₀ hb₁
      (emaIter_stronglyMeasurable_of_le b ht.le hz₀_meas hg_meas)
      (htarget_meas t ht)
      (emaIter_memLp_of_le b ht.le hz₀_L2 hg_L2)
      (htarget_L2 t ht.le) (htarget_L2 (t + 1) ht) (hg_L2 t ht) (hbias t ht) (hvar t ht)]
  refine (sum_telescoping_contraction hb2 hET hstep).trans_eq ?_
  field_simp [hb₀.ne']
  ring

/-- **Finite-horizon EMA telescoping bound (pointwise-a.e. bounded bias):** for `0 < b ≤ 1` and
horizon `T : ℕ` on a probability space, if `∀ᵐ ω ∂μ, ‖μ[g (t + 1) | ℱ t] ω - target (t + 1) ω‖
≤ δ` and `∫ ω, ‖g (t + 1) ω - μ[g (t + 1) | ℱ t] ω‖ ^ 2 ∂μ ≤ σ ^ 2` for all `t < T`, then
`∑ t ∈ Finset.range T, ∫ ω, ‖target t ω - z t ω‖ ^ 2 ∂μ ≤
(2 / b) * ∫ ω, ‖target 0 ω - z 0 ω‖ ^ 2 ∂μ +
(9 / b ^ 2) * ∑ t ∈ Finset.range T, ∫ ω, ‖target (t + 1) ω - target t ω‖ ^ 2 ∂μ +
6 * (T : ℝ) * δ ^ 2 + 2 * (T : ℝ) * b * σ ^ 2`. -/
public theorem sum_emaIter_integral_sq_error_le_of_bias [IsProbabilityMeasure μ]
    {b δ σ : ℝ} (hb₀ : 0 < b) (hb₁ : b ≤ 1)
    {g : ℕ → Ω → E} {z₀ : Ω → E} {target : ℕ → Ω → E} {T : ℕ}
    (hz₀_meas : StronglyMeasurable[ℱ 0] z₀)
    (hz₀_L2 : MemLp z₀ 2 μ)
    (hg_meas : ∀ t < T, StronglyMeasurable[ℱ (t + 1)] (g (t + 1)))
    (hg_L2 : ∀ t < T, MemLp (g (t + 1)) 2 μ)
    (htarget_meas : ∀ t < T, StronglyMeasurable[ℱ t] (target (t + 1)))
    (htarget_L2 : ∀ t ≤ T, MemLp (target t) 2 μ)
    (hbias : ∀ t < T, ∀ᵐ ω ∂μ, ‖μ[g (t + 1) | ℱ t] ω - target (t + 1) ω‖ ≤ δ)
    (hvar : ∀ t < T, ∫ ω, ‖g (t + 1) ω - μ[g (t + 1) | ℱ t] ω‖ ^ 2 ∂μ ≤ σ ^ 2) :
    ∑ t ∈ Finset.range T, ∫ ω, ‖target t ω - emaIter b g z₀ t ω‖ ^ 2 ∂μ ≤
      (2 / b) * ∫ ω, ‖target 0 ω - emaIter b g z₀ 0 ω‖ ^ 2 ∂μ +
        (9 / b ^ 2) * ∑ t ∈ Finset.range T, ∫ ω, ‖target (t + 1) ω - target t ω‖ ^ 2 ∂μ +
        6 * (T : ℝ) * δ ^ 2 + 2 * (T : ℝ) * b * σ ^ 2 := by
  refine sum_emaIter_integral_sq_error_le_of_integral_bias hb₀ hb₁ hz₀_meas hz₀_L2 hg_meas hg_L2
    htarget_meas htarget_L2 (fun t ht ↦ ?_) hvar
  have hC_sq : Integrable (fun ω ↦ ‖μ[g (t + 1) | ℱ t] ω - target (t + 1) ω‖ ^ 2) μ :=
    (((hg_L2 t ht).condExp one_le_two).sub (htarget_L2 (t + 1) ht)).integrable_norm_pow
      (by norm_num)
  have h1 := integral_mono_ae hC_sq (integrable_const (δ ^ 2))
    ((hbias t ht).mono fun ω hω ↦ pow_le_pow_left₀ (norm_nonneg _) hω 2)
  rwa [integral_const, probReal_univ, one_smul] at h1

/-- **Finite-horizon EMA telescoping bound (bounded bias, conditional variance):**
specialization of `ProbabilityTheory.sum_emaIter_integral_sq_error_le_of_bias` under conditional
variance bounds `μ[‖g (t + 1) - μ[g (t + 1) | ℱ t]‖^2 | ℱ t] ≤ᵐ[μ] σ ^ 2` for `t < T`. -/
theorem sum_emaIter_integral_sq_error_le_of_bias_condVar [IsProbabilityMeasure μ]
    {b δ σ : ℝ} (hb₀ : 0 < b) (hb₁ : b ≤ 1)
    {g : ℕ → Ω → E} {z₀ : Ω → E} {target : ℕ → Ω → E} {T : ℕ}
    (hz₀_meas : StronglyMeasurable[ℱ 0] z₀)
    (hz₀_L2 : MemLp z₀ 2 μ)
    (hg_meas : ∀ t < T, StronglyMeasurable[ℱ (t + 1)] (g (t + 1)))
    (hg_L2 : ∀ t < T, MemLp (g (t + 1)) 2 μ)
    (htarget_meas : ∀ t < T, StronglyMeasurable[ℱ t] (target (t + 1)))
    (htarget_L2 : ∀ t ≤ T, MemLp (target t) 2 μ)
    (hbias : ∀ t < T, ∀ᵐ ω ∂μ, ‖μ[g (t + 1) | ℱ t] ω - target (t + 1) ω‖ ≤ δ)
    (hvar : ∀ t < T,
      μ[fun ω ↦ ‖g (t + 1) ω - μ[g (t + 1) | ℱ t] ω‖ ^ 2 | ℱ t] ≤ᵐ[μ] fun _ ↦ σ ^ 2) :
    ∑ t ∈ Finset.range T, ∫ ω, ‖target t ω - emaIter b g z₀ t ω‖ ^ 2 ∂μ ≤
      (2 / b) * ∫ ω, ‖target 0 ω - emaIter b g z₀ 0 ω‖ ^ 2 ∂μ +
        (9 / b ^ 2) * ∑ t ∈ Finset.range T, ∫ ω, ‖target (t + 1) ω - target t ω‖ ^ 2 ∂μ +
        6 * (T : ℝ) * δ ^ 2 + 2 * (T : ℝ) * b * σ ^ 2 :=
  sum_emaIter_integral_sq_error_le_of_bias hb₀ hb₁ hz₀_meas hz₀_L2 hg_meas hg_L2 htarget_meas
    htarget_L2 hbias fun t ht ↦ integral_sq_sub_condExp_le_of_condExp_le (hg_L2 t ht) (hvar t ht)

/-- **Shifted finite-horizon EMA telescoping bound (bounded bias):** under the hypotheses of
`ProbabilityTheory.sum_emaIter_integral_sq_error_le_of_bias`, summing steps `t + 1` over
`t ∈ Finset.range T` satisfies
`∑ t ∈ Finset.range T, ∫ ω, ‖target (t + 1) ω - z (t + 1) ω‖ ^ 2 ∂μ ≤
((2 - b) / b) * ∫ ω, ‖target 0 ω - z 0 ω‖ ^ 2 ∂μ +
(9 / b ^ 2) * ∑ t ∈ Finset.range T, ∫ ω, ‖target (t + 1) ω - target t ω‖ ^ 2 ∂μ +
6 * (T : ℝ) * δ ^ 2 + 2 * (T : ℝ) * b * σ ^ 2`. -/
theorem sum_emaIter_succ_integral_sq_error_le_of_bias [IsProbabilityMeasure μ]
    {b δ σ : ℝ} (hb₀ : 0 < b) (hb₁ : b ≤ 1)
    {g : ℕ → Ω → E} {z₀ : Ω → E} {target : ℕ → Ω → E} {T : ℕ}
    (hz₀_meas : StronglyMeasurable[ℱ 0] z₀)
    (hz₀_L2 : MemLp z₀ 2 μ)
    (hg_meas : ∀ t < T, StronglyMeasurable[ℱ (t + 1)] (g (t + 1)))
    (hg_L2 : ∀ t < T, MemLp (g (t + 1)) 2 μ)
    (htarget_meas : ∀ t < T, StronglyMeasurable[ℱ t] (target (t + 1)))
    (htarget_L2 : ∀ t ≤ T, MemLp (target t) 2 μ)
    (hbias : ∀ t < T, ∀ᵐ ω ∂μ, ‖μ[g (t + 1) | ℱ t] ω - target (t + 1) ω‖ ≤ δ)
    (hvar : ∀ t < T, ∫ ω, ‖g (t + 1) ω - μ[g (t + 1) | ℱ t] ω‖ ^ 2 ∂μ ≤ σ ^ 2) :
    ∑ t ∈ Finset.range T, ∫ ω, ‖target (t + 1) ω - emaIter b g z₀ (t + 1) ω‖ ^ 2 ∂μ ≤
      ((2 - b) / b) * ∫ ω, ‖target 0 ω - emaIter b g z₀ 0 ω‖ ^ 2 ∂μ +
        (9 / b ^ 2) * ∑ t ∈ Finset.range T, ∫ ω, ‖target (t + 1) ω - target t ω‖ ^ 2 ∂μ +
        6 * (T : ℝ) * δ ^ 2 + 2 * (T : ℝ) * b * σ ^ 2 := by
  let Eseq : ℕ → ℝ := fun t ↦ ∫ ω, ‖target t ω - emaIter b g z₀ t ω‖ ^ 2 ∂μ
  let Dseq : ℕ → ℝ := fun t ↦ ∫ ω, ‖target (t + 1) ω - target t ω‖ ^ 2 ∂μ
  have hET : 0 ≤ Eseq T := integral_nonneg fun _ ↦ sq_nonneg _
  have hb2 : 0 < b / 2 := by linarith
  have hb2_le : b / 2 ≤ 1 := by linarith
  have hstep : ∀ t < T,
      Eseq (t + 1) ≤ (1 - b / 2) * Eseq t + (9 / (2 * b)) * Dseq t +
        (3 * b * δ ^ 2 + b ^ 2 * σ ^ 2) := fun t ht ↦ by
    linarith [emaIter_integral_sq_error_le_of_bias hb₀ hb₁
      (emaIter_stronglyMeasurable_of_le b ht.le hz₀_meas hg_meas)
      (htarget_meas t ht)
      (emaIter_memLp_of_le b ht.le hz₀_L2 hg_L2)
      (htarget_L2 t ht.le) (htarget_L2 (t + 1) ht) (hg_L2 t ht) (hbias t ht) (hvar t ht)]
  refine (sum_succ_telescoping_contraction hb2 hb2_le hET hstep).trans_eq ?_
  field_simp [hb₀.ne']
  ring

end EmaTelescoping

/-! ### Nontrivial fair-coin and sharpness witnesses on `Bool` -/

section EmaWitnesses

private noncomputable def emaFairCoinFiltration :
    Filtration ℕ (inferInstance : MeasurableSpace Bool) where
  seq | 0 => ⊥ | _ + 1 => ⊤
  mono' i j hij := by cases i with | zero => exact bot_le | succ _ => cases j <;> [omega; rfl]
  le' _ _ _ := trivial

private noncomputable def emaFairCoinMeasure : Measure Bool :=
  (2⁻¹ : ℝ≥0∞) • Measure.dirac true + (2⁻¹ : ℝ≥0∞) • Measure.dirac false

private lemma isProbabilityMeasure_emaFairCoinMeasure :
    IsProbabilityMeasure emaFairCoinMeasure where
  measure_univ := by
    simp only [emaFairCoinMeasure, add_apply, smul_apply,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply,
      smul_eq_mul, mul_one]
    exact ENNReal.inv_two_add_inv_two

private lemma integral_emaFairCoinMeasure (f : Bool → ℝ) :
    ∫ b, f b ∂emaFairCoinMeasure = (1 / 2 : ℝ) * f true + (1 / 2 : ℝ) * f false := by
  rw [emaFairCoinMeasure, integral_add_measure
      (Integrable.smul_measure Integrable.of_finite (by simp))
      (Integrable.smul_measure Integrable.of_finite (by simp)),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
  norm_num [ENNReal.toReal_inv, smul_eq_mul]

private def emaRademacherGrad : ℕ → Bool → ℝ
  | 1, true => 1
  | 1, false => -1
  | _, _ => 0

private lemma emaRademacherGrad_condExp_zero (t : ℕ) :
    emaFairCoinMeasure[emaRademacherGrad (t + 1) | emaFairCoinFiltration t] =ᵐ[
      emaFairCoinMeasure] (0 : Bool → ℝ) := by
  let : IsProbabilityMeasure emaFairCoinMeasure := isProbabilityMeasure_emaFairCoinMeasure
  cases t with
  | zero =>
    change emaFairCoinMeasure[emaRademacherGrad 1 | ⊥] =ᵐ[emaFairCoinMeasure] 0
    rw [condExp_bot]
    exact ae_of_all _ fun _ ↦ by
      rw [integral_emaFairCoinMeasure]
      simp only [emaRademacherGrad, Pi.zero_apply]
      norm_num
  | succ m =>
    rw [show emaRademacherGrad (m + 2) = 0 by ext b; rfl, condExp_zero]

private lemma emaRademacherGrad_condVar_le (t : ℕ) :
    emaFairCoinMeasure[fun ω ↦
        ‖emaRademacherGrad (t + 1) ω -
          emaFairCoinMeasure[emaRademacherGrad (t + 1) | emaFairCoinFiltration t] ω‖ ^ 2 |
      emaFairCoinFiltration t] ≤ᵐ[emaFairCoinMeasure] fun _ ↦ (1 : ℝ) ^ 2 := by
  let : IsProbabilityMeasure emaFairCoinMeasure := isProbabilityMeasure_emaFairCoinMeasure
  have hcongr :
      emaFairCoinMeasure[fun ω ↦
          ‖emaRademacherGrad (t + 1) ω -
            emaFairCoinMeasure[emaRademacherGrad (t + 1) | emaFairCoinFiltration t] ω‖ ^ 2 |
        emaFairCoinFiltration t] =ᵐ[emaFairCoinMeasure]
        emaFairCoinMeasure[fun ω ↦ ‖emaRademacherGrad (t + 1) ω‖ ^ 2 |
          emaFairCoinFiltration t] := by
    refine condExp_congr_ae ?_
    filter_upwards [emaRademacherGrad_condExp_zero t] with ω hω
    rw [hω, Pi.zero_apply, sub_zero]
  cases t with
  | zero =>
    have hsq_one : (fun ω : Bool ↦ ‖emaRademacherGrad 1 ω‖ ^ 2) = fun _ ↦ (1 : ℝ) := by
      ext (_ | _) <;> simp [emaRademacherGrad]
    filter_upwards [hcongr] with ω hω
    rw [hω, hsq_one]
    change emaFairCoinMeasure[fun _ ↦ (1 : ℝ) | ⊥] ω ≤ (1 : ℝ) ^ 2
    rw [condExp_const bot_le]
    norm_num
  | succ m =>
    have hsq_zero : (fun ω : Bool ↦ ‖emaRademacherGrad (m + 2) ω‖ ^ 2) = 0 := by
      ext b; simp [emaRademacherGrad]
    filter_upwards [hcongr] with ω hω
    rw [hω, hsq_zero, condExp_zero]
    norm_num

private lemma emaRademacherGrad_memLp (t : ℕ) :
    MemLp (emaRademacherGrad (t + 1)) 2 emaFairCoinMeasure := by
  let : IsProbabilityMeasure emaFairCoinMeasure := isProbabilityMeasure_emaFairCoinMeasure
  refine MemLp.of_bound
    ((@Measurable.of_discrete Bool ℝ ⊤ _ _ _).aestronglyMeasurable) 1 (ae_of_all _ fun b ↦ ?_)
  cases t with
  | zero => cases b <;> simp [emaRademacherGrad]
  | succ m => simp [emaRademacherGrad]

/-- **Positive EMA variance-reduction witness on the fair-coin space over `Bool`:** with
`b = 1 / 2`, `z₀ = 0`, `target = 0`, and unit-variance Rademacher stochastic gradient `g 1 = ±1`,
all hypotheses of the unbiased EMA contraction and telescoping bounds hold with `σ = 1`, the raw
estimator has mean-square error `∫ ω, ‖target 1 ω - g 1 ω‖ ^ 2 ∂μ = 1`, and the EMA iterate
achieves strict fourfold variance reduction `∫ ω, ‖target 1 ω - emaIter b g z₀ 1 ω‖ ^ 2 ∂μ = 1 / 4`.
-/
theorem exists_nontrivial_emaIter_bool :
    ∃ (μ : Measure Bool) (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool))
      (g : ℕ → Bool → ℝ) (z₀ : Bool → ℝ) (target : ℕ → Bool → ℝ) (b : ℝ),
      IsProbabilityMeasure μ ∧
      0 < b ∧ b < 1 ∧
      StronglyAdapted ℱ (emaIter b g z₀) ∧
      (∀ t, StronglyMeasurable[ℱ t] (target t)) ∧
      (∀ t, MemLp (target t) 2 μ) ∧
      (∀ t, MemLp (g (t + 1)) 2 μ) ∧
      (∀ t, μ[g (t + 1) | ℱ t] =ᵐ[μ] target (t + 1)) ∧
      (∀ t, μ[fun ω ↦ ‖g (t + 1) ω - μ[g (t + 1) | ℱ t] ω‖ ^ 2 | ℱ t] ≤ᵐ[μ] fun _ ↦ (1 : ℝ) ^ 2) ∧
      g 1 true = 1 ∧ g 1 false = -1 ∧
      (∫ ω, ‖target 1 ω - g 1 ω‖ ^ 2 ∂μ) = 1 ∧
      (∫ ω, ‖target 1 ω - emaIter b g z₀ 1 ω‖ ^ 2 ∂μ) = 1 / 4 ∧
      (∫ ω, ‖target 1 ω - emaIter b g z₀ 1 ω‖ ^ 2 ∂μ) < ∫ ω, ‖target 1 ω - g 1 ω‖ ^ 2 ∂μ := by
  let : IsProbabilityMeasure emaFairCoinMeasure := isProbabilityMeasure_emaFairCoinMeasure
  let b : ℝ := 1 / 2
  let z₀ : Bool → ℝ := fun _ ↦ 0
  let target : ℕ → Bool → ℝ := fun _ _ ↦ 0
  have hadp : StronglyAdapted emaFairCoinFiltration (emaIter b emaRademacherGrad z₀) :=
    emaIter_stronglyAdapted b stronglyMeasurable_zero fun t ↦
      (@Measurable.of_discrete Bool ℝ ⊤ _ _ _).stronglyMeasurable
  have hraw : ∫ ω, ‖target 1 ω - emaRademacherGrad 1 ω‖ ^ 2 ∂emaFairCoinMeasure = 1 := by
    rw [integral_emaFairCoinMeasure]
    norm_num [target, emaRademacherGrad]
  have hema : ∫ ω, ‖target 1 ω - emaIter b emaRademacherGrad z₀ 1 ω‖ ^ 2 ∂emaFairCoinMeasure =
      1 / 4 := by
    rw [integral_emaFairCoinMeasure]
    norm_num [b, z₀, target, emaRademacherGrad]
  refine ⟨emaFairCoinMeasure, emaFairCoinFiltration, emaRademacherGrad, z₀, target, b,
    isProbabilityMeasure_emaFairCoinMeasure, by norm_num [b], by norm_num [b], hadp,
    fun _ ↦ stronglyMeasurable_zero, fun _ ↦ MemLp.zero, emaRademacherGrad_memLp,
    emaRademacherGrad_condExp_zero, emaRademacherGrad_condVar_le, rfl, rfl, hraw, hema, ?_⟩
  linarith

/-- **Sharpness of `b < 1` for variance reduction:** for every `b : ℝ` with `1 ≤ b` (including
`b = 1` and `b = 2`), the fair-coin Rademacher witness on `Bool` satisfies all unbiasedness and
unit conditional-variance (`σ = 1`) hypotheses with `z₀ = target = 0`, yet
`1 ^ 2 ≤ ∫ ω, ‖target 1 ω - emaIter b g z₀ 1 ω‖ ^ 2 ∂μ` (so no variance reduction below `σ ^ 2`
occurs; at `b = 1` error remains `1`, and for `b > 1` it amplifies to `b ^ 2 > 1`). -/
theorem not_emaIter_contract_of_one_le_b {b : ℝ} (hb : 1 ≤ b) :
    ∃ (μ : Measure Bool) (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool))
      (g : ℕ → Bool → ℝ) (z₀ : Bool → ℝ) (target : ℕ → Bool → ℝ),
      IsProbabilityMeasure μ ∧
      StronglyAdapted ℱ (emaIter b g z₀) ∧
      (∀ t, StronglyMeasurable[ℱ t] (target t)) ∧
      (∀ t, MemLp (target t) 2 μ) ∧
      (∀ t, MemLp (g (t + 1)) 2 μ) ∧
      (∀ t, μ[g (t + 1) | ℱ t] =ᵐ[μ] target (t + 1)) ∧
      (∀ t, μ[fun ω ↦ ‖g (t + 1) ω - μ[g (t + 1) | ℱ t] ω‖ ^ 2 | ℱ t] ≤ᵐ[μ] fun _ ↦ (1 : ℝ) ^ 2) ∧
      ∫ ω, ‖target 1 ω - emaIter b g z₀ 1 ω‖ ^ 2 ∂μ = b ^ 2 ∧
      ¬ (∫ ω, ‖target 1 ω - emaIter b g z₀ 1 ω‖ ^ 2 ∂μ < (1 : ℝ) ^ 2) := by
  let : IsProbabilityMeasure emaFairCoinMeasure := isProbabilityMeasure_emaFairCoinMeasure
  let z₀ : Bool → ℝ := fun _ ↦ 0
  let target : ℕ → Bool → ℝ := fun _ _ ↦ 0
  have hadp : StronglyAdapted emaFairCoinFiltration (emaIter b emaRademacherGrad z₀) :=
    emaIter_stronglyAdapted b stronglyMeasurable_zero fun t ↦
      (@Measurable.of_discrete Bool ℝ ⊤ _ _ _).stronglyMeasurable
  have hema : ∫ ω, ‖target 1 ω - emaIter b emaRademacherGrad z₀ 1 ω‖ ^ 2 ∂emaFairCoinMeasure =
      b ^ 2 := by
    rw [integral_emaFairCoinMeasure]
    simp only [emaIter_succ, emaIter_zero, target, z₀, emaRademacherGrad, smul_eq_mul, mul_zero,
      zero_add, zero_sub, norm_neg, Real.norm_eq_abs, mul_one, mul_neg, neg_neg, sq_abs]
    ring
  refine ⟨emaFairCoinMeasure, emaFairCoinFiltration, emaRademacherGrad, z₀, target,
    isProbabilityMeasure_emaFairCoinMeasure, hadp, fun _ ↦ stronglyMeasurable_zero,
    fun _ ↦ MemLp.zero, emaRademacherGrad_memLp, emaRademacherGrad_condExp_zero,
    emaRademacherGrad_condVar_le, hema, ?_⟩
  rw [hema]
  nlinarith

/-- **Sharpness of `b ≤ 1` for the one-step and finite-horizon bounds:** for every `b : ℝ` with
`1 < b` (for example `b = 2`), with noiseless `g = 0`, `target = 0`, and `z₀ = 1` on the fair-coin
space over `Bool`, all unbiasedness and `σ = 0`, `δ = 0` hypotheses hold, yet the one-step
unbiased contraction bound fails (`1 - b < (1 - b) ^ 2`); moreover, for `2 ≤ b` (including
`b = 2`), both the one-step biased bound and the `T = 2` finite-horizon sum bounds fail. -/
theorem not_emaIter_step_bound_of_one_lt_b {b : ℝ} (hb : 1 < b) :
    ∃ (μ : Measure Bool) (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool))
      (g : ℕ → Bool → ℝ) (z₀ : Bool → ℝ) (target : ℕ → Bool → ℝ),
      IsProbabilityMeasure μ ∧
      StronglyAdapted ℱ (emaIter b g z₀) ∧
      (∀ t, StronglyMeasurable[ℱ t] (target t)) ∧
      (∀ t, MemLp (target t) 2 μ) ∧
      (∀ t, MemLp (g (t + 1)) 2 μ) ∧
      (∀ t, μ[g (t + 1) | ℱ t] =ᵐ[μ] target (t + 1)) ∧
      (∀ t, ∫ ω, ‖g (t + 1) ω - μ[g (t + 1) | ℱ t] ω‖ ^ 2 ∂μ ≤ (0 : ℝ) ^ 2) ∧
      ¬ (∫ ω, ‖target 1 ω - emaIter b g z₀ 1 ω‖ ^ 2 ∂μ ≤
        (1 - b) * ∫ ω, ‖target 0 ω - emaIter b g z₀ 0 ω‖ ^ 2 ∂μ +
          (1 / b) * ∫ ω, ‖target 1 ω - target 0 ω‖ ^ 2 ∂μ + b ^ 2 * (0 : ℝ) ^ 2) ∧
      (2 ≤ b →
        ¬ (∫ ω, ‖target 1 ω - emaIter b g z₀ 1 ω‖ ^ 2 ∂μ ≤
          (1 - b / 2) * ∫ ω, ‖target 0 ω - emaIter b g z₀ 0 ω‖ ^ 2 ∂μ +
            (9 / (2 * b)) * ∫ ω, ‖target 1 ω - target 0 ω‖ ^ 2 ∂μ +
            3 * b * (0 : ℝ) ^ 2 + b ^ 2 * (0 : ℝ) ^ 2) ∧
        ¬ (∑ t ∈ Finset.range 2, ∫ ω, ‖target t ω - emaIter b g z₀ t ω‖ ^ 2 ∂μ ≤
          (1 / b) * ∫ ω, ‖target 0 ω - emaIter b g z₀ 0 ω‖ ^ 2 ∂μ +
            (1 / b ^ 2) * ∑ t ∈ Finset.range 2, ∫ ω, ‖target (t + 1) ω - target t ω‖ ^ 2 ∂μ +
            (2 : ℝ) * b * (0 : ℝ) ^ 2)) := by
  let : IsProbabilityMeasure emaFairCoinMeasure := isProbabilityMeasure_emaFairCoinMeasure
  let g : ℕ → Bool → ℝ := fun _ _ ↦ 0
  let z₀ : Bool → ℝ := fun _ ↦ 1
  let target : ℕ → Bool → ℝ := fun _ _ ↦ 0
  have hadp : StronglyAdapted emaFairCoinFiltration (emaIter b g z₀) :=
    emaIter_stronglyAdapted b stronglyMeasurable_const fun _ ↦ stronglyMeasurable_zero
  have hE0 : ∫ ω, ‖target 0 ω - emaIter b g z₀ 0 ω‖ ^ 2 ∂emaFairCoinMeasure = 1 := by
    rw [integral_emaFairCoinMeasure]
    norm_num [target, z₀]
  have hE1 : ∫ ω, ‖target 1 ω - emaIter b g z₀ 1 ω‖ ^ 2 ∂emaFairCoinMeasure = (1 - b) ^ 2 := by
    rw [integral_emaFairCoinMeasure]
    simp only [emaIter_succ, emaIter_zero, target, z₀, g, smul_eq_mul, mul_one, mul_zero,
      add_zero, zero_sub, norm_neg, Real.norm_eq_abs, sq_abs]
    ring
  have hD0 : ∫ ω, ‖target 1 ω - target 0 ω‖ ^ 2 ∂emaFairCoinMeasure = 0 := by
    rw [integral_emaFairCoinMeasure]; norm_num [target]
  have hDsum : ∑ t ∈ Finset.range 2,
      ∫ ω, ‖target (t + 1) ω - target t ω‖ ^ 2 ∂emaFairCoinMeasure = 0 := by
    simp [target]
  refine ⟨emaFairCoinMeasure, emaFairCoinFiltration, g, z₀, target,
    isProbabilityMeasure_emaFairCoinMeasure, hadp, fun _ ↦ stronglyMeasurable_zero,
    fun _ ↦ MemLp.zero, fun _ ↦ MemLp.zero, fun _ ↦ by simp [g, target],
    fun _ ↦ by simp [g], ?_, ?_⟩
  · rw [hE1, hE0, hD0]
    nlinarith
  · intro hb2
    constructor
    · rw [hE1, hE0, hD0]
      nlinarith
    · rw [Finset.sum_range_succ, Finset.sum_range_one, hE0, hE1, hDsum]
      have h1b : (1 : ℝ) ≤ (1 - b) ^ 2 := by nlinarith
      have hinv : 1 / b ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hb2
      nlinarith

/-- **Sharpness of `0 < b` at `b = 0`:** at `b = 0`, `emaIter 0 g z₀` ignores all updates `g`
and stays frozen at `z₀`; with `z₀ = 0`, `target 0 = 0`, `target 1 = 1`, and noiseless `g 1 = 1`
(`σ = 0`), the Lean one-step inequality fails because `1 / 0 = 0` gives `0 < 1`. -/
theorem not_emaIter_step_bound_at_zero :
    ∃ (μ : Measure Bool) (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool))
      (g : ℕ → Bool → ℝ) (z₀ : Bool → ℝ) (target : ℕ → Bool → ℝ),
      IsProbabilityMeasure μ ∧
      StronglyAdapted ℱ (emaIter 0 g z₀) ∧
      (∀ t, StronglyMeasurable[ℱ t] (target t)) ∧
      (∀ t, MemLp (target t) 2 μ) ∧
      (∀ t, MemLp (g (t + 1)) 2 μ) ∧
      (∀ t, μ[g (t + 1) | ℱ t] =ᵐ[μ] target (t + 1)) ∧
      (∀ t, ∫ ω, ‖g (t + 1) ω - μ[g (t + 1) | ℱ t] ω‖ ^ 2 ∂μ ≤ (0 : ℝ) ^ 2) ∧
      ¬ (∫ ω, ‖target 1 ω - emaIter 0 g z₀ 1 ω‖ ^ 2 ∂μ ≤
        (1 - 0) * ∫ ω, ‖target 0 ω - emaIter 0 g z₀ 0 ω‖ ^ 2 ∂μ +
          (1 / (0 : ℝ)) * ∫ ω, ‖target 1 ω - target 0 ω‖ ^ 2 ∂μ + (0 : ℝ) ^ 2 * (0 : ℝ) ^ 2) := by
  let : IsProbabilityMeasure emaFairCoinMeasure := isProbabilityMeasure_emaFairCoinMeasure
  let z₀ : Bool → ℝ := fun _ ↦ 0
  let target : ℕ → Bool → ℝ := fun t _ ↦ if t = 0 then 0 else 1
  let g : ℕ → Bool → ℝ := fun _ _ ↦ 1
  have hadp : StronglyAdapted emaFairCoinFiltration (emaIter 0 g z₀) :=
    emaIter_stronglyAdapted 0 stronglyMeasurable_zero fun _ ↦ stronglyMeasurable_const
  have hunb : ∀ t, emaFairCoinMeasure[g (t + 1) | emaFairCoinFiltration t] =ᵐ[emaFairCoinMeasure]
      target (t + 1) := fun t ↦ by
    have hgt : g (t + 1) = target (t + 1) := by ext b; simp [g, target]
    rw [hgt]
    exact EventuallyEq.of_eq (condExp_const (emaFairCoinFiltration.le t) (1 : ℝ))
  have hvar : ∀ t,
      ∫ ω, ‖g (t + 1) ω - emaFairCoinMeasure[g (t + 1) | emaFairCoinFiltration t] ω‖ ^ 2
        ∂emaFairCoinMeasure ≤ (0 : ℝ) ^ 2 := fun t ↦ by
    have hcond : emaFairCoinMeasure[g (t + 1) | emaFairCoinFiltration t] = fun _ ↦ (1 : ℝ) := by
      change emaFairCoinMeasure[fun _ ↦ (1 : ℝ) | emaFairCoinFiltration t] = _
      exact condExp_const (emaFairCoinFiltration.le t) (1 : ℝ)
    simp [g, hcond]
  refine ⟨emaFairCoinMeasure, emaFairCoinFiltration, g, z₀, target,
    isProbabilityMeasure_emaFairCoinMeasure, hadp, fun _ ↦ stronglyMeasurable_const,
    fun t ↦ memLp_const (if t = 0 then (0 : ℝ) else 1), fun _ ↦ memLp_const (1 : ℝ),
    hunb, hvar, ?_⟩
  rw [integral_emaFairCoinMeasure, integral_emaFairCoinMeasure, integral_emaFairCoinMeasure]
  norm_num [z₀, target, g]

end EmaWitnesses

end ProbabilityTheory
