module

public import PaperLib.Probability.LongRangeDependence.StationaryGaussian
public import PaperLib.Probability.StochasticProcess.FractionalBrownian

/-!
# Discrete Quadratic Variation of Fractional Brownian Motion

Normalized discrete quadratic variation of fractional Brownian motion `B : ℝ≥0 → Ω → ℝ` on
uniform dyadic-like partitions `{0, 1/n, ..., 1}`, variance lower bounds via the bivariate Hermite
chaos identity (`ProbabilityTheory.integral_hermite_mul_two`), standardization to mean `0` and
variance `1`, and the four-regime Berry–Esseen convergence rate function `fbmQuadVarRate` for
`0 < H ≤ 3 / 4`.

## Main declarations

* `ProbabilityTheory.fbmQuadVar` (`_def`, `_apply`, `_zero`, `_nonneg`): uncentered discrete
  quadratic variation `S_n = ∑_{k < n} (B ((k + 1) / n) - B (k / n)) ^ 2`.
* `ProbabilityTheory.fbmQuadVarCentered` (`_def`, `_apply`, `_zero`, `_eq_sum`,
  `_eq_sum_hermite`): rescaled centered quadratic variation `n ^ (2 * H) * S_n - n`.
* `ProbabilityTheory.fbmQuadVarStdDev` (`_def`, `_apply`, `_zero`, `_nonneg`, `_sq`): standard
  deviation `σ_n = √(Var[fbmQuadVarCentered B H n; P])`.
* `ProbabilityTheory.fbmQuadVarNormalized` (`_def`, `_apply`, `_zero`): standardized statistic
  `F_n = fbmQuadVarCentered B H n / σ_n`.
* `ProbabilityTheory.fbmQuadVarRate` (`_def`, `_apply`, `_of_lt_five_eighths`, `_five_eighths`,
  `_of_five_eighths_lt_of_lt_three_quarters`, `_three_quarters`, `_of_nonpos`,
  `_of_three_quarters_lt`, `_nonneg`, `_pos`): four-regime Berry–Esseen rate `A_n` for
  `0 < H < 5 / 8`, `H = 5 / 8`, `5 / 8 < H < 3 / 4`, and `H = 3 / 4`.
* `ProbabilityTheory.isStationaryCenteredGaussianSeq_fbmScaledIncrement`,
  `ProbabilityTheory.aemeasurable_fbmQuadVar`, `ProbabilityTheory.aemeasurable_fbmQuadVarCentered`,
  `ProbabilityTheory.memLp_fbmQuadVarCentered`,
  `ProbabilityTheory.integral_fbmQuadVarCentered_eq_zero`,
  `ProbabilityTheory.variance_fbmQuadVarCentered_eq_hermitePartialSumVar`,
  `ProbabilityTheory.two_mul_le_variance_fbmQuadVarCentered`,
  `ProbabilityTheory.fbmQuadVarStdDev_pos`,
  `ProbabilityTheory.aemeasurable_fbmQuadVarNormalized`,
  `ProbabilityTheory.memLp_fbmQuadVarNormalized`,
  `ProbabilityTheory.integral_fbmQuadVarNormalized_eq_zero`,
  `ProbabilityTheory.variance_fbmQuadVarNormalized_eq_one`: unconditional integrability, centering,
  Hermite variance lower bound `2 * n ≤ Var[...]`, positivity of `σ_n`, and unit-variance
  normalization for any fractional Brownian motion.
* `ProbabilityTheory.exists_nontrivial_fbmQuadVarNormalized`,
  `ProbabilityTheory.fbmQuadVarStdDev_zero_process`,
  `ProbabilityTheory.fbmQuadVarRate_sharpness_witnesses`: `[Nontrivial]` positive and sharpness
  witnesses.
-/

@[expose] public section

open Filter Finset MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Real Topology

namespace ProbabilityTheory

/-! ### 1. Discrete Quadratic Variation, Standardization, and Rate Function -/

section Definitions

variable {Ω : Type*}

/-- Discrete quadratic variation `S_n = ∑_{k < n} (B ((k + 1) / n) - B (k / n)) ^ 2` of a
process `B : ℝ≥0 → Ω → ℝ` on the uniform partition of `[0, 1]` into `n` subintervals. -/
noncomputable def fbmQuadVar (B : ℝ≥0 → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  ∑ k ∈ Finset.range n,
    (B (((k : ℝ≥0) + 1) / (n : ℝ≥0)) ω - B ((k : ℝ≥0) / (n : ℝ≥0)) ω) ^ 2

/-- Definitional expansion of `ProbabilityTheory.fbmQuadVar`. -/
theorem fbmQuadVar_def (B : ℝ≥0 → Ω → ℝ) (n : ℕ) :
    fbmQuadVar B n = fun ω : Ω ↦
      ∑ k ∈ Finset.range n,
        (B (((k : ℝ≥0) + 1) / (n : ℝ≥0)) ω - B ((k : ℝ≥0) / (n : ℝ≥0)) ω) ^ 2 := rfl

/-- Pointwise evaluation formula for `ProbabilityTheory.fbmQuadVar`. -/
@[simp, grind =]
theorem fbmQuadVar_apply (B : ℝ≥0 → Ω → ℝ) (n : ℕ) (ω : Ω) :
    fbmQuadVar B n ω =
      ∑ k ∈ Finset.range n,
        (B (((k : ℝ≥0) + 1) / (n : ℝ≥0)) ω - B ((k : ℝ≥0) / (n : ℝ≥0)) ω) ^ 2 := rfl

/-- At `n = 0`, `fbmQuadVar B 0 ω = 0`. -/
theorem fbmQuadVar_zero (B : ℝ≥0 → Ω → ℝ) (ω : Ω) : fbmQuadVar B 0 ω = 0 := by
  simp [fbmQuadVar_apply]

/-- `fbmQuadVar B n ω` is everywhere nonnegative. -/
theorem fbmQuadVar_nonneg (B : ℝ≥0 → Ω → ℝ) (n : ℕ) (ω : Ω) : 0 ≤ fbmQuadVar B n ω :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Rescaled centered quadratic variation `n ^ (2 * H) * fbmQuadVar B n ω - n`. -/
noncomputable def fbmQuadVarCentered (B : ℝ≥0 → Ω → ℝ) (H : ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  (n : ℝ) ^ (2 * H) * fbmQuadVar B n ω - (n : ℝ)

/-- Definitional expansion of `ProbabilityTheory.fbmQuadVarCentered`. -/
theorem fbmQuadVarCentered_def (B : ℝ≥0 → Ω → ℝ) (H : ℝ) (n : ℕ) :
    fbmQuadVarCentered B H n = fun ω : Ω ↦
      (n : ℝ) ^ (2 * H) * fbmQuadVar B n ω - (n : ℝ) := rfl

/-- Pointwise evaluation formula for `ProbabilityTheory.fbmQuadVarCentered`. -/
@[simp, grind =]
theorem fbmQuadVarCentered_apply (B : ℝ≥0 → Ω → ℝ) (H : ℝ) (n : ℕ) (ω : Ω) :
    fbmQuadVarCentered B H n ω = (n : ℝ) ^ (2 * H) * fbmQuadVar B n ω - (n : ℝ) := rfl

/-- At `n = 0`, `fbmQuadVarCentered B H 0 ω = 0`. -/
theorem fbmQuadVarCentered_zero (B : ℝ≥0 → Ω → ℝ) (H : ℝ) (ω : Ω) :
    fbmQuadVarCentered B H 0 ω = 0 := by
  simp [fbmQuadVarCentered_apply]

/-- For `1 ≤ n`, `fbmQuadVarCentered B H n ω` equals
`n ^ (2 * H) * ∑_{k < n} ((B ((k + 1) / n) ω - B (k / n) ω) ^ 2 - n ^ (-(2 * H)))`. -/
theorem fbmQuadVarCentered_eq_sum (B : ℝ≥0 → Ω → ℝ) (H : ℝ) {n : ℕ} (hn : 1 ≤ n) (ω : Ω) :
    fbmQuadVarCentered B H n ω =
      (n : ℝ) ^ (2 * H) * ∑ k ∈ Finset.range n,
        ((B (((k : ℝ≥0) + 1) / (n : ℝ≥0)) ω - B ((k : ℝ≥0) / (n : ℝ≥0)) ω) ^ 2 -
          (n : ℝ) ^ (-(2 * H))) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [fbmQuadVarCentered_apply, fbmQuadVar_apply, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul, mul_sub, ← mul_assoc, mul_comm ((n : ℝ) ^ (2 * H)) (n : ℝ),
    mul_assoc, ← Real.rpow_add hn_pos, add_neg_cancel, Real.rpow_zero, mul_one]

/-- Exact representation of `fbmQuadVarCentered B H n ω` as a degree-2 Hermite partial sum of the
rescaled increments `n ^ H * (B ((k + 1) / n) ω - B (k / n) ω)`. -/
theorem fbmQuadVarCentered_eq_sum_hermite (B : ℝ≥0 → Ω → ℝ) (H : ℝ) (n : ℕ) (ω : Ω) :
    fbmQuadVarCentered B H n ω =
      ∑ k ∈ Finset.range n, Polynomial.aeval
        ((n : ℝ) ^ H * (B (((k : ℝ≥0) + 1) / (n : ℝ≥0)) ω - B ((k : ℝ≥0) / (n : ℝ≥0)) ω))
        (Polynomial.hermite 2) := by
  have hpow : ((n : ℝ) ^ H) ^ 2 = (n : ℝ) ^ (2 * H) := by
    rw [← Real.rpow_natCast ((n : ℝ) ^ H) 2, ← Real.rpow_mul (Nat.cast_nonneg n)]
    congr 1; ring
  have hterm : ∀ k : ℕ, Polynomial.aeval
      ((n : ℝ) ^ H * (B (((k : ℝ≥0) + 1) / (n : ℝ≥0)) ω - B ((k : ℝ≥0) / (n : ℝ≥0)) ω))
      (Polynomial.hermite 2) =
      (n : ℝ) ^ (2 * H) *
        (B (((k : ℝ≥0) + 1) / (n : ℝ≥0)) ω - B ((k : ℝ≥0) / (n : ℝ≥0)) ω) ^ 2 - 1 := fun k ↦ by
    have h2 : ∀ z : ℝ, Polynomial.aeval z (Polynomial.hermite 2) = z ^ 2 - 1 := fun z ↦ by
      simp [Polynomial.hermite_succ]; ring
    rw [h2, mul_pow, hpow]
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    mul_one, ← Finset.mul_sum, fbmQuadVarCentered_apply, fbmQuadVar_apply]

/-- Standard deviation `σ_n = √(Var[fbmQuadVarCentered B H n; P])` of the centered quadratic
variation. -/
noncomputable def fbmQuadVarStdDev {mΩ : MeasurableSpace Ω} (B : ℝ≥0 → Ω → ℝ) (H : ℝ) (n : ℕ)
    (P : Measure Ω) : ℝ :=
  Real.sqrt (Var[fbmQuadVarCentered B H n; P])

/-- Definitional expansion of `ProbabilityTheory.fbmQuadVarStdDev`. -/
theorem fbmQuadVarStdDev_def {mΩ : MeasurableSpace Ω} (B : ℝ≥0 → Ω → ℝ) (H : ℝ) (n : ℕ)
    (P : Measure Ω) :
    fbmQuadVarStdDev B H n P = Real.sqrt (Var[fbmQuadVarCentered B H n; P]) := rfl

/-- Pointwise evaluation formula for `ProbabilityTheory.fbmQuadVarStdDev`. -/
@[simp, grind =]
theorem fbmQuadVarStdDev_apply {mΩ : MeasurableSpace Ω} (B : ℝ≥0 → Ω → ℝ) (H : ℝ) (n : ℕ)
    (P : Measure Ω) :
    fbmQuadVarStdDev B H n P = Real.sqrt (Var[fbmQuadVarCentered B H n; P]) := rfl

/-- At `n = 0`, `fbmQuadVarStdDev B H 0 P = 0`. -/
theorem fbmQuadVarStdDev_zero {mΩ : MeasurableSpace Ω} (B : ℝ≥0 → Ω → ℝ) (H : ℝ)
    (P : Measure Ω) :
    fbmQuadVarStdDev B H 0 P = 0 := by
  have h0 : fbmQuadVarCentered B H 0 = 0 := funext (fbmQuadVarCentered_zero B H)
  simp [fbmQuadVarStdDev_apply, h0]

/-- `fbmQuadVarStdDev B H n P` is always nonnegative. -/
theorem fbmQuadVarStdDev_nonneg {mΩ : MeasurableSpace Ω} (B : ℝ≥0 → Ω → ℝ) (H : ℝ) (n : ℕ)
    (P : Measure Ω) :
    0 ≤ fbmQuadVarStdDev B H n P :=
  Real.sqrt_nonneg _

/-- Squaring `fbmQuadVarStdDev B H n P` recovers `Var[fbmQuadVarCentered B H n; P]`. -/
theorem fbmQuadVarStdDev_sq {mΩ : MeasurableSpace Ω} (B : ℝ≥0 → Ω → ℝ) (H : ℝ) (n : ℕ)
    (P : Measure Ω) :
    (fbmQuadVarStdDev B H n P) ^ 2 = Var[fbmQuadVarCentered B H n; P] :=
  Real.sq_sqrt (variance_nonneg _ P)

/-- Normalized discrete quadratic variation `F_n = fbmQuadVarCentered B H n ω / σ_n`. -/
noncomputable def fbmQuadVarNormalized {mΩ : MeasurableSpace Ω} (B : ℝ≥0 → Ω → ℝ) (H : ℝ) (n : ℕ)
    (P : Measure Ω) (ω : Ω) : ℝ :=
  fbmQuadVarCentered B H n ω / fbmQuadVarStdDev B H n P

/-- Definitional expansion of `ProbabilityTheory.fbmQuadVarNormalized`. -/
theorem fbmQuadVarNormalized_def {mΩ : MeasurableSpace Ω} (B : ℝ≥0 → Ω → ℝ) (H : ℝ) (n : ℕ)
    (P : Measure Ω) :
    fbmQuadVarNormalized B H n P = fun ω : Ω ↦
      fbmQuadVarCentered B H n ω / fbmQuadVarStdDev B H n P := rfl

/-- Pointwise evaluation formula for `ProbabilityTheory.fbmQuadVarNormalized`. -/
@[simp, grind =]
theorem fbmQuadVarNormalized_apply {mΩ : MeasurableSpace Ω} (B : ℝ≥0 → Ω → ℝ) (H : ℝ) (n : ℕ)
    (P : Measure Ω) (ω : Ω) :
    fbmQuadVarNormalized B H n P ω = fbmQuadVarCentered B H n ω / fbmQuadVarStdDev B H n P := rfl

/-- At `n = 0`, `fbmQuadVarNormalized B H 0 P ω = 0`. -/
theorem fbmQuadVarNormalized_zero {mΩ : MeasurableSpace Ω} (B : ℝ≥0 → Ω → ℝ) (H : ℝ)
    (P : Measure Ω) (ω : Ω) :
    fbmQuadVarNormalized B H 0 P ω = 0 := by
  simp [fbmQuadVarNormalized_apply]

end Definitions

section RateFunction

/-- Four-regime Berry–Esseen convergence rate `A_n` for the normalized discrete quadratic variation
of fractional Brownian motion with Hurst parameter `H ∈ (0, 3 / 4]`:
`c / √n` for `0 < H < 5 / 8`, `c * (log n)^(3 / 2) / √n` for `H = 5 / 8`,
`c / n^(3 - 4 * H)` for `5 / 8 < H < 3 / 4`, `c / log n` for `H = 3 / 4`, and `0` outside
`0 < H ≤ 3 / 4`. -/
noncomputable def fbmQuadVarRate (c H : ℝ) (n : ℕ) : ℝ :=
  c *
    if 0 < H ∧ H < 5 / 8 then 1 / Real.sqrt n
    else if H = 5 / 8 then (Real.log n) ^ ((3 : ℝ) / 2) / Real.sqrt n
    else if 5 / 8 < H ∧ H < 3 / 4 then 1 / (n : ℝ) ^ (3 - 4 * H)
    else if H = 3 / 4 then 1 / Real.log n
    else 0

/-- Definitional expansion of `ProbabilityTheory.fbmQuadVarRate`. -/
theorem fbmQuadVarRate_def (c H : ℝ) :
    fbmQuadVarRate c H = fun n : ℕ ↦
      c *
        if 0 < H ∧ H < 5 / 8 then 1 / Real.sqrt n
        else if H = 5 / 8 then (Real.log n) ^ ((3 : ℝ) / 2) / Real.sqrt n
        else if 5 / 8 < H ∧ H < 3 / 4 then 1 / (n : ℝ) ^ (3 - 4 * H)
        else if H = 3 / 4 then 1 / Real.log n
        else 0 := rfl

/-- Pointwise evaluation formula for `ProbabilityTheory.fbmQuadVarRate`. -/
@[simp, grind =]
theorem fbmQuadVarRate_apply (c H : ℝ) (n : ℕ) :
    fbmQuadVarRate c H n =
      c *
        if 0 < H ∧ H < 5 / 8 then 1 / Real.sqrt n
        else if H = 5 / 8 then (Real.log n) ^ ((3 : ℝ) / 2) / Real.sqrt n
        else if 5 / 8 < H ∧ H < 3 / 4 then 1 / (n : ℝ) ^ (3 - 4 * H)
        else if H = 3 / 4 then 1 / Real.log n
        else 0 := rfl

/-- In the regime `0 < H < 5 / 8`, `fbmQuadVarRate c H n = c * (1 / √n)`. -/
theorem fbmQuadVarRate_of_lt_five_eighths (c : ℝ) {H : ℝ} (hH0 : 0 < H) (hH : H < 5 / 8)
    (n : ℕ) :
    fbmQuadVarRate c H n = c * (1 / Real.sqrt n) := by
  rw [fbmQuadVarRate_apply, ite_eq_left ⟨hH0, hH⟩]

/-- At the critical boundary `H = 5 / 8`, `fbmQuadVarRate c (5 / 8) n = c * ((log n)^(3/2) / √n)`.
-/
theorem fbmQuadVarRate_five_eighths (c : ℝ) (n : ℕ) :
    fbmQuadVarRate c (5 / 8) n = c * ((Real.log n) ^ ((3 : ℝ) / 2) / Real.sqrt n) := by
  rw [fbmQuadVarRate_apply, ite_eq_right (fun h ↦ by norm_num at h), ite_eq_left rfl]

/-- In the regime `5 / 8 < H < 3 / 4`, `fbmQuadVarRate c H n = c * (1 / n ^ (3 - 4 * H))`. -/
theorem fbmQuadVarRate_of_five_eighths_lt_of_lt_three_quarters (c : ℝ) {H : ℝ}
    (hH1 : 5 / 8 < H) (hH2 : H < 3 / 4) (n : ℕ) :
    fbmQuadVarRate c H n = c * (1 / (n : ℝ) ^ (3 - 4 * H)) := by
  rw [fbmQuadVarRate_apply, ite_eq_right (fun h ↦ by linarith), ite_eq_right hH1.ne',
    ite_eq_left ⟨hH1, hH2⟩]

/-- At the endpoint `H = 3 / 4`, `fbmQuadVarRate c (3 / 4) n = c * (1 / log n)`. -/
theorem fbmQuadVarRate_three_quarters (c : ℝ) (n : ℕ) :
    fbmQuadVarRate c (3 / 4) n = c * (1 / Real.log n) := by
  rw [fbmQuadVarRate_apply, ite_eq_right (fun h ↦ by norm_num at h),
    ite_eq_right (fun h ↦ by norm_num at h), ite_eq_right (fun h ↦ by norm_num at h),
    ite_eq_left rfl]

/-- Outside `0 < H`, `fbmQuadVarRate c H n` vanishes. -/
theorem fbmQuadVarRate_of_nonpos (c : ℝ) {H : ℝ} (hH : H ≤ 0) (n : ℕ) :
    fbmQuadVarRate c H n = 0 := by
  rw [fbmQuadVarRate_apply, ite_eq_right (fun h ↦ by linarith),
    ite_eq_right (fun h ↦ by linarith), ite_eq_right (fun h ↦ by linarith),
    ite_eq_right (fun h ↦ by linarith), mul_zero]

/-- Above `H = 3 / 4`, `fbmQuadVarRate c H n` vanishes. -/
theorem fbmQuadVarRate_of_three_quarters_lt (c : ℝ) {H : ℝ} (hH : 3 / 4 < H) (n : ℕ) :
    fbmQuadVarRate c H n = 0 := by
  rw [fbmQuadVarRate_apply, ite_eq_right (fun h ↦ by linarith),
    ite_eq_right (fun h ↦ by linarith), ite_eq_right (fun h ↦ by linarith),
    ite_eq_right hH.ne', mul_zero]

/-- For every `0 ≤ c`, `fbmQuadVarRate c H n` is nonnegative. -/
theorem fbmQuadVarRate_nonneg {c : ℝ} (hc : 0 ≤ c) (H : ℝ) (n : ℕ) :
    0 ≤ fbmQuadVarRate c H n := by
  rw [fbmQuadVarRate_apply]
  refine mul_nonneg hc ?_
  split_ifs
  · exact div_nonneg zero_le_one (Real.sqrt_nonneg _)
  · exact div_nonneg (Real.rpow_nonneg (Real.log_natCast_nonneg n) _) (Real.sqrt_nonneg _)
  · exact div_nonneg zero_le_one (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  · exact div_nonneg zero_le_one (Real.log_natCast_nonneg n)
  · exact le_rfl

/-- Positivity of `fbmQuadVarRate c H n` for `0 < c`, `0 < H ≤ 3 / 4`, and `2 ≤ n`. -/
theorem fbmQuadVarRate_pos {c H : ℝ} (hc : 0 < c) (hH0 : 0 < H) (hH1 : H ≤ 3 / 4)
    {n : ℕ} (hn : 2 ≤ n) :
    0 < fbmQuadVarRate c H n := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hlog_pos : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  rcases lt_trichotomy H (5 / 8) with hlt | rfl | hgt
  · rw [fbmQuadVarRate_of_lt_five_eighths c hH0 hlt]
    exact mul_pos hc (one_div_pos.mpr hsqrt_pos)
  · rw [fbmQuadVarRate_five_eighths]
    exact mul_pos hc (div_pos (Real.rpow_pos_of_pos hlog_pos _) hsqrt_pos)
  · rcases hH1.eq_or_lt with rfl | hlt2
    · rw [fbmQuadVarRate_three_quarters]
      exact mul_pos hc (one_div_pos.mpr hlog_pos)
    · rw [fbmQuadVarRate_of_five_eighths_lt_of_lt_three_quarters c hgt hlt2]
      exact mul_pos hc (one_div_pos.mpr (Real.rpow_pos_of_pos hn_pos _))

end RateFunction

/-! ### 2. Distributional Laws, Hermite Variance Lower Bound, and Standardization -/

section MomentsAndStandardization

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {H : ℝ} {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}

private lemma fbmCov_div_nat (H : ℝ) {n : ℕ} (hn : 1 ≤ n) (a b : ℕ) :
    fbmCov H ((a : ℝ≥0) / (n : ℝ≥0)) ((b : ℝ≥0) / (n : ℝ≥0)) =
      (n : ℝ) ^ (-(2 * H)) * fbmCov H (a : ℝ≥0) (b : ℝ≥0) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have habs_div : |((b : ℝ) / (n : ℝ)) - ((a : ℝ) / (n : ℝ))| = |(b : ℝ) - (a : ℝ)| / (n : ℝ) := by
    rw [← sub_div, abs_div, abs_of_pos hn_pos]
  simp only [fbmCov_apply, NNReal.coe_div, NNReal.coe_natCast, habs_div]
  rw [Real.div_rpow (Nat.cast_nonneg a) hn_pos.le, Real.div_rpow (Nat.cast_nonneg b) hn_pos.le,
    Real.div_rpow (abs_nonneg _) hn_pos.le]
  have hrpow : ((n : ℝ) ^ (2 * H))⁻¹ = (n : ℝ) ^ (-(2 * H)) :=
    (Real.rpow_neg hn_pos.le (2 * H)).symm
  simp only [div_eq_mul_inv, hrpow]
  ring

private lemma hasGaussianLaw_scaledIncrement (hB : IsFractionalBrownianMotion H B P)
    (H' : ℝ) (n : ℕ) {k : ℕ} (idx : Fin k → ℕ) :
    HasGaussianLaw (fun ω (t : Fin k) ↦
      (n : ℝ) ^ H' *
        (B (((idx t : ℝ≥0) + 1) / (n : ℝ≥0)) ω - B ((idx t : ℝ≥0) / (n : ℝ≥0)) ω)) P := by
  classical
  let s : Fin k → ℝ≥0 := fun t ↦ ((idx t : ℝ≥0) + 1) / (n : ℝ≥0)
  let u : Fin k → ℝ≥0 := fun t ↦ (idx t : ℝ≥0) / (n : ℝ≥0)
  let I : Finset ℝ≥0 := Finset.univ.image s ∪ Finset.univ.image u
  have hsI : ∀ t, s t ∈ I := fun t ↦
    Finset.mem_union_left _ (Finset.mem_image_of_mem _ (mem_univ t))
  have huI : ∀ t, u t ∈ I := fun t ↦
    Finset.mem_union_right _ (Finset.mem_image_of_mem _ (mem_univ t))
  let L : (I → ℝ) →L[ℝ] (Fin k → ℝ) :=
    ContinuousLinearMap.pi fun t : Fin k ↦
      (n : ℝ) ^ H' • (ContinuousLinearMap.proj ⟨s t, hsI t⟩ - ContinuousLinearMap.proj ⟨u t, huI t⟩)
  have hcomp :
      (L ∘ fun ω ↦ I.restrict (B · ω)) =
        fun ω (t : Fin k) ↦ (n : ℝ) ^ H' * (B (s t) ω - B (u t) ω) := by
    ext ω t
    simp [L, smul_eq_mul, Finset.restrict_def]
  exact hcomp ▸ (hB.isGaussianProcess.hasGaussianLaw I).map L

/-- For any fractional Brownian motion `B` with `H ≠ 0` and any `1 ≤ n`, the rescaled increment
sequence `k ↦ n ^ H * (B ((k + 1) / n) - B (k / n))` is a stationary centered unit-variance
Gaussian sequence with autocovariance `fbmIncrementCorr H`. -/
theorem isStationaryCenteredGaussianSeq_fbmScaledIncrement
    (hB : IsFractionalBrownianMotion H B P) (hH : H ≠ 0) {n : ℕ} (hn : 1 ≤ n) :
    IsStationaryCenteredGaussianSeq
      (fun k ω ↦ (n : ℝ) ^ H *
        (B (((k : ℝ≥0) + 1) / (n : ℝ≥0)) ω - B ((k : ℝ≥0) / (n : ℝ≥0)) ω))
      P (fbmIncrementCorr H) := by
  have : IsProbabilityMeasure P := hB.isProbabilityMeasure
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hmean : ∀ i : ℕ,
      ∫ ω, (n : ℝ) ^ H *
        (B (((i : ℝ≥0) + 1) / (n : ℝ≥0)) ω - B ((i : ℝ≥0) / (n : ℝ≥0)) ω) ∂P = 0 := fun i ↦ by
    rw [integral_const_mul,
      integral_sub (hB.integrable_eval _) (hB.integrable_eval _),
      hB.integral_eval _, hB.integral_eval _, sub_self, mul_zero]
  have hcov_mul : ∀ s t : ℝ≥0, ∫ ω, B s ω * B t ω ∂P = fbmCov H s t := fun s t ↦ by
    have hc := hB.covariance_eval s t
    rw [covariance_eq_sub (hB.isGaussianProcess.hasGaussianLaw_eval s).memLp_two
      (hB.isGaussianProcess.hasGaussianLaw_eval t).memLp_two, hB.integral_eval s,
      hB.integral_eval t, mul_zero, sub_zero] at hc
    exact hc
  have hpair : ∀ i j : ℕ,
      ∫ ω, ((n : ℝ) ^ H *
          (B (((i : ℝ≥0) + 1) / (n : ℝ≥0)) ω - B ((i : ℝ≥0) / (n : ℝ≥0)) ω)) *
        ((n : ℝ) ^ H *
          (B (((j : ℝ≥0) + 1) / (n : ℝ≥0)) ω - B ((j : ℝ≥0) / (n : ℝ≥0)) ω)) ∂P =
        fbmIncrementCorr H (Int.natAbs ((i : ℤ) - j)) := fun i j ↦ by
    let si : ℝ≥0 := ((i : ℝ≥0) + 1) / (n : ℝ≥0)
    let ti : ℝ≥0 := (i : ℝ≥0) / (n : ℝ≥0)
    let sj : ℝ≥0 := ((j : ℝ≥0) + 1) / (n : ℝ≥0)
    let tj : ℝ≥0 := (j : ℝ≥0) / (n : ℝ≥0)
    have hint : ∀ a b : ℝ≥0, Integrable (fun ω ↦ B a ω * B b ω) P := fun a b ↦
      (hB.isGaussianProcess.hasGaussianLaw_eval a).memLp_two.integrable_mul
        (hB.isGaussianProcess.hasGaussianLaw_eval b).memLp_two
    have hexp :
        (fun ω ↦ ((n : ℝ) ^ H * (B si ω - B ti ω)) * ((n : ℝ) ^ H * (B sj ω - B tj ω))) =
        fun ω ↦ (n : ℝ) ^ (2 * H) *
          (B si ω * B sj ω - B si ω * B tj ω - B ti ω * B sj ω + B ti ω * B tj ω) := by
      ext ω
      have h2 : (n : ℝ) ^ H * (n : ℝ) ^ H = (n : ℝ) ^ (2 * H) := by
        rw [← Real.rpow_add hn_pos]; congr 1; ring
      calc ((n : ℝ) ^ H * (B si ω - B ti ω)) * ((n : ℝ) ^ H * (B sj ω - B tj ω))
          = ((n : ℝ) ^ H * (n : ℝ) ^ H) * ((B si ω - B ti ω) * (B sj ω - B tj ω)) := by ring
        _ = (n : ℝ) ^ (2 * H) *
              (B si ω * B sj ω - B si ω * B tj ω - B ti ω * B sj ω + B ti ω * B tj ω) := by
            rw [h2]; ring
    rw [hexp, integral_const_mul,
      integral_add (f := fun ω ↦ B si ω * B sj ω - B si ω * B tj ω - B ti ω * B sj ω)
        (g := fun ω ↦ B ti ω * B tj ω)
        (((hint si sj).sub (hint si tj)).sub (hint ti sj)) (hint ti tj),
      integral_sub (f := fun ω ↦ B si ω * B sj ω - B si ω * B tj ω)
        (g := fun ω ↦ B ti ω * B sj ω)
        ((hint si sj).sub (hint si tj)) (hint ti sj),
      integral_sub (f := fun ω ↦ B si ω * B sj ω) (g := fun ω ↦ B si ω * B tj ω)
        (hint si sj) (hint si tj),
      hcov_mul si sj, hcov_mul si tj, hcov_mul ti sj, hcov_mul ti tj]
    simp only [si, ti, sj, tj]
    have hsi : ((i : ℝ≥0) + 1) / (n : ℝ≥0) = (((i + 1 : ℕ) : ℝ≥0) / (n : ℝ≥0)) := by push_cast; rfl
    have hsj : ((j : ℝ≥0) + 1) / (n : ℝ≥0) = (((j + 1 : ℕ) : ℝ≥0) / (n : ℝ≥0)) := by push_cast; rfl
    rw [hsi, hsj, fbmCov_div_nat H hn, fbmCov_div_nat H hn, fbmCov_div_nat H hn,
      fbmCov_div_nat H hn]
    have hpow0 : (n : ℝ) ^ (2 * H) * (n : ℝ) ^ (-(2 * H)) = 1 := by
      rw [← Real.rpow_add hn_pos, add_neg_cancel, Real.rpow_zero]
    rw [show (n : ℝ) ^ (2 * H) *
        ((n : ℝ) ^ (-(2 * H)) * fbmCov H ((i + 1 : ℕ) : ℝ≥0) ((j + 1 : ℕ) : ℝ≥0) -
          (n : ℝ) ^ (-(2 * H)) * fbmCov H ((i + 1 : ℕ) : ℝ≥0) (j : ℝ≥0) -
          (n : ℝ) ^ (-(2 * H)) * fbmCov H (i : ℝ≥0) ((j + 1 : ℕ) : ℝ≥0) +
          (n : ℝ) ^ (-(2 * H)) * fbmCov H (i : ℝ≥0) (j : ℝ≥0)) =
        ((n : ℝ) ^ (2 * H) * (n : ℝ) ^ (-(2 * H))) *
          (fbmCov H ((i + 1 : ℕ) : ℝ≥0) ((j + 1 : ℕ) : ℝ≥0) -
            fbmCov H ((i + 1 : ℕ) : ℝ≥0) (j : ℝ≥0) -
            fbmCov H (i : ℝ≥0) ((j + 1 : ℕ) : ℝ≥0) +
            fbmCov H (i : ℝ≥0) (j : ℝ≥0)) by ring, hpow0, one_mul,
      ← fbmIncrementCorr_eq_fbmCov_diff]
  refine ⟨fun k idx ↦ hasGaussianLaw_scaledIncrement hB H n idx, hmean, fun i ↦ ?_, hpair⟩
  simpa only [sq, sub_self, Int.natAbs_zero, fbmIncrementCorr_zero hH] using hpair i i

/-- `fbmQuadVar B n` is `P`-a.e. measurable for every fractional Brownian motion `B`. -/
theorem aemeasurable_fbmQuadVar (hB : IsFractionalBrownianMotion H B P) (n : ℕ) :
    AEMeasurable (fbmQuadVar B n) P := by
  have heq : fbmQuadVar B n = fun ω ↦ ∑ k ∈ Finset.range n,
      (B (((k : ℝ≥0) + 1) / (n : ℝ≥0)) ω - B ((k : ℝ≥0) / (n : ℝ≥0)) ω) ^ 2 :=
    fbmQuadVar_def B n
  rw [heq]
  exact Finset.aemeasurable_fun_sum _ fun k _ ↦
    ((hB.aemeasurable _).sub (hB.aemeasurable _)).pow_const 2

/-- `fbmQuadVarCentered B H n` is `P`-a.e. measurable for every fractional Brownian motion `B`. -/
theorem aemeasurable_fbmQuadVarCentered (hB : IsFractionalBrownianMotion H B P) (n : ℕ) :
    AEMeasurable (fbmQuadVarCentered B H n) P := by
  rw [fbmQuadVarCentered_def]
  exact ((aemeasurable_fbmQuadVar hB n).const_mul _).sub_const _

/-- `fbmQuadVarCentered B H n` belongs to `L²(P)` for every fractional Brownian motion `B`. -/
theorem memLp_fbmQuadVarCentered (hB : IsFractionalBrownianMotion H B P) (n : ℕ) :
    MemLp (fbmQuadVarCentered B H n) 2 P := by
  have : IsProbabilityMeasure P := hB.isProbabilityMeasure
  let t : ℕ → Ω → ℝ := fun k ω ↦
    (B (((k : ℝ≥0) + 1) / (n : ℝ≥0)) ω - B ((k : ℝ≥0) / (n : ℝ≥0)) ω) ^ 2
  have hterm : ∀ k : ℕ, MemLp (t k) 2 P := fun k ↦ by
    have hg : HasGaussianLaw (fun ω ↦
        B (((k : ℝ≥0) + 1) / (n : ℝ≥0)) ω - B ((k : ℝ≥0) / (n : ℝ≥0)) ω) P :=
      hB.isGaussianProcess.hasGaussianLaw_fun_sub
    have h4 : MemLp (fun ω ↦
        B (((k : ℝ≥0) + 1) / (n : ℝ≥0)) ω - B ((k : ℝ≥0) / (n : ℝ≥0)) ω) 4 P :=
      hg.memLp (by norm_num)
    have hht : ENNReal.HolderTriple 4 4 2 :=
      ⟨by rw [← two_mul, show (4 : ℝ≥0∞) = 2 * 2 by norm_num,
        ENNReal.mul_inv (by simp) (by simp), ← mul_assoc,
        ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]⟩
    have hsq : t k =
        (fun ω ↦ B (((k : ℝ≥0) + 1) / (n : ℝ≥0)) ω - B ((k : ℝ≥0) / (n : ℝ≥0)) ω) *
          (fun ω ↦ B (((k : ℝ≥0) + 1) / (n : ℝ≥0)) ω - B ((k : ℝ≥0) / (n : ℝ≥0)) ω) :=
      funext fun ω ↦ sq _
    rw [hsq]
    exact h4.mul h4
  have hsum : MemLp (fbmQuadVar B n) 2 P := by
    have heq : fbmQuadVar B n = ∑ k ∈ Finset.range n, t k := by
      ext ω; simp [fbmQuadVar_apply, t]
    rw [heq]
    exact memLp_finsetSum' _ fun k _ ↦ hterm k
  rw [fbmQuadVarCentered_def]
  exact (hsum.const_mul _).sub (memLp_const _)

/-- For `H ≠ 0`, the centered quadratic variation `fbmQuadVarCentered B H n` has zero mean. -/
theorem integral_fbmQuadVarCentered_eq_zero (hB : IsFractionalBrownianMotion H B P) (hH : H ≠ 0)
    (n : ℕ) :
    ∫ ω, fbmQuadVarCentered B H n ω ∂P = 0 := by
  have : IsProbabilityMeasure P := hB.isProbabilityMeasure
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hseq := isStationaryCenteredGaussianSeq_fbmScaledIncrement hB hH hn
    simp_rw [fbmQuadVarCentered_eq_sum_hermite]
    rw [integral_finsetSum (Finset.range n) fun k _ ↦ by
      have h2 := hseq.memLp_two_comp (hasFunctionHermiteRank_hermite (by omega : 1 ≤ 2)).memLp k
      exact h2.integrable one_le_two]
    exact Finset.sum_eq_zero fun k _ ↦ hseq.integral_hermite_eq_zero (by omega) k

/-- For `H ≠ 0` and `1 ≤ n`, `Var[fbmQuadVarCentered B H n; P]` equals the degree-2 Hermite
partial-sum variance `hermitePartialSumVar (fbmIncrementCorr H) 2 n`. -/
theorem variance_fbmQuadVarCentered_eq_hermitePartialSumVar
    (hB : IsFractionalBrownianMotion H B P) (hH : H ≠ 0) {n : ℕ} (hn : 1 ≤ n) :
    Var[fbmQuadVarCentered B H n; P] = hermitePartialSumVar (fbmIncrementCorr H) 2 n := by
  have hseq := isStationaryCenteredGaussianSeq_fbmScaledIncrement hB hH hn
  rw [variance_of_integral_eq_zero (aemeasurable_fbmQuadVarCentered hB n)
    (integral_fbmQuadVarCentered_eq_zero hB hH n)]
  simp_rw [fbmQuadVarCentered_eq_sum_hermite]
  exact hseq.integral_sum_hermite_sq 2 n

/-- **Hermite variance lower bound**: for any fractional Brownian motion `B` with `H ≠ 0` and any
`n : ℕ`, `2 * (n : ℝ) ≤ Var[fbmQuadVarCentered B H n; P]`, proved via the bivariate Hermite
covariance formula `ProbabilityTheory.integral_hermite_mul_two`. -/
theorem two_mul_le_variance_fbmQuadVarCentered (hB : IsFractionalBrownianMotion H B P) (hH : H ≠ 0)
    (n : ℕ) :
    2 * (n : ℝ) ≤ Var[fbmQuadVarCentered B H n; P] := by
  have : IsProbabilityMeasure P := hB.isProbabilityMeasure
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h0 : fbmQuadVarCentered B H 0 = 0 := funext (fbmQuadVarCentered_zero B H)
    simp [h0]
  · have hseq := isStationaryCenteredGaussianSeq_fbmScaledIncrement hB hH hn
    let Y : ℕ → Ω → ℝ := fun k ω ↦
      (n : ℝ) ^ H * (B (((k : ℝ≥0) + 1) / (n : ℝ≥0)) ω - B ((k : ℝ≥0) / (n : ℝ≥0)) ω)
    let H2 : ℕ → Ω → ℝ := fun k ω ↦ Polynomial.aeval (Y k ω) (Polynomial.hermite 2)
    have hH2_mem : ∀ k : ℕ, MemLp (H2 k) 2 P := fun k ↦
      hseq.memLp_two_comp (hasFunctionHermiteRank_hermite (by omega : 1 ≤ 2)).memLp k
    have hH2_mean : ∀ k : ℕ, ∫ ω, H2 k ω ∂P = 0 := fun k ↦
      hseq.integral_hermite_eq_zero (by omega) k
    have hvar_sum : Var[fbmQuadVarCentered B H n; P] =
        ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, cov[H2 i, H2 j; P] := by
      have hfn : fbmQuadVarCentered B H n = fun ω ↦ ∑ k ∈ Finset.range n, H2 k ω :=
        funext (fbmQuadVarCentered_eq_sum_hermite B H n)
      rw [hfn]
      exact variance_fun_sum' (fun k _ ↦ hH2_mem k)
    have hcov_eq : ∀ i j : ℕ,
        cov[H2 i, H2 j; P] = 2 * (∫ ω, Y i ω * Y j ω ∂P) ^ 2 := fun i j ↦ by
      rw [covariance, hH2_mean i, hH2_mean j]
      simp only [sub_zero]
      have hpair := integral_hermite_mul_two
        (X := fun t : Fin 2 ↦ if t = 0 then Y i else Y j)
        (by
          convert hseq.hasGaussianLaw_fin (k := 2) ![i, j] using 1
          ext ω t; fin_cases t <;> rfl)
        (fun t ↦ by fin_cases t <;> exact hseq.integral_eq_zero _)
        (fun t ↦ by fin_cases t <;> exact hseq.integral_sq_eq_one _) 2 2
      simpa only [↓reduceIte, show (1 : Fin 2) ≠ 0 by decide, Nat.factorial_two, Nat.cast_ofNat, H2]
        using hpair
    rw [hvar_sum]
    simp_rw [hcov_eq, ← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc (n : ℝ) = ∑ _i ∈ Finset.range n, (1 : ℝ) := by simp
      _ ≤ ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, (∫ ω, Y i ω * Y j ω ∂P) ^ 2 := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          have hdiag : (∫ ω, Y i ω * Y i ω ∂P) ^ 2 = 1 := by
            rw [show (fun ω ↦ Y i ω * Y i ω) = fun ω ↦ (Y i ω) ^ 2 by ext ω; ring,
              hseq.integral_sq_eq_one i, one_pow]
          exact hdiag ▸ Finset.single_le_sum (f := fun j ↦ (∫ ω, Y i ω * Y j ω ∂P) ^ 2)
            (fun j _ ↦ sq_nonneg _) hi

/-- For any fractional Brownian motion `B` with `H ≠ 0` and any `1 ≤ n`, the standard deviation
`fbmQuadVarStdDev B H n P` is strictly positive. -/
theorem fbmQuadVarStdDev_pos (hB : IsFractionalBrownianMotion H B P) (hH : H ≠ 0) {n : ℕ}
    (hn : 1 ≤ n) :
    0 < fbmQuadVarStdDev B H n P := by
  rw [fbmQuadVarStdDev_apply, Real.sqrt_pos]
  have hn_pos : (0 : ℝ) < 2 * (n : ℝ) := by positivity
  exact hn_pos.trans_le (two_mul_le_variance_fbmQuadVarCentered hB hH n)

/-- `fbmQuadVarNormalized B H n P` is `P`-a.e. measurable for every fractional Brownian motion `B`.
-/
theorem aemeasurable_fbmQuadVarNormalized (hB : IsFractionalBrownianMotion H B P) (n : ℕ) :
    AEMeasurable (fbmQuadVarNormalized B H n P) P := by
  rw [fbmQuadVarNormalized_def]
  exact (aemeasurable_fbmQuadVarCentered hB n).div_const _

/-- `fbmQuadVarNormalized B H n P` belongs to `L²(P)` for every fractional Brownian motion `B`. -/
theorem memLp_fbmQuadVarNormalized (hB : IsFractionalBrownianMotion H B P) (n : ℕ) :
    MemLp (fbmQuadVarNormalized B H n P) 2 P := by
  rw [fbmQuadVarNormalized_def]
  simp_rw [div_eq_mul_inv]
  exact (memLp_fbmQuadVarCentered hB n).mul_const _

/-- For any fractional Brownian motion `B` with `H ≠ 0`, the normalized quadratic variation
`fbmQuadVarNormalized B H n P` has zero mean. -/
theorem integral_fbmQuadVarNormalized_eq_zero (hB : IsFractionalBrownianMotion H B P)
    (hH : H ≠ 0) (n : ℕ) :
    ∫ ω, fbmQuadVarNormalized B H n P ω ∂P = 0 := by
  rw [fbmQuadVarNormalized_def, integral_div, integral_fbmQuadVarCentered_eq_zero hB hH n, zero_div]

/-- For any fractional Brownian motion `B` with `H ≠ 0` and any `1 ≤ n`, the normalized quadratic
variation `fbmQuadVarNormalized B H n P` has unit variance `Var[...; P] = 1`. -/
theorem variance_fbmQuadVarNormalized_eq_one (hB : IsFractionalBrownianMotion H B P)
    (hH : H ≠ 0) {n : ℕ} (hn : 1 ≤ n) :
    Var[fbmQuadVarNormalized B H n P; P] = 1 := by
  have hσ : 0 < fbmQuadVarStdDev B H n P := fbmQuadVarStdDev_pos hB hH hn
  have hfun : fbmQuadVarNormalized B H n P =
      fun ω ↦ (fbmQuadVarStdDev B H n P)⁻¹ * fbmQuadVarCentered B H n ω := by
    ext ω; rw [fbmQuadVarNormalized_apply, div_eq_inv_mul]
  rw [hfun, variance_const_mul, inv_pow, fbmQuadVarStdDev_sq,
    inv_mul_cancel₀ (by rw [← fbmQuadVarStdDev_sq]; exact (pow_pos hσ 2).ne')]

end MomentsAndStandardization

/-! ### 3. Nontrivial Positive and Sharpness Witnesses -/

section Witnesses

/-- Positive `[Nontrivial]` non-vacuity witness on `ℝ≥0 → ℝ`: at `H = 1 / 2` and `n = 2`,
the canonical continuous fractional Brownian motion yields `0 < fbmQuadVarStdDev`, zero mean and
unit variance for `fbmQuadVarNormalized`, and `0 < fbmQuadVarRate 1 (1 / 2) 2`. -/
theorem exists_nontrivial_fbmQuadVarNormalized :
    ∃ (Ω : Type) (_ : Nontrivial Ω) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (_ : IsProbabilityMeasure P) (B : ℝ≥0 → Ω → ℝ),
      IsFractionalBrownianMotion (1 / 2) B P ∧
        0 < fbmQuadVarStdDev B (1 / 2) 2 P ∧
        ∫ ω, fbmQuadVarNormalized B (1 / 2) 2 P ω ∂P = 0 ∧
        Var[fbmQuadVarNormalized B (1 / 2) 2 P; P] = 1 ∧
        0 < fbmQuadVarRate 1 (1 / 2) 2 := by
  obtain ⟨P, hP, B, hB, _, _, _⟩ :=
    exists_continuous_isFractionalBrownianMotion (H := 1 / 2) (by norm_num) (by norm_num)
  exact ⟨ℝ≥0 → ℝ, inferInstance, inferInstance, P, hP, B, hB,
    fbmQuadVarStdDev_pos hB (by norm_num) (by norm_num),
    integral_fbmQuadVarNormalized_eq_zero hB (by norm_num) 2,
    variance_fbmQuadVarNormalized_eq_one hB (by norm_num) (by norm_num),
    fbmQuadVarRate_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

/-- Negative `[Nontrivial]` witness on `ℝ≥0 → ℝ`: for the identically zero process under
`Measure.dirac 0`, `¬ IsFractionalBrownianMotion (1 / 2) (fun _ _ ↦ 0) (Measure.dirac 0)` and the
standard deviation `fbmQuadVarStdDev` and normalized variance both vanish. -/
theorem fbmQuadVarStdDev_zero_process :
    ¬ IsFractionalBrownianMotion (1 / 2) (fun _ (_ : ℝ≥0 → ℝ) ↦ (0 : ℝ)) (Measure.dirac 0) ∧
      fbmQuadVarStdDev (fun _ (_ : ℝ≥0 → ℝ) ↦ (0 : ℝ)) (1 / 2) 1 (Measure.dirac 0) = 0 ∧
      Var[fbmQuadVarNormalized (fun _ (_ : ℝ≥0 → ℝ) ↦ (0 : ℝ)) (1 / 2) 1 (Measure.dirac 0);
        Measure.dirac 0] = 0 := by
  have hcent : fbmQuadVarCentered (fun _ (_ : ℝ≥0 → ℝ) ↦ (0 : ℝ)) (1 / 2) 1 = fun _ ↦ -1 := by
    ext ω; simp [fbmQuadVarCentered_apply, fbmQuadVar_apply]
  have hvar0 : ∀ c : ℝ, Var[fun _ : ℝ≥0 → ℝ ↦ c; Measure.dirac 0] = 0 := fun c ↦ by
    rw [variance_eq_integral aemeasurable_const]
    simp
  refine ⟨not_isFractionalBrownianMotion_zero (by norm_num) (Measure.dirac 0), ?_, ?_⟩
  · rw [fbmQuadVarStdDev_apply, hcent, hvar0 (-1)]
    simp
  · have hnorm : fbmQuadVarNormalized (fun _ (_ : ℝ≥0 → ℝ) ↦ (0 : ℝ)) (1 / 2) 1 (Measure.dirac 0) =
        fun _ ↦ -1 / fbmQuadVarStdDev (fun _ (_ : ℝ≥0 → ℝ) ↦ (0 : ℝ)) (1 / 2) 1 (Measure.dirac 0) :=
      funext fun ω ↦ by rw [fbmQuadVarNormalized_apply, hcent]
    rw [hnorm, hvar0]

/-- Boundary sharpness witnesses for `fbmQuadVarRate`: outside `0 < H ≤ 3 / 4` or at `n = 1` in the
logarithmic regimes `H = 5 / 8` and `H = 3 / 4`, the rate formula vanishes. -/
theorem fbmQuadVarRate_sharpness_witnesses :
    fbmQuadVarRate 1 0 2 = 0 ∧
      fbmQuadVarRate 1 1 2 = 0 ∧
      fbmQuadVarRate 1 (5 / 8) 1 = 0 ∧
      fbmQuadVarRate 1 (3 / 4) 1 = 0 := by
  refine ⟨fbmQuadVarRate_of_nonpos 1 le_rfl 2,
    fbmQuadVarRate_of_three_quarters_lt 1 (by norm_num) 2, ?_, ?_⟩
  · rw [fbmQuadVarRate_five_eighths]; simp
  · rw [fbmQuadVarRate_three_quarters]; simp

end Witnesses

end ProbabilityTheory
