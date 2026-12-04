module

public import PaperLib.NumericalAnalysis.FloatingPoint.UniformQuantization
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.Real.Sign

import Mathlib.Tactic.Positivity

/-!
# Logarithmic Quantization and Relative Sector Error Bounds

Signed logarithmic mid-tread quantization with log-domain step size `ρ`, establishing basic
structural properties, exact exponential grid points, idempotence, logarithmic quantization cells,
Fu–Xie relative sector error bounds, coordinatewise vector Euclidean bounds, and separation from
uniform quantization near zero inside `namespace NumericalAnalysis` under standard Lean axioms:

1. **Scalar logarithmic quantization** (`logQuantize`):
   `Real.sign x * Real.exp (ρ * ⌊Real.log |x| / ρ + 1 / 2⌋)`, zero fixed point, zero-step
   collapse to `Real.sign`, odd symmetry, absolute-value and sign preservation, quadrant
   nonnegativity, and monotonicity for `0 ≤ ρ`.
2. **Exact grid points, idempotence, and logarithmic cells** (`0 < ρ`): fixed points at
   `±Real.exp (k * ρ)`, idempotence, half-open logarithmic cell characterization
   `[Real.exp ((k - 1 / 2) * ρ), Real.exp ((k + 1 / 2) * ρ))`, and cell invariance.
3. **Relative sector error bounds & sharpness** (`0 < ρ`): sharp multiplicative interval
   `(Real.exp (-(ρ / 2)) * x, Real.exp (ρ / 2) * x]` for `0 < x` bridged via
   `FloatingPoint.uniformQuantize`, global relative error
   `|logQuantize ρ x - x| ≤ (Real.exp (ρ / 2) - 1) * |x|`, squared relative error bound,
   `ρ = 0` sharpness witness, and non-tautology witness.
4. **Vector lift & Euclidean norm bound** (`logQuantizeVec`): coordinatewise logarithmic
   quantization and finite-sum squared `ℓ²` relative error bound.
5. **Separation vs `FloatingPoint.uniformQuantize` near zero**: `FloatingPoint.uniformQuantize Δ x`
   collapses `[0, Δ / 2)` to `0` (incurring 100% relative error), whereas `logQuantize ρ x` achieves
   strictly sub-unit relative error `|logQuantize ρ x - x| < |x|` for every `x ≠ 0` whenever
   `0 < ρ < 2 * Real.log 2`.

## Main declarations

- `NumericalAnalysis.logQuantize`, `NumericalAnalysis.logQuantize_def`,
  `NumericalAnalysis.logQuantize_apply`, `NumericalAnalysis.logQuantize_zero`,
  `NumericalAnalysis.logQuantize_zero_step`, `NumericalAnalysis.logQuantize_neg`,
  `NumericalAnalysis.logQuantize_abs`, `NumericalAnalysis.abs_logQuantize`,
  `NumericalAnalysis.sign_logQuantize`, `NumericalAnalysis.mul_logQuantize_nonneg`,
  `NumericalAnalysis.monotone_logQuantize`.
- `NumericalAnalysis.logQuantize_exp_int_mul`, `NumericalAnalysis.logQuantize_neg_exp_int_mul`,
  `NumericalAnalysis.logQuantize_idem`, `NumericalAnalysis.logQuantize_pos_eq_iff`,
  `NumericalAnalysis.logQuantize_eq_of_mem_cell`.
- `NumericalAnalysis.logQuantize_pos_mem_Ioc_mul`, `NumericalAnalysis.abs_logQuantize_sub_le`,
  `NumericalAnalysis.sq_logQuantize_sub_le`,
  `NumericalAnalysis.exists_abs_logQuantize_sub_gt_zero_step`,
  `NumericalAnalysis.exists_logQuantize_ne_self`.
- `NumericalAnalysis.logQuantizeVec`, `NumericalAnalysis.logQuantizeVec_def`,
  `NumericalAnalysis.logQuantizeVec_apply`, `NumericalAnalysis.sum_sq_logQuantizeVec_sub_le`.
- `NumericalAnalysis.uniformQuantize_small_pos_eq_zero`,
  `NumericalAnalysis.abs_logQuantize_sub_lt_abs_of_lt`.
-/

@[expose] public section

namespace NumericalAnalysis

/-! ### Scalar logarithmic quantization -/

section ScalarLogQuantization

/-- Signed logarithmic mid-tread quantization with log-domain step size `ρ`: maps `x` to
`Real.sign x * Real.exp (ρ * (⌊Real.log |x| / ρ + 1 / 2⌋ : ℝ))`, sending `0` to `0`. -/
noncomputable def logQuantize (ρ x : ℝ) : ℝ :=
  Real.sign x * Real.exp (ρ * (⌊Real.log |x| / ρ + 1 / 2⌋ : ℝ))

/-- Definitional expansion of `logQuantize` as a function. -/
theorem logQuantize_def (ρ : ℝ) :
    logQuantize ρ = fun x ↦ Real.sign x * Real.exp (ρ * (⌊Real.log |x| / ρ + 1 / 2⌋ : ℝ)) := by
  rfl

/-- Pointwise evaluation formula for `logQuantize`. -/
@[grind =] theorem logQuantize_apply (ρ x : ℝ) :
    logQuantize ρ x = Real.sign x * Real.exp (ρ * (⌊Real.log |x| / ρ + 1 / 2⌋ : ℝ)) := by
  rfl

/-- Zero is a fixed point of `logQuantize ρ` for every step size `ρ : ℝ`. -/
@[simp, grind =] theorem logQuantize_zero (ρ : ℝ) : logQuantize ρ 0 = 0 := by
  rw [logQuantize_apply, Real.sign_zero, zero_mul]

private lemma logQuantize_of_pos (ρ : ℝ) {x : ℝ} (hx : 0 < x) :
    logQuantize ρ x = Real.exp (FloatingPoint.uniformQuantize ρ (Real.log x)) := by
  rw [logQuantize_apply, Real.sign_of_pos hx, one_mul, abs_of_pos hx,
    FloatingPoint.uniformQuantize_apply]

/-- At zero log-domain step size `ρ = 0`, `logQuantize 0` collapses nonzero inputs `x ≠ 0` to
`Real.sign x`. -/
theorem logQuantize_zero_step {x : ℝ} (hx : x ≠ 0) : logQuantize 0 x = Real.sign x := by
  have hfl : (⌊Real.log |x| / 0 + 1 / 2⌋ : ℤ) = 0 := by
    rw [div_zero, zero_add]
    exact Int.floor_eq_iff.mpr ⟨by norm_num, by norm_num⟩
  rcases hx.lt_or_gt with hxlt | hxgt
  · rw [logQuantize_apply, hfl, Int.cast_zero, mul_zero, Real.exp_zero, mul_one,
      Real.sign_of_neg hxlt]
  · rw [logQuantize_apply, hfl, Int.cast_zero, mul_zero, Real.exp_zero, mul_one,
      Real.sign_of_pos hxgt]

/-- Odd symmetry: `logQuantize ρ (-x) = -logQuantize ρ x`. -/
theorem logQuantize_neg (ρ x : ℝ) : logQuantize ρ (-x) = -logQuantize ρ x := by
  rw [logQuantize_apply, logQuantize_apply, Real.sign_neg, abs_neg, neg_mul]

/-- Magnitude formula for `logQuantize ρ x`. -/
theorem abs_logQuantize (ρ x : ℝ) :
    |logQuantize ρ x| =
      if x = 0 then 0 else Real.exp (ρ * (⌊Real.log |x| / ρ + 1 / 2⌋ : ℝ)) := by
  by_cases hx : x = 0
  · subst hx
    rw [ite_eq_left rfl, logQuantize_zero, abs_zero]
  · rw [ite_eq_right hx, logQuantize_apply, abs_mul, abs_of_pos (Real.exp_pos _)]
    rcases Real.sign_apply_eq_of_ne_zero x hx with hs | hs
    · rw [hs, abs_neg, abs_one, one_mul]
    · rw [hs, abs_one, one_mul]

/-- Equivariance with absolute value: `logQuantize ρ |x| = |logQuantize ρ x|`. -/
theorem logQuantize_abs (ρ x : ℝ) : logQuantize ρ |x| = |logQuantize ρ x| := by
  rw [abs_logQuantize]
  by_cases hx : x = 0
  · subst hx
    rw [ite_eq_left rfl, abs_zero, logQuantize_zero]
  · have hxp : 0 < |x| := abs_pos.mpr hx
    rw [ite_eq_right hx, logQuantize_apply, Real.sign_of_pos hxp, one_mul, abs_abs]

/-- Sign preservation: `Real.sign (logQuantize ρ x) = Real.sign x`. -/
theorem sign_logQuantize (ρ x : ℝ) : Real.sign (logQuantize ρ x) = Real.sign x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [logQuantize_apply, Real.sign_of_neg hx, neg_one_mul,
      Real.sign_of_neg (neg_lt_zero.mpr (Real.exp_pos _))]
  · rw [logQuantize_zero]
  · rw [logQuantize_apply, Real.sign_of_pos hx, one_mul, Real.sign_of_pos (Real.exp_pos _)]

/-- Quadrant preservation: `0 ≤ x * logQuantize ρ x` for all `ρ, x : ℝ`. -/
theorem mul_logQuantize_nonneg (ρ x : ℝ) : 0 ≤ x * logQuantize ρ x := by
  rw [logQuantize_apply, ← mul_assoc]
  exact mul_nonneg (by simpa [mul_comm] using Real.sign_mul_nonneg x) (Real.exp_pos _).le

private lemma logQuantize_le_of_pos_le {ρ : ℝ} (hρ : 0 ≤ ρ) {x y : ℝ} (hx : 0 < x)
    (hxy : x ≤ y) : logQuantize ρ x ≤ logQuantize ρ y := by
  have hy : 0 < y := lt_of_lt_of_le hx hxy
  rw [logQuantize_of_pos ρ hx, logQuantize_of_pos ρ hy]
  exact Real.exp_le_exp.mpr
    (FloatingPoint.monotone_uniformQuantize hρ (Real.log_le_log hx hxy))

/-- Monotonicity of `logQuantize ρ` on `ℝ` for every nonnegative step size `0 ≤ ρ`. -/
theorem monotone_logQuantize {ρ : ℝ} (hρ : 0 ≤ ρ) : Monotone (logQuantize ρ) := by
  intro x y hxy
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hqx : logQuantize ρ x ≤ 0 := by
      rw [logQuantize_apply, Real.sign_of_neg hx, neg_one_mul]
      exact neg_nonpos.mpr (Real.exp_pos _).le
    rcases lt_trichotomy y 0 with hy | rfl | hy
    · have h1 : logQuantize ρ x = -logQuantize ρ (-x) := by rw [← logQuantize_neg, neg_neg]
      have h2 : logQuantize ρ y = -logQuantize ρ (-y) := by rw [← logQuantize_neg, neg_neg]
      rw [h1, h2, neg_le_neg_iff]
      exact logQuantize_le_of_pos_le hρ (neg_pos.mpr hy) (neg_le_neg hxy)
    · rwa [logQuantize_zero]
    · exact le_trans hqx (by rw [logQuantize_of_pos ρ hy]; exact (Real.exp_pos _).le)
  · rcases lt_trichotomy y 0 with hy | rfl | hy
    · exact absurd hxy (not_le_of_gt hy)
    · rfl
    · rw [logQuantize_zero, logQuantize_of_pos ρ hy]
      exact (Real.exp_pos _).le
  · exact logQuantize_le_of_pos_le hρ hx hxy

end ScalarLogQuantization

/-! ### Exact grid points, idempotence, and logarithmic cells -/

section GridAndCells

/-- Every positive exponential grid point `Real.exp (k * ρ)` is fixed by `logQuantize ρ` for
`0 < ρ`. -/
theorem logQuantize_exp_int_mul {ρ : ℝ} (hρ : 0 < ρ) (k : ℤ) :
    logQuantize ρ (Real.exp ((k : ℝ) * ρ)) = Real.exp ((k : ℝ) * ρ) := by
  rw [logQuantize_of_pos ρ (Real.exp_pos _), Real.log_exp,
    FloatingPoint.uniformQuantize_int_mul hρ k]

/-- Every negative exponential grid point `-Real.exp (k * ρ)` is fixed by `logQuantize ρ` for
`0 < ρ`. -/
theorem logQuantize_neg_exp_int_mul {ρ : ℝ} (hρ : 0 < ρ) (k : ℤ) :
    logQuantize ρ (-Real.exp ((k : ℝ) * ρ)) = -Real.exp ((k : ℝ) * ρ) := by
  rw [logQuantize_neg, logQuantize_exp_int_mul hρ k]

/-- Exact idempotence of `logQuantize ρ` on `ℝ` for `0 < ρ`. -/
theorem logQuantize_idem {ρ : ℝ} (hρ : 0 < ρ) (x : ℝ) :
    logQuantize ρ (logQuantize ρ x) = logQuantize ρ x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hneg : logQuantize ρ x =
        -Real.exp ((⌊Real.log (-x) / ρ + 1 / 2⌋ : ℤ) * ρ) := by
      rw [logQuantize_apply, Real.sign_of_neg hx, neg_one_mul, abs_of_neg hx, mul_comm ρ]
    rw [hneg, logQuantize_neg_exp_int_mul hρ]
  · simp only [logQuantize_zero]
  · have hpos : logQuantize ρ x =
        Real.exp ((⌊Real.log x / ρ + 1 / 2⌋ : ℤ) * ρ) := by
      rw [logQuantize_apply, Real.sign_of_pos hx, one_mul, abs_of_pos hx, mul_comm ρ]
    rw [hpos, logQuantize_exp_int_mul hρ]

/-- Exact logarithmic quantization cell characterization for positive inputs `0 < x` when
`0 < ρ`: `logQuantize ρ x = Real.exp (k * ρ)` if and only if
`Real.exp ((k - 1 / 2) * ρ) ≤ x < Real.exp ((k + 1 / 2) * ρ)`. -/
theorem logQuantize_pos_eq_iff {ρ : ℝ} (hρ : 0 < ρ) {x : ℝ} (hx : 0 < x) (k : ℤ) :
    logQuantize ρ x = Real.exp ((k : ℝ) * ρ) ↔
      Real.exp (((k : ℝ) - 1 / 2) * ρ) ≤ x ∧ x < Real.exp (((k : ℝ) + 1 / 2) * ρ) := by
  rw [logQuantize_of_pos ρ hx, Real.exp_eq_exp,
    FloatingPoint.uniformQuantize_eq_int_mul_iff hρ (Real.log x) k,
    Real.le_log_iff_exp_le hx, Real.log_lt_iff_lt_exp hx]

/-- Positive inputs lying in the same logarithmic quantization cell share the same quantized
value when `0 < ρ`. -/
theorem logQuantize_eq_of_mem_cell {ρ : ℝ} (hρ : 0 < ρ) {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hfloor : ⌊Real.log x / ρ + 1 / 2⌋ = ⌊Real.log y / ρ + 1 / 2⌋) :
    logQuantize ρ x = logQuantize ρ y := by
  set k : ℤ := ⌊Real.log x / ρ + 1 / 2⌋
  have hflx := Int.floor_eq_iff.mp (rfl : ⌊Real.log x / ρ + 1 / 2⌋ = k)
  have hfly := Int.floor_eq_iff.mp hfloor.symm
  have hkx : logQuantize ρ x = Real.exp ((k : ℝ) * ρ) := by
    refine (logQuantize_pos_eq_iff hρ hx k).mpr ⟨?_, ?_⟩
    · rw [← Real.le_log_iff_exp_le hx, ← le_div_iff₀ hρ]; linarith [hflx.1]
    · rw [← Real.log_lt_iff_lt_exp hx, ← div_lt_iff₀ hρ]; linarith [hflx.2]
  have hky : logQuantize ρ y = Real.exp ((k : ℝ) * ρ) := by
    refine (logQuantize_pos_eq_iff hρ hy k).mpr ⟨?_, ?_⟩
    · rw [← Real.le_log_iff_exp_le hy, ← le_div_iff₀ hρ]; linarith [hfly.1]
    · rw [← Real.log_lt_iff_lt_exp hy, ← div_lt_iff₀ hρ]; linarith [hfly.2]
  exact hkx.trans hky.symm

end GridAndCells

/-! ### Relative sector bounds and sharpness -/

section SectorErrorBounds

/-- Multiplicative sector enclosure for positive inputs `0 < x` when `0 < ρ`:
`Real.exp (-(ρ / 2)) * x < logQuantize ρ x ≤ Real.exp (ρ / 2) * x`. -/
theorem logQuantize_pos_mem_Ioc_mul {ρ : ℝ} (hρ : 0 < ρ) {x : ℝ} (hx : 0 < x) :
    Real.exp (-(ρ / 2)) * x < logQuantize ρ x ∧ logQuantize ρ x ≤ Real.exp (ρ / 2) * x := by
  have hmem := FloatingPoint.uniformQuantize_sub_mem_Ioc hρ (Real.log x)
  rw [logQuantize_of_pos ρ hx]
  refine ⟨?_, ?_⟩
  · have hlt : -(ρ / 2) + Real.log x < FloatingPoint.uniformQuantize ρ (Real.log x) := by
      linarith [hmem.1]
    have hexp := Real.exp_lt_exp.mpr hlt
    rwa [Real.exp_add, Real.exp_log hx] at hexp
  · have hle : FloatingPoint.uniformQuantize ρ (Real.log x) ≤ ρ / 2 + Real.log x := by
      linarith [hmem.2]
    have hexp := Real.exp_le_exp.mpr hle
    rwa [Real.exp_add, Real.exp_log hx] at hexp

private lemma two_sub_exp_le_exp_neg (t : ℝ) : 2 - Real.exp t ≤ Real.exp (-t) := by
  rw [Real.exp_neg, inv_eq_one_div, le_div_iff₀ (Real.exp_pos t)]
  have hid : (2 - Real.exp t) * Real.exp t = 1 - (Real.exp t - 1) ^ 2 := by ring
  linarith [sq_nonneg (Real.exp t - 1)]

private lemma abs_logQuantize_sub_le_of_pos {ρ : ℝ} (hρ : 0 < ρ) {x : ℝ} (hx : 0 < x) :
    |logQuantize ρ x - x| ≤ (Real.exp (ρ / 2) - 1) * x := by
  obtain ⟨hlo, hhi⟩ := logQuantize_pos_mem_Ioc_mul hρ hx
  have hexp : (2 - Real.exp (ρ / 2)) * x ≤ Real.exp (-(ρ / 2)) * x :=
    mul_le_mul_of_nonneg_right (two_sub_exp_le_exp_neg (ρ / 2)) hx.le
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Global relative error bound for logarithmic quantization with `0 < ρ`:
`|logQuantize ρ x - x| ≤ (Real.exp (ρ / 2) - 1) * |x|`. -/
theorem abs_logQuantize_sub_le {ρ : ℝ} (hρ : 0 < ρ) (x : ℝ) :
    |logQuantize ρ x - x| ≤ (Real.exp (ρ / 2) - 1) * |x| := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hneg : |logQuantize ρ x - x| = |logQuantize ρ (-x) - (-x)| := by
      rw [← abs_neg (logQuantize ρ x - x), logQuantize_neg]
      congr 1
      ring
    rw [hneg, abs_of_neg hx]
    exact abs_logQuantize_sub_le_of_pos hρ (neg_pos.mpr hx)
  · simp only [logQuantize_zero, sub_self, abs_zero, mul_zero, le_refl]
  · rw [abs_of_pos hx]
    exact abs_logQuantize_sub_le_of_pos hρ hx

/-- Global squared relative error bound for logarithmic quantization with `0 < ρ`:
`(logQuantize ρ x - x) ^ 2 ≤ (Real.exp (ρ / 2) - 1) ^ 2 * x ^ 2`. -/
theorem sq_logQuantize_sub_le {ρ : ℝ} (hρ : 0 < ρ) (x : ℝ) :
    (logQuantize ρ x - x) ^ 2 ≤ (Real.exp (ρ / 2) - 1) ^ 2 * x ^ 2 := by
  have habs := abs_logQuantize_sub_le hρ x
  have hnonneg : 0 ≤ (Real.exp (ρ / 2) - 1) * |x| :=
    mul_nonneg (sub_nonneg.mpr (Real.one_le_exp (half_pos hρ).le)) (abs_nonneg x)
  have hsq : (logQuantize ρ x - x) ^ 2 ≤ ((Real.exp (ρ / 2) - 1) * |x|) ^ 2 :=
    sq_le_sq.mpr (by simpa [abs_of_nonneg hnonneg] using habs)
  rwa [mul_pow, sq_abs] at hsq

/-- Sharpness of `0 < ρ` in the sector error bound: at `ρ = 0`, `x = 2` violates the bound. -/
theorem exists_abs_logQuantize_sub_gt_zero_step :
    ∃ x : ℝ, (Real.exp ((0 : ℝ) / 2) - 1) * |x| < |logQuantize 0 x - x| := by
  refine ⟨2, ?_⟩
  rw [logQuantize_zero_step (by norm_num : (2 : ℝ) ≠ 0),
    Real.sign_of_pos (by norm_num : (0 : ℝ) < 2)]
  norm_num

/-- Non-tautology witness: `logQuantize` strictly moves non-grid points such as `Real.exp (1 / 2)`
at step size `ρ = 1`. -/
theorem exists_logQuantize_ne_self : ∃ ρ x : ℝ, 0 < ρ ∧ logQuantize ρ x ≠ x := by
  refine ⟨1, Real.exp (1 / 2), zero_lt_one, ?_⟩
  rw [logQuantize_apply, Real.sign_of_pos (Real.exp_pos _), one_mul,
    abs_of_pos (Real.exp_pos _), Real.log_exp]
  have hfl : (⌊(1 / 2 : ℝ) / 1 + 1 / 2⌋ : ℤ) = 1 := by
    norm_num
  rw [hfl, Int.cast_one, mul_one]
  intro h
  have h1 := Real.exp_injective h
  norm_num at h1

end SectorErrorBounds

/-! ### Vector lift and Euclidean norm bound -/

section VectorLogQuantization

/-- Coordinatewise logarithmic quantization on `ι → ℝ`. -/
noncomputable def logQuantizeVec {ι : Type*} (ρ : ℝ) (x : ι → ℝ) : ι → ℝ :=
  fun i ↦ logQuantize ρ (x i)

/-- Definitional expansion of `logQuantizeVec`. -/
theorem logQuantizeVec_def {ι : Type*} (ρ : ℝ) (x : ι → ℝ) :
    logQuantizeVec ρ x = fun i ↦ logQuantize ρ (x i) := by
  rfl

/-- Coordinatewise evaluation of `logQuantizeVec`. -/
@[simp, grind =] theorem logQuantizeVec_apply {ι : Type*} (ρ : ℝ) (x : ι → ℝ) (i : ι) :
    logQuantizeVec ρ x i = logQuantize ρ (x i) := by
  rfl

/-- Finite-sum squared Euclidean (`ℓ²`) relative error bound for `logQuantizeVec` with `0 < ρ`:
`∑ i, (logQuantizeVec ρ x i - x i) ^ 2 ≤ (Real.exp (ρ / 2) - 1) ^ 2 * ∑ i, x i ^ 2`. -/
theorem sum_sq_logQuantizeVec_sub_le {ι : Type*} [Fintype ι] {ρ : ℝ} (hρ : 0 < ρ)
    (x : ι → ℝ) :
    ∑ i : ι, (logQuantizeVec ρ x i - x i) ^ 2 ≤
      (Real.exp (ρ / 2) - 1) ^ 2 * ∑ i : ι, x i ^ 2 := by
  calc ∑ i : ι, (logQuantizeVec ρ x i - x i) ^ 2
      = ∑ i : ι, (logQuantize ρ (x i) - x i) ^ 2 := by
        simp only [logQuantizeVec_apply]
    _ ≤ ∑ i : ι, (Real.exp (ρ / 2) - 1) ^ 2 * x i ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ sq_logQuantize_sub_le hρ (x i)
    _ = (Real.exp (ρ / 2) - 1) ^ 2 * ∑ i : ι, x i ^ 2 := by
        rw [← Finset.mul_sum]

end VectorLogQuantization

/-! ### Separation vs uniform quantization near zero -/

section UniformSeparation

/-- Deadzone collapse of `FloatingPoint.uniformQuantize Δ`: every `x ∈ [0, Δ / 2)` quantizes to
`0` (incurring 100% relative error on `(0, Δ / 2)`). -/
theorem uniformQuantize_small_pos_eq_zero {Δ x : ℝ} (hΔ : 0 < Δ) (hx0 : 0 ≤ x)
    (hx : x < Δ / 2) : FloatingPoint.uniformQuantize Δ x = 0 := by
  rw [FloatingPoint.uniformQuantize_apply]
  have hfl : (⌊x / Δ + 1 / 2⌋ : ℤ) = 0 := by
    refine Int.floor_eq_iff.mpr ⟨?_, ?_⟩
    · have hdiv : 0 ≤ x / Δ := div_nonneg hx0 hΔ.le
      linarith
    · have hdiv : x / Δ < 1 / 2 := (div_lt_iff₀ hΔ).mpr (by linarith)
      linarith
  rw [hfl, Int.cast_zero, mul_zero]

/-- Strictly sub-unit relative error for `logQuantize ρ`: whenever `0 < ρ < 2 * Real.log 2`,
every nonzero input `x ≠ 0` satisfies `|logQuantize ρ x - x| < |x|`. -/
theorem abs_logQuantize_sub_lt_abs_of_lt {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 2 * Real.log 2)
    {x : ℝ} (hx : x ≠ 0) : |logQuantize ρ x - x| < |x| := by
  have habs := abs_logQuantize_sub_le hρ0 x
  have hexp : Real.exp (ρ / 2) < 2 := by
    have hlt : ρ / 2 < Real.log 2 := by linarith
    calc Real.exp (ρ / 2)
        < Real.exp (Real.log 2) := Real.exp_lt_exp.mpr hlt
      _ = 2 := Real.exp_log (by norm_num)
  have hcoeff : Real.exp (ρ / 2) - 1 < 1 := by linarith
  calc |logQuantize ρ x - x|
      ≤ (Real.exp (ρ / 2) - 1) * |x| := habs
    _ < 1 * |x| := mul_lt_mul_of_pos_right hcoeff (abs_pos.mpr hx)
    _ = |x| := one_mul |x|

end UniformSeparation

end NumericalAnalysis
