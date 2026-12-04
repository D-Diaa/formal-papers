module

public import PaperLib.Probability.MonteCarlo.Multilevel.Allocation
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Probability.Independence.InfinitePi

/-!
# Giles's Multilevel Monte Carlo Complexity Theorem, Lagrange Optimality, and Witnesses

This module establishes Giles's Multilevel Monte Carlo (MLMC) complexity theorem (Giles 2015,
Theorem 1), its measure-theoretic realization via `ProbabilityTheory.randomMLMCEstimator`,
companion Lagrange and relative-tolerance characterizations, Monte Carlo vs.\ MLMC complexity
exponent gaps, and unconditional regime and sharpness witnesses:

1. **Giles level counts, envelope sample allocations, and complexity cost factors**:
   `ProbabilityTheory.gilesLevelCount` (`_def`, `_apply`, `_pos`, bias decay
   `ProbabilityTheory.mul_two_pow_neg_gilesLevelCount_lt`, exponential upper bound
   `ProbabilityTheory.two_pow_gilesLevelCount_le`, and logarithmic growth
   `ProbabilityTheory.gilesLevelCount_add_one_le`,
   `ProbabilityTheory.exists_gilesLevelCount_add_one_le_mul_neg_log`),
   `ProbabilityTheory.gilesEnvelopeSampleCount` (`_def`, `_apply`, `_pos`), and
   `ProbabilityTheory.gilesCostFactor` (`_def`, `_apply`, regime specializations `_of_lt`, `_of_eq`,
   `_of_gt`, nonnegativity, and positivity).
2. **Geometric sum bounds and Giles's MLMC Complexity Theorem**: finite geometric sum bounds across
   negative, zero, and positive exponents, the ceiling dominance inequality
   `ProbabilityTheory.rpow_neg_div_le_gilesCostFactor` under $\alpha \ge \min(\beta, w) / 2$,
   explicit MSE and uniform cost bounds
   (`ProbabilityTheory.mlmcTheoreticalMSE_gilesEnvelopeSampleCount_lt`,
   `ProbabilityTheory.exists_mlmcTotalCost_gilesEnvelopeSampleCount_le`), the abstract complexity
   theorem `ProbabilityTheory.giles_mlmc_complexity_bounds`, and the full probability-space theorem
   `ProbabilityTheory.giles_randomMLMCEstimator_complexity`.
3. **Lagrange first-order optimality, relative tolerance, and MC-vs-MLMC exponent gaps**: the
   MLMC Lagrangian `ProbabilityTheory.mlmcLagrange` (`_def`, `_apply`), coordinate and multiplier
   derivatives (`ProbabilityTheory.hasDerivAt_mlmcLagrange`,
   `ProbabilityTheory.deriv_mlmcLagrange_eq`, `ProbabilityTheory.deriv_mlmcLagrange_eq_zero_iff`,
   `ProbabilityTheory.deriv_mlmcLagrange_eq_zero_iff_mlmcOptimalSampleReal`,
   `ProbabilityTheory.hasDerivAt_mlmcLagrange_multiplier`), relative-tolerance rescaling
   (`ProbabilityTheory.giles_relative_mlmc_complexity`,
   `ProbabilityTheory.giles_relative_randomMLMCEstimator_complexity`), and Monte Carlo vs.\ MLMC
   complexity gap theorems (`ProbabilityTheory.mlmc_exponent_lt_mc_exponent`,
   `ProbabilityTheory.two_lt_mc_exponent`, `ProbabilityTheory.exists_gilesCostFactor_le_mcCost`).
4. **Unconditional non-vacuity and sharpness witnesses**: concrete Rademacher infinite-product
   probability-space witnesses (`ProbabilityTheory.giles_randomMLMCEstimator_regime_witness`,
   `ProbabilityTheory.giles_mlmc_regime_one_witness`,
   `ProbabilityTheory.giles_mlmc_regime_two_witness`,
   `ProbabilityTheory.giles_mlmc_regime_three_witness`) instantiating all three regimes
   ($w < \beta$, $\beta = w$, $\beta < w$), together with the integer-rounding sharpness
   counterexample `ProbabilityTheory.not_exists_uniform_mlmcTotalCost_eq_inv_sq`.

## Main declarations

- `ProbabilityTheory.gilesLevelCount`, `ProbabilityTheory.gilesEnvelopeSampleCount`,
  `ProbabilityTheory.gilesCostFactor`, `ProbabilityTheory.mlmcLagrange`.
- `ProbabilityTheory.mul_two_pow_neg_gilesLevelCount_lt`,
  `ProbabilityTheory.two_pow_gilesLevelCount_le`,
  `ProbabilityTheory.gilesLevelCount_add_one_le`,
  `ProbabilityTheory.exists_gilesLevelCount_add_one_le_mul_neg_log`,
  `ProbabilityTheory.rpow_neg_div_le_gilesCostFactor`.
- `ProbabilityTheory.giles_mlmc_complexity_bounds`,
  `ProbabilityTheory.giles_randomMLMCEstimator_complexity`,
  `ProbabilityTheory.giles_relative_mlmc_complexity`,
  `ProbabilityTheory.giles_relative_randomMLMCEstimator_complexity`.
- `ProbabilityTheory.hasDerivAt_mlmcLagrange`,
  `ProbabilityTheory.deriv_mlmcLagrange_eq_zero_iff`,
  `ProbabilityTheory.deriv_mlmcLagrange_eq_zero_iff_mlmcOptimalSampleReal`,
  `ProbabilityTheory.mlmc_exponent_lt_mc_exponent`, `ProbabilityTheory.two_lt_mc_exponent`,
  `ProbabilityTheory.exists_gilesCostFactor_le_mcCost`.
- `ProbabilityTheory.giles_mlmc_regime_one_witness`,
  `ProbabilityTheory.giles_mlmc_regime_two_witness`,
  `ProbabilityTheory.giles_mlmc_regime_three_witness`,
  `ProbabilityTheory.giles_randomMLMCEstimator_regime_witness`,
  `ProbabilityTheory.not_exists_uniform_mlmcTotalCost_eq_inv_sq`.
-/

@[expose] public section

section GilesParametersAndCostFactor

namespace ProbabilityTheory

/-- Giles's finest discretization level index
$L(\alpha, c_1, \varepsilon) =
\lfloor \log_2(\sqrt{2}\,\max(c_1, 1) / \varepsilon) / \alpha \rfloor_+ + 1$,
ensuring weak bias strictly below $\varepsilon / \sqrt{2}$. -/
noncomputable def gilesLevelCount (α c₁ ε : ℝ) : ℕ :=
  Nat.floor (Real.logb 2 (Real.sqrt 2 * max c₁ 1 / ε) / α) + 1

/-- Definitional expansion of `ProbabilityTheory.gilesLevelCount`. -/
lemma gilesLevelCount_def (α c₁ ε : ℝ) :
    gilesLevelCount α c₁ ε = Nat.floor (Real.logb 2 (Real.sqrt 2 * max c₁ 1 / ε) / α) + 1 :=
  rfl

/-- Definitional evaluation formula for `ProbabilityTheory.gilesLevelCount`. -/
@[simp, grind =]
lemma gilesLevelCount_apply (α c₁ ε : ℝ) :
    gilesLevelCount α c₁ ε = Nat.floor (Real.logb 2 (Real.sqrt 2 * max c₁ 1 / ε) / α) + 1 :=
  rfl

/-- `ProbabilityTheory.gilesLevelCount` is always at least $1$. -/
lemma gilesLevelCount_pos (α c₁ ε : ℝ) : 1 ≤ gilesLevelCount α c₁ ε := by
  rw [gilesLevelCount_apply]
  omega

/-- Weak-bias decay bound for `ProbabilityTheory.gilesLevelCount`: for $\alpha > 0$,
$\varepsilon > 0$, and any $c_1 \in \mathbb{R}$,
$c_1 2^{-\alpha L(\alpha, c_1, \varepsilon)} < \varepsilon / \sqrt{2}$. -/
theorem mul_two_pow_neg_gilesLevelCount_lt {α : ℝ} (hα : 0 < α) (c₁ : ℝ) {ε : ℝ}
    (hε : 0 < ε) :
    c₁ * (2 : ℝ) ^ (-α * (gilesLevelCount α c₁ ε : ℝ)) < ε / Real.sqrt 2 := by
  have hM : 0 < max c₁ 1 := lt_of_lt_of_le zero_lt_one (le_max_right c₁ 1)
  have hsqrt2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  have harg : 0 < Real.sqrt 2 * max c₁ 1 / ε := div_pos (mul_pos hsqrt2 hM) hε
  have hlt : Real.logb 2 (Real.sqrt 2 * max c₁ 1 / ε) / α <
      (gilesLevelCount α c₁ ε : ℝ) := by
    rw [gilesLevelCount_apply, Nat.cast_add, Nat.cast_one]
    exact Nat.lt_floor_add_one _
  have hlt_mul : Real.logb 2 (Real.sqrt 2 * max c₁ 1 / ε) <
      α * (gilesLevelCount α c₁ ε : ℝ) := (div_lt_iff₀' hα).mp hlt
  have hpow : Real.sqrt 2 * max c₁ 1 / ε < (2 : ℝ) ^ (α * (gilesLevelCount α c₁ ε : ℝ)) := by
    have hmono := Real.rpow_lt_rpow_of_exponent_lt one_lt_two hlt_mul
    rwa [Real.rpow_logb zero_lt_two (by norm_num) harg] at hmono
  have hpos_pow : 0 < (2 : ℝ) ^ (α * (gilesLevelCount α c₁ ε : ℝ)) :=
    Real.rpow_pos_of_pos zero_lt_two _
  have hinv : (2 : ℝ) ^ (-α * (gilesLevelCount α c₁ ε : ℝ)) <
      ε / (Real.sqrt 2 * max c₁ 1) := by
    rw [show -α * (gilesLevelCount α c₁ ε : ℝ) = -(α * (gilesLevelCount α c₁ ε : ℝ)) by ring,
      Real.rpow_neg zero_le_two, lt_div_iff₀ (mul_pos hsqrt2 hM)]
    calc ((2 : ℝ) ^ (α * (gilesLevelCount α c₁ ε : ℝ)))⁻¹ * (Real.sqrt 2 * max c₁ 1)
        = ((2 : ℝ) ^ (α * (gilesLevelCount α c₁ ε : ℝ)))⁻¹ *
            ((Real.sqrt 2 * max c₁ 1 / ε) * ε) := by
          field_simp [hε.ne']
      _ < ((2 : ℝ) ^ (α * (gilesLevelCount α c₁ ε : ℝ)))⁻¹ *
            ((2 : ℝ) ^ (α * (gilesLevelCount α c₁ ε : ℝ)) * ε) := by
          gcongr
      _ = ε := by
          rw [← mul_assoc, inv_mul_cancel₀ hpos_pow.ne', one_mul]
  have hmax_lt : max c₁ 1 * (2 : ℝ) ^ (-α * (gilesLevelCount α c₁ ε : ℝ)) < ε / Real.sqrt 2 := by
    calc max c₁ 1 * (2 : ℝ) ^ (-α * (gilesLevelCount α c₁ ε : ℝ))
        < max c₁ 1 * (ε / (Real.sqrt 2 * max c₁ 1)) := by gcongr
      _ = ε / Real.sqrt 2 := by field_simp [hM.ne', hsqrt2.ne']
  have hle : c₁ * (2 : ℝ) ^ (-α * (gilesLevelCount α c₁ ε : ℝ)) ≤
      max c₁ 1 * (2 : ℝ) ^ (-α * (gilesLevelCount α c₁ ε : ℝ)) :=
    mul_le_mul_of_nonneg_right (le_max_left c₁ 1) (Real.rpow_nonneg zero_le_two _)
  exact lt_of_le_of_lt hle hmax_lt

/-- Exponential upper bound on $2^{L(\alpha, c_1, \varepsilon)}$ whenever $\alpha > 0$ and
$0 < \varepsilon \le \sqrt{2}\,\max(c_1, 1)$. -/
theorem two_pow_gilesLevelCount_le {α : ℝ} (hα : 0 < α) (c₁ : ℝ) {ε : ℝ} (hε0 : 0 < ε)
    (hε1 : ε ≤ Real.sqrt 2 * max c₁ 1) :
    (2 : ℝ) ^ (gilesLevelCount α c₁ ε : ℝ) ≤ 2 * (Real.sqrt 2 * max c₁ 1 / ε) ^ (1 / α) := by
  have hM : 0 < max c₁ 1 := lt_of_lt_of_le zero_lt_one (le_max_right c₁ 1)
  have hsqrt2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  have harg_ge : 1 ≤ Real.sqrt 2 * max c₁ 1 / ε := (one_le_div hε0).mpr hε1
  have hlogb_nonneg : 0 ≤ Real.logb 2 (Real.sqrt 2 * max c₁ 1 / ε) :=
    Real.logb_nonneg one_lt_two harg_ge
  have hx_nonneg : 0 ≤ Real.logb 2 (Real.sqrt 2 * max c₁ 1 / ε) / α :=
    div_nonneg hlogb_nonneg hα.le
  have hL_le : (gilesLevelCount α c₁ ε : ℝ) ≤
      Real.logb 2 (Real.sqrt 2 * max c₁ 1 / ε) / α + 1 := by
    rw [gilesLevelCount_apply, Nat.cast_add, Nat.cast_one]
    linarith [Nat.floor_le hx_nonneg]
  have hpow_le : (2 : ℝ) ^ (gilesLevelCount α c₁ ε : ℝ) ≤
      (2 : ℝ) ^ (Real.logb 2 (Real.sqrt 2 * max c₁ 1 / ε) / α + 1) :=
    Real.rpow_le_rpow_of_exponent_le one_le_two hL_le
  have harg_pos : 0 < Real.sqrt 2 * max c₁ 1 / ε := lt_of_lt_of_le zero_lt_one harg_ge
  calc (2 : ℝ) ^ (gilesLevelCount α c₁ ε : ℝ)
      ≤ (2 : ℝ) ^ (Real.logb 2 (Real.sqrt 2 * max c₁ 1 / ε) / α + 1) := hpow_le
    _ = 2 * (2 : ℝ) ^ (Real.logb 2 (Real.sqrt 2 * max c₁ 1 / ε) * (1 / α)) := by
        rw [Real.rpow_add zero_lt_two, Real.rpow_one, mul_comm 2, div_eq_mul_one_div]
    _ = 2 * ((2 : ℝ) ^ Real.logb 2 (Real.sqrt 2 * max c₁ 1 / ε)) ^ (1 / α) := by
        rw [Real.rpow_mul zero_le_two]
    _ = 2 * (Real.sqrt 2 * max c₁ 1 / ε) ^ (1 / α) := by
        rw [Real.rpow_logb zero_lt_two (by norm_num) harg_pos]

/-- Explicit logarithmic growth bound for `ProbabilityTheory.gilesLevelCount` on
$\varepsilon \in (0, e^{-1})$. -/
theorem gilesLevelCount_add_one_le {α : ℝ} (hα : 0 < α) (c₁ : ℝ) {ε : ℝ}
    (hε : ε ∈ Set.Ioo 0 (Real.exp (-1))) :
    (gilesLevelCount α c₁ ε : ℝ) + 1 ≤
      ((1 + Real.log (Real.sqrt 2 * max c₁ 1)) / (α * Real.log 2) + 2) * (-Real.log ε) := by
  have hε0 : 0 < ε := hε.1
  have hε_exp : ε < Real.exp (-1) := hε.2
  have hexp_lt_one : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hε1 : ε < 1 := lt_trans hε_exp hexp_lt_one
  have hM : 1 ≤ max c₁ 1 := le_max_right c₁ 1
  have hsqrt2_gt_one : 1 < Real.sqrt 2 := by
    rw [Real.lt_sqrt zero_le_one]
    norm_num
  have hC1_gt_one : 1 < Real.sqrt 2 * max c₁ 1 := by nlinarith
  have hC1_pos : 0 < Real.sqrt 2 * max c₁ 1 := lt_trans zero_lt_one hC1_gt_one
  have harg_ge : 1 ≤ Real.sqrt 2 * max c₁ 1 / ε :=
    (one_le_div hε0).mpr (le_trans hε1.le hC1_gt_one.le)
  have hx_nonneg : 0 ≤ Real.logb 2 (Real.sqrt 2 * max c₁ 1 / ε) / α :=
    div_nonneg (Real.logb_nonneg one_lt_two harg_ge) hα.le
  have hneg_log_gt_one : 1 < -Real.log ε := by
    have hlog_lt : Real.log ε < -1 := by
      have := Real.log_lt_log hε0 hε_exp
      rwa [Real.log_exp] at this
    linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogC_pos : 0 ≤ Real.log (Real.sqrt 2 * max c₁ 1) :=
    (Real.log_pos hC1_gt_one).le
  have hconst_pos : 0 ≤ Real.log (Real.sqrt 2 * max c₁ 1) / (α * Real.log 2) + 2 := by
    positivity
  have hL_le : (gilesLevelCount α c₁ ε : ℝ) + 1 ≤
      Real.logb 2 (Real.sqrt 2 * max c₁ 1 / ε) / α + 2 := by
    rw [gilesLevelCount_apply, Nat.cast_add, Nat.cast_one]
    linarith [Nat.floor_le hx_nonneg]
  have hlogb_eq : Real.logb 2 (Real.sqrt 2 * max c₁ 1 / ε) / α =
      (-Real.log ε) / (α * Real.log 2) +
        Real.log (Real.sqrt 2 * max c₁ 1) / (α * Real.log 2) := by
    rw [Real.logb, Real.log_div hC1_pos.ne' hε0.ne']
    ring
  calc (gilesLevelCount α c₁ ε : ℝ) + 1
      ≤ (-Real.log ε) / (α * Real.log 2) +
          (Real.log (Real.sqrt 2 * max c₁ 1) / (α * Real.log 2) + 2) := by
        linarith [hL_le, hlogb_eq]
    _ ≤ (-Real.log ε) / (α * Real.log 2) +
          (Real.log (Real.sqrt 2 * max c₁ 1) / (α * Real.log 2) + 2) * (-Real.log ε) := by
        gcongr
        exact le_mul_of_one_le_right hconst_pos hneg_log_gt_one.le
    _ = ((1 + Real.log (Real.sqrt 2 * max c₁ 1)) / (α * Real.log 2) + 2) * (-Real.log ε) := by
        ring

/-- Existential logarithmic bound for `ProbabilityTheory.gilesLevelCount` on
$\varepsilon \in (0, e^{-1})$. -/
theorem exists_gilesLevelCount_add_one_le_mul_neg_log {α : ℝ} (hα : 0 < α) (c₁ : ℝ) :
    ∃ K > 0, ∀ ε ∈ Set.Ioo 0 (Real.exp (-1)),
      (gilesLevelCount α c₁ ε : ℝ) + 1 ≤ K * (-Real.log ε) := by
  have hsqrt2_gt_one : 1 < Real.sqrt 2 := by
    rw [Real.lt_sqrt zero_le_one]
    norm_num
  have hC1_gt_one : 1 < Real.sqrt 2 * max c₁ 1 := by
    have hM : 1 ≤ max c₁ 1 := le_max_right c₁ 1
    nlinarith
  have hlogC_pos : 0 < Real.log (Real.sqrt 2 * max c₁ 1) := Real.log_pos hC1_gt_one
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨(1 + Real.log (Real.sqrt 2 * max c₁ 1)) / (α * Real.log 2) + 2, by positivity, ?_⟩
  exact fun ε hε ↦ gilesLevelCount_add_one_le hα c₁ hε

/-- Giles's discrete sample count allocation using the upper geometric envelopes
$\max(c_2, 1) 2^{-\beta \ell}$ and $\max(c_3, 1) 2^{w \ell}$ across levels
$0 \le \ell \le L(\alpha, c_1, \varepsilon)$. -/
noncomputable def gilesEnvelopeSampleCount (α β w c₁ c₂ c₃ ε : ℝ) : ℕ → ℕ :=
  mlmcOptimalSampleCount (gilesLevelCount α c₁ ε + 1) (ε ^ 2)
    (fun ℓ ↦ max c₂ 1 * (2 : ℝ) ^ (-β * (ℓ : ℝ)))
    (fun ℓ ↦ max c₃ 1 * (2 : ℝ) ^ (w * (ℓ : ℝ)))

/-- Definitional expansion of `ProbabilityTheory.gilesEnvelopeSampleCount`. -/
lemma gilesEnvelopeSampleCount_def (α β w c₁ c₂ c₃ ε : ℝ) :
    gilesEnvelopeSampleCount α β w c₁ c₂ c₃ ε =
      mlmcOptimalSampleCount (gilesLevelCount α c₁ ε + 1) (ε ^ 2)
        (fun ℓ ↦ max c₂ 1 * (2 : ℝ) ^ (-β * (ℓ : ℝ)))
        (fun ℓ ↦ max c₃ 1 * (2 : ℝ) ^ (w * (ℓ : ℝ))) :=
  rfl

/-- Definitional evaluation formula for `ProbabilityTheory.gilesEnvelopeSampleCount`. -/
@[simp, grind =]
lemma gilesEnvelopeSampleCount_apply (α β w c₁ c₂ c₃ ε : ℝ) (ℓ : ℕ) :
    gilesEnvelopeSampleCount α β w c₁ c₂ c₃ ε ℓ =
      mlmcOptimalSampleCount (gilesLevelCount α c₁ ε + 1) (ε ^ 2)
        (fun k ↦ max c₂ 1 * (2 : ℝ) ^ (-β * (k : ℝ)))
        (fun k ↦ max c₃ 1 * (2 : ℝ) ^ (w * (k : ℝ))) ℓ :=
  rfl

/-- Strict positivity $N_\ell \ge 1$ of `ProbabilityTheory.gilesEnvelopeSampleCount` at every
active level $0 \le \ell \le L(\alpha, c_1, \varepsilon)$ when $\varepsilon \neq 0$. -/
lemma gilesEnvelopeSampleCount_pos (α β w c₁ c₂ c₃ : ℝ) {ε : ℝ} (hε : ε ≠ 0) {ℓ : ℕ}
    (hℓ : ℓ ≤ gilesLevelCount α c₁ ε) :
    1 ≤ gilesEnvelopeSampleCount α β w c₁ c₂ c₃ ε ℓ := by
  rw [gilesEnvelopeSampleCount_apply]
  refine mlmcOptimalSampleCount_pos (Nat.le_add_left 1 _) (sq_pos_of_ne_zero hε)
    (fun k _ ↦ mul_pos (lt_of_lt_of_le zero_lt_one (le_max_right c₂ 1))
      (Real.rpow_pos_of_pos zero_lt_two _))
    (fun k _ ↦ mul_pos (lt_of_lt_of_le zero_lt_one (le_max_right c₃ 1))
      (Real.rpow_pos_of_pos zero_lt_two _))
    (Nat.lt_succ_of_le hℓ)

/-- Giles's asymptotic complexity cost factor across the three variance-vs-work regimes:
$\varepsilon^{-2}$ when $w < \beta$, $\varepsilon^{-2} (\log \varepsilon)^2$ when $\beta = w$,
and $\varepsilon^{-(2 + (w - \beta) / \alpha)}$ when $\beta < w$. -/
noncomputable def gilesCostFactor (α β w ε : ℝ) : ℝ :=
  if w < β then ε ^ (-(2 : ℝ))
  else if β = w then ε ^ (-(2 : ℝ)) * (Real.log ε) ^ 2
  else ε ^ (-(2 + (w - β) / α))

/-- Definitional expansion of `ProbabilityTheory.gilesCostFactor`. -/
lemma gilesCostFactor_def (α β w ε : ℝ) :
    gilesCostFactor α β w ε =
      if w < β then ε ^ (-(2 : ℝ))
      else if β = w then ε ^ (-(2 : ℝ)) * (Real.log ε) ^ 2
      else ε ^ (-(2 + (w - β) / α)) :=
  rfl

/-- Definitional evaluation formula for `ProbabilityTheory.gilesCostFactor`. -/
@[simp, grind =]
lemma gilesCostFactor_apply (α β w ε : ℝ) :
    gilesCostFactor α β w ε =
      if w < β then ε ^ (-(2 : ℝ))
      else if β = w then ε ^ (-(2 : ℝ)) * (Real.log ε) ^ 2
      else ε ^ (-(2 + (w - β) / α)) :=
  rfl

/-- Evaluation of `ProbabilityTheory.gilesCostFactor` in the variance-dominated regime
$w < \beta$. -/
theorem gilesCostFactor_of_lt (α : ℝ) {β w : ℝ} (h : w < β) (ε : ℝ) :
    gilesCostFactor α β w ε = ε ^ (-(2 : ℝ)) := by
  rw [gilesCostFactor_apply]
  split_ifs
  rfl

/-- Evaluation of `ProbabilityTheory.gilesCostFactor` in the balanced regime $\beta = w$. -/
theorem gilesCostFactor_of_eq (α : ℝ) {β w : ℝ} (h : β = w) (ε : ℝ) :
    gilesCostFactor α β w ε = ε ^ (-(2 : ℝ)) * (Real.log ε) ^ 2 := by
  subst h
  rw [gilesCostFactor_apply]
  split_ifs with hlt heq
  · exact False.elim ((lt_irrefl β) hlt)
  · rfl
  · exact False.elim (heq rfl)

/-- Evaluation of `ProbabilityTheory.gilesCostFactor` in the work-dominated regime $\beta < w$. -/
theorem gilesCostFactor_of_gt (α : ℝ) {β w : ℝ} (h : β < w) (ε : ℝ) :
    gilesCostFactor α β w ε = ε ^ (-(2 + (w - β) / α)) := by
  rw [gilesCostFactor_apply]
  split_ifs with hlt heq
  · exact False.elim (lt_asymm h hlt)
  · exact False.elim (h.ne heq)
  · rfl

/-- Nonnegativity of `ProbabilityTheory.gilesCostFactor` for $\varepsilon \ge 0$. -/
lemma gilesCostFactor_nonneg (α β w : ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    0 ≤ gilesCostFactor α β w ε := by
  rw [gilesCostFactor_apply]
  split_ifs
  · exact Real.rpow_nonneg hε _
  · exact mul_nonneg (Real.rpow_nonneg hε _) (sq_nonneg _)
  · exact Real.rpow_nonneg hε _

/-- Strict positivity of `ProbabilityTheory.gilesCostFactor` for $\varepsilon > 0$ with
$\varepsilon \neq 1$. -/
lemma gilesCostFactor_pos (α β w : ℝ) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≠ 1) :
    0 < gilesCostFactor α β w ε := by
  rw [gilesCostFactor_apply]
  split_ifs
  · exact Real.rpow_pos_of_pos hε0 _
  · exact mul_pos (Real.rpow_pos_of_pos hε0 _)
      (sq_pos_of_ne_zero (Real.log_ne_zero_of_pos_of_ne_one hε0 hε1))
  · exact Real.rpow_pos_of_pos hε0 _

end ProbabilityTheory

end GilesParametersAndCostFactor

section GeometricSumsAndComplexity

open Finset MeasureTheory

namespace ProbabilityTheory

private lemma two_pow_mul_natCast (r : ℝ) (ℓ : ℕ) :
    (2 : ℝ) ^ (r * (ℓ : ℝ)) = ((2 : ℝ) ^ r) ^ ℓ := by
  rw [Real.rpow_mul zero_le_two, Real.rpow_natCast]

/-- Finite geometric sum upper bound for negative base-$2$ exponent $r < 0$:
$\sum_{\ell=0}^L 2^{r \ell} \le (1 - 2^r)^{-1}$. -/
theorem sum_range_two_pow_mul_le_of_neg (L : ℕ) {r : ℝ} (hr : r < 0) :
    ∑ ℓ ∈ range (L + 1), (2 : ℝ) ^ (r * (ℓ : ℝ)) ≤ (1 - (2 : ℝ) ^ r)⁻¹ := by
  have hx_lt : (2 : ℝ) ^ r < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two hr
  have hx_pos : 0 < (2 : ℝ) ^ r := Real.rpow_pos_of_pos zero_lt_two _
  have hsum : ∑ ℓ ∈ range (L + 1), (2 : ℝ) ^ (r * (ℓ : ℝ)) =
      (1 - ((2 : ℝ) ^ r) ^ (L + 1)) / (1 - (2 : ℝ) ^ r) := by
    rw [sum_congr rfl fun ℓ _ ↦ two_pow_mul_natCast r ℓ, geom_sum_eq hx_lt.ne]
    rw [← neg_div_neg_eq, neg_sub, neg_sub]
  rw [hsum, ← one_div]
  refine div_le_div_of_nonneg_right ?_ (sub_pos.mpr hx_lt).le
  linarith [pow_nonneg hx_pos.le (L + 1)]

/-- Exact finite sum evaluation at exponent $r = 0$: $\sum_{\ell=0}^L 2^{0 \cdot \ell} = L + 1$. -/
theorem sum_range_two_pow_mul_eq_of_zero (L : ℕ) :
    ∑ ℓ ∈ range (L + 1), (2 : ℝ) ^ ((0 : ℝ) * (ℓ : ℝ)) = (L : ℝ) + 1 := by
  simp

/-- Finite geometric sum upper bound for positive base-$2$ exponent $r > 0$:
$\sum_{\ell=0}^L 2^{r \ell} \le \frac{2^r}{2^r - 1} 2^{r L}$. -/
theorem sum_range_two_pow_mul_le_of_pos (L : ℕ) {r : ℝ} (hr : 0 < r) :
    ∑ ℓ ∈ range (L + 1), (2 : ℝ) ^ (r * (ℓ : ℝ)) ≤
      ((2 : ℝ) ^ r / ((2 : ℝ) ^ r - 1)) * (2 : ℝ) ^ (r * (L : ℝ)) := by
  have hx_gt : 1 < (2 : ℝ) ^ r := Real.one_lt_rpow one_lt_two hr
  have hden : 0 < (2 : ℝ) ^ r - 1 := sub_pos.mpr hx_gt
  have hsum : ∑ ℓ ∈ range (L + 1), (2 : ℝ) ^ (r * (ℓ : ℝ)) =
      (((2 : ℝ) ^ r) ^ (L + 1) - 1) / ((2 : ℝ) ^ r - 1) := by
    rw [sum_congr rfl fun ℓ _ ↦ two_pow_mul_natCast r ℓ, geom_sum_eq hx_gt.ne']
  rw [hsum, two_pow_mul_natCast, pow_succ', ← mul_div_right_comm]
  exact div_le_div_of_nonneg_right (by linarith) hden.le

/-- Ceiling dominance inequality: when $\alpha \ge \min(\beta, w) / 2$ with $\alpha > 0$
and $\varepsilon \in (0, e^{-1})$, the ceiling overhead exponent $w / \alpha$ is dominated by
`ProbabilityTheory.gilesCostFactor`:
$\varepsilon^{-w / \alpha} \le g(\alpha, \beta, w, \varepsilon)$. -/
theorem rpow_neg_div_le_gilesCostFactor {α β w : ℝ} (hα : 0 < α)
    (hα_min : min β w / 2 ≤ α) {ε : ℝ} (hε : ε ∈ Set.Ioo 0 (Real.exp (-1))) :
    ε ^ (-(w / α)) ≤ gilesCostFactor α β w ε := by
  have hε0 : 0 < ε := hε.1
  have hε1 : ε < 1 := lt_trans hε.2 (Real.exp_lt_one_iff.mpr (by norm_num))
  have hneg_log_gt_one : 1 < -Real.log ε := by
    have hlog_lt : Real.log ε < -1 := by
      have := Real.log_lt_log hε0 hε.2
      rwa [Real.log_exp] at this
    linarith
  have hsq_log : 1 ≤ (Real.log ε) ^ 2 := by
    have h1 : 1 ≤ (-Real.log ε) ^ 2 := one_le_pow₀ hneg_log_gt_one.le
    simpa [neg_sq] using h1
  rcases lt_trichotomy w β with hlt | rfl | hgt
  · rw [gilesCostFactor_of_lt α hlt]
    have hle : w / α ≤ 2 := by
      have hmin : w / 2 ≤ α := by simpa [min_eq_right hlt.le] using hα_min
      exact (div_le_iff₀ hα).mpr (by linarith)
    exact Real.rpow_le_rpow_of_exponent_ge hε0 hε1.le (neg_le_neg hle)
  · rw [gilesCostFactor_of_eq α rfl]
    have hle : w / α ≤ 2 := by
      have hmin : w / 2 ≤ α := by simpa using hα_min
      exact (div_le_iff₀ hα).mpr (by linarith)
    calc ε ^ (-(w / α))
        ≤ ε ^ (-(2 : ℝ)) := Real.rpow_le_rpow_of_exponent_ge hε0 hε1.le (neg_le_neg hle)
      _ ≤ ε ^ (-(2 : ℝ)) * (Real.log ε) ^ 2 :=
        le_mul_of_one_le_right (Real.rpow_nonneg hε0.le _) hsq_log
  · rw [gilesCostFactor_of_gt α hgt]
    have hmin : β / 2 ≤ α := by simpa [min_eq_left hgt.le] using hα_min
    have hle : w / α ≤ 2 + (w - β) / α := by
      have hβα : β / α ≤ 2 := (div_le_iff₀ hα).mpr (by linarith)
      have hsplit : w / α = β / α + (w - β) / α := by ring
      linarith
    exact Real.rpow_le_rpow_of_exponent_ge hε0 hε1.le (neg_le_neg hle)

/-- Explicit theoretical MSE bound $< \varepsilon^2$ for
`ProbabilityTheory.gilesLevelCount` and `ProbabilityTheory.gilesEnvelopeSampleCount`. -/
theorem mlmcTheoreticalMSE_gilesEnvelopeSampleCount_lt
    {α β w c₁ c₂ c₃ ε : ℝ} (hα : 0 < α) (hε : 0 < ε)
    {V : ℕ → ℝ} {B : ℕ → ℝ}
    (hV : ∀ ℓ ≤ gilesLevelCount α c₁ ε, 0 ≤ V ℓ ∧ V ℓ ≤ c₂ * (2 : ℝ) ^ (-β * (ℓ : ℝ)))
    (hB : |B (gilesLevelCount α c₁ ε)| ≤ c₁ * (2 : ℝ) ^ (-α * (gilesLevelCount α c₁ ε : ℝ))) :
    mlmcTheoreticalMSE (gilesLevelCount α c₁ ε + 1)
        (fun ℓ ↦ (gilesEnvelopeSampleCount α β w c₁ c₂ c₃ ε ℓ : ℝ)) V
        (B (gilesLevelCount α c₁ ε)) < ε ^ 2 := by
  let L : ℕ := gilesLevelCount α c₁ ε
  let m : ℕ → ℕ := gilesEnvelopeSampleCount α β w c₁ c₂ c₃ ε
  let Vtilde : ℕ → ℝ := fun ℓ ↦ max c₂ 1 * (2 : ℝ) ^ (-β * (ℓ : ℝ))
  let Ctilde : ℕ → ℝ := fun ℓ ↦ max c₃ 1 * (2 : ℝ) ^ (w * (ℓ : ℝ))
  have hVtilde_pos : ∀ ℓ < L + 1, 0 < Vtilde ℓ := fun ℓ _ ↦
    mul_pos (lt_of_lt_of_le zero_lt_one (le_max_right c₂ 1)) (Real.rpow_pos_of_pos zero_lt_two _)
  have hCtilde_pos : ∀ ℓ < L + 1, 0 < Ctilde ℓ := fun ℓ _ ↦
    mul_pos (lt_of_lt_of_le zero_lt_one (le_max_right c₃ 1)) (Real.rpow_pos_of_pos zero_lt_two _)
  have hvar_tilde : mlmcTotalVariance (L + 1) (fun ℓ ↦ (m ℓ : ℝ)) Vtilde ≤ ε ^ 2 / 2 :=
    mlmcTotalVariance_mlmcOptimalSampleCount_le (Nat.le_add_left 1 L) (sq_pos_of_ne_zero hε.ne')
      hVtilde_pos hCtilde_pos
  have hvar_le : mlmcTotalVariance (L + 1) (fun ℓ ↦ (m ℓ : ℝ)) V ≤
      mlmcTotalVariance (L + 1) (fun ℓ ↦ (m ℓ : ℝ)) Vtilde := by
    rw [mlmcTotalVariance_apply, mlmcTotalVariance_apply]
    refine sum_le_sum fun ℓ hℓ ↦ ?_
    have hℓ_le : ℓ ≤ L := Nat.lt_succ_iff.mp (mem_range.mp hℓ)
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    calc V ℓ ≤ c₂ * (2 : ℝ) ^ (-β * (ℓ : ℝ)) := (hV ℓ hℓ_le).2
      _ ≤ max c₂ 1 * (2 : ℝ) ^ (-β * (ℓ : ℝ)) :=
          mul_le_mul_of_nonneg_right (le_max_left c₂ 1) (Real.rpow_nonneg zero_le_two _)
  have hbias_abs : |B L| < ε / Real.sqrt 2 :=
    lt_of_le_of_lt hB (mul_two_pow_neg_gilesLevelCount_lt hα c₁ hε)
  have hbias_sq : B L ^ 2 < ε ^ 2 / 2 := by
    have hsq : |B L| ^ 2 < (ε / Real.sqrt 2) ^ 2 :=
      pow_lt_pow_left₀ hbias_abs (abs_nonneg _) two_ne_zero
    rw [sq_abs, div_pow, Real.sq_sqrt zero_le_two] at hsq
    exact hsq
  rw [mlmcTheoreticalMSE_apply]
  linarith

private lemma two_pow_gilesLevelCount_rpow_le {α p : ℝ} (hα : 0 < α) (hp : 0 < p) (c₁ : ℝ)
    {ε : ℝ} (hε : ε ∈ Set.Ioo 0 (Real.exp (-1))) :
    ((2 : ℝ) ^ (gilesLevelCount α c₁ ε : ℝ)) ^ p ≤
      (2 * (Real.sqrt 2 * max c₁ 1) ^ (1 / α)) ^ p * ε ^ (-(p / α)) := by
  have hε0 : 0 < ε := hε.1
  have hε1 : ε < 1 := lt_trans hε.2 (Real.exp_lt_one_iff.mpr (by norm_num))
  have hsqrt2_gt : 1 < Real.sqrt 2 := by rw [Real.lt_sqrt zero_le_one]; norm_num
  have hC1_gt : 1 < Real.sqrt 2 * max c₁ 1 := by
    have : 1 ≤ max c₁ 1 := le_max_right c₁ 1
    nlinarith
  let A : ℝ := 2 * (Real.sqrt 2 * max c₁ 1) ^ (1 / α)
  have hA_pos : 0 < A := by positivity
  have h2L : (2 : ℝ) ^ (gilesLevelCount α c₁ ε : ℝ) ≤ A * ε ^ (-(1 / α)) := by
    calc (2 : ℝ) ^ (gilesLevelCount α c₁ ε : ℝ)
        ≤ 2 * (Real.sqrt 2 * max c₁ 1 / ε) ^ (1 / α) :=
          two_pow_gilesLevelCount_le hα c₁ hε0 (le_trans hε1.le hC1_gt.le)
      _ = 2 * ((Real.sqrt 2 * max c₁ 1) ^ (1 / α) / ε ^ (1 / α)) := by
          rw [Real.div_rpow (by positivity) hε0.le]
      _ = A * ε ^ (-(1 / α)) := by
          rw [Real.rpow_neg hε0.le, div_eq_mul_inv]; ring
  have h1 : ((2 : ℝ) ^ (gilesLevelCount α c₁ ε : ℝ)) ^ p ≤ (A * ε ^ (-(1 / α))) ^ p :=
    Real.rpow_le_rpow (Real.rpow_nonneg zero_le_two _) h2L hp.le
  rw [Real.mul_rpow hA_pos.le (Real.rpow_nonneg hε0.le _), ← Real.rpow_mul hε0.le] at h1
  rw [show -(1 / α) * p = -(p / α) by ring] at h1
  exact h1

private lemma gilesCost_term1_le {α β w : ℝ} (hα : 0 < α) (c₁ c₂ c₃ : ℝ) :
    ∃ C₁ > 0, ∀ ε ∈ Set.Ioo 0 (Real.exp (-1)),
      (2 / ε ^ 2) * (∑ ℓ ∈ range (gilesLevelCount α c₁ ε + 1),
        Real.sqrt (max c₂ 1 * (2 : ℝ) ^ (-β * (ℓ : ℝ)) *
          (max c₃ 1 * (2 : ℝ) ^ (w * (ℓ : ℝ))))) ^ 2 ≤
        C₁ * gilesCostFactor α β w ε := by
  let M₁ : ℝ := max c₁ 1
  let M₂ : ℝ := max c₂ 1
  let M₃ : ℝ := max c₃ 1
  have hM₁ : 1 ≤ M₁ := le_max_right c₁ 1
  have hM₂ : 1 ≤ M₂ := le_max_right c₂ 1
  have hM₃ : 1 ≤ M₃ := le_max_right c₃ 1
  have hsqrt2_gt : 1 < Real.sqrt 2 := by rw [Real.lt_sqrt zero_le_one]; norm_num
  have hC1_gt : 1 < Real.sqrt 2 * M₁ := by nlinarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  let K : ℝ := (1 + Real.log (Real.sqrt 2 * M₁)) / (α * Real.log 2) + 2
  have hK_pos : 0 < K := by
    have : 0 < Real.log (Real.sqrt 2 * M₁) := Real.log_pos hC1_gt
    positivity
  let A : ℝ := 2 * (Real.sqrt 2 * M₁) ^ (1 / α)
  have hA_pos : 0 < A := by positivity
  have hsqrt_eq : ∀ ℓ : ℕ, Real.sqrt (M₂ * (2 : ℝ) ^ (-β * (ℓ : ℝ)) *
      (M₃ * (2 : ℝ) ^ (w * (ℓ : ℝ)))) =
      Real.sqrt (M₂ * M₃) * (2 : ℝ) ^ (((w - β) / 2) * (ℓ : ℝ)) := by
    intro ℓ
    have hprod : M₂ * (2 : ℝ) ^ (-β * (ℓ : ℝ)) * (M₃ * (2 : ℝ) ^ (w * (ℓ : ℝ))) =
        (M₂ * M₃) * ((2 : ℝ) ^ (((w - β) / 2) * (ℓ : ℝ))) ^ 2 := by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul zero_le_two,
        mul_mul_mul_comm, ← Real.rpow_add zero_lt_two]
      congr 2; push_cast; ring
    rw [hprod, Real.sqrt_mul (by positivity), Real.sqrt_sq (Real.rpow_nonneg zero_le_two _)]
  rcases lt_trichotomy w β with hlt | heq | hgt
  · have hr_lt : (2 : ℝ) ^ ((w - β) / 2) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
    have hden : 0 < 1 - (2 : ℝ) ^ ((w - β) / 2) := sub_pos.mpr hr_lt
    refine ⟨2 * M₂ * M₃ * ((1 - (2 : ℝ) ^ ((w - β) / 2))⁻¹) ^ 2, by positivity, fun ε hε ↦ ?_⟩
    have hε0 : 0 < ε := hε.1
    rw [gilesCostFactor_of_lt α hlt]
    have hS := sum_range_two_pow_mul_le_of_neg (gilesLevelCount α c₁ ε) (r := (w - β) / 2)
      (by linarith)
    have hS_sq : (∑ ℓ ∈ range (gilesLevelCount α c₁ ε + 1),
        (2 : ℝ) ^ (((w - β) / 2) * (ℓ : ℝ))) ^ 2 ≤ ((1 - (2 : ℝ) ^ ((w - β) / 2))⁻¹) ^ 2 :=
      pow_le_pow_left₀ (sum_nonneg fun _ _ ↦ Real.rpow_nonneg zero_le_two _) hS 2
    rw [sum_congr rfl fun ℓ _ ↦ hsqrt_eq ℓ, ← mul_sum, mul_pow, Real.sq_sqrt (by positivity)]
    have hcoef : 0 ≤ 2 * M₂ * M₃ * ε ^ (-(2 : ℝ)) :=
      mul_nonneg (by positivity) (Real.rpow_nonneg hε0.le _)
    calc (2 / ε ^ 2) * (M₂ * M₃ * (∑ ℓ ∈ range (gilesLevelCount α c₁ ε + 1),
            (2 : ℝ) ^ (((w - β) / 2) * (ℓ : ℝ))) ^ 2)
        = 2 * M₂ * M₃ * ε ^ (-(2 : ℝ)) * (∑ ℓ ∈ range (gilesLevelCount α c₁ ε + 1),
            (2 : ℝ) ^ (((w - β) / 2) * (ℓ : ℝ))) ^ 2 := by
          rw [Real.rpow_neg hε0.le, Real.rpow_two]; ring
      _ ≤ 2 * M₂ * M₃ * ε ^ (-(2 : ℝ)) * ((1 - (2 : ℝ) ^ ((w - β) / 2))⁻¹) ^ 2 :=
          mul_le_mul_of_nonneg_left hS_sq hcoef
      _ = 2 * M₂ * M₃ * ((1 - (2 : ℝ) ^ ((w - β) / 2))⁻¹) ^ 2 * ε ^ (-(2 : ℝ)) := by ring
  · refine ⟨2 * M₂ * M₃ * K ^ 2, by positivity, fun ε hε ↦ ?_⟩
    have hε0 : 0 < ε := hε.1
    rw [gilesCostFactor_of_eq α heq.symm, sum_congr rfl fun ℓ _ ↦ hsqrt_eq ℓ]
    simp only [show (w - β) / 2 = 0 by linarith, zero_mul, Real.rpow_zero, mul_one,
      sum_const, card_range, nsmul_eq_mul, mul_pow, Nat.cast_add, Nat.cast_one]
    rw [Real.sq_sqrt (by positivity)]
    have hL_le := gilesLevelCount_add_one_le hα c₁ hε
    have hL_sq : ((gilesLevelCount α c₁ ε : ℝ) + 1) ^ 2 ≤ K ^ 2 * (Real.log ε) ^ 2 := by
      calc ((gilesLevelCount α c₁ ε : ℝ) + 1) ^ 2
          ≤ (K * (-Real.log ε)) ^ 2 := pow_le_pow_left₀ (by positivity) hL_le 2
        _ = K ^ 2 * (Real.log ε) ^ 2 := by ring
    have hcoef : 0 ≤ 2 * M₂ * M₃ * ε ^ (-(2 : ℝ)) :=
      mul_nonneg (by positivity) (Real.rpow_nonneg hε0.le _)
    calc (2 / ε ^ 2) * (((gilesLevelCount α c₁ ε : ℝ) + 1) ^ 2 * (M₂ * M₃))
        = 2 * M₂ * M₃ * ε ^ (-(2 : ℝ)) * ((gilesLevelCount α c₁ ε : ℝ) + 1) ^ 2 := by
          rw [Real.rpow_neg hε0.le, Real.rpow_two]; ring
      _ ≤ 2 * M₂ * M₃ * ε ^ (-(2 : ℝ)) * (K ^ 2 * (Real.log ε) ^ 2) :=
          mul_le_mul_of_nonneg_left hL_sq hcoef
      _ = 2 * M₂ * M₃ * K ^ 2 * (ε ^ (-(2 : ℝ)) * (Real.log ε) ^ 2) := by ring
  · have hr_gt : 1 < (2 : ℝ) ^ ((w - β) / 2) := Real.one_lt_rpow one_lt_two (by linarith)
    have hden : 0 < (2 : ℝ) ^ ((w - β) / 2) - 1 := sub_pos.mpr hr_gt
    let R : ℝ := (2 : ℝ) ^ ((w - β) / 2) / ((2 : ℝ) ^ ((w - β) / 2) - 1)
    refine ⟨2 * M₂ * M₃ * R ^ 2 * A ^ (w - β), by positivity, fun ε hε ↦ ?_⟩
    have hε0 : 0 < ε := hε.1
    rw [gilesCostFactor_of_gt α hgt]
    let L : ℕ := gilesLevelCount α c₁ ε
    have hS := sum_range_two_pow_mul_le_of_pos L (r := (w - β) / 2) (by linarith)
    have hS_sq : (∑ ℓ ∈ range (L + 1), (2 : ℝ) ^ (((w - β) / 2) * (ℓ : ℝ))) ^ 2 ≤
        (R * (2 : ℝ) ^ (((w - β) / 2) * (L : ℝ))) ^ 2 :=
      pow_le_pow_left₀ (sum_nonneg fun _ _ ↦ Real.rpow_nonneg zero_le_two _) hS 2
    have hpow_sq : ((2 : ℝ) ^ (((w - β) / 2) * (L : ℝ))) ^ 2 = ((2 : ℝ) ^ (L : ℝ)) ^ (w - β) := by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul zero_le_two,
        ← Real.rpow_mul zero_le_two]
      congr 1; push_cast; ring
    have hrpow_le := two_pow_gilesLevelCount_rpow_le hα (sub_pos.mpr hgt) c₁ hε
    have hcomb_exp : ε ^ (-(2 : ℝ)) * ε ^ (-((w - β) / α)) = ε ^ (-(2 + (w - β) / α)) := by
      rw [← Real.rpow_add hε0]; congr 1; ring
    have hcoef : 0 ≤ 2 * M₂ * M₃ * ε ^ (-(2 : ℝ)) :=
      mul_nonneg (by positivity) (Real.rpow_nonneg hε0.le _)
    rw [sum_congr rfl fun ℓ _ ↦ hsqrt_eq ℓ, ← mul_sum, mul_pow, Real.sq_sqrt (by positivity)]
    calc (2 / ε ^ 2) * (M₂ * M₃ * (∑ ℓ ∈ range (L + 1),
            (2 : ℝ) ^ (((w - β) / 2) * (ℓ : ℝ))) ^ 2)
        = 2 * M₂ * M₃ * ε ^ (-(2 : ℝ)) * (∑ ℓ ∈ range (L + 1),
            (2 : ℝ) ^ (((w - β) / 2) * (ℓ : ℝ))) ^ 2 := by
          rw [Real.rpow_neg hε0.le, Real.rpow_two]; ring
      _ ≤ 2 * M₂ * M₃ * ε ^ (-(2 : ℝ)) * (R * (2 : ℝ) ^ (((w - β) / 2) * (L : ℝ))) ^ 2 :=
          mul_le_mul_of_nonneg_left hS_sq hcoef
      _ = 2 * M₂ * M₃ * R ^ 2 * ε ^ (-(2 : ℝ)) * ((2 : ℝ) ^ (L : ℝ)) ^ (w - β) := by
          rw [mul_pow, hpow_sq]; ring
      _ ≤ 2 * M₂ * M₃ * R ^ 2 * ε ^ (-(2 : ℝ)) * (A ^ (w - β) * ε ^ (-((w - β) / α))) :=
          mul_le_mul_of_nonneg_left hrpow_le (by positivity)
      _ = 2 * M₂ * M₃ * R ^ 2 * A ^ (w - β) * ε ^ (-(2 + (w - β) / α)) := by
          rw [← hcomb_exp]; ring

private lemma gilesCost_term2_le {α β w : ℝ} (hα : 0 < α) (hw : 0 < w)
    (hα_min : min β w / 2 ≤ α) (c₁ c₃ : ℝ) :
    ∃ C₂ > 0, ∀ ε ∈ Set.Ioo 0 (Real.exp (-1)),
      ∑ ℓ ∈ range (gilesLevelCount α c₁ ε + 1), max c₃ 1 * (2 : ℝ) ^ (w * (ℓ : ℝ)) ≤
        C₂ * gilesCostFactor α β w ε := by
  let M₁ : ℝ := max c₁ 1
  let M₃ : ℝ := max c₃ 1
  have hM₁ : 1 ≤ M₁ := le_max_right c₁ 1
  have hM₃ : 1 ≤ M₃ := le_max_right c₃ 1
  have h2w_gt : 1 < (2 : ℝ) ^ w := Real.one_lt_rpow one_lt_two hw
  have hden : 0 < (2 : ℝ) ^ w - 1 := sub_pos.mpr h2w_gt
  let A : ℝ := 2 * (Real.sqrt 2 * M₁) ^ (1 / α)
  have hA_pos : 0 < A := by positivity
  let C₂ : ℝ := M₃ * ((2 : ℝ) ^ w / ((2 : ℝ) ^ w - 1)) * A ^ w
  refine ⟨C₂, by positivity, fun ε hε ↦ ?_⟩
  let L : ℕ := gilesLevelCount α c₁ ε
  have hS2 := sum_range_two_pow_mul_le_of_pos L hw
  have hpow_w : (2 : ℝ) ^ (w * (L : ℝ)) = ((2 : ℝ) ^ (L : ℝ)) ^ w := by
    rw [← Real.rpow_mul zero_le_two, mul_comm w (L : ℝ)]
  have hrpow_w := two_pow_gilesLevelCount_rpow_le hα hw c₁ hε
  have hdom : ε ^ (-(w / α)) ≤ gilesCostFactor α β w ε :=
    rpow_neg_div_le_gilesCostFactor hα hα_min hε
  have hratio_w : 0 ≤ (2 : ℝ) ^ w / ((2 : ℝ) ^ w - 1) :=
    div_nonneg (Real.rpow_nonneg zero_le_two _) hden.le
  calc ∑ ℓ ∈ range (L + 1), M₃ * (2 : ℝ) ^ (w * (ℓ : ℝ))
      = M₃ * ∑ ℓ ∈ range (L + 1), (2 : ℝ) ^ (w * (ℓ : ℝ)) := by rw [← mul_sum]
    _ ≤ M₃ * (((2 : ℝ) ^ w / ((2 : ℝ) ^ w - 1)) * (2 : ℝ) ^ (w * (L : ℝ))) :=
        mul_le_mul_of_nonneg_left hS2 (by positivity)
    _ = M₃ * ((2 : ℝ) ^ w / ((2 : ℝ) ^ w - 1)) * ((2 : ℝ) ^ (L : ℝ)) ^ w := by
        rw [hpow_w]; ring
    _ ≤ M₃ * ((2 : ℝ) ^ w / ((2 : ℝ) ^ w - 1)) * (A ^ w * ε ^ (-(w / α))) :=
        mul_le_mul_of_nonneg_left hrpow_w (mul_nonneg (by positivity) hratio_w)
    _ = C₂ * ε ^ (-(w / α)) := by dsimp [C₂]; ring
    _ ≤ C₂ * gilesCostFactor α β w ε := mul_le_mul_of_nonneg_left hdom (by positivity)

/-- Explicit uniform cost upper bound for `ProbabilityTheory.gilesEnvelopeSampleCount` across
$\varepsilon \in (0, e^{-1})$, with $c_4 > 0$ depending only on $(\alpha, \beta, w, c_1, c_2, c_3)$.
-/
theorem exists_mlmcTotalCost_gilesEnvelopeSampleCount_le
    {α β w : ℝ} (hα : 0 < α) (hw : 0 < w) (hα_min : min β w / 2 ≤ α)
    (c₁ c₂ c₃ : ℝ) :
    ∃ c₄ > 0, ∀ ε ∈ Set.Ioo 0 (Real.exp (-1)), ∀ C : ℕ → ℝ,
      (∀ ℓ ≤ gilesLevelCount α c₁ ε, 0 ≤ C ℓ ∧ C ℓ ≤ c₃ * (2 : ℝ) ^ (w * (ℓ : ℝ))) →
      mlmcTotalCost (gilesLevelCount α c₁ ε + 1)
        (fun ℓ ↦ (gilesEnvelopeSampleCount α β w c₁ c₂ c₃ ε ℓ : ℝ)) C ≤
        c₄ * gilesCostFactor α β w ε := by
  obtain ⟨C₁, hC₁_pos, hterm1⟩ := gilesCost_term1_le (β := β) (w := w) hα c₁ c₂ c₃
  obtain ⟨C₂, hC₂_pos, hterm2⟩ := gilesCost_term2_le hα hw hα_min c₁ c₃
  refine ⟨C₁ + C₂, add_pos hC₁_pos hC₂_pos, fun ε hε C hC ↦ ?_⟩
  let L : ℕ := gilesLevelCount α c₁ ε
  let m : ℕ → ℕ := gilesEnvelopeSampleCount α β w c₁ c₂ c₃ ε
  let Vtilde : ℕ → ℝ := fun ℓ ↦ max c₂ 1 * (2 : ℝ) ^ (-β * (ℓ : ℝ))
  let Ctilde : ℕ → ℝ := fun ℓ ↦ max c₃ 1 * (2 : ℝ) ^ (w * (ℓ : ℝ))
  have hcost_C_le : mlmcTotalCost (L + 1) (fun ℓ ↦ (m ℓ : ℝ)) C ≤
      mlmcTotalCost (L + 1) (fun ℓ ↦ (m ℓ : ℝ)) Ctilde := by
    rw [mlmcTotalCost_apply, mlmcTotalCost_apply]
    refine sum_le_sum fun ℓ hℓ ↦ ?_
    have hℓ_le : ℓ ≤ L := Nat.lt_succ_iff.mp (mem_range.mp hℓ)
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    calc C ℓ ≤ c₃ * (2 : ℝ) ^ (w * (ℓ : ℝ)) := (hC ℓ hℓ_le).2
      _ ≤ max c₃ 1 * (2 : ℝ) ^ (w * (ℓ : ℝ)) :=
          mul_le_mul_of_nonneg_right (le_max_left c₃ 1) (Real.rpow_nonneg zero_le_two _)
  have hcost_tilde_le : mlmcTotalCost (L + 1) (fun ℓ ↦ (m ℓ : ℝ)) Ctilde ≤
      (2 / ε ^ 2) * (∑ ℓ ∈ range (L + 1), Real.sqrt (Vtilde ℓ * Ctilde ℓ)) ^ 2 +
        ∑ ℓ ∈ range (L + 1), Ctilde ℓ :=
    mlmcTotalCost_mlmcOptimalSampleCount_le (sq_nonneg ε)
      (fun ℓ _ ↦ mul_nonneg (by positivity) (Real.rpow_nonneg zero_le_two _))
      (fun ℓ _ ↦ mul_nonneg (by positivity) (Real.rpow_nonneg zero_le_two _))
  calc mlmcTotalCost (L + 1) (fun ℓ ↦ (m ℓ : ℝ)) C
      ≤ mlmcTotalCost (L + 1) (fun ℓ ↦ (m ℓ : ℝ)) Ctilde := hcost_C_le
    _ ≤ (2 / ε ^ 2) * (∑ ℓ ∈ range (L + 1), Real.sqrt (Vtilde ℓ * Ctilde ℓ)) ^ 2 +
          ∑ ℓ ∈ range (L + 1), Ctilde ℓ := hcost_tilde_le
    _ ≤ C₁ * gilesCostFactor α β w ε + C₂ * gilesCostFactor α β w ε :=
        add_le_add (hterm1 ε hε) (hterm2 ε hε)
    _ = (C₁ + C₂) * gilesCostFactor α β w ε := by ring

/-- **Giles's Multilevel Monte Carlo Complexity Theorem (abstract deterministic form)**:
given weak bias decay $|B_\ell| \le c_1 2^{-\alpha \ell}$, variance bound
$0 \le V_\ell \le c_2 2^{-\beta \ell}$, and work growth $0 \le C_\ell \le c_3 2^{w \ell}$
with $\alpha, w > 0$, $\beta \in \mathbb{R}$, and $\alpha \ge \min(\beta, w) / 2$, there exists a
uniform constant $c_4 > 0$ such that for every $\varepsilon \in (0, e^{-1})$ there exist a finest
level $L$ and positive sample counts $m_\ell \ge 1$ ($0 \le \ell \le L$) achieving theoretical MSE
$< \varepsilon^2$ at total computational cost $\le c_4\,g(\alpha, \beta, w, \varepsilon)$. -/
theorem giles_mlmc_complexity_bounds
    {α β w c₁ c₂ c₃ : ℝ} (hα : 0 < α) (hw : 0 < w)
    (hα_min : min β w / 2 ≤ α) {V C B : ℕ → ℝ}
    (hV : ∀ ℓ, 0 ≤ V ℓ ∧ V ℓ ≤ c₂ * (2 : ℝ) ^ (-β * (ℓ : ℝ)))
    (hC : ∀ ℓ, 0 ≤ C ℓ ∧ C ℓ ≤ c₃ * (2 : ℝ) ^ (w * (ℓ : ℝ)))
    (hB : ∀ ℓ, |B ℓ| ≤ c₁ * (2 : ℝ) ^ (-α * (ℓ : ℝ))) :
    ∃ c₄ > 0, ∀ ε ∈ Set.Ioo 0 (Real.exp (-1)),
      ∃ L : ℕ, ∃ m : ℕ → ℕ,
        (∀ ℓ ≤ L, 1 ≤ m ℓ) ∧
          mlmcTheoreticalMSE (L + 1) (fun ℓ ↦ (m ℓ : ℝ)) V (B L) < ε ^ 2 ∧
          mlmcTotalCost (L + 1) (fun ℓ ↦ (m ℓ : ℝ)) C ≤
            c₄ * gilesCostFactor α β w ε := by
  obtain ⟨c₄, hc₄_pos, hcost⟩ :=
    exists_mlmcTotalCost_gilesEnvelopeSampleCount_le hα hw hα_min c₁ c₂ c₃
  refine ⟨c₄, hc₄_pos, fun ε hε ↦ ?_⟩
  refine ⟨gilesLevelCount α c₁ ε, gilesEnvelopeSampleCount α β w c₁ c₂ c₃ ε, ?_, ?_, ?_⟩
  · exact fun ℓ hℓ ↦ gilesEnvelopeSampleCount_pos α β w c₁ c₂ c₃ hε.1.ne' hℓ
  · exact mlmcTheoreticalMSE_gilesEnvelopeSampleCount_lt hα hε.1
      (fun ℓ _ ↦ hV ℓ) (hB (gilesLevelCount α c₁ ε))
  · exact hcost ε hε C (fun ℓ _ ↦ hC ℓ)

/-- Single-tolerance measure-theoretic MSE bound $< \varepsilon^2$ for
`ProbabilityTheory.randomMLMCEstimator` under `ProbabilityTheory.gilesLevelCount` and
`ProbabilityTheory.gilesEnvelopeSampleCount`. -/
theorem meanSquaredError_randomMLMCEstimator_gilesEnvelopeSampleCount_lt
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {α β w c₁ c₂ c₃ ε : ℝ} (hα : 0 < α) (hε : 0 < ε)
    {g : Ω → ℝ} {gHat : ℕ → Ω → ℝ} {Y : ℕ → ℕ → Ω → ℝ} {V : ℕ → ℝ}
    (hintG : Integrable g μ)
    (hintGHat : ∀ ℓ ≤ gilesLevelCount α c₁ ε, Integrable (gHat ℓ) μ)
    (hmem : ∀ ℓ ≤ gilesLevelCount α c₁ ε,
      ∀ n < gilesEnvelopeSampleCount α β w c₁ c₂ c₃ ε ℓ, MemLp (Y ℓ n) 2 μ)
    (hindep : (↑((range (gilesLevelCount α c₁ ε + 1)).sigma
      (fun ℓ ↦ range (gilesEnvelopeSampleCount α β w c₁ c₂ c₃ ε ℓ))) :
      Set (Σ _ : ℕ, ℕ)).Pairwise (fun p q ↦ IndepFun (Y p.1 p.2) (Y q.1 q.2) μ))
    (hmean : ∀ ℓ ≤ gilesLevelCount α c₁ ε,
      ∀ n < gilesEnvelopeSampleCount α β w c₁ c₂ c₃ ε ℓ,
      ∫ ω, Y ℓ n ω ∂μ = ∫ ω, mlmcLevelDiff gHat ℓ ω ∂μ)
    (hvar : ∀ ℓ ≤ gilesLevelCount α c₁ ε,
      ∀ n < gilesEnvelopeSampleCount α β w c₁ c₂ c₃ ε ℓ,
      variance (Y ℓ n) μ = V ℓ)
    (hV : ∀ ℓ ≤ gilesLevelCount α c₁ ε, V ℓ ≤ c₂ * (2 : ℝ) ^ (-β * (ℓ : ℝ)))
    (hB : |∫ ω, (gHat (gilesLevelCount α c₁ ε) ω - g ω) ∂μ| ≤
      c₁ * (2 : ℝ) ^ (-α * (gilesLevelCount α c₁ ε : ℝ))) :
    meanSquaredError
        (randomMLMCEstimator (gilesLevelCount α c₁ ε + 1)
          (gilesEnvelopeSampleCount α β w c₁ c₂ c₃ ε) Y)
        (∫ ω, g ω ∂μ) μ < ε ^ 2 := by
  let L : ℕ := gilesLevelCount α c₁ ε
  let m : ℕ → ℕ := gilesEnvelopeSampleCount α β w c₁ c₂ c₃ ε
  have hm_pos : ∀ ℓ < L + 1, 0 < m ℓ :=
    fun ℓ hℓ ↦ gilesEnvelopeSampleCount_pos α β w c₁ c₂ c₃ hε.ne' (Nat.lt_succ_iff.mp hℓ)
  have hmse_eq : meanSquaredError (randomMLMCEstimator (L + 1) m Y) (∫ ω, g ω ∂μ) μ =
      mlmcTheoreticalMSE (L + 1) (fun ℓ ↦ (m ℓ : ℝ)) V (∫ ω, (gHat L ω - g ω) ∂μ) := by
    simpa [L, m] using meanSquaredError_randomMLMCEstimator_eq_mlmcTheoreticalMSE
      (Nat.le_add_left 1 L) hm_pos
      (fun ℓ hℓ ↦ hintGHat ℓ (Nat.lt_succ_iff.mp hℓ)) hintG
      (fun ℓ hℓ ↦ hmem ℓ (Nat.lt_succ_iff.mp hℓ)) hindep
      (fun ℓ hℓ ↦ hmean ℓ (Nat.lt_succ_iff.mp hℓ))
      (fun ℓ hℓ ↦ hvar ℓ (Nat.lt_succ_iff.mp hℓ))
  have hV_full : ∀ ℓ ≤ L, 0 ≤ V ℓ ∧ V ℓ ≤ c₂ * (2 : ℝ) ^ (-β * (ℓ : ℝ)) := by
    intro ℓ hℓ
    refine ⟨?_, hV ℓ hℓ⟩
    rw [← hvar ℓ hℓ 0 (hm_pos ℓ (Nat.lt_succ_of_le hℓ))]
    exact variance_nonneg _ μ
  rw [hmse_eq]
  exact mlmcTheoreticalMSE_gilesEnvelopeSampleCount_lt hα hε hV_full
    (B := fun k ↦ ∫ ω, (gHat k ω - g ω) ∂μ) hB

/-- **Giles's Multilevel Monte Carlo Complexity Theorem (measure-theoretic probability-space
form)**: on a probability space $(\Omega, \mu)$, for level approximations $(\widehat{g}_\ell)$ to
$g \in L^1(\mu)$ and pairwise independent $L^2(\mu)$ level samples $(Y_{\ell, n})$ satisfying
$\mathbb{E}_\mu[Y_{\ell, n}] = \mathbb{E}_\mu[\Delta_\ell \widehat{g}]$,
$\mathrm{Var}_\mu(Y_{\ell, n}) = V_\ell \le c_2 2^{-\beta \ell}$,
$|\mathbb{E}_\mu[\widehat{g}_\ell - g]| \le c_1 2^{-\alpha \ell}$, and level costs
$0 \le C_\ell \le c_3 2^{w \ell}$ with $\alpha, w > 0$, $\beta \in \mathbb{R}$, and
$\alpha \ge \min(\beta, w) / 2$, there exists $c_4 > 0$ such that for all
$\varepsilon \in (0, e^{-1})$, some $(L, m)$ with $m_\ell \ge 1$ achieves
$\mathrm{MSE}(\widehat{Q}^{\mathrm{ML}}_{L+1, m}(Y), \mathbb{E}_\mu[g]; \mu) < \varepsilon^2$ and
$\mathcal{C}_{L+1}(m, C) \le c_4\,g(\alpha, \beta, w, \varepsilon)$. -/
theorem giles_randomMLMCEstimator_complexity
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {α β w c₁ c₂ c₃ : ℝ} (hα : 0 < α) (hw : 0 < w)
    (hα_min : min β w / 2 ≤ α)
    {g : Ω → ℝ} {gHat : ℕ → Ω → ℝ} {Y : ℕ → ℕ → Ω → ℝ} {V C : ℕ → ℝ}
    (hintG : Integrable g μ) (hintGHat : ∀ ℓ, Integrable (gHat ℓ) μ)
    (hmem : ∀ ℓ n, MemLp (Y ℓ n) 2 μ)
    (hindep : Pairwise (fun p q : Σ _ : ℕ, ℕ ↦ IndepFun (Y p.1 p.2) (Y q.1 q.2) μ))
    (hmean : ∀ ℓ n, ∫ ω, Y ℓ n ω ∂μ = ∫ ω, mlmcLevelDiff gHat ℓ ω ∂μ)
    (hvar : ∀ ℓ n, variance (Y ℓ n) μ = V ℓ)
    (hB : ∀ ℓ, |∫ ω, (gHat ℓ ω - g ω) ∂μ| ≤ c₁ * (2 : ℝ) ^ (-α * (ℓ : ℝ)))
    (hV : ∀ ℓ, V ℓ ≤ c₂ * (2 : ℝ) ^ (-β * (ℓ : ℝ)))
    (hC : ∀ ℓ, 0 ≤ C ℓ ∧ C ℓ ≤ c₃ * (2 : ℝ) ^ (w * (ℓ : ℝ))) :
    ∃ c₄ > 0, ∀ ε ∈ Set.Ioo 0 (Real.exp (-1)),
      ∃ L : ℕ, ∃ m : ℕ → ℕ,
        (∀ ℓ ≤ L, 1 ≤ m ℓ) ∧
          meanSquaredError (randomMLMCEstimator (L + 1) m Y) (∫ ω, g ω ∂μ) μ < ε ^ 2 ∧
          mlmcTotalCost (L + 1) (fun ℓ ↦ (m ℓ : ℝ)) C ≤ c₄ * gilesCostFactor α β w ε := by
  obtain ⟨c₄, hc₄_pos, hcost⟩ :=
    exists_mlmcTotalCost_gilesEnvelopeSampleCount_le hα hw hα_min c₁ c₂ c₃
  refine ⟨c₄, hc₄_pos, fun ε hε ↦ ?_⟩
  refine ⟨gilesLevelCount α c₁ ε, gilesEnvelopeSampleCount α β w c₁ c₂ c₃ ε, ?_, ?_, ?_⟩
  · exact fun ℓ hℓ ↦ gilesEnvelopeSampleCount_pos α β w c₁ c₂ c₃ hε.1.ne' hℓ
  · exact meanSquaredError_randomMLMCEstimator_gilesEnvelopeSampleCount_lt hα hε.1 hintG
      (fun ℓ _ ↦ hintGHat ℓ) (fun ℓ _ n _ ↦ hmem ℓ n)
      (hindep.set_pairwise _) (fun ℓ _ n _ ↦ hmean ℓ n) (fun ℓ _ n _ ↦ hvar ℓ n)
      (fun ℓ _ ↦ hV ℓ) (hB (gilesLevelCount α c₁ ε))
  · exact hcost ε hε C (fun ℓ _ ↦ hC ℓ)

end ProbabilityTheory

end GeometricSumsAndComplexity

section LagrangeRelativeAndExponentGap

open Finset MeasureTheory

namespace ProbabilityTheory

/-- The MLMC cost--variance Lagrangian
$\mathcal{L}_L(n, V, C, \lambda, v_{\mathrm{target}}) =
\mathcal{C}_L(n, C) + \lambda(\mathcal{V}_L(n, V) - v_{\mathrm{target}})$. -/
noncomputable def mlmcLagrange (L : ℕ) (n V C : ℕ → ℝ) (lam targetVar : ℝ) : ℝ :=
  mlmcTotalCost L n C + lam * (mlmcTotalVariance L n V - targetVar)

/-- Definitional expansion of `ProbabilityTheory.mlmcLagrange`. -/
lemma mlmcLagrange_def (L : ℕ) (n V C : ℕ → ℝ) (lam targetVar : ℝ) :
    mlmcLagrange L n V C lam targetVar =
      mlmcTotalCost L n C + lam * (mlmcTotalVariance L n V - targetVar) :=
  rfl

/-- Definitional evaluation formula for `ProbabilityTheory.mlmcLagrange`. -/
@[simp, grind =]
lemma mlmcLagrange_apply (L : ℕ) (n V C : ℕ → ℝ) (lam targetVar : ℝ) :
    mlmcLagrange L n V C lam targetVar =
      (∑ ℓ ∈ range L, n ℓ * C ℓ) + lam * ((∑ ℓ ∈ range L, V ℓ / n ℓ) - targetVar) :=
  rfl

/-- Coordinate derivative of `ProbabilityTheory.mlmcLagrange` with respect to $n_\ell$ for
$0 \le \ell < L$ and $x \neq 0$:
$\frac{\partial}{\partial x} \mathcal{L}_L(n[\ell \mapsto x], V, C, \lambda, v_{\mathrm{target}}) =
C_\ell - \lambda V_\ell / x^2$. -/
theorem hasDerivAt_mlmcLagrange {L ℓ : ℕ} (hℓ : ℓ < L) (n V C : ℕ → ℝ) (lam targetVar : ℝ)
    {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun y ↦ mlmcLagrange L (Function.update n ℓ y) V C lam targetVar)
      (C ℓ - lam * V ℓ / x ^ 2) x := by
  have hℓ_mem : ℓ ∈ range L := mem_range.mpr hℓ
  have h_eq : (fun y : ℝ ↦ mlmcLagrange L (Function.update n ℓ y) V C lam targetVar) =
      fun y : ℝ ↦
        (y * C ℓ + ∑ k ∈ (range L).erase ℓ, n k * C k) +
          lam * ((V ℓ / y + ∑ k ∈ (range L).erase ℓ, V k / n k) - targetVar) := by
    ext y
    rw [mlmcLagrange_apply]
    have hc1 : ∑ k ∈ range L, Function.update n ℓ y k * C k =
        y * C ℓ + ∑ k ∈ (range L).erase ℓ, n k * C k := by
      rw [← add_sum_erase (range L) _ hℓ_mem, Function.update_self]
      congr 1
      refine sum_congr rfl fun k hk ↦ ?_
      rw [Function.update_of_ne (mem_erase.mp hk).1]
    have hc2 : ∑ k ∈ range L, V k / Function.update n ℓ y k =
        V ℓ / y + ∑ k ∈ (range L).erase ℓ, V k / n k := by
      rw [← add_sum_erase (range L) _ hℓ_mem, Function.update_self]
      congr 1
      refine sum_congr rfl fun k hk ↦ ?_
      rw [Function.update_of_ne (mem_erase.mp hk).1]
    rw [hc1, hc2]
  rw [h_eq]
  have hd_cost :
      HasDerivAt (fun y : ℝ ↦ y * C ℓ + ∑ k ∈ (range L).erase ℓ, n k * C k) (C ℓ) x := by
    simpa using ((hasDerivAt_id x).mul_const (C ℓ)).add_const (∑ k ∈ (range L).erase ℓ, n k * C k)
  have hd_inv : HasDerivAt (fun y : ℝ ↦ V ℓ / y) (-(V ℓ / x ^ 2)) x := by
    have := ((hasDerivAt_inv hx).const_mul (V ℓ)).congr_deriv (by
      rw [mul_neg, ← div_eq_mul_inv])
    simpa [div_eq_mul_inv] using this
  have hd_var : HasDerivAt
      (fun y : ℝ ↦ lam * ((V ℓ / y + ∑ k ∈ (range L).erase ℓ, V k / n k) - targetVar))
      (-(lam * V ℓ / x ^ 2)) x := by
    have h1 : HasDerivAt (fun y : ℝ ↦ V ℓ / y + ∑ k ∈ (range L).erase ℓ, V k / n k - targetVar)
        (-(V ℓ / x ^ 2)) x :=
      (hd_inv.add_const _).sub_const _
    exact (h1.const_mul lam).congr_deriv (by ring)
  exact (hd_cost.add hd_var).congr_deriv (by ring)

/-- Exact formula for `deriv` of `ProbabilityTheory.mlmcLagrange` in coordinate $\ell < L$ at
$x \neq 0$. -/
theorem deriv_mlmcLagrange_eq {L ℓ : ℕ} (hℓ : ℓ < L) (n V C : ℕ → ℝ) (lam targetVar : ℝ)
    {x : ℝ} (hx : x ≠ 0) :
    deriv (fun y ↦ mlmcLagrange L (Function.update n ℓ y) V C lam targetVar) x =
      C ℓ - lam * V ℓ / x ^ 2 :=
  (hasDerivAt_mlmcLagrange hℓ n V C lam targetVar hx).deriv

/-- First-order criticality characterization of `ProbabilityTheory.mlmcLagrange`: for
$0 \le \ell < L$, $x > 0$, $\lambda \ge 0$, $V_\ell \ge 0$, and $C_\ell > 0$, the partial
derivative vanishes at $x$ if and only if $x = \sqrt{\lambda V_\ell / C_\ell}$. -/
theorem deriv_mlmcLagrange_eq_zero_iff {L ℓ : ℕ} (hℓ : ℓ < L) (n V C : ℕ → ℝ)
    {lam targetVar x : ℝ} (hx : 0 < x) (hlam : 0 ≤ lam) (hV : 0 ≤ V ℓ) (hC : 0 < C ℓ) :
    deriv (fun y ↦ mlmcLagrange L (Function.update n ℓ y) V C lam targetVar) x = 0 ↔
      x = Real.sqrt (lam * V ℓ / C ℓ) := by
  rw [deriv_mlmcLagrange_eq hℓ n V C lam targetVar hx.ne', sub_eq_zero]
  have hx2 : x ^ 2 ≠ 0 := pow_ne_zero 2 hx.ne'
  have hnonneg : 0 ≤ lam * V ℓ / C ℓ := div_nonneg (mul_nonneg hlam hV) hC.le
  constructor
  · intro heq
    have hsq : x ^ 2 = lam * V ℓ / C ℓ := by
      have : C ℓ * x ^ 2 = lam * V ℓ := (eq_div_iff hx2).mp heq
      field_simp [hC.ne']
      linarith
    rw [← hsq, Real.sqrt_sq hx.le]
  · intro hsqrt
    have hsq : x ^ 2 = lam * V ℓ / C ℓ := by
      rw [hsqrt, Real.sq_sqrt hnonneg]
    field_simp [hx2, hC.ne']
    have : C ℓ * x ^ 2 = lam * V ℓ := by
      calc C ℓ * x ^ 2 = C ℓ * (lam * V ℓ / C ℓ) := by rw [hsq]
        _ = lam * V ℓ := mul_div_cancel₀ _ hC.ne'
    linarith

/-- Identification of the Lagrange first-order critical point with
`ProbabilityTheory.mlmcOptimalSampleReal` at the Giles optimal multiplier
$\lambda^* = \bigl(\frac{2}{\varepsilon} \sum_{k=0}^{L-1} \sqrt{V_k C_k}\bigr)^2$. -/
theorem deriv_mlmcLagrange_eq_zero_iff_mlmcOptimalSampleReal
    {L ℓ : ℕ} (hℓ : ℓ < L) (n V C : ℕ → ℝ) {ε targetVar x : ℝ} (hε : 0 < ε)
    (hVℓ : 0 ≤ V ℓ) (hCℓ : 0 < C ℓ) (hx : 0 < x) :
    deriv (fun y ↦ mlmcLagrange L (Function.update n ℓ y) V C
      (((2 / ε) * ∑ k ∈ range L, Real.sqrt (V k * C k)) ^ 2) targetVar) x = 0 ↔
      x = mlmcOptimalSampleReal L ε V C ℓ := by
  rw [deriv_mlmcLagrange_eq_zero_iff hℓ n V C hx (sq_nonneg _) hVℓ hCℓ]
  have hS_nonneg : 0 ≤ ∑ k ∈ range L, Real.sqrt (V k * C k) :=
    sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _
  have hpref : 0 ≤ (2 / ε) * ∑ k ∈ range L, Real.sqrt (V k * C k) :=
    mul_nonneg (div_nonneg zero_le_two hε.le) hS_nonneg
  have hsq : ((2 / ε) * ∑ k ∈ range L, Real.sqrt (V k * C k)) ^ 2 * V ℓ / C ℓ =
      (((2 / ε) * ∑ k ∈ range L, Real.sqrt (V k * C k)) * Real.sqrt (V ℓ / C ℓ)) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (div_nonneg hVℓ hCℓ.le)]
    field_simp [hCℓ.ne']
  rw [hsq, Real.sqrt_sq (mul_nonneg hpref (Real.sqrt_nonneg _)), mlmcOptimalSampleReal_apply]
  constructor <;> intro h <;> linarith

/-- Multiplier derivative of `ProbabilityTheory.mlmcLagrange`:
$\frac{\partial}{\partial \lambda} \mathcal{L}_L(n, V, C, \lambda, v_{\mathrm{target}}) =
\mathcal{V}_L(n, V) - v_{\mathrm{target}}$. -/
theorem hasDerivAt_mlmcLagrange_multiplier (L : ℕ) (n V C : ℕ → ℝ) (lam targetVar : ℝ) :
    HasDerivAt (fun l ↦ mlmcLagrange L n V C l targetVar)
      (mlmcTotalVariance L n V - targetVar) lam := by
  have h_eq : (fun l : ℝ ↦ mlmcLagrange L n V C l targetVar) =
      fun l : ℝ ↦ mlmcTotalCost L n C + l * (mlmcTotalVariance L n V - targetVar) := by
    ext l
    rw [mlmcLagrange_def]
  rw [h_eq]
  simpa using ((hasDerivAt_id lam).mul_const (mlmcTotalVariance L n V - targetVar)).const_add
    (mlmcTotalCost L n C)

/-- Relative-tolerance rescaling of Giles's MLMC complexity theorem: for reference scale $E_0 > 0$,
achieving theoretical MSE $< (\varepsilon E_0)^2$ (equivalently relative MSE $< \varepsilon^2$)
retains total computational cost $\le c_4\,g(\alpha, \beta, w, \varepsilon)$ for all
$\varepsilon \in (0, e^{-1})$. -/
theorem giles_relative_mlmc_complexity
    {E₀ α β w c₁ c₂ c₃ : ℝ} (hE₀ : 0 < E₀) (hα : 0 < α) (hw : 0 < w)
    (hα_min : min β w / 2 ≤ α) {V C B : ℕ → ℝ}
    (hV : ∀ ℓ, 0 ≤ V ℓ ∧ V ℓ ≤ c₂ * (2 : ℝ) ^ (-β * (ℓ : ℝ)))
    (hC : ∀ ℓ, 0 ≤ C ℓ ∧ C ℓ ≤ c₃ * (2 : ℝ) ^ (w * (ℓ : ℝ)))
    (hB : ∀ ℓ, |B ℓ| ≤ c₁ * (2 : ℝ) ^ (-α * (ℓ : ℝ))) :
    ∃ c₄ > 0, ∀ ε ∈ Set.Ioo 0 (Real.exp (-1)),
      ∃ L : ℕ, ∃ m : ℕ → ℕ,
        (∀ ℓ ≤ L, 1 ≤ m ℓ) ∧
          mlmcTheoreticalMSE (L + 1) (fun ℓ ↦ (m ℓ : ℝ)) V (B L) < (ε * E₀) ^ 2 ∧
          mlmcTotalCost (L + 1) (fun ℓ ↦ (m ℓ : ℝ)) C ≤ c₄ * gilesCostFactor α β w ε := by
  have hV' : ∀ ℓ, 0 ≤ V ℓ / E₀ ^ 2 ∧ V ℓ / E₀ ^ 2 ≤ (c₂ / E₀ ^ 2) * (2 : ℝ) ^ (-β * (ℓ : ℝ)) := by
    intro ℓ
    refine ⟨div_nonneg (hV ℓ).1 (sq_nonneg E₀), ?_⟩
    calc V ℓ / E₀ ^ 2 ≤ (c₂ * (2 : ℝ) ^ (-β * (ℓ : ℝ))) / E₀ ^ 2 :=
          div_le_div_of_nonneg_right (hV ℓ).2 (sq_nonneg E₀)
      _ = (c₂ / E₀ ^ 2) * (2 : ℝ) ^ (-β * (ℓ : ℝ)) := by ring
  have hB' : ∀ ℓ, |B ℓ / E₀| ≤ (c₁ / E₀) * (2 : ℝ) ^ (-α * (ℓ : ℝ)) := by
    intro ℓ
    rw [abs_div, abs_of_pos hE₀]
    calc |B ℓ| / E₀ ≤ (c₁ * (2 : ℝ) ^ (-α * (ℓ : ℝ))) / E₀ :=
          div_le_div_of_nonneg_right (hB ℓ) hE₀.le
      _ = (c₁ / E₀) * (2 : ℝ) ^ (-α * (ℓ : ℝ)) := by ring
  obtain ⟨c₄, hc₄_pos, hmain⟩ :=
    giles_mlmc_complexity_bounds hα hw hα_min hV' hC hB'
  refine ⟨c₄, hc₄_pos, fun ε hε ↦ ?_⟩
  obtain ⟨L, m, hm_pos, hmse', hcost⟩ := hmain ε hε
  refine ⟨L, m, hm_pos, ?_, hcost⟩
  have hE₀_sq : 0 < E₀ ^ 2 := sq_pos_of_pos hE₀
  have hscaled : mlmcTheoreticalMSE (L + 1) (fun ℓ ↦ (m ℓ : ℝ)) V (B L) =
      E₀ ^ 2 * mlmcTheoreticalMSE (L + 1) (fun ℓ ↦ (m ℓ : ℝ))
        (fun ℓ ↦ V ℓ / E₀ ^ 2) (B L / E₀) := by
    simp only [mlmcTheoreticalMSE_apply, mlmcTotalVariance_apply, mul_add, mul_sum]
    congr 1
    · refine sum_congr rfl fun ℓ _ ↦ ?_
      field_simp [hE₀.ne']
    · field_simp [hE₀.ne']
  rw [hscaled, mul_pow, mul_comm (ε ^ 2) (E₀ ^ 2)]
  exact mul_lt_mul_of_pos_left hmse' hE₀_sq

/-- Relative-tolerance measure-theoretic version of Giles's complexity theorem for
`ProbabilityTheory.randomMLMCEstimator` with scaling $E_0 > 0$. -/
theorem giles_relative_randomMLMCEstimator_complexity
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {E₀ α β w c₁ c₂ c₃ : ℝ} (hE₀ : 0 < E₀) (hα : 0 < α) (hw : 0 < w)
    (hα_min : min β w / 2 ≤ α)
    {g : Ω → ℝ} {gHat : ℕ → Ω → ℝ} {Y : ℕ → ℕ → Ω → ℝ} {V C : ℕ → ℝ}
    (hintG : Integrable g μ) (hintGHat : ∀ ℓ, Integrable (gHat ℓ) μ)
    (hmem : ∀ ℓ n, MemLp (Y ℓ n) 2 μ)
    (hindep : Pairwise (fun p q : Σ _ : ℕ, ℕ ↦ IndepFun (Y p.1 p.2) (Y q.1 q.2) μ))
    (hmean : ∀ ℓ n, ∫ ω, Y ℓ n ω ∂μ = ∫ ω, mlmcLevelDiff gHat ℓ ω ∂μ)
    (hvar : ∀ ℓ n, variance (Y ℓ n) μ = V ℓ)
    (hB : ∀ ℓ, |∫ ω, (gHat ℓ ω - g ω) ∂μ| ≤ c₁ * (2 : ℝ) ^ (-α * (ℓ : ℝ)))
    (hV : ∀ ℓ, V ℓ ≤ c₂ * (2 : ℝ) ^ (-β * (ℓ : ℝ)))
    (hC : ∀ ℓ, 0 ≤ C ℓ ∧ C ℓ ≤ c₃ * (2 : ℝ) ^ (w * (ℓ : ℝ))) :
    ∃ c₄ > 0, ∀ ε ∈ Set.Ioo 0 (Real.exp (-1)),
      ∃ L : ℕ, ∃ m : ℕ → ℕ,
        (∀ ℓ ≤ L, 1 ≤ m ℓ) ∧
          meanSquaredError (randomMLMCEstimator (L + 1) m Y) (∫ ω, g ω ∂μ) μ < (ε * E₀) ^ 2 ∧
          mlmcTotalCost (L + 1) (fun ℓ ↦ (m ℓ : ℝ)) C ≤ c₄ * gilesCostFactor α β w ε := by
  have hV_nonneg : ∀ ℓ, 0 ≤ V ℓ ∧ V ℓ ≤ c₂ * (2 : ℝ) ^ (-β * (ℓ : ℝ)) := fun ℓ ↦
    ⟨by rw [← hvar ℓ 0]; exact variance_nonneg _ μ, hV ℓ⟩
  obtain ⟨c₄, hc₄_pos, hrel⟩ :=
    giles_relative_mlmc_complexity hE₀ hα hw hα_min hV_nonneg hC hB
  refine ⟨c₄, hc₄_pos, fun ε hε ↦ ?_⟩
  obtain ⟨L, m, hm_pos, hmse, hcost⟩ := hrel ε hε
  refine ⟨L, m, hm_pos, ?_, hcost⟩
  have hm_pos' : ∀ ℓ < L + 1, 0 < m ℓ := fun ℓ hℓ ↦ hm_pos ℓ (Nat.lt_succ_iff.mp hℓ)
  have hmse_eq := meanSquaredError_randomMLMCEstimator_eq_mlmcTheoreticalMSE
    (Nat.le_add_left 1 L) hm_pos' (fun ℓ _ ↦ hintGHat ℓ) hintG
    (fun ℓ _ n _ ↦ hmem ℓ n) (hindep.set_pairwise _)
    (fun ℓ _ n _ ↦ hmean ℓ n) (fun ℓ _ n _ ↦ hvar ℓ n)
  rw [hmse_eq]
  exact hmse

/-- Strict MLMC-vs-MC complexity exponent gap in the work-dominated regime: for $\alpha, \beta > 0$,
$2 + (w - \beta) / \alpha < 2 + w / \alpha$. -/
theorem mlmc_exponent_lt_mc_exponent {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (w : ℝ) :
    2 + (w - β) / α < 2 + w / α := by
  linarith [div_lt_div_of_pos_right (sub_lt_self w hβ) hα]

/-- Strict MLMC-vs-MC complexity exponent gap in the variance-dominated regime: for $\alpha, w > 0$,
$2 < 2 + w / \alpha$. -/
theorem two_lt_mc_exponent {α w : ℝ} (hα : 0 < α) (hw : 0 < w) :
    2 < 2 + w / α := by
  linarith [div_pos hw hα]

/-- Asymptotic domination of `ProbabilityTheory.gilesCostFactor` by standard Monte Carlo cost
$\varepsilon^{-(2 + w / \alpha)}$ across all three regimes on $\varepsilon \in (0, e^{-1})$. -/
theorem exists_gilesCostFactor_le_mcCost {α β w : ℝ} (hα : 0 < α) (hβ : 0 < β) (hw : 0 < w) :
    ∃ c > 0, ∀ ε ∈ Set.Ioo 0 (Real.exp (-1)),
      gilesCostFactor α β w ε ≤ c * ε ^ (-(2 + w / α)) := by
  rcases lt_trichotomy w β with hlt | heq | hgt
  · refine ⟨1, zero_lt_one, fun ε hε ↦ ?_⟩
    have hε0 : 0 < ε := hε.1
    have hε1 : ε < 1 := lt_trans hε.2 (Real.exp_lt_one_iff.mpr (by norm_num))
    rw [gilesCostFactor_of_lt α hlt, one_mul]
    exact Real.rpow_le_rpow_of_exponent_ge hε0 hε1.le
      (neg_le_neg (two_lt_mc_exponent hα hw).le)
  · have hδ : 0 < w / (2 * α) := div_pos hw (mul_pos zero_lt_two hα)
    let c : ℝ := (1 / (w / (2 * α))) ^ 2
    refine ⟨c, sq_pos_of_pos (one_div_pos.mpr hδ), fun ε hε ↦ ?_⟩
    have hε0 : 0 < ε := hε.1
    rw [gilesCostFactor_of_eq α heq.symm]
    have hlog_le : -Real.log ε ≤ (ε⁻¹) ^ (w / (2 * α)) / (w / (2 * α)) := by
      have h := Real.log_le_rpow_div (inv_nonneg.mpr hε0.le) hδ
      simpa [Real.log_inv] using h
    have hlog_nonneg : 0 ≤ -Real.log ε := by
      have hε1 : ε < 1 := lt_trans hε.2 (Real.exp_lt_one_iff.mpr (by norm_num))
      exact neg_nonneg.mpr (Real.log_nonpos hε0.le hε1.le)
    have hlog_sq : (Real.log ε) ^ 2 ≤ c * ε ^ (-(w / α)) := by
      have h1 : (-Real.log ε) ^ 2 ≤ ((ε⁻¹) ^ (w / (2 * α)) / (w / (2 * α))) ^ 2 :=
        pow_le_pow_left₀ hlog_nonneg hlog_le 2
      have hsq_eq : ((ε⁻¹) ^ (w / (2 * α)) / (w / (2 * α))) ^ 2 = c * ε ^ (-(w / α)) := by
        rw [div_pow, ← Real.rpow_natCast ((ε⁻¹) ^ _), ← Real.rpow_mul (inv_nonneg.mpr hε0.le),
          Real.inv_rpow hε0.le, ← Real.rpow_neg hε0.le]
        have hexp : (w / (2 * α)) * (2 : ℕ) = w / α := by norm_num; ring
        rw [hexp, div_eq_mul_one_div]
        dsimp [c]; ring
      simpa [neg_sq, hsq_eq] using h1
    calc ε ^ (-(2 : ℝ)) * (Real.log ε) ^ 2
        ≤ ε ^ (-(2 : ℝ)) * (c * ε ^ (-(w / α))) :=
          mul_le_mul_of_nonneg_left hlog_sq (Real.rpow_nonneg hε0.le _)
      _ = c * (ε ^ (-(2 : ℝ)) * ε ^ (-(w / α))) := by ring
      _ = c * ε ^ (-(2 + w / α)) := by
          rw [← Real.rpow_add hε0]
          congr 2; ring
  · refine ⟨1, zero_lt_one, fun ε hε ↦ ?_⟩
    have hε0 : 0 < ε := hε.1
    have hε1 : ε < 1 := lt_trans hε.2 (Real.exp_lt_one_iff.mpr (by norm_num))
    rw [gilesCostFactor_of_gt α hgt, one_mul]
    exact Real.rpow_le_rpow_of_exponent_ge hε0 hε1.le
      (neg_le_neg (mlmc_exponent_lt_mc_exponent hα hβ w).le)

end ProbabilityTheory

end LagrangeRelativeAndExponentGap

section WitnessesAndSharpness

open MeasureTheory Finset
open scoped ENNReal

namespace ProbabilityTheory

private noncomputable def rademacherMeasure : Measure ℝ :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac 1 + (1 / 2 : ℝ≥0∞) • Measure.dirac (-1)

private lemma isProbabilityMeasure_rademacherMeasure :
    IsProbabilityMeasure rademacherMeasure := by
  refine ⟨?_⟩
  simp [rademacherMeasure, add_apply, smul_apply, ENNReal.inv_two_add_inv_two]

private lemma integrable_rademacherMeasure (f : ℝ → ℝ) :
    Integrable f rademacherMeasure :=
  ((integrable_dirac (by simp)).smul_measure (by norm_num)).add_measure
    ((integrable_dirac (by simp)).smul_measure (by norm_num))

private lemma integral_rademacherMeasure (f : ℝ → ℝ) :
    ∫ x, f x ∂rademacherMeasure = (1 / 2 : ℝ) * f 1 + (1 / 2 : ℝ) * f (-1) := by
  rw [rademacherMeasure, integral_add_measure
      ((integrable_dirac (by simp)).smul_measure (by norm_num))
      ((integrable_dirac (by simp)).smul_measure (by norm_num)),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
    smul_eq_mul, smul_eq_mul]
  norm_num

private lemma variance_id_rademacherMeasure :
    variance (id : ℝ → ℝ) rademacherMeasure = 1 := by
  have hprob : IsProbabilityMeasure rademacherMeasure := isProbabilityMeasure_rademacherMeasure
  have hmean : ∫ y, y ∂rademacherMeasure = 0 := by
    rw [integral_rademacherMeasure]
    norm_num
  rw [variance_eq_integral measurable_id.aemeasurable]
  simp only [id_eq, hmean, sub_zero, integral_rademacherMeasure]
  norm_num

/-- Non-degenerate Rademacher infinite-product MLMC witness satisfying all hypotheses and
conclusions of `ProbabilityTheory.giles_randomMLMCEstimator_complexity` (with strictly positive
level variances $V_\ell = 2^{-\beta \ell}$, costs $C_\ell = 2^{w \ell}$, and bias decay
$2^{-\alpha \ell}$) for any $(\alpha, \beta, w)$ with $\alpha, w > 0$, $\beta \in \mathbb{R}$,
and $\alpha \ge \min(\beta, w) / 2$. -/
theorem giles_randomMLMCEstimator_regime_witness
    {α β w : ℝ} (hα : 0 < α) (hw : 0 < w) (hα_min : min β w / 2 ≤ α) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (g : Ω → ℝ) (gHat : ℕ → Ω → ℝ) (Y : ℕ → ℕ → Ω → ℝ) (V C : ℕ → ℝ),
      Integrable g μ ∧
      (∀ ℓ, Integrable (gHat ℓ) μ) ∧
      (∀ ℓ n, MemLp (Y ℓ n) 2 μ) ∧
      Pairwise (fun p q : Σ _ : ℕ, ℕ ↦ IndepFun (Y p.1 p.2) (Y q.1 q.2) μ) ∧
      (∀ ℓ n, ∫ ω, Y ℓ n ω ∂μ = ∫ ω, mlmcLevelDiff gHat ℓ ω ∂μ) ∧
      (∀ ℓ n, variance (Y ℓ n) μ = V ℓ) ∧
      (∀ ℓ, |∫ ω, (gHat ℓ ω - g ω) ∂μ| ≤ 1 * (2 : ℝ) ^ (-α * (ℓ : ℝ))) ∧
      (∀ ℓ, 0 < V ℓ ∧ V ℓ ≤ 1 * (2 : ℝ) ^ (-β * (ℓ : ℝ))) ∧
      (∀ ℓ, 0 ≤ C ℓ ∧ C ℓ ≤ 1 * (2 : ℝ) ^ (w * (ℓ : ℝ))) ∧
      ∃ c₄ > 0, ∀ ε ∈ Set.Ioo 0 (Real.exp (-1)),
        ∃ L : ℕ, ∃ m : ℕ → ℕ,
          (∀ ℓ ≤ L, 1 ≤ m ℓ) ∧
            meanSquaredError (randomMLMCEstimator (L + 1) m Y) (∫ ω, g ω ∂μ) μ < ε ^ 2 ∧
            mlmcTotalCost (L + 1) (fun ℓ ↦ (m ℓ : ℝ)) C ≤ c₄ * gilesCostFactor α β w ε := by
  have hprob_rad : IsProbabilityMeasure rademacherMeasure := isProbabilityMeasure_rademacherMeasure
  let μ : Measure ((Σ _ : ℕ, ℕ) → ℝ) := Measure.infinitePi (fun _ ↦ rademacherMeasure)
  let g : ((Σ _ : ℕ, ℕ) → ℝ) → ℝ := fun _ ↦ 0
  let gHat : ℕ → ((Σ _ : ℕ, ℕ) → ℝ) → ℝ := fun ℓ _ ↦ (2 : ℝ) ^ (-α * (ℓ : ℝ))
  let Y : ℕ → ℕ → ((Σ _ : ℕ, ℕ) → ℝ) → ℝ := fun ℓ n ω ↦
    (2 : ℝ) ^ (-(β / 2) * (ℓ : ℝ)) * ω ⟨ℓ, n⟩ + ∫ x, mlmcLevelDiff gHat ℓ x ∂μ
  let V : ℕ → ℝ := fun ℓ ↦ (2 : ℝ) ^ (-β * (ℓ : ℝ))
  let C : ℕ → ℝ := fun ℓ ↦ (2 : ℝ) ^ (w * (ℓ : ℝ))
  have hmp : ∀ p : Σ _ : ℕ, ℕ,
      MeasurePreserving (Function.eval p) μ rademacherMeasure :=
    fun p ↦ measurePreserving_eval_infinitePi (fun _ ↦ rademacherMeasure) p
  have hindep_coord : iIndepFun (fun (p : Σ _ : ℕ, ℕ) ω ↦ ω p) μ :=
    iIndepFun_infinitePi (X := fun (_ : Σ _ : ℕ, ℕ) (x : ℝ) ↦ x) (fun _ ↦ measurable_id)
  have hmem_coord : ∀ p : Σ _ : ℕ, ℕ, MemLp (fun ω : (Σ _ : ℕ, ℕ) → ℝ ↦ ω p) 2 μ := by
    intro p
    have hrad : MemLp (id : ℝ → ℝ) 2 rademacherMeasure :=
      memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable |>.mpr
        (integrable_rademacherMeasure _)
    exact hrad.comp_measurePreserving (hmp p)
  have hmem : ∀ ℓ n, MemLp (Y ℓ n) 2 μ := fun ℓ n ↦
    ((hmem_coord ⟨ℓ, n⟩).const_mul _).add (memLp_const _)
  have hindep : Pairwise (fun p q : Σ _ : ℕ, ℕ ↦ IndepFun (Y p.1 p.2) (Y q.1 q.2) μ) := by
    intro p q hpq
    have h1 : Measurable (fun t : ℝ ↦
        (2 : ℝ) ^ (-(β / 2) * (p.1 : ℝ)) * t + ∫ x, mlmcLevelDiff gHat p.1 x ∂μ) := by
      fun_prop
    have h2 : Measurable (fun t : ℝ ↦
        (2 : ℝ) ^ (-(β / 2) * (q.1 : ℝ)) * t + ∫ x, mlmcLevelDiff gHat q.1 x ∂μ) := by
      fun_prop
    exact (hindep_coord.indepFun hpq).comp h1 h2
  have hmean_coord : ∀ p : Σ _ : ℕ, ℕ, ∫ ω, ω p ∂μ = 0 := by
    intro p
    calc ∫ ω, ω p ∂μ
        = ∫ ω, id (Function.eval p ω) ∂μ := rfl
      _ = ∫ y, id y ∂(Measure.map (Function.eval p) μ) :=
          (integral_map (μ := μ) (φ := Function.eval p) (f := id)
            (measurable_pi_apply p).aemeasurable measurable_id.aestronglyMeasurable).symm
      _ = ∫ y, id y ∂rademacherMeasure := by rw [(hmp p).map_eq]
      _ = 0 := by rw [integral_rademacherMeasure]; norm_num
  have hmean : ∀ ℓ n, ∫ ω, Y ℓ n ω ∂μ = ∫ ω, mlmcLevelDiff gHat ℓ ω ∂μ := by
    intro ℓ n
    have hint1 : Integrable (fun ω ↦ (2 : ℝ) ^ (-(β / 2) * (ℓ : ℝ)) * ω ⟨ℓ, n⟩) μ :=
      ((hmem_coord ⟨ℓ, n⟩).integrable one_le_two).const_mul _
    rw [integral_add hint1 (integrable_const _), integral_const_mul, hmean_coord ⟨ℓ, n⟩,
      mul_zero, zero_add, integral_const, probReal_univ, smul_eq_mul, one_mul]
  have hvar : ∀ ℓ n, variance (Y ℓ n) μ = V ℓ := by
    intro ℓ n
    have hmeas1 : AEMeasurable (fun ω ↦ (2 : ℝ) ^ (-(β / 2) * (ℓ : ℝ)) * ω ⟨ℓ, n⟩) μ :=
      ((measurable_pi_apply (⟨ℓ, n⟩ : Σ _ : ℕ, ℕ)).const_mul _).aemeasurable
    have hvar_coord : variance (fun ω : (Σ _ : ℕ, ℕ) → ℝ ↦ ω ⟨ℓ, n⟩) μ = 1 := by
      have hmap : Measure.map (Function.eval ⟨ℓ, n⟩) μ = rademacherMeasure := (hmp ⟨ℓ, n⟩).map_eq
      rw [← variance_id_rademacherMeasure, ← hmap, variance_map measurable_id.aemeasurable
        (measurable_pi_apply (⟨ℓ, n⟩ : Σ _ : ℕ, ℕ)).aemeasurable]
      rfl
    have hsq_exp : ((2 : ℝ) ^ (-(β / 2) * (ℓ : ℝ))) ^ 2 = (2 : ℝ) ^ (-β * (ℓ : ℝ)) := by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul zero_le_two]
      congr 1; ring
    calc variance (Y ℓ n) μ
        = variance (fun ω ↦ (2 : ℝ) ^ (-(β / 2) * (ℓ : ℝ)) * ω ⟨ℓ, n⟩) μ :=
          variance_add_const hmeas1.aestronglyMeasurable _
      _ = ((2 : ℝ) ^ (-(β / 2) * (ℓ : ℝ))) ^ 2 * variance (fun ω ↦ ω ⟨ℓ, n⟩) μ :=
          variance_const_mul _ _ _
      _ = V ℓ := by rw [hvar_coord, mul_one, hsq_exp]
  have hB : ∀ ℓ, |∫ ω, (gHat ℓ ω - g ω) ∂μ| ≤ 1 * (2 : ℝ) ^ (-α * (ℓ : ℝ)) := by
    intro ℓ
    simp only [gHat, g, sub_zero, integral_const, probReal_univ, smul_eq_mul, one_mul]
    rw [abs_of_nonneg (Real.rpow_nonneg zero_le_two _)]
  have hV_pos : ∀ ℓ, 0 < V ℓ ∧ V ℓ ≤ 1 * (2 : ℝ) ^ (-β * (ℓ : ℝ)) := fun ℓ ↦
    ⟨Real.rpow_pos_of_pos zero_lt_two _, (one_mul _).ge⟩
  have hV : ∀ ℓ, V ℓ ≤ 1 * (2 : ℝ) ^ (-β * (ℓ : ℝ)) := fun ℓ ↦ (hV_pos ℓ).2
  have hC : ∀ ℓ, 0 ≤ C ℓ ∧ C ℓ ≤ 1 * (2 : ℝ) ^ (w * (ℓ : ℝ)) := fun ℓ ↦
    ⟨Real.rpow_nonneg zero_le_two _, (one_mul _).ge⟩
  refine ⟨(Σ _ : ℕ, ℕ) → ℝ, inferInstance, μ, inferInstance, g, gHat, Y, V, C,
    integrable_const 0, fun ℓ ↦ integrable_const _, hmem, hindep, hmean, hvar, hB, hV_pos, hC, ?_⟩
  exact giles_randomMLMCEstimator_complexity hα hw hα_min (integrable_const 0)
    (fun ℓ ↦ integrable_const _) hmem hindep hmean hvar hB hV hC

private lemma giles_mlmc_pow_witness {α β w : ℝ} (hα : 0 < α) (hw : 0 < w)
    (hα_min : min β w / 2 ≤ α) :
    ∃ c₄ > 0, ∀ ε ∈ Set.Ioo 0 (Real.exp (-1)),
      ∃ L : ℕ, ∃ m : ℕ → ℕ,
        (∀ ℓ ≤ L, 1 ≤ m ℓ) ∧
          mlmcTheoreticalMSE (L + 1) (fun ℓ ↦ (m ℓ : ℝ))
            (fun ℓ ↦ (2 : ℝ) ^ (-β * (ℓ : ℝ))) ((2 : ℝ) ^ (-α * (L : ℝ))) < ε ^ 2 ∧
          mlmcTotalCost (L + 1) (fun ℓ ↦ (m ℓ : ℝ)) (fun ℓ ↦ (2 : ℝ) ^ (w * (ℓ : ℝ))) ≤
            c₄ * gilesCostFactor α β w ε :=
  giles_mlmc_complexity_bounds (c₁ := 1) (c₂ := 1) (c₃ := 1)
    (V := fun ℓ ↦ (2 : ℝ) ^ (-β * (ℓ : ℝ)))
    (C := fun ℓ ↦ (2 : ℝ) ^ (w * (ℓ : ℝ)))
    (B := fun ℓ ↦ (2 : ℝ) ^ (-α * (ℓ : ℝ)))
    hα hw hα_min
    (fun _ ↦ ⟨Real.rpow_nonneg zero_le_two _, (one_mul _).ge⟩)
    (fun _ ↦ ⟨Real.rpow_nonneg zero_le_two _, (one_mul _).ge⟩)
    (fun _ ↦ by rw [abs_of_nonneg (Real.rpow_nonneg zero_le_two _), one_mul])

/-- Concrete Regime 1 ($w < \beta$, here $\alpha = 1, \beta = 2, w = 1$) non-vacuity witness for
`ProbabilityTheory.giles_mlmc_complexity_bounds` with cost factor $\varepsilon^{-2}$. -/
theorem giles_mlmc_regime_one_witness :
    ∃ c₄ > 0, ∀ ε ∈ Set.Ioo 0 (Real.exp (-1)),
      ∃ L : ℕ, ∃ m : ℕ → ℕ,
        (∀ ℓ ≤ L, 1 ≤ m ℓ) ∧
          mlmcTheoreticalMSE (L + 1) (fun ℓ ↦ (m ℓ : ℝ))
            (fun ℓ ↦ (2 : ℝ) ^ (-(2 : ℝ) * (ℓ : ℝ))) ((2 : ℝ) ^ (-(1 : ℝ) * (L : ℝ))) < ε ^ 2 ∧
          mlmcTotalCost (L + 1) (fun ℓ ↦ (m ℓ : ℝ)) (fun ℓ ↦ (2 : ℝ) ^ ((1 : ℝ) * (ℓ : ℝ))) ≤
            c₄ * ε ^ (-(2 : ℝ)) := by
  obtain ⟨c₄, hc₄_pos, hmain⟩ :=
    giles_mlmc_pow_witness (α := 1) (β := 2) (w := 1) one_pos one_pos (by norm_num)
  refine ⟨c₄, hc₄_pos, fun ε hε ↦ ?_⟩
  obtain ⟨L, m, hm, hmse, hcost⟩ := hmain ε hε
  rw [gilesCostFactor_of_lt 1 (by norm_num : (1 : ℝ) < 2)] at hcost
  exact ⟨L, m, hm, hmse, hcost⟩

/-- Concrete Regime 2 ($\beta = w$, here $\alpha = 1, \beta = 2, w = 2$) non-vacuity witness for
`ProbabilityTheory.giles_mlmc_complexity_bounds` with cost factor
$\varepsilon^{-2}(\log \varepsilon)^2$. -/
theorem giles_mlmc_regime_two_witness :
    ∃ c₄ > 0, ∀ ε ∈ Set.Ioo 0 (Real.exp (-1)),
      ∃ L : ℕ, ∃ m : ℕ → ℕ,
        (∀ ℓ ≤ L, 1 ≤ m ℓ) ∧
          mlmcTheoreticalMSE (L + 1) (fun ℓ ↦ (m ℓ : ℝ))
            (fun ℓ ↦ (2 : ℝ) ^ (-(2 : ℝ) * (ℓ : ℝ))) ((2 : ℝ) ^ (-(1 : ℝ) * (L : ℝ))) < ε ^ 2 ∧
          mlmcTotalCost (L + 1) (fun ℓ ↦ (m ℓ : ℝ)) (fun ℓ ↦ (2 : ℝ) ^ ((2 : ℝ) * (ℓ : ℝ))) ≤
            c₄ * (ε ^ (-(2 : ℝ)) * (Real.log ε) ^ 2) := by
  obtain ⟨c₄, hc₄_pos, hmain⟩ :=
    giles_mlmc_pow_witness (α := 1) (β := 2) (w := 2) one_pos zero_lt_two (by norm_num)
  refine ⟨c₄, hc₄_pos, fun ε hε ↦ ?_⟩
  obtain ⟨L, m, hm, hmse, hcost⟩ := hmain ε hε
  rw [gilesCostFactor_of_eq 1 rfl] at hcost
  exact ⟨L, m, hm, hmse, hcost⟩

/-- Concrete Regime 3 ($\beta < w$, here $\alpha = 1, \beta = 1, w = 2$) non-vacuity witness for
`ProbabilityTheory.giles_mlmc_complexity_bounds` with cost factor $\varepsilon^{-3}$. -/
theorem giles_mlmc_regime_three_witness :
    ∃ c₄ > 0, ∀ ε ∈ Set.Ioo 0 (Real.exp (-1)),
      ∃ L : ℕ, ∃ m : ℕ → ℕ,
        (∀ ℓ ≤ L, 1 ≤ m ℓ) ∧
          mlmcTheoreticalMSE (L + 1) (fun ℓ ↦ (m ℓ : ℝ))
            (fun ℓ ↦ (2 : ℝ) ^ (-(1 : ℝ) * (ℓ : ℝ))) ((2 : ℝ) ^ (-(1 : ℝ) * (L : ℝ))) < ε ^ 2 ∧
          mlmcTotalCost (L + 1) (fun ℓ ↦ (m ℓ : ℝ)) (fun ℓ ↦ (2 : ℝ) ^ ((2 : ℝ) * (ℓ : ℝ))) ≤
            c₄ * ε ^ (-(3 : ℝ)) := by
  obtain ⟨c₄, hc₄_pos, hmain⟩ :=
    giles_mlmc_pow_witness (α := 1) (β := 1) (w := 2) one_pos zero_lt_two (by norm_num)
  refine ⟨c₄, hc₄_pos, fun ε hε ↦ ?_⟩
  obtain ⟨L, m, hm, hmse, hcost⟩ := hmain ε hε
  rw [gilesCostFactor_of_gt 1 (by norm_num : (1 : ℝ) < 2)] at hcost
  rw [show -(2 + ((2 : ℝ) - 1) / 1) = -(3 : ℝ) by norm_num] at hcost
  exact ⟨L, m, hm, hmse, hcost⟩

/-- Sharpness counterexample: integer-valued sample counts $m_\ell \in \mathbb{N}$ prevent exact
uniform equality $\mathcal{C}_{L+1}(m, \ell \mapsto 2^{3\ell}) = c_4 \varepsilon^{-2}$ across
$\varepsilon \in (0, e^{-1})$, tested at $\varepsilon_1 = 1/3$ and
$\varepsilon_2 = (3 \cdot 2^{1/4})^{-1}$ via irrationality of $\sqrt{2}$. -/
theorem not_exists_uniform_mlmcTotalCost_eq_inv_sq :
    ¬ ∃ c₄ > 0, ∀ ε ∈ Set.Ioo 0 (Real.exp (-1)),
      ∃ L : ℕ, ∃ m : ℕ → ℕ,
        mlmcTotalCost (L + 1) (fun ℓ ↦ (m ℓ : ℝ)) (fun ℓ ↦ (2 : ℝ) ^ (3 * ℓ : ℕ)) =
          c₄ * ε ^ (-(2 : ℝ)) := by
  rintro ⟨c₄, hc₄_pos, hfor⟩
  have hexp_inv : (1 / 3 : ℝ) < Real.exp (-1) := by
    rw [Real.exp_neg, one_div]
    exact inv_strictAnti₀ (Real.exp_pos 1) Real.exp_one_lt_three
  have hε₁_mem : (1 / 3 : ℝ) ∈ Set.Ioo 0 (Real.exp (-1)) := ⟨by norm_num, hexp_inv⟩
  let ε₂ : ℝ := 1 / (3 * (2 : ℝ) ^ ((1 : ℝ) / 4))
  have h2_quarter_gt : 1 < (2 : ℝ) ^ ((1 : ℝ) / 4) :=
    Real.one_lt_rpow one_lt_two (by norm_num)
  have hε₂_pos : 0 < ε₂ := by
    have : 0 < (2 : ℝ) ^ ((1 : ℝ) / 4) := Real.rpow_pos_of_pos zero_lt_two _
    dsimp [ε₂]; positivity
  have hε₂_lt : ε₂ < 1 / 3 := by
    dsimp [ε₂]
    rw [one_div_lt_one_div (by positivity) (by norm_num)]
    linarith
  have hε₂_mem : ε₂ ∈ Set.Ioo 0 (Real.exp (-1)) := ⟨hε₂_pos, lt_trans hε₂_lt hexp_inv⟩
  obtain ⟨L₁, m₁, hm₁⟩ := hfor (1 / 3) hε₁_mem
  obtain ⟨L₂, m₂, hm₂⟩ := hfor ε₂ hε₂_mem
  let N₁ : ℕ := ∑ ℓ ∈ range (L₁ + 1), m₁ ℓ * 2 ^ (3 * ℓ)
  let N₂ : ℕ := ∑ ℓ ∈ range (L₂ + 1), m₂ ℓ * 2 ^ (3 * ℓ)
  have hN₁_eq : mlmcTotalCost (L₁ + 1) (fun ℓ ↦ (m₁ ℓ : ℝ)) (fun ℓ ↦ (2 : ℝ) ^ (3 * ℓ : ℕ)) =
      (N₁ : ℝ) := by
    rw [mlmcTotalCost_apply]
    push_cast [N₁]
    rfl
  have hN₂_eq : mlmcTotalCost (L₂ + 1) (fun ℓ ↦ (m₂ ℓ : ℝ)) (fun ℓ ↦ (2 : ℝ) ^ (3 * ℓ : ℕ)) =
      (N₂ : ℝ) := by
    rw [mlmcTotalCost_apply]
    push_cast [N₂]
    rfl
  have h1_pow : (1 / 3 : ℝ) ^ (-(2 : ℝ)) = 9 := by
    rw [Real.rpow_neg (by norm_num), show (2 : ℝ) = (2 : ℕ) by rfl, Real.rpow_natCast]
    norm_num
  have h2_pow : ε₂ ^ (-(2 : ℝ)) = 9 * Real.sqrt 2 := by
    have hsqrt_eq : ((2 : ℝ) ^ ((1 : ℝ) / 4)) ^ 2 = Real.sqrt 2 := by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul zero_le_two, Real.sqrt_eq_rpow]
      congr 1; norm_num
    rw [Real.rpow_neg hε₂_pos.le, show (2 : ℝ) = (2 : ℕ) by rfl, Real.rpow_natCast]
    dsimp [ε₂]
    rw [one_div, inv_pow, inv_inv, mul_pow, hsqrt_eq]
    norm_num
  have hN₁_val : (N₁ : ℝ) = 9 * c₄ := by
    rw [← hN₁_eq, hm₁, h1_pow]
    ring
  have hN₂_val : (N₂ : ℝ) = (N₁ : ℝ) * Real.sqrt 2 := by
    rw [← hN₂_eq, hm₂, h2_pow, hN₁_val]
    ring
  have hN₁_ne : N₁ ≠ 0 := by
    intro h0
    have h9c : (9 * c₄ : ℝ) = 0 := by
      rw [← hN₁_val, h0, Nat.cast_zero]
    linarith
  have hrat : ((N₂ / N₁ : ℚ) : ℝ) = Real.sqrt 2 := by
    push_cast
    have hN₁_real : (N₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN₁_ne
    field_simp [hN₁_real]
    exact hN₂_val
  exact irrational_sqrt_two ⟨(N₂ / N₁ : ℚ), hrat⟩

end ProbabilityTheory

end WitnessesAndSharpness
